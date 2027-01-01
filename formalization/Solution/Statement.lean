module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Robust wave observability and invisible solutions

Statement candidates for Haibo Lu, Theorems 1.1, 1.2, 2.4, 13.1 and 14.1.
A compact manifold with boundary is presented as a smooth closed domain in an
ambient manifold (extend across a collar). Smooth extensions carry no PDE
outside the specified slab. The five final declarations record propositions only.
No proof is supplied. The future theorems must have the Challenge names.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

/-- Euclidean space, for coordinates or for the observed components. -/
abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Closed time interval. The full observation time is twice the half-time. -/
def J (b : ℝ) := Icc (-b) b

/-- Convert a half-time to a duration, also for extended thresholds. -/
def fullTime {α : Type*} [Semiring α] (b : α) := 2 * b

/-- A relatively open subset, possibly empty. -/
def RelOpen {A : Type*} [TopologicalSpace A] (D W : Set A) : Prop :=
  ∃ U, IsOpen U ∧ W = D ∩ U

/-- The smaller open set has compact closure inside the larger one. -/
def Margin {A : Type*} [TopologicalSpace A] (D W W₀ : Set A) : Prop :=
  RelOpen D W₀ ∧ IsCompact (closure W₀) ∧ closure W₀ ⊆ W

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
  [MeasurableSpace X]

/-- Ambient Riemannian manifold data. Admissibility below fixes both measures. -/
structure Body (d : ℕ) (X : Type*) [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] where
  D : Set X
  g : RiemannianMetric (fun x : X ↦ TangentSpace (Iₑ d) x)
  vol : Measure X
  area : Measure X

/-- The i-th positive coordinate vector. -/
def axis (i : Fin d) : Vec d := EuclideanSpace.single i 1

variable (B : Body d X)

/-- Pullback metric in any parametrization, including wall parametrizations. -/
def gram {k : ℕ} (ψ : Vec k → X) (y : Vec k) : Matrix (Fin k) (Fin k) ℝ :=
  let L := mfderiv (Iₑ k) (Iₑ d) ψ y
  let e := fun i ↦ L ((NormedSpace.fromTangentSpace y).symm (axis i))
  Matrix.of fun i j ↦ B.g.inner (ψ y) (e i) (e j)

/-- Riemannian measure on a k-dimensional stratum, fixed by the area density
on every injective regular parametrization. No mass off the stratum. -/
def Induced (k : ℕ) (S : Set X) (μ : Measure X) : Prop :=
  IsFiniteMeasure μ ∧ μ Sᶜ = 0 ∧
  ∀ (ψ : Vec k → X) (U : Set (Vec k)), IsOpen U → InjOn ψ U → MapsTo ψ U S →
    ContMDiffOn (Iₑ k) (Iₑ d) ∞ ψ U →
    (∀ y ∈ U, Function.Injective (mfderiv (Iₑ k) (Iₑ d) ψ y)) →
    ∀ A ⊆ U, MeasurableSet A →
      μ (ψ '' A) = ∫⁻ y in A, ENNReal.ofReal (Real.sqrt (gram B ψ y).det)

/-- Coordinate matrix of the metric in a chart held fixed at p. -/
def metric (p : X) := gram B (chartAt (Vec d) p).symm

/-- A local defining function, negative inside and increasing outwards. -/
def DefinesWall (p : X) (ρ : Vec d → ℝ) : Prop :=
  let c := chartAt (Vec d) p
  ContDiff ℝ ∞ ρ ∧ ρ (c p) = 0 ∧ fderiv ℝ ρ (c p) ≠ 0 ∧
    ∀ᶠ y in 𝓝 (c p), c.symm y ∈ B.D ↔ ρ y ≤ 0

/-- Compact connected smooth domain with a smooth ambient metric, interior
volume and induced wall measure. An entire closed component has empty wall. -/
def Admissible : Prop :=
  2 ≤ d ∧ IsCompact B.D ∧ IsConnected B.D ∧ closure (interior B.D) = B.D ∧
  (∀ p : X, ∀ i j, ContDiffOn ℝ ∞ (fun y ↦ metric B p y i j) (chartAt (Vec d) p).target) ∧
  (∀ p ∈ frontier B.D, ∃ ρ, DefinesWall B p ρ) ∧
  Induced B d (interior B.D) B.vol ∧ Induced B (d - 1) (frontier B.D) B.area

/-- Spatial Christoffel contraction Γ(v,w) for the Levi-Civita connection. -/
def gamma (p : X) (y v w : Vec d) : Vec d :=
  let g := metric B p
  let dg := fun i j k ↦ fderiv ℝ (fun a ↦ g a j k) y (axis i)
  ∑ i, ∑ j, ∑ k, ∑ l, (v i * w j * (g y)⁻¹ k l *
    (dg i j l + dg j i l - dg l i j) / 2) • axis k

/-- Space-time Hessian with product connection in a fixed spatial chart. -/
def hess {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (p : X)
    (h : ℝ × Vec d → F) (z v w : ℝ × Vec d) : F :=
  fderiv ℝ (fun a ↦ fderiv ℝ h a w) z v - fderiv ℝ h z (0, gamma B p z.2 v.2 w.2)

/-- Sign of II on a wall tangent v, using Hess ρ = |grad ρ| II there. -/
def WallCurvature (p : X) (strict : Bool) : Prop :=
  ∀ ρ, DefinesWall B p ρ → ∀ v : Vec d, v ≠ 0 →
    let y := chartAt (Vec d) p p
    fderiv ℝ ρ y v = 0 →
    let a := hess B p (fun z ↦ ρ z.2) (0, y) (0, v) (0, v)
    if strict then 0 < a else 0 ≤ a

/-- The entire physical boundary is weakly convex, allowing flat directions. -/
def WeakWall : Prop := ∀ p ∈ frontier B.D, WallCurvature B p false

/-- Smooth isometric realization as a Euclidean convex body with a supporting
plane at p whose contact set consists of p alone. -/
def ExposedEuclidean (p : X) : Prop :=
  ∃ Φ : X → Vec d, ContMDiff (Iₑ d) (Iₑ d) ∞ Φ ∧ InjOn Φ B.D ∧ Convex ℝ (Φ '' B.D) ∧
    (∀ x ∈ B.D, ∀ v w : TangentSpace (Iₑ d) x,
      let L := (NormedSpace.fromTangentSpace (Φ x)).toContinuousLinearMap.comp
        (mfderiv (Iₑ d) (Iₑ d) Φ x)
      B.g.inner x v w = ⟪L v, L w⟫) ∧
    ∃ a : Vec d, ‖a‖ = 1 ∧ ∀ x ∈ B.D, x ≠ p → ⟪a, Φ x - Φ p⟫ < 0

/-- Smooth on a neighborhood of the closed slab, including all faces. -/
def Smooth (b : ℝ) (f : ℝ × X → ℝ) : Prop :=
  ∃ U, IsOpen U ∧ J b ×ˢ B.D ⊆ U ∧
    ContMDiffOn ((𝓘(ℝ, ℝ)).prod (Iₑ d)) 𝓘(ℝ, ℝ) ∞ f U

/-- Local coordinates for a space-time scalar. -/
def localField (p : X) (f : ℝ × X → ℝ) (z : ℝ × Vec d) :=
  f (z.1, (chartAt (Vec d) p).symm z.2)

/-- Strictly negative outward derivative. Positive normalization is immaterial. -/
def OutNegative (f : ℝ × X → ℝ) (t : ℝ) (p : X) : Prop :=
  ∀ ρ, DefinesWall B p ρ →
    let y := chartAt (Vec d) p p
    let grad := ∑ i, ∑ j, ((metric B p y)⁻¹ i j * fderiv ℝ ρ y (axis j)) • axis i
    fderiv ℝ (localField p f) (t, y) (0, grad) < 0

/-- Definition 2.1. Every g-unit direction is tested, including at critical
points and at the two end faces. H is hidden and F is its unmeasured wall. -/
def Certificate (b : ℝ) (H F : Set (ℝ × X)) : Prop :=
  ∃ f, Smooth B b f ∧
    (∀ z ∈ H, ∀ v : Vec d,
      let y := chartAt (Vec d) z.2 z.2
      (∑ i, ∑ j, metric B z.2 y i j * v i * v j) = 1 →
      0 < hess B z.2 (localField z.2 f) (z.1, y) (1, v) (1, v)) ∧
    (∀ z ∈ F, OutNegative B f z.1 z.2) ∧
    (∀ z ∈ H, z.1 = 0 → 0 < f z) ∧
    (∀ z ∈ H, z.1 = -b ∨ z.1 = b → f z < 0)

/-- (1.2) for a stationary window. -/
def Static (b : ℝ) (W : Set X) : Prop :=
  let K := B.D \ W
  Certificate B b (J b ×ˢ K) (J b ×ˢ (K ∩ frontier B.D))

/-- (2.5). Normal observation removes the sign restriction only. -/
def Moving (b : ℝ) (W G : Set (ℝ × X)) : Prop :=
  let H := (J b ×ˢ B.D) \ W
  Certificate B b H ((H ∩ (J b ×ˢ frontier B.D)) \ G)

/-- Componentwise Δ_g = tr_g Hess_g. -/
def lap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (u : X → F) (p : X) : F :=
  let c := chartAt (Vec d) p
  ∑ i, ∑ j, (metric B p (c p))⁻¹ i j •
    hess B p (fun z ↦ u (c.symm z.2)) (0, c p) (0, axis i) (0, axis j)

/-- Spatial Hilbert-Schmidt length of the differential, including every component. -/
def gradSize (u : X → Vec n) (p : X) : ℝ :=
  let c := chartAt (Vec d) p
  let D := fderiv ℝ (u ∘ c.symm) (c p)
  Real.sqrt (∑ i, ∑ j, (metric B p (c p))⁻¹ i j * ⟪D (axis i), D (axis j)⟫)

/-- Real smooth scalar Dirichlet equation (1.1) on precisely J × D. -/
def ClassicalWave (b : ℝ) (V u : ℝ × X → ℝ) : Prop :=
  Smooth B b V ∧ Smooth B b u ∧
  (∀ t ∈ J b, ∀ p ∈ frontier B.D, u (t,p) = 0) ∧
  ∀ t ∈ J b, ∀ x ∈ interior B.D,
    deriv (deriv (fun s ↦ u (s,x))) t - lap B (fun p ↦ u (t,p)) x + V (t,x) * u (t,x) = 0

/-- Iterated covariant derivatives of a scalar in product coordinates. -/
def cov (p : X) (f : ℝ × X → ℝ) :
    (r : ℕ) → (ℝ × Vec d) → (Fin r → ℝ × Vec d) → ℝ
  | 0, z, _ => localField p f z
  | r+1, z, v =>
    let w : Fin r → ℝ × Vec d := fun i ↦ v i.succ
    fderiv ℝ (fun a ↦ cov p f r a w) z (v 0) -
      ∑ i, cov p f r z (Function.update w i (0, gamma B p z.2 (v 0).2 (w i).2))

/-- Time has index none, space has indices some i. -/
def basisST : Option (Fin d) → ℝ × Vec d
  | none => (1, 0)
  | some i => (0, axis i)

/-- Positive product cometric, including its time block. -/
def inverseST (p : X) (y : Vec d) : Option (Fin d) → Option (Fin d) → ℝ
  | none, none => 1
  | some i, some j => (metric B p y)⁻¹ i j
  | _, _ => 0

/-- Tensor norm of ∇ʳf with respect to dt² + g, contracted in all slots. -/
def jetSize (f : ℝ × X → ℝ) (r : ℕ) (t : ℝ) (p : X) : ℝ :=
  let y := chartAt (Vec d) p p
  let T := fun a : Fin r → Option (Fin d) ↦ cov B p f r (t,y) (basisST ∘ a)
  Real.sqrt (∑ a, ∑ e, T a * T e * ∏ i, inverseST B p y (a i) (e i))

/-- Maximum through order k including order zero, on the entire closed slab. -/
def CkBound (b : ℝ) (f : ℝ × X → ℝ) (k : ℕ) (L : ℝ) : Prop :=
  ∀ r ≤ k, ∀ t ∈ J b, ∀ p ∈ B.D, jetSize B f r t p ≤ L

/-- Space-time measure dt dμ over a closed time interval. -/
def slab {A : Type*} [MeasurableSpace A] (μ : Measure A) (b : ℝ) :=
  ((volume : Measure ℝ).restrict (J b)).prod μ

/-- L² norm on a finite-norm representative. -/
def l2 {A F : Type*} [MeasurableSpace A] [NormedAddCommGroup F]
    (μ : Measure A) (f : A → F) := (eLpNorm f 2 μ).toReal

/-- A jointly a.e. measurable L² representative of a continuous path in the
actual L² quotient. The a.e. spatial identity holds at every time. -/
def PathL2 {F : Type*} [NormedAddCommGroup F] (μ : Measure X) (b : ℝ)
    (u : ℝ × X → F) : Prop :=
  MemLp u 2 (slab μ b) ∧
  ∃ U : ℝ → Lp F 2 μ, ContinuousOn U (J b) ∧
    ∀ t ∈ J b, (fun x ↦ u (t,x)) =ᵐ[μ] U t

/-- Smooth Dirichlet test core, smooth up to and including the physical wall. -/
def Test (φ : X → Vec n) : Prop :=
  ContMDiff (Iₑ d) (Iₑ n) ∞ φ ∧ ∀ p ∈ frontier B.D, φ p = 0

/-- Inhomogeneous H¹ norm on the core. Its completion is H¹₀. -/
def h1 (φ : X → Vec n) : ℝ :=
  Real.sqrt (l2 B.vol φ ^ 2 + l2 B.vol (gradSize B φ) ^ 2)

/-- Continuous linear functional on the core, modulo values off it. -/
def DualData (v : (X → Vec n) → ℝ) : Prop :=
  (∀ φ ψ, Test B φ → Test B ψ → ∀ a : ℝ, v (a • φ + ψ) = a * v φ + v ψ) ∧
  ∃ C : ℝ, 0 ≤ C ∧ ∀ φ, Test B φ → |v φ| ≤ C * h1 B φ

/-- Norm of the continuous extension to H¹₀, using the closed unit ball. -/
def minusOne (v : (X → Vec n) → ℝ) : ℝ :=
  sSup {a | ∃ φ, Test B φ ∧ h1 B φ ≤ 1 ∧ a = |v φ|}

/-- A velocity path continuous in H⁻¹ on the closed interval. -/
def DualPath (b : ℝ) (v : ℝ → (X → Vec n) → ℝ) : Prop :=
  ∀ t ∈ J b, DualData B (v t) ∧
    Tendsto (fun s ↦ minusOne B (v s - v t)) (𝓝[J b] t) (𝓝 0)

/-- Real matrix multiplier with the Euclidean operator norm. No symmetry. -/
abbrev Potential (X : Type*) (n : ℕ) := ℝ × X → Vec n →L[ℝ] Vec n

/-- Essential bound on the given slab only, with completion measurability. -/
def InBall (b M : ℝ) (V : Potential X n) : Prop :=
  AEStronglyMeasurable V (slab B.vol b) ∧ ∀ᵐ z ∂slab B.vol b, ‖V z‖ ≤ M

/-- L² spatial pairing at a specified time, including the endpoints. -/
def pair (u : ℝ × X → Vec n) (t : ℝ) (φ : X → Vec n) : ℝ :=
  ∫ x, ⟪u (t,x), φ x⟫ ∂B.vol

/-- Integrated right hand side for u_tt = Δ_g u - V u tested in space. -/
def impulse (b t : ℝ) (V : Potential X n) (u : ℝ × X → Vec n) (φ : X → Vec n) : ℝ :=
  ∫ z in Icc (-b) t ×ˢ univ, (⟪u z, lap B φ z.2⟫ - ⟪V z (u z), φ z.2⟫)
    ∂((volume : Measure ℝ).prod B.vol)

/-- Integrated Dirichlet wave equation. Tests vanish on the wall but need
not vanish near it. Their normal derivatives are unrestricted. -/
def Dynamics (b : ℝ) (V : Potential X n) (u : ℝ × X → Vec n)
    (v : ℝ → (X → Vec n) → ℝ) : Prop :=
  ∀ φ, Test B φ → ∀ t ∈ J b,
    pair B u t φ = pair B u (-b) φ + (∫ s in Icc (-b) t, v s φ) ∧
    v t φ = v (-b) φ + impulse B b t V u φ

/-- Weak displacement solution with data in X = L² × H⁻¹. -/
def Weak (b : ℝ) (V : Potential X n) (u : ℝ × X → Vec n)
    (v : ℝ → (X → Vec n) → ℝ) : Prop :=
  PathL2 B.vol b u ∧ DualPath B b v ∧ Dynamics B b V u v

/-- Displacement and dual velocity in the Hilbert product norm. -/
def xNorm (u : ℝ × X → Vec n) (v : ℝ → (X → Vec n) → ℝ) (t : ℝ) :=
  Real.sqrt (l2 B.vol (fun x ↦ u (t,x)) ^ 2 + minusOne B (v t) ^ 2)

/-- Uniform-in-time H¹₀ completion. q is the L² limit of the pointwise
gradient lengths. The gradients themselves must be Cauchy in L². -/
def PathH1Zero (b : ℝ) (u : ℝ × X → Vec n) (q : ℝ × X → ℝ) : Prop :=
  PathL2 B.vol b u ∧ PathL2 B.vol b q ∧
  ∃ w : ℕ → ℝ → X → Vec n,
    (∀ j, ContMDiff ((𝓘(ℝ, ℝ)).prod (Iₑ d)) (Iₑ n) ∞ (Function.uncurry (w j)) ∧
      ∀ t ∈ J b, Test B (w j t)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j ≥ N, ∀ t ∈ J b,
      l2 B.vol (fun x ↦ w j t x - u (t,x)) < ε ∧
      l2 B.vol (fun x ↦ gradSize B (w j t) x - q (t,x)) < ε ∧
      ∀ k ≥ N, l2 B.vol (gradSize B (w j t - w k t)) < ε

/-- Energy solution in C(J,H¹₀) with continuous L² velocity. -/
def Energy (b : ℝ) (V : Potential X n) (u p : ℝ × X → Vec n) (q : ℝ × X → ℝ) : Prop :=
  PathH1Zero B b u q ∧ PathL2 B.vol b p ∧ Dynamics B b V u (pair B p)

/-- Outward L² normal trace by Green's identity against unrestricted tests.
The estimate below must supply this trace for every energy solution. -/
def NormalTrace (b : ℝ) (V : Potential X n) (u p h : ℝ × X → Vec n) : Prop :=
  MemLp h 2 (slab B.area b) ∧
  ∀ φ : X → Vec n, ContMDiff (Iₑ d) (Iₑ n) ∞ φ → ∀ t ∈ J b,
    pair B p t φ = pair B p (-b) φ + impulse B b t V u φ +
      ∫ z in Icc (-b) t ×ˢ univ, ⟪h z, φ z.2⟫ ∂((volume : Measure ℝ).prod B.area)

/-- Energy on a time slice, with q = |∇u| and p = u_t. -/
def eNorm (u p : ℝ × X → Vec n) (q : ℝ × X → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (l2 B.vol (fun x ↦ u (t,x)) ^ 2 + l2 B.vol (fun x ↦ p (t,x)) ^ 2 +
    l2 B.vol (fun x ↦ q (t,x)) ^ 2)

/-- Space-time H¹ volume norm plus L² normal trace norm, as in (2.6). -/
def energyReadout (b : ℝ) (W G : Set (ℝ × X))
    (u p : ℝ × X → Vec n) (q : ℝ × X → ℝ) (h : ℝ × X → Vec n) : ℝ :=
  let μ := (slab B.vol b).restrict W
  Real.sqrt (l2 μ u ^ 2 + l2 μ p ^ 2 + l2 μ q ^ 2) + l2 ((slab B.area b).restrict G) h

/-- Displacement estimate on a specified space-time set for one multiplier. -/
def XEstimate (b : ℝ) (W : Set (ℝ × X)) (V : Potential X n) (C : ℝ) : Prop :=
  ∀ u v, Weak B b V u v →
    xNorm B u v (-b) ≤ C * l2 ((slab B.vol b).restrict W) u

/-- Existence of the L² normal trace on the full wall. This is a conclusion
of the positive result, never a hypothesis on the geometry or the solutions. -/
def HasTraces (b : ℝ) (V : Potential X n) : Prop :=
  ∀ u p q, Energy B b V u p q → ∃ h, NormalTrace B b V u p h

/-- Estimate on every energy solution and every genuine trace. In the lower
bound, failure of trace existence alone cannot drive the cost to infinity. -/
def EEstimate (b : ℝ) (W G : Set (ℝ × X)) (V : Potential X n) (C : ℝ) : Prop :=
  ∀ u p q h, Energy B b V u p q → NormalTrace B b V u p h →
    eNorm B u p q (-b) ≤ C * energyReadout B b W G u p q h

/-- One finite ball, one fixed component count and a common finite constant. -/
def OneBall (b : ℝ) (W : Set (ℝ × X)) (n : ℕ) (M : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ V : Potential X n, InBall B b M V → XEstimate B b W V C

/-- Every finite potential ball on the given set, with separately chosen costs. -/
def AllBalls (b : ℝ) (W : Set (ℝ × X)) (n : ℕ) : Prop :=
  ∀ M : ℝ, 0 ≤ M → OneBall B b W n M

/-- The spatial subwindow precedes all finite potential bounds. -/
def WithMargin (b : ℝ) (W : Set X) (n : ℕ) : Prop :=
  ∃ W₀, Margin B.D W W₀ ∧ AllBalls B b (J b ×ˢ W₀) n

/-- Scalar uniqueness on one subwindow for all smooth real potentials. -/
def DetectsSmooth (b : ℝ) (W : Set X) : Prop :=
  ∃ W₀, Margin B.D W W₀ ∧ ∀ V u, ClassicalWave B b V u →
    EqOn u 0 (J b ×ˢ W₀) → EqOn u 0 (J b ×ˢ B.D)

/-- Norm cost allowed simultaneously in all finite sizes. -/
def upperCost (C M : ℝ) := C * Real.exp (C * M ^ (2 / 3 : ℝ))

/-- Nontrivial smooth scalar wave vanishing in a relative neighborhood
of the designated compact measurement set. -/
def Invisible (b : ℝ) (Z : Set (ℝ × X)) (V u : ℝ × X → ℝ) : Prop :=
  ClassicalWave B b V u ∧ ¬ EqOn u 0 (J b ×ˢ B.D) ∧
  ∃ U, IsOpen U ∧ Z ⊆ U ∧ EqOn u 0 (U ∩ (J b ×ˢ B.D))

/-- (1.4) with spatial support contained in the closed set L. Taking L = D
imposes no further restriction. N ranges over all sufficiently large real values. -/
def Massive (b : ℝ) (Z L : Set X) (k : ℕ) : Prop :=
  ∃ c N₀ σ : ℝ, 0 < c ∧ 0 < σ ∧ ∀ N : ℝ, N₀ ≤ N →
    ∃ V u, Invisible B (b + σ) (J (b + σ) ×ˢ Z) V u ∧
      CkBound B (b + σ) (fun z ↦ V z - N^2) k (Real.exp (-c * N)) ∧
      EqOn u 0 (J (b + σ) ×ˢ (B.D \ L))

/-- Space-time base for a moving volume window, excluding time faces. -/
def volumeBase (b : ℝ) := Ioo (-b) b ×ˢ B.D

/-- Space-time base for a moving wall window, excluding time faces. -/
def wallBase (b : ℝ) := Ioo (-b) b ×ˢ frontier B.D

/-- Energy observation on a single pair of subwindows for every finite bound. -/
def MovingEnergy (b : ℝ) (W G : Set (ℝ × X)) (n : ℕ) : Prop :=
  ∃ W₀ G₀, Margin (volumeBase B b) W W₀ ∧ Margin (wallBase B b) G G₀ ∧
    ∀ M : ℝ, 0 ≤ M → ∃ C : ℝ, 0 < C ∧
      ∀ V : Potential X n, InBall B b M V → HasTraces B b V ∧ EEstimate B b W₀ G₀ V C

/-- No boundary-shape restriction beyond smoothness for Euclidean domains. -/
def SmoothDomain (Ω : Set (Vec d)) : Prop :=
  2 ≤ d ∧ IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω ∧
  ∀ x ∈ frontier Ω, ∃ ρ : Vec d → ℝ, ContDiff ℝ ∞ ρ ∧ ρ x = 0 ∧
    fderiv ℝ ρ x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, y ∈ Ω ↔ ρ y < 0

/-- Euclidean closure, Lebesgue volume on Ω and induced boundary area.
Mathlib uses diameter powers, so normalize Hausdorff measure by ωₖ/2ᵏ. -/
def flat (Ω : Set (Vec d)) : Body d (Vec d) where
  D := closure Ω
  g := (riemannianMetricVectorSpace (Vec d)).toRiemannianMetric
  vol := volume.restrict Ω
  area := (volume (Metric.ball (0 : Vec (d - 1)) 1) / 2 ^ (d - 1)) •
    (Measure.hausdorffMeasure ((d - 1 : ℕ) : ℝ)).restrict (frontier Ω)

/-- Radius of the smallest enclosing ball, over all Euclidean centers. -/
def radius (K : Set (Vec d)) : ℝ :=
  sInf {r : ℝ | ∃ p, K ⊆ Metric.closedBall p r}

/-- Free displacement observability, with zero matrix potential. -/
def Free (b : ℝ) (W : Set X) (n : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ XEstimate B b (J b ×ˢ W) (0 : Potential X n) C

/-- Supremum of the failing positive half-times, with sup ∅ = 0. -/
def beta (W : Set X) : ℝ≥0∞ :=
  sSup (ENNReal.ofReal '' {b | 0 < b ∧ ¬ Static B b W})

/-- Full-time infimum on just the ball of radius M. -/
def timeOne (W : Set X) (n : ℕ) (M : ℝ) : ℝ≥0∞ :=
  sInf ((fun b ↦ ENNReal.ofReal (fullTime b)) '' {b | 0 < b ∧ OneBall B b (J b ×ˢ W) n M})

/-- Infimum of full times for the original window on all finite balls,
with a fixed system size and inf ∅ = ∞. -/
def timeAll (W : Set X) (n : ℕ) : ℝ≥0∞ :=
  sInf ((fun b ↦ ENNReal.ofReal (fullTime b)) '' {b | 0 < b ∧ AllBalls B b (J b ×ˢ W) n})

/-- The closed unit disk with its Dirichlet wall and interior volume. -/
def disk := flat (Metric.ball (0 : Vec 2) 1)

/-- Windows in Section 13, using the ordinary hull and the open central disk. -/
def windows (a : ℝ) : Set (Set (Vec 2)) :=
  {W | RelOpen disk.D W ∧ IsConnected W ∧ (W ∩ Metric.sphere 0 1).Nonempty ∧
    Metric.ball 0 a ⊆ convexHull ℝ W}

/-- Central open disk plus an open tube about the closed radial segment. -/
def tube (a r : ℝ) (e : Vec 2) : Set (Vec 2) :=
  disk.D ∩ (Metric.ball 0 a ∪ {x | ∃ t ∈ Icc (a/2) 1, dist x (t • e) < r})

/-- Two-sided absolute additive error on an extended nonnegative time. -/
def WithinTime (a C : ℝ) (t : ℝ≥0∞) : Prop :=
  ENNReal.ofReal (Real.pi / a - C) ≤ t ∧ t ≤ ENNReal.ofReal (Real.pi / a + C)

/-- Scalar multiplication on one real component. -/
def scalar (V : ℝ × X → ℝ) : Potential X 1 :=
  fun z ↦ V z • ContinuousLinearMap.id ℝ (Vec 1)

/-- Least nonnegative norm constant, infinite when no finite one works. -/
def price (estimate : ℝ → Prop) : ℝ≥0∞ :=
  sInf (ENNReal.ofReal '' {C | 0 ≤ C ∧ estimate C})

/-- Entire in complex time and all complex spatial variables, real on the real
slice and periodic with prescribed period P (no minimality requirement). -/
def EntirePeriodic (P : ℝ) (V : ℝ × Vec d → ℝ) : Prop :=
  ∃ F : ℂ × (Fin d → ℂ) → ℂ, Differentiable ℂ F ∧
    (∀ t : ℝ, ∀ x : Vec d, F (t, fun i ↦ x i) = (V (t,x) : ℂ)) ∧
    ∀ z, F (z.1 + (P : ℂ), z.2) = F z

/-- Signed band of measurable real scalar potentials on the observation slab. -/
def band (b θ σ M : ℝ) : Set (ℝ × X → ℝ) :=
  {V | AEStronglyMeasurable V (slab B.vol b) ∧
    ∀ᵐ z ∂slab B.vol b, θ * M ≤ σ * V z ∧ σ * V z ≤ M}

/-- The extended-real logarithm precedes the supremum, including at ∞. -/
def logWorst (A : Set (ℝ × X → ℝ)) (cost : (ℝ × X → ℝ) → ℝ≥0∞) : EReal :=
  sSup ((fun V ↦ ENNReal.log (cost V)) '' A)

/-- (14.1) on both the full signed band and its entire periodic subclass,
for every sufficiently large real potential bound. -/
def CostLower (Ω : Set (Vec d)) (b θ σ P : ℝ)
    (cost : (ℝ × Vec d → ℝ) → ℝ≥0∞) : Prop :=
  ∃ c M₀ : ℝ, 0 < c ∧ 0 < M₀ ∧ ∀ M : ℝ, M₀ ≤ M →
    let A := band (flat Ω) b θ σ M
    let L : EReal := ((c * M ^ (2 / 3 : ℝ) : ℝ) : EReal)
    L ≤ logWorst A cost ∧ L ≤ logWorst (A ∩ {V | EntirePeriodic P V}) cost

universe u

/-- Theorem 1.1. The equivalences include each fixed positive size. The same
subwindow and exponential cost work in all sizes. Failure gives (1.4). -/
def Goal.theorem_1_1 : Prop :=
    ∀ {d : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X]
      [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
      [ChartedSpace (Vec d) X] [IsManifold (Iₑ d) ∞ X]
      (B : Body d X), Admissible B → WeakWall B →
    ∀ b : ℝ, 0 < b → ∀ W : Set X, RelOpen B.D W →
    (∀ n : ℕ, 0 < n → (Static B b W ↔ WithMargin B b W n)) ∧
    (Static B b W ↔ DetectsSmooth B b W) ∧
    (Static B b W → ∃ W₀, Margin B.D W W₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ M : ℝ, 0 ≤ M → ∀ n : ℕ, 0 < n → ∀ V : Potential X n,
        InBall B b M V → XEstimate B b (J b ×ˢ W₀) V (upperCost C M)) ∧
    (¬ Static B b W → ∀ Z ⊆ W, IsCompact Z → ∀ k : ℕ, Massive B b Z B.D k)

/-- Theorem 1.2. Thresholds on the full exterior and with a spatial margin.
The last two clauses include localization below 2R and the endpoint
distinctions from the proof and discussion in Section 12. -/
def Goal.theorem_1_2 : Prop :=
    ∀ {d : ℕ} (Ω K : Set (Vec d)), SmoothDomain Ω → IsCompact K → K ⊆ Ω →
    Convex ℝ K → (interior K).Nonempty → ∀ b : ℝ, 0 < b →
    let B := flat Ω
    let W := B.D \ K
    let L := Metric.diam K
    let R := radius K
    let T := fullTime b
    let Tᵣ := fullTime R
    (∀ n : ℕ, 0 < n →
      (Free B b (Ω \ K) n ↔ L < T) ∧
      (AllBalls B b (J b ×ˢ (Ω \ K)) n ↔ L < T ∧ Tᵣ ≤ T) ∧
      (WithMargin B b W n ↔ Tᵣ < T)) ∧
    (T < Tᵣ → ∃ A ⊆ interior K, IsCompact A ∧
      ∀ k : ℕ, Massive B b (B.D \ interior K) A k) ∧
    (T = Tᵣ →
      (∀ W₀, Margin B.D W W₀ → ∀ k : ℕ, Massive B b (closure W₀) B.D k) ∧
      (L < Tᵣ → ∀ n : ℕ, 0 < n →
        (∀ M : ℝ, 0 ≤ M → ∃ b' ∈ Ioo 0 b, OneBall B b' (J b' ×ˢ (Ω \ K)) n M) ∧
        MonotoneOn (timeOne B (Ω \ K) n) (Ici 0) ∧
        Tendsto (timeOne B (Ω \ K) n) atTop (𝓝 (ENNReal.ofReal Tᵣ))))

/-- Theorem 2.4. The strict wall alternative is local to G. The weak
displacement equivalence is made only for G empty. -/
def Goal.theorem_2_4 : Prop :=
    ∀ {d : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X]
      [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
      [ChartedSpace (Vec d) X] [IsManifold (Iₑ d) ∞ X]
      (B : Body d X), Admissible B → WeakWall B →
    ∀ b : ℝ, 0 < b → ∀ W G : Set (ℝ × X),
    RelOpen (volumeBase B b) W → RelOpen (wallBase B b) G →
    (∀ z ∈ G, WallCurvature B z.2 true ∨ ExposedEuclidean B z.2) →
    (∀ n : ℕ, 0 < n → (Moving B b W G ↔ MovingEnergy B b W G n)) ∧
    (G = ∅ → ∀ n : ℕ, 0 < n → (Moving B b W G ↔
      ∃ W₀, Margin (volumeBase B b) W W₀ ∧ AllBalls B b W₀ n)) ∧
    (Moving B b W G →
      ∃ W₀ G₀, Margin (volumeBase B b) W W₀ ∧ Margin (wallBase B b) G G₀ ∧
      ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 ≤ M → ∀ n : ℕ, 0 < n → ∀ V : Potential X n,
        InBall B b M V → HasTraces B b V ∧ EEstimate B b W₀ G₀ V (upperCost C M) ∧
          (G = ∅ → XEstimate B b W₀ V (upperCost C M))) ∧
    (¬ Moving B b W G → ∀ Z ⊆ W, IsCompact Z → ∀ Z' ⊆ G, IsCompact Z' →
      ∃ σ : ℝ, 0 < σ ∧ ∃ V u, Invisible B (b + σ) (Z ∪ Z') V u)

/-- Theorem 13.1. Finite half-time criterion, both worst full times with
absolute additive remainders, and the lower bound for every tube width. -/
def Goal.theorem_13_1 : Prop :=
    (∀ W : Set (Vec 2), RelOpen disk.D W → IsPreconnected W →
      (beta disk W < ⊤ ↔ (W ∩ Metric.sphere 0 1).Nonempty ∧
        (0 : Vec 2) ∈ interior (convexHull ℝ W))) ∧
    (∃ C a₀ : ℝ, 0 < C ∧ 0 < a₀ ∧ a₀ ≤ 1 ∧ ∀ a ∈ Ioo 0 a₀,
      WithinTime a C (sSup ((fun W ↦ fullTime (beta disk W)) '' windows a)) ∧
      ∀ n : ℕ, 0 < n →
        WithinTime a C (sSup ((fun W ↦ timeAll disk W n) '' windows a)) ∧
        ∀ e : Vec 2, ‖e‖ = 1 → ∀ r ∈ Ioc 0 a,
          ENNReal.ofReal (Real.pi / a - C) ≤ timeAll disk (tube a r e) n)

/-- Theorem 14.1. The sign and arbitrary positive period precede the large
bound. The energy version allows normal measurement on the whole wall. -/
def Goal.theorem_14_1 : Prop :=
    ∀ {d : ℕ} (Ω : Set (Vec d)), SmoothDomain Ω →
    ∀ b θ σ P : ℝ, 0 < b → θ ∈ Ioo 0 1 → (σ = 1 ∨ σ = -1) → 0 < P →
    let B := flat Ω
    (∀ O ⊆ Ω, IsOpen O → (∃ x r, 0 < r ∧ Metric.ball x r ⊆ Ω \ closure O) →
      CostLower Ω b θ σ P (fun V ↦ price (XEstimate B b (J b ×ˢ O) (scalar V)))) ∧
    (∀ W G : Set (ℝ × Vec d), RelOpen (J b ×ˢ B.D) W → G ⊆ J b ×ˢ frontier B.D →
      NullMeasurableSet G (slab B.area b) →
      (∃ x r, 0 < r ∧ Metric.ball x r ⊆ Ω ∧ Disjoint W (J b ×ˢ Metric.ball x r)) →
      CostLower Ω b θ σ P (fun V ↦ price (EEstimate B b W G (scalar V))))

end RobustWave
