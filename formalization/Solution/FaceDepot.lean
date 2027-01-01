module

public import Solution.BandFall

/-! Each face has compact coordinate patches with a uniform Lipschitz bound for the entire envelope. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays

open Metric
open scoped NNReal
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p : X} {x y u v w : Vec d} {s t : ℝ}

open Real Lorentz.Repair
local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
local notation:max "Reg" n:max => ContMDiff (Iₛ n) 𝓘(ℝ,ℝ) ∞
variable {b l a μ k σ : ℝ} {j : ℕ} {q : ℝ × X} {g : ℝ × X → ℝ}
  {E : Set (ℝ × X)} {o : X} {stat : Prop} {G : Front B b E o stat}
variable {ι : Type*} {R : Scale ι} {W : Weight R} {T : Track d X W}
  {D L M N : ι → ℝ} {c : Bool} {e : ℤ}
open Divide Optics Waves
open scoped Classical
open Select (ColumnIndex)
variable {r : X → ℝ} {A : MassLaw d X} {f : ℝ × X → ℝ}
  {z z₁ z₂ : Site d} {n m w : ℕ} {J₀ : ℝ} {p₀ : Fuel} {q₀ q₁ : ℝ × X}


structure Depot (G : Front B b E o stat) (r : X → ℝ) (A : MassLaw d X) where
  f : ℝ × X → ℝ
  member : f ∈ G.faces
  C : Scene B r f A
  P : C.Panel
  L : ℝ
  cap : ℝ
  τ : ℝ
  lip_pos : 1 ≤ L
  bound : 1 ≤ cap
  pos : 0 < τ
  limit : τ ≤ P.rad/2
  narrow : L*τ ≤ 1/2
  top : ∀ q ∈ P.outer, G.depth q ≤ cap
  lip : ∀ q ∈ P.outer, ∀ q' ∈ P.outer,
    |G.depth q-G.depth q'| ≤ L*dist (coord (d:=d) C.p q) (coord (d:=d) C.p q')

namespace Scene.Panel
variable (G : Front B b E o stat) {C : Scene B r f A} (P : C.Panel)
variable [IsManifold (Iₑ d) ∞ X]

theorem lipschitz :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ q ∈ P.outer, ∀ q' ∈ P.outer,
      |G.depth q-G.depth q'| ≤ L*dist (coord (d:=d) C.p q) (coord (d:=d) C.p q') := by
  have hs (g : G.faces) : ContDiffOn ℝ ∞ (localField (d:=d) C.p g.val) (closedBall C.o P.rad) :=
    fun _ hz ↦ (local_regular (P.target hz) (G.smooth g g.property _)).contDiffWithinAt
  choose K hK using fun g ↦ (hs g).exists_lipschitzOnWith (by simp)
    (convex_closedBall ..) (isCompact_closedBall ..)
  let L : ℝ := 1+∑ g, (K g:ℝ)
  have hl : 1 ≤ L := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have ht (x) (hx : x ∈ P.outer) (y) (hy : y ∈ P.outer) :
      G.depth x - G.depth y ≤ L*dist (coord (d:=d) C.p x) (coord (d:=d) C.p y) := by
    obtain ⟨g,hg,he⟩ := G.attains x
    let v : G.faces := ⟨g,hg⟩
    have hh := (hK v).dist_le_mul _ hx.2 _ hy.2
    have hv : (K v:ℝ) ≤ L := by
      have hu := Finset.single_le_sum (f:=fun i ↦ (K i:ℝ))
        (fun _ _ ↦ by positivity) (Finset.mem_univ v)
      unfold L; linarith
    have hu := hh.trans (mul_le_mul_of_nonneg_right hv dist_nonneg)
    rw [Real.dist_eq,show localField (d:=d) C.p v.val (coord (d:=d) C.p x) = g x from
        congrArg g (decode_coord hx.1),
      show localField (d:=d) C.p v.val (coord (d:=d) C.p y) = g y from congrArg g (decode_coord hy.1)] at hu
    linarith [G.bound g hg y,(abs_le.mp hu).1]
  refine ⟨L,hl,fun x hx y hy ↦ abs_le.mpr ⟨?_,ht x hx y hy⟩⟩
  rw [dist_comm]
  linarith [ht y hy x hx]

theorem depot (hf : f ∈ G.faces) :
    ∃ U : Depot G r A, U.f = f ∧ U.P.inner = P.inner := by
  obtain ⟨L,hl,hh⟩ := P.lipschitz G
  obtain ⟨D,hD⟩ := (P.compact.image G.cont).bddAbove
  let τ := min (P.rad/2) (1/2/L)
  have hp : 0 < L := by linarith
  have ht : 0 < τ := by have := P.radius; unfold τ; positivity
  have hm := min_le_right (P.rad/2) (1/2/L)
  have hu : L*τ ≤ 1/2 := by rw [mul_comm]; exact (le_div_iff₀ hp).mp hm
  exact ⟨⟨f,hf,C,P,L,max 1 D,τ,hl,le_max_left ..,ht,min_le_left ..,hu,
    fun q hq ↦ (hD (mem_image_of_mem _ hq)).trans (le_max_right ..),hh⟩,rfl,rfl⟩

end Scene.Panel

end Rays

end RobustWave
