module

public import Solution.Rellich
public import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum

/-! Dirichlet eigenmodes for 1−Δ_g on the genuine L² quotient. The variational identity and the duality against the audited smooth core are both retained. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p x : X} {y : Vec d}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : X → E} {f : Vec d → E}
variable [IsManifold (Iₑ d) ∞ X]

variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

variable {hB : Admissible B} {u v w : X → Vec n}


theorem hilbert_inner_ext {G ι : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (e : HilbertBasis ι ℝ G) {x y : G} (h : ∀ i, ⟪e i,x⟫ = ⟪e i,y⟫) : x = y := by
  apply e.repr.injective
  apply lp.ext
  funext i
  rw [e.repr_apply_apply,e.repr_apply_apply,h]

structure Modes (hB : Admissible B) (n : ℕ) where
  idx : Set (Lp (Vec n) 2 B.vol)
  b : HilbertBasis idx ℝ (Lp (Vec n) 2 B.vol)
  κ : idx → ℝ
  U : idx → H₀ hB n
  pos : ∀ i, 0 < κ i
  val : ∀ i, H₀.value hB n (U i) = b i
  variational : ∀ i v, ⟪U i,v⟫ = κ i * ⟪b i,H₀.value hB n v⟫

theorem modes_nonempty (hB : Admissible B) (n : ℕ) : Nonempty (Modes hB n) := by
  let A : H₀ hB n →L[ℝ] H₀ hB n →L[ℝ] ℝ := innerSL ℝ
  have hA (u v : H₀ hB n) : A u v = ⟪u,v⟫ := rfl
  have h : IsCoercive A := by
    refine ⟨1,one_pos,fun v ↦ ?_⟩
    rw [one_mul,hA,real_inner_self_eq_norm_sq,sq]
  have hs (u v) : A u v = A v u := by rw [hA,hA,real_inner_comm]
  obtain ⟨s,b,k,u,he,hk,_,hu,hv,_⟩ :=
    h.exists_hilbertBasis_forall_apply_eq_smul_inner (H₀.compact hB n) (H₀.dense_value hB n) hs
  exact ⟨⟨s,b,k,u,hk,(fun i ↦ by rw [he,hu]),fun i v ↦ by rw [← hA,hv,hu,he]⟩⟩

namespace Modes

variable (D : Modes hB n)
local notation "L" => Lp (Vec n) 2 B.vol
local notation "T" => H₀.value hB n

theorem norm_sq (i : D.idx) : ‖D.U i‖^2 = D.κ i := by
  rw [← real_inner_self_eq_norm_sq,D.variational,D.val,real_inner_self_eq_norm_sq,
    D.b.orthonormal.norm_eq_one,one_pow,mul_one]

theorem ge_one (i : D.idx) : 1 ≤ D.κ i := by
  have h := H₀.value_le (D.U i)
  rw [D.val,D.b.orthonormal.norm_eq_one] at h
  rw [← D.norm_sq]
  exact one_le_pow₀ h

/-- Shifted frequency. No strict positivity of the unshifted eigenvalue is needed. -/
def freq (i : D.idx) := Real.sqrt (D.κ i)

theorem freq_pos (i : D.idx) : 0 < D.freq i := Real.sqrt_pos.mpr (D.pos i)

theorem freq_sq (i : D.idx) : D.freq i ^ 2 = D.κ i := Real.sq_sqrt (D.pos i).le

theorem freq_ge_one (i : D.idx) : 1 ≤ D.freq i :=
  Real.le_sqrt_of_sq_le (by rw [one_pow]; exact D.ge_one i)

theorem core_form (i : D.idx) (u : Core hB n) :
    ⟪D.b i,u.shifted⟫ = D.κ i * ⟪D.b i,Core.valL hB n u⟫ := by
  have h := D.variational i (Core.embed hB n u)
  rwa [H₀.inner_embed,D.val,H₀.value_embed] at h

theorem core_lap (i : D.idx) (u : Core hB n) :
    ⟪D.b i,u.lapL⟫ = (1 - D.κ i) * ⟪D.b i,Core.valL hB n u⟫ := by
  have h := D.core_form i u
  rw [Core.shifted,inner_sub_right] at h
  linarith

end Modes

end RobustWave
