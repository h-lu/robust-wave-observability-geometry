module

public import Solution.Repair

/-! Integer periods of the two phases. All derivative and quotient identities preserve the period, including at points where we use total division. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Layer
variable {E : Type*} {A B : E → ℝ} {p q r s : ℤ}

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b : E → ℝ} {u v : E} {f g : Field E} {K : Set E}
local notation "Sm" => ContDiff ℝ ∞

open Function

theorem X_period {w : E → E} (hw : Periodic w u) (ha : Periodic a u) :
    Periodic (X w a) u := by
  intro x
  simp only [X,δ,hw x,← fderiv_comp_add_right u,ha.funext]

theorem δ_period (ha : Periodic a u) (v : E) : Periodic (δ v a) u :=
  X_period (w := fun _ ↦ v) (fun _ ↦ rfl) ha

theorem Repair.period (C : Repair E) (hw : Periodic C.w u) (hh : Periodic C.h u)
    (hf : Periodic C.F u) :
    Periodic C.D u ∧ Periodic C.ψ u ∧ Periodic C.r₀ u := by
  have hp {a : E → ℝ} (ha : Periodic a u) : Periodic (a^2) u :=
    by rw [sq]; exact ha.mul ha
  have h₁ : Periodic C.h₁ u := X_period hw hh
  have h₂ : Periodic C.h₂ u := X_period hw h₁
  have h₃ : Periodic C.h₃ u := X_period hw h₂
  have hd : Periodic C.D u := (((hp hh).add (hp h₁)).add (hp h₂)).add (hp h₃)
  have e₃ : Periodic C.r₃ u := (hf.mul h₃).div hd
  have e₂ : Periodic C.r₂ u := ((hf.mul h₂).div hd).sub (X_period hw e₃)
  have e₁ : Periodic C.r₁ u := ((hf.mul h₁).div hd).sub (X_period hw e₂)
  exact ⟨hd,((hh.mul e₁).add (h₁.mul e₂)).add (h₂.mul e₃),
    ((hf.mul hh).div hd).sub (X_period hw e₁)⟩

def shift (p q : ℤ) : Point E := (0,p*(2*Real.pi),q*(2*Real.pi))

omit [NormedSpace ℝ E] in
theorem lift_period (a : E → ℝ) (p q : ℤ) : Periodic (lift a) (shift p q) :=
  fun z ↦ by simp [shift,lift]

omit [NormedSpace ℝ E] in
theorem mode_period (r s p q : ℤ) : Periodic (mode (E := E) r s) (shift p q) := by
  intro z
  have he : arg r s (z+shift p q) = arg r s z + ((r*p+s*q : ℤ):ℝ)*(2*Real.pi) := by
    simp [arg,shift]
    ring
  unfold mode
  rw [he,Real.cos_add_int_mul_two_pi]

theorem Series.period {k : ℤ} (h : Series K k f) (p q : ℤ) : Periodic f (shift p q) := by
  induction h with
  | term r s => exact (lift_period _ _ _).mul (mode_period r s p q)
  | add _ _ ha hb => exact ha.add hb

def cell (K : Set E) := K ×ˢ Icc 0 (2*Real.pi) ×ˢ Icc 0 (2*Real.pi)

omit [NormedSpace ℝ E] in
theorem cell_compact (h : IsCompact K) : IsCompact (cell K) :=
  h.prod (isCompact_Icc.prod isCompact_Icc)

omit [NormedSpace ℝ E] in
theorem shift_cell {z : Point E} (h : z.1 ∈ K) : ∃ p q, z - shift p q ∈ cell K := by
  have hp : 0 < 2 * Real.pi := by positivity
  obtain ⟨p,hp',_⟩ := existsUnique_sub_zsmul_mem_Ico hp z.2.1 0
  obtain ⟨q,hq',_⟩ := existsUnique_sub_zsmul_mem_Ico hp z.2.2 0
  simp only [zero_add,zsmul_eq_mul] at hp' hq'
  exact ⟨p,q,by simpa [shift] using h,Ico_subset_Icc_self hp',Ico_subset_Icc_self hq'⟩

end Layer

end RobustWave
