module

public import Solution.HalfSpace
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Flatten a regular level by replacing the coordinate along a transverse direction. The new first coordinate increases inwards. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {m : ℕ} {ρ : Vec (m+1) → ℝ} {a : Vec (m+1)}
local notation "V" => Vec (m+1)

theorem transverse_vector {l : V →L[ℝ] ℝ} (hl : l ≠ 0) :
    ∃ w : V, w 0 = 1 ∧ l w ≠ 0 := by
  by_cases h : l (axis 0) = 0
  · obtain ⟨v,hv⟩ : ∃ v, l v ≠ 0 := by
      by_contra! hf
      exact hl (ContinuousLinearMap.ext hf)
    refine ⟨v + (1 - v 0) • axis 0,?_,by simp [h,hv]⟩
    simp [axis]
  exact ⟨axis 0,by simp [axis],h⟩

def flatten (ρ : V → ℝ) (w x : V) := x - (ρ x + x 0) • w

theorem flatten_zero {w : V} (hw : w 0 = 1) (x : V) : flatten ρ w x 0 = -ρ x := by
  simp [flatten,hw]

theorem flatten_smooth (h : ContDiff ℝ ∞ ρ) (w : V) : ContDiff ℝ ∞ (flatten ρ w) :=
  contDiff_id.sub ((h.add (EuclideanSpace.proj 0 : V →L[ℝ] ℝ).contDiff).smul contDiff_const)

theorem flatten_deriv (h : ContDiff ℝ ∞ ρ) (w x v : V) :
    fderiv ℝ (flatten ρ w) x v = v - (fderiv ℝ ρ x v + v 0) • w := by
  have h₀ := (h.differentiable (by simp) x).hasFDerivAt.add
    (EuclideanSpace.proj 0 : V →L[ℝ] ℝ).hasFDerivAt
  have hd := (hasFDerivAt_id (𝕜 := ℝ) x).sub (h₀.smul_const w)
  rw [show flatten ρ w = _ from (rfl : flatten ρ w = fun z ↦ id z - (ρ z + z 0) • w)]
  erw [hd.fderiv]
  rfl

theorem flatten_inj (h : ContDiff ℝ ∞ ρ) {w : V} (hw : w 0 = 1) {x : V}
    (hn : fderiv ℝ ρ x w ≠ 0) : Function.Injective (fderiv ℝ (flatten ρ w) x) := by
  intro u v he
  have hz : fderiv ℝ (flatten ρ w) x (u-v) = 0 := by rw [map_sub,he,sub_self]
  rw [flatten_deriv h,sub_eq_zero] at hz
  let r := fderiv ℝ ρ x (u-v) + (u-v) 0
  have h₀ : (u-v) 0 = r := by
    have ha := congrArg (fun z : V ↦ z 0) hz
    simpa [hw,r] using ha
  have h₁ : fderiv ℝ ρ x (u-v) = 0 := by unfold r at h₀; linarith
  have h₂ : fderiv ℝ ρ x (u-v) = r * fderiv ℝ ρ x w :=
    (congrArg (fderiv ℝ ρ x) hz).trans (map_smul _ r w)
  have h₃ : r = 0 := (mul_eq_zero.mp (h₂.symm.trans h₁)).resolve_right hn
  change _ = r • w at hz
  rw [h₃,zero_smul] at hz
  exact sub_eq_zero.mp hz

theorem regular_chart {Φ : V → V} (h : ContDiff ℝ ∞ Φ)
    (hinj : Function.Injective (fderiv ℝ Φ a)) :
    ∃ e : OpenPartialHomeomorph V V, ⇑e = Φ ∧ a ∈ e.source ∧
      ∀ x ∈ e.source, Function.Injective (fderiv ℝ Φ x) → ContDiffAt ℝ ∞ e.symm (Φ x) := by
  let L (x : V) (hx : Function.Injective (fderiv ℝ Φ x)) : V ≃L[ℝ] V :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ Φ x).toLinearMap hx).toContinuousLinearEquiv
  have hd (x : V) (hx : Function.Injective (fderiv ℝ Φ x)) :
      HasFDerivAt Φ (L x hx : V →L[ℝ] V) x := (h.differentiable (by simp) x).hasFDerivAt
  let e := h.contDiffAt.toOpenPartialHomeomorph Φ (hd a hinj) (by simp)
  refine ⟨e,rfl,ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _,?_⟩
  intro x hx hx'
  change ContDiffAt ℝ ∞ e.symm (e x)
  apply e.contDiffAt_symm (e.map_source hx) (f₀' := L x hx') <;> rw [e.left_inv hx]
  · exact hd x hx'
  · exact h.contDiffAt

theorem level_chart (h : ContDiff ℝ ∞ ρ) (ha : fderiv ℝ ρ a ≠ 0)
    {s : Set V} (hs : s ∈ 𝓝 a) :
    ∃ e : OpenPartialHomeomorph V V, a ∈ e.target ∧ e.target ⊆ s ∧
      (∀ x ∈ e.target, ContDiffAt ℝ ∞ e.symm x) ∧
      (∀ y ∈ e.source, ContDiffAt ℝ ∞ e y) ∧ (∀ y ∈ e.source, ρ (e y) = -y 0) := by
  obtain ⟨w,hw,h₀⟩ := transverse_vector ha
  obtain ⟨e,he,he',hi⟩ := regular_chart (flatten_smooth h w) (flatten_inj h hw h₀)
  have hn : ∀ᶠ x in 𝓝 a, fderiv ℝ ρ x w ≠ 0 :=
    ((h.continuous_fderiv (by simp)).clm_apply continuous_const).continuousAt.eventually_ne h₀
  obtain ⟨U,hU,hop,hma⟩ := mem_nhds_iff.mp (inter_mem hs hn)
  refine ⟨(e.restrOpen U hop).symm,⟨he',hma⟩,fun x hx ↦ (hU hx.2).1,?_,?_,?_⟩
  · intro x _
    change ContDiffAt ℝ ∞ e x
    rw [he]
    exact (flatten_smooth h w).contDiffAt
  · intro y hy
    have hx : e.symm y ∈ e.source ∩ U := (e.restrOpen U hop).map_target hy
    have h' := hi _ hx.1 (flatten_inj h hw (hU hx.2).2)
    rw [← he,e.right_inv (show y ∈ e.target from hy.1)] at h'
    exact h'
  · intro y hy
    change ρ (e.symm y) = _
    have h' := flatten_zero (ρ := ρ) hw (e.symm y)
    rw [← he,e.right_inv (show y ∈ e.target from hy.1)] at h'
    exact (neg_eq_iff_eq_neg.mp h'.symm)

end RobustWave
