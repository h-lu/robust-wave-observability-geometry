module

public import Solution.RepairSupport
public import Solution.Contraction
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Finite strictly spanning perturbations of the contact directions in the light star. Each perturbed segment has a controlled tube in the prescribed open set. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace StarFront
open Metric NormedSpace Real
variable {d : ℕ} {K O D : Set (Vec d)} {p v w x y : Vec d}
    {a b c q r s t : ℝ}

def Valid (K : Set (Vec d)) (p : Vec d) (b a : ℝ) (v : Vec d) :=
  ‖v‖ = 1 ∧ ∃ u ∈ contacts K p, (b+3*a) * dist v u < a

theorem positive (hK : IsCompact K) (hne : K.Nonempty)
    (hp : K ⊆ closedBall p (radius K)) (hb : 0 < b) (hr : b ≤ radius K) (ha : 0 < a)
    (hx : ‖x‖ = 1) :
    ∃ v, Valid K p b a v ∧ 0 < ⟪v,x⟫ := by
  obtain ⟨u,hu,hux⟩ := contact_direction hK hne hp (hb.trans_le hr) (innerSL ℝ x)
  have hx₀ : 0 ≤ ⟪u,x⟫ := by rw [real_inner_comm]; exact hux
  let f := fun t : ℝ ↦ u + t • x
  have hf : Continuous f := by unfold f; fun_prop
  have heu : f 0 = u := by simp [f]
  have hu₁ : ‖u‖ = 1 := hu.1
  have hun : ‖f 0‖ ≠ 0 := by simp [heu,hu₁]
  have ht : ContinuousAt (fun t ↦ (b+3*a)*dist (normalize (f t)) u) 0 :=
    continuousAt_const.mul (((hf.norm.continuousAt.inv₀ hun).smul hf.continuousAt).dist
        continuousAt_const)
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), (b+3*a)*dist (normalize (f t)) u < a :=
    (ht.eventually (gt_mem_nhds (by
      simp [heu,normalize_eq_self_of_norm_eq_one hu₁,ha]))).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht',ht₀⟩ := (hh.and self_mem_nhdsWithin).exists
  have ht₁ : 0 < t := ht₀
  have hfx : 0 < ⟪f t,x⟫ := by
    rw [show f t = u+t • x from rfl,inner_add_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq,hx]
    linarith
  have hn : f t ≠ 0 := fun e ↦ by simp [e] at hfx
  exact ⟨normalize (f t),⟨norm_normalize hn,u,hu,ht'⟩,by
    rw [NormedSpace.normalize,real_inner_smul_left]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hn)) hfx⟩

theorem segment (hc : Convex ℝ K) (hp : p ∈ K) (hb : 0 < b) (hr : b ≤ radius K)
    (hv : Valid K p b a v) (hs : s ∈ Icc 0 (b+3*a)) :
    ∃ y ∈ K, dist (p + s • v) y < 4*a := by
  obtain ⟨_,u,hu,hvu⟩ := hv
  let m := min s (radius K)
  have hm : m ∈ Icc 0 (radius K) := ⟨le_min hs.1 (hb.trans_le hr).le,min_le_right ..⟩
  have hp' : 0 ≤ s - m := sub_nonneg.mpr (min_le_left ..)
  have hm' : s - m ≤ 3*a := by
    have ha : 0 < a :=
      (mul_nonneg (hs.1.trans hs.2) dist_nonneg).trans_lt hvu
    exact sub_le_iff_le_add.mpr (by unfold m; rw [add_min]; exact le_min (by linarith) (by linarith [hs.2]))
  refine ⟨_,contact_segment hc hp hu (hb.trans_le hr) hm,?_⟩
  rw [dist_add_left]
  apply (dist_triangle _ (s • u) _).trans_lt
  rw [dist_smul₀,Real.norm_of_nonneg hs.1,dist_eq_norm (s • u),← sub_smul,norm_smul,
    Real.norm_of_nonneg hp',hu.1,mul_one]
  linarith [mul_le_mul_of_nonneg_right hs.2 (dist_nonneg (x := v) (y := u))]

theorem directions (hK : IsCompact K) (hne : K.Nonempty)
    (hp : K ⊆ closedBall p (radius K)) (hb : 0 < b) (hr : b ≤ radius K) (ha : 0 < a) :
    ∃ (A : Finset (Vec d)) (q : ℝ), 0 < q ∧ (∀ v ∈ A, Valid K p b a v) ∧
      ∀ x : Vec d, x ≠ 0 → ∃ v ∈ A, ‖x‖ < q * ⟪v,x⟫ := by
  classical
  let I := {r : Vec d × ℝ // Valid K p b a r.1 ∧ 0 < r.2}
  let U := fun i : I ↦ {x | (1:ℝ) < i.val.2 * ⟪i.val.1,x⟫}
  have ho i : IsOpen (U i) := isOpen_lt continuous_const (by fun_prop)
  have hu : sphere (0 : Vec d) 1 ⊆ ⋃ i, U i := by
    intro x hx
    obtain ⟨v,hv,hx'⟩ := positive hK hne hp hb hr ha (show ‖x‖ = 1 by simpa using hx)
    exact mem_iUnion.mpr ⟨⟨(v,2/⟪v,x⟫),hv,by positivity⟩,
      show 1 < 2/⟪v,x⟫ * ⟪v,x⟫ by rw [div_mul_cancel₀ _ hx'.ne']; norm_num⟩
  obtain ⟨s,hs⟩ := (isCompact_sphere (0 : Vec d) 1).elim_finite_subcover U ho hu
  obtain ⟨r,hr'⟩ := (s.finite_toSet.image (fun i ↦ i.val.2)).bddAbove
  refine ⟨s.image (fun i ↦ i.val.1),max r 1,lt_of_lt_of_le zero_lt_one (le_max_right ..),?_,?_⟩
  · intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    exact i.property.1
  intro x hx
  have hm : normalize x ∈ sphere (0 : Vec d) 1 := by simp [norm_normalize hx]
  obtain ⟨i,hi,hh⟩ := mem_iUnion₂.mp (hs hm)
  have hq : i.val.2 ≤ max r 1 := (hr' (mem_image_of_mem _ hi)).trans (le_max_left ..)
  change 1 < i.val.2 * ⟪i.val.1,normalize x⟫ at hh
  have hh' := mul_lt_mul_of_pos_right hh (norm_pos_iff.mpr hx)
  rw [one_mul,mul_assoc,mul_comm _ ‖x‖,← real_inner_smul_right,norm_smul_normalize] at hh'
  have ht := pos_of_mul_pos_right ((norm_nonneg x).trans_lt hh') i.property.2.le
  exact ⟨_,Finset.mem_image_of_mem _ hi,hh'.trans_le (mul_le_mul_of_nonneg_right hq ht.le)⟩

end StarFront

end RobustWave
