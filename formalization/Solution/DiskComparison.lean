module

public import Solution.RadialEstimate

/-! The two maximum comparisons of §13.2 for a region bounded by the observed path and an affine sublevel. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace DiskUpper
open Metric
variable {W G : Set (Vec 2)} {F : Set (ℝ × Vec 2)} {z : ℝ × Vec 2} {x v : Vec 2}
    {b t H a : ℝ} {S : ℝ × Vec 2 → ℝ}

theorem Contact.compare (c : Contact W b F) {l r : ℝ} (hl : -b ≤ l) (hr : r ≤ b)
    (ho : IsOpen G) (hg : ∀ y ∈ G, ‖y‖ < 1)
    (hc : Continuous S)
    (hedge : ∀ y ∈ frontier G, y ∉ W → ∀ u ∈ Icc l r, S (u,y) ≤ 0)
    (hface : ∀ z ∈ F, z.2 ∈ G → z.1 = l ∨ z.1 = r → S z ≤ 0)
    (hd : ∀ z, ContDiffAt ℝ 2 S z) (hp : ∀ z, Light S z)
    (hz : z ∈ F) (ht : z.1 ∈ Icc l r) (hx : z.2 ∈ G) : S z ≤ 0 := by
  let K := Icc l r ×ˢ closure G
  have hK : IsCompact (F ∩ K) := c.compact.inter_right (isClosed_Icc.prod (isClosed_closure (s := G)))
  have hz' : z ∈ F ∩ K := ⟨hz,ht,subset_closure hx⟩
  obtain ⟨w,hw,hm⟩ := hK.exists_isMaxOn ⟨z,hz'⟩ hc.continuousOn
  by_contra! h
  have hw0 := h.trans_le (hm hz')
  have hwG : w.2 ∈ G := by
    by_contra h
    have hfr : w.2 ∈ frontier G := ⟨hw.2.2,fun h' ↦ h (interior_subset h')⟩
    exact hw0.not_ge (hedge _ hfr (c.inside hw.1).2.2 w.1 hw.2.1)
  have ht' : w.1 ∈ Ioo l r :=
    ⟨hw.2.1.1.lt_of_ne (fun h ↦ hw0.not_ge (hface w hw.1 hwG (.inl h.symm))),
     hw.2.1.2.lt_of_ne (fun h ↦ hw0.not_ge (hface w hw.1 hwG (.inr h)))⟩
  have hu : K ∈ 𝓝 w := prod_mem_nhds (Icc_mem_nhds ht'.1 ht'.2)
    (mem_of_superset (ho.mem_nhds hwG) subset_closure)
  have hmax : IsLocalMaxOn S F w := by
    have h := hm.isLocalMaxOn
    unfold IsLocalMaxOn at *
    rwa [inter_comm,nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds hu)] at h
  exact c.no_max hw.1 ⟨hl.trans_lt ht'.1,ht'.2.trans_le hr⟩ (hd w) hmax
    (fun h ↦ False.elim ((hg _ hwG).ne h)) (hp w)

/-- First comparison, with unit time buffer. -/
theorem Contact.quadratic_depth (c : Contact W b F) (ho : IsOpen G)
    (hg : ∀ y ∈ G, ‖y‖ < 1) (hH : 0 < H)
    (L : Vec 2 →L[ℝ] ℝ) (q : ℝ)
    (hl : ∀ y ∈ frontier G, y ∉ W → q + L y ≤ 0)
    (hm : ∀ y ∈ G, q + L y ≤ H)
    (hz : z ∈ F) (ht : |z.1| ≤ b-1) (hx : z.2 ∈ G) :
    q + L z.2 ≤ 4 * H * (1-‖z.2‖^2) := by
  let S := fun w : ℝ × Vec 2 ↦ q + L w.2 - 4*H*(1-‖w.2‖^2) - 2*H*(w.1-z.1)^2
  have he (w : ℝ × Vec 2) (v : Vec 2) (hv : ‖v‖ = 1) :
      ∃ d, Along S w (1,v) d (4*H) := by
    let e : ℝ × Vec 2 := (1,v)
    have hh := (((Along.const w e q).add (Along.spatial L w e)).sub
      (((Along.const w e 1).sub (Along.normSquare w e)).const_mul (4*H))).sub
        ((((Along.time w e).sub (Along.const w e z.1)).sq).const_mul (2*H))
    refine ⟨_,hh.eq rfl ?_⟩
    dsimp only [e]
    rw [hv]
    ring
  have hd (w : ℝ × Vec 2) : ContDiffAt ℝ 2 S w :=
    (he w (axis 0) (by simp [axis])).choose_spec.reg
  have hs : S z ≤ 0 := by
    apply c.compare (l := z.1-1) (r := z.1+1) (by linarith [(_root_.abs_le.mp ht).1])
      (by linarith [(_root_.abs_le.mp ht).2]) ho hg (continuous_iff_continuousAt.mpr fun w ↦
        (hd w).continuousAt) _ _ hd _ hz (by constructor <;> linarith) hx
    · intro y hy h u _
      have hn : ‖y‖ ≤ 1 := mem_disk.mp
        (closure_minimal (fun x h ↦ mem_disk.mpr (hg _ h).le) disk_isClosed hy.1)
      have h1 : 0 ≤ 1-‖y‖^2 := by nlinarith [norm_nonneg y]
      exact sub_nonpos.mpr ((sub_nonpos.mpr ((hl y hy h).trans
        (mul_nonneg (by positivity) h1))).trans (by positivity))
    · intro w _ hwh h
      have hn : 0 ≤ 1-‖w.2‖^2 := by nlinarith [hg _ hwh,norm_nonneg w.2]
      have h1 : (w.1-z.1)^2 = 1 := by rcases h with h | h <;> rw [h] <;> ring
      dsimp only [S]
      rw [h1]
      linarith [hm _ hwh,mul_nonneg hH.le hn]
    · intro w v hv
      exact (he w v hv).choose_spec.second.symm ▸ (by positivity : 0 < 4*H)
  simpa [S,sub_nonpos] using hs

theorem Contact.exp_depth (c : Contact W b F) (ho : IsOpen G)
    (hg : ∀ y ∈ G, ‖y‖ < 1) (hH : 0 < H)
    (L : Vec 2 →L[ℝ] ℝ) (q : ℝ)
    (hl : ∀ y ∈ frontier G, y ∉ W → q + L y ≤ 0)
    (hm : ∀ y ∈ G, q + L y ≤ H)
    (hz : z ∈ F) (ht : |z.1| ≤ b-2) (hx : z.2 ∈ G) :
    q + L z.2 ≤ H * depthFactor b z.1 * (1-‖z.2‖) := by
  have hb : 2 ≤ b := by linarith [abs_nonneg z.1]
  let α := 1-1/b
  let k := 1-1/(2*b)
  let P := depthProfile (b-1) α k
  let S := fun w : ℝ × Vec 2 ↦ q + L w.2 - 16*H * P w
  obtain ⟨_,hk,hα⟩ := parameters hb
  have hk' : k ∈ Ioo (0:ℝ) 1 := ⟨by unfold k; linarith [hk.1],hk.2⟩
  have hd (w : ℝ × Vec 2) : ContDiffAt ℝ 2 S w :=
    (contDiffAt_const.add (L.contDiff.comp contDiff_snd).contDiffAt).sub
      (contDiffAt_const.mul (depth_regular hk' (b-1) α w))
  have hs : S z ≤ 0 := by
    apply c.compare (l := -(b-1)) (r := b-1) (by linarith) (by linarith) ho hg
      (continuous_iff_continuousAt.mpr fun w ↦ (hd w).continuousAt) _ _ hd _ hz
      (_root_.abs_le.mp (by linarith)) hx
    · intro y hy h u _
      have hn : ‖y‖ ≤ 1 := mem_disk.mp
        (closure_minimal (fun x h ↦ mem_disk.mpr (hg _ h).le) disk_isClosed hy.1)
      have h1 : 0 ≤ 1-‖y‖^2 := by nlinarith [norm_nonneg y]
      have h2 := (div_nonneg h1 (by norm_num : (0:ℝ) ≤ 4)).trans (radial_bounds hk hn).1
      exact sub_nonpos.mpr ((hl _ hy h).trans (mul_nonneg (by positivity)
        (mul_nonneg (weight_pos _ _ _).le h2)))
    · intro w hw hG he
      have hw' : |w.1| ≤ b-1 := by
        rcases he with h | h <;> rw [h] <;> exact _root_.abs_le.mpr (by constructor <;> linarith)
      have h₁ := c.quadratic_depth ho hg hH L q hl hm hw hw' hG
      have h₂ : 4*(1-‖w.2‖^2) ≤ 16*P w := depth_start hb he (c.norm_le hw)
      change q + L w.2 - 16*H*P w ≤ 0
      linarith [mul_le_mul_of_nonneg_left h₂ hH.le]
    · intro w v hv
      have he : Along P w (1,v) (fderiv ℝ P w (1,v))
          (fderiv ℝ (fun x ↦ fderiv ℝ P x (1,v)) w (1,v)) :=
        ⟨depth_regular hk' _ _ _,rfl,rfl⟩
      have hu := (((Along.const w (1,v) q).add (Along.spatial L _ _)).sub
        (he.const_mul (16*H))).second
      refine lt_of_lt_of_eq ?_ hu.symm
      simp only [add_zero,zero_sub,neg_pos]
      exact mul_neg_of_pos_of_neg (by positivity) (depth_second hk' hα (b-1) w hv)
  have he : 16*P z ≤ depthFactor b z.1 * (1-‖z.2‖) := depth_end hb (c.norm_le hz)
  unfold S at hs
  linarith [mul_le_mul_of_nonneg_left he hH.le]

end DiskUpper

end RobustWave
