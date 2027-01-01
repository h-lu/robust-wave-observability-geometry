module

public import Solution.Hull

/-! Orthonormal coordinates with the observed boundary point on the downward axis. Choose the sign of the transverse coordinate at its maximum on the closure. -/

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

structure Frame (W : Set (Vec 2)) (a : ℝ) where
  win : W ∈ windows a
  apos : 0 < a
  e : Vec 2
  j : Vec 2
  en : ‖e‖ = 1
  jn : ‖j‖ = 1
  orth : ⟪e,j⟫ = 0
  decomp : ∀ y : Vec 2, ⟪e,y⟫ • e + ⟪j,y⟫ • j = y
  bottom : -j ∈ W
  h : ℝ
  width : ∀ y ∈ W, |⟪e,y⟫| ≤ h
  peak : ∃ y ∈ closure W, ⟪e,y⟫ = h

theorem exists_frame (hw : W ∈ windows a) (ha : 0 < a) : Nonempty (Frame W a) := by
  obtain ⟨p,hp,hp'⟩ := hw.2.2.1
  let j := -p
  let e := quarter j
  have hj : ‖j‖ = 1 := by simpa [j,mem_sphere] using hp'
  have he : ‖e‖ = 1 := by simp [e,hj]
  have hK := disk_isCompact.of_isClosed_subset isClosed_closure
    (closure_minimal hw.1.subset disk_isClosed)
  obtain ⟨y,hy,hm⟩ := hK.exists_isMaxOn ⟨p,subset_closure hp⟩
    (show Continuous (fun x : Vec 2 ↦ |⟪e,x⟫|) by fun_prop).continuousOn
  have hd (x) : ⟪e,x⟫ • e + ⟪j,x⟫ • j = x := by rw [add_comm]; exact plane_decomp hj _
  have hpj : -j ∈ W := by simpa [j]
  rcases le_total 0 ⟪e,y⟫ with hy'|hy'
  · exact ⟨⟨hw,ha,e,j,he,hj,quarter_inner j,hd,hpj,|⟪e,y⟫|,
      fun _ hx ↦ hm (subset_closure hx),y,hy,(abs_of_nonneg hy').symm⟩⟩
  · refine ⟨⟨hw,ha,-e,j,by simpa, hj, by simp [e], ?_,hpj,|⟪e,y⟫|,?_,y,hy,?_⟩⟩
    · intro x
      simpa using hd x
    · intro x hx
      rw [inner_neg_left,abs_neg]
      exact hm (subset_closure hx)
    · rw [inner_neg_left,abs_of_nonpos hy']

namespace Frame
variable (P : Frame W a) {y : Vec 2} {r s : ℝ}
def Y := innerSL ℝ P.e
def Z := innerSL ℝ P.j

@[simp] theorem Ye : P.Y P.e = 1 := by
  change ⟪P.e,P.e⟫ = 1
  rw [real_inner_self_eq_norm_sq,P.en,one_pow]
@[simp] theorem Zj : P.Z P.j = 1 := by
  change ⟪P.j,P.j⟫ = 1
  rw [real_inner_self_eq_norm_sq,P.jn,one_pow]
@[simp] theorem Yj : P.Y P.j = 0 := P.orth
@[simp] theorem Ze : P.Z P.e = 0 := (real_inner_comm _ _).trans P.orth

theorem expand (x : Vec 2) : P.Y x • P.e + P.Z x • P.j = x := P.decomp x

theorem pyth (x : Vec 2) : P.Y x ^ 2 + P.Z x ^ 2 = ‖x‖ ^ 2 := by
  rw [← orthonormal_norm_sq P.en P.jn P.orth,P.expand]

theorem Yle (x : Vec 2) : |P.Y x| ≤ ‖x‖ := by
  change |⟪P.e,x⟫| ≤ ‖x‖
  simpa only [P.en,one_mul] using abs_real_inner_le_norm P.e x
theorem Zle (x : Vec 2) : |P.Z x| ≤ ‖x‖ := by
  change |⟪P.j,x⟫| ≤ ‖x‖
  simpa only [P.jn,one_mul] using abs_real_inner_le_norm P.j x

include P in
theorem Xle {x : Vec 2} (hx : x ∈ closure W) : ‖x‖ ≤ 1 :=
  mem_disk.mp (closure_minimal P.win.1.subset disk_isClosed hx)

theorem hle : P.h ≤ 1 := by
  obtain ⟨x,hx,h⟩ := P.peak
  rw [← h]
  exact (le_abs_self (P.Y x)).trans ((P.Yle x).trans (P.Xle hx))

include P in
theorem ball : closedBall (0:Vec 2) a ⊆ closure (convexHull ℝ W) := by
  rw [← closure_ball (0:Vec 2) P.apos.ne']
  exact closure_mono P.win.2.2.2

theorem ale : a ≤ P.h := by
  have hs : W ⊆ {x | P.Y x ≤ P.h} := fun x hx ↦ (le_abs_self _).trans (P.width x hx)
  have hf := closure_minimal (convexHull_min hs (convex_halfSpace_le P.Y.isLinear _))
    (isClosed_le P.Y.continuous continuous_const)
  have he : a • P.e ∈ closedBall (0:Vec 2) a := by
    simp [mem_closedBall,norm_smul,P.en,abs_of_pos P.apos]
  have hx : P.Y (a • P.e) ≤ P.h := hf (P.ball he)
  simpa using hx

theorem hpos : 0 < P.h := P.apos.trans_le P.ale

end Frame


end DiskUpper

end RobustWave
