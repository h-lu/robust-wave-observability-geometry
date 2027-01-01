module

public import Solution.RadialPull

/-! Exact physical cylinder equation and sign of the temporal term for a calibrated transition. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Layers
open Layer Real
local notation "Sm" => ContDiff ℝ ∞

open Layer.Table
variable {a : Row} {L : Symbol} {w k l P s r ρ c M η A B K G : ℝ}
  {x y : Cyl} {p q : Tone} {u v : Cyl → ℝ}

def pair (r : ℝ) (p q : Tone) := p.m*q.m/r^2 - p.τ*q.τ

structure Pairings (L : Symbol) (a : Row) (s r : ℝ) (p q : Tone) (K : ℝ) : Prop where
  xx : pair r p p = K^2 * (family L).g (a,s)
  xy : pair r p q = K^2 * (family L).m (a,s)
  yy : pair r q q = K^2 * (family L).l (a,s)

theorem tangent_value (v : Cyl) (c d : ℝ) (hv : v.1 = 0)
    (hT : Carries (coords a w p q) v (c • angX + d • angY))
    (h : ContDiffAt ℝ ∞ (family L).wave (coords a w p q x)) :
    let z := coords a w p q x
    let f := (family L).wave
    δ₂ v v (shell L a w p q) x = Real.exp (logAmp w p q x) *
      (c^2 * δ₂ angX angX f z + 2*c*d*δ₂ angX angY f z + d^2 * δ₂ angY angY f z) := by
  have hf : ContDiffAt ℝ ∞ ((family L).wave ∘ coords a w p q) x :=
    h.comp _ (coords_reg _ _ _ _).contDiffAt
  have he : δ₂ v v (logAmp w p q) = 0 := by
    rw [δ₂,dlog_zero w p q _ hv]; exact δ_const 0 _
  rw [shell,δ₂_twist (logAmp_reg _ _ _).contDiffAt hf,he,dlog_zero w p q _ hv,hT.second h,
    second_pair h]
  simp

theorem pair_value (r : ℝ) (h : ContDiffAt ℝ ∞ (family L).wave (coords a w p q x)) :
    let z := coords a w p q x
    let f := (family L).wave
    δ₂ ea ea (shell L a w p q) x / r^2 - δ₂ et et (shell L a w p q) x =
      Real.exp (logAmp w p q x) *
      (pair r p p * δ₂ angX angX f z + 2*pair r p q*δ₂ angX angY f z +
        pair r q q * δ₂ angY angY f z) := by
  rw [tangent_value _ _ _ rfl (angular_pull a w p q) h,
    tangent_value _ _ _ rfl (temporal_pull a w p q) h]
  dsimp only [pair]
  simp only [div_eq_mul_inv]
  ring

set_option maxHeartbeats 600000 in
theorem op_pull (hr : Rates a w p q K) (hp : Pairings L a (x.1/w) r p q K)
    (h : ContDiffAt ℝ ∞ (family L).wave (coords a w p q x)) :
    let z := coords a w p q x
    op r (shell L a w p q) x =
      Real.exp (logAmp w p q x) * K^2 * (family L).J.op (family L).wave z := by
  rw [op,add_sub_assoc,pair_value r h,hr.radial_value L h,hp.xx,hp.xy,hp.yy]
  dsimp only [Frame.op,Frame.principal,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.pow_apply]
  let z := coords a w p q x
  let J := (family L).J
  rw [show J.ε z = a 0 from rfl,show J.g z = (family L).g (a,x.1/w) from rfl,
    show J.m z = (family L).m (a,x.1/w) from rfl,show J.l z = (family L).l (a,x.1/w) from rfl,
    show J.i = angX from rfl,show J.j = angY from rfl,show J.t = slow dir from rfl]
  ring

theorem shell_estimate (hr : Rates a w p q K) (hp : Pairings L a (x.1/w) r p q K)
    (hb : Supplied L c ρ M) (ha : a ∈ Rows L c) (he : 0 < a 0) (hd : a 0 ≤ ρ)
    (hx : x.1 ∈ Icc (0:ℝ) w) :
    ContDiffAt ℝ ∞ (shell L a w p q) x ∧
      ∃ V : ℝ, op r (shell L a w p q) x = V * shell L a w p q x ∧
        |V - K^2*((a 1)^2-a 3*L.diag)| ≤ K^2*(M*a 0) := by
  have hs : x.1/w ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hx.1 hr.width.le,(div_le_one hr.width).mpr hx.2⟩
  let z := coords a w p q x
  obtain ⟨h,h',hV⟩ := hb a ha he hd _ hs (p.phase x) (q.phase x)
  change ContDiffAt ℝ ∞ (family L).wave z at h
  change (family L).J.op (family L).wave z = (family L).potential z * (family L).wave z at h'
  refine ⟨(logAmp_reg w p q).contDiffAt.exp.mul (h.comp x (coords_reg _ _ _ _).contDiffAt),
    K^2 * (family L).potential z,?_,?_⟩
  · rw [op_pull hr hp h,h']
    unfold shell twist
    simp only [Function.comp_apply]
    dsimp only [z]
    ring
  · rw [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left hV (sq_nonneg _)

end Layers

end RobustWave
