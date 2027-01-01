module

public import Solution.NetRisk

/-! Local control and Lipschitz conditions for one scale. The second net includes the scalar multiplier as one extra coordinate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Select
open Metric Module Real
variable {d : ℕ} {I : Type*} {r s a b K L τ : ℝ}
variable {S : Set (Flat d)} {F : Flat d → (I → ℝ) → Reading d} {μ c : ℝ}

structure Site (K : ℝ) (S : Set (Flat d)) (F : Flat d → (I → ℝ) → Reading d) : Prop where
  high : 10 ≤ K
  ball : S ⊆ closedBall 0 K
  rich : ∀ x ∈ S, Control K (F x)
  bounds : ∀ u ∈ cube I, ∀ x ∈ S, ‖(F x u).row‖ ≤ K ∧ ‖(F x u).q‖ ≤ K
  lip : ∀ u ∈ cube I, ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1/K →
    ‖(F x u).row - (F y u).row‖ ≤ K*dist x y ∧
    |(F x u).Q - (F y u).Q| ≤ K*dist x y ∧
    ‖(F x u).q - (F y u).q‖ ≤ K*dist x y

def firstRisk (τ : ℝ) (S : Set (Flat d)) (F : Flat d → (I → ℝ) → Reading d) :=
  {u ∈ cube I | ∃ x ∈ S, ‖(F x u).row‖ ≤ τ}

def nextRisk (τ L : ℝ) (S : Set (Flat d)) (F : Flat d → (I → ℝ) → Reading d) :=
  {u ∈ cube I | ∃ x ∈ S, ∃ c : ℝ, |c| ≤ L ∧ |(F x u).v| ≤ τ ∧
    |(F x u).Q| ≤ τ ∧ ‖(F x u).residual c‖ ≤ τ ∧ 2/L ≤ |(F x u).p.1|}

def firstCharge (d : ℕ) (K : ℝ) := charge (finrank ℝ (Flat d)) K K (4*K^2)
def nextCharge (d : ℕ) (L : ℝ) := charge (finrank ℝ (Row d)) L (3*L^2) (2*price L)

theorem Site.relax (h : Site K S F) (hkl : K ≤ L) : Site L S F where
  high := h.high.trans hkl
  ball := h.ball.trans (closedBall_subset_closedBall hkl)
  rich x hx := ((show Good K (F x) from ⟨h.high,h.rich x hx⟩).relax hkl).2
  bounds u hu x hx := ((h.bounds u hu x hx).imp (·.trans hkl) (·.trans hkl))
  lip u hu x hx y hy he := by
    have hk := h.high
    have hd : K*dist x y ≤ L*dist x y := by gcongr
    obtain ⟨h₁,h₂,h₃⟩ := h.lip u hu x hx y hy
      (he.trans (one_div_le_one_div_of_le (by linarith) hkl))
    exact ⟨h₁.trans hd,h₂.trans hd,h₃.trans hd⟩

theorem Site.first (h : Site K S F) (hμ : μ ∈ Ioc 0 1) (ht : τ = μ / firstCharge d K) :
    risk (firstRisk τ S F) ≤ μ := by
  have hk := h.high
  have hp : 0 < K := by linarith
  have ha : 1 ≤ K := by linarith
  have hb : 0 < 4*K^2 := by positivity
  obtain ⟨hτ,hq,_⟩ := budget hk ha hb hμ (n := finrank ℝ (Flat d)) ht
  apply risk_net h.ball hk ha hb hμ ht
    (U := fun y ↦ {u | ‖(F y u).row‖ ≤ 2*τ})
  · rintro u ⟨hu,x,hx,hx'⟩
    refine ⟨x,hx,fun y hy hd ↦ ?_⟩
    have hl := (h.lip u hu x hx y hy (hd.trans (by gcongr))).1
    have hh := (le_div_iff₀' hp).mp hd
    rw [norm_sub_rev] at hl
    exact (norm_le_norm_add_norm_sub' (F y u).row (F x u).row).trans
      ((add_le_add hx' (hl.trans hh)).trans_eq (two_mul τ).symm)
  · intro y hy
    have ht' := (show Good K (F y) from ⟨hk,h.rich y hy⟩).ordinary
      (show 0 < 2*τ by positivity)
    rw [show finrank ℝ (Row d) = finrank ℝ (Flat d) + 1 by
      unfold Row; rw [finrank_prod,finrank_self,add_comm],
      show K^2 * (2*(2*τ)) = 4*K^2 * τ by ring] at ht'
    exact ht'

theorem twice {E : Type*} [NormedAddCommGroup E] {x y : E}
    (hx : ‖x‖ ≤ τ) (hy : ‖x-y‖ ≤ τ) : ‖y‖ ≤ 2*τ := by
  rw [norm_sub_rev] at hy
  exact (norm_le_norm_add_norm_sub' y x).trans
    ((add_le_add hx hy).trans_eq (two_mul τ).symm)

theorem Reading.transfer {x y : Reading d} {c' : ℝ} (hk : 10 ≤ K)
    (hs : 0 ≤ s) (ht : 3*K^2*s ≤ τ) (ht' : τ ≤ 1/K)
    (hx : ‖x.row‖ ≤ K) (hc : |c'| ≤ K)
    (h₀ : |c-c'| ≤ s) (h₁ : ‖x.row - y.row‖ ≤ K*s)
    (h₂ : |x.Q-y.Q| ≤ K*s) (h₃ : ‖x.q-y.q‖ ≤ K*s)
    (hv : |x.v| ≤ τ) (hq : |x.Q| ≤ τ) (hr : ‖x.residual c‖ ≤ τ) (hp : 2/K ≤ |x.p.1|) :
    y.Test (2*τ) c' K := by
  have hk' : 0 < K := by linarith
  have hm : K*s ≤ K^2*s := mul_le_mul_of_nonneg_right (by nlinarith) hs
  have hl : K*s ≤ τ := by nlinarith [mul_nonneg hk'.le hs]
  have hj : ‖x.p - y.p‖ ≤ K*s := (norm_snd_le (x.row-y.row)).trans h₁
  have hv' : ‖x.v-y.v‖ ≤ τ := (norm_fst_le (x.row-y.row)).trans (h₁.trans hl)
  have hp' : ‖x.p.1-y.p.1‖ ≤ τ := (norm_fst_le (x.p-y.p)).trans (hj.trans hl)
  refine ⟨by simpa using twice (x := x.v) (by simpa) hv',
    by simpa using twice (x := x.Q) (y := y.Q) (by simpa) (by simpa using h₂.trans hl),twice hr ?_,?_⟩
  · rw [show x.residual c - y.residual c' =
        (x.q-y.q) - (c-c') • x.p - c' • (x.p-y.p) by
      unfold residual; rw [sub_smul,smul_sub]; abel]
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
      (add_le_add h₃ (show _ ≤ s*K from ?_))) (show _ ≤ K*(K*s) from ?_)).trans ?_)
    · rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul h₀ ((norm_snd_le x.row).trans hx) (norm_nonneg _) hs
    · rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul hc hj (norm_nonneg _) hk'.le
    · linarith
  · rw [Real.norm_eq_abs] at hp'
    have h := abs_add_le (x.p.1-y.p.1) y.p.1
    rw [sub_add_cancel] at h
    linarith [show 2/K = 1/K + 1/K by ring]

theorem Site.second (h : Site L S F) (hμ : μ ∈ Ioc 0 1) (ht : τ = μ / nextCharge d L) :
    risk (nextRisk τ L S F) ≤ μ := by
  have hk := h.high
  have hl : 0 < L := by linarith
  have ha : 1 ≤ 3*L^2 := by nlinarith
  have hb : 0 < 2*price L := by have := price_pos hk; positivity
  obtain ⟨hτ,hq,hs,_⟩ := budget hk ha hb hμ (n := finrank ℝ (Row d)) ht
  have hsub : (Icc (-L) L ×ˢ S : Set (Row d)) ⊆ closedBall 0 L := by
    intro y hy
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs]
    exact max_le (abs_le.mpr hy.1) (by simpa using mem_closedBall.mp (h.ball hy.2))
  have ht' : τ ≤ 1/L := by
    have : 1/L ≤ 1 := by rw [div_le_one hl]; linarith
    nlinarith [show 0 < 1/L by positivity]
  apply risk_net hsub hk ha hb hμ ht
    (U := fun y ↦ {u | (F y.2 u).Test (2*τ) y.1 L})
  · rintro u ⟨hu,x,hx,c,hc,hv,hQ,hr,hp⟩
    refine ⟨(c,x),⟨abs_le.mp hc,hx⟩,?_⟩
    rintro ⟨b,y⟩ ⟨hy,hy'⟩ hd
    rw [Prod.dist_eq] at hd
    let s := τ/(3*L^2)
    have h₁ : |c-b| ≤ s := by rw [← Real.dist_eq]; exact (le_max_left _ _).trans hd
    have h₂ : dist x y ≤ s := (le_max_right _ _).trans hd
    have h₃ := h.lip u hu x hx y hy' (h₂.trans ((div_le_self hτ.le ha).trans ht'))
    have hj := mul_le_mul_of_nonneg_left h₂ hl.le
    exact Reading.transfer hk (s := s) (by unfold s; positivity)
      (by unfold s; field_simp; exact le_rfl) ht' (h.bounds u hu x hx).1
      (abs_le.mpr hy) h₁ (h₃.1.trans hj) (h₃.2.1.trans hj) (h₃.2.2.trans hj) hv hQ hr hp
  · intro y hy
    have hj := (show Good L (F y.2) from ⟨hk,h.rich y.2 hy.2⟩).lorentz
      (show 0 < 2*τ by positivity) (by linarith) (abs_le.mpr hy.1)
    rw [show finrank ℝ (Extra d) = finrank ℝ (Row d) + 1 by
      unfold Extra Row; simp only [finrank_prod,finrank_self]; omega,
      show price L * (2*τ) = 2*price L * τ by ring] at hj
    exact hj

end Select

end RobustWave
