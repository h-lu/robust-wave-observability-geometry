module

public import Solution.StarHeight

/-! Only the unmodified forward formula can be active in the entire required level band. A single compact localization works before choosing any derivative order. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace StarFront
open Metric Real
variable {d : ℕ} {K O D : Set (Vec d)} {p v w x y : Vec d}
    {a b c q r s t : ℝ}

structure Fan (K : Set (Vec d)) (b : ℝ) where
  p : Vec d
  A : Finset (Vec d)
  q : ℝ
  a : ℝ
  c : ℝ
  pos : 0 < a
  depth : 0 < c
  gain : 9*q^2 + 6 < c*a
  width : b+3*a < c*a^2
  center : p ∈ K
  ratio : 0 < q
  nonempty : A.Nonempty
  valid : ∀ v ∈ A, Valid K p b a v
  spread : ∀ x : Vec d, x ≠ 0 → ∃ v ∈ A, ‖x‖ < q * ⟪v,x⟫

namespace Fan

variable (P : Fan K b)

theorem exists_fan (hK : IsCompact K) (hne : K.Nonempty) (hc : Convex ℝ K)
    (hO : IsOpen O) (hk : K ⊆ O) (hb : 0 < b) (hr : b ≤ radius K) :
    ∃ P : Fan K b, cthickening (5*P.a) K ⊆ O := by
  obtain ⟨δ,hδ,ht⟩ := hK.exists_cthickening_subset_open hO hk
  obtain ⟨p,hp⟩ := radius_attained hK.isBounded hne
  let a := δ/5
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨A,q,hq,hv,hu⟩ := directions hK hne hp hb hr ha
  obtain ⟨u,hu₀,_⟩ := contact_direction hK hne hp (hb.trans_le hr) 0
  have hne' : A.Nonempty := by
    obtain ⟨v,hv',_⟩ := hu u (norm_ne_zero_iff.mp (hu₀.1.symm ▸ one_ne_zero))
    exact ⟨v,hv'⟩
  obtain ⟨c,hc',hl,hw⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((eventually_gt_atTop ((9*q^2+6)/a)).and (eventually_gt_atTop ((b+3*a)/a^2)))).exists
  refine ⟨⟨p,A,q,a,c,ha,hc',(div_lt_iff₀ ha).mp hl,
    (div_lt_iff₀ (sq_pos_of_pos ha)).mp hw,radius_center_mem hK hne hc hp,hq,hne',hv,hu⟩,?_⟩
  change cthickening (5*a) K ⊆ O
  rwa [show 5*a = δ by unfold a; ring]

def branch (v x : Vec d) := height P.a P.c v (x-P.p)

def level (x : Vec d) := P.A.sup' P.nonempty (fun v ↦ P.branch v x)

theorem le_level (x : Vec d) (hv : v ∈ P.A) : P.branch v x ≤ P.level x :=
  Finset.le_sup' (fun v ↦ P.branch v x) hv

theorem active (x : Vec d) : ∃ v ∈ P.A, P.level x = P.branch v x :=
  Finset.exists_mem_eq_sup' P.nonempty (fun v ↦ P.branch v x)

theorem middle : P.a < P.level P.p := by
  obtain ⟨v,hv,he⟩ := P.active P.p
  rw [he,branch,sub_self,value_middle]
  linarith [P.pos]

theorem below (x : Vec d) (hl : P.level x ≤ P.a) :
    2*P.a - P.c*‖x-P.p‖^2 < P.level x := by
  have hn : x - P.p ≠ 0 := sub_ne_zero.mpr (fun hx ↦ by rw [hx] at hl; exact P.middle.not_ge hl)
  obtain ⟨u,hu,hr⟩ := P.spread (x-P.p) hn
  let t := ⟪u,x-P.p⟫
  have ht : 0 < t := pos_of_mul_pos_right ((norm_nonneg _).trans_lt hr) P.ratio.le
  have hh := P.le_level x hu
  have hd := P.depth
  by_cases hb : 3 < P.c*t
  · exact (strict_gain hd hb).trans_le hh
  have h₁ := (forward (a := P.a) hd ht.le).trans (hh.trans hl)
  have h₂ : P.c*t ≤ 3 := le_of_not_gt hb
  have h₃ : P.c*‖x-P.p‖ ≤ 3*P.q := by
    apply (mul_le_mul_of_nonneg_left hr.le hd.le).trans
    linarith [mul_le_mul_of_nonneg_right h₂ P.ratio.le]
  have h₄ := pow_le_pow_left₀ (mul_nonneg hd.le (norm_nonneg _)) h₃ 2
  exfalso
  nlinarith only [P.gain,h₂,h₄,mul_le_mul_of_nonneg_left h₁ hd.le]

theorem forward_only {v x : Vec d} (he : P.level x = P.branch v x) (hl : P.level x ≤ P.a) :
    1 < P.c*⟪v,x-P.p⟫ := by
  by_contra! h
  exact (P.below x hl).not_ge (he.le.trans (backwards P.depth h))

private theorem narrow {y : Vec d} (hy : P.c * ‖y‖^2 ≤ b + 3*P.a) : ‖y‖ < P.a := by
  by_contra! h
  exact P.width.not_ge ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ P.pos.le h 2)
    P.depth.le).trans hy)

theorem localized (hc : Convex ℝ K) (hb : 0 < b) (hr : b ≤ radius K)
    {x : Vec d} (h : -b-P.a ≤ P.level x) : x ∈ cthickening (5*P.a) K := by
  obtain ⟨v,hv,he⟩ := P.active x
  rw [he,branch] at h
  let s := ⟪v,x-P.p⟫
  rcases le_total (P.c*s) 1 with hs|hs
  · have hh := h.trans (backwards P.depth hs)
    have hd : ‖x-P.p‖ < P.a := P.narrow (by linarith)
    apply closedBall_subset_cthickening P.center
    rw [mem_closedBall,dist_eq_norm]
    linarith [P.pos]
  have hh := h.trans (upper (P.valid v hv).1 P.depth hs)
  have ht : 0 < s := pos_of_mul_pos_right (zero_lt_one.trans_le hs) P.depth.le
  have hz : s ≤ b+3*P.a := by
    linarith [mul_nonneg P.depth.le (sq_nonneg ‖x-P.p - s • v‖)]
  have hw : ‖x-P.p - s • v‖ < P.a := P.narrow (by linarith)
  obtain ⟨y,hy,hd⟩ := segment hc P.center hb hr (P.valid v hv) ⟨ht.le,hz⟩
  apply closedBall_subset_cthickening hy
  rw [mem_closedBall]
  apply (dist_triangle x (P.p+s • v) y).trans
  rw [dist_eq_norm x,← sub_sub]
  linarith
end Fan

end StarFront

end RobustWave
