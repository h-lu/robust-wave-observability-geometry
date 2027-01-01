module

public import Solution.PowerIdeal

/-! Uniform comparison of the recovered data with the ordinary Cauchy data after a fixed power of depth. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery

open Layer
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
variable {d : ℕ}
local notation "V" => Vec d
local notation "I" => Fin d
local notation "e" => @axis d
variable {f g r a b w : Vec d → ℝ} {x y z u v : Vec d}
variable {m : ℕ} (P : Model d) (L : Directions d m)


variable {f' g' : Vec d → ℝ}

theorem initial_sub (hf : Sm f) (hg : Sm g) (hf' : Sm f') (hg' : Sm g') (x : V) :
    initial (f-f') (g-g') x = initial f g x - initial f' g' x :=
  Prod.ext ((standard d).long_sub hf hf' x) ((standard d).short_sub hg hg' x)

theorem initial_smul (hf : Sm f) (hg : Sm g) (c : ℝ) (x : V) :
    initial (c • f) (c • g) x = c • initial f g x :=
  Prod.ext ((standard d).long_scale hf c x) ((standard d).short_scale hg c x)

theorem initial_cube (hr : Sm r) (hf : Sm f) (hg : Sm g) (x : V) :
    initial (r*(r*(r*f))) (r*(r*(r*g))) x -
      (3*r x) • initial (r*(r*f)) (r*(r*g)) x -
      (-(3*r x^2)) • initial (r*f) (r*g) x = (r x)^3 • initial f g x := by
  have hc (a : V → ℝ) :
      r*(r*(r*a)) - (3*r x) • (r*(r*a)) - (-(3*r x^2)) • (r*a) - (r x)^3 • a =
      (r - (fun _ ↦ r x))^3 * a := by
    ext y
    simp only [Pi.mul_apply,Pi.sub_apply,Pi.pow_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hz {a : V → ℝ} (ha : Sm a) :
      Zero2 ((r - (fun _ ↦ r x))^3*a) x :=
    Order.zero2 (less hr contDiff_const) (sub_self _) ⟨a,ha,rfl⟩
  have hs {a : V → ℝ} (ha : Sm a) : Sm ((r - (fun _ ↦ r x))^3*a) :=
    times ((less hr contDiff_const).pow _) ha
  rw [← sub_eq_zero,← initial_smul hf hg,← initial_smul (times hr hf) (times hr hg),
    ← initial_smul (times hr (times hr hf)) (times hr (times hr hg))]
  repeat rw [← initial_sub (by repeat' first | assumption | apply scale | apply less | apply times)
    (by repeat' first | assumption | apply scale | apply less | apply times)
    (by repeat' first | assumption | apply scale | apply times)
    (by repeat' first | assumption | apply scale | apply times)]
  rw [hc,hc]
  exact Prod.ext ((standard d).long_zero (hs hf) (hz hf)) ((standard d).short_zero (hz hg).toZero1)

theorem compare_stack (hr : Sm r) (hf : Sm f) (hg : Sm g) :
    ∃ s : V → Stack d, (∀ x, Proper P r x (s x)) ∧
      Continuous (fun x ↦ deep P L (s x) x) ∧
      ∀ x, raw r (s x) x = r x ^ 15 • initial f g x := by
  let R := r^5
  have hR : Sm R := hr.pow _
  obtain ⟨a,ha,ea⟩ := power_stack P hr hf hg
  obtain ⟨b,hb,eb⟩ := power_stack P hr (times hR hf) (times hR hg)
  obtain ⟨c,hc,ec⟩ := power_stack P hr (times hR (times hR hf)) (times hR (times hR hg))
  let s (x : V) := c - (3*R x) • b - (-(3*R x^2)) • a
  have h₁ (x : V) := (hc x).sub ((hb x).smul hr (3*R x)) hr
  refine ⟨s,fun x ↦ (h₁ x).sub ((ha x).smul hr _) hr,?_,fun x ↦ ?_⟩
  · have hh {t} (h : ∀ x, Proper P r x t) :
        Continuous (fun x ↦ deep P L t x) := by
      have q := h 0
      have hl {f : V → ℝ} (hf : Sm f) : Continuous (L.long f) :=
        (L.long_cont (Vary.fixed V hf 2)).comp (continuous_id.prodMk continuous_id)
      have hs {f : V → ℝ} (hf : Sm f) : Continuous (L.short f) :=
        (L.short_cont (Vary.fixed V hf 1)).comp (continuous_id.prodMk continuous_id)
      exact ((hl q.position.reg).prodMk ((hs q.position.smooth).prodMk
        (P.two_reg q.position.reg q.again.reg q.again.next).continuous)).prodMk
        ((hs q.velocity.reg).prodMk q.velocity.smooth.continuous)
    simp only [s,Proper.deep_sub L (h₁ _) ((ha _).smul hr _),
      Proper.deep_sub L (hc _) ((hb _).smul hr _),Proper.deep_smul L (ha _),
      Proper.deep_smul L (hb _)]
    exact ((hh hc).sub ((continuous_const.mul hR.continuous).smul (hh hb))).sub
      ((continuous_const.mul (hR.continuous.pow _)).neg.smul (hh ha))
  · unfold s
    rw [Proper.raw_sub (h₁ x) ((ha x).smul hr _) hr,
      Proper.raw_sub (hc x) ((hb x).smul hr _) hr,Proper.raw_smul (ha x) hr,
      Proper.raw_smul (hb x) hr,ea,eb,ec,show r x ^ 15 = R x ^ 3 from pow_mul (r x) 5 3]
    exact initial_cube hR hf hg x

end Recovery

end RobustWave
