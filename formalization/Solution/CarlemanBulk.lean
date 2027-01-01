module

public import Solution.LorentzGerm

/-! Coercivity of the two Hessian expressions gives both desired powers of the Carleman parameter. The zeroth-order error is absorbed once c s ≥ K. -/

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

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
variable {b t s : ℝ} {z : ℝ × X} {U V : ℝ × X → ℝ} {W : ℝ × X → E}

variable {w v : ℝ × X → Vec n} {A : Potential X n}

local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Reg" m:max a:max => ContMDiff (Iₛ m) Iᵣ ∞ a
namespace Lorentz
variable {a g r q φ ψ : ℝ × X → ℝ} {β : ℝ}

variable {c K : ℝ} {O : Set (ℝ × X)}

structure Positive (B : Body d X) (O : Set (ℝ × X)) (φ : ℝ × X → ℝ) (β c K : ℝ) : Prop where
  reg : ContMDiff (Iₛ d) Iᵣ ∞ φ
  cpos : 0 < c
  nonneg : 0 ≤ K
  coercive : ∀ z ∈ O, ∀ a, ContMDiff (Iₛ d) Iᵣ ∞ a →
    c * power B a z ≤ first B β φ a z
  zeroth : ∀ z ∈ O, c ≤ cubic B β φ z
  size : ∀ z ∈ O, power B φ z ≤ K
  error : ∀ z ∈ O, 4*β^2 + 2*box B φ z^2 ≤ K

theorem absorb {u x v A D l R H : ℝ}
    (hc : 0 < c) (hK : 0 ≤ K) (hs : 0 ≤ s) (ht : K ≤ c*s)
    (hx : 0 ≤ x) (hv : 0 ≤ v) (ha : c*x ≤ A) (hd : c ≤ D) (hl : l ≤ K)
    (hg : u ≤ 2*(x+s^2*H*v)) (hp : H ≤ K)
    (hb : 4*s*A + 4*s^3*D*v ≤ R + l*s^2*v) :
    c/(1+K) * (s*u + s^3*v) ≤ R := by
  let k := c/(1+K)
  have hk : 0 < k := div_pos hc (by linarith)
  have he : k*(1+K) = c := div_mul_cancel₀ c (by linarith)
  have hkc : k ≤ c := by linarith [mul_nonneg hk.le hK]
  have hk' : k*(2*H+1) ≤ 2*c := by
    linarith only [he,hk,mul_le_mul_of_nonneg_left hp hk.le]
  have hx' : k*2 ≤ 4*c := by linarith
  have he' : l ≤ c*s := hl.trans ht
  linarith only [hb,mul_le_mul_of_nonneg_left hg (mul_nonneg hk.le hs),
    mul_le_mul_of_nonneg_right ha (show 0 ≤ 4*s by positivity),
    mul_le_mul_of_nonneg_right hd (show 0 ≤ 4*s^3*v by positivity),
    mul_le_mul_of_nonneg_right he' (show 0 ≤ s^2*v by positivity),
    mul_le_mul_of_nonneg_right hx' (mul_nonneg hs hx),
    mul_le_mul_of_nonneg_right hk' (show 0 ≤ s^3*v by positivity),
    show 0 ≤ c*s^3*v by positivity]

def weighted (B : Body d X) (s : ℝ) (φ g : ℝ × X → ℝ) (z : ℝ × X) :=
  e s (φ z)^2 * (s * power B g z + s^3*g z^2)

theorem Positive.volume (h : Positive B O φ β c K) (hB : Admissible B)
    (hg : Reg d g) (hsupp : tsupport g ⊆ O) (hs : 0 ≤ s) (ht : K ≤ c*s)
    (z : ℝ × X) :
    c/(1+K) * weighted B s φ g z + current B s β φ (conj s φ g) z ≤
      2*e s (φ z)^2*box B g z^2 := by
  have hb := bulk hB hg h.reg s β z
  dsimp only at hb
  by_cases hz : z ∈ O
  · rw [← le_sub_iff_add_le]
    have hh := absorb (v := conj s φ g z ^ 2) h.cpos h.nonneg hs ht
      (power_nonneg B (conj s φ g) z) (sq_nonneg _) (h.coercive z hz _ (conj_reg h.reg hg s))
      (h.zeroth z hz) (h.error z hz) (power_conj B h.reg hg s z) (h.size z hz)
      (R := 2*e s (φ z)^2*box B g z^2-current B s β φ (conj s φ g) z) (by linarith only [hb])
    rw [weighted]
    rw [conj_apply] at hh
    linarith only [hh]
  have h0 := notMem_tsupport_iff_eventuallyEq.mp (mt (@hsupp z) hz)
  have h0' := conj_zero h0 φ s
  unfold weighted
  simp only [power_zero B h0,h0.eq_of_nhds,Pi.zero_apply,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,mul_zero,zero_add]
  simpa only [first_zero B h0',h0'.eq_of_nhds,
    Pi.zero_apply,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,
    zero_add,add_zero] using hb

end Lorentz

end RobustWave
