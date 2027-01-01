module

public import Solution.WeightedNorm

/-! An L² bound for a first-order equation with a weight. The optional extra source term is the derivative of a cutoff. -/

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

variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

local notation "μ" => slab B.vol b
local notation "ν" => slab B.area b

theorem relax_real {l t w y p q : ℝ} (hl : 1 ≤ l) (ht : 4*t ≤ l) (hw : 0 ≤ w) :
    l*(w*y^2) + 2*(2*t*w*y^2 + w*((l*(p-y)+q)*y+y*(l*(p-y)+q))) ≤
      4*l*(w*p^2) + 4*l*(w*q^2) := by
  have h₁ := mul_le_mul_of_nonneg_left (sq_nonneg (2*p-y)) (by linarith : 0 ≤ l)
  have h₃ : 4*q*y ≤ l*y^2 + 4*l*q^2 := by
    linarith only [sq_nonneg (2*q-y),mul_le_mul_of_nonneg_right hl (sq_nonneg y),
      mul_le_mul_of_nonneg_right hl (sq_nonneg q)]
  linarith only [mul_le_mul_of_nonneg_left h₃ hw,mul_le_mul_of_nonneg_left h₁ hw,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht (sq_nonneg y)) hw]

theorem relax (hB : Admissible B) (hb : -b ≤ b) (hφ : Reg d φ)
    (ha : Reg d a) (hr : Reg d r) (hq : Reg d q)
    (hz : ∀ x, a (-b,x) = 0) {l : ℝ} (hl : 1 ≤ l)
    (h : ∀ x, dt a x = l*(r x-a x)+q x)
    (hL : ∀ x ∈ J b ×ˢ B.D, 4*(s * dt φ x) ≤ l) :
    N B b s φ a ≤ 4*N B b s φ r + 4*N B b s φ q := by
  let f := wt s φ * (a*a)
  have hf : Reg d f := (wt_reg hφ s).mul (ha.mul ha)
  have hpos : 0 ≤ ∫ z, dt f z ∂μ := time_flux hB hb hf (by simp [f,hz])
    (fun x ↦ by simp only [f,Pi.mul_apply,← sq]; exact mul_nonneg (wt_nonneg _ _ _) (sq_nonneg _))
  have hi := hB.slab_int b (dt_reg hf).continuous
  have ha' := N_int hB b s hφ ha
  have hr' := N_int hB b s hφ hr
  have hq' := N_int hB b s hφ hq
  have he := integral_mono_ae ((ha'.const_mul l).add (hi.const_mul 2))
    ((hr'.const_mul (4*l)).add (hq'.const_mul (4*l))) (by
      filter_upwards [slab_mem hB b] with x hx
      simp only [f,Pi.add_apply,dt_mul (wt_reg hφ s) (ha.mul ha),dt_mul ha ha,h,
        dt_wt hφ,Pi.mul_apply]
      convert! relax_real (y := a x) (p := r x) (q := q x) hl (hL x hx) (wt_nonneg s φ x) using 1
      ring)
  erw [integral_add (ha'.const_mul l) (hi.const_mul 2),
    integral_add (hr'.const_mul (4*l)) (hq'.const_mul (4*l))] at he
  simp only [integral_const_mul] at he
  apply le_of_mul_le_mul_left _ (show 0 < l by linarith)
  unfold N
  linarith only [he,hpos]

theorem relax_single (hB : Admissible B) (hb : -b ≤ b) (hφ : Reg d φ)
    (ha : Reg d a) (hr : Reg d r)
    (hz : ∀ x, a (-b,x) = 0) {l : ℝ} (hl : 1 ≤ l)
    (h : ∀ x, dt a x = l*(r x-a x))
    (hL : ∀ x ∈ J b ×ˢ B.D, 4*(s * dt φ x) ≤ l) :
    N B b s φ a ≤ 4*N B b s φ r := by
  have hh := relax (q := 0) hB hb hφ ha hr contMDiff_const hz hl (fun x ↦ by simpa using h x) hL
  simpa only [N,Pi.zero_apply,sq,zero_mul,mul_zero,integral_zero,add_zero] using hh
end Lorentz

end RobustWave
