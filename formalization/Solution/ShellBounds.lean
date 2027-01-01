module

public import Solution.WallObservation

/-! Combination of the local Carleman and error estimates. The coefficient in front of the weighted source is independent of the parameter in both observation norms. -/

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

variable {w : ℝ × X → Vec n} {A : Potential X n}

local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Reg" m:max a:max => ContMDiff (Iₛ m) Iᵣ ∞ a
namespace Lorentz
variable {a g r q φ ψ : ℝ × X → ℝ} {β : ℝ}

variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

local notation "μ" => slab B.vol b
local notation "ν" => slab B.area b

variable {F E₀ G₀ A₀ : Set (ℝ × X)}
  {C : Contact B b E₀ F z}

variable {χ : SmoothBumpFunction (Iₛ d) z}

theorem displacement_arith {s k U A Q Z X Y V J : ℝ}
    (hs : 1 ≤ s) (hk : 0 ≤ k) (hu : 0 ≤ U)
    (ha : A ≤ 3*Q+3*(s^2*V)) (hq : k*Q ≤ 2*Z)
    (hz : Z ≤ 2*(4*X+4*(s^2*Y))+4*s^2*V+16*s*J)
    (hy : Y ≤ 80*s^6*U) (hv : V ≤ 4*U) (hd : J ≤ 300*s^6*U) :
    k*A ≤ 48*X + (40000+12*k)*s^8*U := by
  have h1 := mul_le_mul_of_nonneg_left ha hk
  have h2 := mul_le_mul_of_nonneg_left hy (sq_nonneg s)
  have h3 := mul_le_mul_of_nonneg_left hv (show 0 ≤ (24+3*k)*s^2 by positivity)
  have h4 := mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ s)
  have h5 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hs (by decide : 7 ≤ 8)) hu
  have h6 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hs (by decide : 2 ≤ 8)) hu)
    (show 0 ≤ 96+12*k by positivity)
  linarith only [hq,hz,h1,h2,h3,h4,h5,h6,show 0 ≤ s^8*U by positivity]

theorem energy_arith {s k R U W A X Z V J : ℝ}
    (hs : 1 ≤ s) (hr : 0 ≤ R) (hu : 0 ≤ U) (hw : 0 ≤ W) (hx : 0 ≤ X)
    (hv : V ≤ U) (hd : J ≤ U)
    (ha : k*A ≤ 2*Z+2*s*R*W) (hz : Z ≤ 2*X+4*s^2*V+16*s*J) :
    k*A ≤ 48*X + 40*s^8*U + 2*R*s^8*W := by
  have h1 := mul_le_mul_of_nonneg_left hv (sq_nonneg s)
  have h2 := mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ s)
  have h3 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hs (by decide : 2 ≤ 8)) hu
  have h4 := mul_le_mul_of_nonneg_right (le_self_pow₀ hs (by decide : (8:ℕ) ≠ 0)) hu
  have h5 := mul_le_mul_of_nonneg_right (le_self_pow₀ hs (by decide : (8:ℕ) ≠ 0))
    (mul_nonneg hr hw)
  linarith only [ha,hz,h1,h2,h3,h4,h5,hx]

def gain (B : Body d X) (b s : ℝ) (φ a : ℝ × X → ℝ) (en : Bool) :=
  s^3 * N B b s φ a + if en then s*D B b s φ a else 0

def shell (B : Body d X) (b s : ℝ) (θ a : ℝ × X → ℝ) (en : Bool) :=
  N B b s θ a + (if en then D B b s θ a else 0) + N B b s θ (box B a)

namespace EdgeWeight

variable (P : EdgeWeight C χ) (R : WallControl C G₀ χ)

def k (C : Contact B b E₀ F z) := C.c / (1+C.K)

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem k_pos (C : Contact B b E₀ F z) : 0 < k C :=
  div_pos C.pos.cpos (add_pos_of_pos_of_nonneg one_pos C.pos.nonneg)

theorem local_energy (hB : Admissible B) (hb : -b ≤ b) (hg : MeasurableSet G₀)
    {L : ℝ} (hL : ∀ x ∈ J b ×ˢ B.D, C.φ x ≤ L) :
    ∀ᶠ s in atTop, ∀ a, Reg d a → (∀ t, ∀ x ∈ frontier B.D, a (t,x) = 0) →
      k C * gain B b s C.φ (cut χ a) true ≤ 48*N B b s C.φ (cut χ (box B a)) +
        40*s^8*shell B b s P.θ a true + 2*R.R*s^8*(Real.exp (2*L*s)*wallMass B b G₀ a) := by
  obtain ⟨T⟩ := temporal (χ := χ) (b := b) fun x hx ↦ C.time x (R.supp hx)
  filter_upwards [P.commutator T hB,eventually_ge_atTop (1:ℝ),eventually_ge_atTop (C.K/C.c)]
    with s h hs hk
  intro a ha hw
  have hk' : C.K ≤ C.c*s := by rw [mul_comm]; exact (div_le_iff₀ C.pos.cpos).mp hk
  have ha' := N_nonneg B b s P.θ a
  have hd := D_nonneg B b s P.θ a
  have he := N_nonneg B b s P.θ (box B a)
  have hu : 0 ≤ shell B b s P.θ a true := add_nonneg (add_nonneg ha' hd) he
  exact energy_arith hs R.nonneg hu (mul_nonneg (Real.exp_pos _).le (wallMass_nonneg _ _ _ _))
    (N_nonneg _ _ _ _ _) (show N B b s P.θ a ≤ shell B b s P.θ a true by simp only [shell,ite_true]; linarith)
    ((T.energy_le hB P.reg ha s).trans (by simp only [shell,ite_true]; linarith))
    (R.local_bound hB hb hg hL (by linarith) hk' ha hw) (h a ha)
end EdgeWeight
end Lorentz

end RobustWave
