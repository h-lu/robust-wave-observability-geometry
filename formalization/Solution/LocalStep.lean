module

public import Solution.ForcingBounds
public import Solution.AbsorbPotential

/-! Quantitative propagation step for the entire collection of smooth Dirichlet fields, with a residual term on the right. -/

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

variable {hB : Admissible B} {M : ℝ} {en : Bool} {W₀ : Set (ℝ × X)}
  {f₀ : Traj hB n}

namespace EdgeWeight
open Propagation Real
variable (P : EdgeWeight C χ) (R : WallControl C G₀ χ)

include R in
theorem step (hB : Admissible B) (hb : -b ≤ b) (hg : MeasurableSet G₀)
    (W₀ : Set (ℝ × X)) (hen : en = false → G₀ = ∅) :
    (readings hB b en W₀ G₀).Step P.A P.target := by
  obtain ⟨L,hL,hφ,hθ⟩ := ((eventually_ge_atTop (0:ℝ)).and ((fixed_bound hB b C.pos.reg.continuous).and
    (fixed_bound hB b P.reg.continuous))).exists
  have hφ' (x) (hx : x ∈ J b ×ˢ B.D) : C.φ x ≤ L := (le_abs_self _).trans (hφ x hx)
  have hθ' (x) (hx : x ∈ J b ×ˢ B.D) : P.θ x ≤ L := (le_abs_self _).trans (hθ x hx)
  have hp := P.pos
  have hk := k_pos C
  refine ⟨2*L+2*P.δ,P.δ/2,min 1 (k C/192),by positivity,by positivity,by positivity,?_⟩
  filter_upwards [P.local_system R hB hb hg hen hφ',eventually_ge_atTop (1:ℝ),
    remove_weights (L := L) hk hp (loss R)] with s hl hs h
  rintro M _ hm ⟨n,f⟩
  have hs' := zero_le_one.trans hs
  have hd := error_pos B b M f.field
  have hw := normalMass_pos B b G₀ f.field
  have h0 := mass_pos B b en f.field W₀
  have h1 := mass_pos B b en f.field P.A
  have h2 := mass_pos B b en f.field univ
  have h3 := cost_pos B b en W₀ G₀ M f.field
  have h4 : 2*defect B b M f.field + normalMass B b G₀ f.field ≤
      3*cost B b en W₀ G₀ M f.field := by unfold cost; linarith only [h0,hd,hw]
  have hf : 0 ≤ focus B b s C.φ χ f.field :=
    integral_nonneg fun x ↦ mul_nonneg (mul_nonneg (wt_nonneg _ _ _) (sq_nonneg _)) (sq_nonneg _)
  have h5 := source_absorb hk hs hm hf (main_focus hB C.pos.reg f.reg b hs' χ en)
    (focus_le hB C.pos.reg f.reg hs' hφ' χ M)
  have h6 := away_absorb hs hm h1 h2 (exp_pos _).le (exp_pos _).le h3 h4
    (P.away_le hB f.reg hs' hθ' en M)
  have ho := add_nonneg h1 h3
  change mass B b en f.field P.target ≤ _
  dsimp only [readings]
  refine h _ _ _ _ ho h2 (P.target_bound hB hs f.reg en)
    (collect (loss_pos R).le hs (add_nonneg (mul_nonneg (exp_pos _).le ho) (mul_nonneg (exp_pos _).le h2)) ?_ (hl n f.field f.reg f.wall) h5 h6)
  apply le_add_of_le_of_nonneg _ (mul_nonneg (exp_pos _).le h2)
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  unfold cost
  linarith only [h0,hw,h1]

end EdgeWeight
end Lorentz

end RobustWave
