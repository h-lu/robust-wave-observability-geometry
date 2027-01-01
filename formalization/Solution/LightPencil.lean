module

public import Solution.QuadraticPencil
public import Solution.CarlemanVector
public import Solution.Violation

/-! The chart Hessian is a quadratic form. Strict positivity on unit forward null vectors gives a definite pencil on the whole product tangent space. -/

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

variable {u₀ : ℝ × Vec d → ℝ} {z₀ : ℝ × Vec d}

def cone (B : Body d X) (p : X) (y : Vec d) (u : ℝ × Vec d) :=
  gForm B p y u.2 u.2 - u.1^2

def size (B : Body d X) (p : X) (y : Vec d) (u : ℝ × Vec d) :=
  gForm B p y u.2 u.2 + u.1^2

omit [IsManifold (Iₑ d) ∞ X] in
theorem cone_quad (B : Body d X) (p : X) (y : Vec d) : Pencil.Quadratic (cone B p y) := by
  intro u v
  refine ⟨gForm B p y u.2 v.2 + gForm B p y v.2 u.2 - 2*u.1*v.1,fun a b ↦ ?_⟩
  simp only [cone,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,map_add,map_smul,
    add_apply,smul_apply,smul_eq_mul]
  ring

omit [IsManifold (Iₑ d) ∞ X] in
theorem size_quad (B : Body d X) (p : X) (y : Vec d) : Pencil.Quadratic (size B p y) := by
  intro u v
  refine ⟨gForm B p y u.2 v.2 + gForm B p y v.2 u.2 + 2*u.1*v.1,fun a b ↦ ?_⟩
  simp only [size,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,map_add,map_smul,
    add_apply,smul_apply,smul_eq_mul]
  ring

omit [IsManifold (Iₑ d) ∞ X] in
theorem gamma_combo (B : Body d X) (p : X) (y u v : Vec d) (a b : ℝ) :
    gamma B p y (a • u + b • v) (a • u + b • v) =
    a^2 • gamma B p y u u + b^2 • gamma B p y v v +
    (a*b) • (gamma B p y u v + gamma B p y v u) := by
  rw [gamma_axes,gamma_axes B p y u u,gamma_axes B p y v v,
    gamma_axes B p y u v,gamma_axes B p y v u]
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Finset.smul_sum,
    ← Finset.sum_add_distrib,smul_add,← mul_smul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [← add_smul]
  congr 1
  ring

omit [IsManifold (Iₑ d) ∞ X] in
theorem hess_quad (B : Body d X) (p : X) (h : ContDiffAt ℝ 2 u₀ z₀) :
    Pencil.Quadratic (fun u ↦ hess B p u₀ z₀ u u) := by
  intro u v
  refine ⟨hess B p u₀ z₀ u v + hess B p u₀ z₀ v u,fun a b ↦ ?_⟩
  let L : Vec d →L[ℝ] ℝ := (fderiv ℝ u₀ z₀).comp (ContinuousLinearMap.inr ℝ ℝ (Vec d))
  have he (x : Vec d) : fderiv ℝ u₀ z₀ (0,x) = L x := rfl
  simp only [hess,c2_second h]
  simp only [he,Prod.smul_snd,Prod.snd_add,gamma_combo,map_add,map_smul,
    add_apply,smul_apply,smul_eq_mul]
  ring

theorem light_pos (hl : LightAt B p u₀ z₀) (hB : Admissible B)
    (hy : z₀.2 ∈ (chartAt (Vec d) p).target) (h : ContDiffAt ℝ 2 u₀ z₀) :
    ∃ α : ℝ, ∀ v ≠ (0 : ℝ × Vec d),
      0 < hess B p u₀ z₀ v v + α * cone B p z₀.2 v := by
  have hc : Continuous fun v ↦ hess B p u₀ z₀ v v := continuous_iff_continuousAt.mpr
    fun _ ↦ hB.hess_cont (z := fun _ ↦ z₀) continuousAt_const hy continuousAt_id continuousAt_id h
  have hg : Continuous (cone B p z₀.2) := by unfold cone; fun_prop
  obtain ⟨x,hx⟩ := exists_unit B hy (by have := hB.1; omega)
  refine Pencil.positive (hess_quad B p h) (cone_quad B p z₀.2) hc hg ?_
    ⟨(1,0),by simp [cone]⟩ ⟨(0,x),by simp [cone,hx]⟩
  rintro ⟨r,w⟩ hn he
  simp only [cone,sub_eq_zero] at he
  have hr : r ≠ 0 := by
    rintro rfl
    have hw : w ≠ 0 := fun h ↦ hn (Prod.ext rfl h)
    exact (gForm_pos B hy hw).ne' (by simpa using he)
  have h1 : gForm B p z₀.2 (r⁻¹ • w) (r⁻¹ • w) = 1 := by
    rw [map_smul (gForm B p z₀.2),smul_apply,map_smul,smul_eq_mul,smul_eq_mul,he]
    field_simp
  have h2 : r • ((1:ℝ),r⁻¹ • w) = (r,w) := by simp [Prod.smul_mk,smul_inv_smul₀ hr]
  rw [← h2,(hess_quad B p h).scale]
  exact mul_pos (sq_pos_of_ne_zero hr) (hl _ h1)
end Lorentz

end RobustWave
