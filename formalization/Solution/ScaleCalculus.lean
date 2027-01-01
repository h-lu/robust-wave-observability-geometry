module

public import Solution.RepairGauge

/-! Polynomial growth and arbitrary negative powers along filters. Taking the iterated filter in κ and N retains the order of the choices. The same rules apply at fixed parameters when approaching the sides. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Lorentz.Repair

structure Scale (ι : Type*) where
  l : Filter ι
  ρ : ι → ℝ
  large : Tendsto ρ l atTop

variable {ι : Type*} {R : Scale ι} {f g h : ι → ℝ} {e j k : ℤ}

def Below (R : Scale ι) (j : ℤ) (f : ι → ℝ) : Prop :=
  ∀ᶠ i in R.l, |f i| ≤ R.ρ i ^ j

def Poly (R : Scale ι) (f : ι → ℝ) := ∃ j, Below R j f
def Rapid (R : Scale ι) (f : ι → ℝ) := ∀ j, Below R j f

theorem Scale.two (R : Scale ι) : ∀ᶠ i in R.l, 2 ≤ R.ρ i :=
  R.large.eventually (eventually_ge_atTop _)

theorem Scale.one (R : Scale ι) : ∀ᶠ i in R.l, 1 ≤ R.ρ i := R.two.mono fun _ h ↦ by linarith

theorem Scale.pos (R : Scale ι) : ∀ᶠ i in R.l, 0 < R.ρ i := R.one.mono fun _ h ↦ by linarith

theorem Below.relax (hf : Below R e f) (he : e ≤ j) : Below R j f := by
  filter_upwards [hf,R.one] with i hi hρ
  exact hi.trans (zpow_le_zpow_right₀ hρ he)

theorem Below.mul (hf : Below R e f) (hg : Below R j g) : Below R (e+j) (f*g) := by
  filter_upwards [hf,hg,R.pos] with i hi hu hρ
  rw [Pi.mul_apply,abs_mul,zpow_add₀ hρ.ne']
  exact mul_le_mul hi hu (abs_nonneg _) (by positivity)

theorem Below.add (hf : Below R e f) (hg : Below R e g) : Below R (e+1) (f+g) := by
  filter_upwards [hf,hg,R.two] with i hi hu hρ
  have hp : 0 < R.ρ i := by linarith
  rw [zpow_add₀ hp.ne',zpow_one,Pi.add_apply]
  exact (abs_add_le _ _).trans ((add_le_add hi hu).trans (by
    rw [← mul_two]; exact mul_le_mul_of_nonneg_left hρ (by positivity)))

theorem Below.congr (hf : Below R e f) (hg : f =ᶠ[R.l] g) : Below R e g := by
  filter_upwards [hf,hg] with i hi hu
  rwa [← hu]

theorem Below.mono (hf : Below R e f) (hg : ∀ᶠ i in R.l, |g i| ≤ |f i|) : Below R e g := by
  filter_upwards [hf,hg] with i hi hu
  exact hu.trans hi

theorem Poly.congr (hf : Poly R f) (hg : f =ᶠ[R.l] g) : Poly R g :=
  let ⟨j,hj⟩ := hf
  ⟨j,hj.congr hg⟩

theorem Poly.mono (hf : Poly R f) (hg : ∀ᶠ i in R.l, |g i| ≤ |f i|) : Poly R g :=
  let ⟨j,hj⟩ := hf
  ⟨j,hj.mono hg⟩

theorem Poly.bdd {C : ℝ} (hf : ∀ᶠ i in R.l, |f i| ≤ C) : Poly R f := by
  refine ⟨1,?_⟩
  filter_upwards [hf,R.large.eventually (eventually_ge_atTop C)] with i hi hρ
  rw [zpow_one]
  exact hi.trans hρ

theorem Poly.lim {C : ℝ} (hf : Tendsto f R.l (𝓝 C)) : Poly R f :=
  bdd (hf.abs.eventually (ge_mem_nhds (show |C| < |C|+1 by linarith)))

theorem Poly.const (R : Scale ι) (a : ℝ) : Poly R (fun _ ↦ a) := lim tendsto_const_nhds

theorem Poly.scale (R : Scale ι) : Poly R R.ρ := by
  refine ⟨1,?_⟩
  filter_upwards [R.pos] with i hi
  rw [zpow_one,abs_of_pos hi]

theorem Poly.mul (hf : Poly R f) (hg : Poly R g) : Poly R (f*g) :=
  let ⟨_,hu⟩ := hf
  let ⟨_,hv⟩ := hg
  ⟨_,hu.mul hv⟩

theorem Poly.add (hf : Poly R f) (hg : Poly R g) : Poly R (f+g) :=
  let ⟨a,hu⟩ := hf
  let ⟨b,hv⟩ := hg
  ⟨_,(hu.relax (le_max_left a b)).add (hv.relax (le_max_right a b))⟩

theorem Poly.neg (hf : Poly R f) : Poly R (-f) := hf.mono <| by simp

theorem Poly.sub (hf : Poly R f) (hg : Poly R g) : Poly R (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem Poly.pow (hf : Poly R f) (m : ℕ) : Poly R (f^m) := by
  induction m with
  | zero => rw [pow_zero]; exact const _ 1
  | succ m ih => rw [pow_succ]; exact ih.mul hf

theorem Poly.sum {α : Type*} {u : α → ι → ℝ} {s : Finset α}
    (h : ∀ a ∈ s, Poly R (u a)) : Poly R (∑ a ∈ s, u a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact const _ 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih (fun x hx ↦ h x (by simp [hx])))

theorem Rapid.congr (hf : Rapid R f) (hg : f =ᶠ[R.l] g) : Rapid R g := fun j ↦ (hf j).congr hg

theorem Rapid.mono (hf : Rapid R f) (hg : ∀ᶠ i in R.l, |g i| ≤ |f i|) : Rapid R g :=
  fun j ↦ (hf j).mono hg

theorem Rapid.poly (hf : Rapid R f) : Poly R f := ⟨0,hf 0⟩

theorem Rapid.zero (R : Scale ι) : Rapid R 0 := by
  intro j
  filter_upwards [R.pos] with i hi
  rw [Pi.zero_apply,abs_zero]
  positivity

theorem Rapid.add (hf : Rapid R f) (hg : Rapid R g) : Rapid R (f+g) := by
  intro j
  simpa using (hf (j-1)).add (hg (j-1))

theorem Rapid.neg (hf : Rapid R f) : Rapid R (-f) := hf.mono <| by simp

theorem Rapid.sub (hf : Rapid R f) (hg : Rapid R g) : Rapid R (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem Rapid.mul (hf : Rapid R f) (hg : Poly R g) : Rapid R (f*g) := by
  obtain ⟨a,ha⟩ := hg
  intro j
  simpa using (hf (j-a)).mul ha

theorem Poly.mul_rapid (hf : Poly R f) (hg : Rapid R g) : Rapid R (f*g) := by
  rw [mul_comm]
  exact hg.mul hf

theorem Rapid.limit (hf : Rapid R f) : Tendsto f R.l (𝓝 0) := by
  apply squeeze_zero_norm' _ R.large.inv_tendsto_atTop
  filter_upwards [hf (-1)] with i hi
  simpa using hi

end Lorentz.Repair

end RobustWave
