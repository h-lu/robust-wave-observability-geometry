module

public import Solution.PrefixLimits

/-! Extension of both weak equations to all Cauchy data and L² forcing by closedness. Uniqueness holds on the entire closed interval. -/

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

variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

variable {hB : Admissible B} {b s t M : ℝ} {w q : ℝ × X → Vec n}
    {A : Potential X n} {v : ℝ → (X → Vec n) → ℝ}
    {U P F : ℝ → Lp (Vec n) 2 B.vol} {Z Y : ℝ → H₀ hB n}
local notation "L" => Lp (Vec n) 2 B.vol
local notation "T" => H₀.value hB n
local notation "H" => H₀ hB n
local notation "𝕞" => Measure.restrict (volume : Measure ℝ) (J b)
open Core

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)

theorem WeakSystem.congr {U' F' : ℝ → Lp (Vec n) 2 B.vol} {Z' : ℝ → H₀ hB n}
    (h : WeakSystem hB b U Z F) (hu : EqOn U U' (J b)) (hz : EqOn Z Z' (J b))
    (hf : F =ᵐ[timeVol b] F') : WeakSystem hB b U' Z' F' := by
  refine ⟨h.pos.congr hu.symm,h.vel.congr hz.symm,h.source.ae_eq hf,fun t ht ↦ ?_,fun t ht ↦ ?_⟩
  · rw [← hu ht,← hu (left_mem_Icc.mpr (ht.1.trans ht.2)),← past_eqOn ht hz,h.first t ht]
  rw [← past_eqOn ht hu,← past_congr ht hf,← hz ht,← hz (left_mem_Icc.mpr (ht.1.trans ht.2))]
  exact h.second t ht

theorem EnergySystem.unique {F' : ℝ → Lp (Vec n) 2 B.vol}
    (h : EnergySystem hB b Y P F) (g : EnergySystem hB b Z U F')
    (hy : Y (-b) = Z (-b)) (hp : P (-b) = U (-b))
    (hf : F =ᵐ[timeVol b] F') (ht : t ∈ J b) : Y t = Z t ∧ P t = U t := by
  have hh := (h.sub g).stable ht
  have he : F-F' =ᵐ[timeVol b] 0 := by
    filter_upwards [hf] with r hr
    simp [hr]
  rw [l2_congr he] at hh
  simp [Pi.sub_apply,hy,hp,forcingBound,l2] at hh
  exact ⟨sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖P t - U t‖])),
    sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖Y t - Z t‖]))⟩

namespace Traj
variable (u₀ : CauchyData hB b n)

def disp (t : ℝ) := (evolve hB b t n u₀).1
def speed (t : ℝ) := (evolve hB b t n u₀).2

theorem past_evolve (ht : t ∈ J b) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : H₀ hB n × Lp (Vec n) 2 B.vol → G} (hg : UniformContinuous g) :
    Continuous (fun u : CauchyData hB b n ↦ past b (fun r ↦ g (evolve hB b r n u)) t) := by
  apply continuous_iff_seqContinuous.mpr
  intro x u hx
  exact past_tendsto ht (fun j ↦ hg.continuous.comp_continuousOn (evolve_cont (x j)))
    (hg.continuous.comp_continuousOn (evolve_cont u))
    (hg.comp_tendstoUniformlyOn (evolve_tendsto hx))

theorem past_spatial (hB : Admissible B) (n : ℕ) (ht : t ∈ J b) :
    Continuous (fun u : CauchyData hB b n ↦ past b (H₀.value hB n ∘ disp u) t) :=
  past_evolve ht ((H₀.value hB n).uniformContinuous.comp uniformContinuous_fst)

theorem past_dual (hB : Admissible B) (n : ℕ) (ht : t ∈ J b) :
    Continuous (fun u : CauchyData hB b n ↦ past b ((H₀.value hB n).adjoint ∘ speed u) t) :=
  past_evolve ht ((H₀.value hB n).adjoint.uniformContinuous.comp uniformContinuous_snd)

theorem on_data (f : Traj hB n) (b : ℝ) :
    WeakSystem hB b (T ∘ disp (data hB b n f)) ((T).adjoint ∘ speed (data hB b n f))
      (data hB b n f).2.2 := by
  apply (f.system b).weak.congr _ _ (f.data_ae b).symm
  · intro t ht
    simp only [Function.comp_apply,disp,f.evolve_eq ht]
  intro t ht
  simp only [Function.comp_apply,speed,f.evolve_eq ht]

theorem solve : EnergySystem hB b (disp u₀) (speed u₀) u₀.2.2 := by
  have hp (r : ℝ) := (evolve hB b r n).continuous
  refine ⟨(evolve_cont u₀).fst,(evolve_cont u₀).snd,(T).continuous.comp_continuousOn
    (evolve_cont u₀).fst,(T).adjoint.continuous.comp_continuousOn (evolve_cont u₀).snd,
    Lp.memLp _,fun t ht ↦ ?_,fun t ht ↦ ?_⟩
  · exact (dense_data b).induction_on u₀ (isClosed_eq ((T).adjoint.continuous.comp
      (((T).continuous.comp (hp t).fst).sub ((T).continuous.comp (hp (-b)).fst)))
      (past_dual hB n ht)) fun f ↦ (f.on_data b).first t ht
  have hf : Continuous (fun u : CauchyData hB b n ↦ past b u.2.2 t) :=
    (pastLp_cont ht).comp continuous_snd.snd
  exact (dense_data b).induction_on u₀ (isClosed_eq (past_spatial hB n ht)
    ((T).continuous.comp (((T).adjoint.continuous.comp ((past_spatial hB n ht).sub hf)).sub
      (((T).adjoint.continuous.comp (hp t).snd).sub ((T).adjoint.continuous.comp (hp (-b)).snd)))))
    fun f ↦ (f.on_data b).second t ht

end Traj

end RobustWave
