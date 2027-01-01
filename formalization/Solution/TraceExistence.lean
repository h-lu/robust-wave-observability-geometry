module

public import Solution.TraceGreen

/-! The normal trace exists for every energy solution, with the unrestricted spatial tests of the reviewed statement. The forcing and velocity are identified through the exact Bochner system. -/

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

namespace Traj
variable (u₀ : CauchyData hB b n)

variable {φ : X → Vec n} {a c : Lp (Vec n) 2 B.vol}

theorem green_data (f : Traj hB n) (hb : 0 < b) (ht : t ∈ J b)
    (hφ : ContMDiff (Iₑ d) (Iₑ n) ∞ φ)
    (ha : a =ᵐ[B.vol] φ) (hc : c =ᵐ[B.vol] lap B φ) :
    ⟪speed (data hB b n f) t,a⟫ = ⟪(data hB b n f).2.1,a⟫ +
      (⟪past b (T ∘ disp (data hB b n f)) t,c⟫ - ⟪past b (data hB b n f).2.2 t,a⟫) +
      prefixPair B.area b t (normalOp hB b n (data hB b n f)) φ := by
  have : IsFiniteMeasure B.area := hB.2.2.2.2.2.2.2.1
  have he : EqOn (T ∘ disp (data hB b n f)) f.U (J b) := by
    intro r hr
    simp [disp,f.evolve_eq hr]
  rw [speed,f.evolve_eq ht,past_eqOn ht he,past_congr ht (f.data_ae b),
    prefixPair_congr ht (f.normalOp_ae hb)]
  exact f.smooth_green ht hφ ha hc

theorem green (hb : 0 < b) (ht : t ∈ J b) (hφ : ContMDiff (Iₑ d) (Iₑ n) ∞ φ)
    (ha : a =ᵐ[B.vol] φ) (hc : c =ᵐ[B.vol] lap B φ) :
    ⟪speed u₀ t,a⟫ = ⟪u₀.2.1,a⟫ +
      (⟪past b (T ∘ disp u₀) t,c⟫ - ⟪past b u₀.2.2 t,a⟫) +
      prefixPair B.area b t (normalOp hB b n u₀) φ := by
  have : IsFiniteMeasure B.area := hB.2.2.2.2.2.2.2.1
  have hw := (prefixPair_cont ht (slab_memLp hB.wall_compact hB.area_ae
    (hφ.continuous.comp continuous_snd).continuousOn 2)).comp (normalOp hB b n).continuous
  have hf : Continuous (fun u : CauchyData hB b n ↦ past b u.2.2 t) :=
    (pastLp_cont ht).comp continuous_snd.snd
  have h₁ : Continuous (fun u : CauchyData hB b n ↦ ⟪u.2.1,a⟫) :=
    continuous_snd.fst.inner continuous_const
  exact (dense_data b).induction_on u₀ (isClosed_eq
    ((evolve hB b t n).continuous.snd.inner (𝕜 := ℝ) (continuous_const (y := a)))
    ((h₁.add (((past_spatial hB n ht).inner (𝕜 := ℝ) (continuous_const (y := c))).sub
      (hf.inner (𝕜 := ℝ) (continuous_const (y := a))))).add hw))
    fun f ↦ f.green_data hb ht hφ ha hc

end Traj

open Traj

namespace EnergySystem

def record (h : EnergySystem hB b Y P F) : CauchyData hB b n :=
  (Y (-b),P (-b),h.weak.source.toLp F)

theorem record_ae (h : EnergySystem hB b Y P F) :
    h.record.2.2 =ᵐ[timeVol b] F := h.weak.source.coeFn_toLp

theorem evolve_eq (h : EnergySystem hB b Y P F) (ht : t ∈ J b) :
    disp h.record t = Y t ∧ speed h.record t = P t :=
  (solve h.record).unique h (congrArg Prod.fst (evolve_initial (ht.1.trans ht.2) h.record))
    (congrArg Prod.snd (evolve_initial (ht.1.trans ht.2) h.record)) h.record_ae ht

theorem green {φ : X → Vec n} {a c : L}
    (h : EnergySystem hB b Y P F) (hb : 0 < b) (ht : t ∈ J b)
    (hφ : ContMDiff (Iₑ d) (Iₑ n) ∞ φ) (ha : a =ᵐ[B.vol] φ) (hc : c =ᵐ[B.vol] lap B φ) :
    ⟪P t,a⟫ = ⟪P (-b),a⟫ + (⟪past b (T ∘ Y) t,c⟫ - ⟪past b F t,a⟫) +
      prefixPair B.area b t (normalOp hB b n h.record) φ := by
  have he : EqOn (T ∘ disp h.record) (T ∘ Y) (J b) :=
    fun _ hr ↦ congrArg T (h.evolve_eq hr).1
  have hg := Traj.green h.record hb ht hφ ha hc
  rw [(h.evolve_eq ht).2,past_eqOn ht he,past_congr ht h.record_ae] at hg
  exact hg

theorem trace (h : EnergySystem hB b Y P F) (hb : 0 < b)
    (hp : ∀ t ∈ J b, (fun x ↦ q (t,x)) =ᵐ[B.vol] P t)
    (hV : InBall B b M A) (hw : MemLp w 2 (slab B.vol b))
    (hu : ∀ t ∈ J b, (fun x ↦ w (t,x)) =ᵐ[B.vol] T (Y t))
    (hf : ∀ᵐ r ∂timeVol b, (fun x ↦ A (r,x) (w (r,x))) =ᵐ[B.vol] F r) :
    NormalTrace B b A w q (normalOp hB b n h.record) := by
  refine ⟨Lp.memLp _,fun φ hφ t ht ↦ ?_⟩
  have ha := (hB.volumeFacts.memLp hφ.continuous.continuousOn 2).coeFn_toLp
  have hc := (hB.volumeFacts.memLp (hB.lap_smooth hφ).continuous.continuousOn 2).coeFn_toLp
  have h₀ : -b ∈ J b := ⟨le_rfl,ht.1.trans ht.2⟩
  rw [pair,pair,pair_L2 (hp t ht) ha.symm,pair_L2 (hp (-b) h₀) ha.symm,
    impulse_L2 hB ht hV hw h.weak.pos hu h.weak.source hf hφ ha hc]
  exact h.green hb ht hφ ha hc

end EnergySystem

theorem InBall.hasTraces (hV : InBall B b M A) (hB : Admissible B)
    (hb : 0 < b) (hM : 0 ≤ M) : HasTraces B b A := by
  intro w p q h
  obtain ⟨Y,P,F,hY,hP,hf,he⟩ := h.hilbert hB hV hM
  have hs : EnergySystem hB b Y P F := ⟨hY,hP,hf.toWeakSystem⟩
  exact ⟨_,hs.trace hb (fun t ht ↦ (he t ht).1) hV h.1.1.1 hf.repr hf.applied⟩

end RobustWave
