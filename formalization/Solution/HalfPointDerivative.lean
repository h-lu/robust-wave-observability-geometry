module

public import Solution.HalfLinear

/-! Recover the full differential of a reflected Sobolev representative by uniform convergence of the reflected coordinate derivatives. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace WallSobolev

open Metric Real TopologicalSpace TauCeti TauCeti.PDE
open scoped NNReal Distributions Gradient
variable {m : ℕ}
local notation "V" => Vec (m+1)
local notation "I" => Fin (m+1)
local notation "e" => EuclideanSpace.basisFun I ℝ
local notation "H" => upper m
local notation "μ₊" => Measure.restrict (volume : Measure V) H
local notation "H1" => W1p volume H 2
local notation "H₀₁" => W1p0 volume H 2
local notation "Hs" k:max => Wkp volume H 2 k
local notation "value₁" => W1p.value
local notation "reg" => ContDiff ℝ ∞
local notation "Weak" => HasWeakLineDerivOn volume H
variable {k l : ℕ} {K : Set (Vec (m+1))} {f g h : Vec (m+1) → ℝ} {w u : W1p volume (upper m) 2}
  {a : Vec (m+1) → Matrix (Fin (m+1)) (Fin (m+1)) ℝ} {i j : (Fin (m+1))} {v : Vec (m+1)}
variable {D : Fin (m+1) → W1p volume (upper m) 2}

open Reflect
local notation "D₊" => closedHalf m
local notation "L" => Lp ℝ 2 μ₊
variable {U Z : Wkp volume (upper m) 2 k} {x : Vec (m+1)} {C : ℝ} {b : ℕ}


theorem uniform_sum {E F α : Type*} [NormedAddCommGroup F]
    {s : Finset α} {f : α → ℕ → E → F} {g : α → E → F}
    (ht : ∀ i ∈ s, TendstoUniformly (f i) (g i) atTop) :
    TendstoUniformly (fun n x ↦ ∑ i ∈ s, f i n x) (fun x ↦ ∑ i ∈ s, g i x) atTop := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [Metric.tendstoUniformly_iff]
    exact fun _ h ↦ ⟨0,fun _ _ _ ↦ h⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (ht i (by simp)).add (ih fun j hj ↦ ht j (by simp [hj]))

theorem uniform_cov {f : I → ℕ → V → ℝ} {g : I → V → ℝ}
    (h : ∀ i, TendstoUniformly (f i) (g i) atTop) :
    TendstoUniformly (fun n x ↦ Reflect.cov (fun i ↦ f i n x)) (fun x ↦ Reflect.cov (fun i ↦ g i x)) atTop :=
  uniform_sum fun i _ ↦ (ContinuousLinearMap.toSpanSingleton ℝ
    (EuclideanSpace.proj i : V →L[ℝ] ℝ)).uniformContinuous.comp_tendstoUniformly (h i)

variable {W : Wkp volume (upper m) 2 (k+1)}

def child (W : Hs (k+1)) (i : I) := Wkp.lineDerivL (e i) k W

theorem child_rep (hf : reg f) (hw : Rep W f) (i : I) : Rep (child W i) (dd f i) :=
  ⟨(dd_smooth hf i).continuous.continuousOn,
    ((Wkp.hasWeakLineDerivOn_lineDerivL (e i) k W).congr_ae hw.eq).ae_eq (dd_weak hf i)⟩

theorem derivative (hw : Compact W) (hk : m+1 ≤ k) (b : ℕ) (x : V) :
    HasFDerivAt (readout b (Wkp.value (k+1) W))
      (Reflect.cov (fun i ↦ readout (index b i) (Wkp.value k (child W i)) x)) x := by
  obtain ⟨K,hK,hW⟩ := hw
  obtain ⟨u,f,ht,hf⟩ := smooth_dense W hK hW
  have hr (n : ℕ) : Rep (u n) (f n) :=
    ⟨(hf n).1.continuous.continuousOn,(hf n).2.2⟩
  have hc (n : ℕ) : Compact (u n) := Compact.of_smooth (hf n).2.1 (hf n).2.2
  have hl : TendstoUniformly (fun n ↦ Reflect.extend b (f n)) (readout b
      (Wkp.value (k+1) W)) atTop := by
    simp_rw [←fun n ↦ (hr n).read b]
    exact read_limit (Nat.le_succ_of_le hk) ⟨K,hK,hW⟩ hc ht b
  have hd (i : I) : TendstoUniformly (fun n ↦ Reflect.extend (index b i) (dd (f n) i))
      (readout (index b i) (Wkp.value k (child W i))) atTop := by
    have hs (n : ℕ) := child_rep (hf n).1 (hr n) i
    simp_rw [←fun n ↦ (hs n).read (index b i)]
    exact read_limit hk (Compact.diff ⟨K,hK,hW⟩ i) (fun n ↦ (hc n).diff i)
      (((Wkp.lineDerivL (e i) k).continuous.tendsto W).comp ht) _
  exact hasFDerivAt_of_tendstoUniformly (uniform_cov hd)
    (fun n ↦ smooth_derivative b (hf n).1 (hf n).2.1) (fun y ↦ hl.tendsto_at y) x

end WallSobolev

end RobustWave
