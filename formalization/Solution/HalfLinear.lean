module

public import Solution.ReflectionGluing
public import Solution.HalfTangential

/-! A single point evaluation convention for all Sobolev orders. Reflection is linear on compactly supported states above the embedding threshold. -/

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


def Compact (U : Hs k) := ∃ K, IsCompact K ∧ Held (Wkp.value k U) K

theorem Compact.of_smooth (hc : HasCompactSupport f) (he : Wkp.value k U =ᵐ[μ₊] f) :
    Compact U := by
  refine ⟨_,hc.isCompact,?_⟩
  filter_upwards [he] with y hy hx
  exact hy.trans (image_eq_zero_of_notMem_tsupport hx)

theorem Compact.diff {W : Hs (k+1)} (h : Compact W) (i : I) :
    Compact (Wkp.lineDerivL (e i) k W) := by
  obtain ⟨K,hK,hw⟩ := h
  exact ⟨K,hK,hw.diff hK (Wkp.hasWeakLineDerivOn_lineDerivL ..)⟩

theorem Compact.sub (hu : Compact U) (hz : Compact Z) : Compact (U-Z) := by
  obtain ⟨K,hK,hU⟩ := hu
  obtain ⟨K',hK',hZ⟩ := hz
  refine ⟨_,hK.union hK',?_⟩
  rw [Wkp.value_sub]
  filter_upwards [hU,hZ,Lp.coeFn_sub (Wkp.value k U) (Wkp.value k Z)] with x hx hy he h
  rw [he,Pi.sub_apply,hx (fun a ↦ h (Or.inl a)),hy (fun a ↦ h (Or.inr a)),sub_zero]

def view (u : L) : V → ℝ := by
  classical
  exact if h : ∃ f, ContinuousOn f D₊ ∧ u =ᵐ[μ₊] f then h.choose else 0

def readout (b : ℕ) (u : L) := Reflect.extend b (view u)

theorem Rep.selected (h : Rep U f) : Rep U (view (Wkp.value k U)) := by
  have he : ∃ g, ContinuousOn g D₊ ∧ Wkp.value k U =ᵐ[μ₊] g :=
    ⟨f,h.cont,h.eq⟩
  rw [view,dite_eq_left he]
  exact ⟨he.choose_spec.1,he.choose_spec.2⟩

theorem Rep.read (h : Rep U f) (b : ℕ) :
    readout b (Wkp.value k U) = Reflect.extend b f :=
  extend_congr _ (h.selected.unique h)

theorem Checks.bound (hc : Checks m k C) (hu : Compact U) (h : Rep U f) :
    ∀ x ∈ D₊, ‖f x‖ ≤ C * ‖U‖ := by
  obtain ⟨K,hK,hU⟩ := hu
  obtain ⟨g,hg,hb⟩ := hc.rep hK hU
  intro x hx
  rw [h.unique hg hx]
  exact hb x hx

theorem Compact.rep (hu : Compact U) (hk : m+1 ≤ k) : Rep U (view (Wkp.value k U)) := by
  obtain ⟨K,hK,hU⟩ := hu
  obtain ⟨_,hc⟩ := estimate hk
  obtain ⟨g,hg,_⟩ := hc.rep hK hU
  exact hg.selected

theorem Checks.read_bound (hc : Checks m k C) (hu : Compact U) (hk : m+1 ≤ k)
    (b : ℕ) (x : V) : ‖readout b (Wkp.value k U) x‖ ≤ ((1 + budget b) * C) * ‖U‖ := by
  rw [mul_assoc]
  exact extend_bound b (hc.bound hu (hu.rep hk)) x

theorem read_add (hu : Compact U) (hz : Compact Z) (hk : m+1 ≤ k) (b : ℕ) :
    readout b (Wkp.value k (U+Z)) = readout b (Wkp.value k U) + readout b (Wkp.value k Z) := by
  obtain ⟨C,hc⟩ := estimate hk
  have hf := hu.rep hk
  have hg := hz.rep hk
  have h : Rep (U+Z) (view (Wkp.value k U) + view (Wkp.value k Z)) := by
    refine ⟨hf.cont.add hg.cont,?_⟩
    rw [Wkp.value_add]
    exact (Lp.coeFn_add ..).trans (hf.eq.add hg.eq)
  exact (h.read b).trans (extend_add b (hc.bound hu hf) (hc.bound hz hg))

theorem read_smul (hu : Compact U) (hk : m+1 ≤ k) (b : ℕ) (a : ℝ) :
    readout b (Wkp.value k (a • U)) = a • readout b (Wkp.value k U) := by
  have hf := hu.rep hk
  have h : Rep (a • U) (a • view (Wkp.value k U)) := by
    refine ⟨continuousOn_const.smul hf.cont,?_⟩
    rw [Wkp.value_smul]
    filter_upwards [Lp.coeFn_smul a (Wkp.value k U),hf.eq] with x hx hx'
    simp only [hx,Pi.smul_apply,hx']
  exact (h.read b).trans (extend_smul b a _)

theorem read_sub (hu : Compact U) (hz : Compact Z) (hk : m+1 ≤ k) (b : ℕ) :
    readout b (Wkp.value k (U-Z)) = readout b (Wkp.value k U) - readout b (Wkp.value k Z) := by
  have he := read_add (hu.sub hz) hz hk b
  rw [sub_add_cancel] at he
  exact eq_sub_of_add_eq he.symm

theorem read_limit (hk : m+1 ≤ k) (hu : Compact U) {z : ℕ → Hs k} (hz : ∀ n, Compact (z n))
    (hl : Tendsto z atTop (𝓝 U)) (b : ℕ) :
    TendstoUniformly (fun n ↦ readout b (Wkp.value k (z n)))
      (readout b (Wkp.value k U)) atTop := by
  obtain ⟨C,hc⟩ := estimate hk
  have ht : Tendsto (fun n ↦ ((1+budget b)*C) * ‖U-z n‖) atTop (𝓝 0) :=
    by simpa using (tendsto_const_nhds (x:=U) |>.sub hl).norm.const_mul ((1+budget b)*C)
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn x
  rw [dist_eq_norm,← Pi.sub_apply,← read_sub hu (hz n) hk]
  exact (hc.read_bound (hu.sub (hz n)) hk b x).trans_lt hn

end WallSobolev

end RobustWave
