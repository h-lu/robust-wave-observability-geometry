module

public import Solution.OddApprox
public import TauCeti.Analysis.Sobolev.WeakDeriv.Symmetry
public import TauCeti.Analysis.Sobolev.Wkp.Leibniz

/-! Sobolev order on the coordinate half-space. The functions below are representatives and all weak derivative and support identities are local to that half-space. -/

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


def Order (k : ℕ) (f : V → ℝ) :=
  ∃ U : Hs k, Wkp.value k U =ᵐ[μ₊] f

def Held (f : V → ℝ) (K : Set V) := ∀ᵐ x ∂μ₊, x ∉ K → f x = 0

theorem Held.diff (hh : Held f K) (hK : IsCompact K) (hd : Weak f g v) : Held g K :=
  hd.ae_eq_zero_of_isOpen hK.isClosed.isOpen_compl hh

theorem Held.congr (hh : Held f K) (he : f =ᵐ[μ₊] g) : Held g K := by
  filter_upwards [hh,he] with x hx hx' using hx' ▸ hx

namespace Order

theorem congr (hf : Order k f) (he : f =ᵐ[μ₊] g) : Order k g :=
  hf.imp fun _ hu ↦ hu.trans he

theorem mem (hf : Order k f) : MemLp f 2 μ₊ := by
  obtain ⟨u,hu⟩ := hf
  exact (Lp.memLp (Wkp.value k u)).ae_eq hu

theorem zero_iff : Order 0 f ↔ MemLp f 2 μ₊ :=
  ⟨mem,fun h ↦ ⟨h.toLp f,by rw [Wkp.value_zero]; exact h.coeFn_toLp⟩⟩

theorem one (u : H1) : Order 1 (value₁ u) := ⟨u,by erw [Wkp.value_one]⟩

theorem weaken (hf : Order k f) (hl : l ≤ k) : Order l f := by
  obtain ⟨U,hU⟩ := hf
  exact ⟨Wkp.toOrderL hl U,by rw [Wkp.value_toOrderL]; exact hU⟩

theorem zero (k : ℕ) : Order (m:=m) k 0 := by
  refine ⟨0,?_⟩
  rw [←Wkp.valueL_apply,map_zero]
  exact Lp.coeFn_zero ..

theorem add (hf : Order k f) (hg : Order k g) : Order k (fun x ↦ f x + g x) := by
  obtain ⟨U,hU⟩ := hf
  obtain ⟨W,hW⟩ := hg
  refine ⟨U+W,?_⟩
  rw [Wkp.value_add]
  exact (Lp.coeFn_add ..).trans (hU.add hW)

theorem sum {α : Type*} {s : Finset α} {u : α → V → ℝ}
    (hh : ∀ i ∈ s, Order k (u i)) : Order k (fun x ↦ ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using! (zero (m:=m) k)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hh i (by simp)).add (ih fun j hj ↦ hh j (by simp [hj]))

theorem neg (hf : Order k f) : Order k (fun x ↦ -f x) := by
  obtain ⟨U,hU⟩ := hf
  refine ⟨-U,?_⟩
  rw [←Wkp.valueL_apply,map_neg,Wkp.valueL_apply]
  exact (Lp.coeFn_neg ..).trans hU.neg

theorem cut (hf : Order k f) (hg : reg g) (hc : HasCompactSupport g) :
    Order k (fun x ↦ g x * f x) := by
  obtain ⟨U,hU⟩ := hf
  obtain ⟨W,hW⟩ := Wkp.exists_value_ae_eq_mul_of_hasCompactSupport k hg hc U
  exact ⟨W,hW.trans ((EventuallyEq.refl _ g).mul hU)⟩

theorem mul (hf : Order k f) (hK : IsCompact K) (hh : Held f K) (hg : reg g) :
    Order k (fun x ↦ g x * f x) := by
  obtain ⟨χ,hχ,_,he,hc,_⟩ := hK.exists_contDiff_cutoff_eventuallyEq_one isOpen_univ (subset_univ _)
  apply (hf.cut (hχ.mul hg) (HasCompactSupport.mul_right hc)).congr
  filter_upwards [hh] with x hx
  by_cases h : x ∈ K
  · rw [show χ x = 1 from mem_of_mem_nhds (he x h),one_mul]
  rw [hx h,mul_zero,mul_zero]

theorem derive (hf : Order (k+1) f) (hd : Weak f g v) : Order k g := by
  obtain ⟨u,hu⟩ := hf
  exact ⟨Wkp.lineDerivL v k u,((Wkp.hasWeakLineDerivOn_lineDerivL v k u).congr_ae hu).ae_eq hd⟩

theorem of_derivatives (hf : MemLp f 2 μ₊)
    (hd : ∀ i : I, ∃ g, Weak f g (e i) ∧ Order k g) : Order (k+1) f := by
  obtain ⟨W,hW⟩ := Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn e (hf.toLp f) k
    (fun i ↦ by
      obtain ⟨g,hg,U,hU⟩ := hd i
      exact ⟨U,(hg.congr_ae hf.coeFn_toLp.symm).congr_ae_deriv hU.symm⟩)
  exact ⟨W,by rw [hW]; exact hf.coeFn_toLp⟩

end Order

end WallSobolev

end RobustWave
