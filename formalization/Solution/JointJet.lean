module

public import Solution.Profiles

/-! First and second derivatives of an additive space and time comparison in common chart coordinates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays

open Metric
open scoped NNReal
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p : X} {x y u v w : Vec d} {s t : ℝ}
variable {z : Site d} {j : Joint d} {l : Cov d} {q : Jet d}
  {a : Data d} {ρ : Vec d → ℝ} {b C : ℝ} {S F : Set (ℝ × X)}
  {U V : Set (Site d)} {H : TwoForm (Site d)} {G : TwoForm (Joint d)}

variable {r : ℝ × X} {g : X → X × ℝ} {M : ℝ → Set ((ℝ × X) × (ℝ × X) × ℝ × X)}
    {K L R T : Set (ℝ × X)}
open WallChart

variable {Φ : (ℝ × X) × (ℝ × X) → ℝ} {i : (ℝ × X) × (ℝ × X)}
    {φ : Joint d → ℝ}

open Profile
variable {τ : TimeCost} {A : Flight B p x} {e θ : ℝ} {m : X → ℝ} {L₀ : X × X → ℝ}
    {J₀ : Joint d → ℝ} {P : Grid B} {η : ℝ}


def spatial (d : ℕ) : Joint d →L[ℝ] Phase d :=
  (ContinuousLinearMap.snd ℝ ℝ (Vec d)).prodMap (ContinuousLinearMap.snd ℝ ℝ (Vec d))
def temporal (d : ℕ) : Joint d →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (Vec d)).prodMap (ContinuousLinearMap.fst ℝ ℝ (Vec d))

def together (f : Phase d → ℝ) (τ : TimeCost) (j : Joint d) :=
  f (spatial d j) + τ (temporal d j)

theorem along_linear {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : F → ℝ} {x : E}
    (hf : SmAt f (L x)) (v : E) :
    Along (f ∘ L) x v (fderiv ℝ f (L x) (L v)) (fderiv ℝ (fderiv ℝ f) (L x) (L v) (L v)) := by
  refine ⟨(hf.comp x L.contDiff.contDiffAt).of_le (by simp),?_,?_⟩
  · rw [fderiv_comp _ (hf.differentiableAt (by simp)) L.differentiableAt,L.fderiv]
    rfl
  rw [c2_chain (hf.of_le (by simp)) L.contDiff.contDiffAt]
  simp only [L.fderiv,fderiv_const_apply,zero_apply,map_zero,add_zero]
  exact c2_second (hf.of_le (by simp)) _ _

variable {f : Phase d → ℝ}
theorem together_reg (hf : SmAt f (spatial d j)) (ht : SmAt τ (temporal d j)) :
    SmAt (together f τ) j :=
  (hf.comp j (spatial d).contDiff.contDiffAt).add (ht.comp j (temporal d).contDiff.contDiffAt)

theorem together_df (hf : SmAt f (spatial d j)) (ht : SmAt τ (temporal d j)) (u : Joint d) :
    fderiv ℝ (together f τ) j u =
      fderiv ℝ f (spatial d j) (spatial d u) + fderiv ℝ τ (temporal d j) (temporal d u) :=
  ((along_linear _ hf u).add (along_linear _ ht u)).first

theorem together_second (hf : SmAt f (spatial d j)) (ht : SmAt τ (temporal d j)) (u : Joint d) :
    fderiv ℝ (fderiv ℝ (together f τ)) j u u =
      fderiv ℝ (fderiv ℝ f) (spatial d j) (spatial d u) (spatial d u) +
      fderiv ℝ (fderiv ℝ τ) (temporal d j) (temporal d u) (temporal d u) := by
  rw [←c2_second ((together_reg hf ht).of_le (by simp))]
  exact ((along_linear _ hf u).add (along_linear _ ht u)).second

theorem together_src (hf : SmAt f (spatial d j)) (ht : SmAt τ (temporal d j)) (u : Site d) :
    srcCov (fderiv ℝ (together f τ) j) u =
      fderiv ℝ f (spatial d j) (u.2,0) + fderiv ℝ τ (temporal d j) (u.1,0) :=
  together_df hf ht (u,0)

theorem together_dst (hf : SmAt f (spatial d j)) (ht : SmAt τ (temporal d j)) (u : Site d) :
    dstCov (fderiv ℝ (together f τ) j) u =
      fderiv ℝ f (spatial d j) (0,u.2) + fderiv ℝ τ (temporal d j) (0,u.1) :=
  together_df hf ht (0,u)

end Rays

end RobustWave
