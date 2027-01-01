module

public import Solution.CarrierSymbol

/-! Joint smoothness of normalized derivatives with all direction slots varying independently. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays.Waves

open Layer Real Metric
open scoped NNReal
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
variable {d : ℕ} {x y z u v : Site d} {s t l k r : ℝ} {a b f g h V : Site d → ℝ}
variable {P : Operator d} {m n : ℕ} {q : ℝ}

namespace Tube
variable (T : Tube d) {ξ : Vec d} {Y : Env d} {A C : Profile d} {p : Knobs} {y₀ : Site d}
open Packet (word word_nil word_cons word_reg)
variable {η : ℝ} {J : Circle d} {F G : State d} {w : List (Site d)}


theorem vary_reg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : Sm F) (w : List (E → Site d)) (hw : ∀ f ∈ w, Sm f) :
    Sm (fun b : E × Circle d ↦ T.turns (w.map (fun f ↦ f b.1)) F b.2) := by
  induction w with
  | nil => exact h.comp contDiff_snd
  | cons u w ih =>
    let A := fun b : E × Circle d ↦ T.turns (w.map (fun f ↦ f b.1)) F b.2
    have ha : Sm A := ih fun f hf ↦ hw f (by simp [hf])
    have hu := hw u (by simp)
    have he : (fun b : E × Circle d ↦ T.turns ((u::w).map (fun f ↦ f b.1)) F b.2) =
        fun b ↦ fderiv ℝ A b (0,T.speed b.2 (u b.1)) := by
      funext b
      have hh := (ha.differentiable (by simp) b).hasFDerivAt.comp b.2
        (hasFDerivAt_prodMk_right (𝕜:=ℝ) b.1 b.2)
      change fderiv ℝ (A ∘ fun J ↦ (b.1,J)) b.2 (T.speed b.2 (u b.1)) = _
      rw [hh.fderiv]
      rfl
    rw [he]
    exact (ha.fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiff_const.prodMk (T.speed_reg.comp (contDiff_snd.prodMk (hu.comp contDiff_fst))))

abbrev Args (d n : ℕ) := (Fin n → Site d) × Circle d

def sample (F : State d) (n : ℕ) (b : Args d n) :=
  T.turns (List.ofFn b.1) F b.2

theorem sample_reg (h : Sm F) (n : ℕ) : Sm (T.sample F n) := by
  let w : List ((Fin n → Site d) → Site d) := List.ofFn (fun j b ↦ b j)
  have hw : ∀ f ∈ w, Sm f := by
    intro f hf
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hf
    exact contDiff_apply ℝ _ j
  simpa only [w,List.map_ofFn,Function.comp_def] using! T.vary_reg h w hw

end Tube

end Rays.Waves

end RobustWave
