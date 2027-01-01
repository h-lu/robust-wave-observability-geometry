module

public import Solution.CarrierOrder

/-! Bounds on the exact differentiated oscillations, including a quantitative estimate for the leading symbol. -/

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


variable {T} {K : ℝ}

theorem Budget.turns (hb : T.Budget m K) (hw : w.length ≤ m)
    (hu : ‖w.get‖ ≤ m) (hJ : ‖J‖ ≤ m) :
    |T.turns w (T.whole m) J| ≤ K ∧ |T.turns w (T.rem m) J| ≤ K := by
  have h := hb _ hw (w.get,J) (by simpa [Prod.norm_def] using And.intro hu hJ)
  simp only [sample,List.ofFn_get] at h
  exact ⟨h.1,h.2.1⟩

theorem Budget.approx (hb : T.Budget m K) (hw : w.length ≤ m)
    (hu : ‖w.get‖ ≤ m) (hJ : ‖(η,angle q,Y)‖ ≤ m) :
    |T.turns w (T.whole m) (η,angle q,Y) -
      T.amp 0 Y * T.symbol w Y * cos (q + w.length * (Real.pi/2))| ≤ K * |η| := by
  let X : Args d w.length := (w.get,η,angle q,Y)
  let X' : Args d w.length := (w.get,0,angle q,Y)
  have hx : ‖X‖ ≤ m := by simpa [X,Prod.norm_def] using And.intro hu hJ
  have hx' : ‖X'‖ ≤ m := by
    simp only [X,Prod.norm_def,max_le_iff] at hx
    simp only [X',Prod.norm_def,max_le_iff,norm_zero]
    exact ⟨hx.1,Nat.cast_nonneg _,hx.2.2⟩
  have he : ‖X-X'‖ = |η| := by
    simp [X,X',Prod.norm_def,Real.norm_eq_abs]
  have h := hb.lip hw hx hx'
  rw [he] at h
  simpa only [X,X',sample,List.ofFn_get,T.turns_zero] using h

theorem Budget.field (hb : T.Budget m K) (hp : p.1 ≠ 0) (hc : η*l*p.1^2 = 1)
    (hw : w.length ≤ m) (hu : ‖w.get‖ ≤ m) (hJ : ‖T.roll p ξ y₀ l q η z‖ ≤ m) :
    |word w (T.field p ξ y₀ l q η m) z| ≤ |l|^w.length * K ∧
    |word w (T.rem m ∘ T.roll p ξ y₀ l q η) z| ≤ |l|^w.length * K := by
  have h := hb.turns hw hu hJ
  rw [T.whole_roll,T.turns_df hp hc (T.whole_reg m),T.turns_df hp hc (T.rem_reg m)]
  simp only [Pi.smul_apply,smul_eq_mul,Function.comp_apply,abs_mul,abs_pow]
  exact ⟨mul_le_mul_of_nonneg_left h.1 (by positivity),mul_le_mul_of_nonneg_left h.2 (by positivity)⟩

theorem Budget.leading (hb : T.Budget m K) (hp : p.1 ≠ 0) (hc : η*l*p.1^2 = 1)
    (hw : w.length ≤ m) (hu : ‖w.get‖ ≤ m) (hJ : ‖T.roll p ξ y₀ l q η z‖ ≤ m) :
    |word w (T.field p ξ y₀ l q η m) z / l^w.length -
      T.amp 0 (T.place p ξ y₀ z) * T.symbol w (T.place p ξ y₀ z) * tone l q w.length (T.phi ξ) z|
        ≤ K * |η| := by
  have hl : l ≠ 0 := by intro he; simp [he] at hc
  rw [T.whole_roll,T.turns_df hp hc (T.whole_reg m),Pi.smul_apply,smul_eq_mul,
    mul_div_cancel_left₀ _ (pow_ne_zero _ hl)]
  exact hb.approx hw hu (Y:=T.place p ξ y₀ z) (η:=η) (q:=l*T.phi ξ z+q) hJ

end Tube

end Rays.Waves

end RobustWave
