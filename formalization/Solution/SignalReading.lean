module

public import Solution.WallSignal

/-! A linear map from free signals and one scalar error to the ordered measured jet. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery.Sensor

open Layer
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
variable {d : ℕ}
local notation "V" => Vec d
local notation "I" => Fin d
local notation "e" => @axis d
variable {f g r a b w : Vec d → ℝ} {x y z u v : Vec d}
open Rays Measurement Select Lorentz.Repair
open Waves (Slot)
variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : Directions d m} {P : Model d} {l h N t : ℝ}
variable (S : Sensor L y E) (N l : ℝ)
local notation "sl" => Lorentz.Repair.entry


def slope (L : Directions d m) (y : V) (s : Signal d) : Slot m → ℝ
  | none => s.g y
  | some i => L.act i s.f y

def curve (s : Signal d) (a : ℝ) : Slot m → Slot m → ℝ
  | none, none => S.top s - N^2 * s.f y + a
  | none, some i | some i, none => L.act i s.g y
  | some i, some j => L.act j (L.act i s.f) y

def read (s : Signal d × ℝ) : Select.Jet m :=
  ((l⁻¹^2 * s.1.f y,l⁻¹ • pack (slope L y s.1)),assemble (S.curve N s.1 s.2))

theorem val (s : Signal d × ℝ) : (S.read N l s).1.1 = l⁻¹^2 * s.1.f y := rfl
theorem grad (s : Signal d × ℝ) (i : Slot m) :
    sl i (S.read N l s).1.2 = l⁻¹ * slope L y s.1 i := by
  simp only [read,map_smul,pack_slot,smul_eq_mul]
theorem bend (s : Signal d × ℝ) (i j : Slot m) :
    sl j ((S.read N l s).2 (basisST i)) = S.curve N s.1 s.2 i j := by
  simp only [read,assemble_basis,pack_slot]

def meter : Signal d × ℝ →ₗ[ℝ] Select.Jet m :=
  bySub (S.read N l) (by
    rintro ⟨s,a⟩ ⟨q,b⟩
    apply jet_ext
    · simp only [Prod.fst_sub,val,Signal.sub_f,Pi.sub_apply,mul_sub]
    · intro i
      cases i <;> simp only [Prod.fst_sub,Prod.snd_sub,map_sub,grad,slope,Signal.sub_g,Signal.sub_f,
        L.act_sub s.hf q.hf,Pi.sub_apply,mul_sub]
    intro i j
    cases i <;> cases j <;>
      simp only [Prod.fst_sub,Prod.snd_sub,sub_apply,map_sub,bend,curve,Signal.sub_g,Signal.sub_f,
        L.act_sub s.hf q.hf,L.act_sub s.hg q.hg,L.act_sub (L.act_reg s.hf _) (L.act_reg q.hf _),
        Pi.sub_apply]; ring) (by
    rintro c ⟨s,a⟩
    apply jet_ext
    · simp only [Prod.smul_fst,val,Signal.scale_f,Pi.smul_apply,smul_eq_mul];ring
    · intro i
      cases i <;> simp only [Prod.smul_fst,Prod.smul_snd,map_smul,grad,slope,Signal.scale_g,
        Signal.scale_f,L.act_scale s.hf,Pi.smul_apply,smul_eq_mul] <;> ring
    intro i j
    cases i <;> cases j <;>
      simp only [Prod.smul_fst,Prod.smul_snd,smul_apply,map_smul,bend,curve,Signal.scale_g,
        Signal.scale_f,L.act_scale s.hf,L.act_scale s.hg,L.act_scale (L.act_reg s.hf _),
        Pi.smul_apply,smul_eq_mul]; ring)

end Recovery.Sensor

end RobustWave
