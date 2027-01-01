module

public import Solution.QuarterJet

/-! Exact component formulas at a centered beam with a prescribed phase and projected differential. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays.Measurement

open Metric
open scoped NNReal
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
open Layer Select Lorentz.Repair
open Waves (Slot)
variable {n d : ℕ} {u v w : Site d → Site d} {f g a b : Site d → ℝ} {x y z : Site d}
  {l h r s : ℝ} {i j : Slot n}
local notation "slot" => Lorentz.Repair.entry
open Packet (word word_cons word_nil)
variable {m : ℕ} {w₀ : List (Site d)} {w₁ : List (Field d)}
open Waves Real
variable {ι : Type*} {μ : Filter ι} {D : ι → Beam d} {Z : ι → Site d}
    {T : Tube d} {F : Op d} {P : Mark d}
variable (A : Frame d n) (E : Vec n →ₗᵢ[ℝ] Vec d)
  (T₀ : Tube d) (b₀ : Bool) (p : Site d) (c : ℝ) (B : Beam d) (w' : List (Field d))


structure Locked (z : Site d) : Prop where
  angle : B.freq*T₀.phi B.ξ z + B.shift + w'.length*(Real.pi/2) = Measurement.angle b₀
  phase : ∀ i, covector T₀ B z (A.vec i z) = pairing p (Screen.up E (basisST i))

def gain (z : Site d) := spread T₀ B z * highest w' z (covector T₀ B z)

def errJet (z : Site d) :=
  B.K^10 • (A.sample (c/B.freq) (B.freq^w'.length)⁻¹ (act w' (B.wave T₀)) z -
    gain T₀ B w' z • Screen.trim E (aim b₀ (c • p)))

variable {A E T₀ b₀ p c B w'}
variable (H : Locked A E T₀ b₀ p B w' z)
include H

namespace Locked

theorem oscillator (m : ℕ) :
    tone B.freq B.shift (w'.length+m) (T₀.phi B.ξ) z = cycle b₀ m := by
  rw [tone,cycle,Nat.cast_add,add_mul,←add_assoc,H.angle]

theorem value (c : ℝ) : (errJet A E T₀ b₀ p c B w' z).1.1 =
    delta T₀ B z w'.length (act w') (highest w') := by
  have he := H.oscillator 0
  simp only [Nat.add_zero] at he
  simp only [errJet,Prod.smul_fst,Prod.fst_sub,A.value,aim_value,smul_eq_mul,delta,
    lead,he,gain]
  ring

theorem grad (c : ℝ) (i : Slot n) :
    slot i (errJet A E T₀ b₀ p c B w' z).1.2 =
    c * delta T₀ B z (A.vec i::w').length (act (A.vec i::w')) (highest (A.vec i::w')) := by
  simp only [errJet,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,map_smul,map_sub,
    A.grad,aim_grad,smul_eq_mul,delta,lead,List.length_cons,H.oscillator 1,gain,highest,
    act_head,List.map_cons,List.prod_cons,H.phase]
  simp only [pow_succ,mul_inv,div_eq_mul_inv]
  ring

theorem bend (c : ℝ) (i j : Slot n) :
    slot j ((errJet A E T₀ b₀ p c B w' z).2 (basisST i)) =
    c^2 * delta T₀ B z (A.vec j::A.vec i::w').length (act (A.vec j::A.vec i::w'))
      (highest (A.vec j::A.vec i::w')) := by
  simp only [errJet,Prod.smul_snd,Prod.snd_sub,smul_apply,sub_apply,map_smul,map_sub,
    A.bend,aim_bend,smul_eq_mul,delta,lead,List.length_cons,H.oscillator 2,gain,highest,
    act_head,List.map_cons,List.prod_cons,H.phase,show ∀ n : ℕ, n+1+1=n+2 from fun n ↦ rfl]
  simp only [pow_add,mul_inv,div_eq_mul_inv,inv_pow]
  ring

end Locked

end Rays.Measurement

end RobustWave
