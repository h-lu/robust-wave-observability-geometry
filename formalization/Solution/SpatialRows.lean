module

public import Solution.VaryingQuotient
public import Mathlib.Data.Sym.Card

/-! Finite arrays for the free Cauchy jets and for their limiting wall coordinates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery

open Layer
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
variable {d : ℕ}
local notation "V" => Vec d
local notation "I" => Fin d
local notation "e" => @axis d
variable {f g r a b w : Vec d → ℝ} {x y z u v : Vec d}


abbrev Short (n : ℕ) := ℝ × (Fin n → ℝ)
abbrev Long (n : ℕ) := Short n × (Sym2 (Fin n) → ℝ)
abbrev Initial (n : ℕ) := Long n × Short n
abbrev Deep (n : ℕ) := (Long n × Short n × ℝ) × (Short n × ℝ)
abbrev Trace (n : ℕ) := (Long n × ℝ) × Short n

theorem dim (d : ℕ) : Module.finrank ℝ (Initial (d+1)) = Module.finrank ℝ (Deep d) := by
  simp only [Initial,Long,Short,Deep,Module.finrank_prod,Module.finrank_self,Module.finrank_pi,
    Fintype.card_fin,Sym2.card]
  rw [Nat.choose_succ_succ (d+1) 1,Nat.choose_one_right]
  rw [show Nat.succ 1 = 2 from rfl]
  omega

variable {m : ℕ}

structure Directions (d m : ℕ) where
  D : Fin m → Vec d → Vec d
  reg : ∀ i, ContDiff ℝ ∞ (D i)

def standard (d : ℕ) : Directions d d := ⟨fun i _ ↦ axis i,fun _ ↦ contDiff_const⟩

namespace Directions
variable (L : Directions d m)

def act (i : Fin m) (f : V → ℝ) (x : V) : ℝ := δ (L.D i x) f x

def short (f : V → ℝ) (x : V) : Short m :=
  (f x, fun i ↦ L.act i f x)

def long (f : V → ℝ) (x : V) : Long m :=
  (L.short f x,Sym2.lift ⟨fun i j ↦ (L.act i (L.act j f) x + L.act j (L.act i f) x)/2,
    fun i j ↦ by dsimp only; rw [add_comm]⟩)

theorem act_reg (hf : Sm f) (i) : Sm (L.act i f) :=
  (hf.fderiv_right (by simp)).clm_apply (L.reg i)

theorem act_germ (he : f =ᶠ[𝓝 x] g) (i) : L.act i f =ᶠ[𝓝 x] L.act i g :=
  (he.fderiv (𝕜:=ℝ)).mono fun _ h ↦ DFunLike.congr_fun h _

theorem short_germ (he : f =ᶠ[𝓝 x] g) : L.short f x = L.short g x :=
  Prod.ext he.eq_of_nhds (funext fun i ↦ (L.act_germ he i).eq_of_nhds)

theorem long_germ (he : f =ᶠ[𝓝 x] g) : L.long f x = L.long g x := by
  apply Prod.ext (L.short_germ he)
  apply funext
  apply Sym2.ind
  intro i j
  simp only [long,Sym2.lift_mk,(L.act_germ (L.act_germ he _) _).eq_of_nhds]

theorem standard_entry (hf : Sm f) (x : V) (i j : I) :
    ((standard d).long f x).2 s(i,j) = δ (e i) (δ (e j) f) x := by
  change (δ (e i) (δ (e j) f) x + δ (e j) (δ (e i) f) x)/2 = _
  rw [δ_swap hf (e j)]
  ring

end Directions

end Recovery

end RobustWave
