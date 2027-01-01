module

public import Solution.LocalRows

/-! A single coefficient array for the entire positive-height set. The finite expressions agree as germs even across changes of band or active branch. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Packet
open Metric Real Layer Lorentz.Repair Select
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {P : StarFront.Region d} {x y z : Flat d} {J : ℝ}

open StarFront
abbrev Index (P : Region d) := Station P × ColumnIndex d
abbrev Coeff (P : Region d) := Index P → ℝ

theorem smooth_sum {α : Type*} {A : Finset α} {f : α → Flat d → ℝ}
    (h : ∀ i ∈ A, Sm (f i)) : Sm (∑ i ∈ A, f i) := by
  rw [show (∑ i ∈ A, f i) = fun x ↦ ∑ i ∈ A, f i x by funext x; simp]
  exact ContDiff.sum h

namespace Batch
variable (Q : Batch P) (u : Coeff P)

def keys (z : Flat d) : Finset (Index P) := Q.localSet z ×ˢ Finset.univ
def atom (j : Index P) := j.1.column Q j.2
def block (S : Station P) := ∑ j : ColumnIndex d, u (S,j) • S.column Q j
def waves (z : Flat d) := ∑ S ∈ Q.localSet z, Q.block u S z
def pool (z : Flat d) := ∑ S ∈ Q.localSet z, S.cover Q z

def shell (P : Region d) (z : Flat d) := Packet.clip (P.r⁻¹ • (z.2-P.p))
def inner := shell P * Q.core
def base := shell P * Q.env
def trial := Q.inner + Q.waves u
def H := Q.base + Q.pool

theorem wave_expansion (hz : 0 < P.h z) :
    Q.waves u =ᶠ[𝓝 z] ∑ j ∈ Q.keys z, u j • Q.atom j := by
  rw [keys,Finset.sum_product]
  apply Q.local_sum (F:=Q.block u) _ hz
  intro S y hy
  rw [block,Finset.sum_apply]
  exact Finset.sum_eq_zero fun j _ ↦ by simp [(Station.column_off hy j).eq_of_nhds]

theorem pool_expansion (hz : 0 < P.h z) :
    Q.pool =ᶠ[𝓝 z] ∑ S ∈ Q.localSet z, S.cover Q :=
  Q.local_sum (F:=fun S ↦ S.cover Q) (fun _ _ h ↦ (Station.cover_off h).eq_of_nhds) hz

theorem shell_reg (P : Region d) : Sm (shell P) :=
  clip_reg.comp ((contDiff_const (c:=P.r⁻¹)).smul (contDiff_snd.sub contDiff_const))

theorem env_reg : Sm Q.env :=
  Real.contDiff_exp.comp (contDiff_const.mul
    ((Complex.reCLM.contDiff.comp (Kernel.distC_reg P.p Q.Tpos)).sub contDiff_const))

theorem core_reg : Sm Q.core := Kernel.core_reg _ Q.Tpos _
theorem inner_reg : Sm Q.inner := (shell_reg P).mul Q.core_reg
theorem base_reg : Sm Q.base := (shell_reg P).mul Q.env_reg
theorem atom_reg (j : Index P) : Sm (Q.atom j) := Station.column_reg ..

def model (z : Flat d) := Q.inner + ∑ j ∈ Q.keys z, u j • Q.atom j
theorem model_reg (z : Flat d) : Sm (Q.model u z) :=
  Q.inner_reg.add (smooth_sum fun j _ ↦ contDiff_const.smul (Q.atom_reg j))

theorem trial_model (hz : 0 < P.h z) : Q.trial u =ᶠ[𝓝 z] Q.model u z :=
  (EventuallyEq.refl _ _).add (Q.wave_expansion u hz)

theorem pool_nonneg (z : Flat d) : 0 ≤ Q.pool z :=
  Finset.sum_nonneg fun _ _ ↦ Station.cover_nonneg ..

theorem shell_nonneg (z : Flat d) : 0 ≤ shell P z := bump.nonneg

theorem base_nonneg (z : Flat d) : 0 ≤ Q.base z :=
  mul_nonneg (shell_nonneg z) (Q.env_pos _).le

theorem covered {S : Station P} (hS : S ∈ Q.localSet z) (hn : S.near Q z) :
    Q.side S.c ≤ Q.pool z := by
  rw [←hn.cover]
  exact Finset.single_le_sum (f:=fun S : Station P ↦ S.cover Q z)
    (fun _ _ ↦ Station.cover_nonneg ..) hS

theorem side_le (hz : P.Active z) (he : P.r/100 ≤ ‖z.2-P.p‖) :
    Q.side z ≤ exp 1 * Q.pool z := by
  obtain ⟨S,hS,hn⟩ := Q.local_hit hz he
  exact hn.reverse.trans (mul_le_mul_of_nonneg_left (Q.covered hS hn) (exp_pos _).le)

end Batch

end Packet

end RobustWave
