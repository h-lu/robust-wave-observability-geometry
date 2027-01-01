module

public import Solution.NearShot

/-! Actual launch columns with prescribed Hilbert-space data and their uniform compatibility certificates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery

open Layer Rays Rays.Divide
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec (d+1)) X]
  [MeasurableSpace X] {B : Body (d+1) X} [IsManifold 𝓘(ℝ,Vec (d+1)) ∞ X]
  {hB : Admissible B} {p q : X}
local notation "V" => Vec (d+1)
local notation "Iₘ" => 𝓘(ℝ,V)
local notation "Nice" => ContMDiff Iₘ Iᵣ ∞
local notation "cₚ" => chartAt (Vec (d+1)) p
variable {f g u v R : Vec (d+1) → ℝ} {x y z : Vec (d+1)} {a b r : X → ℝ}
  {P : Model (d+1)} {k : ℕ}
open Dirichlet
variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]
local notation "H₁" => Lp (Vec 1) 2 B.vol
variable {Y : Atlas B} {S : Set X} {w : Lp (Vec 1) 2 B.vol}
open Transmute
local notation "Iₛ" => ModelWithCorners.prod Iᵣ Iₘ
local notation "Reg" => ContMDiff Iₛ Iᵣ ∞
variable {D : Modes hB 1} {T M N t : ℝ}


structure Column (D : Modes hB 1) (M T : ℝ) where
  w : H₁
  c : Bool
  σ : Modes.Window
  ρ : Modes.Window
  room : Room M T
  fits : ρ.rOut ≤ M

namespace Column
variable (C : Column D M T)

theorem aux (C : Column D M T) :
    D.Swing ((H₀.value hB 1) ∘ resolve hB 1 (d+10) ∘ D.average C.σ C.w) :=
  D.softened C.σ C.w (d+10)
def path (C : Column D M T) (N : ℝ) :=
  send C.ρ C.c T N (D.average C.σ C.w)
def data (C : Column D M T) (N t : ℝ) := pairAt (C.path N) t
def wave (C : Column D M T) (Y : Atlas B) (N : ℝ) := C.aux.wave Y C.ρ C.c T N (0 : Fin 1)
def source (C : Column D M T) (Y : Atlas B) (N : ℝ) := C.aux.source Y C.ρ C.c T N (0 : Fin 1)

variable (Y) (N t : ℝ)
theorem regular : Reg (C.wave Y N) := C.aux.wave_reg Y C.ρ C.c C.room.pos N _
theorem boundary (hq : q ∈ frontier B.D) : C.wave Y N (t,q) = 0 :=
  C.aux.wave_wall Y C.ρ C.c C.room.pos N _ hq _

theorem residual (z : ℝ × X) (hz : z.2 ∈ B.D) :
    Lorentz.Repair.defect B (C.wave Y N) (fun _ ↦ N^2+1) z = C.source Y N z :=
  C.aux.actual Y C.ρ C.c C.room.pos N _ hz

theorem pos_read : state hB Y (C.data N t).1 = (fun x ↦ C.wave Y N (t,x)) :=
  funext fun x ↦ ((D.swing_average C.σ C.w).read_resolvent Y C.ρ C.c (d+10)
    C.room.pos N _ (t,x)).symm

theorem path_smooth : Sm (C.path N) :=
  send_smooth _ _ C.room.pos N (D.swing_average C.σ C.w).smooth.continuous

theorem vel_read : state hB Y (C.data N t).2 = (fun x ↦ dt (C.wave Y N) (t,x)) := by
  obtain ⟨A,_,he⟩ := Y.paint_op hB (0:Fin 1) (p:=d+10) (k:=0) (by omega)
  ext1 q
  have he' : (fun s ↦ C.wave Y N (s,q)) = A q ∘ C.path N :=
    funext fun s ↦ (congrFun (C.pos_read Y N s) q).symm.trans (he q _).symm
  rw [dt,he',Modes.map_deriv_line _ (C.path_smooth N),Function.comp_apply,he]
  rfl

theorem valid (I : Instrument hB Y p x) : tasks B p I.O I.F (C.data N t) := by
  constructor
  · apply I.qualifies
    · rw [C.pos_read]
      exact space_reg (C.regular Y N) _
    rw [C.pos_read]
    exact C.aux.fits Y C.ρ C.c C.room.pos N _ _
  apply I.qualifies
  · rw [C.vel_read]
    exact space_reg (dt_reg (C.regular Y N)) _
  rw [C.vel_read]
  exact C.aux.velocity_fits Y C.ρ C.c C.room.pos N _ _

theorem limit : Tendsto (fun z : ℝ × ℝ ↦ C.data z.1 z.2) launchFilter
    (𝓝 (separate (D.average C.σ C.w 0) C.c)) :=
  pair_limit C.room C.fits C.c (D.swing_average C.σ C.w).smooth

theorem quiet {χ : X → ℝ} {L : ℝ} (hχ : Nice χ) (hL : 0 < L)
    (hb : ∀ q ∈ B.D, gradDot B χ χ q ≤ L^2)
    (he : C.w ∈ enabled hB {q | χ q = 0})
    (hq : q ∈ B.D) (hl : L*(C.ρ.rOut+C.σ.rOut) ≤ χ q) : C.wave Y N (t,q) = 0 := by
  obtain ⟨U,hU,hu⟩ := he
  exact D.sent_speed Y 0 (by omega : d+2 ≤ 2*(d+10)+2) hU hχ
    (fun x _ hx ↦ hu _ hx.ne') hL hb hq hl C.room.pos N C.c t

end Column

end Recovery

end RobustWave
