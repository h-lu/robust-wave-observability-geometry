module

public import Solution.LocalGuide

/-! Frequency, aperture and shift of the prescribed family of real waves centered at a chart point. -/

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
open Divide Optics Waves Lorentz.Repair
open scoped Classical
local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
local notation:max "Reg" n:max => ContMDiff (Iₛ n) 𝓘(ℝ,ℝ) ∞
variable {r : X → ℝ} {f : ℝ × X → ℝ} {A : MassLaw d X}
  {a b z : Site d} {ξ : Vec d} {u₀ : ℝ × X} {D : Beam d}

namespace Scene
variable (C : Scene B r f A)
open Measurement
variable (U : Ortho.Basis B C.p C.o.2 C.ρ)
open Select (Pencil RayIndex ToneIndex ColumnIndex)
namespace Guide
variable {C U} (G : C.Guide U) {k m : ℝ} {i : ColumnIndex d} {j : RayIndex d} {w₀ : Bool}


def aperture (k : ℝ) := (max 2 k)⁻¹ ^ 2

theorem step (k : ℝ) : aperture k ∈ Ioc (0:ℝ) (1/4) := by
  have h : 2 ≤ max 2 k := le_max_left ..
  have hp : 0 < max 2 k := by linarith
  unfold aperture
  exact ⟨by positivity,by
    rw [inv_pow,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)⟩

def pencil (z : Site d) (k : ℝ) : Pencil d :=
  ⟨G.dir z,G.unit z,G.dim,aperture k,step k,1,le_rfl,0⟩

def ray (z : Site d) (k : ℝ) (j : RayIndex d) := (G.pencil z k).ray j
def label (z : Site d) (k : ℝ) (j : RayIndex d) :=
  C.L.aim (z.2,U.F z.2 (G.ray z k j))

def ratio (b : Bool) : ℝ := if b then 2 else 1
theorem one (b : Bool) : 1 ≤ ratio b := by cases b <;> norm_num [ratio]
theorem two (b : Bool) : ratio b ≤ 2 := by cases b <;> norm_num [ratio]
theorem pos (b : Bool) : 0 < ratio b := zero_lt_one.trans_le (one b)

def base (z : Site d) (k : ℝ) (i : ColumnIndex d) : Site d := (-1,G.ray z k i.1.1)

theorem color (z : Site d) (k : ℝ) (i : ColumnIndex d) :
    (G.pencil z k).tone i.1 = ratio i.1.2 • G.base z k i := by
  have hl : (G.pencil z k).length i.1.2 = ratio i.1.2 := by simp [Pencil.length,pencil,ratio]
  have hf : (G.pencil z k).freq i.1.2 = ratio i.1.2 := by
    rw [Pencil.freq,hl,show (G.pencil z k).N = 0 from rfl,zero_pow (by decide : (2:ℕ) ≠ 0),
      add_zero,Real.sqrt_sq (pos _).le]
  simp [Pencil.tone,hf,hl,Select.phase,base,ray]

theorem model (z : Site d) (k : ℝ) (i : ColumnIndex d) :
    Select.Screen.model (G.pencil z k) i = Measurement.aim i.2 (ratio i.1.2 • G.base z k i) := by
  rw [Select.Screen.model,G.color]; rfl

def turn (w : Bool) := if w then Real.pi/2 else 0

def beam (w : Bool) (z : Site d) (k m : ℝ) (i : ColumnIndex d) : Beam d where
  K := k
  mass := m
  freq := ratio i.1.2 * k^24
  ξ := G.label z k i.1.1
  center := C.T.back (G.label z k i.1.1,z)
  shift := Measurement.angle i.2 - turn w - ratio i.1.2*k^24*C.T.phi (G.label z k i.1.1) z

theorem high (w : Bool) (z : Site d) (k m : ℝ) (i : ColumnIndex d) :
    k^24 ≤ (G.beam w z k m i).freq :=
  le_mul_of_one_le_left (by positivity) (one _)

theorem valid (hk : 1 ≤ k) (hm : |m| ≤ k) :
    (G.beam w₀ z k m i).Valid :=
  ⟨hk,hm,(pow_le_pow_right₀ hk (by decide : 3 ≤ 24)).trans (G.high ..)⟩

theorem inverse (hk : 0 < k) :
    ratio i.1.2 / (G.beam w₀ z k m i).freq = (k^24)⁻¹ := by
  have hp := pos i.1.2
  simp only [beam]; field_simp

theorem phase :
    let D := G.beam w₀ z k m i
    D.freq * C.T.phi D.ξ z + D.shift + turn w₀ = Measurement.angle i.2 := by
  simp only [beam]; ring

end Guide
end Scene

end Rays

end RobustWave
