module

public import Solution.CarrierJet

/-! A finite family in any prescribed aperture suffices. The number of directions is independent of the aperture and the mass. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Select
open Metric Real Layer Lorentz.Repair
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} 

abbrev RayIndex (d : ℕ) := Fin d × Bool × Fin 5
abbrev ToneIndex (d : ℕ) := RayIndex d × Bool
abbrev ColumnIndex (d : ℕ) := ToneIndex d × Bool

structure Pencil (d : ℕ) where
  v : Vec d
  unit : ‖v‖ = 1
  dim : 2 ≤ d
  r : ℝ
  step : r ∈ Ioc 0 (1/4)
  l : ℝ
  high : 1 ≤ l
  N : ℝ

def endpoint (i : Fin d) (b : Bool) : Vec d := if b then -axis i else axis i

theorem endpoint_unit (i : Fin d) (b : Bool) : ‖endpoint i b‖ = 1 := by
  cases b <;> simp [endpoint,axis]

namespace Pencil
variable (C : Pencil d)

def path (i : Fin d) (b : Bool) := arc C.dim C.unit (endpoint_unit i b)

def ray (i : RayIndex d) : Vec d := (C.path i.1 i.2.1).dir (C.r*grid i.2.2)

theorem ray_unit (i : RayIndex d) : ‖C.ray i‖ = 1 :=
  (C.path i.1 i.2.1).unit (Arc.sample_step C.step _)

theorem ray_dist (i : RayIndex d) : dist (C.ray i) C.v ≤ 48*C.r := by
  apply ((C.path i.1 i.2.1).near (Arc.sample_step C.step i.2.2)).trans
  linarith [mul_le_mul_of_nonneg_left ((le_abs_self _).trans (grid_le i.2.2)) C.step.1.le]

def length (b : Bool) := if b then 2*C.l else C.l
def freq (b : Bool) := sqrt (C.length b ^ 2 + C.N ^ 2)
def tone (i : ToneIndex d) := phase (C.freq i.2) (C.length i.2) (C.ray i.1)

theorem long (b : Bool) : 1 ≤ C.length b := by
  unfold length; split <;> linarith [C.high]

theorem dispersion (b : Bool) : C.freq b ^ 2 = C.length b ^ 2 + C.N ^ 2 :=
  sq_sqrt (by positivity)

theorem le_freq (b : Bool) : C.length b ≤ C.freq b :=
  le_of_sq_le_sq (by rw [C.dispersion]; exact le_add_of_nonneg_right (sq_nonneg _)) (sqrt_nonneg _)

theorem freq_high (b : Bool) : 1 ≤ C.freq b := (C.long b).trans (C.le_freq b)

variable {I : Type*} {K : ℝ} {A : (I → ℝ) →ₗ[ℝ] Jet d}

theorem patterns (hK : 0 ≤ K)
    (h : ∀ i : ToneIndex d, Waves A K (C.freq i.2) (C.length i.2) (C.ray i.1)) :
    Patterns A (-(C.N^2)) (10 * (Arc.recovery C.r * K)) := by
  have hl (i b j) :
      Waves A (Arc.recovery C.r * K) (C.freq j) (C.length j) (endpoint i b) :=
    (C.path i b).waves C.step hK (fun n ↦ h ((i,b,n),j))
  refine wave_patterns C.dim (by unfold Arc.recovery; positivity) C.high (C.freq_high false)
    (by rw [sub_neg_eq_add]; exact C.dispersion false)
    (alt := C.freq true) (by rw [sub_neg_eq_add]; exact C.dispersion true) ?_
  intro i e he
  rcases he with h|h
  · rw [show e = axis i from h]; exact ⟨hl i false false,hl i false true⟩
  · rw [show e = -axis i from h]; exact ⟨hl i true false,hl i true true⟩

def wave (i : ColumnIndex d) := if i.2 then sinWave (C.tone i.1) else cosWave (C.tone i.1)

theorem actual (hK : 0 ≤ K) (z : Flat d)
    (h : ∀ i : ColumnIndex d, Makes A K (jet (C.wave i) z)) :
    Patterns A (-(C.N^2)) (10 * (Arc.recovery C.r * (2*K))) :=
  C.patterns (by positivity) fun i ↦ rotate_jets hK z (h (i,false)) (h (i,true))

end Pencil

end Select

end RobustWave
