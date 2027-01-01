module

public import Solution.OrbitFilter
public import Solution.ResolventPowers

/-! The negative acceleration of a smooth orbit applies the Dirichlet operator, and conversely. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Modes

open Real
variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec (d+1)) X]
  [MeasurableSpace X] {B : Body (d+1) X} [IsManifold 𝓘(ℝ,Vec (d+1)) ∞ X] [T2Space X]
  [BorelSpace X] [SecondCountableTopology X] {hB : Admissible B}
local notation "L₂" => Lp (Vec n) 2 B.vol
local notation "T" => H₀.value hB n
variable (D : Modes hB n)


section
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : ℝ → E}

def boost (f : ℝ → E) (t : ℝ) : E := -(deriv (deriv f) t)
theorem boost_smooth (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (boost f) :=
  (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp h).2).2.neg

theorem map_deriv_line (A : E →L[ℝ] G) (h : ContDiff ℝ ∞ f) :
    deriv (A ∘ f) = A ∘ deriv f := by
  ext1 t
  exact (A.hasFDerivAt.comp_hasDerivAt t ((contDiff_infty_iff_deriv.mp h).1 t).hasDerivAt).deriv

theorem map_boost (A : E →L[ℝ] G) (h : ContDiff ℝ ∞ f) (s : ℝ) :
    A (boost f s) = boost (A ∘ f) s := by
  rw [boost,boost,map_neg,map_deriv_line A h,map_deriv_line A (contDiff_infty_iff_deriv.mp h).2]
  rfl

theorem boost_cos (a b s : ℝ) :
    boost (fun t ↦ cos (a*t) * b) s = a^2 * (cos (a*s) * b) := by
  have hd : deriv (fun t ↦ cos (a*t) * b) = fun t ↦ -sin (a*t) * a * b := by
    ext1 t
    simpa using (((hasDerivAt_id' t).const_mul a).cos.mul_const b).deriv
  have h' := ((((hasDerivAt_id' s).const_mul a).sin.neg.mul_const a).mul_const b).deriv
  simp only [Pi.neg_apply] at h'
  rw [boost,hd,h']
  ring
end

structure Swing (f : ℝ → L₂) : Prop where
  smooth : ContDiff ℝ ∞ f
  coeff : ∀ t i, ⟪D.b i,f t⟫ = cos (D.freq i*t) * ⟪D.b i,f 0⟫

theorem swing_average (ρ : Window) (F : L₂) : D.Swing (D.average ρ F) :=
  ⟨D.average_smooth _ _,D.average_coeff _ _⟩

variable {D} {f : ℝ → Lp (Vec n) 2 B.vol}

theorem Swing.boost_coeff (h : D.Swing f) (s : ℝ) (i : D.idx) :
    ⟪D.b i, boost f s⟫ = D.κ i * ⟪D.b i,f s⟫ := by
  let A : L₂ →L[ℝ] ℝ := innerSL ℝ (D.b i)
  have he : A ∘ f = fun t ↦ cos (D.freq i*t) * ⟪D.b i,f 0⟫ := funext fun t ↦ h.coeff t i
  change A _ = _
  rw [map_boost A h.smooth,he,boost_cos,D.freq_sq,h.coeff s]

theorem Swing.next (h : D.Swing f) : D.Swing (boost f) := by
  refine ⟨boost_smooth h.smooth, fun t i ↦ ?_⟩
  rw [h.boost_coeff,h.boost_coeff,h.coeff t]
  ring

open Dirichlet

theorem Swing.recover (h : D.Swing f) (t : ℝ) :
    T ((T).adjoint (boost f t)) = f t := by
  apply hilbert_inner_ext D.b
  intro i
  apply mul_left_cancel₀ (D.pos i).ne'
  rw [← D.variational,ContinuousLinearMap.adjoint_inner_right,D.val,h.boost_coeff]

theorem Swing.iterate (h : D.Swing f) (p : ℕ) :
    ∃ g, D.Swing g ∧ ∀ t, (T).adjoint (boost f t) = resolve hB n p (g t) := by
  induction p generalizing f with
  | zero => exact ⟨_,h.next,fun _ ↦ rfl⟩
  | succ p ih =>
    obtain ⟨g,hg,he⟩ := ih h.next
    refine ⟨_,hg,fun t ↦ ?_⟩
    rw [resolve_step,← he,h.next.recover]

end Modes

end RobustWave
