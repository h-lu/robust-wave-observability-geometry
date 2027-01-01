module

public import Solution.RevolveLap

/-! Position of the annulus in arbitrary dimension, with its two positive radii and compact containment in a ball. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Layers
open Layer Real
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {i j : Fin d} {x y a : Vec d} {t b L P A B M T D : ℝ}
    {u v : Cyl → ℝ} {p : Tone} {f g : ℝ × Vec d → ℝ} {z : ℝ × Vec d}

def place (i : Fin d) (a : Vec d) (b L : ℝ) := move (10*L) ∘ rotate i a b

def radii (i : Fin d) (a : Vec d) (L : ℝ) (x : Vec d) : ℝ × ℝ :=
  (radius i (x-a),‖coord (place i a 0 L (0,x))‖)

def active (i : Fin d) (a : Vec d) (L : ℝ) := {x | (radii i a L x).2 ∈ Icc L (7*L)}

theorem radii_snd (i : Fin d) (a : Vec d) (b L : ℝ) (z : ℝ × Vec d) :
    ‖coord (place i a b L z)‖ = (radii i a L z.2).2 := rfl

theorem radii_sq (i : Fin d) (a : Vec d) (L : ℝ) (x : Vec d) :
    (radii i a L x).2 ^2 = (radius i (x-a)-10*L)^2 + ((x-a) i)^2 :=
  coord_sq _

theorem radii_cont (i : Fin d) (a : Vec d) (L : ℝ) : Continuous (radii i a L) := by
  have h := (radius_cont i).comp (continuous_id.sub (continuous_const (y := a)))
  have h' := (axial i).continuous.comp (continuous_id.sub (continuous_const (y := a)))
  exact h.prodMk (coord_reg.continuous.comp ((h.sub continuous_const).prodMk
    (h'.prodMk (continuous_const (y := (0:ℝ)))))).norm

theorem active_closed (i : Fin d) (a : Vec d) (L : ℝ) : IsClosed (active i a L) :=
  isClosed_Icc.preimage (radii_cont i a L).snd

def rangePair (L : ℝ) := Icc (3*L) (17*L) ×ˢ Icc L (7*L)

theorem active_range (h : x ∈ active i a L) : radii i a L x ∈ rangePair L := by
  have hr : (radii i a L x).2 ≤ 7*L := h.2
  have hs : |radius i (x-a)-10*L| ≤ (radii i a L x).2 := by
    apply le_of_sq_le_sq _ (show 0 ≤ (radii i a L x).2 from norm_nonneg _)
    rw [sq_abs,radii_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  obtain ⟨h₁,h₂⟩ := abs_le.mp hs
  refine ⟨show radius i (x-a) ∈ Icc (3*L) (17*L) from ⟨by linarith,by linarith⟩,h⟩

theorem active_dist (hL : 0 < L) (h : x ∈ active i a L) : dist x a ≤ 17*L := by
  have hr : radius i (x-a) ≤ 17*L := (active_range h).1.2
  have h₂ := pow_le_pow_left₀ (show 0 ≤ (radii i a L x).2 from norm_nonneg _) (show (radii i a L x).2 ≤ 7*L from h.2) 2
  rw [radii_sq] at h₂
  rw [dist_eq_norm]
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith [radius_sq i (x-a),mul_le_mul_of_nonneg_left hr hL.le]

theorem active_pos (hL : 0 < L) (h : x ∈ active i a L) : 0 < radius i (x-a) :=
  lt_of_lt_of_le (by positivity : 0 < 3*L) (active_range h).1.1

def order (d : ℕ) := (d-2 : ℝ)/2

def density (d : ℕ) (r : ℝ × ℝ) := power (order d) r.1 * power (1/2) r.2

def correction (d : ℕ) (r : ℝ × ℝ) :=
  order d*(1-order d)/r.1^2 + (1/2)*(1-1/2)/r.2^2

def spun (i : Fin d) (a : Vec d) (b L : ℝ) (u : Cyl → ℝ) :=
  weighted (order d) (plane u ∘ move (10*L)) ∘ rotate i a b

theorem spun_apply (i : Fin d) (a : Vec d) (b L : ℝ) (u : Cyl → ℝ) (z : ℝ × Vec d) :
    spun i a b L u z = density d (radii i a L z.2) * u (unpol (place i a b L z)) := by
  rw [density,mul_assoc]
  rfl

theorem Annulus.spun_off (H : Annulus P A B L M T D p u)
    (b : ℝ) (h : z.2 ∉ active i a L) : spun i a b L u z = 0 := by
  rw [spun_apply,H.off _ (fun hz ↦ h (Ioo_subset_Icc_self hz)),mul_zero]

theorem Annulus.spun_zero (H : Annulus P A B L M T D p u)
    (b : ℝ) (h : z.2 ∉ active i a L) : spun i a b L u =ᶠ[𝓝 z] 0 := by
  filter_upwards [continuous_snd.continuousAt.eventually
    ((active_closed _ _ _).isOpen_compl.mem_nhds h)] with w hw
  exact H.spun_off _ hw

theorem Annulus.spun_reg (H : Annulus P A B L M T D p u)
    (hL : 0 < L) (i : Fin d) (a : Vec d) (b : ℝ) : Sm (spun i a b L u) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases h : z.2 ∈ active i a L
  · have h₁ : 0 < (rotate i a b z).1 := active_pos hL h
    exact (weighted_reg _ h₁ ((H.plane_reg hL).comp (move_carries _ er).1).contDiffAt).comp z
      (rotate_reg (active_pos hL h) b)
  exact contDiffAt_const.congr_of_eventuallyEq (H.spun_zero b h)

theorem spun_period (hu : Repeats P u) (i : Fin d) (a : Vec d) (b L : ℝ) :
    Function.Periodic (spun i a b L u) (P,0) := by
  intro z
  have he : place i a b L (z+(P,0)) = place i a b L z + period P 0 1 := by
    ext <;> simp [place,rotate,period,move,sweep]; ring
  simp only [place,Function.comp_apply] at he
  simp only [spun,Function.comp_apply,weighted_apply,he,plane_period hu]
  simp [rotate,sweep]

end Layers

end RobustWave
