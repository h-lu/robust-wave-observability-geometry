module

public import Solution.Bearing

/-! Real lifts of angle changes on polygonal routes. Record compact support and the single branch on any common half-plane. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace DiskUpper
open Metric
variable {W G : Set (Vec 2)} {F : Set (ℝ × Vec 2)} {z : ℝ × Vec 2} {x v : Vec 2}
    {b t H a : ℝ} {S : ℝ × Vec 2 → ℝ}
open scoped Real
open Real (Angle)
variable {u p y : Vec 2} {B : Vec 2 ≃L[ℝ] ℂ} {r s : ℝ} {c m n : ℂ}

structure Route (W : Set (Vec 2)) (B : Vec 2 ≃L[ℝ] ℂ) (p u : Vec 2) where
  K : Set (Vec 2)
  compact : IsCompact K
  sub : K ⊆ W
  start : p ∈ K
  stop : u ∈ K
  θ : Vec 2 → ℝ
  cont : ∀ x ∉ K, ContinuousAt θ x
  lift : ∀ x ∉ K, (θ x : Angle) = ((B (u-x)).arg : Angle) - (B (p-x)).arg
  branch : ∀ x : Vec 2, ∀ c : ℂ, (∀ y ∈ K, 0 < (c * B (y-x)).re) →
    θ x = (c * B (u-x)).arg - (c * B (p-x)).arg

def Route.base (B : Vec 2 ≃L[ℝ] ℂ) (h : p ∈ W) : Route W B p p where
  K := {p}
  compact := isCompact_singleton
  sub := singleton_subset_iff.mpr h
  start := rfl
  stop := rfl
  θ := fun _ ↦ 0
  cont _ _ := continuousAt_const
  lift _ _ := by simp
  branch _ _ _ := by simp

theorem image_ne_of_avoid (B : Vec 2 ≃L[ℝ] ℂ) (hu : u ∈ G) (h : x ∉ G) :
    B (u-x) ≠ 0 := by
  rw [map_ne_zero_iff _ B.injective,sub_ne_zero]
  exact fun e ↦ h (e ▸ hu)

def Route.extend (R : Route W B p u) (h : segment ℝ u v ⊆ W) : Route W B p v where
  K := R.K ∪ segment ℝ u v
  compact := R.compact.union (by rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop))
  sub := union_subset R.sub h
  start := Or.inl R.start
  stop := Or.inr (right_mem_segment _ _ _)
  θ := fun x ↦ R.θ x + (B (v-x) / B (u-x)).arg
  cont x hx := by
    have ho : x ∉ segment ℝ u v := fun hx' ↦ hx (Or.inr hx')
    refine (R.cont x (fun hy ↦ hx (Or.inl hy))).add ?_
    apply (Complex.continuousAt_arg (ratio_slit B ho)).comp
      (f := fun x ↦ B (v-x) / B (u-x))
    exact ContinuousAt.div (by fun_prop) (by fun_prop)
      (image_ne_of_avoid B (left_mem_segment ℝ u v) ho)
  lift x hx := by
    have ho : x ∉ segment ℝ u v := fun hx' ↦ hx (Or.inr hx')
    rw [Angle.coe_add,R.lift _ (fun hy ↦ hx (Or.inl hy)),Complex.arg_div_coe_angle
      (image_ne_of_avoid B (right_mem_segment ℝ u v) ho)
      (image_ne_of_avoid B (left_mem_segment ℝ u v) ho)]
    abel
  branch x c hc := by
    have hu := hc u (.inl R.stop)
    have hv := hc v (.inr (right_mem_segment _ _ _))
    rw [R.branch x c (fun y hy ↦ hc y (Or.inl hy)),common_halfplane hv hu
      (Complex.arg_div_coe_angle (mul_ne_zero_iff.mp (ne_of_pos_re hv)).2
        (mul_ne_zero_iff.mp (ne_of_pos_re hu)).2) (Complex.abs_arg_le_pi _)]
    ring

theorem has_route (B : Vec 2 ≃L[ℝ] ℂ) (hw : RelOpen disk.D W) (hc : IsPreconnected W)
    (hp : p ∈ W) (hu : u ∈ W) : Nonempty (Route W B p u) := by
  let A := {y | Nonempty (Route W B p y)}
  let U := interior {x | x ∈ W → x ∈ A}
  let V := interior {x | x ∈ W → x ∉ A}
  have hloc (x : Vec 2) (hx : x ∈ W) : ∀ᶠ y in 𝓝 x, y ∈ W → (y ∈ A ↔ x ∈ A) := by
    obtain ⟨O,ho,he⟩ := hw
    rw [he] at hx
    obtain ⟨r,hr,hrO⟩ := Metric.isOpen_iff.mp ho x hx.2
    filter_upwards [ball_mem_nhds x hr] with y hy hyW
    have hs : segment ℝ x y ⊆ W := by
      rw [he] at hyW ⊢
      exact subset_inter (disk_convex.segment_subset hx.1 hyW.1)
        (((convex_ball x r).segment_subset (mem_ball_self hr) hy).trans hrO)
    constructor
    · rintro ⟨R⟩
      exact ⟨R.extend (by rwa [segment_symm])⟩
    · rintro ⟨R⟩
      exact ⟨R.extend hs⟩
  have yes (x) (hx : x ∈ W) (hy : x ∈ A) : x ∈ U :=
    mem_interior_iff_mem_nhds.mpr ((hloc x hx).mono fun _ e h ↦ (e h).mpr hy)
  have no (x) (hx : x ∈ W) (hy : x ∉ A) : x ∈ V :=
    mem_interior_iff_mem_nhds.mpr ((hloc x hx).mono fun _ e h f ↦ hy ((e h).mp f))
  by_contra hn
  obtain ⟨y,hy,hyU,hyV⟩ := hc U V isOpen_interior isOpen_interior
    (fun x hx ↦ (em (x ∈ A)).imp (yes _ hx) (no _ hx))
    ⟨p,hp,yes _ hp ⟨Route.base B hp⟩⟩ ⟨u,hu,no _ hu hn⟩
  exact interior_subset hyV hy (interior_subset hyU hy)


end DiskUpper

end RobustWave
