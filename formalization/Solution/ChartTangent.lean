module

public import Solution.ClosedChart
public import Solution.Normals

/-! Transfer the physical test and its strict wall sign to any chart containing the contact. -/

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
variable {z : Site d} {j : Joint d} {l : Cov d} {q : Jet d}
  {a : Data d} {ρ : Vec d → ℝ} {b C : ℝ} {S F : Set (ℝ × X)}
  {U V : Set (Site d)} {H : TwoForm (Site d)} {G : TwoForm (Joint d)}


variable [IsManifold (Iₑ d) ∞ X] {r : ℝ × X} {f : ℝ × X → ℝ}

theorem neg_outward (hs : r.2 ∈ (chartAt (Vec d) p).source)
    (hf : ContDiffAt ℝ 2 (localField p f) (coord (d:=d) p r))
    (hn : fderiv ℝ (localField p f) (coord p r) = -l)
    (ho : Outward B p (chartAt (Vec d) p r.2) l) (hw : r.2 ∈ frontier B.D) :
    OutNegative B f r.1 r.2 := by
  obtain ⟨ρ,hρ,hp⟩ := ho (by rwa [(chartAt (Vec d) p).left_inv hs])
  have hy : 0 < l (0,sharp B p (chartAt (Vec d) p r.2) (fderiv ℝ ρ (chartAt (Vec d) p r.2))) := by
    rw [unitOut, show ∀ (c : ℝ) (v : Vec d), ((0:ℝ),c • v) = c • ((0:ℝ),v)
      from fun _ _ ↦ by simp,map_smul,smul_eq_mul] at hp
    exact pos_of_mul_pos_right hp (inv_pos.mpr (normalScale_pos B hρ.1 hρ.2.2.2.1)).le
  intro σ hσ
  obtain ⟨c,hc,he⟩ := normalValue_transport hs (hρ.2.1.differentiable (by simp) _)
    hρ.2.2.2.1 hρ.2.2.1 hρ.2.2.2.2 hσ hf
  change normalValue B r.2 σ f (r.1,r.2) < 0
  rw [he]
  apply mul_neg_of_pos_of_neg hc
  change fderiv ℝ (localField p f) (coord p r) _ < 0
  rw [hn,neg_apply]
  exact neg_lt_zero.mpr hy

theorem chart_tangent (hB : Admissible B)
    (hF : Stays B b F) (hr : r ∈ F) (ht : r.1 ∈ Ioo (-b) b)
    (hs : r.2 ∈ (chartAt (Vec d) p).source)
    (hf : ContDiffAt ℝ 2 (localField p f) (coord (d:=d) p r))
    (hm : IsLocalMaxOn f F r) (hn : fderiv ℝ (localField p f) (coord p r) = -l)
    (hl : l ≠ 0) (ho : Outward B p (chartAt (Vec d) p r.2) l) :
    ∃ v, Light B p (chartAt (Vec d) p r.2) l v ∧
      hess B p (localField p f) (coord p r) (1,v) (1,v) ≤ 0 := by
  have hs' := changeChart_source hs
  have hf' : ContDiffAt ℝ 2 (localField p f)
      (r.1,changeChart r.2 p (chartAt (Vec d) r.2 r.2)) := by
    rw [changeChart_center]
    exact hf
  obtain ⟨v,hv,hv',he⟩ := hF.test _ hr ht f (localField_change_regular hs' hf') hm
    (noncritical_preferred hs hf (by rw [hn]; exact neg_ne_zero.mpr hl))
    (fun hw ↦ neg_outward hs hf hn ho hw.2)
  have hg := form_change B hs' v v
  have hd := localField_change_deriv hs' hf' (1,v)
  have hh := hB.hess_change hs' hf' (1,v) (1,v)
  rw [changeChart_center] at hg hd hh
  refine ⟨_,⟨hg.symm.trans ((gForm_apply _ _ _ _ _).trans hv),?_⟩,hh.symm.trans_le he⟩
  unfold coord at hn
  rw [hn,neg_apply] at hd
  exact neg_eq_zero.mp (hd.symm.trans hv')

end Rays

end RobustWave
