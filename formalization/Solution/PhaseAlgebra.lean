module

public import Solution.EntireBasic
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! Real algebra on the phase circle and the spatial coordinates. All its members pull back to restrictions of entire functions with the prescribed period. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {d : ℕ} {P b M θ σ : ℝ} {V U : ℝ × Vec d → ℝ} {K : Set (ℝ × Vec d)}

namespace EntirePeriodic

abbrev Phase (d : ℕ) := (ℝ × ℝ) × Vec d

def phase (P : ℝ) (z : ℝ × Vec d) : Phase d :=
  ((Real.cos (rate P*z.1),Real.sin (rate P*z.1)),z.2)

theorem phase_cont (P : ℝ) : Continuous (phase (d := d) P) := by unfold phase; fun_prop

def algebra (P : ℝ) (S : Set (Phase d)) : Subalgebra ℝ C(S,ℝ) where
  carrier := {f | ∃ V, EntirePeriodic P V ∧ ∀ z, ∀ hz : phase P z ∈ S, V z = f ⟨phase P z,hz⟩}
  mul_mem' := by
    rintro f g ⟨U,hu,he⟩ ⟨V,hv,hq⟩
    exact ⟨U*V,hu.mul hv,fun z hz ↦ congrArg₂ (· * ·) (he z hz) (hq z hz)⟩
  add_mem' := by
    rintro f g ⟨U,hu,he⟩ ⟨V,hv,hq⟩
    exact ⟨U+V,hu.add hv,fun z hz ↦ congrArg₂ (· + ·) (he z hz) (hq z hz)⟩
  algebraMap_mem' a := ⟨_,const P a,fun _ _ ↦ rfl⟩

theorem separates (hp : 0 < P) (S : Set (Phase d)) : (algebra P S).SeparatesPoints := by
  intro x y h
  by_contra! hn
  have he (f : C(S,ℝ)) (hf : f ∈ algebra P S) : f x = f y :=
    hn _ (mem_image_of_mem _ hf)
  apply h
  apply Subtype.ext
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · exact he ⟨fun x ↦ x.val.1.1,by fun_prop⟩ ⟨_,cos_time hp,fun _ _ ↦ rfl⟩
  · exact he ⟨fun x ↦ x.val.1.2,by fun_prop⟩ ⟨_,sin_time hp,fun _ _ ↦ rfl⟩
  ext i
  exact he ⟨fun x ↦ x.val.2 i,by fun_prop⟩ ⟨_,space P i,fun _ _ ↦ rfl⟩

theorem phase_eq (hp : 0 < P) (hv : ∀ x, Function.Periodic (fun t ↦ V (t,x)) P)
    {z y : ℝ × Vec d} (he : phase P z = phase P y) : V z = V y := by
  obtain ⟨⟨hc,hs⟩,hx⟩ := show
    (Real.cos (rate P*z.1) = Real.cos (rate P*y.1) ∧
     Real.sin (rate P*z.1) = Real.sin (rate P*y.1)) ∧ z.2 = y.2 by
      simpa only [phase,Prod.mk.injEq] using he
  have ho : Real.cos (rate P*z.1 - rate P*y.1) = 1 := by
    rw [Real.cos_sub,hc,hs,← sq,← sq,Real.cos_sq_add_sin_sq]
  obtain ⟨n,hn⟩ := (Real.cos_eq_one_iff _).mp ho
  have hr : rate P ≠ 0 := by unfold rate; positivity
  have ht : z.1 = y.1 + (n:ℝ) * P := by
    apply mul_left_cancel₀ hr
    rw [← rate_mul hp] at hn
    linarith only [hn]
  exact (congrArg V (show z = (y.1 + (n:ℝ)*P,y.2) from Prod.ext ht hx)).trans ((hv y.2).int_mul n y.1)

theorem uniform (hp : 0 < P) (hv : ∀ x, Function.Periodic (fun t ↦ V (t,x)) P)
    (hk : IsCompact K) (h : ContinuousOn V K) {ε : ℝ} (hε : 0 < ε) :
    ∃ W, EntirePeriodic P W ∧ ∀ z ∈ K, |W z - V z| < ε := by
  let S := phase P '' K
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk
  have : CompactSpace S := isCompact_iff_compactSpace.mp (hk.image (phase_cont P))
  let f : C(K,S) := ⟨fun z ↦ ⟨phase P z,mem_image_of_mem _ z.property⟩,
    ((phase_cont P).comp continuous_subtype_val).subtype_mk _⟩
  have hf : IsQuotientMap f := by
    apply f.continuous.isClosedMap.isQuotientMap f.continuous
    rintro ⟨y,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  let g : C(K,ℝ) := ⟨_,continuousOn_iff_continuous_domRestrict.mp h⟩
  have hg : Function.FactorsThrough g f :=
    fun _ _ he ↦ phase_eq hp hv (congrArg Subtype.val he)
  let F := hf.lift g hg
  obtain ⟨w,hw⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    (algebra P S) (separates hp S) F F.continuous ε hε
  obtain ⟨W,hW,hq⟩ := w.property
  refine ⟨W,hW,fun z hz ↦ ?_⟩
  have he : F (f ⟨z,hz⟩) = V z := DFunLike.congr_fun (hf.lift_comp g hg) ⟨z,hz⟩
  have hu := hw (f ⟨z,hz⟩)
  rw [he,Real.norm_eq_abs] at hu
  rw [hq z (mem_image_of_mem _ hz)]
  exact hu

end EntirePeriodic

end RobustWave
