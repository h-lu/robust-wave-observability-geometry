module

public import Solution.CoreJets

/-! Polynomial nondegeneracy is stable under rapidly small changes. A two-generator test suffices in the massive core. The actual correction still uses all four generators. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p x : X} {y : Vec d}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : X → E} {f : Vec d → E}
variable [IsManifold (Iₑ d) ∞ X]

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
variable {b t s : ℝ} {z : ℝ × X} {U V : ℝ × X → ℝ} {W : ℝ × X → E}

variable {w v : ℝ × X → Vec n} {A : Potential X n}

local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Reg" m:max a:max => ContMDiff (Iₛ m) Iᵣ ∞ a
namespace Lorentz
variable {a g r q φ ψ : ℝ × X → ℝ} {β : ℝ}

namespace Repair
variable {f h l c e k u₀ : ℝ × X → ℝ}

local notation "Loc" m:max b:max c:max => Local (d := m) b c
variable [T2Space X]

variable {ι : Type*} {R : Scale ι} {W : Weight R}
  {e₁ e₂ e₃ : ℤ} {c₁ c₂ : Bool} {m n₀ : ℕ}
variable {F H U₀ A₀ V₀ C D : Family ι X}

variable {T : Track d X W}

section
omit [MeasurableSpace X] [TopologicalSpace X] [ChartedSpace (Vec d) X] [IsManifold (Iₑ d) ∞ X]
  [T2Space X]
variable {a b t u : ι → ℝ}

theorem UnitAt.lower (W : Weight R) (ha : Poly R a) (hb : ∀ᶠ i in R.l, 1 ≤ a i * b i) :
    UnitAt W 0 b := by
  have hn : ∀ᶠ i in R.l, b i ≠ 0 :=
    hb.mono fun i hi h ↦ by norm_num [h] at hi
  refine ⟨hn,?_⟩
  rw [normalized_zero]
  apply ha.mono
  filter_upwards [hn,hb] with i hi h
  rw [Pi.inv_apply,abs_inv,inv_le_iff_one_le_mul₀ (abs_pos.mpr hi)]
  rw [← abs_mul]
  exact h.trans (le_abs_self _)

theorem UnitAt.stable (ha : UnitAt W 0 a) (hb : Rapid R (b-a)) :
    UnitAt W 0 b := by
  rw [UnitAt,normalized_zero] at ha
  have ht := (hb.mul ha.2).limit
  apply UnitAt.lower W ((Poly.const R 2).mul ha.2)
  filter_upwards [ha.1,ht.eventually
    (lt_mem_nhds (by norm_num : -(1/2:ℝ) < 0))] with i hi hu
  simp only [Pi.mul_apply,Pi.sub_apply,Pi.inv_apply] at hu ⊢
  linarith [inv_mul_cancel₀ hi]

theorem Rapid.abs_diff (ha : Rapid R (b-a)) : Rapid R (fun i ↦ |b i| - |a i|) := by
  apply ha.mono
  exact Eventually.of_forall fun i ↦ abs_abs_sub_abs_le_abs_sub _ _

theorem two_to_four (ha : Poly R a) (ht : UnitAt W 0 (fun i ↦ (a i)^2 + |b i|))
    (hu : ∀ᶠ i in R.l, (a i)^2 + (b i)^2 ≤ u i) : UnitAt W 0 u := by
  rw [UnitAt,normalized_zero] at ht
  let f := fun i ↦ (a i)^2 + |b i|
  have hp : Poly R f⁻¹ := ht.2
  apply UnitAt.lower W ((((ha.pow 2).add (Poly.const R 1)).mul (Poly.const R 2)).mul (hp.pow 2))
  filter_upwards [ht.1,hu] with i hi hh
  have hs : f i ≠ 0 := hi
  have he : f i ^ 2 ≤ (a i ^ 2 + 1)*2*u i := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (a i^2+1)*2))
    unfold f
    nlinarith only [sq_nonneg ((a i)^2-|b i|),sq_abs (b i),sq_nonneg (a i * b i),sq_nonneg (a i)]
  simp only [Pi.mul_apply,Pi.pow_apply,Pi.inv_apply,Pi.add_apply]
  field_simp
  rw [le_div_iff₀ (sq_pos_of_ne_zero hs)]
  simpa using he
end

theorem Jets.quad_diff (hf : Jets T 1 false F) (hh : Jets T 1 true (H-F))
    (hB : Admissible B) :
    Jets T 2 true ((fun i ↦ Q B (H i)) - (fun i ↦ Q B (F i))) := by
  have hg := hh.restore hf
  have he := (hh.form hg hB).add (hh.form hf hB)
  apply he.congr
  filter_upwards [hf.reg,hg.reg] with i hi hi'
  filter_upwards [hi.eventually_nhds,hi'.eventually_nhds] with y hy hy'
  have h₁ : Loc d (F i) y := hy
  have h₂ : Loc d (H i) y := hy'
  have aux (r : ℝ × X → ℝ) : G B (H i - F i) r y =
      G B (H i) r y - G B (F i) r y := by
    have hj := (h₂.sub h₁).add_form h₁ B r
    rw [sub_add_cancel] at hj
    exact eq_sub_of_add_eq hj.symm
  simp only [Pi.add_apply,Pi.sub_apply,Q,aux]
  rw [G_symm B (F i) (H i)]
  ring

def pairSize (B : Body d X) (W : Weight R) (z : ι → ℝ × X) (F : Family ι X) (i : ι) :=
  (F i (z i) / W.val i)^2 + |Q B (F i) (z i) / (W.val i)^2|

theorem stable_pair (hf : Jets T 1 false F) (hh : Jets T 1 true (H-F)) (hB : Admissible B)
    (hl : UnitAt W 0 (pairSize B W T.atPt F)) :
    UnitAt W 0 (pairSize B W T.atPt H) := by
  apply hl.stable
  have hv := hh.mul ((hh.restore hf).add hf)
  have hx := (hf.quad_diff hh hB).value.fast rfl
  have ha : Rapid R ((fun i ↦ Q B (H i) (T.atPt i) / W.val i^2) -
      (fun i ↦ Q B (F i) (T.atPt i) / W.val i^2)) := by
    apply hx.congr
    exact Eventually.of_forall fun i ↦ by
      simp [normalized,Track.get,sub_div]
  apply ((hv.value.fast rfl).add ha.abs_diff).congr
  exact Eventually.of_forall fun i ↦ by
    simp [pairSize,normalized,Track.get]
    ring

omit [T2Space X] [IsManifold (Iₑ d) ∞ X] in
theorem size_lower (hf : Jets T 1 false F) (hw : T.get H =ᶠ[R.l] W.val)
    (hl : UnitAt W 0 (pairSize B W T.atPt F)) :
    UnitAt W 0 (T.get fun i ↦ size B (F i) (H i)) := by
  have hp : Poly R (fun i ↦ F i (T.atPt i) / W.val i) := by
    simpa only [Track.get,normalized,zpow_one,Pi.div_def] using hf.value.poly
  apply two_to_four (b := fun i ↦ Q B (F i) (T.atPt i) / (W.val i)^2) hp hl
  filter_upwards [hw] with i hi
  change H i (T.atPt i) = W.val i at hi
  simp only [Track.get,size,Pi.add_apply,Pi.pow_apply,Pi.div_apply,hi]
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) (le_add_of_nonneg_right (sq_nonneg _))

end Repair

end Lorentz

end RobustWave
