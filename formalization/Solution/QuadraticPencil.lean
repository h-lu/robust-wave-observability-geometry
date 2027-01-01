module

public import Solution.Continuity

/-! The indefinite case of the quadratic-form argument in Lemma 3.2. Two closed sets of parameters cannot cover the real line without producing a null vector. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Pencil

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Q G H : E → ℝ}

def Quadratic (Q : E → ℝ) : Prop :=
  ∀ x y, ∃ m : ℝ, ∀ a b : ℝ, Q (a • x + b • y) = a^2 * Q x + b^2 * Q y + a*b*m

theorem Quadratic.scale (h : Quadratic Q) (r : ℝ) (x : E) :
    Q (r • x) = r^2 * Q x := by
  obtain ⟨m,hm⟩ := h x x
  simpa using hm r 0

theorem Quadratic.zero (h : Quadratic Q) : Q 0 = 0 := by simpa using h.scale 0 0

theorem Quadratic.addMul (h : Quadratic Q) (g : Quadratic G) (α : ℝ) :
    Quadratic (fun x ↦ Q x + α * G x) := by
  intro x y
  obtain ⟨m,hm⟩ := h x y
  obtain ⟨n,hn⟩ := g x y
  refine ⟨m + α*n,fun a b ↦ ?_⟩
  dsimp only
  rw [hm,hn]
  ring

theorem Quadratic.obstruction (h : Quadratic Q) (g : Quadratic G) (hc : Continuous G)
    (hn : ∀ x ≠ 0, G x = 0 → 0 < Q x) {x y : E}
    (hx : G x < 0) (hy : 0 < G y) (hx' : Q x ≤ 0) (hy' : Q y ≤ 0) : False := by
  obtain ⟨m,hm⟩ := h x y
  obtain ⟨k,hk,hs⟩ : ∃ k : ℝ, k^2 = 1 ∧ k*m ≤ 0 := by
    rcases le_total m 0 with h|h
    · exact ⟨1, by norm_num, by simpa⟩
    · exact ⟨-1,by norm_num,by simpa⟩
  let f : ℝ → E := fun t ↦ (1-t) • x + (t*k) • y
  have hf : Continuous (G ∘ f) := hc.comp (by unfold f; fun_prop)
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one hf.continuousOn
    (show (0:ℝ) ∈ Icc ((G ∘ f) 0) ((G ∘ f) 1) from
      ⟨by simpa [f] using hx.le,by simpa [f,g.scale,hk] using hy.le⟩)
  have hnz : f t ≠ 0 := by
    intro h0
    have h1 : (1-t) • x = (-(t*k)) • y := by
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left h0
    have h2 := congrArg G h1
    rw [g.scale,g.scale] at h2
    have ht' : 1-t ≠ 0 := by
      intro hh
      have : t = 1 := by linarith
      simp [this,hk] at h2
      exact hy.ne h2
    exact (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ht') hx).not_ge
      (h2.symm ▸ mul_nonneg (sq_nonneg (-(t*k))) hy.le)
  have hpos := hn _ hnz he
  unfold f at hpos
  rw [hm,mul_assoc (1-t),mul_assoc t] at hpos
  exact hpos.not_ge (add_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hx')
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hy'))
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) (mul_nonpos_of_nonneg_of_nonpos ht.1 hs)))

open Metric

variable [ProperSpace E]

def Bad (H G : E → ℝ) (ε : ℝ) : Set ℝ :=
  {α | ∃ x ∈ sphere (0:E) 1, ε * G x ≤ 0 ∧ H x + α * G x ≤ 0}

omit [NormedSpace ℝ E] in
theorem closed_bad (h : Continuous H) (g : Continuous G) (ε : ℝ) :
    IsClosed (Bad H G ε) := by
  let S := sphere (0:E) 1
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let D := {p : ℝ × S | ε * G p.2 ≤ 0 ∧ H p.2 + p.1 * G p.2 ≤ 0}
  have he : Bad H G ε = Prod.fst '' D := by
    ext a
    exact ⟨fun ⟨x,hx,h'⟩ ↦ ⟨(a,⟨x,hx⟩),h',rfl⟩,
      fun ⟨p,hp,he⟩ ↦ he ▸ (show p.1 ∈ Bad H G ε from ⟨_,p.2.2,hp⟩)⟩
  rw [he]
  apply isClosedMap_fst_of_compactSpace
  have h1 : Continuous (fun p : ℝ × S ↦ ε * G p.2) := by fun_prop
  have h2 : Continuous (fun p : ℝ × S ↦ H p.2 + p.1 * G p.2) := by fun_prop
  exact (isClosed_le h1 continuous_const).inter (isClosed_le h2 continuous_const)

omit [ProperSpace E] in
theorem normalize {x : E} (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ sphere (0:E) 1 := by
  simp [norm_smul,hx]

omit [ProperSpace E] in
theorem bad_of_sign (g : Quadratic G) {ε : ℝ} {x : E} (hx : ε * G x < 0) :
    (univ ∩ Bad H G ε).Nonempty := by
  have hn : x ≠ 0 := fun he ↦ by simp [he,g.zero] at hx
  let y := ‖x‖⁻¹ • x
  have hy : ε * G y < 0 := by
    rw [show y = ‖x‖⁻¹ • x by rfl,g.scale,mul_left_comm]
    exact mul_neg_of_pos_of_neg (by have := norm_pos_iff.mpr hn; positivity) hx
  have hg : G y ≠ 0 := fun he ↦ by simp [he] at hy
  exact ⟨-H y / G y,mem_univ _,y,normalize hn,hy.le,by rw [div_mul_cancel₀ _ hg,add_neg_cancel]⟩

theorem positive (h : Quadratic H) (g : Quadratic G) (hc : Continuous H) (gc : Continuous G)
    (hn : ∀ x ≠ 0, G x = 0 → 0 < H x) (ha : ∃ x, G x < 0) (hb : ∃ x, 0 < G x) :
    ∃ α : ℝ, ∀ x ≠ 0, 0 < H x + α * G x := by
  by_contra! h0
  have hcov : univ ⊆ Bad H G 1 ∪ Bad H G (-1) := by
    intro a _
    obtain ⟨x,hx,hl⟩ := h0 a
    let y := ‖x‖⁻¹ • x
    have hy : H y + a * G y ≤ 0 := by
      rw [show y = ‖x‖⁻¹ • x by rfl,h.scale,g.scale,mul_left_comm a,← mul_add]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hl
    rcases le_total (G y) 0 with h'|h'
    · exact .inl ⟨y,normalize hx,by simpa,hy⟩
    · exact .inr ⟨y,normalize hx,by simpa,hy⟩
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  obtain ⟨a,_,⟨x,hx,h₁,h₂⟩,y,hy,h₃,h₄⟩ :=
    isPreconnected_closed_iff.mp isPreconnected_univ _ _ (closed_bad hc gc 1)
      (closed_bad hc gc (-1)) hcov (bad_of_sign g (x := u) (by simpa))
        (bad_of_sign g (x := v) (by simpa))
  have hx' : x ≠ 0 := by rintro rfl; simp at hx
  have hy' : y ≠ 0 := by rintro rfl; simp at hy
  have ht (z : E) (hz : z ≠ 0) (he : G z = 0) : 0 < H z + a*G z := by simpa [he] using hn z hz he
  exact (h.addMul g a).obstruction g gc ht
    (lt_of_le_of_ne (by simpa using h₁ : G x ≤ 0) fun e ↦ (ht _ hx' e).not_ge h₂)
    (lt_of_le_of_ne (by simpa using h₃ : 0 ≤ G y) fun e ↦ (ht _ hy' e.symm).not_ge h₄) h₂ h₄

end Pencil

end RobustWave
