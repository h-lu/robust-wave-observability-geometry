module

public import Solution.FaceJets

/-! The finite sum of smooth face weights compares to the largest branch, without differentiating the depth. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays.Front

open Metric
open scoped NNReal
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p : X} {x y u v w : Vec d} {s t : ℝ}

open Real Lorentz.Repair
local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
local notation:max "Reg" n:max => ContMDiff (Iₛ n) 𝓘(ℝ,ℝ) ∞
variable {b l a μ k σ : ℝ} {j : ℕ} {q : ℝ × X} {g : ℝ × X → ℝ}
  {E : Set (ℝ × X)} {o : X} {stat : Prop} {G : Front B b E o stat}
variable {ι : Type*} {R : Scale ι} {W : Weight R} {T : Track d X W}
  {D L M N : ι → ℝ} {c : Bool} {e : ℤ}
open Coat


def level (G : Front B b E o stat) (q : ℝ × X) := Coat.rank (G.depth q)
def side (G : Front B b E o stat) (l : ℝ) (q : ℝ × X) := value l (G.depth q)
def pool (G : Front B b E o stat) (l : ℝ) : ℝ × X → ℝ :=
  ∑ f ∈ G.faces, mask l ∘ (-f)

theorem level_gt (hq : 0 < G.depth q) : 1 < G.level q := rank_gt hq
theorem side_pos (G : Front B b E o stat) (l : ℝ) (q : ℝ × X) : 0 < G.side l q := exp_pos _

theorem pool_reg (G : Front B b E o stat) (hl : 0 < l) : Reg d (G.pool l) := by
  rw [pool, show (∑ f ∈ G.faces, mask l ∘ (-f)) = (fun q ↦ ∑ f ∈ G.faces, (mask l ∘ (-f)) q) by ext q; rw [Finset.sum_apply]]
  apply ContMDiff.sum (f := fun f ↦ mask l ∘ (-f))
  exact fun f hf ↦ (contMDiff_iff_contDiff.mpr (mask_reg hl)).comp (G.smooth f hf).neg

theorem pool_nonneg (G : Front B b E o stat) (l : ℝ) (q : ℝ × X) : 0 ≤ G.pool l q := by
  rw [pool,Finset.sum_apply]
  exact Finset.sum_nonneg fun _ _ ↦ mask_nonneg ..

theorem pool_zero (hq : G.depth q ≤ 0) (l : ℝ) : G.pool l q = 0 := by
  rw [pool,Finset.sum_apply]
  exact Finset.sum_eq_zero fun f hf ↦ mask_zero ((G.bound f hf q).trans hq)

theorem side_pool (hq : 0 < G.depth q) (l : ℝ) : G.side l q ≤ G.pool l q := by
  obtain ⟨f,hf,he⟩ := G.attains q
  rw [pool,Finset.sum_apply]
  convert Finset.single_le_sum (f := fun g ↦ (mask l ∘ (-g)) q) (fun _ _ ↦ mask_nonneg ..) hf using 1
  simp only [Function.comp_apply,Pi.neg_apply,he,mask_pos hq,side]

theorem pool_side (hq : 0 < G.depth q) (hl : 0 ≤ l) :
    G.pool l q ≤ G.faces.card * G.side l q := by
  rw [pool,Finset.sum_apply]
  rw [← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro f hf
  change mask l (-f q) ≤ _
  rcases le_or_gt (-f q) 0 with h|h
  · rw [mask_zero h]; exact (G.side_pos l q).le
  rw [mask_pos h]
  exact exp_le_exp.mpr <| mul_le_mul_of_nonpos_left (pow_le_pow_left₀
    (zero_le_one.trans (level_gt hq).le)
    (add_le_add_right (inv_anti₀ h (G.bound f hf q)) (1:ℝ)) 2) (neg_nonpos.mpr hl)

variable [IsManifold (Iₑ d) ∞ X]

theorem pool_jets (hl : ∀ᶠ i in R.l, 1 ≤ L i) (hp : Poly R L)
    (hd : ∀ᶠ i in R.l, 0 < G.depth (T.atPt i)) (hm : Poly R (G.level ∘ T.atPt))
    (hv : Grade W 1 c (fun i ↦ G.side (L i) (T.atPt i))) :
    Jets T 1 c (fun i ↦ G.pool (L i)) := by
  let U := fun (f : ℝ × X → ℝ) (i : ι) ↦ mask (L i) ∘ (-f)
  rw [show (fun i ↦ G.pool (L i)) = ∑ f ∈ G.faces, U f by funext i; rw [Finset.sum_apply]; rfl]
  apply Jets.sum
  intro f hf
  have ha := (Local.of_reg (z := T.limit) (G.smooth f hf)).neg
  have hj := moment_jets (T := T) hl hp ha (c := c) (fun j ↦
    moment_grade (N := fun i ↦ -f (T.atPt i)) hl
      (hd.mono fun i hi ↦ ⟨hi,G.bound f hf (T.atPt i)⟩) hm hv j) 0
  have he (i : ι) : moment (L i) 0 = mask (L i) := by ext x; simp [moment]
  simpa only [U,he] using! hj

end Rays.Front

end RobustWave
