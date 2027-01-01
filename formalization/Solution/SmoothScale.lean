module

public import Solution.ScopeReady

/-! A smooth substitute for the reciprocal depth inside the positive set. Ties between active faces cause no loss of regularity. -/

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

open Real Lorentz.Repair
local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
local notation:max "Reg" n:max => ContMDiff (Iₛ n) 𝓘(ℝ,ℝ) ∞
variable {b l a μ k σ : ℝ} {j : ℕ} {q : ℝ × X} {g : ℝ × X → ℝ}
  {E : Set (ℝ × X)} {o : X} {stat : Prop} {G : Front B b E o stat}
variable {ι : Type} {R : Scale ι} {W : Weight R} {T : Track d X W}
  {D L M N : ι → ℝ} {c : Bool} {e : ℤ}
open Divide Optics Waves
open scoped Classical
open Select (ColumnIndex)
variable {r : X → ℝ} {A : MassLaw d X} {f : ℝ × X → ℝ}
  {z z₁ z₂ : Site d} {n m w : ℕ} {J₀ : ℝ} {p₀ : Fuel} {q₀ q₁ : ℝ × X}
open Packet
variable {F : ι → Fuel} {Z : ι → ℝ × X} {J₁ : ι → ℝ}
  {Y : ι → Site d} {L₁ : ι → Site n} {U : Depot G r A}
  {V : Kit G r A n} {Q₀ : Anchor G} {H₀ : Family ι X} {u : ι → Coeff G r A}
  {y : Coeff G r A} {j₀ : ℕ} {t₁ : ι → ℕ} {D₀ : Mode d n}


namespace Front
open Coat

def first (G : Front B b E o stat) (l : ℝ) : ℝ × X → ℝ :=
  ∑ f ∈ G.faces, moment l 1 ∘ (-f)

theorem first_local (G : Front B b E o stat) (hl : 0 < l) (q : ℝ × X) :
    Local (d:=d) (G.first l) q := by
  let H := fun (f : ℝ × X → ℝ) ↦ moment l 1 ∘ (-f)
  unfold first
  rw [show (∑ f ∈ G.faces, H f) = fun y ↦ ∑ f ∈ G.faces, H f y by funext y; rw [Finset.sum_apply]]
  exact Local.of_reg (ContMDiff.sum (f:=H) fun f hf ↦
    (contMDiff_iff_contDiff.mpr (moment_reg hl 1)).comp (G.smooth _ hf).neg)

theorem first_bound (hq : 0 < G.depth q) (l : ℝ) :
    (G.depth q)⁻¹ * G.side l q ≤ G.first l q := by
  obtain ⟨f,hf,he⟩ := G.attains q
  rw [first,Finset.sum_apply]
  convert Finset.single_le_sum (f := fun g ↦ (moment l 1 ∘ (-g)) q)
    (fun _ _ ↦ moment_nonneg ..) hf using 1
  simp only [Function.comp_apply,Pi.neg_apply,he,moment,mask_pos hq,side,pow_one]

theorem first_jets [IsManifold (Iₑ d) ∞ X]
    (hl : ∀ᶠ i in R.l, 1 ≤ L i) (hp : Poly R L)
    (hd : ∀ᶠ i in R.l, 0 < G.depth (T.atPt i)) (hm : Poly R (G.level ∘ T.atPt))
    (hv : Grade W 1 c (fun i ↦ G.side (L i) (T.atPt i))) :
    Jets T 1 c (fun i ↦ G.first (L i)) := by
  let U := fun (f : ℝ × X → ℝ) (i : ι) ↦ moment (L i) 1 ∘ (-f)
  rw [show (fun i ↦ G.first (L i)) = ∑ f ∈ G.faces, U f by funext i; rw [Finset.sum_apply]; rfl]
  apply Jets.sum
  intro f hf
  exact moment_jets hl hp (Local.of_reg (G.smooth f hf)).neg (fun j ↦
    moment_grade (N:=fun i ↦ -f (T.atPt i)) hl
      (hd.mono fun i hi ↦ ⟨hi,G.bound f hf (T.atPt i)⟩) hm hv j) 1

def gauge (G : Front B b E o stat) (l : ℝ) (q : ℝ × X) :=
  2 + (2 * (G.faces.card:ℝ)) * (G.first l q / G.pool l q)

theorem gauge_bound (hq : 0 < G.depth q) (hl : 0 < l) :
    2*G.level q ≤ G.gauge l q := by
  have hh := G.side_pos l q
  have hp := hh.trans_le (side_pool hq l)
  have hd : (G.depth q)⁻¹ ≤ G.faces.card * (G.first l q / G.pool l q) := by
    rw [←mul_div_assoc,le_div_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left (pool_side hq hl.le) (inv_pos.mpr hq).le,
      mul_le_mul_of_nonneg_left (first_bound hq l) (Nat.cast_nonneg G.faces.card)]
  unfold gauge level Coat.rank
  linarith

theorem gauge_local (hq : 0 < G.depth q) (hl : 0 < l) : Local (d:=d) (G.gauge l) q :=
  (Local.const 2).add (((G.first_local hl q).div (Local.of_reg (G.pool_reg hl))
    ((G.side_pos l q).trans_le (side_pool hq l)).ne').smul _)

theorem gauge_jets [IsManifold (Iₑ d) ∞ X] (ht : Route G T F)
    (hu : T.get (fun i ↦ G.pool (F i).l) =ᶠ[R.l] W.val)
    (hv : Grade W 1 false (fun i ↦ G.side (F i).l (T.atPt i))) :
    Jets T 0 false (fun i ↦ G.gauge (F i).l) := by
  have hh := first_jets (Eventually.of_forall fun i ↦ (F i).cost) ht.cost ht.depth ht.band hv
  exact (Jets.const T 2).add (((hh.div (ht.pool hv) (T.weigh hu)).cast (by decide)).smul _)
end Front

end Rays

end RobustWave
