module

public import Solution.EdgeRates

/-! One active face on an ultrafilter bounds the inverse distance to an edge point in arbitrary coordinates. -/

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


theorem Front.inverse_height (hd : 0 < G.depth q) :
    (G.depth q)⁻¹ ≤ G.height q := by
  have hu : G.level q ≤ G.height q+1 := (Front.current hd).2.2.2
  unfold Front.level Coat.rank at hu
  linarith

theorem Front.height_limit {u : Filter ι} [u.NeBot]
    (ht : Tendsto Z u (𝓝 q)) (hd : ∀ᶠ i in u, 0 < G.depth (Z i)) (he : G.depth q ≤ 0) :
    Tendsto (G.height ∘ Z) u atTop := by
  have hh := G.cont.continuousAt.tendsto.comp ht
  have hz := le_antisymm he (ge_of_tendsto hh (hd.mono fun _ hi ↦ hi.le))
  rw [hz] at hh
  have hl : Tendsto (G.depth ∘ Z) u (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hh,hd⟩
  exact tendsto_atTop_mono' _ (hd.mono fun _ hi ↦ Front.inverse_height hi)
    hl.inv_tendsto_nhdsGT_zero

variable [IsManifold (Iₑ d) ∞ X]

theorem Front.inverse_distance (hp : z.2 ∈ (chartAt (Vec d) p).target)
    (he : G.depth (decode p z) ≤ 0) (ht : Tendsto Y R.l (𝓝 z))
    (hh : Passage R F (G.height ∘ decode p ∘ Y))
    (hd : ∀ᶠ i in R.l, 0 < G.depth (decode p (Y i))) :
    Poly R (fun i ↦ ‖Y i-z‖⁻¹) := by
  obtain ⟨f,hf,ha⟩ := fixed_member (s:=G.faces) (P:=fun i f ↦
    -f (decode p (Y i)) = G.depth (decode p (Y i))) hh.thin
    (Eventually.of_forall fun _ ↦ G.attains _)
  obtain ⟨K,S,hs,hk⟩ := ((local_regular hp (G.smooth f hf _)).of_le
    (show 1 ≤ (∞ : WithTop ℕ∞) by simp)).exists_lipschitzOnWith
  apply ((Poly.const R (K:ℝ)).mul (Poly.scale R)).mono
  filter_upwards [ht.eventually hs,ha,hd,hh.scale] with i hi hai hdi hsi
  have hb := (G.bound f hf (decode p z)).trans he
  have hc := hk.dist_le_mul (Y i) hi z (mem_of_mem_nhds hs)
  rw [Real.dist_eq,dist_eq_norm] at hc
  have hg : G.depth (decode p (Y i)) ≤ K * ‖Y i-z‖ := by
    refine le_trans ?_ hc
    change _ ≤ |f (decode p (Y i)) - f (decode p z)|
    linarith only [hb,hai,neg_le_abs (f (decode p (Y i)) - f (decode p z))]
  have hx : 0 < ‖Y i-z‖ := pos_of_mul_pos_right (hdi.trans_le hg) (by positivity : (0:ℝ) ≤ K)
  rw [abs_of_pos (inv_pos.mpr hx)]
  refine le_trans ?_ (le_abs_self _)
  rw [Pi.mul_apply,hsi]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((Front.inverse_height hdi).trans
    ((F i).rank_le (G.height_one _))) (by positivity : (0:ℝ) ≤ K))
  rw [←one_div,←div_eq_mul_inv,div_le_div_iff₀ hx hdi,one_mul]
  exact hg

end Rays

end RobustWave
