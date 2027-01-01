module

public import Solution.KitCount

/-! At each positive depth the weighted sum agrees in a neighborhood with a fixed finite linear combination. -/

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
variable {ι : Type*} {R : Scale ι} {W : Weight R} {T : Track d X W}
  {D L M N : ι → ℝ} {c : Bool} {e : ℤ}
open Divide Optics Waves
open scoped Classical
open Select (ColumnIndex)
variable {r : X → ℝ} {A : MassLaw d X} {f : ℝ × X → ℝ}
  {z z₁ z₂ : Site d} {n m w : ℕ} {J₀ : ℝ} {p₀ : Fuel} {q₀ q₁ : ℝ × X}

namespace Kit
variable (V : Kit G r A n) {U : Depot G r A} {F : ι → Fuel} {Z : ι → ℝ × X} {a₀ : ℕ}
variable [IsManifold (Iₑ d) ∞ X] [T2Space X]
  {t₀ : ℕ} {x₀ : Key G r A} {u₁ : Coeff G r A}


def amplitude (G : Front B b E o stat) (p₀ : Fuel) (e : ℕ) (J₀ : ℝ) (q₀ : ℝ × X) :=
  (p₀.width e J₀)⁻¹ * G.side p₀.l q₀

def atom (p₀ : Fuel) (e : ℕ) (x : Key G r A) :=
  amplitude G p₀ e (bandNo x.2.1) x.2.2.1 •
    x.1.column p₀ V.w (bandNo x.2.1) x.2.2.1 V.mode.flag x.2.2.2

def waves (p₀ : Fuel) (e : ℕ) (u : Coeff G r A) (q : ℝ × X) :=
  ∑ x ∈ V.keys p₀ (cutoff G q), (u x • V.atom p₀ e x) q

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] in
theorem amplitude_pos (G : Front B b E o stat) (p₀ : Fuel) (e : ℕ) (hj : 1 ≤ J₀)
    (q₀ : ℝ × X) : 0 < amplitude G p₀ e J₀ q₀ :=
  mul_pos (inv_pos.mpr (p₀.width_pos hj e)) (G.side_pos ..)

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] in
theorem waves_zero (p₀ : Fuel) (e : ℕ) : V.waves p₀ e 0 = 0 := by
  funext q
  simp [waves]

variable {V} (ht : V.deck.Ready p₀)
include ht

theorem atom_reg (hx : x₀ ∈ V.keys p₀ m) (e : ℕ) : Reg d (V.atom p₀ e x₀) := by
  obtain ⟨hu,_,hy⟩ := V.mem_keys.mp hx
  have hh := (x₀.1.mesh_window hy).1.exposure (ht _ hu) V.order
  exact contMDiff_const.mul (hh.reg (i:=x₀.2.2.2) (w₀:=V.mode.flag))

theorem include_key (hx : x₀ ∈ V.keys p₀ m) (hh : 2*G.level q ≤ t₀)
    (ha : V.atom p₀ a₀ x₀ q ≠ 0) : x₀ ∈ V.keys p₀ t₀ := by
  obtain ⟨hu,_,hy⟩ := V.mem_keys.mp hx
  have hc := (x₀.1.mesh_window hy).1
  have hl : x₀.1.Live p₀ V.w (bandNo x₀.2.1) x₀.2.2.1 V.mode.flag x₀.2.2.2 q := by
    intro he
    exact ha (by simp [atom,he.eq_of_nhds])
  have hs := (hc.reach (ht _ hu) V.order hl).2.2.2.1.trans hh
  refine V.mem_keys.mpr ⟨hu,?_,hy⟩
  unfold bandNo at hs
  exact_mod_cast (by linarith : (x₀.2.1:ℝ) < t₀)

theorem expansion (hq : 0 < G.depth q) (e : ℕ) (u : Coeff G r A) :
    V.waves p₀ e u =ᶠ[𝓝 q] ∑ x ∈ V.keys p₀ (cutoff G q), u x • V.atom p₀ e x := by
  filter_upwards [cutoff_near hq] with y hy
  have he {m m' : ℕ} (h₁ : 2*G.level y ≤ m) (h₂ : m ≤ m') :
      (∑ x ∈ V.keys p₀ m, (u x • V.atom p₀ e x) y) =
        ∑ x ∈ V.keys p₀ m', (u x • V.atom p₀ e x) y := by
    apply Finset.sum_subset (V.subset p₀ h₂)
    intro x hx hn
    have hz : V.atom p₀ e x y = 0 := by
      by_contra hh; exact hn (include_key ht hx h₁ hh)
    simp [hz]
  rw [waves,Finset.sum_apply]
  exact (le_total _ _).elim (he (cutoff_big hy.1).le) fun h ↦ (he hy.2 h).symm

theorem waves_reg (hq : 0 < G.depth q) (e : ℕ) (u : Coeff G r A) :
    Local (d:=d) (V.waves p₀ e u) q := by
  apply Local.congr _ (expansion ht hq e u).symm
  let s := V.keys p₀ (cutoff G q)
  let H := fun x ↦ u x • V.atom p₀ e x
  rw [show (∑ x ∈ s, H x) = fun y ↦ ∑ x ∈ s, H x y by funext y; rw [Finset.sum_apply]]
  exact Local.of_reg (ContMDiff.sum (f:=H) fun x hx ↦ contMDiff_const.mul (atom_reg ht hx e))


end Kit

end Rays

end RobustWave
