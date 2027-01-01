module

public import Solution.StripSmooth
public import Solution.LocalBox

/-! Exact Dirichlet equation on each shorter physical slab, including points of zero depth. -/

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
variable [IsManifold (Iₑ d) ∞ X] [T2Space X]

namespace Scope
variable (S : Scope Q₀ r A)

def potential (p₀ : Fuel) := A.atMass p₀.N + S.shift p₀

section
omit [IsManifold (Iₑ d) ∞ X] [T2Space X]
theorem contains (ht : a < G.top) : cylinder B (J a) ⊆ S.strip := by
  rintro ⟨t,x⟩ ⟨⟨h,h'⟩,hx⟩
  exact ⟨⟨(neg_lt_neg ht).trans_le h,h'.trans_lt ht⟩,S.thick hx⟩

theorem wave_off (p₀ : Fuel) (he : G.depth q ≤ 0) : S.wave p₀ q = 0 :=
  ite_eq_right (not_lt.mpr he)

theorem wave_wall (p₀ : Fuel) (hw : q.2 ∈ frontier B.D) : S.wave p₀ q = 0 := by
  have hz : S.rawWave p₀ q = 0 :=
    Dirichlet.on_wall B (r:=fixed r) (z:=q) (S.factor.on _ hw) _ _ _
  simp [wave,patched,cut,hz]

end

theorem edge_box (ha : S.Arranged p₀) (hf : Q₀.Fades) (hq : q ∈ S.strip)
    (hd : G.depth q ≤ 0) : Lorentz.box B (S.wave p₀) q = 0 := by
  have hp := mem_chart_source (Vec d) q.2
  have hs : (coord (d:=d) q.2 q).2 ∈ (chartAt (Vec d) q.2).target :=
    (chartAt _ _).map_source hp
  have hl : Local (d:=d) (S.wave p₀) q :=
    (S.open_strip.eventually_mem hq).mono fun _ hi ↦ S.patch_reg ha hf hi (Or.inl rfl)
  have hh := (S.edge_chart ha hf hs (by rw [decode_coord hp]; exact hq)
    (Or.inl rfl)).2 (by rw [decode_coord hp]; exact hd)
  have h₁ (v : Site d) : dir q.2 v (S.wave p₀) q = 0 := hh [v]
  have h₂ (v w : Site d) : dir q.2 v (dir q.2 w (S.wave p₀)) q = 0 :=
    (read_second _ hp v w).trans (hh [v,w])
  have h₃ : dt (dt (S.wave p₀)) q = 0 := (read_time hl hp).trans (hh [(1,0),(1,0)])
  rw [Lorentz.box,h₃,lap_chart hl S.body hp]
  simp [h₁,h₂]

theorem wave_box (ha : S.Arranged p₀) (hf : Q₀.Fades) (ht : a < G.top)
    (hq : q ∈ cylinder B (J a)) :
    Lorentz.box B (S.wave p₀) q = S.potential p₀ q * S.wave p₀ q := by
  rcases lt_or_ge 0 (G.depth q) with hd|hd
  · have hh : G.Active q :=
      ⟨⟨Icc_subset_Icc (neg_le_neg ht.le) ht.le hq.1,hq.2⟩,hd⟩
    have hw : S.wave p₀ =ᶠ[𝓝 q] S.rawWave p₀ := S.patched_eq p₀ _ hd hq.2
    have hv : S.shift p₀ =ᶠ[𝓝 q] S.rawShift p₀ := S.patched_eq p₀ _ hd hq.2
    rw [(box_germ B hw).eq_of_nhds,hw.eq_of_nhds,potential,Pi.add_apply,hv.eq_of_nhds]
    exact (ha.solve (S.includes hh p₀)).2.2
  rw [S.edge_box ha hf (S.contains ht hq) hd,S.wave_off p₀ hd,mul_zero]

theorem classical_wave (ha : S.Arranged p₀) (hf : Q₀.Fades) (ht : a < G.top) :
    ClassicalWave B a (S.potential p₀) (S.wave p₀) := by
  refine ⟨⟨S.strip,S.open_strip,S.contains ht,fun q hq ↦ ?_⟩,
    ⟨S.strip,S.open_strip,S.contains ht,fun q hq ↦ ?_⟩,
    fun _ _ _ hw ↦ S.wave_wall p₀ hw,?_⟩
  · exact ((A.regular p₀.N q).add (S.patch_reg ha hf hq (Or.inr rfl))).contMDiffWithinAt
  · exact (S.patch_reg ha hf hq (Or.inl rfl)).contMDiffWithinAt
  intro t ht' p hp
  have hm := S.wave_box ha hf ht (q:=(t,p)) ⟨ht',interior_subset hp⟩
  change dt (dt (S.wave p₀)) (t,p) - spaceLap B (S.wave p₀) (t,p) + _ = 0
  rw [←hm,Lorentz.box]
  ring

end Scope

end Rays

end RobustWave
