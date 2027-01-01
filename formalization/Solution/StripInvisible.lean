module

public import Solution.StripEquation

/-! The real solution is nontrivial even for a seed on the boundary. The open zero set includes every observation disjoint from the prescribed region. -/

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

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] in
theorem vanishes (p₀ : Fuel) (ht : a < G.top)
    (hq : q ∈ cylinder B (J a)) (he : q ∉ E) : G.depth q < 0 ∧ S.wave p₀ q = 0 := by
  have hd : G.depth q < 0 := lt_of_not_ge fun hh ↦ he (G.confine q
    ⟨Icc_subset_Icc (neg_le_neg ht.le) ht.le hq.1,hq.2⟩ hh)
  exact ⟨hd,S.wave_off p₀ hd.le⟩

theorem nonzero (ha : S.Arranged p₀) (ht : a < G.top) (hp : 0 < a) (ho : o ∈ B.D) :
    ¬ EqOn (S.wave p₀) 0 (cylinder B (J a)) := by
  have hd : 0 < G.depth (0,o) := (G.pos.trans G.start).trans_le (G.major _)
  have hu := (G.cont.comp (continuous_const.prodMk continuous_id')).continuousAt
    (x:=o) |>.eventually (lt_mem_nhds hd)
  have hx : o ∈ closure (interior B.D) := by rw [S.body.2.2.2.1]; exact ho
  obtain ⟨x,hi,hx⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually hu).exists
  let q : ℝ × X := (0,x)
  have hq : q ∈ cylinder B (J a) := ⟨⟨neg_nonpos.mpr hp.le,hp.le⟩,interior_subset hi⟩
  have hh : G.Active q :=
    ⟨⟨Icc_subset_Icc (neg_le_neg ht.le) ht.le hq.1,hq.2⟩,hx⟩
  intro he
  apply (ha.2 q (S.includes hh p₀)).nontrivial S.body (S.factor.inner _ hi).ne'
  have hw : S.wave p₀ =ᶠ[𝓝 q] S.rawWave p₀ := S.patched_eq p₀ _ hh.2 hq.2
  have h₁ : q ∈ Ioo (-a) a ×ˢ interior B.D := ⟨⟨neg_lt_zero.mpr hp,hp⟩,hi⟩
  apply hw.symm.trans
  filter_upwards [(isOpen_Ioo.prod isOpen_interior).eventually_mem h₁] with y hy
  exact he ⟨Ioo_subset_Icc_self hy.1,interior_subset hy.2⟩

theorem invisible (ha : S.Arranged p₀) (hf : Q₀.Fades) (ht : a < G.top)
    (hp : 0 < a) (ho : o ∈ B.D) {Z : Set (ℝ × X)} (hz : Disjoint E Z) :
    Invisible B a Z (S.potential p₀) (S.wave p₀) := by
  refine ⟨S.classical_wave ha hf ht,S.nonzero ha ht hp ho,
    {q | G.depth q < 0} ∪ (cylinder B (J a))ᶜ,
    (isOpen_lt G.cont continuous_const).union (isClosed_Icc.prod S.body.2.1.isClosed).isOpen_compl,?_,?_⟩
  · intro q hq
    by_cases hh : q ∈ cylinder B (J a)
    · exact Or.inl (S.vanishes p₀ ht hh (Set.disjoint_left.mp hz · hq)).1
    exact Or.inr hh
  rintro q ⟨h,hq⟩
  exact S.wave_off p₀ (le_of_lt (h.resolve_right (fun hn ↦ hn hq)))

end Scope

end Rays

end RobustWave
