module

public import Solution.FilteredCut

/-! Smoothness, wave equation, and invisibility after gluing on the admitted mass family. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays

variable {g₀ : Fuel → Prop}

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

namespace Corridor
variable (S : Corridor g₀ Q₀ r A)

theorem edge_chart (ha : S.Arranged p₀) (hf : Q₀.Fades)
    (hp : z.2 ∈ (chartAt (Vec d) p).target) (hq : decode p z ∈ S.strip)
    (hu : f = S.rawWave p₀ ∨ f = S.rawShift p₀) :
    ContDiffAt ℝ ∞ (localField p (S.patched p₀ f)) z ∧
    (G.depth (decode p z) ≤ 0 → ∀ w : List (Site d), word w (localField p (S.patched p₀ f)) z = 0) := by
  have he := (target_near hp).and ((decode_regular hp).continuousAt.eventually
    (S.open_strip.eventually_mem hq))
  obtain ⟨ε,hε,hb⟩ := nhds_basis_closedBall.mem_iff.mp he
  let D := G.depth ∘ decode (d:=d) p
  have hc : ContinuousOn D (closedBall z ε) := fun _ hy ↦
    (G.cont.continuousAt.comp (decode_regular (hb hy).1).continuousAt).continuousWithinAt
  obtain ⟨H,hH⟩ := ContinuousMap.exists_restrict_eq isClosed_closedBall
    (⟨_,hc.domRestrict⟩ : C(↥(closedBall z ε),ℝ))
  have hx (y : Site d) (hy : y ∈ ball z ε) : H y = D y :=
    DFunLike.congr_fun hH ⟨y,ball_subset_closedBall hy⟩
  have hg : Glues (ball z ε) H (localField p (S.cut p₀ f)) := by
    refine ⟨isOpen_ball,H.continuous,?_,?_⟩
    · intro y hy hd
      rw [hx _ hy] at hd
      obtain ⟨h₁,h₂⟩ := hb (ball_subset_closedBall hy)
      refine local_regular h₁ (S.cut_local h₂ hd ?_).reg
      intro hz
      rcases hu with rfl|rfl
      · exact (ha.solve hz).1
      · exact (ha.solve hz).2.1
    · intro y hy hd v hv hi w
      rw [hx _ hy] at hd
      obtain ⟨h₁,h₂⟩ := hb (ball_subset_closedBall hy)
      apply S.word_limit ha hf h₁ h₂ hd v hv _ hu w
      filter_upwards [hv (isOpen_ball.mem_nhds hy),hi] with a ha hi
      exact lt_of_lt_of_eq hi (hx _ ha)
  have hi : localField p (S.patched p₀ f) =ᶠ[𝓝 z] byZero H (localField p (S.cut p₀ f)) := by
    filter_upwards [ball_mem_nhds z hε] with y hy
    rw [byZero,hx y hy]
    rfl
  refine ⟨(hg.smooth.contDiffAt (ball_mem_nhds z hε)).congr_of_eventuallyEq hi,?_⟩
  intro hd w
  rw [(word_congr hi w).eq_of_nhds,hg.words (mem_ball_self hε)]
  exact zero_else ((hx z (mem_ball_self hε)).trans_le hd) _

theorem patch_reg (ha : S.Arranged p₀) (hf : Q₀.Fades)
    (hq : q ∈ S.strip) (hu : f = S.rawWave p₀ ∨ f = S.rawShift p₀) :
    ContMDiffAt (Iₛ d) 𝓘(ℝ, ℝ) ∞ (S.patched p₀ f) q := by
  have hp : q.2 ∈ (chartAt (Vec d) q.2).source := mem_chart_source _ _
  have hs : (coord (d:=d) q.2 q).2 ∈ (chartAt (Vec d) q.2).target :=
    (chartAt _ _).map_source hp
  have hc := (S.edge_chart ha hf hs (by rw [decode_coord hp]; exact hq) hu).1
  exact (coord_regular_comp hp hc).congr_of_eventuallyEq (decode_germ hp _).symm

end Corridor

namespace Corridor
variable (S : Corridor g₀ Q₀ r A)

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

end Corridor
namespace Corridor
variable (S : Corridor g₀ Q₀ r A)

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

end Corridor

theorem Anchor.arranged_family (hB : Admissible B) (hr : Factor B r)
    (hv : Q₀.Steady g₀ r A) (hf : Q₀.Fades) :
    ∃ Q : Anchor G, Q.Fades ∧ ∃ S : Corridor g₀ Q r A, ∃ n, ∀ p : Fuel,
      p.Meets g₀ n → S.Arranged p := by
  obtain ⟨Q,he,hq,hw⟩ := Anchor.restricted_selection hB hr hv
  obtain ⟨S⟩ := Anchor.corridor hB hr hq hw
  refine ⟨Q,?_,S,S.arrange⟩
  unfold Anchor.Fades
  rw [he]
  exact hf

end Rays

end RobustWave
