module

public import Solution.Positive
public import Solution.DiskUpper
public import Solution.ConvexWall
public import Solution.Exterior

/-! Consequences for timeAll, the disk upper bound, and the strict supercritical case on a Euclidean exterior. -/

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

variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

variable {hB : Admissible B} {b s t M : ℝ} {w q : ℝ × X → Vec n}
    {A : Potential X n} {v : ℝ → (X → Vec n) → ℝ}
    {U P F : ℝ → Lp (Vec n) 2 B.vol} {Z Y : ℝ → H₀ hB n}
local notation "L" => Lp (Vec n) 2 B.vol
local notation "T" => H₀.value hB n
local notation "H" => H₀ hB n
local notation "𝕞" => Measure.restrict (volume : Measure ℝ) (J b)
open Core

theorem timeAll_le_beta {O : Set X} (hB : Admissible B)
    (hw : RelOpen B.D O) (hn : 0 < n) :
    timeAll B O n ≤ fullTime (beta B O) := by
  by_contra! h
  obtain ⟨r,hr,hlt⟩ := exists_between h
  have htop := (hlt.trans_le le_top).ne
  have hpos : 0 < r := bot_le.trans_lt hr
  let b := r.toReal / 2
  have hb : 0 < b := half_pos (ENNReal.toReal_pos hpos.ne' htop)
  have he : ENNReal.ofReal (fullTime b) = r := by
    rw [fullTime,show 2*b = r.toReal by unfold b; ring,ENNReal.ofReal_toReal htop]
  have hh : beta B O < ENNReal.ofReal b := by
    by_contra! hh
    exact hr.not_ge (he.symm.trans_le (by
      rw [fullTime,ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
      exact mul_le_mul_right hh _))
  exact hlt.not_ge ((timeAll_le_of_allBalls hb
    ((static_of_beta_lt hh).withMargin hB hb hw hn).allBalls).trans_eq he)

theorem DiskUpper.worst_timeAll_upper {a : ℝ} (ha : a ∈ Ioo (0:ℝ) (1/1000))
    (hn : 0 < n) :
    sSup ((fun W ↦ timeAll disk W n) '' windows a) ≤ ENNReal.ofReal (Real.pi/a + timeError) := by
  apply sSup_le
  rintro _ ⟨W,hw,rfl⟩
  exact (timeAll_le_beta disk_admissible hw.1 hn).trans
    ((le_sSup (s := (fun W ↦ fullTime (beta disk W)) '' windows a)
      (mem_image_of_mem _ hw)).trans (worst_beta_upper ha))

variable {Ω K : Set (Vec d)}

theorem exterior_margin (hΩ : SmoothDomain Ω) (hK : IsCompact K) (hk : K ⊆ Ω)
    (hne : K.Nonempty) (hcv : Convex ℝ K) (hb : 0 < b) (hr : radius K < b)
    (hn : 0 < n) :
    WithMargin (flat Ω) b ((flat Ω).D \ K) n :=
  ((static_exterior_iff hΩ.2.1 hK hk hne hcv hb).2 hr).withMargin hΩ.admissible hb
    ⟨Kᶜ,hK.isClosed.isOpen_compl,rfl⟩ hn

theorem flat_interior_window {W : Set (Vec d)} (ho : IsOpen Ω)
    (h : AllBalls (flat Ω) b (J b ×ˢ W) n) :
    AllBalls (flat Ω) b (J b ×ˢ (Ω ∩ W)) n := by
  intro M hM
  obtain ⟨C,hC,hh⟩ := h M hM
  refine ⟨C,hC,fun A hV w v hw ↦ ?_⟩
  have hs : (J b ×ˢ (Ω ∩ W)) =ᵐ[slab (flat Ω).vol b] (J b ×ˢ W) := by
    have ha : ∀ᵐ x ∂slab (flat Ω).vol b, x.2 ∈ Ω :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem ho.measurableSet)
    filter_upwards [ha] with x hx
    simp [hx]
  rw [Measure.restrict_congr_set hs]
  exact hh A hV w v hw

theorem exterior_supercritical (hΩ : SmoothDomain Ω) (hK : IsCompact K) (hk : K ⊆ Ω)
    (hne : K.Nonempty) (hcv : Convex ℝ K) (hb : 0 < b) (hr : radius K < b)
    (hn : 0 < n) :
    AllBalls (flat Ω) b (J b ×ˢ (Ω \ K)) n := by
  have h := flat_interior_window hΩ.2.1 (exterior_margin hΩ hK hk hne hcv hb hr hn).allBalls
  exact h.mono_window (prod_mono Subset.rfl fun x hx ↦ ⟨hx.1,hx.2.2⟩)

end RobustWave
