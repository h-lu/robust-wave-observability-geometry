module

public import Solution.PulseField
public import Solution.StripInvisible
public import Solution.OrderedMass
public import Solution.WitnessAssembly

/-! An exact invisible scalar wave for every moving witness with a weakly convex wall. The support separation and the increase in time are simultaneous. -/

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


theorem Fuel.exists_good (n : ℕ) : ∃ p₀ : Fuel, p₀.Good n := by
  obtain ⟨x,hx,hm,hg⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((tendsto_exp_atTop.eventually (eventually_ge_atTop (max (4:ℝ) n))).and
      (Packet.linear_exp zero_lt_one (2*n)))).exists
  rw [one_mul] at hg
  have ha := (le_max_left _ _).trans hm
  refine ⟨⟨exp x,exp x,exp x,ha,by linarith,le_rfl,(abs_of_pos (exp_pos x)).le,le_rfl⟩,
    (le_max_right _ _).trans hm,?_⟩
  change (n:ℝ)*(log (exp x) + 1) ≤ exp x
  rw [log_exp]
  nlinarith

theorem Anchor.extend_wave (hB : Admissible B) (hr : Factor B r)
    (hv : Q₀.Valid r A) (hf : Q₀.Fades) :
    ∃ Q : Anchor G, Q.Fades ∧ ∃ S : Scope Q r A, ∃ n, ∀ p : Fuel, p.Good n → S.Arranged p := by
  obtain ⟨Q,he,hq,hw⟩ := Anchor.double_selection hB hr hv
  obtain ⟨S⟩ := Anchor.scope hB hr hq hw
  refine ⟨Q,?_,S,S.arrange⟩
  unfold Anchor.Fades
  rw [he]
  exact hf

variable [SecondCountableTopology X]
theorem Front.invisible (G : Front B b E o stat) (hB : Admissible B) (hb : 0 < b)
    (ho : o ∈ B.D) {Z : Set (ℝ × X)} (hz : Disjoint E Z) :
    ∃ σ : ℝ, 0 < σ ∧ ∃ V u, Invisible B (b+σ) Z V u := by
  obtain ⟨r,hr⟩ := factor_exists hB
  obtain ⟨P⟩ := G.pulse
  obtain ⟨Q,hf,S,n,hs⟩ := Anchor.extend_wave hB hr (P.valid hB hr) (P.fades r)
  obtain ⟨p₀,hp⟩ := Fuel.exists_good n
  have ht := G.longer
  refine ⟨(G.top-b)/2,by linarith,S.potential p₀,S.wave p₀,?_⟩
  exact S.invisible (hs _ hp) hf (by linarith) (by linarith) ho hz

theorem realizes (hB : Admissible B) (hw : WeakWall B) (hb : 0 < b)
    {H : Set (ℝ × X)} (hf : Stays B b H) : RealizesWitness B b H := by
  intro Z hz hZ
  obtain ⟨⟨t,x⟩,hx,ht⟩ := hf.middle
  change t = 0 at ht
  subst t
  obtain ⟨G⟩ := moving_front hB hw hb hf hx hz.isClosed.isOpen_compl
    (fun _ h hh ↦ Set.disjoint_left.mp hZ h hh)
  exact G.invisible hB hb (hf.hidden hx).2 disjoint_compl_left

theorem moving_construction : MovingConstruction := by
  intro d X _ _ _ _ _ _ _ B hB hw b hb F hf
  exact realizes hB hw hb hf

end Rays

end RobustWave
