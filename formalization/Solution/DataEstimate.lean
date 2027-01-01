module

public import Solution.WeakData
public import Solution.WeakApproximation

/-! An estimate on solutions with energy data extends by continuous dependence to every weak displacement solution for the given multiplier. -/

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
variable {a C : ℝ} {O : Set X} {W : Set (ℝ × X)} {v' : ℝ → (X → Vec n) → ℝ}
    {G : ℝ → Lp (Vec n) 2 B.vol} {r : ℝ × X → Vec n}

def InitialEstimate (hB : Admissible B) (b : ℝ) (W : Set (ℝ × X)) (A : Potential X n)
    (C : ℝ) : Prop :=
  ∀ y : H₀ hB n, ∀ p : Lp (Vec n) 2 B.vol, ∃ q v, Weak B b A q v ∧
    (fun x ↦ q (-b,x)) =ᵐ[B.vol] H₀.value hB n y ∧
    (∀ f : Core hB n, v (-b) f.rep = ⟪p,valL hB n f⟫) ∧
    xNorm B q v (-b) ≤ C * l2 ((slab B.vol b).restrict W) q

theorem stateSize_limit {U : ℕ → L} {Z : ℕ → H} {u : L} {z : H}
    (hu : Tendsto U atTop (𝓝 u)) (hz : Tendsto Z atTop (𝓝 z)) :
    Tendsto (fun j ↦ stateSize (U j) (Z j)) atTop (𝓝 (stateSize u z)) :=
  ((hu.norm.pow 2).add (hz.norm.pow 2)).sqrt

theorem InitialEstimate.control (h : InitialEstimate hB b W A C)
    (hV : InBall B b M A) (hM : 0 ≤ M) (hb : -b ≤ b) (hC : 0 ≤ C)
    (hw : Weak B b A w v) (hu : WavePath hB b A w U Z F M) (y : H) (p : L) :
    stateSize (T y) ((T).adjoint p) ≤ C * (shortFactor b M *
      stateSize (T y-U (-b)) ((T).adjoint p-Z (-b)) * rootDuration b +
      l2 ((slab B.vol b).restrict W) w) := by
  obtain ⟨q,v',hq,h₁,h₂,he⟩ := h y p
  obtain ⟨P,Y,G,hg,hf⟩ := hq.hilbert hB hV hM
  have hl : -b ∈ J b := ⟨le_rfl,hb⟩
  have hy : T y = P (-b) := Lp.ext (h₁.symm.trans (hg.repr _ hl))
  have hp : (T).adjoint p = Y (-b) := by
    apply DualData.riesz_ext
    intro g
    rw [(hf _ hl).1,h₂,ContinuousLinearMap.adjoint_inner_left,H₀.value_embed]
  rw [hy,hp]
  rw [(hf _ hl).2] at he
  exact he.trans (mul_le_mul_of_nonneg_left (hg.obs_dist hu hq.1 hw.1 hV hM hb W) hC)

theorem InitialEstimate.all (h : InitialEstimate hB b W A C)
    (hV : InBall B b M A) (hM : 0 ≤ M) (hb : -b ≤ b) (hC : 0 ≤ C) :
    XEstimate B b W A C := by
  intro w v hw
  obtain ⟨U,Z,F,hu,he⟩ := hw.hilbert hB hV hM
  obtain ⟨y,hy⟩ := sequence_dense (H₀.dense_value hB n) (U (-b))
  obtain ⟨p,hp⟩ := sequence_dense (H₀.dense_adjoint hB n) (Z (-b))
  have hd := stateSize_limit (hy.sub (tendsto_const_nhds (x := U (-b))))
    (hp.sub (tendsto_const_nhds (x := Z (-b))))
  have hh := le_of_tendsto_of_tendsto (stateSize_limit hy hp)
    ((((hd.const_mul (shortFactor b M)).mul_const (rootDuration b)).add_const
      (l2 ((slab B.vol b).restrict W) w)).const_mul C)
    (Eventually.of_forall fun j ↦ h.control hV hM hb hC hw hu (y j) (p j))
  rw [(he _ ⟨le_rfl,hb⟩).2]
  simpa [stateSize] using hh

end RobustWave
