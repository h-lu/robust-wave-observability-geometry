module

public import Solution.WaveFront

/-! The spatial maximum plus absolute time has the required active sides for either time direction. -/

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
variable {z : Site d} {j : Joint d} {l : Cov d} {q : Jet d}
  {a : Data d} {ρ : Vec d → ℝ} {b C : ℝ} {S F : Set (ℝ × X)}
  {U V : Set (Site d)} {H : TwoForm (Site d)} {G : TwoForm (Joint d)}

variable {r : ℝ × X} {g : X → X × ℝ} {M : ℝ → Set ((ℝ × X) × (ℝ × X) × ℝ × X)}
    {K L R T : Set (ℝ × X)}
open WallChart

variable {Φ : (ℝ × X) × (ℝ × X) → ℝ} {i : (ℝ × X) × (ℝ × X)}
    {φ : Joint d → ℝ}

open Profile
variable {τ : TimeCost} {A : Flight B p x} {e θ : ℝ} {m : X → ℝ} {L₀ : X × X → ℝ}
    {J₀ : Joint d → ℝ} {P : Grid B} {η : ℝ}

variable {I : Set ℝ} {H₀ : Tile B} {a₁ : ℝ} {r₀ : X}
variable {up : Prop} {y₀ : ℝ × X} {t₀ : ℝ}
variable {h : ℝ} {α : (ℝ × X) × Vec d} {y₁ : ℝ × X}
    {E : Set (ℝ × X)} {f : Site d → ℝ} {ξ : ℝ} {D : Set X}

variable {a₀ : Spot d X}

variable {a' k : Vec d →L[ℝ] ℝ} {n : Vec d} {d₀ : Vec d → ℝ}
   {H' : TwoForm (Site d)} {f₀ : Site d → ℝ} {V₀ : Vec d → Vec d}
   {l₀ : Cov d} {z' : Site d}

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
local notation:max "Reg" n:max => ContMDiff (Iₛ n) 𝓘(ℝ,ℝ) ∞
variable {F₁ F₂ : ℝ × X → ℝ} {A₁ A₂ : Finset (ℝ × X → ℝ)} {C₀ : Set (ℝ × X)}
variable {lo hi : ℝ} {x₀ x₁ : X}
  {D₀ D₁ D₂ : X → ℝ} {Q₀ Q₁ : Finset (X → ℝ)}


open scoped Classical in
def inclined (Q : Finset (X → ℝ)) : Finset (ℝ × X → ℝ) :=
  Q.biUnion fun f ↦ {incline f 1,incline f (-1)}

omit [TopologicalSpace X] [MeasurableSpace X] in
theorem mem_inclined : F₁ ∈ inclined Q₀ ↔
    ∃ f ∈ Q₀, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ F₁ = incline f s := by
  classical
  simp only [inclined,Finset.mem_biUnion,Finset.mem_insert,Finset.mem_singleton]
  refine ⟨?_,?_⟩
  · rintro ⟨f,hf,h|h⟩
    · exact ⟨f,hf,1,Or.inl rfl,h⟩
    · exact ⟨f,hf,-1,Or.inr rfl,h⟩
  rintro ⟨f,hf,s,hs,rfl⟩
  rcases hs with rfl|rfl
  · exact ⟨f,hf,Or.inl rfl⟩
  · exact ⟨f,hf,Or.inr rfl⟩

theorem sign_mul_le (hs : s=1 ∨ s= -1) (t : ℝ) : s*t ≤ |t| := by
  rcases hs with rfl|rfl
  · simpa using le_abs_self t
  · simpa using neg_le_abs t

theorem best_sign (t : ℝ) : ∃ s : ℝ, (s=1 ∨ s= -1) ∧ s*t=|t| := by
  rcases le_total 0 t with h|h
  · exact ⟨1,Or.inl rfl,by rw [abs_of_nonneg h,one_mul]⟩
  · exact ⟨-1,Or.inr rfl,by rw [abs_of_nonpos h,neg_one_mul]⟩

theorem Heights.front (hh : Heights B b e D r₀ Q₀) (he : 0 < e) :
    Nonempty (Front B b (Prod.snd ⁻¹' D) r₀ True) := by
  obtain ⟨f,hf,hz⟩ := hh.center
  have hn : Q₀.Nonempty := ⟨f,hf⟩
  let m := highest hn
  have hc := (highest_cont hn fun f hf ↦ (hh.smooth f hf).continuous).comp
    (continuous_snd (X:=ℝ))
  refine ⟨⟨b+e,lt_add_of_pos_right _ he,e,he,inclined Q₀,?_,
    fun z ↦ m z.2 + |z.1|,hc.add continuous_fst.abs,fun z ↦ m z.2,hc,
    fun _ _ _ ↦ rfl,lt_of_lt_of_le (by linarith : e < -f r₀) (highest_ge hn hf _),
    fun z ↦ le_add_of_nonneg_right (abs_nonneg _),?_,?_,?_,?_⟩⟩
  · intro F hF
    obtain ⟨g,hg,s,_,rfl⟩ := mem_inclined.mp hF
    exact ((hh.smooth _ hg).comp contMDiff_snd).sub (contMDiff_const.mul contMDiff_fst)
  · intro F hF z
    obtain ⟨g,hg,s,hs,rfl⟩ := mem_inclined.mp hF
    unfold incline m
    linarith [highest_ge hn hg z.2,sign_mul_le hs z.1]
  · intro z
    obtain ⟨s,hs,he⟩ := best_sign z.1
    obtain ⟨g,hg,hg'⟩ := highest_at hn z.2
    exact ⟨incline g s,mem_inclined.mpr ⟨g,hg,s,hs,rfl⟩,by unfold incline m; linarith⟩
  · intro z hz h
    obtain ⟨g,hg,hg'⟩ := highest_at hn z.2
    have ht : |z.1| ≤ b+e := abs_le.mpr hz.1
    apply hh.localize g hg z.2 hz.2
    unfold m at h
    linarith
  intro F hF z hz h₁ h₂ h
  obtain ⟨g,hg,s,hs,rfl⟩ := mem_inclined.mp hF
  have ht : |z.1| ≤ b+e := abs_le.mpr hz.1
  unfold m at h₁ h₂ h
  unfold incline at h
  have hq : -g z.2 = highest hn z.2 := by
    linarith [highest_ge hn hg z.2,sign_mul_le hs z.1]
  obtain ⟨p,hp,hr⟩ := hh.regular g hg z.2 hz.2 ⟨by linarith,by linarith⟩
    fun k hk ↦ by linarith [highest_ge hn hk z.2]
  exact ⟨p,hp,Roof.incline (z:=coord p z) (s:=s) hr ((chartAt _ p).map_source hp)
    (by rcases hs with rfl|rfl <;> norm_num)⟩

variable [T2Space X] [SecondCountableTopology X]
variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB

theorem stationary_front (hw : WeakWall B) (hb : 0 < b) (hF : Stays B b F)
    (hr : (0,r₀) ∈ F) (hD : IsOpen D) (hf : Prod.snd '' F ⊆ D) :
    Nonempty (Front B b (Prod.snd ⁻¹' D) r₀ True) := by
  obtain ⟨a,ha,Q,hQ⟩ := stationary_heights hB hw hb hF hr hD hf
  exact hQ.front ha

end Rays

end RobustWave
