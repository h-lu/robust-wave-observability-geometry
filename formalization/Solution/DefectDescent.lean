module

public import Solution.DefectStep

/-! The quotient field and the residual divided by the next power of the wall factor, at any finite order. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Lorentz.Repair

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p x : X} {y : Vec d}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : X → E} {f : Vec d → E}
variable [IsManifold (Iₑ d) ∞ X]

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
variable {b t s : ℝ} {z : ℝ × X} {U V : ℝ × X → ℝ} {W : ℝ × X → E}

variable {w u' v : ℝ × X → ℝ}

local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Reg" m:max a:max => ContMDiff (Iₛ m) Iᵣ ∞ a
variable {a g r q φ ψ : ℝ × X → ℝ} {β : ℝ}

variable {f h l c e k u₀ : ℝ × X → ℝ}

local notation "Loc" m:max b:max c:max => Local (d := m) b c
variable [T2Space X]

variable {ι : Type*} {R : Scale ι} {W : Weight R}
  {e₁ e₂ e₃ : ℤ} {c₁ c₂ : Bool} {m n₀ : ℕ}
variable {F H U₀ A₀ V₀ C D R₀ D₀ E₀ W₀ : Family ι X}

variable {T : Track d X W}


def descend (B : Body d X) (r ψ V w : ℝ × X → ℝ) (m : ℕ) :
    (ℝ × X → ℝ) × (ℝ × X → ℝ) :=
  Nat.rec (motive:=fun _ ↦ (ℝ × X → ℝ) × (ℝ × X → ℝ))
    (w,defect B (r*w) V)
    (fun i u ↦ (replaceField r ψ i u.1 u.2,replaceDefect B r ψ V i u.2)) m

theorem descend_valid (hB : Admissible B) (hr : Loc d r z) (hψ : Loc d ψ z)
    (hV : Loc d V z) (hw : Loc d w z) (hu : (Q B r z + r z^2) * ψ z = 1) (m : ℕ) :
    let j := descend B r ψ V w m
    Loc d j.1 z ∧ Loc d j.2 z ∧ defect B (r*j.1) V z = r z^m * j.2 z := by
  induction m with
  | zero => exact ⟨hw,(hr.mul hw).defect hV hB,by simp [descend]⟩
  | succ m ih =>
    let j := descend B r ψ V w m
    obtain ⟨ha,he,hf⟩ := ih
    have hc : Loc d (pad ψ m j.2) z := (hψ.mul he).smul _
    have ht : Loc d (remain B r V m (pad ψ m j.2)) z :=
      ((hr.mul (hc.defect hV hB)).add (((hr.wave hB).mul hc).smul _)).add ((hr.form hc hB).smul _)
    exact ⟨ha.add ((hr.pow _).mul hc),((hr.mul hψ).mul he).add ht,step_eq hr ha hψ he hu hf⟩

def descent (B : Body d X) (R₀ D V₀ W₀ : Family ι X) (j : ℕ) (i : ι) :=
  descend B (R₀ i) (D i) (V₀ i) (W₀ i) j

theorem descent_rates (hB : Admissible B) (hr : Jets T 0 false R₀) (hψ : Jets T 0 false D)
    (hV : Jets T 0 false V₀)
    (hf : Jets T 1 true (fun i ↦ defect B (R₀ i * W₀ i) (V₀ i))) (m : ℕ) :
    let j := descent B R₀ D V₀ W₀ m
    Jets T 1 true ((fun i ↦ (j i).1) - W₀) ∧ Jets T 1 true (fun i ↦ (j i).2) := by
  induction m with
  | zero =>
    refine ⟨?_,hf⟩
    change Jets T 1 true (W₀-W₀)
    rw [sub_self]
    exact Jets.zero T 1 true
  | succ m ih =>
    let j := descent B R₀ D V₀ W₀ m
    obtain ⟨ha,he⟩ := ih
    have hc : Jets T 1 true (fun i ↦ pad (D i) m (j i).2) := (hψ.mul he).smul _
    have ht : Jets T 1 true (fun i ↦ remain B (R₀ i) (V₀ i) m (pad (D i) m (j i).2)) :=
      ((hr.mul ((hc.wave hB).sub (hV.mul hc))).add (((hr.wave hB).mul hc).smul _)).add
        ((hr.form hc hB).smul _)
    refine ⟨?_,((hr.mul hψ).mul he).add ht⟩
    have hk : Jets T 1 true ((R₀^(m+1)) * fun i ↦ pad (D i) m (j i).2) :=
      ((hr.pow (m+1)).mul hc).cast (by simp)
    apply (ha.add hk).congr
    exact Eventually.of_forall fun i ↦ Eventually.of_forall fun y ↦ by
      change (j i).1 y - W₀ i y + (R₀ i^(m+1) * pad (D i) m (j i).2) y =
        ((j i).1 + R₀ i^(m+1) * pad (D i) m (j i).2) y - W₀ i y
      simp only [Pi.add_apply]
      ring

end Lorentz.Repair

end RobustWave
