module

public import Solution.RepairMatrix

/-! Local nontriviality after correction. An identically zero germ would give two zero entries, force the original field to have zero germ by the determinant test, then annihilate all four generators. -/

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

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
variable {b t s : ℝ} {z : ℝ × X} {U V : ℝ × X → ℝ} {W : ℝ × X → E}

variable {w v : ℝ × X → Vec n} {A : Potential X n}

local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Reg" m:max a:max => ContMDiff (Iₛ m) Iᵣ ∞ a
namespace Lorentz
variable {a g r q φ ψ : ℝ × X → ℝ} {β : ℝ}

namespace Repair
variable {f h l c e k u₀ : ℝ × X → ℝ}

local notation "Loc" m:max b:max c:max => Local (d := m) b c
variable [T2Space X]

theorem Local.determinant (hg : Loc d g z) (ha : Loc d a z) (hc : Loc d c z)
    (hB : Admissible B) : Loc d (det B g a c) z := by
  have hq := hg.quad hB
  have hw := hg.adjust ha hc hB
  have h₁₁ : Loc d (m11 B g a) z := Local.one.add (ha.mul hq)
  have h₁₂ : Loc d (m12 B g c) z := hc.mul hq
  have h₂₁ : Loc d (m21 B g a c) z :=
    (hg.linOne ha hw hB).add (hg.linOne ha hg hB)
  have h₂₂ : Loc d (m22 B g a c) z :=
    Local.one.add ((hg.linTwo ha hc hw hB).add (hg.linTwo ha hc hg hB))
  exact (h₁₁.mul h₂₂).sub (h₁₂.mul h₂₁)

omit [T2Space X] [IsManifold (Iₑ d) ∞ X] in
theorem size_of_zero (B : Body d X) (he : g =ᶠ[𝓝 z] 0) (h : ℝ × X → ℝ) :
    size B g h z = 0 := by
  have hq : Q B g =ᶠ[𝓝 z] 0 := he.eventually_nhds.mono fun _ hg ↦ G_zero B hg g
  have hs : S B g z = 0 := G_zero B he _
  have ht : Z B g z = 0 := G_zero B hq _
  simp [size,he.eq_of_nhds,hq.eq_of_nhds,hs,ht]

theorem no_zero_adjust (hB : Admissible B) (hg : Loc d g z) (ha : Loc d a z)
    (hc : Loc d c z) (hs : size B g h z ≠ 0) (hd : det B g a c z ≠ 0) :
    ¬ adjust B g a c =ᶠ[𝓝 z] 0 := by
  intro hw
  apply hs
  apply size_of_zero
  filter_upwards [hg.eventually_nhds,ha.eventually_nhds,hc.eventually_nhds,hw.eventually_nhds,
    (hg.determinant ha hc hB).reg.continuousAt.eventually_ne hd] with y hy ha' hc' he hd'
  have h₀ : adjust B g a c =ᶠ[𝓝 y] 0 := he
  have h₁ := (row₁ B g a c y).symm.trans h₀.eq_of_nhds
  have h₂ := (row₂ hB (show Loc d g y from hy) ha' hc').symm.trans (G_zero B h₀ _)
  apply (mul_eq_zero.mp (show det B g a c y * g y = 0 from ?_)).resolve_left hd'
  simp only [Pi.zero_apply] at h₁
  simp only [det,Pi.sub_apply,Pi.mul_apply]
  linear_combination m22 B g a c y * h₁ - m12 B g c y * h₂

theorem no_zero_field (hB : Admissible B) (hg : Loc d g z) (hh : Loc d h z)
    (hV : Loc d V z) (hp : h z ≠ 0) (hs : size B g h z ≠ 0) (hd : jac B g h V z ≠ 0) :
    ¬ field B g h V =ᶠ[𝓝 z] 0 := by
  have hq := hg.quad hB
  have hf := hg.defect hV hB
  have ha : Loc d (coefA B g h V) z :=
    (hf.mul ((hg.form hq hB).dual hg hh hB hp hs 3)).smul _
  have hc : Loc d (coefB B g h V) z :=
    (hf.mul ((hq.form hq hB).dual hg hh hB hp hs 4)).smul _
  intro he
  apply no_zero_adjust hB hg ha hc hs hd
  filter_upwards [he] with y hy
  exact (mul_eq_zero.mp hy).resolve_left (Real.exp_ne_zero _)

end Repair

end Lorentz

end RobustWave
