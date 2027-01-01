module

public import Solution.DirectionalBox

/-! Lorentz pairings add weights, the wave operator preserves weight, and either operator propagates a small factor. Smooth metric coefficients are evaluated in a single patch. -/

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

variable {ι : Type*} {R : Scale ι} {W : Weight R}
  {e₁ e₂ e₃ : ℤ} {c₁ c₂ : Bool} {m n₀ : ℕ}
variable {F H U₀ A₀ V₀ C D : Family ι X}

variable {T : Track d X W}

omit [T2Space X] in
theorem invComp_local (hB : Admissible B) (i j : Fin d) (z : ℝ × X) :
    Loc d (invComp B z.2 i j) z := by
  filter_upwards [patch (mem_chart_source (Vec d) z.2) (z := z)] with y hy
  exact coord_regular_comp (g := fun x ↦ (metric B z.2 x.2)⁻¹ i j) hy
    ((hB.inverse_smooth ((chartAt _ _).map_source hy) i j).comp (coord (d := d) z.2 y) (f := Prod.snd) contDiffAt_snd)

omit [T2Space X] in
theorem connection_local (hB : Admissible B) (i j k : Fin d) (z : ℝ × X) :
    Loc d (connection B z.2 i j k) z := by
  filter_upwards [patch (mem_chart_source (Vec d) z.2) (z := z)] with y hy
  have hg := hB.gamma_reg ((chartAt _ _).map_source hy) (axis i) (axis j)
  exact coord_regular_comp (g := fun x ↦ gamma B z.2 x.2 (axis i) (axis j) k) hy
    (((EuclideanSpace.proj k : Vec d →L[ℝ] ℝ).contDiff.contDiffAt.comp _ hg).comp (coord (d := d) z.2 y) (f := Prod.snd) contDiffAt_snd)

namespace Jets

omit [MeasurableSpace X] in
theorem temporal (hf : Jets T e₁ c₁ F) : Jets T e₁ c₁ (fun i ↦ dt (F i)) := by
  apply (hf.next (1,0)).congr
  filter_upwards [hf.reg,T.source] with i hi hs
  filter_upwards [hi.eventually_nhds,patch hs] with y hy hy'
  exact ((show Loc d (F i) y from hy).temporal hy').symm

omit [T2Space X] in
theorem spatialPair (hf : Jets T e₁ c₁ F) (hh : Jets T e₂ c₂ H) (hB : Admissible B) :
    Jets T (e₁+e₂) (c₁ || c₂) (fun l ↦ dot B (F l) (H l)) := by
  have hm := fun i j ↦ fixed T (invComp_local hB i j T.limit)
  have hj (i j : Fin d) := ((hm i j).mul (hh.next (0,axis j))).mul (hf.next (0,axis i))
  have ha := sum (s := Finset.univ) (fun i _ ↦ sum (s := Finset.univ) (fun j _ ↦ hj i j))
  rw [zero_add,add_comm, Bool.false_or,Bool.or_comm] at ha
  apply ha.congr
  filter_upwards [hf.reg,hh.reg,T.source] with l hl hl' hs
  filter_upwards [hl.eventually_nhds,hl'.eventually_nhds,patch hs] with y hy hy' hs'
  simp only [Finset.sum_apply,Pi.mul_apply]
  exact (dot_chart hy hy' B hs').symm

theorem form (hf : Jets T e₁ c₁ F) (hh : Jets T e₂ c₂ H) (hB : Admissible B) :
    Jets T (e₁+e₂) (c₁ || c₂) (fun l ↦ G B (F l) (H l)) :=
  (hf.spatialPair hh hB).sub (hf.temporal.mul hh.temporal)

omit [T2Space X] in
theorem spatialLap (hf : Jets T e₁ c₁ F) (hB : Admissible B) :
    Jets T e₁ c₁ (fun l ↦ spaceLap B (F l)) := by
  have hm := fun i j ↦ fixed T (invComp_local hB i j T.limit)
  have hg := fun i j k ↦ fixed T (connection_local hB i j k T.limit)
  have hc (i j : Fin d) := sum (s := Finset.univ) (fun k _ ↦ (hg i j k).mul (hf.next (0,axis k)))
  simp only [zero_add,Bool.false_or] at hc
  have hj (i j : Fin d) :=
    (hm i j).mul (((hf.next (0,axis j)).next (0,axis i)).sub (hc i j))
  have ha := sum (s := Finset.univ) (fun i _ ↦ sum (s := Finset.univ) (fun j _ ↦ hj i j))
  rw [zero_add,Bool.false_or] at ha
  apply ha.congr
  filter_upwards [hf.reg,T.source] with l hl hs
  filter_upwards [hl.eventually_nhds,patch hs] with y hy hs'
  simp only [Finset.sum_apply,Pi.mul_apply,Pi.sub_apply]
  exact (lap_chart hy hB hs').symm

theorem wave (hf : Jets T e₁ c₁ F) (hB : Admissible B) :
    Jets T e₁ c₁ (fun l ↦ box B (F l)) :=
  (hf.spatialLap hB).sub hf.temporal.temporal

theorem quad (hf : Jets T e₁ c₁ F) (hB : Admissible B) :
    Jets T (e₁+e₁) c₁ (fun l ↦ Q B (F l)) := by
  have h := hf.form hf hB
  rw [Bool.or_self] at h
  exact h
end Jets

end Repair

end Lorentz

end RobustWave
