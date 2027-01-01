module

public import Solution.SharpDirection

/-! A single coercivity constant on a neighborhood follows from continuity in coordinates and compactness of the fixed unit sphere. -/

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

def form (B : Body d X) (p : X) (β : ℝ) (φ : ℝ × X → ℝ) (z : ℝ × X)
    (v : ℝ × Vec d) :=
  hess B p (localField p φ) (coord p z) v v +
    (β - box B φ z / 2) * cone B p (coord p z).2 v

theorem form_quad (B : Body d X) (hφ : Reg d φ) (hz : z.2 ∈ (chartAt (Vec d) p).source)
    (β : ℝ) : Pencil.Quadratic (form B p β φ z) :=
  (hess_quad B p (u₀ := localField p φ) (z₀ := coord (d := d) p z)
    ((decoded_smooth hφ ((chartAt (Vec d) p).map_source hz)).of_le (by simp))).addMul
      (cone_quad B p _) _

theorem form_dir (hB : Admissible B) (hφ : Reg d φ) (ha : Reg d a)
    (hz : z.2 ∈ (chartAt (Vec d) p).source) (β : ℝ) :
    form B p β φ z (dir B p a z) = first B β φ a z := by
  rw [form,first,quad_chart hB hφ ha hz,cone_dir B ha hz]

theorem form_near (hB : Admissible B) (hφ : Reg d φ)
    (hp : ∀ v ≠ 0, 0 < form B z.2 β φ z v) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in 𝓝 z, ∀ a, Reg d a →
        c * power B a x ≤ first B β φ a x := by
  let p := z.2
  let F := fun (q : ℝ × ℝ × X) (v : ℝ × Vec d) ↦
    q.1 * size B p (coord p q.2).2 v < form B p β φ q.2 v
  have hs : z.2 ∈ (chartAt (Vec d) p).source := mem_chart_source _ _
  have hy : (coord (d := d) p z).2 ∈ (chartAt (Vec d) p).target := mem_chart_target _ _
  have he : ∀ᶠ q in 𝓝 ((0:ℝ),z), ∀ v ∈ Metric.sphere (0:ℝ × Vec d) 1, F q v := by
    apply (isCompact_sphere (0:ℝ × Vec d) 1).eventually_forall_of_forall_eventually
    intro v hv
    have hv' : v ≠ 0 := by rintro rfl; simp at hv
    let A := (ℝ × ℝ × X) × ℝ × Vec d
    let w : A := ((0,z),v)
    have hc : ContinuousAt (fun q : A ↦ coord (d := d) p q.1.2) w :=
      (coord_regular (z := z) hs).continuousAt.comp (x := w) (f := fun q : A ↦ q.1.2)
        (continuous_fst.snd.continuousAt)
    have hd : ContinuousAt (@Prod.snd (ℝ × ℝ × X) (ℝ × Vec d)) w := continuousAt_snd
    have hg := hB.form_cont hc.snd hy hd.snd hd.snd
    have hh := hB.hess_cont hc hy hd hd (smooth_preferred (hφ z))
    have hb : ContinuousAt (fun q : A ↦ β - box B φ q.1.2 / 2) w :=
      continuousAt_const.sub (((box_reg hB hφ).continuous.comp continuous_fst.snd).continuousAt.div_const 2)
    have hl := (continuous_fst.fst.continuousAt (x := w)).mul (hg.add (hd.fst.pow 2))
    have hr := hh.add (hb.mul (hg.sub (hd.fst.pow 2)))
    have ht : F (0,z) v := by simpa [F,p] using hp v hv'
    exact hl.eventually_lt hr ht
  obtain ⟨I,hI,O,hO,hi⟩ := mem_nhds_prod_iff.mp he
  obtain ⟨c,hc,hc'⟩ := ((show ∀ᶠ c in 𝓝[>] (0:ℝ), 0 < c from self_mem_nhdsWithin).and
    (mem_nhdsWithin_of_mem_nhds hI : ∀ᶠ c in 𝓝[>] (0:ℝ), c ∈ I)).exists
  refine ⟨c,hc,?_⟩
  filter_upwards [hO,continuous_snd.continuousAt.eventually
    ((chartAt (Vec d) p).open_source.mem_nhds hs)] with x hx hs'
  intro a ha
  rw [← size_dir B ha hs',← form_dir hB hφ ha hs']
  have hA := size_quad B p (coord p x).2
  have hF := form_quad B hφ hs' β
  by_cases hd : dir B p a x = 0
  · rw [hd,hA.zero,hF.zero,mul_zero]
  have ht : F (c,x) (‖dir B p a x‖⁻¹ • dir B p a x) :=
    hi (show (c,x) ∈ I ×ˢ O from ⟨hc',hx⟩) _ (Pencil.normalize hd)
  simp only [F,hA.scale,hF.scale,mul_left_comm c] at ht
  exact (lt_of_mul_lt_mul_left ht (sq_nonneg _)).le
theorem cubic_cont (hB : Admissible B) (hφ : Reg d φ) (β : ℝ) :
    Continuous (cubic B β φ) := by
  have hG := G_reg hB hφ hφ
  have hH := (G_reg hB hG hφ).continuous
  have hK := (box_reg hB hφ).continuous
  exact (hH.sub (hH.div_const _)).sub
    ((continuous_const.sub (hK.div_const _)).mul hG.continuous)

theorem positive_near (hB : Admissible B) (hφ : Reg d φ)
    (hp : ∀ v ≠ 0, 0 < form B z.2 β φ z v) (hcub : 0 < cubic B β φ z) :
    ∃ O ∈ 𝓝 z, ∃ c K, Positive B O φ β c K := by
  obtain ⟨c,hc,he⟩ := form_near hB hφ hp
  let c' := min c (cubic B β φ z / 2)
  let K := power B φ z + (4*β^2 + 2*box B φ z^2) + 1
  have hK₁ : power B φ z < K := by dsimp [K]; nlinarith [sq_nonneg β,sq_nonneg (box B φ z)]
  have hK₂ : 4*β^2 + 2*box B φ z^2 < K := by dsimp [K]; linarith [power_nonneg B φ z]
  have hl : c' < cubic B β φ z := (min_le_right _ _).trans_lt (half_lt_self hcub)
  have herr : Continuous fun x ↦ 4*β^2 + 2*box B φ x^2 :=
    continuous_const.add (continuous_const.mul ((box_reg hB hφ).continuous.pow 2))
  let O := {x | (∀ a, Reg d a → c * power B a x ≤ first B β φ a x) ∧
    c' < cubic B β φ x ∧ power B φ x < K ∧ 4*β^2 + 2*box B φ x^2 < K}
  have ho : O ∈ 𝓝 z := he.and
    (((cubic_cont hB hφ β).continuousAt.eventually (lt_mem_nhds hl)).and
      ((((power_reg hB hφ).continuous.continuousAt.eventually (gt_mem_nhds hK₁))).and
        (herr.continuousAt.eventually (gt_mem_nhds hK₂))))
  exact ⟨O,ho,c',K,hφ,lt_min hc (half_pos hcub),(power_nonneg B φ z).trans hK₁.le,
    fun x hx a ha ↦ (mul_le_mul_of_nonneg_right (min_le_left _ _) (power_nonneg B a x)).trans
      (hx.1 a ha),fun _ hx ↦ hx.2.1.le,fun _ hx ↦ hx.2.2.1.le,fun _ hx ↦ hx.2.2.2.le⟩

end Lorentz

end RobustWave
