module

public import Solution.SecondTest

/-! A regular local equation for the open set yields the closed-domain wall convention of the frozen targets. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

section RegularLevel
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ : E → ℝ} {x v : E} {Ω : Set E}

theorem positive_direction {l : E →L[ℝ] ℝ} (hn : l ≠ 0) : ∃ v, 0 < l v := by
  obtain ⟨v,hv⟩ := DFunLike.ne_iff.mp hn
  change l v ≠ 0 at hv
  rcases hv.lt_or_gt with h | h
  · exact ⟨-v,by rw [map_neg]; exact neg_pos.mpr h⟩
  · exact ⟨v,h⟩

theorem ray_hasDerivAt (x v : E) :
    HasDerivAt (fun s : ℝ ↦ x + s • v) v 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x

theorem ray_tendsto (x v : E) :
    Tendsto (fun s : ℝ ↦ x + s • v) (𝓝[>] 0) (𝓝 x) := by
  have h := (ray_hasDerivAt x v).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))
  simpa using h

theorem ray_increases (h : DifferentiableAt ℝ ρ x) (hp : 0 < fderiv ℝ ρ x v) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ρ x < ρ (x+s • v) := by
  have h' : DifferentiableAt ℝ ρ (x + (0:ℝ) • v) := by simpa
  have hd := h'.hasFDerivAt.comp_hasDerivAt 0 (ray_hasDerivAt x v)
  have he : HasDerivAt (fun s : ℝ ↦ ρ (x+s • v)) (fderiv ℝ ρ x v) 0 := by
    simpa [Function.comp_def] using hd
  simpa using increases_right he hp

theorem closed_sublevel (h : DifferentiableAt ℝ ρ x) (hn : fderiv ℝ ρ x ≠ 0)
    (he : ∀ᶠ y in 𝓝 x, y ∈ Ω ↔ ρ y < 0) : x ∈ closure Ω ↔ ρ x ≤ 0 := by
  constructor
  · intro hx
    by_contra! hp
    obtain ⟨y,hy,hy',hpos⟩ :=
      ((mem_closure_iff_frequently.mp hx).and_eventually
        (he.and (h.continuousAt.eventually (lt_mem_nhds hp)))).exists
    exact (hy'.mp hy).not_ge (le_of_lt hpos)
  · intro hx
    obtain ⟨v,hv⟩ := positive_direction hn
    have hd := h.neg
    have hp : 0 < fderiv ℝ (-ρ) x (-v) := by
      rw [h.hasFDerivAt.neg.fderiv,neg_apply,map_neg,neg_neg]
      exact hv
    apply isClosed_closure.mem_of_tendsto (ray_tendsto x (-v))
    filter_upwards [ray_increases hd hp,(ray_tendsto x (-v)).eventually he] with s hs hs'
    exact subset_closure (hs'.mpr ((neg_lt_neg_iff.mp hs).trans_le hx))

theorem closed_sublevel_near (h : ContDiff ℝ ∞ ρ) (hn : fderiv ℝ ρ x ≠ 0)
    (he : ∀ᶠ y in 𝓝 x, y ∈ Ω ↔ ρ y < 0) :
    ∀ᶠ y in 𝓝 x, y ∈ closure Ω ↔ ρ y ≤ 0 := by
  have hd := (h.continuous_fderiv (by simp)).continuousAt (x := x)
  filter_upwards [hd.eventually (isOpen_ne.mem_nhds hn),he.eventually_nhds] with y hy hy'
  exact closed_sublevel (h.differentiable (by simp) y) hy hy'
end RegularLevel

variable {d : ℕ} {Ω : Set (Vec d)}

theorem SmoothDomain.interior_closure (h : SmoothDomain Ω) : interior (closure Ω) = Ω := by
  refine Subset.antisymm ?_ (interior_maximal subset_closure h.2.1)
  intro x hx
  by_contra hn
  have hb : x ∈ frontier Ω := ⟨interior_subset hx,fun hi ↦ hn (interior_subset hi)⟩
  obtain ⟨ρ,hρ,h0,hd,he⟩ := h.2.2.2.2 x hb
  obtain ⟨v,hv⟩ := positive_direction hd
  obtain ⟨s,hs,hs',hc⟩ := ((ray_increases (hρ.differentiable (by simp) x) hv).and
    ((ray_tendsto x v).eventually ((closed_sublevel_near hρ hd he).and
      (show ∀ᶠ y in 𝓝 x, y ∈ closure Ω from mem_interior_iff_mem_nhds.mp hx)))).exists
  exact (h0 ▸ hs : 0 < ρ (x+s • v)).not_ge (hs'.mp hc)

theorem SmoothDomain.frontier_closure (h : SmoothDomain Ω) :
    frontier (closure Ω) = frontier Ω := by
  rw [frontier,closure_closure,h.interior_closure,frontier,h.2.1.interior_eq]

theorem SmoothDomain.wall (h : SmoothDomain Ω) {x : Vec d} (hx : x ∈ frontier (flat Ω).D) :
    ∃ ρ, DefinesWall (flat Ω) x ρ := by
  change x ∈ frontier (closure Ω) at hx
  rw [h.frontier_closure] at hx
  obtain ⟨ρ,hρ,h0,hd,he⟩ := h.2.2.2.2 x hx
  exact ⟨ρ,hρ,h0,hd,closed_sublevel_near hρ hd he⟩

end RobustWave
