module

public import Solution.LimitReach
public import Solution.Middle

/-! At the enclosing radius the closed complement of the propagated region lies in the double cone. The test uses only the interior of the smooth ambient domain. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Endpoint
open Lorentz Metric
variable {d n : ℕ} {Ω K : Set (Vec d)} {b M t r : ℝ} {p : Vec d} {z : ℝ × Vec d}
    {hΩ : SmoothDomain Ω}

def dark (hΩ : SmoothDomain Ω) (K : Set (Vec d)) (b : ℝ) :=
  (domain hΩ.admissible b ((flat Ω).D \ K)).reachedᶜ

theorem open_outer (Ω : Set (Vec d)) (hK : IsCompact K) (b : ℝ) :
    RelOpen (J b ×ˢ (flat Ω).D) (J b ×ˢ ((flat Ω).D \ K)) :=
  cylinder_open ⟨Kᶜ,hK.isClosed.isOpen_compl,rfl⟩

theorem dark_sub (hΩ : SmoothDomain Ω) (hK : IsCompact K) (b : ℝ) :
    dark hΩ K b ⊆ J b ×ˢ K := by
  intro z hz
  have hh := outside_reached hΩ.admissible (open_outer Ω hK b) false ∅ hz
  exact ⟨hh.1.1,Classical.byContradiction fun hn ↦ hh.2 ⟨hh.1.1,hh.1.2,hn⟩⟩

theorem dark_test (hΩ : SmoothDomain Ω) (hK : IsCompact K) (hk : K ⊆ Ω) (hb : 0 < b)
    (z : ℝ × Vec d) (hz : z ∈ dark hΩ K b) (ht : z.1 ∈ Ioo (-b) b)
    (f : ℝ × Vec d → ℝ) (hf : ContDiff ℝ ∞ f)
    (hm : IsLocalMaxOn f (dark hΩ K b) z) (hd : fderiv ℝ f z ≠ 0) :
    TangentTest (flat Ω) f z := by
  let W := J b ×ˢ ((flat Ω).D \ K)
  let D := domain hΩ.admissible b ((flat Ω).D \ K)
  have hg : RelOpen (wallBase (flat Ω) b) ∅ := ⟨∅,isOpen_empty,by simp⟩
  have hp := slab_pair hΩ.admissible (open_outer Ω hK b) hg
  have hi : z.2 ∉ frontier (flat Ω).D :=
    fun h ↦ h.2 (interior_maximal subset_closure hΩ.2.1 (hk (dark_sub hΩ hK b hz).2))
  by_contra hn
  obtain ⟨C⟩ := contact (a := f) hp ht (hf.contDiffAt.of_le (by simp)) hm hd
    (fun h ↦ False.elim (hi h.1.2.2)) hn
  obtain ⟨χ,⟨R⟩⟩ := wallControl hΩ.admissible C hg (fun h ↦ False.elim (hi h))
  obtain ⟨P⟩ := edgeWeight C χ R.supp D.reached_open.isClosed_compl
  have hg' := D.compact P.compact (show P.A ⊆ D.reached by simpa [D,domain,dark] using P.sub)
  have hs := P.step (en := false) R hΩ.admissible (by linarith) MeasurableSet.empty W (fun _ ↦ rfl)
  exact hz ⟨P.target,P.target_open.mem_nhds P.target_mem,hs.apply hg'⟩

theorem dark_cone (hΩ : SmoothDomain Ω) (hK : IsCompact K) (hk : K ⊆ Ω) (hb : 0 < b)
    (hp : K ⊆ closedBall p b) (hz : z ∈ dark hΩ K b) : dist z.2 p ≤ |z.1| := by
  have hc : IsCompact (dark hΩ K b) := (isCompact_Icc.prod hK).of_isClosed_subset
    (domain hΩ.admissible b ((flat Ω).D \ K)).reached_open.isClosed_compl (dark_sub hΩ hK b)
  have h : dist z.2 p ^2 - 1 * z.1^2 ≤ max 0 (b^2 - 1*b^2) := by
    let f (q : ℝ) := dist z.2 p ^2 - q * z.1^2
    let g (q : ℝ) := max 0 (b^2-q*b^2)
    have hf : Continuous f := by unfold f; fun_prop
    have hg : Continuous g := by unfold g; fun_prop
    apply le_of_tendsto_of_tendsto (hf.continuousWithinAt (s := Iio 1) (x := 1)).tendsto
      (hg.continuousWithinAt (s := Iio 1) (x := 1)).tendsto
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)]
      with q hq hq'
    exact quad_max_face hc (dark_sub hΩ hK b) hp (dark_test hΩ hK hk hb)
      (le_of_lt hq') hq hz
  simp at h
  exact le_of_sq_le_sq (by rw [sq_abs]; linarith) (abs_nonneg _)

end Endpoint

end RobustWave
