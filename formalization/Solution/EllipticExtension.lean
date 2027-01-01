module

public import Solution.CompactElliptic

/-! A globally Lipschitz coefficient field agreeing with the given elliptic form near each compact set. The coefficient field stays uniformly elliptic on the whole half-space. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

open scoped Matrix NNReal
open TauCeti.PDE
variable {d : ℕ} {S U : Set (Vec d)}
  {a : Vec d → Matrix (Fin d) (Fin d) ℝ}
local notation "V" => Vec d

theorem near_const_lipschitz {g : V → ℝ} {c : ℝ} {K : Set V} (hc : IsCompact K)
    (h : ContDiff ℝ ∞ g) (hz : ∀ x ∉ K, g x = c) :
    ∃ C : ℝ≥0, LipschitzWith C g := by
  have hs : HasCompactSupport (fun x ↦ g x - c) :=
    HasCompactSupport.intro hc fun x hx ↦ sub_eq_zero.mpr (hz x hx)
  obtain ⟨C,hC⟩ := (h.sub (contDiff_const (c := c))).lipschitzWith_of_hasCompactSupport hs (by simp)
  refine ⟨C,LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  simpa using hC.dist_le_mul x y

set_option synthInstance.maxHeartbeats 120000 in
theorem elliptic_extend (hc : IsCompact S) (ho : IsOpen U) (hs : S ⊆ U)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) U)
    (hp : ∀ x ∈ U, ∀ ξ : V, ξ ≠ 0 → 0 < matrixBilinearForm (a x) ξ ξ) :
    ∃ (b : V → Matrix (Fin d) (Fin d) ℝ) (l L : ℝ) (K : ℝ≥0),
      UniformlyEllipticOn univ b l L ∧ LipschitzWith K (fun x ↦ matrixBilinearForm (b x)) ∧
      (∀ x ∈ S, b =ᶠ[𝓝 x] a) ∧ ∀ i j, ContDiff ℝ ∞ (fun x ↦ b x i j) := by
  obtain ⟨χ,hχ,hr,h1,hcχ,hU⟩ := hc.exists_contDiff_cutoff_eventuallyEq_one ho hs
  have c := (locallyLipschitzOn_matrixBilinearForm_of_contDiffOn ho
    (fun i j ↦ (ha i j).of_le (by simp))).continuousOn
  obtain ⟨l,L,hl,hL,hA⟩ := elliptic_compact hcχ (c.mono hU) (fun _ hx ↦ hp _ (hU hx))
  let b := fun x ↦ χ x • a x + (1-χ x) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hz (x) (hx : x ∉ tsupport χ) : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
  have hb (x) (hx : x ∉ tsupport χ) : b x = 1 := by simp [b,hz x hx]
  have hcd (i j) : ContDiff ℝ ∞ (fun x ↦ b x i j) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ tsupport χ
    · have H := (ha i j).contDiffAt (ho.mem_nhds (hU hx))
      simp only [b,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
      exact (hχ.contDiffAt.mul H).add ((contDiffAt_const.sub hχ.contDiffAt).mul contDiffAt_const)
    · refine (contDiffAt_const (c := (1 : Matrix (Fin d) (Fin d) ℝ) i j)).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with y hy
      rw [hb y hy]
  obtain ⟨K,hK⟩ := matrix_lipschitz (a := b) (fun i j ↦ near_const_lipschitz hcχ
    (hcd i j) (c := (1 : Matrix (Fin d) (Fin d) ℝ) i j) (fun x hx ↦ by rw [hb x hx]))
  refine ⟨b,l,L,K,hA.smul_add_one_sub_smul
    (uniformlyEllipticOn_const_one _ hA.pos hl hL) (fun x ↦ hr (mem_range_self x)) hz,
    hK,fun x hx ↦ ?_,hcd⟩
  filter_upwards [h1 x hx] with y hy
  simp [b,hy]

end RobustWave
