module

public import Solution.ConvexWeight

/-! From failure of the frozen tangent test at a noncritical maximum to a Carleman neighborhood with the appropriate wall sign. -/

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

variable [T2Space X] {F E₀ H : Set (ℝ × X)}

structure Contact (B : Body d X) (b : ℝ) (E₀ F : Set (ℝ × X)) (z : ℝ × X) where
  φ : ℝ × X → ℝ
  O : Set (ℝ × X)
  β : ℝ
  c : ℝ
  K : ℝ
  pos : Positive B O φ β c K
  openSet : IsOpen O
  mem : z ∈ O
  zero : φ z = 0
  time : ∀ x ∈ O, x.1 ∈ Ioo (-b) b
  gap : ∀ x ∈ O, x ∈ F → x ≠ z → φ x < 0
  sign : z ∈ E₀ → ∀ x ∈ O, x.2 ∈ frontier B.D → traceD B φ x < 0

omit [T2Space X] [IsManifold (Iₑ d) ∞ X] in
theorem Positive.mono {O U : Set (ℝ × X)} {c K : ℝ}
    (h : Positive B O φ β c K) (hh : U ⊆ O) : Positive B U φ β c K :=
  ⟨h.reg,h.cpos,h.nonneg,fun x hx ↦ h.coercive x (hh hx),fun x hx ↦ h.zeroth x (hh hx),
    fun x hx ↦ h.size x (hh hx),fun x hx ↦ h.error x (hh hx)⟩

theorem contact (D : PairData B b H E₀) (ht : z.1 ∈ Ioo (-b) b)
    (hf : ContDiffAt ℝ 2 (localField z.2 a) (coord (d := d) z.2 z))
    (hm : IsLocalMaxOn a F z)
    (hne : fderiv ℝ (localField z.2 a) (coord (d := d) z.2 z) ≠ 0)
    (ho : z ∈ E₀ → Inward B a z) (hn : ¬ TangentTest B a z) :
    Nonempty (Contact B b E₀ F z) := by
  obtain ⟨S,h0,hjet,hs⟩ := D.violation ht hf hm ho hn
  obtain ⟨χ,hχ⟩ := bump_at (d := d) hs
  let g := fun x ↦ χ x * S x
  have hg : Reg d g := bump_cut χ fun x hx ↦ (hχ x hx).1
  have he : S =ᶠ[𝓝 z] g := by
    filter_upwards [χ.eventuallyEq_one] with x hx
    change χ x = 1 at hx
    simp [g,hx]
  have hg0 : g z = 0 := he.eq_of_nhds.symm.trans h0
  have hgl := hs.self_of_nhds.2.2.1.congr he
  obtain ⟨φ,O,β,c,K,hO,hP,hφ,hl,hI⟩ := weight D.body hg hg0 hgl
    ((localField_germ (d := d) he).fderiv_eq.symm.trans_ne (hjet hne))
  have hwall : ∀ᶠ x in 𝓝 z, z ∈ E₀ → x.2 ∈ frontier B.D → traceD B φ x < 0 := by
    by_cases hz : z ∈ E₀
    · have hi : OutNegative B φ z.1 z.2 := hI ((hs.self_of_nhds.2.2.2.1 hz).congr he)
      filter_upwards [hi.near D.body (D.wall z hz) (smooth_preferred (hP.reg z))] with x hx
      exact fun _ hw ↦ D.body.inward_slice hw (hP.reg x) (hx hw)
    exact Eventually.of_forall fun x h ↦ False.elim (hz h)
  obtain ⟨U,hU,hUo,hz⟩ := mem_nhds_iff.mp (inter_mem hO (hs.and (he.and hwall)))
  have hS (x) (hx : x ∈ U) := (hU hx).2
  exact ⟨φ,U,β,c,K,hP.mono (hU.trans inter_subset_left),hUo,hz,hφ,
    fun x hx ↦ (hS x hx).1.2.1,fun x hx hx' hne ↦ hl x
      ((hS x hx).2.1.symm.trans_lt ((hS x hx).1.2.2.2.2 hx' hne)),
    fun h x hx ↦ (hS x hx).2.2 h⟩
end Lorentz

end RobustWave
