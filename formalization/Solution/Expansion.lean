module

public import Solution.EndModes

/-! Iteration of the homological equation with a smooth remainder and exact matching on the pure regions. This formulation collects the entire higher-order residual after each step. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Layer
variable {E : Type*} {A B : E → ℝ} {p q r s : ℤ}

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b : E → ℝ} {u v : E} {f g : Field E} {K : Set E}
local notation "Sm" => ContDiff ℝ ∞

theorem δ_pow_zero (ha : Sm a) (he : δ v a = 0) (m : ℕ) : δ v (a^m) = 0 := by
  induction m with
  | zero => rw [pow_zero]; exact δ_const 1 _
  | succ m ih =>
    rw [pow_succ,δ_mul (a := a^m) (ha.pow _) ha,he,ih,mul_zero,mul_zero,add_zero]

theorem series_power {k : ℤ} (hf : Series K k f) (ha : Sm a) (m : ℕ) :
    Series K k ((lift a)^m*f) :=
  hf.scale (a := a^m) (ha.pow m)

theorem Series.lead (hA : Sm A) (hB : Sm B) : Series ∅ 1 (lead A B) :=
  .add (.term _ _ (by unfold Tag; decide) hA (eqOn_empty _ _))
    (.term _ _ (by unfold Tag; decide) hB (eqOn_empty _ _))

variable {ε : E → ℝ}

structure Expansion (L : Symbol) (R : Perturbation E) (A B ε : E → ℝ) (K : Set E)
    (m : ℕ) where
  u : Field E
  v : Field E
  f : Field E
  wave : Series K 1 u
  potential : Series ∅ 0 v
  forcing : Series K 1 f
  identity :
    let h := lead A B + lift ε * u
    L.op h + lift ε * R.op h - lift ε * v * h = lift ε ^ (m+1) * f

namespace Expansion
variable {L : Symbol} {R : Perturbation E} {m : ℕ}

def field (H : Expansion L R A B ε K m) := lead A B + lift ε*H.u

theorem field_series (H : Expansion L R A B ε K m)
    (h : Ends A B K) (he : Sm ε) : Series ∅ 1 H.field :=
  (Series.lead h.left h.right).add ((H.wave.mono (empty_subset K)).scale he)

theorem field_end (H : Expansion L R A B ε K m) {z : Point E} (hz : z.1 ∈ K) :
    H.field z = lead A B z := by
  simp [field,H.wave.zero_on hz]

theorem initial (L : Symbol) (R : Perturbation E) (h : Ends A B K) (ε : E → ℝ) :
    Nonempty (Expansion L R A B ε K 0) := by
  obtain ⟨v,f,hv,hf,he⟩ := h.initial R
  exact ⟨⟨0,v,f,Series.zero _ _,hv,hf,by
    dsimp only
    rw [mul_zero,add_zero,L.op_lead h.left h.right,he]
    ring⟩⟩

theorem next_order (H : Expansion L R A B ε K m) (h : Ends A B K)
    (he : Sm ε) (hz : δ R.dir ε = 0) :
    Nonempty (Expansion L R A B ε K (m+1)) := by
  obtain ⟨g,w,hg,hw,hi⟩ := L.homological h.left h.right h.sum H.forcing
  let v := H.v + lift ε ^ m * w
  have hu := H.wave.add (series_power hg he m)
  have hv : Series ∅ 0 v := H.potential.add (series_power (hw.mono (empty_subset K)) he m)
  have hf := ((R.series hg h.isOpen).sub (hv.odd_mul hg)).sub
    ((hw.mono (empty_subset K)).odd_mul H.wave)
  refine ⟨⟨_,v,_,hu,hv,hf,?_⟩⟩
  have hreg := (H.field_series h he).reg
  have ht : lead A B + lift ε*(H.u+lift ε^m*g) = H.field+lift (ε^(m+1))*g := by
    rw [show lift (ε^(m+1)) = lift ε ^ (m+1) from rfl,field]; ring
  have hk : Sm (lift (ε^(m+1))*g) := (series_power hg he (m+1)).reg
  dsimp only
  rw [ht,L.op_add hreg hk,R.op_add hreg hk,L.op_scale (a := ε^(m+1)) (he.pow _) hg.reg,
    R.op_scale (a := ε^(m+1)) (he.pow _) hg.reg (δ_pow_zero he hz _)]
  have hh : L.op H.field + lift ε * R.op H.field - lift ε * H.v * H.field =
      lift ε^(m+1) * H.f := H.identity
  rw [eq_sub_of_add_eq hi,show lift (ε^(m+1)) = lift ε ^ (m+1) from rfl]
  unfold v
  unfold field at hh ⊢
  linear_combination hh

theorem exists_order (L : Symbol) (R : Perturbation E) (h : Ends A B K)
    (he : Sm ε) (hz : δ R.dir ε = 0) (m : ℕ) : Nonempty (Expansion L R A B ε K m) := by
  induction m with
  | zero => exact initial L R h _
  | succ m ih => exact ih.some.next_order h he hz

end Expansion

end Layer

end RobustWave
