module

public import Solution.ReadingFace

/-! Coupling a finitely differentiable representative with smooth physical data under each row operation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery

open Layer Rays Rays.Divide
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec (d+1)) X]
  [MeasurableSpace X] {B : Body (d+1) X} [IsManifold 𝓘(ℝ,Vec (d+1)) ∞ X]
  {hB : Admissible B} {p q : X}
local notation "V" => Vec (d+1)
local notation "Iₘ" => 𝓘(ℝ,V)
local notation "Nice" => ContMDiff Iₘ Iᵣ ∞
local notation "cₚ" => chartAt (Vec (d+1)) p
variable {f g u v R : Vec (d+1) → ℝ} {x y z : Vec (d+1)} {a b r : X → ℝ}
  {P : Model (d+1)} {k : ℕ}


variable {L : Directions (d+1) d} {J : Straight R x}

structure Coupled (B : Body (d+1) X) (p : X) (x : V) (k : ℕ) (f : V → ℝ) (a : X → ℝ) :
    Prop where
  reg : ContDiff ℝ k f
  nice : Nice a
  germ : Agrees B p x f (view p a)

omit [IsManifold Iₘ ∞ X] [MeasurableSpace X] in
theorem varying (hf : ContDiff ℝ k f) : Vary k (fun _ : ℝ ↦ f) :=
  hf.comp contDiff_snd

namespace Coupled

omit [IsManifold Iₘ ∞ X] in
theorem lower (h : Coupled B p x k f a) {l : ℕ} (hl : l ≤ k) :
    Coupled B p x l f a := ⟨h.reg.of_le (by exact_mod_cast hl),h.nice,h.germ⟩

omit [IsManifold Iₘ ∞ X] in
theorem sub (h : Coupled B p x k f a) (h' : Coupled B p x k g b) :
    Coupled B p x k (f-g) (a-b) :=
  ⟨h.reg.sub h'.reg,h.nice.sub h'.nice,h.germ.sub h'.germ⟩

omit [IsManifold Iₘ ∞ X] in
theorem turn (h : Coupled B p x k f a) (he : a = b) : Coupled B p x k f b := he ▸ h

theorem shift (h : Coupled B p x (k+2) f a) (W : Face B p r P L J) :
    Coupled B p x k (P.op f) (Compatible.op B a) :=
  ⟨((varying h.reg).act P).atParam 0,Compatible.smooth W.body h.nice,agrees_shift h.nice h.germ W.act⟩

theorem strip (h : Coupled B p x (k+1) f (r*a)) (W : Face B p r P L J) (ha : Nice a) :
    Coupled B p x k (J.divide f) a :=
  ⟨((varying h.reg).divide J).atParam 0,ha,W.divide h.germ ha (h.reg.of_le (by simp))⟩

theorem val (h : Coupled B p x k f a) (W : Face B p r P L J) :
    f x = a ((cₚ).symm x) := W.value h.germ h.nice h.reg.continuous

theorem trace (h : Coupled B p x k f a) (W : Face B p r P L J)
    (he : Same R x (view p a) g) : Same R x f g := by
  filter_upwards [W.same h.germ h.nice h.reg.continuous,he] with y hy ht hz
  exact (hy hz).trans (ht hz)

theorem long (h : Coupled B p x k f a) (W : Face B p r P L J) (hk : 2 ≤ k)
    (hg : Sm g) (he : Same R x (view p a) g) : L.long f x = L.long g x :=
  (h.trace W he).long W.tangent (h.reg.contDiffAt.of_le (by exact_mod_cast hk))
    (hg.contDiffAt.of_le (by simp))

theorem short (h : Coupled B p x k f a) (W : Face B p r P L J) (hk : 1 ≤ k)
    (hg : Sm g) (he : Same R x (view p a) g) : L.short f x = L.short g x :=
  (h.trace W he).short W.tangent (h.reg.contDiffAt.of_le (by exact_mod_cast hk))
    (hg.contDiffAt.of_le (by simp))

end Coupled

end Recovery

end RobustWave
