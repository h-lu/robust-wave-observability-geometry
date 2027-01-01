module

public import Solution.FrameNormalSquare
public import Solution.FrameLorentz

/-! Degeneracy on a full frame forces a one-sided degeneracy on its tangential part if the normal derivative is rapid. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays

open Metric
open scoped NNReal
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p : X} {x y u v w : Vec d} {s t : ℝ}

namespace Ortho
variable {n : ℕ} {ρ : Vec d → ℝ} {G : Vec d →L[ℝ] Vec d →L[ℝ] ℝ}
  {U : Fin n → Vec d} {V : Fin n → Vec d → Vec d}
open Layer Measurement Lorentz.Repair
open Select (form pairing)
variable (A : Basis B p x ρ) (E : Vec n →ₗᵢ[ℝ] Vec d)
variable {a b : ℝ × X → ℝ} {f g : Site d → ℝ} {z : Site d} {z₀ : ℝ × X}

variable {ι : Type*} {R : Scale ι} {W : Weight R} {T : Track d (Vec d) W}
  {e : ℤ} {c : Bool} {F : Family ι (Vec d)} {L H : ι → ℝ}


theorem Basis.squares (f : Site d → ℝ) :
    A.full.square f = A.face.square f + diff A.normal f * diff A.normal f :=
  funext fun z ↦ A.split _ _ z

theorem Basis.slope_mix (hh : SmAt (A.face.square f) z)
    (hn : SmAt (diff A.normal f) z) :
    A.full.mix f (A.full.square f) z =
      A.face.mix f (A.face.square f) z +
        diff A.normal f z * (2*A.face.mix f (diff A.normal f) z +
          diff A.normal (A.full.square f) z) := by
  change form _ _ = _
  rw [A.split]
  change A.face.mix f (A.full.square f) z + _ = _
  rw [A.squares,A.face.correction _ hh hn]
  ring

theorem Basis.slope_quad (hh : SmAt (A.face.square f) z)
    (hn : SmAt (diff A.normal f) z) :
    A.face.square (A.face.square f) z ≤ A.full.square (A.full.square f) z -
      2*diff A.normal f z*(A.face.mix (A.full.square f) (diff A.normal f) z +
        A.face.mix (A.face.square f) (diff A.normal f) z) := by
  have he := A.face.square_delta (A.squares f) hh hn
  rw [A.squares (A.full.square f),Pi.add_apply,Pi.mul_apply,he]
  nlinarith [sq_nonneg (diff A.normal (A.full.square f) z)]

theorem Basis.loss (hf : Jets T 1 false F)
    (hv : Grade W 1 true (T.get F))
    (hq : Grade W 2 true (T.get fun k ↦ A.full.square (F k)))
    (hs : Grade W 3 true (T.get fun k ↦ A.full.mix (F k) (A.full.square (F k))))
    (hz : Grade W 4 true (T.get fun k ↦ A.full.square (A.full.square (F k))))
    (hn : Grade W 1 true (T.get fun k ↦ diff A.normal (F k))) :
    A.face.Loss T F := by
  have h₁ : Jets T 1 false (fun k ↦ diff A.normal (F k)) := jets_diff (A.push_reg _) hf
  have h₂ : Jets T 2 false (fun k ↦ A.face.square (F k)) := A.face.mix_jets hf hf
  have h₃ : Jets T 2 false (fun k ↦ A.full.square (F k)) := A.full.mix_jets hf hf
  have h₄ : Jets T 2 false (fun k ↦ diff A.normal (A.full.square (F k))) :=
    jets_diff (A.push_reg _) h₃
  have hg := ((A.face.mix_jets hf h₁).smul 2).add h₄
  have he := (A.face.mix_jets h₃ h₁).add (A.face.mix_jets h₂ h₁)
  refine ⟨hv,?_,?_,?_⟩
  · apply (hq.sub (hn.mul hn)).congr
    filter_upwards with k
    simp only [Track.get,Pi.sub_apply,Pi.mul_apply,A.squares,Pi.add_apply,add_sub_cancel_right]
  · apply (hs.sub (hn.mul hg.value)).congr
    filter_upwards [h₂.reg,h₁.reg] with k hq' hn'
    exact sub_eq_of_eq_add (A.slope_mix (Packet.flat_local hq') (Packet.flat_local hn'))
  refine ⟨_,hz.sub ((hn.smul 2).mul he.value),?_⟩
  filter_upwards [h₂.reg,h₁.reg] with k hq' hn'
  exact A.slope_quad (Packet.flat_local hq') (Packet.flat_local hn')

end Ortho

end Rays

end RobustWave
