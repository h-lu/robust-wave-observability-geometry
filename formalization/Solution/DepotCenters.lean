module

public import Solution.DepotScale

/-! Moving the center within its band preserves the comparison of face weights in both coordinate systems. -/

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

open Real Lorentz.Repair
local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
local notation:max "Reg" n:max => ContMDiff (Iₛ n) 𝓘(ℝ,ℝ) ∞
variable {b l a μ k σ : ℝ} {j : ℕ} {q : ℝ × X} {g : ℝ × X → ℝ}
  {E : Set (ℝ × X)} {o : X} {stat : Prop} {G : Front B b E o stat}
variable {ι : Type*} {R : Scale ι} {W : Weight R} {T : Track d X W}
  {D L M N : ι → ℝ} {c : Bool} {e : ℤ}
open Divide Optics Waves
open scoped Classical
open Select (ColumnIndex)
variable {r : X → ℝ} {A : MassLaw d X} {f : ℝ × X → ℝ}
  {z z₁ z₂ : Site d} {n m w : ℕ} {J₀ : ℝ} {p₀ : Fuel} {q₀ q₁ : ℝ × X}

namespace Depot
variable (U : Depot G r A) {D₀ : Mode d n} {j' : ℕ} {ν K τ : ℝ}


def atChart (q : ℝ × X) := coord (d:=d) U.C.p q
def fromChart (z : Site d) := decode U.C.p z

structure Center (J₀ : ℝ) (q : ℝ × X) : Prop where
  inner : q ∈ U.P.inner
  face : -U.f q = G.depth q
  side : 0 ≤ r q.2
  band : InBand J₀ (G.depth q)

def setup (p₀ : Fuel) (w : ℕ) (J₀ : ℝ) (q : ℝ × X) : Scene.Guide.Setup d :=
  ⟨U.atChart q,p₀.width w J₀,p₀.N⟩

def column (p₀ : Fuel) (w : ℕ) (J₀ : ℝ) (q : ℝ × X) (flag : Bool)
    (i : ColumnIndex d) := U.P.column flag i (U.setup p₀ w J₀ q) (U.freq J₀)

variable {U}
namespace Center
variable (h : U.Center J₀ q₀)
include h

theorem outer : q₀ ∈ U.P.outer := U.P.inner_outer h.inner

theorem height : U.C.H (U.atChart q₀).2 = r q₀.2 := U.P.factor_eq h.outer
theorem active : U.C.F (U.atChart q₀) = -G.depth q₀ := by
  rw [atChart,U.P.face_eq h.outer,←h.face,neg_neg]

theorem exposure (ht : U.Room p₀.μ) (hw : 4 ≤ w) :
    U.P.Exposure (U.setup p₀ w J₀ q₀) (U.freq J₀) := by
  have hj := h.band.2.1
  obtain ⟨hn,hm⟩ := ht.panel_le hw hj
  refine ⟨⟨div_pos h.band.pos U.pos,?_,?_⟩,?_,hn,hm⟩
  · rw [freq_inv]; exact (div_le_self U.pos.le hj).trans U.limit
  · change dist (coord U.C.p q₀) U.C.o ≤ _
    linarith [h.inner.2,U.P.radius]
  · change 0 ≤ U.C.H (U.atChart q₀).2
    rw [h.height]; exact h.side

theorem close (hq : q ∈ U.P.outer) (hd : dist (U.atChart q) (U.atChart q₀) ≤ (U.freq J₀)⁻¹) :
    J₀ * |G.depth q - G.depth q₀| ≤ 1/2 := by
  have hl := (U.lip q hq q₀ h.outer).trans
    (mul_le_mul_of_nonneg_left hd (zero_le_one.trans U.lip_pos))
  have hj := h.band.pos
  rw [freq_inv] at hl
  apply (mul_le_mul_of_nonneg_left hl hj.le).trans
  rw [show J₀*(U.L*(U.τ/J₀)) = U.L*U.τ by field_simp]
  exact U.narrow

theorem nearby (hq : q ∈ U.P.outer) (hd : dist (U.atChart q) (U.atChart q₀) ≤ (U.freq J₀)⁻¹) :
    0 < G.depth q ∧ J₀ ≤ 2*G.level q ∧ G.level q ≤ 4*J₀ :=
  h.band.comparable (h.close hq hd)

theorem near_mesh (ht : U.Room p₀.μ) (hw : 4 ≤ w)
    (hd : dist (U.atChart q) (U.atChart q₀) ≤ ((p₀.width w J₀)^U.P.n)⁻¹) :
    dist (U.atChart q) (U.atChart q₀) ≤ (p₀.width w J₀)⁻¹ ∧
    dist (U.atChart q) (U.atChart q₀) < (U.freq J₀)⁻¹/2 := by
  have hj := h.band.2.1
  have he := (p₀.scale_one hj).trans (p₀.scale_le_width hj (show 1 ≤ w by omega))
  have ha := hd.trans (inv_anti₀ (p₀.width_pos hj w) (le_self_pow₀ he
    (show U.P.n ≠ 0 by have := U.P.order; omega)))
  exact ⟨ha,ha.trans_lt (ht.wide_le hw hj).2⟩

theorem reverse (ht : U.Room p₀.μ) (hw : 4 ≤ w) (hq : q ∈ U.P.outer)
    (hd : dist (U.atChart q) (U.atChart q₀) ≤ ((p₀.width w J₀)^U.P.n)⁻¹) :
    G.side p₀.l q ≤ exp 1*G.side p₀.l q₀ := by
  obtain ⟨ha,hb⟩ := h.near_mesh ht hw hd
  have hc := h.close hq (by linarith [show 0 ≤ dist (U.atChart q) (U.atChart q₀) from dist_nonneg] :
    dist (U.atChart q) (U.atChart q₀) ≤ (U.freq J₀)⁻¹)
  apply compare_value
  apply h.band.score (.inl ⟨rfl,rfl⟩) hc p₀.lpos
  apply ht.score hw h.band.2.1
  exact (le_abs_self _).trans ((U.lip q hq q₀ h.outer).trans
    (mul_le_mul (le_max_right ..) ha dist_nonneg (zero_le_one.trans
      (U.lip_pos.trans (le_max_right ..)))))

end Center


end Depot

end Rays

end RobustWave
