module

public import Solution.NoteSum
public import Solution.PatchReading

/-! Both kinds of readings for a stationary family use a common space of coefficients. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery.Compass.Plan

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
open Lorentz.Repair Real Select
open scoped Classical
local notation "Iₛ" => ModelWithCorners.prod Iᵣ Iₘ
local notation "Reg" => ContMDiff Iₛ Iᵣ ∞
variable {p₀ : Fuel} {b₀ η s t : ℝ} {L : ChartBlock B r}
  {C : Pencil (d+1)} {φ : X → ℝ} {O I : Set X} {q₀ q₁ : ℝ × X}
variable {P₀ : Plan B r}
open Measurement Waves
variable {n j m : ℕ} {M : Mode (d+1) n} {D₀ : P₀.Collection p₀}
  {A : Compass B r} {v₀ : ℕ → ℝ}
local notation "cₐ" => chartAt (Vec (d+1)) A.p
local notation "cₗ" => chartAt (Vec (d+1)) L.guide.p


section
variable (A : Compass B r)

def frame : {n : ℕ} → Mode (d+1) n → Frame (d+1) n
  | _, .wall => A.U.face
  | _, .bulk => A.U.full

def axes : {n : ℕ} → Mode (d+1) n → Vec n →ₗᵢ[ℝ] V
  | _, .wall => A.U.axis.axes
  | _, .bulk => idSpace (d+1)

def up : {n : ℕ} → Mode (d+1) n → Site n → Site (d+1)
  | _, .wall => Prod.map id A.up
  | _, .bulk => id

def down : {n : ℕ} → Mode (d+1) n → Site (d+1) → Site n
  | _, .wall => Prod.map id A.down
  | _, .bulk => id

omit [IsManifold Iₘ ∞ X] in
theorem up_reg (M : Mode (d+1) n) : Sm (up A M) := by
  cases M
  · exact contDiff_fst.prodMk (A.reg_up.comp contDiff_snd)
  exact contDiff_id

omit [IsManifold Iₘ ∞ X] in
theorem down_reg (M : Mode (d+1) n) : Sm (down A M) := by
  cases M
  · exact contDiff_fst.prodMk (A.reg_down.comp contDiff_snd)
  exact contDiff_id

end

variable (L M)

def place (z : ℝ × X) := down L.guide M (coord L.guide.p z)

def read (p : Fuel) (h w : ℝ × X → ℝ) (z : Site (d+1)) :=
  (frame L.guide M).sample (length p) (localField L.guide.p h⁻¹ z)
    (localField L.guide.p (M.field r w)) z

def data (D₀ : P₀.Collection p₀) (v : ℕ → ℝ) :=
  read L M p₀ (P₀.weight p₀) (D₀.field v) ∘ up L.guide M

def measure (p : Fuel) (a : ℝ) (w : ℝ × X → ℝ) (z : ℝ × X) :=
  (frame L.guide M).sample (length p) a
    (localField L.guide.p (M.field r w)) (coord L.guide.p z)

def atom (Z : P₀.Note p₀) (z : ℝ × X) :=
  measure L M p₀ (P₀.ratio p₀ Z.a z) Z.f z

def Eligible (P₀ : Plan B r) (s : ℝ) (j : ℕ) (p : Fuel) (z : ℝ × X) :=
  z.1 ∈ J s ∧ P₀.Includes L z ∧ (M.flag → r z.2 = 0) ∧ (¬M.flag → 1 ≤ p.μ^j*r z.2)

variable {L M}
omit [IsManifold Iₘ ∞ X] in
theorem factor_eq (hq : q ∈ L.K) : L.guide.R ((cₗ) q) = r q :=
  (L.valid hq).2.atPoint.profile.eval.trans (congrArg r ((cₗ).left_inv (L.valid hq).1))

omit [IsManifold Iₘ ∞ X] in
theorem Eligible.returns (h : Eligible L M P₀ s j p₀ q₀) :
    up L.guide M (place L M q₀) = coord L.guide.p q₀ := by
  cases M
  · exact Prod.ext rfl ((L.valid h.2.1.2.1).2.atPoint.level
      ((factor_eq h.2.1.2.1).trans (h.2.2.1 rfl)))
  rfl

omit [IsManifold Iₘ ∞ X] in
theorem Eligible.data_eq (h : Eligible L M P₀ s j p₀ q₀) (D₀ : P₀.Collection p₀) (u : ℕ → ℝ) :
    data L M D₀ u (place L M q₀) =
      measure L M p₀ (P₀.weight p₀ q₀)⁻¹ (D₀.field u) q₀ := by
  rw [data,Function.comp_apply,h.returns,read]
  rw [show localField L.guide.p (P₀.weight p₀)⁻¹ (coord L.guide.p q₀) =
    (P₀.weight p₀ q₀)⁻¹ from congrArg (P₀.weight p₀)⁻¹ (decode_coord (L.valid h.2.1.2.1).1)]
  rfl

end Recovery.Compass.Plan

end RobustWave
