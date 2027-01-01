module

public import Solution.LockedPhase

/-! Operator norm error for pre-differentiated waves, and the exact cancellation that extracts the normal jump. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays.Measurement

open Metric
open scoped NNReal
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
open Layer Select Lorentz.Repair
open Waves (Slot)
variable {n d : ℕ} {u v w : Site d → Site d} {f g a b : Site d → ℝ} {x y z : Site d}
  {l h r s : ℝ} {i j : Slot n}
local notation "slot" => Lorentz.Repair.entry
open Packet (word word_cons word_nil)
variable {m : ℕ} {w₀ : List (Site d)} {w₁ : List (Field d)}
open Waves Real
variable {ι : Type*} {μ : Filter ι} {D : ι → Beam d} {Z : ι → Site d}
    {T : Tube d} {F : Op d} {P : Mark d}
variable (A : Frame d n) (E : Vec n →ₗᵢ[ℝ] Vec d)
  (T₀ : Tube d) (b₀ : Bool) (p : Site d) (c : ℝ) (B : Beam d) (w' : List (Field d))


variable {A E T₀ b₀ p c B w'} {P₀ : ι → Site d}

theorem Fast.err (H : Fast μ D Z T) (hw : Regular w')
    (hh : ∀ᶠ i in μ, Locked A E T b₀ (P₀ i) (D i) w' (Z i)) (c : ℝ) :
    Tendsto (fun i ↦ errJet A E T b₀ (P₀ i) c (D i) w' (Z i)) μ (𝓝 0) := by
  apply jet_limit
  · exact (H.actions hw).congr' (hh.mono fun _ h ↦ (h.value c).symm)
  · intro j
    have hl := tendsto_const_nhds (x:=c) |>.mul
      (H.actions (regular_cons.mpr ⟨A.smooth j,hw⟩))
    rw [mul_zero] at hl
    exact hl.congr' (hh.mono fun _ h ↦ (h.grad c j).symm)
  intro j k
  have hl := tendsto_const_nhds (x:=c^2) |>.mul
    (H.actions (regular_cons.mpr ⟨A.smooth k,regular_cons.mpr ⟨A.smooth j,hw⟩⟩))
  rw [mul_zero] at hl
  exact hl.congr' (hh.mono fun _ h ↦ (h.bend c j k).symm)

theorem jsmul_zero (n : ℕ) (c : ℝ) : c • (0 : Select.Jet n) = 0 := by module
theorem jsmul_sub (c : ℝ) (x y : Select.Jet n) : c • (x-y) = c • x - c • y := by module
theorem jsub_smul (a b : ℝ) (x : Select.Jet n) : (a-b) • x = a • x - b • x := by module

theorem Fast.scaled (H : Fast μ D Z T)
    (hh : ∀ᶠ i in μ, Locked A E T b₀ (P₀ i) (D i) [] (Z i)) (c : ℝ)
    {r : ℝ} (hr : r ≠ 0) (ht : Tendsto (fun i ↦ spread T (D i) (Z i)) μ (𝓝 r)) :
    Tendsto (fun i ↦ (D i).K^10 •
      (A.sample (c/(D i).freq) (spread T (D i) (Z i))⁻¹ ((D i).wave T) (Z i) -
        Screen.trim E (aim b₀ (c • P₀ i)))) μ (𝓝 0) := by
  have hu := (ht.inv₀ hr).smul (H.err (by simp [Regular]) hh c)
  rw [jsmul_zero] at hu
  apply hu.congr'
  filter_upwards [ht.eventually_ne hr] with i hi
  simp only [errJet,act_nil,List.length_nil,pow_zero,inv_one,gain,highest,List.map_nil,
    List.prod_nil,mul_one]
  rw [smul_comm,smul_sub,A.param,mul_one,inv_smul_smul₀ hi]

theorem Fast.reflected {S : Tube d} (H : Fast μ D Z T) (H' : Fast μ D Z S)
    (hu : Sm u) (hh : ∀ᶠ i in μ, Locked A E T b₀ (P₀ i) (D i) [u] (Z i))
    (hh' : ∀ᶠ i in μ, Locked A E S b₀ (P₀ i) (D i) [u] (Z i)) (c : ℝ)
    {J : ι → ℝ} (he : ∀ᶠ i in μ, gain T (D i) [u] (Z i) - gain S (D i) [u] (Z i) = J i)
    {r : ℝ} (hr : r ≠ 0) (ht : Tendsto J μ (𝓝 r)) :
    Tendsto (fun i ↦ (D i).K^10 • (A.sample (c/(D i).freq) ((J i)⁻¹ * (D i).freq⁻¹)
      (diff u ((D i).wave T - (D i).wave S)) (Z i) - Screen.trim E (aim b₀ (c • P₀ i))))
      μ (𝓝 0) := by
  have hd : Regular [u] := by simp [Regular,hu]
  have h₀ := (ht.inv₀ hr).smul ((H.err hd hh c).sub (H'.err hd hh' c))
  rw [sub_zero,jsmul_zero] at h₀
  apply h₀.congr'
  filter_upwards [he,ht.eventually_ne hr] with i hi hn
  let x := (D i).wave T
  let y := (D i).wave S
  have hx := diff_reg hu ((D i).wave_reg T)
  have hy := diff_reg hu ((D i).wave_reg S)
  have hs : A.sample (c / (D i).freq) (D i).freq⁻¹ (diff u (x-y)) (Z i) =
      A.sample (c / (D i).freq) (D i).freq⁻¹ (diff u x) (Z i) -
      A.sample (c / (D i).freq) (D i).freq⁻¹ (diff u y) (Z i) := by
    rw [diff_sub _ ((D i).wave_reg T) ((D i).wave_reg S),sub_eq_add_neg,
      ←neg_one_smul ℝ (diff u y),A.add hx (show Sm ((-1:ℝ) • diff u y) from contDiff_const.smul hy),
      A.scale hy,jneg_smul,sub_eq_add_neg]
  simp only [errJet,List.length_cons,List.length_nil,zero_add,pow_one,act_head,act_nil]
  rw [←jsmul_sub,sub_sub_sub_comm,←jsub_smul,hi,smul_comm,smul_sub,inv_smul_smul₀ hn,
    ←hs,A.param]

end Rays.Measurement

end RobustWave
