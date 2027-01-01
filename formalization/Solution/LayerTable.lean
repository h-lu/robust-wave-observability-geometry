module

public import Solution.LayerStep

/-! Eleven normalized real parameters and the slow variable. The relative change in radius is epsilon times parameter 10. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Layer.Table
local notation "Sm" => ContDiff ℝ ∞

abbrev Row := Fin 11 → ℝ
abbrev Base := Row × ℝ

def col (i : Fin 11) (x : Base) := x.1 i
def dir : Base := (0,1)
def rise (x : Base) := ramp x.2
def fall (x : Base) := 1-rise x
def pure : Set Base := (univ ×ˢ Ioi (3/4)) ∪ (univ ×ˢ Iio (1/4))

theorem scol (i : Fin 11) : Sm (col i) := by unfold col; fun_prop
theorem dcol (i : Fin 11) : δ dir (col i) = 0 := by
  let L := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 11 ↦ ℝ) i).comp
    (ContinuousLinearMap.fst ℝ Row ℝ)
  ext x
  change fderiv ℝ L x dir = 0
  rw [L.hasFDerivAt.fderiv]
  rfl

theorem srise : Sm rise := ramp_reg.comp contDiff_snd
theorem sfall : Sm fall := contDiff_const.sub srise

theorem ends : Ends fall rise pure := by
  refine ⟨sfall,srise,?_,_,_,isOpen_univ.prod isOpen_Ioi,isOpen_univ.prod isOpen_Iio,rfl,?_,?_⟩
  · ext y
    simp [fall]
  · intro y hy
    change 1 - ramp y.2 = 0
    exact sub_eq_zero.mpr (ramp_one.mpr (le_of_lt hy.2)).symm
  · intro y hy
    exact ramp_zero.mpr (le_of_lt hy.2)

theorem drise (x : Base) : δ dir rise x = deriv ramp x.2 := by
  have hd := (ramp_reg.differentiable (by simp) x.2).hasDerivAt
  change fderiv ℝ (ramp ∘ Prod.snd) x dir = _
  rw [(hd.comp_hasFDerivAt (f := Prod.snd) x hasFDerivAt_snd).fderiv]
  simp [dir]

def travel (x : Base) := col 10 x * x.2
def fraction (x : Base) := 1 + col 0 x * travel x
def radial (x : Base) := -(2 + col 0 x * travel x) * travel x / (safe (fraction x))^2

theorem stravel : Sm travel := (scol _).mul contDiff_snd
theorem sfrac : Sm fraction := contDiff_const.add ((scol _).mul stravel)
theorem sradial : Sm radial :=
  ((contDiff_const.add ((scol _).mul stravel)).neg.mul stravel).div
    ((safe_reg.comp sfrac).pow 2) (fun _ ↦ pow_ne_zero _ (safe_pos _).ne')

def family (L : Symbol) : Family Base where
  dir := dir
  L := L
  A := fall
  B := rise
  pure := pure
  ends := ends
  ε := col 0
  b := fun x ↦ col 1 x + col 0 x * col 2 x * rise x
  μ := col 3
  inv := col 4
  g₁ := fun x ↦ col 7 x + col 5 x * col 5 x * radial x
  m₁ := fun x ↦ col 8 x + col 5 x * col 6 x * radial x
  l₁ := fun x ↦ col 9 x + col 6 x * col 6 x * radial x
  se := scol _
  sb := (scol _).add (((scol _).mul (scol _)).mul srise)
  sμ := scol _
  si := scol _
  sg₁ := (scol _).add (((scol _).mul (scol _)).mul sradial)
  sm₁ := (scol _).add (((scol _).mul (scol _)).mul sradial)
  sl₁ := (scol _).add (((scol _).mul (scol _)).mul sradial)
  et := dcol _
  μt := dcol _

theorem cut (L : Symbol) : (family L).Cut := by
  constructor
  · intro x h₁ h₂
    have h : 0 < δ dir rise x := by
      rw [drise]
      exact ramp_strict h₂ (fun e ↦ h₁ (sub_eq_zero.mpr e.symm))
    have e : δ dir fall x + δ dir rise x = 0 := (family L).dsum x
    change δ dir fall x ≠ 0
    linarith
  · intro x h
    change x ∈ closure pure
    rw [pure,closure_union,closure_prod_eq,closure_prod_eq,closure_univ,closure_Ioi,closure_Iio]
    rcases h with h|h
    · exact Or.inl ⟨mem_univ _,ramp_one.mp (sub_eq_zero.mp h).symm⟩
    · exact Or.inr ⟨mem_univ _,ramp_zero.mp h⟩

end Layer.Table

end RobustWave
