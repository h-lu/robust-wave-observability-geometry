module

public import Solution.ConeDrive

/-! Bounded linear synthesis of jets. All coefficients are real. The representation records the cost per column. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Select
open Metric Module Real
variable {d : ℕ} {I : Type*} {r s a b K L τ : ℝ}
open Layer Lorentz.Repair
local notation "Sm" => ContDiff ℝ ∞
variable {f g : Flat d → ℝ} {z x y p : Flat d} {u h : ℝ}
variable {A : (I → ℝ) →ₗ[ℝ] Jet d} {j k : Jet d} {M : ℝ}

def Makes (A : (I → ℝ) →ₗ[ℝ] Jet d) (K : ℝ) (j : Jet d) :=
  ∃ a : I → ℝ, A a = j ∧ ∀ i, |a i| ≤ K

theorem Makes.relax (ha : Makes A K j) (hK : K ≤ L) : Makes A L j := by
  obtain ⟨a,ha,h⟩ := ha
  exact ⟨a,ha,fun i ↦ (h i).trans hK⟩

theorem Makes.add (ha : Makes A K j) (hb : Makes A L k) : Makes A (K+L) (j+k) := by
  obtain ⟨a,rfl,ha⟩ := ha
  obtain ⟨b,rfl,hb⟩ := hb
  exact ⟨a+b,map_add A _ _,fun i ↦ (abs_add_le _ _).trans (add_le_add (ha i) (hb i))⟩

theorem Makes.smul (ha : Makes A K j) (c : ℝ) : Makes A (|c| *K) (c • j) := by
  obtain ⟨a,rfl,ha⟩ := ha
  refine ⟨c • a,map_smul A _ _,fun i ↦ ?_⟩
  rw [Pi.smul_apply,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (ha i) (abs_nonneg _)

theorem Makes.scale (ha : Makes A K j) (hK : 0 ≤ K) {c : ℝ} (hc : |c| ≤ L) :
    Makes A (L*K) (c • j) :=
  (ha.smul c).relax (mul_le_mul_of_nonneg_right hc hK)

theorem Makes.sub (ha : Makes A K j) (hb : Makes A L k) : Makes A (K+L) (j-k) := by
  simpa [sub_eq_add_neg,show (-1:ℝ) • k = -k from neg_one_smul ℝ k] using ha.add (hb.smul (-1))

theorem Makes.sum {α : Type*} {S : Finset α} {F : α → Jet d}
    (h : ∀ i ∈ S, Makes A K (F i)) : Makes A (S.card*K) (∑ i ∈ S, F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp,by simp⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm _ K]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun _ hi ↦ h _ (Finset.mem_insert_of_mem hi))

theorem jadd_smul (s t : ℝ) (j : Jet d) : (s+t) • j = s • j + t • j :=
  add_smul s t j
theorem jzero_smul (j : Jet d) : (0:ℝ) • j = 0 := zero_smul ℝ j
theorem jneg_smul (j : Jet d) : (-1:ℝ) • j = -j := neg_one_smul ℝ j

def synth [Fintype I] (P : I → Jet d) : (I → ℝ) →ₗ[ℝ] Jet d where
  toFun c := ∑ i, c i • P i
  map_add' c e := by simp [jadd_smul,Finset.sum_add_distrib]
  map_smul' x c := by simp [Finset.smul_sum,mul_smul]

theorem makes_one [Fintype I] (P : I → Jet d) (i : I) : Makes (synth P) 1 (P i) := by
  classical
  refine ⟨Pi.single i 1,?_,fun j ↦ ?_⟩
  · simp [synth,Pi.single_apply,ite_smul,jzero_smul]
  · by_cases hj : j = i <;> simp [hj]

def tensor (a b : Flat d) : Bend d := (cov a).smulRight b
theorem tensor_eval (a b x : Flat d) : tensor a b x = pairing a x • b := rfl

def valueJet (M : ℝ) : Jet d := ((1,0),M • tensor (1,0) (1,0))
def firstJet (p : Flat d) : Jet d := ((0,p),0)
def secondJet (H : Bend d) : Jet d := (0,H)

def cosine (p : Flat d) : Jet d := ((1,0),-tensor p p)
def sine (p : Flat d) : Jet d := firstJet p
def phase (freq l : ℝ) (e : Vec d) : Flat d := (-freq,l • e)

def mix (e : Vec d) : Bend d := tensor (1,0) (0,e) + tensor (0,e) (1,0)
def diagonal (e : Vec d) : Bend d := tensor (1,0) (1,0) + tensor (0,e) (0,e)

structure Waves (A : (I → ℝ) →ₗ[ℝ] Jet d) (K freq l : ℝ) (e : Vec d) : Prop where
  c : Makes A K (cosine (phase freq l e))
  s : Makes A K (sine (phase freq l e))

end Select

end RobustWave
