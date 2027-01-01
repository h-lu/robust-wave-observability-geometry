module

public import Solution.NeighborhoodRows

/-! Uniform finite local controllability on a wall patch and its positive-depth side. -/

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
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {F : H → Vec (d+1) → ℝ} {A : Set H} {O : Set (Vec (d+1))}


def initPair {H : Type*} [Zero H] {k : ℕ} (Y : Fin k → H × Bool) (i : Fin k) :=
  separate (Y i).1 (Y i).2

def tasks (B : Body (d+1) X) (p : X) (O : Set V) (F : H → V → ℝ) (h : H × H) :=
  Qualified B p O (F h.1) ∧ Qualified B p O (F h.2)

theorem local_control (hF : Vary 9 F) (hz : F 0 = 0)
    (ht : Independent P J L (fun a : A ↦ F a)) (W : Face B p r P L J) (hO : O ∈ 𝓝 x) :
    ∃ k, ∃ Y : Fin k → H × Bool, (∀ i, (Y i).1 ∈ A) ∧
      ∃ K : ℝ, 0 < K ∧ ∀ᶠ z in 𝓝 (initPair Y,x),
        Solves K (fun i ↦ faceReader P J L F (z.1 i,z.2)) ∧
          (R z.2 ≠ 0 → (∀ i, tasks B p O F (z.1 i)) →
            Solves (K * (|R z.2|^15)⁻¹) (fun i ↦ flatReader F (z.1 i,z.2))) := by
  obtain ⟨k,v,ha,hb⟩ := joint_columns ht.all ht.face
  let Y (i : Fin k) := ((v i).1.val,(v i).2)
  have he (i) : (F (initPair Y i).1,F (initPair Y i).2) =
      separate (F (v i).1.val) (v i).2 := by
    simp only [initPair,Y,separate]
    split <;> simp [hz]
  have hu : Covers (fun i ↦ reader P J L F (initPair Y i,x)) := by
    apply ha.larger
    intro i
    refine ⟨i,?_⟩
    rw [reader,show F (initPair Y i).1 = _ from congrArg Prod.fst (he i),
      show F (initPair Y i).2 = _ from congrArg Prod.snd (he i)]
    rfl
  have hv : Covers (fun i ↦ faceReader P J L F (initPair Y i,x)) := by
    apply hb.larger
    intro i
    refine ⟨i,?_⟩
    rw [faceReader,show F (initPair Y i).1 = _ from congrArg Prod.fst (he i),
      show F (initPair Y i).2 = _ from congrArg Prod.snd (he i)]
    rfl
  obtain ⟨C,hC,hc⟩ := stable_columns (hF.reader_cont P J L) (x:=x) (v:=initPair Y) hu
  obtain ⟨D,hD,hd⟩ := stable_columns (hF.faceReader_cont P J L) (x:=x) (v:=initPair Y) hv
  obtain ⟨K,hK,hk⟩ := transfer (ι:=Fin k) P L W.profile.reg x rfl
  refine ⟨k,Y,fun i ↦ (v i).1.property, D+C*K,by positivity,?_⟩
  filter_upwards [hc,hd,continuousAt_snd.eventually hk,continuousAt_snd.eventually
    (W.usable hO)] with z hc hd hk ho
  refine ⟨hd.mono (le_add_of_nonneg_right (by positivity)),fun hn hh ↦ ?_⟩
  let s i := stack P J (F (z.1 i).1) (F (z.1 i).2)
  have h₁ i := ho _ _ (hh i).1 (hh i).2
  have hr : (fun i ↦ flatReader F (z.1 i,z.2)) = (fun i ↦ raw R (s i) z.2) :=
    funext fun i ↦ (h₁ i).2.1.symm
  rw [hr]
  exact (hk hn (s:=s) hC.le (fun i ↦ (h₁ i).1) hc).mono
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD.le) (by positivity))

theorem wall_control [T2Space X] (hF : Vary 9 F) (hz : F 0 = 0)
    (ht : Rich B p x (fun a : A ↦ F a)) (W : Face B p r P L J)
    (hl : L.Free x) (hO : O ∈ 𝓝 x) :
    ∃ k, ∃ Y : Fin k → H × Bool, (∀ i, (Y i).1 ∈ A) ∧
      ∃ K : ℝ, 0 < K ∧ ∀ᶠ z in 𝓝 (initPair Y,x),
        Solves K (fun i ↦ faceReader P J L F (z.1 i,z.2)) ∧
          (R z.2 ≠ 0 → (∀ i, tasks B p O F (z.1 i)) →
            Solves (K * (|R z.2|^15)⁻¹) (fun i ↦ flatReader F (z.1 i,z.2))) :=
  local_control hF hz (ht.independent W hl) W hO

theorem interior_control [T2Space X] (hF : Vary 9 F) (hz : F 0 = 0)
    (ht : Rich B p x (fun a : A ↦ F a)) (hx : x ∈ (cₚ).target)
    (hq : (cₚ).symm x ∈ interior B.D) :
    ∃ k, ∃ Y : Fin k → H × Bool, (∀ i, (Y i).1 ∈ A) ∧
      ∃ K : ℝ, 0 < K ∧ ∀ᶠ z in 𝓝 (initPair Y,x),
        Solves K (fun i ↦ flatReader F (z.1 i,z.2)) := by
  obtain ⟨k,v,hv⟩ := finite_columns (ht.interior hx hq)
  let Y (i : Fin k) := ((v i).1.val,(v i).2)
  refine ⟨k,Y,fun i ↦ (v i).1.property,stable_columns hF.flatReader_cont ?_⟩
  apply hv.larger
  intro i
  refine ⟨i,?_⟩
  simp only [initPair,Y,separate,flatReader,Function.comp_apply,freeArray]
  split <;> simp [hz]

end Recovery

end RobustWave
