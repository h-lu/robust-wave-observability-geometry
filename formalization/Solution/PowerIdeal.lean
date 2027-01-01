module

public import Solution.UniformRows

/-! A smooth multiple of the fifth power gives a compatible comparison germ for any two Cauchy components. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery

open Layer
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
variable {d : ℕ}
local notation "V" => Vec d
local notation "I" => Fin d
local notation "e" => @axis d
variable {f g r a b w : Vec d → ℝ} {x y z u v : Vec d}


variable {k : ℕ}

def Order (r : V → ℝ) (k : ℕ) (f : V → ℝ) : Prop := ∃ a, Sm a ∧ f = r^k * a

namespace Order

theorem down (hr : Sm r) (h : Order r (k+1) f) : Order r k f := by
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨_,times hr ha,by rw [pow_succ,mul_assoc]⟩

theorem left (h : Order r k f) (hg : Sm g) : Order r k (g*f) := by
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨_,times hg ha,by rw [mul_left_comm]⟩

theorem add (hf : Order r k f) (hg : Order r k g) : Order r k (f+g) := by
  obtain ⟨a,ha,rfl⟩ := hf
  obtain ⟨b,hb,rfl⟩ := hg
  exact ⟨_,plus ha hb,(mul_add ..).symm⟩

theorem sub (hf : Order r k f) (hg : Order r k g) : Order r k (f-g) := by
  obtain ⟨a,ha,rfl⟩ := hf
  obtain ⟨b,hb,rfl⟩ := hg
  exact ⟨_,less ha hb,(mul_sub ..).symm⟩

theorem sum {α : Type*} {s : Finset α} {F : α → V → ℝ}
    (h : ∀ i, Order r k (F i)) : Order r k (∑ i ∈ s, F i) := by
  unfold Order at h
  choose a ha he using h
  exact ⟨_,total (s:=s) ha,by simp only [he,Finset.mul_sum]⟩

theorem dir (hr : Sm r) (h : Order r (k+1) f) (v : V) : Order r k (δ v f) := by
  obtain ⟨a,ha,rfl⟩ := h
  have hd : δ v (r^(k+1)) = r^k * ((k+1:ℝ) • δ v r) := by
    ext x
    have he := ((hr.differentiable (by simp) x).hasFDerivAt.pow (k+1)).fderiv
    rw [δ,show r^(k+1) = fun y ↦ r y^(k+1) from rfl,he]
    simp [δ]
    ring
  rw [δ_mul (show Sm (r^(k+1)) from hr.pow _) ha,hd]
  exact add (down hr (k:=k) ⟨_,δ_reg ha _,rfl⟩) (left ⟨_,scale (δ_reg hr _) _,rfl⟩ ha)

theorem op (hr : Sm r) (h : Order r (k+2) f) (P : Model d) : Order r k (P.op f) :=
  sub (down hr (down hr h)) (add
    (sum fun i ↦ sum fun j ↦ left (dir hr (dir hr h (e j)) (e i)) (P.reg i j))
    (sum fun i ↦ left (down hr (dir hr h (e i))) (P.smooth i)))

theorem zero1 (hr : Sm r) (hx : r x = 0) (h : Order r 2 f) : Zero1 f x := by
  have he {g : V → ℝ} (hg : Order r 1 g) : g x = 0 := by
    obtain ⟨a,_,rfl⟩ := hg
    simp [hx]
  exact ⟨he (down hr h),fun v ↦ he (dir hr h v)⟩

theorem zero2 (hr : Sm r) (hx : r x = 0) (h : Order r 3 f) : Zero2 f x :=
  ⟨zero1 hr hx (down hr h),fun u v ↦ (zero1 hr hx (dir hr h v)).first u⟩
end Order

def initial (f g : V → ℝ) (x : V) : Initial d := ((standard d).long f x,(standard d).short g x)

theorem power_stack (P : Model d) (hr : Sm r) (hf : Sm f) (hg : Sm g) :
    ∃ s : Stack d, (∀ x, Proper P r x s) ∧ ∀ x, raw r s x = initial (r^5*f) (r^5*g) x := by
  have hp := Order.op hr (k:=3) (f:=r^5*f) ⟨f,hf,rfl⟩ P
  obtain ⟨b,hb,he⟩ := hp
  obtain ⟨c,hc,hi⟩ := Order.op hr (k:=1) (f:=r^3*b) ⟨b,hb,rfl⟩ P
  obtain ⟨v,hv,hv'⟩ := Order.op hr (k:=3) (f:=r^5*g) ⟨g,hg,rfl⟩ P
  have h (k : ℕ) (a : V → ℝ) : r*(r^k*a) = r^(k+1)*a := by rw [pow_succ',mul_assoc]
  refine ⟨((r^4*f,r^2*b,c),r^4*g,r^2*v),fun x ↦
    ⟨⟨times (hr.pow _) hf,times (hr.pow _) hb,?_⟩,⟨times (hr.pow _) hb,hc,?_⟩,
      ⟨times (hr.pow _) hg,times (hr.pow _) hv,?_⟩⟩,?_⟩
  · dsimp only; rw [h,h]; exact EventuallyEq.of_eq he.symm
  · dsimp only; rw [h]; apply EventuallyEq.of_eq; simpa using hi.symm
  · dsimp only; rw [h,h]; exact EventuallyEq.of_eq hv'.symm
  intro x
  simp only [raw,initial,h]

end Recovery

end RobustWave
