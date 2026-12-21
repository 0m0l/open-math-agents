import OMAStatements.S_mo_94521
import Mathlib
open OMA.S_mo_94521
namespace Solution94521
noncomputable section
@[simp] lemma zr : (0 : H).re = 0 := rfl
@[simp] lemma zi : (0 : H).imI = 0 := rfl
@[simp] lemma zj : (0 : H).imJ = 0 := rfl
@[simp] lemma zk : (0 : H).imK = 0 := rfl
def P : Submodule ℝ V where
  carrier := {x | x.2 = 0 ∧ x.1.imJ = 0 ∧ x.1.imK = 0}
  zero_mem' := ⟨rfl,rfl,rfl⟩
  add_mem' := by
    rintro x y ⟨hx,hj,hk⟩ ⟨hy,gj,gk⟩
    change x.2 + y.2 = 0 ∧ x.1.imJ + y.1.imJ = 0 ∧ x.1.imK + y.1.imK = 0
    simp_all
  smul_mem' := by
    rintro r x ⟨hx,hj,hk⟩
    change r • x.2 = 0 ∧ r * x.1.imJ = 0 ∧ r * x.1.imK = 0
    simp_all
def L : Submodule ℝ V where
  carrier := {x | x.2 = 0}
  zero_mem' := rfl
  add_mem' := by intro x y hx hy; change x.2 + y.2 = 0; rw [hx,hy,add_zero]
  smul_mem' := by intro r x hx; change r • x.2 = 0; rw [hx,smul_zero]
lemma sp : stable I P := by
  rintro x ⟨hx,hj,hk⟩
  change (I*x.2 = 0) ∧ (I*x.1).imJ = 0 ∧ (I*x.1).imK = 0
  constructor
  · simp [hx]
  · dsimp only [I, HMul.hMul, Mul.mul]
    simp [Quaternion.instRing._aux_11, hj, hk]
lemma tp : total P := by
  refine ⟨I, ?_, sp, ?_⟩
  · norm_num [unitImag,I,dot]
  · intro b hb hab x hx y hy
    rcases hx with ⟨hx,hj,hk⟩
    rcases hy with ⟨hy,gj,gk⟩
    have bi : b.imI = 0 := by simpa [dot,I] using hab
    simp only [metric, act, hx, hy, mul_zero]
    change dot (Quaternion.instRing._aux_11 b x.1) y.1 + dot 0 0 = 0
    simp [dot, Quaternion.instRing._aux_11, hj, hk, gj, gk, hb, bi]
lemma sl : stable I L := by
  intro x hx
  change I*x.2 = 0
  change x.2 = 0 at hx
  simp [hx]
lemma nl : ¬ total L := by
  rintro ⟨a,ha,hs,ht⟩
  have hb : ∀ b : H, b.re = 0 → dot a b = 0 → dot b b = 0 := by
    intro b hr hd
    have h := ht b hr hd (1,0) rfl (b,0) rfl
    simpa [metric,act,dot] using h
  have h1 := hb (⟨0,-a.imJ,a.imI,0⟩ : H) rfl (by simp [dot]; ring)
  have h2 := hb (⟨0,-a.imK,0,a.imI⟩ : H) rfl (by simp [dot]; ring)
  simp only [dot] at h1 h2
  have ai : a.imI = 0 := by nlinarith [sq_nonneg a.imI, sq_nonneg a.imJ]
  have aj : a.imJ = 0 := by nlinarith [sq_nonneg a.imJ]
  have ak : a.imK = 0 := by nlinarith [sq_nonneg a.imK]
  rcases ha with ⟨har,han⟩
  simp [dot,har,ai,aj,ak] at han
end
end Solution94521
theorem OMA.solution : type_of% @OMA.S_mo_94521.main := by
  exact ⟨Solution94521.P, Solution94521.L, fun _ => Iff.rfl,
    fun _ => Iff.rfl, Solution94521.sp, Solution94521.tp,
    Solution94521.sl, Solution94521.nl⟩
