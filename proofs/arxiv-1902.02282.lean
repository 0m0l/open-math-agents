import OMAStatements.S_arxiv_1902_02282
import Mathlib

namespace OMA_H_S
open OMA.S_arxiv_1902_02282 OMA.S_arxiv_1902_02282.TestCalculus
variable (C : TestCalculus)

lemma comm (X Y : C.V) (f : C.F) :
    C.act (C.bracket X Y) f = C.act X (C.act Y f) - C.act Y (C.act X f) := by
  have h1 := C.metric_compat X Y (C.grad f)
  have h2 := C.metric_compat Y X (C.grad f)
  have h3 := C.hess_symm f X Y
  rw [C.ip_symm (C.cov X (C.grad f)), C.ip_symm (C.cov Y (C.grad f))] at h3
  simp only [act, bracket, map_sub, LinearMap.sub_apply]
  rw [h1, h2, h3]; ring

lemma ext0 (A : C.V) (h : ∀ f, C.act A f = 0) (W : C.V) : C.ip A W = 0 := by
  refine Submodule.span_induction (p := fun W _ => C.ip A W = 0) ?_ ?_ ?_ ?_ (C.span_grad W)
  · rintro _ ⟨f, rfl⟩; exact h f
  · simp
  · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
  · intro a x _ hx; rw [map_smul, hx, smul_zero]

lemma weak (X : C.V) (dX : C.F) (hd : ∀ h : C.F, C.int (h * dX) = - C.int (C.act X h)) (Y W : C.V) :
    C.bnablaExt X dX Y W = C.int (C.ip (C.cov X Y) W) := by
  have h1 := hd (C.ip Y W)
  unfold act at h1
  rw [C.metric_compat] at h1
  unfold bnablaExt
  rw [map_sub, map_neg, h1, map_add, C.ip_symm Y (C.cov X W)]
  ring

lemma divw (X : C.V) (h : C.F) : C.int (h * C.div X) = - C.int (C.act X h) := C.ibp h X

lemma bn (X Y W : C.V) : C.bnabla X Y W = C.int (C.ip (C.cov X Y) W) :=
  weak C X _ (divw C X) Y W

lemma dbr (h f : C.F) (X Y : C.V) :
    C.int (f * C.divBr h X Y) = - C.int (h * C.act (C.bracket X Y) f) := by
  have key : ∀ A B : C.V, C.int (C.ip (C.div (h • B) • A) (C.grad f)) = - C.int (h * C.act B (C.act A f)) := by
    intro A B
    have e : C.ip (C.div (h • B) • A) (C.grad f) = C.act A f * C.div (h • B) := by
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_comm]; rfl
    rw [e, divw]
    congr 2
    simp only [act, map_smul, LinearMap.smul_apply, smul_eq_mul]
  unfold divBr
  rw [C.ibp, map_sub, LinearMap.sub_apply, map_sub, key, key, comm, mul_sub, map_sub]
  ring

lemma dbr1 (X Y : C.V) (h : C.F) :
    C.int (h * C.divBr 1 X Y) = - C.int (C.act (C.bracket X Y) h) := by
  rw [dbr, one_mul]

lemma jac (X Y Z W : C.V) :
    C.ip (C.bracket (C.bracket X Y) Z) W + C.ip (C.bracket (C.bracket Y Z) X) W
      + C.ip (C.bracket (C.bracket Z X) Y) W = 0 := by
  have := ext0 C (C.bracket (C.bracket X Y) Z + C.bracket (C.bracket Y Z) X
      + C.bracket (C.bracket Z X) Y) (by
    intro f
    have add : ∀ A B : C.V, ∀ g, C.act (A + B) g = C.act A g + C.act B g := by
      intro A B g; simp [act]
    have sub : ∀ A : C.V, ∀ a b : C.F, C.act A (a - b) = C.act A a - C.act A b := by
      intro A a b; simp [act]
    simp only [add, comm, sub]
    ring) W
  simpa only [map_add, LinearMap.add_apply] using this

def r (X Y Z W : C.V) : C.F :=
  C.ip (C.cov X (C.cov Y Z) - C.cov Y (C.cov X Z) - C.cov (C.bracket X Y) Z) W

lemma Rr (X Y Z W : C.V) : C.R_up X Y Z W = C.int (r C X Y Z W) := by
  unfold R_up r
  rw [bn, bn, weak C _ _ (dbr1 C X Y)]
  simp only [map_sub, LinearMap.sub_apply]

lemma a1 (X Y Z W : C.V) : r C X Y Z W = - r C Y X Z W := by
  simp only [r, bracket, map_sub, LinearMap.sub_apply]; ring

lemma a2 (X Y Z W : C.V) : r C X Y Z W = - r C X Y W Z := by
  have h := comm C X Y (C.ip Z W)
  have m : ∀ A B D : C.V, C.act A (C.ip B D) = C.ip (C.cov A B) D + C.ip B (C.cov A D) :=
    fun A B D => C.metric_compat A B D
  have add : ∀ A : C.V, ∀ a b : C.F, C.act A (a + b) = C.act A a + C.act A b := by
    intro A a b; simp [act]
  simp only [m, add] at h
  unfold r
  rw [C.ip_symm (_ - _ - C.cov (C.bracket X Y) W) Z]
  simp only [map_sub, LinearMap.sub_apply]
  linear_combination -h

lemma bia (X Y Z W : C.V) : r C X Y Z W + r C Y Z X W + r C Z X Y W = 0 := by
  have h := jac C X Y Z W
  have e : ∀ A B : C.V, C.cov A B = C.cov B A + C.bracket A B := by
    intro A B; simp [bracket]
  have k : ∀ A B D : C.V, C.ip (C.cov D (C.bracket A B)) W
      = C.ip (C.cov (C.bracket A B) D) W - C.ip (C.bracket (C.bracket A B) D) W := by
    intro A B D
    rw [e (C.bracket A B) D, map_add, LinearMap.add_apply]; ring
  have s : ∀ A B D : C.V, C.ip (C.cov D (C.cov A B)) W - C.ip (C.cov D (C.cov B A)) W
      = C.ip (C.cov D (C.bracket A B)) W := by
    intro A B D
    simp only [bracket, map_sub, LinearMap.sub_apply]
  unfold r
  simp only [map_sub (C.ip), LinearMap.sub_apply]
  linear_combination s Y Z X + s Z X Y + s X Y Z + k Y Z X + k Z X Y + k X Y Z - h

lemma half (a : C.F) (h : a + a = 0) : a = 0 := by
  have : (2:ℝ) • a = 0 := by rw [two_smul]; exact h
  exact (smul_eq_zero.mp this).resolve_left two_ne_zero

lemma pair0 (X Y Z W : C.V) : r C Y Z X W = r C X W Y Z := by
  have a12 : ∀ A B D E : C.V, r C A B D E = r C B A E D := by
    intro A B D E; rw [a1, a2, neg_neg]
  refine sub_eq_zero.mp (half C _ ?_)
  linear_combination bia C X Y Z W - bia C Y Z W X - bia C Z W X Y + bia C W X Y Z
    - a1 C Z X Y W + a2 C Y Z W X + a2 C Z W Y X + a12 W Y Z X
    + a12 W X Z Y + a2 C X Z W Y - a1 C W X Y Z - a2 C X Y W Z

lemma pair (X Y Z W : C.V) : r C X Y Z W = r C Z W X Y := pair0 C Z X Y W

lemma s1 (f : C.F) (X Y Z W : C.V) : r C (f • X) Y Z W = f * r C X Y Z W := by
  have b : C.bracket (f • X) Y = f • C.bracket X Y - C.act Y f • X := by
    simp only [bracket, C.cov_smul_left, C.cov_smul_right, smul_sub, act]
    abel
  unfold r
  rw [b]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, C.cov_smul_left,
    C.cov_smul_right, map_add, LinearMap.add_apply, smul_eq_mul, act]
  ring

lemma sW (f : C.F) (X Y Z W : C.V) : r C X Y Z (f • W) = f * r C X Y Z W := by
  simp only [r, map_smul, smul_eq_mul]

lemma s2 (f : C.F) (X Y Z W : C.V) : r C X (f • Y) Z W = f * r C X Y Z W := by
  rw [a1, s1, a1 C Y]; ring

lemma s3 (f : C.F) (X Y Z W : C.V) : r C X Y (f • Z) W = f * r C X Y Z W := by
  rw [pair, s1, pair C Z]

end OMA_H_S

open OMA_H_S OMA.S_arxiv_1902_02282 OMA.S_arxiv_1902_02282.TestCalculus in
theorem OMA.solution : type_of% @OMA.S_arxiv_1902_02282.main := by
  intro C
  refine ⟨bn C, dbr C, ?_, ?_, ?_⟩
  · intro X dX Y f g hd
    have e : C.distrlieExt X dX Y (g • C.grad f) = C.int (g * C.act (C.bracket X Y) f) := by
      unfold distrlieExt
      rw [weak C X dX hd, bn, ← map_sub]
      congr 1
      simp only [map_smul, smul_eq_mul, act, bracket, map_sub, LinearMap.sub_apply]
      ring
    have prod : ∀ A : C.V, ∀ a b : C.F, C.act A (a * b) = a * C.act A b + b * C.act A a := by
      intro A a b; simp only [act, C.grad_mul, map_add, map_smul, smul_eq_mul]
    have h1 := hd (g * C.act Y f)
    have h2 := divw C Y (g * C.act X f)
    rw [prod, map_add] at h1 h2
    rw [e, comm, mul_sub, map_sub]
    simp only [map_add, map_sub, neg_mul, map_neg]
    rw [mul_comm (C.act X g), mul_comm (C.act Y g), h1, h2]
    ring
  · intro X Y Z W
    have t : ∀ A B D : C.V, C.distrlieExt (C.bracket A B) (C.divBr 1 A B) D W
        = C.int (C.ip (C.bracket (C.bracket A B) D) W) := by
      intro A B D
      unfold distrlieExt
      rw [weak C _ _ (dbr1 C A B), bn, ← map_sub]
      congr 1
      simp only [bracket, map_sub, LinearMap.sub_apply]
    rw [t, t, t, ← map_add, ← map_add, jac, map_zero]
  · intro X Y Z W f g
    simp only [R_down, Rr]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [a1, map_neg]
    · rw [sW, sW, a2, mul_neg, map_neg]
    · rw [sW, sW, pair]
    · rw [← map_add, ← map_add, bia, map_zero]
    all_goals simp only [sW, s1, s2, s3]; congr 1; ring
