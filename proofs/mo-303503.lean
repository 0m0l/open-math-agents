import OMAStatements.S_mo_303503
import Mathlib

namespace OMA_H_S
open OMA.S_mo_303503 Matrix

theorem idx2 (i : Fin 6) : hodgeDualIdx (hodgeDualIdx i) = i := by
  fin_cases i <;> rfl

theorem inv {N} (F : Form2 N) : hodgeStar (hodgeStar F) = F := by
  funext i; simp [hodgeStar, idx2]

theorem adj {N} (F G : Form2 N) : inner2 (hodgeStar F) G = inner2 F (hodgeStar G) := by
  unfold inner2 hodgeStar
  let e : Fin 6 ≃ Fin 6 := ⟨hodgeDualIdx, hodgeDualIdx, idx2, idx2⟩
  refine Fintype.sum_equiv e _ _ (fun i => ?_)
  show _ = (F (hodgeDualIdx i) * (G (hodgeDualIdx (hodgeDualIdx i))).transpose).trace
  rw [idx2]

theorem comm {N} (F G : Form2 N) : inner2 F G = inner2 G F := by
  unfold inner2
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]

theorem addl {N} (F G H : Form2 N) : inner2 (F + G) H = inner2 F H + inner2 G H := by
  simp [inner2, Matrix.add_mul, Finset.sum_add_distrib]
theorem addr {N} (F G H : Form2 N) : inner2 H (F + G) = inner2 H F + inner2 H G := by
  rw [comm, addl, comm F, comm G]
theorem negr {N} (F G : Form2 N) : inner2 F (-G) = -inner2 F G := by
  simp [inner2]
theorem negl {N} (F G : Form2 N) : inner2 (-F) G = -inner2 F G := by
  rw [comm, negr, comm]

theorem sq {N} (F : Form2 N) : ymAction F = ∑ i, ∑ a, ∑ b, (F i a b)^2 := by
  simp [ymAction, inner2, Matrix.trace, Matrix.mul_apply, pow_two]

theorem nn {N} (F : Form2 N) : 0 ≤ ymAction F := by
  rw [sq]; positivity

theorem z {N} (F : Form2 N) : ymAction F = 0 ↔ F = 0 := by
  constructor
  · intro h
    rw [sq] at h
    funext i; ext a b
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)] at h
    have h := h i (Finset.mem_univ _)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)] at h
    have h := h a (Finset.mem_univ _)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)] at h
    have h := h b (Finset.mem_univ _)
    exact pow_eq_zero_iff (two_ne_zero) |>.1 h
  · rintro rfl; simp [sq]

theorem orth {N} (P M : Form2 N) (hP : hodgeStar P = P) (hM : hodgeStar M = -M) :
    inner2 P M = 0 := by
  have := adj P M
  rw [hP, hM, negr] at this
  linarith

theorem pair {N} (P M : Form2 N) (hP : hodgeStar P = P) (hM : hodgeStar M = -M) :
    ymAction (P + M) = ymAction P + ymAction M ∧
    chernDensity (P + M) = ymAction P - ymAction M := by
  have o := orth P M hP hM
  have o' : inner2 M P = 0 := by rw [comm]; exact o
  have hs : hodgeStar (P + M) = P + -M := by
    have e : hodgeStar (P + M) = hodgeStar P + hodgeStar M := rfl
    rw [e, hP, hM]
  unfold chernDensity ymAction
  rw [hs]
  simp only [addl, addr, negr, o, o']
  constructor <;> ring

theorem dec {N} (F : Form2 N) : F = selfDualPart F + antiSelfDualPart F := by
  funext i
  simp only [selfDualPart, antiSelfDualPart, Pi.add_apply]
  module

theorem sd {N} (F : Form2 N) : hodgeStar (selfDualPart F) = selfDualPart F := by
  funext i
  simp only [hodgeStar, selfDualPart, idx2]
  rw [add_comm]

theorem asd {N} (F : Form2 N) : hodgeStar (antiSelfDualPart F) = -antiSelfDualPart F := by
  funext i
  simp only [hodgeStar, antiSelfDualPart, idx2, Pi.neg_apply]
  module

theorem eqs {N} (F : Form2 N) :
    |chernDensity F| ≤ ymAction F ∧
    (ymAction F = chernDensity F ↔ hodgeStar F = F) ∧
    (ymAction F = -chernDensity F ↔ hodgeStar F = -F) := by
  have h := pair _ _ (sd F) (asd F)
  rw [← dec F] at h
  have a := nn (selfDualPart F)
  have b := nn (antiSelfDualPart F)
  refine ⟨abs_le.2 ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩, ?_, ?_⟩
  · constructor
    · intro e
      have : antiSelfDualPart F = 0 := (z _).1 (by linarith [h.1, h.2])
      have d := dec F
      rw [this, add_zero] at d
      rw [d]; exact sd F
    · intro e
      unfold chernDensity ymAction; rw [e]
  · constructor
    · intro e
      have : selfDualPart F = 0 := (z _).1 (by linarith [h.1, h.2])
      have d := dec F
      rw [this, zero_add] at d
      rw [d]; exact asd F
    · intro e
      unfold chernDensity ymAction; rw [e, negr, neg_neg]

theorem negd (F : (Fin 4 → ℝ) → Fin 6 → ℝ) (x) :
    extDeriv2 (fun y => -F y) x = -extDeriv2 F x := by
  funext i
  fin_cases i <;> simp [extDeriv2, deriv.fun_neg] <;> ring

end OMA_H_S

open OMA.S_mo_303503 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_303503.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N F G
    have hF := pair _ _ (sd F) (asd F)
    rw [← dec F] at hF
    refine ⟨inv F, adj F G, fun i => congrFun (dec F) i, sd F, asd F, ?_, orth _ _ (sd F) (asd G),
      ?_, hF.1, hF.2, eqs F⟩
    · intro Fp Fm h hp hm
      have hs : ∀ i, hodgeStar F i = Fp i - Fm i := fun i => by
        have a := congrFun hp i
        have b := congrFun hm i
        simp only [hodgeStar, Pi.neg_apply] at a b ⊢
        rw [h, a, b, sub_eq_add_neg]
      constructor <;> funext i
      · simp only [selfDualPart, hs, h i]; module
      · simp only [antiSelfDualPart, hs, h i]; module
    · conv_lhs => rw [dec F, dec G]
      rw [addl, addr, addr, orth _ _ (sd F) (asd G), comm (antiSelfDualPart F) (selfDualPart G),
        orth _ _ (sd G) (asd F)]
      ring
  · intro N F₁ F₂ h1 h2
    have h := pair _ _ h1 h2
    refine ⟨orth _ _ h1 h2, h.1, h.2, fun n1 n2 => ?_⟩
    have a := lt_of_le_of_ne (nn F₁) (Ne.symm (mt (z F₁).1 n1))
    have b := lt_of_le_of_ne (nn F₂) (Ne.symm (mt (z F₂).1 n2))
    rw [h.1, h.2, abs_lt]
    constructor <;> linarith
  · intro N M w F hw S C2
    have hC : 8 * Real.pi ^ 2 * C2 = ∑ k, w k * chernDensity (F k) := by
      have : Real.pi ≠ 0 := Real.pi_ne_zero
      simp only [C2]; field_simp
    have n1 : ∀ k, 0 ≤ w k * (ymAction (F k) - chernDensity (F k)) := fun k =>
      mul_nonneg (hw k) (by linarith [(abs_le.1 (eqs (F k)).1).2])
    have n2 : ∀ k, 0 ≤ w k * (ymAction (F k) + chernDensity (F k)) := fun k =>
      mul_nonneg (hw k) (by linarith [(abs_le.1 (eqs (F k)).1).1])
    rw [hC]
    refine ⟨?_, ?_, ?_⟩
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun k _ => ?_))
      rw [abs_mul, abs_of_nonneg (hw k)]
      exact mul_le_mul_of_nonneg_left (eqs (F k)).1 (hw k)
    · simp only [S]
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
      simp_rw [← mul_sub]
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun k _ => n1 k)]
      simp only [Finset.mem_univ, true_implies]
      refine forall_congr' (fun k => ?_)
      rw [← (eqs (F k)).2.1, mul_eq_zero, sub_eq_zero]
      constructor
      · rintro (h | h) hp
        · exact absurd h hp.ne'
        · exact h
      · intro h
        rcases (hw k).lt_or_eq with p | p
        · exact Or.inr (h p)
        · exact Or.inl p.symm
    · simp only [S]
      rw [eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib]
      simp_rw [← mul_add]
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun k _ => n2 k)]
      simp only [Finset.mem_univ, true_implies]
      refine forall_congr' (fun k => ?_)
      rw [← (eqs (F k)).2.2, mul_eq_zero, ← eq_neg_iff_add_eq_zero]
      constructor
      · rintro (h | h) hp
        · exact absurd h hp.ne'
        · exact h
      · intro h
        rcases (hw k).lt_or_eq with p | p
        · exact Or.inr (h p)
        · exact Or.inl p.symm
  · intro N A B _ hB
    rw [hB, Matrix.mul_neg, Matrix.trace_neg]
  · intro F x h hd
    rcases hd with hd | hd
    · simp_rw [hd]; exact h x
    · simp_rw [hd]; rw [negd, h x, neg_zero]
  · let F : (Fin 4 → ℝ) → Fin 6 → ℝ := fun x =>
      ![0, Real.exp (x 1) * Real.cos (x 0), Real.exp (x 1) * Real.sin (x 0),
        0, Real.exp (x 1) * Real.cos (x 0), Real.exp (x 1) * Real.sin (x 0)]
    have hs : ∀ x, hodgeStarScalar (F x) = F x := fun x => by
      funext i; fin_cases i <;> rfl
    have hd : ∀ x, extDeriv2 F x = 0 := fun x => by
      funext i
      fin_cases i <;> simp [extDeriv2, F, Function.update]
    have e : ∀ x : Fin 4 → ℝ, ∑ i : Fin 6, (F x i) ^ 2 = 2 * Real.exp (2 * x 1) := fun x => by
      have h2 : Real.exp (2 * x 1) = Real.exp (x 1) ^ 2 := by
        rw [sq (Real.exp (x 1)), ← Real.exp_add, two_mul]
      simp [Fin.sum_univ_six, F, h2]
      linear_combination (2 * Real.exp (x 1) ^ 2) * Real.sin_sq_add_cos_sq (x 0)
    refine ⟨F, hs, hd, fun x => by simp_rw [hs]; exact hd x, e, fun x => ?_, ?_⟩
    · rw [hs, ← e x]; simp_rw [pow_two]
    · refine ⟨0, Function.update 0 1 1, fun h => ?_⟩
      have := congrFun h 1
      simp [F, Function.update] at this
      have := Real.add_one_lt_exp (one_ne_zero (α := ℝ))
      linarith
