import OMAStatements.S_mo_237703
import Mathlib

-- Problem: mo-237703
-- Upstream: https://mathoverflow.net/questions/237703
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_237703
namespace OMA.Aux_mo_237703

lemma peel (n : ℕ) (f : ℕ → ℤ) :
    natSumInt (n+1) f = f 0 + natSumInt n (fun k => f (k+1)) := by
  induction n with
  | zero => simp [natSumInt]
  | succ n ih => rw [natSumInt, ih, add_assoc, natSumInt]

lemma zeroSum (n : ℕ) (f : ℕ → ℤ) (h : ∀ k, f k = 0) : natSumInt n f = 0 := by
  induction n <;> simp_all [natSumInt]

lemma step (y : ℤ) (n : ℕ) : chiYProj y (n+1) = 1 - y * chiYProj y n := by
  induction n with
  | zero => simp [chiYProj, natSumInt, intPow]; ring
  | succ n ih =>
    unfold chiYProj at *
    conv_lhs => rw [natSumInt, ih]
    conv_lhs => arg 2; rw [intPow]
    conv_rhs => arg 2; arg 2; rw [natSumInt]
    ring

lemma powZero (n : ℕ) : intPow 0 n = if n = 0 then 1 else 0 := by
  cases n <;> simp [intPow]

end OMA.Aux_mo_237703
open OMA.Aux_mo_237703

theorem OMA.solution : type_of% @OMA.S_mo_237703.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro p a b hp ha hb n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have e := (ha n).trans (hb n).symm
      unfold fpsMul at e
      rw [peel, peel n (fun k => p k * b (n-k)), hp, one_mul, one_mul, Nat.sub_zero] at e
      cases n with
      | zero => simpa [natSumInt] using e
      | succ n =>
        have t : (fun k => p (k+1) * a (n+1-(k+1))) =
            (fun k => p (k+1) * b (n+1-(k+1))) := by
          funext k
          rw [ih _ (by omega)]
        rw [t] at e
        exact add_right_cancel e
  · intro y
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      unfold fglChiY
      split_ifs <;> first | rfl | omega | (rw [show i = j by omega])
    · intro i
      simp [fglChiY, intPow, show ¬(i = 0 ∧ 1 ≤ i) by omega]
    · intro x z w
      constructor <;> simp only [chiYAssocNumL, chiYAssocNumR, chiYAssocDenL, chiYAssocDenR, chiYNum, chiYDen] <;> ring
  · intro n
    rw [fpsMul, peel, zeroSum n _ (by intro k; simp [fglPartial2, fglAdd])]
    simp [fglPartial2, fglAdd]
  · intro b n
    cases n with
    | zero => simp [fpsMul, natSumInt, fglPartial2, fglMul, fpsOne, intPow]
    | succ n =>
      rw [fpsMul, peel, peel, zeroSum n _ (by intro k; simp [fglPartial2, fglMul])]
      simp [fglPartial2, fglMul, fpsOne, intPow]
  · intro y n
    match n with
    | 0 => simp [fpsMul, natSumInt, fglPartial2, fglChiY, fpsOne, chiYProj, intPow]
    | 1 => simp [fpsMul, natSumInt, fglPartial2, fglChiY, fpsOne, chiYProj, intPow]; ring
    | n+2 =>
      rw [fpsMul, peel, peel, peel, zeroSum n _ (by intro k; simp [fglPartial2, fglChiY])]
      simp [fglPartial2, fglChiY, fpsOne, intPow, step]
      ring
  · intro i j
    simp only [fglChiY, neg_zero, powZero, fglMul]
    split_ifs <;> omega
  · intro n
    cases n with
    | zero => rfl
    | succ n => simp [step]
  · intro n
    induction n with
    | zero => rfl
    | succ n =>
      rw [step, ‹chiYProj 1 n = _›]
      split_ifs <;> omega
  · intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [step, ih]; push_cast; ring
