import OMAStatements.S_oeis_a009101

/-!
Adam Kabela's argument from OEIS A009101. Original Lean proof by @Masquer
(PR 38546), previously shortened by @NoahThatsWack (PR 43191).
If the orbit never settles, its k-th term is at least k but stays below
the same power of ten. Crossing that threshold lands on a zero digit.
-/

open OMA.S_oeis_a009101

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7e2233e221f062002bbe4773af570aa12a401177/proofs/oeis-a009101.lean#L11-L17 (via LTS Wiki)
private lemma smallJump (x d : ℕ) (hx : x < 10 ^ d) : digitProd x ≤ 9 ^ d := by
  unfold digitProd
  split_ifs
  · exact Nat.zero_le _
  · refine (List.prod_le_pow_card _ 9 (fun a h => ?_)).trans
      (Nat.pow_le_pow_right (by decide) ((Nat.digits_length_le_iff (by decide) x).2 hx))
    exact Nat.le_of_lt_succ (Nat.digits_lt_base (by decide) h)

theorem OMA.solution : type_of% @OMA.S_oeis_a009101.main := by
  intro n
  by_contra! never
  let e := n + 22
  suffices ∀ k : ℕ, k ≤ step^[k] n ∧ step^[k] n < 11 * 10 ^ e by
    obtain ⟨lo,hi⟩ := this (11 * 10 ^ e)
    omega
  intro k
  induction k with
  | zero =>
    have : e < 10 ^ e := Nat.lt_pow_self (by decide)
    change 0 ≤ n ∧ n < 11 * 10 ^ e
    omega
  | succ k ih =>
    let x := step^[k] n
    change k ≤ x ∧ x < 11 * 10 ^ e at ih
    have h : step x ≠ x := never k
    have small : x < 10 * 10 ^ e := by
      by_contra! lo
      have ix : e < (Nat.digits 10 x).length :=
        (Nat.lt_digits_length_iff (by decide) x).2 (by omega)
      have hd := Nat.getD_digits x e (b := 10) (by decide)
      rw [List.getD_eq_getElem _ _ ix, Nat.div_eq_of_lt_le lo ih.2] at hd
      have hz := List.getElem_mem ix
      rw [hd] at hz
      change 0 ∈ Nat.digits 10 x at hz
      exact h (by simp [step, digitProd, List.prod_eq_zero hz])
    have jump := smallJump x (e+1) (by rw [pow_succ, mul_comm]; exact small)
    have gap : 9 ^ (n+23) ≤ 10 ^ (n+22) := by
      rw [pow_add, pow_add 10]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 9 ≤ 10) n)
        (by norm_num : 9 ^ 23 ≤ 10 ^ 22)
    change 9 ^ (e+1) ≤ 10 ^ e at gap
    rw [Function.iterate_succ_apply']
    change k+1 ≤ step x ∧ step x < 11 * 10 ^ e
    unfold step at h ⊢
    omega
