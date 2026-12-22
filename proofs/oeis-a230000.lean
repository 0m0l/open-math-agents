/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @SudharsanAnimations (upstream commit ea320a6ffa58652e28efe07ebbb4d2994748024e).
Proof from @bufoproover (PR #198341, commit 21d149fdf350e51c0fbdea25abb9bc3c73dba3bc).
Source: https://github.com/bufoproover/open-math-agents/blob/21d149fdf350e51c0fbdea25abb9bc3c73dba3bc/proofs/oeis-a230000.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_oeis_a230000

namespace OMA.S_oeis_a230000
open Polynomial

def tri (n : ℕ) := n * (n+1) / 2

lemma tri_succ (n : ℕ) : tri (n+1) = tri n + (n+1) := by
  simp only [tri]
  rw [show (n+1)*(n+1+1) = n*(n+1)+2*(n+1) by ring]
  omega

lemma tri_two (n : ℕ) : tri (n+2) = tri n + (2*n+3) := by
  change tri (n+1+1) = _
  rw [tri_succ (n+1), tri_succ n]
  omega

lemma coeff_step (n j : ℕ) : (u (n+2)).coeff j =
    (u (n+1)).coeff j + if 2*n+3 ≤ j then (u n).coeff (j-(2*n+3)) else 0 := by
  rw [u, coeff_add, coeff_X_pow_mul']

lemma zero_beyond (n : ℕ) : ∀ j, tri n < j → (u n).coeff j = 0 := by
  induction n using Nat.twoStepInduction with
  | zero =>
    intro j h
    have hj : j ≠ 0 := by intro he; subst j; exact (Nat.not_lt_zero _) h
    simp [u, coeff_one, hj]
  | one =>
    intro j h
    change 1 < j at h
    have h0 : j ≠ 0 := by omega
    have h1 : 1 ≠ j := by omega
    simp [u, coeff_add, coeff_one, coeff_X, h0, h1]
  | more n ih0 ih1 =>
    intro j h
    have ht := tri_two n
    have hs := tri_succ n
    rw [coeff_step, ih1 j (by omega), zero_add]
    split
    · exact ih0 _ (by omega)
    · rfl

lemma degree_bound (n : ℕ) : (u n).natDegree ≤ tri n := by
  exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (zero_beyond n)

def ladd : List ℕ → List ℕ → List ℕ
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a+b) :: ladd as bs

lemma getD_ladd (a b : List ℕ) (j : ℕ) :
    (ladd a b).getD j 0 = a.getD j 0 + b.getD j 0 := by
  induction a generalizing b j with
  | nil => simp [ladd]
  | cons x xs ih =>
    cases b with
    | nil => simp [ladd]
    | cons y ys =>
      cases j with
      | zero => rfl
      | succ j => exact ih ys j

lemma getD_shift (a : List ℕ) (d j : ℕ) :
    (List.replicate d 0 ++ a).getD j 0 = if d ≤ j then a.getD (j-d) 0 else 0 := by
  by_cases h : d ≤ j
  · rw [if_pos h, List.getD_append_right]
    · simp
    · simpa using h
  · rw [if_neg h, List.getD_append]
    · exact List.getD_replicate 0 (by omega)
    · simpa using (show j < d by omega)

def row : ℕ → List ℕ
  | 0 => [1]
  | 1 => [1, 1]
  | n + 2 => ladd (row (n + 1)) (List.replicate (2*n+3) 0 ++ row n)

lemma row_spec (n : ℕ) : ∀ j, (row n).getD j 0 = (u n).coeff j := by
  induction n using Nat.twoStepInduction with
  | zero =>
    intro j
    cases j <;> simp [row, u, coeff_one, List.getD]
  | one =>
    intro j
    rcases j with _ | (_ | j) <;> simp [row, u, coeff_add, coeff_one, coeff_X, List.getD]
  | more n ih0 ih1 =>
    intro j
    rw [row, getD_ladd, getD_shift, coeff_step, ih0, ih1]

def good (n j c : ℕ) : Prop := c ≠ 12 ∧ (36 ≤ j → j + 26 ≤ tri n → 13 ≤ c)

instance (n j c : ℕ) : Decidable (good n j c) := by unfold good; infer_instance

def checkRow (n : ℕ) : ℕ → List ℕ → Bool
  | i, [] => decide (tri n < i)
  | i, c :: cs => decide (good n i c) && checkRow n (i+1) cs

lemma check_sound (n i : ℕ) (l : List ℕ) (h : checkRow n i l = true)
    (k : ℕ) (hk : i+k ≤ tri n) : good n (i+k) (l.getD k 0) := by
  induction l generalizing i k with
  | nil =>
    have hh : tri n < i := of_decide_eq_true h
    omega
  | cons c l ih =>
    change (decide (good n i c) && checkRow n (i+1) l) = true at h
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    cases k with
    | zero => exact of_decide_eq_true ha
    | succ k =>
      change good n (i + (k+1)) (l.getD k 0)
      rw [show i + (k+1) = (i+1)+k by omega]
      exact ih (i+1) hb k (by omega)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma base28 : checkRow 28 0 (row 28) = true := by
  rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma base29 : checkRow 29 0 (row 29) = true := by
  rfl

lemma row_good_of_check (n : ℕ) (h : checkRow n 0 (row n) = true) :
    ∀ j, j ≤ tri n → good n j ((u n).coeff j) := by
  intro j hj
  rw [← row_spec]
  simpa only [zero_add] using check_sound n 0 (row n) h j (by simpa using hj)

lemma good_step (n : ℕ) (hn : 28 ≤ n)
    (h0 : ∀ j, j ≤ tri n → good n j ((u n).coeff j))
    (h1 : ∀ j, j ≤ tri (n+1) → good (n+1) j ((u (n+1)).coeff j)) :
    ∀ j, j ≤ tri (n+2) → good (n+2) j ((u (n+2)).coeff j) := by
  intro j hj
  have ht := tri_two n
  have hs : tri (n+2) = tri (n+1) + (n+2) := tri_succ (n+1)
  have hb : 4*n ≤ tri n := by
    have hm : n*8 ≤ n*(n+1) := Nat.mul_le_mul_left n (by omega)
    unfold tri
    omega
  rw [coeff_step]
  by_cases hl : j < 36
  · rw [if_neg (by omega : ¬ (2*n+3 ≤ j)), add_zero]
    exact ⟨(h1 j (by omega)).1, by omega⟩
  by_cases hu : tri (n+2) < j+26
  · rw [zero_beyond (n+1) j (by omega), zero_add, if_pos (by omega : 2*n+3 ≤ j)]
    exact ⟨(h0 _ (by omega)).1, by omega⟩
  have hbig : 13 ≤ (u (n+1)).coeff j +
      (if 2*n+3 ≤ j then (u n).coeff (j-(2*n+3)) else 0) := by
    by_cases hleft : j+26 ≤ tri (n+1)
    · have hg := (h1 j (by omega)).2 (by omega) hleft
      omega
    · have hh : 2*n+3 ≤ j := by omega
      rw [if_pos hh]
      have hg := (h0 (j-(2*n+3)) (by omega)).2 (by omega) (by omega)
      omega
  exact ⟨by omega, fun _ _ => hbig⟩

lemma good_all (k : ℕ) : ∀ j, j ≤ tri (k+28) → good (k+28) j ((u (k+28)).coeff j) := by
  induction k using Nat.twoStepInduction with
  | zero => exact row_good_of_check 28 base28
  | one => exact row_good_of_check 29 base29
  | more k h0 h1 => exact good_step (k+28) (by omega) h0 h1

end OMA.S_oeis_a230000

open OMA.S_oeis_a230000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a230000.main) := by
  intro h
  obtain ⟨⟨n,j⟩, hp, hout⟩ := (h 12).exists_notMem_finset
    ((Finset.range 28).product (Finset.range 379))
  change j ≤ (u n).natDegree ∧ (u n).coeff j = 12 at hp
  have hj := hp.1.trans (degree_bound n)
  have hn : 28 ≤ n := by
    by_contra! ht
    have hb : n * (n+1) ≤ 27 * 28 :=
      Nat.mul_le_mul (by omega) (by omega)
    have hl : j < 379 := by
      unfold tri at hj
      omega
    apply hout
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr ht, Finset.mem_range.mpr hl⟩
  have hg := good_all (n-28)
  rw [show n-28+28 = n by omega] at hg
  exact (hg j hj).1 hp.2
