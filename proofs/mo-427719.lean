import OMAStatements.S_mo_427719
import Mathlib

namespace P427719

open Finset Polynomial OMA.S_mo_427719

theorem binom_eq (j : ℕ) :
    binomialPolynomial j = C ((j.factorial : ℂ)⁻¹) * descPochhammer ℂ j := by
  unfold binomialPolynomial
  rw [descPochhammer_map]

theorem eval_binom (j : ℕ) (x : ℂ) :
    (binomialPolynomial j).eval x = (j.factorial : ℂ)⁻¹ * (descPochhammer ℂ j).eval x := by
  rw [binom_eq, eval_C_mul]

theorem dp_succ_shift (j : ℕ) (x : ℂ) :
    (descPochhammer ℂ (j + 1)).eval (x + 1) = (x + 1) * (descPochhammer ℂ j).eval x := by
  rw [descPochhammer_succ_left, eval_mul, eval_X, eval_comp]
  simp

theorem delta (j : ℕ) (x : ℂ) :
    (binomialPolynomial (j + 1)).eval (x + 1) =
      (binomialPolynomial (j + 1)).eval x + (binomialPolynomial j).eval x := by
  rw [eval_binom, eval_binom, eval_binom, dp_succ_shift, descPochhammer_succ_eval,
    Nat.factorial_succ]
  have h1 : ((j.factorial : ℂ)) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have h2 : ((j + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  push_cast at h2 ⊢
  field_simp
  ring

theorem binom_zero (x : ℂ) : (binomialPolynomial 0).eval x = 1 := by
  rw [eval_binom]; simp

theorem entry_zero (a : ℕ → ℂ) : ∀ j n, n ≤ j → entry a j n = 0 := by
  intro j
  induction j with
  | zero =>
    intro n hn
    have : n = 0 := by omega
    subst this
    simp [entry]
  | succ j ih =>
    intro n hn
    show ∑ k ∈ range n, bell a n k * entry a j k = 0
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    rw [ih k (by omega), mul_zero]

end P427719

open Finset Polynomial OMA.S_mo_427719 P427719 in
theorem OMA.solution : type_of% @OMA.S_mo_427719.main := by
  intro a _
  refine ⟨fun n => ∑ j ∈ range n, C (entry a j n) * binomialPolynomial j, fun n => rfl, ?_, ?_, ?_, ?_⟩
  · simp only [Finset.sum_range_one]
    have : entry a 0 1 = 1 := by simp [entry]
    rw [this, map_one, one_mul]
    rw [binom_eq]; simp
  · intro n hn
    rw [eval_finset_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [eval_mul, eval_C]
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h
      have : entry a 0 n = 0 := by simp [entry]; omega
      rw [this, zero_mul]
    · rw [eval_binom, descPochhammer_ne_zero_eval_zero ℂ (by omega), mul_zero, mul_zero]
  · intro n
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    rw [Finset.mem_range] at hj
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [binom_eq]
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [descPochhammer_natDegree]
    omega
  · intro n hn x
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [eval_finset_sum, eval_mul, eval_C]
    rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun j => entry a j (m + 1) * (binomialPolynomial j).eval x)]
    simp only [delta, binom_zero, mul_add]
    rw [Finset.sum_add_distrib]
    have key : ∑ i ∈ range m, entry a (i + 1) (m + 1) * (binomialPolynomial i).eval x =
        ∑ k ∈ range (m + 1), bell a (m + 1) k *
          ∑ j ∈ range k, entry a j k * (binomialPolynomial j).eval x := by
      have ext : ∀ k ∈ range (m + 1), ∑ j ∈ range k, entry a j k * (binomialPolynomial j).eval x =
          ∑ j ∈ range m, entry a j k * (binomialPolynomial j).eval x := by
        intro k hk
        rw [Finset.mem_range] at hk
        apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
        intro j _ hj
        rw [Finset.mem_range, not_lt] at hj
        rw [entry_zero a j k hj, zero_mul]
      have hR : ∑ k ∈ range (m + 1), bell a (m + 1) k *
          ∑ j ∈ range k, entry a j k * (binomialPolynomial j).eval x =
          ∑ k ∈ range (m + 1), ∑ j ∈ range m,
            bell a (m + 1) k * (entry a j k * (binomialPolynomial j).eval x) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [ext k hk, Finset.mul_sum]
      rw [hR, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      have he : entry a (i + 1) (m + 1) = ∑ k ∈ range (m + 1), bell a (m + 1) k * entry a i k := rfl
      rw [he, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [key]
    ring
