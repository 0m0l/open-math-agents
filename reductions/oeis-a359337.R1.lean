import OMAStatements.S_oeis_a359337
import Mathlib.Tactic

/-! A359337: separate uniqueness within each parity from adjacency of the two
parity maxima, after isolating the factor X^4 * (1 + X). -/

namespace OMA.R_oeis_a359337_R1
open Polynomial OMA.S_oeis_a359337

/-- Two unique, adjacent parity maxima in b give a unique maximum in (1+X)b.
No concavity, slopes, or monotonicity of the tails is used. -/
private theorem strict_max_of_adjacent_parity_maxima (b : ℕ[X]) (m : ℕ)
    (posLower : 0 < b.coeff m) (posUpper : 0 < b.coeff (m+1))
    (lower : ∀ j : ℕ, j % 2 = m % 2 →
      b.coeff j ≤ b.coeff m ∧ (b.coeff j = b.coeff m → j = m))
    (upper : ∀ j : ℕ, j % 2 = (m+1) % 2 →
      b.coeff j ≤ b.coeff (m+1) ∧ (b.coeff j = b.coeff (m+1) → j = m+1)) :
    ∀ j : ℕ, j ≠ m+1 → ((1+X)*b).coeff j < ((1+X)*b).coeff (m+1) := by
  have hzero : ((1+X)*b).coeff 0 = b.coeff 0 := by
    rw [add_mul, one_mul, Polynomial.coeff_add, coeff_X_mul_zero, add_zero]
  have hsucc (k : ℕ) :
      ((1+X)*b).coeff (k+1) = b.coeff (k+1) + b.coeff k := by
    rw [add_mul, one_mul, Polynomial.coeff_add, coeff_X_mul]
  intro j hj
  rw [hsucc]
  cases j with
  | zero =>
      rw [hzero]
      by_cases hp : 0 % 2 = m % 2
      · have h := (lower 0 hp).1
        omega
      · have hp' : 0 % 2 = (m+1) % 2 := by omega
        have h := (upper 0 hp').1
        omega
  | succ k =>
      rw [hsucc]
      by_cases hp : k % 2 = m % 2
      · have hp' : (k+1) % 2 = (m+1) % 2 := by omega
        obtain ⟨hl,eqL⟩ := lower k hp
        obtain ⟨hu,_⟩ := upper (k+1) hp'
        have hn : b.coeff k ≠ b.coeff m := fun he => hj (congrArg Nat.succ (eqL he))
        exact by omega
      · have hpu : k % 2 = (m+1) % 2 := by omega
        have hpl : (k+1) % 2 = m % 2 := by omega
        obtain ⟨hl,eqL⟩ := lower (k+1) hpl
        obtain ⟨hu,eqU⟩ := upper k hpu
        by_contra h
        have heL : b.coeff (k+1) = b.coeff m := by omega
        have heU : b.coeff k = b.coeff (m+1) := by omega
        have eL := eqL heL
        have eU := eqU heU
        omega


private theorem factor_tail (n : ℕ) :
    P (n+2) = (X : ℕ[X]) ^ 4 * ((1+X) * (∏ k ∈ Finset.range n, ∑ i ∈ Finset.range (k+3), (X : ℕ[X]) ^ Nat.nth Nat.Prime i)) := by
  induction n with
  | zero =>
    simp only [P, Finset.prod_range_succ, Finset.prod_range_zero,
      Finset.sum_range_succ, Finset.sum_range_zero, Nat.nth_prime_zero_eq_two,
      Nat.nth_prime_one_eq_three, zero_add, one_mul, mul_one]
    ring
  | succ n ih =>
    change P ((n+2)+1) = (X : ℕ[X]) ^ 4 * ((1+X) * (∏ k ∈ Finset.range (n+1), ∑ i ∈ Finset.range (k+3), (X : ℕ[X]) ^ Nat.nth Nat.Prime i))
    have hP : P ((n+2)+1) = P (n+2) *
        ∑ i ∈ Finset.range (n+3), (X : ℕ[X]) ^ Nat.nth Nat.Prime i := by
      unfold P
      rw [Finset.prod_range_succ]
    have hT : (∏ k ∈ Finset.range (n+1), ∑ i ∈ Finset.range (k+3), (X : ℕ[X]) ^ Nat.nth Nat.Prime i) = (∏ k ∈ Finset.range n, ∑ i ∈ Finset.range (k+3), (X : ℕ[X]) ^ Nat.nth Nat.Prime i) *
        ∑ i ∈ Finset.range (n+3), (X : ℕ[X]) ^ Nat.nth Nat.Prime i := by
      rw [Finset.prod_range_succ]
    rw [hP, ih, hT]
      <;> ring

private theorem small0 :
    ∃ e : ℕ, (∀ j : ℕ, (P 0).coeff j ≤ (P 0).coeff e) ∧
      ∀ j : ℕ, (P 0).coeff j = (P 0).coeff e → j = e := by
  have expn : P 0 = (C 1 * X ^ 0 : ℕ[X]) := by
    simp only [P, Finset.prod_range_zero, map_one, pow_zero, one_mul]
  have aux (j : ℕ) : (P 0).coeff j ≤ 1 ∧ ((P 0).coeff j = 1 ↔ j = 0) := by
    rw [expn]
    by_cases hj : j ≤ 0
    · interval_cases j <;> norm_num [Polynomial.coeff_C_mul_X_pow]
    · have h0 : j ≠ 0 := by omega
      simp [Polynomial.coeff_one, h0]
  have he := (aux 0).2.mpr rfl
  exact ⟨0, fun j => (aux j).1.trans (Nat.le_of_eq he.symm), fun j hj => (aux j).2.mp (hj.trans he)⟩

private theorem small1 :
    ∃ e : ℕ, (∀ j : ℕ, (P 1).coeff j ≤ (P 1).coeff e) ∧
      ∀ j : ℕ, (P 1).coeff j = (P 1).coeff e → j = e := by
  have expn : P 1 = (C 1 * X ^ 2 : ℕ[X]) := by
    simp only [P, Finset.prod_range_succ, Finset.prod_range_zero,
      Finset.sum_range_succ, Finset.sum_range_zero, Nat.nth_prime_zero_eq_two,
      zero_add, one_mul, map_one]
  have aux (j : ℕ) : (P 1).coeff j ≤ 1 ∧ ((P 1).coeff j = 1 ↔ j = 2) := by
    rw [expn]
    by_cases hj : j ≤ 2
    · interval_cases j <;> norm_num [Polynomial.coeff_C_mul_X_pow]
    · have h2 : j ≠ 2 := by omega
      norm_num [Polynomial.coeff_C_mul_X_pow, h2]
  have he := (aux 2).2.mpr rfl
  exact ⟨2, fun j => (aux j).1.trans (Nat.le_of_eq he.symm), fun j hj => (aux j).2.mp (hj.trans he)⟩

private theorem small3 :
    ∃ e : ℕ, (∀ j : ℕ, (P 3).coeff j ≤ (P 3).coeff e) ∧
      ∀ j : ℕ, (P 3).coeff j = (P 3).coeff e → j = e := by
  have expn : P 3 = (C 1 * X ^ 6 + C 2 * X ^ 7 + C 1 * X ^ 8 + C 1 * X ^ 9 + C 1 * X ^ 10 : ℕ[X]) := by
    simp only [P, Finset.prod_range_succ, Finset.prod_range_zero,
      Finset.sum_range_succ, Finset.sum_range_zero, Nat.nth_prime_zero_eq_two,
      Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five,
      zero_add, one_mul, map_ofNat, map_one]
    ring
  have aux (j : ℕ) : (P 3).coeff j ≤ 2 ∧ ((P 3).coeff j = 2 ↔ j = 7) := by
    rw [expn]
    by_cases hj : j ≤ 10
    · interval_cases j <;> norm_num [Polynomial.coeff_C_mul_X_pow]
    · have h6 : j ≠ 6 := by omega
      have h7 : j ≠ 7 := by omega
      have h8 : j ≠ 8 := by omega
      have h9 : j ≠ 9 := by omega
      have h10 : j ≠ 10 := by omega
      norm_num [Polynomial.coeff_C_mul_X_pow, h6, h7, h8, h9, h10]
  have he := (aux 7).2.mpr rfl
  exact ⟨7, fun j => (aux j).1.trans (Nat.le_of_eq he.symm), fun j hj => (aux j).2.mp (hj.trans he)⟩

private theorem small4 :
    ∃ e : ℕ, (∀ j : ℕ, (P 4).coeff j ≤ (P 4).coeff e) ∧
      ∀ j : ℕ, (P 4).coeff j = (P 4).coeff e → j = e := by
  have expn : P 4 = (C 1 * X ^ 8 + C 3 * X ^ 9 + C 3 * X ^ 10 + C 3 * X ^ 11 + C 4 * X ^ 12 + C 3 * X ^ 13 + C 3 * X ^ 14 + C 2 * X ^ 15 + C 1 * X ^ 16 + C 1 * X ^ 17 : ℕ[X]) := by
    simp only [P, Finset.prod_range_succ, Finset.prod_range_zero,
      Finset.sum_range_succ, Finset.sum_range_zero, Nat.nth_prime_zero_eq_two,
      Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven,
      zero_add, one_mul, map_ofNat, map_one]
    ring
  have aux (j : ℕ) : (P 4).coeff j ≤ 4 ∧ ((P 4).coeff j = 4 ↔ j = 12) := by
    rw [expn]
    by_cases hj : j ≤ 17
    · interval_cases j <;> norm_num [Polynomial.coeff_C_mul_X_pow]
    · have h8 : j ≠ 8 := by omega
      have h9 : j ≠ 9 := by omega
      have h10 : j ≠ 10 := by omega
      have h11 : j ≠ 11 := by omega
      have h12 : j ≠ 12 := by omega
      have h13 : j ≠ 13 := by omega
      have h14 : j ≠ 14 := by omega
      have h15 : j ≠ 15 := by omega
      have h16 : j ≠ 16 := by omega
      have h17 : j ≠ 17 := by omega
      norm_num [Polynomial.coeff_C_mul_X_pow, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
  have he := (aux 12).2.mpr rfl
  exact ⟨12, fun j => (aux j).1.trans (Nat.le_of_eq he.symm), fun j hj => (aux j).2.mp (hj.trans he)⟩

def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ j k : ℕ, j % 2 = k % 2 →
    (∀ i : ℕ, i % 2 = j % 2 → ((∏ k ∈ Finset.range n, ∑ i ∈ Finset.range (k+3), (X : ℕ[X]) ^ Nat.nth Nat.Prime i)).coeff i ≤ ((∏ k ∈ Finset.range n, ∑ i ∈ Finset.range (k+3), (X : ℕ[X]) ^ Nat.nth Nat.Prime i)).coeff j) →
    (∀ i : ℕ, i % 2 = k % 2 → ((∏ k ∈ Finset.range n, ∑ i ∈ Finset.range (k+3), (X : ℕ[X]) ^ Nat.nth Nat.Prime i)).coeff i ≤ ((∏ k ∈ Finset.range n, ∑ i ∈ Finset.range (k+3), (X : ℕ[X]) ^ Nat.nth Nat.Prime i)).coeff k) →
    j = k

def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∃ m : ℕ, 0 < ((∏ k ∈ Finset.range n, ∑ i ∈ Finset.range (k+3), (X : ℕ[X]) ^ Nat.nth Nat.Prime i)).coeff m ∧ 0 < ((∏ k ∈ Finset.range n, ∑ i ∈ Finset.range (k+3), (X : ℕ[X]) ^ Nat.nth Nat.Prime i)).coeff (m+1) ∧
    (∀ i : ℕ, i % 2 = m % 2 → ((∏ k ∈ Finset.range n, ∑ i ∈ Finset.range (k+3), (X : ℕ[X]) ^ Nat.nth Nat.Prime i)).coeff i ≤ ((∏ k ∈ Finset.range n, ∑ i ∈ Finset.range (k+3), (X : ℕ[X]) ^ Nat.nth Nat.Prime i)).coeff m) ∧
    (∀ i : ℕ, i % 2 = (m+1) % 2 → ((∏ k ∈ Finset.range n, ∑ i ∈ Finset.range (k+3), (X : ℕ[X]) ^ Nat.nth Nat.Prime i)).coeff i ≤ ((∏ k ∈ Finset.range n, ∑ i ∈ Finset.range (k+3), (X : ℕ[X]) ^ Nat.nth Nat.Prime i)).coeff (m+1))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a359337.main := by
  intro unique adjacent n hn2 hn5 hn6
  by_cases hn : n ≤ 6
  · interval_cases n
    · exact small0
    · exact small1
    · exact (hn2 rfl).elim
    · exact small3
    · exact small4
    · exact (hn5 rfl).elim
    · exact (hn6 rfl).elim
  let k := n-2
  have hk : 5 ≤ k := by dsimp [k]; omega
  have hkn : k+2 = n := by dsimp [k]; omega
  obtain ⟨m, posL, posU, lo, hi⟩ := adjacent k hk
  have lo' (j : ℕ) (hp : j%2 = m%2) :
      ((∏ k ∈ Finset.range k, ∑ i ∈ Finset.range (k+3), (X : ℕ[X]) ^ Nat.nth Nat.Prime i)).coeff j ≤ ((∏ k ∈ Finset.range k, ∑ i ∈ Finset.range (k+3), (X : ℕ[X]) ^ Nat.nth Nat.Prime i)).coeff m ∧
        (((∏ k ∈ Finset.range k, ∑ i ∈ Finset.range (k+3), (X : ℕ[X]) ^ Nat.nth Nat.Prime i)).coeff j = ((∏ k ∈ Finset.range k, ∑ i ∈ Finset.range (k+3), (X : ℕ[X]) ^ Nat.nth Nat.Prime i)).coeff m → j=m) := by
    refine ⟨lo j hp, ?_⟩
    intro he
    refine unique k hk j m hp ?_ lo
    intro i hi
    rw [he]
    exact lo i (hi.trans hp)
  have hi' (j : ℕ) (hp : j%2 = (m+1)%2) :
      ((∏ k ∈ Finset.range k, ∑ i ∈ Finset.range (k+3), (X : ℕ[X]) ^ Nat.nth Nat.Prime i)).coeff j ≤ ((∏ k ∈ Finset.range k, ∑ i ∈ Finset.range (k+3), (X : ℕ[X]) ^ Nat.nth Nat.Prime i)).coeff (m+1) ∧
        (((∏ k ∈ Finset.range k, ∑ i ∈ Finset.range (k+3), (X : ℕ[X]) ^ Nat.nth Nat.Prime i)).coeff j = ((∏ k ∈ Finset.range k, ∑ i ∈ Finset.range (k+3), (X : ℕ[X]) ^ Nat.nth Nat.Prime i)).coeff (m+1) → j=m+1) := by
    refine ⟨hi j hp, ?_⟩
    intro he
    refine unique k hk j (m+1) hp ?_ hi
    intro i h_i
    rw [he]
    exact hi i (h_i.trans hp)
  have hs := strict_max_of_adjacent_parity_maxima ((∏ k ∈ Finset.range k, ∑ i ∈ Finset.range (k+3), (X : ℕ[X]) ^ Nat.nth Nat.Prime i)) m posL posU lo' hi'
  rw [← hkn, factor_tail]
  let b : ℕ[X] := (1+X) * (∏ k ∈ Finset.range k, ∑ i ∈ Finset.range (k+3), (X : ℕ[X]) ^ Nat.nth Nat.Prime i)
  change ∃ e : ℕ, (∀ j : ℕ, (X^4*b).coeff j ≤ (X^4*b).coeff e) ∧
    ∀ j : ℕ, (X^4*b).coeff j = (X^4*b).coeff e → j=e
  have hpos : 0 < b.coeff (m+1) := by
    have hs0 : b.coeff 0 < b.coeff (m+1) := hs 0 (by omega)
    exact lt_of_le_of_lt (Nat.zero_le _) hs0
  have hshift (j : ℕ) :
      (X^4*b).coeff j = if 4 ≤ j then b.coeff (j-4) else 0 :=
    Polynomial.coeff_X_pow_mul' b 4 j
  have hm4 : 4 ≤ m+5 := by omega
  have hmsub : m+5-4=m+1 := by omega
  have hm : (X^4*b).coeff (m+5) = b.coeff (m+1) := by
    rw [hshift, if_pos hm4, hmsub]
  have hlt (j : ℕ) (hj : j ≠ m+5) :
      (X^4*b).coeff j < (X^4*b).coeff (m+5) := by
    rw [hm, hshift]
    split_ifs with hj4
    · exact hs (j-4) (by omega)
    · exact hpos
  refine ⟨m+5, ?_, ?_⟩
  · intro j
    by_cases hj : j=m+5
    · simp [hj]
    · exact (hlt j hj).le
  · intro j hj
    by_contra hne
    exact (ne_of_lt (hlt j hne)) hj

end OMA.R_oeis_a359337_R1
