import OMAStatements.S_oeis_a362450

/-!
The absolute differences of the divisor counts agree in characteristic two
with ordinary forward differences. Thus the parity of the first column can
be computed directly from the initial row. Controlling the second column
then gives an equivalent test for the leading terms to be binary.
-/

namespace OMA.R_oeis_a362450_R2

open Finset OMA.S_oeis_a362450

private theorem abs_cast (a b : ℕ) :
    (((a : ℤ) - b).natAbs : ZMod 2) = (a : ZMod 2) - b := by
  rw [CharTwo.sub_eq_add (a : ZMod 2) (b : ZMod 2), ← Nat.cast_add,
    ZMod.natCast_eq_natCast_iff']
  omega

private theorem row_eq (n : ℕ) :
    (fun k => (T n k : ZMod 2)) =
      (fwdDiff (1 : ℕ))^[n] (fun k : ℕ => ((k+1).divisors.card : ZMod 2)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    funext k
    exact abs_cast _ _

/-- The parity of every entry as a binomial sum in the original row. -/
theorem binomial_parity (n k : ℕ) :
    (T n k : ZMod 2) = ∑ j ∈ range (n+1),
      (n.choose j : ZMod 2) * ((k+j+1).divisors.card : ZMod 2) := by
  have h := congrFun (row_eq n) k
  rw [fwdDiff_iter_eq_sum_shift] at h
  simpa [zsmul_eq_mul, CharTwo.neg_eq] using h

/-- At dyadic row offsets, only the two endpoints survive modulo two. -/
theorem dyadic_parity (s n k : ℕ) :
    (T (n + 2^s) k : ZMod 2) = (T n k : ZMod 2) + T n (k + 2^s) := by
  induction s generalizing n k with
  | zero =>
    simp [T, CharTwo.sub_eq_add, add_comm]
  | succ s ih =>
    rw [pow_succ, Nat.mul_two, ← Nat.add_assoc, ih, ih, ih]
    rw [Nat.add_assoc]
    have h := CharTwo.add_self_eq_zero (T n (k+2^s) : ZMod 2)
    linear_combination h

private theorem square_of_odd_count {m : ℕ} (hm : m ≠ 0)
    (h : (m.divisors.card : ZMod 2) ≠ 0) : IsSquare m := by
  rw [Nat.card_divisors hm, Nat.cast_prod] at h
  rw [← Nat.prod_factorization_pow_eq_self hm, Finsupp.prod]
  apply Finset.isSquare_prod
  intro p hp
  apply Even.isSquare_pow
  by_contra he
  have ho : Odd (m.factorization p) := Nat.not_even_iff_odd.mp he
  apply h
  apply Finset.prod_eq_zero (i := p) (by simpa using hp)
  rw [Nat.cast_add, Nat.cast_one, ho.natCast_zmod_two]
  decide

private theorem count_parity (m : ℕ) (hm : m ≠ 0) :
    (m.divisors.card : ZMod 2) = if IsSquare m then 1 else 0 := by
  split_ifs with hs
  · obtain ⟨a, rfl⟩ := (isSquare_iff_exists_sq _).mp hs
    rw [Nat.card_divisors hm, Nat.cast_prod]
    apply Finset.prod_eq_one
    intro p _
    simp [Nat.factorization_pow, Finsupp.smul_apply, two_mul, CharTwo.add_self_eq_zero]
  · by_contra hn
    exact hs (square_of_odd_count hm hn)

/-- In the binomial sum it suffices to retain the square indices. -/
theorem square_parity (n k : ℕ) :
    (T n k : ZMod 2) = ∑ j ∈ range (n+1),
      if IsSquare (k+j+1) then (n.choose j : ZMod 2) else 0 := by
  rw [binomial_parity]
  apply sum_congr rfl
  intro j _
  rw [count_parity _ (by omega)]
  split_ifs <;> simp

private theorem powTwo_succ_square {s : ℕ} (h : IsSquare (2^s + 1 : ℕ)) : s = 3 := by
  obtain ⟨a, ha⟩ := h
  have ha2 : 2 ≤ a := by
    have := Nat.one_le_two_pow (n := s)
    nlinarith
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha2
  have eqn : (b+1)*(b+3) = 2^s := by nlinarith
  have half (k : ℕ) (hk : k ∣ 2^s) : k ≤ 2 ∨ 4 ∣ k := by
    obtain ⟨t, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hk
    rcases t with _ | _ | t
    · decide
    · decide
    · right
      exact ⟨2^t, by ring⟩
  have h₁ := half (b+1) (eqn ▸ Nat.dvd_mul_right _ _)
  have h₂ := half (b+3) (eqn ▸ Nat.dvd_mul_left _ _)
  have hb : b = 1 := by omega
  subst b
  apply Nat.pow_right_injective (by decide : 2 ≤ 2)
  simpa using eqn.symm

/-- Every power-of-two row other than the eighth starts with an odd number. -/
theorem odd_dyadic (s : ℕ) (hs : s ≠ 3) : Odd (T (2^s) 0) := by
  have he : (((2^s+1).divisors.card : ℕ) : ZMod 2) = 0 := by
    by_contra hn
    exact hs (powTwo_succ_square (square_of_odd_count (by positivity) hn))
  apply ZMod.natCast_eq_one_iff_odd.mp
  simpa [T, he] using dyadic_parity s 0 0

theorem eighth_row : T 8 0 = 0 := by decide +kernel

/-- A bound for the column immediately to the right of the leading terms. -/
def H1 : Prop := ∀ n : ℕ, T n 1 ≤ 2

/-- If the second entry is two, the binomial sum from the original row is odd. -/
def H2 : Prop := ∀ n : ℕ, T n 1 = 2 →
  (∑ j ∈ range (n+1), if IsSquare (j+1) then (n.choose j : ZMod 2) else 0) = 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a362450.main := by
  intro bound parity n
  induction n with
  | zero => decide
  | succ n ih =>
    have h := bound n
    by_cases two : T n 1 = 2
    · have hodd : Odd (T n 0) := ZMod.natCast_eq_one_iff_odd.mp
        ((square_parity n 0).trans (by simpa using parity n two))
      obtain ⟨a, ha⟩ := hodd
      simp only [T, zero_add]
      omega
    · simp only [T, zero_add]
      omega

/-- Both proposed hypotheses are necessary as well. -/
theorem converse (h : ∀ n, T n 0 ≤ 1) : H1 ∧ H2 := by
  have adj (n : ℕ) := h (n+1)
  simp only [T, zero_add] at adj
  constructor
  · intro n
    have := h n
    have := adj n
    omega
  · intro n htwo
    have := h n
    have := adj n
    have hone : T n 0 = 1 := by omega
    simpa [hone] using (square_parity n 0).symm

end OMA.R_oeis_a362450_R2
