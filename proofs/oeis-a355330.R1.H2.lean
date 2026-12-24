import OMAReductions.R_oeis_a355330_R1

/-!
For the complement question in J. Sándor, *On Vandiver's arithmetical function – I*
(2021), Conjecture 2, it suffices to consider exponents that are powers of two. A persistent
Vandiver inequality would force the divisor count of consecutive products of
Fermat numbers to grow by squaring at each step. The prime factors of the next
Fermat number are too large to sustain this growth.
-/

namespace SandorComplement

open Finset OMA.S_oeis_a355330

def tau (n : ℕ) : ℕ := n.divisors.card

theorem compare_counts {a b : ℕ} (hab : b = a + 2) (hb : 5 ≤ b) (h : vandiver (b - 2) ≤ vandiver b) :
    tau a ≤ 4 * tau b := by
  subst hab
  refine (Nat.pow_le_pow_iff_right (by omega : 1 < a)).1 ?_
  calc
    _ ≤ ∏ d ∈ a.divisors, (d + 1) * (a / d + 1) := pow_card_le_prod _ _ _ fun d hd => by
      nlinarith [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
    _ = vandiver a ^ 2 := by rw [prod_mul_distrib, Nat.prod_div_divisors a (· + 1), sq]; rfl
    _ ≤ ((a ^ 2) ^ tau (a + 2)) ^ 2 :=
      Nat.pow_le_pow_left (h.trans (prod_le_pow_card _ _ _ fun _ h => by nlinarith [Nat.divisor_le h])) 2
    _ = _ := by ring

def minus (r : ℕ) := ∏ i ∈ range r, (2 ^ 2 ^ i + 1)

theorem pair_eq (r : ℕ) : 2 ^ 2 ^ r + 1 = minus r + 2 :=
  Nat.fermatNumber_eq_prod_add_two r

theorem counts_succ (r : ℕ) : tau (minus (r + 1)) = tau (minus r) * tau (2 ^ 2 ^ r + 1) := by
  rw [minus, prod_range_succ]
  exact Nat.Coprime.card_divisors_mul (Nat.Coprime.prod_left fun i hi =>
    Nat.coprime_fermatNumber_fermatNumber (mem_range.1 hi).ne)

theorem fermat_count (r : ℕ) (hr : 1 < r) : tau (2 ^ 2 ^ r + 1) ^ r ≤ 2 ^ 2 ^ r + 1 := by
  rw [tau, Nat.card_divisors (by positivity), ← prod_pow]
  refine le_trans (prod_le_prod' fun p hp => ?_) (Nat.prod_primeFactors_pow_factorization (by positivity)).ge
  have pp := Nat.prime_of_mem_primeFactors hp
  obtain ⟨_ | k, rfl⟩ := Nat.fermat_primeFactors_one_lt r p hr pp (Nat.dvd_of_mem_primeFactors hp)
  · norm_num at pp
  exact (Nat.pow_le_pow_left Nat.lt_two_pow_self r).trans ((pow_right_comm ..).trans_le
    (Nat.pow_le_pow_left (by ring_nf; omega) _))

theorem dips (S : ℕ) (hS : 3 ≤ S) : ∃ r ≥ S, vandiver (2 ^ 2 ^ r + 1) < vandiver (2 ^ 2 ^ r - 1) := by
  by_contra! h
  have next (j : ℕ) (hj : 4 * 2 ^ 2 ^ j ≤ tau (minus (S + j))) : 2 ^ 2 ^ j ≤ tau (2 ^ 2 ^ (S + j) + 1) := by
    have := compare_counts (pair_eq _) (Nat.fermatNumber_mono (by omega : 1 ≤ S + j)) (h _ (by omega))
    omega
  have growth (j : ℕ) : 4 * 2 ^ 2 ^ j ≤ tau (minus (S + j)) := by
    induction j with
    | zero => exact (by decide +kernel : 8 ≤ tau (minus 3)).trans (card_le_card (Nat.divisors_subset_of_dvd
        (prod_ne_zero_iff.2 fun i _ => by positivity) (prod_dvd_prod_of_subset _ _ _ (range_subset_range.2 hS))))
    | succ j ih =>
      rw [← add_assoc, counts_succ]
      exact (Nat.mul_le_mul ih (next j ih)).trans_eq' (by ring)
  obtain ⟨j, hj⟩ : ∃ j, 2 ^ S < S + j := ⟨2 ^ S, by omega⟩
  have h1 := (Nat.pow_le_pow_left (next j (growth j)) (S + j)).trans (fermat_count (S + j) (by omega))
  have h2 := Nat.pow_le_pow_right two_pos (show 2 ^ (S + j) < 2 ^ j * (S + j) by rw [pow_add, mul_comm]; gcongr)
  rw [pow_succ, pow_mul] at h2
  have := Nat.one_lt_two_pow (n := 2 ^ (S + j)) (by positivity)
  omega

end SandorComplement

theorem OMA.solution : OMA.R_oeis_a355330_R1.H2 := by
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨r, hr, h⟩ := SandorComplement.dips (N + 3) (by omega)
  exact ⟨2 ^ r, ⟨Nat.two_pow_pos r, lt_asymm h⟩, by have := @Nat.lt_two_pow_self r; omega⟩
