import OMAReductions.R_oeis_a208884_R1

/-!
# oeis-a208884.R1.H2.R2: Two-step odd-index reduction and 2-adic preimage characterization

Unlike R1 (which replays a finite orbit window up to n = 19969 to cover most odd targets in
305..601), this reduction proves inside `main` the exact parity and 2-adic structure of A208884:

* `a n` is positive and odd for every `n ≥ 1`.
* At every even index `2 * j` (`j ≥ 1`), `a (2 * j - 1) + 2 * j` is already odd, so no factor of 2
  is removed: `a (2 * j) = a (2 * j - 1) + 2 * j`.
* At every odd index `2 * j + 1` (`j ≥ 1`), `a (2 * j + 1) = oddPart (a (2 * j - 1) + 4 * j + 1)`.
* Consequently, for any odd `m` and any `j ≥ 1`, `k ≥ 1`:
  `a (2 * j - 1) + 4 * j + 1 = 2 ^ k * m → a (2 * j + 1) = m`.

It then splits the 2-adic preimage condition for odd `m > 303` into three disjoint arithmetic
classes:
* `H1`: odd primes `p > 303`
* `H2`: odd composites `m > 303` with `m % 4 = 1`
* `H3`: odd composites `m > 303` with `m % 4 = 3`
-/

namespace OMA.R_oeis_a208884_R1_H2_R2

open OMA.S_oeis_a208884

private lemma oddPart_of_odd {x : ℕ} (hx : Odd x) : oddPart x = x := by
  have hnd : ¬ 2 ∣ x := fun hd => Nat.not_even_iff_odd.mpr hx (even_iff_two_dvd.mpr hd)
  simp [oddPart, padicValNat.eq_zero_of_not_dvd hnd]

private lemma oddPart_two_pow_mul {k m : ℕ} (hm : Odd m) :
    oddPart (2 ^ k * m) = m := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hm0 : m ≠ 0 := by obtain ⟨r, rfl⟩ := hm; omega
  have hnd : ¬ 2 ∣ m := fun hd => Nat.not_even_iff_odd.mpr hm (even_iff_two_dvd.mpr hd)
  have hval : padicValNat 2 (2 ^ k * m) = k := by
    rw [padicValNat.mul (pow_ne_zero k (by decide : (2 : ℕ) ≠ 0)) hm0,
      padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hnd, add_zero]
  unfold oddPart
  rw [hval, Nat.mul_div_cancel_left m (pow_pos (by decide : 0 < 2) k)]

private lemma odd_oddPart {x : ℕ} (hx : 0 < x) : Odd (oddPart x) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdiv : 2 ^ padicValNat 2 x ∣ x := pow_padicValNat_dvd
  have hne : ¬ 2 ∣ oddPart x := by
    intro h2
    have hmul : 2 ^ (padicValNat 2 x + 1) ∣ x := by
      have hx' : x = 2 ^ padicValNat 2 x * oddPart x := (Nat.mul_div_cancel' hdiv).symm
      rw [pow_succ]
      conv_rhs => rw [hx']
      exact Nat.mul_dvd_mul_left _ h2
    have hle := (padicValNat_dvd_iff_le (Nat.ne_of_gt hx)).mp hmul
    omega
  exact Nat.not_even_iff_odd.mp (fun he => hne (even_iff_two_dvd.mp he))

private lemma a_pos_and_odd (n : ℕ) : 0 < a n ∧ Odd (a n) := by
  induction n with
  | zero => exact ⟨by decide, by decide⟩
  | succ k ih =>
    cases k with
    | zero => exact ⟨by decide, by decide⟩
    | succ r =>
      have hpos : 0 < a (r + 1) + (r + 2) := by
        have := ih.1
        omega
      have hodd : Odd (oddPart (a (r + 1) + (r + 2))) := odd_oddPart hpos
      have hpos' : 0 < oddPart (a (r + 1) + (r + 2)) := by
        obtain ⟨t, ht⟩ := hodd; omega
      exact ⟨hpos', hodd⟩

private lemma a_even_step {j : ℕ} (hj : 1 ≤ j) : a (2 * j) = a (2 * j - 1) + 2 * j := by
  have heq : 2 * j = (2 * j - 2) + 2 := by omega
  have heq1 : (2 * j - 2) + 1 = 2 * j - 1 := by omega
  have hdef : a (2 * j) = oddPart (a (2 * j - 1) + 2 * j) := by
    rw [heq]
    change oddPart (a ((2 * j - 2) + 1) + ((2 * j - 2) + 2)) = _
    rw [heq1, ← heq]
  rw [hdef]
  have hodd_prev : Odd (a (2 * j - 1)) := (a_pos_and_odd (2 * j - 1)).2
  have hodd_sum : Odd (a (2 * j - 1) + 2 * j) := by
    obtain ⟨t, ht⟩ := hodd_prev
    exact ⟨t + j, by omega⟩
  exact oddPart_of_odd hodd_sum

private lemma a_odd_step {j : ℕ} (hj : 1 ≤ j) :
    a (2 * j + 1) = oddPart (a (2 * j - 1) + 4 * j + 1) := by
  have heq : 2 * j + 1 = (2 * j - 1) + 2 := by omega
  have heq1 : (2 * j - 1) + 1 = 2 * j := by omega
  have hdef : a (2 * j + 1) = oddPart (a (2 * j) + (2 * j + 1)) := by
    rw [heq]; change oddPart (a ((2 * j - 1) + 1) + ((2 * j - 1) + 2)) = _; rw [heq1]
  rw [hdef, a_even_step hj]
  congr 1
  omega

private lemma exists_of_two_adic_preimage {m : ℕ} (hm : Odd m)
    (h : ∃ j k : ℕ, 1 ≤ j ∧ 1 ≤ k ∧ a (2 * j - 1) + 4 * j + 1 = 2 ^ k * m) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  obtain ⟨j, k, hj, _, heq⟩ := h
  refine ⟨2 * j + 1, by omega, ?_⟩
  rw [a_odd_step hj, heq, oddPart_two_pow_mul hm]

/-- Every odd prime `p > 303` admits an odd-step 2-adic preimage `a (2j-1) + 4j + 1 = 2^k * p`. -/
def H1 : Prop :=
  ∀ p : ℕ, 303 < p → Nat.Prime p →
    ∃ j k : ℕ, 1 ≤ j ∧ 1 ≤ k ∧ OMA.S_oeis_a208884.a (2 * j - 1) + 4 * j + 1 = 2 ^ k * p

/-- Every composite odd `m > 303` with `m % 4 = 1` admits an odd-step 2-adic preimage. -/
def H2 : Prop :=
  ∀ m : ℕ, 303 < m → ¬ Nat.Prime m → m % 4 = 1 →
    ∃ j k : ℕ, 1 ≤ j ∧ 1 ≤ k ∧ OMA.S_oeis_a208884.a (2 * j - 1) + 4 * j + 1 = 2 ^ k * m

/-- Every composite odd `m > 303` with `m % 4 = 3` admits an odd-step 2-adic preimage. -/
def H3 : Prop :=
  ∀ m : ℕ, 303 < m → ¬ Nat.Prime m → m % 4 = 3 →
    ∃ j k : ℕ, 1 ≤ j ∧ 1 ≤ k ∧ OMA.S_oeis_a208884.a (2 * j - 1) + 4 * j + 1 = 2 ^ k * m

theorem main : H1 → H2 → H3 → OMA.R_oeis_a208884_R1.H2 := by
  intro h1 h2 h3 m hm hodd
  by_cases hp : Nat.Prime m
  · exact exists_of_two_adic_preimage hodd (h1 m hm hp)
  · obtain ⟨t, ht⟩ := hodd
    have hmod : m % 4 = 1 ∨ m % 4 = 3 := by omega
    rcases hmod with hmod1 | hmod3
    · exact exists_of_two_adic_preimage ⟨t, ht⟩ (h2 m hm hp hmod1)
    · exact exists_of_two_adic_preimage ⟨t, ht⟩ (h3 m hm hp hmod3)

end OMA.R_oeis_a208884_R1_H2_R2
