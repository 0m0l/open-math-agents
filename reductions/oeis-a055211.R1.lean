import OMAStatements.S_oeis_a055211

/-!
# Prime gaps below primorials

For `n ≥ 3`, every prime divisor of the lesser Fortunate number `a n` is
at least the next prime `Nat.nth Nat.Prime n`. Indeed, a smaller prime
dividing `a n` would also divide the prime `P n - a n`, forcing equality.
Bertrand's postulate applied to `P n / 2 - 1` gives a prime strictly
between the `n`th prime and `P n - 1`, contradicting minimality of `a n`.
Consequently, a composite `a n` must be at least the square of the next
prime. It suffices to find a prime in the corresponding open interval
below `P n - 1`.

Credit: @vika527
-/

namespace OMA.R_oeis_a055211_R1

open OMA.S_oeis_a055211

private theorem admissible {n q : ℕ} (hq : q.Prime) (hlt : q < P n - 1) :
    P n - q ∈ {m : ℕ | 1 < m ∧ m < P n ∧ (P n - m).Prime} := by
  have hqpos := hq.pos
  change 1 < P n - q ∧ P n - q < P n ∧ (P n - (P n - q)).Prime
  rw [show P n - (P n - q) = q by omega]
  exact ⟨by omega, by omega, hq⟩

private theorem a_spec {n : ℕ} (hP : 3 < P n) :
    1 < a n ∧ a n < P n ∧ (P n - a n).Prime :=
  Nat.sInf_mem ⟨_, admissible Nat.prime_two (by omega)⟩

private theorem base : (a 2).Prime := by
  have hP : P 2 = 6 := by
    change primorial (Nat.nth Nat.Prime 1) = 6
    rw [Nat.nth_prime_one_eq_three]
    decide
  have ha := a_spec (n := 2) (by omega)
  have hle : a 2 ≤ 3 := by
    have h := Nat.sInf_le (admissible (n := 2) Nat.prime_three (by omega))
    change a 2 ≤ P 2 - 3 at h
    omega
  have hne : a 2 ≠ 2 := by
    intro he
    rw [he, hP] at ha
    exact (by decide : ¬ Nat.Prime (6 - 2)) ha.2.2
  have he : a 2 = 3 := by omega
  rw [he]
  exact Nat.prime_three

/-- For `n ≥ 3`, the factors `2`, `3`, and the `n`th prime are distinct. -/
private theorem primorial_bound {n : ℕ} (hn : 3 ≤ n) :
    6 * Nat.nth Nat.Prime (n - 1) ≤ P n := by
  let p := Nat.nth Nat.Prime (n - 1)
  have hp : p.Prime := Nat.prime_nth_prime _
  have hpgt : 3 < p := by
    have h := Nat.add_two_le_nth_prime (n - 1)
    change (n - 1) + 2 ≤ p at h
    omega
  change 6 * p ≤ primorial p
  have h6 : 6 ∣ primorial p := by
    rw [← show primorial 3 = 6 by decide]
    exact primorial_dvd_primorial (by omega)
  have hcop : p.Coprime 6 := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    rcases hp.dvd_mul.mp (show p ∣ 2 * 3 from hd) with h | h
    · have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 3) h
      omega
  have hd := hcop.mul_dvd_of_dvd_of_dvd hp.dvd_primorial h6
  simpa only [mul_comm] using Nat.le_of_dvd (primorial_pos p) hd

/-- A small prime divisor would force `P n - a n` to be too small. -/
theorem prime_factor_gt {n q : ℕ} (hn : 3 ≤ n) (hq : q.Prime) (hd : q ∣ a n) :
    Nat.nth Nat.Prime (n - 1) < q := by
  have hP := primorial_bound hn
  have hp := (Nat.prime_nth_prime (n - 1)).two_le
  have hPgt : 3 < P n := by omega
  obtain ⟨r, hr, hrl, hru⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (P n / 2 - 1) (by omega)
  have hrlo : Nat.nth Nat.Prime (n - 1) < r := by omega
  have hrhi : r < P n - 1 := by omega
  have hale : a n ≤ P n - r := Nat.sInf_le (admissible hr hrhi)
  have ha := a_spec hPgt
  by_contra! hle
  have hdiv : q ∣ P n := hq.dvd_primorial_iff.mpr hle
  have hdiff : q ∣ P n - a n := Nat.dvd_sub hdiv hd
  have heq : q = P n - a n := (Nat.prime_dvd_prime_iff_eq hq ha.2.2).mp hdiff
  omega

/-- A composite lesser Fortunate number is at least the square of the next prime. -/
theorem prime_of_lt_next_sq {n : ℕ} (hn : 3 ≤ n)
    (hbound : a n < (Nat.nth Nat.Prime n) ^ 2) : (a n).Prime := by
  have hP := primorial_bound hn
  have hp := (Nat.prime_nth_prime (n - 1)).two_le
  have ha := a_spec (n := n) (by omega)
  by_contra hnp
  have hf : (a n).minFac.Prime := Nat.minFac_prime (by omega)
  have hgt := prime_factor_gt hn hf (Nat.minFac_dvd (a n))
  have hnext : Nat.nth Nat.Prime n ≤ (a n).minFac := by
    by_contra! h
    have h' : (a n).minFac < Nat.nth Nat.Prime ((n - 1) + 1) := by
      simpa only [show n - 1 + 1 = n by omega] using h
    exact (not_le_of_gt hgt) (Nat.le_nth_of_lt_nth_succ h' hf)
  have hsq : (Nat.nth Nat.Prime n) ^ 2 ≤ (a n).minFac ^ 2 :=
    Nat.pow_le_pow_left hnext 2
  exact (not_lt_of_ge (hsq.trans (Nat.minFac_sq_le_self (by omega) hnp))) hbound

private theorem prime_of_gap {n : ℕ} (hn : 3 ≤ n)
    (h : ∃ q : ℕ, q.Prime ∧ P n - (Nat.nth Nat.Prime n) ^ 2 < q ∧ q < P n - 1) :
    (a n).Prime := by
  obtain ⟨q, hq, hlo, hhi⟩ := h
  have hale : a n ≤ P n - q := Nat.sInf_le (admissible hq hhi)
  exact prime_of_lt_next_sq hn (by omega)

/-- A prime in the required interval for the finite range of small indices. -/
def H1 : Prop := ∀ n : ℕ, 3 ≤ n → n ≤ 10 →
  ∃ q : ℕ, q.Prime ∧ P n - (Nat.nth Nat.Prime n) ^ 2 < q ∧ q < P n - 1

/-- The complementary prime-gap bound for all larger indices. -/
def H2 : Prop := ∀ n : ℕ, 10 < n →
  ∃ q : ℕ, q.Prime ∧ P n - (Nat.nth Nat.Prime n) ^ 2 < q ∧ q < P n - 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a055211.main := by
  intro h1 h2 n hn
  by_cases he : n = 2
  · subst n
    exact base
  · by_cases hsmall : n ≤ 10
    · exact prime_of_gap (by omega) (h1 n (by omega) hsmall)
    · exact prime_of_gap (by omega) (h2 n (by omega))

end OMA.R_oeis_a055211_R1
