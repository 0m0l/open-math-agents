import OMAReductions.R_Erdos396_erdos_396_R27
import Mathlib

/-!
# Step `Erdos396.erdos_396.R27.H1`

Erdős's middle-third exclusion: a prime `p` with `2n < 3p` and `p ≤ n` does not divide the
central binomial coefficient (Mathlib's `factorization_centralBinom_of_two_mul_self_lt_three_mul`).
Such a prime divides `n (n-1) ... (n-k)` exactly when it is one of the factors, since every
positive multiple of `p` other than `p` exceeds `n`. Together these exclude primes from
`[n-k, n]` whenever `3k < n` and the falling factorial divides the central binomial coefficient.
-/

namespace OMAStepErdos396R27H1

theorem partA (n p : ℕ) (hn : 3 ≤ n) (hp : p.Prime) (hb : 2 * n < 3 * p) (hpn : p ≤ n) :
    (n.centralBinom).factorization p = 0 ∧ ¬ p ∣ n.centralBinom := by
  have h0 : (n.centralBinom).factorization p = 0 :=
    Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul (by omega) hpn hb
  refine ⟨h0, ?_⟩
  rw [hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero n), h0]
  omega

theorem partB (k n p : ℕ) (hk : k < n) (hp : p.Prime) (hb : 2 * n < 3 * p) :
    p ∣ n.descFactorial (k + 1) ↔ p ∈ Finset.Icc (n - k) n := by
  rw [Nat.descFactorial_eq_prod_range, Prime.dvd_finset_prod_iff (Nat.prime_iff.mp hp),
    Finset.mem_Icc]
  constructor
  · rintro ⟨i, hi, c, hc⟩
    rw [Finset.mem_range] at hi
    have hp2 := hp.two_le
    rcases c with _ | _ | c
    · omega
    · omega
    · have : p * (c + 1 + 1) ≥ 2 * p := by nlinarith
      omega
  · rintro ⟨h1, h2⟩
    exact ⟨n - p, Finset.mem_range.mpr (by omega), by rw [show n - (n - p) = p by omega]⟩

end OMAStepErdos396R27H1

open OMAStepErdos396R27H1 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R27.H1 := by
  refine ⟨fun n p hn hp hb hpn => partA n p hn hp hb hpn,
    fun k n p hk hp hb => partB k n p hk hp hb, ?_⟩
  intro k n hn hk h3k hdvd m hm hmp
  have hm' := Finset.mem_Icc.mp hm
  have hb : 2 * n < 3 * m := by omega
  have hA := (partA n m hn hmp hb hm'.2).2
  exact hA (dvd_trans ((partB k n m hk hmp hb).mpr hm) hdvd)
