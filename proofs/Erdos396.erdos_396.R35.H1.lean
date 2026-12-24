import OMAReductions.R_Erdos396_erdos_396_R35
import Mathlib

/-!
# Step `Erdos396.erdos_396.R35.H1`

With `X = C(2n, n+k+1)`, `E = (n+k+1)(n+k)...(n+1)`, `C = C(2n, n)` and
`D = n(n-1)...(n-k)`, both `X E` and `C D` equal `(2n)! / (n! (n-k-1)!)`, so `X E = C D`.
Hence `D ∣ C ↔ D^2 ∣ X E`. A prime `p > 2k+1` dividing `D` divides a factor in `[n-k, n]`;
a factor of `E` lies in `[n+1, n+k+1]`, at distance between `1` and `2k+1`, so `p ∤ E`, and
`p^2 ∣ D^2 ∣ X E` then gives `p^2 ∣ X`.
-/

namespace OMAStepErdos396R35H1

theorem ident (k n : ℕ) (hk : k < n) :
    (2 * n).choose (n + k + 1) * (n + k + 1).descFactorial (k + 1) =
      n.centralBinom * n.descFactorial (k + 1) := by
  have hE : (n + k + 1 - (k + 1)).factorial * (n + k + 1).descFactorial (k + 1) =
      (n + k + 1).factorial := Nat.factorial_mul_descFactorial (by omega)
  rw [show n + k + 1 - (k + 1) = n by omega] at hE
  have hD : (n - (k + 1)).factorial * n.descFactorial (k + 1) = n.factorial :=
    Nat.factorial_mul_descFactorial (by omega)
  have hX : (2 * n).choose (n + k + 1) * (n + k + 1).factorial *
      (2 * n - (n + k + 1)).factorial = (2 * n).factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  rw [show 2 * n - (n + k + 1) = n - (k + 1) by omega] at hX
  have hC : (2 * n).choose n * n.factorial * (2 * n - n).factorial = (2 * n).factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  rw [show 2 * n - n = n by omega] at hC
  have hF : 0 < n.factorial * (n - (k + 1)).factorial := by positivity
  apply Nat.eq_of_mul_eq_mul_right hF
  have h1 : (2 * n).choose (n + k + 1) * (n + k + 1).descFactorial (k + 1) *
      (n.factorial * (n - (k + 1)).factorial) = (2 * n).factorial := by
    rw [← hX, ← hE]; ring
  have h2 : n.centralBinom * n.descFactorial (k + 1) *
      (n.factorial * (n - (k + 1)).factorial) = (2 * n).factorial := by
    rw [← hC, Nat.centralBinom_eq_two_mul_choose, ← hD]; ring
  rw [h1, h2]

theorem not_both (k n p : ℕ) (hk : k < n) (hp : p.Prime) (hkp : 2 * k + 1 < p)
    (hD : p ∣ n.descFactorial (k + 1)) : ¬ p ∣ (n + k + 1).descFactorial (k + 1) := by
  intro hE
  rw [Nat.descFactorial_eq_prod_range, Prime.dvd_finset_prod_iff (Nat.prime_iff.mp hp)] at hD hE
  obtain ⟨i, hi, hdi⟩ := hD
  obtain ⟨j, hj, hdj⟩ := hE
  rw [Finset.mem_range] at hi hj
  have hsub : p ∣ (n + k + 1 - j) - (n - i) := Nat.dvd_sub hdj hdi
  have hle := Nat.le_of_dvd (by omega) hsub
  omega

end OMAStepErdos396R35H1

open OMAStepErdos396R35H1 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R35.H1 := by
  intro k n hk
  have hid := ident k n hk
  have hDpos : 0 < n.descFactorial (k + 1) := Nat.descFactorial_pos.mpr (by omega)
  refine ⟨hid, ?_, ?_⟩
  · rw [hid, sq]
    exact (Nat.mul_dvd_mul_iff_right hDpos).symm
  · intro p hp hkp hpD
    have hnE := not_both k n p hk hp hkp hpD
    refine ⟨hnE, fun hDC => ?_⟩
    obtain ⟨c, hc⟩ := hDC
    have h1 : p ^ 2 ∣ (2 * n).choose (n + k + 1) * (n + k + 1).descFactorial (k + 1) := by
      rw [hid, hc]
      have h2 : p ^ 2 ∣ n.descFactorial (k + 1) * n.descFactorial (k + 1) := by
        rw [sq]; exact Nat.mul_dvd_mul hpD hpD
      exact h2.trans ⟨c, by ring⟩
    have hcop : Nat.Coprime (p ^ 2) ((n + k + 1).descFactorial (k + 1)) :=
      Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnE)
    exact hcop.dvd_of_dvd_mul_right h1
