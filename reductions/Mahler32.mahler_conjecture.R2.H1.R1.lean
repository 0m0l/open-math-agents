import OMAReductions.R_Mahler32_mahler_conjecture_R2

/-
# Reduction of `Mahler32.mahler_conjecture.R2.H1`

Splits `H1` into:
- `H1`: Every positive integer `1 <= g <= 256` hits `3 mod 4` under `T(m) = (3 * m + 1) / 2`
  (directly provable by finite computation).
- `H2`: The remaining range `g >= 257`, enriched with the 2-adic quotient congruence
  `2 ^ K ∣ T^[n] g -> (3 ^ K * (T^[n] g / 2 ^ K)) % 4 != 3` proved unconditionally in `main`.
-/

namespace OMA.R_Mahler32_mahler_conjecture_R2_H1_R1

/-- Every positive integer `1 <= g <= 256` hits `3 mod 4` under the Mahler map `T`. -/
def H1 : Prop :=
  ∀ g : ℕ, 1 ≤ g → g ≤ 256 → ∃ n : ℕ, (fun m => (3 * m + 1) / 2)^[n] g % 4 = 3

/-- No integer `g >= 257` with unbounded 2-adic valuation under `T` can avoid `3 mod 4`,
contain at most 2 odd terms in every 5 consecutive iterates, and satisfy the 2-adic quotient
congruence at every multiple of `2 ^ K`. -/
def H2 : Prop :=
  ∀ g : ℕ, 257 ≤ g →
    (∀ K : ℕ, ∃ n : ℕ, 2 ^ K ∣ (fun m => (3 * m + 1) / 2)^[n] g) →
    (∀ n : ℕ, (fun m => (3 * m + 1) / 2)^[n] g % 4 ≠ 3) →
    (∀ n : ℕ, (Finset.range 5).sum (fun k => (fun m => (3 * m + 1) / 2)^[n + k] g % 2) ≤ 2) →
    (∀ n K : ℕ, 2 ^ K ∣ (fun m => (3 * m + 1) / 2)^[n] g →
      (3 ^ K * ((fun m => (3 * m + 1) / 2)^[n] g / 2 ^ K)) % 4 ≠ 3) →
    False

section

private lemma iterate_mul_two_pow :
    ∀ K q : ℕ, (fun m => (3 * m + 1) / 2)^[K] (2 ^ K * q) = 3 ^ K * q := by
  intro K
  induction K with
  | zero => intro q; simp
  | succ K ih =>
    intro q
    have hpow : 2 ^ (K + 1) * q = 2 * (2 ^ K * q) := by ring
    rw [Function.iterate_succ_apply, hpow]
    have hstep : (3 * (2 * (2 ^ K * q)) + 1) / 2 = 2 ^ K * (3 * q) := by
      have : 3 * (2 * (2 ^ K * q)) + 1 = 2 * (2 ^ K * (3 * q)) + 1 := by ring
      omega
    rw [hstep, ih (3 * q)]
    ring

private lemma iterate_of_two_pow_dvd {m K : ℕ} (h : 2 ^ K ∣ m) :
    (fun x => (3 * x + 1) / 2)^[K] m = 3 ^ K * (m / 2 ^ K) := by
  have hm : m = 2 ^ K * (m / 2 ^ K) := (Nat.mul_div_cancel' h).symm
  conv_lhs => rw [hm]
  exact iterate_mul_two_pow K (m / 2 ^ K)

end

theorem main : H1 → H2 → OMA.R_Mahler32_mahler_conjecture_R2.H1 := by
  intro h1 h2 g hg hv2 hmod4 hsum5
  by_cases hle : g ≤ 256
  · obtain ⟨n, hn⟩ := h1 g hg hle
    exact hmod4 n hn
  · refine h2 g (by omega) hv2 hmod4 hsum5 ?_
    intro n K hdvd
    rw [← iterate_of_two_pow_dvd hdvd, ← Function.iterate_add_apply]
    exact hmod4 (K + n)

end OMA.R_Mahler32_mahler_conjecture_R2_H1_R1
