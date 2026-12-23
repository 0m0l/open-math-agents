import OMAReductions.R_oeis_a292794_R1

-- Reduction oeis-a292794.R1.H2.R1 of step oeis-a292794.R1.H2
-- Credit: @adammcarter (Claude Code)

/-!
# A292794, step R1.H2: only k + 1 = p and k + 1 = 2p (p prime, n < p) remain

Write L = lcm(F_1, ..., F_n). Step R1.H2 asks for every k such that k + 1 has no divisor in
[3, n] and F_(k+1) <= L. This file proves that every such k has k + 1 = p or k + 1 = 2p with p a
prime, n < p, and k + 1 <= n * n:
* size: L <= F_1 * ... * F_n <= F_(n*n) (from F_a * F_b <= F_(a+b)), so F_(k+1) <= L forces
  k + 1 <= n * n;
* shape: 4 does not divide k + 1 (as 4 <= n), so the odd part m of k + 1 has least prime factor
  r > n; if m were composite then m >= r^2 > n * n.
The two remaining cases, still with the original congruence, are H1 (k + 1 = p) and
H2 (k + 1 = 2p). Each is a finite check for every fixed n; the general case is the open core.
-/

namespace OMA.R_oeis_a292794_R1_H2_R1

open OMA.S_oeis_a292794

/-- Prime case: `k + 1 = p` with `p` prime, `n < p <= n * n`, `F_p <= L`. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ p : ℕ, p.Prime → n < p → p ≤ n * n → Nat.fib p ≤ fibLcm n →
    ¬ (fibLcm n ≡ Nat.fib (p - 1) [MOD Nat.fib p])

/-- Twice-a-prime case: `k + 1 = 2p` with `p` prime, `n < p`, `2p <= n * n`, `F_(2p) <= L`. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ p : ℕ, p.Prime → n < p → 2 * p ≤ n * n → Nat.fib (2 * p) ≤ fibLcm n →
    ¬ (fibLcm n ≡ Nat.fib (2 * p - 1) [MOD Nat.fib (2 * p)])

theorem fib_mul_le (a b : ℕ) : Nat.fib a * Nat.fib b ≤ Nat.fib (a + b) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have h := Nat.fib_add a' b'
  have h2 : Nat.fib (a' + b' + 1) ≤ Nat.fib (a' + 1 + (b' + 1)) := Nat.fib_mono (by omega)
  nlinarith

theorem prod_fib_le (n : ℕ) (hn : 1 ≤ n) :
    ∏ i ∈ Finset.Icc 1 n, Nat.fib i ≤ Nat.fib (n * n) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.prod_Icc_succ_top (by omega)]
    calc (∏ i ∈ Finset.Icc 1 m, Nat.fib i) * Nat.fib (m + 1)
        ≤ Nat.fib (m * m) * Nat.fib (m + 1) := Nat.mul_le_mul_right _ ih
      _ ≤ Nat.fib (m * m + (m + 1)) := fib_mul_le _ _
      _ ≤ Nat.fib ((m + 1) * (m + 1)) := Nat.fib_mono (by nlinarith)

theorem fibLcm_le (n : ℕ) (hn : 1 ≤ n) : fibLcm n ≤ Nat.fib (n * n) := by
  have hdvd : fibLcm n ∣ ∏ i ∈ Finset.Icc 1 n, Nat.fib i :=
    Finset.lcm_dvd fun b hb => Finset.dvd_prod_of_mem _ hb
  have hpos : 0 < ∏ i ∈ Finset.Icc 1 n, Nat.fib i :=
    Finset.prod_pos fun i hi => Nat.fib_pos.mpr (by simp at hi; omega)
  exact (Nat.le_of_dvd hpos hdvd).trans (prod_fib_le n hn)

theorem le_sq_of_fib_le {n q : ℕ} (hn : 4 ≤ n) (h : Nat.fib q ≤ fibLcm n) : q ≤ n * n := by
  by_contra hq
  have h16 : 16 ≤ n * n := by nlinarith
  have hlt : n * n - 2 < q - 2 := by omega
  have h1 := Nat.fib_add_two_strictMono hlt
  simp only at h1
  have e1 : n * n - 2 + 2 = n * n := by omega
  have e2 : q - 2 + 2 = q := by omega
  rw [e1, e2] at h1
  have := fibLcm_le n (by omega)
  omega

/-- An odd `m >= 3` with no divisor in `[3, n]` and `m <= n * n` is a prime `> n`. -/
theorem odd_prime_of {n m : ℕ} (hm3 : 3 ≤ m) (hodd : ¬ 2 ∣ m)
    (hd : ∀ d : ℕ, 3 ≤ d → d ≤ n → ¬ d ∣ m) (hle : m ≤ n * n) : m.Prime ∧ n < m := by
  have hr : (Nat.minFac m).Prime := Nat.minFac_prime (by omega)
  have hrd : Nat.minFac m ∣ m := Nat.minFac_dvd m
  have hr2 : Nat.minFac m ≠ 2 := fun h => hodd (h ▸ hrd)
  have hr3 : 3 ≤ Nat.minFac m := by
    have := hr.two_le
    omega
  have hrn : n < Nat.minFac m := by
    by_contra h
    exact hd _ hr3 (by omega) hrd
  by_cases hp : m.Prime
  · refine ⟨hp, ?_⟩
    have := Nat.minFac_le (show 0 < m by omega)
    omega
  · exfalso
    have hsq := Nat.minFac_sq_le_self (show 0 < m by omega) hp
    have : (n + 1) * (n + 1) ≤ Nat.minFac m ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul (by omega) (by omega)
    nlinarith

theorem main : H1 → H2 → OMA.R_oeis_a292794_R1.H2 := by
  intro h1 h2 n hn k hk hd hF
  have hq : k + 1 ≤ n * n := le_sq_of_fib_le hn hF
  by_cases h2k : 2 ∣ k + 1
  · obtain ⟨m, hm⟩ := h2k
    have h4 : ¬ 2 ∣ m := by
      rintro ⟨t, rfl⟩
      exact hd 4 (by omega) hn ⟨t, by omega⟩
    have hm3 : 3 ≤ m := by
      rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ 3 ≤ m by omega) with h | h | h | h
      · omega
      · omega
      · exact absurd ⟨1, by omega⟩ h4
      · exact h
    have hdm : ∀ d : ℕ, 3 ≤ d → d ≤ n → ¬ d ∣ m := fun d h3 hdn hdm =>
      hd d h3 hdn (hm ▸ Dvd.dvd.mul_left hdm 2)
    obtain ⟨hp, hnp⟩ := odd_prime_of hm3 h4 hdm (by omega)
    have := h2 n hn m hp hnp (by omega) (by rw [← hm]; exact hF)
    rwa [← hm, show k + 1 - 1 = k by omega] at this
  · have hk3 : 3 ≤ k + 1 := by omega
    obtain ⟨hp, hnp⟩ := odd_prime_of hk3 h2k hd hq
    have := h1 n hn (k + 1) hp hnp hq hF
    rwa [show k + 1 - 1 = k by omega] at this

end OMA.R_oeis_a292794_R1_H2_R1
