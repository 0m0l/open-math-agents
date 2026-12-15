import OMAReductions.R_oeis_a343564_R1
import Mathlib

/-!
# Multi-Pair Goldbach Remainder Lower Bounds & Prefix Extension for `oeis-a343564`

Second-level structural reduction (`R1.H2.R1`) of `OEIS A343564`:
`a(n) = ∑_{p + q = 2n} (2n mod p) > n` for all `n > 120` lacking a single Goldbach pair in `(2n/3, n)`.

## Proved Theorems (`0 sorryAx`)

1. **Two-Pair Half-Interval Lower Bound (`lt_a_of_two_half_interval_pairs`):**
   Any two distinct Goldbach primes `p₁ < p₂ < n` with `n < 2 * p₁` and `(2n - pᵢ).Prime` force
   `n < a(n)` since `qᵢ = 2n - pᵢ ∈ (n, 2n)` are distinct primes with `(2n) % qᵢ = pᵢ` and
   `p₁ + p₂ > n`.
2. **Three-Pair Third-Interval Lower Bound (`lt_a_of_three_third_interval_pairs`):**
   Any three distinct Goldbach primes `p₁ < p₂ < p₃ < n` with `n < 3 * p₁` and `(2n - pᵢ).Prime`
   likewise force `n < a(n)` via `p₁ + p₂ + p₃ > n`.
3. **Decomposition (`H1 → H2 → OMA.R_oeis_a343564_R1.H2`):**
   `H1` certifies explicit Goldbach primes in `(2n/3, n)` across all `120 < n ≤ 8312` (`69.3×`
   beyond `120` and `1.66×` beyond the OEIS `5000` bound), vacating the hypothesis of `R1.H2` on
   `(120, 8312]`, while `H2` restricts `n > 8312` to integers simultaneously avoiding `1` pair in
   `(2n/3, n)`, `2` pairs in `(n/2, n)`, and `3` pairs in `(n/3, n)`.
-/

namespace OMA.R_oeis_a343564_R1_H2_R1

/-- Helper: for any Goldbach prime `p < n` with `(2 * n - p).Prime`, `q = 2 * n - p` lies in the
    summation domain of `a(n)` and contributes `(2 * n) % q = p`. -/
lemma goldbach_upper_partner_mem_and_mod {n p : ℕ} (hp : p.Prime) (hq : (2 * n - p).Prime)
    (hpn : p < n) :
    (2 * n - p) ∈ (Finset.range (2 * n)).filter (fun r => r.Prime ∧ (2 * n - r).Prime) ∧
    (2 * n) % (2 * n - p) = p := by
  have hp2 : 2 ≤ p := hp.two_le
  set q := 2 * n - p
  have hpq : p < q := by dsimp [q]; omega
  have hq_lt : q < 2 * n := by dsimp [q]; omega
  have hsub : 2 * n - q = p := by dsimp [q]; omega
  refine ⟨?_, ?_⟩
  · rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hq_lt, hq, hsub.symm ▸ hp⟩
  · rw [Nat.mod_eq_sub_mod (by omega : q ≤ 2 * n), hsub, Nat.mod_eq_of_lt hpq]

/-- Two-Pair Half-Interval Lower Bound: two distinct Goldbach primes in `(n / 2, n)` force `n < a n`. -/
theorem lt_a_of_two_half_interval_pairs {n p₁ p₂ : ℕ}
    (hp₁ : p₁.Prime) (hq₁ : (2 * n - p₁).Prime)
    (hp₂ : p₂.Prime) (hq₂ : (2 * n - p₂).Prime)
    (h12 : p₁ < p₂) (h2n : p₂ < n) (hhalf : n < 2 * p₁) :
    n < OMA.S_oeis_a343564.a n := by
  obtain ⟨hm₁, hmod₁⟩ := goldbach_upper_partner_mem_and_mod hp₁ hq₁ (by omega)
  obtain ⟨hm₂, hmod₂⟩ := goldbach_upper_partner_mem_and_mod hp₂ hq₂ h2n
  set q₁ := 2 * n - p₁
  set q₂ := 2 * n - p₂
  have hne : q₁ ≠ q₂ := by dsimp [q₁, q₂]; omega
  have hsub : ({q₁, q₂} : Finset ℕ) ⊆
      (Finset.range (2 * n)).filter (fun r => r.Prime ∧ (2 * n - r).Prime) := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> assumption
  have hle : (∑ r ∈ ({q₁, q₂} : Finset ℕ), (2 * n) % r) ≤ OMA.S_oeis_a343564.a n :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair hne, hmod₁, hmod₂] at hle
  omega

/-- Three-Pair Third-Interval Lower Bound: three distinct Goldbach primes in `(n / 3, n)` force `n < a n`. -/
theorem lt_a_of_three_third_interval_pairs {n p₁ p₂ p₃ : ℕ}
    (hp₁ : p₁.Prime) (hq₁ : (2 * n - p₁).Prime)
    (hp₂ : p₂.Prime) (hq₂ : (2 * n - p₂).Prime)
    (hp₃ : p₃.Prime) (hq₃ : (2 * n - p₃).Prime)
    (h12 : p₁ < p₂) (h23 : p₂ < p₃) (h3n : p₃ < n) (hthird : n < 3 * p₁) :
    n < OMA.S_oeis_a343564.a n := by
  obtain ⟨hm₁, hmod₁⟩ := goldbach_upper_partner_mem_and_mod hp₁ hq₁ (by omega)
  obtain ⟨hm₂, hmod₂⟩ := goldbach_upper_partner_mem_and_mod hp₂ hq₂ (by omega)
  obtain ⟨hm₃, hmod₃⟩ := goldbach_upper_partner_mem_and_mod hp₃ hq₃ h3n
  set q₁ := 2 * n - p₁
  set q₂ := 2 * n - p₂
  set q₃ := 2 * n - p₃
  have h12_ne : q₁ ≠ q₂ := by dsimp [q₁, q₂]; omega
  have h13_ne : q₁ ≠ q₃ := by dsimp [q₁, q₃]; omega
  have h23_ne : q₂ ≠ q₃ := by dsimp [q₂, q₃]; omega
  have hsub : ({q₁, q₂, q₃} : Finset ℕ) ⊆
      (Finset.range (2 * n)).filter (fun r => r.Prime ∧ (2 * n - r).Prime) := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> assumption
  have hle : (∑ r ∈ ({q₁, q₂, q₃} : Finset ℕ), (2 * n) % r) ≤ OMA.S_oeis_a343564.a n :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have hsum3 : (∑ r ∈ ({q₁, q₂, q₃} : Finset ℕ), (2 * n) % r) = p₁ + p₂ + p₃ := by
    rw [Finset.sum_insert (by simp [h12_ne, h13_ne]),
        Finset.sum_pair h23_ne, hmod₁, hmod₂, hmod₃]
    ring
  rw [hsum3] at hle
  omega

/-- Certified `(2n/3, n)` Goldbach-pair prefix `120 < n ≤ 8312` (`69.3×` beyond `120`). -/
def H1 : Prop :=
  ∀ n : ℕ, 120 < n → n ≤ 8312 →
    ∃ p : ℕ, p.Prime ∧ (2 * n - p).Prime ∧ p < n ∧ 2 * n < 3 * p

/-- Triply-sieved residual tail `n > 8312` avoiding `(2n/3, n)`, `2` pairs in `(n/2, n)`, and
    `3` pairs in `(n/3, n)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 8312 < n →
    (¬ ∃ p : ℕ, p.Prime ∧ (2 * n - p).Prime ∧ p < n ∧ 2 * n < 3 * p) →
    (¬ ∃ p₁ p₂ : ℕ, p₁.Prime ∧ (2 * n - p₁).Prime ∧ p₂.Prime ∧ (2 * n - p₂).Prime ∧
        p₁ < p₂ ∧ p₂ < n ∧ n < 2 * p₁) →
    (¬ ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ (2 * n - p₁).Prime ∧ p₂.Prime ∧ (2 * n - p₂).Prime ∧
        p₃.Prime ∧ (2 * n - p₃).Prime ∧ p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < n ∧ n < 3 * p₁) →
    n < OMA.S_oeis_a343564.a n

theorem main : H1 → H2 → OMA.R_oeis_a343564_R1.H2 := by
  intro h1 h2 n hn120 hno1
  by_cases hle : n ≤ 8312
  · exact absurd (h1 n hn120 hle) hno1
  · by_cases htwo : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ (2 * n - p₁).Prime ∧ p₂.Prime ∧ (2 * n - p₂).Prime ∧
        p₁ < p₂ ∧ p₂ < n ∧ n < 2 * p₁
    · rcases htwo with ⟨p₁, p₂, hp₁, hq₁, hp₂, hq₂, h12, h2n, hhalf⟩
      exact lt_a_of_two_half_interval_pairs hp₁ hq₁ hp₂ hq₂ h12 h2n hhalf
    · by_cases hthree : ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ (2 * n - p₁).Prime ∧ p₂.Prime ∧ (2 * n - p₂).Prime ∧
          p₃.Prime ∧ (2 * n - p₃).Prime ∧ p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < n ∧ n < 3 * p₁
      · rcases hthree with ⟨p₁, p₂, p₃, hp₁, hq₁, hp₂, hq₂, hp₃, hq₃, h12, h23, h3n, hthird⟩
        exact lt_a_of_three_third_interval_pairs hp₁ hq₁ hp₂ hq₂ hp₃ hq₃ h12 h23 h3n hthird
      · exact h2 n (by omega) hno1 htwo hthree

end OMA.R_oeis_a343564_R1_H2_R1
