import FormalConjectures.ErdosProblems.«126»

/-!
# Small/Large Prime-Threshold Decomposition of Erdős Problem 126 (`o(n / log n)`)

Reduces the open bound `f(n) = o(n / log n)` for the extremal function `f` of Erdős Problem 126
(the maximal guaranteed number of distinct prime factors of `∏_{a ≠ b ∈ A} (a + b)` over all
`n`-element sets `A ⊆ ℕ`) by splitting the prime factors of every pairwise-sum product across the
cutoff `y(n) = n / (Nat.log 2 n + 1)`:

1. `H1`: **Prime-Counting Asymptotic below the Cutoff** — the number of primes `p ≤ y(n)` is
   `o(n / log n)` as `n → ∞` (which follows unconditionally from Chebyshev's bound
   `π(x) ≪ x / log x`).
2. `H2`: **Large-Prime-Avoidance Sumset Construction** — for every `ε > 0`, eventually in `n`
   there exists an `n`-element set `A ⊆ ℕ` whose pairwise sums `a + b` (`a ≠ b ∈ A`) contribute at
   most `ε * (n / log n)` distinct prime factors strictly exceeding `y(n)`.

The reduction proves in Lean that every off-diagonal summand `a + b` (`a ≠ b`) is positive, hence
the product `∏ x ∈ A.offDiag, (x.1 + x.2)` is nonzero and its prime factors are contained in the
biUnion of prime factors of individual pairwise sums `a + b`. Splitting this prime-factor set into
`p ≤ y` and `p > y` bounds `f(n)` by the sum of the small-prime count and the large-prime count of
any `n`-element witness `A`, from which `f(n) = o(n / log n)` follows cleanly.
-/

namespace OMA.R_Erdos126_erdos_126_variants_isLittleO_R3

open Filter Asymptotics
open scoped Classical

/-- Prime-counting asymptotic below the threshold `y(n) = n / (Nat.log 2 n + 1)`. -/
def H1 : Prop :=
  (fun n : ℕ =>
    (((Finset.range (n / (Nat.log 2 n + 1) + 1)).filter Nat.Prime).card : ℝ)) =o[atTop]
    (fun n : ℕ => (n : ℝ) / Real.log n)

/-- Existence of `n`-element finite sets whose pairwise sums `a + b` (`a ≠ b`) have arbitrarily
few distinct prime factors strictly larger than `n / (Nat.log 2 n + 1)` relative to `n / log n`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ A : Finset ℕ, A.card = n ∧
      (((A.offDiag.biUnion (fun x => (x.1 + x.2).primeFactors)).filter
        (fun p => n / (Nat.log 2 n + 1) < p)).card : ℝ) ≤
        ε * ((n : ℝ) / Real.log n)

lemma prod_offDiag_add_ne_zero (A : Finset ℕ) :
    (∏ x ∈ A.offDiag, (x.1 + x.2)) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro x hx
  have hne : x.1 ≠ x.2 := (Finset.mem_offDiag.mp hx).2.2
  omega

lemma primeFactors_prod_offDiag_subset (A : Finset ℕ) :
    (∏ x ∈ A.offDiag, (x.1 + x.2)).primeFactors ⊆
      A.offDiag.biUnion (fun x => (x.1 + x.2).primeFactors) := by
  intro p hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ ∏ x ∈ A.offDiag, (x.1 + x.2) := Nat.dvd_of_mem_primeFactors hp
  rcases (hp_prime.prime.dvd_finsetProd_iff _).mp hp_dvd with ⟨x, hx, hpx⟩
  refine Finset.mem_biUnion.mpr ⟨x, hx, Nat.mem_primeFactors.mpr ⟨hp_prime, hpx, ?_⟩⟩
  have hne : x.1 ≠ x.2 := (Finset.mem_offDiag.mp hx).2.2
  omega

lemma primeFactors_offDiag_card_le_split (A : Finset ℕ) (y : ℕ) :
    (∏ x ∈ A.offDiag, (x.1 + x.2)).primeFactors.card ≤
      ((Finset.range (y + 1)).filter Nat.Prime).card +
      ((A.offDiag.biUnion (fun x => (x.1 + x.2).primeFactors)).filter (fun p => y < p)).card := by
  set S := (∏ x ∈ A.offDiag, (x.1 + x.2)).primeFactors
  have hsub : S ⊆
      ((Finset.range (y + 1)).filter Nat.Prime) ∪
      ((A.offDiag.biUnion (fun x => (x.1 + x.2).primeFactors)).filter (fun p => y < p)) := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    by_cases hle : p ≤ y
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp_prime⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, by omega⟩)
      exact primeFactors_prod_offDiag_subset A hp
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

lemma isMaximalAddFactorsCard_le_witness {f : ℕ → ℕ}
    (hf : Erdos126.IsMaximalAddFactorsCard f) {n : ℕ} {A : Finset ℕ} (hA : A.card = n) :
    f n ≤ (∏ x ∈ A.offDiag, (x.1 + x.2)).primeFactors.card :=
  (hf n).1 A hA

lemma eventually_div_log_nonneg :
    ∀ᶠ n : ℕ in atTop, 0 ≤ (n : ℝ) / Real.log n := by
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have h1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  exact div_nonneg (Nat.cast_nonneg n) (Real.log_pos h1).le

theorem main : H1 → H2 → type_of% @Erdos126.erdos_126.variants.isLittleO := by
  intro h1 h2 f hf
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hc2 : 0 < c / 2 := half_pos hc
  have h1_ev := (Asymptotics.isLittleO_iff.mp h1) hc2
  have h2_ev := h2 (c / 2) hc2
  filter_upwards [h1_ev, h2_ev, eventually_div_log_nonneg] with n hn1 hn2 hnonneg
  rcases hn2 with ⟨A, hA_card, hA_large⟩
  have hf_le : f n ≤
      ((Finset.range (n / (Nat.log 2 n + 1) + 1)).filter Nat.Prime).card +
      ((A.offDiag.biUnion (fun x => (x.1 + x.2).primeFactors)).filter
        (fun p => n / (Nat.log 2 n + 1) < p)).card :=
    (isMaximalAddFactorsCard_le_witness hf hA_card).trans
      (primeFactors_offDiag_card_le_split A (n / (Nat.log 2 n + 1)))
  have hf_real : (f n : ℝ) ≤
      (((Finset.range (n / (Nat.log 2 n + 1) + 1)).filter Nat.Prime).card : ℝ) +
      (((A.offDiag.biUnion (fun x => (x.1 + x.2).primeFactors)).filter
        (fun p => n / (Nat.log 2 n + 1) < p)).card : ℝ) := by
    exact_mod_cast hf_le
  have hsmall_le :
      (((Finset.range (n / (Nat.log 2 n + 1) + 1)).filter Nat.Prime).card : ℝ) ≤
        c / 2 * ((n : ℝ) / Real.log n) := by
    have hnorm1 := hn1
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hnonneg] at hnorm1
    exact hnorm1
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hnonneg]
  linarith

end OMA.R_Erdos126_erdos_126_variants_isLittleO_R3
