import OMAStatements.S_oeis_a248919

-- Reduction oeis-a248919.R1 of Shevelev's stubborn primes conjecture.
-- Credit: @Lamb-Stephen
-- Source: https://oeis.org/A248919 and https://oeis.org/A232210
-- H1 is the two-prime case of J. Maynard, Dense clusters of primes in subsets
-- of the integers, Theorem 3.5 (K = Q), https://arxiv.org/abs/1405.2593.
-- H2 constructs a family of widely spaced decimal extensions and makes
-- every short extension composite, independently of the sieve input.

namespace OMA.R_oeis_a248919_R1

/-- A fixed number of admissible linear forms suffices for two primes. -/
def H1 : Prop :=
  ∃ K : ℕ, 2 ≤ K ∧ ∀ a b : ℕ → ℕ, (
      (∀ i < K, 0 < a i ∧ 0 < b i) ∧
      (∀ i j : ℕ, i < j → j < K → a i * b j ≠ a j * b i) ∧
      ∀ q : ℕ, q.Prime → ∃ x : ℕ, ∀ i < K, ¬ q ∣ a i * x + b i) →
    ∃ x i j : ℕ, 0 < x ∧ i < j ∧ j < K ∧
      (a i * x + b i).Prime ∧ (a j * x + b j).Prime

/-- A finite family whose later values extend earlier ones, with a
composite stretch of prescribed length immediately after each value. -/
def H2 : Prop :=
  ∀ B K : ℕ, ∃ a b : ℕ → ℕ, (
      (∀ i < K, 0 < a i ∧ 0 < b i) ∧
      (∀ i j : ℕ, i < j → j < K → a i * b j ≠ a j * b i) ∧
      ∀ q : ℕ, q.Prime → ∃ x : ℕ, ∀ i < K, ¬ q ∣ a i * x + b i) ∧
    (∀ x i j : ℕ, 0 < x → i < j → j < K →
      ∃ t : ℕ, B < t ∧ ((a i * x + b i) * 10 ^ t + (10 ^ t - 1) / 3) = a j * x + b j) ∧
    ∀ x i t : ℕ, 0 < x → i < K → 0 < t → t ≤ B →
      ¬ (((a i * x + b i) * 10 ^ t + (10 ^ t - 1) / 3)).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a248919.main := by
  rintro ⟨K, _, hK⟩ h B
  obtain ⟨a, b, hs, he, hn⟩ := h B K
  obtain ⟨x, i, j, hx, hij, hj, hp, hq⟩ := hK a b hs
  obtain ⟨t, ht, eq⟩ := he x i j hx hij hj
  let extend3 (z u : ℕ) := z * 10 ^ u + (10 ^ u - 1) / 3
  let p := a i * x + b i
  have ex : ∃ k : ℕ, 0 < k ∧ (extend3 p k).Prime :=
    ⟨t, by omega, by change (((a i * x + b i) * 10 ^ t + (10 ^ t - 1) / 3)).Prime; rwa [eq]⟩
  obtain ⟨hk, hpk⟩ := Nat.find_spec ex
  refine ⟨p, Nat.find ex, hp, ?_, hk, hpk, ?_⟩
  · exact lt_of_not_ge fun le => hn x i _ hx (hij.trans hj) hk le hpk
  · exact fun u hu hu' hpu => Nat.find_min ex hu' ⟨hu, hpu⟩

end OMA.R_oeis_a248919_R1

