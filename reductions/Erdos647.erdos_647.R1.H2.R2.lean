import OMAReductions.R_Erdos647_erdos_647_R1

/-! Allow the initial test length K n to vary with each center n. Space
the centers by disjoint terminal intervals of widths D n. If all centers
fail beyond their tested prefixes, rectangles of dimensions D n and
K n + 4 pack into predecessor squares of side τ(m). The second divisor
moment bounds their total area. A surplus therefore gives the cutoff
witness required by R1.H2. -/
namespace OMA.R_Erdos647_erdos_647_R1_H2_R2
open Finset ArithmeticFunction.sigma

def H1 : Prop := ∀ (X : ℕ) (S : Finset ℕ) (K D : ℕ → ℕ), 0 < X →
  (∀ n ∈ S, n ≤ X ∧ D n ≤ K n + 1) →
  (∀ n ∈ S, ∀ t ∈ S, n < t → n + D t ≤ t) →
  (∀ n ∈ S, ∃ m : ℕ, m + K n < n ∧ n + 2 < m + σ 0 m) →
  ((∑ n ∈ S, D n * (K n + 4) : ℕ) : ℝ) ≤ X * (1 + Real.log X)^3

def H2 : Prop := ∃ (X : ℕ) (S : Finset ℕ) (K D : ℕ → ℕ), 0 < X ∧
  (∀ n ∈ S, 24 < n ∧ n ≤ X ∧ D n ≤ K n + 1) ∧
  (∀ n ∈ S, ∀ t ∈ S, n < t → n + D t ≤ t) ∧
  (∀ n ∈ S, ∀ k : ℕ, 0 < k → k ≤ n → k ≤ K n →
    (k + 3)^6 ≤ 139^6 * (n-k) → σ 0 (n-k) ≤ k+2) ∧
  X * (1 + Real.log X)^3 < ((∑ n ∈ S, D n * (K n + 4) : ℕ) : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos647_erdos_647_R1.H2 := by
  rintro packing ⟨X, S, K, D, xp, limits, gap, early, surplus⟩
  by_contra no
  apply surplus.not_ge (packing X S K D xp (fun n hn => (limits n hn).2) gap ?_)
  intro n hn
  have bad : ¬∀ k : ℕ, 0 < k → k ≤ n →
      (k + 3)^6 ≤ 139^6 * (n-k) → σ 0 (n-k) ≤ k+2 :=
    fun pass => no ⟨n, (limits n hn).1, pass⟩
  push Not at bad
  obtain ⟨k, kp, kn, cut, excess⟩ := bad
  have late : K n < k := by
    by_contra! le
    exact excess.not_ge (early n hn k kp kn le cut)
  exact ⟨n-k, by omega, by omega⟩
end OMA.R_Erdos647_erdos_647_R1_H2_R2
