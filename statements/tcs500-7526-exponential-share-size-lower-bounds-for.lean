import Mathlib

/-!
# Exponential share-size lower bounds for perfect secret sharing

Source: https://vaclavrozhon.github.io/TCS500/
Credit: @vmancier

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.
-/

namespace OMA.S_tcs500_7526_exponential_share_size_lower_bounds_for

open Classical

/-- A monotone access structure on `n` parties: the empty set is not qualified, the full set is,
and every superset of a qualified set is qualified. -/
def IsAccess {n : ℕ} (G : Finset (Fin n) → Prop) : Prop :=
  ¬ G ∅ ∧ G Finset.univ ∧ ∀ A B, G A → A ⊆ B → G B

/-- A perfect secret-sharing scheme for a one-bit secret with share domains `Fin (s i)`: for each
secret `b`, a probability distribution `p b` on share vectors such that every qualified set
determines `b` from its shares on the support (perfect correctness), and every unqualified set sees
the same distribution of its shares for both secrets (perfect privacy). -/
def IsPerfect {n : ℕ} (G : Finset (Fin n) → Prop) (s : Fin n → ℕ) : Prop :=
  (∀ i, 0 < s i) ∧ ∃ p : Bool → ((i : Fin n) → Fin (s i)) → ℝ,
    (∀ b x, 0 ≤ p b x) ∧ (∀ b, ∑ x, p b x = 1) ∧
    ∀ A : Finset (Fin n),
      (G A → ∃ decode : ((i : A) → Fin (s i)) → Bool,
        ∀ b x, 0 < p b x → decode (fun i => x i) = b) ∧
      (¬ G A → ∀ z : (i : A) → Fin (s i),
        ∑ x with (fun i : A => x i) = z, p true x = ∑ x with (fun i : A => x i) = z, p false x)

/-- TCS500 problem 7526, in the model of its Lean declaration (Atlas500, GroupB/Combinatorics.lean,
`tcs7526`): there are `c > 0` and `N` such that for every `n ≥ N` some access structure on `n`
parties forces, in every perfect scheme, a share of at least `2^(c n)` bits (`log₂` of the share
domain size). -/
theorem main : ∃ c : ℝ, 0 < c ∧ ∃ N ≥ 1, ∀ n ≥ N, ∃ G : Finset (Fin n) → Prop, IsAccess G ∧
    ∀ s, IsPerfect G s → ∃ i, (2 : ℝ) ^ (c * n) ≤ Real.logb 2 (s i) := by
  sorry

end OMA.S_tcs500_7526_exponential_share_size_lower_bounds_for
