import OMAStatements.S_wpc_separating_words

/-!
# Reduction `wpc-separating-words.R1`

Reduces the Separating Words Problem (`wpc-separating-words`) to pairs of distinct binary words
with equal Hamming weight (`u.count true = v.count true`), following the classical dichotomy
(Goralčík–Koubek 1986; Robson 1989; Demaine–Eisenstat–Shallit–Wilson 2011):

* `H1`: Equal-length binary words with different Hamming weights (`u.count true ≠ v.count true`)
  can be separated by a DFA with `O(log n)` states. This is proved unconditionally using a cyclic
  modular counter DFA modulo a small non-divisor of `|u.count true - v.count true|`.
* `H2`: Equal-Hamming-weight frontier — distinct equal-length binary words with the same number of
  `true` symbols (`u.count true = v.count true`) can be separated by a DFA with `O(log n)` states.
-/

namespace OMA.R_wpc_separating_words_R1

/-- Pairs of equal-length binary words with different Hamming weights (`u.count true ≠ v.count true`)
can be separated by a DFA with `O(log n)` states. -/
def H1 : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ u v : List Bool, u.length = n → v.length = n →
    u.count true ≠ v.count true → (OMA.S_wpc_separating_words.sep u v : ℝ) ≤ C * Real.log n

/-- Equal-Hamming-weight frontier: distinct equal-length binary words with the same number of
`true` symbols can be separated by a DFA with `O(log n)` states. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ u v : List Bool, u.length = n → v.length = n →
    u ≠ v → u.count true = v.count true → (OMA.S_wpc_separating_words.sep u v : ℝ) ≤ C * Real.log n

theorem main : H1 → H2 → type_of% @OMA.S_wpc_separating_words.main := by
  rintro ⟨C₁, h₁⟩ ⟨C₂, h₂⟩
  refine ⟨max C₁ C₂, fun n hn u v hu hv hne => ?_⟩
  have hlog : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  by_cases hwt : u.count true = v.count true
  · exact le_trans (h₂ n hn u v hu hv hne hwt)
      (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hlog)
  · exact le_trans (h₁ n hn u v hu hv hwt)
      (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hlog)

end OMA.R_wpc_separating_words_R1
