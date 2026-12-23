import OMAStatements.S_oeis_a367742

-- Reduction oeis-a367742.R1 of A367742: Lexicographically earliest infinite sequence of distinct positive numbers such that, for n>3, a(n) has a common factor with a(n-2)
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A367742: existence of a valid sequence, and surjectivity

`IsLexEarliest a` says that each `a n` is the least value taken at `n` by a `Valid` sequence that
agrees with `a` below `n`. If no valid sequence exists, every candidate set is empty and `a` is
`0` everywhere, so injectivity fails. Existence is therefore exactly what makes the first
conjunct true.

* `H1` (provable): some valid sequence exists. Take `f 0 = 0`, `f n = 2 ^ n` for even `n ≥ 2`
  and `f n = 3 n` for odd `n`. For even `n > 3`, `f n` and `f (n - 2)` are powers of two,
  `2 ∣ n`, and `f (n - 1)` is odd. For odd `n > 3`, `3 ∣ gcd (3 n) (3 (n - 2))`,
  `gcd (3 n) n = n`, and `f (n - 1)` is a power of two.
* `H2` (open core, the OEIS conjecture): every `m ≥ 1` occurs in the lexicographically earliest
  sequence.

`main`: by induction, every prefix of `a` agrees with a valid sequence. The base case uses `H1`;
each step applies `Nat.sInf_mem` to the nonempty candidate set. Injectivity of `a` follows from
the injectivity of these witnesses.
-/

namespace OMA.R_oeis_a367742_R1

open OMA.S_oeis_a367742

/-- Provable: a valid sequence exists. -/
def H1 : Prop := ∃ f : ℕ → ℕ, Valid f

/-- Open: the lexicographically earliest sequence hits every positive integer. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a → ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m

/-- Every prefix of the lexicographically earliest sequence agrees with a valid sequence. -/
theorem prefix_valid (h1 : H1) {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    ∀ n : ℕ, ∃ f : ℕ → ℕ, Valid f ∧ ∀ i < n, f i = a i := by
  intro n
  induction n with
  | zero =>
    obtain ⟨f, hf⟩ := h1
    exact ⟨f, hf, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    obtain ⟨f, hf, hfa⟩ := ih
    have hne : ({v : ℕ | ∃ g : ℕ → ℕ, Valid g ∧ (∀ i < n, g i = a i) ∧ g n = v} : Set ℕ).Nonempty :=
      ⟨f n, f, hf, hfa, rfl⟩
    have hmem := Nat.sInf_mem hne
    rw [← ha n] at hmem
    obtain ⟨g, hg, hga, hgn⟩ := hmem
    refine ⟨g, hg, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact hga i hi
    · exact hgn

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a367742.main := by
  intro h1 h2 a ha
  refine ⟨?_, h2 a ha⟩
  intro i j hi hj hij
  obtain ⟨f, ⟨_, hinj, _, _⟩, hfa⟩ := prefix_valid h1 ha (i + j + 1)
  exact hinj i j hi hj (by rw [hfa i (by omega), hfa j (by omega), hij])

end OMA.R_oeis_a367742_R1
