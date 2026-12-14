import Mathlib

/-!
# Accidental degeneracies of Haldane-Shastry motifs exist exactly for N ≥ 7, and grow

Source: https://mathoverflow.net/questions/317024

An `N`-motif is a sequence `μ_1 < μ_2 < ...` of integers in `[1, N-1]` with `μ_{i+1} > μ_i + 1`
(the empty motif is allowed); since the entries are distinct we identify a motif with its set of
entries. Its energy is `E_N(μ) = ∑_i μ_i (N - μ_i)`. Reflecting entries `μ_i ↦ N - μ_i` does not
change the energy; the asker calls motifs related by such reflections equivalent, and asks how
many tuples of equal-energy motifs there are after this identification (Question 1). Their
computed count of such tuples (energy levels carrying two non-equivalent motifs), for
`N = 2, 3, ..., 20`, is `0, 0, 0, 0, 0, 1, 1, 4, 5, 14, 20, 39, 58, 79, 150, 129, 270, 197, 415`.

Claim proved here (a partial answer to Question 1, about this count `A_N`):
* `A_N = 0` for every `N ≤ 6`: two `N`-motifs with the same energy are always equivalent;
* for every `N ≥ 7`, `A_N ≥ 1`, and moreover `A_N ≥ ⌊N/6⌋ - 2`, so the accidental
  (non-representation-theoretic) degeneracies never disappear and their number tends to
  infinity. The levels are counted as a set `S` of distinct energies, each of which carries two
  `N`-motifs neither of which is obtained from the other by reflecting entries.
For `N ≥ 18` the levels come from the explicit family `{b, a}`, `{b + 1, a - 3}` with
`b = 3a - N - 5` and `(N + 6)/3 ≤ a ≤ (N - 1)/2`, whose energies agree since
`e(a) - e(a - 3) = 3(N - 2a + 3) = N - 2b - 1 = e(b + 1) - e(b)` for `e(x) = x (N - x)`.
-/

namespace OMA.S_mo_317024

/-- `μ` (the set of entries of a motif) is an `N`-motif: its entries lie in `[1, N-1]` and any
two distinct entries differ by at least `2`. -/
def IsMotif (N : ℕ) (μ : Finset ℕ) : Prop :=
  (∀ x ∈ μ, 1 ≤ x ∧ x ≤ N - 1) ∧ ∀ x ∈ μ, ∀ y ∈ μ, x < y → x + 2 ≤ y

/-- The energy `E_N(μ) = ∑ μ_i (N - μ_i)`. -/
def energy (N : ℕ) (μ : Finset ℕ) : ℕ := ∑ x ∈ μ, x * (N - x)

/-- `ν` is obtained from `μ` by reflecting the entries in some subset `R` of `μ`
(`x ↦ N - x`); this is the asker's equivalence (`R = ∅` gives `ν = μ`). -/
def Reflects (N : ℕ) (μ ν : Finset ℕ) : Prop :=
  ∃ R ⊆ μ, ν = (μ \ R) ∪ R.image (fun x => N - x)

/-- The energy level `e` carries an accidental degeneracy: two `N`-motifs of energy `e`, neither
obtained from the other by reflections. -/
def Accidental (N e : ℕ) : Prop :=
  ∃ μ ν : Finset ℕ, IsMotif N μ ∧ IsMotif N ν ∧ energy N μ = e ∧ energy N ν = e ∧
    ¬ Reflects N μ ν ∧ ¬ Reflects N ν μ

theorem main :
    (∀ N : ℕ, N ≤ 6 → ∀ e : ℕ, ¬ Accidental N e) ∧
    (∀ N : ℕ, 7 ≤ N → ∃ S : Finset ℕ, 1 ≤ S.card ∧ N / 6 - 2 ≤ S.card ∧
      ∀ e ∈ S, Accidental N e) := by
  sorry

end OMA.S_mo_317024
