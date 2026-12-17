import Mathlib

namespace OMA.S_arxiv_1902_01291

/-- An infinite word `W : ℕ → α` (letters indexed from `0`) is eventually periodic if for some
period `p > 0` and some `N`, `W (n + p) = W n` for all `n ≥ N`. Aperiodic means not eventually periodic. -/
def EventuallyPeriodic {α : Type*} (W : ℕ → α) : Prop :=
  ∃ N p : ℕ, 0 < p ∧ ∀ n ≥ N, W (n + p) = W n

/-- An infinite word is recurrent if every finite factor occurs infinitely often: for every
factor (the `n` letters starting at position `i`) and every bound `N`, the same factor occurs
again at some position `j ≥ N`. -/
def Recurrent {α : Type*} (W : ℕ → α) : Prop :=
  ∀ i n N : ℕ, ∃ j ≥ N, ∀ k < n, W (j + k) = W (i + k)

/-- `W` contains a `k`-anti-power: a factor `W[i, i + k m)` that is a concatenation of `k`
consecutive blocks of the same length `m`, the `k` blocks being pairwise distinct
(block `a` is the word `x ↦ W (i + a * m + x)`, `x < m`). -/
def ContainsAntiPower {α : Type*} (W : ℕ → α) (k : ℕ) : Prop :=
  ∃ i m : ℕ, Function.Injective (fun (a : Fin k) (x : Fin m) => W (i + (a : ℕ) * m + (x : ℕ)))

/-- Aaron Berger and Colin Defant, "On Anti-Powers in Aperiodic Recurrent Words",
arXiv:1902.01291, Theorem 2: every infinite aperiodic recurrent word (over a finite alphabet)
contains a 5-anti-power. Together with the known existence (Fici-Restivo-Silva-Zamboni,
Proposition 13) of aperiodic recurrent words avoiding 6-anti-powers, the maximal `k` is `5`. -/
theorem main : ∀ {α : Type*} [Finite α] (W : ℕ → α),
    ¬ EventuallyPeriodic W → Recurrent W → ContainsAntiPower W 5 := by sorry

end OMA.S_arxiv_1902_01291
