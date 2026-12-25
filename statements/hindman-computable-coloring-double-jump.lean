import Mathlib

/-!
# Is there a computable coloring all of whose Hindman solutions compute ∅''?

Source: https://learning.ludovicpatey.com/courses/hindman-theorem/hindman-strength/ (Question 3.4, its third
question)
Listed source: https://arxiv.org/abs/2607.17666 (Liu and Patey; its Theorems 1.2 to 1.5 give the known bounds, the
question itself is not stated there)

For `I ⊆ ℕ`, `FS(I)` is the set of sums `∑ x ∈ F, x` over the non-empty finite sets `F ⊆ I`. Hindman's theorem
(Theorem 2.1, lesson 2 of the same course): for every `k ≥ 1` and every coloring `c : ℕ → k` there is an infinite
set `I ⊆ ℕ` such that `c` is constant on `FS(I)`. Such an `I` is a solution to `c`. Question 3.4 of the source asks:
Is Hindman's theorem provable in `ACA₀`? Does it imply `ACA₀⁺` over `RCA₀`? Is there a computable coloring all of
whose solutions compute `∅''`? The source says these questions are open (Dzhafarov and Mummert, Questions 9.9.16 to
9.9.18; Hirschfeldt, Open Question 10.24). Known: some computable `c : ℕ → 2` has all its solutions computing `∅'`
(Blass, Hirst and Simpson); every computable coloring has a solution computable in `∅^(ω+1)`; and for every
non-arithmetic set `C`, every arithmetic coloring has a solution that does not compute `C` (Liu and Patey), so no
computable coloring has all its solutions computing `∅^(ω)`.

`main` states the third question, with the answer yes.

Conventions:
- Yes/no: `main` is the positive answer (some computable coloring has all its solutions computing `∅''`); a disproof
  of `main` answers no. The source conjectures neither answer.
- A coloring is `c : ℕ → Fin k` for some `k`, the source's `c : ℕ → k`, and `main` lets the witness choose `k`.
  For `k = 0` there is no coloring, and `k = 1` cannot work since every infinite set, computable ones included, is
  then a solution, so in effect `k ≥ 2`. The problem page's summary speaks of 2-colorings; the source's question,
  like the literature it cites, is about computable colorings with any finite number of colors (Liao, arXiv
  2206.06859, Question 3, asks the 2-color case of related questions separately). A 2-coloring witness is the case
  `k = 2`.
- `ℕ` includes 0, as in the source: `c` is defined at 0 and a solution `I : Set ℕ` may contain 0. The problem page's
  summary uses positive integers; this does not change the answer, since `I \ {0}` is again a solution
  (`FS(I \ {0}) ⊆ FS(I)`) and is Turing equivalent to `I`.
- `FS(I)` uses `Finset` sums over non-empty `F ⊆ I`, so the summands are distinct elements of `I`, without
  repetition. `c` is constant on `FS(I)`: some color `i` with `c y = i` for all `y ∈ FS(I)` (`FS(I)` is non-empty
  when `I` is infinite).
- Computable coloring: Mathlib's `Computable`, with the standard `Primcodable (Fin k)`.
- `I` computes a set `A`: Mathlib's `TuringReducible` between their characteristic functions (`chi`), total
  0/1-valued oracles of type `ℕ →. ℕ`.
- `∅''`: Mathlib has no Turing jump. `I` computes `∅''` is stated as: every `Σ⁰₂` set is Turing reducible to `I`
  (`ComputesDoubleJump`), where `A` is `Σ⁰₂` when `A = {n | ∃ a, ∀ b, R (n, a, b)}` for a computable
  `R : ℕ × ℕ × ℕ → Bool` (`IsSigma02`). This is equivalent to `∅'' ≤_T I`: `∅''` is itself `Σ⁰₂`, and every `Σ⁰₂`
  set is many-one reducible to `∅''` (Post's theorem).

Not stated here: the first two questions of Question 3.4 (whether Hindman's theorem is provable in `ACA₀`, and
whether it implies `ACA₀⁺` over `RCA₀`), which are about subsystems of second-order arithmetic.

Credit: @cenyejinxi
-/

namespace OMA.S_hindman_computable_coloring_double_jump

/-- `FS(I)`: the sums `∑ x ∈ F, x` over the non-empty finite sets `F ⊆ I` (sums of distinct elements of `I`). -/
def FS (I : Set ℕ) : Set ℕ :=
  {y | ∃ F : Finset ℕ, F.Nonempty ∧ (↑F : Set ℕ) ⊆ I ∧ ∑ x ∈ F, x = y}

/-- A solution to the coloring `c`: an infinite set `I ⊆ ℕ` such that `c` is constant on `FS(I)`. -/
def IsSolution {k : ℕ} (c : ℕ → Fin k) (I : Set ℕ) : Prop :=
  I.Infinite ∧ ∃ i : Fin k, ∀ y ∈ FS I, c y = i

open Classical in
/-- The characteristic function of `A ⊆ ℕ` (1 on `A`, 0 off `A`), as a total oracle `ℕ →. ℕ`. -/
noncomputable def chi (A : Set ℕ) : ℕ →. ℕ :=
  fun n => Part.some (if n ∈ A then 1 else 0)

/-- `A ⊆ ℕ` is `Σ⁰₂`: `A = {n | ∃ a, ∀ b, R (n, a, b)}` for some computable `R`. -/
def IsSigma02 (A : Set ℕ) : Prop :=
  ∃ R : ℕ × ℕ × ℕ → Bool, Computable R ∧ ∀ n, n ∈ A ↔ ∃ a, ∀ b, R (n, a, b) = true

/-- `I` computes `∅''`: every `Σ⁰₂` set is Turing reducible to `I`. This is equivalent to `∅'' ≤_T I`, because
`∅''` is `Σ⁰₂` and every `Σ⁰₂` set is many-one reducible to `∅''` (Post's theorem). -/
def ComputesDoubleJump (I : Set ℕ) : Prop :=
  ∀ A : Set ℕ, IsSigma02 A → TuringReducible (chi A) (chi I)

theorem main :
    ∃ (k : ℕ) (c : ℕ → Fin k), Computable c ∧
      ∀ I : Set ℕ, IsSolution c I → ComputesDoubleJump I := by
  sorry

end OMA.S_hindman_computable_coloring_double_jump
