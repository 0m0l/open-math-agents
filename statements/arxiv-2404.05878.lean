import Mathlib

/-!
# Triviality of 1-complements for D-type and E-type surface singularities

Source: https://arxiv.org/abs/2404.05878 (Section 5, Lemma `\ref{lem:1-comp-DE}`).

Lemma `\ref{lem:1-comp-DE}` states that if `(X; x)` is a `D`-type or `E`-type
Du Val surface singularity (`D_n` for `n ≥ 4`, `E_6`, `E_7`, `E_8`), then the
only `1`-complement of `(X; x)` is the trivial one (`B = 0`).

The proof in the paper passes to the minimal resolution `p : Y → X` (where
every exceptional curve `E_i ≅ ℙ¹` has `a_{E_i}(X) = 1` and `E_i² = -2`,
forming the ADE Dynkin dual graph), writes `p*(K_X + B) = K_Y + B_Y + ∑ b_i E_i`
with integer coefficients `0 ≤ b_i ≤ 1` (from integrality and log canonicity
`a_{E_i}(X, B) = 1 - b_i ≥ 0`), deduces `b_i = 1` for every `i` if `B ≠ 0`,
and obtains a contradiction by adjunction on the trivalent curve `C` meeting
at least three other components of `E`: `(K_Y + B_Y + E) · C > 0`.

Conventions mapped to Mathlib:
- The minimal resolution dual graphs are defined explicitly as `SimpleGraph (Fin m)`
  with `[DecidableRel G.Adj]`:
  - `dynkinA n` (`n ≥ 1`): path `0 - 1 - ... - (n - 1)`.
  - `dynkinD n` (`n ≥ 4`): spine `0 - 1 - ... - (n - 2)` plus leaf `n - 1` adjacent to `n - 3`.
  - `dynkinE k` (`k ∈ {6, 7, 8}`): spine `0 - 1 - ... - (k - 2)` plus leaf `k - 1` adjacent to `2`.
- `intForm G x = ∑ v, x v * (-2 * x v + ∑ w ∈ G.neighborFinset v, x w)` is the
  self-intersection pairing `(∑ x_v E_v)²` on the exceptional lattice (using
  `E_v² = -2`, `E_v · E_w = 1` for adjacent `v, w`, and `0` otherwise).
- `isComplementData G b s` models the numerical data of a `1`-complement
  `p*(K_X + B) = K_Y + B_Y + ∑ b_v E_v` on the minimal resolution (`s_v := B_Y · E_v`):
  `∀ v, 0 ≤ b v ∧ b v ≤ 1`, `∀ v, 0 ≤ s v`, and crepant pullback
  `∀ v, -2 * b v + ∑ w ∈ G.neighborFinset v, b w + s v = 0` (since `K_Y · E_v = 0`).
- We prove:
  1. Strict negative definiteness of `intForm` (Du Val contractibility) for all
     `dynkinD n` (`n ≥ 4`), `dynkinE 6`, `dynkinE 7`, and `dynkinE 8`.
  2. Triviality of `1`-complements (Lemma `\ref{lem:1-comp-DE}`): for every
     `G` among `dynkinD n` (`n ≥ 4`), `dynkinE 6`, `dynkinE 7`, and `dynkinE 8`,
     every `1`-complement data `(b, s)` satisfies `b = 0 ∧ s = 0`.
  3. Sharpness on `A_n`: for every `n ≥ 1`, `dynkinA n` admits a nontrivial
     `1`-complement data with `b = fun _ => 1` (corresponding to `B = {xy = 0}`).

Not stated: constructing the minimal resolution scheme `p : Y → X` itself or
identifying Du Val singularities with their ADE dual graphs (which is taken as
the starting point of the adjunction proof).

Credit: @yhay81
-/

namespace OMA.S_arxiv_2404_05878

/-- Adjacency predicate for `A_n`: path `0 - 1 - ... - (n - 1)`. -/
def adjA (n : ℕ) (u v : Fin n) : Prop :=
  u.val + 1 = v.val ∨ v.val + 1 = u.val

/-- Adjacency predicate for `D_n` (`n ≥ 4`): spine `0 - ... - (n - 2)` and fork `(n - 3) - (n - 1)`. -/
def adjD (n : ℕ) (u v : Fin n) : Prop :=
  (u.val + 1 = v.val ∧ v.val ≤ n - 2) ∨
  (v.val + 1 = u.val ∧ u.val ≤ n - 2) ∨
  (u.val = n - 3 ∧ v.val = n - 1) ∨
  (v.val = n - 3 ∧ u.val = n - 1)

/-- Adjacency predicate for `E_k` (`k ∈ {6, 7, 8}`): spine `0 - ... - (k - 2)` and branch `2 - (k - 1)`. -/
def adjE (k : ℕ) (u v : Fin k) : Prop :=
  (u.val + 1 = v.val ∧ v.val ≤ k - 2) ∨
  (v.val + 1 = u.val ∧ u.val ≤ k - 2) ∨
  (u.val = 2 ∧ v.val = k - 1) ∨
  (v.val = 2 ∧ u.val = k - 1)

instance (n : ℕ) : DecidableRel (adjA n) := fun u v => by
  unfold adjA; infer_instance

instance (n : ℕ) : DecidableRel (adjD n) := fun u v => by
  unfold adjD; infer_instance

instance (k : ℕ) : DecidableRel (adjE k) := fun u v => by
  unfold adjE; infer_instance

/-- Intersection number `(M x)_v = -2 x_v + ∑_{w ~ v} x_w` for a Dynkin adjacency relation. -/
def matVecInt {m : ℕ} (adj : Fin m → Fin m → Prop) [DecidableRel adj]
    (x : Fin m → ℤ) (v : Fin m) : ℤ :=
  -2 * x v + ∑ w ∈ Finset.univ.filter (fun w => adj v w), x w

/-- Real quadratic intersection form `∑_v x_v (-2 x_v + ∑_{w ~ v} x_w)` on the exceptional lattice. -/
def intForm {m : ℕ} (adj : Fin m → Fin m → Prop) [DecidableRel adj]
    (x : Fin m → ℝ) : ℝ :=
  ∑ v : Fin m, x v * (-2 * x v + ∑ w ∈ Finset.univ.filter (fun w => adj v w), x w)

/-- Numerical data `(b, s)` of an effective integral log canonical `1`-complement
    `p*(K_X + B) = K_Y + B_Y + ∑ b_v E_v` with `s_v = B_Y · E_v`. -/
def isComplementData {m : ℕ} (adj : Fin m → Fin m → Prop) [DecidableRel adj]
    (b s : Fin m → ℤ) : Prop :=
  (∀ v : Fin m, 0 ≤ b v ∧ b v ≤ 1) ∧
  (∀ v : Fin m, 0 ≤ s v) ∧
  (∀ v : Fin m, matVecInt adj b v + s v = 0)

theorem main :
    (∀ (n : ℕ) (_hn : 4 ≤ n),
      (∀ x : Fin n → ℝ, x ≠ 0 → intForm (adjD n) x < 0) ∧
      (∀ b s : Fin n → ℤ, isComplementData (adjD n) b s → b = 0 ∧ s = 0)) ∧
    (∀ k : ℕ, k = 6 ∨ k = 7 ∨ k = 8 →
      (∀ x : Fin k → ℝ, x ≠ 0 → intForm (adjE k) x < 0) ∧
      (∀ b s : Fin k → ℤ, isComplementData (adjE k) b s → b = 0 ∧ s = 0)) ∧
    (∀ (n : ℕ) (_hn : 1 ≤ n),
      ∃ s : Fin n → ℤ, isComplementData (adjA n) (fun _ => 1) s) := by sorry

end OMA.S_arxiv_2404_05878
