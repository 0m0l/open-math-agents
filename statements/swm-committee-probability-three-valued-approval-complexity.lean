import Mathlib

/-!
# Committees that maximize social welfare with probability at least r/q

Source: https://arxiv.org/abs/2503.00885
Credit: @nlhoahiep

Question, as the problem states it: "Is the following decision problem (ExistsSWM-Prob under
Three-Valued Approval) solvable in deterministic polynomial time, i.e. in time
(n + m + log₂(q+1))^c for a constant c? Alternatively, prove it NP-hard."
Input: integers `n, m ≥ 1`, `1 ≤ k ≤ m`; a matrix `P ∈ {0, 1/2, 1}^{n×m}`; integers `0 ≤ r ≤ q`,
`q ≥ 1` (in binary). Question: is there a committee `W ⊆ C` with `|W| = k` and
`Pr_P[W is SWM] ≥ r/q`?

Conventions:
* The matrix is given by `p : Fin n → Fin m → Fin 3`, read as the probability `p i c / 2`
  (`0`, `1/2`, `1`), which is the Three-Valued Approval case.
* A realization is an approval profile `A : Fin n → Fin m → Bool`; voter `i` approves `c`
  independently with probability `p i c / 2`, so a realization has probability `2^{-U}` over the
  `2^U` profiles that agree with `P` wherever `P` is `0` or `1`, with `U` the number of entries
  `1/2`. `probSWM` is therefore the number of consistent profiles for which `W` is SWM, divided by
  `2^U`: `Pr_P[W is SWM]`.
* `IsSWM` is the problem's definition: the approval score of every member of `W` is at least the
  score of every candidate outside it (equivalently, `SW(W)` is maximal among committees of size
  `k`; for `k = m` it holds vacuously).
* The input is the bit string `encode x`: `n`, `m` and `k` in unary, the matrix entries two bits
  each, then `r` and `q` in binary. Its length is `Θ(n + m + n·m + log q)`, so a polynomial in the
  length is a polynomial in `n + m + log₂(q+1)` (and conversely), which is the problem's time
  measure. "Deterministic polynomial time" is Mathlib's `Turing.TM2ComputableInPolyTime` with this
  encoding, every stack alphabet of the machine finite.

`main` states the positive answer (a polynomial-time algorithm). Its negation is the negative answer.
-/

namespace OMA.S_swm_committee_probability_three_valued_approval_complexity

open Turing

/-- An input: `n`, `m`, `k`, the matrix `P` (entries `0`, `1`, `2` for `0`, `1/2`, `1`), and
`r`, `q`. -/
structure Input where
  /-- the number of voters -/
  n : ℕ
  /-- the number of candidates -/
  m : ℕ
  /-- the size of the committee -/
  k : ℕ
  /-- the matrix of approval probabilities, doubled -/
  p : Fin n → Fin m → Fin 3
  /-- the numerator of the threshold -/
  r : ℕ
  /-- the denominator of the threshold -/
  q : ℕ

/-- The approval score of a candidate in a realization. -/
def score {n m : ℕ} (A : Fin n → Fin m → Bool) (c : Fin m) : ℕ :=
  (Finset.univ.filter fun i => A i c = true).card

/-- `W` maximizes social welfare in the realization `A`. -/
def IsSWM {n m : ℕ} (A : Fin n → Fin m → Bool) (W : Finset (Fin m)) : Prop :=
  ∀ c ∈ W, ∀ c' ∉ W, score A c' ≤ score A c

/-- The realization agrees with the matrix wherever the matrix is `0` or `1`. -/
def Consistent (x : Input) (A : Fin x.n → Fin x.m → Bool) : Prop :=
  ∀ i c, (x.p i c = 0 → A i c = false) ∧ (x.p i c = 2 → A i c = true)

open Classical in
/-- `Pr_P[W is SWM]`: the consistent realizations in which `W` is social-welfare maximizing, over
all `2^U` consistent realizations. -/
noncomputable def probSWM (x : Input) (W : Finset (Fin x.m)) : ℚ :=
  ((Finset.univ.filter fun A : Fin x.n → Fin x.m → Bool => Consistent x A ∧ IsSWM A W).card : ℚ) /
    ((Finset.univ.filter fun A : Fin x.n → Fin x.m → Bool => Consistent x A).card : ℚ)

/-- Some committee of size `k` is social-welfare maximizing with probability at least `r / q`. -/
def Answer (x : Input) : Prop :=
  ∃ W : Finset (Fin x.m), W.card = x.k ∧ (x.r : ℚ) / (x.q : ℚ) ≤ probSWM x W

/-- `j` in `w` bits, least significant first. -/
def bitsOfNat (w j : ℕ) : List Bool := (List.range w).map fun i => j.testBit i

/-- The bit encoding of an input: `n`, `m`, `k` in unary, the matrix entries in two bits each, then
`r` and `q` in binary. -/
def encode (x : Input) : List Bool :=
  let w := Nat.size x.q + Nat.size x.r + 1
  List.replicate x.n true ++ [false] ++ List.replicate x.m true ++ [false] ++
    List.replicate x.k true ++ [false] ++
    (List.ofFn fun i : Fin x.n => (List.ofFn fun c : Fin x.m =>
      [decide (x.p i c = 1), decide (x.p i c = 2)]).flatten).flatten ++
    bitsOfNat w x.r ++ bitsOfNat w x.q

/-- `f` is computed in polynomial time from this encoding. -/
def PolyTime (f : Input → Bool) : Prop :=
  ∃ c : TM2ComputableInPolyTime (encode : Input → List Bool) (fun b : Bool => [b]) f,
    ∀ k, Finite (c.tm.Γ k)

/-- ExistsSWM-Prob under Three-Valued Approval is in deterministic polynomial time. -/
theorem main : ∃ f : Input → Bool, PolyTime f ∧
    ∀ x : Input, 1 ≤ x.n → 1 ≤ x.m → 1 ≤ x.k → x.k ≤ x.m → x.r ≤ x.q → 1 ≤ x.q →
      (f x = true ↔ Answer x) := by
  sorry

end OMA.S_swm_committee_probability_three_valued_approval_complexity
