import Mathlib

/-!
# Rectangle dimer counts and topological invariance

Source: https://mathoverflow.net/questions/284789/is-the-dimer-model-a-tqft

The final question asks whether the surface invariant of Gaiotto–Kapustin can agree
with the dimer partition function of Cimasoni–Reshetikhin when it counts domino
tilings. The proposed obstruction is that the surface invariant must give the same
value on rectangles regarded as topological discs.

We state this obstruction: two rectangles of positive even side lengths are
homeomorphic, yet have different unweighted dimer partition functions. The
homeomorphism in the proof stretches one coordinate by a positive factor, so it
also preserves the usual planar orientation. The partition function at unit weights
counts perfect matchings of the graph of unit cells joined along shared sides.
-/

namespace OMA.S_mo_284789

/-- The topological rectangle underlying the board of width `m` and height `n`. -/
abbrev Rectangle (m n : ℕ) :=
  Set.Icc (0 : ℝ) (m : ℝ) × Set.Icc (0 : ℝ) (n : ℝ)

/-- The lower-left corners of the unit cells. -/
def cells (m n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range m).product (Finset.range n)

/-- All pairs of cells sharing a side, listed once by their left or bottom cell. -/
def dominoes (m n : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  ((cells m n).filter (fun c => c.1 + 1 < m)).image
      (fun c => {c, (c.1 + 1, c.2)}) ∪
    ((cells m n).filter (fun c => c.2 + 1 < n)).image
      (fun c => {c, (c.1, c.2 + 1)})

/-- A tiling is a set of dominoes with exactly one domino incident to each cell. -/
def dimerCount (m n : ℕ) : ℕ :=
  ((dominoes m n).powerset.filter fun tiling =>
    ∀ c ∈ cells m n, (tiling.filter fun d => c ∈ d).card = 1).card

theorem main :
    ∃ m n m' n' : ℕ, 0 < m ∧ 0 < n ∧ 0 < m' ∧ 0 < n' ∧
      Nonempty (Rectangle (2 * m) (2 * n) ≃ₜ Rectangle (2 * m') (2 * n')) ∧
      dimerCount (2 * m) (2 * n) ≠ dimerCount (2 * m') (2 * n') := by
  sorry

end OMA.S_mo_284789
