import Mathlib

/-!
# The geometric interpretation of the dual affine Robinson–Schensted correspondence

Daoji Huang and Sylvester W. Zhang, arXiv:2605.20383v1, Conjecture 6.1.
The finite-word description of the diagram is from Lemma 3.2.
https://arxiv.org/html/2605.20383v1#S6
-/

namespace OMA.S_arxiv_2605_20383

structure AffinePermutation (n : ℕ) where
  perm : ℤ ≃ ℤ
  periodic : ∀ k : ℤ, perm (k + n) = perm k + n

/-- The sum of the absolute displacements in a window bounds the displacement
at every integer, by periodicity. Thus the interval in `quotientIndices`
contains exactly the suffix indices with a value at most `i`. -/
def displacementBound {n : ℕ} (w : AffinePermutation n) : ℤ :=
  ∑ r ∈ Finset.range n, |w.perm (r : ℤ) - (r : ℤ)|

noncomputable def quotientIndices {n : ℕ} (w : AffinePermutation n) (i j : ℤ) : Finset ℤ :=
  (Finset.Icc (j + 1) (i + displacementBound w)).filter (fun k => w.perm k ≤ i)

/-- Insert into one row, returning the bumped entry when one exists. -/
def bumpRow (x : ℤ) : List ℤ → List ℤ × Option ℤ
  | [] => ([x], none)
  | y :: ys =>
    if x < y then (x :: ys, some y)
    else
      let (row, bumped) := bumpRow x ys
      (y :: row, bumped)

def rowInsert : List (List ℤ) → ℤ → List (List ℤ)
  | [], x => [[x]]
  | row :: rest, x =>
    let (newRow, bumped) := bumpRow x row
    newRow :: (match bumped with | none => rest | some y => rowInsert rest y)

/-- Row lengths of the RS insertion tableau of the word from Lemma 3.2. -/
noncomputable def growthPartition {n : ℕ} (w : AffinePermutation n) (i j : ℤ) : List ℕ :=
  let word := ((quotientIndices w i j).sort (· ≤ ·)).map w.perm
  (word.foldl rowInsert []).map List.length

/-- In the Bruhat representative `(I, wI)`, index `k` denotes `e_{w(k)}`.
Simultaneously lowering the two flags is strict lowering in both orders.
Laurent coefficients are periodic under simultaneous translation of the indices. -/
structure CommonRadical {n : ℕ} (w : AffinePermutation n) where
  entry : ℤ → ℤ → ℂ
  periodic : ∀ a b : ℤ, entry (a + n) (b + n) = entry a b
  supported : ∀ a b : ℤ, ¬ (a < b ∧ w.perm a < w.perm b) → entry a b = 0

/-- The finite-coefficient Zariski topology on the common radical. -/
noncomputable def coefficientZariski {n : ℕ} (w : AffinePermutation n) :
    TopologicalSpace (CommonRadical w) :=
  TopologicalSpace.generateFrom { U | ∃ p : MvPolynomial (ℤ × ℤ) ℂ,
    U = { η | MvPolynomial.eval (fun ab => η.entry ab.1 ab.2) p ≠ 0 } }

/-- The matrix induced on `F_i / (F_i ∩ F'_j)` in the selected Bruhat basis. -/
noncomputable def quotientMatrix {n : ℕ} {w : AffinePermutation n} (η : CommonRadical w) (i j : ℤ) :
    Matrix (quotientIndices w i j) (quotientIndices w i j) ℂ :=
  fun a b => η.entry (a : ℤ) (b : ℤ)

/-- Conjugating the pair of flags into its diagonal orbit representative preserves
all induced Jordan types. A nilpotent operator has Jordan block lengths `λ`
exactly when its `d`-th power has rank `∑ (row - d)` for each `d`.
Section 6 leaves the topology unspecified. Here open means nonempty open
in the finite-coefficient Zariski topology. -/
theorem main : ∀ (n : ℕ), 0 < n → ∀ (w : AffinePermutation n),
    ∃ U : Set (CommonRadical w), U.Nonempty ∧ @IsOpen _ (coefficientZariski w) U ∧
      ∀ η ∈ U, ∀ i j : ℤ, ∀ d : ℕ,
        ((quotientMatrix η i j) ^ d).rank =
          ((growthPartition w i j).map (fun row => row - d)).sum := by
  sorry

end OMA.S_arxiv_2605_20383
