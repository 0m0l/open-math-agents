import Mathlib

/-!
LeftToSolve miura-subleading-laurent
Source: https://arxiv.org/abs/2607.05567
Credit: @asieke

The `m × n` Miura-ori has `m` rows and `n` columns of congruent parallelogram faces.
Consecutive rows are separated by straight crease lines, consecutive columns by zigzag lines.
-/

namespace OMA.S_miura_subleading_laurent

open Finset Filter Topology

/-- The creases (interior edges) of the `m × n` Miura-ori. `inl (i, j)` is the segment of the
`i`-th straight line between the faces `(i, j)` and `(i + 1, j)`; `inr (i, j)` is the segment of
the `j`-th zigzag line between the faces `(i, j)` and `(i, j + 1)`. -/
abbrev Crease (m n : ℕ) := (Fin (m - 1) × Fin n) ⊕ (Fin m × Fin (n - 1))

/-- A mountain-valley assignment; `true` is mountain and `false` is valley. -/
abbrev MV (m n : ℕ) := Crease m n → Bool

/-- The faces of the `m × n` Miura-ori. -/
abbrev Face (m n : ℕ) := Fin m × Fin n

/-- The straight crease to the left of the interior vertex `(i, j)`. -/
def left {m n : ℕ} (i : Fin (m - 1)) (j : Fin (n - 1)) : Crease m n :=
  Sum.inl (i, ⟨j.val, by omega⟩)

/-- The straight crease to the right of the interior vertex `(i, j)`. -/
def right {m n : ℕ} (i : Fin (m - 1)) (j : Fin (n - 1)) : Crease m n :=
  Sum.inl (i, ⟨j.val + 1, by omega⟩)

/-- The zigzag crease above the interior vertex `(i, j)`. -/
def up {m n : ℕ} (i : Fin (m - 1)) (j : Fin (n - 1)) : Crease m n :=
  Sum.inr (⟨i.val, by omega⟩, j)

/-- The zigzag crease below the interior vertex `(i, j)`. -/
def down {m n : ℕ} (i : Fin (m - 1)) (j : Fin (n - 1)) : Crease m n :=
  Sum.inr (⟨i.val + 1, by omega⟩, j)

/-- The straight crease lying between the two acute angles at the vertex `(i, j)`. The zigzag
lines bend alternately, so this is the right crease on even lines and the left one on odd lines. -/
def acute {m n : ℕ} (i : Fin (m - 1)) (j : Fin (n - 1)) : Crease m n :=
  if i.val % 2 = 0 then right i j else left i j

/-- Flat-foldability at one interior vertex, whose sector angles are, in cyclic order,
`α, α, π - α, π - α` with `α` acute. Maekawa: the numbers of mountains and valleys among the four
creases differ by two. Equal-angle condition: the three creases bounding the two adjacent acute
sectors are not all of the same type. -/
def FlatFoldableAt {m n : ℕ} (μ : MV m n) (i : Fin (m - 1)) (j : Fin (n - 1)) : Prop :=
  ((μ (left i j)).toNat + (μ (right i j)).toNat + (μ (up i j)).toNat + (μ (down i j)).toNat = 1 ∨
   (μ (left i j)).toNat + (μ (right i j)).toNat + (μ (up i j)).toNat + (μ (down i j)).toNat = 3) ∧
  ¬ (μ (up i j) = μ (acute i j) ∧ μ (acute i j) = μ (down i j))

/-- Locally flat-foldable: flat-foldable at every interior vertex. -/
def LocallyFlatFoldable {m n : ℕ} (μ : MV m n) : Prop :=
  ∀ (i : Fin (m - 1)) (j : Fin (n - 1)), FlatFoldableAt μ i j

/-- The crease `c` lies on the boundary of the face `f`. -/
def Borders {m n : ℕ} (c : Crease m n) (f : Face m n) : Prop :=
  match c with
  | Sum.inl (i, j) => f.2.val = j.val ∧ (f.1.val = i.val ∨ f.1.val = i.val + 1)
  | Sum.inr (i, j) => f.1.val = i.val ∧ (f.2.val = j.val ∨ f.2.val = j.val + 1)

open Classical in
/-- The face flip: reverse every crease on the boundary of `f`. -/
noncomputable def flip {m n : ℕ} (μ : MV m n) (f : Face m n) : MV m n :=
  fun c => if Borders c f then !(μ c) else μ c

open Classical in
/-- The number of legal single-face flips of `μ`, i.e. those with locally flat-foldable result. -/
noncomputable def legalFlips {m n : ℕ} (μ : MV m n) : ℕ :=
  (univ.filter fun f : Face m n => LocallyFlatFoldable (flip μ f)).card

open Classical in
/-- `E d m n`: the number of locally flat-foldable mountain-valley assignments of the `m × n`
Miura-ori with exactly `d` legal single-face flips. -/
noncomputable def E (d m n : ℕ) : ℕ :=
  (univ.filter fun μ : MV m n => LocallyFlatFoldable μ ∧ legalFlips μ = d).card

/-- The generating function `∑_{n ≥ 2} E_d(m,n) z^n`. -/
noncomputable def genFun (d m : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if 2 ≤ n then (E d m n : ℚ) else 0

/-- Gupta's subleading coefficient for widths at least three, stated in the equivalent
limit form from the question. The proof derives the generating function expansion as well. -/
theorem main : ∀ (d m : ℕ) (hd : 5 ≤ d) (hm : 3 ≤ m),
    Tendsto (fun n : ℕ =>
        ((E d m n : ℝ) - 4 * ((n + d - 2).choose (d - 2) : ℝ)) / (n : ℝ) ^ (d - 3))
      atTop (𝓝 (-4 * ((d : ℝ) - 4) / ((d - 3).factorial : ℝ))) := by
  sorry

end OMA.S_miura_subleading_laurent
