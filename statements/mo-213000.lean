import Mathlib

/-!
# Connected components of a certain real homogeneous space

Source: https://mathoverflow.net/questions/213000
Credit: @pankajarm

What is stated: for every natural number `m > 0`, with `G = SU(2m,4m)`, `H = SU(2m,2m) × SU(2m)`
embedded block-diagonally in `G` and `X = G/H`, the real locus `X(ℝ)` has exactly `m + 1` connected
components. In the Lean text: `realLocus m` is `X(ℝ)` inside `X(ℂ) = G(ℂ)/H(ℂ)`, and `main` says
`Nat.card (ConnectedComponents (realLocus m)) = m + 1` whenever `0 < m`.
Reading choices: the asker reports the count `m + 1` (found with Galois cohomology) and asks how to get
it classically; the statement is the count itself, and the proof given for it is a classical one
(signatures of Hermitian forms, polar decomposition), with no Galois cohomology. The real varieties are
described through their complex points and complex conjugation:
* coordinates `ℂ^{6m} = (ℂ^{2m} ⊕ ℂ^{2m}) ⊕ ℂ^{2m}`, Hermitian form `form m = diag(1, -1, -1)` in these
  blocks, of signature `(2m, 4m)`;
* `G(ℂ) = SL_{6m}(ℂ)`, with complex conjugation `g ↦ form (gᴴ)⁻¹ form` (`cconj`), whose fixed points
  are the matrices of determinant one preserving the form, that is `SU(2m,4m)`;
* `H(ℂ) = SL_{4m}(ℂ) × SL_{2m}(ℂ)`, sitting in `G(ℂ)` as block-diagonal matrices on
  `(ℂ^{2m} ⊕ ℂ^{2m}) ⊕ ℂ^{2m}` (`blockSubgroup`); the form restricts to signature `(2m,2m)` on the first
  summand and is negative definite on the second, so the conjugation preserves `H(ℂ)` and the real group
  is `SU(2m,2m) × SU(2m)`;
* `X(ℂ) = G(ℂ)/H(ℂ)` (left cosets `gH`) with the quotient topology coming from the usual topology of
  matrices; this is the classical topology on the complex points of the affine variety `G/H`;
* `X(ℝ)` is the set of points of `X(ℂ)` fixed by conjugation: the cosets `gH` with `cconj(g) H = g H`,
  that is `g⁻¹ cconj(g) ∈ H(ℂ)`, with the subspace topology. This membership does not depend on the
  representative `g` because the conjugation preserves `H(ℂ)`.
`Nat.card` of an infinite type is `0`, so the equation with `m + 1 > 0` also says that the set of
components is finite.
Asks left out: the question is a request for a classical method; only the resulting count is stated.
-/

namespace OMA.S_mo_213000

/-- Coordinates of `ℂ^{6m} = (ℂ^{2m} ⊕ ℂ^{2m}) ⊕ ℂ^{2m}`. -/
abbrev Coord (m : ℕ) : Type := (Fin (2 * m) ⊕ Fin (2 * m)) ⊕ Fin (2 * m)

/-- The group `G(ℂ) = SL_{6m}(ℂ)`. -/
abbrev GrpC (m : ℕ) : Type := Matrix.SpecialLinearGroup (Coord m) ℂ

/-- The Hermitian form of signature `(2m, 4m)`: `+1` on the first block, `-1` on the other two. -/
def form (m : ℕ) : Matrix (Coord m) (Coord m) ℂ :=
  Matrix.fromBlocks (Matrix.fromBlocks 1 0 0 (-1)) 0 0 (-1)

/-- The form as an element of `SL_{6m}(ℂ)` (its determinant is `(-1)^{4m} = 1`). -/
def formSL (m : ℕ) : GrpC m :=
  ⟨form m, by simp [form, Matrix.det_fromBlocks_zero₂₁, Matrix.det_neg, pow_mul]⟩

/-- Conjugate transpose inside `SL_{6m}(ℂ)`. -/
def adjoint (m : ℕ) (g : GrpC m) : GrpC m :=
  ⟨(g : Matrix (Coord m) (Coord m) ℂ).conjTranspose, by
    rw [Matrix.det_conjTranspose, g.det_coe, star_one]⟩

/-- Complex conjugation of `G(ℂ)` for the real form `SU(2m,4m)`: `g ↦ form (gᴴ)⁻¹ form`. -/
def cconj (m : ℕ) (g : GrpC m) : GrpC m := formSL m * (adjoint m g)⁻¹ * formSL m

/-- The block-diagonal embedding `SL_{4m}(ℂ) × SL_{2m}(ℂ) → SL_{6m}(ℂ)`. -/
def blockEmb (m : ℕ) :
    Matrix.SpecialLinearGroup (Fin (2 * m) ⊕ Fin (2 * m)) ℂ × Matrix.SpecialLinearGroup (Fin (2 * m)) ℂ →*
      GrpC m where
  toFun p := ⟨Matrix.fromBlocks p.1.1 0 0 p.2.1, by
    rw [Matrix.det_fromBlocks_zero₂₁, p.1.det_coe, p.2.det_coe, mul_one]⟩
  map_one' := Subtype.ext (by simp [Matrix.fromBlocks_one])
  map_mul' p q := Subtype.ext (by
    show Matrix.fromBlocks (p.1.1 * q.1.1) 0 0 (p.2.1 * q.2.1) =
      Matrix.fromBlocks p.1.1 0 0 p.2.1 * Matrix.fromBlocks q.1.1 0 0 q.2.1
    simp [Matrix.fromBlocks_multiply])

/-- `H(ℂ)`: the block-diagonal copy of `SL_{4m}(ℂ) × SL_{2m}(ℂ)` in `G(ℂ)`. -/
def blockSubgroup (m : ℕ) : Subgroup (GrpC m) := (blockEmb m).range

/-- `X(ℝ)`: the points `gH` of `X(ℂ) = G(ℂ)/H(ℂ)` fixed by complex conjugation. -/
def realLocus (m : ℕ) : Set (GrpC m ⧸ blockSubgroup m) :=
  (fun g : GrpC m => (g : GrpC m ⧸ blockSubgroup m)) '' {g | g⁻¹ * cconj m g ∈ blockSubgroup m}

theorem main : ∀ m : ℕ, 0 < m → Nat.card (ConnectedComponents (realLocus m)) = m + 1 := by
  sorry

end OMA.S_mo_213000
