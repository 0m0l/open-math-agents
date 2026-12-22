import OMAStatements.S_mo_291122
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
Count the lattices according to the rational minimal polynomial of a
nontrivial rotation matrix. The irreducible case uses a single cyclotomic
component and orbit blocks. The reducible case uses orthogonal rational
components and counts flags. A lattice may occur in both families, so the
final bound uses subadditivity.

Source: https://mathoverflow.net/questions/291122/subgroups-of-mathbbzn-with-rotational-symmetries
-/

open Set OMA.S_mo_291122

namespace OMA.R_mo_291122_R1

/-- The count for lattices admitting a rotation with one rational irreducible factor. -/
def H1 : Prop :=
  ∀ n m : ℕ, 0 < m → m < n →
    ∃ C X₀ : ℝ, 0 < C ∧ 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      ∀ A : Set (AddSubgroup (Fin n → ℤ)),
        A = {L | ∃ (B : Matrix (Fin n) (Fin m) ℤ) (U : Matrix (Fin m) (Fin m) ℤ),
          columnLattice B = L ∧ 0 < (gram B).det ∧ ((gram B).det : ℝ) ≤ X ^ 2 ∧
          U.det = 1 ∧ U ≠ 1 ∧ U ≠ -1 ∧ U.transpose * gram B * U = gram B ∧
          Irreducible (minpoly ℚ (U.map fun x : ℤ => (x : ℚ)))} →
        A.Finite ∧ (A.ncard : ℝ) ≤ C * X ^ (n - 1)

/-- The count for lattices admitting a rotation with reducible rational minimal polynomial. -/
def H2 : Prop :=
  ∀ n m : ℕ, 0 < m → m < n →
    ∃ C X₀ : ℝ, 0 < C ∧ 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      ∀ A : Set (AddSubgroup (Fin n → ℤ)),
        A = {L | ∃ (B : Matrix (Fin n) (Fin m) ℤ) (U : Matrix (Fin m) (Fin m) ℤ),
          columnLattice B = L ∧ 0 < (gram B).det ∧ ((gram B).det : ℝ) ≤ X ^ 2 ∧
          U.det = 1 ∧ U ≠ 1 ∧ U ≠ -1 ∧ U.transpose * gram B * U = gram B ∧
          ¬ Irreducible (minpoly ℚ (U.map fun x : ℤ => (x : ℚ)))} →
        A.Finite ∧ (A.ncard : ℝ) ≤ C * X ^ (n - 1)

theorem main : H1 → H2 → type_of% @OMA.S_mo_291122.main := by
  classical
  intro hIrred hReduc n m hm hmn
  obtain ⟨C₁, X₁, hC₁, hX₁, bound₁⟩ := hIrred n m hm hmn
  obtain ⟨C₂, X₂, hC₂, _, bound₂⟩ := hReduc n m hm hmn
  refine ⟨C₁ + C₂, max X₁ X₂, add_pos hC₁ hC₂, hX₁.trans (le_max_left _ _), ?_⟩
  intro X hX
  let witnesses (p : Matrix (Fin m) (Fin m) ℤ → Prop) :
      Set (AddSubgroup (Fin n → ℤ)) :=
    {L | ∃ (B : Matrix (Fin n) (Fin m) ℤ) (U : Matrix (Fin m) (Fin m) ℤ),
      columnLattice B = L ∧ 0 < (gram B).det ∧ ((gram B).det : ℝ) ≤ X ^ 2 ∧
      U.det = 1 ∧ U ≠ 1 ∧ U ≠ -1 ∧ U.transpose * gram B * U = gram B ∧ p U}
  let property (U : Matrix (Fin m) (Fin m) ℤ) :=
    Irreducible (minpoly ℚ (U.map fun x : ℤ => (x : ℚ)))
  let A := witnesses property
  let B := witnesses (fun U => ¬ property U)
  obtain ⟨fin₁, count₁⟩ := bound₁ X ((le_max_left X₁ X₂).trans hX) A rfl
  obtain ⟨fin₂, count₂⟩ := bound₂ X ((le_max_right X₁ X₂).trans hX) B rfl
  have cover : admissible n m X = A ∪ B := by
    ext L
    change ((∃ B : Matrix (Fin n) (Fin m) ℤ,
      columnLattice B = L ∧ 0 < (gram B).det ∧ ((gram B).det : ℝ) ≤ X ^ 2 ∧
      Rotates (gram B)) ↔ L ∈ A ∨ L ∈ B)
    constructor
    · rintro ⟨B, hL, hPos, hDet, U, hUdet, hUone, hUneg, hUGram⟩
      by_cases hI : Irreducible (minpoly ℚ (U.map fun x : ℤ => (x : ℚ)))
      · exact Or.inl ⟨B, U, hL, hPos, hDet, hUdet, hUone, hUneg, hUGram, hI⟩
      · exact Or.inr ⟨B, U, hL, hPos, hDet, hUdet, hUone, hUneg, hUGram, hI⟩
    · rintro (⟨B, U, hL, hPos, hDet, hUdet, hUone, hUneg, hUGram, _⟩ |
        ⟨B, U, hL, hPos, hDet, hUdet, hUone, hUneg, hUGram, _⟩) <;>
        exact ⟨B, hL, hPos, hDet, U, hUdet, hUone, hUneg, hUGram⟩
  rw [cover]
  refine ⟨fin₁.union fin₂, ?_⟩
  change ((A ∪ B).ncard : ℝ) ≤ _
  have countUnion : ((A ∪ B).ncard : ℝ) ≤
      (A.ncard : ℝ) + B.ncard := by
    exact_mod_cast Set.ncard_union_le A B
  calc
    _ ≤ _ := countUnion
    _ ≤ C₁ * X ^ (n - 1) + C₂ * X ^ (n - 1) := add_le_add count₁ count₂
    _ = _ := (add_mul C₁ C₂ _).symm

end OMA.R_mo_291122_R1
