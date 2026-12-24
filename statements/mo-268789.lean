import Mathlib

/-!
# Counting labelled d-polytopes on d+3 vertices

Source: https://mathoverflow.net/questions/268789 (Gil Kalai)
Credit: @asternberg

Both counts concern combinatorial types with the vertex labels fixed.
A type is the family of vertex sets of faces, including the empty and full
faces. We use points in the dual of real coordinate space of dimension d.
An affine form with constant a and linear coefficients z evaluates to
a + pᵢ(z). Every affine form on this finite-dimensional space has this form.
Injectivity of the evaluation map says that the points affinely span the
space. A face is the zero set of a nonnegative affine form on the vertices.
Requiring all singletons to be faces makes the labels distinct exposed
vertices. Simplicial means that every facet has d vertices.

The finite formula enumerates signed ranks, one sign and one integer rank
per vertex. The signs describe positive, negative and zero first coordinates
of a planar Gale diagram in generic coordinates. Tied ranks are allowed.
The test below uses only comparisons of the ranks of opposite signs.
Taking an image of face families removes repetitions without identifying
different labellings. No real feasibility oracle is part of the count.

The question proposes Gale diagrams and the posted Adin–Kalai answer
treats the simplicial case. This formula treats both cases uniformly.
-/

namespace OMA.S_mo_268789

abbrev Label (d : ℕ) := Fin (d + 3)
abbrev Family (d : ℕ) := Finset (Finset (Label d))
abbrev Points (d : ℕ) := Label d → Module.Dual ℝ (Fin d → ℝ)
abbrev Code (d : ℕ) := (Label d → Fin 3) × (Label d → Label d)

noncomputable def evalForm {d : ℕ} (p : Points d) (a : ℝ × (Fin d → ℝ)) :
    Label d → ℝ := fun i => a.1 + p i a.2

def exposes {d : ℕ} (A : Finset (Label d)) (x : Label d → ℝ) : Prop :=
  ∀ i, (i ∈ A → x i = 0) ∧ (i ∉ A → 0 < x i)

def polytope {d : ℕ} (F : Family d) : Prop :=
  (∀ i, {i} ∈ F) ∧ ∃ p : Points d, Function.Injective (evalForm p) ∧
    ∀ A : Finset (Label d), A ∈ F ↔ ∃ z, exposes A (evalForm p z)

def simplicial {d : ℕ} (F : Family d) : Prop :=
  ∀ A ∈ F, A ≠ Finset.univ → (∀ B ∈ F, A ⊂ B → B = Finset.univ) → A.card = d

def test {ι R : Type} [LinearOrder R] (P M : Finset ι) (r : ι → R) : Prop :=
  (P.Nonempty ↔ M.Nonempty) ∧
    ((∃ i ∈ P, ∃ j ∈ M, r i < r j) ↔ (∃ i ∈ P, ∃ j ∈ M, r j < r i))

def plus {d : ℕ} (C : Code d) (A : Finset (Label d)) : Finset (Label d) :=
  Finset.univ.filter fun i => i ∉ A ∧ C.1 i = 1

def minus {d : ℕ} (C : Code d) (A : Finset (Label d)) : Finset (Label d) :=
  Finset.univ.filter fun i => i ∉ A ∧ C.1 i = 2

noncomputable def faces {d : ℕ} (C : Code d) : Family d := by
  classical
  exact Finset.univ.filter fun A => test (plus C A) (minus C A) C.2

def valid {d : ℕ} (C : Code d) : Prop :=
  (∃ i j, C.1 i ≠ 0 ∧ C.1 j ≠ 0 ∧ C.2 i ≠ C.2 j) ∧
  ∅ ∈ faces C ∧ ∀ i, {i} ∈ faces C

noncomputable def catalogue (d : ℕ) : Finset (Family d) := by
  classical
  exact (Finset.univ.filter fun C : Code d => valid C).image faces

noncomputable def countSimplicial (d : ℕ) : ℕ := by
  classical
  exact ((catalogue d).filter simplicial).card

theorem main : ∀ d : ℕ,
    (∀ F : Family d, polytope F ↔ F ∈ catalogue d) ∧
    {F : Family d | polytope F}.ncard = (catalogue d).card ∧
    {F : Family d | polytope F ∧ simplicial F}.ncard = countSimplicial d := by
  sorry

end OMA.S_mo_268789
