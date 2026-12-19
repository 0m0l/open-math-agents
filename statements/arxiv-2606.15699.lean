import Mathlib

/-!
The conjecture in arXiv:2606.15699, following the introduction.
All properties are local, so we state it on an open coordinate domain.
The scalar in the almost rational decomposition is smooth on the slit
bundle, and the matrix entries, but not the scalar, are rational in the
fibre coordinates. Local dual and projective flatness use equations (5)
and (24), respectively, each in its own suitable coordinates.
-/

open Set
open scoped BigOperators ContDiff Topology

namespace OMA.S_arxiv_2606_15699

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

abbrev Coords (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (n : ℕ) :=
  V ≃L[ℝ] (Fin n → ℝ)

noncomputable def axis (c : Coords V n) (i : Fin n) : V :=
  c.symm (Pi.single i 1)

noncomputable def baseDeriv (c : Coords V n) (F : V → V → ℝ) (i : Fin n)
    (x y : V) : ℝ :=
  deriv (fun t : ℝ => F (x + t • axis c i) y) 0

noncomputable def fibreDeriv (c : Coords V n) (F : V → V → ℝ) (i : Fin n)
    (x y : V) : ℝ :=
  deriv (fun t : ℝ => F x (y + t • axis c i)) 0

noncomputable def fundamental (c : Coords V n) (F : V → V → ℝ)
    (x y : V) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => 1 / 2 *
    fibreDeriv c (fibreDeriv c (fun a b => F a b ^ 2) i) j x y

def PositiveMatrix (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, A i j = A j i) ∧
    ∀ z : Fin n → ℝ, z ≠ 0 → 0 < ∑ i, ∑ j, z i * A i j * z j

def slit (U : Set V) : Set (V × V) := {z | z.1 ∈ U ∧ z.2 ≠ 0}

def Finsler (c : Coords V n) (U : Set V) (F : V → V → ℝ) : Prop :=
  ContDiffOn ℝ ∞ (fun z : V × V => F z.1 z.2) (slit U) ∧
    (∀ x ∈ U, F x 0 = 0 ∧ ∀ y ≠ 0, 0 < F x y) ∧
    (∀ x ∈ U, ∀ y : V, ∀ t : ℝ, 0 < t → F x (t • y) = t * F x y) ∧
    ∀ x ∈ U, ∀ y ≠ 0, PositiveMatrix (fundamental c F x y)

def AlmostRational (c : Coords V n) (U : Set V) (F : V → V → ℝ) : Prop :=
  ∃ η : V → V → ℝ, ∃ A : V → V → Matrix (Fin n) (Fin n) ℝ,
    ContDiffOn ℝ ∞ (fun z : V × V => η z.1 z.2) (slit U) ∧
    (∀ x ∈ U, ∀ y ≠ 0, 0 < η x y ∧ PositiveMatrix (A x y) ∧
      fundamental c F x y = η x y • A x y) ∧
    (∀ x ∈ U, ∀ y ≠ 0, ∀ t : ℝ, 0 < t →
      η x (t • y) = η x y ∧ A x (t • y) = A x y) ∧
    ∀ x ∈ U, ∀ i j, ∃ p q : MvPolynomial (Fin n) ℝ, ∀ y ≠ 0,
      MvPolynomial.eval (c y) q ≠ 0 ∧
      A x y i j = MvPolynomial.eval (c y) p / MvPolynomial.eval (c y) q

def Riemannian (c : Coords V n) (U : Set V) (F : V → V → ℝ) : Prop :=
  ∃ A : V → Matrix (Fin n) (Fin n) ℝ,
    (∀ x ∈ U, PositiveMatrix (A x)) ∧
    ∀ x ∈ U, ∀ y : V, F x y ^ 2 = ∑ i, ∑ j, c y i * A x i j * c y j

structure Chart (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  source : Set V
  target : Set V
  forward : V → V
  backward : V → V
  sourceOpen : IsOpen source
  targetOpen : IsOpen target
  forwardMaps : MapsTo forward source target
  backwardMaps : MapsTo backward target source
  leftInverse : LeftInvOn backward forward source
  rightInverse : RightInvOn backward forward target
  forwardSmooth : ContDiffOn ℝ ∞ forward source
  backwardSmooth : ContDiffOn ℝ ∞ backward target

noncomputable def express (φ : Chart V) (F : V → V → ℝ) (x y : V) : ℝ :=
  F (φ.backward x) (fderiv ℝ φ.backward x y)

def CoordinateFlat (c : Coords V n) (U : Set V) (F : V → V → ℝ) (r : ℕ) : Prop :=
  ∀ x ∈ U, ∃ φ : Chart V, x ∈ φ.source ∧ φ.source ⊆ U ∧
    ∀ a ∈ φ.target, ∀ b ≠ 0, ∀ j,
      (∑ i, fibreDeriv c
        (baseDeriv c (fun s w => express φ F s w ^ r) i) j a b * c b i) =
      (r : ℝ) * baseDeriv c (fun s w => express φ F s w ^ r) j a b

def LocallyMinkowskian (U : Set V) (F : V → V → ℝ) : Prop :=
  ∀ x ∈ U, ∃ φ : Chart V, x ∈ φ.source ∧ φ.source ⊆ U ∧
    ∃ N : V → ℝ, N 0 = 0 ∧
      (∀ y : V, ∀ t : ℝ, 0 < t → N (t • y) = t * N y) ∧
      ∀ a ∈ φ.source, ∀ y : V, F a y = N (fderiv ℝ φ.forward a y)

theorem main : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (n : ℕ), 1 ≤ n → ∀ (c : Coords V n) (U : Set V), IsOpen U →
    ∀ F : V → V → ℝ, Finsler c U F → AlmostRational c U F →
      ¬ Riemannian c U F → CoordinateFlat c U F 2 → CoordinateFlat c U F 1 →
      LocallyMinkowskian U F := by
  sorry

end OMA.S_arxiv_2606_15699
