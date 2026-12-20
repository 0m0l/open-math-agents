import Mathlib

/-!
# Does the affine spectral construction invert the Krichever construction?

Source: https://mathoverflow.net/questions/359636

The question asks whether applying the Krichever construction and then the spectral construction
linked in the question gives back the input curve X. The linked answer
(https://mathoverflow.net/questions/85693/85695#85695) takes the spectrum of the algebra of Laurent
series that preserve W under multiplication. We use that affine spectrum as the output, and the
original complete complex curve as the input. In particular, the output has no added point.

We use the pole filtration presentation of the algebro-geometric data (Segal–Wilson,
Loop groups and equations of KdV type, §6, https://doi.org/10.1007/BF02698802).
The functions on the complement of the marked smooth point form the subalgebra A of C((t)),
embedded by expansion in the local parameter t. Its only pole-free functions are the constants.
The possible pole orders include all sufficiently large integers. The homogeneous ring R is the
Rees ring of this filtration: in each degree n, dehomogenization identifies the degree-n piece
with exactly the functions in A having pole order at most n. This presents the complete curve as
Proj R. The framed sections on the punctured curve form the Krichever subspace W of C((t)).
An embedded rank-one torsion-free module is represented as a nonzero ideal of A times a nonzero
Laurent series: clear the denominators of generators after choosing a basis of its generic fiber.
For the trivial line bundle and its standard framing, this is W = A.

The claim is that for all such data, the affine spectrum of the stabilizer of W is isomorphic to
Proj R over C.
-/

namespace OMA.S_mo_359636

open AlgebraicGeometry CategoryTheory

abbrev Series := LaurentSeries ℂ

def PoleBound (n : ℕ) (f : Series) : Prop :=
  ∀ i : ℤ, i < -(n : ℤ) → f.coeff i = 0

def kricheverPoint (A : Subalgebra ℂ Series) (I : Ideal A) (s : Series) : Set Series :=
  {w | ∃ a : A, a ∈ I ∧ w = s * (a : Series)}

def stabilizer (A : Subalgebra ℂ Series) (I : Ideal A) (s : Series) :
    Subalgebra ℂ Series where
  carrier := {f | ∀ w ∈ kricheverPoint A I s, f * w ∈ kricheverPoint A I s}
  zero_mem' := by
    intro w hw
    exact ⟨0, I.zero_mem, by simp⟩
  one_mem' := by
    intro w hw
    simpa using hw
  add_mem' := by
    intro f g hf hg w hw
    obtain ⟨a, ha, ea⟩ := hf w hw
    obtain ⟨b, hb, eb⟩ := hg w hw
    refine ⟨a + b, I.add_mem ha hb, ?_⟩
    rw [add_mul, Subalgebra.coe_add, mul_add, ea, eb]
  mul_mem' := by
    intro f g hf hg w hw
    rw [mul_assoc]
    exact hf _ (hg w hw)
  algebraMap_mem' := by
    intro c w hw
    obtain ⟨a, ha, rfl⟩ := hw
    refine ⟨algebraMap ℂ A c * a, I.mul_mem_left _ ha, ?_⟩
    rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap]
    ac_rfl

noncomputable def curveMap {R : Type} [CommRing R] [Algebra ℂ R]
    (grade : ℕ → Submodule ℂ R) [GradedAlgebra grade] :
    Proj grade ⟶ Spec (.of ℂ) :=
  Proj.toSpecZero grade ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (grade 0)))

noncomputable def spectralMap (A : Subalgebra ℂ Series) (I : Ideal A) (s : Series) :
    Spec (.of (stabilizer A I s)) ⟶ Spec (.of ℂ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ (stabilizer A I s)))

theorem main : ∀ {R : Type} [CommRing R] [Algebra ℂ R]
    (grade : ℕ → Submodule ℂ R) [GradedAlgebra grade] [Algebra.FiniteType ℂ R]
    (A : Subalgebra ℂ Series) (dehom : R →ₐ[ℂ] Series)
    (graded_inj : ∀ n, Set.InjOn dehom (grade n : Set R))
    (graded_range : ∀ n, dehom '' (grade n : Set R) = {f | f ∈ A ∧ PoleBound n f})
    (constants : ∀ f ∈ A, PoleBound 0 f → ∃ c : ℂ, f = algebraMap ℂ Series c)
    (pole_orders : ∃ N : ℕ, ∀ n ≥ N, ∃ f ∈ A, PoleBound n f ∧ f.coeff (-(n : ℤ)) ≠ 0)
    (I : Ideal A) (hI : I ≠ ⊥) (s : Series) (hs : s ≠ 0),
    ∃ e : Spec (.of (stabilizer A I s)) ≅ Proj grade,
      e.hom ≫ curveMap grade = spectralMap A I s := by
  sorry

end OMA.S_mo_359636
