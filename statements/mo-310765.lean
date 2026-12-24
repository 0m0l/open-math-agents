import Mathlib

/-!
# Rational elements in unipotent classes of a finite group of Lie type

Source: https://mathoverflow.net/questions/310765
Asker: kneidell
Credit: @evnsnclr

For a simple algebraic group over the algebraic closure of a finite field, does every
unipotent conjugacy class contain a fixed point of each algebraic group endomorphism
whose fixed subgroup is finite?

The sentence introducing the algebraic closure of the finite field is represented by
a finite field `F` and an algebraic closure `k` of `F`. The field size q is implicit
in `F`. The optional sentence about sufficiently large characteristic imposes no
bound in the main question as stated here. The obstruction in the comments occurs
in type D₄ in every odd characteristic.

The sentence introducing a simple algebraic group uses the usual linear algebraic
group convention in this finite Lie type setting. A faithful matrix realization
presents it as a Zariski-closed subgroup of GL. Simplicity means connected and
noncommutative, with no proper nontrivial connected closed normal subgroup. This
allows the finite center customary for simple algebraic groups. We use matrix entries
and inverse determinant as affine coordinates on GL. The endomorphism in that
sentence is a group homomorphism regular in these coordinates, including on the
inverse determinant coordinate. Finiteness is imposed on its fixed points over k.

In the sentence asking about a unipotent conjugacy class, a representative is
unipotent when its matrix minus the identity is nilpotent. Conjugacy in the conclusion
is taken within the given simple algebraic group.

The general question is resolved negatively by the class interchange described at
https://mathoverflow.net/questions/310765#comment774636_310765.

Numerical controls over the prime fields of sizes 3, 5 and 101 used a split
eight-dimensional form, a unipotent matrix with four Jordan blocks of size two,
and the twist swapping one hyperbolic pair. The tests checked preservation of
the form, the two determinants and the square-zero condition. In each field
they also compared 32 sampled special-orthogonal conjugates with their images
under the twisted Frobenius and found no equality.

Not stated here: the sufficient stability criterion and the discussion of ordinary
Frobenius for GL, split forms and unitary examples are motivation for the general
question.
-/

namespace OMA.S_mo_310765

universe u v

variable {k : Type v} [Field k] {d : ℕ}

/-- Affine coordinates of an invertible matrix. The extra coordinate is the inverse
of its determinant. -/
def coordinates (g : Matrix.GeneralLinearGroup (Fin d) k) :
    Option (Fin d × Fin d) → k
  | none => (g.val.det)⁻¹
  | some (i, j) => g.val i j

/-- Zariski-closed sets in the affine realization of GL. -/
def zariskiClosed (S : Set (Matrix.GeneralLinearGroup (Fin d) k)) : Prop :=
  ∃ equations : Set (MvPolynomial (Option (Fin d × Fin d)) k),
    S = {g | ∀ f ∈ equations, MvPolynomial.eval (coordinates g) f = 0}

/-- A connected set admits no partition into two nonempty relatively closed sets. -/
def zariskiConnected (S : Set (Matrix.GeneralLinearGroup (Fin d) k)) : Prop :=
  ∀ A B : Set (Matrix.GeneralLinearGroup (Fin d) k),
    zariskiClosed A → zariskiClosed B →
    S ⊆ A ∪ B → Disjoint (S ∩ A) (S ∩ B) →
    S ⊆ A ∨ S ⊆ B

/-- Simplicity in the sense of connected linear algebraic groups. -/
def isSimpleAlgebraicGroup (G : Subgroup (Matrix.GeneralLinearGroup (Fin d) k)) : Prop :=
  zariskiClosed (G : Set (Matrix.GeneralLinearGroup (Fin d) k)) ∧
  zariskiConnected (G : Set (Matrix.GeneralLinearGroup (Fin d) k)) ∧
  (∃ a b : G, a * b ≠ b * a) ∧
  ∀ H : Subgroup G, H.Normal →
    zariskiClosed (G.subtype '' (H : Set G)) →
    zariskiConnected (G.subtype '' (H : Set G)) →
    H = ⊥ ∨ H = ⊤

/-- Each target affine coordinate of the endomorphism is polynomial in the source
affine coordinates. -/
def isRegularEndomorphism {G : Subgroup (Matrix.GeneralLinearGroup (Fin d) k)}
    (σ : G →* G) : Prop :=
  ∀ i : Option (Fin d × Fin d),
    ∃ f : MvPolynomial (Option (Fin d × Fin d)) k,
      ∀ g : G, coordinates (σ g).val i = MvPolynomial.eval (coordinates g.val) f

theorem main :
    ∀ (F : Type u) [Field F] [Finite F] (k : Type v) [Field k]
    [Algebra F k] [IsAlgClosure F k] (d : ℕ)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin d) k))
    (hG : isSimpleAlgebraicGroup G) (σ : G →* G) (hσ : isRegularEndomorphism σ)
    (hfixed : Set.Finite {g : G | σ g = g})
    (x : G), IsNilpotent (x.val.val - 1) →
    ∃ n : G, IsConj x n ∧ σ n = n := by
  sorry

end OMA.S_mo_310765
