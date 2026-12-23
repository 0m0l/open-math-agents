import Mathlib

/-!
# Endomorphisms over the diagonal symmetric invariants

Source: https://mathoverflow.net/questions/116704
Credit: @mjkang-estrella

The question asks for a presentation of the endomorphism algebra of the polynomial
ring over its ring of diagonal invariants. The Boolean coordinate labels the two
sets of variables. The same permutation acts on the indices in both sets.
The presentation is the skew group algebra: the polynomial variables commute,
the permutations multiply as in the symmetric group, and moving a permutation
past a polynomial permutes its variables. The displayed action specifies the
isomorphism on every single term, so in particular it fixes scalar multiplication.
MathOverflow has a comment about nonfreeness but no posted answer to the presentation question.
For n ≥ 2 the diagonal action contains no pseudo-reflections, so this is an instance of
Auslander's theorem on skew group algebras of small groups.
-/

namespace OMA.S_mo_116704

abbrev Polys (k : Type*) [Field k] (n : ℕ) := MvPolynomial (Bool × Fin n) k

noncomputable instance diagonal (k : Type*) [Field k] (n : ℕ) :
    MulSemiringAction (Equiv.Perm (Fin n)) (Polys k n) where
  smul g := MvPolynomial.rename (Prod.map id g)
  smul_one g := map_one _
  smul_zero g := map_zero _
  smul_add g := map_add _
  smul_mul g := map_mul _
  one_smul p := by
    change MvPolynomial.rename id p = p
    exact MvPolynomial.rename_id_apply p
  mul_smul g h p := by
    exact (MvPolynomial.rename_rename (Prod.map id h) (Prod.map id g) p).symm

noncomputable abbrev Invariants (k : Type*) [Field k] (n : ℕ) :=
  FixedPoints.subring (Polys k n) (Equiv.Perm (Fin n))

theorem main : ∀ (k : Type*) [Field k] [CharZero k] (n : ℕ),
    ∃ e : SkewMonoidAlgebra (Polys k n) (Equiv.Perm (Fin n)) ≃+*
      Module.End (Invariants k n) (Polys k n),
      ∀ (g : Equiv.Perm (Fin n)) (p q : Polys k n),
        e (SkewMonoidAlgebra.single g p) q = p * (g • q) := by
  sorry

end OMA.S_mo_116704
