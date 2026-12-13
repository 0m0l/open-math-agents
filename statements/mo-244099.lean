import Mathlib

/-!
# Quotients of Dedekind domains

Source: https://mathoverflow.net/questions/244099
Credit: @i-qedaudit

The question asks for an intrinsic characterization of the target ring. The displayed
answer allows every ideal, including zero and the unit ideal. In the nonzero-kernel
case there is a finite product of local Artinian principal ideal rings. The size
condition compares the residue fields after taking countable powers.

For products of fields this recovers Zhang and Qi, arXiv:2610.40185, Theorem 1.2.
For the general sufficiency direction the proposed characterization uses Hungerford,
On the structure of principal ideal rings (1968), Corollary 11, on local rings. Zhang and
Qi's Lemmas 3.3 and 3.4 give a common source surjecting onto the residue fields.
Successive corrections along one simultaneous uniformizer lift every finite truncation.
Their paper states its classification for semisimple targets.
-/

namespace OMA.S_mo_244099

universe u

/-- Ring isomorphism to a quotient by an arbitrary ideal of a Dedekind domain. -/
def IsQuotientOfDedekindDomain (R : Type u) [CommRing R] : Prop :=
  ∃ (D : Type u) (_ : CommRing D) (_ : IsDedekindDomain D) (I : Ideal D),
    Nonempty ((D ⧸ I) ≃+* R)

/-- All residue fields have the same cardinality after taking countable powers. -/
def CompatibleResidueCardinals (R : Type u) [CommRing R] : Prop :=
  ∀ (m n : Ideal R), m.IsMaximal → n.IsMaximal →
    Cardinal.mk (R ⧸ m) ^ Cardinal.aleph0 = Cardinal.mk (R ⧸ n) ^ Cardinal.aleph0

theorem main : ∀ (R : Type u) [CommRing R],
    IsQuotientOfDedekindDomain R ↔
      IsDedekindDomain R ∨ (IsArtinianRing R ∧ IsPrincipalIdealRing R ∧ CompatibleResidueCardinals R) := by
  sorry

end OMA.S_mo_244099
