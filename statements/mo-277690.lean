import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Affine formal smoothness alone does not imply locally free differentials

Source: https://mathoverflow.net/questions/277690/formal-smoothness-implies-local-freeness-of-the-sheaf-of-relative-differentials

This addresses the original affine question. Finite generation of the
differential module is equivalent to local freeness of finite rank.
The affine infinitesimal lifting test alone does not ensure local freeness,
even if infinite rank is permitted. The base is the ring of eventually
constant rational sequences. The projective module has one idempotent summand
for each finite coordinate. Its symmetric algebra is formally smooth, but its
module of differentials is not free on any basic neighborhood of the point
obtained by augmentation and evaluation at the eventual value.
-/

namespace OMA.S_mo_277690

open Filter Set
open scoped DirectSum

/-- The value at `none` is required to be the eventual constant value. -/
def sequenceRing : Subring (Option ℕ → ℚ) where
  carrier := {f | ∀ᶠ n in atTop, f (some n) = f none}
  zero_mem' := .of_forall fun _ => rfl
  one_mem' := .of_forall fun _ => rfl
  add_mem' ha hb := by
    filter_upwards [ha, hb] with n hn hm
    exact congrArg₂ (· + ·) hn hm
  mul_mem' ha hb := by
    filter_upwards [ha, hb] with n hn hm
    exact congrArg₂ (· * ·) hn hm
  neg_mem' ha := by
    filter_upwards [ha] with n hn
    exact congrArg Neg.neg hn

abbrev Base := ↥sequenceRing

/-- Evaluation at a finite coordinate or at the eventual value. -/
def eval (p : Option ℕ) : Base →+* ℚ where
  toFun f := f.1 p
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- The idempotent supported at the indicated finite coordinate. -/
def coordinate (i : ℕ) : Base := ⟨fun p => if p = some i then 1 else 0, by
  filter_upwards [eventually_gt_atTop i] with n hn
  simp [Nat.ne_of_gt hn]⟩

abbrev Component (i : ℕ) := ↥(Ideal.span ({coordinate i} : Set Base))
abbrev Data := ⨁ i : ℕ, Component i
abbrev Total := SymmetricAlgebra Base Data

/-- The scalar point of the symmetric algebra with all generators set to zero. -/
noncomputable def point (p : Option ℕ) : Total →+* ℚ :=
  (eval p).comp (SymmetricAlgebra.algebraMapInv (R := Base) (M := Data)).toRingHom

abbrev Chart (b : Total) := Localization.Away b

/-- The point determined by the eventual value after augmentation. -/
noncomputable def limitPoint : PrimeSpectrum Total := ⟨RingHom.ker (point none), RingHom.ker_isPrime _⟩

/-- The finite-rank criterion for an affine formally smooth morphism, and an
example showing that local freeness itself can fail without a finiteness
hypothesis. The displayed localization is along the canonical differential map. -/
theorem main :
    (∀ (R A : Type) [CommRing R] [CommRing A] [Algebra R A] [Algebra.FormallySmooth R A],
      Module.Finite A Ω[A⁄R] ↔ ∀ p : PrimeSpectrum A, ∃ b : A, b ∉ p.asIdeal ∧
        Module.Free (Localization.Away b) Ω[Localization.Away b⁄R] ∧
        Module.Finite (Localization.Away b) Ω[Localization.Away b⁄R]) ∧
    Algebra.FormallySmooth Base Total ∧
    (∀ b : Total, IsLocalizedModule (Submonoid.powers b)
      (KaehlerDifferential.map Base Base Total (Chart b))) ∧
    ∀ b : Total, limitPoint ∈ PrimeSpectrum.basicOpen b →
      ¬ Module.Free (Chart b) Ω[Chart b⁄Base] := by
  sorry

end OMA.S_mo_277690
