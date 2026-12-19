import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.Algebra.Module.Torsion.Free

/-!
# The obstruction to the arithmetic Frobenius formula over an infinite residue field

Source: https://mathoverflow.net/questions/143922

For an infinite perfect residue field, no positive power of the absolute Frobenius can
act as an arithmetic Frobenius over that field. Also, no positive iterate of the
Frobenius operator of a nonzero isocrystal is linear over the fraction field of the
Witt vectors. The scalar compatibility is needed only on Witt vectors, so the
statement applies to every such operator and does not require perfectness explicitly.
-/

open Function

namespace OMA.S_mo_143922

abbrev CoefficientField (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] :=
  FractionRing (WittVector p k)

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k]
      (V : Type) [AddCommGroup V] [Nontrivial V] [Module (CoefficientField p k) V]
      (φ : V → V), Injective φ →
      (∀ (w : WittVector p k) (v : V),
        φ (algebraMap (WittVector p k) (CoefficientField p k) w • v) =
          algebraMap (WittVector p k) (CoefficientField p k) (WittVector.frobenius w) • φ v) →
      ∀ n : ℕ, 0 < n →
        (∀ (L : Type) [Field L] [Algebra k L] (σ : L ≃ₐ[k] L),
          ∃ x : k, σ (algebraMap k L x) ≠ algebraMap k L (x ^ (p ^ n))) ∧
        ∃ (a : CoefficientField p k) (v : V), φ^[n] (a • v) ≠ a • φ^[n] v := by
  sorry

end OMA.S_mo_143922
