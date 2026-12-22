import Mathlib

/-!
# Rank growth of elliptic curves in cyclotomic (Iwasawa) extensions

Question by kdt on MathOverflow: https://mathoverflow.net/questions/486158
Formalization by @dchaplinsky.
-/

namespace OMA.S_mo_486158

/-- For odd prime `p`, the degree-`p ^ n` layer of the cyclotomic ℤₚ-extension of ℚ.
The automorphisms killed by `p - 1` form the subgroup of order `p - 1`. -/
noncomputable def cyclotomicLayer (p n : ℕ) :
    IntermediateField ℚ (CyclotomicField (p ^ (n + 1)) ℚ) :=
  IntermediateField.fixedField (Subgroup.closure
    {σ : Gal(CyclotomicField (p ^ (n + 1)) ℚ/ℚ) | σ ^ (p - 1) = 1})

/-- The Mordell–Weil rank of the curve over the nth layer. -/
noncomputable def layerRank (E : WeierstrassCurve ℚ) (p n : ℕ) : ℕ := by
  classical
  exact Module.finrank ℤ (E.baseChange ↥(cyclotomicLayer p n)).toAffine.Point

/-- Good reduction with Frobenius trace prime to the residue characteristic. -/
def HasGoodOrdinaryReduction (E : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime] : Prop :=
  let W := (E.baseChange (Padic p)).minimal (PadicInt p)
  W.HasGoodReduction (PadicInt p) ∧
    ¬ (p : ℤ) ∣ ((p : ℤ) + 1 - (Nat.card (W.reduction (PadicInt p)).toAffine.Point : ℤ))

/-- Does equality of rank in two consecutive layers force equality in every later layer? -/
theorem main :
    ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ) [Fact p.Prime], Odd p →
      HasGoodOrdinaryReduction E p → ∀ n : ℕ,
        layerRank E p n = layerRank E p (n + 1) →
          ∀ m ≥ n + 1, layerRank E p m = layerRank E p n := by
  sorry

end OMA.S_mo_486158
