import OMAStatements.S_mo_401265
import Mathlib

/-!
Take a p-th root a of x in the algebraic closure and b = a seen in L = K(a), so x = b ^ p in L.
Any derivation D gives D (b ^ p) = p • b ^ (p - 1) • D b = 0 since L has characteristic p, while
the first Hasse derivative of x = X is 1, so the extension property would give 0 = 1 in L.
-/

theorem OMA.solution : type_of% @OMA.S_mo_401265.main := by
  intro k _ _ p _ _ K x
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) x)
    (Nat.Prime.pos (Fact.out : Nat.Prime p))
  refine ⟨a, ha, ?_⟩
  intro L
  rintro ⟨D, hD⟩
  let b : L := ⟨a, IntermediateField.subset_adjoin K {a} rfl⟩
  have hb : algebraMap K L x = b ^ p := Subtype.ext ha.symm
  have hx : LaurentSeries.hasseDeriv k 1 x = 1 := by
    rw [show x = HahnSeries.single 1 1 from rfl, LaurentSeries.hasseDeriv_single]
    simp
  have hpL : (p : L) = 0 := by
    rw [← map_natCast (algebraMap K L) p, ← map_natCast (HahnSeries.C (Γ := ℤ) (R := k)) p,
      CharP.cast_eq_zero, map_zero, map_zero]
  have h1 := hD x
  rw [hb, Derivation.leibniz_pow, hx, map_one, nsmul_eq_mul, hpL, zero_mul] at h1
  exact zero_ne_one h1
