import Mathlib

/-!
Source: https://mathoverflow.net/questions/67872
Mazur, Modular curves and the Eisenstein ideal, p. 46, discussion after Theorem (1.4):
https://numdam.org/item/10.1007/BF02684339.pdf#page=15

The post asks for the patching argument used in the discussion. We state its
isomorphism descent step for the two existing finite flat group schemes.
An isomorphism over ℤ[1/(pN)] and an isomorphism over ℤ_p that agree over ℚ_p
extend uniquely to an isomorphism over ℤ[1/N]. We use the dual formulation
on their coordinate Hopf algebras. Finite flat coordinate algebras are
finite free over ℤ[1/N], a localization of the PID ℤ.

Fontaine provides the isomorphism at p, and the generic Galois module
provides the isomorphism away from p, where the p-primary group schemes
are finite étale. The patching step itself applies to all finite flat
affine group schemes and only needs p prime and p not dividing N.
-/

namespace OMA.S_mo_67872

open scoped TensorProduct

abbrev Base (N : ℕ) := Localization.Away (N : ℤ)
abbrev Away (p N : ℕ) := Localization.Away ((p : ℤ) * (N : ℤ))

variable (p N : ℕ) [Fact p.Prime] [Fact (¬ p ∣ N)]

noncomputable instance awayAlgebra : Algebra (Base N) (Away p N) :=
  (IsLocalization.Away.awayToAwayLeft (S := Base N) (P := Away p N) (N : ℤ) (p : ℤ)).toAlgebra

noncomputable instance padicAlgebra : Algebra (Base N) ℤ_[p] :=
  (IsLocalization.Away.lift (S := Base N) (N : ℤ) (g := Int.castRingHom ℤ_[p]) (by
    change IsUnit (N : ℤ_[p])
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mpr (Fact.out : ¬ p ∣ N))).toAlgebra

noncomputable instance fieldAlgebra : Algebra (Base N) ℚ_[p] :=
  ((algebraMap ℤ_[p] ℚ_[p]).comp (algebraMap (Base N) ℤ_[p])).toAlgebra

noncomputable def awayToFieldRing : Away p N →+* ℚ_[p] :=
  IsLocalization.Away.lift ((p : ℤ) * (N : ℤ)) (g := Int.castRingHom ℚ_[p]) (by
    have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    have hN : N ≠ 0 := fun h => (Fact.out : ¬ p ∣ N) (h ▸ dvd_zero p)
    simp [isUnit_iff_ne_zero, hp, hN])

noncomputable def awayToField : Away p N →ₐ[Base N] ℚ_[p] where
  __ := awayToFieldRing p N
  commutes' := by
    intro r
    have h : (awayToFieldRing p N).comp (algebraMap (Base N) (Away p N)) =
        algebraMap (Base N) ℚ_[p] := by
      apply IsLocalization.ringHom_ext (Submonoid.powers (N : ℤ))
      exact Subsingleton.elim _ _
    exact RingHom.congr_fun h r

noncomputable def padicToField : ℤ_[p] →ₐ[Base N] ℚ_[p] where
  __ := algebraMap ℤ_[p] ℚ_[p]
  commutes' _ := rfl

/-- Compare two base changes on the image of each element of the original algebra. -/
def Agree {A B : Type} [CommRing A] [CommRing B]
    [HopfAlgebra (Base N) A] [HopfAlgebra (Base N) B]
    (eU : (Away p N ⊗[Base N] A) ≃ₐc[Away p N] (Away p N ⊗[Base N] B))
    (eP : (ℤ_[p] ⊗[Base N] A) ≃ₐc[ℤ_[p]] (ℤ_[p] ⊗[Base N] B)) : Prop :=
  ∀ a : A,
    TensorProduct.map (awayToField p N).toLinearMap (LinearMap.id (R := Base N))
      (eU (1 ⊗ₜ a)) =
    TensorProduct.map (padicToField p N).toLinearMap (LinearMap.id (R := Base N))
      (eP (1 ⊗ₜ a))

theorem main :
    ∀ (p N : ℕ) [Fact p.Prime] [Fact (¬ p ∣ N)]
    (A B : Type) [CommRing A] [CommRing B]
    [HopfAlgebra (Base N) A] [HopfAlgebra (Base N) B]
    [Module.Free (Base N) A] [Module.Finite (Base N) A]
    [Module.Free (Base N) B] [Module.Finite (Base N) B]
    (eU : (Away p N ⊗[Base N] A) ≃ₐc[Away p N] (Away p N ⊗[Base N] B))
    (eP : (ℤ_[p] ⊗[Base N] A) ≃ₐc[ℤ_[p]] (ℤ_[p] ⊗[Base N] B))
    (_ : Agree p N eU eP),
    ∃! e : A ≃ₐc[Base N] B,
      (∀ a : A, (1 ⊗ₜ e a : Away p N ⊗[Base N] B) = eU (1 ⊗ₜ a)) ∧
      (∀ a : A, (1 ⊗ₜ e a : ℤ_[p] ⊗[Base N] B) = eP (1 ⊗ₜ a)) := by
  sorry

end OMA.S_mo_67872
