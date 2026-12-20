import OMAStatements.S_mo_65154

-- Credit: @bigdegenenergy

namespace OMA.R_mo_65154_R1

open IntermediateField Module Polynomial
open OMA.S_mo_65154 (IsNonabelianSimple IsFiniteSolvableExt)

/-- Ground-field elements become powers of the relative degree after a solvable
base change. This does not require either Galois or simplicity hypothesis. -/
def H1 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (F E : IntermediateField k (AlgebraicClosure k))
    (hFE : F ≤ E), FiniteDimensional k E → ∀ a : k,
    ∃ K : IntermediateField k (AlgebraicClosure k), IsFiniteSolvableExt k K ∧
      ∃ z : (K ⊔ F : IntermediateField k (AlgebraicClosure k)),
        z ^ finrank (K ⊔ F : IntermediateField k (AlgebraicClosure k))
          (extendScalars (sup_le_sup_left hFE K)) = algebraMap k _ a

/-- The unresolved case: the prescribed element does not come from the ground field. -/
def H2 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (F E : IntermediateField k (AlgebraicClosure k))
    (hFE : F ≤ E), FiniteDimensional k E → IsGalois k F → IsGalois F (extendScalars hFE) →
    IsNonabelianSimple (F ≃ₐ[k] F) →
    IsNonabelianSimple (extendScalars hFE ≃ₐ[F] extendScalars hFE) →
    ∀ x : F, x ≠ 0 → x ∉ Set.range (Algebra.norm F : extendScalars hFE →* F) →
    x ∉ Set.range (algebraMap k F) →
    ∃ K : IntermediateField k (AlgebraicClosure k), IsFiniteSolvableExt k K ∧
      ∃ y : extendScalars (sup_le_sup_left hFE K),
        Algebra.norm (K ⊔ F : IntermediateField k (AlgebraicClosure k)) y =
          ⟨(x : AlgebraicClosure k), (le_sup_right : F ≤ K ⊔ F) x.2⟩

/-- Adjoin a root of order `[E:k]!` in a solvable splitting field. The relative
compositum degree is at most `[E:k]` and therefore divides this exponent. -/
theorem groundFieldCase : H1 := by
  classical
  intro k _ _ F E hFE hE a
  let n := finrank k E
  let d := n.factorial
  have hd : 0 < d := Nat.factorial_pos n
  letI : NeZero d := ⟨Nat.ne_of_gt hd⟩
  let p : Polynomial k := X ^ d - C a
  let K := adjoin k (p.rootSet (AlgebraicClosure k))
  letI : IsSplittingField k K p :=
    adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  letI : IsSplittingField k K (X ^ d - C a) := ‹IsSplittingField k K p›
  haveI : FiniteDimensional k K := IsSplittingField.finiteDimensional K p
  have hKG : IsGalois k K :=
    isGalois_iff.mpr ⟨Algebra.IsSeparable.of_integral k K, Normal.of_isSplittingField p⟩
  have hKS : Group.IsSolvable (K ≃ₐ[k] K) := by
    haveI : Group.IsSolvable p.Gal := gal_X_pow_sub_C_isSolvable d a
    let e : (K ≃ₐ[k] K) ≃* p.Gal := (IsSplittingField.algEquiv K p).autCongr
    exact Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective
  let B := K ⊔ F
  let D := K ⊔ E
  have hBD : B ≤ D := sup_le_sup_left hFE K
  let m := finrank B (extendScalars hBD)
  haveI : FiniteDimensional k D := finiteDimensional_sup K E
  haveI : FiniteDimensional k B :=
    FiniteDimensional.of_injective (inclusion hBD).toLinearMap (inclusion hBD).injective
  have hmul : finrank k B * m = finrank k D := by
    simpa only [m, ← relfinrank_eq_finrank_of_le hBD] using finrank_bot_mul_relfinrank hBD
  have hKB : finrank k K ≤ finrank k B :=
    finrank_le_of_le_right (le_sup_left : K ≤ B)
  have hm : 0 < m := by
    have hD : 0 < finrank k D := finrank_pos
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at hmul
    omega
  have hmn : m ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ (finrank_pos (R := k) (M := K))
    calc
      finrank k K * m ≤ finrank k B * m := Nat.mul_le_mul_right m hKB
      _ = finrank k D := hmul
      _ ≤ finrank k K * n := finrank_sup_le K E
  obtain ⟨q, hq⟩ : m ∣ d := Nat.dvd_factorial hm hmn
  let r : K := rootOfSplitsXPowSubC hd a K
  have hr : r ^ d = algebraMap k K a := rootOfSplitsXPowSubC_pow a K
  let i : K →ₐ[k] B := inclusion (le_sup_left : K ≤ B)
  refine ⟨K, ⟨K, le_rfl, inferInstance, hKG, hKS⟩, i r ^ q, ?_⟩
  change (i r ^ q) ^ m = algebraMap k B a
  rw [← pow_mul, Nat.mul_comm q m, ← hq, ← map_pow, hr, AlgHom.commutes]

theorem main : H1 → H2 → type_of% @OMA.S_mo_65154.main := by
  classical
  intro h1 h2 k _ _ F E hFE hE hF hEF hsF hsEF x hx hxN
  by_cases hk : x ∈ Set.range (algebraMap k F)
  · obtain ⟨a, rfl⟩ := hk
    obtain ⟨K, hK, z, hz⟩ := h1 k F E hFE hE a
    refine ⟨K, hK, algebraMap _ _ z, ?_⟩
    rw [Algebra.norm_algebraMap, hz]
    rfl
  · exact h2 k F E hFE hE hF hEF hsF hsEF x hx hxN hk

end OMA.R_mo_65154_R1
