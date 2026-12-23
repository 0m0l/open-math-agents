import OMAStatements.S_mo_103992

/-
Crux. For every commutative domain A with a ℂ-algebra structure and every
t : A with t ≠ 0 and ¬ IsUnit t, let B = A ⧸ Ideal.span {t ^ 2}. The B-linear
map from Fin 1 → B to B ⊗[A] KaehlerDifferential ℂ A taking the basis vector
at 0 to 1 ⊗ₜ[A] KaehlerDifferential.D ℂ A (t ^ 2) has a nonzero kernel vector.
Its coordinate at 0 is the image of t in B.
-/

open AlgebraicGeometry CategoryTheory OMA.S_mo_103992
open scoped TensorProduct

private theorem square_fails {A : Type*} [CommRing A] [IsDomain A] [Algebra ℂ A]
    (t : A) (ht : t ≠ 0) (hnt : ¬ IsUnit t) :
    ¬ ChartSequence (Ideal.span {t ^ 2}) (fun _ : Fin 1 => t ^ 2) := by
  let I : Ideal A := Ideal.span {t ^ 2}
  let B := A ⧸ I
  let q : A →+* B := Ideal.Quotient.mk I
  have hq : q t ≠ 0 := by
    intro hz
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp ((Ideal.Quotient.eq_zero_iff_mem).mp hz)
    apply hnt
    refine isUnit_iff_exists_inv.mpr ⟨a, mul_left_cancel₀ ht ?_⟩
    calc
      t * (t * a) = a * t ^ 2 := by ring
      _ = t := ha
      _ = t * 1 := (mul_one t).symm
  have hq2 : q t * q t = 0 := by
    rw [← map_mul, ← pow_two]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
  let d := KaehlerDifferential.D ℂ A
  let L : (Fin 1 → B) →ₗ[B] B ⊗[A] KaehlerDifferential ℂ A :=
    (Pi.basisFun B (Fin 1)).constr B (fun _ => (1 : B) ⊗ₜ[A] d (t ^ 2))
  let e := Pi.basisFun B (Fin 1) (0 : Fin 1)
  have he : L e = (1 : B) ⊗ₜ[A] d (t ^ 2) := by
    exact Module.Basis.constr_basis _ _ _ _
  have htensor : (1 : B) ⊗ₜ[A] (t • d t) = q t • ((1 : B) ⊗ₜ[A] d t) := by
    rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul B t]
    rfl
  have hz : L (q t • e) = 0 := by
    rw [map_smul, he, pow_two, Derivation.leibniz, TensorProduct.tmul_add, htensor,
      smul_add, smul_smul, hq2, zero_smul, add_zero]
  intro H
  have hinj : Function.Injective L := H.1
  have h := hinj (hz.trans L.map_zero.symm)
  apply hq
  simpa [e, Pi.basisFun_apply, Pi.smul_apply, smul_eq_mul] using congrFun h (0 : Fin 1)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_103992.main) := by
  intro H
  let R := CommRingCat.of (Polynomial ℂ)
  let P := Spec R
  let p : P ⟶ Spec (CommRingCat.of ℂ) :=
    Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ)))
  letI : IsIntegral P := inferInstanceAs (IsIntegral (Spec R))
  letI : IsSeparated p := by dsimp [p]; infer_instance
  letI : QuasiCompact p := by dsimp [p, P]; infer_instance
  letI : LocallyOfFiniteType p :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  let U : P.affineOpens := ⟨⊤, isAffineOpen_top P⟩
  let E : R ≃+* Γ(P, U) := (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv
  let t : Γ(P, U) := E Polynomial.X
  have ht : t ≠ 0 := by
    intro hz
    exact Polynomial.X_ne_zero (E.injective (hz.trans E.map_zero.symm))
  have hnt : ¬ IsUnit t := by
    intro hu
    exact Polynomial.not_isUnit_X (by simpa [t] using hu.map E.symm.toMonoidHom)
  let I : Ideal Γ(P, U) := Ideal.span {t ^ 2}
  let D : Fin 1 → P.IdealSheafData := fun _ => Scheme.IdealSheafData.ofIdealTop I
  let f : Fin 1 → Γ(P, U) := fun _ => t ^ 2
  have hDU (j : Fin 1) : (D j).ideal U = I := by
    simp [D, U]
  have hreg : IsSMulRegular Γ(P, U) (t ^ 2) :=
    (IsRegular.of_ne_zero (pow_ne_zero 2 ht)).left
  have hf : LocalEquations D U f := fun j => ⟨hDU j, hreg⟩
  have hmem (x : P) : x ∈ U.1 := Set.mem_univ x
  have hCart : AreEffectiveCartier D := fun x => ⟨U, f, hmem x, hf⟩
  have hCI : IsCompleteIntersection D := by
    intro x _
    refine ⟨U, f, hmem x, hf, ?_⟩
    have hl : List.ofFn f = [t ^ 2] := by simp [List.ofFn_succ, f]
    rw [hl]
    refine ⟨(RingTheory.Sequence.isWeaklyRegular_singleton_iff _ _).2 hreg, ?_⟩
    change (⊤ : Ideal Γ(P, U)) ≠ Ideal.ofList [t ^ 2] • (⊤ : Ideal Γ(P, U))
    rw [Ideal.ofList_singleton, Ideal.smul_eq_mul, Ideal.mul_top]
    exact (Ideal.span_singleton_ne_top (fun h => hnt ((isUnit_pow_iff (Nat.succ_ne_zero 1)).mp h))).symm
  have hsum : (⨆ j, D j).ideal U = I := by
    have h : (⨆ j, D j) = D 0 := le_antisymm
      (iSup_le fun j => by rw [Subsingleton.elim j (0 : Fin 1)])
      (le_iSup D 0)
    exact (congrArg (fun J : P.IdealSheafData => J.ideal U) h).trans (hDU 0)
  letI : Algebra ℂ Γ(P, U) :=
    ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ p.appLE ⊤ U.1
      (by simp)).hom.toAlgebra
  have hc := H P p 1 D hCart hCI U f hf
  change ChartSequence ((⨆ j, D j).ideal U) f at hc
  rw [hsum] at hc
  exact square_fails t ht hnt hc
