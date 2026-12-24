import OMAStatements.S_mo_286203
import Mathlib

open OMA.S_mo_286203

namespace OMAMo286203Proof

private lemma conormal_iso_and_inj {k : Type*} [Field k] (n : ℕ)
    (f : MvPolynomial (Fin n) k) (hf0 : f ≠ 0) (hp : (Ideal.span {f}).IsPrime) :
    (Nonempty ((((Ideal.span {f} : Submodule (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k)) ⧸
        Submodule.comap (Ideal.span {f} : Submodule _ _).subtype (Ideal.span {f} ^ 2))) ≃ₗ[MvPolynomial (Fin n) k]
      (MvPolynomial (Fin n) k ⧸ Ideal.span {f}))) ∧
    ((∃ i : Fin n, MvPolynomial.pderiv i f ∉ Ideal.span {f}) →
      Function.Injective (conormalMap f)) := by
  let P := MvPolynomial (Fin n) k
  let I : Ideal P := Ideal.span {f}
  let R := P ⧸ I
  constructor
  · -- Surjective P-linear map φ : P →ₗ[P] I/I², p ↦ [p * f]
    let Ksub : Submodule P (I : Submodule P P) :=
      Submodule.comap (I : Submodule P P).subtype (I ^ 2 : Ideal P)
    let toI : P →ₗ[P] (I : Submodule P P) :=
      { toFun := fun p => ⟨p * f, Ideal.mem_span_singleton.mpr ⟨p, (mul_comm f p).symm⟩⟩
        map_add' := fun p q => Subtype.ext (add_mul p q f)
        map_smul' := fun c p => Subtype.ext (mul_assoc c p f) }
    let φ : P →ₗ[P] ((I : Submodule P P) ⧸ Ksub) := Ksub.mkQ.comp toI
    have hsurj : Function.Surjective φ := by
      intro x
      induction x using Submodule.Quotient.induction_on with
      | H y =>
        rcases Ideal.mem_span_singleton.mp y.2 with ⟨p, hp_eq⟩
        refine ⟨p, ?_⟩
        change Submodule.Quotient.mk (toI p) = Submodule.Quotient.mk y
        congr 1
        apply Subtype.ext
        exact (mul_comm p f).trans hp_eq.symm
    have hker : LinearMap.ker φ = (I : Submodule P P) := by
      ext p
      rw [LinearMap.mem_ker]
      change Submodule.Quotient.mk (toI p) = 0 ↔ p ∈ I
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
      change p * f ∈ I ^ 2 ↔ p ∈ I
      rw [show I ^ 2 = Ideal.span {f ^ 2} from by
        change Ideal.span {f} ^ 2 = Ideal.span {f ^ 2}
        rw [Ideal.span_singleton_pow]]
      rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton]
      constructor
      · rintro ⟨q, hq⟩
        refine ⟨q, ?_⟩
        have hmul : f * p = f * (f * q) := by
          calc f * p = p * f := mul_comm f p
            _ = f ^ 2 * q := hq
            _ = f * (f * q) := by ring
        exact mul_left_cancel₀ hf0 hmul
      · rintro ⟨q, rfl⟩
        exact ⟨q, by ring⟩
    let e1 := φ.quotKerEquivOfSurjective hsurj
    let e2 : (P ⧸ LinearMap.ker φ) ≃ₗ[P] (P ⧸ I) :=
      Submodule.quotEquivOfEq _ _ hker
    exact ⟨e1.symm.trans e2⟩
  · rintro ⟨i, hi⟩
    have hI : I.IsPrime := hp
    have hD : IsDomain R := Ideal.Quotient.isDomain I
    have hdi_ne : Ideal.Quotient.mk I (MvPolynomial.pderiv i f) ≠ 0 := by
      intro h0
      exact hi (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    rw [injective_iff_map_eq_zero]
    intro r hr
    have hi_eq : r * Ideal.Quotient.mk I (MvPolynomial.pderiv i f) = 0 := congrFun hr i
    exact (mul_eq_zero.mp hi_eq).resolve_right hdi_ne

private lemma conePoly_irreducible (k : Type*) [Field k] [NeZero (2 : k)] :
    Irreducible (conePoly k) := by
  -- Map MvPolynomial (Fin 3) k ≃ₐ[k] Polynomial (MvPolynomial (Fin 2) k) sending X 0 ↦ X, X 1 ↦ C (X 0), X 2 ↦ C (X 1)
  let Q := MvPolynomial (Fin 2) k
  let toPoly : MvPolynomial (Fin 3) k →ₐ[k] Polynomial Q :=
    MvPolynomial.aeval ![Polynomial.X, Polynomial.C (MvPolynomial.X 0), Polynomial.C (MvPolynomial.X 1)]
  let fromQ : Q →ₐ[k] MvPolynomial (Fin 3) k :=
    MvPolynomial.aeval ![MvPolynomial.X 1, MvPolynomial.X 2]
  let fromPoly : Polynomial Q →ₐ[k] MvPolynomial (Fin 3) k :=
    Polynomial.aevalTower fromQ (MvPolynomial.X 0)
  have hcompC : ∀ p : Q, toPoly (fromQ p) = Polynomial.C p := by
    have heq : toPoly.comp fromQ = (Polynomial.CAlgHom : Q →ₐ[k] Polynomial Q) := by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i <;> simp [toPoly, fromQ]
    intro p; exact congrArg (fun φ : Q →ₐ[k] Polynomial Q => φ p) heq
  let e : MvPolynomial (Fin 3) k ≃ₐ[k] Polynomial Q :=
    AlgEquiv.ofAlgHom toPoly fromPoly
      (by
        apply Polynomial.algHom_ext'
        · apply MvPolynomial.algHom_ext
          intro i
          change toPoly (fromPoly (Polynomial.C (MvPolynomial.X i))) = Polynomial.C (MvPolynomial.X i)
          rw [show fromPoly (Polynomial.C (MvPolynomial.X i)) = fromQ (MvPolynomial.X i) from
            Polynomial.aevalTower_C _ _ _]
          exact hcompC (MvPolynomial.X i)
        · change toPoly (fromPoly Polynomial.X) = Polynomial.X
          rw [show fromPoly Polynomial.X = MvPolynomial.X 0 from Polynomial.aevalTower_X _ _]
          simp [toPoly])
      (by
        apply MvPolynomial.algHom_ext
        intro i; fin_cases i
        · change fromPoly (toPoly (MvPolynomial.X 0)) = MvPolynomial.X 0
          simp [toPoly, fromPoly]
        · change fromPoly (toPoly (MvPolynomial.X 1)) = MvPolynomial.X 1
          rw [show toPoly (MvPolynomial.X 1) = Polynomial.C (MvPolynomial.X 0) by simp [toPoly]]
          rw [show fromPoly (Polynomial.C (MvPolynomial.X 0)) = fromQ (MvPolynomial.X 0) from
            Polynomial.aevalTower_C _ _ _]
          rw [show fromQ (MvPolynomial.X 0) = MvPolynomial.X 1 from MvPolynomial.aeval_X _ _]
        · change fromPoly (toPoly (MvPolynomial.X 2)) = MvPolynomial.X 2
          rw [show toPoly (MvPolynomial.X 2) = Polynomial.C (MvPolynomial.X 1) by simp [toPoly]]
          rw [show fromPoly (Polynomial.C (MvPolynomial.X 1)) = fromQ (MvPolynomial.X 1) from
            Polynomial.aevalTower_C _ _ _]
          rw [show fromQ (MvPolynomial.X 1) = MvPolynomial.X 2 from MvPolynomial.aeval_X _ _])
  suffices h : Irreducible (toPoly (conePoly k)) by
    exact (MulEquiv.irreducible_iff e.toMulEquiv).mp h
  have hval : toPoly (conePoly k) =
      Polynomial.C (MvPolynomial.X 0) * Polynomial.X - Polynomial.C (MvPolynomial.X 1 ^ 2) := by
    change toPoly (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 ^ 2) = _
    rw [map_sub, map_mul, map_pow]
    simp [toPoly]
  rw [hval]
  set p : Polynomial Q :=
    Polynomial.C (MvPolynomial.X 0) * Polynomial.X - Polynomial.C (MvPolynomial.X 1 ^ 2)
  have hdeg : p.natDegree = 1 := by
    rw [show p = Polynomial.C (MvPolynomial.X 0) * Polynomial.X + Polynomial.C (-(MvPolynomial.X 1 ^ 2)) by
      simp [p, sub_eq_add_neg]]
    have hX0_ne : (MvPolynomial.X 0 : Q) ≠ 0 := MvPolynomial.X_ne_zero 0
    have h1 : (Polynomial.C (MvPolynomial.X 0 : Q) * Polynomial.X).natDegree = 1 := by
      rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hX0_ne) Polynomial.X_ne_zero,
        Polynomial.natDegree_C, Polynomial.natDegree_X]
    have h2 : (Polynomial.C (-(MvPolynomial.X 1 ^ 2 : Q))).natDegree = 0 :=
      Polynomial.natDegree_C _
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h1]
  have hp_ne : p ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  have hp_not_unit : ¬ IsUnit p := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hp_not_unit, ?_⟩
  intro a b hab
  have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hp_ne)
  have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hp_ne)
  have hdeg_ab : a.natDegree + b.natDegree = 1 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
  have hunit_of_deg0 : ∀ c d : Polynomial Q, p = c * d → c.natDegree = 0 → IsUnit c := by
    intro c d hcd hc0
    have hc_eq : c = Polynomial.C (c.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hc0
    set r : Q := c.coeff 0
    rw [hc_eq] at hcd
    have h0 := congrArg (fun q : Polynomial Q => q.coeff 0) hcd
    have h1 := congrArg (fun q : Polynomial Q => q.coeff 1) hcd
    simp only [p, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero,
      Polynomial.coeff_X_one, mul_zero, mul_one, Polynomial.coeff_C_zero,
      Polynomial.coeff_C_succ, zero_sub, sub_zero] at h0 h1
    -- r divides X 0 and X 1 ^ 2 in k[X 0, X 1]
    have hd0 : r ∣ MvPolynomial.X 0 := ⟨d.coeff 1, h1⟩
    have hd1 : r ∣ MvPolynomial.X 1 ^ 2 := ⟨-(d.coeff 0), by linear_combination -h0⟩
    -- Evaluate X 1 = 0 => r(X 0, 0) ∣ X 0, and evaluate X 0 = 0 => r(0, X 1) ∣ X 1^2
    -- Better: totalDegree or degreeOf! r divides X 0 so degreeOf 1 r = 0, and r divides X 1^2 so degreeOf 0 r = 0!
    have hr_ne : r ≠ 0 := by
      intro hrz; rw [hrz, zero_mul] at h1
      exact MvPolynomial.X_ne_zero 0 h1
    have hdeg1_le : MvPolynomial.degreeOf 1 r ≤ MvPolynomial.degreeOf 1 (MvPolynomial.X 0 : Q) := by
      rcases hd0 with ⟨u, hu⟩
      have hu_ne : u ≠ 0 := by intro huz; rw [huz, mul_zero] at hu; exact MvPolynomial.X_ne_zero 0 hu
      rw [hu, MvPolynomial.degreeOf_mul_eq hr_ne hu_ne]; omega
    have hdeg0_le : MvPolynomial.degreeOf 0 r ≤ MvPolynomial.degreeOf 0 (MvPolynomial.X 1 ^ 2 : Q) := by
      rcases hd1 with ⟨u, hu⟩
      have hu_ne : u ≠ 0 := by
        intro huz; rw [huz, mul_zero] at hu
        exact pow_ne_zero 2 (MvPolynomial.X_ne_zero 1) hu
      rw [hu, MvPolynomial.degreeOf_mul_eq hr_ne hu_ne]; omega
    have hx0_d1 : MvPolynomial.degreeOf 1 (MvPolynomial.X 0 : Q) = 0 := by
      simp [MvPolynomial.degreeOf_X_of_ne]
    have hx1_d0 : MvPolynomial.degreeOf 0 (MvPolynomial.X 1 ^ 2 : Q) = 0 := by
      rw [sq, MvPolynomial.degreeOf_mul_eq (MvPolynomial.X_ne_zero 1) (MvPolynomial.X_ne_zero 1)]
      simp [MvPolynomial.degreeOf_X_of_ne]
    have hr_d0 : MvPolynomial.degreeOf 0 r = 0 := by omega
    have hr_d1 : MvPolynomial.degreeOf 1 r = 0 := by omega
    have hr_const : r = MvPolynomial.C (MvPolynomial.coeff 0 r) := by
      ext s
      by_cases hs : s = 0
      · subst hs; simp [MvPolynomial.coeff_C]
      · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hs)]
        by_contra hne
        have hmem : s ∈ r.support := MvPolynomial.mem_support_iff.mpr hne
        have h0s : s 0 = 0 := Nat.eq_zero_of_le_zero (by
          calc s 0 ≤ MvPolynomial.degreeOf 0 r := MvPolynomial.le_degreeOf_of_mem_support 0 hmem
            _ = 0 := hr_d0)
        have h1s : s 1 = 0 := Nat.eq_zero_of_le_zero (by
          calc s 1 ≤ MvPolynomial.degreeOf 1 r := MvPolynomial.le_degreeOf_of_mem_support 1 hmem
            _ = 0 := hr_d1)
        apply hs; ext i; fin_cases i
        · exact h0s
        · exact h1s
    have hcoeff_ne : MvPolynomial.coeff 0 r ≠ 0 := by
      intro hcz; rw [hcz, map_zero] at hr_const; exact hr_ne hr_const
    rw [hc_eq, hr_const]
    exact isUnit_iff_exists_inv.mpr ⟨Polynomial.C (MvPolynomial.C (MvPolynomial.coeff 0 r)⁻¹), by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ hcoeff_ne, map_one, map_one]⟩
  rcases (show a.natDegree = 0 ∨ b.natDegree = 0 by omega) with ha_zero | hb_zero
  · exact Or.inl (hunit_of_deg0 a b hab ha_zero)
  · exact Or.inr (hunit_of_deg0 b a (hab.trans (mul_comm a b)) hb_zero)

private lemma cone_part (k : Type*) [Field k] [NeZero (2 : k)] :
    Irreducible (conePoly k) ∧
    (Ideal.span {conePoly k}).IsPrime ∧
    Function.Injective (conormalMap (conePoly k)) ∧
    (∀ i : Fin 3,
      evalOrigin k (Ideal.Quotient.mk (Ideal.span {conePoly k}) (MvPolynomial.pderiv i (conePoly k))) = 0) ∧
    (∀ r : MvPolynomial (Fin 3) k ⧸ Ideal.span {conePoly k},
      ∀ i : Fin 3, evalOrigin k (conormalMap (conePoly k) r i) = 0) := by
  have hirr : Irreducible (conePoly k) := conePoly_irreducible k
  have hprime_el : Prime (conePoly k) := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
  have hprime : (Ideal.span {conePoly k}).IsPrime :=
    Ideal.span_singleton_prime hirr.ne_zero |>.mpr hprime_el
  have hpd0 : MvPolynomial.pderiv 0 (conePoly k) = MvPolynomial.X 1 := by
    simp [conePoly]
  have hpd1 : MvPolynomial.pderiv 1 (conePoly k) = MvPolynomial.X 0 := by
    simp [conePoly]
  have hpd2 : MvPolynomial.pderiv 2 (conePoly k) = -(2 : MvPolynomial (Fin 3) k) * MvPolynomial.X 2 := by
    simp [conePoly]
  have hnot_mem : MvPolynomial.pderiv 0 (conePoly k) ∉ Ideal.span {conePoly k} := by
    rw [hpd0, Ideal.mem_span_singleton]
    rintro ⟨q, hq⟩
    have hev := congrArg (MvPolynomial.eval ![0, 1, 0]) hq
    simp [conePoly] at hev
  have hinj : Function.Injective (conormalMap (conePoly k)) :=
    (conormal_iso_and_inj 3 (conePoly k) hirr.ne_zero hprime).2 ⟨0, hnot_mem⟩
  have hjac0 : ∀ i : Fin 3,
      evalOrigin k (Ideal.Quotient.mk (Ideal.span {conePoly k}) (MvPolynomial.pderiv i (conePoly k))) = 0 := by
    intro i
    change MvPolynomial.eval ![0, 0, 0] (MvPolynomial.pderiv i (conePoly k)) = 0
    fin_cases i <;> simp [hpd0, hpd1, hpd2]
  refine ⟨hirr, hprime, hinj, hjac0, ?_⟩
  intro r i
  change evalOrigin k (r * Ideal.Quotient.mk (Ideal.span {conePoly k}) (MvPolynomial.pderiv i (conePoly k))) = 0
  rw [map_mul, hjac0 i, mul_zero]

private lemma doublePt_not_inj (k : Type*) [Field k] [NeZero (2 : k)] :
    ¬ Function.Injective (conormalMap (doublePtPoly k)) := by
  intro hinj
  let I : Ideal (MvPolynomial (Fin 1) k) := Ideal.span {doublePtPoly k}
  let xbar : MvPolynomial (Fin 1) k ⧸ I := Ideal.Quotient.mk I (MvPolynomial.X 0)
  have hx_map : conormalMap (doublePtPoly k) xbar = 0 := by
    ext i
    fin_cases i
    change xbar * Ideal.Quotient.mk I (MvPolynomial.pderiv 0 (doublePtPoly k)) = 0
    have hpd : MvPolynomial.pderiv 0 (doublePtPoly k) = 2 * MvPolynomial.X 0 := by
      simp [doublePtPoly]
    rw [hpd]
    change Ideal.Quotient.mk I (MvPolynomial.X 0 * (2 * MvPolynomial.X 0)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    refine Ideal.mem_span_singleton.mpr ⟨2, ?_⟩
    simp [doublePtPoly]; ring
  have hx0 : xbar = 0 := hinj (hx_map.trans (map_zero _).symm)
  have hmem : (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) ∈ I :=
    Ideal.Quotient.eq_zero_iff_mem.mp hx0
  rw [Ideal.mem_span_singleton] at hmem
  rcases hmem with ⟨q, hq⟩
  have hdeg := congrArg (MvPolynomial.degreeOf 0) hq
  by_cases hq0 : q = 0
  · rw [hq0, mul_zero] at hq
    exact MvPolynomial.X_ne_zero 0 hq
  · have hg0 : doublePtPoly k ≠ 0 := pow_ne_zero 2 (MvPolynomial.X_ne_zero 0)
    rw [MvPolynomial.degreeOf_mul_eq hg0 hq0, doublePtPoly, sq,
      MvPolynomial.degreeOf_mul_eq (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 0)] at hdeg
    simp [MvPolynomial.degreeOf_X_self] at hdeg
    omega

end OMAMo286203Proof

theorem OMA.solution : type_of% @OMA.S_mo_286203.main := by
  intro k _ _
  exact ⟨OMAMo286203Proof.conormal_iso_and_inj,
         OMAMo286203Proof.cone_part k,
         OMAMo286203Proof.doublePt_not_inj k⟩
