import OMAStatements.S_mo_331706
import Mathlib

open MvPolynomial OMA.S_mo_331706

theorem OMA.solution : type_of% @OMA.S_mo_331706.main := by
  have hhartogs : ∀ (R : Type) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] (x y : R),
      IsRelPrime x y → x ≠ 0 → y ≠ 0 →
      ∀ q : FractionRing R,
      (∃ (a : R) (m : ℕ), q * algebraMap R (FractionRing R) (x ^ m) = algebraMap R (FractionRing R) a) →
      (∃ (b : R) (k : ℕ), q * algebraMap R (FractionRing R) (y ^ k) = algebraMap R (FractionRing R) b) →
      ∃ r : R, q = algebraMap R (FractionRing R) r := by
    intro R _ _ _ x y hrel hx _ q ⟨a, m, ham⟩ ⟨b, k, hbk⟩
    have hpow : IsRelPrime (x ^ m) (y ^ k) := hrel.pow_left.pow_right
    have hEq_frac : algebraMap R (FractionRing R) (a * y ^ k) =
        algebraMap R (FractionRing R) (b * x ^ m) := by
      simp only [map_mul]
      rw [← ham, ← hbk]; ring
    have hEq : a * y ^ k = b * x ^ m :=
      IsFractionRing.injective R (FractionRing R) hEq_frac
    obtain ⟨r, hr⟩ := hpow.dvd_of_dvd_mul_right ⟨b, by rw [hEq, mul_comm]⟩
    refine ⟨r, ?_⟩
    have hxm_ne : algebraMap R (FractionRing R) (x ^ m) ≠ 0 := by
      intro h0
      exact pow_ne_zero m hx (IsFractionRing.injective R (FractionRing R) (by rw [h0, map_zero]))
    apply mul_right_cancel₀ hxm_ne
    rw [ham, hr, map_mul, mul_comm]
  refine ⟨?_, hhartogs, ?_, ?_, ?_⟩
  · intro D inV hno
    let equivD : D ≃ {E : D // ¬ inV E} :=
      { toFun := fun E => ⟨E, hno E⟩
        invFun := fun E => E.1
        left_inv := fun _ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    let e : WeilDiv D ≃+ WeilDiv {E : D // ¬ inV E} :=
      { toFun := Finsupp.equivMapDomain equivD
        invFun := Finsupp.equivMapDomain equivD.symm
        left_inv := fun f => by ext x; simp
        right_inv := fun g => by ext x; simp
        map_add' := fun a b => by ext x; simp }
    refine ⟨⟨e⟩, fun P => ⟨P.map e.toAddMonoidHom, ⟨{
        toFun := QuotientAddGroup.lift P ((QuotientAddGroup.mk' (P.map e.toAddMonoidHom)).comp e.toAddMonoidHom) (fun x hx => by
          change QuotientAddGroup.mk (e x) = 0
          rw [QuotientAddGroup.eq_zero_iff]
          exact ⟨x, hx, rfl⟩)
        invFun := QuotientAddGroup.lift (P.map e.toAddMonoidHom) ((QuotientAddGroup.mk' P).comp e.symm.toAddMonoidHom) (fun y hy => by
          obtain ⟨x, hx, rfl⟩ := hy
          change QuotientAddGroup.mk (e.symm (e x)) = 0
          rw [e.symm_apply_apply, QuotientAddGroup.eq_zero_iff]
          exact hx)
        left_inv := fun q => by
          obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
          change QuotientAddGroup.mk (e.symm (e x)) = QuotientAddGroup.mk x
          rw [e.symm_apply_apply]
        right_inv := fun q => by
          obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
          change QuotientAddGroup.mk (e (e.symm y)) = QuotientAddGroup.mk y
          rw [e.apply_symm_apply]
        map_add' := fun a b => map_add _ a b }⟩⟩⟩
  · intro K _
    have hrel : IsRelPrime (X (0 : Fin 2) : MvPolynomial (Fin 2) K) (X (1 : Fin 2)) := by
      intro d hd0 hd1
      obtain ⟨a, ha⟩ := hd0
      obtain ⟨b, hb⟩ := hd1
      have h0_ne : (X (0 : Fin 2) : MvPolynomial (Fin 2) K) ≠ 0 := MvPolynomial.X_ne_zero _
      have hd_ne : d ≠ 0 := fun h => h0_ne (by rw [ha, h, zero_mul])
      have ha_ne : a ≠ 0 := fun h => h0_ne (by rw [ha, h, mul_zero])
      have hdeg0 : d.totalDegree + a.totalDegree = 1 := by
        have h := MvPolynomial.totalDegree_mul_of_isDomain hd_ne ha_ne
        rw [← ha, MvPolynomial.totalDegree_X] at h
        exact h.symm
      by_cases hd0_deg : d.totalDegree = 0
      · have hc : d = C (coeff 0 d) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd0_deg
        have hc_ne : coeff 0 d ≠ 0 := fun h => hd_ne (by rw [hc, h, map_zero])
        rw [hc]
        exact IsUnit.map MvPolynomial.C (isUnit_iff_ne_zero.mpr hc_ne)
      · exfalso
        have ha0_deg : a.totalDegree = 0 := by omega
        have hc : a = C (coeff 0 a) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp ha0_deg
        have hc_ne : coeff 0 a ≠ 0 := fun h => ha_ne (by rw [hc, h, map_zero])
        have hd_eq : d = C (coeff 0 a)⁻¹ * X 0 := by
          have : C (coeff 0 a) * d = X 0 := by rw [← hc, mul_comm]; exact ha.symm
          have := congrArg (fun p => C (coeff 0 a)⁻¹ * p) this
          simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul] at this
          exact this
        let pt : Fin 2 → K := fun i => if i.val = 1 then 1 else 0
        have hev := congrArg (MvPolynomial.eval pt) hb
        rw [hd_eq] at hev
        simp [pt] at hev
    exact ⟨hrel, fun q h0 h1 =>
      hhartogs (MvPolynomial (Fin 2) K) (X 0) (X 1) hrel
        (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1) q h0 h1⟩
  · intro R A B _ _ _ _ _ d I hI b hb
    obtain ⟨a, rfl⟩ := hb
    exact hI a
  · intro K _ ⟨r, hr⟩
    have h1 : algebraMap (Polynomial K) (FractionRing (Polynomial K)) (Polynomial.X * r) =
        algebraMap (Polynomial K) (FractionRing (Polynomial K)) 1 := by
      rw [map_mul, map_one]; exact hr
    have hp : Polynomial.X * r = 1 := IsFractionRing.injective _ _ h1
    have hc := congrArg (fun p : Polynomial K => p.eval 0) hp
    simp at hc
