import OMAStatements.S_mo_238254

-- Credit: @mjkang-estrella

namespace OMA.P_mo_238254

/-- In `R[X]` over a domain, an element integral over `R` is a constant. -/
theorem poly_const {R : Type*} [CommRing R] [IsDomain R] (p : Polynomial R)
    (h : IsIntegral R p) : ∃ r, p = Polynomial.C r := by
  obtain ⟨f, hm, hf⟩ := h
  have hc : f.comp p = 0 := by
    simpa [Polynomial.comp, Polynomial.algebraMap_eq] using hf
  have hdeg := Polynomial.natDegree_comp (p := f) (q := p)
  rw [hc, Polynomial.natDegree_zero] at hdeg
  rcases Nat.mul_eq_zero.mp hdeg.symm with h0 | h0
  · have : f = 1 := (Polynomial.Monic.natDegree_eq_zero (p := f) hm).mp h0
    subst this
    simp at hc
  · exact ⟨_, Polynomial.eq_C_of_natDegree_eq_zero h0⟩

/-- In `K[X₁,…,Xₙ]`, an element integral over `K` is a constant. -/
theorem mv_const (K : Type*) [Field K] :
    ∀ (n : ℕ) (p : MvPolynomial (Fin n) K), IsIntegral K p → ∃ c, p = MvPolynomial.C c := by
  intro n
  induction n with
  | zero => intro p _; exact ⟨_, MvPolynomial.eq_C_of_isEmpty p⟩
  | succ n ih =>
    intro p hp
    have hq : IsIntegral K (MvPolynomial.finSuccEquiv K n p) := hp.map (MvPolynomial.finSuccEquiv K n)
    have hq' : IsIntegral (MvPolynomial (Fin n) K) (MvPolynomial.finSuccEquiv K n p) :=
      hq.tower_top
    obtain ⟨r, hr⟩ := poly_const _ hq'
    have hrK : IsIntegral K r := by
      have h1 : IsIntegral K (algebraMap (MvPolynomial (Fin n) K)
          (Polynomial (MvPolynomial (Fin n) K)) r) := by
        rw [Polynomial.algebraMap_eq, ← hr]; exact hq
      exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom K (MvPolynomial (Fin n) K)
        (Polynomial (MvPolynomial (Fin n) K))) (Polynomial.C_injective)).mp h1
    obtain ⟨c, rfl⟩ := ih r hrK
    refine ⟨c, ?_⟩
    have : p = (MvPolynomial.finSuccEquiv K n).symm (algebraMap K _ c) := by
      rw [← AlgEquiv.symm_apply_apply (MvPolynomial.finSuccEquiv K n) p, hr]
      rfl
    rw [this, AlgEquiv.commutes]
    rfl

/-- Elements of `K(X₁,…,Xₙ)` integral over `k` come from `k`-integral elements of `K`. -/
theorem frac_const (k K : Type*) [Field k] [Field K] [Algebra k K] (n : ℕ)
    (x : FractionRing (MvPolynomial (Fin n) K)) (hx : IsIntegral k x) :
    ∃ y : K, IsIntegral k y ∧ algebraMap K (FractionRing (MvPolynomial (Fin n) K)) y = x := by
  have hx' : IsIntegral (MvPolynomial (Fin n) K) x := hx.tower_top
  obtain ⟨p, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hx'
  have hpk : IsIntegral k p :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom k (MvPolynomial (Fin n) K)
      (FractionRing (MvPolynomial (Fin n) K))) (IsFractionRing.injective _ _)).mp hx
  obtain ⟨c, rfl⟩ := mv_const K n p hpk.tower_top
  refine ⟨c, ?_, ?_⟩
  · have h1 : IsIntegral k (algebraMap K (MvPolynomial (Fin n) K) c) := by
      rw [MvPolynomial.algebraMap_eq]; exact hpk
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom k K (MvPolynomial (Fin n) K))
      (MvPolynomial.C_injective _ _)).mp h1
  · rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin n) K)
      (FractionRing (MvPolynomial (Fin n) K)), MvPolynomial.algebraMap_eq]

theorem map_ic (k K : Type*) [Field k] [Field K] [Algebra k K] (n : ℕ) :
    (integralClosure k K).map (IsScalarTower.toAlgHom k K (FractionRing (MvPolynomial (Fin n) K))) =
      integralClosure k (FractionRing (MvPolynomial (Fin n) K)) := by
  ext x
  simp only [Subalgebra.mem_map, mem_integralClosure_iff, IsScalarTower.coe_toAlgHom']
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy.map (IsScalarTower.toAlgHom k K (FractionRing (MvPolynomial (Fin n) K)))
  · intro hx
    obtain ⟨y, hy, rfl⟩ := frac_const k K n x hx
    exact ⟨y, hy, rfl⟩

noncomputable def icEquiv (k K : Type*) [Field k] [Field K] [Algebra k K] (n : ℕ) :
    integralClosure k K ≃ₐ[k] integralClosure k (FractionRing (MvPolynomial (Fin n) K)) :=
  (Subalgebra.equivMapOfInjective _ _
    (IsScalarTower.toAlgHom k K (FractionRing (MvPolynomial (Fin n) K))).toRingHom.injective).trans
    (Subalgebra.equivOfEq _ _ (map_ic k K n))

end OMA.P_mo_238254

open OMA.P_mo_238254 in
theorem OMA.solution : type_of% @OMA.S_mo_238254.main := by
  intro k K L _ _ _ _ _ n e
  have E : integralClosure k K ≃ₐ[k] integralClosure k L :=
    ((icEquiv k K n).trans ((Subalgebra.equivMapOfInjective _ (e : _ →ₐ[k] _) e.injective).trans
      (Subalgebra.equivOfEq _ _ (integralClosure_map_algEquiv (R := k) e)))).trans
      (icEquiv k L n).symm
  refine ⟨⟨E⟩, fun hK hL => ?_⟩
  have hK' : integralClosure k K = ⊤ := integralClosure_eq_top_iff.mpr inferInstance
  have hL' : integralClosure k L = ⊤ := integralClosure_eq_top_iff.mpr inferInstance
  exact ⟨((Subalgebra.topEquiv.symm.trans (Subalgebra.equivOfEq _ _ hK'.symm)).trans E).trans
    ((Subalgebra.equivOfEq _ _ hL').trans Subalgebra.topEquiv)⟩
