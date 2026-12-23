import OMAStatements.S_mo_446272

open OMA.S_mo_446272

namespace OMA.P_mo_446272

open Polynomial

noncomputable section

abbrev U₁ := Matrix.unitaryGroup (Fin 1) ℂ

def signGroup : Subgroup U₁ where
  carrier := {g | g = 1 ∨ g = -1}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp
  inv_mem' := by
    rintro _ (rfl | rfl)
    · exact Or.inl inv_one
    · right
      apply inv_eq_of_mul_eq_one_right
      simp

lemma signGroup_finite : Finite signGroup := by
  change Finite ({g : U₁ | g = 1 ∨ g = -1} : Set U₁)
  change Finite ({1, -1} : Set U₁)
  infer_instance

lemma signGroup_free (g : U₁) (hg : g ∈ signGroup) (v : Fin 1 → ℂ)
    (hv : v ≠ 0) (hfix : g.val.mulVec v = v) : g = 1 := by
  change g = 1 ∨ g = -1 at hg
  rcases hg with rfl | rfl
  · rfl
  · exfalso
    apply hv
    have hneg : -v = v := by
      change (- (1 : Matrix (Fin 1) (Fin 1) ℂ)).mulVec v = v at hfix
      simpa [Matrix.neg_mulVec] using hfix
    funext i
    have hi : -(v i) = v i := congrFun hneg i
    change v i = 0
    linear_combination -hi / 2

abbrev univPoly := MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)

lemma pullback_one (p : MvPolynomial (Fin 1) ℂ) : pullbackPoly (1 : U₁) p = p := by
  have h : pullbackPoly (1 : U₁) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [pullbackPoly, Subsingleton.elim i (0 : Fin 1)]
  rw [h]
  rfl

lemma pullback_neg_one (p : MvPolynomial (Fin 1) ℂ) :
    univPoly (pullbackPoly (-1 : U₁) p) = (univPoly p).comp (-X) := by
  have h : univPoly.toAlgHom.comp (pullbackPoly (-1 : U₁)) =
      (Polynomial.aeval (-X)).comp univPoly.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    have hentry : (-1 : U₁).val 0 0 = -1 := by
      change (-(1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0 = -1
      simp
    simp [pullbackPoly, hentry, univPoly, MvPolynomial.uniqueAlgEquiv_apply]
  exact DFunLike.congr_fun h p

lemma invariant_iff (p : MvPolynomial (Fin 1) ℂ) :
    p ∈ quotientAlgebra signGroup ↔ (univPoly p).comp (-X) = univPoly p := by
  change (∀ g ∈ signGroup, pullbackPoly g p = p) ↔ _
  rw [← pullback_neg_one]
  constructor
  · intro h
    exact congrArg univPoly (h (-1) (Or.inr rfl))
  · intro h g hg
    change g = 1 ∨ g = -1 at hg
    rcases hg with rfl | rfl
    · exact pullback_one p
    · exact univPoly.injective h

lemma coeff_neg_comp (p : ℂ[X]) (n : ℕ) :
    (p.comp (-X)).coeff n = (-1) ^ n * p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, coeff_add, hp, hq, mul_add]
  | monomial k a =>
      have hc : (monomial k a).comp (-X) = monomial k (a * (-1) ^ k) := by
        rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, neg_pow]
        rw [show (-1 : ℂ[X]) = C (-1) by simp, ← C_pow, ← mul_assoc, ← C_mul,
          C_mul_X_pow_eq_monomial]
      rw [hc]
      by_cases h : k = n
      · subst n
        simp [mul_comm]
      · simp [coeff_monomial, h]

lemma expanded_fixed (p : ℂ[X]) : (expand ℂ 2 p).comp (-X) = expand ℂ 2 p := by
  ext n
  rw [coeff_neg_comp, coeff_expand (by decide : 0 < 2)]
  by_cases hn : 2 ∣ n
  · obtain ⟨k, rfl⟩ := hn
    simp [pow_mul]
  · simp [hn]

lemma expanded_surj (p : ℂ[X]) (hp : p.comp (-X) = p) :
    expand ℂ 2 (contract 2 p) = p := by
  ext n
  rw [coeff_expand (by decide : 0 < 2), coeff_contract (by decide : 2 ≠ 0)]
  split_ifs with hn
  · rw [Nat.div_mul_cancel hn]
  · have hodd : Odd n := by
      refine ⟨n / 2, ?_⟩
      have hmod : n % 2 ≠ 0 := fun h => hn (Nat.dvd_iff_mod_eq_zero.mpr h)
      omega
    have h := congrArg (fun q : ℂ[X] => q.coeff n) hp
    rw [coeff_neg_comp, hodd.neg_one_pow] at h
    symm
    apply add_self_eq_zero.mp
    linear_combination -h

def introduceSquare : ℂ[X] →ₐ[ℂ] quotientAlgebra signGroup :=
  (univPoly.symm.toAlgHom.comp (expand ℂ 2)).codRestrict _ fun p => by
    apply (invariant_iff _).2
    change (univPoly (univPoly.symm (expand ℂ 2 p))).comp (-X) =
      univPoly (univPoly.symm (expand ℂ 2 p))
    rw [AlgEquiv.apply_symm_apply]
    exact expanded_fixed p

lemma square_bijective : Function.Bijective introduceSquare := by
  constructor
  · intro p q h
    apply expand_injective (by decide : 0 < 2)
    apply univPoly.symm.injective
    exact congrArg Subtype.val h
  · intro p
    have hp := (invariant_iff p.val).1 p.property
    refine ⟨contract 2 (univPoly p.val), Subtype.ext ?_⟩
    change univPoly.symm (expand ℂ 2 (contract 2 (univPoly p.val))) = p.val
    rw [expanded_surj _ hp, AlgEquiv.symm_apply_apply]

lemma signQuotient_crepant : hasCrepantResolution (quotientAlgebra signGroup) 1 := by
  apply Or.inl
  letI : Algebra.Smooth ℂ ℂ[X] := {}
  exact Algebra.Smooth.of_equiv (AlgEquiv.ofBijective introduceSquare square_bijective)

end

end OMA.P_mo_446272

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_446272.main) := by
  open OMA.P_mo_446272 in
  intro h
  have hdet := h 1 signGroup signGroup_finite signGroup_free signQuotient_crepant (-1)
    (Or.inr rfl)
  change (- (1 : Matrix (Fin 1) (Fin 1) ℂ)).det = 1 at hdet
  norm_num [Matrix.det_neg] at hdet
