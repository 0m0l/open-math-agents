import OMAReductions.R_mo_302576_R1

-- Step mo-302576.R1.H1: hypothesis H1 of reduction mo-302576.R1
-- Credit: @Clavskob
-- Undo the triangular automorphism X0 -> a X0 + h(X1). The chain rule makes the Y-derivative of the
-- transformed second component constant, and in characteristic zero that forces it to be kY + g(X0).

open MvPolynomial OMA.S_mo_302576

theorem OMA.solution : OMA.R_mo_302576_R1.H1 := by
  intro p q a c h ha hc hp hj
  let H : MvPolynomial (Fin 2) ℂ := Polynomial.aeval (X 1) h
  let H' : MvPolynomial (Fin 2) ℂ := Polynomial.aeval (X 1) h.derivative
  have d0 : pderiv 0 H = 0 := by
    simp only [H, Derivation.map_aeval, pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide), smul_zero]
  have d1 : pderiv 1 H = H' := by
    simp only [H, H', Derivation.map_aeval, pderiv_X_self, smul_eq_mul, mul_one]
  let ψ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ := aeval ![C a⁻¹ * (X 0 - H), X 1]
  let φ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ := aeval ![C a * X 0 + H, X 1]
  have ψ0 : ψ (X 0) = C a⁻¹ * (X 0 - H) := by simp [ψ]
  have ψ1 : ψ (X 1) = X 1 := by simp [ψ]
  have ψP : ∀ f : Polynomial ℂ, ψ (Polynomial.aeval (X 1) f) = Polynomial.aeval (X 1) f := by
    intro f
    rw [← Polynomial.aeval_algHom_apply, ψ1]
  have hCa : (C a : MvPolynomial (Fin 2) ℂ) * C a⁻¹ = 1 := by
    rw [← C_mul, mul_inv_cancel₀ ha, C_1]
  have hψp : ψ p = X 0 := by
    have : ψ H = H := ψP h
    rw [hp, map_add, map_mul, ψ0, show Polynomial.aeval (X 1) h = H from rfl, this,
      show ψ (C a) = C a from ψ.commutes a, ← mul_assoc, hCa]
    ring
  have inv : φ.comp ψ = AlgHom.id ℂ _ := by
    have φ1 : φ (X 1) = X 1 := by simp [φ]
    have φH : φ H = H := by
      simp only [H]
      rw [← Polynomial.aeval_algHom_apply, φ1]
    apply algHom_ext
    intro i
    fin_cases i
    · show φ (ψ (X 0)) = X 0
      rw [ψ0, map_mul, map_sub, φH, show φ (C a⁻¹) = C a⁻¹ from φ.commutes _,
        show φ (X 0) = C a * X 0 + H by simp [φ], add_sub_cancel_right, ← mul_assoc,
        mul_comm (C a⁻¹), hCa, one_mul]
    · show φ (ψ (X 1)) = X 1
      rw [ψ1, φ1]
  have chain : ∀ f, pderiv 1 (ψ f) = ψ (pderiv 1 f - C a⁻¹ * H' * pderiv 0 f) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C r => simp [ψ]
    | add f g hf hg => simp only [map_add, hf, hg, map_sub, map_mul]; ring
    | mul_X f i hf =>
      have hH' : ψ H' = H' := ψP _
      have hC : ψ (C a⁻¹) = C a⁻¹ := ψ.commutes _
      fin_cases i
      · simp only [Fin.zero_eta, map_mul, pderiv_mul, hf, ψ0, map_sub, map_add, pderiv_C,
          pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide), pderiv_X_self, d1, hH', hC,
          mul_zero, mul_one, add_zero, map_zero]
        ring
      · simp only [Fin.mk_one, map_mul, pderiv_mul, hf, ψ1, map_sub, map_add,
          pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide), pderiv_X_self, hH', hC,
          mul_zero, mul_one, add_zero, map_zero]
        ring
  have dp0 : pderiv 0 p = C a := by
    rw [hp, map_add, show Polynomial.aeval (X 1) h = H from rfl, d0, add_zero, pderiv_C_mul,
      pderiv_X_self, mul_one]
  have dp1 : pderiv 1 p = H' := by
    rw [hp, map_add, show Polynomial.aeval (X 1) h = H from rfl, d1, pderiv_C_mul,
      pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide), mul_zero, zero_add]
  have hj' : pderiv 1 q - C a⁻¹ * H' * pderiv 0 q = C (a⁻¹ * c) := by
    have : C a * pderiv 1 q - H' * pderiv 0 q = C c := by
      rw [← hj, jac, dp0, dp1]
    rw [C_mul, ← this]
    linear_combination (-pderiv 1 q) * hCa
  let k : ℂ := a⁻¹ * c
  have hk : k ≠ 0 := mul_ne_zero (inv_ne_zero ha) hc
  let r := ψ q - C k * X 1
  have hr : pderiv 1 r = 0 := by
    simp only [r, map_sub, chain, hj', pderiv_C_mul, pderiv_X_self, mul_one]
    rw [show ψ (C k) = C k from ψ.commutes _, sub_self]
  have hvars : ∀ d ∈ r.support, d 1 = 0 := by
    intro d hd
    by_contra hne
    have hle : Finsupp.single 1 1 ≤ d := by
      rw [Finsupp.single_le_iff]; omega
    have key : coeff (d - Finsupp.single 1 1) (pderiv 1 r) = coeff d r * (d 1 : ℂ) := by
      conv_lhs => rw [r.as_sum, map_sum, coeff_sum]
      rw [Finset.sum_eq_single d]
      · rw [pderiv_monomial, coeff_monomial, if_pos rfl]
      · intro e _ hed
        rw [pderiv_monomial, coeff_monomial]
        split_ifs with he
        · by_cases he1 : e 1 = 0
          · simp [he1]
          · exfalso
            apply hed
            have hle' : Finsupp.single 1 1 ≤ e := by
              rw [Finsupp.single_le_iff]; omega
            rw [← tsub_add_cancel_of_le hle', he, tsub_add_cancel_of_le hle]
        · rfl
      · intro hn; exact absurd hd hn
    rw [hr, coeff_zero] at key
    exact mul_ne_zero (mem_support_iff.1 hd) (Nat.cast_ne_zero.2 hne) key.symm
  have hrmem : r ∈ supported ℂ ({0} : Set (Fin 2)) := by
    rw [mem_supported]
    intro i hi
    obtain ⟨d, hd, hid⟩ := (mem_vars i).1 hi
    have := hvars d hd
    fin_cases i
    · rfl
    · exact absurd this (Finsupp.mem_support_iff.1 hid)
  let B := Algebra.adjoin ℂ ({X 0, ψ q} : Set (MvPolynomial (Fin 2) ℂ))
  have hX0 : X 0 ∈ B := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hrB : r ∈ B := by
    refine Algebra.adjoin_mono ?_ hrmem
    rintro x ⟨i, hi, rfl⟩
    rw [Set.mem_singleton_iff.1 hi]
    exact Set.mem_insert _ _
  have hX1 : X 1 ∈ B := by
    have hq' : ψ q ∈ B := Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
    have : C k⁻¹ * (ψ q - r) = X 1 := by
      rw [show ψ q - r = C k * X 1 by simp only [r]; ring, ← mul_assoc, ← C_mul,
        inv_mul_cancel₀ hk, C_1, one_mul]
    rw [← this]
    exact B.mul_mem (B.algebraMap_mem _) (B.sub_mem hq' hrB)
  have hB : B = ⊤ := by
    rw [eq_top_iff, ← adjoin_range_X, Algebra.adjoin_le_iff]
    rintro x ⟨i, rfl⟩
    fin_cases i
    · exact hX0
    · exact hX1
  have hmap : (Algebra.adjoin ℂ ({p, q} : Set (MvPolynomial (Fin 2) ℂ))).map ψ = ⊤ := by
    rw [AlgHom.map_adjoin, Set.image_pair, hψp]
    exact hB
  rw [eq_top_iff]
  intro f _
  have : ψ f ∈ (Algebra.adjoin ℂ ({p, q} : Set (MvPolynomial (Fin 2) ℂ))).map ψ := by
    rw [hmap]; trivial
  obtain ⟨g, hg, hgf⟩ := this
  have hinj : Function.Injective ψ := Function.LeftInverse.injective (g := φ)
    fun x => DFunLike.congr_fun inv x
  exact hinj hgf ▸ hg
