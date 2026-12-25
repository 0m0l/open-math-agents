import OMAStatements.S_mo_133959
import Mathlib

open LaurentPolynomial OMA.S_mo_133959

private lemma coeff_C_mul_T {K : Type} [Field K] (c : K) (n m : ℤ) :
    (C c * T n : LaurentPolynomial K).coeff m = if n = m then c else 0 := by
  rw [← LaurentPolynomial.smul_eq_C_mul, AddMonoidAlgebra.coeff_smul_apply,
    LaurentPolynomial.T_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

private lemma coeff_finset_sum {ι K : Type} [Field K] (s : Finset ι)
    (f : ι → LaurentPolynomial K) (m : ℤ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]

private lemma coeff_laurentDeriv {K : Type} [Field K] (p : LaurentPolynomial K) (m : ℤ) :
    (laurentDeriv K p).coeff m = ((m + 1 : ℤ) : K) * p.coeff (m + 1) := by
  have hlin : ∀ f : ℤ →₀ K,
      (laurentDeriv K ((AddMonoidAlgebra.coeffLinearEquiv K).symm f)).coeff m =
        ((m + 1 : ℤ) : K) * f (m + 1) := by
    intro f
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g ihf ihg =>
      rw [map_add, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        Finsupp.add_apply, ihf, ihg, mul_add]
    | single n c =>
      unfold laurentDeriv
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply, Finsupp.lsum_single, LinearMap.coe_mk, AddHom.coe_mk]
      rw [coeff_C_mul_T, Finsupp.single_apply]
      by_cases h : n = m + 1
      · subst h; simp
      · have h1 : n - 1 ≠ m := by omega
        rw [if_neg h1, if_neg h, mul_zero]
  have h := hlin (AddMonoidAlgebra.coeffLinearEquiv K p)
  simpa using h

theorem OMA.solution : type_of% @OMA.S_mo_133959.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ _
    constructor
    · intro p
      constructor
      · intro hp
        ext n
        by_cases hn : n = 0
        · subst hn; simp
        · have hc := congrArg (fun q : Polynomial K => q.coeff (n - 1)) hp
          rw [Polynomial.coeff_derivative, show n - 1 + 1 = n by omega, Polynomial.coeff_zero] at hc
          have hne : ((n - 1 + 1 : ℕ) : K) ≠ 0 := by
            exact_mod_cast (by omega : n - 1 + 1 ≠ 0)
          have h0 : p.coeff n = 0 :=
            (mul_eq_zero.mp hc).resolve_right (by
              rw [show ((n - 1 : ℕ) : K) + 1 = ((n - 1 + 1 : ℕ) : K) by push_cast; rfl]
              exact hne)
          rw [h0, Polynomial.coeff_C, if_neg hn]
      · intro hp; rw [hp, Polynomial.derivative_C]
    · intro p
      refine ⟨∑ i ∈ p.support, Polynomial.C (p.coeff i * ((i + 1 : ℕ) : K)⁻¹) * Polynomial.X ^ (i + 1), ?_⟩
      ext n
      rw [Polynomial.coeff_derivative, Polynomial.finsetSum_coeff]
      have hterm : ∀ i : ℕ, (Polynomial.C (p.coeff i * ((i + 1 : ℕ) : K)⁻¹) * Polynomial.X ^ (i + 1)).coeff (n + 1) =
          if i = n then p.coeff n * ((n + 1 : ℕ) : K)⁻¹ else 0 := by
        intro i
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases h : n + 1 = i + 1
        · have : i = n := by omega
          subst this; simp
        · have : i ≠ n := by omega
          rw [if_neg h, if_neg this, mul_zero]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq']
      by_cases hmem : n ∈ p.support
      · rw [if_pos hmem]
        have hne : ((n + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
        rw [show (n : K) + 1 = ((n + 1 : ℕ) : K) by push_cast; rfl, mul_assoc,
          inv_mul_cancel₀ hne, mul_one]
      · rw [if_neg hmem, zero_mul, Polynomial.notMem_support_iff.mp hmem]
  · intro K _ _
    have hker : LinearMap.range (laurentDeriv K) = LinearMap.ker (resZero K) := by
      ext q
      simp only [LinearMap.mem_range, LinearMap.mem_ker]
      constructor
      · rintro ⟨p, rfl⟩
        change (laurentDeriv K p).coeff (-1) = 0
        rw [coeff_laurentDeriv]; simp
      · intro hres
        change q.coeff (-1) = 0 at hres
        let p : LaurentPolynomial K :=
          ∑ m ∈ q.coeff.support.erase (-1), C (((m + 1 : ℤ) : K)⁻¹ * q.coeff m) * T (m + 1)
        refine ⟨p, ?_⟩
        ext m
        rw [coeff_laurentDeriv, coeff_finset_sum]
        have hterm : ∀ j : ℤ,
            (C (((j + 1 : ℤ) : K)⁻¹ * q.coeff j) * T (j + 1)).coeff (m + 1) =
            if j = m then ((m + 1 : ℤ) : K)⁻¹ * q.coeff m else 0 := by
          intro j
          rw [coeff_C_mul_T]
          by_cases h : j = m
          · subst h; simp
          · have h1 : j + 1 ≠ m + 1 := by omega
            rw [if_neg h1, if_neg h]
        simp_rw [hterm]
        rw [Finset.sum_ite_eq']
        by_cases hm1 : m = -1
        · subst hm1; simp [hres]
        · by_cases hmem : m ∈ q.coeff.support
          · rw [if_pos (Finset.mem_erase.mpr ⟨hm1, hmem⟩)]
            have hne : ((m + 1 : ℤ) : K) ≠ 0 := by exact_mod_cast (by omega : m + 1 ≠ 0)
            rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
          · rw [if_neg (fun h => hmem (Finset.mem_erase.mp h).2), mul_zero,
              Finsupp.notMem_support_iff.mp hmem]
    have hsurj : Function.Surjective (resZero K) := fun c =>
      ⟨C c * T (-1), by
        change (C c * T (-1)).coeff (-1) = c
        rw [coeff_C_mul_T, if_pos rfl]⟩
    refine ⟨?_, hker, hsurj, ?_⟩
    · intro p
      constructor
      · intro hp
        ext n
        by_cases hn : n = 0
        · subst hn; simp
        · have hc := congrArg (fun q : LaurentPolynomial K => q.coeff (n - 1)) hp
          rw [coeff_laurentDeriv, show n - 1 + 1 = n by ring,
            AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
          have hne : (n : K) ≠ 0 := by exact_mod_cast hn
          have h0 : p.coeff n = 0 := (mul_eq_zero.mp hc).resolve_left hne
          rw [h0, LaurentPolynomial.C_apply, if_neg hn]
      · intro hp
        ext m
        rw [coeff_laurentDeriv, hp]
        by_cases hm : m + 1 = 0
        · rw [hm]; simp
        · rw [LaurentPolynomial.C_apply, if_neg hm, mul_zero,
            AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    · let e := (Submodule.quotEquivOfEq _ _ hker).trans ((resZero K).quotKerEquivOfSurjective hsurj)
      rw [e.finrank_eq, Module.finrank_self]
  · intro n k hk hkn
    have h1 : n = (n - 1) + 1 := by omega
    have h2 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [h1, h2]
    rw [Nat.choose_succ_succ, show (k - 1).succ = k by omega, add_comm]
  · intro p hp
    have hpos : 0 < p := hp.out.pos
    constructor
    · rw [Polynomial.derivative_X_pow]
      simp
    · rintro ⟨q, hq⟩
      have hc := congrArg (fun r : Polynomial (ZMod p) => r.coeff (p - 1)) hq
      rw [Polynomial.coeff_derivative, show p - 1 + 1 = p by omega, Polynomial.coeff_X_pow,
        if_pos rfl, show ((p - 1 : ℕ) : ZMod p) + 1 = (p : ZMod p) by
          rw [← Nat.cast_add_one, show p - 1 + 1 = p by omega],
        ZMod.natCast_self, mul_zero] at hc
      exact zero_ne_one hc
