import OMAStatements.S_mo_347525
import Mathlib

namespace OMA_H_S
open MvPolynomial OMA.S_mo_347525

lemma pe (n : ℕ) (g : MvPolynomial (Fin n) ℚ) :
    pontryaginEval n g = expand 2 (aeval (fun k : Fin n => esymm (Fin n) ℚ (k.1+1)) g) := by
  have : pontryaginEval n = (expand 2).comp (aeval (fun k : Fin n => esymm (Fin n) ℚ (k.1+1))) := by
    apply algHom_ext
    intro i
    simp only [pontryaginEval, AlgHom.comp_apply, aeval_X]
    rfl
  rw [this]; rfl

lemma symm_ex (n : ℕ) (q : MvPolynomial (Fin n) ℚ) (hq : q.IsSymmetric) :
    ∃ g, pontryaginEval n g = expand 2 q := by
  obtain ⟨g, hg⟩ := esymmAlgHom_surjective (σ := Fin n) ℚ (n := n) (by simp) ⟨q, hq⟩
  refine ⟨g, ?_⟩
  have := congrArg Subtype.val hg
  rw [esymmAlgHom_apply] at this
  rw [pe, this]

lemma symm_im (n : ℕ) (g : MvPolynomial (Fin n) ℚ) :
    (aeval (fun k : Fin n => esymm (Fin n) ℚ (k.1+1)) g).IsSymmetric := by
  have := (esymmAlgHom (Fin n) ℚ n g).2
  rw [mem_symmetricSubalgebra, esymmAlgHom_apply] at this
  exact this

lemma sp_exp (n : ℕ) (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) (q : MvPolynomial (Fin n) ℚ) :
    signedPermHom n σ ε (expand 2 q) = expand 2 (rename σ q) := by
  have : (signedPermHom n σ ε).comp (expand 2) = (expand 2).comp (rename σ) := by
    apply algHom_ext
    intro i
    simp only [AlgHom.comp_apply, expand_X, rename_X, map_pow, signedPermHom, aeval_X]
    split <;> simp
  exact DFunLike.congr_fun this q

lemma sp_pe (n : ℕ) (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) (g : MvPolynomial (Fin n) ℚ) :
    signedPermHom n σ ε (pontryaginEval n g) = pontryaginEval n g := by
  rw [pe, sp_exp, symm_im n g σ]

lemma sp_e (n : ℕ) (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) :
    signedPermHom n σ ε (eulerPoly n) =
      (-1 : ℚ) ^ (Finset.univ.filter fun i => ε i = true).card • eulerPoly n := by
  simp only [eulerPoly, map_prod, signedPermHom, aeval_X]
  rw [Finset.prod_smul, Equiv.prod_comp σ (fun i => (X i : MvPolynomial (Fin n) ℚ)),
    Finset.prod_ite]
  simp

lemma flip_coeff (n : ℕ) (ε : Fin n → Bool) (f : MvPolynomial (Fin n) ℚ) (m : Fin n →₀ ℕ) :
    coeff m (signedPermHom n 1 ε f) = (∏ i, (if ε i then (-1:ℚ) else 1) ^ m i) * coeff m f := by
  induction f using MvPolynomial.induction_on' with
  | monomial d c =>
    have : signedPermHom n 1 ε (monomial d c)
        = monomial d ((∏ i, (if ε i then (-1:ℚ) else 1) ^ d i) * c) := by
      rw [signedPermHom, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      simp only [Equiv.Perm.one_apply, smul_pow]
      rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      simp only [Finset.prod_smul, algebraMap_eq, map_mul]
      rw [smul_eq_C_mul]
      ring
    rw [this, coeff_monomial, coeff_monomial]
    split
    · subst_vars; rfl
    · simp
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq, mul_add]

noncomputable def one (n : ℕ) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => 1)

lemma one_apply' (n : ℕ) (i : Fin n) : one n i = 1 := rfl

lemma e_mono (n : ℕ) : eulerPoly n = monomial (one n) 1 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [eulerPoly, one_apply']

lemma half (n : ℕ) (f : MvPolynomial (Fin n) ℚ) (hf : ∀ σ : Equiv.Perm (Fin n), rename σ f = f)
    (s : Fin n →₀ ℕ) (hs : ∀ σ : Equiv.Perm (Fin n), Finsupp.mapDomain σ s = s) :
    ∃ q : MvPolynomial (Fin n) ℚ, q.IsSymmetric ∧ ∀ m, coeff m q = coeff (2 • m + s) f := by
  have inj : Set.InjOn (fun m : Fin n →₀ ℕ => 2 • m + s)
      ((fun m : Fin n →₀ ℕ => 2 • m + s) ⁻¹' (f.support : Set (Fin n →₀ ℕ))) := by
    intro a _ b _ h
    ext i
    have := DFunLike.congr_fun h i
    simp at this
    omega
  let q : MvPolynomial (Fin n) ℚ := AddMonoidAlgebra.ofCoeff (Finsupp.comapDomain _ (AddMonoidAlgebra.coeff f) inj)
  have hq : ∀ m, coeff m q = coeff (2 • m + s) f := fun m => rfl
  refine ⟨q, ?_, hq⟩
  intro σ
  ext m
  obtain ⟨d, rfl⟩ : ∃ d, Finsupp.mapDomain σ d = m :=
    ⟨Finsupp.mapDomain σ.symm m, by
      rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]⟩
  rw [coeff_rename_mapDomain _ σ.injective, hq, hq]
  have : 2 • Finsupp.mapDomain σ d + s = Finsupp.mapDomain σ (2 • d + s) := by
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_smul, hs]
  rw [this]
  conv_rhs => rw [← hf σ]
  rw [coeff_rename_mapDomain _ σ.injective]

lemma cexp (n : ℕ) (q : MvPolynomial (Fin n) ℚ) (m : Fin n →₀ ℕ) (h : ∀ i, m i % 2 = 0) :
    coeff m (expand 2 q) = coeff (Finsupp.equivFunOnFinite.symm (fun i => m i / 2)) q := by
  have : m = 2 • Finsupp.equivFunOnFinite.symm (fun i => m i / 2) := by
    ext i
    have := h i
    simp
    omega
  conv_lhs => rw [this]
  rw [coeff_expand_smul _ two_ne_zero]

lemma cexp0 (n : ℕ) (q : MvPolynomial (Fin n) ℚ) (m : Fin n →₀ ℕ) (i : Fin n) (h : m i % 2 = 1) :
    coeff m (expand 2 q) = 0 :=
  coeff_expand_of_not_dvd _ (i := i) (by omega)

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_347525.main := by
  open MvPolynomial OMA.S_mo_347525 OMA_H_S in
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d
    let b := EuclideanSpace.basisFun (Fin d) ℝ
    let f : Fin (d/2) → Fin 2 → Fin d := fun j t => ⟨2*j.1+t.1, by omega⟩
    let g : Fin (d%2) → Fin d := fun t => ⟨2*(d/2)+t.1, by omega⟩
    have fi : ∀ j, Function.Injective (f j) := by
      intro j a c h
      simp [f, Fin.ext_iff] at h ⊢
      omega
    have gi : Function.Injective g := by
      intro a c h
      simp [g, Fin.ext_iff] at h ⊢
      omega
    have orth : ∀ (s t : Set (Fin d)), (∀ i ∈ s, ∀ k ∈ t, i ≠ k) →
        ∀ u ∈ Submodule.span ℝ (b '' s), ∀ v ∈ Submodule.span ℝ (b '' t), inner ℝ u v = 0 := by
      intro s t h u hu v hv
      have : Submodule.span ℝ (b '' s) ⟂ Submodule.span ℝ (b '' t) := by
        rw [Submodule.isOrtho_span]
        rintro _ ⟨i, hi, rfl⟩ _ ⟨k, hk, rfl⟩
        exact b.orthonormal.2 (h i hi k hk)
      exact Submodule.isOrtho_iff_inner_eq.1 this u hu v hv
    refine ⟨fun j => Submodule.span ℝ (b '' Set.range (f j)), Submodule.span ℝ (b '' Set.range g), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      show Module.finrank ℝ (Submodule.span ℝ _) = _
      rw [← Set.range_comp]
      rw [finrank_span_eq_card (b.orthonormal.linearIndependent.comp (f j) (fi j))]
      simp
    · intro i j hij
      apply orth
      rintro _ ⟨a, rfl⟩ _ ⟨c, rfl⟩ h
      apply hij
      simp [f, Fin.ext_iff] at h ⊢
      omega
    · intro h
      have : IsEmpty (Fin (d%2)) := by rw [h]; infer_instance
      simp [Set.range_eq_empty]
    · intro h
      show Module.finrank ℝ (Submodule.span ℝ _) = _
      rw [← Set.range_comp]
      rw [finrank_span_eq_card (b.orthonormal.linearIndependent.comp g gi)]
      simp [h]
    · intro j
      apply orth
      rintro _ ⟨a, rfl⟩ _ ⟨c, rfl⟩ h
      simp [f, g, Fin.ext_iff] at h
      omega
    · rw [eq_top_iff, ← b.toBasis.span_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [OrthonormalBasis.coe_toBasis]
      by_cases h : i.1 < 2*(d/2)
      · apply Submodule.mem_sup_left
        apply Submodule.mem_iSup_of_mem ⟨i.1/2, by omega⟩
        refine Submodule.subset_span ⟨i, ⟨⟨i.1 % 2, by omega⟩, ?_⟩, rfl⟩
        simp [f, Fin.ext_iff]
        omega
      · apply Submodule.mem_sup_right
        refine Submodule.subset_span ⟨i, ⟨⟨i.1 - 2*(d/2), by omega⟩, ?_⟩, rfl⟩
        simp [g, Fin.ext_iff]
        omega
  · intro X Y _ _ d k h P ⟨a, b, c, e, f⟩
    exact ⟨fun j y => a j (h y), fun j y => b j (h y), fun j y => c j (h y),
      fun i j y hij => e i j (h y) hij, fun y => f (h y)⟩
  · intro n f
    constructor
    · intro hf
      have hr : ∀ σ : Equiv.Perm (Fin n), rename σ f = f := by
        intro σ
        have := hf σ (fun _ => false)
        have e : signedPermHom n σ (fun _ => false) = rename σ := by
          apply algHom_ext
          intro i
          simp [signedPermHom]
        rwa [e] at this
      obtain ⟨q, hq, hc⟩ := half n f hr 0 (fun _ => Finsupp.mapDomain_zero)
      obtain ⟨g, hg⟩ := symm_ex n q hq
      refine ⟨g, ?_⟩
      rw [hg]
      ext m
      by_cases h : ∀ i, m i % 2 = 0
      · rw [cexp n q m h, hc]
        congr 2
        ext i
        have := h i
        simp
        omega
      · push Not at h
        obtain ⟨i, hi⟩ := h
        rw [cexp0 n q m i (by omega)]
        have := congrArg (coeff m) (hf 1 (fun k => decide (k = i)))
        rw [flip_coeff, Finset.prod_eq_single i (fun k _ hk => by simp [hk]) (by simp)] at this
        have o : Odd (m i) := Nat.odd_iff.2 (by omega)
        simp [o.neg_one_pow] at this
        linarith
    · rintro ⟨g, rfl⟩ σ ε
      exact sp_pe n σ ε g
  · intro n f
    constructor
    · intro hf
      have hr : ∀ σ : Equiv.Perm (Fin n), rename σ f = f := by
        intro σ
        have := hf σ (fun _ => false) (by simp)
        have e : signedPermHom n σ (fun _ => false) = rename σ := by
          apply algHom_ext
          intro i
          simp [signedPermHom]
        rwa [e] at this
      have par : ∀ m, coeff m f ≠ 0 → ∀ i j, m i % 2 = m j % 2 := by
        intro m hm i j
        by_contra hne
        have hij : i ≠ j := fun h => hne (by rw [h])
        have card : (Finset.univ.filter fun k => decide (k = i ∨ k = j) = true) = {i, j} := by
          ext k; simp
        have := congrArg (coeff m) (hf 1 (fun k => decide (k = i ∨ k = j)) (by
          rw [card, Finset.card_pair hij]))
        rw [flip_coeff] at this
        have pr : (∏ k, (if decide (k = i ∨ k = j) = true then (-1:ℚ) else 1) ^ m k)
            = (-1)^(m i) * (-1)^(m j) := by
          rw [Fintype.prod_eq_mul i j hij (fun k hk => by simp [hk.1, hk.2])]
          simp
        rw [pr, ← pow_add] at this
        have o : Odd (m i + m j) := Nat.odd_iff.2 (by omega)
        rw [o.neg_one_pow] at this
        apply hm
        linarith
      obtain ⟨q, hq, hc⟩ := half n f hr 0 (fun _ => Finsupp.mapDomain_zero)
      obtain ⟨g, hg⟩ := symm_ex n q hq
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        refine ⟨g, 0, ?_⟩
        rw [map_zero, mul_zero, add_zero, hg]
        ext m
        rw [cexp 0 q m (fun i => i.elim0), hc]
        congr 2
        exact Subsingleton.elim _ _
      obtain ⟨r, hr', hd⟩ := half n f hr (one n) (fun σ => by
        ext i
        rw [show i = σ (σ.symm i) by simp, Finsupp.mapDomain_apply σ.injective]
        rfl)
      obtain ⟨k, hk⟩ := symm_ex n r hr'
      refine ⟨g, k, ?_⟩
      rw [hg, hk, e_mono]
      ext m
      rw [coeff_add, coeff_monomial_mul', one_mul]
      have sub : one n ≤ m → ∀ i, (m - one n) i = m i - 1 := fun _ i => rfl
      have le1 : (∀ i, 1 ≤ m i) → one n ≤ m := fun h i => h i
      by_cases h : ∀ i, m i % 2 = 0
      · have z : (if one n ≤ m then coeff (m - one n) (expand 2 r) else 0) = 0 := by
          split
          · rename_i hle
            have h1 : 1 ≤ m ⟨0, hn⟩ := hle ⟨0, hn⟩
            have := h ⟨0, hn⟩
            exact cexp0 n r _ ⟨0, hn⟩ (by rw [sub hle]; omega)
          · rfl
        rw [z, add_zero, cexp n q m h, hc]
        congr 2
        ext i
        have := h i
        simp
        omega
      · push Not at h
        obtain ⟨i, hi⟩ := h
        rw [cexp0 n q m i (by omega), zero_add]
        by_cases ho : ∀ j, m j % 2 = 1
        · have hle : one n ≤ m := le1 (fun j => by have := ho j; omega)
          rw [if_pos hle, cexp n r _ (fun j => by rw [sub hle]; have := ho j; omega), hd]
          congr 2
          ext j
          have := ho j
          simp [sub hle, one_apply']
          omega
        · push Not at ho
          obtain ⟨j, hj⟩ := ho
          have z : coeff m f = 0 := by
            by_contra hm
            have := par m hm i j
            omega
          rw [z]
          split
          · rename_i hle
            have h1 : 1 ≤ m j := hle j
            rw [cexp0 n r _ j (by rw [sub hle]; omega)]
          · rfl
    · rintro ⟨g, h, rfl⟩ σ ε he
      rw [map_add, map_mul, sp_pe, sp_pe, sp_e, (Nat.even_iff.2 he).neg_one_pow, one_smul]
  · intro n g
    constructor
    · have hs : (∏ i : Fin n, Polynomial.aeval (X i : MvPolynomial (Fin n) ℚ) g).IsSymmetric := by
        intro σ
        rw [map_prod]
        simp only [← Polynomial.aeval_algHom_apply, rename_X]
        exact Equiv.prod_comp σ (fun i => Polynomial.aeval (X i : MvPolynomial (Fin n) ℚ) g)
      obtain ⟨Q, hQ⟩ := symm_ex n _ hs
      refine ⟨Q, ?_⟩
      rw [hQ, map_prod]
      simp only [← Polynomial.aeval_algHom_apply, expand_X]
    · intro h x
      rw [Fin.prod_univ_castSucc]
      simp [h]
  · intro m hm e he
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (e i))).1 he ⟨0, hm⟩ (Finset.mem_univ _)
    rw [Finset.prod_eq_zero (Finset.mem_univ (⟨0, hm⟩ : Fin m)) (pow_eq_zero_iff two_ne_zero |>.1 this)]
    norm_num
