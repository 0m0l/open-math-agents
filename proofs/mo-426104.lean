import OMAStatements.S_mo_426104
import Mathlib

namespace OMA.Pf_mo_426104

open Polynomial Polynomial.Bivariate OMA.S_mo_426104
open WeierstrassCurve.Affine

variable {k : Type} [Field k] (W : WeierstrassCurve.Affine k)

/-- A doubled degree at most 1 forces degree at most 0. -/
lemma deg_le_zero_of_two_nsmul_le_one (p : k[X]) (h : 2 • p.degree ≤ (1 : WithBot ℕ)) :
    p.degree ≤ 0 := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [degree_eq_natDegree hp] at h ⊢
    have h' : ((2 * p.natDegree : ℕ) : WithBot ℕ) ≤ ((1 : ℕ) : WithBot ℕ) := by
      simpa [nsmul_eq_mul] using h
    have h'' : 2 * p.natDegree ≤ 1 := WithBot.coe_le_coe.mp h'
    have : p.natDegree = 0 := by omega
    simp [this]

/-- A doubled degree plus 3 is never at most 1 unless the polynomial vanishes. -/
lemma eq_zero_of_two_nsmul_add_three_le_one (q : k[X])
    (h : 2 • q.degree + 3 ≤ (1 : WithBot ℕ)) : q = 0 := by
  by_contra hq
  rw [degree_eq_natDegree hq] at h
  have h' : ((2 * q.natDegree + 3 : ℕ) : WithBot ℕ) ≤ ((1 : ℕ) : WithBot ℕ) := by
    simpa [nsmul_eq_mul] using h
  have h'' : 2 * q.natDegree + 3 ≤ 1 := WithBot.coe_le_coe.mp h'
  omega

/-- The degree 1 component consists of constants only: `H^0(E, O(O)) = k`. -/
lemma sect_one_const (f : W.CoordinateRing) (hf : f ∈ sect k W 1) :
    ∃ c : k, f = algebraMap k W.CoordinateRing c := by
  obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq f
  have h : (Algebra.norm k[X] (p • (1 : W.CoordinateRing) + q • CoordinateRing.mk W Y)).degree
      ≤ ((1 : ℕ) : WithBot ℕ) := hf
  rw [CoordinateRing.degree_norm_smul_basis] at h
  have hp : 2 • p.degree ≤ (1 : WithBot ℕ) := le_trans (le_max_left _ _) (by simpa using h)
  have hq : 2 • q.degree + 3 ≤ (1 : WithBot ℕ) := le_trans (le_max_right _ _) (by simpa using h)
  have hq0 : q = 0 := eq_zero_of_two_nsmul_add_three_le_one q hq
  have hp0 : p.degree ≤ 0 := deg_le_zero_of_two_nsmul_le_one p hp
  rw [eq_C_of_degree_le_zero hp0, hq0]
  refine ⟨p.coeff 0, ?_⟩
  rw [zero_smul, add_zero, Algebra.smul_def, mul_one]
  exact (IsScalarTower.algebraMap_apply k k[X] W.CoordinateRing (p.coeff 0)).symm

/-- A twisted product of constants is a constant. -/
lemma twProd_const (σ : W.CoordinateRing ≃ₐ[k] W.CoordinateRing) :
    ∀ l : List W.CoordinateRing, (∀ b ∈ l, b ∈ sect k W 1) →
      ∃ c : k, twProd W σ l = algebraMap k W.CoordinateRing c
  | [], _ => ⟨1, by simp [twProd]⟩
  | b :: l, h => by
    obtain ⟨c, hc⟩ := sect_one_const W b (h b (by simp))
    obtain ⟨d, hd⟩ := twProd_const σ l (fun b' hb' => h b' (by simp [hb']))
    refine ⟨c * d, ?_⟩
    simp only [twProd]
    rw [hc, hd, AlgEquiv.commutes, map_mul]

/-- The coordinate function `x` lies in the degree 2 component: it has a double pole at `O`. -/
lemma x_mem_sect_two : ((X : k[X]) • (1 : W.CoordinateRing)) ∈ sect k W (1 * 2) := by
  have h := CoordinateRing.degree_norm_smul_basis (W' := W) (X : k[X]) 0
  rw [zero_smul, add_zero] at h
  show (Algebra.norm k[X] ((X : k[X]) • (1 : W.CoordinateRing))).degree ≤ ((2 : ℕ) : WithBot ℕ)
  rw [h]
  simp [degree_X]

/-- The coordinate function `x` is not a constant. -/
lemma x_not_const (c : k) :
    (X : k[X]) • (1 : W.CoordinateRing) ≠ algebraMap k W.CoordinateRing c := by
  intro h
  have h1 : algebraMap k W.CoordinateRing c = (C c : k[X]) • (1 : W.CoordinateRing) := by
    rw [Algebra.smul_def, mul_one]
    exact IsScalarTower.algebraMap_apply k k[X] W.CoordinateRing c
  rw [h1] at h
  have h2 : ((X : k[X]) - C c) • (1 : W.CoordinateRing)
      + (0 : k[X]) • CoordinateRing.mk W Y = 0 := by
    rw [sub_smul, h, sub_self, zero_smul, add_zero]
  have h3 := (CoordinateRing.smul_basis_eq_zero h2).1
  have h4 : ((X : k[X]) - C c).degree = 1 := degree_X_sub_C c
  rw [h3] at h4
  simp at h4

/-- The span of the twisted products of `n` elements of `H^0(E, O(O))` lies in the constants. -/
lemma span_le_const (σ : W.CoordinateRing ≃ₐ[k] W.CoordinateRing) (n : ℕ) :
    Submodule.span k {g : W.CoordinateRing | ∃ l : List W.CoordinateRing,
      l.length = n ∧ (∀ b ∈ l, b ∈ sect k W 1) ∧ g = twProd W σ l}
      ≤ LinearMap.range (Algebra.linearMap k W.CoordinateRing) := by
  rw [Submodule.span_le]
  rintro g ⟨l, -, hl, rfl⟩
  obtain ⟨c, hc⟩ := twProd_const W σ l hl
  exact ⟨c, by rw [hc]; rfl⟩

/-- The case `L = O(O)`. -/
theorem not_gen_one (σ : W.CoordinateRing ≃ₐ[k] W.CoordinateRing) :
    ¬ GeneratedInDegreeOne k W σ 1 := by
  intro hgen
  have h := span_le_const W σ 2 (hgen 2 _ (x_mem_sect_two W))
  obtain ⟨c, hc⟩ := h
  exact x_not_const W c hc.symm

/-! ### The case `L = O(2 O)` -/

/-- Elements of `H^0(E, O(2 O))` are polynomials in `x`. -/
lemma sect_two_poly (f : W.CoordinateRing) (hf : f ∈ sect k W 2) :
    ∃ p : k[X], f = algebraMap k[X] W.CoordinateRing p := by
  obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq f
  have h : (Algebra.norm k[X] (p • (1 : W.CoordinateRing) + q • CoordinateRing.mk W Y)).degree
      ≤ ((2 : ℕ) : WithBot ℕ) := hf
  rw [CoordinateRing.degree_norm_smul_basis] at h
  have hq : 2 • q.degree + 3 ≤ ((2 : ℕ) : WithBot ℕ) := le_trans (le_max_right _ _) h
  have hq0 : q = 0 := by
    by_contra hq'
    rw [degree_eq_natDegree hq'] at hq
    have h' : ((2 * q.natDegree + 3 : ℕ) : WithBot ℕ) ≤ ((2 : ℕ) : WithBot ℕ) := by
      simpa [nsmul_eq_mul] using hq
    have h'' : 2 * q.natDegree + 3 ≤ 2 := WithBot.coe_le_coe.mp h'
    omega
  refine ⟨p, ?_⟩
  rw [hq0, zero_smul, add_zero, Algebra.smul_def, mul_one]

/-- The pole order at `O` (the degree of the norm) is invariant under automorphisms: it is the
dimension of the quotient by the principal ideal. -/
lemma natDegree_norm_sigma (σ : W.CoordinateRing ≃ₐ[k] W.CoordinateRing) (f : W.CoordinateRing)
    (hf : f ≠ 0) :
    (Algebra.norm k[X] (σ f)).natDegree = (Algebra.norm k[X] f).natDegree := by
  have hσf : σ f ≠ 0 := by simpa using hf
  rw [← finrank_quotient_span_eq_natDegree_norm (CoordinateRing.basis W) hf,
    ← finrank_quotient_span_eq_natDegree_norm (CoordinateRing.basis W) hσf]
  refine ((Ideal.quotientEquivAlg (Ideal.span {f}) (Ideal.span {σ f}) σ ?_).toLinearEquiv.finrank_eq).symm
  rw [Ideal.map_span, Set.image_singleton]
  rfl

/-- The coordinate function `x` is nonzero. -/
lemma x_ne_zero : (X : k[X]) • (1 : W.CoordinateRing) ≠ 0 := by
  intro h
  have h0 := x_not_const W 0
  rw [map_zero] at h0
  exact h0 h

/-- The image of `x` under an automorphism is again a polynomial in `x`. -/
lemma sigma_x_poly (σ : W.CoordinateRing ≃ₐ[k] W.CoordinateRing) :
    ∃ p : k[X], σ ((X : k[X]) • (1 : W.CoordinateRing)) = algebraMap k[X] W.CoordinateRing p := by
  apply sect_two_poly
  have h := CoordinateRing.degree_norm_smul_basis (W' := W) (X : k[X]) 0
  rw [zero_smul, add_zero] at h
  have h2 : (Algebra.norm k[X] ((X : k[X]) • (1 : W.CoordinateRing))).natDegree = 2 := by
    apply natDegree_eq_of_degree_eq_some
    rw [h]
    simp [degree_X]
  have h3 := natDegree_norm_sigma W σ _ (x_ne_zero W)
  rw [h2] at h3
  show (Algebra.norm k[X] (σ ((X : k[X]) • (1 : W.CoordinateRing)))).degree ≤ ((2 : ℕ) : WithBot ℕ)
  rw [← h3]
  exact degree_le_natDegree

/-- A polynomial in `x` is the evaluation of that polynomial at the function `x`. -/
lemma algebraMap_eq_aeval (p : k[X]) :
    algebraMap k[X] W.CoordinateRing p = aeval ((X : k[X]) • (1 : W.CoordinateRing)) p := by
  have h : (X : k[X]) • (1 : W.CoordinateRing) = algebraMap k[X] W.CoordinateRing X := by
    rw [Algebra.smul_def, mul_one]
  rw [h, aeval_algebraMap_apply, aeval_X_left_apply]

/-- Automorphisms preserve the subring `k[x]`. -/
lemma sigma_poly (σ : W.CoordinateRing ≃ₐ[k] W.CoordinateRing) (p : k[X]) :
    ∃ r : k[X], σ (algebraMap k[X] W.CoordinateRing p) = algebraMap k[X] W.CoordinateRing r := by
  obtain ⟨p0, hp0⟩ := sigma_x_poly W σ
  refine ⟨aeval p0 p, ?_⟩
  rw [algebraMap_eq_aeval, ← aeval_algHom_apply, hp0, aeval_algebraMap_apply]

/-- A twisted product of elements of `H^0(E, O(2 O))` is a polynomial in `x`. -/
lemma twProd_poly (σ : W.CoordinateRing ≃ₐ[k] W.CoordinateRing) :
    ∀ l : List W.CoordinateRing, (∀ b ∈ l, b ∈ sect k W 2) →
      ∃ p : k[X], twProd W σ l = algebraMap k[X] W.CoordinateRing p
  | [], _ => ⟨1, by simp [twProd]⟩
  | b :: l, h => by
    obtain ⟨c, hc⟩ := sect_two_poly W b (h b (by simp))
    obtain ⟨d, hd⟩ := twProd_poly σ l (fun b' hb' => h b' (by simp [hb']))
    obtain ⟨e, he⟩ := sigma_poly W σ d
    refine ⟨c * e, ?_⟩
    simp only [twProd]
    rw [hc, hd, he, map_mul]

/-- The span of the twisted products of `n` elements of `H^0(E, O(2 O))` lies in `k[x]`. -/
lemma span_le_poly (σ : W.CoordinateRing ≃ₐ[k] W.CoordinateRing) (n : ℕ) :
    Submodule.span k {g : W.CoordinateRing | ∃ l : List W.CoordinateRing,
      l.length = n ∧ (∀ b ∈ l, b ∈ sect k W 2) ∧ g = twProd W σ l}
      ≤ LinearMap.range ((Algebra.linearMap k[X] W.CoordinateRing).restrictScalars k) := by
  rw [Submodule.span_le]
  rintro g ⟨l, -, hl, rfl⟩
  obtain ⟨c, hc⟩ := twProd_poly W σ l hl
  exact ⟨c, by rw [hc]; rfl⟩

/-- The coordinate function `y` lies in `H^0(E, O(4 O))`: it has a triple pole at `O`. -/
lemma y_mem_sect_four : CoordinateRing.mk W Y ∈ sect k W (2 * 2) := by
  have h := CoordinateRing.degree_norm_smul_basis (W' := W) (0 : k[X]) 1
  rw [zero_smul, zero_add, one_smul] at h
  show (Algebra.norm k[X] (CoordinateRing.mk W Y)).degree ≤ ((2 * 2 : ℕ) : WithBot ℕ)
  rw [h]
  simp only [degree_zero, degree_one, smul_zero, zero_add]
  refine max_le bot_le ?_
  exact WithBot.coe_le_coe.mpr (by norm_num)

/-- The coordinate function `y` is not a polynomial in `x`. -/
lemma y_not_poly (p : k[X]) : CoordinateRing.mk W Y ≠ algebraMap k[X] W.CoordinateRing p := by
  intro h
  have h2 : p • (1 : W.CoordinateRing) + (-1 : k[X]) • CoordinateRing.mk W Y = 0 := by
    rw [neg_smul, one_smul, h, Algebra.smul_def, mul_one, add_neg_cancel]
  have h3 := (CoordinateRing.smul_basis_eq_zero h2).2
  have h4 := congrArg Neg.neg h3
  simp at h4

/-- The case `L = O(2 O)`. -/
theorem not_gen_two (σ : W.CoordinateRing ≃ₐ[k] W.CoordinateRing) :
    ¬ GeneratedInDegreeOne k W σ 2 := by
  intro hgen
  have h := span_le_poly W σ 2 (hgen 2 _ (y_mem_sect_four W))
  obtain ⟨p, hp⟩ := h
  exact y_not_poly W p hp.symm

end OMA.Pf_mo_426104

theorem OMA.solution : type_of% @OMA.S_mo_426104.main := by
  intro k _ _ _ W _ σ
  exact ⟨OMA.Pf_mo_426104.not_gen_one W σ, OMA.Pf_mo_426104.not_gen_two W σ⟩
