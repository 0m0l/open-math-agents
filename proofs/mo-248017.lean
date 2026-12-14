import OMAStatements.S_mo_248017

namespace OMA.X_mo_248017
open OMA.S_mo_248017 MvPolynomial
open scoped Matrix BigOperators

noncomputable def liftLine : MvPolynomial (Fin 2) ℂ →+* FiberRing :=
  eval₂Hom (C.comp C) (fun i => X i.castSucc)

noncomputable def basis (a b : Fin 3) (r : BaseRing) : Matrix (Fin 3) (Fin 3) BaseRing :=
  fun i j => if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then
    if a = b then r else C ((2 : ℂ)⁻¹) * r
  else 0

lemma basis_symm (a b : Fin 3) (r : BaseRing) : (basis a b r)ᵀ = basis a b r := by
  apply Matrix.ext
  intro i j
  have h : (j = a ∧ i = b ∨ j = b ∧ i = a) ↔ (i = a ∧ j = b ∨ i = b ∧ j = a) := by tauto
  simp only [Matrix.transpose_apply, basis, h]

lemma basis_hom (a b : Fin 3) (r : BaseRing) (h : r.IsHomogeneous (1 + weight a + weight b)) :
    ∀ i j, (basis a b r i j).IsHomogeneous (1 + weight i + weight j) := by
  intro i j
  unfold basis
  split
  · rename_i hij
    rcases hij with ⟨hi, hj⟩ | ⟨hi, hj⟩ <;> subst i <;> subst j
    · split
      · exact h
      · exact h.C_mul _
    · rw [show 1 + weight b + weight a = 1 + weight a + weight b by omega]
      split
      · exact h
      · exact h.C_mul _
  · exact isHomogeneous_zero _ _ _

lemma half_twice : (C ((2 : ℂ)⁻¹) : BaseRing) + C ((2 : ℂ)⁻¹) = 1 := by
  rw [← map_add]
  norm_num

lemma basis_quad (a b : Fin 3) (r : BaseRing) :
    quadratic (basis a b r) = C r * X a * X b := by
  have h : (C (C ((2 : ℂ)⁻¹)) : FiberRing) + C (C ((2 : ℂ)⁻¹)) = 1 := by
    rw [← map_add, half_twice, map_one]
  fin_cases a <;> fin_cases b <;>
    simp [quadratic, Fin.sum_univ_three, basis, Fin.reduceEq] <;>
    rw [show ∀ (s x y : FiberRing), C (C ((2 : ℂ)⁻¹)) * s * x * y +
      C (C ((2 : ℂ)⁻¹)) * s * y * x =
      (C (C ((2 : ℂ)⁻¹)) + C (C ((2 : ℂ)⁻¹))) * s * x * y by intros; ring,
      h, one_mul] <;> ring

lemma quad_add (Q P : Matrix (Fin 3) (Fin 3) BaseRing) :
    quadratic (Q + P) = quadratic Q + quadratic P := by
  simp only [quadratic, Matrix.add_apply, map_add, add_mul, Finset.sum_add_distrib]

lemma quad_zero : quadratic 0 = 0 := by
  simp [quadratic]

lemma monomial_split {σ : Type*} [Fintype σ] (d : σ →₀ ℕ) (r : ℂ) :
    monomial d r = C r * ∏ i, (X i : MvPolynomial σ ℂ)^d i := by
  rw [monomial_eq, Finsupp.prod_fintype]
  intro
  exact pow_zero _

lemma restrict_monomial (d : Fin 5 →₀ ℕ) (r : ℂ) :
    restrictToPlane (monomial d r) =
      C (C r * X 0 ^ d 2 * X 1 ^ d 3 * X 2 ^ d 4) *
        X 0 ^ d 0 * X 1 ^ d 1 * X 2 ^ (d 2 + d 3 + d 4) := by
  rw [monomial_split, map_mul, map_prod]
  simp only [restrictToPlane, eval₂Hom_C, eval₂Hom_X', RingHom.comp_apply, map_pow,
    Fin.prod_univ_succ, Fin.cases_zero, Fin.cases_succ,
    Fin.succ_zero_eq_one, mul_pow, pow_add, map_mul,
    show (1 : Fin 4).succ = 2 from rfl, show (1 : Fin 3).succ.succ = 3 from rfl,
    show (2 : Fin 3).succ.succ = 4 from rfl, show (1 : Fin 2).succ = 2 from rfl]
  ring

lemma line_monomial (d : Fin 5 →₀ ℕ) (r : ℂ) :
    liftLine (restrictToLine (monomial d r)) =
      C (C r) * X 0 ^ d 0 * X 1 ^ d 1 * 0 ^ (d 2 + d 3 + d 4) := by
  rw [monomial_split, map_mul, map_prod]
  simp only [restrictToLine, liftLine, eval₂Hom_C, eval₂Hom_X', RingHom.comp_apply,
    map_pow, map_mul, map_zero, Fin.prod_univ_succ, Fin.cases_zero,
    Fin.cases_succ, Fin.succ_zero_eq_one, pow_add, Fin.castSucc_zero, map_one, Fin.prod_univ_zero,
    show (1 : Fin 2).castSucc = 1 from rfl,
    show (1 : Fin 4).succ = 2 from rfl, show (1 : Fin 3).succ.succ = 3 from rfl,
    show (1 : Fin 2).succ.succ.succ = 4 from rfl]
  ring

lemma construct_monomial (d : Fin 5 →₀ ℕ) (r : ℂ) (hd : d.degree = 3) :
    ∃ Q : Matrix (Fin 3) (Fin 3) BaseRing, Qᵀ = Q ∧
      restrictToPlane (monomial d r) - liftLine (restrictToLine (monomial d r)) = X 2 * quadratic Q ∧
      ∀ i j, (Q i j).IsHomogeneous (1 + weight i + weight j) := by
  let c : BaseRing := C r * X 0 ^ d 2 * X 1 ^ d 3 * X 2 ^ d 4
  have hc : c.IsHomogeneous (d 2 + d 3 + d 4) :=
    (((isHomogeneous_X_pow (R := ℂ) (0 : Fin 3) _).C_mul r).mul
      (isHomogeneous_X_pow (1 : Fin 3) _)).mul (isHomogeneous_X_pow (2 : Fin 3) _)
  have hsum : d 0 + d 1 + (d 2 + d 3 + d 4) = 3 := by
    rw [Finsupp.degree_eq_sum] at hd
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
      show (1 : Fin 4).succ = 2 from rfl, show (1 : Fin 3).succ.succ = 3 from rfl,
      show (1 : Fin 2).succ.succ.succ = 4 from rfl] at hd
    omega
  rw [restrict_monomial, line_monomial]
  change ∃ Q : Matrix (Fin 3) (Fin 3) BaseRing, Qᵀ = Q ∧
    C c * X 0 ^ d 0 * X 1 ^ d 1 * X 2 ^ (d 2 + d 3 + d 4) -
      C (C r) * X 0 ^ d 0 * X 1 ^ d 1 * 0 ^ (d 2 + d 3 + d 4) = X 2 * quadratic Q ∧
    ∀ i j, (Q i j).IsHomogeneous (1 + weight i + weight j)
  by_cases hz : d 2 + d 3 + d 4 = 0
  · have h2 : d 2 = 0 := by omega
    have h3 : d 3 = 0 := by omega
    have h4 : d 4 = 0 := by omega
    refine ⟨0, by simp, ?_, fun _ _ => isHomogeneous_zero _ _ _⟩
    simp [c, h2, h3, h4, quad_zero]
  · generalize hk : d 2 + d 3 + d 4 = k at hc hsum hz ⊢
    simp only [zero_pow hz, mul_zero, sub_zero]
    generalize h0 : d 0 = u at hsum ⊢
    generalize h1 : d 1 = v at hsum ⊢
    have hu : u ≤ 2 := by omega
    have hv : v ≤ 2 := by omega
    interval_cases u <;> interval_cases v <;> try omega
    all_goals
      first
      | have hk1 : k = 1 := by omega
        rw [hk1] at hc ⊢
      | have hk1 : k = 2 := by omega
        rw [hk1] at hc ⊢
      | have hk1 : k = 3 := by omega
        rw [hk1] at hc ⊢
    · refine ⟨basis 2 2 c, basis_symm _ _ _, ?_, basis_hom 2 2 c hc⟩
      rw [basis_quad]
      ring
    · refine ⟨basis 1 2 c, basis_symm _ _ _, ?_, basis_hom 1 2 c hc⟩
      rw [basis_quad]
      ring
    · refine ⟨basis 1 1 c, basis_symm _ _ _, ?_, basis_hom 1 1 c hc⟩
      rw [basis_quad]
      ring
    · refine ⟨basis 0 2 c, basis_symm _ _ _, ?_, basis_hom 0 2 c hc⟩
      rw [basis_quad]
      ring
    · refine ⟨basis 0 1 c, basis_symm _ _ _, ?_, basis_hom 0 1 c hc⟩
      rw [basis_quad]
      ring
    · refine ⟨basis 0 0 c, basis_symm _ _ _, ?_, basis_hom 0 0 c hc⟩
      rw [basis_quad]
      ring

lemma construct (F : MvPolynomial (Fin 5) ℂ) (hF : F.IsHomogeneous 3) :
    ∃ Q : Matrix (Fin 3) (Fin 3) BaseRing, Qᵀ = Q ∧
      restrictToPlane F - liftLine (restrictToLine F) = X 2 * quadratic Q ∧
      ∀ i j, (Q i j).IsHomogeneous (1 + weight i + weight j) := by
  induction hF using IsWeightedHomogeneous.induction_on with
  | zero =>
    refine ⟨0, by simp, ?_, fun _ _ => isHomogeneous_zero _ _ _⟩
    simp [quad_zero]
  | add F G _ _ hF hG =>
    obtain ⟨Q, hQ, hq, hQh⟩ := hF
    obtain ⟨P, hP, hp, hPh⟩ := hG
    refine ⟨Q + P, by rw [Matrix.transpose_add, hQ, hP], ?_, ?_⟩
    · rw [quad_add, mul_add, ← hq, ← hp, map_add, map_add, map_add]
      abel
    · intro i j
      exact (hQh i j).add (hPh i j)
  | monomial d r hd =>
    apply construct_monomial d r
    rw [Finsupp.degree_eq_weight_one]
    exact hd

lemma quad_injective {Q P : Matrix (Fin 3) (Fin 3) BaseRing}
    (hQ : Qᵀ = Q) (hP : Pᵀ = P) (h : quadratic Q = quadratic P) : Q = P := by
  have hQ' (i j : Fin 3) : Q j i = Q i j := congrFun (congrFun hQ i) j
  have hP' (i j : Fin 3) : P j i = P i j := congrFun (congrFun hP i) j
  have hv (v : Fin 3 → BaseRing) :
      (∑ i, ∑ j, Q i j * v i * v j) = ∑ i, ∑ j, P i j * v i * v j := by
    simpa only [quadratic, map_sum, map_mul, eval_C, eval_X] using congrArg (eval v) h
  have h00 : Q 0 0 = P 0 0 := by simpa [Fin.sum_univ_three] using hv ![1, 0, 0]
  have h11 : Q 1 1 = P 1 1 := by simpa [Fin.sum_univ_three] using hv ![0, 1, 0]
  have h22 : Q 2 2 = P 2 2 := by simpa [Fin.sum_univ_three] using hv ![0, 0, 1]
  have h01 : Q 0 1 = P 0 1 := by
    have he := hv ![1, 1, 0]
    simp [Fin.sum_univ_three, hQ' 0 1, hP' 0 1, h00, h11] at he
    apply mul_left_cancel₀ (show (2 : BaseRing) ≠ 0 by norm_num)
    linear_combination he
  have h02 : Q 0 2 = P 0 2 := by
    have he := hv ![1, 0, 1]
    simp [Fin.sum_univ_three, hQ' 0 2, hP' 0 2, h00, h22] at he
    apply mul_left_cancel₀ (show (2 : BaseRing) ≠ 0 by norm_num)
    linear_combination he
  have h12 : Q 1 2 = P 1 2 := by
    have he := hv ![0, 1, 1]
    simp [Fin.sum_univ_three, hQ' 1 2, hP' 1 2, h11, h22] at he
    apply mul_left_cancel₀ (show (2 : BaseRing) ≠ 0 by norm_num)
    linear_combination he
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h02
  · exact (hQ' 0 1).trans (h01.trans (hP' 0 1).symm)
  · exact h11
  · exact h12
  · exact (hQ' 0 2).trans (h02.trans (hP' 0 2).symm)
  · exact (hQ' 1 2).trans (h12.trans (hP' 1 2).symm)
  · exact h22

lemma det_hom (Q : Matrix (Fin 3) (Fin 3) BaseRing)
    (h : ∀ i j, (Q i j).IsHomogeneous (1 + weight i + weight j)) :
    Q.det.IsHomogeneous 5 := by
  rw [Matrix.det_fin_three]
  apply IsHomogeneous.sub
  · apply IsHomogeneous.add
    · apply IsHomogeneous.add
      · apply IsHomogeneous.sub
        · apply IsHomogeneous.sub
          · exact ((h 0 0).mul (h 1 1)).mul (h 2 2)
          · exact ((h 0 0).mul (h 1 2)).mul (h 2 1)
        · exact ((h 0 1).mul (h 1 0)).mul (h 2 2)
      · exact ((h 0 1).mul (h 1 2)).mul (h 2 0)
    · exact ((h 0 2).mul (h 1 0)).mul (h 2 1)
  · exact ((h 0 2).mul (h 1 1)).mul (h 2 0)

lemma det_transform (Q P : Matrix (Fin 3) (Fin 3) BaseRing) (t : BaseRing) :
    (t • (Pᵀ * Q * P)).det = t^3 * (P.det)^2 * Q.det := by
  rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Fintype.card_fin]
  ring

end OMA.X_mo_248017

open OMA.S_mo_248017 OMA.X_mo_248017 MvPolynomial
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_248017.main := by
  refine ⟨?_, ?_, det_transform⟩
  · intro F hF hline
    obtain ⟨Q, hQ, hq, hQh⟩ := construct F hF
    rw [hline, map_zero, sub_zero] at hq
    refine ⟨Q, ⟨hQ, hq, hQh⟩, ?_⟩
    rintro P ⟨hP, hp, _⟩
    exact quad_injective hP hQ (X_mul_cancel_left_iff.mp (hp.symm.trans hq))
  · intro Q h
    exact ⟨det_hom Q h, (det_hom Q h).totalDegree⟩
