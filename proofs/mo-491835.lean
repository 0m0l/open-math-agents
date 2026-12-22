import OMAStatements.S_mo_491835

open OMA.S_mo_491835 LaurentPolynomial Polynomial Matrix

namespace OMA.P_mo_491835

lemma coeff_nat {R : Type*} [CommRing R] (p : R[X]) (k : ℕ) :
    p.toLaurent.coeff (k : ℤ) = p.coeff k := by
  rw [LaurentPolynomial.coeff_toLaurent]
  exact (Finsupp.mapDomain_apply Nat.castEmbedding.injective _ k).trans (Polynomial.toFinsupp_apply p k)

lemma coeff_neg {R : Type*} [CommRing R] (p : R[X]) (k : ℤ) (hk : k < 0) :
    p.toLaurent.coeff k = 0 := by
  rw [LaurentPolynomial.coeff_toLaurent]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨i, hi⟩
  change (i : ℤ) = k at hi
  omega

lemma lift_poly {R : Type*} [CommRing R] (f : R[T;T⁻¹])
    (hf : ∀ k < 0, f.coeff k = 0) : (trunc f).toLaurent = f := by
  apply LaurentPolynomial.ext
  intro k
  by_cases h : k < 0
  · rw [coeff_neg _ _ h, hf _ h]
  · lift k to ℕ using (by omega : 0 ≤ k)
    rw [coeff_nat]
    rfl

lemma map_laurent {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p : R[X]) :
    AddMonoidAlgebra.mapRingHom ℤ f p.toLaurent = (p.map f).toLaurent := by
  apply LaurentPolynomial.ext
  intro k
  rw [AddMonoidAlgebra.coeff_mapRingHom]
  by_cases h : k < 0
  · rw [coeff_neg _ _ h, coeff_neg _ _ h, map_zero]
  · lift k to ℕ using (by omega : 0 ≤ k)
    rw [coeff_nat, coeff_nat, Polynomial.coeff_map]

lemma scaled {R : Type*} [CommRing R] (n : ℕ) (A B : Matrix (Fin 2) (Fin 2) R[X]) :
    (T (n : ℤ) : R[T;T⁻¹]) •
      (A.map toLaurent * !![T (n : ℤ), 0; 0, T (-(n : ℤ))] * B.map toLaurent) =
    (A * !![X ^ (n+n), 0; 0, 1] * B).map toLaurent := by
  have hm : (T (n : ℤ) : R[T;T⁻¹]) •
      (!![T (n : ℤ), 0; 0, T (-(n : ℤ))] : Matrix (Fin 2) (Fin 2) R[T;T⁻¹]) =
      (!![X^(n+n), 0; 0, 1] : Matrix (Fin 2) (Fin 2) R[X]).map toLaurent := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j
    · change (T (n : ℤ) : R[T;T⁻¹]) * T (n : ℤ) = toLaurent (X^(n+n))
      rw [← T_add, Polynomial.toLaurent_X_pow, Nat.cast_add]
    · change (T (n : ℤ) : R[T;T⁻¹]) * 0 = toLaurent (0 : R[X])
      simp only [mul_zero, map_zero]
    · change (T (n : ℤ) : R[T;T⁻¹]) * 0 = toLaurent (0 : R[X])
      simp only [mul_zero, map_zero]
    · change (T (n : ℤ) : R[T;T⁻¹]) * T (-(n : ℤ)) = toLaurent (1 : R[X])
      rw [← T_add, add_neg_cancel, T_zero, map_one]
  rw [Matrix.map_mul, Matrix.map_mul, ← Matrix.smul_mul, ← Matrix.mul_smul, hm]

lemma factor_pivot {R : Type*} [CommRing R] (H : Matrix (Fin 2) (Fin 2) R[X])
    (m : ℕ) (hd : H.det = X^m) (hu : IsUnit ((H 1 1).coeff 0)) :
    ∃ A B : Matrix (Fin 2) (Fin 2) R[X], A.det = 1 ∧ B.det = 1 ∧
      H = A * !![X^m, 0; 0, 1] * B := by
  obtain ⟨v, hv⟩ := Polynomial.X_dvd_sub_C (p := H 1 1)
  obtain ⟨u, hu'⟩ := hu.exists_left_inv
  have hc : Polynomial.C u * Polynomial.C ((H 1 1).coeff 0) = 1 := by rw [← map_mul, hu', map_one]
  have hcop : IsCoprime (X : R[X]) (H 1 1) := by
    refine ⟨-Polynomial.C u * v, Polynomial.C u, ?_⟩
    linear_combination Polynomial.C u * hv + hc
  obtain ⟨a, b, hab⟩ := hcop.pow_left (m := m)
  rw [Matrix.det_fin_two] at hd
  refine ⟨!![1, b * H 0 1; 0, 1], !![a * H 0 0 + b, a * H 0 1; H 1 0, H 1 1], ?_, ?_, ?_⟩
  · simp [Matrix.det_fin_two]
  · simp [Matrix.det_fin_two]
    linear_combination a * hd + hab
  · nth_rw 1 [Matrix.eta_fin_two H]
    simp only [Matrix.mul_fin_two]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp
    · linear_combination b * hd - H 0 0 * hab
    · linear_combination -H 0 1 * hab

lemma factor_any {R : Type*} [CommRing R] (H : Matrix (Fin 2) (Fin 2) R[X])
    (m : ℕ) (hd : H.det = X^m) (i j : Fin 2) (hu : IsUnit ((H i j).coeff 0)) :
    ∃ A B : Matrix (Fin 2) (Fin 2) R[X], A.det = 1 ∧ B.det = 1 ∧
      H = A * !![X^m, 0; 0, 1] * B := by
  let S : Matrix (Fin 2) (Fin 2) R[X] := if i = 0 then !![0, -1; 1, 0] else 1
  let U : Matrix (Fin 2) (Fin 2) R[X] := if j = 0 then !![0, 1; -1, 0] else 1
  have hs : S.det = 1 := by fin_cases i <;> simp [S, Matrix.det_fin_two]
  have ht : U.det = 1 := by fin_cases j <;> simp [U, Matrix.det_fin_two]
  have hp : (S * H * U) 1 1 = H i j := by
    fin_cases i <;> fin_cases j <;> simp [S, U, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  obtain ⟨A, B, ha, hb, he⟩ := factor_pivot (S * H * U) m
    (by simp [Matrix.det_mul, hs, ht, hd]) (by rwa [hp])
  refine ⟨S.adjugate * A, B * U.adjugate, by simp [Matrix.det_mul, Matrix.det_adjugate, hs, ha],
    by simp [Matrix.det_mul, Matrix.det_adjugate, ht, hb], ?_⟩
  have hS : S.adjugate * S = 1 := by simp [Matrix.adjugate_mul, hs]
  have hU : U * U.adjugate = 1 := by simp [Matrix.mul_adjugate, ht]
  calc
    H = S.adjugate * (S * H * U) * U.adjugate := by
      rw [← Matrix.mul_assoc S.adjugate (S * H) U, ← Matrix.mul_assoc S.adjugate S H, hS, Matrix.one_mul, Matrix.mul_assoc, hU, Matrix.mul_one]
    _ = _ := by rw [he]; simp only [Matrix.mul_assoc]

end OMA.P_mo_491835

open OMA.P_mo_491835

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_491835.main := by
  classical
  intro R _ _ _ n g hg hf
  let F := (T (n : ℤ) : R[T;T⁻¹]) • g
  have fib (P : PrimeSpectrum R) : ∃ A B : Matrix (Fin 2) (Fin 2) (P.asIdeal.ResidueField)[X],
      A.det = 1 ∧ B.det = 1 ∧
      F.map (AddMonoidAlgebra.mapRingHom ℤ (algebraMap R P.asIdeal.ResidueField)) =
        (A * !![X^(n+n), 0; 0, 1] * B).map toLaurent := by
    obtain ⟨A, B, ha, hb, h⟩ := hf P
    refine ⟨A, B, ha, hb, ?_⟩
    change ((T (n : ℤ) : R[T;T⁻¹]) • g).map _ = _
    rw [Matrix.map_smul' _ _ _ (map_mul _), h]
    simp only [T, AddMonoidAlgebra.mapRingHom_single, map_one]
    exact scaled n A B
  have hneg (i j : Fin 2) (k : ℤ) (hk : k < 0) : (F i j).coeff k = 0 := by
    have hz (P : PrimeSpectrum R) : (F i j).coeff k ∈ P.asIdeal := by
      obtain ⟨A, B, _, _, h⟩ := fib P
      have e := congrArg (fun M : Matrix (Fin 2) (Fin 2) (P.asIdeal.ResidueField)[T;T⁻¹] => (M i j).coeff k) h
      simp only [Matrix.map_apply, AddMonoidAlgebra.coeff_mapRingHom] at e
      rw [coeff_neg _ _ hk] at e
      exact Ideal.algebraMap_residueField_eq_zero.mp e
    have hm : (F i j).coeff k ∈ nilradical R := by
      rw [PrimeSpectrum.nilradical_eq_iInf, Ideal.mem_iInf]
      exact hz
    simpa [nilradical_eq_zero] using hm
  let H : Matrix (Fin 2) (Fin 2) R[X] := fun i j => trunc (F i j)
  have hH : H.map toLaurent = F := by
    apply Matrix.ext
    intro i j
    exact lift_poly _ (hneg i j)
  have hdet : H.det = X^(n+n) := by
    apply Polynomial.toLaurent_injective
    rw [RingHom.map_det, show toLaurent.mapMatrix H = H.map toLaurent from rfl, hH]
    change ((T (n : ℤ) : R[T;T⁻¹]) • g).det = _
    rw [Matrix.det_smul, hg]
    simp [pow_two, ← T_add]
  let P : PrimeSpectrum R := ⟨IsLocalRing.maximalIdeal R, inferInstance⟩
  obtain ⟨A, B, ha, hb, he⟩ := fib P
  let f := algebraMap R P.asIdeal.ResidueField
  have hfH : H.map (Polynomial.mapRingHom f) = A * !![X^(n+n), 0; 0, 1] * B := by
    rw [← hH] at he
    apply Matrix.ext
    intro i j
    apply Polynomial.toLaurent_injective
    have e := congrArg (fun M : Matrix (Fin 2) (Fin 2) (P.asIdeal.ResidueField)[T;T⁻¹] => M i j) he
    simp only [Matrix.map_apply, map_laurent] at e
    exact e
  have hunit : ∃ i j : Fin 2, IsUnit ((H i j).coeff 0) := by
    by_contra! hc
    let e : P.asIdeal.ResidueField[X] →+* P.asIdeal.ResidueField := Polynomial.constantCoeff
    have ha' : (A.map e).det = 1 := by rw [show (A.map e).det = e A.det from (e.map_det A).symm, ha, map_one]
    have hb' : (B.map e).det = 1 := by rw [show (B.map e).det = e B.det from (e.map_det B).symm, hb, map_one]
    have hz : (H.map (Polynomial.mapRingHom f)).map e = 0 := by
      ext i j
      change ((H i j).map f).coeff 0 = 0
      rw [Polynomial.coeff_map]
      exact Ideal.algebraMap_residueField_eq_zero.mpr (by
        change (H i j).coeff 0 ∈ IsLocalRing.maximalIdeal R
        exact not_not.mp (mt IsLocalRing.notMem_maximalIdeal.mp (hc i j)))
    have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) P.asIdeal.ResidueField[X] => M.map e) hfH
    simp only [Matrix.map_mul, hz] at hh
    have hA : (A.map e).adjugate * A.map e = 1 := by simp [Matrix.adjugate_mul, ha']
    have hB : B.map e * (B.map e).adjugate = 1 := by simp [Matrix.mul_adjugate, hb']
    have hd0 : (!![X^(n+n), 0; 0, 1] : Matrix (Fin 2) (Fin 2) P.asIdeal.ResidueField[X]).map e = 0 := by
      calc
        _ = (A.map e).adjugate * (A.map e * (!![X^(n+n), 0; 0, 1] : Matrix (Fin 2) (Fin 2) P.asIdeal.ResidueField[X]).map e * B.map e) * (B.map e).adjugate := by
          rw [← Matrix.mul_assoc (A.map e).adjugate (A.map e * _) (B.map e),
            ← Matrix.mul_assoc (A.map e).adjugate (A.map e), hA, Matrix.one_mul,
            Matrix.mul_assoc, hB, Matrix.mul_one]
        _ = 0 := by rw [← hh]; simp
    have hbad := congrArg (fun M : Matrix (Fin 2) (Fin 2) P.asIdeal.ResidueField => M 1 1) hd0
    simpa [e] using hbad
  obtain ⟨i, j, hij⟩ := hunit
  obtain ⟨C, D, hc, hd, heq⟩ := factor_any H (n+n) hdet i j hij
  refine ⟨C, D, hc, hd, ?_⟩
  have hscale := scaled n C D
  rw [← heq, hH] at hscale
  have hr := congrArg (fun M : Matrix (Fin 2) (Fin 2) R[T;T⁻¹] => (T (-(n : ℤ)) : R[T;T⁻¹]) • M) hscale
  change (T (-(n : ℤ)) : R[T;T⁻¹]) • ((T (n : ℤ) : R[T;T⁻¹]) •
    (C.map toLaurent * !![T (n : ℤ), 0; 0, T (-(n : ℤ))] * D.map toLaurent)) =
    (T (-(n : ℤ)) : R[T;T⁻¹]) • ((T (n : ℤ) : R[T;T⁻¹]) • g) at hr
  simp only [smul_smul, ← T_add, neg_add_cancel, T_zero, one_smul] at hr
  exact hr.symm
