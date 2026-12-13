import OMAStatements.S_mo_287511
/- References:
Levent Alpöge, Jacobian counterexample, 2026, https://isa-afp.org/entries/Jacobian_Counterexample.html
numberwat, Polynomial maps over the integers, 2017, https://mathoverflow.net/questions/287511
-/

namespace OMA_mo_287511_proof

open MvPolynomial OMA.S_mo_287511

private lemma int_dvd_of_dvd_cast {m n : ℤ} (hm : m ≠ 0)
    (h : (m : O) ∣ (n : O)) : m ∣ n := by
  obtain ⟨t, ht⟩ := h
  let q : ℚ := n / (m : ℚ)
  let f : O →ₐ[ℤ] AlgebraicClosure ℚ := (integralClosure ℤ (AlgebraicClosure ℚ)).val
  let g : ℚ →ₐ[ℤ] AlgebraicClosure ℚ := IsScalarTower.toAlgHom ℤ ℚ (AlgebraicClosure ℚ)
  have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  have hmK : (m : AlgebraicClosure ℚ) ≠ 0 := by exact_mod_cast hm
  have hqt : g q = f t := by
    change g ((n : ℚ) / (m : ℚ)) = _
    rw [map_div₀, map_intCast, map_intCast, div_eq_iff hmK]
    simpa only [map_intCast, map_mul, mul_comm] using congrArg f ht
  obtain ⟨P, hPm, hP⟩ := integralClosure.isIntegral t
  have hqint : IsIntegral ℤ q := by
    refine ⟨P, hPm, ?_⟩
    change Polynomial.aeval q P = 0
    apply g.toRingHom.injective
    change g (Polynomial.aeval q P) = g 0
    change Polynomial.aeval t P = 0 at hP
    rw [← Polynomial.aeval_algHom_apply g, hqt, Polynomial.aeval_algHom_apply f, hP]
    simp
  obtain ⟨j, hj⟩ := IsIntegrallyClosed.isIntegral_iff.mp hqint
  change (j : ℚ) = (n : ℚ) / (m : ℚ) at hj
  refine ⟨j, ?_⟩
  have hnm := (eq_div_iff hmQ).mp hj
  exact_mod_cast (hnm.symm.trans (mul_comm _ _))

private lemma int_multiple {x : O} (hx : x ≠ 0) :
    ∃ z : ℤ, z ≠ 0 ∧ x ∣ (z : O) := by
  let P := minpoly ℤ x
  have hp : Irreducible P := minpoly.irreducible (integralClosure.isIntegral x)
  obtain ⟨Q, hQ⟩ := Polynomial.X_dvd_sub_C (p := P)
  have hQeval := congrArg (Polynomial.aeval x) hQ
  have hP : Polynomial.aeval x P = 0 := minpoly.aeval ℤ x
  simp only [map_sub, map_mul, hP, Polynomial.aeval_C, Polynomial.aeval_X, zero_sub] at hQeval
  refine ⟨P.coeff 0, ?_, ⟨-Polynomial.aeval x Q, ?_⟩⟩
  · intro hz
    have hfac : P = Polynomial.X * Q := by simpa [hz] using hQ
    have hQu : IsUnit Q :=
      (hp.isUnit_or_isUnit hfac).resolve_left Polynomial.not_isUnit_X
    have hunit := hQu.map (Polynomial.aeval x)
    have hzero : x * Polynomial.aeval x Q = 0 := by
      simpa [hz] using hQeval.symm
    exact hx ((mul_eq_zero.mp hzero).resolve_right hunit.ne_zero)
  · change algebraMap ℤ O (P.coeff 0) = _
    rw [mul_neg, ← hQeval, neg_neg]

private lemma eq_zero_of_pow_dvd (x : O) (h : ∀ k : ℕ, (2 : O) ^ k ∣ x) : x = 0 := by
  by_contra hx
  obtain ⟨z, hz, hzx⟩ := int_multiple hx
  have hd : (2 : ℤ) ^ z.natAbs ∣ z := by
    apply int_dvd_of_dvd_cast (by positivity)
    push_cast
    exact (h z.natAbs).trans hzx
  have hnd := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_pow] at hnd
  change 2 ^ z.natAbs ∣ z.natAbs at hnd
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hnd
  exact (not_le_of_gt (Nat.lt_pow_self (n := z.natAbs) (by decide : 1 < 2))) hle

private lemma not_dvd_one (m : ℤ) (hm : 1 < m) : ¬ (m : O) ∣ 1 := by
  intro h
  have hn : m ∣ (1 : ℤ) := int_dvd_of_dvd_cast (by omega) (by simpa using h)
  exact (not_le_of_gt hm) (Int.le_of_dvd (by decide) hn)

private noncomputable def linearPart (x : Fin 3 → O) : Fin 3 → O :=
  ![x 2, x 1, -x 0]

private lemma injective_of_even_correction (G P : Fin 3 → MvPolynomial (Fin 3) ℤ)
    (hG : ∀ (x : Fin 3 → O) i, aeval x (G i) = linearPart x i + 2 * aeval x (P i))
    (hsep : ∀ z : O, (∀ k : ℕ, (2 : O) ^ k ∣ z) → z = 0) :
    Function.Injective (fun x : Fin 3 → O => fun i => aeval x (G i)) := by
  intro x y hxy
  have hlin (i : Fin 3) :
      linearPart x i - linearPart y i = 2 * (aeval y (P i) - aeval x (P i)) := by
    have hi : aeval x (G i) = aeval y (G i) := congrFun hxy i
    rw [hG, hG] at hi
    linear_combination hi
  have hdiv (k : ℕ) : ∀ i, (2 : O) ^ k ∣ x i - y i := by
    induction k with
    | zero => intro i; simp
    | succ k ih =>
      let I : Ideal O := Ideal.span {(2 : O) ^ k}
      let q := Ideal.Quotient.mkₐ ℤ I
      have hq (i : Fin 3) : q (x i) = q (y i) :=
        Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (ih i))
      have hcomp : q.comp (aeval x) = q.comp (aeval y) := by
        apply MvPolynomial.algHom_ext
        intro i
        simpa only [AlgHom.comp_apply, aeval_X] using hq i
      have hstep (i : Fin 3) : (2 : O) ^ (k + 1) ∣ linearPart x i - linearPart y i := by
        have hqi : q (aeval y (P i)) = q (aeval x (P i)) :=
          (AlgHom.congr_fun hcomp (P i)).symm
        have hd : (2 : O) ^ k ∣ aeval y (P i) - aeval x (P i) :=
          Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hqi)
        rw [hlin, pow_succ']
        exact mul_dvd_mul_left 2 hd
      intro i
      fin_cases i
      · change (2 : O) ^ (k + 1) ∣ x 0 - y 0
        have h0 : (2 : O) ^ (k + 1) ∣ -x 0 - -y 0 := hstep 2
        have hneg : x 0 - y 0 = -(-x 0 - -y 0) := by ring
        rw [hneg]
        exact dvd_neg.mpr h0
      · exact hstep 1
      · exact hstep 0
  funext i
  exact sub_eq_zero.mp (hsep (x i - y i) (fun k => hdiv k i))

private noncomputable def F : Fin 3 → MvPolynomial (Fin 3) ℤ :=
  let a : MvPolynomial (Fin 3) ℤ := X 0
  let b : MvPolynomial (Fin 3) ℤ := X 1
  let c : MvPolynomial (Fin 3) ℤ := X 2
  let u := 1 + 8 * a * b
  let v := 2 + 12 * a * b
  ![u ^ 3 * c + 8 * b ^ 2 * u * v,
    b + 6 * a * u ^ 2 * c + 48 * a * b ^ 2 * v,
    -a + 12 * a ^ 2 * b + 8 * a ^ 3 * c]

private lemma det_F : (Matrix.of fun i j => pderiv j (F i)).det = 1 := by
  simp only [F, ← map_ofNat (C : ℤ →+* MvPolynomial (Fin 3) ℤ), Matrix.det_fin_three,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, map_add, map_neg, Derivation.map_one_eq_zero, pderiv_mul,
    pderiv_pow, pderiv_C, pderiv_X_self, pderiv_X_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true]
  simp only [map_ofNat]
  ring

private noncomputable def evalF (x : Fin 3 → O) (i : Fin 3) : O :=
  aeval x (F i)

private lemma evalF_zero (x : Fin 3 → O) :
    evalF x 0 = (1 + 8 * x 0 * x 1) ^ 3 * x 2 +
      8 * (x 1) ^ 2 * (1 + 8 * x 0 * x 1) * (2 + 12 * x 0 * x 1) := by
  simp [evalF, F]

private lemma evalF_one (x : Fin 3 → O) :
    evalF x 1 = x 1 + 6 * x 0 * (1 + 8 * x 0 * x 1) ^ 2 * x 2 +
      48 * x 0 * (x 1) ^ 2 * (2 + 12 * x 0 * x 1) := by
  simp [evalF, F]

private lemma evalF_two (x : Fin 3 → O) :
    evalF x 2 = -x 0 + 12 * (x 0) ^ 2 * x 1 + 8 * (x 0) ^ 3 * x 2 := by
  simp [evalF, F]

private lemma not_surj (h8 : ¬ (8 : O) ∣ 1) (h17 : ¬ (17 : O) ∣ 1) :
    ¬ Function.Surjective evalF := by
  intro h
  obtain ⟨x, hx⟩ := h ![0, 1, 1]
  have h0 : evalF x 0 = 0 := congrFun hx 0
  have h1 : evalF x 1 = 1 := congrFun hx 1
  have h2 : evalF x 2 = 1 := congrFun hx 2
  let a := x 0
  let b := x 1
  let c := x 2
  let u : O := 1 + 8 * a * b
  let v : O := 2 + 12 * a * b
  have hu : u ≠ 0 := by
    intro huz
    apply h8
    refine ⟨-(a * b), ?_⟩
    dsimp [u] at huz
    linear_combination huz
  rw [evalF_zero] at h0
  rw [evalF_one] at h1
  rw [evalF_two] at h2
  change u ^ 3 * c + 8 * b ^ 2 * u * v = 0 at h0
  change b + 6 * a * u ^ 2 * c + 48 * a * b ^ 2 * v = 1 at h1
  change -a + 12 * a ^ 2 * b + 8 * a ^ 3 * c = 1 at h2
  have hc : u ^ 2 * c + 8 * b ^ 2 * v = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left hu
    linear_combination h0
  have hb : b = 1 := by
    linear_combination h1 - 6 * a * hc
  apply h17
  refine ⟨(1 + 8 * a) ^ 2, ?_⟩
  dsimp [u, v] at hc
  rw [hb] at hc h2
  linear_combination (16 : O) * (1 + 8 * a) ^ 2 * h2 - 128 * a ^ 3 * hc

private noncomputable def correction : Fin 3 → MvPolynomial (Fin 3) ℤ :=
  let a : MvPolynomial (Fin 3) ℤ := X 0
  let b : MvPolynomial (Fin 3) ℤ := X 1
  let c : MvPolynomial (Fin 3) ℤ := X 2
  let u := 1 + 8 * a * b
  let v := 2 + 12 * a * b
  ![4 * a * b * (u ^ 2 + u + 1) * c + 4 * b ^ 2 * u * v,
    3 * a * u ^ 2 * c + 24 * a * b ^ 2 * v,
    6 * a ^ 2 * b + 4 * a ^ 3 * c]

private lemma evalF_eq_linear_add (x : Fin 3 → O) (i : Fin 3) :
    aeval x (F i) = linearPart x i + 2 * aeval x (correction i) := by
  change evalF x i = _
  fin_cases i
  · change evalF x 0 = linearPart x 0 + 2 * aeval x (correction 0)
    rw [evalF_zero]
    simp [linearPart, correction]
    ring
  · change evalF x 1 = linearPart x 1 + 2 * aeval x (correction 1)
    rw [evalF_one]
    simp [linearPart, correction]
    ring
  · change evalF x 2 = linearPart x 2 + 2 * aeval x (correction 2)
    rw [evalF_two]
    simp [linearPart, correction]
    ring

private lemma inj_F : Function.Injective evalF :=
  injective_of_even_correction F correction evalF_eq_linear_add eq_zero_of_pow_dvd

end OMA_mo_287511_proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_287511.main) := by
  intro h
  exact OMA_mo_287511_proof.not_surj
    (OMA_mo_287511_proof.not_dvd_one 8 (by decide))
    (OMA_mo_287511_proof.not_dvd_one 17 (by decide))
    (h 3 OMA_mo_287511_proof.F OMA_mo_287511_proof.det_F OMA_mo_287511_proof.inj_F).2
