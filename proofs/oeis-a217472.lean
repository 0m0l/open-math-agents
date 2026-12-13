import OMAStatements.S_oeis_a217472

open Polynomial OMA.S_oeis_a217472

private noncomputable def tracePoly : ℤ[X] := C 3 * X + C 2

private noncomputable def detPoly : ℤ[X] := X ^ 2 + C 2 * X + 1

private noncomputable def delta : ℕ → ℤ[X]
  | 0 => 1
  | 1 => C 4 * X + C 3
  | m + 2 => tracePoly * delta (m + 1) - detPoly * delta m

private theorem lucas_pos (n : ℕ) : 0 < lucas n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h₁ h₂ => exact add_pos h₁ h₂

private theorem lucas_add_four (n : ℕ) :
    lucas (n + 4) = 3 * lucas (n + 2) - lucas n := by
  rw [show lucas (n + 4) = lucas (n + 2) + lucas (n + 3) from rfl,
    show lucas (n + 3) = lucas (n + 1) + lucas (n + 2) from rfl,
    show lucas (n + 2) = lucas n + lucas (n + 1) from rfl]
  ring

private theorem lucas_odd_step (m : ℕ) :
    lucas (2 * (m + 2) + 1) = 3 * lucas (2 * (m + 1) + 1) - lucas (2 * m + 1) := by
  rw [show 2 * (m + 2) + 1 = (2 * m + 1) + 4 by omega,
    show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega]
  exact lucas_add_four _

private theorem linear_degree (a b : ℤ) : (C a * X + C b).natDegree ≤ 1 := by
  have h₁ : (C a * X).natDegree ≤ 1 := by
    simpa only [pow_one] using natDegree_C_mul_X_pow_le a 1
  have h₂ : (C b).natDegree ≤ 1 := by simp
  simpa only [max_self] using natDegree_add_le_of_le h₁ h₂

private theorem trace_degree : tracePoly.natDegree ≤ 1 := linear_degree 3 2

private theorem det_degree : detPoly.natDegree ≤ 2 := by
  have h₁ : ((X : ℤ[X]) ^ 2).natDegree ≤ 2 := by simp
  have h₂ : (C (2 : ℤ) * X).natDegree ≤ 2 := by
    have h : (C (2 : ℤ) * X).natDegree ≤ 1 := by
      simpa only [pow_one] using natDegree_C_mul_X_pow_le (2 : ℤ) 1
    exact h.trans (by decide)
  have h₃ : (1 : ℤ[X]).natDegree ≤ 2 := by simp
  have hsum : ((X : ℤ[X]) ^ 2 + C 2 * X).natDegree ≤ 2 :=
    (natDegree_add_le_of_le h₁ h₂).trans (max_le le_rfl le_rfl)
  exact (natDegree_add_le_of_le hsum h₃).trans (max_le le_rfl le_rfl)

private theorem delta_data (m : ℕ) :
    (delta m).natDegree ≤ m ∧
    (delta m).coeff m = lucas (2 * m + 1) ∧
    (delta m).eval 0 = (2 * m + 1 : ℤ) := by
  induction m using Nat.twoStepInduction with
  | zero =>
    norm_num [delta, lucas]
  | one =>
    refine ⟨linear_degree 4 3, ?_, by norm_num [delta]⟩
    · have h : lucas (2 * 1 + 1) = 4 := by decide
      rw [h]
      simp [delta]
  | more m h₁ h₂ =>
    have hd₁ : (tracePoly * delta (m + 1)).natDegree ≤ m + 2 :=
      (natDegree_mul_le_of_le trace_degree h₂.1).trans (by omega)
    have hd₂ : (detPoly * delta m).natDegree ≤ m + 2 :=
      (natDegree_mul_le_of_le det_degree h₁.1).trans (by omega)
    refine ⟨by rw [delta]; simpa only [max_self] using natDegree_sub_le_of_le hd₁ hd₂, ?_, ?_⟩
    · have ht := coeff_mul_add_eq_of_natDegree_le trace_degree h₂.1
      have hd := coeff_mul_add_eq_of_natDegree_le det_degree h₁.1
      rw [show 1 + (m + 1) = m + 2 by omega] at ht
      rw [show 2 + m = m + 2 by omega] at hd
      rw [delta, coeff_sub, ht, hd, h₂.2.1, h₁.2.1, lucas_odd_step]
      norm_num [tracePoly, detPoly, coeff_X, coeff_one]
    · rw [delta, eval_sub, eval_mul, eval_mul, h₂.2.2, h₁.2.2]
      simp [tracePoly, detPoly]
      ring

private theorem delta_difference (m : ℕ) (x y v : ℤ)
    (hv : x - y = v) (hxy : x * y = v ^ 2 + 1) :
    x ^ (2 * m + 1) - y ^ (2 * m + 1) = v * (delta m).eval (v ^ 2) := by
  have hs : x ^ 2 + y ^ 2 = 3 * v ^ 2 + 2 := by
    calc
      _ = (x - y) ^ 2 + 2 * (x * y) := by ring
      _ = _ := by rw [hv, hxy]; ring
  induction m using Nat.twoStepInduction with
  | zero => simpa [delta] using hv
  | one =>
    change x ^ 3 - y ^ 3 = v * (delta 1).eval (v ^ 2)
    calc
      _ = (x - y) * (x ^ 2 + y ^ 2 + x * y) := by ring
      _ = _ := by
        rw [hv, hs, hxy]
        simp only [delta, eval_add, eval_mul, eval_C, eval_X]
        ring
  | more m h₁ h₂ =>
    calc
      _ = (x ^ 2 + y ^ 2) * (x ^ (2 * (m + 1) + 1) - y ^ (2 * (m + 1) + 1)) -
          (x * y) ^ 2 * (x ^ (2 * m + 1) - y ^ (2 * m + 1)) := by
        simp only [show 2 * (m + 2) + 1 = (2 * m + 1) + 4 by omega,
          show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add]
        ring
      _ = _ := by
        rw [hs, hxy, h₁, h₂, delta]
        simp [tracePoly, detPoly]
        ring

private theorem scale_step (m : ℕ) :
    scale (m + 1) = scale m * lucas (2 * (m + 1) + 1) := by
  unfold scale
  rw [Finset.prod_range_succ]

private theorem lift_polynomial (m : ℕ) (P : ℤ[X]) (hP : P.natDegree ≤ m) :
    ∃ Q : ℤ[X], Q.natDegree ≤ 2 * m + 1 ∧
      Q.coeff (2 * m + 1) = (∏ j ∈ Finset.range m, lucas (2 * j + 1)) * P.coeff m ∧
      Q.derivative.eval 1 = scale m * P.eval 0 ∧
      ∀ x y v : ℤ, x - y = v → x * y = v ^ 2 + 1 →
        Q.eval x - Q.eval y = scale m * v * P.eval (v ^ 2) := by
  induction m generalizing P with
  | zero =>
    have hEval (z : ℤ) : P.eval z = P.coeff 0 := by
      exact (congrArg (eval z) (eq_C_of_natDegree_le_zero hP)).trans eval_C
    have hscale : scale 0 = 1 := by norm_num [scale, lucas]
    refine ⟨C (P.coeff 0) * X, ?_, ?_, ?_, ?_⟩
    · simpa using (natDegree_C_mul_X_pow_le (P.coeff 0) 1)
    · simp
    · simp [hscale, hEval]
    · intro x y v hv _
      simp [hscale, hEval]
      rw [← hv]
      ring
  | succ m ih =>
    let c := P.coeff (m + 1)
    let L := lucas (2 * (m + 1) + 1)
    let S := C L * P - C c * delta (m + 1)
    have hS : S.natDegree ≤ m := by
      have hbound : S.natDegree ≤ m + 1 :=
        by simpa only [S, max_self] using
          natDegree_sub_le_of_le ((natDegree_C_mul_le L P).trans hP)
            ((natDegree_C_mul_le c (delta (m + 1))).trans (delta_data (m + 1)).1)
      rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with h | h
      · subst k
        simp [S, (delta_data (m + 1)).2.1, c, L, mul_comm]
      · exact coeff_eq_zero_of_natDegree_lt (hbound.trans_lt h)
    obtain ⟨R, hR, hRc, hRd, hRe⟩ := ih S hS
    let Q := C (scale m * c) * X ^ (2 * (m + 1) + 1) + R
    refine ⟨Q, ?_, ?_, ?_, ?_⟩
    · simpa only [Q, max_self] using
        natDegree_add_le_of_le (natDegree_C_mul_X_pow_le (scale m * c) (2 * (m + 1) + 1))
          (hR.trans (by omega : 2 * m + 1 ≤ 2 * (m + 1) + 1))
    · have hz : R.coeff (2 * (m + 1) + 1) = 0 :=
        coeff_eq_zero_of_natDegree_lt (hR.trans_lt (by omega))
      rw [show Q = C (scale m * c) * X ^ (2 * (m + 1) + 1) + R from rfl,
        coeff_add, coeff_C_mul_X_pow, if_pos rfl, hz, add_zero]
      rfl
    · simp only [Q, derivative_add, derivative_C_mul_X_pow, eval_add, eval_mul, eval_C,
        eval_pow, eval_X, one_pow, mul_one, hRd, S, eval_sub, (delta_data (m + 1)).2.2,
        scale_step]
      push_cast
      change scale m * c * (2 * (m + 1) + 1) + scale m *
        (L * P.eval 0 - c * (2 * (m + 1) + 1)) = scale m * L * P.eval 0
      ring
    · intro x y v hv hxy
      simp only [Q, eval_add, eval_mul, eval_C, eval_pow, eval_X]
      rw [show scale m * c * x ^ (2 * (m + 1) + 1) + R.eval x -
          (scale m * c * y ^ (2 * (m + 1) + 1) + R.eval y) =
          scale m * c * (x ^ (2 * (m + 1) + 1) - y ^ (2 * (m + 1) + 1)) +
            (R.eval x - R.eval y) by ring,
        delta_difference _ _ _ _ hv hxy, hRe _ _ _ hv hxy, scale_step]
      simp only [S, eval_sub, eval_mul, eval_C]
      change scale m * c * (v * (delta (m + 1)).eval (v ^ 2)) +
        scale m * v * (L * P.eval (v ^ 2) - c * (delta (m + 1)).eval (v ^ 2)) =
          scale m * L * v * P.eval (v ^ 2)
      ring

private theorem fib_pair (n : ℕ) :
    let x := (Nat.fib (2 * n + 3) : ℤ)
    let y := (Nat.fib (2 * n + 1) : ℤ)
    let v := (Nat.fib (2 * n + 2) : ℤ)
    x - y = v ∧ x * y = v ^ 2 + 1 := by
  dsimp only
  constructor
  · rw [show 2 * n + 3 = (2 * n + 1) + 2 by omega, Nat.fib_add_two, Nat.cast_add]
    rw [show 2 * n + 1 + 1 = 2 * n + 2 by omega]
    ring
  · have h := Int.fib_succ_mul_fib_pred_sub_fib_sq (↑(2 * n + 2) : ℤ)
    rw [show (↑(2 * n + 2) : ℤ) + 1 = (↑(2 * n + 3) : ℤ) by push_cast; ring,
      show (↑(2 * n + 2) : ℤ) - 1 = (↑(2 * n + 1) : ℤ) by push_cast; ring] at h
    simp only [Int.fib_natCast, Int.natAbs_natCast] at h
    rw [show 2 * n + 2 = 2 * (n + 1) by omega, pow_mul] at h
    norm_num at h
    rw [show 2 * (n + 1) = 2 * n + 2 by omega] at h
    linarith

private theorem square_factor (Q : ℤ[X]) (hd : Q.derivative.eval 1 = 0) :
    ∃ P : ℤ[X], Q - C (Q.eval 1) = (X - C 1) ^ 2 * P := by
  have hroot : IsRoot (Q - C (Q.eval 1)) 1 := by simp [IsRoot]
  obtain ⟨R, hR⟩ := dvd_iff_isRoot.2 hroot
  have hd' := congrArg (fun A : ℤ[X] => A.derivative.eval 1) hR
  have hrootR : IsRoot R 1 := by
    simpa [IsRoot, derivative_sub, derivative_mul, hd] using hd'.symm
  obtain ⟨P, hP⟩ := dvd_iff_isRoot.2 hrootR
  exact ⟨P, by rw [hR, hP, pow_two, mul_assoc]⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a217472.main := by
  intro m hm
  obtain ⟨Q, hQdeg, hQcoeff, hQderiv, hQeval⟩ :=
    lift_polynomial m (X ^ m) (by simp)
  have hQdegree : Q.natDegree = 2 * m + 1 := by
    refine natDegree_eq_of_le_of_coeff_ne_zero hQdeg ?_
    rw [hQcoeff, coeff_X_pow, if_pos rfl, mul_one]
    exact ne_of_gt (Finset.prod_pos fun _ _ => lucas_pos _)
  have hzero : Q.derivative.eval 1 = 0 := by
    simpa [zero_pow (Nat.ne_of_gt hm)] using hQderiv
  obtain ⟨P, hP⟩ := square_factor Q hzero
  have hdegree : (Q - C (Q.eval 1)).natDegree = 2 * m + 1 := by
    rw [natDegree_sub_C, hQdegree]
  have hp : P ≠ 0 := by
    intro hp
    rw [hP, hp, mul_zero, natDegree_zero] at hdegree
    omega
  have hfac : (X - C (1 : ℤ)) ^ 2 ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero _)
  rw [hP, natDegree_mul hfac hp, natDegree_pow, natDegree_X_sub_C, mul_one] at hdegree
  refine ⟨P, by omega, ?_⟩
  have hsum (n : ℕ) :
      scale m * (∑ k ∈ Finset.range (n + 1), (Nat.fib (2 * k) : ℤ) ^ (2 * m + 1)) =
        Q.eval (Nat.fib (2 * n + 1) : ℤ) - Q.eval 1 := by
    induction n with
    | zero => simp [zero_pow (by omega : 2 * m + 1 ≠ 0)]
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      obtain ⟨hv, hp⟩ := fib_pair n
      have hd := hQeval _ _ _ hv hp
      simp only [eval_pow, eval_X, ← pow_mul] at hd
      rw [show 2 * (n + 1) = 2 * n + 2 by omega,
        show 2 * n + 2 + 1 = 2 * n + 3 by omega]
      rw [show (Nat.fib (2 * n + 2) : ℤ) ^ (2 * m + 1) =
          (Nat.fib (2 * n + 2) : ℤ) * (Nat.fib (2 * n + 2) : ℤ) ^ (2 * m) by
          rw [pow_succ']]
      ring_nf at hd ⊢
      linarith
  intro n
  rw [hsum]
  simpa only [eval_sub, eval_C, eval_mul, eval_pow, eval_X] using
    congrArg (eval (Nat.fib (2 * n + 1) : ℤ)) hP
