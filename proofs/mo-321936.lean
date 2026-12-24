import OMAStatements.S_mo_321936
import Mathlib

namespace OMA.P_mo_321936

open OMA.S_mo_321936

private lemma quat_finrank_dvd_four (V : Type*) [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (I J K : Module.End ℝ V) (hq : IsQuatTriple V I J K) :
    4 ∣ Module.finrank ℝ V := by
  rcases hq with ⟨hI2, hJ2, hK2, hIJ⟩
  have hJIJ : J * I * J = I := by
    have hsq : I * (J * I * J) = -1 := by
      calc I * (J * I * J) = (I * J) * (I * J) := by simp only [mul_assoc]
        _ = K * K := by rw [hIJ]
        _ = -1 := hK2
    have h := congrArg (fun f : Module.End ℝ V => I * f) hsq
    have hneg : -(J * I * J) = -I := by simpa [← mul_assoc, hI2] using h
    exact neg_inj.mp hneg
  have hJI : J * I = -K := by
    have h := congrArg (fun f : Module.End ℝ V => f * J) hJIJ
    have h1 : J * I * (J * J) = I * J := by simpa [mul_assoc] using h
    rw [hJ2, mul_neg, mul_one, hIJ] at h1
    rw [← neg_neg (J * I), h1]
  have hJK : J * K = I := by
    calc J * K = J * (I * J) := by rw [← hIJ]
      _ = J * I * J := by rw [← mul_assoc]
      _ = I := hJIJ
  let act : Quaternion ℝ → V → V := fun q v =>
    q.re • v + q.imI • I v + q.imJ • J v + q.imK • K v
  letI : Module (Quaternion ℝ) V :=
    { smul := act
      one_smul := fun v => by
        change act 1 v = v
        dsimp only [act]
        change (1 : ℝ) • v + (0 : ℝ) • I v + (0 : ℝ) • J v + (0 : ℝ) • K v = v
        simp
      mul_smul := fun p q v => by
        change act (p * q) v = act p (act q v)
        have hI : ∀ x, I (I x) = -x := fun x => by
          have := congrArg (fun f : Module.End ℝ V => f x) hI2; simpa using this
        have hJ : ∀ x, J (J x) = -x := fun x => by
          have := congrArg (fun f : Module.End ℝ V => f x) hJ2; simpa using this
        have hK : ∀ x, K (K x) = -x := fun x => by
          have := congrArg (fun f : Module.End ℝ V => f x) hK2; simpa using this
        have hIJ' : ∀ x, I (J x) = K x := fun x => by
          have := congrArg (fun f : Module.End ℝ V => f x) hIJ; simpa using this
        have hJI' : ∀ x, J (I x) = -K x := fun x => by
          have := congrArg (fun f : Module.End ℝ V => f x) hJI; simpa using this
        have hIK' : ∀ x, I (K x) = -J x := fun x => by
          rw [← hIJ' x, hI]
        have hKI' : ∀ x, K (I x) = J x := fun x => by
          rw [← hIJ' (I x), hJI' x, map_neg, hIK', neg_neg]
        have hJK' : ∀ x, J (K x) = I x := fun x => by
          have := congrArg (fun f : Module.End ℝ V => f x) hJK; simpa using this
        have hKJ' : ∀ x, K (J x) = -I x := fun x => by
          rw [← hIJ' (J x), hJ, map_neg]
        simp only [act, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
          Quaternion.imK_mul, map_add, map_smul, hI, hJ, hK, hIJ', hJI', hIK', hKI', hJK', hKJ',
          smul_add, smul_neg, smul_smul]
        module
      smul_zero := fun q => by change act q 0 = 0; simp [act]
      smul_add := fun q u v => by change act q (u + v) = act q u + act q v; simp only [act, map_add, smul_add]; abel
      add_smul := fun p q v => by change act (p + q) v = act p v + act q v; simp only [act, Quaternion.re_add, Quaternion.imI_add,
        Quaternion.imJ_add, Quaternion.imK_add, add_smul]; abel
      zero_smul := fun v => by
        change act 0 v = 0
        dsimp only [act]
        change (0 : ℝ) • v + (0 : ℝ) • I v + (0 : ℝ) • J v + (0 : ℝ) • K v = 0
        simp }
  letI : IsScalarTower ℝ (Quaternion ℝ) V :=
    ⟨fun r q v => by
      change act (r • q) v = r • act q v
      simp only [act, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
        Quaternion.imK_smul, smul_eq_mul, mul_smul, smul_add]⟩
  have hmul := Module.finrank_mul_finrank ℝ (Quaternion ℝ) V
  have hqdim : Module.finrank ℝ (Quaternion ℝ) = 4 := by
    let e : Quaternion ℝ ≃ₗ[ℝ] (Fin 4 → ℝ) :=
      { toFun := fun q => ![q.re, q.imI, q.imJ, q.imK]
        map_add' := fun p q => by funext i; fin_cases i <;> simp
        map_smul' := fun r q => by funext i; fin_cases i <;> simp
        invFun := fun f => ⟨f 0, f 1, f 2, f 3⟩
        left_inv := fun q => by ext <;> rfl
        right_inv := fun f => by funext i; fin_cases i <;> rfl }
    rw [e.finrank_eq, Module.finrank_fin_fun]
  rw [hqdim] at hmul
  exact ⟨Module.finrank (Quaternion ℝ) V, hmul.symm⟩

private lemma finrank_symMat4C : Module.finrank ℂ symMat4C = 10 := by
  let U := (Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 ≤ p.2)
  have hU : U.card = 10 := by decide
  let e : symMat4C ≃ₗ[ℂ] (U → ℂ) :=
    { toFun := fun M p => M.1 p.1.1 p.1.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f =>
        ⟨Matrix.of fun i j =>
          if h : i ≤ j then f ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
          else f ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_ge h⟩⟩,
         by ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply]
            rcases lt_trichotomy i j with hlt | rfl | hgt
            · simp [le_of_lt hlt, not_le_of_gt hlt]
            · simp
            · simp [le_of_lt hgt, not_le_of_gt hgt]⟩
      left_inv := fun M => by
        apply Subtype.ext; ext i j
        have hM : M.1 j i = M.1 i j := by
          have := congrArg (fun X : Matrix _ _ ℂ => X i j) M.2
          simpa [Matrix.transpose_apply] using this
        by_cases h : i ≤ j <;> simp [h, hM]
      right_inv := fun f => by
        funext ⟨⟨i, j⟩, hp⟩; simp [(Finset.mem_filter.mp hp).2] }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_coe, hU]

private lemma finrank_sl4C : Module.finrank ℂ sl4C = 15 := by
  have hsurj : Function.Surjective (Matrix.traceLinearMap (Fin 4) ℂ ℂ) := fun r =>
    ⟨Matrix.single 0 0 r, by simp [Matrix.traceLinearMap, Matrix.trace, Matrix.diag, Matrix.single_apply]⟩
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap (Fin 4) ℂ ℂ)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin] at h
  change Module.finrank ℂ (LinearMap.ker (Matrix.traceLinearMap (Fin 4) ℂ ℂ)) = 15
  omega

end OMA.P_mo_321936

open OMA.P_mo_321936 OMA.S_mo_321936 in
theorem OMA.solution : type_of% @OMA.S_mo_321936.main := by
  refine ⟨fun V _ _ _ I J K hq => quat_finrank_dvd_four V I J K hq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro V _ _ _ hdim ⟨I, J, K, hq⟩
    have := quat_finrank_dvd_four V I J K hq
    omega
  · refine ⟨finrank_symMat4C, finrank_sl4C, ?_, by decide, by decide⟩
    rw [finrank_symMat4C, finrank_sl4C, Module.finrank_fin_fun]
  · intro x hx
    have hpos : 0 < x 3 ^ 2 := sq_pos_of_ne_zero hx
    constructor
    · simp only [minkQuad, kleinBall, Set.mem_ofPred_eq, Fin.castSucc_zero, Fin.castSucc_one,
        show (2 : Fin 3).castSucc = 2 from rfl, div_pow]
      constructor <;> intro h
      · have := div_lt_div_of_pos_right (show x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < x 3 ^ 2 by linarith) hpos
        rw [div_self (ne_of_gt hpos)] at this; simpa only [add_div] using this
      · have := mul_lt_mul_of_pos_right h hpos
        rw [one_mul, add_mul, add_mul, div_mul_cancel₀ _ (ne_of_gt hpos),
            div_mul_cancel₀ _ (ne_of_gt hpos), div_mul_cancel₀ _ (ne_of_gt hpos)] at this
        linarith
    · simp only [minkQuad, kleinBoundary, Set.mem_ofPred_eq, Fin.castSucc_zero, Fin.castSucc_one,
        show (2 : Fin 3).castSucc = 2 from rfl, div_pow]
      constructor <;> intro h
      · have : (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) / x 3 ^ 2 = 1 := by
          rw [show x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = x 3 ^ 2 by linarith, div_self (ne_of_gt hpos)]
        simpa only [add_div] using this
      · have := congrArg (· * x 3 ^ 2) h
        rw [one_mul, add_mul, add_mul, div_mul_cancel₀ _ (ne_of_gt hpos),
            div_mul_cancel₀ _ (ne_of_gt hpos), div_mul_cancel₀ _ (ne_of_gt hpos)] at this
        linarith
  · refine ⟨by rw [minkMat, Matrix.det_diagonal, Fin.prod_univ_four]; simp [Matrix.cons_val], ?_⟩
    intro x hx h0
    apply hx; funext i
    have hi := congrFun h0 i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, minkMat, Matrix.mulVec_diagonal] at hi
    fin_cases i
    · change x 0 = 0; simp [Matrix.cons_val] at hi; linarith
    · change x 1 = 0; simp [Matrix.cons_val] at hi; linarith
    · change x 2 = 0; simp [Matrix.cons_val] at hi; linarith
    · change x 3 = 0; simp [Matrix.cons_val] at hi; linarith
  · intro a c ha
    constructor
    · rintro ⟨x, hx, hball⟩
      simp only [eucPlane, kleinBall, Set.mem_ofPred_eq] at hx hball
      have hcs : (a 0 * x 0 + a 1 * x 1 + a 2 * x 2) ^ 2 ≤
          (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
        nlinarith [sq_nonneg (a 0 * x 1 - a 1 * x 0), sq_nonneg (a 0 * x 2 - a 2 * x 0),
          sq_nonneg (a 1 * x 2 - a 2 * x 1)]
      have hna : 0 < a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := by
        by_contra hle; push Not at hle
        apply ha; funext i
        fin_cases i
        · change a 0 = 0; nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2)]
        · change a 1 = 0; nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2)]
        · change a 2 = 0; nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2)]
      rw [hx] at hcs; nlinarith
    · intro hlt
      have hpos : 0 < a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := lt_of_le_of_lt (sq_nonneg c) hlt
      refine ⟨fun i => (c / (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2)) * a i, ?_, ?_⟩
      · simp only [eucPlane, Set.mem_ofPred_eq]; field_simp [ne_of_gt hpos]
      · simp only [kleinBall, Set.mem_ofPred_eq]
        have : (c / (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * a 0) ^ 2 +
            (c / (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * a 1) ^ 2 +
            (c / (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * a 2) ^ 2 =
            c ^ 2 / (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) := by
          field_simp [ne_of_gt hpos]
        rw [this, div_lt_one hpos]; exact hlt
  · dsimp only
    let faces : Fin 4 → (Fin 3 → ℝ) × ℝ :=
      ![(![1, 1, 1], 1 / 2), (![1, -1, -1], 1 / 2), (![-1, 1, -1], 1 / 2), (![-1, -1, 1], 1 / 2)]
    constructor
    · intro i
      refine ⟨fun j => (1 / 6 : ℝ) * (faces i).1 j, ?_, ?_⟩
      · fin_cases i <;> simp [eucPlane, faces] <;> norm_num
      · fin_cases i <;> simp [kleinBall, faces] <;> norm_num
    · intro h0
      obtain ⟨v, hne, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      have r0 := congrFun hmul 0; have r1 := congrFun hmul 1
      have r2 := congrFun hmul 2; have r3 := congrFun hmul 3
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
        Pi.zero_apply, faces] at r0 r1 r2 r3
      simp [Matrix.cons_val] at r0 r1 r2 r3
      apply hne; funext i
      fin_cases i
      · change v 0 = 0; linarith
      · change v 1 = 0; linarith
      · change v 2 = 0; linarith
      · change v 3 = 0; linarith
