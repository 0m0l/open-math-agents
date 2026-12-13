import OMAStatements.S_mo_491993

namespace OMA.P_mo_491993

structure Mat2L1 : Type where
  m : Matrix (Fin 2) (Fin 2) ℂ

lemma mat_ext_m {x y : Mat2L1} (h : x.m = y.m) : x = y := by
  cases x; cases y; exact congrArg Mat2L1.mk h

lemma mat_ext {x y : Mat2L1} (h : ∀ i j, x.m i j = y.m i j) : x = y :=
  mat_ext_m (Matrix.ext h)

instance : Zero Mat2L1 := ⟨⟨0⟩⟩
instance : One Mat2L1 := ⟨⟨1⟩⟩
instance : Add Mat2L1 := ⟨fun x y => ⟨x.m + y.m⟩⟩
instance : Neg Mat2L1 := ⟨fun x => ⟨-x.m⟩⟩
instance : Sub Mat2L1 := ⟨fun x y => ⟨x.m - y.m⟩⟩
instance : Mul Mat2L1 := ⟨fun x y => ⟨x.m * y.m⟩⟩
instance : SMul ℂ Mat2L1 := ⟨fun z x => ⟨z • x.m⟩⟩
instance : SMul ℕ Mat2L1 := ⟨fun n x => ⟨n • x.m⟩⟩
instance : SMul ℤ Mat2L1 := ⟨fun k x => ⟨k • x.m⟩⟩
instance : NatCast Mat2L1 := ⟨fun n => ⟨n⟩⟩
instance : IntCast Mat2L1 := ⟨fun k => ⟨k⟩⟩
instance : Pow Mat2L1 ℕ := ⟨fun x n => ⟨x.m ^ n⟩⟩

@[simp] lemma m_zero : (0 : Mat2L1).m = 0 := rfl
@[simp] lemma m_one : (1 : Mat2L1).m = 1 := rfl
@[simp] lemma m_add (x y : Mat2L1) : (x + y).m = x.m + y.m := rfl
@[simp] lemma m_neg (x : Mat2L1) : (-x).m = -x.m := rfl
@[simp] lemma m_sub (x y : Mat2L1) : (x - y).m = x.m - y.m := rfl
@[simp] lemma m_mul (x y : Mat2L1) : (x * y).m = x.m * y.m := rfl
@[simp] lemma m_smul (z : ℂ) (x : Mat2L1) : (z • x).m = z • x.m := rfl

lemma m_injective : Function.Injective Mat2L1.m := fun _ _ h => mat_ext_m h

instance : AddCommGroup Mat2L1 :=
  m_injective.addCommGroup Mat2L1.m rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

noncomputable def matNorm (x : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  max (‖x 0 0‖ + ‖x 1 0‖) (‖x 0 1‖ + ‖x 1 1‖)

lemma matNorm_nonneg (x : Matrix (Fin 2) (Fin 2) ℂ) : 0 ≤ matNorm x :=
  le_max_of_le_left (add_nonneg (norm_nonneg _) (norm_nonneg _))

lemma matNorm_col_le (x : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 2) :
    ‖x 0 j‖ + ‖x 1 j‖ ≤ matNorm x := by
  fin_cases j
  · exact le_max_left _ _
  · exact le_max_right _ _

lemma matNorm_eq_zero_iff (x : Matrix (Fin 2) (Fin 2) ℂ) : matNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h0 : ‖x 0 0‖ + ‖x 1 0‖ ≤ 0 := h ▸ le_max_left _ _
    have h1 : ‖x 0 1‖ + ‖x 1 1‖ ≤ 0 := h ▸ le_max_right _ _
    have h00 : x 0 0 = 0 := norm_le_zero_iff.mp (by linarith [norm_nonneg (x 1 0)])
    have h10 : x 1 0 = 0 := norm_le_zero_iff.mp (by linarith [norm_nonneg (x 0 0)])
    have h01 : x 0 1 = 0 := norm_le_zero_iff.mp (by linarith [norm_nonneg (x 1 1)])
    have h11 : x 1 1 = 0 := norm_le_zero_iff.mp (by linarith [norm_nonneg (x 0 1)])
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h10, h01, h11]
  · rintro rfl
    simp [matNorm]

lemma matNorm_add_le (x y : Matrix (Fin 2) (Fin 2) ℂ) :
    matNorm (x + y) ≤ matNorm x + matNorm y := by
  apply max_le
  · calc ‖(x + y) 0 0‖ + ‖(x + y) 1 0‖
        ≤ (‖x 0 0‖ + ‖y 0 0‖) + (‖x 1 0‖ + ‖y 1 0‖) :=
          add_le_add (norm_add_le _ _) (norm_add_le _ _)
      _ = (‖x 0 0‖ + ‖x 1 0‖) + (‖y 0 0‖ + ‖y 1 0‖) := by ring
      _ ≤ matNorm x + matNorm y := add_le_add (le_max_left _ _) (le_max_left _ _)
  · calc ‖(x + y) 0 1‖ + ‖(x + y) 1 1‖
        ≤ (‖x 0 1‖ + ‖y 0 1‖) + (‖x 1 1‖ + ‖y 1 1‖) :=
          add_le_add (norm_add_le _ _) (norm_add_le _ _)
      _ = (‖x 0 1‖ + ‖x 1 1‖) + (‖y 0 1‖ + ‖y 1 1‖) := by ring
      _ ≤ matNorm x + matNorm y := add_le_add (le_max_right _ _) (le_max_right _ _)

lemma matNorm_neg (x : Matrix (Fin 2) (Fin 2) ℂ) : matNorm (-x) = matNorm x := by
  simp [matNorm, norm_neg]

lemma matNorm_mul_le (x y : Matrix (Fin 2) (Fin 2) ℂ) :
    matNorm (x * y) ≤ matNorm x * matNorm y := by
  have hcol : ∀ j : Fin 2, ‖(x * y) 0 j‖ + ‖(x * y) 1 j‖ ≤ matNorm x * matNorm y := by
    intro j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]
    calc ‖x 0 0 * y 0 j + x 0 1 * y 1 j‖ + ‖x 1 0 * y 0 j + x 1 1 * y 1 j‖
        ≤ (‖x 0 0‖ * ‖y 0 j‖ + ‖x 0 1‖ * ‖y 1 j‖) +
            (‖x 1 0‖ * ‖y 0 j‖ + ‖x 1 1‖ * ‖y 1 j‖) := by
          gcongr <;> exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ = (‖x 0 0‖ + ‖x 1 0‖) * ‖y 0 j‖ + (‖x 0 1‖ + ‖x 1 1‖) * ‖y 1 j‖ := by ring
      _ ≤ matNorm x * ‖y 0 j‖ + matNorm x * ‖y 1 j‖ := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = matNorm x * (‖y 0 j‖ + ‖y 1 j‖) := by ring
      _ ≤ matNorm x * matNorm y := by
          gcongr
          · exact matNorm_nonneg x
          · exact matNorm_col_le y j
  exact max_le (hcol 0) (hcol 1)

noncomputable instance : NormedAddCommGroup Mat2L1 where
  norm x := matNorm x.m
  dist x y := matNorm (x.m - y.m)
  dist_self x := by simp [matNorm_eq_zero_iff]
  dist_comm x y := by
    change matNorm (x.m - y.m) = matNorm (y.m - x.m)
    have h : x.m - y.m = -(y.m - x.m) := (neg_sub y.m x.m).symm
    rw [h, matNorm_neg]
  dist_triangle x y z := by
    have h : x.m - z.m = (x.m - y.m) + (y.m - z.m) := by abel
    rw [h]
    exact matNorm_add_le _ _
  eq_of_dist_eq_zero h := mat_ext_m (sub_eq_zero.mp ((matNorm_eq_zero_iff _).mp h))
  dist_eq x y := by
    change matNorm (x.m - y.m) = matNorm (-x.m + y.m)
    have h : x.m - y.m = -(y.m - x.m) := (neg_sub y.m x.m).symm
    rw [neg_add_eq_sub, h, matNorm_neg]

instance : Ring Mat2L1 where
  mul_assoc a b c := mat_ext_m (mul_assoc a.m b.m c.m)
  one_mul a := mat_ext_m (one_mul a.m)
  mul_one a := mat_ext_m (mul_one a.m)
  left_distrib a b c := mat_ext_m (left_distrib a.m b.m c.m)
  right_distrib a b c := mat_ext_m (right_distrib a.m b.m c.m)
  zero_mul a := mat_ext_m (zero_mul a.m)
  mul_zero a := mat_ext_m (mul_zero a.m)
  natCast_zero := mat_ext_m Nat.cast_zero
  natCast_succ n := mat_ext_m (Nat.cast_succ n)
  intCast_ofNat n := mat_ext_m (Int.cast_natCast n)
  intCast_negSucc n := mat_ext_m (Int.cast_negSucc n)
  npow n x := ⟨x.m ^ n⟩
  npow_zero x := mat_ext_m (pow_zero x.m)
  npow_succ n x := mat_ext_m (pow_succ x.m n)

noncomputable instance : NormedRing Mat2L1 where
  dist_eq := NormedAddCommGroup.dist_eq
  norm_mul_le x y := matNorm_mul_le x.m y.m

instance : Module ℂ Mat2L1 where
  one_smul x := mat_ext_m (one_smul ℂ x.m)
  mul_smul r s x := mat_ext_m (mul_smul r s x.m)
  smul_zero r := mat_ext_m (smul_zero r)
  smul_add r x y := mat_ext_m (smul_add r x.m y.m)
  add_smul r s x := mat_ext_m (add_smul r s x.m)
  zero_smul x := mat_ext_m (zero_smul ℂ x.m)

instance : Algebra ℂ Mat2L1 :=
  Algebra.ofModule (fun r x y => mat_ext_m (Algebra.smul_mul_assoc r x.m y.m))
    (fun r x y => mat_ext_m (Algebra.mul_smul_comm r x.m y.m))

noncomputable instance : NormedAlgebra ℂ Mat2L1 where
  norm_smul_le z x := by
    change matNorm (z • x.m) ≤ ‖z‖ * matNorm x.m
    simp only [matNorm, Matrix.smul_apply, smul_eq_mul, norm_mul, ← mul_add]
    rw [← mul_max_of_nonneg _ _ (norm_nonneg z)]
  algebraMap := algebraMap ℂ Mat2L1
  commutes' := Algebra.commutes
  smul_def' := Algebra.smul_def

instance : NormOneClass Mat2L1 where
  norm_one := by
    change matNorm 1 = 1
    simp [matNorm, Matrix.one_apply]

noncomputable def matLinearEquiv : Mat2L1 ≃ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun := Mat2L1.m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := Mat2L1.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance : Module.Finite ℂ Mat2L1 :=
  Module.Finite.equiv matLinearEquiv.symm

instance : CompleteSpace Mat2L1 :=
  FiniteDimensional.complete ℂ Mat2L1

noncomputable def starInv (x : Mat2L1) : Mat2L1 := ⟨Matrix.conjTranspose x.m⟩

lemma starInv_isBanach : OMA.S_mo_491993.IsBanachInvolution starInv := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · letI : NormedSpace ℝ Mat2L1 := NormedSpace.restrictScalars ℝ ℂ Mat2L1
    haveI : Module.Finite ℝ Mat2L1 := Module.Finite.trans ℂ Mat2L1
    let L : Mat2L1 →ₗ[ℝ] Mat2L1 :=
      { toFun := starInv
        map_add' := fun a b => mat_ext_m (Matrix.conjTranspose_add a.m b.m)
        map_smul' := fun r a => mat_ext_m (by
          change Matrix.conjTranspose ((r : ℂ) • a.m) = (r : ℂ) • Matrix.conjTranspose a.m
          rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]) }
    exact L.continuous_of_finiteDimensional
  · intro a; exact mat_ext_m (Matrix.conjTranspose_conjTranspose a.m)
  · intro a b; exact mat_ext_m (Matrix.conjTranspose_add a.m b.m)
  · intro z a; exact mat_ext_m (Matrix.conjTranspose_smul z a.m)
  · intro a b; exact mat_ext_m (Matrix.conjTranspose_mul a.m b.m)

lemma starInv_hasSandwiches : OMA.S_mo_491993.HasSandwiches starInv := by
  intro a
  by_cases ha : ‖a‖ = 0
  · have ha0 : a = 0 := norm_eq_zero.mp ha
    subst ha0
    refine ⟨1, 1, norm_one, norm_one, ?_, ?_⟩
    · apply mat_ext_m; simp [starInv]
    · simp [starInv]
  · have hMpos : 0 < ‖a‖ := lt_of_le_of_ne (norm_nonneg a) (Ne.symm ha)
    set M := ‖a‖
    have hex : ∃ i₀ j₀ : Fin 2, M / 2 ≤ ‖a.m i₀ j₀‖ := by
      have hM : M = max (‖a.m 0 0‖ + ‖a.m 1 0‖) (‖a.m 0 1‖ + ‖a.m 1 1‖) := rfl
      simp only [Fin.exists_fin_two]
      rcases le_max_iff.mp (le_of_eq hM) with h0 | h1
      · by_cases h : ‖a.m 0 0‖ ≤ ‖a.m 1 0‖
        · exact Or.inr (Or.inl (by linarith))
        · exact Or.inl (Or.inl (by linarith))
      · by_cases h : ‖a.m 0 1‖ ≤ ‖a.m 1 1‖
        · exact Or.inr (Or.inr (by linarith))
        · exact Or.inl (Or.inr (by linarith))
    rcases hex with ⟨i₀, j₀, hv₀⟩
    set v₀ : ℂ := a.m i₀ j₀
    set v₁ : ℂ := a.m i₀ (1 - j₀)
    have hv₀_pos : 0 < ‖v₀‖ := lt_of_lt_of_le (half_pos hMpos) hv₀
    have hv₀_ne : (‖v₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv₀_pos.ne'
    have hden_pos : 0 < ‖v₀‖ + ‖v₁‖ := add_pos_of_pos_of_nonneg hv₀_pos (norm_nonneg v₁)
    set t : ℝ := (M / 2 + ‖v₁‖) / (‖v₀‖ + ‖v₁‖)
    have ht0 : 0 ≤ t := div_nonneg (add_nonneg (div_nonneg hMpos.le (by norm_num)) (norm_nonneg v₁)) hden_pos.le
    have ht1 : t ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
    set w₀ : ℂ := (t : ℂ) * (star v₀ / (‖v₀‖ : ℂ))
    set u₁ : ℂ := if v₁ = 0 then 1 else star v₁ / (‖v₁‖ : ℂ)
    set w₁ : ℂ := -(((1 - t : ℝ) : ℂ)) * u₁
    have hw₀_norm : ‖w₀‖ = t := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg v₀), norm_star, div_self hv₀_pos.ne', mul_one]
    have hu₁_norm : ‖u₁‖ = 1 := by
      dsimp [u₁]
      split_ifs with hv1
      · exact norm_one
      · simp [norm_div, norm_star, div_self (norm_ne_zero_iff.mpr hv1)]
    have hw₁_norm : ‖w₁‖ = 1 - t := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ht1),
        hu₁_norm, mul_one]
    let b : Mat2L1 := ⟨Matrix.of (fun i _ => if i = i₀ then (1 : ℂ) else 0)⟩
    let c : Mat2L1 := ⟨Matrix.of (fun i _ => if i = j₀ then w₀ else w₁)⟩
    have hb_norm : ‖b‖ = 1 := by
      change matNorm b.m = 1
      fin_cases i₀ <;> simp [matNorm, b]
    have hc_norm : ‖c‖ = 1 := by
      change matNorm c.m = 1
      fin_cases j₀ <;> simp [matNorm, c, hw₀_norm, hw₁_norm, max_self] <;> linarith
    have hmul_val : ∀ i j : Fin 2, (starInv b * a * c).m i j = ((M / 2 : ℝ) : ℂ) := by
      have hsum : v₀ * w₀ + v₁ * w₁ = ((M / 2 : ℝ) : ℂ) := by
        have hv0sq : v₀ * star v₀ = ((‖v₀‖ * ‖v₀‖ : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq,
            Complex.ofReal_mul]
        have hv0w0 : v₀ * w₀ = ((t * ‖v₀‖ : ℝ) : ℂ) := by
          dsimp [w₀]
          calc v₀ * ((t : ℂ) * (star v₀ / (‖v₀‖ : ℂ)))
              = (t : ℂ) * ((v₀ * star v₀) / (‖v₀‖ : ℂ)) := by ring
            _ = (t : ℂ) * (((‖v₀‖ * ‖v₀‖ : ℝ) : ℂ) / (‖v₀‖ : ℂ)) := by rw [hv0sq]
            _ = (t : ℂ) * (‖v₀‖ : ℂ) := by
                congr 1
                rw [Complex.ofReal_mul, mul_div_cancel_right₀ _ hv₀_ne]
            _ = ((t * ‖v₀‖ : ℝ) : ℂ) := by rw [Complex.ofReal_mul]
        have hv1w1 : v₁ * w₁ = -(((1 - t) * ‖v₁‖ : ℝ) : ℂ) := by
          dsimp [w₁, u₁]
          by_cases hv1 : v₁ = 0
          · simp [hv1]
          · have hv1_ne : (‖v₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv1)
            have hv1sq : v₁ * star v₁ = ((‖v₁‖ * ‖v₁‖ : ℝ) : ℂ) := by
              rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq,
                Complex.ofReal_mul]
            rw [if_neg hv1]
            calc v₁ * (-(((1 - t : ℝ) : ℂ)) * (star v₁ / (‖v₁‖ : ℂ)))
                = -(((1 - t : ℝ) : ℂ)) * ((v₁ * star v₁) / (‖v₁‖ : ℂ)) := by ring
              _ = -(((1 - t : ℝ) : ℂ)) * (((‖v₁‖ * ‖v₁‖ : ℝ) : ℂ) / (‖v₁‖ : ℂ)) := by rw [hv1sq]
              _ = -(((1 - t : ℝ) : ℂ)) * (‖v₁‖ : ℂ) := by
                  congr 2
                  rw [Complex.ofReal_mul, mul_div_cancel_right₀ _ hv1_ne]
              _ = -(((1 - t) * ‖v₁‖ : ℝ) : ℂ) := by rw [neg_mul, ← Complex.ofReal_mul]
        rw [hv0w0, hv1w1, ← sub_eq_add_neg, ← Complex.ofReal_sub]
        congr 1
        dsimp [t]
        field_simp [hden_pos.ne']
        ring
      intro i j
      have hba : ∀ k : Fin 2, (starInv b * a).m i k = a.m i₀ k := by
        intro k
        simp only [m_mul, starInv, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, b]
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro m _ hm; simp [hm]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      rw [m_mul, Matrix.mul_apply]
      simp_rw [hba]
      simp only [c, Matrix.of_apply]
      rcases (by omega : j₀ = 0 ∨ j₀ = 1) with hj | hj
      · simp only [hj, Fin.sum_univ_two, Fin.isValue, ite_true, ite_false]
        simpa [v₀, v₁, hj] using hsum
      · simp only [hj, Fin.sum_univ_two, Fin.isValue, ite_true, ite_false]
        rw [add_comm]
        simpa [v₀, v₁, hj] using hsum
    have hherm : starInv b * a * c = starInv c * starInv a * b := by
      have hself : starInv (starInv b * a * c) = starInv b * a * c := by
        apply mat_ext; intro i j
        change star ((starInv b * a * c).m j i) = (starInv b * a * c).m i j
        rw [hmul_val j i, hmul_val i j, Complex.star_def, Complex.conj_ofReal]
      calc starInv b * a * c
          = starInv (starInv b * a * c) := hself.symm
        _ = starInv c * starInv (starInv b * a) := mat_ext_m (Matrix.conjTranspose_mul _ _)
        _ = starInv c * (starInv a * starInv (starInv b)) := by
            congr 1
            exact mat_ext_m (Matrix.conjTranspose_mul _ _)
        _ = starInv c * starInv a * b := by
            rw [← mul_assoc]
            congr 1
            exact mat_ext_m (Matrix.conjTranspose_conjTranspose b.m)
    have hnorm_eq : ‖starInv b * a * c‖ = M := by
      change matNorm (starInv b * a * c).m = M
      simp only [matNorm, hmul_val, Complex.norm_real, Real.norm_of_nonneg (half_pos hMpos).le,
        max_self]
      linarith
    exact ⟨b, c, hb_norm, hc_norm, hherm, hnorm_eq⟩

theorem disproof_helper : ¬ type_of% @OMA.S_mo_491993.main := by
  intro h
  have h1 := h Mat2L1 starInv starInv_isBanach starInv_hasSandwiches
  let a : Mat2L1 := ⟨!![(1 : ℂ), 0; 1, 0]⟩
  have ha := h1 a
  have hnorm_a : ‖a‖ = 2 := by
    change matNorm a.m = 2
    norm_num [matNorm, a]
  have hnorm_sa : ‖starInv a * a‖ = 2 := by
    change matNorm (starInv a * a).m = 2
    have hmul : (starInv a * a).m = !![(2 : ℂ), 0; 0, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [starInv, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, a] <;>
        norm_num
    rw [matNorm, hmul]
    norm_num
  rw [hnorm_a, hnorm_sa] at ha
  norm_num at ha

end OMA.P_mo_491993

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_491993.main) :=
  OMA.P_mo_491993.disproof_helper
