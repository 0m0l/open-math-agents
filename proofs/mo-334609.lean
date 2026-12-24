import OMAStatements.S_mo_334609

open OMA.S_mo_334609 Matrix
open scoped BigOperators ComplexOrder

private theorem ray {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    hermQ n H v = dotProduct (star v) (H *ᵥ v) := by
  simp [hermQ, mulVec, dotProduct, Finset.mul_sum, mul_assoc]

private theorem rigid (d : ℕ) (c L U : ℝ) (b : Fin d → ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ)
    (h : ∀ x, L ≤ c + dotProduct b x + dotProduct x (Q *ᵥ x) ∧
       c + dotProduct b x + dotProduct x (Q *ᵥ x) ≤ U) :
    b = 0 ∧ ∀ x, dotProduct x (Q *ᵥ x) = 0 := by
  have aux (x : Fin d → ℝ) :
      dotProduct b x = 0 ∧ dotProduct x (Q *ᵥ x) = 0 := by
    let p := dotProduct b x
    let q := dotProduct x (Q *ᵥ x)
    have ht (t : ℝ) : L ≤ c + t * p + t ^ 2 * q ∧ c + t * p + t ^ 2 * q ≤ U := by
      simpa [p, q, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        pow_two, mul_assoc] using h (t • x)
    have hm (t : ℝ) : L ≤ c + t ^ 2 * q ∧ c + t ^ 2 * q ≤ U := by
      have h₁ := ht t
      have h₂ := ht (-t)
      constructor <;> nlinarith [h₁.1, h₁.2, h₂.1, h₂.2]
    have hq : q = 0 := by
      rcases lt_trichotomy q 0 with hn | he | hp
      · let s := |L - c| + 1
        let t := 1 + s / (-q)
        have hs : 0 < s := by dsimp [s]; positivity
        have ht₀ : 1 ≤ t := by dsimp [t]; linarith [div_nonneg hs.le (neg_nonneg.mpr hn.le)]
        have hprod : (t - 1) * (-q) = s := by rw [show t - 1 = s / (-q) by dsimp [t]; ring, div_mul_cancel₀ _ (neg_ne_zero.mpr hn.ne)]
        have hsq := mul_nonneg (show 0 ≤ t ^ 2 - (t - 1) by nlinarith) (neg_nonneg.mpr hn.le)
        have hbound := (hm t).1
        dsimp [s] at hprod
        nlinarith [le_abs_self (L-c), neg_abs_le (L-c)]
      · exact he
      · let s := |U - c| + 1
        let t := 1 + s / q
        have hs : 0 < s := by dsimp [s]; positivity
        have ht₀ : 1 ≤ t := by dsimp [t]; linarith [div_nonneg hs.le hp.le]
        have hprod : (t - 1) * q = s := by rw [show t - 1 = s / q by dsimp [t]; ring, div_mul_cancel₀ _ hp.ne']
        have hsq := mul_nonneg (show 0 ≤ t ^ 2 - (t - 1) by nlinarith) hp.le
        have hbound := (hm t).2
        dsimp [s] at hprod
        nlinarith [le_abs_self (U-c), neg_abs_le (U-c)]
    have hp : p = 0 := by
      by_contra hn
      have hh := (ht ((U - c + 1) / p)).2
      rw [hq, mul_zero, add_zero, div_mul_cancel₀ _ hn] at hh
      linarith
    exact ⟨hp, hq⟩
  refine ⟨funext fun i => ?_, fun x => (aux x).2⟩
  simpa [dotProduct, Pi.single_apply] using (aux (Pi.single i 1)).1

private theorem schur {m k : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (B : Matrix (Fin m) (Fin k) ℂ) (D : Matrix (Fin k) (Fin k) ℂ)
    (hA : A.IsHermitian) (hu : IsUnit A.det) :
    blockLower m k A B * blockHerm m k A B D * (blockLower m k A B).conjTranspose =
      Matrix.fromBlocks A 0 0 (D - B.conjTranspose * A⁻¹ * B) ∧
    (blockHerm m k A B D).det = A.det * (D - B.conjTranspose * A⁻¹ * B).det := by
  have hAI : (A⁻¹).conjTranspose = A⁻¹ := by
    rw [conjTranspose_nonsing_inv, hA.eq]
  have h₁ : Bᴴ * A⁻¹ * A = Bᴴ := by
    rw [Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one]
  have h₂ : A * (A⁻¹ * B) = B := by
    rw [← Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.one_mul]
  have hh : blockLower m k A B * blockHerm m k A B D *
      (blockLower m k A B).conjTranspose =
      Matrix.fromBlocks A 0 0 (D - B.conjTranspose * A⁻¹ * B) := by
    simp [blockLower, blockHerm, fromBlocks_multiply, fromBlocks_conjTranspose,
      conjTranspose_mul, hAI, h₁, h₂, sub_eq_add_neg, add_comm]
  refine ⟨hh, ?_⟩
  have hd : (blockLower m k A B).det = 1 := by
    simp [blockLower, det_fromBlocks_zero₁₂]
  have hh' := congrArg Matrix.det hh
  simpa [det_mul, det_conjTranspose, hd, det_fromBlocks_zero₁₂] using hh'

private theorem unitNorm {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (h : H.IsHermitian) (i : Fin n) : cNormSq n (h.eigenvectorBasis i) = 1 := by
  simp [cNormSq, Complex.normSq_eq_norm_sq, ← EuclideanSpace.norm_sq_eq]

private theorem re_self {n : ℕ} (v : Fin n → ℂ) :
    (dotProduct (star v) v).re = cNormSq n v := by
  simp only [dotProduct, cNormSq, Complex.re_sum, Pi.star_apply, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

private theorem posForm {ι : Type*} [Fintype ι] {T : Matrix ι ι ℂ}
    (h : T.IsHermitian) (hp : ∀ v : ι → ℂ, v ≠ 0 →
      0 < (dotProduct (star v) (T *ᵥ v)).re) : T.PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos h
  intro v hv
  exact Complex.pos_iff.mpr ⟨hp v hv, (h.im_star_dotProduct_mulVec_self v).symm⟩

private theorem fischer (m k : ℕ) (A : Matrix (Fin m) (Fin m) ℂ)
    (B : Matrix (Fin m) (Fin k) ℂ) (hA : A.IsHermitian)
    (hp : ∀ u, u ≠ 0 → 0 < (hermQ m A u).re)
    (hH : ∀ w : Fin m ⊕ Fin k → ℂ, w ≠ 0 →
      0 < (∑ i, ∑ j, star (w i) * blockHerm m k A B 1 i j * w j).re) :
    (blockHerm m k A B 1).det.re ≤ A.det.re ∧
      ((blockHerm m k A B 1).det = A.det ↔ B = 0) := by
  have hAp : A.PosDef := posForm hA (by simpa only [ray] using hp)
  have hHp : (blockHerm m k A B 1).PosDef := by
    apply posForm (by simp [blockHerm, IsHermitian, fromBlocks_conjTranspose, hA.eq])
    simpa only [dotProduct, mulVec, Finset.mul_sum, mul_assoc, Pi.star_apply] using hH
  obtain ⟨hc, hd⟩ := schur A B 1 hA ((isUnit_iff_isUnit_det _).mp hAp.isUnit)
  have hL : IsUnit (blockLower m k A B) := by
    apply (isUnit_iff_isUnit_det _).mpr
    simp [blockLower, det_fromBlocks_zero₁₂]
  let C := Bᴴ * A⁻¹ * B
  let S := 1 - C
  have hS : S.PosDef := by
    have hdiag : (fromBlocks A 0 0 S).PosDef := hc ▸ hL.posDef_star_right_conjugate_iff.mpr hHp
    exact hdiag.submatrix (Sum.inr_injective : Function.Injective (Sum.inr : Fin k → Fin m ⊕ Fin k))
  have hC : C.PosSemidef := hAp.inv.posSemidef.conjTranspose_mul_mul_same B
  let e := hS.isHermitian.eigenvalues
  have ep (i : Fin k) : 0 < e i := hS.eigenvalues_pos i
  have eb (i : Fin k) : e i ≤ 1 := by
    let v : Fin k → ℂ := hS.isHermitian.eigenvectorBasis i
    have hv := unitNorm hS.isHermitian i
    have hh := hC.re_dotProduct_nonneg v
    have he : e i = (dotProduct (star v) (S *ᵥ v)).re := hS.isHermitian.eigenvalues_eq i
    rw [he]
    change (dotProduct (star v) ((1 - C) *ᵥ v)).re ≤ 1
    rw [sub_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re, re_self, hv]
    exact sub_le_self _ hh
  have hdS : S.det = ((∏ i, e i : ℝ) : ℂ) := by
    rw [hS.isHermitian.det_eq_prod_eigenvalues, Complex.ofReal_prod]
    rfl
  have hprod : (∏ i, e i) ≤ 1 := by
    simpa using (Finset.prod_le_prod (s := Finset.univ) (g := fun _ : Fin k => (1 : ℝ))
      (fun i _ => (ep i).le) (fun i _ => eb i))
  change (blockHerm m k A B 1).det = A.det * S.det at hd
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · rw [hd, hdS, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_le_of_le_one_right (Complex.pos_iff.mp hAp.det_pos).1.le hprod
  · intro heq
    have h1 : S.det = 1 := mul_left_cancel₀ hAp.det_pos.ne' (by rw [← hd, heq, mul_one])
    have hc1 : (∏ i, e i) = 1 := by
      rw [hdS] at h1
      exact_mod_cast h1
    have hall (i : Fin k) : e i = 1 := by
      by_contra hn
      have hh := Finset.prod_lt_prod (s := Finset.univ) (g := fun _ : Fin k => (1 : ℝ))
        (fun j _ => ep j) (fun j _ => eb j)
        ⟨i, Finset.mem_univ i, lt_of_le_of_ne (eb i) hn⟩
      simpa [hc1] using hh
    have hs1 : S = 1 := by
      conv_lhs => rw [hS.isHermitian.spectral_theorem]
      simp [Function.comp_def, show hS.isHermitian.eigenvalues = fun _ => 1 from funext hall]
    have hc0 : C = 0 := by
      change 1 - C = 1 at hs1
      exact sub_eq_self.mp hs1
    ext i j
    let x : Fin k → ℂ := Pi.single j 1
    have hz : B *ᵥ x = 0 := by
      by_contra hn
      have hh := hAp.inv.dotProduct_mulVec_pos hn
      rw [← show dotProduct (star x) (C *ᵥ x) =
          dotProduct (star (B *ᵥ x)) (A⁻¹ *ᵥ (B *ᵥ x)) by
        simp only [C, ← mulVec_mulVec, star_mulVec, dotProduct_mulVec, vecMul_vecMul],
        hc0, zero_mulVec, dotProduct_zero] at hh
      exact (lt_irrefl _ hh)
    simpa [x, mulVec_single_one] using congrFun hz i
  · intro hb
    simpa [S, C, hb] using hd

theorem OMA.solution : type_of% @OMA.S_mo_334609.main := by
  refine ⟨?_, rigid, (fun _ _ => schur), fischer⟩
  intro n H A hH hA hlo hhi
  have hbound (i : Fin n) : A⁻¹ ≤ hH.eigenvalues i ∧ hH.eigenvalues i ≤ A := by
    let v : Fin n → ℂ := hH.eigenvectorBasis i
    have hv : cNormSq n v = 1 := unitNorm hH i
    have hr : (hermQ n H v).re = hH.eigenvalues i := by
      rw [ray]
      exact (hH.eigenvalues_eq i).symm
    exact ⟨by simpa [hv, hr] using hlo v, by simpa [hv, hr] using hhi v⟩
  have hnon : 0 ≤ A⁻¹ := inv_nonneg.mpr (by linarith)
  rw [hH.det_eq_prod_eigenvalues, hH.trace_eq_sum_eigenvalues]
  change _ ≤ (∏ i, (hH.eigenvalues i : ℂ)).re ∧ _ ≤ _ ∧ _ ≤
    (∑ i, (hH.eigenvalues i : ℂ)).re ∧ _ ≤ _
  rw [← Complex.ofReal_prod, ← Complex.ofReal_sum, Complex.ofReal_re, Complex.ofReal_re]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using (Finset.prod_le_prod (s := Finset.univ)
      (f := fun _ : Fin n => A⁻¹) (g := hH.eigenvalues)
      (fun _ _ => hnon) (fun i _ => (hbound i).1))
  · change (∏ i, Complex.ofReal (hH.eigenvalues i)).re ≤ A ^ n
    rw [← Complex.ofReal_prod Finset.univ hH.eigenvalues, Complex.ofReal_re]
    simpa using (Finset.prod_le_prod (s := Finset.univ)
      (f := hH.eigenvalues) (g := fun _ : Fin n => A)
      (fun i _ => hnon.trans (hbound i).1) (fun i _ => (hbound i).2))
  · simpa [nsmul_eq_mul] using (Finset.sum_le_sum (s := Finset.univ)
      (f := fun _ : Fin n => A⁻¹) (g := hH.eigenvalues) (fun i _ => (hbound i).1))
  · simpa [nsmul_eq_mul] using (Finset.sum_le_sum (s := Finset.univ)
      (f := hH.eigenvalues) (g := fun _ : Fin n => A) (fun i _ => (hbound i).2))
