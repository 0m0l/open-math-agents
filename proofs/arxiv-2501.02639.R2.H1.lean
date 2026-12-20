import OMAReductions.R_arxiv_2501_02639_R2

-- Step arxiv-2501.02639.R2.H1: hypothesis H1 of reduction arxiv-2501.02639.R2
-- Credit: @chenyangsu

namespace Arxiv250102639R2H1

open OMA.S_arxiv_2501_02639 Polynomial Finset

lemma label_lt_offset_add_blockSize (n : ℕ) {k : ℕ} (μ : Fin k → ℕ → ℕ)
    (i : Fin k) {r p : ℕ} (hr : r < n) (hp : p < μ i r) :
    label n μ i r p < offset n μ i + blockSize n μ i := by
  have hsub : insert r (Finset.Ioo r n) ⊆ Finset.range n := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_Ioo, Finset.mem_range] at hs ⊢
    omega
  have hnotmem : r ∉ Finset.Ioo r n := by simp
  have hle : (∑ s ∈ Finset.Ioo r n, μ i s) + μ i r ≤ blockSize n μ i := by
    calc
      (∑ s ∈ Finset.Ioo r n, μ i s) + μ i r
          = ∑ s ∈ insert r (Finset.Ioo r n), μ i s := by
              rw [Finset.sum_insert hnotmem, add_comm]
      _ ≤ ∑ s ∈ Finset.range n, μ i s := Finset.sum_le_sum_of_subset hsub
      _ = blockSize n μ i := rfl
  unfold label
  omega

lemma offset_add_blockSize_le_offset (n : ℕ) {k : ℕ} (μ : Fin k → ℕ → ℕ)
    {i₁ i₂ : Fin k} (hij : i₁ < i₂) :
    offset n μ i₁ + blockSize n μ i₁ ≤ offset n μ i₂ := by
  have hsub : insert i₁ (Finset.univ.filter (· < i₁)) ⊆ Finset.univ.filter (· < i₂) := by
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    rcases hl with rfl | hl
    · exact hij
    · exact lt_trans hl hij
  have hnotmem : i₁ ∉ Finset.univ.filter (· < i₁) := by simp
  calc
    offset n μ i₁ + blockSize n μ i₁
        = ∑ l ∈ insert i₁ (Finset.univ.filter (· < i₁)), blockSize n μ l := by
            unfold offset
            rw [Finset.sum_insert hnotmem, add_comm]
    _ ≤ ∑ l ∈ Finset.univ.filter (· < i₂), blockSize n μ l :=
          Finset.sum_le_sum_of_subset hsub
    _ = offset n μ i₂ := rfl

lemma label_inj (n : ℕ) {k : ℕ} (μ : Fin k → ℕ → ℕ)
    {i₁ i₂ : Fin k} {r₁ r₂ p₁ p₂ : ℕ}
    (hr₁ : r₁ < n) (hp₁ : p₁ < μ i₁ r₁)
    (hr₂ : r₂ < n) (hp₂ : p₂ < μ i₂ r₂)
    (heq : label n μ i₁ r₁ p₁ = label n μ i₂ r₂ p₂) :
    i₁ = i₂ ∧ r₁ = r₂ ∧ p₁ = p₂ := by
  have hi : i₁ = i₂ := by
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exfalso
      have h1 := label_lt_offset_add_blockSize n μ i₁ hr₁ hp₁
      have h2 := offset_add_blockSize_le_offset n μ hlt
      have h3 : offset n μ i₂ ≤ label n μ i₂ r₂ p₂ := by unfold label; omega
      omega
    · rfl
    · exfalso
      have h1 := label_lt_offset_add_blockSize n μ i₂ hr₂ hp₂
      have h2 := offset_add_blockSize_le_offset n μ hgt
      have h3 : offset n μ i₁ ≤ label n μ i₁ r₁ p₁ := by unfold label; omega
      omega
  subst hi
  have hrem : (∑ s ∈ Finset.Ioo r₁ n, μ i₁ s) + p₁ = (∑ s ∈ Finset.Ioo r₂ n, μ i₁ s) + p₂ := by
    unfold label at heq
    omega
  have hr : r₁ = r₂ := by
    rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
    · exfalso
      have hsub : insert r₂ (Finset.Ioo r₂ n) ⊆ Finset.Ioo r₁ n := by
        intro s hs
        simp only [Finset.mem_insert, Finset.mem_Ioo] at hs ⊢
        omega
      have hnotmem : r₂ ∉ Finset.Ioo r₂ n := by simp
      have hle : (∑ s ∈ Finset.Ioo r₂ n, μ i₁ s) + μ i₁ r₂ ≤ ∑ s ∈ Finset.Ioo r₁ n, μ i₁ s := by
        calc
          (∑ s ∈ Finset.Ioo r₂ n, μ i₁ s) + μ i₁ r₂
              = ∑ s ∈ insert r₂ (Finset.Ioo r₂ n), μ i₁ s := by
                  rw [Finset.sum_insert hnotmem, add_comm]
          _ ≤ ∑ s ∈ Finset.Ioo r₁ n, μ i₁ s := Finset.sum_le_sum_of_subset hsub
      omega
    · rfl
    · exfalso
      have hsub : insert r₁ (Finset.Ioo r₁ n) ⊆ Finset.Ioo r₂ n := by
        intro s hs
        simp only [Finset.mem_insert, Finset.mem_Ioo] at hs ⊢
        omega
      have hnotmem : r₁ ∉ Finset.Ioo r₁ n := by simp
      have hle : (∑ s ∈ Finset.Ioo r₁ n, μ i₁ s) + μ i₁ r₁ ≤ ∑ s ∈ Finset.Ioo r₂ n, μ i₁ s := by
        calc
          (∑ s ∈ Finset.Ioo r₁ n, μ i₁ s) + μ i₁ r₁
              = ∑ s ∈ insert r₁ (Finset.Ioo r₁ n), μ i₁ s := by
                  rw [Finset.sum_insert hnotmem, add_comm]
          _ ≤ ∑ s ∈ Finset.Ioo r₂ n, μ i₁ s := Finset.sum_le_sum_of_subset hsub
      omega
  subst hr
  exact ⟨rfl, rfl, by omega⟩

open Classical in
noncomputable def weightNat (n : ℕ) {k : ℕ} (μ : Fin k → ℕ → ℕ) (a : ℕ) : ℕ :=
  if h : ∃ (i : Fin k) (r p : ℕ), r < n ∧ p < μ i r ∧ a = label n μ i r p then
    let i := h.choose
    let r := h.choose_spec.choose
    let p := h.choose_spec.choose_spec.choose
    (∑ l ∈ Finset.univ.filter (· < i), μ l r) + p
  else 0

lemma weightNat_label (n : ℕ) {k : ℕ} (μ : Fin k → ℕ → ℕ)
    (i : Fin k) {r p : ℕ} (hr : r < n) (hp : p < μ i r) :
    weightNat n μ (label n μ i r p) = (∑ l ∈ Finset.univ.filter (· < i), μ l r) + p := by
  have hex : ∃ (i' : Fin k) (r' p' : ℕ),
      r' < n ∧ p' < μ i' r' ∧ label n μ i r p = label n μ i' r' p' :=
    ⟨i, r, p, hr, hp, rfl⟩
  classical
  simp only [weightNat, dif_pos hex]
  have hspec := hex.choose_spec.choose_spec.choose_spec
  obtain ⟨hi, hr', hp'⟩ := label_inj n μ hr hp hspec.1 hspec.2.1 hspec.2.2
  refine congrArg₂ (· + ·) ?_ hp'.symm
  have hfilt : Finset.univ.filter (· < hex.choose) = Finset.univ.filter (· < i) :=
    congrArg (fun x => Finset.univ.filter (· < x)) hi.symm
  rw [hfilt]
  apply Finset.sum_congr rfl
  intro l _
  exact congrArg (μ l) hr'.symm

lemma weightNat_adj (n : ℕ) {k : ℕ} (μ : Fin k → ℕ → ℕ) {a b : ℕ}
    (hadj : Adj n μ a b) : weightNat n μ b = weightNat n μ a + 1 := by
  rcases hadj with ⟨i, r, hr, p, _, hp1, rfl, rfl⟩ |
    ⟨i, j, r, hr, hij, hi0, hj0, hmid, rfl, rfl⟩
  · rw [weightNat_label n μ i hr (p := p + 1) hp1, weightNat_label n μ i hr (p := p) (by omega)]
    omega
  · rw [weightNat_label n μ i hr (by omega), weightNat_label n μ j hr hj0]
    have hsub : insert i (Finset.univ.filter (· < i)) ⊆ Finset.univ.filter (· < j) := by
      intro l hl
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      rcases hl with rfl | hl
      · exact hij
      · exact lt_trans hl hij
    have hsum :
        ∑ l ∈ insert i (Finset.univ.filter (· < i)), μ l r =
        ∑ l ∈ Finset.univ.filter (· < j), μ l r := by
      apply Finset.sum_subset hsub
      intro l hlj hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hlj
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
      exact hmid l (lt_of_le_of_ne (not_lt.mp hnot.2) (Ne.symm hnot.1)) hlj
    have hnotmem : i ∉ Finset.univ.filter (· < i) := by simp
    rw [Finset.sum_insert hnotmem] at hsum
    omega

noncomputable def weightFn (n : ℕ) {k : ℕ} (μ : Fin k → ℕ → ℕ) : Fin n → ℕ :=
  fun a => weightNat n μ a.val

lemma weightFn_adj (n : ℕ) {k : ℕ} (μ : Fin k → ℕ → ℕ) (a b : Fin n)
    (hadj : Adj n μ a.val b.val) : weightFn n μ b = weightFn n μ a + 1 :=
  weightNat_adj n μ hadj

noncomputable def scalePoly (u : ℂˣ) : ℂ[X] →+* ℂ[X] :=
  (Polynomial.aeval (C (u : ℂ) * X : ℂ[X])).toRingHom

lemma scalePoly_C (u : ℂˣ) (z : ℂ) : scalePoly u (C z) = C z := by
  simp [scalePoly]

lemma scalePoly_X (u : ℂˣ) : scalePoly u X = C (u : ℂ) * X := by
  simp [scalePoly]

lemma scalePoly_eq_comp (u : ℂˣ) (p : ℂ[X]) :
    scalePoly u p = p.comp (C (u : ℂ) * X) := by
  induction p using Polynomial.induction_on with
  | C z => simp [scalePoly_C]
  | add p q hp hq => simp [map_add, Polynomial.add_comp, hp, hq]
  | monomial n z h =>
      simp only [map_mul, map_pow, scalePoly_C, scalePoly_X,
        Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]

lemma scalePoly_eval (u : ℂˣ) (p : ℂ[X]) (z : ℂ) :
    (scalePoly u p).eval z = p.eval ((u : ℂ) * z) := by
  rw [scalePoly_eq_comp, Polynomial.eval_comp]
  simp

lemma scalePoly_inv_cancel (u : ℂˣ) (p : ℂ[X]) :
    scalePoly u (scalePoly u⁻¹ p) = p := by
  rw [scalePoly_eq_comp, scalePoly_eq_comp, Polynomial.comp_assoc]
  have hlin : (C ((u⁻¹ : ℂˣ) : ℂ) * X).comp (C (u : ℂ) * X) = X := by
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc, ← map_mul]
    simp
  rw [hlin, Polynomial.comp_X]

lemma scalePoly_inv_cancel' (u : ℂˣ) (p : ℂ[X]) :
    scalePoly u⁻¹ (scalePoly u p) = p := by
  simpa using scalePoly_inv_cancel u⁻¹ p

lemma scalePoly_ne_zero (u : ℂˣ) {p : ℂ[X]} (hp : p ≠ 0) : scalePoly u p ≠ 0 := by
  intro h
  apply hp
  have h1 := congrArg (scalePoly u⁻¹) h
  rw [scalePoly_inv_cancel', map_zero] at h1
  exact h1

noncomputable def rowFac {n : ℕ} (w : Fin n → ℕ) (u : ℂˣ) (r : Fin n) :
    MvPolynomial (Fin n × Fin n) ℂ[X] :=
  MvPolynomial.C (C ((u : ℂ) ^ w r))

noncomputable def colFac {n : ℕ} {h : Fin n → Fin n} {a : Fin n} (u : ℂˣ) :
    Fin (a.val + 1) ⊕ Fin ((h a).val + 1) → MvPolynomial (Fin n × Fin n) ℂ[X] :=
  Sum.elim (fun _ => MvPolynomial.C (C (u : ℂ))) (fun _ => 1)

noncomputable def phiHom {n : ℕ} (w : Fin n → ℕ) (u : ℂˣ) :
    MvPolynomial (Fin n × Fin n) ℂ[X] →+* MvPolynomial (Fin n × Fin n) ℂ[X] :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (scalePoly u))
    (fun e => rowFac w u e.1 * MvPolynomial.X e)

lemma phiHom_C {n : ℕ} (w : Fin n → ℕ) (u : ℂˣ) (q : ℂ[X]) :
    phiHom w u (MvPolynomial.C q) = MvPolynomial.C (scalePoly u q) := by
  simp [phiHom]

lemma phiHom_X {n : ℕ} (w : Fin n → ℕ) (u : ℂˣ) (e : Fin n × Fin n) :
    phiHom w u (MvPolynomial.X e) = rowFac w u e.1 * MvPolynomial.X e := by
  simp [phiHom]

lemma phiHom_inv_cancel {n : ℕ} (w : Fin n → ℕ) (u : ℂˣ)
    (f : MvPolynomial (Fin n × Fin n) ℂ[X]) :
    phiHom w u (phiHom w u⁻¹ f) = f := by
  induction f using MvPolynomial.induction_on with
  | C q => simp [phiHom_C, scalePoly_inv_cancel]
  | add f g hf hg => simp [map_add, hf, hg]
  | mul_X f e hf =>
      rw [map_mul, map_mul, hf, phiHom_X, map_mul, phiHom_X]
      unfold rowFac
      rw [phiHom_C, scalePoly_C]
      have h1 : MvPolynomial.C (C (((u⁻¹ : ℂˣ) : ℂ) ^ w e.1)) *
          MvPolynomial.C (C ((u : ℂ) ^ w e.1)) =
          (1 : MvPolynomial (Fin n × Fin n) ℂ[X]) := by
        rw [← map_mul, ← map_mul, ← mul_pow]
        simp
      calc
        f * (MvPolynomial.C (C (((u⁻¹ : ℂˣ) : ℂ) ^ w e.1)) *
            (MvPolynomial.C (C ((u : ℂ) ^ w e.1)) * MvPolynomial.X e))
            = f * ((MvPolynomial.C (C (((u⁻¹ : ℂˣ) : ℂ) ^ w e.1)) *
                MvPolynomial.C (C ((u : ℂ) ^ w e.1))) * MvPolynomial.X e) := by ring
        _ = f * MvPolynomial.X e := by rw [h1, one_mul]

lemma scalePoly_sheetLine {n k : ℕ} (μ : Fin k → ℕ → ℕ) (c : Fin k → ℂ)
    (w : Fin n → ℕ) (hw : ∀ a b : Fin n, Adj n μ a.val b.val → w b = w a + 1)
    (u : ℂˣ) (r t : Fin n) :
    scalePoly u (sheetLine n μ c r t) * C ((u : ℂ) ^ w t) =
    C ((u : ℂ) ^ w r) * C (u : ℂ) * sheetLine n μ c r t := by
  unfold sheetLine
  rw [map_add, map_mul, scalePoly_C, scalePoly_C, scalePoly_X, add_mul, mul_add]
  congr 1
  · by_cases hrt : r = t
    · subst hrt
      ring
    · have hss : ssMat n μ c r t = 0 := by
        unfold ssMat
        simp [hrt]
      simp [hss]
  · by_cases hadj : Adj n μ r.val t.val
    · have hwt : w t = w r + 1 := hw r t hadj
      rw [hwt, pow_succ, map_mul]
      ring
    · have hnil : nilMat n μ r t = 0 := by
        unfold nilMat
        simp [hadj]
      simp [hnil]

lemma phiHom_rankMat {n k : ℕ} (μ : Fin k → ℕ → ℕ) (c : Fin k → ℂ)
    (h : Fin n → Fin n) (w : Fin n → ℕ)
    (hw : ∀ a b : Fin n, Adj n μ a.val b.val → w b = w a + 1)
    (u : ℂˣ) (a : Fin n) (r : Fin n) (col : Fin (a.val + 1) ⊕ Fin ((h a).val + 1)) :
    phiHom w u (rankMat (sheetLine n μ c) h a r col) =
    rowFac w u r * rankMat (sheetLine n μ c) h a r col * colFac u col := by
  cases col with
  | inl j =>
      simp only [rankMat, colFac, Sum.elim_inl, Matrix.mul_apply, Matrix.map_apply, genMat]
      rw [map_sum, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      rw [map_mul, phiHom_C, phiHom_X]
      unfold rowFac
      rw [← mul_assoc, ← map_mul, scalePoly_sheetLine μ c w hw u r t]
      simp only [map_mul]
      ring
  | inr j =>
      simp [rankMat, colFac, genMat, phiHom_X]

lemma phiHom_det_submatrix {n k : ℕ} (μ : Fin k → ℕ → ℕ) (c : Fin k → ℂ)
    (h : Fin n → Fin n) (w : Fin n → ℕ)
    (hw : ∀ a b : Fin n, Adj n μ a.val b.val → w b = w a + 1)
    (u : ℂˣ) (a : Fin n)
    (f : Fin ((h a).val + 2) → Fin n)
    (g : Fin ((h a).val + 2) → Fin (a.val + 1) ⊕ Fin ((h a).val + 1)) :
    phiHom w u (((rankMat (sheetLine n μ c) h a).submatrix f g).det) =
    (∏ i, rowFac w u (f i)) * ((rankMat (sheetLine n μ c) h a).submatrix f g).det *
      (∏ j, colFac u (g j)) := by
  rw [RingHom.map_det]
  have hmat :
      (phiHom w u).mapMatrix ((rankMat (sheetLine n μ c) h a).submatrix f g) =
      Matrix.diagonal (fun i => rowFac w u (f i)) *
        ((rankMat (sheetLine n μ c) h a).submatrix f g) *
        Matrix.diagonal (fun j => colFac u (g j)) := by
    ext i j
    simp [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.submatrix_apply,
      phiHom_rankMat μ c h w hw u a]
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]

lemma phiHom_mem_hessIdeal {n k : ℕ} (μ : Fin k → ℕ → ℕ) (c : Fin k → ℂ)
    (h : Fin n → Fin n) (w : Fin n → ℕ)
    (hw : ∀ a b : Fin n, Adj n μ a.val b.val → w b = w a + 1)
    (u : ℂˣ) {x : MvPolynomial (Fin n × Fin n) ℂ[X]}
    (hx : x ∈ hessIdeal (sheetLine n μ c) h) :
    phiHom w u x ∈ hessIdeal (sheetLine n μ c) h := by
  change x ∈ Ideal.comap (phiHom w u) (hessIdeal (sheetLine n μ c) h)
  revert x hx
  change hessIdeal (sheetLine n μ c) h ≤ Ideal.comap (phiHom w u) (hessIdeal (sheetLine n μ c) h)
  unfold hessIdeal
  refine iSup_le fun a => Ideal.span_le.mpr ?_
  rintro m ⟨f, g, rfl⟩
  change phiHom w u (((rankMat (sheetLine n μ c) h a).submatrix f g).det) ∈
    hessIdeal (sheetLine n μ c) h
  rw [phiHom_det_submatrix μ c h w hw u a f g]
  have hmem : ((rankMat (sheetLine n μ c) h a).submatrix f g).det ∈
      hessIdeal (sheetLine n μ c) h :=
    Ideal.mem_iSup_of_mem a (Ideal.subset_span ⟨f, g, rfl⟩)
  rw [mul_right_comm]
  exact Ideal.mul_mem_left _ _ hmem

lemma phiHom_det_genMat {n : ℕ} (w : Fin n → ℕ) (u : ℂˣ) :
    phiHom w u (genMat n).det = (∏ r : Fin n, rowFac w u r) * (genMat n).det := by
  rw [RingHom.map_det]
  have hmat : (phiHom w u).mapMatrix (genMat n) = Matrix.diagonal (rowFac w u) * genMat n := by
    ext r s
    simp [Matrix.diagonal_mul, genMat, phiHom_X]
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal]

lemma prod_rowFac_inv_mul {n : ℕ} (w : Fin n → ℕ) (u : ℂˣ) :
    (∏ r : Fin n, rowFac w u⁻¹ r) * (∏ r : Fin n, rowFac w u r) = 1 := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro r _
  unfold rowFac
  rw [← map_mul, ← map_mul, ← mul_pow]
  simp

lemma phiHom_mem_saturation {n k : ℕ} (μ : Fin k → ℕ → ℕ) (c : Fin k → ℂ)
    (h : Fin n → Fin n) (w : Fin n → ℕ)
    (hw : ∀ a b : Fin n, Adj n μ a.val b.val → w b = w a + 1)
    (u : ℂˣ) {f : MvPolynomial (Fin n × Fin n) ℂ[X]}
    (hf : f ∈ saturation (hessIdeal (sheetLine n μ c) h)) :
    phiHom w u f ∈ saturation (hessIdeal (sheetLine n μ c) h) := by
  obtain ⟨m, hm⟩ := (OMA.R_arxiv_2501_02639_R2.sat_iff _ _).mp hf
  refine (OMA.R_arxiv_2501_02639_R2.sat_iff _ _).mpr ⟨m, ?_⟩
  have h1 := phiHom_mem_hessIdeal μ c h w hw u hm
  rw [map_mul, map_pow, phiHom_det_genMat, mul_pow, mul_assoc] at h1
  have h2 := Ideal.mul_mem_left _ ((∏ r : Fin n, rowFac w u⁻¹ r) ^ m) h1
  rwa [← mul_assoc, ← mul_pow, prod_rowFac_inv_mul, one_pow, one_mul] at h2

def torsionIdeal {n : ℕ} (S : Ideal (MvPolynomial (Fin n × Fin n) ℂ[X])) :
    Ideal (MvPolynomial (Fin n × Fin n) ℂ[X]) where
  carrier := {f | ∃ q : ℂ[X], q ≠ 0 ∧ MvPolynomial.C q * f ∈ S}
  add_mem' := by
    rintro f g ⟨q₁, hq₁, hf⟩ ⟨q₂, hq₂, hg⟩
    refine ⟨q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
    have heq : MvPolynomial.C (q₁ * q₂) * (f + g) =
        MvPolynomial.C q₂ * (MvPolynomial.C q₁ * f) +
        MvPolynomial.C q₁ * (MvPolynomial.C q₂ * g) := by
      rw [map_mul]
      ring
    rw [heq]
    exact S.add_mem (S.mul_mem_left _ hf) (S.mul_mem_left _ hg)
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  smul_mem' := by
    rintro r f ⟨q, hq, hf⟩
    refine ⟨q, hq, ?_⟩
    change MvPolynomial.C q * (r * f) ∈ S
    rw [mul_left_comm]
    exact S.mul_mem_left r hf

lemma exists_uniform_annihilator {n : ℕ} (S : Ideal (MvPolynomial (Fin n × Fin n) ℂ[X])) :
    ∃ Q : ℂ[X], Q ≠ 0 ∧ ∀ f ∈ torsionIdeal S, MvPolynomial.C Q * f ∈ S := by
  classical
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (torsionIdeal S)
  let qOf : MvPolynomial (Fin n × Fin n) ℂ[X] → ℂ[X] := fun g =>
    if h : g ∈ torsionIdeal S then h.choose else 1
  have hqOf_ne : ∀ g, qOf g ≠ 0 := by
    intro g
    dsimp [qOf]
    split_ifs with hg
    · exact hg.choose_spec.1
    · exact one_ne_zero
  have hqOf_mem : ∀ g, g ∈ torsionIdeal S → MvPolynomial.C (qOf g) * g ∈ S := by
    intro g hg
    dsimp [qOf]
    rw [dif_pos hg]
    exact hg.choose_spec.2
  let Q : ℂ[X] := ∏ g ∈ s, qOf g
  have hQne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun g _ => hqOf_ne g
  refine ⟨Q, hQne, ?_⟩
  intro f hf
  rw [← hs] at hf
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · intro g hg
    have hgt : g ∈ torsionIdeal S := by
      rw [← hs]
      exact Submodule.subset_span hg
    obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem qOf hg
    change MvPolynomial.C (∏ x ∈ s, qOf x) * g ∈ S
    rw [hr, map_mul, mul_comm (MvPolynomial.C (qOf g)), mul_assoc]
    exact S.mul_mem_left _ (hqOf_mem g hgt)
  · simp
  · intro x y _ _ hx hy
    rw [mul_add]
    exact S.add_mem hx hy
  · intro r x _ hx
    change MvPolynomial.C Q * (r * x) ∈ S
    rw [mul_left_comm]
    exact S.mul_mem_left r hx

lemma factor_X_pow_aux : ∀ (d : ℕ) (Q : ℂ[X]), Q.natDegree ≤ d → Q ≠ 0 →
    ∃ (a : ℕ) (P : ℂ[X]), Q = X ^ a * P ∧ P.eval 0 ≠ 0 := by
  intro d
  induction d with
  | zero =>
      intro Q hd hQ
      refine ⟨0, Q, by simp, ?_⟩
      intro h0
      have hQ0 : Q = C (Q.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)
      have hc0 : Q.coeff 0 = 0 := by
        rw [hQ0, Polynomial.eval_C] at h0
        exact h0
      exact hQ (by rw [hQ0, hc0, map_zero])
  | succ d ih =>
      intro Q hd hQ
      by_cases h0 : Q.eval 0 = 0
      · have hdvd : X ∣ Q := by
          simpa using Polynomial.dvd_iff_isRoot.mpr h0
        obtain ⟨Q', rfl⟩ := hdvd
        have hQ' : Q' ≠ 0 := right_ne_zero_of_mul hQ
        have hdeg : Q'.natDegree ≤ d := by
          have := Polynomial.natDegree_X_mul hQ'
          omega
        obtain ⟨a, P, rfl, hP⟩ := ih Q' hdeg hQ'
        exact ⟨a + 1, P, by ring, hP⟩
      · exact ⟨0, Q, by simp, h0⟩

lemma factor_X_pow (Q : ℂ[X]) (hQ : Q ≠ 0) :
    ∃ (a : ℕ) (P : ℂ[X]), Q = X ^ a * P ∧ P.eval 0 ≠ 0 :=
  factor_X_pow_aux Q.natDegree Q le_rfl hQ

lemma exists_unit_no_common_root (P : ℂ[X]) (hP0 : P.eval 0 ≠ 0) :
    ∃ u : ℂˣ, ∀ z : ℂ, ¬(P.eval z = 0 ∧ (scalePoly u P).eval z = 0) := by
  classical
  have hPne : P ≠ 0 := fun h => hP0 (by simp [h])
  let S : Finset ℂ := P.roots.toFinset
  let Rval : ℝ := 1 + ∑ r ∈ S, ∑ s ∈ S, ‖s‖ / ‖r‖
  have hsum_nonneg : 0 ≤ ∑ r ∈ S, ∑ s ∈ S, ‖s‖ / ‖r‖ :=
    Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ =>
      div_nonneg (norm_nonneg s) (norm_nonneg r)
  have hRpos : 0 < Rval := by
    dsimp [Rval]
    linarith
  have hRne : (Rval : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hRpos)
  refine ⟨Units.mk0 (Rval : ℂ) hRne, ?_⟩
  intro z ⟨hz, huz⟩
  rw [scalePoly_eval] at huz
  change P.eval ((Rval : ℂ) * z) = 0 at huz
  have hz_mem : z ∈ S := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPne).mpr hz)
  have huz_mem : (Rval : ℂ) * z ∈ S :=
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPne).mpr huz)
  have hz_ne : z ≠ 0 := fun h => hP0 (by rwa [h] at hz)
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  have hquot : ‖(Rval : ℂ) * z‖ / ‖z‖ = Rval := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hRpos),
      mul_div_cancel_right₀ _ (ne_of_gt hnorm_pos)]
  have hle1 : ‖(Rval : ℂ) * z‖ / ‖z‖ ≤ ∑ s ∈ S, ‖s‖ / ‖z‖ :=
    Finset.single_le_sum (fun s _ => div_nonneg (norm_nonneg s) (norm_nonneg z)) huz_mem
  have hle2 : ∑ s ∈ S, ‖s‖ / ‖z‖ ≤ ∑ r ∈ S, ∑ s ∈ S, ‖s‖ / ‖r‖ :=
    Finset.single_le_sum
      (fun r _ => Finset.sum_nonneg fun s _ => div_nonneg (norm_nonneg s) (norm_nonneg r))
      hz_mem
  dsimp [Rval] at hquot
  linarith

lemma exists_bezout_of_no_common_root (P₁ P₂ : ℂ[X]) (hP₁ : P₁ ≠ 0)
    (h : ∀ z : ℂ, ¬(P₁.eval z = 0 ∧ P₂.eval z = 0)) :
    ∃ a b : ℂ[X], a * P₁ + b * P₂ = 1 := by
  let g := EuclideanDomain.gcd P₁ P₂
  have hg1 : g ∣ P₁ := EuclideanDomain.gcd_dvd_left P₁ P₂
  have hg2 : g ∣ P₂ := EuclideanDomain.gcd_dvd_right P₁ P₂
  have hg_ne : g ≠ 0 := fun h0 => hP₁ (zero_dvd_iff.mp (h0 ▸ hg1))
  have hdeg0 : g.degree = 0 := by
    by_contra hdeg
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root g hdeg
    have hz' : g.eval z = 0 := Polynomial.IsRoot.def.mp hz
    have h1 : P₁.eval z = 0 := by
      obtain ⟨k, hk⟩ := hg1
      rw [hk, Polynomial.eval_mul, hz', zero_mul]
    have h2 : P₂.eval z = 0 := by
      obtain ⟨k, hk⟩ := hg2
      rw [hk, Polynomial.eval_mul, hz', zero_mul]
    exact h z ⟨h1, h2⟩
  have hnat : g.natDegree = 0 :=
    Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq hdeg0)
  have hgC : g = C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hnat
  have hc0 : g.coeff 0 ≠ 0 := fun hc => hg_ne (by rw [hgC, hc, map_zero])
  have hinv : C (g.coeff 0)⁻¹ * g = 1 := by
    calc
      C (g.coeff 0)⁻¹ * g = C (g.coeff 0)⁻¹ * C (g.coeff 0) := by
        exact congrArg (C (g.coeff 0)⁻¹ * ·) hgC
      _ = C ((g.coeff 0)⁻¹ * g.coeff 0) := (map_mul C _ _).symm
      _ = 1 := by rw [inv_mul_cancel₀ hc0, map_one]
  refine ⟨C (g.coeff 0)⁻¹ * EuclideanDomain.gcdA P₁ P₂,
    C (g.coeff 0)⁻¹ * EuclideanDomain.gcdB P₁ P₂, ?_⟩
  have hab : g = P₁ * EuclideanDomain.gcdA P₁ P₂ + P₂ * EuclideanDomain.gcdB P₁ P₂ :=
    EuclideanDomain.gcd_eq_gcd_ab P₁ P₂
  calc
    C (g.coeff 0)⁻¹ * EuclideanDomain.gcdA P₁ P₂ * P₁ +
        C (g.coeff 0)⁻¹ * EuclideanDomain.gcdB P₁ P₂ * P₂
        = C (g.coeff 0)⁻¹ * (P₁ * EuclideanDomain.gcdA P₁ P₂ +
            P₂ * EuclideanDomain.gcdB P₁ P₂) := by ring
    _ = C (g.coeff 0)⁻¹ * g := by rw [← hab]
    _ = 1 := hinv

end Arxiv250102639R2H1

open OMA.S_arxiv_2501_02639 Polynomial Arxiv250102639R2H1

theorem OMA.solution : OMA.R_arxiv_2501_02639_R2.H1 := by
  intro n k c μ _ h _
  let I := hessIdeal (sheetLine n μ c) h
  let S := saturation I
  let w := weightFn n μ
  have hw : ∀ a b : Fin n, Adj n μ a.val b.val → w b = w a + 1 := weightFn_adj n μ
  obtain ⟨Q, hQne, hQmem⟩ := exists_uniform_annihilator S
  obtain ⟨a, P, hQP, hP0⟩ := factor_X_pow Q hQne
  have hPne : P ≠ 0 := fun h0 => hP0 (by simp [h0])
  obtain ⟨u, hu⟩ := exists_unit_no_common_root P hP0
  obtain ⟨b₁, b₂, hb⟩ := exists_bezout_of_no_common_root P (scalePoly u P) hPne hu
  refine ⟨a, ?_⟩
  intro q hq f hf
  have hfJ : f ∈ torsionIdeal S := ⟨q, hq, hf⟩
  have hf1 : MvPolynomial.C Q * f ∈ S := hQmem f hfJ
  have hfuJ : phiHom w u⁻¹ f ∈ torsionIdeal S := by
    refine ⟨scalePoly u⁻¹ q, scalePoly_ne_zero u⁻¹ hq, ?_⟩
    have hsat := phiHom_mem_saturation μ c h w hw u⁻¹ hf
    rwa [map_mul, phiHom_C] at hsat
  have hf2 : MvPolynomial.C (scalePoly u Q) * f ∈ S := by
    have hsat := phiHom_mem_saturation μ c h w hw u (hQmem _ hfuJ)
    rwa [map_mul, phiHom_C, phiHom_inv_cancel] at hsat
  have hscaleQ : scalePoly u Q = C ((u : ℂ) ^ a) * X ^ a * scalePoly u P := by
    rw [hQP, map_mul, map_pow, scalePoly_X, mul_pow, ← map_pow]
  have hXpow : b₁ * Q + b₂ * C (((u⁻¹ : ℂˣ) : ℂ) ^ a) * scalePoly u Q = X ^ a := by
    rw [hscaleQ, hQP]
    have hunit : C (((u⁻¹ : ℂˣ) : ℂ) ^ a) * C ((u : ℂ) ^ a) = (1 : ℂ[X]) := by
      rw [← map_mul, ← mul_pow]
      simp
    calc
      b₁ * (X ^ a * P) + b₂ * C (((u⁻¹ : ℂˣ) : ℂ) ^ a) * (C ((u : ℂ) ^ a) * X ^ a * scalePoly u P)
          = b₁ * P * X ^ a +
              b₂ * (C (((u⁻¹ : ℂˣ) : ℂ) ^ a) * C ((u : ℂ) ^ a)) * scalePoly u P * X ^ a := by ring
      _ = (b₁ * P + b₂ * scalePoly u P) * X ^ a := by rw [hunit]; ring
      _ = 1 * X ^ a := by rw [hb]
      _ = X ^ a := one_mul _
  have hcomb :
      MvPolynomial.C (X ^ a) * f =
      MvPolynomial.C b₁ * (MvPolynomial.C Q * f) +
        MvPolynomial.C (b₂ * C (((u⁻¹ : ℂˣ) : ℂ) ^ a)) *
          (MvPolynomial.C (scalePoly u Q) * f) := by
    rw [← hXpow, map_add, map_mul, map_mul]
    ring
  rw [hcomb]
  exact S.add_mem (S.mul_mem_left _ hf1) (S.mul_mem_left _ hf2)
