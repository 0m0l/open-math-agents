import OMAReductions.R_arxiv_2501_02639_R2

-- Step arxiv-2501.02639.R2.H2: hypothesis H2 of reduction arxiv-2501.02639.R2
-- Credit: @chenyangsu

namespace OMA.H2Proof

open OMA.S_arxiv_2501_02639 OMA.R_arxiv_2501_02639_R2 Polynomial Finset

lemma sum_Ioo_add_lt_blockSize (n : ℕ) {k : ℕ} (μ : Fin k → ℕ → ℕ) (i : Fin k)
    {r p : ℕ} (hr : r < n) (hp : p < μ i r) :
    (∑ s ∈ Finset.Ioo r n, μ i s) + p < blockSize n μ i := by
  have hsub : insert r (Finset.Ioo r n) ⊆ Finset.range n := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_Ioo, Finset.mem_range] at hx ⊢
    omega
  have hnot : r ∉ Finset.Ioo r n := by simp
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := μ i) hsub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_insert hnot] at hle
  unfold blockSize
  omega

lemma offset_add_blockSize_le (n : ℕ) {k : ℕ} (μ : Fin k → ℕ → ℕ) {i j : Fin k} (hij : i < j) :
    offset n μ i + blockSize n μ i ≤ offset n μ j := by
  have hsub : insert i (Finset.univ.filter (· < i)) ⊆ Finset.univ.filter (· < j) := by
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    rcases hl with rfl | hlt
    · exact hij
    · exact lt_trans hlt hij
  have hnot : i ∉ Finset.univ.filter (· < i) := by simp
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := blockSize n μ) hsub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_insert hnot] at hle
  unfold offset
  omega

lemma label_injective (n : ℕ) {k : ℕ} (μ : Fin k → ℕ → ℕ)
    {i₁ i₂ : Fin k} {r₁ r₂ p₁ p₂ : ℕ}
    (hr₁ : r₁ < n) (hp₁ : p₁ < μ i₁ r₁) (hr₂ : r₂ < n) (hp₂ : p₂ < μ i₂ r₂)
    (heq : label n μ i₁ r₁ p₁ = label n μ i₂ r₂ p₂) :
    i₁ = i₂ ∧ r₁ = r₂ ∧ p₁ = p₂ := by
  have hi : i₁ = i₂ := by
    rcases lt_trichotomy i₁ i₂ with hlt | he | hgt
    · have h1 := sum_Ioo_add_lt_blockSize n μ i₁ hr₁ hp₁
      have h2 := offset_add_blockSize_le n μ hlt
      unfold label at heq
      omega
    · exact he
    · have h1 := sum_Ioo_add_lt_blockSize n μ i₂ hr₂ hp₂
      have h2 := offset_add_blockSize_le n μ hgt
      unfold label at heq
      omega
  subst hi
  unfold label at heq
  have hsum_eq : (∑ s ∈ Finset.Ioo r₁ n, μ i₁ s) + p₁ = (∑ s ∈ Finset.Ioo r₂ n, μ i₁ s) + p₂ := by
    omega
  have hr : r₁ = r₂ := by
    rcases lt_trichotomy r₁ r₂ with hlt | he | hgt
    · have hsub : insert r₂ (Finset.Ioo r₂ n) ⊆ Finset.Ioo r₁ n := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_Ioo] at hx ⊢
        omega
      have hnot : r₂ ∉ Finset.Ioo r₂ n := by simp
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := μ i₁) hsub (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_insert hnot] at hle
      omega
    · exact he
    · have hsub : insert r₁ (Finset.Ioo r₁ n) ⊆ Finset.Ioo r₂ n := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_Ioo] at hx ⊢
        omega
      have hnot : r₁ ∉ Finset.Ioo r₁ n := by simp
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := μ i₁) hsub (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_insert hnot] at hle
      omega
  subst hr
  exact ⟨rfl, rfl, by omega⟩

def colPos {k : ℕ} (μ : Fin k → ℕ → ℕ) (i : Fin k) (r p : ℕ) : ℕ :=
  (∑ l ∈ Finset.univ.filter (· < i), μ l r) + p

open Classical in
noncomputable def weightFn (n : ℕ) {k : ℕ} (μ : Fin k → ℕ → ℕ) (a : Fin n) : ℕ :=
  if h : ∃ t : Fin k × ℕ × ℕ, t.2.1 < n ∧ t.2.2 < μ t.1 t.2.1 ∧ a.val = label n μ t.1 t.2.1 t.2.2
  then colPos μ h.choose.1 h.choose.2.1 h.choose.2.2
  else 0

open Classical in
lemma weightFn_label (n : ℕ) {k : ℕ} (μ : Fin k → ℕ → ℕ) (a : Fin n)
    (i : Fin k) (r p : ℕ) (hr : r < n) (hp : p < μ i r) (ha : a.val = label n μ i r p) :
    weightFn n μ a = colPos μ i r p := by
  have hex : ∃ t : Fin k × ℕ × ℕ,
      t.2.1 < n ∧ t.2.2 < μ t.1 t.2.1 ∧ a.val = label n μ t.1 t.2.1 t.2.2 :=
    ⟨(i, r, p), hr, hp, ha⟩
  simp only [weightFn, dif_pos hex]
  obtain ⟨hi, hr', hp'⟩ := label_injective n μ
    hex.choose_spec.1 hex.choose_spec.2.1 hr hp (hex.choose_spec.2.2.symm.trans ha)
  rw [hi, hr', hp']

lemma weightFn_adj (n : ℕ) {k : ℕ} (μ : Fin k → ℕ → ℕ) (a b : Fin n)
    (hadj : Adj n μ a.val b.val) : weightFn n μ b = weightFn n μ a + 1 := by
  rcases hadj with ⟨i, r, hr, p, _, hp1, ha, hb⟩ | ⟨i, j, r, hr, hij, hμi, hμj, hmid, ha, hb⟩
  · rw [weightFn_label n μ a i r p hr (by omega) ha,
        weightFn_label n μ b i r (p + 1) hr hp1 hb]
    unfold colPos
    omega
  · rw [weightFn_label n μ a i r (μ i r - 1) hr (by omega) ha,
        weightFn_label n μ b j r 0 hr hμj hb]
    have hsub : insert i (Finset.univ.filter (· < i)) ⊆ Finset.univ.filter (· < j) := by
      intro l hl
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      rcases hl with rfl | hlt
      · exact hij
      · exact lt_trans hlt hij
    have hsum : ∑ l ∈ insert i (Finset.univ.filter (· < i)), μ l r =
        ∑ l ∈ Finset.univ.filter (· < j), μ l r := by
      refine Finset.sum_subset hsub fun l hlj hnot => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_or, not_lt]
        at hlj hnot
      exact hmid l (lt_of_le_of_ne hnot.2 (Ne.symm hnot.1)) hlj
    rw [Finset.sum_insert (by simp)] at hsum
    unfold colPos
    omega

noncomputable def polyScale (t : ℂ) : ℂ[X] →+* ℂ[X] :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.C t * Polynomial.X)

lemma polyScale_C (t a : ℂ) : polyScale t (Polynomial.C a) = Polynomial.C a := by
  simp [polyScale]

lemma polyScale_X (t : ℂ) : polyScale t Polynomial.X = Polynomial.C t * Polynomial.X := by
  simp [polyScale]

noncomputable def mvScale {n : ℕ} (w : Fin n → ℕ) (t : ℂ) :
    MvPolynomial (Fin n × Fin n) ℂ[X] →+* MvPolynomial (Fin n × Fin n) ℂ[X] :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (polyScale t))
    (fun e => MvPolynomial.C (Polynomial.C (t ^ w e.1)) * MvPolynomial.X e)

lemma mvScale_C {n : ℕ} (w : Fin n → ℕ) (t : ℂ) (q : ℂ[X]) :
    mvScale w t (MvPolynomial.C q) = MvPolynomial.C (polyScale t q) := by
  simp [mvScale]

lemma mvScale_X {n : ℕ} (w : Fin n → ℕ) (t : ℂ) (e : Fin n × Fin n) :
    mvScale w t (MvPolynomial.X e) = MvPolynomial.C (Polynomial.C (t ^ w e.1)) * MvPolynomial.X e := by
  simp [mvScale]

lemma mvScale_C_X {n : ℕ} (w : Fin n → ℕ) (t : ℂ) :
    mvScale w t (MvPolynomial.C Polynomial.X) =
      MvPolynomial.C (Polynomial.C t) * MvPolynomial.C Polynomial.X := by
  rw [mvScale_C, polyScale_X, map_mul]

lemma sheetLine_scale_entry {n k : ℕ} (c : Fin k → ℂ) (μ : Fin k → ℕ → ℕ)
    (w : Fin n → ℕ) (hw : ∀ a b : Fin n, Adj n μ a.val b.val → w b = w a + 1)
    (t : ℂ) (r s : Fin n) :
    polyScale t (sheetLine n μ c r s) * Polynomial.C (t ^ w s) =
      Polynomial.C (t ^ w r * t) * sheetLine n μ c r s := by
  unfold sheetLine
  rw [map_add, map_mul, polyScale_C, polyScale_X, polyScale_C, add_mul, mul_add]
  have h1 : Polynomial.C (ssMat n μ c r s) * (Polynomial.C t * Polynomial.X) *
      Polynomial.C (t ^ w s) =
      Polynomial.C (t ^ w r * t) * (Polynomial.C (ssMat n μ c r s) * Polynomial.X) := by
    by_cases hrs : r = s
    · subst hrs
      rw [map_mul]
      ring
    · have hzero : ssMat n μ c r s = 0 := by
        unfold ssMat
        exact Matrix.diagonal_apply_ne _ hrs
      simp [hzero]
  have h2 : Polynomial.C (nilMat n μ r s) * Polynomial.C (t ^ w s) =
      Polynomial.C (t ^ w r * t) * Polynomial.C (nilMat n μ r s) := by
    unfold nilMat
    by_cases hadj : Adj n μ r.val s.val
    · rw [if_pos hadj, hw r s hadj, pow_succ]
      simp
    · rw [if_neg hadj]
      simp
  rw [h1, h2]

lemma mvScale_rankMat_entry {n k : ℕ} (c : Fin k → ℂ) (μ : Fin k → ℕ → ℕ)
    (h : Fin n → Fin n) (w : Fin n → ℕ)
    (hw : ∀ a b : Fin n, Adj n μ a.val b.val → w b = w a + 1)
    (t : ℂ) (a r : Fin n) (col : Fin (a.val + 1) ⊕ Fin ((h a).val + 1)) :
    mvScale w t (rankMat (sheetLine n μ c) h a r col) =
      MvPolynomial.C (Polynomial.C (t ^ w r)) *
        rankMat (sheetLine n μ c) h a r col *
        (match col with | Sum.inl _ => MvPolynomial.C (Polynomial.C t) | Sum.inr _ => 1) := by
  cases col with
  | inl j =>
    simp only [rankMat, Matrix.mul_apply, Matrix.map_apply, genMat]
    rw [map_sum]
    have hterm : ∀ s : Fin n,
        mvScale w t (MvPolynomial.C (sheetLine n μ c r s) *
          MvPolynomial.X (s, Fin.castLE (Nat.succ_le_of_lt a.isLt) j)) =
        MvPolynomial.C (Polynomial.C (t ^ w r)) *
          (MvPolynomial.C (sheetLine n μ c r s) *
            MvPolynomial.X (s, Fin.castLE (Nat.succ_le_of_lt a.isLt) j)) *
          MvPolynomial.C (Polynomial.C t) := by
      intro s
      rw [map_mul, mvScale_C, mvScale_X]
      calc
        MvPolynomial.C (polyScale t (sheetLine n μ c r s)) *
            (MvPolynomial.C (Polynomial.C (t ^ w s)) *
              MvPolynomial.X (s, Fin.castLE (Nat.succ_le_of_lt a.isLt) j))
          = MvPolynomial.C (polyScale t (sheetLine n μ c r s) * Polynomial.C (t ^ w s)) *
              MvPolynomial.X (s, Fin.castLE (Nat.succ_le_of_lt a.isLt) j) := by
            rw [map_mul, mul_assoc]
        _ = MvPolynomial.C (Polynomial.C (t ^ w r * t) * sheetLine n μ c r s) *
              MvPolynomial.X (s, Fin.castLE (Nat.succ_le_of_lt a.isLt) j) := by
            rw [sheetLine_scale_entry c μ w hw t r s]
        _ = MvPolynomial.C (Polynomial.C (t ^ w r)) *
              (MvPolynomial.C (sheetLine n μ c r s) *
                MvPolynomial.X (s, Fin.castLE (Nat.succ_le_of_lt a.isLt) j)) *
              MvPolynomial.C (Polynomial.C t) := by
            rw [map_mul, map_mul, map_mul]
            ring
    simp_rw [hterm]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  | inr j =>
    simp only [rankMat, genMat, mvScale_X, mul_one]

lemma mvScale_mem_hessIdeal {n k : ℕ} (c : Fin k → ℂ) (μ : Fin k → ℕ → ℕ)
    (h : Fin n → Fin n) (w : Fin n → ℕ)
    (hw : ∀ a b : Fin n, Adj n μ a.val b.val → w b = w a + 1)
    (t : ℂ) :
    ∀ p ∈ hessIdeal (sheetLine n μ c) h, mvScale w t p ∈ hessIdeal (sheetLine n μ c) h := by
  have hle : hessIdeal (sheetLine n μ c) h ≤
      Ideal.comap (mvScale w t) (hessIdeal (sheetLine n μ c) h) := by
    unfold hessIdeal
    refine iSup_le fun a => Ideal.span_le.mpr ?_
    rintro m ⟨f, g, rfl⟩
    show mvScale w t ((rankMat (sheetLine n μ c) h a).submatrix f g).det ∈
      hessIdeal (sheetLine n μ c) h
    let M := (rankMat (sheetLine n μ c) h a).submatrix f g
    let rowS : Fin ((h a).val + 2) → MvPolynomial (Fin n × Fin n) ℂ[X] :=
      fun u => MvPolynomial.C (Polynomial.C (t ^ w (f u)))
    let colS : Fin ((h a).val + 2) → MvPolynomial (Fin n × Fin n) ℂ[X] :=
      fun v => match g v with | Sum.inl _ => MvPolynomial.C (Polynomial.C t) | Sum.inr _ => 1
    have hmap : M.map (mvScale w t) = Matrix.diagonal rowS * M * Matrix.diagonal colS := by
      refine Matrix.ext fun u v => ?_
      simp only [Matrix.map_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, M,
        Matrix.submatrix_apply, rowS, colS]
      exact mvScale_rankMat_entry c μ h w hw t a (f u) (g v)
    have hdet : mvScale w t M.det =
        ((Matrix.diagonal rowS).det * (Matrix.diagonal colS).det) * M.det := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hmap, Matrix.det_mul, Matrix.det_mul]
      ring
    rw [hdet]
    have hm : M.det ∈ hessIdeal (sheetLine n μ c) h := by
      unfold hessIdeal
      exact le_iSup (fun a' : Fin n => Ideal.span
        {m | ∃ (f' : Fin ((h a').val + 2) → Fin n)
          (g' : Fin ((h a').val + 2) → Fin (a'.val + 1) ⊕ Fin ((h a').val + 1)),
          m = ((rankMat (sheetLine n μ c) h a').submatrix f' g').det}) a
        (Ideal.subset_span ⟨f, g, rfl⟩)
    exact (hessIdeal (sheetLine n μ c) h).mul_mem_left _ hm
  intro p hp
  exact hle hp

lemma mvScale_det_genMat {n : ℕ} (w : Fin n → ℕ) (t : ℂ) :
    mvScale w t (genMat n).det =
      MvPolynomial.C (Polynomial.C (∏ r : Fin n, t ^ w r)) * (genMat n).det := by
  let D : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℂ[X]) :=
    Matrix.diagonal fun r => MvPolynomial.C (Polynomial.C (t ^ w r))
  have hmap : (genMat n).map (mvScale w t) = D * genMat n := by
    ext r s
    simp [D, genMat, Matrix.diagonal_mul, mvScale_X]
  rw [RingHom.map_det, RingHom.mapMatrix_apply, hmap, Matrix.det_mul]
  congr 1
  simp only [D, Matrix.det_diagonal, ← map_prod]

lemma mvScale_mem_saturation {n k : ℕ} (c : Fin k → ℂ) (μ : Fin k → ℕ → ℕ)
    (h : Fin n → Fin n) (w : Fin n → ℕ)
    (hw : ∀ a b : Fin n, Adj n μ a.val b.val → w b = w a + 1)
    (t : ℂ) (ht : t ≠ 0) :
    ∀ p ∈ saturation (hessIdeal (sheetLine n μ c) h),
      mvScale w t p ∈ saturation (hessIdeal (sheetLine n μ c) h) := by
  intro p hp
  obtain ⟨m, hm⟩ := (sat_iff _ _).mp hp
  refine (sat_iff _ _).mpr ⟨m, ?_⟩
  have hscaled := mvScale_mem_hessIdeal c μ h w hw t _ hm
  rw [map_mul, map_pow, mvScale_det_genMat, mul_pow, ← map_pow, ← map_pow, mul_assoc] at hscaled
  set u : ℂ := (∏ r : Fin n, t ^ w r) ^ m
  have hu : u ≠ 0 := pow_ne_zero m (Finset.prod_ne_zero_iff.mpr fun r _ => pow_ne_zero (w r) ht)
  have hmul := (hessIdeal (sheetLine n μ c) h).mul_mem_left (MvPolynomial.C (Polynomial.C u⁻¹)) hscaled
  rw [← mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel₀ hu, map_one, map_one, one_mul] at hmul
  exact hmul

def monWeight {n : ℕ} (w : Fin n → ℕ) (α : (Fin n × Fin n) →₀ ℕ) : ℕ :=
  α.sum fun e m => w e.1 * m

lemma scale_monomial {n : ℕ} (w : Fin n → ℕ) (α : (Fin n × Fin n) →₀ ℕ) (a : ℂ) :
    let wt := fun i : ℕ => (MvPolynomial.C ((2 : ℂ) ^ i) : MvPolynomial (Fin n × Fin n) ℂ)
    let scale := MvPolynomial.eval₂Hom (MvPolynomial.C : ℂ →+* MvPolynomial (Fin n × Fin n) ℂ)
      (fun e : Fin n × Fin n => wt (w e.1) * MvPolynomial.X e)
    scale (MvPolynomial.monomial α a) = wt (monWeight w α) * MvPolynomial.monomial α a := by
  intro wt scale
  rw [MvPolynomial.eval₂Hom_monomial, MvPolynomial.monomial_eq]
  simp_rw [mul_pow]
  rw [Finsupp.prod_mul]
  have hprod : α.prod (fun e m => (wt (w e.1)) ^ m) = wt (monWeight w α) := by
    simp only [wt, Finsupp.prod, monWeight, Finsupp.sum, ← map_pow, ← pow_mul, ← map_prod,
      Finset.prod_pow_eq_pow_sum]
  rw [hprod]
  ring

lemma mvScale_monomial_C {n : ℕ} (w : Fin n → ℕ) (t : ℂ) (α : (Fin n × Fin n) →₀ ℕ) (a : ℂ) :
    mvScale w t (MvPolynomial.monomial α (Polynomial.C a)) =
      MvPolynomial.C (Polynomial.C (t ^ monWeight w α)) *
        MvPolynomial.monomial α (Polynomial.C a) := by
  rw [mvScale, MvPolynomial.eval₂Hom_monomial, MvPolynomial.monomial_eq]
  simp only [RingHom.comp_apply, polyScale_C]
  simp_rw [mul_pow]
  rw [Finsupp.prod_mul]
  have hprod : α.prod (fun e m =>
      (MvPolynomial.C (Polynomial.C (t ^ w e.1)) : MvPolynomial (Fin n × Fin n) ℂ[X]) ^ m) =
      MvPolynomial.C (Polynomial.C (t ^ monWeight w α)) := by
    simp only [Finsupp.prod, monWeight, Finsupp.sum, ← map_pow, ← pow_mul, ← map_prod,
      Finset.prod_pow_eq_pow_sum]
  rw [hprod]
  ring

noncomputable def piece {n : ℕ} (w : Fin n → ℕ) (f : MvPolynomial (Fin n × Fin n) ℂ[X])
    (i k : ℕ) : MvPolynomial (Fin n × Fin n) ℂ :=
  ∑ α ∈ f.support.filter (fun α => monWeight w α = i),
    MvPolynomial.monomial α ((f.coeff α).coeff k)

noncomputable def comp {n : ℕ} (w : Fin n → ℕ) (f : MvPolynomial (Fin n × Fin n) ℂ[X])
    (d : ℕ) : MvPolynomial (Fin n × Fin n) ℂ[X] :=
  ∑ k ∈ Finset.range (d + 1),
    MvPolynomial.map Polynomial.C (piece w f (d - k) k) * (MvPolynomial.C Polynomial.X) ^ k

lemma scale_piece {n : ℕ} (w : Fin n → ℕ) (f : MvPolynomial (Fin n × Fin n) ℂ[X]) (i k : ℕ) :
    let wt := fun m : ℕ => (MvPolynomial.C ((2 : ℂ) ^ m) : MvPolynomial (Fin n × Fin n) ℂ)
    let scale := MvPolynomial.eval₂Hom (MvPolynomial.C : ℂ →+* MvPolynomial (Fin n × Fin n) ℂ)
      (fun e : Fin n × Fin n => wt (w e.1) * MvPolynomial.X e)
    scale (piece w f i k) = wt i * piece w f i k := by
  intro wt scale
  unfold piece
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hwt : monWeight w α = i := (Finset.mem_filter.mp hα).2
  rw [← hwt]
  exact scale_monomial w α ((f.coeff α).coeff k)

lemma mvScale_map_C_piece {n : ℕ} (w : Fin n → ℕ) (t : ℂ)
    (f : MvPolynomial (Fin n × Fin n) ℂ[X]) (i k : ℕ) :
    mvScale w t (MvPolynomial.map Polynomial.C (piece w f i k)) =
      MvPolynomial.C (Polynomial.C (t ^ i)) * MvPolynomial.map Polynomial.C (piece w f i k) := by
  unfold piece
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hwt : monWeight w α = i := (Finset.mem_filter.mp hα).2
  rw [MvPolynomial.map_monomial, mvScale_monomial_C, hwt]

lemma mvScale_comp {n : ℕ} (w : Fin n → ℕ) (t : ℂ)
    (f : MvPolynomial (Fin n × Fin n) ℂ[X]) (d : ℕ) :
    mvScale w t (comp w f d) = MvPolynomial.C (Polynomial.C (t ^ d)) * comp w f d := by
  unfold comp
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [map_mul, map_pow, mvScale_map_C_piece, mvScale_C_X, mul_pow, ← map_pow, ← map_pow]
  calc
    MvPolynomial.C (Polynomial.C (t ^ (d - k))) *
        MvPolynomial.map Polynomial.C (piece w f (d - k) k) *
        (MvPolynomial.C (Polynomial.C (t ^ k)) * (MvPolynomial.C Polynomial.X) ^ k)
      = (MvPolynomial.C (Polynomial.C (t ^ (d - k))) * MvPolynomial.C (Polynomial.C (t ^ k))) *
          (MvPolynomial.map Polynomial.C (piece w f (d - k) k) * (MvPolynomial.C Polynomial.X) ^ k) := by
        ring
    _ = MvPolynomial.C (Polynomial.C (t ^ d)) *
          (MvPolynomial.map Polynomial.C (piece w f (d - k) k) * (MvPolynomial.C Polynomial.X) ^ k) := by
        rw [← map_mul, ← map_mul, ← pow_add, Nat.sub_add_cancel hkd]

lemma sp_map_C {n : ℕ} (z : ℂ) (p : MvPolynomial (Fin n × Fin n) ℂ) :
    MvPolynomial.map (Polynomial.evalRingHom z) (MvPolynomial.map Polynomial.C p) = p := by
  rw [MvPolynomial.map_map]
  have hid : (Polynomial.evalRingHom z).comp Polynomial.C = RingHom.id ℂ := by
    ext a
    simp
  rw [hid, MvPolynomial.map_id]

lemma sp_zero_comp {n : ℕ} (w : Fin n → ℕ) (f : MvPolynomial (Fin n × Fin n) ℂ[X]) (d : ℕ) :
    MvPolynomial.map (Polynomial.evalRingHom (0 : ℂ)) (comp w f d) = piece w f d 0 := by
  unfold comp
  rw [map_sum, Finset.sum_range_succ']
  have hzero : ∑ k ∈ Finset.range d,
      MvPolynomial.map (Polynomial.evalRingHom (0 : ℂ))
        (MvPolynomial.map Polynomial.C (piece w f (d - (k + 1)) (k + 1)) *
          (MvPolynomial.C Polynomial.X) ^ (k + 1)) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_mul, map_pow, MvPolynomial.map_C]
    simp
  rw [hzero, zero_add, map_mul, pow_zero, map_one, mul_one, sp_map_C, Nat.sub_zero]

lemma sp_one_comp {n : ℕ} (w : Fin n → ℕ) (f : MvPolynomial (Fin n × Fin n) ℂ[X]) (d : ℕ) :
    MvPolynomial.map (Polynomial.evalRingHom (1 : ℂ)) (comp w f d) =
      piece w f d 0 + ∑ i ∈ Finset.range d, piece w f i (d - i) := by
  unfold comp
  rw [map_sum]
  have hterm : ∀ k ∈ Finset.range (d + 1),
      MvPolynomial.map (Polynomial.evalRingHom (1 : ℂ))
        (MvPolynomial.map Polynomial.C (piece w f (d - k) k) * (MvPolynomial.C Polynomial.X) ^ k) =
      piece w f (d - k) k := by
    intro k _
    rw [map_mul, sp_map_C, map_pow, MvPolynomial.map_C]
    simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ', add_comm, Nat.sub_zero]
  congr 1
  rw [← Finset.sum_range_reflect (fun i => piece w f i (d - i)) d]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkd : k < d := Finset.mem_range.mp hk
  have h1 : d - (k + 1) = d - 1 - k := by omega
  have h2 : k + 1 = d - (d - 1 - k) := by omega
  rw [h1, ← h2]

lemma poly_sum_range_eq (q : ℂ[X]) {m : ℕ} (hm : q.natDegree < m) :
    ∑ k ∈ Finset.range m, Polynomial.C (q.coeff k) * Polynomial.X ^ k = q := by
  have hle : q.natDegree + 1 ≤ m := Nat.succ_le_of_lt hm
  have hsplit : m = (q.natDegree + 1) + (m - (q.natDegree + 1)) := by omega
  rw [hsplit, Finset.sum_range_add]
  have htail : ∑ k ∈ Finset.range (m - (q.natDegree + 1)),
      Polynomial.C (q.coeff (q.natDegree + 1 + k)) * Polynomial.X ^ (q.natDegree + 1 + k) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul]
  rw [htail, add_zero]
  exact q.as_sum_range_C_mul_X_pow.symm

lemma sum_comp_eq {n : ℕ} (w : Fin n → ℕ) (f : MvPolynomial (Fin n × Fin n) ℂ[X]) :
    let D := (f.support.sup fun α => monWeight w α + (f.coeff α).natDegree) + 1
    ∑ d ∈ Finset.range D, comp w f d = f := by
  intro D
  have hcomp : ∀ d : ℕ, comp w f d =
      ∑ α ∈ f.support, ∑ k ∈ Finset.range (d + 1),
        if monWeight w α = d - k then
          MvPolynomial.monomial α (Polynomial.C ((f.coeff α).coeff k) * Polynomial.X ^ k)
        else 0 := by
    intro d
    unfold comp piece
    simp_rw [map_sum, MvPolynomial.map_monomial, Finset.sum_mul, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · rw [← map_pow, MvPolynomial.C_apply, MvPolynomial.monomial_mul, add_zero]
    · simp
  simp_rw [hcomp]
  rw [Finset.sum_comm]
  conv_rhs => rw [MvPolynomial.as_sum f]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hinner : ∀ d ∈ Finset.range D,
      (∑ k ∈ Finset.range (d + 1),
        if monWeight w α = d - k then
          MvPolynomial.monomial α (Polynomial.C ((f.coeff α).coeff k) * Polynomial.X ^ k)
        else 0) =
      if monWeight w α ≤ d then
        MvPolynomial.monomial α
          (Polynomial.C ((f.coeff α).coeff (d - monWeight w α)) *
            Polynomial.X ^ (d - monWeight w α))
      else 0 := by
    intro d _
    by_cases hle : monWeight w α ≤ d
    · rw [if_pos hle]
      rw [Finset.sum_eq_single (d - monWeight w α)]
      · rw [if_pos (by omega)]
      · intro k hk hne
        have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [if_neg (by omega)]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_range.mpr (by omega))
    · rw [if_neg hle]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [if_neg (by omega)]
  rw [Finset.sum_congr rfl hinner]
  have hbound : monWeight w α + (f.coeff α).natDegree < D := by
    have hsup : monWeight w α + (f.coeff α).natDegree ≤
        f.support.sup fun β => monWeight w β + (f.coeff β).natDegree :=
      Finset.le_sup (f := fun β => monWeight w β + (f.coeff β).natDegree) hα
    omega
  have hsplit : D = monWeight w α + (D - monWeight w α) := by omega
  rw [hsplit, Finset.sum_range_add]
  have hhead : ∑ d ∈ Finset.range (monWeight w α),
      (if monWeight w α ≤ d then
        MvPolynomial.monomial α
          (Polynomial.C ((f.coeff α).coeff (d - monWeight w α)) *
            Polynomial.X ^ (d - monWeight w α))
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun d hd => ?_
    have hlt : d < monWeight w α := Finset.mem_range.mp hd
    rw [if_neg (by omega)]
  rw [hhead, zero_add]
  have htail : ∑ k ∈ Finset.range (D - monWeight w α),
      (if monWeight w α ≤ monWeight w α + k then
        MvPolynomial.monomial α
          (Polynomial.C ((f.coeff α).coeff (monWeight w α + k - monWeight w α)) *
            Polynomial.X ^ (monWeight w α + k - monWeight w α))
      else 0) =
      ∑ k ∈ Finset.range (D - monWeight w α),
        MvPolynomial.monomial α (Polynomial.C ((f.coeff α).coeff k) * Polynomial.X ^ k) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [if_pos (by omega), Nat.add_sub_cancel_left]
  rw [htail, ← map_sum, poly_sum_range_eq (f.coeff α) (by omega)]

lemma vandermonde_extract {R : Type*} [CommRing R] (c : ℂ →+* R)
    (J : Ideal R) (D : ℕ) :
    ∀ g : ℕ → R,
      (∀ t : ℂ, t ≠ 0 → ∑ d ∈ Finset.range D, c (t ^ d) * g d ∈ J) →
      ∀ d < D, g d ∈ J := by
  induction D with
  | zero => intro _ _ d hd; omega
  | succ m ih =>
    intro g hg
    have hlt : ∀ d < m, g d ∈ J := by
      let g' : ℕ → R := fun d => c ((2 : ℂ) ^ d - (2 : ℂ) ^ m) * g d
      have hg' : ∀ t : ℂ, t ≠ 0 → ∑ d ∈ Finset.range m, c (t ^ d) * g' d ∈ J := by
        intro t ht
        have h2t : (2 : ℂ) * t ≠ 0 := mul_ne_zero (by norm_num) ht
        have hmem := J.sub_mem (hg ((2 : ℂ) * t) h2t) (J.mul_mem_left (c ((2 : ℂ) ^ m)) (hg t ht))
        have heq : ∑ d ∈ Finset.range (m + 1), c (((2 : ℂ) * t) ^ d) * g d -
            c ((2 : ℂ) ^ m) * ∑ d ∈ Finset.range (m + 1), c (t ^ d) * g d =
            ∑ d ∈ Finset.range m, c (t ^ d) * g' d := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_range_succ]
          have hlast : c (((2 : ℂ) * t) ^ m) * g m - c ((2 : ℂ) ^ m) * (c (t ^ m) * g m) = 0 := by
            rw [mul_pow, map_mul]
            ring
          rw [hlast, add_zero]
          refine Finset.sum_congr rfl fun d _ => ?_
          simp only [g', mul_pow, map_mul, map_sub]
          ring
        rwa [heq] at hmem
      intro d hd
      have hmem := ih g' hg' d hd
      have hne : (2 : ℂ) ^ d - (2 : ℂ) ^ m ≠ 0 := by
        intro hzero
        have heq : (2 : ℂ) ^ d = (2 : ℂ) ^ m := sub_eq_zero.mp hzero
        have heqN : (2 : ℕ) ^ d = (2 : ℕ) ^ m := by exact_mod_cast heq
        have hltN : (2 : ℕ) ^ d < (2 : ℕ) ^ m := Nat.pow_lt_pow_right (by norm_num) hd
        omega
      have hmul := J.mul_mem_left (c ((2 : ℂ) ^ d - (2 : ℂ) ^ m)⁻¹) hmem
      simp only [g', ← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul] at hmul
      exact hmul
    intro d hd
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hd) with hdm | rfl
    · exact hlt d hdm
    · have h1 := hg 1 one_ne_zero
      simp only [one_pow, map_one, one_mul, Finset.sum_range_succ] at h1
      have hsum : ∑ i ∈ Finset.range d, g i ∈ J :=
        J.sum_mem fun i hi => hlt i (Finset.mem_range.mp hi)
      have hsub := J.sub_mem h1 hsum
      simpa using hsub

end OMA.H2Proof

theorem OMA.solution : OMA.R_arxiv_2501_02639_R2.H2 := by
  intro n k c μ _ h _
  let I := OMA.S_arxiv_2501_02639.hessIdeal (OMA.S_arxiv_2501_02639.sheetLine n μ c) h
  let sp := fun z : ℂ =>
    (MvPolynomial.map (σ := Fin n × Fin n) (Polynomial.evalRingHom z))
  let w := OMA.H2Proof.weightFn n μ
  have hw : ∀ a b : Fin n, OMA.S_arxiv_2501_02639.Adj n μ a.val b.val → w b = w a + 1 :=
    OMA.H2Proof.weightFn_adj n μ
  refine ⟨w, hw, ?_⟩
  intro wt scale f j hf
  let D := (f.support.sup fun α => OMA.H2Proof.monWeight w α + (f.coeff α).natDegree) + 1
  have hsum_f : ∑ d ∈ Finset.range D, OMA.H2Proof.comp w f d = f :=
    OMA.H2Proof.sum_comp_eq w f
  have hcomp_sat : ∀ d < D,
      (MvPolynomial.C Polynomial.X) ^ j * OMA.H2Proof.comp w f d ∈
        OMA.S_arxiv_2501_02639.saturation I := by
    let cc : ℂ →+* MvPolynomial (Fin n × Fin n) (Polynomial ℂ) := MvPolynomial.C.comp Polynomial.C
    refine OMA.H2Proof.vandermonde_extract cc (OMA.S_arxiv_2501_02639.saturation I) D
      (fun d => (MvPolynomial.C Polynomial.X) ^ j * OMA.H2Proof.comp w f d) ?_
    intro t ht
    have hscaled := OMA.H2Proof.mvScale_mem_saturation c μ h w hw t ht _ hf
    have hexpand : OMA.H2Proof.mvScale w t ((MvPolynomial.C Polynomial.X) ^ j * f) =
        cc (t ^ j) * ∑ d ∈ Finset.range D,
          cc (t ^ d) * ((MvPolynomial.C Polynomial.X) ^ j * OMA.H2Proof.comp w f d) := by
      conv_lhs => rw [← hsum_f]
      rw [map_mul, map_pow, OMA.H2Proof.mvScale_C_X, mul_pow, ← map_pow, ← map_pow,
          map_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [OMA.H2Proof.mvScale_comp]
      simp only [cc, RingHom.comp_apply]
      ring
    rw [hexpand] at hscaled
    have hmul := (OMA.S_arxiv_2501_02639.saturation I).mul_mem_left (cc (t ^ j)⁻¹) hscaled
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (pow_ne_zero j ht), map_one, one_mul] at hmul
    exact hmul
  refine ⟨Finset.range D, fun d => OMA.H2Proof.piece w f d 0, ?_, ?_⟩
  · conv_lhs => rw [← hsum_f]
    rw [map_sum]
    exact Finset.sum_congr rfl fun d _ => OMA.H2Proof.sp_zero_comp w f d
  · intro d hd
    refine ⟨OMA.H2Proof.scale_piece w f d 0, Finset.range d,
      fun i => OMA.H2Proof.piece w f i (d - i), ?_, ?_⟩
    · intro i hi
      exact ⟨Finset.mem_range.mp hi, OMA.H2Proof.scale_piece w f i (d - i)⟩
    · obtain ⟨m, hm⟩ := (OMA.R_arxiv_2501_02639_R2.sat_iff I _).mp
        (hcomp_sat d (Finset.mem_range.mp hd))
      refine ⟨m, ?_⟩
      have hmap : sp 1 ((OMA.S_arxiv_2501_02639.genMat n).det ^ m *
          ((MvPolynomial.C Polynomial.X) ^ j * OMA.H2Proof.comp w f d)) ∈ Ideal.map (sp 1) I :=
        Ideal.mem_map_of_mem (sp 1) hm
      rw [map_mul, map_pow, map_mul, map_pow, OMA.H2Proof.sp_one_comp] at hmap
      have hX1 : sp 1 (MvPolynomial.C Polynomial.X) = 1 := by
        simp [sp]
      rw [hX1, one_pow, one_mul] at hmap
      exact hmap
