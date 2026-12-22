import OMAReductions.R_mo_325886_R1

/-!
# Finite Gram expansion for Hucht's Cauchy-like matrix

We prove hypothesis `H2` of reduction `mo-325886.R1`: for all `M : ℕ` and `q : ℝ`,
`(1 + (A M q)ᵀ * A M q).det` equals the sum over pairs `(r, c)` of subsets of
`Finset.range M` of `weight r c * q ^ (2 * (r.card + r.sum id + c.sum id))`.

The proof has three self-contained algebraic steps:
1. Principal-minor expansion of `det(1 + B)` as `∑ c : Finset (Fin M), det(B_{c, c})`
   using `Fintype.prod_add` and `Equiv.Perm.ofSubtype`.
2. Cauchy–Binet formula `det((Aᵀ * A)_{c, c}) = ∑_{|r|=|c|} det(A_{r, c}) ^ 2` via
   Leibniz expansion and grouping injective maps `Fin k → Fin M` by their image `r`.
3. Evaluation of the Cauchy determinant `det(1 / (x_i - y_j))` over `ℚ` by induction
   using explicit triangular/diagonal block factorizations, then pulling out the row,
   column, and `q`-power factors from each `k × k` minor of `A M q`.
-/

namespace OMA.Proof_mo_325886_R1_H2

open Matrix Finset
open scoped Matrix

private lemma det_one_add {M : ℕ} (B : Matrix (Fin M) (Fin M) ℝ) :
    (1 + B).det =
      ∑ c : Finset (Fin M),
        (B.submatrix (c.orderEmbOfFin rfl) (c.orderEmbOfFin rfl)).det := by
  classical
  rw [Matrix.det_apply]
  simp_rw [Units.smul_def, zsmul_eq_mul]
  have hexpand : ∀ σ : Equiv.Perm (Fin M),
      (∏ i : Fin M, (1 + B) (σ i) i) =
        ∑ c : Finset (Fin M),
          (∏ i ∈ c, B (σ i) i) * (∏ i ∈ cᶜ, (1 : Matrix (Fin M) (Fin M) ℝ) (σ i) i) := by
    intro σ
    have h1 : (∏ i : Fin M, (1 + B) (σ i) i) =
        ∏ i : Fin M, (B (σ i) i + (1 : Matrix (Fin M) (Fin M) ℝ) (σ i) i) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [add_comm]
    rw [h1, Fintype.prod_add]
  simp_rw [hexpand, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hfix : ∀ σ : Equiv.Perm (Fin M),
      (∏ i ∈ cᶜ, (1 : Matrix (Fin M) (Fin M) ℝ) (σ i) i) =
        if ∀ i : Fin M, i ∉ c → σ i = i then (1 : ℝ) else 0 := by
    intro σ
    by_cases h : ∀ i : Fin M, i ∉ c → σ i = i
    · rw [if_pos h]
      apply Finset.prod_eq_one
      intro i hi
      have hni : i ∉ c := Finset.mem_compl.mp hi
      simp [Matrix.one_apply, h i hni]
    · rw [if_neg h]
      push Not at h
      obtain ⟨i, hni, hne⟩ := h
      apply Finset.prod_eq_zero (Finset.mem_compl.mpr hni)
      simp [hne]
  simp_rw [hfix]
  have hsum_filter :
      (∑ σ : Equiv.Perm (Fin M),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ((∏ i ∈ c, B (σ i) i) * if ∀ i : Fin M, i ∉ c → σ i = i then (1 : ℝ) else 0)) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin M) => ∀ i : Fin M, i ∉ c → σ i = i),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i ∈ c, B (σ i) i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs <;> simp
  rw [hsum_filter]
  let e : Fin c.card ≃ {x : Fin M // x ∈ c} := (c.orderIsoOfFin rfl).toEquiv
  have hdet_sub :
      (B.submatrix (c.orderEmbOfFin rfl) (c.orderEmbOfFin rfl)).det =
        (B.submatrix (Subtype.val : {x : Fin M // x ∈ c} → Fin M) Subtype.val).det := by
    have hmat :
        B.submatrix (c.orderEmbOfFin rfl) (c.orderEmbOfFin rfl) =
          (B.submatrix (Subtype.val : {x : Fin M // x ∈ c} → Fin M) Subtype.val).submatrix e e := by
      ext i j; rfl
    rw [hmat, Matrix.det_submatrix_equiv_self e]
  rw [hdet_sub, Matrix.det_apply]
  simp_rw [Units.smul_def, zsmul_eq_mul]
  symm
  refine Finset.sum_bij
    (fun (τ : Equiv.Perm {x : Fin M // x ∈ c}) _ => Equiv.Perm.ofSubtype τ)
    ?_ ?_ ?_ ?_
  · intro τ _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun i hi => Equiv.Perm.ofSubtype_apply_of_not_mem τ hi⟩
  · intro τ₁ _ τ₂ _ heq
    exact Equiv.Perm.ofSubtype_injective heq
  · intro σ hσ
    have hσ' : ∀ i : Fin M, i ∉ c → σ i = i := (Finset.mem_filter.mp hσ).2
    have hmem : ∀ x : {i : Fin M // i ∈ c}, σ x.val ∈ c := by
      intro x
      by_contra hnot
      have h1 := hσ' (σ x.val) hnot
      have h2 := σ.injective h1
      exact hnot (h2.symm ▸ x.property)
    let τ : Equiv.Perm {i : Fin M // i ∈ c} :=
      Equiv.ofBijective (fun x => ⟨σ x.val, hmem x⟩)
        (Finite.injective_iff_bijective.mp fun x y hxy =>
          Subtype.ext (σ.injective (congrArg Subtype.val hxy)))
    refine ⟨τ, Finset.mem_univ _, ?_⟩
    apply Equiv.ext
    intro i
    by_cases hi : i ∈ c
    · change (Equiv.Perm.ofSubtype τ) i = σ i
      rw [Equiv.Perm.ofSubtype_apply_of_mem τ hi]
      rfl
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem τ hi, hσ' i hi]
  · intro τ _
    rw [Equiv.Perm.sign_ofSubtype]
    congr 1
    rw [← Finset.prod_coe_sort c (fun i => B (Equiv.Perm.ofSubtype τ i) i)]
    refine Finset.prod_congr rfl fun x _ => ?_
    simp [Matrix.submatrix_apply, Equiv.Perm.ofSubtype_apply_coe]

private noncomputable def minorDetSq {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ)
    (r c : Finset (Fin M)) : ℝ :=
  if h : r.card = c.card then
    (A.submatrix (r.orderEmbOfFin h) (c.orderEmbOfFin rfl)).det ^ 2
  else 0

private lemma cauchy_binet_gram {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) (c : Finset (Fin M)) :
    ((Aᵀ * A).submatrix (c.orderEmbOfFin rfl) (c.orderEmbOfFin rfl)).det =
      ∑ r : Finset (Fin M), minorDetSq A r c := by
  classical
  set k := c.card
  let embC : Fin k ↪o Fin M := c.orderEmbOfFin rfl
  have h1 : ((Aᵀ * A).submatrix embC embC).det =
      ∑ f : Fin k → Fin M,
        (∏ j : Fin k, A (f j) (embC j)) *
          (Matrix.of fun j₁ j₂ : Fin k => A (f j₁) (embC j₂)).det := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    simp_rw [Units.smul_def, zsmul_eq_mul]
    have hprod : ∀ σ : Equiv.Perm (Fin k),
        (∏ j : Fin k, ((Aᵀ * A).submatrix embC embC)ᵀ (σ j) j) =
          ∑ f : Fin k → Fin M,
            ∏ j : Fin k, A (f j) (embC j) * A (f j) (embC (σ j)) := by
      intro σ
      simp only [Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.mul_apply]
      rw [Fintype.prod_sum]
    simp_rw [hprod, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Matrix.det_transpose, Matrix.det_apply]
    simp_rw [Units.smul_def, zsmul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Matrix.transpose_apply, Matrix.of_apply, Finset.prod_mul_distrib]
    ring
  rw [h1]
  have hgroup :
      (∑ f : Fin k → Fin M,
        (∏ j : Fin k, A (f j) (embC j)) *
          (Matrix.of fun j₁ j₂ : Fin k => A (f j₁) (embC j₂)).det) =
      ∑ r : Finset (Fin M),
        ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin M => Finset.univ.image f = r),
          (∏ j : Fin k, A (f j) (embC j)) *
            (Matrix.of fun j₁ j₂ : Fin k => A (f j₁) (embC j₂)).det := by
    rw [← Finset.sum_fiberwise Finset.univ (fun f : Fin k → Fin M => Finset.univ.image f)]
  rw [hgroup]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold minorDetSq
  by_cases hr : r.card = k
  · rw [dif_pos hr]
    let embR : Fin k ↪o Fin M := r.orderEmbOfFin hr
    have hbij :
        (∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin M => Finset.univ.image f = r),
          (∏ j : Fin k, A (f j) (embC j)) *
            (Matrix.of fun j₁ j₂ : Fin k => A (f j₁) (embC j₂)).det) =
        ∑ τ : Equiv.Perm (Fin k),
          (∏ j : Fin k, A (embR (τ j)) (embC j)) *
            (Matrix.of fun j₁ j₂ : Fin k => A (embR (τ j₁)) (embC j₂)).det := by
      symm
      refine Finset.sum_bij (fun (τ : Equiv.Perm (Fin k)) _ => fun j => embR (τ j))
        ?_ ?_ ?_ ?_
      · intro τ _
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, rfl⟩
          exact Finset.orderEmbOfFin_mem r hr (τ j)
        · intro hx
          have hx' : x ∈ Set.range embR := by
            rw [Finset.range_orderEmbOfFin r hr]
            exact hx
          obtain ⟨i, rfl⟩ := hx'
          exact ⟨τ.symm i, by simp⟩
      · intro τ₁ _ τ₂ _ heq
        apply Equiv.ext
        intro j
        exact embR.injective (congrFun heq j)
      · intro f hf
        have himg : Finset.univ.image f = r := (Finset.mem_filter.mp hf).2
        have hfinj : Function.Injective f := by
          have hcard : (Finset.univ.image f).card = (Finset.univ : Finset (Fin k)).card := by
            rw [himg, hr, Finset.card_univ, Fintype.card_fin]
          exact Finset.injOn_of_card_image_eq hcard |> fun h a b hab =>
            h (Finset.mem_univ a) (Finset.mem_univ b) hab
        have hex : ∀ j : Fin k, ∃ i : Fin k, embR i = f j := by
          intro j
          have hmem : f j ∈ r := himg ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
          have hrng : f j ∈ Set.range embR := by
            rw [Finset.range_orderEmbOfFin r hr]
            exact hmem
          exact hrng
        choose τfun hτfun using hex
        have hτinj : Function.Injective τfun := by
          intro j₁ j₂ heq
          apply hfinj
          rw [← hτfun j₁, ← hτfun j₂, heq]
        let τ : Equiv.Perm (Fin k) := Equiv.ofBijective τfun
          (Finite.injective_iff_bijective.mp hτinj)
        refine ⟨τ, Finset.mem_univ _, funext hτfun⟩
      · intro τ _; rfl
    rw [hbij]
    have hperm : ∀ τ : Equiv.Perm (Fin k),
        (Matrix.of fun j₁ j₂ : Fin k => A (embR (τ j₁)) (embC j₂)).det =
          ((Equiv.Perm.sign τ : ℤ) : ℝ) * (A.submatrix embR embC).det := by
      intro τ
      have hmat :
          (Matrix.of fun j₁ j₂ : Fin k => A (embR (τ j₁)) (embC j₂)) =
            (A.submatrix embR embC).submatrix τ id := by
        ext j₁ j₂; rfl
      rw [hmat, Matrix.det_permute]
    simp_rw [hperm]
    have hfactor :
        (∑ τ : Equiv.Perm (Fin k),
          (∏ j : Fin k, A (embR (τ j)) (embC j)) *
            (((Equiv.Perm.sign τ : ℤ) : ℝ) * (A.submatrix embR embC).det)) =
        (∑ τ : Equiv.Perm (Fin k),
          ((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ j : Fin k, A (embR (τ j)) (embC j)) *
          (A.submatrix embR embC).det := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun τ _ => by ring
    have hdet_eq :
        (∑ τ : Equiv.Perm (Fin k),
          ((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ j : Fin k, A (embR (τ j)) (embC j)) =
        (A.submatrix embR embC).det := by
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun τ _ => ?_
      simp [Units.smul_def, zsmul_eq_mul, Matrix.submatrix_apply]
    rw [hfactor, hdet_eq, sq]
  · rw [dif_neg hr]
    apply Finset.sum_eq_zero
    intro f hf
    have himg : Finset.univ.image f = r := (Finset.mem_filter.mp hf).2
    have hnotinj : ¬ Function.Injective f := by
      intro hinj
      apply hr
      rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    unfold Function.Injective at hnotinj
    push Not at hnotinj
    obtain ⟨j₁, j₂, hfj, hne⟩ := hnotinj
    have hdet0 : (Matrix.of fun i₁ i₂ : Fin k => A (f i₁) (embC i₂)).det = 0 := by
      apply Matrix.det_zero_of_row_eq hne
      ext i₂
      simp [hfj]
    rw [hdet0, mul_zero]

private def vandFin (k : ℕ) (f : Fin k → ℚ) : ℚ :=
  ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (i < ·), (f j - f i)

private lemma vandFin_succ (k : ℕ) (f : Fin (k + 1) → ℚ) :
    vandFin (k + 1) f =
      vandFin k (fun i => f i.castSucc) * ∏ i : Fin k, (f (Fin.last k) - f i.castSucc) := by
  unfold vandFin
  rw [Fin.prod_univ_castSucc]
  have hlast : (Finset.univ.filter (fun j : Fin (k + 1) => Fin.last k < j)) = ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_lt]
    exact Fin.le_last j
  rw [hlast, Finset.prod_empty, mul_one]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hsplit :
      (Finset.univ.filter (fun j : Fin (k + 1) => i.castSucc < j)) =
        insert (Fin.last k)
          ((Finset.univ.filter (fun j : Fin k => i < j)).map Fin.castSuccEmb) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map,
      Fin.castSuccEmb_apply]
    refine Fin.lastCases ?_ ?_ j
    · simp [Fin.castSucc_lt_last i]
    · intro j'
      simp only [Fin.castSucc_lt_castSucc_iff]
      constructor
      · intro h; right; exact ⟨j', h, rfl⟩
      · rintro (h | ⟨m, hm, hm'⟩)
        · exact absurd h (Fin.castSucc_lt_last j').ne
        · rwa [← Fin.castSucc_inj.mp hm']
  have hnotmem : Fin.last k ∉
      (Finset.univ.filter (fun j : Fin k => i < j)).map Fin.castSuccEmb := by
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.castSuccEmb_apply, not_exists, not_and]
    intro j _ h
    exact (Fin.castSucc_lt_last j).ne h
  rw [hsplit, Finset.prod_insert hnotmem, Finset.prod_map, mul_comm]
  rfl

private lemma cauchy_det_sq (k : ℕ) (x y : Fin k → ℚ) (hxy : ∀ i j, x i ≠ y j) :
    (Matrix.of fun i j : Fin k => (x i - y j)⁻¹).det ^ 2 =
      (vandFin k x * vandFin k y / ∏ i : Fin k, ∏ j : Fin k, (x i - y j)) ^ 2 := by
  suffices hsign :
      (Matrix.of fun i j : Fin k => (x i - y j)⁻¹).det =
        (-1 : ℚ) ^ (k * (k - 1) / 2) *
          (vandFin k x * vandFin k y / ∏ i : Fin k, ∏ j : Fin k, (x i - y j)) by
    rw [hsign, mul_pow, ← pow_mul, mul_comm (k * (k - 1) / 2) 2, pow_mul]
    norm_num
  induction k with
  | zero =>
    simp [vandFin]
  | succ k ih =>
    let x' : Fin k → ℚ := fun i => x i.castSucc
    let y' : Fin k → ℚ := fun j => y j.castSucc
    have hxy' : ∀ i j, x' i ≠ y' j := fun i j => hxy i.castSucc j.castSucc
    have hne : ∀ i j : Fin (k + 1), x i - y j ≠ 0 := fun i j => sub_ne_zero.mpr (hxy i j)
    let e : Fin k ⊕ Unit ≃ Fin (k + 1) :=
      (Equiv.sumCongr (Equiv.refl (Fin k)) (Equiv.equivPUnit (Fin 1)).symm).trans finSumFinEquiv
    have he_inl : ∀ i : Fin k, e (Sum.inl i) = i.castSucc := by
      intro i
      apply Fin.ext
      simp [e, finSumFinEquiv_apply_left]
    have he_inr : e (Sum.inr ()) = Fin.last k := by
      apply Fin.ext
      simp [e, finSumFinEquiv_apply_right]
    let M : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℚ :=
      (Matrix.of fun i j : Fin (k + 1) => (x i - y j)⁻¹).submatrix e e
    have hMdet : M.det = (Matrix.of fun i j : Fin (k + 1) => (x i - y j)⁻¹).det :=
      Matrix.det_submatrix_equiv_self e _
    let L : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℚ :=
      Matrix.fromBlocks 1 (Matrix.of fun _ _ => -1) 0 1
    let Dcol : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℚ :=
      Matrix.diagonal (fun j => x (Fin.last k) - y (e j))
    let U : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℚ :=
      Matrix.fromBlocks 1 0 (Matrix.of fun _ _ => -1) 1
    let B : Matrix (Fin k) (Fin k) ℚ :=
      Matrix.of fun i j =>
        ((x (Fin.last k) - x' i) / (x' i - y (Fin.last k))) *
          (-(y (Fin.last k) - y' j)) * (x' i - y' j)⁻¹
    let C12 : Matrix (Fin k) Unit ℚ :=
      Matrix.of fun i _ => (x (Fin.last k) - x' i) / (x' i - y (Fin.last k))
    have hprod : L * M * Dcol * U = Matrix.fromBlocks B C12 0 1 := by
      have hMD : (L * M * Dcol) =
          Matrix.fromBlocks
            (Matrix.of fun i j : Fin k => (x (Fin.last k) - x' i) / (x' i - y' j))
            (Matrix.of fun i _ => (x (Fin.last k) - x' i) / (x' i - y (Fin.last k)))
            (Matrix.of fun _ _ => 1)
            (Matrix.of fun _ _ => 1) := by
        ext i j
        simp only [Matrix.mul_apply, Dcol, Matrix.diagonal_apply, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        cases i with
        | inl i =>
          cases j with
          | inl j =>
            simp [L, M, Fintype.sum_sum_type, Matrix.one_apply, he_inl, he_inr]
            have h1 : x i.castSucc - y j.castSucc ≠ 0 := hne i.castSucc j.castSucc
            have h2 : x (Fin.last k) - y j.castSucc ≠ 0 := hne (Fin.last k) j.castSucc
            dsimp only [x', y']
            field_simp [h1, h2]
            ring
          | inr u =>
            cases u
            simp [L, M, Fintype.sum_sum_type, Matrix.one_apply, he_inl, he_inr]
            have h1 : x i.castSucc - y (Fin.last k) ≠ 0 := hne i.castSucc (Fin.last k)
            have h2 : x (Fin.last k) - y (Fin.last k) ≠ 0 := hne (Fin.last k) (Fin.last k)
            dsimp only [x']
            field_simp [h1, h2]
            ring
        | inr u =>
          cases u
          cases j with
          | inl j =>
            simp [L, M, Fintype.sum_sum_type, he_inl, he_inr]
            have h2 : x (Fin.last k) - y j.castSucc ≠ 0 := hne (Fin.last k) j.castSucc
            field_simp [h2]
          | inr v =>
            cases v
            simp [L, M, Fintype.sum_sum_type, he_inr]
            have h2 : x (Fin.last k) - y (Fin.last k) ≠ 0 := hne (Fin.last k) (Fin.last k)
            field_simp [h2]
      rw [hMD]
      ext i j
      cases i with
      | inl i =>
        cases j with
        | inl j =>
          simp [U, B, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
          have h1 : x' i - y' j ≠ 0 := hne i.castSucc j.castSucc
          have h2 : x' i - y (Fin.last k) ≠ 0 := hne i.castSucc (Fin.last k)
          field_simp [h1, h2]
          ring
        | inr u =>
          cases u
          simp [U, C12, Matrix.mul_apply, Fintype.sum_sum_type]
      | inr u =>
        cases u
        cases j with
        | inl j =>
          simp [U, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
        | inr v =>
          cases v
          simp [U, Matrix.mul_apply, Fintype.sum_sum_type]
    have hdet_eq := congrArg Matrix.det hprod
    have hLdet : L.det = 1 := by
      dsimp only [L]
      rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]
    have hUdet : U.det = 1 := by
      dsimp only [U]
      rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
    have hDdet : Dcol.det = ∏ j : Fin (k + 1), (x (Fin.last k) - y j) := by
      rw [Matrix.det_diagonal]
      exact Equiv.prod_comp e (fun j => x (Fin.last k) - y j)
    have hBdet : B.det =
        (∏ i : Fin k, (x (Fin.last k) - x' i) / (x' i - y (Fin.last k))) *
        (∏ j : Fin k, -(y (Fin.last k) - y' j)) *
        (Matrix.of fun i j : Fin k => (x' i - y' j)⁻¹).det := by
      let Dr : Matrix (Fin k) (Fin k) ℚ :=
        Matrix.diagonal (fun i => (x (Fin.last k) - x' i) / (x' i - y (Fin.last k)))
      let Dc : Matrix (Fin k) (Fin k) ℚ :=
        Matrix.diagonal (fun j => -(y (Fin.last k) - y' j))
      have hBfac : B = Dr * (Matrix.of fun i j : Fin k => (x' i - y' j)⁻¹) * Dc := by
        ext i j
        simp [B, Dr, Dc, Matrix.mul_apply, Matrix.diagonal_apply]
        ring
      rw [hBfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
      ring
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, hLdet, hUdet, hDdet, hMdet,
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, one_mul, mul_one, hBdet, ih x' y' hxy']
      at hdet_eq
    have hDne : (∏ j : Fin (k + 1), (x (Fin.last k) - y j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => hne (Fin.last k) j
    have hden_split :
        (∏ i : Fin (k + 1), ∏ j : Fin (k + 1), (x i - y j)) =
          (∏ i : Fin k, ∏ j : Fin k, (x' i - y' j)) *
          (∏ i : Fin k, (x' i - y (Fin.last k))) *
          (∏ j : Fin (k + 1), (x (Fin.last k) - y j)) := by
      rw [Fin.prod_univ_castSucc]
      have hinner : ∀ i : Fin k,
          (∏ j : Fin (k + 1), (x i.castSucc - y j)) =
            (∏ j : Fin k, (x' i - y' j)) * (x' i - y (Fin.last k)) := fun i =>
        Fin.prod_univ_castSucc (fun j => x i.castSucc - y j)
      simp_rw [hinner, Finset.prod_mul_distrib]
    have hneg_prod :
        (∏ j : Fin k, -(y (Fin.last k) - y' j)) =
          (-1 : ℚ) ^ k * ∏ j : Fin k, (y (Fin.last k) - y' j) := by
      have : (fun j : Fin k => -(y (Fin.last k) - y' j)) =
          fun j => (-1 : ℚ) * (y (Fin.last k) - y' j) := by ext j; ring
      rw [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpow_sign :
        (-1 : ℚ) ^ k * (-1 : ℚ) ^ (k * (k - 1) / 2) =
          (-1 : ℚ) ^ ((k + 1) * k / 2) := by
      rw [← pow_add]
      congr 1
      have htri : k + k * (k - 1) / 2 = (k + 1) * k / 2 := by
        cases k with
        | zero => rfl
        | succ m =>
          have hev : Even ((m + 1) * m) := by
            rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
            · exact ⟨(m + 1) * t, by nlinarith⟩
            · exact ⟨(t + 1) * m, by nlinarith⟩
          obtain ⟨q, hq⟩ := hev
          have h1 : (m + 1) * m / 2 = q := by omega
          have h2 : (m + 1 + 1) * (m + 1) = 2 * (q + (m + 1)) := by nlinarith
          have h3 : (m + 1 + 1) * (m + 1) / 2 = q + (m + 1) := by omega
          simp only [Nat.add_sub_cancel]
          omega
      exact htri
    have hdiv_prod :
        (∏ i : Fin k, (x (Fin.last k) - x' i) / (x' i - y (Fin.last k))) =
          (∏ i : Fin k, (x (Fin.last k) - x' i)) / (∏ i : Fin k, (x' i - y (Fin.last k))) := by
      rw [Finset.prod_div_distrib]
    have hden1 : (∏ i : Fin k, (x' i - y (Fin.last k))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => hne i.castSucc (Fin.last k)
    have hden2 : (∏ i : Fin k, ∏ j : Fin k, (x' i - y' j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ =>
        Finset.prod_ne_zero_iff.mpr fun j _ => hne i.castSucc j.castSucc
    rw [vandFin_succ k x, vandFin_succ k y, hden_split]
    apply mul_right_cancel₀ hDne
    rw [hdet_eq, hdiv_prod, hneg_prod]
    have hsign_eq : (-1 : ℚ) ^ ((k + 1) * k / 2) = (-1 : ℚ) ^ k * (-1 : ℚ) ^ (k * (k - 1) / 2) :=
      hpow_sign.symm
    simp only [Nat.add_sub_cancel]
    rw [hsign_eq]
    dsimp only [x', y']
    field_simp [hDne, hden1, hden2]
    try ring

private lemma vand_emb_eq {M k : ℕ} (f : ℕ → ℚ) (s : Finset (Fin M)) (hs : s.card = k) :
    vandFin k (fun i => f (s.orderEmbOfFin hs i).val) =
      ∏ i ∈ s.map ⟨Fin.val, Fin.val_injective⟩,
        ∏ j ∈ (s.map ⟨Fin.val, Fin.val_injective⟩).filter (i < ·), (f j - f i) := by
  let emb := s.orderEmbOfFin hs
  let S : Finset ℕ := s.map ⟨Fin.val, Fin.val_injective⟩
  have hS_bij : ∀ (g : ℕ → ℚ), (∏ x ∈ S, g x) = ∏ i : Fin k, g (emb i).val := by
    intro g
    refine (Finset.prod_bij (fun (i : Fin k) _ => (emb i).val) ?_ ?_ ?_ ?_).symm
    · intro i _
      exact Finset.mem_map.mpr ⟨emb i, Finset.orderEmbOfFin_mem s hs i, rfl⟩
    · intro i₁ _ i₂ _ h
      exact emb.injective (Fin.ext h)
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      have hy' : y ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin s hs]; exact hy
      obtain ⟨i, rfl⟩ := hy'
      exact ⟨i, Finset.mem_univ i, rfl⟩
    · intro _ _; rfl
  rw [hS_bij]
  unfold vandFin
  refine Finset.prod_congr rfl fun i _ => ?_
  refine Finset.prod_bij (fun (j : Fin k) _ => (emb j).val) ?_ ?_ ?_ ?_
  · intro j hj
    have hij : i < j := (Finset.mem_filter.mp hj).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_map.mpr ⟨emb j, Finset.orderEmbOfFin_mem s hs j, rfl⟩, ?_⟩
    exact emb.strictMono hij
  · intro j₁ _ j₂ _ h
    exact emb.injective (Fin.ext h)
  · intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hmem, hlt⟩ := hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hmem
    have hy' : y ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin s hs]; exact hy
    obtain ⟨j, rfl⟩ := hy'
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, emb.lt_iff_lt.mp hlt⟩, rfl⟩
  · intro _ _; rfl

private lemma u_sq_ne_v_sq (i j : ℕ) :
    ((i : ℚ) + 1 / 4) ^ 2 ≠ ((j : ℚ) + 3 / 4) ^ 2 := by
  intro h
  have h1 : (4 * (i : ℚ) + 1) ^ 2 = (4 * (j : ℚ) + 3) ^ 2 := by linarith
  have h2 : (4 * (i : ℤ) + 1) ^ 2 = (4 * (j : ℤ) + 3) ^ 2 := by exact_mod_cast h1
  have h3 : (4 * (i : ℤ) + 1) = (4 * (j : ℤ) + 3) ∨
      (4 * (i : ℤ) + 1) = -(4 * (j : ℤ) + 3) := sq_eq_sq_iff_eq_or_eq_neg.mp h2
  omega

end OMA.Proof_mo_325886_R1_H2

theorem OMA.solution : OMA.R_mo_325886_R1.H2 := by
  intro M q
  open OMA.Proof_mo_325886_R1_H2 in
  let w (n : ℕ) : ℚ := ∏ k ∈ Finset.range n, (2 * (k : ℚ) + 1) / (2 * (k + 1))
  let u (i : ℕ) : ℚ := i + 1 / 4
  let v (j : ℕ) : ℚ := j + 3 / 4
  let row (i : ℕ) : ℚ := w i * u i
  let col (j : ℕ) : ℚ := (2 * j + 1 : ℚ) * w j
  let A : Matrix (Fin M) (Fin M) ℝ := fun i j =>
    ((row i.val * col j.val / (u i.val ^ 2 - v j.val ^ 2) : ℚ) : ℝ) * q ^ (i.val + j.val + 1)
  let vand (f : ℕ → ℚ) (s : Finset ℕ) := ∏ i ∈ s, ∏ j ∈ s.filter (i < ·), (f j - f i)
  let weight (r c : Finset ℕ) : ℚ := if r.card = c.card then
    ((∏ i ∈ r, row i) * (∏ j ∈ c, col j) *
      vand (fun i => u i ^ 2) r * vand (fun j => v j ^ 2) c /
      (∏ i ∈ r, ∏ j ∈ c, (u i ^ 2 - v j ^ 2))) ^ 2 else 0
  let term (s : Finset ℕ × Finset ℕ) : ℝ :=
    (weight s.1 s.2 : ℝ) * q ^ (2 * (s.1.card + s.1.sum id + s.2.sum id))
  change (1 + A.transpose * A).det =
    ∑ s ∈ (Finset.range M).powerset ×ˢ (Finset.range M).powerset, term s
  rw [det_one_add (A.transpose * A)]
  simp_rw [cauchy_binet_gram A]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  let liftSet : Finset (Fin M) → Finset ℕ := fun s => s.map ⟨Fin.val, Fin.val_injective⟩
  refine Finset.sum_bij (fun (p : Finset (Fin M) × Finset (Fin M)) _ => (liftSet p.1, liftSet p.2))
    ?_ ?_ ?_ ?_
  · intro p _
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
    refine ⟨?_, ?_⟩ <;> intro x hx
    · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_range.mpr i.isLt
    · obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_range.mpr j.isLt
  · intro p₁ _ p₂ _ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    have hinj : Function.Injective liftSet := by
      intro s₁ s₂ hs
      ext i
      have := congrArg (fun t => i.val ∈ t) hs
      simpa [liftSet] using this
    exact Prod.ext (hinj h1) (hinj h2)
  · intro s hs
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hs
    let r : Finset (Fin M) := Finset.univ.filter (fun i : Fin M => i.val ∈ s.1)
    let c : Finset (Fin M) := Finset.univ.filter (fun j : Fin M => j.val ∈ s.2)
    refine ⟨(r, c), Finset.mem_univ _, Prod.ext ?_ ?_⟩
    · ext x
      simp only [liftSet, r, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hx; exact ⟨⟨x, Finset.mem_range.mp (hs.1 hx)⟩, hx, rfl⟩
    · ext x
      simp only [liftSet, c, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro hx; exact ⟨⟨x, Finset.mem_range.mp (hs.2 hx)⟩, hx, rfl⟩
  · rintro ⟨r, c⟩ _
    dsimp only [minorDetSq, term, weight]
    have hr_card : (liftSet r).card = r.card := Finset.card_map _
    have hc_card : (liftSet c).card = c.card := Finset.card_map _
    by_cases hrc : r.card = c.card
    · have hrc' : (liftSet r).card = (liftSet c).card := by omega
      rw [dif_pos hrc, if_pos hrc']
      set k := c.card
      let embR : Fin k ↪o Fin M := r.orderEmbOfFin hrc
      let embC : Fin k ↪o Fin M := c.orderEmbOfFin rfl
      let x : Fin k → ℚ := fun i => u (embR i).val ^ 2
      let y : Fin k → ℚ := fun j => v (embC j).val ^ 2
      let Dr : Matrix (Fin k) (Fin k) ℝ :=
        Matrix.diagonal (fun i => ((row (embR i).val : ℚ) : ℝ) * q ^ (embR i).val)
      let Dc : Matrix (Fin k) (Fin k) ℝ :=
        Matrix.diagonal (fun j => ((col (embC j).val : ℚ) : ℝ) * q ^ ((embC j).val + 1))
      let Cq : Matrix (Fin k) (Fin k) ℚ := Matrix.of fun i j => (x i - y j)⁻¹
      have hfac : A.submatrix embR embC = Dr * Cq.map ((↑) : ℚ → ℝ) * Dc := by
        ext i j
        rw [Matrix.submatrix_apply]
        simp only [A, Dr, Dc, Cq, Matrix.mul_apply, Matrix.diagonal_apply,
          Matrix.map_apply, Matrix.of_apply, mul_ite, ite_mul, mul_zero, zero_mul,
          Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, x, y]
        rw [Rat.cast_div, Rat.cast_mul, Rat.cast_inv, div_eq_mul_inv, pow_add, pow_add, pow_one]
        ring
      have hdet :
          (A.submatrix embR embC).det ^ 2 =
            (((∏ i : Fin k, row (embR i).val) * (∏ j : Fin k, col (embC j).val) *
              vandFin k x * vandFin k y /
              (∏ i : Fin k, ∏ j : Fin k, (x i - y j))) ^ 2 : ℚ) *
              q ^ (2 * (k + (∑ i : Fin k, (embR i).val) + (∑ j : Fin k, (embC j).val))) := by
        have hmap_det : (Cq.map ((↑) : ℚ → ℝ)).det = (Cq.det : ℝ) := by
          simpa [RingHom.mapMatrix_apply] using (RingHom.map_det (Rat.castHom ℝ) Cq).symm
        rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
          hmap_det, mul_pow, mul_pow, ← Rat.cast_pow]
        have hcauchy := cauchy_det_sq k x y (fun i j => u_sq_ne_v_sq (embR i).val (embC j).val)
        rw [show Cq.det ^ 2 = (vandFin k x * vandFin k y /
            ∏ i : Fin k, ∏ j : Fin k, (x i - y j)) ^ 2 from hcauchy]
        simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
          Rat.cast_pow, Rat.cast_div, Rat.cast_mul, Rat.cast_prod]
        rw [mul_pow, mul_pow]
        have hexp :
            (∑ i : Fin k, (embR i).val) * 2 + ((∑ j : Fin k, (embC j).val) + k) * 2 =
              2 * (k + (∑ i : Fin k, (embR i).val) + (∑ j : Fin k, (embC j).val)) := by ring
        rw [show (∏ i : Fin k, ((row (embR i).val : ℚ) : ℝ)) ^ 2 *
            (q ^ ∑ i : Fin k, (embR i).val) ^ 2 *
            (((vandFin k x : ℝ) * (vandFin k y : ℝ) /
              ∏ i : Fin k, ∏ j : Fin k, ((x i - y j : ℚ) : ℝ)) ^ 2) *
            ((∏ j : Fin k, ((col (embC j).val : ℚ) : ℝ)) ^ 2 *
              (q ^ ((∑ j : Fin k, (embC j).val) + k)) ^ 2) =
            ((∏ i : Fin k, ((row (embR i).val : ℚ) : ℝ)) *
              (∏ j : Fin k, ((col (embC j).val : ℚ) : ℝ)) *
              (vandFin k x : ℝ) * (vandFin k y : ℝ) /
              ∏ i : Fin k, ∏ j : Fin k, ((x i - y j : ℚ) : ℝ)) ^ 2 *
              ((q ^ ∑ i : Fin k, (embR i).val) ^ 2 *
                (q ^ ((∑ j : Fin k, (embC j).val) + k)) ^ 2) by ring]
        rw [← pow_mul, ← pow_mul, ← pow_add, hexp]
      rw [hdet]
      have hprod_emb : ∀ (s : Finset (Fin M)) (hs : s.card = k) (g : ℕ → ℚ),
          (∏ i : Fin k, g (s.orderEmbOfFin hs i).val) = ∏ a ∈ liftSet s, g a := by
        intro s hs g
        refine Finset.prod_bij (fun (i : Fin k) _ => (s.orderEmbOfFin hs i).val) ?_ ?_ ?_ ?_
        · intro i _
          exact Finset.mem_map.mpr ⟨s.orderEmbOfFin hs i, Finset.orderEmbOfFin_mem s hs i, rfl⟩
        · intro i₁ _ i₂ _ h
          exact (s.orderEmbOfFin hs).injective (Fin.ext h)
        · intro a ha
          obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp ha
          have hy' : y ∈ Set.range (s.orderEmbOfFin hs) := by
            rw [Finset.range_orderEmbOfFin s hs]; exact hy
          obtain ⟨i, rfl⟩ := hy'
          exact ⟨i, Finset.mem_univ i, rfl⟩
        · intro _ _; rfl
      have hsum_emb : ∀ (s : Finset (Fin M)) (hs : s.card = k),
          (∑ i : Fin k, (s.orderEmbOfFin hs i).val) = (liftSet s).sum id := by
        intro s hs
        refine Finset.sum_bij (fun (i : Fin k) _ => (s.orderEmbOfFin hs i).val) ?_ ?_ ?_ ?_
        · intro i _
          exact Finset.mem_map.mpr ⟨s.orderEmbOfFin hs i, Finset.orderEmbOfFin_mem s hs i, rfl⟩
        · intro i₁ _ i₂ _ h
          exact (s.orderEmbOfFin hs).injective (Fin.ext h)
        · intro a ha
          obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp ha
          have hy' : y ∈ Set.range (s.orderEmbOfFin hs) := by
            rw [Finset.range_orderEmbOfFin s hs]; exact hy
          obtain ⟨i, rfl⟩ := hy'
          exact ⟨i, Finset.mem_univ i, rfl⟩
        · intro _ _; rfl
      have hprod_row : (∏ i : Fin k, row (embR i).val) = ∏ a ∈ liftSet r, row a :=
        hprod_emb r hrc row
      have hprod_col : (∏ j : Fin k, col (embC j).val) = ∏ b ∈ liftSet c, col b :=
        hprod_emb c rfl col
      have hprod_den :
          (∏ i : Fin k, ∏ j : Fin k, (x i - y j)) =
            ∏ a ∈ liftSet r, ∏ b ∈ liftSet c, (u a ^ 2 - v b ^ 2) := by
        have hinner : ∀ i : Fin k,
            (∏ j : Fin k, (x i - y j)) = ∏ b ∈ liftSet c, (u (embR i).val ^ 2 - v b ^ 2) :=
          fun i => hprod_emb c rfl (fun b => u (embR i).val ^ 2 - v b ^ 2)
        simp_rw [hinner]
        exact hprod_emb r hrc (fun a => ∏ b ∈ liftSet c, (u a ^ 2 - v b ^ 2))
      have hvx : vandFin k x = vand (fun a => u a ^ 2) (liftSet r) :=
        vand_emb_eq (fun a => u a ^ 2) r hrc
      have hvy : vandFin k y = vand (fun b => v b ^ 2) (liftSet c) :=
        vand_emb_eq (fun b => v b ^ 2) c rfl
      have hsr : (∑ i : Fin k, (embR i).val) = (liftSet r).sum id := hsum_emb r hrc
      have hsc : (∑ j : Fin k, (embC j).val) = (liftSet c).sum id := hsum_emb c rfl
      rw [hprod_row, hprod_col, hprod_den, hvx, hvy, hsr, hsc, ← hrc, ← hr_card]
    · have hrc' : (liftSet r).card ≠ (liftSet c).card := by omega
      rw [dif_neg hrc, if_neg hrc']
      simp
