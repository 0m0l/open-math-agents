import OMAReductions.R_arxiv_2511_03668_R2
import Mathlib

theorem OMA.solution : OMA.R_arxiv_2511_03668_R2.H2 := by
  intro d V _ _ p D hcard hdiag hoff hexist
  dsimp only
  let I := {i : V // i ≠ p}
  let M : ℝ → Matrix I I ℝ := fun t =>
    Matrix.of (fun i j : I => (D t i.val p + D t j.val p - D t i.val j.val) / 2)
  have hcardI : d + 1 ≤ Fintype.card I := by
    have h1 : Fintype.card I = Fintype.card V - Fintype.card {i : V // i = p} :=
      Fintype.card_subtype_compl (fun i : V => i = p)
    have h2 : Fintype.card {i : V // i = p} = 1 := Fintype.card_unique
    omega
  obtain ⟨x, b, t₀, hb, ht₀_pos, ht₀_lt, hD₀⟩ := hexist
  have hdist_sq : ∀ u w : EuclideanSpace ℝ (Fin d),
      dist u w ^ 2 = ∑ k : Fin d, (u k - w k) ^ 2 := by
    intro u w
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.dist_eq, sq_abs]
  let A : Matrix I (Fin d) ℝ := Matrix.of (fun i k => (x i.val k - x p k) / b)
  have hM₀ : M t₀ = A * A.conjTranspose := by
    ext i j
    simp only [M, A, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial]
    rw [hD₀ i.val p, hD₀ j.val p, hD₀ i.val j.val]
    have hdiv : ∀ u w : EuclideanSpace ℝ (Fin d),
        (dist u w / b) ^ 2 = ∑ k : Fin d, ((u k - w k) / b) ^ 2 := by
      intro u w
      rw [div_pow, hdist_sq u w, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [div_pow]
    rw [hdiv (x i.val) (x p), hdiv (x j.val) (x p), hdiv (x i.val) (x j.val)]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hpsd₀ : (M t₀).PosSemidef := by
    rw [hM₀]
    exact Matrix.posSemidef_self_mul_conjTranspose A
  have hrank₀ : (M t₀).rank ≤ d := by
    rw [hM₀]
    calc
      (A * A.conjTranspose).rank ≤ A.rank := Matrix.rank_mul_le_left A A.conjTranspose
      _ ≤ Module.finrank ℝ (Fin d → ℝ) := LinearMap.finrank_range_le A.mulVecLin
      _ = d := Module.finrank_fin_fun ℝ
  have hno_lt : ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ < t₂ → t₂ < 1 →
      (M t₁).PosSemidef → ¬ ((M t₂).rank ≤ d) := by
    intro t₁ t₂ _ ht₁₂ ht₂ hpsd₁ hrank₂
    have h1t₁ : 0 < 1 - t₁ := by linarith
    have h1t₂ : 0 < 1 - t₂ := by linarith
    have ht₂₁ : 0 < t₂ - t₁ := by linarith
    let lam : ℝ := (1 - t₂) / (1 - t₁)
    have hlam_pos : 0 < lam := div_pos h1t₂ h1t₁
    have h1lam : 1 - lam = (t₂ - t₁) / (1 - t₁) := by
      dsimp only [lam]
      field_simp [h1t₁.ne']
      ring
    have h1lam_pos : 0 < 1 - lam := by
      rw [h1lam]
      exact div_pos ht₂₁ h1t₁
    have hD_aff : ∀ i j : V, D t₂ i j = lam * D t₁ i j + (1 - lam) * D 1 i j := by
      intro i j
      by_cases hij : i = j
      · subst hij
        rw [hdiag, hdiag, hdiag]
        ring
      · rcases hoff i j hij with hvar | hconst
        · rw [hvar t₂, hvar t₁, hvar 1]
          dsimp only [lam]
          field_simp [h1t₁.ne']
          ring
        · rw [hconst t₂, hconst t₁, hconst 1]
          ring
    have hM_aff : M t₂ = lam • M t₁ + (1 - lam) • M 1 := by
      ext i j
      simp only [M, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      rw [hD_aff i.val p, hD_aff j.val p, hD_aff i.val j.val]
      ring
    have hD1_ne : ∀ u w : V, u ≠ w → D 1 u w = 1 := by
      intro u w huw
      rcases hoff u w huw with hvar | hconst
      · exact hvar 1
      · exact hconst 1
    have hM1_entry : ∀ i j : I, M 1 i j = (1 / 2 : ℝ) + if i = j then (1 / 2 : ℝ) else 0 := by
      intro i j
      simp only [M, Matrix.of_apply]
      rw [hD1_ne i.val p i.property, hD1_ne j.val p j.property]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, hdiag]
        norm_num
      · rw [if_neg hij, hD1_ne i.val j.val (fun h => hij (Subtype.ext h))]
        norm_num
    have hM1_pos : ∀ v : I → ℝ, v ≠ 0 → 0 < dotProduct v ((M 1).mulVec v) := by
      intro v hv
      have hquad : dotProduct v ((M 1).mulVec v) =
          (1 / 2 : ℝ) * (∑ i : I, v i) ^ 2 + (1 / 2 : ℝ) * ∑ i : I, (v i) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec]
        have hrow : ∀ i : I, (∑ j : I, M 1 i j * v j) =
            (1 / 2 : ℝ) * (∑ j : I, v j) + (1 / 2 : ℝ) * v i := by
          intro i
          simp_rw [hM1_entry i, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          simp [ite_mul, zero_mul]
        simp_rw [hrow, mul_add, Finset.sum_add_distrib]
        have h1 : (∑ i : I, v i * ((1 / 2 : ℝ) * ∑ j : I, v j)) =
            (1 / 2 : ℝ) * (∑ i : I, v i) ^ 2 := by
          rw [← Finset.sum_mul]
          ring
        have h2 : (∑ i : I, v i * ((1 / 2 : ℝ) * v i)) =
            (1 / 2 : ℝ) * ∑ i : I, (v i) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        rw [h1, h2]
      rw [hquad]
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : I, v i₀ ≠ 0 := Function.ne_iff.mp hv
      have hsq_pos : 0 < (v i₀) ^ 2 := sq_pos_of_ne_zero hi₀
      have hsum_pos : 0 < ∑ i : I, (v i) ^ 2 :=
        lt_of_lt_of_le hsq_pos (Finset.single_le_sum (fun i _ => sq_nonneg (v i)) (Finset.mem_univ i₀))
      have hsq_nonneg : 0 ≤ (∑ i : I, v i) ^ 2 := sq_nonneg _
      linarith
    have hinj : Function.Injective (M t₂).mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      by_contra hvnz
      have hmul0 : (M t₂).mulVec v = 0 := by
        simpa [Matrix.mulVecLin_apply] using hv
      have hq0 : dotProduct v ((M t₂).mulVec v) = 0 := by
        rw [hmul0, dotProduct_zero]
      have hq_pos : 0 < dotProduct v ((M t₂).mulVec v) := by
        rw [hM_aff, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
          dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        have h1 : 0 ≤ dotProduct v ((M t₁).mulVec v) := by
          simpa using hpsd₁.dotProduct_mulVec_nonneg v
        have h2 : 0 < dotProduct v ((M 1).mulVec v) := hM1_pos v hvnz
        nlinarith
      linarith
    have hrank_eq : (M t₂).rank = Fintype.card I := by
      unfold Matrix.rank
      rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi_fintype]
      simp
    omega
  refine ⟨t₀, ⟨ht₀_pos, ht₀_lt, hpsd₀, hrank₀⟩, ?_⟩
  rintro t ⟨ht_pos, ht_lt, hpsd, hrank⟩
  rcases lt_trichotomy t t₀ with hlt | rfl | hgt
  · exact (hno_lt t t₀ ht_pos hlt ht₀_lt hpsd hrank₀).elim
  · rfl
  · exact (hno_lt t₀ t ht₀_pos hgt ht_lt hpsd₀ hrank).elim
