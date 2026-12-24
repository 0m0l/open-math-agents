import OMAReductions.R_arxiv_2511_03668_R2

-- Credit: @qixingyiguan
open Matrix

private theorem anchored_gram {d : ℕ} {V : Type} [Fintype V] [DecidableEq V] (p : V)
    (x : V → EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (A : Matrix {i : V // i ≠ p} {i : V // i ≠ p} ℝ)
    (h : ∀ i j, A i j = ((dist (x i.val) (x p) / b)^2 +
      (dist (x j.val) (x p) / b)^2 - (dist (x i.val) (x j.val) / b)^2) / 2) :
    A.PosSemidef ∧ A.rank ≤ d := by
  classical
  let v := fun i : {i : V // i ≠ p} => b⁻¹ • (x i.val - x p)
  have he : A = Matrix.gram ℝ v := by
    ext i j
    rw [h, Matrix.gram_apply]
    dsimp only [v]
    rw [real_inner_smul_left, real_inner_smul_right,
      real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
      sub_sub_sub_cancel_right]
    simp only [dist_eq_norm, div_eq_mul_inv]
    ring
  rw [he]
  refine ⟨Matrix.posSemidef_gram ℝ v, ?_⟩
  rw [Matrix.gram_eq_conjTranspose_mul (EuclideanSpace.basisFun (Fin d) ℝ) v]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_le_card_width _).trans (by simp))

-- At the all-unit distance matrix the anchored Gram matrix is (I + J)/2.
private theorem endpoint_pd {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (h : ∀ i j, A i j = (1 + 1 - (if i = j then 0 else 1)) / 2) :
    A.PosDef := by
  let u := fun _ : ι => (1 : ℝ)
  have he : A = (1/2 : ℝ) • ((1 : Matrix ι ι ℝ) + vecMulVec u (star u)) := by
    ext i j
    rw [h]
    by_cases hij : i = j <;>
      norm_num [Matrix.smul_apply, Matrix.one_apply, hij, vecMulVec, u]
  rw [he]
  exact (Matrix.PosDef.one.add_posSemidef
    (Matrix.posSemidef_vecMulVec_self_star u)).smul (by norm_num : (0:ℝ) < 1/2)

theorem OMA.solution : OMA.R_arxiv_2511_03668_R2.H2 := by
  intro d V _ _ p D hn hz hD hreal
  obtain ⟨x,b,t,_,ht,ht1,hx⟩ := hreal
  let I := {i : V // i ≠ p}
  let M := fun s : ℝ => Matrix.of (fun i j : I =>
    (D s i.val p + D s j.val p - D s i.val j.val) / 2)
  have hcard : d < Fintype.card I := by
    change d < Fintype.card {i : V // ¬ i = p}
    rw [Fintype.card_subtype_compl (fun i => i = p), Fintype.card_subtype_eq]
    omega
  have hOne (i j : V) (h : i ≠ j) : D 1 i j = 1 := by
    rcases hD i j h with h' | h' <;> exact h' 1
  have hp : (M 1).PosDef := by
    apply endpoint_pd
    intro i j
    simp only [M, Matrix.of_apply, hOne _ _ i.property, hOne _ _ j.property]
    by_cases he : i = j
    · subst j; simp [hz]
    · rw [if_neg he, hOne _ _ (fun e => he (Subtype.ext e))]
  -- Every parameter strictly between a feasible parameter and 1 has full rank.
  have exclude (s r : ℝ) (hs : s < r) (hr : r < 1) (hps : (M s).PosSemidef)
      (hrk : (M r).rank ≤ d) : False := by
    have hden : 0 < 1 - s := by linarith
    let a := (r - s) / (1 - s)
    let c := (1 - r) / (1 - s)
    have ha : 0 < a := div_pos (sub_pos.mpr hs) hden
    have hc : 0 < c := div_pos (sub_pos.mpr hr) hden
    have affine (i j : V) : D r i j = a * D 1 i j + c * D s i j := by
      by_cases hij : i = j
      · subst j; simp [hz]
      rcases hD i j hij with h | h <;> simp only [h, a, c] <;>
        field_simp <;> ring
    have he : M r = a • M 1 + c • M s := by
      ext i j
      simp only [M, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        affine]
      ring
    have pd : (M r).PosDef := by
      rw [he]
      exact (hp.smul ha).add_posSemidef (hps.smul hc.le)
    rw [Matrix.rank_of_isUnit _ pd.isUnit] at hrk
    exact (not_le.mpr hcard) hrk
  have hG : (M t).PosSemidef ∧ (M t).rank ≤ d := by
    apply anchored_gram p x b
    intro i j
    simp only [M, Matrix.of_apply, hx]
  refine ⟨t, ⟨ht,ht1,hG⟩, ?_⟩
  rintro s ⟨_,hs1,hs,hr⟩
  exact le_antisymm (le_of_not_gt (fun h => exclude t s h hs1 hG.1 hr))
    (le_of_not_gt (fun h => exclude s t h ht1 hs hG.2))
