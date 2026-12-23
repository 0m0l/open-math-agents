import OMAStatements.S_mo_409010
import Mathlib

theorem OMA.mo409010_key (w : ℂ) (u : ℝ) (h : ∀ a : ℂ, ‖a‖ ≤ 1 → u < (a * w).re) :
    ‖w‖ < -u := by
  by_cases hw : w = 0
  · have := h 0 (by simp)
    simp [hw] at this ⊢
    linarith
  · have hn : (0 : ℝ) < ‖w‖ := norm_pos_iff.mpr hw
    have ha : ‖-(starRingEnd ℂ w) / (‖w‖ : ℂ)‖ ≤ 1 := by
      rw [norm_div, norm_neg, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hn, div_self hn.ne']
    have := h _ ha
    have e : -(starRingEnd ℂ w) / (‖w‖ : ℂ) * w = -(‖w‖ : ℂ) := by
      have h2 : (starRingEnd ℂ w) * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hc : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
      rw [h2]
      push_cast
      ring
    rw [e] at this
    simp at this
    linarith

open scoped Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_409010.main := by
  intro X _ _ _ _ _ _ T B f hTb hTc hTk hBc hBcv hBb hBa hf hfB ε hε
  rcases T.eq_empty_or_nonempty with hT0 | hTne
  · refine ⟨0, fun x _ => by simp, fun x hx => by simp [hT0] at hx⟩
  have h0T : (0 : X) ∈ T := hTb.zero_mem hTne
  have h0B : (0 : X) ∈ B := hBa.zero_mem
  obtain ⟨M, hM⟩ := hTk.exists_bound_of_continuousOn hf
  set M' : ℝ := max M 0 with hM'
  have hM'0 : 0 ≤ M' := le_max_right _ _
  have hfM : ∀ t ∈ T, ‖f t‖ ≤ M' := fun t ht => (hM t ht).trans (le_max_left _ _)
  set δ : ℝ := ε / (2 * (M' + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  set r : ℝ := 2 / ε with hr
  have hr0 : 0 < r := by positivity
  let L : X →ₗ[ℂ] X × ℂ := (r : ℂ) • (LinearMap.id.prod f)
  have hL : ∀ t, L t = ((r : ℂ) • t, (r : ℂ) * f t) := fun t => rfl
  set K : Set (X × ℂ) := L '' T with hK
  have hKk : IsCompact K := by
    refine hTk.image_of_continuousOn ?_
    have : ContinuousOn (fun t : X => ((r : ℂ) • t, (r : ℂ) * f t)) T :=
      (continuousOn_const.smul continuousOn_id).prodMk (continuousOn_const.mul hf)
    exact this.congr (fun t _ => hL t)
  have hKc : Convex ℝ K := hTc.linear_image (L.restrictScalars ℝ)
  set Q : Set (X × ℂ) := K + B ×ˢ ({0} : Set ℂ) with hQ
  have hQc : IsClosed Q := (hBc.prod isClosed_singleton).add_left_of_isCompact hKk
  have hQv : Convex ℝ Q := hKc.add (hBcv.prod (convex_singleton 0))
  have hmem : ∀ t ∈ T, ∀ b ∈ B, ((r : ℂ) • t + b, (r : ℂ) * f t) ∈ Q := by
    intro t ht b hb
    refine ⟨L t, ⟨t, ht, rfl⟩, (b, 0), ⟨hb, rfl⟩, ?_⟩
    rw [hL]; simp
  have hp : ((0 : X), ((1 + δ : ℝ) : ℂ)) ∉ Q := by
    rintro ⟨k, ⟨t, ht, rfl⟩, ⟨b, z⟩, ⟨hb, hz⟩, he⟩
    simp only [Set.mem_singleton_iff] at hz
    subst hz
    rw [hL] at he
    simp only [Prod.mk_add_mk, add_zero, Prod.mk.injEq] at he
    have h1 : f ((r : ℂ) • t + b) = 0 := by rw [he.1, map_zero]
    rw [map_add, map_smul, smul_eq_mul, he.2] at h1
    have h2 : f b = -((1 + δ : ℝ) : ℂ) := by linear_combination h1
    have := hfB b hb
    rw [h2, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at this
    linarith
  obtain ⟨Λ, u, hpu, hQu⟩ := RCLike.geometric_hahn_banach_point_closed (𝕜 := ℂ) hQv hQc hp
  have hdec : ∀ x : X, ∀ z : ℂ, Λ (x, z) = Λ (x, 0) + z * Λ (0, 1) := by
    intro x z
    have : (x, z) = (x, (0 : ℂ)) + z • ((0 : X), (1 : ℂ)) := by simp
    rw [this, map_add, map_smul, smul_eq_mul]
  set lam : ℂ := Λ (0, 1) with hlam
  have hu0 : u < 0 := by
    have h00 : ((0 : X), (0 : ℂ)) ∈ Q := by simpa using hmem 0 h0T 0 h0B
    have := hQu _ h00
    rw [Prod.mk_zero_zero, map_zero] at this
    simpa using this
  have hplam : (((1 + δ : ℝ) : ℂ) * lam).re < u := by
    rw [hdec, Prod.mk_zero_zero, map_zero] at hpu; simpa using hpu
  have hlamre : (1 + δ) * (-lam.re) > -u := by
    rw [Complex.re_ofReal_mul] at hplam; linarith
  have hlamn : (1 + δ) * ‖lam‖ > -u := by
    have := (neg_le_abs lam.re).trans (Complex.abs_re_le_norm lam)
    nlinarith
  have hlampos : 0 < ‖lam‖ := by nlinarith
  have hlam0 : lam ≠ 0 := norm_pos_iff.mp hlampos
  -- bound on B
  have hBb' : ∀ b ∈ B, ‖Λ (b, 0)‖ < -u := by
    intro b hb
    apply OMA.mo409010_key
    intro a ha
    have hab : a • b ∈ B := hBb.smul_mem ha hb
    have := hQu _ (hmem 0 h0T _ hab)
    have e : ((r : ℂ) • (0 : X) + a • b, (r : ℂ) * f 0) = a • (b, (0 : ℂ)) := by simp
    rw [e, map_smul, smul_eq_mul] at this
    exact this
  have hTb' : ∀ t ∈ T, ‖Λ (t, f t)‖ < -u / r := by
    intro t ht
    have : ‖(r : ℂ) * Λ (t, f t)‖ < -u := by
      apply OMA.mo409010_key
      intro a ha
      have hat : a • t ∈ T := hTb.smul_mem ha ht
      have := hQu _ (hmem _ hat 0 h0B)
      have e : ((r : ℂ) • (a • t) + 0, (r : ℂ) * f (a • t)) = (a * r) • (t, f t) := by
        simp only [add_zero, map_smul, smul_eq_mul, Prod.smul_mk]
        refine Prod.ext ?_ ?_
        · simp [smul_smul, mul_comm]
        · simp; ring
      rw [e, map_smul, smul_eq_mul] at this
      simpa [mul_assoc] using this
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0] at this
    rw [lt_div_iff₀ hr0]; linarith
  set c : ℂ := -(((1 + δ : ℝ) : ℂ) * lam)⁻¹ with hc
  refine ⟨c • (Λ.comp (ContinuousLinearMap.inl ℂ X ℂ)), ?_, ?_⟩
  · intro b hb
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, smul_eq_mul]
    rw [hc, norm_mul, norm_neg, norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    have := hBb' b hb
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  · intro t ht
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, smul_eq_mul]
    have hd := hdec t (f t)
    have h1c : (((1 + δ : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast (show (1 + δ) ≠ 0 by linarith)
    have e : f t - c * Λ (t, 0) =
        (((1 + δ : ℝ) : ℂ) * lam)⁻¹ * Λ (t, f t) + ((δ : ℂ) / ((1 + δ : ℝ) : ℂ)) * f t := by
      rw [hc, hd]
      field_simp
      push_cast
      ring
    rw [e]
    have hA : ‖(((1 + δ : ℝ) : ℂ) * lam)⁻¹ * Λ (t, f t)‖ ≤ 1 / r := by
      rw [norm_mul, norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith), inv_mul_le_iff₀ (by positivity)]
      have := hTb' t ht
      have h3 : -u / r ≤ (1 + δ) * ‖lam‖ * (1 / r) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_right hlamn.le (by positivity)
      linarith
    have hB2 : ‖((δ : ℂ) / ((1 + δ : ℝ) : ℂ)) * f t‖ ≤ δ * M' := by
      rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos hδ0, abs_of_pos (by linarith)]
      have h4 : δ / (1 + δ) ≤ δ := div_le_self hδ0.le (by linarith)
      exact mul_le_mul h4 (hfM t ht) (norm_nonneg _) hδ0.le
    have hfin : 1 / r + δ * M' < ε := by
      rw [hr, hδ]
      have : ε / (2 * (M' + 1)) * M' < ε / 2 := by
        rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have h5 : 1 / (2 / ε) = ε / 2 := by field_simp
      linarith
    calc _ ≤ _ := norm_add_le _ _
      _ < ε := by linarith

