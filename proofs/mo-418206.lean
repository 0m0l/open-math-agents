import OMAStatements.S_mo_418206

/-! The real Hilbert space ℓ²(ℕ) disproves the proposed equivalence. The
standard orthonormal sequence converges weakly to zero, while the squared
norm identity controls all separated weak nets in the unit ball. -/
open Filter OMA.S_mo_418206
open scoped Topology InnerProductSpace ENNReal

private abbrev H := lp (fun _ : ℕ => ℝ) 2

private lemma hilbert_control {t s : ℝ} (ht : 0 ≤ t) (hs : s < 1)
    (h : t^2 + (1-s)^2 = 1) : NetCondition (Metric.closedBall (0 : H) 1) t s := by
  intro I _ _ _ u x hu hw hd
  have hi := hw (innerSL ℝ x)
  have hi' : Tendsto (fun i => ⟪x,u i⟫_ℝ) atTop (𝓝 (‖x‖^2)) := by
    simpa [innerSL_apply_apply, real_inner_self_eq_norm_sq] using hi
  have ha : ∀ i, ⟪x,u i⟫_ℝ ≤ (1 + ‖x‖^2 - t^2)/2 := by
    intro i
    have hn : ‖u i‖ ≤ 1 := by simpa using hu i
    have he := norm_sub_sq_real (u i) x
    rw [real_inner_comm x (u i)] at he
    nlinarith [sq_le_sq' (by linarith [norm_nonneg (u i)] : -1 ≤ ‖u i‖) hn,
      sq_le_sq' (by linarith [hd i] : -‖u i-x‖ ≤ t) (hd i)]
  have := le_of_tendsto hi' (Eventually.of_forall ha)
  nlinarith [norm_nonneg x, sq_nonneg (‖x‖ - (1-s))]

private def e (i : ℕ) : H := lp.single 2 i (1 : ℝ)

private lemma weak_e (φ : H →L[ℝ] ℝ) : Tendsto (fun i => φ (e i)) atTop (𝓝 (φ 0)) := by
  obtain ⟨v, rfl⟩ := (InnerProductSpace.toDual ℝ H).surjective φ
  have hsum : Summable (fun i => ‖v i‖ ^ 2) := by
    convert! (lp.memℓp v).summable _
    · norm_cast
    · norm_num
  have ht := hsum.tendsto_atTop_zero.sqrt
  have hz : Tendsto (fun i => ‖v i‖) atTop (𝓝 0) := by simpa [Real.sqrt_sq_eq_abs] using ht
  simpa [e, InnerProductSpace.toDual_apply_apply, lp.inner_single_right, Real.inner_apply] using
    (tendsto_zero_iff_norm_tendsto_zero.mpr hz)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_418206.main) := by
  rintro ⟨b,a,hb,hb1,ha,h⟩
  obtain ⟨s, hs, hs'⟩ := exists_between (show 1/a < 1 by apply (div_lt_iff₀ (by linarith)).2; linarith)
  have ha0 : 0 < a := by linarith
  have hs0 : 0 < s := lt_trans (by positivity) hs
  let t := Real.sqrt (1-(1-s)^2)
  have hr : 0 < 1-(1-s)^2 := by nlinarith [mul_pos hs0 (show 0 < 2-s by linarith)]
  have ht : 0 < t := Real.sqrt_pos.2 hr
  have hsq : t^2 = 1-(1-s)^2 := Real.sq_sqrt hr.le
  have ht1 : t < 1 := by nlinarith [sq_pos_of_pos (show 0 < 1-s by linarith)]
  let B := Metric.closedBall (0 : H) 1
  have hh : closure (convexHull ℝ B) = B := by
    rw [(convex_closedBall (0:H) 1).convexHull_eq, Metric.isClosed_closedBall.closure_eq]
  have hk := (h H B (Set.Subset.rfl) hh t s ht ht1 hs0 hs').mp
    (hilbert_control ht.le hs' (by linarith))
  have hn (i) : ‖e i‖ = 1 := by simp [e, lp.norm_single (by norm_num : (0:ℝ≥0∞) < 2)]
  have h0 := hk ℕ e 0 (fun i => by simpa [B, hn i]) weak_e
    (fun i => by simpa [hn i] using (mul_le_one₀ hb1.le ht.le ht1.le))
  have has := (div_lt_iff₀ (show 0<a by linarith)).1 hs
  simp at h0
  nlinarith
