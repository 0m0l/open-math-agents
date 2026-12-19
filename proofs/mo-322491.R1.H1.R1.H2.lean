import OMAReductions.R_mo_322491_R1_H1_R1

open Real Set

private theorem gap_bound {x y θ C : ℝ}
    (hx : 1 ≤ x) (hxy : x ≤ y) (hθ : θ < 1) (hC : 0 ≤ C)
    (hgap : y - x ≤ C * x ^ θ) :
    ((y - x) / x) ^ 2 ≤
      (C / ((1 - θ) * (1 + C) ^ (θ - 2))) * (x ^ (θ - 1) - y ^ (θ - 1)) := by
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  have hxpos : 0 < x := by linarith
  have hk : 0 < 1 + C := by linarith
  have hscale : 0 < (1 - θ) * (1 + C) ^ (θ - 2) :=
    mul_pos (sub_pos.mpr hθ) (rpow_pos_of_pos hk _)
  have hy : y ≤ (1 + C) * x := by
    have h := mul_le_mul_of_nonneg_left (rpow_le_self_of_one_le hx hθ.le) hC
    linarith
  have hcont : ContinuousOn (fun z : ℝ => z ^ (θ - 1)) (Icc x y) := by
    intro z hz
    exact (continuousAt_rpow_const z _ (Or.inl (hxpos.trans_le hz.1).ne')).continuousWithinAt
  obtain ⟨z, hz, heq⟩ := exists_hasDerivAt_eq_slope
    (fun z : ℝ => z ^ (θ - 1)) (fun z => (θ - 1) * z ^ (θ - 1 - 1)) hlt hcont
    (fun z hz => hasDerivAt_rpow_const (Or.inl (hxpos.trans hz.1).ne'))
  have hdiff : x ^ (θ - 1) - y ^ (θ - 1) = (1 - θ) * z ^ (θ - 2) * (y - x) := by
    have he := (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp heq
    rw [show θ - 1 - 1 = θ - 2 by ring] at he
    calc
      x ^ (θ - 1) - y ^ (θ - 1) = -(y ^ (θ - 1) - x ^ (θ - 1)) := by ring
      _ = -((θ - 1) * z ^ (θ - 2) * (y - x)) := by rw [he]
      _ = _ := by ring
  have hzpow : (1 + C) ^ (θ - 2) * x ^ (θ - 2) ≤ z ^ (θ - 2) := by
    rw [← mul_rpow hk.le hxpos.le]
    exact rpow_le_rpow_of_nonpos (hxpos.trans hz.1) (hz.2.le.trans hy) (by linarith)
  have htelescope : ((1 - θ) * (1 + C) ^ (θ - 2)) * x ^ (θ - 2) * (y - x) ≤
      x ^ (θ - 1) - y ^ (θ - 1) := by
    rw [hdiff, mul_assoc (1 - θ)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hzpow (sub_pos.mpr hθ).le)
      (sub_nonneg.mpr hlt.le)
  calc
    ((y - x) / x) ^ 2 = (y - x) * (y - x) / x ^ 2 := by rw [div_pow, pow_two (y - x)]
    _ ≤ (y - x) * (C * x ^ θ) / x ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgap (sub_nonneg.mpr hlt.le)) (sq_nonneg x)
    _ = (C / ((1 - θ) * (1 + C) ^ (θ - 2))) *
        (((1 - θ) * (1 + C) ^ (θ - 2)) * x ^ (θ - 2) * (y - x)) := by
      rw [rpow_sub hxpos, rpow_two]
      field_simp [hxpos.ne', (sub_pos.mpr hθ).ne', (rpow_pos_of_pos hk (θ - 2)).ne']
      <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left htelescope (div_nonneg hC hscale.le)

theorem OMA.solution : OMA.R_mo_322491_R1_H1_R1.H2 := by
  intro p hp hmono θ C hθ hC hgap
  let M := C / ((1 - θ) * (1 + C) ^ (θ - 2))
  have hM : 0 ≤ M := by
    dsimp [M]
    exact div_nonneg hC (mul_nonneg (sub_pos.mpr hθ).le
      (rpow_pos_of_pos (by linarith) _).le)
  have hsum (N : ℕ) :
      (∑ n ∈ Finset.range N, ((p (n + 1) - p n) / p n) ^ 2) ≤
        M * (p 0 ^ (θ - 1) - p N ^ (θ - 1)) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      apply (add_le_add ih (gap_bound (hp N) (hmono (Nat.le_succ N)) hθ hC (hgap N))).trans
      change M * (p 0 ^ (θ - 1) - p N ^ (θ - 1)) +
        M * (p N ^ (θ - 1) - p (N + 1) ^ (θ - 1)) ≤ _
      ring_nf
      exact le_rfl
  apply summable_of_sum_range_le (c := M * p 0 ^ (θ - 1)) (fun n => sq_nonneg _)
  intro N
  exact (hsum N).trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (rpow_pos_of_pos (by linarith [hp N]) _).le) hM)
