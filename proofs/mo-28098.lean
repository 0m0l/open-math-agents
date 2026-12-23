import OMAStatements.S_mo_28098

open OMA.S_mo_28098
open Filter Polynomial

namespace OMA.P_mo_28098

lemma abs_le_of_mem {l u t : ℝ} (ht : t ∈ Set.Icc l u) : |t| ≤ |l| + |u| := by
  obtain ⟨h1, h2⟩ := ht
  exact abs_le.mpr ⟨by linarith [neg_abs_le l, abs_nonneg u], by linarith [le_abs_self u, abs_nonneg l]⟩

lemma key_bound (N t : ℝ) (hN : 0 < N) (ht : |t| ≤ N) :
    ‖((N : ℂ) / Complex.I) * (Complex.exp (Complex.I * (t : ℂ) / (N : ℂ)) - 1) - (t : ℂ)‖
      ≤ t ^ 2 / N := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  set x : ℂ := Complex.I * (t : ℂ) / (N : ℂ) with hxdef
  have hx : ‖x‖ = |t| / N := by
    rw [hxdef, norm_div, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hN, one_mul]
  have hx1 : ‖x‖ ≤ 1 := by
    rw [hx, div_le_one hN]; exact ht
  have heq : ((N : ℂ) / Complex.I) * (Complex.exp x - 1) - (t : ℂ)
      = ((N : ℂ) / Complex.I) * (Complex.exp x - 1 - x) := by
    rw [hxdef]; field_simp
  rw [heq, norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hN, div_one]
  calc N * ‖Complex.exp x - 1 - x‖ ≤ N * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_sub_id_le hx1) hN.le
    _ = t ^ 2 / N := by
        rw [hx, div_pow, sq_abs]; field_simp

theorem approx {m : ℕ} (q : Fin m → Polynomial ℂ) (a : Fin m → ℝ) (l u : ℝ) :
    ∃ c : ℕ → (k : Fin m) → Fin ((q k).natDegree + 1) → ℂ,
      TendstoUniformlyOn
        (fun n t => ∑ k, ∑ j : Fin ((q k).natDegree + 1),
          c n k j * planeWave (a k + (j.val : ℝ) / ((n : ℝ) + 1)) t)
        (amplitude q a) atTop (Set.Icc l u) := by
  set M : ℝ := |l| + |u| with hM
  have hM0 : 0 ≤ M := by positivity
  let G : ℕ → ℝ → ℂ := fun n t =>
    ((((n : ℝ) + 1 : ℝ) : ℂ) / Complex.I) *
      (Complex.exp (Complex.I * (t : ℂ) / (((n : ℝ) + 1 : ℝ) : ℂ)) - 1)
  let P : ℕ → Fin m → Polynomial ℂ := fun n k =>
    (q k).comp (C ((((n : ℝ) + 1 : ℝ) : ℂ) / Complex.I) * (X - C 1))
  refine ⟨fun n k j => (P n k).coeff j.val, ?_⟩
  let g : ℂ × ℝ → ℂ := fun p => ∑ k, (q k).eval p.1 * planeWave (a k) p.2
  have hident : ∀ n t, (∑ k, ∑ j : Fin ((q k).natDegree + 1),
      (P n k).coeff j.val * planeWave (a k + (j.val : ℝ) / ((n : ℝ) + 1)) t) = g (G n t, t) := by
    intro n t
    refine Finset.sum_congr rfl fun k _ => ?_
    have hdeg : (P n k).natDegree < (q k).natDegree + 1 := by
      have h1 := natDegree_comp_le (p := q k)
        (q := C ((((n : ℝ) + 1 : ℝ) : ℂ) / Complex.I) * (X - C 1))
      have h2 : (C ((((n : ℝ) + 1 : ℝ) : ℂ) / Complex.I) * (X - C (1 : ℂ))).natDegree ≤ 1 :=
        (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_sub_C])
      have h3 := Nat.mul_le_mul_left (q k).natDegree h2
      simp only [P]
      omega
    have hw : ∀ j : ℕ, planeWave (a k + (j : ℝ) / ((n : ℝ) + 1)) t
        = Complex.exp (Complex.I * (t : ℂ) / (((n : ℝ) + 1 : ℝ) : ℂ)) ^ j * planeWave (a k) t := by
      intro j
      unfold planeWave
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp only [hw]
    have hfin := Fin.sum_univ_eq_sum_range
      (fun j => (P n k).coeff j *
        Complex.exp (Complex.I * (t : ℂ) / (((n : ℝ) + 1 : ℝ) : ℂ)) ^ j) ((q k).natDegree + 1)
    simp only [← mul_assoc]
    rw [← Finset.sum_mul, hfin, ← eval_eq_sum_range' hdeg]
    simp [P, G, eval_comp]
  have hfun : (fun n t => ∑ k, ∑ j : Fin ((q k).natDegree + 1),
      (P n k).coeff j.val * planeWave (a k + (j.val : ℝ) / ((n : ℝ) + 1)) t)
      = fun n t => g (G n t, t) := by
    funext n t; exact hident n t
  rw [hfun]
  set s : Set (ℂ × ℝ) := Metric.closedBall (0 : ℂ) (M + 1) ×ˢ Set.Icc l u with hs
  have hcont : Continuous g := by
    refine continuous_finset_sum _ fun k _ => ?_
    refine ((q k).continuous.comp continuous_fst).mul ?_
    unfold planeWave
    exact Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))
  have hg : UniformContinuousOn g s :=
    ((isCompact_closedBall _ _).prod isCompact_Icc).uniformContinuousOn_of_continuous
      hcont.continuousOn
  -- uniform convergence of G
  have hev : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc l u,
      ‖G n t - (t : ℂ)‖ < ε ∧ ‖G n t - (t : ℂ)‖ ≤ 1 := by
    intro ε hε
    obtain ⟨N0, hN0⟩ := exists_nat_gt (M ^ 2 / ε + M ^ 2 + M + 1)
    filter_upwards [eventually_ge_atTop N0] with n hn t ht
    have htM := abs_le_of_mem ht
    have hn' : (N0 : ℝ) ≤ n := by exact_mod_cast hn
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hle : |t| ≤ (n : ℝ) + 1 := by nlinarith [sq_nonneg M, div_nonneg (sq_nonneg M) hε.le]
    have hb := key_bound ((n : ℝ) + 1) t hpos hle
    have ht2 : t ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg t) htM 2
    have hb2 : t ^ 2 / ((n : ℝ) + 1) ≤ M ^ 2 / ((n : ℝ) + 1) :=
      div_le_div_of_nonneg_right ht2 hpos.le
    refine ⟨lt_of_le_of_lt (hb.trans hb2) ?_, (hb.trans hb2).trans ?_⟩
    · rw [div_lt_iff₀ hpos]
      have h1 : M ^ 2 / ε < (n : ℝ) + 1 := by nlinarith [sq_nonneg M]
      rw [div_lt_iff₀ hε] at h1
      linarith
    · rw [div_le_one hpos]; nlinarith [div_nonneg (sq_nonneg M) hε.le]
  have hT : TendstoUniformlyOn (fun n t => (G n t, t)) (fun t => ((t : ℂ), t)) atTop
      (Set.Icc l u) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hev ε hε] with n hn t ht
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm, norm_sub_rev]
    exact (hn t ht).1
  have hF : ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc l u, (G n t, t) ∈ s := by
    filter_upwards [hev 1 one_pos] with n hn t ht
    refine ⟨?_, ht⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := norm_sub_norm_le (G n t) (t : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    linarith [(hn t ht).2, abs_le_of_mem ht]
  have hf : ∀ t ∈ Set.Icc l u, ((t : ℂ), t) ∈ s := by
    intro t ht
    refine ⟨?_, ht⟩
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    linarith [abs_le_of_mem ht]
  exact hg.comp_tendstoUniformlyOn_eventually hF hf hT

end OMA.P_mo_28098

theorem OMA.solution : type_of% @OMA.S_mo_28098.main := by
  intro m q a l u
  have part1 := OMA.P_mo_28098.approx q a l u
  refine ⟨part1, ?_⟩
  intro E hE A hA D hH B hB hEB t0 ht0
  obtain ⟨c, hc⟩ := part1
  have hK : 0 ≤ A ^ D := pow_nonneg hA D
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ : ℝ := ε / (A ^ D + 1) with hδdef
  have hδ : 0 < δ := by positivity
  rw [Metric.tendstoUniformlyOn_iff] at hc
  obtain ⟨n, hn⟩ := (hc δ hδ).exists
  let cc : ((k : Fin m) × Fin ((q k).natDegree + 1)) → ℂ := fun i => c n i.1 i.2
  let bb : ((k : Fin m) × Fin ((q k).natDegree + 1)) → ℝ :=
    fun i => a i.1 + (i.2.val : ℝ) / ((n : ℝ) + 1)
  have hsum : ∀ t, ∑ i, cc i * planeWave (bb i) t = ∑ k, ∑ j : Fin ((q k).natDegree + 1),
      c n k j * planeWave (a k + (j.val : ℝ) / ((n : ℝ) + 1)) t := by
    intro t
    exact Fintype.sum_sigma (fun i => cc i * planeWave (bb i) t)
  have hclose : ∀ t ∈ Set.Icc l u,
      ‖∑ i, cc i * planeWave (bb i) t - amplitude q a t‖ < δ := by
    intro t ht
    rw [hsum, ← dist_eq_norm, dist_comm]
    exact hn t ht
  have h1 := hH cc bb (B + δ) (by positivity) (fun t ht => by
    have h2 := norm_sub_norm_le (∑ i, cc i * planeWave (bb i) t) (amplitude q a t)
    linarith [hclose t (hE ht), hEB t ht]) t0 ht0
  have h3 := norm_sub_norm_le (amplitude q a t0) (∑ i, cc i * planeWave (bb i) t0)
  rw [norm_sub_rev] at h3
  have h4 := hclose t0 ht0
  have h5 : A ^ D * (B + δ) + δ = A ^ D * B + ε := by
    rw [hδdef]; field_simp; ring
  nlinarith
