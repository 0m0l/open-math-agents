import FormalConjectures.ErdosProblems.«999»

open MeasureTheory Finset

theorem OMA.solution : type_of% @Erdos999.erdos_999.variants.easy_direction := by
  intro f _ hae hsum
  let B : Set ℝ := Set.Ioo (1 / 4) (3 / 4)
  have hle (q : ℕ) : volume (B ∩ {x | 0 < q ∧ ∃ p : ℤ, Int.gcd p q = 1 ∧ |x - p / q| < f q / q}) ≤
      ENNReal.ofReal (2 * ((q.totient : ℝ) * f q / q)) := by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp
    · have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.2 hq
      rcases le_or_gt (1 / 4) (f q / q) with hr | hr
      · exact (measure_mono Set.inter_subset_left).trans <|
          Real.volume_Ioo.trans_le <| ENNReal.ofReal_le_ofReal (by rw [mul_div_assoc]; nlinarith)
      · refine (measure_mono (t := ⋃ j ∈ (range q).filter q.Coprime,
            Metric.ball ((j : ℝ) / q) (f q / q)) ?_).trans <|
          (measure_biUnion_finset_le _ _).trans_eq ?_
        · rintro x ⟨⟨hx1, hx2⟩, _, p, hg, hd⟩
          have hqR : (0 : ℝ) < q := by positivity
          have hab := abs_lt.1 hd
          lift p to ℕ using by exact_mod_cast ((div_pos_iff_of_pos_right hqR).1 (by linarith : (0 : ℝ) < p / q)).le
          exact Set.mem_biUnion (mem_filter.2 ⟨mem_range.2 (by exact_mod_cast (div_lt_one hqR).1 (by push_cast at hab; linarith : (p : ℝ) / q < 1)),
            by simpa [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm] using hg⟩) (by simpa [Real.dist_eq] using hd)
        · simp only [Real.volume_ball, sum_const, nsmul_eq_mul, ← Nat.totient_eq_card_coprime,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; ring
  have hB : ∀ᵐ x, x ∉ B :=
    (hae.and (ae_finite_setOfPred_mem (ne_top_of_le_ne_top (hsum.mul_left 2).tsum_ofReal_ne_top
      (ENNReal.tsum_le_tsum hle)))).mono fun x ⟨hx, h⟩ hB => hx (h.subset fun q hq => ⟨hB, hq⟩)
  simp [ae_iff] at hB
  norm_num [B, Real.volume_Ioo] at hB
