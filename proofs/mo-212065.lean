import OMAStatements.S_mo_212065

open OMA.S_mo_212065

theorem OMA.solution : type_of% @OMA.S_mo_212065.main := by
  intro eigen h_nonneg
  have h_one_le : ∀ k, 1 ≤ 1 + eigen k := fun k => by linarith [h_nonneg k]
  have h_one_pos : ∀ k, 0 < 1 + eigen k := fun k => by linarith [h_nonneg k]
  have h_half_nonneg : ∀ k, 0 ≤ (1 + eigen k) ^ ((1 : ℝ) / 2) := fun k =>
    Real.rpow_nonneg (h_one_pos k).le _
  have h_part2 :
      ∀ u v : ℕ → ℝ, HasOrder eigen (1 / 2) u → HasOrder eigen (1 / 2) v →
        Summable (fun k => |Real.sqrt (eigen k) * (u k * v k)|) ∧
        |weakRootPair eigen u v| ≤ orderNorm eigen (1 / 2) u * orderNorm eigen (1 / 2) v := by
    intro u v hu hv
    set p : ℕ → ℝ := fun k => Real.sqrt ((1 + eigen k) ^ ((1 : ℝ) / 2) * (u k) ^ 2)
    set q : ℕ → ℝ := fun k => Real.sqrt ((1 + eigen k) ^ ((1 : ℝ) / 2) * (v k) ^ 2)
    have hp_sq : ∀ k, (p k) ^ 2 = (1 + eigen k) ^ ((1 : ℝ) / 2) * (u k) ^ 2 := fun k =>
      Real.sq_sqrt (mul_nonneg (h_half_nonneg k) (sq_nonneg (u k)))
    have hq_sq : ∀ k, (q k) ^ 2 = (1 + eigen k) ^ ((1 : ℝ) / 2) * (v k) ^ 2 := fun k =>
      Real.sq_sqrt (mul_nonneg (h_half_nonneg k) (sq_nonneg (v k)))
    have hp_summ : Summable (fun k => (p k) ^ 2) := by
      simpa only [HasOrder, hp_sq] using hu
    have hq_summ : Summable (fun k => (q k) ^ 2) := by
      simpa only [HasOrder, hq_sq] using hv
    have hpq_le_amgm : ∀ k, p k * q k ≤ ((p k) ^ 2 + (q k) ^ 2) / 2 := fun k => by
      nlinarith [sq_nonneg (p k - q k)]
    have hpq_summ : Summable (fun k => p k * q k) :=
      Summable.of_nonneg_of_le
        (fun k => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        hpq_le_amgm
        ((hp_summ.add hq_summ).div_const 2)
    have h_term_le : ∀ k, |Real.sqrt (eigen k) * (u k * v k)| ≤ p k * q k := by
      intro k
      have h_mul : p k * q k = Real.sqrt (1 + eigen k) * |u k * v k| := by
        dsimp only [p, q]
        rw [← Real.sqrt_mul (mul_nonneg (h_half_nonneg k) (sq_nonneg (u k)))]
        have h_eq :
            ((1 + eigen k) ^ ((1 : ℝ) / 2) * (u k) ^ 2) *
              ((1 + eigen k) ^ ((1 : ℝ) / 2) * (v k) ^ 2) =
            (1 + eigen k) * (u k * v k) ^ 2 := by
          have h_sq_half :
              (1 + eigen k) ^ ((1 : ℝ) / 2) * (1 + eigen k) ^ ((1 : ℝ) / 2) = 1 + eigen k := by
            rw [← Real.rpow_add (h_one_pos k)]
            norm_num
          calc
            ((1 + eigen k) ^ ((1 : ℝ) / 2) * (u k) ^ 2) *
                ((1 + eigen k) ^ ((1 : ℝ) / 2) * (v k) ^ 2)
              = ((1 + eigen k) ^ ((1 : ℝ) / 2) * (1 + eigen k) ^ ((1 : ℝ) / 2)) *
                  ((u k) ^ 2 * (v k) ^ 2) := by ring
            _ = (1 + eigen k) * (u k * v k) ^ 2 := by rw [h_sq_half]; ring
        rw [h_eq, Real.sqrt_mul (h_one_pos k).le, Real.sqrt_sq_eq_abs]
      rw [h_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (by linarith [h_nonneg k])) (abs_nonneg _)
    have h_abs_summ : Summable (fun k => |Real.sqrt (eigen k) * (u k * v k)|) :=
      Summable.of_nonneg_of_le (fun k => abs_nonneg _) h_term_le hpq_summ
    refine ⟨h_abs_summ, ?_⟩
    have h_raw_summ : Summable (fun k => Real.sqrt (eigen k) * (u k * v k)) :=
      Summable.of_abs h_abs_summ
    have h_step1 :
        |weakRootPair eigen u v| ≤ ∑' k, |Real.sqrt (eigen k) * (u k * v k)| := by
      unfold weakRootPair
      exact abs_le.mpr
        ⟨by
          have h1 := Summable.tsum_le_tsum (fun k => neg_abs_le (Real.sqrt (eigen k) * (u k * v k)))
            h_abs_summ.neg h_raw_summ
          rwa [tsum_neg] at h1,
         Summable.tsum_le_tsum (fun k => le_abs_self (Real.sqrt (eigen k) * (u k * v k)))
           h_raw_summ h_abs_summ⟩
    have h_step2 : ∑' k, |Real.sqrt (eigen k) * (u k * v k)| ≤ ∑' k, p k * q k :=
      Summable.tsum_le_tsum h_term_le h_abs_summ hpq_summ
    set A : ℝ := ∑' k, (p k) ^ 2
    set B : ℝ := ∑' k, (q k) ^ 2
    set C : ℝ := ∑' k, p k * q k
    have hA_nn : 0 ≤ A := tsum_nonneg (fun k => sq_nonneg _)
    have hB_nn : 0 ≤ B := tsum_nonneg (fun k => sq_nonneg _)
    have hC_nn : 0 ≤ C := tsum_nonneg (fun k => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have h_quad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := by
      intro t
      have h_eq :
          (fun k => (t * p k - q k) ^ 2) =
          (fun k => (t ^ 2 * (p k) ^ 2 + (-2 * t) * (p k * q k)) + (q k) ^ 2) := by
        funext k; ring
      have h_nn : 0 ≤ ∑' k, (t * p k - q k) ^ 2 := tsum_nonneg (fun k => sq_nonneg _)
      rw [h_eq,
        Summable.tsum_add ((hp_summ.mul_left _).add (hpq_summ.mul_left _)) hq_summ,
        Summable.tsum_add (hp_summ.mul_left _) (hpq_summ.mul_left _),
        tsum_mul_left, tsum_mul_left] at h_nn
      linarith
    have h_cs_sq : C ^ 2 ≤ A * B := by
      by_cases hA : A = 0
      · have hp_zero : ∀ k, (p k) ^ 2 = 0 := by
          intro k
          have h_le : (p k) ^ 2 ≤ A :=
            Summable.le_tsum hp_summ k (fun j _ => sq_nonneg (p j))
          linarith [sq_nonneg (p k)]
        have hC_zero : C = 0 := by
          change ∑' k, p k * q k = 0
          have : ∀ k, p k * q k = 0 := fun k => by
            have hk : p k = 0 := sq_eq_zero_iff.mp (hp_zero k)
            simp [hk]
          simp [this]
        rw [hC_zero, hA]
        norm_num
      · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA)
        have hq := h_quad (C / A)
        have hq' : 0 ≤ A * B - C ^ 2 := by
          have := mul_le_mul_of_nonneg_left hq hA_pos.le
          field_simp [hA] at this
          linarith
        linarith
    have h_step3 : C ≤ Real.sqrt A * Real.sqrt B := by
      rw [← Real.sqrt_mul hA_nn]
      exact Real.le_sqrt_of_sq_le h_cs_sq
    have hA_eq : A = ∑' k, (1 + eigen k) ^ ((1 : ℝ) / 2) * (u k) ^ 2 := by
      change ∑' k, (p k) ^ 2 = _
      exact tsum_congr hp_sq
    have hB_eq : B = ∑' k, (1 + eigen k) ^ ((1 : ℝ) / 2) * (v k) ^ 2 := by
      change ∑' k, (q k) ^ 2 = _
      exact tsum_congr hq_sq
    calc
      |weakRootPair eigen u v| ≤ ∑' k, |Real.sqrt (eigen k) * (u k * v k)| := h_step1
      _ ≤ C := h_step2
      _ ≤ Real.sqrt A * Real.sqrt B := h_step3
      _ = orderNorm eigen (1 / 2) u * orderNorm eigen (1 / 2) v := by
        unfold orderNorm
        rw [hA_eq, hB_eq]
  refine ⟨?_, h_part2, ?_⟩
  · intro u hu
    have h_sq_eq : ∀ k, (rootImage eigen u k) ^ 2 = eigen k * (u k) ^ 2 := fun k => by
      unfold rootImage
      rw [mul_pow, Real.sq_sqrt (h_nonneg k)]
    have h_ord_eq : ∀ k, (1 + eigen k) ^ (1 : ℝ) * (u k) ^ 2 = (u k) ^ 2 + eigen k * (u k) ^ 2 :=
      fun k => by rw [Real.rpow_one]; ring
    constructor
    · intro h_root
      unfold HasOrder
      have h_add : Summable (fun k => (u k) ^ 2 + eigen k * (u k) ^ 2) :=
        hu.add (by simpa only [h_sq_eq] using h_root)
      simpa only [h_ord_eq] using h_add
    · intro h_ord
      unfold HasOrder at h_ord
      have h_sub : Summable (fun k => ((1 + eigen k) ^ (1 : ℝ) * (u k) ^ 2) - (u k) ^ 2) :=
        h_ord.sub hu
      have h_eq :
          (fun k => ((1 + eigen k) ^ (1 : ℝ) * (u k) ^ 2) - (u k) ^ 2) =
          (fun k => (rootImage eigen u k) ^ 2) := by
        funext k
        rw [h_ord_eq k, h_sq_eq k]
        ring
      rwa [h_eq] at h_sub
  · intro u v hu hv
    have hu_half : HasOrder eigen (1 / 2) u := by
      unfold HasOrder at hu ⊢
      exact Summable.of_nonneg_of_le
        (fun k => mul_nonneg (h_half_nonneg k) (sq_nonneg (u k)))
        (fun k => mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le (h_one_le k) (by norm_num))
          (sq_nonneg (u k)))
        hu
    have h_abs := (h_part2 u v hu_half hv).1
    have h_eq : ∀ k, rootImage eigen u k * v k = Real.sqrt (eigen k) * (u k * v k) := by
      intro k
      unfold rootImage
      ring
    refine ⟨?_, ?_⟩
    · simpa only [h_eq] using h_abs
    · unfold weakRootPair
      simp only [h_eq]
