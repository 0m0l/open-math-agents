import OMAStatements.S_arxiv_2606_28850
import Mathlib

open OMA.S_arxiv_2606_28850

private lemma turning_div_sq {a b c p t : ℝ} (ht : 0 < t) :
    turning a b c p t / t ^ (2 : ℕ) =
      -a / t ^ (2 : ℕ) - c / 4 + t ^ (2 : ℕ) / 16 + (2 * b / (p + 2)) * t ^ (p - 2) := by
  have ht2 : t ^ (2 : ℕ) ≠ 0 := pow_ne_zero 2 ht.ne'
  have hrpow : t ^ p / t ^ (2 : ℕ) = t ^ (p - 2) := by
    rw [← Real.rpow_natCast t 2, Nat.cast_ofNat, ← Real.rpow_sub ht]
  unfold turning
  rw [add_div, add_div, sub_div]
  have h1 : c / 4 * t ^ (2 : ℕ) / t ^ (2 : ℕ) = c / 4 := by field_simp
  have h2 : t ^ (4 : ℕ) / 16 / t ^ (2 : ℕ) = t ^ (2 : ℕ) / 16 := by field_simp
  have h3 : 2 * b / (p + 2) * t ^ p / t ^ (2 : ℕ) = 2 * b / (p + 2) * t ^ (p - 2) := by
    rw [mul_div_assoc, hrpow]
  rw [h1, h2, h3]

private lemma turning_strictMono {a b c p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 4 ≤ p)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (h12 : t₁ < t₂) :
    turning a b c p t₁ / t₁ ^ (2 : ℕ) < turning a b c p t₂ / t₂ ^ (2 : ℕ) := by
  have ht₂ : 0 < t₂ := ht₁.trans h12
  rw [turning_div_sq ht₁, turning_div_sq ht₂]
  have hsq : t₁ ^ (2 : ℕ) < t₂ ^ (2 : ℕ) := by nlinarith
  have hsq_pos1 : 0 < t₁ ^ (2 : ℕ) := pow_pos ht₁ 2
  have hsq_pos2 : 0 < t₂ ^ (2 : ℕ) := pow_pos ht₂ 2
  have hterm1 : -a / t₁ ^ (2 : ℕ) ≤ -a / t₂ ^ (2 : ℕ) := by
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left ha hsq_pos1 hsq.le
  have hterm3 : t₁ ^ (2 : ℕ) / 16 < t₂ ^ (2 : ℕ) / 16 := by linarith
  have hterm4 : (2 * b / (p + 2)) * t₁ ^ (p - 2) ≤ (2 * b / (p + 2)) * t₂ ^ (p - 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Real.rpow_le_rpow ht₁.le h12.le (by linarith)
  linarith

private lemma exists_neg_turning {a b c p : ℝ} (hb : 0 ≤ b) (hp : 4 ≤ p)
    (hcond : 0 < a ∨ (a = 0 ∧ 0 < c)) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ turning a b c p t₀ < 0 := by
  rcases hcond with ha | ⟨rfl, hc⟩
  · set M : ℝ := |c| / 4 + 1 / 16 + 2 * b / (p + 2) + 1
    have hM : 0 < M := by positivity
    set t₀ : ℝ := min 1 (a / (2 * M))
    have ht₀_pos : 0 < t₀ := lt_min one_pos (div_pos ha (by positivity))
    have ht₀_le1 : t₀ ≤ 1 := min_le_left _ _
    have ht₀_leM : t₀ ≤ a / (2 * M) := min_le_right _ _
    have hsq : t₀ ^ (2 : ℕ) ≤ t₀ := by nlinarith
    have h4 : t₀ ^ (4 : ℕ) ≤ t₀ := by nlinarith
    have hp_le : t₀ ^ p ≤ t₀ := by
      have h1 : t₀ ^ p ≤ t₀ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge ht₀_pos ht₀_le1 (by linarith)
      simpa using h1
    have hc_bound : -(c / 4 * t₀ ^ (2 : ℕ)) ≤ |c| / 4 * t₀ := by
      have hle : -c ≤ |c| := neg_le_abs c
      have h0 : 0 ≤ t₀ ^ (2 : ℕ) := sq_nonneg t₀
      have h1 : -(c / 4 * t₀ ^ (2 : ℕ)) ≤ |c| / 4 * t₀ ^ (2 : ℕ) := by nlinarith
      have h2 : |c| / 4 * t₀ ^ (2 : ℕ) ≤ |c| / 4 * t₀ := by
        exact mul_le_mul_of_nonneg_left hsq (by positivity)
      linarith
    have h4_bound : t₀ ^ (4 : ℕ) / 16 ≤ 1 / 16 * t₀ := by linarith
    have hp_bound : (2 * b / (p + 2)) * t₀ ^ p ≤ (2 * b / (p + 2)) * t₀ :=
      mul_le_mul_of_nonneg_left hp_le (by positivity)
    have hM_bound : (|c| / 4 + 1 / 16 + 2 * b / (p + 2)) * t₀ ≤ a / 2 := by
      have h1 : M * t₀ ≤ M * (a / (2 * M)) := mul_le_mul_of_nonneg_left ht₀_leM hM.le
      have h2 : M * (a / (2 * M)) = a / 2 := by
        have hM_ne : M ≠ 0 := hM.ne'
        field_simp
      have h3 : (|c| / 4 + 1 / 16 + 2 * b / (p + 2)) * t₀ ≤ M * t₀ := by
        dsimp only [M]
        nlinarith
      linarith
    refine ⟨t₀, ht₀_pos, ?_⟩
    unfold turning
    have hsum : (|c| / 4 + 1 / 16 + 2 * b / (p + 2)) * t₀ =
        |c| / 4 * t₀ + 1 / 16 * t₀ + 2 * b / (p + 2) * t₀ := by ring
    linarith
  · set M : ℝ := 1 / 16 + 2 * b / (p + 2) + 1
    have hM : 0 < M := by positivity
    set t₀ : ℝ := min 1 (c / (8 * M))
    have ht₀_pos : 0 < t₀ := lt_min one_pos (div_pos hc (by positivity))
    have ht₀_le1 : t₀ ≤ 1 := min_le_left _ _
    have ht₀_leM : t₀ ≤ c / (8 * M) := min_le_right _ _
    have hp2 : t₀ ^ (p - 2) ≤ t₀ := by
      have h1 : t₀ ^ (p - 2) ≤ t₀ ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge ht₀_pos ht₀_le1 (by linarith)
      simpa using h1
    have hsq : t₀ ^ (2 : ℕ) ≤ t₀ := by nlinarith
    have hM_bound : (1 / 16 + 2 * b / (p + 2)) * t₀ ≤ c / 8 := by
      have h1 : M * t₀ ≤ M * (c / (8 * M)) := mul_le_mul_of_nonneg_left ht₀_leM hM.le
      have h2 : M * (c / (8 * M)) = c / 8 := by
        have hM_ne : M ≠ 0 := hM.ne'
        field_simp
      have h3 : (1 / 16 + 2 * b / (p + 2)) * t₀ ≤ M * t₀ := by
        dsimp only [M]
        nlinarith
      linarith
    have hinner : -c / 4 + t₀ ^ (2 : ℕ) / 16 + (2 * b / (p + 2)) * t₀ ^ (p - 2) ≤ -c / 8 := by
      have h1 : t₀ ^ (2 : ℕ) / 16 ≤ 1 / 16 * t₀ := by linarith
      have h2 : (2 * b / (p + 2)) * t₀ ^ (p - 2) ≤ (2 * b / (p + 2)) * t₀ :=
        mul_le_mul_of_nonneg_left hp2 (by positivity)
      have hsum : (1 / 16 + 2 * b / (p + 2)) * t₀ = 1 / 16 * t₀ + 2 * b / (p + 2) * t₀ := by ring
      linarith
    have hdiv : turning 0 b c p t₀ / t₀ ^ (2 : ℕ) < 0 := by
      rw [turning_div_sq ht₀_pos]
      simp only [neg_zero, zero_div, zero_sub]
      linarith
    have hsq_pos : 0 < t₀ ^ (2 : ℕ) := pow_pos ht₀_pos 2
    refine ⟨t₀, ht₀_pos, ?_⟩
    have hmul : turning 0 b c p t₀ =
        (turning 0 b c p t₀ / t₀ ^ (2 : ℕ)) * t₀ ^ (2 : ℕ) := by
      have hsq_ne : t₀ ^ (2 : ℕ) ≠ 0 := hsq_pos.ne'
      field_simp
    rw [hmul]
    exact mul_neg_of_neg_of_pos hdiv hsq_pos

private lemma exists_pos_turning {a b c p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 4 ≤ p) (t₀ : ℝ) :
    ∃ t₁ : ℝ, t₀ < t₁ ∧ 0 < turning a b c p t₁ := by
  set t₁ : ℝ := max (t₀ + 1) (4 * (|c| + a + 2))
  have ht₁_ge1 : 4 * (|c| + a + 2) ≤ t₁ := le_max_right _ _
  have ht₁_gt : t₀ < t₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have ht₁_pos : 0 < t₁ := by linarith [abs_nonneg c]
  have ht₁_ge_one : 1 ≤ t₁ := by linarith [abs_nonneg c]
  have hsq_ge_one : 1 ≤ t₁ ^ (2 : ℕ) := by nlinarith
  have hsq_bound : 16 * (|c| + a + 2) ≤ t₁ ^ (2 : ℕ) := by
    have h1 : (4 * (|c| + a + 2)) ^ (2 : ℕ) ≤ t₁ ^ (2 : ℕ) := by nlinarith [abs_nonneg c]
    have h2 : 16 * (|c| + a + 2) ≤ (4 * (|c| + a + 2)) ^ (2 : ℕ) := by
      nlinarith [abs_nonneg c]
    linarith
  have hdiv16 : |c| / 4 + a + 2 ≤ t₁ ^ (2 : ℕ) / 16 := by linarith [abs_nonneg c]
  have h4_bound : t₁ ^ (2 : ℕ) * (a + 2) ≤ t₁ ^ (4 : ℕ) / 16 - |c| / 4 * t₁ ^ (2 : ℕ) := by
    have h0 : 0 ≤ t₁ ^ (2 : ℕ) := sq_nonneg t₁
    have h1 : t₁ ^ (2 : ℕ) * (a + 2) ≤ t₁ ^ (2 : ℕ) * (t₁ ^ (2 : ℕ) / 16 - |c| / 4) := by
      exact mul_le_mul_of_nonneg_left (by linarith) h0
    have h2 : t₁ ^ (2 : ℕ) * (t₁ ^ (2 : ℕ) / 16 - |c| / 4) =
        t₁ ^ (4 : ℕ) / 16 - |c| / 4 * t₁ ^ (2 : ℕ) := by ring
    linarith
  have hca : -a - c / 4 * t₁ ^ (2 : ℕ) + t₁ ^ (4 : ℕ) / 16 ≥ 2 := by
    have hc_le : c ≤ |c| := le_abs_self c
    have h0 : 0 ≤ t₁ ^ (2 : ℕ) := sq_nonneg t₁
    have h1 : c / 4 * t₁ ^ (2 : ℕ) ≤ |c| / 4 * t₁ ^ (2 : ℕ) := by nlinarith
    have h2 : t₁ ^ (2 : ℕ) * (a + 2) ≥ 1 * (a + 2) := by nlinarith
    linarith
  have hp_nonneg : 0 ≤ (2 * b / (p + 2)) * t₁ ^ p := by
    refine mul_nonneg (by positivity) (Real.rpow_nonneg ht₁_pos.le _)
  refine ⟨t₁, ht₁_gt, ?_⟩
  unfold turning
  linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_28850.main := by
  intro ω c b p hb hp hcond
  dsimp only
  set a : ℝ := ω - c ^ (2 : ℕ) / 4
  have ha : 0 ≤ a := by
    rcases hcond with h | ⟨h, _, _⟩
    · exact h.le
    · exact h.symm.le
  have hcond' : 0 < a ∨ (a = 0 ∧ 0 < c) := by
    rcases hcond with h | ⟨h1, _, h3⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, h3⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨t₀, ht₀_pos, ht₀_neg⟩ := exists_neg_turning hb hp hcond'
    obtain ⟨t₁, ht₀₁, ht₁_pos⟩ := exists_pos_turning ha hb hp t₀
    have hcont : ContinuousOn (turning a b c p) (Set.Icc t₀ t₁) := by
      unfold turning
      refine (((continuousOn_const.sub (continuousOn_const.mul (continuousOn_pow 2))).add
        ((continuousOn_pow 4).div_const 16)).add ?_)
      refine continuousOn_const.mul ?_
      refine ContinuousOn.rpow_const continuousOn_id fun t ht => ?_
      left
      exact (lt_of_lt_of_le ht₀_pos ht.1).ne'
    have h0 : (0 : ℝ) ∈ Set.Icc (turning a b c p t₀) (turning a b c p t₁) :=
      ⟨ht₀_neg.le, ht₁_pos.le⟩
    obtain ⟨k, hk_mem, hk_eq⟩ := intermediate_value_Icc ht₀₁.le hcont h0
    have hk_pos : 0 < k := lt_of_lt_of_le ht₀_pos hk_mem.1
    refine ⟨k, ⟨hk_pos, hk_eq⟩, ?_⟩
    intro k' ⟨hk'_pos, hk'_eq⟩
    rcases lt_trichotomy k' k with hlt | heq | hgt
    · have hmono := turning_strictMono ha hb hp hk'_pos hlt (c := c) (b := b) (p := p)
      rw [hk'_eq, hk_eq, zero_div, zero_div] at hmono
      linarith
    · exact heq
    · have hmono := turning_strictMono ha hb hp hk_pos hgt (c := c) (b := b) (p := p)
      rw [hk'_eq, hk_eq, zero_div, zero_div] at hmono
      linarith
  · intro k hk_pos hk_eq
    have hp2_ne : p + 2 ≠ 0 := by linarith
    have hrpow : k ^ (p + 1) = k ^ p * k := by
      rw [Real.rpow_add hk_pos, Real.rpow_one]
    have hdiff : reaction a b c p k - 2 * k * turning a b c p k =
        a * k + k ^ (5 : ℕ) / 16 + b * ((p - 2) / (p + 2)) * k ^ p * k := by
      unfold reaction turning
      rw [hrpow]
      field_simp
      ring
    rw [hk_eq, mul_zero, sub_zero] at hdiff
    rw [hdiff]
    have h1 : 0 ≤ a * k := mul_nonneg ha hk_pos.le
    have h2 : 0 < k ^ (5 : ℕ) / 16 := by positivity
    have h3 : 0 ≤ b * ((p - 2) / (p + 2)) * k ^ p * k := by
      have hp_nonneg : 0 ≤ k ^ p := Real.rpow_nonneg hk_pos.le p
      have hfrac : 0 ≤ (p - 2) / (p + 2) := div_nonneg (by linarith) (by linarith)
      positivity
    linarith
