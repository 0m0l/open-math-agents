import OMAStatements.S_mo_362493

open OMA.S_mo_362493

private lemma mazurMap_sq (x : ℝ) : (mazurMap x) ^ 2 = |x| := by
  unfold mazurMap
  split_ifs <;> simp [Real.sq_sqrt (abs_nonneg x)]

private lemma abs_mazurInv (y : ℝ) : |mazurInv y| = y ^ 2 := by
  unfold mazurInv
  rw [abs_mul, abs_abs, ← sq, sq_abs]

private lemma mazurInv_mazurMap (x : ℝ) : mazurInv (mazurMap x) = x := by
  unfold mazurInv mazurMap
  split_ifs with hx
  · rw [one_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.mul_self_sqrt (abs_nonneg x),
      abs_of_nonneg hx]
  · push Not at hx
    rw [neg_one_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), neg_mul,
      Real.mul_self_sqrt (abs_nonneg x), abs_of_neg hx, neg_neg]

private lemma mazurMap_mazurInv (y : ℝ) : mazurMap (mazurInv y) = y := by
  unfold mazurMap mazurInv
  by_cases hy : 0 ≤ y
  · have hnonneg : 0 ≤ y * |y| := mul_nonneg hy (abs_nonneg y)
    rw [if_pos hnonneg, one_mul, abs_of_nonneg hnonneg, abs_of_nonneg hy, ← sq, Real.sqrt_sq hy]
  · push Not at hy
    have hneg : y * |y| < 0 := mul_neg_of_neg_of_pos hy (abs_pos.mpr hy.ne)
    rw [if_neg (not_le.mpr hneg), neg_one_mul, abs_mul, abs_abs, ← sq, sq_abs,
      Real.sqrt_sq_eq_abs, abs_of_neg hy, neg_neg]

private lemma mazurMap_sub_sq_le (a b : ℝ) : (mazurMap a - mazurMap b) ^ 2 ≤ 2 * |a - b| := by
  unfold mazurMap
  set sa := Real.sqrt |a|
  set sb := Real.sqrt |b|
  have hsa : 0 ≤ sa := Real.sqrt_nonneg _
  have hsb : 0 ≤ sb := Real.sqrt_nonneg _
  have ha2 : sa ^ 2 = |a| := Real.sq_sqrt (abs_nonneg a)
  have hb2 : sb ^ 2 = |b| := Real.sq_sqrt (abs_nonneg b)
  split_ifs with ha hb hb
  · have ha' : |a| = a := abs_of_nonneg ha
    have hb' : |b| = b := abs_of_nonneg hb
    rcases le_or_gt sa sb with h | h
    · have hab : |a - b| ≥ b - a := by rw [← abs_neg]; simpa using le_abs_self (b - a)
      nlinarith
    · have hab : |a - b| ≥ a - b := le_abs_self (a - b)
      nlinarith
  · push Not at hb
    have ha' : |a| = a := abs_of_nonneg ha
    have hb' : |b| = -b := abs_of_neg hb
    have hab : |a - b| = a - b := abs_of_nonneg (by linarith)
    nlinarith [sq_nonneg (sa - sb)]
  · push Not at ha
    have ha' : |a| = -a := abs_of_neg ha
    have hb' : |b| = b := abs_of_nonneg hb
    have hab : |a - b| = b - a := by rw [← abs_neg]; simpa using abs_of_nonneg (by linarith : 0 ≤ b - a)
    nlinarith [sq_nonneg (sa - sb)]
  · push Not at ha hb
    have ha' : |a| = -a := abs_of_neg ha
    have hb' : |b| = -b := abs_of_neg hb
    rcases le_or_gt sa sb with h | h
    · have hab : |a - b| ≥ a - b := le_abs_self (a - b)
      nlinarith
    · have hab : |a - b| ≥ b - a := by rw [← abs_neg]; simpa using le_abs_self (b - a)
      nlinarith

private lemma abs_mazurInv_sub_le (a b : ℝ) : |mazurInv a - mazurInv b| ≤ (|a| + |b|) * |a - b| := by
  unfold mazurInv
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · rw [abs_of_nonneg ha, abs_of_nonneg hb]
    have heq : a * a - b * b = (a + b) * (a - b) := by ring
    rw [heq, abs_mul, abs_of_nonneg (by linarith)]
  · push Not at hb
    rw [abs_of_nonneg ha, abs_of_neg hb]
    have hpos : 0 ≤ a * a - b * (-b) := by nlinarith
    rw [abs_of_nonneg hpos, abs_of_nonneg (by linarith : 0 ≤ a - b)]
    nlinarith
  · push Not at ha
    rw [abs_of_neg ha, abs_of_nonneg hb]
    have hneg : a * (-a) - b * b ≤ 0 := by nlinarith
    rw [abs_of_nonpos hneg, abs_of_nonpos (by linarith : a - b ≤ 0)]
    nlinarith
  · push Not at ha hb
    rw [abs_of_neg ha, abs_of_neg hb]
    have heq : a * (-a) - b * (-b) = (-a + -b) * (a - b) := by ring
    rw [heq, abs_mul, abs_of_nonneg (by linarith)]

private lemma abs_mazurInv_sub_amgm {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    |mazurInv a - mazurInv b| ≤ t * (a ^ 2 + b ^ 2) + (1 / (2 * t)) * (a - b) ^ 2 := by
  have h1 := abs_mazurInv_sub_le a b
  have h2 : (|a| + |b|) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    have : 0 ≤ (|a| - |b|) ^ 2 := sq_nonneg _
    have ha2 : |a| ^ 2 = a ^ 2 := sq_abs a
    have hb2 : |b| ^ 2 = b ^ 2 := sq_abs b
    nlinarith
  have h3 : (|a| + |b|) * |a - b| ≤ (t / 2) * (|a| + |b|) ^ 2 + (1 / (2 * t)) * |a - b| ^ 2 := by
    have hsq : 0 ≤ (t * (|a| + |b|) - |a - b|) ^ 2 := sq_nonneg _
    have h4 : ((|a| + |b|) * |a - b|) * (2 * t) ≤ t ^ 2 * (|a| + |b|) ^ 2 + |a - b| ^ 2 := by
      nlinarith
    have ht2 : 0 < 2 * t := by positivity
    have h5 := (le_div_iff₀ ht2).mpr h4
    have h6 : (t ^ 2 * (|a| + |b|) ^ 2 + |a - b| ^ 2) / (2 * t) =
        (t / 2) * (|a| + |b|) ^ 2 + (1 / (2 * t)) * |a - b| ^ 2 := by
      field_simp
    linarith
  have hsq_sub : |a - b| ^ 2 = (a - b) ^ 2 := sq_abs (a - b)
  rw [hsq_sub] at h3
  nlinarith

private lemma memℓp_one_iff (f : ℕ → ℝ) : Memℓp f 1 ↔ Summable (fun n => |f n|) := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
  simp [Real.norm_eq_abs]

private lemma memℓp_two_iff (g : ℕ → ℝ) : Memℓp g 2 ↔ Summable (fun n => (g n) ^ 2) := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  simp [Real.norm_eq_abs, sq_abs]

private lemma lp_one_norm (f : lp (fun _ : ℕ => ℝ) 1) : ‖f‖ = ∑' n, |(f : ℕ → ℝ) n| := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
  simp [Real.norm_eq_abs]

private lemma lp_two_norm_sq (g : lp (fun _ : ℕ => ℝ) 2) : ‖g‖ ^ 2 = ∑' n, ((g : ℕ → ℝ) n) ^ 2 := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  have h2 : (2 : ENNReal).toReal = (2 : ℝ) := by norm_num
  simp only [h2, Real.norm_eq_abs]
  have hpow : (fun n => |(g : ℕ → ℝ) n| ^ (2 : ℝ)) = fun n => ((g : ℕ → ℝ) n) ^ 2 := by
    funext n
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  rw [hpow]
  have hnn : 0 ≤ ∑' n, ((g : ℕ → ℝ) n) ^ 2 := tsum_nonneg fun _ => sq_nonneg _
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num

theorem OMA.solution : type_of% @OMA.S_mo_362493.main := by
  let toFun : lp (fun _ : ℕ => ℝ) 1 → lp (fun _ : ℕ => ℝ) 2 := fun f =>
    ⟨fun n => mazurMap ((f : ℕ → ℝ) n),
      (memℓp_two_iff _).mpr (by simpa [mazurMap_sq] using (memℓp_one_iff (f : ℕ → ℝ)).mp f.2)⟩
  let invFun : lp (fun _ : ℕ => ℝ) 2 → lp (fun _ : ℕ => ℝ) 1 := fun g =>
    ⟨fun n => mazurInv ((g : ℕ → ℝ) n),
      (memℓp_one_iff _).mpr (by simpa [abs_mazurInv] using (memℓp_two_iff (g : ℕ → ℝ)).mp g.2)⟩
  have hcont_to : Continuous toFun := by
    rw [Metric.continuous_iff]
    intro f ε hε
    refine ⟨ε ^ 2 / 2, by positivity, fun f' hf' => ?_⟩
    rw [dist_eq_norm] at hf' ⊢
    have hsum1 : Summable (fun n => |(f' : ℕ → ℝ) n - (f : ℕ → ℝ) n|) :=
      (memℓp_one_iff _).mp (f' - f).2
    have hsum2 : Summable (fun n => (mazurMap ((f' : ℕ → ℝ) n) - mazurMap ((f : ℕ → ℝ) n)) ^ 2) :=
      (memℓp_two_iff _).mp (toFun f' - toFun f).2
    have hsq : ‖toFun f' - toFun f‖ ^ 2 ≤ 2 * ‖f' - f‖ := by
      rw [lp_two_norm_sq, lp_one_norm]
      change ∑' n, (mazurMap ((f' : ℕ → ℝ) n) - mazurMap ((f : ℕ → ℝ) n)) ^ 2 ≤
        2 * ∑' n, |(f' : ℕ → ℝ) n - (f : ℕ → ℝ) n|
      rw [← tsum_mul_left]
      exact hsum2.tsum_le_tsum (fun n => mazurMap_sub_sq_le _ _) (hsum1.mul_left 2)
    have hlt : ‖toFun f' - toFun f‖ ^ 2 < ε ^ 2 := by linarith
    nlinarith [norm_nonneg (toFun f' - toFun f)]
  have hcont_inv : Continuous invFun := by
    rw [Metric.continuous_iff]
    intro g ε hε
    let B : ℝ := ‖g‖ ^ 2 + (‖g‖ + 1) ^ 2 + 1
    have hB : 0 < B := by positivity
    let t : ℝ := ε / (2 * B)
    have ht : 0 < t := by positivity
    let δ : ℝ := min 1 (Real.sqrt (t * ε))
    have hδ : 0 < δ := lt_min one_pos (Real.sqrt_pos.mpr (mul_pos ht hε))
    refine ⟨δ, hδ, fun g' hg' => ?_⟩
    rw [dist_eq_norm] at hg' ⊢
    have hlt1 : ‖g' - g‖ < 1 := lt_of_lt_of_le hg' (min_le_left _ _)
    have hlts : ‖g' - g‖ < Real.sqrt (t * ε) := lt_of_lt_of_le hg' (min_le_right _ _)
    have hg'_le : ‖g'‖ ≤ ‖g‖ + 1 := by
      have := norm_sub_norm_le g' g
      linarith
    have hsq_lt : ‖g' - g‖ ^ 2 < t * ε := by
      have hsq1 : ‖g' - g‖ ^ 2 < (Real.sqrt (t * ε)) ^ 2 :=
        sq_lt_sq' (by linarith [norm_nonneg (g' - g), Real.sqrt_nonneg (t * ε)]) hlts
      rwa [Real.sq_sqrt (by positivity)] at hsq1
    have hsum_g : Summable (fun n => ((g : ℕ → ℝ) n) ^ 2) := (memℓp_two_iff _).mp g.2
    have hsum_g' : Summable (fun n => ((g' : ℕ → ℝ) n) ^ 2) := (memℓp_two_iff _).mp g'.2
    have hsum_diff : Summable (fun n => ((g' : ℕ → ℝ) n - (g : ℕ → ℝ) n) ^ 2) :=
      (memℓp_two_iff _).mp (g' - g).2
    have hsum_lhs : Summable (fun n => |mazurInv ((g' : ℕ → ℝ) n) - mazurInv ((g : ℕ → ℝ) n)|) :=
      (memℓp_one_iff _).mp (invFun g' - invFun g).2
    have hbound : ‖invFun g' - invFun g‖ ≤
        t * (‖g'‖ ^ 2 + ‖g‖ ^ 2) + (1 / (2 * t)) * ‖g' - g‖ ^ 2 := by
      rw [lp_one_norm, lp_two_norm_sq g', lp_two_norm_sq g, lp_two_norm_sq (g' - g)]
      change ∑' n, |mazurInv ((g' : ℕ → ℝ) n) - mazurInv ((g : ℕ → ℝ) n)| ≤
        t * ((∑' n, ((g' : ℕ → ℝ) n) ^ 2) + (∑' n, ((g : ℕ → ℝ) n) ^ 2)) +
        (1 / (2 * t)) * ∑' n, ((g' : ℕ → ℝ) n - (g : ℕ → ℝ) n) ^ 2
      rw [← hsum_g'.tsum_add hsum_g, ← tsum_mul_left, ← tsum_mul_left,
        ← ((hsum_g'.add hsum_g).mul_left t).tsum_add (hsum_diff.mul_left (1 / (2 * t)))]
      exact hsum_lhs.tsum_le_tsum (fun n => abs_mazurInv_sub_amgm ht _ _)
        (((hsum_g'.add hsum_g).mul_left t).add (hsum_diff.mul_left (1 / (2 * t))))
    have hterm1 : t * (‖g'‖ ^ 2 + ‖g‖ ^ 2) < ε / 2 := by
      have hsq_le : ‖g'‖ ^ 2 + ‖g‖ ^ 2 < B := by
        have : ‖g'‖ ^ 2 ≤ (‖g‖ + 1) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg g', norm_nonneg g]) hg'_le
        dsimp only [B]
        linarith
      have h1 : t * (‖g'‖ ^ 2 + ‖g‖ ^ 2) < t * B := mul_lt_mul_of_pos_left hsq_le ht
      have h2 : t * B = ε / 2 := by
        dsimp only [t]
        field_simp
      linarith
    have hterm2 : (1 / (2 * t)) * ‖g' - g‖ ^ 2 < ε / 2 := by
      have h1 : (1 / (2 * t)) * ‖g' - g‖ ^ 2 < (1 / (2 * t)) * (t * ε) :=
        mul_lt_mul_of_pos_left hsq_lt (by positivity)
      have h2 : (1 / (2 * t)) * (t * ε) = ε / 2 := by field_simp
      linarith
    linarith
  refine ⟨⟨⟨toFun, invFun, fun f => ?_, fun g => ?_⟩, hcont_to, hcont_inv⟩,
    fun _ _ => rfl, fun _ _ => rfl⟩
  · ext n
    exact mazurInv_mazurMap ((f : ℕ → ℝ) n)
  · ext n
    exact mazurMap_mazurInv ((g : ℕ → ℝ) n)
