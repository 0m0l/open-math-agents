import OMAStatements.S_mo_360481

open OMA.S_mo_360481

namespace OMA.Mo360481

noncomputable abbrev lo (x y : ℝ) (n : ℕ) := (bracket x y n).1

noncomputable abbrev hi (x y : ℝ) (n : ℕ) := (bracket x y n).2

lemma step {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    u ≤ Real.sqrt (u * v) ∧ Real.sqrt (u * v) ≤ (u + v) / 2 ∧
      (u + v) / 2 ≤ v := by
  have hv : 0 ≤ v := hu.trans huv
  have hs : 0 ≤ Real.sqrt (u * v) := Real.sqrt_nonneg _
  have he := Real.sq_sqrt (mul_nonneg hu hv)
  refine ⟨?_, ?_, by linarith⟩
  · calc
      u = Real.sqrt (u * u) := by rw [← pow_two, Real.sqrt_sq hu]
      _ ≤ Real.sqrt (u * v) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left huv hu)
  · by_contra! h
    have hp := mul_pos (sub_pos.mpr h) (show 0 < Real.sqrt (u * v) + (u + v) / 2 by
      linarith)
    nlinarith [sq_nonneg (u - v)]

lemma bounds {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    0 ≤ lo x y n ∧ lo x y n ≤ hi x y n := by
  induction n with
  | zero =>
    exact ⟨le_min hx hy, (min_le_left x y).trans (le_max_left x y)⟩
  | succ n ih =>
    obtain ⟨h₁, h₂, _⟩ := step ih.1 ih.2
    exact ⟨ih.1.trans h₁, h₂⟩

lemma lower_mono {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : Monotone (lo x y) :=
  monotone_nat_of_le_succ fun n => (step (bounds hx hy n).1 (bounds hx hy n).2).1

lemma upper_anti {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : Antitone (hi x y) :=
  antitone_nat_of_succ_le fun n => (step (bounds hx hy n).1 (bounds hx hy n).2).2.2

lemma agm_bounds {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    lo x y n ≤ agm x y ∧ agm x y ≤ hi x y n := by
  have upper (k : ℕ) : lo x y k ≤ hi x y n := by
    rcases le_total k n with h | h
    · exact (lower_mono hx hy h).trans (bounds hx hy n).2
    · exact (bounds hx hy k).2.trans (upper_anti hx hy h)
  have hub : hi x y n ∈ upperBounds (Set.range (lo x y)) := by
    rintro _ ⟨k, rfl⟩
    exact upper k
  exact ⟨le_csSup ⟨_, hub⟩ ⟨n, rfl⟩, csSup_le ⟨_, 0, rfl⟩ hub⟩

lemma width_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    hi x y n - lo x y n ≤ (1 / 2 : ℝ) ^ n * (hi x y 0 - lo x y 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := (step (bounds hx hy n).1 (bounds hx hy n).2).1
    calc
      hi x y (n + 1) - lo x y (n + 1) ≤ (hi x y n - lo x y n) / 2 := by
        change (lo x y n + hi x y n) / 2 - Real.sqrt (lo x y n * hi x y n) ≤ _
        linarith
      _ ≤ ((1 / 2 : ℝ) ^ n * (hi x y 0 - lo x y 0)) / 2 :=
        div_le_div_of_nonneg_right ih (by norm_num)
      _ = _ := by rw [pow_succ]; ring

lemma small_width {x y δ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hδ : 0 < δ) :
    ∃ n, hi x y n - lo x y n < δ := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
    (by norm_num : (1 / 2 : ℝ) < 1)
  have ht : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * (hi x y 0 - lo x y 0))
      Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using hp.mul_const (hi x y 0 - lo x y 0)
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp ht δ hδ
  have hd := hn n le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg
    (pow_nonneg (by norm_num) _) (sub_nonneg.mpr (bounds hx hy 0).2))] at hd
  exact ⟨n, (width_bound hx hy n).trans_lt hd⟩

end OMA.Mo360481

open OMA.Mo360481

theorem OMA.solution : type_of% @OMA.S_mo_360481.main := by
  intro b ε f p q hε hp hq hpb hqb
  constructor
  · constructor
    · rintro ⟨a, d, c, e, ha, h⟩
      have hx : 0 ≤ (a : ℝ) / d := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hy : 0 ≤ (c : ℝ) / e := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hh := abs_lt.mp h
      let g := agm ((a : ℝ) / d) ((c : ℝ) / e)
      have h₁ : 0 < g - ((p : ℝ) / q - ε) := by dsimp [g]; linarith [hh.2]
      have h₂ : 0 < (p : ℝ) / q + ε - g := by dsimp [g]; linarith [hh.1]
      obtain ⟨n, hn⟩ := small_width hx hy (lt_min h₁ h₂)
      obtain ⟨hl, hu⟩ := agm_bounds hx hy n
      refine ⟨n, a, d, c, e, ha, ?_⟩
      change (p : ℝ) / q - ε < lo ((a : ℝ) / d) ((c : ℝ) / e) n ∧
        hi ((a : ℝ) / d) ((c : ℝ) / e) n < (p : ℝ) / q + ε
      constructor
      · have := hn.trans_le (min_le_left _ _)
        dsimp [g] at this
        linarith
      · have := hn.trans_le (min_le_right _ _)
        dsimp [g] at this
        linarith
    · rintro ⟨n, a, d, c, e, ha, h⟩
      have hx : 0 ≤ (a : ℝ) / d := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hy : 0 ≤ (c : ℝ) / e := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      obtain ⟨hl, hu⟩ := agm_bounds hx hy n
      change (p : ℝ) / q - ε < lo ((a : ℝ) / d) ((c : ℝ) / e) n ∧
        hi ((a : ℝ) / d) ((c : ℝ) / e) n < (p : ℝ) / q + ε at h
      exact ⟨a, d, c, e, ha, abs_lt.mpr ⟨by linarith [h.2], by linarith [h.1]⟩⟩
  · intro hpf hqf
    have hx : 0 ≤ (p : ℝ) / q := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h := agm_bounds hx hx 0
    simp only [lo, hi, bracket, min_self, max_self] at h
    rw [le_antisymm h.2 h.1, sub_self, abs_zero]
    exact hε
