import OMAStatements.S_mo_243480

open OMA.S_mo_243480

theorem OMA.solution : type_of% @OMA.S_mo_243480.main := by
  intro η hη n
  have L1 : ∀ e : ℝ, 1 ≤ |e| → ∀ b : Bool, 1 ≤ |(1 + η) * e + (if b then η else -η)| := by
    intro e he b
    rcases le_abs'.mp he with h | h
    · have hm := mul_nonneg hη.le (by linarith : (0:ℝ) ≤ -1 - e)
      have : (1 + η) * e + (if b then η else -η) ≤ -1 := by
        cases b <;> simp <;> nlinarith
      rw [le_abs']; left; linarith
    · have hm := mul_nonneg hη.le (by linarith : (0:ℝ) ≤ e - 1)
      have : 1 ≤ (1 + η) * e + (if b then η else -η) := by
        cases b <;> simp <;> nlinarith
      rw [le_abs']; right; linarith
  have L1s : ∀ e : ℝ, 1 < |e| → 1 < |(1 + η) * e + η| ∧ 1 < |(1 + η) * e + -η| := by
    intro e he
    rcases lt_abs.mp he with h | h
    · have hm := mul_nonneg hη.le (by linarith : (0:ℝ) ≤ e - 1)
      constructor <;> rw [lt_abs] <;> left <;> nlinarith
    · have hm := mul_nonneg hη.le (by linarith : (0:ℝ) ≤ -1 - e)
      constructor <;> rw [lt_abs] <;> right <;> nlinarith
  have L2 : ∀ bs, hasHit (fun x => 1 ≤ |x|) η bs ↔ 1 ≤ |endpt η bs| := by
    intro bs
    induction bs with
    | nil => simp [hasHit, endpt]
    | cons b bs ih =>
      simp only [hasHit]
      constructor
      · rintro (h | h)
        · exact h
        · rw [endpt]; exact L1 _ (ih.mp h) b
      · intro h; exact Or.inl h
  have L3 : ∀ bs, hasHit (fun x => |x| = 1) η bs → 1 ≤ |endpt η bs| := by
    intro bs
    induction bs with
    | nil => intro h; simp [hasHit] at h
    | cons b bs ih =>
      intro h
      simp only [hasHit] at h
      rcases h with h | h
      · exact h.symm.le
      · rw [endpt]; exact L1 _ (ih h) b
  have L4 : ∀ bs, ¬ hasHit (fun x => |x| = 1) η bs → |endpt η bs| ≠ 1 := by
    intro bs hn heq
    apply hn
    cases bs with
    | nil => simp [endpt] at heq
    | cons b bs => exact Or.inl heq
  have avg_sub : ∀ k (F G : List Bool → ℝ), avg k (fun bs => F bs - G bs) = avg k F - avg k G := by
    intro k
    induction k with
    | zero => intro F G; rfl
    | succ k ih =>
      intro F G
      simp only [avg]
      rw [← ih]
      congr 1; funext bs; ring
  have avg_div : ∀ k (F : List Bool → ℝ), avg k (fun bs => F bs / 2) = avg k F / 2 := by
    intro k
    induction k with
    | zero => intro F; rfl
    | succ k ih =>
      intro F
      simp only [avg]
      rw [← ih]
      congr 1; funext bs; ring
  have key : ∀ (e : ℝ) (H : Prop), (H → 1 ≤ |e|) → (¬H → |e| ≠ 1) →
      (indicator (|(1 + η) * e + η| = 1 ∧ ¬H) + indicator (|(1 + η) * e + -η| = 1 ∧ ¬H)) / 2 =
      (indicator (|(1 + η) * e + η| = 1) + indicator (|(1 + η) * e + -η| = 1)) / 2 -
        indicator (|e| = 1) / 2 := by
    intro e H h1 h2
    by_cases hH : H
    · have he := h1 hH
      simp only [hH, not_true_eq_false, and_false]
      rcases he.eq_or_lt with h | h
      · rcases (abs_eq zero_le_one).mp h.symm with h' | h'
        · have a1 : |(1 + η) * e + η| ≠ 1 := by
            rw [h', abs_of_pos (by linarith)]; intro h; linarith
          have a2 : |(1 + η) * e + -η| = 1 := by
            rw [h', show (1 + η) * 1 + -η = 1 by ring, abs_one]
          norm_num [indicator, a1, a2, h.symm]
        · have a1 : |(1 + η) * e + η| = 1 := by
            rw [h', show (1 + η) * (-1) + η = -1 by ring, abs_neg, abs_one]
          have a2 : |(1 + η) * e + -η| ≠ 1 := by
            rw [h', abs_of_neg (by linarith)]; intro h; linarith
          norm_num [indicator, a1, a2, h.symm]
      · have a1 := (L1s e h).1.ne'
        have a2 := (L1s e h).2.ne'
        norm_num [indicator, a1, a2, h.ne']
    · simp only [hH, not_false_eq_true, and_true]
      simp [indicator, h2 hH]
  refine ⟨?_, ?_⟩
  · simp only [boundary, avg]
    rw [← avg_div, ← avg_sub]
    congr 1
    funext bs
    simp only [endpt, List.tail_cons, ↓reduceIte, Bool.false_eq_true]
    exact key _ _ (L3 bs) (L4 bs)
  · congr 1
    funext bs
    congr 1
    exact propext (L2 bs)
