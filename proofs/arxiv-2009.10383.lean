import OMAStatements.S_arxiv_2009_10383

open OMA.S_arxiv_2009_10383 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2009_10383.main := by
  intro M L1 L2 m g h hM hL1 hL2 hL hm hg hh t y ynext
  set D := supDist M g h
  have hbdd : BddAbove (Set.range (fun p : Set.Icc (0:ℝ) M × ℕ => |g p.1 p.2 - h p.1 p.2|)) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨p, rfl⟩
    have a1 := hg.1 p.1 p.1.2 p.2
    have a2 := hh.1 p.1 p.1.2 p.2
    rw [Set.mem_Icc] at a1 a2
    rw [abs_le]; constructor <;> linarith
  have hD : ∀ x ∈ Set.Icc (0:ℝ) M, ∀ k : ℕ, |g x k - h x k| ≤ D := by
    intro x hx k
    exact le_ciSup hbdd (⟨x, hx⟩, k)
  have hD0 : 0 ≤ D := le_trans (abs_nonneg _) (hD 0 ⟨le_rfl, hM⟩ 0)
  have mem : ∀ (q : ℝ → ℕ → ℝ), InClass M L1 L2 q → ∀ s, iter q 0 y s ∈ Set.Icc (0:ℝ) M := by
    intro q hq s
    induction s with
    | zero => exact hq.1 0 ⟨le_rfl, hM⟩ _
    | succ s ih => exact hq.1 _ ih _
  have hL1' : L1 < 1 := by linarith
  have hne : 1 - L1 ≠ 0 := by linarith
  have diff : ∀ s, |iter g 0 y s - iter h 0 y s| ≤ D / (1 - L1) := by
    intro s
    induction s with
    | zero =>
      simp only [iter]
      calc _ ≤ D := hD 0 ⟨le_rfl, hM⟩ _
        _ ≤ D / (1 - L1) := by
          rw [le_div_iff₀ (by linarith)]; nlinarith
    | succ s ih =>
      simp only [iter]
      have h1 := hg.2 _ (mem g hg s) _ (mem h hh s) (y (s + 1)) (y (s + 1))
      have h2 := hD _ (mem h hh s) (y (s + 1))
      simp only [sub_self, abs_zero, mul_zero, add_zero] at h1
      calc _ = |(g (iter g 0 y s) (y (s + 1)) - g (iter h 0 y s) (y (s + 1))) +
              (g (iter h 0 y s) (y (s + 1)) - h (iter h 0 y s) (y (s + 1)))| := by ring_nf
        _ ≤ |g (iter g 0 y s) (y (s + 1)) - g (iter h 0 y s) (y (s + 1))| +
              |g (iter h 0 y s) (y (s + 1)) - h (iter h 0 y s) (y (s + 1))| := abs_add_le _ _
        _ ≤ L1 * (D / (1 - L1)) + D := by
            gcongr
            exact h1.trans (mul_le_mul_of_nonneg_left ih hL1)
        _ = D / (1 - L1) := by field_simp; ring
  unfold f
  have hG := mem g hg t
  have hH := mem h hh t
  rw [Set.mem_Icc] at hG hH
  have e : ((ynext:ℝ) - iter m 0 y t) ^ 2 - ((ynext:ℝ) - iter g 0 y t) ^ 2 -
      (((ynext:ℝ) - iter m 0 y t) ^ 2 - ((ynext:ℝ) - iter h 0 y t) ^ 2) =
      (iter g 0 y t - iter h 0 y t) * (2 * ynext - iter g 0 y t - iter h 0 y t) := by ring
  rw [e, abs_mul]
  have hy : (0:ℝ) ≤ ynext := Nat.cast_nonneg _
  have h2 : |2 * (ynext:ℝ) - iter g 0 y t - iter h 0 y t| ≤ 2 * ((ynext:ℝ) + M) := by
    rw [abs_le]; constructor <;> linarith
  calc _ ≤ D / (1 - L1) * (2 * ((ynext:ℝ) + M)) :=
        mul_le_mul (diff t) h2 (abs_nonneg _) (div_nonneg hD0 (by linarith))
    _ = _ := by ring
