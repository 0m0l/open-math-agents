import OMAStatements.S_mo_356455

open OMA.S_mo_356455

namespace ReversibleResolvent

theorem evolve_le (cap x : ℕ) (path : List Bool) :
    evolve cap x path ≤ x + births path := by
  induction path generalizing x with
  | nil => simp [evolve, births]
  | cons b rest ih =>
      cases b with
      | false =>
          simp only [evolve, Bool.false_eq_true, ↓reduceIte, births, zero_add]
          have h := ih (x - 1)
          omega
      | true =>
          simp only [evolve, ↓reduceIte, births]
          have h := ih (min cap (x + 1))
          have hcap := min_le_right cap (x + 1)
          omega

theorem evolve_ge (cap x : ℕ) (path : List Bool) (hcap : x + births path ≤ cap) :
    x + births path ≤ evolve cap x path + deaths path := by
  induction path generalizing x with
  | nil => simp [evolve, births, deaths]
  | cons b rest ih =>
      cases b with
      | false =>
          simp only [evolve, births, deaths, Bool.false_eq_true, ↓reduceIte, zero_add] at hcap ⊢
          have ht := ih (x - 1) (by omega)
          omega
      | true =>
          simp only [evolve, births, deaths, ↓reduceIte, zero_add] at hcap ⊢
          have hfirst : x + 1 ≤ cap := by omega
          rw [min_eq_right hfirst]
          have ht := ih (x + 1) (by omega)
          omega

theorem reversible_weight (r : ℝ) (i : ℕ) : r ^ i * r = r ^ (i + 1) := by
  rw [pow_succ]

theorem adjacent_resolvent (cap : ℕ) (r α M : ℝ) (hr : 1 < r) (hα : 0 < α)
    (f g : ℕ → ℝ) (hf : ∀ i, |f i| ≤ M) (hg : ∀ i, |g i| ≤ M / α)
    (hrec : ∀ i < cap, r * (g (i + 1) - g i) =
      α * g i - f i + if i = 0 then 0 else g i - g (i - 1)) :
    ∀ i < cap, |g (i + 1) - g i| ≤ 2 * M / (r - 1) := by
  have hM : 0 ≤ M := (abs_nonneg (f 0)).trans (hf 0)
  let B := 2 * M / (r - 1)
  have hB : 0 ≤ B := div_nonneg (by linarith) (by linarith)
  have hBr : r * B = 2 * M + B := by
    have hEq : B * (r - 1) = 2 * M := by
      exact (eq_div_iff (by linarith : r - 1 ≠ 0)).mp rfl
    linarith
  have hg' (i : ℕ) : |α * g i| ≤ M := by
    rw [abs_mul, abs_of_pos hα]
    simpa [mul_comm] using (le_div_iff₀ hα).mp (hg i)
  intro i
  induction i with
  | zero =>
      intro hi
      have he := congrArg abs (hrec 0 hi)
      simp at he
      rw [abs_of_pos (by linarith : 0 < r)] at he
      have ha := abs_sub (α * g 0) (f 0)
      have hl := hg' 0
      have hf0 := hf 0
      change |g (0 + 1) - g 0| ≤ B
      apply le_of_mul_le_mul_left (a := r) _ (by linarith)
      linarith
  | succ i ih =>
      intro hi
      have he := congrArg abs (hrec (i + 1) hi)
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.add_sub_cancel] at he
      rw [abs_mul, abs_of_pos (by linarith : 0 < r)] at he
      have hprev := ih (by omega)
      have ha := abs_add_le (α * g (i + 1) - f (i + 1)) (g (i + 1) - g i)
      have hb := abs_sub (α * g (i + 1)) (f (i + 1))
      have hf1 := hf (i + 1)
      have hg1 := hg' (i + 1)
      change |g (i + 1 + 1) - g (i + 1)| ≤ B
      apply le_of_mul_le_mul_left (a := r) _ (by linarith)
      linarith

theorem telescope_bound (g : ℕ → ℝ) (cap : ℕ) (B : ℝ)
    (h : ∀ i < cap, |g (i + 1) - g i| ≤ B) (i k : ℕ) (hk : i + k ≤ cap) :
    |g (i + k) - g i| ≤ (k : ℝ) * B := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hprev := ih (by omega)
      have hn := h (i + k) (by omega)
      change |g (i + k + 1) - g i| ≤ ((k + 1 : ℕ) : ℝ) * B
      calc
        _ = |(g (i + k + 1) - g (i + k)) + (g (i + k) - g i)| := by ring_nf
        _ ≤ _ := (abs_add_le _ _).trans (by push_cast; linarith)

theorem low_start_below (r j : ℕ) (path : List Bool)
    (h : 2 * births path < 2 * r + j) :
    2 * evolve (4 * r) 0 path < 2 * r + j := by
  have hb := evolve_le (4 * r) 0 path
  omega

theorem high_start_above (r j : ℕ) (path : List Bool)
    (hcap : j + births path ≤ 4 * r)
    (hb : 4 * r ≤ 4 * births path + j) (hd : 4 * deaths path ≤ j) :
    2 * r + j ≤ 2 * evolve (4 * r) j path := by
  have hp := evolve_ge (4 * r) j path hcap
  omega

theorem uniform_gap_excludes_uniform_continuity (low high : ℕ → ℝ)
    (hGap : ∀ m ≥ 8, (1 / 2 : ℝ) ≤ high m - low m) :
    ∀ δ : ℝ, 0 < δ → ∃ m : ℕ, 8 ≤ m ∧ (1 : ℝ) / m < δ ∧
      (1 / 2 : ℝ) ≤ |high m - low m| := by
  intro δ hδ
  obtain ⟨m, hm⟩ := exists_nat_gt (max 8 (δ⁻¹))
  have hEightReal : (8 : ℝ) < m := (le_max_left _ _).trans_lt hm
  have hEight : 8 ≤ m := by exact_mod_cast hEightReal.le
  have hPos : (0 : ℝ) < m := by linarith
  have hInv : δ⁻¹ < (m : ℝ) := (le_max_right _ _).trans_lt hm
  refine ⟨m, hEight, ?_, (hGap m hEight).trans (le_abs_self _)⟩
  apply (div_lt_iff₀ hPos).2
  simpa [mul_comm] using (div_lt_iff₀ hδ).1 (show (1 : ℝ) / δ < m by
    simpa [one_div] using hInv)


end ReversibleResolvent

open ReversibleResolvent

theorem OMA.solution : type_of% @OMA.S_mo_356455.main := by
  refine ⟨reversible_weight, ?_, low_start_below, high_start_above,
    uniform_gap_excludes_uniform_continuity⟩
  intro cap r α M hr hα f g hf hg hrec i k hk
  exact telescope_bound g cap (2 * M / (r - 1))
    (adjacent_resolvent cap r α M hr hα f g hf hg hrec) i k hk
