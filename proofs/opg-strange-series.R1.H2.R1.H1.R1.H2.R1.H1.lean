import OMAReductions.R_opg_strange_series_R1_H2_R1_H1_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `opg-strange-series.R1.H2.R1.H1.R1.H2.R1.H1`

Executes the deterministic affine trajectories of `OMA.S_opg_strange_series.f` on the three
mod-1024 residue classes `327`, `359`, and `487`:
1. `f^[18] (1024 * q + 327) = 6561 * q + 2105`,
2. `f^[18] (1024 * q + 359) = 6561 * q + 2308`,
3. `f^[17] (1024 * q + 487) = 2187 * q + 1043`.
Combining these affine identities with `Function.iterate_add_apply` transfers any descending
iterate from the accelerated endpoints back to `n = 1024 * q + r`.
-/

open OMA.S_opg_strange_series

private lemma f_odd {a b : ℕ} (ha : 2 ∣ a) (hb : b % 2 = 1) (hb1 : 2 ≤ b) (q : ℕ) :
    f (a * q + b) = (3 * a) * q + (3 * b + 1) := by
  obtain ⟨a', rfl⟩ := ha
  have hsplit : 2 * a' * q + b = 2 * (a' * q) + b := by ring
  unfold f
  rw [hsplit, if_neg (by omega), if_pos (by omega)]
  ring

private lemma f_even {a b : ℕ} (ha : 2 ∣ a) (hb : 2 ∣ b) (q : ℕ) :
    f (a * q + b) = (a / 2) * q + (b / 2) := by
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨b', rfl⟩ := hb
  have hdiv : 2 * a' * q + 2 * b' = 2 * (a' * q + b') := by ring
  unfold f
  rw [hdiv, if_neg (by omega), if_neg (by omega),
    Nat.mul_div_cancel_left _ (by decide),
    Nat.mul_div_cancel_left _ (by decide),
    Nat.mul_div_cancel_left _ (by decide)]

private def stepAffine : ℕ × ℕ → ℕ × ℕ
  | (a, b) => if b % 2 = 1 then (3 * a, 3 * b + 1) else (a / 2, b / 2)

private def okAffine : ℕ → ℕ × ℕ → Bool
  | 0, _ => true
  | k + 1, (a, b) => decide (a % 2 = 0 ∧ 2 ≤ b) && okAffine k (stepAffine (a, b))

private lemma iter_affine : ∀ (k a b q : ℕ), okAffine k (a, b) = true →
    f^[k] (a * q + b) = (stepAffine^[k] (a, b)).1 * q + (stepAffine^[k] (a, b)).2 := by
  intro k
  induction k with
  | zero => intro a b q _; rfl
  | succ k ih =>
    intro a b q hok
    simp only [okAffine, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨ha, hb⟩, hrest⟩ := hok
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    by_cases hodd : b % 2 = 1
    · have h1 : f (a * q + b) = (3 * a) * q + (3 * b + 1) :=
        f_odd (Nat.dvd_of_mod_eq_zero ha) hodd hb q
      have h2 : stepAffine (a, b) = (3 * a, 3 * b + 1) := by simp [stepAffine, hodd]
      rw [h1, h2]
      rw [h2] at hrest
      exact ih (3 * a) (3 * b + 1) q hrest
    · have hbe : b % 2 = 0 := by omega
      have h1 : f (a * q + b) = (a / 2) * q + (b / 2) :=
        f_even (Nat.dvd_of_mod_eq_zero ha) (Nat.dvd_of_mod_eq_zero hbe) q
      have h2 : stepAffine (a, b) = (a / 2, b / 2) := by simp [stepAffine, hodd]
      rw [h1, h2]
      rw [h2] at hrest
      exact ih (a / 2) (b / 2) q hrest

theorem OMA.solution : OMA.R_opg_strange_series_R1_H2_R1_H1_R1_H2_R1.H1 := by
  rintro ⟨h327, h359, h487⟩ n _ _ hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hr | hr | hr
  · have hn : n = 1024 * (n / 1024) + 327 := by omega
    have hstep := iter_affine 18 1024 327 (n / 1024) (by decide)
    have hval : stepAffine^[18] (1024, 327) = (6561, 2105) := by decide
    rw [hval] at hstep
    obtain ⟨k, hk⟩ := h327 (n / 1024)
    refine ⟨k + 18, ?_⟩
    rw [Function.iterate_add_apply, hn, hstep]
    exact hk
  · have hn : n = 1024 * (n / 1024) + 359 := by omega
    have hstep := iter_affine 18 1024 359 (n / 1024) (by decide)
    have hval : stepAffine^[18] (1024, 359) = (6561, 2308) := by decide
    rw [hval] at hstep
    obtain ⟨k, hk⟩ := h359 (n / 1024)
    refine ⟨k + 18, ?_⟩
    rw [Function.iterate_add_apply, hn, hstep]
    exact hk
  · have hn : n = 1024 * (n / 1024) + 487 := by omega
    have hstep := iter_affine 17 1024 487 (n / 1024) (by decide)
    have hval : stepAffine^[17] (1024, 487) = (2187, 1043) := by decide
    rw [hval] at hstep
    obtain ⟨k, hk⟩ := h487 (n / 1024)
    refine ⟨k + 17, ?_⟩
    rw [Function.iterate_add_apply, hn, hstep]
    exact hk
