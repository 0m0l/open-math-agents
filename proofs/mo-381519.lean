import OMAStatements.S_mo_381519
import Mathlib

private lemma iter_deriv_fe (L : ℝ → ℝ) (ε : ℝ) (hfe : ∀ s : ℝ, L (2 - s) = ε * L s) :
    ∀ (n : ℕ) (s : ℝ), iteratedDeriv n L (2 - s) = (-1 : ℝ) ^ n * ε * iteratedDeriv n L s := by
  intro n
  induction n with
  | zero => intro s; simpa [iteratedDeriv_zero] using hfe s
  | succ k ih =>
    intro s
    rw [iteratedDeriv_succ]
    have hfun : (fun y : ℝ ↦ iteratedDeriv k L (2 - y)) =
        (fun y : ℝ ↦ ((-1 : ℝ) ^ k * ε) * iteratedDeriv k L y) := funext ih
    have hd := congrArg (fun g : ℝ → ℝ ↦ deriv g s) hfun
    rw [deriv_comp_const_sub, deriv_const_mul_field] at hd
    rw [pow_succ]; linarith

theorem OMA.solution : type_of% @OMA.S_mo_381519.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L ε hfe
    constructor
    · intro hneg m
      have h := iter_deriv_fe L ε hfe (2 * m) 1
      rw [show (2 : ℝ) - 1 = 1 by norm_num, hneg,
        show (-1 : ℝ) ^ (2 * m) = 1 by rw [pow_mul]; norm_num] at h
      linarith
    · intro hpos m
      have h := iter_deriv_fe L ε hfe (2 * m + 1) 1
      rw [show (2 : ℝ) - 1 = 1 by norm_num, hpos,
        show (-1 : ℝ) ^ (2 * m + 1) = -1 by rw [pow_succ, pow_mul]; norm_num] at h
      linarith
  · intro L r hr
    constructor
    · intro hneg
      rcases Nat.even_or_odd r with ⟨m, rfl⟩ | hodd
      · have h := iter_deriv_fe L (-1) (fun s ↦ by simpa using hneg s) (m + m) 1
        rw [show (2 : ℝ) - 1 = 1 by norm_num, ← two_mul,
          show (-1 : ℝ) ^ (2 * m) = 1 by rw [pow_mul]; norm_num] at h
        have h0 : iteratedDeriv (m + m) L 1 = 0 := by rw [← two_mul]; linarith
        exact absurd h0 hr
      · rcases hodd with ⟨m, rfl⟩; exact ⟨⟨m, rfl⟩, by omega⟩
    · intro hpos
      rcases Nat.even_or_odd r with hev | ⟨m, rfl⟩
      · refine ⟨hev, fun hr1 ↦ ?_⟩
        rcases hev with ⟨m, rfl⟩; omega
      · have h := iter_deriv_fe L 1 (fun s ↦ by simpa using hpos s) (2 * m + 1) 1
        rw [show (2 : ℝ) - 1 = 1 by norm_num,
          show (-1 : ℝ) ^ (2 * m + 1) = -1 by rw [pow_succ, pow_mul]; norm_num] at h
        have h0 : iteratedDeriv (2 * m + 1) L 1 = 0 := by linarith
        exact absurd h0 hr
  · intro d ord
    constructor
    · intro h1
      calc d = ∑ _σ : Fin d, 1 := by simp
        _ ≤ ∑ σ : Fin d, ord σ := Finset.sum_le_sum fun σ _ ↦ h1 σ
    · intro h2
      calc 2 * d = ∑ _σ : Fin d, 2 := by simp [mul_comm]
        _ ≤ ∑ σ : Fin d, ord σ := Finset.sum_le_sum fun σ _ ↦ h2 σ
  · intro d val
    constructor
    · intro h; obtain ⟨σ, _, hσ⟩ := Finset.prod_eq_zero_iff.mp h; exact ⟨σ, hσ⟩
    · rintro ⟨σ, hσ⟩; exact Finset.prod_eq_zero (Finset.mem_univ σ) hσ
