import OMAStatements.S_mo_123502
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_123502.main := by
  intro k B hB a d hd h
  have hk : 0 < k := (Nat.zero_le _).trans_lt (h 0 (by omega) 0)
  have hBp : 0 < B := by omega
  have hex : ∃ j, ¬ B ^ (j + 1) ∣ d := by
    refine ⟨d, fun H => ?_⟩
    exact (Nat.le_of_dvd hd H).not_gt ((Nat.lt_pow_self (by omega) : d < B ^ d).trans_le
      (Nat.pow_le_pow_right hBp (by omega)))
  let j := Nat.find hex
  have hj : ¬ B ^ (j + 1) ∣ d := Nat.find_spec hex
  have hdiv : B ^ j ∣ d := by
    cases hj0 : j with
    | zero => simp
    | succ m =>
      have hm := Nat.find_min hex (show m < j by omega)
      simpa using not_not.mp hm
  obtain ⟨D, hD⟩ := hdiv
  have hD' : ¬ B ∣ D := by
    rintro ⟨E, hE⟩
    exact hj ⟨E, by rw [hD, hE, pow_succ, mul_assoc]⟩
  let A := a / B ^ j
  let x (i : ℕ) := (A + i * D) % B
  have hx (i) (hi : i ≤ k) : x i < k := by
    have he : a + i * d = a + B ^ j * (i * D) := by rw [hD]; ring
    simpa [x, A, he, Nat.add_mul_div_left _ _ (Nat.pow_pos hBp)] using h i hi j
  have hstep (i) (hi : i + 1 ≤ k) : x (i + 1) + x 0 = x i + x 1 := by
    have hb (r s) (hr : r ≤ k) (hs : s ≤ k) : x r + x s < B := by
      have := hx r hr
      have := hx s hs
      omega
    apply Nat.ModEq.eq_of_lt_of_lt _ (hb _ _ hi (by omega)) (hb _ _ (by omega) hk)
    unfold Nat.ModEq x
    simp only [← Nat.add_mod]
    congr 1
    ring
  let t : ℤ := (x 1 : ℤ) - x 0
  have ht : t ≠ 0 := by
    intro ht
    have h1 : x 1 = x 0 := by dsimp [t] at ht; omega
    have hmod : A + D ≡ A + 0 [MOD B] := by simpa [Nat.ModEq, x] using h1
    exact hD' (Nat.modEq_zero_iff_dvd.mp (hmod.add_left_cancel' A))
  have heq (i) (hi : i ≤ k) : (x i : ℤ) = x 0 + (i : ℤ) * t := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hs := congrArg (fun n : ℕ => (n : ℤ)) (hstep i hi)
      push_cast at hs ⊢
      rw [ih (by omega)] at hs
      dsimp [t] at *
      linarith
  have hbnd : |(x k : ℤ) - x 0| < (k : ℤ) := by
    have := hx k le_rfl
    have := hx 0 (by omega)
    exact abs_lt.mpr ⟨by omega, by omega⟩
  rw [heq k le_rfl, add_sub_cancel_left, abs_mul, abs_of_nonneg (by positivity)] at hbnd
  have hle := mul_le_mul_of_nonneg_left (Int.one_le_abs ht) (Nat.cast_nonneg (α := ℤ) k)
  exact hbnd.not_ge (by simpa using hle)
