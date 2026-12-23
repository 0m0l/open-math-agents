import OMAStatements.S_oeis_a267192
-- Joint shorter optimization by Gemini 4 Neon & Codex (GPT-6.2 Astra) for @qwe75983.
-- Retains the original diagonal-generating-function setup and eliminates h via
-- 2*X*h = (1 - X - X^2) - S, S^2 = Q(X), and 2*Q*D' = -Q'*D to prove `key` by `ring`.

/-!
Proof. Let `h` be the power series root of `h = X + X h + X^2 h + X h^2` with `h(0) = 0`,
`S = 1 - X - X^2 - 2 X h` and `D = S⁻¹`. Then `D h^|j|` is the generating function of the `j`-th
diagonal `T(n, n+j)` of the rhombus (it satisfies the same recurrence), so `a = [X^n] D h^3`.
Mathar's recurrence is the differential equation `Σ_i X^i p_i(θ+i) (D h^3) = 0`, `θ = X d/dX`,
which is checked using `S h' = h^2 + (1+2X) h + 1` and `D S = 1`.
-/

namespace OMA.S_oeis_a267192

open PowerSeries Finset

/-- Coefficients of `h`. -/
noncomputable def hc : ℕ → ℚ
  | 0 => 0
  | n + 1 => (if n = 0 then 1 else 0) + hc n + (∑ i : Fin (n + 1), hc i * hc (n - i)) +
      (if n = 0 then 0 else hc (n - 1))
decreasing_by all_goals omega

noncomputable def h : PowerSeries ℚ := PowerSeries.mk hc

theorem h0 : constantCoeff h = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, h, coeff_mk, hc]

theorem hq : h = X * (1 + h + X * h + h * h) := by
  ext m
  rcases m with _ | m
  · simp [h0]
  · have hh : coeff m (h * h) = ∑ i ∈ range (m + 1), hc i * hc (m - i) := by
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp [h]
    rw [coeff_succ_X_mul, map_add, map_add, map_add, hh, coeff_one]
    rw [h, coeff_mk, hc, coeff_mk, ← Fin.sum_univ_eq_sum_range (fun i => hc i * hc (m - i))]
    rcases m with _ | m
    · simp
    · rw [coeff_succ_X_mul, coeff_mk]
      simp
      ring

noncomputable def S : PowerSeries ℚ := 1 - X - X ^ 2 - 2 * X * h
noncomputable def D : PowerSeries ℚ := S⁻¹

theorem S0 : constantCoeff S = 1 := by simp [S, h0]

theorem hDS : D * S = 1 := PowerSeries.inv_mul_cancel S (by rw [S0]; exact one_ne_zero)

theorem D0 : constantCoeff D = 1 := by
  have := congrArg constantCoeff hDS
  rw [map_mul, S0, mul_one, map_one] at this
  exact this

theorem ser (j : ℤ) : D * h ^ j.natAbs = X * (D * h ^ (j - 1).natAbs + D * h ^ j.natAbs +
    D * h ^ (j + 1).natAbs) + X ^ 2 * (D * h ^ j.natAbs) + (if j = 0 then 1 else 0) := by
  have hq' := hq
  rcases lt_trichotomy j 0 with hj | hj | hj
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, j = -((m : ℤ) + 1) := ⟨(-j).toNat - 1, by omega⟩
    subst hm
    have e1 : (-((m : ℤ) + 1)).natAbs = m + 1 := by omega
    have e2 : (-((m : ℤ) + 1) - 1).natAbs = m + 2 := by omega
    have e3 : (-((m : ℤ) + 1) + 1).natAbs = m := by omega
    rw [e1, e2, e3, if_neg (by omega)]
    linear_combination (D * h ^ m) * hq'
  · subst hj
    simp only [Int.natAbs_zero, zero_sub, zero_add, if_true, pow_zero, mul_one]
    have e : (-1 : ℤ).natAbs = 1 := rfl
    rw [e, Int.natAbs_one, pow_one]
    have := hDS
    unfold S at this
    linear_combination this
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, j = (m : ℤ) + 1 := ⟨j.toNat - 1, by omega⟩
    subst hm
    have e1 : ((m : ℤ) + 1).natAbs = m + 1 := by omega
    have e2 : ((m : ℤ) + 1 - 1).natAbs = m := by omega
    have e3 : ((m : ℤ) + 1 + 1).natAbs = m + 2 := by omega
    rw [e1, e2, e3, if_neg (by omega)]
    linear_combination (D * h ^ m) * hq'

theorem cr (m : ℕ) (j : ℤ) : coeff (m + 1) (D * h ^ j.natAbs) =
    coeff m (D * h ^ (j - 1).natAbs) + coeff m (D * h ^ j.natAbs) +
      coeff m (D * h ^ (j + 1).natAbs) +
      (if 1 ≤ m then coeff (m - 1) (D * h ^ j.natAbs) else 0) := by
  conv_lhs => rw [ser j]
  rw [map_add, map_add, coeff_succ_X_mul, coeff_X_pow_mul', map_add, map_add]
  have : coeff (m + 1) (if j = 0 then (1 : PowerSeries ℚ) else 0) = 0 := by
    split_ifs <;> simp [coeff_one]
  rw [this, add_zero]
  congr 1
  split_ifs with h1 h2 h2 <;> first | rfl | omega

theorem vanish (m k : ℕ) (hmk : m < k) : coeff m (D * h ^ k) = 0 := by
  obtain ⟨g, hg⟩ : X ∣ h := X_dvd_iff.mpr h0
  rw [hg, mul_pow, mul_left_comm, coeff_X_pow_mul', if_neg (by omega)]

theorem c0 (j : ℤ) : coeff 0 (D * h ^ j.natAbs) = if j = 0 then 1 else 0 := by
  rw [coeff_zero_eq_constantCoeff_apply, map_mul, map_pow, D0, h0, one_mul]
  split_ifs with hj
  · subst hj; simp
  · rw [zero_pow (by omega)]

theorem TC : ∀ n k : ℕ, (T n k : ℚ) = coeff n (D * h ^ ((k : ℤ) - n).natAbs) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k
    match n with
    | 0 =>
      rw [c0]
      simp [T]
    | 1 =>
      rw [cr 0, c0, c0, c0]
      simp only [T, Nat.one_le_iff_ne_zero, ne_eq, not_true, if_false, add_zero]
      rcases k with _ | _ | _ | k <;> simp
      all_goals (split_ifs <;> first | omega | norm_num)
    | n + 2 =>
      have e : ((k : ℤ) - ((n + 2 : ℕ) : ℤ)) = ((k : ℤ) - (n + 2 : ℤ)) := by push_cast; ring
      rw [e, cr (n + 1)]
      rw [T]
      simp only [show 1 ≤ n + 1 by omega, if_true, show n + 1 - 1 = n by omega]
      push_cast
      rw [ih (n + 1) (by omega) k]
      have A1 : ((k : ℤ) - ((n + 1 : ℕ) : ℤ)).natAbs = ((k : ℤ) - (n + 2) + 1).natAbs := by
        congr 1; push_cast; ring
      rw [A1]
      by_cases hk2 : 2 ≤ k
      · rw [if_pos (by omega), if_pos hk2, if_pos hk2, ih (n + 1) (by omega) (k - 1),
          ih (n + 1) (by omega) (k - 2), ih n (by omega) (k - 2)]
        have B1 : (((k - 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ)).natAbs = ((k : ℤ) - (n + 2)).natAbs := by
          congr 1; push_cast [show 1 ≤ k by omega]; ring
        have B2 : (((k - 2 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ)).natAbs =
            ((k : ℤ) - (n + 2) - 1).natAbs := by
          congr 1; push_cast [hk2]; ring
        have B3 : (((k - 2 : ℕ) : ℤ) - (n : ℤ)).natAbs = ((k : ℤ) - (n + 2)).natAbs := by
          congr 1; push_cast [hk2]; ring
        rw [B1, B2, B3]
        ring
      · rw [if_neg hk2, if_neg hk2]
        have V1 : coeff (n + 1) (D * h ^ ((k : ℤ) - (n + 2) - 1).natAbs) = 0 :=
          vanish _ _ (by omega)
        have V2 : coeff n (D * h ^ ((k : ℤ) - (n + 2)).natAbs) = 0 := vanish _ _ (by omega)
        rw [V1, V2]
        by_cases hk1 : 1 ≤ k
        · rw [if_pos hk1, ih (n + 1) (by omega) (k - 1)]
          have B1 : (((k - 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ)).natAbs =
              ((k : ℤ) - (n + 2)).natAbs := by
            congr 1; push_cast [hk1]; ring
          rw [B1]; ring
        · rw [if_neg hk1]
          have V3 : coeff (n + 1) (D * h ^ ((k : ℤ) - (n + 2)).natAbs) = 0 :=
            vanish _ _ (by omega)
          rw [V3]; ring

theorem a_coeff (n : ℕ) : (a n : ℚ) = coeff n (D * h ^ 3) := by
  rw [a, TC]
  congr 3
  push_cast
  omega

theorem hq2 : X * h ^ 2 - (1 - X - X ^ 2) * h + X = 0 := by
  linear_combination (-1 : PowerSeries ℚ) * hq

theorem hDS2 : D * (1 - X - X ^ 2 - 2 * X * h) = 1 := hDS

@[simp] theorem dnum (n : ℕ) [n.AtLeastTwo] : d⁄dX ℚ (no_index (OfNat.ofNat n : PowerSeries ℚ)) = 0 := by
  rw [← Nat.cast_ofNat]
  exact Derivation.map_natCast _ n


private noncomputable def Q : PowerSeries ℚ := 1 - 2 * X - 5 * X ^ 2 + 2 * X ^ 3 + X ^ 4
private noncomputable def Qp : PowerSeries ℚ := -2 - 10 * X + 6 * X ^ 2 + 4 * X ^ 3

private theorem hS2 : S ^ 2 = Q := by
  unfold S Q
  linear_combination 4 * X * hq2

private theorem dQ : d⁄dX ℚ Q = Qp := by
  unfold Q Qp
  simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow,
    smul_eq_mul, nsmul_eq_mul, derivative_X, Derivation.map_one_eq_zero, dnum]
  ring

private theorem hQD : 2 * Q * d⁄dX ℚ D = -Qp * D := by
  have h1 := congrArg (d⁄dX ℚ) hS2
  have h2 := congrArg (d⁄dX ℚ) hDS
  simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul,
    Derivation.map_one_eq_zero, dQ] at h1 h2
  linear_combination 2 * S * h2 - D * h1 - 2 * (d⁄dX ℚ D) * hS2

noncomputable def E0 : PowerSeries ℚ := h ^ 3 * D
noncomputable def E1 : PowerSeries ℚ := (X : PowerSeries ℚ) * d⁄dX ℚ E0
noncomputable def E2 : PowerSeries ℚ := (X : PowerSeries ℚ) * d⁄dX ℚ E1
noncomputable def E3 : PowerSeries ℚ := (X : PowerSeries ℚ) * d⁄dX ℚ E2

private theorem hE1 : (X : PowerSeries ℚ) * d⁄dX ℚ E0 = E1 := rfl
private theorem hE2 : (X : PowerSeries ℚ) * d⁄dX ℚ E1 = E2 := rfl
private theorem hE3 : (X : PowerSeries ℚ) * d⁄dX ℚ E2 = E3 := rfl

private noncomputable def P0 : PowerSeries ℚ :=
  4 - 12 * X - 12 * X ^ 2 + 32 * X ^ 3 + 12 * X ^ 4 - 12 * X ^ 5 - 4 * X ^ 6
private noncomputable def R0 : PowerSeries ℚ :=
  -4 + 8 * X + 8 * X ^ 2 - 8 * X ^ 3 - 4 * X ^ 4

private theorem hF0 : 8 * X ^ 3 * Q ^ 0 * E0 = P0 * D + Q ^ 0 * R0 := by
  have h2xh : 2 * X * h = 1 - X - X ^ 2 - S := by unfold S; ring
  have hA : (2 * X * h) ^ 3 * D = (1 - X - X ^ 2 - S) ^ 3 * D := by rw [h2xh]
  have hB : (1 - X - X ^ 2 - S) ^ 3 * D =
      (1 - X - X ^ 2) ^ 3 * D + 3 * (1 - X - X ^ 2) * S ^ 2 * D -
      3 * (1 - X - X ^ 2) ^ 2 * (D * S) - S ^ 2 * (D * S) := by ring
  rw [hS2, hDS] at hB
  unfold E0 P0 R0 Q at *
  linear_combination hA + hB

private theorem step_eq (k : ℕ) (E P R P' R' : PowerSeries ℚ)
    (hE : 8 * X ^ 3 * Q ^ k * E = P * D + Q ^ k * R)
    (hP : 2 * P' = 2 * X * Q * d⁄dX ℚ P - (6 * Q + ((2 * k + 1 : ℕ) : PowerSeries ℚ) * X * Qp) * P)
    (hR : R' = X * d⁄dX ℚ R - 3 * R) :
    8 * X ^ 3 * Q ^ (k + 1) * (X * d⁄dX ℚ E) = P' * D + Q ^ (k + 1) * R' := by
  have h2 : 2 * (8 * X ^ 3 * Q ^ (k + 1) * (X * d⁄dX ℚ E) - (P' * D + Q ^ (k + 1) * R')) = 0 := by
    have hmul : (2 * X * Q) * (d⁄dX ℚ (8 * X ^ 3 * Q ^ k * E)) =
        (2 * X * Q) * (d⁄dX ℚ (P * D + Q ^ k * R)) := congrArg (2 * X * Q * ·) (congrArg (d⁄dX ℚ) hE)
    simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
      nsmul_eq_mul, derivative_X, dnum, dQ] at hmul
    rcases k with _ | k
    · simp only [pow_zero, mul_one, zero_mul, Nat.cast_zero, Nat.mul_zero, zero_add, Nat.cast_one,
        one_mul] at hmul hE hP ⊢
      linear_combination hmul + X * P * hQD - 6 * Q * hE - D * hP - 2 * Q * hR
    · have hpow : Q * Q ^ k = Q ^ (k + 1) := by rw [pow_succ']
      simp only [Nat.add_sub_cancel] at hmul
      push_cast at hmul hP ⊢
      linear_combination hmul + X * P * hQD - (6 * Q + 2 * ((k : PowerSeries ℚ) + 1) * X * Qp) * hE -
        D * hP - 2 * Q ^ (k + 2) * hR +
        (16 * X ^ 4 * ((k : PowerSeries ℚ) + 1) * Qp * E - 2 * X * ((k : PowerSeries ℚ) + 1) * Qp * R) * hpow
  have h2ne : (2 : PowerSeries ℚ) ≠ 0 := by
    intro h0'; have := congrArg constantCoeff h0'; norm_num [map_ofNat] at this
  exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left h2ne)

private noncomputable def P1 : PowerSeries ℚ :=
  -12 + 52 * X + 32 * X ^ 2 - 252 * X ^ 3 - 12 * X ^ 4 + 232 * X ^ 5 - 36 * X ^ 6 +
    4 * X ^ 7 + 16 * X ^ 8 - 12 * X ^ 9 - 4 * X ^ 10
private noncomputable def R1 : PowerSeries ℚ :=
  12 - 16 * X - 8 * X ^ 2 - 4 * X ^ 4

private theorem hF1 : 8 * X ^ 3 * Q ^ 1 * E1 = P1 * D + Q ^ 1 * R1 := by
  refine step_eq 0 E0 P0 R0 P1 R1 hF0 ?_ ?_
  · unfold P1 P0 Q Qp
    simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow,
      smul_eq_mul, nsmul_eq_mul, derivative_X, dnum]
    ring
  · unfold R1 R0
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow,
      smul_eq_mul, nsmul_eq_mul, derivative_X, dnum]
    ring

private noncomputable def P2 : PowerSeries ℚ :=
  36 - 212 * X - 28 * X ^ 2 + 1640 * X ^ 3 - 696 * X ^ 4 - 4096 * X ^ 5 + 1584 * X ^ 6 +
    2880 * X ^ 7 - 1040 * X ^ 8 - 1024 * X ^ 9 + 24 * X ^ 10 + 232 * X ^ 11 + 28 * X ^ 12 -
    20 * X ^ 13 - 4 * X ^ 14
private noncomputable def R2 : PowerSeries ℚ :=
  -36 + 32 * X + 8 * X ^ 2 - 4 * X ^ 4

private theorem hF2 : 8 * X ^ 3 * Q ^ 2 * E2 = P2 * D + Q ^ 2 * R2 := by
  refine step_eq 1 E1 P1 R1 P2 R2 hF1 ?_ ?_
  · unfold P2 P1 Q Qp
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow,
      smul_eq_mul, nsmul_eq_mul, derivative_X, dnum]
    ring
  · unfold R2 R1
    simp only [map_sub, Derivation.leibniz, Derivation.leibniz_pow,
      smul_eq_mul, nsmul_eq_mul, derivative_X, dnum]
    ring

private noncomputable def P3 : PowerSeries ℚ :=
  -108 + 820 * X - 440 * X ^ 2 - 8372 * X ^ 3 + 10224 * X ^ 4 + 33740 * X ^ 5 - 37556 * X ^ 6 -
    58856 * X ^ 7 + 53320 * X ^ 8 + 31968 * X ^ 9 - 23912 * X ^ 10 - 5320 * X ^ 11 + 5732 * X ^ 12 +
    28 * X ^ 13 - 144 * X ^ 14 + 188 * X ^ 15 - 8 * X ^ 16 - 28 * X ^ 17 - 4 * X ^ 18
private noncomputable def R3 : PowerSeries ℚ :=
  108 - 64 * X - 8 * X ^ 2 - 4 * X ^ 4

private theorem hF3 : 8 * X ^ 3 * Q ^ 3 * E3 = P3 * D + Q ^ 3 * R3 := by
  refine step_eq 2 E2 P2 R2 P3 R3 hF2 ?_ ?_
  · unfold P3 P2 Q Qp
    simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow,
      smul_eq_mul, nsmul_eq_mul, derivative_X, dnum]
    ring
  · unfold R3 R2
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow,
      smul_eq_mul, nsmul_eq_mul, derivative_X, dnum]
    ring

theorem key : (X : PowerSeries ℚ) ^ 0 * (18 * E0 + (-9) * E1 + (-2) * E2 + 1 * E3) +
    (X : PowerSeries ℚ) ^ 1 * (1 * E0 + 2 * E1 + (-1) * E2 + (-2) * E3) +
    (X : PowerSeries ℚ) ^ 2 * ((-18) * E0 + (-28) * E1 + (-15) * E2 + (-5) * E3) +
    (X : PowerSeries ℚ) ^ 3 * (9 * E0 + 18 * E1 + 11 * E2 + 2 * E3) +
    (X : PowerSeries ℚ) ^ 4 * ((-20) * E0 + 11 * E1 + 8 * E2 + 1 * E3) = 0 := by
  have hQne : Q ≠ 0 := by
    intro h0'; have := congrArg constantCoeff h0'; simp [Q] at this
  have h8ne : (8 : PowerSeries ℚ) ≠ 0 := by
    intro h0'; have := congrArg constantCoeff h0'; norm_num [map_ofNat] at this
  have hfac : (8 * X ^ 3 * Q ^ 3 : PowerSeries ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h8ne (pow_ne_zero 3 PowerSeries.X_ne_zero)) (pow_ne_zero 3 hQne)
  refine (mul_eq_zero.mp ?_).resolve_left hfac
  have hPsum : (18 + X - 18 * X ^ 2 + 9 * X ^ 3 - 20 * X ^ 4) * Q ^ 3 * P0 +
      (-9 + 2 * X - 28 * X ^ 2 + 18 * X ^ 3 + 11 * X ^ 4) * Q ^ 2 * P1 +
      (-2 - X - 15 * X ^ 2 + 11 * X ^ 3 + 8 * X ^ 4) * Q * P2 +
      (1 - 2 * X - 5 * X ^ 2 + 2 * X ^ 3 + X ^ 4) * P3 = 0 := by
    unfold Q P0 P1 P2 P3; ring
  have hRsum : (18 + X - 18 * X ^ 2 + 9 * X ^ 3 - 20 * X ^ 4) * R0 +
      (-9 + 2 * X - 28 * X ^ 2 + 18 * X ^ 3 + 11 * X ^ 4) * R1 +
      (-2 - X - 15 * X ^ 2 + 11 * X ^ 3 + 8 * X ^ 4) * R2 +
      (1 - 2 * X - 5 * X ^ 2 + 2 * X ^ 3 + X ^ 4) * R3 = 0 := by
    unfold R0 R1 R2 R3; ring
  linear_combination
    (18 + X - 18 * X ^ 2 + 9 * X ^ 3 - 20 * X ^ 4) * Q ^ 3 * hF0 +
    (-9 + 2 * X - 28 * X ^ 2 + 18 * X ^ 3 + 11 * X ^ 4) * Q ^ 2 * hF1 +
    (-2 - X - 15 * X ^ 2 + 11 * X ^ 3 + 8 * X ^ 4) * Q * hF2 +
    (1 - 2 * X - 5 * X ^ 2 + 2 * X ^ 3 + X ^ 4) * hF3 +
    D * hPsum + Q ^ 3 * hRsum

theorem cX (G : PowerSeries ℚ) (m : ℕ) : coeff m (X * d⁄dX ℚ G) = m * coeff m G := by
  rcases m with _ | m
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

theorem cE1 (m : ℕ) : coeff m E1 = m * coeff m E0 := by rw [← hE1, cX]
theorem cE2 (m : ℕ) : coeff m E2 = (m : ℚ) ^ 2 * coeff m E0 := by rw [← hE2, cX, cE1]; ring
theorem cE3 (m : ℕ) : coeff m E3 = (m : ℚ) ^ 3 * coeff m E0 := by rw [← hE3, cX, cE2]; ring

theorem aE (n : ℕ) : (a n : ℚ) = coeff n E0 := by rw [a_coeff, E0, mul_comm]

theorem keyC : (X : PowerSeries ℚ) ^ 0 * (C (18 : ℚ) * E0 + C (-9 : ℚ) * E1 + C (-2 : ℚ) * E2 + C (1 : ℚ) * E3) +
    (X : PowerSeries ℚ) ^ 1 * (C (1 : ℚ) * E0 + C (2 : ℚ) * E1 + C (-1 : ℚ) * E2 + C (-2 : ℚ) * E3) +
    (X : PowerSeries ℚ) ^ 2 * (C (-18 : ℚ) * E0 + C (-28 : ℚ) * E1 + C (-15 : ℚ) * E2 + C (-5 : ℚ) * E3) +
    (X : PowerSeries ℚ) ^ 3 * (C (9 : ℚ) * E0 + C (18 : ℚ) * E1 + C (11 : ℚ) * E2 + C (2 : ℚ) * E3) +
    (X : PowerSeries ℚ) ^ 4 * (C (-20 : ℚ) * E0 + C (11 : ℚ) * E1 + C (8 : ℚ) * E2 + C (1 : ℚ) * E3) = 0 := by
  simp only [map_neg, map_ofNat, map_one]
  linear_combination key

theorem solution_main : ∀ n : ℕ, 4 ≤ n →
    ((n : ℤ) - 2) * ((n : ℤ) - 3) * ((n : ℤ) + 3) * (a n : ℤ)
      - (n : ℤ) * (2 * (n : ℤ) - 1) * ((n : ℤ) - 2) * (a (n - 1) : ℤ)
      - ((n : ℤ) - 1) * (5 * (n : ℤ) ^ 2 - 10 * (n : ℤ) + 18) * (a (n - 2) : ℤ)
      + (n : ℤ) * (2 * (n : ℤ) - 3) * ((n : ℤ) - 2) * (a (n - 3) : ℤ)
      + (n : ℤ) * ((n : ℤ) + 1) * ((n : ℤ) - 5) * (a (n - 4) : ℤ) = 0 := by
  intro n hn
  have K := congrArg (coeff n) keyC
  simp only [map_add, map_zero, coeff_X_pow_mul', mul_add, coeff_C_mul] at K
  rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega),
    if_pos (by omega)] at K
  simp only [one_mul, Nat.sub_zero, cE1, cE2, cE3, ← aE] at K
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega,
    show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega] at K ⊢
  have K' : ((((m + 4 : ℕ) : ℤ) - 2) * (((m + 4 : ℕ) : ℤ) - 3) * (((m + 4 : ℕ) : ℤ) + 3) * (a (m + 4) : ℤ)
      - ((m + 4 : ℕ) : ℤ) * (2 * ((m + 4 : ℕ) : ℤ) - 1) * (((m + 4 : ℕ) : ℤ) - 2) * (a (m + 3) : ℤ)
      - (((m + 4 : ℕ) : ℤ) - 1) * (5 * ((m + 4 : ℕ) : ℤ) ^ 2 - 10 * ((m + 4 : ℕ) : ℤ) + 18) * (a (m + 2) : ℤ)
      + ((m + 4 : ℕ) : ℤ) * (2 * ((m + 4 : ℕ) : ℤ) - 3) * (((m + 4 : ℕ) : ℤ) - 2) * (a (m + 1) : ℤ)
      + ((m + 4 : ℕ) : ℤ) * (((m + 4 : ℕ) : ℤ) + 1) * (((m + 4 : ℕ) : ℤ) - 5) * (a m : ℤ) : ℚ) = 0 := by
    push_cast at K ⊢
    linear_combination K
  exact_mod_cast K'

end OMA.S_oeis_a267192

theorem OMA.solution : type_of% @OMA.S_oeis_a267192.main := OMA.S_oeis_a267192.solution_main
