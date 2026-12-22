import OMAStatements.S_aist_real_grothendieck_constant

/-!
# Reduction `aist-real-grothendieck-constant.R3`

Reduces the real Grothendieck constant bounds (`1.773 ≤ K_G < 1.77987164`) to:
- `H1`: upper bound `∃ K < 177987164 / 100000000` restricted to `3 ≤ m ≤ n` and `2 ≤ d`;
- `H2`: countable quantized lower bound (`1773 / 1000 - 1 / (r + 1)`) on the unit ball in `ℝ^d`.

Proves unconditionally:
1. `m = 0` and `m = 1` with `K = 1`, and **`m = 2` with `K = √2 < 1.77987164`** via the
   orthogonal decomposition `u = (x₀ + x₁)/2`, `v = (x₀ - x₁)/2` and Cauchy-Schwarz.
2. Transpose duality reducing arbitrary `(m, n)` to `m ≤ n` (hence discharging `n ≤ 2` as well).
3. Hilbert-dimension discharge of `d = 0` (vacuous) and `d = 1` (`K = 1`).
4. Isometric unit-ball-to-unit-sphere lift in `ℝ^(d + 2)` and rational threshold quantization
   `1773 / 1000 - 1 / (r + 1)` via monotonicity in `K`.
-/

namespace OMA.R_aist_real_grothendieck_constant_R3

open OMA.S_aist_real_grothendieck_constant
open scoped BigOperators

private lemma inner_abs_le_sqrt {d : ℕ} (w y : Fin d → ℝ)
    (hy : ∑ k, y k ^ 2 = 1) :
    |∑ k, w k * y k| ≤ Real.sqrt (∑ k, w k ^ 2) := by
  have hsum_nn : 0 ≤ ∑ k, w k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  by_cases hz : ∑ k, w k ^ 2 = 0
  · rw [hz, Real.sqrt_zero]
    have hall : ∀ k : Fin d, w k = 0 := by
      intro k
      have hk : w k ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (w j)).mp hz k (Finset.mem_univ k)
      exact sq_eq_zero_iff.mp hk
    simp [hall]
  · have hsum_pos : 0 < ∑ k, w k ^ 2 := lt_of_le_of_ne hsum_nn (Ne.symm hz)
    let W : ℝ := Real.sqrt (∑ k, w k ^ 2)
    have hW_pos : 0 < W := Real.sqrt_pos.mpr hsum_pos
    have hW_sq : W ^ 2 = ∑ k, w k ^ 2 := Real.sq_sqrt hsum_nn
    have h2 : 2 * |∑ k, w k * y k| / W ≤ 2 := by
      calc
        2 * |∑ k, w k * y k| / W
            ≤ 2 * (∑ k, |w k * y k|) / W := by
              gcongr
              exact Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k, (2 * (|w k| / W) * |y k|) := by
              rw [Finset.mul_sum, Finset.sum_div]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [abs_mul]
              ring
        _ ≤ ∑ k, ((|w k| / W) ^ 2 + |y k| ^ 2) := by
              refine Finset.sum_le_sum fun k _ => ?_
              nlinarith [sq_nonneg (|w k| / W - |y k|)]
        _ = (∑ k, w k ^ 2) / W ^ 2 + ∑ k, y k ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_div]
              congr 1
              · refine Finset.sum_congr rfl fun k _ => ?_
                rw [div_pow, sq_abs]
              · refine Finset.sum_congr rfl fun k _ => sq_abs _
        _ = 1 + 1 := by
              rw [hW_sq, div_self hsum_pos.ne', hy]
        _ = 2 := by norm_num
    have hmul : 2 * |∑ k, w k * y k| ≤ 2 * W := (div_le_iff₀ hW_pos).mp h2
    linarith

private lemma exists_sign_abs_sum {n : ℕ} (c : Fin n → ℝ) :
    ∃ t : Fin n → ℝ, (∀ j, t j = 1 ∨ t j = -1) ∧
      ∑ j, |c j| = |∑ j, c j * t j| := by
  let t : Fin n → ℝ := fun j => if 0 ≤ c j then 1 else -1
  refine ⟨t, fun j => by dsimp [t]; split_ifs <;> simp, ?_⟩
  have hterm : ∀ j, c j * t j = |c j| := by
    intro j
    dsimp [t]
    split_ifs with h
    · rw [mul_one, abs_of_nonneg h]
    · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]
  simp_rw [hterm]
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]

private lemma works_zero_rows {n d : ℕ} (K : ℝ)
    (a : Fin 0 → Fin n → ℝ) (x : Fin 0 → Fin d → ℝ) (y : Fin n → Fin d → ℝ) :
    ∃ s : Fin 0 → ℝ, ∃ t : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ (∀ j, t j = 1 ∨ t j = -1) ∧
      |∑ i, ∑ j, a i j * ∑ k, x i k * y j k| ≤ K * |∑ i, ∑ j, a i j * s i * t j| :=
  ⟨Fin.elim0, fun _ => 1, fun i => Fin.elim0 i, fun _ => Or.inl rfl, by simp⟩

private lemma works_one_row {n d : ℕ} {K : ℝ} (hK : 1 ≤ K)
    (a : Fin 1 → Fin n → ℝ) (x : Fin 1 → Fin d → ℝ) (y : Fin n → Fin d → ℝ)
    (hx : ∀ i, ∑ k, x i k ^ 2 = 1) (hy : ∀ j, ∑ k, y j k ^ 2 = 1) :
    ∃ s : Fin 1 → ℝ, ∃ t : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ (∀ j, t j = 1 ∨ t j = -1) ∧
      |∑ i, ∑ j, a i j * ∑ k, x i k * y j k| ≤ K * |∑ i, ∑ j, a i j * s i * t j| := by
  obtain ⟨t, ht, hsum⟩ := exists_sign_abs_sum (fun j => a 0 j)
  refine ⟨fun _ => 1, t, fun _ => Or.inl rfl, ht, ?_⟩
  simp only [Fin.sum_univ_one, mul_one]
  have hle : |∑ j, a 0 j * ∑ k, x 0 k * y j k| ≤ ∑ j, |a 0 j| := by
    calc
      |∑ j, a 0 j * ∑ k, x 0 k * y j k|
          ≤ ∑ j, |a 0 j * ∑ k, x 0 k * y j k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, |a 0 j| * |∑ k, x 0 k * y j k| := by simp_rw [abs_mul]
      _ ≤ ∑ j, |a 0 j| * 1 := by
            refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hcs := inner_abs_le_sqrt (x 0) (y j) (hy j)
            rwa [hx 0, Real.sqrt_one] at hcs
      _ = ∑ j, |a 0 j| := by simp
  rw [hsum] at hle
  have hnn : 0 ≤ |∑ j, a 0 j * t j| := abs_nonneg _
  nlinarith

private lemma works_two_rows {n d : ℕ} {K : ℝ} (hK : Real.sqrt 2 ≤ K)
    (a : Fin 2 → Fin n → ℝ) (x : Fin 2 → Fin d → ℝ) (y : Fin n → Fin d → ℝ)
    (hx : ∀ i, ∑ k, x i k ^ 2 = 1) (hy : ∀ j, ∑ k, y j k ^ 2 = 1) :
    ∃ s : Fin 2 → ℝ, ∃ t : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ (∀ j, t j = 1 ∨ t j = -1) ∧
      |∑ i, ∑ j, a i j * ∑ k, x i k * y j k| ≤ K * |∑ i, ∑ j, a i j * s i * t j| := by
  let u : Fin d → ℝ := fun k => (x 0 k + x 1 k) / 2
  let v : Fin d → ℝ := fun k => (x 0 k - x 1 k) / 2
  have huv_sq : (∑ k, u k ^ 2) + (∑ k, v k ^ 2) = 1 := by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ k : Fin d, u k ^ 2 + v k ^ 2 = (x 0 k ^ 2 + x 1 k ^ 2) / 2 := fun k => by
      dsimp only [u, v]; ring
    simp_rw [hpt, ← Finset.sum_div, Finset.sum_add_distrib, hx 0, hx 1]
    norm_num
  let U : ℝ := Real.sqrt (∑ k, u k ^ 2)
  let V : ℝ := Real.sqrt (∑ k, v k ^ 2)
  have hU_nn : 0 ≤ U := Real.sqrt_nonneg _
  have hV_nn : 0 ≤ V := Real.sqrt_nonneg _
  have hUV_sq : U ^ 2 + V ^ 2 = 1 := by
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), huv_sq]
  let A : ℝ := ∑ j, |a 0 j + a 1 j|
  let B : ℝ := ∑ j, |a 0 j - a 1 j|
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hdecomp :
      (∑ i : Fin 2, ∑ j, a i j * ∑ k, x i k * y j k) =
        (∑ j, (a 0 j + a 1 j) * ∑ k, u k * y j k) +
        (∑ j, (a 0 j - a 1 j) * ∑ k, v k * y j k) := by
    rw [Fin.sum_univ_two, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [u, v]
    ring
  have hbound : |∑ i : Fin 2, ∑ j, a i j * ∑ k, x i k * y j k| ≤ U * A + V * B := by
    rw [hdecomp]
    have h1 : |∑ j, (a 0 j + a 1 j) * ∑ k, u k * y j k| ≤ U * A := by
      calc
        |∑ j, (a 0 j + a 1 j) * ∑ k, u k * y j k|
            ≤ ∑ j, |(a 0 j + a 1 j) * ∑ k, u k * y j k| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j, |a 0 j + a 1 j| * |∑ k, u k * y j k| := by simp_rw [abs_mul]
        _ ≤ ∑ j, |a 0 j + a 1 j| * U :=
              Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_left (inner_abs_le_sqrt u (y j) (hy j)) (abs_nonneg _)
        _ = U * A := by rw [← Finset.sum_mul, mul_comm]
    have h2 : |∑ j, (a 0 j - a 1 j) * ∑ k, v k * y j k| ≤ V * B := by
      calc
        |∑ j, (a 0 j - a 1 j) * ∑ k, v k * y j k|
            ≤ ∑ j, |(a 0 j - a 1 j) * ∑ k, v k * y j k| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j, |a 0 j - a 1 j| * |∑ k, v k * y j k| := by simp_rw [abs_mul]
        _ ≤ ∑ j, |a 0 j - a 1 j| * V :=
              Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_left (inner_abs_le_sqrt v (y j) (hy j)) (abs_nonneg _)
        _ = V * B := by rw [← Finset.sum_mul, mul_comm]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hsqrt2 : U * A + V * B ≤ Real.sqrt 2 * max A B := by
    have hM_nn : 0 ≤ max A B := le_trans hA_nn (le_max_left _ _)
    have hA_le : A ≤ max A B := le_max_left _ _
    have hB_le : B ≤ max A B := le_max_right _ _
    have hcs : (U * A + V * B) ^ 2 ≤ (U ^ 2 + V ^ 2) * (A ^ 2 + B ^ 2) := by
      nlinarith [sq_nonneg (U * B - V * A)]
    have hAB : A ^ 2 + B ^ 2 ≤ 2 * (max A B) ^ 2 := by nlinarith
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq_le : (U * A + V * B) ^ 2 ≤ (Real.sqrt 2 * max A B) ^ 2 := by
      rw [hUV_sq, one_mul] at hcs
      calc
        (U * A + V * B) ^ 2 ≤ 2 * (max A B) ^ 2 := hcs.trans hAB
        _ = (Real.sqrt 2 * max A B) ^ 2 := by rw [mul_pow, hsq2]
    have hR_nn : 0 ≤ Real.sqrt 2 * max A B := mul_nonneg (Real.sqrt_nonneg _) hM_nn
    nlinarith [hsq_le, hR_nn]
  have hmain : |∑ i : Fin 2, ∑ j, a i j * ∑ k, x i k * y j k| ≤ K * max A B := by
    have hM_nn : 0 ≤ max A B := le_trans hA_nn (le_max_left _ _)
    exact (hbound.trans hsqrt2).trans (mul_le_mul_of_nonneg_right hK hM_nn)
  by_cases hBA : B ≤ A
  · obtain ⟨t, ht, hAt⟩ := exists_sign_abs_sum (fun j => a 0 j + a 1 j)
    refine ⟨fun _ => 1, t, fun _ => Or.inl rfl, ht, ?_⟩
    have hEq : (∑ i : Fin 2, ∑ j, a i j * (1 : ℝ) * t j) = ∑ j, (a 0 j + a 1 j) * t j := by
      rw [Fin.sum_univ_two, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hEq, ← hAt]
    change _ ≤ K * A
    rwa [← max_eq_left hBA]
  · obtain ⟨t, ht, hBt⟩ := exists_sign_abs_sum (fun j => a 0 j - a 1 j)
    let s : Fin 2 → ℝ := ![1, -1]
    refine ⟨s, t, fun i => by fin_cases i <;> simp [s], ht, ?_⟩
    have hEq : (∑ i : Fin 2, ∑ j, a i j * s i * t j) = ∑ j, (a 0 j - a 1 j) * t j := by
      rw [Fin.sum_univ_two, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by simp [s]; ring
    rw [hEq, ← hBt]
    change _ ≤ K * B
    rwa [← max_eq_right (le_of_not_ge hBA)]

private lemma works_dim_one {m n : ℕ} {K : ℝ} (hK : 1 ≤ K)
    (a : Fin m → Fin n → ℝ) (x : Fin m → Fin 1 → ℝ) (y : Fin n → Fin 1 → ℝ)
    (hx : ∀ i, ∑ k, x i k ^ 2 = 1) (hy : ∀ j, ∑ k, y j k ^ 2 = 1) :
    ∃ s : Fin m → ℝ, ∃ t : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ (∀ j, t j = 1 ∨ t j = -1) ∧
      |∑ i, ∑ j, a i j * ∑ k, x i k * y j k| ≤ K * |∑ i, ∑ j, a i j * s i * t j| := by
  refine ⟨fun i => x i 0, fun j => y j 0, ?_, ?_, ?_⟩
  · intro i
    have hi : x i 0 ^ 2 = 1 := by simpa using hx i
    exact sq_eq_one_iff.mp hi
  · intro j
    have hj : y j 0 ^ 2 = 1 := by simpa using hy j
    exact sq_eq_one_iff.mp hj
  · have hEq : (∑ i, ∑ j, a i j * ∑ k : Fin 1, x i k * y j k) =
        ∑ i, ∑ j, a i j * x i 0 * y j 0 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp [mul_assoc]
    rw [hEq]
    have hnn : 0 ≤ |∑ i, ∑ j, a i j * x i 0 * y j 0| := abs_nonneg _
    nlinarith

private lemma works_transpose_local {m n d : ℕ} {K : ℝ}
    (h : ∀ (a' : Fin n → Fin m → ℝ) (x' : Fin n → Fin d → ℝ) (y' : Fin m → Fin d → ℝ),
      (∀ j, ∑ k, x' j k ^ 2 = 1) → (∀ i, ∑ k, y' i k ^ 2 = 1) →
        ∃ s : Fin n → ℝ, ∃ t : Fin m → ℝ, (∀ j, s j = 1 ∨ s j = -1) ∧ (∀ i, t i = 1 ∨ t i = -1) ∧
          |∑ j, ∑ i, a' j i * ∑ k, x' j k * y' i k| ≤ K * |∑ j, ∑ i, a' j i * s j * t i|)
    (a : Fin m → Fin n → ℝ) (x : Fin m → Fin d → ℝ) (y : Fin n → Fin d → ℝ)
    (hx : ∀ i, ∑ k, x i k ^ 2 = 1) (hy : ∀ j, ∑ k, y j k ^ 2 = 1) :
    ∃ s : Fin m → ℝ, ∃ t : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ (∀ j, t j = 1 ∨ t j = -1) ∧
      |∑ i, ∑ j, a i j * ∑ k, x i k * y j k| ≤ K * |∑ i, ∑ j, a i j * s i * t j| := by
  obtain ⟨s', t', hs', ht', hle⟩ := h (fun j i => a i j) y x hy hx
  refine ⟨t', s', ht', hs', ?_⟩
  have hL : (∑ i, ∑ j, a i j * ∑ k, x i k * y j k) =
      ∑ j, ∑ i, a i j * ∑ k, y j k * x i k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    congr 1
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hR : (∑ i, ∑ j, a i j * t' i * s' j) = ∑ j, ∑ i, a i j * s' j * t' i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [hL, hR]
  exact hle

private lemma ball_to_sphere_lift {m n d : ℕ}
    (x : Fin m → Fin d → ℝ) (y : Fin n → Fin d → ℝ)
    (hx : ∀ i, ∑ k, x i k ^ 2 ≤ 1) (hy : ∀ j, ∑ k, y j k ^ 2 ≤ 1) :
    ∃ (X : Fin m → Fin (d + 2) → ℝ) (Y : Fin n → Fin (d + 2) → ℝ),
      (∀ i, ∑ k, X i k ^ 2 = 1) ∧ (∀ j, ∑ k, Y j k ^ 2 = 1) ∧
      ∀ i j, ∑ k, X i k * Y j k = ∑ k, x i k * y j k := by
  let X : Fin m → Fin (d + 2) → ℝ := fun i k =>
    if hk : k.val < d then x i ⟨k.val, hk⟩
    else if k.val = d then Real.sqrt (1 - ∑ r, x i r ^ 2)
    else 0
  let Y : Fin n → Fin (d + 2) → ℝ := fun j k =>
    if hk : k.val < d then y j ⟨k.val, hk⟩
    else if k.val = d then 0
    else Real.sqrt (1 - ∑ r, y j r ^ 2)
  refine ⟨X, Y, ?_, ?_, ?_⟩
  · intro i
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hmain : ∑ k : Fin d, X i k.castSucc.castSucc ^ 2 = ∑ r : Fin d, x i r ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [X, k.isLt]
    have hd1 : X i (Fin.last d).castSucc ^ 2 = 1 - ∑ r : Fin d, x i r ^ 2 := by
      simp only [X, Fin.val_castSucc, Fin.val_last, lt_irrefl, ↓reduceDIte, ↓reduceIte]
      exact Real.sq_sqrt (sub_nonneg.mpr (hx i))
    have hd2 : X i (Fin.last (d + 1)) ^ 2 = 0 := by
      have h1 : ¬ (d + 1 < d) := by omega
      simp [X, h1]
    rw [hmain, hd1, hd2]
    ring
  · intro j
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hmain : ∑ k : Fin d, Y j k.castSucc.castSucc ^ 2 = ∑ r : Fin d, y j r ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Y, k.isLt]
    have hd1 : Y j (Fin.last d).castSucc ^ 2 = 0 := by
      simp [Y]
    have hd2 : Y j (Fin.last (d + 1)) ^ 2 = 1 - ∑ r : Fin d, y j r ^ 2 := by
      have h1 : ¬ (d + 1 < d) := by omega
      have h2 : ¬ (d + 1 = d) := by omega
      simp only [Y, Fin.val_last, h1, ↓reduceDIte, h2, ↓reduceIte]
      exact Real.sq_sqrt (sub_nonneg.mpr (hy j))
    rw [hmain, hd1, hd2]
    ring
  · intro i j
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hmain : ∑ k : Fin d, X i k.castSucc.castSucc * Y j k.castSucc.castSucc =
        ∑ r : Fin d, x i r * y j r := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [X, Y, k.isLt]
    have hd1 : X i (Fin.last d).castSucc * Y j (Fin.last d).castSucc = 0 := by
      simp [Y]
    have hd2 : X i (Fin.last (d + 1)) * Y j (Fin.last (d + 1)) = 0 := by
      have h1 : ¬ (d + 1 < d) := by omega
      simp [X, h1]
    rw [hmain, hd1, hd2]
    ring

/-- Upper bound `K_G < 1.77987164` restricted to `3 ≤ m ≤ n` and Hilbert dimension `2 ≤ d`. -/
def H1 : Prop :=
  ∃ K : ℝ, K < 177987164 / 100000000 ∧
    ∀ m n d : ℕ, 3 ≤ m → m ≤ n → 2 ≤ d →
      ∀ a : Fin m → Fin n → ℝ, ∀ x : Fin m → Fin d → ℝ, ∀ y : Fin n → Fin d → ℝ,
        (∀ i, ∑ k, x i k ^ 2 = 1) → (∀ j, ∑ k, y j k ^ 2 = 1) →
          ∃ s : Fin m → ℝ, ∃ t : Fin n → ℝ,
            (∀ i, s i = 1 ∨ s i = -1) ∧ (∀ j, t j = 1 ∨ t j = -1) ∧
            |∑ i, ∑ j, a i j * ∑ k, x i k * y j k| ≤ K * |∑ i, ∑ j, a i j * s i * t j|

/-- Countable quantized lower-bound witnesses on the closed unit ball in `ℝ^d` beating
`1773 / 1000 - 1 / (r + 1)` for every `r : ℕ`. -/
def H2 : Prop :=
  ∀ r : ℕ,
    ∃ (m n d : ℕ) (a : Fin m → Fin n → ℝ)
      (x : Fin m → Fin d → ℝ) (y : Fin n → Fin d → ℝ),
      (∀ i, ∑ k, x i k ^ 2 ≤ 1) ∧ (∀ j, ∑ k, y j k ^ 2 ≤ 1) ∧
      ∀ s : Fin m → ℝ, ∀ t : Fin n → ℝ,
        (∀ i, s i = 1 ∨ s i = -1) → (∀ j, t j = 1 ∨ t j = -1) →
        (1773 / 1000 - 1 / ((r + 1 : ℕ) : ℝ)) * |∑ i, ∑ j, a i j * s i * t j| <
          |∑ i, ∑ j, a i j * ∑ k, x i k * y j k|

theorem main : H1 → H2 → type_of% @OMA.S_aist_real_grothendieck_constant.main := by
  intro h1 h2
  constructor
  · rcases h1 with ⟨K₀, hK₀_lt, hK₀⟩
    let K : ℝ := max (Real.sqrt 2) K₀
    have hsqrt2_lt : Real.sqrt 2 < 177987164 / 100000000 := by
      have hsq : (Real.sqrt 2) ^ 2 < (177987164 / 100000000 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]
        norm_num
      have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
      nlinarith
    have hK_lt : K < 177987164 / 100000000 := max_lt hsqrt2_lt hK₀_lt
    have hsqrt2_le : Real.sqrt 2 ≤ K := le_max_left _ _
    have h1_le : (1 : ℝ) ≤ K := by
      have h1s : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by norm_num)
      exact h1s.trans hsqrt2_le
    have hK₀_le : K₀ ≤ K := le_max_right _ _
    have hord : ∀ m n d : ℕ, m ≤ n →
        ∀ a : Fin m → Fin n → ℝ, ∀ x : Fin m → Fin d → ℝ, ∀ y : Fin n → Fin d → ℝ,
          (∀ i, ∑ k, x i k ^ 2 = 1) → (∀ j, ∑ k, y j k ^ 2 = 1) →
            ∃ s : Fin m → ℝ, ∃ t : Fin n → ℝ,
              (∀ i, s i = 1 ∨ s i = -1) ∧ (∀ j, t j = 1 ∨ t j = -1) ∧
              |∑ i, ∑ j, a i j * ∑ k, x i k * y j k| ≤ K * |∑ i, ∑ j, a i j * s i * t j| := by
      intro m n d hmn a x y hx hy
      match m with
      | 0 => exact works_zero_rows K a x y
      | 1 => exact works_one_row h1_le a x y hx hy
      | 2 => exact works_two_rows hsqrt2_le a x y hx hy
      | m' + 3 =>
        match d with
        | 0 =>
          have h0 := hx ⟨0, by omega⟩
          simp at h0
        | 1 => exact works_dim_one h1_le a x y hx hy
        | d' + 2 =>
          obtain ⟨s, t, hs, ht, hle⟩ :=
            hK₀ (m' + 3) n (d' + 2) (by omega) hmn (by omega) a x y hx hy
          exact ⟨s, t, hs, ht, hle.trans (mul_le_mul_of_nonneg_right hK₀_le (abs_nonneg _))⟩
    refine ⟨K, hK_lt, ?_⟩
    intro m n d a x y hx hy
    by_cases hmn : m ≤ n
    · exact hord m n d hmn a x y hx hy
    · exact works_transpose_local (hord n m d (by omega)) a x y hx hy
  · intro K hKlt hWorks
    have hgap : 0 < (1773 / 1000 : ℝ) - K := by linarith
    obtain ⟨r, hr⟩ := exists_nat_one_div_lt hgap
    obtain ⟨m, n, d, a, x, y, hx, hy, hwit⟩ := h2 r
    obtain ⟨X, Y, hX, hY, hXY⟩ := ball_to_sphere_lift x y hx hy
    obtain ⟨s, t, hs, ht, hle⟩ := hWorks m n (d + 2) a X Y hX hY
    simp_rw [hXY] at hle
    have hK_le : K ≤ 1773 / 1000 - 1 / ((r + 1 : ℕ) : ℝ) := by
      have : 1 / ((r + 1 : ℕ) : ℝ) < 1773 / 1000 - K := by exact_mod_cast hr
      linarith
    have hmul : K * |∑ i, ∑ j, a i j * s i * t j| ≤
        (1773 / 1000 - 1 / ((r + 1 : ℕ) : ℝ)) * |∑ i, ∑ j, a i j * s i * t j| :=
      mul_le_mul_of_nonneg_right hK_le (abs_nonneg _)
    linarith [hwit s t hs ht, hle, hmul]

end OMA.R_aist_real_grothendieck_constant_R3
