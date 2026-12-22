import OMAStatements.S_oeis_a162171
import Mathlib

namespace OMA.S_oeis_a162171
open PowerSeries

lemma cc : constantCoeff (cos ℚ) ≠ 0 := by simp [← coeff_zero_eq_constantCoeff_apply, cos]

lemma rc : rescale (-1 : ℚ) (cos ℚ) = cos ℚ := by
  ext n; simp only [coeff_rescale, cos, coeff_mk]; split_ifs with h; simp [h.neg_one_pow]; simp

lemma rs : rescale (-1 : ℚ) (sin ℚ) = -sin ℚ := by
  ext n; simp only [coeff_rescale, map_neg, sin, coeff_mk]; split_ifs with h; simp; simp [(Nat.not_even_iff_odd.1 h).neg_one_pow]

lemma rci : rescale (-1 : ℚ) (cos ℚ)⁻¹ = (cos ℚ)⁻¹ := by
  have := congrArg (rescale (-1 : ℚ)) (PowerSeries.mul_inv_cancel _ cc)
  rw [map_mul, map_one, rc] at this
  rwa [eq_inv_iff_mul_eq_one cc, mul_comm]

lemma coe {f : ℚ⟦X⟧} (hf : rescale (-1 : ℚ) f = f) {n : ℕ}
    (hn : n % 2 = 1) : coeff n f = 0 := by
  have h := congrArg (coeff n) hf
  rw [coeff_rescale, (Nat.odd_iff.mpr hn).neg_one_pow] at h
  linarith

lemma ceo {f : ℚ⟦X⟧} (hf : rescale (-1 : ℚ) f = -f) {n : ℕ}
    (hn : n % 2 = 0) : coeff n f = 0 := by
  have h := congrArg (coeff n) hf
  rw [coeff_rescale, (Nat.even_iff.mpr hn).neg_one_pow, map_neg] at h
  linarith

lemma rx : rescale (-1 : ℚ) (X ^ 2) = X ^ 2 := by
  rw [map_pow, rescale_X]; simp

lemma rP : rescale (-1 : ℚ) (X ^ 2 * (cos ℚ)⁻¹) =
    X ^ 2 * (cos ℚ)⁻¹ := by
  rw [map_mul, rx, rci]

lemma rQ : rescale (-1 : ℚ) (X ^ 2 * sin ℚ * (cos ℚ)⁻¹) =
    -(X ^ 2 * sin ℚ * (cos ℚ)⁻¹) := by
  rw [map_mul, map_mul, rx, rci, rs]; ring

lemma cCS (i j : ℕ) (hj : j % 2 = 0) (hji : j ≤ i) :
    coeff (i - j) (cos ℚ - sin ℚ) =
      ((-1 : ℚ) ^ ((i + j + 1) / 2)) / ((i - j).factorial : ℚ) := by
  rw [map_sub]
  simp only [cos, sin, coeff_mk]
  obtain ⟨p, hp⟩ : ∃ p, i = j + p := ⟨i - j, by omega⟩
  subst hp
  have hjj : j + p - j = p := by omega
  rw [hjj]
  obtain ⟨k, hk⟩ : ∃ k, j = 2 * k := ⟨j / 2, by omega⟩
  subst hk
  rcases Nat.even_or_odd p with ⟨q, hq⟩ | ⟨q, hq⟩
  · subst hq
    have e1 : (2 * k + (q + q) + 2 * k + 1) / 2 = 2 * (k) + q := by omega
    have e2 : (q + q) / 2 = q := by omega
    rw [if_pos ⟨q, rfl⟩, if_pos ⟨q, rfl⟩, e1, e2, pow_add, pow_mul]
    simp
  · subst hq
    have hne : ¬ Even (2 * q + 1) := Nat.not_even_iff_odd.mpr ⟨q, rfl⟩
    have e1 : (2 * k + (2 * q + 1) + 2 * k + 1) / 2 = 2 * k + q + 1 := by omega
    have e2 : (2 * q + 1) / 2 = q := by omega
    rw [if_neg hne, if_neg hne, e1, e2, pow_add, pow_add, pow_mul]
    simp
    ring

lemma te (i j : ℕ) (hji : j ≤ i) :
    (A162169 (i + 1) (j + 1) : ℚ) * ((j.factorial : ℚ) / 2 *
      coeff j (X ^ 2 * ((cos ℚ)⁻¹ + sin ℚ * (cos ℚ)⁻¹))) =
    (i.factorial : ℚ) / 2 *
      (coeff j (X ^ 2 * (cos ℚ)⁻¹) *
          coeff (i - j) (cos ℚ - sin ℚ) +
        if j = i then coeff j (X ^ 2 * sin ℚ * (cos ℚ)⁻¹)
        else 0) := by
  have hw : X ^ 2 * ((cos ℚ)⁻¹ + sin ℚ * (cos ℚ)⁻¹) =
      X ^ 2 * (cos ℚ)⁻¹ + X ^ 2 * sin ℚ * (cos ℚ)⁻¹ := by ring
  rw [hw, map_add]
  rcases Nat.mod_two_eq_zero_or_one j with hj | hj
  · have hQ := ceo rQ hj
    rw [hQ, add_zero, ite_self, add_zero, cCS i j hj hji]
    have hA : (A162169 (i + 1) (j + 1) : ℚ) = (i.choose j : ℚ) * (-1) ^ ((i + j + 1) / 2) := by
      have h1 : (j + 1) % 2 = 1 := by omega
      simp only [A162169, h1, if_true, Nat.add_sub_cancel]
      push_cast
      congr 2; omega
    rw [hA]
    have hc := Nat.choose_mul_factorial_mul_factorial hji
    have hc' : (i.choose j : ℚ) * (j.factorial : ℚ) * ((i - j).factorial : ℚ) = (i.factorial : ℚ) := by
      exact_mod_cast hc
    have hf : ((i - j).factorial : ℚ) ≠ 0 := by positivity
    field_simp
    rw [← hc']
    ring
  · have hP := coe rP hj
    rw [hP, zero_add, zero_mul, zero_add]
    have hA : (A162169 (i + 1) (j + 1) : ℚ) = if j = i then 1 else 0 := by
      have h1 : ¬ (j + 1) % 2 = 1 := by omega
      simp only [A162169, h1, if_false]
      by_cases h : j = i
      · subst h; simp
      · rw [if_neg (by omega), if_neg h]; simp
    rw [hA]
    split_ifs with h
    · subst h; ring
    · ring

lemma ky (i : ℕ) :
    ∑ j ∈ Finset.range (i + 1), (A162169 (i + 1) (j + 1) : ℚ) *
      ((j.factorial : ℚ) / 2 *
        coeff j (X ^ 2 * ((cos ℚ)⁻¹ + sin ℚ * (cos ℚ)⁻¹))) =
      if i = 2 then 1 else 0 := by
  rw [Finset.sum_congr rfl fun j hj => te i j (by simp at hj; omega)]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range (i + 1)) i,
    if_pos (by simp)]
  have hmul : ∑ j ∈ Finset.range (i + 1), coeff j (X ^ 2 * (cos ℚ)⁻¹) *
      coeff (i - j) (cos ℚ - sin ℚ) =
      coeff i (X ^ 2 * (cos ℚ)⁻¹ * (cos ℚ - sin ℚ)) := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => coeff a (X ^ 2 * (cos ℚ)⁻¹) *
        coeff b (cos ℚ - sin ℚ))]
  rw [hmul, ← map_add]
  have hinv := PowerSeries.mul_inv_cancel (cos ℚ) cc
  have hid : X ^ 2 * (cos ℚ)⁻¹ * (cos ℚ - sin ℚ) +
      X ^ 2 * sin ℚ * (cos ℚ)⁻¹ = X ^ 2 := by
    calc _ = X ^ 2 * (cos ℚ * (cos ℚ)⁻¹) := by ring
      _ = X ^ 2 := by rw [hinv, mul_one]
  rw [hid, coeff_X_pow]
  split_ifs with h
  · subst h; norm_num [Nat.factorial]
  · simp

lemma Tz (i j : ℕ) (h : i < j) : A162169 (i + 1) (j + 1) = 0 := by
  unfold A162169
  split_ifs with h1 h2
  · simp [Nat.choose_eq_zero_of_lt h]
  · omega
  · rfl

lemma Td (i : ℕ) : A162169 (i + 1) (i + 1) = 1 := by
  unfold A162169
  split_ifs with h1
  · have he : (i + 1 + (i + 1) - 1) / 2 = i := by omega
    rw [he, Nat.add_sub_cancel, Nat.choose_self]
    have : Even i := by rw [Nat.even_iff]; omega
    simp [this.neg_one_pow]
  all_goals simp_all

end OMA.S_oeis_a162171

open OMA.S_oeis_a162171 PowerSeries Matrix in
theorem OMA.solution : type_of% @OMA.S_oeis_a162171.main := by
  intro n hn
  unfold a A162170
  rw [dif_pos (by omega)]
  set w : ℚ⟦X⟧ := X ^ 2 *
    ((cos ℚ)⁻¹ + sin ℚ * (cos ℚ)⁻¹) with hw
  let v : Fin (n + 2) → ℚ := fun j => ((j.val).factorial : ℚ) / 2 * coeff j.val w
  have hMv : M (n + 2) *ᵥ v = Pi.single ⟨2, by omega⟩ 1 := by
    funext i
    simp only [mulVec, dotProduct, M, v]
    rw [Fin.sum_univ_eq_sum_range (fun j => (A162169 (i.val + 1) (j + 1) : ℚ) *
      ((j.factorial : ℚ) / 2 * coeff j w)) (n + 2)]
    rw [← Finset.sum_subset (s₁ := Finset.range (i.val + 1))
      (by intro x hx; simp at hx ⊢; omega)
      (by
        intro x _ hx
        simp at hx
        rw [Tz i.val x (by omega)]
        simp)]
    rw [hw, ky i.val]
    simp [Pi.single_apply, Fin.ext_iff]
  have hdet : IsUnit (M (n + 2)).det := by
    rw [det_of_isLowerTriangular]
    · simp [M, Td]
    · exact fun i j h => by simp [M]; exact Tz _ _ h
  have hinv : (M (n + 2))⁻¹ *ᵥ (M (n + 2) *ᵥ v) = v := by
    rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  rw [hMv, mulVec_single_one] at hinv
  have hentry := congrFun hinv ⟨n + 2 - 1, by omega⟩
  simp only [col_apply] at hentry
  rw [show (⟨3 - 1, by omega⟩ : Fin (n + 2)) = ⟨2, by omega⟩ from rfl, hentry]
  simp only [v]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e1 : m + 1 + 2 - 1 = m + 2 := by omega
  simp only [e1, Nat.add_sub_cancel]
  rw [hw, coeff_X_pow_mul', if_pos (by omega), show m + 2 - 2 = m by omega]
  unfold A000111
  rw [Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  ring
