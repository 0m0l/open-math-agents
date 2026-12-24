import OMAStatements.S_oeis_a271060
import Mathlib

namespace A271060Aux

open OMA.S_oeis_a271060 in
lemma cell_iff : ∀ (t : ℕ) (i j : ℤ), cell 261 t i j = true ↔ ((i = 0 ∧ j = 0) ↔ t % 2 = 0) := by
  intro t
  induction t with
  | zero => intro i j; simp [cell]
  | succ t ih =>
    intro i j
    have a1 := ih i j
    have a2 := ih (i + 1) j
    have a3 := ih (i - 1) j
    have a4 := ih i (j + 1)
    have a5 := ih i (j - 1)
    rw [cell]
    cases h1 : cell 261 t i j <;> cases h2 : cell 261 t (i + 1) j <;> cases h3 : cell 261 t (i - 1) j <;>
      cases h4 : cell 261 t i (j + 1) <;> cases h5 : cell 261 t i (j - 1) <;>
      simp [Nat.testBit, h1, h2, h3, h4, h5] at a1 a2 a3 a4 a5 ⊢ <;> omega

lemma cnt (t : ℕ) : ∑ i ∈ Finset.range (2 * t + 1), ∑ j ∈ Finset.range (2 * t + 1),
    (if ((i : ℤ) - t = 0 ∧ (j : ℤ) - t = 0) then 1 else 0 : ℤ) = 1 := by
  have h : ∀ i : ℕ, ((i : ℤ) - t = 0) ↔ i = t := fun i => by omega
  simp [h, ite_and, Finset.sum_ite_eq']
  split_ifs <;> omega

lemma cnt' (t : ℕ) : ∑ i ∈ Finset.range (2 * t + 1), ∑ j ∈ Finset.range (2 * t + 1),
    (if ¬((i : ℤ) - t = 0 ∧ (j : ℤ) - t = 0) then 1 else 0 : ℤ) = (2 * t + 1) ^ 2 - 1 := by
  have h : ∀ i j : ℕ, (if ¬((i : ℤ) - t = 0 ∧ (j : ℤ) - t = 0) then 1 else 0 : ℤ) =
      1 - (if ((i : ℤ) - t = 0 ∧ (j : ℤ) - t = 0) then 1 else 0) := fun i j => by split_ifs <;> simp_all
  simp only [h, Finset.sum_sub_distrib, cnt]
  simp
  ring

open OMA.S_oeis_a271060 in
lemma aq (n : ℕ) : (a n : ℚ) = if n % 2 = 0 then 1 else 4 * (n : ℚ) ^ 2 + 4 * n := by
  have e : (a n : ℤ) = ∑ i ∈ Finset.range (2 * n + 1), ∑ j ∈ Finset.range (2 * n + 1),
      (if cell 261 n ((i : ℤ) - n) ((j : ℤ) - n) = true then 1 else 0 : ℤ) := by
    unfold a onCount
    push_cast
    rfl
  simp only [cell_iff] at e
  split_ifs with h
  · simp only [h, iff_true, cnt] at e
    rw [e]
    norm_num
  · simp only [h, iff_false, cnt'] at e
    rw [e]
    push_cast
    ring

open PowerSeries in
lemma coeff_term (f : ℕ → ℚ) (c : ℚ) (k n : ℕ) :
    coeff n (mk f * (C c * X ^ k)) = if k ≤ n then c * f (n - k) else 0 := by
  rw [← mul_assoc, mul_comm (mk f) (C c), mul_assoc, coeff_C_mul, coeff_mul_X_pow']
  split_ifs <;> simp [coeff_mk]

end A271060Aux

open OMA.S_oeis_a271060 A271060Aux PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a271060.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 6 := ⟨n - 6, by omega⟩
    rw [show j + 6 - 2 = j + 4 from by omega, show j + 6 - 4 = j + 2 from by omega, show j + 6 - 6 = j from by omega]
    simp only [aq]
    split_ifs <;> first | omega | (push_cast; ring)
  · have hD : (((X - 1) ^ 3 * (X + 1) ^ 3 : PowerSeries ℚ)) = C (-1 : ℚ) * X ^ 0 + C (3 : ℚ) * X ^ 2 + C (-3 : ℚ) * X ^ 4 + C (1 : ℚ) * X ^ 6 := by
      simp only [map_one, map_ofNat, map_neg]
      ring
    have hN : (-X ^ 4 - 24 * X ^ 3 + 2 * X ^ 2 - 8 * X - 1 : PowerSeries ℚ) = C (-1 : ℚ) * X ^ 0 + C (-8 : ℚ) * X ^ 1 + C (2 : ℚ) * X ^ 2 + C (-24 : ℚ) * X ^ 3 + C (-1 : ℚ) * X ^ 4 := by
      simp only [map_one, map_ofNat, map_neg]
      ring
    rw [hD, hN]
    ext n
    simp only [mul_add, map_add, coeff_term, PowerSeries.coeff_C_mul_X_pow]
    rcases Nat.lt_or_ge n 7 with hs | hs
    · interval_cases n <;> norm_num [aq]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
      simp (disch := omega) [aq]
      split_ifs <;> first | omega | (push_cast; ring)
