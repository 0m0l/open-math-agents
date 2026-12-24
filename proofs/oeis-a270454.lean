import OMAStatements.S_oeis_a270454
import Mathlib

namespace A270454Aux

abbrev D (t : ℕ) (i j : ℤ) : Prop :=
  i + j ≤ t ∧ i - j ≤ t ∧ j - i ≤ t ∧ -i - j ≤ t ∧ (i + j + t) % 2 = 0

/-- Lattice points of the diamond of radius `t` in the parity class of `t`, inside the window. -/
lemma cntD (t : ℕ) :
    ((Finset.range (2 * t + 1) ×ˢ Finset.range (2 * t + 1)).filter (fun p : ℕ × ℕ =>
      D t ((p.1 : ℤ) - t) ((p.2 : ℤ) - t))).card = (t + 1) * (t + 1) := by
  have hc : (Finset.range (t + 1) ×ˢ Finset.range (t + 1)).card = (t + 1) * (t + 1) := by
    rw [Finset.card_product, Finset.card_range]
  rw [← hc]
  refine Finset.card_bij' (fun (p : ℕ × ℕ) _ => ((p.1 + p.2 - t) / 2, (p.1 + t - p.2) / 2))
    (fun (q : ℕ × ℕ) _ => (q.1 + q.2, q.1 + t - q.2)) ?_ ?_ ?_ ?_
  · rintro ⟨I, J⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, D] at hp ⊢
    omega
  · rintro ⟨u, v⟩ hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, D] at hq ⊢
    omega
  · rintro ⟨I, J⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, D] at hp
    simp only [Prod.mk.injEq]
    omega
  · rintro ⟨u, v⟩ hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, D] at hq
    simp only [Prod.mk.injEq]
    omega

set_option maxHeartbeats 4000000 in
open OMA.S_oeis_a270454 in
lemma cellF (t : ℕ) : ∀ i j : ℤ, cell 163 t i j = true ↔
    (t % 2 = 1 ∧ ¬D t i j) ∨ (t % 2 = 0 ∧ D t i j) := by
  induction t with
  | zero => intro i j; simp [cell]; omega
  | succ t ih =>
    intro i j
    have a1 := ih i j
    have a2 := ih (i + 1) j
    have a3 := ih (i - 1) j
    have a4 := ih i (j + 1)
    have a5 := ih i (j - 1)
    rw [cell]
    cases h1 : cell 163 t i j <;> cases h2 : cell 163 t (i + 1) j <;> cases h3 : cell 163 t (i - 1) j <;>
      cases h4 : cell 163 t i (j + 1) <;> cases h5 : cell 163 t i (j - 1) <;>
      simp [Nat.testBit, h1, h2, h3, h4, h5] at a1 a2 a3 a4 a5 ⊢ <;> omega

open OMA.S_oeis_a270454 in
lemma on_card (t : ℕ) : onCount 163 t =
    ((Finset.range (2 * t + 1) ×ˢ Finset.range (2 * t + 1)).filter (fun p : ℕ × ℕ =>
      cell 163 t ((p.1 : ℤ) - t) ((p.2 : ℤ) - t) = true)).card := by
  unfold onCount
  rw [Finset.card_filter, Finset.sum_product]

open OMA.S_oeis_a270454 in
lemma aq (n : ℕ) : (a n : ℚ) = if n % 2 = 0 then ((n : ℚ) + 1) ^ 2 else 3 * (n : ℚ) ^ 2 + 2 * n := by
  have hc := Finset.card_filter_add_card_filter_not
    (s := Finset.range (2 * n + 1) ×ˢ Finset.range (2 * n + 1))
    (fun p : ℕ × ℕ => D n ((p.1 : ℤ) - n) ((p.2 : ℤ) - n))
  rw [Finset.card_product, Finset.card_range, cntD] at hc
  unfold a
  rw [on_card]
  split_ifs with h
  · have e : (Finset.range (2 * n + 1) ×ˢ Finset.range (2 * n + 1)).filter (fun p : ℕ × ℕ =>
        cell 163 n ((p.1 : ℤ) - n) ((p.2 : ℤ) - n) = true) = (Finset.range (2 * n + 1) ×ˢ Finset.range (2 * n + 1)).filter (fun p : ℕ × ℕ =>
        D n ((p.1 : ℤ) - n) ((p.2 : ℤ) - n)) := by
      apply Finset.filter_congr
      rintro ⟨I, J⟩ _
      rw [cellF]
      omega
    rw [e, cntD]
    push_cast
    ring
  · have e : (Finset.range (2 * n + 1) ×ˢ Finset.range (2 * n + 1)).filter (fun p : ℕ × ℕ =>
        cell 163 n ((p.1 : ℤ) - n) ((p.2 : ℤ) - n) = true) = (Finset.range (2 * n + 1) ×ˢ Finset.range (2 * n + 1)).filter (fun p : ℕ × ℕ =>
        ¬D n ((p.1 : ℤ) - n) ((p.2 : ℤ) - n)) := by
      apply Finset.filter_congr
      rintro ⟨I, J⟩ _
      rw [cellF]
      omega
    rw [e]
    have h2 : ((n : ℚ) + 1) * ((n : ℚ) + 1) + (((Finset.range (2 * n + 1) ×ˢ Finset.range (2 * n + 1)).filter (fun p : ℕ × ℕ =>
        ¬D n ((p.1 : ℤ) - n) ((p.2 : ℤ) - n))).card : ℚ) =
        (2 * (n : ℚ) + 1) * (2 * (n : ℚ) + 1) := by
      exact_mod_cast hc
    push_cast
    linarith

open PowerSeries in
lemma coeff_term (f : ℕ → ℚ) (c : ℚ) (k n : ℕ) :
    coeff n (mk f * (C c * X ^ k)) = if k ≤ n then c * f (n - k) else 0 := by
  rw [← mul_assoc, mul_comm (mk f) (C c), mul_assoc, coeff_C_mul, coeff_mul_X_pow']
  split_ifs <;> simp [coeff_mk]

end A270454Aux

open OMA.S_oeis_a270454 A270454Aux PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a270454.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n
    rcases Nat.even_or_odd n with h | h
    · rw [aq, if_pos (Nat.even_iff.mp h), h.neg_one_pow]
      ring
    · rw [aq, if_neg (by have := Nat.odd_iff.mp h; omega), h.neg_one_pow]
      ring
  · intro n h
    rw [aq, if_pos (Nat.even_iff.mp h)]
    ring
  · intro n h
    rw [aq, if_neg (by have := Nat.odd_iff.mp h; omega)]
  · intro n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 6 := ⟨n - 6, by omega⟩
    rw [show j + 6 - 2 = j + 4 from by omega, show j + 6 - 4 = j + 2 from by omega, show j + 6 - 6 = j from by omega]
    simp only [aq]
    split_ifs <;> first | omega | (push_cast; ring)
  · have hD : (((1 - X) ^ 3 * (1 + X) ^ 3 : PowerSeries ℚ)) = C (1 : ℚ) * X ^ 0 + C (-3 : ℚ) * X ^ 2 + C (3 : ℚ) * X ^ 4 + C (-1 : ℚ) * X ^ 6 := by
      simp only [map_one, map_ofNat, map_neg]
      ring
    have hN : (1 + 5 * X + 6 * X ^ 2 + 18 * X ^ 3 + X ^ 4 + X ^ 5 : PowerSeries ℚ) = C (1 : ℚ) * X ^ 0 + C (5 : ℚ) * X ^ 1 + C (6 : ℚ) * X ^ 2 + C (18 : ℚ) * X ^ 3 + C (1 : ℚ) * X ^ 4 + C (1 : ℚ) * X ^ 5 := by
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
