import OMAStatements.S_oeis_a269436
import Mathlib

-- Same argument as the merged proof by @romechenko (#47546): the good words are all words except
-- (a, a, c, c) with a < c, which gives the closed form; the recurrence and the generating
-- function follow from it.
namespace A269436Aux

open OMA.S_oeis_a269436

lemma good_iff {n : ℕ} (w : Word n) :
    (repeats w).Pairwise (· ≥ ·) ↔ ¬ (w.1 = w.2.1 ∧ w.2.2.1 = w.2.2.2 ∧ w.1 < w.2.2.1) := by
  obtain ⟨a, b, c, d⟩ := w
  unfold repeats
  split_ifs <;> simp_all

lemma lt_card (m : ℕ) :
    2 * (Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) => p.1 < p.2).card = (m + 1) * m := by
  have := Finset.sum_range_id_mul_two (m + 1)
  rw [← Fin.sum_univ_eq_sum_range] at this
  rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
  simp_all [Finset.sum_boole, Finset.filter_gt_eq_Iio, mul_comm]

lemma closed (n : ℕ) : terms (n + 1) = ((n : ℚ) + 2) ^ 4 - ((n : ℚ) + 2) * (n + 1) / 2 := by
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Word (n + 1))))
    fun w => w.1 = w.2.1 ∧ w.2.2.1 = w.2.2.2 ∧ w.1 < w.2.2.1
  have h2 : (Finset.univ.filter fun w : Word (n + 1) => w.1 = w.2.1 ∧ w.2.2.1 = w.2.2.2 ∧
      w.1 < w.2.2.1).card = (Finset.univ.filter fun p : Fin (n + 2) × Fin (n + 2) => p.1 < p.2).card :=
    Finset.card_bij' (fun w _ => (w.1, w.2.2.1)) (fun p _ => (p.1, p.1, p.2, p.2))
      (by simp +contextual) (by simp +contextual) (by aesop) (by simp)
  have h3 := lt_card (n + 1)
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, h2] at h1
  show (count (n + 1) : ℚ) = _
  rw [count, Finset.filter_congr fun w _ => good_iff w]
  qify at h1 h3
  linarith

end A269436Aux

open OMA.S_oeis_a269436 A269436Aux PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a269436.main := by
  refine ⟨closed, fun n => by simp only [closed]; push_cast; ring, ?_⟩
  ext n
  rw [show ((1 - X) ^ 5 : ℚ⟦X⟧) = 1 - C 5 * X ^ 1 + C 10 * X ^ 2 - C 10 * X ^ 3 + C 5 * X ^ 4 -
      X ^ 5 by simp only [map_ofNat]; ring, show (X * (15 + 3 * X + 10 * X ^ 2 - 5 * X ^ 3 + X ^ 4) :
      ℚ⟦X⟧) = C 15 * X ^ 1 + C 3 * X ^ 2 + C 10 * X ^ 3 - C 5 * X ^ 4 + X ^ 5 by
      simp only [map_ofNat]; ring]
  simp only [sub_mul, add_mul, one_mul, mul_assoc, map_sub, map_add, coeff_C_mul, coeff_X_pow_mul',
    coeff_C_mul_X_pow, coeff_X_pow, coeff_mk]
  rcases n with _ | _ | _ | _ | _ | _ | n <;> simp [closed, show terms 0 = 0 from rfl] <;> ring_nf
