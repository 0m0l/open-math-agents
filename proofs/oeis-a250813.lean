import OMAStatements.S_oeis_a250813
import Mathlib

open OMA.S_oeis_a250813 PowerSeries

namespace P250813

abbrev Col := Fin 2 → Fin 3

def ok (c d : Col) : Prop := BlockOK c d

instance (c d : Col) : Decidable (ok c d) := by unfold ok BlockOK; infer_instance

def V (m : ℕ) (f : Fin (m + 1) → Col) : Prop := ∀ j : Fin m, ok (f j.castSucc) (f j.succ)

instance (m : ℕ) (f : Fin (m + 1) → Col) : Decidable (V m f) := by unfold V; infer_instance

theorem good_iff (n : ℕ) (x : Fin (n + 1) → Col) : Good x ↔ V n x := by
  constructor
  · intro h j
    exact h _ _ (by simp)
  · intro h i j hij
    have hi : i.val < n := by omega
    have e1 : (⟨i.val, hi⟩ : Fin n).castSucc = i := Fin.ext rfl
    have e2 : (⟨i.val, hi⟩ : Fin n).succ = j := Fin.ext (by simp; omega)
    have := h ⟨i.val, hi⟩
    rw [e1, e2] at this
    exact this

theorem card_eq (n : ℕ) : a n = ∑ f : Fin (n + 1) → Col, if V n f then 1 else 0 := by
  rw [a, Nat.card_congr (Equiv.subtypeEquivRight (good_iff n)), Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.card_filter]

theorem V_cons (m : ℕ) (r : Col) (y : Fin (m + 1) → Col) :
    V (m + 1) (Fin.cons r y : Fin (m + 2) → Col) ↔ ok r (y 0) ∧ V m y := by
  unfold V
  rw [Fin.forall_fin_succ]
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, ← Fin.succ_castSucc]

theorem sum_cons {n : ℕ} (F : (Fin (n + 1) → Col) → ℕ) :
    ∑ f, F f = ∑ x : Col, ∑ g : Fin n → Col, F (Fin.cons x g) := by
  rw [← (Fin.consEquiv (fun _ => Col)).sum_comp, Fintype.sum_prod_type]
  rfl

def H (m : ℕ) (r : Col) : ℕ :=
  ∑ y : Fin m → Col, if V m (Fin.cons r y : Fin (m + 1) → Col) then 1 else 0

theorem H_succ (m : ℕ) (r : Col) :
    H (m + 1) r = ∑ s, if ok r s then H m s else 0 := by
  rw [H, sum_cons]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : ok r s
  · rw [if_pos hs, H]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [V_cons, Fin.cons_zero, hs, true_and]
  · rw [if_neg hs]
    refine Finset.sum_eq_zero fun z _ => ?_
    simp [V_cons, Fin.cons_zero, hs]

theorem H0 (r : Col) : H 0 r = 1 := by
  rw [H, Fintype.sum_unique, if_pos]
  intro i
  exact i.elim0

theorem sumC (g : Col → ℕ) : ∑ s, g s = g ![0, 0] + g ![0, 1] + g ![0, 2] + g ![1, 0] + g ![1, 1] + g ![1, 2] + g ![2, 0] + g ![2, 1] + g ![2, 2] := by
  have e : ∀ a b : Fin 3, (piFinTwoEquiv fun _ => Fin 3).symm (a, b) = ![a, b] := by
    intro a b; funext i; fin_cases i <;> rfl
  rw [← (piFinTwoEquiv fun _ => Fin 3).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, e]
  ring

-- Compute the transition table from the block constraints.
set_option maxHeartbeats 1500000 in
theorem Hs (m : ℕ) :
    H (m + 1) ![0, 0] = H m ![0, 0] + H m ![0, 1] + H m ![0, 2] + H m ![1, 1] + H m ![1, 2] + H m ![2, 2] ∧
    H (m + 1) ![0, 1] = H m ![0, 1] + H m ![0, 2] + H m ![1, 2] ∧
    H (m + 1) ![0, 2] = H m ![0, 2] ∧
    H (m + 1) ![1, 0] = H m ![0, 0] + H m ![0, 1] + H m ![0, 2] + H m ![1, 0] + H m ![1, 1] + H m ![1, 2] + H m ![2, 1] + H m ![2, 2] ∧
    H (m + 1) ![1, 1] = H m ![1, 1] + H m ![1, 2] + H m ![2, 2] ∧
    H (m + 1) ![1, 2] = H m ![1, 2] ∧
    H (m + 1) ![2, 0] = H m ![0, 0] + H m ![0, 1] + H m ![0, 2] + H m ![1, 0] + H m ![1, 1] + H m ![1, 2] + H m ![2, 0] + H m ![2, 1] + H m ![2, 2] ∧
    H (m + 1) ![2, 1] = H m ![1, 1] + H m ![1, 2] + H m ![2, 1] + H m ![2, 2] ∧
    H (m + 1) ![2, 2] = H m ![2, 2] := by
  simp (disch := decide) only [H_succ, sumC, if_pos, if_neg, add_zero, zero_add,
    eq_self, and_self]

theorem Hf (m : ℕ) :
    (H m ![0, 0] : ℚ) = (1 : ℚ) + (3 : ℚ) * (m : ℚ) ^ 1 + (2 : ℚ) * (m : ℚ) ^ 2 ∧
    (H m ![0, 1] : ℚ) = (1 : ℚ) + (2 : ℚ) * (m : ℚ) ^ 1 ∧
    (H m ![0, 2] : ℚ) = (1 : ℚ) ∧
    (H m ![1, 0] : ℚ) = (1 : ℚ) + (3 : ℚ) * (m : ℚ) ^ 1 + (3 : ℚ) * (m : ℚ) ^ 2 + (1 : ℚ) * (m : ℚ) ^ 3 ∧
    (H m ![1, 1] : ℚ) = (1 : ℚ) + (2 : ℚ) * (m : ℚ) ^ 1 ∧
    (H m ![1, 2] : ℚ) = (1 : ℚ) ∧
    (H m ![2, 0] : ℚ) = (1 : ℚ) + (3 : ℚ) * (m : ℚ) ^ 1 + (13 / 4 : ℚ) * (m : ℚ) ^ 2 + (3 / 2 : ℚ) * (m : ℚ) ^ 3 + (1 / 4 : ℚ) * (m : ℚ) ^ 4 ∧
    (H m ![2, 1] : ℚ) = (1 : ℚ) + (2 : ℚ) * (m : ℚ) ^ 1 + (1 : ℚ) * (m : ℚ) ^ 2 ∧
    (H m ![2, 2] : ℚ) = (1 : ℚ) := by
  induction m with
  | zero => simp only [H0]; norm_num
  | succ m ih =>
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih
    obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8⟩ := Hs m
    rw [g0, g1, g2, g3, g4, g5, g6, g7, g8]
    push_cast
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem aS (n : ℕ) : a n = H n ![0, 0] + H n ![0, 1] + H n ![0, 2] + H n ![1, 0] + H n ![1, 1] + H n ![1, 2] + H n ![2, 0] + H n ![2, 1] + H n ![2, 2] := by
  rw [card_eq, sum_cons, sumC]
  rfl

theorem aval (n : ℕ) : (a n : ℚ) = (1 / 4) * (n : ℚ) ^ 4 + (5 / 2) * (n : ℚ) ^ 3 + (37 / 4) * (n : ℚ) ^ 2 + 15 * (n : ℚ) + 9 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := Hf n
  rw [aS]
  push_cast
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
  ring

end P250813

open P250813 in
theorem OMA.solution : type_of% @OMA.S_oeis_a250813.main := by
  refine ⟨?_, ?_, fun n _ => aval n⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
    rw [show k + 6 - 1 = k + 5 by omega, show k + 6 - 2 = k + 4 by omega, show k + 6 - 3 = k + 3 by omega, show k + 6 - 4 = k + 2 by omega, show k + 6 - 5 = k + 1 by omega]
    apply Int.cast_injective (α := ℚ)
    push_cast
    simp only [aval]
    push_cast
    ring
  · have hm : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * ((1 - X) ^ 5) = X * (36 - 80 * X + 85 * X ^ 2 - 44 * X ^ 3 + 9 * X ^ 4) := by
      have hq : ∀ F : PowerSeries ℚ, F * ((1 - X) ^ 5) = F - C (5 : ℚ) * (F * X ^ 1) + C (10 : ℚ) * (F * X ^ 2) - C (10 : ℚ) * (F * X ^ 3) + C (5 : ℚ) * (F * X ^ 4) - (F * X ^ 5) := by
        intro F; simp only [map_ofNat, map_one, pow_one, map_neg]; ring
      have hr : (X * (36 - 80 * X + 85 * X ^ 2 - 44 * X ^ 3 + 9 * X ^ 4) : PowerSeries ℚ) = C (36 : ℚ) * X ^ 1 - C (80 : ℚ) * X ^ 2 + C (85 : ℚ) * X ^ 3 - C (44 : ℚ) * X ^ 4 + C (9 : ℚ) * X ^ 5 := by
        simp only [map_ofNat, map_one, pow_one, map_neg]; ring
      rw [hq, hr]
      ext n
      simp only [map_add, map_sub, map_neg, coeff_mul_X_pow', coeff_C_mul, coeff_mk, coeff_C, coeff_X_pow, coeff_one]
      by_cases hn : n < 6
      · interval_cases n <;> simp [aval] <;> norm_num
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show 1 ≤ m + 6 by omega, show 2 ≤ m + 6 by omega, show 3 ≤ m + 6 by omega, show 4 ≤ m + 6 by omega, show 5 ≤ m + 6 by omega, show m + 6 ≠ 0 by omega, show m + 6 ≠ 1 by omega, show m + 6 ≠ 2 by omega, show m + 6 ≠ 3 by omega, show m + 6 ≠ 4 by omega, show m + 6 ≠ 5 by omega, show m + 6 ≠ 0 by omega, show m + 5 ≠ 0 by omega, show m + 4 ≠ 0 by omega, show m + 3 ≠ 0 by omega, show m + 2 ≠ 0 by omega, show m + 1 ≠ 0 by omega, if_true, if_false, aval]
        push_cast
        ring
    have hd : constantCoeff ((1 - X) ^ 5 : PowerSeries ℚ) ≠ 0 := by simp
    rw [G, ← hm, mul_assoc, PowerSeries.mul_inv_cancel _ hd, mul_one]
