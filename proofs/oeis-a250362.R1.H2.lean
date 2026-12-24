import OMAReductions.R_oeis_a250362_R1
import Mathlib

-- adapted from proofs/oeis-a250362.lean by @rkka02

namespace OMA.P_oeis_a250362_R1_H2

open OMA.S_oeis_a250362

open OMA.S_oeis_a250362 PowerSeries

private def constantEquiv (n : ℕ) : {w : ArrayChoice n // constantArray w} ≃ Fin (n - 2) where
  toFun w :=
    ⟨(w.val 0).val - 3, by
      have h := w.property (3 : Fin 4)
      change (w.val 3).val + 3 = (w.val 0).val at h
      have hn := (w.val 0).isLt
      omega⟩
  invFun j :=
    ⟨fun i => ⟨j.val + 3 - i.val, by
      have hi := i.isLt
      have hj := j.isLt
      omega⟩, by
      intro i
      change j.val + 3 - i.val + i.val = j.val + 3 - 0
      have hi := i.isLt
      omega⟩
  left_inv w := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    have h3 := w.property (3 : Fin 4)
    have hi := w.property i
    change (w.val 3).val + 3 = (w.val 0).val at h3
    change (w.val i).val + i.val = (w.val 0).val at hi
    change (w.val 0).val - 3 + 3 - i.val = (w.val i).val
    omega
  right_inv j := by
    apply Fin.ext
    change j.val + 3 - 0 - 3 = j.val
    omega

private theorem count_formula (n : ℕ) (hn : n ≠ 0) :
    a n = (n + 1)^4 - (n - 2) := by
  classical
  rw [a, if_neg hn, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_congr (constantEquiv n)]
  simp [ArrayChoice]

private theorem a_polynomial (n : ℕ) (hn : 2 ≤ n) :
    (a n : ℤ) = ((n : ℤ) + 1)^4 - ((n : ℤ) - 2) := by
  rw [count_formula n (by omega), Int.natCast_sub, Int.natCast_sub hn]
  · push_cast
    ring
  · calc
      n - 2 ≤ n + 1 := by omega
      _ ≤ (n + 1)^4 := Nat.le_self_pow (by decide) _

theorem recurrence (n : ℕ) (hn : 6 < n) :
    (a n : ℤ) = 5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) -
      5 * a (n - 4) + a (n - 5) := by
  have shifted (k : ℕ) (hk : k ≤ 5) :
      (a (n - k) : ℤ) = ((n : ℤ) - k + 1)^4 - ((n : ℤ) - k - 2) := by
    rw [a_polynomial _ (by omega), Int.natCast_sub (by omega)]
  rw [a_polynomial n (by omega), shifted 1 (by decide), shifted 2 (by decide),
    shifted 3 (by decide), shifted 4 (by decide), shifted 5 (by decide)]
  push_cast
  ring

end OMA.P_oeis_a250362_R1_H2

theorem OMA.solution : OMA.R_oeis_a250362_R1.H2 := fun n hn => OMA.P_oeis_a250362_R1_H2.recurrence n hn
