import OMAReductions.R_mo_365570_R1
import Mathlib

/-!
# mo-365570, R1.H3: rim hooks of a single row

For `λ = (n, 0, …, 0)` the beta numbers are `n + l - 1` at row `0` and `l - 1 - k` below.
A strip starting at a row `i ≥ 1` would need a gap in the consecutive beta numbers below it,
and a strip starting at row `0` cannot reach row `1` since `n ≥ r`.  Removing the strip at
row `0` leaves `(n - r, 0, …, 0)`.
-/

namespace D28mo365570R1H3

open OMA.S_mo_365570

theorem beta_row {l n : Nat} (k : Fin l) :
    betaSeq (rowPart l n) k = (if k.val = 0 then n else 0) + (l - 1 - k.val) := rfl

theorem h3 {l n r : Nat} (hr : 0 < r) (hrn : r ≤ n) :
    (∀ i j : Fin l, isRimHook (rowPart l n) r i j ↔ i.val = 0 ∧ j.val = 0) ∧
    (∀ i j : Fin l, i.val = 0 → j.val = 0 →
      removeRimHook (rowPart l n) r i j = rowPart l (n - r)) := by
  refine ⟨fun i j => ⟨fun h => ?_, fun h => ?_⟩, fun i j hi hj => ?_⟩
  · obtain ⟨hij, hr1, hmid, hout⟩ := h
    have hij' : i.val ≤ j.val := hij
    have hil := i.isLt
    have hjl := j.isLt
    rw [beta_row] at hr1
    have hmidj : i < j → betaSeq (rowPart l n) i - r < betaSeq (rowPart l n) j :=
      fun h => hmid j h (Nat.le_refl _)
    rw [beta_row, beta_row] at hmidj
    have hi0 : i.val = 0 := by
      refine Classical.byContradiction fun hne => ?_
      rw [if_neg hne] at hr1 hmidj
      by_cases hj1 : j.val + 1 < l
      · have ho := hout ⟨j.val + 1, hj1⟩ (show j.val < j.val + 1 from Nat.lt_succ_self _)
        rw [beta_row, beta_row, if_neg hne, if_neg (show ¬ (j.val + 1 = 0) from Nat.succ_ne_zero _)]
          at ho
        by_cases hlt : i.val < j.val
        · have hm := hmidj hlt
          rw [if_neg (show ¬ j.val = 0 by omega)] at hm
          simp only at ho
          omega
        · simp only at ho
          omega
      · by_cases hlt : i.val < j.val
        · have hm := hmidj hlt
          rw [if_neg (show ¬ j.val = 0 by omega)] at hm
          omega
        · omega
    refine ⟨hi0, ?_⟩
    refine Classical.byContradiction fun hne => ?_
    have hm := hmidj (show i.val < j.val by omega)
    rw [if_pos hi0, if_neg hne] at hm
    omega
  · obtain ⟨hi, hj⟩ := h
    refine ⟨show i.val ≤ j.val by omega, ?_, ?_, ?_⟩
    · rw [beta_row, if_pos hi]
      omega
    · intro k hk1 hk2
      have : i.val < k.val := hk1
      have : k.val ≤ j.val := hk2
      omega
    · intro k hk
      have hk' : j.val < k.val := hk
      have := k.isLt
      rw [beta_row, beta_row, if_pos hi, if_neg (show ¬ k.val = 0 by omega)]
      omega
  · funext k
    unfold removeRimHook
    have hn1 : ¬ (i ≤ k ∧ k < j) := by
      intro h
      have : k.val < j.val := h.2
      omega
    rw [dif_neg hn1]
    by_cases hk : k = j
    · rw [if_pos hk, beta_row, if_pos hi]
      have hk0 : k.val = 0 := by rw [hk]; exact hj
      unfold rowPart staircase
      rw [if_pos hk0, hj]
      omega
    · rw [if_neg hk]
      have hk0 : k.val ≠ 0 := by
        intro h0
        exact hk (Fin.ext (by omega))
      unfold rowPart
      rw [if_neg hk0, if_neg hk0]

end D28mo365570R1H3

theorem OMA.solution : OMA.R_mo_365570_R1.H3 := by
  intro l n r hr hrn
  exact D28mo365570R1H3.h3 hr hrn
