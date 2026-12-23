import OMAReductions.R_mo_365570_R1
import Mathlib

/-!
# mo-365570, R1.H4: rim hooks of a single column

For `λ = (1^n, 0^{l-n})` the beta numbers are `l - k` for `k < n` and `l - 1 - k` for `k ≥ n`;
the only gap is between rows `n - 1` and `n`.  So a strip of size `r` must end at row `n - 1`
with `β_i - r = l - n`, i.e. start at row `n - r`, and removing it leaves `(1^{n-r})`.
-/

namespace D28mo365570R1H4

open OMA.S_mo_365570

theorem beta_col {l n : Nat} (k : Fin l) :
    betaSeq (colPart l n) k = (if k.val < n then 1 else 0) + (l - 1 - k.val) := rfl

theorem h4 {l n r : Nat} (hnl : n ≤ l) (hr : 0 < r) (hrn : r ≤ n) :
    (∀ i j : Fin l, isRimHook (colPart l n) r i j ↔ i.val = n - r ∧ j.val = n - 1) ∧
    (∀ i j : Fin l, i.val = n - r → j.val = n - 1 →
      removeRimHook (colPart l n) r i j = colPart l (n - r)) := by
  refine ⟨fun i j => ⟨fun h => ?_, fun h => ?_⟩, fun i j hi hj => ?_⟩
  · obtain ⟨hij, hr1, hmid, hout⟩ := h
    have hij' : i.val ≤ j.val := hij
    have hil := i.isLt
    have hjl := j.isLt
    have hmidj : i.val < j.val →
        betaSeq (colPart l n) i - r < betaSeq (colPart l n) j :=
      fun h => hmid j h (Nat.le_refl _)
    have houtj : ∀ h : j.val + 1 < l,
        betaSeq (colPart l n) ⟨j.val + 1, h⟩ < betaSeq (colPart l n) i - r :=
      fun h => hout ⟨j.val + 1, h⟩ (show j.val < j.val + 1 from Nat.lt_succ_self _)
    rw [beta_col] at hr1
    rw [beta_col, beta_col] at hmidj
    simp only [beta_col] at houtj
    have hj : j.val = n - 1 := by
      by_cases hjn : j.val < n
      · refine Classical.byContradiction fun hne => ?_
        have h1 : j.val + 1 < l := by omega
        have ho := houtj h1
        rw [if_pos (show j.val + 1 < n by omega), if_pos (show i.val < n by omega)] at ho
        by_cases hlt : i.val < j.val
        · have hm := hmidj hlt
          rw [if_pos (show i.val < n by omega), if_pos hjn] at hm
          omega
        · omega
      · exfalso
        by_cases hlt : i.val < j.val
        · have hm := hmidj hlt
          rw [if_neg hjn] at hm
          by_cases h1 : j.val + 1 < l
          · have ho := houtj h1
            rw [if_neg (show ¬ j.val + 1 < n by omega)] at ho
            by_cases hin : i.val < n
            · rw [if_pos hin] at hm ho
              omega
            · rw [if_neg hin] at hm ho
              omega
          · omega
        · have hie : i.val = j.val := by omega
          rw [if_neg (show ¬ i.val < n by omega)] at hr1
          by_cases h1 : j.val + 1 < l
          · have ho := houtj h1
            rw [if_neg (show ¬ j.val + 1 < n by omega),
              if_neg (show ¬ i.val < n by omega)] at ho
            omega
          · omega
    refine ⟨?_, hj⟩
    rw [if_pos (show i.val < n by omega)] at hr1
    have hle : i.val ≤ n - r := by
      by_cases h1 : j.val + 1 < l
      · have ho := houtj h1
        rw [if_neg (show ¬ j.val + 1 < n by omega), if_pos (show i.val < n by omega)] at ho
        omega
      · omega
    have hge : n - r ≤ i.val := by
      by_cases hlt : i.val < j.val
      · have hm := hmidj hlt
        rw [if_pos (show i.val < n by omega), if_pos (show j.val < n by omega)] at hm
        omega
      · omega
    omega
  · obtain ⟨hi, hj⟩ := h
    refine ⟨show i.val ≤ j.val by omega, ?_, ?_, ?_⟩
    · rw [beta_col, if_pos (show i.val < n by omega)]
      omega
    · intro k hk1 hk2
      have h1 : i.val < k.val := hk1
      have h2 : k.val ≤ j.val := hk2
      rw [beta_col, beta_col, if_pos (show i.val < n by omega), if_pos (show k.val < n by omega)]
      omega
    · intro k hk
      have hk' : j.val < k.val := hk
      have := k.isLt
      rw [beta_col, beta_col, if_pos (show i.val < n by omega), if_neg (show ¬ k.val < n by omega)]
      omega
  · funext k
    unfold removeRimHook
    by_cases hk1 : i ≤ k ∧ k < j
    · rw [dif_pos hk1]
      have h1 : i.val ≤ k.val := hk1.1
      have h2 : k.val < j.val := hk1.2
      unfold colPart
      rw [if_pos (show k.val + 1 < n by omega), if_neg (show ¬ k.val < n - r by omega)]
    · rw [dif_neg hk1]
      by_cases hk : k = j
      · rw [if_pos hk, beta_col, if_pos (show i.val < n by omega)]
        have hkv : k.val = n - 1 := by rw [hk]; exact hj
        unfold colPart staircase
        rw [if_neg (show ¬ k.val < n - r by omega), hj]
        omega
      · rw [if_neg hk]
        have hkj : k.val ≠ j.val := fun h0 => hk (Fin.ext h0)
        have hk2 : ¬ (i.val ≤ k.val ∧ k.val < j.val) := fun h0 => hk1 ⟨h0.1, h0.2⟩
        unfold colPart
        by_cases hkn : k.val < n - r
        · rw [if_pos hkn, if_pos (show k.val < n by omega)]
        · rw [if_neg hkn, if_neg (show ¬ k.val < n by omega)]

end D28mo365570R1H4

theorem OMA.solution : OMA.R_mo_365570_R1.H4 := by
  intro l n r hnl hr hrn
  exact D28mo365570R1H4.h4 hnl hr hrn
