import OMAReductions.R_oeis_a351927_R1_H2_R2
import Mathlib

-- Step oeis-a351927.R1.H2.R2.H1: hypothesis H1 of reduction oeis-a351927.R1.H2.R2
-- A fuelled scan of the base-3 digits (least significant first) finds a digit 0 of 2^n for every
-- 56 ≤ n ≤ 2000; one kernel computation runs the scan, and a short induction shows the scan is sound.

namespace A351927Aux

/-- Scan at most `f` base-3 digits of `m`, from the least significant one, for a digit `0`. -/
def hz : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, m => if m = 0 then false else (m % 3 == 0) || hz f (m / 3)

lemma hz_sound : ∀ f m : ℕ, hz f m = true → 0 ∈ Nat.digits 3 m := by
  intro f
  induction f with
  | zero => intro m h; simp [hz] at h
  | succ f ih =>
    intro m h
    by_cases hm : m = 0
    · simp [hz, hm] at h
    · rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hm)]
      simp only [hz, hm, if_false, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with h | h
      · simp [h]
      · exact List.mem_cons_of_mem _ (ih _ h)

theorem all_hz : (List.range' 56 1945).all (fun n => hz 4000 (2 ^ n)) = true := by decide +kernel

end A351927Aux

theorem OMA.solution : OMA.R_oeis_a351927_R1_H2_R2.H1 := by
  intro n h1 h2
  have hall := A351927Aux.all_hz
  rw [List.all_eq_true] at hall
  exact A351927Aux.hz_sound _ _ (hall n (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
