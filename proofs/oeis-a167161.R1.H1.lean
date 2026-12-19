import OMAReductions.R_oeis_a167161_R1
import Mathlib

-- Step oeis-a167161.R1.H1
-- Credit: @RGerhardt-Pressmind

namespace CatapultInj
open OMA.S_oeis_a167161

-- A catapult step rotates a finite interval, hence it preserves distinct labels.
private theorem step_inj (n : ℕ) {f : ℕ → ℕ} (hf : Function.Injective f) :
    Function.Injective (step n f) := by
  intro i j h
  unfold step at h
  split_ifs at h <;> have he := hf h <;> omega

private theorem arr_inj (n : ℕ) : Function.Injective (arr n) := by
  induction n with
  | zero => exact Function.injective_id
  | succ n ih => exact step_inj n ih

-- Once the scan has reached i, the label at i stays fixed forever.
private theorem fixed {i n : ℕ} (hin : i ≤ n) : arr n i = a i := by
  induction n, hin using Nat.le_induction with
  | base => rfl
  | succ n hn ih => simpa [arr, step, hn] using ih

theorem inj : Function.Injective a := by
  intro i j h
  apply arr_inj (max i j)
  simpa only [fixed (le_max_left i j), fixed (le_max_right i j)] using h

end CatapultInj

theorem OMA.solution : OMA.R_oeis_a167161_R1.H1 := CatapultInj.inj
