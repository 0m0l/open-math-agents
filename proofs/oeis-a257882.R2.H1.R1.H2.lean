import OMAReductions.R_oeis_a257882_R2_H1_R1
import Mathlib

-- Credit: @pankajarm. Stability up to the first use of a blocked difference.
-- Uses @Brean0’s structural lemmas in @hafidh561’s reduction #162411.

open OMA.S_oeis_a257882
open OMA.R_oeis_a257882_R2.Kimberling

-- Equal positions determine the entire difference history except its seed.
private lemma transfer_diff (a d e : ℤ) (n : ℕ)
    (hx : ∀ i ≤ n, x a d i = x a e i)
    {t : ℤ} (ht : t ≠ d) (h : ¬ ∃ i ≤ n, y a e i = t) :
    ¬ ∃ i ≤ n, y a d i = t := by
  rintro ⟨i,hi,he⟩
  cases i with
  | zero =>
    change d = t at he
    exact ht he.symm
  | succ j =>
    apply h
    refine ⟨j+1, hi, ?_⟩
    have eq := hx (j+1) hi
    rw [x_add, x_add a e, hx j (by omega), he] at eq
    exact (add_left_cancel eq).symm

theorem OMA.solution : OMA.R_oeis_a257882_R2_H1_R1.H2 := by
  intro a d N avoid n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    cases n with
    | zero => rfl
    | succ j =>
      have hx : ∀ i ≤ j, x a d i = x a 0 i := fun i hi => ih i (by omega) (by omega)
      have pos (z : ℤ) : (¬ ∃ i ≤ j, x a d i = z) ↔ (¬ ∃ i ≤ j, x a 0 i = z) := by
        apply not_congr
        constructor
        · rintro ⟨i,hi,he⟩
          exact ⟨i,hi,(hx i hi).symm.trans he⟩
        · rintro ⟨i,hi,he⟩
          exact ⟨i,hi,(hx i hi).trans he⟩
      have fromZero := transfer_diff a d 0 j hx (avoid j hn)
      have fromD := transfer_diff a 0 d j (fun i hi => (hx i hi).symm)
        (t := y a d (j+1))
      have hd := choices a d j
      have h0 := choices a 0 j
      dsimp only at hd h0
      rw [x_add, x_add a 0, hx j le_rfl]
      rw [hx j le_rfl] at hd
      apply congrArg (x a 0 j + ·)
      rcases hd with ⟨lo,neg,fd,pd,maxd⟩ | ⟨posd,fd,pd,nod,mind⟩ <;>
        rcases h0 with ⟨lo0,neg0,f0,p0,max0⟩ | ⟨pos0,f0,p0,no0,min0⟩
      · exact le_antisymm (max0 _ lo neg (fromD neg.ne fd) ((pos _).mp pd))
          (maxd _ lo0 neg0 (fromZero f0) ((pos _).mpr p0))
      · exact (no0 _ lo neg (fromD neg.ne fd) ((pos _).mp pd)).elim
      · exact (nod _ lo0 neg0 (fromZero f0) ((pos _).mpr p0)).elim
      · exact le_antisymm (mind _ pos0 (fromZero f0) ((pos _).mpr p0))
          (min0 _ posd (fromD posd.ne' fd) ((pos _).mp pd))
