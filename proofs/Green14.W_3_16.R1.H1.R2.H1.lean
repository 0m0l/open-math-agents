import OMAReductions.R_Green14_W_3_16_R1_H1_R2
import Mathlib

/-!
Check the exact red-count bounds on 23 and 8 positions. Apply the bounds to
arithmetic subsequences and cover the board by ten blocks of 23 and one of 8.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H1

private abbrev Board := Fin 238 → Bool

private def color (c : Board) (x : Nat) : Bool := c (Fin.ofNat 238 x)

private def AvoidsRed (c : Nat → Bool) (n : Nat) : Prop :=
  ∀ a d : Nat, 0 < d → a + 2 * d < n →
    ¬ ∀ t : Fin 3, c (a + t.val * d) = true

private def RedSafe (c : Board) : Prop := AvoidsRed (color c) 238

private def redCount (g : Nat → Bool) (a : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (if g a then 1 else 0) + redCount g (a + 1) k

private def LocalCap (c : Board) : Prop :=
  (∀ a d : Nat, 0 < d → a + 22 * d < 238 →
    redCount (fun t => color c (a + t * d)) 0 23 ≤ 9) ∧
  (∀ a d : Nat, 0 < d → a + 7 * d < 238 →
    redCount (fun t => color c (a + t * d)) 0 8 ≤ 4) ∧
  redCount (color c) 0 238 ≤ 94

private def conflicts (m i : Nat) : Bool :=
  (List.range (i / 2)).any fun j =>
    let d := j + 1
    m.testBit (i - 2 * d) && m.testBit (i - d)

-- Search a mask from left to right. A red branch can close early when it
-- completes a red triple. Either branch can close when its count is small enough.
private def search (cap : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, count => decide (count ≤ cap)
  | k + 1, i, m, count =>
    if count + (k + 1) ≤ cap then true else
      (conflicts m i || search cap k (i + 1) (m ||| (1 <<< i)) (count + 1)) &&
      search cap k (i + 1) m count

private theorem count_le (g : Nat → Bool) : ∀ k i, redCount g i k ≤ k
  | 0, _ => by simp [redCount]
  | k + 1, i => by
    have h := count_le g k (i + 1)
    cases hi : g i <;> simp [redCount, hi] <;> omega

private theorem no_conflicts {g : Nat → Bool} {n m i : Nat} (safe : AvoidsRed g n)
    (bound : i < n) (agree : ∀ j < i, m.testBit j = g j)
    (red : g i = true) : conflicts m i = false := by
  cases h : conflicts m i
  · rfl
  · exfalso
    obtain ⟨j, hj, hbits⟩ := List.any_eq_true.mp h
    have hj' := List.mem_range.mp hj
    let d := j + 1
    have hd : 0 < d := by omega
    have hfit : 2 * d ≤ i := by dsimp [d]; omega
    change (m.testBit (i - 2*d) && m.testBit (i - d)) = true at hbits
    rw [Bool.and_eq_true] at hbits
    obtain ⟨h₀, h₁⟩ := hbits
    rw [agree _ (by omega)] at h₀
    rw [agree _ (by omega)] at h₁
    apply safe (i - 2*d) d hd (by omega)
    intro t
    fin_cases t
    · simpa using h₀
    · simpa [show i - 2*d + d = i - d by omega] using h₁
    · simpa [show i - 2*d + 2*d = i by omega] using red

private theorem search_sound (g : Nat → Bool) {n : Nat} (safe : AvoidsRed g n) (cap : Nat) :
    ∀ k i m count, i + k ≤ n → (∀ j, m.testBit j = if j < i then g j else false) →
      search cap k i m count = true → count + redCount g i k ≤ cap := by
  intro k
  induction k with
  | zero =>
    intro i m count _ _ h
    simpa [search, redCount] using h
  | succ k ih =>
    intro i m count bound agree h
    by_cases close : count + (k + 1) ≤ cap
    · have := count_le g (k + 1) i
      omega
    · rw [search, if_neg close, Bool.and_eq_true] at h
      cases hi : g i
      · have nextAgree (j : Nat) :
            m.testBit j = if j < i + 1 then g j else false := by
          rw [agree]
          by_cases hl : j < i
          · simp [hl, show j < i + 1 by omega]
          · by_cases he : j = i
            · subst j
              simp [hi]
            · simp [hl, show ¬ j < i + 1 by omega]
        have hnext := ih (i + 1) m count (by omega) nextAgree h.2
        simpa [redCount, hi] using hnext
      · have no := no_conflicts safe (i := i) (by omega)
          (fun j hj => by simpa [hj] using agree j) hi
        have pass : search cap k (i + 1) (m ||| (1 <<< i)) (count + 1) = true := by
          simpa [no] using h.1
        have nextAgree (j : Nat) :
            (m ||| (1 <<< i)).testBit j = if j < i + 1 then g j else false := by
          rw [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, agree]
          by_cases hl : j < i
          · simp [hl, show i ≠ j by omega, show j < i + 1 by omega]
          · by_cases he : i = j
            · subst j
              simp [hi]
            · simp [hl, he, show ¬ j < i + 1 by omega]
        have hnext := ih (i + 1) (m ||| (1 <<< i)) (count + 1) (by omega) nextAgree pass
        simpa [redCount, hi, Nat.add_assoc] using hnext

private theorem window {c : Board} (safe : RedSafe c) {n a d : Nat}
    (hd : 0 < d) (bound : a + (n - 1) * d < 238) :
    AvoidsRed (fun t => color c (a + t * d)) n := by
  intro x y hy hxy hm
  have step : 0 < y*d := Nat.mul_pos hy hd
  have endFit : a + x*d + 2*(y*d) < 238 := by
    have hle := Nat.mul_le_mul_right d (show x + 2*y ≤ n - 1 by omega)
    rw [Nat.add_mul, Nat.mul_assoc] at hle
    omega
  apply safe (a + x*d) (y*d) step endFit
  intro t
  simpa [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc] using hm t

private theorem count_shift (g : Nat → Bool) (a : Nat) : ∀ k i,
    redCount (fun t => g (a+t)) i k = redCount g (a+i) k
  | 0, _ => rfl
  | k + 1, i => by
    simp only [redCount, count_shift g a k, Nat.add_assoc]

private theorem count_append (g : Nat → Bool) : ∀ k i l,
    redCount g i (k+l) = redCount g i k + redCount g (i+k) l
  | 0, i, l => by simp [redCount]
  | k + 1, i, l => by
    rw [Nat.succ_add]
    simp only [redCount, count_append g k (i+1) l]
    rw [show i + 1 + k = i + (k + 1) by omega, Nat.add_assoc]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem check23 : search 9 23 0 0 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem check8 : search 4 8 0 0 0 = true := by decide +kernel

end OMA.P_Green14_W_3_16_R1_H1_R2_H1

open OMA.P_Green14_W_3_16_R1_H1_R2_H1 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2.H1 := by
  intro c safe
  change RedSafe c at safe
  change LocalCap c
  have cap23 (a d : Nat) (hd : 0 < d) (he : a + 22*d < 238) :
      redCount (fun t => color c (a+t*d)) 0 23 ≤ 9 := by
    have h := search_sound _ (window safe hd (n := 23) he) 9 23 0 0 0
      (by decide) (by simp) check23
    simpa using h
  have cap8 (a d : Nat) (hd : 0 < d) (he : a + 7*d < 238) :
      redCount (fun t => color c (a+t*d)) 0 8 ≤ 4 := by
    have h := search_sound _ (window safe hd (n := 8) he) 4 8 0 0 0
      (by decide) (by simp) check8
    simpa using h
  refine ⟨cap23, cap8, ?_⟩
  have blocks : ∀ k ≤ 10, redCount (color c) 0 (23*k) ≤ 9*k := by
    intro k
    induction k with
    | zero => simp [redCount]
    | succ k ih =>
      intro hk
      have earlier := ih (by omega)
      have next := cap23 (23*k) 1 (by decide) (by omega)
      simp only [Nat.mul_one, count_shift, Nat.add_zero] at next
      rw [Nat.mul_succ, count_append, Nat.zero_add, Nat.mul_succ]
      omega
  have first := blocks 10 (by decide)
  change redCount (color c) 0 230 ≤ 90 at first
  have tail := cap8 230 1 (by decide) (by decide)
  simp only [Nat.mul_one, count_shift, Nat.add_zero] at tail
  change redCount (color c) 0 (230 + 8) ≤ 94
  rw [count_append, Nat.zero_add]
  omega
