import OMAReductions.R_oeis_a331729_R1
import Mathlib.Tactic.IntervalCases

-- Step oeis-a331729.R1.H1: hypothesis H1 of reduction oeis-a331729.R1
-- Credit: @AaronChapman
-- H1 := ∀ n : ℕ, 5 ≤ n → n ≤ 20 → u (n + 2) < 2 * u n

open OMA.S_oeis_a331729

set_option maxHeartbeats 4000000 in
section
set_option maxRecDepth 10000 in
section

lemma next_eq (l : List ℕ) (head m : ℕ) (hlt : head < m) (hhead : l.headD 0 = head)
    (hone : ((l.toFinset ×ˢ l.toFinset).filter (fun p => p.1 < p.2 ∧ p.1 + p.2 = m)).card = 1)
    (hsmall : ∀ k, head < k → k < m →
      ((l.toFinset ×ˢ l.toFinset).filter (fun p => p.1 < p.2 ∧ p.1 + p.2 = k)).card ≠ 1) :
    next l = m := by
  have hmem : m ∈ {t | l.headD 0 < t ∧
      ((l.toFinset ×ˢ l.toFinset).filter (fun p => p.1 < p.2 ∧ p.1 + p.2 = t)).card = 1} := by
    refine ⟨?_, hone⟩
    rw [hhead]
    exact hlt
  unfold next
  refine le_antisymm (Nat.sInf_le hmem) ?_
  refine le_csInf ⟨m, hmem⟩ ?_
  intro q hq
  by_contra hlt
  have hqlt : q < m := Nat.lt_of_not_ge hlt
  have hqhead : head < q := by
    have := hq.1
    rwa [hhead] at this
  exact hsmall q hqhead hqlt hq.2


lemma terms_0 : terms 0 = [2, 1] := rfl

lemma next_0 : next [2, 1] = 3 := by
  refine next_eq [2, 1] 2 3 (by decide) rfl (by decide) ?_
  intro k hk1 hk2
  omega

lemma terms_1 : terms 1 = [3, 2, 1] := by
  rw [show terms 1 = next (terms 0) :: terms 0 by rfl]
  rw [terms_0, next_0]

lemma next_1 : next [3, 2, 1] = 4 := by
  refine next_eq [3, 2, 1] 3 4 (by decide) rfl (by decide) ?_
  intro k hk1 hk2
  omega

lemma terms_2 : terms 2 = [4, 3, 2, 1] := by
  rw [show terms 2 = next (terms 1) :: terms 1 by rfl]
  rw [terms_1, next_1]

lemma next_2 : next [4, 3, 2, 1] = 6 := by
  refine next_eq [4, 3, 2, 1] 4 6 (by decide) rfl (by decide) ?_
  intro k hk1 hk2
  interval_cases k <;> decide

lemma terms_3 : terms 3 = [6, 4, 3, 2, 1] := by
  rw [show terms 3 = next (terms 2) :: terms 2 by rfl]
  rw [terms_2, next_2]

lemma next_3 : next [6, 4, 3, 2, 1] = 8 := by
  refine next_eq [6, 4, 3, 2, 1] 6 8 (by decide) rfl (by decide) ?_
  intro k hk1 hk2
  interval_cases k <;> decide

lemma terms_4 : terms 4 = [8, 6, 4, 3, 2, 1] := by
  rw [show terms 4 = next (terms 3) :: terms 3 by rfl]
  rw [terms_3, next_3]

lemma next_4 : next [8, 6, 4, 3, 2, 1] = 11 := by
  refine next_eq [8, 6, 4, 3, 2, 1] 8 11 (by decide) rfl (by decide) ?_
  intro k hk1 hk2
  interval_cases k <;> decide

lemma terms_5 : terms 5 = [11, 8, 6, 4, 3, 2, 1] := by
  rw [show terms 5 = next (terms 4) :: terms 4 by rfl]
  rw [terms_4, next_4]

lemma next_5 : next [11, 8, 6, 4, 3, 2, 1] = 13 := by
  refine next_eq [11, 8, 6, 4, 3, 2, 1] 11 13 (by decide) rfl (by decide) ?_
  intro k hk1 hk2
  interval_cases k <;> decide

lemma terms_6 : terms 6 = [13, 11, 8, 6, 4, 3, 2, 1] := by
  rw [show terms 6 = next (terms 5) :: terms 5 by rfl]
  rw [terms_5, next_5]

lemma next_6 : next [13, 11, 8, 6, 4, 3, 2, 1] = 16 := by
  refine next_eq [13, 11, 8, 6, 4, 3, 2, 1] 13 16 (by decide) rfl (by decide) ?_
  intro k hk1 hk2
  interval_cases k <;> decide

lemma terms_7 : terms 7 = [16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  rw [show terms 7 = next (terms 6) :: terms 6 by rfl]
  rw [terms_6, next_6]

lemma next_7 : next [16, 13, 11, 8, 6, 4, 3, 2, 1] = 18 := by
  refine next_eq [16, 13, 11, 8, 6, 4, 3, 2, 1] 16 18 (by decide) rfl (by decide) ?_
  intro k hk1 hk2
  interval_cases k <;> decide

lemma terms_8 : terms 8 = [18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  rw [show terms 8 = next (terms 7) :: terms 7 by rfl]
  rw [terms_7, next_7]

lemma next_8 : next [18, 16, 13, 11, 8, 6, 4, 3, 2, 1] = 26 := by
  refine next_eq [18, 16, 13, 11, 8, 6, 4, 3, 2, 1] 18 26 (by decide) rfl (by decide) ?_
  intro k hk1 hk2
  interval_cases k <;> decide

lemma terms_9 : terms 9 = [26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  rw [show terms 9 = next (terms 8) :: terms 8 by rfl]
  rw [terms_8, next_8]

lemma next_9 : next [26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] = 28 := by
  refine next_eq [26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] 26 28 (by decide) rfl (by decide) ?_
  intro k hk1 hk2
  interval_cases k <;> decide

lemma terms_10 : terms 10 = [28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  rw [show terms 10 = next (terms 9) :: terms 9 by rfl]
  rw [terms_9, next_9]

lemma next_10 : next [28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] = 36 := by
  refine next_eq [28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] 28 36 (by decide) rfl (by decide) ?_
  intro k hk1 hk2
  interval_cases k <;> decide

lemma terms_11 : terms 11 = [36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  rw [show terms 11 = next (terms 10) :: terms 10 by rfl]
  rw [terms_10, next_10]

lemma next_11 : next [36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] = 38 := by
  refine next_eq [36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] 36 38 (by decide) rfl (by decide) ?_
  intro k hk1 hk2
  interval_cases k <;> decide

lemma terms_12 : terms 12 = [38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  rw [show terms 12 = next (terms 11) :: terms 11 by rfl]
  rw [terms_11, next_11]

lemma next_12 : next [38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] = 47 := by
  refine next_eq [38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] 38 47 (by decide) rfl (by decide) ?_
  intro k hk1 hk2
  interval_cases k <;> decide

lemma terms_13 : terms 13 = [47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  rw [show terms 13 = next (terms 12) :: terms 12 by rfl]
  rw [terms_12, next_12]

lemma next_13 : next [47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] = 48 := by
  refine next_eq [47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] 47 48 (by decide) rfl (by decide) ?_
  intro k hk1 hk2
  omega

lemma terms_14 : terms 14 = [48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  rw [show terms 14 = next (terms 13) :: terms 13 by rfl]
  rw [terms_13, next_13]

lemma next_14 : next [48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] = 53 := by
  refine next_eq [48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] 48 53 (by decide) rfl (by decide) ?_
  intro k hk1 hk2
  interval_cases k <;> decide

lemma terms_15 : terms 15 = [53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  rw [show terms 15 = next (terms 14) :: terms 14 by rfl]
  rw [terms_14, next_14]

lemma next_15 : next [53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] = 57 := by
  refine next_eq [53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] 53 57 (by decide) rfl (by decide) ?_
  intro k hk1 hk2
  interval_cases k <;> decide

lemma terms_16 : terms 16 = [57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  rw [show terms 16 = next (terms 15) :: terms 15 by rfl]
  rw [terms_15, next_15]

lemma next_16 : next [57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] = 62 := by
  refine next_eq [57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] 57 62 (by decide) rfl (by decide) ?_
  intro k hk1 hk2
  interval_cases k <;> decide

lemma terms_17 : terms 17 = [62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  rw [show terms 17 = next (terms 16) :: terms 16 by rfl]
  rw [terms_16, next_16]

lemma next_17 : next [62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] = 69 := by
  refine next_eq [62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] 62 69 (by decide) rfl (by decide) ?_
  intro k hk1 hk2
  interval_cases k <;> decide

lemma terms_18 : terms 18 = [69, 62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  rw [show terms 18 = next (terms 17) :: terms 17 by rfl]
  rw [terms_17, next_17]

lemma next_18 : next [69, 62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] = 72 := by
  refine next_eq [69, 62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] 69 72 (by decide) rfl (by decide) ?_
  intro k hk1 hk2
  interval_cases k <;> decide

lemma terms_19 : terms 19 = [72, 69, 62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  rw [show terms 19 = next (terms 18) :: terms 18 by rfl]
  rw [terms_18, next_18]

lemma next_19 : next [72, 69, 62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] = 77 := by
  refine next_eq [72, 69, 62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] 72 77 (by decide) rfl (by decide) ?_
  intro k hk1 hk2
  interval_cases k <;> decide

lemma terms_20 : terms 20 = [77, 72, 69, 62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  rw [show terms 20 = next (terms 19) :: terms 19 by rfl]
  rw [terms_19, next_19]

lemma next_20 : next [77, 72, 69, 62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] = 82 := by
  refine next_eq [77, 72, 69, 62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] 77 82 (by decide) rfl (by decide) ?_
  intro k hk1 hk2
  interval_cases k <;> decide

lemma terms_21 : terms 21 = [82, 77, 72, 69, 62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  rw [show terms 21 = next (terms 20) :: terms 20 by rfl]
  rw [terms_20, next_20]

lemma next_21 : next [82, 77, 72, 69, 62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] = 87 := by
  refine next_eq [82, 77, 72, 69, 62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] 82 87 (by decide) rfl (by decide) ?_
  intro k hk1 hk2
  interval_cases k <;> decide

lemma terms_22 : terms 22 = [87, 82, 77, 72, 69, 62, 57, 53, 48, 47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  rw [show terms 22 = next (terms 21) :: terms 21 by rfl]
  rw [terms_21, next_21]

lemma u_5 : u 5 = 6 := by
  rw [u, terms_5]
  rfl

lemma u_6 : u 6 = 8 := by
  rw [u, terms_6]
  rfl

lemma u_7 : u 7 = 11 := by
  rw [u, terms_7]
  rfl

lemma u_8 : u 8 = 13 := by
  rw [u, terms_8]
  rfl

lemma u_9 : u 9 = 16 := by
  rw [u, terms_9]
  rfl

lemma u_10 : u 10 = 18 := by
  rw [u, terms_10]
  rfl

lemma u_11 : u 11 = 26 := by
  rw [u, terms_11]
  rfl

lemma u_12 : u 12 = 28 := by
  rw [u, terms_12]
  rfl

lemma u_13 : u 13 = 36 := by
  rw [u, terms_13]
  rfl

lemma u_14 : u 14 = 38 := by
  rw [u, terms_14]
  rfl

lemma u_15 : u 15 = 47 := by
  rw [u, terms_15]
  rfl

lemma u_16 : u 16 = 48 := by
  rw [u, terms_16]
  rfl

lemma u_17 : u 17 = 53 := by
  rw [u, terms_17]
  rfl

lemma u_18 : u 18 = 57 := by
  rw [u, terms_18]
  rfl

lemma u_19 : u 19 = 62 := by
  rw [u, terms_19]
  rfl

lemma u_20 : u 20 = 69 := by
  rw [u, terms_20]
  rfl

lemma u_21 : u 21 = 72 := by
  rw [u, terms_21]
  rfl

lemma u_22 : u 22 = 77 := by
  rw [u, terms_22]
  rfl

end
end


theorem OMA.solution : OMA.R_oeis_a331729_R1.H1 := by
  intro n hn1 hn2
  interval_cases n

  · rw [u_7, u_5]; omega
  · rw [u_8, u_6]; omega
  · rw [u_9, u_7]; omega
  · rw [u_10, u_8]; omega
  · rw [u_11, u_9]; omega
  · rw [u_12, u_10]; omega
  · rw [u_13, u_11]; omega
  · rw [u_14, u_12]; omega
  · rw [u_15, u_13]; omega
  · rw [u_16, u_14]; omega
  · rw [u_17, u_15]; omega
  · rw [u_18, u_16]; omega
  · rw [u_19, u_17]; omega
  · rw [u_20, u_18]; omega
  · rw [u_21, u_19]; omega
  · rw [u_22, u_20]; omega
