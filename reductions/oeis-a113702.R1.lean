import OMAStatements.S_oeis_a113702
import Mathlib.Tactic.IntervalCases

-- Reduction oeis-a113702.R1 of A113702: the trajectory of 10 under k -> A111273(k)
-- is not purely periodic, where A111273(n) is the least divisor of n*(n+1)/2 not
-- among earlier terms.
-- Credit: @vmancier
-- Eliminates the inner universal quantifier over n losslessly (periodic iff traj p = 10),
-- certifies the exact first 23 terms of A111273 in Lean, and closes all periods 1 <= p <= 6
-- (traj 1..6 = 11, 22, 23, 12, 13, 91).

namespace OMA.R_oeis_a113702_R1

open OMA.S_oeis_a113702

/-- Remaining candidate periods 7 <= p <= 10000. -/
def H1 : Prop :=
  ∀ p : ℕ, 7 ≤ p → p ≤ 10000 → traj p ≠ 10

/-- Remaining tail periods p > 10000. -/
def H2 : Prop :=
  ∀ p : ℕ, 10000 < p → traj p ≠ 10

section Helpers

private theorem traj_periodic_iff (p : ℕ) :
    (∀ n : ℕ, traj (n + p) = traj n) ↔ traj p = 10 := by
  constructor
  · intro h; simpa [traj] using h 0
  · intro hp n
    induction n with
    | zero => simpa [traj] using hp
    | succ n ih =>
      rw [show n + 1 + p = (n + p) + 1 by omega]
      simp only [traj, ih]

private def allPrevFail (T : ℕ) (seen : List ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => allPrevFail T seen k && (!(decide (k ∣ T)) || decide (k ∈ seen))

private theorem allPrevFail_sound (T : ℕ) (seen : List ℕ) : ∀ d,
    allPrevFail T seen d = true → ∀ k, k < d → k ∣ T → k ∈ seen
  | 0, _, k, hk, _ => by omega
  | d + 1, h, k, hk, hd => by
    unfold allPrevFail at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at h
    by_cases hkd : k = d
    · subst hkd
      rcases h.2 with hnd | hm
      · exact absurd hd hnd
      · exact hm
    · exact allPrevFail_sound T seen d h.1 k (by omega) hd

private def isLeastDiv (T : ℕ) (seen : List ℕ) (d : ℕ) : Bool :=
  decide (d ∣ T) && !(decide (d ∈ seen)) && allPrevFail T seen d

private theorem isLeastDiv_eq_sInf {T d : ℕ} {seen : List ℕ}
    (h : isLeastDiv T seen d = true) :
    sInf {x : ℕ | x ∣ T ∧ x ∉ seen} = d := by
  unfold isLeastDiv at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at h
  rcases h with ⟨⟨hd, hnm⟩, hprev⟩
  refine le_antisymm (Nat.sInf_le ⟨hd, hnm⟩) ?_
  refine le_csInf ⟨d, hd, hnm⟩ ?_
  rintro x ⟨hxd, hxnm⟩
  by_contra hlt
  push Not at hlt
  exact hxnm (allPrevFail_sound T seen d hprev x hlt hxd)

private theorem termsList_step {n d : ℕ} {prev : List ℕ}
    (hp : termsList n = prev)
    (hchk : isLeastDiv ((n + 1) * (n + 2) / 2) prev d = true) :
    termsList (n + 1) = prev ++ [d] := by
  unfold termsList
  rw [hp, isLeastDiv_eq_sInf hchk]

private theorem termsList_prefix {m n : ℕ} (hmn : m ≤ n) :
    ∃ rest : List ℕ, termsList n = termsList m ++ rest := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst this; exact ⟨[], by simp⟩
  | succ n ih =>
    by_cases heq : m = n + 1
    · subst heq; exact ⟨[], by simp⟩
    · obtain ⟨rest, hr⟩ := ih (by omega)
      refine ⟨rest ++ [sInf {d : ℕ | d ∣ (n + 1) * (n + 2) / 2 ∧ d ∉ termsList n}], ?_⟩
      simp only [termsList, hr, List.append_assoc]

private theorem termsList_len : ∀ n : ℕ, (termsList n).length = n
  | 0 => rfl
  | n + 1 => by simp [termsList, termsList_len n]

private theorem A111273_of_full {k n v : ℕ} {full : List ℕ}
    (hkn : k ≤ n) (hk1 : 1 ≤ k) (hfull : termsList n = full)
    (hv : full.getD (k - 1) 0 = v) : A111273 k = v := by
  unfold A111273
  obtain ⟨rest, hr⟩ := termsList_prefix hkn
  rw [hfull] at hr
  have hlen : k - 1 < (termsList k).length := by rw [termsList_len]; omega
  have : (termsList k ++ rest).getD (k - 1) 0 = (termsList k).getD (k - 1) 0 := by
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left hlen]
  rw [← this, ← hr, hv]

private theorem tl_1 : termsList 1 = [1] := by
  simpa using termsList_step (n := 0) (prev := []) (d := 1) rfl (by decide)
private theorem tl_2 : termsList 2 = [1, 3] := by
  have := termsList_step (n := 1) (prev := [1]) (d := 3) tl_1 (by decide)
  simpa using this
private theorem tl_3 : termsList 3 = [1, 3, 2] := by
  have := termsList_step (n := 2) (prev := [1, 3]) (d := 2) tl_2 (by decide)
  simpa using this
private theorem tl_4 : termsList 4 = [1, 3, 2, 5] := by
  have := termsList_step (n := 3) (prev := [1, 3, 2]) (d := 5) tl_3 (by decide)
  simpa using this
private theorem tl_5 : termsList 5 = [1, 3, 2, 5, 15] := by
  have := termsList_step (n := 4) (prev := [1, 3, 2, 5]) (d := 15) tl_4 (by decide)
  simpa using this
private theorem tl_6 : termsList 6 = [1, 3, 2, 5, 15, 7] := by
  have := termsList_step (n := 5) (prev := [1, 3, 2, 5, 15]) (d := 7) tl_5 (by decide)
  simpa using this
private theorem tl_7 : termsList 7 = [1, 3, 2, 5, 15, 7, 4] := by
  have := termsList_step (n := 6) (prev := [1, 3, 2, 5, 15, 7]) (d := 4) tl_6 (by decide)
  simpa using this
private theorem tl_8 : termsList 8 = [1, 3, 2, 5, 15, 7, 4, 6] := by
  have := termsList_step (n := 7) (prev := [1, 3, 2, 5, 15, 7, 4]) (d := 6) tl_7 (by decide)
  simpa using this
private theorem tl_9 : termsList 9 = [1, 3, 2, 5, 15, 7, 4, 6, 9] := by
  have := termsList_step (n := 8) (prev := [1, 3, 2, 5, 15, 7, 4, 6]) (d := 9) tl_8 (by decide)
  simpa using this
private theorem tl_10 : termsList 10 = [1, 3, 2, 5, 15, 7, 4, 6, 9, 11] := by
  have := termsList_step (n := 9) (prev := [1, 3, 2, 5, 15, 7, 4, 6, 9]) (d := 11) tl_9 (by decide)
  simpa using this
private theorem tl_11 : termsList 11 = [1, 3, 2, 5, 15, 7, 4, 6, 9, 11, 22] := by
  have := termsList_step (n := 10) (prev := [1, 3, 2, 5, 15, 7, 4, 6, 9, 11]) (d := 22) tl_10 (by decide)
  simpa using this
private theorem tl_12 : termsList 12 = [1, 3, 2, 5, 15, 7, 4, 6, 9, 11, 22, 13] := by
  have := termsList_step (n := 11) (prev := [1, 3, 2, 5, 15, 7, 4, 6, 9, 11, 22]) (d := 13) tl_11 (by decide)
  simpa using this
private theorem tl_13 : termsList 13 = [1, 3, 2, 5, 15, 7, 4, 6, 9, 11, 22, 13, 91] := by
  have := termsList_step (n := 12) (prev := [1, 3, 2, 5, 15, 7, 4, 6, 9, 11, 22, 13]) (d := 91) tl_12 (by decide)
  simpa using this
private theorem tl_14 : termsList 14 = [1, 3, 2, 5, 15, 7, 4, 6, 9, 11, 22, 13, 91, 21] := by
  have := termsList_step (n := 13) (prev := [1, 3, 2, 5, 15, 7, 4, 6, 9, 11, 22, 13, 91]) (d := 21) tl_13 (by decide)
  simpa using this
private theorem tl_15 : termsList 15 = [1, 3, 2, 5, 15, 7, 4, 6, 9, 11, 22, 13, 91, 21, 8] := by
  have := termsList_step (n := 14) (prev := [1, 3, 2, 5, 15, 7, 4, 6, 9, 11, 22, 13, 91, 21]) (d := 8) tl_14 (by decide)
  simpa using this
private theorem tl_16 : termsList 16 = [1, 3, 2, 5, 15, 7, 4, 6, 9, 11, 22, 13, 91, 21, 8, 17] := by
  have := termsList_step (n := 15) (prev := [1, 3, 2, 5, 15, 7, 4, 6, 9, 11, 22, 13, 91, 21, 8]) (d := 17) tl_15 (by decide)
  simpa using this
private theorem tl_17 : termsList 17 = [1, 3, 2, 5, 15, 7, 4, 6, 9, 11, 22, 13, 91, 21, 8, 17, 51] := by
  have := termsList_step (n := 16) (prev := [1, 3, 2, 5, 15, 7, 4, 6, 9, 11, 22, 13, 91, 21, 8, 17]) (d := 51) tl_16 (by decide)
  simpa using this
private theorem tl_18 : termsList 18 = [1, 3, 2, 5, 15, 7, 4, 6, 9, 11, 22, 13, 91, 21, 8, 17, 51, 19] := by
  have := termsList_step (n := 17) (prev := [1, 3, 2, 5, 15, 7, 4, 6, 9, 11, 22, 13, 91, 21, 8, 17, 51]) (d := 19) tl_17 (by decide)
  simpa using this
private theorem tl_19 : termsList 19 = [1, 3, 2, 5, 15, 7, 4, 6, 9, 11, 22, 13, 91, 21, 8, 17, 51, 19, 10] := by
  have := termsList_step (n := 18) (prev := [1, 3, 2, 5, 15, 7, 4, 6, 9, 11, 22, 13, 91, 21, 8, 17, 51, 19]) (d := 10) tl_18 (by decide)
  simpa using this
private theorem tl_20 : termsList 20 = [1, 3, 2, 5, 15, 7, 4, 6, 9, 11, 22, 13, 91, 21, 8, 17, 51, 19, 10, 14] := by
  have := termsList_step (n := 19) (prev := [1, 3, 2, 5, 15, 7, 4, 6, 9, 11, 22, 13, 91, 21, 8, 17, 51, 19, 10]) (d := 14) tl_19 (by decide)
  simpa using this
private theorem tl_21 : termsList 21 = [1, 3, 2, 5, 15, 7, 4, 6, 9, 11, 22, 13, 91, 21, 8, 17, 51, 19, 10, 14, 33] := by
  have := termsList_step (n := 20) (prev := [1, 3, 2, 5, 15, 7, 4, 6, 9, 11, 22, 13, 91, 21, 8, 17, 51, 19, 10, 14]) (d := 33) tl_20 (by decide)
  simpa using this
private theorem tl_22 : termsList 22 = [1, 3, 2, 5, 15, 7, 4, 6, 9, 11, 22, 13, 91, 21, 8, 17, 51, 19, 10, 14, 33, 23] := by
  have := termsList_step (n := 21) (prev := [1, 3, 2, 5, 15, 7, 4, 6, 9, 11, 22, 13, 91, 21, 8, 17, 51, 19, 10, 14, 33]) (d := 23) tl_21 (by decide)
  simpa using this
private theorem tl_23 : termsList 23 = [1, 3, 2, 5, 15, 7, 4, 6, 9, 11, 22, 13, 91, 21, 8, 17, 51, 19, 10, 14, 33, 23, 12] := by
  have := termsList_step (n := 22) (prev := [1, 3, 2, 5, 15, 7, 4, 6, 9, 11, 22, 13, 91, 21, 8, 17, 51, 19, 10, 14, 33, 23]) (d := 12) tl_22 (by decide)
  simpa using this

private theorem a_10 : A111273 10 = 11 := A111273_of_full (by norm_num) (by norm_num) tl_23 (by decide)
private theorem a_11 : A111273 11 = 22 := A111273_of_full (by norm_num) (by norm_num) tl_23 (by decide)
private theorem a_22 : A111273 22 = 23 := A111273_of_full (by norm_num) (by norm_num) tl_23 (by decide)
private theorem a_23 : A111273 23 = 12 := A111273_of_full (by norm_num) (by norm_num) tl_23 (by decide)
private theorem a_12 : A111273 12 = 13 := A111273_of_full (by norm_num) (by norm_num) tl_23 (by decide)
private theorem a_13 : A111273 13 = 91 := A111273_of_full (by norm_num) (by norm_num) tl_23 (by decide)

private theorem tr_1 : traj 1 = 11 := by rw [traj]; change A111273 10 = 11; exact a_10
private theorem tr_2 : traj 2 = 22 := by rw [traj, tr_1, a_11]
private theorem tr_3 : traj 3 = 23 := by rw [traj, tr_2, a_22]
private theorem tr_4 : traj 4 = 12 := by rw [traj, tr_3, a_23]
private theorem tr_5 : traj 5 = 13 := by rw [traj, tr_4, a_12]
private theorem tr_6 : traj 6 = 91 := by rw [traj, tr_5, a_13]

private theorem small_periods (p : ℕ) (h1 : 1 ≤ p) (h6 : p ≤ 6) : traj p ≠ 10 := by
  interval_cases p
  · rw [tr_1]; norm_num
  · rw [tr_2]; norm_num
  · rw [tr_3]; norm_num
  · rw [tr_4]; norm_num
  · rw [tr_5]; norm_num
  · rw [tr_6]; norm_num

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a113702.main := by
  intro h1 h2
  rintro ⟨p, hp, hper⟩
  have heq : traj p = 10 := (traj_periodic_iff p).mp hper
  by_cases h6 : p ≤ 6
  · exact small_periods p hp h6 heq
  by_cases hbig : p ≤ 10000
  · exact h1 p (by omega) hbig heq
  · exact h2 p (by omega) heq

end OMA.R_oeis_a113702_R1
