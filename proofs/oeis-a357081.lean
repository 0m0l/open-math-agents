import OMAStatements.S_oeis_a357081

namespace A357081Proof

open OMA.S_oeis_a357081

lemma state_next (n : ℕ) : state (n+1) = step (state n) :=
  Function.iterate_succ_apply' _ _ _

lemma state_lower (n i : ℕ) : 3 ≤ state n i := by
  induction n generalizing i with
  | zero => change 3 ≤ i + 3; omega
  | succ n ih =>
    rw [state_next]
    unfold step
    split_ifs <;> apply ih

def spread (p : ℕ) (s : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < p then s i + 1 else if i = p then 3 else s (i-1) + 1

lemma step_zero (s : ℕ → ℕ) : step (spread 0 s) = spread 3 s := by
  funext i
  rcases lt_trichotomy i 3 with h | rfl | h <;>
    simp (disch := omega) [step, spread, if_pos, if_neg]

lemma step_pos (q : ℕ) (s : ℕ → ℕ) (hq : q < s 0) :
    step (spread (q+1) s) = spread q (step s) := by
  funext i
  rcases lt_trichotomy i q with h | rfl | h
  · simp (disch := omega) [step, spread, if_pos, if_neg]
  · simp (disch := omega) [step, spread, if_pos, if_neg]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    rcases lt_trichotomy j (s 0) with hj | hj | hj <;>
      simp (disch := omega) [step, spread, if_pos, if_neg]

def slot (n : ℕ) := (4 - n % 4) % 4

def countMoves (n : ℕ) := n - (n+3)/4

lemma state_spread (n : ℕ) : state n = spread (slot n) (state (countMoves n)) := by
  induction n with
  | zero =>
    funext i
    cases i <;> rfl
  | succ n ih =>
    rw [state_next n, ih]
    by_cases hn : n % 4 = 0
    · rw [show slot n = 0 by simp [slot, hn], show slot (n+1) = 3 by unfold slot; omega,
        show countMoves (n+1) = countMoves n by unfold countMoves; omega, step_zero]
    · have hp : slot n = slot (n+1) + 1 := by unfold slot; omega
      have hq : slot (n+1) < state (countMoves n) 0 := by
        have := state_lower (countMoves n) 0
        unfold slot
        omega
      rw [hp, step_pos _ _ hq, show countMoves (n+1) = countMoves n + 1 by unfold countMoves; omega, state_next]

lemma leader_four (n : ℕ) (hn : n % 4 = 0) : a n = 3 := by
  rw [a, state_spread n]
  simp [slot, spread, hn]

lemma leader_other (n : ℕ) (hn : n % 4 ≠ 0) : a n = a (countMoves n) + 1 := by
  rw [a, state_spread n]
  simp [spread, a, show 0 < slot n by unfold slot; omega]

lemma leader_b (n : ℕ) : a n = b (n+1) + 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n % 4 = 0
    · rw [leader_four n hn, b]
      have hm : (n+1) % 4 = 1 := by omega
      split <;> simp_all
    · have he : n + 1 - (n+1+3)/4 = countMoves n + 1 := by unfold countMoves; omega
      rw [leader_other n hn, ih _ (by unfold countMoves; omega)]
      conv_rhs => rw [b]
      simp [show ¬ n+1 ≤ 1 by omega, show (n+1)%4 ≠ 1 by omega, he]

lemma many (m : ℕ) (hm : 3 ≤ m) : Set.Infinite {n : ℕ | a n = m} := by
  induction m, hm using Nat.le_induction with
  | base =>
    exact Set.infinite_of_forall_exists_gt fun k => ⟨4*(k+1), leader_four _ (by omega), by omega⟩
  | succ m hm ih =>
    refine Set.infinite_of_forall_exists_gt fun k => ?_
    obtain ⟨t, ht, hkt⟩ := Set.infinite_iff_exists_gt.1 ih k
    change a t = m at ht
    let n := 4*(t/3) + t%3 + 1
    have hn : n % 4 ≠ 0 := by unfold n; omega
    have hc : countMoves n = t := by unfold countMoves n; omega
    exact ⟨n, by rw [Set.mem_setOf_eq, leader_other _ hn, hc, ht], by unfold n; omega⟩

end A357081Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a357081.main :=
  ⟨A357081Proof.many, A357081Proof.leader_b⟩
