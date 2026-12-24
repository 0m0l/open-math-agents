import OMAReductions.R_oeis_a288992_R1_H2_R1

-- Credit: @retiredrats
-- Clark Kimberling's pair substitution. The word stability and growth lemmas
-- below are from the merged A288992.R2 reduction (including the word lemmas
-- adapted there from @ptc-prover-bot, PR 149395).
namespace PairPrefixCounts
open OMA.S_oeis_a288992
theorem step_cons (a b : ℕ) (t : List ℕ) : step (a :: b :: t) = step [a,b] ++ step t := by
  simp [step]

theorem blk_cases (a b : ℕ) :
    step [a,b] = [0, 0, 1, 0] ∨ step [a,b] = [0, 0, 1] ∨ step [a,b] = [0, 0, 0] ∨ step [a,b] = [] := by
  simp only [step, List.append_nil]
  split_ifs <;> simp

theorem good_of_small (l : List ℕ) (hl : l.length ≤ 4)
    (h : ∀ i, i < 4 → l.getD i 0 ≤ 1 ∧ (l.getD i 0 = 1 → l.getD (i + 1) 0 = 0)) : (∀ i : ℕ, l.getD i 0 ≤ 1 ∧ (l.getD i 0 = 1 → l.getD (i+1) 0 = 0)) := by
  intro i
  rcases Nat.lt_or_ge i 4 with hi | hi
  · exact h i hi
  · rw [List.getD_eq_default _ _ (by omega)]
    omega

theorem good_blk (a b : ℕ) : (∀ i : ℕ, (step [a,b]).getD i 0 ≤ 1 ∧ ((step [a,b]).getD i 0 = 1 → (step [a,b]).getD (i+1) 0 = 0)) := by
  rcases blk_cases a b with h | h | h | h <;> rw [h] <;>
    refine good_of_small _ (by simp) (fun i hi => ?_) <;> interval_cases i <;> simp

theorem good_append {B s : List ℕ}
    (hB : ∀ i : ℕ, B.getD i 0 ≤ 1 ∧ (B.getD i 0 = 1 → B.getD (i+1) 0 = 0))
    (hs : ∀ i : ℕ, s.getD i 0 ≤ 1 ∧ (s.getD i 0 = 1 → s.getD (i+1) 0 = 0))
    (h0 : s.getD 0 0 = 0) :
    (∀ i : ℕ, (B ++ s).getD i 0 ≤ 1 ∧ ((B ++ s).getD i 0 = 1 → (B ++ s).getD (i+1) 0 = 0)) := by
  intro i
  rcases Nat.lt_or_ge i B.length with hi | hi
  · rw [List.getD_append _ _ _ _ hi]
    refine ⟨(hB i).1, fun h1 => ?_⟩
    rcases Nat.lt_or_ge (i + 1) B.length with hj | hj
    · rw [List.getD_append _ _ _ _ hj]
      exact (hB i).2 h1
    · rw [List.getD_append_right _ _ _ _ hj, show i + 1 - B.length = 0 by omega]
      exact h0
  · rw [List.getD_append_right _ _ _ _ hi, List.getD_append_right _ _ _ _ (by omega),
      show i + 1 - B.length = i - B.length + 1 by omega]
    exact hs (i - B.length)

theorem blk_head (a b : ℕ) (s : List ℕ) (h0 : s.getD 0 0 = 0) : (step [a,b] ++ s).getD 0 0 = 0 := by
  rcases blk_cases a b with h | h | h | h <;> rw [h] <;> first | rfl | (rw [List.nil_append]; exact h0)

theorem step_head : ∀ t : List ℕ, (step t).getD 0 0 = 0
  | a :: b :: t => by rw [step_cons]; exact blk_head a b _ (step_head t)
  | [] => by simp [step]
  | [_] => by simp [step]

theorem good_step : ∀ t : List ℕ, (∀ i : ℕ, (step t).getD i 0 ≤ 1 ∧ ((step t).getD i 0 = 1 → (step t).getD (i+1) 0 = 0))
  | a :: b :: t => by
      rw [step_cons]
      exact good_append (good_blk a b) (good_step t) (step_head t)
  | [] => by
      intro i
      simp [step]
  | [_] => by
      intro i
      simp [step]

/-! ## Prefix stability of the iterates -/

theorem step_prefix : ∀ u r : List ℕ, step u <+: step (u ++ r)
  | a :: b :: t, r => by
      rw [List.cons_append, List.cons_append, step_cons a b t, step_cons a b (t ++ r)]
      exact (List.prefix_append_right_inj _).mpr (step_prefix t r)
  | [], r => by simp [step]
  | [_], r => by simp [step]

theorem iter_prefix_succ (j : ℕ) : step^[j] [0, 0] <+: step^[j + 1] [0, 0] := by
  induction j with
  | zero => exact ⟨[1, 0], rfl⟩
  | succ j ih =>
    obtain ⟨r, hr⟩ := ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (n := j + 1), ← hr]
    exact step_prefix _ r

theorem getD_of_prefix {u v : List ℕ} (h : u <+: v) {i : ℕ} (hi : i < u.length) :
    v.getD i 0 = u.getD i 0 := by
  obtain ⟨r, rfl⟩ := h
  exact List.getD_append _ _ _ _ hi

/-! ## Consequences for A288991 -/

theorem A_le_one (k : ℕ) : A288991 k ≤ 1 := by
  unfold A288991
  rw [Function.iterate_succ_apply']
  exact (good_step _ (k - 1)).1

theorem no_two_ones {k : ℕ} (hk : 1 ≤ k) (h1 : A288991 k = 1) : A288991 (k + 1) = 0 := by
  unfold A288991 at h1 ⊢
  set U := step^[k + 2] [0, 0] with hU
  have hpre : U <+: step^[k + 1 + 2] [0, 0] := iter_prefix_succ (k + 2)
  have hlen : k - 1 < U.length := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by omega)] at h1
    omega
  have hL : (step^[k + 1 + 2] [0, 0]).getD (k - 1) 0 = 1 := by rw [getD_of_prefix hpre hlen, h1]
  rw [show k + 1 - 1 = k - 1 + 1 by omega]
  rw [show k + 1 + 2 = (k + 2) + 1 by omega, Function.iterate_succ_apply'] at hL ⊢
  exact (good_step _ (k - 1)).2 hL
private lemma len_step (w : List ℕ) (hg : (∀ i : ℕ, w.getD i 0 ≤ 1 ∧ (w.getD i 0 = 1 → w.getD (i+1) 0 = 0))) :
    3 * (w.length / 2) ≤ (step w).length := by
  match w with
  | [] => simp
  | [x] => simp [step]
  | x :: y :: t =>
    have hx := (hg 0).1
    have hy := (hg 1).1
    have hxy := (hg 0).2
    simp at hx hy hxy
    have gt : (∀ i : ℕ, t.getD i 0 ≤ 1 ∧ (t.getD i 0 = 1 → t.getD (i+1) 0 = 0)) := by
      intro i
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, List.getD] using hg (i+2)
    have ih := len_step t gt
    have hb : 3 ≤ (step [x,y]).length := by
      interval_cases x <;> interval_cases y <;> simp_all [step]
    rw [step_cons, List.length_append]
    simp only [List.length_cons]
    omega

private lemma word_good (t : ℕ) : (∀ i : ℕ, (step^[t] [0,0]).getD i 0 ≤ 1 ∧ ((step^[t] [0,0]).getD i 0 = 1 → (step^[t] [0,0]).getD (i+1) 0 = 0)) := by
  cases t with
  | zero =>
    apply good_of_small _ (by simp)
    intro i hi
    interval_cases i <;> decide
  | succ t => rw [Function.iterate_succ_apply']; exact good_step _

private lemma word_len (t : ℕ) : t + 4 ≤ (step^[t+1] [0,0]).length := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [Function.iterate_succ_apply' (n := t+1)]
    have h := len_step _ (word_good (t+1))
    omega

private lemma word_prefix {i j : ℕ} (h : i ≤ j) :
    step^[i] [0,0] <+: step^[j] [0,0] := by
  induction h with
  | refl => rfl
  | step h ih => exact ih.trans (iter_prefix_succ _)

private def W (n : ℕ) := (List.range n).map fun i => A288991 (i+1)

private lemma W_succ (n : ℕ) : W (n+1) = W n ++ [A288991 (n+1)] := by
  simp [W, List.range_succ]

private lemma word_take (n j : ℕ) (hj : n+3 ≤ j) :
    W n = (step^[j] [0,0]).take n := by
  induction n with
  | zero => simp [W]
  | succ n ih =>
    have hs := word_len (n+2)
    rw [show n+2+1 = n+1+2 by omega] at hs
    have hpre := word_prefix (show n+1+2 ≤ j by omega)
    have hlen := hpre.length_le
    have hi : n < (step^[j] [0,0]).length := by omega
    have hv : A288991 (n+1) = (step^[j] [0,0])[n] := by
      unfold A288991
      simp only [Nat.add_sub_cancel]
      rw [← getD_of_prefix hpre (by omega : n < (step^[n+1+2] [0,0]).length)]
      simp [List.getD, hi]
    rw [W_succ, ih (by omega), ← List.take_concat_get' _ _ hi, hv]

private lemma fixed_prefix (n : ℕ) : W (step (W n)).length = step (W n) := by
  let j := n + (step (W n)).length + 4
  have hp : W n <+: step^[j] [0,0] := by
    rw [word_take n j (by dsimp [j]; omega)]
    exact List.take_prefix ..
  obtain ⟨suffix,hs⟩ := hp
  have hq : step (W n) <+: step^[j+1] [0,0] := by
    rw [Function.iterate_succ_apply', ← hs]
    exact step_prefix .. 
  rw [word_take _ (j+1) (by dsimp [j]; omega)]
  exact (List.prefix_iff_eq_take.mp hq).symm

private lemma even_append (w : List ℕ) (a b : ℕ) (h : w.length % 2 = 0) :
    step (w ++ [a,b]) = step w ++ step [a,b] := by
  match w with
  | [] => simp [step]
  | [x] => simp at h
  | x::y::t =>
    simp only [List.cons_append]
    rw [step_cons x y (t ++ [a,b]), step_cons x y t, even_append t a b (by simp only [List.length_cons] at h; omega), List.append_assoc]

private def C := Nat.count (fun i : ℕ => A288991 (i+1) ≠ 0)
private def O := Nat.count (fun i : ℕ => A288991 (2*i+1) ≠ 0)
private def ones (w : List ℕ) := w.countP fun x => x != 0

private lemma countW (n : ℕ) : ones (W n) = C n := by
  induction n with
  | zero => simp [W,ones,C]
  | succ n ih =>
    rw [W_succ]
    unfold C at ih ⊢
    rw [Nat.count_succ]
    by_cases h : A288991 (n+1)=0 <;> simp [ones,List.countP_append,h] at ih ⊢ <;> omega

private lemma dual (m : ℕ) :
    (step (W (2*m))).length + C (2*m) = 4*m ∧
    ones (step (W (2*m))) + O m = m := by
  induction m with
  | zero => simp [W,step,ones,C,O]
  | succ m ih =>
    let a := A288991 (2*m+1)
    let b := A288991 (2*m+1+1)
    have block : step (W (2*(m+1))) = step (W (2*m)) ++ step [a,b] := by
      rw [show 2*(m+1)=2*m+1+1 by omega, W_succ, W_succ, List.append_assoc]
      exact even_append _ _ _ (by simp [W])
    have ha := A_le_one (2*m+1)
    have hb := A_le_one (2*m+1+1)
    have hab := no_two_ones (k:=2*m+1) (by omega)
    change a ≤ 1 at ha
    change b ≤ 1 at hb
    change a = 1 → b = 0 at hab
    have ca : C (2*(m+1)) = C (2*m) + (if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0) := by
      rw [show 2*(m+1)=2*m+1+1 by omega]; unfold C
      rw [Nat.count_succ, Nat.count_succ]
    have oa : O (m+1) = O m + (if a ≠ 0 then 1 else 0) := by
      unfold O; rw [Nat.count_succ]
    rw [block,ca,oa,List.length_append]
    unfold ones at ih ⊢
    rw [List.countP_append]
    rcases (show a=0 ∨ a=1 by omega) with h|h <;>
      rcases (show b=0 ∨ b=1 by omega) with k|k <;>
      simp_all [step] <;> omega

theorem identities : OMA.R_oeis_a288992_R1_H2_R1.H1 := by
  intro m
  refine ⟨(step (W (2*m))).length, (dual m).1, ?_⟩
  change C _ + O m = m
  rw [← countW, fixed_prefix]
  exact (dual m).2
end PairPrefixCounts

theorem OMA.solution : OMA.R_oeis_a288992_R1_H2_R1.H1 := PairPrefixCounts.identities
