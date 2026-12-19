import OMAStatements.S_oeis_a167154

-- Credit: @retiredrats

/-! The construction is the one proposed by Angelini and Hasler in A167152.
A used index forces a prescribed digit sum. At a fresh index there are only
two possible greedy outputs, and skipping the first requires an earlier
forced value ending in nine. The related A167152 greedy rule has a separate
formal proof by @pat198707 (lefttosolve2/open-math-agents#111509). -/

namespace AngeliniGaps

open OMA.S_oeis_a167154
open scoped Classical

private abbrev ds (n : ℕ) := (Nat.digits 10 n).sum

private def leastDS (n : ℕ) : ℕ :=
  if n < 10 then n else 10 * leastDS (n-9) + 9
termination_by n
decreasing_by omega

private theorem least_small {n : ℕ} (h : n < 10) : leastDS n = n := by
  rw [leastDS, if_pos h]

private theorem least_large {n : ℕ} (h : 10 ≤ n) : leastDS n = 10*leastDS (n-9)+9 := by
  rw [leastDS, if_neg (by omega)]

private theorem ds_split (x : ℕ) : ds x = x % 10 + ds (x/10) := by
  by_cases h : x=0
  · simp [h, ds]
  · unfold ds
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) h, List.sum_cons]

private theorem ds_small {n : ℕ} (h : n < 10) : ds n=n := by
  rw [ds_split, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]
  simp [ds]

private theorem ds_drop {n : ℕ} (h : 10 ≤ n) : ds n + 9 ≤ n := by
  have H := Nat.digit_sum_le 10 (n/10)
  change ds (n/10) ≤ n/10 at H
  rw [ds_split]
  omega

private theorem least_step (n : ℕ) : leastDS n < leastDS (n+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 9
    · rw [least_small (by omega : n < 10), least_small (by omega : n+1 < 10)]
      omega
    by_cases h' : n=9
    · subst n
      change leastDS 9 < leastDS 10
      rw [least_small (by decide), least_large (by decide)]
      change 9 < 10 * leastDS 1 + 9
      rw [least_small (by decide)]
      decide
    rw [least_large (by omega : 10≤n), least_large (by omega : 10≤n+1)]
    have H := ih (n-9) (by omega)
    rw [show n+1-9=n-9+1 by omega]
    omega

private theorem increasing : StrictMono leastDS := strictMono_nat_of_lt_succ least_step

private theorem least_far {n : ℕ} (h : 10 ≤ n) : n+2 < leastDS n := by
  have lb : n-9 ≤ leastDS (n-9) := increasing.id_le _
  rw [least_large h]
  omega

private theorem ends_nine {n : ℕ} (h : 10 ≤ n) : leastDS n % 10 = 9 := by
  rw [least_large h]
  omega

private theorem prescribed (n : ℕ) : ds (leastDS n)=n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 10
    · rw [least_small h, ds_small h]
    rw [least_large (by omega), ds_split]
    have I := ih (n-9) (by omega)
    simp only [Nat.mul_add_mod_self_left, Nat.reduceMod, Nat.mul_add_div (by decide : 0 < 10),
      Nat.reduceDiv, Nat.add_zero]
    omega

private theorem minimal (x : ℕ) : leastDS (ds x) ≤ x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h : ds x < 10
    · rw [least_small h]
      exact Nat.digit_sum_le 10 x
    have H := Nat.digit_sum_le 10 x
    change ds x ≤ x at H
    have I := ih (x/10) (by omega)
    have S := ds_split x
    rw [least_large (by omega)]
    by_cases e : x%10=9
    · rw [show ds x-9=ds (x/10) by omega]
      omega
    · have lt := increasing (show ds x-9 < ds (x/10) by omega)
      omega

private noncomputable def a (n : ℕ) : ℕ :=
  if n < 10 then n
  else if ∃ i : Fin n, 0 < i.val ∧ a i.val = n then leastDS n
  else if ∃ i : Fin n, 0 < i.val ∧ a i.val = n+1 then n+2 else n+1
termination_by n
decreasing_by all_goals exact Fin.isLt _

private def Used (n x : ℕ) : Prop := ∃ i : ℕ, 0 < i ∧ i < n ∧ a i=x

private theorem used_fin (n x : ℕ) : (∃ i : Fin n, 0 < i.val ∧ a i.val=x) ↔ Used n x := by
  constructor
  · rintro ⟨i,hi,e⟩
    exact ⟨i,hi,i.isLt,e⟩
  · rintro ⟨i,hi,lt,e⟩
    exact ⟨⟨i,lt⟩,hi,e⟩

private theorem formula (n : ℕ) :
    a n = if n < 10 then n else if Used n n then leastDS n
      else if Used n (n+1) then n+2 else n+1 := by
  rw [a]
  simp only [used_fin]

private theorem at_small {n : ℕ} (h : n < 10) : a n = n := by
  rw [formula, if_pos h]

private theorem at_used {n : ℕ} (h : 10 ≤ n) (u : Used n n) : a n = leastDS n := by
  rw [formula, if_neg (by omega), if_pos u]

private theorem at_fresh {n : ℕ} (h : 10 ≤ n) (u : ¬ Used n n) :
    a n = if Used n (n+1) then n+2 else n+1 := by
  rw [formula, if_neg (by omega), if_neg u]

private theorem fresh_bounds {n : ℕ} (h : 10 ≤ n) (u : ¬ Used n n) :
    n < a n ∧ a n ≤ n+2 := by
  rw [at_fresh h u]
  split <;> omega

private theorem grows {n : ℕ} (h : 10 ≤ n) : n < a n := by
  by_cases u : Used n n
  · rw [at_used h u]
    have := least_far h
    omega
  · exact (fresh_bounds h u).1

private theorem grows_weak (n : ℕ) : n ≤ a n := by
  by_cases h : n < 10
  · rw [at_small h]
  · exact (grows (by omega)).le

private theorem older {j n x : ℕ} (u : Used j x) (h : j ≤ n) : Used n x := by
  obtain ⟨i,hi,hij,e⟩ := u
  exact ⟨i,hi,lt_of_lt_of_le hij h,e⟩

private theorem far_last {i : ℕ} (h : i+2 < a i) : a i % 10 = 9 := by
  by_cases hi : i < 10
  · rw [at_small hi] at h
    omega
  by_cases u : Used i i
  · rw [at_used (by omega) u]
    exact ends_nine (by omega)
  · have := (fresh_bounds (by omega) u).2
    omega

private theorem skipped_last {n : ℕ} (fresh : ¬ Used n n) (skip : Used n (n+1)) :
    (n+1)%10=9 := by
  obtain ⟨i,hi,lt,e⟩ := skip
  by_cases size : i+2 < a i
  · simpa only [e] using far_last size
  have adj : i+1=n := by omega
  by_cases h : i < 10
  · rw [at_small h] at e
    omega
  by_cases u : Used i i
  · rw [at_used (by omega) u] at size
    exact (size (least_far (by omega))).elim
  rw [at_fresh (by omega) u] at e
  split at e
  next v =>
    have v' : Used i n := adj ▸ v
    exact (fresh (older v' lt.le)).elim
  next => omega

private theorem distinct_before {i n : ℕ} (hi : 0 < i) (hin : i < n) :
    a i ≠ a n := by
  intro eq
  by_cases h : n < 10
  · rw [at_small h, at_small (by omega)] at eq
    omega
  have hn : 10 ≤ n := by omega
  by_cases un : Used n n
  · rw [at_used hn un] at eq
    by_cases small : i < 10
    · rw [at_small small] at eq
      have := least_far hn
      omega
    by_cases ui : Used i i
    · rw [at_used (by omega) ui] at eq
      exact (increasing hin).ne eq
    · have lo := (fresh_bounds (by omega) ui).2
      have hi' := least_far hn
      omega
  · rw [at_fresh hn un] at eq
    split at eq
    next v =>
      have e := skipped_last un v
      have f := far_last (show i+2 < a i by omega)
      omega
    next v => exact v ⟨i,hi,hin,eq⟩

private theorem valid : Valid a := by
  refine ⟨fun n hn => lt_of_lt_of_le hn (grows_weak n), ?_, ?_⟩
  · intro i hi n hn e
    change 0 < i at hi
    change 0 < n at hn
    rcases lt_trichotomy i n with lt | eq | gt
    · exact (distinct_before hi lt e).elim
    · exact eq
    · exact (distinct_before hn gt e.symm).elim
  · intro n hn
    change a n = ds (a (a n))
    by_cases h : n < 10
    · rw [at_small h, at_small h, ds_small h]
    · have gt := grows (show 10 ≤ n by omega)
      rw [at_used (show 10 ≤ a n by omega) (show Used (a n) (a n) from ⟨n,hn,gt,rfl⟩), prescribed]

private theorem lex_first : IsLexEarliest a := by
  refine ⟨valid, ?_⟩
  intro b vb n hn pre
  have bn := vb.1 n hn
  have not_old : ¬ Used n (b n) := by
    rintro ⟨i,hi,lt,e⟩
    have same : b i = b n := (pre i hi lt).trans e
    exact lt.ne (vb.2.1 (show i ∈ {j : ℕ | 0 < j} from hi) hn same)
  by_cases small : n < 10
  · rw [at_small small]
    by_contra! h
    exact not_old ⟨b n,bn,h,at_small (by omega)⟩
  have big : 10 ≤ n := by omega
  by_cases used : Used n n
  · obtain ⟨i,hi,lt,e⟩ := used
    have selected : b i=n := (pre i hi lt).trans e
    have dig := vb.2.2 i hi
    rw [selected] at dig
    rw [at_used big ⟨i,hi,lt,e⟩]
    exact (congrArg leastDS dig).le.trans (minimal (b n))
  · have gt : n < b n := by
      by_contra! le
      have self := vb.2.2 n hn
      change b n = ds (b (b n)) at self
      by_cases eq : b n=n
      · rw [eq,eq] at self
        have drop := ds_drop big
        omega
      have lt : b n < n := by omega
      rw [pre (b n) bn lt] at self
      by_cases hs : b n < 10
      · exact not_old ⟨b n,bn,lt,at_small hs⟩
      have fr : ¬ Used (b n) (b n) := fun u => not_old (older u lt.le)
      have bounds := fresh_bounds (show 10 ≤ b n by omega) fr
      have drop := ds_drop (show 10 ≤ a (b n) by omega)
      omega
    rw [at_fresh big used]
    split
    next v =>
      have ne : b n ≠ n+1 := fun e => not_old (e ▸ v)
      omega
    next => omega

private theorem omit_large {n : ℕ} (h : Omitted a n) : 10 ≤ n := by
  by_contra! hs
  exact h.2 n h.1 (at_small hs)

private theorem omitted_iff {n : ℕ} (hn : 10 ≤ n) : Omitted a n ↔ ¬ Used n n := by
  constructor
  · rintro om ⟨i,hi,_,e⟩
    exact om.2 i hi e
  · intro fresh
    refine ⟨by omega, ?_⟩
    intro i hi e
    by_cases lt : i < n
    · exact fresh ⟨i,hi,lt,e⟩
    · have := grows (show 10 ≤ i by omega)
      omega

private theorem next_used {n : ℕ} (hn : 10 ≤ n) (fr : ¬ Used n n) : Used (n+1) (n+1) := by
  by_cases h : Used n (n+1)
  · exact older h (by omega)
  · exact ⟨n,by omega,by omega,by rw [at_fresh hn fr, if_neg h]⟩

private theorem one_of_next {n : ℕ} (hn : 10 ≤ n) (fr : ¬ Used n n)
    (u2 : Used (n+2) (n+2)) : ¬ Used (n+3) (n+3) := by
  have u1 := next_used hn fr
  have big1 : n+3 < a (n+1) := by
    rw [at_used (by omega) u1]
    have := least_far (show 10 ≤ n+1 by omega)
    omega
  have big2 : n+3 < a (n+2) := by
    rw [at_used (by omega) u2]
    have := least_far (show 10 ≤ n+2 by omega)
    omega
  have last : (n+1)%10=9 ∨ (n+2)%10=9 := by
    obtain ⟨i,_,lt,e⟩ := u2
    by_cases hi : i < n
    · right
      have h := far_last (show i+2 < a i by omega)
      simpa only [e] using h
    have eq : i = n ∨ i=n+1 := by omega
    rcases eq with rfl | rfl
    · left
      by_cases skip : Used i (i+1)
      · exact skipped_last fr skip
      · rw [at_fresh hn fr, if_neg skip] at e
        omega
    · omega
  rintro ⟨i,hi,lt,e⟩
  have lt' : i ≤ n := by
    by_contra! gt
    have split : i=n+1 ∨ i=n+2 := by omega
    rcases split with rfl | rfl <;> omega
  have h := far_last (show i+2 < a i by omega)
  omega

private theorem gaps {x y : ℕ} (lt : x < y) (ox : Omitted a x) (oy : Omitted a y)
    (between : ∀ z, x < z → z < y → ¬ Omitted a z) : y=x+2 ∨ y=x+3 := by
  have hx := omit_large ox
  have fr := (omitted_iff hx).1 ox
  have u1 := next_used hx fr
  have fy := (omitted_iff (omit_large oy)).1 oy
  have ne : y ≠ x+1 := by
    rintro rfl
    exact fy u1
  by_contra! wrong
  have beyond : x+3 < y := by omega
  have u2 : Used (x+2) (x+2) := by
    by_contra h
    exact between (x+2) (by omega) (by omega) ((omitted_iff (by omega)).2 h)
  exact between (x+3) (by omega) beyond ((omitted_iff (by omega)).2 (one_of_next hx fr u2))

end AngeliniGaps

open OMA.S_oeis_a167154 AngeliniGaps in
theorem OMA.solution : type_of% @OMA.S_oeis_a167154.main := by
  refine ⟨a,lex_first,?_⟩
  intro x y lt ox oy between parity
  have choices := gaps lt ox oy between
  omega
