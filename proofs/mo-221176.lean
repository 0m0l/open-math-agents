import OMAStatements.S_mo_221176
import Mathlib.Logic.Function.Iterate

namespace OMA.Mo221176Helpers

open OMA.S_mo_221176

private def next (i n x : Nat) : Nat :=
  if x = i + 1 then n + 1 else if x = i then n - 1 else n

private lemma f_cons (i n x : Nat) (w : List Nat) :
    crystalFAux i n (x :: w) =
      match crystalFAux i (next i n x) w with
      | some v => some (x :: v)
      | none => if x = i ∧ n = 0 then some ((i + 1) :: w) else none := by
  by_cases hx : x = i + 1 <;> by_cases hy : x = i <;> by_cases hn : n = 0
  all_goals
    have hpos : n ≠ 0 → 0 < n := Nat.pos_of_ne_zero
    simp [crystalFAux, next, hx, hy, hn, hpos] <;> rfl

private lemma f_none (i n : Nat) (w : List Nat) :
    crystalFAux i n w = none ↔ (sig i w).1 ≤ n := by
  induction w generalizing n with
  | nil => simp [crystalFAux, sig]
  | cons x w ih =>
    have h := ih (next i n x)
    rw [f_cons]
    cases hf : crystalFAux i (next i n x) w <;> rw [hf] at h <;> simp only [Option.some_ne_none, false_iff, true_iff] at h
    all_goals
      by_cases hx : x = i <;> by_cases hy : x = i + 1 <;> by_cases hn : n = 0
      all_goals
        simp [next, sig, hx, hy, hn] at h ⊢ <;> omega

private lemma e_cons (i x : Nat) (w : List Nat) :
    crystalE i (x :: w) =
      if x = i + 1 ∧ (sig i w).1 = 0 then some (i :: w)
      else (crystalE i w).map (x :: ·) := by
  simp [crystalE]

private lemma e_none (i : Nat) (w : List Nat) :
    crystalE i w = none ↔ (sig i w).2 = 0 := by
  induction w with
  | nil => simp [crystalE, sig]
  | cons x w ih =>
    rw [e_cons]
    by_cases hx : x = i <;> by_cases hy : x = i + 1 <;> by_cases h0 : (sig i w).1 = 0
    all_goals simp_all [sig]

private lemma e_laws (i n : Nat) (w v : List Nat)
    (hn : n ≤ (sig i w).1) (he : crystalE i w = some v) :
    (sig i v).1 = (sig i w).1 + 1 ∧ (sig i v).2 + 1 = (sig i w).2 ∧
    crystalFAux i n v = some w := by
  induction w generalizing n v with
  | nil => simp [crystalE] at he
  | cons x w ih =>
    rw [e_cons] at he
    split at he
    · rename_i h
      obtain ⟨rfl, h0⟩ := h
      obtain rfl : i :: w = v := Option.some.inj he
      simp [sig, h0] at hn
      subst n
      have hf : crystalFAux i 0 w = none := (f_none i 0 w).2 (by omega)
      simp [sig, h0, f_cons, next, hf]
    · rename_i h
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp he
      have hn' : next i n x ≤ (sig i w).1 := by
        by_cases hx : x = i <;> by_cases hy : x = i + 1
        all_goals
          simp [sig, next, hx, hy] at h hn ⊢
          omega
      obtain ⟨h1, h2, hf⟩ := ih (next i n x) u hn' hu
      refine ⟨?_, ?_, by simp [f_cons, hf]⟩
      all_goals
        by_cases hx : x = i
        · simp [sig, hx, h1, h2]
        · by_cases hy : x = i + 1
          · have hw : (sig i w).1 ≠ 0 := fun h0 => h ⟨hy, h0⟩
            simp [sig, hy, hw, h1, h2] <;> omega
          · simp [sig, hx, hy, h1, h2]

private lemma f_laws (i n : Nat) (w v : List Nat)
    (hf : crystalFAux i n w = some v) :
    (sig i v).1 + 1 = (sig i w).1 ∧ (sig i v).2 = (sig i w).2 + 1 ∧
    crystalE i v = some w := by
  have hne : i ≠ i + 1 := by omega
  induction w generalizing n v with
  | nil => simp [crystalFAux] at hf
  | cons x w ih =>
    rw [f_cons] at hf
    cases hr : crystalFAux i (next i n x) w with
    | none =>
      simp only [hr] at hf
      split at hf
      · rename_i h
        obtain ⟨hx, hn⟩ := h
        subst x
        subst n
        obtain rfl : (i + 1) :: w = v := Option.some.inj hf
        have h0 := (f_none i (next i 0 i) w).1 hr
        simp [next] at h0
        simp [sig, e_cons, h0]
      · simp at hf
    | some u =>
      simp only [hr] at hf
      obtain rfl : x :: u = v := Option.some.inj hf
      obtain ⟨h1, h2, he⟩ := ih (next i n x) u hr
      have hgt : next i n x < (sig i w).1 := by
        apply Nat.lt_of_not_ge
        intro h
        have hh := (f_none i (next i n x) w).2 h
        simp [hr] at hh
      by_cases hx : x = i
      · simp [sig, e_cons, hx, he, h1, h2]
      · by_cases hy : x = i + 1
        · simp [next, hy] at hgt
          have hw : (sig i w).1 ≠ 0 := by omega
          have hu : (sig i u).1 ≠ 0 := by omega
          simp [sig, e_cons, hy, he, h2, hw, hu] <;> omega
        · simp [sig, e_cons, hx, hy, he, h1, h2]

private def active (i x : Nat) : Prop := x = i ∨ x = i + 1

private def apart (i j : Nat) : Prop := ∀ x, active i x → ¬ active j x

private lemma apart_symm {i j : Nat} (h : apart i j) : apart j i :=
  fun x hj hi => h x hi hj

private def source (i : Nat) (up : Bool) : Nat := if up then i + 1 else i

private def target (i : Nat) (up : Bool) : Nat := if up then i else i + 1

private def hit (i : Nat) (up : Bool) (n x : Nat) (w : List Nat) : Bool :=
  (x == source i up) && ((sig i w).1 == 0) && (up || n == 0)

private def move (i : Nat) (up : Bool) (n : Nat) : List Nat → List Nat
  | [] => []
  | x :: w =>
    if hit i up n x w then target i up :: w
    else x :: move i up (next i n x) w

private lemma move_e (i n : Nat) (w : List Nat) :
    move i true n w = (crystalE i w).getD w := by
  induction w generalizing n with
  | nil => rfl
  | cons x w ih =>
    rw [move, e_cons]
    by_cases h : x = i + 1 ∧ (sig i w).1 = 0
    · simp [hit, source, target, h]
    · cases he : crystalE i w <;> simp [hit, source, h, ih, he]

private lemma move_f (i n : Nat) (w : List Nat) :
    move i false n w = (crystalFAux i n w).getD w := by
  induction w generalizing n with
  | nil => rfl
  | cons x w ih =>
    rw [move, f_cons, ih]
    cases hf : crystalFAux i (next i n x) w with
    | none =>
      by_cases h : x = i ∧ n = 0
      · obtain ⟨hx, hn⟩ := h
        have h0 := (f_none i (next i n x) w).1 hf
        simp [next, hx, hn] at h0
        simp [hit, source, target, hx, hn, h0]
      · have hh : ¬ (x = i ∧ (sig i w).1 = 0 ∧ n = 0) :=
          fun hh => h ⟨hh.1, hh.2.2⟩
        simp [hit, source, and_assoc, hh, h]
    | some v =>
      have hh : ¬ (x = i ∧ (sig i w).1 = 0 ∧ n = 0) := by
        intro ⟨hx, h0, hn⟩
        have h := (f_none i (next i n x) w).2 (by simp [h0])
        simp [hf] at h
      simp [hit, source, and_assoc, hh]

private lemma active_target (i : Nat) (up : Bool) : active i (target i up) := by
  cases up <;> simp [active, target]

private lemma active_hit {i : Nat} {up : Bool} {n x : Nat} {w : List Nat}
    (h : hit i up n x w = true) : active i x := by
  cases up <;> simp [hit, source, active] at h ⊢
  · exact Or.inl h.1.1
  · exact Or.inr h.1

private lemma hit_neutral {i : Nat} {up : Bool} {n x : Nat} {w : List Nat}
    (h : ¬ active i x) : hit i up n x w ≠ true :=
  fun hh => h (active_hit hh)

private lemma next_neutral {i n x : Nat} (h : ¬ active i x) : next i n x = n := by
  simp [next, show x ≠ i from fun hx => h (Or.inl hx),
    show x ≠ i + 1 from fun hx => h (Or.inr hx)]

private lemma sig_neutral {i x : Nat} (h : ¬ active i x) (w : List Nat) :
    sig i (x :: w) = sig i w := by
  simp [sig, show x ≠ i from fun hx => h (Or.inl hx),
    show x ≠ i + 1 from fun hx => h (Or.inr hx)]

private lemma move_sig {i j : Nat} (h : apart i j) (up : Bool) (n : Nat) (w : List Nat) :
    sig j (move i up n w) = sig j w := by
  induction w generalizing n with
  | nil => rfl
  | cons x w ih =>
    rw [move]
    split
    · rename_i hh
      rw [sig_neutral (h _ (active_target i up)), sig_neutral (h _ (active_hit hh))]
    · simp only [sig, ih]

private lemma move_comm {i j : Nat} (h : apart i j) (up uq : Bool) (n m : Nat) (w : List Nat) :
    move i up n (move j uq m w) = move j uq m (move i up n w) := by
  induction w generalizing n m with
  | nil => rfl
  | cons x w ih =>
    by_cases hi : hit i up n x w = true
    · have hnx := h x (active_hit hi)
      have hnt := h _ (active_target i up)
      have hi' : hit i up n x (move j uq m w) = true := by
        simpa only [hit, move_sig (apart_symm h)] using hi
      simp only [move, if_pos hi, if_pos hi', if_neg (hit_neutral hnx),
        if_neg (hit_neutral hnt), next_neutral hnx, next_neutral hnt]
    · by_cases hj : hit j uq m x w = true
      · have hnx := apart_symm h x (active_hit hj)
        have hnt := apart_symm h _ (active_target j uq)
        have hj' : hit j uq m x (move i up n w) = true := by
          simpa only [hit, move_sig h] using hj
        simp only [move, if_pos hj, if_pos hj', if_neg (hit_neutral hnx),
          if_neg (hit_neutral hnt), next_neutral hnx, next_neutral hnt]
      · simp only [move, if_neg hi, if_neg hj]
        have hi' : ¬ hit i up n x (move j uq (next j m x) w) = true := by
          simpa only [hit, move_sig (apart_symm h)] using hi
        have hj' : ¬ hit j uq m x (move i up (next i n x) w) = true := by
          simpa only [hit, move_sig h] using hj
        simp only [if_neg hi', if_neg hj', ih]

private lemma iter_getD (op : List Nat → Option (List Nat)) (k : Nat) (w : List Nat) :
    iterOpt op k w = (fun u => (op u).getD u)^[k] w := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    rw [iterOpt, Function.iterate_succ_apply]
    cases h : op w with
    | none =>
      have hstay : ∀ l, (fun u => (op u).getD u)^[l] w = w := by
        intro l
        induction l with
        | zero => rfl
        | succ l hl => simpa [Function.iterate_succ_apply, h] using hl
      simpa [h] using (hstay k).symm
    | some v => simpa [h] using ih v

private lemma iter_move (i : Nat) (up : Bool) (k : Nat) (w : List Nat) :
    iterOpt (if up then crystalE i else crystalF i) k w = (move i up 0)^[k] w := by
  cases up
  · simp only [Bool.false_eq_true, if_false, iter_getD, crystalF, ← move_f]
  · simp only [if_true, iter_getD, ← move_e i 0]

private lemma iter_move_sig {i j : Nat} (h : apart i j) (up : Bool) (k : Nat) (w : List Nat) :
    sig j ((move i up 0)^[k] w) = sig j w := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, move_sig h]

private lemma reflect_move (i : Nat) (w : List Nat) :
    reflectWord i w = (move i (decide ((sig i w).1 ≤ (sig i w).2)) 0)^[
      ((sig i w).2 - (sig i w).1) + ((sig i w).1 - (sig i w).2)] w := by
  by_cases h : (sig i w).1 ≤ (sig i w).2
  · simpa [reflectWord, h, Nat.sub_eq_zero_of_le h] using
      iter_move i true ((sig i w).2 - (sig i w).1) w
  · have h' : (sig i w).2 ≤ (sig i w).1 := by omega
    simpa [reflectWord, h, Nat.sub_eq_zero_of_le h'] using
      iter_move i false ((sig i w).1 - (sig i w).2) w

private lemma reflect_sig {i j : Nat} (h : apart i j) (w : List Nat) :
    sig j (reflectWord i w) = sig j w := by
  rw [reflect_move, iter_move_sig h]

private lemma far_comm (i j : Nat) (hij : i + 1 < j) (w : List Nat) :
    reflectWord i (reflectWord j w) = reflectWord j (reflectWord i w) := by
  have h : apart i j := by
    intro x hxi hxj
    rcases hxi with hi | hi <;> rcases hxj with hj | hj <;> omega
  rw [reflect_move i (reflectWord j w), reflect_move j (reflectWord i w),
    reflect_sig (apart_symm h), reflect_sig h, reflect_move j w, reflect_move i w]
  exact ((show Function.Commute (move i _ 0) (move j _ 0) from
    move_comm h _ _ 0 0).iterate_iterate _ _) w

private lemma iter_succ_end (op : List Nat → Option (List Nat)) (k : Nat) (w : List Nat) :
    iterOpt op (k + 1) w = (op (iterOpt op k w)).getD (iterOpt op k w) := by
  simpa only [iter_getD] using
    Function.iterate_succ_apply' (f := fun u => (op u).getD u) k w

private lemma f_zero (i : Nat) (w : List Nat) :
    crystalF i w = none ↔ (sig i w).1 = 0 := by
  simp [crystalF, f_none]

private lemma walk (op inv : List Nat → Option (List Nat)) (a b : List Nat → Nat)
    (hnone : ∀ w, op w = none ↔ b w = 0)
    (hstep : ∀ w v, op w = some v → a v = a w + 1 ∧ b v + 1 = b w ∧ inv v = some w)
    (k : Nat) (w : List Nat) (hk : k ≤ b w) :
    a (iterOpt op k w) = a w + k ∧ b (iterOpt op k w) + k = b w ∧
      iterOpt inv k (iterOpt op k w) = w := by
  induction k generalizing w with
  | zero => simp [iterOpt]
  | succ k ih =>
    cases h : op w with
    | none => have hz := (hnone w).1 h; omega
    | some v =>
      obtain ⟨ha, hb, hi⟩ := hstep w v h
      obtain ⟨h1, h2, h3⟩ := ih v (by omega)
      rw [show iterOpt op (k + 1) w = iterOpt op k v by simp only [iterOpt, h]]
      refine ⟨by omega, by omega, ?_⟩
      rw [iter_succ_end, h3, hi]
      rfl

private lemma word_invol (i : Nat) (w : List Nat) :
    reflectWord i (reflectWord i w) = w := by
  by_cases h : (sig i w).1 ≤ (sig i w).2
  · obtain ⟨ha, hb, hi⟩ := walk (crystalE i) (crystalF i)
      (fun u => (sig i u).1) (fun u => (sig i u).2) (e_none i)
      (fun u v he => e_laws i 0 u v (Nat.zero_le _) he)
      ((sig i w).2 - (sig i w).1) w (by omega)
    simp only [reflectWord, if_pos h]
    rw [ha]
    by_cases hEq : (sig i w).1 = (sig i w).2
    · simp [hEq, iterOpt]
    · have hnot : ¬ (sig i w).1 + ((sig i w).2 - (sig i w).1) ≤
          (sig i (iterOpt (crystalE i) ((sig i w).2 - (sig i w).1) w)).2 := by omega
      rw [if_neg hnot]
      have hk : (sig i w).1 + ((sig i w).2 - (sig i w).1) -
          (sig i (iterOpt (crystalE i) ((sig i w).2 - (sig i w).1) w)).2 =
          (sig i w).2 - (sig i w).1 := by omega
      rw [hk]
      exact hi
  · obtain ⟨hb, ha, hi⟩ := walk (crystalF i) (crystalE i)
      (fun u => (sig i u).2) (fun u => (sig i u).1) (f_zero i)
      (fun u v hf => let hh := f_laws i 0 u v hf; ⟨hh.2.1, hh.1, hh.2.2⟩)
      ((sig i w).1 - (sig i w).2) w (by omega)
    simp only [reflectWord, if_neg h]
    have hle : (sig i (iterOpt (crystalF i) ((sig i w).1 - (sig i w).2) w)).1 ≤
        (sig i (iterOpt (crystalF i) ((sig i w).1 - (sig i w).2) w)).2 := by omega
    rw [if_pos hle]
    have hk : (sig i (iterOpt (crystalF i) ((sig i w).1 - (sig i w).2) w)).2 -
        (sig i (iterOpt (crystalF i) ((sig i w).1 - (sig i w).2) w)).1 =
        (sig i w).1 - (sig i w).2 := by omega
    rw [hk]
    exact hi

private lemma e_edit (i : Nat) (w v : List Nat) (h : crystalE i w = some v) :
    ∃ l r, w = l ++ (i + 1) :: r ∧ v = l ++ i :: r := by
  induction w generalizing v with
  | nil => simp [crystalE] at h
  | cons x w ih =>
    rw [e_cons] at h
    split at h
    · rename_i hh
      obtain ⟨rfl, _⟩ := hh
      exact ⟨[], w, rfl, (Option.some.inj h).symm⟩
    · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨l, r, h1, h2⟩ := ih u hu
      exact ⟨x :: l, r, congrArg (x :: ·) h1, congrArg (x :: ·) h2⟩

private lemma count_append (k : Nat) (l r : List Nat) :
    countLetter k (l ++ r) = countLetter k l + countLetter k r := by
  induction l with
  | nil => simp [countLetter]
  | cons x l ih => simp [countLetter, ih, Nat.add_assoc]

private lemma e_count (i k : Nat) (w v : List Nat) (h : crystalE i w = some v) :
    countLetter k v + (if i + 1 = k then 1 else 0) =
      countLetter k w + (if i = k then 1 else 0) := by
  obtain ⟨l, r, hw, hv⟩ := e_edit i w v h
  rw [hw, hv]
  simp [count_append, countLetter] <;> omega

private lemma stat_iter (op : List Nat → Option (List Nat)) (b s : List Nat → Nat) (p q : Nat)
    (hnone : ∀ w, op w = none ↔ b w = 0)
    (hb : ∀ w v, op w = some v → b v + 1 = b w)
    (hs : ∀ w v, op w = some v → s v + p = s w + q)
    (k : Nat) (w : List Nat) (hk : k ≤ b w) :
    s (iterOpt op k w) + k * p = s w + k * q := by
  induction k generalizing w with
  | zero => simp [iterOpt]
  | succ k ih =>
    cases h : op w with
    | none => have hz := (hnone w).1 h; omega
    | some v =>
      have h1 := hb w v h
      have h2 := hs w v h
      have h3 := ih v (by omega)
      simp only [iterOpt, h, Nat.succ_mul]
      omega

private lemma count_balance (i : Nat) (w : List Nat) :
    countLetter i w + (sig i w).2 = countLetter (i + 1) w + (sig i w).1 := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    by_cases hx : x = i
    · simp [sig, countLetter, hx] <;> omega
    · by_cases hy : x = i + 1
      · by_cases h0 : (sig i w).1 = 0 <;> simp [sig, countLetter, hy, h0] <;> omega
      · simpa [sig, countLetter, hx, hy] using ih

private lemma word_weight (i k : Nat) (w : List Nat) :
    countLetter k (reflectWord i w) = countLetter (swapAdj i k) w := by
  have hb := count_balance i w
  simp only [reflectWord, swapAdj]
  by_cases h : (sig i w).1 ≤ (sig i w).2
  · simp only [if_pos h]
    have hc := stat_iter (crystalE i) (fun u => (sig i u).2) (countLetter k)
      (if i + 1 = k then 1 else 0) (if i = k then 1 else 0)
      (e_none i) (fun u v he => (e_laws i 0 u v (Nat.zero_le _) he).2.1)
      (e_count i k) ((sig i w).2 - (sig i w).1) w (by omega)
    by_cases h0 : k = i
    · subst k
      simp at hc ⊢
      omega
    · by_cases h1 : k = i + 1
      · subst k
        simp at hc ⊢
        omega
      · simpa [h0, h1, Ne.symm h0, Ne.symm h1] using hc
  · simp only [if_neg h]
    have hc := stat_iter (crystalF i) (fun u => (sig i u).1) (countLetter k)
      (if i = k then 1 else 0) (if i + 1 = k then 1 else 0)
      (f_zero i) (fun u v hf => (f_laws i 0 u v hf).1)
      (fun u v hf => (e_count i k v u (f_laws i 0 u v hf).2.2).symm)
      ((sig i w).1 - (sig i w).2) w (by omega)
    by_cases h0 : k = i
    · subst k
      simp at hc ⊢
      omega
    · by_cases h1 : k = i + 1
      · subst k
        simp at hc ⊢
        omega
      · simpa [h0, h1, Ne.symm h0, Ne.symm h1] using hc

private lemma move_length (i : Nat) (up : Bool) (n : Nat) (w : List Nat) :
    (move i up n w).length = w.length := by
  induction w generalizing n with
  | nil => rfl
  | cons x w ih => rw [move]; split <;> simp [ih]

private lemma word_length (i : Nat) (w : List Nat) :
    (reflectWord i w).length = w.length := by
  rw [reflect_move]
  generalize decide ((sig i w).1 ≤ (sig i w).2) = up
  generalize ((sig i w).2 - (sig i w).1) + ((sig i w).1 - (sig i w).2) = n
  induction n generalizing w with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ih, move_length]

private lemma cut_shape (sh w : List Nat) (h : w.length = sh.sum) :
    (splitByShape sh w).map List.length = sh := by
  induction sh generalizing w with
  | nil => rfl
  | cons n sh ih =>
    simp only [List.sum_cons] at h
    simp only [splitByShape, List.map_cons, List.length_take, List.cons.injEq]
    exact ⟨by omega, ih _ (by simp only [List.length_drop]; omega)⟩

private lemma cut_flatten (sh w : List Nat) (h : w.length = sh.sum) :
    (splitByShape sh w).flatten = w := by
  induction sh generalizing w with
  | nil =>
    have hw : w = [] := by simpa using h
    subst w
    rfl
  | cons n sh ih =>
    simp only [List.sum_cons] at h
    simp only [splitByShape, List.flatten_cons]
    rw [ih _ (by simp only [List.length_drop]; omega), List.take_append_drop]

private lemma cut_self (T : List (List Nat)) :
    splitByShape (T.map List.length) T.flatten = T := by
  induction T with
  | nil => rfl
  | cons r rs ih => simp [splitByShape, ih]

private lemma reading_length (T : List (List Nat)) :
    (readingWord T).length = (shapeT T).reverse.sum := by
  simp [readingWord, shapeT, List.length_flatten, List.map_reverse]

private lemma tableau_shape (i : Nat) (T : List (List Nat)) :
    shapeT (reflectSSYT i T) = shapeT T := by
  unfold reflectSSYT
  change ((splitByShape (shapeT T).reverse (reflectWord i (readingWord T))).reverse).map
    List.length = shapeT T
  rw [List.map_reverse, cut_shape _ _ ((word_length i _).trans (reading_length T)),
    List.reverse_reverse]

private lemma tableau_read (i : Nat) (T : List (List Nat)) :
    readingWord (reflectSSYT i T) = reflectWord i (readingWord T) := by
  simp only [readingWord, reflectSSYT, List.reverse_reverse]
  exact cut_flatten _ _ ((word_length i _).trans (reading_length T))

private lemma tableau_invol (i : Nat) (T : List (List Nat)) :
    reflectSSYT i (reflectSSYT i T) = T := by
  change (splitByShape (shapeT (reflectSSYT i T)).reverse
    (reflectWord i (readingWord (reflectSSYT i T)))).reverse = T
  rw [tableau_shape, tableau_read, word_invol]
  simp only [shapeT, readingWord, ← List.map_reverse, cut_self, List.reverse_reverse]

private lemma tableau_far (i j : Nat) (h : i + 1 < j) (T : List (List Nat)) :
    reflectSSYT i (reflectSSYT j T) = reflectSSYT j (reflectSSYT i T) := by
  change (splitByShape (shapeT (reflectSSYT j T)).reverse
    (reflectWord i (readingWord (reflectSSYT j T)))).reverse =
    (splitByShape (shapeT (reflectSSYT i T)).reverse
    (reflectWord j (readingWord (reflectSSYT i T)))).reverse
  rw [tableau_shape, tableau_shape, tableau_read, tableau_read, far_comm i j h]

private lemma all_mem_of_check {α : Type} (p : α → Prop) [DecidablePred p]
    (l : List α) (h : l.all (fun a => decide (p a)) = true) :
    ∀ a ∈ l, p a := by
  simpa only [List.all_eq_true, decide_eq_true_eq] using h

private def word_braid (w : List Nat) : Prop :=
  reflectWord 1 (reflectWord 2 (reflectWord 1 w)) =
    reflectWord 2 (reflectWord 1 (reflectWord 2 w))

private instance (w : List Nat) : Decidable (word_braid w) := by
  unfold word_braid
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma small_words (n : Nat) (hn : n ≤ 5) : ∀ w ∈ words123 n, word_braid w := by
  have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact all_mem_of_check word_braid _ (by decide)

private def tableau_check (T : List (List Nat)) : Prop :=
  isSSYT (reflectSSYT 1 T) = true ∧
  isSSYT (reflectSSYT 2 T) = true ∧
  shapeT (reflectSSYT 1 T) = shapeT T ∧
  shapeT (reflectSSYT 2 T) = shapeT T ∧
  reflectSSYT 1 (reflectSSYT 2 (reflectSSYT 1 T)) =
    reflectSSYT 2 (reflectSSYT 1 (reflectSSYT 2 T))

private instance (T : List (List Nat)) : Decidable (tableau_check T) := by
  unfold tableau_check
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma small_tableaux : ∀ T ∈ allSmallSSYTs123, tableau_check T :=
  all_mem_of_check tableau_check _ (by decide)

end OMA.Mo221176Helpers

open OMA.S_mo_221176 OMA.Mo221176Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_221176.main := by
  refine ⟨?_, ?_, word_invol, ?_, word_weight, small_words, small_tableaux, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i w v he
    exact e_laws i 0 w v (Nat.zero_le _) he
  · intro i w v hf
    exact f_laws i 0 w v hf
  · intro i j w h
    exact far_comm i j h w
  · intro j pq
    exact ⟨rfl, rfl, fun _ => rfl⟩
  · intros
    rfl
  · intro j pq
    exact Prod.ext rfl (tableau_invol j pq.2)
  · intro j k pq h
    exact Prod.ext rfl (tableau_far j k h pq.2)
  · decide
  · decide
