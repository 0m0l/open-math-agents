import OMAReductions.R_wp_bipartite_graph_R1_H3_R1

namespace OMA.Bipartite6x6

open OMA.S_wp_bipartite_graph

private def rankKey (r : Fin 6 → Fin 3 → Fin 5) (i : Fin 3) (b : Fin 6) : ℕ :=
  ((r b i).val * 13 + (12 - ((r b 0).val + (r b 1).val + (r b 2).val))) * 6 +
    (if i = 0 then b.val else 5 - b.val)

private lemma rankKey_injective (r : Fin 6 → Fin 3 → Fin 5) (i : Fin 3) :
    Function.Injective (rankKey r i) := by
  intro a b h
  unfold rankKey at h
  have ha : a.val < 6 := a.isLt
  have hb : b.val < 6 := b.isLt
  by_cases hi : i = 0 <;> simp only [hi, ↓reduceIte] at h <;> exact Fin.ext (by omega)

private lemma rank_le_of_rankKey_lt (r : Fin 6 → Fin 3 → Fin 5) (i : Fin 3) {x y : Fin 6}
    (hxy : rankKey r i x < rankKey r i y) : (r x i).val ≤ (r y i).val := by
  unfold rankKey at hxy
  have hx := x.isLt; have hy := y.isLt
  have hsx : 12 - ((r x 0).val + (r x 1).val + (r x 2).val) ≤ 12 := Nat.sub_le _ _
  have hsy : 12 - ((r y 0).val + (r y 1).val + (r y 2).val) ≤ 12 := Nat.sub_le _ _
  by_cases hi : i = 0
  · subst hi; simp only [↓reduceIte] at hxy; omega
  · simp only [hi, ↓reduceIte] at hxy; omega

private lemma not_all_rankKey_lt (r : Fin 6 → Fin 3 → Fin 5)
    (hno : ∀ b c : Fin 6, b ≠ c → ∃ i : Fin 3, r c i ≤ r b i)
    {b c : Fin 6} (hbc : b ≠ c) :
    ¬ (rankKey r 0 b < rankKey r 0 c ∧
       rankKey r 1 b < rankKey r 1 c ∧
       rankKey r 2 b < rankKey r 2 c) := by
  rintro ⟨h0, h1, h2⟩
  have hle0 := rank_le_of_rankKey_lt r 0 h0
  have hle1 := rank_le_of_rankKey_lt r 1 h1
  have hle2 := rank_le_of_rankKey_lt r 2 h2
  unfold rankKey at h0 h1 h2
  simp only [↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide] at h0 h1 h2
  have hb0 := (r b 0).isLt; have hb1 := (r b 1).isLt; have hb2 := (r b 2).isLt
  have hc0 := (r c 0).isLt; have hc1 := (r c 1).isLt; have hc2 := (r c 2).isLt
  have hbv := b.isLt; have hcv := c.isLt
  have hne_val : b.val ≠ c.val := fun h => hbc (Fin.ext h)
  obtain ⟨i, hi⟩ := hno b c hbc
  fin_cases i
  · have : (r c 0).val ≤ (r b 0).val := hi; omega
  · have : (r c 1).val ≤ (r b 1).val := hi; omega
  · have : (r c 2).val ≤ (r b 2).val := hi; omega

private lemma filter_pair_of_pairwise {α : Type*} [DecidableEq α] {l : List α} {f : α → ℕ}
    (hnd : l.Nodup) (hpw : l.Pairwise (fun x y => f x ≤ f y))
    (hinj : Function.Injective f) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    l.filter (fun x => decide (x = a ∨ x = b)) = if f a < f b then [a, b] else [b, a] := by
  have hsub : ∀ x ∈ l.filter (fun x => decide (x = a ∨ x = b)), x = a ∨ x = b := by
    intro x hx
    exact (by simpa [List.mem_filter] using hx : x ∈ l ∧ (x = a ∨ x = b)).2
  have hnd' : (l.filter (fun x => decide (x = a ∨ x = b))).Nodup := hnd.filter _
  have hpw' : (l.filter (fun x => decide (x = a ∨ x = b))).Pairwise (fun x y => f x ≤ f y) :=
    hpw.filter _
  have ha' : a ∈ l.filter (fun x => decide (x = a ∨ x = b)) := by
    simp [List.mem_filter, ha]
  have hb' : b ∈ l.filter (fun x => decide (x = a ∨ x = b)) := by
    simp [List.mem_filter, hb]
  match h : l.filter (fun x => decide (x = a ∨ x = b)) with
  | [] => rw [h] at ha'; simp at ha'
  | [x] =>
    rw [h] at ha' hb'
    simp at ha' hb'
    exact absurd (ha'.trans hb'.symm) hab
  | [x, y] =>
    rw [h] at ha' hb' hnd' hpw'
    have hfx : f x ≤ f y := by simpa using hpw'
    have hne_f : f a ≠ f b := fun he => hab (hinj he)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha' hb'
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · exact absurd rfl hab
    · have hlt : f a < f b := lt_of_le_of_ne hfx hne_f
      simp [hlt]
    · have hlt : ¬ f a < f b := by omega
      simp [hlt]
    · exact absurd rfl hab
  | x :: y :: z :: rest =>
    rw [h] at hnd'
    have hx := hsub x (by rw [h]; simp)
    have hy := hsub y (by rw [h]; simp)
    have hz := hsub z (by rw [h]; simp)
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd'
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> simp_all

private def blockOrder (r : Fin 6 → Fin 3 → Fin 5) (i : Fin 3) : List (Fin 6) :=
  (List.finRange 6).mergeSort (fun a b => decide (rankKey r i a ≤ rankKey r i b))

private lemma blockOrder_perm (r : Fin 6 → Fin 3 → Fin 5) (i : Fin 3) :
    (blockOrder r i).Perm (List.finRange 6) :=
  List.mergeSort_perm _ _

private lemma blockOrder_nodup (r : Fin 6 → Fin 3 → Fin 5) (i : Fin 3) :
    (blockOrder r i).Nodup :=
  (blockOrder_perm r i).nodup_iff.mpr (List.nodup_finRange 6)

private lemma mem_blockOrder (r : Fin 6 → Fin 3 → Fin 5) (i : Fin 3) (b : Fin 6) :
    b ∈ blockOrder r i :=
  (blockOrder_perm r i).mem_iff.mpr (List.mem_finRange b)

private lemma blockOrder_count (r : Fin 6 → Fin 3 → Fin 5) (i : Fin 3) (b : Fin 6) :
    (blockOrder r i).count b = 1 :=
  List.count_eq_one_of_mem (blockOrder_nodup r i) (mem_blockOrder r i b)

private lemma blockOrder_pairwise (r : Fin 6 → Fin 3 → Fin 5) (i : Fin 3) :
    (blockOrder r i).Pairwise (fun a b => rankKey r i a ≤ rankKey r i b) := by
  have h := List.pairwise_mergeSort (le := fun a b => decide (rankKey r i a ≤ rankKey r i b))
    (fun a b c hab hbc => by
      simp only [decide_eq_true_eq] at hab hbc ⊢
      exact le_trans hab hbc)
    (fun a b => by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact le_total _ _)
    (List.finRange 6)
  exact h.imp (fun hab => of_decide_eq_true hab)

private def gap (r : Fin 6 → Fin 3 → Fin 5) (i : Fin 3) (q : Fin 5) : List (Fin 6 ⊕ Fin 6) :=
  ((blockOrder r i).filter fun b => decide (r b i = q)).map Sum.inr

private def block (e : Fin 3 × Bool ≃ Fin 6) (r : Fin 6 → Fin 3 → Fin 5) (i : Fin 3) :
    List (Fin 6 ⊕ Fin 6) :=
  gap r i 0 ++ [Sum.inl (e (i, false))] ++
  gap r i 1 ++ [Sum.inl (e (i, true))] ++
  gap r i 2 ++ [Sum.inl (e (i, false))] ++
  gap r i 3 ++ [Sum.inl (e (i, true))] ++
  gap r i 4

private def sep (e : Fin 3 × Bool ≃ Fin 6) (j : Fin 3) : List (Fin 6 ⊕ Fin 6) :=
  [Sum.inl (e (j, true)), Sum.inl (e (j, false))]

def cyclicWord (e : Fin 3 × Bool ≃ Fin 6) (r : Fin 6 → Fin 3 → Fin 5) :
    List (Fin 6 ⊕ Fin 6) :=
  block e r 0 ++ sep e 2 ++
  block e r 1 ++ sep e 0 ++
  block e r 2 ++ sep e 1

private lemma count_eq_countP_eq (l : List (Fin 6 ⊕ Fin 6)) (v : Fin 6 ⊕ Fin 6) :
    @List.count (Fin 6 ⊕ Fin 6) instBEqOfDecidableEq v l = l.countP (fun x => decide (x = v)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.count_cons, List.countP_cons, beq_iff_eq, decide_eq_true_eq,
      eq_comm (a := x) (b := v), ih]

private lemma countP_gap_inl (r : Fin 6 → Fin 3 → Fin 5) (i : Fin 3) (q : Fin 5) (a : Fin 6) :
    (gap r i q).countP (fun x => decide (x = Sum.inl a)) = 0 := by
  simp [gap, List.countP_map]

private lemma countP_gap_inr (r : Fin 6 → Fin 3 → Fin 5) (i : Fin 3) (q : Fin 5) (b : Fin 6) :
    (gap r i q).countP (fun x => decide (x = Sum.inr b)) = if r b i = q then 1 else 0 := by
  rw [gap, List.countP_map]
  have h1 : ((fun x : Fin 6 ⊕ Fin 6 => decide (x = Sum.inr b)) ∘ Sum.inr) =
      (fun x : Fin 6 => decide (x = b)) := by
    funext x; simp
  rw [h1, List.countP_filter]
  have h2 : (blockOrder r i).countP (fun x => decide (r x i = q) && decide (x = b)) =
      if r b i = q then (blockOrder r i).count b else 0 := by
    by_cases hq : r b i = q
    · rw [if_pos hq, List.count_eq_countP]
      refine List.countP_congr fun x _ => ?_
      by_cases hx : x = b
      · subst hx; simp [hq]
      · simp [hx]
    · rw [if_neg hq, List.countP_eq_zero]
      intro x _
      by_cases hx : x = b
      · subst hx; simp [hq]
      · simp [hx]
  simpa only [Bool.and_comm, blockOrder_count] using h2

private lemma countP_block_inr (e : Fin 3 × Bool ≃ Fin 6) (r : Fin 6 → Fin 3 → Fin 5)
    (i : Fin 3) (b : Fin 6) :
    (block e r i).countP (fun x => decide (x = Sum.inr b)) = 1 := by
  simp only [block, List.countP_append, List.countP_cons, List.countP_nil,
    countP_gap_inr, reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
  generalize hq : r b i = q
  fin_cases q <;> decide

private lemma countP_block_inl (e : Fin 3 × Bool ≃ Fin 6) (r : Fin 6 → Fin 3 → Fin 5)
    (i j : Fin 3) (s : Bool) :
    (block e r i).countP (fun x => decide (x = Sum.inl (e (j, s)))) = if i = j then 2 else 0 := by
  simp only [block, List.countP_append, List.countP_cons, List.countP_nil,
    countP_gap_inl, Sum.inl.injEq, e.injective.eq_iff, Prod.mk.injEq, add_zero, zero_add]
  fin_cases i <;> fin_cases j <;> cases s <;> decide

private lemma countP_sep_inr (e : Fin 3 × Bool ≃ Fin 6) (j : Fin 3) (b : Fin 6) :
    (sep e j).countP (fun x => decide (x = Sum.inr b)) = 0 := by
  simp [sep]

private lemma countP_sep_inl (e : Fin 3 × Bool ≃ Fin 6) (j k : Fin 3) (s : Bool) :
    (sep e j).countP (fun x => decide (x = Sum.inl (e (k, s)))) = if j = k then 1 else 0 := by
  simp only [sep, List.countP_cons, List.countP_nil,
    Sum.inl.injEq, e.injective.eq_iff, Prod.mk.injEq]
  fin_cases j <;> fin_cases k <;> cases s <;> decide

private lemma cyclicWord_count (e : Fin 3 × Bool ≃ Fin 6) (r : Fin 6 → Fin 3 → Fin 5)
    (v : Fin 6 ⊕ Fin 6) :
    @List.count (Fin 6 ⊕ Fin 6) instBEqOfDecidableEq v (cyclicWord e r) = 3 := by
  rw [count_eq_countP_eq]
  cases v with
  | inl a =>
    obtain ⟨⟨k, s⟩, rfl⟩ := e.surjective a
    simp only [cyclicWord, List.countP_append, countP_block_inl, countP_sep_inl]
    fin_cases k <;> decide
  | inr b =>
    simp only [cyclicWord, List.countP_append, countP_block_inr, countP_sep_inr]

private lemma filter_gap_inl_inl (r : Fin 6 → Fin 3 → Fin 5) (i : Fin 3) (q : Fin 5)
    (a₁ a₂ : Fin 6) :
    (gap r i q).filter (fun x => decide (x = Sum.inl a₁ ∨ x = Sum.inl a₂)) = [] := by
  simp [gap, List.filter_map]

private def inlSkeleton : List (Fin 3 × Bool) :=
  [(0, false), (0, true), (0, false), (0, true), (2, true), (2, false),
   (1, false), (1, true), (1, false), (1, true), (0, true), (0, false),
   (2, false), (2, true), (2, false), (2, true), (1, true), (1, false)]

private lemma inlSkeleton_no_alt :
    ∀ p₁ p₂ : Fin 3 × Bool, p₁ ≠ p₂ →
      ¬ List.IsChain (· ≠ ·) (inlSkeleton.filter (fun x => decide (x = p₁ ∨ x = p₂))) := by
  decide

private lemma not_alternate_inl_inl (e : Fin 3 × Bool ≃ Fin 6) (r : Fin 6 → Fin 3 → Fin 5)
    (a₁ a₂ : Fin 6) (hne : a₁ ≠ a₂) :
    ¬ Alternate (cyclicWord e r) (Sum.inl a₁) (Sum.inl a₂) := by
  obtain ⟨p₁, rfl⟩ := e.surjective a₁
  obtain ⟨p₂, rfl⟩ := e.surjective a₂
  have hp : p₁ ≠ p₂ := fun h => hne (congrArg e h)
  have hfilt :
      (cyclicWord e r).filter (fun x => decide (x = Sum.inl (e p₁) ∨ x = Sum.inl (e p₂))) =
      (inlSkeleton.filter (fun x => decide (x = p₁ ∨ x = p₂))).map (fun p => Sum.inl (e p)) := by
    have hw :
        (cyclicWord e r).filter (fun x => decide (x = Sum.inl (e p₁) ∨ x = Sum.inl (e p₂))) =
        (inlSkeleton.map (fun p => Sum.inl (e p))).filter
          (fun x => decide (x = Sum.inl (e p₁) ∨ x = Sum.inl (e p₂))) := by
      simp only [cyclicWord, block, sep, inlSkeleton, List.filter_append, filter_gap_inl_inl,
        List.nil_append, List.append_nil, List.map_cons, List.map_nil]
      simp only [← List.filter_append, List.cons_append, List.nil_append]
    rw [hw, List.filter_map]
    congr 1
    refine List.filter_congr fun x _ => ?_
    simp [e.injective.eq_iff]
  unfold Alternate
  rw [hfilt, List.isChain_map]
  intro hc
  apply inlSkeleton_no_alt p₁ p₂ hp
  exact hc.imp (fun {x y} hxy => fun h => hxy (congrArg (fun p => Sum.inl (e p)) h))

private lemma filter_gap_inl_inr (r : Fin 6 → Fin 3 → Fin 5) (i : Fin 3) (q : Fin 5)
    (a b : Fin 6) :
    (gap r i q).filter (fun x => decide (x = Sum.inl a ∨ x = Sum.inr b)) =
      if r b i = q then [Sum.inr b] else [] := by
  rw [gap, List.filter_map]
  have hpred : ((fun x : Fin 6 ⊕ Fin 6 => decide (x = Sum.inl a ∨ x = Sum.inr b)) ∘ Sum.inr) =
      (fun x : Fin 6 => decide (x = b)) := by
    funext x; simp
  rw [hpred, List.filter_filter]
  have hmem := mem_blockOrder r i b
  by_cases hq : r b i = q
  · rw [if_pos hq]
    have hfilt : (blockOrder r i).filter (fun x => (decide (x = b) && decide (r x i = q))) = [b] := by
      have h1 : (blockOrder r i).filter (fun x => (decide (x = b) && decide (r x i = q))) =
          (blockOrder r i).filter (fun x => decide (x = b)) := by
        refine List.filter_congr fun x _ => ?_
        by_cases hx : x = b
        · subst hx; simp [hq]
        · simp [hx]
      rw [h1]
      have hcnt : ((blockOrder r i).filter (fun x => decide (x = b))).length = 1 := by
        have hc := blockOrder_count r i b
        rw [List.count_eq_countP, List.countP_eq_length_filter] at hc
        have hf : (fun x : Fin 6 => x == b) = (fun x : Fin 6 => decide (x = b)) := by
          funext x
          by_cases hxb : x = b <;> simp [hxb]
        simpa [hf] using hc
      have hmem' : b ∈ (blockOrder r i).filter (fun x => decide (x = b)) := by
        simp [List.mem_filter, hmem]
      match hl : (blockOrder r i).filter (fun x => decide (x = b)) with
      | [] => rw [hl] at hcnt; simp at hcnt
      | [x] =>
        rw [hl] at hmem'
        simp at hmem'
        rw [hmem']
      | _ :: _ :: _ => rw [hl] at hcnt; simp at hcnt
    rw [hfilt]; rfl
  · rw [if_neg hq]
    have hempty : (blockOrder r i).filter (fun x => (decide (x = b) && decide (r x i = q))) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x _
      by_cases hx : x = b
      · subst hx; simp [hq]
      · simp [hx]
    rw [hempty]; rfl

private def mixWord (i : Fin 3) (s : Bool) (q : Fin 5) : List Bool :=
  let b0 : List Bool :=
    (if i = 0 then
      (if q = 0 then [false] else []) ++ (if s = false then [true] else []) ++
      (if q = 1 then [false] else []) ++ (if s = true then [true] else []) ++
      (if q = 2 then [false] else []) ++ (if s = false then [true] else []) ++
      (if q = 3 then [false] else []) ++ (if s = true then [true] else []) ++
      (if q = 4 then [false] else [])
    else [false])
  let s2 : List Bool := if i = 2 then [true] else []
  let b1 : List Bool :=
    (if i = 1 then
      (if q = 0 then [false] else []) ++ (if s = false then [true] else []) ++
      (if q = 1 then [false] else []) ++ (if s = true then [true] else []) ++
      (if q = 2 then [false] else []) ++ (if s = false then [true] else []) ++
      (if q = 3 then [false] else []) ++ (if s = true then [true] else []) ++
      (if q = 4 then [false] else [])
    else [false])
  let s0 : List Bool := if i = 0 then [true] else []
  let b2 : List Bool :=
    (if i = 2 then
      (if q = 0 then [false] else []) ++ (if s = false then [true] else []) ++
      (if q = 1 then [false] else []) ++ (if s = true then [true] else []) ++
      (if q = 2 then [false] else []) ++ (if s = false then [true] else []) ++
      (if q = 3 then [false] else []) ++ (if s = true then [true] else []) ++
      (if q = 4 then [false] else [])
    else [false])
  let s1 : List Bool := if i = 1 then [true] else []
  b0 ++ s2 ++ b1 ++ s0 ++ b2 ++ s1

private lemma mixWord_alt_iff :
    ∀ (i : Fin 3) (s : Bool) (q : Fin 5),
      List.IsChain (· ≠ ·) (mixWord i s q) ↔
        (if s = false then q = 1 ∨ q = 2 else q = 2 ∨ q = 3) := by
  decide

private lemma filter_block_inl_inr (e : Fin 3 × Bool ≃ Fin 6) (r : Fin 6 → Fin 3 → Fin 5)
    (j i : Fin 3) (s : Bool) (b : Fin 6) :
    (block e r j).filter (fun x => decide (x = Sum.inl (e (i, s)) ∨ x = Sum.inr b)) =
      if j = i then
        (if r b i = 0 then [Sum.inr b] else []) ++ (if s = false then [Sum.inl (e (i, s))] else []) ++
        (if r b i = 1 then [Sum.inr b] else []) ++ (if s = true then [Sum.inl (e (i, s))] else []) ++
        (if r b i = 2 then [Sum.inr b] else []) ++ (if s = false then [Sum.inl (e (i, s))] else []) ++
        (if r b i = 3 then [Sum.inr b] else []) ++ (if s = true then [Sum.inl (e (i, s))] else []) ++
        (if r b i = 4 then [Sum.inr b] else [])
      else [Sum.inr b] := by
  simp only [block, List.filter_append, filter_gap_inl_inr, List.filter_cons, List.filter_nil,
    Sum.inl.injEq, e.injective.eq_iff, Prod.mk.injEq, reduceCtorEq, or_false]
  by_cases hji : j = i
  · subst hji
    cases s <;> simp
  · rw [if_neg hji]
    simp only [hji, false_and, decide_false, Bool.false_eq_true, ↓reduceIte,
      List.append_nil]
    generalize hq : r b j = q
    fin_cases q <;> simp

private lemma filter_sep_inl_inr (e : Fin 3 × Bool ≃ Fin 6) (j i : Fin 3) (s : Bool) (b : Fin 6) :
    (sep e j).filter (fun x => decide (x = Sum.inl (e (i, s)) ∨ x = Sum.inr b)) =
      if j = i then [Sum.inl (e (i, s))] else [] := by
  simp only [sep, List.filter_cons, List.filter_nil, Sum.inl.injEq, e.injective.eq_iff,
    Prod.mk.injEq, reduceCtorEq, or_false]
  by_cases hji : j = i
  · subst hji; cases s <;> simp
  · simp [hji]

private lemma alternate_inl_inr (e : Fin 3 × Bool ≃ Fin 6) (r : Fin 6 → Fin 3 → Fin 5)
    (i : Fin 3) (s : Bool) (b : Fin 6) :
    Alternate (cyclicWord e r) (Sum.inl (e (i, s))) (Sum.inr b) ↔
      (if s = false then r b i = 1 ∨ r b i = 2 else r b i = 2 ∨ r b i = 3) := by
  let f : Bool → Fin 6 ⊕ Fin 6 := fun t => if t then Sum.inl (e (i, s)) else Sum.inr b
  have hf : Function.Injective f := by
    intro t₁ t₂ ht; cases t₁ <;> cases t₂ <;> simp [f] at ht ⊢
  have hfilt :
      (cyclicWord e r).filter (fun x => decide (x = Sum.inl (e (i, s)) ∨ x = Sum.inr b)) =
      (mixWord i s (r b i)).map f := by
    simp only [cyclicWord, List.filter_append, filter_block_inl_inr, filter_sep_inl_inr,
      mixWord, List.map_append]
    fin_cases i <;> cases s <;> (generalize hq : r b _ = q; fin_cases q <;> simp [f])
  unfold Alternate
  rw [hfilt, List.isChain_map]
  have heq : (fun x y : Bool => f x ≠ f y) = (· ≠ ·) := by
    funext x y; exact propext hf.ne_iff
  rw [heq]
  exact mixWord_alt_iff i s (r b i)

private lemma filter_block_inr_inr (e : Fin 3 × Bool ≃ Fin 6) (r : Fin 6 → Fin 3 → Fin 5)
    (i : Fin 3) (b c : Fin 6) (hbc : b ≠ c) :
    (block e r i).filter (fun x => decide (x = Sum.inr b ∨ x = Sum.inr c)) =
      (if rankKey r i b < rankKey r i c then [b, c] else [c, b]).map Sum.inr := by
  have hgap : ∀ q : Fin 5,
      (gap r i q).filter (fun x => decide (x = Sum.inr b ∨ x = Sum.inr c)) =
      (((blockOrder r i).filter fun x => decide (x = b ∨ x = c)).filter fun x => decide (r x i = q)).map Sum.inr := by
    intro q
    rw [gap, List.filter_map, List.filter_filter, List.filter_filter]
    congr 1
    refine List.filter_congr fun x _ => ?_
    simp [Bool.and_comm]
  have hpair := filter_pair_of_pairwise (blockOrder_nodup r i) (blockOrder_pairwise r i)
    (rankKey_injective r i) (mem_blockOrder r i b) (mem_blockOrder r i c) hbc
  simp only [block, List.filter_append, hgap, List.filter_cons, List.filter_nil,
    reduceCtorEq, or_self, decide_false, Bool.false_eq_true, ↓reduceIte,
    List.append_nil, hpair]
  split_ifs with hlt
  · have hle : (r b i).val ≤ (r c i).val := rank_le_of_rankKey_lt r i hlt
    simp only [List.filter_cons, List.filter_nil]
    generalize hqb : r b i = qb at hle ⊢
    generalize hqc : r c i = qc at hle ⊢
    fin_cases qb <;> fin_cases qc <;> dsimp only at hle ⊢ <;>
      first | (exfalso; omega) | rfl
  · have hgt : rankKey r i c < rankKey r i b :=
      lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h => hbc (rankKey_injective r i h).symm)
    have hle : (r c i).val ≤ (r b i).val := rank_le_of_rankKey_lt r i hgt
    simp only [List.filter_cons, List.filter_nil]
    generalize hqb : r b i = qb at hle ⊢
    generalize hqc : r c i = qc at hle ⊢
    fin_cases qb <;> fin_cases qc <;> dsimp only at hle ⊢ <;>
      first | (exfalso; omega) | rfl

private lemma not_alternate_inr_inr (e : Fin 3 × Bool ≃ Fin 6) (r : Fin 6 → Fin 3 → Fin 5)
    (hno : ∀ b c : Fin 6, b ≠ c → ∃ i : Fin 3, r c i ≤ r b i)
    (b c : Fin 6) (hbc : b ≠ c) :
    ¬ Alternate (cyclicWord e r) (Sum.inr b) (Sum.inr c) := by
  have hfilt :
      (cyclicWord e r).filter (fun x => decide (x = Sum.inr b ∨ x = Sum.inr c)) =
      ((if rankKey r 0 b < rankKey r 0 c then [b, c] else [c, b]) ++
       (if rankKey r 1 b < rankKey r 1 c then [b, c] else [c, b]) ++
       (if rankKey r 2 b < rankKey r 2 c then [b, c] else [c, b])).map Sum.inr := by
    simp only [cyclicWord, List.filter_append, filter_block_inr_inr e r _ b c hbc,
      sep, List.filter_cons, List.filter_nil, reduceCtorEq, or_self, decide_false,
      Bool.false_eq_true, ↓reduceIte, List.append_nil, List.map_append]
  unfold Alternate
  rw [hfilt, List.isChain_map]
  have h1 := not_all_rankKey_lt r hno hbc
  have h2 := not_all_rankKey_lt r hno hbc.symm
  have hne0 : rankKey r 0 b ≠ rankKey r 0 c := fun h => hbc (rankKey_injective r 0 h)
  have hne1 : rankKey r 1 b ≠ rankKey r 1 c := fun h => hbc (rankKey_injective r 1 h)
  have hne2 : rankKey r 2 b ≠ rankKey r 2 c := fun h => hbc (rankKey_injective r 2 h)
  by_cases k0 : rankKey r 0 b < rankKey r 0 c <;>
  by_cases k1 : rankKey r 1 b < rankKey r 1 c <;>
  by_cases k2 : rankKey r 2 b < rankKey r 2 c
  · exact (h1 ⟨k0, k1, k2⟩).elim
  · simp [k0, k1, k2]
  · simp [k0, k1, k2]
  · simp [k0, k1, k2]
  · simp [k0, k1, k2]
  · simp [k0, k1, k2]
  · simp [k0, k1, k2]
  · exact (h2 ⟨by omega, by omega, by omega⟩).elim

theorem represents_of_ranks (M : Fin 6 → Fin 6 → Bool)
    (e : Fin 3 × Bool ≃ Fin 6) (r : Fin 6 → Fin 3 → Fin 5)
    (hM0 : ∀ i b, M (e (i, false)) b = true ↔ (r b i = 1 ∨ r b i = 2))
    (hM1 : ∀ i b, M (e (i, true)) b = true ↔ (r b i = 2 ∨ r b i = 3))
    (hno : ∀ b c : Fin 6, b ≠ c → ∃ i : Fin 3, r c i ≤ r b i) :
    IsRepresentedBy
      (SimpleGraph.fromRel fun x y => ∃ i j, x = Sum.inl i ∧ y = Sum.inr j ∧ M i j = true)
      3 (cyclicWord e r) := by
  refine ⟨cyclicWord_count e r, fun a b hab => ?_⟩
  cases a with
  | inl a₁ =>
    cases b with
    | inl a₂ =>
      have hne : a₁ ≠ a₂ := fun h => hab (congrArg Sum.inl h)
      simp only [SimpleGraph.fromRel_adj, reduceCtorEq, false_and, exists_false, or_self,
        and_false, false_iff]
      exact not_alternate_inl_inl e r a₁ a₂ hne
    | inr b₂ =>
      obtain ⟨⟨i, s⟩, rfl⟩ := e.surjective a₁
      simp only [SimpleGraph.fromRel_adj, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
        false_and, exists_false, or_false, exists_eq_left', exists_and_left]
      rw [alternate_inl_inr]
      cases s
      · simpa using hM0 i b₂
      · simpa using hM1 i b₂
  | inr b₁ =>
    cases b with
    | inl a₂ =>
      obtain ⟨⟨i, s⟩, rfl⟩ := e.surjective a₂
      simp only [SimpleGraph.fromRel_adj, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
        false_and, exists_false, false_or, exists_eq_left', exists_and_left]
      have hcomm : Alternate (cyclicWord e r) (Sum.inr b₁) (Sum.inl (e (i, s))) ↔
          Alternate (cyclicWord e r) (Sum.inl (e (i, s))) (Sum.inr b₁) := by
        unfold Alternate
        have hpred : (fun x : Fin 6 ⊕ Fin 6 => decide (x = Sum.inr b₁ ∨ x = Sum.inl (e (i, s)))) =
            (fun x : Fin 6 ⊕ Fin 6 => decide (x = Sum.inl (e (i, s)) ∨ x = Sum.inr b₁)) := by
          funext x; simp [or_comm]
        rw [hpred]
      rw [hcomm, alternate_inl_inr]
      cases s
      · simpa using hM0 i b₁
      · simpa using hM1 i b₁
    | inr b₂ =>
      have hne : b₁ ≠ b₂ := fun h => hab (congrArg Sum.inr h)
      simp only [SimpleGraph.fromRel_adj, reduceCtorEq, false_and, exists_false, or_self,
        and_false, false_iff]
      exact not_alternate_inr_inr e r hno b₁ b₂ hne


private inductive BT (α : Type)
  | leaf : α → BT α
  | node : BT α → BT α → BT α

private def BT.get {α : Type} : ℕ → ℕ → BT α → α
  | _, _, BT.leaf x => x
  | 0, _, BT.node l _ => l.get 0 0
  | h, i, BT.node l r => if i < h then l.get (h / 2) i else r.get (h / 2) (i - h)

private def row0 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))))))
private def row1 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))))))
private def row2 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))))))
private def row3 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 3640944775309716438908928) (BT.leaf 3640944775309716438908928)) (BT.node (BT.leaf 3640944775309716438908928) (BT.leaf 3640944775309716438908928)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 61084913298553145364567029710848) (BT.leaf 61084913298553145364567029710848)) (BT.node (BT.leaf 61084913298553145364567029710848) (BT.leaf 61084913298553145364567029710848))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 15577129188561222242091396149280768) (BT.leaf 15577129188561222242091396149280768)) (BT.node (BT.leaf 15577129188561222242091396149280768) (BT.leaf 15577129188561222242091396149280768)))) (BT.node (BT.node (BT.node (BT.leaf 15637738736497300376147427682418688) (BT.leaf 15637738736497300376147427682418688)) (BT.node (BT.leaf 15637738736497300376147427682418688) (BT.leaf 15637738736497300376147427682418688))) (BT.node (BT.node (BT.leaf 15637976420999010269456553650159616) (BT.leaf 15637976420999010269456553650159616)) (BT.node (BT.leaf 15637976420999010269456553650159616) (BT.leaf 15637976420999010269456553650159616))))))
private def row4 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))))))
private def row5 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 1547481809741617847634756355) (BT.leaf 1547481809741617847634756355))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 1547481809741617847634756355) (BT.leaf 1547481809741617847634756355)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 25962435030624309678369274083868675) (BT.leaf 25962435030624309678369274083868675))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 25962435030624309678369274083868675) (BT.leaf 25962435030624309678369274083868675))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 102362792069727020038440400126720) (BT.leaf 102362792069727020038440400126720))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 102362792069727020038440400126720) (BT.leaf 102362792069727020038440400126720)))) (BT.node (BT.node (BT.node (BT.leaf 26062897894162167293579046137364480) (BT.leaf 26062897894162167293579046137364480)) (BT.node (BT.leaf 26063848632169006866802304128058115) (BT.leaf 26063848632169006866802304128058115))) (BT.node (BT.node (BT.leaf 26062897894162167293579046137364480) (BT.leaf 26062897894162167293579046137364480)) (BT.node (BT.leaf 26063848632169006866802304128058115) (BT.leaf 26063848632169006866802304128058115))))))
private def row6 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 88613847558354148082225747832352816)) (BT.node (BT.leaf 0) (BT.leaf 88613847558354148082225747832352816))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 88613847558354148082225747832352816)) (BT.node (BT.leaf 0) (BT.leaf 88613847558354148082225747832352816)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 5281796905896367641657868336)) (BT.node (BT.leaf 0) (BT.leaf 5281796905896367641657868336))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 5281796905896367641657868336)) (BT.node (BT.leaf 0) (BT.leaf 5281796905896367641657868336))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 314819681334426873856)) (BT.node (BT.leaf 0) (BT.leaf 314819681334426873856))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 314819681334426873856)) (BT.node (BT.leaf 0) (BT.leaf 314819681334426873856)))) (BT.node (BT.node (BT.node (BT.leaf 88613852840151368798168756867039232) (BT.leaf 88613852840151368798221740392067120)) (BT.node (BT.leaf 88613852840151368798168756867039232) (BT.leaf 88613852840151368798221740392067120))) (BT.node (BT.node (BT.leaf 88613852840151368798168756867039232) (BT.leaf 88613852840151368798221740392067120)) (BT.node (BT.leaf 88613852840151368798168756867039232) (BT.leaf 88613852840151368798221740392067120))))))
private def row7 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 708910830216551478753133973267808256) (BT.leaf 49749718294095329853282725936)) (BT.node (BT.leaf 708910780699003624260043319237673731) (BT.leaf 232170439602239199252578304))) (BT.node (BT.node (BT.leaf 708910829984451874652360163243065344) (BT.leaf 49517618689994555823359012912)) (BT.node (BT.leaf 708910780466833184657804339884065539) (BT.leaf 0)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 834661762263852341760873397554774016) (BT.leaf 834661720009477094590407260591095856)) (BT.node (BT.leaf 3895215636230080842207761059217411) (BT.leaf 3895173381854833671741624092196864))) (BT.node (BT.node (BT.leaf 830767777304435222058473877221146624) (BT.leaf 830767735050059974887951664308813872)) (BT.node (BT.leaf 42254375247170522212915675139) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 1000166241989823707339307532184190976) (BT.leaf 1000166241989821188782333701246693376)) (BT.node (BT.leaf 996922006997818148502980862295606016) (BT.leaf 996922006997815629946007031354753024))) (BT.node (BT.node (BT.leaf 3245423414516626855663742803247104) (BT.leaf 3245423414514108298633617729400832)) (BT.node (BT.leaf 2518557030125077201664) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 672422765669383916174339390344003584) (BT.leaf 672422765669383916174392373869031472)) (BT.node (BT.leaf 672423716407390755747562648334697219) (BT.leaf 672423716407390755747615631856369664))) (BT.node (BT.node (BT.leaf 672423003353885626067648516311744512) (BT.leaf 672423003353885626067645204844785712)) (BT.node (BT.leaf 672422765669383916174342701814317827) (BT.leaf 672422765669383916174339390344003584))))))
private def row8 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))))))
private def row9 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 3109357208048831735104077836) (BT.leaf 3109357208048831735104077836)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 3109357208048831735104077836) (BT.leaf 3109357208048831735104077836)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 52166357500592096330392351983797516) (BT.leaf 52166357500592096330392351983797516)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 52166357500592096330392351983797516) (BT.leaf 52166357500592096330392351983797516))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 243785070587113034565233058055424) (BT.leaf 243785070587113034565233058055424))) (BT.node (BT.node (BT.leaf 51923367821034557652863485518807040) (BT.leaf 51923367821034557652863485518807040)) (BT.node (BT.leaf 52166756750785487533326402832368908) (BT.leaf 52166756750785487533326402832368908)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 243785070587113034565233058055424) (BT.leaf 243785070587113034565233058055424))) (BT.node (BT.node (BT.leaf 51923367821034557652863485518807040) (BT.leaf 51923367821034557652863485518807040)) (BT.node (BT.leaf 52166756750785487533326402832368908) (BT.leaf 52166756750785487533326402832368908))))))
private def row10 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 176539440068946885336051278148534464)) (BT.node (BT.leaf 0) (BT.leaf 176539440068946885336051278148534464)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 176539440068946885336051278148534464)) (BT.node (BT.leaf 0) (BT.leaf 176539440068946885336051278148534464)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 10522571499613167457551798464)) (BT.node (BT.leaf 0) (BT.leaf 10522571499613167457551798464)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 10522571499613167457551798464)) (BT.node (BT.leaf 0) (BT.leaf 10522571499613167457551798464))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 888902498816596398080)) (BT.node (BT.leaf 0) (BT.leaf 888902498816596398080))) (BT.node (BT.node (BT.leaf 176539450591517496019735850763943936) (BT.leaf 176539450591518384935726701530337472)) (BT.node (BT.leaf 176539450591517496019735850763943936) (BT.leaf 176539450591518384935726701530337472)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 888902498816596398080)) (BT.node (BT.leaf 0) (BT.leaf 888902498816596398080))) (BT.node (BT.node (BT.leaf 176539450591517496019735850763943936) (BT.leaf 176539450591518384935726701530337472)) (BT.node (BT.leaf 176539450591517496019735850763943936) (BT.leaf 176539450591518384935726701530337472))))))
private def row11 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 353086986170177698762479688721891328) (BT.leaf 24759707483544768529065574592)) (BT.node (BT.leaf 353086961425884022890073819177091084) (BT.leaf 15413807672362659515203584)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 353086986172897782073628986825506816) (BT.leaf 24762427563166625307422621888)) (BT.node (BT.leaf 353086961410470218907003679408455692) (BT.leaf 0)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 415398981535611858728604405237547008) (BT.leaf 415398960489989834492695797143982272)) (BT.node (BT.leaf 258621768069468491251378921932044) (BT.leaf 258600722447444255342770828345344)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 415444616957220130327923826429526016) (BT.leaf 415444595911597165293712235336585408)) (BT.node (BT.leaf 21045622965034211591092962572) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 996933732766566651307532718331396096) (BT.leaf 996933732766567540209862652518748160)) (BT.node (BT.leaf 997164445189559720256721525177386240) (BT.leaf 997164445189560609159051459359145984))) (BT.node (BT.node (BT.leaf 342701833522882797067769436017000448) (BT.leaf 342701833522883685983760286783393984)) (BT.node (BT.leaf 342945222452633726948232353330562316) (BT.leaf 342945222452634615864223204091363328)))) (BT.node (BT.node (BT.node (BT.leaf 73523739195648957944960483590144) (BT.leaf 73523739195593401389839549485056)) (BT.node (BT.leaf 55556555120939697408) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 342762680755320585095134593517879296) (BT.leaf 342762680755320529537885165350572224)) (BT.node (BT.leaf 342701833522882852625018864189900044) (BT.leaf 342701833522882797067769436017000448))))))
private def row12 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 1384591368100759357441830520094720))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 1384591368100759357441830520094720)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 1384591368100759357441830520094720))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 1384591368100759357441830520094720)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 82528082473280985135841280))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 82528082473280985135841280)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 82528082473280985135841280))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 82528082473280985135841280))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 1481504221724327088384)) (BT.node (BT.leaf 1384591450627360218414693831741696) (BT.leaf 1384591450628841776679616907383040))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 1481504221724327088384)) (BT.node (BT.leaf 1384591450627360218414693831741696) (BT.leaf 1384591450628841776679616907383040)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 1481504221724327088384)) (BT.node (BT.leaf 1384591450627360218414693831741696) (BT.leaf 1384591450628841776679616907383040))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 1481504221724327088384)) (BT.node (BT.leaf 1384591450627360218414693831741696) (BT.leaf 1384591450628841776679616907383040))))))
private def row13 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 692295742304754714572330404724736) (BT.leaf 58256588726336999810711552))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 692298779126413586526315015618572) (BT.leaf 3095078247598197522510692364)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 692297289503222467217999326609411) (BT.leaf 1605453488448315508171735043))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 692295684049734018995953065787392) (BT.leaf 0)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 977358654040003195868918061244416) (BT.leaf 977358612775970687205023565258752))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 51926771578412999300824434967838732) (BT.leaf 51926771537148966792160171977080844)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 26935039994913457013982579495313411) (BT.leaf 26935039953649418323002296526479363))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 41264038690980651463606272) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 3257862236770259337446338433943552) (BT.leaf 3257862236771740841668062750965760)) (BT.node (BT.leaf 733019003273308350925426154111232) (BT.leaf 733019003274789909190349229752576))) (BT.node (BT.node (BT.leaf 55168157410210772904933397740685312) (BT.leaf 55168157410212254409061298497126400)) (BT.node (BT.leaf 52655990683471682849686595928424716) (BT.leaf 52655990683473164407857692020932876)))) (BT.node (BT.node (BT.node (BT.leaf 25974162346857140774660274282596352) (BT.leaf 25974162346857048180740240063856640)) (BT.node (BT.leaf 26694504843372588197689289882042627) (BT.leaf 26694504843372495600391559172948227))) (BT.node (BT.node (BT.leaf 92594013857779320832) (BT.leaf 0)) (BT.node (BT.leaf 733019003273400948316983846338816) (BT.leaf 733019003273308350925426154111232))))))
private def row14 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 185332142912207195136)) (BT.node (BT.leaf 0) (BT.leaf 1384591368099284482519152821144576))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 176539440068947066344738548074155200)) (BT.node (BT.leaf 0) (BT.leaf 177917297043232452958865343041768640)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 88613847558354333414368402341494832)) (BT.node (BT.leaf 0) (BT.leaf 88274434110143040578709122569601072))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 346147842025005371908725418229760)) (BT.node (BT.leaf 0) (BT.leaf 0)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 222081518061983894016)) (BT.node (BT.leaf 0) (BT.leaf 82528298069615197159164416))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 10522570614890041096962572480)) (BT.node (BT.leaf 0) (BT.leaf 10604697289659540317884121280)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 5281797127977819732940163632)) (BT.node (BT.leaf 0) (BT.leaf 5261566509298673384238877232))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 20632019897744262955008000)) (BT.node (BT.leaf 0) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 2518557176931363096576) (BT.leaf 444451266517299369984)) (BT.node (BT.leaf 1384591450629878775591625184772096) (BT.leaf 1384591450627804723724409879664640))) (BT.node (BT.node (BT.leaf 176539450591520014576743899717994496) (BT.leaf 176539450591517940484494402233309376)) (BT.node (BT.leaf 177917307647932261175419222460727296) (BT.leaf 177917307647930187069658929324103872)))) (BT.node (BT.node (BT.node (BT.leaf 88613852840151053978690522865764352) (BT.leaf 88613852840151498429806923264563248)) (BT.node (BT.leaf 88274439371709327543826220478103552) (BT.leaf 88274439371709772048985815608989744))) (BT.node (BT.node (BT.leaf 346147862656840054603673466603520) (BT.leaf 346147862657284519380990444443648)) (BT.node (BT.leaf 0) (BT.leaf 444451266517299369984))))))
private def row15 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 185332142912207195136)) (BT.node (BT.leaf 692295742304754714572330404724736) (BT.leaf 58255113851414322100568064))) (BT.node (BT.node (BT.leaf 353086986170177698762479688721891328) (BT.leaf 24759707664553268005841145024)) (BT.node (BT.leaf 353765788306892435534488781765787660) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 708910830216551478753133973267808256) (BT.leaf 49749715328781230793430794288)) (BT.node (BT.leaf 706155066518262056306061436281421827) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 2769182736201518607641688521310208) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 222081518061983894016)) (BT.node (BT.leaf 977358654040003195868918061244416) (BT.leaf 977358612776186283539235575169024))) (BT.node (BT.node (BT.leaf 415398981535611858728604405237547008) (BT.leaf 415398960489988949769344406038249664)) (BT.node (BT.leaf 21086084145718573171671564300) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 834661762263852341760873397554774016) (BT.leaf 834661720009473541286277328677112368)) (BT.node (BT.leaf 42090125437941586766461968387) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 165056164839319997752803328) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 1000178918496581568270731760156313600) (BT.leaf 1000178918496579494164821346092587008)) (BT.node (BT.leaf 997654075263084617284210847876481280) (BT.leaf 997654075263082543232343632561307648))) (BT.node (BT.node (BT.leaf 345947019252897714030968477841917952) (BT.leaf 345947019252895639938550097948186816)) (BT.node (BT.leaf 343421779878564579890345249817592076) (BT.leaf 343421779878562505784416070839304192)))) (BT.node (BT.node (BT.node (BT.leaf 672435442176141777105763618316126208) (BT.leaf 672435442176139388180224853350553648)) (BT.node (BT.leaf 669809186888581938672427523626860803) (BT.leaf 669809186888579549743511058134335488))) (BT.node (BT.node (BT.leaf 2626651428398410517218065820190720) (BT.leaf 2626651428396021590816110356731904)) (BT.node (BT.leaf 2388925557530484113664) (BT.leaf 0))))))
private def row16 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))))))
private def row17 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 185332142912207195136) (BT.leaf 185332142912207195136))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 185332142912207195136) (BT.leaf 185332142912207195136)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 62510386398454448246605480086998021) (BT.leaf 62510386398454448246605480086998021)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 62308354584043075051840394729488389) (BT.leaf 62308354584043075051840394729488389))) (BT.node (BT.node (BT.leaf 203616377661843816474515131596800) (BT.leaf 203616377661843816474515131596800)) (BT.node (BT.leaf 62511178680079776223531651077639173) (BT.leaf 62511178680079776223531651077639173))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 62510386398454448246605480086998021) (BT.leaf 62510386398454448246605480086998021)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 62308354584043075051840394729488389) (BT.leaf 62308354584043075051840394729488389))) (BT.node (BT.node (BT.leaf 203616377661843816474515131596800) (BT.leaf 203616377661843816474515131596800)) (BT.node (BT.leaf 62511178680079776223531651077639173) (BT.leaf 62511178680079776223531651077639173))))))
private def row18 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 692295742304754714572330404724736)) (BT.node (BT.leaf 0) (BT.leaf 692295742304754714572330404724736))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 692295742304754714572330404724736)) (BT.node (BT.leaf 0) (BT.leaf 692295742304754714572330404724736)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 14855507772209824622488633424)) (BT.node (BT.leaf 0) (BT.leaf 14855507772209824622488633424)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 14913308910766102882866430032)) (BT.node (BT.leaf 0) (BT.leaf 14913308910766102882866430032))) (BT.node (BT.node (BT.leaf 692295684050268976013351447429120) (BT.leaf 692310597585853333256593603608656)) (BT.node (BT.leaf 692295684050268976013351447429120) (BT.leaf 692310597585853333256593603608656))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 14855507772209824622488633424)) (BT.node (BT.leaf 0) (BT.leaf 14855507772209824622488633424)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 14913308910766102882866430032)) (BT.node (BT.leaf 0) (BT.leaf 14913308910766102882866430032))) (BT.node (BT.node (BT.leaf 692295684050268976013351447429120) (BT.leaf 692310597585853333256593603608656)) (BT.node (BT.leaf 692295684050268976013351447429120) (BT.leaf 692310597585853333256593603608656))))))
private def row19 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 1384591368100759357441830520094720) (BT.leaf 58256588726336999810711552)) (BT.node (BT.leaf 1384591368099284482519152821144576) (BT.leaf 58255113851414322100568064))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 1384591371741704077863923228868608) (BT.leaf 1475955786652703571968)) (BT.node (BT.leaf 1384591371740228122077270536489984) (BT.leaf 0)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 1637804575496126803822458540392448) (BT.leaf 1637819431002017402685891218030672)) (BT.node (BT.leaf 62322774109621924712272683243408389) (BT.leaf 62322788965127815311136115920994304)))) (BT.node (BT.node (BT.node (BT.leaf 3900560896905803688378273342947328) (BT.leaf 3900575810214714454369003456430160)) (BT.node (BT.leaf 66201784946322594903391877959647237) (BT.leaf 66201799859631505669382608061988864))) (BT.node (BT.node (BT.leaf 1343868092568169215753399243374592) (BT.leaf 1343883006103753572996641399554128)) (BT.node (BT.leaf 63651430394986101622810535189416965) (BT.leaf 63651445308521685980053777334403072))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 17199484272367067499868708851941376) (BT.leaf 17199483343896616519507284659847248)) (BT.node (BT.leaf 928470450980361424192146437) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 15583229760687431216761613662027776) (BT.leaf 15583228828605624293807750901661776)) (BT.node (BT.leaf 932081806922953862771507205) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 16920759600268626339845385863823360) (BT.leaf 16920758668172652317517683240255568)) (BT.node (BT.leaf 1343869024664143238081101878135813) (BT.leaf 1343868092568169215753399243374592))))))
private def row20 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 353086986170177698762479688721891328))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 353086986170177698762479688721891328))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 353086986170177698762479688721891328))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 353086986170177698762479688721891328)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 97620764852938824828846080))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 97620764852938824828846080)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 24855514851276951755163828241)) (BT.node (BT.leaf 353086961410470223609043165361864721) (BT.leaf 353086986266891769250706717038215185))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 24855514851276951755163828241)) (BT.node (BT.leaf 353086961410470223609043165361864721) (BT.leaf 353086986266891769250706717038215185))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 97620764852938824828846080))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 97620764852938824828846080)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 24855514851276951755163828241)) (BT.node (BT.leaf 353086961410470223609043165361864721) (BT.leaf 353086986266891769250706717038215185))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 24855514851276951755163828241)) (BT.node (BT.leaf 353086961410470223609043165361864721) (BT.leaf 353086986266891769250706717038215185))))))
private def row21 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 176539440068946885336051278148534464) (BT.leaf 24759707483544768529065574592))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 176539440068947066344738548074155200) (BT.leaf 24759707664553268005841145024))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 176539441616428695060780627180651264) (BT.leaf 95692661628867707648))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 176539441616428599368306791462993920) (BT.leaf 0)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 249234052161472413317196660422475936) (BT.leaf 249234052259093170791550445758185632))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 206627047837203851972360756268032) (BT.leaf 206627145457961326325268492585984)))) (BT.node (BT.node (BT.node (BT.leaf 830773835618573573286137938537873544) (BT.leaf 830773860474088424563089693695016960)) (BT.node (BT.leaf 186924588383154139575406597438046337) (BT.leaf 186924613239575685217070149114396801))) (BT.node (BT.node (BT.leaf 830970321461609133265785663556681864) (BT.leaf 830970346317123984542550500311040000)) (BT.node (BT.leaf 187127412479190840747097853786197121) (BT.leaf 187127437335612386388573610886433921))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 249331661263791284476979488172802976) (BT.leaf 249331661257689984521584386034893728))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 6101299955395979737300992) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 107751854489169982682074095812744) (BT.leaf 107750301019491778059507796541440)) (BT.node (BT.leaf 187026001984698836763839627482235777) (BT.leaf 187026000431172490161423450078577537))) (BT.node (BT.node (BT.leaf 1553469678204809484702056584) (BT.leaf 0)) (BT.node (BT.leaf 186924589936680486178010569417818241) (BT.leaf 186924588383154139575406597438046337))))))
private def row22 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 3109357208048831735104077836)) (BT.node (BT.leaf 0) (BT.leaf 353086961425884022890073819177091084))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 692298779126413586526315015618572)) (BT.node (BT.leaf 0) (BT.leaf 353765788306892435534488781765787660))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 88613850667711356131057481929797632)) (BT.node (BT.leaf 0) (BT.leaf 355576008777822547206347226951680))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 88271743447694326477130752025690112)) (BT.node (BT.leaf 0) (BT.leaf 0)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 3725909376052300310752526346)) (BT.node (BT.leaf 0) (BT.leaf 3714726817139922508347867146))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 12316558981420809754296320)) (BT.node (BT.leaf 0) (BT.leaf 632089228919477944320)))) (BT.node (BT.node (BT.node (BT.leaf 42254375247170593683407110280) (BT.leaf 7456654455383072332411306008)) (BT.node (BT.leaf 353087003664845470779636848762290176) (BT.leaf 353086968868031373356827294285692952))) (BT.node (BT.node (BT.leaf 692337938425516146494882101592200) (BT.leaf 692303140931397950226043148484632)) (BT.node (BT.leaf 353765830561268314794221771964809216) (BT.leaf 353765795763547523006776014679621656))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 3725909690871915674477801482)) (BT.node (BT.leaf 0) (BT.leaf 3714727125834641348057116682))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 12315933017088414292377600)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 88613847558354462901928661652603016) (BT.leaf 88613855015008918284926431145504792)) (BT.node (BT.leaf 355575993364331960984145800200192) (BT.leaf 355583450925481708692681020157976))) (BT.node (BT.node (BT.leaf 88271740352617555902260791344365704) (BT.leaf 88271747809498684876511072879902744)) (BT.node (BT.leaf 0) (BT.leaf 7456654455383072332411306008))))))
private def row23 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 3109357208048831735104077836)) (BT.node (BT.leaf 176539440068946885336051278148534464) (BT.leaf 15413807672362659515203584))) (BT.node (BT.node (BT.leaf 1384591368100759357441830520094720) (BT.leaf 3095078247598197522510692364)) (BT.node (BT.leaf 177917297043232452958865343041768640) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 708910830216551478753133973267808256) (BT.leaf 2965314115552527331328)) (BT.node (BT.leaf 2759754817029795435199153713447680) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 706157809793403265969851440478289920) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 3725909376052300310752526346)) (BT.node (BT.leaf 249234052161472413317196660422475936) (BT.leaf 249234055876199223078534129263837184))) (BT.node (BT.node (BT.leaf 1637804575496126803822458540392448) (BT.leaf 1637804587810804174057775259500544)) (BT.node (BT.leaf 1256828766367323786240) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 834668100516853482952991646421352584) (BT.leaf 834668065719132691165470295425548312)) (BT.node (BT.leaf 190818853281434049242260305321525377) (BT.leaf 190818818484619951819450750838243328))) (BT.node (BT.node (BT.leaf 832111407712515848480366772321779848) (BT.leaf 832111372915021730283985780615725080)) (BT.node (BT.leaf 188261368195471272124852172438506625) (BT.leaf 188261333397750480337293386220306432))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 1000166241989823707339307532184190976) (BT.leaf 1000166182375271171945687061742235658)) (BT.node (BT.leaf 59421181062862811804607710112) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 193442308075902678448734208) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 672429103922385057366457639210582152) (BT.leaf 672429063842867359682621630081937432)) (BT.node (BT.leaf 2618372394348153550580282017579905) (BT.leaf 2618332314773787468949630985699328))) (BT.node (BT.node (BT.leaf 669811563889250579641777324049039496) (BT.leaf 669811523809718714858455103260852248)) (BT.node (BT.leaf 40079517697683873598969872513) (BT.leaf 0))))))
private def row24 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 708910830216551478753133973267808256)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 708910830216551478753133973267808256))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 708910830216551478753133973267808256)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 708910830216551478753133973267808256)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 232491560542214719778324480))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 49517982312235410359247193156)) (BT.node (BT.leaf 708910780466833184657804620147475524) (BT.leaf 708910830216929268094281836220400708)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 232491560542214719778324480))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 49517982312235410359247193156)) (BT.node (BT.leaf 708910780466833184657804620147475524) (BT.leaf 708910830216929268094281836220400708))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 232491560542214719778324480))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 49517982312235410359247193156)) (BT.node (BT.leaf 708910780466833184657804620147475524) (BT.leaf 708910830216929268094281836220400708)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 232491560542214719778324480))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 49517982312235410359247193156)) (BT.node (BT.leaf 708910780466833184657804620147475524) (BT.leaf 708910830216929268094281836220400708))))))
private def row25 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 88613847558354148082225747832352816) (BT.leaf 49749718294095329853282725936)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 88613847558354333414368402341494832) (BT.leaf 49749715328781230793430794288))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 88613850667711356131057481929797632) (BT.leaf 2965314115552527331328)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 88613850667711541463183643763539968) (BT.leaf 0)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 250203804870647006349813438463647904) (BT.leaf 250203805103138566892027718444032160))) (BT.node (BT.node (BT.leaf 417006341451078343916356176319619618) (BT.leaf 417006390969060656151766535566786560)) (BT.node (BT.leaf 125101902435323503174906801154958372) (BT.leaf 125101952185419586611384017227883556)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 974347942600423689824053439930368) (BT.leaf 974348175091969508363776662609920))) (BT.node (BT.node (BT.leaf 415384540964411537394675436067234338) (BT.leaf 415384590482390713659667891670220800)) (BT.node (BT.leaf 125102694716948831151832972145599524) (BT.leaf 125102744467041763918143100837045284))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 249230645365015019158941836444500128) (BT.leaf 249230645350484311348727844941660320))) (BT.node (BT.node (BT.leaf 1622992003978415001474283539014178) (BT.leaf 1622988909107656457179039730237440)) (BT.node (BT.leaf 125102301685516894377840852003529764) (BT.leaf 125102298576139039833228113380451364)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 14530722533888548260544512) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 3094873894514713147452957218) (BT.leaf 0)) (BT.node (BT.leaf 125101905544704508389686627159516196) (BT.leaf 125101902435323503174906801154958372))))))
private def row26 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 1547481809741617847634756355)) (BT.node (BT.leaf 0) (BT.leaf 708910780699003624260043319237673731)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 692297289503222467217999326609411)) (BT.node (BT.leaf 0) (BT.leaf 706155066518262056306061436281421827))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 176539441616428695060780627180651264)) (BT.node (BT.leaf 0) (BT.leaf 2759754817029795435199153713447680)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 177227696722161880305163508115308544)) (BT.node (BT.leaf 0) (BT.leaf 0)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 3713867562884713155431238154)) (BT.node (BT.leaf 0) (BT.leaf 3945934110418136859236370954))) (BT.node (BT.node (BT.leaf 21045624164110012554116342306) (BT.leaf 11141574354453553398562177602)) (BT.node (BT.leaf 708910801512457348767817174263791616) (BT.leaf 708910791840521310312424875535385154)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 58075884370111914810804736)) (BT.node (BT.leaf 0) (BT.leaf 235196024615260391936))) (BT.node (BT.node (BT.leaf 692316729672551475064715752776226) (BT.leaf 692306883652435576985369677152834)) (BT.node (BT.leaf 706155087563884952160798301755539456) (BT.leaf 706155077659836410756274810576192066))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 3713867344982567549454516234)) (BT.node (BT.leaf 0) (BT.leaf 3945933875222168319084724234))) (BT.node (BT.node (BT.leaf 176539440068948136280672339234923042) (BT.leaf 176539451210521239776112642540716610)) (BT.node (BT.leaf 2759754584860624088292218342735872) (BT.leaf 2759765958547481490976809371583042)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 58075666467910233725337600)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 177227695116708296164451155036873250) (BT.leaf 177227706316311093418271267805479490)) (BT.node (BT.leaf 0) (BT.leaf 11141574354453553398562177602))))))
private def row27 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 1547481809741617847634756355)) (BT.node (BT.leaf 88613847558354148082225747832352816) (BT.leaf 232170439602239199252578304)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 1384591368100759357441830520094720) (BT.leaf 1605453488448315508171735043)) (BT.node (BT.leaf 88274434110143040578709122569601072) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 353086986170177698762479688721891328) (BT.leaf 95692661628867707648)) (BT.node (BT.leaf 355576008777822547206347226951680) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 354455414995845631451050227858931712) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 3713867562884713155431238154)) (BT.node (BT.leaf 250203804870647006349813438463647904) (BT.leaf 250203808816581116767949857902034944))) (BT.node (BT.node (BT.leaf 417021574303905246779397797106950690) (BT.leaf 417021564399855437122938641552785986)) (BT.node (BT.leaf 125117135288150406037948421942289444) (BT.leaf 125117125616214367582556123213856768)))) (BT.node (BT.node (BT.node (BT.leaf 3900560896905803688378273342947328) (BT.leaf 3900560954977924874736252611463680)) (BT.node (BT.leaf 3542639628193509318656) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 416727637820977289191328737809932834) (BT.leaf 416727627974955291682288201923314242)) (BT.node (BT.leaf 124620374709185932610331018504315940) (BT.leaf 124620364805135494895097153765507072))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 996933732766566651307532718331396096) (BT.leaf 996933673344689190433449525835202570)) (BT.node (BT.leaf 59435628995533778279406567584) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 344324426291176185118562827886404130) (BT.leaf 344324405864555764764927065546834498)) (BT.node (BT.leaf 497018704580177927184018051507236) (BT.leaf 496998263452644279408191789334528)))) (BT.node (BT.node (BT.node (BT.leaf 4382356357312395543052288) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 344030252127387462412494359060554274) (BT.leaf 344030231697139633730993832528462402)) (BT.node (BT.leaf 20426621051006483856894207012) (BT.leaf 0))))))
private def row28 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 3640944775309716438908928))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 708910829984451874652360163243065344)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 353086986172897782073628986825506816))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 2769182736201518607641688521310208))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 1384591371741704077863923228868608))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 706157809793403265969851440478289920)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 354455414995845631451050227858931712))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 12136482584365721463029760)) (BT.node (BT.leaf 41264040786843452974301184) (BT.leaf 80100785056813761655996416))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 49529693781810985064737031236)) (BT.node (BT.leaf 708910780508097225444647633323836484) (BT.leaf 708910830064538492608880878098072644)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 24758848010096000849393352721)) (BT.node (BT.leaf 353086961451734257017301578843029521) (BT.leaf 353086986249371789454581653865365521))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 2952199803698719900672)) (BT.node (BT.leaf 2769182777462605454884508031665152) (BT.leaf 2769182816302303663611025199088640))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 12137957603403595829547264)) (BT.node (BT.leaf 1384591368099286023313267174215936) (BT.leaf 1384591448201544360212393427538176))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 49529690829611445248811139140)) (BT.node (BT.leaf 706157760275787529914632208261382212) (BT.leaf 706157809873489883927216580314857540)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 24758849485114774840965861649)) (BT.node (BT.leaf 354455390233416592328902310073733393) (BT.leaf 354455415072319638832847319877030161))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 80100785056813761655996416))))))
private def row29 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 3640944775309716438908928))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 88613847558354148082225747832352816) (BT.leaf 49517618689994555823359012912)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 176539440068946885336051278148534464) (BT.leaf 24762427563166625307422621888))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 346147842025005371908725418229760) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 692295742304754714572330404724736) (BT.leaf 1475955786652703571968))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 88271743447694326477130752025690112) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 177227696722161880305163508115308544) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 12136482584365721463029760)) (BT.node (BT.leaf 250207607863711731824861234960834720) (BT.leaf 250207607902548476094831543642529952))) (BT.node (BT.node (BT.leaf 417006341451078343916356176319619618) (BT.leaf 417006390980772125727340508060057600)) (BT.node (BT.leaf 125105705428388228649954597652145188) (BT.leaf 125105754984829495814187402628441124)))) (BT.node (BT.node (BT.node (BT.leaf 830773835618573573286137938537873544) (BT.leaf 830773860377421571084497055435980800)) (BT.node (BT.leaf 187898144085393458083071171976405121) (BT.leaf 187898168883030983141766207505604737))) (BT.node (BT.node (BT.leaf 195996667465479496192) (BT.leaf 0)) (BT.node (BT.leaf 488679347652207833250310928868352) (BT.leaf 488679386488762716711901204718592))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 3257862236770259337446338433943552) (BT.leaf 3257862042588025304275134867046400)) (BT.node (BT.leaf 249963268212945036979917743053701536) (BT.leaf 249963268169255180334871989675196832))) (BT.node (BT.node (BT.leaf 3288278229351796855452205090) (BT.leaf 0)) (BT.node (BT.leaf 124617979957227811973379923535527972) (BT.leaf 124617976818686381375263834458095652)))) (BT.node (BT.node (BT.node (BT.leaf 1548180720022740851679594632) (BT.leaf 0)) (BT.node (BT.leaf 187652855244101733406522269713334657) (BT.leaf 187652853652985254762360253473390977))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 43691337303716597266907136) (BT.leaf 0))))))
private def row30 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 3640944775309716438908928))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 1547481809741617847634756355)) (BT.node (BT.leaf 0) (BT.leaf 708910780466833184657804339884065539)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 3109357208048831735104077836)) (BT.node (BT.leaf 0) (BT.leaf 353086961410470218907003679408455692))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 692295684049734018995953065787392)) (BT.node (BT.leaf 0) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 185332142912207195136)) (BT.node (BT.leaf 0) (BT.leaf 1384591371740228122077270536489984))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 176539441616428599368306791462993920)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 88613850667711541463183643763539968)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 3725956821801448624815344138)) (BT.node (BT.leaf 41264040786843452974301184) (BT.leaf 3793921124273896665008310794))) (BT.node (BT.node (BT.leaf 21045624164110012554116342306) (BT.leaf 11153663613370288867946283586)) (BT.node (BT.leaf 708910801552918587204721601713012736) (BT.leaf 708910791688083311159393665334133314)))) (BT.node (BT.node (BT.node (BT.leaf 42254375247170593683407110280) (BT.leaf 7456701901132220646474123800)) (BT.node (BT.leaf 353087003500592114853408299691278336) (BT.leaf 353086968838422356725484823712631320))) (BT.node (BT.node (BT.leaf 692295849105795091152226551603712) (BT.leaf 692295713177863058389977853608448)) (BT.node (BT.leaf 0) (BT.leaf 668838627725935919616))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 2518557176931363096576) (BT.leaf 3725957044171197080130820106)) (BT.node (BT.leaf 1384591368101792330698481935056896) (BT.leaf 1384595162020624442822027768240138))) (BT.node (BT.node (BT.leaf 176539440068946891701889351440400418) (BT.leaf 176539451222609832160097750643900482)) (BT.node (BT.leaf 0) (BT.leaf 11221249457663014389010661442)))) (BT.node (BT.node (BT.node (BT.leaf 88613847558354148082226127265892488) (BT.leaf 88613855015056271584141866096924696)) (BT.node (BT.leaf 0) (BT.leaf 7427952354640586163470997528))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 29127558202477731511271424)) (BT.node (BT.leaf 0) (BT.leaf 0))))))
private def row31 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 3640944775309716438908928))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 1547481809741617847634756355)) (BT.node (BT.leaf 88613847558354148082225747832352816) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 3109357208048831735104077836)) (BT.node (BT.leaf 176539440068946885336051278148534464) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 1384591368100759357441830520094720) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 185332142912207195136)) (BT.node (BT.leaf 692295742304754714572330404724736) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 353086986170177698762479688721891328) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 708910830216551478753133973267808256) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 3725956821801448624815344138)) (BT.node (BT.leaf 250207607863711731824861234960834720) (BT.leaf 250207611616368815311914446981431296))) (BT.node (BT.node (BT.leaf 417021574303905246779397797106950690) (BT.leaf 417021564411944696039449077568258626)) (BT.node (BT.leaf 125101923521408905722035182164255780) (BT.leaf 125101913656573629676482505601974272)))) (BT.node (BT.node (BT.node (BT.leaf 834668100516853482952991646421352584) (BT.leaf 834668065719176361481185840251275800)) (BT.node (BT.leaf 186924630473279577513690576999063681) (BT.leaf 186924595811106048871391024772022272))) (BT.node (BT.node (BT.leaf 1343868257624334054228972020179456) (BT.leaf 1343868121694508160601664166052352)) (BT.node (BT.leaf 1220079254972586402816) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 1000178918496581568270731760156313600) (BT.leaf 1000178858881273898693783089682323466)) (BT.node (BT.leaf 733078424397702816092329171059104) (BT.leaf 733018959582416391876975507013632))) (BT.node (BT.node (BT.leaf 342701833716310938044223492654104610) (BT.leaf 342701813096262965318699981251018818)) (BT.node (BT.leaf 20469531977715043023737389092) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 672422765670139494856635116249188488) (BT.leaf 672422725589863829565123325367162904)) (BT.node (BT.leaf 39923738651787015780418224513) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 156560625338317806873083904) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))))))
private def row32 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))))))
private def row33 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 222081518061983894016) (BT.leaf 222081518061983894016))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 3725909376052300310752526346) (BT.leaf 3725909376052300310752526346)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 3713867562884713155431238154) (BT.leaf 3713867562884713155431238154))) (BT.node (BT.node (BT.leaf 12136482584365721463029760) (BT.leaf 12136482584365721463029760)) (BT.node (BT.leaf 3725956821801448624815344138) (BT.leaf 3725956821801448624815344138)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 222081518061983894016) (BT.leaf 222081518061983894016))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 3725909376052300310752526346) (BT.leaf 3725909376052300310752526346)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 3713867562884713155431238154) (BT.leaf 3713867562884713155431238154))) (BT.node (BT.node (BT.leaf 12136482584365721463029760) (BT.leaf 12136482584365721463029760)) (BT.node (BT.leaf 3725956821801448624815344138) (BT.leaf 3725956821801448624815344138))))))
private def row34 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 977358654040003195868918061244416)) (BT.node (BT.leaf 0) (BT.leaf 977358654040003195868918061244416))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 249234052161472413317196660422475936)) (BT.node (BT.leaf 0) (BT.leaf 249234052161472413317196660422475936)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 250203804870647006349813438463647904)) (BT.node (BT.leaf 0) (BT.leaf 250203804870647006349813438463647904))) (BT.node (BT.node (BT.leaf 41264040786843452974301184) (BT.leaf 250207607863711731824861234960834720)) (BT.node (BT.leaf 41264040786843452974301184) (BT.leaf 250207607863711731824861234960834720)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 977358654040003195868918061244416)) (BT.node (BT.leaf 0) (BT.leaf 977358654040003195868918061244416))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 249234052161472413317196660422475936)) (BT.node (BT.leaf 0) (BT.leaf 249234052161472413317196660422475936)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 250203804870647006349813438463647904)) (BT.node (BT.leaf 0) (BT.leaf 250203804870647006349813438463647904))) (BT.node (BT.node (BT.leaf 41264040786843452974301184) (BT.leaf 250207607863711731824861234960834720)) (BT.node (BT.leaf 41264040786843452974301184) (BT.leaf 250207607863711731824861234960834720))))))
private def row35 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 82528082473280985135841280) (BT.leaf 977358612775970687205023565258752)) (BT.node (BT.leaf 82528298069615197159164416) (BT.leaf 977358612776186283539235575169024))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 97620764852938824828846080) (BT.leaf 249234052259093170791550445758185632)) (BT.node (BT.leaf 3714726817139922508347867146) (BT.leaf 249234055876199223078534129263837184)))) (BT.node (BT.node (BT.node (BT.leaf 232491560542214719778324480) (BT.leaf 250203805103138566892027718444032160)) (BT.node (BT.leaf 3945934110418136859236370954) (BT.leaf 250203808816581116767949857902034944))) (BT.node (BT.node (BT.leaf 80100785056813761655996416) (BT.leaf 250207607902548476094831543642529952)) (BT.node (BT.leaf 3793921124273896665008310794) (BT.leaf 250207611616368815311914446981431296)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 61084995826635563757928435417088) (BT.leaf 61104843386307780608)) (BT.node (BT.leaf 61084995826574458914542141049344) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 15577129285261125630869802642833408) (BT.leaf 1025169095033208840040480928)) (BT.node (BT.leaf 15577128260092030597660962615721994) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 15637738733248312042278620997091328) (BT.leaf 928832874145414997056987296)) (BT.node (BT.leaf 15637737804415437896863623940147722) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 15637976497458850550960598867247104) (BT.leaf 1008555869861084487506501792)) (BT.node (BT.leaf 15637975569003765746689873030154762) (BT.leaf 80100785056813761655996416))))))
private def row36 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 415398981535611858728604405237547008))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 415398981535611858728604405237547008))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 1637804575496126803822458540392448))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 1637804575496126803822458540392448)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 417006341451078343916356176319619618)) (BT.node (BT.leaf 21045624164110012554116342306) (BT.leaf 417021574303905246779397797106950690))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 417006341451078343916356176319619618)) (BT.node (BT.leaf 21045624164110012554116342306) (BT.leaf 417021574303905246779397797106950690)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 415398981535611858728604405237547008))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 415398981535611858728604405237547008))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 1637804575496126803822458540392448))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 1637804575496126803822458540392448)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 417006341451078343916356176319619618)) (BT.node (BT.leaf 21045624164110012554116342306) (BT.leaf 417021574303905246779397797106950690))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 417006341451078343916356176319619618)) (BT.node (BT.leaf 21045624164110012554116342306) (BT.leaf 417021574303905246779397797106950690))))))
private def row37 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 10522571499613167457551798464) (BT.leaf 415398960489989834492695797143982272))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 10522570614890041096962572480) (BT.leaf 415398960489988949769344406038249664))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 14855507772209824622488633424) (BT.leaf 1637819431002017402685891218030672))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 12316558981420809754296320) (BT.leaf 1637804587810804174057775259500544)))) (BT.node (BT.node (BT.node (BT.leaf 49517982312235410359247193156) (BT.leaf 417006390969060656151766535566786560)) (BT.node (BT.leaf 11141574354453553398562177602) (BT.leaf 417021564399855437122938641552785986))) (BT.node (BT.node (BT.leaf 49529693781810985064737031236) (BT.leaf 417006390980772125727340508060057600)) (BT.node (BT.leaf 11153663613370288867946283586) (BT.leaf 417021564411944696039449077568258626)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 25962445553195809274648233033027584) (BT.leaf 885804215301675634688))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 25962445553194923470657961873899520) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 102377647294157240890884175888464) (BT.leaf 14861325100522847553580105808))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 102362785969056718267633819975680) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 26062896347114815294280903719666756) (BT.leaf 6422418799509375696240640)) (BT.node (BT.leaf 26063858226261551578737855055479362) (BT.leaf 11147618983912126310737199682))) (BT.node (BT.node (BT.leaf 26062896340692396494772261019993156) (BT.leaf 0)) (BT.node (BT.leaf 26063858220216922120389976249090626) (BT.leaf 11141574354453553398562177602))))))
private def row38 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 52166357500592096330392351983797516)) (BT.node (BT.leaf 0) (BT.leaf 258621768069468491251378921932044))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 51926771578412999300824434967838732)) (BT.node (BT.leaf 0) (BT.leaf 21086084145718573171671564300))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 62510386398454448246605480086998021)) (BT.node (BT.leaf 0) (BT.leaf 62322774109621924712272683243408389))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 206627047837203851972360756268032)) (BT.node (BT.leaf 0) (BT.leaf 1256828766367323786240)))) (BT.node (BT.node (BT.node (BT.leaf 708910780466833184657804620147475524) (BT.leaf 125101902435323503174906801154958372)) (BT.node (BT.leaf 708910801512457348767817174263791616) (BT.leaf 125117135288150406037948421942289444))) (BT.node (BT.node (BT.leaf 708910780508097225444647633323836484) (BT.leaf 125105705428388228649954597652145188)) (BT.node (BT.leaf 708910801552918587204721601713012736) (BT.leaf 125101923521408905722035182164255780)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 52166362782389002226759992635032832)) (BT.node (BT.leaf 0) (BT.leaf 258600743640539573024295176111360))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 51926776798554688396845987693330432)) (BT.node (BT.leaf 0) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 62510386398454763066286556815818757)) (BT.node (BT.leaf 0) (BT.leaf 62322774109620671558443611869675525))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 206627047837514996716141535035392)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 5281797220715943509197079620) (BT.leaf 125101907717120723890902793714672676)) (BT.node (BT.leaf 21193982038378956395118592) (BT.leaf 125117114263720223966103424793060388))) (BT.node (BT.node (BT.leaf 5261406041027503138529100868) (BT.leaf 125105710648530228890667206351791140)) (BT.node (BT.leaf 0) (BT.leaf 125101902435323503174906801154958372))))))
private def row39 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 52166357500592096330392351983797516)) (BT.node (BT.leaf 10522571499613167457551798464) (BT.leaf 258600722447444255342770828345344))) (BT.node (BT.node (BT.leaf 82528082473280985135841280) (BT.leaf 51926771537148966792160171977080844)) (BT.node (BT.leaf 10604697289659540317884121280) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 62510386398454448246605480086998021)) (BT.node (BT.leaf 14855507772209824622488633424) (BT.leaf 62322788965127815311136115920994304))) (BT.node (BT.node (BT.leaf 97620764852938824828846080) (BT.leaf 206627145457961326325268492585984)) (BT.node (BT.leaf 632089228919477944320) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 708910830216929268094281836220400708) (BT.leaf 125101952185419586611384017227883556)) (BT.node (BT.leaf 708910791840521310312424875535385154) (BT.leaf 125117125616214367582556123213856768))) (BT.node (BT.node (BT.leaf 708910830064538492608880878098072644) (BT.leaf 125105754984829495814187402628441124)) (BT.node (BT.leaf 708910791688083311159393665334133314) (BT.leaf 125101913656573629676482505601974272)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 834661762263852341760873397554774016) (BT.leaf 3553304129996338496768)) (BT.node (BT.leaf 3895173546345483591247346503208960) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 830767777140342419981660317884088320) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 1000166241989823707339307532184190976) (BT.leaf 59614550016836646639756115973)) (BT.node (BT.leaf 996921947576637085654524281500139600) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 3245423221074318837181963630018560) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 672422765669761705515487253296596036) (BT.leaf 40079897875950416669996753956)) (BT.node (BT.leaf 672423676483878777565235702967517762) (BT.leaf 156064776828061220578787328))) (BT.node (BT.node (BT.leaf 672423003198231695148085704703099972) (BT.leaf 39923880322789946119075931172)) (BT.node (BT.leaf 672422725589863829565123506460443202) (BT.leaf 0))))))
private def row40 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 834661762263852341760873397554774016)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 834661762263852341760873397554774016))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 3900560896905803688378273342947328))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 830773835618573573286137938537873544)) (BT.node (BT.leaf 42254375247170593683407110280) (BT.leaf 834668100516853482952991646421352584)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 3900560896905803688378273342947328))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 830773835618573573286137938537873544)) (BT.node (BT.leaf 42254375247170593683407110280) (BT.leaf 834668100516853482952991646421352584)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 834661762263852341760873397554774016)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 834661762263852341760873397554774016))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 3900560896905803688378273342947328))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 830773835618573573286137938537873544)) (BT.node (BT.leaf 42254375247170593683407110280) (BT.leaf 834668100516853482952991646421352584)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 3900560896905803688378273342947328))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 830773835618573573286137938537873544)) (BT.node (BT.leaf 42254375247170593683407110280) (BT.leaf 834668100516853482952991646421352584))))))
private def row41 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 5281796905896367641657868336) (BT.leaf 834661720009477094590407260591095856)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 5281797127977819732940163632) (BT.leaf 834661720009473541286277328677112368))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 14913308910766102882866430032) (BT.leaf 3900575810214714454369003456430160))) (BT.node (BT.node (BT.leaf 24855514851276951755163828241) (BT.leaf 830773860474088424563089693695016960)) (BT.node (BT.leaf 7456654455383072332411306008) (BT.leaf 834668065719132691165470295425548312)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 58075884370111914810804736) (BT.leaf 3900560954977924874736252611463680))) (BT.node (BT.node (BT.leaf 24758848010096000849393352721) (BT.leaf 830773860377421571084497055435980800)) (BT.node (BT.leaf 7456701901132220646474123800) (BT.leaf 834668065719176361481185840251275800)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 52166362782389002226759992635032832) (BT.leaf 3553304129996338496768)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 52166362782389224308212019492814848) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 243799911360474623790365431301456) (BT.leaf 14855307625076875795523175760))) (BT.node (BT.node (BT.leaf 51923364822898525008577636033757201) (BT.leaf 96737688975835747361751040)) (BT.node (BT.leaf 52166761098082734867567000139597080) (BT.leaf 7456681620564599896688297240)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 243785056056612730556352697466880) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 51923364726160848330383621160566801) (BT.leaf 0)) (BT.node (BT.leaf 52166761098059345119472205099696152) (BT.leaf 7456654455383072332411306008))))))
private def row42 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 25962435030624309678369274083868675)) (BT.node (BT.leaf 0) (BT.leaf 3895215636230080842207761059217411)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 26935039994913457013982579495313411)) (BT.node (BT.leaf 0) (BT.leaf 42090125437941586766461968387))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 62308354584043075051840394729488389)) (BT.node (BT.leaf 0) (BT.leaf 66201784946322594903391877959647237))) (BT.node (BT.node (BT.leaf 353086961410470223609043165361864721) (BT.leaf 186924588383154139575406597438046337)) (BT.node (BT.leaf 353087003664845470779636848762290176) (BT.leaf 190818853281434049242260305321525377)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 974347942600423689824053439930368)) (BT.node (BT.leaf 0) (BT.leaf 3542639628193509318656))) (BT.node (BT.node (BT.leaf 353086961451734257017301578843029521) (BT.leaf 187898144085393458083071171976405121)) (BT.node (BT.leaf 353087003500592114853408299691278336) (BT.leaf 186924630473279577513690576999063681)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 25962445553195809274648233033027584)) (BT.node (BT.leaf 0) (BT.leaf 3895173546345483591247346503208960)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 26935050517244115919635186538512384)) (BT.node (BT.leaf 0) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 62308354584043959630883569044312069)) (BT.node (BT.leaf 0) (BT.leaf 66201784946319052263763903493722117))) (BT.node (BT.node (BT.leaf 10522570619075016578320957457) (BT.leaf 186924598905725639175082020819849345)) (BT.node (BT.leaf 164494196616855120020242432) (BT.leaf 190818811191549451994602896709800065)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 974347942601308268867008711360512)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 10563593811792648420852891665) (BT.leaf 187898154607724116992120024408916097)) (BT.node (BT.leaf 0) (BT.leaf 186924588383154139575406597438046337))))))
private def row43 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 25962435030624309678369274083868675)) (BT.node (BT.leaf 5281796905896367641657868336) (BT.leaf 3895173381854833671741624092196864)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 82528082473280985135841280) (BT.leaf 26935039953649418323002296526479363)) (BT.node (BT.leaf 5261566509298673384238877232) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 62308354584043075051840394729488389)) (BT.node (BT.leaf 14913308910766102882866430032) (BT.leaf 66201799859631505669382608061988864))) (BT.node (BT.node (BT.leaf 353086986266891769250706717038215185) (BT.leaf 186924613239575685217070149114396801)) (BT.node (BT.leaf 353086968868031373356827294285692952) (BT.leaf 190818818484619951819450750838243328)))) (BT.node (BT.node (BT.node (BT.leaf 232491560542214719778324480) (BT.leaf 974348175091969508363776662609920)) (BT.node (BT.leaf 235196024615260391936) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 353086986249371789454581653865365521) (BT.leaf 187898168883030983141766207505604737)) (BT.node (BT.leaf 353086968838422356725484823712631320) (BT.leaf 186924595811106048871391024772022272)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 415398981535611858728604405237547008) (BT.leaf 885804215301675634688)) (BT.node (BT.leaf 258600743640539573024295176111360) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 415444617038784849983810749419487232) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 996933732766566651307532718331396096) (BT.leaf 59421878349780635251334205445)) (BT.node (BT.leaf 997164385753930724722943246626456912) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 342701833619596867555996464333324305) (BT.leaf 20523334787102299469027364993)) (BT.node (BT.leaf 342945202041130193493748223790286104) (BT.leaf 29623407551248323405938688)))) (BT.node (BT.node (BT.node (BT.leaf 73523734813292668186562773647360) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 342762680830873731011926842222444561) (BT.leaf 20505799752303481899477762177)) (BT.node (BT.leaf 342701813096262968356940879866626072) (BT.leaf 0))))))
private def row44 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 61084913298553145364567029710848))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 830767777304435222058473877221146624)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 415444616957220130327923826429526016))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 165056164839319997752803328))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 203616377661843816474515131596800)) (BT.node (BT.leaf 692295684050268976013351447429120) (BT.leaf 1343868092568169215753399243374592))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 830970321461609133265785663556681864)) (BT.node (BT.leaf 692337938425516146494882101592200) (BT.leaf 832111407712515848480366772321779848)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 415384540964411537394675436067234338)) (BT.node (BT.leaf 692316729672551475064715752776226) (BT.leaf 416727637820977289191328737809932834))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 195996667465479496192)) (BT.node (BT.leaf 692295849105795091152226551603712) (BT.leaf 1343868257624334054228972020179456)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 61084995826635563757928435417088))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 830767777140342419981660317884088320)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 415444617038784849983810749419487232))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 203616377661665113630649552539904)) (BT.node (BT.leaf 82528703848750884165062912) (BT.leaf 1343868175096251634991185630662912))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 830970321461608937269119228869349768)) (BT.node (BT.leaf 42090283083817848063173595528) (BT.leaf 832111407548423046404397637960733064)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 415384540964411358691830539696013346)) (BT.node (BT.leaf 21127187623585296840846802978) (BT.leaf 416727637902542008848060085781463074))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 1343868092568169215753399243374592))))))
private def row45 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 61084913298553145364567029710848))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 5281796905896367641657868336) (BT.leaf 830767735050059974887951664308813872)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 10522571499613167457551798464) (BT.leaf 415444595911597165293712235336585408))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 20632019897744262955008000) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 203616377661843816474515131596800)) (BT.node (BT.leaf 692310597585853333256593603608656) (BT.leaf 1343883006103753572996641399554128))) (BT.node (BT.node (BT.leaf 24855514851276951755163828241) (BT.leaf 830970346317123984542550500311040000)) (BT.node (BT.leaf 692303140931397950226043148484632) (BT.leaf 832111372915021730283985780615725080)))) (BT.node (BT.node (BT.node (BT.leaf 49517982312235410359247193156) (BT.leaf 415384590482390713659667891670220800)) (BT.node (BT.leaf 692306883652435576985369677152834) (BT.leaf 416727627974955291682288201923314242))) (BT.node (BT.node (BT.leaf 2952199803698719900672) (BT.leaf 0)) (BT.node (BT.leaf 692295713177863058389977853608448) (BT.leaf 1343868121694508160601664166052352)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 977358654040003195868918061244416) (BT.leaf 61104843386307780608))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 51926776798554688396845987693330432) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 26935050517244115919635186538512384) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 3257862236770259337446338433943552) (BT.leaf 194183715541615052786237440)) (BT.node (BT.leaf 733033858554406969609689352995152) (BT.leaf 14898973029410172829704487248))) (BT.node (BT.node (BT.leaf 55168154121932543553136546315012113) (BT.leaf 0)) (BT.node (BT.leaf 52655994972741118036508573568106776) (BT.leaf 7427811458427084093448552728)))) (BT.node (BT.node (BT.node (BT.leaf 25974160798676420819473417013559364) (BT.leaf 0)) (BT.node (BT.leaf 26694514437238459318484481519714370) (BT.leaf 11184981683074621694321688642))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 733018959582637740997104434675712) (BT.leaf 0))))))
private def row46 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 61084913298553145364567029710848))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 25962435030624309678369274083868675)) (BT.node (BT.leaf 0) (BT.leaf 42254375247170522212915675139)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 52166357500592096330392351983797516)) (BT.node (BT.leaf 0) (BT.leaf 21045622965034211591092962572))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 41264038690980651463606272)) (BT.node (BT.leaf 0) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 62511178680079776223531651077639173)) (BT.node (BT.leaf 692295684050268976013351447429120) (BT.leaf 63651430394986101622810535189416965))) (BT.node (BT.node (BT.leaf 353086961410470223609043165361864721) (BT.leaf 187127412479190840747097853786197121)) (BT.node (BT.leaf 353765830561268314794221771964809216) (BT.leaf 188261368195471272124852172438506625)))) (BT.node (BT.node (BT.node (BT.leaf 708910780466833184657804620147475524) (BT.leaf 125102694716948831151832972145599524)) (BT.node (BT.leaf 706155087563884952160798301755539456) (BT.leaf 124620374709185932610331018504315940))) (BT.node (BT.node (BT.leaf 2769182777462605454884508031665152) (BT.leaf 488679347652207833250310928868352)) (BT.node (BT.leaf 0) (BT.leaf 1220079254972586402816)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 222081518061983894016)) (BT.node (BT.leaf 0) (BT.leaf 61084995826574458914542141049344))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 25962445553194923470657961873899520)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 52166362782389224308212019492814848)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 2518557176931363096576) (BT.leaf 62511178680080035342655256169814021)) (BT.node (BT.leaf 82528086459248367917596672) (BT.leaf 63651430477512961656950202341791749))) (BT.node (BT.node (BT.leaf 10522573122932275443526567953) (BT.leaf 187127423001761710563398065663776897)) (BT.node (BT.leaf 0) (BT.leaf 188261325941094804875078491680282753)))) (BT.node (BT.node (BT.node (BT.leaf 5281796905896464399022424132) (BT.leaf 125102699998745996167271235370614820)) (BT.node (BT.leaf 0) (BT.leaf 124620353663561806296705614709522468))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 488679306388425166294236159541248)) (BT.node (BT.leaf 0) (BT.leaf 0))))))
private def row47 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 61084913298553145364567029710848))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 25962435030624309678369274083868675)) (BT.node (BT.leaf 5281796905896367641657868336) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 52166357500592096330392351983797516)) (BT.node (BT.leaf 10522571499613167457551798464) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 82528082473280985135841280) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 62511178680079776223531651077639173)) (BT.node (BT.leaf 692310597585853333256593603608656) (BT.leaf 63651445308521685980053777334403072))) (BT.node (BT.node (BT.leaf 353086986266891769250706717038215185) (BT.leaf 187127437335612386388573610886433921)) (BT.node (BT.leaf 353765795763547523006776014679621656) (BT.leaf 188261333397750480337293386220306432)))) (BT.node (BT.node (BT.node (BT.leaf 708910830216929268094281836220400708) (BT.leaf 125102744467041763918143100837045284)) (BT.node (BT.leaf 706155077659836410756274810576192066) (BT.leaf 124620364805135494895097153765507072))) (BT.node (BT.node (BT.leaf 2769182816302303663611025199088640) (BT.leaf 488679386488762716711901204718592)) (BT.node (BT.leaf 668838627725935919616) (BT.leaf 0)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 222081518061983894016)) (BT.node (BT.leaf 977358654040003195868918061244416) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 415398981535611858728604405237547008) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 834661762263852341760873397554774016) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 1000178918496581568270731760156313600) (BT.leaf 59615306039926526898611951621)) (BT.node (BT.leaf 997654015841960222833399169527415120) (BT.leaf 43691336465202591666536448))) (BT.node (BT.node (BT.leaf 345947019059469573111935320480319505) (BT.leaf 20426620276217055588258945153)) (BT.node (BT.leaf 343421759409030083618275413228290328) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 672435442175386198491021890244051012) (BT.leaf 40079517697683827417918472228)) (BT.node (BT.leaf 669809146964843286898772424393818178) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 2626651271837785232943457687830528) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))))))
private def row48 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 1000166241989823707339307532184190976)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 996933732766566651307532718331396096))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 3257862236770259337446338433943552)) (BT.node (BT.leaf 2518557176931363096576) (BT.leaf 1000178918496581568270731760156313600))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 1000166241989823707339307532184190976)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 996933732766566651307532718331396096))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 3257862236770259337446338433943552)) (BT.node (BT.leaf 2518557176931363096576) (BT.leaf 1000178918496581568270731760156313600)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 1000166241989823707339307532184190976)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 996933732766566651307532718331396096))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 3257862236770259337446338433943552)) (BT.node (BT.leaf 2518557176931363096576) (BT.leaf 1000178918496581568270731760156313600))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 1000166241989823707339307532184190976)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 996933732766566651307532718331396096))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 3257862236770259337446338433943552)) (BT.node (BT.leaf 2518557176931363096576) (BT.leaf 1000178918496581568270731760156313600))))))
private def row49 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 314819681334426873856) (BT.leaf 1000166241989821188782333701246693376)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 888902498816596398080) (BT.leaf 996933732766567540209862652518748160))) (BT.node (BT.node (BT.leaf 1481504221724327088384) (BT.leaf 3257862236771740841668062750965760)) (BT.node (BT.leaf 444451266517299369984) (BT.leaf 1000178918496579494164821346092587008))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 3725909690871915674477801482) (BT.leaf 1000166182375271171945687061742235658)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 3713867344982567549454516234) (BT.leaf 996933673344689190433449525835202570))) (BT.node (BT.node (BT.leaf 12137957603403595829547264) (BT.leaf 3257862042588025304275134867046400)) (BT.node (BT.leaf 3725957044171197080130820106) (BT.leaf 1000178858881273898693783089682323466)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 62510386398454763066286556815818757) (BT.leaf 59614550016836646639756115973)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 62308354584043959630883569044312069) (BT.leaf 59421878349780635251334205445))) (BT.node (BT.node (BT.leaf 203616377661665113630649552539904) (BT.leaf 194183715541615052786237440)) (BT.node (BT.leaf 62511178680080035342655256169814021) (BT.leaf 59615306039926526898611951621))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 62510390124364139118520896615088128) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 62308358297910415706730177251770368) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 203616389798141208590396152680704) (BT.leaf 0)) (BT.node (BT.leaf 62511182406036635058363694098946048) (BT.leaf 444451266517299369984))))))
private def row50 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 102362792069727020038440400126720)) (BT.node (BT.leaf 0) (BT.leaf 996922006997818148502980862295606016)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 243785070587113034565233058055424)) (BT.node (BT.leaf 0) (BT.leaf 997164445189559720256721525177386240))) (BT.node (BT.node (BT.leaf 1384591450627360218414693831741696) (BT.leaf 733019003273308350925426154111232)) (BT.node (BT.leaf 1384591450629878775591625184772096) (BT.leaf 997654075263084617284210847876481280))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 249331661263791284476979488172802976)) (BT.node (BT.leaf 0) (BT.leaf 59421181062862811804607710112)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 249230645365015019158941836444500128)) (BT.node (BT.leaf 0) (BT.leaf 59435628995533778279406567584))) (BT.node (BT.node (BT.leaf 1384591368099286023313267174215936) (BT.leaf 249963268212945036979917743053701536)) (BT.node (BT.leaf 1384591368101792330698481935056896) (BT.leaf 733078424397702816092329171059104)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 102377647294157240890884175888464)) (BT.node (BT.leaf 0) (BT.leaf 996921947576637085654524281500139600)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 243799911360474623790365431301456)) (BT.node (BT.leaf 0) (BT.leaf 997164385753930724722943246626456912))) (BT.node (BT.node (BT.leaf 82528703848750884165062912) (BT.leaf 733033858554406969609689352995152)) (BT.node (BT.leaf 82528086459248367917596672) (BT.leaf 997654015841960222833399169527415120))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 249331676119015714683476708136321024)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 249230660205788380748166967962107904)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 629639294232839655680) (BT.leaf 249963283068226135584246781584703744)) (BT.node (BT.leaf 0) (BT.leaf 733019003273308350925426154111232))))))
private def row51 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 102362792069727020038440400126720)) (BT.node (BT.leaf 314819681334426873856) (BT.leaf 996922006997815629946007031354753024)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 243785070587113034565233058055424)) (BT.node (BT.leaf 888902498816596398080) (BT.leaf 997164445189560609159051459359145984))) (BT.node (BT.node (BT.leaf 1384591450628841776679616907383040) (BT.leaf 733019003274789909190349229752576)) (BT.node (BT.leaf 1384591450627804723724409879664640) (BT.leaf 997654075263082543232343632561307648))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 97620764852938824828846080) (BT.leaf 249331661257689984521584386034893728)) (BT.node (BT.leaf 3714727125834641348057116682) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 232491560542214719778324480) (BT.leaf 249230645350484311348727844941660320)) (BT.node (BT.leaf 3945933875222168319084724234) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 1384591448201544360212393427538176) (BT.leaf 249963268169255180334871989675196832)) (BT.node (BT.leaf 1384595162020624442822027768240138) (BT.leaf 733018959582416391876975507013632)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 1637804575496126803822458540392448) (BT.leaf 14861325100522847553580105808)) (BT.node (BT.leaf 62322774109620671558443611869675525) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 3900560896905803688378273342947328) (BT.leaf 14855307625076875795523175760)) (BT.node (BT.leaf 66201784946319052263763903493722117) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 1343868175096251634991185630662912) (BT.leaf 14898973029410172829704487248)) (BT.node (BT.leaf 63651430477512961656950202341791749) (BT.leaf 43691336465202591666536448))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 17199484369066970831226216069988352) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 15583229757438442815338809143590912) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 16920759676728466567306232332357888) (BT.leaf 1222240982922577412352)) (BT.node (BT.leaf 1343868172667731976696614601889792) (BT.leaf 0))))))
private def row52 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 15577129188561222242091396149280768))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 3245423414516626855663742803247104)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 51923367821034557652863485518807040)) (BT.node (BT.leaf 176539450591517496019735850763943936) (BT.leaf 342701833522882797067769436017000448))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 55168157410210772904933397740685312)) (BT.node (BT.leaf 176539450591520014576743899717994496) (BT.leaf 345947019252897714030968477841917952))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 17199484272367067499868708851941376))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 193442308075902678448734208)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 1622992003978415001474283539014178)) (BT.node (BT.leaf 176539440068948136280672339234923042) (BT.leaf 344324426291176185118562827886404130))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 3288278229351796855452205090)) (BT.node (BT.leaf 176539440068946891701889351440400418) (BT.leaf 342701833716310938044223492654104610)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 15577129285261125630869802642833408))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 3245423221074318837181963630018560)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 51923364822898525008577636033757201)) (BT.node (BT.leaf 10522570619075016578320957457) (BT.leaf 342701833619596867555996464333324305))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 55168154121932543553136546315012113)) (BT.node (BT.leaf 10522573122932275443526567953) (BT.leaf 345947019059469573111935320480319505))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 17199484369066970831226216069988352))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 1622989005842382357188430027432448)) (BT.node (BT.leaf 1259278532171542962688) (BT.leaf 344324426387890255549368956927222272))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 342701833522882797067769436017000448))))))
private def row53 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 15577129188561222242091396149280768))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 314819681334426873856) (BT.leaf 3245423414514108298633617729400832)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 51923367821034557652863485518807040)) (BT.node (BT.leaf 176539450591518384935726701530337472) (BT.leaf 342701833522883685983760286783393984))) (BT.node (BT.node (BT.leaf 1481504221724327088384) (BT.leaf 55168157410212254409061298497126400)) (BT.node (BT.leaf 176539450591517940484494402233309376) (BT.leaf 345947019252895639938550097948186816))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 14855507772209824622488633424) (BT.leaf 17199483343896616519507284659847248))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 12315933017088414292377600) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 49517982312235410359247193156) (BT.leaf 1622988909107656457179039730237440)) (BT.node (BT.leaf 176539451210521239776112642540716610) (BT.leaf 344324405864555764764927065546834498))) (BT.node (BT.node (BT.leaf 49529690829611445248811139140) (BT.leaf 0)) (BT.node (BT.leaf 176539451222609832160097750643900482) (BT.leaf 342701813096262965318699981251018818)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 249234052161472413317196660422475936) (BT.leaf 1025169095033208840040480928))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 206627047837514996716141535035392) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 830773835618573573286137938537873544) (BT.leaf 96737688975835747361751040)) (BT.node (BT.leaf 186924598905725639175082020819849345) (BT.leaf 20523334787102299469027364993))) (BT.node (BT.node (BT.leaf 830970321461608937269119228869349768) (BT.leaf 0)) (BT.node (BT.leaf 187127423001761710563398065663776897) (BT.leaf 20426620276217055588258945153))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 249331676119015714683476708136321024) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 107750307441817915829937267557376) (BT.leaf 0)) (BT.node (BT.leaf 187026011578791381462283144239661568) (BT.leaf 666677002429964370432))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 186924599524727827335237949842259968) (BT.leaf 0))))))
private def row54 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 15577129188561222242091396149280768))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 102362792069727020038440400126720)) (BT.node (BT.leaf 0) (BT.leaf 2518557030125077201664)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 52166756750785487533326402832368908)) (BT.node (BT.leaf 176539450591517496019735850763943936) (BT.leaf 342945222452633726948232353330562316))) (BT.node (BT.node (BT.leaf 1384591450627360218414693831741696) (BT.leaf 52655990683471682849686595928424716)) (BT.node (BT.leaf 177917307647932261175419222460727296) (BT.leaf 343421779878564579890345249817592076))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 62510386398454448246605480086998021)) (BT.node (BT.leaf 0) (BT.leaf 928470450980361424192146437))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 6101299955395979737300992)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 708910780466833184657804620147475524) (BT.leaf 125102301685516894377840852003529764)) (BT.node (BT.leaf 2759754584860624088292218342735872) (BT.leaf 497018704580177927184018051507236))) (BT.node (BT.node (BT.leaf 706157760275787529914632208261382212) (BT.leaf 124617979957227811973379923535527972)) (BT.node (BT.leaf 0) (BT.leaf 20469531977715043023737389092)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 3725909376052300310752526346)) (BT.node (BT.leaf 0) (BT.leaf 15577128260092030597660962615721994))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 102362785969056718267633819975680)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 42254375247170593683407110280) (BT.leaf 52166761098082734867567000139597080)) (BT.node (BT.leaf 164494196616855120020242432) (BT.leaf 342945202041130193493748223790286104))) (BT.node (BT.node (BT.leaf 42090283083817848063173595528) (BT.leaf 52655994972741118036508573568106776)) (BT.node (BT.leaf 0) (BT.leaf 343421759409030083618275413228290328))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 62510390124364139118520896615088128)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 314819703410560091136) (BT.leaf 125102306032814456531709800212603904)) (BT.node (BT.leaf 0) (BT.leaf 496998293075385136765585628341248))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 124617984246496617506589973143355392)) (BT.node (BT.leaf 0) (BT.leaf 0))))))
private def row55 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 15577129188561222242091396149280768))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 102362792069727020038440400126720)) (BT.node (BT.leaf 314819681334426873856) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 52166756750785487533326402832368908)) (BT.node (BT.leaf 176539450591518384935726701530337472) (BT.leaf 342945222452634615864223204091363328))) (BT.node (BT.node (BT.leaf 1384591450628841776679616907383040) (BT.leaf 52655990683473164407857692020932876)) (BT.node (BT.leaf 177917307647930187069658929324103872) (BT.leaf 343421779878562505784416070839304192))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 62510386398454448246605480086998021)) (BT.node (BT.leaf 14855507772209824622488633424) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 97620764852938824828846080) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 708910830216929268094281836220400708) (BT.leaf 125102298576139039833228113380451364)) (BT.node (BT.leaf 2759765958547481490976809371583042) (BT.leaf 496998263452644279408191789334528))) (BT.node (BT.node (BT.leaf 706157809873489883927216580314857540) (BT.leaf 124617976818686381375263834458095652)) (BT.node (BT.leaf 11221249457663014389010661442) (BT.leaf 0)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 3725909376052300310752526346)) (BT.node (BT.leaf 249234052161472413317196660422475936) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 1637804575496126803822458540392448) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 834668100516853482952991646421352584) (BT.leaf 7456681620564599896688297240)) (BT.node (BT.leaf 190818811191549451994602896709800065) (BT.leaf 29623407551248323405938688))) (BT.node (BT.node (BT.leaf 832111407548423046404397637960733064) (BT.leaf 7427811458427084093448552728)) (BT.node (BT.leaf 188261325941094804875078491680282753) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 1000166241989823707339307532184190976) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 672429103922762846640051504330064896) (BT.leaf 2388925454876464653312)) (BT.node (BT.leaf 2618332470836175354667475497271808) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 669811563733596648668171313686249472) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))))))
private def row56 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 15637738736497300376147427682418688))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 26062897894162167293579046137364480)) (BT.node (BT.leaf 88613852840151368798168756867039232) (BT.leaf 672422765669383916174339390344003584)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 73523739195648957944960483590144))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 25974162346857140774660274282596352)) (BT.node (BT.leaf 88613852840151053978690522865764352) (BT.leaf 672435442176141777105763618316126208))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 15583229760687431216761613662027776))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 107751854489169982682074095812744)) (BT.node (BT.leaf 88613847558354462901928661652603016) (BT.leaf 672429103922385057366457639210582152)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 4382356357312395543052288))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 1548180720022740851679594632)) (BT.node (BT.leaf 88613847558354148082226127265892488) (BT.leaf 672422765670139494856635116249188488)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 15637738733248312042278620997091328))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 26062896347114815294280903719666756)) (BT.node (BT.leaf 5281797220715943509197079620) (BT.leaf 672422765669761705515487253296596036)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 73523734813292668186562773647360))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 25974160798676420819473417013559364)) (BT.node (BT.leaf 5281796905896464399022424132) (BT.leaf 672435442175386198491021890244051012))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 15583229757438442815338809143590912))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 107750307441817915829937267557376)) (BT.node (BT.leaf 314819703410560091136) (BT.leaf 672429103922762846640051504330064896)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 672422765669383916174339390344003584))))))
private def row57 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 15637738736497300376147427682418688))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 26062897894162167293579046137364480)) (BT.node (BT.leaf 88613852840151368798221740392067120) (BT.leaf 672422765669383916174392373869031472)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 888902498816596398080) (BT.leaf 73523739195593401389839549485056))) (BT.node (BT.node (BT.leaf 1481504221724327088384) (BT.leaf 25974162346857048180740240063856640)) (BT.node (BT.leaf 88613852840151498429806923264563248) (BT.leaf 672435442176139388180224853350553648))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 14913308910766102882866430032) (BT.leaf 15583228828605624293807750901661776))) (BT.node (BT.node (BT.leaf 24855514851276951755163828241) (BT.leaf 107750301019491778059507796541440)) (BT.node (BT.leaf 88613855015008918284926431145504792) (BT.leaf 672429063842867359682621630081937432)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 58075666467910233725337600) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 24758849485114774840965861649) (BT.leaf 0)) (BT.node (BT.leaf 88613855015056271584141866096924696) (BT.leaf 672422725589863829565123325367162904)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 250203804870647006349813438463647904) (BT.leaf 928832874145414997056987296))) (BT.node (BT.node (BT.leaf 417006341451078343916356176319619618) (BT.leaf 6422418799509375696240640)) (BT.node (BT.leaf 125101907717120723890902793714672676) (BT.leaf 40079897875950416669996753956)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 974347942601308268867008711360512) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 415384540964411358691830539696013346) (BT.leaf 0)) (BT.node (BT.leaf 125102699998745996167271235370614820) (BT.leaf 40079517697683827417918472228))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 249230660205788380748166967962107904) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 1622989005842382357188430027432448) (BT.leaf 0)) (BT.node (BT.leaf 125102306032814456531709800212603904) (BT.leaf 2388925454876464653312)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 125101909891978403009179421459349504) (BT.leaf 0))))))
private def row58 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 15637738736497300376147427682418688))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 26063848632169006866802304128058115)) (BT.node (BT.leaf 88613852840151368798168756867039232) (BT.leaf 672423716407390755747562648334697219)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 243785070587113034565233058055424)) (BT.node (BT.leaf 0) (BT.leaf 55556555120939697408))) (BT.node (BT.node (BT.leaf 1384591450627360218414693831741696) (BT.leaf 26694504843372588197689289882042627)) (BT.node (BT.leaf 88274439371709327543826220478103552) (BT.leaf 669809186888581938672427523626860803))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 62308354584043075051840394729488389)) (BT.node (BT.leaf 0) (BT.leaf 932081806922953862771507205))) (BT.node (BT.node (BT.leaf 353086961410470223609043165361864721) (BT.leaf 187026001984698836763839627482235777)) (BT.node (BT.leaf 355575993364331960984145800200192) (BT.leaf 2618372394348153550580282017579905)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 14530722533888548260544512)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 354455390233416592328902310073733393) (BT.leaf 187652855244101733406522269713334657)) (BT.node (BT.leaf 0) (BT.leaf 39923738651787015780418224513)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 3713867562884713155431238154)) (BT.node (BT.leaf 0) (BT.leaf 15637737804415437896863623940147722))) (BT.node (BT.node (BT.leaf 21045624164110012554116342306) (BT.leaf 26063858226261551578737855055479362)) (BT.node (BT.leaf 21193982038378956395118592) (BT.leaf 672423676483878777565235702967517762)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 243785056056612730556352697466880)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 21127187623585296840846802978) (BT.leaf 26694514437238459318484481519714370)) (BT.node (BT.leaf 0) (BT.leaf 669809146964843286898772424393818178))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 62308358297910415706730177251770368)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 1259278532171542962688) (BT.leaf 187026011578791381462283144239661568)) (BT.node (BT.leaf 0) (BT.leaf 2618332470836175354667475497271808)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 187652864837967604513769132189024256)) (BT.node (BT.leaf 0) (BT.leaf 0))))))
private def row59 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 15637738736497300376147427682418688))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 26063848632169006866802304128058115)) (BT.node (BT.leaf 88613852840151368798221740392067120) (BT.leaf 672423716407390755747615631856369664)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 243785070587113034565233058055424)) (BT.node (BT.leaf 888902498816596398080) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 1384591450628841776679616907383040) (BT.leaf 26694504843372495600391559172948227)) (BT.node (BT.leaf 88274439371709772048985815608989744) (BT.leaf 669809186888579549743511058134335488))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 62308354584043075051840394729488389)) (BT.node (BT.leaf 14913308910766102882866430032) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 353086986266891769250706717038215185) (BT.leaf 187026000431172490161423450078577537)) (BT.node (BT.leaf 355583450925481708692681020157976) (BT.leaf 2618332314773787468949630985699328)))) (BT.node (BT.node (BT.node (BT.leaf 232491560542214719778324480) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 354455415072319638832847319877030161) (BT.leaf 187652853652985254762360253473390977)) (BT.node (BT.leaf 7427952354640586163470997528) (BT.leaf 0)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 3713867562884713155431238154)) (BT.node (BT.leaf 250203804870647006349813438463647904) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 417021574303905246779397797106950690) (BT.leaf 11147618983912126310737199682)) (BT.node (BT.leaf 125117114263720223966103424793060388) (BT.leaf 156064776828061220578787328)))) (BT.node (BT.node (BT.node (BT.leaf 3900560896905803688378273342947328) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 416727637902542008848060085781463074) (BT.leaf 11184981683074621694321688642)) (BT.node (BT.leaf 124620353663561806296705614709522468) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 996933732766566651307532718331396096) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 344324426387890255549368956927222272) (BT.leaf 666677002429964370432)) (BT.node (BT.leaf 496998293075385136765585628341248) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 344030252202940608275243409013211136) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))))))
private def row60 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 15637976420999010269456553650159616))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 26062897894162167293579046137364480)) (BT.node (BT.leaf 88613852840151368798168756867039232) (BT.leaf 672423003353885626067648516311744512)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 51923367821034557652863485518807040)) (BT.node (BT.leaf 176539450591517496019735850763943936) (BT.leaf 342762680755320585095134593517879296))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 92594013857779320832)) (BT.node (BT.leaf 346147862656840054603673466603520) (BT.leaf 2626651428398410517218065820190720))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 203616377661843816474515131596800)) (BT.node (BT.leaf 692295684050268976013351447429120) (BT.leaf 16920759600268626339845385863823360))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 1553469678204809484702056584)) (BT.node (BT.leaf 88271740352617555902260791344365704) (BT.leaf 669811563889250579641777324049039496)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 3094873894514713147452957218)) (BT.node (BT.leaf 177227695116708296164451155036873250) (BT.leaf 344030252127387462412494359060554274))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 156560625338317806873083904)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 12136482584365721463029760)) (BT.node (BT.leaf 41264040786843452974301184) (BT.leaf 15637976497458850550960598867247104))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 26062896340692396494772261019993156)) (BT.node (BT.leaf 5261406041027503138529100868) (BT.leaf 672423003198231695148085704703099972)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 51923364726160848330383621160566801)) (BT.node (BT.leaf 10563593811792648420852891665) (BT.leaf 342762680830873731011926842222444561))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 2626651271837785232943457687830528))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 203616389798141208590396152680704)) (BT.node (BT.leaf 629639294232839655680) (BT.leaf 16920759676728466567306232332357888))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 669811563733596648668171313686249472)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 344030252202940608275243409013211136))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))))))
private def row61 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 15637976420999010269456553650159616))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 26062897894162167293579046137364480)) (BT.node (BT.leaf 88613852840151368798221740392067120) (BT.leaf 672423003353885626067645204844785712)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 51923367821034557652863485518807040)) (BT.node (BT.leaf 176539450591518384935726701530337472) (BT.leaf 342762680755320529537885165350572224))) (BT.node (BT.node (BT.leaf 1481504221724327088384) (BT.leaf 0)) (BT.node (BT.leaf 346147862657284519380990444443648) (BT.leaf 2626651428396021590816110356731904))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 203616377661843816474515131596800)) (BT.node (BT.leaf 692310597585853333256593603608656) (BT.leaf 16920758668172652317517683240255568))) (BT.node (BT.node (BT.leaf 24855514851276951755163828241) (BT.leaf 0)) (BT.node (BT.leaf 88271747809498684876511072879902744) (BT.leaf 669811523809718714858455103260852248)))) (BT.node (BT.node (BT.node (BT.leaf 49517982312235410359247193156) (BT.leaf 0)) (BT.node (BT.leaf 177227706316311093418271267805479490) (BT.leaf 344030231697139633730993832528462402))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 29127558202477731511271424) (BT.leaf 0)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 12136482584365721463029760)) (BT.node (BT.leaf 250207607863711731824861234960834720) (BT.leaf 1008555869861084487506501792))) (BT.node (BT.node (BT.leaf 417006341451078343916356176319619618) (BT.leaf 0)) (BT.node (BT.leaf 125105710648530228890667206351791140) (BT.leaf 39923880322789946119075931172)))) (BT.node (BT.node (BT.node (BT.leaf 830773835618573573286137938537873544) (BT.leaf 0)) (BT.node (BT.leaf 187898154607724116992120024408916097) (BT.leaf 20505799752303481899477762177))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 488679306388425166294236159541248) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 3257862236770259337446338433943552) (BT.leaf 0)) (BT.node (BT.leaf 249963283068226135584246781584703744) (BT.leaf 1222240982922577412352))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 124617984246496617506589973143355392) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 187652864837967604513769132189024256) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))))))
private def row62 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 15637976420999010269456553650159616))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 26063848632169006866802304128058115)) (BT.node (BT.leaf 88613852840151368798168756867039232) (BT.leaf 672422765669383916174342701814317827)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 52166756750785487533326402832368908)) (BT.node (BT.leaf 176539450591517496019735850763943936) (BT.leaf 342701833522882852625018864189900044))) (BT.node (BT.node (BT.leaf 1384591450627360218414693831741696) (BT.leaf 733019003273400948316983846338816)) (BT.node (BT.leaf 0) (BT.leaf 2388925557530484113664))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 62511178680079776223531651077639173)) (BT.node (BT.leaf 692295684050268976013351447429120) (BT.leaf 1343869024664143238081101878135813))) (BT.node (BT.node (BT.leaf 353086961410470223609043165361864721) (BT.leaf 186924589936680486178010569417818241)) (BT.node (BT.leaf 0) (BT.leaf 40079517697683873598969872513)))) (BT.node (BT.node (BT.node (BT.leaf 708910780466833184657804620147475524) (BT.leaf 125101905544704508389686627159516196)) (BT.node (BT.leaf 0) (BT.leaf 20426621051006483856894207012))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 43691337303716597266907136)) (BT.node (BT.leaf 0) (BT.leaf 0)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 3725956821801448624815344138)) (BT.node (BT.leaf 41264040786843452974301184) (BT.leaf 15637975569003765746689873030154762))) (BT.node (BT.node (BT.leaf 21045624164110012554116342306) (BT.leaf 26063858220216922120389976249090626)) (BT.node (BT.leaf 0) (BT.leaf 672422725589863829565123506460443202)))) (BT.node (BT.node (BT.node (BT.leaf 42254375247170593683407110280) (BT.leaf 52166761098059345119472205099696152)) (BT.node (BT.leaf 0) (BT.leaf 342701813096262968356940879866626072))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 733018959582637740997104434675712)) (BT.node (BT.leaf 0) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 2518557176931363096576) (BT.leaf 62511182406036635058363694098946048)) (BT.node (BT.leaf 0) (BT.leaf 1343868172667731976696614601889792))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 186924599524727827335237949842259968)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 125101909891978403009179421459349504)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))))))
private def row63 : BT ℕ := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 15637976420999010269456553650159616))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 26063848632169006866802304128058115)) (BT.node (BT.leaf 88613852840151368798221740392067120) (BT.leaf 672422765669383916174339390344003584)))) (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 52166756750785487533326402832368908)) (BT.node (BT.leaf 176539450591518384935726701530337472) (BT.leaf 342701833522882797067769436017000448))) (BT.node (BT.node (BT.leaf 1384591450628841776679616907383040) (BT.leaf 733019003273308350925426154111232)) (BT.node (BT.leaf 444451266517299369984) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 62511178680079776223531651077639173)) (BT.node (BT.leaf 692310597585853333256593603608656) (BT.leaf 1343868092568169215753399243374592))) (BT.node (BT.node (BT.leaf 353086986266891769250706717038215185) (BT.leaf 186924588383154139575406597438046337)) (BT.node (BT.leaf 7456654455383072332411306008) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 708910830216929268094281836220400708) (BT.leaf 125101902435323503174906801154958372)) (BT.node (BT.leaf 11141574354453553398562177602) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 80100785056813761655996416) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 0) (BT.leaf 3725956821801448624815344138)) (BT.node (BT.leaf 250207607863711731824861234960834720) (BT.leaf 80100785056813761655996416))) (BT.node (BT.node (BT.leaf 417021574303905246779397797106950690) (BT.leaf 11141574354453553398562177602)) (BT.node (BT.leaf 125101902435323503174906801154958372) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 834668100516853482952991646421352584) (BT.leaf 7456654455383072332411306008)) (BT.node (BT.leaf 186924588383154139575406597438046337) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 1343868092568169215753399243374592) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 1000178918496581568270731760156313600) (BT.leaf 444451266517299369984)) (BT.node (BT.leaf 733019003273308350925426154111232) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 342701833522882797067769436017000448) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0)))) (BT.node (BT.node (BT.node (BT.leaf 672422765669383916174339390344003584) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))) (BT.node (BT.node (BT.leaf 0) (BT.leaf 0)) (BT.node (BT.leaf 0) (BT.leaf 0))))))

private def killTree : BT (BT ℕ) := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf row0) (BT.leaf row1)) (BT.node (BT.leaf row2) (BT.leaf row3))) (BT.node (BT.node (BT.leaf row4) (BT.leaf row5)) (BT.node (BT.leaf row6) (BT.leaf row7)))) (BT.node (BT.node (BT.node (BT.leaf row8) (BT.leaf row9)) (BT.node (BT.leaf row10) (BT.leaf row11))) (BT.node (BT.node (BT.leaf row12) (BT.leaf row13)) (BT.node (BT.leaf row14) (BT.leaf row15))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf row16) (BT.leaf row17)) (BT.node (BT.leaf row18) (BT.leaf row19))) (BT.node (BT.node (BT.leaf row20) (BT.leaf row21)) (BT.node (BT.leaf row22) (BT.leaf row23)))) (BT.node (BT.node (BT.node (BT.leaf row24) (BT.leaf row25)) (BT.node (BT.leaf row26) (BT.leaf row27))) (BT.node (BT.node (BT.leaf row28) (BT.leaf row29)) (BT.node (BT.leaf row30) (BT.leaf row31)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf row32) (BT.leaf row33)) (BT.node (BT.leaf row34) (BT.leaf row35))) (BT.node (BT.node (BT.leaf row36) (BT.leaf row37)) (BT.node (BT.leaf row38) (BT.leaf row39)))) (BT.node (BT.node (BT.node (BT.leaf row40) (BT.leaf row41)) (BT.node (BT.leaf row42) (BT.leaf row43))) (BT.node (BT.node (BT.leaf row44) (BT.leaf row45)) (BT.node (BT.leaf row46) (BT.leaf row47))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf row48) (BT.leaf row49)) (BT.node (BT.leaf row50) (BT.leaf row51))) (BT.node (BT.node (BT.leaf row52) (BT.leaf row53)) (BT.node (BT.leaf row54) (BT.leaf row55)))) (BT.node (BT.node (BT.node (BT.leaf row56) (BT.leaf row57)) (BT.node (BT.leaf row58) (BT.leaf row59))) (BT.node (BT.node (BT.leaf row60) (BT.leaf row61)) (BT.node (BT.leaf row62) (BT.leaf row63))))))

private def killMask (a b : ℕ) : ℕ := (killTree.get 32 a).get 32 b

private abbrev OPair := (Fin 6 × Fin 6) × (Fin 6 × Fin 6) × (Fin 6 × Fin 6)

private def orientedList : List OPair := [
  ((0, 1), (2, 3), (4, 5)),
  ((0, 1), (2, 3), (5, 4)),
  ((0, 1), (3, 2), (4, 5)),
  ((0, 1), (3, 2), (5, 4)),
  ((1, 0), (2, 3), (4, 5)),
  ((1, 0), (2, 3), (5, 4)),
  ((1, 0), (3, 2), (4, 5)),
  ((1, 0), (3, 2), (5, 4)),
  ((0, 1), (2, 4), (3, 5)),
  ((0, 1), (2, 4), (5, 3)),
  ((0, 1), (4, 2), (3, 5)),
  ((0, 1), (4, 2), (5, 3)),
  ((1, 0), (2, 4), (3, 5)),
  ((1, 0), (2, 4), (5, 3)),
  ((1, 0), (4, 2), (3, 5)),
  ((1, 0), (4, 2), (5, 3)),
  ((0, 1), (2, 5), (3, 4)),
  ((0, 1), (2, 5), (4, 3)),
  ((0, 1), (5, 2), (3, 4)),
  ((0, 1), (5, 2), (4, 3)),
  ((1, 0), (2, 5), (3, 4)),
  ((1, 0), (2, 5), (4, 3)),
  ((1, 0), (5, 2), (3, 4)),
  ((1, 0), (5, 2), (4, 3)),
  ((0, 2), (1, 3), (4, 5)),
  ((0, 2), (1, 3), (5, 4)),
  ((0, 2), (3, 1), (4, 5)),
  ((0, 2), (3, 1), (5, 4)),
  ((2, 0), (1, 3), (4, 5)),
  ((2, 0), (1, 3), (5, 4)),
  ((2, 0), (3, 1), (4, 5)),
  ((2, 0), (3, 1), (5, 4)),
  ((0, 2), (1, 4), (3, 5)),
  ((0, 2), (1, 4), (5, 3)),
  ((0, 2), (4, 1), (3, 5)),
  ((0, 2), (4, 1), (5, 3)),
  ((2, 0), (1, 4), (3, 5)),
  ((2, 0), (1, 4), (5, 3)),
  ((2, 0), (4, 1), (3, 5)),
  ((2, 0), (4, 1), (5, 3)),
  ((0, 2), (1, 5), (3, 4)),
  ((0, 2), (1, 5), (4, 3)),
  ((0, 2), (5, 1), (3, 4)),
  ((0, 2), (5, 1), (4, 3)),
  ((2, 0), (1, 5), (3, 4)),
  ((2, 0), (1, 5), (4, 3)),
  ((2, 0), (5, 1), (3, 4)),
  ((2, 0), (5, 1), (4, 3)),
  ((0, 3), (1, 2), (4, 5)),
  ((0, 3), (1, 2), (5, 4)),
  ((0, 3), (2, 1), (4, 5)),
  ((0, 3), (2, 1), (5, 4)),
  ((3, 0), (1, 2), (4, 5)),
  ((3, 0), (1, 2), (5, 4)),
  ((3, 0), (2, 1), (4, 5)),
  ((3, 0), (2, 1), (5, 4)),
  ((0, 3), (1, 4), (2, 5)),
  ((0, 3), (1, 4), (5, 2)),
  ((0, 3), (4, 1), (2, 5)),
  ((0, 3), (4, 1), (5, 2)),
  ((3, 0), (1, 4), (2, 5)),
  ((3, 0), (1, 4), (5, 2)),
  ((3, 0), (4, 1), (2, 5)),
  ((3, 0), (4, 1), (5, 2)),
  ((0, 3), (1, 5), (2, 4)),
  ((0, 3), (1, 5), (4, 2)),
  ((0, 3), (5, 1), (2, 4)),
  ((0, 3), (5, 1), (4, 2)),
  ((3, 0), (1, 5), (2, 4)),
  ((3, 0), (1, 5), (4, 2)),
  ((3, 0), (5, 1), (2, 4)),
  ((3, 0), (5, 1), (4, 2)),
  ((0, 4), (1, 2), (3, 5)),
  ((0, 4), (1, 2), (5, 3)),
  ((0, 4), (2, 1), (3, 5)),
  ((0, 4), (2, 1), (5, 3)),
  ((4, 0), (1, 2), (3, 5)),
  ((4, 0), (1, 2), (5, 3)),
  ((4, 0), (2, 1), (3, 5)),
  ((4, 0), (2, 1), (5, 3)),
  ((0, 4), (1, 3), (2, 5)),
  ((0, 4), (1, 3), (5, 2)),
  ((0, 4), (3, 1), (2, 5)),
  ((0, 4), (3, 1), (5, 2)),
  ((4, 0), (1, 3), (2, 5)),
  ((4, 0), (1, 3), (5, 2)),
  ((4, 0), (3, 1), (2, 5)),
  ((4, 0), (3, 1), (5, 2)),
  ((0, 4), (1, 5), (2, 3)),
  ((0, 4), (1, 5), (3, 2)),
  ((0, 4), (5, 1), (2, 3)),
  ((0, 4), (5, 1), (3, 2)),
  ((4, 0), (1, 5), (2, 3)),
  ((4, 0), (1, 5), (3, 2)),
  ((4, 0), (5, 1), (2, 3)),
  ((4, 0), (5, 1), (3, 2)),
  ((0, 5), (1, 2), (3, 4)),
  ((0, 5), (1, 2), (4, 3)),
  ((0, 5), (2, 1), (3, 4)),
  ((0, 5), (2, 1), (4, 3)),
  ((5, 0), (1, 2), (3, 4)),
  ((5, 0), (1, 2), (4, 3)),
  ((5, 0), (2, 1), (3, 4)),
  ((5, 0), (2, 1), (4, 3)),
  ((0, 5), (1, 3), (2, 4)),
  ((0, 5), (1, 3), (4, 2)),
  ((0, 5), (3, 1), (2, 4)),
  ((0, 5), (3, 1), (4, 2)),
  ((5, 0), (1, 3), (2, 4)),
  ((5, 0), (1, 3), (4, 2)),
  ((5, 0), (3, 1), (2, 4)),
  ((5, 0), (3, 1), (4, 2)),
  ((0, 5), (1, 4), (2, 3)),
  ((0, 5), (1, 4), (3, 2)),
  ((0, 5), (4, 1), (2, 3)),
  ((0, 5), (4, 1), (3, 2)),
  ((5, 0), (1, 4), (2, 3)),
  ((5, 0), (1, 4), (3, 2)),
  ((5, 0), (4, 1), (2, 3)),
  ((5, 0), (4, 1), (3, 2))
]

private def canonicalPairs25 : List (ℕ × ℕ × ℕ) := [
  (2, 3, 12), (3, 3, 28), (4, 3, 60), (2, 3, 5), (3, 3, 13), (4, 3, 29), (5, 3, 61), (3, 3, 7), (4, 3, 15), (5, 3, 31), (6, 3, 63), (3, 7, 56), (3, 7, 25), (4, 7, 57), (3, 7, 11), (4, 7, 27), (5, 7, 59), (4, 7, 15), (5, 7, 31), (6, 7, 63), (4, 15, 51), (4, 15, 23), (5, 15, 55), (5, 15, 31), (6, 15, 63)
]

/-! ### Layer 4: SWAR popcount, killMask soundness, and branch-and-bound soundness -/

private def M1 : ℕ := 0x555555555555555555555555555555
private def M2 : ℕ := 0x333333333333333333333333333333
private def M4 : ℕ := 0x0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F
private def M8 : ℕ := 0x010101010101010101010101010101
private def P112 : ℕ := 5192296858534827628530496329220096
private def fullMask : ℕ := 1329227995784915872903807060280344575

private def pop120 (n : ℕ) : ℕ :=
  let a := (n &&& M1) + ((n / 2) &&& M1)
  let b := (a &&& M2) + ((a / 4) &&& M2)
  let c := (b &&& M4) + ((b / 16) &&& M4)
  ((c * M8) / P112) % 256

private def pop6 (n : ℕ) : ℕ :=
  let a := (n &&& 0x15) + ((n / 2) &&& 0x15)
  let b := (a &&& 0x33) + ((a / 4) &&& 0x33)
  (b + b / 16) &&& 0x0F

private def subMask (a b : ℕ) : ℕ := a &&& (fullMask ^^^ b)

private def popByte (b : ℕ) : ℕ :=
  let a := (b &&& 0x55) + ((b / 2) &&& 0x55)
  let c := (a &&& 0x33) + ((a / 4) &&& 0x33)
  (c &&& 0x0F) + ((c / 16) &&& 0x0F)

private def bitSet (m n : ℕ) : Finset ℕ :=
  (Finset.range m).filter (fun k => n.testBit k)

private def bitCard (m n : ℕ) : ℕ := (bitSet m n).card

private lemma popByte_eq_bitCard (b : ℕ) (hb : b < 256) :
    popByte b = bitCard 8 b := by
  have h : ∀ x : Fin 256, popByte x.val = bitCard 8 x.val := by decide +kernel
  exact h ⟨b, hb⟩

private lemma popByte_le_eight (b : ℕ) (hb : b < 256) : popByte b ≤ 8 := by
  rw [popByte_eq_bitCard b hb]
  calc (bitSet 8 b).card ≤ (Finset.range 8).card := Finset.card_filter_le _ _
    _ = 8 := Finset.card_range 8

private lemma testBit_add_256 (a b i : ℕ) (ha : a < 256) :
    (a + 256 * b).testBit i = if i < 8 then a.testBit i else b.testBit (i - 8) := by
  have h256 : (256 : ℕ) = 2 ^ 8 := by norm_num
  rw [h256, Nat.add_comm, Nat.testBit_two_pow_mul_add _ ha]

private lemma land_256 (a b c d : ℕ) (ha : a < 256) (hc : c < 256) :
    (a + 256 * b) &&& (c + 256 * d) = (a &&& c) + 256 * (b &&& d) := by
  have hac : a &&& c < 256 := lt_of_le_of_lt Nat.and_le_left ha
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, testBit_add_256 a b i ha, testBit_add_256 c d i hc,
      testBit_add_256 (a &&& c) (b &&& d) i hac]
  split_ifs <;> simp [Nat.testBit_and]

private def repMask (byte : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => byte + 256 * repMask byte k

private def swarC (k n : ℕ) : ℕ :=
  let a := (n &&& repMask 0x55 k) + ((n / 2) &&& repMask 0x55 k)
  let b := (a &&& repMask 0x33 k) + ((a / 4) &&& repMask 0x33 k)
  (b &&& repMask 0x0F k) + ((b / 16) &&& repMask 0x0F k)

private lemma aux_shift2 : ∀ (lo : Fin 256) (h : Fin 2),
    ((lo.val / 2 + 128 * h.val) &&& 0x55) = (lo.val / 2) &&& 0x55 := by decide +kernel

private lemma aux_a_lt : ∀ (lo : Fin 256),
    (lo.val &&& 0x55) + ((lo.val / 2) &&& 0x55) < 256 := by decide +kernel

private lemma aux_shift4 : ∀ (lo : Fin 256) (h : Fin 4),
    ((lo.val / 4 + 64 * h.val) &&& 0x33) = (lo.val / 4) &&& 0x33 := by decide +kernel

private lemma aux_b_lt : ∀ (lo : Fin 256),
    (lo.val &&& 0x33) + ((lo.val / 4) &&& 0x33) < 256 := by decide +kernel

private lemma aux_shift16 : ∀ (lo : Fin 256) (h : Fin 16),
    ((lo.val / 16 + 16 * h.val) &&& 0x0F) = (lo.val / 16) &&& 0x0F := by decide +kernel

private lemma swarC_succ (k n : ℕ) :
    swarC (k + 1) n = popByte (n % 256) + 256 * swarC k (n / 256) := by
  set lo := n % 256
  set hi := n / 256
  have hlo : lo < 256 := Nat.mod_lt n (by decide)
  have hn : n = lo + 256 * hi := by omega
  have hn2 : n / 2 = (lo / 2 + 128 * (hi % 2)) + 256 * (hi / 2) := by omega
  have hlo2_lt : lo / 2 + 128 * (hi % 2) < 256 := by omega
  have h1 : n &&& repMask 0x55 (k + 1) = (lo &&& 0x55) + 256 * (hi &&& repMask 0x55 k) := by
    rw [hn, repMask, land_256 _ _ _ _ hlo (by decide)]
  have h2 : (n / 2) &&& repMask 0x55 (k + 1) =
      ((lo / 2) &&& 0x55) + 256 * ((hi / 2) &&& repMask 0x55 k) := by
    rw [hn2, repMask, land_256 _ _ _ _ hlo2_lt (by decide),
      aux_shift2 ⟨lo, hlo⟩ ⟨hi % 2, Nat.mod_lt hi (by decide)⟩]
  set alo := (lo &&& 0x55) + ((lo / 2) &&& 0x55)
  set ahi := (hi &&& repMask 0x55 k) + ((hi / 2) &&& repMask 0x55 k)
  have halo : alo < 256 := aux_a_lt ⟨lo, hlo⟩
  have ha_eq : (n &&& repMask 0x55 (k + 1)) + ((n / 2) &&& repMask 0x55 (k + 1)) =
      alo + 256 * ahi := by
    rw [h1, h2]; ring
  have ha4 : (alo + 256 * ahi) / 4 = (alo / 4 + 64 * (ahi % 4)) + 256 * (ahi / 4) := by omega
  have halo4_lt : alo / 4 + 64 * (ahi % 4) < 256 := by omega
  have h3 : (alo + 256 * ahi) &&& repMask 0x33 (k + 1) =
      (alo &&& 0x33) + 256 * (ahi &&& repMask 0x33 k) := by
    rw [repMask, land_256 _ _ _ _ halo (by decide)]
  have h4 : ((alo + 256 * ahi) / 4) &&& repMask 0x33 (k + 1) =
      ((alo / 4) &&& 0x33) + 256 * ((ahi / 4) &&& repMask 0x33 k) := by
    rw [ha4, repMask, land_256 _ _ _ _ halo4_lt (by decide),
      aux_shift4 ⟨alo, halo⟩ ⟨ahi % 4, Nat.mod_lt ahi (by decide)⟩]
  set blo := (alo &&& 0x33) + ((alo / 4) &&& 0x33)
  set bhi := (ahi &&& repMask 0x33 k) + ((ahi / 4) &&& repMask 0x33 k)
  have hblo : blo < 256 := aux_b_lt ⟨alo, halo⟩
  have hb_eq : ((alo + 256 * ahi) &&& repMask 0x33 (k + 1)) +
      (((alo + 256 * ahi) / 4) &&& repMask 0x33 (k + 1)) = blo + 256 * bhi := by
    rw [h3, h4]; ring
  have hb16 : (blo + 256 * bhi) / 16 = (blo / 16 + 16 * (bhi % 16)) + 256 * (bhi / 16) := by omega
  have hblo16_lt : blo / 16 + 16 * (bhi % 16) < 256 := by omega
  have h5 : (blo + 256 * bhi) &&& repMask 0x0F (k + 1) =
      (blo &&& 0x0F) + 256 * (bhi &&& repMask 0x0F k) := by
    rw [repMask, land_256 _ _ _ _ hblo (by decide)]
  have h6 : ((blo + 256 * bhi) / 16) &&& repMask 0x0F (k + 1) =
      ((blo / 16) &&& 0x0F) + 256 * ((bhi / 16) &&& repMask 0x0F k) := by
    rw [hb16, repMask, land_256 _ _ _ _ hblo16_lt (by decide),
      aux_shift16 ⟨blo, hblo⟩ ⟨bhi % 16, Nat.mod_lt bhi (by decide)⟩]
  unfold swarC
  dsimp only
  rw [ha_eq, hb_eq, h5, h6]
  unfold popByte
  dsimp only [alo, blo]
  ring

private lemma swarC_eq_sum (k n : ℕ) :
    swarC k n = ∑ i ∈ Finset.range k, popByte ((n / 256 ^ i) % 256) * 256 ^ i := by
  induction k generalizing n with
  | zero => simp [swarC, repMask]
  | succ k ih =>
    rw [swarC_succ, ih (n / 256), Finset.sum_range_succ']
    simp only [pow_zero, Nat.div_one, mul_one, Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.div_div_eq_div_mul, pow_succ']
    ring

private lemma repMask_one_eq_sum (k : ℕ) :
    repMask 1 k = ∑ i ∈ Finset.range k, (256 : ℕ) ^ i := by
  induction k with
  | zero => simp [repMask]
  | succ k ih =>
    rw [repMask, ih, Finset.sum_range_succ', Finset.mul_sum, add_comm]
    simp only [pow_zero]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ']

private lemma sum_byte_mul_repMask (p : ℕ → ℕ) (hp : ∀ i < 15, p i ≤ 8) :
    ((∑ i ∈ Finset.range 15, p i * 256 ^ i) * (∑ j ∈ Finset.range 15, (256 : ℕ) ^ j) /
      256 ^ 14) % 256 = ∑ i ∈ Finset.range 15, p i := by
  let S : ℕ := ∑ i ∈ Finset.range 15, p i
  have hS : S < 256 := by
    have h1 : S ≤ ∑ _i ∈ Finset.range 15, 8 := Finset.sum_le_sum fun i hi => hp i (Finset.mem_range.mp hi)
    simp at h1; omega
  let low : ℕ := ∑ i ∈ Finset.range 15, ∑ j ∈ (Finset.range 15).filter (fun j => i + j < 14), p i * 256 ^ (i + j)
  let high : ℕ := ∑ i ∈ Finset.range 15, ∑ j ∈ (Finset.range 15).filter (fun j => 15 ≤ i + j), p i * 256 ^ (i + j - 15)
  have hprod :
      (∑ i ∈ Finset.range 15, p i * 256 ^ i) * (∑ j ∈ Finset.range 15, (256 : ℕ) ^ j) =
      low + S * 256 ^ 14 + 256 ^ 15 * high := by
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum, mul_assoc, ← pow_add]
    have hsplit : ∀ i ∈ Finset.range 15,
        (∑ j ∈ Finset.range 15, p i * 256 ^ (i + j)) =
        (∑ j ∈ (Finset.range 15).filter (fun j => i + j < 14), p i * 256 ^ (i + j)) +
        p i * 256 ^ 14 +
        256 ^ 15 * (∑ j ∈ (Finset.range 15).filter (fun j => 15 ≤ i + j), p i * 256 ^ (i + j - 15)) := by
      intro i hi
      have hi15 : i < 15 := Finset.mem_range.mp hi
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range 15) (fun j => i + j < 14)]
      have hmid : (Finset.range 15).filter (fun j => ¬ i + j < 14) =
          insert (14 - i) ((Finset.range 15).filter (fun j => 15 ≤ i + j)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]; omega
      have hnotmem : 14 - i ∉ (Finset.range 15).filter (fun j => 15 ≤ i + j) := by
        simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hmid, Finset.sum_insert hnotmem, show i + (14 - i) = 14 by omega, ← add_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have h15 : 15 ≤ i + j := (Finset.mem_filter.mp hj).2
      have hexp : 256 ^ 15 * 256 ^ (i + j - 15) = 256 ^ (i + j) := by
        rw [← pow_add, Nat.add_sub_of_le h15]
      calc p i * 256 ^ (i + j) = p i * (256 ^ 15 * 256 ^ (i + j - 15)) := by rw [hexp]
        _ = 256 ^ 15 * (p i * 256 ^ (i + j - 15)) := by ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum]
  have hlow : low < 256 ^ 14 := by
    have h1 : low ≤ ∑ i ∈ Finset.range 15, ∑ j ∈ (Finset.range 15).filter (fun j => i + j < 14), 8 * 256 ^ (i + j) := by
      refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j _ => ?_
      exact Nat.mul_le_mul_right _ (hp i (Finset.mem_range.mp hi))
    have h2 : (∑ i ∈ Finset.range 15, ∑ j ∈ (Finset.range 15).filter (fun j => i + j < 14), 8 * 256 ^ (i + j)) < 256 ^ 14 := by
      decide +kernel
    exact lt_of_le_of_lt h1 h2
  rw [hprod]
  have hdiv : (low + S * 256 ^ 14 + 256 ^ 15 * high) / 256 ^ 14 = S + 256 * high := by
    have hrew : low + S * 256 ^ 14 + 256 ^ 15 * high = low + (S + 256 * high) * 256 ^ 14 := by ring
    rw [hrew, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlow, zero_add]
  rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hS]

private lemma bitCard_add_eight (m n : ℕ) :
    bitCard (8 + m) n = bitCard 8 (n % 256) + bitCard m (n / 256) := by
  unfold bitCard bitSet
  have hsplit : Finset.range (8 + m) = Finset.range 8 ∪ (Finset.range m).map (addLeftEmbedding 8) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_map, addLeftEmbedding_apply]
    constructor
    · intro hk
      by_cases h8 : k < 8
      · exact Or.inl h8
      · exact Or.inr ⟨k - 8, by omega, by omega⟩
    · rintro (h | ⟨j, hj, rfl⟩) <;> omega
  have hdisj : Disjoint (Finset.range 8) ((Finset.range m).map (addLeftEmbedding 8)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_range] at hk1
    simp only [Finset.mem_map, addLeftEmbedding_apply] at hk2
    rcases hk2 with ⟨j, _, rfl⟩; omega
  rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  congr 1
  · congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor <;> rintro ⟨hk, ht⟩ <;> refine ⟨hk, ?_⟩
    · rw [show (256 : ℕ) = 2 ^ 8 by norm_num, Nat.testBit_mod_two_pow]; simpa [hk] using ht
    · rw [show (256 : ℕ) = 2 ^ 8 by norm_num, Nat.testBit_mod_two_pow] at ht; simpa [hk] using ht
  · rw [Finset.filter_map, Finset.card_map]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Function.comp_apply, addLeftEmbedding_apply,
      show (256 : ℕ) = 2 ^ 8 by norm_num, Nat.testBit_div_two_pow, Nat.add_comm 8]

private lemma bitCard_eight_mul (k n : ℕ) :
    bitCard (8 * k) n = ∑ i ∈ Finset.range k, bitCard 8 ((n / 256 ^ i) % 256) := by
  induction k generalizing n with
  | zero => simp [bitCard, bitSet]
  | succ k ih =>
    rw [show 8 * (k + 1) = 8 + 8 * k by ring, bitCard_add_eight, ih (n / 256), Finset.sum_range_succ']
    simp only [pow_zero, Nat.div_one]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.div_div_eq_div_mul, pow_succ']

private lemma pop120_eq_bitCard (n : ℕ) : pop120 n = bitCard 120 n := by
  have hM1 : M1 = repMask 0x55 15 := by decide +kernel
  have hM2 : M2 = repMask 0x33 15 := by decide +kernel
  have hM4 : M4 = repMask 0x0F 15 := by decide +kernel
  have hM8 : M8 = repMask 1 15 := by decide +kernel
  have hP112 : P112 = 256 ^ 14 := by decide +kernel
  have hpop : pop120 n = (swarC 15 n * repMask 1 15 / 256 ^ 14) % 256 := by
    unfold pop120 swarC
    rw [hM1, hM2, hM4, hM8, hP112]
  rw [hpop, swarC_eq_sum, repMask_one_eq_sum]
  rw [sum_byte_mul_repMask (fun i => popByte ((n / 256 ^ i) % 256))
    (fun i _ => popByte_le_eight _ (Nat.mod_lt _ (by decide)))]
  rw [show (120 : ℕ) = 8 * 15 by norm_num, bitCard_eight_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact popByte_eq_bitCard _ (Nat.mod_lt _ (by decide))

private lemma fullMask_eq : fullMask = 2 ^ 120 - 1 := by decide +kernel

private lemma fullMask_lt : fullMask < 2 ^ 120 := by
  rw [fullMask_eq]
  exact Nat.sub_lt (by positivity) (by decide)

private lemma testBit_fullMask (s : ℕ) (hs : s < 120) : fullMask.testBit s = true := by
  rw [fullMask_eq, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hs

private lemma testBit_subMask (a b s : ℕ) (hs : s < 120) :
    (subMask a b).testBit s = (a.testBit s && !b.testBit s) := by
  unfold subMask
  rw [Nat.testBit_and, Nat.testBit_xor, testBit_fullMask s hs]
  cases a.testBit s <;> cases b.testBit s <;> rfl

private lemma subMask_lt {a : ℕ} (ha : a < 2 ^ 120) (b : ℕ) : subMask a b < 2 ^ 120 :=
  lt_of_le_of_lt Nat.and_le_left ha

private lemma exists_testBit_of_ne_zero {n : ℕ} (hn : n ≠ 0) (hlt : n < 2 ^ 120) :
    ∃ s < 120, n.testBit s = true := by
  by_contra h
  push Not at h
  apply hn
  apply Nat.eq_of_testBit_eq
  intro s
  rw [Nat.zero_testBit]
  by_cases hs : s < 120
  · exact Bool.eq_false_iff.mpr (h s hs)
  · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))

private lemma eq_of_testBit_eq_120 {a b : ℕ} (ha : a < 2 ^ 120) (hb : b < 2 ^ 120)
    (h : ∀ s < 120, a.testBit s = b.testBit s) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro s
  by_cases hs : s < 120
  · exact h s hs
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))]

/-! ### Connecting killMask to orientedList and compRank -/

private def rawRank (u v : Bool) : ℕ :=
  match u, v with
  | false, false => 0
  | true, false => 1
  | true, true => 2
  | false, true => 3

private def compTriple (ps : OPair) (c : ℕ) : ℕ × ℕ × ℕ :=
  let r0 := rawRank (c.testBit ps.1.1.val) (c.testBit ps.1.2.val)
  let r1 := rawRank (c.testBit ps.2.1.1.val) (c.testBit ps.2.1.2.val)
  let r2 := rawRank (c.testBit ps.2.2.1.val) (c.testBit ps.2.2.2.val)
  if r0 == 0 && r1 == 0 then (0, 4, r2)
  else if r0 == 0 && r2 == 0 then (0, r1, 4)
  else if r1 == 0 && r2 == 0 then (r0, 0, 4)
  else (r0, r1, r2)

private lemma compTriple_lt (ps : OPair) (c : ℕ) :
    (compTriple ps c).1 < 5 ∧ (compTriple ps c).2.1 < 5 ∧ (compTriple ps c).2.2 < 5 := by
  unfold compTriple
  dsimp only
  have hraw : ∀ u v, rawRank u v < 4 := by intro u v; cases u <;> cases v <;> decide
  have h0 := hraw (c.testBit ps.1.1.val) (c.testBit ps.1.2.val)
  have h1 := hraw (c.testBit ps.2.1.1.val) (c.testBit ps.2.1.2.val)
  have h2 := hraw (c.testBit ps.2.2.1.val) (c.testBit ps.2.2.2.val)
  split_ifs <;> dsimp only <;> refine ⟨by omega, by omega, by omega⟩

private def compRank (ps : OPair) (c : ℕ) (i : Fin 3) : Fin 5 :=
  let t := compTriple ps c
  match i with
  | ⟨0, _⟩ => ⟨t.1, (compTriple_lt ps c).1⟩
  | ⟨1, _⟩ => ⟨t.2.1, (compTriple_lt ps c).2.1⟩
  | ⟨2, _⟩ => ⟨t.2.2, (compTriple_lt ps c).2.2⟩

private def opairEntry (ps : OPair) : Fin 3 × Bool → Fin 6
  | (⟨0, _⟩, false) => ps.1.1
  | (⟨0, _⟩, true)  => ps.1.2
  | (⟨1, _⟩, false) => ps.2.1.1
  | (⟨1, _⟩, true)  => ps.2.1.2
  | (⟨2, _⟩, false) => ps.2.2.1
  | (⟨2, _⟩, true)  => ps.2.2.2

private lemma compTriple_matches (ps : OPair) (c : ℕ) :
    (c.testBit ps.1.1.val = true ↔ ((compTriple ps c).1 = 1 ∨ (compTriple ps c).1 = 2)) ∧
    (c.testBit ps.1.2.val = true ↔ ((compTriple ps c).1 = 2 ∨ (compTriple ps c).1 = 3)) ∧
    (c.testBit ps.2.1.1.val = true ↔ ((compTriple ps c).2.1 = 1 ∨ (compTriple ps c).2.1 = 2)) ∧
    (c.testBit ps.2.1.2.val = true ↔ ((compTriple ps c).2.1 = 2 ∨ (compTriple ps c).2.1 = 3)) ∧
    (c.testBit ps.2.2.1.val = true ↔ ((compTriple ps c).2.2 = 1 ∨ (compTriple ps c).2.2 = 2)) ∧
    (c.testBit ps.2.2.2.val = true ↔ ((compTriple ps c).2.2 = 2 ∨ (compTriple ps c).2.2 = 3)) := by
  unfold compTriple
  generalize c.testBit ps.1.1.val = b0
  generalize c.testBit ps.1.2.val = b1
  generalize c.testBit ps.2.1.1.val = b2
  generalize c.testBit ps.2.1.2.val = b3
  generalize c.testBit ps.2.2.1.val = b4
  generalize c.testBit ps.2.2.2.val = b5
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

private lemma compRank_matches (ps : OPair) (c : ℕ) (i : Fin 3) :
    (c.testBit (opairEntry ps (i, false)).val = true ↔ (compRank ps c i = 1 ∨ compRank ps c i = 2)) ∧
    (c.testBit (opairEntry ps (i, true)).val = true ↔ (compRank ps c i = 2 ∨ compRank ps c i = 3)) := by
  have h := compTriple_matches ps c
  fin_cases i
  · simpa [compRank, opairEntry, Fin.ext_iff] using ⟨h.1, h.2.1⟩
  · simpa [compRank, opairEntry, Fin.ext_iff] using ⟨h.2.2.1, h.2.2.2.1⟩
  · simpa [compRank, opairEntry, Fin.ext_iff] using ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩

private def opairList (ps : OPair) : List (Fin 6) :=
  [ps.1.1, ps.1.2, ps.2.1.1, ps.2.1.2, ps.2.2.1, ps.2.2.2]

private lemma orientedList_length : orientedList.length = 120 := by decide

private lemma orientedList_nodup : orientedList.all (fun ps => decide (opairList ps).Nodup) = true := by
  decide +kernel

private noncomputable def opairEquiv (ps : OPair) (hnd : (opairList ps).Nodup) : Fin 3 × Bool ≃ Fin 6 :=
  Equiv.ofBijective (opairEntry ps) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by decide⟩
    intro p₁ p₂ hp
    simp only [opairList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    rcases p₁ with ⟨i₁, s₁⟩; rcases p₂ with ⟨i₂, s₂⟩
    fin_cases i₁ <;> cases s₁ <;> fin_cases i₂ <;> cases s₂ <;>
      simp [opairEntry] at hp ⊢ <;>
      first | rfl | exact absurd hp hnd.1.1 | exact absurd hp.symm hnd.1.1 |
        exact absurd hp hnd.1.2.1 | exact absurd hp.symm hnd.1.2.1 |
        exact absurd hp hnd.1.2.2.1 | exact absurd hp.symm hnd.1.2.2.1 |
        exact absurd hp hnd.1.2.2.2.1 | exact absurd hp.symm hnd.1.2.2.2.1 |
        exact absurd hp hnd.1.2.2.2.2 | exact absurd hp.symm hnd.1.2.2.2.2 |
        exact absurd hp hnd.2.1.1 | exact absurd hp.symm hnd.2.1.1 |
        exact absurd hp hnd.2.1.2.1 | exact absurd hp.symm hnd.2.1.2.1 |
        exact absurd hp hnd.2.1.2.2.1 | exact absurd hp.symm hnd.2.1.2.2.1 |
        exact absurd hp hnd.2.1.2.2.2 | exact absurd hp.symm hnd.2.1.2.2.2 |
        exact absurd hp hnd.2.2.1.1 | exact absurd hp.symm hnd.2.2.1.1 |
        exact absurd hp hnd.2.2.1.2.1 | exact absurd hp.symm hnd.2.2.1.2.1 |
        exact absurd hp hnd.2.2.1.2.2 | exact absurd hp.symm hnd.2.2.1.2.2 |
        exact absurd hp hnd.2.2.2.1.1 | exact absurd hp.symm hnd.2.2.2.1.1 |
        exact absurd hp hnd.2.2.2.1.2 | exact absurd hp.symm hnd.2.2.2.1.2 |
        exact absurd hp hnd.2.2.2.2.1 | exact absurd hp.symm hnd.2.2.2.2.1)

private def buildEqMask (i v c : ℕ) : ℕ :=
  orientedList.foldr (fun ps acc =>
    let t := compTriple ps c
    let val := if i == 0 then t.1 else if i == 1 then t.2.1 else t.2.2
    acc * 2 + if val == v then 1 else 0) 0

private structure ColMasks where
  m00 : ℕ
  m01 : ℕ
  m02 : ℕ
  m03 : ℕ
  m04 : ℕ
  m10 : ℕ
  m11 : ℕ
  m12 : ℕ
  m13 : ℕ
  m14 : ℕ
  m20 : ℕ
  m21 : ℕ
  m22 : ℕ
  m23 : ℕ
  m24 : ℕ

private def buildColMasks (c : ℕ) : ColMasks :=
  ⟨buildEqMask 0 0 c, buildEqMask 0 1 c, buildEqMask 0 2 c, buildEqMask 0 3 c, buildEqMask 0 4 c,
   buildEqMask 1 0 c, buildEqMask 1 1 c, buildEqMask 1 2 c, buildEqMask 1 3 c, buildEqMask 1 4 c,
   buildEqMask 2 0 c, buildEqMask 2 1 c, buildEqMask 2 2 c, buildEqMask 2 3 c, buildEqMask 2 4 c⟩

private def ltCoord (a0 a1 a2 a3 b1 b2 b3 b4 : ℕ) : ℕ :=
  let l2 := a0 ||| a1
  let l3 := l2 ||| a2
  let l4 := l3 ||| a3
  (a0 &&& b1) ||| (l2 &&& b2) ||| (l3 &&& b3) ||| (l4 &&& b4)

private def swarKill (ca cb : ColMasks) : ℕ :=
  let ab := ltCoord ca.m00 ca.m01 ca.m02 ca.m03 cb.m01 cb.m02 cb.m03 cb.m04 &&&
            ltCoord ca.m10 ca.m11 ca.m12 ca.m13 cb.m11 cb.m12 cb.m13 cb.m14 &&&
            ltCoord ca.m20 ca.m21 ca.m22 ca.m23 cb.m21 cb.m22 cb.m23 cb.m24
  let ba := ltCoord cb.m00 cb.m01 cb.m02 cb.m03 ca.m01 ca.m02 ca.m03 ca.m04 &&&
            ltCoord cb.m10 cb.m11 cb.m12 cb.m13 ca.m11 ca.m12 ca.m13 ca.m14 &&&
            ltCoord cb.m20 cb.m21 cb.m22 cb.m23 ca.m21 ca.m22 ca.m23 ca.m24
  ab ||| ba

private def checkKillGoB (ca : ColMasks) (rowA : BT ℕ) : ℕ → List ColMasks → Bool
  | _, [] => true
  | b, cb :: restB => (rowA.get 32 b == swarKill ca cb) && checkKillGoB ca rowA (b + 1) restB

private def checkKillGoA (arr : List ColMasks) : ℕ → List ColMasks → Bool
  | _, [] => true
  | a, ca :: restA => checkKillGoB ca (killTree.get 32 a) 0 arr && checkKillGoA arr (a + 1) restA

private def checkAllKillSwar : Bool :=
  let arr := (List.range 64).map buildColMasks
  checkKillGoA arr 0 arr

private lemma testBit_foldr_bits {α : Type*} (l : List α) (f : α → Bool) (k : ℕ) (hk : k < l.length) :
    (l.foldr (fun a acc => acc * 2 + if f a then 1 else 0) 0).testBit k = f l[k] := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    simp only [List.foldr_cons]
    cases k with
    | zero =>
      cases hfx : f x <;> simp [Nat.testBit_zero, hfx]
    | succ k' =>
      have hk' : k' < xs.length := by simpa using hk
      rw [Nat.testBit_succ, List.getElem_cons_succ]
      cases hfx : f x
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Nat.mul_div_cancel _ (by decide : 0 < 2)]
        exact ih k' hk'
      · simp only [↓reduceIte, show _ * 2 + 1 = 1 + 2 * _ by ring,
          Nat.add_mul_div_left _ _ (by decide : 0 < 2), show (1 : ℕ) / 2 = 0 by decide, zero_add]
        exact ih k' hk'

private lemma testBit_buildEqMask (i v c k : ℕ) (hk : k < 120) :
    (buildEqMask i v c).testBit k =
      let t := compTriple (orientedList[k]'(by rw [orientedList_length]; exact hk)) c
      decide ((if i == 0 then t.1 else if i == 1 then t.2.1 else t.2.2) = v) := by
  unfold buildEqMask
  have hk' : k < orientedList.length := by rw [orientedList_length]; exact hk
  have h := testBit_foldr_bits orientedList
    (fun ps => let t := compTriple ps c
      (if i == 0 then t.1 else if i == 1 then t.2.1 else t.2.2) == v) k hk'
  rw [h]
  dsimp only
  by_cases h0 : i = 0 <;> by_cases h1 : i = 1 <;> simp only [h0, h1, beq_iff_eq, ↓reduceIte] <;>
    apply Bool.eq_iff_iff.mpr <;> simp [beq_iff_eq]

private lemma testBit_ltCoord (i a b k : ℕ) (hk : k < 120) :
    (ltCoord (buildEqMask i 0 a) (buildEqMask i 1 a) (buildEqMask i 2 a) (buildEqMask i 3 a)
             (buildEqMask i 1 b) (buildEqMask i 2 b) (buildEqMask i 3 b) (buildEqMask i 4 b)).testBit k =
      let ta := compTriple (orientedList[k]'(by rw [orientedList_length]; exact hk)) a
      let tb := compTriple (orientedList[k]'(by rw [orientedList_length]; exact hk)) b
      decide ((if i == 0 then ta.1 else if i == 1 then ta.2.1 else ta.2.2) <
              (if i == 0 then tb.1 else if i == 1 then tb.2.1 else tb.2.2)) := by
  unfold ltCoord
  simp only [Nat.testBit_or, Nat.testBit_and, testBit_buildEqMask _ _ _ k hk]
  have hta := compTriple_lt (orientedList[k]'(by rw [orientedList_length]; exact hk)) a
  have htb := compTriple_lt (orientedList[k]'(by rw [orientedList_length]; exact hk)) b
  set va := if i == 0 then (compTriple (orientedList[k]'(by rw [orientedList_length]; exact hk)) a).1
            else if i == 1 then (compTriple (orientedList[k]'(by rw [orientedList_length]; exact hk)) a).2.1
            else (compTriple (orientedList[k]'(by rw [orientedList_length]; exact hk)) a).2.2
  set vb := if i == 0 then (compTriple (orientedList[k]'(by rw [orientedList_length]; exact hk)) b).1
            else if i == 1 then (compTriple (orientedList[k]'(by rw [orientedList_length]; exact hk)) b).2.1
            else (compTriple (orientedList[k]'(by rw [orientedList_length]; exact hk)) b).2.2
  have hva : va < 5 := by dsimp only [va]; split_ifs <;> omega
  have hvb : vb < 5 := by dsimp only [vb]; split_ifs <;> omega
  interval_cases va <;> interval_cases vb <;> decide

set_option maxHeartbeats 4000000 in
private lemma checkAllKillSwar_eq_true : checkAllKillSwar = true := by
  decide +kernel

private lemma killMask_eq_swar (a b : ℕ) (ha : a < 64) (hb : b < 64) :
    killMask a b = swarKill (buildColMasks a) (buildColMasks b) := by
  have hall := checkAllKillSwar_eq_true
  unfold checkAllKillSwar at hall
  have hgoB' : ∀ (ca : ColMasks) (rowA : BT ℕ) (b0 : ℕ) (bs : List ColMasks),
      checkKillGoB ca rowA b0 bs = true →
      ∀ j (hj : j < bs.length), rowA.get 32 (b0 + j) = swarKill ca (bs[j]'hj) := by
    intro ca rowA b0 bs
    induction bs generalizing b0 with
    | nil => intro _ j hj; simp at hj
    | cons cb rest ih =>
      intro h j hj
      simp only [checkKillGoB, Bool.and_eq_true, beq_iff_eq] at h
      cases j with
      | zero => simpa using h.1
      | succ j' =>
        have h' := ih (b0 + 1) h.2 j' (by simpa using hj)
        simpa only [Nat.add_assoc, Nat.add_comm 1 j', List.getElem_cons_succ] using h'
  have hgoA' : ∀ (arr : List ColMasks) (a0 : ℕ) (as : List ColMasks),
      checkKillGoA arr a0 as = true →
      ∀ i (hi : i < as.length), ∀ j (hj : j < arr.length),
        (killTree.get 32 (a0 + i)).get 32 j = swarKill (as[i]'hi) (arr[j]'hj) := by
    intro arr a0 as
    induction as generalizing a0 with
    | nil => intro _ i hi; simp at hi
    | cons ca rest ih =>
      intro h i hi j hj
      simp only [checkKillGoA, Bool.and_eq_true] at h
      cases i with
      | zero =>
        have hb' := hgoB' ca (killTree.get 32 a0) 0 arr h.1 j hj
        simpa using hb'
      | succ i' =>
        have h' := ih (a0 + 1) h.2 i' (by simpa using hi) j hj
        simpa only [Nat.add_assoc, Nat.add_comm 1 i', List.getElem_cons_succ] using h'
  have hmain := hgoA' ((List.range 64).map buildColMasks) 0 ((List.range 64).map buildColMasks)
    hall a (by simp [ha]) b (by simp [hb])
  simpa [killMask, ha, hb] using hmain

private lemma not_strictBelow_of_killMask_false (a b k : ℕ) (ha : a < 64) (hb : b < 64) (hk : k < 120)
    (hbit : (killMask a b).testBit k = false) :
    ∃ i : Fin 3, compRank (orientedList[k]'(by rw [orientedList_length]; exact hk)) b i ≤
                 compRank (orientedList[k]'(by rw [orientedList_length]; exact hk)) a i := by
  rw [killMask_eq_swar a b ha hb] at hbit
  unfold swarKill buildColMasks at hbit
  simp only [Nat.testBit_or, Nat.testBit_and, testBit_ltCoord _ _ _ k hk,
    Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt] at hbit
  rcases hbit.1 with (h0 | h1) | h2
  · exact ⟨0, by simpa [compRank] using h0⟩
  · exact ⟨1, by simpa [compRank] using h1⟩
  · exact ⟨2, by simpa [compRank] using h2⟩

/-! ### Small finite facts about killMask checked by kernel -/

private def killFactsAll : Bool :=
  (List.range 64).all fun a =>
    let rowA := killTree.get 32 a
    (rowA.get 32 a == 0) &&
    (List.range 64).all fun b =>
      let kab := rowA.get 32 b
      (kab ≤ fullMask) &&
      (kab == killMask b a) &&
      (pop120 kab ≤ 24) &&
      (if 5 ≤ pop6 a && 5 ≤ pop6 b then kab == 0 else true) &&
      (if pop6 a < 2 then kab == 0 else true)

private lemma killFactsAll_eq_true : killFactsAll = true := by decide +kernel

private lemma killFacts_at (a b : ℕ) (ha : a < 64) (hb : b < 64) :
    killMask a a = 0 ∧ killMask a b ≤ fullMask ∧ killMask a b = killMask b a ∧
    pop120 (killMask a b) ≤ 24 ∧ (5 ≤ pop6 a → 5 ≤ pop6 b → killMask a b = 0) ∧
    (pop6 a < 2 → killMask a b = 0) := by
  have h1 := List.all_eq_true.mp killFactsAll_eq_true a (List.mem_range.mpr ha)
  simp only [Bool.and_eq_true, beq_iff_eq] at h1
  have h2 := List.all_eq_true.mp h1.2 b (List.mem_range.mpr hb)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
  refine ⟨h1.1, h2.1.1.1.1, h2.1.1.1.2, h2.1.1.2, ?_, ?_⟩
  · intro hwa hwb
    have hm := h2.1.2
    rw [if_pos ⟨hwa, hwb⟩] at hm
    exact beq_iff_eq.mp hm
  · intro hwa
    have hm := h2.2
    rw [if_pos hwa] at hm
    exact beq_iff_eq.mp hm

private lemma killMask_lt (a b : ℕ) (ha : a < 64) (hb : b < 64) : killMask a b < 2 ^ 120 :=
  lt_of_le_of_lt (killFacts_at a b ha hb).2.1 fullMask_lt

private lemma killMask_self (a : ℕ) (ha : a < 64) : killMask a a = 0 :=
  (killFacts_at a a ha ha).1

private lemma killMask_symm (a b : ℕ) (ha : a < 64) (hb : b < 64) : killMask a b = killMask b a :=
  (killFacts_at a b ha hb).2.2.1

private lemma killMask_pop_le (a b : ℕ) (ha : a < 64) (hb : b < 64) :
    bitCard 120 (killMask a b) ≤ 24 := by
  rw [← pop120_eq_bitCard]
  exact (killFacts_at a b ha hb).2.2.2.1

private lemma killMask_heavy_zero (a b : ℕ) (ha : a < 64) (hb : b < 64)
    (hwa : 5 ≤ pop6 a) (hwb : 5 ≤ pop6 b) : killMask a b = 0 :=
  (killFacts_at a b ha hb).2.2.2.2.1 hwa hwb

private lemma killMask_light_zero (a b : ℕ) (ha : a < 64) (hb : b < 64)
    (hwa : pop6 a < 2) : killMask a b = 0 :=
  (killFacts_at a b ha hb).2.2.2.2.2 hwa

/-! ### Branch-and-bound checker and its soundness proof -/

private def splitItems (thresh : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ) × List (ℕ × ℕ)
  | [] => ([], [])
  | p :: ps =>
    let (h, l) := splitItems thresh ps
    if pop120 p.2 > thresh then (p :: h, l) else (h, p :: l)

private def checkLoop (rem : ℕ) (high low : List (ℕ × ℕ)) (rec : ℕ → List (ℕ × ℕ) → Bool) : Bool :=
  match high with
  | [] => true
  | (x, gx) :: rest =>
    let newRem := subMask rem gx
    let rowX := killTree.get 32 x
    let newItems := (rest ++ low).map (fun (y, gy) => (y, (gy ||| rowX.get 32 y) &&& newRem))
    rec newRem newItems && checkLoop rem rest low rec

private def checkNoCover : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | 0, rem, _ => rem != 0
  | 1, rem, items => rem != 0 && items.all (fun (_, gx) => gx != rem)
  | k + 2, rem, items =>
    let R := pop120 rem
    if R == 0 then false
    else
      let pairCap := ((k + 2) * (k + 1) / 2) * 24
      if R > pairCap then
        let thresh := (R - pairCap - 1) / (k + 2)
        let (high, low) := splitItems thresh items
        checkLoop rem high low (checkNoCover (k + 1))
      else
        checkLoop rem items [] (checkNoCover (k + 1))

private def checkPair (w1 c0 c1 : ℕ) : Bool :=
  let rem0 := subMask fullMask (killMask c0 c1)
  let row0 := killTree.get 32 c0
  let row1 := killTree.get 32 c1
  let pool := (List.range 64).filter (fun c => pop6 c >= w1 && c != c0 && c != c1)
  let items := pool.map (fun x => (x, (row0.get 32 x ||| row1.get 32 x) &&& rem0))
  checkNoCover 4 rem0 items

private def ValidItems (rem : ℕ) (items : List (ℕ × ℕ)) : Prop :=
  (items.map Prod.fst).Nodup ∧
  ∀ p ∈ items, p.1 < 64 ∧ p.2 < 2 ^ 120 ∧ ∀ s < 120, p.2.testBit s = true → rem.testBit s = true

private def Covers (rem : ℕ) (items : List (ℕ × ℕ)) (T : Finset ℕ) : Prop :=
  (∀ x ∈ T, ∃ gx, (x, gx) ∈ items) ∧
  (∀ s < 120, rem.testBit s = true →
    (∃ x ∈ T, ∃ gx, (x, gx) ∈ items ∧ gx.testBit s = true) ∨
    (∃ x ∈ T, ∃ y ∈ T, (killMask x y).testBit s = true))

private lemma unique_gx {items : List (ℕ × ℕ)} (hnd : (items.map Prod.fst).Nodup)
    {x gx₁ gx₂ : ℕ} (h1 : (x, gx₁) ∈ items) (h2 : (x, gx₂) ∈ items) : gx₁ = gx₂ := by
  induction items with
  | nil => simp at h1
  | cons p ps ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [List.mem_cons] at h1 h2
    rcases h1 with rfl | h1' <;> rcases h2 with h2eq | h2'
    · exact (Prod.mk.inj h2eq).2.symm
    · exfalso; exact hnd.1 ⟨(x, gx₂), h2', rfl⟩
    · exfalso; exact hnd.1 ⟨(x, gx₁), h1', (Prod.mk.inj h2eq).1⟩
    · exact ih hnd.2 h1' h2'

private lemma splitItems_perm (thresh : ℕ) (items : List (ℕ × ℕ)) :
    let (h, l) := splitItems thresh items
    (h ++ l).Perm items ∧
    (∀ p ∈ h, thresh < pop120 p.2) ∧
    (∀ p ∈ l, pop120 p.2 ≤ thresh) := by
  induction items with
  | nil => simp [splitItems]
  | cons p ps ih =>
    rcases hsp : splitItems thresh ps with ⟨h, l⟩
    rw [hsp] at ih
    have hdef : splitItems thresh (p :: ps) =
        if pop120 p.2 > thresh then (p :: h, l) else (h, p :: l) := by
      simp only [splitItems, hsp]
    rw [hdef]
    by_cases hgt : pop120 p.2 > thresh
    · rw [if_pos hgt]
      refine ⟨List.Perm.cons p ih.1, ?_, ih.2.2⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hgt
      · exact ih.2.1 q hq'
    · rw [if_neg hgt]
      refine ⟨(List.perm_middle.trans (List.Perm.cons p ih.1)), ih.2.1, ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact Nat.le_of_not_lt hgt
      · exact ih.2.2 q hq'

private lemma card_lt_pairs (T : Finset ℕ) :
    ((T.offDiag).filter (fun p => p.1 < p.2)).card ≤ T.card * (T.card - 1) / 2 := by
  let A := (T.offDiag).filter (fun p => p.1 < p.2)
  let B := (T.offDiag).filter (fun p => p.2 < p.1)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    simp only [A, B, Finset.mem_filter] at hpA hpB
    omega
  have hunion : A ∪ B ⊆ T.offDiag := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hbij : A.card = B.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [A, B, Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
      exact ⟨⟨hp.1.2.1, hp.1.1, Ne.symm hp.1.2.2⟩, hp.2⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      simp only [A, B, Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
      exact ⟨(p.2, p.1), ⟨⟨hp.1.2.1, hp.1.1, Ne.symm hp.1.2.2⟩, hp.2⟩, rfl⟩
  have hsum : A.card + B.card ≤ T.offDiag.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hunion
  have hoff : T.offDiag.card = T.card * (T.card - 1) := by
    rw [Finset.offDiag_card]
    cases h : T.card with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.mul_succ, Nat.succ_mul]
  dsimp only [A] at hbij hsum
  omega

private lemma exists_high_of_covers {k rem thresh : ℕ} {items high low : List (ℕ × ℕ)} {T : Finset ℕ}
    (hval : ValidItems rem items) (hperm : (high ++ low).Perm items)
    (hlow : ∀ p ∈ low, pop120 p.2 ≤ thresh)
    (hTcard : T.card ≤ k) (hcov : Covers rem items T)
    (hlt : k * thresh + (k * (k - 1) / 2) * 24 < bitCard 120 rem) :
    ∃ x ∈ T, ∃ gx, (x, gx) ∈ high := by
  by_contra hno
  push Not at hno
  -- Every x in T has its unique (x, gx) in low, so bitCard 120 gx <= thresh
  have hx_low : ∀ x ∈ T, ∀ gx, (x, gx) ∈ items → bitCard 120 gx ≤ thresh := by
    intro x hx gx hmem
    have hmem' : (x, gx) ∈ high ++ low := hperm.mem_iff.mpr hmem
    rcases List.mem_append.mp hmem' with hh | hl
    · exact absurd hh (hno x hx gx)
    · rw [← pop120_eq_bitCard]
      exact hlow (x, gx) hl
  let gOf : ℕ → ℕ := fun x =>
    match items.find? (fun p => p.1 == x) with
    | some p => p.2
    | none => 0
  have hgOf : ∀ x ∈ T, (x, gOf x) ∈ items := by
    intro x hx
    obtain ⟨gx, hgx⟩ := hcov.1 x hx
    dsimp only [gOf]
    cases hf : items.find? (fun p => p.1 == x) with
    | none =>
      exfalso
      have := List.find?_eq_none.mp hf (x, gx) hgx
      simp at this
    | some p =>
      have hp := List.mem_of_find?_eq_some hf
      have hpx : p.1 = x := by simpa using List.find?_some hf
      have hpeq : p = (x, p.2) := Prod.ext hpx rfl
      rw [← hpeq]; exact hp
  let P := (T.offDiag).filter (fun p => p.1 < p.2)
  have hsub : bitSet 120 rem ⊆
      (T.biUnion fun x => bitSet 120 (gOf x)) ∪
      (P.biUnion fun p => bitSet 120 (killMask p.1 p.2)) := by
    intro s hs
    simp only [bitSet, Finset.mem_filter, Finset.mem_range] at hs
    rcases hcov.2 s hs.1 hs.2 with ⟨x, hx, gx, hgx, hbit⟩ | ⟨x, hx, y, hy, hbit⟩
    · apply Finset.mem_union_left
      refine Finset.mem_biUnion.mpr ⟨x, hx, ?_⟩
      have hgx_eq : gx = gOf x := unique_gx hval.1 hgx (hgOf x hx)
      rw [← hgx_eq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs.1, hbit⟩
    · apply Finset.mem_union_right
      have hxlt : x < 64 := (hval.2 (x, gOf x) (hgOf x hx)).1
      have hylt : y < 64 := (hval.2 (y, gOf y) (hgOf y hy)).1
      have hne : x ≠ y := by
        intro hxy; subst hxy
        rw [killMask_self x hxlt, Nat.zero_testBit] at hbit
        cases hbit
      rcases lt_or_gt_of_ne hne with hlt' | hgt'
      · refine Finset.mem_biUnion.mpr ⟨(x, y), ?_, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs.1, hbit⟩⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hx, hy, hne⟩, hlt'⟩
      · refine Finset.mem_biUnion.mpr ⟨(y, x), ?_, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs.1, ?_⟩⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hy, hx, Ne.symm hne⟩, hgt'⟩
        · rw [killMask_symm y x hylt hxlt]; exact hbit
  have hcard1 : (T.biUnion fun x => bitSet 120 (gOf x)).card ≤ T.card * thresh := by
    calc (T.biUnion fun x => bitSet 120 (gOf x)).card
        ≤ ∑ x ∈ T, (bitSet 120 (gOf x)).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ T, thresh := Finset.sum_le_sum fun x hx => hx_low x hx (gOf x) (hgOf x hx)
      _ = T.card * thresh := by simp
  have hcard2 : (P.biUnion fun p => bitSet 120 (killMask p.1 p.2)).card ≤ P.card * 24 := by
    calc (P.biUnion fun p => bitSet 120 (killMask p.1 p.2)).card
        ≤ ∑ p ∈ P, (bitSet 120 (killMask p.1 p.2)).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ P, 24 := Finset.sum_le_sum fun p hp => by
          have hp' := (Finset.mem_filter.mp hp).1
          have h1 := (hval.2 (p.1, gOf p.1) (hgOf p.1 (Finset.mem_offDiag.mp hp').1)).1
          have h2 := (hval.2 (p.2, gOf p.2) (hgOf p.2 (Finset.mem_offDiag.mp hp').2.1)).1
          exact killMask_pop_le p.1 p.2 h1 h2
      _ = P.card * 24 := by simp
  have hPcard : P.card ≤ k * (k - 1) / 2 := by
    have h1 := card_lt_pairs T
    have h2 : T.card * (T.card - 1) ≤ k * (k - 1) :=
      Nat.mul_le_mul hTcard (Nat.sub_le_sub_right hTcard 1)
    exact h1.trans (Nat.div_le_div_right h2)
  have hRle : bitCard 120 rem ≤ T.card * thresh + P.card * 24 := by
    calc bitCard 120 rem = (bitSet 120 rem).card := rfl
      _ ≤ ((T.biUnion fun x => bitSet 120 (gOf x)) ∪
           (P.biUnion fun p => bitSet 120 (killMask p.1 p.2))).card := Finset.card_le_card hsub
      _ ≤ (T.biUnion fun x => bitSet 120 (gOf x)).card +
          (P.biUnion fun p => bitSet 120 (killMask p.1 p.2)).card := Finset.card_union_le _ _
      _ ≤ T.card * thresh + P.card * 24 := Nat.add_le_add hcard1 hcard2
  have hTth : T.card * thresh ≤ k * thresh := Nat.mul_le_mul_right thresh hTcard
  have hP24 : P.card * 24 ≤ (k * (k - 1) / 2) * 24 := Nat.mul_le_mul_right 24 hPcard
  omega

private lemma checkLoop_sound {k : ℕ} {rec : ℕ → List (ℕ × ℕ) → Bool}
    (hrec : ∀ rem' items', rem' < 2 ^ 120 → ValidItems rem' items' → rec rem' items' = true →
      ∀ T' : Finset ℕ, T'.card ≤ k → ¬ Covers rem' items' T')
    (rem : ℕ) (hrem : rem < 2 ^ 120) (high low : List (ℕ × ℕ))
    (hval : ValidItems rem (high ++ low))
    (hok : checkLoop rem high low rec = true)
    (T : Finset ℕ) (hT : T.card ≤ k + 1) (hcov : Covers rem (high ++ low) T)
    (hex : ∃ x ∈ T, ∃ gx, (x, gx) ∈ high) : False := by
  induction high with
  | nil =>
    rcases hex with ⟨_, _, _, hmem⟩
    simp at hmem
  | cons p rest ih =>
    rcases p with ⟨x, gx⟩
    simp only [checkLoop, Bool.and_eq_true] at hok
    have hnd : ((x, gx) :: (rest ++ low)).map Prod.fst |>.Nodup := hval.1
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    have hx_not_in : ∀ gy, (x, gy) ∉ rest ++ low := fun gy h => hnd.1 ⟨(x, gy), h, rfl⟩
    by_cases hxT : x ∈ T
    · -- Case x ∈ T: erase x and apply hrec
      set newRem := subMask rem gx
      let newItems := (rest ++ low).map (fun (y, gy) => (y, (gy ||| (killTree.get 32 x).get 32 y) &&& newRem))
      have hnewRem_lt : newRem < 2 ^ 120 := subMask_lt hrem gx
      have hnewVal : ValidItems newRem newItems := by
        refine ⟨?_, ?_⟩
        · have hmap : newItems.map Prod.fst = (rest ++ low).map Prod.fst := by
            simp [newItems, List.map_map, Function.comp_def]
          rw [hmap]; exact hnd.2
        · intro q hq
          rcases List.mem_map.mp hq with ⟨⟨y, gy⟩, hy_mem, rfl⟩
          have hy_lt : y < 64 := (hval.2 (y, gy) (List.mem_cons_of_mem _ hy_mem)).1
          refine ⟨hy_lt, lt_of_le_of_lt Nat.and_le_right hnewRem_lt, fun s _ hs => ?_⟩
          rw [Nat.testBit_and, Bool.and_eq_true] at hs
          exact hs.2
      have hT'_card : (T.erase x).card ≤ k := by
        have h1 := Finset.card_erase_of_mem hxT
        omega
      have hT'_cov : Covers newRem newItems (T.erase x) := by
        refine ⟨?_, ?_⟩
        · intro y hy
          have hne : y ≠ x := (Finset.mem_erase.mp hy).1
          obtain ⟨gy, hgy⟩ := hcov.1 y (Finset.mem_erase.mp hy).2
          rcases List.mem_cons.mp hgy with heq | hmem
          · exact absurd (Prod.mk.inj heq).1 hne
          · exact ⟨(gy ||| (killTree.get 32 x).get 32 y) &&& newRem,
              List.mem_map.mpr ⟨(y, gy), hmem, rfl⟩⟩
        · intro s hs hbit
          rw [testBit_subMask rem gx s hs, Bool.and_eq_true, Bool.not_eq_true'] at hbit
          rcases hcov.2 s hs hbit.1 with ⟨y, hyT, gy, hgy, hgyb⟩ | ⟨y, hyT, z, hzT, hyzb⟩
          · by_cases hyx : y = x
            · rw [hyx] at hgy
              have hgx_eq : gy = gx := unique_gx hval.1 hgy (List.mem_cons_self ..)
              rw [hgx_eq, hbit.2] at hgyb; cases hgyb
            · left
              have hmem : (y, gy) ∈ rest ++ low := by
                rcases List.mem_cons.mp hgy with heq | hm
                · exact absurd (Prod.mk.inj heq).1 hyx
                · exact hm
              refine ⟨y, Finset.mem_erase.mpr ⟨hyx, hyT⟩,
                (gy ||| (killTree.get 32 x).get 32 y) &&& newRem,
                List.mem_map.mpr ⟨(y, gy), hmem, rfl⟩, ?_⟩
              rw [Nat.testBit_and, Nat.testBit_or, hgyb, Bool.true_or, Bool.true_and,
                  testBit_subMask rem gx s hs, hbit.1, hbit.2]; rfl
          · by_cases hyx : y = x
            · rw [hyx] at hyzb
              by_cases hzx : z = x
              · rw [hzx] at hyzb
                have hxlt : x < 64 := (hval.2 (x, gx) (List.mem_cons_self ..)).1
                rw [killMask_self x hxlt, Nat.zero_testBit] at hyzb; cases hyzb
              · left
                obtain ⟨gz, hgz⟩ := hcov.1 z hzT
                have hmem : (z, gz) ∈ rest ++ low := by
                  rcases List.mem_cons.mp hgz with heq | hm
                  · exact absurd (Prod.mk.inj heq).1 hzx
                  · exact hm
                refine ⟨z, Finset.mem_erase.mpr ⟨hzx, hzT⟩,
                  (gz ||| (killTree.get 32 x).get 32 z) &&& newRem,
                  List.mem_map.mpr ⟨(z, gz), hmem, rfl⟩, ?_⟩
                rw [Nat.testBit_and, Nat.testBit_or]
                have hkz : ((killTree.get 32 x).get 32 z).testBit s = true := hyzb
                rw [hkz, Bool.or_true, Bool.true_and, testBit_subMask rem gx s hs, hbit.1, hbit.2]; rfl
            · by_cases hzx : z = x
              · rw [hzx] at hyzb
                left
                obtain ⟨gy, hgy⟩ := hcov.1 y hyT
                have hmem : (y, gy) ∈ rest ++ low := by
                  rcases List.mem_cons.mp hgy with heq | hm
                  · exact absurd (Prod.mk.inj heq).1 hyx
                  · exact hm
                have hxlt : x < 64 := (hval.2 (x, gx) (List.mem_cons_self ..)).1
                have hylt : y < 64 := (hval.2 (y, gy) hgy).1
                have hkz : ((killTree.get 32 x).get 32 y).testBit s = true := by
                  change (killMask x y).testBit s = true
                  rw [killMask_symm x y hxlt hylt]; exact hyzb
                refine ⟨y, Finset.mem_erase.mpr ⟨hyx, hyT⟩,
                  (gy ||| (killTree.get 32 x).get 32 y) &&& newRem,
                  List.mem_map.mpr ⟨(y, gy), hmem, rfl⟩, ?_⟩
                rw [Nat.testBit_and, Nat.testBit_or, hkz, Bool.or_true, Bool.true_and,
                    testBit_subMask rem gx s hs, hbit.1, hbit.2]; rfl
              · right
                exact ⟨y, Finset.mem_erase.mpr ⟨hyx, hyT⟩, z, Finset.mem_erase.mpr ⟨hzx, hzT⟩, hyzb⟩
      exact hrec newRem newItems hnewRem_lt hnewVal hok.1 (T.erase x) hT'_card hT'_cov
    · -- Case x ∉ T: apply ih to rest
      have hval' : ValidItems rem (rest ++ low) :=
        ⟨hnd.2, fun q hq => hval.2 q (List.mem_cons_of_mem _ hq)⟩
      have hcov' : Covers rem (rest ++ low) T := by
        refine ⟨fun y hy => ?_, fun s hs hbit => ?_⟩
        · obtain ⟨gy, hgy⟩ := hcov.1 y hy
          rcases List.mem_cons.mp hgy with heq | hm
          · exact absurd ((Prod.mk.inj heq).1 ▸ hy) hxT
          · exact ⟨gy, hm⟩
        · rcases hcov.2 s hs hbit with ⟨y, hy, gy, hgy, hgyb⟩ | hr
          · left
            rcases List.mem_cons.mp hgy with heq | hm
            · exact absurd ((Prod.mk.inj heq).1 ▸ hy) hxT
            · exact ⟨y, hy, gy, hm, hgyb⟩
          · exact Or.inr hr
      have hex' : ∃ y ∈ T, ∃ gy, (y, gy) ∈ rest := by
        rcases hex with ⟨y, hy, gy, hgy⟩
        rcases List.mem_cons.mp hgy with heq | hm
        · exact absurd ((Prod.mk.inj heq).1 ▸ hy) hxT
        · exact ⟨y, hy, gy, hm⟩
      exact ih hval' hok.2 hcov' hex'

private lemma checkNoCover_sound (k : ℕ) :
    ∀ rem items, rem < 2 ^ 120 → ValidItems rem items → checkNoCover k rem items = true →
      ∀ T : Finset ℕ, T.card ≤ k → ¬ Covers rem items T := by
  induction k with
  | zero =>
    intro rem items hrem _ hok T hT hcov
    simp only [checkNoCover, bne_iff_ne, ne_eq] at hok
    obtain ⟨s, hs, hbit⟩ := exists_testBit_of_ne_zero hok hrem
    have hTe : T = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hT)
    subst hTe
    rcases hcov.2 s hs hbit with ⟨x, hx, _⟩ | ⟨x, hx, _⟩ <;> simp at hx
  | succ m ih =>
    cases m with
    | zero =>
      intro rem items hrem hval hok T hT hcov
      simp only [checkNoCover, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at hok
      obtain ⟨s₀, hs₀, hbit₀⟩ := exists_testBit_of_ne_zero hok.1 hrem
      by_cases hTe : T = ∅
      · subst hTe
        rcases hcov.2 s₀ hs₀ hbit₀ with ⟨x, hx, _⟩ | ⟨x, hx, _⟩ <;> simp at hx
      · have hcard1 : T.card = 1 := by
          have hpos : 0 < T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hTe)
          omega
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard1
        obtain ⟨gx, hgx⟩ := hcov.1 x (Finset.mem_singleton_self x)
        have hvalx := hval.2 (x, gx) hgx
        have hgx_eq : gx = rem := by
          apply eq_of_testBit_eq_120 hvalx.2.1 hrem
          intro s hs
          cases hrb : rem.testBit s
          · exact Bool.eq_false_iff.mpr fun hgb => by
              have := hvalx.2.2 s hs hgb; rw [hrb] at this; cases this
          · rcases hcov.2 s hs hrb with ⟨y, hy, gy, hgy, hgyb⟩ | ⟨y, hy, z, hz, hyzb⟩
            · have hyx : y = x := Finset.mem_singleton.mp hy
              rw [hyx] at hgy
              rw [unique_gx hval.1 hgx hgy]; exact hgyb
            · have hyx : y = x := Finset.mem_singleton.mp hy
              have hzx : z = x := Finset.mem_singleton.mp hz
              rw [hyx, hzx] at hyzb
              rw [killMask_self x hvalx.1, Nat.zero_testBit] at hyzb; cases hyzb
        exact hok.2 (x, gx) hgx hgx_eq
    | succ r =>
      intro rem items hrem hval hok T hT hcov
      unfold checkNoCover at hok
      dsimp only at hok
      set R := pop120 rem
      have hR_eq : R = bitCard 120 rem := pop120_eq_bitCard rem
      by_cases hR0 : R = 0
      · simp [hR0] at hok
      · simp only [hR0, beq_iff_eq, ↓reduceIte] at hok
        have hRpos : 0 < bitCard 120 rem := by omega
        set pairCap := ((r + 2) * (r + 1) / 2) * 24
        split_ifs at hok with hgt
        · set thresh := (R - pairCap - 1) / (r + 2)
          have hsp := splitItems_perm thresh items
          rcases hsp_eq : splitItems thresh items with ⟨high, low⟩
          rw [hsp_eq] at hok hsp
          dsimp only at hok hsp
          have hlt : (r + 2) * thresh + ((r + 2) * (r + 2 - 1) / 2) * 24 < bitCard 120 rem := by
            have hdiv : (r + 2) * ((R - pairCap - 1) / (r + 2)) ≤ R - pairCap - 1 :=
              Nat.mul_div_le (R - pairCap - 1) (r + 2)
            have hsub1 : r + 2 - 1 = r + 1 := by omega
            rw [hsub1]
            change (r + 2) * ((R - pairCap - 1) / (r + 2)) + pairCap < bitCard 120 rem
            omega
          have hex := exists_high_of_covers hval hsp.1 hsp.2.2 hT hcov hlt
          have hval' : ValidItems rem (high ++ low) :=
            ⟨(hsp.1.map Prod.fst).nodup_iff.mpr hval.1,
             fun q hq => hval.2 q (hsp.1.mem_iff.mp hq)⟩
          have hcov' : Covers rem (high ++ low) T := by
            refine ⟨fun x hx => ?_, fun s hs hbit => ?_⟩
            · obtain ⟨gx, hgx⟩ := hcov.1 x hx
              exact ⟨gx, hsp.1.mem_iff.mpr hgx⟩
            · rcases hcov.2 s hs hbit with ⟨x, hx, gx, hgx, hb⟩ | hr
              · exact Or.inl ⟨x, hx, gx, hsp.1.mem_iff.mpr hgx, hb⟩
              · exact Or.inr hr
          exact checkLoop_sound ih rem hrem high low hval' hok T hT hcov' hex
        · have hne : T.Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty] at hempty
            subst hempty
            obtain ⟨s, hs⟩ := Finset.card_pos.mp hRpos
            simp only [bitSet, Finset.mem_filter, Finset.mem_range] at hs
            rcases hcov.2 s hs.1 hs.2 with ⟨x, hx, _⟩ | ⟨x, hx, _⟩ <;> simp at hx
          obtain ⟨x, hx⟩ := hne
          obtain ⟨gx, hgx⟩ := hcov.1 x hx
          have hval' : ValidItems rem (items ++ []) := by simpa using hval
          have hcov' : Covers rem (items ++ []) T := by simpa using hcov
          exact checkLoop_sound ih rem hrem items [] hval' hok T hT hcov' ⟨x, hx, gx, hgx⟩

/-! ### Layer 5: Canonical (c0, c1) reduction via S_6 row permutation and final solution -/

set_option maxHeartbeats 4000000 in
private lemma checkPair_case_0 : checkPair 2 3 12 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma checkPair_case_1 : checkPair 3 3 28 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma checkPair_case_2 : checkPair 4 3 60 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma checkPair_case_3 : checkPair 2 3 5 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma checkPair_case_4 : checkPair 3 3 13 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma checkPair_case_5 : checkPair 4 3 29 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma checkPair_case_6 : checkPair 5 3 61 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma checkPair_case_7 : checkPair 3 3 7 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma checkPair_case_8 : checkPair 4 3 15 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma checkPair_case_9 : checkPair 5 3 31 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma checkPair_case_10 : checkPair 6 3 63 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma checkPair_case_11 : checkPair 3 7 56 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma checkPair_case_12 : checkPair 3 7 25 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma checkPair_case_13 : checkPair 4 7 57 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma checkPair_case_14 : checkPair 3 7 11 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma checkPair_case_15 : checkPair 4 7 27 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma checkPair_case_16 : checkPair 5 7 59 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma checkPair_case_17 : checkPair 4 7 15 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma checkPair_case_18 : checkPair 5 7 31 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma checkPair_case_19 : checkPair 6 7 63 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma checkPair_case_20 : checkPair 4 15 51 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma checkPair_case_21 : checkPair 4 15 23 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma checkPair_case_22 : checkPair 5 15 55 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma checkPair_case_23 : checkPair 5 15 31 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma checkPair_case_24 : checkPair 6 15 63 = true := by decide +kernel

private lemma checkPair_all25 :
    canonicalPairs25.all (fun p => checkPair p.1 p.2.1 p.2.2) = true := by
  simp only [canonicalPairs25, List.all_cons, List.all_nil, Bool.and_true,
    checkPair_case_0, checkPair_case_1, checkPair_case_2, checkPair_case_3, checkPair_case_4, checkPair_case_5, checkPair_case_6, checkPair_case_7, checkPair_case_8, checkPair_case_9, checkPair_case_10, checkPair_case_11, checkPair_case_12, checkPair_case_13, checkPair_case_14, checkPair_case_15, checkPair_case_16, checkPair_case_17, checkPair_case_18, checkPair_case_19, checkPair_case_20, checkPair_case_21, checkPair_case_22, checkPair_case_23, checkPair_case_24]

private def encodeCol (M : Fin 6 → Fin 6 → Bool) (j : Fin 6) : ℕ :=
  ∑ r : Fin 6, if M r j then 2 ^ r.val else 0

private lemma encodeCol_lt (M : Fin 6 → Fin 6 → Bool) (j : Fin 6) : encodeCol M j < 64 := by
  unfold encodeCol
  have h : (∑ r : Fin 6, if M r j then 2 ^ r.val else 0) ≤ ∑ r : Fin 6, (2 : ℕ) ^ r.val :=
    Finset.sum_le_sum fun r _ => by split_ifs; exact le_refl _; exact Nat.zero_le _
  have hsum : (∑ r : Fin 6, (2 : ℕ) ^ r.val) = 63 := by decide
  omega

private lemma testBit_six_bits :
    ∀ (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6),
      ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
       (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0)).testBit i.val =
      (match i with
        | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2
        | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  decide +kernel

private lemma testBit_encodeCol (M : Fin 6 → Fin 6 → Bool) (j r : Fin 6) :
    (encodeCol M j).testBit r.val = M r j := by
  unfold encodeCol
  have hsum : (∑ k : Fin 6, if M k j then (2 : ℕ) ^ k.val else 0) =
      (if M 0 j then 1 else 0) + (if M 1 j then 2 else 0) + (if M 2 j then 4 else 0) +
      (if M 3 j then 8 else 0) + (if M 4 j then 16 else 0) + (if M 5 j then 32 else 0) := by
    simp [Fin.sum_univ_six]
  rw [hsum, testBit_six_bits]
  fin_cases r <;> rfl

private def canonPermList (c0 c1 : ℕ) : List (Fin 6) :=
  let L11 := (List.finRange 6).filter fun r => c0.testBit r.val && c1.testBit r.val
  let L10 := (List.finRange 6).filter fun r => c0.testBit r.val && !c1.testBit r.val
  let L01 := (List.finRange 6).filter fun r => !c0.testBit r.val && c1.testBit r.val
  let L00 := (List.finRange 6).filter fun r => !c0.testBit r.val && !c1.testBit r.val
  L11 ++ L10 ++ L01 ++ L00

private def permByList (L : List (Fin 6)) (c : ℕ) : ℕ :=
  (List.finRange 6).foldl (fun acc r =>
    let idx := L[r.val]?.getD 0
    if c.testBit idx.val then acc + 2 ^ r.val else acc) 0

private def canonCheckAll : Bool :=
  (List.range 64).all fun c0 =>
    (List.range 64).all fun c1 =>
      let L := canonPermList c0 c1
      decide L.Nodup && (L.length == 6) &&
      (if c0 != c1 && 2 ≤ pop6 c0 && pop6 c0 ≤ 4 && pop6 c0 ≤ pop6 c1 then
        canonicalPairs25.contains (pop6 c1, permByList L c0, permByList L c1)
       else true)

private lemma canonCheckAll_eq_true : canonCheckAll = true := by decide +kernel

private lemma canonPermList_valid (c0 c1 : Fin 64) :
    (canonPermList c0.val c1.val).Nodup ∧ (canonPermList c0.val c1.val).length = 6 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp canonCheckAll_eq_true c0.val (List.mem_range.mpr c0.isLt))
    c1.val (List.mem_range.mpr c1.isLt)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact h.1

private lemma canonPermList_hits_25 (c0 c1 : Fin 64) (hne : c0 ≠ c1)
    (hw2 : 2 ≤ pop6 c0.val) (hw4 : pop6 c0.val ≤ 4) (hle : pop6 c0.val ≤ pop6 c1.val) :
    (pop6 c1.val, permByList (canonPermList c0.val c1.val) c0.val,
      permByList (canonPermList c0.val c1.val) c1.val) ∈ canonicalPairs25 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp canonCheckAll_eq_true c0.val (List.mem_range.mpr c0.isLt))
    c1.val (List.mem_range.mpr c1.isLt)
  have hne' : c0.val ≠ c1.val := fun he => hne (Fin.ext he)
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq] at h
  have hmem := h.2
  rw [if_pos ⟨⟨⟨hne', hw2⟩, hw4⟩, hle⟩] at hmem
  exact List.contains_iff_mem.mp hmem

private noncomputable def listEquiv (L : List (Fin 6)) (hnd : L.Nodup) (hlen : L.length = 6) : Fin 6 ≃ Fin 6 :=
  Equiv.ofBijective (fun r : Fin 6 => L[r.val]'(by omega)) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b hab => ?_, rfl⟩
    have hget := (List.Nodup.getElem_inj_iff hnd).mp hab
    exact Fin.ext hget)

private lemma foldl_six_eq :
    ∀ (b0 b1 b2 b3 b4 b5 : Bool),
      (let a0 := if b0 then 0 + 1 else 0
       let a1 := if b1 then a0 + 2 else a0
       let a2 := if b2 then a1 + 4 else a1
       let a3 := if b3 then a2 + 8 else a2
       let a4 := if b4 then a3 + 16 else a3
       if b5 then a4 + 32 else a4) =
      (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
      (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) := by
  decide +kernel

private lemma permByList_eq_encodeCol (L : List (Fin 6)) (hnd : L.Nodup) (hlen : L.length = 6)
    (M : Fin 6 → Fin 6 → Bool) (j : Fin 6) :
    permByList L (encodeCol M j) = encodeCol (fun r j' => M (listEquiv L hnd hlen r) j') j := by
  have hstep : ∀ (r : Fin 6), (encodeCol M j).testBit (L[r.val]?.getD 0).val =
      M (listEquiv L hnd hlen r) j := by
    intro r
    have hr : r.val < L.length := by omega
    rw [List.getElem?_eq_getElem hr, Option.getD_some, testBit_encodeCol]
    rfl
  unfold permByList
  simp only [List.finRange, List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil, hstep]
  unfold encodeCol
  simp only [Fin.sum_univ_six]
  exact foldl_six_eq _ _ _ _ _ _

private lemma pop6_permByList (L : List (Fin 6)) (hnd : L.Nodup) (hlen : L.length = 6)
    (c : ℕ) (hc : c < 64) : pop6 (permByList L c) = pop6 c := by
  have hpop6 : ∀ x : Fin 64, pop6 x.val = (Finset.univ.filter fun r : Fin 6 => x.val.testBit r.val).card := by
    decide +kernel
  let σ := listEquiv L hnd hlen
  let M : Fin 6 → Fin 6 → Bool := fun r _ => c.testBit r.val
  have hcM : encodeCol M 0 = c := by
    apply Nat.eq_of_testBit_eq
    intro s
    by_cases hs : s < 6
    · exact testBit_encodeCol M 0 ⟨s, hs⟩
    · have h2s : 64 ≤ 2 ^ s := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 6 ≤ s)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (encodeCol_lt M 0) h2s),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hc h2s)]
  have hpermM : permByList L c = encodeCol (fun r j => M (σ r) j) 0 := by
    rw [← hcM]; exact permByList_eq_encodeCol L hnd hlen M 0
  have hlt : permByList L c < 64 := by rw [hpermM]; exact encodeCol_lt _ 0
  rw [hpop6 ⟨permByList L c, hlt⟩, hpop6 ⟨c, hc⟩]
  refine Finset.card_bij (fun r _ => σ r) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    rw [hpermM, testBit_encodeCol] at hr
    exact hr
  · intro r₁ _ r₂ _ h; exact σ.injective h
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    refine ⟨σ.symm r, ?_, σ.apply_symm_apply r⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpermM, testBit_encodeCol]
    simpa [M] using hr

lemma exists_good_pairing_for_M (M : Fin 6 → Fin 6 → Bool) :
    ∃ (e : Fin 3 × Bool ≃ Fin 6) (r : Fin 6 → Fin 3 → Fin 5),
      (∀ i b, M (e (i, false)) b = true ↔ (r b i = 1 ∨ r b i = 2)) ∧
      (∀ i b, M (e (i, true)) b = true ↔ (r b i = 2 ∨ r b i = 3)) ∧
      (∀ b c : Fin 6, b ≠ c → ∃ i : Fin 3, r c i ≤ r b i) := by
  -- Helper: from a row permutation σ and k < 120 killing no pair of columns of M', build (e, r) for M
  have build_from : ∀ (σ : Fin 6 ≃ Fin 6) (k : ℕ) (hk : k < 120),
      (∀ b c : Fin 6, (killMask (encodeCol (fun r j => M (σ r) j) b)
                                (encodeCol (fun r j => M (σ r) j) c)).testBit k = false) →
      ∃ (e : Fin 3 × Bool ≃ Fin 6) (r : Fin 6 → Fin 3 → Fin 5),
        (∀ i b, M (e (i, false)) b = true ↔ (r b i = 1 ∨ r b i = 2)) ∧
        (∀ i b, M (e (i, true)) b = true ↔ (r b i = 2 ∨ r b i = 3)) ∧
        (∀ b c : Fin 6, b ≠ c → ∃ i : Fin 3, r c i ≤ r b i) := by
    intro σ k hk hkill
    let ps := orientedList[k]'(by rw [orientedList_length]; exact hk)
    have hnd : (opairList ps).Nodup := by
      have hmem : ps ∈ orientedList := List.getElem_mem _
      exact of_decide_eq_true (List.all_eq_true.mp orientedList_nodup ps hmem)
    let e' := opairEquiv ps hnd
    let M' : Fin 6 → Fin 6 → Bool := fun r j => M (σ r) j
    let r : Fin 6 → Fin 3 → Fin 5 := fun b => compRank ps (encodeCol M' b)
    refine ⟨e'.trans σ, r, ?_, ?_, ?_⟩
    · intro i b
      have hm := (compRank_matches ps (encodeCol M' b) i).1
      rw [testBit_encodeCol] at hm
      exact hm
    · intro i b
      have hm := (compRank_matches ps (encodeCol M' b) i).2
      rw [testBit_encodeCol] at hm
      exact hm
    · intro b c _
      exact not_strictBelow_of_killMask_false _ _ k (encodeCol_lt M' b) (encodeCol_lt M' c) hk (hkill b c)
  let S : Finset ℕ := (Finset.univ.image (encodeCol M)).filter (fun c => 2 ≤ pop6 c)
  have hS_lt : ∀ c ∈ S, c < 64 := by
    intro c hc
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hc).1
    exact encodeCol_lt M j
  have hS_card : S.card ≤ 6 := by
    calc S.card ≤ (Finset.univ.image (encodeCol M)).card := Finset.card_filter_le _ _
      _ ≤ (Finset.univ : Finset (Fin 6)).card := Finset.card_image_le
      _ = 6 := by simp
  by_cases htriv : S.card ≤ 1 ∨ ∀ c ∈ S, 5 ≤ pop6 c
  · -- k = 0 works directly with σ = Equiv.refl
    apply build_from (Equiv.refl (Fin 6)) 0 (by decide)
    intro b c
    dsimp only [Equiv.refl_apply]
    set cb := encodeCol M b
    set cc := encodeCol M c
    have hblt : cb < 64 := encodeCol_lt M b
    have hclt : cc < 64 := encodeCol_lt M c
    by_cases hlb : pop6 cb < 2
    · rw [killMask_light_zero cb cc hblt hclt hlb, Nat.zero_testBit]
    · by_cases hlc : pop6 cc < 2
      · rw [killMask_symm cb cc hblt hclt, killMask_light_zero cc cb hclt hblt hlc, Nat.zero_testBit]
      · have hbS : cb ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩, by omega⟩
        have hcS : cc ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨c, Finset.mem_univ c, rfl⟩, by omega⟩
        rcases htriv with hle1 | hall5
        · have heq : cb = cc := Finset.card_le_one.mp hle1 cb hbS cc hcS
          rw [heq, killMask_self cc hclt, Nat.zero_testBit]
        · rw [killMask_heavy_zero cb cc hblt hclt (hall5 cb hbS) (hall5 cc hcS), Nat.zero_testBit]
  · push Not at htriv
    rcases htriv with ⟨hS2, c_lo, hc_lo_mem, hc_lo_lt⟩
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨c0, hc0_mem, hc0_min⟩ := Finset.exists_min_image S pop6 hSne
    have hc0_w2 : 2 ≤ pop6 c0 := (Finset.mem_filter.mp hc0_mem).2
    have hc0_w4 : pop6 c0 ≤ 4 := le_trans (hc0_min c_lo hc_lo_mem) (by omega)
    have hSerase_ne : (S.erase c0).Nonempty := by
      have : 0 < (S.erase c0).card := by rw [Finset.card_erase_of_mem hc0_mem]; omega
      exact Finset.card_pos.mp this
    obtain ⟨c1, hc1_mem, hc1_min⟩ := Finset.exists_min_image (S.erase c0) pop6 hSerase_ne
    have hc1_ne : c1 ≠ c0 := (Finset.mem_erase.mp hc1_mem).1
    have hc1_S : c1 ∈ S := (Finset.mem_erase.mp hc1_mem).2
    have hc0_le_c1 : pop6 c0 ≤ pop6 c1 := hc0_min c1 hc1_S
    have hc0_lt : c0 < 64 := hS_lt c0 hc0_mem
    have hc1_lt : c1 < 64 := hS_lt c1 hc1_S
    let L := canonPermList c0 c1
    have hL := canonPermList_valid ⟨c0, hc0_lt⟩ ⟨c1, hc1_lt⟩
    let σ := listEquiv L hL.1 hL.2
    let M' : Fin 6 → Fin 6 → Bool := fun r j => M (σ r) j
    let c0' := permByList L c0
    let c1' := permByList L c1
    have hhit := canonPermList_hits_25 ⟨c0, hc0_lt⟩ ⟨c1, hc1_lt⟩
      (fun h => hc1_ne (congrArg Fin.val h).symm) hc0_w2 hc0_w4 hc0_le_c1
    have hcp : checkPair (pop6 c1) c0' c1' = true :=
      List.all_eq_true.mp checkPair_all25 (pop6 c1, c0', c1') hhit
    -- Apply checkNoCover_sound to T = (S'.erase c0').erase c1'
    let S' : Finset ℕ := (Finset.univ.image (encodeCol M')).filter (fun c => 2 ≤ pop6 c)
    have hS'_eq : S' = S.image (permByList L) := by
      ext x
      simp only [S', S, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨j, rfl⟩, hx2⟩
        refine ⟨encodeCol M j, ⟨⟨j, rfl⟩, ?_⟩, permByList_eq_encodeCol L hL.1 hL.2 M j⟩
        rw [← pop6_permByList L hL.1 hL.2 _ (encodeCol_lt M j), permByList_eq_encodeCol L hL.1 hL.2 M j]
        exact hx2
      · rintro ⟨y, ⟨⟨j, rfl⟩, hy2⟩, rfl⟩
        refine ⟨⟨j, (permByList_eq_encodeCol L hL.1 hL.2 M j).symm⟩, ?_⟩
        rw [pop6_permByList L hL.1 hL.2 _ (encodeCol_lt M j)]
        exact hy2
    have hc0'_S' : c0' ∈ S' := by rw [hS'_eq]; exact Finset.mem_image.mpr ⟨c0, hc0_mem, rfl⟩
    have hc1'_S' : c1' ∈ S' := by rw [hS'_eq]; exact Finset.mem_image.mpr ⟨c1, hc1_S, rfl⟩
    have hperm_inj : ∀ a < 64, ∀ b < 64, permByList L a = permByList L b → a = b := by
      intro a ha b hb hab
      let Ma : Fin 6 → Fin 6 → Bool := fun r _ => a.testBit r.val
      let Mb : Fin 6 → Fin 6 → Bool := fun r _ => b.testBit r.val
      have haM : encodeCol Ma 0 = a := by
        apply Nat.eq_of_testBit_eq; intro s
        by_cases hs : s < 6
        · exact testBit_encodeCol Ma 0 ⟨s, hs⟩
        · have h2s : 64 ≤ 2 ^ s := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 6 ≤ s)
          rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (encodeCol_lt Ma 0) h2s),
              Nat.testBit_lt_two_pow (lt_of_lt_of_le ha h2s)]
      have hbM : encodeCol Mb 0 = b := by
        apply Nat.eq_of_testBit_eq; intro s
        by_cases hs : s < 6
        · exact testBit_encodeCol Mb 0 ⟨s, hs⟩
        · have h2s : 64 ≤ 2 ^ s := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 6 ≤ s)
          rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (encodeCol_lt Mb 0) h2s),
              Nat.testBit_lt_two_pow (lt_of_lt_of_le hb h2s)]
      rw [← haM, ← hbM, permByList_eq_encodeCol L hL.1 hL.2 Ma 0, permByList_eq_encodeCol L hL.1 hL.2 Mb 0] at hab
      apply Nat.eq_of_testBit_eq; intro s
      by_cases hs : s < 6
      · have hr := congrArg (fun n => n.testBit (σ.symm ⟨s, hs⟩).val) hab
        rw [testBit_encodeCol, testBit_encodeCol] at hr
        change a.testBit (σ (σ.symm ⟨s, hs⟩)).val = b.testBit (σ (σ.symm ⟨s, hs⟩)).val at hr
        simpa using hr
      · have h2s : 64 ≤ 2 ^ s := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 6 ≤ s)
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha h2s),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hb h2s)]
    have hc1'_ne : c1' ≠ c0' := fun h => hc1_ne (hperm_inj c1 hc1_lt c0 hc0_lt h)
    let T := (S'.erase c0').erase c1'
    have hS'_card : S'.card ≤ 6 := by
      rw [hS'_eq]; exact Finset.card_image_le.trans hS_card
    have hT_card : T.card ≤ 4 := by
      have h1 : (S'.erase c0').card = S'.card - 1 := Finset.card_erase_of_mem hc0'_S'
      have h2 : c1' ∈ S'.erase c0' := Finset.mem_erase.mpr ⟨hc1'_ne, hc1'_S'⟩
      have h3 : T.card = (S'.erase c0').card - 1 := Finset.card_erase_of_mem h2
      omega
    set rem0 := subMask fullMask (killMask c0' c1')
    let pool := (List.range 64).filter (fun c => pop6 c >= pop6 c1 && c != c0' && c != c1')
    let items := pool.map (fun x => (x, ((killTree.get 32 c0').get 32 x ||| (killTree.get 32 c1').get 32 x) &&& rem0))
    have hrem0_lt : rem0 < 2 ^ 120 := subMask_lt fullMask_lt _
    have hval0 : ValidItems rem0 items := by
      refine ⟨?_, ?_⟩
      · have hmap : items.map Prod.fst = pool := by simp [items, List.map_map, Function.comp_def]
        rw [hmap]
        exact (List.nodup_range (n := 64)).filter _
      · intro p hp
        rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩
        have hx64 : x < 64 := List.mem_range.mp (List.mem_filter.mp hx).1
        refine ⟨hx64, lt_of_le_of_lt Nat.and_le_right hrem0_lt, fun s _ hs => ?_⟩
        rw [Nat.testBit_and, Bool.and_eq_true] at hs
        exact hs.2
    have hnotcov : ¬ Covers rem0 items T :=
      checkNoCover_sound 4 rem0 items hrem0_lt hval0 hcp T hT_card
    have hT_in_items : ∀ x ∈ T, ∃ gx, (x, gx) ∈ items := by
      intro x hx
      have hx1 : x ≠ c1' := (Finset.mem_erase.mp hx).1
      have hx0 : x ≠ c0' := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      have hxS' : x ∈ S' := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
      rw [hS'_eq] at hxS'
      obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp hxS'
      have hy_lt : y < 64 := hS_lt y hyS
      have hy_ne0 : y ≠ c0 := fun h => hx0 (h ▸ rfl)
      have hy_ge : pop6 c1 ≤ pop6 y := hc1_min y (Finset.mem_erase.mpr ⟨hy_ne0, hyS⟩)
      have hx_ge : pop6 c1 ≤ pop6 (permByList L y) := by
        rw [pop6_permByList L hL.1 hL.2 y hy_lt]; exact hy_ge
      have hx_lt : permByList L y < 64 := by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hyS).1
        rw [permByList_eq_encodeCol L hL.1 hL.2 M j]; exact encodeCol_lt M' j
      have hx_pool : permByList L y ∈ pool := by
        simp only [pool, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
          bne_iff_ne, ne_eq]
        exact ⟨hx_lt, ⟨hx_ge, hx0⟩, hx1⟩
      exact ⟨_, List.mem_map.mpr ⟨permByList L y, hx_pool, rfl⟩⟩
    -- Extract surviving k < 120!
    have hex_k : ∃ k < 120, rem0.testBit k = true ∧
        (∀ x ∈ T, ∀ gx, (x, gx) ∈ items → gx.testBit k = false) ∧
        (∀ x ∈ T, ∀ y ∈ T, (killMask x y).testBit k = false) := by
      by_contra hnone
      apply hnotcov
      refine ⟨hT_in_items, fun s hs hbit => ?_⟩
      by_contra hnot
      push Not at hnot
      apply hnone
      refine ⟨s, hs, hbit, ?_, ?_⟩
      · intro x hx gx hgx
        exact Bool.eq_false_iff.mpr (hnot.1 x hx gx hgx)
      · intro x hx y hy
        exact Bool.eq_false_iff.mpr (hnot.2 x hx y hy)
    obtain ⟨k, hk, hrem_k, hgx_k, hxy_k⟩ := hex_k
    rw [testBit_subMask fullMask (killMask c0' c1') k hk, testBit_fullMask k hk,
        Bool.true_and, Bool.not_eq_true'] at hrem_k
    have hc0'_lt : c0' < 64 := by
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hc0_mem).1
      change permByList L c0 < 64
      rw [← hj, permByList_eq_encodeCol L hL.1 hL.2 M j]; exact encodeCol_lt M' j
    have hc1'_lt : c1' < 64 := by
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hc1_S).1
      change permByList L c1 < 64
      rw [← hj, permByList_eq_encodeCol L hL.1 hL.2 M j]; exact encodeCol_lt M' j
    have hT_kill01 : ∀ x ∈ T, (killMask c0' x).testBit k = false ∧ (killMask c1' x).testBit k = false := by
      intro x hx
      obtain ⟨gx, hgx⟩ := hT_in_items x hx
      have hmem := hgx
      rcases List.mem_map.mp hmem with ⟨x', hx'_pool, heq⟩
      have hxx' : x' = x := (Prod.mk.inj heq).1
      rw [hxx'] at heq
      have hgx_def : gx = ((killTree.get 32 c0').get 32 x ||| (killTree.get 32 c1').get 32 x) &&& rem0 :=
        (Prod.mk.inj heq).2.symm
      have hf := hgx_k x hx gx hgx
      rw [hgx_def, Nat.testBit_and, Nat.testBit_or,
          show rem0.testBit k = true by
            rw [testBit_subMask fullMask (killMask c0' c1') k hk, testBit_fullMask k hk, hrem_k]; rfl,
          Bool.and_true, Bool.or_eq_false_iff] at hf
      exact hf
    apply build_from σ k hk
    intro b c
    set cb := encodeCol M' b
    set cc := encodeCol M' c
    have hblt : cb < 64 := encodeCol_lt M' b
    have hclt : cc < 64 := encodeCol_lt M' c
    by_cases hlb : pop6 cb < 2
    · rw [killMask_light_zero cb cc hblt hclt hlb, Nat.zero_testBit]
    · by_cases hlc : pop6 cc < 2
      · rw [killMask_symm cb cc hblt hclt, killMask_light_zero cc cb hclt hblt hlc, Nat.zero_testBit]
      · have hbS' : cb ∈ S' := Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩, by omega⟩
        have hcS' : cc ∈ S' := Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨c, Finset.mem_univ c, rfl⟩, by omega⟩
        by_cases hb0 : cb = c0'
        · rw [hb0]
          by_cases hc0 : cc = c0'
          · rw [hc0, killMask_self _ hc0'_lt, Nat.zero_testBit]
          · by_cases hc1 : cc = c1'
            · rw [hc1]; exact hrem_k
            · exact (hT_kill01 cc (Finset.mem_erase.mpr ⟨hc1, Finset.mem_erase.mpr ⟨hc0, hcS'⟩⟩)).1
        · by_cases hb1 : cb = c1'
          · rw [hb1]
            by_cases hc0 : cc = c0'
            · rw [hc0, killMask_symm _ _ hc1'_lt hc0'_lt]; exact hrem_k
            · by_cases hc1 : cc = c1'
              · rw [hc1, killMask_self _ hc1'_lt, Nat.zero_testBit]
              · exact (hT_kill01 cc (Finset.mem_erase.mpr ⟨hc1, Finset.mem_erase.mpr ⟨hc0, hcS'⟩⟩)).2
          · have hbT : cb ∈ T := Finset.mem_erase.mpr ⟨hb1, Finset.mem_erase.mpr ⟨hb0, hbS'⟩⟩
            by_cases hc0 : cc = c0'
            · rw [hc0, killMask_symm _ _ hblt hc0'_lt]; exact (hT_kill01 cb hbT).1
            · by_cases hc1 : cc = c1'
              · rw [hc1, killMask_symm _ _ hblt hc1'_lt]; exact (hT_kill01 cb hbT).2
              · exact hxy_k cb hbT cc (Finset.mem_erase.mpr ⟨hc1, Finset.mem_erase.mpr ⟨hc0, hcS'⟩⟩)

end OMA.Bipartite6x6

theorem OMA.solution : OMA.R_wp_bipartite_graph_R1_H3_R1.H1 := by
  intro M
  obtain ⟨e, r, h0, h1, hno⟩ := OMA.Bipartite6x6.exists_good_pairing_for_M M
  exact ⟨OMA.Bipartite6x6.cyclicWord e r, OMA.Bipartite6x6.represents_of_ranks M e r h0 h1 hno⟩
