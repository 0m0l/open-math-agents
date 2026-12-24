import OMAReductions.R_wp_bipartite_graph_R1_H3_R1

namespace OMA.Bipartite8x8

open OMA.S_wp_bipartite_graph

/-! ### Layers 1-3: Cyclic 4-block word representant from ranks with no StrictBelow pair -/

private def rankKey (r : Fin 8 → Fin 4 → Fin 5) (i : Fin 4) (b : Fin 8) : ℕ :=
  ((r b i).val * 17 + (16 - ((r b 0).val + (r b 1).val + (r b 2).val + (r b 3).val))) * 8 +
    (if i = 0 then b.val else 7 - b.val)

private lemma rankKey_injective (r : Fin 8 → Fin 4 → Fin 5) (i : Fin 4) :
    Function.Injective (rankKey r i) := by
  intro a b h
  unfold rankKey at h
  have ha : a.val < 8 := a.isLt
  have hb : b.val < 8 := b.isLt
  by_cases hi : i = 0 <;> simp only [hi, ↓reduceIte] at h <;> exact Fin.ext (by omega)

private lemma rank_le_of_rankKey_lt (r : Fin 8 → Fin 4 → Fin 5) (i : Fin 4) {x y : Fin 8}
    (hxy : rankKey r i x < rankKey r i y) : (r x i).val ≤ (r y i).val := by
  unfold rankKey at hxy
  have hx := x.isLt; have hy := y.isLt
  have hsx : 16 - ((r x 0).val + (r x 1).val + (r x 2).val + (r x 3).val) ≤ 16 := Nat.sub_le _ _
  have hsy : 16 - ((r y 0).val + (r y 1).val + (r y 2).val + (r y 3).val) ≤ 16 := Nat.sub_le _ _
  by_cases hi : i = 0
  · subst hi; simp only [↓reduceIte] at hxy; omega
  · simp only [hi, ↓reduceIte] at hxy; omega

private lemma not_all_rankKey_lt (r : Fin 8 → Fin 4 → Fin 5)
    (hno : ∀ b c : Fin 8, b ≠ c → ∃ i : Fin 4, r c i ≤ r b i)
    {b c : Fin 8} (hbc : b ≠ c) :
    ¬ (rankKey r 0 b < rankKey r 0 c ∧
       rankKey r 1 b < rankKey r 1 c ∧
       rankKey r 2 b < rankKey r 2 c ∧
       rankKey r 3 b < rankKey r 3 c) := by
  rintro ⟨h0, h1, h2, h3⟩
  have hle0 := rank_le_of_rankKey_lt r 0 h0
  have hle1 := rank_le_of_rankKey_lt r 1 h1
  have hle2 := rank_le_of_rankKey_lt r 2 h2
  have hle3 := rank_le_of_rankKey_lt r 3 h3
  unfold rankKey at h0 h1 h2 h3
  simp only [↓reduceIte, show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
    show (3 : Fin 4) ≠ 0 by decide] at h0 h1 h2 h3
  have hb0 := (r b 0).isLt; have hb1 := (r b 1).isLt; have hb2 := (r b 2).isLt; have hb3 := (r b 3).isLt
  have hc0 := (r c 0).isLt; have hc1 := (r c 1).isLt; have hc2 := (r c 2).isLt; have hc3 := (r c 3).isLt
  have hbv := b.isLt; have hcv := c.isLt
  have hne_val : b.val ≠ c.val := fun h => hbc (Fin.ext h)
  obtain ⟨i, hi⟩ := hno b c hbc
  fin_cases i
  · have : (r c 0).val ≤ (r b 0).val := hi; omega
  · have : (r c 1).val ≤ (r b 1).val := hi; omega
  · have : (r c 2).val ≤ (r b 2).val := hi; omega
  · have : (r c 3).val ≤ (r b 3).val := hi; omega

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

private def blockOrder (r : Fin 8 → Fin 4 → Fin 5) (i : Fin 4) : List (Fin 8) :=
  (List.finRange 8).mergeSort (fun a b => decide (rankKey r i a ≤ rankKey r i b))

private lemma blockOrder_perm (r : Fin 8 → Fin 4 → Fin 5) (i : Fin 4) :
    (blockOrder r i).Perm (List.finRange 8) :=
  List.mergeSort_perm _ _

private lemma blockOrder_nodup (r : Fin 8 → Fin 4 → Fin 5) (i : Fin 4) :
    (blockOrder r i).Nodup :=
  (blockOrder_perm r i).nodup_iff.mpr (List.nodup_finRange 8)

private lemma mem_blockOrder (r : Fin 8 → Fin 4 → Fin 5) (i : Fin 4) (b : Fin 8) :
    b ∈ blockOrder r i :=
  (blockOrder_perm r i).mem_iff.mpr (List.mem_finRange b)

private lemma blockOrder_count (r : Fin 8 → Fin 4 → Fin 5) (i : Fin 4) (b : Fin 8) :
    (blockOrder r i).count b = 1 :=
  List.count_eq_one_of_mem (blockOrder_nodup r i) (mem_blockOrder r i b)

private lemma blockOrder_pairwise (r : Fin 8 → Fin 4 → Fin 5) (i : Fin 4) :
    (blockOrder r i).Pairwise (fun a b => rankKey r i a ≤ rankKey r i b) := by
  have h := List.pairwise_mergeSort (le := fun a b => decide (rankKey r i a ≤ rankKey r i b))
    (fun a b c hab hbc => by
      simp only [decide_eq_true_eq] at hab hbc ⊢
      exact le_trans hab hbc)
    (fun a b => by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact le_total _ _)
    (List.finRange 8)
  exact h.imp (fun hab => of_decide_eq_true hab)

private def gap (r : Fin 8 → Fin 4 → Fin 5) (i : Fin 4) (q : Fin 5) : List (Fin 8 ⊕ Fin 8) :=
  ((blockOrder r i).filter fun b => decide (r b i = q)).map Sum.inr

private def block (e : Fin 4 × Bool ≃ Fin 8) (r : Fin 8 → Fin 4 → Fin 5) (i : Fin 4) :
    List (Fin 8 ⊕ Fin 8) :=
  gap r i 0 ++ [Sum.inl (e (i, false))] ++
  gap r i 1 ++ [Sum.inl (e (i, true))] ++
  gap r i 2 ++ [Sum.inl (e (i, false))] ++
  gap r i 3 ++ [Sum.inl (e (i, true))] ++
  gap r i 4

private def sep (e : Fin 4 × Bool ≃ Fin 8) (j1 j2 : Fin 4) : List (Fin 8 ⊕ Fin 8) :=
  [Sum.inl (e (j1, true)), Sum.inl (e (j1, false)),
   Sum.inl (e (j2, true)), Sum.inl (e (j2, false))]

def cyclicWord (e : Fin 4 × Bool ≃ Fin 8) (r : Fin 8 → Fin 4 → Fin 5) :
    List (Fin 8 ⊕ Fin 8) :=
  block e r 0 ++ sep e 2 3 ++
  block e r 1 ++ sep e 3 0 ++
  block e r 2 ++ sep e 0 1 ++
  block e r 3 ++ sep e 1 2

private lemma count_eq_countP_eq (l : List (Fin 8 ⊕ Fin 8)) (v : Fin 8 ⊕ Fin 8) :
    @List.count (Fin 8 ⊕ Fin 8) instBEqOfDecidableEq v l = l.countP (fun x => decide (x = v)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.count_cons, List.countP_cons, beq_iff_eq, decide_eq_true_eq,
      eq_comm (a := x) (b := v), ih]

private lemma countP_gap_inl (r : Fin 8 → Fin 4 → Fin 5) (i : Fin 4) (q : Fin 5) (a : Fin 8) :
    (gap r i q).countP (fun x => decide (x = Sum.inl a)) = 0 := by
  simp [gap, List.countP_map]

private lemma countP_gap_inr (r : Fin 8 → Fin 4 → Fin 5) (i : Fin 4) (q : Fin 5) (b : Fin 8) :
    (gap r i q).countP (fun x => decide (x = Sum.inr b)) = if r b i = q then 1 else 0 := by
  rw [gap, List.countP_map]
  have h1 : ((fun x : Fin 8 ⊕ Fin 8 => decide (x = Sum.inr b)) ∘ Sum.inr) =
      (fun x : Fin 8 => decide (x = b)) := by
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

private lemma countP_block_inr (e : Fin 4 × Bool ≃ Fin 8) (r : Fin 8 → Fin 4 → Fin 5)
    (i : Fin 4) (b : Fin 8) :
    (block e r i).countP (fun x => decide (x = Sum.inr b)) = 1 := by
  simp only [block, List.countP_append, List.countP_cons, List.countP_nil,
    countP_gap_inr, reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
  generalize hq : r b i = q
  fin_cases q <;> decide

private lemma countP_block_inl (e : Fin 4 × Bool ≃ Fin 8) (r : Fin 8 → Fin 4 → Fin 5)
    (i j : Fin 4) (s : Bool) :
    (block e r i).countP (fun x => decide (x = Sum.inl (e (j, s)))) = if i = j then 2 else 0 := by
  simp only [block, List.countP_append, List.countP_cons, List.countP_nil,
    countP_gap_inl, Sum.inl.injEq, e.injective.eq_iff, Prod.mk.injEq, add_zero, zero_add]
  fin_cases i <;> fin_cases j <;> cases s <;> decide

private lemma countP_sep_inr (e : Fin 4 × Bool ≃ Fin 8) (j1 j2 : Fin 4) (b : Fin 8) :
    (sep e j1 j2).countP (fun x => decide (x = Sum.inr b)) = 0 := by
  simp [sep]

private lemma countP_sep_inl (e : Fin 4 × Bool ≃ Fin 8) (j1 j2 k : Fin 4) (s : Bool) :
    (sep e j1 j2).countP (fun x => decide (x = Sum.inl (e (k, s)))) =
      (if j1 = k then 1 else 0) + (if j2 = k then 1 else 0) := by
  simp only [sep, List.countP_cons, List.countP_nil,
    Sum.inl.injEq, e.injective.eq_iff, Prod.mk.injEq]
  fin_cases j1 <;> fin_cases j2 <;> fin_cases k <;> cases s <;> decide

private lemma cyclicWord_count (e : Fin 4 × Bool ≃ Fin 8) (r : Fin 8 → Fin 4 → Fin 5)
    (v : Fin 8 ⊕ Fin 8) :
    @List.count (Fin 8 ⊕ Fin 8) instBEqOfDecidableEq v (cyclicWord e r) = 4 := by
  rw [count_eq_countP_eq]
  cases v with
  | inl a =>
    obtain ⟨⟨k, s⟩, rfl⟩ := e.surjective a
    simp only [cyclicWord, List.countP_append, countP_block_inl, countP_sep_inl]
    fin_cases k <;> decide
  | inr b =>
    simp only [cyclicWord, List.countP_append, countP_block_inr, countP_sep_inr]

private lemma filter_gap_inl_inl (r : Fin 8 → Fin 4 → Fin 5) (i : Fin 4) (q : Fin 5)
    (a₁ a₂ : Fin 8) :
    (gap r i q).filter (fun x => decide (x = Sum.inl a₁ ∨ x = Sum.inl a₂)) = [] := by
  simp [gap, List.filter_map]

private def inlSkeleton : List (Fin 4 × Bool) :=
  [(0, false), (0, true), (0, false), (0, true), (2, true), (2, false), (3, true), (3, false),
   (1, false), (1, true), (1, false), (1, true), (3, true), (3, false), (0, true), (0, false),
   (2, false), (2, true), (2, false), (2, true), (0, true), (0, false), (1, true), (1, false),
   (3, false), (3, true), (3, false), (3, true), (1, true), (1, false), (2, true), (2, false)]

private lemma inlSkeleton_no_alt :
    ∀ p₁ p₂ : Fin 4 × Bool, p₁ ≠ p₂ →
      ¬ List.IsChain (· ≠ ·) (inlSkeleton.filter (fun x => decide (x = p₁ ∨ x = p₂))) := by
  decide

private lemma not_alternate_inl_inl (e : Fin 4 × Bool ≃ Fin 8) (r : Fin 8 → Fin 4 → Fin 5)
    (a₁ a₂ : Fin 8) (hne : a₁ ≠ a₂) :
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

private lemma filter_gap_inl_inr (r : Fin 8 → Fin 4 → Fin 5) (i : Fin 4) (q : Fin 5)
    (a b : Fin 8) :
    (gap r i q).filter (fun x => decide (x = Sum.inl a ∨ x = Sum.inr b)) =
      if r b i = q then [Sum.inr b] else [] := by
  rw [gap, List.filter_map]
  have hpred : ((fun x : Fin 8 ⊕ Fin 8 => decide (x = Sum.inl a ∨ x = Sum.inr b)) ∘ Sum.inr) =
      (fun x : Fin 8 => decide (x = b)) := by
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
        have hf : (fun x : Fin 8 => x == b) = (fun x : Fin 8 => decide (x = b)) := by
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

private def mixBlock (hit : Bool) (s : Bool) (q : Fin 5) : List Bool :=
  if hit then
    (if q = 0 then [false] else []) ++ (if s = false then [true] else []) ++
    (if q = 1 then [false] else []) ++ (if s = true then [true] else []) ++
    (if q = 2 then [false] else []) ++ (if s = false then [true] else []) ++
    (if q = 3 then [false] else []) ++ (if s = true then [true] else []) ++
    (if q = 4 then [false] else [])
  else [false]

private def mixWord (i : Fin 4) (s : Bool) (q : Fin 5) : List Bool :=
  mixBlock (decide (i = 0)) s q ++ (if i = 2 ∨ i = 3 then [true] else []) ++
  mixBlock (decide (i = 1)) s q ++ (if i = 3 ∨ i = 0 then [true] else []) ++
  mixBlock (decide (i = 2)) s q ++ (if i = 0 ∨ i = 1 then [true] else []) ++
  mixBlock (decide (i = 3)) s q ++ (if i = 1 ∨ i = 2 then [true] else [])

private lemma mixWord_alt_iff :
    ∀ (i : Fin 4) (s : Bool) (q : Fin 5),
      List.IsChain (· ≠ ·) (mixWord i s q) ↔
        (if s = false then q = 1 ∨ q = 2 else q = 2 ∨ q = 3) := by
  decide

private lemma filter_block_inl_inr (e : Fin 4 × Bool ≃ Fin 8) (r : Fin 8 → Fin 4 → Fin 5)
    (j i : Fin 4) (s : Bool) (b : Fin 8) :
    (block e r j).filter (fun x => decide (x = Sum.inl (e (i, s)) ∨ x = Sum.inr b)) =
      (mixBlock (decide (i = j)) s (r b i)).map (fun t => if t then Sum.inl (e (i, s)) else Sum.inr b) := by
  simp only [block, mixBlock, List.filter_append, filter_gap_inl_inr, List.filter_cons, List.filter_nil,
    Sum.inl.injEq, e.injective.eq_iff, Prod.mk.injEq, reduceCtorEq, or_false]
  by_cases hij : i = j
  · subst hij
    generalize hq : r b i = q
    cases s <;> fin_cases q <;> simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, decide_false, Bool.false_eq_true, ↓reduceIte, false_and, List.append_nil,
      List.map_cons, List.map_nil]
    generalize hq : r b j = q
    fin_cases q <;> simp

private lemma filter_sep_inl_inr (e : Fin 4 × Bool ≃ Fin 8) (j1 j2 i : Fin 4) (hne : j1 ≠ j2)
    (s : Bool) (b : Fin 8) :
    (sep e j1 j2).filter (fun x => decide (x = Sum.inl (e (i, s)) ∨ x = Sum.inr b)) =
      (if i = j1 ∨ i = j2 then [true] else []).map
        (fun t => if t then Sum.inl (e (i, s)) else Sum.inr b) := by
  simp only [sep, List.filter_cons, List.filter_nil, Sum.inl.injEq, e.injective.eq_iff,
    Prod.mk.injEq, reduceCtorEq, or_false]
  by_cases h1 : i = j1
  · subst h1
    have h2 : j2 ≠ i := Ne.symm hne
    cases s <;> simp [h2]
  · by_cases h2 : i = j2
    · subst h2
      have h1' : j1 ≠ i := hne
      cases s <;> simp [h1']
    · have h1' : j1 ≠ i := Ne.symm h1
      have h2' : j2 ≠ i := Ne.symm h2
      simp [h1, h2, h1', h2']

private lemma alternate_inl_inr (e : Fin 4 × Bool ≃ Fin 8) (r : Fin 8 → Fin 4 → Fin 5)
    (i : Fin 4) (s : Bool) (b : Fin 8) :
    Alternate (cyclicWord e r) (Sum.inl (e (i, s))) (Sum.inr b) ↔
      if s = false then r b i = 1 ∨ r b i = 2 else r b i = 2 ∨ r b i = 3 := by
  let f : Bool → Fin 8 ⊕ Fin 8 := fun t => if t then Sum.inl (e (i, s)) else Sum.inr b
  have hf_inj : Function.Injective f := by
    intro x y h
    cases x <;> cases y <;> simp [f] at h ⊢
  have hfilt :
      (cyclicWord e r).filter (fun x => decide (x = Sum.inl (e (i, s)) ∨ x = Sum.inr b)) =
      (mixWord i s (r b i)).map f := by
    simp only [cyclicWord, mixWord, List.filter_append, filter_block_inl_inr,
      filter_sep_inl_inr e 2 3 i (by decide),
      filter_sep_inl_inr e 3 0 i (by decide),
      filter_sep_inl_inr e 0 1 i (by decide),
      filter_sep_inl_inr e 1 2 i (by decide),
      List.map_append, f]
  unfold Alternate
  rw [hfilt, List.isChain_map]
  have hchain : List.IsChain (fun x y => f x ≠ f y) (mixWord i s (r b i)) ↔
      List.IsChain (· ≠ ·) (mixWord i s (r b i)) := by
    constructor <;> intro hc <;> exact hc.imp fun {x y} hxy => by
      first | exact fun h => hxy (congrArg f h) | exact fun h => hxy (hf_inj h)
  rw [hchain, mixWord_alt_iff]

private lemma filter_gap_inr_inr (r : Fin 8 → Fin 4 → Fin 5) (i : Fin 4) (q : Fin 5)
    (b c : Fin 8) (hbc : b ≠ c) :
    (gap r i q).filter (fun x => decide (x = Sum.inr b ∨ x = Sum.inr c)) =
      (if r b i = q ∧ r c i = q then
        if rankKey r i b < rankKey r i c then [b, c] else [c, b]
       else if r b i = q then [b]
       else if r c i = q then [c]
       else []).map Sum.inr := by
  rw [gap, List.filter_map]
  have hpred : ((fun x : Fin 8 ⊕ Fin 8 => decide (x = Sum.inr b ∨ x = Sum.inr c)) ∘ Sum.inr) =
      (fun x : Fin 8 => decide (x = b ∨ x = c)) := by
    funext x; simp
  rw [hpred, List.filter_filter]
  have hcomm : (blockOrder r i).filter (fun x => decide (x = b ∨ x = c) && decide (r x i = q)) =
      ((blockOrder r i).filter (fun x => decide (x = b ∨ x = c))).filter (fun x => decide (r x i = q)) := by
    rw [List.filter_filter]
    refine List.filter_congr fun x _ => Bool.and_comm _ _
  rw [hcomm, filter_pair_of_pairwise (blockOrder_nodup r i) (blockOrder_pairwise r i)
    (rankKey_injective r i) (mem_blockOrder r i b) (mem_blockOrder r i c) hbc]
  congr 1
  by_cases hlt : rankKey r i b < rankKey r i c <;>
  by_cases hb : r b i = q <;>
  by_cases hc : r c i = q <;>
  simp [hlt, hb, hc]

private lemma merge_five_gaps {α : Type*} (b c : α) (qb qc : Fin 5) (hlt : Bool)
    (hle : if hlt = true then qb.val ≤ qc.val else qc.val ≤ qb.val) :
    let piece (q : Fin 5) : List α :=
      if qb = q ∧ qc = q then (if hlt = true then [b, c] else [c, b])
      else if qb = q then [b]
      else if qc = q then [c]
      else []
    piece 0 ++ piece 1 ++ piece 2 ++ piece 3 ++ piece 4 =
      if hlt = true then [b, c] else [c, b] := by
  have hbool : ∀ (qb qc : Fin 5) (hlt : Bool),
      (if hlt = true then qb.val ≤ qc.val else qc.val ≤ qb.val) →
      let piece (q : Fin 5) : List Bool :=
        if qb = q ∧ qc = q then (if hlt = true then [false, true] else [true, false])
        else if qb = q then [false]
        else if qc = q then [true]
        else []
      piece 0 ++ piece 1 ++ piece 2 ++ piece 3 ++ piece 4 =
        if hlt = true then [false, true] else [true, false] := by
    decide
  have hm := congrArg (List.map (fun t : Bool => if t then c else b)) (hbool qb qc hlt hle)
  simpa only [List.map_append, apply_ite (List.map (fun t : Bool => if t then c else b)),
    List.map_cons, List.map_nil, Bool.false_eq_true, ↓reduceIte] using hm

private lemma filter_block_inr_inr (e : Fin 4 × Bool ≃ Fin 8) (r : Fin 8 → Fin 4 → Fin 5)
    (i : Fin 4) (b c : Fin 8) (hbc : b ≠ c) :
    (block e r i).filter (fun x => decide (x = Sum.inr b ∨ x = Sum.inr c)) =
      (if rankKey r i b < rankKey r i c then [b, c] else [c, b]).map Sum.inr := by
  simp only [block, List.filter_append, filter_gap_inr_inr r i _ b c hbc,
    List.filter_cons, List.filter_nil, reduceCtorEq, or_self, decide_false,
    Bool.false_eq_true, ↓reduceIte, List.append_nil, ← List.map_append]
  congr 1
  have hle : if decide (rankKey r i b < rankKey r i c) = true then (r b i).val ≤ (r c i).val
      else (r c i).val ≤ (r b i).val := by
    by_cases hlt : rankKey r i b < rankKey r i c
    · simp only [hlt, decide_true, ↓reduceIte]
      exact rank_le_of_rankKey_lt r i hlt
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hgt : rankKey r i c < rankKey r i b :=
        lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h => hbc (rankKey_injective r i h).symm)
      exact rank_le_of_rankKey_lt r i hgt
  simpa only [decide_eq_true_eq] using merge_five_gaps b c (r b i) (r c i) (decide (rankKey r i b < rankKey r i c)) hle

private lemma not_alternate_inr_inr (e : Fin 4 × Bool ≃ Fin 8) (r : Fin 8 → Fin 4 → Fin 5)
    (hno : ∀ b c : Fin 8, b ≠ c → ∃ i : Fin 4, r c i ≤ r b i)
    (b c : Fin 8) (hbc : b ≠ c) :
    ¬ Alternate (cyclicWord e r) (Sum.inr b) (Sum.inr c) := by
  have hfilt :
      (cyclicWord e r).filter (fun x => decide (x = Sum.inr b ∨ x = Sum.inr c)) =
      ((if rankKey r 0 b < rankKey r 0 c then [b, c] else [c, b]) ++
       (if rankKey r 1 b < rankKey r 1 c then [b, c] else [c, b]) ++
       (if rankKey r 2 b < rankKey r 2 c then [b, c] else [c, b]) ++
       (if rankKey r 3 b < rankKey r 3 c then [b, c] else [c, b])).map Sum.inr := by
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
  have hne3 : rankKey r 3 b ≠ rankKey r 3 c := fun h => hbc (rankKey_injective r 3 h)
  by_cases k0 : rankKey r 0 b < rankKey r 0 c <;>
  by_cases k1 : rankKey r 1 b < rankKey r 1 c <;>
  by_cases k2 : rankKey r 2 b < rankKey r 2 c <;>
  by_cases k3 : rankKey r 3 b < rankKey r 3 c
  · exact (h1 ⟨k0, k1, k2, k3⟩).elim
  · simp [k0, k1, k2, k3]
  · simp [k0, k1, k2, k3]
  · simp [k0, k1, k2, k3]
  · simp [k0, k1, k2, k3]
  · simp [k0, k1, k2, k3]
  · simp [k0, k1, k2, k3]
  · simp [k0, k1, k2, k3]
  · simp [k0, k1, k2, k3]
  · simp [k0, k1, k2, k3]
  · simp [k0, k1, k2, k3]
  · simp [k0, k1, k2, k3]
  · simp [k0, k1, k2, k3]
  · simp [k0, k1, k2, k3]
  · simp [k0, k1, k2, k3]
  · exact (h2 ⟨by omega, by omega, by omega, by omega⟩).elim

theorem represents_of_ranks (M : Fin 8 → Fin 8 → Bool)
    (e : Fin 4 × Bool ≃ Fin 8) (r : Fin 8 → Fin 4 → Fin 5)
    (hM0 : ∀ i b, M (e (i, false)) b = true ↔ (r b i = 1 ∨ r b i = 2))
    (hM1 : ∀ i b, M (e (i, true)) b = true ↔ (r b i = 2 ∨ r b i = 3))
    (hno : ∀ b c : Fin 8, b ≠ c → ∃ i : Fin 4, r c i ≤ r b i) :
    IsRepresentedBy
      (SimpleGraph.fromRel fun x y => ∃ i j, x = Sum.inl i ∧ y = Sum.inr j ∧ M i j = true)
      4 (cyclicWord e r) := by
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
        have hpred : (fun x : Fin 8 ⊕ Fin 8 => decide (x = Sum.inr b₁ ∨ x = Sum.inl (e (i, s)))) =
            (fun x : Fin 8 ⊕ Fin 8 => decide (x = Sum.inl (e (i, s)) ∨ x = Sum.inr b₁)) := by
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


/-! ### Layer 4: Oriented 4-pairings, compRank4, S_8 invariance, and pairwise kill bound -/

private abbrev Pair4 := (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)

private def flipPair (bit : Bool) (p : ℕ × ℕ) : ℕ × ℕ :=
  if bit then (p.2, p.1) else p

private def unord4 : List Pair4 :=
  let s0 := [1, 2, 3, 4, 5, 6, 7]
  s0.flatMap fun b0 =>
    let r1 := s0.erase b0
    match r1 with
    | a1 :: t1 =>
      t1.flatMap fun b1 =>
        let r2 := t1.erase b1
        match r2 with
        | a2 :: t2 =>
          t2.flatMap fun b2 =>
            match t2.erase b2 with
            | [a3, b3] => [((0, b0), (a1, b1), (a2, b2), (a3, b3))]
            | _ => []
        | _ => []
    | _ => []

private def oriented4 : List Pair4 :=
  unord4.flatMap fun (p0, p1, p2, p3) =>
    (List.range 16).map fun m =>
      (flipPair (m.testBit 3) p0,
       flipPair (m.testBit 2) p1,
       flipPair (m.testBit 1) p2,
       flipPair (m.testBit 0) p3)

private def pairKey (p : Pair4) : ℕ :=
  let (p0, p1, p2, p3) := p
  let uKey := (((((min p0.1 p0.2 * 8 + max p0.1 p0.2) * 8 + min p1.1 p1.2) * 8 + max p1.1 p1.2) * 8 +
                 min p2.1 p2.2) * 8 + max p2.1 p2.2) * 8 + min p3.1 p3.2
  let uKey2 := uKey * 8 + max p3.1 p3.2
  let mKey := (if p0.1 > p0.2 then 8 else 0) + (if p1.1 > p1.2 then 4 else 0) +
              (if p2.1 > p2.2 then 2 else 0) + (if p3.1 > p3.2 then 1 else 0)
  uKey2 * 16 + mKey

private def checkChainLt : List Pair4 → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => decide (pairKey x < pairKey y) && checkChainLt (y :: rest)

private def validPair4 (p : Pair4) : Bool :=
  let (p0, p1, p2, p3) := p
  let mask := (1 <<< p0.1) ||| (1 <<< p0.2) ||| (1 <<< p1.1) ||| (1 <<< p1.2) |||
              (1 <<< p2.1) ||| (1 <<< p2.2) ||| (1 <<< p3.1) ||| (1 <<< p3.2)
  (mask == 255) &&
  decide (p0.1 < 8 ∧ p0.2 < 8 ∧ p1.1 < 8 ∧ p1.2 < 8 ∧ p2.1 < 8 ∧ p2.2 < 8 ∧ p3.1 < 8 ∧ p3.2 < 8) &&
  decide (min p0.1 p0.2 < min p1.1 p1.2) &&
  decide (min p1.1 p1.2 < min p2.1 p2.2) &&
  decide (min p2.1 p2.2 < min p3.1 p3.2)

private lemma oriented4_len : oriented4.length = 1680 := by decide +kernel
private lemma oriented4_valid : oriented4.all validPair4 = true := by decide +kernel
private lemma oriented4_sorted : checkChainLt oriented4 = true := by decide +kernel

private def getOriented (idx : Fin 1680) : Pair4 :=
  oriented4[idx.val]'(by rw [oriented4_len]; exact idx.isLt)

private lemma getOriented_valid (idx : Fin 1680) : validPair4 (getOriented idx) = true :=
  List.all_eq_true.mp oriented4_valid (getOriented idx) (List.getElem_mem _)

private lemma pairwise_of_checkChainLt :
    ∀ l : List Pair4, checkChainLt l = true → l.Pairwise (fun x y => pairKey x < pairKey y)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | x :: y :: rest, h => by
    simp only [checkChainLt, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_of_checkChainLt (y :: rest) h.2
    refine List.Pairwise.cons (fun z hz => ?_) ih
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact h.1
    · exact lt_trans h.1 ((List.pairwise_cons.mp ih).1 z hz')

private lemma oriented4_nodup : oriented4.Nodup :=
  (pairwise_of_checkChainLt oriented4 oriented4_sorted).imp fun h he => by
    subst he; exact lt_irrefl _ h

private lemma getOriented_injective : Function.Injective getOriented := by
  intro i j h
  exact Fin.ext ((List.Nodup.getElem_inj_iff oriented4_nodup).mp h)

private def pair4Coord (p : Pair4) (i : Fin 4) : ℕ × ℕ :=
  match i with
  | ⟨0, _⟩ => p.1
  | ⟨1, _⟩ => p.2.1
  | ⟨2, _⟩ => p.2.2.1
  | ⟨3, _⟩ => p.2.2.2

private def pair4Get (p : Pair4) (i : Fin 4) (s : Bool) : ℕ :=
  if s then (pair4Coord p i).2 else (pair4Coord p i).1

private lemma pair4Get_lt (p : Pair4) (hp : validPair4 p = true) (i : Fin 4) (s : Bool) :
    pair4Get p i s < 8 := by
  rcases p with ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩⟩
  simp only [validPair4, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
  rcases hp.1.1.1.2 with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  fin_cases i <;> cases s <;> simpa [pair4Get, pair4Coord]

private lemma pair4Min_strictMono (p : Pair4) (hp : validPair4 p = true) :
    StrictMono (fun i : Fin 4 => min (pair4Coord p i).1 (pair4Coord p i).2) := by
  rcases p with ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩⟩
  simp only [validPair4, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
  have h01 := hp.1.1.2
  have h12 := hp.1.2
  have h23 := hp.2
  intro i j hij
  have hij' : i.val < j.val := hij
  fin_cases i <;> fin_cases j <;> dsimp only [pair4Coord] at hij' ⊢ <;> omega

private lemma testBit_one_shift_eq :
    ∀ (x k : Fin 8), (1 <<< x.val).testBit k.val = true → x = k := by
  decide

private noncomputable def pair4ToEquiv (p : Pair4) (hp : validPair4 p = true) : Fin 4 × Bool ≃ Fin 8 :=
  Equiv.ofBijective (fun x : Fin 4 × Bool => ⟨pair4Get p x.1 x.2, pair4Get_lt p hp x.1 x.2⟩) (by
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨fun k => ?_, by decide⟩
    rcases p with ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩⟩
    simp only [validPair4, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
    have hmask : (((((((1 <<< a0 ||| 1 <<< b0) ||| 1 <<< a1) ||| 1 <<< b1) |||
        1 <<< a2) ||| 1 <<< b2) ||| 1 <<< a3) ||| 1 <<< b3) = 255 := hp.1.1.1.1
    rcases hp.1.1.1.2 with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    have h255 : (255 : ℕ).testBit k.val = true := by
      have : ∀ j : Fin 8, (255 : ℕ).testBit j.val = true := by decide
      exact this k
    rw [← hmask] at h255
    simp only [Nat.testBit_or, Bool.or_eq_true] at h255
    rcases h255 with ((((((hb | hb) | hb) | hb) | hb) | hb) | hb) | hb
    · exact ⟨(0, false), testBit_one_shift_eq ⟨a0, h0⟩ k hb⟩
    · exact ⟨(0, true), testBit_one_shift_eq ⟨b0, h1⟩ k hb⟩
    · exact ⟨(1, false), testBit_one_shift_eq ⟨a1, h2⟩ k hb⟩
    · exact ⟨(1, true), testBit_one_shift_eq ⟨b1, h3⟩ k hb⟩
    · exact ⟨(2, false), testBit_one_shift_eq ⟨a2, h4⟩ k hb⟩
    · exact ⟨(2, true), testBit_one_shift_eq ⟨b2, h5⟩ k hb⟩
    · exact ⟨(3, false), testBit_one_shift_eq ⟨a3, h6⟩ k hb⟩
    · exact ⟨(3, true), testBit_one_shift_eq ⟨b3, h7⟩ k hb⟩)

private def rawRank (u v : Bool) : ℕ :=
  if u then (if v then 2 else 1) else (if v then 3 else 0)

private def compRank4 (r0 r1 r2 r3 : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let z0 := if r0 == 0 then 1 else 0
  let z1 := if r1 == 0 then 1 else 0
  let z2 := if r2 == 0 then 1 else 0
  let z3 := if r3 == 0 then 1 else 0
  let nz := z0 + z1 + z2 + z3
  if nz == 0 then (r0, r1, r2, r3)
  else if nz >= 2 then
    let a0 := r0
    let seen0 := r0 == 0
    let a1 := if r1 == 0 && seen0 then 4 else r1
    let seen1 := seen0 || (r1 == 0)
    let a2 := if r2 == 0 && seen1 then 4 else r2
    let seen2 := seen1 || (r2 == 0)
    let a3 := if r3 == 0 && seen2 then 4 else r3
    (a0, a1, a2, a3)
  else
    let s := r0 + r1 + r2 + r3
    let v := if s <= 5 then 4 else 0
    (if r0 == 0 then v else r0,
     if r1 == 0 then v else r1,
     if r2 == 0 then v else r2,
     if r3 == 0 then v else r3)

private def evalComp (r : Fin 4 → ℕ) (i : Fin 4) : ℕ :=
  let t := compRank4 (r 0) (r 1) (r 2) (r 3)
  match i with
  | ⟨0, _⟩ => t.1
  | ⟨1, _⟩ => t.2.1
  | ⟨2, _⟩ => t.2.2.1
  | ⟨3, _⟩ => t.2.2.2

private def zeroCnt4 (r : Fin 4 → ℕ) : ℕ :=
  (if r 0 == 0 then 1 else 0) + (if r 1 == 0 then 1 else 0) +
  (if r 2 == 0 then 1 else 0) + (if r 3 == 0 then 1 else 0)

private lemma compRank4_lt5_dec :
    ∀ (a0 a1 a2 a3 : Fin 4),
      let t := compRank4 a0.val a1.val a2.val a3.val
      t.1 < 5 ∧ t.2.1 < 5 ∧ t.2.2.1 < 5 ∧ t.2.2.2 < 5 := by
  decide

private lemma evalComp_lt5 (r : Fin 4 → ℕ) (hr : ∀ i, r i < 4) (i : Fin 4) :
    evalComp r i < 5 := by
  have h := compRank4_lt5_dec ⟨r 0, hr 0⟩ ⟨r 1, hr 1⟩ ⟨r 2, hr 2⟩ ⟨r 3, hr 3⟩
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

private lemma compRank4_matches_dec :
    ∀ (a0 a1 a2 a3 : Fin 4),
      let t := compRank4 a0.val a1.val a2.val a3.val
      ((t.1 = 1 ∨ t.1 = 2) ↔ (a0.val = 1 ∨ a0.val = 2)) ∧
      ((t.2.1 = 1 ∨ t.2.1 = 2) ↔ (a1.val = 1 ∨ a1.val = 2)) ∧
      ((t.2.2.1 = 1 ∨ t.2.2.1 = 2) ↔ (a2.val = 1 ∨ a2.val = 2)) ∧
      ((t.2.2.2 = 1 ∨ t.2.2.2 = 2) ↔ (a3.val = 1 ∨ a3.val = 2)) ∧
      ((t.1 = 2 ∨ t.1 = 3) ↔ (a0.val = 2 ∨ a0.val = 3)) ∧
      ((t.2.1 = 2 ∨ t.2.1 = 3) ↔ (a1.val = 2 ∨ a1.val = 3)) ∧
      ((t.2.2.1 = 2 ∨ t.2.2.1 = 3) ↔ (a2.val = 2 ∨ a2.val = 3)) ∧
      ((t.2.2.2 = 2 ∨ t.2.2.2 = 3) ↔ (a3.val = 2 ∨ a3.val = 3)) := by
  decide

private lemma evalComp_matches (u v : Fin 4 → Bool) (i : Fin 4) :
    let r : Fin 4 → ℕ := fun j => rawRank (u j) (v j)
    (u i = true ↔ (evalComp r i = 1 ∨ evalComp r i = 2)) ∧
    (v i = true ↔ (evalComp r i = 2 ∨ evalComp r i = 3)) := by
  intro r
  have hr : ∀ j, r j < 4 := fun j => by dsimp [r, rawRank]; cases u j <;> cases v j <;> decide
  have hm := compRank4_matches_dec ⟨r 0, hr 0⟩ ⟨r 1, hr 1⟩ ⟨r 2, hr 2⟩ ⟨r 3, hr 3⟩
  have h1 : (evalComp r i = 1 ∨ evalComp r i = 2) ↔ (r i = 1 ∨ r i = 2) := by
    fin_cases i
    · exact hm.1
    · exact hm.2.1
    · exact hm.2.2.1
    · exact hm.2.2.2.1
  have h2 : (evalComp r i = 2 ∨ evalComp r i = 3) ↔ (r i = 2 ∨ r i = 3) := by
    fin_cases i
    · exact hm.2.2.2.2.1
    · exact hm.2.2.2.2.2.1
    · exact hm.2.2.2.2.2.2.1
    · exact hm.2.2.2.2.2.2.2
  rw [h1, h2]
  dsimp only [r, rawRank]
  cases u i <;> cases v i <;> decide

private lemma compRank4_two_zeros_dec :
    ∀ (a0 a1 a2 a3 : Fin 4),
      2 ≤ (if a0.val == 0 then 1 else 0) + (if a1.val == 0 then 1 else 0) +
          (if a2.val == 0 then 1 else 0) + (if a3.val == 0 then 1 else 0) →
      let t := compRank4 a0.val a1.val a2.val a3.val
      (t.1 = 0 ∨ t.2.1 = 0 ∨ t.2.2.1 = 0 ∨ t.2.2.2 = 0) ∧
      (t.1 = 4 ∨ t.2.1 = 4 ∨ t.2.2.1 = 4 ∨ t.2.2.2 = 4) := by
  decide

private lemma evalComp_has_zero_and_four {r : Fin 4 → ℕ} (hr : ∀ i, r i < 4) (h2 : 2 ≤ zeroCnt4 r) :
    (∃ i : Fin 4, evalComp r i = 0) ∧ (∃ j : Fin 4, evalComp r j = 4) := by
  have hd := compRank4_two_zeros_dec ⟨r 0, hr 0⟩ ⟨r 1, hr 1⟩ ⟨r 2, hr 2⟩ ⟨r 3, hr 3⟩ h2
  constructor
  · rcases hd.1 with h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
  · rcases hd.2 with h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩

private lemma compRank4_le_one_dec :
    ∀ (a0 a1 a2 a3 : Fin 4),
      (if a0.val == 0 then 1 else 0) + (if a1.val == 0 then 1 else 0) +
      (if a2.val == 0 then 1 else 0) + (if a3.val == 0 then 1 else 0) ≤ 1 →
      let t := compRank4 a0.val a1.val a2.val a3.val
      let v := if a0.val + a1.val + a2.val + a3.val ≤ 5 then 4 else 0
      t.1 = (if a0.val = 0 then v else a0.val) ∧
      t.2.1 = (if a1.val = 0 then v else a1.val) ∧
      t.2.2.1 = (if a2.val = 0 then v else a2.val) ∧
      t.2.2.2 = (if a3.val = 0 then v else a3.val) := by
  decide

private lemma evalComp_eq_of_zeroCnt_le_one (r : Fin 4 → ℕ) (hr : ∀ i, r i < 4)
    (hle : zeroCnt4 r ≤ 1) (i : Fin 4) :
    evalComp r i = if r i = 0 then (if r 0 + r 1 + r 2 + r 3 ≤ 5 then 4 else 0) else r i := by
  have hd := compRank4_le_one_dec ⟨r 0, hr 0⟩ ⟨r 1, hr 1⟩ ⟨r 2, hr 2⟩ ⟨r 3, hr 3⟩ hle
  fin_cases i
  · exact hd.1
  · exact hd.2.1
  · exact hd.2.2.1
  · exact hd.2.2.2

private def killsTuple (r0 r1 : Fin 4 → ℕ) : Bool :=
  (decide (evalComp r0 0 < evalComp r1 0) && decide (evalComp r0 1 < evalComp r1 1) &&
   decide (evalComp r0 2 < evalComp r1 2) && decide (evalComp r0 3 < evalComp r1 3)) ||
  (decide (evalComp r1 0 < evalComp r0 0) && decide (evalComp r1 1 < evalComp r0 1) &&
   decide (evalComp r1 2 < evalComp r0 2) && decide (evalComp r1 3 < evalComp r0 3))

private lemma killsTuple_iff (r0 r1 : Fin 4 → ℕ) :
    killsTuple r0 r1 = true ↔
      (∀ i : Fin 4, evalComp r0 i < evalComp r1 i) ∨
      (∀ i : Fin 4, evalComp r1 i < evalComp r0 i) := by
  unfold killsTuple
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro (⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ | ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩)
    · left; intro i; fin_cases i <;> assumption
    · right; intro i; fin_cases i <;> assumption
  · rintro (h | h)
    · exact Or.inl ⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩
    · exact Or.inr ⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩

private lemma killsTuple_false_of_two_zeros_left {r0 r1 : Fin 4 → ℕ}
    (hr0 : ∀ i, r0 i < 4) (hr1 : ∀ i, r1 i < 4) (hz : 2 ≤ zeroCnt4 r0) :
    killsTuple r0 r1 = false := by
  rw [Bool.eq_false_iff, ne_eq, killsTuple_iff]
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := evalComp_has_zero_and_four hr0 hz
  rintro (hlt | hgt)
  · have := hlt j; have := evalComp_lt5 r1 hr1 j; omega
  · have := hgt i; omega

private lemma killsTuple_symm (r0 r1 : Fin 4 → ℕ) : killsTuple r0 r1 = killsTuple r1 r0 := by
  unfold killsTuple; exact Bool.or_comm _ _

private lemma killsTuple_comp_perm (r0 r1 : Fin 4 → ℕ)
    (hr0 : ∀ i, r0 i < 4) (hr1 : ∀ i, r1 i < 4) (τ : Equiv.Perm (Fin 4)) :
    killsTuple (r0 ∘ τ) (r1 ∘ τ) = killsTuple r0 r1 := by
  have hzc : ∀ r : Fin 4 → ℕ, zeroCnt4 (r ∘ τ) = zeroCnt4 r := by
    intro r
    have hsum : (∑ i : Fin 4, if r (τ i) == 0 then 1 else 0) = ∑ i : Fin 4, if r i == 0 then 1 else 0 :=
      Equiv.sum_comp τ (fun i => if r i == 0 then 1 else 0)
    simpa only [zeroCnt4, Fin.sum_univ_four, Function.comp_apply] using hsum
  have hsum4 : ∀ r : Fin 4 → ℕ, r (τ 0) + r (τ 1) + r (τ 2) + r (τ 3) = r 0 + r 1 + r 2 + r 3 := by
    intro r
    have hs := Equiv.sum_comp τ r
    simpa only [Fin.sum_univ_four] using hs
  by_cases hz0 : 2 ≤ zeroCnt4 r0
  · rw [killsTuple_false_of_two_zeros_left (r0 := r0 ∘ τ) (r1 := r1 ∘ τ)
          (fun i => hr0 (τ i)) (fun i => hr1 (τ i)) (by rw [hzc]; exact hz0),
        killsTuple_false_of_two_zeros_left hr0 hr1 hz0]
  · by_cases hz1 : 2 ≤ zeroCnt4 r1
    · rw [killsTuple_symm (r0 ∘ τ) (r1 ∘ τ),
          killsTuple_false_of_two_zeros_left (r0 := r1 ∘ τ) (r1 := r0 ∘ τ)
            (fun i => hr1 (τ i)) (fun i => hr0 (τ i)) (by rw [hzc]; exact hz1),
          killsTuple_symm r0 r1, killsTuple_false_of_two_zeros_left hr1 hr0 hz1]
    · have hle0 : zeroCnt4 r0 ≤ 1 := by omega
      have hle1 : zeroCnt4 r1 ≤ 1 := by omega
      have hle0' : zeroCnt4 (r0 ∘ τ) ≤ 1 := by rw [hzc]; exact hle0
      have hle1' : zeroCnt4 (r1 ∘ τ) ≤ 1 := by rw [hzc]; exact hle1
      have heq0 : ∀ i, evalComp (r0 ∘ τ) i = evalComp r0 (τ i) := by
        intro i
        rw [evalComp_eq_of_zeroCnt_le_one (r0 ∘ τ) (fun j => hr0 (τ j)) hle0' i,
            evalComp_eq_of_zeroCnt_le_one r0 hr0 hle0 (τ i)]
        simp only [Function.comp_apply, hsum4 r0]
      have heq1 : ∀ i, evalComp (r1 ∘ τ) i = evalComp r1 (τ i) := by
        intro i
        rw [evalComp_eq_of_zeroCnt_le_one (r1 ∘ τ) (fun j => hr1 (τ j)) hle1' i,
            evalComp_eq_of_zeroCnt_le_one r1 hr1 hle1 (τ i)]
        simp only [Function.comp_apply, hsum4 r1]
      apply Bool.eq_iff_iff.mpr
      rw [killsTuple_iff, killsTuple_iff]
      simp only [heq0, heq1]
      constructor
      · rintro (h | h)
        · left; intro j; simpa using h (τ.symm j)
        · right; intro j; simpa using h (τ.symm j)
      · rintro (h | h)
        · left; intro i; exact h (τ i)
        · right; intro i; exact h (τ i)

private def killsPair (c0 c1 : ℕ) (p : Pair4) : Bool :=
  let (p0, p1, p2, p3) := p
  let (a0, a1, a2, a3) := compRank4
    (rawRank (c0.testBit p0.1) (c0.testBit p0.2))
    (rawRank (c0.testBit p1.1) (c0.testBit p1.2))
    (rawRank (c0.testBit p2.1) (c0.testBit p2.2))
    (rawRank (c0.testBit p3.1) (c0.testBit p3.2))
  let (b0, b1, b2, b3) := compRank4
    (rawRank (c1.testBit p0.1) (c1.testBit p0.2))
    (rawRank (c1.testBit p1.1) (c1.testBit p1.2))
    (rawRank (c1.testBit p2.1) (c1.testBit p2.2))
    (rawRank (c1.testBit p3.1) (c1.testBit p3.2))
  (decide (a0 < b0) && decide (a1 < b1) && decide (a2 < b2) && decide (a3 < b3)) ||
  (decide (b0 < a0) && decide (b1 < a1) && decide (b2 < a2) && decide (b3 < a3))

private lemma killsPair_eq_killsTuple (c0 c1 : ℕ) (p : Pair4) :
    killsPair c0 c1 p =
      killsTuple (fun i => rawRank (c0.testBit (pair4Get p i false)) (c0.testBit (pair4Get p i true)))
                 (fun i => rawRank (c1.testBit (pair4Get p i false)) (c1.testBit (pair4Get p i true))) := by
  rcases p with ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩⟩
  rfl

private def fin4BoolToFin8 : Fin 4 × Bool ≃ Fin 8 where
  toFun x := ⟨2 * x.1.val + if x.2 then 1 else 0, by have := x.1.isLt; cases x.2 <;> simp <;> omega⟩
  invFun y := (⟨y.val / 2, by have := y.isLt; omega⟩, decide (y.val % 2 = 1))
  left_inv x := by
    rcases x with ⟨i, s⟩
    fin_cases i <;> cases s <;> decide
  right_inv y := by
    fin_cases y <;> decide

private def permKills (c0 c1 : ℕ) (π : Equiv.Perm (Fin 8)) : Bool :=
  killsTuple
    (fun i => rawRank (c0.testBit (π (fin4BoolToFin8 (i, false))).val)
                      (c0.testBit (π (fin4BoolToFin8 (i, true))).val))
    (fun i => rawRank (c1.testBit (π (fin4BoolToFin8 (i, false))).val)
                      (c1.testBit (π (fin4BoolToFin8 (i, true))).val))

private noncomputable def phi (x : Fin 1680 × Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 8) :=
  fin4BoolToFin8.symm.trans
    ((Equiv.prodCongr x.2 (Equiv.refl Bool)).trans (pair4ToEquiv (getOriented x.1) (getOriented_valid x.1)))

private lemma phi_apply_fin4Bool (idx : Fin 1680) (τ : Equiv.Perm (Fin 4)) (i : Fin 4) (s : Bool) :
    (phi (idx, τ) (fin4BoolToFin8 (i, s))).val = pair4Get (getOriented idx) (τ i) s := by
  simp [phi, pair4ToEquiv]

private lemma strictMono_perm_eq_one {m₁ m₂ : Fin 4 → ℕ}
    (hm₁ : StrictMono m₁) (hm₂ : StrictMono m₂) (π : Equiv.Perm (Fin 4))
    (heq : ∀ i, m₁ i = m₂ (π i)) : π = 1 := by
  have hcard : ∀ (m : Fin 4 → ℕ), StrictMono m → ∀ j : Fin 4,
      (Finset.univ.filter fun k : Fin 4 => m k < m j).card = j.val := by
    intro m hm j
    have hset : (Finset.univ.filter fun k : Fin 4 => m k < m j) =
        Finset.univ.filter fun k : Fin 4 => k.val < j.val := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hm.lt_iff_lt
    rw [hset]
    fin_cases j <;> decide
  ext j
  have h1 := hcard m₁ hm₁ j
  have h2 := hcard m₂ hm₂ (π j)
  have hbij : (Finset.univ.filter fun k : Fin 4 => m₁ k < m₁ j).card =
      (Finset.univ.filter fun k : Fin 4 => m₂ k < m₂ (π j)).card := by
    refine Finset.card_bij (fun k _ => π k) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      rwa [← heq k, ← heq j]
    · intro k₁ _ k₂ _ h; exact π.injective h
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨π.symm k, ?_, π.apply_symm_apply k⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, heq, π.apply_symm_apply]
      exact hk
  rw [h1, h2] at hbij
  simpa using hbij.symm

private lemma phi_bijective : Function.Bijective phi := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_perm]; decide⟩
  rintro ⟨idx₁, τ₁⟩ ⟨idx₂, τ₂⟩ h
  let p₁ := getOriented idx₁
  let p₂ := getOriented idx₂
  have hp₁ : validPair4 p₁ = true := getOriented_valid idx₁
  have hp₂ : validPair4 p₂ = true := getOriented_valid idx₂
  have hpt : ∀ i s, pair4Get p₁ (τ₁ i) s = pair4Get p₂ (τ₂ i) s := by
    intro i s
    have hv := congrArg (fun f => (f (fin4BoolToFin8 (i, s))).val) h
    simpa only [phi_apply_fin4Bool] using hv
  let π := τ₁.symm.trans τ₂
  have hpt' : ∀ j s, pair4Get p₁ j s = pair4Get p₂ (π j) s := by
    intro j s
    simpa [π] using hpt (τ₁.symm j) s
  have hmin : ∀ j, min (pair4Coord p₁ j).1 (pair4Coord p₁ j).2 =
      min (pair4Coord p₂ (π j)).1 (pair4Coord p₂ (π j)).2 := by
    intro j
    have hf := hpt' j false
    have ht := hpt' j true
    simp only [pair4Get, Bool.false_eq_true, ↓reduceIte] at hf ht
    rw [hf, ht]
  have hπ : π = 1 :=
    strictMono_perm_eq_one (pair4Min_strictMono p₁ hp₁) (pair4Min_strictMono p₂ hp₂) π hmin
  have hτ : τ₁ = τ₂ := by
    ext i
    have hv := congrArg (fun f => f (τ₁ i)) hπ
    simp only [π, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.Perm.one_apply] at hv
    exact congrArg Fin.val hv.symm
  have hp_eq : p₁ = p₂ := by
    rcases p₁ with ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩⟩
    rcases p₂ with ⟨⟨c0, d0⟩, ⟨c1, d1⟩, ⟨c2, d2⟩, ⟨c3, d3⟩⟩
    have hc : ∀ j s, pair4Get ((a0, b0), (a1, b1), (a2, b2), (a3, b3)) j s =
        pair4Get ((c0, d0), (c1, d1), (c2, d2), (c3, d3)) j s := by
      intro j s; simpa [hπ] using hpt' j s
    have h0f := hc 0 false; have h0t := hc 0 true
    have h1f := hc 1 false; have h1t := hc 1 true
    have h2f := hc 2 false; have h2t := hc 2 true
    have h3f := hc 3 false; have h3t := hc 3 true
    simp only [pair4Get, pair4Coord, Bool.false_eq_true, ↓reduceIte] at h0f h0t h1f h1t h2f h2t h3f h3t
    subst h0f; subst h0t; subst h1f; subst h1t; subst h2f; subst h2t; subst h3f; subst h3t
    rfl
  have hidx : idx₁ = idx₂ := getOriented_injective hp_eq
  exact Prod.ext hidx hτ

private def countKills (c0 c1 : ℕ) : ℕ :=
  oriented4.foldl (fun acc p => if killsPair c0 c1 p then acc + 1 else acc) 0

private lemma foldl_add_count (f : Pair4 → Bool) (l : List Pair4) (acc : ℕ) :
    l.foldl (fun a p => if f p then a + 1 else a) acc = acc + l.countP f := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.countP_cons]
    cases f x <;> (simp only [Bool.false_eq_true, ↓reduceIte, ih]; omega)

private lemma countKills_eq_fin_card (c0 c1 : ℕ) :
    countKills c0 c1 =
      (Finset.univ.filter fun idx : Fin 1680 => killsPair c0 c1 (getOriented idx) = true).card := by
  have h1 : countKills c0 c1 = oriented4.countP (killsPair c0 c1) := by
    simpa [countKills] using foldl_add_count (killsPair c0 c1) oriented4 0
  rw [h1]
  have hmap : oriented4 = (List.finRange 1680).map getOriented := by
    apply List.ext_getElem
    · simp [oriented4_len]
    · intro i hi1 hi2
      simp [getOriented]
  have h2 : oriented4.countP (killsPair c0 c1) =
      ((List.finRange 1680).filter fun idx : Fin 1680 => killsPair c0 c1 (getOriented idx)).length := by
    conv_lhs => rw [hmap]
    rw [List.countP_map, List.countP_eq_length_filter]
    rfl
  rw [h2]
  have h3 : (Finset.univ.filter fun idx : Fin 1680 => killsPair c0 c1 (getOriented idx) = true) =
      ((List.finRange 1680).filter fun idx : Fin 1680 => killsPair c0 c1 (getOriented idx)).toFinset := by
    ext idx; simp
  rw [h3, List.toFinset_card_of_nodup ((List.nodup_finRange 1680).filter _)]

private lemma card_filter_bij_prod {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (e : β × γ ≃ α) (p : α → Bool) (q : β → Bool)
    (heq : ∀ b c, p (e (b, c)) = q b) :
    (Finset.univ.filter fun a => p a = true).card =
      Fintype.card γ * (Finset.univ.filter fun b => q b = true).card := by
  have h1 : (Finset.univ.filter fun a => p a = true).card =
      (Finset.univ.filter fun x : β × γ => q x.1 = true).card := by
    refine Finset.card_bij (fun a _ => e.symm a) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      have h := heq (e.symm a).1 (e.symm a).2
      rw [Prod.mk.eta, e.apply_symm_apply] at h
      rw [← h]; exact ha
    · intro a₁ _ a₂ _ h; exact e.symm.injective h
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨e x, ?_, e.symm_apply_apply x⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h := heq x.1 x.2
      rw [Prod.mk.eta] at h
      rw [h]; exact hx
  have hprod : (Finset.univ.filter fun x : β × γ => q x.1 = true) =
      (Finset.univ.filter fun b : β => q b = true) ×ˢ (Finset.univ : Finset γ) := by
    ext ⟨b, c⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true]
  rw [h1, hprod, Finset.card_product, Finset.card_univ, mul_comm]

private lemma card_permKills_eq (c0 c1 : ℕ) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin 8) => permKills c0 c1 π = true).card =
      24 * countKills c0 c1 := by
  have hraw_lt : ∀ (c : ℕ) (a b : ℕ), rawRank (c.testBit a) (c.testBit b) < 4 := by
    intro c a b; unfold rawRank; cases c.testBit a <;> cases c.testBit b <;> decide
  have hphi_k : ∀ idx : Fin 1680, ∀ τ : Equiv.Perm (Fin 4),
      permKills c0 c1 (phi (idx, τ)) = killsPair c0 c1 (getOriented idx) := by
    intro idx τ
    unfold permKills
    simp only [phi_apply_fin4Bool]
    generalize getOriented idx = p
    rw [killsPair_eq_killsTuple]
    let f0 : Fin 4 → ℕ := fun i => rawRank (c0.testBit (pair4Get p i false)) (c0.testBit (pair4Get p i true))
    let f1 : Fin 4 → ℕ := fun i => rawRank (c1.testBit (pair4Get p i false)) (c1.testBit (pair4Get p i true))
    exact killsTuple_comp_perm f0 f1 (fun _ => hraw_lt _ _ _) (fun _ => hraw_lt _ _ _) τ
  have hcard := card_filter_bij_prod (Equiv.ofBijective phi phi_bijective)
    (permKills c0 c1) (fun idx => killsPair c0 c1 (getOriented idx)) hphi_k
  rw [hcard, countKills_eq_fin_card, Fintype.card_perm, Fintype.card_fin]
  have h24 : Nat.factorial 4 = 24 := by decide
  rw [h24]

private def encodeBits8 (f : Fin 8 → Bool) : ℕ :=
  ∑ r : Fin 8, if f r then 2 ^ r.val else 0

private lemma encodeBits8_lt (f : Fin 8 → Bool) : encodeBits8 f < 256 := by
  unfold encodeBits8
  have h : (∑ r : Fin 8, if f r then 2 ^ r.val else 0) ≤ ∑ r : Fin 8, (2 : ℕ) ^ r.val :=
    Finset.sum_le_sum fun r _ => by split_ifs; exact le_refl _; exact Nat.zero_le _
  have hsum : (∑ r : Fin 8, (2 : ℕ) ^ r.val) = 255 := by decide
  omega

private lemma testBit_eight_bits :
    ∀ (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (i : Fin 8),
      ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
       (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
       (if b6 then 64 else 0) + (if b7 then 128 else 0)).testBit i.val =
      (match i with
        | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3
        | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5 | ⟨6, _⟩ => b6 | ⟨7, _⟩ => b7) := by
  decide +kernel

private lemma testBit_encodeBits8 (f : Fin 8 → Bool) (r : Fin 8) :
    (encodeBits8 f).testBit r.val = f r := by
  unfold encodeBits8
  have hsum : (∑ k : Fin 8, if f k then (2 : ℕ) ^ k.val else 0) =
      (if f 0 then 1 else 0) + (if f 1 then 2 else 0) + (if f 2 then 4 else 0) +
      (if f 3 then 8 else 0) + (if f 4 then 16 else 0) + (if f 5 then 32 else 0) +
      (if f 6 then 64 else 0) + (if f 7 then 128 else 0) := by
    simp [Fin.sum_univ_eight]
  rw [hsum, testBit_eight_bits]
  fin_cases r <;> rfl

private def permMask (σ : Equiv.Perm (Fin 8)) (c : ℕ) : ℕ :=
  encodeBits8 (fun r : Fin 8 => c.testBit (σ r).val)

private lemma countKills_perm (σ : Equiv.Perm (Fin 8)) (c0 c1 : ℕ) :
    countKills (permMask σ c0) (permMask σ c1) = countKills c0 c1 := by
  have h24 : 24 * countKills (permMask σ c0) (permMask σ c1) = 24 * countKills c0 c1 := by
    rw [← card_permKills_eq, ← card_permKills_eq]
    refine Finset.card_bij (fun π _ => σ * π) ?_ ?_ ?_
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      have hpeq : permKills (permMask σ c0) (permMask σ c1) π = permKills c0 c1 (σ * π) := by
        unfold permKills permMask
        simp only [testBit_encodeBits8, Equiv.Perm.mul_apply]
      rwa [← hpeq]
    · intro π₁ _ π₂ _ h; exact mul_left_cancel h
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
      refine ⟨σ⁻¹ * π, ?_, mul_inv_cancel_left σ π⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hpeq : permKills (permMask σ c0) (permMask σ c1) (σ⁻¹ * π) = permKills c0 c1 π := by
        unfold permKills permMask
        simp only [testBit_encodeBits8, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      rw [hpeq]; exact hπ
  omega

private lemma killsPair_symm (c0 c1 : ℕ) (p : Pair4) :
    killsPair c0 c1 p = killsPair c1 c0 p := by
  rw [killsPair_eq_killsTuple, killsTuple_symm, ← killsPair_eq_killsTuple]

private lemma countKills_symm (c0 c1 : ℕ) : countKills c0 c1 = countKills c1 c0 := by
  have h1 : countKills c0 c1 = oriented4.countP (killsPair c0 c1) := by
    simpa [countKills] using foldl_add_count (killsPair c0 c1) oriented4 0
  have h2 : countKills c1 c0 = oriented4.countP (killsPair c1 c0) := by
    simpa [countKills] using foldl_add_count (killsPair c1 c0) oriented4 0
  rw [h1, h2]
  exact List.countP_congr fun p _ => by rw [killsPair_symm]

private def zeroSet (c : ℕ) : Finset (Fin 8) :=
  Finset.univ.filter fun r : Fin 8 => c.testBit r.val = false

private def zeroCount (c : ℕ) : ℕ := (zeroSet c).card

private def commonZeros (c0 c1 : ℕ) : ℕ := (zeroSet c0 ∩ zeroSet c1).card

private def onesOfRank (x : ℕ) : ℕ :=
  if x == 0 then 0 else if x == 2 then 2 else 1

private lemma onesOfRank_rawRank :
    ∀ (u v : Bool), onesOfRank (rawRank u v) = (if u then 1 else 0) + (if v then 1 else 0) := by
  decide

private lemma killsTuple_false_of_low_ones (r0 r1 : Fin 4 → ℕ)
    (hr0 : ∀ i, r0 i < 4) (hr1 : ∀ i, r1 i < 4)
    (hones : onesOfRank (r0 0) + onesOfRank (r0 1) + onesOfRank (r0 2) + onesOfRank (r0 3) ≤ 3) :
    killsTuple r0 r1 = false := by
  have hdec : ∀ (a0 a1 a2 a3 b0 b1 b2 b3 : Fin 4),
      onesOfRank a0.val + onesOfRank a1.val + onesOfRank a2.val + onesOfRank a3.val ≤ 3 →
      let t0 := compRank4 a0.val a1.val a2.val a3.val
      let t1 := compRank4 b0.val b1.val b2.val b3.val
      ((decide (t0.1 < t1.1) && decide (t0.2.1 < t1.2.1) &&
        decide (t0.2.2.1 < t1.2.2.1) && decide (t0.2.2.2 < t1.2.2.2)) ||
       (decide (t1.1 < t0.1) && decide (t1.2.1 < t0.2.1) &&
        decide (t1.2.2.1 < t0.2.2.1) && decide (t1.2.2.2 < t0.2.2.2))) = false := by
    decide +kernel
  exact hdec ⟨r0 0, hr0 0⟩ ⟨r0 1, hr0 1⟩ ⟨r0 2, hr0 2⟩ ⟨r0 3, hr0 3⟩
             ⟨r1 0, hr1 0⟩ ⟨r1 1, hr1 1⟩ ⟨r1 2, hr1 2⟩ ⟨r1 3, hr1 3⟩ hones

private lemma countKills_of_many_zeros (c0 c1 : ℕ) (hz : 5 ≤ zeroCount c0) :
    countKills c0 c1 = 0 := by
  rw [countKills_eq_fin_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro idx _
  let p := getOriented idx
  have hp : validPair4 p = true := getOriented_valid idx
  let e := pair4ToEquiv p hp
  have he_get : ∀ i s, (e (i, s)).val = pair4Get p i s := fun i s => rfl
  let r0 : Fin 4 → ℕ := fun i => rawRank (c0.testBit (pair4Get p i false)) (c0.testBit (pair4Get p i true))
  let r1 : Fin 4 → ℕ := fun i => rawRank (c1.testBit (pair4Get p i false)) (c1.testBit (pair4Get p i true))
  have hr0 : ∀ i, r0 i < 4 := fun i => by dsimp [r0, rawRank]; cases c0.testBit _ <;> cases c0.testBit _ <;> decide
  have hr1 : ∀ i, r1 i < 4 := fun i => by dsimp [r1, rawRank]; cases c1.testBit _ <;> cases c1.testBit _ <;> decide
  have hones_pair : ∀ i : Fin 4, onesOfRank (r0 i) =
      (if c0.testBit (e (i, false)).val then 1 else 0) + (if c0.testBit (e (i, true)).val then 1 else 0) := by
    intro i
    simp only [r0, he_get]
    exact onesOfRank_rawRank _ _
  have hsum_ones : onesOfRank (r0 0) + onesOfRank (r0 1) + onesOfRank (r0 2) + onesOfRank (r0 3) =
      (Finset.univ.filter fun r : Fin 8 => c0.testBit r.val = true).card := by
    have h1 : onesOfRank (r0 0) + onesOfRank (r0 1) + onesOfRank (r0 2) + onesOfRank (r0 3) =
        ∑ x : Fin 4 × Bool, if c0.testBit (e x).val then 1 else 0 := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_four]
      simp only [Fintype.sum_bool, hones_pair]
      ring
    rw [h1, Equiv.sum_comp e (fun r : Fin 8 => if c0.testBit r.val then 1 else 0)]
    simp [Finset.sum_boole]
  have hcompl : (Finset.univ.filter fun r : Fin 8 => c0.testBit r.val = true).card + zeroCount c0 = 8 := by
    unfold zeroCount zeroSet
    have hdisj : Disjoint (Finset.univ.filter fun r : Fin 8 => c0.testBit r.val = true)
                          (Finset.univ.filter fun r : Fin 8 => c0.testBit r.val = false) := by
      rw [Finset.disjoint_left]; intro r h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [h1] at h2; cases h2
    have hunion : (Finset.univ.filter fun r : Fin 8 => c0.testBit r.val = true) ∪
                  (Finset.univ.filter fun r : Fin 8 => c0.testBit r.val = false) = Finset.univ := by
      ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases c0.testBit r.val <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hle3 : onesOfRank (r0 0) + onesOfRank (r0 1) + onesOfRank (r0 2) + onesOfRank (r0 3) ≤ 3 := by omega
  change ¬ (killsPair c0 c1 p = true)
  rw [killsPair_eq_killsTuple, killsTuple_false_of_low_ones r0 r1 hr0 hr1 hle3]
  decide

private def canonMask0 (z0 : ℕ) : ℕ :=
  255 - (2 ^ z0 - 1)

private def canonMask1 (z0 z1 t : ℕ) : ℕ :=
  255 - (2 ^ t - 1) - ((2 ^ (z1 - t) - 1) <<< z0)

private def pairBound (z0 z1 t : ℕ) : ℕ :=
  let bonus := if (z0 == 2 || z0 == 3) && (z1 == 2 || z1 == 3) then 36 * t else 0
  let cap :=
    if (z0 == 2 && z1 == 3) || (z0 == 3 && z1 == 2) then 84
    else if z0 == 3 && z1 == 3 then 72
    else 48
  cap - bonus

private def checkAll35 : Bool :=
  (List.range 5).all fun z0 =>
    (List.range 5).all fun z1 =>
      (List.range 5).all fun t =>
        if z0 <= z1 && t <= z0 && z0 + z1 <= 8 + t && !(z0 == z1 && t == z0) then
          decide (countKills (canonMask0 z0) (canonMask1 z0 z1 t) <= pairBound z0 z1 t)
        else true

set_option maxHeartbeats 4000000 in
private lemma checkAll35_eq_true : checkAll35 = true := by
  decide +kernel

private lemma canonMask_testBit :
    ∀ (z0 z1 t : Fin 5) (r : Fin 8),
      z0.val ≤ z1.val → t.val ≤ z0.val → z0.val + z1.val ≤ 8 + t.val →
      (canonMask0 z0.val).testBit r.val = decide (z0.val ≤ r.val) ∧
      (canonMask1 z0.val z1.val t.val).testBit r.val =
        decide (¬ (r.val < t.val ∨ (z0.val ≤ r.val ∧ r.val < z0.val + z1.val - t.val))) := by
  decide +kernel

private lemma zeroCount_sum_le (c0 c1 : ℕ) :
    zeroCount c0 + zeroCount c1 ≤ 8 + commonZeros c0 c1 := by
  have hunion := Finset.card_union_add_card_inter (zeroSet c0) (zeroSet c1)
  have hle8 : (zeroSet c0 ∪ zeroSet c1).card ≤ 8 := by
    calc (zeroSet c0 ∪ zeroSet c1).card ≤ (Finset.univ : Finset (Fin 8)).card := Finset.card_le_univ _
      _ = 8 := by simp
  change (zeroSet c0).card + (zeroSet c1).card ≤ 8 + (zeroSet c0 ∩ zeroSet c1).card
  omega

private lemma exists_canon_perm (c0 c1 : ℕ)
    (hz0 : zeroCount c0 ≤ 4) (hz1 : zeroCount c1 ≤ 4) (hle : zeroCount c0 ≤ zeroCount c1) :
    ∃ σ : Equiv.Perm (Fin 8),
      permMask σ c0 = canonMask0 (zeroCount c0) ∧
      permMask σ c1 = canonMask1 (zeroCount c0) (zeroCount c1) (commonZeros c0 c1) := by
  let L00 := (List.finRange 8).filter fun r : Fin 8 => !c0.testBit r.val && !c1.testBit r.val
  let L01 := (List.finRange 8).filter fun r : Fin 8 => !c0.testBit r.val && c1.testBit r.val
  let L10 := (List.finRange 8).filter fun r : Fin 8 => c0.testBit r.val && !c1.testBit r.val
  let L11 := (List.finRange 8).filter fun r : Fin 8 => c0.testBit r.val && c1.testBit r.val
  let L := L00 ++ L01 ++ L10 ++ L11
  have hmem_all : ∀ r : Fin 8, r ∈ L := by
    intro r
    simp only [L, L00, L01, L10, L11, List.mem_append, List.mem_filter, List.mem_finRange, true_and]
    cases c0.testBit r.val <;> cases c1.testBit r.val <;> simp
  have hnd_each : L00.Nodup ∧ L01.Nodup ∧ L10.Nodup ∧ L11.Nodup :=
    ⟨(List.nodup_finRange 8).filter _, (List.nodup_finRange 8).filter _,
     (List.nodup_finRange 8).filter _, (List.nodup_finRange 8).filter _⟩
  have hL_nd : L.Nodup := by
    simp only [L, List.nodup_append, List.mem_append]
    refine ⟨⟨⟨hnd_each.1, hnd_each.2.1, fun a ha b hb => ?_⟩, hnd_each.2.2.1, fun a ha b hb => ?_⟩,
            hnd_each.2.2.2, fun a ha b hb => ?_⟩
    · simp only [L00, L01, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, Bool.not_eq_true'] at ha hb
      intro h; subst h; rw [ha.2] at hb; cases hb.2
    · simp only [L00, L01, L10, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, Bool.not_eq_true'] at ha hb
      intro h; subst h; rcases ha with ha | ha <;> (rw [ha.1] at hb; cases hb.1)
    · simp only [L00, L01, L10, L11, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, Bool.not_eq_true'] at ha hb
      intro h; subst h
      rcases ha with (ha | ha) | ha
      · rw [ha.1] at hb; cases hb.1
      · rw [ha.1] at hb; cases hb.1
      · rw [ha.2] at hb; cases hb.2
  have hL_len : L.length = 8 := by
    have hperm : L.Perm (List.finRange 8) :=
      (List.perm_ext_iff_of_nodup hL_nd (List.nodup_finRange 8)).mpr fun r =>
        ⟨fun _ => List.mem_finRange r, fun _ => hmem_all r⟩
    simpa using hperm.length_eq
  have hlen_sum : L00.length + L01.length + L10.length + L11.length = 8 := by
    simp only [L, List.length_append] at hL_len; omega
  have hlen00 : L00.length = commonZeros c0 c1 := by
    have hs : L00.toFinset = zeroSet c0 ∩ zeroSet c1 := by
      ext r; simp [L00, zeroSet]
    rw [← List.toFinset_card_of_nodup hnd_each.1, hs]; rfl
  have hlen0 : L00.length + L01.length = zeroCount c0 := by
    have hdisj : Disjoint L00.toFinset L01.toFinset := by
      rw [Finset.disjoint_left]; intro r h1 h2
      simp only [L00, L01, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        Bool.and_eq_true, Bool.not_eq_true'] at h1 h2
      rw [h1.2] at h2; cases h2.2
    have hunion : L00.toFinset ∪ L01.toFinset = zeroSet c0 := by
      ext r; simp only [L00, L01, zeroSet, Finset.mem_union, List.mem_toFinset, List.mem_filter,
        List.mem_finRange, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, Bool.not_eq_true']
      cases c0.testBit r.val <;> cases c1.testBit r.val <;> simp
    rw [← List.toFinset_card_of_nodup hnd_each.1, ← List.toFinset_card_of_nodup hnd_each.2.1,
        ← Finset.card_union_of_disjoint hdisj, hunion]; rfl
  have hlen1 : L00.length + L10.length = zeroCount c1 := by
    have hdisj : Disjoint L00.toFinset L10.toFinset := by
      rw [Finset.disjoint_left]; intro r h1 h2
      simp only [L00, L10, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        Bool.and_eq_true, Bool.not_eq_true'] at h1 h2
      rw [h1.1] at h2; cases h2.1
    have hunion : L00.toFinset ∪ L10.toFinset = zeroSet c1 := by
      ext r; simp only [L00, L10, zeroSet, Finset.mem_union, List.mem_toFinset, List.mem_filter,
        List.mem_finRange, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, Bool.not_eq_true']
      cases c0.testBit r.val <;> cases c1.testBit r.val <;> simp
    rw [← List.toFinset_card_of_nodup hnd_each.1, ← List.toFinset_card_of_nodup hnd_each.2.2.1,
        ← Finset.card_union_of_disjoint hdisj, hunion]; rfl
  have ht_le : commonZeros c0 c1 ≤ zeroCount c0 := Finset.card_le_card Finset.inter_subset_left
  have hsum_le : zeroCount c0 + zeroCount c1 ≤ 8 + commonZeros c0 c1 := zeroCount_sum_le c0 c1
  let σ : Equiv.Perm (Fin 8) := Equiv.ofBijective (fun r : Fin 8 => L[r.val]'(by omega)) (by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun a b hab => Fin.ext ((List.Nodup.getElem_inj_iff hL_nd).mp hab), rfl⟩)
  have hL_part : ∀ (r : Fin 8),
      (r.val < L00.length → σ r ∈ L00) ∧
      (L00.length ≤ r.val → r.val < L00.length + L01.length → σ r ∈ L01) ∧
      (L00.length + L01.length ≤ r.val → r.val < L00.length + L01.length + L10.length → σ r ∈ L10) ∧
      (L00.length + L01.length + L10.length ≤ r.val → σ r ∈ L11) := by
    intro r
    have hget : σ r = L[r.val]'(by omega) := rfl
    refine ⟨fun h1 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 => ?_⟩
    · have heq : L = L00 ++ (L01 ++ L10 ++ L11) := by simp [L, List.append_assoc]
      have hmem : (L00 ++ (L01 ++ L10 ++ L11))[r.val]'(by rw [← heq]; omega) ∈ L00 := by
        rw [List.getElem_append_left h1]; exact List.getElem_mem _
      simpa only [← heq, ← hget] using hmem
    · have heq : L = (L00 ++ L01) ++ (L10 ++ L11) := by simp [L, List.append_assoc]
      have hlen01 : r.val < (L00 ++ L01).length := by simp [List.length_append]; omega
      have hmem : ((L00 ++ L01) ++ (L10 ++ L11))[r.val]'(by rw [← heq]; omega) ∈ L01 := by
        rw [List.getElem_append_left hlen01, List.getElem_append_right h1]; exact List.getElem_mem _
      simpa only [← heq, ← hget] using hmem
    · have hlen012 : r.val < (L00 ++ L01 ++ L10).length := by simp [List.length_append]; omega
      have hlen01 : (L00 ++ L01).length ≤ r.val := by simp [List.length_append]; omega
      have hmem : ((L00 ++ L01 ++ L10) ++ L11)[r.val]'(by simp only [List.length_append]; omega) ∈ L10 := by
        rw [List.getElem_append_left hlen012, List.getElem_append_right hlen01]; exact List.getElem_mem _
      rw [hget]; exact hmem
    · have hlen012 : (L00 ++ L01 ++ L10).length ≤ r.val := by simp [List.length_append]; omega
      have hmem : ((L00 ++ L01 ++ L10) ++ L11)[r.val]'(by simp only [List.length_append]; omega) ∈ L11 := by
        rw [List.getElem_append_right hlen012]; exact List.getElem_mem _
      rw [hget]; exact hmem
  refine ⟨σ, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro s
    by_cases hs : s < 8
    · let r : Fin 8 := ⟨s, hs⟩
      have hrv : r.val = s := rfl
      change (permMask σ c0).testBit r.val = (canonMask0 (zeroCount c0)).testBit r.val
      rw [permMask, testBit_encodeBits8,
          (canonMask_testBit ⟨zeroCount c0, by omega⟩ ⟨zeroCount c1, by omega⟩
            ⟨commonZeros c0 c1, by omega⟩ r hle ht_le hsum_le).1]
      dsimp only [r]
      by_cases hr0 : s < L00.length
      · have hm := (hL_part r).1 (by rw [hrv]; omega)
        simp only [L00, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, Bool.not_eq_true'] at hm
        rw [hm.1]; symm; exact decide_eq_false (by omega)
      · by_cases hr1 : s < L00.length + L01.length
        · have hm := (hL_part r).2.1 (by rw [hrv]; omega) (by rw [hrv]; omega)
          simp only [L01, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, Bool.not_eq_true'] at hm
          rw [hm.1]; symm; exact decide_eq_false (by omega)
        · by_cases hr2 : s < L00.length + L01.length + L10.length
          · have hm := (hL_part r).2.2.1 (by rw [hrv]; omega) (by rw [hrv]; omega)
            simp only [L10, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true] at hm
            rw [hm.1]; symm; exact decide_eq_true (by omega)
          · have hm := (hL_part r).2.2.2 (by rw [hrv]; omega)
            simp only [L11, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true] at hm
            rw [hm.1]; symm; exact decide_eq_true (by omega)
    · have h2s : 256 ≤ 2 ^ s := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 8 ≤ s)
      have hcm_lt : canonMask0 (zeroCount c0) < 256 := lt_of_le_of_lt (Nat.sub_le _ _) (by decide)
      unfold permMask
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (encodeBits8_lt _) h2s),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hcm_lt h2s)]
  · apply Nat.eq_of_testBit_eq; intro s
    by_cases hs : s < 8
    · let r : Fin 8 := ⟨s, hs⟩
      have hrv : r.val = s := rfl
      change (permMask σ c1).testBit r.val =
        (canonMask1 (zeroCount c0) (zeroCount c1) (commonZeros c0 c1)).testBit r.val
      rw [permMask, testBit_encodeBits8,
          (canonMask_testBit ⟨zeroCount c0, by omega⟩ ⟨zeroCount c1, by omega⟩
            ⟨commonZeros c0 c1, by omega⟩ r hle ht_le hsum_le).2]
      dsimp only [r]
      by_cases hr0 : s < L00.length
      · have hm := (hL_part r).1 (by rw [hrv]; omega)
        simp only [L00, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, Bool.not_eq_true'] at hm
        rw [hm.2]; symm; exact decide_eq_false (by omega)
      · by_cases hr1 : s < L00.length + L01.length
        · have hm := (hL_part r).2.1 (by rw [hrv]; omega) (by rw [hrv]; omega)
          simp only [L01, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true] at hm
          rw [hm.2]; symm; exact decide_eq_true (by omega)
        · by_cases hr2 : s < L00.length + L01.length + L10.length
          · have hm := (hL_part r).2.2.1 (by rw [hrv]; omega) (by rw [hrv]; omega)
            simp only [L10, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, Bool.not_eq_true'] at hm
            rw [hm.2]; symm; exact decide_eq_false (by omega)
          · have hm := (hL_part r).2.2.2 (by rw [hrv]; omega)
            simp only [L11, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true] at hm
            rw [hm.2]; symm; exact decide_eq_true (by omega)
    · have h2s : 256 ≤ 2 ^ s := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 8 ≤ s)
      have hcm_lt : canonMask1 (zeroCount c0) (zeroCount c1) (commonZeros c0 c1) < 256 :=
        lt_of_le_of_lt ((Nat.sub_le _ _).trans (Nat.sub_le _ _)) (by decide)
      unfold permMask
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (encodeBits8_lt _) h2s),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hcm_lt h2s)]

private lemma ne_of_zeroSet_ne {a b : ℕ} (ha : a < 256) (hb : b < 256) (hne : a ≠ b) :
    ¬ (zeroCount a = zeroCount b ∧ commonZeros a b = zeroCount a) := by
  rintro ⟨heq, ht⟩
  apply hne
  unfold zeroCount at heq ht
  unfold commonZeros at ht
  have hsub1 : zeroSet a ∩ zeroSet b = zeroSet a :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  have hsub2 : zeroSet a ∩ zeroSet b = zeroSet b :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  have hzeq : zeroSet a = zeroSet b := hsub1.symm.trans hsub2
  apply Nat.eq_of_testBit_eq; intro s
  by_cases hs : s < 8
  · have hmem : (⟨s, hs⟩ : Fin 8) ∈ zeroSet a ↔ (⟨s, hs⟩ : Fin 8) ∈ zeroSet b := by rw [hzeq]
    simp only [zeroSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    cases ha' : a.testBit s <;> cases hb' : b.testBit s <;> simp_all
  · have h2s : 256 ≤ 2 ^ s := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 8 ≤ s)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha h2s),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hb h2s)]

private lemma pairBound_symm (z0 z1 t : ℕ) : pairBound z1 z0 t = pairBound z0 z1 t := by
  unfold pairBound
  by_cases h20 : z0 = 2 <;> by_cases h30 : z0 = 3 <;>
  by_cases h21 : z1 = 2 <;> by_cases h31 : z1 = 3 <;> simp_all

private lemma pairBound_to_int (k z0 z1 t : ℕ) (ht0 : t ≤ z0) (ht1 : t ≤ z1)
    (hne : ¬ (z0 = z1 ∧ t = z0)) (hk : k ≤ pairBound z0 z1 t) :
    (k : ℤ) + (if (z0 = 2 ∨ z0 = 3) ∧ (z1 = 2 ∨ z1 = 3) then 36 * (t : ℤ) else 0) ≤
    48 + (if (z0 = 2 ∧ z1 = 3) ∨ (z0 = 3 ∧ z1 = 2) then 36
          else if z0 = 3 ∧ z1 = 3 then 24 else 0) := by
  unfold pairBound at hk
  dsimp only at hk
  by_cases h20 : z0 = 2
  · subst h20
    by_cases h21 : z1 = 2
    · subst h21
      simp only [beq_self_eq_true, Bool.true_or, Bool.and_self, ↓reduceIte,
        show (2 == 3) = false by decide, Bool.and_false, Bool.false_and, Bool.or_self,
        Bool.false_eq_true] at hk
      simp only [true_or, and_self, ↓reduceIte, show ¬ (2 = 3) by decide, and_false, false_and, or_self]
      omega
    · by_cases h31 : z1 = 3
      · subst h31
        simp only [beq_self_eq_true, Bool.true_or, Bool.or_true, Bool.and_self, ↓reduceIte] at hk
        simp only [true_or, or_true, and_self, ↓reduceIte]
        omega
      · have hne2 : (z1 == 2) = false := beq_eq_false_iff_ne.mpr h21
        have hne3 : (z1 == 3) = false := beq_eq_false_iff_ne.mpr h31
        simp only [hne2, hne3, Bool.or_self, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte, h21, h31, or_self, and_false] at hk ⊢
        omega
  · by_cases h30 : z0 = 3
    · subst h30
      by_cases h21 : z1 = 2
      · subst h21
        simp only [beq_self_eq_true, Bool.true_or, Bool.or_true, Bool.and_self, ↓reduceIte,
          show (3 == 2) = false by decide, Bool.false_and] at hk
        simp only [or_true, true_or, and_self, ↓reduceIte]
        omega
      · by_cases h31 : z1 = 3
        · subst h31
          simp only [beq_self_eq_true, Bool.or_true, Bool.and_self, ↓reduceIte,
            show (3 == 2) = false by decide, Bool.false_and, Bool.and_false, Bool.or_self,
            Bool.false_eq_true] at hk
          simp only [or_true, and_self, ↓reduceIte, show ¬ (3 = 2) by decide, false_and, and_false, or_self]
          omega
        · have hne2 : (z1 == 2) = false := beq_eq_false_iff_ne.mpr h21
          have hne3 : (z1 == 3) = false := beq_eq_false_iff_ne.mpr h31
          simp only [hne2, hne3, Bool.or_self, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte, h21, h31, or_self, and_false] at hk ⊢
          omega
    · have hne20 : (z0 == 2) = false := beq_eq_false_iff_ne.mpr h20
      have hne30 : (z0 == 3) = false := beq_eq_false_iff_ne.mpr h30
      simp only [hne20, hne30, Bool.or_self, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, h20, h30, or_self, false_and] at hk ⊢
      omega

private lemma countKills_bound (c0 c1 : ℕ) (h0 : c0 < 256) (h1 : c1 < 256) (hne : c0 ≠ c1) :
    let z0 := zeroCount c0
    let z1 := zeroCount c1
    let t := commonZeros c0 c1
    (countKills c0 c1 : ℤ) +
      (if (z0 = 2 ∨ z0 = 3) ∧ (z1 = 2 ∨ z1 = 3) then 36 * (t : ℤ) else 0) ≤
    48 + (if (z0 = 2 ∧ z1 = 3) ∨ (z0 = 3 ∧ z1 = 2) then 36
          else if z0 = 3 ∧ z1 = 3 then 24 else 0) := by
  intro z0 z1 t
  by_cases hz0 : 5 ≤ z0
  · have hk := countKills_of_many_zeros c0 c1 hz0
    simp only [hk, Nat.cast_zero, zero_add]
    split_ifs <;> omega
  · by_cases hz1 : 5 ≤ z1
    · have hk : countKills c0 c1 = 0 := by
        rw [countKills_symm]; exact countKills_of_many_zeros c1 c0 hz1
      simp only [hk, Nat.cast_zero, zero_add]
      split_ifs <;> omega
    · have hcase : ∀ a b : ℕ, a < 256 → b < 256 → a ≠ b →
          zeroCount a ≤ 4 → zeroCount b ≤ 4 → zeroCount a ≤ zeroCount b →
          countKills a b ≤ pairBound (zeroCount a) (zeroCount b) (commonZeros a b) := by
        intro a b ha hb hab hza hzb hle
        obtain ⟨σ, hσ0, hσ1⟩ := exists_canon_perm a b hza hzb hle
        rw [← countKills_perm σ a b, hσ0, hσ1]
        have ht_le : commonZeros a b ≤ zeroCount a := Finset.card_le_card Finset.inter_subset_left
        have hnot_eq := ne_of_zeroSet_ne ha hb hab
        have hsum := zeroCount_sum_le a b
        have h1 := List.all_eq_true.mp checkAll35_eq_true (zeroCount a) (List.mem_range.mpr (by omega))
        have h2 := List.all_eq_true.mp h1 (zeroCount b) (List.mem_range.mpr (by omega))
        have h3 := List.all_eq_true.mp h2 (commonZeros a b) (List.mem_range.mpr (by omega))
        have hcond : (decide (zeroCount a ≤ zeroCount b) && decide (commonZeros a b ≤ zeroCount a) &&
            decide (zeroCount a + zeroCount b ≤ 8 + commonZeros a b) &&
            !(zeroCount a == zeroCount b && commonZeros a b == zeroCount a)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
            beq_eq_false_iff_ne, ne_eq]
          refine ⟨⟨⟨hle, ht_le⟩, hsum⟩, ?_⟩
          by_cases h : zeroCount a = zeroCount b
          · right; intro ht; exact hnot_eq ⟨h, ht⟩
          · left; exact h
        rw [if_pos hcond] at h3
        exact of_decide_eq_true h3
      have hcomm : commonZeros c1 c0 = commonZeros c0 c1 := by
        unfold commonZeros; rw [Finset.inter_comm]
      have hpb : countKills c0 c1 ≤ pairBound z0 z1 t := by
        by_cases hle : z0 ≤ z1
        · exact hcase c0 c1 h0 h1 hne (by omega) (by omega) hle
        · rw [countKills_symm]
          have h := hcase c1 c0 h1 h0 hne.symm (by omega) (by omega) (by omega)
          rw [hcomm, pairBound_symm] at h
          exact h
      have ht_le0 : t ≤ z0 := Finset.card_le_card Finset.inter_subset_left
      have ht_le1 : t ≤ z1 := Finset.card_le_card Finset.inter_subset_right
      exact pairBound_to_int (countKills c0 c1) z0 z1 t ht_le0 ht_le1 (ne_of_zeroSet_ne h0 h1 hne) hpb

/-! ### Layer 5: Weighted Cauchy-Schwarz averaging over Fin 8 and final solution -/

private lemma card_lt_pairs (S : Finset ℕ) :
    (S.offDiag.filter (fun p => p.1 < p.2)).card = S.card * (S.card - 1) / 2 := by
  let A := S.offDiag.filter (fun p => p.1 < p.2)
  let B := S.offDiag.filter (fun p => p.2 < p.1)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro p hpA hpB
    simp only [A, B, Finset.mem_filter] at hpA hpB; omega
  have hunion : A ∪ B = S.offDiag := by
    ext p
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · rintro ⟨h1, h2, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨⟨h1, h2, hne⟩, hlt⟩
      · exact Or.inr ⟨⟨h1, h2, hne⟩, hgt⟩
  have hbij : A.card = B.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [A, B, Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
      exact ⟨⟨hp.1.2.1, hp.1.1, Ne.symm hp.1.2.2⟩, hp.2⟩
    · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      simp only [A, B, Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
      exact ⟨(p.2, p.1), ⟨⟨hp.1.2.1, hp.1.1, Ne.symm hp.1.2.2⟩, hp.2⟩, rfl⟩
  have hsum : A.card + B.card = S.offDiag.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hoff : S.offDiag.card = S.card * (S.card - 1) := by
    rw [Finset.offDiag_card]
    cases h : S.card with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel, Nat.mul_succ, Nat.succ_mul]
  dsimp only [A] at hbij hsum
  omega

private lemma sum_abstract_lt_1680 (K : ℕ → ℕ → ℕ)
    (hK : ∀ c0 c1, c0 < 256 → c1 < 256 → c0 ≠ c1 →
      (K c0 c1 : ℤ) +
        (if (zeroCount c0 = 2 ∨ zeroCount c0 = 3) ∧ (zeroCount c1 = 2 ∨ zeroCount c1 = 3)
         then 36 * (commonZeros c0 c1 : ℤ) else 0) ≤
      48 + (if (zeroCount c0 = 2 ∧ zeroCount c1 = 3) ∨ (zeroCount c0 = 3 ∧ zeroCount c1 = 2) then 36
            else if zeroCount c0 = 3 ∧ zeroCount c1 = 3 then 24 else 0))
    (S : Finset ℕ) (hScard : S.card ≤ 8) (hSlt : ∀ c ∈ S, c < 256) :
    ∑ p ∈ S.offDiag.filter (fun p => p.1 < p.2), K p.1 p.2 < 1680 := by
  let P := S.offDiag.filter (fun p => p.1 < p.2)
  let S2 := S.filter (fun c => zeroCount c = 2)
  let S3 := S.filter (fun c => zeroCount c = 3)
  let S23 := S2 ∪ S3
  have hS23_disj : Disjoint S2 S3 := by
    rw [Finset.disjoint_left]; intro c h2 h3
    simp only [S2, S3, Finset.mem_filter] at h2 h3; omega
  have hpair_le : ∀ p ∈ P,
      (K p.1 p.2 : ℤ) +
        (if p.1 ∈ S23 ∧ p.2 ∈ S23 then 36 * (commonZeros p.1 p.2 : ℤ) else 0) ≤
      48 + (if (p.1 ∈ S2 ∧ p.2 ∈ S3) ∨ (p.1 ∈ S3 ∧ p.2 ∈ S2) then 36
            else if p.1 ∈ S3 ∧ p.2 ∈ S3 then 24 else 0) := by
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_offDiag] at hp
    have hb := hK p.1 p.2 (hSlt p.1 hp.1.1) (hSlt p.2 hp.1.2.1) hp.1.2.2
    have hm2 : ∀ c ∈ S, (c ∈ S2 ↔ zeroCount c = 2) := fun c hc => by simp [S2, hc]
    have hm3 : ∀ c ∈ S, (c ∈ S3 ↔ zeroCount c = 3) := fun c hc => by simp [S3, hc]
    have hm23 : ∀ c ∈ S, (c ∈ S23 ↔ zeroCount c = 2 ∨ zeroCount c = 3) := fun c hc => by
      simp [S23, S2, S3, hc]
    simpa only [hm2 p.1 hp.1.1, hm2 p.2 hp.1.2.1, hm3 p.1 hp.1.1, hm3 p.2 hp.1.2.1,
      hm23 p.1 hp.1.1, hm23 p.2 hp.1.2.1] using hb
  have hsum_le := Finset.sum_le_sum hpair_le
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_le
  have hP_card : P.card ≤ 28 := by
    have h1 := card_lt_pairs S
    have h2 : S.card * (S.card - 1) ≤ 8 * 7 := Nat.mul_le_mul hScard (by omega)
    dsimp only [P]; omega
  have h48 : (∑ _p ∈ P, (48 : ℤ)) ≤ 1344 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have : (P.card : ℤ) ≤ 28 := by exact_mod_cast hP_card
    linarith
  have hextra : (∑ p ∈ P, (if (p.1 ∈ S2 ∧ p.2 ∈ S3) ∨ (p.1 ∈ S3 ∧ p.2 ∈ S2) then (36 : ℤ)
      else if p.1 ∈ S3 ∧ p.2 ∈ S3 then 24 else 0)) =
      36 * (S2.card : ℤ) * (S3.card : ℤ) + 12 * (S3.card : ℤ) * ((S3.card : ℤ) - 1) := by
    have hpt : ∀ p ∈ P,
        (if (p.1 ∈ S2 ∧ p.2 ∈ S3) ∨ (p.1 ∈ S3 ∧ p.2 ∈ S2) then (36 : ℤ)
         else if p.1 ∈ S3 ∧ p.2 ∈ S3 then 24 else 0) =
        (if (p.1 ∈ S2 ∧ p.2 ∈ S3) ∨ (p.1 ∈ S3 ∧ p.2 ∈ S2) then (36 : ℤ) else 0) +
        (if p.1 ∈ S3 ∧ p.2 ∈ S3 then (24 : ℤ) else 0) := by
      intro p _
      by_cases h1 : (p.1 ∈ S2 ∧ p.2 ∈ S3) ∨ (p.1 ∈ S3 ∧ p.2 ∈ S2)
      · have hnot : ¬ (p.1 ∈ S3 ∧ p.2 ∈ S3) := by
          rintro ⟨ha3, hb3⟩
          rcases h1 with ⟨ha2, _⟩ | ⟨_, hb2⟩
          · exact Finset.disjoint_left.mp hS23_disj ha2 ha3
          · exact Finset.disjoint_left.mp hS23_disj hb2 hb3
        simp [h1, hnot]
      · simp [h1]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
    have h23_cnt : (P.filter fun p => (p.1 ∈ S2 ∧ p.2 ∈ S3) ∨ (p.1 ∈ S3 ∧ p.2 ∈ S2)).card =
        S2.card * S3.card := by
      rw [← Finset.card_product]
      refine Finset.card_bij (fun p _ => if p.1 ∈ S2 then (p.1, p.2) else (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [P, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_product] at hp ⊢
        rcases hp.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [h1, h2]
        · have hnot : p.1 ∉ S2 := fun hm => Finset.disjoint_left.mp hS23_disj hm h1
          simp [hnot, h1, h2]
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [P, Finset.mem_filter, Finset.mem_offDiag] at hp₁ hp₂
        by_cases h1 : p₁.1 ∈ S2 <;> by_cases h2 : p₂.1 ∈ S2 <;> simp only [h1, h2, ↓reduceIte] at heq
        · exact Prod.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq)
        · have hlt1 := hp₁.1.2; have hlt2 := hp₂.1.2
          have ha := congrArg Prod.fst heq; have hb := congrArg Prod.snd heq
          dsimp only at ha hb; omega
        · have hlt1 := hp₁.1.2; have hlt2 := hp₂.1.2
          have ha := congrArg Prod.fst heq; have hb := congrArg Prod.snd heq
          dsimp only at ha hb; omega
        · exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
      · intro q hq
        simp only [Finset.mem_product] at hq
        have hne : q.1 ≠ q.2 := fun h => Finset.disjoint_left.mp hS23_disj hq.1 (h ▸ hq.2)
        have h1S : q.1 ∈ S := (Finset.mem_filter.mp hq.1).1
        have h2S : q.2 ∈ S := (Finset.mem_filter.mp hq.2).1
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · refine ⟨(q.1, q.2), ?_, by simp [hq.1]⟩
          simp only [P, Finset.mem_filter, Finset.mem_offDiag]
          exact ⟨⟨⟨h1S, h2S, hne⟩, hlt⟩, Or.inl ⟨hq.1, hq.2⟩⟩
        · have hnot : q.2 ∉ S2 := fun hm => Finset.disjoint_left.mp hS23_disj hm hq.2
          refine ⟨(q.2, q.1), ?_, by simp [hnot]⟩
          simp only [P, Finset.mem_filter, Finset.mem_offDiag]
          exact ⟨⟨⟨h2S, h1S, Ne.symm hne⟩, hgt⟩, Or.inr ⟨hq.2, hq.1⟩⟩
    have h33_cnt : (P.filter fun p => p.1 ∈ S3 ∧ p.2 ∈ S3).card = S3.card * (S3.card - 1) / 2 := by
      have hset : (P.filter fun p => p.1 ∈ S3 ∧ p.2 ∈ S3) = S3.offDiag.filter (fun p => p.1 < p.2) := by
        ext p
        simp only [P, S3, Finset.mem_filter, Finset.mem_offDiag]
        tauto
      rw [hset, card_lt_pairs S3]
    have hsum1 : (∑ p ∈ P, if (p.1 ∈ S2 ∧ p.2 ∈ S3) ∨ (p.1 ∈ S3 ∧ p.2 ∈ S2) then (36 : ℤ) else 0) =
        36 * (S2.card : ℤ) * (S3.card : ℤ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, h23_cnt]
      push_cast; ring
    have hsum2 : (∑ p ∈ P, if p.1 ∈ S3 ∧ p.2 ∈ S3 then (24 : ℤ) else 0) =
        12 * (S3.card : ℤ) * ((S3.card : ℤ) - 1) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, h33_cnt]
      have heven : 2 ∣ S3.card * (S3.card - 1) := (Nat.even_mul_pred_self S3.card).two_dvd
      have hmul : S3.card * (S3.card - 1) / 2 * 24 = 12 * (S3.card * (S3.card - 1)) := by
        obtain ⟨k, hk⟩ := heven; rw [hk]; omega
      have hmul_z : ((S3.card * (S3.card - 1) / 2 : ℕ) : ℤ) * 24 =
          12 * ((S3.card * (S3.card - 1) : ℕ) : ℤ) := by exact_mod_cast hmul
      rw [hmul_z]
      cases h : S3.card with
      | zero => simp
      | succ m =>
        rw [Nat.add_sub_cancel]
        push_cast; ring
    linarith
  let d : Fin 8 → ℕ := fun r => (S23.filter fun c => r ∈ zeroSet c).card
  have hsum_d_zc : ∑ r : Fin 8, d r = ∑ c ∈ S23, zeroCount c := by
    have h1 : ∀ r : Fin 8, d r = ∑ c ∈ S23, if r ∈ zeroSet c then 1 else 0 := by
      intro r; dsimp only [d]; rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    have h2 : ∀ c : ℕ, zeroCount c = ∑ r : Fin 8, if r ∈ zeroSet c then 1 else 0 := by
      intro c; dsimp only [zeroCount]
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      congr 1; ext r; simp
    simp_rw [h1, h2]
    exact Finset.sum_comm
  have hsum_d : ∑ r : Fin 8, d r = 2 * S2.card + 3 * S3.card := by
    rw [hsum_d_zc, Finset.sum_union hS23_disj]
    have h2 : ∑ c ∈ S2, zeroCount c = 2 * S2.card := by
      rw [Finset.sum_congr rfl (fun c hc => (Finset.mem_filter.mp hc).2), Finset.sum_const, smul_eq_mul, mul_comm]
    have h3 : ∑ c ∈ S3, zeroCount c = 3 * S3.card := by
      rw [Finset.sum_congr rfl (fun c hc => (Finset.mem_filter.mp hc).2), Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  have hdouble : 2 * (∑ p ∈ P, if p.1 ∈ S23 ∧ p.2 ∈ S23 then commonZeros p.1 p.2 else 0) =
      (∑ r : Fin 8, d r * d r) - (2 * S2.card + 3 * S3.card) := by
    have hP23 : (P.filter fun p => p.1 ∈ S23 ∧ p.2 ∈ S23) = S23.offDiag.filter (fun p => p.1 < p.2) := by
      ext p
      simp only [P, S23, S2, S3, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_union]
      constructor
      · rintro ⟨⟨⟨_, _, hne⟩, hlt⟩, h1, h2⟩
        exact ⟨⟨h1, h2, hne⟩, hlt⟩
      · rintro ⟨⟨h1, h2, hne⟩, hlt⟩
        have h1S : p.1 ∈ S := by rcases h1 with h | h <;> exact h.1
        have h2S : p.2 ∈ S := by rcases h2 with h | h <;> exact h.1
        exact ⟨⟨⟨h1S, h2S, hne⟩, hlt⟩, h1, h2⟩
    have hsum_off : 2 * (∑ p ∈ S23.offDiag.filter (fun p => p.1 < p.2), commonZeros p.1 p.2) =
        ∑ p ∈ S23.offDiag, commonZeros p.1 p.2 := by
      let A := S23.offDiag.filter (fun p => p.1 < p.2)
      let B := S23.offDiag.filter (fun p => p.2 < p.1)
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]; intro p hpA hpB
        simp only [A, B, Finset.mem_filter] at hpA hpB; omega
      have hunion : A ∪ B = S23.offDiag := by
        ext p
        simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · rintro ⟨h1, h2, hne⟩
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inl ⟨⟨h1, h2, hne⟩, hlt⟩
          · exact Or.inr ⟨⟨h1, h2, hne⟩, hgt⟩
      have hsym : ∑ p ∈ A, commonZeros p.1 p.2 = ∑ p ∈ B, commonZeros p.1 p.2 := by
        refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [A, B, Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
          exact ⟨⟨hp.1.2.1, hp.1.1, Ne.symm hp.1.2.2⟩, hp.2⟩
        · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · intro p hp
          simp only [A, B, Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
          exact ⟨(p.2, p.1), ⟨⟨hp.1.2.1, hp.1.1, Ne.symm hp.1.2.2⟩, hp.2⟩, rfl⟩
        · intro p _; unfold commonZeros; rw [Finset.inter_comm]
      change 2 * ∑ p ∈ A, commonZeros p.1 p.2 = ∑ p ∈ S23.offDiag, commonZeros p.1 p.2
      rw [← hunion, Finset.sum_union hdisj, ← hsym, two_mul]
    have hsum_all : (∑ p ∈ S23.offDiag, commonZeros p.1 p.2) + (∑ c ∈ S23, zeroCount c) =
        ∑ r : Fin 8, d r * d r := by
      have hprod : ∑ p ∈ S23 ×ˢ S23, commonZeros p.1 p.2 = ∑ r : Fin 8, d r * d r := by
        have hstep : ∀ p : ℕ × ℕ, commonZeros p.1 p.2 =
            ∑ r : Fin 8, if r ∈ zeroSet p.1 ∧ r ∈ zeroSet p.2 then 1 else 0 := by
          intro p
          dsimp only [commonZeros]
          rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
          congr 1; ext r; simp
        simp_rw [hstep]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_product]
        have hf : ∀ a : ℕ, (∑ b ∈ S23, if r ∈ zeroSet a ∧ r ∈ zeroSet b then 1 else 0) =
            if r ∈ zeroSet a then d r else 0 := by
          intro a
          by_cases ha : r ∈ zeroSet a
          · simp only [ha, true_and, ↓reduceIte, d]
            rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          · simp only [ha, false_and, ↓reduceIte, Finset.sum_const_zero]
        simp_rw [hf]
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      have hdisj_od : Disjoint S23.offDiag S23.diag := by
        rw [Finset.disjoint_left]; intro p h1 h2
        exact (Finset.mem_offDiag.mp h1).2.2 (Finset.mem_diag.mp h2).2
      have hunion_od : S23.offDiag ∪ S23.diag = S23 ×ˢ S23 := by
        ext ⟨a, b⟩
        simp only [Finset.mem_union, Finset.mem_offDiag, Finset.mem_diag, Finset.mem_product]
        by_cases hab : a = b
        · subst hab; simp
        · simp [hab]
      have hsplit : ∑ p ∈ S23 ×ˢ S23, commonZeros p.1 p.2 =
          (∑ p ∈ S23.offDiag, commonZeros p.1 p.2) + ∑ c ∈ S23, commonZeros c c := by
        rw [← hunion_od, Finset.sum_union hdisj_od]
        congr 1
        refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
        · intro p hp; exact (Finset.mem_diag.mp hp).1
        · intro p₁ hp₁ p₂ hp₂ h
          exact Prod.ext h ((Finset.mem_diag.mp hp₁).2.symm.trans (h.trans (Finset.mem_diag.mp hp₂).2))
        · intro c hc; exact ⟨(c, c), Finset.mem_diag.mpr ⟨hc, rfl⟩, rfl⟩
        · intro p hp; rw [(Finset.mem_diag.mp hp).2]
      have hdiag : ∀ c, commonZeros c c = zeroCount c := fun c => by simp [commonZeros, zeroCount]
      simp_rw [hdiag] at hsplit
      linarith
    rw [← Finset.sum_filter, hP23, hsum_off]
    omega
  have hCS : (2 * (S2.card : ℤ) + 3 * (S3.card : ℤ)) ^ 2 ≤ 8 * ∑ r : Fin 8, ((d r : ℤ) * (d r : ℤ)) := by
    let D : ℤ := 2 * (S2.card : ℤ) + 3 * (S3.card : ℤ)
    have hD : ∑ r : Fin 8, (d r : ℤ) = D := by
      dsimp only [D]
      have := congrArg (Nat.cast (R := ℤ)) hsum_d
      simpa using this
    have hnn : (0 : ℤ) ≤ ∑ r : Fin 8, (8 * (d r : ℤ) - D) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ r : Fin 8, (8 * (d r : ℤ) - D) ^ 2 =
        64 * (∑ r : Fin 8, (d r : ℤ) * (d r : ℤ)) - 16 * D * (∑ r : Fin 8, (d r : ℤ)) + 8 * D ^ 2 := by
      have hpt : ∀ r : Fin 8, (8 * (d r : ℤ) - D) ^ 2 =
          64 * ((d r : ℤ) * (d r : ℤ)) - 16 * D * (d r : ℤ) + D ^ 2 := fun r => by ring
      simp_rw [hpt]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hexp, hD] at hnn
    nlinarith
  have hbonus_z :
      16 * (∑ p ∈ P, if p.1 ∈ S23 ∧ p.2 ∈ S23 then 36 * (commonZeros p.1 p.2 : ℤ) else 0) ≥
      36 * ((2 * (S2.card : ℤ) + 3 * (S3.card : ℤ)) ^ 2 - 8 * (2 * (S2.card : ℤ) + 3 * (S3.card : ℤ))) := by
    have h1 : (∑ p ∈ P, if p.1 ∈ S23 ∧ p.2 ∈ S23 then 36 * (commonZeros p.1 p.2 : ℤ) else 0) =
        36 * ((∑ p ∈ P, if p.1 ∈ S23 ∧ p.2 ∈ S23 then commonZeros p.1 p.2 else 0 : ℕ) : ℤ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
    have hle_sum : 2 * S2.card + 3 * S3.card ≤ ∑ r : Fin 8, d r * d r := by
      rw [← hsum_d]
      exact Finset.sum_le_sum fun r _ => Nat.le_mul_self (d r)
    have h2 : 2 * ((∑ p ∈ P, if p.1 ∈ S23 ∧ p.2 ∈ S23 then commonZeros p.1 p.2 else 0 : ℕ) : ℤ) =
        (∑ r : Fin 8, (d r : ℤ) * (d r : ℤ)) - (2 * (S2.card : ℤ) + 3 * (S3.card : ℤ)) := by
      have hd_z : ((2 * ∑ p ∈ P, if p.1 ∈ S23 ∧ p.2 ∈ S23 then commonZeros p.1 p.2 else 0 : ℕ) : ℤ) =
          (((∑ r : Fin 8, d r * d r) - (2 * S2.card + 3 * S3.card) : ℕ) : ℤ) := by
        exact_mod_cast hdouble
      rw [Nat.cast_sub hle_sum] at hd_z
      push_cast at hd_z ⊢
      exact hd_z
    rw [h1]
    nlinarith
  have htot_z : 16 * (∑ p ∈ P, (K p.1 p.2 : ℤ)) < 16 * 1680 := by
    set c2 : ℤ := (S2.card : ℤ)
    set c3 : ℤ := (S3.card : ℤ)
    have hquad : 16 * (1344 + 36 * c2 * c3 + 12 * c3 * (c3 - 1)) -
        36 * ((2 * c2 + 3 * c3) ^ 2 - 8 * (2 * c2 + 3 * c3)) < 16 * 1680 := by
      nlinarith [sq_nonneg (2 * c2 - c3 - 4), sq_nonneg (c3 - 5)]
    linarith
  have htot_nat : ((∑ p ∈ P, K p.1 p.2 : ℕ) : ℤ) < 1680 := by
    push_cast at htot_z ⊢; linarith
  exact_mod_cast htot_nat

private lemma exists_uncovered_idx {α : Type*} (P : Finset α) (f : α → Fin 1680 → Bool)
    (hsum : ∑ p ∈ P, (Finset.univ.filter fun idx : Fin 1680 => f p idx = true).card < 1680) :
    ∃ idx : Fin 1680, ∀ p ∈ P, f p idx = false := by
  by_contra hnone
  push Not at hnone
  have hunion : (Finset.univ : Finset (Fin 1680)) ⊆
      P.biUnion (fun p => Finset.univ.filter fun idx : Fin 1680 => f p idx = true) := by
    intro idx _
    obtain ⟨p, hp, hne⟩ := hnone idx
    exact Finset.mem_biUnion.mpr ⟨p, hp,
      Finset.mem_filter.mpr ⟨Finset.mem_univ idx, Bool.eq_true_of_not_eq_false hne⟩⟩
  have hcard : 1680 ≤ ∑ p ∈ P, (Finset.univ.filter fun idx : Fin 1680 => f p idx = true).card := by
    calc 1680 = (Finset.univ : Finset (Fin 1680)).card := by simp
      _ ≤ (P.biUnion (fun p => Finset.univ.filter fun idx : Fin 1680 => f p idx = true)).card :=
          Finset.card_le_card hunion
      _ ≤ ∑ p ∈ P, (Finset.univ.filter fun idx : Fin 1680 => f p idx = true).card :=
          Finset.card_biUnion_le
  omega

private def encodeCol8 (M : Fin 8 → Fin 8 → Bool) (j : Fin 8) : ℕ :=
  encodeBits8 (fun r => M r j)

lemma exists_good_pairing_8x8 (M : Fin 8 → Fin 8 → Bool) :
    ∃ (e : Fin 4 × Bool ≃ Fin 8) (r : Fin 8 → Fin 4 → Fin 5),
      (∀ i b, M (e (i, false)) b = true ↔ (r b i = 1 ∨ r b i = 2)) ∧
      (∀ i b, M (e (i, true)) b = true ↔ (r b i = 2 ∨ r b i = 3)) ∧
      (∀ b c : Fin 8, b ≠ c → ∃ i : Fin 4, r c i ≤ r b i) := by
  let S : Finset ℕ := Finset.univ.image (encodeCol8 M)
  have hScard : S.card ≤ 8 := by
    calc S.card ≤ (Finset.univ : Finset (Fin 8)).card := Finset.card_image_le
      _ = 8 := by simp
  have hSlt : ∀ c ∈ S, c < 256 := by
    intro c hc
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc
    exact encodeBits8_lt _
  let P := S.offDiag.filter (fun p => p.1 < p.2)
  have hsum_lt : ∑ p ∈ P, countKills p.1 p.2 < 1680 :=
    sum_abstract_lt_1680 countKills countKills_bound S hScard hSlt
  have hsum_lt' : ∑ p ∈ P, (Finset.univ.filter fun idx : Fin 1680 =>
      killsPair p.1 p.2 (getOriented idx) = true).card < 1680 := by
    have heq : ∑ p ∈ P, (Finset.univ.filter fun idx : Fin 1680 =>
        killsPair p.1 p.2 (getOriented idx) = true).card = ∑ p ∈ P, countKills p.1 p.2 :=
      Finset.sum_congr rfl fun p _ => (countKills_eq_fin_card p.1 p.2).symm
    rw [heq]; exact hsum_lt
  obtain ⟨idx, hidx⟩ := exists_uncovered_idx P (fun p idx => killsPair p.1 p.2 (getOriented idx)) hsum_lt'
  let p := getOriented idx
  have hp : validPair4 p = true := getOriented_valid idx
  let e := pair4ToEquiv p hp
  have he_get : ∀ i s, (e (i, s)).val = pair4Get p i s := fun i s => rfl
  have hraw : ∀ b i, rawRank ((encodeCol8 M b).testBit (pair4Get p i false))
                             ((encodeCol8 M b).testBit (pair4Get p i true)) < 4 := by
    intro b i; unfold rawRank; cases (encodeCol8 M b).testBit _ <;> cases (encodeCol8 M b).testBit _ <;> decide
  let rawOf : Fin 8 → Fin 4 → ℕ := fun b i =>
    rawRank ((encodeCol8 M b).testBit (pair4Get p i false))
            ((encodeCol8 M b).testBit (pair4Get p i true))
  let r : Fin 8 → Fin 4 → Fin 5 := fun b i => ⟨evalComp (rawOf b) i, evalComp_lt5 (rawOf b) (hraw b) i⟩
  refine ⟨e, r, ?_, ?_, ?_⟩
  · intro i b
    have hm := (evalComp_matches (fun j => M (e (j, false)) b) (fun j => M (e (j, true)) b) i).1
    have hreq : (fun j => rawRank (M (e (j, false)) b) (M (e (j, true)) b)) = rawOf b := by
      funext j
      dsimp only [rawOf, encodeCol8]
      rw [← he_get j false, ← he_get j true, testBit_encodeBits8, testBit_encodeBits8]
    rw [hreq] at hm
    simpa [r, Fin.ext_iff] using hm
  · intro i b
    have hm := (evalComp_matches (fun j => M (e (j, false)) b) (fun j => M (e (j, true)) b) i).2
    have hreq : (fun j => rawRank (M (e (j, false)) b) (M (e (j, true)) b)) = rawOf b := by
      funext j
      dsimp only [rawOf, encodeCol8]
      rw [← he_get j false, ← he_get j true, testBit_encodeBits8, testBit_encodeBits8]
    rw [hreq] at hm
    simpa [r, Fin.ext_iff] using hm
  · intro b c _
    have hkill_false : killsPair (encodeCol8 M b) (encodeCol8 M c) p = false := by
      set cb := encodeCol8 M b
      set cc := encodeCol8 M c
      by_cases heq : cb = cc
      · rw [heq, killsPair_eq_killsTuple, Bool.eq_false_iff, ne_eq, killsTuple_iff]
        rintro (h | h) <;> exact lt_irrefl _ (h 0)
      · have hbS : cb ∈ S := Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩
        have hcS : cc ∈ S := Finset.mem_image.mpr ⟨c, Finset.mem_univ c, rfl⟩
        rcases lt_or_gt_of_ne heq with hlt | hgt
        · exact hidx (cb, cc) (Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hbS, hcS, heq⟩, hlt⟩)
        · rw [killsPair_eq_killsTuple, killsTuple_symm, ← killsPair_eq_killsTuple]
          exact hidx (cc, cb) (Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hcS, hbS, Ne.symm heq⟩, hgt⟩)
    rw [killsPair_eq_killsTuple, Bool.eq_false_iff, ne_eq, killsTuple_iff] at hkill_false
    by_contra hno
    push Not at hno
    exact hkill_false (Or.inl fun i => hno i)

end OMA.Bipartite8x8

theorem OMA.solution : OMA.R_wp_bipartite_graph_R1_H3_R1.H2 := by
  intro M
  obtain ⟨e, r, h0, h1, hno⟩ := OMA.Bipartite8x8.exists_good_pairing_8x8 M
  exact ⟨OMA.Bipartite8x8.cyclicWord e r, OMA.Bipartite8x8.represents_of_ranks M e r h0 h1 hno⟩
