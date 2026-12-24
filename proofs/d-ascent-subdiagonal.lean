import OMAStatements.S_d_ascent_subdiagonal

-- Problem: A block criterion for the max-hat image of d-ascent sequences
-- Credit: @rongou
-- Community proposal #247912. Statement #347607. First proof #347734. Previous record #347845.
-- Use the insertion rule of Cerbai, Claesson and Sagan, arXiv:2406.12610,
-- Lemma 5.3. We extend the last-insertion argument of Theorem 6.2 to
-- all d by counting the earlier entries in the gap at the final descent.

open OMA.S_d_ascent_subdiagonal Finset
namespace HatBlocks
variable {w a : List ℕ} {x n d i : ℕ}

def bump (x y : ℕ) : ℕ := if x ≤ y then y+1 else y

def push (w : List ℕ) (x : ℕ) := w.map (bump x) ++ [x]

def Arrangement (w : List ℕ) := w.Perm (List.range' 1 w.length)

theorem strict (x : ℕ) : StrictMono (bump x) := by
  intro y z h
  simp only [bump]
  split_ifs <;> omega

@[simp] theorem push_len : (push w x).length = w.length + 1 := by simp [push]

@[simp] theorem hat_snoc : hatmax (a ++ [x]) = push (hatmax a) x := by
  simp [hatmax, List.foldl_append, push, bump]

@[simp] theorem hat_len (a : List ℕ) : (hatmax a).length = a.length := by
  induction a using List.reverseRecOn with
  | nil => rfl
  | append_singleton a x ih => simp [ih]

theorem get_last (w : List ℕ) (x : ℕ) : (w ++ [x]).getD w.length 0 = x := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by omega)]
  simp

@[simp] theorem push_last (w : List ℕ) (x : ℕ) : (push w x).getD w.length 0 = x := by
  simpa only [List.length_map, push] using get_last (w.map (bump x)) x

theorem hat_last (a : List ℕ) :
    (hatmax a).getD (a.length-1) 0 = a.getD (a.length-1) 0 := by
  induction a using List.reverseRecOn with
  | nil => rfl
  | append_singleton u y _ =>
    simpa only [hat_snoc, List.length_append, List.length_singleton, Nat.add_sub_cancel,
      get_last, hat_len] using push_last (hatmax u) y

theorem old_entry (hi : i < w.length) :
    (push w x).getD i 0 = bump x (w.getD i 0) := by
  unfold push
  have hi' : i < (w.map (bump x)).length := by simpa
  rw [List.getD_append _ _ _ _ hi', List.getD_eq_getElem _ _ hi',
      List.getElem_map, List.getD_eq_getElem _ _ hi]

theorem old_take (hi : i ≤ w.length) :
    (push w x).take i = (w.take i).map (bump x) := by
  unfold push
  rw [List.take_append_of_le_length (by simpa using hi), List.map_take]

theorem Arrangement.bounds (hw : Arrangement w) {y : ℕ} (hy : y ∈ w) :
    1 ≤ y ∧ y ≤ w.length := by
  have := List.mem_range'_1.mp (hw.mem_iff.mp hy)
  omega

theorem Arrangement.fresh (hw : Arrangement w) : w.Nodup :=
  hw.symm.nodup (List.nodup_range' 1)

theorem Arrangement.has (hw : Arrangement w) {y : ℕ}
    (lo : 1 ≤ y) (hi : y ≤ w.length) : y ∈ w :=
  hw.mem_iff.mpr (List.mem_range'_1.mpr (by omega))

theorem Arrangement.insert (hw : Arrangement w) (lo : 1 ≤ x) (hi : x ≤ w.length+1) :
    Arrangement (push w x) := by
  have nod : (push w x).Nodup := by
    refine List.nodup_append.mpr ⟨hw.fresh.map (strict x).injective, by simp, ?_⟩
    intro z hz t ht
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hz
    simp only [List.mem_singleton] at ht
    unfold bump
    split <;> omega
  unfold Arrangement
  rw [List.perm_ext_iff_of_nodup nod (List.nodup_range' 1)]
  intro z
  rw [List.mem_range'_1, push_len]
  simp only [push, List.mem_append, List.mem_singleton, List.mem_map]
  constructor
  · rintro (⟨y, hy, rfl⟩|rfl)
    · have := hw.bounds hy
      unfold bump
      split <;> omega
    · omega
  · intro hz
    rcases lt_trichotomy z x with h|h|h
    · left
      exact ⟨z, hw.has hz.1 (by omega), if_neg (by omega)⟩
    · exact Or.inr h
    · left
      refine ⟨z-1, hw.has (by omega) (by omega), ?_⟩
      unfold bump
      split <;> omega

-- Delete the last rank by pulling the prefix back through the order embedding.
theorem undo (h : Arrangement (w ++ [x])) :
    ∃ v, Arrangement v ∧ v.length = w.length ∧ push v x = w ++ [x] ∧
      1 ≤ x ∧ x ≤ v.length + 1 := by
  obtain ⟨lo, hi⟩ := h.bounds (show x ∈ w ++ [x] by simp)
  simp only [List.length_append, List.length_singleton] at hi
  let r := List.range' 1 w.length
  have hr : r.length = w.length := List.length_range'
  have ar : Arrangement r := by rw [Arrangement, hr]
  have hp := ar.insert lo (show x ≤ r.length + 1 by omega)
  have eq : w.Perm (r.map (bump x)) := by
    apply (List.perm_append_right_iff [x]).mp
    unfold Arrangement at h hp
    rw [push_len, hr] at hp
    rw [List.length_append, List.length_singleton] at h
    exact h.trans hp.symm
  let lower (z : ℕ) := if z < x then z else z-1
  have back (y : ℕ) : lower (bump x y) = y := by
    unfold lower bump
    split_ifs <;> omega
  have hlen : (w.map lower).length = w.length := List.length_map lower
  refine ⟨w.map lower, ?_, hlen, ?_, lo, by omega⟩
  · rw [Arrangement, hlen]
    have e : lower ∘ bump x = id := funext back
    simpa only [List.map_map, e, List.map_id] using eq.map lower
  · have restore : (w.map lower).map (bump x) = w := by
      rw [List.map_map]
      refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
      intro z hz
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp (eq.mem_iff.mp hz)
      simp only [Function.comp_apply, back, id_eq]
    rw [push, restore]

def Ranked (a : List ℕ) : Prop := ∀ i < a.length, 1 ≤ a.getD i 0 ∧ a.getD i 0 ≤ i+1

theorem ranked_snoc : Ranked (a ++ [x]) ↔ Ranked a ∧ 1 ≤ x ∧ x ≤ a.length+1 := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · simpa only [List.getD_append _ _ _ _ hi] using
        h i (by simp; omega)
    · simpa only [get_last] using h a.length (by simp)
  · rintro ⟨ha, lo, hi⟩ i he
    simp only [List.length_append, List.length_singleton] at he
    rcases (show i < a.length ∨ i = a.length by omega) with h|rfl
    · rw [List.getD_append _ _ _ _ h]; exact ha i h
    · rw [get_last]; exact ⟨lo, hi⟩

theorem ranked_hat (ha : Ranked a) : Arrangement (hatmax a) := by
  induction a using List.reverseRecOn with
  | nil => exact List.Perm.nil
  | append_singleton a x ih =>
    obtain ⟨h, lo, hi⟩ := ranked_snoc.mp ha
    rw [hat_snoc]
    exact (ih h).insert lo (by simpa only [hat_len] using hi)

theorem has_ranks (hw : Arrangement w) : ∃ a : List ℕ, Ranked a ∧ hatmax a = w := by
  suffices ∀ m, ∀ u : List ℕ, u.length = m → Arrangement u →
      ∃ a : List ℕ, Ranked a ∧ hatmax a = u from this _ w rfl hw
  intro m
  induction m with
  | zero =>
    intro u h _
    have : u = [] := List.length_eq_zero_iff.mp h
    subst u
    exact ⟨[], by simp [Ranked], rfl⟩
  | succ m ih =>
    intro u he hu
    cases u using List.reverseRecOn with
    | nil => simp at he
    | append_singleton z x =>
      obtain ⟨v, hv, len, e, lo, hi⟩ := undo hu
      simp only [List.length_append, List.length_singleton] at he
      obtain ⟨a, ha, rfl⟩ := ih v (by omega) hv
      exact ⟨a ++ [x], ranked_snoc.mpr ⟨ha, lo, by simpa using hi⟩, by rw [hat_snoc, e]⟩

theorem old_cut (hi : i < w.length) :
    IsCut d (push w x) i ↔ IsCut d w i := by
  have hprev : i-1 < w.length := by omega
  unfold IsCut
  rw [push_len, old_entry hi, old_entry hprev, (strict x).lt_iff_lt,
      old_take hprev.le, List.countP_map]
  have eq : ((w.take (i-1)).countP
      ((fun z => decide (bump x (w.getD i 0) < z ∧ z < bump x (w.getD (i-1) 0))) ∘ bump x)) =
      (w.take (i-1)).countP (fun z => decide (w.getD i 0 < z ∧ z < w.getD (i-1) 0)) := by
    apply List.countP_congr
    intro z _
    simp only [Function.comp_apply, decide_eq_true_eq, (strict x).lt_iff_lt]
  rw [eq]
  simp [hi, show i < w.length+1 by omega]

theorem count_between (hw : Arrangement w) (lo : 1 ≤ x) (y : ℕ) (hi : y ≤ w.length) :
    w.countP (fun z => decide (x ≤ z ∧ z < y)) = y-x := by
  let p := fun z => decide (x ≤ z ∧ z < y)
  have f : (w.filter p).toFinset = Ico x y := by
    ext z
    simp only [List.mem_toFinset, List.mem_filter, p, decide_eq_true_eq, mem_Ico]
    exact ⟨And.right, fun h => ⟨hw.has (by omega) (by omega), h⟩⟩
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hw.fresh.filter p),
      f, Nat.card_Ico]

theorem cut_count (hw : Arrangement w) (lo : 1 ≤ x) (pos : 1 ≤ w.length) :
    ((push w x).take (w.length-1)).countP
      (fun z => decide (x < z ∧ z < bump x (w.getD (w.length-1) 0))) =
      w.getD (w.length-1) 0 - x := by
  let y := w.getD (w.length-1) 0
  have lt : w.length-1 < w.length := by omega
  have hy : y ∈ w := by
    unfold y
    rw [List.getD_eq_getElem _ _ lt]
    exact List.getElem_mem lt
  let p := fun z => decide (x ≤ z ∧ z < y)
  have undo : w.take (w.length-1) ++ [y] = w := by
    unfold y
    rw [List.getD_eq_getElem _ _ lt, List.take_append_getElem lt,
      Nat.sub_add_cancel pos, List.take_length]
  have full : (w.take (w.length-1)).countP p = w.countP p := by
    have e := congrArg (List.countP p) undo
    simpa [List.countP_append, p] using e
  rw [old_take (Nat.sub_le ..), List.countP_map,
      ← count_between hw lo _ (hw.bounds hy).2, ← full]
  apply List.countP_congr
  intro z _
  have rel : x < bump x z ↔ x ≤ z := by unfold bump; split <;> omega
  simp only [p, y, Function.comp_apply, decide_eq_true_eq, rel, (strict x).lt_iff_lt]

theorem new_cut (hw : Arrangement w) (lo : 1 ≤ x) :
    IsCut d (push w x) w.length ↔
      1 ≤ w.length ∧ x+d ≤ w.getD (w.length-1) 0 := by
  by_cases pos : 1 ≤ w.length
  · have lt : w.length-1 < w.length := by omega
    unfold IsCut
    rw [push_len, push_last, old_entry lt]
    have e := cut_count hw lo pos
    rw [e]
    unfold bump
    split <;> omega
  · simp [IsCut, pos]

theorem asc_bounded (d : ℕ) (a : List ℕ) : ascD d a ≤ a.length := by
  unfold ascD
  exact (card_filter_le _ _).trans (card_range _).le

theorem valid_ranked (ha : IsDAscentSeq d a) : Ranked a := by
  intro i hi
  obtain ⟨lo, h⟩ := ha i hi
  have u := asc_bounded d (a.take i)
  rw [List.length_take] at u
  exact ⟨lo, by omega⟩

theorem valid_snoc :
    IsDAscentSeq d (a ++ [x]) ↔ IsDAscentSeq d a ∧ 1 ≤ x ∧ x ≤ 1 + ascD d a := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · have b := h i (by simp; omega)
      rwa [List.getD_append _ _ _ _ hi, List.take_append_of_le_length hi.le] at b
    · have b := h a.length (by simp)
      rwa [get_last, List.take_append_of_le_length le_rfl, List.take_length] at b
  · rintro ⟨ha, lo, hi⟩ i he
    simp only [List.length_append, List.length_singleton] at he
    rcases (show i < a.length ∨ i = a.length by omega) with h|rfl
    · rw [List.getD_append _ _ _ _ h, List.take_append_of_le_length h.le]
      exact ha i h
    · rw [get_last, List.take_append_of_le_length le_rfl, List.take_length]
      exact ⟨lo, hi⟩

theorem asc_snoc (d : ℕ) (a : List ℕ) (x : ℕ) :
    ascD d (a ++ [x]) = ascD d a +
      if a.length = 0 ∨ a.getD (a.length-1) 0 < x+d then 1 else 0 := by
  let P (u : List ℕ) (j : ℕ) := j = 0 ∨ u.getD (j-1) 0 < u.getD j 0 + d
  have keep : (range a.length).filter (P (a++[x])) = (range a.length).filter (P a) := by
    apply filter_congr
    intro j hj
    have h := mem_range.mp hj
    unfold P
    rw [List.getD_append _ _ _ _ h, List.getD_append _ _ _ _ (show j-1 < a.length by omega)]
  have last : P (a++[x]) a.length ↔
      a.length = 0 ∨ a.getD (a.length-1) 0 < x+d := by
    unfold P
    rw [get_last]
    by_cases h : a.length = 0
    · simp [h]
    · rw [List.getD_append _ _ _ _ (show a.length-1 < a.length by omega)]
  change ((range (a++[x]).length).filter (P (a++[x]))).card =
    ((range a.length).filter (P a)).card + _
  rw [List.length_append, List.length_singleton, range_add_one, filter_insert, keep, if_congr last rfl rfl]
  split
  · rw [card_insert_of_notMem (by simp)]
  · omega

def cuts (d : ℕ) (w : List ℕ) :=
  ((range w.length).filter (IsCut d w)).card

theorem block_le (d : ℕ) (hi : i < w.length) :
    blockIndex d w i ≤ 1 + cuts d w := by
  unfold blockIndex cuts
  exact Nat.add_le_add_left (card_le_card (filter_subset_filter _
    (range_mono (show i+1 ≤ w.length by omega)))) _

theorem final_block (d : ℕ) (h : 1 ≤ w.length) :
    blockIndex d w (w.length-1) = 1 + cuts d w := by
  unfold blockIndex cuts
  rw [Nat.sub_add_cancel h]

theorem old_block (d : ℕ) (x : ℕ) (hi : i < w.length) :
    blockIndex d (push w x) i = blockIndex d w i := by
  unfold blockIndex
  congr 2
  apply filter_congr
  intro j hj
  have := mem_range.mp hj
  apply old_cut (by omega)

theorem last_block (d : ℕ) (w : List ℕ) (x : ℕ) :
    blockIndex d (push w x) w.length = 1 + cuts d (push w x) := by
  unfold blockIndex cuts
  rw [congrArg range (push_len (w := w) (x := x))]

theorem cuts_snoc (d : ℕ) (hw : Arrangement w) (lo : 1 ≤ x) :
    cuts d (push w x) = cuts d w +
      if 1 ≤ w.length ∧ x+d ≤ w.getD (w.length-1) 0 then 1 else 0 := by
  have keep : (range w.length).filter (IsCut d (push w x)) =
      (range w.length).filter (IsCut d w) :=
    filter_congr (fun _ hj => old_cut (mem_range.mp hj))
  unfold cuts
  rw [congrArg range (push_len (w := w) (x := x)), range_add_one, filter_insert, keep, if_congr (new_cut hw lo) rfl rfl]
  split
  · rw [card_insert_of_notMem (by simp)]
  · omega

-- A new cut automatically forces the last value to be small enough.
-- In the reverse direction the final bound also controls unshifted old entries.
theorem block_snoc (hw : Arrangement w) (lo : 1 ≤ x) :
    IsBlockSubdiagonal d (push w x) ↔
      IsBlockSubdiagonal d w ∧ x + cuts d w ≤ w.length + 1 := by
  have ch := cuts_snoc d hw lo
  constructor
  · intro h
    have last := h w.length (by simp)
    rw [push_last, last_block, push_len] at last
    have b : x + cuts d w ≤ w.length + 1 := by omega
    refine ⟨?_, b⟩
    intro i hi
    have old := h i (by rw [push_len]; omega)
    rw [old_entry hi, old_block d x hi, push_len] at old
    have := block_le d hi
    unfold bump at old
    split at old <;> omega
  · rintro ⟨h, b⟩ i hi
    rw [push_len] at hi ⊢
    rcases (show i < w.length ∨ i = w.length by omega) with hi|rfl
    · rw [old_entry hi, old_block d x hi]
      have := h i hi
      unfold bump
      split <;> omega
    · rw [push_last, last_block, ch]
      split
      · next hc =>
          have old := h (w.length-1) (by omega)
          rw [final_block d hc.1] at old
          omega
      · omega

theorem complement (d : ℕ) (ha : Ranked a) :
    ascD d a + cuts d (hatmax a) = a.length := by
  induction a using List.reverseRecOn with
  | nil => rfl
  | append_singleton a x ih =>
    obtain ⟨ha, lo, _⟩ := ranked_snoc.mp ha
    have balance := ih ha
    rw [asc_snoc, hat_snoc, cuts_snoc d (ranked_hat ha) lo, hat_len, hat_last,
      List.length_append, List.length_singleton]
    split_ifs <;> omega

theorem criterion (d : ℕ) (ha : Ranked a) :
    IsDAscentSeq d a ↔ IsBlockSubdiagonal d (hatmax a) := by
  induction a using List.reverseRecOn with
  | nil => simp [IsDAscentSeq, IsBlockSubdiagonal]
  | append_singleton a x ih =>
    obtain ⟨ha, lo, _⟩ := ranked_snoc.mp ha
    rw [valid_snoc, hat_snoc, block_snoc (ranked_hat ha) lo, hat_len, ih ha]
    have balance := complement d ha
    exact and_congr_right (fun _ => by omega)

theorem answer (d n : ℕ) (w : List ℕ) (h : w.Perm (List.range' 1 n)) :
    (∃ a : List ℕ, IsDAscentSeq d a ∧ hatmax a = w) ↔ IsBlockSubdiagonal d w := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact (criterion d (valid_ranked ha)).mp ha
  · intro hw
    have ar : Arrangement w := by
      have len := h.length_eq
      rw [List.length_range'] at len
      rwa [Arrangement, len]
    obtain ⟨a, ha, e⟩ := has_ranks ar
    exact ⟨a, (criterion d ha).mpr (by rwa [e]), e⟩

end HatBlocks

theorem OMA.solution : type_of% @OMA.S_d_ascent_subdiagonal.main := by
  exact HatBlocks.answer
