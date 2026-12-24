import OMAStatements.S_d_ascent_subdiagonal

namespace OMA.D_ascent_subdiagonal

open OMA.S_d_ascent_subdiagonal

private def inc (x c : ℕ) : ℕ := if x ≤ c then c + 1 else c
private def dec (x c : ℕ) : ℕ := if x < c then c - 1 else c
private def step (w : List ℕ) (x : ℕ) : List ℕ := w.map (inc x) ++ [x]

private def IsInvSeq (a : List ℕ) : Prop :=
  ∀ i < a.length, 1 ≤ a.getD i 0 ∧ a.getD i 0 ≤ i + 1

private lemma inc_strictMono (x : ℕ) : StrictMono (inc x) := by
  intro a b h
  simp only [inc]
  split_ifs <;> omega

private lemma inc_lt_iff (x a b : ℕ) : inc x a < inc x b ↔ a < b :=
  (inc_strictMono x).lt_iff_lt

private lemma inc_dec (x c : ℕ) (h : c ≠ x) : inc x (dec x c) = c := by
  simp only [inc, dec]
  split_ifs <;> omega

private lemma dec_inc (x c : ℕ) : dec x (inc x c) = c := by
  simp only [inc, dec]
  split_ifs <;> omega

private lemma getD_append_left' (a b : List ℕ) (i : ℕ) (hi : i < a.length) :
    (a ++ b).getD i 0 = a.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma getD_append_singleton_last (a : List ℕ) (x i : ℕ) (hi : i = a.length) :
    (a ++ [x]).getD i 0 = x := by
  subst hi
  simp [List.getD_eq_getElem?_getD]

private lemma getD_take_lt (a : List ℕ) (m i : ℕ) (hi : i < m) :
    (a.take m).getD i 0 = a.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]

private lemma hatmax_append_singleton (a : List ℕ) (x : ℕ) :
    hatmax (a ++ [x]) = step (hatmax a) x := by
  simp only [hatmax, step, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

private lemma step_length (w : List ℕ) (x : ℕ) : (step w x).length = w.length + 1 := by
  simp [step]

private lemma hatmax_length (a : List ℕ) : (hatmax a).length = a.length := by
  induction a using List.reverseRecOn with
  | nil => rfl
  | append_singleton a x ih =>
    rw [hatmax_append_singleton, step_length, ih, List.length_append, List.length_singleton]

private lemma step_getD_lt (w : List ℕ) (x k : ℕ) (hk : k < w.length) :
    (step w x).getD k 0 = inc x (w.getD k 0) := by
  rw [step, getD_append_left' _ _ _ (by simp [hk])]
  simp [List.getD_eq_getElem?_getD, hk]

private lemma step_getD_last (w : List ℕ) (x k : ℕ) (hk : k = w.length) :
    (step w x).getD k 0 = x := by
  subst hk
  rw [step, getD_append_singleton_last _ _ _ (by simp)]

private lemma hatmax_getD_last (a : List ℕ) (x k : ℕ) (hk : k = a.length) :
    (hatmax (a ++ [x])).getD k 0 = x := by
  rw [hatmax_append_singleton, step_getD_last _ _ _ (by rw [hatmax_length a]; exact hk)]

private lemma hatmax_getD_last' (a : List ℕ) (ha : 0 < a.length) :
    (hatmax a).getD (a.length - 1) 0 = a.getD (a.length - 1) 0 := by
  induction a using List.reverseRecOn with
  | nil => simp at ha
  | append_singleton a x _ =>
    have hlen : (a ++ [x]).length - 1 = a.length := by simp
    rw [hlen, hatmax_getD_last a x a.length rfl, getD_append_singleton_last a x a.length rfl]

private lemma step_take_le (w : List ℕ) (x m : ℕ) (hm : m ≤ w.length) :
    (step w x).take m = (w.take m).map (inc x) := by
  rw [step, List.take_append_of_le_length (by simp [hm]), List.map_take]

private lemma perm_range'_erase_map_inc (m x : ℕ) (hx1 : 1 ≤ x) (hxm : x ≤ m + 1) :
    ((List.range' 1 m).map (inc x)).Perm ((List.range' 1 (m + 1)).erase x) := by
  have hnd1 : ((List.range' 1 m).map (inc x)).Nodup :=
    (List.nodup_range' (s := 1) (n := m)).map (inc_strictMono x).injective
  have hnd_all : (List.range' 1 (m + 1)).Nodup := List.nodup_range' (s := 1) (n := m + 1)
  have hnd2 : ((List.range' 1 (m + 1)).erase x).Nodup := hnd_all.erase x
  refine (List.perm_ext_iff_of_nodup hnd1 hnd2).2 ?_
  intro y
  rw [List.mem_map, List.Nodup.mem_erase_iff hnd_all]
  simp only [List.mem_range'_1]
  constructor
  · rintro ⟨c, ⟨hc1, hcm⟩, rfl⟩
    simp only [inc]
    split_ifs <;> omega
  · rintro ⟨hne, hy1, hym⟩
    refine ⟨dec x y, ⟨?_, ?_⟩, inc_dec x y hne⟩
    · simp only [dec]; split_ifs <;> omega
    · simp only [dec]; split_ifs <;> omega

private lemma step_perm (w : List ℕ) (x : ℕ) (hw : w.Perm (List.range' 1 w.length))
    (hx1 : 1 ≤ x) (hx2 : x ≤ w.length + 1) :
    (step w x).Perm (List.range' 1 (w.length + 1)) := by
  have hmem : x ∈ List.range' 1 (w.length + 1) := by
    rw [List.mem_range'_1]; omega
  have h1 : (w.map (inc x) ++ [x]).Perm (x :: w.map (inc x)) :=
    List.perm_append_singleton x (w.map (inc x))
  have h2 : (x :: w.map (inc x)).Perm (x :: (List.range' 1 w.length).map (inc x)) :=
    (hw.map (inc x)).cons x
  have h3 : (x :: (List.range' 1 w.length).map (inc x)).Perm
      (x :: (List.range' 1 (w.length + 1)).erase x) :=
    (perm_range'_erase_map_inc w.length x hx1 hx2).cons x
  have h4 : (x :: (List.range' 1 (w.length + 1)).erase x).Perm (List.range' 1 (w.length + 1)) :=
    (List.perm_cons_erase hmem).symm
  exact ((h1.trans h2).trans h3).trans h4

private lemma hatmax_perm (a : List ℕ) (ha : IsInvSeq a) :
    (hatmax a).Perm (List.range' 1 a.length) := by
  induction a using List.reverseRecOn with
  | nil => simp [hatmax]
  | append_singleton a x ih =>
    have ha' : IsInvSeq a := by
      intro i hi
      have h := ha i (by simp; omega)
      rwa [getD_append_left' a [x] i hi] at h
    have hx := ha a.length (by simp)
    rw [getD_append_singleton_last a x a.length rfl] at hx
    rw [hatmax_append_singleton, List.length_append, List.length_singleton]
    have h := step_perm (hatmax a) x (by simpa [hatmax_length a] using ih ha') hx.1
      (by rw [hatmax_length a]; exact hx.2)
    simpa [hatmax_length a] using h

private lemma exists_invSeq_hatmax (n : ℕ) (w : List ℕ) (hw : w.Perm (List.range' 1 n)) :
    ∃ a : List ℕ, a.length = n ∧ IsInvSeq a ∧ hatmax a = w := by
  induction n generalizing w with
  | zero =>
    simp at hw
    exact ⟨[], rfl, by intro i hi; simp at hi, by simp [hatmax, hw]⟩
  | succ m ih =>
    have hlen : w.length = m + 1 := by simpa using hw.length_eq
    have hne : w ≠ [] := by intro h; simp [h] at hlen
    let v := w.dropLast
    let x := w.getLast hne
    have hwx : w = v ++ [x] := (List.dropLast_append_getLast hne).symm
    rw [hwx] at hw hlen ⊢
    have hvlen : v.length = m := by simp at hlen; omega
    have hmem : x ∈ List.range' 1 (m + 1) := hw.subset (by simp)
    rw [List.mem_range'_1] at hmem
    have hx1 : 1 ≤ x := by omega
    have hx2 : x ≤ m + 1 := by omega
    have hnd_all : (List.range' 1 (m + 1)).Nodup := List.nodup_range' (s := 1) (n := m + 1)
    have hvperm : v.Perm ((List.range' 1 (m + 1)).erase x) := by
      have h1 : (x :: v).Perm (List.range' 1 (m + 1)) :=
        (List.perm_append_singleton x v).symm.trans hw
      simpa using h1.erase x
    have hmap_perm : v.Perm ((List.range' 1 m).map (inc x)) :=
      hvperm.trans (perm_range'_erase_map_inc m x hx1 hx2).symm
    let v' := v.map (dec x)
    have hv'perm : v'.Perm (List.range' 1 m) := by
      have h := hmap_perm.map (dec x)
      rw [List.map_map] at h
      have hid : (dec x ∘ inc x) = id := funext (dec_inc x)
      rw [hid, List.map_id] at h
      exact h
    obtain ⟨a', ha'len, ha'inv, ha'eq⟩ := ih v' hv'perm
    refine ⟨a' ++ [x], by simp [ha'len], ?_, ?_⟩
    · intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hil : i < a'.length
      · have h := ha'inv i hil
        rwa [getD_append_left' a' [x] i hil]
      · have hieq : i = a'.length := by omega
        rw [getD_append_singleton_last a' x i hieq, hieq, ha'len]
        exact ⟨hx1, hx2⟩
    · rw [hatmax_append_singleton, ha'eq]
      simp only [step, v', List.map_map]
      congr 1
      have hid : v = v.map id := (List.map_id v).symm
      conv_rhs => rw [hid]
      apply List.map_congr_left
      intro c hc
      have hc' : c ∈ (List.range' 1 (m + 1)).erase x := hvperm.subset hc
      exact inc_dec x c ((List.Nodup.mem_erase_iff hnd_all).1 hc').1

private lemma countP_range'_between (a b m : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ m) :
    ((List.range' 1 m).erase b).countP (fun c => decide (a ≤ c ∧ c < b)) = b - a := by
  have hmem : b ∈ List.range' 1 m := by
    rw [List.mem_range'_1]; omega
  have hperm : (List.range' 1 m).Perm (b :: (List.range' 1 m).erase b) :=
    List.perm_cons_erase hmem
  have heq : (List.range' 1 m).countP (fun c => decide (a ≤ c ∧ c < b)) =
      ((List.range' 1 m).erase b).countP (fun c => decide (a ≤ c ∧ c < b)) := by
    rw [hperm.countP_eq, List.countP_cons]
    simp
  rw [← heq]
  have hgen : ∀ s n : ℕ, (List.range' s n).countP (fun c => decide (a ≤ c ∧ c < b)) =
      min (s + n) b - max s a := by
    intro s n
    induction n generalizing s with
    | zero => simp
    | succ k ih =>
      rw [List.range'_succ, List.countP_cons, ih (s + 1)]
      by_cases h : a ≤ s ∧ s < b
      · simp [h]; omega
      · simp [h]; omega
  rw [hgen 1 m]
  omega

private lemma isCut_step_preserve (d : ℕ) (w : List ℕ) (x k : ℕ) (hk : k < w.length) :
    IsCut d (step w x) k ↔ IsCut d w k := by
  simp only [IsCut, step_length]
  have hk_get : (step w x).getD k 0 = inc x (w.getD k 0) := step_getD_lt w x k hk
  have hk1_get : (step w x).getD (k - 1) 0 = inc x (w.getD (k - 1) 0) :=
    step_getD_lt w x (k - 1) (by omega)
  have htake : (step w x).take (k - 1) = (w.take (k - 1)).map (inc x) :=
    step_take_le w x (k - 1) (by omega)
  have hcnt_eq : ((step w x).take (k - 1)).countP
      (fun y => decide ((step w x).getD k 0 < y ∧ y < (step w x).getD (k - 1) 0)) =
      (w.take (k - 1)).countP
      (fun c => decide (w.getD k 0 < c ∧ c < w.getD (k - 1) 0)) := by
    rw [htake, hk_get, hk1_get, List.countP_map]
    congr 1; funext c; simp [Function.comp, inc_lt_iff]
  rw [hk_get, hk1_get, inc_lt_iff]
  rw [hk_get, hk1_get] at hcnt_eq
  constructor
  · rintro ⟨h1, _, hlt, hcnt⟩
    exact ⟨h1, hk, hlt, by rwa [← hcnt_eq]⟩
  · rintro ⟨h1, _, hlt, hcnt⟩
    exact ⟨h1, by omega, hlt, by rwa [hcnt_eq]⟩

private lemma isCut_hatmax_last (d : ℕ) (a : List ℕ) (x : ℕ) (ha : IsInvSeq (a ++ [x])) :
    IsCut d (hatmax (a ++ [x])) a.length ↔
      1 ≤ a.length ∧ x + d ≤ a.getD (a.length - 1) 0 := by
  have ha' : IsInvSeq a := by
    intro i hi
    have h := ha i (by simp; omega)
    rwa [getD_append_left' a [x] i hi] at h
  have hx := ha a.length (by simp)
  rw [getD_append_singleton_last a x a.length rfl] at hx
  have hu_len : (hatmax a).length = a.length := hatmax_length a
  simp only [IsCut, hatmax_append_singleton, step_length, hu_len]
  by_cases h1 : 1 ≤ a.length
  · set b := a.getD (a.length - 1) 0
    have hb := ha' (a.length - 1) (by omega)
    have h_last : (step (hatmax a) x).getD a.length 0 = x :=
      step_getD_last (hatmax a) x a.length hu_len.symm
    have h_prev : (step (hatmax a) x).getD (a.length - 1) 0 = inc x b := by
      rw [step_getD_lt (hatmax a) x (a.length - 1) (by omega), hatmax_getD_last' a (by omega)]
    rw [h_last, h_prev]
    have hperm_count : x ≤ b →
        ((step (hatmax a) x).take (a.length - 1)).countP
          (fun y => decide (x < y ∧ y < inc x b)) = b - x := by
      intro hle
      have hb_eq : inc x b = b + 1 := by simp [inc, hle]
      rw [hb_eq, step_take_le (hatmax a) x (a.length - 1) (by omega), List.countP_map]
      have hpred : (fun y => decide (x < y ∧ y < b + 1)) ∘ inc x =
          (fun c => decide (x ≤ c ∧ c < b)) := by
        funext c; simp only [Function.comp, inc]
        by_cases hc : x ≤ c
        · simp [hc]
        · simp [hc]; omega
      rw [hpred]
      have hne : hatmax a ≠ [] := by intro h; simp [h] at hu_len; omega
      have hgl : (hatmax a).getLast hne = b := by
        rw [List.getLast_eq_getElem]
        have := hatmax_getD_last' a (by omega)
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : a.length - 1 < (hatmax a).length),
          Option.getD_some] at this
        simpa [hu_len, b, List.getD_eq_getElem?_getD] using this
      have hsplit : hatmax a = (hatmax a).take (a.length - 1) ++ [b] := by
        have ht := List.take_append_getLast (hatmax a) hne
        rw [hgl, hu_len] at ht
        simpa using ht.symm
      have hperm_take : ((hatmax a).take (a.length - 1)).Perm ((List.range' 1 a.length).erase b) := by
        have h1p : (b :: (hatmax a).take (a.length - 1)).Perm (List.range' 1 a.length) := by
          have h := (List.perm_append_singleton b ((hatmax a).take (a.length - 1))).symm
          rw [← hsplit] at h
          exact h.trans (hatmax_perm a ha')
        simpa using h1p.erase b
      rw [hperm_take.countP_eq, countP_range'_between x b a.length hx.1 hle (by omega)]
    constructor
    · rintro ⟨_, _, hlt, hcnt⟩
      have hle : x ≤ b := by simp only [inc] at hlt; split_ifs at hlt <;> omega
      rw [hperm_count hle] at hcnt
      exact ⟨h1, by omega⟩
    · rintro ⟨_, hxd⟩
      have hle : x ≤ b := by omega
      refine ⟨h1, by omega, by simp only [inc]; split_ifs; omega, ?_⟩
      rw [hperm_count hle]; omega
  · constructor
    · rintro ⟨h, _⟩; exact absurd h h1
    · rintro ⟨h, _⟩; exact absurd h h1

private lemma isCut_hatmax (d : ℕ) (a : List ℕ) (ha : IsInvSeq a) (k : ℕ) :
    IsCut d (hatmax a) k ↔
      1 ≤ k ∧ k < a.length ∧ a.getD k 0 + d ≤ a.getD (k - 1) 0 := by
  induction a using List.reverseRecOn with
  | nil => simp [IsCut, hatmax]
  | append_singleton a x ih =>
    have ha' : IsInvSeq a := by
      intro i hi
      have h := ha i (by simp; omega)
      rwa [getD_append_left' a [x] i hi] at h
    by_cases hk : k < a.length
    · rw [hatmax_append_singleton,
        isCut_step_preserve d (hatmax a) x k (by rw [hatmax_length a]; exact hk), ih ha',
        getD_append_left' a [x] k hk, getD_append_left' a [x] (k - 1) (by omega)]
      simp only [List.length_append, List.length_singleton]
      omega
    · by_cases hkeq : k = a.length
      · subst hkeq
        rw [isCut_hatmax_last d a x ha, getD_append_singleton_last a x a.length rfl]
        simp only [List.length_append, List.length_singleton, lt_add_iff_pos_right, zero_lt_one,
          true_and]
        constructor
        · rintro ⟨h1, hxd⟩
          rw [getD_append_left' a [x] (a.length - 1) (by omega)]
          exact ⟨h1, hxd⟩
        · rintro ⟨h1, hxd⟩
          rw [getD_append_left' a [x] (a.length - 1) (by omega)] at hxd
          exact ⟨h1, hxd⟩
      · have hge : (hatmax (a ++ [x])).length ≤ k := by
          rw [hatmax_length]; simp; omega
        simp only [IsCut, List.length_append, List.length_singleton]
        constructor
        · rintro ⟨_, hlt, _⟩; rw [hatmax_length] at hlt; simp at hlt; omega
        · rintro ⟨_, hlt, _⟩; omega

private lemma blockIndex_add_ascD (d : ℕ) (a : List ℕ) (ha : IsInvSeq a) (k : ℕ) (hk : k < a.length) :
    blockIndex d (hatmax a) k + ascD d (a.take (k + 1)) = k + 2 := by
  simp only [blockIndex, ascD, List.length_take_of_le (by omega : k + 1 ≤ a.length)]
  have hpart : ((Finset.range (k + 1)).filter fun m => IsCut d (hatmax a) m).card +
      ((Finset.range (k + 1)).filter fun j =>
        j = 0 ∨ (a.take (k + 1)).getD (j - 1) 0 < (a.take (k + 1)).getD j 0 + d).card =
      (Finset.range (k + 1)).card := by
    have hfilt : (Finset.range (k + 1)).filter (fun j =>
        j = 0 ∨ (a.take (k + 1)).getD (j - 1) 0 < (a.take (k + 1)).getD j 0 + d) =
        (Finset.range (k + 1)).filter (fun j => ¬ IsCut d (hatmax a) j) := by
      apply Finset.filter_congr
      intro j hj
      rw [Finset.mem_range] at hj
      rw [isCut_hatmax d a ha j, getD_take_lt a (k + 1) j hj,
        getD_take_lt a (k + 1) (j - 1) (by omega)]
      omega
    rw [hfilt, Finset.card_filter_add_card_filter_not]
  rw [Finset.card_range] at hpart
  omega

private lemma blockIndex_mono (d : ℕ) (w : List ℕ) {i j : ℕ} (hij : i ≤ j) :
    blockIndex d w i ≤ blockIndex d w j := by
  simp only [blockIndex]
  apply Nat.add_le_add_left
  apply Finset.card_le_card
  exact Finset.filter_subset_filter _ (Finset.range_mono (by omega))

private lemma ascD_take_succ (d : ℕ) (a : List ℕ) (m : ℕ) (hm : m + 1 < a.length) :
    ascD d (a.take (m + 2)) = ascD d (a.take (m + 1)) +
      if a.getD m 0 < a.getD (m + 1) 0 + d then 1 else 0 := by
  simp only [ascD, List.length_take_of_le (by omega : m + 2 ≤ a.length),
    List.length_take_of_le (by omega : m + 1 ≤ a.length)]
  rw [show m + 2 = (m + 1) + 1 by omega, Finset.range_add_one, Finset.filter_insert]
  have hnot : m + 1 ∉ (Finset.range (m + 1)).filter
      (fun j => j = 0 ∨ (a.take ((m + 1) + 1)).getD (j - 1) 0 < (a.take ((m + 1) + 1)).getD j 0 + d) := by simp
  have hcongr : (Finset.range (m + 1)).filter (fun j =>
      j = 0 ∨ (a.take ((m + 1) + 1)).getD (j - 1) 0 < (a.take ((m + 1) + 1)).getD j 0 + d) =
      (Finset.range (m + 1)).filter (fun j =>
      j = 0 ∨ (a.take (m + 1)).getD (j - 1) 0 < (a.take (m + 1)).getD j 0 + d) := by
    apply Finset.filter_congr
    intro j hj
    rw [Finset.mem_range] at hj
    rw [getD_take_lt a ((m + 1) + 1) j (by omega),
      getD_take_lt a ((m + 1) + 1) (j - 1) (by omega),
      getD_take_lt a (m + 1) j hj,
      getD_take_lt a (m + 1) (j - 1) (by omega)]
  rw [hcongr] at hnot
  rw [hcongr, Nat.add_sub_cancel, getD_take_lt a ((m + 1) + 1) (m + 1) (by omega),
    getD_take_lt a ((m + 1) + 1) m (by omega)]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or]
  split_ifs with hcond
  · rw [Finset.card_insert_of_notMem hnot]
  · simp

private lemma getD_le_of_isDAscentSeq (d : ℕ) (a : List ℕ) (ha : IsDAscentSeq d a) (k : ℕ)
    (hk : k < a.length) :
    a.getD k 0 ≤ ascD d (a.take (k + 1)) := by
  induction k with
  | zero =>
    have h := ha 0 hk
    have h0 : ascD d (a.take 0) = 0 := by simp [ascD]
    have h1 : ascD d (a.take 1) = 1 := by
      simp [ascD, List.length_take_of_le (by omega : 1 ≤ a.length), Finset.filter_singleton]
    rw [h0] at h
    rw [h1]
    exact h.2
  | succ m ih =>
    have hm : m < a.length := by omega
    rw [ascD_take_succ d a m hk]
    by_cases hcond : a.getD m 0 < a.getD (m + 1) 0 + d
    · rw [if_pos hcond]
      have h := (ha (m + 1) hk).2
      omega
    · rw [if_neg hcond, Nat.add_zero]
      have hprev := ih hm
      by_cases hd : d = 0
      · subst hd; omega
      · have := (ha m hm).2
        omega

private lemma hatmax_getD_le_add (a : List ℕ) (k : ℕ) (hk : k < a.length) :
    (hatmax a).getD k 0 ≤ a.getD k 0 + (a.length - 1 - k) := by
  induction a using List.reverseRecOn with
  | nil => simp at hk
  | append_singleton a x ih =>
    simp only [List.length_append, List.length_singleton] at hk ⊢
    by_cases hlt : k < a.length
    · rw [hatmax_append_singleton, step_getD_lt _ _ k (by rw [hatmax_length a]; exact hlt),
        getD_append_left' a [x] k hlt]
      have h1 := ih hlt
      simp only [inc]
      split_ifs <;> omega
    · have heq : k = a.length := by omega
      rw [hatmax_getD_last a x k heq, getD_append_singleton_last a x k heq]
      omega

private lemma exists_violator (d : ℕ) (a : List ℕ) (ha : IsInvSeq a) (i : ℕ)
    (hi : i < a.length) (hviol : 1 + ascD d (a.take i) < a.getD i 0) :
    ∀ t : ℕ, i ≤ t → t < a.length →
      ∃ j ≤ t, t + 3 ≤ (hatmax (a.take (t + 1))).getD j 0 + blockIndex d (hatmax a) j := by
  intro t hit htl
  induction t with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    have h0 := ha 0 hi
    have hasc : ascD d (a.take 0) = 0 := by simp [ascD]
    rw [hasc] at hviol
    omega
  | succ m ih =>
    have htake_eq : a.take (m + 2) = a.take (m + 1) ++ [a.getD (m + 1) 0] := by
      have h := List.take_succ_eq_append_getElem htl
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htl, Option.getD_some]
      exact h
    have hlen_take : (a.take (m + 1)).length = m + 1 := List.length_take_of_le (by omega)
    by_cases heq : m + 1 = i
    · subst heq
      refine ⟨m + 1, le_refl _, ?_⟩
      have hval : (hatmax (a.take (m + 2))).getD (m + 1) 0 = a.getD (m + 1) 0 := by
        rw [htake_eq, hatmax_getD_last (a.take (m + 1)) _ (m + 1) hlen_take.symm]
      have hblk := blockIndex_add_ascD d a ha (m + 1) htl
      rw [show (m + 1) + 1 = m + 2 by omega] at hblk
      have hasc_le : ascD d (a.take (m + 2)) ≤ ascD d (a.take (m + 1)) + 1 := by
        rw [ascD_take_succ d a m htl]
        split_ifs <;> omega
      change m + 4 ≤ (hatmax (a.take (m + 2))).getD (m + 1) 0 + blockIndex d (hatmax a) (m + 1)
      omega
    · obtain ⟨j, hjm, hj⟩ := ih (by omega) (by omega)
      set x := a.getD (m + 1) 0
      set v := (hatmax (a.take (m + 1))).getD j 0
      by_cases hx : x ≤ v
      · refine ⟨j, by omega, ?_⟩
        have hlen_t : j < (hatmax (a.take (m + 1))).length := by
          rw [hatmax_length, hlen_take]; omega
        have hval : (hatmax (a.take (m + 2))).getD j 0 = v + 1 := by
          rw [htake_eq, hatmax_append_singleton, step_getD_lt _ _ j hlen_t]
          change inc x v = v + 1
          simp [inc, hx]
        change m + 4 ≤ (hatmax (a.take (m + 2))).getD j 0 + blockIndex d (hatmax a) j
        omega
      · refine ⟨m + 1, le_refl _, ?_⟩
        have hval : (hatmax (a.take (m + 2))).getD (m + 1) 0 = x := by
          rw [htake_eq, hatmax_getD_last (a.take (m + 1)) x (m + 1) hlen_take.symm]
        have hmono := blockIndex_mono d (hatmax a) (by omega : j ≤ m + 1)
        change m + 4 ≤ (hatmax (a.take (m + 2))).getD (m + 1) 0 + blockIndex d (hatmax a) (m + 1)
        omega

end OMA.D_ascent_subdiagonal

open OMA.S_d_ascent_subdiagonal OMA.D_ascent_subdiagonal

theorem OMA.solution : type_of% @OMA.S_d_ascent_subdiagonal.main := by
  intro d n w hw
  obtain ⟨a, hal, hainv, rfl⟩ := exists_invSeq_hatmax n w hw
  constructor
  · rintro ⟨a', ha'd, ha'eq⟩
    have ha'inv : IsInvSeq a' := by
      intro i hi
      have h := ha'd i hi
      refine ⟨h.1, ?_⟩
      have hle : ascD d (a'.take i) ≤ i := by
        simp only [ascD]
        calc ((Finset.range (a'.take i).length).filter _).card
            ≤ (Finset.range (a'.take i).length).card := Finset.card_filter_le _ _
          _ = (a'.take i).length := Finset.card_range _
          _ ≤ i := List.length_take_le _ _
      omega
    rw [← ha'eq]
    intro k hk
    rw [hatmax_length a'] at hk ⊢
    have h1 := hatmax_getD_le_add a' k hk
    have h2 := getD_le_of_isDAscentSeq d a' ha'd k hk
    have h3 := blockIndex_add_ascD d a' ha'inv k hk
    omega
  · intro hsub
    refine ⟨a, ?_, rfl⟩
    intro i hi
    refine ⟨(hainv i hi).1, ?_⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨j, hjl, hj⟩ := exists_violator d a hainv i hi hnot (a.length - 1) (by omega) (by omega)
    have htake : a.take (a.length - 1 + 1) = a := by
      rw [show a.length - 1 + 1 = a.length by omega, List.take_length]
    rw [htake] at hj
    have hjlt : j < (hatmax a).length := by rw [hatmax_length a]; omega
    have hsb := hsub j hjlt
    rw [hatmax_length a] at hsb
    omega
