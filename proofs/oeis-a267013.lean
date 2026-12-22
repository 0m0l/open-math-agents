import OMAStatements.S_oeis_a267013
import Mathlib

namespace A267013Proof

open OMA.S_oeis_a267013

/-! ### Part 1: Canonical first-index partition sets `fipSet` and Stirling-2 count -/

def fipSet : ℕ → ℕ → Finset (List ℕ)
  | 0, 0 => {[]}
  | 0, _ + 1 => ∅
  | _ + 1, 0 => ∅
  | n + 1, k + 1 =>
      (fipSet n (k + 1)).biUnion (fun t => t.toFinset.image (fun x => t ++ [x])) ∪
      (fipSet n k).image (fun t => t ++ [n])

lemma fipSet_props {n k : ℕ} {t : List ℕ} (ht : t ∈ fipSet n k) :
    t.length = n ∧ t.toFinset.card = k ∧ ∀ x ∈ t, x < n := by
  induction n generalizing k t with
  | zero =>
    cases k with
    | zero =>
      simp only [fipSet, Finset.mem_singleton] at ht
      subst ht; simp
    | succ k => simp [fipSet] at ht
  | succ n ih =>
    cases k with
    | zero => simp [fipSet] at ht
    | succ k =>
      simp only [fipSet, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image] at ht
      rcases ht with ⟨t0, ht0, x, hx, rfl⟩ | ⟨t0, ht0, rfl⟩
      · obtain ⟨hlen, hcard, hlt⟩ := ih ht0
        have hx' : x ∈ t0 := List.mem_toFinset.mp hx
        have htf : (t0 ++ [x]).toFinset = t0.toFinset := by
          ext y; simp only [List.mem_toFinset, List.mem_append, List.mem_singleton]
          exact ⟨fun h => h.elim id (fun hy => hy ▸ hx'), Or.inl⟩
        refine ⟨by simp [hlen], by rw [htf, hcard], ?_⟩
        intro y hy
        simp only [List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | hy
        · exact Nat.lt_succ_of_lt (hlt y hy)
        · rw [hy]; exact Nat.lt_succ_of_lt (hlt x hx')
      · obtain ⟨hlen, hcard, hlt⟩ := ih ht0
        have hnot : n ∉ t0.toFinset := by
          intro h; exact Nat.lt_irrefl n (hlt n (List.mem_toFinset.mp h))
        have htf : (t0 ++ [n]).toFinset = insert n t0.toFinset := by
          ext y; simp only [List.mem_toFinset, List.mem_append, List.mem_singleton, Finset.mem_insert]
          tauto
        refine ⟨by simp [hlen], by rw [htf, Finset.card_insert_of_notMem hnot, hcard], ?_⟩
        intro y hy
        simp only [List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | hy
        · exact Nat.lt_succ_of_lt (hlt y hy)
        · rw [hy]; exact Nat.lt_succ_self n

lemma fipSet_card_rec (n k : ℕ) :
    (fipSet (n + 1) (k + 1)).card = (k + 1) * (fipSet n (k + 1)).card + (fipSet n k).card := by
  simp only [fipSet]
  have hdisj : Disjoint
      ((fipSet n (k + 1)).biUnion (fun t => t.toFinset.image (fun x => t ++ [x])))
      ((fipSet n k).image (fun t => t ++ [n])) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [Finset.mem_biUnion, Finset.mem_image] at ht1 ht2
    rcases ht1 with ⟨t1, ht1, x, hx, rfl⟩
    rcases ht2 with ⟨t2, _, heq⟩
    have hxlt : x < n := (fipSet_props ht1).2.2 x (List.mem_toFinset.mp hx)
    have hlast := congrArg List.getLast? heq
    simp at hlast
    omega
  rw [Finset.card_union_of_disjoint hdisj]
  have hpair : Set.PairwiseDisjoint (↑(fipSet n (k + 1)) : Set (List ℕ))
      (fun t => t.toFinset.image (fun x => t ++ [x])) := by
    intro t1 _ t2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [Finset.mem_image] at hu1 hu2
    rcases hu1 with ⟨x1, _, rfl⟩
    rcases hu2 with ⟨x2, _, heq⟩
    have := List.append_inj_left' heq (by simp)
    exact hne this.symm
  rw [Finset.card_biUnion hpair]
  have hsum : ∑ t ∈ fipSet n (k + 1), (t.toFinset.image (fun x => t ++ [x])).card =
      (k + 1) * (fipSet n (k + 1)).card := by
    have hconst : ∀ t ∈ fipSet n (k + 1), (t.toFinset.image (fun x => t ++ [x])).card = k + 1 := by
      intro t ht
      rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
      exact (fipSet_props ht).2.1
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  have himg : ((fipSet n k).image (fun t => t ++ [n])).card = (fipSet n k).card :=
    Finset.card_image_of_injective _ (fun a b h => List.append_inj_left' h rfl)
  rw [hsum, himg]

lemma fipSet_card_eq_of_rec (s2 : ℕ → ℕ → ℕ)
    (h00 : s2 0 0 = 1) (h0s : ∀ k, s2 0 (k + 1) = 0) (hs0 : ∀ n, s2 (n + 1) 0 = 0)
    (hrec : ∀ n < 15, ∀ k < 16, s2 (n + 1) (k + 1) = (k + 1) * s2 n (k + 1) + s2 n k) :
    ∀ n ≤ 15, ∀ k ≤ 15, (fipSet n k).card = s2 n k := by
  intro n hn
  induction n with
  | zero =>
    intro k _
    cases k with
    | zero => simp [fipSet, h00]
    | succ k => simp [fipSet, h0s]
  | succ n ih =>
    intro k hk
    cases k with
    | zero => simp [fipSet, hs0]
    | succ k =>
      rw [fipSet_card_rec, ih (by omega) (k + 1) (by omega), ih (by omega) k (by omega),
          hrec n (by omega) k (by omega)]

def USet (n : ℕ) : Finset (List ℕ) :=
  (Finset.Icc 1 10).biUnion (fun k => fipSet n k)

lemma USet_card_of_s2 (n : ℕ) (s2 : ℕ → ℕ → ℕ)
    (hcard : ∀ k ≤ 15, (fipSet n k).card = s2 n k) :
    (USet n).card = ∑ k ∈ Finset.Icc 1 10, s2 n k := by
  unfold USet
  have hpair : Set.PairwiseDisjoint (↑(Finset.Icc 1 10) : Set ℕ) (fun k => fipSet n k) := by
    intro k1 _ k2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    have h1 := (fipSet_props ht1).2.1
    have h2 := (fipSet_props ht2).2.1
    exact hne (h1.symm.trans h2)
  rw [Finset.card_biUnion hpair]
  exact Finset.sum_congr rfl fun k hk => hcard k (by simp only [Finset.mem_Icc] at hk; omega)

lemma idxOf_append_singleton {α : Type*} [DecidableEq α] (l : List α) (a d : α) :
    (l ++ [a]).idxOf d = if d ∈ l then l.idxOf d else if d = a then l.length else l.length + 1 := by
  induction l with
  | nil =>
    simp only [List.nil_append, List.not_mem_nil, ↓reduceIte, List.length_nil]
    by_cases h : d = a
    · subst h; simp
    · simp [h]
  | cons x xs ih =>
    simp only [List.cons_append, List.mem_cons, List.length_cons]
    by_cases hdx : d = x
    · subst hdx; simp
    · rw [List.idxOf_cons_ne _ (Ne.symm hdx), List.idxOf_cons_ne _ (Ne.symm hdx), ih]
      simp only [hdx, false_or]
      split_ifs <;> rfl

lemma idxOf_map_mem_fipSet (ds : List ℕ) :
    ds.map (fun d => ds.idxOf d) ∈ fipSet ds.length ds.toFinset.card := by
  refine List.reverseRecOn ds ?_ ?_
  · simp [fipSet]
  · intro l a ih
    have hmap : (l ++ [a]).map (fun d => (l ++ [a]).idxOf d) =
        l.map (fun d => l.idxOf d) ++ [if a ∈ l then l.idxOf a else l.length] := by
      rw [List.map_append, List.map_singleton]
      congr 1
      · apply List.map_congr_left
        intro d hd
        rw [idxOf_append_singleton, if_pos hd]
      · rw [idxOf_append_singleton]
        by_cases ha : a ∈ l <;> simp [ha]
    rw [hmap, List.length_append, List.length_singleton]
    by_cases ha : a ∈ l
    · have htf : (l ++ [a]).toFinset = l.toFinset := by
        ext y; simp only [List.mem_toFinset, List.mem_append, List.mem_singleton]
        exact ⟨fun h => h.elim id (fun hy => hy ▸ ha), Or.inl⟩
      rw [htf, if_pos ha]
      have hpos : 0 < l.toFinset.card := Finset.card_pos.mpr ⟨a, List.mem_toFinset.mpr ha⟩
      obtain ⟨k, hk⟩ : ∃ k, l.toFinset.card = k + 1 := ⟨l.toFinset.card - 1, by omega⟩
      rw [hk] at ih ⊢
      simp only [fipSet, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]
      left
      refine ⟨l.map (fun d => l.idxOf d), ih, l.idxOf a, ?_, rfl⟩
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, ha, rfl⟩)
    · have htf : (l ++ [a]).toFinset = insert a l.toFinset := by
        ext y; simp only [List.mem_toFinset, List.mem_append, List.mem_singleton, Finset.mem_insert]
        tauto
      rw [htf, Finset.card_insert_of_notMem (by simpa using ha), if_neg ha]
      simp only [fipSet, Finset.mem_union, Finset.mem_image]
      right
      exact ⟨l.map (fun d => l.idxOf d), ih, rfl⟩

/-! ### Part 2: Digits of 15-digit numbers and `Im ⊆ U15` -/

lemma ofDigits_lt_pow10 (l : List ℕ) (hl : ∀ d ∈ l, d < 10) :
    Nat.ofDigits 10 l < 10 ^ l.length := by
  induction l with
  | nil => simp [Nat.ofDigits]
  | cons d tl ih =>
    simp only [Nat.ofDigits, Nat.cast_id, List.length_cons, pow_succ']
    have hd : d < 10 := hl d (List.mem_cons_self ..)
    have htl := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    omega

lemma pow10_le_ofDigits (l : List ℕ) (hne : l ≠ []) (hlast : l.getLast hne ≠ 0) :
    10 ^ (l.length - 1) ≤ Nat.ofDigits 10 l := by
  induction l with
  | nil => exact absurd rfl hne
  | cons d tl ih =>
    cases tl with
    | nil =>
      simp only [List.length_singleton, Nat.sub_self, pow_zero, Nat.ofDigits, Nat.cast_id, mul_zero, add_zero]
      simp at hlast
      omega
    | cons d2 tl2 =>
      have hne' : d2 :: tl2 ≠ [] := List.cons_ne_nil d2 tl2
      have hlast' : (d2 :: tl2).getLast hne' ≠ 0 := by simpa [List.getLast_cons hne'] using hlast
      have hsub := ih hne' hlast'
      simp only [Nat.ofDigits, Nat.cast_id, List.length_cons, Nat.add_sub_cancel] at hsub ⊢
      rw [show (tl2.length + 1) = tl2.length + 1 from rfl, pow_succ']
      omega

lemma digits10_len_15 {q : ℕ} (hlo : 10 ^ 14 ≤ q) (hhi : q < 10 ^ 15) :
    (Nat.digits 10 q).length = 15 := by
  have hne : Nat.digits 10 q ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  have hlt := ofDigits_lt_pow10 (Nat.digits 10 q) (fun d hd => Nat.digits_lt_base (by norm_num) hd)
  rw [Nat.ofDigits_digits] at hlt
  have hge := pow10_le_ofDigits (Nat.digits 10 q) hne (Nat.getLast_digit_ne_zero 10 (by omega))
  rw [Nat.ofDigits_digits] at hge
  have h1 : 14 < (Nat.digits 10 q).length := by
    by_contra h
    have hle : 10 ^ (Nat.digits 10 q).length ≤ 10 ^ 14 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h2 : (Nat.digits 10 q).length - 1 < 15 := by
    by_contra h
    have hge2 : 10 ^ 15 ≤ 10 ^ ((Nat.digits 10 q).length - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  omega

lemma digitalType_mem_USet {n q : ℕ} (hn : n = 15) (hq : q ∈ Finset.Ico (10 ^ 14) (10 ^ 15)) :
    digitalType q ∈ USet n := by
  simp only [Finset.mem_Ico] at hq
  have hlen : (Nat.digits 10 q).reverse.length = n := by
    rw [List.length_reverse, hn]; exact digits10_len_15 hq.1 hq.2
  have hsub : (Nat.digits 10 q).reverse.toFinset ⊆ Finset.range 10 := by
    intro d hd
    simp only [List.mem_toFinset, List.mem_reverse, Finset.mem_range] at hd ⊢
    exact Nat.digits_lt_base (by norm_num) hd
  have hle10 : (Nat.digits 10 q).reverse.toFinset.card ≤ 10 := by
    calc (Nat.digits 10 q).reverse.toFinset.card ≤ (Finset.range 10).card := Finset.card_le_card hsub
      _ = 10 := Finset.card_range 10
  have hpos : 1 ≤ (Nat.digits 10 q).reverse.toFinset.card := by
    have hne : (Nat.digits 10 q).reverse ≠ [] := by intro h; simp [h] at hlen; omega
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hne
    exact Finset.card_pos.mpr ⟨d, List.mem_toFinset.mpr hd⟩
  unfold USet
  rw [Finset.mem_biUnion]
  refine ⟨(Nat.digits 10 q).reverse.toFinset.card, Finset.mem_Icc.mpr ⟨hpos, hle10⟩, ?_⟩
  have hmem := idxOf_map_mem_fipSet (Nat.digits 10 q).reverse
  rw [hlen] at hmem
  exact hmem

/-! ### Part 3: `fipMod3` and `D3` (`D3.card = 3068521`, `D3 ⊆ U15`, `Disjoint Im D3`) -/

def cntMod3 (t : List ℕ) (r : ℕ) : ℕ :=
  (t.toFinset.filter (fun x => t.count x % 3 = r)).card

def fipMod3 (n a0 a1 a2 : ℕ) : Finset (List ℕ) :=
  (fipSet n (a0 + a1 + a2)).filter fun t =>
    cntMod3 t 0 = a0 ∧ cntMod3 t 1 = a1 ∧ cntMod3 t 2 = a2

lemma cntMod3_append_fresh {t : List ℕ} {n : ℕ} (hn : n ∉ t) :
    cntMod3 (t ++ [n]) 0 = cntMod3 t 0 ∧
    cntMod3 (t ++ [n]) 1 = cntMod3 t 1 + 1 ∧
    cntMod3 (t ++ [n]) 2 = cntMod3 t 2 := by
  have hcnt : ∀ y, (t ++ [n]).count y = if y = n then 1 else t.count y := by
    intro y
    rw [List.count_append, List.count_cons, List.count_nil]
    by_cases hy : y = n
    · subst hy; simp [List.count_eq_zero.mpr hn]
    · simp [hy, Ne.symm hy]
  have htf : (t ++ [n]).toFinset = insert n t.toFinset := by
    ext y; simp only [List.mem_toFinset, List.mem_append, List.mem_singleton, Finset.mem_insert]
    tauto
  have hnot : n ∉ t.toFinset := by simpa using hn
  refine ⟨?_, ?_, ?_⟩
  · unfold cntMod3; rw [htf]
    congr 1; ext y
    simp only [Finset.mem_filter, Finset.mem_insert, hcnt]
    constructor
    · rintro ⟨rfl | hy, h⟩
      · simp at h
      · have hne : y ≠ n := fun he => hnot (he ▸ hy)
        simp [hne] at h; exact ⟨hy, h⟩
    · rintro ⟨hy, h⟩
      have hne : y ≠ n := fun he => hnot (he ▸ hy)
      exact ⟨Or.inr hy, by simp [hne, h]⟩
  · unfold cntMod3; rw [htf]
    have hfilt : (insert n t.toFinset).filter (fun x => (t ++ [n]).count x % 3 = 1) =
        insert n (t.toFinset.filter (fun x => t.count x % 3 = 1)) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_insert, hcnt]
      constructor
      · rintro ⟨rfl | hy, h⟩
        · exact Or.inl rfl
        · have hne : y ≠ n := fun he => hnot (he ▸ hy)
          simp [hne] at h; exact Or.inr ⟨hy, h⟩
      · rintro (rfl | ⟨hy, h⟩)
        · exact ⟨Or.inl rfl, by simp⟩
        · have hne : y ≠ n := fun he => hnot (he ▸ hy)
          exact ⟨Or.inr hy, by simp [hne, h]⟩
    rw [hfilt, Finset.card_insert_of_notMem (fun h => hnot (Finset.mem_filter.mp h).1)]
  · unfold cntMod3; rw [htf]
    congr 1; ext y
    simp only [Finset.mem_filter, Finset.mem_insert, hcnt]
    constructor
    · rintro ⟨rfl | hy, h⟩
      · simp at h
      · have hne : y ≠ n := fun he => hnot (he ▸ hy)
        simp [hne] at h; exact ⟨hy, h⟩
    · rintro ⟨hy, h⟩
      have hne : y ≠ n := fun he => hnot (he ▸ hy)
      exact ⟨Or.inr hy, by simp [hne, h]⟩

lemma cntMod3_append_mem {t : List ℕ} {x : ℕ} (hx : x ∈ t) :
    (t.count x % 3 = 0 →
      1 ≤ cntMod3 t 0 ∧
      cntMod3 (t ++ [x]) 0 = cntMod3 t 0 - 1 ∧
      cntMod3 (t ++ [x]) 1 = cntMod3 t 1 + 1 ∧
      cntMod3 (t ++ [x]) 2 = cntMod3 t 2) ∧
    (t.count x % 3 = 1 →
      1 ≤ cntMod3 t 1 ∧
      cntMod3 (t ++ [x]) 0 = cntMod3 t 0 ∧
      cntMod3 (t ++ [x]) 1 = cntMod3 t 1 - 1 ∧
      cntMod3 (t ++ [x]) 2 = cntMod3 t 2 + 1) ∧
    (t.count x % 3 = 2 →
      1 ≤ cntMod3 t 2 ∧
      cntMod3 (t ++ [x]) 0 = cntMod3 t 0 + 1 ∧
      cntMod3 (t ++ [x]) 1 = cntMod3 t 1 ∧
      cntMod3 (t ++ [x]) 2 = cntMod3 t 2 - 1) := by
  have hx' : x ∈ t.toFinset := List.mem_toFinset.mpr hx
  have htf : (t ++ [x]).toFinset = t.toFinset := by
    ext y; simp only [List.mem_toFinset, List.mem_append, List.mem_singleton]
    exact ⟨fun h => h.elim id (fun hy => hy ▸ hx), Or.inl⟩
  have hcnt : ∀ y, (t ++ [x]).count y = if y = x then t.count x + 1 else t.count y := by
    intro y; rw [List.count_append, List.count_cons, List.count_nil]
    by_cases hy : y = x
    · subst hy; simp
    · simp [hy, Ne.symm hy]
  have hdrop : ∀ r, t.count x % 3 = r →
      cntMod3 (t ++ [x]) r = cntMod3 t r - 1 ∧ 1 ≤ cntMod3 t r := by
    intro r hr
    have hmem : x ∈ t.toFinset.filter (fun y => t.count y % 3 = r) := Finset.mem_filter.mpr ⟨hx', hr⟩
    have heq : (t ++ [x]).toFinset.filter (fun y => (t ++ [x]).count y % 3 = r) =
        (t.toFinset.filter (fun y => t.count y % 3 = r)).erase x := by
      rw [htf]; ext y; simp only [Finset.mem_filter, Finset.mem_erase, hcnt]
      by_cases hy : y = x
      · subst hy; simp only [↓reduceIte, ne_eq, not_true_eq_false, false_and, iff_false]; omega
      · simp [hy]
    refine ⟨?_, Finset.card_pos.mpr ⟨x, hmem⟩⟩
    unfold cntMod3; rw [heq, Finset.card_erase_of_mem hmem]
  have hgain : ∀ r, (t.count x + 1) % 3 = r →
      cntMod3 (t ++ [x]) r = cntMod3 t r + 1 := by
    intro r hr
    have hnot : x ∉ t.toFinset.filter (fun y => t.count y % 3 = r) := by
      simp only [Finset.mem_filter, not_and]; intro _; omega
    have heq : (t ++ [x]).toFinset.filter (fun y => (t ++ [x]).count y % 3 = r) =
        insert x (t.toFinset.filter (fun y => t.count y % 3 = r)) := by
      rw [htf]; ext y; simp only [Finset.mem_filter, Finset.mem_insert, hcnt]
      by_cases hy : y = x
      · subst hy; simp [hx', hr]
      · simp [hy]
    unfold cntMod3; rw [heq, Finset.card_insert_of_notMem hnot]
  have hsame : ∀ r, t.count x % 3 ≠ r → (t.count x + 1) % 3 ≠ r →
      cntMod3 (t ++ [x]) r = cntMod3 t r := by
    intro r hr1 hr2
    unfold cntMod3; rw [htf]; congr 1; ext y; simp only [Finset.mem_filter, hcnt]
    by_cases hy : y = x
    · subst hy; simp [hr1, hr2]
    · simp [hy]
  refine ⟨fun h0 => ?_, fun h1 => ?_, fun h2 => ?_⟩
  · have d := hdrop 0 h0
    exact ⟨d.2, d.1, hgain 1 (by omega), hsame 2 (by omega) (by omega)⟩
  · have d := hdrop 1 h1
    exact ⟨d.2, hsame 0 (by omega) (by omega), d.1, hgain 2 (by omega)⟩
  · have d := hdrop 2 h2
    exact ⟨d.2, hgain 0 (by omega), hsame 1 (by omega) (by omega), d.1⟩

lemma fipMod3_card_rec (n a0 a1 a2 : ℕ) :
    (fipMod3 (n + 1) a0 a1 a2).card =
      (if 1 ≤ a1 then (fipMod3 n a0 (a1 - 1) a2).card else 0) +
      (if 1 ≤ a1 then (a0 + 1) * (fipMod3 n (a0 + 1) (a1 - 1) a2).card else 0) +
      (if 1 ≤ a2 then (a1 + 1) * (fipMod3 n a0 (a1 + 1) (a2 - 1)).card else 0) +
      (if 1 ≤ a0 then (a2 + 1) * (fipMod3 n (a0 - 1) a1 (a2 + 1)).card else 0) := by
  let S1 : Finset (List ℕ) :=
    if 1 ≤ a1 then (fipMod3 n a0 (a1 - 1) a2).image (fun t => t ++ [n]) else ∅
  let S2 : Finset (List ℕ) :=
    if 1 ≤ a1 then (fipMod3 n (a0 + 1) (a1 - 1) a2).biUnion
      (fun t => (t.toFinset.filter (fun x => t.count x % 3 = 0)).image (fun x => t ++ [x])) else ∅
  let S3 : Finset (List ℕ) :=
    if 1 ≤ a2 then (fipMod3 n a0 (a1 + 1) (a2 - 1)).biUnion
      (fun t => (t.toFinset.filter (fun x => t.count x % 3 = 1)).image (fun x => t ++ [x])) else ∅
  let S4 : Finset (List ℕ) :=
    if 1 ≤ a0 then (fipMod3 n (a0 - 1) a1 (a2 + 1)).biUnion
      (fun t => (t.toFinset.filter (fun x => t.count x % 3 = 2)).image (fun x => t ++ [x])) else ∅
  have hS1_spec : ∀ u, u ∈ S1 ↔ ∃ t ∈ fipMod3 n a0 (a1 - 1) a2, 1 ≤ a1 ∧ u = t ++ [n] := by
    intro u; dsimp only [S1]; split_ifs with h
    · simp only [Finset.mem_image]; exact ⟨fun ⟨t, ht, hu⟩ => ⟨t, ht, h, hu.symm⟩, fun ⟨t, ht, _, hu⟩ => ⟨t, ht, hu.symm⟩⟩
    · simp [h]
  have hS2_spec : ∀ u, u ∈ S2 ↔
      ∃ t ∈ fipMod3 n (a0 + 1) (a1 - 1) a2, ∃ x ∈ t, 1 ≤ a1 ∧ t.count x % 3 = 0 ∧ u = t ++ [x] := by
    intro u; dsimp only [S2]; split_ifs with h
    · simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
      exact ⟨fun ⟨t, ht, x, ⟨hx, hr⟩, hu⟩ => ⟨t, ht, x, hx, h, hr, hu.symm⟩,
             fun ⟨t, ht, x, hx, _, hr, hu⟩ => ⟨t, ht, x, ⟨hx, hr⟩, hu.symm⟩⟩
    · simp [h]
  have hS3_spec : ∀ u, u ∈ S3 ↔
      ∃ t ∈ fipMod3 n a0 (a1 + 1) (a2 - 1), ∃ x ∈ t, 1 ≤ a2 ∧ t.count x % 3 = 1 ∧ u = t ++ [x] := by
    intro u; dsimp only [S3]; split_ifs with h
    · simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
      exact ⟨fun ⟨t, ht, x, ⟨hx, hr⟩, hu⟩ => ⟨t, ht, x, hx, h, hr, hu.symm⟩,
             fun ⟨t, ht, x, hx, _, hr, hu⟩ => ⟨t, ht, x, ⟨hx, hr⟩, hu.symm⟩⟩
    · simp [h]
  have hS4_spec : ∀ u, u ∈ S4 ↔
      ∃ t ∈ fipMod3 n (a0 - 1) a1 (a2 + 1), ∃ x ∈ t, 1 ≤ a0 ∧ t.count x % 3 = 2 ∧ u = t ++ [x] := by
    intro u; dsimp only [S4]; split_ifs with h
    · simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
      exact ⟨fun ⟨t, ht, x, ⟨hx, hr⟩, hu⟩ => ⟨t, ht, x, hx, h, hr, hu.symm⟩,
             fun ⟨t, ht, x, hx, _, hr, hu⟩ => ⟨t, ht, x, ⟨hx, hr⟩, hu.symm⟩⟩
    · simp [h]
  have hunion : fipMod3 (n + 1) a0 a1 a2 = S1 ∪ S2 ∪ S3 ∪ S4 := by
    ext u
    simp only [Finset.mem_union, hS1_spec, hS2_spec, hS3_spec, hS4_spec]
    constructor
    · intro hu
      rw [fipMod3, Finset.mem_filter] at hu
      rcases hu with ⟨huf, h0, h1, h2⟩
      cases htot : a0 + a1 + a2 with
      | zero => simp [htot, fipSet] at huf
      | succ k =>
        simp only [htot, fipSet, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image] at huf
        rcases huf with ⟨t, ht, x, hx, rfl⟩ | ⟨t, ht, rfl⟩
        · have hx' : x ∈ t := List.mem_toFinset.mp hx
          have hcm := cntMod3_append_mem hx'
          have hmod3 : t.count x % 3 = 0 ∨ t.count x % 3 = 1 ∨ t.count x % 3 = 2 := by omega
          rcases hmod3 with hr | hr | hr
          · obtain ⟨hc0, e0, e1, e2⟩ := hcm.1 hr
            have ha1 : 1 ≤ a1 := by omega
            have hsum : (a0 + 1) + (a1 - 1) + a2 = k + 1 := by omega
            left; left; right
            refine ⟨t, Finset.mem_filter.mpr ⟨hsum ▸ ht, by omega, by omega, by omega⟩, x, hx', ha1, hr, rfl⟩
          · obtain ⟨hc1, e0, e1, e2⟩ := hcm.2.1 hr
            have ha2 : 1 ≤ a2 := by omega
            have hsum : a0 + (a1 + 1) + (a2 - 1) = k + 1 := by omega
            left; right
            refine ⟨t, Finset.mem_filter.mpr ⟨hsum ▸ ht, by omega, by omega, by omega⟩, x, hx', ha2, hr, rfl⟩
          · obtain ⟨hc2, e0, e1, e2⟩ := hcm.2.2 hr
            have ha0 : 1 ≤ a0 := by omega
            have hsum : (a0 - 1) + a1 + (a2 + 1) = k + 1 := by omega
            right
            refine ⟨t, Finset.mem_filter.mpr ⟨hsum ▸ ht, by omega, by omega, by omega⟩, x, hx', ha0, hr, rfl⟩
        · have hnot : n ∉ t := fun h => Nat.lt_irrefl n ((fipSet_props ht).2.2 n h)
          obtain ⟨e0, e1, e2⟩ := cntMod3_append_fresh hnot
          have ha1 : 1 ≤ a1 := by omega
          have hsum : a0 + (a1 - 1) + a2 = k := by omega
          left; left; left
          refine ⟨t, Finset.mem_filter.mpr ⟨hsum ▸ ht, by omega, by omega, by omega⟩, ha1, rfl⟩
    · intro hu
      rw [fipMod3, Finset.mem_filter]
      rcases hu with ((⟨t, ht, ha1, rfl⟩ | ⟨t, ht, x, hx, ha1, hr, rfl⟩) | ⟨t, ht, x, hx, ha2, hr, rfl⟩) | ⟨t, ht, x, hx, ha0, hr, rfl⟩
      · rw [fipMod3, Finset.mem_filter] at ht
        have hnot : n ∉ t := fun h => Nat.lt_irrefl n ((fipSet_props ht.1).2.2 n h)
        obtain ⟨e0, e1, e2⟩ := cntMod3_append_fresh hnot
        have hsum : a0 + a1 + a2 = (a0 + (a1 - 1) + a2) + 1 := by omega
        refine ⟨?_, by omega, by omega, by omega⟩
        rw [hsum, fipSet, Finset.mem_union, Finset.mem_image]
        exact Or.inr ⟨t, ht.1, rfl⟩
      · rw [fipMod3, Finset.mem_filter] at ht
        obtain ⟨_, e0, e1, e2⟩ := (cntMod3_append_mem hx).1 hr
        have hsum : a0 + a1 + a2 = (a0 + (a1 - 1) + a2) + 1 := by omega
        have hsum2 : (a0 + 1) + (a1 - 1) + a2 = (a0 + (a1 - 1) + a2) + 1 := by omega
        refine ⟨?_, by omega, by omega, by omega⟩
        rw [hsum, fipSet, Finset.mem_union, Finset.mem_biUnion]
        left
        refine ⟨t, hsum2 ▸ ht.1, Finset.mem_image.mpr ⟨x, List.mem_toFinset.mpr hx, rfl⟩⟩
      · rw [fipMod3, Finset.mem_filter] at ht
        obtain ⟨_, e0, e1, e2⟩ := (cntMod3_append_mem hx).2.1 hr
        have hsum : a0 + a1 + a2 = (a0 + a1 + (a2 - 1)) + 1 := by omega
        have hsum2 : a0 + (a1 + 1) + (a2 - 1) = (a0 + a1 + (a2 - 1)) + 1 := by omega
        refine ⟨?_, by omega, by omega, by omega⟩
        rw [hsum, fipSet, Finset.mem_union, Finset.mem_biUnion]
        left
        refine ⟨t, hsum2 ▸ ht.1, Finset.mem_image.mpr ⟨x, List.mem_toFinset.mpr hx, rfl⟩⟩
      · rw [fipMod3, Finset.mem_filter] at ht
        obtain ⟨_, e0, e1, e2⟩ := (cntMod3_append_mem hx).2.2 hr
        have hsum : a0 + a1 + a2 = ((a0 - 1) + a1 + a2) + 1 := by omega
        have hsum2 : (a0 - 1) + a1 + (a2 + 1) = ((a0 - 1) + a1 + a2) + 1 := by omega
        refine ⟨?_, by omega, by omega, by omega⟩
        rw [hsum, fipSet, Finset.mem_union, Finset.mem_biUnion]
        left
        refine ⟨t, hsum2 ▸ ht.1, Finset.mem_image.mpr ⟨x, List.mem_toFinset.mpr hx, rfl⟩⟩
  have hlast_S1 : ∀ u ∈ S1, u.getLast? = some n := by
    intro u hu; rcases (hS1_spec u).mp hu with ⟨t, _, _, rfl⟩; simp
  have hlast_S2 : ∀ u ∈ S2, ∃ x < n, u.getLast? = some x ∧ u.count x % 3 = 1 := by
    intro u hu; rcases (hS2_spec u).mp hu with ⟨t, ht, x, hx, _, hr, rfl⟩
    refine ⟨x, (fipSet_props (Finset.mem_filter.mp ht).1).2.2 x hx, by simp, ?_⟩
    rw [List.count_append, List.count_singleton]; simp; omega
  have hlast_S3 : ∀ u ∈ S3, ∃ x < n, u.getLast? = some x ∧ u.count x % 3 = 2 := by
    intro u hu; rcases (hS3_spec u).mp hu with ⟨t, ht, x, hx, _, hr, rfl⟩
    refine ⟨x, (fipSet_props (Finset.mem_filter.mp ht).1).2.2 x hx, by simp, ?_⟩
    rw [List.count_append, List.count_singleton]; simp; omega
  have hlast_S4 : ∀ u ∈ S4, ∃ x < n, u.getLast? = some x ∧ u.count x % 3 = 0 := by
    intro u hu; rcases (hS4_spec u).mp hu with ⟨t, ht, x, hx, _, hr, rfl⟩
    refine ⟨x, (fipSet_props (Finset.mem_filter.mp ht).1).2.2 x hx, by simp, ?_⟩
    rw [List.count_append, List.count_singleton]; simp; omega
  have hd12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun u h1 h2 => by
    obtain ⟨x, hx, hl, _⟩ := hlast_S2 u h2
    have := (hlast_S1 u h1).symm.trans hl; simp at this; omega
  have hd12_3 : Disjoint (S1 ∪ S2) S3 := Finset.disjoint_left.mpr fun u h12 h3 => by
    obtain ⟨x3, hx3, hl3, hc3⟩ := hlast_S3 u h3
    rcases Finset.mem_union.mp h12 with h1 | h2
    · have := (hlast_S1 u h1).symm.trans hl3; simp at this; omega
    · obtain ⟨x2, _, hl2, hc2⟩ := hlast_S2 u h2
      have hxeq : x2 = x3 := by have := hl2.symm.trans hl3; simpa using this
      subst hxeq; omega
  have hd123_4 : Disjoint (S1 ∪ S2 ∪ S3) S4 := Finset.disjoint_left.mpr fun u h123 h4 => by
    obtain ⟨x4, hx4, hl4, hc4⟩ := hlast_S4 u h4
    rcases Finset.mem_union.mp h123 with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · have := (hlast_S1 u h1).symm.trans hl4; simp at this; omega
      · obtain ⟨x2, _, hl2, hc2⟩ := hlast_S2 u h2
        have hxeq : x2 = x4 := by have := hl2.symm.trans hl4; simpa using this
        subst hxeq; omega
    · obtain ⟨x3, _, hl3, hc3⟩ := hlast_S3 u h3
      have hxeq : x3 = x4 := by have := hl3.symm.trans hl4; simpa using this
      subst hxeq; omega
  have hbiCard : ∀ (A : Finset (List ℕ)) (r c : ℕ),
      (∀ t ∈ A, cntMod3 t r = c) →
      (A.biUnion (fun t => (t.toFinset.filter (fun x => t.count x % 3 = r)).image (fun x => t ++ [x]))).card =
      c * A.card := by
    intro A r c hc
    have hpd : Set.PairwiseDisjoint (↑A : Set (List ℕ))
        (fun t => (t.toFinset.filter (fun x => t.count x % 3 = r)).image (fun x => t ++ [x])) := by
      intro t1 _ t2 _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [Finset.mem_image] at hu1 hu2
      rcases hu1 with ⟨x1, _, rfl⟩; rcases hu2 with ⟨x2, _, heq⟩
      exact hne (List.append_inj_left' heq (by simp)).symm
    rw [Finset.card_biUnion hpd]
    have hconst : ∀ t ∈ A, ((t.toFinset.filter (fun x => t.count x % 3 = r)).image (fun x => t ++ [x])).card = c := by
      intro t ht
      rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
      exact hc t ht
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hunion, Finset.card_union_of_disjoint hd123_4, Finset.card_union_of_disjoint hd12_3,
      Finset.card_union_of_disjoint hd12]
  have hc1 : S1.card = if 1 ≤ a1 then (fipMod3 n a0 (a1 - 1) a2).card else 0 := by
    dsimp only [S1]; split_ifs with h
    · exact Finset.card_image_of_injective _ (fun a b hab => List.append_inj_left' hab rfl)
    · rfl
  have hc2 : S2.card = if 1 ≤ a1 then (a0 + 1) * (fipMod3 n (a0 + 1) (a1 - 1) a2).card else 0 := by
    dsimp only [S2]; split_ifs with h
    · exact hbiCard _ 0 (a0 + 1) fun t ht => (Finset.mem_filter.mp ht).2.1
    · rfl
  have hc3 : S3.card = if 1 ≤ a2 then (a1 + 1) * (fipMod3 n a0 (a1 + 1) (a2 - 1)).card else 0 := by
    dsimp only [S3]; split_ifs with h
    · exact hbiCard _ 1 (a1 + 1) fun t ht => (Finset.mem_filter.mp ht).2.2.1
    · rfl
  have hc4 : S4.card = if 1 ≤ a0 then (a2 + 1) * (fipMod3 n (a0 - 1) a1 (a2 + 1)).card else 0 := by
    dsimp only [S4]; split_ifs with h
    · exact hbiCard _ 2 (a2 + 1) fun t ht => (Finset.mem_filter.mp ht).2.2.2
    · rfl
  rw [hc1, hc2, hc3, hc4]

lemma fipMod3_card_eq_of_rec (m3 : ℕ → ℕ → ℕ → ℕ → ℕ)
    (h00 : m3 0 0 0 0 = 1)
    (h0ne : ∀ a0 a1 a2, a0 + a1 + a2 ≤ 5 → ¬(a0 = 0 ∧ a1 = 0 ∧ a2 = 0) → m3 0 a0 a1 a2 = 0)
    (hrec : ∀ n < 15, ∀ a0 a1 a2, a0 + a1 + a2 ≤ 5 →
      m3 (n + 1) a0 a1 a2 =
        (if 1 ≤ a1 then m3 n a0 (a1 - 1) a2 else 0) +
        (if 1 ≤ a1 then (a0 + 1) * m3 n (a0 + 1) (a1 - 1) a2 else 0) +
        (if 1 ≤ a2 then (a1 + 1) * m3 n a0 (a1 + 1) (a2 - 1) else 0) +
        (if 1 ≤ a0 then (a2 + 1) * m3 n (a0 - 1) a1 (a2 + 1) else 0)) :
    ∀ n ≤ 15, ∀ a0 a1 a2, a0 + a1 + a2 ≤ 5 → (fipMod3 n a0 a1 a2).card = m3 n a0 a1 a2 := by
  intro n hn
  induction n with
  | zero =>
    intro a0 a1 a2 hsum
    by_cases hz : a0 = 0 ∧ a1 = 0 ∧ a2 = 0
    · rcases hz with ⟨rfl, rfl, rfl⟩
      rw [h00]; decide
    · rw [h0ne a0 a1 a2 hsum hz]
      have hpos : a0 + a1 + a2 ≠ 0 := by omega
      cases hs : a0 + a1 + a2 with
      | zero => exact absurd hs hpos
      | succ k => simp [fipMod3, hs, fipSet]
  | succ n ih =>
    intro a0 a1 a2 hsum
    rw [fipMod3_card_rec, hrec n (by omega) a0 a1 a2 hsum]
    have e1 : (if 1 ≤ a1 then (fipMod3 n a0 (a1 - 1) a2).card else 0) =
        (if 1 ≤ a1 then m3 n a0 (a1 - 1) a2 else 0) := by
      split_ifs with h; exact ih (by omega) a0 (a1 - 1) a2 (by omega); rfl
    have e2 : (if 1 ≤ a1 then (a0 + 1) * (fipMod3 n (a0 + 1) (a1 - 1) a2).card else 0) =
        (if 1 ≤ a1 then (a0 + 1) * m3 n (a0 + 1) (a1 - 1) a2 else 0) := by
      split_ifs with h; rw [ih (by omega) (a0 + 1) (a1 - 1) a2 (by omega)]; rfl
    have e3 : (if 1 ≤ a2 then (a1 + 1) * (fipMod3 n a0 (a1 + 1) (a2 - 1)).card else 0) =
        (if 1 ≤ a2 then (a1 + 1) * m3 n a0 (a1 + 1) (a2 - 1) else 0) := by
      split_ifs with h; rw [ih (by omega) a0 (a1 + 1) (a2 - 1) (by omega)]; rfl
    have e4 : (if 1 ≤ a0 then (a2 + 1) * (fipMod3 n (a0 - 1) a1 (a2 + 1)).card else 0) =
        (if 1 ≤ a0 then (a2 + 1) * m3 n (a0 - 1) a1 (a2 + 1) else 0) := by
      split_ifs with h; rw [ih (by omega) (a0 - 1) a1 (a2 + 1) (by omega)]; rfl
    rw [e1, e2, e3, e4]

def D3Set (n : ℕ) : Finset (List ℕ) :=
  (Finset.Icc 1 5).biUnion (fun a0 => fipMod3 n a0 0 0)

lemma D3Set_sub_USet (n : ℕ) : D3Set n ⊆ USet n := by
  intro t ht
  simp only [D3Set, Finset.mem_biUnion, Finset.mem_Icc] at ht
  rcases ht with ⟨a0, ⟨h1, h5⟩, htm⟩
  rw [USet, Finset.mem_biUnion]
  refine ⟨a0, Finset.mem_Icc.mpr ⟨h1, by omega⟩, ?_⟩
  have := (Finset.mem_filter.mp htm).1
  simpa using this

lemma D3Set_card_of_m3 (n : ℕ) (m3 : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hcard : ∀ a0 ≤ 5, (fipMod3 n a0 0 0).card = m3 n a0 0 0) :
    (D3Set n).card = ∑ a0 ∈ Finset.Icc 1 5, m3 n a0 0 0 := by
  unfold D3Set
  have hpair : Set.PairwiseDisjoint (↑(Finset.Icc 1 5) : Set ℕ) (fun a0 => fipMod3 n a0 0 0) := by
    intro a _ b _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro t ht1 ht2
    have h1 := (fipSet_props (Finset.mem_filter.mp ht1).1).2.1
    have h2 := (fipSet_props (Finset.mem_filter.mp ht2).1).2.1
    omega
  rw [Finset.card_biUnion hpair]
  exact Finset.sum_congr rfl fun a0 ha => hcard a0 (by simp only [Finset.mem_Icc] at ha; omega)

lemma D3Set_all_count_div3 {n : ℕ} {t : List ℕ} (ht : t ∈ D3Set n) : ∀ x ∈ t, 3 ∣ t.count x := by
  simp only [D3Set, Finset.mem_biUnion] at ht
  rcases ht with ⟨a0, _, htm⟩
  obtain ⟨_, _, h1, h2⟩ := Finset.mem_filter.mp htm
  intro x hx
  have hx' : x ∈ t.toFinset := List.mem_toFinset.mpr hx
  have hne1 : t.count x % 3 ≠ 1 := fun heq => by
    have hpos : 0 < cntMod3 t 1 := Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx', heq⟩⟩
    omega
  have hne2 : t.count x % 3 ≠ 2 := fun heq => by
    have hpos : 0 < cntMod3 t 2 := Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx', heq⟩⟩
    omega
  omega

/-! ### Part 4: Digit-sum & place-value bridges -/

lemma ofDigits_mod_three (l : List ℕ) : Nat.ofDigits 10 l % 3 = l.sum % 3 := by
  induction l with
  | nil => simp [Nat.ofDigits]
  | cons d tl ih =>
    simp only [Nat.ofDigits, Nat.cast_id, List.sum_cons]
    omega

lemma list_sum_eq_sum_count_mul (l : List ℕ) :
    l.sum = ∑ d ∈ l.toFinset, l.count d * d := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.sum_cons, ih]
    by_cases ha : a ∈ tl
    · have htf : (a :: tl).toFinset = tl.toFinset := by
        ext x; simp only [List.mem_toFinset, List.mem_cons]
        exact ⟨fun h => h.elim (fun he => he ▸ ha) id, Or.inr⟩
      rw [htf]
      have ha' : a ∈ tl.toFinset := List.mem_toFinset.mpr ha
      rw [← Finset.add_sum_erase _ (fun d => (a :: tl).count d * d) ha',
          ← Finset.add_sum_erase _ (fun d => tl.count d * d) ha']
      have hrest : ∑ d ∈ tl.toFinset.erase a, (a :: tl).count d * d =
          ∑ d ∈ tl.toFinset.erase a, tl.count d * d := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hne : d ≠ a := (Finset.mem_erase.mp hd).1
        rw [List.count_cons_of_ne (Ne.symm hne)]
      rw [hrest, List.count_cons_self]
      ring
    · have hnot : a ∉ tl.toFinset := by simpa using ha
      have htf : (a :: tl).toFinset = insert a tl.toFinset := by simp
      rw [htf, Finset.sum_insert hnot, List.count_cons_self, List.count_eq_zero.mpr ha]
      have hrest : ∑ d ∈ tl.toFinset, (a :: tl).count d * d = ∑ d ∈ tl.toFinset, tl.count d * d := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hne : d ≠ a := fun he => hnot (he ▸ hd)
        rw [List.count_cons_of_ne (Ne.symm hne)]
      rw [hrest]; ring

lemma idxOf_inj_on_mem {l : List ℕ} {a b : ℕ} (ha : a ∈ l) (hb : b ∈ l)
    (heq : l.idxOf a = l.idxOf b) : a = b := by
  have ha' : l.idxOf a < l.length := List.idxOf_lt_length_of_mem ha
  have hb' : l.idxOf b < l.length := List.idxOf_lt_length_of_mem hb
  have h1 : l[l.idxOf a]'ha' = a := List.getElem_idxOf ha'
  have h2 : l[l.idxOf b]'hb' = b := List.getElem_idxOf hb'
  rw [← h1, ← h2]
  congr 1

lemma count_map_idxOf (l : List ℕ) {a : ℕ} (ha : a ∈ l) :
    (l.map (fun x => l.idxOf x)).count (l.idxOf a) = l.count a := by
  have hgen : ∀ (m : List ℕ), (∀ x ∈ m, x ∈ l) →
      (m.map (fun x => l.idxOf x)).count (l.idxOf a) = m.count a := by
    intro m hm
    induction m with
    | nil => simp
    | cons y ys ih =>
      simp only [List.map_cons, List.count_cons]
      have hy : y ∈ l := hm y (List.mem_cons_self ..)
      have hys := ih (fun x hx => hm x (List.mem_cons_of_mem _ hx))
      rw [hys]
      by_cases hya : y = a
      · subst hya; simp
      · have hne : l.idxOf y ≠ l.idxOf a := fun h => hya (idxOf_inj_on_mem hy ha h)
        simp [beq_false_of_ne hya, beq_false_of_ne hne]
  exact hgen l (fun _ h => h)

lemma not_prime_of_mem_D3Set {n q : ℕ} (hq : q ∈ Finset.Ico (10 ^ 14) (10 ^ 15))
    (hD3 : digitalType q ∈ D3Set n) : ¬ Nat.Prime q := by
  simp only [Finset.mem_Ico] at hq
  have hdiv : ∀ d ∈ (Nat.digits 10 q).reverse, 3 ∣ (Nat.digits 10 q).reverse.count d := by
    intro d hd
    have h1 := D3Set_all_count_div3 hD3 ((Nat.digits 10 q).reverse.idxOf d)
      (List.mem_map.mpr ⟨d, hd, rfl⟩)
    rw [digitalType, count_map_idxOf _ hd] at h1; exact h1
  have hsum3 : 3 ∣ (Nat.digits 10 q).reverse.sum := by
    rw [list_sum_eq_sum_count_mul]
    exact Finset.dvd_sum fun d hd => dvd_mul_of_dvd_left (hdiv d (List.mem_toFinset.mp hd)) d
  have hq3 : 3 ∣ q := by
    have hmod : q % 3 = (Nat.digits 10 q).reverse.sum % 3 := by
      rw [List.sum_reverse, ← ofDigits_mod_three, Nat.ofDigits_digits]
    omega
  intro hp
  rcases hp.eq_one_or_self_of_dvd 3 hq3 with h | h <;> omega

lemma ofDigits_append_singleton (r : List ℕ) (a : ℕ) :
    Nat.ofDigits 10 (r ++ [a]) = Nat.ofDigits 10 r + a * 10 ^ r.length := by
  induction r with
  | nil => simp [Nat.ofDigits]
  | cons d tl ih =>
    simp only [List.cons_append, Nat.ofDigits, ih, List.length_cons, pow_succ']
    ring

lemma ofDigits_reverse_eq_sum (l : List ℕ) :
    Nat.ofDigits 10 l.reverse = ∑ i : Fin l.length, l[i.val] * 10 ^ (l.length - 1 - i.val) := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.reverse_cons, ofDigits_append_singleton, ih, List.length_reverse]
    have hsum : (∑ i : Fin (a :: tl).length, (a :: tl)[i.val] * 10 ^ ((a :: tl).length - 1 - i.val)) =
        (∑ i : Fin (tl.length + 1), (a :: tl)[i.val] * 10 ^ (tl.length - i.val)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [List.length_cons]
    rw [hsum, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, List.getElem_cons_zero,
      Fin.val_succ, List.getElem_cons_succ, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have : tl.length - (i.val + 1) = tl.length - 1 - i.val := by omega
    rw [this]

lemma digitalType_getElem_eq_iff {l1 l2 : List ℕ}
    (heq : l1.map (fun d => l1.idxOf d) = l2.map (fun d => l2.idxOf d))
    (hlen : l1.length = l2.length) {i j : ℕ} (hi : i < l1.length) (hj : j < l1.length) :
    l1[i] = l1[j] ↔ l2[i] = l2[j] := by
  have hi2 : i < l2.length := hlen ▸ hi
  have hj2 : j < l2.length := hlen ▸ hj
  have hmap_i : l1.idxOf l1[i] = l2.idxOf l2[i] := by
    have := congrArg (fun l => l[i]?) heq
    simp [hi, hi2] at this
    exact this
  have hmap_j : l1.idxOf l1[j] = l2.idxOf l2[j] := by
    have := congrArg (fun l => l[j]?) heq
    simp [hj, hj2] at this
    exact this
  constructor
  · intro h
    have : l2.idxOf l2[i] = l2.idxOf l2[j] := by rw [← hmap_i, ← hmap_j, h]
    exact idxOf_inj_on_mem (List.getElem_mem hi2) (List.getElem_mem hj2) this
  · intro h
    have : l1.idxOf l1[i] = l1.idxOf l1[j] := by rw [hmap_i, hmap_j, h]
    exact idxOf_inj_on_mem (List.getElem_mem hi) (List.getElem_mem hj) this

/-! ### Part 5: Base-4 RGS encoding, injectivity, `D_extra` & `D_phob` semantics -/

def pow10List : List ℕ :=
  [100000000000000, 10000000000000, 1000000000000, 100000000000, 10000000000,
   1000000000, 100000000, 10000000, 1000000, 100000, 10000, 1000, 100, 10, 1]

lemma pow10List_eq : pow10List = (List.range 15).map (fun i => 10 ^ (14 - i)) := by rfl

def digits4 : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, c => (c % 4) :: digits4 k (c / 4)

def ofDigits4 : List ℕ → ℕ
  | [] => 0
  | d :: ds => d + 4 * ofDigits4 ds

lemma digits4_len (k c : ℕ) : (digits4 k c).length = k := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => simp [digits4, ih]

lemma digits4_mem_lt4 (k c : ℕ) : ∀ d ∈ digits4 k c, d < 4 := by
  induction k generalizing c with
  | zero => simp [digits4]
  | succ k ih =>
    intro d hd
    simp only [digits4, List.mem_cons] at hd
    rcases hd with rfl | hd
    · omega
    · exact ih (c / 4) d hd

lemma ofDigits4_digits4 (k c : ℕ) : ofDigits4 (digits4 k c) = c % 4 ^ k := by
  induction k generalizing c with
  | zero => simp [digits4, ofDigits4, Nat.mod_one]
  | succ k ih =>
    simp only [digits4, ofDigits4, ih, pow_succ']
    have hq : c / 4 = 4 ^ k * ((c / 4) / 4 ^ k) + (c / 4) % 4 ^ k := (Nat.div_add_mod (c / 4) (4 ^ k)).symm
    have hc : c = (c % 4 + 4 * ((c / 4) % 4 ^ k)) + (4 * 4 ^ k) * ((c / 4) / 4 ^ k) := by
      have := Nat.div_add_mod c 4; linarith
    have hlt : c % 4 + 4 * ((c / 4) % 4 ^ k) < 4 * 4 ^ k := by
      have := Nat.mod_lt (c / 4) (by positivity : 0 < 4 ^ k); omega
    conv_rhs => rw [hc]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

lemma digits4_getElem (k c i : ℕ) (hi : i < k) :
    (digits4 k c)[i]'(by rw [digits4_len]; exact hi) = (c / 4 ^ i) % 4 := by
  induction k generalizing c i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => simp [digits4]
    | succ i =>
      simp only [digits4, List.getElem_cons_succ]
      rw [ih (c / 4) i (by omega), Nat.div_div_eq_div_mul, pow_succ']

def typeOfCode (code : ℕ) : List ℕ :=
  let ls := digits4 15 code
  ls.map (fun d => ls.idxOf d)

private lemma map_idxOf_mem_USet {n : ℕ} (ls : List ℕ) (hlen : ls.length = n)
    (hlt : ∀ d ∈ ls, d < 10) (hne : ls ≠ []) :
    ls.map (fun d => ls.idxOf d) ∈ USet n := by
  have hsub : ls.toFinset ⊆ Finset.range 10 := by
    intro d hd; exact Finset.mem_range.mpr (hlt d (List.mem_toFinset.mp hd))
  have hle : ls.toFinset.card ≤ 10 := by
    calc ls.toFinset.card ≤ (Finset.range 10).card := Finset.card_le_card hsub
      _ = 10 := Finset.card_range 10
  have hpos : 1 ≤ ls.toFinset.card := by
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hne
    exact Finset.card_pos.mpr ⟨d, List.mem_toFinset.mpr hd⟩
  rw [USet, Finset.mem_biUnion]
  refine ⟨ls.toFinset.card, Finset.mem_Icc.mpr ⟨hpos, hle⟩, ?_⟩
  have hm := idxOf_map_mem_fipSet ls
  rw [hlen] at hm
  exact hm

lemma typeOfCode_mem_USet {n : ℕ} (hn : n = 15) (code : ℕ) : typeOfCode code ∈ USet n := by
  refine map_idxOf_mem_USet (digits4 15 code) (by rw [hn]; exact digits4_len 15 code)
    (fun d hd => Nat.lt_trans (digits4_mem_lt4 15 code d hd) (by omega)) ?_
  intro h; have h0 := digits4_len 15 code; rw [h] at h0; simp at h0

def isCanonRGS4Aux (nxt : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => if Nat.ble (d + 1) nxt then isCanonRGS4Aux nxt ds else if d == nxt then isCanonRGS4Aux (nxt + 1) ds else false

def isCanonRGS4 (code : ℕ) : Bool :=
  Nat.ble (code + 1) 1073741824 && isCanonRGS4Aux 0 (digits4 15 code)

private def isCanonPref (p : List ℕ) (nxt : ℕ) : Prop :=
  (∀ v < nxt, v ∈ p) ∧ (∀ v ∈ p, v < nxt)

private lemma idxOf_append_left_mem {l r : List ℕ} {x : ℕ} (hx : x ∈ l) :
    (l ++ r).idxOf x = l.idxOf x := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.cons_append]
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [List.idxOf_cons_ne _ (Ne.symm hxy), List.idxOf_cons_ne _ (Ne.symm hxy)]
      exact congrArg Nat.succ (ih (by rcases List.mem_cons.mp hx with rfl | h; exact absurd rfl hxy; exact h))

private lemma idxOf_append_notMem_cons {l r : List ℕ} {x : ℕ} (hx : x ∉ l) :
    (l ++ x :: r).idxOf x = l.length := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    simp only [List.cons_append, List.length_cons]
    have hxy : y ≠ x := fun h => hx (h ▸ List.mem_cons_self ..)
    rw [List.idxOf_cons_ne _ hxy]
    exact congrArg Nat.succ (ih (fun h => hx (List.mem_cons_of_mem _ h)))

private lemma canonRGS4_eq_of_map_eq :
    ∀ {s1 s2 : List ℕ} {p : List ℕ} {nxt : ℕ},
      isCanonPref p nxt →
      isCanonRGS4Aux nxt s1 = true →
      isCanonRGS4Aux nxt s2 = true →
      (p ++ s1).map (fun x => (p ++ s1).idxOf x) = (p ++ s2).map (fun x => (p ++ s2).idxOf x) →
      s1 = s2 := by
  intro s1
  induction s1 with
  | nil =>
    intro s2 p nxt _ _ _ hmap
    have hlen := congrArg List.length hmap
    simp at hlen
    exact hlen.symm
  | cons d1 r1 ih =>
    intro s2 p nxt hpref h1 h2 hmap
    cases s2 with
    | nil =>
      have hlen := congrArg List.length hmap
      simp at hlen
    | cons d2 r2 =>
      have hi_eq : (p ++ d1 :: r1).idxOf d1 = (p ++ d2 :: r2).idxOf d2 := by
        have h := congrArg (fun l => l[p.length]?) hmap
        simp at h
        exact h
      unfold isCanonRGS4Aux at h1 h2
      by_cases hd1lt : Nat.ble (d1 + 1) nxt = true
      · simp only [hd1lt, ↓reduceIte] at h1
        have hd1 : d1 < nxt := by have := Nat.le_of_ble_eq_true hd1lt; omega
        have hd1m : d1 ∈ p := hpref.1 d1 hd1
        have hidx1 : (p ++ d1 :: r1).idxOf d1 = p.idxOf d1 := idxOf_append_left_mem hd1m
        have hlt_len : p.idxOf d1 < p.length := List.idxOf_lt_length_of_mem hd1m
        by_cases hd2lt : Nat.ble (d2 + 1) nxt = true
        · simp only [hd2lt, ↓reduceIte] at h2
          have hd2 : d2 < nxt := by have := Nat.le_of_ble_eq_true hd2lt; omega
          have hd2m : d2 ∈ p := hpref.1 d2 hd2
          have hidx2 : (p ++ d2 :: r2).idxOf d2 = p.idxOf d2 := idxOf_append_left_mem hd2m
          have hd12 : d1 = d2 := idxOf_inj_on_mem hd1m hd2m (by rw [← hidx1, ← hidx2, hi_eq])
          subst hd12
          have hpref' : isCanonPref (p ++ [d1]) nxt :=
            ⟨fun v hv => List.mem_append_left _ (hpref.1 v hv),
             fun v hv => by rcases List.mem_append.mp hv with h | h; exact hpref.2 v h; simp at h; omega⟩
          have hmap' : ((p ++ [d1]) ++ r1).map (fun x => ((p ++ [d1]) ++ r1).idxOf x) =
              ((p ++ [d1]) ++ r2).map (fun x => ((p ++ [d1]) ++ r2).idxOf x) := by
            simpa [List.append_assoc] using hmap
          exact congrArg (d1 :: ·) (ih hpref' h1 h2 hmap')
        · simp only [hd2lt, Bool.false_eq_true, ↓reduceIte] at h2
          by_cases hd2eq : (d2 == nxt) = true
          · have hd2v : d2 = nxt := by simpa using hd2eq
            have hd2nm : d2 ∉ p := fun hm => by have := hpref.2 d2 hm; omega
            have hidx2 : (p ++ d2 :: r2).idxOf d2 = p.length := idxOf_append_notMem_cons hd2nm
            omega
          · simp [hd2eq] at h2
      · simp only [hd1lt, Bool.false_eq_true, ↓reduceIte] at h1
        by_cases hd1eq : (d1 == nxt) = true
        · simp only [hd1eq, ↓reduceIte] at h1
          have hd1v : d1 = nxt := by simpa using hd1eq
          have hd1nm : d1 ∉ p := fun hm => by have := hpref.2 d1 hm; omega
          have hidx1 : (p ++ d1 :: r1).idxOf d1 = p.length := idxOf_append_notMem_cons hd1nm
          by_cases hd2lt : Nat.ble (d2 + 1) nxt = true
          · have hd2 : d2 < nxt := by have := Nat.le_of_ble_eq_true hd2lt; omega
            have hd2m : d2 ∈ p := hpref.1 d2 hd2
            have hidx2 : (p ++ d2 :: r2).idxOf d2 = p.idxOf d2 := idxOf_append_left_mem hd2m
            have hlt_len : p.idxOf d2 < p.length := List.idxOf_lt_length_of_mem hd2m
            omega
          · simp only [hd2lt, Bool.false_eq_true, ↓reduceIte] at h2
            by_cases hd2eq : (d2 == nxt) = true
            · simp only [hd2eq, ↓reduceIte] at h2
              have hd2v : d2 = nxt := by simpa using hd2eq
              have hd12 : d1 = d2 := hd1v.trans hd2v.symm
              subst hd12
              have hpref' : isCanonPref (p ++ [d1]) (nxt + 1) :=
                ⟨fun v hv => by
                  by_cases hvn : v = nxt
                  · subst hvn; rw [hd1v]; simp
                  · exact List.mem_append_left _ (hpref.1 v (by omega)),
                 fun v hv => by
                  rcases List.mem_append.mp hv with h | h
                  · exact Nat.lt_succ_of_lt (hpref.2 v h)
                  · simp at h; omega⟩
              have hmap' : ((p ++ [d1]) ++ r1).map (fun x => ((p ++ [d1]) ++ r1).idxOf x) =
                  ((p ++ [d1]) ++ r2).map (fun x => ((p ++ [d1]) ++ r2).idxOf x) := by
                simpa [List.append_assoc] using hmap
              exact congrArg (d1 :: ·) (ih hpref' h1 h2 hmap')
            · simp [hd2eq] at h2
        · simp [hd1eq] at h1

lemma typeOfCode_inj {c1 c2 : ℕ} (h1 : isCanonRGS4 c1 = true) (h2 : isCanonRGS4 c2 = true)
    (heq : typeOfCode c1 = typeOfCode c2) : c1 = c2 := by
  simp only [isCanonRGS4, Bool.and_eq_true] at h1 h2
  have hlt1 : c1 < 4 ^ 15 := by have := Nat.le_of_ble_eq_true h1.1; omega
  have hlt2 : c2 < 4 ^ 15 := by have := Nat.le_of_ble_eq_true h2.1; omega
  have hpref0 : isCanonPref [] 0 := ⟨fun _ h => by omega, fun _ h => by simp at h⟩
  have hds : digits4 15 c1 = digits4 15 c2 :=
    canonRGS4_eq_of_map_eq hpref0 h1.2 h2.2 (by simpa [typeOfCode] using heq)
  have hof := congrArg ofDigits4 hds
  rw [ofDigits4_digits4, ofDigits4_digits4, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hof
  exact hof

def isStrictSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Nat.ble (a + 1) b && isStrictSorted (b :: rest)

lemma isStrictSorted_pairwise : ∀ l : List ℕ, isStrictSorted l = true → l.Pairwise (· < ·) := by
  intro l
  induction l with
  | nil => intro _; exact List.Pairwise.nil
  | cons a tl ih =>
    cases tl with
    | nil => intro _; exact List.pairwise_singleton _ _
    | cons b rest =>
      intro h
      simp only [isStrictSorted, Bool.and_eq_true] at h
      have hab : a < b := by have := Nat.le_of_ble_eq_true h.1; omega
      have htl := ih h.2
      refine List.Pairwise.cons ?_ htl
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxr
      · exact hab
      · exact Nat.lt_trans hab ((List.pairwise_cons.mp htl).1 x hxr)

lemma isStrictSorted_nodup {l : List ℕ} (h : isStrictSorted l = true) : l.Nodup :=
  (isStrictSorted_pairwise l h).imp (fun h => Nat.ne_of_lt h)

lemma isStrictSorted_append : ∀ {l1 l2 : List ℕ},
    isStrictSorted l1 = true → isStrictSorted l2 = true →
    (∀ a ∈ l1.getLast?, ∀ b ∈ l2.head?, a < b) →
    isStrictSorted (l1 ++ l2) = true := by
  intro l1
  induction l1 with
  | nil => intro l2 _ h2 _; simpa using h2
  | cons a tl ih =>
    cases tl with
    | nil =>
      intro l2 _ h2 hbr
      cases l2 with
      | nil => rfl
      | cons b rest =>
        simp only [List.cons_append, List.nil_append, isStrictSorted, Bool.and_eq_true]
        have hab : a < b := hbr a (by simp) b (by simp)
        exact ⟨Nat.ble_eq_true_of_le (by omega), h2⟩
    | cons b rest =>
      intro l2 h1 h2 hbr
      simp only [List.cons_append, isStrictSorted, Bool.and_eq_true] at h1 ⊢
      refine ⟨h1.1, ih h1.2 h2 ?_⟩
      intro x hx y hy
      exact hbr x (by simpa [List.getLast?_cons_cons] using hx) y hy

def isStrictSortedNested : Option ℕ → List (List ℕ) → Bool
  | _, [] => true
  | prev, blk :: blks =>
      let okHead := match prev, blk.head? with
        | some p, some h => Nat.ble (p + 1) h
        | _, _ => true
      okHead && isStrictSorted blk &&
      isStrictSortedNested (match blk.getLast? with | some x => some x | none => prev) blks

lemma isStrictSortedNested_sound :
    ∀ (blks : List (List ℕ)) (prev : Option ℕ),
      isStrictSortedNested prev blks = true →
      isStrictSorted blks.flatten = true ∧
      (∀ p ∈ prev, ∀ h ∈ blks.flatten.head?, p < h) := by
  intro blks
  induction blks with
  | nil => intro prev _; simp [isStrictSorted]
  | cons blk rest ih =>
    intro prev h
    simp only [isStrictSortedNested, Bool.and_eq_true] at h
    rcases h with ⟨⟨hhead, hblk⟩, hrest⟩
    have hprev_blk : ∀ p ∈ prev, ∀ a ∈ blk.head?, p < a := by
      intro p hp a ha
      cases prev with
      | none => simp at hp
      | some p0 =>
        cases blk with
        | nil => simp at ha
        | cons a0 _ =>
          simp at hp ha; subst hp; subst ha
          have := Nat.le_of_ble_eq_true hhead; omega
    cases blk with
    | nil =>
      have ⟨hs, hh⟩ := ih prev (by simpa using hrest)
      exact ⟨by simpa using hs, by simpa using hh⟩
    | cons a0 tl0 =>
      have hne : a0 :: tl0 ≠ [] := List.cons_ne_nil a0 tl0
      obtain ⟨last, hlast⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hne)
      have ⟨hs_rest, hh_rest⟩ := ih (some last) (by simpa [hlast] using hrest)
      have hbr : ∀ x ∈ (a0 :: tl0).getLast?, ∀ y ∈ rest.flatten.head?, x < y := by
        intro x hx y hy
        rw [hlast] at hx; simp at hx; subst hx
        exact hh_rest last rfl y hy
      refine ⟨isStrictSorted_append hblk hs_rest hbr, ?_⟩
      intro p hp h hh
      have ha : a0 = h := by simpa using hh
      rw [← ha]
      exact hprev_blk p hp a0 (by simp)

/-! ### Part 6: `checkExtraItem` & `checkPhobItem` soundness -/

def blockSumList (c : ℕ) : List ℕ → List ℕ → ℕ
  | d :: ds, w :: ws => (if d = c then w else 0) + blockSumList c ds ws
  | _, _ => 0

lemma blockSumList_eq_fin_sum (ls : List ℕ) (hlen : ls.length = 15) (c : ℕ) :
    blockSumList c ls pow10List =
      ∑ i : Fin 15, if ls[i.val]'(by omega) = c then 10 ^ (14 - i.val) else 0 := by
  have hgen : ∀ (k : ℕ) (l ws : List ℕ) (hl : l.length = k) (hw : ws.length = k),
      blockSumList c l ws = ∑ i : Fin k, if l[i.val]'(by omega) = c then ws[i.val]'(by omega) else 0 := by
    intro k
    induction k with
    | zero =>
      intro l ws hl hw
      have hl0 : l = [] := List.eq_nil_of_length_eq_zero hl
      subst hl0; simp [blockSumList]
    | succ k ih =>
      intro l ws hl hw
      cases l with
      | nil => simp at hl
      | cons d ds =>
        cases ws with
        | nil => simp at hw
        | cons w ws' =>
          simp only [blockSumList, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
            List.getElem_cons_zero, List.getElem_cons_succ]
          congr 1
          exact ih ds ws' (by simpa using hl) (by simpa using hw)
  rw [hgen 15 ls pow10List hlen (by rfl)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpow : pow10List[i.val]'(by rw [show pow10List.length = 15 by rfl]; exact i.isLt) = 10 ^ (14 - i.val) := by
    fin_cases i <;> rfl
  rw [hpow]

def checkExtraLoop (p : ℕ) : List ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | d :: ds, w :: ws, s0, s1, s2, s3, c0, c1, c2, c3 =>
      let pm := w % p
      match d with
      | 0 => checkExtraLoop p ds ws ((s0 + pm) % p) s1 s2 s3 (c0 + 1) c1 c2 c3
      | 1 => checkExtraLoop p ds ws s0 ((s1 + pm) % p) s2 s3 c0 (c1 + 1) c2 c3
      | 2 => checkExtraLoop p ds ws s0 s1 ((s2 + pm) % p) s3 c0 c1 (c2 + 1) c3
      | _ => checkExtraLoop p ds ws s0 s1 s2 ((s3 + pm) % p) c0 c1 c2 (c3 + 1)
  | _, _, s0, s1, s2, s3, c0, c1, c2, c3 =>
      (s0 % p == 0) && (s1 % p == 0) && (s2 % p == 0) && (s3 % p == 0) &&
      (c0 % 3 != 0 || c1 % 3 != 0 || c2 % 3 != 0 || c3 % 3 != 0)

def checkExtraItem (item : ℕ × ℕ) : Bool :=
  let code := item.1
  let p := item.2
  (p == 31 || p == 41 || p == 271 || p == 2906161) &&
  isCanonRGS4 code &&
  checkExtraLoop p (digits4 15 code) pow10List 0 0 0 0 0 0 0 0

private lemma checkExtraLoop_sound (p : ℕ) (ls ws : List ℕ) (hlen : ls.length = ws.length)
    (hlt4 : ∀ d ∈ ls, d < 4) :
    ∀ s0 s1 s2 s3 c0 c1 c2 c3,
      checkExtraLoop p ls ws s0 s1 s2 s3 c0 c1 c2 c3 = true →
      (s0 + blockSumList 0 ls ws) % p = 0 ∧
      (s1 + blockSumList 1 ls ws) % p = 0 ∧
      (s2 + blockSumList 2 ls ws) % p = 0 ∧
      (s3 + blockSumList 3 ls ws) % p = 0 ∧
      ((c0 + ls.count 0) % 3 ≠ 0 ∨ (c1 + ls.count 1) % 3 ≠ 0 ∨
       (c2 + ls.count 2) % 3 ≠ 0 ∨ (c3 + ls.count 3) % 3 ≠ 0) := by
  induction ls generalizing ws with
  | nil =>
    cases ws with
    | nil =>
      intro s0 s1 s2 s3 c0 c1 c2 c3 h
      simp only [checkExtraLoop, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h
      simp only [blockSumList, List.count_nil, add_zero]
      exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, by tauto⟩
    | cons _ _ => simp at hlen
  | cons d ds ih =>
    cases ws with
    | nil => simp at hlen
    | cons w ws' =>
      intro s0 s1 s2 s3 c0 c1 c2 c3 h
      have hd4 : d < 4 := hlt4 d (List.mem_cons_self ..)
      have hds4 : ∀ x ∈ ds, x < 4 := fun x hx => hlt4 x (List.mem_cons_of_mem _ hx)
      have hlen' : ds.length = ws'.length := by simpa using hlen
      have hmod_step : ∀ s b, ((s + w % p) % p + b) % p = (s + (w + b)) % p := by
        intro s b
        calc ((s + w % p) % p + b) % p
            = (s + w % p + b) % p := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          _ = (s + b + w % p) % p := by congr 1; omega
          _ = (s + b + w) % p := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          _ = (s + (w + b)) % p := by congr 1; omega
      have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
      rcases hd_cases with rfl | rfl | rfl | rfl
      · simp only [checkExtraLoop] at h
        obtain ⟨h0, h1, h2, h3, hc⟩ := ih ws' hlen' hds4 _ _ _ _ _ _ _ _ h
        simp only [blockSumList, ↓reduceIte, show (0 : ℕ) ≠ 1 by omega, show (0 : ℕ) ≠ 2 by omega,
          show (0 : ℕ) ≠ 3 by omega, zero_add, List.count_cons_self,
          List.count_cons_of_ne (show (0 : ℕ) ≠ 1 by omega),
          List.count_cons_of_ne (show (0 : ℕ) ≠ 2 by omega),
          List.count_cons_of_ne (show (0 : ℕ) ≠ 3 by omega)]
        rw [← hmod_step]
        refine ⟨h0, h1, h2, h3, ?_⟩
        rcases hc with hc | hc | hc | hc
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl hc)
        · exact Or.inr (Or.inr (Or.inl hc))
        · exact Or.inr (Or.inr (Or.inr hc))
      · simp only [checkExtraLoop] at h
        obtain ⟨h0, h1, h2, h3, hc⟩ := ih ws' hlen' hds4 _ _ _ _ _ _ _ _ h
        simp only [blockSumList, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 2 by omega,
          show (1 : ℕ) ≠ 3 by omega, zero_add, List.count_cons_self,
          List.count_cons_of_ne (show (1 : ℕ) ≠ 0 by omega),
          List.count_cons_of_ne (show (1 : ℕ) ≠ 2 by omega),
          List.count_cons_of_ne (show (1 : ℕ) ≠ 3 by omega)]
        rw [← hmod_step]
        refine ⟨h0, h1, h2, h3, ?_⟩
        rcases hc with hc | hc | hc | hc
        · exact Or.inl hc
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (Or.inl hc))
        · exact Or.inr (Or.inr (Or.inr hc))
      · simp only [checkExtraLoop] at h
        obtain ⟨h0, h1, h2, h3, hc⟩ := ih ws' hlen' hds4 _ _ _ _ _ _ _ _ h
        simp only [blockSumList, ↓reduceIte, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
          show (2 : ℕ) ≠ 3 by omega, zero_add, List.count_cons_self,
          List.count_cons_of_ne (show (2 : ℕ) ≠ 0 by omega),
          List.count_cons_of_ne (show (2 : ℕ) ≠ 1 by omega),
          List.count_cons_of_ne (show (2 : ℕ) ≠ 3 by omega)]
        rw [← hmod_step]
        refine ⟨h0, h1, h2, h3, ?_⟩
        rcases hc with hc | hc | hc | hc
        · exact Or.inl hc
        · exact Or.inr (Or.inl hc)
        · exact Or.inr (Or.inr (Or.inl (by omega)))
        · exact Or.inr (Or.inr (Or.inr hc))
      · simp only [checkExtraLoop] at h
        obtain ⟨h0, h1, h2, h3, hc⟩ := ih ws' hlen' hds4 _ _ _ _ _ _ _ _ h
        simp only [blockSumList, ↓reduceIte, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
          show (3 : ℕ) ≠ 2 by omega, zero_add, List.count_cons_self,
          List.count_cons_of_ne (show (3 : ℕ) ≠ 0 by omega),
          List.count_cons_of_ne (show (3 : ℕ) ≠ 1 by omega),
          List.count_cons_of_ne (show (3 : ℕ) ≠ 2 by omega)]
        rw [← hmod_step]
        refine ⟨h0, h1, h2, h3, ?_⟩
        rcases hc with hc | hc | hc | hc
        · exact Or.inl hc
        · exact Or.inr (Or.inl hc)
        · exact Or.inr (Or.inr (Or.inl hc))
        · exact Or.inr (Or.inr (Or.inr (by omega)))

lemma checkExtraItem_props {code p : ℕ} (h : checkExtraItem (code, p) = true) :
    (p = 31 ∨ p = 41 ∨ p = 271 ∨ p = 2906161) ∧
    isCanonRGS4 code = true ∧
    (∀ c < 4, p ∣ blockSumList c (digits4 15 code) pow10List) ∧
    (∀ n, typeOfCode code ∉ D3Set n) := by
  simp only [checkExtraItem, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨hp, hcan⟩, hloop⟩
  obtain ⟨h0, h1, h2, h3, hc⟩ := checkExtraLoop_sound p (digits4 15 code) pow10List
    (by rw [digits4_len]; rfl) (digits4_mem_lt4 15 code) 0 0 0 0 0 0 0 0 hloop
  simp only [zero_add] at h0 h1 h2 h3 hc
  refine ⟨?_, hcan, ?_, ?_⟩
  · rcases hp with ((hp | hp) | hp) | hp
    · exact Or.inl hp
    · exact Or.inr (Or.inl hp)
    · exact Or.inr (Or.inr (Or.inl hp))
    · exact Or.inr (Or.inr (Or.inr hp))
  · intro c hc4
    have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact Nat.dvd_of_mod_eq_zero h0
    · exact Nat.dvd_of_mod_eq_zero h1
    · exact Nat.dvd_of_mod_eq_zero h2
    · exact Nat.dvd_of_mod_eq_zero h3
  · intro n hD3
    have hcnt : ∀ c < 4, (digits4 15 code).count c % 3 = 0 := by
      intro c _
      by_cases hmem : c ∈ digits4 15 code
      · have hd := D3Set_all_count_div3 hD3 ((digits4 15 code).idxOf c) (List.mem_map.mpr ⟨c, hmem, rfl⟩)
        rw [typeOfCode, count_map_idxOf _ hmem] at hd
        omega
      · rw [List.count_eq_zero.mpr hmem]
    rcases hc with h | h | h | h
    · exact h (hcnt 0 (by omega))
    · exact h (hcnt 1 (by omega))
    · exact h (hcnt 2 (by omega))
    · exact h (hcnt 3 (by omega))

lemma q_eq_sum_four_blocks {q code : ℕ} (hq : q ∈ Finset.Ico (10 ^ 14) (10 ^ 15))
    (htype : digitalType q = typeOfCode code) :
    let ds := (Nat.digits 10 q).reverse
    let ls := digits4 15 code
    q = ∑ c ∈ Finset.range 4,
      (ds.getD (ls.idxOf c) 0) * blockSumList c ls pow10List := by
  intro ds ls
  simp only [Finset.mem_Ico] at hq
  have hds_len : ds.length = 15 := by rw [List.length_reverse]; exact digits10_len_15 hq.1 hq.2
  have hls_len : ls.length = 15 := digits4_len 15 code
  have hlen_eq : (Nat.digits 10 q).reverse.length = (digits4 15 code).length := hds_len.trans hls_len.symm
  have hq_sum : q = ∑ i : Fin 15, ds[i.val]'(by omega) * 10 ^ (14 - i.val) := by
    have h1 := ofDigits_reverse_eq_sum ds
    rw [List.reverse_reverse, Nat.ofDigits_digits] at h1
    calc q = ∑ i : Fin ds.length, ds[i.val] * 10 ^ (ds.length - 1 - i.val) := h1
      _ = ∑ i : Fin 15, ds[i.val]'(by omega) * 10 ^ (14 - i.val) := by
        refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun i _ => ?_)
        have : ds.length - 1 - i.val = 14 - i.val := by omega
        rw [this]
  have hmatch : ∀ i : Fin 15, ds[i.val]'(by omega) = ds.getD (ls.idxOf (ls[i.val]'(by omega))) 0 := by
    intro i
    have hi_ls : i.val < ls.length := by omega
    have hmem : ls[i.val]'hi_ls ∈ ls := List.getElem_mem hi_ls
    set j := ls.idxOf (ls[i.val]'hi_ls)
    have hj_lt : j < ls.length := List.idxOf_lt_length_of_mem hmem
    have hlj : ls[j]'hj_lt = ls[i.val]'hi_ls := List.getElem_idxOf hj_lt
    have hdj : ds[j]'(by omega) = ds[i.val]'(by omega) :=
      (digitalType_getElem_eq_iff htype hlen_eq (by rw [hds_len]; omega) (by rw [hds_len]; omega)).mpr hlj
    rw [← hdj, List.getD_eq_getElem _ _ (by omega)]
  rw [hq_sum]
  calc ∑ i : Fin 15, ds[i.val]'(by omega) * 10 ^ (14 - i.val)
      = ∑ i : Fin 15, ∑ c ∈ Finset.range 4,
          if ls[i.val]'(by omega) = c then ds.getD (ls.idxOf c) 0 * 10 ^ (14 - i.val) else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hc4 : ls[i.val]'(by omega) ∈ Finset.range 4 :=
          Finset.mem_range.mpr (digits4_mem_lt4 15 code _ (List.getElem_mem _))
        rw [Finset.sum_ite_eq (Finset.range 4) (ls[i.val]'(by omega))
          (fun c => ds.getD (ls.idxOf c) 0 * 10 ^ (14 - i.val)), if_pos hc4, ← hmatch i]
    _ = ∑ c ∈ Finset.range 4, ∑ i : Fin 15,
          if ls[i.val]'(by omega) = c then ds.getD (ls.idxOf c) 0 * 10 ^ (14 - i.val) else 0 :=
        Finset.sum_comm
    _ = ∑ c ∈ Finset.range 4, ds.getD (ls.idxOf c) 0 * blockSumList c ls pow10List := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [blockSumList_eq_fin_sum ls hls_len c, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp

lemma not_prime_of_extra {q code p : ℕ} (hq : q ∈ Finset.Ico (10 ^ 14) (10 ^ 15))
    (hitem : checkExtraItem (code, p) = true) (htype : digitalType q = typeOfCode code) :
    ¬ Nat.Prime q := by
  obtain ⟨hp, _, hdvd, _⟩ := checkExtraItem_props hitem
  have hq_eq := q_eq_sum_four_blocks hq htype
  have hpq : p ∣ q := by
    rw [hq_eq]
    exact Finset.dvd_sum fun c hc => dvd_mul_of_dvd_right (hdvd c (Finset.mem_range.mp hc)) _
  simp only [Finset.mem_Ico] at hq
  intro hprime
  rcases hprime.eq_one_or_self_of_dvd p hpq with h | h <;> rcases hp with rfl | rfl | rfl | rfl <;> omega

/-! ### Part 7: `checkPhobItem` soundness and disjointness -/

def validPairs0 : List (ℕ × ℕ) :=
  [(1,0),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),
   (3,0),(3,1),(3,2),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),
   (7,0),(7,1),(7,2),(7,3),(7,4),(7,5),(7,6),(7,8),(7,9),
   (9,0),(9,1),(9,2),(9,3),(9,4),(9,5),(9,6),(9,7),(9,8)]

def validPairs1 : List (ℕ × ℕ) :=
  [(1,3),(1,7),(1,9),(2,1),(2,3),(2,7),(2,9),(3,1),(3,7),(3,9),
   (4,1),(4,3),(4,7),(4,9),(5,1),(5,3),(5,7),(5,9),(6,1),(6,3),(6,7),(6,9),
   (7,1),(7,3),(7,9),(8,1),(8,3),(8,7),(8,9),(9,1),(9,3),(9,7)]

def isTwoBlock (ls : List ℕ) : Bool :=
  ls.all (fun d => Nat.ble d 1) && ls.any (fun d => d == 1)

def sumBlocks2 : List ℕ → List ℕ → ℕ → ℕ → ℕ × ℕ
  | d :: ds, w :: ws, s0, s1 =>
      if d == 0 then sumBlocks2 ds ws (s0 + w) s1 else sumBlocks2 ds ws s0 (s1 + w)
  | _, _, s0, s1 => (s0, s1)

def checkDivs (c0 c1 : ℕ) : List (ℕ × ℕ) → List ℕ → Bool
  | [], [] => true
  | (A, B) :: ps, d :: ds =>
      let v := A * c0 + B * c1
      Nat.ble 2 d && Nat.ble (d + 1) v && (v % d == 0) && checkDivs c0 c1 ps ds
  | _, _ => false

def noBadPrimeDiv (c0 c1 : ℕ) : Bool :=
  (c0 % 3 != 0 || c1 % 3 != 0) &&
  (c0 % 31 != 0 || c1 % 31 != 0) &&
  (c0 % 41 != 0 || c1 % 41 != 0) &&
  (c0 % 271 != 0 || c1 % 271 != 0) &&
  (c0 % 2906161 != 0 || c1 % 2906161 != 0)

def checkPhobItem (item : ℕ × List ℕ) : Bool :=
  let code := item.1
  let divs := item.2
  isCanonRGS4 code &&
  let ls := digits4 15 code
  isTwoBlock ls &&
  let (c0, c1) := sumBlocks2 ls pow10List 0 0
  noBadPrimeDiv c0 c1 &&
  let pairs := if (code / 268435456) % 4 == 1 then validPairs1 else validPairs0
  checkDivs c0 c1 pairs divs

private lemma sumBlocks2_eq (ls ws : List ℕ) (hlen : ls.length = ws.length)
    (hlt2 : ∀ d ∈ ls, d < 2) :
    ∀ s0 s1, sumBlocks2 ls ws s0 s1 = (s0 + blockSumList 0 ls ws, s1 + blockSumList 1 ls ws) := by
  induction ls generalizing ws with
  | nil =>
    cases ws with
    | nil => intro s0 s1; simp [sumBlocks2, blockSumList]
    | cons _ _ => simp at hlen
  | cons d ds ih =>
    cases ws with
    | nil => simp at hlen
    | cons w ws' =>
      intro s0 s1
      have hd2 : d < 2 := hlt2 d (List.mem_cons_self ..)
      have hds2 : ∀ x ∈ ds, x < 2 := fun x hx => hlt2 x (List.mem_cons_of_mem _ hx)
      have hlen' : ds.length = ws'.length := by simpa using hlen
      have hd_cases : d = 0 ∨ d = 1 := by omega
      rcases hd_cases with rfl | rfl
      · simp only [sumBlocks2, beq_self_eq_true, ↓reduceIte, blockSumList,
          show (0 : ℕ) ≠ 1 by omega, zero_add]
        rw [ih ws' hlen' hds2]; congr 1; omega
      · simp only [sumBlocks2, show ((1 : ℕ) == 0) = false by rfl, Bool.false_eq_true, ↓reduceIte,
          blockSumList, show (1 : ℕ) ≠ 0 by omega, zero_add]
        rw [ih ws' hlen' hds2]; congr 1; omega

private lemma checkDivs_sound (c0 c1 : ℕ) (ps : List (ℕ × ℕ)) (ds : List ℕ)
    (h : checkDivs c0 c1 ps ds = true) :
    ∀ A B, (A, B) ∈ ps → ∃ d, 1 < d ∧ d < A * c0 + B * c1 ∧ d ∣ (A * c0 + B * c1) := by
  induction ps generalizing ds with
  | nil => intro A B hm; simp at hm
  | cons p ps' ih =>
    cases ds with
    | nil => rcases p with ⟨a, b⟩; simp [checkDivs] at h
    | cons d ds' =>
      rcases p with ⟨a, b⟩
      simp only [checkDivs, Bool.and_eq_true, beq_iff_eq] at h
      intro A B hm
      rcases List.mem_cons.mp hm with heq | htail
      · have ha : A = a := congrArg Prod.fst heq
        have hb : B = b := congrArg Prod.snd heq
        subst ha; subst hb
        exact ⟨d, by have := Nat.le_of_ble_eq_true h.1.1.1; omega,
          by have := Nat.le_of_ble_eq_true h.1.1.2; omega, Nat.dvd_of_mod_eq_zero h.1.2⟩
      · exact ih ds' h.2 A B htail

private lemma blockSumList_mod3_eq_count (ls : List ℕ) (hlen : ls.length = 15) (c : ℕ) :
    blockSumList c ls pow10List % 3 = ls.count c % 3 := by
  have hgen : ∀ (l ws : List ℕ), l.length = ws.length → (∀ w ∈ ws, w % 3 = 1) →
      blockSumList c l ws % 3 = l.count c % 3 := by
    intro l
    induction l with
    | nil =>
      intro ws hl _
      cases ws with
      | nil => simp [blockSumList]
      | cons _ _ => simp at hl
    | cons d ds ih =>
      intro ws hl hw
      cases ws with
      | nil => simp at hl
      | cons w ws' =>
        have hw1 : w % 3 = 1 := hw w (List.mem_cons_self ..)
        have hih := ih ws' (by simpa using hl) (fun x hx => hw x (List.mem_cons_of_mem _ hx))
        simp only [blockSumList]
        by_cases hdc : d = c
        · subst hdc; simp only [↓reduceIte, List.count_cons_self]; omega
        · simp only [hdc, ↓reduceIte, zero_add, List.count_cons_of_ne hdc]; exact hih
  exact hgen ls pow10List (by rw [hlen]; rfl) (by decide)

lemma checkPhobItem_props {code : ℕ} {divs : List ℕ} (h : checkPhobItem (code, divs) = true) :
    isCanonRGS4 code = true ∧
    (∀ d ∈ digits4 15 code, d < 2) ∧
    (1 ∈ digits4 15 code) ∧
    (∀ n, typeOfCode code ∉ D3Set n) ∧
    (∀ p, (p = 31 ∨ p = 41 ∨ p = 271 ∨ p = 2906161) →
      ¬(p ∣ blockSumList 0 (digits4 15 code) pow10List ∧
        p ∣ blockSumList 1 (digits4 15 code) pow10List)) ∧
    (∀ A B, (A, B) ∈ (if (code / 268435456) % 4 == 1 then validPairs1 else validPairs0) →
      ∃ d, 1 < d ∧
        d < A * blockSumList 0 (digits4 15 code) pow10List + B * blockSumList 1 (digits4 15 code) pow10List ∧
        d ∣ (A * blockSumList 0 (digits4 15 code) pow10List + B * blockSumList 1 (digits4 15 code) pow10List)) := by
  unfold checkPhobItem at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  rcases h with ⟨hcan, hrest⟩
  rw [Bool.and_eq_true] at hrest
  rcases hrest with ⟨htwo, hrest2⟩
  simp only [isTwoBlock, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at htwo
  have hlt2 : ∀ d ∈ digits4 15 code, d < 2 := fun d hd => by
    have := Nat.le_of_ble_eq_true (htwo.1 d hd); omega
  have h1mem : 1 ∈ digits4 15 code := by rcases htwo.2 with ⟨x, hx, rfl⟩; exact hx
  have hsb := sumBlocks2_eq (digits4 15 code) pow10List (by rw [digits4_len]; rfl) hlt2 0 0
  simp only [zero_add] at hsb
  rw [hsb] at hrest2
  dsimp only at hrest2
  rw [Bool.and_eq_true] at hrest2
  rcases hrest2 with ⟨hnobad, hdivs⟩
  simp only [noBadPrimeDiv, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at hnobad
  refine ⟨hcan, hlt2, h1mem, ?_, ?_, checkDivs_sound _ _ _ _ hdivs⟩
  · intro n hD3
    have h0m : 0 ∈ digits4 15 code := by
      have h0d : (digits4 15 code)[0]'(by rw [digits4_len]; omega) = 0 := by
        simp only [isCanonRGS4, Bool.and_eq_true] at hcan
        have haux := hcan.2
        have hcons : digits4 15 code = (code % 4) :: digits4 14 (code / 4) := rfl
        rw [hcons] at haux
        unfold isCanonRGS4Aux at haux
        have hnot : Nat.ble (code % 4 + 1) 0 = false := rfl
        simp only [hnot, Bool.false_eq_true, ↓reduceIte] at haux
        by_cases hz : (code % 4 == 0) = true
        · simp [digits4]; simpa using hz
        · simp [hz] at haux
      rw [← h0d]; exact List.getElem_mem _
    have hc0 : 3 ∣ (digits4 15 code).count 0 := by
      have hd := D3Set_all_count_div3 hD3 ((digits4 15 code).idxOf 0) (List.mem_map.mpr ⟨0, h0m, rfl⟩)
      rw [typeOfCode, count_map_idxOf _ h0m] at hd; exact hd
    have hc1 : 3 ∣ (digits4 15 code).count 1 := by
      have hd := D3Set_all_count_div3 hD3 ((digits4 15 code).idxOf 1) (List.mem_map.mpr ⟨1, h1mem, rfl⟩)
      rw [typeOfCode, count_map_idxOf _ h1mem] at hd; exact hd
    have hm0 := blockSumList_mod3_eq_count (digits4 15 code) (digits4_len 15 code) 0
    have hm1 := blockSumList_mod3_eq_count (digits4 15 code) (digits4_len 15 code) 1
    rcases hnobad.1.1.1.1 with h | h <;> omega
  · intro p hp ⟨hd0, hd1⟩
    have hm0 : blockSumList 0 (digits4 15 code) pow10List % p = 0 := Nat.mod_eq_zero_of_dvd hd0
    have hm1 : blockSumList 1 (digits4 15 code) pow10List % p = 0 := Nat.mod_eq_zero_of_dvd hd1
    rcases hp with rfl | rfl | rfl | rfl
    · rcases hnobad.1.1.1.2 with h | h
      · exact h hm0
      · exact h hm1
    · rcases hnobad.1.1.2 with h | h
      · exact h hm0
      · exact h hm1
    · rcases hnobad.1.2 with h | h
      · exact h hm0
      · exact h hm1
    · rcases hnobad.2 with h | h
      · exact h hm0
      · exact h hm1

private lemma mem_validPairs0 {A B : ℕ} (hA : A = 1 ∨ A = 3 ∨ A = 7 ∨ A = 9) (hB : B < 10) (hne : A ≠ B) :
    (A, B) ∈ validPairs0 := by
  have h : ∀ a b : Fin 10, (a.val = 1 ∨ a.val = 3 ∨ a.val = 7 ∨ a.val = 9) → a.val ≠ b.val →
      (a.val, b.val) ∈ validPairs0 := by decide
  exact h ⟨A, by omega⟩ ⟨B, hB⟩ hA hne

private lemma mem_validPairs1 {A B : ℕ} (hA0 : A ≠ 0) (hA : A < 10)
    (hB : B = 1 ∨ B = 3 ∨ B = 7 ∨ B = 9) (hne : A ≠ B) :
    (A, B) ∈ validPairs1 := by
  have h : ∀ a b : Fin 10, a.val ≠ 0 → (b.val = 1 ∨ b.val = 3 ∨ b.val = 7 ∨ b.val = 9) → a.val ≠ b.val →
      (a.val, b.val) ∈ validPairs1 := by decide
  exact h ⟨A, hA⟩ ⟨B, by omega⟩ hA0 hB hne

lemma not_prime_of_phob {q code : ℕ} {divs : List ℕ}
    (hq : q ∈ Finset.Ico (10 ^ 14) (10 ^ 15))
    (hitem : checkPhobItem (code, divs) = true) (htype : digitalType q = typeOfCode code) :
    ¬ Nat.Prime q := by
  intro hprime
  obtain ⟨hcan, hlt2, h1mem, _, _, hdivs⟩ := checkPhobItem_props hitem
  set ds := (Nat.digits 10 q).reverse
  set ls := digits4 15 code
  have hq_bnd : 10 ^ 14 ≤ q ∧ q < 10 ^ 15 := Finset.mem_Ico.mp hq
  have hq_len : (Nat.digits 10 q).length = 15 := digits10_len_15 hq_bnd.1 hq_bnd.2
  have hds_len : ds.length = 15 := by rw [List.length_reverse]; exact hq_len
  have hls_len : ls.length = 15 := digits4_len 15 code
  have hcode0 : code % 4 = 0 := by
    simp only [isCanonRGS4, Bool.and_eq_true] at hcan
    have haux := hcan.2
    have hcons : digits4 15 code = (code % 4) :: digits4 14 (code / 4) := rfl
    rw [hcons] at haux
    unfold isCanonRGS4Aux at haux
    have hnot : Nat.ble (code % 4 + 1) 0 = false := rfl
    simp only [hnot, Bool.false_eq_true, ↓reduceIte] at haux
    by_cases hz : (code % 4 == 0) = true
    · simpa using hz
    · simp [hz] at haux
  have h0_eq : ls[0]'(by omega) = 0 := by
    have hcons : ls = 0 :: digits4 14 (code / 4) := by change digits4 15 code = _; simp [digits4, hcode0]
    simp [hcons]
  have hidx0 : ls.idxOf 0 = 0 := by
    have hcons : ls = 0 :: digits4 14 (code / 4) := by change digits4 15 code = _; simp [digits4, hcode0]
    rw [hcons]; rfl
  have hidx1_lt : ls.idxOf 1 < 15 := by rw [← hls_len]; exact List.idxOf_lt_length_of_mem h1mem
  have hlen_eq : (Nat.digits 10 q).reverse.length = (digits4 15 code).length := hds_len.trans hls_len.symm
  set A := ds.getD (ls.idxOf 0) 0
  set B := ds.getD (ls.idxOf 1) 0
  have hA_eq : A = ds[0]'(by omega) := by rw [show A = ds.getD (ls.idxOf 0) 0 from rfl, hidx0, List.getD_eq_getElem _ _ (by omega)]
  have hB_eq : B = ds[ls.idxOf 1]'(by omega) := by rw [show B = ds.getD (ls.idxOf 1) 0 from rfl, List.getD_eq_getElem _ _ (by omega)]
  have hA_lt : A < 10 := by
    rw [hA_eq]; exact Nat.digits_lt_base (by norm_num) (List.mem_reverse.mp (List.getElem_mem _))
  have hB_lt : B < 10 := by
    rw [hB_eq]; exact Nat.digits_lt_base (by norm_num) (List.mem_reverse.mp (List.getElem_mem _))
  have hA_ne0 : A ≠ 0 := by
    rw [hA_eq]
    have hne : Nat.digits 10 q ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
    have hlast := Nat.getLast_digit_ne_zero 10 (by omega : q ≠ 0)
    have h0rev : (Nat.digits 10 q).reverse[0]'(by rw [List.length_reverse, hq_len]; omega) =
        (Nat.digits 10 q).getLast hne := by
      rw [List.getElem_reverse, List.getLast_eq_getElem]; simp
    exact h0rev ▸ hlast
  have hAB_ne : A ≠ B := by
    intro hAB
    rw [hA_eq, hB_eq] at hAB
    have hl_eq : ls[0]'(by omega) = ls[ls.idxOf 1]'(by omega) :=
      (digitalType_getElem_eq_iff htype hlen_eq (by rw [hds_len]; omega) (by rw [hds_len]; omega)).mp hAB
    have hl1 : ls[ls.idxOf 1]'(by omega) = 1 := List.getElem_idxOf (by omega)
    omega
  have hblock23 : blockSumList 2 ls pow10List = 0 ∧ blockSumList 3 ls pow10List = 0 := by
    constructor <;>
    · rw [blockSumList_eq_fin_sum ls hls_len]
      apply Finset.sum_eq_zero; intro i _
      have hi2 := hlt2 _ (List.getElem_mem (show i.val < ls.length by omega))
      rw [if_neg (by omega)]
  have hq_eq : q = A * blockSumList 0 ls pow10List + B * blockSumList 1 ls pow10List := by
    have h4 := q_eq_sum_four_blocks hq htype
    change q = ∑ c ∈ Finset.range 4, ds.getD (ls.idxOf c) 0 * blockSumList c ls pow10List at h4
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h4
    rw [hblock23.1, hblock23.2] at h4
    simpa [A, B] using h4
  have hunits : q % 10 = ds[14]'(by omega) := by
    have hne : Nat.digits 10 q ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
    obtain ⟨d0, tl, hcons⟩ := List.exists_cons_of_ne_nil hne
    have h0lt : d0 < 10 := Nat.digits_lt_base (by norm_num) (hcons ▸ List.mem_cons_self ..)
    have hof := Nat.ofDigits_digits 10 q
    rw [hcons, Nat.ofDigits] at hof
    simp only [Nat.cast_id] at hof
    have hq10 : q % 10 = d0 := by omega
    have htl_len : tl.reverse.length = 14 := by
      have := congrArg List.length hcons; rw [hq_len, List.length_cons] at this
      rw [List.length_reverse]; omega
    have hds_eq : ds = tl.reverse ++ [d0] := by
      change (Nat.digits 10 q).reverse = _; rw [hcons, List.reverse_cons]
    have hrev14 : ds[14]'(by omega) = d0 := by
      have h1 : (tl.reverse ++ [d0])[14]'(by rw [List.length_append, htl_len]; simp) = d0 := by
        rw [List.getElem_append_right (by omega)]; simp [htl_len]
      simpa [hds_eq] using h1
    rw [hq10, hrev14]
  have hlast_digit : ds[14]'(by omega) = if (code / 268435456) % 4 == 1 then B else A := by
    have hls14 : ls[14]'(by omega) = (code / 268435456) % 4 := by
      have := digits4_getElem 15 code 14 (by omega)
      simpa [ls, show (4 : ℕ) ^ 14 = 268435456 by rfl] using this
    have hlt14 : ls[14]'(by omega) < 2 := hlt2 _ (List.getElem_mem _)
    by_cases h14 : ((code / 268435456) % 4 == 1) = true
    · simp only [h14, ↓reduceIte]
      have hl14 : ls[14]'(by omega) = 1 := by rw [hls14]; simpa using h14
      have hl1 : ls[ls.idxOf 1]'(by omega) = 1 := List.getElem_idxOf (by omega)
      rw [hB_eq]
      exact (digitalType_getElem_eq_iff htype hlen_eq (by rw [hds_len]; omega) (by rw [hds_len]; omega)).mpr (hl14.trans hl1.symm)
    · simp only [h14, Bool.false_eq_true, ↓reduceIte]
      have hl14 : ls[14]'(by omega) = 0 := by
        have hne1 : (code / 268435456) % 4 ≠ 1 := by simpa using h14
        omega
      rw [hA_eq]
      exact (digitalType_getElem_eq_iff htype hlen_eq (by rw [hds_len]; omega) (by rw [hds_len]; omega)).mpr (hl14.trans h0_eq.symm)
  have hu_odd_5 : (ds[14]'(by omega)) = 1 ∨ (ds[14]'(by omega)) = 3 ∨
      (ds[14]'(by omega)) = 7 ∨ (ds[14]'(by omega)) = 9 := by
    have h2 : ¬(2 ∣ q) := fun hd => by rcases hprime.eq_one_or_self_of_dvd 2 hd with h | h <;> omega
    have h5 : ¬(5 ∣ q) := fun hd => by rcases hprime.eq_one_or_self_of_dvd 5 hd with h | h <;> omega
    have hdlt : ds[14]'(by omega) < 10 :=
      Nat.digits_lt_base (by norm_num) (List.mem_reverse.mp (List.getElem_mem _))
    omega
  have hmem_pairs : (A, B) ∈ (if (code / 268435456) % 4 == 1 then validPairs1 else validPairs0) := by
    rw [hlast_digit] at hu_odd_5
    by_cases h14 : ((code / 268435456) % 4 == 1) = true
    · simp only [h14, ↓reduceIte] at hu_odd_5 ⊢
      exact mem_validPairs1 hA_ne0 hA_lt hu_odd_5 hAB_ne
    · simp only [h14, Bool.false_eq_true, ↓reduceIte] at hu_odd_5 ⊢
      exact mem_validPairs0 hu_odd_5 hB_lt hAB_ne
  obtain ⟨d, hd1, hdv, hdd⟩ := hdivs A B hmem_pairs
  rw [← hq_eq] at hdv hdd
  rcases hprime.eq_one_or_self_of_dvd d hdd with h | h <;> omega

/-! ### Part 8: Master upper bound theorem -/

theorem primeTypeCount_15_le_of_certs
    (s2 : ℕ → ℕ → ℕ)
    (hs2_00 : s2 0 0 = 1) (hs2_0s : ∀ k, s2 0 (k + 1) = 0) (hs2_s0 : ∀ n, s2 (n + 1) 0 = 0)
    (hs2_rec : ∀ n < 15, ∀ k < 16, s2 (n + 1) (k + 1) = (k + 1) * s2 n (k + 1) + s2 n k)
    (hs2_sum : ∑ k ∈ Finset.Icc 1 10, s2 15 k = 1381367941)
    (m3 : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hm3_00 : m3 0 0 0 0 = 1)
    (hm3_0ne : ∀ a0 a1 a2, a0 + a1 + a2 ≤ 5 → ¬(a0 = 0 ∧ a1 = 0 ∧ a2 = 0) → m3 0 a0 a1 a2 = 0)
    (hm3_rec : ∀ n < 15, ∀ a0 a1 a2, a0 + a1 + a2 ≤ 5 →
      m3 (n + 1) a0 a1 a2 =
        (if 1 ≤ a1 then m3 n a0 (a1 - 1) a2 else 0) +
        (if 1 ≤ a1 then (a0 + 1) * m3 n (a0 + 1) (a1 - 1) a2 else 0) +
        (if 1 ≤ a2 then (a1 + 1) * m3 n a0 (a1 + 1) (a2 - 1) else 0) +
        (if 1 ≤ a0 then (a2 + 1) * m3 n (a0 - 1) a1 (a2 + 1) else 0))
    (hm3_sum : ∑ a0 ∈ Finset.Icc 1 5, m3 15 a0 0 0 = 3068521)
    (extraAll : List (ℕ × ℕ)) (phobAll : List (ℕ × List ℕ))
    (hex_len : extraAll.length = 4349) (hph_len : phobAll.length = 366)
    (hex_nodup : (extraAll.map Prod.fst).Nodup) (hph_nodup : (phobAll.map Prod.fst).Nodup)
    (hex_ok : ∀ item ∈ extraAll, checkExtraItem item = true)
    (hph_ok : ∀ item ∈ phobAll, checkPhobItem item = true) :
    primeTypeCount 15 ≤ 1378294705 := by
  obtain ⟨n15, hn15⟩ : ∃ n : ℕ, n = 15 := ⟨15, rfl⟩
  let Im : Finset (List ℕ) :=
    ((Finset.Ico (10 ^ 14) (10 ^ 15)).filter Nat.Prime).image digitalType
  let Dextra : Finset (List ℕ) := ((extraAll.map Prod.fst).map typeOfCode).toFinset
  let Dphob : Finset (List ℕ) := ((phobAll.map Prod.fst).map typeOfCode).toFinset
  have hIm_sub : Im ⊆ USet n15 := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨q, hq, heq⟩
    rw [← heq]
    exact digitalType_mem_USet hn15 (Finset.mem_filter.mp hq).1
  have hDe_sub : Dextra ⊆ USet n15 := by
    intro t ht
    rcases List.mem_map.mp (List.mem_toFinset.mp ht) with ⟨c, _, heq⟩
    rw [← heq]
    exact typeOfCode_mem_USet hn15 c
  have hDp_sub : Dphob ⊆ USet n15 := by
    intro t ht
    rcases List.mem_map.mp (List.mem_toFinset.mp ht) with ⟨c, _, heq⟩
    rw [← heq]
    exact typeOfCode_mem_USet hn15 c
  have hU_card : (USet n15).card = 1381367941 := by
    rw [USet_card_of_s2 n15 s2 (fipSet_card_eq_of_rec s2 hs2_00 hs2_0s hs2_s0 hs2_rec n15 (by omega)), hn15, hs2_sum]
  have hD3_card : (D3Set n15).card = 3068521 := by
    rw [D3Set_card_of_m3 n15 m3 (fun a0 ha0 => fipMod3_card_eq_of_rec m3 hm3_00 hm3_0ne hm3_rec n15 (by omega) a0 0 0 (by omega)), hn15, hm3_sum]
  have hDe_card : Dextra.card = 4349 := by
    have hnd : ((extraAll.map Prod.fst).map typeOfCode).Nodup := by
      refine List.Nodup.map_on ?_ hex_nodup
      intro c1 hc1 c2 hc2 heq
      rcases List.mem_map.mp hc1 with ⟨⟨c1', p1⟩, hm1, rfl⟩
      rcases List.mem_map.mp hc2 with ⟨⟨c2', p2⟩, hm2, rfl⟩
      exact typeOfCode_inj (checkExtraItem_props (hex_ok _ hm1)).2.1
        (checkExtraItem_props (hex_ok _ hm2)).2.1 heq
    rw [List.toFinset_card_of_nodup hnd, List.length_map, List.length_map, hex_len]
  have hDp_card : Dphob.card = 366 := by
    have hnd : ((phobAll.map Prod.fst).map typeOfCode).Nodup := by
      refine List.Nodup.map_on ?_ hph_nodup
      intro c1 hc1 c2 hc2 heq
      rcases List.mem_map.mp hc1 with ⟨⟨c1', d1⟩, hm1, rfl⟩
      rcases List.mem_map.mp hc2 with ⟨⟨c2', d2⟩, hm2, rfl⟩
      exact typeOfCode_inj (checkPhobItem_props (hph_ok _ hm1)).1
        (checkPhobItem_props (hph_ok _ hm2)).1 heq
    rw [List.toFinset_card_of_nodup hnd, List.length_map, List.length_map, hph_len]
  have hd_Im_D3 : Disjoint Im (D3Set n15) := Finset.disjoint_left.mpr fun t ht1 ht2 => by
    rcases Finset.mem_image.mp ht1 with ⟨q, hq, heq⟩
    rw [← heq] at ht2
    exact not_prime_of_mem_D3Set (Finset.mem_filter.mp hq).1 ht2 (Finset.mem_filter.mp hq).2
  have hd_Im_De : Disjoint Im Dextra := Finset.disjoint_left.mpr fun t ht1 ht2 => by
    rcases Finset.mem_image.mp ht1 with ⟨q, hq, heq1⟩
    rcases List.mem_map.mp (List.mem_toFinset.mp ht2) with ⟨c, hc, heq2⟩
    rcases List.mem_map.mp hc with ⟨⟨c', p⟩, hmem, rfl⟩
    exact not_prime_of_extra (Finset.mem_filter.mp hq).1 (hex_ok _ hmem) (heq1.trans heq2.symm) (Finset.mem_filter.mp hq).2
  have hd_Im_Dp : Disjoint Im Dphob := Finset.disjoint_left.mpr fun t ht1 ht2 => by
    rcases Finset.mem_image.mp ht1 with ⟨q, hq, heq1⟩
    rcases List.mem_map.mp (List.mem_toFinset.mp ht2) with ⟨c, hc, heq2⟩
    rcases List.mem_map.mp hc with ⟨⟨c', divs⟩, hmem, rfl⟩
    exact not_prime_of_phob (Finset.mem_filter.mp hq).1 (hph_ok _ hmem) (heq1.trans heq2.symm) (Finset.mem_filter.mp hq).2
  have hd_D3_De : Disjoint (D3Set n15) Dextra := Finset.disjoint_right.mpr fun t ht2 ht1 => by
    rcases List.mem_map.mp (List.mem_toFinset.mp ht2) with ⟨c, hc, heq⟩
    rcases List.mem_map.mp hc with ⟨⟨c', p⟩, hmem, rfl⟩
    rw [← heq] at ht1
    exact (checkExtraItem_props (hex_ok _ hmem)).2.2.2 n15 ht1
  have hd_D3_Dp : Disjoint (D3Set n15) Dphob := Finset.disjoint_right.mpr fun t ht2 ht1 => by
    rcases List.mem_map.mp (List.mem_toFinset.mp ht2) with ⟨c, hc, heq⟩
    rcases List.mem_map.mp hc with ⟨⟨c', divs⟩, hmem, rfl⟩
    rw [← heq] at ht1
    exact (checkPhobItem_props (hph_ok _ hmem)).2.2.2.1 n15 ht1
  have hd_De_Dp : Disjoint Dextra Dphob := Finset.disjoint_left.mpr fun t ht1 ht2 => by
    rcases List.mem_map.mp (List.mem_toFinset.mp ht1) with ⟨c1, hc1, heq1⟩
    rcases List.mem_map.mp hc1 with ⟨⟨c1', p⟩, hm1, rfl⟩
    rcases List.mem_map.mp (List.mem_toFinset.mp ht2) with ⟨c2, hc2, heq2⟩
    rcases List.mem_map.mp hc2 with ⟨⟨c2', divs⟩, hm2, rfl⟩
    have hpe := checkExtraItem_props (hex_ok _ hm1)
    have hpp := checkPhobItem_props (hph_ok _ hm2)
    have hceq : c1' = c2' := typeOfCode_inj hpe.2.1 hpp.1 (heq1.trans heq2.symm)
    subst hceq
    exact hpp.2.2.2.2.1 p hpe.1 ⟨hpe.2.2.1 0 (by omega), hpe.2.2.1 1 (by omega)⟩
  have hsub : Im ∪ D3Set n15 ∪ Dextra ∪ Dphob ⊆ USet n15 :=
    Finset.union_subset (Finset.union_subset (Finset.union_subset hIm_sub (D3Set_sub_USet n15)) hDe_sub) hDp_sub
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd_Im_Dp, hd_D3_Dp⟩, hd_De_Dp⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd_Im_De, hd_D3_De⟩),
      Finset.card_union_of_disjoint hd_Im_D3, hU_card, hD3_card, hDe_card, hDp_card] at hle
  change Im.card ≤ 1378294705
  omega
/-! ### Part 9: Verified finite certificates and final disproof -/

def s2Const : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | 1, 1 => 1
  | 2, 1 => 1
  | 2, 2 => 1
  | 3, 1 => 1
  | 3, 2 => 3
  | 3, 3 => 1
  | 4, 1 => 1
  | 4, 2 => 7
  | 4, 3 => 6
  | 4, 4 => 1
  | 5, 1 => 1
  | 5, 2 => 15
  | 5, 3 => 25
  | 5, 4 => 10
  | 5, 5 => 1
  | 6, 1 => 1
  | 6, 2 => 31
  | 6, 3 => 90
  | 6, 4 => 65
  | 6, 5 => 15
  | 6, 6 => 1
  | 7, 1 => 1
  | 7, 2 => 63
  | 7, 3 => 301
  | 7, 4 => 350
  | 7, 5 => 140
  | 7, 6 => 21
  | 7, 7 => 1
  | 8, 1 => 1
  | 8, 2 => 127
  | 8, 3 => 966
  | 8, 4 => 1701
  | 8, 5 => 1050
  | 8, 6 => 266
  | 8, 7 => 28
  | 8, 8 => 1
  | 9, 1 => 1
  | 9, 2 => 255
  | 9, 3 => 3025
  | 9, 4 => 7770
  | 9, 5 => 6951
  | 9, 6 => 2646
  | 9, 7 => 462
  | 9, 8 => 36
  | 9, 9 => 1
  | 10, 1 => 1
  | 10, 2 => 511
  | 10, 3 => 9330
  | 10, 4 => 34105
  | 10, 5 => 42525
  | 10, 6 => 22827
  | 10, 7 => 5880
  | 10, 8 => 750
  | 10, 9 => 45
  | 10, 10 => 1
  | 11, 1 => 1
  | 11, 2 => 1023
  | 11, 3 => 28501
  | 11, 4 => 145750
  | 11, 5 => 246730
  | 11, 6 => 179487
  | 11, 7 => 63987
  | 11, 8 => 11880
  | 11, 9 => 1155
  | 11, 10 => 55
  | 11, 11 => 1
  | 12, 1 => 1
  | 12, 2 => 2047
  | 12, 3 => 86526
  | 12, 4 => 611501
  | 12, 5 => 1379400
  | 12, 6 => 1323652
  | 12, 7 => 627396
  | 12, 8 => 159027
  | 12, 9 => 22275
  | 12, 10 => 1705
  | 12, 11 => 66
  | 12, 12 => 1
  | 13, 1 => 1
  | 13, 2 => 4095
  | 13, 3 => 261625
  | 13, 4 => 2532530
  | 13, 5 => 7508501
  | 13, 6 => 9321312
  | 13, 7 => 5715424
  | 13, 8 => 1899612
  | 13, 9 => 359502
  | 13, 10 => 39325
  | 13, 11 => 2431
  | 13, 12 => 78
  | 13, 13 => 1
  | 14, 1 => 1
  | 14, 2 => 8191
  | 14, 3 => 788970
  | 14, 4 => 10391745
  | 14, 5 => 40075035
  | 14, 6 => 63436373
  | 14, 7 => 49329280
  | 14, 8 => 20912320
  | 14, 9 => 5135130
  | 14, 10 => 752752
  | 14, 11 => 66066
  | 14, 12 => 3367
  | 14, 13 => 91
  | 14, 14 => 1
  | 15, 1 => 1
  | 15, 2 => 16383
  | 15, 3 => 2375101
  | 15, 4 => 42355950
  | 15, 5 => 210766920
  | 15, 6 => 420693273
  | 15, 7 => 408741333
  | 15, 8 => 216627840
  | 15, 9 => 67128490
  | 15, 10 => 12662650
  | 15, 11 => 1479478
  | 15, 12 => 106470
  | 15, 13 => 4550
  | 15, 14 => 105
  | 15, 15 => 1
  | _, _ => 0

private def checkS2RecB : Bool :=
  (List.range 15).all fun n =>
    (List.range 16).all fun k =>
      s2Const (n + 1) (k + 1) == (k + 1) * s2Const n (k + 1) + s2Const n k

private lemma checkS2RecB_ok : checkS2RecB = true := by rfl

private lemma s2Const_rec : ∀ n < 15, ∀ k < 16,
    s2Const (n + 1) (k + 1) = (k + 1) * s2Const n (k + 1) + s2Const n k := by
  intro n hn k hk
  have h1 := List.all_eq_true.mp checkS2RecB_ok n (List.mem_range.mpr hn)
  have h2 := List.all_eq_true.mp h1 k (List.mem_range.mpr hk)
  simpa [beq_iff_eq] using h2

private lemma s2Const_sum : ∑ k ∈ Finset.Icc 1 10, s2Const 15 k = 1381367941 := by decide

def m3Const : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, 0, 0, 0 => 1
  | 1, 0, 1, 0 => 1
  | 2, 0, 0, 1 => 1
  | 2, 0, 2, 0 => 1
  | 3, 0, 1, 1 => 3
  | 3, 0, 3, 0 => 1
  | 3, 1, 0, 0 => 1
  | 4, 0, 0, 2 => 3
  | 4, 0, 1, 0 => 1
  | 4, 0, 2, 1 => 6
  | 4, 0, 4, 0 => 1
  | 4, 1, 1, 0 => 4
  | 5, 0, 0, 1 => 1
  | 5, 0, 1, 2 => 15
  | 5, 0, 2, 0 => 5
  | 5, 0, 3, 1 => 10
  | 5, 0, 5, 0 => 1
  | 5, 1, 0, 1 => 10
  | 5, 1, 2, 0 => 10
  | 6, 0, 0, 3 => 15
  | 6, 0, 1, 1 => 21
  | 6, 0, 2, 2 => 45
  | 6, 0, 3, 0 => 15
  | 6, 0, 4, 1 => 15
  | 6, 1, 0, 0 => 1
  | 6, 1, 1, 1 => 60
  | 6, 1, 3, 0 => 20
  | 6, 2, 0, 0 => 10
  | 7, 0, 0, 2 => 21
  | 7, 0, 1, 0 => 1
  | 7, 0, 1, 3 => 105
  | 7, 0, 2, 1 => 126
  | 7, 0, 3, 2 => 105
  | 7, 0, 4, 0 => 35
  | 7, 1, 0, 2 => 105
  | 7, 1, 1, 0 => 42
  | 7, 1, 2, 1 => 210
  | 7, 1, 4, 0 => 35
  | 7, 2, 1, 0 => 70
  | 8, 0, 0, 1 => 1
  | 8, 0, 0, 4 => 105
  | 8, 0, 1, 2 => 378
  | 8, 0, 2, 0 => 43
  | 8, 0, 2, 3 => 420
  | 8, 0, 3, 1 => 476
  | 8, 0, 5, 0 => 70
  | 8, 1, 0, 1 => 84
  | 8, 1, 1, 2 => 840
  | 8, 1, 2, 0 => 308
  | 8, 1, 3, 1 => 560
  | 8, 2, 0, 1 => 280
  | 8, 2, 2, 0 => 280
  | 9, 0, 0, 3 => 378
  | 9, 0, 1, 1 => 171
  | 9, 0, 1, 4 => 945
  | 9, 0, 2, 2 => 2646
  | 9, 0, 3, 0 => 351
  | 9, 0, 4, 1 => 1386
  | 9, 1, 0, 0 => 1
  | 9, 1, 0, 3 => 1260
  | 9, 1, 1, 1 => 2016
  | 9, 1, 2, 2 => 3780
  | 9, 1, 3, 0 => 1344
  | 9, 2, 0, 0 => 84
  | 9, 2, 1, 1 => 2520
  | 9, 2, 3, 0 => 840
  | 9, 3, 0, 0 => 280
  | 10, 0, 0, 2 => 171
  | 10, 0, 0, 5 => 945
  | 10, 0, 1, 0 => 1
  | 10, 0, 1, 3 => 6930
  | 10, 0, 2, 1 => 3240
  | 10, 0, 3, 2 => 11970
  | 10, 0, 4, 0 => 1695
  | 10, 1, 0, 2 => 3150
  | 10, 1, 1, 0 => 340
  | 10, 1, 1, 3 => 12600
  | 10, 1, 2, 1 => 16380
  | 10, 1, 4, 0 => 4410
  | 10, 2, 0, 2 => 6300
  | 10, 2, 1, 0 => 2940
  | 10, 2, 2, 1 => 12600
  | 10, 3, 1, 0 => 2800
  | 11, 0, 0, 1 => 1
  | 11, 0, 0, 4 => 6930
  | 11, 0, 1, 2 => 9801
  | 11, 0, 2, 0 => 341
  | 11, 0, 2, 3 => 55440
  | 11, 0, 3, 1 => 26400
  | 11, 0, 5, 0 => 6105
  | 11, 1, 0, 1 => 682
  | 11, 1, 0, 4 => 17325
  | 11, 1, 1, 2 => 69300
  | 11, 1, 2, 0 => 9460
  | 11, 1, 3, 1 => 83160
  | 11, 2, 0, 1 => 9240
  | 11, 2, 1, 2 => 69300
  | 11, 2, 2, 0 => 27720
  | 11, 3, 0, 1 => 15400
  | 11, 3, 2, 0 => 15400
  | 12, 0, 0, 3 => 9801
  | 12, 0, 1, 1 => 1365
  | 12, 0, 1, 4 => 135135
  | 12, 0, 2, 2 => 158301
  | 12, 0, 3, 0 => 9801
  | 12, 0, 4, 1 => 140085
  | 12, 1, 0, 0 => 1
  | 12, 1, 0, 3 => 97020
  | 12, 1, 1, 1 => 57684
  | 12, 1, 2, 2 => 623700
  | 12, 1, 3, 0 => 91300
  | 12, 2, 0, 0 => 682
  | 12, 2, 0, 3 => 138600
  | 12, 2, 1, 1 => 249480
  | 12, 2, 3, 0 => 157080
  | 12, 3, 0, 0 => 9240
  | 12, 3, 1, 1 => 184800
  | 12, 4, 0, 0 => 15400
  | 13, 0, 0, 2 => 1365
  | 13, 0, 0, 5 => 135135
  | 13, 0, 1, 0 => 1
  | 13, 0, 1, 3 => 423423
  | 13, 0, 2, 1 => 88452
  | 13, 0, 3, 2 => 1342341
  | 13, 0, 4, 0 => 101101
  | 13, 1, 0, 2 => 87087
  | 13, 1, 1, 0 => 2730
  | 13, 1, 1, 3 => 2162160
  | 13, 1, 2, 1 => 1147146
  | 13, 1, 4, 0 => 545545
  | 13, 2, 0, 2 => 540540
  | 13, 2, 1, 0 => 86086
  | 13, 2, 2, 1 => 2522520
  | 13, 3, 0, 2 => 600600
  | 13, 3, 1, 0 => 320320
  | 13, 4, 1, 0 => 200200
  | 14, 0, 0, 1 => 1
  | 14, 0, 0, 4 => 423423
  | 14, 0, 1, 2 => 265356
  | 14, 0, 2, 0 => 2731
  | 14, 0, 2, 3 => 6612606
  | 14, 0, 3, 1 => 1640002
  | 14, 0, 5, 0 => 646646
  | 14, 1, 0, 1 => 5460
  | 14, 1, 0, 4 => 2837835
  | 14, 1, 1, 2 => 4732728
  | 14, 1, 2, 0 => 263354
  | 14, 1, 3, 1 => 11059048
  | 14, 2, 0, 1 => 260260
  | 14, 2, 1, 2 => 13873860
  | 14, 2, 2, 0 => 2194192
  | 14, 3, 0, 1 => 1401400
  | 14, 3, 2, 0 => 3643640
  | 14, 4, 0, 1 => 1401400
  | 15, 0, 0, 3 => 265356
  | 15, 0, 1, 1 => 10923
  | 15, 0, 1, 4 => 16486470
  | 15, 0, 2, 2 => 9918090
  | 15, 0, 3, 0 => 266085
  | 15, 0, 4, 1 => 15932280
  | 15, 1, 0, 0 => 1
  | 15, 1, 0, 3 => 6426420
  | 15, 1, 1, 1 => 1583400
  | 15, 1, 2, 2 => 85495410
  | 15, 1, 3, 0 => 6291740
  | 15, 2, 0, 0 => 5460
  | 15, 2, 0, 3 => 25225200
  | 15, 2, 1, 1 => 18318300
  | 15, 2, 3, 0 => 24184160
  | 15, 3, 0, 0 => 260260
  | 15, 3, 1, 1 => 42042000
  | 15, 4, 0, 0 => 1401400
  | 15, 5, 0, 0 => 1401400
  | _, _, _, _ => 0

private def checkM3RecB : Bool :=
  (List.range 15).all fun n =>
    (List.range 6).all fun a0 =>
      (List.range 6).all fun a1 =>
        (List.range 6).all fun a2 =>
          if 5 < a0 + a1 + a2 then true
          else
            let t1 := if 1 ≤ a1 then m3Const n a0 (a1 - 1) a2 else 0
            let t2 := if 1 ≤ a1 then (a0 + 1) * m3Const n (a0 + 1) (a1 - 1) a2 else 0
            let t3 := if 1 ≤ a2 then (a1 + 1) * m3Const n a0 (a1 + 1) (a2 - 1) else 0
            let t4 := if 1 ≤ a0 then (a2 + 1) * m3Const n (a0 - 1) a1 (a2 + 1) else 0
            m3Const (n + 1) a0 a1 a2 == t1 + t2 + t3 + t4

private lemma checkM3RecB_ok : checkM3RecB = true := by rfl

private lemma m3Const_rec : ∀ n < 15, ∀ a0 a1 a2, a0 + a1 + a2 ≤ 5 →
    m3Const (n + 1) a0 a1 a2 =
      (if 1 ≤ a1 then m3Const n a0 (a1 - 1) a2 else 0) +
      (if 1 ≤ a1 then (a0 + 1) * m3Const n (a0 + 1) (a1 - 1) a2 else 0) +
      (if 1 ≤ a2 then (a1 + 1) * m3Const n a0 (a1 + 1) (a2 - 1) else 0) +
      (if 1 ≤ a0 then (a2 + 1) * m3Const n (a0 - 1) a1 (a2 + 1) else 0) := by
  intro n hn a0 a1 a2 hsum
  have h1 := List.all_eq_true.mp checkM3RecB_ok n (List.mem_range.mpr hn)
  have h2 := List.all_eq_true.mp h1 a0 (List.mem_range.mpr (by omega))
  have h3 := List.all_eq_true.mp h2 a1 (List.mem_range.mpr (by omega))
  have h4 := List.all_eq_true.mp h3 a2 (List.mem_range.mpr (by omega))
  simp only [show ¬(5 < a0 + a1 + a2) by omega, ↓reduceIte, beq_iff_eq] at h4
  exact h4

private lemma m3Const_0ne : ∀ a0 a1 a2, a0 + a1 + a2 ≤ 5 → ¬(a0 = 0 ∧ a1 = 0 ∧ a2 = 0) →
    m3Const 0 a0 a1 a2 = 0 := by
  intro a0 a1 a2 hsum hne
  have h0 : a0 < 6 := by omega
  have h1 : a1 < 6 := by omega
  have h2 : a2 < 6 := by omega
  interval_cases a0 <;> interval_cases a1 <;> interval_cases a2 <;> (try exact absurd ⟨rfl, rfl, rfl⟩ hne) <;> rfl

private lemma m3Const_sum : ∑ a0 ∈ Finset.Icc 1 5, m3Const 15 a0 0 0 = 3068521 := by decide

def extraGrp0 : List (List (Nat × Nat)) := [
  [(1364,41),(5204,31),(5456,41),(17732,41),(20548,31),(20816,31),(21824,41),(66580,31),(66836,41),(70928,41),(82192,31),(83204,41),(83264,31),(87296,41),(262484,31),(263252,41),(266320,31),(267344,41),(279620,41),(283712,41),(283924,31),(328724,41),(328768,31),(332816,41),(333056,31),(345092,41),(348244,31),(349184,41),(614564,31),(675940,31),(1048916,41),(1049668,31),(1049936,31),(1053008,41),(1053956,31),(1065280,31),(1065284,41),(1069376,41),(1114388,41),(1118276,31),(1118480,41),(1130756,41),(1131860,31),(1134848,41),(1135696,31),(1214052,31),(1215124,31),(1310804,41),(1314896,41),(1315072,31),(1327172,41),(1331264,41),(1332224,31),(1376276,41),(1377364,31),(1380368,41),(1381652,31),(1392644,41),(1392976,31),(1396736,41),(1396996,31),(1398100,41),(1403556,41),(1419924,41),(1469028,41),(1485396,41),(1665444,41),(1681812,41),(1705060,31),(1706132,31),(1709348,31),(1714708,31),(1730916,41)],
  [(1747284,41),(2181796,31),(2197140,31),(2451108,41),(2458256,31),(2467476,41),(2516580,41),(2532948,41),(2688148,31),(2696724,31),(2703760,31),(2712068,31),(2712996,41),(2729364,41),(2778468,41),(2794836,41),(4195664,41),(4198672,31),(4199744,31),(4212032,41),(4215824,31),(4261120,31),(4261136,41),(4265044,41),(4277504,41),(4280596,31),(4281412,41),(4281668,31),(4362788,31),(4364932,31),(4457492,31),(4457552,41),(4472836,31),(4473104,31),(4473920,41),(4478228,41),(4523024,41),(4527172,31),(4527440,31),(4539392,41),(4542784,31),(4855940,31),(4856208,31),(4860496,31),(5243216,41),(5248340,31),(5259584,41),(5260288,31),(5263684,31),(5308688,41),(5309716,31),(5312596,41),(5325056,41),(5328896,31),(5328964,41),(5505104,41),(5509456,31),(5521472,41),(5525780,41),(5526608,31),(5570564,31),(5570576,41),(5571904,31),(5586944,41),(5587984,31),(5588308,41),(5591380,31),(5592400,41),(5612196,31),(5614224,41),(5673572,31),(5679696,41),(5857700,31)],
  [(5876112,41),(5919076,31),(5941584,41),(6298276,31),(6328964,31),(6572708,31),(6588052,31),(6656660,31),(6661776,41),(6709924,31),(6727248,41),(6820240,31),(6824528,31),(6837392,31),(6858832,31),(6902164,31),(6906452,31),(6923664,41),(6984356,31),(6989136,41),(8049636,31),(8295140,31),(8479268,31),(8481412,31),(8542788,31),(8727184,31),(8788560,31),(9442724,31),(9447012,31),(9448084,31),(9570836,31),(9783972,41),(9785764,31),(9790052,31),(9800340,41),(9804432,41),(9833024,31),(9849444,41),(9865812,41),(9869904,41),(9995876,31),(10045860,41),(10062228,41),(10064484,31),(10066320,41),(10111332,41),(10127700,41),(10131792,41),(10134164,31),(10491476,31),(10506820,31),(10552852,31),(10752592,31),(10783060,31),(10786896,31),(10815040,31),(10831524,41),(10834516,31),(10847892,41),(10848272,31),(10851984,41),(10896996,41),(10913364,41),(10917456,41),(10920276,31),(11093412,41),(11100836,31),(11109780,41),(11113872,41),(11158884,41),(11162212,31),(11175252,41),(11179344,41)],
  [(12411620,31),(12415908,31),(16343972,31),(16405348,31),(16778564,41),(16782656,41),(16794688,31),(16798976,31),(16844036,41),(16844116,31),(16848128,41),(16863296,31),(17040452,41),(17040644,31),(17044480,31),(17044544,41),(17056084,41),(17060176,41),(17104964,31),(17105924,41),(17110016,41),(17121556,41),(17122384,31),(17125648,41),(17126404,31),(17126672,31),(17451152,31),(17459728,31),(17826116,41),(17829968,31),(17830208,41),(17843284,31),(17847572,31),(17891344,31),(17891588,41),(17892416,31),(17895680,41),(17908820,41),(17911892,31),(17912912,41),(18088004,41),(18092096,41),(18093076,31),(18108688,31),(18109760,31),(18153476,41),(18157568,41),(18158932,41),(18164388,41),(18171136,31),(18175300,41),(18197124,41),(18229860,41),(18262596,41),(18426276,41),(18459012,41),(18491748,41),(18524484,41),(19211940,41),(19244676,41),(19277412,41),(19310148,41),(19423760,31),(19424832,31),(19441984,31),(19473828,41),(19506564,41),(19539300,41),(19572036,41),(20972864,41),(20993092,31),(20993360,31),(21037316,31)],
  [(21038336,41),(21041152,31),(21042244,41),(21054736,31),(21234752,41),(21235028,31),(21238864,31),(21239060,41),(21250372,31),(21250384,41),(21255428,41),(21300224,41),(21315584,31),(21315856,41),(21320788,31),(21569956,31),(21587108,31),(21648484,31),(21649556,31),(22020416,41),(22036484,31),(22037824,31),(22085888,41),(22089748,31),(22089796,41),(22090820,31),(22103120,41),(22106432,31),(22282256,31),(22282304,41),(22286612,41),(22287616,31),(22302980,41),(22347776,41),(22348100,31),(22349140,41),(22351936,31),(22353232,41),(22364180,31),(22365508,41),(22365520,31),(22369540,31),(22369600,41),(22448784,31),(22456896,41),(22569124,31),(22691876,31),(22694020,31),(22694288,31),(22702596,31),(22718784,41),(23430800,31),(23504448,41),(23658884,31),(23676304,31),(23684612,31),(23701764,31),(23766336,41),(25193104,31),(25315856,31),(25429412,31),(25502308,31),(25515172,31),(25536612,31),(26290832,31),(26352208,31),(26544804,41),(26577540,41),(26610276,41),(26626640,31),(26630660,31),(26643012,41),(26647104,41)],
  [(26806692,41),(26839428,41),(26839696,31),(26872164,41),(26904900,41),(26908992,41),(27280960,31),(27298112,31),(27349568,31),(27435328,31),(27591236,31),(27592356,41),(27608656,31),(27612676,31),(27625092,41),(27625540,31),(27625808,31),(27629828,31),(27657828,41),(27690564,41),(27694656,41),(27698436,31),(27854244,41),(27886980,41),(27919716,41),(27937424,31),(27952452,41),(27956544,41),(32198544,31),(33180560,31),(33621652,31),(33917072,31),(33925648,31),(34170884,31),(34171152,31),(34636900,31),(34637972,31),(34641188,31),(34646548,31),(34705508,31),(34775188,31),(34908736,31),(34941588,41),(34957956,41),(35007060,41),(35023428,41),(35137556,31),(35154240,31),(35203476,41),(35219844,41),(35268948,41),(35285316,41),(35741860,31),(35803236,31),(35989140,41),(36005508,41),(36054612,41),(36070980,41),(36251028,41),(36267396,41),(36316500,41),(36332868,41),(37770896,31),(37787780,31),(37788048,31),(37792336,31),(38012564,31),(38027908,31),(38114404,31),(38115476,31),(38168740,31),(38184084,31),(38283344,31)],
  [(38365268,31),(38443172,31),(38771940,31),(39125636,31),(39135888,41),(39143056,31),(39157796,31),(39159940,31),(39160208,31),(39168516,31),(39201360,41),(39217728,41),(39332096,31),(39397776,41),(39414020,31),(39463248,41),(39479616,41),(39981092,31),(39983236,31),(39983504,31),(40132772,31),(40183440,41),(40248912,41),(40255524,31),(40257668,31),(40257936,31),(40265280,41),(40266244,31),(40445328,41),(40510800,41),(40527168,41),(40536656,31),(40540676,31),(41965636,31),(41965904,31),(42027280,31),(42207572,31),(42211408,31),(42293332,31),(42344788,31),(42361940,31),(42559652,31),(42574996,31),(42621028,31),(42636372,31),(43010368,31),(43063364,31),(43130900,31),(43131972,31),(43132240,31),(43147584,31),(43260160,31),(43322004,41),(43326096,41),(43338064,31),(43338372,41),(43342084,31),(43387476,41),(43391568,41),(43393088,31),(43403844,41),(43407936,41),(43410692,31),(43583892,41),(43587984,41),(43600260,41),(43649364,41),(43653456,41),(43665732,41),(43669824,41),(43679764,31),(43680836,31),(43681104,31)],
  [(43685124,31),(44369556,41),(44373648,41),(44385924,41),(44403344,31),(44435028,41),(44439120,41),(44451396,41),(44455488,41),(44585060,31),(44631444,41),(44635536,41),(44646436,31),(44647812,41),(44648848,31),(44657156,31),(44696916,41),(44701008,41),(44713284,41),(44717376,41),(49646480,31),(49663632,31),(55237860,31),(59604132,31),(61701636,31),(63532196,31),(63593572,31),(65375888,31),(65621392,31),(65629700,31),(67110164,41),(67114256,41),(67125332,31),(67126532,41),(67130624,41),(67130692,31),(67178752,31),(67195904,31),(67372052,41),(67375124,31),(67376144,41),(67376464,31),(67388420,41),(67392512,41),(67437572,31),(67440980,41),(67453184,31),(67457348,41),(67458388,31),(67479204,31),(67540580,31),(67541652,31),(67724708,31),(67786084,31),(67787156,31),(67791444,31),(68157716,41),(68161808,41),(68162576,31),(68174084,31),(68177920,31),(68178176,41),(68224336,41),(68227348,31),(68228420,31),(68240704,41),(68244500,31),(68419588,31),(68419604,41),(68419856,31),(68423696,41),(68435972,41),(68440064,41)],
  [(68441428,41),(68446884,41),(68461220,31),(68463252,41),(68486224,41),(68489536,31),(68501780,31),(68502592,41),(68505616,31),(68506688,31),(68506900,41),(68577828,41),(68583972,31),(68586116,31),(68594196,41),(68706724,31),(68708772,41),(68725140,41),(68829476,31),(68831620,31),(68839716,41),(68856084,41),(69494436,41),(69505684,31),(69510804,41),(69568132,31),(69625380,41),(69641748,41),(69755476,31),(69756324,41),(69772692,41),(69804608,31),(69838912,31),(69887268,41),(69903636,41),(71303188,31),(71304260,31),(71304464,41),(71308372,41),(71319872,31),(71320832,41),(71324740,41),(71373136,31),(71373844,41),(71390212,41),(71390288,31),(71468644,31),(71469716,31),(71565376,31),(71566352,41),(71569664,31),(71582720,41),(71582980,31),(71631188,41),(71631956,31),(71635280,41),(71647300,31),(71647556,41),(71647568,31),(71651588,31),(71651648,41),(71959652,31),(71960724,31),(71969300,31),(72352016,41),(72355924,41),(72368384,41),(72368468,31),(72372292,41),(72372304,31),(72421396,41),(72434752,31),(72437764,41)],
  [(72439040,31),(72613904,41),(72613972,31),(72618260,31),(72630272,41),(72631636,41),(72635728,41),(72657552,41),(72680708,31),(72684544,31),(72697108,41),(72701200,41),(72788496,41),(72919440,41),(73050384,41),(73433748,31),(73705104,41),(73836048,41),(73924756,31),(73933332,31),(73934404,31),(73966992,41),(73967636,31),(74097936,41),(75647572,31),(75826340,31),(75834916,31),(75897364,31),(76562852,31),(76808356,31),(76816932,31),(76819076,31),(76827300,41),(76843668,41),(76847760,41),(76851236,31),(76941828,31),(76958244,41),(76974612,41),(76978704,41),(77089188,41),(77105556,41),(77109648,41),(77220132,41),(77236500,41),(77240592,41),(77611604,31),(77695040,31),(77699328,31),(77767936,31),(77861396,31),(77874852,41),(77891220,41),(77895312,41),(77895700,31),(77923844,31),(78005796,41),(78022164,41),(78026256,41),(78136740,41),(78153108,41),(78157200,41),(78267684,41),(78284052,41),(78288144,41),(83886340,31),(83887364,41),(83891456,41),(83903492,31),(83956756,31),(83972368,31),(83973440,31),(84149252,41)],
  [(84149264,31),(84152660,31),(84153344,41),(84164608,31),(84164884,41),(84168976,41),(84214036,31),(84215108,31),(84218180,41),(84218944,31),(84231188,31),(84418980,31),(84436132,31),(84541732,31),(84543876,31),(84558884,31),(84934916,41),(84939008,41),(84939844,31),(84940112,31),(84952148,41),(84955456,31),(84956240,41),(85001488,31),(85001536,41),(85017620,41),(85021712,41),(85022036,31),(85042852,31),(85104228,31),(85105300,31),(85196804,41),(85197124,31),(85200896,41),(85202260,41),(85207716,41),(85213204,31),(85214276,31),(85218628,41),(85240452,41),(85262336,31),(85263424,41),(85267540,31),(85267732,41),(85283152,31),(85284100,41),(85338660,41),(85371396,41),(85469604,41),(85502340,41),(85533860,31),(85595236,31),(85596308,31),(85600548,41),(85633284,41),(86071972,31),(86087316,31),(86140580,31),(86157732,31),(86255268,41),(86279824,31),(86288004,41),(86348432,31),(86386212,41),(86418948,41),(86507908,31),(86517156,41),(86525060,31),(86533636,31),(86549892,41),(86550788,31),(86578324,31),(86593936,31)],
  [(86598224,31),(86648100,41),(86680836,41),(88080724,31),(88081664,41),(88085572,41),(88097876,31),(88145936,31),(88151044,41),(88151296,31),(88343552,41),(88347668,31),(88358992,31),(88359184,41),(88363012,31),(88363280,31),(88408388,41),(88412480,41),(88425728,31),(89129024,31),(89129216,41),(89133124,41),(89146448,41),(89146628,31),(89150464,31),(89198596,41),(89199892,31),(89210948,31),(89211920,41),(89391104,41),(89392132,31),(89392400,31),(89392468,41),(89396560,41),(89407744,31),(89408836,41),(89412928,41),(89433764,31),(89456720,31),(89457940,41),(89460740,31),(89462032,41),(89462080,31),(89474308,41),(89474324,31),(89478160,31),(89478400,41),(89556516,31),(89679268,31),(89795136,31),(89802020,31),(89827584,41),(90276496,31),(90462884,31),(90478228,31),(90728020,31),(90745172,31),(90767504,31),(90776080,31),(90777152,31),(90810384,31),(90875136,41),(92275108,31),(92292260,31),(92300836,31),(92317988,31),(93398564,31),(93461012,31),(93588132,41),(93611620,31),(93612692,31),(93620868,41),(93628772,31)]
]

def extraGrp1 : List (List (Nat × Nat)) := [
  [(93719076,41),(93723200,31),(93735444,31),(93751812,41),(93850020,41),(93882756,41),(93886052,31),(93947428,31),(93980964,41),(94013700,41),(94017792,41),(94389764,31),(94406916,31),(94443028,31),(94513444,31),(94544132,31),(94635536,31),(94635684,41),(94668420,41),(94673236,31),(94705216,31),(94717460,31),(94734612,31),(94738448,31),(94766628,41),(94799364,41),(94807056,31),(94897572,41),(94922404,31),(94930308,41),(94939556,31),(95028516,41),(95045156,31),(95061252,41),(95062308,31),(95065344,41),(96233188,31),(96237476,31),(96250340,31),(96271780,31),(100165540,31),(100199844,31),(100288292,31),(100322596,31),(100772416,31),(100930196,31),(100964500,31),(100992644,31),(101024804,31),(101214292,31),(101263424,31),(101717648,31),(101799572,31),(101815652,31),(101816724,31),(101821012,31),(101869988,31),(101885332,31),(101974660,31),(101984916,41),(102001284,41),(102006820,31),(102008964,31),(102009232,31),(102017540,31),(102060688,31),(102115492,31),(102115860,41),(102132228,41),(102146180,31),(102146448,31),(102246804,41),(102263044,31)],
  [(102263172,41),(102312020,31),(102377748,41),(102394116,41),(102852004,31),(102913380,31),(102914452,31),(102918740,31),(103032468,41),(103048836,41),(103097508,31),(103158884,31),(103159956,31),(103163412,41),(103179780,41),(103294356,41),(103310724,41),(103425300,41),(103441668,41),(104858260,31),(104891492,31),(104892564,31),(104901140,31),(105029780,31),(105163328,31),(105392148,31),(105408832,31),(106179216,41),(106207636,31),(106211924,31),(106267940,31),(106310160,41),(106441104,41),(106457428,31),(106506560,31),(106522640,31),(106572048,41),(106588416,41),(107086948,31),(107088020,31),(107091236,31),(107096596,31),(107226768,41),(107242916,31),(107357712,41),(107358784,31),(107365668,31),(107488656,41),(107521636,31),(107522708,31),(107619600,41),(107635968,41),(107645460,31),(108836708,31),(108837780,31),(108854932,31),(109070420,31),(109123840,31),(109192448,31),(109207636,31),(109320212,31),(109398272,31),(109741312,31),(110119172,31),(110172436,31),(110241044,31),(110256388,31),(110364676,31),(110364944,31),(110365332,41),(110369424,41),(110381700,41),(110406308,31)],
  [(110434624,31),(110446868,31),(110450704,31),(110496276,41),(110500368,41),(110501892,31),(110502160,31),(110503232,31),(110512644,41),(110519312,31),(110529060,31),(110627220,41),(110631312,41),(110643588,41),(110651812,31),(110758164,41),(110762256,41),(110774532,41),(110774564,31),(110778624,41),(110789908,31),(110793744,31),(111412884,41),(111416976,41),(111429252,41),(111450772,31),(111511076,31),(111543828,41),(111547920,41),(111560196,41),(111674772,41),(111678864,41),(111691140,41),(111695204,31),(111700564,31),(111749696,31),(111756580,31),(111805716,41),(111809808,41),(111822084,41),(111826176,41),(114606052,31),(114790180,31),(116693908,31),(116711060,31),(116754212,31),(124321684,31),(124567188,31),(127183844,31),(127200996,31),(127205284,31),(127696292,31),(128745044,31),(128794176,31),(131378852,31),(131501604,31),(131624356,31),(131747108,31),(132423316,31),(132673108,31),(132722240,31),(134240836,31),(134486608,31),(134568532,31),(134632852,31),(134637140,31),(134654292,31),(134834852,31),(134850196,31),(134896228,31),(134911572,31),(135338564,31),(135402884,31)],
  [(135406100,31),(135407172,31),(135440404,31),(135555684,41),(135572052,41),(135621156,41),(135637524,41),(135668288,31),(135702592,31),(135817572,41),(135833940,41),(135883044,41),(135899412,41),(135954964,31),(135956036,31),(136407076,31),(136422420,31),(136603236,41),(136618324,31),(136619604,41),(136668708,41),(136683536,31),(136684608,31),(136685076,41),(136860260,31),(136865124,41),(136881492,41),(136921636,31),(136930596,41),(136946964,41),(138547600,31),(138551888,31),(138564752,31),(138586192,31),(138693124,31),(138806420,31),(138814996,31),(138821764,31),(138822032,31),(138830340,31),(139100752,31),(139104772,31),(139634944,31),(139766352,41),(139790852,31),(139831824,41),(140028240,41),(140093712,41),(140550224,31),(140616960,31),(140797988,31),(140813332,31),(140813904,41),(140879376,41),(141038116,31),(141075792,41),(141141264,41),(142706324,31),(142967440,31),(143197332,31),(143205908,31),(143212676,31),(143212944,31),(143221252,31),(143688340,31),(143936100,41),(143952468,41),(143956560,41),(144001572,41),(144017940,41),(144022032,41),(144179348,31),(144184708,31)],
  [(144187924,31),(144188996,31),(144197988,41),(144214356,41),(144218448,41),(144263460,41),(144279828,41),(144283920,41),(144983652,41),(145000020,41),(145004112,41),(145049124,41),(145065492,41),(145069584,41),(145245540,41),(145261908,41),(145266000,41),(145311012,41),(145327380,41),(145331472,41),(151083584,31),(151151120,31),(151152192,31),(151169344,31),(151325252,31),(151389572,31),(152050256,31),(152111632,31),(152132180,31),(152196500,31),(152200788,31),(152217940,31),(152316516,41),(152349252,41),(152381988,41),(152414724,41),(152442004,31),(152457616,31),(152461904,31),(152578404,41),(152611140,41),(152643876,41),(152674960,31),(152676612,41),(152736336,31),(153133376,31),(153184612,31),(153199956,31),(153364068,41),(153396484,31),(153396804,41),(153429540,41),(153430116,31),(153460804,31),(153461072,31),(153462276,41),(153625956,41),(153658692,41),(153691428,41),(153724164,41),(153772688,31),(155087760,31),(156256772,31),(156310036,31),(156378644,31),(156385412,31),(156393988,31),(156502544,31),(156543552,41),(156572224,31),(156584468,31),(156631184,31),(156639760,31)],
  [(156640832,31),(156674064,31),(156789412,31),(156805440,41),(156870912,41),(156912164,31),(156927508,31),(157328384,31),(157362468,31),(157393156,31),(157575524,31),(157590868,31),(157591104,41),(157656080,31),(157832804,31),(157852992,41),(157894180,31),(157911332,31),(157918464,41),(159924368,31),(159932944,31),(159934016,31),(160531088,31),(160696932,41),(160729668,41),(160732820,31),(160733760,41),(160762404,41),(160795140,41),(160958820,41),(160978324,31),(160982612,31),(160991556,41),(160995648,41),(161022096,31),(161024292,41),(161030672,31),(161031744,31),(161057028,41),(161061120,41),(161064976,31),(161744484,41),(161777220,41),(161781312,41),(161785252,31),(161809956,41),(161842692,41),(161908004,31),(162006372,41),(162039108,41),(162043200,41),(162071844,41),(162104580,41),(162108672,41),(162146624,31),(162162704,31),(167846932,31),(167862544,31),(167863616,31),(168042836,31),(168109120,31),(168319076,31),(168334420,31),(168380452,31),(168395796,31),(168830020,31),(168830288,31),(168845632,31),(168912212,31),(168925796,31),(168990116,31),(168994404,31),(168995476,31)],
  [(169093716,41),(169110084,41),(169157716,31),(169159188,41),(169173328,31),(169175556,41),(169355604,41),(169371972,41),(169377812,31),(169378884,31),(169379152,31),(169383172,31),(169416804,31),(169421076,41),(169437444,41),(169447492,31),(169447760,31),(169485412,31),(169486484,31),(169962148,31),(169977492,31),(170023524,31),(170038868,31),(170141268,41),(170157636,41),(170206740,41),(170223108,41),(170238608,31),(170299984,31),(170403156,41),(170419524,41),(170468500,31),(170468628,41),(170484112,31),(170484996,41),(170529876,31),(170545220,31),(170545488,31),(172041472,31),(172237844,31),(172253188,31),(172253456,31),(172496932,31),(172523600,31),(172527620,31),(172527888,31),(172528960,31),(172590336,31),(173040640,31),(173090068,31),(173288016,41),(173304384,41),(173350916,31),(173352256,31),(173353488,41),(173368336,31),(173378084,31),(173549904,41),(173562212,31),(173566272,41),(173572352,31),(173577556,31),(173615376,41),(173623588,31),(173631744,41),(173638932,31),(173642768,31),(174201380,31),(174335568,41),(174351936,41),(174353060,31),(174368404,31),(174401040,41)],
  [(174475812,31),(174491156,31),(174597456,41),(174613824,41),(174662928,41),(174679296,41),(174719056,31),(174723076,31),(174723344,31),(174724416,31),(174736660,31),(174740496,31),(175692772,31),(176312420,31),(177341540,31),(177345828,31),(177351188,31),(177474132,41),(177478224,41),(177490500,41),(177494592,41),(177539604,41),(177543696,41),(177555972,41),(177613376,31),(177620260,31),(177736020,41),(177740112,41),(177752388,41),(177756480,41),(177771940,31),(177776228,31),(177801492,41),(177805584,41),(177817860,41),(177821952,41),(177900052,31),(178324628,31),(178333204,31),(178339972,31),(178340240,31),(178521684,41),(178525776,41),(178538052,41),(178541972,31),(178542144,41),(178563412,31),(178585744,31),(178587156,41),(178591248,41),(178595392,31),(178603524,41),(178628624,31),(178783572,41),(178787664,41),(178799940,41),(178804032,41),(178805348,31),(178820692,31),(178849044,41),(178853136,41),(178865412,41),(178866724,31),(178869504,41),(178882068,31),(184048484,31),(184109860,31),(185794452,31),(186530964,31),(186739684,31),(191130596,31),(191422180,31),(194576276,31)],
  [(194821780,31),(198323732,31),(198392340,31),(198585920,31),(198654528,31),(198872596,31),(199215636,31),(199777892,31),(199839268,31),(201944996,31),(202006372,31),(220951440,31),(223899556,31),(224022308,31),(229963172,31),(236035940,31),(236105620,31),(236164580,31),(236173156,31),(236174228,31),(236191380,31),(237072292,31),(237133668,31),(238155412,31),(238416528,31),(240488228,31),(241311524,31),(241463204,31),(241585956,31),(242546324,31),(245915492,31),(245976868,31),(246741332,31),(246806544,31),(249337316,31),(249345892,31),(249346964,31),(252884580,31),(252885652,31),(253375588,31),(253376660,31),(253852324,31),(253867668,31),(254128784,31),(254358676,31),(254374288,31),(258243236,31),(258258580,31),(258792100,31),(261241364,31),(261503552,31),(261666404,31),(261936548,31),(261940836,31),(261941908,31),(262064660,31),(262223380,31),(262453588,31),(262485568,31),(262518800,31),(262985300,31),(263046676,31),(268436564,41),(268436740,31),(268440656,41),(268452932,41),(268457024,41),(268501060,31),(268501328,31),(268502036,41),(268505348,31),(268506128,41),(268518404,41)],
  [(268522496,41),(268522768,31),(268703044,41),(268703060,31),(268715008,31),(268718404,31),(268764436,31),(268768516,41),(268783616,31),(268969380,31),(269092132,31),(269484116,41),(269488208,41),(269500484,41),(269500496,31),(269504516,31),(269504576,41),(269505856,31),(269549588,41),(269553680,41),(269565956,41),(269570048,41),(269571412,41),(269576868,41),(269593236,41),(269642340,41),(269658708,41),(269747524,31),(269750288,31),(269750596,41),(269763604,31),(269763920,41),(269812736,31),(269816068,41),(269816132,31),(269829392,41),(269832212,31),(269833300,41),(269833552,31),(269916816,31),(270100644,41),(270117012,41),(270159908,31),(270162052,31),(270162320,31),(270166116,41),(270166608,31),(270182484,41),(270624420,41),(270640788,41),(270689892,41),(270706260,41),(270898832,31),(271058308,31),(271126916,31),(271131204,31),(271144336,31),(271148196,41),(271148624,31),(271164564,41),(271165508,31),(271165776,31),(271213668,41),(271230036,41),(272630864,41),(272631124,31),(272647232,41),(272650304,31),(272651540,41),(272696336,31),(272699732,31),(272711680,31),(272712704,41)],
  [(272891972,31),(272893252,41),(272897344,41),(272909392,31),(272913412,31),(272913428,41),(272913680,31),(272958724,41),(272962816,41),(272978000,31),(273056356,31),(273678352,31),(273678416,41),(273679424,31),(273694784,41),(273698900,31),(273699092,41),(273743888,41),(273744196,31),(273760256,41),(273760276,31),(273761348,31),(273761620,41),(273765712,41),(273787536,41),(273844880,31),(273853008,41),(273940804,41),(273944896,41),(273958144,31),(273960980,41),(274006276,41),(274007120,31),(274010368,41),(274011140,31),(274022464,31),(274023508,41),(274026752,31),(274027600,41),(274311312,41),(274335888,31),(274344464,31),(274376784,41),(274826896,31),(274835088,41),(274900560,41),(275317904,31),(275326480,31),(275358864,41),(275424336,41),(276825508,31),(276894116,31),(276898404,31),(276932708,31),(277447268,31),(277893284,31),(277957284,41),(277973652,41),(277977744,41),(278022736,31),(278022756,41),(278026756,31),(278039124,41),(278043216,41),(278272528,31),(278481060,41),(278497428,41),(278501520,41),(278546532,41),(278562900,41),(278566992,41),(278987332,31),(279004836,41)],
  [(279021204,41),(279021636,31),(279021904,31),(279025296,41),(279025924,31),(279070308,41),(279086676,41),(279090768,41),(279094532,31),(279218432,31),(279355648,31),(279528612,41),(279544980,41),(279549072,41),(279594084,41),(279610452,41),(279614544,41),(285212752,31),(285213764,41),(285216772,31),(285217040,31),(285217856,41),(285229396,41),(285230356,31),(285233488,41),(285279236,41),(285279488,31),(285283328,41),(285294676,31),(285294868,41),(285298960,41),(285298964,31),(285381156,31),(285383300,31),(285491204,31),(285491284,41),(285492544,31),(285495376,41),(285544468,31),(285545540,31),(285556756,41),(285560848,41),(285561152,31),(285872164,31),(285874308,31),(285874576,31),(285878864,31),(286261316,41),(286261504,31),(286265408,41),(286278656,31),(286282052,31),(286326788,41),(286328084,31),(286330880,41),(286331920,31),(286332244,41),(286337700,41),(286343428,31),(286348612,41),(286370436,41),(286403172,41),(286435908,41),(286524752,41),(286527556,31),(286527824,31),(286541120,41),(286541140,31),(286589200,31),(286590224,41),(286590272,31),(286594132,41),(286606352,31)]
]

def extraGrp2 : List (List (Nat × Nat)) := [
  [(286606592,41),(286609748,31),(286610500,41),(286630564,31),(286691940,31),(286861476,41),(286876068,31),(286894212,41),(286926948,41),(286937444,31),(286959684,41),(287316644,31),(287347332,31),(287385252,41),(287417988,41),(287450724,41),(287483460,41),(287591076,31),(287606420,31),(287675028,31),(287728292,31),(287838340,31),(287838608,31),(287842896,31),(287851924,31),(287877200,31),(287909028,41),(287920532,31),(287924820,31),(287941764,41),(287974500,41),(288002724,31),(288007236,41),(289068004,31),(289313508,31),(289408064,41),(289411156,31),(289412372,41),(289423696,41),(289428740,41),(289473536,41),(289473604,31),(289473872,31),(289477892,31),(289489168,41),(289489216,31),(289674260,41),(289685584,41),(289685588,31),(289690628,41),(289690948,31),(289739008,31),(289751056,41),(289756160,31),(290455616,41),(290455888,31),(290459908,31),(290459924,41),(290473040,31),(290476292,41),(290477060,31),(290521088,41),(290522452,41),(290526544,41),(290537812,31),(290538820,41),(290542912,41),(290620004,31),(290630208,41),(290721812,41),(290722832,31),(290734340,31),(290738176,31)],
  [(290738180,41),(290784340,41),(290787604,31),(290788432,41),(290788676,31),(290800708,41),(290804756,31),(290804800,41),(291115300,31),(291117444,31),(291121732,31),(291132452,31),(291153984,41),(291603092,31),(291677760,41),(292099460,31),(292102676,31),(292103748,31),(292136980,31),(292201536,41),(293605540,31),(293734992,31),(293739012,31),(293879972,31),(293888548,31),(293890692,31),(294013444,31),(294162980,31),(294165124,31),(294718116,41),(294732196,31),(294750852,41),(294783588,41),(294816324,41),(294820416,41),(294986276,31),(294988420,31),(295020580,31),(295049796,31),(295241892,41),(295274628,41),(295307364,41),(295340100,41),(295344192,41),(295699024,31),(295703044,31),(295733328,31),(295737348,31),(295737616,31),(295765668,41),(295780948,31),(295798404,41),(295831140,41),(295863876,41),(295867968,41),(295870544,31),(295977476,31),(296030740,31),(296031812,31),(296065044,31),(296118308,31),(296133652,31),(296289444,41),(296322180,41),(296354916,41),(296358436,31),(296360580,31),(296387652,41),(296391744,41),(296392740,31),(300621700,31),(301601572,31),(301603716,31)],
  [(301653028,31),(302023972,31),(302088292,31),(302092580,31),(302094724,31),(302099012,31),(302163332,31),(302590020,31),(302590288,31),(303059588,31),(303114900,41),(303131268,41),(303180372,41),(303196740,41),(303305360,31),(303318676,31),(303334756,31),(303335828,31),(303339664,31),(303387284,31),(303403364,31),(303473044,31),(303589456,31),(303638676,41),(303655044,41),(303704148,41),(303714980,31),(303720516,41),(304096676,31),(304162452,41),(304178820,41),(304219428,31),(304227924,41),(304244292,41),(304439716,31),(304501092,31),(304645540,31),(304686228,41),(304702596,41),(304714148,31),(304718436,31),(304751700,41),(304768068,41),(305956324,31),(306024932,31),(306033508,31),(306251408,31),(306468484,31),(306479204,31),(306485636,31),(306489924,31),(306735428,31),(307233424,31),(307267728,31),(307276304,31),(307309200,41),(307315348,31),(307331428,31),(307374672,41),(307391040,41),(307404944,31),(307566212,31),(307598372,31),(307767312,31),(307832976,41),(307833156,31),(307849236,31),(307898448,41),(307914816,41),(308356752,41),(308422224,41),(308429156,31),(308438592,41)],
  [(308674660,31),(308678948,31),(308681092,31),(308685380,31),(308696100,31),(308880528,41),(308946000,41),(308962368,41),(310446148,31),(310446416,31),(310450436,31),(310519044,31),(310663492,31),(310780160,31),(310797312,31),(310945156,31),(311067908,31),(311071744,31),(311445584,31),(311449604,31),(311495316,41),(311499408,41),(311511684,41),(311560788,41),(311564880,41),(311577156,41),(311581248,41),(311582800,31),(311695376,31),(311761220,31),(311777300,31),(311828756,31),(311829828,31),(311845908,31),(312019092,41),(312023184,41),(312035460,41),(312084564,41),(312088656,41),(312100932,41),(312104996,31),(312105024,41),(312120340,31),(312542868,41),(312546960,41),(312559236,41),(312574564,31),(312608340,41),(312612432,41),(312624708,41),(312628800,41),(313001252,31),(313065572,31),(313066644,41),(313069860,31),(313070736,41),(313072004,31),(313076292,31),(313083012,41),(313087012,31),(313132116,41),(313136208,41),(313140612,31),(313148484,41),(313152576,41),(317817700,31),(320492516,31),(330120772,31),(333077540,31),(334044548,31),(334048836,31),(334181764,31),(335545360,31)],
  [(335545364,41),(335548756,31),(335549456,41),(335561732,41),(335565824,41),(335565908,31),(335611204,31),(335613968,31),(335614292,41),(335627284,31),(335630660,41),(335811844,41),(335823188,31),(335827024,31),(335876180,41),(335889472,31),(335892548,41),(335893760,31),(336592916,41),(336597008,41),(336597056,31),(336609284,41),(336610372,31),(336610640,31),(336613376,41),(336614660,31),(336614740,41),(336620196,41),(336636564,41),(336658432,31),(336659536,41),(336675904,41),(336678980,31),(336680212,41),(336751140,41),(336767508,41),(336856144,31),(336859396,41),(336860164,31),(336860432,31),(336872720,41),(336875776,31),(336876628,41),(336924752,31),(336938068,31),(336942100,41),(336942356,31),(337024548,31),(337143972,41),(337160340,41),(337265764,31),(337266836,31),(337270052,31),(337274916,41),(337275412,31),(337291284,41),(337667748,41),(337675920,31),(337684116,41),(337744528,31),(337798692,41),(337815060,41),(338166928,31),(338175504,31),(338191524,41),(338207892,41),(338235536,31),(338248852,31),(338257428,31),(338274580,31),(338322468,41),(338338836,41),(339739664,41)],
  [(339743764,31),(339756032,41),(339759376,31),(339760448,31),(339804500,41),(339808592,41),(339820868,41),(339821824,31),(339824960,41),(340001044,31),(340002052,41),(340002116,31),(340005952,31),(340006144,41),(340018196,31),(340066388,41),(340070480,41),(340082756,41),(340086848,41),(340087876,31),(340088144,31),(340171408,31),(340416644,31),(340416912,31),(340421200,31),(340787216,41),(340788496,31),(340803584,41),(340804948,41),(340809040,41),(340809044,31),(340829860,31),(340830864,41),(340852816,31),(340856836,31),(340857104,31),(340870420,31),(340874512,41),(340952612,31),(340961808,41),(341049344,31),(341049604,41),(341053696,41),(341054548,31),(341066836,41),(341070160,31),(341070928,41),(341131268,31),(341132308,41),(341132608,31),(341136400,41),(341320868,31),(341354640,41),(341485584,41),(341858980,31),(341874324,31),(341878416,41),(342009360,41),(342135440,31),(342365332,31),(342380944,31),(342385232,31),(342402192,41),(342533136,41),(344287888,31),(344349264,31),(344562320,31),(344630928,31),(345000612,41),(345003428,31),(345007716,31),(345008788,31),(345016980,41)],
  [(345021072,41),(345024868,31),(345119296,31),(345131540,31),(345131556,41),(345147924,41),(345152016,41),(345248932,31),(345393728,31),(345524388,41),(345540756,41),(345544848,41),(345655332,41),(345671700,41),(345675792,41),(346031632,31),(346048164,41),(346052180,31),(346064532,41),(346068624,41),(346069332,31),(346100240,31),(346113556,31),(346130708,31),(346134544,31),(346179108,41),(346195476,41),(346199568,41),(346203152,31),(346313296,31),(346375744,31),(346392896,31),(346571940,41),(346588308,41),(346592400,41),(346702884,41),(346719252,41),(346723344,41),(352321556,31),(352322564,41),(352322896,31),(352326656,41),(352326916,31),(352338196,41),(352342288,41),(352391236,31),(352391492,41),(352391504,31),(352404820,31),(352487012,31),(352488084,31),(352583744,31),(352600084,41),(352601348,31),(352604176,41),(352605184,31),(352653380,41),(352654612,31),(352665668,31),(352979092,31),(352982308,31),(352987668,31),(353370116,41),(353374208,41),(353375572,41),(353381028,41),(353390672,31),(353391940,41),(353413764,41),(353435968,31),(353436736,41),(353441044,41),(353452048,31)],
  [(353453120,31),(353457412,41),(353511972,41),(353544708,41),(353632340,31),(353633552,41),(353637460,41),(353637700,31),(353649920,41),(353653780,31),(353653828,41),(353702912,31),(353702932,41),(353719300,41),(353904804,41),(353937540,41),(354035748,41),(354068484,41),(354428580,41),(354452116,31),(354461316,41),(354559524,41),(354592260,41),(354943124,31),(354948484,31),(354951700,31),(354952356,41),(354952772,31),(354985092,41),(354986004,31),(355083300,41),(355116036,41),(356516096,31),(356516864,41),(356521300,31),(356532496,41),(356581700,41),(356585792,41),(356586512,31),(356598020,31),(356601856,31),(356782148,31),(356794384,41),(356795732,31),(356799568,31),(356843524,31),(356843588,41),(356843792,31),(356847680,41),(356885156,31),(356946532,31),(357130660,31),(357564416,41),(357564692,31),(357565780,41),(357568528,31),(357569600,31),(357569872,41),(357582148,41),(357586240,41),(357630976,31),(357631252,41),(357634372,31),(357635344,41),(357647620,41),(357650452,31),(357651524,31),(357651712,41),(357735056,31),(357826880,31),(357827668,41),(357831760,41),(357842960,31)],
  [(357844036,41),(357848128,41),(357848320,31),(357893140,41),(357897232,41),(357897296,31),(357908804,31),(357909508,41),(357912640,31),(357913600,41),(358222228,31),(358226064,31),(358717072,31),(358943396,31),(358974084,31),(359180544,31),(359208080,31),(359219588,31),(359310336,41),(360715684,31),(360719972,31),(360721044,31),(360843796,31),(360990116,31),(361063012,31),(361105984,31),(361268836,31),(361269908,31),(361337444,31),(361407124,31),(361761444,41),(361794180,41),(361851536,31),(361892388,41),(361912912,31),(361925124,41),(362154580,31),(362285220,41),(362317956,41),(362416164,41),(362448900,41),(362807828,31),(362808996,41),(362841732,41),(362842132,31),(362877508,31),(362911812,31),(362912080,31),(362939940,41),(362972676,41),(362979348,31),(362980420,31),(362980688,31),(363070016,31),(363104320,31),(363108608,31),(363151940,31),(363241536,31),(363332772,41),(363365508,41),(363463716,41),(363465364,31),(363496452,41),(363500544,41),(367726484,31),(368708500,31),(369100432,31),(369169040,31),(369182356,31),(369198436,31),(369199508,31),(369203344,31),(369271952,31)],
  [(369699092,31),(370158228,41),(370174596,41),(370289172,41),(370305540,41),(370415236,31),(370447396,31),(370682004,41),(370682180,31),(370698260,31),(370698372,41),(370812948,41),(370829316,41),(371205780,41),(371222148,41),(371336724,41),(371353092,41),(371729556,41),(371745924,41),(371860500,41),(371876868,41),(373298836,31),(373573268,31),(373589348,31),(373590420,31),(373594256,31),(373727636,31),(373844048,31),(374352528,41),(374411908,31),(374444068,31),(374446212,31),(374446480,31),(374450768,31),(374483472,41),(374514820,31),(374515088,31),(374686340,31),(374876304,41),(374892800,31),(374941776,31),(375007248,41),(375400080,41),(375531024,41),(375541796,31),(375543940,31),(375544208,31),(375784804,31),(375785876,31),(375789712,31),(375923856,41),(376054800,41),(376071168,41),(377493844,31),(377559056,31),(377627664,31),(377768276,31),(377772112,31),(377905492,31),(378053776,31),(378176528,31),(378179924,31),(378538644,41),(378542144,31),(378542736,41),(378555012,41),(378624068,31),(378669588,41),(378673680,41),(378675524,31),(378685956,41),(378691604,31),(378692676,31)],
  [(378692944,31),(378820864,31),(378869840,31),(378938448,31),(378953792,31),(379062420,41),(379066512,41),(379078788,41),(379193364,41),(379197456,41),(379209732,41),(379224388,31),(379228224,31),(379586196,41),(379590288,41),(379602564,41),(379689616,31),(379717140,41),(379721232,41),(379733508,41),(379758224,31),(380109972,41),(380114064,41),(380126340,41),(380175716,31),(380180624,31),(380240916,41),(380245008,41),(380249232,31),(380257284,41),(380261376,41),(384932752,31),(384949904,31),(385001360,31),(385087120,31),(400662160,31),(400799376,31),(401153168,31),(401290384,31),(402721348,31),(402785668,31),(403089664,31),(403720784,31),(403724804,31),(403728996,41),(403745364,41),(403794468,41),(403810836,41),(403853444,31),(403858000,31),(403970576,31),(404052500,31),(404099216,31),(404112532,31),(404121108,31),(404138260,31),(404252772,41),(404269140,41),(404318244,41),(404334612,41),(404380196,31),(404395540,31),(404776548,41),(404792580,31),(404792916,41),(404826212,31),(404842020,41),(404856900,31),(404857168,31),(404858388,41),(405053696,31),(405104932,31),(405120276,31)],
  [(405300324,41),(405316692,41),(405340772,31),(405362212,31),(405365796,41),(405375076,31),(405379364,31),(405382164,41),(405447972,31),(406870592,31),(407112260,31),(407198288,31),(407249476,31),(407262340,31),(407262608,31),(407266896,31),(407283780,31),(407284048,31),(407479952,31),(407541328,31),(407898640,31),(407919188,31),(407939664,41),(407980564,31),(408005136,41),(408027280,31),(408035856,31),(408036928,31),(408070160,31),(408242752,31),(408461968,31),(408463440,41),(408528912,41),(408584720,31),(408585792,31),(408971620,31),(408986964,31),(408987216,41),(409052176,31),(409052688,41),(409217124,31),(409247812,31),(409248080,31),(409510992,41),(409576464,41),(411408016,31),(411567492,31),(411636100,31),(411640388,31),(411653252,31),(411653520,31),(411657808,31),(411674692,31),(411674960,31),(412109412,41),(412113572,31),(412125780,41),(412128916,31),(412129872,41),(412174884,41),(412191252,41),(412195344,41),(412390032,31),(412619924,31),(412633188,41),(412635268,31),(412635536,31),(412639824,31),(412649556,41),(412653648,41),(412698660,41),(412715028,41),(412719120,41)]
]

def extraGrp3 : List (List (Nat × Nat)) := [
  [(413156964,41),(413173332,41),(413177424,41),(413181348,31),(413222436,41),(413238804,41),(413242896,41),(413304100,31),(413680740,41),(413697108,41),(413701200,41),(413746212,41),(413762580,41),(413766672,41),(419433040,31),(419437060,31),(419514964,31),(419565700,31),(419565968,31),(419570256,31),(419579284,31),(419604560,31),(419711492,31),(419764756,31),(419833364,31),(419840132,31),(419848708,31),(420092452,31),(420119120,31),(420123140,31),(420489828,41),(420522564,41),(420555300,41),(420588036,41),(420653312,31),(420747844,31),(421013604,41),(421046340,41),(421079076,41),(421111812,41),(421537380,41),(421568592,31),(421570116,41),(421602852,41),(421635328,31),(421635588,41),(421816356,31),(421831700,31),(422056484,31),(422058628,31),(422061156,41),(422090788,31),(422093892,41),(422126628,41),(422159364,41),(423631444,31),(423905876,31),(424043092,31),(424317524,31),(424716864,41),(424808836,31),(424813124,31),(424825988,31),(424830544,31),(424847428,31),(424847696,31),(425071760,31),(425083268,31),(425240640,41),(425361988,31),(425764416,41),(425828372,31),(425829444,31)],
  [(425829712,31),(426026240,31),(426090560,31),(426288192,41),(426313316,31),(426353664,41),(427825828,31),(427856516,31),(428100260,31),(428115604,31),(428184212,31),(428237476,31),(428347524,31),(428347792,31),(428352080,31),(428361108,31),(428364944,31),(428386384,31),(428429716,31),(428434004,31),(428511908,31),(428870244,41),(428902980,41),(428907072,41),(428935716,41),(428968452,41),(428971664,31),(429228676,31),(429394020,41),(429426756,41),(429430848,41),(429435136,31),(429458836,31),(429459492,41),(429462672,31),(429474180,31),(429492228,41),(429917796,41),(429950532,41),(429954624,41),(429983268,41),(430016004,41),(430051972,31),(430084132,31),(430086276,31),(430086544,31),(430090832,31),(430326404,31),(430441572,41),(430474308,41),(430478400,41),(430507044,41),(430539780,41),(430543872,41),(430581840,31),(435295108,31),(435346564,31),(435346832,31),(435351120,31),(435419728,31),(435569540,31),(436217092,31),(436281412,31),(436281680,31),(436308580,31),(436372900,31),(436495360,31),(436544788,31),(436765956,31),(436769792,31),(436799588,31),(436803876,31),(436830276,31)],
  [(436830544,31),(436834564,31),(436872484,31),(437267028,41),(437280848,31),(437283396,41),(437332500,41),(437348868,41),(437527876,31),(437543956,31),(437593088,31),(437790804,41),(437803044,31),(437807172,41),(437818388,31),(437856276,41),(437872644,41),(438314580,41),(438330948,41),(438380052,41),(438396420,41),(438838356,41),(438838660,31),(438854724,41),(438903828,41),(438920196,41),(438961412,31),(438965248,31),(440411476,31),(440476688,31),(440672324,31),(440689744,31),(440699492,31),(440836708,31),(440944996,31),(440960340,31),(440964176,31),(441025552,31),(441028948,31),(441458704,31),(441459776,31),(441461328,41),(441477696,41),(441524548,31),(441526800,41),(441540628,31),(441541700,31),(441625232,31),(441738496,31),(441787472,31),(441802816,31),(441985104,41),(442001472,41),(442007568,31),(442008640,31),(442012928,31),(442042724,31),(442050576,41),(442073412,31),(442077248,31),(442116240,31),(442508880,41),(442525248,41),(442574352,41),(442607248,31),(442894948,31),(442925636,31),(443032656,41),(443049024,41),(443098128,41),(443098256,31),(443114496,41),(443155796,31)],
  [(443159632,31),(443171140,31),(443174976,31),(444605860,31),(444728612,31),(445010276,31),(445154724,31),(445223332,31),(445227620,31),(445647444,41),(445651536,41),(445663812,41),(445667904,41),(445712916,41),(445717008,41),(445729284,41),(445796388,31),(445798532,31),(445803088,31),(446039396,31),(446044304,31),(446171220,41),(446175312,41),(446187588,41),(446191680,41),(446236692,41),(446240784,41),(446253060,41),(446694788,31),(446694996,41),(446699088,41),(446711364,41),(446715456,41),(446760468,41),(446763396,31),(446764560,41),(446767684,31),(446776836,41),(446780548,31),(446780816,31),(446801988,31),(446802256,31),(446998784,31),(447022484,31),(447026320,31),(447037828,31),(447218772,41),(447222864,41),(447235140,41),(447239232,41),(447284244,41),(447285860,31),(447288336,41),(447300612,41),(447304704,41),(447316548,31),(447350180,31),(448660964,31),(452528996,31),(458424208,31),(459160720,31),(466771076,31),(466775632,31),(466844240,31),(467016848,31),(468258404,31),(471490340,31),(473625892,31),(479223716,31),(481359268,31),(487202596,31),(489168772,31),(494935972,31)],
  [(495210404,31),(495411940,31),(495416228,31),(495686372,31),(495965092,31),(497286736,31),(498268752,31),(499831780,31),(500077284,31),(503418724,31),(503547364,31),(507809636,31),(508015460,31),(508735376,31),(508803984,31),(508821136,31),(510005092,31),(510785168,31),(514396004,31),(514524644,31),(514979908,31),(514980176,31),(515176704,31),(516720100,31),(516788708,31),(516797284,31),(518915556,31),(520762660,31),(522728836,31),(524726884,31),(525515408,31),(526006416,31),(526497424,31),(526988432,31),(528496036,31),(529117796,31),(529319332,31),(529387940,31),(529392228,31),(529693264,31),(530657860,31),(530692164,31),(530692432,31),(530888960,31),(531481156,31),(532612516,31),(536479204,31),(536963344,31),(537143636,31),(537400916,31),(537416260,31),(537462292,31),(537946432,31),(538012068,41),(538028436,41),(538077540,41),(538093908,41),(538273956,41),(538274128,31),(538290324,41),(538339428,41),(538355796,41),(538445380,31),(538478612,31),(538513988,31),(538531408,31),(538548292,31),(538548560,31),(538615828,31),(538616900,31),(538617168,31),(539059620,41),(539075988,41)],
  [(539125092,41),(539141460,41),(539321508,41),(539337876,41),(539339408,31),(539386980,41),(539400784,31),(539403348,41),(539582500,31),(539584912,31),(539646020,31),(539646288,31),(541201060,31),(541353988,31),(541354256,31),(541475492,31),(541611536,31),(541624400,31),(541628420,31),(541628688,31),(541761616,31),(542222736,41),(542288208,41),(542451716,31),(542484624,41),(542550096,41),(542673152,31),(542810368,31),(543199396,31),(543270288,41),(543335760,41),(543532176,41),(543597648,41),(543819856,31),(543823876,31),(543824144,31),(545367188,31),(545413220,31),(545428564,31),(545628304,31),(545685844,31),(545689680,31),(546349204,31),(546392484,41),(546408852,41),(546412944,41),(546457956,41),(546471956,31),(546473028,31),(546473296,31),(546474324,41),(546477316,31),(546478416,41),(546654372,41),(546670740,41),(546674832,41),(546719844,41),(546734144,31),(546736212,41),(546738432,31),(546740304,41),(547377252,31),(547438628,31),(547440036,41),(547440772,31),(547441040,31),(547456404,41),(547460496,41),(547505508,41),(547521876,41),(547525968,41),(547686544,31),(547701924,41)],
  [(547718292,41),(547722384,41),(547767396,41),(547783764,41),(547787856,41),(553986116,31),(554190400,31),(554207552,31),(554259008,31),(554344768,31),(554772496,31),(554772900,41),(554805636,41),(554838372,41),(554871108,41),(555034788,41),(555067524,41),(555100260,41),(555111076,31),(555132996,41),(555225680,31),(555238996,31),(555256148,31),(555259984,31),(555287056,31),(555288128,31),(555307604,31),(555321360,31),(555393364,31),(555820452,41),(555853188,41),(555885924,41),(555918660,41),(556041636,31),(556082340,41),(556110244,31),(556114532,31),(556115076,41),(556147812,41),(556180548,41),(556360036,31),(556403008,31),(556419088,31),(557918468,31),(558131524,31),(558388804,31),(558405956,31),(558467332,31),(558539776,31),(558917636,31),(559039140,31),(559065408,41),(559163408,31),(559229252,31),(559245332,31),(559327296,41),(559432196,31),(559485460,31),(559486532,31),(559519764,31),(559573028,31),(559588372,31),(560038308,31),(560112960,41),(560374848,41),(560537892,31),(560540036,31),(560555044,31),(560601412,31),(560617492,31),(562200896,31),(562341252,31),(562464004,31)],
  [(562467840,31),(563153316,41),(563186052,41),(563191952,31),(563218788,41),(563249492,31),(563251524,41),(563253328,31),(563255616,41),(563415204,41),(563447940,41),(563480676,41),(563501092,31),(563513412,41),(563516436,31),(563517504,41),(564152464,31),(564200868,41),(564216164,31),(564233604,41),(564266340,41),(564299076,41),(564303168,41),(564397348,31),(564461668,31),(564462756,41),(564465956,31),(564468100,31),(564472388,31),(564483108,31),(564495492,41),(564528228,41),(564536708,31),(564560964,41),(564565056,41),(570507428,31),(570516004,31),(570579524,31),(570825296,31),(571479460,31),(571483748,31),(571550100,41),(571566468,41),(571607572,31),(571615572,41),(571631940,41),(571753892,31),(571811988,41),(571822500,31),(571826788,31),(571828356,41),(571869760,31),(571877460,41),(571893828,41),(572032612,31),(572033684,31),(572101220,31),(572170900,31),(572528212,31),(572543556,31),(572589588,31),(572597652,41),(572604932,31),(572614020,41),(572663124,41),(572679492,41),(572789328,31),(572802644,31),(572819796,31),(572823632,31),(572850704,31),(572851776,31),(572859540,41)],
  [(572871252,31),(572875908,41),(572885008,31),(572925012,41),(572941380,41),(572957012,31),(573137572,31),(573198948,31),(574448356,31),(574452644,31),(574623908,31),(574753360,31),(574757380,31),(574898340,31),(574906916,31),(574909060,31),(575031812,31),(575183492,31),(575744400,41),(575750564,31),(575809872,41),(575826240,41),(575996068,31),(576004644,31),(576006288,41),(576006788,31),(576038948,31),(576068164,31),(576071760,41),(576088128,41),(576717392,31),(576721412,31),(576738832,31),(576751696,31),(576755716,31),(576755984,31),(576791952,41),(576799316,31),(576857424,41),(576873792,41),(576980500,31),(576995844,31),(577049108,31),(577050180,31),(577053840,41),(577083412,31),(577119312,41),(577135680,41),(577136676,31),(577152020,31),(577376804,31),(577378948,31),(577411108,31),(579361348,31),(579930516,41),(579934608,41),(579946884,41),(579995988,41),(580000080,41),(580012356,41),(580016448,41),(580027028,31),(580192404,41),(580196496,41),(580208772,41),(580257876,41),(580261968,41),(580274244,41),(580278336,41),(580459076,31),(580523396,31),(580526612,31),(580527684,31)],
  [(580560916,31),(580978068,41),(580982160,41),(580993700,31),(580994436,41),(581043540,41),(581047632,41),(581059908,41),(581064000,41),(581239956,41),(581244048,41),(581256324,41),(581305428,41),(581309520,41),(581321796,41),(581325888,41),(581527588,31),(581542932,31),(586236836,31),(589915108,31),(597771236,31),(598572068,31),(600333892,31),(601431620,31),(601567764,31),(601568836,31),(601602068,31),(601876500,31),(602500132,31),(604006484,31),(604334336,31),(604521044,31),(604604480,31),(604608768,31),(604677376,31),(605055236,31),(605055396,41),(605071764,41),(605186340,41),(605202708,41),(605300740,31),(605301008,31),(605317284,41),(605333652,41),(605382932,31),(605422244,31),(605448228,41),(605456548,31),(605464596,41),(605465124,31),(605558288,31),(605640212,31),(605653076,31),(605657364,31),(605710628,31),(605725972,31),(606102948,41),(606119316,41),(606233892,41),(606250260,41),(606364836,41),(606381204,41),(606438564,31),(606447140,31),(606495780,41),(606509588,31),(606512148,41),(606692644,31),(606750804,31),(606755092,31),(608184340,31),(608201024,31),(608446528,31)],
  [(608528452,31),(608528720,31),(608698900,31),(608699972,31),(608733204,31),(608786000,31),(608802884,31),(608803152,31),(608870420,31),(608871492,31),(608871760,31),(609249620,31),(609266064,41),(609397008,41),(609495124,31),(609527952,41),(609658896,41),(609768016,31),(609830464,31),(609847616,31),(610309540,31),(610313616,41),(610313828,31),(610314900,31),(610437652,31),(610444560,41),(610575504,41),(610699840,31),(610706448,41),(610804836,31),(610805908,31),(610928660,31),(610945344,31),(612533504,31),(612738180,31),(612738448,31),(612798484,31),(612799556,31),(612799824,31),(613435812,41),(613444004,31),(613452180,41),(613456272,41),(613459348,31),(613566756,31),(613582100,31),(613583124,41),(613585936,31),(613587216,41),(613689508,31),(613697700,41),(613714068,41),(613718160,41),(613720196,31),(613720464,31),(613812260,31),(613828644,41),(613842948,31),(613843216,31),(613844288,31),(613845012,41),(613849104,41),(614483364,41),(614487396,31),(614488468,31),(614492756,31),(614499732,41),(614503824,41),(614548772,31),(614614308,41),(614630676,41),(614634768,41),(614732900,31)],
  [(614733972,31),(614745252,41),(614761620,41),(614765712,41),(614794276,31),(614876196,41),(614892564,41),(614896656,41),(615090752,31),(620351040,31),(620767492,31),(620906148,31),(620923300,31),(621095188,31),(621299204,31),(621316356,31),(621352468,31),(621422884,31),(621453572,31),(621816228,41),(621848964,41),(621947172,41),(621979908,41),(622078116,41),(622078276,31),(622094356,31),(622110852,41),(622209060,41),(622241796,41),(622335556,31),(622368788,31),(622863780,41),(622887332,31),(622896516,41),(622994724,41),(623027460,41),(623125668,41),(623158404,41),(623256612,41),(623289348,41),(623386916,31),(623389060,31),(623404068,31),(623511812,31),(624961876,31),(625027088,31),(625240144,31),(625365668,31),(625493588,31),(625510740,31),(625514576,31),(625541648,31),(625575952,31),(625647956,31),(626010176,31),(626092100,31),(626174208,41),(626288896,31),(626337872,31),(626394788,31),(626524736,31),(626559040,31),(626563328,31),(626606660,31),(626696256,31),(627157648,31),(627221760,41),(627483648,41),(627648656,31),(627706196,31),(627710032,31),(629156260,31),(629186948,31)]
]

def extraGrp4 : List (List (Nat × Nat)) := [
  [(629279012,31),(629309700,31),(629313536,31),(629449872,31),(629514644,31),(629572624,31),(629576020,31),(629687972,31),(629705124,31),(629842340,31),(630196644,41),(630229380,41),(630301828,31),(630302096,31),(630327588,41),(630360324,41),(630362132,31),(630363204,31),(630363472,31),(630364416,41),(630458532,41),(630491268,41),(630589476,41),(630589796,31),(630620484,31),(630622212,41),(630624320,31),(631243044,31),(631244196,41),(631245188,31),(631260196,31),(631276932,41),(631328804,31),(631330948,31),(631331216,31),(631375140,41),(631382404,31),(631399556,31),(631407876,41),(631411968,41),(631506084,41),(631538820,41),(631571812,31),(631572884,31),(631576720,31),(631637028,41),(631645328,31),(631669764,41),(631673856,41),(631900580,31),(631931268,31),(632229348,31),(633211364,31),(637617572,31),(637684308,31),(637863076,31),(637871652,31),(637934100,31),(638593428,41),(638599588,31),(638609796,41),(638724372,41),(638740740,41),(638845092,31),(638853668,31),(638855316,41),(638855812,31),(638871684,41),(638887972,31),(638978564,31),(638986260,41),(639002628,41),(639640980,41)],
  [(639648340,31),(639657348,41),(639697472,31),(639731776,31),(639736064,31),(639771924,41),(639788292,41),(639898132,31),(639899204,31),(639902868,41),(639919236,41),(639932436,31),(639960580,31),(640033812,41),(640050180,41),(641734052,31),(641738340,31),(641739412,31),(641862164,31),(642008484,31),(642077092,31),(642081380,31),(642124352,31),(642287204,31),(642288276,31),(642425492,31),(642787728,41),(642918672,41),(642931280,31),(642935040,41),(643049616,41),(643106212,31),(643172948,31),(643180560,41),(643826196,31),(643827268,31),(643835280,41),(643860500,31),(643895876,31),(643913296,31),(643930180,31),(643930448,31),(643966224,41),(643982592,41),(643997716,31),(643998788,31),(644088384,31),(644097168,41),(644122688,31),(644126976,31),(644154964,31),(644170308,31),(644228112,41),(644244480,41),(644259904,31),(644482660,31),(644483732,31),(646353556,31),(646466132,31),(646603348,31),(646973844,41),(646977936,41),(646990212,41),(647104788,41),(647108880,41),(647121156,41),(647125248,41),(647141008,31),(647235732,41),(647239824,41),(647252100,41),(647366676,41),(647367332,31)],
  [(647370768,41),(647383044,41),(647398020,31),(647632016,31),(647643524,31),(648021396,41),(648025488,41),(648037764,41),(648152340,41),(648156432,41),(648168708,41),(648172800,41),(648283284,41),(648287376,41),(648299652,41),(648349348,31),(648414228,41),(648418320,41),(648430596,41),(648434688,41),(648586496,31),(648650816,31),(651628452,31),(653592484,31),(664144868,31),(665126884,31),(667438676,31),(667644500,31),(668339876,31),(671111268,31),(671126612,31),(671172644,31),(671187988,31),(671383892,31),(671387728,31),(671450176,31),(671454464,31),(672164196,41),(672171076,31),(672171344,31),(672175364,31),(672180564,41),(672208996,31),(672229668,41),(672239684,31),(672246036,41),(672277604,31),(672426084,41),(672436480,31),(672442452,41),(672483428,31),(672487716,31),(672491556,41),(672498772,31),(672503060,31),(672507924,41),(672556324,31),(672826468,31),(672827540,31),(672830756,31),(672836116,31),(673211748,41),(673228116,41),(673260692,31),(673276036,31),(673276304,31),(673277220,41),(673293588,41),(673322068,31),(673337412,31),(673337680,31),(673473636,41),(673490004,41)],
  [(673521808,31),(673539108,41),(673555476,41),(673579348,31),(673583184,31),(673596500,31),(673600788,31),(673794212,31),(673802788,31),(673809556,31),(673818132,31),(675104996,31),(675117860,31),(675289124,31),(675320080,31),(675321152,31),(675382528,31),(675563556,31),(675578900,31),(675648580,31),(675648848,31),(675700772,31),(675702916,31),(675703184,31),(675960464,31),(675977348,31),(675977616,31),(675981904,31),(676354404,31),(676369748,31),(676374864,41),(676415780,31),(676431124,31),(676440336,41),(676599908,31),(676630864,31),(676636752,41),(676661284,31),(676691972,31),(676693312,31),(676702224,41),(677406100,31),(677419684,31),(677422416,41),(677487888,41),(677511248,31),(677515268,31),(677515536,31),(677516608,31),(677528852,31),(677532688,31),(677651604,31),(677666948,31),(677667216,31),(677684304,41),(677749776,41),(677774356,31),(677789700,31),(677789968,31),(677791040,31),(677910692,31),(677941648,31),(677945936,31),(678484964,31),(679221476,31),(679848592,31),(679909968,31),(680093828,31),(680094096,31),(680155204,31),(680155472,31),(680544612,41),(680560980,41)],
  [(680564132,31),(680565072,41),(680568420,31),(680569492,31),(680610084,41),(680626452,41),(680630544,41),(680692244,31),(680806500,41),(680822868,41),(680826960,41),(680871972,41),(680888340,41),(680892432,41),(680954432,31),(681059428,31),(681060500,31),(681199936,31),(681592164,41),(681597540,31),(681608532,41),(681612624,41),(681612884,31),(681657636,41),(681658916,31),(681674004,41),(681674260,31),(681678096,41),(681854052,41),(681870420,41),(681874000,31),(681874512,41),(681919524,41),(681935892,41),(681936448,31),(681939984,41),(682103892,31),(682119236,31),(682119504,31),(682165268,31),(682180612,31),(682180880,31),(682181952,31),(686840676,31),(686902052,31),(687950180,31),(687965524,31),(688162052,31),(688165888,31),(688195684,31),(688199972,31),(688226372,31),(688268580,31),(688925028,41),(688951376,31),(688957764,41),(688990500,41),(689012752,31),(689013824,31),(689023236,41),(689186916,41),(689199140,31),(689214484,31),(689219652,41),(689252388,41),(689285124,41),(689972580,41),(689987728,31),(690005316,41),(690038052,41),(690070788,41),(690094400,31),(690110480,31)],
  [(690111552,31),(690115840,31),(690234468,41),(690234756,31),(690267204,41),(690299940,41),(690332676,41),(690357508,31),(690361344,31),(692066660,31),(692128036,31),(692158724,31),(692162560,31),(692341092,31),(692356436,31),(692360272,31),(692478308,31),(692691364,31),(693127204,31),(693152064,41),(693211156,31),(693212228,31),(693217536,41),(693264420,31),(693266564,31),(693403664,31),(693409024,31),(693413952,41),(693438820,31),(693469508,31),(693473344,31),(693512336,31),(693781124,31),(694199616,41),(694231428,31),(694248580,31),(694248848,31),(694265088,41),(694289408,31),(694292804,31),(694308884,31),(694309956,31),(694310224,31),(694461504,41),(694494352,31),(694526976,41),(694551892,31),(694555728,31),(694567236,31),(694571072,31),(694749604,31),(694780292,31),(696060388,31),(696550820,31),(696623716,31),(696805520,31),(697305444,41),(697338180,41),(697342272,41),(697370916,41),(697403652,41),(697407744,41),(697412240,31),(697473616,31),(697567332,41),(697600068,41),(697604160,41),(697632804,41),(697665540,41),(697903248,31),(697964624,31),(698352996,41),(698385732,41)],
  [(698389824,41),(698418468,41),(698451204,41),(698455296,41),(698614884,41),(698647620,41),(698651712,41),(698680356,41),(698681956,31),(698712644,31),(698713092,41),(698717184,41),(698746276,31),(698876224,31),(698892304,31),(698893376,31),(698897664,31),(698942804,31),(698946640,31),(698958148,31),(698961984,31),(702771088,31),(703925092,31),(704727716,31),(704743060,31),(705234068,31),(705242644,31),(705249412,31),(705249680,31),(705702228,41),(705718596,41),(705767700,41),(705784068,41),(705964116,41),(705980484,41),(706029588,41),(706045956,41),(706216084,31),(706221444,31),(706225732,31),(706258964,31),(706749780,41),(706766148,41),(706815252,41),(706831620,41),(707011668,41),(707028036,41),(707077140,41),(707093508,41),(708844196,31),(709118628,31),(709133972,31),(709255844,31),(709365892,31),(709366160,31),(709379476,31),(709383312,31),(709404752,31),(709448084,31),(709896528,41),(709912896,41),(709962000,41),(709978368,41),(710158416,41),(710174784,41),(710216356,31),(710223888,41),(710247044,31),(710453504,31),(710477204,31),(710481040,31),(710492548,31),(710944080,41)],
  [(710960448,41),(711009552,41),(711025920,41),(711070340,31),(711087760,31),(711102500,31),(711104644,31),(711104912,31),(711205968,41),(711222336,41),(711271440,41),(711287808,41),(711329428,31),(711344772,31),(711600208,31),(713037396,31),(713052740,31),(713098772,31),(713114116,31),(713298512,31),(713311828,31),(713328980,31),(713332816,31),(713359888,31),(713360960,31),(713380436,31),(713466196,31),(713708132,31),(714080788,31),(714081860,31),(714082644,41),(714086736,41),(714099012,41),(714103104,41),(714148116,41),(714150468,31),(714152208,41),(714164484,41),(714167888,31),(714168576,41),(714184772,31),(714252308,31),(714253380,31),(714253648,31),(714342976,31),(714344532,41),(714348624,41),(714360900,41),(714364992,41),(714381568,31),(714409556,31),(714410004,41),(714414096,41),(714424900,31),(714426372,41),(714514496,31),(714737252,31),(715130196,41),(715134288,41),(715146564,41),(715150656,41),(715195668,41),(715199760,41),(715212036,41),(715216128,41),(715218980,31),(715221124,31),(715221392,31),(715282500,31),(715282768,31),(715392084,41),(715396176,41),(715408452,41)],
  [(715412544,41),(715457556,41),(715461648,41),(715466896,31),(715473924,41),(715478016,41),(715524436,31),(715528272,31),(715720340,31),(715735684,31),(718999444,31),(720963476,31),(720978820,31),(721505252,31),(725621732,31),(725896164,31),(726033380,31),(726993892,31),(736193668,31),(736193936,31),(736439440,31),(740032020,31),(740912932,31),(741996052,31),(743177808,31),(744529828,31),(746123856,31),(746958736,31),(747679636,31),(748707684,31),(748769060,31),(764522384,31),(765688720,31),(765792100,31),(765920740,31),(771837860,31),(775954340,31),(776228772,31),(776430308,31),(776434596,31),(776983460,31),(777326500,31),(778305104,31),(779287120,31),(785212132,31),(785216420,31),(789132820,31),(790115908,31),(790149140,31),(790423572,31),(793146020,31),(793294928,31),(793569360,31),(793694884,31),(794343680,31),(794618112,31),(795490384,31),(796862544,31),(799109156,31),(799111300,31),(799111568,31),(799357072,31),(807779984,31),(808025488,31),(828013604,31),(828980612,31),(832912964,31),(840730468,31),(840731540,31),(840748692,31),(840799076,31),(840868756,31),(840954516,31)],
  [(841835428,31),(841896804,31),(843349636,31),(843881348,31),(843898500,31),(844447364,31),(844479524,31),(845577252,31),(846074660,31),(846076804,31),(846126116,31),(847191684,31),(847223844,31),(849344532,31),(849968164,31),(852738708,31),(853272596,31),(859399076,31),(859460452,31),(862658436,31),(863638308,31),(863640452,31),(863689764,31),(867255204,31),(873905700,31),(874151204,31),(878755476,31),(879246484,31),(881884580,31),(882130084,31),(882933332,31),(883805760,31),(889863460,31),(891829636,31),(895598224,31),(896089232,31),(897596836,31),(898385828,31),(898420132,31),(898625956,31),(901713316,31),(902492644,31),(902554020,31),(904642948,31),(905580004,31),(907296388,31),(907328548,31),(910179988,31),(910985060,31),(910986132,31),(911003284,31),(911123348,31),(911209108,31),(913180516,31),(913181588,31),(914296468,31),(919065236,31),(919852688,31),(920109700,31),(929763220,31),(930744164,31),(930745236,31),(932646820,31),(934610852,31),(941276692,31),(941542548,31),(941551124,31),(941619732,31),(942243364,31),(942500644,31),(944143492,31),(944143760,31),(944422480,31)],
  [(944658320,31),(944692356,31),(944692624,31),(944696912,31),(944765520,31),(948289168,31),(948534404,31),(948534672,31),(949010068,31),(949501076,31),(952621648,31),(953403924,31),(953666112,31),(961707140,31),(961952912,31),(962478980,31),(965246096,31),(965852816,31),(966343824,31),(970185296,31),(982405988,31),(983435108,31),(983661700,31),(983661968,31),(983907472,31),(984418196,31),(984433540,31),(986177876,31),(986963988,31),(986965060,31),(986965328,31),(987226176,31),(997331844,31),(997349264,31),(997383300,31),(997383568,31),(997387856,31),(997590932,31),(997606276,31),(1000017812,31),(1001981844,31),(1001997188,31),(1008387172,31),(1008388244,31),(1008391460,31),(1008396820,31),(1009370260,31),(1009378836,31),(1011538052,31),(1011538320,31),(1011542608,31),(1012980388,31),(1013502352,31),(1013506640,31),(1015409296,31),(1015470672,31),(1016124836,31),(1016129124,31),(1016130196,31),(1016252948,31),(1016515136,31),(1017173588,31),(1017234964,31),(1017434704,31),(1017497152,31),(1028252068,31),(1030340996,31),(1032111524,31),(1032184420,31),(1032972944,31),(1033034320,31),(1034273348,31),(1035168400,31)],
  [(1035404708,31),(1040303764,31),(1041819668,31),(1044694676,31),(1044965456,31),(1045807748,31),(1046014208,31),(1046663204,31),(1046665348,31),(1046665616,31),(1047728772,31),(1047746192,31),(1047760932,31),(1047763076,31),(1047763344,31),(1047767632,31),(1047987860,31),(1048003204,31),(1048258640,31),(1048889684,31),(1048893520,31),(1049026900,31),(1049745476,31),(1049813012,31),(1049814084,31),(1049814352,31),(1049942272,31),(1050075200,31),(1051940932,31),(1051941200,31),(1052182868,31),(1052186704,31),(1056769684,31),(1056785028,31),(1062114020,31),(1066230500,31),(1070162852,31),(1070224228,31),(1071253348,31),(1071254420,31),(1072236436,31),(1072251780,31)]
]

def phobChunk0 : List (Nat × List Nat) := [
  (320,[13,1619,89,3,7,47,3,29,659,3,7,317729,19,67,3,23,7,3,7,3,1187,19,3,134731,449,59,113,3,97,163,3,191,641,3,47,101]),
  (17476,[151,1237,677,3,307,7,3,17,12919,3,11,53,7,859,3,17,3449,3,7,3,83,11621,3,17,11,19,397,3,47,14593,3,13,7,3,23,60139]),
  (70660,[181729,13,131,3,109,71,3,17,61,3,383,587,47,7,3,17,3643,3,7,3,61,5557,3,17,191,1438711,1433,3,7,281,3,17,13,3,73,7]),
  (82244,[19,11,739,3,7,23,3,30697,2254697,3,7,47,55813,2477,3,43,7,3,7,3,13,11,3,17783923,89,29,3449,3,613,29,3,719,281,3,11,23]),
  (83012,[29269,19,7,3,11,143489,3,997,367,3,3637,7,11,17,3,13,227,3,7,3,11,61,3,613,17,53,930073,3,11,617,3,1018873,103,3,373,13]),
  (86032,[131,173,83,3,13,11,3,17,2269,3,1091,13,337,29,3,11,23,3,7,3,7,7,3,7,7,7,7,3,23,1321,3,17,43,3,2239,229]),
  (86356,[11,101,317,3,623423,191,3,13,331,3,563,17351,337,7,3,7845209,643,3,7,3,15632543,68507,3,77477,43,9857,17,3,7,59,3,139,24835477,3,13,7]),
  (279616,[1151,61,53,3,617,71,3,67,13,3,11,14753,18179657,7,3,3691,69829,3,7,3,241,20357,3,83,11,107,93383,3,7,17,3,383267,67,3,14123777,7]),
  (282884,[101,11,17,3,317,7,3,4310851,47,3,3229,35897,7,1913,3,9539,83,3,7,3,67,11,3,6929401,13,131,9103,3,29,233,3,13,7,3,11,139]),
  (283648,[1033,59,47981,3,7,13,3,543509,239,3,7,19,2503,13,3,3673529,7,3,7,3,141917,13,3,11,4113719,1049,1307,3,169259,13,3,43,461,3,313,11]),
  (331780,[2203,409,7,3,1153,7619419,3,821,191,3,47,7,29,53,3,13,162593,3,7,3,11650039,199,3,71,167,8693549,17,3,1791541,1429,3,8849,4157,3,43,13]),
  (345104,[23,11,17,3,7,17137,3,89,19,3,7,2309,967,257,3,173,7,3,7,3,13,11,3,42797,19,623351,5191129,3,18143,9564383,3,103,19,3,11,9109]),
  (345172,[19,716479,13,3,11,7,3,103,2381429,3,71,2297857,7,29,3,2161,1979,3,7,3,11,2629117,3,61,4423,13,14011,3,11,23,3,89,7,3,47,241]),
  (345412,[7,23,19,3,11,4409,3,17,7002337,3,181,53,11,2161,3,7,1413271,3,7,3,11,113,3,13,111977,18397,83,3,11,6832387,3,17,67,3,7,19]),
  (348164,[101,11,23,3,13,5323,3,19,57493,3,2699,13,3583,19,3,1009,45061,3,7,3,7,7,3,7,7,7,7,3,1409,577,3,23,389,3,11,650329]),
  (1053716,[11,47,421,3,7,13,3,11789983,2133799,3,7,439,19,13,3,149,7,3,7,3,29,13,3,23,113,331,5827,3,179,13,3,33829,337,3,1753,1447]),
  (1069124,[17,11,175277,3,224101,7,3,131,29,3,427477,563,7,41203,3,3607,113,3,7,3,25073,11,3,19,13,23,2307661,3,19,51631,3,13,7,3,11,10607]),
  (1070416,[11,2756069,7,3,107,17,3,71,4817,3,17,7,313,397,3,953,521,3,7,3,263,877,3,70573,131,13,647,3,13,853,3,677,21943,3,149,331]),
  (1114112,[43,68749,409,3,52889,11,3,23071,13,3,13,676993,4999453,7,3,11,149,3,7,3,112787,17,3,113683,1060993,337,11,3,7,246187,3,2411,23,3,33487,7]),
  (1118224,[83,7,149,3,467,53,3,23,7,3,23,798517,107,11,3,6421,13,3,7,3,223,163,3,61,397093,11,17,3,53,48787,3,7,38651,3,1231,3089]),
  (1130816,[11,808169,17,3,13,7,3,1685713,89,3,19,13,7,23,3,29,751,3,7,3,283,179,3,355891,181,43,13,3,10499,947,3,139,7,3,713329,135601]),
  (1135888,[17,23,19,3,1307,1123,3,11,347,3,127,11,43,83,3,229,9007,3,7,3,7,7,3,7,7,7,7,3,613,67,3,47,247087,3,1393397,19]),
  (1331204,[45737,11,3821,3,6754141,7,3,113,19,3,43,173,7,53,3,29,19,3,7,3,181,11,3,23,13,71,17,3,61,1571411,3,13,7,3,11,81401]),
  (4194580,[307,23689,17,3,103,4027,3,29,1400251,3,137,23,6469,1554841,3,14459447,127,3,7,3,7,7,3,7,7,7,7,3,147779,467,3,163,197,3,281,79]),
  (4195600,[565427,14447,109,3,997,7,3,43,23,3,179,59,7,641,3,757,7561,3,7,3,13,9655757,3,19,103,181,71,3,19,53,3,1759,7,3,677,4159]),
  (4199504,[7,11,229,3,193,157,3,13,199,3,163,7297,17,43,3,7,47,3,7,3,127,11,3,23,10337,311,19,3,89,53,3,29,953,3,7,24946211]),
  (4210960,[19,107,29,3,53,541,3,50111,433,3,2087,109,71,47,3,863,1890337,3,7,3,7,7,3,7,7,7,7,3,43,5611447,3,3613,97,3,305297,787]),
  (4214852,[719,13,6619253,3,11,2372641,3,91411,7331,3,523349,17,11,7,3,307,3809623,3,7,3,11,5449,3,163,19727,3701,397,3,7,59,3,9329303,13,3,149,7]),
  (4260868,[47,373,719,3,7,13,3,73,19,3,7,71,5293829,13,3,661,7,3,7,3,17,13,3,11,19,293,29,3,1440479,13,3,59,17,3,1144931,11]),
  (4280384,[131,11,59,3,13249,7,3,839,43,3,83,23,7,67,3,109,29,3,7,3,2089,11,3,331,13,61,29,3,2843,439,3,13,7,3,11,229]),
  (4456784,[197,11,19,3,509,1471,3,883,173,3,7963,149,7229,139,3,13,23,3,7,3,7,7,3,7,7,7,7,3,23,17,3,29,89,3,11,13]),
  (4460816,[11,2543,7,3,53,1063,3,3681593,1733,3,47,7,89,71,3,23,17191,3,7,3,97,223,3,353,61,13,347,3,13,29,3,167759,65701,3,229,151]),
  (4473860,[101,339023,23,3,7,13,3,17,47,3,7,127,19,13,3,17,7,3,7,3,947,13,3,17,53,59,887,3,9413,11,3,17,228847,3,149,1373]),
  (4474132,[101,47,2613187,3,11,15227,3,23,347,3,23,5434643,11,76163,3,19,29,3,7,3,7,7,3,7,7,7,7,3,11,19,3,1297,17,3,6190267,238627]),
  (4522048,[2503,165589,409,3,13,7,3,19,149,3,400157,13,7,19,3,2801,23,3,7,3,401411,21169,3,11,73,152441,13,3,23,6857,3,67,7,3,22067,11]),
  (4523008,[103,6945749,7,3,59,67,3,53,479,3,71,7,17,1049,3,167,773147,3,7,3,78571,53,3,11,43,13,251,3,13,194911,3,23,83,3,5536523,11]),
  (5509184,[23,7,11117,3,67,59,3,17,7,3,42169,53,3181,144439,3,17,47,3,7,3,197,11,3,17,1579,29,233,3,313,29,3,7,13,3,11,151]),
  (5525776,[11,29,7,3,167,1669,3,17,43,3,79,7,71,47,3,17,1787,3,7,3,10937,229,3,17,293,13,23,3,13,1301,3,17,23,3,59,3251]),
  (5575744,[19,7,9883,3,43,67,3,192737,7,3,9551,757,1954033,29,3,211,53,3,7,3,29,11,3,12979,127,18911,17,3,1307,43,3,7,13,3,11,181]),
  (5576020,[13,487,43,3,7,23,3,1367,1019,3,7,19,17383,691,3,4241,7,3,7,3,59,149,3,20807,3603151,47,20297,3,12889,3067,3,1187,467,3,231461,23]),
  (5587988,[367,7,16633,3,163,53,3,809,7,3,3730033,1759,1998343,17,3,59,13,3,7,3,1439,743,3,11,17,21481,23,3,53,608147,3,7,23,3,43,11]),
  (16777280,[3943,2972107,67,3,7963,53899,3,2053,456679,3,373,61,4861,17,3,5608597,181,3,7,3,7,7,3,7,7,7,7,3,149,29,3,7632151,53,3,43,101]),
  (16781332,[1110167,7,13,3,127,11,3,4293701,7,3,1493,153929,19,29,3,11,29231,3,7,3,29,19,3,739,157,13,11,3,13,17,3,7,9874351,3,677,52807]),
  (16847888,[23,13,2789329,3,547387,379,3,11,77867,3,1259,11,47,7,3,17,43,3,7,3,233,27653,3,17,127,102913,107,3,7,19,3,17,13,3,5886359,7]),
  (16859204,[61,11,863,3,13,163,3,17,89,3,2459,13,263,1289,3,17,29,3,7,3,7,7,3,7,7,7,7,3,191,19,3,17,47,3,11,7703]),
  (16860160,[47,13,229,3,127,101,3,43,67,3,269,3733831,17,7,3,421,266759,3,7,3,307,137,3,359,1831,23,19,3,7,103,3,4289,13,3,23,7]),
  (16863508,[211,22111,179,3,7,691,3,11,13,3,7,11,181,419,3,19,7,3,7,3,149,53,3,263,233,7561,175079,3,107,19,3,71,239,3,971,490031]),
  (16864592,[67,1231063,2027,3,37573,7,3,967,29,3,18156377,23,7,193,3,11,227,3,7,3,47,1022629,3,29,13,283,11,3,991,19,3,13,7,3,3299,101]),
  (17044564,[3702499,11,3253,3,17,7,3,1381,643,3,53,83,7,23,3,19,43,3,7,3,1154183,11,3,67,13,199,3571,3,9431,19,3,13,7,3,11,107]),
  (17056064,[5653,11,23,3,21191,29,3,977,13,3,13,61,131,7,3,73517,17,3,7,3,281,11,3,19,652499,24244939,1399,3,7,20681,3,23,6043,3,11,7]),
  (17056772,[317,13,571,3,11,193,3,83,17,3,241,4099,11,7,3,218371,19,3,7,3,11,131,3,2693,19,2259029,107,3,7,1237,3,113,13,3,2099,7]),
  (17104912,[607,366713,19,3,7,11,3,17,67,3,7,79,21881,3564937,3,11,7,3,7,3,13,3711793,3,17,107,1303,11,3,30071,28955167,3,17,19583,3,1591103,19]),
  (17109332,[43,659,269,3,7,11,3,89,59,3,7,23,1193,47,3,11,7,3,7,3,13,337,3,491,1523,19,11,3,1003097,151,3,6015539,17,3,4603,71]),
  (17110292,[251,1013,19,3,277,7,3,109,127,3,47,3727,7,23,3,11,29,3,7,3,19,59,3,8172491,13,10799,11,3,6091,83,3,13,7,3,1951,17]),
  (17126468,[7,71,257,3,131,311,3,4810171,23,3,1044893,157,23,43,3,7,3877,3,7,3,2207,2311,3,11,167,29,191,3,449,17,3,79,283,3,7,11]),
  (17826064,[4254473,487,7,3,43,9743,3,293,11,3,103,7,419,11,3,379,1123,3,7,3,191,127,3,19,389,11,1433,3,13,43,3,11,439,3,3823,163]),
  (17830928,[163,7,291869,3,13,107,3,11,7,3,1951,11,79,59,3,23,1811,3,7,3,43,2083,3,67,109,4409063,13,3,239,17,3,7,4789,3,71,157]),
  (17846608,[131,1013,7565417,3,812213,61,3,11,19,3,63409,11,1373153,929,3,73,19,3,7,3,7,7,3,7,7,7,7,3,17911,71,3,10589,17,3,151,211]),
  (17895508,[2339257,242393,7,3,17,83,3,11,19,3,73,7,1123,61,3,13,19,3,7,3,71,2624311,3,181,19,47,67,3,1783,67,3,503,19,3,59,13]),
  (17913092,[743,181,7,3,124853,11,3,7907,9121559,3,157,7,13,17,3,11,1163,3,7,3,4021,255127,3,13,17,47,11,3,45497,446717,3,654553,66037,3,63863,997]),
  (18092288,[101,47,479,3,283,7,3,11,59,3,139,11,7,19,3,17,421,3,7,3,13,29,3,17,10663,43,61,3,8971,23,3,17,7,3,7867,29])
]

def phobChunk1 : List (Nat × List Nat) := [
  (18093380,[277,73,103,3,23,7,3,13451,61,3,9449189,29,7,757,3,94951,5189,3,7,3,13,17,3,109,383,367,1277,3,5839,79,3,19,7,3,4493,251]),
  (18175316,[11,7,17,3,79,33647,3,379,7,3,67,211,19,2003,3,23,13,3,7,3,443,19,3,29,59,50461,157,3,197,6551,3,7,401,3,2126863,47]),
  (20975888,[103,7,15427,3,13,23,3,11,7,3,127,11,48809,79,3,17,131,3,7,3,1031357,359,3,17,12157,107,13,3,61,59,3,7,1613,3,14081,23]),
  (20992016,[11,17,139,3,61,19,3,337,3607,3,151,2897,631,113,3,3271,11605591,3,7,3,7,7,3,7,7,7,7,3,17,997,3,5179,2248759,3,23,347]),
  (21042436,[11,47,17,3,659,7,3,29,13,3,13,23,7,64283,3,2539,5086517,3,7,3,113,35509,3,2351,97,23879,181,3,1873,608213,3,19,7,3,1076513,12392683]),
  (21054464,[3109,11,7,3,367,17,3,590123,661,3,17,7,13,29,3,179,1051,3,7,3,29,11,3,13,53,17,104089,3,1423,88211,3,13367,1571,3,11,59]),
  (21057796,[11,139,47,3,67,131,3,173909,29,3,79,5261,10751329,233,3,281,10763341,3,7,3,7,7,3,7,7,7,7,3,33533,17,3,191899,2267131,3,61,43]),
  (21057856,[11,59,19,3,7,13,3,155161,47,3,7,149,709,13,3,11447,7,3,7,3,19,13,3,4716289,17017199,173,8819,3,8089,13,3,23,191,3,3539,19]),
  (21058628,[653,17,233,3,1033,99469,3,2627983,643,3,2683,43,192991,13723,3,113,197,3,7,3,7,7,3,7,7,7,7,3,17,107,3,29,10345999,3,120997,11]),
  (21058832,[173,1471,7,3,43,11,3,643,71,3,61,7,13,317,3,11,547,3,7,3,53,17,3,13,23,313,11,3,283,43,3,163,29,3,36857,101]),
  (21237764,[101,11,7,3,28813,83,3,103,47,3,1567,7,13,43,3,34673,59,3,7,3,587,11,3,13,691,641,89,3,25330463,25719961,3,2424743,2677,3,11,17]),
  (21250388,[23,7,73,3,26759,59,3,19,7,3,43,5927,17548373,17,3,8731,13,3,7,3,20897,3767807,3,11,17,83,205151,3,2186113,11399,3,7,29,3,479,11]),
  (21299264,[307,11,19,3,1223,43,3,27847,13,3,13,6599,35279,7,3,137,191033,3,7,3,19,11,3,223,241,5527,83,3,7,61,3,197,914843,3,11,7]),
  (22020352,[947,4507,29,3,7,11,3,229,97,3,7,743,157,17,3,11,7,3,7,3,3037,2477,3,79,17,1109,11,3,4039169,5351,3,1129,53,3,19,101]),
  (22024516,[11,101,283511,3,3407,12613,3,7487,59,3,674759,169339,29,7,3,13,17,3,7,3,79,6469,3,43,67,523,139,3,7,10903,3,24328739,107,3,17,7]),
  (22041620,[7,71,317,3,59,61,3,97,1453,3,19,23,10331,181,3,7,13,3,7,3,2753,35533,3,3463,281,1741,251,3,79,53,3,107,41479,3,7,793489]),
  (22085956,[11,210019,7,3,19,23,3,2029,83609,3,1847,7,193,4678741,3,43,5711,3,7,3,17,1069,3,47,167,13,389,3,13,1451,3,7441909,17,3,19,23]),
  (22085968,[13,116411,19,3,7,43,3,11,36479,3,7,11,1597,47,3,17,7,3,7,3,19,1283,3,17,29,23,53,3,2999,11677,3,17,83,3,23,19]),
  (22089728,[73,7,89,3,13,131,3,11,7,3,53,11,45691,3221,3,825827,59,3,7,3,17,14549,3,23,103,179,13,3,461,7869919,3,7,17,3,19,43]),
  (22102276,[11,19,509,3,7,13,3,17,210359,3,7,29,521,13,3,17,7,3,7,3,347,13,3,17,47,9241,1607,3,47,13,3,17,59,3,199,27002671]),
  (22283588,[4889,449,197,3,90677,179,3,14779,23,3,61,5969659,13,43,3,4201,191,3,7,3,7,7,3,7,7,7,7,3,29,3299,3,733,3541,3,103,11]),
  (22298644,[1619,11,149,3,463,7,3,43,121343,3,251,29,7,1576649,3,59,163,3,7,3,1213,11,3,197,13,16417,1231,3,9533,7877,3,13,7,3,11,133597]),
  (22299904,[173,11,179,3,7,1481747,3,439,23,3,7,608207,17,21143,3,29,7,3,7,3,4373,11,3,61,47,1697,19,3,47,6163,3,523,182099,3,11,43]),
  (22304068,[59,73,2671,3,109,71,3,29,1373,3,19,17,9749731,7,3,13,43,3,7,3,54217,167,3,11,809,283,17046907,3,7,1259,3,90793,36923,3,37699,7]),
  (22352144,[97,245083,7,3,19,557,3,326993,11,3,137,7,15668111,11,3,1723,311,3,7,3,701,32251,3,19577,563,11,23,3,13,109,3,11,23,3,19,17]),
  (22365248,[23,17,7,3,269,2711,3,61,173,3,83,7,647,142067,3,617,43,3,7,3,47,79,3,11,397,13,193,3,13,75217,3,13397,11131,3,181,11]),
  (67109968,[107,7,131,3,247391,17,3,1930823,7,3,17,839,103,61,3,11909,13,3,7,3,6917,211,3,11,67,17,19,3,3080783,89,3,7,257,3,6791,11]),
  (67125508,[7,113,5437,3,173,59,3,631,6105809,3,734017,23,181,5095187,3,7,281,3,7,3,127,290669,3,11,1080089,1777,38201,3,2179,4943,3,19,19387,3,7,11]),
  (67126544,[101,11,10487,3,17,7,3,19,706099,3,89,127,7,19,3,29,619,3,7,3,103,11,3,1523939,13,53,62423,3,2039,71,3,13,7,3,11,23]),
  (67387412,[610667,7,73,3,11,13,3,5167,7,3,144167,97,11,13,3,983,137,3,7,3,11,13,3,1453,6563,23,126989,3,11,13,3,7,937,3,23,17]),
  (67388416,[99289,47,709,3,43,7,3,462331,239,3,11,2857,7,197,3,152753,1817663,3,7,3,23164793,137,3,19,11,11801,103919,3,19,23,3,13,7,3,1613,17]),
  (67457092,[101,7,19,3,11,13,3,17,7,3,59063,47,11,13,3,17,6011,3,7,3,11,13,3,17,53,43,12841,3,11,13,3,7,79,3,2010893,19]),
  (67457300,[23,7,853,3,2719,13,3,581177,7,3,71,5479,347,13,3,1361,59,3,7,3,92143,13,3,269,509,218233,89,3,232391,13,3,7,163,3,20071,29]),
  (67458116,[286981,1237,6317,3,13,17,3,23,131,3,11,13,61,1741,3,12413,173,3,7,3,7,7,3,7,7,7,7,3,14149,53,3,12905663,89,3,73,43]),
  (68157764,[101,11,127,3,67,139,3,107,13,3,13,71,463,7,3,443,23,3,7,3,801079,11,3,3023,1153,5801,73,3,7,101879,3,83,23697239,3,11,7]),
  (68158724,[7,11,23,3,53,19,3,13,94117,3,109,101,1347103,29,3,7,5387,3,7,3,29,11,3,113,47,263,2247541,3,47,20334151,3,23,16304719,3,7,863]),
  (68161796,[11,43801,11807,3,7,13,3,17,3863,3,7,53,14033,13,3,17,7,3,7,3,59,13,3,17,43,12517,429911,3,27611,13,3,17,2101903,3,50833,67]),
  (68173888,[17,7,19,3,157,107,3,5614927,7,3,7439569,2291437,113,491,3,42571,13,3,7,3,19,313,3,11,163,61,38237,3,29,47,3,7,27103,3,223,11]),
  (68222996,[11,2828173,26839,3,448667,499,3,13,12866983,3,23,5927,139457,7,3,67,43,3,7,3,161543,17,3,2630923,17147513,29,109,3,7,29,3,19,491,3,13,7]),
  (68227408,[7,283,17,3,229,151,3,11,77731,3,19,11,13,639839,3,7,29,3,7,3,23,47,3,13,131,671261,29,3,1753,1723,3,443,73,3,7,26839]),
  (68239360,[4153,690073,7,3,79,275669,3,71,1783,3,61,7,19,97,3,13,2368393,3,7,3,179,19,3,7642853,59,23,73,3,71,29,3,163,6199,3,23,13]),
  (68239700,[5169607,2287,13,3,103,7,3,32999,82487,3,3863,97,7,1151,3,4451,157,3,7,3,151,73,3,23,73421,13,33911,3,13,197,3,19,7,3,27328723,193]),
  (68240644,[601,11,1163,3,338761,7,3,59,29,3,5101,43,7,23,3,131,17,3,7,3,827,11,3,29,13,468953,97,3,71,6301,3,13,7,3,11,53]),
  (68419600,[7,3923,19,3,389,17,3,1097,23,3,17,739,13,127,3,7,1831,3,7,3,19,73,3,13,311,17,37309,3,7069,6553,3,67,30226481,3,7,19]),
  (68420944,[23,11,10037,3,299417,79,3,353,137,3,6460463,619,9631,1693,3,13,2203,3,7,3,7,7,3,7,7,7,7,3,47,15233,3,863,443,3,11,13]),
  (68441108,[7,18169,1667,3,19,13327,3,43,67,3,29,109,1213,40841,3,7,61,3,7,3,647,6791,3,11,223,463,1181,3,163,17,3,4993,281,3,7,11]),
  (68486468,[20147,353,8782391,3,13,7,3,653,2689,3,211,13,7,17,3,17333,757,3,7,3,661,23,3,11,17,59,13,3,19,43,3,311,7,3,947,11]),
  (68506964,[383,11,3253,3,7,47,3,349,373,3,7,2571007,114997,17,3,17572999,7,3,7,3,13,11,3,71,17,10357,74897,3,4995283,23,3,19,3413929,3,11,193]),
  (71307520,[491,7,97,3,13,277,3,23,7,3,23,13,151391,29,3,107,89,3,7,3,29,929,3,569,23399,163,13,3,43,3533,3,7,1869319,3,139,5981]),
  (71373124,[1103,11,7411,3,257,7,3,593,151,3,11988979,9967987,7,239,3,13591,17,3,7,3,27481,11,3,96013,13,1482431,107,3,73,710323,3,13,7,3,11,29]),
  (71389504,[2531,11,739,3,363431,7,3,1878223,3467,3,2357,248861,7,89,3,43,23,3,7,3,43,11,3,853,13,34127,17,3,23,953,3,13,7,3,11,2286989]),
  (71390548,[7,1861,301027,3,71,44171,3,5791,23,3,3617177,227,23,59,3,7,739,3,7,3,6806993,61,3,11,248861,29,4283,3,38303,29,3,47,152783,3,7,11]),
  (71565332,[122323,257,7,3,11,120079,3,6301,59387,3,47,7,11,43,3,13,127,3,7,3,11,222137,3,23,4457,151,907813,3,11,232777,3,61,1327,3,269,13]),
  (71582996,[23,2153,47,3,89,7,3,4153,730237,3,11,257,7,1049537,3,7098121,179,3,7,3,48647,16529,3,53,11,277,19,3,6447109,38053,3,13,7,3,149,83]),
  (71585872,[73,340369,7,3,11,17,3,19,61,3,17,7,11,19,3,13,149,3,7,3,11,1462367,3,23,1433,17,127,3,11,71,3,157,1753,3,29,13]),
  (71586064,[211,11,401,3,233,7,3,23,19,3,23,17,7,4770517,3,29,19,3,7,3,163,11,3,89,13,257657,139,3,342101,191,3,13,7,3,11,79]),
  (71631892,[29,283,7,3,11,1429,3,107,67,3,19,7,11,1723,3,13,131,3,7,3,11,109,3,2113,47,23,59,3,11,1881853,3,149,2633,3,23,13]),
  (71651600,[59,113,7,3,2833529,7209383,3,4297,38501,3,7213,7,241,43,3,13,61,3,7,3,17,12703013,3,19,2549,5745979,397,3,19,47,3,19379,17,3,463,13]),
  (72373312,[173,7,2281,3,11,839,3,61,7,3,547,13,11,1823,3,8523211,19,3,7,3,11,73,3,59,19,6975929,13,3,11,14512313,3,7,19,3,103,827]),
  (72373328,[43,2609,103,3,7,13,3,139,2683,3,7,491,19,13,3,47,7,3,7,3,23,13,3,11,29,167,36251,3,18788269,13,3,67,17743723,3,349,11]),
  (72421652,[29,1037327,527983,3,167,7,3,6469,71,3,307,251,7,47,3,11,59,3,7,3,24373,929,3,23,13,1031,11,3,173,5156563,3,13,7,3,208049,17])
]

def phobChunk2 : List (Nat × List Nat) := [
  (72433748,[331,73,3308633,3,3187,28711,3,13,223747,3,599,16491619,2753,7,3,43,57173,3,7,3,43,97847,3,11,17,12323,67,3,7,23,3,47,29,3,13,7]),
  (72634384,[29,11,5419,3,19,7,3,3633569,167,3,5747419,593,7,89,3,59,751,3,7,3,23,11,3,94427,13,1439,457,3,61,113,3,13,7,3,11,17761]),
  (72635408,[2341,241,149,3,7,13,3,61,2909,3,7,307,1433017,13,3,23,7,3,7,3,17,13,3,11,43,719,2399,3,89,13,3,131,17,3,396881,11]),
  (72635476,[107,130729,83,3,23599,7,3,101,9803,3,11,4483,7,31583,3,19,743,3,7,3,103,3823,3,510199,11,79,1741,3,317,17,3,13,7,3,61,503]),
  (72696896,[78509,39541,29,3,19,317,3,57973,13,3,11,2039,43,7,3,47,71,3,7,3,17,1663,3,1733,11,1308737,1433711,3,7,26821,3,1405693,17,3,19,7]),
  (83891284,[53,7,13,3,48611,518579,3,577,7,3,821,3023,137,14766919,3,397,1741,3,7,3,17,11,3,19,23,13,569479,3,13,1049,3,7,17,3,11,10937]),
  (83906560,[2357,17,97,3,1029199,7,3,13,29,3,59,3164137,7,5087,3,5273,157,3,7,3,857,23,3,29,9463,10607,53,3,17,3338807,3,19,7,3,13,241]),
  (83952656,[7,107,43,3,17,73,3,1873,223,3,8849,163,389,47,3,7,18701,3,7,3,1179203,23,3,683,419423,61,67,3,2364877,67,3,113,668851,3,7,479]),
  (83969104,[33487,11,47,3,13,73,3,15187,1237,3,8539,13,19,4790237,3,313,25033,3,7,3,7,7,3,7,7,7,7,3,89,29,3,137,23,3,11,17]),
  (83972372,[281,563,43,3,22391,11,3,139,1889,3,467,46703,29,7,3,11,13,3,7,3,229,17,3,43781,571,2172007,11,3,7,47,3,251,977,3,113,7]),
  (83973200,[23,43037,14197,3,7,53,3,19,13,3,7,1187,947,19,3,9829,7,3,7,3,1973651,277,3,75029,283,67,43,3,53,33037,3,229,462937,3,1889,61]),
  (84152336,[7,526199,1895219,3,3268667,389,3,17,4782577,3,449,53,19,3307,3,7,188681,3,7,3,2141,19,3,17,1723,89,131,3,743,3673,3,17,701,3,7,29]),
  (84153412,[71947,13,311,3,11,23,3,421,61,3,103,101,11,7,3,43,59,3,7,3,11,19,3,312083,901909,29,3517,3,7,29,3,257,13,3,448667,7]),
  (84153616,[11,31063,79,3,7,13,3,937,47,3,7,101,17573417,13,3,29,7,3,7,3,17168681,13,3,14230651,17,6967,97,3,143651,13,3,59,383,3,53,149]),
  (84164932,[367,89,7,3,11,67,3,107,476243,3,3109,7,11,17,3,13,23,3,7,3,11,439,3,103,17,823,48857,3,11,59,3,113,2243,3,71,13]),
  (84217924,[367,11,71,3,13,1171,3,83,19,3,557,13,17,9067,3,53,19,3,7,3,7,7,3,7,7,7,7,3,1231,180847,3,79,19,3,11,10133]),
  (84234304,[179,11,691,3,13,19,3,8423,311,3,89,13,1607,52711,3,15619,23,3,7,3,7,7,3,7,7,7,7,3,23,1548251,3,173,43,3,11,71]),
  (84934996,[11,7,19,3,29,3740783,3,47,7,3,83,212461,71,53,3,5879,13,3,7,3,17,2209789,3,2999,29,887,47,3,73,7720373,3,7,17,3,8054713,19]),
  (84940036,[11,23,199,3,5189,7,3,19,13,3,13,29,7,19,3,47,17,3,7,3,293,71,3,109,463,89,802969,3,856943,1943629,3,61,7,3,17,173]),
  (84951296,[11,23,19,3,7,13,3,47,113,3,7,7043,17,13,3,163,7,3,7,3,19,13,3,193,5280791,1999,47,3,799021,13,3,1319,20814463,3,127,19]),
  (84955396,[11,17,193,3,47,19,3,83,23,3,402503,59,23,859,3,821,2039651,3,7,3,7,7,3,7,7,7,7,3,17,73,3,43,71,3,293,1153]),
  (85016836,[7,21163,61,3,14153,47,3,853,541711,3,89,42487,1951,599,3,7,103,3,7,3,23,10355413,3,53,79,617429,19286383,3,4122161,71,3,73,137,3,7,509]),
  (85017604,[179,7,13,3,29,61,3,19,7,3,541,109,2903,19,3,929,421,3,7,3,193,11,3,23,29,13,293,3,13,43,3,7,233,3,11,28202521]),
  (85022020,[89,13,991,3,6997,17783,3,23,107,3,23,79,19,7,3,9923,17,3,7,3,5179,19,3,801421,2598571,94621,12298267,3,7,2419007,3,71,13,3,17,7]),
  (85217540,[1193,13,23,3,149,521,3,19,137,3,1399,770573,73,7,3,29,653,3,7,3,569,43,3,44263,17,53,229,3,7,727,3,23,13,3,10993211,7]),
  (85263376,[11,7,29,3,30133,727,3,61,7,3,2371,101,3559,157,3,163,13,3,7,3,2609,17,3,2621,59,19,1271521,3,937,790201,3,7,507907,3,23,2719]),
  (85266500,[72997,2089,7,3,29,701,3,67,8513,3,59,7,223,113,3,13,588881,3,7,3,3677,588131,3,61,29,19,53,3,5101,175853,3,53,67,3,667883,13]),
  (85267456,[11,1721899,13967,3,7,13,3,139,23,3,7,101,23,13,3,47,7,3,7,3,379,13,3,6869,53,17,61,3,569,13,3,8513,448169,3,19,227]),
  (85280084,[113,11,261523,3,7,193,3,2447483,19,3,7,7440263,2851,139,3,149,7,3,7,3,13,11,3,811,19,1099757,7043,3,1013,3701,3,29,19,3,11,661]),
  (85283092,[2843,131,17,3,13,11,3,5863939,43,3,1254607,13,896353,29,3,11,12853,3,7,3,7,7,3,7,7,7,7,3,421,19,3,53,4079,3,61,47]),
  (88096852,[11941,101,1123,3,7,53101,3,223,13,3,7,479,11,15276757,3,59,7,3,7,3,11,5683,3,5299421,21110909,29,23,3,11,29,3,4663,23,3,43,67]),
  (88163348,[107,571,7,3,23,17,3,2141,4315823,3,17,7,397,1129,3,103,10139,3,7,3,10831,898561,3,11,13249303,17,149,3,29,47,3,907,16847071,3,683,11]),
  (88346884,[360223,11,7,3,199,2593,3,6287,1400507,3,3393451,7,13,1231631,3,281,23,3,7,3,53,11,3,13,67,29,103,3,23,29,3,2050621,419,3,11,137]),
  (88358932,[101,71,17,3,7,17657,3,79,13,3,7,67,11,59,3,160019,7,3,7,3,11,1291,3,19,23,936029,821,3,11,43,3,29,13789,3,28595953,1197631]),
  (88360016,[17,814043,128939,3,8713,7,3,97,61,3,11,157,7,830267,3,317,59539,3,7,3,61,131,3,19,11,23,30253,3,19,29,3,13,7,3,23,4637]),
  (88408132,[641,1429,7,3,11,59,3,29,7699,3,3602057,7,11,43,3,13,241,3,7,3,11,103,3,23,359,38867,19,3,11,109,3,829,4931,3,6971,13]),
  (88408324,[89413,11,547,3,11911063,7,3,23,359,3,17,1499,7,523,3,1721,269,3,7,3,79,11,3,1063,13,17,439133,3,1867,137,3,13,7,3,11,367]),
  (88408384,[294353,11,19,3,5479073,29,3,1721,13,3,13,2693,6301,7,3,583789,59,3,7,3,19,11,3,156539,14407,5623,17,3,7,3169,3,53,439,3,11,7]),
  (88413248,[7049759,17,823,3,7,13,3,71,643,3,7,9623,103,13,3,17765633,7,3,7,3,499,13,3,11,107,1511,6907,3,17,13,3,25357,3765197,3,1091,11]),
  (89215040,[107,13,373,3,71,3923,3,1381,14843,3,89,97,293177,7,3,13513,53,3,7,3,127,33317,3,23,47,317,17,3,7,10939,3,43,13,3,67,7]),
  (89215252,[59,7,13,3,173,11,3,403847,7,3,29,2243,83,467,3,11,17,3,7,3,109,106129,3,15907,23,13,11,3,13,934607,3,7,61,3,17,594827]),
  (89216272,[23,6141347,7,3,181,11,3,154691,17,3,193,7,13,280673,3,11,552611,3,7,3,71,3279337,3,13,67,1087,11,3,29,16651,3,6719,503,3,5641,127]),
  (89216324,[97,11,7,3,71,23,3,355697,19,3,29,7,13,43,3,109,19,3,7,3,6060151,11,3,13,19,163,283,3,47,17247751,3,54787,19,3,11,17]),
  (89407748,[29,127,2153,3,7,13,3,89,19,3,7,418603,691,13,3,71,7,3,7,3,199,13,3,11,19,17,1033,3,6043,13,3,311,19,3,5279,11]),
  (89408528,[47,199,17,3,7,13,3,29,163,3,7,9371,67,13,3,1097,7,3,7,3,53,13,3,11,23,59,691,3,61,13,3,107,97,3,1289,11]),
  (89412676,[1031,241,7,3,163,19,3,19207,10433,3,11,7,13,5669,3,653197,230257,3,7,3,47,795103,3,13,11,4447,23,3,109,103,3,569,23,3,43,71]),
  (89461780,[100523,13,19,3,17,127,3,1867,47,3,499,29,4733,7,3,149,211,3,7,3,19,73823,3,939901,1423,101,659,3,7,3303269,3,138373,13,3,39089,7]),
  (89473300,[4027,149,7,3,139,89,3,189251,152777,3,331,7,15629,53,3,13,257,3,7,3,87149,2604139,3,2161,107,29,1889,3,67,17,3,18233,24188207,3,1583,13]),
  (89474320,[157,23,859,3,53,1163,3,863,29,3,2309,239,43,2115371,3,19,113,3,7,3,7,7,3,7,7,7,7,3,7741,19,3,67,149,3,797,6434287]),
  (268440580,[816521,3,1605287,7,43,1217,17,9067,23,3,3,1069,3,7,19,53,107621,29,2376169,3,477313,3,3,89,19,251,13,661,61001,7,3,149]),
  (268501268,[13,3,6959,43,13249,59,563,6451,121139,3,3,7,3,61261,17,19,11,7,7,3,23,3,3,16691,214483,19,1459,17614147,11,13,3,109]),
  (268505360,[11,3,79,1913,7,7098493,29,7,23,3,3,13,3,103,11043077,67,13,461,139,3,11,3,3,7091471,11152189,149,59,29,661,994067,3,61]),
  (268506116,[107,3,17,17,993323,7,73,131,7,3,3,127,3,383,23,19,7,348637,193,3,7,3,3,47,71,19,3529,7,79,123419,3,7]),
  (268506176,[1135061,3,7,13,547,149,19,153929,1803251,3,3,3083,3,29,17,7,291437,13,4357,3,23,3,3,19,2376109,71,1861,47,7,907,3,667781]),
  (268714324,[71,3,7,2309,17,23,67,509,313,3,3,1327,3,168193,3089,7,191,53,11,3,1426567,3,3,11,29,16975729,59,443,7,4799,3,11]),
  (268715012,[7,3,1482541,71,67,151,13,157,13,3,3,1487,3,11,7,11,17,29,13,3,379,3,3,17,83,17,7,11,101,11,3,97]),
  (268715348,[47,3,43,26573,11,191,19,347887,337,3,3,241,3,601,10663,53,1069,89087,79,3,23,3,3,7,7,11,13,3001,67,141793,3,17]),
  (268783892,[67,3,3011,11,23,7,9248171,7057,7,3,3,439,3,59,199,373,7,8582389,283,3,7,3,3,47,11,709,29,7,1721,17,3,7]),
  (268784656,[17,3,59,7,13,10223,107453,457,463,3,3,367,3,7,13,14737,29,79,17,3,211,3,3,109,116719,1092911,43,17,8314289,7,3,13]),
  (269484292,[29,3,13,7,449,11579,17,13,11,3,3,1766447,3,7,139,7333,23,127,1123,3,19580257,3,3,7283,11,71327,173,13,1307,7,3,1367]),
  (269488448,[311,3,24007,19447,7,619,487,7,17,3,3,659,3,101,38561,83,11,1619,211,3,59,3,3,17137,107,28463,11519,3631,11,173,3,51803])
]

def phobChunk3 : List (Nat × List Nat) := [
  (269505556,[17,3,23,149,263,7,653,89,7,3,3,19,3,6467287,103,1237,7,697897,17,3,7,3,3,1351897,587,281,23,7,157,139,3,7]),
  (269570372,[113,3,29,11,7,317,6841,7,11,3,3,13,3,89959,251,2962873,13,23,132151,3,8573,3,3,367,11,997,4241,1181,233,157,3,23]),
  (269751556,[7,3,3407,19,4229,79,47,241,2091631,3,3,95629,3,17,7,43,17,114913,23,3,223,3,3,17,53,17,7,2803,23,13,3,601]),
  (269767744,[103,3,13,7,285343,19,157,13,16657,3,3,29,3,7,58313,139,23,4560727,11,3,12611,3,3,11,17,149,17,13,19,7,3,11]),
  (269768000,[19,3,17,17,7,1811,17257,7,241,3,3,53,3,487,1531,59,593,43,29,3,61,3,3,67,89,109,613,97283,7028881,97,3,263]),
  (269813060,[829,3,7,101,13,1497421,313,204623,17,3,3,162143,3,191,13,7,269,23,47,3,1712171,3,3,223,43,373,5659,12433873,7,2531,3,13]),
  (269833220,[7,3,3167,349,29,7439669,13,149411,13,3,3,241,3,27847,7,13,12049,19,13,3,19,3,3,883,17,263,7,53,1289,19,3,5669]),
  (272629840,[1153,3,47,73,67,7,627733,4202981,7,3,3,29,3,19,5591,53,7,181,56951,3,7,3,3,175727,23,149,11408497,7,13194781,15923363,3,7]),
  (272647172,[26731,3,215689,7,43,119243,107,61,23,3,3,103,3,7,113123,11,4483,12884411,647,3,17,3,3,29,379,4523,13,11,25847,7,3,641]),
  (272650240,[19,3,97,7,53,47,431,1811,1103,3,3,16153253,3,7,17,144899,86027,8941,769,3,23,3,3,977,233,89,13,14064863,337,7,3,199]),
  (272650324,[47,3,389,9431,71,2749,23,283,163,3,3,883429,3,2315539,881,19,89,43,11,3,327923,3,3,7,7,13,919,1831,433,17,3,11]),
  (272650564,[1019,3,6056891,29,83,53,17,61231,181,3,3,7,3,13,101879,211,197,7,7,3,13,3,3,11,449083,113,6661,809,337,23,3,11]),
  (272651584,[7880153,3,2819,19,13,7,53,3947,7,3,3,61,3,45533,13,1237,7,5413,11,3,7,3,3,11,7373987,79,263,7,139,71,3,7]),
  (272696324,[279121,3,47,149,157,19,409,19,163,3,3,7,3,13,269,43,2116973,7,7,3,13,3,3,11,17,29,17,3828229,19,53,3,11]),
  (272696596,[17,3,7,13,151,2273,653,2017,313,3,3,29191,3,4451,659,7,71,13,17,3,11844853,3,3,167,157,109,199,17,7,1487,3,83]),
  (272699648,[61,3,97,1871,241,1451,127,16811,73,3,3,1187,3,29,937,839,11,59,107,3,79,3,3,7,7,47,17,29077,11,2707,3,47]),
  (272712004,[587,3,233,1623533,7,92153,443,7,223,3,3,13,3,23,181,1549,13,673129,11,3,67,3,3,11,24697,178609,617,101,17,157,3,11]),
  (272712784,[5765237,3,29,241313,7,53,17,7,94583,3,3,13,3,151,675071,146513,13,59,11,3,8377,3,3,11,109,555091,6646589,19,43,37501,3,11]),
  (272713024,[1223161,3,13,7,17,421,19,13,11279,3,3,151,3,7,23,193,43,19417,11,3,523,3,3,11,29,827,2571409,13,3259,7,3,11]),
  (272715776,[761,3,151,1176521,44207,7,73,179,7,3,3,10903,3,1004567,53,4742407,7,673,103,3,7,3,3,23,89,1889,83,7,17,30522431,3,7]),
  (272716868,[43,3,47,55469,11,7,1913,61,7,3,3,2099,3,4517,197,59,7,17,19,3,7,3,3,19609,6217,11,29,7,23,1979,3,7]),
  (272717072,[61,3,23,11,619,137,643,17,11,3,3,7,3,13,10330651,139,167,7,7,3,13,3,3,71,11,176021,23,179,479,113,3,173]),
  (272892944,[167,3,13,7,17,67,227,13,491,3,3,181,3,7,53,19,422393,59,11,3,523,3,3,11,2878853,19,43067,13,173,7,3,11]),
  (272913424,[409,3,19,139,277,283,29,872947,61,3,3,7,3,13,12703,1489,19,7,7,3,13,3,3,11,1223,47,227,29,17,3360767,3,11]),
  (272961808,[2593,3,17,17,16349,7,223,1039,7,3,3,83,3,79,61,19,7,97,23,3,7,3,3,59,2287,19,29,7,11,1349189,3,7]),
  (272978960,[7,3,3907,5387,23,43,13,1020997,13,3,3,17,3,7253,7,13,6421,19,13,3,19,3,3,43,47,59,7,26339,11439383,19,3,29]),
  (273698884,[541,3,23,107473,2437,157,349471,6873467,4057,3,3,7,3,13,59,97,2324941,7,7,3,13,3,3,11,29,4391041,23,19,2227727,7011733,3,11]),
  (273699088,[2273,3,53,19,5339693,13721,9160471,131,3661391,3,3,26399,3,3833,23477353,17,11,421,53,3,17,3,3,7,7,61,43,3584723,11,1892399,3,5393]),
  (273699908,[1482461,3,17,17,7,235289,103561,7,19,3,3,19,3,863,1873,173,157,103,218987,3,2351,3,3,13,283,11,6189137,17011,13,14461961,3,2621]),
  (273962068,[1123,3,7,13,11,449,41801,1376071,379,3,3,71,3,29,19,7,179,13,151,3,97,3,3,2333,19,11,241,593,7,17,3,107]),
  (274027796,[100267,3,7,13,283,19,1279,19,4177,3,3,17,3,569,47,7,97,13,101,3,61,3,3,53,61511,73951,67,953,7,10531,3,241]),
  (285212740,[7,3,857,1481,131,3967,13,67,13,3,3,821,3,17,7,13,17,306329,13,3,53,3,3,17,283,17,7,263,29,359,3,8819]),
  (285212948,[7,3,19,257,43,258569,13,12479,13,3,3,29,3,2297,7,13,11,5009,13,3,487,3,3,769,17,79,7,103,11,1033,3,157]),
  (285217108,[7,3,17,17,19,23,13,383,13,3,3,283,3,503,7,13,11,23423203,13,3,92479,3,3,156539,104549,59,7,659,11,71,3,61]),
  (285229124,[491,3,23,19,86161,15193,17,3739,43,3,3,443,3,634471,59,73,1181,131,11,3,97,3,3,7,7,13,23,1553,193,33413,3,11]),
  (285234256,[16831,3,89,191,227,7,149,59,7,3,3,19,3,101,1223,78889,7,109,9833,3,7,3,3,23,281,61,29,7,3391,681091,3,7]),
  (285279232,[71,3,19,11,29,17,9811,71429,11,3,3,7,3,13,2767,59,19,7,7,3,13,3,3,13721,11,1103,316853,347,2341,23,3,8839]),
  (285279248,[7,3,59,1789,9733,4753997,13,27109,13,3,3,71,3,619,7,13,11,23,13,3,1879,3,3,19,932207,40819,7,29,11,307,3,23]),
  (285279508,[7,3,6207403,389,17,463,13,257,13,3,3,347,3,4554983,7,13,11,12967,13,3,228611,3,3,383,61,23,7,1109,11,761,3,59]),
  (285295700,[52387,3,7,2137,197569,263729,139,29,681497,3,3,79,3,17,2777,7,17,19,19889,3,19,3,3,13,107,17,19,43,7,19,3,61]),
  (285299984,[19,3,11,2173519,47,7,179,191,7,3,3,11,3,31567,11,181,7,139,963481,3,7,3,3,23,383,109,659,7,509,59,3,7]),
  (285300032,[1193,3,179,11,17,1039,1429,79,11,3,3,7,3,13,29,907,47,7,7,3,13,3,3,5231,11,131,2502373,1862923,2999,659,3,89]),
  (285492484,[19,3,88667,211,79,106637,229,431,22741,3,3,7,3,13,17761,22312883,17,7,7,3,13,3,3,11,23,17,73,23,1151,24593,3,11]),
  (285557824,[50551,3,1901,19,7,359,53,7,467,3,3,13,3,151,23,3851,13,3570191,11,3,20693,3,3,11,127,29,16361,1361,107,17,3,11]),
  (286283092,[139,3,23,11,223,43,113,3457,11,3,3,7,3,13,563,1657,1873,7,7,3,13,3,3,43,11,113623,23,173,47,317,3,199]),
  (286328068,[79,3,10763741,6067,3433,17,1453,13613,23,3,3,59,3,389,28211,1429,11,17,19,3,199,3,3,7,7,29,1542377,2383,11,1933,3,1249]),
  (286343504,[93949,3,11,23,101,11,17,2179,83,3,3,11,3,881,11,47,653,2089,59,3,69467,3,3,7,7,3221,13,1523,1385873,6329,3,331]),
  (286348544,[353,3,11,43,7,11,1697,7,539267,3,3,11,3,23,11,53,3963293,149,19,3,269,3,3,13,17,84163,17,59,13,293,3,6247]),
  (286523476,[307,3,29,191,521,179,2633,83,1129,3,3,277427,3,107,17,2467,23,137,101,3,149,3,3,7,7,241,13,70607,8363,160553,3,2099]),
  (286528784,[7,3,11,311,19,11,47,2743943,40387,3,3,11,3,17,7,71,17,113149,17789,3,23,3,3,17,97,17,7,14440661,1327,13,3,1201]),
  (286543952,[71,3,19477,11,7,89,1447,7,11,3,3,13,3,2083,19,7839883,13,32933,16057,3,23,3,3,354539,11,29,197,113,75611,17,3,4919]),
  (286545236,[23,3,7,13,73,17,3011,211,86851,3,3,4691,3,229,59,7,87277,13,101,3,2944229,3,3,997,661,23,523,1061569,7,7879,3,19]),
  (286589972,[19,3,209771,11,7,17,29,7,11,3,3,13,3,3418351,450287,479,13,17,59,3,7573,3,3,967,11,79,151,29,478253,67,3,181]),
  (286590016,[16033,3,71,313,89,5273,431,97,19,3,3,7,3,449,27691,83,800557,7,7,3,1109,3,3,61,13,13,67,53,17,114043,3,23]),
  (286593344,[277,3,11,12997513,19,11,14563,107,5881,3,3,7,3,47,11,28349,1367,7,7,3,152953,3,3,67,13,13,5087,32119,1559,127,3,20359]),
  (286594112,[1021,3,13,7,3229,227,647,13,11,3,3,103,3,7,6481,4397,23,3739,1193,3,2699,3,3,53,11,12301,89,13,401,7,3,677]),
  (286605328,[13,3,53,19,1039,3361,626051,4187123,83,3,3,7,3,797,17,43,11,7,7,3,1962307,3,3,29,20233,23,113,151,11,13,3,6247]),
  (286609424,[353,3,11,7,13,11,17,739,61,3,3,11,3,7,11,5573,653,19,29,3,19,3,3,8699,617,137,19,317,131,7,3,13]),
  (286610692,[109,3,317,11,167,103,947,73,11,3,3,7,3,13,397,19,23,7,7,3,13,3,3,1021,11,19,17,1657,80611,7990597,3,1815731]),
  (289476688,[7,3,32099,19,23,43,13,107069,13,3,3,17,3,29,7,13,11,383,13,3,97,3,3,43,349,107,7,281,11,73,3,4111]),
  (289476928,[84793,3,13829,29717,29,2677,137,83,17,3,3,73,3,2136557,223,61,11,127,47,3,277,3,3,7,7,59,5233,101,11,12792469,3,563])
]

def phobChunk4 : List (Nat × List Nat) := [
  (289685764,[109,3,307,43,9817,191,79,36919,19,3,3,7,3,13,401,121631,17993873,7,7,3,13,3,3,11,602603,2259133,8243,180491,89,79,3,11]),
  (289738816,[8807,3,7,13,3529,6221,419,131,6874111,3,3,4750723,3,17,2309,7,17,13,19,3,8971,3,3,17,53,17,59,523,7,2127751,3,83]),
  (289739792,[9949,3,419189,11,79,19,8531279,19,11,3,3,7,3,13,109,29,17,7,7,3,13,3,3,17,11,17,47,317,19,337,3,463]),
  (289755140,[9791,3,13,407359,7,127,47,7,17,3,3,19,3,29,110479,516227,73,809,15760471,3,284917,3,3,499,2129,571,19323709,13,26446531,43,3,67]),
  (290455636,[7759,3,7,13,47,197,491,113,19,3,3,19,3,101,70849,7,103,13,317,3,83,3,3,1447,2911771,15667,900169,2477,7,727,3,15132211]),
  (290455876,[7,3,103,836239,53,2014609,71429,17,61,3,3,311,3,3343,7,19,83,1553,23,3,127,3,3,163,443,19,7,173,23,13,3,47]),
  (290456848,[1423,3,5630257,692281,127,419,6761,197,19,3,3,7,3,1451,71,47,11,7,7,3,3817579,3,3,83,701,43,29,1021,11,353,3,29]),
  (290460692,[7,3,4457,11,29,13,283,233,11,3,3,59,3,17,7,19,17,3001,163,3,53,3,3,17,11,17,7,191,3850241,1321,3,863123]),
  (290472004,[15227,3,113,2339,19,10937,383,59,868691,3,3,7,3,13,17,373,101293,7,7,3,13,3,3,11,1753,61,1277,25183,7824203,2346137,3,11]),
  (290521360,[11,3,13,7,17,2557,103,13,29,3,3,2531527,3,7,28751,7226123,23,1097,644159,3,11,3,3,3461,73,47,12473,13,29,7,3,19]),
  (290525188,[1109,3,53,7,43,79,61,5470631,23,3,3,7005203,3,7,17,383527,11,19,53,3,19,3,3,71,408203,373,13,197,11,7,3,29]),
  (290526272,[60077,3,1169827,11,13,7,17,29,7,3,3,563,3,223,13,23,7,19,314329,3,7,3,3,103,11,151,19,7,2441,19,3,7]),
  (290526532,[61,3,223,11,13,7,389,677,7,3,3,211,3,1483,13,3120703,7,53,1117157,3,7,3,3,45821,11,311,89,7,9643,887,3,7]),
  (290538496,[67,3,211,127,7,61,23,7,21157,3,3,2819,3,1289,19,17,43,253447,4289,3,17,3,3,13,19,79,219607,7937,13,61,3,44633]),
  (290717696,[7,3,2861,43,193,167,59,67,191,3,3,427117,3,229,7,2531,93557,19,17,3,19,3,3,23,71,1107727,7,17,502973,13,3,223]),
  (290722132,[23,3,13,7,1132969,47,79,13,11,3,3,1523,3,7,19,83,78229,881,61,3,113,3,3,59,11,23,43,13,6353,7,3,28771]),
  (290722820,[17,3,7,853,13382449,151,293,71,29,3,3,108751,3,191,24841,7,59,23,17,3,2837,3,3,1889,13,13,83,17,7,47,3,23]),
  (290735188,[149,3,7,13,11,821,2333,43,12251,3,3,8563,3,1151,220217,7,487,13,47,3,61,3,3,16646863,47,11,73,6977,7,263,3,97]),
  (290783504,[197,3,11,807127,233,11,10271,83,109,3,3,7,3,17,11,1699,17,7,7,3,53,3,3,17,13,13,73,3221,1824839,1753,3,857]),
  (290788672,[389,3,7,11,167,23,1987,75029,11,3,3,19,3,1069,29,7,131,199,139,3,29,3,3,79,11,349,13,6011413,7,1487,3,577]),
  (290804032,[5821,3,13,7,17,19,29,13,11,3,3,1129,3,7,79,821,53,23,337,3,83,3,3,379,11,2857,70843,13,19,7,3,23]),
  (335545604,[67,3,477409,101957,1102069,73,3294667,23,3761,3,3,7,3,13,10513,107,2357,7,7,3,13,3,3,11,32189,109,83,359,3701,181,3,11]),
  (335614036,[89,3,19,229,7,37313,51257,7,193,3,3,349,3,13,61,1693,19,79,101,3,13,3,3,7540063,2809717,334493,181,3881,937,17,3,59]),
  (335627348,[52103,3,523,89,7,379,23,7,139091,3,3,20383369,3,13,367,2749,3615583,331,353,3,13,3,3,167,17,11,17,8774497,587,131,3,19]),
  (335806736,[1531,3,211,36073,53,17,29,89,163,3,3,2602451,3,863867,19,67,281,17,18911,3,145381,3,3,7,7,73,13,29,59,333131,3,54563]),
  (335807824,[7,3,29,61,30113,67,23,1151,59,3,3,1453,3,337609,7,229,139267,1013,11,3,131,3,3,11,17,205913,7,823,13,401,3,11]),
  (335811584,[17,3,137,23,103,481009,1759,227,293,3,3,7,3,13,19,59333,53,7,7,3,13,3,3,11,19,13469,1237,17,59,127,3,11]),
  (335823172,[13,3,241,43,181,79,30853,139,2207,3,3,7,3,11,102911,11,71,7,7,3,17,3,3,2693,918647,7057,19,11,229,11,3,127]),
  (335823872,[7,3,1867,173,19,109,13,10859,13,3,3,3307,3,11,7,11,171079,17834233,13,3,2113,3,3,1019,53,307,7,11,47,11,3,449]),
  (335823952,[13,3,59,158923,131,641,7309,97,2273,3,3,7,3,11,19,11,1217,7,7,3,43,3,3,29,19,1646737,1171,11,17,11,3,149351]),
  (336598352,[23,3,13,7,199,61,1009,13,11,3,3,328633,3,7,12919,12241,1241491,43,19,3,16843,3,3,17279783,11,23,127,13,2843,7,3,47]),
  (336659732,[17,3,809,11,7,163,1847,7,11,3,3,13,3,67,73,16573,13,2103769,17,3,107,3,3,421,11,24547,1356473,17,59,877,3,349]),
  (336678992,[8065793,3,17,11,23,7,137,113,7,3,3,67,3,379,79,29,7,83,107,3,7,3,3,953,11,2551,59,7,4567,103,3,7]),
  (336680192,[1993,3,29,11,11621,43,1777,15394823,11,3,3,7,3,13,19,206501,16057,7,7,3,13,3,3,43,11,67,61,73,1826171,10314341,3,227]),
  (336855296,[17,3,5189543,19,12547,9238477,2939683,88771,1063,3,3,7,3,337,1022179,43,2355719,7,7,3,349,3,3,109297,13,13,173,17,101,193,3,191]),
  (336855376,[2273,3,149,1623053,7,1723,1887463,7,29,3,3,947,3,15191633,2137,5419,3091747,127,101,3,43,3,3,593141,73,53,1861,7793,29,30990551,3,919]),
  (336855380,[13711,3,56701,7,71,43,281,17,131,3,3,1367,3,7,113,47,109,149,19,3,13,3,3,43,4057,367,73,2161,23,7,3,8933]),
  (336856388,[262151,3,17,17,11,19,227,19,818143,3,3,7,3,751,167,367,8591041,7,7,3,113,3,3,49123,13,11,1039,8568851,19,1663,3,223]),
  (336871492,[13,3,89,109,103,3989,193,2143,79,3,3,7,3,11,211,11,2521,7,7,3,43,3,3,59,53,129001,133157,11,7243,11,3,8291]),
  (336871684,[950681,3,43,61,7,29,53,7,5221829,3,3,13,3,1071157,557,29,13,67,11,3,2393,3,3,11,23,67,7649,23,101,83,3,11]),
  (336872512,[15149,3,12671,19,193,7,1229,1914061,7,3,3,23,3,11,17,11,7,488821,101,3,7,3,3,1951,29,89,3499,7,59,11,3,7]),
  (336875540,[1301,3,7,10427,59,17,509,7592393,47,3,3,2003,3,19,1388227,7,1283,17,293,3,204107,3,3,13,197,97,47,5856139,7,1601,3,109]),
  (336942400,[73,3,47,75013,19,7,947,1831,7,3,3,461,3,1856821,29,233,7,653,983,3,7,3,3,13121,997,59,410063,7,939713,17,3,7]),
  (339738896,[17,3,7,13,347,11217187,163,47,19,3,3,19,3,241,5641,7,7621,13,17,3,23,3,3,67,29,1571,2861,17,7,12973,3,59]),
  (339738944,[601,3,13,7,71,881,15923,13,163,3,3,97,3,7,239,625451,17,19,11,3,19,3,3,11,1627,17,19,13,4993,7,3,11]),
  (339755072,[7,3,103,311,59341,179,13,17,13,3,3,23,3,11,7,11,47,34231,13,3,880571,3,3,61,127,20183,7,11,59,11,3,571]),
  (339756116,[111143,3,23,233,61,2069,857,11,499,3,3,89,3,17,2161,79,17,11,3169,3,108707,3,3,7,7,13,23,8344001,167,83,3,24635903]),
  (339804160,[7,3,8647,283,1017479,2153,13,15667,13,3,3,113,3,19,7,13,4127,79337,13,3,23,3,3,29,83,19230059,7,204749,569,107123,3,3220603]),
  (339804176,[43,3,337,7,13,199,1767911,61,2852371,3,3,8287,3,7,13,19,17,39769,167,3,127,3,3,17,8979329,17,29,1049,1292029,7,3,13]),
  (339805252,[7,3,103,2657,49499,35753,13,23,13,3,3,233,3,11,7,11,1229,59,13,3,17,3,3,23977,2917,19,7,11,71,11,3,311]),
  (339805460,[7,3,3873367,101,1096057,1811,13,17,13,3,3,1489,3,9103,7,13,14815733,293,13,3,83,3,3,9323,3181,1423,7,109,1493,113,3,97]),
  (339820816,[704839,3,71,7,13,109,15083,29,541,3,3,17,3,7,13,10302217,757661,19,650933,3,19,3,3,967,251,71,19,7505011,79,7,3,13]),
  (340005968,[307,3,7,13,11,293081,1999,47,272971,3,3,1559,3,998111,17,7,53,13,19,3,79,3,3,449,24071,11,137,665921,7,48799,3,7416809]),
  (340070656,[29,3,7,13,17,96289,331,2399,73,3,3,5669,3,728969,691,7,397633,13,19,3,149,3,3,281,103,251,1823,79,7,751,3,9249907]),
  (340071508,[3659,3,317,7,11,288109,2003,859,71,3,3,283,3,7,13,1123,23,137,1759,3,349,3,3,149,19,11,10613,43,157,7,3,13]),
  (340082768,[7,3,13,17,11,331,131,13,1123,3,3,97,3,8849,7,183823,19,3180677,3803,3,42181,3,3,83,89,11,7,13,773,29881,3,35593]),
  (340083028,[7,3,13,953,11,4441,79,13,281,3,3,23,3,29,7,6833,1319,32059,17,3,61819,3,3,1607,233,11,7,13,78439,23,3,227]),
  (340083712,[7,3,153641,1777,2347,8089,13,29,13,3,3,23,3,11,7,11,97,47,13,3,67411,3,3,245747,61,211,7,11,3671,11,3,19]),
  (340088068,[43,3,6032317,101,11,7,2851,48889,7,3,3,389,3,17,962921,773,7,397,23,3,7,3,3,17,61,11,701,7,23,48121,3,7]),
  (340803664,[2925389,3,198241,293,7,86729,6389,7,1847,3,3,13,3,17998499,49207,157,13,19,11,3,19,3,3,11,277,16866691,19,14051,15131,19,3,11]),
  (340804864,[59,3,162821,83,13,7,466303,29,7,3,3,4951,3,89,13,2267,7,137,11,3,7,3,3,11,43,307,257,7,5503,157,3,7])
]

def phobChunk5 : List (Nat × List Nat) := [
  (340807684,[13,3,7,17,3753031,19,67,19,241,3,3,43,3,701,181,7,409,23,11,3,281,3,3,11,787,13771081,1979,113,7,13,3,11]),
  (340853056,[47,3,5345569,404969,181,61,139,257,17,3,3,7,3,239,131,20532167,9497,7,7,3,43,3,3,2531,13,13,12049241,397,1051,61,3,1693]),
  (340870160,[7,3,401,3461,12983,351217,13,89,13,3,3,167,3,29,7,13,180413,2667569,13,3,53,3,3,19,23,16759,7,23,859,17,3,941]),
  (341053460,[7,3,101,83117,17,31069,13,647,13,3,3,1078841,3,1151,7,13,173,29,13,3,382769,3,3,8317,8258249,22381,7,239,59,43,3,659]),
  (341053712,[193,3,13,7,53,17,4051,13,11,3,3,89,3,7,23,691,43,17,649849,3,19,3,3,61,11,127,19,13,787057,7,3,9883]),
  (341070148,[991,3,7,13,11,11689,22877,4957,887,3,3,463,3,18047,29,7,153469,13,61,3,17,3,3,173,5532053,11,157,5751377,7,2311,3,257]),
  (341071108,[4841849,3,79,29,7,66697,347,7,27239,3,3,873781,3,19751,67,366461,9649,47,244747,3,361871,3,3,13,17,11,17,6781,13,269,3,61]),
  (341119316,[157,3,144593,51679,6778379,1831,91079,117619,29,3,3,113,3,8221,291661,17,31601,19,47,3,17,3,3,7,7,193,13,127,29,19,3,21383]),
  (341120020,[7,3,13759,1447,787,71,13,31981,13,3,3,14234809,3,69233,7,13,59,67,13,3,233,3,3,1163,53,19,7,17,1093,263287,3,209971]),
  (341131604,[487,3,7,17,577427,29,2351,73,5227,3,3,9451553,3,91139,1855349,7,863,2352583,11,3,1191727,3,3,11,181063,167,241,79,7,59,3,11]),
  (341135620,[7,3,17,17,4219,389,13,4107953,13,3,3,29,3,191,7,13,61,73,13,3,113,3,3,233,491,2810161,7,19,181,43,3,3559]),
  (352392464,[29,3,11,101,53,7,73,226901,7,3,3,11,3,36469,11,79,7,1721,151,3,7,3,3,817933,83,71,233,7,887,157,3,7]),
  (352392512,[211,3,90803,11,19,89,241,23,11,3,3,7,3,13,181,35027,193,7,7,3,13,3,3,53,11,73,6551,21061,17179829,17,3,307]),
  (352584788,[20407,3,2293,7,11,17,97,23,59,3,3,3391,3,7,13,67,2027,17,56963,3,347,3,3,22349,2617,11,107,1759,2085227,7,3,13]),
  (352585040,[17,3,347,19,23,7,307,761,7,3,3,43,3,139,2652367,8087,7,10267,17,3,7,3,3,19687,89,6614759,449,7,199,157,3,7]),
  (352588804,[13,3,7,19,47,17,769,1021,163,3,3,873877,3,277,607,7,145441,17,11,3,101,3,3,11,727,79,43,181,7,13,3,11]),
  (352601092,[1193,3,13,13425403,7,547,24223,7,1176557,3,3,188323,3,11,47,11,59,19,79,3,17,3,3,8623,1665929,43,19,11,677,11,3,127717]),
  (352654592,[1811,3,313,11,6971897,17,29,19,11,3,3,7,3,13,103,173,61,7,7,3,13,3,3,3637,11,474319,71,29,19,3259,3,409]),
  (352666948,[503,3,29,7,11,53,17,23,293,3,3,138163,3,7,13,59,887,3947,159421,3,349,3,3,19,2963,11,35603,103811,79,7,3,13]),
  (352669972,[7,3,8803,11,107,1460033,97,29,11,3,3,17,3,19,7,17681,261791,5741,457,3,34631,3,3,53,11,3433,7,79,133873,23,3,30703]),
  (352670980,[19,3,13,1163,7,409,16049807,7,89,3,3,97,3,263,281,23,107,30307,472559,3,59,3,3,269,227,20161,6945193,13,53,751,3,17]),
  (353370452,[247717,3,157,11,7,6960169,181,7,11,3,3,13,3,9501391,47,1628947,13,19,1297,3,19,3,3,23,11,103,17,292091,34871,19,3,127]),
  (353371156,[3821,3,17,17,29,7,43,23,7,3,3,102983,3,23,43,19,7,769,433,3,7,3,3,659,691,19,709,7,1001353,157,3,7]),
  (353374532,[5507,3,5805439,11,359,907,1951,103,11,3,3,7,3,13,4561,383,107,7,7,3,13,3,3,11783,11,182467,353,6870119,17,53,3,157]),
  (353390852,[13,3,7,11,2791,79,599,79039,11,3,3,5779199,3,17,6949,7,17,727,5659,3,499,3,3,17,11,17,827,3769,7,13,3,47]),
  (353452096,[23,3,114649,7,13,277,1039037,673,7907,3,3,13775539,3,7,13,334727,17,6311,53281,3,1249,3,3,17,53,17,4937,487,16550747,7,3,13]),
  (353452304,[19,3,11,7,13,11,487,383,2689,3,3,11,3,7,11,120641,114113,79,112967,3,71,3,3,10007,17,4574761,17,1741,28062649,7,3,13]),
  (353453140,[103,3,7,17,677,3259,863323,3947,15773,3,3,23,3,3137,73,7,92459,325333,967,3,43,3,3,13,1097,574657,135391,67,7,23,3,59]),
  (353636672,[17,3,13,7,263,2789063,547,13,11,3,3,151,3,7,59,108217,23,19,17,3,19,3,3,211,11,683,19,13,79,7,3,77527]),
  (353637392,[47,3,53,11,139,79,3761,29,11,3,3,7,3,13,1451,17,71,7,7,3,13,3,3,97,11,58603,907,15198779,23,809,3,36607]),
  (353648644,[991,3,9689,43,113,863,17,23,181,3,3,53,3,19,89,977,83,29,11,3,163,3,3,7,7,13,376793,607,101,1531,3,11]),
  (353654096,[29,3,7,13,8429,71,89,59,12473,3,3,1040651,3,47,1109,7,821,13,101,3,23,3,3,409,151,829,163,79,7,127,3,17]),
  (353701972,[1739443,3,139,11,229,7,2111,71,7,3,3,17,3,193,19,2521,7,727,23,3,7,3,3,43,11,47,9283,7,23,2287,3,7]),
  (353702996,[223,3,17,7,13,2433443,71,811,2007961,3,3,277,3,7,13,23,29,67,853,3,2107289,3,3,2179,1987,67,661,569,193,7,3,13]),
  (356517124,[7,3,307,59,1719209,13,477073,47,17,3,3,23,3,653,7,7793,89,1013,11,3,509,3,3,11,19,103,7,73,83,23,3,11]),
  (356521028,[582227,3,1423,3833,11,83,17597,89,17,3,3,13,3,71,15401,4663,13,599,103,3,8689,3,3,7,7,11,313,87313,2579,43,3,61]),
  (356532304,[19,3,17,17,17299,109,10709,190367,419,3,3,106261,3,97,20159369,18976157,712133,3581,11,3,113,3,3,7,7,13,839,257,53,173,3,11]),
  (356536640,[19,3,443,7,43,17,2531,22543,23,3,3,4363,3,7,71,4019,83,17,98419,3,9934451,3,3,991,53,509,13,1117,5791,7,3,137]),
  (356582672,[105667,3,19,11,79,191,359,23,11,3,3,7,3,13,29,3404441,19,7,7,3,13,3,3,67,11,353,107,3989,2269,24023,3,7589]),
  (356586772,[13,3,7,11,113,241,677,569,11,3,3,884269,3,17,599,7,17,19,1667,3,19,3,3,17,11,17,19,23604253,7,13,3,2401571]),
  (356598800,[17,3,13,659,7,2283887,461299,7,58913,3,3,1033,3,109,173,19,997123,97,17,3,59,3,3,337,3257,19,23,13,4159,113,3,647]),
  (356602960,[2083,3,13,179,7,467,2677,7,23,3,3,22283,3,19,8353,401,103,713059,59,3,1326359,3,3,163,17,61,17,13,31489,1327,3,6574853]),
  (356779012,[1726339,3,319147,7,43,823,5099,29,23,3,3,21467,3,7,4021,11,17,17231,379,3,10259,3,3,17,4662611,17,13,11,139,7,3,140411]),
  (356779028,[191,3,167,43,11,7,11467,6263,7,3,3,379,3,59,47,79,7,71,421,3,7,3,3,6661,7591,11,1698971,7,2857,23315923,3,7]),
  (356794372,[10913687,3,13,19541,7,1759,23,7,293,3,3,479,3,11,17431891,11,15401,329321,19423,3,2833,3,3,498361,353,242083,113,11,17,11,3,2819]),
  (356799748,[67,3,891967,101,11,47,2441,7408097,7854313,3,3,13,3,2083,17,157,13,19,163,3,19,3,3,7,7,11,19,23,8452819,19,3,467]),
  (356799764,[13,3,7,139,53,17,71,149,29,3,3,421,3,19,127,7,59,17,11,3,41621,3,3,11,47,2713,23,211,7,13,3,11]),
  (356844880,[53617,3,67,83,59,7,1199993,43,7,3,3,439,3,6491,227,25931,7,89,197,3,7,3,3,23,67601,132947,61,7,71,17,3,7]),
  (356861008,[107,3,2393,7,11,17,23,10861,19,3,3,19,3,7,13,179,79,17,65881,3,131,3,3,47,17059429,11,29,83,7101329,7,3,13]),
  (356864080,[151,3,7,67,17,25943,29,1327,2083,3,3,6211,3,79,53,7,71,563,313,3,23827,3,3,13,9379159,241,23,29,7,1487,3,34511]),
  (356864320,[7,3,9331501,419,23,43,13,457,13,3,3,35407,3,17,7,13,17,53,13,3,30977,3,3,17,1246181,17,7,19,859,32203,3,109211]),
  (356865088,[83,3,223,163,11,7,17,47,7,3,3,168559,3,3701,19,691,7,241,29,3,7,3,3,613,19,11,601,7,34519,383,3,7]),
  (357564740,[157,3,149,593,50023,179,23,1607,17,3,3,757,3,317,9629,293,127,1913,3352837,3,13249,3,3,7,7,182503,29,269,17450357,1780447,3,19]),
  (357565700,[2039,3,7,101,29,19,1362181,19,1229,3,3,67,3,17,613,7,17,4527007,63719,3,43,3,3,17,13,13,787,47,7,97,3,563]),
  (357582164,[23,3,53,43,389,4987,3189779,1825513,181,3,3,7,3,13,109,201107,828431,7,7,3,13,3,3,11,47,23,311,257003,167,139,3,11]),
  (357647440,[7,3,347,47,29,23,13,116351,13,3,3,701,3,17,7,13,17,5669,13,3,2503,3,3,17,3301,17,7,751,109,21143,3,127]),
  (357844288,[7,3,43,601,11,19,2503,17,47,3,3,227,3,123307,7,14591,103,83,13151,3,173,3,3,1889579,23,11,7,23,19,13,3,479]),
  (357897280,[709,3,47,97,8623,269,2957,73,109,3,3,43,3,7756597,1361,49193,67,23,397,3,47,3,3,7,7,107,137,19,5749993,2909,3,23]),
  (357908752,[1613,3,43,11,7,239,2585161,7,11,3,3,13,3,241,6793,19,13,7109,751,3,109,3,3,47,11,19,20323,23,17,97,3,443]),
  (357912832,[156269,3,439,11,181,51893,20477,47,11,3,3,7,3,13,83,3121,29,7,7,3,13,3,3,3614041,11,6211,223,194899,53,29,3,17]),
  (357912836,[19,3,47,43,6971,7,1783,618587,7,3,3,821747,3,223,2039,73,7,61,25667,3,7,3,3,1409,17,103,17,7,971,53,3,7])
]


private def extraNested : List (List (ℕ × ℕ)) :=
  extraGrp0 ++ extraGrp1 ++ extraGrp2 ++ extraGrp3 ++ extraGrp4

private def extraAll : List (ℕ × ℕ) := extraNested.flatten

private def phobAll : List (ℕ × List ℕ) :=
  phobChunk0 ++ phobChunk1 ++ phobChunk2 ++ phobChunk3 ++ phobChunk4 ++ phobChunk5

private lemma extraGrp0_len : (extraGrp0.map List.length).sum = 876 := by rfl
private lemma extraGrp1_len : (extraGrp1.map List.length).sum = 876 := by rfl
private lemma extraGrp2_len : (extraGrp2.map List.length).sum = 876 := by rfl
private lemma extraGrp3_len : (extraGrp3.map List.length).sum = 876 := by rfl
private lemma extraGrp4_len : (extraGrp4.map List.length).sum = 845 := by rfl

private lemma extraAll_len : extraAll.length = 4349 := by
  simp only [extraAll, extraNested, List.length_flatten, List.map_append, List.sum_append,
    extraGrp0_len, extraGrp1_len, extraGrp2_len, extraGrp3_len, extraGrp4_len]

private lemma phob_len0 : phobChunk0.length = 61 := by rfl
private lemma phob_len1 : phobChunk1.length = 61 := by rfl
private lemma phob_len2 : phobChunk2.length = 61 := by rfl
private lemma phob_len3 : phobChunk3.length = 61 := by rfl
private lemma phob_len4 : phobChunk4.length = 61 := by rfl
private lemma phob_len5 : phobChunk5.length = 61 := by rfl

private lemma phobAll_len : phobAll.length = 366 := by
  simp only [phobAll, List.length_append, phob_len0, phob_len1, phob_len2, phob_len3, phob_len4, phob_len5]

private lemma extraGrp_s0 : isStrictSortedNested none (extraGrp0.map (List.map Prod.fst)) = true := by rfl
private lemma extraGrp_s1 : isStrictSortedNested none (extraGrp1.map (List.map Prod.fst)) = true := by rfl
private lemma extraGrp_s2 : isStrictSortedNested none (extraGrp2.map (List.map Prod.fst)) = true := by rfl
private lemma extraGrp_s3 : isStrictSortedNested none (extraGrp3.map (List.map Prod.fst)) = true := by rfl
private lemma extraGrp_s4 : isStrictSortedNested none (extraGrp4.map (List.map Prod.fst)) = true := by rfl

private lemma extraGrp_rng0 : extraGrp0.all (fun blk => blk.all (fun item => Nat.ble 1364 item.1 && Nat.ble item.1 93628772)) = true := by rfl
private lemma extraGrp_rng1 : extraGrp1.all (fun blk => blk.all (fun item => Nat.ble 93719076 item.1 && Nat.ble item.1 286606352)) = true := by rfl
private lemma extraGrp_rng2 : extraGrp2.all (fun blk => blk.all (fun item => Nat.ble 286606592 item.1 && Nat.ble item.1 412719120)) = true := by rfl
private lemma extraGrp_rng3 : extraGrp3.all (fun blk => blk.all (fun item => Nat.ble 413156964 item.1 && Nat.ble item.1 629186948)) = true := by rfl
private lemma extraGrp_rng4 : extraGrp4.all (fun blk => blk.all (fun item => Nat.ble 629279012 item.1 && Nat.ble item.1 1072251780)) = true := by rfl

private lemma mem_flatten_rng {grp : List (List (ℕ × ℕ))} {lo hi : ℕ}
    (h : grp.all (fun blk => blk.all (fun item => Nat.ble lo item.1 && Nat.ble item.1 hi)) = true) :
    ∀ a ∈ grp.flatten.map Prod.fst, lo ≤ a ∧ a ≤ hi := by
  intro a ha
  rcases List.mem_map.mp ha with ⟨item, hitem, rfl⟩
  rcases List.mem_flatten.mp hitem with ⟨blk, hblk, hm⟩
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp h blk hblk) item hm
  simp only [Bool.and_eq_true] at h1
  exact ⟨Nat.le_of_ble_eq_true h1.1, Nat.le_of_ble_eq_true h1.2⟩

private lemma extraAll_nodup : (extraAll.map Prod.fst).Nodup := by
  apply isStrictSorted_nodup
  simp only [extraAll, extraNested, List.flatten_append, List.map_append]
  have hs0 : isStrictSorted (extraGrp0.flatten.map Prod.fst) = true := by
    rw [List.map_flatten]; exact (isStrictSortedNested_sound _ none extraGrp_s0).1
  have hs1 : isStrictSorted (extraGrp1.flatten.map Prod.fst) = true := by
    rw [List.map_flatten]; exact (isStrictSortedNested_sound _ none extraGrp_s1).1
  have hs2 : isStrictSorted (extraGrp2.flatten.map Prod.fst) = true := by
    rw [List.map_flatten]; exact (isStrictSortedNested_sound _ none extraGrp_s2).1
  have hs3 : isStrictSorted (extraGrp3.flatten.map Prod.fst) = true := by
    rw [List.map_flatten]; exact (isStrictSortedNested_sound _ none extraGrp_s3).1
  have hs4 : isStrictSorted (extraGrp4.flatten.map Prod.fst) = true := by
    rw [List.map_flatten]; exact (isStrictSortedNested_sound _ none extraGrp_s4).1
  have r0 := mem_flatten_rng extraGrp_rng0
  have r1 := mem_flatten_rng extraGrp_rng1
  have r2 := mem_flatten_rng extraGrp_rng2
  have r3 := mem_flatten_rng extraGrp_rng3
  have r4 := mem_flatten_rng extraGrp_rng4
  have h01 := isStrictSorted_append hs0 hs1 fun a ha b hb => by
    have := r0 a (List.mem_of_mem_getLast? ha)
    have := r1 b (List.mem_of_mem_head? hb)
    omega
  have h02 := isStrictSorted_append h01 hs2 fun a ha b hb => by
    have hm := List.mem_of_mem_getLast? ha
    have hlo := r2 b (List.mem_of_mem_head? hb)
    rcases List.mem_append.mp hm with hm0 | hm1
    · have := r0 a hm0; omega
    · have := r1 a hm1; omega
  have h03 := isStrictSorted_append h02 hs3 fun a ha b hb => by
    have hm := List.mem_of_mem_getLast? ha
    have hlo := r3 b (List.mem_of_mem_head? hb)
    rcases List.mem_append.mp hm with hm01 | hm2
    · rcases List.mem_append.mp hm01 with hm0 | hm1
      · have := r0 a hm0; omega
      · have := r1 a hm1; omega
    · have := r2 a hm2; omega
  exact isStrictSorted_append h03 hs4 fun a ha b hb => by
    have hm := List.mem_of_mem_getLast? ha
    have hlo := r4 b (List.mem_of_mem_head? hb)
    rcases List.mem_append.mp hm with hm02 | hm3
    · rcases List.mem_append.mp hm02 with hm01 | hm2
      · rcases List.mem_append.mp hm01 with hm0 | hm1
        · have := r0 a hm0; omega
        · have := r1 a hm1; omega
      · have := r2 a hm2; omega
    · have := r3 a hm3; omega

private lemma phob_s0 : isStrictSorted (phobChunk0.map Prod.fst) = true := by rfl
private lemma phob_s1 : isStrictSorted (phobChunk1.map Prod.fst) = true := by rfl
private lemma phob_s2 : isStrictSorted (phobChunk2.map Prod.fst) = true := by rfl
private lemma phob_s3 : isStrictSorted (phobChunk3.map Prod.fst) = true := by rfl
private lemma phob_s4 : isStrictSorted (phobChunk4.map Prod.fst) = true := by rfl
private lemma phob_s5 : isStrictSorted (phobChunk5.map Prod.fst) = true := by rfl

private lemma phob_b0_1 : ∀ a ∈ (phobChunk0.map Prod.fst).getLast?, ∀ b ∈ (phobChunk1.map Prod.fst).head?, a < b := by decide
private lemma phob_b1_2 : ∀ a ∈ (phobChunk1.map Prod.fst).getLast?, ∀ b ∈ (phobChunk2.map Prod.fst).head?, a < b := by decide
private lemma phob_b2_3 : ∀ a ∈ (phobChunk2.map Prod.fst).getLast?, ∀ b ∈ (phobChunk3.map Prod.fst).head?, a < b := by decide
private lemma phob_b3_4 : ∀ a ∈ (phobChunk3.map Prod.fst).getLast?, ∀ b ∈ (phobChunk4.map Prod.fst).head?, a < b := by decide
private lemma phob_b4_5 : ∀ a ∈ (phobChunk4.map Prod.fst).getLast?, ∀ b ∈ (phobChunk5.map Prod.fst).head?, a < b := by decide

private lemma phobAll_nodup : (phobAll.map Prod.fst).Nodup := by
  apply isStrictSorted_nodup
  simp only [phobAll, List.map_append]
  have hne1 : phobChunk1.map Prod.fst ≠ [] := by decide
  have hne2 : phobChunk2.map Prod.fst ≠ [] := by decide
  have hne3 : phobChunk3.map Prod.fst ≠ [] := by decide
  have hne4 : phobChunk4.map Prod.fst ≠ [] := by decide
  have s0 : isStrictSorted (phobChunk0.map Prod.fst) = true := phob_s0
  have s1 := isStrictSorted_append s0 phob_s1 phob_b0_1
  have s2 := isStrictSorted_append s1 phob_s2 (by rw [List.getLast?_append_of_ne_nil _ hne1]; exact phob_b1_2)
  have s3 := isStrictSorted_append s2 phob_s3 (by rw [List.getLast?_append_of_ne_nil _ hne2]; exact phob_b2_3)
  have s4 := isStrictSorted_append s3 phob_s4 (by rw [List.getLast?_append_of_ne_nil _ hne3]; exact phob_b3_4)
  have s5 := isStrictSorted_append s4 phob_s5 (by rw [List.getLast?_append_of_ne_nil _ hne4]; exact phob_b4_5)
  exact s5

private lemma extraGrp0_ok : extraGrp0.all (fun blk => blk.all checkExtraItem) = true := by rfl
private lemma extraGrp1_ok : extraGrp1.all (fun blk => blk.all checkExtraItem) = true := by rfl
private lemma extraGrp2_ok : extraGrp2.all (fun blk => blk.all checkExtraItem) = true := by rfl
private lemma extraGrp3_ok : extraGrp3.all (fun blk => blk.all checkExtraItem) = true := by rfl
private lemma extraGrp4_ok : extraGrp4.all (fun blk => blk.all checkExtraItem) = true := by rfl

private lemma extraAll_ok : ∀ item ∈ extraAll, checkExtraItem item = true := by
  intro item hm
  rcases List.mem_flatten.mp hm with ⟨blk, hblk, hitem⟩
  simp only [extraNested, List.mem_append] at hblk
  rcases hblk with (((h | h) | h) | h) | h
  · exact List.all_eq_true.mp (List.all_eq_true.mp extraGrp0_ok blk h) item hitem
  · exact List.all_eq_true.mp (List.all_eq_true.mp extraGrp1_ok blk h) item hitem
  · exact List.all_eq_true.mp (List.all_eq_true.mp extraGrp2_ok blk h) item hitem
  · exact List.all_eq_true.mp (List.all_eq_true.mp extraGrp3_ok blk h) item hitem
  · exact List.all_eq_true.mp (List.all_eq_true.mp extraGrp4_ok blk h) item hitem

private lemma phob_ok0 : phobChunk0.all checkPhobItem = true := by rfl
private lemma phob_ok1 : phobChunk1.all checkPhobItem = true := by rfl
private lemma phob_ok2 : phobChunk2.all checkPhobItem = true := by rfl
private lemma phob_ok3 : phobChunk3.all checkPhobItem = true := by rfl
private lemma phob_ok4 : phobChunk4.all checkPhobItem = true := by rfl
private lemma phob_ok5 : phobChunk5.all checkPhobItem = true := by rfl

private lemma phobAll_ok : ∀ item ∈ phobAll, checkPhobItem item = true := by
  intro item hm
  simp only [phobAll, List.mem_append] at hm
  rcases hm with (((((h | h) | h) | h) | h) | h)
  · exact List.all_eq_true.mp phob_ok0 item h
  · exact List.all_eq_true.mp phob_ok1 item h
  · exact List.all_eq_true.mp phob_ok2 item h
  · exact List.all_eq_true.mp phob_ok3 item h
  · exact List.all_eq_true.mp phob_ok4 item h
  · exact List.all_eq_true.mp phob_ok5 item h

theorem primeTypeCount_15_le : OMA.S_oeis_a267013.primeTypeCount 15 ≤ 1378294705 :=
  primeTypeCount_15_le_of_certs
    s2Const rfl (fun _ => rfl) (fun _ => rfl) s2Const_rec s2Const_sum
    m3Const rfl m3Const_0ne m3Const_rec m3Const_sum
    extraAll phobAll extraAll_len phobAll_len extraAll_nodup phobAll_nodup
    extraAll_ok phobAll_ok

end A267013Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a267013.main) := by
  intro h
  have h15 : OMA.S_oeis_a267013.primeTypeCount 15 = 1378294708 := h.2.1
  have hle : OMA.S_oeis_a267013.primeTypeCount 15 ≤ 1378294705 := A267013Proof.primeTypeCount_15_le
  omega
