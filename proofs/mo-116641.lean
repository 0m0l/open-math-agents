import OMAStatements.S_mo_116641
import Mathlib

namespace OMA.S_mo_116641

open Finset
open scoped BigOperators

-- A profile records how many unit cells at the bottom of each column
-- have already been filled. R consists of the squares still to place.
def Remaining (m n : ℕ) (hs : List ℕ) (R : Finset Square) : Prop :=
  hs.length = m ∧ (∀ q ∈ R, Fits m n q) ∧
    ∀ i j, i < m → j < n →
      (R.filter fun q => Covers q i j).card = if hs[i]! ≤ j then 1 else 0

def raiseColumns (hs : List ℕ) (x y s : ℕ) : List ℕ :=
  (hs.take x ++ List.replicate s (y + s)) ++ hs.drop (x + s)

lemma raiseColumns_length {hs : List ℕ} {x y s : ℕ} (h : x + s ≤ hs.length) :
    (raiseColumns hs x y s).length = hs.length := by
  have hx : x ≤ hs.length := by omega
  simp [raiseColumns, Nat.min_eq_left hx]
  omega

lemma get_raiseColumns {hs : List ℕ} {x y s i : ℕ}
    (h : x + s ≤ hs.length) (hi : i < hs.length) :
    (raiseColumns hs x y s)[i]! = if x ≤ i ∧ i < x + s then y + s else hs[i]! := by
  have hx : x ≤ hs.length := by omega
  have htake : (hs.take x).length = x := by simp [Nat.min_eq_left hx]
  have hprefix : (hs.take x ++ List.replicate s (y + s)).length = x + s := by simp [htake]
  let pre := hs.take x ++ List.replicate s (y + s)
  let post := hs.drop (x + s)
  have hi' : i < (pre ++ post).length := by
    change i < (raiseColumns hs x y s).length
    rwa [raiseColumns_length h]
  change (pre ++ post)[i]! = _
  rw [getElem!_pos (pre ++ post) i hi', getElem!_pos hs i hi]
  have hpre : pre.length = x + s := hprefix
  by_cases hi₁ : i < x
  · rw [if_neg (by omega), List.getElem_append_left (by omega)]
    change (hs.take x ++ List.replicate s (y + s))[i] = _
    rw [List.getElem_append_left (by omega), List.getElem_take]
  · by_cases hi₂ : i < x + s
    · rw [if_pos (by omega), List.getElem_append_left (by omega)]
      change (hs.take x ++ List.replicate s (y + s))[i] = _
      rw [List.getElem_append_right (by omega), List.getElem_replicate]
    · rw [if_neg (by omega), List.getElem_append_right (by omega)]
      have hd : i - pre.length < (hs.drop (x + s)).length := by
        simp only [List.length_drop]
        omega
      change (hs.drop (x + s))[i - pre.length]'hd = _
      rw [List.getElem_drop]
      congr 1
      omega

lemma cover_above {m n : ℕ} {hs : List ℕ} {R : Finset Square}
    (h : Remaining m n hs R) {q : Square} (hq : q ∈ R) {i j : ℕ}
    (hc : Covers q i j) : hs[i]! ≤ j := by
  obtain ⟨_, hm, hn⟩ := h.2.1 q hq
  have hp : 0 < (R.filter fun q => Covers q i j).card :=
    card_pos.mpr ⟨q, mem_filter.mpr ⟨hq, hc⟩⟩
  obtain ⟨⟨_, hix⟩, ⟨_, hjy⟩⟩ := hc
  have he := h.2.2 i j (by omega) (by omega)
  by_contra hn
  rw [if_neg hn] at he
  omega

lemma lowest_square {m n : ℕ} {hs : List ℕ} {R : Finset Square}
    (h : Remaining m n hs R) {x y : ℕ} (hx : x < m) (hy : y < n)
    (hxy : hs[x]! = y) (hmin : ∀ i < m, y ≤ hs[i]!)
    (hfirst : ∀ i < x, y < hs[i]!) :
    ∃ q ∈ R, q.x = x ∧ q.y = y ∧
      ∀ i, x ≤ i → i < x + q.side → hs[i]! = y := by
  have hp := h.2.2 x y hx hy
  rw [hxy, if_pos le_rfl] at hp
  obtain ⟨q, hq⟩ := card_pos.mp (show 0 < (R.filter fun q => Covers q x y).card by omega)
  obtain ⟨hqR, ⟨⟨hqx, hxr⟩, ⟨hqy, hyr⟩⟩⟩ := mem_filter.mp hq
  have hb := cover_above h hqR
    (show Covers q x q.y from ⟨⟨hqx, hxr⟩, le_rfl, by omega⟩)
  have hqy' : q.y = y := by omega
  have hl := cover_above h hqR
    (show Covers q q.x y from ⟨⟨le_rfl, by omega⟩, hqy, hyr⟩)
  have hqx' : q.x = x := by
    by_contra hne
    have := hfirst q.x (by omega)
    omega
  refine ⟨q, hqR, hqx', hqy', fun i hi hr => ?_⟩
  have hm := (h.2.1 q hqR).2.1
  have y_le := hmin i (by omega)
  have le_y := cover_above h hqR
    (show Covers q i y from ⟨⟨by omega, by omega⟩, hqy, hyr⟩)
  omega

lemma erase_square {m n : ℕ} {hs : List ℕ} {R : Finset Square}
    (h : Remaining m n hs R) {q : Square} (hq : q ∈ R)
    (hflat : ∀ i, q.x ≤ i → i < q.x + q.side → hs[i]! = q.y) :
    Remaining m n (raiseColumns hs q.x q.y q.side) (R.erase q) := by
  obtain ⟨hlen, hbounds, hcover⟩ := h
  obtain ⟨_, hright, _⟩ := hbounds q hq
  have hr : q.x + q.side ≤ hs.length := by omega
  refine ⟨(raiseColumns_length hr).trans hlen,
    fun r hm => hbounds r (mem_of_mem_erase hm), ?_⟩
  intro i j hi hj
  rw [get_raiseColumns hr (by omega)]
  have he := hcover i j hi hj
  have hfilter : (R.erase q).filter (fun r => Covers r i j) =
      (R.filter fun r => Covers r i j).erase q := by
    ext r
    simp only [mem_filter, mem_erase]
    tauto
  rw [hfilter]
  by_cases hcol : q.x ≤ i ∧ i < q.x + q.side
  · rw [if_pos hcol, hflat i hcol.1 hcol.2] at *
    by_cases hc : Covers q i j
    · have hm : q ∈ R.filter (fun r => Covers r i j) := mem_filter.mpr ⟨hq, hc⟩
      obtain ⟨_, hjl, hjr⟩ := hc
      rw [card_erase_of_mem hm, he, if_pos hjl, if_neg (by omega)]
    · have hm : q ∉ R.filter (fun r => Covers r i j) := by simp [hc]
      have hh : ¬ (q.y ≤ j ∧ j < q.y + q.side) := fun hrow => hc ⟨hcol, hrow⟩
      rw [erase_eq_of_notMem hm, he]
      by_cases hlow : q.y ≤ j
      · rw [if_pos hlow, if_pos (by omega)]
      · rw [if_neg hlow, if_neg (by omega)]
  · have hc : ¬ Covers q i j := fun hc => hcol hc.1
    have hm : q ∉ R.filter (fun r => Covers r i j) := by simp [hc]
    rw [if_neg hcol, erase_eq_of_notMem hm, he]

def emptyProfile (m : ℕ) : List ℕ := List.replicate m 0

lemma remaining_start {m n : ℕ} {R : Finset Square} (ht : Tiles m n R) :
    Remaining m n (emptyProfile m) R := by
  refine ⟨by simp [emptyProfile], ht.1, ?_⟩
  intro i j hi hj
  have hlen : i < (emptyProfile m).length := by simpa [emptyProfile] using hi
  rw [getElem!_pos (emptyProfile m) i hlen]
  simpa [emptyProfile] using ht.2 (⟨i, hi⟩, ⟨j, hj⟩)

-- The first uncovered cell is at the leftmost occurrence of the minimum height.
def bottom (hs : List ℕ) (n : ℕ) : ℕ := hs.min?.getD n

def firstColumn (hs : List ℕ) (n : ℕ) : ℕ := hs.idxOf (bottom hs n)

lemma bottom_spec {hs : List ℕ} {n : ℕ} (h : bottom hs n < n) :
    firstColumn hs n < hs.length ∧ hs[firstColumn hs n]! = bottom hs n ∧
      (∀ i < hs.length, bottom hs n ≤ hs[i]!) ∧
      ∀ i < firstColumn hs n, bottom hs n < hs[i]! := by
  have hmin : hs.min? = some (bottom hs n) := by
    cases he : hs.min? with
    | none => simp [bottom, he] at h
    | some a => simp [bottom, he]
  have hmem := List.min?_mem hmin
  have hi : firstColumn hs n < hs.length := List.idxOf_lt_length_iff.mpr hmem
  have hle : ∀ i < hs.length, bottom hs n ≤ hs[i]! := by
    intro i hi
    rw [getElem!_pos hs _ hi]
    exact (List.le_min?_iff hmin).mp le_rfl _ (List.getElem_mem hi)
  refine ⟨hi, ?_, hle, ?_⟩
  · rw [getElem!_pos hs _ hi]
    exact List.getElem_idxOf hi
  · intro i hil
    have hib : i < hs.length := by omega
    have hne : hs[i]! ≠ bottom hs n := by
      intro he
      have hti : i < (hs.take (firstColumn hs n)).length := by simp; omega
      have hm : bottom hs n ∈ hs.take (firstColumn hs n) := by
        refine List.mem_iff_getElem.mpr ⟨i, hti, ?_⟩
        rw [List.getElem_take, ← getElem!_pos hs i hib]
        exact he
      have := (List.mem_take_iff_idxOf_lt hmem).mp hm
      exact (Nat.lt_irrefl _) this
    exact lt_of_le_of_ne (hle i hib) (Ne.symm hne)

def runLength (hs : List ℕ) (x y : ℕ) : ℕ :=
  ((hs.drop x).takeWhile fun v => v == y).length

lemma le_runLength {hs : List ℕ} {x y s : ℕ} (hb : x + s ≤ hs.length)
    (hflat : ∀ i, x ≤ i → i < x + s → hs[i]! = y) : s ≤ runLength hs x y := by
  let L := hs.drop x
  have hlen : s ≤ L.length := by simp [L]; omega
  have ha : ∀ a ∈ L.take s, (a == y) = true := by
    intro a ha
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp ha
    have his : i < s := by simp at hi; omega
    rw [List.getElem_take] at he
    have hix : x + i < hs.length := by omega
    have hev : hs[x + i]! = a := by
      rw [getElem!_pos hs _ hix]
      simpa [L, Nat.add_comm] using he
    rw [← hev, hflat _ (by omega) (by omega), beq_self_eq_true]
  have happ := List.takeWhile_append_of_pos (l₂ := L.drop s) ha
  rw [List.take_append_drop] at happ
  unfold runLength
  change s ≤ (L.takeWhile _).length
  rw [happ, List.length_append, List.length_take, Nat.min_eq_left hlen]
  omega

def area (R : Finset Square) : ℕ := ∑ q ∈ R, q.side * q.side

def cells (m n : ℕ) : Finset (ℕ × ℕ) := range m ×ˢ range n

lemma card_coveredCells {m n : ℕ} {q : Square} (h : Fits m n q) :
    ((cells m n).filter fun p => Covers q p.1 p.2).card = q.side * q.side := by
  obtain ⟨_, hm, hn⟩ := h
  have he : ((cells m n).filter fun p => Covers q p.1 p.2) =
      Ico q.x (q.x + q.side) ×ˢ Ico q.y (q.y + q.side) := by
    apply Finset.ext
    rintro ⟨i, j⟩
    rw [mem_filter]
    unfold cells
    simp only [mem_product, mem_range, Finset.mem_Ico, Covers]
    omega
  rw [he, card_product, Nat.card_Ico, Nat.card_Ico]
  simp

lemma area_start {m n : ℕ} {R : Finset Square} (h : Tiles m n R) :
    area R = m * n := by
  calc
    area R = ∑ q ∈ R, ((cells m n).filter fun p => Covers q p.1 p.2).card :=
      sum_congr rfl fun q hq => (card_coveredCells (h.1 q hq)).symm
    _ = ∑ p ∈ cells m n, (R.filter fun q => Covers q p.1 p.2).card := by
      simp only [Finset.card_eq_sum_ones, sum_filter]
      exact Finset.sum_comm
    _ = ∑ _p ∈ cells m n, 1 := by
      refine sum_congr rfl fun ⟨i, j⟩ hp => ?_
      simp only [cells, mem_product, mem_range] at hp
      exact h.2 (⟨i, hp.1⟩, ⟨j, hp.2⟩)
    _ = m * n := by simp [cells, card_product]

lemma area_erase {R : Finset Square} {q : Square} (hq : q ∈ R) :
    area (R.erase q) + q.side * q.side = area R :=
  sum_erase_add R (fun q : Square => q.side * q.side) hq

-- Bit a of the mask records that a is a sum of at most k allowable squares.
def sideChoices : List ℕ := List.range' 1 23

def addSide (mask : ℕ) : List ℕ → ℕ
  | [] => mask
  | s :: ss => (mask <<< (s * s)) ||| addSide mask ss

def areaMask : ℕ → ℕ
  | 0 => 1
  | k + 1 => addSide (areaMask k) sideChoices

lemma testBit_addSide_keep {mask a : ℕ} (h : mask.testBit a = true) (ss : List ℕ) :
    (addSide mask ss).testBit a = true := by
  induction ss with
  | nil => exact h
  | cons s ss ih => simp [addSide, ih]

lemma testBit_addSide {mask a s : ℕ} (h : mask.testBit a = true) {ss : List ℕ}
    (hs : s ∈ ss) : (addSide mask ss).testBit (a + s * s) = true := by
  induction ss with
  | nil => simp at hs
  | cons t ss ih =>
    rcases List.mem_cons.mp hs with rfl | hs
    · simp [addSide, h]
    · simp [addSide, ih hs]

lemma areaMask_complete (k : ℕ) (R : Finset Square) (hk : R.card ≤ k)
    (hb : ∀ q ∈ R, 0 < q.side ∧ q.side ≤ 23) :
    (areaMask k).testBit (area R) = true := by
  induction k generalizing R with
  | zero =>
    have he : R = ∅ := card_eq_zero.mp (by omega)
    subst R
    decide
  | succ k ih =>
    by_cases he : R = ∅
    · subst R
      exact testBit_addSide_keep (ih ∅ (by simp) (by simp)) sideChoices
    · obtain ⟨q, hq⟩ := nonempty_iff_ne_empty.mpr he
      have hc := card_erase_of_mem hq
      have hpos := card_pos.mpr ⟨q, hq⟩
      have hr := ih (R.erase q) (by omega) (fun r hr => hb r (mem_of_mem_erase hr))
      have hm : q.side ∈ sideChoices := by
        obtain ⟨hp, hs⟩ := hb q hq
        simp only [sideChoices, List.mem_range'_1]
        omega
      rw [← area_erase hq]
      exact testBit_addSide hr hm

-- Cache the masks examined by the search. For larger budgets the test is skipped.
def cachedMask : ℕ → ℕ
  | 0 => 0x1
  | 1 => 0x2000000000010000000000200000000010000000002000000001000000002000000010000000200000010000002000001000002000010000200010002001002010213
  | 2 => 0x4000000000020000000000500000000022000000004140000002022000004010500020020220400100434002006022102040125002032022420120714022424332426070522102536201526162612032106332534022627122416213126060537022522330436072624112536023426152237030526322536062707132436233526172737
  | 3 => 0x8000000000040000000000a000000000450000000082a0000004045400008020a28040040545c00200a6a2a400d0443450a026a2a7a64445e54760f28264a69667d4d6f4a673e6a6e787a6f7e5f6e2f7f6f6e6f6d7f5c6f7e7f7f667e7f7e6b6f7f7f657e7f7f6f7e7f3e6f7f7f7e6f7f7f6f6f7f7f7e6f7e7f7f6f7e7f7f6f7f7f7f6f7f7f7f6f7e7f7f6f7f7f7e6f7f7f7f6f7f7f7f6f7e7f7f6f7f7f7f6f7f7f7f6f7f7f7f6f7e7f7f6f7f7f7f6f7f7f7f6f7f7f7f6f7e7f7f6f7f7f7f6f7f7f7f6f7f7f7f
  | _ => 0

lemma cachedMask_eq (k : ℕ) (hk : k ≤ 3) : cachedMask k = areaMask k := by
  interval_cases k <;> decide +kernel

def areaPermitted (k a : ℕ) : Bool :=
  if k ≤ 3 then (cachedMask k).testBit a else true

lemma areaPermitted_complete {k : ℕ} {R : Finset Square} (hk : R.card ≤ k)
    (hb : ∀ q ∈ R, 0 < q.side ∧ q.side ≤ 23) :
    areaPermitted k (area R) = true := by
  unfold areaPermitted
  split
  · rename_i h
    rw [cachedMask_eq _ h]
    exact areaMask_complete _ _ hk hb
  · rfl

-- Count previously unseen nonfull heights against the remaining square budget.
-- The mask records the heights already counted.
def heightsAllowed : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | y :: ys, k, mask =>
    if 27 ≤ y ∨ mask.testBit y = true then heightsAllowed ys k mask
    else
      match k with
      | 0 => false
      | k + 1 => heightsAllowed ys k (mask ||| (1 <<< y))

lemma heightsAllowed_complete (hs : List ℕ) (k mask : ℕ) (A : Finset ℕ)
    (hk : A.card ≤ k)
    (hh : ∀ y ∈ hs, y < 27 → mask.testBit y = true ∨ y ∈ A) :
    heightsAllowed hs k mask = true := by
  induction hs generalizing k mask A with
  | nil => rfl
  | cons y ys ih =>
    rewrite [heightsAllowed.eq_def]
    dsimp only
    split
    · exact ih _ _ _ hk (fun z hz => hh z (List.mem_cons_of_mem y hz))
    · rename_i hnew
      obtain ⟨hy, hmask⟩ := not_or.mp hnew
      have hav : y ∈ A :=
        (hh y List.mem_cons_self (by omega)).resolve_left hmask
      have hpos := card_pos.mpr ⟨y, hav⟩
      have hc := card_erase_of_mem hav
      cases k with
      | zero => omega
      | succ k =>
        apply ih k (mask ||| (1 <<< y)) (A.erase y) (by omega)
        intro z hz hz27
        rcases eq_or_ne z y with rfl | hne
        · exact Or.inl (by simp)
        · rcases hh z (List.mem_cons_of_mem y hz) hz27 with hseen | hav'
          · exact Or.inl (by simp [hseen])
          · exact Or.inr (mem_erase.mpr ⟨hne, hav'⟩)

-- The lowest uncovered cell in a column requires a square whose
-- bottom is at the column height. Distinct heights need distinct squares.
lemma heightsAllowed_of_remaining {hs : List ℕ} {R : Finset Square} {k : ℕ}
    (h : Remaining 23 27 hs R) (hk : R.card ≤ k) : heightsAllowed hs k 0 = true := by
  refine heightsAllowed_complete hs k 0 (R.image Square.y) (card_image_le.trans hk) ?_
  intro y hmem hn
  right
  obtain ⟨i, hi, hiy⟩ := List.mem_iff_getElem.mp hmem
  have hiy' : hs[i]! = y := (getElem!_pos hs i hi).trans hiy
  have hc := h.2.2 i y (h.1 ▸ hi) hn
  rw [hiy', if_pos le_rfl] at hc
  obtain ⟨q, hq⟩ := card_pos.mp (show 0 < (R.filter fun q => Covers q i y).card by omega)
  obtain ⟨hqR, ⟨hcol, hyl, hyr⟩⟩ := mem_filter.mp hq
  have hb := cover_above h hqR (show Covers q i q.y from ⟨hcol, le_rfl, by omega⟩)
  exact mem_image.mpr ⟨q, hqR, by omega⟩

-- Branch on the possible sides of the square at the first uncovered cell.
def search : ℕ → List ℕ → ℕ → Bool
  | 0, _, a => a == 0
  | k + 1, hs, a =>
    if !areaPermitted (k + 1) a || !heightsAllowed hs (k + 1) 0 then false
    else
      let y := bottom hs 27
      if 27 ≤ y then true
      else
        let x := firstColumn hs 27
        let cap := min (27 - y) (runLength hs x y)
        (List.range' 1 cap).any fun s =>
          search k (raiseColumns hs x y s) (a - s * s)

lemma search_complete (k : ℕ) (hs : List ℕ) (R : Finset Square)
    (h : Remaining 23 27 hs R) (hk : R.card ≤ k) :
    search k hs (area R) = true := by
  induction k generalizing hs R with
  | zero =>
    have he : R = ∅ := card_eq_zero.mp (by omega)
    simp [search, he, area]
  | succ k ih =>
    have harea : areaPermitted (k + 1) (area R) = true :=
      areaPermitted_complete hk fun q hq => by
        obtain ⟨hp, hx, _⟩ := h.2.1 q hq
        exact ⟨hp, by omega⟩
    have hheights := heightsAllowed_of_remaining h hk
    rw [search, harea, hheights]
    simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, if_false]
    split
    · rfl
    · rename_i hy
      have hye : bottom hs 27 < 27 := by omega
      obtain ⟨hx, hxy, hmin, hfirst⟩ := bottom_spec hye
      obtain ⟨q, hq, hqx, hqy, hflat⟩ :=
        lowest_square h (by rw [← h.1]; exact hx) hye hxy
          (fun i hi => hmin i (by rwa [h.1])) hfirst
      obtain ⟨hp, hr, ht⟩ := h.2.1 q hq
      have hrun : q.side ≤ runLength hs (firstColumn hs 27) (bottom hs 27) :=
        le_runLength (by rw [h.1, ← hqx]; exact hr) hflat
      have hcap : q.side ≤ min (27 - bottom hs 27)
          (runLength hs (firstColumn hs 27) (bottom hs 27)) := by
        apply le_min _ hrun
        omega
      apply List.any_eq_true.mpr
      refine ⟨q.side, ?_, ?_⟩
      · simp only [List.mem_range'_1]
        omega
      · have hc := card_erase_of_mem hq
        have hpos := card_pos.mpr ⟨q, hq⟩
        have ha := area_erase hq
        have he : ∀ i, q.x ≤ i → i < q.x + q.side → hs[i]! = q.y := by
          simpa only [hqx, hqy] using hflat
        rw [← hqx, ← hqy,
          show area R - q.side * q.side = area (R.erase q) by omega]
        exact ih _ _ (erase_square h hq he) (by omega)

def initialBranch (s : ℕ) : Bool :=
  search 6 (raiseColumns (emptyProfile 23) 0 0 s) (621 - s * s)

-- Each first square side has a separate kernel certificate.
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma initialBranch_1 : initialBranch 1 = false := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma initialBranch_2 : initialBranch 2 = false := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma initialBranch_3 : initialBranch 3 = false := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma initialBranch_4 : initialBranch 4 = false := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma initialBranch_5 : initialBranch 5 = false := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma initialBranch_6 : initialBranch 6 = false := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma initialBranch_7 : initialBranch 7 = false := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma initialBranch_8 : initialBranch 8 = false := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma initialBranch_9 : initialBranch 9 = false := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma initialBranch_10 : initialBranch 10 = false := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma initialBranch_11 : initialBranch 11 = false := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma initialBranch_12 : initialBranch 12 = false := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma initialBranch_13 : initialBranch 13 = false := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma initialBranch_14 : initialBranch 14 = false := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma initialBranch_15 : initialBranch 15 = false := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma initialBranch_16 : initialBranch 16 = false := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma initialBranch_17 : initialBranch 17 = false := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma initialBranch_18 : initialBranch 18 = false := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma initialBranch_19 : initialBranch 19 = false := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma initialBranch_20 : initialBranch 20 = false := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma initialBranch_21 : initialBranch 21 = false := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma initialBranch_22 : initialBranch 22 = false := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma initialBranch_23 : initialBranch 23 = false := by decide +kernel

lemma initialBranch_false (s : ℕ) (h₁ : 1 ≤ s) (h₂ : s ≤ 23) :
    initialBranch s = false := by
  interval_cases s
  · exact initialBranch_1
  · exact initialBranch_2
  · exact initialBranch_3
  · exact initialBranch_4
  · exact initialBranch_5
  · exact initialBranch_6
  · exact initialBranch_7
  · exact initialBranch_8
  · exact initialBranch_9
  · exact initialBranch_10
  · exact initialBranch_11
  · exact initialBranch_12
  · exact initialBranch_13
  · exact initialBranch_14
  · exact initialBranch_15
  · exact initialBranch_16
  · exact initialBranch_17
  · exact initialBranch_18
  · exact initialBranch_19
  · exact initialBranch_20
  · exact initialBranch_21
  · exact initialBranch_22
  · exact initialBranch_23

lemma search_initial_false : search 7 (emptyProfile 23) 621 = false := by
  have hcases : (List.range' 1 23).any initialBranch = false := by
    apply List.any_eq_false.mpr
    intro s hs
    have hb := List.mem_range'_1.mp hs
    rw [initialBranch_false s (by omega) (by omega)]
    decide
  have ha : areaPermitted 7 621 = true := by decide
  have hh : heightsAllowed (emptyProfile 23) 7 0 = true := by decide
  have hy : bottom (emptyProfile 23) 27 = 0 := by decide
  have hx : firstColumn (emptyProfile 23) 27 = 0 := by decide
  have hl : runLength (emptyProfile 23) 0 0 = 23 := by decide
  have hcap : min (27 - 0) 23 = 23 := by decide
  rewrite [search, ha, hh]
  simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, if_false]
  rewrite [hy, hx]
  simp only [show ¬ 27 ≤ (0 : ℕ) by decide, if_false]
  rewrite [hl, hcap]
  unfold initialBranch at hcases
  exact hcases

lemma tiling_lower_bound (R : Finset Square) (ht : Tiles 23 27 R) :
    8 ≤ R.card := by
  by_contra h
  have hsuccess := search_complete 7 _ _ (remaining_start ht) (by omega)
  rw [show area R = 621 from area_start ht, search_initial_false] at hsuccess
  cases hsuccess

def tilingA : Finset Square :=
  {⟨0, 0, 16⟩, ⟨16, 0, 7⟩, ⟨16, 7, 7⟩, ⟨16, 14, 7⟩,
   ⟨0, 16, 11⟩, ⟨11, 16, 5⟩, ⟨11, 21, 6⟩, ⟨17, 21, 6⟩}

def tilingB : Finset Square :=
  {⟨0, 0, 15⟩, ⟨15, 0, 8⟩, ⟨15, 8, 8⟩, ⟨0, 15, 12⟩,
   ⟨12, 15, 1⟩, ⟨13, 15, 1⟩, ⟨14, 15, 1⟩, ⟨12, 16, 11⟩}

-- Cell coverage is constant between successive tile edge coordinates.
def edgeCoordinates (T : Finset Square) (lo hi : Square → ℕ) : Finset ℕ :=
  insert 0 (T.image lo ∪ T.image hi)

lemma edge_representative (T : Finset Square) (lo hi : Square → ℕ) (a : ℕ) :
    ∃ b ∈ edgeCoordinates T lo hi, b ≤ a ∧
      ∀ q ∈ T, (lo q ≤ a ∧ a < hi q) ↔ (lo q ≤ b ∧ b < hi q) := by
  let candidates := (edgeCoordinates T lo hi).filter fun b => b ≤ a
  have h0 : 0 ∈ candidates := by simp [candidates, edgeCoordinates]
  let hne : candidates.Nonempty := ⟨0, h0⟩
  let b := candidates.max' hne
  have hb : b ∈ edgeCoordinates T lo hi ∧ b ≤ a :=
    mem_filter.mp (Finset.max'_mem candidates hne)
  have hmax (c : ℕ) (hc : c ∈ edgeCoordinates T lo hi) (hca : c ≤ a) : c ≤ b :=
    Finset.le_max' candidates c (mem_filter.mpr ⟨hc, hca⟩)
  refine ⟨b, hb.1, hb.2, fun q hq => ?_⟩
  have hlo : lo q ∈ edgeCoordinates T lo hi :=
    mem_insert_of_mem (mem_union_left _ (mem_image_of_mem lo hq))
  have hhi : hi q ∈ edgeCoordinates T lo hi :=
    mem_insert_of_mem (mem_union_right _ (mem_image_of_mem hi hq))
  constructor
  · intro h
    exact ⟨hmax _ hlo h.1, by omega⟩
  · intro h
    refine ⟨by omega, lt_of_not_ge fun hbad => ?_⟩
    have := hmax _ hhi hbad
    omega

lemma tiles_of_edge_cells {m n : ℕ} {T : Finset Square}
    (hfit : ∀ q ∈ T, Fits m n q)
    (hcover : ∀ i ∈ edgeCoordinates T Square.x (fun q => q.x + q.side), i < m →
      ∀ j ∈ edgeCoordinates T Square.y (fun q => q.y + q.side), j < n →
        (T.filter fun q => Covers q i j).card = 1) :
    Tiles m n T := by
  refine ⟨hfit, ?_⟩
  rintro ⟨i, j⟩
  obtain ⟨x, hx, hxi, hxr⟩ :=
    edge_representative T Square.x (fun q => q.x + q.side) i
  obtain ⟨y, hy, hyj, hyr⟩ :=
    edge_representative T Square.y (fun q => q.y + q.side) j
  have he : (T.filter fun q => Covers q i j) = (T.filter fun q => Covers q x y) := by
    apply Finset.ext
    intro q
    rewrite [mem_filter, mem_filter]
    by_cases hq : q ∈ T
    · simp only [hq, true_and, Covers, hxr q hq, hyr q hq]
    · simp [hq]
  rw [he]
  exact hcover x hx (lt_of_le_of_lt hxi i.isLt) y hy (lt_of_le_of_lt hyj j.isLt)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma tilesA : Tiles 23 27 tilingA := by
  apply tiles_of_edge_cells <;> decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma tilesB : Tiles 23 27 tilingB := by
  apply tiles_of_edge_cells <;> decide +kernel

lemma cardA : tilingA.card = 8 := by decide +kernel

lemma cardB : tilingB.card = 8 := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma irreducibleA : Irreducible 23 27 tilingA := by
  unfold Irreducible
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma irreducibleB : Irreducible 23 27 tilingB := by
  unfold Irreducible
  decide +kernel

lemma different_sides :
    tilingA.val.map Square.side ≠ tilingB.val.map Square.side := by
  decide +kernel

theorem counterexample :
    ∃ (m n : ℕ) (T U : Finset Square),
      0 < m ∧ 0 < n ∧ Minimal m n T ∧ Minimal m n U ∧
        Irreducible m n T ∧ Irreducible m n U ∧
        T.val.map Square.side ≠ U.val.map Square.side := by
  refine ⟨23, 27, tilingA, tilingB, by decide, by decide, ?_, ?_,
    irreducibleA, irreducibleB, different_sides⟩
  · exact ⟨tilesA, fun R ht => cardA.trans_le (tiling_lower_bound R ht)⟩
  · exact ⟨tilesB, fun R ht => cardB.trans_le (tiling_lower_bound R ht)⟩

end OMA.S_mo_116641

theorem OMA.solution : type_of% @OMA.S_mo_116641.main := OMA.S_mo_116641.counterexample
