import OMAReductions.R_oeis_a164736_R1
import Mathlib

namespace A164736

structure CVec where
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  c4 : ℕ
  c5 : ℕ
  c6 : ℕ
  c7 : ℕ
  c8 : ℕ
  c9 : ℕ
  deriving DecidableEq

lemma CVec.ext {a b : CVec}
    (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2) (h3 : a.c3 = b.c3) (h4 : a.c4 = b.c4)
    (h5 : a.c5 = b.c5) (h6 : a.c6 = b.c6) (h7 : a.c7 = b.c7) (h8 : a.c8 = b.c8) (h9 : a.c9 = b.c9) :
    a = b := by
  cases a; cases b; simp_all

namespace CVec

def sum (v : CVec) : ℕ :=
  v.c0 + v.c1 + v.c2 + v.c3 + v.c4 + v.c5 + v.c6 + v.c7 + v.c8 + v.c9

def posSum (v : CVec) : ℕ :=
  v.c1 + v.c2 + v.c3 + v.c4 + v.c5 + v.c6 + v.c7 + v.c8 + v.c9

def get (v : CVec) : ℕ → ℕ
  | 0 => v.c0 | 1 => v.c1 | 2 => v.c2 | 3 => v.c3 | 4 => v.c4
  | 5 => v.c5 | 6 => v.c6 | 7 => v.c7 | 8 => v.c8 | 9 => v.c9
  | _ => 0

def dMin (v : CVec) : ℕ :=
  if v.c1 > 0 then 1 else if v.c2 > 0 then 2 else if v.c3 > 0 then 3 else
  if v.c4 > 0 then 4 else if v.c5 > 0 then 5 else if v.c6 > 0 then 6 else
  if v.c7 > 0 then 7 else if v.c8 > 0 then 8 else 9

def dMax (v : CVec) : ℕ :=
  if v.c9 > 0 then 9 else if v.c8 > 0 then 8 else if v.c7 > 0 then 7 else
  if v.c6 > 0 then 6 else if v.c5 > 0 then 5 else if v.c4 > 0 then 4 else
  if v.c3 > 0 then 3 else if v.c2 > 0 then 2 else 1

def ofList (L : List ℕ) : CVec :=
  { c0 := L.count 0, c1 := L.count 1, c2 := L.count 2, c3 := L.count 3, c4 := L.count 4,
    c5 := L.count 5, c6 := L.count 6, c7 := L.count 7, c8 := L.count 8, c9 := L.count 9 }

def toAscList (v : CVec) : List ℕ :=
  List.replicate v.c0 0 ++ List.replicate v.c1 1 ++ List.replicate v.c2 2 ++
  List.replicate v.c3 3 ++ List.replicate v.c4 4 ++ List.replicate v.c5 5 ++
  List.replicate v.c6 6 ++ List.replicate v.c7 7 ++ List.replicate v.c8 8 ++
  List.replicate v.c9 9

lemma length_toAscList (v : CVec) : v.toAscList.length = v.sum := by
  simp [toAscList, sum]; omega

def diffSeq (m : ℕ) (S : List ℕ) : List ℕ :=
  (List.range m).map fun i => S.getD (S.length - 1 - i) 0 - S.getD i 0
end CVec
end A164736

namespace A164736
namespace CVec
lemma dMin_bounds (v : CVec) : 1 ≤ v.dMin ∧ v.dMin ≤ 9 := by
  unfold dMin; split_ifs <;> omega
lemma dMax_bounds (v : CVec) : 1 ≤ v.dMax ∧ v.dMax ≤ 9 := by
  unfold dMax; split_ifs <;> omega
lemma dMin_pos {v : CVec} (hpos : 0 < v.posSum) : 0 < v.get v.dMin := by
  unfold dMin posSum at *
  split_ifs <;> simp_all [get]
lemma dMax_pos {v : CVec} (hpos : 0 < v.posSum) : 0 < v.get v.dMax := by
  unfold dMax posSum at *
  split_ifs <;> simp_all [get]
lemma dMin_le_dMax {v : CVec} (hpos : 0 < v.posSum) : v.dMin ≤ v.dMax := by
  unfold dMin dMax posSum at *
  split_ifs <;> omega
lemma get_eq_zero_of_lt_dMin {v : CVec} {k : ℕ} (hk1 : 1 ≤ k) (hk : k < v.dMin) :
    v.get k = 0 := by
  have hk9 : k < 9 := lt_of_lt_of_le hk (dMin_bounds v).2
  unfold dMin at hk
  split_ifs at hk <;> interval_cases k <;> simp_all [get]
lemma get_eq_zero_of_gt_dMax {v : CVec} {k : ℕ} (hk9 : k ≤ 9) (hk : v.dMax < k) :
    v.get k = 0 := by
  have hk1 : 1 < k := lt_of_le_of_lt (dMax_bounds v).1 hk
  unfold dMax at hk
  split_ifs at hk <;> interval_cases k <;> simp_all [get]
lemma ite_dMin_le {v : CVec} (hpos : 0 < v.posSum) (k : ℕ) :
    (if v.dMin = k then 1 else 0) ≤ v.get k := by
  split_ifs with h
  · subst h; exact dMin_pos hpos
  · exact Nat.zero_le _
lemma ite_dMax_le {v : CVec} (hpos : 0 < v.posSum) (k : ℕ) :
    (if v.dMax = k then 1 else 0) ≤ v.get k := by
  split_ifs with h
  · subst h; exact dMax_pos hpos
  · exact Nat.zero_le _
def digitCounts (p : ℕ) (v : CVec) : CVec :=
  let dm := v.dMin
  let dx := v.dMax
  { c0 := (v.c9 - if dx = 9 then 1 else 0) + (if dm = 1 then 1 else 0)
    c1 := (if dx = 9 then 1 else 0) + (v.c8 - if dx = 8 then 1 else 0) +
          (if dm = 2 then 1 else 0) + (v.c1 - if dm = 1 then 1 else 0)
    c2 := (if dx = 8 then 1 else 0) + (v.c7 - if dx = 7 then 1 else 0) +
          (if dm = 3 then 1 else 0) + (v.c2 - if dm = 2 then 1 else 0)
    c3 := (if dx = 7 then 1 else 0) + (v.c6 - if dx = 6 then 1 else 0) +
          (if dm = 4 then 1 else 0) + (v.c3 - if dm = 3 then 1 else 0)
    c4 := (if dx = 6 then 1 else 0) + (v.c5 - if dx = 5 then 1 else 0) +
          (if dm = 5 then 1 else 0) + (v.c4 - if dm = 4 then 1 else 0)
    c5 := (if dx = 5 then 1 else 0) + (v.c4 - if dx = 4 then 1 else 0) +
          (if dm = 6 then 1 else 0) + (v.c5 - if dm = 5 then 1 else 0)
    c6 := (if dx = 4 then 1 else 0) + (v.c3 - if dx = 3 then 1 else 0) +
          (if dm = 7 then 1 else 0) + (v.c6 - if dm = 6 then 1 else 0)
    c7 := (if dx = 3 then 1 else 0) + (v.c2 - if dx = 2 then 1 else 0) +
          (if dm = 8 then 1 else 0) + (v.c7 - if dm = 7 then 1 else 0)
    c8 := (if dx = 2 then 1 else 0) + (v.c1 - if dx = 1 then 1 else 0) +
          (if dm = 9 then 1 else 0) + (v.c8 - if dm = 8 then 1 else 0)
    c9 := (if dx = 1 then 1 else 0) + (2 * v.c0 + p) + (v.c9 - if dm = 9 then 1 else 0) }
lemma sum_digitCounts {p : ℕ} {v : CVec} (hpos : 0 < v.posSum) :
    (digitCounts p v).sum = 2 * v.sum + p := by
  have ⟨hdm1, hdm9⟩ := dMin_bounds v
  have ⟨hdx1, hdx9⟩ := dMax_bounds v
  have m1 := ite_dMin_le hpos 1; have m2 := ite_dMin_le hpos 2; have m3 := ite_dMin_le hpos 3
  have m4 := ite_dMin_le hpos 4; have m5 := ite_dMin_le hpos 5; have m6 := ite_dMin_le hpos 6
  have m7 := ite_dMin_le hpos 7; have m8 := ite_dMin_le hpos 8; have m9 := ite_dMin_le hpos 9
  have x1 := ite_dMax_le hpos 1; have x2 := ite_dMax_le hpos 2; have x3 := ite_dMax_le hpos 3
  have x4 := ite_dMax_le hpos 4; have x5 := ite_dMax_le hpos 5; have x6 := ite_dMax_le hpos 6
  have x7 := ite_dMax_le hpos 7; have x8 := ite_dMax_le hpos 8; have x9 := ite_dMax_le hpos 9
  simp only [get] at m1 m2 m3 m4 m5 m6 m7 m8 m9 x1 x2 x3 x4 x5 x6 x7 x8 x9
  unfold digitCounts sum
  dsimp only
  generalize v.dMin = dm at *
  generalize v.dMax = dx at *
  omega

def nextCVec (p : ℕ) (v : CVec) : CVec :=
  ofList (diffSeq v.sum (digitCounts p v).toAscList)

def addDiff (acc : CVec) (d k : ℕ) : CVec :=
  match d with
  | 0 => { acc with c0 := acc.c0 + k }
  | 1 => { acc with c1 := acc.c1 + k }
  | 2 => { acc with c2 := acc.c2 + k }
  | 3 => { acc with c3 := acc.c3 + k }
  | 4 => { acc with c4 := acc.c4 + k }
  | 5 => { acc with c5 := acc.c5 + k }
  | 6 => { acc with c6 := acc.c6 + k }
  | 7 => { acc with c7 := acc.c7 + k }
  | 8 => { acc with c8 := acc.c8 + k }
  | _ => { acc with c9 := acc.c9 + k }
def mergeBlocks : ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → CVec → CVec
  | 0, _, _, _, acc => acc
  | _ + 1, _, [], _, acc => acc
  | _ + 1, _, _, [], acc => acc
  | fuel + 1, rem, (h, ch) :: hs, (l, cl) :: ls, acc =>
      if rem = 0 then acc
      else if ch = 0 then mergeBlocks fuel rem hs ((l, cl) :: ls) acc
      else if cl = 0 then mergeBlocks fuel rem ((h, ch) :: hs) ls acc
      else if ch ≤ cl then
        if rem ≤ ch then addDiff acc (h - l) rem
        else mergeBlocks fuel (rem - ch) hs ((l, cl - ch) :: ls) (addDiff acc (h - l) ch)
      else
        if rem ≤ cl then addDiff acc (h - l) rem
        else mergeBlocks fuel (rem - cl) ((h, ch - cl) :: hs) ls (addDiff acc (h - l) cl)
lemma mb_nil_h (fuel rem : ℕ) (L : List (ℕ × ℕ)) (acc : CVec) :
    mergeBlocks fuel rem [] L acc = acc := by
  cases fuel <;> rfl
lemma mb_nil_l (fuel rem : ℕ) (H : List (ℕ × ℕ)) (acc : CVec) :
    mergeBlocks fuel rem H [] acc = acc := by
  cases fuel <;> cases H <;> rfl
lemma mb_done (fuel : ℕ) (H L : List (ℕ × ℕ)) (acc : CVec) :
    mergeBlocks (fuel + 1) 0 H L acc = acc := by
  cases H with
  | nil => rfl
  | cons hd tl =>
    cases hd
    cases L with
    | nil => rfl
    | cons hd2 tl2 =>
      cases hd2
      simp [mergeBlocks]
lemma mb_skip_h (fuel rem h : ℕ) (hs : List (ℕ × ℕ)) (l cl : ℕ) (ls : List (ℕ × ℕ)) (acc : CVec) :
    mergeBlocks (fuel + 1) rem ((h, 0) :: hs) ((l, cl) :: ls) acc =
      mergeBlocks fuel rem hs ((l, cl) :: ls) acc := by
  rcases Nat.eq_zero_or_pos rem with rfl | hpos
  · rw [mb_done]
    cases fuel with
    | zero => rfl
    | succ f => exact (mb_done f hs ((l, cl) :: ls) acc).symm
  · conv_lhs => unfold mergeBlocks
    rw [if_neg (by omega), if_pos rfl]
lemma mb_skip_l (fuel rem h ch : ℕ) (hs : List (ℕ × ℕ)) (l : ℕ) (ls : List (ℕ × ℕ)) (acc : CVec) :
    mergeBlocks (fuel + 1) rem ((h, ch) :: hs) ((l, 0) :: ls) acc =
      mergeBlocks fuel rem ((h, ch) :: hs) ls acc := by
  rcases Nat.eq_zero_or_pos rem with rfl | hpos
  · rw [mb_done]
    cases fuel with
    | zero => rfl
    | succ f => exact (mb_done f ((h, ch) :: hs) ls acc).symm
  · conv_lhs => unfold mergeBlocks
    rw [if_neg (by omega)]
    rcases Nat.eq_zero_or_pos ch with rfl | hch
    · rw [if_pos rfl]
      cases fuel with
      | zero => rfl
      | succ f =>
        cases hs with
        | nil =>
          rw [mb_nil_h]
          cases ls with
          | nil => rw [mb_nil_l]
          | cons q qs =>
            cases q
            rw [mb_skip_h, mb_nil_h]
        | cons p1 ps1 =>
          cases p1
          rw [mb_skip_l]
          cases ls with
          | nil => rw [mb_nil_l, mb_nil_l]
          | cons q qs =>
            cases q
            conv_rhs => unfold mergeBlocks
            rw [if_neg (by omega), if_pos rfl]
    · rw [if_neg (by omega), if_pos rfl]
lemma mb_end {fuel rem h ch l cl : ℕ} {hs ls : List (ℕ × ℕ)} {acc : CVec}
    (hrem : 0 < rem) (hch : rem ≤ ch) (hcl : rem ≤ cl) :
    mergeBlocks (fuel + 1) rem ((h, ch) :: hs) ((l, cl) :: ls) acc =
      addDiff acc (h - l) rem := by
  conv_lhs => unfold mergeBlocks
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  by_cases hle : ch ≤ cl <;> simp [hle, hch, hcl]
lemma mb_step_h {fuel rem h ch l cl : ℕ} {hs ls : List (ℕ × ℕ)} {acc : CVec}
    (hch : 0 < ch) (hle : ch ≤ cl) (hcont : ch < rem) :
    mergeBlocks (fuel + 1) rem ((h, ch) :: hs) ((l, cl) :: ls) acc =
      mergeBlocks fuel (rem - ch) hs ((l, cl - ch) :: ls) (addDiff acc (h - l) ch) := by
  conv_lhs => unfold mergeBlocks
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hle, if_neg (by omega)]
lemma mb_step_eq {fuel rem h ch l cl : ℕ} {hs ls : List (ℕ × ℕ)} {acc : CVec}
    (hch : 0 < ch) (heq : ch = cl) (hcont : ch < rem) :
    mergeBlocks (fuel + 2) rem ((h, ch) :: hs) ((l, cl) :: ls) acc =
      mergeBlocks fuel (rem - ch) hs ls (addDiff acc (h - l) ch) := by
  subst heq
  rw [mb_step_h hch (Nat.le_refl _) hcont, Nat.sub_self]
  cases hs with
  | nil => rw [mb_nil_h, mb_nil_h]
  | cons p1 ps1 =>
    cases p1
    rw [mb_skip_l]
lemma mb_step_l {fuel rem h ch l cl : ℕ} {hs ls : List (ℕ × ℕ)} {acc : CVec}
    (hcl : 0 < cl) (hlt : cl < ch) (hcont : cl < rem) :
    mergeBlocks (fuel + 1) rem ((h, ch) :: hs) ((l, cl) :: ls) acc =
      mergeBlocks fuel (rem - cl) ((h, ch - cl) :: hs) ls (addDiff acc (h - l) cl) := by
  conv_lhs => unfold mergeBlocks
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
def addList (acc : CVec) (xs : List ℕ) : CVec :=
  ⟨acc.c0 + xs.count 0, acc.c1 + xs.count 1, acc.c2 + xs.count 2, acc.c3 + xs.count 3,
   acc.c4 + xs.count 4, acc.c5 + xs.count 5, acc.c6 + xs.count 6, acc.c7 + xs.count 7,
   acc.c8 + xs.count 8, acc.c9 + xs.count 9⟩
def expandBlocks : List (ℕ × ℕ) → List ℕ
  | [] => []
  | (d, k) :: rest => List.replicate k d ++ expandBlocks rest
lemma addList_nil (acc : CVec) : addList acc [] = acc := by
  apply CVec.ext <;> simp [addList]
lemma addList_zero (xs : List ℕ) : addList ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ xs = ofList xs := by
  apply CVec.ext <;> simp [addList, ofList]
lemma addList_append (acc : CVec) (xs ys : List ℕ) :
    addList acc (xs ++ ys) = addList (addList acc xs) ys := by
  apply CVec.ext <;> simp [addList, List.count_append, Nat.add_assoc]
lemma addList_replicate (acc : CVec) {d : ℕ} (hd : d < 10) (k : ℕ) :
    addList acc (List.replicate k d) = addDiff acc d k := by
  interval_cases d <;> (apply CVec.ext <;> simp [addList, addDiff, List.count_replicate])
lemma zipWith_sub_replicate_append (k a b : ℕ) (xs ys : List ℕ) :
    List.zipWith (· - ·) (List.replicate k a ++ xs) (List.replicate k b ++ ys) =
      List.replicate k (a - b) ++ List.zipWith (· - ·) xs ys := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]
lemma take_replicate_append_of_le {k m : ℕ} (h : m ≤ k) (v : ℕ) (xs : List ℕ) :
    (List.replicate k v ++ xs).take m = List.replicate m v := by
  rw [List.take_append_of_le_length (by simp [h]), List.take_replicate, Nat.min_eq_left h]
lemma take_replicate_append_of_ge {k m : ℕ} (h : k ≤ m) (v : ℕ) (xs : List ℕ) :
    (List.replicate k v ++ xs).take m = List.replicate k v ++ xs.take (m - k) := by
  rw [List.take_append]
  simp [Nat.min_eq_right h]
lemma mergeBlocks_eq_addList :
    ∀ (fuel rem : ℕ) (H L : List (ℕ × ℕ)) (acc : CVec),
      H.length + L.length ≤ fuel →
      (∀ x ∈ H, x.1 < 10) →
      rem ≤ (expandBlocks H).length →
      rem ≤ (expandBlocks L).length →
      mergeBlocks fuel rem H L acc =
        addList acc ((List.zipWith (· - ·) (expandBlocks H) (expandBlocks L)).take rem)
  | 0, rem, H, L, acc, hfuel, _, _, _ => by
      cases H with
      | nil =>
        cases L with
        | nil => simp [mergeBlocks, expandBlocks, addList_nil]
        | cons _ _ => simp at hfuel
      | cons _ _ => simp at hfuel
  | fuel + 1, rem, [], L, acc, _, _, hremH, _ => by
      simp [expandBlocks] at hremH
      subst hremH
      simp [mergeBlocks, addList_nil]
  | fuel + 1, rem, (h, ch) :: hs, [], acc, _, _, _, hremL => by
      simp [expandBlocks] at hremL
      subst hremL
      simp [mergeBlocks, addList_nil]
  | fuel + 1, rem, (h, ch) :: hs, (l, cl) :: ls, acc, hfuel, hH10, hremH, hremL => by
      have hh10 : h < 10 := hH10 (h, ch) (by simp)
      have hhs10 : ∀ x ∈ hs, x.1 < 10 := fun x hx => hH10 x (by simp [hx])
      have hhl10 : h - l < 10 := Nat.lt_of_le_of_lt (Nat.sub_le h l) hh10
      simp only [List.length_cons] at hfuel
      rw [mergeBlocks]
      split_ifs with hrem0 hch0 hcl0 hle hrem_ch hrem_cl
      · subst hrem0
        simp [addList_nil]
      · subst hch0
        rw [mergeBlocks_eq_addList fuel rem hs ((l, cl) :: ls) acc (by simp; omega) hhs10]
        · simp [expandBlocks]
        · simpa [expandBlocks] using hremH
        · exact hremL
      · subst hcl0
        rw [mergeBlocks_eq_addList fuel rem ((h, ch) :: hs) ls acc (by simp; omega) hH10 hremH]
        · simp [expandBlocks]
        · simpa [expandBlocks] using hremL
      · have hrep : List.replicate cl l = List.replicate ch l ++ List.replicate (cl - ch) l := by
          rw [← List.replicate_add, Nat.add_sub_cancel' hle]
        simp only [expandBlocks]
        rw [hrep, List.append_assoc, zipWith_sub_replicate_append,
          take_replicate_append_of_le hrem_ch, addList_replicate acc hhl10]
      · have hch_rem : ch ≤ rem := Nat.le_of_not_ge hrem_ch
        have hrep : List.replicate cl l = List.replicate ch l ++ List.replicate (cl - ch) l := by
          rw [← List.replicate_add, Nat.add_sub_cancel' hle]
        simp only [expandBlocks] at hremH hremL ⊢
        simp only [List.length_append, List.length_replicate] at hremH hremL
        rw [hrep, List.append_assoc, zipWith_sub_replicate_append,
          take_replicate_append_of_ge hch_rem, addList_append, addList_replicate acc hhl10]
        rw [mergeBlocks_eq_addList fuel (rem - ch) hs ((l, cl - ch) :: ls)
          (addDiff acc (h - l) ch) (by simp; omega) hhs10 (by omega)
          (by simp [expandBlocks]; omega)]
        simp [expandBlocks]
      · have hcl_ch : cl ≤ ch := Nat.le_of_not_ge hle
        have hrep : List.replicate ch h = List.replicate cl h ++ List.replicate (ch - cl) h := by
          rw [← List.replicate_add, Nat.add_sub_cancel' hcl_ch]
        simp only [expandBlocks]
        rw [hrep, List.append_assoc, zipWith_sub_replicate_append,
          take_replicate_append_of_le hrem_cl, addList_replicate acc hhl10]
      · have hcl_ch : cl ≤ ch := Nat.le_of_not_ge hle
        have hcl_rem : cl ≤ rem := Nat.le_of_not_ge hrem_cl
        have hrep : List.replicate ch h = List.replicate cl h ++ List.replicate (ch - cl) h := by
          rw [← List.replicate_add, Nat.add_sub_cancel' hcl_ch]
        simp only [expandBlocks] at hremH hremL ⊢
        simp only [List.length_append, List.length_replicate] at hremH hremL
        rw [hrep, List.append_assoc, zipWith_sub_replicate_append,
          take_replicate_append_of_ge hcl_rem, addList_append, addList_replicate acc hhl10]
        rw [mergeBlocks_eq_addList fuel (rem - cl) ((h, ch - cl) :: hs) ls
          (addDiff acc (h - l) cl) (by simp; omega)
          (fun x hx => by simp at hx; rcases hx with rfl | hx; exact hh10; exact hhs10 x hx)
          (by simp [expandBlocks]; omega) (by omega)]
        simp [expandBlocks]
lemma diffSeq_eq_take_zipWith (m : ℕ) (S : List ℕ) (hm : m ≤ S.length) :
    diffSeq m S = (List.zipWith (· - ·) S.reverse S).take m := by
  apply List.ext_getElem
  · simp [diffSeq, Nat.min_eq_left hm]
  · intro i hi1 hi2
    simp only [diffSeq, List.length_map, List.length_range] at hi1
    simp only [diffSeq, List.getElem_map, List.getElem_range, List.getElem_take,
      List.getElem_zipWith, List.getElem_reverse]
    have h1 : S.getD (S.length - 1 - i) 0 = S[S.length - 1 - i]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    have h2 : S.getD i 0 = S[i]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    rw [h1, h2]
lemma expandBlocks_asc (D : CVec) :
    expandBlocks [(0, D.c0), (1, D.c1), (2, D.c2), (3, D.c3), (4, D.c4),
      (5, D.c5), (6, D.c6), (7, D.c7), (8, D.c8), (9, D.c9)] = D.toAscList := by
  simp [expandBlocks, toAscList, List.append_assoc]
lemma expandBlocks_desc (D : CVec) :
    expandBlocks [(9, D.c9), (8, D.c8), (7, D.c7), (6, D.c6), (5, D.c5),
      (4, D.c4), (3, D.c3), (2, D.c2), (1, D.c1), (0, D.c0)] = D.toAscList.reverse := by
  simp [expandBlocks, toAscList, List.reverse_append, List.reverse_replicate, List.append_assoc]

lemma nextCVec_eq_mergeBlocks (p : ℕ) (v : CVec) {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 : ℕ}
    (hpos : 0 < v.posSum)
    (hD : digitCounts p v = ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9⟩) :
    nextCVec p v =
      mergeBlocks 20 v.sum
        [(9, d9), (8, d8), (7, d7), (6, d6), (5, d5),
         (4, d4), (3, d3), (2, d2), (1, d1), (0, d0)]
        [(0, d0), (1, d1), (2, d2), (3, d3), (4, d4),
         (5, d5), (6, d6), (7, d7), (8, d8), (9, d9)]
        ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  unfold nextCVec
  rw [hD]
  set D : CVec := ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9⟩
  have hm : v.sum ≤ D.toAscList.length := by
    rw [length_toAscList]; have := sum_digitCounts (p := p) hpos; rw [hD] at this; omega
  rw [mergeBlocks_eq_addList 20 v.sum _ _ _ (by simp) (by simp)
    (by rw [expandBlocks_desc D, List.length_reverse]; exact hm)
    (by rw [expandBlocks_asc D]; exact hm)]
  rw [expandBlocks_desc D, expandBlocks_asc D, addList_zero, ← diffSeq_eq_take_zipWith v.sum _ hm]

end CVec
end A164736

namespace A164736.CVec

def isValidCVec (v : CVec) : Prop := 0 < v.posSum ∧ ¬(v.posSum = 1 ∧ v.dMax = 1)

def ofFn (u : ℕ → ℕ) : CVec :=
  ⟨u 0, u 1, u 2, u 3, u 4, u 5, u 6, u 7, u 8, u 9⟩

lemma ofFn_get {u : ℕ → ℕ} (hu10 : ∀ d ≥ 10, u d = 0) : (ofFn u).get = u := by
  funext d
  rcases Nat.lt_or_ge d 10 with hd | hd
  · interval_cases d <;> rfl
  · rw [hu10 d hd]
    match d, hd with | _ + 10, _ => rfl

lemma get_inj {a b : CVec} (h : a.get = b.get) : a = b := by
  apply CVec.ext
  · exact congrFun h 0
  · exact congrFun h 1
  · exact congrFun h 2
  · exact congrFun h 3
  · exact congrFun h 4
  · exact congrFun h 5
  · exact congrFun h 6
  · exact congrFun h 7
  · exact congrFun h 8
  · exact congrFun h 9

def fnM (v : ℕ → ℕ) : ℕ := v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 + v 9
def fnPos (v : ℕ → ℕ) : ℕ := v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 + v 9
def fnDMin (v : ℕ → ℕ) : ℕ := if v 1 > 0 then 1 else if v 2 > 0 then 2 else if v 3 > 0 then 3 else
  if v 4 > 0 then 4 else if v 5 > 0 then 5 else if v 6 > 0 then 6 else if v 7 > 0 then 7 else if v 8 > 0 then 8 else 9
def fnDMax (v : ℕ → ℕ) : ℕ := if v 9 > 0 then 9 else if v 8 > 0 then 8 else if v 7 > 0 then 7 else
  if v 6 > 0 then 6 else if v 5 > 0 then 5 else if v 4 > 0 then 4 else if v 3 > 0 then 3 else if v 2 > 0 then 2 else 1
def fnValid (v : ℕ → ℕ) : Prop := 0 < fnPos v ∧ ¬(fnPos v = 1 ∧ fnDMax v = 1)
def fnDc (p : ℕ) (v : ℕ → ℕ) (d : ℕ) : ℕ :=
  let dm := fnDMin v; let dx := fnDMax v; let e (q r : ℕ) := if q = r then 1 else 0
  if d = 0 then (v 9 - e dx 9) + e dm 1
  else if d ≤ 8 then e dx (10 - d) + (v (9 - d) - e dx (9 - d)) + e dm (d + 1) + (v d - e dm d)
  else if d = 9 then e dx 1 + (2 * v 0 + p) + (v 9 - e dm 9) else 0
def fnNext (p : ℕ) (v : ℕ → ℕ) (d : ℕ) : ℕ :=
  let S := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].flatMap fun k => List.replicate (fnDc p v k) k
  if d < 10 then ((List.range (fnM v)).map fun i => S.getD (S.length - 1 - i) 0 - S.getD i 0).count d else 0

lemma fnDc_get (p : ℕ) (v : CVec) : fnDc p v.get = (digitCounts p v).get := by
  funext d
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | d + 10 => rfl

lemma flatMap_dc_eq_toAscList (D : CVec) :
    ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9].flatMap fun k => List.replicate (D.get k) k) = D.toAscList := by
  simp [toAscList, get, List.append_assoc]

lemma ofList_get (L : List ℕ) (d : ℕ) :
    (ofList L).get d = if d < 10 then L.count d else 0 := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | d + 10 => rfl

lemma fnNext_get {p : ℕ} {v : CVec} (_hpos : 0 < v.posSum) :
    fnNext p v.get = (nextCVec p v).get := by
  unfold fnNext nextCVec diffSeq
  rw [fnDc_get, flatMap_dc_eq_toAscList]
  funext d
  rw [ofList_get]
  rfl

lemma fnNext_iter_get_of_fn {p : ℕ} {w : CVec}
    (hpos : ∀ i < 5, 0 < fnPos ((fnNext p)^[i] w.get)) :
    ∀ i ≤ 5, (fnNext p)^[i] w.get = ((nextCVec p)^[i] w).get := by
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    have hlt : i < 5 := by omega
    have hprev := ih (by omega)
    have hpos_i : 0 < ((nextCVec p)^[i] w).posSum := by
      have hp := hpos i hlt
      rwa [hprev] at hp
    rw [Function.iterate_succ_apply', hprev, fnNext_get hpos_i, ← Function.iterate_succ_apply' (nextCVec p) i w]

end A164736.CVec


namespace A164736.CVec
abbrev s8(v:CVec):ℕ:=v.c1+v.c8
abbrev s7(v:CVec):ℕ:=v.c2+v.c7
abbrev s6(v:CVec):ℕ:=v.c3+v.c6
abbrev s5(v:CVec):ℕ:=v.c4+v.c5
lemma sd(v:CVec):v.s8=v.c1+v.c8∧v.s7=v.c2+v.c7∧v.s6=v.c3+v.c6∧v.s5=v.c4+v.c5:=⟨rfl,rfl,rfl,rfl⟩
lemma addDiff_zero(acc:CVec)(d:ℕ):addDiff acc d 0=acc:=by unfold addDiff;split<;>simp
lemma mb_step_h0{fuel rem h ch l cl:ℕ}{hs ls:List (ℕ×ℕ)}{acc:CVec}(hle:ch≤cl)(hcont:ch<rem):
 mergeBlocks (fuel+1) rem ((h,ch)::hs) ((l,cl)::ls) acc=mergeBlocks fuel (rem-ch) hs ((l,cl-ch)::ls) (addDiff acc (h-l) ch):=by
 rcases Nat.eq_zero_or_pos ch with rfl|hpos
 · rw [mb_skip_h,Nat.sub_zero,Nat.sub_zero,addDiff_zero]
 · exact mb_step_h hpos hle hcont
lemma mb_step_l0{fuel rem h ch l cl:ℕ}{hs ls:List (ℕ×ℕ)}{acc:CVec}(hlt:cl<ch)(hcont:cl<rem):
 mergeBlocks (fuel+1) rem ((h,ch)::hs) ((l,cl)::ls) acc=mergeBlocks fuel (rem-cl) ((h,ch-cl)::hs) ls (addDiff acc (h-l) cl):=by
 rcases Nat.eq_zero_or_pos cl with rfl|hpos
 · rw [mb_skip_l,Nat.sub_zero,Nat.sub_zero,addDiff_zero]
 · exact mb_step_l hpos hlt hcont

structure ZVec where (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : ℤ)
def ofCVec(v:CVec):ZVec:=⟨v.c0,v.c1,v.c2,v.c3,v.c4,v.c5,v.c6,v.c7,v.c8,v.c9⟩
def sub10 : ℕ → ℕ → ℕ | a, 0 => a | 0, _ + 1 => 0 | a + 1, b + 1 => sub10 a b
lemma sub10_eq (a b : ℕ) : a - b = sub10 a b := by
 induction a generalizing b with | zero => cases b <;> simp [sub10] | succ a ih => cases b with | zero => rfl | succ b => simp only [Nat.succ_sub_succ_eq_sub, sub10, ih]
def addDZ : ℕ → ZVec → ℤ → ZVec
  | 0, ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,x9⟩, n => ⟨x0+n,x1,x2,x3,x4,x5,x6,x7,x8,x9⟩
  | 1, ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,x9⟩, n => ⟨x0,x1+n,x2,x3,x4,x5,x6,x7,x8,x9⟩
  | 2, ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,x9⟩, n => ⟨x0,x1,x2+n,x3,x4,x5,x6,x7,x8,x9⟩
  | 3, ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,x9⟩, n => ⟨x0,x1,x2,x3+n,x4,x5,x6,x7,x8,x9⟩
  | 4, ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,x9⟩, n => ⟨x0,x1,x2,x3,x4+n,x5,x6,x7,x8,x9⟩
  | 5, ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,x9⟩, n => ⟨x0,x1,x2,x3,x4,x5+n,x6,x7,x8,x9⟩
  | 6, ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,x9⟩, n => ⟨x0,x1,x2,x3,x4,x5,x6+n,x7,x8,x9⟩
  | 7, ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,x9⟩, n => ⟨x0,x1,x2,x3,x4,x5,x6,x7+n,x8,x9⟩
  | 8, ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,x9⟩, n => ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8+n,x9⟩
  | _ + 9, ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,x9⟩, n => ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,x9+n⟩
lemma ofCVec_addDiff(a:CVec)(d n:ℕ):ofCVec (addDiff a d n)=addDZ d (ofCVec a) (n:ℤ):=by
 cases a; unfold addDiff ofCVec
 match d with
 | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | d + 9 => dsimp [addDZ]; simp [Nat.cast_add]
lemma ofCVec_addDiff_sub(a:CVec)(hv lv n:ℕ):ofCVec (addDiff a (hv - lv) n)=addDZ (sub10 hv lv) (ofCVec a) (n:ℤ):=by
 rw [ofCVec_addDiff, sub10_eq]

def eq1Z : ℕ → ℕ → ℤ | 0, 0 => 1 | 0, _ + 1 => 0 | _ + 1, 0 => 0 | a + 1, b + 1 => eq1Z a b
lemma eq1Z_iff(a b:ℕ):eq1Z a b = if a = b then 1 else 0:=by
 induction a generalizing b with | zero => cases b <;> rfl | succ a ih => cases b with | zero => rfl | succ b => simp only [eq1Z, ih, Nat.succ.injEq]

inductive MOp | h | l | u | d | e | z
open MOp
def opsCondZ : List MOp → Bool → ℤ → ℤ → ℤ → List (ℕ × ℤ) → List (ℕ × ℤ) → Prop
  | h :: cs, false, m, th, tl, (_, dh) :: hs, (lv, dl) :: ls => dh = 0 ∧ opsCondZ cs false m th tl hs ((lv, dl) :: ls)
  | l :: cs, false, m, th, tl, (hv, dh) :: hs, (_, dl) :: ls => tl + dl = th ∧ opsCondZ cs false m th (tl + dl) ((hv, dh) :: hs) ls
  | u :: cs, false, m, th, tl, (_, dh) :: hs, (lv, dl) :: ls => th + dh ≤ tl + dl ∧ th + dh < m ∧ opsCondZ cs false m (th + dh) tl hs ((lv, dl) :: ls)
  | d :: cs, false, m, th, tl, (hv, dh) :: hs, (_, dl) :: ls => tl + dl < th + dh ∧ tl + dl < m ∧ opsCondZ cs true m th (tl + dl) ((hv, dh) :: hs) ls
  | [e], false, m, th, tl, (_, dh) :: _, (_, dl) :: _ => th < m ∧ m ≤ th + dh ∧ m ≤ tl + dl
  | [z], false, m, th, _, _ :: _, _ :: _ => m = th
  | h :: cs, true, m, th, tl, (_, dh) :: hs, (lv, dl) :: ls => th + dh = tl ∧ opsCondZ cs false m (th + dh) tl hs ((lv, dl) :: ls)
  | l :: cs, true, m, th, tl, (hv, dh) :: hs, (_, dl) :: ls => dl = 0 ∧ opsCondZ cs true m th tl ((hv, dh) :: hs) ls
  | u :: cs, true, m, th, tl, (_, dh) :: hs, (lv, dl) :: ls => th + dh ≤ tl + dl ∧ th + dh < m ∧ opsCondZ cs false m (th + dh) tl hs ((lv, dl) :: ls)
  | d :: cs, true, m, th, tl, (hv, dh) :: hs, (_, dl) :: ls => tl + dl < th + dh ∧ tl + dl < m ∧ opsCondZ cs true m th (tl + dl) ((hv, dh) :: hs) ls
  | [e], true, m, th, tl, (_, dh) :: _, (_, dl) :: _ => tl < m ∧ m ≤ th + dh ∧ m ≤ tl + dl
  | [z], true, m, _, tl, _ :: _, _ :: _ => m = tl
  | _, _, _, _, _, _, _ => False

def opsOutZ : List MOp → Bool → ℤ → ℤ → ℤ → List (ℕ × ℤ) → List (ℕ × ℤ) → ZVec → ZVec
  | h :: cs, false, m, th, tl, _ :: hs, (lv, dl) :: ls, acc => opsOutZ cs false m th tl hs ((lv, dl) :: ls) acc
  | l :: cs, false, m, th, tl, (hv, dh) :: hs, (_, dl) :: ls, acc => opsOutZ cs false m th (tl + dl) ((hv, dh) :: hs) ls acc
  | u :: cs, false, m, th, tl, (hv, dh) :: hs, (lv, dl) :: ls, acc => opsOutZ cs false m (th + dh) tl hs ((lv, dl) :: ls) (addDZ (sub10 hv lv) acc dh)
  | d :: cs, false, m, th, tl, (hv, dh) :: hs, (lv, dl) :: ls, acc => opsOutZ cs true m th (tl + dl) ((hv, dh) :: hs) ls (addDZ (sub10 hv lv) acc (tl + dl - th))
  | [e], false, m, th, _, (hv, _) :: _, (lv, _) :: _, acc => addDZ (sub10 hv lv) acc (m - th)
  | [z], false, _, _, _, _ :: _, _ :: _, acc => acc
  | h :: cs, true, m, th, tl, (_, dh) :: hs, (lv, dl) :: ls, acc => opsOutZ cs false m (th + dh) tl hs ((lv, dl) :: ls) acc
  | l :: cs, true, m, th, tl, (hv, dh) :: hs, _ :: ls, acc => opsOutZ cs true m th tl ((hv, dh) :: hs) ls acc
  | u :: cs, true, m, th, tl, (hv, dh) :: hs, (lv, dl) :: ls, acc => opsOutZ cs false m (th + dh) tl hs ((lv, dl) :: ls) (addDZ (sub10 hv lv) acc (th + dh - tl))
  | d :: cs, true, m, th, tl, (hv, dh) :: hs, (lv, dl) :: ls, acc => opsOutZ cs true m th (tl + dl) ((hv, dh) :: hs) ls (addDZ (sub10 hv lv) acc dl)
  | [e], true, m, _, tl, (hv, _) :: _, (lv, _) :: _, acc => addDZ (sub10 hv lv) acc (m - tl)
  | [z], true, _, _, _, _ :: _, _ :: _, acc => acc
  | _, _, _, _, _, _, _, acc => acc

def mapZ(xs:List (ℕ×ℕ)):List (ℕ×ℤ):=xs.map (fun p=>(p.1,(p.2:ℤ)))
lemma ops_nil_HZ (cs : List MOp) (md : Bool) (m th tl : ℤ) (L : List (ℕ × ℤ)) : ¬ opsCondZ cs md m th tl [] L := by
  cases cs with | nil => cases md <;> simp [opsCondZ] | cons op cs' => cases md <;> cases op <;> cases cs' <;> cases L <;> simp [opsCondZ]
lemma ops_nil_LZ (cs : List MOp) (md : Bool) (m th tl : ℤ) (H : List (ℕ × ℤ)) : ¬ opsCondZ cs md m th tl H [] := by
  cases cs with | nil => cases md <;> simp [opsCondZ] | cons op cs' => cases md <;> cases op <;> cases cs' <;> cases H <;> simp [opsCondZ]

lemma opsZ_sound (cmds : List MOp) : ∀ (md : Bool) (f m th tl : ℕ) (H L : List (ℕ × ℕ)) (acc : CVec),
    cmds.length ≤ f → opsCondZ cmds md m th tl (mapZ H) (mapZ L) →
    (md = false → ∀ hv dh hs lv dl ls, H = (hv, dh) :: hs → L = (lv, dl) :: ls → tl ≤ th → th ≤ tl + dl → th ≤ m →
      ofCVec (mergeBlocks f (m - th) ((hv, dh) :: hs) ((lv, tl + dl - th) :: ls) acc) = opsOutZ cmds false m th tl (mapZ ((hv, dh) :: hs)) (mapZ ((lv, dl) :: ls)) (ofCVec acc)) ∧
    (md = true → ∀ hv dh hs lv dl ls, H = (hv, dh) :: hs → L = (lv, dl) :: ls → th ≤ tl → tl ≤ th + dh → tl ≤ m →
      ofCVec (mergeBlocks f (m - tl) ((hv, th + dh - tl) :: hs) ((lv, dl) :: ls) acc) = opsOutZ cmds true m th tl (mapZ ((hv, dh) :: hs)) (mapZ ((lv, dl) :: ls)) (ofCVec acc)) := by
  induction cmds with
  | nil => intro md _ _ _ _ _ _ _ _ hc; cases md <;> simp [opsCondZ] at hc
  | cons op cs ih =>
    intro md f m th tl H L acc hlen hc; cases f with
    | zero => simp at hlen
    | succ f =>
      have hl' : cs.length ≤ f := by simpa using hlen
      refine ⟨?_, ?_⟩
      · rintro rfl hv dh hs lv dl ls rfl rfl h1 h2 h3
        cases op with
        | h =>
          simp only [mapZ, List.map_cons, opsCondZ, Nat.cast_eq_zero] at hc
          rcases hc with ⟨rfl, hr⟩; rw [mb_skip_h]; dsimp only [mapZ, List.map_cons, opsOutZ]
          cases hs with
          | nil => exact False.elim (ops_nil_HZ _ _ _ _ _ _ hr)
          | cons hp2 hs2 => rcases hp2 with ⟨hv2, dh2⟩; exact (ih false f m th tl ((hv2, dh2) :: hs2) ((lv, dl) :: ls) acc hl' hr).1 rfl hv2 dh2 hs2 lv dl ls rfl rfl h1 h2 h3
        | l =>
          simp only [mapZ, List.map_cons, opsCondZ] at hc
          rcases hc with ⟨heq, hr⟩; rw [show tl + dl - th = 0 by omega, mb_skip_l]; dsimp only [mapZ, List.map_cons, opsOutZ]
          cases ls with
          | nil => exact False.elim (ops_nil_LZ _ _ _ _ _ _ hr)
          | cons lp2 ls2 =>
            rcases lp2 with ⟨lv2, dl2⟩
            have hrec := (ih false f m th (tl + dl) ((hv, dh) :: hs) ((lv2, dl2) :: ls2) acc hl' (by rw [Nat.cast_add]; exact hr)).1 rfl hv dh hs lv2 dl2 ls2 rfl rfl (by omega) (by omega) h3
            rw [Nat.cast_add, show tl + dl + dl2 - th = dl2 by omega] at hrec; exact hrec
        | u =>
          simp only [mapZ, List.map_cons, opsCondZ] at hc
          rcases hc with ⟨hle, hlt, hr⟩
          rw [mb_step_h0 (by omega) (by omega), show m - th - dh = m - (th + dh) by omega, show tl + dl - th - dh = tl + dl - (th + dh) by omega]; dsimp only [mapZ, List.map_cons, opsOutZ]
          cases hs with
          | nil => exact False.elim (ops_nil_HZ _ _ _ _ _ _ hr)
          | cons hp2 hs2 =>
            rcases hp2 with ⟨hv2, dh2⟩
            have hrec := (ih false f m (th + dh) tl ((hv2, dh2) :: hs2) ((lv, dl) :: ls) (addDiff acc (hv - lv) dh) hl' (by rw [Nat.cast_add]; exact hr)).1 rfl hv2 dh2 hs2 lv dl ls rfl rfl (by omega) (by omega) (by omega)
            rw [Nat.cast_add, ofCVec_addDiff_sub] at hrec; exact hrec
        | d =>
          simp only [mapZ, List.map_cons, opsCondZ] at hc
          rcases hc with ⟨hlt, hcr, hr⟩
          rw [mb_step_l0 (by omega) (by omega), show m - th - (tl + dl - th) = m - (tl + dl) by omega, show dh - (tl + dl - th) = th + dh - (tl + dl) by omega]; dsimp only [mapZ, List.map_cons, opsOutZ]
          cases ls with
          | nil => exact False.elim (ops_nil_LZ _ _ _ _ _ _ hr)
          | cons lp2 ls2 =>
            rcases lp2 with ⟨lv2, dl2⟩
            have hrec := (ih true f m th (tl + dl) ((hv, dh) :: hs) ((lv2, dl2) :: ls2) (addDiff acc (hv - lv) (tl + dl - th)) hl' (by rw [Nat.cast_add]; exact hr)).2 rfl hv dh hs lv2 dl2 ls2 rfl rfl (by omega) (by omega) (by omega)
            have hcast : ((tl + dl - th : ℕ) : ℤ) = (tl : ℤ) + dl - th := by omega
            rw [Nat.cast_add, ofCVec_addDiff_sub, hcast] at hrec; exact hrec
        | e =>
          cases cs with
          | nil =>
            simp only [mapZ, List.map_cons, opsCondZ] at hc
            rw [mb_end (by omega) (by omega) (by omega), ofCVec_addDiff_sub]
            dsimp only [mapZ, List.map_cons, opsOutZ]; congr 1; omega
          | cons _ _ => simp only [mapZ, List.map_cons, opsCondZ] at hc
        | z =>
          cases cs with
          | nil => simp only [mapZ, List.map_cons, opsCondZ] at hc; rw [show m - th = 0 by omega, mb_done]; rfl
          | cons _ _ => simp only [mapZ, List.map_cons, opsCondZ] at hc
      · rintro rfl hv dh hs lv dl ls rfl rfl h1 h2 h3
        cases op with
        | h =>
          simp only [mapZ, List.map_cons, opsCondZ] at hc
          rcases hc with ⟨heq, hr⟩; rw [show th + dh - tl = 0 by omega, mb_skip_h]; dsimp only [mapZ, List.map_cons, opsOutZ]
          cases hs with
          | nil => exact False.elim (ops_nil_HZ _ _ _ _ _ _ hr)
          | cons hp2 hs2 =>
            rcases hp2 with ⟨hv2, dh2⟩
            have hrec := (ih false f m (th + dh) tl ((hv2, dh2) :: hs2) ((lv, dl) :: ls) acc hl' (by rw [Nat.cast_add]; exact hr)).1 rfl hv2 dh2 hs2 lv dl ls rfl rfl (by omega) (by omega) (by omega)
            rw [Nat.cast_add, show tl + dl - (th + dh) = dl by omega, show m - (th + dh) = m - tl by omega] at hrec; exact hrec
        | l =>
          simp only [mapZ, List.map_cons, opsCondZ, Nat.cast_eq_zero] at hc
          rcases hc with ⟨rfl, hr⟩; rw [mb_skip_l]; dsimp only [mapZ, List.map_cons, opsOutZ]
          cases ls with
          | nil => exact False.elim (ops_nil_LZ _ _ _ _ _ _ hr)
          | cons lp2 ls2 => rcases lp2 with ⟨lv2, dl2⟩; exact (ih true f m th tl ((hv, dh) :: hs) ((lv2, dl2) :: ls2) acc hl' hr).2 rfl hv dh hs lv2 dl2 ls2 rfl rfl h1 h2 h3
        | u =>
          simp only [mapZ, List.map_cons, opsCondZ] at hc
          rcases hc with ⟨hle, hlt, hr⟩
          rw [mb_step_h0 (by omega) (by omega), show m - tl - (th + dh - tl) = m - (th + dh) by omega, show dl - (th + dh - tl) = tl + dl - (th + dh) by omega]; dsimp only [mapZ, List.map_cons, opsOutZ]
          cases hs with
          | nil => exact False.elim (ops_nil_HZ _ _ _ _ _ _ hr)
          | cons hp2 hs2 =>
            rcases hp2 with ⟨hv2, dh2⟩
            have hrec := (ih false f m (th + dh) tl ((hv2, dh2) :: hs2) ((lv, dl) :: ls) (addDiff acc (hv - lv) (th + dh - tl)) hl' (by rw [Nat.cast_add]; exact hr)).1 rfl hv2 dh2 hs2 lv dl ls rfl rfl (by omega) (by omega) (by omega)
            have hcast : ((th + dh - tl : ℕ) : ℤ) = (th : ℤ) + dh - tl := by omega
            rw [Nat.cast_add, ofCVec_addDiff_sub, hcast] at hrec; exact hrec
        | d =>
          simp only [mapZ, List.map_cons, opsCondZ] at hc
          rcases hc with ⟨hlt, hcr, hr⟩
          rw [mb_step_l0 (by omega) (by omega), show m - tl - dl = m - (tl + dl) by omega, show th + dh - tl - dl = th + dh - (tl + dl) by omega]; dsimp only [mapZ, List.map_cons, opsOutZ]
          cases ls with
          | nil => exact False.elim (ops_nil_LZ _ _ _ _ _ _ hr)
          | cons lp2 ls2 =>
            rcases lp2 with ⟨lv2, dl2⟩
            have hrec := (ih true f m th (tl + dl) ((hv, dh) :: hs) ((lv2, dl2) :: ls2) (addDiff acc (hv - lv) dl) hl' (by rw [Nat.cast_add]; exact hr)).2 rfl hv dh hs lv2 dl2 ls2 rfl rfl (by omega) (by omega) (by omega)
            rw [Nat.cast_add, ofCVec_addDiff_sub] at hrec; exact hrec
        | e =>
          cases cs with
          | nil =>
            simp only [mapZ, List.map_cons, opsCondZ] at hc
            rw [mb_end (by omega) (by omega) (by omega), ofCVec_addDiff_sub]
            dsimp only [mapZ, List.map_cons, opsOutZ]
            congr 1; omega
          | cons _ _ => simp only [mapZ, List.map_cons, opsCondZ] at hc
        | z =>
          cases cs with
          | nil => simp only [mapZ, List.map_cons, opsCondZ] at hc; rw [show m - tl = 0 by omega, mb_done]; rfl
          | cons _ _ => simp only [mapZ, List.map_cons, opsCondZ] at hc

def eqOutZ(a:ZVec)(w:CVec):Prop:=match a with | ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,x9⟩ => (w.c0:ℤ)=x0∧(w.c1:ℤ)=x1∧(w.c2:ℤ)=x2∧(w.c3:ℤ)=x3∧(w.c4:ℤ)=x4∧(w.c5:ℤ)=x5∧(w.c6:ℤ)=x6∧(w.c7:ℤ)=x7∧(w.c8:ℤ)=x8∧(w.c9:ℤ)=x9
lemma mk_eqOutZ{a:ZVec}{w:CVec}(h:ofCVec w=a):eqOutZ a w:=by subst h;exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def fastDCZ(p dm dx:ℕ)(v:CVec):ZVec:=
 ⟨(v.c9:ℤ)-eq1Z dx 9+eq1Z dm 1,(v.s8:ℤ)+eq1Z dx 9+eq1Z dm 2-eq1Z dx 8-eq1Z dm 1,(v.s7:ℤ)+eq1Z dx 8+eq1Z dm 3-eq1Z dx 7-eq1Z dm 2,(v.s6:ℤ)+eq1Z dx 7+eq1Z dm 4-eq1Z dx 6-eq1Z dm 3,(v.s5:ℤ)+eq1Z dx 6+eq1Z dm 5-eq1Z dx 5-eq1Z dm 4,(v.s5:ℤ)+eq1Z dx 5+eq1Z dm 6-eq1Z dx 4-eq1Z dm 5,(v.s6:ℤ)+eq1Z dx 4+eq1Z dm 7-eq1Z dx 3-eq1Z dm 6,(v.s7:ℤ)+eq1Z dx 3+eq1Z dm 8-eq1Z dx 2-eq1Z dm 7,(v.s8:ℤ)+eq1Z dx 2+eq1Z dm 9-eq1Z dx 1-eq1Z dm 8,eq1Z dx 1+(2*(v.c0:ℤ)+(p:ℤ))+((v.c9:ℤ)-eq1Z dm 9)⟩
def toHZ(D:ZVec):List (ℕ×ℤ):=[(9,D.c9),(8,D.c8),(7,D.c7),(6,D.c6),(5,D.c5),(4,D.c4),(3,D.c3),(2,D.c2),(1,D.c1),(0,D.c0)]
def toKZ(D:ZVec):List (ℕ×ℤ):=[(0,D.c0),(1,D.c1),(2,D.c2),(3,D.c3),(4,D.c4),(5,D.c5),(6,D.c6),(7,D.c7),(8,D.c8),(9,D.c9)]
def fSumZ(v:CVec):ℤ:=(v.c0:ℤ)+v.s8+v.s7+v.s6+v.s5+v.c9

lemma gt1(v:CVec):v.get 1=v.c1:=rfl
lemma gt2(v:CVec):v.get 2=v.c2:=rfl
lemma gt3(v:CVec):v.get 3=v.c3:=rfl
lemma gt4(v:CVec):v.get 4=v.c4:=rfl
lemma gt5(v:CVec):v.get 5=v.c5:=rfl
lemma gt6(v:CVec):v.get 6=v.c6:=rfl
lemma gt7(v:CVec):v.get 7=v.c7:=rfl
lemma gt8(v:CVec):v.get 8=v.c8:=rfl
lemma gt9(v:CVec):v.get 9=v.c9:=rfl

lemma digitCounts_eq_fastDCZ(p:ℕ){v:CVec}(hpos:0<v.posSum){dm dx:ℕ}(hdm:v.dMin=dm)(hdx:v.dMax=dx):ofCVec (digitCounts p v)=fastDCZ p dm dx v:=by
 have ⟨_,_⟩:=dMin_bounds v;have ⟨_,_⟩:=dMax_bounds v;have:=dMin_le_dMax hpos
 have m1:=ite_dMin_le hpos 1;have m2:=ite_dMin_le hpos 2;have m3:=ite_dMin_le hpos 3;have m4:=ite_dMin_le hpos 4;have m5:=ite_dMin_le hpos 5;have m6:=ite_dMin_le hpos 6;have m7:=ite_dMin_le hpos 7;have m8:=ite_dMin_le hpos 8;have m9:=ite_dMin_le hpos 9
 have x1:=ite_dMax_le hpos 1;have x2:=ite_dMax_le hpos 2;have x3:=ite_dMax_le hpos 3;have x4:=ite_dMax_le hpos 4;have x5:=ite_dMax_le hpos 5;have x6:=ite_dMax_le hpos 6;have x7:=ite_dMax_le hpos 7;have x8:=ite_dMax_le hpos 8;have x9:=ite_dMax_le hpos 9
 simp only [gt1,gt2,gt3,gt4,gt5,gt6,gt7,gt8,gt9,hdm,hdx] at m1 m2 m3 m4 m5 m6 m7 m8 m9 x1 x2 x3 x4 x5 x6 x7 x8 x9
 unfold digitCounts fastDCZ ofCVec s8 s7 s6 s5;simp only [eq1Z_iff,hdm,hdx]
 have hif : ∀ a b : ℕ, ((if a = b then (1 : ℕ) else 0 : ℕ) : ℤ) = if a = b then 1 else 0 := fun a b => by split_ifs <;> rfl
 congr 1 <;> (simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub x9, Nat.cast_sub x8, Nat.cast_sub x7, Nat.cast_sub x6, Nat.cast_sub x5, Nat.cast_sub x4, Nat.cast_sub x3, Nat.cast_sub x2, Nat.cast_sub x1, Nat.cast_sub m9, Nat.cast_sub m8, Nat.cast_sub m7, Nat.cast_sub m6, Nat.cast_sub m5, Nat.cast_sub m4, Nat.cast_sub m3, Nat.cast_sub m2, Nat.cast_sub m1, hif] <;> omega)

def Pm : ℕ → CVec → Prop
  | 0, _ => False
  | 1, v => 1 ≤ v.c1
  | 2, v => v.c1 = 0 ∧ 1 ≤ v.c2
  | 3, v => v.c1+v.c2 = 0 ∧ 1 ≤ v.c3
  | 4, v => v.c1+v.c2+v.c3 = 0 ∧ 1 ≤ v.c4
  | 5, v => v.c1+v.c2+v.c3+v.c4 = 0 ∧ 1 ≤ v.c5
  | 6, v => v.c1+v.c2+v.c3+v.c4+v.c5 = 0 ∧ 1 ≤ v.c6
  | 7, v => v.c1+v.c2+v.c3+v.c4+v.c5+v.c6 = 0 ∧ 1 ≤ v.c7
  | 8, v => v.c1+v.c2+v.c3+v.c4+v.c5+v.c6+v.c7 = 0 ∧ 1 ≤ v.c8
  | 9, v => v.c1+v.c2+v.c3+v.c4+v.c5+v.c6+v.c7+v.c8 = 0 ∧ 1 ≤ v.c9
  | _ + 10, _ => False

def Px : ℕ → CVec → Prop
  | 0, _ => False
  | 1, v => v.c2+v.c3+v.c4+v.c5+v.c6+v.c7+v.c8+v.c9 = 0 ∧ 1 ≤ v.c1
  | 2, v => v.c3+v.c4+v.c5+v.c6+v.c7+v.c8+v.c9 = 0 ∧ 1 ≤ v.c2
  | 3, v => v.c4+v.c5+v.c6+v.c7+v.c8+v.c9 = 0 ∧ 1 ≤ v.c3
  | 4, v => v.c5+v.c6+v.c7+v.c8+v.c9 = 0 ∧ 1 ≤ v.c4
  | 5, v => v.c6+v.c7+v.c8+v.c9 = 0 ∧ 1 ≤ v.c5
  | 6, v => v.c7+v.c8+v.c9 = 0 ∧ 1 ≤ v.c6
  | 7, v => v.c8+v.c9 = 0 ∧ 1 ≤ v.c7
  | 8, v => v.c9 = 0 ∧ 1 ≤ v.c8
  | 9, v => 1 ≤ v.c9
  | _ + 10, _ => False

lemma pm_imp{dm:ℕ}{v:CVec}(hp:Pm dm v):0<v.posSum∧v.dMin=dm:=by
 match dm with
 | 1 => dsimp [Pm] at hp;exact ⟨by unfold posSum;omega,by unfold dMin;rw [if_pos (by omega)]⟩
 | 2 => dsimp [Pm] at hp;exact ⟨by unfold posSum;omega,by unfold dMin;rw [if_neg (by omega),if_pos (by omega)]⟩
 | 3 => dsimp [Pm] at hp;exact ⟨by unfold posSum;omega,by unfold dMin;rw [if_neg (by omega),if_neg (by omega),if_pos (by omega)]⟩
 | 4 => dsimp [Pm] at hp;exact ⟨by unfold posSum;omega,by unfold dMin;rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)]⟩
 | 5 => dsimp [Pm] at hp;exact ⟨by unfold posSum;omega,by unfold dMin;rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)]⟩
 | 6 => dsimp [Pm] at hp;exact ⟨by unfold posSum;omega,by unfold dMin;rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)]⟩
 | 7 => dsimp [Pm] at hp;exact ⟨by unfold posSum;omega,by unfold dMin;rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)]⟩
 | 8 => dsimp [Pm] at hp;exact ⟨by unfold posSum;omega,by unfold dMin;rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)]⟩
 | 9 => dsimp [Pm] at hp;exact ⟨by unfold posSum;omega,by unfold dMin;rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]⟩
 | 0 => exact False.elim hp
 | n + 10 => exact False.elim hp

lemma px_imp{dx:ℕ}{v:CVec}(hp:Px dx v):v.dMax=dx:=by
 match dx with
 | 1 => dsimp [Px] at hp;unfold dMax;rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
 | 2 => dsimp [Px] at hp;unfold dMax;rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)]
 | 3 => dsimp [Px] at hp;unfold dMax;rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)]
 | 4 => dsimp [Px] at hp;unfold dMax;rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)]
 | 5 => dsimp [Px] at hp;unfold dMax;rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)]
 | 6 => dsimp [Px] at hp;unfold dMax;rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)]
 | 7 => dsimp [Px] at hp;unfold dMax;rw [if_neg (by omega),if_neg (by omega),if_pos (by omega)]
 | 8 => dsimp [Px] at hp;unfold dMax;rw [if_neg (by omega),if_pos (by omega)]
 | 9 => dsimp [Px] at hp;unfold dMax;rw [if_pos (by omega)]
 | 0 => exact False.elim hp
 | n + 10 => exact False.elim hp

structure NStep(p:ℕ)(v w:CVec):Prop where (eq:nextCVec p v=w)
def GpZ(p dm dx:ℕ)(cs:List MOp)(v:CVec):Prop:=Pm dm v∧Px dx v∧opsCondZ cs false (fSumZ v) 0 0 (toHZ (fastDCZ p dm dx v)) (toKZ (fastDCZ p dm dx v))

lemma JZ(p dm dx:ℕ)(cs:List MOp){v w:CVec}{P:Prop}(hw_s:NStep p v w)
 (_hl:cs.length≤20:=by decide)
 (_g:GpZ p dm dx cs v:=by have:=sd v;dsimp only [GpZ,fastDCZ,eq1Z];dsimp only [Pm,Px,opsCondZ,toHZ,toKZ,fSumZ];omega)
 (_k:eqOutZ (opsOutZ cs false (fSumZ v) 0 0 (toHZ (fastDCZ p dm dx v)) (toKZ (fastDCZ p dm dx v)) ⟨0,0,0,0,0,0,0,0,0,0⟩) w → P:=by dsimp only [fastDCZ,eq1Z];dsimp only [opsOutZ,toHZ,toKZ,fSumZ,sub10,addDZ,eqOutZ];rintro ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9⟩;simp only [← Int.ofNat_inj,← Int.ofNat_le];simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_zero,Nat.cast_ofNat,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9];clear e0 e1 e2 e3 e4 e5 e6 e7 e8 e9;try ring_nf;try simp only [true_and,and_true];first|trivial|omega|(have:=sd v;omega)):P:=by
 have hw:=hw_s.eq;rcases pm_imp _g.1 with ⟨hpos,hdm⟩;have hdx:=px_imp _g.2.1
 set D := digitCounts p v
 have hDZ : ofCVec D = fastDCZ p dm dx v := digitCounts_eq_fastDCZ p hpos hdm hdx
 have hD : digitCounts p v = ⟨D.c0,D.c1,D.c2,D.c3,D.c4,D.c5,D.c6,D.c7,D.c8,D.c9⟩ := rfl
 have hsZ : (v.sum : ℤ) = fSumZ v := by unfold sum fSumZ s8 s7 s6 s5; omega
 rw [nextCVec_eq_mergeBlocks p v hpos hD] at hw
 have hmH : mapZ [(9,D.c9),(8,D.c8),(7,D.c7),(6,D.c6),(5,D.c5),(4,D.c4),(3,D.c3),(2,D.c2),(1,D.c1),(0,D.c0)] = toHZ (fastDCZ p dm dx v) := by
   rw [← hDZ]; rfl
 have hmK : mapZ [(0,D.c0),(1,D.c1),(2,D.c2),(3,D.c3),(4,D.c4),(5,D.c5),(6,D.c6),(7,D.c7),(8,D.c8),(9,D.c9)] = toKZ (fastDCZ p dm dx v) := by
   rw [← hDZ]; rfl
 have hcZ : opsCondZ cs false (v.sum : ℤ) (0 : ℕ) (0 : ℕ) (mapZ [(9,D.c9),(8,D.c8),(7,D.c7),(6,D.c6),(5,D.c5),(4,D.c4),(3,D.c3),(2,D.c2),(1,D.c1),(0,D.c0)]) (mapZ [(0,D.c0),(1,D.c1),(2,D.c2),(3,D.c3),(4,D.c4),(5,D.c5),(6,D.c6),(7,D.c7),(8,D.c8),(9,D.c9)]) := by
   simpa only [hsZ, hmH, hmK, Nat.cast_zero] using _g.2.2
 have hmb := (opsZ_sound cs false 20 v.sum 0 0 [(9,D.c9),(8,D.c8),(7,D.c7),(6,D.c6),(5,D.c5),(4,D.c4),(3,D.c3),(2,D.c2),(1,D.c1),(0,D.c0)] [(0,D.c0),(1,D.c1),(2,D.c2),(3,D.c3),(4,D.c4),(5,D.c5),(6,D.c6),(7,D.c7),(8,D.c8),(9,D.c9)] ⟨0,0,0,0,0,0,0,0,0,0⟩ _hl hcZ).1 rfl 9 D.c9 _ 0 D.c0 _ rfl rfl (by omega) (by omega) (by omega)
 simp only [Nat.sub_zero, Nat.zero_add] at hmb
 rw [hw, hsZ, hmH, hmK] at hmb
 exact _k (mk_eqOutZ hmb)


structure NoDx5(v:CVec):Prop where (imp:v.c6+v.c7+v.c8+v.c9=0 → v.c5=0)
structure InvBS(v:CVec):Prop where (lin:v.c0=0∧v.c9≤1∧2≤v.c1+2*(v.c2+v.c3+v.c4+v.c5+v.c6+v.c7+v.c8+v.c9)) (nd:NoDx5 v)
lemma invB_of_valid{v:CVec}(hv:isValidCVec v)(hc0:v.c0=0)(hc9:v.c9≤1)(hdx5:v.dMax≠5):InvBS v:=by
 rcases hv with ⟨hpos,hnot1⟩;refine ⟨⟨hc0,hc9,?_⟩,⟨fun hz6=>?_⟩⟩
 · by_cases hz:v.c2+v.c3+v.c4+v.c5+v.c6+v.c7+v.c8+v.c9=0
   · by_contra hlt2;exact hnot1 ⟨by unfold posSum at hpos ⊢;omega,px_imp (dx:=1) ⟨hz,by unfold posSum at hpos;omega⟩⟩
   · omega
 · by_contra hc5z;exact hdx5 (px_imp (dx:=5) ⟨hz6,by omega⟩)
abbrev Steps5(p:ℕ)(a b c g k:CVec):Prop:=NStep p a b∧NStep p b c∧NStep p c g∧NStep p g k∧NStep p k a
abbrev CycB(a b c g k:CVec):Prop:=Steps5 1 a b c g k∧InvBS a∧InvBS b∧InvBS c∧InvBS g∧InvBS k
abbrev BSB0(v:CVec):Prop:=v.c0+v.c1+v.c2+v.c3+v.c4=0∧1≤v.c5∧v.c9=0
abbrev BSB1(v:CVec):Prop:=v.c0+v.c1+v.c2+v.c3+v.c4=0∧1≤v.c5∧v.c9=1
abbrev R983(v w:CVec):Prop:=v.c0+v.c9+v.c1+v.c2+v.c3+v.c4=0∧1≤v.c5∧2≤v.s8∧1≤v.s7∧1≤v.s6∧v.s5≤1∧w.c2=v.s5∧w.c3+1=v.s6∧w.c4=1∧w.c5+1=v.s7∧w.c6=2∧w.c7+2=v.s8∧w.c8=1∧w.c0+w.c1+w.c9=0
lemma L983{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4=0∧1≤v.c5∧2≤v.s8∧1≤v.s7∧1≤v.s6∧v.s5≤1):R983 v w:=⟨_g.1,_g.2.1,_g.2.2.1,_g.2.2.2.1,_g.2.2.2.2.1,_g.2.2.2.2.2,JZ 1 5 8 [l,u,d,u,d,u,d,e] hw⟩
abbrev R984(v w:CVec):Prop:=v.c0+v.c9+v.c1+v.c2+v.c3+v.c4=0∧2≤v.s8∧1≤v.s7∧1≤v.s6∧2≤v.s5∧w.c1+1=v.s5∧w.c2=1∧w.c3+1=v.s6∧w.c4=1∧w.c5+1=v.s7∧w.c6=2∧w.c7+2=v.s8∧w.c8=1∧w.c0+w.c9=0
lemma L984{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4=0∧2≤v.s8∧1≤v.s7∧1≤v.s6∧2≤v.s5):R984 v w:=⟨_g.1,_g.2.1,_g.2.2.1,_g.2.2.2.1,_g.2.2.2.2,JZ 1 5 8 [l,u,d,u,d,u,d,u,e] hw⟩
abbrev R985(v w:CVec):Prop:=v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c6=0∧1≤v.c5∧2≤v.s8∧1≤v.s7∧v.s6+v.s5≤1∧w.c3=v.s5∧w.c4=v.s6∧w.c5+1=v.s7∧w.c6=2∧w.c7+2=v.s8∧w.c8=1∧w.c0+w.c1+w.c2+w.c9=0
lemma L985{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c6=0∧1≤v.c5∧2≤v.s8∧1≤v.s7∧v.s6+v.s5≤1):R985 v w:=⟨_g.1,_g.2.1,_g.2.2.1,_g.2.2.2.1,_g.2.2.2.2,JZ 1 5 8 [l,u,d,u,d,d,e] hw⟩
abbrev R986(v w:CVec):Prop:=v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c6=0∧2≤v.s8∧1≤v.s7∧2≤v.s6+v.s5∧w.c1+1=v.s6+v.s5∧w.c3+v.s6=1∧w.c4=v.s6∧w.c5+1=v.s7∧w.c6=2∧w.c7+2=v.s8∧w.c8=1∧w.c0+w.c2+w.c9=0
lemma L986{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c6=0∧2≤v.s8∧1≤v.s7∧2≤v.s6+v.s5):R986 v w:=⟨_g.1,_g.2.1,_g.2.2.1,_g.2.2.2,JZ 1 5 8 [l,u,d,u,d,d,u,h,e] hw⟩
lemma L987{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c7=0∧1≤v.c5∧2≤v.s8∧1≤v.s7+v.s6∧v.s7+v.s5≤1):w.c2=v.s5∧w.c3+1=v.s7+v.s6∧w.c5+v.s7=1∧w.c6=v.s7+1∧w.c7+2=v.s8∧w.c8=1∧w.c0+w.c1+w.c4+w.c9=0:=JZ 1 5 8 [l,u,d,d,u,h,d,e] hw
abbrev R988(v w:CVec):Prop:=v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c7=0∧2≤v.s8∧1≤v.s7+v.s6∧2≤v.s7+v.s5∧w.c1+1=v.s7+v.s5∧w.c2+v.s7=1∧w.c3+1=v.s7+v.s6∧w.c5+v.s7=1∧w.c6=v.s7+1∧w.c7+2=v.s8∧w.c8=1∧w.c0+w.c4+w.c9=0
lemma L988{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c7=0∧2≤v.s8∧1≤v.s7+v.s6∧2≤v.s7+v.s5):R988 v w:=⟨_g.1,_g.2.1,_g.2.2.1,_g.2.2.2,JZ 1 5 8 [l,u,d,d,u,h,d,u,e] hw⟩
lemma L989{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c7=0∧1≤v.c5∧2≤v.s8∧v.s7+v.s6+v.s5≤1):w.c4=v.s5∧w.c5=v.s6∧w.c6=v.s7+1∧w.c7+2=v.s8∧w.c8=1∧w.c0+w.c1+w.c2+w.c3+w.c9=0:=JZ 1 5 8 [l,u,d,d,d,e] hw
abbrev R990(v w:CVec):Prop:=v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c7=0∧2≤v.s8∧v.s7+v.s6≤0∧2≤v.s7+v.s6+v.s5∧w.c1+1=v.s7+v.s6+v.s5∧w.c4+v.s7+v.s6=1∧w.c5=v.s6∧w.c6=v.s7+1∧w.c7+2=v.s8∧w.c8=1∧w.c0+w.c2+w.c3+w.c9=0
lemma L990{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c7=0∧2≤v.s8∧v.s7+v.s6≤0∧2≤v.s7+v.s6+v.s5):R990 v w:=⟨_g.1,_g.2.1,_g.2.2.1,_g.2.2.2,JZ 1 5 8 [l,u,d,d,d,u,h,h,e] hw⟩
abbrev R991(v w:CVec):Prop:=v.c0+v.c9+v.c1+v.c2+v.c3+v.c4=0∧1≤v.c5∧1≤v.c8∧v.s8≤1∧1≤v.s7∧1≤v.s6∧v.s5≤1∧w.c2=v.s5∧w.c3+1=v.s6∧w.c4=1∧w.c5+1=v.s7∧w.c6=v.s8∧w.c7+v.s8=2∧w.c8+1=v.s8∧w.c0+w.c1+w.c9=0
lemma L991{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4=0∧1≤v.c5∧1≤v.c8∧v.s8≤1∧1≤v.s7∧1≤v.s6∧v.s5≤1):R991 v w:=⟨_g.1,_g.2.1,_g.2.2.1,_g.2.2.2.1,_g.2.2.2.2.1,_g.2.2.2.2.2.1,_g.2.2.2.2.2.2,JZ 1 5 8 [l,d,u,u,d,u,d,e] hw⟩
abbrev R992(v w:CVec):Prop:=v.c0+v.c9+v.c1+v.c2+v.c3+v.c4=0∧1≤v.c8∧v.s8≤1∧1≤v.s7∧1≤v.s6∧2≤v.s5∧w.c1+1=v.s5∧w.c2=1∧w.c3+1=v.s6∧w.c4=1∧w.c5+1=v.s7∧w.c6=v.s8∧w.c7+v.s8=2∧w.c8+1=v.s8∧w.c0+w.c9=0
lemma L992{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4=0∧1≤v.c8∧v.s8≤1∧1≤v.s7∧1≤v.s6∧2≤v.s5):R992 v w:=⟨_g.1,_g.2.1,_g.2.2.1,_g.2.2.2.1,_g.2.2.2.2.1,_g.2.2.2.2.2,JZ 1 5 8 [l,d,u,u,d,u,d,u,e] hw⟩
abbrev R993(v w:CVec):Prop:=v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c6=0∧1≤v.c5∧1≤v.c8∧v.s8≤1∧1≤v.s7∧v.s6+v.s5≤1∧w.c3=v.s5∧w.c4=v.s6∧w.c5+1=v.s7∧w.c6=v.s8∧w.c7+v.s8=2∧w.c8+1=v.s8∧w.c0+w.c1+w.c2+w.c9=0
lemma L993{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c6=0∧1≤v.c5∧1≤v.c8∧v.s8≤1∧1≤v.s7∧v.s6+v.s5≤1):R993 v w:=⟨_g.1,_g.2.1,_g.2.2.1,_g.2.2.2.1,_g.2.2.2.2.1,_g.2.2.2.2.2,JZ 1 5 8 [l,d,u,u,d,d,e] hw⟩
abbrev R994(v w:CVec):Prop:=v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c6=0∧1≤v.c8∧v.s8≤1∧1≤v.s7∧2≤v.s6+v.s5∧w.c1+1=v.s6+v.s5∧w.c3+v.s6=1∧w.c4=v.s6∧w.c5+1=v.s7∧w.c6=v.s8∧w.c7+v.s8=2∧w.c8+1=v.s8∧w.c0+w.c2+w.c9=0
lemma L994{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c6=0∧1≤v.c8∧v.s8≤1∧1≤v.s7∧2≤v.s6+v.s5):R994 v w:=⟨_g.1,_g.2.1,_g.2.2.1,_g.2.2.2.1,_g.2.2.2.2,JZ 1 5 8 [l,d,u,u,d,d,u,h,e] hw⟩
lemma L995{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c7=0∧1≤v.c5∧1≤v.c8∧v.s8≤1∧1≤v.s7+v.s6∧v.s7+v.s5≤1):w.c2=v.s5∧w.c3+1=v.s7+v.s6∧w.c5+v.s7=1∧w.c6+1=v.s8+v.s7∧w.c7+v.s8=2∧w.c8+1=v.s8∧w.c0+w.c1+w.c4+w.c9=0:=JZ 1 5 8 [l,d,u,d,u,h,d,e] hw
abbrev R996(v w:CVec):Prop:=v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c7=0∧1≤v.c8∧v.s8≤1∧1≤v.s7+v.s6∧2≤v.s7+v.s5∧w.c1+1=v.s7+v.s5∧w.c2+v.s7=1∧w.c3+1=v.s7+v.s6∧w.c5+v.s7=1∧w.c6+1=v.s8+v.s7∧w.c7+v.s8=2∧w.c8+1=v.s8∧w.c0+w.c4+w.c9=0
lemma L996{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c7=0∧1≤v.c8∧v.s8≤1∧1≤v.s7+v.s6∧2≤v.s7+v.s5):R996 v w:=⟨_g.1,_g.2.1,_g.2.2.1,_g.2.2.2.1,_g.2.2.2.2,JZ 1 5 8 [l,d,u,d,u,h,d,u,e] hw⟩
lemma L997{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c7=0∧1≤v.c5∧1≤v.c8∧v.s8≤1∧v.s7+v.s6+v.s5≤1):w.c4=v.s5∧w.c5=v.s6∧w.c6+1=v.s8+v.s7∧w.c7+v.s8=2∧w.c8+1=v.s8∧w.c0+w.c1+w.c2+w.c3+w.c9=0:=JZ 1 5 8 [l,d,u,d,d,e] hw
lemma L998{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c7=0∧1≤v.c8∧v.s8≤1∧v.s7+v.s6≤0∧2≤v.s7+v.s6+v.s5):w.c1+1=v.s7+v.s6+v.s5∧w.c4+v.s7+v.s6=1∧w.c5=v.s6∧w.c6+1=v.s8+v.s7∧w.c7+v.s8=2∧w.c8+1=v.s8∧w.c0+w.c2+w.c3+w.c9=0:=JZ 1 5 8 [l,d,u,d,d,u,h,h,e] hw
abbrev R999(v w:CVec):Prop:=v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c8=0∧1≤v.c5∧2≤v.s7∧1≤v.s6∧v.s8+v.s5≤1∧w.c2=v.s8+v.s5∧w.c3+1=v.s6∧w.c4=2∧w.c5+2=v.s7∧w.c7=1∧w.c0+w.c1+w.c6+w.c8+w.c9=0
lemma L999{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c8=0∧1≤v.c5∧2≤v.s7∧1≤v.s6∧v.s8+v.s5≤1):R999 v w:=⟨_g.1,_g.2.1,_g.2.2.1,_g.2.2.2.1,_g.2.2.2.2,JZ 1 5 7 [l,l,u,h,d,u,d,e] hw⟩
abbrev R1000(v w:CVec):Prop:=v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c8=0∧2≤v.s7∧1≤v.s6∧2≤v.s8+v.s5∧w.c1+1=v.s8+v.s5∧w.c2=1∧w.c3+1=v.s6∧w.c4=2∧w.c5+2=v.s7∧w.c7=1∧w.c0+w.c6+w.c8+w.c9=0
lemma L1000{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c8=0∧2≤v.s7∧1≤v.s6∧2≤v.s8+v.s5):R1000 v w:=⟨_g.1,_g.2.1,_g.2.2.1,_g.2.2.2,JZ 1 5 7 [l,l,u,h,d,u,d,u,e] hw⟩
lemma L1001{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c8+v.c6=0∧1≤v.c5∧2≤v.s7∧v.s8+v.s6+v.s5≤1):w.c3=v.s8+v.s5∧w.c4=v.s6+1∧w.c5+2=v.s7∧w.c7=1∧w.c0+w.c1+w.c2+w.c6+w.c8+w.c9=0:=JZ 1 5 7 [l,l,u,h,d,d,e] hw
abbrev R1002(v w:CVec):Prop:=v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c8+v.c6=0∧2≤v.s7∧2≤v.s8+v.s6+v.s5∧w.c1+1=v.s8+v.s6+v.s5∧w.c3+v.s6=1∧w.c4=v.s6+1∧w.c5+2=v.s7∧w.c7=1∧w.c0+w.c2+w.c6+w.c8+w.c9=0
lemma L1002{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c8+v.c6=0∧2≤v.s7∧2≤v.s8+v.s6+v.s5):R1002 v w:=⟨_g.1,_g.2.1,_g.2.2,JZ 1 5 7 [l,l,u,h,d,d,u,h,e] hw⟩
lemma L1003{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c8=0∧1≤v.c5∧1≤v.c7∧v.s7≤1∧1≤v.s6∧v.s8+v.s5≤1):w.c2=v.s8+v.s5∧w.c3+1=v.s6∧w.c4=v.s7∧w.c6+v.s7=2∧w.c7+1=v.s7∧w.c0+w.c1+w.c5+w.c8+w.c9=0:=JZ 1 5 7 [l,l,d,u,h,u,d,e] hw
abbrev R1004(v w:CVec):Prop:=v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c8=0∧1≤v.c7∧v.s7≤1∧1≤v.s6∧2≤v.s8+v.s5∧w.c1+1=v.s8+v.s5∧w.c2=1∧w.c3+1=v.s6∧w.c4=v.s7∧w.c6+v.s7=2∧w.c7+1=v.s7∧w.c0+w.c5+w.c8+w.c9=0
lemma L1004{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c8=0∧1≤v.c7∧v.s7≤1∧1≤v.s6∧2≤v.s8+v.s5):R1004 v w:=⟨_g.1,_g.2.1,_g.2.2.1,_g.2.2.2.1,_g.2.2.2.2,JZ 1 5 7 [l,l,d,u,h,u,d,u,e] hw⟩
lemma L1005{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c8+v.c6=0∧1≤v.c5∧1≤v.c7∧v.s7≤1∧v.s8+v.s6+v.s5≤1):w.c3=v.s8+v.s5∧w.c4+1=v.s7+v.s6∧w.c6+v.s7=2∧w.c7+1=v.s7∧w.c0+w.c1+w.c2+w.c5+w.c8+w.c9=0:=JZ 1 5 7 [l,l,d,u,h,d,e] hw
lemma L1006{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c8+v.c6=0∧1≤v.c7∧v.s7≤1∧2≤v.s8+v.s6+v.s5):w.c1+1=v.s8+v.s6+v.s5∧w.c3+v.s6=1∧w.c4+1=v.s7+v.s6∧w.c6+v.s7=2∧w.c7+1=v.s7∧w.c0+w.c2+w.c5+w.c8+w.c9=0:=JZ 1 5 7 [l,l,d,u,h,d,u,h,e] hw
lemma L1007{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c7+v.c8=0∧1≤v.c5∧2≤v.s6∧v.s8+v.s7+v.s5≤1):w.c2=v.s8+v.s7+v.s5+1∧w.c3+2=v.s6∧w.c6=1∧w.c0+w.c1+w.c4+w.c5+w.c7+w.c8+w.c9=0:=JZ 1 5 6 [l,l,l,u,h,h,d,e] hw
abbrev R1008(v w:CVec):Prop:=v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c7+v.c8=0∧2≤v.s6∧2≤v.s8+v.s7+v.s5∧w.c1+1=v.s8+v.s7+v.s5∧w.c2=2∧w.c3+2=v.s6∧w.c6=1∧w.c0+w.c4+w.c5+w.c7+w.c8+w.c9=0
lemma L1008{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c7+v.c8=0∧2≤v.s6∧2≤v.s8+v.s7+v.s5):R1008 v w:=⟨_g.1,_g.2.1,_g.2.2,JZ 1 5 6 [l,l,l,u,h,h,d,u,e] hw⟩
lemma L1009{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c7+v.c8=0∧1≤v.c5∧1≤v.c6∧v.s6≤1∧v.s8+v.s7+v.s5≤1):w.c2+1=v.s8+v.s7+v.s6+v.s5∧w.c5+v.s6=2∧w.c6+1=v.s6∧w.c0+w.c1+w.c3+w.c4+w.c7+w.c8+w.c9=0:=JZ 1 5 6 [l,l,l,d,u,h,h,e] hw
lemma L1010{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c7+v.c8=0∧1≤v.c6∧v.s6≤1∧2≤v.s8+v.s7+v.s5):w.c1+1=v.s8+v.s7+v.s5∧w.c2=v.s6∧w.c5+v.s6=2∧w.c6+1=v.s6∧w.c0+w.c3+w.c4+w.c7+w.c8+w.c9=0:=JZ 1 5 6 [l,l,l,d,u,h,h,u,e] hw
lemma L1011{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1=0∧1≤v.c2∧v.s8≤1∧v.s8≤v.s6∧2≤v.s8+v.s5∧v.s5≤1):w.c2+1=v.s8+v.s5∧w.c3+v.s8=v.s6∧w.c4=v.s8∧w.c5+v.s8=v.s7∧w.c6=v.s8∧w.c8=1∧w.c0+w.c1+w.c7+w.c9=0:=JZ 1 2 8 [l,u,l,u,d,u,d,e] hw
lemma L1012{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1=0∧1≤v.c2∧1≤v.c8∧v.s8≤1∧v.s8≤v.s6∧2≤v.s5):w.c1+1=v.s5∧w.c2=v.s8∧w.c3+v.s8=v.s6∧w.c4=v.s8∧w.c5+v.s8=v.s7∧w.c6=v.s8∧w.c8=1∧w.c0+w.c7+w.c9=0:=JZ 1 2 8 [l,u,l,u,d,u,d,u,e] hw
lemma L1013{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1=0∧1≤v.c2∧v.s8≤1∧v.s7≤v.s8∧v.s7≤v.s6∧2≤v.s7+v.s5∧v.s5≤1):w.c2+1=v.s7+v.s5∧w.c3+v.s7=v.s6∧w.c4=v.s7∧w.c6=v.s8∧w.c8=1∧w.c0+w.c1+w.c5+w.c7+w.c9=0:=JZ 1 2 8 [l,u,l,u,l,u,d,e] hw
lemma L1014{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1=0∧1≤v.c2∧v.s8≤1∧v.s7≤v.s8∧v.s7≤v.s6∧2≤v.s5):w.c1+1=v.s5∧w.c2=v.s7∧w.c3+v.s7=v.s6∧w.c4=v.s7∧w.c6=v.s8∧w.c8=1∧w.c0+w.c5+w.c7+w.c9=0:=JZ 1 2 8 [l,u,l,u,l,u,d,u,e] hw
lemma L1015{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9=0∧1≤v.c1∧1≤v.c8∧v.s7≤1∧v.s7≤v.s6∧2≤v.s7+v.s5∧v.s5≤1):w.c2+1=v.s7+v.s5∧w.c3+v.s7=v.s6∧w.c4=v.s7∧w.c6=2∧w.c7+2=v.s8∧w.c9=1∧w.c0+w.c1+w.c5+w.c8=0:=JZ 1 1 8 [u,l,d,u,l,u,d,e] hw
lemma L1016{v w}(hw:NStep 1 v w)(_g:v.c0+v.c1+v.c8=0∧v.c9=1∧1≤v.c2∧1≤v.s6∧1≤v.s8+v.s5∧v.s8+v.s5≤1):w.c2=v.s8+v.s5∧w.c3+1=v.s6∧w.c4=1∧w.c5+1=v.s7∧w.c8=2∧w.c0+w.c1+w.c6+w.c7+w.c9=0:=JZ 1 2 9 [l,u,h,l,d,u,d,e] hw
lemma L1017{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9=0∧1≤v.c1∧1≤v.c8∧1≤v.s7∧v.s7≤1∧v.s7≤v.s6∧2≤v.s5):w.c1+1=v.s5∧w.c2=v.s7∧w.c3+v.s7=v.s6∧w.c4=v.s7∧w.c6=2∧w.c7+2=v.s8∧w.c9=1∧w.c0+w.c5+w.c8=0:=JZ 1 1 8 [u,l,d,u,l,u,d,u,e] hw
lemma L1018{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1=0∧1≤v.c2∧1≤v.c8∧v.s7≤1∧v.s7≤v.s6∧2≤v.s7+v.s5∧v.s5≤1):w.c2+1=v.s7+v.s5∧w.c3+v.s7=v.s6∧w.c4=v.s7∧w.c6=1∧w.c7+1=v.s8∧w.c8=1∧w.c0+w.c1+w.c5+w.c9=0:=JZ 1 2 8 [l,u,d,u,l,u,d,e] hw
lemma L1019{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1=0∧1≤v.c2∧1≤v.c8∧v.s7≤1∧v.s7≤v.s6∧2≤v.s5):w.c1+1=v.s5∧w.c2=v.s7∧w.c3+v.s7=v.s6∧w.c4=v.s7∧w.c6=1∧w.c7+1=v.s8∧w.c8=1∧w.c0+w.c5+w.c9=0:=JZ 1 2 8 [l,u,d,u,l,u,d,u,e] hw
lemma L1020{v w}(hw:NStep 1 v w)(_g:v.c0=0∧v.c9=1∧1≤v.c1∧1≤v.s7∧1≤v.s6∧1≤v.s5∧v.s5≤1):w.c2=v.s5∧w.c3+1=v.s6∧w.c4=1∧w.c5+1=v.s7∧w.c6=1∧w.c7+1=v.s8∧w.c8=1∧w.c9=1∧w.c0+w.c1=0:=JZ 1 1 9 [d,u,d,u,d,u,d,e] hw
lemma L1021{v w}(hw:NStep 1 v w)(_g:v.c0+v.c1=0∧v.c9=1∧1≤v.c2∧1≤v.s6∧1≤v.s5∧v.s5≤1):w.c2=v.s5∧w.c3+1=v.s6∧w.c4=1∧w.c5+1=v.s7∧w.c7=v.s8∧w.c8=2∧w.c0+w.c1+w.c6+w.c9=0:=JZ 1 2 9 [l,u,u,l,d,u,d,e] hw
lemma L1022{v w}(hw:NStep 1 v w)(_g:v.c0+v.c1=0∧v.c9=1∧1≤v.c2∧1≤v.s6∧2≤v.s5):w.c1+1=v.s5∧w.c2=1∧w.c3+1=v.s6∧w.c4=1∧w.c5+1=v.s7∧w.c7=v.s8∧w.c8=2∧w.c0+w.c6+w.c9=0:=JZ 1 2 9 [l,u,u,l,d,u,d,u,e] hw
lemma L1023{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9=0∧1≤v.c1∧1≤v.c8∧1≤v.s7∧1≤v.s6∧1≤v.s5∧v.s5≤1):w.c2=v.s5∧w.c3+1=v.s6∧w.c4=1∧w.c5+1=v.s7∧w.c6=2∧w.c7+2=v.s8∧w.c9=1∧w.c0+w.c1+w.c8=0:=JZ 1 1 8 [u,l,d,u,d,u,d,e] hw
abbrev R1024(v w:CVec):Prop:=v.c0+v.c9=0∧1≤v.c1∧1≤v.c8∧1≤v.s7∧1≤v.s6∧2≤v.s5∧w.c1+1=v.s5∧w.c2=1∧w.c3+1=v.s6∧w.c4=1∧w.c5+1=v.s7∧w.c6=2∧w.c7+2=v.s8∧w.c9=1∧w.c0+w.c8=0
lemma L1024{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9=0∧1≤v.c1∧1≤v.c8∧1≤v.s7∧1≤v.s6∧2≤v.s5):R1024 v w:=⟨_g.1,_g.2.1,_g.2.2.1,_g.2.2.2.1,_g.2.2.2.2.1,_g.2.2.2.2.2,JZ 1 1 8 [u,l,d,u,d,u,d,u,e] hw⟩
lemma L1025{v w}(hw:NStep 1 v w)(_g:v.c0+v.c1+v.c8=0∧v.c9=1∧1≤v.c2∧1≤v.s6∧2≤v.s8+v.s5):w.c1+1=v.s8+v.s5∧w.c2=1∧w.c3+1=v.s6∧w.c4=1∧w.c5+1=v.s7∧w.c8=2∧w.c0+w.c6+w.c7+w.c9=0:=JZ 1 2 9 [l,u,h,l,d,u,d,u,e] hw
lemma L1026{v w}(hw:NStep 1 v w)(_g:v.c0=0∧v.c9=1∧1≤v.c1∧1≤v.s7∧1≤v.s6∧2≤v.s5):w.c1+1=v.s5∧w.c2=1∧w.c3+1=v.s6∧w.c4=1∧w.c5+1=v.s7∧w.c6=1∧w.c7+1=v.s8∧w.c8=1∧w.c9=1∧w.c0=0:=JZ 1 1 9 [d,u,d,u,d,u,d,u,e] hw
lemma L1027{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1=0∧1≤v.c2∧1≤v.c8∧1≤v.s6∧1≤v.s5∧v.s5≤1):w.c2=v.s5∧w.c3+1=v.s6∧w.c4=1∧w.c5+1=v.s7∧w.c6=1∧w.c7+1=v.s8∧w.c8=1∧w.c0+w.c1+w.c9=0:=JZ 1 2 8 [l,u,d,u,d,u,d,e] hw
lemma L1028{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1=0∧1≤v.c2∧1≤v.c8∧1≤v.s6∧2≤v.s5):w.c1+1=v.s5∧w.c2=1∧w.c3+1=v.s6∧w.c4=1∧w.c5+1=v.s7∧w.c6=1∧w.c7+1=v.s8∧w.c8=1∧w.c0+w.c9=0:=JZ 1 2 8 [l,u,d,u,d,u,d,u,e] hw
lemma L1029{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c4+v.c5=0∧1≤v.c3∧1≤v.c8∧v.s8≤1∧2≤v.s6+v.s5):w.c3+1=v.s6+v.s5∧w.c5=v.s7∧w.c6=v.s8∧w.c7=1∧w.c0+w.c1+w.c2+w.c4+w.c8+w.c9=0:=JZ 1 3 8 [l,l,u,u,u,l,e] hw
lemma L1030{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2=0∧1≤v.c3∧1≤v.c8∧v.s8≤1∧1≤v.s5∧v.s5≤1):w.c2=v.s5∧w.c3+1=v.s6∧w.c5=v.s7∧w.c6=v.s8∧w.c7=1∧w.c0+w.c1+w.c4+w.c8+w.c9=0:=JZ 1 3 8 [l,l,u,u,u,l,d,e] hw
abbrev R1031(v w:CVec):Prop:=v.c0+v.c9+v.c1+v.c2=0∧1≤v.c3∧1≤v.c8∧v.s8≤1∧2≤v.s5∧w.c1+1=v.s5∧w.c2=1∧w.c3+1=v.s6∧w.c5=v.s7∧w.c6=v.s8∧w.c7=1∧w.c0+w.c4+w.c8+w.c9=0
lemma L1031{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2=0∧1≤v.c3∧1≤v.c8∧v.s8≤1∧2≤v.s5):R1031 v w:=⟨_g.1,_g.2.1,_g.2.2.1,_g.2.2.2.1,_g.2.2.2.2,JZ 1 3 8 [l,l,u,u,u,l,d,u,e] hw⟩
lemma L1032{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c8=0∧1≤v.c3∧1≤v.c7∧2≤v.s8+v.s6+v.s5∧v.s8+v.s7+v.s5≤1):w.c3+1=v.s8+v.s6+v.s5∧w.c4=v.s7∧w.c7=1∧w.c0+w.c1+w.c2+w.c5+w.c6+w.c8+w.c9=0:=JZ 1 3 7 [l,l,u,h,l,u,e] hw
lemma L1033{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c8=0∧1≤v.c3∧v.s7≤1∧2≤v.s8+v.s7+v.s5∧v.s8+v.s5≤1):w.c2+1=v.s8+v.s7+v.s5∧w.c3+v.s7=v.s6∧w.c4=v.s7∧w.c7=1∧w.c0+w.c1+w.c5+w.c6+w.c8+w.c9=0:=JZ 1 3 7 [l,l,u,h,l,u,d,e] hw
lemma L1034{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c8=0∧1≤v.c3∧1≤v.c7∧v.s7≤1∧2≤v.s8+v.s5):w.c1+1=v.s8+v.s5∧w.c2=v.s7∧w.c3+v.s7=v.s6∧w.c4=v.s7∧w.c7=1∧w.c0+w.c5+w.c6+w.c8+w.c9=0:=JZ 1 3 7 [l,l,u,h,l,u,d,u,e] hw
lemma L1035{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c8=0∧1≤v.c2∧1≤v.c7∧v.s7≤2∧2≤v.s8+v.s6+v.s5∧v.s6+1≤v.s7∧v.s8+v.s5≤1):w.c2+1=v.s8+v.s6+v.s5∧w.c4=v.s7∧w.c8=1∧w.c0+w.c1+w.c3+w.c5+w.c6+w.c7+w.c9=0:=JZ 1 2 7 [l,u,h,l,l,u,l,e] hw
lemma L1036{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c8=0∧1≤v.c2∧1≤v.c7∧v.s7≤2∧v.s7≤v.s6+1∧3≤v.s8+v.s7+v.s5∧v.s8+v.s5≤1):w.c2+2=v.s8+v.s7+v.s5∧w.c3+v.s7=v.s6+1∧w.c4=v.s7∧w.c8=1∧w.c0+w.c1+w.c5+w.c6+w.c7+w.c9=0:=JZ 1 2 7 [l,u,h,l,l,u,d,e] hw
lemma L1037{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1=0∧1≤v.c2∧v.s8≤1∧v.s7≤v.s8∧v.s7≤v.s6∧v.s6≤v.s7∧2≤v.s5):w.c1+1=v.s5∧w.c2=v.s6∧w.c4=v.s7∧w.c6=v.s8∧w.c8=1∧w.c0+w.c3+w.c5+w.c7+w.c9=0:=JZ 1 2 8 [l,u,l,u,l,u,l,u,e] hw
lemma L1038{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c8=0∧1≤v.c1∧1≤v.c7∧v.s7≤2∧2≤v.s6+v.s5∧3≤v.s7+v.s5∧v.s5≤1):w.c2+2=v.s7+v.s5∧w.c3+v.s7=v.s6+1∧w.c4=v.s7∧w.c6=1∧w.c7+1=v.s8∧w.c9=1∧w.c0+w.c1+w.c5+w.c8=0:=JZ 1 1 7 [u,l,d,u,l,u,d,e] hw
lemma L1039{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c8=0∧1≤v.c2∧1≤v.c7∧2≤v.s8+v.s6+v.s5∧v.s8+v.s7+v.s5≤2):w.c3+1=v.s8+v.s6+v.s5∧w.c4=v.s7∧w.c8=1∧w.c0+w.c1+w.c2+w.c5+w.c6+w.c7+w.c9=0:=JZ 1 2 7 [l,u,h,l,l,u,e] hw
abbrev R1040(v w:CVec):Prop:=v.c0+v.c9+v.c1+v.c8=0∧1≤v.c2∧1≤v.c7∧v.s7≤2∧v.s7≤v.s6+1∧2≤v.s8+v.s5∧w.c1+1=v.s8+v.s5∧w.c2+1=v.s7∧w.c3+v.s7=v.s6+1∧w.c4=v.s7∧w.c8=1∧w.c0+w.c5+w.c6+w.c7+w.c9=0
lemma L1040{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c8=0∧1≤v.c2∧1≤v.c7∧v.s7≤2∧v.s7≤v.s6+1∧2≤v.s8+v.s5):R1040 v w:=⟨_g.1,_g.2.1,_g.2.2.1,_g.2.2.2.1,_g.2.2.2.2.1,_g.2.2.2.2.2,JZ 1 2 7 [l,u,h,l,l,u,d,u,e] hw⟩
lemma L1041{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c7=0∧1≤v.c3∧1≤v.c8∧v.s8≤1∧2≤v.s7+v.s5):w.c1+1=v.s7+v.s5∧w.c2=1∧w.c3+1=v.s6∧w.c6=v.s8∧w.c7=1∧w.c0+w.c4+w.c5+w.c8+w.c9=0:=JZ 1 3 8 [l,l,u,u,h,l,d,u,e] hw
lemma L1042{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c8=0∧1≤v.c1∧1≤v.c7∧v.s8+1≤v.s7∧2≤v.s6+v.s5∧v.s7+v.s5≤2):w.c3+1=v.s6+v.s5∧w.c4=v.s7∧w.c6=v.s8∧w.c9=1∧w.c0+w.c1+w.c2+w.c5+w.c7+w.c8=0:=JZ 1 1 7 [u,l,l,u,l,u,e] hw
lemma L1043{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9=0∧1≤v.c1∧1≤v.c8∧v.s8≤2∧v.s7+1≤v.s8∧v.s7≤v.s6∧2≤v.s7+v.s5∧v.s5≤1):w.c2+1=v.s7+v.s5∧w.c3+v.s7=v.s6∧w.c4=v.s7∧w.c6=v.s8∧w.c9=1∧w.c0+w.c1+w.c5+w.c7+w.c8=0:=JZ 1 1 8 [u,l,l,u,l,u,d,e] hw
lemma L1044{v w}(hw:NStep 1 v w)(_g:v.c0=0∧v.c9=1∧1≤v.c1∧v.s8≤1∧v.s8≤v.s7∧v.s8≤v.s6∧2≤v.s8+v.s5∧v.s5≤1):w.c2+1=v.s8+v.s5∧w.c3+v.s8=v.s6∧w.c4=v.s8∧w.c5+v.s8=v.s7∧w.c6=v.s8∧w.c8=1∧w.c9=1∧w.c0+w.c1+w.c7=0:=JZ 1 1 9 [d,u,l,u,d,u,d,e] hw
lemma L1045{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c8=0∧1≤v.c1∧1≤v.c7∧2≤v.s7∧2≤v.s6+v.s5∧v.s7+v.s5≤2):w.c3+1=v.s6+v.s5∧w.c4=v.s7∧w.c6=1∧w.c7+1=v.s8∧w.c9=1∧w.c0+w.c1+w.c2+w.c5+w.c8=0:=JZ 1 1 7 [u,l,d,u,l,u,e] hw
lemma L1046{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c8=0∧1≤v.c1∧1≤v.c7∧2≤v.s7∧v.s7≤2∧v.s7≤v.s6+1∧2≤v.s5):w.c1+1=v.s5∧w.c2+1=v.s7∧w.c3+v.s7=v.s6+1∧w.c4=v.s7∧w.c6=1∧w.c7+1=v.s8∧w.c9=1∧w.c0+w.c5+w.c8=0:=JZ 1 1 7 [u,l,d,u,l,u,d,u,e] hw
lemma L1047{v w}(hw:NStep 1 v w)(_g:v.c0+v.c1+v.c2+v.c8=0∧v.c9=1∧1≤v.c3∧2≤v.s8+v.s5):w.c1+1=v.s8+v.s5∧w.c2=1∧w.c3+1=v.s6∧w.c5=v.s7∧w.c7+v.s8=1∧w.c8=v.s8+1∧w.c0+w.c4+w.c6+w.c9=0:=JZ 1 3 9 [l,d,u,h,u,l,d,u,e] hw
lemma L1048{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9=0∧1≤v.c1∧1≤v.c8∧v.s8≤v.s7+1∧2≤v.s6+v.s5∧v.s8+v.s5≤2):w.c3+1=v.s6+v.s5∧w.c4+1=v.s8∧w.c5+v.s8=v.s7+1∧w.c6=v.s8∧w.c9=1∧w.c0+w.c1+w.c2+w.c7+w.c8=0:=JZ 1 1 8 [u,l,l,u,d,u,e] hw
lemma L1049{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9=0∧1≤v.c1∧1≤v.c8∧v.s8≤2∧v.s8≤v.s7+1∧2≤v.s6+v.s5∧3≤v.s8+v.s5∧v.s5≤1):w.c2+2=v.s8+v.s5∧w.c3+v.s8=v.s6+1∧w.c4+1=v.s8∧w.c5+v.s8=v.s7+1∧w.c6=v.s8∧w.c9=1∧w.c0+w.c1+w.c7+w.c8=0:=JZ 1 1 8 [u,l,l,u,d,u,d,e] hw
lemma L1050{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9=0∧1≤v.c1∧1≤v.c8∧v.s8≤2∧v.s8≤v.s7+1∧v.s8≤v.s6+1∧2≤v.s5):w.c1+1=v.s5∧w.c2+1=v.s8∧w.c3+v.s8=v.s6+1∧w.c4+1=v.s8∧w.c5+v.s8=v.s7+1∧w.c6=v.s8∧w.c9=1∧w.c0+w.c7+w.c8=0:=JZ 1 1 8 [u,l,l,u,d,u,d,u,e] hw
abbrev R1051(v w:CVec):Prop:=v.c0+v.c9+v.c4+v.c5=0∧1≤v.c1∧1≤v.c8∧1≤v.s7∧2≤v.s6+v.s5∧w.c3+1=v.s6+v.s5∧w.c4=1∧w.c5+1=v.s7∧w.c6=2∧w.c7+2=v.s8∧w.c9=1∧w.c0+w.c1+w.c2+w.c8=0
lemma L1051{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c4+v.c5=0∧1≤v.c1∧1≤v.c8∧1≤v.s7∧2≤v.s6+v.s5):R1051 v w:=⟨_g.1,_g.2.1,_g.2.2.1,_g.2.2.2.1,_g.2.2.2.2,JZ 1 1 8 [u,l,d,u,d,u,e] hw⟩
lemma L1052{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c2+v.c7+v.c4+v.c5=0∧1≤v.c1∧1≤v.c8∧2≤v.s7+v.s6+v.s5):w.c3+1=v.s7+v.s6+v.s5∧w.c5+v.s7=1∧w.c6=v.s7+1∧w.c7+2=v.s8∧w.c9=1∧w.c0+w.c1+w.c2+w.c4+w.c8=0:=JZ 1 1 8 [u,l,d,d,u,h,e] hw
lemma L1053{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c2+v.c7=0∧1≤v.c1∧1≤v.c8∧1≤v.s7+v.s6∧1≤v.s5∧v.s7+v.s5≤1):w.c2=v.s5∧w.c3+1=v.s7+v.s6∧w.c5+v.s7=1∧w.c6=v.s7+1∧w.c7+2=v.s8∧w.c9=1∧w.c0+w.c1+w.c4+w.c8=0:=JZ 1 1 8 [u,l,d,d,u,h,d,e] hw
lemma L1054{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c2+v.c7=0∧1≤v.c1∧1≤v.c8∧1≤v.s7+v.s6∧2≤v.s7+v.s5):w.c1+1=v.s7+v.s5∧w.c2+v.s7=1∧w.c3+1=v.s7+v.s6∧w.c5+v.s7=1∧w.c6=v.s7+1∧w.c7+2=v.s8∧w.c9=1∧w.c0+w.c4+w.c8=0:=JZ 1 1 8 [u,l,d,d,u,h,d,u,e] hw
lemma L1055{v w}(hw:NStep 1 v w)(_g:v.c0+v.c1+v.c2+v.c8=0∧v.c9=1∧1≤v.c3∧1≤v.s8+v.s5∧v.s8+v.s5≤1):w.c2=v.s8+v.s5∧w.c3+1=v.s6∧w.c5=v.s7∧w.c7+v.s8=1∧w.c8=v.s8+1∧w.c0+w.c1+w.c4+w.c6+w.c9=0:=JZ 1 3 9 [l,d,u,h,u,l,d,e] hw
lemma L1056{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1=0∧1≤v.c2∧1≤v.c8∧2≤v.s6+v.s5∧v.s8+v.s5≤1):w.c3+1=v.s6+v.s5∧w.c4=v.s8∧w.c5+v.s8=v.s7∧w.c6=v.s8∧w.c8=1∧w.c0+w.c1+w.c2+w.c7+w.c9=0:=JZ 1 2 8 [l,u,l,u,d,u,e] hw
lemma L1057{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3=0∧1≤v.c4∧1≤v.c8∧v.s8≤1∧v.s8≤v.s7∧2≤v.s6+v.s5∧v.s5≤1):w.c3+1=v.s6+v.s5∧w.c4=v.s8∧w.c5+v.s8=v.s7∧w.c6=v.s8∧w.c7=1∧w.c0+w.c1+w.c2+w.c8+w.c9=0:=JZ 1 4 8 [l,l,u,u,d,u,e] hw
lemma L1058{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3=0∧1≤v.c4∧1≤v.c8∧v.s8≤1∧2≤v.s7+v.s6+v.s5∧v.s7+v.s5≤1):w.c3+1=v.s7+v.s6+v.s5∧w.c5+v.s7=v.s8∧w.c6=v.s7∧w.c7=1∧w.c0+w.c1+w.c2+w.c4+w.c8+w.c9=0:=JZ 1 4 8 [l,l,u,d,u,h,e] hw
lemma L1059{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c3+v.c6=0∧1≤v.c2∧v.s8≤1∧v.s7≤v.s8∧2≤v.s6+v.s5):w.c1+1=v.s6+v.s5∧w.c3=v.s7∧w.c6=v.s8∧w.c8=1∧w.c0+w.c2+w.c4+w.c5+w.c7+w.c9=0:=JZ 1 2 8 [l,u,l,u,l,l,u,h,e] hw
lemma L1060{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c8=0∧1≤v.c1∧1≤v.c7∧v.s7≤2∧2≤v.s6+v.s5∧v.s6+1≤v.s7∧v.s5≤1):w.c2+1=v.s6+v.s5∧w.c4=v.s7∧w.c6=1∧w.c7+1=v.s8∧w.c9=1∧w.c0+w.c1+w.c3+w.c5+w.c8=0:=JZ 1 1 7 [u,l,d,u,l,u,l,e] hw
lemma L1061{v w}(hw:NStep 1 v w)(_g:v.c0+v.c1+v.c8=0∧v.c9=1∧1≤v.c2∧1≤v.s6∧v.s6≤1∧2≤v.s8+v.s5):w.c1+1=v.s8+v.s5∧w.c2=v.s6∧w.c4=1∧w.c5+1=v.s7∧w.c8=2∧w.c0+w.c3+w.c6+w.c7+w.c9=0:=JZ 1 2 9 [l,u,h,l,d,u,l,u,e] hw
lemma L1062{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c8=0∧1≤v.c3∧v.s7≤1∧2≤v.s8+v.s6+v.s5∧v.s6≤v.s7∧v.s8+v.s5≤1):w.c2+1=v.s8+v.s6+v.s5∧w.c4=v.s7∧w.c7=1∧w.c0+w.c1+w.c3+w.c5+w.c6+w.c8+w.c9=0:=JZ 1 3 7 [l,l,u,h,l,u,l,e] hw
lemma L1063{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c8=0∧1≤v.c2∧1≤v.c7∧v.s7≤2∧3≤v.s8+v.s7+v.s5∧v.s8+v.s6+v.s5≤1):w.c3+2=v.s8+v.s7+v.s5∧w.c4=v.s6+1∧w.c8=1∧w.c0+w.c1+w.c2+w.c5+w.c6+w.c7+w.c9=0:=JZ 1 2 7 [l,u,h,l,l,d,e] hw
lemma L1064{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c7=0∧1≤v.c3∧1≤v.c8∧v.s8≤1∧2≤v.s7+v.s6+v.s5∧v.s6≤1∧v.s7+v.s5≤1):w.c2+1=v.s7+v.s6+v.s5∧w.c6=v.s8∧w.c7=1∧w.c0+w.c1+w.c3+w.c4+w.c5+w.c8+w.c9=0:=JZ 1 3 8 [l,l,u,u,h,l,l,e] hw
lemma L1065{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9=0∧1≤v.c1∧1≤v.c8∧1≤v.s7∧2≤v.s6+v.s5∧v.s6≤1∧v.s5≤1):w.c2+1=v.s6+v.s5∧w.c4=1∧w.c5+1=v.s7∧w.c6=2∧w.c7+2=v.s8∧w.c9=1∧w.c0+w.c1+w.c3+w.c8=0:=JZ 1 1 8 [u,l,d,u,d,u,l,e] hw
lemma L1066{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c2+v.c7=0∧1≤v.c1∧1≤v.c8∧2≤v.s7+v.s6+v.s5∧v.s7+v.s6≤1∧v.s7+v.s5≤1):w.c2+1=v.s7+v.s6+v.s5∧w.c5+v.s7=1∧w.c6=v.s7+1∧w.c7+2=v.s8∧w.c9=1∧w.c0+w.c1+w.c3+w.c4+w.c8=0:=JZ 1 1 8 [u,l,d,d,u,h,l,e] hw
lemma L1067{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1=0∧1≤v.c2∧1≤v.c8∧v.s7≤1∧2≤v.s6+v.s5∧v.s6≤v.s7∧v.s5≤1):w.c2+1=v.s6+v.s5∧w.c4=v.s7∧w.c6=1∧w.c7+1=v.s8∧w.c8=1∧w.c0+w.c1+w.c3+w.c5+w.c9=0:=JZ 1 2 8 [l,u,d,u,l,u,l,e] hw
lemma L1068{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1=0∧1≤v.c2∧1≤v.c8∧v.s7≤1∧v.s7≤v.s6∧v.s6≤v.s7∧2≤v.s5):w.c1+1=v.s5∧w.c2=v.s6∧w.c4=v.s7∧w.c6=1∧w.c7+1=v.s8∧w.c8=1∧w.c0+w.c3+w.c5+w.c9=0:=JZ 1 2 8 [l,u,d,u,l,u,l,u,e] hw
lemma L1069{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1=0∧1≤v.c2∧v.s8≤1∧2≤v.s6+v.s5∧v.s6≤v.s8∧v.s5≤1):w.c2+1=v.s6+v.s5∧w.c4=v.s8∧w.c5+v.s8=v.s7∧w.c6=v.s8∧w.c8=1∧w.c0+w.c1+w.c3+w.c7+w.c9=0:=JZ 1 2 8 [l,u,l,u,d,u,l,e] hw
lemma L1070{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9=0∧1≤v.c1∧1≤v.c8∧v.s7≤1∧2≤v.s6+v.s5∧v.s6≤v.s7∧v.s5≤1):w.c2+1=v.s6+v.s5∧w.c4=v.s7∧w.c6=2∧w.c7+2=v.s8∧w.c9=1∧w.c0+w.c1+w.c3+w.c5+w.c8=0:=JZ 1 1 8 [u,l,d,u,l,u,l,e] hw
lemma L1071{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9=0∧1≤v.c1∧1≤v.c8∧1≤v.s7∧v.s7≤1∧v.s7≤v.s6∧v.s6≤v.s7∧2≤v.s5):w.c1+1=v.s5∧w.c2=v.s6∧w.c4=v.s7∧w.c6=2∧w.c7+2=v.s8∧w.c9=1∧w.c0+w.c3+w.c5+w.c8=0:=JZ 1 1 8 [u,l,d,u,l,u,l,u,e] hw
lemma L1072{v w}(hw:NStep 1 v w)(_g:v.c0+v.c1+v.c8=0∧v.c9=1∧1≤v.c2∧2≤v.s8+v.s6+v.s5∧v.s6≤1∧v.s8+v.s5≤1):w.c2+1=v.s8+v.s6+v.s5∧w.c4=1∧w.c5+1=v.s7∧w.c8=2∧w.c0+w.c1+w.c3+w.c6+w.c7+w.c9=0:=JZ 1 2 9 [l,u,h,l,d,u,l,e] hw
lemma L1073{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c3+v.c6=0∧1≤v.c2∧1≤v.c8∧2≤v.s7+v.s6+v.s5∧v.s7≤1∧v.s6+v.s5≤1):w.c3+1=v.s7+v.s6+v.s5∧w.c6=1∧w.c7+1=v.s8∧w.c8=1∧w.c0+w.c1+w.c2+w.c4+w.c5+w.c9=0:=JZ 1 2 8 [l,u,d,u,l,l,e] hw
lemma L1074{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c3+v.c6=0∧1≤v.c2∧1≤v.c8∧v.s7≤1∧2≤v.s6+v.s5):w.c1+1=v.s6+v.s5∧w.c3=v.s7∧w.c6=1∧w.c7+1=v.s8∧w.c8=1∧w.c0+w.c2+w.c4+w.c5+w.c9=0:=JZ 1 2 8 [l,u,d,u,l,l,u,h,e] hw
lemma L1075{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9=0∧1≤v.c1∧1≤v.c8∧1≤v.s7∧2≤v.s6+v.s5∧v.s7+v.s5≤1):w.c3+1=v.s6+v.s5∧w.c4=v.s7∧w.c6=2∧w.c7+2=v.s8∧w.c9=1∧w.c0+w.c1+w.c2+w.c5+w.c8=0:=JZ 1 1 8 [u,l,d,u,l,u,e] hw
lemma L1076{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1=0∧1≤v.c2∧v.s8≤1∧v.s7≤v.s8∧v.s6+1≤v.s7∧2≤v.s6+v.s5):w.c1+1=v.s6+v.s5∧w.c3+v.s6=v.s7∧w.c4=v.s6∧w.c6=v.s8∧w.c8=1∧w.c0+w.c2+w.c5+w.c7+w.c9=0:=JZ 1 2 8 [l,u,l,u,l,d,u,h,e] hw
lemma L1077{v w}(hw:NStep 1 v w)(_g:v.c0+v.c1+v.c8=0∧v.c9=1∧1≤v.c2∧v.s7≤1∧v.s7≤v.s6∧2≤v.s8+v.s7+v.s5∧v.s8+v.s5≤1):w.c2+1=v.s8+v.s7+v.s5∧w.c3+v.s7=v.s6∧w.c4=v.s7∧w.c8=2∧w.c0+w.c1+w.c5+w.c6+w.c7+w.c9=0:=JZ 1 2 9 [l,u,h,l,l,u,d,e] hw
lemma L1078{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9=0∧1≤v.c1∧1≤v.c8∧v.s7+2≤v.s8∧2≤v.s7+v.s6+v.s5∧v.s8+v.s5≤2):w.c3+1=v.s7+v.s6+v.s5∧w.c5+v.s7+1=v.s8∧w.c6=v.s7+1∧w.c9=1∧w.c0+w.c1+w.c2+w.c4+w.c7+w.c8=0:=JZ 1 1 8 [u,l,l,d,u,h,e] hw
lemma L1079{v w}(hw:NStep 1 v w)(_g:v.c0+v.c1+v.c2+v.c8+v.c7=0∧v.c9=1∧1≤v.c3∧1≤v.s8+v.s7+v.s5∧v.s8+v.s7+v.s5≤1):w.c2=v.s8+v.s7+v.s5∧w.c3+1=v.s6∧w.c7+v.s8=1∧w.c8=v.s8+1∧w.c0+w.c1+w.c4+w.c5+w.c6+w.c9=0:=JZ 1 3 9 [l,d,u,h,h,l,d,e] hw
lemma L1080{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9=0∧1≤v.c1∧1≤v.c8∧v.s7≤1∧v.s6+1≤v.s7∧2≤v.s6+v.s5):w.c1+1=v.s6+v.s5∧w.c3+v.s6=v.s7∧w.c4=v.s6∧w.c6=2∧w.c7+2=v.s8∧w.c9=1∧w.c0+w.c2+w.c5+w.c8=0:=JZ 1 1 8 [u,l,d,u,l,d,u,h,e] hw
lemma L1081{v w}(hw:NStep 1 v w)(_g:v.c0+v.c1=0∧v.c9=1∧1≤v.c2∧v.s7≤1∧v.s7≤v.s6∧2≤v.s7+v.s5∧v.s5≤1):w.c2+1=v.s7+v.s5∧w.c3+v.s7=v.s6∧w.c4=v.s7∧w.c7=v.s8∧w.c8=2∧w.c0+w.c1+w.c5+w.c6+w.c9=0:=JZ 1 2 9 [l,u,u,l,l,u,d,e] hw
lemma L1082{v w}(hw:NStep 1 v w)(_g:v.c0+v.c1=0∧v.c9=1∧1≤v.c2∧v.s7≤1∧v.s7≤v.s6∧2≤v.s5):w.c1+1=v.s5∧w.c2=v.s7∧w.c3+v.s7=v.s6∧w.c4=v.s7∧w.c7=v.s8∧w.c8=2∧w.c0+w.c5+w.c6+w.c9=0:=JZ 1 2 9 [l,u,u,l,l,u,d,u,e] hw
lemma L1083{v w}(hw:NStep 1 v w)(_g:v.c0=0∧v.c9=1∧1≤v.c1∧v.s8≤v.s7∧2≤v.s6+v.s5∧v.s8+v.s5≤1):w.c3+1=v.s6+v.s5∧w.c4=v.s8∧w.c5+v.s8=v.s7∧w.c6=v.s8∧w.c8=1∧w.c9=1∧w.c0+w.c1+w.c2+w.c7=0:=JZ 1 1 9 [d,u,l,u,d,u,e] hw
lemma L1084{v w}(hw:NStep 1 v w)(_g:v.c0=0∧v.c9=1∧1≤v.c1∧v.s7+1≤v.s8∧2≤v.s7+v.s6+v.s5∧v.s8+v.s5≤1):w.c3+1=v.s7+v.s6+v.s5∧w.c5+v.s7=v.s8∧w.c6=v.s7∧w.c8=1∧w.c9=1∧w.c0+w.c1+w.c2+w.c4+w.c7=0:=JZ 1 1 9 [d,u,l,d,u,h,e] hw
lemma L1085{v w}(hw:NStep 1 v w)(_g:v.c0+v.c1+v.c2+v.c7=0∧v.c9=1∧1≤v.c3∧1≤v.s8∧v.s8≤1∧1≤v.s7+v.s5∧v.s7+v.s5≤1):w.c2=v.s7+v.s5∧w.c3+1=v.s6∧w.c6=v.s8∧w.c8=2∧w.c0+w.c1+w.c4+w.c5+w.c7+w.c9=0:=JZ 1 3 9 [l,u,l,u,h,l,d,e] hw
lemma L1086{v w}(hw:NStep 1 v w)(_g:v.c0+v.c1+v.c2+v.c7=0∧v.c9=1∧1≤v.c3∧1≤v.s8∧v.s8≤1∧2≤v.s7+v.s5):w.c1+1=v.s7+v.s5∧w.c2=1∧w.c3+1=v.s6∧w.c6=v.s8∧w.c8=2∧w.c0+w.c4+w.c5+w.c7+w.c9=0:=JZ 1 3 9 [l,u,l,u,h,l,d,u,e] hw
lemma L1087{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9=0∧1≤v.c1∧1≤v.c8∧2≤v.s7+v.s6+v.s5∧v.s7≤1∧v.s6+1≤v.s7∧v.s6+v.s5≤1):w.c3+1=v.s7+v.s5∧w.c4=v.s6∧w.c6=2∧w.c7+2=v.s8∧w.c9=1∧w.c0+w.c1+w.c2+w.c5+w.c8=0:=JZ 1 1 8 [u,l,d,u,l,d,e] hw
lemma L1088{v w}(hw:NStep 1 v w)(_g:v.c0+v.c1+v.c2+v.c8=0∧v.c9=1∧1≤v.c3∧2≤v.s8+v.s6+v.s5∧v.s8+v.s5≤0):w.c3+1=v.s8+v.s6+v.s5∧w.c5=v.s7∧w.c7+v.s8=1∧w.c8=v.s8+1∧w.c0+w.c1+w.c2+w.c4+w.c6+w.c9=0:=JZ 1 3 9 [l,d,u,h,u,l,e] hw
lemma L1089{v w}(hw:NStep 1 v w)(_g:v.c0=0∧v.c9=1∧1≤v.c1∧1≤v.s7∧2≤v.s6+v.s5∧v.s7+v.s5≤1):w.c3+1=v.s6+v.s5∧w.c4=v.s7∧w.c6=1∧w.c7+1=v.s8∧w.c8=1∧w.c9=1∧w.c0+w.c1+w.c2+w.c5=0:=JZ 1 1 9 [d,u,d,u,l,u,e] hw
lemma L1090{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c3+v.c6=0∧1≤v.c1∧1≤v.c8∧2≤v.s7+v.s6+v.s5∧v.s7≤1∧v.s6+v.s5≤1):w.c3+1=v.s7+v.s6+v.s5∧w.c6=2∧w.c7+2=v.s8∧w.c9=1∧w.c0+w.c1+w.c2+w.c4+w.c5+w.c8=0:=JZ 1 1 8 [u,l,d,u,l,l,e] hw
lemma L1091{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c3+v.c6=0∧1≤v.c1∧1≤v.c8∧1≤v.s7∧v.s7≤1∧2≤v.s6+v.s5):w.c1+1=v.s6+v.s5∧w.c3=v.s7∧w.c6=2∧w.c7+2=v.s8∧w.c9=1∧w.c0+w.c2+w.c4+w.c5+w.c8=0:=JZ 1 1 8 [u,l,d,u,l,l,u,h,e] hw
lemma L1092{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c8=0∧1≤v.c1∧1≤v.c7∧2≤v.s6+v.s5∧v.s7+v.s5≤1):w.c3+1=v.s6+v.s5∧w.c4=v.s7∧w.c5=1∧w.c7+1=v.s8∧w.c9=1∧w.c0+w.c1+w.c2+w.c6+w.c8=0:=JZ 1 1 7 [u,l,d,l,u,u,e] hw
lemma L1093{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c8=0∧1≤v.c1∧1≤v.c7∧v.s7≤1∧v.s7≤v.s6∧2≤v.s7+v.s5∧v.s5≤1):w.c2+1=v.s7+v.s5∧w.c3+v.s7=v.s6∧w.c4=v.s7∧w.c5=1∧w.c7+1=v.s8∧w.c9=1∧w.c0+w.c1+w.c6+w.c8=0:=JZ 1 1 7 [u,l,d,l,u,u,d,e] hw
lemma L1094{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c8=0∧1≤v.c1∧1≤v.c7∧v.s7≤1∧v.s7≤v.s6∧2≤v.s5):w.c1+1=v.s5∧w.c2=v.s7∧w.c3+v.s7=v.s6∧w.c4=v.s7∧w.c5=1∧w.c7+1=v.s8∧w.c9=1∧w.c0+w.c6+w.c8=0:=JZ 1 1 7 [u,l,d,l,u,u,d,u,e] hw
lemma L1095{v w}(hw:NStep 1 v w)(_g:v.c0+v.c1+v.c2+v.c8=0∧v.c9=1∧1≤v.c3∧v.s6≤1∧2≤v.s8+v.s5):w.c1+1=v.s8+v.s5∧w.c2=v.s6∧w.c5=v.s7∧w.c7+v.s8=1∧w.c8=v.s8+1∧w.c0+w.c3+w.c4+w.c6+w.c9=0:=JZ 1 3 9 [l,d,u,h,u,l,l,u,e] hw
lemma L1096{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9=0∧1≤v.c1∧1≤v.c8∧2≤v.s7+v.s6+v.s5∧v.s8+v.s6+v.s5≤2):w.c5+1=v.s7+v.s6+v.s5∧w.c6=v.s8∧w.c9=1∧w.c0+w.c1+w.c2+w.c3+w.c4+w.c7+w.c8=0:=JZ 1 1 8 [u,l,l,u,e] hw
lemma L1097{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c3+v.c6=0∧1≤v.c1∧1≤v.c8∧v.s8≤2∧v.s8≤v.s7+1∧3≤v.s8+v.s6+v.s5∧v.s6+v.s5≤1):w.c3+2=v.s8+v.s6+v.s5∧w.c5+v.s8=v.s7+1∧w.c6=v.s8∧w.c9=1∧w.c0+w.c1+w.c2+w.c4+w.c7+w.c8=0:=JZ 1 1 8 [u,l,l,u,d,l,e] hw
lemma L1098{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c3+v.c6=0∧1≤v.c1∧1≤v.c8∧v.s8≤2∧v.s8≤v.s7+1∧2≤v.s6+v.s5):w.c1+1=v.s6+v.s5∧w.c3+1=v.s8∧w.c5+v.s8=v.s7+1∧w.c6=v.s8∧w.c9=1∧w.c0+w.c2+w.c4+w.c7+w.c8=0:=JZ 1 1 8 [u,l,l,u,d,l,u,h,e] hw
lemma L1099{v w}(hw:NStep 1 v w)(_g:v.c0+v.c1+v.c2+v.c3+v.c4+v.c8+v.c7=0∧v.c9=1∧1≤v.c5∧1≤v.s8+v.s6∧v.s8+v.s7+v.s5≤1):w.c2=v.s7+v.s5∧w.c3+1=v.s8+v.s6∧w.c6+v.s8=1∧w.c8=v.s8+1∧w.c0+w.c1+w.c4+w.c5+w.c7+w.c9=0:=JZ 1 5 9 [l,d,l,u,h,h,d,e] hw
lemma L1100{v w}(hw:NStep 1 v w)(_g:v.c0+v.c2+v.c7=0∧v.c9=1∧1≤v.c1∧1≤v.s6∧1≤v.s7+v.s5∧v.s7+v.s5≤1):w.c2=v.s7+v.s5∧w.c3+1=v.s6∧w.c5=1∧w.c7+1=v.s8∧w.c8=1∧w.c9=1∧w.c0+w.c1+w.c4+w.c6=0:=JZ 1 1 9 [d,u,d,l,u,h,d,e] hw
lemma L1101{v w}(hw:NStep 1 v w)(_g:v.c0=0∧v.c9=1∧1≤v.c1∧1≤v.s7∧1≤v.s6∧v.s6≤1∧2≤v.s5):w.c1+1=v.s5∧w.c2=v.s6∧w.c4=1∧w.c5+1=v.s7∧w.c6=1∧w.c7+1=v.s8∧w.c8=1∧w.c9=1∧w.c0+w.c3=0:=JZ 1 1 9 [d,u,d,u,d,u,l,u,e] hw
lemma L1102{v w}(hw:NStep 1 v w)(_g:v.c0=0∧v.c9=1∧1≤v.c1∧1≤v.s7∧2≤v.s6+v.s5∧v.s6≤1∧v.s5≤1):w.c2+1=v.s6+v.s5∧w.c4=1∧w.c5+1=v.s7∧w.c6=1∧w.c7+1=v.s8∧w.c8=1∧w.c9=1∧w.c0+w.c1+w.c3=0:=JZ 1 1 9 [d,u,d,u,d,u,l,e] hw
lemma L1103{v w}(hw:NStep 1 v w)(_g:v.c0+v.c1=0∧v.c9=1∧1≤v.c2∧2≤v.s6+v.s5∧v.s6≤1∧v.s5≤1):w.c2+1=v.s6+v.s5∧w.c4=1∧w.c5+1=v.s7∧w.c7=v.s8∧w.c8=2∧w.c0+w.c1+w.c3+w.c6+w.c9=0:=JZ 1 2 9 [l,u,u,l,d,u,l,e] hw
lemma L1104{v w}(hw:NStep 1 v w)(_g:v.c0+v.c1=0∧v.c9=1∧1≤v.c2∧1≤v.s6∧v.s6≤1∧2≤v.s5):w.c1+1=v.s5∧w.c2=v.s6∧w.c4=1∧w.c5+1=v.s7∧w.c7=v.s8∧w.c8=2∧w.c0+w.c3+w.c6+w.c9=0:=JZ 1 2 9 [l,u,u,l,d,u,l,u,e] hw
lemma L1105{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c8=0∧1≤v.c2∧1≤v.c7∧v.s7≤v.s6+1∧v.s8+v.s6+v.s5≤1):w.c4+1=v.s8+v.s7+v.s6+v.s5∧w.c8=1∧w.c0+w.c1+w.c2+w.c3+w.c5+w.c6+w.c7+w.c9=0:=JZ 1 2 7 [l,u,h,l,l,e] hw
lemma L1106{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c7+v.c6=0∧1≤v.c4∧1≤v.c8∧v.s8≤1∧2≤v.s7+v.s6+v.s5):w.c1+1=v.s7+v.s6+v.s5∧w.c5=v.s8∧w.c7=1∧w.c0+w.c2+w.c3+w.c4+w.c6+w.c8+w.c9=0:=JZ 1 4 8 [l,l,u,l,u,h,h,l,e] hw
lemma L1107{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c8=0∧1≤v.c1∧1≤v.c7∧v.s7≤2∧3≤v.s7+v.s5∧v.s6+v.s5≤1):w.c3+2=v.s7+v.s5∧w.c4=v.s6+1∧w.c6=1∧w.c7+1=v.s8∧w.c9=1∧w.c0+w.c1+w.c2+w.c5+w.c8=0:=JZ 1 1 7 [u,l,d,u,l,d,e] hw
lemma L1108{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1=0∧1≤v.c2∧1≤v.c8∧v.s8≤v.s6∧v.s6+v.s5≤1):w.c4+1=v.s8+v.s6+v.s5∧w.c5+v.s8=v.s7∧w.c6=v.s8∧w.c8=1∧w.c0+w.c1+w.c2+w.c3+w.c7+w.c9=0:=JZ 1 2 8 [l,u,l,u,d,e] hw
lemma L1109{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1=0∧1≤v.c2∧1≤v.c8∧v.s8≤1∧v.s8≤v.s6∧v.s6≤v.s8∧2≤v.s5):w.c1+1=v.s5∧w.c2=v.s6∧w.c4=v.s8∧w.c5+v.s8=v.s7∧w.c6=v.s8∧w.c8=1∧w.c0+w.c3+w.c7+w.c9=0:=JZ 1 2 8 [l,u,l,u,d,u,l,u,e] hw
lemma L1110{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c7=0∧1≤v.c4∧1≤v.c8∧v.s8≤1∧2≤v.s7+v.s5):w.c1+1=v.s7+v.s5∧w.c3=v.s6∧w.c5=v.s8∧w.c7=1∧w.c0+w.c2+w.c4+w.c6+w.c8+w.c9=0:=JZ 1 4 8 [l,l,u,l,u,h,u,l,e] hw
lemma L1111{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c8=0∧1≤v.c4∧1≤v.c7∧v.s7≤1∧v.s8+v.s6+v.s5≤1):w.c4+1=v.s8+v.s7+v.s6+v.s5∧w.c6=1∧w.c0+w.c1+w.c2+w.c3+w.c5+w.c7+w.c8+w.c9=0:=JZ 1 4 7 [l,l,l,u,h,e] hw
lemma L1112{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c7+v.c8=0∧1≤v.c4∧1≤v.c6∧v.s6≤1∧v.s8+v.s7+v.s5≤1):w.c2+1=v.s8+v.s7+v.s6+v.s5∧w.c6=1∧w.c0+w.c1+w.c3+w.c4+w.c5+w.c7+w.c8+w.c9=0:=JZ 1 4 6 [l,l,l,u,h,h,l,e] hw
lemma L1113{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c7+v.c8=0∧1≤v.c2∧1≤v.c6∧v.s7≤1∧v.s8+v.s6+v.s5≤1):w.c3+1=v.s8+v.s7+v.s6+v.s5∧w.c8=1∧w.c0+w.c1+w.c2+w.c4+w.c5+w.c6+w.c7+w.c9=0:=JZ 1 2 6 [l,u,h,l,l,l,e] hw
lemma L1114{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2=0∧1≤v.c3∧1≤v.c8∧v.s8≤1∧v.s7+v.s6+v.s5≤1):w.c6+1=v.s8+v.s7+v.s6+v.s5∧w.c7=1∧w.c0+w.c1+w.c2+w.c3+w.c4+w.c5+w.c8+w.c9=0:=JZ 1 3 8 [l,l,u,e] hw
lemma L1115{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c8+v.c3+v.c6=0∧1≤v.c1∧1≤v.c7∧v.s7≤1∧2≤v.s7+v.s6+v.s5∧v.s6+v.s5≤1):w.c3+1=v.s7+v.s6+v.s5∧w.c5=1∧w.c7+1=v.s8∧w.c9=1∧w.c0+w.c1+w.c2+w.c4+w.c6+w.c8=0:=JZ 1 1 7 [u,l,d,l,u,l,e] hw
lemma L1116{v w}(hw:NStep 1 v w)(_g:v.c0+v.c1+v.c2+v.c8=0∧v.c9=1∧1≤v.c3∧2≤v.s8+v.s6+v.s5∧v.s6≤1∧v.s8+v.s5≤1):w.c2+1=v.s8+v.s6+v.s5∧w.c5=v.s7∧w.c7+v.s8=1∧w.c8=v.s8+1∧w.c0+w.c1+w.c3+w.c4+w.c6+w.c9=0:=JZ 1 3 9 [l,d,u,h,u,l,l,e] hw
lemma L1117{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1=0∧1≤v.c2∧1≤v.c8∧2≤v.s7+v.s6+v.s5∧v.s8+v.s6+v.s5≤1):w.c5+1=v.s7+v.s6+v.s5∧w.c6=v.s8∧w.c8=1∧w.c0+w.c1+w.c2+w.c3+w.c4+w.c7+w.c9=0:=JZ 1 2 8 [l,u,l,u,e] hw
lemma L1118{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c3+v.c6=0∧1≤v.c2∧v.s8≤1∧2≤v.s8+v.s6+v.s5∧v.s6+v.s5≤1):w.c3+1=v.s8+v.s6+v.s5∧w.c5+v.s8=v.s7∧w.c6=v.s8∧w.c8=1∧w.c0+w.c1+w.c2+w.c4+w.c7+w.c9=0:=JZ 1 2 8 [l,u,l,u,d,l,e] hw
lemma L1119{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c3+v.c6=0∧1≤v.c2∧1≤v.c8∧v.s8≤1∧2≤v.s6+v.s5):w.c1+1=v.s6+v.s5∧w.c3=v.s8∧w.c5+v.s8=v.s7∧w.c6=v.s8∧w.c8=1∧w.c0+w.c2+w.c4+w.c7+w.c9=0:=JZ 1 2 8 [l,u,l,u,d,l,u,h,e] hw
lemma L1120{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c7=0∧1≤v.c5∧1≤v.c8∧v.s8≤1∧v.s8≤v.s6∧v.s6≤v.s8∧v.s7+v.s5≤1):w.c2+1=v.s7+v.s6+v.s5∧w.c5=v.s8∧w.c7=1∧w.c0+w.c1+w.c3+w.c4+w.c6+w.c8+w.c9=0:=JZ 1 5 8 [l,l,u,l,u,h,l,e] hw
lemma L1121{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c7=0∧1≤v.c3∧1≤v.c8∧v.s8≤1∧1≤v.s7+v.s5∧v.s7+v.s5≤1):w.c2=v.s7+v.s5∧w.c3+1=v.s6∧w.c6=v.s8∧w.c7=1∧w.c0+w.c1+w.c4+w.c5+w.c8+w.c9=0:=JZ 1 3 8 [l,l,u,u,h,l,d,e] hw
lemma L1122{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c8=0∧1≤v.c2∧1≤v.c7∧v.s7≤2∧v.s6+2≤v.s7∧2≤v.s8+v.s6+v.s5):w.c1+1=v.s8+v.s6+v.s5∧w.c3+v.s6+1=v.s7∧w.c4=v.s6+1∧w.c8=1∧w.c0+w.c2+w.c5+w.c6+w.c7+w.c9=0:=JZ 1 2 7 [l,u,h,l,l,d,u,h,e] hw
abbrev R1123(v w:CVec):Prop:=v.c0+v.c9+v.c8=0∧1≤v.c1∧1≤v.c7∧v.s7≤2∧v.s6+2≤v.s7∧2≤v.s6+v.s5∧w.c1+1=v.s6+v.s5∧w.c3+v.s6+1=v.s7∧w.c4=v.s6+1∧w.c6=1∧w.c7+1=v.s8∧w.c9=1∧w.c0+w.c2+w.c5+w.c8=0
lemma L1123{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c8=0∧1≤v.c1∧1≤v.c7∧v.s7≤2∧v.s6+2≤v.s7∧2≤v.s6+v.s5):R1123 v w:=⟨_g.1,_g.2.1,_g.2.2.1,_g.2.2.2.1,_g.2.2.2.2.1,_g.2.2.2.2.2,JZ 1 1 7 [u,l,d,u,l,d,u,h,e] hw⟩
lemma L1124{v w}(hw:NStep 1 v w)(_g:v.c0+v.c2+v.c7=0∧v.c9=1∧1≤v.c1∧1≤v.s7+v.s6∧1≤v.s5∧v.s7+v.s5≤1):w.c2=v.s5∧w.c3+1=v.s7+v.s6∧w.c5+v.s7=1∧w.c6=v.s7∧w.c7+1=v.s8∧w.c8=1∧w.c9=1∧w.c0+w.c1+w.c4=0:=JZ 1 1 9 [d,u,d,d,u,h,d,e] hw
lemma L1125{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1=0∧1≤v.c2∧1≤v.c8∧2≤v.s6+v.s5∧v.s6≤1∧v.s5≤1):w.c2+1=v.s6+v.s5∧w.c4=1∧w.c5+1=v.s7∧w.c6=1∧w.c7+1=v.s8∧w.c8=1∧w.c0+w.c1+w.c3+w.c9=0:=JZ 1 2 8 [l,u,d,u,d,u,l,e] hw
lemma L1126{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1=0∧1≤v.c2∧1≤v.c8∧1≤v.s6∧v.s6≤1∧2≤v.s5):w.c1+1=v.s5∧w.c2=v.s6∧w.c4=1∧w.c5+1=v.s7∧w.c6=1∧w.c7+1=v.s8∧w.c8=1∧w.c0+w.c3+w.c9=0:=JZ 1 2 8 [l,u,d,u,d,u,l,u,e] hw
lemma L1127{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9=0∧1≤v.c1∧1≤v.c8∧1≤v.s7∧1≤v.s6∧v.s6≤1∧2≤v.s5):w.c1+1=v.s5∧w.c2=v.s6∧w.c4=1∧w.c5+1=v.s7∧w.c6=2∧w.c7+2=v.s8∧w.c9=1∧w.c0+w.c3+w.c8=0:=JZ 1 1 8 [u,l,d,u,d,u,l,u,e] hw
lemma L1128{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c3+v.c6=0∧1≤v.c2∧1≤v.c8∧1≤v.s6+v.s5∧v.s6+v.s5≤1):w.c3=v.s6+v.s5∧w.c5+1=v.s7∧w.c6=1∧w.c7+1=v.s8∧w.c8=1∧w.c0+w.c1+w.c2+w.c4+w.c9=0:=JZ 1 2 8 [l,u,d,u,d,l,e] hw
lemma L1129{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c3+v.c6=0∧1≤v.c2∧1≤v.c8∧2≤v.s6+v.s5):w.c1+1=v.s6+v.s5∧w.c3=1∧w.c5+1=v.s7∧w.c6=1∧w.c7+1=v.s8∧w.c8=1∧w.c0+w.c2+w.c4+w.c9=0:=JZ 1 2 8 [l,u,d,u,d,l,u,h,e] hw
lemma L1130{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c8=0∧1≤v.c3∧v.s7≤1∧v.s6≤v.s7∧2≤v.s8+v.s5):w.c1+1=v.s8+v.s5∧w.c2=v.s6∧w.c4=v.s7∧w.c7=1∧w.c0+w.c3+w.c5+w.c6+w.c8+w.c9=0:=JZ 1 3 7 [l,l,u,h,l,u,l,u,e] hw
lemma L1131{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c8=0∧1≤v.c1∧1≤v.c7∧v.s7≤1∧2≤v.s6+v.s5∧v.s6≤v.s7∧v.s5≤1):w.c2+1=v.s6+v.s5∧w.c4=v.s7∧w.c5=1∧w.c7+1=v.s8∧w.c9=1∧w.c0+w.c1+w.c3+w.c6+w.c8=0:=JZ 1 1 7 [u,l,d,l,u,u,l,e] hw
abbrev R1132(v w:CVec):Prop:=v.c0+v.c9+v.c8=0∧1≤v.c1∧1≤v.c7∧v.s7≤1∧v.s7≤v.s6∧v.s6≤v.s7∧2≤v.s5∧w.c1+1=v.s5∧w.c2=v.s6∧w.c4=v.s7∧w.c5=1∧w.c7+1=v.s8∧w.c9=1∧w.c0+w.c3+w.c6+w.c8=0
lemma L1132{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c8=0∧1≤v.c1∧1≤v.c7∧v.s7≤1∧v.s7≤v.s6∧v.s6≤v.s7∧2≤v.s5):R1132 v w:=⟨_g.1,_g.2.1,_g.2.2.1,_g.2.2.2.1,_g.2.2.2.2.1,_g.2.2.2.2.2.1,_g.2.2.2.2.2.2,JZ 1 1 7 [u,l,d,l,u,u,l,u,e] hw⟩
lemma L1133{v w}(hw:NStep 1 v w)(_g:v.c0+v.c1+v.c8+v.c3+v.c6=0∧v.c9=1∧1≤v.c2∧2≤v.s8+v.s6+v.s5):w.c1+1=v.s8+v.s6+v.s5∧w.c3=1∧w.c5+1=v.s7∧w.c8=2∧w.c0+w.c2+w.c4+w.c6+w.c7+w.c9=0:=JZ 1 2 9 [l,u,h,l,d,l,u,h,e] hw
lemma L1134{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c2+v.c7=0∧1≤v.c1∧1≤v.c8∧1≤v.s7+v.s6∧v.s7+v.s6+v.s5≤1):w.c5=v.s6+v.s5∧w.c6=v.s7+1∧w.c7+2=v.s8∧w.c9=1∧w.c0+w.c1+w.c2+w.c3+w.c4+w.c8=0:=JZ 1 1 8 [u,l,d,d,e] hw
lemma L1135{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c2+v.c7=0∧1≤v.c1∧1≤v.c8∧1≤v.s7+v.s6∧v.s7+v.s6≤1∧2≤v.s7+v.s5):w.c1+1=v.s7+v.s5∧w.c2=v.s6∧w.c5+v.s7=1∧w.c6=v.s7+1∧w.c7+2=v.s8∧w.c9=1∧w.c0+w.c3+w.c4+w.c8=0:=JZ 1 1 8 [u,l,d,d,u,h,l,u,e] hw
lemma L1136{v w}(hw:NStep 1 v w)(_g:v.c0+v.c1+v.c2+v.c3+v.c4+v.c8=0∧v.c9=1∧1≤v.c5∧1≤v.s8+v.s7∧v.s8+v.s7≤1∧v.s7≤v.s6∧v.s6≤v.s7∧v.s8+v.s5≤1):w.c2+1=v.s8+v.s6+v.s5∧w.c4=v.s7∧w.c7+v.s8=1∧w.c8=v.s8+1∧w.c0+w.c1+w.c3+w.c5+w.c6+w.c9=0:=JZ 1 5 9 [l,d,u,h,l,u,l,e] hw
abbrev R1137(v w:CVec):Prop:=v.c0+v.c3+v.c6=0∧v.c9=1∧1≤v.c1∧1≤v.s7∧2≤v.s6+v.s5∧w.c1+1=v.s6+v.s5∧w.c3=1∧w.c5+1=v.s7∧w.c6=1∧w.c7+1=v.s8∧w.c8=1∧w.c9=1∧w.c0+w.c2+w.c4=0
lemma L1137{v w}(hw:NStep 1 v w)(_g:v.c0+v.c3+v.c6=0∧v.c9=1∧1≤v.c1∧1≤v.s7∧2≤v.s6+v.s5):R1137 v w:=⟨_g.1,_g.2.1,_g.2.2.1,_g.2.2.2.1,_g.2.2.2.2,JZ 1 1 9 [d,u,d,u,d,l,u,h,e] hw⟩
lemma L1138{v w}(hw:NStep 1 v w)(_g:v.c0+v.c4+v.c5=0∧v.c9=1∧1≤v.c1∧1≤v.s7∧2≤v.s6+v.s5):w.c3+1=v.s6+v.s5∧w.c4=1∧w.c5+1=v.s7∧w.c6=1∧w.c7+1=v.s8∧w.c8=1∧w.c9=1∧w.c0+w.c1+w.c2=0:=JZ 1 1 9 [d,u,d,u,d,u,e] hw
lemma L1139{v w}(hw:NStep 1 v w)(_g:v.c0+v.c2+v.c7+v.c4+v.c5=0∧v.c9=1∧1≤v.c1∧2≤v.s7+v.s6+v.s5):w.c3+1=v.s7+v.s6+v.s5∧w.c5+v.s7=1∧w.c6=v.s7∧w.c7+1=v.s8∧w.c8=1∧w.c9=1∧w.c0+w.c1+w.c2+w.c4=0:=JZ 1 1 9 [d,u,d,d,u,h,e] hw
lemma L1140{v w}(hw:NStep 1 v w)(_g:v.c0+v.c2+v.c7=0∧v.c9=1∧1≤v.c1∧1≤v.s7+v.s6∧2≤v.s7+v.s5):w.c1+1=v.s7+v.s5∧w.c2+v.s7=1∧w.c3+1=v.s7+v.s6∧w.c5+v.s7=1∧w.c6=v.s7∧w.c7+1=v.s8∧w.c8=1∧w.c9=1∧w.c0+w.c4=0:=JZ 1 1 9 [d,u,d,d,u,h,d,u,e] hw
lemma L1141{v w}(hw:NStep 1 v w)(_g:v.c0+v.c1+v.c2=0∧v.c9=1∧1≤v.c3∧1≤v.s8∧v.s8≤1∧1≤v.s5∧v.s5≤1):w.c2=v.s5∧w.c3+1=v.s6∧w.c5=v.s7∧w.c6=v.s8∧w.c8=2∧w.c0+w.c1+w.c4+w.c7+w.c9=0:=JZ 1 3 9 [l,u,l,u,u,l,d,e] hw
lemma L1142{v w}(hw:NStep 1 v w)(_g:v.c0+v.c1+v.c2=0∧v.c9=1∧1≤v.c3∧1≤v.s8∧v.s8≤1∧2≤v.s5):w.c1+1=v.s5∧w.c2=1∧w.c3+1=v.s6∧w.c5=v.s7∧w.c6=v.s8∧w.c8=2∧w.c0+w.c4+w.c7+w.c9=0:=JZ 1 3 9 [l,u,l,u,u,l,d,u,e] hw
lemma L1143{v w}(hw:NStep 1 v w)(_g:v.c0+v.c1+v.c2=0∧v.c9=1∧1≤v.c3∧1≤v.s8∧v.s8≤1∧2≤v.s6+v.s5∧v.s6≤1∧v.s5≤1):w.c2+1=v.s6+v.s5∧w.c5=v.s7∧w.c6=v.s8∧w.c8=2∧w.c0+w.c1+w.c3+w.c4+w.c7+w.c9=0:=JZ 1 3 9 [l,u,l,u,u,l,l,e] hw
lemma L1144{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c7+v.c8=0∧1≤v.c2∧1≤v.c6∧v.s7+1≤v.s6∧v.s7≤v.s5∧v.s8+v.s5≤1):w.c2=v.s8+v.s7+v.s5∧w.c3+v.s7+1=v.s6∧w.c4=v.s7∧w.c8=1∧w.c0+w.c1+w.c5+w.c6+w.c7+w.c9=0:=JZ 1 2 6 [l,u,h,l,l,u,d,e] hw
lemma L1145{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c7+v.c8=0∧1≤v.c6∧v.s7≤1∧v.s6≤v.s7∧2≤v.s8+v.s6+v.s5∧v.s8+v.s5≤1):w.c2+1=v.s8+v.s6+v.s5∧w.c3+v.s6=v.s7+1∧w.c4+1=v.s6∧w.c8=1∧w.c0+w.c1+w.c5+w.c6+w.c7+w.c9=0:=JZ 1 2 6 [l,u,h,l,l,d,u,e] hw
lemma L1146{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1=0∧1≤v.c2∧v.s8≤1∧2≤v.s8+v.s6+v.s5∧v.s6+1≤v.s8∧v.s6+v.s5≤1):w.c3+1=v.s8+v.s5∧w.c4=v.s6∧w.c5+v.s8=v.s7∧w.c6=v.s8∧w.c8=1∧w.c0+w.c1+w.c2+w.c7+w.c9=0:=JZ 1 2 8 [l,u,l,u,d,d,e] hw
lemma L1147{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1=0∧1≤v.c2∧1≤v.c8∧v.s8≤1∧v.s7≤v.s6∧v.s6+v.s5≤1):w.c4+1=v.s7+v.s6+v.s5∧w.c6=v.s8∧w.c8=1∧w.c0+w.c1+w.c2+w.c3+w.c5+w.c7+w.c9=0:=JZ 1 2 8 [l,u,l,u,l,e] hw
lemma L1148{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c7=0∧1≤v.c4∧1≤v.c8∧v.s8≤1∧2≤v.s7+v.s6+v.s5∧v.s7+v.s5≤1):w.c3+1=v.s7+v.s6+v.s5∧w.c5=v.s8∧w.c7=1∧w.c0+w.c1+w.c2+w.c4+w.c6+w.c8+w.c9=0:=JZ 1 4 8 [l,l,u,l,u,h,e] hw
lemma L1149{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c7+v.c8=0∧1≤v.c1∧1≤v.c6∧1≤v.s7∧v.s7+1≤v.s6∧v.s7≤v.s5∧v.s5≤1):w.c2=v.s7+v.s5∧w.c3+v.s7+1=v.s6∧w.c4=v.s7∧w.c6=1∧w.c7+1=v.s8∧w.c9=1∧w.c0+w.c1+w.c5+w.c8=0:=JZ 1 1 6 [u,l,d,u,l,u,d,e] hw
lemma L1150{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c7+v.c8=0∧1≤v.c1∧1≤v.c6∧v.s7≤1∧v.s6≤v.s7∧2≤v.s6+v.s5∧v.s5≤1):w.c2+1=v.s6+v.s5∧w.c3+v.s6=v.s7+1∧w.c4+1=v.s6∧w.c6=1∧w.c7+1=v.s8∧w.c9=1∧w.c0+w.c1+w.c5+w.c8=0:=JZ 1 1 6 [u,l,d,u,l,d,u,e] hw
lemma L1151{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1=0∧1≤v.c2∧1≤v.c8∧v.s7≤1∧v.s6+1≤v.s7∧2≤v.s6+v.s5):w.c1+1=v.s6+v.s5∧w.c3+v.s6=v.s7∧w.c4=v.s6∧w.c6=1∧w.c7+1=v.s8∧w.c8=1∧w.c0+w.c2+w.c5+w.c9=0:=JZ 1 2 8 [l,u,d,u,l,d,u,h,e] hw
lemma L1152{v w}(hw:NStep 1 v w)(_g:v.c0+v.c1+v.c8=0∧v.c9=1∧1≤v.c2∧2≤v.s8+v.s6+v.s5∧v.s8+v.s5≤0):w.c3+1=v.s8+v.s6+v.s5∧w.c4=1∧w.c5+1=v.s7∧w.c8=2∧w.c0+w.c1+w.c2+w.c6+w.c7+w.c9=0:=JZ 1 2 9 [l,u,h,l,d,u,e] hw
lemma L1153{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c7=0∧1≤v.c3∧2≤v.s8∧v.s8≤2∧2≤v.s7+v.s6+v.s5∧v.s6≤1∧v.s7+v.s5≤1):w.c2+1=v.s7+v.s6+v.s5∧w.c6=v.s8∧w.c8=1∧w.c0+w.c1+w.c3+w.c4+w.c5+w.c7+w.c9=0:=JZ 1 3 8 [l,u,l,u,h,l,l,e] hw
lemma L1154{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c7=0∧1≤v.c3∧2≤v.s8∧v.s8≤2∧v.s6≤1∧2≤v.s7+v.s5):w.c1+1=v.s7+v.s5∧w.c2=v.s6∧w.c6=v.s8∧w.c8=1∧w.c0+w.c3+w.c4+w.c5+w.c7+w.c9=0:=JZ 1 3 8 [l,u,l,u,h,l,l,u,e] hw
lemma L1155{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1=0∧1≤v.c2∧1≤v.c8∧v.s8≤1∧2≤v.s6+v.s5∧v.s7+v.s5≤1):w.c3+1=v.s6+v.s5∧w.c4=v.s7∧w.c6=v.s8∧w.c8=1∧w.c0+w.c1+w.c2+w.c5+w.c7+w.c9=0:=JZ 1 2 8 [l,u,l,u,l,u,e] hw
lemma L1156{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c7+v.c8=0∧1≤v.c3∧1≤v.c6∧v.s6≤2∧v.s5+2≤v.s6):w.c2+1=v.s8+v.s7+v.s6+v.s5∧w.c7=1∧w.c0+w.c1+w.c3+w.c4+w.c5+w.c6+w.c8+w.c9=0:=JZ 1 3 6 [l,l,u,h,h,l,l,e] hw
lemma L1157{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c8=0∧1≤v.c2∧1≤v.c7∧v.s6+2≤v.s7∧v.s8+v.s7+v.s5≤2):w.c4+1=v.s8+v.s7+v.s6+v.s5∧w.c8=1∧w.c0+w.c1+w.c2+w.c3+w.c5+w.c6+w.c7+w.c9=0:=JZ 1 2 7 [l,u,h,l,l,e] hw
lemma L1158{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c7=0∧1≤v.c4∧1≤v.c8∧v.s8≤1∧v.s7+v.s6+v.s5≤1):w.c5+1=v.s8+v.s7+v.s6+v.s5∧w.c7=1∧w.c0+w.c1+w.c2+w.c3+w.c4+w.c6+w.c8+w.c9=0:=JZ 1 4 8 [l,l,u,l,e] hw
lemma L1159{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c8+v.c6=0∧1≤v.c5∧1≤v.c7∧v.s7≤1∧v.s8+v.s6+v.s5≤1):w.c3+1=v.s8+v.s7+v.s6+v.s5∧w.c6=1∧w.c0+w.c1+w.c2+w.c4+w.c5+w.c7+w.c8+w.c9=0:=JZ 1 5 7 [l,l,l,u,h,l,e] hw
lemma L1160{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c7+v.c8+v.c2=0∧1≤v.c1∧1≤v.c6∧v.s6≤2∧v.s5+2≤v.s6):w.c2+1=v.s7+v.s6+v.s5∧w.c5=1∧w.c7+1=v.s8∧w.c9=1∧w.c0+w.c1+w.c3+w.c4+w.c6+w.c8=0:=JZ 1 1 6 [u,l,d,l,u,h,l,e] hw
lemma L1161{v w}(hw:NStep 1 v w)(_g:v.c0+v.c1+v.c8+v.c3+v.c6=0∧v.c9=1∧1≤v.c2∧1≤v.s8+v.s6+v.s5∧v.s8+v.s6+v.s5≤1):w.c3=v.s8+v.s6+v.s5∧w.c5+1=v.s7∧w.c8=2∧w.c0+w.c1+w.c2+w.c4+w.c6+w.c7+w.c9=0:=JZ 1 2 9 [l,u,h,l,d,l,e] hw
lemma L1162{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2=0∧1≤v.c3∧2≤v.s8∧v.s8≤2∧v.s7+v.s6+v.s5≤1):w.c6+1=v.s8+v.s7+v.s6+v.s5∧w.c8=1∧w.c0+w.c1+w.c2+w.c3+w.c4+w.c5+w.c7+w.c9=0:=JZ 1 3 8 [l,u,l,e] hw
lemma L1163{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c5+v.c7=0∧1≤v.c8∧v.s8≤1∧2≤v.s7+v.s6+v.s5):w.c3+1=v.s7+v.s6+v.s5∧w.c5=v.s8∧w.c7=1∧w.c0+w.c1+w.c2+w.c4+w.c6+w.c8+w.c9=0:=JZ 1 6 8 [l,l,u,l,u,h,e] hw
lemma L1164{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c7+v.c8+v.c4+v.c5=0∧1≤v.c2∧1≤v.c6∧2≤v.s6):w.c2=v.s8+v.s5+1∧w.c3+2=v.s6∧w.c4=1∧w.c5+1=v.s7∧w.c8=1∧w.c0+w.c1+w.c6+w.c7+w.c9=0:=JZ 1 2 6 [l,u,h,l,d,u,d,e] hw
lemma L1165{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c7+v.c8=0∧1≤v.c2∧1≤v.c6∧v.s8+v.s6+v.s5≤1):w.c3=v.s8+v.s5+1∧w.c4+1=v.s6∧w.c5+1=v.s7∧w.c8=1∧w.c0+w.c1+w.c2+w.c6+w.c7+w.c9=0:=JZ 1 2 6 [l,u,h,l,d,d,e] hw
lemma L1166{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c7+v.c8+v.c4+v.c5=0∧1≤v.c1∧1≤v.c6∧1≤v.s7∧2≤v.s6):w.c2=v.s5+1∧w.c3+2=v.s6∧w.c4=1∧w.c5+1=v.s7∧w.c6=1∧w.c7+1=v.s8∧w.c9=1∧w.c0+w.c1+w.c8=0:=JZ 1 1 6 [u,l,d,u,d,u,d,e] hw
lemma L1167{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c7+v.c8=0∧1≤v.c1∧1≤v.c6∧1≤v.s7∧v.s6+v.s5≤1):w.c3=v.s5+1∧w.c4+1=v.s6∧w.c5+1=v.s7∧w.c6=1∧w.c7+1=v.s8∧w.c9=1∧w.c0+w.c1+w.c2+w.c8=0:=JZ 1 1 6 [u,l,d,u,d,d,e] hw
abbrev R1168(v w:CVec):Prop:=v.c0+v.c1+v.c2+v.c3+v.c4=0∧v.c9=1∧1≤v.c5∧1≤v.s8∧1≤v.s7∧1≤v.s6∧v.s5≤1∧w.c2=v.s5∧w.c3+1=v.s6∧w.c4=1∧w.c5+1=v.s7∧w.c6=1∧w.c7+1=v.s8∧w.c8=2∧w.c0+w.c1+w.c9=0
lemma L1168{v w}(hw:NStep 1 v w)(_g:v.c0+v.c1+v.c2+v.c3+v.c4=0∧v.c9=1∧1≤v.c5∧1≤v.s8∧1≤v.s7∧1≤v.s6∧v.s5≤1):R1168 v w:=⟨_g.1,_g.2.1,_g.2.2.1,_g.2.2.2.1,_g.2.2.2.2.1,_g.2.2.2.2.2.1,_g.2.2.2.2.2.2,JZ 1 5 9 [l,u,d,u,d,u,d,e] hw⟩
abbrev R1169(v w:CVec):Prop:=v.c0+v.c1+v.c2+v.c3+v.c4=0∧v.c9=1∧1≤v.s8∧1≤v.s7∧1≤v.s6∧2≤v.s5∧w.c1+1=v.s5∧w.c2=1∧w.c3+1=v.s6∧w.c4=1∧w.c5+1=v.s7∧w.c6=1∧w.c7+1=v.s8∧w.c8=2∧w.c0+w.c9=0
lemma L1169{v w}(hw:NStep 1 v w)(_g:v.c0+v.c1+v.c2+v.c3+v.c4=0∧v.c9=1∧1≤v.s8∧1≤v.s7∧1≤v.s6∧2≤v.s5):R1169 v w:=⟨_g.1,_g.2.1,_g.2.2.1,_g.2.2.2.1,_g.2.2.2.2.1,_g.2.2.2.2.2,JZ 1 5 9 [l,u,d,u,d,u,d,u,e] hw⟩
abbrev R1170(v w:CVec):Prop:=v.c0+v.c1+v.c2+v.c3+v.c4+v.c6=0∧v.c9=1∧1≤v.c5∧1≤v.s8∧1≤v.s7∧v.s6+v.s5≤1∧w.c3=v.s5∧w.c4=v.s6∧w.c5+1=v.s7∧w.c6=1∧w.c7+1=v.s8∧w.c8=2∧w.c0+w.c1+w.c2+w.c9=0
lemma L1170{v w}(hw:NStep 1 v w)(_g:v.c0+v.c1+v.c2+v.c3+v.c4+v.c6=0∧v.c9=1∧1≤v.c5∧1≤v.s8∧1≤v.s7∧v.s6+v.s5≤1):R1170 v w:=⟨_g.1,_g.2.1,_g.2.2.1,_g.2.2.2.1,_g.2.2.2.2.1,_g.2.2.2.2.2,JZ 1 5 9 [l,u,d,u,d,d,e] hw⟩
abbrev R1171(v w:CVec):Prop:=v.c0+v.c1+v.c2+v.c3+v.c4+v.c6=0∧v.c9=1∧1≤v.s8∧1≤v.s7∧2≤v.s6+v.s5∧w.c1+1=v.s6+v.s5∧w.c3+v.s6=1∧w.c4=v.s6∧w.c5+1=v.s7∧w.c6=1∧w.c7+1=v.s8∧w.c8=2∧w.c0+w.c2+w.c9=0
lemma L1171{v w}(hw:NStep 1 v w)(_g:v.c0+v.c1+v.c2+v.c3+v.c4+v.c6=0∧v.c9=1∧1≤v.s8∧1≤v.s7∧2≤v.s6+v.s5):R1171 v w:=⟨_g.1,_g.2.1,_g.2.2.1,_g.2.2.2.1,_g.2.2.2.2,JZ 1 5 9 [l,u,d,u,d,d,u,h,e] hw⟩
abbrev R1172(v w:CVec):Prop:=v.c0+v.c1+v.c2+v.c3+v.c4+v.c7=0∧v.c9=1∧1≤v.c5∧1≤v.s8∧1≤v.s7+v.s6∧v.s7+v.s5≤1∧w.c2=v.s5∧w.c3+1=v.s7+v.s6∧w.c5+v.s7=1∧w.c6=v.s7∧w.c7+1=v.s8∧w.c8=2∧w.c0+w.c1+w.c4+w.c9=0
lemma L1172{v w}(hw:NStep 1 v w)(_g:v.c0+v.c1+v.c2+v.c3+v.c4+v.c7=0∧v.c9=1∧1≤v.c5∧1≤v.s8∧1≤v.s7+v.s6∧v.s7+v.s5≤1):R1172 v w:=⟨_g.1,_g.2.1,_g.2.2.1,_g.2.2.2.1,_g.2.2.2.2.1,_g.2.2.2.2.2,JZ 1 5 9 [l,u,d,d,u,h,d,e] hw⟩
abbrev R1173(v w:CVec):Prop:=v.c0+v.c1+v.c2+v.c3+v.c4+v.c7=0∧v.c9=1∧1≤v.s8∧1≤v.s7+v.s6∧2≤v.s7+v.s5∧w.c1+1=v.s7+v.s5∧w.c2+v.s7=1∧w.c3+1=v.s7+v.s6∧w.c5+v.s7=1∧w.c6=v.s7∧w.c7+1=v.s8∧w.c8=2∧w.c0+w.c4+w.c9=0
lemma L1173{v w}(hw:NStep 1 v w)(_g:v.c0+v.c1+v.c2+v.c3+v.c4+v.c7=0∧v.c9=1∧1≤v.s8∧1≤v.s7+v.s6∧2≤v.s7+v.s5):R1173 v w:=⟨_g.1,_g.2.1,_g.2.2.1,_g.2.2.2.1,_g.2.2.2.2,JZ 1 5 9 [l,u,d,d,u,h,d,u,e] hw⟩
lemma L1174{v w}(hw:NStep 1 v w)(_g:v.c0+v.c1+v.c2+v.c3+v.c4+v.c7=0∧v.c9=1∧1≤v.c5∧1≤v.s8∧v.s7+v.s6+v.s5≤1):w.c4=v.s5∧w.c5=v.s6∧w.c6=v.s7∧w.c7+1=v.s8∧w.c8=2∧w.c0+w.c1+w.c2+w.c3+w.c9=0:=JZ 1 5 9 [l,u,d,d,d,e] hw
abbrev R1175(v w:CVec):Prop:=v.c0+v.c1+v.c2+v.c3+v.c4+v.c7=0∧v.c9=1∧1≤v.s8∧v.s7+v.s6≤0∧2≤v.s7+v.s6+v.s5∧w.c1+1=v.s7+v.s6+v.s5∧w.c4+v.s7+v.s6=1∧w.c5=v.s6∧w.c6=v.s7∧w.c7+1=v.s8∧w.c8=2∧w.c0+w.c2+w.c3+w.c9=0
lemma L1175{v w}(hw:NStep 1 v w)(_g:v.c0+v.c1+v.c2+v.c3+v.c4+v.c7=0∧v.c9=1∧1≤v.s8∧v.s7+v.s6≤0∧2≤v.s7+v.s6+v.s5):R1175 v w:=⟨_g.1,_g.2.1,_g.2.2.1,_g.2.2.2.1,_g.2.2.2.2,JZ 1 5 9 [l,u,d,d,d,u,h,h,e] hw⟩
abbrev R1176(v w:CVec):Prop:=v.c0+v.c1+v.c2+v.c3+v.c4+v.c8=0∧v.c9=1∧1≤v.c5∧1≤v.s8+v.s7∧1≤v.s8+v.s6∧v.s8+v.s5≤1∧w.c2=v.s5∧w.c3+1=v.s8+v.s6∧w.c4+v.s8=1∧w.c5+1=v.s8+v.s7∧w.c7+v.s8=1∧w.c8=v.s8+1∧w.c0+w.c1+w.c6+w.c9=0
lemma L1176{v w}(hw:NStep 1 v w)(_g:v.c0+v.c1+v.c2+v.c3+v.c4+v.c8=0∧v.c9=1∧1≤v.c5∧1≤v.s8+v.s7∧1≤v.s8+v.s6∧v.s8+v.s5≤1):R1176 v w:=⟨_g.1,_g.2.1,_g.2.2.1,_g.2.2.2.1,_g.2.2.2.2.1,_g.2.2.2.2.2,JZ 1 5 9 [l,d,u,h,d,u,d,e] hw⟩
abbrev R1177(v w:CVec):Prop:=v.c0+v.c1+v.c2+v.c3+v.c4+v.c8=0∧v.c9=1∧1≤v.s8+v.s7∧1≤v.s8+v.s6∧2≤v.s8+v.s5∧w.c1+1=v.s8+v.s5∧w.c2+v.s8=1∧w.c3+1=v.s8+v.s6∧w.c4+v.s8=1∧w.c5+1=v.s8+v.s7∧w.c7+v.s8=1∧w.c8=v.s8+1∧w.c0+w.c6+w.c9=0
lemma L1177{v w}(hw:NStep 1 v w)(_g:v.c0+v.c1+v.c2+v.c3+v.c4+v.c8=0∧v.c9=1∧1≤v.s8+v.s7∧1≤v.s8+v.s6∧2≤v.s8+v.s5):R1177 v w:=⟨_g.1,_g.2.1,_g.2.2.1,_g.2.2.2.1,_g.2.2.2.2,JZ 1 5 9 [l,d,u,h,d,u,d,u,e] hw⟩
abbrev R1178(v w:CVec):Prop:=v.c0+v.c1+v.c2+v.c3+v.c4+v.c8=0∧v.c9=1∧1≤v.c5∧1≤v.s8+v.s7∧v.s8+v.s6+v.s5≤1∧w.c3=v.s5∧w.c4=v.s6∧w.c5+1=v.s8+v.s7∧w.c7+v.s8=1∧w.c8=v.s8+1∧w.c0+w.c1+w.c2+w.c6+w.c9=0
lemma L1178{v w}(hw:NStep 1 v w)(_g:v.c0+v.c1+v.c2+v.c3+v.c4+v.c8=0∧v.c9=1∧1≤v.c5∧1≤v.s8+v.s7∧v.s8+v.s6+v.s5≤1):R1178 v w:=⟨_g.1,_g.2.1,_g.2.2.1,_g.2.2.2.1,_g.2.2.2.2,JZ 1 5 9 [l,d,u,h,d,d,e] hw⟩
abbrev R1179(v w:CVec):Prop:=v.c0+v.c1+v.c2+v.c3+v.c4+v.c8=0∧v.c9=1∧1≤v.s8+v.s7∧v.s8+v.s6≤0∧2≤v.s8+v.s6+v.s5∧w.c1+1=v.s8+v.s6+v.s5∧w.c3+v.s8+v.s6=1∧w.c4=v.s6∧w.c5+1=v.s8+v.s7∧w.c7+v.s8=1∧w.c8=v.s8+1∧w.c0+w.c2+w.c6+w.c9=0
lemma L1179{v w}(hw:NStep 1 v w)(_g:v.c0+v.c1+v.c2+v.c3+v.c4+v.c8=0∧v.c9=1∧1≤v.s8+v.s7∧v.s8+v.s6≤0∧2≤v.s8+v.s6+v.s5):R1179 v w:=⟨_g.1,_g.2.1,_g.2.2.1,_g.2.2.2.1,_g.2.2.2.2,JZ 1 5 9 [l,d,u,h,d,d,u,h,e] hw⟩
lemma L1180{v w}(hw:NStep 1 v w)(_g:v.c0+v.c1+v.c2+v.c3+v.c4+v.c8=0∧v.c9=1∧1≤v.c5∧1≤v.s8+v.s7+v.s6∧v.s8+v.s7+v.s5≤1):w.c2=v.s5∧w.c3+1=v.s8+v.s7+v.s6∧w.c6+v.s8+v.s7=1∧w.c7=v.s7∧w.c8=v.s8+1∧w.c0+w.c1+w.c4+w.c5+w.c9=0:=JZ 1 5 9 [l,d,d,u,h,h,d,e] hw
abbrev R1181(v w:CVec):Prop:=v.c0+v.c1+v.c2+v.c3+v.c4+v.c8=0∧v.c9=1∧v.s8+v.s7≤0∧1≤v.s8+v.s7+v.s6∧2≤v.s8+v.s7+v.s5∧w.c1+1=v.s8+v.s7+v.s5∧w.c2+v.s8+v.s7=1∧w.c3+1=v.s8+v.s7+v.s6∧w.c6+v.s8+v.s7=1∧w.c7=v.s7∧w.c8=v.s8+1∧w.c0+w.c4+w.c5+w.c9=0
lemma L1181{v w}(hw:NStep 1 v w)(_g:v.c0+v.c1+v.c2+v.c3+v.c4+v.c8=0∧v.c9=1∧v.s8+v.s7≤0∧1≤v.s8+v.s7+v.s6∧2≤v.s8+v.s7+v.s5):R1181 v w:=⟨_g.1,_g.2.1,_g.2.2.1,_g.2.2.2.1,_g.2.2.2.2,JZ 1 5 9 [l,d,d,u,h,h,d,u,e] hw⟩
lemma L1182{v w}(hw:NStep 1 v w)(_g:v.c0+v.c1+v.c2+v.c3+v.c4+v.c8=0∧v.c9=1∧1≤v.c5∧v.s8+v.s7+v.s6+v.s5≤1):w.c5=v.s5∧w.c6=v.s6∧w.c7=v.s7∧w.c8=v.s8+1∧w.c0+w.c1+w.c2+w.c3+w.c4+w.c9=0:=JZ 1 5 9 [l,d,d,d,e] hw
lemma L1183{v w}(hw:NStep 1 v w)(_g:v.c0+v.c1+v.c2+v.c3+v.c4+v.c8=0∧v.c9=1∧v.s8+v.s7+v.s6≤0∧2≤v.s8+v.s7+v.s6+v.s5):w.c1+1=v.s8+v.s7+v.s6+v.s5∧w.c5+v.s8+v.s7+v.s6=1∧w.c6=v.s6∧w.c7=v.s7∧w.c8=v.s8+1∧w.c0+w.c2+w.c3+w.c4+w.c9=0:=JZ 1 5 9 [l,d,d,d,u,h,h,h,e] hw
lemma L1184{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c4+v.c5=0∧1≤v.c3∧2≤v.s8∧v.s8≤2∧2≤v.s6+v.s5):w.c3+1=v.s6+v.s5∧w.c5=v.s7∧w.c6=v.s8∧w.c8=1∧w.c0+w.c1+w.c2+w.c4+w.c7+w.c9=0:=JZ 1 3 8 [l,u,l,u,u,l,e] hw
lemma L1185{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2=0∧1≤v.c3∧2≤v.s8∧v.s8≤2∧1≤v.s5∧v.s5≤1):w.c2=v.s5∧w.c3+1=v.s6∧w.c5=v.s7∧w.c6=v.s8∧w.c8=1∧w.c0+w.c1+w.c4+w.c7+w.c9=0:=JZ 1 3 8 [l,u,l,u,u,l,d,e] hw
abbrev R1186(v w:CVec):Prop:=v.c0+v.c9+v.c1+v.c2=0∧1≤v.c3∧2≤v.s8∧v.s8≤2∧2≤v.s5∧w.c1+1=v.s5∧w.c2=1∧w.c3+1=v.s6∧w.c5=v.s7∧w.c6=v.s8∧w.c8=1∧w.c0+w.c4+w.c7+w.c9=0
lemma L1186{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2=0∧1≤v.c3∧2≤v.s8∧v.s8≤2∧2≤v.s5):R1186 v w:=⟨_g.1,_g.2.1,_g.2.2.1,_g.2.2.2.1,_g.2.2.2.2,JZ 1 3 8 [l,u,l,u,u,l,d,u,e] hw⟩
lemma L1187{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c7=0∧1≤v.c3∧1≤v.c8∧v.s8≤1∧2≤v.s7+v.s6+v.s5∧v.s7+v.s5≤0):w.c3+1=v.s7+v.s6+v.s5∧w.c6=v.s8∧w.c7=1∧w.c0+w.c1+w.c2+w.c4+w.c5+w.c8+w.c9=0:=JZ 1 3 8 [l,l,u,u,h,l,e] hw
lemma L1188{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c3+v.c6=0∧1≤v.c2∧1≤v.c8∧1≤v.s6+v.s5∧v.s6+v.s5≤1):w.c3=v.s5∧w.c4=v.s6∧w.c5+1=v.s7∧w.c6=1∧w.c7+1=v.s8∧w.c8=1∧w.c0+w.c1+w.c2+w.c9=0:=JZ 1 2 8 [l,u,d,u,d,d,e] hw
abbrev R1189(v w:CVec):Prop:=v.c0+v.c9+v.c3+v.c6=0∧1≤v.c1∧1≤v.c8∧1≤v.s7∧1≤v.s6+v.s5∧v.s6+v.s5≤1∧w.c3=v.s5∧w.c4=v.s6∧w.c5+1=v.s7∧w.c6=2∧w.c7+2=v.s8∧w.c9=1∧w.c0+w.c1+w.c2+w.c8=0
lemma L1189{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c3+v.c6=0∧1≤v.c1∧1≤v.c8∧1≤v.s7∧1≤v.s6+v.s5∧v.s6+v.s5≤1):R1189 v w:=⟨_g.1,_g.2.1,_g.2.2.1,_g.2.2.2.1,_g.2.2.2.2.1,_g.2.2.2.2.2,JZ 1 1 8 [u,l,d,u,d,d,e] hw⟩
lemma L1190{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3=0∧1≤v.c4∧2≤v.s8∧v.s8≤2∧v.s8≤v.s7+1∧v.s6+v.s5≤1):w.c4+2=v.s8+v.s6+v.s5∧w.c5+v.s8=v.s7+1∧w.c6=v.s8∧w.c8=1∧w.c0+w.c1+w.c2+w.c3+w.c7+w.c9=0:=JZ 1 4 8 [l,u,l,u,d,e] hw
lemma L1191{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3=0∧1≤v.c4∧2≤v.s8∧v.s8≤2∧v.s7+v.s6+v.s5≤1):w.c5+2=v.s8+v.s6+v.s5∧w.c6=v.s7+1∧w.c8=1∧w.c0+w.c1+w.c2+w.c3+w.c4+w.c7+w.c9=0:=JZ 1 4 8 [l,u,l,d,e] hw
abbrev R1192(v w:CVec):Prop:=v.c0+v.c9+v.c3+v.c6=0∧1≤v.c1∧1≤v.c8∧1≤v.s7∧1≤v.s6+v.s5∧v.s6+v.s5≤1∧w.c3=v.s6+v.s5∧w.c5+1=v.s7∧w.c6=2∧w.c7+2=v.s8∧w.c9=1∧w.c0+w.c1+w.c2+w.c4+w.c8=0
lemma L1192{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c3+v.c6=0∧1≤v.c1∧1≤v.c8∧1≤v.s7∧1≤v.s6+v.s5∧v.s6+v.s5≤1):R1192 v w:=⟨_g.1,_g.2.1,_g.2.2.1,_g.2.2.2.1,_g.2.2.2.2.1,_g.2.2.2.2.2,JZ 1 1 8 [u,l,d,u,d,l,e] hw⟩
lemma L1193{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c2+v.c7+v.c3+v.c6=0∧1≤v.c1∧1≤v.c8∧1≤v.s6+v.s5∧v.s7+v.s6+v.s5≤1):w.c4=v.s6+v.s5∧w.c6=v.s7+1∧w.c7+2=v.s8∧w.c9=1∧w.c0+w.c1+w.c2+w.c3+w.c5+w.c8=0:=JZ 1 1 8 [u,l,d,d,l,e] hw
lemma L1194{v w}(hw:NStep 1 v w)(_g:v.c0+v.c1+v.c2+v.c3+v.c8=0∧v.c9=1∧1≤v.c4∧1≤v.s8+v.s7∧2≤v.s8+v.s6+v.s5∧v.s8+v.s5≤1):w.c3+1=v.s8+v.s6+v.s5∧w.c4+v.s8=1∧w.c5+1=v.s8+v.s7∧w.c7+v.s8=1∧w.c8=v.s8+1∧w.c0+w.c1+w.c2+w.c6+w.c9=0:=JZ 1 4 9 [l,d,u,h,d,u,e] hw
lemma L1195{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2=0∧1≤v.c3∧1≤v.c8∧v.s8≤1∧2≤v.s6+v.s5∧v.s6≤1∧v.s5≤1):w.c2+1=v.s6+v.s5∧w.c5=v.s7∧w.c6=v.s8∧w.c7=1∧w.c0+w.c1+w.c3+w.c4+w.c8+w.c9=0:=JZ 1 3 8 [l,l,u,u,u,l,l,e] hw
lemma L1196{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2=0∧1≤v.c3∧1≤v.c8∧v.s8≤1∧v.s6≤1∧2≤v.s5):w.c1+1=v.s5∧w.c2=v.s6∧w.c5=v.s7∧w.c6=v.s8∧w.c7=1∧w.c0+w.c3+w.c4+w.c8+w.c9=0:=JZ 1 3 8 [l,l,u,u,u,l,l,u,e] hw
lemma L1197{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1=0∧1≤v.c2∧v.s8≤1∧v.s6+1≤v.s8∧2≤v.s6+v.s5):w.c1+1=v.s6+v.s5∧w.c3+v.s6=v.s8∧w.c4=v.s6∧w.c5+v.s8=v.s7∧w.c6=v.s8∧w.c8=1∧w.c0+w.c2+w.c7+w.c9=0:=JZ 1 2 8 [l,u,l,u,d,d,u,h,e] hw
lemma L1198{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c7=0∧1≤v.c3∧1≤v.c8∧v.s8≤1∧v.s6≤1∧2≤v.s7+v.s5):w.c1+1=v.s7+v.s5∧w.c2=v.s6∧w.c6=v.s8∧w.c7=1∧w.c0+w.c3+w.c4+w.c5+w.c8+w.c9=0:=JZ 1 3 8 [l,l,u,u,h,l,l,u,e] hw
abbrev R1199(v w:CVec):Prop:=v.c0+v.c9+v.c3+v.c6=0∧1≤v.c1∧1≤v.c8∧1≤v.s7∧2≤v.s6+v.s5∧w.c1+1=v.s6+v.s5∧w.c3+v.s6=1∧w.c4=v.s6∧w.c5+1=v.s7∧w.c6=2∧w.c7+2=v.s8∧w.c9=1∧w.c0+w.c2+w.c8=0
lemma L1199{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c3+v.c6=0∧1≤v.c1∧1≤v.c8∧1≤v.s7∧2≤v.s6+v.s5):R1199 v w:=⟨_g.1,_g.2.1,_g.2.2.1,_g.2.2.2.1,_g.2.2.2.2,JZ 1 1 8 [u,l,d,u,d,d,u,h,e] hw⟩
lemma L1200{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2=0∧1≤v.c3∧1≤v.c8∧v.s8≤1∧2≤v.s7+v.s6+v.s5∧v.s6+v.s5≤1):w.c5+1=v.s7+v.s6+v.s5∧w.c6=v.s8∧w.c7=1∧w.c0+w.c1+w.c2+w.c3+w.c4+w.c8+w.c9=0:=JZ 1 3 8 [l,l,u,u,e] hw
lemma L1201{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c8=0∧1≤v.c5∧1≤v.c7∧v.s7≤1∧v.s7≤v.s6∧v.s6≤v.s7∧v.s8+v.s5≤1):w.c2+1=v.s8+v.s6+v.s5∧w.c4=v.s7∧w.c6=1∧w.c0+w.c1+w.c3+w.c5+w.c7+w.c8+w.c9=0:=JZ 1 5 7 [l,l,l,u,h,u,l,e] hw
lemma L1202{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c7+v.c8=0∧1≤v.c2∧1≤v.c6∧v.s7≤1∧v.s6≤1∧2≤v.s8+v.s6+v.s5∧v.s8+v.s5≤1):w.c2+1=v.s8+v.s6+v.s5∧w.c3=v.s7∧w.c8=1∧w.c0+w.c1+w.c4+w.c5+w.c6+w.c7+w.c9=0:=JZ 1 2 6 [l,u,h,l,l,l,u,e] hw
lemma L1203{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9=0∧1≤v.c1∧1≤v.c8∧1≤v.s7∧v.s7≤v.s6∧v.s6+v.s5≤1):w.c4+1=v.s7+v.s6+v.s5∧w.c6=2∧w.c7+2=v.s8∧w.c9=1∧w.c0+w.c1+w.c2+w.c3+w.c5+w.c8=0:=JZ 1 1 8 [u,l,d,u,l,e] hw
lemma L1204{v w}(hw:NStep 1 v w)(_g:v.c0+v.c1+v.c2+v.c3+v.c8=0∧v.c9=1∧1≤v.c4∧2≤v.s8+v.s7+v.s6+v.s5∧v.s8+v.s7+v.s5≤1):w.c3+1=v.s8+v.s7+v.s6+v.s5∧w.c6+v.s8+v.s7=1∧w.c7=v.s7∧w.c8=v.s8+1∧w.c0+w.c1+w.c2+w.c4+w.c5+w.c9=0:=JZ 1 4 9 [l,d,d,u,h,h,e] hw
lemma L1205{v w}(hw:NStep 1 v w)(_g:v.c0+v.c9+v.c1+v.c2+v.c3+v.c4+v.c7+v.c6=0∧1≤v.c5∧1≤v.c8∧v.s8≤1∧v.s7+v.s6+v.s5≤1):w.c4+1=v.s8+v.s7+v.s6+v.s5∧w.c7=1∧w.c0+w.c1+w.c2+w.c3+w.c5+w.c6+w.c8+w.c9=0:=JZ 1 5 8 [l,l,u,l,l,e] hw
set_option maxHeartbeats 0 in
lemma x124{a b c g k} (_c:CycB a b c g k) (_s:BSB0 a) (hne:b≠a) (_0:R983 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_ivg,_⟩:=_c;have ⟨E,F,_⟩:=_s;have ⟨_,_,_,_,_,_,H,_,I,_,K,_,M,N⟩:=_0
 by_cases O:b.s5≤1
 · have ⟨Q,S,T,_,U,V,W⟩:=L1011 h2 ⟨by linarith only [N],by linarith only [F,H],by linarith only [M,N],by linarith only [K,M,N],by linarith only [I,M],O⟩
   by_cases X:c.s5≤1
   · have ⟨Y,Z,z0,z1,z2,z3⟩:=L1013 h3 ⟨by linarith only [W],by linarith only [I,M,Q],by linarith only [V,W],by linarith only [M,N,O,Q,V,W],by linarith only [K,M,N,O,Q,S,W],by linarith only [I,M,Q,T],X⟩;have ⟨z4,z5,z6,_,z7,z8⟩:=L1013 h4 ⟨by linarith only [z3],by linarith only [I,M,Q,T,Y],by linarith only [z2,z3],by linarith only [M,N,O,Q,W,X,Y,z2,z3],by linarith only [K,M,N,O,Q,S,U,W,X,Y,Z,z3],by linarith only [I,M,Q,T,Y,z0],by linarith only [M,N,O,Q,W,z0,z3]⟩;have ⟨z9,_,_,_,_,_⟩:=L1013 h5 ⟨by linarith only [z8],by linarith only [I,M,Q,T,Y,z0,z4],by linarith only [z7,z8],by linarith only [M,N,O,Q,W,X,Y,z0,z3,z4,z7,z8],by linarith only [K,M,N,O,Q,S,U,V,W,X,Y,Z,z0,z1,z3,z4,z5,z8],by linarith only [I,M,Q,T,Y,z0,z4,z6],by linarith only [M,N,O,Q,W,X,Y,z3,z6,z8]⟩;linarith only [E,I,M,Q,T,Y,z0,z4,z6,z9]
   · have ⟨Y,Z,z0,z1,z2,z3,z4⟩:=L1014 h3 ⟨by linarith only [W],by linarith only [I,M,Q],by linarith only [V,W],by linarith only [M,N,O,Q,V,W],by linarith only [K,M,N,O,Q,S,W],by linarith only [X]⟩;have ⟨z5,z6,z7,_,_,z8,z9⟩:=L1015 h4 ⟨by linarith only [z4],by linarith only [X,Y],by linarith only [z3],by linarith only [M,N,O,Q,W,Z,z4],by linarith only [K,M,N,O,Q,S,U,W,Z,z0,z4],by linarith only [I,M,Q,Z,z1],by linarith only [M,N,O,Q,W,z1,z4]⟩;have ⟨zA,_,_,_,_,_⟩:=L1016 h5 ⟨by linarith only [z9],z8,by linarith only [I,M,Q,Z,z1,z5],by linarith only [K,M,N,O,Q,S,U,V,W,Z,z0,z2,z4,z6],by linarith only [I,M,Q,Z,z7],by linarith only [M,N,O,Q,W,Z,z4,z7,z9]⟩;linarith only [E,I,M,Q,Z,z7,zA]
 · have ⟨Q,S,T,U,_,V,W,X⟩:=L1012 h2 ⟨by linarith only [N],by linarith only [F,H],by linarith only [M],by linarith only [M,N],by linarith only [K,M,N],by linarith only [O]⟩
   by_cases Y:c.s5≤1
   · have ⟨Z,z0,z1,z2,_,z3,z4⟩:=L1015 h3 ⟨by linarith only [X],by linarith only [O,Q],by linarith only [W],by linarith only [M,N,S,X],by linarith only [K,M,N,S,T,X],by linarith only [M,S,U],Y⟩
     have ⟨z5,z6,z7,_,z8,z9⟩:=L1016 h4 ⟨by linarith only [z4],z3,by linarith only [M,S,U,Z],by linarith only [K,M,N,S,T,V,X,z0],by linarith only [M,S,z1],by linarith only [M,N,S,X,z1,z4]⟩
     by_cases zA:k.s5≤1
     · have ⟨zB,_,_,_,_,_,_⟩:=L1018 h5 ⟨by linarith only [z9],by linarith only [M,S,z1,z5],by linarith only [z8],by linarith only [M,N,S,X,z1,z4,z5,z9],by linarith only [M,N,S,X,z1,z2,z4,z5,z6,z9],by linarith only [M,S,z1,z5,z7],zA⟩;linarith only [E,M,S,z1,z5,z7,zB]
     · have ⟨zB,_,_,_,_,_,_,_⟩:=L1019 h5 ⟨by linarith only [z9],by linarith only [M,S,z1,z5],by linarith only [z8],by linarith only [M,N,S,X,z1,z4,z5,z9],by linarith only [M,N,S,X,z1,z2,z4,z5,z6,z9],by linarith only [zA]⟩;linarith only [E,zA,zB]
   · have ⟨Z,z0,z1,z2,z3,_,z4,z5⟩:=L1017 h3 ⟨by linarith only [X],by linarith only [O,Q],by linarith only [W],by linarith only [M,S],by linarith only [M,N,S,X],by linarith only [K,M,N,S,T,X],by linarith only [Y]⟩;have ⟨z6,_,_⟩:=_ivg.lin
     have ⟨z7,z8,z9,_,_,_,_,zA,zB⟩:=L1020 h4 ⟨z6,z4,by linarith only [Y,Z],by linarith only [M,S,z0],by linarith only [K,M,N,S,T,V,X,z1],by linarith only [M,S,z2],by linarith only [M,N,S,X,z2,z5]⟩
     by_cases zC:k.s5≤1
     · have ⟨zD,_,_,_,_,_,_⟩:=L1021 h5 ⟨zB,zA,by linarith only [M,S,z2,z7],by linarith only [z3,z8],by linarith only [z9],zC⟩;linarith only [E,z9,zD]
     · have ⟨zD,_,_,_,_,_,_,_⟩:=L1022 h5 ⟨zB,zA,by linarith only [M,S,z2,z7],by linarith only [z3,z8],by linarith only [zC]⟩;linarith only [E,zC,zD]
set_option maxHeartbeats 0 in
lemma x126{a b c g k} (_c:CycB a b c g k) (_s:BSB0 a) (hne:b≠a) (_0:R984 a b) (_1:R1024 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_ivc,_,_⟩:=_c;have ⟨E,_,_⟩:=_s;have ⟨_,_,_,_,_,_,_,_,_,_,F,_,_,_⟩:=_0;have ⟨_,_,_,_,_,H,I,K,M,N,_,O,_,Q,_⟩:=_1;have ⟨S,_,_⟩:=_ivc.lin
 by_cases T:c.s5≤1
 · have ⟨U,V,W,_,_,_,_,X,Y⟩:=L1020 h3 ⟨S,Q,by linarith only [H,I],by linarith only [K],by linarith only [F,M],by linarith only [N],T⟩
   by_cases Z:g.s5≤1
   · have ⟨z0,z1,z2,_,_,z3,z4⟩:=L1021 h4 ⟨Y,X,by linarith only [N,U],by linarith only [O,V],by linarith only [W],Z⟩
     by_cases z5:k.s5≤1
     · have ⟨z6,_,_,_,_,_,_,_⟩:=L1027 h5 ⟨by linarith only [z4],by linarith only [W,z0],by linarith only [z3],by linarith only [F,M,O,V,z1],by linarith only [z2],z5⟩;linarith only [E,z2,z6]
     · have ⟨z6,_,_,_,_,_,_,_,_⟩:=L1028 h5 ⟨by linarith only [z4],by linarith only [W,z0],by linarith only [z3],by linarith only [F,M,O,V,z1],by linarith only [z5]⟩;linarith only [E,z5,z6]
   · have ⟨z0,z1,z2,z3,_,_,z4,z5⟩:=L1022 h4 ⟨Y,X,by linarith only [N,U],by linarith only [O,V],by linarith only [Z]⟩
     by_cases z6:k.s5≤1
     · have ⟨z7,_,_,_,_,_,_,_⟩:=L1023 h5 ⟨by linarith only [z5],by linarith only [Z,z0],by linarith only [z4],by linarith only [z1],by linarith only [F,M,O,V,z2],by linarith only [z3],z6⟩;linarith only [E,z3,z7]
     · have ⟨_,_,_,_,_,_,z7,_,_,_,_,_,_,_,_⟩:=L1024 h5 ⟨by linarith only [z5],by linarith only [Z,z0],by linarith only [z4],by linarith only [z1],by linarith only [F,M,O,V,z2],by linarith only [z6]⟩;linarith only [E,z6,z7]
 · have ⟨U,V,W,X,_,_,_,_,Y,Z⟩:=L1026 h3 ⟨S,Q,by linarith only [H,I],by linarith only [K],by linarith only [F,M],by linarith only [T]⟩
   by_cases z0:g.s5≤1
   · have ⟨z1,z2,z3,_,_,_,_,z4,z5⟩:=L1020 h4 ⟨Z,Y,by linarith only [T,U],by linarith only [V],by linarith only [O,W],by linarith only [X],z0⟩
     by_cases z6:k.s5≤1
     · have ⟨z7,_,_,_,_,_,_⟩:=L1021 h5 ⟨z5,z4,by linarith only [X,z1],by linarith only [F,M,O,W,z2],by linarith only [z3],z6⟩;linarith only [E,z3,z7]
     · have ⟨z7,_,_,_,_,_,_,_⟩:=L1022 h5 ⟨z5,z4,by linarith only [X,z1],by linarith only [F,M,O,W,z2],by linarith only [z6]⟩;linarith only [E,z6,z7]
   · have ⟨z1,z2,z3,z4,_,_,_,_,z5,z6⟩:=L1026 h4 ⟨Z,Y,by linarith only [T,U],by linarith only [V],by linarith only [O,W],by linarith only [z0]⟩
     by_cases z7:k.s5≤1
     · have ⟨z8,_,_,_,_,_,_,_,_⟩:=L1020 h5 ⟨z6,z5,by linarith only [z0,z1],by linarith only [z2],by linarith only [F,M,O,W,z3],by linarith only [z4],z7⟩;linarith only [E,z4,z8]
     · have ⟨z8,_,_,_,_,_,_,_,_,_⟩:=L1026 h5 ⟨z6,z5,by linarith only [z0,z1],by linarith only [z2],by linarith only [F,M,O,W,z3],by linarith only [z7]⟩;linarith only [E,z7,z8]
set_option maxHeartbeats 0 in
lemma x125{a b c g k} (_c:CycB a b c g k) (_s:BSB0 a) (hne:b≠a) (_0:R984 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c;have ⟨E,_,_⟩:=_s;have ⟨_,_,_,_,F,H,I,_,K,_,M,_,N,O⟩:=_0
 by_cases Q:b.s5≤1
 · have ⟨S,T,U,_,V,_,W,X⟩:=L1023 h2 ⟨O,by linarith only [F,H],by linarith only [N],by linarith only [I],by linarith only [M],by linarith only [K],Q⟩
   by_cases Y:c.s8+c.s5≤1
   · have ⟨Z,z0,z1,_,z2,z3⟩:=L1016 h3 ⟨X,W,by linarith only [K,S],by linarith only [M,T],by linarith only [U],Y⟩
     by_cases z4:g.s5≤1
     · have ⟨z5,z6,z7,_,_,z8,z9⟩:=L1018 h4 ⟨by linarith only [z3],by linarith only [U,Z],by linarith only [z2],by linarith only [Y,Z,z3],by linarith only [V,Y,Z,z0,z3],by linarith only [U,Z,z1],z4⟩;have ⟨zA,_,_,_,_,_,_⟩:=L1011 h5 ⟨by linarith only [z9],by linarith only [U,Z,z1,z5],by linarith only [z8,z9],by linarith only [M,T,V,Y,Z,z0,z3,z6,z8,z9],by linarith only [U,Z,z7,z8],by linarith only [Y,Z,z3,z7,z9]⟩;linarith only [E,U,Z,z7,z8,zA]
     · have ⟨z5,z6,z7,z8,_,_,z9,zA⟩:=L1019 h4 ⟨by linarith only [z3],by linarith only [U,Z],by linarith only [z2],by linarith only [Y,Z,z3],by linarith only [V,Y,Z,z0,z3],by linarith only [z4]⟩;have ⟨zB,_,_,_,_,_,_,_⟩:=L1023 h5 ⟨by linarith only [zA],by linarith only [z4,z5],by linarith only [z9],by linarith only [U,Z,z6],by linarith only [M,T,V,Y,Z,z0,z3,z7],by linarith only [U,Z,z8],by linarith only [Y,Z,z3,z8,zA]⟩;linarith only [E,U,Z,z8,zB]
   · have ⟨Z,z0,z1,z2,_,z3,z4⟩:=L1025 h3 ⟨X,W,by linarith only [K,S],by linarith only [M,T],by linarith only [Y]⟩
     by_cases z5:g.s5≤1
     · have ⟨z6,z7,z8,_,_,z9,zA⟩:=L1015 h4 ⟨by linarith only [z4],by linarith only [Y,Z],by linarith only [z3],by linarith only [z0,z4],by linarith only [V,z0,z1,z4],by linarith only [z0,z2],z5⟩;have ⟨zB,_,_,_,_,_⟩:=L1016 h5 ⟨by linarith only [zA],z9,by linarith only [z0,z2,z6],by linarith only [M,T,V,z0,z1,z4,z7],by linarith only [z0,z8],by linarith only [z0,z4,z8,zA]⟩;linarith only [E,z0,z8,zB]
     · have ⟨z6,z7,z8,z9,_,_,zA,zB⟩:=L1017 h4 ⟨by linarith only [z4],by linarith only [Y,Z],by linarith only [z3],by linarith only [z0],by linarith only [z0,z4],by linarith only [V,z0,z1,z4],by linarith only [z5]⟩;have ⟨zC,_,_⟩:=_ivk.lin;have ⟨zD,_,_,_,_,_,_,_,_⟩:=L1020 h5 ⟨zC,zA,by linarith only [z5,z6],by linarith only [z0,z7],by linarith only [M,T,V,z0,z1,z4,z8],by linarith only [z0,z9],by linarith only [z0,z4,z9,zB]⟩;linarith only [E,z0,z9,zD]
 · have _1:=L1024 h2 ⟨O,by linarith only [F,H],by linarith only [N],by linarith only [I],by linarith only [M],by linarith only [Q]⟩;exact x126 _c _s hne _0 _1
set_option maxHeartbeats 0 in
lemma x128{a b c g k} (_c:CycB a b c g k) (_s:BSB0 a) (hne:b≠a) (_0:R985 a b) (_1:R1031 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_ivg,_⟩:=_c;have ⟨E,F,_⟩:=_s;have ⟨_,_,_,_,_,H,_,_,I,_,K,_⟩:=_0;have ⟨_,_,_,_,M,N,O,Q,_,S,T,U⟩:=_1
 by_cases V:c.s7+c.s5≤2
 · have ⟨W,X,Y,_,Z,z0⟩:=L1045 h3 ⟨by linarith only [U],by linarith only [M,N],by linarith only [T],by linarith only [O,T],by linarith only [F,H,I,Q],V⟩
   have ⟨z1,z2,z3,_,_,z4,z5⟩:=L1047 h4 ⟨by linarith only [z0],Z,by linarith only [F,H,I,Q,W],by linarith only [O,T,X]⟩
   by_cases z6:k.s8+k.s5≤2
   · have ⟨z7,_,_,_,_,_⟩:=L1048 h5 ⟨by linarith only [z5],by linarith only [O,T,X,z1],by linarith only [z4],by linarith only [O,T,X,z0,z1,z2,z4],by linarith only [F,H,I,K,Q,S,W,Y,z3],z6⟩;linarith only [E,F,H,I,K,Q,S,W,Y,z3,z7]
   · by_cases z7:k.s5≤1
     · have ⟨z8,_,_,_,_,_,_⟩:=L1049 h5 ⟨by linarith only [z5],by linarith only [O,T,X,z1],by linarith only [z4],by linarith only [O,T,X,z0,z1,z4],by linarith only [O,T,X,z0,z1,z2,z4],by linarith only [F,H,I,K,Q,S,W,Y,z3],by linarith only [z6],z7⟩;linarith only [E,z6,z8]
     · have ⟨z8,_,_,_,_,_,_,_⟩:=L1050 h5 ⟨by linarith only [z5],by linarith only [O,T,X,z1],by linarith only [z4],by linarith only [O,T,X,z0,z1,z4],by linarith only [O,T,X,z0,z1,z2,z4],by linarith only [F,H,I,K,O,Q,S,T,W,X,z0,z1,z3,z4],by linarith only [z7]⟩;linarith only [E,z7,z8]
 · by_cases W:c.s5≤1
   · have ⟨X,Y,Z,_,_,z0,z1⟩:=L1038 h3 ⟨by linarith only [U],by linarith only [M,N],by linarith only [T],by linarith only [O,T],by linarith only [F,H,I,Q],by linarith only [V],W⟩
     have ⟨z2,z3,z4,z5,_,z6,z7⟩:=L1025 h4 ⟨by linarith only [z1],z0,by linarith only [V,X],by linarith only [F,H,I,O,Q,T,Y],by linarith only [O,T,Z]⟩
     by_cases z8:k.s5≤1
     · have ⟨z9,_,_,_,_,_,_⟩:=L1015 h5 ⟨by linarith only [z7],by linarith only [O,T,Z,z2],by linarith only [z6],by linarith only [z3,z7],by linarith only [F,H,I,K,O,Q,S,T,Y,z3,z4,z7],by linarith only [z3,z5],z8⟩;linarith only [E,z3,z5,z9]
     · have ⟨z9,_,_,_,_,_,_,_⟩:=L1017 h5 ⟨by linarith only [z7],by linarith only [O,T,Z,z2],by linarith only [z6],by linarith only [z3],by linarith only [z3,z7],by linarith only [F,H,I,K,O,Q,S,T,Y,z3,z4,z7],by linarith only [z8]⟩;linarith only [E,z8,z9]
   · have ⟨X,Y,Z,z0,_,_,z1,_⟩:=L1046 h3 ⟨by linarith only [U],by linarith only [M,N],by linarith only [T],by linarith only [O,T],by linarith only [O,T],by linarith only [I,O,Q,T],by linarith only [W]⟩;have ⟨z2,_,_⟩:=_ivg.lin
     have ⟨z3,z4,z5,z6,_,_,_,_,z7,z8⟩:=L1026 h4 ⟨z2,z1,by linarith only [W,X],by linarith only [O,T,Y],by linarith only [F,H,I,O,Q,T,Z],by linarith only [O,T,z0]⟩
     by_cases z9:k.s5≤1
     · have ⟨zA,_,_,_,_,_,_,_,_⟩:=L1020 h5 ⟨z8,z7,by linarith only [O,T,z0,z3],by linarith only [z4],by linarith only [F,H,I,K,O,Q,S,T,Z,z5],by linarith only [z6],z9⟩;linarith only [E,z6,zA]
     · have ⟨zA,_,_,_,_,_,_,_,_,_⟩:=L1026 h5 ⟨z8,z7,by linarith only [O,T,z0,z3],by linarith only [z4],by linarith only [F,H,I,K,O,Q,S,T,Z,z5],by linarith only [z9]⟩;linarith only [E,z9,zA]
set_option maxHeartbeats 0 in
lemma x127{a b c g k} (_c:CycB a b c g k) (_s:BSB0 a) (hne:b≠a) (_0:R985 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c;have ⟨E,F,_⟩:=_s;have ⟨_,_,_,_,H,I,_,_,K,_,M,N⟩:=_0
 by_cases O:b.s5≤0
 · have ⟨Q,_,S,T,U⟩:=L1029 h2 ⟨by linarith only [N,O],by linarith only [F,I],by linarith only [M],by linarith only [M,N],by linarith only [K]⟩
   by_cases V:c.s8+c.s7+c.s5≤1
   · have ⟨W,X,Y,Z⟩:=L1032 h3 ⟨by linarith only [U],by linarith only [K,Q],by linarith only [T],by linarith only [F,I,K,Q],V⟩;have ⟨z0,z1,z2,z3,z4⟩:=L1033 h4 ⟨by linarith only [Z],by linarith only [F,I,K,Q,W],by linarith only [Y,Z],by linarith only [T,X,Y],by linarith only [T,U,X,Z]⟩;have ⟨z5,_,_,_⟩:=L1035 h5 ⟨by linarith only [z4],by linarith only [T,X,Y,z0],by linarith only [z3],by linarith only [T,U,X,Y,Z,z0,z3],by linarith only [F,I,K,M,Q,S,W,z1,z2],by linarith only [H,I,K,M,N,O,Q,S,T,V,W,X,Y,Z,z0,z1,z3,z4],by linarith only [Y,Z,z2,z4]⟩;linarith only [E,F,I,K,M,Q,S,W,z1,z2,z5]
   · by_cases W:c.s8+c.s5≤1
     · have ⟨X,Y,Z,z0,z1⟩:=L1033 h3 ⟨by linarith only [U],by linarith only [K,Q],by linarith only [T,U],by linarith only [V],W⟩;have ⟨z2,z3,z4,z5,z6⟩:=L1036 h4 ⟨by linarith only [z1],by linarith only [V,X],by linarith only [z0],by linarith only [T,U,W,X,z0],by linarith only [F,I,K,Q,T,U,W,X,Y,z0],by linarith only [T,V,X,Z,z0],by linarith only [T,U,Z,z1]⟩;have ⟨z7,_,_,_,_,_⟩:=L1037 h5 ⟨by linarith only [z6],by linarith only [T,V,X,Z,z0,z2],by linarith only [z5,z6],by linarith only [T,U,W,X,Z,z0,z1,z2,z5,z6],by linarith only [F,I,K,M,Q,S,T,U,W,X,Y,Z,z0,z1,z2,z3,z6],by linarith only [H,I,K,M,N,O,Q,S,T,V,X,Y,Z,z0,z1,z2,z3,z6],by linarith only [V,X,z0,z4]⟩;linarith only [E,V,X,z0,z4,z7]
     · have ⟨X,Y,Z,z0,z1,z2⟩:=L1034 h3 ⟨by linarith only [U],by linarith only [K,Q],by linarith only [T],by linarith only [T,U],by linarith only [W]⟩;have ⟨z3,z4,z5,_,_,z6,z7⟩:=L1038 h4 ⟨by linarith only [z2],by linarith only [W,X],by linarith only [z1],by linarith only [T,U,Y,z1],by linarith only [F,I,K,M,Q,S,T,U,Z],by linarith only [T,Y,z0,z1],by linarith only [T,U,z0,z2]⟩;have ⟨z8,_,_,_,_,_,_⟩:=L1025 h5 ⟨by linarith only [z7],z6,by linarith only [T,Y,z0,z1,z3],by linarith only [F,I,K,M,Q,S,T,U,Y,Z,z1,z4],by linarith only [T,Y,z1,z5]⟩;linarith only [E,T,Y,z1,z5,z8]
 · by_cases Q:b.s5≤1
   · have ⟨S,T,_,U,V,W⟩:=L1030 h2 ⟨by linarith only [N],by linarith only [F,I],by linarith only [M],by linarith only [M,N],by linarith only [O],Q⟩
     by_cases X:c.s8+c.s7+c.s5≤2
     · have ⟨Y,Z,z0,z1⟩:=L1039 h3 ⟨by linarith only [W],by linarith only [O,S],by linarith only [V],by linarith only [F,I,K,T],X⟩;have ⟨z2,z3,z4,z5,z6,z7⟩:=L1041 h4 ⟨by linarith only [z1],by linarith only [F,I,K,T,Y],by linarith only [z0],by linarith only [z0,z1],by linarith only [O,S,V,Z]⟩;have ⟨z8,_,_,_,_⟩:=L1042 h5 ⟨by linarith only [z7],by linarith only [O,S,V,Z,z2],by linarith only [z6],by linarith only [Q,S,V,Z,z1,z2,z3,z6,z7],by linarith only [F,I,K,M,T,U,Y,z0,z4,z5],by linarith only [z3,z6,z7]⟩;linarith only [E,F,I,K,M,T,U,Y,z0,z4,z5,z8]
     · by_cases Y:c.s8+c.s5≤1
       · have ⟨Z,z0,z1,z2,z3⟩:=L1036 h3 ⟨by linarith only [W],by linarith only [O,S],by linarith only [V],by linarith only [Q,S,V],by linarith only [K,Q,S,T,V],by linarith only [X],Y⟩;have ⟨z4,z5,z6,z7,_,z8,z9⟩:=L1014 h4 ⟨by linarith only [z3],by linarith only [X,Z],by linarith only [z2,z3],by linarith only [Q,S,V,Y,Z,z2,z3],by linarith only [F,I,K,Q,S,T,V,Y,Z,z0,z3],by linarith only [O,S,V,z1]⟩;have ⟨zA,_,_,_,_,_⟩:=L1043 h5 ⟨by linarith only [z9],by linarith only [O,S,V,z1,z4],by linarith only [z8],by linarith only [Q,S,V,z1,z3,z4,z8],by linarith only [Y,Z,z1,z3,z4,z5,z8,z9],by linarith only [F,I,K,M,Q,S,T,U,V,Y,Z,z0,z3,z5,z6,z9],by linarith only [X,Z,z5,z7],by linarith only [Q,S,V,Y,Z,z3,z7,z9]⟩;linarith only [E,X,Z,z5,z7,zA]
       · have ⟨_,_,_,_,_,_,Z,z0,z1,z2,z3,z4⟩:=L1040 h3 ⟨by linarith only [W],by linarith only [O,S],by linarith only [V],by linarith only [Q,S,V],by linarith only [K,Q,S,T,V],by linarith only [Y]⟩;have ⟨z5,z6,z7,z8,_,_,z9,zA⟩:=L1017 h4 ⟨by linarith only [z4],by linarith only [Y,Z],by linarith only [z3],by linarith only [O,S,V,z0],by linarith only [Q,S,V,z0,z4],by linarith only [F,I,K,Q,S,T,V,z0,z1,z4],by linarith only [O,S,V,z2]⟩;have ⟨zB,_,_⟩:=_ivk.lin;have ⟨zC,_,_,_,_,_,_,_⟩:=L1044 h5 ⟨zB,z9,by linarith only [O,S,V,z2,z5],by linarith only [Q,S,V,z2,z4,z5,zA],by linarith only [z0,z2,z4,z5,z6,zA],by linarith only [F,I,K,M,Q,S,T,U,V,z0,z1,z2,z4,z5,z7,zA],by linarith only [O,S,V,z0,z2,z5,z8],by linarith only [Q,S,V,z0,z4,z8,zA]⟩;linarith only [E,O,S,V,z0,z2,z5,z8,zC]
   · have _1:=L1031 h2 ⟨by linarith only [N],by linarith only [F,I],by linarith only [M],by linarith only [M,N],by linarith only [Q]⟩;exact x128 _c _s hne _0 _1
set_option maxHeartbeats 0 in
lemma x130{a b c g k} (_c:CycB a b c g k) (_s:BSB0 a) (hne:b≠a) (_0:R986 a b) (_1:R1051 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c;have ⟨E,_,_⟩:=_s;have ⟨F,_,_,_,_,H,_,_,I,_,_,_⟩:=_0;have ⟨_,_,_,_,_,K,M,_,N,_,O,Q⟩:=_1
 by_cases S:c.s8+c.s5≤1
 · have ⟨T,U,_,V,W,X⟩:=L1055 h3 ⟨Q,O,by linarith only [I,K],by linarith only [M],S⟩
   by_cases Y:g.s8+g.s5≤1
   · have ⟨Z,z0,z1,_,z2,z3⟩:=L1056 h4 ⟨by linarith only [X],by linarith only [M,T],by linarith only [W],by linarith only [I,K,N,U],Y⟩;have ⟨z4,_,_,_,_,_⟩:=L1041 h5 ⟨by linarith only [z3],by linarith only [I,K,N,U,Z],by linarith only [z2],by linarith only [z2,z3],by linarith only [M,T,V,z0,z1]⟩;linarith only [E,M,T,V,z0,z1,z4]
   · by_cases Z:g.s5≤1
     · have ⟨z0,z1,z2,z3,_,z4,z5⟩:=L1011 h4 ⟨by linarith only [X],by linarith only [M,T],by linarith only [Q,W,X],by linarith only [F,H,I,K,Q,U,W,X],by linarith only [Y],Z⟩;have ⟨z6,_,_,_,_,_,_⟩:=L1014 h5 ⟨by linarith only [z5],by linarith only [Y,z0],by linarith only [z4,z5],by linarith only [Q,W,X,Z,z0,z4,z5],by linarith only [I,K,N,Q,U,W,X,Z,z0,z1,z5],by linarith only [M,T,V,z2,z3]⟩;linarith only [E,M,T,V,z2,z3,z6]
     · have ⟨z0,z1,z2,z3,z4,_,z5,z6⟩:=L1012 h4 ⟨by linarith only [X],by linarith only [M,T],by linarith only [W],by linarith only [Q,W,X],by linarith only [F,H,I,K,Q,U,W,X],by linarith only [Z]⟩;have ⟨z7,_,_,_,_,_,_,_⟩:=L1017 h5 ⟨by linarith only [z6],by linarith only [Z,z0],by linarith only [z5],by linarith only [W,z1],by linarith only [Q,W,X,z1,z6],by linarith only [I,K,N,Q,U,W,X,z1,z2,z6],by linarith only [M,T,V,z3,z4]⟩;linarith only [E,M,T,V,z3,z4,z7]
 · have ⟨T,U,V,_,W,X,Y⟩:=L1047 h3 ⟨Q,O,by linarith only [I,K],by linarith only [S]⟩
   by_cases Z:g.s5≤0
   · have ⟨_,_,_,_,_,z0,z1,z2,_,_,z3,z4⟩:=L1051 h4 ⟨by linarith only [Y,Z],by linarith only [S,T],by linarith only [X],by linarith only [U],by linarith only [I,K,N,V]⟩;have ⟨z5,_,_,_,_,_,_⟩:=L1047 h5 ⟨z4,z3,by linarith only [I,K,N,V,z0],by linarith only [Q,U,W,z1,z2]⟩;linarith only [E,Q,U,W,z1,z2,z5]
   · by_cases z0:g.s5≤1
     · have ⟨z1,z2,z3,z4,_,_,z5,z6⟩:=L1023 h4 ⟨by linarith only [Y],by linarith only [S,T],by linarith only [X],by linarith only [U],by linarith only [F,H,I,K,V],by linarith only [Z],z0⟩;have ⟨z7,_,_,_,_,_,_⟩:=L1025 h5 ⟨z6,z5,by linarith only [Z,z1],by linarith only [I,K,N,V,z2],by linarith only [Q,U,W,z3,z4]⟩;linarith only [E,Q,U,W,z3,z4,z7]
     · have ⟨_,_,_,_,_,_,z1,z2,z3,z4,z5,_,_,z6,_⟩:=L1024 h4 ⟨by linarith only [Y],by linarith only [S,T],by linarith only [X],by linarith only [U],by linarith only [F,H,I,K,V],by linarith only [z0]⟩;have ⟨z7,_,_⟩:=_ivk.lin;have ⟨z8,_,_,_,_,_,_,_,_,_⟩:=L1026 h5 ⟨z7,z6,by linarith only [z0,z1],by linarith only [z2],by linarith only [I,K,N,V,z3],by linarith only [Q,U,W,z4,z5]⟩;linarith only [E,Q,U,W,z4,z5,z8]
set_option maxHeartbeats 0 in
lemma x131{a b c g k} (_c:CycB a b c g k) (_s:BSB0 a) (hne:b≠a) (_0:R986 a b) (_1:R1024 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_ivc,_,_⟩:=_c;have ⟨E,_,_⟩:=_s;have ⟨F,_,_,_,_,H,_,_,I,_,_,_⟩:=_0;have ⟨_,_,_,_,_,K,M,N,O,Q,_,S,_,T,_⟩:=_1;have ⟨U,_,_⟩:=_ivc.lin
 by_cases V:c.s5≤1
 · have ⟨W,X,Y,_,_,_,_,Z,z0⟩:=L1020 h3 ⟨U,T,by linarith only [K,M],by linarith only [N],by linarith only [I,O],by linarith only [Q],V⟩
   by_cases z1:g.s5≤1
   · have ⟨z2,z3,z4,_,_,z5,z6⟩:=L1021 h4 ⟨z0,Z,by linarith only [Q,W],by linarith only [F,H,I,O,X],by linarith only [Y],z1⟩
     by_cases z7:k.s5≤1
     · have ⟨z8,_,_,_,_,_,_,_⟩:=L1027 h5 ⟨by linarith only [z6],by linarith only [Y,z2],by linarith only [z5],by linarith only [I,O,S,X,z3],by linarith only [z4],z7⟩;linarith only [E,z4,z8]
     · have ⟨z8,_,_,_,_,_,_,_,_⟩:=L1028 h5 ⟨by linarith only [z6],by linarith only [Y,z2],by linarith only [z5],by linarith only [I,O,S,X,z3],by linarith only [z7]⟩;linarith only [E,z7,z8]
   · have ⟨z2,z3,z4,z5,_,_,z6,z7⟩:=L1022 h4 ⟨z0,Z,by linarith only [Q,W],by linarith only [F,H,I,O,X],by linarith only [z1]⟩
     by_cases z8:k.s5≤1
     · have ⟨z9,_,_,_,_,_,_,_⟩:=L1023 h5 ⟨by linarith only [z7],by linarith only [z1,z2],by linarith only [z6],by linarith only [z3],by linarith only [I,O,S,X,z4],by linarith only [z5],z8⟩;linarith only [E,z5,z9]
     · have ⟨_,_,_,_,_,_,z9,_,_,_,_,_,_,_,_⟩:=L1024 h5 ⟨by linarith only [z7],by linarith only [z1,z2],by linarith only [z6],by linarith only [z3],by linarith only [I,O,S,X,z4],by linarith only [z8]⟩;linarith only [E,z8,z9]
 · have ⟨W,X,Y,Z,_,_,_,_,z0,z1⟩:=L1026 h3 ⟨U,T,by linarith only [K,M],by linarith only [N],by linarith only [I,O],by linarith only [V]⟩
   by_cases z2:g.s5≤1
   · have ⟨z3,z4,z5,_,_,_,_,z6,z7⟩:=L1020 h4 ⟨z1,z0,by linarith only [V,W],by linarith only [X],by linarith only [F,H,I,O,Y],by linarith only [Z],z2⟩
     by_cases z8:k.s5≤1
     · have ⟨z9,_,_,_,_,_,_⟩:=L1021 h5 ⟨z7,z6,by linarith only [Z,z3],by linarith only [I,O,S,Y,z4],by linarith only [z5],z8⟩;linarith only [E,z5,z9]
     · have ⟨z9,_,_,_,_,_,_,_⟩:=L1022 h5 ⟨z7,z6,by linarith only [Z,z3],by linarith only [I,O,S,Y,z4],by linarith only [z8]⟩;linarith only [E,z8,z9]
   · have ⟨z3,z4,z5,z6,_,_,_,_,z7,z8⟩:=L1026 h4 ⟨z1,z0,by linarith only [V,W],by linarith only [X],by linarith only [F,H,I,O,Y],by linarith only [z2]⟩
     by_cases z9:k.s5≤1
     · have ⟨zA,_,_,_,_,_,_,_,_⟩:=L1020 h5 ⟨z8,z7,by linarith only [z2,z3],by linarith only [z4],by linarith only [I,O,S,Y,z5],by linarith only [z6],z9⟩;linarith only [E,z6,zA]
     · have ⟨zA,_,_,_,_,_,_,_,_,_⟩:=L1026 h5 ⟨z8,z7,by linarith only [z2,z3],by linarith only [z4],by linarith only [I,O,S,Y,z5],by linarith only [z9]⟩;linarith only [E,z9,zA]
set_option maxHeartbeats 0 in
lemma x129{a b c g k} (_c:CycB a b c g k) (_s:BSB0 a) (hne:b≠a) (_0:R986 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_ivc,_,_ivk⟩:=_c;have ⟨E,_,_⟩:=_s;have ⟨F,_,_,H,I,K,_,_,M,_,N,O⟩:=_0
 by_cases Q:1≤b.s7
 · by_cases S:b.s5≤0
   · have _1:=L1051 h2 ⟨by linarith only [O,S],by linarith only [H,I],by linarith only [N],Q,by linarith only [M]⟩;exact x130 _c _s hne _0 _1
   · by_cases T:b.s5≤1
     · have ⟨U,V,W,_,X,_,Y,Z⟩:=L1023 h2 ⟨by linarith only [O],by linarith only [H,I],by linarith only [N],Q,by linarith only [F,K],by linarith only [S],T⟩
       by_cases z0:c.s8+c.s5≤1
       · have ⟨z1,z2,z3,_,z4,z5⟩:=L1016 h3 ⟨Z,Y,by linarith only [S,U],by linarith only [M,V],by linarith only [W],z0⟩
         by_cases z6:g.s5≤1
         · have ⟨z7,z8,z9,_,_,zA,zB⟩:=L1018 h4 ⟨by linarith only [z5],by linarith only [W,z1],by linarith only [z4],by linarith only [z0,z1,z5],by linarith only [F,K,M,V,z0,z1,z2,z5],by linarith only [W,z1,z3],z6⟩;have ⟨zC,_,_,_,_,_,_⟩:=L1011 h5 ⟨by linarith only [zB],by linarith only [W,z1,z3,z7],by linarith only [zA,zB],by linarith only [M,V,X,z0,z1,z2,z5,z8,zA,zB],by linarith only [W,z1,z9,zA],by linarith only [z0,z1,z5,z9,zB]⟩;linarith only [E,W,z1,z9,zA,zC]
         · have ⟨z7,z8,z9,zA,_,_,zB,zC⟩:=L1019 h4 ⟨by linarith only [z5],by linarith only [W,z1],by linarith only [z4],by linarith only [z0,z1,z5],by linarith only [F,K,M,V,z0,z1,z2,z5],by linarith only [z6]⟩;have ⟨zD,_,_,_,_,_,_,_⟩:=L1023 h5 ⟨by linarith only [zC],by linarith only [z6,z7],by linarith only [zB],by linarith only [W,z1,z8],by linarith only [M,V,X,z0,z1,z2,z5,z9],by linarith only [W,z1,zA],by linarith only [z0,z1,z5,zA,zC]⟩;linarith only [E,W,z1,zA,zD]
       · have ⟨z1,z2,z3,z4,_,z5,z6⟩:=L1025 h3 ⟨Z,Y,by linarith only [S,U],by linarith only [M,V],by linarith only [z0]⟩
         by_cases z7:g.s5≤1
         · have ⟨z8,z9,zA,_,_,zB,zC⟩:=L1015 h4 ⟨by linarith only [z6],by linarith only [z0,z1],by linarith only [z5],by linarith only [z2,z6],by linarith only [F,K,M,V,z2,z3,z6],by linarith only [z2,z4],z7⟩;have ⟨zD,_,_,_,_,_⟩:=L1016 h5 ⟨by linarith only [zC],zB,by linarith only [z2,z4,z8],by linarith only [M,V,X,z2,z3,z6,z9],by linarith only [z2,zA],by linarith only [z2,z6,zA,zC]⟩;linarith only [E,z2,zA,zD]
         · have ⟨z8,z9,zA,zB,_,_,zC,zD⟩:=L1017 h4 ⟨by linarith only [z6],by linarith only [z0,z1],by linarith only [z5],by linarith only [z2],by linarith only [z2,z6],by linarith only [F,K,M,V,z2,z3,z6],by linarith only [z7]⟩;have ⟨zE,_,_⟩:=_ivk.lin;have ⟨zF,_,_,_,_,_,_,_,_⟩:=L1020 h5 ⟨zE,zC,by linarith only [z7,z8],by linarith only [z2,z9],by linarith only [M,V,X,z2,z3,z6,zA],by linarith only [z2,zB],by linarith only [z2,z6,zB,zD]⟩;linarith only [E,z2,zB,zF]
     · have _1:=L1024 h2 ⟨by linarith only [O],by linarith only [H,I],by linarith only [N],Q,by linarith only [F,K],by linarith only [T]⟩;exact x131 _c _s hne _0 _1
 · by_cases S:b.s5≤0
   · have ⟨T,U,V,_,W,X⟩:=L1052 h2 ⟨by linarith only [O,Q,S],by linarith only [H,I],by linarith only [N],by linarith only [M]⟩
     have ⟨Y,Z,_,z0,z1,z2⟩:=L1055 h3 ⟨by linarith only [X],W,by linarith only [M,T],by linarith only [Q,U],by linarith only [U,X]⟩
     by_cases z3:g.s8+g.s5≤1
     · have ⟨z4,z5,z6,_,z7,z8⟩:=L1056 h4 ⟨by linarith only [z2],by linarith only [Q,U,Y],by linarith only [z1],by linarith only [F,K,M,T,V,Z],z3⟩;have ⟨z9,_,_,_,_,_⟩:=L1041 h5 ⟨by linarith only [z8],by linarith only [F,K,M,T,V,Z,z4],by linarith only [z7],by linarith only [z7,z8],by linarith only [Q,U,Y,z0,z5,z6]⟩;linarith only [E,Q,U,Y,z0,z5,z6,z9]
     · by_cases z4:g.s5≤1
       · have ⟨z5,z6,z7,z8,_,z9,zA⟩:=L1011 h4 ⟨by linarith only [z2],by linarith only [Q,U,Y],by linarith only [X,z1,z2],by linarith only [F,K,M,T,X,Z,z1,z2],by linarith only [z3],z4⟩;have ⟨zB,_,_,_,_,_,_⟩:=L1014 h5 ⟨by linarith only [zA],by linarith only [z3,z5],by linarith only [z9,zA],by linarith only [X,z1,z2,z4,z5,z9,zA],by linarith only [F,K,M,T,V,X,Z,z1,z2,z4,z5,z6,zA],by linarith only [Q,U,Y,z0,z7,z8]⟩;linarith only [E,Q,U,Y,z0,z7,z8,zB]
       · have ⟨z5,z6,z7,z8,z9,_,zA,zB⟩:=L1012 h4 ⟨by linarith only [z2],by linarith only [Q,U,Y],by linarith only [z1],by linarith only [X,z1,z2],by linarith only [F,K,M,T,X,Z,z1,z2],by linarith only [z4]⟩;have ⟨zC,_,_,_,_,_,_,_⟩:=L1017 h5 ⟨by linarith only [zB],by linarith only [z4,z5],by linarith only [zA],by linarith only [z1,z6],by linarith only [X,z1,z2,z6,zB],by linarith only [F,K,M,T,V,X,Z,z1,z2,z6,z7,zB],by linarith only [Q,U,Y,z0,z8,z9]⟩;linarith only [E,Q,U,Y,z0,z8,z9,zC]
   · by_cases T:b.s7+b.s5≤1
     · have ⟨U,V,W,X,_,Y,Z⟩:=L1053 h2 ⟨by linarith only [O,Q],by linarith only [H,I],by linarith only [N],by linarith only [F,K],by linarith only [S],T⟩
       have ⟨z0,z1,z2,_,z3,z4⟩:=L1016 h3 ⟨by linarith only [Z],Y,by linarith only [S,U],by linarith only [M,V],by linarith only [Q,W],by linarith only [W,Z]⟩
       by_cases z5:g.s5≤1
       · have ⟨z6,z7,z8,_,_,z9,zA⟩:=L1018 h4 ⟨by linarith only [z4],by linarith only [Q,W,z0],by linarith only [z3],by linarith only [W,Z,z0,z4],by linarith only [F,K,M,V,W,Z,z0,z1,z4],by linarith only [Q,W,z0,z2],z5⟩;have ⟨zB,_,_,_,_,_,_⟩:=L1011 h5 ⟨by linarith only [zA],by linarith only [Q,W,z0,z2,z6],by linarith only [z9,zA],by linarith only [F,K,M,V,W,X,Z,z0,z1,z4,z7,z9,zA],by linarith only [Q,W,z0,z8,z9],by linarith only [W,Z,z0,z4,z8,zA]⟩;linarith only [E,Q,W,z0,z8,z9,zB]
       · have ⟨z6,z7,z8,z9,_,_,zA,zB⟩:=L1019 h4 ⟨by linarith only [z4],by linarith only [Q,W,z0],by linarith only [z3],by linarith only [W,Z,z0,z4],by linarith only [F,K,M,V,W,Z,z0,z1,z4],by linarith only [z5]⟩;have ⟨zC,_,_,_,_,_,_,_⟩:=L1023 h5 ⟨by linarith only [zB],by linarith only [z5,z6],by linarith only [zA],by linarith only [Q,W,z0,z7],by linarith only [F,K,M,V,W,X,Z,z0,z1,z4,z8],by linarith only [Q,W,z0,z9],by linarith only [W,Z,z0,z4,z9,zB]⟩;linarith only [E,Q,W,z0,z9,zC]
     · have ⟨U,V,W,X,Y,_,Z,z0⟩:=L1054 h2 ⟨by linarith only [O,Q],by linarith only [H,I],by linarith only [N],by linarith only [F,K],by linarith only [T]⟩;have ⟨z1,_,_⟩:=_ivc.lin
       have ⟨z2,z3,z4,_,_,_,_,z5,z6⟩:=L1020 h3 ⟨z1,Z,by linarith only [T,U],by linarith only [Q,V],by linarith only [M,W],by linarith only [Q,X],by linarith only [X,z0]⟩
       by_cases z7:g.s5≤1
       · have ⟨z8,z9,zA,_,_,zB,zC⟩:=L1021 h4 ⟨z6,z5,by linarith only [Q,X,z2],by linarith only [F,K,M,W,z3],by linarith only [z4],z7⟩
         by_cases zD:k.s5≤1
         · have ⟨zE,_,_,_,_,_,_,_⟩:=L1027 h5 ⟨by linarith only [zC],by linarith only [z4,z8],by linarith only [zB],by linarith only [F,K,M,W,Y,z3,z9],by linarith only [zA],zD⟩;linarith only [E,zA,zE]
         · have ⟨zE,_,_,_,_,_,_,_,_⟩:=L1028 h5 ⟨by linarith only [zC],by linarith only [z4,z8],by linarith only [zB],by linarith only [F,K,M,W,Y,z3,z9],by linarith only [zD]⟩;linarith only [E,zD,zE]
       · have ⟨z8,z9,zA,zB,_,_,zC,zD⟩:=L1022 h4 ⟨z6,z5,by linarith only [Q,X,z2],by linarith only [F,K,M,W,z3],by linarith only [z7]⟩
         by_cases zE:k.s5≤1
         · have ⟨zF,_,_,_,_,_,_,_⟩:=L1023 h5 ⟨by linarith only [zD],by linarith only [z7,z8],by linarith only [zC],by linarith only [z9],by linarith only [F,K,M,W,Y,z3,zA],by linarith only [zB],zE⟩;linarith only [E,zB,zF]
         · have ⟨_,_,_,_,_,_,zF,_,_,_,_,_,_,_,_⟩:=L1024 h5 ⟨by linarith only [zD],by linarith only [z7,z8],by linarith only [zC],by linarith only [z9],by linarith only [F,K,M,W,Y,z3,zA],by linarith only [zE]⟩;linarith only [E,zE,zF]
set_option maxHeartbeats 0 in
lemma x132{a b c g k} (_c:CycB a b c g k) (_s:BSB0 a) (hne:b≠a) (_0:R988 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c;have ⟨E,_,_⟩:=_s;have ⟨F,_,_,H,I,K,_,M,N,_,O,Q⟩:=_0
 have ⟨S,_,T,_,U,_,V,W⟩:=L1023 h2 ⟨by linarith only [Q],by linarith only [H,I],by linarith only [O],by linarith only [F,K],by linarith only [N],by linarith only [F,M],by linarith only [M,Q]⟩
 by_cases X:c.s8+c.s5≤1
 · have ⟨Y,Z,z0,_,z1,z2⟩:=L1016 h3 ⟨W,V,by linarith only [F,M,S],by linarith only [U],by linarith only [T],X⟩
   by_cases z3:g.s5≤1
   · have ⟨z4,_,z5,z6,_,z7,z8⟩:=L1018 h4 ⟨by linarith only [z2],by linarith only [T,Y],by linarith only [z1],by linarith only [X,Y,z2],by linarith only [U,X,Y,Z,z2],by linarith only [T,Y,z0],z3⟩;have ⟨z9,_,_,_,_,_,_⟩:=L1011 h5 ⟨by linarith only [z8],by linarith only [T,Y,z0,z4],by linarith only [z7,z8],by linarith only [z6,z7,z8],by linarith only [T,Y,z5,z7],by linarith only [X,Y,z2,z5,z8]⟩;linarith only [E,T,Y,z5,z7,z9]
   · have ⟨z4,z5,_,z6,z7,_,z8,z9⟩:=L1019 h4 ⟨by linarith only [z2],by linarith only [T,Y],by linarith only [z1],by linarith only [X,Y,z2],by linarith only [U,X,Y,Z,z2],by linarith only [z3]⟩;have ⟨zA,_,_,_,_,_,_,_⟩:=L1023 h5 ⟨by linarith only [z9],by linarith only [z3,z4],by linarith only [z8],by linarith only [T,Y,z5],by linarith only [z7],by linarith only [T,Y,z6],by linarith only [X,Y,z2,z6,z9]⟩;linarith only [E,T,Y,z6,zA]
 · have ⟨Y,Z,z0,z1,_,z2,z3⟩:=L1025 h3 ⟨W,V,by linarith only [F,M,S],by linarith only [U],by linarith only [X]⟩
   by_cases z4:g.s5≤1
   · have ⟨z5,_,z6,z7,_,z8,z9⟩:=L1015 h4 ⟨by linarith only [z3],by linarith only [X,Y],by linarith only [z2],by linarith only [Z,z3],by linarith only [U,Z,z0,z3],by linarith only [Z,z1],z4⟩;have ⟨zA,_,_,_,_,_⟩:=L1016 h5 ⟨by linarith only [z9],z8,by linarith only [Z,z1,z5],by linarith only [z7],by linarith only [Z,z6],by linarith only [Z,z3,z6,z9]⟩;linarith only [E,Z,z6,zA]
   · have ⟨z5,z6,_,z7,z8,_,z9,zA⟩:=L1017 h4 ⟨by linarith only [z3],by linarith only [X,Y],by linarith only [z2],by linarith only [Z],by linarith only [Z,z3],by linarith only [U,Z,z0,z3],by linarith only [z4]⟩;have ⟨zB,_,_⟩:=_ivk.lin;have ⟨zC,_,_,_,_,_,_,_,_⟩:=L1020 h5 ⟨zB,z9,by linarith only [z4,z5],by linarith only [Z,z6],by linarith only [z8],by linarith only [Z,z7],by linarith only [Z,z3,z7,zA]⟩;linarith only [E,Z,z7,zC]
set_option maxHeartbeats 0 in
lemma x133{a b c g k} (_c:CycB a b c g k) (_s:BSB0 a) (hne:b≠a) (_0:R990 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c;have ⟨E,_,_⟩:=_s;have ⟨F,_,H,I,K,M,N,O,_,Q,S⟩:=_0
 by_cases T:1≤b.s7
 · have ⟨U,V,_,W,_,X,Y⟩:=L1065 h2 ⟨by linarith only [S],by linarith only [I,K],by linarith only [Q],T,by linarith only [H,M,O],by linarith only [F,O,S],by linarith only [M,N]⟩
   by_cases Z:c.s8+c.s5≤1
   · have ⟨z0,z1,z2,_,z3,z4⟩:=L1016 h3 ⟨by linarith only [Y],X,by linarith only [H,M,O,U],by linarith only [W],by linarith only [V],Z⟩
     by_cases z5:g.s5≤1
     · have ⟨z6,z7,z8,_,z9,zA⟩:=L1067 h4 ⟨by linarith only [z4],by linarith only [V,z0],by linarith only [z3],by linarith only [Z,z0,z4],by linarith only [W,z1,z2],by linarith only [V,W,Y,z0,z1,z4],z5⟩;have ⟨zB,_,_,_,_,_⟩:=L1069 h5 ⟨by linarith only [zA],by linarith only [W,z1,z2,z6],by linarith only [z9,zA],by linarith only [V,z0,z7,z8],by linarith only [z8,z9,zA],by linarith only [Z,z0,z4,z7,zA]⟩;linarith only [E,V,z0,z7,z8,zB]
     · have ⟨z6,z7,z8,z9,_,zA,zB⟩:=L1068 h4 ⟨by linarith only [z4],by linarith only [V,z0],by linarith only [z3],by linarith only [Z,z0,z4],by linarith only [W,Z,z0,z1,z4],by linarith only [V,W,Y,z0,z1,z4],by linarith only [z5]⟩;have ⟨zC,_,_,_,_,_,_⟩:=L1065 h5 ⟨by linarith only [zB],by linarith only [z5,z6],by linarith only [zA],by linarith only [W,z1,z7],by linarith only [V,z0,z8,z9],by linarith only [z9,zB],by linarith only [Z,z0,z4,z8,zB]⟩;linarith only [E,V,z0,z8,z9,zC]
   · have ⟨z0,z1,z2,z3,_,z4,z5⟩:=L1025 h3 ⟨by linarith only [Y],X,by linarith only [H,M,O,U],by linarith only [W],by linarith only [Z]⟩
     by_cases z6:g.s5≤1
     · have ⟨z7,z8,z9,_,zA,zB⟩:=L1070 h4 ⟨by linarith only [z5],by linarith only [Z,z0],by linarith only [z4],by linarith only [z1,z5],by linarith only [W,z2,z3],by linarith only [W,Y,z1,z2,z5],z6⟩;have ⟨zC,_,_,_,_,_⟩:=L1016 h5 ⟨by linarith only [zB],zA,by linarith only [W,z2,z3,z7],by linarith only [z9],by linarith only [z1,z8],by linarith only [z1,z5,z8,zB]⟩;linarith only [E,z1,z8,zC]
     · have ⟨z7,z8,z9,zA,_,zB,zC⟩:=L1071 h4 ⟨by linarith only [z5],by linarith only [Z,z0],by linarith only [z4],by linarith only [z1],by linarith only [z1,z5],by linarith only [W,z1,z2,z5],by linarith only [W,Y,z1,z2,z5],by linarith only [z6]⟩;have ⟨zD,_,_⟩:=_ivk.lin;have ⟨zE,_,_,_,_,_,_,_,_⟩:=L1020 h5 ⟨zD,zB,by linarith only [z6,z7],by linarith only [W,z2,z8],by linarith only [zA],by linarith only [z1,z9],by linarith only [z1,z5,z9,zC]⟩;linarith only [E,z1,z9,zE]
 · have ⟨U,V,W,_,X,Y⟩:=L1066 h2 ⟨by linarith only [S,T],by linarith only [I,K],by linarith only [Q],by linarith only [H,M,O],by linarith only [F,O,S,T],by linarith only [M,N,T]⟩
   have ⟨Z,z0,_,z1,z2⟩:=L1072 h3 ⟨by linarith only [Y],X,by linarith only [H,M,O,U],by linarith only [V,W],by linarith only [T,W,Y],by linarith only [V,Y]⟩
   by_cases z3:g.s6+g.s5≤1
   · have ⟨z4,z5,_,z6,z7⟩:=L1073 h4 ⟨by linarith only [z2],by linarith only [V,W,Z],by linarith only [z1],by linarith only [V,W,Z,z0],by linarith only [V,W,Y,Z,z2],z3⟩;have ⟨z8,_,_,_,_⟩:=L1029 h5 ⟨by linarith only [z7],by linarith only [V,W,Z,z0,z4],by linarith only [z6],by linarith only [z6,z7],by linarith only [V,W,Z,z0,z4,z5]⟩;linarith only [E,V,W,Z,z0,z4,z5,z8]
   · have ⟨z4,z5,z6,z7,z8,z9⟩:=L1074 h4 ⟨by linarith only [z2],by linarith only [V,W,Z],by linarith only [z1],by linarith only [V,W,Y,Z,z2],by linarith only [z3]⟩;have ⟨zA,_,_,_,_,_⟩:=L1075 h5 ⟨by linarith only [z9],by linarith only [z3,z4],by linarith only [z8],by linarith only [z1,z7],by linarith only [V,W,Z,z5,z6],by linarith only [z1,z2,z7,z9]⟩;linarith only [E,V,W,Z,z5,z6,zA]
set_option maxHeartbeats 0 in
lemma x135{a b c g k} (_c:CycB a b c g k) (_s:BSB0 a) (hne:b≠a) (_0:R991 a b) (_1:R1040 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_ivg,_⟩:=_c;have ⟨E,F,_⟩:=_s;have ⟨_,_,H,I,_,_,K,M,_,_,_,_,N,_,_⟩:=_0;have ⟨_,_,_,_,_,O,Q,S,_,T,U,V⟩:=_1
 by_cases W:c.s7≤c.s6
 · have ⟨X,Y,_,Z,z0,_,z1,z2⟩:=L1017 h3 ⟨by linarith only [V],by linarith only [O,Q],by linarith only [U],by linarith only [F,I,M,N,S],by linarith only [H,K,M,N,S,V],W,by linarith only [F,I,M,N,T]⟩;have ⟨z3,_,_⟩:=_ivg.lin
   have ⟨z4,z5,z6,_,_,_,z7,z8⟩:=L1044 h4 ⟨z3,z1,by linarith only [F,I,M,N,T,X],by linarith only [H,K,M,N,T,V,X,z2],by linarith only [S,T,V,X,Y,z2],by linarith only [K,M,N,T,V,X,z0,z2],by linarith only [F,I,M,N,S,T,X,Z],by linarith only [H,K,M,N,S,V,Z,z2]⟩
   by_cases z9:k.s5≤1
   · have ⟨zA,_,_,_,_,_⟩:=L1081 h5 ⟨by linarith only [z8],z7,by linarith only [F,I,M,N,S,T,X,Z,z4],by linarith only [H,K,M,N,S,T,V,X,Z,z2,z4,z8],by linarith only [H,K,M,N,S,T,V,X,Z,z0,z2,z4,z5,z8],by linarith only [F,I,M,N,S,T,X,Z,z4,z6],z9⟩;linarith only [E,F,I,M,N,S,T,X,Z,z4,z6,zA]
   · have ⟨zA,_,_,_,_,_,_⟩:=L1082 h5 ⟨by linarith only [z8],z7,by linarith only [F,I,M,N,S,T,X,Z,z4],by linarith only [H,K,M,N,S,T,V,X,Z,z2,z4,z8],by linarith only [H,K,M,N,S,T,V,X,Z,z0,z2,z4,z5,z8],by linarith only [z9]⟩;linarith only [E,z9,zA]
 · have ⟨X,_,Y,Z,_,z0,z1⟩:=L1080 h3 ⟨by linarith only [V],by linarith only [O,Q],by linarith only [U],by linarith only [H,K,M,N,S,V],by linarith only [W],by linarith only [F,I,M,N,T]⟩;have ⟨z2,_,_⟩:=_ivg.lin
   by_cases z3:g.s8≤g.s7
   · have ⟨z4,z5,_,_,z6,z7,z8⟩:=L1083 h4 ⟨z2,z0,by linarith only [F,I,M,N,T,X],z3,by linarith only [Z],by linarith only [H,K,M,N,S,T,V,W,X,Y,z1]⟩
     by_cases z9:k.s7+k.s5≤1
     · have ⟨zA,_,_,_,_⟩:=L1085 h5 ⟨z8,z7,by linarith only [Z,z4],by linarith only [z6],by linarith only [z6,z8],by linarith only [F,I,M,N,T,X,z5],z9⟩;linarith only [E,F,I,M,N,T,X,z5,zA]
     · have ⟨zA,_,_,_,_,_⟩:=L1086 h5 ⟨z8,z7,by linarith only [Z,z4],by linarith only [z6],by linarith only [z6,z8],by linarith only [z9]⟩;linarith only [E,z9,zA]
   · have ⟨z4,z5,_,z6,z7,z8⟩:=L1084 h4 ⟨z2,z0,by linarith only [F,I,M,N,T,X],by linarith only [z3],by linarith only [Z],by linarith only [H,K,M,N,S,T,V,W,X,Y,z1]⟩;have ⟨z9,_,_,_,_⟩:=L1085 h5 ⟨by linarith only [z8],z7,by linarith only [Z,z4],by linarith only [z6],by linarith only [z6,z8],by linarith only [z3,z5],by linarith only [H,K,M,N,S,T,V,W,X,z1,z5,z8]⟩;linarith only [E,z3,z5,z9]
set_option maxHeartbeats 0 in
lemma x134{a b c g k} (_c:CycB a b c g k) (_s:BSB0 a) (hne:b≠a) (_0:R991 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_⟩:=_c;have ⟨E,F,_⟩:=_s;have ⟨_,_,H,I,_,_,K,M,_,N,_,O,Q,S,T⟩:=_0
 by_cases U:b.s8+b.s5≤1
 · have ⟨V,_,W,X,Y⟩:=L1036 h2 ⟨by linarith only [I,S,T],by linarith only [F,M],by linarith only [I,Q],by linarith only [H,K,M,Q],by linarith only [H,K,M,O,Q],by linarith only [F,I,M,N,Q],U⟩
   by_cases Z:c.s7≤c.s6
   · have ⟨z0,z1,_,z2,z3,z4,z5⟩:=L1014 h3 ⟨by linarith only [Y],by linarith only [F,I,M,N,Q,V],by linarith only [X,Y],by linarith only [H,K,M,Q,U,V,X,Y],Z,by linarith only [F,I,M,Q,W]⟩;have ⟨z6,_,z7,z8,z9,zA⟩:=L1043 h4 ⟨by linarith only [z5],by linarith only [F,I,M,Q,W,z0],by linarith only [z4],by linarith only [H,K,M,Q,W,Y,z0,z4],by linarith only [U,V,W,Y,z0,z1,z4,z5],by linarith only [H,K,M,Q,U,V,X,Y,z1,z3,z5],by linarith only [F,I,M,N,Q,V,z1,z2],by linarith only [H,K,M,Q,U,V,Y,z2,z5]⟩;have ⟨zB,_,_,_,_⟩:=L1077 h5 ⟨by linarith only [zA],z9,by linarith only [F,I,M,N,Q,V,z1,z2,z6],by linarith only [H,K,M,Q,U,V,Y,z1,z2,z5,z6,zA],by linarith only [H,K,M,Q,U,V,W,Y,z0,z1,z2,z5,z6,z8,zA],by linarith only [F,I,M,N,Q,V,z1,z2,z6,z7],by linarith only [H,K,M,Q,U,V,Y,z1,z5,z7,zA]⟩;linarith only [E,F,I,M,N,Q,V,z1,z2,z6,z7,zB]
   · have ⟨z0,z1,z2,z3,z4,z5⟩:=L1076 h3 ⟨by linarith only [Y],by linarith only [F,I,M,N,Q,V],by linarith only [X,Y],by linarith only [H,K,M,Q,U,V,X,Y],by linarith only [Z],by linarith only [F,I,M,Q,W]⟩;have ⟨z6,z7,_,z8,z9⟩:=L1078 h4 ⟨by linarith only [z5],by linarith only [F,I,M,Q,W,z0],by linarith only [z4],by linarith only [F,I,M,Q,W,z0,z4,z5],by linarith only [X,Z,z1,z3],by linarith only [H,K,M,Q,U,V,W,Y,Z,z0,z2,z4,z5]⟩;have ⟨zA,_,_,_,_⟩:=L1079 h5 ⟨by linarith only [z9],z8,by linarith only [X,Z,z1,z3,z6],by linarith only [F,I,M,Q,W,z0,z4,z5,z7],by linarith only [H,K,M,Q,U,V,W,Y,Z,z0,z4,z7,z9]⟩;linarith only [E,F,I,M,Q,W,z0,z4,z5,z7,zA]
 · have _1:=L1040 h2 ⟨by linarith only [I,S,T],by linarith only [F,M],by linarith only [I,Q],by linarith only [H,K,M,Q],by linarith only [H,K,M,O,Q],by linarith only [U]⟩;exact x135 _c _s hne _0 _1
set_option maxHeartbeats 0 in
lemma x136{a b c g k} (_c:CycB a b c g k) (_s:BSB0 a) (hne:b≠a) (_0:R992 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_ivc,_,_ivk⟩:=_c;have ⟨E,_,_⟩:=_s;have ⟨_,F,H,_,_,I,K,M,_,N,_,O,Q,S,T⟩:=_0
 by_cases U:b.s5≤1
 · have ⟨V,_,W,X,_,Y,Z⟩:=L1038 h2 ⟨by linarith only [H,S,T],by linarith only [I,K],by linarith only [H,Q],by linarith only [F,M,Q],by linarith only [F,N,O],by linarith only [H,M,N,Q],U⟩
   have ⟨z0,z1,_,z2,_,z3,z4⟩:=L1025 h3 ⟨by linarith only [Z],Y,by linarith only [H,M,N,Q,V],by linarith only [X],by linarith only [H,M,Q,W]⟩
   by_cases z5:g.s7≤g.s6
   · by_cases z6:g.s5≤1
     · have ⟨z7,_,z8,z9,_,zA,zB⟩:=L1015 h4 ⟨by linarith only [z4],by linarith only [H,M,Q,W,z0],by linarith only [z3],by linarith only [z1,z4],z5,by linarith only [z1,z2],z6⟩;have ⟨zC,_,_,_,_,_⟩:=L1016 h5 ⟨by linarith only [zB],zA,by linarith only [z1,z2,z7],by linarith only [z9],by linarith only [z1,z8],by linarith only [z1,z4,z8,zB]⟩;linarith only [E,z1,z8,zC]
     · have ⟨z7,z8,_,z9,zA,_,zB,zC⟩:=L1017 h4 ⟨by linarith only [z4],by linarith only [H,M,Q,W,z0],by linarith only [z3],by linarith only [z1],by linarith only [z1,z4],z5,by linarith only [z6]⟩;have ⟨zD,_,_⟩:=_ivk.lin;have ⟨zE,_,_,_,_,_,_,_,_⟩:=L1020 h5 ⟨zD,zB,by linarith only [z6,z7],by linarith only [z1,z8],by linarith only [zA],by linarith only [z1,z9],by linarith only [z1,z4,z9,zC]⟩;linarith only [E,z1,z9,zE]
   · by_cases z6:g.s6+g.s5≤1
     · have ⟨z7,z8,z9,_,zA,zB⟩:=L1087 h4 ⟨by linarith only [z4],by linarith only [H,M,Q,W,z0],by linarith only [z3],by linarith only [z1,z2],by linarith only [z1,z4],by linarith only [z5],z6⟩;have ⟨zC,_,_,_,_⟩:=L1088 h5 ⟨by linarith only [zB],zA,by linarith only [z1,z2,z7],by linarith only [z9],by linarith only [z1,z4,z5,z8,zB]⟩;linarith only [E,z9,zC]
     · have ⟨z7,_,z8,z9,zA,zB,zC⟩:=L1080 h4 ⟨by linarith only [z4],by linarith only [H,M,Q,W,z0],by linarith only [z3],by linarith only [z1,z4],by linarith only [z5],by linarith only [z6]⟩;have ⟨zD,_,_⟩:=_ivk.lin;have ⟨zE,_,_,_,_,_,_⟩:=L1089 h5 ⟨zD,zB,by linarith only [z6,z7],by linarith only [H,M,Q,W,z0,z3,zA],by linarith only [z9],by linarith only [F,M,Q,W,Z,z0,z1,z3,z4,z5,z8,zA,zC]⟩;linarith only [E,z9,zE]
 · have ⟨V,W,_,X,Y,_,Z,_⟩:=L1046 h2 ⟨by linarith only [H,S,T],by linarith only [I,K],by linarith only [H,Q],by linarith only [H,M,Q],by linarith only [F,M,Q],by linarith only [F,M,O,Q],by linarith only [U]⟩;have ⟨z0,_,_⟩:=_ivc.lin
   have ⟨z1,z2,_,z3,_,z4,_,_,z5,z6⟩:=L1026 h3 ⟨z0,Z,by linarith only [U,V],by linarith only [H,M,Q,W],by linarith only [Y],by linarith only [H,M,Q,X]⟩
   by_cases z7:g.s5≤1
   · have ⟨z8,_,z9,_,zA,_,_,zB,zC⟩:=L1020 h4 ⟨z6,z5,by linarith only [H,M,Q,X,z1],by linarith only [z2],by linarith only [z4],by linarith only [z3],z7⟩
     by_cases zD:k.s5≤1
     · have ⟨zE,_,_,_,_,_,_⟩:=L1021 h5 ⟨zC,zB,by linarith only [z3,z8],by linarith only [zA],by linarith only [z9],zD⟩;linarith only [E,z9,zE]
     · have ⟨zE,_,_,_,_,_,_,_⟩:=L1022 h5 ⟨zC,zB,by linarith only [z3,z8],by linarith only [zA],by linarith only [zD]⟩;linarith only [E,zD,zE]
   · have ⟨z8,z9,_,zA,_,zB,_,_,zC,zD⟩:=L1026 h4 ⟨z6,z5,by linarith only [H,M,Q,X,z1],by linarith only [z2],by linarith only [z4],by linarith only [z7]⟩
     by_cases zE:k.s5≤1
     · have ⟨zF,_,_,_,_,_,_,_,_⟩:=L1020 h5 ⟨zD,zC,by linarith only [z7,z8],by linarith only [z9],by linarith only [zB],by linarith only [zA],zE⟩;linarith only [E,zA,zF]
     · have ⟨zF,_,_,_,_,_,_,_,_,_⟩:=L1026 h5 ⟨zD,zC,by linarith only [z7,z8],by linarith only [z9],by linarith only [zB],by linarith only [zE]⟩;linarith only [E,zE,zF]
set_option maxHeartbeats 0 in
lemma x137{a b c g k} (_c:CycB a b c g k) (_s:BSB0 a) (hne:b≠a) (_0:R993 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_⟩:=_c;have ⟨E,F,_⟩:=_s;have ⟨_,_,H,I,_,K,M,_,_,N,O,Q,S⟩:=_0
 by_cases T:b.s8+b.s7+b.s5≤1
 · have ⟨U,V,W,X⟩:=L1032 h2 ⟨by linarith only [I,Q,S],by linarith only [F,M],by linarith only [I,O],by linarith only [F,H,M,N],T⟩;have ⟨Y,Z,z0,z1⟩:=L1062 h3 ⟨by linarith only [X],by linarith only [F,H,M,N,U],by linarith only [W,X],by linarith only [F,M,N,O,U,V],by linarith only [I,K,M,N,O,T,U,W,X],by linarith only [H,O,S,V,X]⟩;have ⟨z2,z3,z4,z5⟩:=L1063 h4 ⟨by linarith only [z1],by linarith only [F,M,N,O,U,V,Y],by linarith only [z0],by linarith only [I,K,M,N,T,U,V,X,Y,z0],by linarith only [F,M,N,O,U,V,W,Y,Z,z0],by linarith only [W,X,Z,z1]⟩;have ⟨z6,_,_,_⟩:=L1064 h5 ⟨by linarith only [z5],by linarith only [F,M,N,O,U,V,W,Y,Z,z0,z2],by linarith only [z4],by linarith only [z4,z5],by linarith only [F,M,N,O,U,V,W,Y,Z,z0,z2,z3],by linarith only [I,K,M,N,T,U,V,W,X,Y,Z,z0,z1,z2,z5],by linarith only [z1,z3,z5]⟩;linarith only [E,F,M,N,O,U,V,W,Y,Z,z0,z2,z3,z6]
 · by_cases U:b.s8+b.s5≤1
   · have ⟨V,W,X,Y,Z⟩:=L1033 h2 ⟨by linarith only [I,Q,S],by linarith only [F,M],by linarith only [H,O,S],by linarith only [T],U⟩;have ⟨z0,z1,z2,z3⟩:=L1035 h3 ⟨by linarith only [Z],by linarith only [T,V],by linarith only [Y],by linarith only [H,O,S,U,V,Y],by linarith only [F,H,M,N,W,X],by linarith only [I,K,M,N,O,T,V,W,Y,Z],by linarith only [H,O,S,X,Z]⟩;have ⟨z4,z5,z6,z7,z8⟩:=L1059 h4 ⟨by linarith only [z3],by linarith only [F,H,M,N,W,X,z0],by linarith only [z2,z3],by linarith only [I,K,M,N,W,X,Z,z0,z2,z3],by linarith only [T,V,Y,z1]⟩;have ⟨z9,_,_,_,_⟩:=L1078 h5 ⟨by linarith only [z8],by linarith only [T,V,Y,z1,z4],by linarith only [z7],by linarith only [T,V,Y,z1,z4,z7,z8],by linarith only [F,H,M,N,W,X,z0,z2,z5,z6],by linarith only [H,O,S,U,V,Y,z1,z3,z4,z7,z8]⟩;linarith only [E,F,H,M,N,W,X,z0,z2,z5,z6,z9]
   · have ⟨V,W,X,Y,Z,z0⟩:=L1034 h2 ⟨by linarith only [I,Q,S],by linarith only [F,M],by linarith only [I,O],by linarith only [H,O,S],by linarith only [U]⟩
     have ⟨z1,z2,z3,_,z4,z5⟩:=L1060 h3 ⟨by linarith only [z0],by linarith only [U,V],by linarith only [Z],by linarith only [H,O,S,W,Z],by linarith only [F,H,M,N,X,Y],by linarith only [I,K,M,N,O,W,X,Z,z0],by linarith only [H,O,S,Y,z0]⟩
     have ⟨z6,z7,z8,_,z9,zA⟩:=L1061 h4 ⟨by linarith only [z5],z4,by linarith only [F,H,M,N,X,Y,z1],by linarith only [z3],by linarith only [z3,z5],by linarith only [I,O,W,Z,z2]⟩
     by_cases zB:k.s6+k.s5≤1
     · have ⟨zC,_,_,_,_⟩:=L1090 h5 ⟨by linarith only [zA],by linarith only [I,O,W,Z,z2,z6],by linarith only [z9],by linarith only [z3,z7,z8],by linarith only [z3,z5,z7,zA],zB⟩;linarith only [E,z3,z7,z8,zC]
     · have ⟨zC,_,_,_,_,_⟩:=L1091 h5 ⟨by linarith only [zA],by linarith only [I,O,W,Z,z2,z6],by linarith only [z9],by linarith only [z3,z7],by linarith only [z3,z5,z7,zA],by linarith only [zB]⟩;linarith only [E,zB,zC]
set_option maxHeartbeats 0 in
lemma x138{a b c g k} (_c:CycB a b c g k) (_s:BSB0 a) (hne:b≠a) (_0:R994 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_ivc,_ivg,_ivk⟩:=_c;have ⟨E,_,_⟩:=_s;have ⟨F,H,I,_,K,M,N,_,_,O,Q,S,T⟩:=_0
 by_cases U:b.s7+b.s5≤1
 · have ⟨V,W,X,_,Y,Z⟩:=L1092 h2 ⟨by linarith only [I,S,T],by linarith only [K,M],by linarith only [I,Q],by linarith only [F,H,N,O],U⟩
   have ⟨z0,z1,_,z2,z3,z4⟩:=L1095 h3 ⟨by linarith only [Z],Y,by linarith only [F,H,N,O,V],by linarith only [I,N,O,Q,U,V,Z],by linarith only [I,Q,W,X]⟩
   by_cases z5:g.s8+g.s6+g.s5≤2
   · have ⟨z6,z7,z8,z9⟩:=L1096 h4 ⟨by linarith only [z4],by linarith only [I,Q,W,X,z0],by linarith only [z3],by linarith only [F,H,N,O,V,Z,z1,z2],z5⟩;have ⟨zA,_,_,_,_⟩:=L1099 h5 ⟨by linarith only [z9],z8,by linarith only [F,H,N,O,V,Z,z1,z2,z6],by linarith only [I,Q,W,X,z0,z7],by linarith only [I,N,O,Q,U,V,W,X,Z,z0,z1,z2,z3,z5,z6,z9]⟩;linarith only [F,H,N,O,V,Z,z1,z2,z6,zA]
   · by_cases z6:g.s6+g.s5≤1
     · have ⟨z7,z8,_,z9,zA⟩:=L1097 h4 ⟨by linarith only [z4],by linarith only [I,Q,W,X,z0],by linarith only [z3],by linarith only [H,Q,T,W,X,Z,z0,z3],by linarith only [F,H,N,O,Q,T,V,W,X,Z,z0,z1,z3],by linarith only [z5],z6⟩;have ⟨zB,_,_,_,_⟩:=L1079 h5 ⟨by linarith only [zA],z9,by linarith only [z5,z7],by linarith only [F,H,N,O,Q,T,V,W,X,Z,z0,z1,z2,z3,z8],by linarith only [I,N,O,Q,U,V,W,X,Z,z0,z1,z2,z3,z8,zA]⟩;linarith only [F,H,N,O,Q,T,V,W,X,Z,z0,z1,z2,z3,z8,zB]
     · have ⟨z7,z8,z9,_,zA,zB⟩:=L1098 h4 ⟨by linarith only [z4],by linarith only [I,Q,W,X,z0],by linarith only [z3],by linarith only [H,Q,T,W,X,Z,z0,z3],by linarith only [F,H,N,O,Q,T,V,W,X,Z,z0,z1,z3],by linarith only [z6]⟩;have ⟨zC,_,_,_,_,_,_⟩:=L1100 h5 ⟨by linarith only [zB],zA,by linarith only [z6,z7],by linarith only [I,Q,W,X,z0,z3,z8],by linarith only [F,H,N,O,Q,T,V,W,X,Z,z0,z1,z2,z3,z9],by linarith only [I,N,O,Q,U,V,W,X,Z,z0,z1,z2,z3,z9,zB]⟩;linarith only [F,H,N,O,Q,T,V,W,X,Z,z0,z1,z2,z3,z9,zC]
 · by_cases V:b.s5≤1
   · have ⟨W,X,Y,Z,_,z0,z1⟩:=L1093 h2 ⟨by linarith only [I,S,T],by linarith only [K,M],by linarith only [I,Q],by linarith only [H,Q,T],by linarith only [F,H,N,Q,T],by linarith only [U],V⟩
     have ⟨z2,z3,z4,_,z5,z6⟩:=L1061 h3 ⟨by linarith only [z1],z0,by linarith only [U,W],by linarith only [F,H,N,O,Q,T,X],by linarith only [I,N,O,Q,X,z1],by linarith only [I,Q,Y,Z]⟩
     by_cases z7:g.s6+g.s5≤1
     · have ⟨z8,z9,_,zA,zB⟩:=L1090 h4 ⟨by linarith only [z6],by linarith only [I,Q,Y,Z,z2],by linarith only [z5],by linarith only [F,H,N,O,Q,T,X,z3,z4],by linarith only [I,N,O,Q,X,z1,z3,z6],z7⟩;have ⟨zC,_,_,_,_⟩:=L1088 h5 ⟨by linarith only [zB],zA,by linarith only [F,H,N,O,Q,T,X,z3,z4,z8],by linarith only [z9],by linarith only [zB]⟩;linarith only [E,z9,zC]
     · have ⟨z8,_,z9,zA,zB,zC⟩:=L1091 h4 ⟨by linarith only [z6],by linarith only [I,Q,Y,Z,z2],by linarith only [z5],by linarith only [F,H,N,O,Q,T,X,z3],by linarith only [I,N,O,Q,X,z1,z3,z6],by linarith only [z7]⟩;have ⟨zD,_,_⟩:=_ivk.lin;have ⟨zE,_,_,_,_,_,_⟩:=L1089 h5 ⟨zD,zB,by linarith only [z7,z8],by linarith only [I,Q,Y,Z,z2,z5,zA],by linarith only [z9],by linarith only [H,Q,T,Y,Z,z1,z2,z5,zA,zC]⟩;linarith only [E,z9,zE]
   · have ⟨W,X,Y,Z,z0,_,z1,z2⟩:=L1094 h2 ⟨by linarith only [I,S,T],by linarith only [K,M],by linarith only [I,Q],by linarith only [H,Q,T],by linarith only [F,H,N,Q,T],by linarith only [V]⟩;have ⟨z3,_,_⟩:=_ivc.lin
     have ⟨z4,z5,z6,_,z7,_,_,z8,z9⟩:=L1101 h3 ⟨z3,z1,by linarith only [V,W],by linarith only [I,Q,X],by linarith only [F,H,N,O,Q,T,Y],by linarith only [I,N,O,Q,Y,z2],by linarith only [I,Q,Z,z0]⟩;have ⟨zA,_,_⟩:=_ivg.lin
     by_cases zB:g.s5≤1
     · have ⟨zC,zD,_,zE,_,_,zF,zG⟩:=L1102 h4 ⟨zA,z8,by linarith only [I,Q,Z,z0,z4],by linarith only [F,H,N,O,Q,T,Y,z5],by linarith only [z6,z7],by linarith only [z7,z9],zB⟩
       by_cases zH:k.s5≤1
       · have ⟨zI,_,_,_,_,_⟩:=L1103 h5 ⟨by linarith only [zG],zF,by linarith only [z6,z7,zC],by linarith only [zD,zE],by linarith only [zE,zG],zH⟩;linarith only [E,zD,zE,zI]
       · have ⟨zI,_,_,_,_,_,_⟩:=L1104 h5 ⟨by linarith only [zG],zF,by linarith only [z6,z7,zC],by linarith only [zE],by linarith only [zE,zG],by linarith only [zH]⟩;linarith only [E,zH,zI]
     · have ⟨zC,zD,zE,_,zF,_,_,zG,zH⟩:=L1101 h4 ⟨zA,z8,by linarith only [I,Q,Z,z0,z4],by linarith only [F,H,N,O,Q,T,Y,z5],by linarith only [z7],by linarith only [z7,z9],by linarith only [zB]⟩;have ⟨zI,_,_⟩:=_ivk.lin
       by_cases zJ:k.s5≤1
       · have ⟨zK,_,_,_,_,_,_,_⟩:=L1102 h5 ⟨zI,zG,by linarith only [zB,zC],by linarith only [z7,zD],by linarith only [zE,zF],by linarith only [zF,zH],zJ⟩;linarith only [E,zE,zF,zK]
       · have ⟨zK,_,_,_,_,_,_,_,_⟩:=L1101 h5 ⟨zI,zG,by linarith only [zB,zC],by linarith only [z7,zD],by linarith only [zF],by linarith only [zF,zH],by linarith only [zJ]⟩;linarith only [E,zJ,zK]
set_option maxHeartbeats 0 in
lemma x139{a b c g k} (_c:CycB a b c g k) (_s:BSB0 a) (hne:b≠a) (_0:R996 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c;have ⟨E,_,_⟩:=_s;have ⟨F,H,I,_,K,M,N,_,O,_,Q,S,T⟩:=_0
 by_cases U:b.s7≤b.s6+1
 · have ⟨V,_,W,X,_,Y,Z⟩:=L1038 h2 ⟨by linarith only [I,S,T],by linarith only [K,M],by linarith only [I,Q],by linarith only [H,N,Q],by linarith only [F,I,N,O,Q,U],by linarith only [F,I,N,O,Q],by linarith only [O,T]⟩
   have ⟨z0,z1,_,z2,_,z3,z4⟩:=L1025 h3 ⟨by linarith only [Z],Y,by linarith only [F,I,N,O,Q,V],by linarith only [X],by linarith only [F,I,N,Q,W]⟩
   by_cases z5:g.s7≤g.s6
   · by_cases z6:g.s5≤1
     · have ⟨z7,_,z8,z9,_,zA,zB⟩:=L1015 h4 ⟨by linarith only [z4],by linarith only [F,I,N,Q,W,z0],by linarith only [z3],by linarith only [z1,z4],z5,by linarith only [z1,z2],z6⟩;have ⟨zC,_,_,_,_,_⟩:=L1016 h5 ⟨by linarith only [zB],zA,by linarith only [z1,z2,z7],by linarith only [z9],by linarith only [z1,z8],by linarith only [z1,z4,z8,zB]⟩;linarith only [E,z1,z8,zC]
     · have ⟨z7,z8,_,z9,zA,_,zB,zC⟩:=L1017 h4 ⟨by linarith only [z4],by linarith only [F,I,N,Q,W,z0],by linarith only [z3],by linarith only [z1],by linarith only [z1,z4],z5,by linarith only [z6]⟩;have ⟨zD,_,_⟩:=_ivk.lin;have ⟨zE,_,_,_,_,_,_,_,_⟩:=L1020 h5 ⟨zD,zB,by linarith only [z6,z7],by linarith only [z1,z8],by linarith only [zA],by linarith only [z1,z9],by linarith only [z1,z4,z9,zC]⟩;linarith only [E,z1,z9,zE]
   · by_cases z6:g.s6+g.s5≤1
     · have ⟨z7,z8,z9,_,zA,zB⟩:=L1087 h4 ⟨by linarith only [z4],by linarith only [F,I,N,Q,W,z0],by linarith only [z3],by linarith only [z1,z2],by linarith only [z1,z4],by linarith only [z5],z6⟩;have ⟨zC,_,_,_,_⟩:=L1088 h5 ⟨by linarith only [zB],zA,by linarith only [z1,z2,z7],by linarith only [z9],by linarith only [z1,z4,z5,z8,zB]⟩;linarith only [E,z9,zC]
     · have ⟨z7,_,z8,z9,zA,zB,zC⟩:=L1080 h4 ⟨by linarith only [z4],by linarith only [F,I,N,Q,W,z0],by linarith only [z3],by linarith only [z1,z4],by linarith only [z5],by linarith only [z6]⟩;have ⟨zD,_,_⟩:=_ivk.lin;have ⟨zE,_,_,_,_,_,_⟩:=L1089 h5 ⟨zD,zB,by linarith only [z6,z7],by linarith only [F,I,N,Q,W,z0,z3,zA],by linarith only [z9],by linarith only [H,N,Q,W,Z,z0,z1,z3,z4,z5,z8,zA,zC]⟩;linarith only [E,z9,zE]
 · have ⟨V,W,X,_,Y,Z⟩:=L1107 h2 ⟨by linarith only [I,S,T],by linarith only [K,M],by linarith only [I,Q],by linarith only [H,N,Q],by linarith only [F,I,N,O,Q],by linarith only [H,N,O,Q,T,U]⟩
   have ⟨z0,z1,_,z2,z3,z4⟩:=L1055 h3 ⟨by linarith only [Z],Y,by linarith only [F,I,N,O,Q,V],by linarith only [W],by linarith only [H,N,Q,U,W,Z]⟩
   by_cases z5:g.s6+g.s5≤1
   · have ⟨z6,z7,_,z8,z9⟩:=L1108 h4 ⟨by linarith only [z4],by linarith only [W,z0],by linarith only [z3],by linarith only [F,I,N,O,Q,V,X,Z,z1,z3,z4],z5⟩;have ⟨zA,_,_,_,_⟩:=L1110 h5 ⟨by linarith only [z9],by linarith only [F,I,N,O,Q,V,X,z1,z3,z6],by linarith only [z8],by linarith only [z8,z9],by linarith only [F,I,N,O,Q,V,W,X,z0,z1,z2,z6,z7]⟩;linarith only [F,I,N,O,Q,V,W,X,z0,z1,z2,z6,z7,zA]
   · by_cases z6:g.s5≤1
     · have ⟨z7,z8,z9,zA,zB,zC⟩:=L1069 h4 ⟨by linarith only [z4],by linarith only [W,z0],by linarith only [Z,z3,z4],by linarith only [z5],by linarith only [H,N,O,Q,T,V,X,z1,z3,z4],z6⟩;have ⟨zD,_,_,_,_,_⟩:=L1037 h5 ⟨by linarith only [zC],by linarith only [z5,z7],by linarith only [zB,zC],by linarith only [H,N,O,Q,T,V,X,z1,z4,z6,z7,zB,zC],by linarith only [H,N,O,Q,T,V,X,z1,z3,z4,z6,z7,zA,zC],by linarith only [Z,z3,z4,z5,z7,zA,zC],by linarith only [W,z0,z2,z8,z9]⟩;linarith only [E,W,z0,z2,z8,z9,zD]
     · have ⟨z7,z8,z9,zA,zB,zC,zD⟩:=L1109 h4 ⟨by linarith only [z4],by linarith only [W,z0],by linarith only [z3],by linarith only [Z,z3,z4],by linarith only [F,I,N,O,Q,V,X,Z,z1,z3,z4],by linarith only [H,N,O,Q,T,V,X,z1,z3,z4],by linarith only [z6]⟩;have ⟨zE,_,_,_,_,_,_⟩:=L1071 h5 ⟨by linarith only [zD],by linarith only [z6,z7],by linarith only [zC],by linarith only [F,I,N,O,Q,V,X,z1,z8],by linarith only [H,N,O,Q,T,V,X,z1,z4,z8,zD],by linarith only [H,N,O,Q,T,V,X,z1,z3,z4,z8,zB,zD],by linarith only [F,I,N,O,Q,V,X,Z,z1,z3,z4,z8,zB,zD],by linarith only [W,z0,z2,z9,zA]⟩;linarith only [E,W,z0,z2,z9,zA,zE]
set_option maxHeartbeats 0 in
lemma x141{a b c g k} (_c:CycB a b c g k) (_s:BSB0 a) (hne:b≠a) (_0:R999 a b) (_1:R1040 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_ivg,_⟩:=_c;have ⟨E,F,_⟩:=_s;have ⟨_,_,_,_,H,I,_,K,_,M,_⟩:=_0;have ⟨_,_,_,_,_,_,N,O,_,Q,S,T⟩:=_1
 by_cases U:c.s7≤c.s6
 · have ⟨V,W,_,X,Y,_,Z,z0⟩:=L1017 h3 ⟨by linarith only [T],by linarith only [K,N],by linarith only [S],by linarith only [F,I,M,O],by linarith only [H,I,M,O,T],U,by linarith only [F,I,M,Q]⟩;have ⟨z1,_,_⟩:=_ivg.lin
   have ⟨z2,z3,z4,_,_,_,z5,z6⟩:=L1044 h4 ⟨z1,Z,by linarith only [F,I,M,Q,V],by linarith only [H,I,M,Q,T,V,z0],by linarith only [O,Q,T,V,W,z0],by linarith only [H,I,M,Q,T,V,Y,z0],by linarith only [F,I,M,O,Q,V,X],by linarith only [H,I,M,O,T,X,z0]⟩
   by_cases z7:k.s5≤1
   · have ⟨z8,_,_,_,_,_⟩:=L1081 h5 ⟨by linarith only [z6],z5,by linarith only [F,I,M,O,Q,V,X,z2],by linarith only [H,I,M,O,Q,T,V,X,z0,z2,z6],by linarith only [H,I,M,O,Q,T,V,X,Y,z0,z2,z3,z6],by linarith only [F,I,M,O,Q,V,X,z2,z4],z7⟩;linarith only [E,F,I,M,O,Q,V,X,z2,z4,z8]
   · have ⟨z8,_,_,_,_,_,_⟩:=L1082 h5 ⟨by linarith only [z6],z5,by linarith only [F,I,M,O,Q,V,X,z2],by linarith only [H,I,M,O,Q,T,V,X,z0,z2,z6],by linarith only [H,I,M,O,Q,T,V,X,Y,z0,z2,z3,z6],by linarith only [z7]⟩;linarith only [E,z7,z8]
 · have ⟨V,_,W,X,_,Y,Z⟩:=L1080 h3 ⟨by linarith only [T],by linarith only [K,N],by linarith only [S],by linarith only [H,I,M,O,T],by linarith only [U],by linarith only [F,I,M,Q]⟩;have ⟨z0,_,_⟩:=_ivg.lin
   by_cases z1:g.s8≤g.s7
   · have ⟨z2,z3,_,_,z4,z5,z6⟩:=L1083 h4 ⟨z0,Y,by linarith only [F,I,M,Q,V],z1,by linarith only [X],by linarith only [H,I,M,O,Q,T,U,V,W,Z]⟩
     by_cases z7:k.s7+k.s5≤1
     · have ⟨z8,_,_,_,_⟩:=L1085 h5 ⟨z6,z5,by linarith only [X,z2],by linarith only [z4],by linarith only [z4,z6],by linarith only [F,I,M,Q,V,z3],z7⟩;linarith only [E,F,I,M,Q,V,z3,z8]
     · have ⟨z8,_,_,_,_,_⟩:=L1086 h5 ⟨z6,z5,by linarith only [X,z2],by linarith only [z4],by linarith only [z4,z6],by linarith only [z7]⟩;linarith only [E,z7,z8]
   · have ⟨z2,z3,_,z4,z5,z6⟩:=L1084 h4 ⟨z0,Y,by linarith only [F,I,M,Q,V],by linarith only [z1],by linarith only [X],by linarith only [H,I,M,O,Q,T,U,V,W,Z]⟩;have ⟨z7,_,_,_,_⟩:=L1085 h5 ⟨by linarith only [z6],z5,by linarith only [X,z2],by linarith only [z4],by linarith only [z4,z6],by linarith only [z1,z3],by linarith only [H,I,M,O,Q,T,U,V,Z,z3,z6]⟩;linarith only [E,z1,z3,z7]
set_option maxHeartbeats 0 in
lemma x140{a b c g k} (_c:CycB a b c g k) (_s:BSB0 a) (hne:b≠a) (_0:R999 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_⟩:=_c;have ⟨E,F,_⟩:=_s;have ⟨_,_,_,_,H,I,_,K,_,M,N⟩:=_0
 by_cases O:b.s7≤b.s6+1
 · have _1:=L1040 h2 ⟨by linarith only [N],by linarith only [F,I],by linarith only [M],by linarith only [H,I,M],O,by linarith only [K]⟩;exact x141 _c _s hne _0 _1
 · have ⟨Q,S,T,U,V⟩:=L1122 h2 ⟨by linarith only [N],by linarith only [F,I],by linarith only [M],by linarith only [H,I,M],by linarith only [O],by linarith only [K]⟩
   have ⟨W,X,Y,_,Z,z0⟩:=L1066 h3 ⟨by linarith only [V],by linarith only [K,Q],by linarith only [U],by linarith only [F,I,M,S,T],by linarith only [H,I,M,S,V],by linarith only [H,I,M,O,T,V]⟩
   have ⟨z1,z2,_,z3,z4⟩:=L1072 h4 ⟨by linarith only [z0],Z,by linarith only [F,I,M,S,T,W],by linarith only [X,Y],by linarith only [V,Y,z0],by linarith only [X,z0]⟩
   by_cases z5:k.s6+k.s5≤1
   · have ⟨z6,_,_,_,_⟩:=L1073 h5 ⟨by linarith only [z4],by linarith only [X,Y,z1],by linarith only [z3],by linarith only [X,Y,z1,z2],by linarith only [X,Y,z0,z1,z4],z5⟩;linarith only [E,X,Y,z1,z2,z6]
   · have ⟨z6,_,_,_,_,_⟩:=L1074 h5 ⟨by linarith only [z4],by linarith only [X,Y,z1],by linarith only [z3],by linarith only [X,Y,z0,z1,z4],by linarith only [z5]⟩;linarith only [E,z5,z6]
set_option maxHeartbeats 0 in
lemma x143{a b c g k} (_c:CycB a b c g k) (_s:BSB0 a) (hne:b≠a) (_0:R1000 a b) (_1:R1123 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_ivc,_,_⟩:=_c;have ⟨E,_,_⟩:=_s;have ⟨_,_,_,_,_,F,_,H,_,I,_⟩:=_0;have ⟨_,_,_,_,K,_,M,N,O,Q,_,S,T⟩:=_1;have ⟨U,_,_⟩:=_ivc.lin
 by_cases V:1≤c.s7
 · have ⟨W,X,Y,_,Z,_,_,z0,z1⟩:=L1020 h3 ⟨U,S,by linarith only [H,M],V,by linarith only [K,N],by linarith only [O],by linarith only [F,I,K,O,T]⟩
   by_cases z2:g.s5≤1
   · have ⟨z3,z4,z5,_,_,z6,z7⟩:=L1021 h4 ⟨z1,z0,by linarith only [O,W],by linarith only [K,N,Q,X],by linarith only [Y],z2⟩
     by_cases z8:k.s5≤1
     · have ⟨z9,_,_,_,_,_,_⟩:=L1125 h5 ⟨by linarith only [z7],by linarith only [Y,z3],by linarith only [z6],by linarith only [K,N,Q,X,Z,z4,z5],by linarith only [F,I,N,Q,X,Z,z4,z7],z8⟩;linarith only [E,K,N,Q,X,Z,z4,z5,z9]
     · have ⟨z9,_,_,_,_,_,_,_⟩:=L1126 h5 ⟨by linarith only [z7],by linarith only [Y,z3],by linarith only [z6],by linarith only [K,N,Q,X,Z,z4],by linarith only [F,I,N,Q,X,Z,z4,z7],by linarith only [z8]⟩;linarith only [E,z8,z9]
   · have ⟨z3,z4,z5,z6,_,_,z7,z8⟩:=L1022 h4 ⟨z1,z0,by linarith only [O,W],by linarith only [K,N,Q,X],by linarith only [z2]⟩
     by_cases z9:k.s5≤1
     · have ⟨zA,_,_,_,_,_,_⟩:=L1065 h5 ⟨by linarith only [z8],by linarith only [z2,z3],by linarith only [z7],by linarith only [z4],by linarith only [K,N,Q,X,Z,z5,z6],by linarith only [F,I,N,Q,X,Z,z5,z8],z9⟩;linarith only [E,K,N,Q,X,Z,z5,z6,zA]
     · have ⟨zA,_,_,_,_,_,_,_⟩:=L1127 h5 ⟨by linarith only [z8],by linarith only [z2,z3],by linarith only [z7],by linarith only [z4],by linarith only [K,N,Q,X,Z,z5],by linarith only [F,I,N,Q,X,Z,z5,z8],by linarith only [z9]⟩;linarith only [E,z9,zA]
 · have ⟨W,X,Y,Z,_,_,z0,z1⟩:=L1124 h3 ⟨by linarith only [T,V],S,by linarith only [H,M],by linarith only [K,N],by linarith only [O],by linarith only [F,I,K,O,T,V]⟩
   have ⟨z2,z3,_,_,z4,z5⟩:=L1103 h4 ⟨by linarith only [z1],z0,by linarith only [O,W],by linarith only [K,N,Q,X,Y],by linarith only [F,I,N,Q,V,X,Z],by linarith only [Y,z1]⟩
   by_cases z6:k.s6+k.s5≤1
   · have ⟨z7,_,_,_,_,_⟩:=L1128 h5 ⟨by linarith only [z5],by linarith only [K,N,Q,X,Y,z2],by linarith only [z4],by linarith only [z3],z6⟩;linarith only [E,z3,z7]
   · have ⟨z7,_,_,_,_,_,_⟩:=L1129 h5 ⟨by linarith only [z5],by linarith only [K,N,Q,X,Y,z2],by linarith only [z4],by linarith only [z6]⟩;linarith only [E,z6,z7]
set_option maxHeartbeats 0 in
lemma x142{a b c g k} (_c:CycB a b c g k) (_s:BSB0 a) (hne:b≠a) (_0:R1000 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_ivc,_,_⟩:=_c;have ⟨E,_,_⟩:=_s;have ⟨_,_,_,F,H,I,_,K,_,M,N⟩:=_0
 by_cases O:b.s7≤b.s6+1
 · have ⟨Q,S,_,T,U,_,V,_⟩:=L1046 h2 ⟨by linarith only [N],by linarith only [F,H],by linarith only [M],by linarith only [I,M],by linarith only [I,M],O,by linarith only [K]⟩;have ⟨W,_,_⟩:=_ivc.lin
   have ⟨X,Y,_,Z,_,z0,_,_,z1,z2⟩:=L1026 h3 ⟨W,V,by linarith only [K,Q],by linarith only [I,M,S],by linarith only [U],by linarith only [I,M,T]⟩
   by_cases z3:g.s5≤1
   · have ⟨z4,_,z5,_,z6,_,_,z7,z8⟩:=L1020 h4 ⟨z2,z1,by linarith only [I,M,T,X],by linarith only [Y],by linarith only [z0],by linarith only [Z],z3⟩
     by_cases z9:k.s5≤1
     · have ⟨zA,_,_,_,_,_,_⟩:=L1021 h5 ⟨z8,z7,by linarith only [Z,z4],by linarith only [z6],by linarith only [z5],z9⟩;linarith only [E,z5,zA]
     · have ⟨zA,_,_,_,_,_,_,_⟩:=L1022 h5 ⟨z8,z7,by linarith only [Z,z4],by linarith only [z6],by linarith only [z9]⟩;linarith only [E,z9,zA]
   · have ⟨z4,z5,_,z6,_,z7,_,_,z8,z9⟩:=L1026 h4 ⟨z2,z1,by linarith only [I,M,T,X],by linarith only [Y],by linarith only [z0],by linarith only [z3]⟩
     by_cases zA:k.s5≤1
     · have ⟨zB,_,_,_,_,_,_,_,_⟩:=L1020 h5 ⟨z9,z8,by linarith only [z3,z4],by linarith only [z5],by linarith only [z7],by linarith only [z6],zA⟩;linarith only [E,z6,zB]
     · have ⟨zB,_,_,_,_,_,_,_,_,_⟩:=L1026 h5 ⟨z9,z8,by linarith only [z3,z4],by linarith only [z5],by linarith only [z7],by linarith only [zA]⟩;linarith only [E,zA,zB]
 · have _1:=L1123 h2 ⟨by linarith only [N],by linarith only [F,H],by linarith only [M],by linarith only [I,M],by linarith only [O],by linarith only [K]⟩;exact x143 _c _s hne _0 _1
set_option maxHeartbeats 0 in
lemma x146{a b c g k} (_c:CycB a b c g k) (_s:BSB0 a) (hne:b≠a) (_0:R1002 a b) (_1:R1132 b c) (_2:R1137 c g):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_ivg,_ivk⟩:=_c;have ⟨E,_,_⟩:=_s;have ⟨_,_,_,_,_,_,_,F,_⟩:=_0;have ⟨_,_,_,_,_,_,_,_,_,H,I,_,_,_⟩:=_1;have ⟨_,_,_,_,_,K,M,_,N,_,_,O,Q⟩:=_2;have ⟨S,_,_⟩:=_ivg.lin
 by_cases T:1≤g.s7
 · by_cases U:g.s5≤0
   · have ⟨V,W,_,_,_,X,Y,Z⟩:=L1138 h4 ⟨by linarith only [Q,U],O,by linarith only [F,H,I,K],T,by linarith only [M,N]⟩
     by_cases z0:k.s5≤1
     · have ⟨z1,_,_,_,_,_⟩:=L1141 h5 ⟨Z,Y,by linarith only [M,N,V],by linarith only [X],by linarith only [X,Z],by linarith only [W],z0⟩;linarith only [E,W,z1]
     · have ⟨z1,_,_,_,_,_,_⟩:=L1142 h5 ⟨Z,Y,by linarith only [M,N,V],by linarith only [X],by linarith only [X,Z],by linarith only [z0]⟩;linarith only [E,z0,z1]
   · by_cases V:g.s5≤1
     · have ⟨W,X,Y,_,_,_,_,Z,z0⟩:=L1020 h4 ⟨S,O,by linarith only [F,H,I,K],T,by linarith only [M],by linarith only [U],V⟩
       by_cases z1:k.s5≤1
       · have ⟨z2,_,_,_,_,_,_⟩:=L1021 h5 ⟨z0,Z,by linarith only [U,W],by linarith only [M,N,X],by linarith only [Y],z1⟩;linarith only [E,Y,z2]
       · have ⟨z2,_,_,_,_,_,_,_⟩:=L1022 h5 ⟨z0,Z,by linarith only [U,W],by linarith only [M,N,X],by linarith only [z1]⟩;linarith only [E,z1,z2]
     · have ⟨W,X,Y,Z,_,_,_,_,z0,z1⟩:=L1026 h4 ⟨S,O,by linarith only [F,H,I,K],T,by linarith only [M],by linarith only [V]⟩
       by_cases z2:k.s5≤1
       · have ⟨z3,_,_,_,_,_,_,_,_⟩:=L1020 h5 ⟨z1,z0,by linarith only [V,W],by linarith only [X],by linarith only [M,N,Y],by linarith only [Z],z2⟩;linarith only [E,Z,z3]
       · have ⟨z3,_,_,_,_,_,_,_,_,_⟩:=L1026 h5 ⟨z1,z0,by linarith only [V,W],by linarith only [X],by linarith only [M,N,Y],by linarith only [z2]⟩;linarith only [E,z2,z3]
 · by_cases U:g.s5≤0
   · have ⟨V,W,X,_,Y,Z,z0⟩:=L1139 h4 ⟨by linarith only [Q,T,U],O,by linarith only [F,H,I,K],by linarith only [M,N]⟩;have ⟨z1,_,_,_,_⟩:=L1143 h5 ⟨by linarith only [z0],Z,by linarith only [M,N,V],by linarith only [Y],by linarith only [Y,z0],by linarith only [M,N,V,W],by linarith only [M,N,T,U,V,X],by linarith only [W,z0]⟩;linarith only [E,M,N,V,W,z1]
   · by_cases V:g.s7+g.s5≤1
     · have ⟨W,X,Y,Z,_,_,z0,z1⟩:=L1124 h4 ⟨by linarith only [Q,T],O,by linarith only [F,H,I,K],by linarith only [M],by linarith only [U],V⟩;have ⟨z2,_,_,_,_,_⟩:=L1103 h5 ⟨by linarith only [z1],z0,by linarith only [U,W],by linarith only [M,N,X,Y],by linarith only [M,N,T,X,Z],by linarith only [Y,z1]⟩;linarith only [E,M,N,X,Y,z2]
     · have ⟨W,X,Y,Z,z0,_,_,z1,z2⟩:=L1140 h4 ⟨by linarith only [Q,T],O,by linarith only [F,H,I,K],by linarith only [M],by linarith only [V]⟩;have ⟨z3,_,_⟩:=_ivk.lin;have ⟨z4,_,_,_,_,_,_,_⟩:=L1102 h5 ⟨z3,z1,by linarith only [V,W],by linarith only [T,X],by linarith only [M,N,Y,Z],by linarith only [M,N,T,Y,z0],by linarith only [Z,z2]⟩;linarith only [E,M,N,Y,Z,z4]
lemma x145{a b c g k} (_c:CycB a b c g k) (_s:BSB0 a) (hne:b≠a) (_0:R1002 a b) (_1:R1132 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_⟩:=_c;have ⟨E,_,_,_,F,_,_,H,_⟩:=_0;have ⟨_,_,_,_,_,_,I,K,M,N,O,_,Q,S⟩:=_1
 have _2:=L1137 h3 ⟨by linarith only [S],Q,by linarith only [I,K],by linarith only [E,F,M],by linarith only [H,N,O]⟩;exact x146 _c _s hne _0 _1 _2
set_option maxHeartbeats 0 in
lemma x144{a b c g k} (_c:CycB a b c g k) (_s:BSB0 a) (hne:b≠a) (_0:R1002 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c;have ⟨E,_,_⟩:=_s;have ⟨F,_,H,I,K,M,_,N,O⟩:=_0
 by_cases Q:b.s5≤1
 · have ⟨S,T,U,_,V,W⟩:=L1131 h2 ⟨by linarith only [O],by linarith only [H,I],by linarith only [N],by linarith only [N,O],by linarith only [K,M],by linarith only [K,N,O],Q⟩
   have ⟨X,Y,_,Z,z0⟩:=L1133 h3 ⟨by linarith only [W],V,by linarith only [K,M,S],by linarith only [N,T,U]⟩
   by_cases z1:g.s7+g.s6+g.s5≤1
   · have ⟨z2,z3,z4,z5,z6⟩:=L1134 h4 ⟨by linarith only [z0],by linarith only [N,T,U,X],by linarith only [Z],by linarith only [Y],z1⟩;have ⟨z7,_,_,_,_⟩:=L1136 h5 ⟨z6,z5,by linarith only [Y,z2],by linarith only [N,T,U,X,Z,z4],by linarith only [N,O,T,U,W,X,Z,z4,z6],by linarith only [N,O,T,U,W,X,Z,z3,z4,z6],by linarith only [N,T,U,X,Z,z0,z3,z4,z6],by linarith only [z1,z2,z6]⟩;linarith only [E,Y,z2,z3,z7]
   · by_cases z2:g.s7+g.s5≤1
     · have ⟨z3,z4,z5,_,z6,z7⟩:=L1066 h4 ⟨by linarith only [z0],by linarith only [N,T,U,X],by linarith only [Z],by linarith only [z1],by linarith only [Y,z0],z2⟩;have ⟨z8,_,_,_,_⟩:=L1072 h5 ⟨by linarith only [z7],z6,by linarith only [z1,z3],by linarith only [z4,z5],by linarith only [z0,z5,z7],by linarith only [z4,z7]⟩;linarith only [E,z4,z5,z8]
     · have ⟨z3,z4,z5,z6,_,z7,z8⟩:=L1135 h4 ⟨by linarith only [z0],by linarith only [N,T,U,X],by linarith only [Z],by linarith only [Y],by linarith only [Y,z0],by linarith only [z2]⟩;have ⟨z9,_,_⟩:=_ivk.lin;have ⟨zA,_,_,_,_,_,_,_⟩:=L1102 h5 ⟨z9,z7,by linarith only [z2,z3],by linarith only [Y,z4],by linarith only [z5,z6],by linarith only [z0,z6,z8],by linarith only [z5,z8]⟩;linarith only [E,z5,z6,zA]
 · have _1:=L1132 h2 ⟨by linarith only [O],by linarith only [H,I],by linarith only [N],by linarith only [N,O],by linarith only [F,K,N,O],by linarith only [K,N,O],by linarith only [Q]⟩;exact x145 _c _s hne _0 _1
set_option maxHeartbeats 0 in
lemma x147{a b c g k} (_c:CycB a b c g k) (_s:BSB0 a) (hne:b≠a) (_0:R1004 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_⟩:=_c;have ⟨E,_,_⟩:=_s;have ⟨_,F,H,_,I,K,M,_,N,O,Q,S⟩:=_0
 by_cases T:b.s7+1≤b.s6
 · have ⟨U,_,V,W,_,X,Y⟩:=L1149 h2 ⟨by linarith only [H,Q,S],by linarith only [I,K],by linarith only [H,O],by linarith only [M],T,by linarith only [M,N,Q],by linarith only [H,N,S]⟩
   have ⟨Z,_,z0,z1,z2,z3⟩:=L1016 h3 ⟨by linarith only [Y],X,by linarith only [M,U],by linarith only [W],by linarith only [M,V],by linarith only [H,M,Q,V,Y]⟩
   by_cases z4:g.s7≤g.s6
   · have ⟨z5,z6,_,z7,z8,_,z9,zA⟩:=L1019 h4 ⟨by linarith only [z3],by linarith only [M,V,Z],by linarith only [z2],by linarith only [H,M,Q,V,Y,Z,z3],z4,by linarith only [F,M,N,U,z0,z1]⟩;have ⟨zB,_,_,_,_,_,_,_⟩:=L1023 h5 ⟨by linarith only [zA],by linarith only [F,M,N,U,z0,z1,z5],by linarith only [z9],by linarith only [M,V,Z,z6],by linarith only [z8],by linarith only [M,V,Z,z7],by linarith only [H,M,Q,V,Y,Z,z3,z7,zA]⟩;linarith only [E,M,V,Z,z7,zB]
   · have ⟨z5,z6,z7,z8,z9,zA,zB⟩:=L1151 h4 ⟨by linarith only [z3],by linarith only [M,V,Z],by linarith only [z2],by linarith only [H,M,Q,V,Y,Z,z3],by linarith only [z4],by linarith only [F,M,N,U,z0,z1]⟩;have ⟨zC,_,_,_,_,_⟩:=L1075 h5 ⟨by linarith only [zB],by linarith only [F,M,N,U,z0,z1,z5],by linarith only [zA],by linarith only [z2,z9],by linarith only [z4,z6,z8],by linarith only [H,M,Q,V,Y,Z,z2,z3,z4,z7,z9,zB]⟩;linarith only [E,z4,z6,z8,zC]
 · have ⟨U,V,W,X,_,Y,Z⟩:=L1150 h2 ⟨by linarith only [H,Q,S],by linarith only [I,K],by linarith only [H,O],by linarith only [H,M,Q],by linarith only [T],by linarith only [N,O],by linarith only [H,N,S]⟩
   have ⟨z0,z1,_,z2,z3⟩:=L1152 h3 ⟨by linarith only [Z],Y,by linarith only [N,O,U],by linarith only [T,V,X],by linarith only [H,M,Q,T,W,Z]⟩
   by_cases z4:g.s7+g.s5≤1
   · have ⟨z5,z6,z7,z8⟩:=L1153 h4 ⟨by linarith only [z3],by linarith only [T,V,X,z0],by linarith only [z2],by linarith only [z2,z3],by linarith only [T,V,X,z0,z1],by linarith only [H,M,Q,V,W,X,Z,z0,z3],z4⟩;have ⟨z9,_,_,_,_⟩:=L1155 h5 ⟨by linarith only [z8],by linarith only [T,V,X,z0,z1,z5],by linarith only [z7],by linarith only [z7,z8],by linarith only [z2,z6],by linarith only [H,M,Q,V,W,X,Z,z0,z3,z4,z5,z8]⟩;linarith only [E,z2,z6,z9]
   · have ⟨z5,z6,z7,z8,z9⟩:=L1154 h4 ⟨by linarith only [z3],by linarith only [T,V,X,z0],by linarith only [z2],by linarith only [z2,z3],by linarith only [H,M,Q,V,W,X,Z,z0,z3],by linarith only [z4]⟩;have ⟨zA,_,_,_,_,_⟩:=L1075 h5 ⟨by linarith only [z9],by linarith only [z4,z5],by linarith only [z8],by linarith only [T,V,X,z0,z6],by linarith only [z2,z7],by linarith only [H,M,Q,V,W,X,Z,z0,z3,z6,z9]⟩;linarith only [E,z2,z7,zA]
set_option maxHeartbeats 0 in
lemma x148{a b c g k} (_c:CycB a b c g k) (_s:BSB0 a) (hne:b≠a) (_0:R1008 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c;have ⟨E,_,_⟩:=_s;have ⟨_,_,F,H,I,_,K,M⟩:=_0
 by_cases N:2≤b.s6
 · have ⟨O,_,Q,S,T,_,U,V⟩:=L1166 h2 ⟨by linarith only [M],by linarith only [F,H],by linarith only [K],by linarith only [I],N⟩
   have ⟨W,X,_,Y,_,Z,z0⟩:=L1025 h3 ⟨V,U,by linarith only [O],by linarith only [T],by linarith only [I,Q,S]⟩
   by_cases z1:g.s7≤g.s6
   · by_cases z2:g.s5≤1
     · have ⟨z3,_,z4,z5,_,z6,z7⟩:=L1015 h4 ⟨by linarith only [z0],by linarith only [I,Q,S,W],by linarith only [Z],by linarith only [X,z0],z1,by linarith only [X,Y],z2⟩;have ⟨z8,_,_,_,_,_⟩:=L1016 h5 ⟨by linarith only [z7],z6,by linarith only [X,Y,z3],by linarith only [z5],by linarith only [X,z4],by linarith only [X,z0,z4,z7]⟩;linarith only [E,X,z4,z8]
     · have ⟨z3,z4,_,z5,z6,_,z7,z8⟩:=L1017 h4 ⟨by linarith only [z0],by linarith only [I,Q,S,W],by linarith only [Z],by linarith only [X],by linarith only [X,z0],z1,by linarith only [z2]⟩;have ⟨z9,_,_⟩:=_ivk.lin;have ⟨zA,_,_,_,_,_,_,_,_⟩:=L1020 h5 ⟨z9,z7,by linarith only [z2,z3],by linarith only [X,z4],by linarith only [z6],by linarith only [X,z5],by linarith only [X,z0,z5,z8]⟩;linarith only [E,X,z5,zA]
   · by_cases z2:g.s6+g.s5≤1
     · have ⟨z3,z4,z5,_,z6,z7⟩:=L1087 h4 ⟨by linarith only [z0],by linarith only [I,Q,S,W],by linarith only [Z],by linarith only [X,Y],by linarith only [X,z0],by linarith only [z1],z2⟩;have ⟨z8,_,_,_,_⟩:=L1088 h5 ⟨by linarith only [z7],z6,by linarith only [X,Y,z3],by linarith only [z5],by linarith only [X,z0,z1,z4,z7]⟩;linarith only [E,z5,z8]
     · have ⟨z3,_,z4,z5,z6,z7,z8⟩:=L1080 h4 ⟨by linarith only [z0],by linarith only [I,Q,S,W],by linarith only [Z],by linarith only [X,z0],by linarith only [z1],by linarith only [z2]⟩;have ⟨z9,_,_⟩:=_ivk.lin;have ⟨zA,_,_,_,_,_,_⟩:=L1089 h5 ⟨z9,z7,by linarith only [z2,z3],by linarith only [I,Q,S,W,Z,z6],by linarith only [z5],by linarith only [I,M,Q,S,V,W,X,Z,z0,z1,z4,z6,z8]⟩;linarith only [E,z5,zA]
 · have ⟨O,Q,S,T,_,U,V⟩:=L1167 h2 ⟨by linarith only [M],by linarith only [F,H],by linarith only [K],by linarith only [I],by linarith only [M,N]⟩
   have ⟨W,X,_,Y,Z,z0⟩:=L1055 h3 ⟨V,U,by linarith only [O],by linarith only [I,S],by linarith only [I,M,N,Q,S,V]⟩
   by_cases z1:g.s6+g.s5≤1
   · have ⟨z2,z3,_,z4,z5⟩:=L1108 h4 ⟨by linarith only [z0],by linarith only [I,S,W],by linarith only [Z],by linarith only [O,T,V,X,Z,z0],z1⟩;have ⟨z6,_,_,_,_⟩:=L1110 h5 ⟨by linarith only [z5],by linarith only [O,T,X,Z,z2],by linarith only [z4],by linarith only [z4,z5],by linarith only [I,O,S,T,W,X,Y,z2,z3]⟩;linarith only [E,I,O,S,T,W,X,Y,z2,z3,z6]
   · by_cases z2:g.s5≤1
     · have ⟨z3,z4,z5,z6,z7,z8⟩:=L1069 h4 ⟨by linarith only [z0],by linarith only [I,S,W],by linarith only [V,Z,z0],by linarith only [z1],by linarith only [M,O,T,X,Z,z0],z2⟩;have ⟨z9,_,_,_,_,_⟩:=L1037 h5 ⟨by linarith only [z8],by linarith only [z1,z3],by linarith only [z7,z8],by linarith only [M,O,T,X,z0,z2,z3,z7,z8],by linarith only [M,O,T,X,Z,z0,z2,z3,z6,z8],by linarith only [V,Z,z0,z1,z3,z6,z8],by linarith only [I,S,W,Y,z4,z5]⟩;linarith only [E,I,S,W,Y,z4,z5,z9]
     · have ⟨z3,z4,z5,z6,z7,z8,z9⟩:=L1109 h4 ⟨by linarith only [z0],by linarith only [I,S,W],by linarith only [Z],by linarith only [V,Z,z0],by linarith only [O,T,V,X,Z,z0],by linarith only [M,O,T,X,Z,z0],by linarith only [z2]⟩;have ⟨zA,_,_,_,_,_,_⟩:=L1071 h5 ⟨by linarith only [z9],by linarith only [z2,z3],by linarith only [z8],by linarith only [O,T,X,z4],by linarith only [M,O,T,X,z0,z4,z9],by linarith only [M,O,T,X,Z,z0,z4,z7,z9],by linarith only [O,T,V,X,Z,z0,z4,z7,z9],by linarith only [I,S,W,Y,z5,z6]⟩;linarith only [E,I,S,W,Y,z5,z6,zA]
set_option maxHeartbeats 0 in
lemma x149{a b c g k} (_c:CycB a b c g k) (_s:BSB1 a) (hne:b≠a) (_0:R1168 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_ivg,_ivk⟩:=_c;have ⟨E,F,_⟩:=_s;have ⟨_,_,_,_,_,_,_,H,_,I,_,K,_,M,N⟩:=_0
 by_cases O:b.s5≤1
 · have ⟨Q,_,S,_,T,U,V,W⟩:=L1027 h2 ⟨by linarith only [N],by linarith only [F,H],by linarith only [M],by linarith only [K],by linarith only [I],O⟩
   by_cases X:c.s5≤1
   · have ⟨Y,_,Z,z0,z1,z2,z3⟩:=L1011 h3 ⟨by linarith only [W],by linarith only [I,Q],by linarith only [V,W],by linarith only [T,V,W],by linarith only [S,V],X⟩;have ⟨z4,z5,_,z6,z7,z8,z9⟩:=L1014 h4 ⟨by linarith only [z3],by linarith only [S,V,Y],by linarith only [z2,z3],by linarith only [V,W,X,Y,z2,z3],by linarith only [X,Y,z1,z3],by linarith only [I,M,Q,U,Z,z0]⟩;have ⟨zA,_,_,_,_,_⟩:=L1043 h5 ⟨by linarith only [z9],by linarith only [I,M,Q,U,Z,z0,z4],by linarith only [z8],by linarith only [M,N,O,Q,U,Z,z0,z4,z8],by linarith only [I,M,Q,U,V,W,X,Y,Z,z0,z3,z4,z5,z8,z9],by linarith only [V,W,X,Y,z2,z3,z5,z7,z9],by linarith only [S,V,Y,z5,z6],by linarith only [V,W,X,Y,z3,z6,z9]⟩;linarith only [E,S,V,Y,z5,z6,zA]
   · have ⟨Y,Z,_,z0,z1,z2,z3,z4⟩:=L1012 h3 ⟨by linarith only [W],by linarith only [I,Q],by linarith only [V],by linarith only [V,W],by linarith only [T,V,W],by linarith only [X]⟩;have ⟨z5,z6,_,z7,z8,_,z9,zA⟩:=L1017 h4 ⟨by linarith only [z4],by linarith only [X,Y],by linarith only [z3],by linarith only [V,Z],by linarith only [V,W,Z,z4],by linarith only [Z,z2,z4],by linarith only [I,M,Q,U,z0,z1]⟩;have ⟨zB,_,_⟩:=_ivk.lin;have ⟨zC,_,_,_,_,_,_,_⟩:=L1044 h5 ⟨zB,z9,by linarith only [I,M,Q,U,z0,z1,z5],by linarith only [M,N,O,Q,U,z0,z1,z5,zA],by linarith only [M,N,O,Q,U,V,Z,z0,z1,z5,z6,zA],by linarith only [M,N,O,Q,U,z0,z1,z5,z8,zA],by linarith only [I,M,Q,U,V,Z,z0,z1,z5,z7],by linarith only [V,W,Z,z4,z7,zA]⟩;linarith only [E,I,M,Q,U,V,Z,z0,z1,z5,z7,zC]
 · have ⟨Q,S,_,T,_,U,V,W,X⟩:=L1028 h2 ⟨by linarith only [N],by linarith only [F,H],by linarith only [M],by linarith only [K],by linarith only [O]⟩
   by_cases Y:c.s5≤1
   · have ⟨Z,_,z0,z1,z2,_,z3,z4⟩:=L1023 h3 ⟨X,by linarith only [O,Q],by linarith only [W],by linarith only [S],by linarith only [U],by linarith only [T],Y⟩
     have ⟨z5,z6,z7,z8,_,z9,zA⟩:=L1025 h4 ⟨z4,z3,by linarith only [T,Z],by linarith only [z2],by linarith only [M,S,V,z0,z1]⟩
     by_cases zB:k.s5≤1
     · have ⟨zC,_,_,_,_,_,_⟩:=L1015 h5 ⟨by linarith only [zA],by linarith only [M,S,V,z0,z1,z5],by linarith only [z9],by linarith only [z6,zA],by linarith only [z2,z6,z7,zA],by linarith only [z6,z8],zB⟩;linarith only [E,z6,z8,zC]
     · have ⟨zC,_,_,_,_,_,_,_⟩:=L1017 h5 ⟨by linarith only [zA],by linarith only [M,S,V,z0,z1,z5],by linarith only [z9],by linarith only [z6],by linarith only [z6,zA],by linarith only [z2,z6,z7,zA],by linarith only [zB]⟩;linarith only [E,zB,zC]
   · have ⟨_,_,_,_,_,_,Z,z0,_,z1,z2,z3,_,z4,_⟩:=L1024 h3 ⟨X,by linarith only [O,Q],by linarith only [W],by linarith only [S],by linarith only [U],by linarith only [Y]⟩;have ⟨z5,_,_⟩:=_ivg.lin
     have ⟨z6,z7,z8,z9,_,_,_,_,zA,zB⟩:=L1026 h4 ⟨z5,z4,by linarith only [Y,Z],by linarith only [z0],by linarith only [z3],by linarith only [M,S,V,z1,z2]⟩
     by_cases zC:k.s5≤1
     · have ⟨zD,_,_,_,_,_,_,_,_⟩:=L1020 h5 ⟨zB,zA,by linarith only [M,S,V,z1,z2,z6],by linarith only [z7],by linarith only [z3,z8],by linarith only [z9],zC⟩;linarith only [E,z9,zD]
     · have ⟨zD,_,_,_,_,_,_,_,_,_⟩:=L1026 h5 ⟨zB,zA,by linarith only [M,S,V,z1,z2,z6],by linarith only [z7],by linarith only [z3,z8],by linarith only [zC]⟩;linarith only [E,zC,zD]
set_option maxHeartbeats 0 in
lemma x150{a b c g k} (_c:CycB a b c g k) (_s:BSB1 a) (hne:b≠a) (_0:R1169 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_ivc,_,_ivk⟩:=_c;have ⟨E,_,_⟩:=_s;have ⟨_,_,_,_,_,F,H,I,_,K,_,M,_,N,O⟩:=_0
 by_cases Q:b.s5≤1
 · have ⟨S,_,T,_,U,V,W,X⟩:=L1023 h2 ⟨O,by linarith only [F,H],by linarith only [N],by linarith only [I],by linarith only [M],by linarith only [K],Q⟩
   by_cases Y:c.s8+c.s5≤1
   · have ⟨Z,z0,z1,z2,z3,z4⟩:=L1016 h3 ⟨X,W,by linarith only [K,S],by linarith only [U],by linarith only [T],Y⟩;have ⟨z5,z6,_,z7,z8,_,z9,zA⟩:=L1019 h4 ⟨by linarith only [z4],by linarith only [T,Z],by linarith only [z3],by linarith only [Y,Z,z4],by linarith only [U,Y,Z,z0,z4],by linarith only [F,H,K,N,S,V,z1,z2]⟩;have ⟨zB,_,_,_,_,_,_,_⟩:=L1023 h5 ⟨by linarith only [zA],by linarith only [F,H,K,N,S,V,z1,z2,z5],by linarith only [z9],by linarith only [T,Z,z6],by linarith only [z8],by linarith only [T,Z,z7],by linarith only [Y,Z,z4,z7,zA]⟩;linarith only [E,T,Z,z7,zB]
   · have ⟨Z,z0,z1,z2,z3,z4,z5⟩:=L1025 h3 ⟨X,W,by linarith only [K,S],by linarith only [U],by linarith only [Y]⟩;have ⟨z6,z7,_,z8,z9,_,zA,zB⟩:=L1017 h4 ⟨by linarith only [z5],by linarith only [Y,Z],by linarith only [z4],by linarith only [z0],by linarith only [z0,z5],by linarith only [U,z0,z1,z5],by linarith only [F,H,K,N,S,V,z2,z3]⟩;have ⟨zC,_,_⟩:=_ivk.lin;have ⟨zD,_,_,_,_,_,_,_,_⟩:=L1020 h5 ⟨zC,zA,by linarith only [F,H,K,N,S,V,z2,z3,z6],by linarith only [z0,z7],by linarith only [z9],by linarith only [z0,z8],by linarith only [z0,z5,z8,zB]⟩;linarith only [E,z0,z8,zD]
 · have ⟨_,_,_,_,_,_,S,T,_,U,_,V,W,X,_⟩:=L1024 h2 ⟨O,by linarith only [F,H],by linarith only [N],by linarith only [I],by linarith only [M],by linarith only [Q]⟩;have ⟨Y,_,_⟩:=_ivc.lin
   by_cases Z:c.s5≤1
   · have ⟨z0,z1,z2,z3,z4,_,_,z5,z6⟩:=L1020 h3 ⟨Y,X,by linarith only [Q,S],by linarith only [T],by linarith only [V],by linarith only [U],Z⟩
     have ⟨z7,z8,z9,zA,_,_,zB,zC⟩:=L1022 h4 ⟨z6,z5,by linarith only [U,z0],by linarith only [V,z1],by linarith only [F,H,N,T,W,z2,z3]⟩
     by_cases zD:k.s5≤1
     · have ⟨zE,_,_,_,_,_,_,_⟩:=L1023 h5 ⟨by linarith only [zC],by linarith only [F,H,N,T,W,z2,z3,z7],by linarith only [zB],by linarith only [z8],by linarith only [V,z1,z4,z9],by linarith only [zA],zD⟩;linarith only [E,zA,zE]
     · have ⟨_,_,_,_,_,_,zE,_,_,_,_,_,_,_,_⟩:=L1024 h5 ⟨by linarith only [zC],by linarith only [F,H,N,T,W,z2,z3,z7],by linarith only [zB],by linarith only [z8],by linarith only [V,z1,z4,z9],by linarith only [zD]⟩;linarith only [E,zD,zE]
   · have ⟨z0,z1,z2,z3,z4,z5,_,_,z6,z7⟩:=L1026 h3 ⟨Y,X,by linarith only [Q,S],by linarith only [T],by linarith only [V],by linarith only [Z]⟩
     have ⟨z8,z9,zA,zB,_,_,_,_,zC,zD⟩:=L1026 h4 ⟨z7,z6,by linarith only [Z,z0],by linarith only [z1],by linarith only [V,z2],by linarith only [F,H,N,T,W,z3,z4]⟩
     by_cases zE:k.s5≤1
     · have ⟨zF,_,_,_,_,_,_,_,_⟩:=L1020 h5 ⟨zD,zC,by linarith only [F,H,N,T,W,z3,z4,z8],by linarith only [z9],by linarith only [V,z2,z5,zA],by linarith only [zB],zE⟩;linarith only [E,zB,zF]
     · have ⟨zF,_,_,_,_,_,_,_,_,_⟩:=L1026 h5 ⟨zD,zC,by linarith only [F,H,N,T,W,z3,z4,z8],by linarith only [z9],by linarith only [V,z2,z5,zA],by linarith only [zE]⟩;linarith only [E,zE,zF]
set_option maxHeartbeats 0 in
lemma x152{a b c g k} (_c:CycB a b c g k) (_s:BSB1 a) (hne:b≠a) (_0:R1170 a b) (_1:R1186 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_ivg,_⟩:=_c;have ⟨E,F,_⟩:=_s;have ⟨_,_,_,_,_,_,H,_,_,I,_,K,_⟩:=_0;have ⟨_,_,_,_,M,N,O,Q,_,S,T,U⟩:=_1
 by_cases V:c.s7+c.s5≤1
 · have ⟨W,X,Y,_,Z,z0⟩:=L1075 h3 ⟨by linarith only [U],by linarith only [M,N],by linarith only [T],by linarith only [O],by linarith only [K,S],V⟩
   have ⟨z1,z2,_,_,z3,z4⟩:=L1055 h4 ⟨by linarith only [z0],Z,by linarith only [K,S,W],by linarith only [O,X],by linarith only [O,U,X,z0]⟩
   by_cases z5:k.s8+k.s5≤1
   · have ⟨z6,_,_,_,_,_⟩:=L1056 h5 ⟨by linarith only [z4],by linarith only [O,X,z1],by linarith only [z3],by linarith only [K,S,W,Y,z2],z5⟩;linarith only [E,K,S,W,Y,z2,z6]
   · by_cases z6:k.s5≤1
     · have ⟨z7,_,_,_,_,_,_⟩:=L1011 h5 ⟨by linarith only [z4],by linarith only [O,X,z1],by linarith only [z0,z3,z4],by linarith only [F,H,I,K,Q,S,W,z0,z2,z3,z4],by linarith only [z5],z6⟩;linarith only [E,z5,z7]
     · have ⟨z7,_,_,_,_,_,_,_⟩:=L1012 h5 ⟨by linarith only [z4],by linarith only [O,X,z1],by linarith only [z3],by linarith only [z0,z3,z4],by linarith only [F,H,I,K,Q,S,W,z0,z2,z3,z4],by linarith only [z6]⟩;linarith only [E,z6,z7]
 · by_cases W:c.s5≤1
   · have ⟨X,Y,Z,_,_,z0,z1⟩:=L1015 h3 ⟨by linarith only [U],by linarith only [M,N],by linarith only [T],by linarith only [O,U],by linarith only [F,H,I,O,Q,U],by linarith only [V],W⟩
     have ⟨z2,z3,z4,_,z5,z6⟩:=L1016 h4 ⟨by linarith only [z1],z0,by linarith only [V,X],by linarith only [K,O,S,U,Y],by linarith only [O,Z],by linarith only [O,U,Z,z1]⟩
     by_cases z7:k.s5≤1
     · have ⟨z8,_,_,_,_,_,_⟩:=L1018 h5 ⟨by linarith only [z6],by linarith only [O,Z,z2],by linarith only [z5],by linarith only [O,U,Z,z1,z2,z6],by linarith only [F,H,I,K,O,Q,S,U,Y,Z,z1,z2,z3,z6],by linarith only [O,Z,z2,z4],z7⟩;linarith only [E,O,Z,z2,z4,z8]
     · have ⟨z8,_,_,_,_,_,_,_⟩:=L1019 h5 ⟨by linarith only [z6],by linarith only [O,Z,z2],by linarith only [z5],by linarith only [O,U,Z,z1,z2,z6],by linarith only [F,H,I,K,O,Q,S,U,Y,Z,z1,z2,z3,z6],by linarith only [z7]⟩;linarith only [E,z7,z8]
   · have ⟨X,Y,Z,z0,_,_,z1,z2⟩:=L1017 h3 ⟨by linarith only [U],by linarith only [M,N],by linarith only [T],by linarith only [O],by linarith only [O,U],by linarith only [F,H,I,O,Q,U],by linarith only [W]⟩;have ⟨z3,_,_⟩:=_ivg.lin
     have ⟨z4,z5,z6,_,_,_,_,z7,z8⟩:=L1020 h4 ⟨z3,z1,by linarith only [W,X],by linarith only [O,Y],by linarith only [K,O,S,U,Z],by linarith only [O,z0],by linarith only [O,U,z0,z2]⟩
     by_cases z9:k.s5≤1
     · have ⟨zA,_,_,_,_,_,_⟩:=L1021 h5 ⟨z8,z7,by linarith only [O,z0,z4],by linarith only [F,H,I,K,O,Q,S,U,Z,z5],by linarith only [z6],z9⟩;linarith only [E,z6,zA]
     · have ⟨zA,_,_,_,_,_,_,_⟩:=L1022 h5 ⟨z8,z7,by linarith only [O,z0,z4],by linarith only [F,H,I,K,O,Q,S,U,Z,z5],by linarith only [z9]⟩;linarith only [E,z9,zA]
set_option maxHeartbeats 0 in
lemma x151{a b c g k} (_c:CycB a b c g k) (_s:BSB1 a) (hne:b≠a) (_0:R1170 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_⟩:=_c;have ⟨E,F,_⟩:=_s;have ⟨_,_,_,_,_,_,H,_,_,I,_,K,M⟩:=_0
 by_cases N:b.s5≤0
 · have ⟨O,_,Q,S,T⟩:=L1184 h2 ⟨by linarith only [M,N],by linarith only [F,H],by linarith only [K],by linarith only [K,M],by linarith only [F,H,I]⟩
   by_cases U:c.s7+c.s5≤0
   · have ⟨V,_,W,X⟩:=L1187 h3 ⟨by linarith only [T],by linarith only [F,H,I,O],by linarith only [S],by linarith only [S,T],by linarith only [K,Q],U⟩;have ⟨Y,Z,z0,z1⟩:=L1032 h4 ⟨by linarith only [X],by linarith only [K,Q,V],by linarith only [W],by linarith only [F,H,I,K,O,Q,V],by linarith only [W,X]⟩;have ⟨z2,_,_,_,_⟩:=L1033 h5 ⟨by linarith only [z1],by linarith only [F,H,I,K,O,Q,V,Y],by linarith only [z0,z1],by linarith only [W,Z,z0],by linarith only [W,X,Z,z1]⟩;linarith only [E,W,Z,z0,z2]
   · by_cases V:c.s7+c.s5≤1
     · have ⟨W,X,_,Y,Z⟩:=L1121 h3 ⟨by linarith only [T],by linarith only [F,H,I,O],by linarith only [S],by linarith only [S,T],by linarith only [U],V⟩;have ⟨z0,z1,z2,z3⟩:=L1039 h4 ⟨by linarith only [Z],by linarith only [U,W],by linarith only [Y],by linarith only [F,H,I,K,O,Q,X],by linarith only [V,W,Y,Z]⟩;have ⟨z4,_,_,_,_,_⟩:=L1041 h5 ⟨by linarith only [z3],by linarith only [F,H,I,K,O,Q,X,z0],by linarith only [z2],by linarith only [z2,z3],by linarith only [U,W,Y,z1]⟩;linarith only [E,U,W,Y,z1,z4]
     · have ⟨W,X,Y,_,Z,z0⟩:=L1041 h3 ⟨by linarith only [T],by linarith only [F,H,I,O],by linarith only [S],by linarith only [S,T],by linarith only [V]⟩;have ⟨z1,z2,_,_,z3,z4⟩:=L1045 h4 ⟨by linarith only [z0],by linarith only [V,W],by linarith only [Z],by linarith only [X,Z],by linarith only [F,H,I,K,O,Q,Y],by linarith only [X,Z,z0]⟩;have ⟨z5,_,_,_,_,_,_⟩:=L1047 h5 ⟨by linarith only [z4],z3,by linarith only [F,H,I,K,O,Q,Y,z1],by linarith only [X,Z,z2]⟩;linarith only [E,X,Z,z2,z5]
 · by_cases O:b.s5≤1
   · have ⟨Q,S,_,T,U,V⟩:=L1185 h2 ⟨by linarith only [M],by linarith only [F,H],by linarith only [K],by linarith only [K,M],by linarith only [N],O⟩
     by_cases W:c.s7+c.s5≤1
     · have ⟨X,Y,Z,z0,z1⟩:=L1155 h3 ⟨by linarith only [V],by linarith only [N,Q],by linarith only [U],by linarith only [U,V],by linarith only [K,T],W⟩;have ⟨z2,z3,_,z4,z5⟩:=L1121 h4 ⟨by linarith only [z1],by linarith only [K,T,X],by linarith only [z0],by linarith only [z0,z1],by linarith only [N,Q,Y],by linarith only [O,Q,V,Y,z1]⟩;have ⟨z6,_,_,_⟩:=L1039 h5 ⟨by linarith only [z5],by linarith only [N,Q,Y,z2],by linarith only [z4],by linarith only [F,H,I,K,S,T,U,X,Z,z3],by linarith only [O,Q,V,Y,z1,z2,z4,z5]⟩;linarith only [E,F,H,I,K,S,T,U,X,Z,z3,z6]
     · by_cases X:c.s5≤1
       · have ⟨Y,Z,z0,_,z1,z2⟩:=L1013 h3 ⟨by linarith only [V],by linarith only [N,Q],by linarith only [U,V],by linarith only [O,Q,U,V],by linarith only [F,H,I,O,Q,S,V],by linarith only [W],X⟩;have ⟨z3,z4,z5,_,z6,z7⟩:=L1013 h4 ⟨by linarith only [z2],by linarith only [W,Y],by linarith only [z1,z2],by linarith only [O,Q,V,X,Y,z1,z2],by linarith only [K,O,Q,T,V,X,Y,Z,z2],by linarith only [N,Q,W,Y,z0],by linarith only [O,Q,V,z0,z2]⟩;have ⟨z8,_,_,_,_,_⟩:=L1013 h5 ⟨by linarith only [z7],by linarith only [N,Q,W,Y,z0,z3],by linarith only [z6,z7],by linarith only [O,Q,V,X,Y,z0,z2,z3,z6,z7],by linarith only [F,H,I,K,O,Q,S,T,V,X,Y,Z,z0,z2,z3,z4,z7],by linarith only [N,Q,W,Y,z0,z3,z5],by linarith only [O,Q,V,X,Y,z2,z5,z7]⟩;linarith only [E,N,Q,W,Y,z0,z3,z5,z8]
       · have ⟨Y,Z,z0,z1,_,z2,z3⟩:=L1014 h3 ⟨by linarith only [V],by linarith only [N,Q],by linarith only [U,V],by linarith only [O,Q,U,V],by linarith only [F,H,I,O,Q,S,V],by linarith only [X]⟩;have ⟨z4,z5,z6,_,_,z7,z8⟩:=L1015 h4 ⟨by linarith only [z3],by linarith only [X,Y],by linarith only [z2],by linarith only [O,Q,V,Z,z3],by linarith only [K,O,Q,T,V,Z,z0,z3],by linarith only [N,Q,Z,z1],by linarith only [O,Q,V,z1,z3]⟩;have ⟨z9,_,_,_,_,_⟩:=L1016 h5 ⟨by linarith only [z8],z7,by linarith only [N,Q,Z,z1,z4],by linarith only [F,H,I,K,O,Q,S,T,V,Z,z0,z3,z5],by linarith only [N,Q,Z,z6],by linarith only [O,Q,V,Z,z3,z6,z8]⟩;linarith only [E,N,Q,Z,z6,z9]
   · have _1:=L1186 h2 ⟨by linarith only [M],by linarith only [F,H],by linarith only [K],by linarith only [K,M],by linarith only [O]⟩;exact x152 _c _s hne _0 _1
set_option maxHeartbeats 0 in
lemma x153{a b c g k} (_c:CycB a b c g k) (_s:BSB1 a) (hne:b≠a) (_0:R1171 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_ivc,_,_ivk⟩:=_c;have ⟨E,_,_⟩:=_s;have ⟨F,_,_,_,H,I,K,_,_,M,_,N,O⟩:=_0
 by_cases Q:1≤b.s7
 · by_cases S:b.s5≤0
   · have ⟨_,_,_,_,_,T,U,_,V,W,X,Y⟩:=L1051 h2 ⟨by linarith only [O,S],by linarith only [H,I],by linarith only [N],Q,by linarith only [F,K,M]⟩
     by_cases Z:c.s8+c.s5≤1
     · have ⟨z0,z1,z2,z3,z4,z5⟩:=L1055 h3 ⟨Y,X,by linarith only [F,K,M,T],by linarith only [U],Z⟩
       by_cases z6:g.s5≤1
       · have ⟨z7,z8,z9,zA,_,zB,zC⟩:=L1011 h4 ⟨by linarith only [z5],by linarith only [U,z0],by linarith only [Y,z4,z5],by linarith only [V,Y,z1,z4,z5],by linarith only [H,I,N,W,z2,z4],z6⟩;have ⟨zD,_,_,_,_,_,_⟩:=L1014 h5 ⟨by linarith only [zC],by linarith only [H,I,N,W,z2,z4,z7],by linarith only [zB,zC],by linarith only [Y,z4,z5,z6,z7,zB,zC],by linarith only [F,K,M,T,V,Y,z1,z4,z5,z6,z7,z8,zC],by linarith only [U,z0,z3,z9,zA]⟩;linarith only [E,U,z0,z3,z9,zA,zD]
       · have ⟨z7,z8,z9,zA,zB,_,zC,zD⟩:=L1012 h4 ⟨by linarith only [z5],by linarith only [U,z0],by linarith only [z4],by linarith only [Y,z4,z5],by linarith only [V,Y,z1,z4,z5],by linarith only [z6]⟩;have ⟨zE,_,_,_,_,_,_,_⟩:=L1017 h5 ⟨by linarith only [zD],by linarith only [z6,z7],by linarith only [zC],by linarith only [z4,z8],by linarith only [Y,z4,z5,z8,zD],by linarith only [F,K,M,T,V,Y,z1,z4,z5,z8,z9,zD],by linarith only [U,z0,z3,zA,zB]⟩;linarith only [E,U,z0,z3,zA,zB,zE]
     · have ⟨z0,z1,z2,z3,z4,z5,z6⟩:=L1047 h3 ⟨Y,X,by linarith only [F,K,M,T],by linarith only [Z]⟩
       by_cases z7:g.s5≤1
       · have ⟨z8,z9,zA,zB,_,_,zC,zD⟩:=L1023 h4 ⟨by linarith only [z6],by linarith only [Z,z0],by linarith only [z5],by linarith only [z1],by linarith only [V,z2],by linarith only [H,I,N,W,z3],z7⟩;have ⟨zE,_,_,_,_,_,_⟩:=L1025 h5 ⟨zD,zC,by linarith only [H,I,N,W,z3,z8],by linarith only [F,K,M,T,V,z2,z9],by linarith only [Y,z1,z4,zA,zB]⟩;linarith only [E,Y,z1,z4,zA,zB,zE]
       · have ⟨_,_,_,_,_,_,z8,z9,zA,zB,zC,_,_,zD,_⟩:=L1024 h4 ⟨by linarith only [z6],by linarith only [Z,z0],by linarith only [z5],by linarith only [z1],by linarith only [V,z2],by linarith only [z7]⟩;have ⟨zE,_,_⟩:=_ivk.lin;have ⟨zF,_,_,_,_,_,_,_,_,_⟩:=L1026 h5 ⟨zE,zD,by linarith only [z7,z8],by linarith only [z9],by linarith only [F,K,M,T,V,z2,zA],by linarith only [Y,z1,z4,zB,zC]⟩;linarith only [E,Y,z1,z4,zB,zC,zF]
   · by_cases T:b.s5≤1
     · have ⟨U,V,W,_,X,Y,Z,z0⟩:=L1023 h2 ⟨by linarith only [O],by linarith only [H,I],by linarith only [N],Q,by linarith only [F,K],by linarith only [S],T⟩
       by_cases z1:c.s8+c.s5≤1
       · have ⟨z2,z3,z4,z5,z6,z7⟩:=L1016 h3 ⟨z0,Z,by linarith only [S,U],by linarith only [F,K,M,V],by linarith only [W],z1⟩;have ⟨z8,z9,zA,zB,_,_,zC,zD⟩:=L1019 h4 ⟨by linarith only [z7],by linarith only [W,z2],by linarith only [z6],by linarith only [z1,z2,z7],by linarith only [X,z1,z2,z3,z7],by linarith only [H,I,N,S,U,Y,z4,z5]⟩;have ⟨zE,_,_,_,_,_,_,_⟩:=L1023 h5 ⟨by linarith only [zD],by linarith only [H,I,N,S,U,Y,z4,z5,z8],by linarith only [zC],by linarith only [W,z2,z9],by linarith only [F,K,M,V,X,z1,z2,z3,z7,zA],by linarith only [W,z2,zB],by linarith only [z1,z2,z7,zB,zD]⟩;linarith only [E,W,z2,zB,zE]
       · have ⟨z2,z3,z4,z5,z6,z7,z8⟩:=L1025 h3 ⟨z0,Z,by linarith only [S,U],by linarith only [F,K,M,V],by linarith only [z1]⟩;have ⟨z9,zA,zB,zC,_,_,zD,zE⟩:=L1017 h4 ⟨by linarith only [z8],by linarith only [z1,z2],by linarith only [z7],by linarith only [z3],by linarith only [z3,z8],by linarith only [X,z3,z4,z8],by linarith only [H,I,N,S,U,Y,z5,z6]⟩;have ⟨zF,_,_⟩:=_ivk.lin;have ⟨zG,_,_,_,_,_,_,_,_⟩:=L1020 h5 ⟨zF,zD,by linarith only [H,I,N,S,U,Y,z5,z6,z9],by linarith only [z3,zA],by linarith only [F,K,M,V,X,z3,z4,z8,zB],by linarith only [z3,zC],by linarith only [z3,z8,zC,zE]⟩;linarith only [E,z3,zC,zG]
     · have ⟨_,_,_,_,_,_,U,V,W,X,_,Y,Z,z0,_⟩:=L1024 h2 ⟨by linarith only [O],by linarith only [H,I],by linarith only [N],Q,by linarith only [F,K],by linarith only [T]⟩;have ⟨z1,_,_⟩:=_ivc.lin
       by_cases z2:c.s5≤1
       · have ⟨z3,z4,z5,z6,_,_,_,z7,z8⟩:=L1020 h3 ⟨z1,z0,by linarith only [T,U],by linarith only [V],by linarith only [F,K,M,W],by linarith only [X],z2⟩
         have ⟨z9,zA,zB,zC,_,_,zD,zE⟩:=L1022 h4 ⟨z8,z7,by linarith only [X,z3],by linarith only [Y,z4],by linarith only [H,I,N,V,Z,z5,z6]⟩
         by_cases zF:k.s5≤1
         · have ⟨zG,_,_,_,_,_,_,_⟩:=L1023 h5 ⟨by linarith only [zE],by linarith only [H,I,N,V,Z,z5,z6,z9],by linarith only [zD],by linarith only [zA],by linarith only [F,K,M,W,Y,z4,zB],by linarith only [zC],zF⟩;linarith only [E,zC,zG]
         · have ⟨_,_,_,_,_,_,zG,_,_,_,_,_,_,_,_⟩:=L1024 h5 ⟨by linarith only [zE],by linarith only [H,I,N,V,Z,z5,z6,z9],by linarith only [zD],by linarith only [zA],by linarith only [F,K,M,W,Y,z4,zB],by linarith only [zF]⟩;linarith only [E,zF,zG]
       · have ⟨z3,z4,z5,z6,z7,_,_,_,z8,z9⟩:=L1026 h3 ⟨z1,z0,by linarith only [T,U],by linarith only [V],by linarith only [F,K,M,W],by linarith only [z2]⟩
         have ⟨zA,zB,zC,zD,_,_,_,_,zE,zF⟩:=L1026 h4 ⟨z9,z8,by linarith only [z2,z3],by linarith only [z4],by linarith only [Y,z5],by linarith only [H,I,N,V,Z,z6,z7]⟩
         by_cases zG:k.s5≤1
         · have ⟨zH,_,_,_,_,_,_,_,_⟩:=L1020 h5 ⟨zF,zE,by linarith only [H,I,N,V,Z,z6,z7,zA],by linarith only [zB],by linarith only [F,K,M,W,Y,z5,zC],by linarith only [zD],zG⟩;linarith only [E,zD,zH]
         · have ⟨zH,_,_,_,_,_,_,_,_,_⟩:=L1026 h5 ⟨zF,zE,by linarith only [H,I,N,V,Z,z6,z7,zA],by linarith only [zB],by linarith only [F,K,M,W,Y,z5,zC],by linarith only [zG]⟩;linarith only [E,zG,zH]
 · by_cases S:b.s5≤0
   · have ⟨T,U,V,W,X,Y⟩:=L1052 h2 ⟨by linarith only [O,Q,S],by linarith only [H,I],by linarith only [N],by linarith only [F,K,M]⟩
     have ⟨Z,z0,z1,z2,z3,z4⟩:=L1055 h3 ⟨by linarith only [Y],X,by linarith only [F,K,M,T],by linarith only [Q,U],by linarith only [U,Y]⟩
     by_cases z5:g.s5≤1
     · have ⟨z6,z7,z8,z9,zA,zB⟩:=L1069 h4 ⟨by linarith only [z4],by linarith only [Q,U,Z],by linarith only [Y,z3,z4],by linarith only [F,H,I,K,M,N,T,V,W,z0,z1],by linarith only [K,M,Q,S,T,V,z0,z3,z4],z5⟩;have ⟨zC,_,_,_,_,_⟩:=L1037 h5 ⟨by linarith only [zB],by linarith only [F,H,I,K,M,N,T,V,W,z0,z1,z6],by linarith only [zA,zB],by linarith only [K,M,Q,S,T,V,z0,z4,z5,z6,zA,zB],by linarith only [K,M,Q,S,T,V,z0,z3,z4,z5,z6,z9,zB],by linarith only [F,H,I,K,M,N,T,V,W,Y,z0,z1,z3,z4,z6,z9,zB],by linarith only [Q,U,Z,z2,z7,z8]⟩;linarith only [E,Q,U,Z,z2,z7,z8,zC]
     · have ⟨z6,z7,z8,z9,zA,zB,zC⟩:=L1109 h4 ⟨by linarith only [z4],by linarith only [Q,U,Z],by linarith only [z3],by linarith only [Y,z3,z4],by linarith only [F,K,M,T,V,Y,z0,z3,z4],by linarith only [K,M,Q,S,T,V,z0,z3,z4],by linarith only [z5]⟩;have ⟨zD,_,_,_,_,_,_⟩:=L1071 h5 ⟨by linarith only [zC],by linarith only [z5,z6],by linarith only [zB],by linarith only [F,K,M,T,V,z0,z7],by linarith only [K,M,Q,S,T,V,z0,z4,z7,zC],by linarith only [K,M,Q,S,T,V,z0,z3,z4,z7,zA,zC],by linarith only [F,K,M,T,V,Y,z0,z3,z4,z7,zA,zC],by linarith only [Q,U,Z,z2,z8,z9]⟩;linarith only [E,Q,U,Z,z2,z8,z9,zD]
   · by_cases T:b.s7+b.s5≤1
     · have ⟨U,V,W,X,Y,Z,z0⟩:=L1053 h2 ⟨by linarith only [O,Q],by linarith only [H,I],by linarith only [N],by linarith only [F,K],by linarith only [S],T⟩;have ⟨z1,z2,z3,z4,z5,z6⟩:=L1016 h3 ⟨by linarith only [z0],Z,by linarith only [S,U],by linarith only [F,K,M,V],by linarith only [Q,W],by linarith only [W,z0]⟩;have ⟨z7,z8,z9,zA,_,zB,zC⟩:=L1068 h4 ⟨by linarith only [z6],by linarith only [Q,W,z1],by linarith only [z5],by linarith only [W,z0,z1,z6],by linarith only [F,K,M,V,W,X,z0,z1,z2,z6],by linarith only [K,M,Q,V,W,X,z1,z2,z6],by linarith only [H,I,N,S,U,Y,z3,z4]⟩;have ⟨zD,_,_,_,_,_,_⟩:=L1065 h5 ⟨by linarith only [zC],by linarith only [H,I,N,S,U,Y,z3,z4,z7],by linarith only [zB],by linarith only [F,K,M,V,X,z2,z8],by linarith only [Q,W,z1,z9,zA],by linarith only [zA,zC],by linarith only [W,z0,z1,z6,z9,zC]⟩;linarith only [E,Q,W,z1,z9,zA,zD]
     · have ⟨U,V,W,X,Y,Z,z0,z1⟩:=L1054 h2 ⟨by linarith only [O,Q],by linarith only [H,I],by linarith only [N],by linarith only [F,K],by linarith only [T]⟩;have ⟨z2,_,_⟩:=_ivc.lin
       have ⟨z3,z4,z5,z6,z7,_,_,z8,z9⟩:=L1020 h3 ⟨z2,z0,by linarith only [T,U],by linarith only [Q,V],by linarith only [F,K,M,W],by linarith only [Q,X],by linarith only [X,z1]⟩
       have ⟨zA,zB,zC,zD,_,_,zE,zF⟩:=L1022 h4 ⟨z9,z8,by linarith only [Q,X,z3],by linarith only [F,K,M,W,Y,z4],by linarith only [H,I,N,Q,V,Z,z5,z6]⟩
       by_cases zG:k.s5≤1
       · have ⟨zH,_,_,_,_,_,_⟩:=L1065 h5 ⟨by linarith only [zF],by linarith only [H,I,N,Q,V,Z,z5,z6,zA],by linarith only [zE],by linarith only [zB],by linarith only [F,K,M,W,Y,z4,z7,zC,zD],by linarith only [K,M,Q,W,Y,z4,z7,zC,zF],zG⟩;linarith only [F,K,M,W,Y,z4,z7,zC,zD,zH]
       · have ⟨zH,_,_,_,_,_,_,_⟩:=L1127 h5 ⟨by linarith only [zF],by linarith only [H,I,N,Q,V,Z,z5,z6,zA],by linarith only [zE],by linarith only [zB],by linarith only [F,K,M,W,Y,z4,z7,zC],by linarith only [K,M,Q,W,Y,z4,z7,zC,zF],by linarith only [zG]⟩;linarith only [E,zG,zH]
set_option maxHeartbeats 0 in
lemma x154{a b c g k} (_c:CycB a b c g k) (_s:BSB1 a) (hne:b≠a) (_0:R1172 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c;have ⟨E,F,_⟩:=_s;have ⟨H,_,_,_,_,_,I,_,K,_,_,M,N⟩:=_0
 by_cases O:1≤b.s6
 · have ⟨Q,_,S,_,T,U,V,W⟩:=L1027 h2 ⟨by linarith only [N],by linarith only [F,I],by linarith only [M],O,by linarith only [H,K],by linarith only [K,N]⟩
   by_cases X:c.s5≤1
   · have ⟨Y,_,Z,z0,z1,z2,z3⟩:=L1011 h3 ⟨by linarith only [W],by linarith only [H,K,Q],by linarith only [V,W],by linarith only [T,V,W],by linarith only [S,V],X⟩;have ⟨z4,z5,_,z6,z7,z8,z9⟩:=L1014 h4 ⟨by linarith only [z3],by linarith only [S,V,Y],by linarith only [z2,z3],by linarith only [V,W,X,Y,z2,z3],by linarith only [X,Y,z1,z3],by linarith only [H,K,M,Q,U,Z,z0]⟩;have ⟨zA,_,_,_,_,_⟩:=L1043 h5 ⟨by linarith only [z9],by linarith only [H,K,M,Q,U,Z,z0,z4],by linarith only [z8],by linarith only [K,M,N,Q,U,Z,z0,z4,z8],by linarith only [H,K,M,Q,U,V,W,X,Y,Z,z0,z3,z4,z5,z8,z9],by linarith only [V,W,X,Y,z2,z3,z5,z7,z9],by linarith only [S,V,Y,z5,z6],by linarith only [V,W,X,Y,z3,z6,z9]⟩;linarith only [E,S,V,Y,z5,z6,zA]
   · have ⟨Y,Z,_,z0,z1,z2,z3,z4⟩:=L1012 h3 ⟨by linarith only [W],by linarith only [H,K,Q],by linarith only [V],by linarith only [V,W],by linarith only [T,V,W],by linarith only [X]⟩;have ⟨z5,z6,_,z7,z8,_,z9,zA⟩:=L1017 h4 ⟨by linarith only [z4],by linarith only [X,Y],by linarith only [z3],by linarith only [V,Z],by linarith only [V,W,Z,z4],by linarith only [Z,z2,z4],by linarith only [H,K,M,Q,U,z0,z1]⟩;have ⟨zB,_,_⟩:=_ivk.lin;have ⟨zC,_,_,_,_,_,_,_⟩:=L1044 h5 ⟨zB,z9,by linarith only [H,K,M,Q,U,z0,z1,z5],by linarith only [K,M,N,Q,U,z0,z1,z5,zA],by linarith only [K,M,N,Q,U,V,Z,z0,z1,z5,z6,zA],by linarith only [K,M,N,Q,U,z0,z1,z5,z8,zA],by linarith only [H,K,M,Q,U,V,Z,z0,z1,z5,z7],by linarith only [V,W,Z,z4,z7,zA]⟩;linarith only [H,K,M,Q,U,V,Z,z0,z1,z5,z7,zC]
 · have ⟨Q,_,_,S,T,U,V⟩:=L1188 h2 ⟨by linarith only [N,O],by linarith only [F,I],by linarith only [M],by linarith only [H,K],by linarith only [K,N,O]⟩
   by_cases W:c.s5≤0
   · have ⟨X,Y,Z,z0,z1⟩:=L1029 h3 ⟨by linarith only [V,W],by linarith only [H,K,Q],by linarith only [U],by linarith only [U,V],by linarith only [H,K,Q,S]⟩;have ⟨z2,z3,z4,z5,z6⟩:=L1033 h4 ⟨by linarith only [z1],by linarith only [H,K,Q,S,X],by linarith only [z0,z1],by linarith only [M,T,Y,z0],by linarith only [M,N,T,V,Y,z1]⟩;have ⟨z7,_,_,_⟩:=L1035 h5 ⟨by linarith only [z6],by linarith only [M,T,Y,z0,z2],by linarith only [z5],by linarith only [M,N,T,V,Y,z0,z1,z2,z5],by linarith only [H,K,Q,S,U,X,Z,z3,z4],by linarith only [K,M,N,Q,S,T,U,V,W,X,Y,Z,z0,z2,z3,z5,z6],by linarith only [z0,z1,z4,z6]⟩;linarith only [H,K,Q,S,U,X,Z,z3,z4,z7]
   · by_cases X:c.s5≤1
     · have ⟨Y,Z,z0,z1,z2,z3⟩:=L1030 h3 ⟨by linarith only [V],by linarith only [H,K,Q],by linarith only [U],by linarith only [U,V],by linarith only [W],X⟩;have ⟨z4,z5,z6,z7,z8⟩:=L1036 h4 ⟨by linarith only [z3],by linarith only [W,Y],by linarith only [z2],by linarith only [X,Y,z2],by linarith only [H,K,Q,S,X,Y,Z,z2],by linarith only [M,T,W,Y,z0,z2],by linarith only [M,N,T,V,z0,z3]⟩;have ⟨z9,_,_,_,_,_⟩:=L1037 h5 ⟨by linarith only [z8],by linarith only [M,T,W,Y,z0,z2,z4],by linarith only [z7,z8],by linarith only [M,N,T,V,X,Y,z0,z2,z3,z4,z7,z8],by linarith only [H,K,M,N,Q,S,T,U,V,X,Y,Z,z0,z1,z2,z3,z4,z5,z8],by linarith only [K,M,N,Q,S,T,U,V,W,Y,Z,z0,z1,z2,z4,z5,z8],by linarith only [W,Y,z2,z6]⟩;linarith only [E,W,Y,z2,z6,z9]
     · have ⟨_,_,_,_,_,Y,Z,z0,z1,z2,z3,z4⟩:=L1031 h3 ⟨by linarith only [V],by linarith only [H,K,Q],by linarith only [U],by linarith only [U,V],by linarith only [X]⟩;have ⟨z5,z6,z7,_,_,z8,z9⟩:=L1038 h4 ⟨by linarith only [z4],by linarith only [X,Y],by linarith only [z3],by linarith only [Z,z3],by linarith only [H,K,M,Q,S,T,z0,z1],by linarith only [M,T,Z,z1,z3],by linarith only [M,N,T,V,z1,z4]⟩;have ⟨zA,_,_,_,_,_,_⟩:=L1025 h5 ⟨by linarith only [z9],z8,by linarith only [M,T,Z,z1,z3,z5],by linarith only [H,K,Q,S,U,Z,z0,z2,z3,z6],by linarith only [Z,z3,z7]⟩;linarith only [E,Z,z3,z7,zA]
set_option maxHeartbeats 0 in
lemma x156{a b c g k} (_c:CycB a b c g k) (_s:BSB1 a) (hne:b≠a) (_0:R1173 a b) (_1:R1189 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c;have ⟨E,_,_⟩:=_s;have ⟨F,_,_,_,H,I,_,_,K,_,_,M,_⟩:=_0;have ⟨_,_,_,_,_,_,N,_,_,O,Q,S,T⟩:=_1
 by_cases U:c.s8+c.s5≤0
 · have ⟨V,W,X,Y,Z⟩:=L1088 h3 ⟨T,S,by linarith only [F,K,N],by linarith only [O],U⟩
   by_cases z0:g.s5≤1
   · have ⟨z1,z2,z3,_,z4,z5⟩:=L1030 h4 ⟨by linarith only [Z],by linarith only [O,V],by linarith only [Y],by linarith only [T,Y,Z],by linarith only [H,I,M,Q,W],z0⟩;have ⟨z6,_,_,_,_⟩:=L1036 h5 ⟨by linarith only [z5],by linarith only [H,I,M,Q,W,z1],by linarith only [z4],by linarith only [z0,z1,z4],by linarith only [F,K,N,O,V,z0,z1,z2,z4],by linarith only [H,I,M,Q,T,W,X,z1,z3,z4],by linarith only [X,Z,z3,z5]⟩;linarith only [E,H,I,M,Q,T,W,X,z1,z3,z4,z6]
   · have ⟨_,_,_,_,_,z1,z2,z3,z4,_,z5,z6⟩:=L1031 h4 ⟨by linarith only [Z],by linarith only [O,V],by linarith only [Y],by linarith only [T,Y,Z],by linarith only [z0]⟩;have ⟨z7,_,_,_,_,_,_⟩:=L1038 h5 ⟨by linarith only [z6],by linarith only [z0,z1],by linarith only [z5],by linarith only [z2,z5],by linarith only [F,K,N,O,V,X,z3,z4],by linarith only [T,X,z2,z4,z5],by linarith only [X,Z,z4,z6]⟩;linarith only [E,T,X,z2,z4,z5,z7]
 · by_cases V:c.s8+c.s5≤1
   · have ⟨W,X,Y,Z,z0,z1⟩:=L1055 h3 ⟨T,S,by linarith only [F,K,N],by linarith only [U],V⟩
     by_cases z2:g.s5≤1
     · have ⟨z3,z4,z5,z6,_,z7,z8⟩:=L1011 h4 ⟨by linarith only [z1],by linarith only [U,W],by linarith only [T,z0,z1],by linarith only [O,T,X,z0,z1],by linarith only [H,I,M,Q,Y,z0],z2⟩;have ⟨z9,_,_,_,_,_,_⟩:=L1014 h5 ⟨by linarith only [z8],by linarith only [H,I,M,Q,Y,z0,z3],by linarith only [z7,z8],by linarith only [T,z0,z1,z2,z3,z7,z8],by linarith only [F,K,N,O,T,X,z0,z1,z2,z3,z4,z8],by linarith only [T,U,W,Z,z5,z6]⟩;linarith only [E,T,U,W,Z,z5,z6,z9]
     · have ⟨z3,z4,z5,z6,z7,_,z8,z9⟩:=L1012 h4 ⟨by linarith only [z1],by linarith only [U,W],by linarith only [z0],by linarith only [T,z0,z1],by linarith only [O,T,X,z0,z1],by linarith only [z2]⟩;have ⟨zA,_,_,_,_,_,_,_⟩:=L1017 h5 ⟨by linarith only [z9],by linarith only [z2,z3],by linarith only [z8],by linarith only [z0,z4],by linarith only [T,z0,z1,z4,z9],by linarith only [F,K,N,O,T,X,z0,z1,z4,z5,z9],by linarith only [T,U,W,Z,z6,z7]⟩;linarith only [E,T,U,W,Z,z6,z7,zA]
   · have ⟨W,X,Y,Z,z0,z1,z2⟩:=L1047 h3 ⟨T,S,by linarith only [F,K,N],by linarith only [V]⟩
     by_cases z3:g.s5≤1
     · have ⟨z4,z5,z6,z7,_,_,z8,z9⟩:=L1023 h4 ⟨by linarith only [z2],by linarith only [V,W],by linarith only [z1],by linarith only [X],by linarith only [O,Y],by linarith only [H,I,M,Q,Z],z3⟩;have ⟨zA,_,_,_,_,_,_⟩:=L1025 h5 ⟨z9,z8,by linarith only [H,I,M,Q,Z,z4],by linarith only [F,K,N,O,Y,z5],by linarith only [T,X,z0,z6,z7]⟩;linarith only [E,T,X,z0,z6,z7,zA]
     · have ⟨_,_,_,_,_,_,z4,z5,z6,z7,z8,_,_,z9,_⟩:=L1024 h4 ⟨by linarith only [z2],by linarith only [V,W],by linarith only [z1],by linarith only [X],by linarith only [O,Y],by linarith only [z3]⟩;have ⟨zA,_,_⟩:=_ivk.lin;have ⟨zB,_,_,_,_,_,_,_,_,_⟩:=L1026 h5 ⟨zA,z9,by linarith only [z3,z4],by linarith only [z5],by linarith only [F,K,N,O,Y,z6],by linarith only [T,X,z0,z7,z8]⟩;linarith only [E,T,X,z0,z7,z8,zB]
set_option maxHeartbeats 0 in
lemma x155{a b c g k} (_c:CycB a b c g k) (_s:BSB1 a) (hne:b≠a) (_0:R1173 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c;have ⟨E,_,_⟩:=_s;have ⟨F,_,_,_,H,I,K,_,M,_,_,N,O⟩:=_0
 by_cases Q:1≤b.s6
 · have ⟨S,_,T,_,U,V,W,X⟩:=L1023 h2 ⟨by linarith only [O],by linarith only [H,I],by linarith only [N],by linarith only [F,K],Q,by linarith only [F,M],by linarith only [M,O]⟩
   by_cases Y:c.s8+c.s5≤1
   · have ⟨Z,z0,z1,z2,z3,z4⟩:=L1016 h3 ⟨X,W,by linarith only [F,M,S],by linarith only [U],by linarith only [T],Y⟩;have ⟨z5,z6,_,z7,z8,_,z9,zA⟩:=L1019 h4 ⟨by linarith only [z4],by linarith only [T,Z],by linarith only [z3],by linarith only [Y,Z,z4],by linarith only [U,Y,Z,z0,z4],by linarith only [F,H,I,M,N,S,V,z1,z2]⟩;have ⟨zB,_,_,_,_,_,_,_⟩:=L1023 h5 ⟨by linarith only [zA],by linarith only [F,H,I,M,N,S,V,z1,z2,z5],by linarith only [z9],by linarith only [T,Z,z6],by linarith only [z8],by linarith only [T,Z,z7],by linarith only [Y,Z,z4,z7,zA]⟩;linarith only [E,T,Z,z7,zB]
   · have ⟨Z,z0,z1,z2,z3,z4,z5⟩:=L1025 h3 ⟨X,W,by linarith only [F,M,S],by linarith only [U],by linarith only [Y]⟩;have ⟨z6,z7,_,z8,z9,_,zA,zB⟩:=L1017 h4 ⟨by linarith only [z5],by linarith only [Y,Z],by linarith only [z4],by linarith only [z0],by linarith only [z0,z5],by linarith only [U,z0,z1,z5],by linarith only [F,H,I,M,N,S,V,z2,z3]⟩;have ⟨zC,_,_⟩:=_ivk.lin;have ⟨zD,_,_,_,_,_,_,_,_⟩:=L1020 h5 ⟨zC,zA,by linarith only [F,H,I,M,N,S,V,z2,z3,z6],by linarith only [z0,z7],by linarith only [z9],by linarith only [z0,z8],by linarith only [z0,z5,z8,zB]⟩;linarith only [E,z0,z8,zD]
 · have _1:=L1189 h2 ⟨by linarith only [O,Q],by linarith only [H,I],by linarith only [N],by linarith only [F,K],by linarith only [F,M],by linarith only [M,O,Q]⟩;exact x156 _c _s hne _0 _1
set_option maxHeartbeats 0 in
lemma x158{a b c g k} (_c:CycB a b c g k) (_s:BSB1 a) (hne:b≠a) (_0:R1175 a b) (_1:R1192 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_ivk⟩:=_c;have ⟨E,_,_⟩:=_s;have ⟨_,_,_,F,H,I,K,_,_,_,M,_⟩:=_0;have ⟨_,_,_,_,_,_,N,_,O,Q,S,T⟩:=_1
 by_cases U:c.s8+c.s5≤0
 · have ⟨V,W,X,Y,Z⟩:=L1088 h3 ⟨by linarith only [T],S,by linarith only [F,K,N],by linarith only [O],U⟩
   by_cases z0:g.s5≤1
   · have ⟨z1,z2,z3,_,z4,z5⟩:=L1030 h4 ⟨by linarith only [Z],by linarith only [O,V],by linarith only [Y],by linarith only [T,Y,Z],by linarith only [H,I,M,Q,W],z0⟩;have ⟨z6,_,_,_,_⟩:=L1036 h5 ⟨by linarith only [z5],by linarith only [H,I,M,Q,W,z1],by linarith only [z4],by linarith only [z0,z1,z4],by linarith only [F,K,N,O,V,z0,z1,z2,z4],by linarith only [H,I,M,Q,T,W,X,z1,z3,z4],by linarith only [X,Z,z3,z5]⟩;linarith only [E,H,I,M,Q,T,W,X,z1,z3,z4,z6]
   · have ⟨_,_,_,_,_,z1,z2,z3,z4,_,z5,z6⟩:=L1031 h4 ⟨by linarith only [Z],by linarith only [O,V],by linarith only [Y],by linarith only [T,Y,Z],by linarith only [z0]⟩;have ⟨z7,_,_,_,_,_,_⟩:=L1038 h5 ⟨by linarith only [z6],by linarith only [z0,z1],by linarith only [z5],by linarith only [z2,z5],by linarith only [F,K,N,O,V,X,z3,z4],by linarith only [T,X,z2,z4,z5],by linarith only [X,Z,z4,z6]⟩;linarith only [E,T,X,z2,z4,z5,z7]
 · by_cases V:c.s8+c.s5≤1
   · have ⟨W,X,Y,Z,z0,z1⟩:=L1055 h3 ⟨by linarith only [T],S,by linarith only [F,K,N],by linarith only [U],V⟩
     by_cases z2:g.s5≤1
     · have ⟨z3,z4,z5,z6,_,z7,z8⟩:=L1011 h4 ⟨by linarith only [z1],by linarith only [U,W],by linarith only [T,z0,z1],by linarith only [O,T,X,z0,z1],by linarith only [H,I,M,Q,Y,z0],z2⟩;have ⟨z9,_,_,_,_,_,_⟩:=L1014 h5 ⟨by linarith only [z8],by linarith only [H,I,M,Q,Y,z0,z3],by linarith only [z7,z8],by linarith only [T,z0,z1,z2,z3,z7,z8],by linarith only [F,K,N,O,T,X,z0,z1,z2,z3,z4,z8],by linarith only [T,U,W,Z,z5,z6]⟩;linarith only [E,T,U,W,Z,z5,z6,z9]
     · have ⟨z3,z4,z5,z6,z7,_,z8,z9⟩:=L1012 h4 ⟨by linarith only [z1],by linarith only [U,W],by linarith only [z0],by linarith only [T,z0,z1],by linarith only [O,T,X,z0,z1],by linarith only [z2]⟩;have ⟨zA,_,_,_,_,_,_,_⟩:=L1017 h5 ⟨by linarith only [z9],by linarith only [z2,z3],by linarith only [z8],by linarith only [z0,z4],by linarith only [T,z0,z1,z4,z9],by linarith only [F,K,N,O,T,X,z0,z1,z4,z5,z9],by linarith only [T,U,W,Z,z6,z7]⟩;linarith only [E,T,U,W,Z,z6,z7,zA]
   · have ⟨W,X,Y,Z,z0,z1,z2⟩:=L1047 h3 ⟨by linarith only [T],S,by linarith only [F,K,N],by linarith only [V]⟩
     by_cases z3:g.s5≤1
     · have ⟨z4,z5,z6,z7,_,_,z8,z9⟩:=L1023 h4 ⟨by linarith only [z2],by linarith only [V,W],by linarith only [z1],by linarith only [X],by linarith only [O,Y],by linarith only [H,I,M,Q,Z],z3⟩;have ⟨zA,_,_,_,_,_,_⟩:=L1025 h5 ⟨z9,z8,by linarith only [H,I,M,Q,Z,z4],by linarith only [F,K,N,O,Y,z5],by linarith only [T,X,z0,z6,z7]⟩;linarith only [E,T,X,z0,z6,z7,zA]
     · have ⟨_,_,_,_,_,_,z4,z5,z6,z7,z8,_,_,z9,_⟩:=L1024 h4 ⟨by linarith only [z2],by linarith only [V,W],by linarith only [z1],by linarith only [X],by linarith only [O,Y],by linarith only [z3]⟩;have ⟨zA,_,_⟩:=_ivk.lin;have ⟨zB,_,_,_,_,_,_,_,_,_⟩:=L1026 h5 ⟨zA,z9,by linarith only [z3,z4],by linarith only [z5],by linarith only [F,K,N,O,Y,z6],by linarith only [T,X,z0,z7,z8]⟩;linarith only [E,T,X,z0,z7,z8,zB]
set_option maxHeartbeats 0 in
lemma x157{a b c g k} (_c:CycB a b c g k) (_s:BSB1 a) (hne:b≠a) (_0:R1175 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_⟩:=_c;have ⟨E,_,_⟩:=_s;have ⟨F,_,_,H,I,K,M,N,O,_,Q,S⟩:=_0
 by_cases T:1≤b.s7
 · have _1:=L1192 h2 ⟨by linarith only [F,O,S],by linarith only [I,K],by linarith only [Q],T,by linarith only [H,M],by linarith only [M,N,O,S]⟩;exact x158 _c _s hne _0 _1
 · have ⟨U,V,W,X,Y⟩:=L1193 h2 ⟨by linarith only [F,O,S,T],by linarith only [I,K],by linarith only [Q],by linarith only [H,M],by linarith only [M,N,O,S,T]⟩
   have ⟨Z,z0,_,z1,z2,z3⟩:=L1194 h3 ⟨by linarith only [Y],X,by linarith only [H,M,U],by linarith only [I,K,Q,W],by linarith only [H,M,U,V],by linarith only [M,N,O,S,U,Y]⟩
   by_cases z4:g.s5≤1
   · have ⟨z5,z6,z7,z8,z9⟩:=L1195 h4 ⟨by linarith only [z3],by linarith only [H,M,U,V,Z],by linarith only [z2],by linarith only [Y,z2,z3],by linarith only [H,M,U,V,Z,z0],by linarith only [M,N,O,S,T,U,V,Y,Z,z3],z4⟩;have ⟨zA,_,_,_⟩:=L1035 h5 ⟨by linarith only [z9],by linarith only [H,M,U,V,Z,z0,z5],by linarith only [z8],by linarith only [M,N,O,S,T,U,V,Y,Z,z3,z4,z5,z8],by linarith only [z1,z2,z6,z7],by linarith only [H,M,U,V,Y,Z,z0,z2,z3,z5,z7,z8,z9],by linarith only [z1,z3,z6,z9]⟩;linarith only [E,z1,z2,z6,z7,zA]
   · have ⟨z5,z6,z7,z8,z9,zA⟩:=L1196 h4 ⟨by linarith only [z3],by linarith only [H,M,U,V,Z],by linarith only [z2],by linarith only [Y,z2,z3],by linarith only [M,N,O,S,T,U,V,Y,Z,z3],by linarith only [z4]⟩;have ⟨zB,_,_,_,_,_⟩:=L1060 h5 ⟨by linarith only [zA],by linarith only [z4,z5],by linarith only [z9],by linarith only [M,N,O,S,T,U,V,Y,Z,z3,z6,z9],by linarith only [z1,z2,z7,z8],by linarith only [H,M,U,V,Z,z2,z3,z6,z8,z9,zA],by linarith only [z1,z3,z7,zA]⟩;linarith only [E,z1,z2,z7,z8,zB]
set_option maxHeartbeats 0 in
lemma x159{a b c g k} (_c:CycB a b c g k) (_s:BSB1 a) (hne:b≠a) (_0:R1176 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_ivg,_⟩:=_c;have ⟨E,F,_⟩:=_s;have ⟨H,_,_,_,_,I,K,_,M,_,N,O,Q⟩:=_0
 by_cases S:b.s8≤b.s6
 · by_cases T:b.s5≤1
   · have ⟨U,_,V,W,X,Y,Z⟩:=L1011 h2 ⟨by linarith only [Q],by linarith only [F,K],by linarith only [H,O,Q],S,by linarith only [M,O],T⟩;have ⟨z0,z1,_,z2,z3,z4,z5⟩:=L1014 h3 ⟨by linarith only [Z],by linarith only [M,O,U],by linarith only [Y,Z],by linarith only [H,O,Q,T,U,Y,Z],by linarith only [T,U,X,Z],by linarith only [F,H,K,N,V,W]⟩;have ⟨z6,_,z7,z8,z9,zA⟩:=L1043 h4 ⟨by linarith only [z5],by linarith only [F,H,K,N,V,W,z0],by linarith only [z4],by linarith only [I,K,N,V,W,z0,z4],by linarith only [F,H,K,N,O,Q,T,U,V,W,Z,z0,z1,z4,z5],by linarith only [H,O,Q,T,U,Y,Z,z1,z3,z5],by linarith only [M,O,U,z1,z2],by linarith only [H,O,Q,T,U,Z,z2,z5]⟩;have ⟨zB,_,_,_,_⟩:=L1077 h5 ⟨by linarith only [zA],z9,by linarith only [M,O,U,z1,z2,z6],by linarith only [H,O,Q,T,U,Z,z1,z2,z5,z6,zA],by linarith only [F,H,K,N,O,Q,T,U,V,W,Z,z0,z1,z2,z5,z6,z8,zA],by linarith only [M,O,U,z1,z2,z6,z7],by linarith only [H,O,Q,T,U,Z,z1,z5,z7,zA]⟩;linarith only [E,M,O,U,z1,z2,z6,z7,zB]
   · have ⟨U,V,_,W,X,Y,Z,z0⟩:=L1012 h2 ⟨by linarith only [Q],by linarith only [F,K],by linarith only [O],by linarith only [H,O,Q],S,by linarith only [T]⟩
     have ⟨z1,z2,_,z3,z4,_,z5,z6⟩:=L1017 h3 ⟨by linarith only [z0],by linarith only [T,U],by linarith only [Z],by linarith only [O,V],by linarith only [H,O,Q,V,z0],by linarith only [V,Y,z0],by linarith only [F,H,K,N,W,X]⟩;have ⟨z7,_,_⟩:=_ivg.lin
     have ⟨z8,z9,zA,_,_,_,zB,zC⟩:=L1044 h4 ⟨z7,z5,by linarith only [F,H,K,N,W,X,z1],by linarith only [I,K,N,W,X,z1,z6],by linarith only [I,K,N,O,V,W,X,z1,z2,z6],by linarith only [I,K,N,W,X,z1,z4,z6],by linarith only [F,K,N,O,V,W,X,z1,z3],by linarith only [H,O,Q,V,z0,z3,z6]⟩
     by_cases zD:k.s5≤1
     · have ⟨zE,_,_,_,_,_⟩:=L1081 h5 ⟨by linarith only [zC],zB,by linarith only [F,K,N,O,V,W,X,z1,z3,z8],by linarith only [I,K,N,O,Q,V,W,X,z0,z1,z3,z6,z8,zC],by linarith only [I,K,N,O,Q,V,W,X,z0,z1,z3,z4,z6,z8,z9,zC],by linarith only [F,H,K,N,O,V,W,X,z1,z3,z8,zA],zD⟩;linarith only [E,F,K,N,O,V,W,X,z1,z3,z8,zA,zE]
     · have ⟨zE,_,_,_,_,_,_⟩:=L1082 h5 ⟨by linarith only [zC],zB,by linarith only [F,K,N,O,V,W,X,z1,z3,z8],by linarith only [I,K,N,O,Q,V,W,X,z0,z1,z3,z6,z8,zC],by linarith only [I,K,N,O,Q,V,W,X,z0,z1,z3,z4,z6,z8,z9,zC],by linarith only [zD]⟩;linarith only [E,zD,zE]
 · by_cases T:b.s6+b.s5≤1
   · have ⟨U,V,W,X,Y,Z⟩:=L1146 h2 ⟨by linarith only [Q],by linarith only [F,K],by linarith only [H,O,Q],by linarith only [M,O],by linarith only [S],T⟩;have ⟨z0,z1,z2,z3,z4⟩:=L1121 h3 ⟨by linarith only [Z],by linarith only [M,O,U],by linarith only [Y],by linarith only [Y,Z],by linarith only [F,H,K,N,O,Q,W],by linarith only [I,K,N,S,V,W,Z]⟩;have ⟨z5,z6,z7,z8⟩:=L1039 h4 ⟨by linarith only [z4],by linarith only [F,H,K,N,O,Q,W,z0],by linarith only [z3],by linarith only [M,O,U,X,Y,z1,z2],by linarith only [I,K,N,S,V,W,Z,z0,z3,z4]⟩;have ⟨z9,_,_,_,_⟩:=L1198 h5 ⟨by linarith only [z8],by linarith only [M,O,U,X,Y,z1,z2,z5],by linarith only [z7],by linarith only [z7,z8],by linarith only [H,O,Q,T,U,X,Y,Z,z1,z2,z4,z5,z8],by linarith only [F,H,K,N,O,Q,W,z0,z3,z6]⟩;linarith only [F,H,K,N,O,Q,W,z0,z3,z6,z9]
   · have ⟨U,V,W,X,Y,Z,z0⟩:=L1197 h2 ⟨by linarith only [Q],by linarith only [F,K],by linarith only [H,O,Q],by linarith only [S],by linarith only [T]⟩
     have ⟨z1,z2,z3,z4,_,z5,z6⟩:=L1053 h3 ⟨by linarith only [z0],by linarith only [T,U],by linarith only [Z],by linarith only [S,V],by linarith only [F,H,K,N,O,Q,X],by linarith only [I,K,N,S,W,X,z0]⟩
     have ⟨z7,z8,z9,_,zA,zB⟩:=L1016 h4 ⟨by linarith only [z6],z5,by linarith only [F,H,K,N,O,Q,X,z1],by linarith only [S,V,Y,z2],by linarith only [z0,z3],by linarith only [z3,z6]⟩
     by_cases zC:k.s5≤1
     · have ⟨zD,_,_,_,_,_⟩:=L1067 h5 ⟨by linarith only [zB],by linarith only [z0,z3,z7],by linarith only [zA],by linarith only [z3,z6,z7,zB],by linarith only [S,V,Y,z2,z4,z8,z9],by linarith only [H,O,Q,V,Y,z0,z2,z3,z4,z7,z8,zB],zC⟩;linarith only [E,S,V,Y,z2,z4,z8,z9,zD]
     · have ⟨zD,_,_,_,_,_,_⟩:=L1068 h5 ⟨by linarith only [zB],by linarith only [z0,z3,z7],by linarith only [zA],by linarith only [z3,z6,z7,zB],by linarith only [S,V,Y,z2,z3,z4,z6,z7,z8,zB],by linarith only [H,O,Q,V,Y,z0,z2,z3,z4,z7,z8,zB],by linarith only [zC]⟩;linarith only [E,zC,zD]
set_option maxHeartbeats 0 in
lemma x161{a b c g k} (_c:CycB a b c g k) (_s:BSB1 a) (hne:b≠a) (_0:R1177 a b) (_1:R1199 b c):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_ivc,_,_⟩:=_c;have ⟨E,_,_⟩:=_s;have ⟨F,_,_,_,_,_,H,_,_,_,I,_,_⟩:=_0;have ⟨K,_,_,_,M,N,O,Q,S,T,_,U,V⟩:=_1;have ⟨W,_,_⟩:=_ivc.lin
 by_cases X:1≤c.s7
 · have ⟨Y,Z,z0,_,_,_,_,z1,z2⟩:=L1020 h3 ⟨W,U,by linarith only [M,N],X,by linarith only [K,O],by linarith only [F,H,I,S],by linarith only [H,I,K,Q,S]⟩
   by_cases z3:g.s5≤1
   · have ⟨z4,z5,z6,_,_,z7,z8⟩:=L1021 h4 ⟨z2,z1,by linarith only [F,H,I,S,Y],by linarith only [T,Z],by linarith only [z0],z3⟩
     by_cases z9:k.s5≤1
     · have ⟨zA,_,_,_,_,_,_,_⟩:=L1027 h5 ⟨by linarith only [z8],by linarith only [z0,z4],by linarith only [z7],by linarith only [K,O,T,Z,z5],by linarith only [z6],z9⟩;linarith only [E,z6,zA]
     · have ⟨zA,_,_,_,_,_,_,_,_⟩:=L1028 h5 ⟨by linarith only [z8],by linarith only [z0,z4],by linarith only [z7],by linarith only [K,O,T,Z,z5],by linarith only [z9]⟩;linarith only [E,z9,zA]
   · have ⟨z4,z5,z6,z7,_,_,z8,z9⟩:=L1022 h4 ⟨z2,z1,by linarith only [F,H,I,S,Y],by linarith only [T,Z],by linarith only [z3]⟩
     by_cases zA:k.s5≤1
     · have ⟨zB,_,_,_,_,_,_,_⟩:=L1023 h5 ⟨by linarith only [z9],by linarith only [z3,z4],by linarith only [z8],by linarith only [z5],by linarith only [K,O,T,Z,z6],by linarith only [z7],zA⟩;linarith only [E,z7,zB]
     · have ⟨_,_,_,_,_,_,zB,_,_,_,_,_,_,_,_⟩:=L1024 h5 ⟨by linarith only [z9],by linarith only [z3,z4],by linarith only [z8],by linarith only [z5],by linarith only [K,O,T,Z,z6],by linarith only [zA]⟩;linarith only [E,zA,zB]
 · have ⟨Y,Z,z0,z1,_,_,z2,z3⟩:=L1124 h3 ⟨by linarith only [V,X],U,by linarith only [M,N],by linarith only [K,O],by linarith only [F,H,I,S],by linarith only [H,I,K,Q,S,X]⟩
   have ⟨z4,z5,z6,_,_,z7,z8⟩:=L1021 h4 ⟨by linarith only [z3],z2,by linarith only [F,H,I,S,Y],by linarith only [T,Z],by linarith only [X,z0],by linarith only [z0,z3]⟩
   by_cases z9:k.s5≤1
   · have ⟨zA,_,_,_,_,_,_⟩:=L1125 h5 ⟨by linarith only [z8],by linarith only [X,z0,z4],by linarith only [z7],by linarith only [K,O,T,Z,z5,z6],by linarith only [O,T,X,Z,z1,z5,z8],z9⟩;linarith only [E,K,O,T,Z,z5,z6,zA]
   · have ⟨zA,_,_,_,_,_,_,_⟩:=L1126 h5 ⟨by linarith only [z8],by linarith only [X,z0,z4],by linarith only [z7],by linarith only [K,O,T,Z,z5],by linarith only [O,T,X,Z,z1,z5,z8],by linarith only [z9]⟩;linarith only [E,z9,zA]
set_option maxHeartbeats 0 in
lemma x160{a b c g k} (_c:CycB a b c g k) (_s:BSB1 a) (hne:b≠a) (_0:R1177 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_ivc,_,_ivk⟩:=_c;have ⟨E,_,_⟩:=_s;have ⟨F,_,_,_,H,I,K,_,M,_,N,O,Q⟩:=_0
 by_cases S:1≤b.s6
 · by_cases T:b.s5≤1
   · have ⟨U,_,V,W,X,_,Y,Z⟩:=L1023 h2 ⟨by linarith only [Q],by linarith only [H,I],by linarith only [O],by linarith only [F,K],S,by linarith only [F,M],T⟩
     have ⟨z0,z1,z2,z3,_,z4,z5⟩:=L1025 h3 ⟨Z,Y,by linarith only [F,M,U],by linarith only [X],by linarith only [F,K,N,V,W]⟩
     by_cases z6:g.s5≤1
     · have ⟨z7,_,z8,z9,_,zA,zB⟩:=L1015 h4 ⟨by linarith only [z5],by linarith only [F,K,N,V,W,z0],by linarith only [z4],by linarith only [z1,z5],by linarith only [X,z1,z2,z5],by linarith only [z1,z3],z6⟩;have ⟨zC,_,_,_,_,_⟩:=L1016 h5 ⟨by linarith only [zB],zA,by linarith only [z1,z3,z7],by linarith only [z9],by linarith only [z1,z8],by linarith only [z1,z5,z8,zB]⟩;linarith only [E,z1,z8,zC]
     · have ⟨z7,z8,_,z9,zA,_,zB,zC⟩:=L1017 h4 ⟨by linarith only [z5],by linarith only [F,K,N,V,W,z0],by linarith only [z4],by linarith only [z1],by linarith only [z1,z5],by linarith only [X,z1,z2,z5],by linarith only [z6]⟩;have ⟨zD,_,_⟩:=_ivk.lin;have ⟨zE,_,_,_,_,_,_,_,_⟩:=L1020 h5 ⟨zD,zB,by linarith only [z6,z7],by linarith only [z1,z8],by linarith only [zA],by linarith only [z1,z9],by linarith only [z1,z5,z9,zC]⟩;linarith only [E,z1,z9,zE]
   · have ⟨_,_,_,_,_,_,U,V,_,W,X,Y,_,Z,_⟩:=L1024 h2 ⟨by linarith only [Q],by linarith only [H,I],by linarith only [O],by linarith only [F,K],S,by linarith only [T]⟩;have ⟨z0,_,_⟩:=_ivc.lin
     have ⟨z1,z2,z3,z4,_,z5,_,_,z6,z7⟩:=L1026 h3 ⟨z0,Z,by linarith only [T,U],by linarith only [V],by linarith only [Y],by linarith only [F,K,N,W,X]⟩
     by_cases z8:g.s5≤1
     · have ⟨z9,zA,zB,_,_,_,_,zC,zD⟩:=L1020 h4 ⟨z7,z6,by linarith only [F,K,N,W,X,z1],by linarith only [z2],by linarith only [Y,z3],by linarith only [z4],z8⟩
       by_cases zE:k.s5≤1
       · have ⟨zF,_,_,_,_,_,_⟩:=L1021 h5 ⟨zD,zC,by linarith only [z4,z9],by linarith only [Y,z3,z5,zA],by linarith only [zB],zE⟩;linarith only [E,zB,zF]
       · have ⟨zF,_,_,_,_,_,_,_⟩:=L1022 h5 ⟨zD,zC,by linarith only [z4,z9],by linarith only [Y,z3,z5,zA],by linarith only [zE]⟩;linarith only [E,zE,zF]
     · have ⟨z9,zA,zB,zC,_,_,_,_,zD,zE⟩:=L1026 h4 ⟨z7,z6,by linarith only [F,K,N,W,X,z1],by linarith only [z2],by linarith only [Y,z3],by linarith only [z8]⟩
       by_cases zF:k.s5≤1
       · have ⟨zG,_,_,_,_,_,_,_,_⟩:=L1020 h5 ⟨zE,zD,by linarith only [z8,z9],by linarith only [zA],by linarith only [Y,z3,z5,zB],by linarith only [zC],zF⟩;linarith only [E,zC,zG]
       · have ⟨zG,_,_,_,_,_,_,_,_,_⟩:=L1026 h5 ⟨zE,zD,by linarith only [z8,z9],by linarith only [zA],by linarith only [Y,z3,z5,zB],by linarith only [zF]⟩;linarith only [E,zF,zG]
 · by_cases T:b.s6+b.s5≤1
   · have ⟨_,_,_,_,_,_,U,V,W,X,_,Y,Z⟩:=L1189 h2 ⟨by linarith only [Q,S],by linarith only [H,I],by linarith only [O],by linarith only [F,K],by linarith only [F,M],T⟩
     have ⟨z0,z1,_,z2,z3,z4⟩:=L1055 h3 ⟨Z,Y,by linarith only [F,M,U],by linarith only [F,K,N,W],by linarith only [K,N,S,V,W,Z]⟩
     by_cases z5:g.s8+g.s5≤1
     · have ⟨z6,z7,z8,_,z9,zA⟩:=L1056 h4 ⟨by linarith only [z4],by linarith only [F,K,N,W,z0],by linarith only [z3],by linarith only [F,M,U,X,z1],z5⟩;have ⟨zB,_,_,_,_,_⟩:=L1041 h5 ⟨by linarith only [zA],by linarith only [F,M,U,X,z1,z6],by linarith only [z9],by linarith only [z9,zA],by linarith only [F,K,N,W,z0,z2,z7,z8]⟩;linarith only [F,K,N,W,z0,z2,z7,z8,zB]
     · by_cases z6:g.s5≤1
       · have ⟨z7,z8,z9,zA,_,zB,zC⟩:=L1011 h4 ⟨by linarith only [z4],by linarith only [F,K,N,W,z0],by linarith only [Z,z3,z4],by linarith only [X,Z,z1,z3,z4],by linarith only [z5],z6⟩;have ⟨zD,_,_,_,_,_,_⟩:=L1014 h5 ⟨by linarith only [zC],by linarith only [z5,z7],by linarith only [zB,zC],by linarith only [Z,z3,z4,z6,z7,zB,zC],by linarith only [F,M,U,X,Z,z1,z3,z4,z6,z7,z8,zC],by linarith only [F,K,N,W,z0,z2,z9,zA]⟩;linarith only [F,K,N,W,z0,z2,z9,zA,zD]
       · have ⟨z7,z8,z9,zA,zB,_,zC,zD⟩:=L1012 h4 ⟨by linarith only [z4],by linarith only [F,K,N,W,z0],by linarith only [z3],by linarith only [Z,z3,z4],by linarith only [X,Z,z1,z3,z4],by linarith only [z6]⟩;have ⟨zE,_,_,_,_,_,_,_⟩:=L1017 h5 ⟨by linarith only [zD],by linarith only [z6,z7],by linarith only [zC],by linarith only [z3,z8],by linarith only [Z,z3,z4,z8,zD],by linarith only [F,M,U,X,Z,z1,z3,z4,z8,z9,zD],by linarith only [F,K,N,W,z0,z2,zA,zB]⟩;linarith only [F,K,N,W,z0,z2,zA,zB,zE]
   · have _1:=L1199 h2 ⟨by linarith only [Q,S],by linarith only [H,I],by linarith only [O],by linarith only [F,K],by linarith only [T]⟩;exact x161 _c _s hne _0 _1
set_option maxHeartbeats 0 in
lemma x162{a b c g k} (_c:CycB a b c g k) (_s:BSB1 a) (hne:b≠a) (_0:R1178 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_⟩:=_c;have ⟨E,F,_⟩:=_s;have ⟨H,_,_,_,I,K,_,_,M,N,O⟩:=_0
 by_cases Q:b.s6+b.s5≤1
 · have ⟨S,T,U,V⟩:=L1200 h2 ⟨by linarith only [O],by linarith only [F,K],by linarith only [N],by linarith only [H,N,O],by linarith only [F,H,K,M],Q⟩;have ⟨W,X,Y,Z⟩:=L1201 h3 ⟨by linarith only [V],by linarith only [F,H,K,M,S],by linarith only [U],by linarith only [U,V],by linarith only [N,T,U,V],by linarith only [H,N,O,T,U,V],by linarith only [M,O,Q,S,V]⟩;have ⟨z0,z1,z2,z3⟩:=L1202 h4 ⟨by linarith only [Z],by linarith only [F,K,M,N,S,T,W],by linarith only [Y],by linarith only [M,N,O,Q,S,T,V,W,Z],by linarith only [Y,Z],by linarith only [U,X,Y],by linarith only [U,V,X,Z]⟩;have ⟨z4,_,_,_⟩:=L1147 h5 ⟨by linarith only [z3],by linarith only [U,X,Y,z0],by linarith only [z2],by linarith only [z2,z3],by linarith only [F,K,M,N,S,T,U,V,W,X,Y,Z,z0,z1,z3],by linarith only [M,N,O,Q,S,T,V,W,Z,z1,z3]⟩;linarith only [F,K,M,N,S,T,U,W,X,Y,z0,z1,z4]
 · by_cases S:b.s5≤1
   · have ⟨T,U,V,W,X⟩:=L1195 h2 ⟨by linarith only [O],by linarith only [F,K],by linarith only [N],by linarith only [H,N,O],by linarith only [Q],by linarith only [I,K,O],S⟩;have ⟨Y,Z,z0,z1⟩:=L1035 h3 ⟨by linarith only [X],by linarith only [Q,T],by linarith only [W],by linarith only [I,K,O,S,T,W],by linarith only [M,N,U,V],by linarith only [H,N,O,Q,T,V,W,X],by linarith only [M,O,U,X]⟩;have ⟨z2,z3,z4,z5,z6⟩:=L1059 h4 ⟨by linarith only [z1],by linarith only [M,N,U,V,Y],by linarith only [z0,z1],by linarith only [M,N,O,U,V,X,Y,z0,z1],by linarith only [Q,T,W,Z]⟩;have ⟨z7,_,_,_,_⟩:=L1078 h5 ⟨by linarith only [z6],by linarith only [Q,T,W,Z,z2],by linarith only [z5],by linarith only [Q,T,W,Z,z2,z5,z6],by linarith only [M,N,U,V,Y,z0,z3,z4],by linarith only [I,K,O,S,T,W,Z,z1,z2,z5,z6]⟩;linarith only [E,M,N,U,V,Y,z0,z3,z4,z7]
   · have ⟨T,U,V,W,X,Y⟩:=L1196 h2 ⟨by linarith only [O],by linarith only [F,K],by linarith only [N],by linarith only [H,N,O],by linarith only [I,K,O],by linarith only [S]⟩
     have ⟨Z,z0,z1,_,z2,z3⟩:=L1060 h3 ⟨by linarith only [Y],by linarith only [S,T],by linarith only [X],by linarith only [I,K,O,U,X],by linarith only [M,N,V,W],by linarith only [F,H,K,N,O,U,W,X,Y],by linarith only [M,O,V,Y]⟩
     have ⟨z4,z5,z6,_,z7,z8⟩:=L1061 h4 ⟨by linarith only [z3],z2,by linarith only [M,N,V,W,Z],by linarith only [z1],by linarith only [z1,z3],by linarith only [F,K,U,X,z0]⟩
     by_cases z9:k.s6+k.s5≤1
     · have ⟨zA,_,_,_,_⟩:=L1090 h5 ⟨by linarith only [z8],by linarith only [F,K,U,X,z0,z4],by linarith only [z7],by linarith only [z1,z5,z6],by linarith only [z1,z3,z5,z8],z9⟩;linarith only [E,z1,z5,z6,zA]
     · have ⟨zA,_,_,_,_,_⟩:=L1091 h5 ⟨by linarith only [z8],by linarith only [F,K,U,X,z0,z4],by linarith only [z7],by linarith only [z1,z5],by linarith only [z1,z3,z5,z8],by linarith only [z9]⟩;linarith only [E,z9,zA]
set_option maxHeartbeats 0 in
lemma x163{a b c g k} (_c:CycB a b c g k) (_s:BSB1 a) (hne:b≠a) (_0:R1179 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_ivc,_,_⟩:=_c;have ⟨E,_,_⟩:=_s;have ⟨F,_,_,H,I,K,M,_,_,N,O,Q⟩:=_0
 by_cases S:b.s6+b.s5≤1
 · have ⟨T,U,_,V,W⟩:=L1203 h2 ⟨by linarith only [Q],by linarith only [I,K],by linarith only [O],by linarith only [F,N],by linarith only [H,M,N,Q],S⟩
   by_cases X:1≤c.s8+c.s7
   · have ⟨Y,Z,_,z0,z1,z2⟩:=L1194 h3 ⟨by linarith only [W],V,by linarith only [H,M,N,T],X,by linarith only [U],by linarith only [N,Q,S,T,W]⟩
     by_cases z3:g.s5≤1
     · have ⟨z4,z5,z6,_,z7,z8⟩:=L1030 h4 ⟨by linarith only [z2],by linarith only [U,Y],by linarith only [z1],by linarith only [W,z1,z2],by linarith only [W,Z],z3⟩;have ⟨z9,_,_,_,_⟩:=L1036 h5 ⟨by linarith only [z8],by linarith only [W,Z,z4],by linarith only [z7],by linarith only [z3,z4,z7],by linarith only [H,M,N,T,U,Y,z3,z4,z5,z7],by linarith only [W,Z,z0,z4,z6,z7],by linarith only [z0,z2,z6,z8]⟩;linarith only [E,W,Z,z0,z4,z6,z7,z9]
     · have ⟨_,_,_,_,_,z4,z5,z6,z7,_,z8,z9⟩:=L1031 h4 ⟨by linarith only [z2],by linarith only [U,Y],by linarith only [z1],by linarith only [W,z1,z2],by linarith only [z3]⟩;have ⟨zA,_,_,_,_,_,_⟩:=L1038 h5 ⟨by linarith only [z9],by linarith only [z3,z4],by linarith only [z8],by linarith only [z5,z8],by linarith only [H,M,N,T,U,Y,z0,z6,z7],by linarith only [W,z0,z5,z7,z8],by linarith only [z0,z2,z7,z9]⟩;linarith only [E,W,z0,z5,z7,z8,zA]
   · have ⟨Y,Z,z0,z1,z2⟩:=L1204 h3 ⟨by linarith only [W],V,by linarith only [H,M,N,T],by linarith only [U],by linarith only [N,Q,S,T,W,X]⟩;have ⟨z3,_,z4,z5⟩:=L1187 h4 ⟨by linarith only [X,z0,z2],by linarith only [U,Y],by linarith only [z1],by linarith only [W,z1,z2],by linarith only [H,M,N,T,U,Y],by linarith only [X,z0,z2]⟩;have ⟨z6,_,_,_⟩:=L1032 h5 ⟨by linarith only [z5],by linarith only [H,M,N,T,U,Y,z3],by linarith only [z4],by linarith only [H,M,N,T,U,Y,Z,z3],by linarith only [z4,z5]⟩;linarith only [H,M,N,T,U,Y,Z,z3,z6]
 · by_cases T:b.s5≤1
   · have ⟨U,V,W,_,X,Y⟩:=L1070 h2 ⟨by linarith only [Q],by linarith only [I,K],by linarith only [O],by linarith only [N,Q],by linarith only [S],by linarith only [M,N,Q],T⟩
     have ⟨Z,z0,z1,_,z2,z3⟩:=L1016 h3 ⟨by linarith only [Y],X,by linarith only [S,U],by linarith only [W],by linarith only [F,N,V],by linarith only [N,Q,V,Y]⟩
     by_cases z4:g.s5≤1
     · have ⟨z5,z6,z7,_,z8,z9⟩:=L1067 h4 ⟨by linarith only [z3],by linarith only [F,N,V,Z],by linarith only [z2],by linarith only [N,Q,V,Y,Z,z3],by linarith only [W,z0,z1],by linarith only [F,N,V,W,Y,Z,z0,z3],z4⟩;have ⟨zA,_,_,_,_,_⟩:=L1069 h5 ⟨by linarith only [z9],by linarith only [W,z0,z1,z5],by linarith only [z8,z9],by linarith only [F,N,V,Z,z6,z7],by linarith only [z7,z8,z9],by linarith only [N,Q,V,Y,Z,z3,z6,z9]⟩;linarith only [F,N,V,Z,z6,z7,zA]
     · have ⟨z5,z6,z7,z8,_,z9,zA⟩:=L1068 h4 ⟨by linarith only [z3],by linarith only [F,N,V,Z],by linarith only [z2],by linarith only [N,Q,V,Y,Z,z3],by linarith only [N,Q,V,W,Y,Z,z0,z3],by linarith only [F,N,V,W,Y,Z,z0,z3],by linarith only [z4]⟩;have ⟨zB,_,_,_,_,_,_⟩:=L1065 h5 ⟨by linarith only [zA],by linarith only [z4,z5],by linarith only [z9],by linarith only [W,z0,z6],by linarith only [F,N,V,Z,z7,z8],by linarith only [z8,zA],by linarith only [N,Q,V,Y,Z,z3,z7,zA]⟩;linarith only [F,N,V,Z,z7,z8,zB]
   · have ⟨U,V,W,X,_,Y,Z⟩:=L1071 h2 ⟨by linarith only [Q],by linarith only [I,K],by linarith only [O],by linarith only [F,N],by linarith only [N,Q],by linarith only [H,M,N,Q],by linarith only [M,N,Q],by linarith only [T]⟩;have ⟨z0,_,_⟩:=_ivc.lin
     have ⟨z1,z2,z3,_,z4,_,_,z5,z6⟩:=L1020 h3 ⟨z0,Y,by linarith only [T,U],by linarith only [H,M,V],by linarith only [X],by linarith only [F,N,W],by linarith only [N,Q,W,Z]⟩
     by_cases z7:g.s5≤1
     · have ⟨z8,z9,zA,_,_,zB,zC⟩:=L1021 h4 ⟨z6,z5,by linarith only [F,N,W,z1],by linarith only [X,z2],by linarith only [z3],z7⟩
       by_cases zD:k.s5≤1
       · have ⟨zE,_,_,_,_,_,_⟩:=L1125 h5 ⟨by linarith only [zC],by linarith only [z3,z8],by linarith only [zB],by linarith only [X,z2,z4,z9,zA],by linarith only [X,Z,z2,z4,z9,zC],zD⟩;linarith only [E,X,z2,z4,z9,zA,zE]
       · have ⟨zE,_,_,_,_,_,_,_⟩:=L1126 h5 ⟨by linarith only [zC],by linarith only [z3,z8],by linarith only [zB],by linarith only [X,z2,z4,z9],by linarith only [X,Z,z2,z4,z9,zC],by linarith only [zD]⟩;linarith only [E,zD,zE]
     · have ⟨z8,z9,zA,zB,_,_,zC,zD⟩:=L1022 h4 ⟨z6,z5,by linarith only [F,N,W,z1],by linarith only [X,z2],by linarith only [z7]⟩
       by_cases zE:k.s5≤1
       · have ⟨zF,_,_,_,_,_,_⟩:=L1065 h5 ⟨by linarith only [zD],by linarith only [z7,z8],by linarith only [zC],by linarith only [z9],by linarith only [X,z2,z4,zA,zB],by linarith only [X,Z,z2,z4,zA,zD],zE⟩;linarith only [E,X,z2,z4,zA,zB,zF]
       · have ⟨zF,_,_,_,_,_,_,_⟩:=L1127 h5 ⟨by linarith only [zD],by linarith only [z7,z8],by linarith only [zC],by linarith only [z9],by linarith only [X,z2,z4,zA],by linarith only [X,Z,z2,z4,zA,zD],by linarith only [zE]⟩;linarith only [E,zE,zF]
set_option maxHeartbeats 0 in
lemma x164{a b c g k} (_c:CycB a b c g k) (_s:BSB1 a) (hne:b≠a) (_0:R1181 a b):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_⟩:=_c;have ⟨E,_,_⟩:=_s;have ⟨_,_,F,_,H,I,K,_,M,N,O,Q⟩:=_0
 by_cases S:b.s6+b.s5≤1
 · have ⟨T,U,_,V,W⟩:=L1203 h2 ⟨by linarith only [Q],by linarith only [H,I],by linarith only [O],by linarith only [F,K],by linarith only [F,K,M,N],S⟩
   by_cases X:1≤c.s8+c.s7
   · have ⟨Y,Z,_,z0,z1,z2⟩:=L1194 h3 ⟨by linarith only [W],V,by linarith only [F,K,M,T],X,by linarith only [U],by linarith only [K,N,S,T,W]⟩
     by_cases z3:g.s5≤1
     · have ⟨z4,z5,z6,_,z7,z8⟩:=L1030 h4 ⟨by linarith only [z2],by linarith only [U,Y],by linarith only [z1],by linarith only [W,z1,z2],by linarith only [W,Z],z3⟩;have ⟨z9,_,_,_,_⟩:=L1036 h5 ⟨by linarith only [z8],by linarith only [W,Z,z4],by linarith only [z7],by linarith only [z3,z4,z7],by linarith only [F,K,M,T,U,Y,z3,z4,z5,z7],by linarith only [W,Z,z0,z4,z6,z7],by linarith only [z0,z2,z6,z8]⟩;linarith only [E,W,Z,z0,z4,z6,z7,z9]
     · have ⟨_,_,_,_,_,z4,z5,z6,z7,_,z8,z9⟩:=L1031 h4 ⟨by linarith only [z2],by linarith only [U,Y],by linarith only [z1],by linarith only [W,z1,z2],by linarith only [z3]⟩;have ⟨zA,_,_,_,_,_,_⟩:=L1038 h5 ⟨by linarith only [z9],by linarith only [z3,z4],by linarith only [z8],by linarith only [z5,z8],by linarith only [F,K,M,T,U,Y,z0,z6,z7],by linarith only [W,z0,z5,z7,z8],by linarith only [z0,z2,z7,z9]⟩;linarith only [E,W,z0,z5,z7,z8,zA]
   · have ⟨Y,Z,z0,z1,z2⟩:=L1204 h3 ⟨by linarith only [W],V,by linarith only [F,K,M,T],by linarith only [U],by linarith only [K,N,S,T,W,X]⟩;have ⟨z3,_,z4,z5⟩:=L1187 h4 ⟨by linarith only [X,z0,z2],by linarith only [U,Y],by linarith only [z1],by linarith only [W,z1,z2],by linarith only [F,K,M,T,U,Y],by linarith only [X,z0,z2]⟩;have ⟨z6,_,_,_⟩:=L1032 h5 ⟨by linarith only [z5],by linarith only [F,K,M,T,U,Y,z3],by linarith only [z4],by linarith only [F,K,M,T,U,Y,Z,z3],by linarith only [z4,z5]⟩;linarith only [E,F,K,M,T,U,Y,Z,z3,z6]
 · have ⟨T,U,V,_,W,X⟩:=L1075 h2 ⟨by linarith only [Q],by linarith only [H,I],by linarith only [O],by linarith only [F,K],by linarith only [S],by linarith only [K,N,Q]⟩
   have ⟨Y,Z,_,z0,z1,z2⟩:=L1055 h3 ⟨by linarith only [X],W,by linarith only [S,T],by linarith only [F,K,U],by linarith only [K,N,U,X]⟩
   by_cases z3:g.s8+g.s5≤1
   · have ⟨z4,z5,z6,_,z7,z8⟩:=L1056 h4 ⟨by linarith only [z2],by linarith only [F,K,U,Y],by linarith only [z1],by linarith only [S,T,V,Z],z3⟩;have ⟨z9,_,_,_,_,_⟩:=L1041 h5 ⟨by linarith only [z8],by linarith only [S,T,V,Z,z4],by linarith only [z7],by linarith only [z7,z8],by linarith only [F,K,U,Y,z0,z5,z6]⟩;linarith only [F,K,U,Y,z0,z5,z6,z9]
   · by_cases z4:g.s5≤1
     · have ⟨z5,z6,z7,z8,_,z9,zA⟩:=L1011 h4 ⟨by linarith only [z2],by linarith only [F,K,U,Y],by linarith only [X,z1,z2],by linarith only [V,X,Z,z1,z2],by linarith only [z3],z4⟩;have ⟨zB,_,_,_,_,_,_⟩:=L1014 h5 ⟨by linarith only [zA],by linarith only [z3,z5],by linarith only [z9,zA],by linarith only [X,z1,z2,z4,z5,z9,zA],by linarith only [S,T,V,X,Z,z1,z2,z4,z5,z6,zA],by linarith only [F,K,U,Y,z0,z7,z8]⟩;linarith only [F,K,U,Y,z0,z7,z8,zB]
     · have ⟨z5,z6,z7,z8,z9,_,zA,zB⟩:=L1012 h4 ⟨by linarith only [z2],by linarith only [F,K,U,Y],by linarith only [z1],by linarith only [X,z1,z2],by linarith only [V,X,Z,z1,z2],by linarith only [z4]⟩;have ⟨zC,_,_,_,_,_,_,_⟩:=L1017 h5 ⟨by linarith only [zB],by linarith only [z4,z5],by linarith only [zA],by linarith only [z1,z6],by linarith only [X,z1,z2,z6,zB],by linarith only [S,T,V,X,Z,z1,z2,z6,z7,zB],by linarith only [F,K,U,Y,z0,z8,z9]⟩;linarith only [F,K,U,Y,z0,z8,z9,zC]
set_option maxHeartbeats 0 in
lemma no_b_c9_0{a b c g k}(_c:CycB a b c g k)(_s:BSB0 a)(hne:b≠a):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_iva,_ivb,_,_,_⟩:=_c;have ⟨E,F,H⟩:=_s
 by_cases I:1≤a.c8
 · by_cases K:2≤a.s8
   · by_cases M:1≤a.s7
     · by_cases N:1≤a.s6
       · by_cases O:a.s5≤1
         · have _0:=L983 h1 ⟨by linarith only [E,H],F,K,M,N,O⟩;exact x124 _c _s hne _0
         · have _0:=L984 h1 ⟨by linarith only [E,H],K,M,N,by linarith only [O]⟩;exact x125 _c _s hne _0
       · by_cases O:a.s6+a.s5≤1
         · have _0:=L985 h1 ⟨by linarith only [E,H,N],F,K,M,O⟩;exact x127 _c _s hne _0
         · have _0:=L986 h1 ⟨by linarith only [E,H,N],K,M,by linarith only [O]⟩;exact x129 _c _s hne _0
     · by_cases N:1≤a.s7+a.s6
       · by_cases O:a.s7+a.s5≤1
         · have ⟨Q,_,S,T,_,U,V⟩:=L987 h1 ⟨by linarith only [E,H,M],F,K,N,O⟩
           have ⟨W,_,X,_,Y,Z,z0⟩:=L1011 h2 ⟨by linarith only [V],by linarith only [F,Q],by linarith only [U,V],by linarith only [T,U,V],by linarith only [M,S,U],by linarith only [S,V]⟩
           by_cases z1:c.s5≤1
           · have ⟨z2,_,z3,z4,z5,z6⟩:=L1013 h3 ⟨by linarith only [z0],by linarith only [M,S,U,W],by linarith only [Z,z0],by linarith only [S,U,V,W,Z,z0],by linarith only [S,V,W,Y,z0],by linarith only [M,S,U,W,X],z1⟩;have ⟨z7,_,z8,z9,zA,zB⟩:=L1013 h4 ⟨by linarith only [z6],by linarith only [M,S,U,W,X,z2],by linarith only [z5,z6],by linarith only [S,U,V,W,z0,z1,z2,z5,z6],by linarith only [S,U,V,W,Z,z0,z1,z2,z4,z6],by linarith only [M,S,U,W,X,z2,z3],by linarith only [S,U,V,W,z0,z3,z6]⟩;have ⟨zC,_,_,_,_,_⟩:=L1013 h5 ⟨by linarith only [zB],by linarith only [M,S,U,W,X,z2,z3,z7],by linarith only [zA,zB],by linarith only [S,U,V,W,z0,z1,z2,z3,z6,z7,zA,zB],by linarith only [S,U,V,W,z0,z1,z2,z3,z5,z6,z7,z9,zB],by linarith only [M,S,U,W,X,z2,z3,z7,z8],by linarith only [S,U,V,W,z0,z1,z2,z6,z8,zB]⟩;linarith only [M,S,U,W,X,z2,z3,z7,z8,zC]
           · have ⟨z2,z3,_,z4,z5,z6,z7⟩:=L1014 h3 ⟨by linarith only [z0],by linarith only [M,S,U,W],by linarith only [Z,z0],by linarith only [S,U,V,W,Z,z0],by linarith only [S,V,W,Y,z0],by linarith only [z1]⟩;have ⟨z8,_,z9,zA,_,zB,zC⟩:=L1015 h4 ⟨by linarith only [z7],by linarith only [z1,z2],by linarith only [z6],by linarith only [S,U,V,W,z0,z3,z7],by linarith only [S,U,V,W,Z,z0,z3,z5,z7],by linarith only [M,S,U,W,z3,z4],by linarith only [S,U,V,W,z0,z4,z7]⟩;have ⟨zD,_,_,_,_,_⟩:=L1016 h5 ⟨by linarith only [zC],zB,by linarith only [M,S,U,W,z3,z4,z8],by linarith only [zA],by linarith only [M,S,U,W,z3,z9],by linarith only [S,U,V,W,z0,z3,z7,z9,zC]⟩;linarith only [M,S,U,W,z3,z9,zD]
         · have _0:=L988 h1 ⟨by linarith only [E,H,M],K,N,by linarith only [O]⟩;exact x132 _c _s hne _0
       · by_cases O:a.s7+a.s6+a.s5≤1
         · have ⟨Q,S,T,_,U,V⟩:=L989 h1 ⟨by linarith only [E,H,M],F,K,O⟩
           by_cases W:b.s8≤b.s7
           · have ⟨X,Y,_,Z,z0,z1⟩:=L1057 h2 ⟨by linarith only [V],by linarith only [F,Q],by linarith only [U],by linarith only [U,V],W,by linarith only [F,Q,T],by linarith only [O,Q,S]⟩
             by_cases z2:c.s8+c.s5≤1
             · have ⟨z3,z4,z5,z6,z7⟩:=L1033 h3 ⟨by linarith only [z1],by linarith only [F,Q,T,X],by linarith only [z0,z1],by linarith only [U,Y,z0],z2⟩;have ⟨z8,z9,zA,zB⟩:=L1035 h4 ⟨by linarith only [z7],by linarith only [U,Y,z0,z3],by linarith only [z6],by linarith only [z0,z1,z2,z3,z6],by linarith only [F,Q,T,U,X,Z,z4,z5],by linarith only [O,Q,S,T,V,X,Y,Z,z0,z3,z4,z6,z7],by linarith only [z0,z1,z5,z7]⟩;have ⟨zC,_,_,_,_⟩:=L1059 h5 ⟨by linarith only [zB],by linarith only [F,Q,T,U,X,Z,z4,z5,z8],by linarith only [zA,zB],by linarith only [O,Q,S,T,U,V,X,Z,z4,z5,z7,z8,zA,zB],by linarith only [U,Y,z0,z3,z6,z9]⟩;linarith only [E,U,Y,z0,z3,z6,z9,zC]
             · have ⟨z3,z4,z5,z6,z7,z8⟩:=L1034 h3 ⟨by linarith only [z1],by linarith only [F,Q,T,X],by linarith only [z0],by linarith only [z0,z1],by linarith only [z2]⟩;have ⟨z9,zA,zB,_,zC,zD⟩:=L1060 h4 ⟨by linarith only [z8],by linarith only [z2,z3],by linarith only [z7],by linarith only [z0,z1,z4,z7],by linarith only [F,Q,T,U,X,Z,z5,z6],by linarith only [O,Q,S,T,U,V,X,Z,z0,z4,z5,z7,z8],by linarith only [z0,z1,z6,z8]⟩;have ⟨zE,_,_,_,_,_⟩:=L1061 h5 ⟨by linarith only [zD],zC,by linarith only [F,Q,T,U,X,Z,z5,z6,z9],by linarith only [zB],by linarith only [zB,zD],by linarith only [z0,z4,z7,zA]⟩;linarith only [E,z0,z4,z7,zA,zE]
           · have ⟨X,Y,Z,z0,z1⟩:=L1058 h2 ⟨by linarith only [V],by linarith only [F,Q],by linarith only [U],by linarith only [U,V],by linarith only [F,Q,T],by linarith only [O,Q,S,U,V,W]⟩;have ⟨z2,z3,z4,z5⟩:=L1062 h3 ⟨by linarith only [z1],by linarith only [F,Q,T,X],by linarith only [z0,z1],by linarith only [F,Q,T,U,X,Y],by linarith only [O,Q,S,T,U,V,W,X,Z,z0],by linarith only [U,V,Y,z1]⟩;have ⟨z6,z7,z8,z9⟩:=L1063 h4 ⟨by linarith only [z5],by linarith only [F,Q,T,U,X,Y,z2],by linarith only [z4],by linarith only [O,Q,S,T,U,V,W,X,Y,Z,z1,z2,z4],by linarith only [F,Q,T,U,X,Y,z0,z2,z3,z4],by linarith only [z0,z1,z3,z5]⟩;have ⟨zA,_,_,_⟩:=L1064 h5 ⟨by linarith only [z9],by linarith only [F,Q,T,U,X,Y,z0,z2,z3,z4,z6],by linarith only [z8],by linarith only [z8,z9],by linarith only [F,Q,T,U,X,Y,z0,z2,z3,z4,z6,z7],by linarith only [O,Q,S,T,U,V,W,X,Y,Z,z0,z1,z2,z3,z4,z5,z6,z9],by linarith only [z5,z7,z9]⟩;linarith only [F,Q,T,U,X,Y,z0,z2,z3,z4,z6,z7,zA]
         · have _0:=L990 h1 ⟨by linarith only [E,H,M],K,by linarith only [N],by linarith only [O]⟩;exact x133 _c _s hne _0
   · by_cases M:1≤a.s7
     · by_cases N:1≤a.s6
       · by_cases O:a.s5≤1
         · have _0:=L991 h1 ⟨by linarith only [E,H],F,I,by linarith only [K],M,N,O⟩;exact x134 _c _s hne _0
         · have _0:=L992 h1 ⟨by linarith only [E,H],I,by linarith only [K],M,N,by linarith only [O]⟩;exact x136 _c _s hne _0
       · by_cases O:a.s6+a.s5≤1
         · have _0:=L993 h1 ⟨by linarith only [E,H,N],F,I,by linarith only [K],M,O⟩;exact x137 _c _s hne _0
         · have _0:=L994 h1 ⟨by linarith only [E,H,N],I,by linarith only [K],M,by linarith only [O]⟩;exact x138 _c _s hne _0
     · by_cases N:1≤a.s7+a.s6
       · by_cases O:a.s7+a.s5≤1
         · have ⟨Q,_,S,_,T,U,V⟩:=L995 h1 ⟨by linarith only [E,H,M],F,I,by linarith only [K],N,O⟩
           by_cases W:b.s7≤b.s6+1
           · have ⟨X,_,Y,Z,z0⟩:=L1036 h2 ⟨by linarith only [K,U,V],by linarith only [F,Q],by linarith only [K,T],by linarith only [I,O,Q,T],W,by linarith only [F,K,M,Q,S,T],by linarith only [K,S,U,V]⟩
             by_cases z1:c.s7≤c.s6
             · have ⟨z2,z3,_,z4,z5,z6,z7⟩:=L1014 h3 ⟨by linarith only [z0],by linarith only [F,K,M,Q,S,T,X],by linarith only [Z,z0],by linarith only [O,Q,S,T,U,V,X,Z,z0],z1,by linarith only [F,K,Q,T,Y]⟩;have ⟨z8,_,z9,zA,zB,zC⟩:=L1043 h4 ⟨by linarith only [z7],by linarith only [F,K,Q,T,Y,z2],by linarith only [z6],by linarith only [I,O,Q,T,Y,z0,z2,z6],by linarith only [K,S,U,V,X,Y,z0,z2,z3,z6,z7],by linarith only [O,Q,S,T,U,V,X,Z,z0,z3,z5,z7],by linarith only [F,K,M,Q,S,T,X,z3,z4],by linarith only [O,Q,S,T,U,V,X,z0,z4,z7]⟩;have ⟨zD,_,_,_,_⟩:=L1077 h5 ⟨by linarith only [zC],zB,by linarith only [F,K,M,Q,S,T,X,z3,z4,z8],by linarith only [O,Q,S,T,U,V,X,z0,z3,z4,z7,z8,zC],by linarith only [K,O,Q,S,T,U,V,X,Y,z0,z2,z3,z4,z7,z8,zA,zC],by linarith only [F,K,M,Q,S,T,X,z3,z4,z8,z9],by linarith only [O,Q,S,T,U,V,X,z0,z3,z7,z9,zC]⟩;linarith only [F,K,M,Q,S,T,X,z3,z4,z8,z9,zD]
             · have ⟨z2,z3,z4,z5,z6,z7⟩:=L1076 h3 ⟨by linarith only [z0],by linarith only [F,K,M,Q,S,T,X],by linarith only [Z,z0],by linarith only [O,Q,S,T,U,V,X,Z,z0],by linarith only [z1],by linarith only [F,K,Q,T,Y]⟩;have ⟨z8,z9,_,zA,zB⟩:=L1078 h4 ⟨by linarith only [z7],by linarith only [F,K,Q,T,Y,z2],by linarith only [z6],by linarith only [F,K,Q,T,Y,z2,z6,z7],by linarith only [Z,z1,z3,z5],by linarith only [O,Q,S,T,U,V,X,Y,z0,z1,z2,z4,z6,z7]⟩;have ⟨zC,_,_,_,_⟩:=L1079 h5 ⟨by linarith only [zB],zA,by linarith only [Z,z1,z3,z5,z8],by linarith only [F,K,Q,T,Y,z2,z6,z7,z9],by linarith only [O,Q,S,T,U,V,X,Y,z0,z1,z2,z6,z9,zB]⟩;linarith only [E,F,K,Q,T,Y,z2,z6,z7,z9,zC]
           · have ⟨X,Y,Z,z0⟩:=L1063 h2 ⟨by linarith only [K,U,V],by linarith only [F,Q],by linarith only [K,T],by linarith only [I,O,Q,T],by linarith only [F,K,M,Q,S,T],by linarith only [O,Q,S,T,U,V,W]⟩;have ⟨z1,z2,z3,z4⟩:=L1064 h3 ⟨by linarith only [z0],by linarith only [F,K,M,Q,S,T,X],by linarith only [Z],by linarith only [Z,z0],by linarith only [F,K,M,Q,S,T,X,Y],by linarith only [O,Q,S,T,U,V,X,z0],by linarith only [I,O,Q,T,W,Y,z0]⟩;have ⟨z5,z6,z7⟩:=L1105 h4 ⟨by linarith only [z4],by linarith only [F,K,M,Q,S,T,X,Y,z1],by linarith only [z3],by linarith only [O,Q,S,T,U,V,W,X,Y,Z,z0,z1,z2,z3],by linarith only [Z,z0,z2,z4]⟩;have ⟨z8,_,_,_⟩:=L1106 h5 ⟨by linarith only [z7],by linarith only [F,K,M,Q,S,T,X,Y,Z,z1,z2,z5],by linarith only [z6],by linarith only [z6,z7],by linarith only [F,K,M,Q,S,T,X,Y,Z,z1,z2,z3,z5]⟩;linarith only [E,F,K,M,Q,S,T,X,Y,Z,z1,z2,z3,z5,z8]
         · have _0:=L996 h1 ⟨by linarith only [E,H,M],I,by linarith only [K],N,by linarith only [O]⟩;exact x139 _c _s hne _0
       · by_cases O:a.s7+a.s6+a.s5≤1
         · have ⟨Q,S,T,U,V,W⟩:=L997 h1 ⟨by linarith only [E,H,M],F,I,by linarith only [K],O⟩;have ⟨X,Y,Z⟩:=L1111 h2 ⟨by linarith only [K,V,W],by linarith only [F,Q],by linarith only [K,U],by linarith only [I,U,W],by linarith only [K,O,Q,S,T,V,W]⟩;have ⟨z0,z1,z2⟩:=L1112 h3 ⟨by linarith only [Z],by linarith only [F,K,Q,U,X],by linarith only [Y],by linarith only [Y,Z],by linarith only [K,O,Q,S,T,U,V,W,X,Z]⟩;have ⟨z3,z4,z5⟩:=L1113 h4 ⟨by linarith only [z2],by linarith only [F,K,Q,U,X,Y,z0],by linarith only [z1],by linarith only [K,O,Q,S,T,U,V,W,X,Y,Z,z0,z2],by linarith only [z1,z2]⟩;have ⟨z6,_,_⟩:=L1114 h5 ⟨by linarith only [z5],by linarith only [F,K,Q,U,X,Y,z0,z1,z3],by linarith only [z4],by linarith only [z4,z5],by linarith only [K,O,Q,S,T,U,V,W,X,Y,Z,z0,z1,z2,z3,z5]⟩;linarith only [F,K,N,Q,U,X,Y,z0,z1,z3,z4,z6]
         · have ⟨Q,S,T,U,V,W,X⟩:=L998 h1 ⟨by linarith only [E,H,M],I,by linarith only [K],by linarith only [N],by linarith only [O]⟩
           have ⟨Y,Z,_,z0,z1⟩:=L1115 h2 ⟨by linarith only [K,M,U,W,X],by linarith only [O,Q],by linarith only [K,V],by linarith only [I,V,X],by linarith only [K,N,S,V],by linarith only [K,S,T,U,X]⟩
           have ⟨z2,_,z3,z4,z5⟩:=L1116 h3 ⟨by linarith only [z1],z0,by linarith only [K,N,S,V,Y],by linarith only [K,N,S,V,Y,Z],by linarith only [S,T,U,V,X,Y,z1],by linarith only [Z,z1]⟩
           by_cases z6:g.s8+g.s6+g.s5≤1
           · have ⟨z7,z8,z9,zA⟩:=L1117 h4 ⟨by linarith only [z5],by linarith only [K,N,S,V,Y,Z,z2],by linarith only [z4],by linarith only [K,N,S,V,Y,Z,z2,z3],z6⟩;have ⟨zB,_,_,_⟩:=L1120 h5 ⟨by linarith only [zA],by linarith only [K,N,S,V,Y,Z,z2,z3,z7],by linarith only [z9],by linarith only [z9,zA],by linarith only [z4,z8,z9,zA],by linarith only [z1,z4,z5,z8,z9,zA],by linarith only [S,T,U,V,X,Y,Z,z1,z2,z3,z4,z6,z7,zA]⟩;linarith only [K,N,S,V,Y,Z,z2,z3,z4,z7,z8,zB]
           · by_cases z7:g.s6+g.s5≤1
             · have ⟨z8,z9,_,zA,zB⟩:=L1118 h4 ⟨by linarith only [z5],by linarith only [K,N,S,V,Y,Z,z2],by linarith only [z1,z4,z5],by linarith only [z6],z7⟩;have ⟨zC,_,_,_,_⟩:=L1121 h5 ⟨by linarith only [zB],by linarith only [z6,z8],by linarith only [zA],by linarith only [zA,zB],by linarith only [K,N,S,V,Y,Z,z1,z2,z3,z4,z5,z9],by linarith only [S,T,U,V,X,Y,Z,z1,z2,z3,z4,z9,zB]⟩;linarith only [K,N,S,V,Y,Z,z1,z2,z3,z4,z5,z9,zC]
             · have ⟨z8,z9,zA,_,zB,zC⟩:=L1119 h4 ⟨by linarith only [z5],by linarith only [K,N,S,V,Y,Z,z2],by linarith only [z4],by linarith only [z1,z4,z5],by linarith only [z7]⟩;have ⟨zD,_,_,_,_,_,_⟩:=L1053 h5 ⟨by linarith only [zC],by linarith only [z7,z8],by linarith only [zB],by linarith only [z4,z9],by linarith only [K,N,S,V,Y,Z,z1,z2,z3,z4,z5,zA],by linarith only [S,T,U,V,X,Y,Z,z1,z2,z3,z4,zA,zC]⟩;linarith only [K,N,S,V,Y,Z,z1,z2,z3,z4,z5,zA,zD]
 · by_cases K:1≤a.c7
   · by_cases M:2≤a.s7
     · by_cases N:1≤a.s6
       · by_cases O:a.s8+a.s5≤1
         · have _0:=L999 h1 ⟨by linarith only [E,H,I],F,M,N,O⟩;exact x140 _c _s hne _0
         · have _0:=L1000 h1 ⟨by linarith only [E,H,I],M,N,by linarith only [O]⟩;exact x142 _c _s hne _0
       · by_cases O:a.s8+a.s6+a.s5≤1
         · have ⟨Q,S,_,T,U⟩:=L1001 h1 ⟨by linarith only [E,H,I,N],F,M,O⟩
           by_cases V:b.s8+b.s5≤1
           · have ⟨W,X,Y,Z⟩:=L1062 h2 ⟨by linarith only [U],by linarith only [F,Q],by linarith only [T,U],by linarith only [F,Q,S],by linarith only [O,Q,T,U],V⟩;have ⟨z0,z1,z2,z3⟩:=L1063 h3 ⟨by linarith only [Z],by linarith only [F,Q,S,W],by linarith only [Y],by linarith only [O,Q,U,V,W,Y],by linarith only [F,Q,S,T,W,X,Y],by linarith only [T,U,X,Z]⟩;have ⟨z4,z5,z6,z7⟩:=L1064 h4 ⟨by linarith only [z3],by linarith only [F,Q,S,T,W,X,Y,z0],by linarith only [z2],by linarith only [z2,z3],by linarith only [F,Q,S,T,W,X,Y,z0,z1],by linarith only [O,Q,T,U,V,W,X,Y,Z,z0,z3],by linarith only [Z,z1,z3]⟩;have ⟨z8,_,_⟩:=L1105 h5 ⟨by linarith only [z7],by linarith only [F,Q,S,T,W,X,Y,z0,z1,z4],by linarith only [z6],by linarith only [O,Q,T,U,V,W,X,Y,Z,z0,z1,z2,z3,z4,z5,z6],by linarith only [z2,z3,z5,z7]⟩;linarith only [F,Q,S,T,W,X,Y,z0,z1,z2,z4,z5,z8]
           · have ⟨W,X,Y,Z,z0⟩:=L1130 h2 ⟨by linarith only [U],by linarith only [F,Q],by linarith only [T,U],by linarith only [O,Q,T,U],by linarith only [V]⟩
             have ⟨z1,z2,z3,_,z4,z5⟩:=L1107 h3 ⟨by linarith only [z0],by linarith only [V,W],by linarith only [Z],by linarith only [O,Q,U,X,Z],by linarith only [F,Q,T,X,Y,Z],by linarith only [T,U,Y,z0]⟩
             have ⟨z6,z7,_,_,z8,z9⟩:=L1055 h4 ⟨by linarith only [z5],z4,by linarith only [F,Q,T,X,Y,Z,z1],by linarith only [z2],by linarith only [z0,z2,z5]⟩
             by_cases zA:k.s6+k.s5≤1
             · have ⟨zB,_,_,_,_⟩:=L1108 h5 ⟨by linarith only [z9],by linarith only [z2,z6],by linarith only [z8],by linarith only [F,Q,T,X,Y,Z,z1,z3,z5,z7,z8,z9],zA⟩;linarith only [F,Q,T,X,Y,Z,z1,z3,z7,z8,zB]
             · by_cases zB:k.s5≤1
               · have ⟨zC,_,_,_,_,_⟩:=L1069 h5 ⟨by linarith only [z9],by linarith only [z2,z6],by linarith only [z5,z8,z9],by linarith only [zA],by linarith only [O,Q,T,U,X,Y,Z,z0,z1,z3,z7,z8,z9],zB⟩;linarith only [E,zA,zC]
               · have ⟨zC,_,_,_,_,_,_⟩:=L1109 h5 ⟨by linarith only [z9],by linarith only [z2,z6],by linarith only [z8],by linarith only [z5,z8,z9],by linarith only [F,Q,T,X,Y,Z,z1,z3,z5,z7,z8,z9],by linarith only [O,Q,T,U,X,Y,Z,z0,z1,z3,z7,z8,z9],by linarith only [zB]⟩;linarith only [E,zB,zC]
         · have _0:=L1002 h1 ⟨by linarith only [E,H,I,N],M,by linarith only [O]⟩;exact x144 _c _s hne _0
     · by_cases N:1≤a.s6
       · by_cases O:a.s8+a.s5≤1
         · have ⟨Q,_,S,T,U,V⟩:=L1003 h1 ⟨by linarith only [E,H,I],F,K,by linarith only [M],N,O⟩
           by_cases W:b.s7+1≤b.s6
           · have ⟨X,_,Y,Z,z0⟩:=L1144 h2 ⟨by linarith only [M,U,V],by linarith only [F,Q],by linarith only [M,T],W,by linarith only [O,Q,S,U],by linarith only [M,S,V]⟩
             by_cases z1:c.s8≤c.s6
             · have ⟨z2,_,z3,z4,z5,z6,z7⟩:=L1011 h3 ⟨by linarith only [z0],by linarith only [F,Q,X],by linarith only [Z,z0],z1,by linarith only [F,Q,Y,Z],by linarith only [M,O,Q,U,Y,z0]⟩;have ⟨z8,z9,_,zA,zB,zC,zD⟩:=L1014 h4 ⟨by linarith only [z7],by linarith only [F,Q,Y,Z,z2],by linarith only [z6,z7],by linarith only [M,O,Q,U,Y,Z,z0,z2,z6,z7],by linarith only [M,O,Q,U,Y,z0,z2,z5,z7],by linarith only [F,K,Q,S,X,z3,z4]⟩;have ⟨zE,_,_,_,_,_⟩:=L1043 h5 ⟨by linarith only [zD],by linarith only [F,K,Q,S,X,z3,z4,z8],by linarith only [zC],by linarith only [M,O,Q,S,U,V,X,z0,z3,z4,z8,zC],by linarith only [K,S,X,Y,Z,z0,z2,z3,z4,z7,z8,z9,zC,zD],by linarith only [M,O,Q,U,Y,Z,z0,z2,z6,z7,z9,zB,zD],by linarith only [F,Q,Y,Z,z2,z9,zA],by linarith only [M,O,Q,U,Y,Z,z0,z2,z7,zA,zD]⟩;linarith only [E,F,Q,Y,Z,z2,z9,zA,zE]
             · have ⟨z2,z3,z4,z5,z6,z7⟩:=L1146 h3 ⟨by linarith only [z0],by linarith only [F,Q,X],by linarith only [Z,z0],by linarith only [F,Q,Y,Z],by linarith only [z1],by linarith only [M,O,Q,U,Y,Z,z0,z1]⟩;have ⟨z8,z9,zA,zB,zC⟩:=L1121 h4 ⟨by linarith only [z7],by linarith only [F,Q,Y,Z,z2],by linarith only [z6],by linarith only [z6,z7],by linarith only [F,K,Q,S,X,Z,z0,z4],by linarith only [M,O,Q,S,U,V,X,z0,z1,z3,z4,z7]⟩;have ⟨zD,_,_,_⟩:=L1039 h5 ⟨by linarith only [zC],by linarith only [F,K,Q,S,X,Z,z0,z4,z8],by linarith only [zB],by linarith only [F,Q,Y,Z,z2,z5,z6,z9,zA],by linarith only [M,O,Q,S,U,V,X,z0,z1,z3,z4,z7,z8,zB,zC]⟩;linarith only [E,F,Q,Y,Z,z2,z5,z6,z9,zA,zD]
           · have ⟨X,Y,Z,z0,z1⟩:=L1145 h2 ⟨by linarith only [M,U,V],by linarith only [M,T],by linarith only [M,O,Q,U],by linarith only [W],by linarith only [S,T],by linarith only [M,S,V]⟩;have ⟨z2,z3,z4,z5⟩:=L1147 h3 ⟨by linarith only [z1],by linarith only [S,T,X],by linarith only [z0],by linarith only [z0,z1],by linarith only [M,O,Q,S,U,V,W,X,Y,z1],by linarith only [M,O,Q,U,Y,Z,z1]⟩;have ⟨z6,z7,z8,z9⟩:=L1148 h4 ⟨by linarith only [z5],by linarith only [F,K,Q,S,X,Y,z2],by linarith only [z4],by linarith only [z4,z5],by linarith only [F,K,Q,S,X,Y,z0,z2,z3],by linarith only [M,O,Q,S,U,V,W,X,Y,Z,z1,z2,z5]⟩;have ⟨zA,_,_,_⟩:=L1062 h5 ⟨by linarith only [z9],by linarith only [F,K,Q,S,X,Y,z0,z2,z3,z6],by linarith only [z8,z9],by linarith only [F,K,Q,S,X,Y,z0,z2,z3,z4,z6,z7],by linarith only [M,O,Q,S,U,V,W,X,Y,Z,z0,z1,z2,z3,z5,z6,z8,z9],by linarith only [z4,z5,z7,z9]⟩;linarith only [F,K,Q,S,X,Y,z0,z2,z3,z4,z6,z7,zA]
         · have _0:=L1004 h1 ⟨by linarith only [E,H,I],K,by linarith only [M],N,by linarith only [O]⟩;exact x147 _c _s hne _0
       · by_cases O:a.s8+a.s6+a.s5≤1
         · have ⟨Q,S,T,U,V⟩:=L1005 h1 ⟨by linarith only [E,H,I,N],F,K,by linarith only [M],O⟩;have ⟨W,X,Y⟩:=L1156 h2 ⟨by linarith only [M,U,V],by linarith only [F,Q],by linarith only [M,T],by linarith only [K,O,Q,T],by linarith only [F,M,N,Q,S,T,V]⟩;have ⟨Z,z0,z1⟩:=L1157 h3 ⟨by linarith only [Y],by linarith only [F,M,Q,T,W],by linarith only [X],by linarith only [F,M,Q,T,W,X,Y],by linarith only [M,O,Q,S,T,U,V,W,X,Y]⟩;have ⟨z2,z3,z4⟩:=L1158 h4 ⟨by linarith only [z1],by linarith only [F,M,Q,T,W,X,Z],by linarith only [z0],by linarith only [z0,z1],by linarith only [M,O,Q,S,T,U,V,W,X,Y,Z,z1]⟩;have ⟨z5,_,_⟩:=L1159 h5 ⟨by linarith only [z4],by linarith only [F,M,Q,T,W,X,Z,z0,z2],by linarith only [z3],by linarith only [z3,z4],by linarith only [M,O,Q,S,T,U,V,W,X,Y,Z,z0,z1,z2,z4]⟩;linarith only [E,F,M,Q,T,W,X,Z,z0,z2,z3,z5]
         · have ⟨Q,S,T,U,V,W⟩:=L1006 h1 ⟨by linarith only [E,H,I,N],K,by linarith only [M],by linarith only [O]⟩
           have ⟨X,Y,_,Z,z0⟩:=L1160 h2 ⟨by linarith only [M,V,W],by linarith only [O,Q],by linarith only [M,U],by linarith only [K,S,U],by linarith only [M,N,S,T,U,W]⟩
           have ⟨z1,_,z2,z3⟩:=L1161 h3 ⟨by linarith only [z0],Z,by linarith only [M,N,S,U,X],by linarith only [Y],by linarith only [Y,z0]⟩
           by_cases z4:g.s7+g.s6+g.s5≤1
           · have ⟨z5,z6,z7⟩:=L1162 h4 ⟨by linarith only [z3],by linarith only [Y,z1],by linarith only [z2],by linarith only [z2,z3],z4⟩;have ⟨z8,_,_,_⟩:=L1163 h5 ⟨by linarith only [z7],by linarith only [z6],by linarith only [z6,z7],by linarith only [Y,z1,z2,z5]⟩;linarith only [E,Y,z1,z2,z5,z8]
           · by_cases z5:g.s7+g.s5≤1
             · have ⟨z6,z7,z8,z9⟩:=L1153 h4 ⟨by linarith only [z3],by linarith only [Y,z1],by linarith only [z2],by linarith only [z2,z3],by linarith only [z4],by linarith only [Y,z0,z1,z3],z5⟩;have ⟨zA,_,_,_,_⟩:=L1155 h5 ⟨by linarith only [z9],by linarith only [z4,z6],by linarith only [z8],by linarith only [z8,z9],by linarith only [z2,z7],by linarith only [Y,z0,z1,z3,z5,z6,z9]⟩;linarith only [E,z2,z7,zA]
             · have ⟨z6,z7,z8,z9,zA⟩:=L1154 h4 ⟨by linarith only [z3],by linarith only [Y,z1],by linarith only [z2],by linarith only [z2,z3],by linarith only [Y,z0,z1,z3],by linarith only [z5]⟩;have ⟨zB,_,_,_,_,_⟩:=L1075 h5 ⟨by linarith only [zA],by linarith only [z5,z6],by linarith only [z9],by linarith only [Y,z1,z7],by linarith only [z2,z8],by linarith only [Y,z0,z1,z3,z7,zA]⟩;linarith only [E,z2,z8,zB]
   · have M:1≤a.c6:=(by by_contra _h6;have _z789:a.c7+a.c8+a.c9=0:=(by linarith only [H,I,K]);have _p5:1≤a.c5:=F;have _z5:=_iva.nd.imp (by linarith only [_h6,_z789]);linarith only [_p5,_z5])
     by_cases N:2≤a.s6
     · by_cases O:a.s8+a.s7+a.s5≤1
       · have ⟨Q,_,S,T⟩:=L1007 h1 ⟨by linarith only [E,H,I,K],F,N,O⟩
         by_cases U:2≤b.s6
         · have ⟨V,_,W,X,Y,Z⟩:=L1164 h2 ⟨by linarith only [T],by linarith only [Q],by linarith only [S],U⟩
           by_cases z0:c.s7≤c.s6
           · have ⟨z1,z2,_,z3,z4,z5,z6⟩:=L1014 h3 ⟨by linarith only [Z],by linarith only [V],by linarith only [Y,Z],by linarith only [T,V,Y,Z],z0,by linarith only [F,Q,W,X]⟩;have ⟨z7,_,z8,z9,zA,zB⟩:=L1043 h4 ⟨by linarith only [z6],by linarith only [F,Q,W,X,z1],by linarith only [z5],by linarith only [O,Q,T,W,X,z1,z5],by linarith only [F,Q,T,V,W,X,Z,z1,z2,z5,z6],by linarith only [T,V,Y,Z,z2,z4,z6],by linarith only [V,z2,z3],by linarith only [T,V,Z,z3,z6]⟩;have ⟨zC,_,_,_,_⟩:=L1077 h5 ⟨by linarith only [zB],zA,by linarith only [V,z2,z3,z7],by linarith only [T,V,Z,z2,z3,z6,z7,zB],by linarith only [F,Q,T,V,W,X,Z,z1,z2,z3,z6,z7,z9,zB],by linarith only [V,z2,z3,z7,z8],by linarith only [T,V,Z,z2,z6,z8,zB]⟩;linarith only [E,V,z2,z3,z7,z8,zC]
           · have ⟨z1,z2,z3,z4,z5,z6⟩:=L1076 h3 ⟨by linarith only [Z],by linarith only [V],by linarith only [Y,Z],by linarith only [T,V,Y,Z],by linarith only [z0],by linarith only [F,Q,W,X]⟩;have ⟨z7,z8,_,z9,zA⟩:=L1078 h4 ⟨by linarith only [z6],by linarith only [F,Q,W,X,z1],by linarith only [z5],by linarith only [F,Q,W,X,z1,z5,z6],by linarith only [Y,z0,z2,z4],by linarith only [O,Q,T,V,W,X,Z,z0,z1,z3,z5,z6]⟩;have ⟨zB,_,_,_,_⟩:=L1079 h5 ⟨by linarith only [zA],z9,by linarith only [Y,z0,z2,z4,z7],by linarith only [F,Q,W,X,z1,z5,z6,z8],by linarith only [O,Q,T,V,W,X,Z,z0,z1,z5,z8,zA]⟩;linarith only [F,Q,W,X,z1,z5,z6,z8,zB]
         · have ⟨V,W,X,Y,Z⟩:=L1165 h2 ⟨by linarith only [T],by linarith only [Q],by linarith only [S],by linarith only [T,U]⟩;have ⟨z0,z1,z2,z3⟩:=L1064 h3 ⟨by linarith only [Z],by linarith only [V],by linarith only [Y],by linarith only [Y,Z],by linarith only [F,Q,V,X],by linarith only [T,V,Z],by linarith only [O,Q,T,U,W,X,Z]⟩;have ⟨z4,z5,z6⟩:=L1105 h4 ⟨by linarith only [z3],by linarith only [F,Q,V,X,z0],by linarith only [z2],by linarith only [O,Q,T,U,V,W,X,Y,Z,z0,z1,z2],by linarith only [Y,Z,z1,z3]⟩;have ⟨z7,_,_,_⟩:=L1106 h5 ⟨by linarith only [z6],by linarith only [F,Q,V,X,Y,z0,z1,z4],by linarith only [z5],by linarith only [z5,z6],by linarith only [F,Q,V,X,Y,z0,z1,z2,z4]⟩;linarith only [F,Q,V,X,Y,z0,z1,z2,z4,z7]
       · have _0:=L1008 h1 ⟨by linarith only [E,H,I,K],N,by linarith only [O]⟩;exact x148 _c _s hne _0
     · by_cases O:a.s8+a.s7+a.s5≤1
       · have ⟨_,Q,S,T⟩:=L1009 h1 ⟨by linarith only [E,H,I,K],F,M,by linarith only [N],O⟩;have U:=_ivb.nd.imp (by linarith only [N,S,T]);linarith only [N,Q,U]
       · have ⟨_,_,Q,S,T⟩:=L1010 h1 ⟨by linarith only [E,H,I,K],M,by linarith only [N],by linarith only [O]⟩;have U:=_ivb.nd.imp (by linarith only [N,S,T]);linarith only [N,Q,U]
set_option maxHeartbeats 0 in
lemma no_b_c9_1{a b c g k}(_c:CycB a b c g k)(_s:BSB1 a)(hne:b≠a):False:=by
 have ⟨⟨h1,h2,h3,h4,h5⟩,_,_,_,_,_⟩:=_c;have ⟨E,F,H⟩:=_s
 by_cases I:1≤a.s8
 · by_cases K:1≤a.s7
   · by_cases M:1≤a.s6
     · by_cases N:a.s5≤1
       · have _0:=L1168 h1 ⟨E,H,F,I,K,M,N⟩;exact x149 _c _s hne _0
       · have _0:=L1169 h1 ⟨E,H,I,K,M,by linarith only [N]⟩;exact x150 _c _s hne _0
     · by_cases N:a.s6+a.s5≤1
       · have _0:=L1170 h1 ⟨by linarith only [E,M],H,F,I,K,N⟩;exact x151 _c _s hne _0
       · have _0:=L1171 h1 ⟨by linarith only [E,M],H,I,K,by linarith only [N]⟩;exact x153 _c _s hne _0
   · by_cases M:1≤a.s7+a.s6
     · by_cases N:a.s7+a.s5≤1
       · have _0:=L1172 h1 ⟨by linarith only [E,K],H,F,I,M,N⟩;exact x154 _c _s hne _0
       · have _0:=L1173 h1 ⟨by linarith only [E,K],H,I,M,by linarith only [N]⟩;exact x155 _c _s hne _0
     · by_cases N:a.s7+a.s6+a.s5≤1
       · have ⟨O,Q,S,_,T,U⟩:=L1174 h1 ⟨by linarith only [E,K],H,F,I,N⟩
         by_cases V:b.s8≤b.s7+1
         · have ⟨W,_,X,Y,Z⟩:=L1190 h2 ⟨by linarith only [U],by linarith only [F,O],by linarith only [T],by linarith only [T,U],V,by linarith only [N,O,Q,S,U]⟩
           by_cases z0:c.s7+c.s5≤1
           · have ⟨z1,z2,z3,z4⟩:=L1148 h3 ⟨by linarith only [Z],by linarith only [F,O,T,W],by linarith only [Y],by linarith only [Y,Z],by linarith only [T,X],z0⟩;have ⟨z5,z6,z7,z8,z9⟩:=L1033 h4 ⟨by linarith only [z4],by linarith only [T,X,z1],by linarith only [z3,z4],by linarith only [Y,z2,z3],by linarith only [Y,Z,z2,z4]⟩;have ⟨zA,_,_,_⟩:=L1035 h5 ⟨by linarith only [z9],by linarith only [Y,z2,z3,z5],by linarith only [z8],by linarith only [Y,Z,z2,z3,z4,z5,z8],by linarith only [F,O,T,W,X,z1,z6,z7],by linarith only [T,U,X,Y,Z,z0,z1,z2,z3,z4,z5,z6,z8,z9],by linarith only [z3,z4,z7,z9]⟩;linarith only [E,F,O,T,W,X,z1,z6,z7,zA]
           · have ⟨z1,z2,z3,z4,z5⟩:=L1110 h3 ⟨by linarith only [Z],by linarith only [F,O,T,W],by linarith only [Y],by linarith only [Y,Z],by linarith only [z0]⟩;have ⟨z6,z7,z8,z9,_,zA,zB⟩:=L1093 h4 ⟨by linarith only [z5],by linarith only [z0,z1],by linarith only [z4],by linarith only [z4,z5],by linarith only [T,X,z2,z4,z5],by linarith only [Y,z3,z4],by linarith only [Y,Z,z3,z5]⟩;have ⟨zC,_,_,_,_,_⟩:=L1061 h5 ⟨by linarith only [zB],zA,by linarith only [Y,z3,z4,z6],by linarith only [T,X,z2,z4,z5,z7],by linarith only [T,U,X,Z,z2,z4,z5,z7,zB],by linarith only [z4,z8,z9]⟩;linarith only [E,z4,z8,z9,zC]
         · have ⟨W,X,Y,Z⟩:=L1191 h2 ⟨by linarith only [U],by linarith only [F,O],by linarith only [T],by linarith only [T,U],by linarith only [N,O,Q,S,T,U,V]⟩;have ⟨z0,z1,z2,z3⟩:=L1120 h3 ⟨by linarith only [Z],by linarith only [F,O,T,W],by linarith only [Y],by linarith only [Y,Z],by linarith only [X,Y,Z],by linarith only [T,U,V,X,Y,Z],by linarith only [N,O,Q,S,T,U,W,Z]⟩;have ⟨z4,z5,z6,z7⟩:=L1063 h4 ⟨by linarith only [z3],by linarith only [F,O,T,W,X,z0],by linarith only [z2],by linarith only [N,O,Q,S,T,U,V,W,X,Z,z0,z2],by linarith only [F,O,T,W,X,Y,z0,z1,z2],by linarith only [Y,Z,z1,z3]⟩;have ⟨z8,_,_,_⟩:=L1064 h5 ⟨by linarith only [z7],by linarith only [F,O,T,W,X,Y,z0,z1,z2,z4],by linarith only [z6],by linarith only [z6,z7],by linarith only [F,O,T,W,X,Y,z0,z1,z2,z4,z5],by linarith only [N,O,Q,S,T,U,V,W,X,Y,Z,z0,z1,z2,z3,z4,z7],by linarith only [z3,z5,z7]⟩;linarith only [E,F,O,T,W,X,Y,z0,z1,z2,z4,z5,z8]
       · have _0:=L1175 h1 ⟨by linarith only [E,K],H,I,by linarith only [M],by linarith only [N]⟩;exact x157 _c _s hne _0
 · by_cases K:1≤a.s8+a.s7
   · by_cases M:1≤a.s8+a.s6
     · by_cases N:a.s8+a.s5≤1
       · have _0:=L1176 h1 ⟨by linarith only [E,I],H,F,K,M,N⟩;exact x159 _c _s hne _0
       · have _0:=L1177 h1 ⟨by linarith only [E,I],H,K,M,by linarith only [N]⟩;exact x160 _c _s hne _0
     · by_cases N:a.s8+a.s6+a.s5≤1
       · have _0:=L1178 h1 ⟨by linarith only [E,I],H,F,K,N⟩;exact x162 _c _s hne _0
       · have _0:=L1179 h1 ⟨by linarith only [E,I],H,K,by linarith only [M],by linarith only [N]⟩;exact x163 _c _s hne _0
   · by_cases M:1≤a.s8+a.s7+a.s6
     · by_cases N:a.s8+a.s7+a.s5≤1
       · have ⟨O,_,Q,S,T,U⟩:=L1180 h1 ⟨by linarith only [E,I],H,F,M,N⟩
         by_cases V:b.s6+b.s5≤1
         · have ⟨W,X,Y,Z⟩:=L1147 h2 ⟨by linarith only [U],by linarith only [F,O],by linarith only [T],by linarith only [I,T,U],by linarith only [F,N,O,Q,S],V⟩;have ⟨z0,z1,z2,z3⟩:=L1148 h3 ⟨by linarith only [Z],by linarith only [F,K,O,Q,W],by linarith only [Y],by linarith only [Y,Z],by linarith only [F,K,O,Q,T,W,X],by linarith only [N,O,S,V,W,Z]⟩;have ⟨z4,z5,z6,z7⟩:=L1062 h4 ⟨by linarith only [z3],by linarith only [F,K,O,Q,T,W,X,z0],by linarith only [z2,z3],by linarith only [F,K,O,Q,T,W,X,Y,z0,z1],by linarith only [N,O,S,T,U,V,W,X,Z,z0,z2,z3],by linarith only [Y,Z,z1,z3]⟩;have ⟨z8,_,_,_⟩:=L1063 h5 ⟨by linarith only [z7],by linarith only [F,K,O,Q,T,W,X,Y,z0,z1,z4],by linarith only [z6],by linarith only [N,O,S,T,U,V,W,X,Y,Z,z0,z1,z3,z4,z6],by linarith only [F,K,O,Q,T,W,X,Y,z0,z1,z2,z4,z5,z6],by linarith only [z2,z3,z5,z7]⟩;linarith only [E,F,K,O,Q,T,W,X,Y,z0,z1,z2,z4,z5,z6,z8]
         · have ⟨W,X,Y,Z,z0⟩:=L1155 h2 ⟨by linarith only [U],by linarith only [F,O],by linarith only [T],by linarith only [I,T,U],by linarith only [V],by linarith only [N,O,S,U]⟩;have ⟨z1,z2,z3,z4,z5⟩:=L1121 h3 ⟨by linarith only [z0],by linarith only [V,W],by linarith only [Z],by linarith only [Z,z0],by linarith only [F,O,X],by linarith only [N,O,S,X,z0]⟩;have ⟨z6,z7,z8,z9⟩:=L1039 h4 ⟨by linarith only [z5],by linarith only [F,O,X,z1],by linarith only [z4],by linarith only [T,V,W,Y,Z,z2,z3],by linarith only [N,O,S,X,z0,z1,z4,z5]⟩;have ⟨zA,_,_,_,_,_⟩:=L1041 h5 ⟨by linarith only [z9],by linarith only [T,V,W,Y,Z,z2,z3,z6],by linarith only [z8],by linarith only [z8,z9],by linarith only [F,O,X,z1,z4,z7]⟩;linarith only [E,F,O,X,z1,z4,z7,zA]
       · have _0:=L1181 h1 ⟨by linarith only [E,I],H,by linarith only [K],M,by linarith only [N]⟩;exact x164 _c _s hne _0
     · by_cases N:a.s8+a.s7+a.s6+a.s5≤1
       · have ⟨O,Q,S,T,U⟩:=L1182 h1 ⟨by linarith only [E,I],H,F,N⟩;have ⟨V,W,X⟩:=L1205 h2 ⟨by linarith only [M,Q,S,U],by linarith only [F,O],by linarith only [T],by linarith only [I,T,U],by linarith only [N,O,Q,S,U]⟩;have ⟨Y,Z,z0⟩:=L1111 h3 ⟨by linarith only [X],by linarith only [F,O,T,V],by linarith only [W],by linarith only [W,X],by linarith only [N,O,Q,S,T,U,V,X]⟩;have ⟨z1,z2,z3⟩:=L1112 h4 ⟨by linarith only [z0],by linarith only [F,O,T,V,W,Y],by linarith only [Z],by linarith only [Z,z0],by linarith only [N,O,Q,S,T,U,V,W,X,Y,z0]⟩;have ⟨z4,_,_⟩:=L1113 h5 ⟨by linarith only [z3],by linarith only [F,O,T,V,W,Y,Z,z1],by linarith only [z2],by linarith only [N,O,Q,S,T,U,V,W,X,Y,Z,z0,z1,z3],by linarith only [z2,z3]⟩;linarith only [E,F,O,T,V,W,Y,Z,z1,z2,z4]
       · have ⟨O,Q,S,T,U,V⟩:=L1183 h1 ⟨by linarith only [E,I],H,by linarith only [M],by linarith only [N]⟩
         have ⟨W,X,_,Y,Z⟩:=L1193 h2 ⟨by linarith only [M,S,T,V],by linarith only [N,O],by linarith only [U],by linarith only [M,Q],by linarith only [Q,S,T,V]⟩
         by_cases z0:1≤c.s8+c.s7
         · have ⟨z1,z2,_,z3,z4,z5⟩:=L1194 h3 ⟨by linarith only [Z],Y,by linarith only [M,Q,W],z0,by linarith only [M,Q,W,X],by linarith only [Q,S,V,W,Z]⟩
           by_cases z6:g.s5≤1
           · have ⟨z7,z8,z9,zA,zB⟩:=L1195 h4 ⟨by linarith only [z5],by linarith only [M,Q,W,X,z1],by linarith only [z4],by linarith only [Z,z4,z5],by linarith only [M,Q,W,X,z1,z2],by linarith only [Q,S,T,V,W,X,Z,z1,z5],z6⟩;have ⟨zC,_,_,_⟩:=L1035 h5 ⟨by linarith only [zB],by linarith only [M,Q,W,X,z1,z2,z7],by linarith only [zA],by linarith only [Q,S,T,V,W,X,Z,z1,z5,z6,z7,zA],by linarith only [z3,z4,z8,z9],by linarith only [M,Q,W,X,Z,z1,z2,z4,z5,z7,z9,zA,zB],by linarith only [z3,z5,z8,zB]⟩;linarith only [E,z3,z4,z8,z9,zC]
           · have ⟨z7,z8,z9,zA,zB,zC⟩:=L1196 h4 ⟨by linarith only [z5],by linarith only [M,Q,W,X,z1],by linarith only [z4],by linarith only [Z,z4,z5],by linarith only [Q,S,T,V,W,X,Z,z1,z5],by linarith only [z6]⟩;have ⟨zD,_,_,_,_,_⟩:=L1060 h5 ⟨by linarith only [zC],by linarith only [z6,z7],by linarith only [zB],by linarith only [Q,S,T,V,W,X,Z,z1,z5,z8,zB],by linarith only [z3,z4,z9,zA],by linarith only [M,Q,W,X,z1,z4,z5,z8,zA,zB,zC],by linarith only [z3,z5,z9,zC]⟩;linarith only [E,z3,z4,z9,zA,zD]
         · have ⟨z1,z2,z3,z4,z5⟩:=L1204 h3 ⟨by linarith only [Z],Y,by linarith only [M,Q,W],by linarith only [M,Q,W,X],by linarith only [Q,S,V,W,Z,z0]⟩;have ⟨z6,z7,z8,z9⟩:=L1187 h4 ⟨by linarith only [z0,z3,z5],by linarith only [M,Q,W,X,z1],by linarith only [z4],by linarith only [Z,z4,z5],by linarith only [M,Q,W,X,z1,z2],by linarith only [z0,z3,z5]⟩;have ⟨zA,_,_,_⟩:=L1032 h5 ⟨by linarith only [z9],by linarith only [M,Q,W,X,z1,z2,z6],by linarith only [z8],by linarith only [M,Q,W,X,z1,z2,z4,z6,z7],by linarith only [z8,z9]⟩;linarith only [M,Q,W,X,z1,z2,z4,z6,z7,zA]

theorem solve_H3 : OMA.R_oeis_a164736_R1.H3 := by
  intro u hu10 h5 hdm5 hall
  change (fnNext 1)^[5] u = u at h5
  change fnDMin u = 5 at hdm5
  change ∀ i < 5, fnValid ((fnNext 1)^[i] u) ∧ ((fnNext 1)^[i] u) 0 = 0 ∧ fnDMax ((fnNext 1)^[i] u) ≠ 5 ∧ ((fnNext 1)^[i] u) 9 ≤ 1 at hall
  change fnNext 1 u = u
  set w := ofFn u
  have hw_get : w.get = u := ofFn_get hu10
  have hpos_fn : ∀ i < 5, 0 < fnPos ((fnNext 1)^[i] w.get) := by
    intro i hi; rw [hw_get]; exact (hall i hi).1.1
  have hit := fnNext_iter_get_of_fn hpos_fn
  have hval : ∀ i < 5, isValidCVec ((nextCVec 1)^[i] w) := fun i hi => by
    have h := (hall i hi).1; rw [← hw_get, hit i (by omega)] at h; exact h
  have hc0 : ∀ i < 5, ((nextCVec 1)^[i] w).c0 = 0 := fun i hi => by
    have h := (hall i hi).2.1; rw [← hw_get, hit i (by omega)] at h; exact h
  have hdx5 : ∀ i < 5, ((nextCVec 1)^[i] w).dMax ≠ 5 := fun i hi => by
    have h := (hall i hi).2.2.1; rw [← hw_get, hit i (by omega)] at h; exact h
  have hc9 : ∀ i < 5, ((nextCVec 1)^[i] w).c9 ≤ 1 := fun i hi => by
    have h := (hall i hi).2.2.2; rw [← hw_get, hit i (by omega)] at h; exact h
  have h5w : (nextCVec 1)^[5] w = w := by
    apply get_inj; rw [← hit 5 (by decide), hw_get]; exact h5
  by_contra hne_fn
  have hne : nextCVec 1 w ≠ w := by
    intro heq; apply hne_fn
    change fnNext 1 u = u
    have h0 : 0 < w.posSum := (hval 0 (by decide)).1
    rw [← hw_get, fnNext_get h0, heq]
  set u0 := w; set u1 := nextCVec 1 u0; set u2 := nextCVec 1 u1
  set u3 := nextCVec 1 u2; set u4 := nextCVec 1 u3
  have hu5 : nextCVec 1 u4 = u0 := h5w
  have n1 : NStep 1 u0 u1 := ⟨rfl⟩
  have n2 : NStep 1 u1 u2 := ⟨rfl⟩
  have n3 : NStep 1 u2 u3 := ⟨rfl⟩
  have n4 : NStep 1 u3 u4 := ⟨rfl⟩
  have n5 : NStep 1 u4 u0 := ⟨hu5⟩
  have hiB : ∀ i < 5, InvBS ((nextCVec 1)^[i] w) := fun i hi =>
    invB_of_valid (hval i hi) (hc0 i hi) (hc9 i hi) (hdx5 i hi)
  have cyc : CycB u0 u1 u2 u3 u4 := ⟨⟨n1, n2, n3, n4, n5⟩,
    hiB 0 (by decide), hiB 1 (by decide), hiB 2 (by decide), hiB 3 (by decide), hiB 4 (by decide)⟩
  have hdm5' : u0.dMin = 5 := by
    have h : fnDMin u = 5 := hdm5
    rw [← hw_get] at h; exact h
  have z1 : u0.c1 = 0 := get_eq_zero_of_lt_dMin (v := u0) (k := 1) (by decide) (by omega)
  have z2 : u0.c2 = 0 := get_eq_zero_of_lt_dMin (v := u0) (k := 2) (by decide) (by omega)
  have z3 : u0.c3 = 0 := get_eq_zero_of_lt_dMin (v := u0) (k := 3) (by decide) (by omega)
  have z4_u : u0.c4 = 0 := get_eq_zero_of_lt_dMin (v := u0) (k := 4) (by decide) (by omega)
  have p5 : 1 ≤ u0.c5 := by
    have h0 : 0 < u0.posSum := (hval 0 (by decide)).1
    have h := dMin_pos h0
    rw [hdm5'] at h; exact h
  have _z0 : u0.c0 = 0 := hc0 0 (by decide)
  have _c9 : u0.c9 ≤ 1 := hc9 0 (by decide)
  rcases le_or_gt u0.c9 0 with hc9z | hc9p
  · exact no_b_c9_0 cyc ⟨by omega, p5, by omega⟩ hne
  · exact no_b_c9_1 cyc ⟨by omega, p5, by omega⟩ hne

end A164736.CVec

theorem OMA.solution : OMA.R_oeis_a164736_R1.H3 := A164736.CVec.solve_H3
