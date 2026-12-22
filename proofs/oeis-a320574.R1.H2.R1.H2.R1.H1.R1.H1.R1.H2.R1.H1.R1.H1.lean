import OMAReductions.R_oeis_a320574_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/- OEIS A320574, n = 14 only. The four-distance swap criterion and this
   subdivision are due to @mathceo, following the statement by @max-otc.
   Reflecting columns puts the first rook in the lower half. Each fork
   fixes a row and its opposite. Unfixed rows have the whole remaining
   column set as their domain. The bit mask old includes all squared
   distances between domains, so its zero bits certify absence for every
   completion, even when several rows remain unspecified.
   Each tip encodes two four-bit row indices followed by four five-bit
   witnesses. Each witness selects an endpoint of the swap and another
   fixed row. The checker requires the new distances in increasing order.
   The generated trees are untrusted data checked by kernel reduction. -/
namespace Four
abbrev Board := List (List Nat)
def sq (i j : Nat) := (i-j+(j-i)) * (i-j+(j-i))
def col (i : Nat) : List Nat → Nat
  | [] => 0
  | j :: js => (1 <<< sq i j) ||| col i js
def cols (b : List Nat) : List Nat → Nat
  | [] => 0
  | i :: is => col i b ||| cols b is
def row (a : List Nat) : Board → Nat → Nat
  | [], _ => 0
  | b :: bs, d => (cols b a <<< (d*d)) ||| row a bs (d+1)
def old : Board → Nat
  | [] => 0
  | a :: as => row a as 1 ||| old as
def atRow (B : Board) (x : Nat) := B.getD x []
def val (B : Board) (x : Nat) := (atRow B x).headD 0
def single (B : Board) (x : Nat) := (atRow B x).length == 1
def dist (B : Board) (i j t : Nat) := sq i t + sq (val B j) (val B t)
def fresh (B : Board) (i j t : Nat) := t != i && t != j && single B t &&
  ((old B >>> dist B i j t) &&& 1 == 0)
def good (B : Board) (i j s : Nat) :=
  if s % 32 < 16 then fresh B i j (s % 16) else fresh B j i (s % 16)
def dis (B : Board) (i j s : Nat) :=
  if s % 32 < 16 then dist B i j (s % 16) else dist B j i (s % 16)
def test (B : Board) (i j a b c d : Nat) :=
  i != j && i+j != 13 && single B i && single B j &&
  good B i j a && good B i j b && good B i j c && good B i j d &&
  decide (dis B i j a < dis B i j b) && decide (dis B i j b < dis B i j c) &&
  decide (dis B i j c < dis B i j d)
def leaf (B : Board) (z : Nat) :=
  test B (z%16) (z/16%16) (z/256) (z/8192) (z/262144) (z/8388608)
inductive Cert
  | tip (n : Nat)
  | fork (l : List Cert)
def every (f : Nat → Cert → Bool) : List Nat → List Cert → Bool
  | [], _ => true
  | _, [] => false
  | a::as, c::cs => f a c && every f as cs
def run : Nat → Board → Board → List Nat → Cert → Bool
  | 0, _, _, _, _ => false
  | _+1, l, r, u, .tip z => leaf (l ++ List.replicate u.length u ++ r) z
  | k+1, l, r, u, .fork cs => every (fun a c =>
      run k (l ++ [[a]]) ([13-a]::r) ((u.erase a).erase (13-a)) c) u cs
def Pass (k : Nat) (l r : Board) (u : List Nat) := ∃ c, run k l r u c = true

theorem collect (f : Nat → Cert → Bool) (u : List Nat)
    (h : ∀ a ∈ u, ∃ c, f a c = true) : ∃ cs, every f u cs = true := by
  induction u with
  | nil => exact ⟨[], rfl⟩
  | cons a as ih =>
    obtain ⟨c,hc⟩ := h a (by simp)
    obtain ⟨cs,hcs⟩ := ih (fun b hb => h b (by simp [hb]))
    exact ⟨c::cs, by simp only [every, hc, hcs, Bool.and_self]⟩

theorem branch {k : Nat} {l r : Board} {u : List Nat}
    (h : ∀ a ∈ u, Pass k (l ++ [[a]]) ([13-a]::r) ((u.erase a).erase (13-a))) :
    Pass (k+1) l r u := by
  obtain ⟨cs,hcs⟩ := collect (fun a c =>
    run k (l ++ [[a]]) ([13-a]::r) ((u.erase a).erase (13-a)) c) u h
  exact ⟨.fork cs, hcs⟩

-- Storing each checked certificate with its verification keeps kernel
-- evaluation local to that definition, bounding peak replay memory.
def Checked (k : Nat) (l r : Board) (u : List Nat) :=
  {c : Cert // run k l r u c = true}

theorem passed {k : Nat} {l r : Board} {u : List Nat}
    (x : Checked k l r u) : Pass k l r u := ⟨x.val,x.property⟩
theorem col_bit {a b : Nat} {l : List Nat} (h : b ∈ l) :
    (col a l).testBit (sq a b) = true := by
  induction l with
  | nil => simp at h
  | cons c l ih =>
    rw [col, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp h with rfl | hm
    · left; simp [Nat.testBit_shiftLeft]
    · exact .inr (ih hm)

theorem cols_bit {a b : Nat} {l r : List Nat} (ha : a ∈ l) (hb : b ∈ r) :
    (cols r l).testBit (sq a b) = true := by
  induction l with
  | nil => simp at ha
  | cons c l ih =>
    rw [cols, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp ha with rfl | hm
    · exact .inl (col_bit hb)
    · exact .inr (ih hm)

theorem row_bit {a b : Nat} {l : List Nat} (ha : a ∈ l) (B : Board) (j d : Nat)
    (hb : b ∈ atRow B j) :
    (row l B d).testBit ((d+j)*(d+j) + sq a b) = true := by
  induction B generalizing j d with
  | nil => simp [atRow,List.getD] at hb
  | cons c B ih =>
    rw [row, Nat.testBit_or, Bool.or_eq_true]
    cases j with
    | zero =>
      left
      simp only [Nat.add_zero, Nat.testBit_shiftLeft, Nat.le_add_right,
        ge_iff_le, decide_true, Bool.true_and, Nat.add_sub_cancel_left]
      exact cols_bit ha (show b ∈ c from hb)
    | succ j =>
      right
      rw [show d+j.succ = d+1+j by omega]
      exact ih j (d+1) hb

theorem old_bit {a b : Nat} (B : Board) (i j : Nat) (lt : i < j)
    (ha : a ∈ atRow B i) (hb : b ∈ atRow B j) :
    (old B).testBit (sq i j + sq a b) = true := by
  induction B generalizing i j with
  | nil => simp [atRow,List.getD] at ha
  | cons c B ih =>
    rw [old, Nat.testBit_or, Bool.or_eq_true]
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        left
        rw [show sq 0 j.succ = (1+j)*(1+j) by simp [sq, Nat.add_comm]]
        exact row_bit (l:=c) ha B j 1 hb
      | succ i =>
        right
        rw [show sq i.succ j.succ = sq i j by simp [sq]]
        exact ih i j (by omega) ha hb

abbrev P := Equiv.Perm (Fin 14)
def colors (s : P) :=
  (Finset.univ.filter (fun p : Fin 14 × Fin 14 => p.1 < p.2)).image
    (fun p => ((p.1 : ℤ) - p.2)^2 + ((s p.1 : ℤ) - s p.2)^2)
def Fits (s : P) (B : Board) :=
  B.length = 14 ∧ ∀ i : Fin 14, (s i).val ∈ atRow B i.val
def Wins (s : P) := ∃ x y : Fin 14, x ≠ y ∧
  (∀ i : Fin 14, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
  4 ≤ (colors (s * Equiv.swap x y) \ colors s).card

theorem sq_cast (a b : Nat) : (sq a b : ℤ) = ((a : ℤ)-b)^2 := by
  unfold sq
  rcases le_total a b with h|h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_mul, Nat.cast_sub h]; ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_mul, Nat.cast_sub h]; ring

theorem excluded {s : P} {B : Board} (h : Fits s B) (v : Nat)
    (hv : (old B >>> v) &&& 1 = 0) : (v : ℤ) ∉ colors s := by
  intro hm
  obtain ⟨⟨i,j⟩,hij,he⟩ := Finset.mem_image.mp hm
  have hh := old_bit B i.val j.val (Finset.mem_filter.mp hij).2 (h.2 i) (h.2 j)
  have eq : sq i.val j.val + sq (s i).val (s j).val = v := by
    apply Int.ofNat_inj.mp
    rw [Nat.cast_add, sq_cast, sq_cast]
    exact he
  rw [eq] at hh
  have ht : (old B >>> v).testBit 0 = true := by simpa [Nat.testBit_shiftRight] using hh
  rw [Nat.and_one_is_mod] at hv
  simp [Nat.testBit_zero,hv] at ht

theorem single_lt {s : P} {B : Board} (h : Fits s B) {i : Nat}
    (hi : single B i = true) : i < 14 := by
  by_contra! hn
  have he : B.length ≤ i := by rw [h.1]; exact hn
  simp [single, atRow, List.getD_eq_getElem?_getD, List.getElem?_eq_none he] at hi

theorem single_val {s : P} {B : Board} (h : Fits s B) (i : Fin 14)
    (hi : single B i.val = true) : val B i.val = (s i).val := by
  obtain ⟨v,hv⟩ := List.length_eq_one_iff.mp (beq_iff_eq.mp hi)
  have hm := h.2 i
  simp [hv] at hm
  simp [val,hv,hm]

theorem in_colors (s : P) (x y : Fin 14) (h : x ≠ y) :
    ((x : ℤ) - y)^2 + ((s x : ℤ) - s y)^2 ∈ colors s := by
  rcases lt_or_gt_of_ne h with h|h
  · exact Finset.mem_image.mpr ⟨(x,y), by simp [h], rfl⟩
  · refine Finset.mem_image.mpr ⟨(y,x), by simp [h], ?_⟩
    dsimp; ring

theorem fresh_mem {s : P} {B : Board} (h : Fits s B) (x y : Fin 14)
    (hy : single B y.val = true) (t : Nat) (hf : fresh B x.val y.val t = true) :
    (dist B x.val y.val t : ℤ) ∈ colors (s * Equiv.swap x y) \ colors s := by
  simp only [fresh,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at hf
  obtain ⟨⟨⟨hn,hm⟩,ht⟩,hz⟩ := hf
  let w : Fin 14 := ⟨t,single_lt h ht⟩
  have hx : w ≠ x := fun he => hn (congrArg Fin.val he)
  have hw : w ≠ y := fun he => hm (congrArg Fin.val he)
  refine Finset.mem_sdiff.mpr ⟨?_,excluded h _ hz⟩
  change (↑(sq x.val w.val + sq (val B y.val) (val B w.val)) : ℤ) ∈ _
  rw [Nat.cast_add, sq_cast, sq_cast, single_val h y hy, single_val h w ht]
  simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne hx hw] using in_colors (s * Equiv.swap x y) x w hx.symm

theorem good_mem {s : P} {B : Board} (h : Fits s B) (x y : Fin 14)
    (hx : single B x.val = true) (hy : single B y.val = true) (t : Nat)
    (hf : good B x.val y.val t = true) :
    (dis B x.val y.val t : ℤ) ∈ colors (s * Equiv.swap x y) \ colors s := by
  unfold good at hf
  unfold dis
  split <;> split at hf <;> try contradiction
  · exact fresh_mem h x y hy _ hf
  · rw [Equiv.swap_comm]
    exact fresh_mem h y x hx _ hf

theorem four {S : Finset ℤ} {a b c d : Nat}
    (ha : (a : ℤ) ∈ S) (hb : (b : ℤ) ∈ S) (hc : (c : ℤ) ∈ S) (hd : (d : ℤ) ∈ S)
    (hab : a < b) (hbc : b < c) (hcd : c < d) : 4 ≤ S.card := by
  have sub : ({(a : ℤ),(b : ℤ),(c : ℤ),(d : ℤ)} : Finset ℤ) ⊆ S := by
    simp [Finset.insert_subset_iff, ha,hb,hc,hd]
  apply le_trans _ (Finset.card_le_card sub)
  rw [Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]

theorem test_win {s : P} {B : Board} (h : Fits s B) (i j a b c d : Nat)
    (ht : test B i j a b c d = true) : Wins s := by
  simp only [test, Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hne,hr⟩,hi⟩,hj⟩,ha⟩,hb⟩,hc⟩,hd⟩,hab⟩,hbc⟩,hcd⟩ := ht
  let x : Fin 14 := ⟨i,single_lt h hi⟩
  let y : Fin 14 := ⟨j,single_lt h hj⟩
  refine ⟨x,y,fun he => hne (congrArg Fin.val he),?_,?_⟩
  · intro w hw
    have xi := single_lt h hi
    have yj := single_lt h hj
    rcases hw with rfl|rfl <;> simp only [Fin.ext_iff, Fin.val_rev, x,y] <;> omega
  · have f := good_mem h x y hi hj
    exact four (f a ha) (f b hb) (f c hc) (f d hd) hab hbc hcd
def box (l r : Board) (u : List Nat) := l ++ List.replicate u.length u ++ r

theorem lookup (l r : Board) (u : List Nat) (i : Nat) :
    atRow (box l r u) i =
      if i < l.length then atRow l i else
      if i < l.length + u.length then u else atRow r (i-(l.length+u.length)) := by
  simp only [atRow,box,List.getD_eq_getElem?_getD]
  split
  · rw [List.getElem?_append_left (by simp; omega),List.getElem?_append_left (by omega)]
  · split
    · rw [List.getElem?_append_left (by simp; omega),List.getElem?_append_right (by omega),
          List.getElem?_replicate, if_pos (by omega)]
      rfl
    · rw [List.getElem?_append_right (by simp; omega)]
      simp

def Sym (s : P) := ∀ i, s (Fin.rev i) = (s i).rev

theorem advance {s : P} (hs : Sym s) {l r : Board} {u : List Nat}
    (hl : l.length = r.length) (hu : 2 ≤ u.length)
    (h : Fits s (box l r u)) :
    ∃ a ∈ u, Fits s (box (l ++ [[a]]) ([13-a]::r) ((u.erase a).erase (13-a))) := by
  have len := h.1
  simp only [box,List.length_append,List.length_replicate] at len
  let x : Fin 14 := ⟨l.length,by omega⟩
  let a := (s x).val
  have hx : x.val = l.length := rfl
  have hy : x.rev.val = 13-l.length := by rw [Fin.val_rev,hx]; omega
  have ha : a < 14 := (s x).isLt
  have hb : (s x.rev).val = 13-a := by rw [hs, Fin.val_rev]; unfold a; omega
  have ax := h.2 x
  have ay := h.2 x.rev
  rw [lookup,hx,if_neg (by omega),if_pos (by omega)] at ax
  rw [lookup,hy,if_neg (by omega),if_pos (by omega),hb] at ay
  change a ∈ u at ax
  have hm := (List.mem_erase_of_ne (show 13-a ≠ a by omega)).mpr ay
  have eu : ((u.erase a).erase (13-a)).length = u.length-2 := by
    rw [List.length_erase_of_mem hm,List.length_erase_of_mem ax]; omega
  refine ⟨a,ax,?_,?_⟩
  · simp only [box,List.length_append,List.length_replicate,List.length_cons,List.length_nil,eu]
    omega
  intro i
  have hi := h.2 i
  rw [lookup] at hi ⊢
  simp only [List.length_append,List.length_cons,List.length_nil,eu]
  by_cases il : i.val < l.length
  · rw [if_pos il] at hi
    rw [if_pos (by omega)]
    simpa only [atRow,List.getD_eq_getElem?_getD,List.getElem?_append_left il] using hi
  rw [if_neg il] at hi
  by_cases ix : i = x
  · subst i
    rw [if_pos (by omega)]
    simp [atRow,List.getD_eq_getElem?_getD,a,x]
  have nx : i.val ≠ x.val := fun e => ix (Fin.ext e)
  rw [if_neg (by omega)]
  by_cases iy : i = x.rev
  · subst i
    rw [if_neg (by omega),show x.rev.val-(l.length+(0+1)+(u.length-2)) = 0 by omega,hb]
    exact List.mem_singleton_self _
  have ny : i.val ≠ x.rev.val := fun e => iy (Fin.ext e)
  split
  · rw [if_pos (by omega)] at hi
    have ne : (s i).val ≠ a := fun e => ix (s.injective (Fin.ext e))
    have nr : (s i).val ≠ 13-a := fun e => iy (s.injective (Fin.ext (e.trans hb.symm)))
    rwa [List.mem_erase_of_ne nr,List.mem_erase_of_ne ne]
  · rw [if_neg (by omega)] at hi
    rw [show i.val-(l.length+(0+1)+(u.length-2)) = (i.val-(l.length+u.length))+1 by omega]
    exact hi

theorem selectCert (f : Nat → Cert → Bool) (u : List Nat) (cs : List Cert)
    (h : every f u cs = true) (a : Nat) (ha : a ∈ u) : ∃ c, f a c = true := by
  induction u generalizing cs with
  | nil => simp at ha
  | cons b bs ih =>
    cases cs with
    | nil => simp [every] at h
    | cons c cs =>
      rw [every,Bool.and_eq_true] at h
      rcases List.mem_cons.mp ha with rfl|hm
      · exact ⟨_,h.1⟩
      · exact ih cs h.2 hm

theorem sound {s : P} (hs : Sym s) (k : Nat) (l r : Board) (u : List Nat)
    (hl : l.length = r.length) (hk : l.length+k = 7)
    (h : Fits s (box l r u)) (p : Pass k l r u) : Wins s := by
  induction k generalizing l r u with
  | zero =>
    obtain ⟨c,hc⟩ := p
    simp [run] at hc
  | succ k ih =>
    obtain ⟨c,hc⟩ := p
    cases c with
    | tip z =>
      rw [run,leaf] at hc
      exact test_win h _ _ _ _ _ _ hc
    | fork cs =>
      have len := h.1
      simp only [box,List.length_append,List.length_replicate] at len
      obtain ⟨a,ha,hfit⟩ := advance hs hl (by omega) h
      rw [run] at hc
      apply ih _ _ _ (by simp [hl]) (by simp; omega) hfit
      exact selectCert _ u cs hc a ha

theorem reflect_colors (s : P) : colors (Fin.revPerm * s) = colors s := by
  unfold colors
  apply Finset.image_congr
  intro p _
  simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev]
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast
  ring

theorem reflect_win (s : P) (h : Wins (Fin.revPerm * s)) : Wins s := by
  obtain ⟨x,y,hxy,hr,hc⟩ := h
  rw [mul_assoc,reflect_colors,reflect_colors] at hc
  exact ⟨x,y,hxy,hr,hc⟩

theorem symmetry (s : P) (h : Fin.revPerm * s * Fin.revPerm = s) : Sym s := by
  intro i
  have he := DFunLike.congr_fun h i.rev
  simpa [Equiv.Perm.mul_apply] using he.symm

theorem reduce (ok : ∀ a : Nat, a < 7 →
    Pass 6 [[a]] [[13-a]] (((List.range 14).erase a).erase (13-a)))
    (s : P) (hs : Sym s) (h0 : (s 0).val < 7) : Wins s := by
  have fit : Fits s (box [] [] (List.range 14)) := by
    refine ⟨by simp [box],?_⟩
    intro i
    rw [lookup]
    simp [i.isLt,(s i).isLt]
  obtain ⟨a,ha,hf⟩ := advance hs rfl (by simp) fit
  have he := hf.2 0
  change (s 0).val ∈ atRow (box [[a]] _ _) 0 at he
  rw [lookup,if_pos (by simp)] at he
  change (s 0).val ∈ [a] at he
  rw [List.mem_singleton] at he
  exact sound hs 6 [[a]] [[13-a]] _ rfl rfl hf (ok a (by omega))

theorem finish (ok : ∀ a : Nat, a < 7 →
    Pass 6 [[a]] [[13-a]] (((List.range 14).erase a).erase (13-a)))
    (s : P) (h : Fin.revPerm * s * Fin.revPerm = s) : Wins s := by
  have hs := symmetry s h
  by_cases hl : (s 0).val < 7
  · exact reduce ok s hs hl
  apply reflect_win
  apply reduce ok
  · intro i
    simp only [Equiv.Perm.mul_apply,Fin.revPerm_apply,hs i]
  · simp only [Equiv.Perm.mul_apply,Fin.revPerm_apply,Fin.val_rev]; omega
set_option maxRecDepth 4096 in
def cp0_1 := Cert.fork [.fork [.tip 250837520,.tip 238250800,.tip 107833904,.tip 229730864,.tip 229730864,.tip 250833440,.tip 250833424,.tip 242047504],.tip 246909984,.tip 246909984,.tip 250719264,.tip 238390048,.tip 238390048,.tip 250719264,.tip 112439728,.tip 250719264,.tip 250706704]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p0_1 : Checked 5 [[0], [1]] [[12], [13]] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := ⟨cp0_1, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp0_2 := Cert.fork [.tip 233933584,.tip 116615952,.tip 246913824,.fork [.tip 238111504,.tip 116607760,.tip 116607760,.tip 246909712,.tip 246909712,.tip 116484624,.tip 237922832,.tip 103703312],.fork [.tip 238111504,.tip 246913552,.tip 246913552,.tip 250718752,.tip 250718752,.tip 246909456,.tip 116550160,.tip 105734928],.fork [.tip 238111504,.tip 246913552,.tip 246913552,.tip 250718752,.tip 250718752,.tip 246909456,.tip 116550160,.tip 105734928],.fork [.tip 116492816,.tip 246913552,.tip 246913552,.tip 238389792,.tip 238389792,.tip 246909456,.tip 116550160,.tip 116495120],.tip 250719264,.fork [.tip 103381776,.tip 246913552,.tip 238385696,.tip 250719008,.tip 250719008,.tip 250719008,.tip 250719008,.tip 105741072],.tip 116490768]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p0_2 : Checked 5 [[0], [2]] [[11], [13]] [1, 3, 4, 5, 6, 7, 8, 9, 10, 12] := ⟨cp0_2, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp0_3 := Cert.fork [.tip 246258720,.tip 246909712,.fork [.tip 225549072,.tip 116214544,.tip 246913808,.tip 246913808,.tip 246913808,.tip 246913808,.tip 116615952,.tip 238252816],.fork [.tip 238115600,.tip 246897424,.tip 242174480,.tip 246913808,.tip 246913808,.tip 246913808,.tip 246913808,.tip 238252816],.fork [.tip 238115600,.tip 115956496,.tip 241920528,.tip 246913808,.tip 246913808,.tip 246913808,.tip 246913808,.tip 238252816],.fork [.tip 225544720,.tip 246893072,.tip 116611856,.tip 246913808,.tip 246913808,.tip 246913808,.tip 246909984,.tip 116495120],.tip 250719264,.fork [.tip 238111504,.tip 246893072,.fork [.tip 103107344,.tip 241652240,.tip 116611856,.tip 116611856,.tip 241776912,.tip 220816400],.fork [.tip 103238416,.tip 241512976,.tip 116603664,.tip 246913808,.tip 246909200,.tip 106122000],.tip 246910000,.tip 246910000,.tip 250718752,.tip 238185232],.tip 246385952,.fork [.tip 112282384,.tip 238246672,.tip 116497168,.tip 116497168,.tip 116497168,.tip 116497168,.tip 116497168,.tip 238123792]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p0_3 : Checked 5 [[0], [3]] [[10], [13]] [1, 2, 4, 5, 6, 7, 8, 9, 11, 12] := ⟨cp0_3, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp0_4 := Cert.fork [.tip 246901776,.tip 246905872,.fork [.tip 116230672,.tip 242051600,.tip 246905360,.tip 116362288,.tip 116362288,.tip 116362288,.tip 116615952,.tip 116232976],.fork [.tip 246893600,.tip 250317616,.tip 116091408,.tip 246910000,.tip 246910000,.tip 246913824,.tip 246910000,.tip 246780688],.fork [.tip 246778640,.tip 246893600,.tip 116091408,.tip 116757168,.tip 246910000,.tip 246909984,.tip 246910000,.tip 112356112],.fork [.tip 221612832,.tip 115972896,.tip 246897424,.tip 246782752,.tip 246782752,.tip 246909984,.tip 246782752,.tip 246780688],.fork [.tip 246778640,.tip 246893600,.tip 246893072,.tip 246910000,.tip 246910000,.tip 246909984,.tip 116485168,.tip 112356112],.fork [.tip 112282384,.tip 246909456,.tip 250719264,.tip 246910000,.tip 246910000,.tip 250719264,.tip 238381600,.tip 112356112],.tip 246262816,.fork [.tip 221616928,.tip 115972880,.tip 112417552,.tip 246782736,.tip 246782736,.tip 112352016,.tip 246782736,.tip 246782736]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p0_4 : Checked 5 [[0], [4]] [[9], [13]] [1, 2, 3, 5, 6, 7, 8, 10, 11, 12] := ⟨cp0_4, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp0_5 := Cert.fork [.tip 250457104,.tip 246905872,.fork [.tip 225282576,.tip 225414160,.tip 116345872,.tip 246901776,.tip 246901776,.tip 246901776,.tip 116362256,.tip 246903568],.fork [.tip 246893584,.tip 246909968,.tip 246901776,.tip 246783024,.tip 246782480,.tip 246901776,.tip 246909968,.tip 116232992],.fork [.tip 246893584,.tip 116100112,.tip 115972880,.tip 246893584,.tip 116757168,.tip 246782736,.tip 246909968,.tip 246778656],.fork [.tip 115968784,.tip 116100112,.tip 115972880,.tip 246893584,.tip 246782752,.tip 246782736,.tip 246909968,.tip 246835984],.fork [.tip 115968784,.tip 116100112,.tip 246893584,.tip 246783024,.tip 246782480,.tip 250710560,.tip 246909968,.tip 246835984],.tip 246909984,.fork [.tip 238181136,.tip 116608016,.tip 246909968,.tip 246909968,.tip 116492816,.tip 116492816,.tip 246909968,.tip 240016144],.tip 113876400]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p0_5 : Checked 5 [[0], [5]] [[8], [13]] [1, 2, 3, 4, 6, 7, 9, 10, 11, 12] := ⟨cp0_5, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp0_6 := Cert.fork [.tip 246377504,.fork [.tip 225291024,.tip 230120464,.tip 250461200,.tip 250461200,.tip 230132240,.tip 250461200,.tip 250461200,.tip 230058768],.fork [.tip 250198800,.tip 116096016,.tip 246905360,.tip 116365856,.tip 246905888,.tip 246905888,.tip 246905872,.tip 246903568],.fork [.tip 250194704,.tip 116091936,.tip 229870112,.tip 116234784,.tip 246901792,.tip 116235296,.tip 246901792,.tip 246835984],.fork [.tip 246893600,.tip 246897680,.tip 246897424,.tip 246893584,.tip 246782752,.tip 246909984,.tip 116812704,.tip 245996336],.fork [.tip 116739120,.tip 246897680,.tip 246897696,.tip 246893584,.tip 246567328,.tip 246778416,.tip 116814496,.tip 112439968],.fork [.tip 245996592,.tip 246897680,.tip 250317856,.tip 116756896,.tip 246567328,.tip 250710560,.tip 116814240,.tip 245996592],.fork [.tip 221617184,.tip 246897680,.tip 246783008,.tip 112433696,.tip 246783008,.tip 112429600,.tip 95001632,.tip 246004768],.fork [.tip 221608720,.tip 246897680,.tip 246256032,.tip 246266400,.tip 246909456,.tip 246770736,.tip 95769376,.tip 114129680],.tip 113876400]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p0_6 : Checked 5 [[0], [6]] [[7], [13]] [1, 2, 3, 4, 5, 8, 9, 10, 11, 12] := ⟨cp0_6, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp0_7 := Cert.fork [.tip 246377504,.fork [.tip 230132496,.tip 230120464,.tip 250461200,.tip 230132240,.tip 250461200,.tip 250461200,.tip 250461200,.tip 116550416],.fork [.tip 250198800,.tip 116096016,.tip 246905360,.tip 229874208,.tip 116235296,.tip 116235296,.tip 246905872,.tip 246903568],.tip 246901792,.fork [.tip 90807088,.tip 246897680,.tip 246897424,.tip 246893584,.tip 246643760,.tip 246766384,.tip 116812704,.tip 114273440],.fork [.tip 250194976,.tip 246897680,.tip 115973152,.tip 246893584,.tip 116757152,.tip 246783008,.tip 116814496,.tip 167088800],.tip 116804784,.fork [.tip 250194976,.tip 246897680,.tip 246557360,.tip 246913568,.tip 246559664,.tip 116804768,.tip 246770208,.tip 246000672],.fork [.tip 116488976,.tip 246897680,.tip 246783024,.tip 246909456,.tip 246770736,.tip 112041008,.tip 95769376,.tip 239958800],.tip 114011312]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p0_7 : Checked 5 [[0], [7]] [[6], [13]] [1, 2, 3, 4, 5, 8, 9, 10, 11, 12] := ⟨cp0_7, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp0_8 := Cert.fork [.tip 250457104,.fork [.tip 230005776,.tip 230116368,.tip 230001168,.tip 230001168,.tip 250457104,.tip 250457104,.tip 250457104,.tip 230063120],.fork [.tip 225291280,.tip 225291280,.tip 230116368,.tip 250457104,.tip 250457104,.tip 250457104,.tip 250457104,.tip 229987088],.tip 246901792,.fork [.tip 221612816,.tip 250194960,.tip 115972880,.tip 246893584,.tip 246575792,.tip 246782736,.tip 114273456,.tip 246835984],.fork [.tip 250194960,.tip 250194960,.tip 115972880,.tip 246893584,.tip 246782752,.tip 246782736,.tip 116812960,.tip 246778656],.tip 116804784,.tip 116796592,.fork [.tip 108157712,.tip 115960848,.tip 112036368,.tip 112036368,.tip 246770704,.tip 246770704,.tip 246770704,.tip 166877968],.tip 114011312]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p0_8 : Checked 5 [[0], [8]] [[5], [13]] [1, 2, 3, 4, 6, 7, 9, 10, 11, 12] := ⟨cp0_8, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp0_9 := Cert.fork [.tip 246377504,.fork [.tip 112429584,.tip 230115856,.tip 230115856,.tip 229726768,.tip 250460688,.tip 116747424,.tip 250448416,.tip 112360464],.fork [.tip 225282832,.tip 250309904,.tip 246901792,.tip 246901808,.tip 246901808,.tip 246901792,.tip 250456592,.tip 103443216],.fork [.tip 250186512,.tip 250178608,.tip 246893600,.tip 116796576,.tip 116796576,.tip 247884960,.tip 163933344,.tip 246573840],.fork [.tip 221473568,.tip 246893600,.tip 246893600,.tip 116757168,.tip 116796576,.tip 116798368,.tip 116796576,.tip 112421664],.fork [.tip 250186512,.tip 115972896,.tip 246893600,.tip 246782752,.tip 246782752,.tip 116798368,.tip 246782752,.tip 246573840],.fork [.tip 246107184,.tip 116870192,.tip 113749168,.tip 116796576,.tip 116796576,.tip 247884960,.tip 248392864,.tip 167129760],.fork [.tip 250187040,.tip 250194704,.tip 114011312,.tip 248130720,.tip 248130720,.tip 248130720,.tip 246770192,.tip 246502160],.tip 114011312,.tip 114011312]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p0_9 : Checked 5 [[0], [9]] [[4], [13]] [1, 2, 3, 5, 6, 7, 8, 10, 11, 12] := ⟨cp0_9, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp0_10 := Cert.fork [.tip 250449168,.fork [.tip 112018192,.fork [.tip 116483088,.tip 250460432,.tip 250456336,.tip 229218592,.tip 229214496,.tip 116482576],.tip 116223024,.fork [.tip 112018448,.tip 230107408,.tip 250460432,.tip 96946480,.tip 250448160,.tip 104163856],.fork [.tip 104163856,.tip 230107408,.tip 250460432,.tip 250562848,.tip 250459152,.tip 104163856],.tip 150301856,.fork [.tip 91322896,.tip 250460432,.tip 250458896,.tip 250458896,.tip 229724960,.tip 91322896],.tip 114129424],.fork [.tip 107850512,.tip 116091424,.fork [.tip 225534992,.tip 230115600,.tip 250460688,.tip 250460688,.tip 230119696,.tip 111643408],.fork [.tip 116483088,.tip 216901904,.tip 250460432,.tip 246901792,.tip 229980432,.tip 111643408],.fork [.tip 116488720,.tip 216901904,.tip 230107664,.tip 250456592,.tip 250456336,.tip 82934288],.tip 113749152,.tip 250456592,.tip 230058768],.fork [.tip 221362960,.tip 250198800,.tip 246905360,.fork [.tip 116220944,.tip 246901008,.tip 246905104,.tip 246782752,.tip 246782496,.tip 116206352],.fork [.tip 104295184,.tip 246901008,.tip 116337168,.tip 246901264,.tip 246782496,.tip 116206352],.tip 246901264,.tip 246004528,.tip 87520016],.fork [.tip 221362960,.tip 250198800,.tip 246897424,.fork [.tip 104293392,.tip 249936656,.tip 246905360,.tip 246905360,.tip 112426032,.tip 104151824],.tip 113749152,.tip 246901264,.tip 246766352,.tip 87520016],.fork [.tip 250187024,.fork [.tip 104162320,.tip 212824848,.tip 112163088,.tip 221608720,.tip 112161808,.tip 111508240],.tip 246897424,.fork [.tip 112157712,.tip 213220112,.tip 115964688,.tip 115964688,.tip 107707440,.tip 111508240],.tip 113749152,.tip 113668800,.tip 113671600,.tip 103396112],.tip 113749168,.fork [.tip 250187024,.tip 250194704,.tip 113750704,.tip 113750704,.tip 113750704,.tip 113749152,.tip 246762256,.tip 103396112],.tip 113917360,.tip 113917360]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p0_10 : Checked 5 [[0], [10]] [[3], [13]] [1, 2, 4, 5, 6, 7, 8, 9, 11, 12] := ⟨cp0_10, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp0_11 := Cert.fork [.tip 229745168,.fork [.tip 230130448,.tip 230115856,.tip 229596192,.tip 116227104,.tip 116227104,.tip 116227104,.tip 116227104,.tip 107854864],.fork [.tip 104098320,.tip 250456592,.tip 246782768,.tip 246766128,.fork [.tip 230114320,.tip 104282640,.tip 230111760,.tip 107854352,.tip 111629328,.tip 230070800],.tip 246901280,.tip 246901280,.tip 246500624],.fork [.tip 246524432,.tip 250194448,.tip 246893072,.tip 246783008,.tip 112429600,.tip 107973152,.tip 112431904,.tip 246500624],.fork [.tip 111962640,.tip 250194448,.tip 246893072,.tip 146254512,.tip 246909472,.tip 146256560,.tip 246911776,.tip 103394064],.fork [.tip 111962640,.tip 250194448,.tip 246893072,.tip 246909472,.tip 146254512,.tip 246905888,.tip 246911776,.tip 103394064],.fork [.tip 111962640,.tip 221604368,.tip 115960336,.tip 246909472,.tip 150309552,.tip 246573744,.tip 246772496,.tip 103394064],.tip 113750704,.fork [.tip 116615696,.tip 95900176,.tip 246264336,.tip 246264336,.tip 246264336,.tip 246264336,.tip 246264336,.tip 116619792],.tip 103660304]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p0_11 : Checked 5 [[0], [11]] [[2], [13]] [1, 3, 4, 5, 6, 7, 8, 9, 10, 12] := ⟨cp0_11, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp0_12 := Cert.fork [.tip 230130192,.tip 246643728,.tip 246783008,.tip 246783008,.tip 112294944,.tip 112294944,.tip 246783008,.tip 113749168,.tip 246649360,.tip 95918864]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p0_12 : Checked 5 [[0], [12]] [[1], [13]] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := ⟨cp0_12, by decide +kernel⟩
theorem p0 : Pass 6 [[0]] [[13]] [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] := by
  apply branch
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact passed p0_1
  · exact passed p0_2
  · exact passed p0_3
  · exact passed p0_4
  · exact passed p0_5
  · exact passed p0_6
  · exact passed p0_7
  · exact passed p0_8
  · exact passed p0_9
  · exact passed p0_10
  · exact passed p0_11
  · exact passed p0_12
set_option maxRecDepth 4096 in
def cp1_0 := Cert.fork [.tip 116751120,.tip 242592801,.tip 242592800,.tip 242592800,.tip 246778656,.tip 246778656,.fork [.tip 246106896,.tip 116742672,.tip 246630944,.tip 242584096,.tip 242584096,.tip 242592816,.tip 246776112,.tip 246241808],.tip 242592800,.tip 242592800,.tip 95787808]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p1_0 : Checked 5 [[1], [0]] [[13], [12]] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := ⟨cp1_0, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp1_2 := Cert.fork [.tip 116882464,.tip 116890384,.tip 116890384,.fork [.tip 108100368,.tip 237722384,.tip 116890384,.tip 116890384,.tip 116890384,.tip 116890384,.tip 116890384,.tip 237990672],.fork [.tip 246647568,.tip 250698256,.tip 250698512,.tip 116890384,.tip 116890384,.tip 116890384,.tip 116488992,.tip 108161808],.fork [.tip 246647568,.tip 250698256,.tip 116886032,.tip 116886032,.fork [.tip 241531664,.tip 241662480,.tip 108215056,.tip 246651664,.tip 246651664,.tip 240220944],.fork [.tip 212826640,.tip 108215056,.tip 246651664,.tip 246651664,.tip 246651664,.tip 170883600],.tip 250719281,.tip 108161808],.fork [.tip 116759568,.tip 250698256,.tip 116886032,.tip 246909744,.fork [.tip 116889872,.tip 241531408,.tip 108215056,.tip 246651664,.tip 108100112,.tip 246649872],.fork [.tip 116889872,.tip 241529616,.tip 246651664,.tip 246651664,.tip 237844752,.tip 246649872],.tip 89021888,.tip 246649616],.fork [.tip 116759568,.tip 250698256,.tip 116886032,.fork [.tip 250817296,.tip 108210960,.tip 246647568,.tip 246647568,.tip 108095760,.tip 240159504],.fork [.tip 116889872,.tip 246651152,.tip 246647312,.tip 246647312,.tip 246647056,.tip 108168208],.fork [.tip 241531408,.tip 108210960,.tip 246647568,.tip 246647568,.tip 108095760,.tip 168917520],.tip 250694704,.tip 108165648],.tip 116886288,.tip 116759568]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p1_2 : Checked 5 [[1], [2]] [[11], [12]] [0, 3, 4, 5, 6, 7, 8, 9, 10, 13] := ⟨cp1_2, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp1_3 := Cert.fork [.tip 229608464,.tip 246913808,.fork [.tip 116476944,.tip 246913552,.tip 246909712,.tip 246909712,.tip 246909712,.tip 116484624,.tip 246911760,.tip 238184976],.fork [.tip 116476944,.tip 246913552,.tip 246913552,.tip 246913552,.tip 250710576,.tip 246909456,.tip 246911760,.tip 238184976],.fork [.tip 116476944,.tip 246913552,.tip 246913552,.tip 246901280,.tip 246909456,.tip 246909456,.tip 246911760,.tip 238184976],.fork [.tip 116476944,.tip 246913552,.tip 246913552,.fork [.tip 217155856,.tip 116599056,.tip 116599056,.tip 116492832,.tip 238193184,.tip 238191632],.tip 246909456,.tip 246909456,.tip 246911760,.tip 116495120],.fork [.tip 116476944,.tip 246913552,.tip 246913552,.tip 246913552,.tip 250710576,.tip 246909456,.fork [.tip 103119632,.tip 116599056,.tip 246909200,.tip 116497184,.tip 246909984,.tip 106003216],.tip 238184976],.fork [.tip 237607696,.tip 246913552,.fork [.tip 238107408,.tip 241515280,.tip 246913808,.tip 246913808,.tip 246913808,.tip 238191632],.fork [.tip 82402064,.tip 241515280,.tip 246913808,.tip 246913808,.tip 246913808,.tip 106121744],.fork [.tip 238107408,.tip 241515280,.tip 246913808,.tip 246913808,.tip 246913808,.tip 238191632],.tip 246909456,.tip 246911760,.tip 238189328],.fork [.tip 116476944,.tip 246913552,.fork [.tip 103236112,.tip 116599056,.tip 246909200,.tip 99715616,.tip 238242336,.tip 220758544],.tip 246913552,.fork [.tip 103111184,.tip 212163088,.tip 116480528,.tip 116480528,.tip 116480528,.tip 105945616],.fork [.tip 238101008,.tip 116599056,.tip 246913552,.tip 246913552,.tip 246385696,.tip 238191120],.tip 246385696,.tip 238184976],.tip 250708496]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p1_3 : Checked 5 [[1], [3]] [[10], [12]] [0, 2, 4, 5, 6, 7, 8, 9, 11, 13] := ⟨cp1_3, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp1_4 := Cert.fork [.tip 229993488,.tip 116751392,.fork [.tip 116100112,.tip 116890400,.fork [.tip 103115280,.tip 116599568,.tip 116615952,.tip 116615952,.tip 116615952,.tip 103713296],.tip 246778416,.fork [.tip 78596624,.tip 241527312,.tip 229583376,.tip 242051600,.tip 242051600,.tip 97732880],.tip 246770192,.tip 116890400,.tip 116495120],.fork [.tip 116100112,.tip 246897424,.fork [.tip 116496912,.tip 216754704,.tip 116607760,.tip 116607760,.tip 241920528,.tip 107645200],.fork [.tip 116492560,.tip 116603664,.tip 116599568,.tip 246909712,.tip 246913808,.tip 238192912],.fork [.tip 116492560,.tip 116603664,.tip 116599568,.tip 246909712,.tip 246913808,.tip 238192912],.fork [.tip 116492560,.tip 241658384,.tip 116484624,.tip 116484624,.tip 116615696,.tip 105990416],.fork [.tip 82672144,.tip 242170384,.tip 116619792,.tip 116619792,.tip 242178320,.tip 174942480],.tip 116495120],.fork [.tip 116100112,.tip 115956496,.fork [.tip 116496912,.tip 241654544,.tip 116611344,.tip 246913552,.tip 116611856,.tip 107645200],.fork [.tip 116492560,.tip 241658384,.tip 246913296,.tip 246782496,.tip 246913808,.tip 116495376],.fork [.tip 238107152,.tip 116603664,.tip 246913296,.tip 246913840,.tip 246913808,.tip 238197264],.fork [.tip 116492560,.tip 241658384,.tip 116599312,.tip 246909456,.tip 116615696,.tip 105990416],.tip 246909984,.tip 116495120],.fork [.tip 116100112,.tip 246893072,.fork [.tip 116496912,.tip 241650192,.tip 116611344,.tip 246913552,.tip 116607504,.tip 107645200],.fork [.tip 116492560,.tip 116599312,.tip 246913296,.tip 246782496,.tip 116496928,.tip 116495376],.fork [.tip 238107152,.tip 246913296,.tip 246913296,.tip 246512704,.tip 246909984,.tip 238197264],.fork [.tip 116492560,.tip 116599312,.tip 116599312,.tip 246909456,.tip 246909456,.tip 105990416],.fork [.tip 238107408,.tip 246913296,.tip 246913296,.tip 116493088,.tip 246912016,.tip 106129680],.tip 116495120],.fork [.tip 116100112,.tip 246893072,.fork [.tip 238246672,.tip 241650192,.tip 246913552,.tip 246913552,.tip 116607504,.tip 223570192],.fork [.tip 116492560,.tip 116603664,.tip 246913296,.tip 246783024,.tip 78486592,.tip 238192912],.fork [.tip 116492560,.tip 116603664,.tip 246913296,.tip 246783024,.tip 78486592,.tip 238192912],.fork [.tip 238107408,.tip 246913296,.tip 116759616,.tip 246783040,.tip 246909984,.tip 106129680],.fork [.tip 238107152,.tip 241531408,.tip 237992464,.tip 237992464,.tip 237984016,.tip 105998608],.tip 116495120],.fork [.tip 225549072,.fork [.tip 78213648,.tip 99054096,.tip 233124368,.tip 99562000,.tip 86993168,.tip 106129680],.fork [.tip 238103056,.tip 241660432,.tip 246913808,.tip 246913808,.tip 246913808,.tip 105995024],.fork [.tip 103238160,.tip 241660432,.tip 116603664,.tip 246913808,.tip 246913808,.tip 220948752],.fork [.tip 238107152,.tip 241660432,.tip 116603664,.tip 246913808,.tip 246913808,.tip 174811408],.fork [.tip 238107152,.tip 116603664,.tip 246913808,.tip 246913808,.tip 246913808,.tip 106134032],.fork [.tip 238107152,.tip 99056144,.tip 233126416,.tip 99564048,.tip 237992464,.tip 170879248],.tip 238189328],.tip 246385696,.fork [.tip 221346576,.tip 238244368,.tip 116497168,.tip 116497168,.tip 116497168,.tip 116497168,.tip 238181136,.tip 246778640]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p1_4 : Checked 5 [[1], [4]] [[9], [12]] [0, 2, 3, 5, 6, 7, 8, 10, 11, 13] := ⟨cp1_4, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp1_5 := Cert.fork [.tip 116878368,.fork [.tip 237595664,.tip 246901776,.tip 246901776,.tip 246901776,.tip 246901776,.tip 246901776,.tip 246901776,.tip 233927440],.fork [.tip 250317840,.tip 246901776,.tip 246782480,.tip 246782480,.tip 246778384,.tip 246778384,.tip 246901776,.tip 95644192],.fork [.tip 250317840,.tip 225282576,.tip 246893584,.fork [.tip 115837968,.tip 246901776,.tip 112405264,.tip 246778640,.tip 246901776,.tip 116491280],.fork [.tip 115837968,.tip 246901776,.tip 112405264,.tip 246778640,.tip 246901776,.tip 116491280],.fork [.tip 217155856,.tip 246901776,.tip 246778640,.tip 246778640,.tip 246901776,.tip 246909968],.tip 246901776,.tip 246782768],.fork [.tip 250317840,.tip 115972880,.tip 246893584,.fork [.tip 115837968,.tip 112421392,.tip 246782480,.tip 246782480,.tip 246782736,.tip 116491280],.fork [.tip 115837968,.tip 115710736,.tip 246782224,.tip 246782752,.tip 246782736,.tip 116491280],.tip 246782752,.tip 246782736,.tip 91597872],.fork [.tip 250317840,.tip 115968528,.tip 246893584,.fork [.tip 115837968,.tip 246778384,.tip 246782480,.tip 246782480,.tip 246913568,.tip 116491280],.fork [.tip 115837968,.tip 246885392,.tip 246782224,.tip 112358064,.tip 245729856,.tip 116491280],.fork [.tip 217155856,.tip 115706128,.tip 246782224,.tip 246782752,.tip 116496928,.tip 116492560],.fork [.tip 217160464,.tip 107309328,.tip 112405264,.tip 246778640,.tip 246778640,.tip 238250768],.tip 91597872],.fork [.tip 250317840,.tip 115968528,.tip 246893584,.fork [.tip 115837968,.tip 246885392,.tip 246782224,.fork [.tip 74148368,.tip 107172624,.tip 223674896,.tip 229279760],.fork [.tip 102988048,.tip 99313936,.tip 225260304,.tip 228917776],.tip 116491280],.fork [.tip 115837968,.tip 246885392,.tip 246782224,.fork [.tip 74343184,.tip 112394768,.tip 112374544,.tip 231801616],.tip 106058656,.tip 116491280],.fork [.tip 238107408,.tip 246885392,.fork [.tip 238099216,.tip 206086672,.tip 102924816,.tip 179529744],.fork [.tip 102988048,.tip 203727888,.tip 77620240,.tip 179534096],.tip 237865504,.tip 116497168],.fork [.tip 217160208,.tip 107313680,.tip 94852112,.tip 112294416,.tip 112294416,.tip 116493072],.tip 246262832],.fork [.tip 250317840,.tip 246893584,.tip 246782480,.tip 246782480,.tip 246778384,.tip 246778384,.fork [.tip 217155856,.tip 246123552,.tip 246123552,.tip 91326752,.tip 246782224,.tip 238101520],.tip 87387168],.fork [.tip 225528848,.tip 246258720,.tip 246258720,.tip 246258720,.tip 246258720,.tip 246258720,.tip 95001632,.tip 86883360],.tip 113869488]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p1_5 : Checked 5 [[1], [5]] [[8], [12]] [0, 2, 3, 4, 6, 7, 9, 10, 11, 13] := ⟨cp1_5, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp1_6 := Cert.fork [.tip 116878368,.fork [.tip 233917200,.tip 116746784,.tip 229349920,.tip 246381600,.tip 246381600,.tip 246381600,.tip 116751136,.tip 233990928],.fork [.tip 86993952,.tip 116874016,.tip 246909968,.tip 246783024,.tip 246909456,.tip 246909968,.fork [.tip 238121744,.tip 234042128,.tip 233935632,.tip 233935632,.tip 233935632,.tip 171010320],.tip 99453472],.fork [.tip 246893600,.tip 246897424,.tip 116100112,.tip 246782768,.fork [.tip 213359120,.tip 246905872,.tip 116495120,.tip 116495120,.tip 246905872,.tip 116562448],.tip 246909968,.tip 246783008,.tip 91601712],.fork [.tip 91589424,.tip 246897424,.tip 246897680,.tip 246782496,.fork [.tip 249936912,.tip 115841808,.tip 246909968,.tip 246909968,.tip 246913808,.tip 246912016],.fork [.tip 116492816,.tip 217279504,.tip 246913296,.tip 246909968,.tip 242059536,.tip 170994192],.tip 246783008,.tip 112288672],.fork [.tip 111914032,.tip 116742704,.tip 246897680,.fork [.tip 249936912,.tip 246913808,.tip 246909968,.tip 246909968,.tip 246913568,.tip 246912016],.fork [.tip 249936912,.tip 115841808,.tip 246909968,.tip 246909968,.tip 78735936,.tip 246912016],.fork [.tip 238250512,.tip 115837968,.tip 246913296,.tip 246909968,.tip 116492560,.tip 103246352],.fork [.tip 249936912,.tip 246909968,.tip 116603664,.tip 246913808,.tip 116496656,.tip 246848544],.tip 91581744],.fork [.tip 250194976,.tip 250190880,.tip 116100112,.fork [.tip 249936912,.tip 246889488,.tip 246909968,.tip 246909968,.tip 103782944,.tip 246912016],.fork [.tip 213359120,.tip 246889488,.tip 116495120,.tip 116495120,.tip 246512672,.tip 116562448],.tip 246909968,.tip 245996576,.tip 91581744],.fork [.tip 250198800,.tip 250186272,.tip 246909968,.tip 246783024,.tip 246909456,.tip 246909968,.fork [.tip 116492816,.tip 246913808,.tip 116497168,.tip 116497168,.tip 116497168,.tip 103111440],.tip 246840080],.fork [.tip 116476688,.tip 116743216,.tip 246389280,.fork [.tip 213355280,.tip 246778128,.tip 95656480,.tip 95656480,.tip 95501344,.tip 116558608],.fork [.tip 213355280,.tip 246782480,.tip 95656224,.tip 246258720,.tip 95501344,.tip 116558608],.tip 246242336,.tip 246504496,.tip 116550416],.tip 113869488]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p1_6 : Checked 5 [[1], [6]] [[7], [12]] [0, 2, 3, 4, 5, 8, 9, 10, 11, 13] := ⟨cp1_6, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp1_7 := Cert.fork [.tip 116878368,.fork [.tip 230132496,.tip 116746784,.tip 99441184,.tip 246376992,.tip 116751136,.tip 116751136,.tip 116751136,.tip 89099024],.fork [.tip 86993952,.tip 250309664,.tip 250452512,.tip 116878368,.tip 116878368,.tip 250448416,.tip 116878368,.tip 116751136],.fork [.tip 246893600,.tip 115952672,.tip 246782752,.fork [.tip 78740000,.tip 246905872,.tip 246909968,.tip 246909968,.tip 246905872,.tip 112290080],.fork [.tip 250059280,.tip 246905872,.tip 116495120,.tip 116495120,.tip 246905872,.tip 248748560],.tip 246782752,.tip 162615728,.tip 246528816],.fork [.tip 250178608,.tip 246893088,.fork [.tip 238103056,.tip 233933072,.tip 116103440,.tip 116100112,.tip 225414160,.tip 175213072],.fork [.tip 246888992,.tip 246905872,.tip 246909968,.tip 246909968,.tip 246905872,.tip 246848032],.fork [.tip 213223728,.tip 115833872,.tip 246909968,.tip 246909968,.tip 246905872,.tip 246842400],.fork [.tip 238103056,.tip 217025552,.tip 246913296,.tip 246909968,.tip 116362256,.tip 175213072],.fork [.tip 217025040,.tip 246901776,.tip 246905104,.tip 112292768,.tip 116234512,.tip 175082000],.tip 162366368],.fork [.tip 250194976,.tip 116742704,.fork [.tip 103246352,.tip 225544464,.tip 116103440,.tip 116100112,.tip 116100112,.tip 238250512],.fork [.tip 107701280,.tip 246913808,.tip 246909968,.tip 246909968,.tip 246782496,.tip 112417568],.fork [.tip 213228320,.tip 115841808,.tip 246909968,.tip 246909968,.tip 245721664,.tip 246782752],.fork [.tip 238107408,.tip 115837968,.tip 246913296,.tip 246909968,.tip 246909968,.tip 175217424],.fork [.tip 250055440,.tip 112286496,.tip 246889232,.tip 246778400,.tip 246782224,.tip 248744720],.tip 246508848],.fork [.tip 250194976,.tip 116742704,.fork [.tip 225544464,.tip 216763408,.tip 225548560,.tip 116100112,.tip 116100112,.tip 223579152],.fork [.tip 103762208,.tip 246889488,.tip 246909968,.tip 246909968,.tip 246512160,.tip 78809888],.fork [.tip 250059280,.tip 246889488,.tip 116495120,.tip 116495120,.tip 112349584,.tip 248748560],.fork [.tip 238103056,.tip 115837968,.tip 116496656,.tip 246909968,.tip 246909968,.tip 175213072],.tip 114135472,.tip 246254896],.fork [.tip 250198800,.tip 88709808,.fork [.tip 250055696,.tip 238252560,.tip 103758608,.tip 238123792,.tip 116497168,.tip 175217424],.fork [.tip 238103056,.tip 107825424,.tip 99052048,.tip 103770640,.tip 238250512,.tip 238250512],.fork [.tip 217155856,.tip 238254608,.tip 237976336,.tip 238123792,.tip 238254608,.tip 175217424],.tip 154299056,.tip 114183344,.tip 246840080],.fork [.tip 250199056,.tip 116754992,.tip 113856944,.fork [.tip 98935840,.tip 112409648,.tip 116755008,.tip 154227888,.tip 246783024,.tip 78621760],.fork [.tip 213158432,.tip 246782480,.tip 246241568,.tip 154285232,.tip 246229536,.tip 246319648],.tip 113914800,.tip 113873312,.tip 111836176],.tip 113869488]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p1_7 : Checked 5 [[1], [7]] [[6], [12]] [0, 2, 3, 4, 5, 8, 9, 10, 11, 13] := ⟨cp1_7, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp1_8 := Cert.fork [.tip 116878368,.fork [.tip 225287184,.tip 246238240,.tip 99453472,.tip 246377504,.tip 246377504,.tip 246377504,.tip 246377504,.tip 111836176],.tip 116878368,.fork [.tip 99195696,.tip 250309648,.tip 116747312,.fork [.tip 249922576,.tip 115702816,.tip 246627344,.tip 246770720,.tip 246769952,.tip 170871072],.fork [.tip 249922576,.tip 115702816,.tip 246627344,.tip 246770720,.tip 246782768,.tip 170736160],.fork [.tip 78486560,.tip 95582752,.tip 246770720,.tip 246770720,.tip 112040480,.tip 95652128],.tip 250448400,.tip 246528816],.fork [.tip 250194960,.tip 250190608,.fork [.tip 221325840,.tip 216636176,.tip 221485328,.tip 115973136,.tip 221473040,.tip 221325840],.fork [.tip 213222416,.tip 246782736,.tip 112417808,.tip 112417808,.tip 246782736,.tip 250313776],.fork [.tip 213222416,.tip 213084688,.tip 112409616,.tip 246782992,.tip 246782736,.tip 246758192],.fork [.tip 249932816,.tip 115710736,.tip 112433424,.tip 246782992,.tip 112421136,.tip 246778128],.fork [.tip 112433936,.tip 107440912,.tip 107948816,.tip 112421648,.tip 229456144,.tip 108227344],.tip 91589936],.fork [.tip 250194960,.tip 245996080,.fork [.tip 115968272,.tip 115821584,.tip 221485328,.tip 115973136,.tip 115968272,.tip 115968272],.fork [.tip 213222416,.tip 213081120,.tip 112417808,.tip 112417808,.tip 246782496,.tip 250321712],.fork [.tip 213222416,.tip 115706384,.tip 112409616,.tip 246782992,.fork [.tip 220410384,.tip 108079120,.tip 237438224,.tip 74404368],.tip 246758192],.fork [.tip 249932816,.tip 246885392,.tip 112433424,.tip 246782992,.tip 246778128,.tip 246778128],.fork [.tip 108092176,.tip 112405008,.tip 112285968,.tip 246778384,.tip 103364880,.tip 108092176],.tip 91589936],.fork [.tip 250194960,.tip 245996080,.fork [.tip 221473296,.tip 115821584,.tip 115973136,.tip 115973136,.tip 246893584,.tip 103246352],.fork [.tip 213222416,.tip 246885392,.tip 112409616,.tip 246782992,.fork [.tip 242030864,.tip 227713552,.tip 202670608,.tip 112270096],.tip 80837152],.fork [.tip 213222416,.tip 246885392,.tip 112409616,.tip 246782992,.fork [.tip 242030864,.tip 82732048,.tip 206349328,.tip 112270096],.tip 80837152],.fork [.tip 213228304,.tip 246885392,.tip 246782992,.tip 246782992,.tip 86416176,.tip 112278288],.fork [.tip 108091920,.tip 107305488,.tip 103502864,.tip 103365136,.tip 112286224,.tip 112429584],.tip 246508848],.fork [.tip 221616912,.tip 116739120,.tip 246630928,.tip 246630928,.tip 246497584,.tip 113871536,.tip 114183344,.tip 246840080],.fork [.tip 112040976,.tip 116739120,.tip 113871536,.tip 113873328,.tip 113873328,.tip 113873328,.tip 113873328,.tip 86932496],.tip 113790128]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p1_8 : Checked 5 [[1], [8]] [[5], [12]] [0, 2, 3, 4, 6, 7, 9, 10, 11, 13] := ⟨cp1_8, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp1_9 := Cert.fork [.tip 116878368,.tip 116747296,.fork [.tip 250194960,.tip 116874016,.fork [.tip 230000912,.tip 116878368,.tip 250452512,.tip 250452512,.tip 250450976,.tip 230000912],.fork [.tip 107563280,.tip 233151008,.tip 250554896,.tip 116878368,.tip 229808672,.tip 112278032],.fork [.tip 103500048,.tip 233151008,.tip 116878368,.tip 116878368,.tip 229808672,.tip 103111184],.fork [.tip 216902672,.tip 233146912,.tip 250448416,.tip 250448416,.tip 250448416,.tip 230000912],.fork [.tip 105724432,.tip 98990608,.tip 97466896,.tip 161954320,.tip 86931984,.tip 103107344],.tip 246780688],.fork [.tip 250194960,.tip 246893088,.fork [.tip 112412944,.tip 250043152,.tip 116759344,.tip 116759344,.tip 245993776,.tip 246782480],.fork [.tip 213223696,.tip 246782768,.tip 246782768,.tip 246782768,.tip 112038288,.tip 246778128],.fork [.tip 213223696,.tip 246889264,.fork [.tip 90772496,.tip 237310736,.tip 69625104,.tip 212554768],.tip 112439696,.tip 112038288,.tip 246778128],.fork [.tip 213223696,.tip 250046992,.tip 112353712,.tip 112439696,.tip 112038288,.tip 246778128],.fork [.tip 107821584,.tip 233142800,.tip 250444304,.tip 250444304,.tip 229595408,.tip 103246608],.tip 246780688],.fork [.tip 250194960,.tip 246893600,.fork [.tip 107563280,.tip 216754704,.tip 250292752,.tip 246782496,.tip 250309136,.tip 246782480],.fork [.tip 213223696,.tip 246782496,.tip 246782496,.tip 246782496,.tip 116350000,.tip 246778128],.fork [.tip 249932816,.tip 246885408,.tip 246782768,.tip 112439696,.tip 112426032,.tip 246778128],.fork [.tip 213223696,.tip 246885408,.tip 108405136,.tip 246776128,.tip 86415920,.tip 246778128],.fork [.tip 91056400,.tip 246102800,.tip 246118672,.tip 112290336,.tip 246117392,.tip 78342928],.tip 246780688],.fork [.tip 250194960,.tip 246107184,.fork [.tip 107563280,.tip 250038800,.tip 250292752,.tip 246776128,.tip 106142512,.tip 246782480],.fork [.tip 213223696,.tip 115825712,.tip 112341664,.tip 112439696,.tip 246897712,.tip 246778128],.fork [.tip 249932816,.tip 112409648,.fork [.tip 72266768,.tip 217228048,.tip 72131344,.tip 182875152],.tip 112439696,.tip 246783024,.tip 246778128],.fork [.tip 213223696,.tip 217011248,.tip 108405136,.tip 246776128,.tip 80968240,.tip 246778128],.fork [.tip 103508240,.tip 246769952,.tip 246774048,.tip 103358784,.tip 246774048,.tip 103111440],.tip 246780688],.fork [.tip 250194960,.tip 246107184,.fork [.tip 107563280,.tip 250038800,.tip 246782496,.tip 246782496,.tip 246782496,.tip 246782480],.fork [.tip 213223696,.tip 246782240,.fork [.tip 86013200,.tip 237311248,.tip 217123088,.tip 216613648],.fork [.tip 44630800,.tip 208876304,.tip 108075280,.tip 74007312],.tip 112341648,.tip 246778128],.fork [.tip 213223696,.tip 246782240,.tip 112341664,.tip 112341664,.tip 112341648,.tip 246778128],.fork [.tip 213223696,.tip 112407328,.tip 113666752,.tip 113666752,.tip 246782496,.tip 246778128],.fork [.tip 103365136,.tip 246102544,.tip 112281888,.tip 112285984,.tip 246110480,.tip 112273936],.tip 246780688],.fork [.tip 221616912,.tip 116739120,.fork [.tip 103631120,.tip 212822544,.tip 246376976,.tip 246376976,.tip 246376976,.tip 78604816],.tip 246778416,.fork [.tip 95111440,.tip 212824592,.tip 246364944,.tip 246770224,.tip 245799456,.tip 95116048],.fork [.tip 213224208,.tip 212824592,.tip 246782256,.tip 246770240,.tip 112368688,.tip 103119632],.fork [.tip 94976528,.tip 90667536,.tip 91175440,.tip 229063184,.tip 95123984,.tip 112278288],.tip 112360208],.fork [.tip 112034576,.fork [.tip 108226832,.tip 99174688,.tip 246368800,.tip 250427664,.tip 246368800,.tip 246782992],.tip 155552432,.tip 113913008,.tip 113913008,.tip 113913008,.tip 113913008,.tip 95582736],.tip 246262800]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p1_9 : Checked 5 [[1], [9]] [[4], [12]] [0, 2, 3, 5, 6, 7, 8, 10, 11, 13] := ⟨cp1_9, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp1_10 := Cert.fork [.tip 229745168,.fork [.tip 116484624,.tip 250563344,.tip 250440208,.tip 250444304,.tip 246381600,.tip 246381600,.tip 99458080,.tip 229751824],.fork [.tip 221358608,.tip 246783008,.tip 246783008,.tip 246783008,.tip 246783008,.tip 246783008,.fork [.tip 236087568,.tip 229585680,.tip 229538064,.tip 229538064,.tip 250442512,.tip 175207184],.tip 245992720],.fork [.tip 221358608,.fork [.tip 233867792,.tip 250292752,.tip 246895392,.tip 250169616,.tip 250161680,.tip 175082000],.fork [.tip 115902992,.tip 246892832,.tip 246895392,.tip 116755248,.tip 250251792,.tip 114510352],.tip 246778416,.fork [.tip 111891216,.tip 246753824,.tip 246778416,.tip 246764576,.tip 246778416,.tip 170611472],.tip 113666752,.fork [.tip 91194384,.tip 245857344,.tip 245965104,.tip 103775296,.tip 94862400,.tip 114523152],.tip 245992720],.fork [.tip 250187024,.tip 112426016,.tip 246783008,.tip 112426016,.tip 107973152,.tip 246783008,.tip 112426016,.tip 245992720],.fork [.tip 221358608,.tip 145906352,.fork [.tip 104286736,.tip 112417824,.tip 250178064,.tip 250178064,.tip 250251792,.tip 114510352],.tip 112347824,.tip 112347824,.tip 113666752,.tip 113611440,.tip 245992720],.fork [.tip 221358608,.fork [.tip 112159248,.tip 250292752,.tip 91452192,.tip 250169616,.tip 250161680,.tip 170879504],.fork [.tip 99314192,.tip 246368784,.tip 246368784,.tip 246368784,.tip 99256848,.tip 99314192],.tip 246778416,.fork [.tip 99570448,.tip 246778416,.tip 246364688,.tip 246233616,.tip 246232080,.tip 99570448],.tip 113666752,.fork [.tip 86995728,.tip 246100752,.tip 246913824,.tip 246049040,.tip 245969680,.tip 170881808],.tip 245992720],.fork [.tip 221362960,.tip 116739120,.fork [.tip 111970832,.tip 212822544,.tip 246376976,.tip 246376976,.tip 94857744,.tip 97741328],.tip 246778416,.fork [.tip 104163856,.tip 249920272,.tip 95131936,.tip 246242336,.tip 246233872,.tip 97606416],.fork [.tip 104167952,.tip 249920272,.tip 246383392,.tip 246383392,.tip 246233872,.tip 97745424],.fork [.tip 236087568,.tip 245986064,.tip 86931728,.tip 86931728,.tip 245986064,.tip 114529040],.tip 87145232],.fork [.tip 116480784,.tip 116757040,.fork [.tip 115907344,.tip 246364944,.tip 246237472,.tip 246376720,.tip 246233872,.tip 174824208],.tip 246778416,.tip 113660864,.fork [.tip 103660304,.tip 246364944,.tip 246381072,.tip 246381072,.tip 246233872,.tip 114531088],.tip 113873840,.tip 87145488],.tip 246254864]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p1_10 : Checked 5 [[1], [10]] [[3], [12]] [0, 2, 4, 5, 6, 7, 8, 9, 11, 13] := ⟨cp1_10, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp1_11 := Cert.fork [.tip 116878368,.fork [.tip 230132240,.tip 116881952,.fork [.tip 110332432,.tip 107953168,.tip 107972880,.tip 246643728,.tip 246643728,.tip 175194640],.tip 250583568,.tip 113750976,.fork [.tip 110189584,.tip 107953168,.tip 107977232,.tip 107977232,.tip 246643728,.tip 114383888],.fork [.tip 110336528,.tip 229349648,.tip 229349648,.tip 107830288,.tip 229345552,.tip 170629648],.tip 230063120],.fork [.tip 104299536,.tip 250567696,.tip 246782512,.fork [.tip 227638288,.tip 229607696,.tip 229607952,.tip 229607952,.tip 107838480,.tip 231832592],.fork [.tip 116169744,.tip 107972880,.tip 246643728,.tip 246643728,.tip 246643728,.tip 116300816],.tip 250436624,.tip 246115120,.tip 116292624],.fork [.tip 246643728,.tip 250313744,.tip 113597888,.fork [.tip 216833040,.tip 229612048,.tip 233277968,.tip 107973136,.tip 229612048,.tip 106134544],.fork [.tip 216833040,.tip 107838480,.tip 107953168,.tip 246643728,.tip 229611792,.tip 106134544],.fork [.tip 216833040,.tip 233911056,.tip 246643728,.tip 246643728,.tip 107976976,.tip 106134544],.tip 246119440,.tip 91126800],.fork [.tip 104168464,.tip 246774560,.tip 113597888,.tip 113597888,.fork [.tip 112163856,.tip 107977232,.tip 107953168,.tip 246643728,.tip 246643728,.tip 170884112],.tip 246119440,.tip 246774560,.tip 114129936],.fork [.tip 246529040,.tip 113597888,.tip 145382848,.tip 246778672,.tip 113609632,.tip 113663424,.tip 113671616,.tip 87456784],.fork [.tip 104168464,.tip 145382848,.tip 116755248,.tip 113663424,.tip 113663424,.tip 113609632,.tip 147742144,.tip 112098320],.tip 113663424,.tip 113663424,.tip 246254864]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p1_11 : Checked 5 [[1], [11]] [[2], [12]] [0, 3, 4, 5, 6, 7, 8, 9, 10, 13] := ⟨cp1_11, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp1_13 := Cert.fork [.tip 108490000,.tip 108495376,.tip 238427425,.tip 238427425,.tip 246778656,.tip 246778656,.tip 238427425,.tip 238427425,.tip 246389520,.tip 246266640]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p1_13 : Checked 5 [[1], [13]] [[0], [12]] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := ⟨cp1_13, by decide +kernel⟩
theorem p1 : Pass 6 [[1]] [[12]] [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13] := by
  apply branch
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact passed p1_0
  · exact passed p1_2
  · exact passed p1_3
  · exact passed p1_4
  · exact passed p1_5
  · exact passed p1_6
  · exact passed p1_7
  · exact passed p1_8
  · exact passed p1_9
  · exact passed p1_10
  · exact passed p1_11
  · exact passed p1_13
set_option maxRecDepth 4096 in
def cp2_0 := Cert.fork [.tip 108247824,.tip 104308000,.tip 242588449,.fork [.tip 91322896,.tip 242567952,.tip 108243728,.tip 108243728,.tip 108243728,.tip 108243728,.tip 242575888,.tip 246182672],.fork [.tip 103520784,.tip 242567952,.tip 108243728,.tip 108243728,.tip 108243728,.tip 108243728,.tip 242575888,.tip 242512656],.fork [.tip 91441936,.tip 242567952,.tip 108243728,.tip 108243728,.tip 108243728,.tip 108243728,.tip 242575888,.tip 246182672],.fork [.tip 91441936,.tip 242572048,.tip 242592288,.tip 242592288,.tip 242592288,.fork [.tip 250044944,.tip 98917136,.tip 242580240,.tip 246233872,.tip 246240016,.tip 244539920],.tip 108247824,.tip 244151056],.fork [.tip 241793808,.tip 246110992,.tip 242703120,.tip 108247824,.tip 108247824,.tip 108247824,.tip 108243472,.tip 244153104],.fork [.tip 91439632,.tip 108241424,.tip 108241424,.tip 108241424,.tip 108241424,.tip 108241424,.fork [.tip 249905936,.tip 242559504,.tip 108243472,.tip 108243472,.tip 108243472,.tip 242516752],.tip 242512656],.tip 108241424]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_0 : Checked 5 [[2], [0]] [[13], [11]] [1, 3, 4, 5, 6, 7, 8, 9, 10, 12] := ⟨cp2_0, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_1 := Cert.fork [.tip 112442384,.fork [.tip 250706720,.tip 108501776,.tip 250837520,.tip 108501776,.tip 108501776,.tip 108501776,.tip 108501776,.tip 99382032],.fork [.tip 107576080,.tip 237730320,.tip 108501776,.tip 250833424,.tip 108501776,.tip 108501776,.tip 250837520,.tip 237796112],.fork [.tip 112413456,.tip 250698256,.tip 250698512,.tip 108501776,.tip 108501776,.tip 108501776,.tip 112442384,.tip 250700560],.fork [.tip 112413456,.tip 250698256,.tip 108497424,.tip 108497424,.tip 112442384,.tip 112442384,.tip 112442384,.tip 250700560],.fork [.tip 112413456,.tip 250698256,.tip 108497424,.tip 108497424,.tip 112442384,.tip 112442384,.tip 112442384,.tip 250637072],.fork [.tip 112413456,.tip 250698256,.tip 108497424,.tip 108497424,.tip 112442384,.tip 112442384,.tip 112442384,.tip 250637072],.fork [.tip 221612832,.tip 250698256,.tip 108497424,.tip 108497424,.tip 112442384,.tip 112442384,.tip 108501520,.tip 108495632],.fork [.tip 112413456,.tip 250698512,.tip 250829584,.tip 108501776,.tip 108501776,.tip 108501776,.tip 108501776,.tip 235764496],.tip 250628880]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_1 : Checked 5 [[2], [1]] [[12], [11]] [0, 3, 4, 5, 6, 7, 8, 9, 10, 13] := ⟨cp2_1, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_3 := Cert.fork [.tip 116882448,.fork [.tip 250453008,.tip 116881936,.tip 116881936,.fork [.tip 233921040,.tip 229718544,.tip 250452496,.tip 250452496,.tip 250452496,.tip 240212496],.fork [.tip 250579472,.tip 229714448,.tip 103365136,.tip 229726736,.tip 250448400,.tip 229872656],.tip 116877840,.tip 116877840,.tip 108161552],.fork [.tip 87264016,.tip 116759056,.fork [.tip 108079888,.tip 246622480,.tip 116757264,.tip 116754720,.tip 246581520,.tip 93403408],.fork [.tip 237333008,.tip 246622480,.tip 246503712,.tip 116754704,.tip 116757520,.tip 237848848],.fork [.tip 237333008,.tip 107293200,.tip 116754960,.tip 246499600,.tip 116754960,.tip 246647568],.tip 116754960,.tip 246503952,.tip 108096016],.fork [.tip 220830736,.tip 116759056,.fork [.tip 108079888,.tip 107297296,.tip 116757264,.tip 246630688,.tip 246633488,.tip 108094480],.fork [.tip 237333008,.tip 107297296,.tip 246620688,.tip 116752912,.tip 246585872,.tip 108096016],.fork [.tip 237333008,.tip 212163088,.tip 107299344,.tip 246497808,.tip 246503952,.tip 246647568],.tip 116754960,.tip 116754960,.tip 246647312],.fork [.tip 220830736,.tip 116759056,.fork [.tip 237335312,.tip 78598928,.tip 103756560,.tip 116755216,.tip 99259152,.tip 108081936],.fork [.tip 108079888,.tip 212171280,.tip 246511888,.tip 116755216,.tip 99255312,.tip 116759568],.tip 116754960,.tip 116754960,.tip 116754960,.tip 246647312],.fork [.tip 220830736,.tip 116759056,.fork [.tip 237466384,.tip 212169488,.tip 116758800,.tip 116757264,.tip 246510352,.tip 242037520],.fork [.tip 108083984,.tip 212171280,.tip 116758800,.tip 103429296,.tip 103760912,.tip 246651664],.tip 116754960,.tip 116754960,.tip 116754960,.tip 116759568],.fork [.tip 87268112,.tip 116759056,.fork [.tip 108083984,.tip 107297552,.tip 116759312,.tip 246641424,.tip 116759312,.tip 246645776],.fork [.tip 237329168,.tip 212302352,.tip 246627088,.tip 116759312,.tip 246643216,.tip 246647312],.fork [.tip 108083984,.tip 212302352,.tip 246627088,.tip 116759312,.tip 246643216,.tip 116759568],.tip 116754960,.fork [.tip 108079888,.tip 116754704,.tip 116754704,.tip 91719984,.tip 103778624,.tip 108094480],.tip 246651664],.fork [.tip 87268112,.tip 107576080,.tip 116759312,.tip 116759312,.tip 116759312,.tip 116759312,.tip 103774736,.tip 246647312],.fork [.tip 108100368,.tip 116874000,.tip 116874000,.tip 112349616,.tip 112349616,.tip 112349616,.tip 105542064,.tip 237853456],.tip 112345776]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_3 : Checked 5 [[2], [3]] [[10], [11]] [0, 1, 4, 5, 6, 7, 8, 9, 12, 13] := ⟨cp2_3, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_4_0 := Cert.tip 250456848
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_4_0 : Checked 4 [[2], [4], [0]] [[13], [9], [11]] [1, 3, 5, 6, 7, 8, 10, 12] := ⟨cp2_4_0, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_4_1 := Cert.fork [.tip 95128592,.tip 107977248,.tip 95648800,.tip 107973152,.tip 95648800,.tip 95648800,.tip 95648800,.tip 229608464]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_4_1 : Checked 4 [[2], [4], [1]] [[12], [9], [11]] [0, 3, 5, 6, 7, 8, 10, 13] := ⟨cp2_4_1, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_4_3 := Cert.fork [.tip 250317584,.tip 246897424,.fork [.tip 103115280,.tip 246782736,.tip 224821808,.tip 246778128,.tip 112421136,.tip 103635216],.fork [.tip 103115280,.tip 246782736,.tip 116758816,.tip 246778128,.tip 246782736,.tip 238119440],.fork [.tip 103115280,.tip 112421392,.tip 246778384,.tip 112281872,.tip 229188624,.tip 116493072],.fork [.tip 103115280,.tip 107829776,.tip 246778384,.tip 112281872,.tip 107829776,.tip 238119440],.tip 112288674,.tip 116746784]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_4_3 : Checked 4 [[2], [4], [3]] [[10], [9], [11]] [0, 1, 5, 6, 7, 8, 12, 13] := ⟨cp2_4_3, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_4_5 := Cert.fork [.tip 116874016,.tip 115956496,.fork [.tip 238103312,.tip 112294672,.tip 246778640,.tip 246778640,.tip 112294672,.tip 246909968],.fork [.tip 103119376,.tip 107313936,.tip 112294160,.tip 246778640,.tip 112294672,.tip 238242064],.fork [.tip 103119376,.tip 107313936,.tip 112294160,.tip 246778640,.tip 112294672,.tip 116496912],.fork [.tip 238103312,.tip 107313936,.tip 246778640,.tip 246778640,.tip 112294672,.tip 246909968],.tip 112227234,.tip 103576480]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_4_5 : Checked 4 [[2], [4], [5]] [[8], [9], [11]] [0, 1, 3, 6, 7, 10, 12, 13] := ⟨cp2_4_5, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_4_6 := Cert.fork [.tip 111774512,.tip 246893072,.fork [.tip 217155856,.tip 246778384,.tip 116755248,.tip 116755248,.tip 112281872,.tip 246909968],.fork [.tip 238107152,.tip 107440656,.tip 246782224,.tip 246780432,.tip 246782736,.tip 116496912],.fork [.tip 217155856,.tip 112409360,.tip 246782224,.tip 246780432,.tip 246782736,.tip 103232272],.fork [.tip 217155856,.tip 246782224,.fork [.tip 231637520,.tip 212099600,.tip 107291920,.tip 93749776],.fork [.tip 238252816,.tip 203650064,.tip 112239632,.tip 179086352],.tip 112272400,.tip 246909968],.fork [.tip 103119632,.tip 246889232,.tip 116476704,.tip 116476704,.tip 116476704,.tip 112294672],.tip 112225184]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_4_6 : Checked 4 [[2], [4], [6]] [[7], [9], [11]] [0, 1, 3, 5, 8, 10, 12, 13] := ⟨cp2_4_6, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_4_7 := Cert.fork [.tip 87247664,.tip 246893072,.fork [.tip 238107408,.tip 246778384,.fork [.tip 238253072,.tip 98902544,.tip 76956176,.tip 227955728],.fork [.tip 116497168,.tip 86073872,.tip 206602768,.tip 99394576],.tip 103359504,.tip 116497168],.fork [.tip 238107152,.tip 107313936,.tip 246782224,.fork [.tip 225350928,.tip 70219024,.tip 107788304,.tip 219584528],.tip 246778640,.tip 238246160],.fork [.tip 238105360,.tip 107313936,.tip 246782224,.fork [.tip 231895568,.tip 229332240,.tip 48382736,.tip 174223888],.tip 246778640,.tip 116492560],.fork [.tip 238107408,.tip 246782224,.fork [.tip 231638032,.tip 98902544,.tip 42762768,.tip 227968016],.fork [.tip 99512848,.tip 70165008,.tip 168968720,.tip 107783184],.tip 246778128,.tip 116497168],.fork [.tip 212937488,.tip 246885136,.tip 246774544,.tip 246774544,.tip 250694432,.tip 112364304],.tip 101608352]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_4_7 : Checked 4 [[2], [4], [7]] [[6], [9], [11]] [0, 1, 3, 5, 8, 10, 12, 13] := ⟨cp2_4_7, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_4_8 := Cert.fork [.tip 111778352,.tip 115952400,.fork [.tip 238107408,.tip 112282384,.fork [.tip 238253072,.tip 97035280,.tip 103375888,.tip 228791312],.fork [.tip 229057552,.tip 94675472,.tip 71991824,.tip 44508176],.tip 112282384,.tip 116497168],.fork [.tip 238107152,.tip 112405264,.tip 246782224,.fork [.tip 107959568,.tip 97666320,.tip 178410256,.tip 233476880],.tip 246778640,.tip 107559184],.fork [.tip 238107152,.tip 112405264,.tip 246782224,.fork [.tip 90874640,.tip 223499024,.tip 94519824,.tip 206324496],.tip 246778640,.tip 116496912],.fork [.tip 238107408,.tip 112405264,.fork [.tip 107901968,.tip 164144144,.tip 103703568,.tip 228791312],.fork [.tip 229057552,.tip 70033936,.tip 97157648,.tip 44508176],.tip 246778640,.tip 238254352],.tip 112329634,.tip 112227232]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_4_8 : Checked 4 [[2], [4], [8]] [[5], [9], [11]] [0, 1, 3, 6, 7, 10, 12, 13] := ⟨cp2_4_8, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_4_10 := Cert.fork [.tip 250194464,.tip 246893072,.fork [.tip 238103056,.tip 246782224,.tip 224825648,.tip 246778128,.tip 246778128,.tip 116492816],.fork [.tip 238103056,.tip 246782224,.tip 116734256,.tip 246778128,.tip 246776848,.tip 116492816],.fork [.tip 217155856,.tip 112405008,.tip 246778384,.tip 112281872,.tip 112281872,.tip 116492816],.fork [.tip 217155856,.tip 112409104,.tip 249987632,.tip 246778128,.tip 246782480,.tip 246909968],.fork [.tip 212941328,.tip 114244112,.tip 114244112,.tip 114252048,.tip 246839824,.tip 105724432],.tip 112227232]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_4_10 : Checked 4 [[2], [4], [10]] [[3], [9], [11]] [0, 1, 5, 6, 7, 8, 12, 13] := ⟨cp2_4_10, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_4_12 := Cert.fork [.tip 246123536,.tip 116742704,.tip 112347824,.tip 112347824,.fork [.tip 238103312,.tip 90667552,.tip 99703584,.tip 99703584,.tip 94865952,.tip 116493072],.fork [.tip 78398480,.tip 246888976,.tip 113867680,.tip 151606448,.tip 113861264,.tip 238123280],.tip 112350128,.tip 95788064]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_4_12 : Checked 4 [[2], [4], [12]] [[1], [9], [11]] [0, 3, 5, 6, 7, 8, 10, 13] := ⟨cp2_4_12, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_4_13 := Cert.tip 112345776
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_4_13 : Checked 4 [[2], [4], [13]] [[0], [9], [11]] [1, 3, 5, 6, 7, 8, 10, 12] := ⟨cp2_4_13, by decide +kernel⟩
theorem p2_4 : Pass 5 [[2], [4]] [[9], [11]] [0, 1, 3, 5, 6, 7, 8, 10, 12, 13] := by
  apply branch
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact passed p2_4_0
  · exact passed p2_4_1
  · exact passed p2_4_3
  · exact passed p2_4_5
  · exact passed p2_4_6
  · exact passed p2_4_7
  · exact passed p2_4_8
  · exact passed p2_4_10
  · exact passed p2_4_12
  · exact passed p2_4_13
set_option maxRecDepth 4096 in
def cp2_5_0 := Cert.tip 250456848
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_5_0 : Checked 4 [[2], [5], [0]] [[13], [8], [11]] [1, 3, 4, 6, 7, 9, 10, 12] := ⟨cp2_5_0, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_5_1 := Cert.fork [.tip 95128592,.fork [.tip 99715600,.tip 107977248,.tip 246903312,.tip 246903312,.tip 107977248,.tip 99715600],.tip 99441696,.tip 112163872,.tip 112163872,.tip 112163872,.fork [.tip 238103056,.tip 107822112,.tip 246903312,.tip 246903312,.tip 95648800,.tip 238103056],.tip 229608464]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_5_1 : Checked 4 [[2], [5], [1]] [[12], [8], [11]] [0, 3, 4, 6, 7, 9, 10, 13] := ⟨cp2_5_1, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_5_3 := Cert.fork [.tip 246897680,.tip 246897424,.fork [.tip 116484624,.tip 116754720,.tip 246715152,.tip 246756112,.tip 116757536,.tip 116484624],.fork [.tip 116484624,.tip 116345360,.tip 246759952,.tip 246759952,.tip 233392400,.tip 246909712],.fork [.tip 116484624,.tip 116218384,.tip 116755008,.fork [.tip 94458896,.tip 224703248,.tip 48530192,.tip 72549392],.tip 116218384,.tip 237847568],.fork [.tip 116484624,.tip 246901264,.tip 111706640,.tip 246759952,.tip 246901264,.tip 116484624],.fork [.tip 103633680,.tip 246903568,.tip 116290064,.tip 116290064,.tip 246903568,.tip 103631120],.tip 116746784]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_5_3 : Checked 4 [[2], [5], [3]] [[10], [8], [11]] [0, 1, 4, 6, 7, 9, 12, 13] := ⟨cp2_5_3, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_5_4 := Cert.fork [.tip 246897680,.tip 246897424,.fork [.tip 115837712,.tip 246901520,.tip 246768656,.tip 246769936,.tip 246901520,.tip 246913296],.fork [.tip 115837712,.tip 115829520,.tip 246774032,.fork [.tip 69940496,.tip 107833360,.tip 107836176,.tip 95105808],.tip 246901520,.tip 246913296],.fork [.tip 217152016,.tip 115829520,.tip 246774032,.fork [.tip 223556880,.tip 80901392,.tip 229460240,.tip 174527248],.tip 246901520,.tip 246913552],.fork [.tip 95114000,.tip 115829520,.tip 246774288,.tip 246774288,.tip 246901520,.tip 237721872],.fork [.tip 107837968,.tip 116226320,.tip 116226576,.tip 229594128,.tip 116222224,.tip 107960592],.tip 112288672]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_5_4 : Checked 4 [[2], [5], [4]] [[9], [8], [11]] [0, 1, 3, 6, 7, 10, 12, 13] := ⟨cp2_5_4, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_5_6 := Cert.fork [.tip 246897680,.tip 246893072,.fork [.tip 246889488,.tip 217271072,.tip 246512688,.tip 246512688,.tip 116607776,.tip 250161696],.fork [.tip 246889488,.tip 115829264,.tip 116759600,.tip 246649392,.tip 246909728,.tip 246909200],.fork [.tip 246889488,.tip 246889232,.tip 112438080,.fork [.tip 233206288,.tip 223393040,.tip 223384080,.tip 73863696],.tip 246909728,.tip 246909200],.fork [.tip 246889488,.tip 237845280,.tip 112290208,.fork [.tip 102986768,.tip 73827600,.tip 214983696,.tip 178283536],.tip 116488992,.tip 246907920],.fork [.tip 217160464,.tip 115829008,.tip 246901264,.tip 246901264,.tip 237599520,.tip 116497168],.tip 112225184]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_5_6 : Checked 4 [[2], [5], [6]] [[7], [8], [11]] [0, 1, 3, 4, 9, 10, 12, 13] := ⟨cp2_5_6, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_5_7 := Cert.fork [.tip 246897680,.tip 115952400,.fork [.tip 115841808,.tip 241793824,.tip 116759600,.tip 116759600,.tip 246769936,.tip 116614160],.fork [.tip 246889488,.tip 115702544,.tip 116759600,.tip 116759600,.tip 250702112,.tip 246909200],.fork [.tip 246889488,.tip 115702544,.fork [.tip 212234768,.tip 82354704,.tip 220348944,.tip 216994320],.fork [.tip 74347024,.tip 219587088,.tip 219300368,.tip 102961680],.tip 250702112,.tip 246909200],.fork [.tip 217278992,.tip 115696144,.fork [.tip 74334736,.tip 42902032,.tip 80626704,.tip 29917712],.fork [.tip 102986256,.tip 211055888,.tip 90477072,.tip 202150416],.tip 112009744,.tip 116615696],.fork [.tip 217156368,.tip 212673040,.tip 246774544,.tip 246774544,.tip 246768144,.tip 116493072],.tip 101608352]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_5_7 : Checked 4 [[2], [5], [7]] [[6], [8], [11]] [0, 1, 3, 4, 9, 10, 12, 13] := ⟨cp2_5_7, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_5_9 := Cert.fork [.tip 246897680,.tip 115952400,.fork [.tip 115841808,.tip 217275168,.fork [.tip 238099216,.tip 74261008,.tip 228631056,.tip 116495632],.fork [.tip 102983952,.tip 82215952,.tip 211190800,.tip 238201104],.tip 250829600,.tip 116619536],.fork [.tip 246889488,.tip 246885136,.fork [.tip 107443472,.tip 212665360,.tip 212772880,.tip 182936592],.fork [.tip 231945488,.tip 107046928,.tip 97948432,.tip 231944976],.tip 36327824,.tip 246754080],.fork [.tip 115841552,.tip 246885136,.fork [.tip 217011472,.tip 94528528,.tip 107309072,.tip 233464848],.fork [.tip 233518352,.tip 204280592,.tip 112288272,.tip 224813584],.tip 112235152,.tip 116611344],.fork [.tip 242176784,.tip 246885136,.fork [.tip 238098960,.tip 233333264,.tip 68444688,.tip 106396176],.fork [.tip 102978320,.tip 214860816,.tip 47088656,.tip 106396176],.tip 112237456,.tip 242178320],.fork [.tip 238123536,.tip 246127392,.tip 112024080,.tip 95114256,.tip 246772752,.tip 103766288],.tip 86883376]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_5_9 : Checked 4 [[2], [5], [9]] [[4], [8], [11]] [0, 1, 3, 6, 7, 10, 12, 13] := ⟨cp2_5_9, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_5_10 := Cert.fork [.tip 246897680,.tip 246897424,.fork [.tip 217144080,.tip 246889232,.tip 116167440,.tip 116208400,.tip 250780208,.tip 116480784],.fork [.tip 115841808,.tip 115825424,.tip 112288577,.tip 112294801,.tip 116091152,.tip 116614160],.fork [.tip 115841808,.tip 115833360,.fork [.tip 70218256,.tip 47100944,.tip 233350160,.tip 72025104],.fork [.tip 70218768,.tip 47096592,.tip 233350160,.tip 72549392],.tip 246905360,.tip 246913808],.fork [.tip 115841808,.tip 246889232,.tip 246899728,.tip 112351648,.tip 112231312,.tip 246913808],.fork [.tip 238119440,.tip 87014448,.tip 87014448,.tip 87014448,.tip 87014448,.tip 103631120],.tip 246913808]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_5_10 : Checked 4 [[2], [5], [10]] [[3], [8], [11]] [0, 1, 4, 6, 7, 9, 12, 13] := ⟨cp2_5_10, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_5_12 := Cert.fork [.tip 91327248,.tip 116743216,.fork [.tip 238103312,.tip 246774032,.tip 246772496,.tip 94802704,.tip 246127152,.tip 116496656],.fork [.tip 238103312,.tip 112146960,.tip 99824672,.tip 153786800,.tip 246774288,.tip 246909968],.fork [.tip 238103312,.tip 98908688,.tip 105458352,.tip 105469104,.tip 246774288,.tip 246909968],.fork [.tip 103119376,.tip 154227088,.tip 116752704,.tip 246772752,.tip 246772752,.tip 116496656],.fork [.tip 217156368,.tip 245996592,.tip 245996592,.tip 95127840,.tip 245996592,.tip 116492560],.tip 116493072]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_5_12 : Checked 4 [[2], [5], [12]] [[1], [8], [11]] [0, 3, 4, 6, 7, 9, 10, 13] := ⟨cp2_5_12, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_5_13 := Cert.fork [.tip 238121488,.tip 116611856,.tip 112345776,.tip 112345776,.tip 246909456,.tip 246909456,.tip 246913808,.tip 238121488]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_5_13 : Checked 4 [[2], [5], [13]] [[0], [8], [11]] [1, 3, 4, 6, 7, 9, 10, 12] := ⟨cp2_5_13, by decide +kernel⟩
theorem p2_5 : Pass 5 [[2], [5]] [[8], [11]] [0, 1, 3, 4, 6, 7, 9, 10, 12, 13] := by
  apply branch
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact passed p2_5_0
  · exact passed p2_5_1
  · exact passed p2_5_3
  · exact passed p2_5_4
  · exact passed p2_5_6
  · exact passed p2_5_7
  · exact passed p2_5_9
  · exact passed p2_5_10
  · exact passed p2_5_12
  · exact passed p2_5_13
set_option maxRecDepth 4096 in
def cp2_6_0 := Cert.fork [.tip 230120464,.tip 229993488,.tip 250456848,.tip 250456848,.tip 229992976,.tip 250456848,.tip 112036368,.tip 250461200]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_6_0 : Checked 4 [[2], [6], [0]] [[13], [7], [11]] [1, 3, 4, 5, 8, 9, 10, 12] := ⟨cp2_6_0, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_6_1 := Cert.fork [.tip 112024592,.tip 112163360,.tip 112159264,.tip 112159264,.fork [.tip 99715344,.tip 230107408,.tip 250457104,.tip 250457104,.tip 250457104,.tip 99718160],.fork [.tip 238105104,.tip 230109712,.tip 230003216,.tip 230000912,.tip 250457104,.tip 238195216],.fork [.tip 238103056,.tip 250457104,.tip 250457104,.tip 250457104,.tip 250457104,.tip 105982480],.tip 229997584]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_6_1 : Checked 4 [[2], [6], [1]] [[12], [7], [11]] [0, 3, 4, 5, 8, 9, 10, 13] := ⟨cp2_6_1, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_6_3 := Cert.fork [.tip 116738848,.tip 111917872,.fork [.tip 250702352,.tip 116222224,.tip 116759072,.tip 246769936,.tip 246901520,.tip 116750880],.fork [.tip 250702352,.tip 229591568,.tip 112142864,.tip 246770192,.tip 99166736,.tip 229147184],.fork [.tip 250702352,.tip 229452304,.tip 112142864,.tip 246770192,.tip 229452304,.tip 104315968],.fork [.tip 78468128,.tip 116222224,.tip 246774032,.tip 246769936,.tip 246901520,.tip 116746784],.fork [.tip 237851408,.tip 103756560,.tip 103708944,.tip 229733136,.tip 229733136,.tip 238110992],.tip 116746784]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_6_3 : Checked 4 [[2], [6], [3]] [[10], [7], [11]] [0, 1, 4, 5, 8, 9, 12, 13] := ⟨cp2_6_3, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_6_4 := Cert.fork [.tip 111766576,.tip 250309136,.fork [.tip 250055184,.tip 246901520,.tip 116759344,.tip 116869408,.tip 246901520,.tip 250685968],.fork [.tip 250059280,.tip 115829520,.tip 116751152,.tip 116751152,.tip 246901520,.tip 250829072],.fork [.tip 250057488,.tip 115829520,.fork [.tip 69809424,.tip 219452432,.tip 73438224,.tip 69669904],.fork [.tip 237835536,.tip 233921040,.tip 178997264,.tip 94967824],.tip 246901520,.tip 237450000],.fork [.tip 250059280,.tip 115829520,.fork [.tip 212292624,.tip 234046736,.tip 241506832,.tip 216577040],.fork [.tip 74085392,.tip 234050576,.tip 233904656,.tip 73970704],.tip 246901520,.tip 250690064],.fork [.tip 233921040,.tip 229583376,.tip 103635472,.tip 103635472,.tip 229730832,.tip 94976528],.tip 112034720]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_6_4 : Checked 4 [[2], [6], [4]] [[9], [7], [11]] [0, 1, 3, 5, 8, 10, 12, 13] := ⟨cp2_6_4, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_6_5 := Cert.fork [.tip 87128624,.tip 111917616,.fork [.tip 250055184,.tip 249920032,.tip 116874016,.tip 116874016,.tip 246901008,.tip 250685968],.fork [.tip 78617136,.tip 233400592,.tip 116881952,.tip 116881952,.tip 116345616,.tip 116877600],.fork [.tip 246909232,.tip 216885520,.tip 116881696,.fork [.tip 94548496,.tip 229446160,.tip 242135568,.tip 114649104],.tip 246901520,.tip 246758448],.fork [.tip 250055184,.tip 115829008,.tip 116745024,.fork [.tip 89166352,.tip 74093072,.tip 116619792,.tip 174101008],.tip 246901008,.tip 250685968],.fork [.tip 242035472,.tip 233138448,.tip 112421648,.tip 112421648,.tip 112421648,.tip 231827728],.tip 103576480]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_6_5 : Checked 4 [[2], [6], [5]] [[8], [7], [11]] [0, 1, 3, 4, 9, 10, 12, 13] := ⟨cp2_6_5, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_6_8 := Cert.fork [.tip 111778352,.tip 111917616,.fork [.tip 217144080,.tip 78330928,.tip 246495792,.tip 116759088,.tip 246751760,.tip 237329168],.fork [.tip 82287152,.tip 246884624,.tip 103365185,.fork [.tip 208739088,.tip 246908944,.tip 246912272,.tip 114784272],.tip 103380112,.tip 250825008],.fork [.tip 212830512,.tip 246884624,.tip 116753216,.fork [.tip 74347792,.tip 237187600,.tip 116568592,.tip 114784272],.tip 112293008,.tip 246758448],.fork [.tip 250059536,.tip 115679760,.tip 112276384,.fork [.tip 231768592,.tip 74072592,.tip 241865232,.tip 174096912],.tip 246751760,.tip 250690320],.fork [.tip 250055184,.tip 212410896,.tip 246778384,.tip 246778384,.tip 246778384,.tip 238110992],.tip 112227232]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_6_8 : Checked 4 [[2], [6], [8]] [[5], [7], [11]] [0, 1, 3, 4, 9, 10, 12, 13] := ⟨cp2_6_8, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_6_9 := Cert.fork [.tip 111778352,.tip 111917616,.fork [.tip 250055184,.tip 216613920,.tip 250169632,.tip 116759088,.tip 116741168,.tip 250685968],.fork [.tip 250059280,.tip 108350272,.fork [.tip 220280080,.tip 216597520,.tip 223675408,.tip 182782224],.fork [.tip 241767696,.tip 220275984,.tip 178591760,.tip 246851600],.tip 103320464,.tip 250829072],.fork [.tip 250057488,.tip 108358208,.fork [.tip 69809424,.tip 86197264,.tip 90768400,.tip 182782224],.fork [.tip 237139216,.tip 74130704,.tip 90773520,.tip 178852624],.tip 112233360,.tip 237450000],.fork [.tip 217143824,.tip 249906208,.fork [.tip 86463504,.tip 208880144,.tip 237191696,.tip 90747920],.fork [.tip 90862608,.tip 115579408,.tip 74126352,.tip 90747920],.tip 101806480,.tip 237328912],.fork [.tip 217135632,.tip 116735040,.tip 246782480,.tip 246782480,.tip 91569216,.tip 238107152],.tip 112227232]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_6_9 : Checked 4 [[2], [6], [9]] [[4], [7], [11]] [0, 1, 3, 5, 8, 10, 12, 13] := ⟨cp2_6_9, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_6_10 := Cert.fork [.tip 87245360,.fork [.tip 238115600,.tip 221461264,.tip 221477136,.tip 115972880,.tip 115972880,.tip 225532688],.fork [.tip 250059536,.tip 115686160,.tip 246905104,.tip 246901008,.tip 82479648,.tip 79120928],.fork [.tip 250059536,.tip 216619792,.tip 115694352,.tip 246766352,.tip 220551952,.tip 250698512],.fork [.tip 250059536,.tip 115686160,.tip 246889232,.tip 112284592,.tip 246758160,.tip 95534400],.fork [.tip 250059536,.tip 115686160,.tip 112356016,.tip 246901008,.tip 101863824,.tip 245742368],.fork [.tip 250055184,.tip 246887184,.tip 246839568,.tip 87013936,.tip 87007792,.tip 237581072],.tip 101610144]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_6_10 : Checked 4 [[2], [6], [10]] [[3], [7], [11]] [0, 1, 4, 5, 8, 9, 12, 13] := ⟨cp2_6_10, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_6_12 := Cert.fork [.tip 246766608,.fork [.tip 103111440,.tip 112409360,.tip 246782736,.tip 246782736,.tip 246782736,.tip 105982480],.fork [.tip 217160208,.tip 246896912,.tip 246782480,.tip 112412944,.tip 154221472,.tip 250714640],.fork [.tip 217155856,.tip 115820816,.tip 116755248,.tip 116755248,.tip 246782480,.tip 250713104],.fork [.tip 217155856,.tip 246884624,.tip 113871776,.tip 113871776,.tip 154235296,.tip 250713104],.fork [.tip 217155856,.tip 95107872,.tip 246505792,.tip 246778128,.tip 95766849,.tip 250713104],.fork [.tip 217131536,.tip 116735040,.tip 91439664,.tip 91439664,.tip 245972016,.tip 240200208],.tip 99978544]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_6_12 : Checked 4 [[2], [6], [12]] [[1], [7], [11]] [0, 3, 4, 5, 8, 9, 10, 13] := ⟨cp2_6_12, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_6_13 := Cert.fork [.tip 115964944,.tip 112040720,.fork [.tip 107559696,.tip 99822096,.tip 99719952,.tip 99719952,.tip 238115600,.tip 107559696],.tip 154495680,.tip 246770192,.tip 95001633,.tip 95509264,.tip 246774800]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_6_13 : Checked 4 [[2], [6], [13]] [[0], [7], [11]] [1, 3, 4, 5, 8, 9, 10, 12] := ⟨cp2_6_13, by decide +kernel⟩
theorem p2_6 : Pass 5 [[2], [6]] [[7], [11]] [0, 1, 3, 4, 5, 8, 9, 10, 12, 13] := by
  apply branch
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact passed p2_6_0
  · exact passed p2_6_1
  · exact passed p2_6_3
  · exact passed p2_6_4
  · exact passed p2_6_5
  · exact passed p2_6_8
  · exact passed p2_6_9
  · exact passed p2_6_10
  · exact passed p2_6_12
  · exact passed p2_6_13
set_option maxRecDepth 4096 in
def cp2_7_0 := Cert.fork [.tip 115964944,.tip 112036368,.tip 250456848,.tip 229992976,.tip 250456848,.tip 250456848,.tip 229993488,.tip 229997584]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_7_0 : Checked 4 [[2], [7], [0]] [[13], [6], [11]] [1, 3, 4, 5, 8, 9, 10, 12] := ⟨cp2_7_0, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_7_1 := Cert.fork [.tip 229997584,.tip 112163360,.tip 112159264,.tip 112159264,.fork [.tip 112040976,.tip 250583312,.tip 250453008,.tip 250453008,.tip 229869840,.tip 112036112],.fork [.tip 95654416,.tip 234041872,.tip 108081680,.tip 250453008,.tip 250453008,.tip 95498768],.fork [.tip 108079632,.tip 250453008,.tip 250453008,.tip 250453008,.tip 250453008,.tip 95496720],.tip 111770640]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_7_1 : Checked 4 [[2], [7], [1]] [[12], [6], [11]] [0, 3, 4, 5, 8, 9, 10, 13] := ⟨cp2_7_1, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_7_3 := Cert.fork [.tip 116738848,.tip 111917872,.fork [.tip 250696464,.tip 250579472,.tip 250693904,.tip 250696464,.tip 237327120,.tip 116751392],.fork [.tip 111508512,.tip 241773072,.tip 250817040,.tip 97604288,.tip 234048016,.tip 246389280],.fork [.tip 99701792,.tip 233908752,.tip 250817040,.tip 112102080,.tip 233908752,.tip 116751392],.fork [.tip 78613024,.tip 245836320,.tip 250816784,.tip 97164736,.tip 250579216,.tip 246385184],.fork [.tip 233919248,.tip 108213008,.tip 108165392,.tip 229872400,.tip 229872400,.tip 250448400],.tip 87145264]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_7_3 : Checked 4 [[2], [7], [3]] [[10], [6], [11]] [0, 1, 4, 5, 8, 9, 12, 13] := ⟨cp2_7_3, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_7_4 := Cert.fork [.fork [.tip 217025040,.tip 221747472,.tip 250199056,.tip 250199056,.tip 250199056,.tip 116361744],.tip 111917616,.fork [.tip 116468240,.tip 212564512,.fork [.tip 86291472,.tip 237832464,.tip 116361488,.tip 69809168],.tip 116869408,.tip 91178016,.tip 246373408],.fork [.tip 246913552,.tip 217025296,.tip 116751152,.tip 116751152,.tip 250579728,.tip 246896912],.fork [.tip 116470544,.tip 217025296,.fork [.tip 212669712,.tip 212813840,.tip 178477072,.tip 212670480],.fork [.tip 69637392,.tip 99157008,.tip 178471952,.tip 69638160],.tip 250579728,.tip 246887184],.fork [.tip 237328912,.tip 250051600,.fork [.tip 219575312,.tip 94585872,.tip 241648656,.tip 73880592],.fork [.tip 47211536,.tip 74093840,.tip 233904656,.tip 223372304],.tip 116876320,.tip 246766096],.fork [.tip 237599248,.tip 237710096,.tip 237599248,.tip 237599248,.tip 108088080,.tip 86342160],.fork [.tip 115833872,.tip 246913296,.tip 246782992,.tip 246782992,.tip 246782992,.tip 229869840]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_7_4 : Checked 4 [[2], [7], [4]] [[9], [6], [11]] [0, 1, 3, 5, 8, 10, 12, 13] := ⟨cp2_7_4, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_7_5 := Cert.fork [.tip 111770160,.tip 111917616,.fork [.tip 116468240,.tip 242033168,.tip 116874016,.tip 116874016,.tip 242033168,.tip 225412128],.fork [.tip 78601264,.tip 217283088,.tip 116881952,.tip 116881952,.tip 242174224,.tip 116877600],.fork [.tip 246909200,.tip 250059536,.tip 116881696,.tip 103365185,.tip 250833168,.tip 246758448],.fork [.tip 116468240,.tip 242033168,.tip 116745024,.fork [.tip 89276944,.tip 173425168,.tip 242031120,.tip 174211600],.tip 250831376,.tip 233915424],.fork [.tip 246913808,.tip 250837264,.tip 246651664,.tip 246651664,.tip 242033168,.tip 112421136],.tip 111965088]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_7_5 : Checked 4 [[2], [7], [5]] [[8], [6], [11]] [0, 1, 3, 4, 9, 10, 12, 13] := ⟨cp2_7_5, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_7_8 := Cert.fork [.tip 103574944,.tip 111917616,.fork [.tip 116472592,.tip 250038560,.tip 116734512,.tip 246235968,.tip 246062128,.tip 246897696],.fork [.tip 82271280,.tip 250055440,.fork [.tip 212822032,.tip 97162000,.tip 71996176,.tip 94598160],.fork [.tip 99420432,.tip 116487184,.tip 240456720,.tip 74266640],.tip 250702096,.tip 116874288],.fork [.tip 246909200,.tip 250055440,.fork [.tip 99423504,.tip 241529872,.tip 215290896,.tip 94598160],.tip 246228016,.tip 250702096,.tip 246758448],.fork [.tip 237329168,.tip 250054928,.fork [.tip 228803600,.tip 99046672,.tip 241506832,.tip 229049360],.fork [.tip 91034640,.tip 224810256,.tip 224825872,.tip 233478160],.tip 245711408,.tip 246766352],.fork [.tip 116476688,.tip 237710096,.tip 108088080,.tip 108088080,.tip 237594896,.tip 112282384],.tip 87125296]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_7_8 : Checked 4 [[2], [7], [8]] [[5], [6], [11]] [0, 1, 3, 4, 9, 10, 12, 13] := ⟨cp2_7_8, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_7_9 := Cert.fork [.tip 95448480,.tip 111917616,.fork [.tip 116472592,.tip 216613920,.tip 250169632,.fork [.tip 214991376,.tip 242029840,.tip 232948240,.tip 214991376],.tip 116741168,.tip 78601248],.fork [.tip 246913552,.tip 250055440,.fork [.tip 229184784,.tip 86316048,.tip 178861072,.tip 212038672],.fork [.tip 69637392,.tip 86131728,.tip 178979856,.tip 229192720],.tip 103320464,.tip 246896912],.fork [.tip 116470544,.tip 250055440,.fork [.tip 216864016,.tip 220365328,.tip 183140880,.tip 212038672],.fork [.tip 172925712,.tip 39084560,.tip 202400272,.tip 229020432],.tip 78883392,.tip 246887184],.fork [.tip 78346768,.tip 250055440,.fork [.tip 47088144,.tip 228803088,.tip 116619792,.tip 233472528],.fork [.tip 168591888,.tip 74097168,.tip 233509904,.tip 168591888],.tip 87276608,.tip 111901200],.fork [.tip 237599248,.tip 250694416,.tip 237599248,.tip 237599248,.tip 108088080,.tip 112286224],.tip 86871344]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_7_9 : Checked 4 [[2], [7], [9]] [[4], [6], [11]] [0, 1, 3, 5, 8, 10, 12, 13] := ⟨cp2_7_9, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_7_10 := Cert.fork [.tip 250194464,.fork [.tip 237583120,.tip 108215056,.tip 108230928,.tip 221485840,.tip 221485840,.tip 115956496],.fork [.tip 116618000,.tip 237728528,.tip 233124624,.tip 250698512,.tip 237329168,.tip 111899408],.fork [.tip 246913808,.tip 241777424,.tip 250821392,.fork [.tip 228664592,.tip 241920016,.tip 116615184,.tip 74266640],.tip 250829584,.tip 78993952],.fork [.tip 246913808,.tip 237329168,.tip 241523472,.tip 250698512,.tip 237329168,.tip 246766352],.fork [.tip 116480784,.tip 250059536,.tip 250833168,.fork [.tip 241992464,.tip 156410640,.tip 91165712,.tip 156271376],.tip 250690320,.tip 246766352],.fork [.tip 246909456,.tip 250819344,.tip 250771728,.tip 246651440,.tip 99975728,.tip 246764304],.tip 86871344]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_7_10 : Checked 4 [[2], [7], [10]] [[3], [6], [11]] [0, 1, 4, 5, 8, 9, 12, 13] := ⟨cp2_7_10, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_7_12 := Cert.fork [.tip 246774800,.fork [.tip 237329168,.tip 108215056,.tip 246651664,.tip 246651664,.tip 246651664,.tip 95496720],.fork [.tip 95656464,.tip 250829072,.tip 108218640,.tip 246651408,.tip 116754992,.tip 112040464],.fork [.tip 112040976,.tip 250821136,.tip 116755248,.tip 116755248,.tip 108218640,.tip 112036112],.fork [.tip 112040976,.tip 116730688,.tip 113871776,.tip 94977056,.tip 246647056,.tip 112036112],.fork [.tip 112040976,.tip 95107872,.tip 246647056,.tip 86481696,.tip 113865872,.tip 112036112],.fork [.tip 99691024,.tip 246496320,.tip 246104624,.tip 86458928,.tip 154235280,.tip 112011792],.tip 112024592]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_7_12 : Checked 4 [[2], [7], [12]] [[1], [6], [11]] [0, 3, 4, 5, 8, 9, 10, 13] := ⟨cp2_7_12, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_7_13 := Cert.fork [.tip 246897680,.tip 95509264,.tip 109661361,.tip 246770192,.tip 154495680,.tip 95509537,.tip 112040720,.tip 91589920]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_7_13 : Checked 4 [[2], [7], [13]] [[0], [6], [11]] [1, 3, 4, 5, 8, 9, 10, 12] := ⟨cp2_7_13, by decide +kernel⟩
theorem p2_7 : Pass 5 [[2], [7]] [[6], [11]] [0, 1, 3, 4, 5, 8, 9, 10, 12, 13] := by
  apply branch
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact passed p2_7_0
  · exact passed p2_7_1
  · exact passed p2_7_3
  · exact passed p2_7_4
  · exact passed p2_7_5
  · exact passed p2_7_8
  · exact passed p2_7_9
  · exact passed p2_7_10
  · exact passed p2_7_12
  · exact passed p2_7_13
set_option maxRecDepth 4096 in
def cp2_8_0 := Cert.fork [.tip 233417488,.tip 230115856,.tip 250456592,.tip 250456592,.tip 112077504,.tip 112077504,.tip 103396272,.tip 250456848]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_8_0 : Checked 4 [[2], [8], [0]] [[13], [5], [11]] [1, 3, 4, 6, 7, 9, 10, 12] := ⟨cp2_8_0, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_8_1 := Cert.fork [.tip 250456848,.fork [.tip 112011792,.tip 112163360,.tip 250442256,.tip 250442256,.tip 112163360,.tip 250456592],.tip 112159264,.tip 112159264,.fork [.tip 233155344,.tip 229587472,.tip 78328864,.tip 112159264,.tip 229456400,.tip 250456336],.fork [.tip 213219856,.tip 250444048,.tip 229454352,.tip 229544464,.tip 250431792,.tip 229980432],.fork [.tip 213215760,.tip 112159008,.tip 250442256,.tip 250442256,.tip 250431792,.tip 229976592],.tip 229985040]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_8_1 : Checked 4 [[2], [8], [1]] [[12], [5], [11]] [0, 3, 4, 6, 7, 9, 10, 13] := ⟨cp2_8_1, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_8_3 := Cert.fork [.tip 245988384,.fork [.tip 229460240,.tip 90781984,.tip 250311184,.tip 250311184,.tip 116742688,.tip 116222480],.fork [.tip 78601248,.tip 95140928,.tip 116880432,.tip 245928720,.tip 250518064,.tip 93543456],.fork [.tip 78470176,.tip 233392400,.tip 246377008,.tip 246377008,.tip 250563088,.tip 95132192],.fork [.tip 78617120,.tip 116734240,.fork [.tip 211887120,.tip 76845840,.tip 220509200,.tip 178354192],.fork [.tip 229446672,.tip 219624208,.tip 74130704,.tip 70162448],.tip 250423856,.tip 246389280],.fork [.tip 78613024,.tip 245836320,.tip 246641712,.tip 111917760,.tip 250442800,.tip 93555232],.fork [.tip 116222224,.tip 250427680,.tip 250434064,.tip 250434064,.tip 108346160,.tip 229190416],.tip 116751392]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_8_3 : Checked 4 [[2], [8], [3]] [[10], [5], [11]] [0, 1, 4, 6, 7, 9, 12, 13] := ⟨cp2_8_3, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_8_4 := Cert.fork [.tip 101560736,.tip 250309392,.fork [.tip 249932304,.tip 249911840,.fork [.tip 204430368,.tip 68445200,.tip 86270992,.tip 178337808],.fork [.tip 99326240,.tip 211190288,.tip 90604048,.tip 116874272],.tip 116742688,.tip 246765840],.fork [.tip 112441664,.tip 250047248,.fork [.tip 204422176,.tip 212669200,.tip 212772880,.tip 248984336],.fork [.tip 204444704,.tip 246901520,.tip 97846288,.tip 178463760],.tip 78887744,.tip 116746528],.fork [.tip 249936400,.tip 250047248,.fork [.tip 212555024,.tip 94528016,.tip 233138192,.tip 224551440],.fork [.tip 223556880,.tip 229544720,.tip 229442576,.tip 216163344],.tip 246119488,.tip 116746528],.fork [.tip 213340944,.tip 250047248,.fork [.tip 246108944,.tip 68576272,.tip 74081296,.tip 178477072],.fork [.tip 249658400,.tip 211190288,.tip 224821776,.tip 248846864],.tip 103107376,.tip 246896912],.fork [.tip 116226576,.tip 250555152,.tip 250444304,.tip 229594128,.tip 87271728,.tip 78600464],.tip 111964576]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_8_4 : Checked 4 [[2], [8], [4]] [[9], [5], [11]] [0, 1, 3, 6, 7, 10, 12, 13] := ⟨cp2_8_4, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_8_6 := Cert.fork [.tip 101559200,.tip 111917616,.fork [.tip 249932304,.tip 246227472,.tip 116746544,.fork [.tip 168591888,.tip 82220304,.tip 42762768,.tip 178479632],.tip 115964704,.tip 245718048],.fork [.tip 249932048,.tip 250047248,.fork [.tip 208103440,.tip 68326160,.tip 76976912,.tip 216994832],.fork [.tip 208613904,.tip 94810896,.tip 76960528,.tip 82252304],.tip 116742704,.tip 104311616],.fork [.tip 249932048,.tip 216885776,.fork [.tip 216863504,.tip 220234256,.tip 73966096,.tip 216881168],.tip 246490160,.tip 103529536,.tip 87534400],.fork [.tip 249930768,.tip 249915664,.fork [.tip 233112592,.tip 214733840,.tip 214742032,.tip 248846352],.fork [.tip 208475152,.tip 94843920,.tip 82216208,.tip 237175840],.tip 246491696,.tip 246782768],.fork [.tip 111897360,.tip 216883728,.tip 246115088,.tip 246115088,.tip 229450256,.tip 86469392],.tip 87141168]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_8_6 : Checked 4 [[2], [8], [6]] [[7], [5], [11]] [0, 1, 3, 4, 9, 10, 12, 13] := ⟨cp2_8_6, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_8_7 := Cert.fork [.tip 111889200,.tip 111917616,.fork [.tip 213345296,.tip 221068064,.fork [.tip 67932688,.tip 98853904,.tip 115651088,.tip 70218256],.fork [.tip 228618768,.tip 94839568,.tip 82096656,.tip 99553808],.tip 221068064,.tip 116693808],.fork [.tip 249932048,.tip 249920272,.fork [.tip 94966288,.tip 77632272,.tip 76960528,.tip 99553808],.fork [.tip 204435984,.tip 89305872,.tip 169235216,.tip 78320144],.tip 116750896,.tip 104168768],.fork [.tip 249932048,.tip 249920272,.fork [.tip 94532112,.tip 220238864,.tip 219567120,.tip 232936464],.tip 246490160,.tip 78732608,.tip 87391552],.fork [.tip 249936656,.tip 249920288,.fork [.tip 211849744,.tip 214734096,.tip 214741520,.tip 245592592],.fork [.tip 228738064,.tip 82223888,.tip 46695184,.tip 74387984],.tip 246491696,.tip 246766624],.fork [.tip 213207824,.tip 246098704,.tip 245988112,.tip 245988112,.tip 245983504,.tip 111749904],.tip 87141168]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_8_7 : Checked 4 [[2], [8], [7]] [[6], [5], [11]] [0, 1, 3, 4, 9, 10, 12, 13] := ⟨cp2_8_7, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_8_9 := Cert.fork [.tip 93172128,.tip 111917616,.fork [.tip 213220112,.tip 250038816,.tip 246630944,.tip 246630944,.tip 245986352,.tip 246905104],.fork [.tip 249932560,.tip 83188800,.fork [.tip 216880400,.tip 86315792,.tip 211896592,.tip 99054352],.fork [.tip 231945488,.tip 115436048,.tip 69895184,.tip 89334800],.tip 78888000,.tip 246754080],.fork [.tip 213219856,.tip 101798544,.fork [.tip 217011472,.tip 211973136,.tip 98898960,.tip 233468944],.fork [.tip 233518352,.tip 204371216,.tip 112002064,.tip 224814096],.tip 78883392,.tip 246896912],.fork [.tip 99570448,.tip 249912096,.fork [.tip 204428048,.tip 68576272,.tip 233464848,.tip 94599696],.tip 246367248,.tip 246491696,.tip 116349200],.tip 114183104,.tip 87125296]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_8_9 : Checked 4 [[2], [8], [9]] [[4], [5], [11]] [0, 1, 3, 6, 7, 10, 12, 13] := ⟨cp2_8_9, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_8_10 := Cert.fork [.tip 250199072,.fork [.tip 94976784,.tip 250173728,.tip 250172192,.tip 250172192,.tip 250161696,.tip 112024336],.fork [.tip 213220112,.tip 78363712,.tip 112360850,.tip 250385168,.tip 103189024,.tip 246774544],.fork [.tip 112157712,.tip 216754448,.fork [.tip 216859664,.tip 227841040,.tip 216753424,.tip 248847120],.fork [.tip 99423248,.tip 228893456,.tip 225256720,.tip 178484240],.tip 246494240,.tip 246774544],.fork [.tip 213220112,.tip 212564496,.tip 246112784,.tip 246112784,.tip 246118928,.tip 112024336],.fork [.tip 112024336,.tip 246627104,.tip 250421776,.tip 250380816,.tip 103529536,.tip 112024336],.fork [.tip 111765776,.tip 86875440,.tip 86875440,.tip 95660336,.tip 86875440,.tip 246772496],.tip 246004768]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_8_10 : Checked 4 [[2], [8], [10]] [[3], [5], [11]] [0, 1, 4, 6, 7, 9, 12, 13] := ⟨cp2_8_10, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_8_12 := Cert.fork [.tip 95636768,.fork [.tip 99171088,.tip 246493744,.tip 95638304,.tip 107557664,.tip 95500832,.tip 246774288],.tip 113856944,.fork [.tip 249932560,.tip 113846960,.tip 116759616,.tip 113857712,.tip 154282400,.tip 246769936],.fork [.tip 249932560,.tip 95503392,.tip 103494688,.tip 95496736,.tip 95496736,.tip 246769936],.fork [.tip 213219856,.tip 95509280,.tip 95509280,.tip 95509280,.tip 95504672,.tip 112015632],.fork [.tip 213215760,.tip 113871264,.tip 105200544,.tip 95504672,.tip 113873312,.tip 246770192],.tip 246770192]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_8_12 : Checked 4 [[2], [8], [12]] [[1], [5], [11]] [0, 3, 4, 6, 7, 9, 10, 13] := ⟨cp2_8_12, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_8_13 := Cert.fork [.tip 99201552,.tip 95902480,.tip 246262288,.tip 246262288,.tip 95661344,.tip 95661344,.tip 246266640,.tip 246264336]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_8_13 : Checked 4 [[2], [8], [13]] [[0], [5], [11]] [1, 3, 4, 6, 7, 9, 10, 12] := ⟨cp2_8_13, by decide +kernel⟩
theorem p2_8 : Pass 5 [[2], [8]] [[5], [11]] [0, 1, 3, 4, 6, 7, 9, 10, 12, 13] := by
  apply branch
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact passed p2_8_0
  · exact passed p2_8_1
  · exact passed p2_8_3
  · exact passed p2_8_4
  · exact passed p2_8_6
  · exact passed p2_8_7
  · exact passed p2_8_9
  · exact passed p2_8_10
  · exact passed p2_8_12
  · exact passed p2_8_13
set_option maxRecDepth 4096 in
def cp2_9_0 := Cert.fork [.tip 221612816,.tip 230115856,.tip 230115856,.tip 116222512,.fork [.tip 112405264,.tip 112142864,.tip 229997072,.tip 112154896,.tip 112011792,.tip 112274192],.tip 96889536,.tip 116743200,.tip 112282384]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_9_0 : Checked 4 [[2], [9], [0]] [[13], [4], [11]] [1, 3, 5, 6, 7, 8, 10, 12] := ⟨cp2_9_0, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_9_1 := Cert.fork [.tip 250457104,.tip 112163360,.tip 112159264,.tip 112159264,.fork [.tip 103780880,.tip 217133584,.tip 233910800,.tip 112159264,.tip 250581520,.tip 78615056],.fork [.tip 103776784,.tip 217270544,.tip 233918992,.tip 250579472,.tip 250583568,.tip 99820560],.tip 103429040,.tip 229223440]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_9_1 : Checked 4 [[2], [9], [1]] [[12], [4], [11]] [0, 3, 5, 6, 7, 8, 10, 13] := ⟨cp2_9_1, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_9_3 := Cert.fork [.tip 245988384,.tip 250309392,.fork [.tip 111508512,.tip 107833616,.tip 241599024,.tip 233841200,.tip 246639376,.tip 112277776],.fork [.tip 246778384,.tip 229460240,.tip 246499600,.tip 246376752,.tip 107833872,.tip 246778128],.fork [.tip 246778384,.tip 107832336,.tip 116889888,.tip 116885792,.tip 246639376,.tip 112273936],.fork [.tip 246778384,.tip 107837968,.tip 237450288,.tip 107971632,.tip 107837968,.tip 112273936],.tip 87276336,.tip 116746784]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_9_3 : Checked 4 [[2], [9], [3]] [[10], [4], [11]] [0, 1, 5, 6, 7, 8, 12, 13] := ⟨cp2_9_3, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_9_5 := Cert.fork [.tip 116874016,.tip 250309392,.fork [.tip 249932816,.tip 246639376,.fork [.tip 103093264,.tip 237830672,.tip 70033936,.tip 183579664],.fork [.tip 204519696,.tip 237929488,.tip 70034448,.tip 183711760],.tip 246639376,.tip 246778128],.fork [.tip 112412944,.tip 107440912,.fork [.tip 77767440,.tip 94704400,.tip 212772112,.tip 86401808],.fork [.tip 89301776,.tip 208496656,.tip 181449488,.tip 220881680],.tip 246639376,.tip 112278032],.fork [.tip 213228048,.tip 217025296,.fork [.tip 44373264,.tip 72111120,.tip 212816912,.tip 206328848],.fork [.tip 85366032,.tip 237979664,.tip 70156816,.tip 78332432],.tip 107973392,.tip 112278032],.fork [.tip 213228048,.tip 107440912,.fork [.tip 220365584,.tip 99107600,.tip 219431696,.tip 82477840],.fork [.tip 236411152,.tip 99255312,.tip 99132432,.tip 183187472],.tip 246639376,.tip 112278032],.tip 246115088,.tip 111965088]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_9_5 : Checked 4 [[2], [9], [5]] [[8], [4], [11]] [0, 1, 3, 6, 7, 10, 12, 13] := ⟨cp2_9_5, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_9_6 := Cert.fork [.tip 101559200,.tip 111917616,.fork [.tip 213223952,.tip 246499600,.fork [.tip 85103120,.tip 42762768,.tip 90587664,.tip 237670928],.fork [.tip 44770320,.tip 47358480,.tip 69804560,.tip 237708304],.tip 99261232,.tip 246778128],.fork [.tip 112412944,.tip 246627344,.fork [.tip 219498512,.tip 237544208,.tip 107391504,.tip 217274384],.fork [.tip 219579408,.tip 85226768,.tip 72696848,.tip 89326608],.tip 111711376,.tip 112278032],.fork [.tip 249932816,.tip 107448848,.fork [.tip 217098256,.tip 237716752,.tip 107305488,.tip 217143312],.fork [.tip 47342608,.tip 90748176,.tip 69944336,.tip 174220304],.tip 103262784,.tip 103232272],.fork [.tip 249932816,.tip 212411408,.fork [.tip 46961680,.tip 211059216,.tip 86188560,.tip 112374800],.fork [.tip 108049168,.tip 76972560,.tip 86057488,.tip 246781200],.tip 103111472,.tip 246778128],.fork [.tip 112286736,.tip 246103056,.tip 246762272,.tip 246762272,.tip 111765792,.tip 86416400],.tip 87141168]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_9_6 : Checked 4 [[2], [9], [6]] [[7], [4], [11]] [0, 1, 3, 5, 8, 10, 12, 13] := ⟨cp2_9_6, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_9_7 := Cert.fork [.tip 111889200,.tip 111917616,.fork [.tip 112421392,.tip 103359504,.fork [.tip 44602384,.tip 90481680,.tip 90468880,.tip 229266448],.fork [.tip 227885584,.tip 237577488,.tip 86409744,.tip 242041360],.tip 90872624,.tip 112278288],.fork [.tip 112412944,.tip 107453200,.fork [.tip 44634640,.tip 42893840,.tip 88769040,.tip 232936464],.fork [.tip 227968016,.tip 42902032,.tip 229147152,.tip 89326608],.fork [.tip 241739792,.tip 99816720,.tip 68452880,.tip 83056656],.tip 103242000],.fork [.tip 213226256,.tip 107453200,.fork [.tip 217098256,.tip 219578896,.tip 233472528,.tip 242160656],.fork [.tip 164275216,.tip 219587088,.tip 222855696,.tip 206455824],.tip 103262784,.tip 246778128],.fork [.tip 213228304,.tip 107301136,.fork [.tip 46961680,.tip 241476624,.tip 103356688,.tip 112423952],.fork [.tip 164135440,.tip 76980752,.tip 69636624,.tip 107774480],.tip 246491696,.tip 112278288],.fork [.tip 103382032,.tip 246103056,.tip 246127376,.tip 246127376,.tip 87271728,.tip 86342672],.tip 87141168]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_9_7 : Checked 4 [[2], [9], [7]] [[6], [4], [11]] [0, 1, 3, 5, 8, 10, 12, 13] := ⟨cp2_9_7, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_9_8 := Cert.fork [.tip 103574944,.tip 111917616,.fork [.tip 103770640,.tip 246508048,.tip 246508048,.tip 246508048,.tip 246508048,.tip 112278288],.fork [.tip 103762192,.tip 246622992,.tip 246511888,.fork [.tip 220898064,.tip 204280336,.tip 172536592,.tip 89285392],.tip 114445248,.tip 103242000],.fork [.tip 112294416,.tip 107314192,.tip 246511888,.tip 246506512,.tip 246512656,.tip 112278032],.fork [.tip 103774736,.tip 107309584,.tip 246512144,.tip 246512144,.tip 246508048,.tip 82794768],.tip 114183104,.tip 87125296]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_9_8 : Checked 4 [[2], [9], [8]] [[5], [4], [11]] [0, 1, 3, 6, 7, 10, 12, 13] := ⟨cp2_9_8, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_9_10 := Cert.fork [.tip 250194704,.fork [.tip 237725968,.tip 250312976,.tip 250312976,.tip 250312976,.tip 246635552,.tip 99703568],.fork [.tip 112294672,.tip 107440400,.tip 246638864,.tip 116883760,.tip 103258656,.tip 103119632],.fork [.tip 112294672,.tip 91038736,.tip 103508240,.tip 246504208,.tip 246504208,.tip 78469904],.fork [.tip 103635728,.tip 246627088,.tip 246638864,.tip 246651680,.tip 246496288,.tip 78469904],.fork [.tip 103635728,.tip 107444752,.tip 246638864,.tip 246651680,.tip 246643216,.tip 78469904],.tip 114187712,.tip 246774544]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_9_10 : Checked 4 [[2], [9], [10]] [[3], [4], [11]] [0, 1, 5, 6, 7, 8, 12, 13] := ⟨cp2_9_10, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_9_12 := Cert.fork [.tip 246262800,.tip 116742704,.fork [.tip 95788048,.tip 95631904,.tip 116755248,.tip 116755248,.tip 246512688,.tip 175318032],.tip 113912496,.fork [.tip 95788048,.tip 250054928,.tip 95509280,.tip 95509280,.tip 95496736,.tip 103193616],.fork [.tip 95788048,.tip 217270544,.tip 95509280,.tip 95509280,.tip 95496736,.tip 175318032],.tip 95509280,.tip 95005712]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_9_12 : Checked 4 [[2], [9], [12]] [[1], [4], [11]] [0, 3, 5, 6, 7, 8, 10, 13] := ⟨cp2_9_12, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_9_13 := Cert.tip 95661344
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_9_13 : Checked 4 [[2], [9], [13]] [[0], [4], [11]] [1, 3, 5, 6, 7, 8, 10, 12] := ⟨cp2_9_13, by decide +kernel⟩
theorem p2_9 : Pass 5 [[2], [9]] [[4], [11]] [0, 1, 3, 5, 6, 7, 8, 10, 12, 13] := by
  apply branch
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact passed p2_9_0
  · exact passed p2_9_1
  · exact passed p2_9_3
  · exact passed p2_9_5
  · exact passed p2_9_6
  · exact passed p2_9_7
  · exact passed p2_9_8
  · exact passed p2_9_10
  · exact passed p2_9_12
  · exact passed p2_9_13
set_option maxRecDepth 4096 in
def cp2_10 := Cert.fork [.fork [.tip 107710992,.tip 112079552,.tip 112079552,.tip 112079552,.tip 112079552,.tip 112077504,.fork [.tip 87000080,.tip 250452240,.tip 250448144,.tip 116736800,.tip 234203952,.tip 78216208],.tip 91388432],.fork [.tip 103778832,.tip 233540112,.tip 250583568,.tip 112163872,.tip 112163872,.tip 112163872,.tip 112163872,.tip 229735440],.fork [.tip 250186256,.tip 107710992,.fork [.tip 210848016,.tip 107448848,.tip 246502160,.tip 99441712,.tip 83003920,.tip 103110928],.fork [.tip 246621200,.tip 107448848,.tip 246499600,.tip 116738336,.tip 103254544,.tip 246491664],.fork [.tip 246622480,.tip 246627344,.tip 116742432,.tip 116738336,.tip 103257104,.tip 116746784],.fork [.tip 107256336,.tip 107448592,.tip 107977008,.tip 107822128,.tip 246496272,.tip 103242000],.tip 91388432,.tip 163932864],.fork [.tip 250186256,.tip 246635536,.fork [.tip 107252240,.tip 216762896,.tip 246502160,.tip 116874272,.tip 225610256,.tip 246491664],.fork [.tip 246621200,.tip 237716496,.tip 246622736,.tip 112077456,.tip 82926096,.tip 246491664],.fork [.tip 116742960,.tip 246627344,.tip 250819616,.tip 246497840,.tip 103257104,.tip 116890144],.fork [.tip 246621200,.tip 246627344,.tip 105202320,.tip 116885792,.tip 103257104,.tip 111639600],.tip 246504464,.tip 111960480],.fork [.tip 246897696,.tip 107710992,.fork [.tip 36254480,.tip 99701520,.tip 103494416,.tip 246897696,.tip 99701520,.tip 103109392],.fork [.tip 107252240,.tip 241779728,.tip 246622736,.tip 246766624,.tip 99830288,.tip 246491664],.fork [.tip 246621200,.tip 212829200,.tip 246913312,.tip 112102080,.tip 103119888,.tip 246782768],.fork [.tip 107251984,.tip 107314192,.tip 112024256,.tip 112022720,.tip 103119888,.tip 246524208],.tip 103518992,.tip 87141168],.fork [.tip 250186256,.tip 107710992,.fork [.tip 212415248,.tip 225530640,.tip 246503696,.tip 246502160,.tip 240210704,.tip 103109392],.fork [.tip 246622736,.tip 241779728,.tip 246622736,.fork [.tip 84825360,.tip 44774160,.tip 90592016,.tip 90223120],.tip 241863184,.tip 246491664],.fork [.tip 112409392,.tip 107447312,.tip 103520544,.tip 246504480,.tip 246496272,.tip 246766624],.fork [.tip 246622480,.tip 246627344,.tip 246504480,.tip 246504480,.tip 103257104,.tip 246766624],.tip 103518992,.tip 109928864],.fork [.tip 250190608,.tip 107710992,.fork [.tip 212634128,.tip 217278992,.tip 246639120,.tip 107827984,.tip 83061264,.tip 78604816],.fork [.tip 107308048,.tip 242172944,.tip 107438608,.tip 246637072,.tip 83065360,.tip 103119632],.fork [.tip 246622992,.tip 107453200,.tip 107438608,.tip 246637072,.tip 103258896,.tip 103119632],.fork [.tip 107308048,.tip 107453200,.tip 246647072,.tip 246637072,.tip 103258896,.tip 103119632],.tip 103518992,.tip 245996304],.fork [.tip 221342224,.tip 107715344,.fork [.tip 93546768,.tip 107453200,.tip 246126896,.tip 246641424,.tip 83008272,.tip 78608656],.fork [.tip 212638480,.tip 217144080,.tip 103508240,.tip 246504208,.tip 82926352,.tip 78469904],.fork [.tip 212822288,.tip 107453200,.tip 246638864,.tip 103521056,.tip 83008272,.tip 103119632],.fork [.tip 93551120,.tip 217278736,.tip 246651680,.tip 246637328,.tip 103258896,.tip 99571984],.tip 91453968,.tip 245992208],.fork [.tip 246504208,.tip 95640608,.fork [.tip 216570640,.tip 107690768,.tip 246635280,.tip 246635280,.tip 246635280,.tip 248732432],.fork [.tip 210983696,.tip 212556560,.tip 103504656,.tip 103504656,.tip 78338832,.tip 170613520],.fork [.tip 246627088,.tip 246627088,.tip 246508096,.tip 246496016,.tip 246496016,.tip 103455776],.fork [.tip 212376336,.tip 95656224,.tip 154237856,.tip 95501344,.tip 246496016,.tip 248601360],.tip 113928896,.tip 87194384],.tip 95661344]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_10 : Checked 5 [[2], [10]] [[3], [11]] [0, 1, 4, 5, 6, 7, 8, 9, 12, 13] := ⟨cp2_10, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_12 := Cert.fork [.tip 229923856,.fork [.tip 109935632,.tip 108493840,.tip 250583568,.tip 108493840,.tip 108493840,.tip 108493840,.tip 108493840,.tip 116227088],.fork [.tip 219118608,.tip 108493840,.tip 108493840,.tip 108493840,.tip 250436624,.tip 108493840,.tip 91200016,.tip 103513104],.fork [.tip 109935632,.tip 116739120,.tip 108493840,.tip 108493840,.tip 108493840,.tip 246119440,.tip 108354576,.tip 87391248],.fork [.tip 221543440,.tip 116739120,.tip 113590720,.tip 113590720,.tip 108354576,.tip 108354576,.tip 108354576,.tip 103398416],.fork [.tip 111967248,.tip 116739120,.tip 113590720,.tip 113590720,.tip 108354576,.tip 108354576,.tip 108354576,.tip 87391248],.fork [.tip 221543440,.tip 113590720,.tip 116750896,.tip 113590720,.tip 108354576,.tip 108354576,.tip 108354576,.tip 103398416],.fork [.tip 95714320,.tip 87129136,.tip 113590720,.tip 147407296,.tip 108354576,.tip 108354576,.tip 246127120,.tip 86883344],.fork [.tip 246260496,.fork [.tip 110184720,.tip 108362000,.tip 108485408,.tip 246233360,.tip 105339952,.tip 246262288],.fork [.tip 110316048,.tip 246372624,.tip 108362256,.tip 108362256,.tip 108362256,.tip 95898128],.fork [.tip 249930768,.tip 246359056,.tip 108357904,.tip 113597840,.tip 108345888,.tip 108358928],.fork [.tip 213158416,.tip 108362000,.tip 108362256,.tip 108362256,.tip 145902224,.tip 246262288],.tip 113660864,.fork [.tip 213206032,.tip 108358160,.tip 108358160,.tip 94976272,.tip 108358160,.tip 246262288],.tip 86881040],.tip 108379152]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_12 : Checked 5 [[2], [12]] [[1], [11]] [0, 3, 4, 5, 6, 7, 8, 9, 10, 13] := ⟨cp2_12, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp2_13 := Cert.fork [.tip 108490000,.fork [.tip 227508752,.tip 108372496,.tip 108372496,.tip 108372496,.tip 108372496,.tip 108372496,.tip 116751136,.tip 116364048],.fork [.tip 109931024,.tip 246893072,.tip 108378640,.tip 105228976,.fork [.tip 115641104,.tip 246774032,.tip 246774288,.tip 111507984,.tip 245738256,.tip 246772752],.tip 116886048,.tip 108350736,.tip 87388944],.fork [.tip 109931024,.tip 108374544,.tip 116882464,.tip 141659041,.tip 116886048,.tip 116877856,.tip 108350736,.tip 87388944],.fork [.tip 111962640,.tip 246770192,.tip 108374800,.tip 108374800,.tip 108374800,.tip 108374800,.tip 246000400,.tip 87388944],.fork [.tip 221538832,.tip 246770192,.tip 108374800,.tip 108374800,.tip 108374800,.tip 108374800,.tip 246000400,.tip 103396112],.fork [.tip 221538832,.tip 246266640,.tip 108358928,.tip 108358928,.tip 108358928,.tip 108358928,.tip 86883088,.tip 86881040],.fork [.tip 110062096,.tip 95898128,.tip 95902480,.tip 246266640,.tip 246266640,.tip 246266640,.tip 95009552,.tip 86883088],.fork [.tip 110074640,.tip 246266640,.tip 246266640,.tip 246266640,.tip 246266640,.tip 246266640,.tip 246266640,.tip 116554256],.tip 103787792]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p2_13 : Checked 5 [[2], [13]] [[0], [11]] [1, 3, 4, 5, 6, 7, 8, 9, 10, 12] := ⟨cp2_13, by decide +kernel⟩
theorem p2 : Pass 6 [[2]] [[11]] [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13] := by
  apply branch
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact passed p2_0
  · exact passed p2_1
  · exact passed p2_3
  · exact p2_4
  · exact p2_5
  · exact p2_6
  · exact p2_7
  · exact p2_8
  · exact p2_9
  · exact passed p2_10
  · exact passed p2_12
  · exact passed p2_13
set_option maxRecDepth 4096 in
def cp3_0 := Cert.fork [.tip 99859216,.tip 104168480,.fork [.tip 238008848,.tip 116632096,.tip 237853456,.tip 237853456,.tip 116488976,.tip 116488976,.tip 116488720,.tip 238002960],.fork [.tip 116636176,.tip 104303376,.tip 104303120,.tip 104303120,.tip 104303120,.fork [.tip 246364944,.tip 237451792,.tip 116484624,.tip 116484624,.tip 116483088,.tip 93550864],.tip 104303376,.tip 116630288],.fork [.tip 116636176,.tip 104303376,.tip 104303120,.tip 104303120,.fork [.tip 242690576,.tip 237336848,.tip 116472592,.tip 116615440,.tip 104303376,.tip 242518544],.fork [.tip 83081488,.tip 78586640,.tip 104307472,.tip 104307472,.tip 116482832,.tip 116630544],.tip 104303376,.tip 116630288],.fork [.tip 116636176,.tip 104303376,.tip 104303120,.tip 104303120,.fork [.tip 242690576,.tip 237336848,.tip 104302864,.tip 104302864,.tip 116483088,.tip 242518544],.fork [.tip 83081488,.tip 78586640,.tip 104303120,.tip 104303120,.tip 93354256,.tip 116630544],.tip 104303376,.tip 116630288],.fork [.tip 116636176,.tip 238533152,.tip 104303120,.tip 104303120,.tip 104303120,.fork [.tip 242688528,.tip 78592528,.tip 104303120,.tip 104303120,.tip 116483088,.tip 242522384],.tip 112176176,.tip 116630288],.fork [.tip 116636176,.tip 104308016,.tip 104303120,.tip 104303120,.tip 104303120,.tip 95769280,.tip 238529584,.tip 116630288],.fork [.tip 116632336,.tip 116480784,.tip 116480784,.tip 104307472,.tip 104307472,.tip 104307472,.tip 104307216,.tip 244153104],.tip 242502416]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_0 : Checked 5 [[3], [0]] [[13], [10]] [1, 2, 4, 5, 6, 7, 8, 9, 11, 12] := ⟨cp3_0, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_1 := Cert.fork [.tip 108231952,.tip 104168464,.fork [.tip 242579984,.tip 116480528,.fork [.tip 116632336,.tip 237844752,.tip 104303376,.tip 104303376,.tip 116483088,.tip 246191120],.fork [.tip 246370832,.tip 94843408,.tip 104303376,.tip 116486672,.tip 116486672,.tip 39014928],.fork [.tip 242577936,.tip 94843408,.tip 116486672,.tip 104303376,.tip 237802000,.tip 246190608],.fork [.tip 116632336,.tip 94841360,.tip 116486672,.tip 104303376,.tip 116484624,.tip 246191120],.tip 104301328,.tip 93219344],.fork [.tip 242699024,.tip 116480528,.fork [.tip 242575888,.tip 237451792,.tip 104307216,.tip 104307216,.tip 116605968,.tip 85152784],.fork [.tip 242579728,.tip 237451792,.tip 116470800,.tip 116615712,.tip 104307216,.tip 93493520],.fork [.tip 242579728,.tip 116472080,.tip 104302864,.tip 95042192,.tip 104301584,.tip 246192400],.fork [.tip 246360592,.tip 82139664,.tip 116468240,.tip 104303120,.tip 104301584,.tip 246188560],.tip 104301328,.tip 93219344],.fork [.tip 91470352,.tip 116480528,.tip 104303376,.tip 104303376,.tip 104303376,.tip 104303376,.tip 104301328,.tip 244214288],.fork [.tip 91470352,.tip 237722384,.fork [.tip 245988112,.tip 99048208,.tip 237984528,.tip 237984528,.tip 237978640,.tip 36657936],.fork [.tip 212826640,.tip 78592784,.tip 82793488,.tip 237992464,.tip 116483088,.tip 99571984],.fork [.tip 249920272,.tip 98917136,.tip 94860304,.tip 116488976,.tip 116484624,.tip 36665616],.fork [.tip 249920272,.tip 78592784,.tip 116488976,.tip 116488976,.tip 116483088,.tip 244415248],.tip 104307472,.tip 244214288],.fork [.tip 242703120,.tip 237722384,.tip 104307472,.tip 104307472,.tip 104307472,.tip 104307472,.tip 104301328,.tip 244279824],.fork [.tip 242703120,.tip 237722384,.tip 104307472,.tip 104307472,.tip 104307472,.tip 104307472,.fork [.tip 116635920,.tip 104306960,.tip 104306960,.tip 86930624,.tip 86930624,.tip 116630544],.tip 244218640],.fork [.tip 242696720,.tip 104301072,.tip 104301072,.tip 104301072,.tip 104301072,.tip 104221360,.tip 116474384,.tip 242512656],.tip 108241424]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_1 : Checked 5 [[3], [1]] [[12], [10]] [0, 2, 4, 5, 6, 7, 8, 9, 11, 13] := ⟨cp3_1, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_2 := Cert.fork [.tip 112426000,.tip 112294688,.fork [.tip 250825488,.tip 103528976,.fork [.tip 108362000,.tip 108497168,.tip 112442384,.tip 108499728,.tip 250644752,.tip 237802512],.fork [.tip 246364688,.tip 108497168,.tip 250774032,.tip 250765840,.tip 108497168,.tip 93493776],.fork [.tip 246364688,.tip 250685968,.tip 250774032,.tip 108495376,.tip 250693904,.tip 250700816],.fork [.tip 98916880,.tip 237328912,.tip 250698256,.tip 237715984,.tip 250644752,.tip 237799952],.tip 108292624,.tip 250702352],.fork [.tip 250825488,.tip 103528976,.fork [.tip 108473104,.tip 250690064,.tip 112442384,.tip 112442384,.tip 219232528,.tip 237802512],.fork [.tip 108473104,.tip 250690064,.tip 112442384,.tip 112442384,.tip 112442384,.tip 237802512],.fork [.tip 108473104,.tip 250685968,.tip 112442384,.tip 112442384,.tip 108497424,.tip 250700816],.tip 112437776,.tip 108292624,.tip 250702352],.fork [.tip 91724304,.tip 103528976,.fork [.tip 108473104,.tip 237460240,.tip 112442384,.tip 112442384,.tip 250829584,.tip 250704912],.fork [.tip 249918224,.tip 82793232,.tip 108501264,.tip 108499728,.tip 242176784,.tip 237933328],.fork [.tip 249915920,.tip 237464080,.tip 250698000,.tip 108497424,.tip 108501776,.tip 250702352],.tip 112437776,.tip 108292624,.tip 108497424],.fork [.tip 91724304,.tip 91708176,.fork [.tip 249920272,.tip 237460240,.tip 108501776,.tip 108501776,.tip 108501520,.tip 250706704],.fork [.tip 212824848,.tip 82793232,.tip 242168592,.tip 108501776,.tip 250827536,.tip 237990672],.fork [.tip 249920272,.tip 250690320,.tip 250837264,.tip 108501776,.tip 112442384,.tip 250706704],.tip 112437776,.tip 108489232,.tip 108497424],.fork [.tip 250829584,.tip 91708176,.tip 112442128,.tip 112442128,.tip 112442128,.tip 112442128,.tip 112437776,.tip 108501776],.fork [.tip 250829584,.tip 91708176,.tip 112442128,.tip 112442128,.tip 112442128,.tip 112442128,.tip 108296976,.tip 108501776],.fork [.tip 241793808,.tip 112294672,.tip 112294672,.tip 112294672,.tip 112294672,.tip 112290320,.tip 112294672,.tip 235764496],.fork [.tip 221213200,.tip 112431632,.tip 112431632,.tip 112431632,.tip 112431632,.tip 112431632,.tip 112433680,.tip 237988368]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_2 : Checked 5 [[3], [2]] [[11], [10]] [0, 1, 4, 5, 6, 7, 8, 9, 12, 13] := ⟨cp3_2, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_4_0 := Cert.fork [.tip 246503952,.tip 99584528,.tip 112286752,.tip 112286752,.tip 95788064,.tip 95788064,.tip 99588624,.tip 99593232]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_4_0 : Checked 4 [[3], [4], [0]] [[13], [9], [10]] [1, 2, 5, 6, 7, 8, 11, 12] := ⟨cp3_4_0, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_4_1 := Cert.fork [.tip 246377488,.tip 103512608,.tip 112040736,.tip 112040736,.tip 112040736,.tip 112040736,.tip 95642400,.tip 246377488]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_4_1 : Checked 4 [[3], [4], [1]] [[12], [9], [10]] [0, 2, 5, 6, 7, 8, 11, 13] := ⟨cp3_4_1, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_4_2 := Cert.fork [.tip 221215760,.tip 112020512,.fork [.tip 107975696,.tip 116754960,.tip 103191312,.tip 246493968,.tip 246499600,.tip 95648784],.fork [.tip 107977232,.tip 116754960,.fork [.tip 95509008,.tip 237066768,.tip 234051600,.tip 107973136],.tip 116754704,.tip 246498320,.tip 107977232],.fork [.tip 233921040,.tip 246503952,.tip 90726928,.tip 220488208,.tip 116759056,.tip 233916688],.fork [.tip 237720592,.tip 246503952,.tip 82477584,.tip 103498256,.tip 246499600,.tip 237582864],.tip 95449888,.tip 246381584]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_4_2 : Checked 4 [[3], [4], [2]] [[11], [9], [10]] [0, 1, 5, 6, 7, 8, 12, 13] := ⟨cp3_4_2, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_4_5 := Cert.fork [.tip 116874272,.tip 116874256,.fork [.tip 78214160,.tip 116759568,.tip 246649872,.tip 116759568,.tip 246651152,.tip 237594896],.fork [.tip 212310544,.tip 246647568,.tip 246651152,.tip 116759568,.tip 246647568,.tip 108222736],.fork [.tip 107297808,.tip 246647568,.tip 108208912,.tip 246645520,.tip 108099856,.tip 108083472],.fork [.tip 237982736,.tip 237720336,.tip 108221456,.tip 246651408,.tip 237721872,.tip 103627280],.fork [.tip 212304912,.tip 250817040,.tip 116886288,.tip 116886288,.tip 250698256,.tip 246647056],.tip 103576480]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_4_5 : Checked 4 [[3], [4], [5]] [[8], [9], [10]] [0, 1, 2, 6, 7, 11, 12, 13] := ⟨cp3_4_5, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_4_6 := Cert.fork [.tip 250174496,.tip 116874256,.fork [.tip 246491664,.tip 246651664,.tip 116759568,.tip 116759568,.tip 242033680,.tip 108087568],.fork [.tip 212310800,.tip 116759568,.tip 246651152,.tip 116759568,.tip 116759568,.tip 246651152],.fork [.tip 212310800,.tip 116759568,.tip 246651152,.tip 116759568,.tip 116759568,.tip 108083472],.fork [.tip 212304400,.tip 108227088,.tip 116759568,.tip 116759568,.tip 242043152,.tip 246489616],.fork [.tip 107297808,.tip 250821392,.fork [.tip 69498128,.tip 232864272,.tip 99432976,.tip 116886288],.fork [.tip 241238800,.tip 99550224,.tip 99525648,.tip 250701072],.tip 116890384,.tip 246647056],.tip 101544864]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_4_6 : Checked 4 [[3], [4], [6]] [[7], [9], [10]] [0, 1, 2, 5, 8, 11, 12, 13] := ⟨cp3_4_6, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_4_7 := Cert.fork [.tip 116874272,.tip 116874256,.fork [.tip 246491664,.tip 246651664,.tip 116759568,.tip 116759568,.tip 108226832,.tip 108087568],.fork [.tip 212306448,.tip 116759568,.tip 246651152,.tip 116759568,.tip 116759568,.tip 246651152],.fork [.tip 107297808,.tip 116759568,.tip 246651152,.tip 116759568,.tip 116759568,.tip 108083472],.fork [.tip 107297808,.tip 246651664,.tip 116759568,.tip 116759568,.tip 242033680,.tip 116754704],.fork [.tip 107297808,.tip 250821392,.fork [.tip 82081040,.tip 82269200,.tip 229069840,.tip 250820624],.fork [.tip 241238800,.tip 208437776,.tip 182485520,.tip 250656784],.tip 116890384,.tip 246647056],.tip 116743200]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_4_7 : Checked 4 [[3], [4], [7]] [[6], [9], [10]] [0, 1, 2, 5, 8, 11, 12, 13] := ⟨cp3_4_7, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_4_8 := Cert.fork [.tip 116874272,.tip 116874256,.fork [.tip 103109648,.tip 108100368,.tip 246649872,.tip 116759568,.tip 237992208,.tip 108087568],.fork [.tip 212310544,.tip 116759568,.tip 108212752,.tip 116759568,.tip 246651152,.tip 108222736],.fork [.tip 107297808,.tip 116759568,.tip 108208912,.tip 108151568,.tip 116759568,.tip 108083472],.fork [.tip 83055632,.tip 99570448,.tip 108221456,.tip 246651408,.tip 99571984,.tip 246495760],.fork [.tip 212304912,.tip 241523216,.fork [.tip 73708560,.tip 237720592,.tip 90743824,.tip 48698384],.fork [.tip 241239312,.tip 90911760,.tip 48661008,.tip 236263440],.tip 116886032,.tip 246647056],.tip 116743200]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_4_8 : Checked 4 [[3], [4], [8]] [[5], [9], [10]] [0, 1, 2, 6, 7, 11, 12, 13] := ⟨cp3_4_8, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_4_11 := Cert.fork [.tip 250321680,.tip 111778480,.fork [.tip 217281552,.tip 246504208,.tip 229020432,.tip 107819792,.tip 103508240,.tip 246651664],.fork [.tip 217283088,.tip 246504208,.tip 116759312,.tip 246638864,.tip 246504208,.tip 108231184],.fork [.tip 217283088,.tip 246643216,.tip 107954960,.tip 233382672,.tip 107955216,.tip 108226832],.fork [.tip 242177040,.tip 246643216,.tip 229069840,.tip 246643216,.tip 246638864,.tip 242039312],.tip 116742928,.tip 116890384]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_4_11 : Checked 4 [[3], [4], [11]] [[2], [9], [10]] [0, 1, 5, 6, 7, 8, 12, 13] := ⟨cp3_4_11, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_4_12 := Cert.fork [.tip 116870160,.tip 115888688,.tip 112349616,.tip 112349616,.tip 112349616,.tip 112349616,.tip 114053536,.tip 116757280]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_4_12 : Checked 4 [[3], [4], [12]] [[1], [9], [10]] [0, 2, 5, 6, 7, 8, 11, 13] := ⟨cp3_4_12, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_4_13 := Cert.fork [.tip 246503952,.tip 103432880,.tip 105401008,.tip 105401008,.tip 95771680,.tip 95771680,.tip 95010080,.tip 95005728]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_4_13 : Checked 4 [[3], [4], [13]] [[0], [9], [10]] [1, 2, 5, 6, 7, 8, 11, 12] := ⟨cp3_4_13, by decide +kernel⟩
theorem p3_4 : Pass 5 [[3], [4]] [[9], [10]] [0, 1, 2, 5, 6, 7, 8, 11, 12, 13] := by
  apply branch
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact passed p3_4_0
  · exact passed p3_4_1
  · exact passed p3_4_2
  · exact passed p3_4_5
  · exact passed p3_4_6
  · exact passed p3_4_7
  · exact passed p3_4_8
  · exact passed p3_4_11
  · exact passed p3_4_12
  · exact passed p3_4_13
set_option maxRecDepth 4096 in
def cp3_5_0 := Cert.fork [.tip 99191312,.tip 107985440,.tip 95787808,.tip 112421408,.tip 112421408,.tip 95787808,.tip 112426272,.tip 116747280]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_5_0 : Checked 4 [[3], [5], [0]] [[13], [8], [10]] [1, 2, 4, 6, 7, 9, 11, 12] := ⟨cp3_5_0, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_5_1 := Cert.fork [.tip 229461008,.tip 112024352,.fork [.tip 213092624,.tip 234048016,.tip 234050576,.tip 250583568,.tip 234048016,.tip 108218640],.fork [.tip 108079632,.tip 212163088,.tip 250579472,.tip 250579472,.tip 250583568,.tip 108079632],.fork [.tip 108079632,.tip 241510928,.tip 250579472,.tip 250579472,.tip 250579472,.tip 108079632],.fork [.tip 213092624,.tip 234039568,.tip 250582032,.tip 116882448,.tip 116882448,.tip 95652112],.tip 112157472,.tip 250440720]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_5_1 : Checked 4 [[3], [5], [1]] [[12], [8], [10]] [0, 2, 4, 6, 7, 9, 11, 13] := ⟨cp3_5_1, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_5_2 := Cert.fork [.tip 250309392,.fork [.tip 103516432,.tip 95001376,.tip 87255328,.tip 87255328,.tip 95001376,.tip 91392272],.fork [.tip 250444816,.tip 116869648,.tip 112419376,.tip 112419376,.tip 250173712,.tip 250444816],.fork [.tip 229607952,.tip 116742672,.fork [.tip 69940496,.tip 90747664,.tip 219616016,.tip 90658832],.fork [.tip 237066768,.tip 90747664,.tip 219452176,.tip 237700112],.tip 112039056,.tip 99697680],.fork [.tip 229607952,.tip 94734880,.fork [.tip 90657552,.tip 86287120,.tip 77005584,.tip 220402448],.fork [.tip 69948176,.tip 69772048,.tip 177505040,.tip 73437968],.tip 112036384,.tip 229607952],.fork [.tip 250444816,.tip 94734880,.tip 112036384,.tip 112036384,.tip 112034848,.tip 250444816],.fork [.tip 95652368,.tip 107772448,.tip 116740624,.tip 116740624,.tip 107772448,.tip 108169488],.tip 116878096]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_5_2 : Checked 4 [[3], [5], [2]] [[11], [8], [10]] [0, 1, 4, 6, 7, 9, 12, 13] := ⟨cp3_5_2, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_5_4 := Cert.fork [.tip 250174224,.fork [.tip 91306768,.tip 116874256,.tip 225539088,.tip 250317584,.tip 116874256,.tip 103521040],.fork [.tip 250706704,.tip 87128896,.fork [.tip 228635664,.tip 108083472,.tip 82097168,.tip 237990928],.fork [.tip 82084624,.tip 237450256,.tip 68584208,.tip 81822480],.tip 111774000,.tip 250706704],.fork [.tip 217283088,.tip 111512384,.tip 116889872,.fork [.tip 220672784,.tip 86418192,.tip 86287120,.tip 224858896],.tip 112288912,.tip 250837520],.fork [.tip 250059536,.tip 111512384,.tip 116889872,.fork [.tip 90907408,.tip 94590224,.tip 90747664,.tip 216163088],.tip 112288912,.tip 116746528],.fork [.tip 237992464,.tip 116742672,.fork [.tip 228807696,.tip 82519056,.tip 211190800,.tip 99570704],.fork [.tip 228803600,.tip 69948432,.tip 220247056,.tip 233505808],.tip 116742672,.tip 237992464],.fork [.tip 213097232,.tip 250821136,.tip 250704912,.tip 116886288,.tip 116890128,.tip 246651664],.tip 103576480]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_5_4 : Checked 4 [[3], [5], [4]] [[9], [8], [10]] [0, 1, 2, 6, 7, 11, 12, 13] := ⟨cp3_5_4, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_5_6 := Cert.fork [.tip 116869648,.tip 111774512,.fork [.tip 99048240,.tip 115964704,.fork [.tip 70202640,.tip 69509904,.tip 229049104,.tip 237709584],.tip 111778096,.tip 115960096,.tip 250692624],.fork [.tip 250059536,.tip 78734144,.tip 116889872,.tip 112294544,.tip 116873488,.tip 101796752],.fork [.tip 250059536,.tip 111512384,.tip 116889872,.fork [.tip 70215952,.tip 228635408,.tip 108204816,.tip 242034704],.fork [.tip 74355984,.tip 250545424,.tip 182911776,.tip 231801616],.tip 78228288],.fork [.tip 78740544,.tip 116877840,.fork [.tip 237188368,.tip 86402320,.tip 229193744,.tip 212140816],.fork [.tip 107186192,.tip 88912400,.tip 229286928,.tip 102925328],.tip 116877840,.tip 78232880],.fork [.tip 249928720,.tip 241515280,.tip 86999600,.tip 94863920,.tip 116890384,.tip 246647056],.tip 101544864]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_5_6 : Checked 4 [[3], [5], [6]] [[7], [8], [10]] [0, 1, 2, 4, 9, 11, 12, 13] := ⟨cp3_5_6, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_5_7 := Cert.fork [.tip 116869648,.fork [.tip 103516432,.tip 241515280,.tip 116874256,.tip 116874256,.tip 250321680,.tip 103516432],.fork [.tip 246364720,.tip 116751120,.fork [.tip 86193424,.tip 76833296,.tip 228876816,.tip 77791760],.tip 111778096,.tip 116751120,.tip 108362288],.fork [.tip 250055184,.tip 111510336,.tip 116889872,.tip 78395712,.tip 101729168,.tip 101796752],.fork [.tip 116861232,.tip 93463440,.tip 116889872,.tip 78600512,.tip 116863760,.tip 78228288],.fork [.tip 246192432,.tip 116751120,.fork [.tip 210674192,.tip 80519696,.tip 99426832,.tip 107296784],.fork [.tip 208737296,.tip 74343696,.tip 232195088,.tip 116753424],.tip 116751120,.tip 87534384],.fork [.tip 249928720,.tip 212163344,.tip 99636272,.tip 94863920,.tip 250698512,.tip 246647056],.tip 87391536]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_5_7 : Checked 4 [[3], [5], [7]] [[6], [8], [10]] [0, 1, 2, 4, 9, 11, 12, 13] := ⟨cp3_5_7, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_5_9 := Cert.fork [.tip 116869648,.fork [.tip 103516432,.tip 250321168,.tip 250319888,.tip 116874256,.tip 116874256,.tip 221338640],.fork [.tip 212679456,.tip 111496256,.fork [.tip 86004752,.tip 82203664,.tip 237446416,.tip 206066704],.fork [.tip 214467344,.tip 69632784,.tip 48649232,.tip 86278928],.tip 87066928,.tip 78600992],.fork [.tip 250059280,.fork [.tip 212030480,.tip 88650768,.tip 89461264,.tip 107549712],.tip 250819088,.tip 116888080,.fork [.tip 246614032,.tip 116737296,.tip 245957136,.tip 246581264],.tip 78490176],.fork [.tip 249915680,.fork [.tip 207950864,.tip 249869328,.tip 116864272,.tip 183047184],.tip 250819088,.tip 116888080,.tip 112231056,.tip 78490176],.fork [.tip 250059280,.tip 116742672,.fork [.tip 219436048,.tip 224810000,.tip 82519312,.tip 206066704],.fork [.tip 223233040,.tip 90862608,.tip 68572176,.tip 107635728],.tip 246110480,.tip 78215968],.fork [.tip 249928720,.tip 250698256,.tip 116888592,.tip 95634208,.tip 250698256,.tip 95634464],.tip 86883632]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_5_9 : Checked 4 [[3], [5], [9]] [[4], [8], [10]] [0, 1, 2, 6, 7, 11, 12, 13] := ⟨cp3_5_9, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_5_11 := Cert.fork [.tip 250174224,.tip 111772208,.fork [.tip 250059536,.tip 250174224,.fork [.tip 208739088,.tip 211190800,.tip 82215952,.tip 242030608],.tip 116877584,.tip 250174224,.tip 78494272],.fork [.tip 217144080,.tip 116881936,.tip 116742928,.tip 116742928,.tip 116742928,.tip 250698512],.fork [.tip 250059536,.tip 111515968,.fork [.tip 216683280,.tip 228893456,.tip 228893456,.tip 223023888],.fork [.tip 74404624,.tip 74228496,.tip 201884432,.tip 224432912],.tip 112362128,.tip 250831888],.fork [.tip 99959840,.fork [.tip 107161616,.tip 236106784,.tip 116864016,.tip 246589456],.fork [.tip 208733456,.tip 211190800,.tip 82215952,.tip 108075024],.fork [.tip 107186192,.tip 116758800,.tip 246487312,.tip 108075024],.tip 112219024,.tip 78466368],.fork [.tip 108092176,.tip 116742928,.tip 116742928,.tip 116742928,.tip 116742928,.tip 108083984],.tip 87012128]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_5_11 : Checked 4 [[3], [5], [11]] [[2], [8], [10]] [0, 1, 4, 6, 7, 9, 12, 13] := ⟨cp3_5_11, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_5_12 := Cert.fork [.tip 250170384,.tip 111825328,.fork [.tip 108083984,.tip 241652240,.tip 99316752,.tip 237984528,.tip 250829584,.tip 241777424],.fork [.tip 108083984,.tip 241515024,.tip 250706704,.tip 250706704,.tip 250837520,.tip 108083984],.fork [.tip 237464080,.tip 241510928,.tip 237988368,.tip 237988368,.tip 250833424,.tip 237464080],.fork [.tip 108083984,.tip 116885776,.tip 237990928,.tip 250706704,.tip 116890384,.tip 108083984],.tip 113799600,.tip 116757280]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_5_12 : Checked 4 [[3], [5], [12]] [[1], [8], [10]] [0, 2, 4, 6, 7, 9, 11, 13] := ⟨cp3_5_12, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_5_13 := Cert.fork [.tip 250186256,.tip 95926816,.tip 112280240,.tip 105401008,.tip 105401008,.tip 112345776,.tip 95010080,.tip 87399728]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_5_13 : Checked 4 [[3], [5], [13]] [[0], [8], [10]] [1, 2, 4, 6, 7, 9, 11, 12] := ⟨cp3_5_13, by decide +kernel⟩
theorem p3_5 : Pass 5 [[3], [5]] [[8], [10]] [0, 1, 2, 4, 6, 7, 9, 11, 12, 13] := by
  apply branch
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact passed p3_5_0
  · exact passed p3_5_1
  · exact passed p3_5_2
  · exact passed p3_5_4
  · exact passed p3_5_6
  · exact passed p3_5_7
  · exact passed p3_5_9
  · exact passed p3_5_11
  · exact passed p3_5_12
  · exact passed p3_5_13
set_option maxRecDepth 4096 in
def cp3_6_0 := Cert.fork [.tip 234207760,.tip 116374048,.fork [.tip 229997072,.tip 246913296,.tip 234203920,.tip 234203920,.tip 99694864,.tip 112150800],.tip 95906336,.fork [.tip 229993488,.tip 246913296,.tip 234203920,.tip 234203920,.tip 246774800,.tip 246770704],.fork [.tip 112036112,.tip 246913296,.tip 234203920,.tip 234203920,.tip 99694864,.tip 112036112],.tip 95911200,.tip 112419616]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_6_0 : Checked 4 [[3], [6], [0]] [[13], [7], [10]] [1, 2, 4, 5, 8, 9, 11, 12] := ⟨cp3_6_0, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_6_1 := Cert.fork [.tip 108485408,.tip 95124000,.tip 112040993,.tip 112040993,.tip 112040993,.fork [.tip 212699664,.tip 98916880,.tip 95652368,.tip 95652368,.tip 116222992,.tip 229476880],.tip 112157472,.tip 250374688]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_6_1 : Checked 4 [[3], [6], [1]] [[12], [7], [10]] [0, 2, 4, 5, 8, 9, 11, 13] := ⟨cp3_6_1, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_6_2 := Cert.fork [.tip 87013920,.fork [.tip 108087568,.tip 95124512,.tip 91198496,.tip 95124512,.tip 95124512,.tip 237671184],.fork [.tip 250444816,.tip 94739488,.tip 112040480,.tip 112040480,.tip 108218656,.tip 250444816],.fork [.tip 229607952,.tip 82400016,.tip 112016417,.fork [.tip 89150224,.tip 233394960,.tip 178467600,.tip 47207184],.tip 112040992,.tip 99701520],.fork [.tip 229607952,.tip 78875168,.tip 112016417,.fork [.tip 223502864,.tip 229180176,.tip 178463504,.tip 68583952],.tip 95652384,.tip 229607952],.fork [.tip 229607952,.tip 245717520,.tip 95507488,.tip 112036384,.tip 95652128,.tip 99703312],.fork [.tip 229607696,.tip 99582752,.tip 82867232,.tip 99582752,.tip 99582752,.tip 108082192],.tip 112177952]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_6_2 : Checked 4 [[3], [6], [2]] [[11], [7], [10]] [0, 1, 4, 5, 8, 9, 12, 13] := ⟨cp3_6_2, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_6_4 := Cert.fork [.tip 115956496,.fork [.tip 216636176,.tip 112171296,.tip 221483536,.tip 221483536,.tip 115970576,.tip 116093456],.fork [.tip 116613648,.tip 86875200,.fork [.tip 229192720,.tip 211051024,.tip 202146320,.tip 68583952],.fork [.tip 229194000,.tip 111436304,.tip 81814032,.tip 77013520],.tip 116098080,.tip 116613648],.fork [.tip 246889232,.tip 111504448,.fork [.tip 208611344,.tip 241517840,.tip 116599312,.tip 215287056],.fork [.tip 80778000,.tip 237708560,.tip 237574416,.tip 76845840],.tip 112034960,.tip 116746528],.fork [.tip 246889232,.tip 111504448,.tip 112145184,.fork [.tip 168977168,.tip 116438288,.tip 237572880,.tip 76841744],.tip 112034960,.tip 116746528],.fork [.tip 242172432,.tip 246766096,.fork [.tip 82477584,.tip 90653200,.tip 224428560,.tip 73970704],.tip 112360352,.tip 246766096,.tip 242172432],.fork [.tip 115831312,.tip 246886928,.tip 112431632,.tip 112431632,.tip 95458464,.tip 112421136],.tip 95450016]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_6_4 : Checked 4 [[3], [6], [4]] [[9], [7], [10]] [0, 1, 2, 5, 8, 11, 12, 13] := ⟨cp3_6_4, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_6_5 := Cert.fork [.tip 246893072,.fork [.tip 216631824,.tip 246896912,.tip 115973136,.tip 115973136,.tip 115968272,.tip 246893072],.fork [.tip 249911840,.tip 99048496,.tip 87128624,.tip 103766320,.tip 103586352,.tip 246105120],.fork [.tip 111655984,.tip 246913552,.tip 112274240,.tip 112294544,.tip 116611344,.tip 112290448],.fork [.tip 116866096,.tip 116470544,.tip 246888976,.fork [.tip 242026768,.tip 72524560,.tip 240321296,.tip 114624784],.tip 116601616,.tip 111655984],.fork [.tip 246889488,.tip 246753808,.tip 112292768,.tip 112292768,.tip 246761744,.tip 87538480],.fork [.tip 112441648,.tip 111647008,.tip 246782992,.tip 246782992,.tip 246778128,.tip 246778128],.tip 103576480]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_6_5 : Checked 4 [[3], [6], [5]] [[8], [7], [10]] [0, 1, 2, 4, 9, 11, 12, 13] := ⟨cp3_6_5, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_6_8 := Cert.fork [.tip 246893072,.fork [.tip 216631824,.tip 116079376,.tip 115973136,.tip 115973136,.tip 221473040,.tip 246893072],.fork [.tip 250037280,.tip 246758160,.tip 111778352,.tip 111778352,.tip 87071280,.tip 87270448],.fork [.tip 116866080,.tip 246913552,.tip 246886928,.fork [.tip 237056528,.tip 72504592,.tip 231936528,.tip 178721296],.tip 116611344,.tip 78482752],.fork [.tip 116866080,.tip 116470544,.tip 115823120,.tip 78600512,.tip 116601616,.tip 111655984],.fork [.tip 246889488,.tip 111500048,.tip 112359840,.fork [.tip 172663312,.tip 111698448,.tip 202261008,.tip 206717968],.tip 111754000,.tip 78232880],.fork [.tip 112441648,.tip 85169200,.tip 246782992,.tip 246782992,.tip 246778128,.tip 246778128],.tip 86883632]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_6_8 : Checked 4 [[3], [6], [8]] [[5], [7], [10]] [0, 1, 2, 4, 9, 11, 12, 13] := ⟨cp3_6_8, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_6_9 := Cert.fork [.tip 246893072,.fork [.tip 221338384,.tip 116079376,.tip 221485840,.tip 221485840,.tip 246893584,.tip 115956496],.fork [.tip 246913808,.tip 225666080,.tip 246903312,.tip 246901008,.tip 87066928,.tip 246913808],.fork [.tip 212830496,.tip 111516481,.tip 246886928,.fork [.tip 229016592,.tip 116458768,.tip 116615184,.tip 69510160],.fork [.tip 208894224,.tip 108212752,.tip 242168336,.tip 240612368],.tip 78482752],.fork [.tip 212830496,.tip 111516481,.tip 112276288,.fork [.tip 38429456,.tip 211178768,.tip 216158992,.tip 43139856],.fork [.tip 115579664,.tip 210916112,.tip 39998224,.tip 183408912],.tip 95529536],.fork [.tip 115841552,.tip 246766096,.fork [.tip 237458448,.tip 86194704,.tip 216728592,.tip 73970704],.tip 246895120,.tip 246766096,.tip 246913552],.fork [.tip 246889232,.tip 99826464,.tip 112433936,.tip 112433936,.tip 246782736,.tip 112278288],.tip 86883632]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_6_9 : Checked 4 [[3], [6], [9]] [[4], [7], [10]] [0, 1, 2, 5, 8, 11, 12, 13] := ⟨cp3_6_9, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_6_11 := Cert.fork [.tip 246897424,.fork [.tip 237581072,.tip 246780688,.tip 246780688,.tip 246780688,.tip 87049264,.tip 116478992],.fork [.tip 115841808,.tip 115956496,.tip 95116064,.tip 246901008,.tip 115956496,.tip 246913808],.fork [.tip 237728528,.tip 82539280,.tip 91173648,.tip 246766352,.tip 220951312,.tip 116480784],.fork [.tip 115841808,.tip 246758160,.fork [.tip 82469904,.tip 246903312,.tip 116303888,.tip 228893712],.fork [.tip 233476880,.tip 246899472,.tip 73859856,.tip 242005008],.tip 246758160,.tip 246913808],.fork [.tip 115837456,.tip 246757904,.tip 246766096,.tip 246766096,.tip 246766096,.tip 116480528],.fork [.tip 116472592,.tip 112425232,.tip 246782736,.tip 246782736,.tip 246782736,.tip 86416144],.tip 87012128]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_6_11 : Checked 4 [[3], [6], [11]] [[2], [7], [10]] [0, 1, 4, 5, 8, 9, 12, 13] := ⟨cp3_6_11, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_6_12 := Cert.fork [.tip 107506208,.tip 111825328,.fork [.tip 212704016,.tip 216617488,.tip 108223248,.tip 108223248,.tip 107567888,.tip 95640336],.fork [.tip 95640336,.tip 246774032,.tip 108223248,.tip 108223248,.tip 95643920,.tip 103242512],.fork [.tip 212699664,.tip 112142864,.tip 95652368,.tip 95652368,.tip 95504656,.tip 95496720],.fork [.tip 212704016,.tip 246774288,.tip 95656720,.tip 95656720,.tip 112040720,.tip 112040720],.tip 113927088,.tip 116757280]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_6_12 : Checked 4 [[3], [6], [12]] [[1], [7], [10]] [0, 2, 4, 5, 8, 9, 11, 13] := ⟨cp3_6_12, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_6_13 := Cert.fork [.tip 95527712,.tip 95926816,.fork [.tip 246782480,.tip 112171280,.tip 95927328,.tip 95927328,.tip 99694864,.tip 112412944],.tip 113789616,.fork [.tip 104311328,.tip 246774800,.tip 246122784,.tip 245972000,.tip 246774800,.tip 104311328],.fork [.tip 87145760,.tip 99826192,.tip 87538720,.tip 87538720,.tip 99694864,.tip 87145760],.tip 95010080,.tip 94997792]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_6_13 : Checked 4 [[3], [6], [13]] [[0], [7], [10]] [1, 2, 4, 5, 8, 9, 11, 12] := ⟨cp3_6_13, by decide +kernel⟩
theorem p3_6 : Pass 5 [[3], [6]] [[7], [10]] [0, 1, 2, 4, 5, 8, 9, 11, 12, 13] := by
  apply branch
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact passed p3_6_0
  · exact passed p3_6_1
  · exact passed p3_6_2
  · exact passed p3_6_4
  · exact passed p3_6_5
  · exact passed p3_6_8
  · exact passed p3_6_9
  · exact passed p3_6_11
  · exact passed p3_6_12
  · exact passed p3_6_13
set_option maxRecDepth 4096 in
def cp3_7_0 := Cert.fork [.tip 234207760,.tip 116374048,.tip 112164144,.tip 95906336,.fork [.tip 229878304,.tip 246774032,.tip 116369696,.tip 116369696,.tip 234203920,.tip 234204176],.fork [.tip 230000912,.tip 112142608,.tip 116369952,.tip 116369952,.tip 246774032,.tip 246778128],.tip 95911200,.tip 95906848]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_7_0 : Checked 4 [[3], [7], [0]] [[13], [6], [10]] [1, 2, 4, 5, 8, 9, 11, 12] := ⟨cp3_7_0, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_7_1 := Cert.fork [.tip 246635296,.tip 91184160,.fork [.tip 212699664,.tip 229591568,.tip 95635984,.tip 95635984,.tip 229480976,.tip 95635984],.fork [.tip 103238160,.tip 98912528,.tip 95635984,.tip 95635984,.tip 229476880,.tip 95635984],.fork [.tip 212699408,.tip 229583120,.tip 250440720,.tip 250440720,.tip 250440720,.tip 229993488],.fork [.tip 212699408,.tip 98916880,.tip 250440720,.tip 250440720,.tip 229476880,.tip 229993488],.tip 112163872,.tip 246639136]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_7_1 : Checked 4 [[3], [7], [1]] [[12], [6], [10]] [0, 2, 4, 5, 8, 9, 11, 13] := ⟨cp3_7_1, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_7_2 := Cert.fork [.tip 250198800,.tip 112024608,.fork [.tip 116222480,.tip 94868512,.tip 95638560,.tip 112040480,.tip 112167200,.tip 116222480],.fork [.tip 116222480,.tip 112016416,.tip 112016417,.fork [.tip 76973072,.tip 233392144,.tip 229292304,.tip 80757776],.tip 245844496,.tip 116222480],.fork [.tip 246901520,.tip 94868512,.tip 112016417,.tip 112170017,.tip 112039056,.tip 246901520],.fork [.tip 246901520,.tip 94865952,.tip 112036384,.tip 112036384,.tip 245717520,.tip 116226576],.fork [.tip 229465104,.tip 112163872,.tip 99587104,.tip 112163872,.tip 112163872,.tip 95130640],.tip 112177952]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_7_2 : Checked 4 [[3], [7], [2]] [[11], [6], [10]] [0, 1, 4, 5, 8, 9, 12, 13] := ⟨cp3_7_2, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_7_4 := Cert.fork [.tip 250198800,.fork [.tip 221473040,.tip 112147488,.tip 250188304,.tip 250188304,.tip 250188304,.tip 116093456],.fork [.tip 78215712,.tip 86874688,.tip 113933248,.fork [.tip 94413328,.tip 246761488,.tip 94967824,.tip 220496672],.tip 116098080,.tip 245987872],.fork [.tip 246889232,.tip 111504448,.tip 111509824,.fork [.tip 86029328,.tip 240163104,.tip 86189328,.tip 232065552],.tip 112034960,.tip 116746528],.fork [.tip 246889232,.tip 111504448,.tip 112145184,.fork [.tip 47342096,.tip 241906464,.tip 111194896,.tip 232063504],.tip 112034960,.tip 116746528],.fork [.tip 115833360,.tip 101935408,.fork [.tip 228803856,.tip 99042064,.tip 216728336,.tip 250419728],.tip 112360352,.tip 95449488,.tip 246905360],.fork [.tip 115831312,.tip 99062560,.tip 87249456,.tip 87249456,.tip 86350640,.tip 246782736],.tip 246766352]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_7_4 : Checked 4 [[3], [7], [4]] [[9], [6], [10]] [0, 1, 2, 5, 8, 11, 12, 13] := ⟨cp3_7_4, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_7_5 := Cert.fork [.tip 250194448,.fork [.tip 216631568,.tip 250292496,.tip 111752240,.tip 78535072,.tip 111764624,.tip 87072048],.fork [.tip 249911840,.tip 116103968,.tip 87128624,.tip 103766320,.tip 116103968,.tip 246105120],.fork [.tip 111504448,.tip 145136320,.tip 78733632,.tip 103760272,.tip 78674497,.tip 112020624],.fork [.tip 116861232,.tip 112088224,.tip 103760192,.tip 103242048,.tip 245838608,.tip 78728512],.fork [.tip 244529968,.tip 87237680,.tip 112292768,.tip 112292768,.tip 97555360,.tip 112442160],.fork [.tip 246884880,.tip 111885344,.tip 87127088,.tip 107959328,.tip 112286752,.tip 246778384],.tip 87145776]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_7_5 : Checked 4 [[3], [7], [5]] [[8], [6], [10]] [0, 1, 2, 4, 9, 11, 12, 13] := ⟨cp3_7_5, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_7_8 := Cert.fork [.tip 250194448,.fork [.tip 216631568,.tip 250292496,.tip 111749936,.tip 111770416,.tip 220552224,.tip 101954608],.fork [.tip 250037280,.tip 111884848,.tip 111778352,.tip 111778352,.tip 111712816,.tip 91526192],.fork [.tip 111512384,.tip 111512384,.tip 111509824,.tip 103119168,.tip 78674497,.tip 78736704],.fork [.tip 116861472,.tip 111512384,.tip 250040848,.tip 78600512,.tip 245838608,.tip 103632192],.fork [.tip 249906208,.tip 103752752,.tip 112359840,.tip 87128368,.tip 114332576,.tip 87399728],.fork [.tip 246884880,.fork [.tip 69514256,.tip 246884624,.tip 77742608,.tip 178566160],.tip 112351664,.tip 87112496,.tip 109921424,.tip 246778384],.tip 103660848]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_7_8 : Checked 4 [[3], [7], [8]] [[5], [6], [10]] [0, 1, 2, 4, 9, 11, 12, 13] := ⟨cp3_7_8, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_7_9 := Cert.fork [.tip 250194448,.fork [.tip 221330192,.tip 250297104,.tip 250190608,.tip 250190608,.tip 95591328,.tip 246897424],.fork [.tip 246899216,.tip 220947488,.tip 250425872,.tip 111778352,.tip 111708464,.tip 246899216],.fork [.tip 249915680,.fork [.tip 204708624,.tip 227586576,.tip 236130832,.tip 250788624],.tip 111509824,.fork [.tip 228635664,.tip 98736416,.tip 246899984,.tip 248847120],.fork [.tip 237467920,.tip 237449744,.tip 82784784,.tip 240612368],.tip 78482752],.fork [.tip 212683040,.fork [.tip 108229648,.tip 231371792,.tip 108155664,.tip 240612368],.tip 99054368,.fork [.tip 47338256,.tip 115758352,.tip 202789648,.tip 178483728],.fork [.tip 208747280,.tip 211178256,.tip 216158992,.tip 183408912],.tip 95529536],.fork [.tip 115819024,.tip 87066928,.fork [.tip 219570704,.tip 216556048,.tip 224420368,.tip 91169824],.fork [.tip 219562512,.tip 222847504,.tip 46686736,.tip 232948512],.tip 78212160,.tip 246891024],.fork [.tip 115694352,.tip 40186928,.tip 86874672,.tip 86874672,.tip 86846512,.tip 112286480],.tip 95534384]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_7_9 : Checked 4 [[3], [7], [9]] [[4], [6], [10]] [0, 1, 2, 5, 8, 11, 12, 13] := ⟨cp3_7_9, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_7_11 := Cert.fork [.tip 250198800,.fork [.tip 108081936,.tip 111747632,.tip 99324960,.tip 99171360,.tip 111690800,.tip 112170000],.fork [.tip 212687632,.tip 41120800,.tip 246114576,.tip 103504672,.tip 250174224,.tip 112024336],.fork [.tip 115702544,.tip 95460384,.fork [.tip 211047440,.tip 233116176,.tip 116339984,.tip 212096016],.fork [.tip 76973072,.tip 116090896,.tip 228768016,.tip 229016592],.tip 245848848,.tip 246774544],.fork [.tip 115702544,.tip 101946400,.fork [.tip 227959312,.tip 116199952,.tip 246904080,.tip 94593552],.fork [.tip 47342608,.tip 246900752,.tip 232208400,.tip 229016592],.tip 94739488,.tip 246774544],.fork [.tip 246885136,.tip 101948192,.tip 112284592,.tip 112284592,.tip 245717520,.tip 246774288],.fork [.tip 95132432,.tip 246642960,.tip 95130656,.tip 112284304,.tip 113856912,.tip 91396880],.tip 87012128]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_7_11 : Checked 4 [[3], [7], [11]] [[2], [6], [10]] [0, 1, 4, 5, 8, 9, 12, 13] := ⟨cp3_7_11, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_7_12 := Cert.fork [.tip 116869664,.fork [.tip 103111440,.tip 103512336,.tip 95509264,.tip 95509264,.tip 95509264,.tip 95591184],.fork [.tip 212704016,.tip 99045904,.tip 95640336,.tip 95640336,.tip 95640336,.tip 95640336],.fork [.tip 82536976,.tip 98912528,.tip 107702800,.tip 107702800,.tip 95644176,.tip 107702800],.fork [.tip 212699408,.tip 246360336,.tip 112273984,.tip 96889536,.tip 103104816,.tip 116742688],.fork [.tip 95501072,.tip 246241808,.tip 246258448,.tip 246258448,.tip 95509264,.tip 112040720],.tip 113927088,.tip 104313632]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_7_12 : Checked 4 [[3], [7], [12]] [[1], [6], [10]] [0, 2, 4, 5, 8, 9, 11, 13] := ⟨cp3_7_12, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_7_13 := Cert.fork [.tip 95531680,.tip 95926816,.fork [.tip 95635728,.tip 112142608,.tip 104311328,.tip 104311328,.tip 78756640,.tip 112040464],.tip 113789616,.fork [.tip 246770704,.tip 245930272,.tip 116738336,.tip 116738336,.tip 78752288,.tip 79145504],.fork [.tip 246769936,.tip 98908688,.tip 103398688,.tip 103398688,.tip 103397920,.tip 78232864],.tip 95010080,.tip 94997792]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_7_13 : Checked 4 [[3], [7], [13]] [[0], [6], [10]] [1, 2, 4, 5, 8, 9, 11, 12] := ⟨cp3_7_13, by decide +kernel⟩
theorem p3_7 : Pass 5 [[3], [7]] [[6], [10]] [0, 1, 2, 4, 5, 8, 9, 11, 12, 13] := by
  apply branch
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact passed p3_7_0
  · exact passed p3_7_1
  · exact passed p3_7_2
  · exact passed p3_7_4
  · exact passed p3_7_5
  · exact passed p3_7_8
  · exact passed p3_7_9
  · exact passed p3_7_11
  · exact passed p3_7_12
  · exact passed p3_7_13
set_option maxRecDepth 4096 in
def cp3_8_0 := Cert.fork [.tip 246893584,.tip 116374048,.tip 112164144,.tip 95906336,.tip 95906336,.tip 103391920,.tip 95911200,.tip 246778384]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_8_0 : Checked 4 [[3], [8], [0]] [[13], [5], [10]] [1, 2, 4, 6, 7, 9, 11, 12] := ⟨cp3_8_0, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_8_1 := Cert.fork [.tip 250457104,.tip 95124512,.fork [.tip 212937232,.tip 250563088,.tip 99177488,.tip 229591568,.tip 250563088,.tip 103238160],.fork [.tip 212937232,.tip 233134608,.tip 250440208,.tip 250440208,.tip 228940304,.tip 112273936],.fork [.tip 212937232,.tip 250554896,.tip 250440208,.tip 250440208,.tip 112161824,.tip 112273936],.fork [.tip 115706128,.tip 250558992,.tip 250442768,.tip 112163872,.tip 99439648,.tip 230000912],.tip 99384352,.tip 229985296]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_8_1 : Checked 4 [[3], [8], [1]] [[12], [5], [10]] [0, 2, 4, 6, 7, 9, 11, 13] := ⟨cp3_8_1, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_8_2 := Cert.fork [.tip 250198800,.tip 112024608,.fork [.tip 246901264,.tip 112016416,.fork [.tip 107038736,.tip 220935184,.tip 220935184,.tip 102848528],.fork [.tip 107038736,.tip 77800464,.tip 82093072,.tip 69928208],.tip 250173712,.tip 246901264],.fork [.tip 116212752,.tip 112016416,.fork [.tip 90477584,.tip 42504976,.tip 202798096,.tip 216732688],.fork [.tip 90912016,.tip 90747664,.tip 90747664,.tip 69941264],.tip 112023841,.tip 246901264],.fork [.tip 246901264,.tip 94723104,.fork [.tip 69505808,.tip 86287376,.tip 178717968,.tip 216732432],.fork [.tip 220410640,.tip 86287376,.tip 76825616,.tip 224858896],.fork [.tip 17854992,.tip 211046928,.tip 224694800,.tip 224428816],.tip 246901264],.fork [.tip 112147488,.tip 112016416,.fork [.tip 107026960,.tip 90911760,.tip 74134544,.tip 102979600],.fork [.tip 107026960,.tip 220406800,.tip 224699408,.tip 102979600],.tip 111970592,.tip 246905360],.fork [.tip 103516432,.tip 112163360,.tip 112159008,.tip 112159008,.tip 112163360,.tip 229722384],.tip 112177952]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_8_2 : Checked 4 [[3], [8], [2]] [[11], [5], [10]] [0, 1, 4, 6, 7, 9, 12, 13] := ⟨cp3_8_2, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_8_4 := Cert.fork [.tip 250198800,.fork [.tip 216636176,.tip 111770672,.tip 250253840,.tip 112034592,.tip 108082208,.tip 115972880],.fork [.tip 78215712,.tip 86998080,.fork [.tip 237278224,.tip 86451472,.tip 86455312,.tip 69506064],.fork [.tip 234037776,.tip 68629520,.tip 94974992,.tip 73441808],.tip 111708464,.tip 245983520],.fork [.tip 115833360,.tip 111508544,.fork [.tip 220484368,.tip 68596752,.tip 81810448,.tip 216732432],.tip 113679296,.fork [.tip 170029584,.tip 241902880,.tip 177492752,.tip 107811600],.tip 246905360],.fork [.tip 246889232,.fork [.tip 229066768,.tip 115689488,.tip 212382224,.tip 72692240],.fork [.tip 217273104,.tip 220247312,.tip 90903312,.tip 233224208],.tip 113679296,.fork [.tip 233378320,.tip 86143504,.tip 111846672,.tip 107812112],.tip 116746528],.fork [.tip 115833360,.tip 101943600,.fork [.tip 233346064,.tip 99296528,.tip 74134544,.tip 73962512],.fork [.tip 233325328,.tip 220247056,.tip 82477840,.tip 224412432],.tip 108215073,.tip 246905360],.fork [.tip 212949776,.tip 95058464,.tip 112040480,.tip 163936704,.tip 103365152,.tip 103365392],.tip 246766352]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_8_4 : Checked 4 [[3], [8], [4]] [[9], [5], [10]] [0, 1, 2, 6, 7, 11, 12, 13] := ⟨cp3_8_4, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_8_6 := Cert.fork [.tip 116869664,.fork [.tip 216631568,.tip 250297104,.tip 94655536,.tip 111764016,.tip 250166032,.tip 246893584],.fork [.tip 116865568,.tip 99436816,.fork [.tip 208872464,.tip 99435536,.tip 89589008,.tip 102966032],.fork [.tip 237450512,.tip 229188112,.tip 86286864,.tip 73826832],.tip 246376976,.tip 246373168],.fork [.tip 246889232,.tip 78611264,.tip 111501632,.fork [.tip 242024976,.tip 103766800,.tip 220398864,.tip 102982160],.fork [.tip 231807248,.tip 116095248,.tip 116046096,.tip 225351952],.tip 78752576],.fork [.tip 246889232,.fork [.tip 228750608,.tip 203584784,.tip 115831568,.tip 102986512],.tip 111508032,.fork [.tip 242024976,.tip 231896336,.tip 174109456,.tip 102982160],.fork [.tip 208570384,.tip 246900752,.tip 182911776,.tip 102986768],.tip 103394112],.fork [.tip 246884880,.tip 246376720,.fork [.tip 90506256,.tip 231506704,.tip 202667024,.tip 103356688],.fork [.tip 73835024,.tip 160203280,.tip 42762768,.tip 86193168],.tip 94977056,.tip 87145776],.fork [.tip 212945168,.tip 103584816,.tip 92943408,.tip 112415776,.tip 87108400,.tip 112281872],.tip 87145776]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_8_6 : Checked 4 [[3], [8], [6]] [[7], [5], [10]] [0, 1, 2, 4, 9, 11, 12, 13] := ⟨cp3_8_6, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_8_7 := Cert.fork [.tip 116869664,.fork [.tip 216631568,.tip 224746256,.tip 94654768,.tip 86790448,.tip 220551952,.tip 246893584],.fork [.tip 116865568,.tip 221071648,.fork [.tip 211837968,.tip 112419856,.tip 74360080,.tip 102971408],.fork [.tip 73831696,.tip 107815952,.tip 81830928,.tip 112269584],.tip 221063712,.tip 246371376],.fork [.tip 111512384,.fork [.tip 77771280,.tip 86160400,.tip 225227792,.tip 178856720],.fork [.tip 237578256,.tip 225265680,.tip 74384656,.tip 178862096],.fork [.tip 86192656,.tip 107705360,.tip 174109200,.tip 90640912],.tip 110117776,.tip 78752576],.fork [.tip 246884880,.tip 103580560,.fork [.tip 237578256,.tip 216863760,.tip 232829968,.tip 212416528],.tip 103119424,.tip 103777088,.tip 103394112],.fork [.tip 115688464,.tip 111442240,.fork [.tip 204153872,.tip 231506704,.tip 177501200,.tip 86194192],.fork [.tip 82220304,.tip 229008144,.tip 81830672,.tip 103356688],.tip 78220096,.tip 104311600],.fork [.tip 212945168,.tip 87122992,.tip 87122480,.tip 103621168,.tip 87108400,.tip 112281872],.tip 104168752]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_8_7 : Checked 4 [[3], [8], [7]] [[6], [5], [10]] [0, 1, 2, 4, 9, 11, 12, 13] := ⟨cp3_8_7, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_8_9 := Cert.fork [.fork [.tip 112404752,.tip 112142608,.tip 28405922,.tip 28405922,.tip 250194704,.tip 221611024],.fork [.tip 216636176,.tip 250297104,.tip 221213712,.tip 250182416,.tip 220959776,.tip 115972880],.fork [.tip 246774544,.tip 93147792,.fork [.tip 228889616,.tip 211178512,.tip 91044112,.tip 206083088],.fork [.tip 242168336,.tip 68584464,.tip 214598672,.tip 103619344],.tip 78734144,.tip 246774544],.fork [.tip 246888976,.fork [.tip 233378832,.tip 72004624,.tip 212747536,.tip 74404880],.fork [.tip 233460496,.tip 68572432,.tip 211890704,.tip 81941264],.fork [.tip 174478096,.tip 46699792,.tip 174212112,.tip 216158992],.fork [.tip 204433424,.tip 246769680,.tip 99525904,.tip 74356752],.tip 103656000],.fork [.tip 249915680,.fork [.tip 228922384,.tip 91141136,.tip 212682000,.tip 229069840],.fork [.tip 242111248,.tip 46838800,.tip 222983184,.tip 233509392],.fork [.tip 242168336,.tip 46834448,.tip 206201616,.tip 216158992],.tip 78740544,.tip 103656000],.fork [.tip 212687376,.tip 87263536,.fork [.tip 223122448,.tip 47076368,.tip 112417040,.tip 206083088],.fork [.tip 90850064,.tip 68584208,.tip 82465808,.tip 73966352],.tip 87129152,.tip 112024080],.fork [.tip 212949776,.tip 94861856,.tip 246379536,.tip 114178496,.tip 103627824,.tip 103365392],.tip 103660848]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_8_9 : Checked 4 [[3], [8], [9]] [[4], [5], [10]] [0, 1, 2, 6, 7, 11, 12, 13] := ⟨cp3_8_9, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_8_11 := Cert.fork [.tip 221608720,.fork [.tip 95504656,.tip 107510816,.tip 107510816,.tip 218971168,.tip 107510816,.tip 95654928],.fork [.tip 115702544,.fork [.tip 228922128,.tip 225383440,.tip 241918992,.tip 183317264],.fork [.tip 107178000,.tip 225391632,.tip 74396688,.tip 102987792],.fork [.tip 228737552,.tip 77800464,.tip 152338960,.tip 102987792],.tip 94739488,.tip 246774544],.fork [.tip 115702544,.tip 99584545,.fork [.tip 233112592,.tip 219452176,.tip 233354000,.tip 233265168],.fork [.tip 220411152,.tip 219452176,.tip 202674960,.tip 74397712],.tip 94739488,.tip 246774544],.fork [.tip 95118352,.tip 113848736,.fork [.tip 220500752,.tip 76841488,.tip 178561552,.tip 216732432],.fork [.tip 82522896,.tip 228893200,.tip 81830416,.tip 224858896],.tip 94739488,.tip 112024336],.fork [.tip 246885136,.tip 95460128,.tip 95656736,.tip 95656736,.tip 78879520,.tip 246774288],.fork [.tip 103365392,.tip 112281920,.tip 113848736,.tip 94996768,.tip 112355984,.tip 83008272],.tip 111770384]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_8_11 : Checked 4 [[3], [8], [11]] [[2], [5], [10]] [0, 1, 4, 6, 7, 9, 12, 13] := ⟨cp3_8_11, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_8_12 := Cert.fork [.tip 221604880,.fork [.tip 220805904,.tip 250174224,.tip 250174224,.tip 250174224,.tip 250174224,.tip 107567888],.fork [.tip 103246352,.tip 250038800,.tip 225268752,.tip 250309136,.tip 250309136,.tip 82536976],.fork [.tip 103246352,.tip 249911824,.tip 95507504,.tip 95501344,.tip 82663952,.tip 103246352],.fork [.tip 212941584,.tip 86471728,.tip 103105344,.tip 95501344,.tip 103257120,.tip 95501072],.fork [.tip 212941584,.tip 95455520,.tip 95650592,.tip 103252768,.tip 245717776,.tip 95501072],.tip 95010097,.tip 112020496]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_8_12 : Checked 4 [[3], [8], [12]] [[1], [5], [10]] [0, 2, 4, 6, 7, 9, 11, 13] := ⟨cp3_8_12, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_8_13 := Cert.fork [.tip 95898640,.tip 104315424,.fork [.tip 217270544,.tip 95889680,.tip 104311328,.tip 104311328,.tip 103136032,.tip 241902608],.tip 95529504,.tip 95529504,.tip 95505696,.tip 87145760,.tip 95783440]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_8_13 : Checked 4 [[3], [8], [13]] [[0], [5], [10]] [1, 2, 4, 6, 7, 9, 11, 12] := ⟨cp3_8_13, by decide +kernel⟩
theorem p3_8 : Pass 5 [[3], [8]] [[5], [10]] [0, 1, 2, 4, 6, 7, 9, 11, 12, 13] := by
  apply branch
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact passed p3_8_0
  · exact passed p3_8_1
  · exact passed p3_8_2
  · exact passed p3_8_4
  · exact passed p3_8_6
  · exact passed p3_8_7
  · exact passed p3_8_9
  · exact passed p3_8_11
  · exact passed p3_8_12
  · exact passed p3_8_13
set_option maxRecDepth 4096 in
def cp3_9_0 := Cert.fork [.tip 246635536,.tip 95911200,.tip 95906336,.tip 95906336,.tip 95906336,.tip 109662640,.tip 95911200,.tip 246504464]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_9_0 : Checked 4 [[3], [9], [0]] [[13], [4], [10]] [1, 2, 5, 6, 7, 8, 11, 12] := ⟨cp3_9_0, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_9_1 := Cert.fork [.tip 250457104,.tip 91184160,.tip 112163872,.tip 112163872,.tip 112163872,.tip 112163872,.tip 112098208,.tip 250457104]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_9_1 : Checked 4 [[3], [9], [1]] [[12], [4], [10]] [0, 2, 5, 6, 7, 8, 11, 13] := ⟨cp3_9_1, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_9_2 := Cert.fork [.tip 250198800,.tip 112024608,.fork [.tip 229192720,.tip 108087568,.tip 103363344,.tip 246502160,.tip 108090384,.tip 112421392],.fork [.tip 246643216,.tip 108078096,.tip 112170016,.tip 112167200,.tip 246649872,.tip 112425488],.fork [.tip 246638864,.tip 94723104,.fork [.tip 107029520,.tip 212091920,.tip 182794256,.tip 112421136],.tip 113845184,.tip 95127840,.tip 246782736],.fork [.tip 107959312,.tip 237582864,.tip 111753920,.tip 107822128,.tip 108090384,.tip 112425488],.tip 111964960,.tip 246004496]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_9_2 : Checked 4 [[3], [9], [2]] [[11], [4], [10]] [0, 1, 5, 6, 7, 8, 12, 13] := ⟨cp3_9_2, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_9_5 := Cert.fork [.fork [.tip 221617168,.tip 78625840,.tip 250194448,.tip 250194448,.tip 116873504,.tip 112433424],.fork [.tip 107432208,.tip 250292752,.fork [.tip 202842896,.tip 76833296,.tip 86271248,.tip 224855312],.fork [.tip 224438288,.tip 85361680,.tip 220771344,.tip 107676944],.tip 103054144,.tip 246629392],.fork [.tip 112276496,.tip 246647312,.tip 111770672,.tip 115942176,.tip 108091664,.tip 246778128],.fork [.tip 112409104,.fork [.tip 106997776,.tip 204162320,.tip 102849040,.tip 107517968],.tip 139549873,.fork [.tip 208573712,.tip 90772752,.tip 174105616,.tip 112411664],.fork [.tip 202703376,.tip 203990032,.tip 102843408,.tip 112394768],.tip 103242000],.fork [.tip 112404752,.tip 113603776,.fork [.tip 216863504,.tip 237155344,.tip 202798096,.tip 112407824],.tip 148071360,.fork [.tip 73818896,.tip 48653072,.tip 73704208,.tip 216163088],.tip 112277776],.fork [.tip 86463504,.tip 108221200,.fork [.tip 224674576,.tip 107977232,.tip 237454608,.tip 216023824],.fork [.tip 72262672,.tip 234050320,.tip 240600336,.tip 165839888],.tip 108222736,.tip 103111184],.fork [.tip 246499600,.tip 111883040,.tip 114174912,.tip 114174912,.tip 87112512,.tip 103359504],.tip 87145776]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_9_5 : Checked 4 [[3], [9], [5]] [[8], [4], [10]] [0, 1, 2, 6, 7, 11, 12, 13] := ⟨cp3_9_5, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_9_6 := Cert.fork [.tip 116869664,.fork [.tip 107432208,.tip 224881168,.fork [.tip 224600848,.tip 204153872,.tip 89588752,.tip 246634768],.tip 111916081,.tip 250309136,.tip 86481696],.fork [.tip 246778128,.tip 242033680,.tip 111911985,.fork [.tip 204257552,.tip 108226832,.tip 99838224,.tip 112277776],.tip 108229648,.tip 246778128],.fork [.tip 107440400,.fork [.tip 220801040,.tip 246614544,.tip 228786960,.tip 220800016],.tip 139615409,.tip 113672640,.fork [.tip 220891152,.tip 246642704,.tip 69772304,.tip 233395216],.tip 112277776],.fork [.tip 112409360,.fork [.tip 227878928,.tip 107025680,.tip 246638608,.tip 107815952],.tip 139615409,.tip 103228224,.fork [.tip 227969040,.tip 232993552,.tip 216048656,.tip 107911440],.tip 112277776],.fork [.tip 107301136,.tip 108226832,.fork [.tip 103441424,.tip 242164752,.tip 242137360,.tip 112284432],.fork [.tip 103332112,.tip 228893712,.tip 242038800,.tip 103364880],.tip 108229648,.tip 112273936],.fork [.tip 246499600,.tip 40334384,.fork [.tip 208880928,.tip 208175888,.tip 223642384,.tip 108231200],.tip 87274545,.tip 109924752,.tip 246499600],.tip 87145776]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_9_6 : Checked 4 [[3], [9], [6]] [[7], [4], [10]] [0, 1, 2, 5, 8, 11, 12, 13] := ⟨cp3_9_6, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_9_7 := Cert.fork [.tip 116869664,.fork [.tip 107432208,.tip 103584416,.fork [.tip 250282768,.tip 107676688,.tip 220374032,.tip 246634512],.tip 111916081,.tip 103717280,.tip 36942896],.fork [.tip 112271888,.tip 108087568,.tip 111911985,.fork [.tip 202725648,.tip 76841488,.tip 74523152,.tip 86450704],.tip 108090384,.tip 112271888],.fork [.tip 112404752,.fork [.tip 220801040,.tip 204014352,.tip 102958352,.tip 220800016],.tip 113417393,.tip 113672640,.fork [.tip 89200912,.tip 107160592,.tip 69939728,.tip 220893712],.tip 112277776],.fork [.tip 112405008,.fork [.tip 77747216,.tip 223261712,.tip 86197520,.tip 86283280],.tip 113417393,.tip 103228224,.fork [.tip 85362704,.tip 103482384,.tip 246487056,.tip 112284688],.tip 112277776],.fork [.tip 107301136,.tip 108078096,.fork [.tip 88904720,.tip 246645776,.tip 74627088,.tip 103445520],.fork [.tip 85402384,.tip 246647056,.tip 102992144,.tip 86450960],.tip 246649872,.tip 112273936],.fork [.tip 246499600,.tip 103584816,.fork [.tip 246618384,.tip 216564496,.tip 223642384,.tip 246102032],.tip 87274545,.tip 87108400,.tip 246499600],.tip 104168752]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_9_7 : Checked 4 [[3], [9], [7]] [[6], [4], [10]] [0, 1, 2, 5, 8, 11, 12, 13] := ⟨cp3_9_7, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_9_8 := Cert.fork [.tip 101544097,.fork [.tip 107432208,.tip 212560144,.fork [.tip 204258064,.tip 228893456,.tip 69804816,.tip 99550480],.fork [.tip 204258064,.tip 227968016,.tip 94458896,.tip 99550480],.tip 250174224,.tip 246629392],.fork [.tip 103625744,.tip 246651664,.tip 107710752,.tip 113670592,.tip 108230928,.tip 112274192],.fork [.tip 112409104,.fork [.tip 204253200,.tip 219485456,.tip 94599696,.tip 99129360],.tip 246624784,.fork [.tip 107050256,.tip 233379088,.tip 174105616,.tip 107676688],.tip 246511888,.tip 103242000],.fork [.tip 112404752,.fork [.tip 44192784,.tip 227980304,.tip 74339344,.tip 39998480],.tip 139543729,.tip 103119168,.fork [.tip 93651728,.tip 208446224,.tip 94593808,.tip 103744272],.tip 112277776],.fork [.tip 94852112,.tip 242176784,.tip 103382064,.tip 103382064,.tip 242178320,.tip 78215696],.fork [.tip 246499600,.tip 250037008,.fork [.tip 204257552,.tip 86983952,.tip 103381520,.tip 99026192],.fork [.tip 93651728,.tip 72385296,.tip 86987792,.tip 98607888],.tip 87112496,.tip 103359504],.tip 103660848]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_9_8 : Checked 4 [[3], [9], [8]] [[5], [4], [10]] [0, 1, 2, 6, 7, 11, 12, 13] := ⟨cp3_9_8, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_9_11 := Cert.fork [.tip 250198800,.tip 95451936,.fork [.tip 216871952,.tip 246638864,.tip 107819792,.tip 246641424,.tip 246641680,.tip 95591456],.tip 95656736,.tip 95656736,.tip 95656736,.tip 87268128,.tip 246004496]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_9_11 : Checked 4 [[3], [9], [11]] [[2], [4], [10]] [0, 1, 5, 6, 7, 8, 12, 13] := ⟨cp3_9_11, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_9_12 := Cert.fork [.tip 99200016,.tip 95634208,.fork [.tip 225265936,.tip 246360592,.tip 246376976,.tip 246376976,.tip 246376976,.tip 225264656],.fork [.tip 112425488,.tip 246362640,.fork [.tip 112401168,.tip 220505104,.tip 220636176,.tip 107960336],.tip 137520018,.tip 95501344,.tip 103250448],.fork [.tip 112421136,.tip 246362640,.tip 113912512,.tip 113912512,.tip 95501344,.tip 112278288],.fork [.tip 246262800,.tip 98914832,.tip 113912512,.tip 113912512,.tip 95501344,.tip 112272400],.tip 113927088,.tip 95005712]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_9_12 : Checked 4 [[3], [9], [12]] [[1], [4], [10]] [0, 2, 5, 6, 7, 8, 11, 13] := ⟨cp3_9_12, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_9_13 := Cert.fork [.tip 246635536,.tip 95534368,.tip 109662640,.tip 95529504,.tip 95529504,.tip 95529504,.tip 95771152,.tip 246504464]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_9_13 : Checked 4 [[3], [9], [13]] [[0], [4], [10]] [1, 2, 5, 6, 7, 8, 11, 12] := ⟨cp3_9_13, by decide +kernel⟩
theorem p3_9 : Pass 5 [[3], [9]] [[4], [10]] [0, 1, 2, 5, 6, 7, 8, 11, 12, 13] := by
  apply branch
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact passed p3_9_0
  · exact passed p3_9_1
  · exact passed p3_9_2
  · exact passed p3_9_5
  · exact passed p3_9_6
  · exact passed p3_9_7
  · exact passed p3_9_8
  · exact passed p3_9_11
  · exact passed p3_9_12
  · exact passed p3_9_13
set_option maxRecDepth 4096 in
def cp3_11_0 := Cert.fork [.tip 221014544,.tip 116374560,.tip 116374560,.tip 116374560,.tip 116374560,.tip 116374560,.tip 95911200,.tip 107981584]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_11_0 : Checked 4 [[3], [11], [0]] [[13], [2], [10]] [1, 4, 5, 6, 7, 8, 9, 12] := ⟨cp3_11_0, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_11_1 := Cert.fork [.tip 110070288,.fork [.tip 210995728,.tip 241785104,.tip 234048016,.tip 234048016,.tip 234048016,.tip 241863184],.tip 108085776,.fork [.tip 210993680,.tip 250577424,.tip 250577424,.tip 233906704,.tip 229081616,.tip 116556304],.fork [.tip 36405776,.tip 233855248,.tip 250577424,.tip 233906704,.tip 229081616,.tip 111903248],.fork [.tip 210852880,.tip 250583312,.tip 108493840,.tip 250579216,.tip 250428432,.tip 111907856],.tip 112159264,.tip 230134544]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_11_1 : Checked 4 [[3], [11], [1]] [[12], [2], [10]] [0, 4, 5, 6, 7, 8, 9, 13] := ⟨cp3_11_1, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_11_4 := Cert.fork [.tip 108481808,.tip 225470992,.fork [.tip 210848016,.tip 250644752,.tip 111754288,.tip 108352272,.tip 245860880,.tip 108374544],.fork [.tip 246883344,.tip 108497168,.tip 91255840,.tip 91300640,.tip 108346384,.tip 108377104],.fork [.tip 115644944,.tip 250644752,.tip 103514672,.tip 103514672,.tip 108346384,.tip 246384928],.fork [.tip 115644944,.tip 236144912,.tip 103508288,.tip 103365680,.tip 108346384,.tip 108377104],.tip 103529488,.tip 103525648]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_11_4 : Checked 4 [[3], [11], [4]] [[9], [2], [10]] [0, 1, 5, 6, 7, 8, 12, 13] := ⟨cp3_11_4, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_11_5 := Cert.fork [.tip 250194448,.tip 250317328,.fork [.tip 115640848,.tip 219236624,.tip 112278080,.tip 103365184,.tip 241785104,.tip 108374544],.fork [.tip 246883344,.tip 108362768,.tip 112286000,.tip 238386481,.tip 245726224,.tip 246127136],.fork [.tip 246883344,.tip 246383632,.fork [.tip 246876432,.tip 250583312,.tip 215418128,.tip 182789392],.fork [.tip 108378128,.tip 108493840,.tip 240583952,.tip 72811792],.tip 245726224,.tip 248742944],.fork [.tip 246883344,.tip 250649104,.tip 112281920,.tip 105206672,.tip 83056912,.tip 108378640],.tip 103529488,.tip 91599632]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_11_5 : Checked 4 [[3], [11], [5]] [[8], [2], [10]] [0, 1, 4, 6, 7, 9, 12, 13] := ⟨cp3_11_5, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_11_6 := Cert.fork [.tip 250194448,.tip 225470992,.fork [.tip 246884880,.tip 250825232,.tip 91444256,.tip 112286752,.tip 83053072,.tip 246843920],.fork [.tip 115692304,.tip 250827536,.tip 108353808,.tip 108352272,.tip 237720336,.tip 246764304],.fork [.tip 108378384,.tip 99841056,.tip 238385697,.tip 113590928,.tip 108346384,.tip 108377104],.fork [.tip 108378384,.tip 112011808,.tip 113658560,.tip 113658560,.tip 108346384,.tip 108377104],.tip 103529488,.tip 91599632]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_11_6 : Checked 4 [[3], [11], [6]] [[7], [2], [10]] [0, 1, 4, 5, 8, 9, 12, 13] := ⟨cp3_11_6, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_11_7 := Cert.fork [.tip 250194448,.tip 225667600,.fork [.tip 93547024,.tip 241732112,.tip 108489232,.tip 108489232,.tip 241920528,.tip 112159248],.fork [.tip 93549328,.tip 236147472,.tip 250557200,.fork [.tip 99570704,.tip 250837520,.tip 242132240,.tip 183452944],.tip 242176784,.tip 112161552],.fork [.tip 212638480,.tip 108495888,.tip 108493072,.tip 113595584,.tip 245865232,.tip 246774544],.fork [.tip 212638480,.tip 108495888,.tip 112284592,.fork [.tip 99558160,.tip 237462288,.tip 237462800,.tip 233087760],.tip 245865232,.tip 246774544],.tip 91724560,.tip 91599632]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_11_7 : Checked 4 [[3], [11], [7]] [[6], [2], [10]] [0, 1, 4, 5, 8, 9, 12, 13] := ⟨cp3_11_7, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_11_8 := Cert.fork [.tip 221608720,.tip 225470992,.fork [.tip 212638480,.tip 219375888,.tip 103365184,.tip 103365184,.tip 241924368,.tip 112106256],.fork [.tip 212638480,.tip 108501776,.tip 103490096,.tip 112280112,.tip 245865232,.tip 112106256],.fork [.tip 212638480,.tip 250649360,.tip 137796017,.tip 113597328,.tip 245865232,.tip 246774544],.fork [.tip 212638480,.tip 236157456,.tip 108493328,.tip 108493328,.tip 242178320,.tip 97745424],.tip 103529488,.tip 246774544]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_11_8 : Checked 4 [[3], [11], [8]] [[5], [2], [10]] [0, 1, 4, 6, 7, 9, 12, 13] := ⟨cp3_11_8, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_11_9 := Cert.fork [.tip 221600528,.tip 250116880,.fork [.tip 210852624,.tip 244541712,.tip 246117136,.tip 108354320,.tip 245717776,.tip 246766352],.tip 103521056,.fork [.tip 210991632,.tip 244541712,.tip 250511888,.tip 108487184,.tip 108346128,.tip 108378896],.fork [.tip 115645200,.tip 40847632,.tip 250561040,.tip 108493328,.tip 108346128,.tip 114522640],.tip 103529232,.tip 246840080]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_11_9 : Checked 4 [[3], [11], [9]] [[4], [2], [10]] [0, 1, 5, 6, 7, 8, 12, 13] := ⟨cp3_11_9, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_11_12 := Cert.fork [.tip 110074640,.tip 103783184,.tip 99703568,.tip 103783184,.tip 103783184,.fork [.tip 210852880,.tip 100112656,.tip 103791632,.tip 100108560,.tip 99957776,.tip 111907856],.tip 103783184,.tip 246913808]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_11_12 : Checked 4 [[3], [11], [12]] [[1], [2], [10]] [0, 4, 5, 6, 7, 8, 9, 13] := ⟨cp3_11_12, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_11_13 := Cert.fork [.tip 225667600,.tip 95531536,.tip 95531536,.tip 95531536,.tip 95531536,.tip 95531536,.tip 95533584,.tip 250835472]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_11_13 : Checked 4 [[3], [11], [13]] [[0], [2], [10]] [1, 4, 5, 6, 7, 8, 9, 12] := ⟨cp3_11_13, by decide +kernel⟩
theorem p3_11 : Pass 5 [[3], [11]] [[2], [10]] [0, 1, 4, 5, 6, 7, 8, 9, 12, 13] := by
  apply branch
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact passed p3_11_0
  · exact passed p3_11_1
  · exact passed p3_11_4
  · exact passed p3_11_5
  · exact passed p3_11_6
  · exact passed p3_11_7
  · exact passed p3_11_8
  · exact passed p3_11_9
  · exact passed p3_11_12
  · exact passed p3_11_13
set_option maxRecDepth 4096 in
def cp3_12 := Cert.fork [.tip 107982096,.fork [.tip 32596496,.tip 103629328,.tip 112040992,.tip 112040992,.tip 112040992,.tip 112036384,.tip 96742080,.tip 116364048],.fork [.tip 221538832,.tip 113595072,.fork [.tip 115638800,.tip 95108128,.tip 103777056,.tip 103777056,.tip 103636000,.tip 83206672],.fork [.tip 210981392,.tip 99064352,.tip 112294944,.tip 112294944,.tip 112294944,.tip 246895120],.fork [.tip 115642896,.tip 107254288,.tip 112294944,.tip 112294944,.tip 112294944,.tip 83210768],.fork [.tip 115638800,.tip 103754272,.tip 112290336,.tip 112290336,.tip 112290336,.tip 83206672],.tip 237616433,.tip 91599632],.fork [.tip 221538832,.tip 107506192,.fork [.tip 115640848,.tip 111623200,.tip 103762448,.tip 103762448,.tip 103238160,.tip 246893072],.fork [.tip 246883344,.tip 111501632,.tip 103633728,.tip 105212560,.tip 95429776,.tip 246847760],.tip 238267185,.fork [.tip 246760464,.tip 111623200,.tip 145846944,.tip 103700896,.tip 113611424,.tip 246764560],.tip 147616448,.tip 91599632],.fork [.tip 221538832,.tip 107506192,.fork [.tip 210856464,.tip 99048208,.tip 103762448,.tip 103762448,.tip 99314192,.tip 112151056],.fork [.tip 210860560,.tip 103758608,.tip 103765008,.tip 94851600,.tip 103119632,.tip 97736976],.fork [.tip 115641104,.tip 103758608,.tip 112273984,.tip 103625232,.tip 103119632,.tip 112105744],.fork [.tip 111708944,.tip 103758608,.tip 145648320,.tip 145648320,.tip 103119632,.tip 111768592],.tip 113664960,.tip 91599632],.fork [.tip 221538832,.tip 107702800,.fork [.tip 210860816,.tip 99042320,.tip 103766800,.tip 103766800,.tip 78600976,.tip 112155408],.fork [.tip 36665872,.tip 103754256,.tip 99570704,.tip 94861840,.tip 78469904,.tip 99571984],.fork [.tip 210860816,.tip 103752720,.tip 103773200,.tip 103627536,.tip 103119632,.tip 112163088],.fork [.tip 85031696,.tip 103752720,.tip 113597104,.tip 145648320,.tip 103119632,.tip 111770384],.tip 113664960,.tip 91599632],.fork [.tip 93284880,.tip 107506192,.fork [.tip 210852624,.tip 216570640,.tip 107567888,.tip 107567888,.tip 82402064,.tip 99179280],.fork [.tip 98867984,.tip 107444752,.tip 111899696,.tip 103636032,.tip 103250448,.tip 97745168],.fork [.tip 98867984,.tip 107256592,.tip 112273984,.tip 103620928,.tip 103294096,.tip 112163088],.fork [.tip 94935824,.tip 107256592,.tip 145566400,.tip 103768368,.tip 78353440,.tip 95066896],.tip 113664960,.tip 246774544],.fork [.tip 221543184,.tip 107510544,.fork [.tip 95722256,.tip 98917136,.tip 103778848,.tip 103778848,.tip 94722832,.tip 95853328],.fork [.tip 110328336,.tip 103758608,.tip 113609392,.tip 113609392,.tip 103627536,.tip 114522640],.fork [.tip 95722256,.tip 98867984,.tip 113609392,.tip 113609392,.tip 103627536,.tip 246266640],.fork [.tip 95722256,.tip 98867984,.tip 113609392,.tip 113609392,.tip 103627536,.tip 95853328],.tip 113664960,.tip 95845136],.fork [.tip 110074640,.tip 103635728,.tip 103636000,.fork [.tip 115645200,.tip 103774480,.tip 103774736,.tip 103774736,.tip 103627536,.tip 116562704],.fork [.tip 210852624,.tip 99558416,.tip 103770384,.tip 145834416,.tip 103627536,.tip 111909648],.tip 112279984,.tip 113590976,.tip 116554512],.tip 107973921]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_12 : Checked 5 [[3], [12]] [[1], [10]] [0, 2, 4, 5, 6, 7, 8, 9, 11, 13] := ⟨cp3_12, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp3_13 := Cert.fork [.tip 229919504,.fork [.tip 108374800,.tip 112176160,.tip 112176160,.tip 112176160,.tip 112176160,.tip 112176160,.tip 87521808,.tip 246901520],.fork [.tip 108378640,.tip 87010352,.tip 113601216,.tip 113601216,.tip 104160016,.tip 104160016,.tip 103398704,.tip 103525648],.fork [.tip 108378640,.tip 87010352,.fork [.tip 217268752,.tip 104110352,.tip 113601216,.tip 113601216,.tip 145575056,.tip 116611344],.fork [.tip 110307856,.tip 110188816,.tip 104159760,.tip 111499792,.tip 103131664,.tip 83208720],.fork [.tip 110188816,.tip 111712528,.tip 104155408,.tip 104147472,.tip 103131664,.tip 83208720],.fork [.tip 40337936,.tip 110311952,.tip 105228976,.tip 105228976,.tip 103107856,.tip 87529744],.tip 103398704,.tip 103525648],.fork [.tip 108378640,.tip 111914032,.fork [.tip 40344080,.tip 112141072,.tip 141669009,.tip 238137409,.tip 78996240,.tip 246913552],.fork [.tip 246716688,.tip 104167696,.tip 104294672,.tip 104151824,.tip 103131920,.tip 103263504],.fork [.tip 246760464,.tip 111769872,.tip 111896848,.tip 111754000,.tip 78990096,.tip 83208720],.fork [.tip 110312464,.tip 112142608,.tip 103398160,.tip 103398160,.tip 78228240,.tip 246004752],.tip 103394064,.tip 103525648],.fork [.tip 108378640,.tip 111684544,.fork [.tip 110311952,.tip 93528848,.tip 113595072,.tip 113595072,.tip 111966480,.tip 83212816],.fork [.tip 246716688,.tip 111974672,.tip 145306304,.tip 105228704,.tip 103131920,.tip 103263504],.fork [.tip 246760464,.tip 94935312,.tip 104155408,.tip 104155408,.tip 78998032,.tip 83208720],.fork [.tip 87333136,.tip 93530384,.tip 104213136,.tip 113470017,.tip 87390480,.tip 83184912],.tip 103394064,.tip 103525648],.fork [.tip 108378640,.tip 111914032,.fork [.tip 40344080,.tip 95721744,.tip 103655952,.tip 103655952,.tip 104315424,.tip 116611344],.fork [.tip 110307856,.tip 110188816,.tip 95771152,.tip 111499792,.tip 103131664,.tip 246262288],.fork [.tip 110188816,.tip 111712528,.tip 95766800,.tip 95758864,.tip 103131664,.tip 246262288],.fork [.tip 110312464,.tip 110311952,.tip 103632144,.tip 103632144,.tip 103107856,.tip 87529744],.tip 103378192,.tip 103525648],.fork [.tip 99990032,.tip 113590704,.tip 113595072,.tip 103655952,.tip 103655952,.tip 103655952,.tip 103397904,.tip 87010576],.fork [.tip 103787792,.tip 103791392,.tip 146109088,.tip 238250785,.tip 238250785,.tip 103655952,.tip 95009296,.tip 87010576],.tip 103787792]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p3_13 : Checked 5 [[3], [13]] [[0], [10]] [1, 2, 4, 5, 6, 7, 8, 9, 11, 12] := ⟨cp3_13, by decide +kernel⟩
theorem p3 : Pass 6 [[3]] [[10]] [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 12, 13] := by
  apply branch
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact passed p3_0
  · exact passed p3_1
  · exact passed p3_2
  · exact p3_4
  · exact p3_5
  · exact p3_6
  · exact p3_7
  · exact p3_8
  · exact p3_9
  · exact p3_11
  · exact passed p3_12
  · exact passed p3_13
set_option maxRecDepth 4096 in
def cp4_0 := Cert.fork [.tip 103660816,.tip 104168464,.fork [.tip 87006480,.tip 116484640,.tip 99703568,.tip 99703568,.tip 112171792,.tip 112171792,.tip 104168464,.tip 99853072],.fork [.tip 91470352,.tip 104155920,.tip 104303120,.fork [.tip 238008592,.tip 245840672,.tip 94722832,.tip 237853456,.tip 104303376,.tip 238003216],.fork [.tip 238008592,.tip 242694944,.tip 94722832,.tip 237853456,.tip 104303376,.tip 238003216],.fork [.tip 238008592,.tip 104307216,.tip 116488976,.tip 237845264,.tip 116488720,.tip 238003216],.tip 104303376,.tip 116630288],.fork [.tip 91470352,.tip 104155920,.tip 104303120,.fork [.tip 242571536,.tip 95109648,.tip 104302864,.tip 104303120,.tip 85148176,.tip 242566160],.fork [.tip 116635920,.tip 116482576,.tip 104302864,.tip 104301584,.tip 237797904,.tip 116630544],.fork [.tip 116635920,.tip 104303376,.tip 104302864,.tip 87372736,.tip 116483088,.tip 116630544],.tip 104303376,.tip 116630288],.fork [.tip 91470352,.tip 104155920,.tip 104303120,.fork [.tip 242571536,.tip 237599248,.tip 104302864,.tip 104303120,.tip 86809104,.tip 242566160],.fork [.tip 116635920,.tip 104303376,.tip 104302864,.tip 104301584,.tip 116483088,.tip 116630544],.fork [.tip 116635920,.tip 104303376,.tip 104302864,.tip 87372736,.tip 116483088,.tip 116630544],.tip 104303376,.tip 116630288],.fork [.tip 91470352,.tip 104160304,.tip 104303120,.fork [.tip 116635920,.tip 104303376,.tip 116468240,.tip 116474896,.tip 116483088,.tip 116630544],.fork [.tip 116635920,.tip 104303376,.tip 116468240,.tip 116474896,.tip 116483088,.tip 116630544],.fork [.tip 116635920,.tip 116488720,.tip 87372480,.tip 104302864,.tip 237804048,.tip 116630544],.tip 116485168,.tip 116630288],.fork [.tip 91470352,.tip 104160304,.tip 104303120,.tip 104303120,.tip 104303120,.fork [.tip 242690576,.tip 104307216,.tip 95769280,.tip 104217008,.tip 116431376,.tip 242518544],.tip 87526448,.tip 116630288],.fork [.tip 91470352,.tip 104303120,.tip 99724320,.tip 99724320,.tip 99724320,.tip 99724320,.tip 238373920,.tip 242510352],.tip 116673296]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_0 : Checked 5 [[4], [0]] [[13], [9]] [1, 2, 3, 5, 6, 7, 8, 10, 11, 12] := ⟨cp4_0, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_1 := Cert.fork [.tip 95534113,.fork [.tip 112179984,.tip 112024336,.tip 104168208,.tip 112159248,.tip 104168208,.tip 104168208,.tip 104168208,.tip 242514704],.fork [.tip 99858960,.tip 104163856,.fork [.tip 242694672,.tip 99703312,.tip 112171536,.tip 99832336,.tip 237717776,.tip 99853328],.fork [.tip 242692624,.tip 99832336,.tip 104168464,.tip 99693072,.tip 241775120,.tip 242520592],.fork [.tip 242692624,.tip 112169488,.tip 112169488,.tip 112167184,.tip 99693072,.tip 242520592],.fork [.tip 99858704,.tip 112171536,.tip 112169488,.tip 104168464,.tip 112171536,.tip 99853328],.tip 104163856,.tip 99853072],.fork [.tip 238008848,.tip 108243761,.fork [.tip 100088336,.tip 116480272,.tip 116478480,.tip 116478480,.tip 116476176,.tip 99916304],.fork [.tip 238008592,.tip 78346512,.tip 104302864,.tip 104301584,.tip 237725968,.tip 99916048],.fork [.tip 238008592,.tip 237467920,.tip 104302864,.tip 104301584,.tip 116615440,.tip 99916048],.fork [.tip 100084240,.tip 237451792,.tip 104305168,.tip 104305168,.tip 104307216,.tip 99912208],.fork [.tip 238008592,.tip 104302864,.tip 116617744,.tip 116617744,.tip 104301584,.tip 238003216],.tip 238002960],.fork [.tip 116636176,.fork [.tip 91470096,.tip 91302672,.tip 111905552,.tip 111905552,.tip 91317264,.tip 244413456],.tip 104155920,.fork [.tip 242579728,.tip 78469392,.tip 78592528,.tip 116488720,.tip 116484624,.tip 244414736],.fork [.tip 242579728,.tip 78469392,.tip 78586896,.tip 104303376,.tip 116484624,.tip 244414736],.fork [.tip 99052048,.tip 78586640,.tip 104303376,.tip 116484368,.tip 116482832,.tip 36661776],.fork [.tip 242579728,.tip 78590736,.tip 104303376,.tip 104303376,.tip 237802256,.tip 242521104],.tip 116630288],.fork [.tip 116636176,.fork [.tip 242579728,.tip 111905040,.tip 104160272,.tip 104160272,.tip 111903760,.tip 244413456],.fork [.tip 99048208,.tip 237598992,.tip 116476688,.tip 237594896,.tip 116476688,.tip 36657936],.fork [.tip 242579728,.tip 78215440,.tip 78592528,.tip 116488720,.tip 116476688,.tip 244414736],.fork [.tip 242579728,.tip 78469392,.tip 237336848,.tip 116486928,.tip 116484624,.tip 244414736],.fork [.tip 246364944,.tip 78586640,.tip 104303376,.tip 116484368,.tip 116482832,.tip 244415248],.fork [.tip 242579728,.tip 237450000,.tip 116484416,.tip 114112928,.tip 116429584,.tip 244413456],.tip 116630288],.fork [.tip 116636176,.fork [.tip 249918224,.tip 111905040,.tip 104160272,.tip 104160272,.tip 111903760,.tip 36516624],.fork [.tip 250043152,.tip 237714192,.tip 237599504,.tip 237599504,.tip 237725968,.tip 91527696],.fork [.tip 83081488,.tip 237328656,.tip 116468496,.tip 116483088,.tip 116476176,.tip 242522384],.fork [.tip 83081488,.tip 116472080,.tip 116468496,.tip 116483088,.tip 104302864,.tip 242522384],.fork [.tip 242690576,.tip 237451792,.tip 104303376,.tip 104303376,.tip 104307216,.tip 242518544],.tip 242592561,.tip 116630288],.fork [.tip 116636176,.tip 104160016,.fork [.tip 250051088,.tip 90667536,.tip 116619792,.tip 116619792,.tip 237730320,.tip 242522896],.fork [.tip 242694928,.tip 82278928,.tip 104307472,.tip 116615440,.tip 116619792,.tip 242522896],.fork [.tip 242694928,.tip 237452048,.tip 104307472,.tip 116615440,.tip 104307472,.tip 242522896],.fork [.tip 83081488,.tip 116472080,.tip 242587953,.fork [.tip 245970192,.tip 208057360,.tip 237401104,.tip 242571536],.tip 242575649,.tip 116630544],.fork [.tip 93283344,.tip 104307472,.tip 104307472,.tip 104307472,.tip 116615440,.tip 93287440],.tip 242514704],.fork [.tip 87530768,.tip 104155920,.tip 104155920,.tip 104155920,.tip 97075648,.tip 237874209,.tip 95044032,.tip 116681488],.tip 104309264]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_1 : Checked 5 [[4], [1]] [[12], [9]] [0, 2, 3, 5, 6, 7, 8, 10, 11, 13] := ⟨cp4_1, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_2_0 := Cert.fork [.tip 111917584,.tip 104299536,.tip 104299536,.tip 104299536,.tip 104299536,.tip 104299536,.tip 104299536,.tip 116369936]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_2_0 : Checked 4 [[4], [2], [0]] [[13], [11], [9]] [1, 3, 5, 6, 7, 8, 10, 12] := ⟨cp4_2_0, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_2_1 := Cert.fork [.tip 242711056,.tip 103660304,.tip 95906320,.tip 103660304,.tip 103660304,.tip 103660304,.tip 103660304,.tip 99859216]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_2_1 : Checked 4 [[4], [2], [1]] [[12], [11], [9]] [0, 3, 5, 6, 7, 8, 10, 13] := ⟨cp4_2_1, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_2_3 := Cert.fork [.tip 87005712,.tip 104159792,.fork [.tip 104307984,.tip 83311120,.tip 104168720,.tip 104168720,.tip 100092176,.tip 244398352],.fork [.tip 104307984,.tip 83311120,.tip 104168720,.tip 112177936,.tip 112175376,.tip 99853328],.fork [.tip 104307984,.tip 94877968,.tip 112179728,.tip 112179728,.tip 112175376,.tip 99853328],.fork [.tip 242571792,.tip 83311120,.tip 112179728,.tip 112179728,.tip 112179728,.tip 86464784],.fork [.tip 250436112,.tip 112024080,.tip 104163856,.tip 94976528,.tip 112024080,.tip 40720912],.tip 103778832]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_2_3 : Checked 4 [[4], [2], [3]] [[10], [11], [9]] [0, 1, 5, 6, 7, 8, 12, 13] := ⟨cp4_2_3, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_2_5 := Cert.fork [.tip 91441936,.fork [.tip 91585040,.tip 108230944,.tip 111899152,.tip 91173392,.tip 241920288,.tip 111913744],.fork [.tip 245987856,.tip 111655184,.tip 104311312,.tip 116742416,.tip 104311312,.tip 86989072],.fork [.tip 116632336,.tip 249912080,.fork [.tip 98607888,.tip 232989968,.tip 246096656,.tip 93811984],.fork [.tip 98788368,.tip 232829712,.tip 245920528,.tip 93758224],.tip 116742928,.tip 116632336],.fork [.tip 116632336,.tip 83311376,.fork [.tip 74807312,.tip 232989968,.tip 48710416,.tip 93808656],.fork [.tip 98788368,.tip 74384656,.tip 244794128,.tip 246196240],.tip 104315664,.tip 116632336],.fork [.tip 116632336,.tip 111655184,.fork [.tip 208484624,.tip 82088976,.tip 244618256,.tip 246201104],.fork [.tip 208434192,.tip 203710992,.tip 244654608,.tip 93811728],.tip 112433952,.tip 242579728],.fork [.tip 104311568,.tip 108230944,.tip 116290064,.tip 116339216,.tip 108226848,.tip 104311568],.tip 104162208]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_2_5 : Checked 4 [[4], [2], [5]] [[8], [11], [9]] [0, 1, 3, 6, 7, 10, 12, 13] := ⟨cp4_2_5, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_2_6 := Cert.fork [.tip 103520784,.tip 104311601,.fork [.tip 86989584,.tip 111655184,.tip 104311312,.tip 104311312,.tip 104311312,.tip 93543184],.fork [.tip 242579984,.tip 83187984,.fork [.tip 99566352,.tip 207926544,.tip 246102544,.tip 233325328],.fork [.tip 233341712,.tip 208311568,.tip 104311312,.tip 99566352],.tip 104311312,.tip 242574352],.fork [.tip 116632336,.tip 111655184,.fork [.tip 246375696,.tip 207909648,.tip 104315152,.tip 232067856],.fork [.tip 99386640,.tip 73565456,.tip 108094496,.tip 99526672],.tip 104309776,.tip 242574352],.fork [.tip 242580240,.tip 111655184,.fork [.tip 232043536,.tip 207901712,.tip 216028176,.tip 94860304],.fork [.tip 99509520,.tip 203727376,.tip 81199632,.tip 99562256],.tip 104236192,.tip 246192912],.tip 104229793,.tip 104098720]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_2_6 : Checked 4 [[4], [2], [6]] [[7], [11], [9]] [0, 1, 3, 5, 8, 10, 12, 13] := ⟨cp4_2_6, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_2_7 := Cert.fork [.tip 103520784,.fork [.tip 91704080,.tip 104159504,.tip 104158256,.tip 104153392,.tip 241789216,.tip 111913744],.fork [.tip 86989584,.tip 111655184,.tip 104311312,.tip 104311312,.tip 104311312,.tip 86989584],.fork [.tip 242579984,.tip 83187984,.fork [.tip 208618256,.tip 90387728,.tip 95107600,.tip 233325328],.fork [.tip 233341712,.tip 90395920,.tip 246240272,.tip 233325328],.tip 104311312,.tip 116632336],.fork [.tip 116632336,.tip 111655184,.fork [.tip 204170512,.tip 70195472,.tip 246358800,.tip 44791056],.fork [.tip 227586576,.tip 70193680,.tip 246321680,.tip 91140880],.fork [.tip 98771728,.tip 116746256,.tip 93614864,.tip 242661648],.tip 116632336],.fork [.tip 242580240,.tip 111655184,.fork [.tip 76457232,.tip 70195984,.tip 246380560,.tip 82600464],.fork [.tip 98723088,.tip 98789648,.tip 99432464,.tip 233202192],.tip 104236192,.tip 242580240],.fork [.tip 104311568,.tip 237594912,.tip 242576433,.tip 242576433,.tip 237594912,.tip 104311568],.tip 104098720]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_2_7 : Checked 4 [[4], [2], [7]] [[6], [11], [9]] [0, 1, 3, 5, 8, 10, 12, 13] := ⟨cp4_2_7, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_2_8 := Cert.fork [.tip 103520784,.fork [.tip 91704080,.tip 250294576,.tip 241785632,.tip 104159504,.tip 250120496,.tip 111911952],.fork [.tip 246110992,.tip 83311376,.tip 116742928,.tip 116742928,.tip 116742928,.tip 85154064],.fork [.tip 104307984,.tip 83307024,.fork [.tip 246375184,.tip 211202832,.tip 91173648,.tip 97845776],.fork [.tip 246187280,.tip 208450832,.tip 116742928,.tip 178275088],.tip 116737040,.tip 116630544],.fork [.tip 104307984,.tip 83307024,.fork [.tip 246374928,.tip 216577296,.tip 49226512,.tip 244673040],.fork [.tip 84955664,.tip 233354512,.tip 49050128,.tip 45052432],.tip 104311312,.tip 116630544],.fork [.tip 104307984,.tip 111655184,.fork [.tip 74803472,.tip 82088976,.tip 244618256,.tip 244676880],.fork [.tip 246321680,.tip 73474832,.tip 244658704,.tip 93229584],.tip 104106400,.tip 242522384],.fork [.tip 104311568,.tip 36122928,.tip 112356016,.tip 112356016,.tip 110179488,.tip 104309776],.tip 87452608]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_2_8 : Checked 4 [[4], [2], [8]] [[5], [11], [9]] [0, 1, 3, 6, 7, 10, 12, 13] := ⟨cp4_2_8, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_2_10 := Cert.fork [.tip 103520784,.tip 104159792,.fork [.tip 104307984,.tip 83311120,.tip 112275760,.tip 112275760,.tip 116869392,.tip 244398352],.fork [.tip 104307984,.tip 83311120,.tip 104313616,.tip 112284304,.tip 104311056,.tip 116630544],.fork [.tip 104307984,.tip 111655184,.tip 104315408,.tip 104315408,.tip 104311056,.tip 116630544],.fork [.tip 242571792,.tip 83311120,.tip 104315408,.tip 104315408,.tip 104315408,.tip 86464784],.fork [.tip 104315408,.tip 112429376,.tip 104231584,.tip 104151568,.tip 114182560,.tip 116693520],.tip 104096416]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_2_10 : Checked 4 [[4], [2], [10]] [[3], [11], [9]] [0, 1, 5, 6, 7, 8, 12, 13] := ⟨cp4_2_10, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_2_12 := Cert.fork [.tip 242699024,.tip 104155920,.tip 104155920,.tip 104219313,.tip 104219313,.tip 104219313,.tip 113926833,.tip 108243728]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_2_12 : Checked 4 [[4], [2], [12]] [[1], [11], [9]] [0, 3, 5, 6, 7, 8, 10, 13] := ⟨cp4_2_12, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_2_13 := Cert.fork [.tip 104160528,.tip 103305904,.fork [.tip 83081488,.tip 104302864,.tip 116472336,.tip 116611344,.tip 104301584,.tip 104307984],.fork [.tip 83081488,.tip 104302864,.tip 104302864,.tip 108346144,.tip 111516960,.tip 104307984],.fork [.tip 83081488,.tip 104302864,.tip 104302864,.tip 108345888,.tip 78887456,.tip 104307984],.fork [.tip 111648016,.tip 116468240,.tip 104302864,.tip 116472080,.tip 116474896,.tip 104307984],.fork [.tip 249920272,.tip 116472080,.tip 104301584,.tip 87399712,.tip 112437536,.tip 242580240],.tip 104311312]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_2_13 : Checked 4 [[4], [2], [13]] [[0], [11], [9]] [1, 3, 5, 6, 7, 8, 10, 12] := ⟨cp4_2_13, by decide +kernel⟩
theorem p4_2 : Pass 5 [[4], [2]] [[11], [9]] [0, 1, 3, 5, 6, 7, 8, 10, 12, 13] := by
  apply branch
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact passed p4_2_0
  · exact passed p4_2_1
  · exact passed p4_2_3
  · exact passed p4_2_5
  · exact passed p4_2_6
  · exact passed p4_2_7
  · exact passed p4_2_8
  · exact passed p4_2_10
  · exact passed p4_2_12
  · exact passed p4_2_13
set_option maxRecDepth 4096 in
def cp4_3_0 := Cert.tip 95787809
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_3_0 : Checked 4 [[4], [3], [0]] [[13], [10], [9]] [1, 2, 5, 6, 7, 8, 11, 12] := ⟨cp4_3_0, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_3_1 := Cert.fork [.tip 108493328,.tip 112286240,.fork [.tip 250821136,.tip 107977232,.tip 107977232,.tip 107977232,.tip 234047760,.tip 108493840],.fork [.tip 116889872,.tip 234043920,.tip 112426000,.tip 112426000,.tip 234047760,.tip 108493840],.fork [.tip 116889872,.tip 234039824,.tip 112426000,.tip 112426000,.tip 233916688,.tip 108493840],.fork [.tip 250817040,.tip 241523216,.tip 233916688,.tip 107973136,.tip 107977232,.tip 250579472],.fork [.tip 116889872,.tip 107977232,.tip 107972880,.tip 107972880,.tip 107977232,.tip 250382608],.tip 112442128]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_3_1 : Checked 4 [[4], [3], [1]] [[12], [10], [9]] [0, 2, 5, 6, 7, 8, 11, 13] := ⟨cp4_3_1, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_3_2 := Cert.fork [.tip 111778832,.tip 103635488,.fork [.tip 83335952,.tip 250041360,.tip 112295184,.tip 99955728,.tip 100092176,.tip 242039056],.fork [.tip 250837520,.tip 100088336,.tip 100090640,.tip 250159888,.tip 103786768,.tip 250837520],.fork [.tip 250837520,.tip 249911824,.tip 112295184,.tip 103791120,.tip 245930512,.tip 100113168],.fork [.tip 242047504,.tip 212554768,.tip 99965456,.tip 86463504,.tip 99916304,.tip 86464784],.tip 86991408,.tip 112294928]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_3_2 : Checked 4 [[4], [3], [2]] [[11], [10], [9]] [0, 1, 5, 6, 7, 8, 12, 13] := ⟨cp4_3_2, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_3_5 := Cert.fork [.tip 111778320,.tip 112286736,.fork [.tip 83194640,.tip 83047440,.tip 108354576,.tip 91436048,.tip 91261200,.tip 237974288],.fork [.tip 250706704,.tip 245864720,.tip 250700560,.tip 237839120,.tip 112442384,.tip 250706704],.fork [.tip 250706704,.tip 245864720,.tip 108497680,.tip 237844752,.tip 108495888,.tip 250706704],.fork [.tip 237847056,.tip 241652752,.tip 108497424,.tip 250696720,.tip 237541904,.tip 95101456],.fork [.tip 83331856,.tip 237971984,.tip 108095760,.tip 112429840,.tip 237848848,.tip 108497680],.tip 112288672]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_3_5 : Checked 4 [[4], [3], [5]] [[8], [10], [9]] [0, 1, 2, 6, 7, 11, 12, 13] := ⟨cp4_3_5, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_3_6 := Cert.fork [.tip 111778320,.tip 112286736,.fork [.tip 103262992,.tip 83049232,.tip 108354576,.tip 108354576,.tip 91448336,.tip 91318544],.fork [.tip 103267344,.tip 99042320,.tip 112442384,.tip 112442384,.tip 250706448,.tip 112442384],.fork [.tip 103267344,.tip 237970448,.tip 112442384,.tip 112442384,.tip 237802256,.tip 112442384],.fork [.tip 237853200,.tip 83049232,.tip 108497424,.tip 108497424,.tip 242041872,.tip 246237456],.fork [.tip 103267344,.tip 241523216,.tip 108094480,.tip 112429840,.tip 108091920,.tip 112442384],.tip 112225185]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_3_6 : Checked 4 [[4], [3], [6]] [[7], [10], [9]] [0, 1, 2, 5, 8, 11, 12, 13] := ⟨cp4_3_6, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_3_7 := Cert.fork [.tip 111778320,.tip 112286736,.fork [.tip 103265040,.tip 83049232,.tip 108354576,.tip 108354576,.tip 91448336,.tip 91304720],.fork [.tip 103267344,.tip 241648656,.tip 112442384,.tip 112442384,.tip 250823184,.tip 112442384],.fork [.tip 103267344,.tip 83043344,.tip 112442384,.tip 112442384,.tip 250647312,.tip 108495888],.fork [.tip 83331600,.tip 245864720,.tip 108497424,.tip 108497424,.tip 250692624,.tip 245971472],.fork [.tip 103267344,.tip 241662480,.tip 112428048,.tip 112427536,.tip 108231184,.tip 112442384],.tip 101608353]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_3_7 : Checked 4 [[4], [3], [7]] [[6], [10], [9]] [0, 1, 2, 5, 8, 11, 12, 13] := ⟨cp4_3_7, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_3_8 := Cert.fork [.tip 111778320,.tip 112286736,.fork [.tip 83325712,.tip 241660944,.tip 246127376,.tip 242168848,.tip 91261200,.tip 242168592],.fork [.tip 83331600,.tip 245864720,.tip 108495632,.tip 237445904,.tip 112442384,.tip 108497424],.fork [.tip 103267344,.tip 245864720,.tip 112442384,.tip 108497168,.tip 108495888,.tip 108495888],.fork [.tip 83335952,.tip 241652752,.tip 108501776,.tip 250835984,.tip 241998352,.tip 108493072],.fork [.tip 83335952,.tip 112277824,.tip 108226832,.tip 112433936,.tip 108226832,.tip 108501776],.tip 112227233]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_3_8 : Checked 4 [[4], [3], [8]] [[5], [10], [9]] [0, 1, 2, 6, 7, 11, 12, 13] := ⟨cp4_3_8, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_3_11 := Cert.fork [.tip 111778832,.tip 103381776,.fork [.tip 83335952,.tip 212816912,.tip 112442128,.tip 250426384,.tip 99567888,.tip 242039056],.fork [.tip 250837520,.tip 249920016,.tip 233337616,.tip 233337616,.tip 246376720,.tip 250837520],.fork [.tip 83335696,.tip 212687376,.tip 112441872,.tip 112352144,.tip 94935568,.tip 112442384],.fork [.tip 250837520,.tip 212816912,.tip 108493328,.tip 229069840,.tip 99392016,.tip 229071120],.tip 112294672,.fork [.tip 95114000,.tip 108165392,.tip 112431888,.tip 112428048,.tip 116759072,.tip 95111440]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_3_11 : Checked 4 [[4], [3], [11]] [[2], [10], [9]] [0, 1, 5, 6, 7, 8, 12, 13] := ⟨cp4_3_11, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_3_12 := Cert.fork [.tip 87276048,.fork [.tip 83196688,.tip 91447824,.tip 91449616,.tip 91449616,.tip 91449616,.tip 237799696],.fork [.tip 250821136,.tip 217006608,.tip 112433680,.tip 112433680,.tip 108231184,.tip 79011104],.fork [.tip 83335440,.tip 108214800,.fork [.tip 82351120,.tip 202056464,.tip 76055312,.tip 241763344],.fork [.tip 245602832,.tip 86278928,.tip 81953552,.tip 241768720],.tip 112433680,.tip 79011104],.fork [.tip 83335440,.tip 108215056,.fork [.tip 242037776,.tip 208347920,.tip 242039312,.tip 250832912],.tip 112339376,.tip 112433936,.tip 79011104],.fork [.tip 83335440,.tip 112433936,.tip 112429328,.tip 138783650,.tip 112433936,.tip 111779104],.tip 112356016,.tip 86879264]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_3_12 : Checked 4 [[4], [3], [12]] [[1], [10], [9]] [0, 2, 5, 6, 7, 8, 11, 13] := ⟨cp4_3_12, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_3_13 := Cert.fork [.tip 112286992,.tip 103305904,.tip 101274288,.tip 101337776,.tip 95771680,.tip 95771680,.tip 95140897,.tip 95005728]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_3_13 : Checked 4 [[4], [3], [13]] [[0], [10], [9]] [1, 2, 5, 6, 7, 8, 11, 12] := ⟨cp4_3_13, by decide +kernel⟩
theorem p4_3 : Pass 5 [[4], [3]] [[10], [9]] [0, 1, 2, 5, 6, 7, 8, 11, 12, 13] := by
  apply branch
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact passed p4_3_0
  · exact passed p4_3_1
  · exact passed p4_3_2
  · exact passed p4_3_5
  · exact passed p4_3_6
  · exact passed p4_3_7
  · exact passed p4_3_8
  · exact passed p4_3_11
  · exact passed p4_3_12
  · exact passed p4_3_13
set_option maxRecDepth 4096 in
def cp4_5_0 := Cert.fork [.tip 234199568,.tip 95001376,.tip 95509280,.fork [.tip 234199312,.tip 116361488,.tip 103250976,.tip 107830304,.tip 229352480,.tip 116370448],.fork [.tip 234199312,.tip 116361488,.tip 82664480,.tip 107830304,.tip 107979808,.tip 116370448],.fork [.tip 234199312,.tip 233912848,.tip 95648800,.tip 107822112,.tip 116365840,.tip 234195216],.fork [.tip 246651152,.tip 116361488,.tip 95649056,.tip 107981088,.tip 95649056,.tip 234200080],.tip 116370448]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_5_0 : Checked 4 [[4], [5], [0]] [[13], [8], [9]] [1, 2, 3, 6, 7, 10, 11, 12] := ⟨cp4_5_0, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_5_1 := Cert.fork [.tip 250563600,.tip 95771184,.fork [.tip 250452496,.tip 112287008,.tip 112287008,.tip 112287008,.tip 103524640,.tip 250452496],.fork [.tip 250452240,.tip 246126880,.tip 112278816,.tip 112436256,.tip 246122784,.tip 250452240],.fork [.tip 250452240,.tip 83335456,.tip 112278816,.tip 112436256,.tip 112442400,.tip 250452240],.fork [.tip 229845520,.tip 103260960,.tip 95788320,.tip 95788320,.tip 112436000,.tip 229714448],.fork [.tip 229850128,.tip 112277792,.tip 95788064,.tip 95788064,.tip 95781920,.tip 250453008],.tip 100101136]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_5_1 : Checked 4 [[4], [5], [1]] [[12], [8], [9]] [0, 2, 3, 6, 7, 10, 11, 13] := ⟨cp4_5_1, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_5_2 := Cert.fork [.tip 87387184,.tip 111770161,.tip 112036384,.fork [.tip 246381584,.tip 78732320,.fork [.tip 78291984,.tip 82359568,.tip 229066768,.tip 89588752],.fork [.tip 69940496,.tip 208188688,.tip 233374736,.tip 237680912],.tip 103519264,.tip 99584272],.fork [.tip 246381584,.tip 78879264,.tip 112040480,.fork [.tip 237188368,.tip 90748176,.tip 229327888,.tip 89463056],.tip 95656480,.tip 99584272],.fork [.tip 233921040,.tip 112012320,.tip 116881936,.tip 250566928,.tip 250427920,.tip 237721872],.fork [.tip 95648784,.tip 112040224,.tip 112040992,.tip 229194000,.tip 116345104,.tip 95648784],.tip 112034720]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_5_2 : Checked 4 [[4], [5], [2]] [[11], [8], [9]] [0, 1, 3, 6, 7, 10, 12, 13] := ⟨cp4_5_2, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_5_3 := Cert.fork [.tip 87387184,.tip 111766576,.fork [.tip 99840784,.tip 112281888,.tip 112020528,.tip 116734224,.tip 112280608,.tip 242168592],.fork [.tip 116751120,.tip 116889872,.tip 112036160,.tip 112437536,.tip 116885776,.tip 116751120],.fork [.tip 116751120,.tip 116889872,.tip 112441888,.fork [.tip 86422288,.tip 232858896,.tip 229180688,.tip 86315792],.tip 116885776,.tip 116751120],.fork [.tip 99836432,.tip 116865552,.tip 112038304,.tip 116734224,.tip 112280608,.tip 242164240],.fork [.tip 246512400,.tip 246096672,.tip 112041249,.tip 112041249,.tip 116736800,.tip 103770384],.tip 112034720]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_5_3 : Checked 4 [[4], [5], [3]] [[10], [8], [9]] [0, 1, 2, 6, 7, 11, 12, 13] := ⟨cp4_5_3, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_5_6 := Cert.fork [.tip 87395120,.tip 111774512,.fork [.tip 116886032,.tip 111778352,.tip 111778609,.tip 103437200,.tip 87071280,.tip 250693904],.fork [.tip 116884256,.tip 116889872,.tip 103361344,.tip 112286000,.tip 116885776,.tip 245859104],.fork [.tip 116888352,.tip 116889872,.tip 112274240,.tip 116863760,.tip 116885776,.tip 245863200],.fork [.tip 112147504,.tip 111512384,.fork [.tip 80651280,.tip 26653712,.tip 82474000,.tip 97936400],.fork [.tip 73823504,.tip 164672784,.tip 107635728,.tip 178467600],.tip 112235424,.tip 116885776],.fork [.tip 87390512,.tip 112274240,.tip 103120032,.fork [.tip 237197584,.tip 90342416,.tip 86410256,.tip 108222736],.tip 112288928,.tip 116758800],.tip 112225184]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_5_6 : Checked 4 [[4], [5], [6]] [[7], [8], [9]] [0, 1, 2, 3, 10, 11, 12, 13] := ⟨cp4_5_6, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_5_7 := Cert.fork [.fork [.tip 221457168,.tip 90933520,.tip 111888656,.tip 103586096,.tip 111893520,.tip 90802960],.fork [.tip 246503952,.tip 250321184,.tip 103119920,.tip 87129136,.tip 87122992,.tip 246503696],.fork [.tip 116886032,.tip 116861712,.tip 111778608,.tip 112284560,.tip 116738832,.tip 250693904],.fork [.tip 116735008,.tip 116889872,.tip 112286512,.tip 103512368,.tip 116885776,.tip 112280624],.fork [.tip 82993952,.tip 116889872,.tip 112278336,.tip 116863760,.tip 116885776,.tip 250766112],.fork [.tip 93535280,.tip 116861712,.fork [.tip 69629200,.tip 47612432,.tip 160334352,.tip 108180240],.fork [.tip 237139216,.tip 47596048,.tip 168968720,.tip 108180240],.tip 112235424,.tip 116885776],.fork [.tip 116738336,.tip 246126880,.tip 103119264,.tip 78586928,.tip 112288928,.tip 116758800],.fork [.tip 246622992,.tip 116472336,.tip 103050144,.tip 87370544,.tip 111914016,.tip 116755216]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_5_7 : Checked 4 [[4], [5], [7]] [[6], [8], [9]] [0, 1, 2, 3, 10, 11, 12, 13] := ⟨cp4_5_7, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_5_10 := Cert.fork [.fork [.tip 90806544,.tip 111893520,.tip 87399729,.tip 111891472,.tip 111893520,.tip 90802448],.fork [.tip 103504656,.tip 250290976,.tip 111909648,.tip 111909648,.tip 111778864,.tip 246496016],.fork [.tip 237728528,.tip 116865808,.tip 112284080,.tip 250427664,.tip 107710768,.tip 91173648],.fork [.tip 95783568,.tip 116889872,.fork [.tip 156537616,.tip 227951376,.tip 46678800,.tip 206082832],.tip 116863504,.tip 116885776,.tip 79150112],.fork [.tip 95783568,.tip 116889872,.fork [.tip 156537872,.tip 219562512,.tip 216576528,.tip 206083088],.tip 116863504,.tip 116885776,.tip 79150112],.fork [.tip 116890384,.tip 95127856,.fork [.tip 160871440,.tip 46679056,.tip 68437008,.tip 206459920],.tip 250427664,.tip 250427920,.tip 250837264],.fork [.tip 116759312,.tip 91700000,.fork [.tip 227980304,.tip 242160656,.tip 228873232,.tip 242160656],.fork [.tip 30061584,.tip 82228240,.tip 151557136,.tip 233513744],.tip 147876272,.tip 246496016],.fork [.tip 246626832,.tip 250565664,.tip 114186688,.tip 111778624,.tip 245856800,.tip 116759056]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_5_10 : Checked 4 [[4], [5], [10]] [[3], [8], [9]] [0, 1, 2, 6, 7, 11, 12, 13] := ⟨cp4_5_10, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_5_11 := Cert.fork [.fork [.tip 87267600,.tip 91306768,.tip 95922464,.tip 95922464,.tip 111909648,.tip 245996560],.tip 111774512,.fork [.tip 250829584,.tip 95119648,.tip 112284080,.tip 116734224,.tip 94722848,.tip 241924368],.fork [.tip 95921184,.tip 78728000,.fork [.tip 82748432,.tip 42644240,.tip 103240464,.tip 182469648],.fork [.tip 233218832,.tip 22311696,.tip 107516688,.tip 178463248],.tip 94868512,.tip 116885776],.fork [.tip 116693536,.tip 111512384,.fork [.tip 78291984,.tip 219591696,.tip 90767888,.tip 182490128],.fork [.tip 237188368,.tip 90748176,.tip 220234256,.tip 237680912],.tip 94870048,.tip 116885776],.fork [.tip 250837520,.tip 78734144,.fork [.tip 224703760,.tip 224703504,.tip 68449296,.tip 228808976],.tip 116873488,.tip 116734480,.tip 242178320],.fork [.tip 116759568,.tip 95050640,.tip 103693728,.tip 111753488,.tip 97024912,.tip 116759568],.fork [.tip 246651152,.tip 95926816,.tip 95922464,.tip 86883616,.tip 116734496,.tip 94743584]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_5_11 : Checked 4 [[4], [5], [11]] [[2], [8], [9]] [0, 1, 3, 6, 7, 10, 12, 13] := ⟨cp4_5_11, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_5_12 := Cert.fork [.tip 246107152,.fork [.tip 217142032,.tip 86989872,.tip 111770160,.tip 111770160,.tip 86989872,.tip 108090128],.fork [.tip 246626832,.tip 111909424,.tip 112284080,.tip 112284080,.tip 94878496,.tip 116759056],.fork [.tip 116758800,.tip 100084000,.fork [.tip 216679440,.tip 237438224,.tip 237306896,.tip 183174160],.fork [.tip 69949712,.tip 201884432,.tip 108075024,.tip 89610512],.tip 103451056,.tip 116758800],.fork [.tip 116758800,.tip 99965216,.tip 103696800,.fork [.tip 74396432,.tip 90199312,.tip 220398608,.tip 178467600],.tip 94874144,.tip 116758800],.fork [.tip 116754960,.tip 91711776,.tip 95140641,.tip 95140641,.tip 95140640,.tip 246491664],.fork [.tip 246627344,.tip 95127856,.tip 97402272,.tip 97402272,.tip 113865632,.tip 116759568],.tip 86879280]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_5_12 : Checked 4 [[4], [5], [12]] [[1], [8], [9]] [0, 2, 3, 6, 7, 10, 11, 13] := ⟨cp4_5_12, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_5_13 := Cert.fork [.tip 112228896,.tip 87052976,.tip 103305904,.fork [.tip 116758800,.tip 95927072,.tip 95771680,.tip 111500320,.tip 79149856,.tip 94743584],.fork [.tip 116758800,.tip 111917856,.tip 95771680,.tip 95763488,.tip 111917856,.tip 79006240],.fork [.tip 116758800,.tip 112015888,.tip 111641376,.tip 87524128,.tip 78232864,.tip 116754704],.fork [.tip 95005744,.tip 95009584,.tip 91568928,.tip 95140640,.tip 94977312,.tip 94719008],.tip 95005728]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_5_13 : Checked 4 [[4], [5], [13]] [[0], [8], [9]] [1, 2, 3, 6, 7, 10, 11, 12] := ⟨cp4_5_13, by decide +kernel⟩
theorem p4_5 : Pass 5 [[4], [5]] [[8], [9]] [0, 1, 2, 3, 6, 7, 10, 11, 12, 13] := by
  apply branch
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact passed p4_5_0
  · exact passed p4_5_1
  · exact passed p4_5_2
  · exact passed p4_5_3
  · exact passed p4_5_6
  · exact passed p4_5_7
  · exact passed p4_5_10
  · exact passed p4_5_11
  · exact passed p4_5_12
  · exact passed p4_5_13
set_option maxRecDepth 4096 in
def cp4_6_0 := Cert.fork [.tip 230140944,.tip 95771184,.fork [.tip 112179472,.tip 112411664,.tip 95635984,.tip 95635984,.tip 95639824,.tip 246630672],.fork [.tip 112175376,.tip 112411152,.tip 229993488,.tip 229993488,.tip 95633936,.tip 99977488],.fork [.tip 100083984,.tip 229999120,.tip 229993488,.tip 229993488,.tip 95494672,.tip 99977488],.fork [.tip 100083984,.tip 112411664,.tip 229993488,.tip 229993488,.tip 95639824,.tip 99977488],.fork [.tip 100083984,.tip 229993488,.tip 112034320,.tip 112034320,.tip 112034832,.tip 99977488],.tip 87392816]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_6_0 : Checked 4 [[4], [6], [0]] [[13], [7], [9]] [1, 2, 3, 5, 8, 10, 11, 12] := ⟨cp4_6_0, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_6_1 := Cert.fork [.tip 250563600,.tip 95771440,.fork [.tip 250444304,.tip 95771936,.tip 91706144,.tip 250254112,.tip 250164000,.tip 250444304],.fork [.tip 250440720,.tip 95763744,.tip 229587472,.tip 111911968,.tip 111913248,.tip 229480720],.fork [.tip 250440720,.tip 111651360,.tip 98906896,.tip 95921184,.tip 95922720,.tip 250440720],.fork [.tip 250440720,.tip 95763744,.tip 87071921,.tip 95922464,.fork [.tip 76972816,.tip 168981008,.tip 103183632,.tip 86410000],.tip 229476624],.fork [.tip 250440720,.tip 233911344,.tip 112273953,.fork [.tip 86029328,.tip 95504400,.tip 103486480,.tip 86029328],.tip 86405808,.tip 116878352],.tip 87055152]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_6_1 : Checked 4 [[4], [6], [1]] [[12], [7], [9]] [0, 2, 3, 5, 8, 10, 11, 13] := ⟨cp4_6_1, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_6_2 := Cert.fork [.tip 87387184,.tip 112024096,.fork [.tip 250444304,.tip 78731552,.tip 112036384,.tip 112036384,.tip 95509024,.tip 250444304],.fork [.tip 250444304,.tip 78731552,.fork [.tip 237715984,.tip 250393872,.tip 250561552,.tip 95109648],.fork [.tip 237715984,.tip 220627984,.tip 229016592,.tip 95109648],.tip 112036384,.tip 250439952],.fork [.tip 116878096,.tip 94738720,.fork [.tip 99693328,.tip 250553616,.tip 233124880,.tip 94794768],.fork [.tip 229610256,.tip 69633040,.tip 229016592,.tip 229552912],.tip 112034848,.tip 250439952],.fork [.tip 250444304,.tip 94738720,.fork [.tip 237720848,.tip 74130704,.tip 233519120,.tip 95110416],.fork [.tip 229607952,.tip 250546192,.tip 116880656,.tip 229459216],.tip 112036128,.tip 229456400],.fork [.tip 250444816,.tip 233126416,.tip 112038816,.tip 95582624,.tip 112092048,.tip 95652112],.tip 112034720]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_6_2 : Checked 4 [[4], [6], [2]] [[11], [7], [9]] [0, 1, 3, 5, 8, 10, 12, 13] := ⟨cp4_6_2, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_6_3 := Cert.fork [.tip 115956496,.fork [.tip 87276064,.tip 111917600,.tip 91702304,.tip 91706400,.tip 91703584,.tip 116879888],.fork [.tip 246379280,.tip 111753760,.tip 112020528,.tip 112020528,.tip 111887392,.tip 246379280],.fork [.tip 111508768,.tip 246364688,.tip 112036160,.tip 112437536,.tip 95503504,.tip 95455888],.fork [.tip 111508768,.tip 246362896,.tip 112036160,.fork [.tip 250557216,.tip 203502352,.tip 246376720,.tip 227836688],.tip 112034960,.tip 79006272],.fork [.tip 116751120,.tip 112040256,.tip 112167457,.tip 112040864,.tip 112036496,.tip 116751120],.fork [.tip 116879888,.tip 116736800,.tip 111960384,.tip 111960464,.tip 116736800,.tip 246638864],.tip 112034720]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_6_3 : Checked 4 [[4], [6], [3]] [[10], [7], [9]] [0, 1, 2, 5, 8, 11, 12, 13] := ⟨cp4_6_3, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_6_5 := Cert.fork [.tip 87395120,.tip 111774513,.fork [.tip 116742944,.tip 111774512,.tip 111774512,.tip 111774512,.tip 87122992,.tip 87128624],.fork [.tip 116874000,.tip 111496256,.tip 112282416,.tip 103377200,.tip 87251856,.tip 116874000],.fork [.tip 111879216,.tip 111516224,.tip 112274240,.tip 116863776,.tip 116339488,.tip 116734736],.fork [.tip 112295232,.tip 111512480,.tip 87245360,.fork [.tip 73618464,.tip 232948752,.tip 231760912,.tip 111367200],.tip 112288928,.tip 112295232],.fork [.tip 112236848,.tip 111514528,.tip 250373152,.tip 116876064,.tip 101869984,.tip 116754704],.tip 112288672]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_6_5 : Checked 4 [[4], [6], [5]] [[8], [7], [9]] [0, 1, 2, 3, 10, 11, 12, 13] := ⟨cp4_6_5, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_6_8 := Cert.fork [.fork [.tip 220932368,.tip 115952656,.tip 115952656,.tip 115952656,.tip 220825872,.tip 250169616],.fork [.tip 116754960,.tip 250174240,.tip 87108400,.tip 103586096,.tip 250174240,.tip 111772720],.fork [.tip 87243312,.tip 111496256,.tip 111772208,.tip 111772208,.tip 111772720,.tip 87071280],.fork [.tip 116869648,.tip 78220096,.tip 112281920,.tip 103364912,.tip 87128720,.tip 116869648],.fork [.tip 86975536,.tip 78740032,.tip 103686544,.tip 250295056,.tip 78223936,.tip 78990128],.fork [.tip 116738336,.tip 111512385,.fork [.tip 74405152,.tip 90350096,.tip 245916176,.tip 74405920],.tip 103766320,.fork [.tip 69629200,.tip 214868496,.tip 160317968,.tip 103330576],.tip 87399744],.fork [.tip 112236848,.tip 86875185,.tip 85147952,.tip 86464816,.tip 112232864,.tip 246495504],.fork [.tip 87393328,.tip 112286224,.tip 103053728,.tip 111773984,.tip 112286224,.tip 246499600]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_6_8 : Checked 4 [[4], [6], [8]] [[5], [7], [9]] [0, 1, 2, 3, 10, 11, 12, 13] := ⟨cp4_6_8, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_6_10 := Cert.fork [.fork [.tip 220932368,.tip 220824592,.tip 115952656,.tip 115952656,.tip 115952656,.tip 250169616],.fork [.tip 246504208,.tip 250168096,.tip 111776816,.tip 111774000,.tip 250168096,.tip 116742928],.fork [.tip 116880144,.tip 220764960,.tip 111776304,.fork [.tip 48318496,.tip 249784336,.tip 250525712,.tip 89421856],.tip 111774000,.tip 116880144],.fork [.fork [.tip 246632976,.tip 203457808,.tip 73437712,.tip 250233360],.tip 250036752,.fork [.tip 250500112,.tip 74073104,.tip 90850320,.tip 227955728],.fork [.tip 208476448,.tip 86197520,.tip 91177488,.tip 250389520],.tip 112280720,.tip 78490688],.fork [.tip 95783568,.tip 95503504,.fork [.tip 202441504,.tip 249889808,.tip 116859920,.tip 182493984],.tip 78856512,.fork [.tip 156656400,.tip 81961744,.tip 202789648,.tip 214590224],.tip 95783488],.fork [.tip 111917856,.tip 95127856,.fork [.tip 250565904,.tip 228795664,.tip 116881680,.tip 89618464],.tip 95000880,.tip 112363936,.tip 111917856],.fork [.tip 112236848,.tip 87001392,.tip 86987824,.tip 112278432,.tip 86850608,.tip 116734736],.tip 114119360]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_6_10 : Checked 4 [[4], [6], [10]] [[3], [7], [9]] [0, 1, 2, 5, 8, 11, 12, 13] := ⟨cp4_6_10, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_6_11 := Cert.fork [.tip 87398961,.fork [.tip 103635984,.tip 107713584,.tip 87249968,.tip 111778352,.tip 87071792,.tip 246242320],.fork [.tip 246373136,.tip 98912544,.fork [.tip 81019664,.tip 228795664,.tip 116881680,.tip 219431696],.fork [.tip 225198864,.tip 249784336,.tip 232198672,.tip 219431696],.tip 94722592,.tip 246373136],.fork [.tip 116750864,.tip 111512128,.fork [.tip 246381072,.tip 249771280,.tip 250037264,.tip 242172432],.fork [.tip 246381072,.tip 76973072,.tip 80380944,.tip 242172432],.tip 112284848,.tip 116746512],.fork [.tip 95921184,.fork [.tip 47469584,.tip 249992464,.tip 116864016,.tip 81048592],.fork [.tip 228872976,.tip 95783456,.tip 111253536,.tip 242037520],.fork [.tip 99373840,.tip 76973072,.tip 80380944,.tip 242135824],.fork [.tip 211198480,.tip 246493712,.tip 116754704,.tip 240433424],.tip 116746512],.fork [.tip 246381072,.tip 111515968,.fork [.tip 82485776,.tip 74130704,.tip 250566928,.tip 233349648],.fork [.tip 246235664,.tip 208474896,.tip 182604560,.tip 227959312],.tip 94719040,.tip 94861840],.fork [.tip 116751376,.tip 86989874,.tip 113351586,.fork [.tip 72135696,.tip 220349200,.tip 224424976,.tip 68580368],.tip 153782720,.tip 103778576],.tip 109941665]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_6_11 : Checked 4 [[4], [6], [11]] [[2], [7], [9]] [0, 1, 3, 5, 8, 10, 12, 13] := ⟨cp4_6_11, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_6_12 := Cert.fork [.tip 87392816,.fork [.tip 116747280,.tip 99130144,.tip 112279872,.tip 103432592,.tip 94853920,.tip 116747280],.fork [.tip 246258192,.tip 112295233,.tip 100094752,.tip 100094752,.tip 250311456,.tip 246258192],.fork [.tip 116747280,.fork [.tip 152327440,.tip 217007120,.tip 217006608,.tip 68437008],.tip 112288816,.tip 94872608,.tip 154047424,.tip 116747280],.fork [.tip 116747280,.tip 95134752,.tip 98906896,.tip 78357536,.fork [.tip 227824912,.tip 107819792,.tip 228872976,.tip 228631056],.tip 246257936],.fork [.tip 112237856,.tip 95136032,.tip 103768384,.tip 112294544,.tip 94719009,.tip 116746512],.fork [.tip 116747280,.tip 95127856,.tip 95009841,.tip 229592114,.tip 94976800,.tip 116747280],.tip 86879264]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_6_12 : Checked 4 [[4], [6], [12]] [[1], [7], [9]] [0, 2, 3, 5, 8, 10, 11, 13] := ⟨cp4_6_12, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_6_13 := Cert.fork [.tip 95787552,.fork [.tip 246360336,.tip 111753776,.tip 86463536,.tip 116734752,.tip 112034832,.tip 116747280],.fork [.tip 95781920,.tip 107627536,.tip 112417552,.tip 112417552,.tip 107632912,.tip 246630672],.fork [.tip 116861200,.tip 112040464,.tip 76108464,.tip 95783328,.tip 112040464,.tip 116754704],.fork [.tip 112280608,.tip 91700000,.tip 95765536,.tip 95758880,.tip 112036112,.tip 116754704],.fork [.tip 116861200,.tip 95634448,.tip 101337520,.tip 95004960,.tip 95639824,.tip 116754704],.fork [.tip 246360336,.tip 95140384,.tip 95136032,.tip 95136032,.tip 112034832,.tip 246253840],.tip 95005728]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_6_13 : Checked 4 [[4], [6], [13]] [[0], [7], [9]] [1, 2, 3, 5, 8, 10, 11, 12] := ⟨cp4_6_13, by decide +kernel⟩
theorem p4_6 : Pass 5 [[4], [6]] [[7], [9]] [0, 1, 2, 3, 5, 8, 10, 11, 12, 13] := by
  apply branch
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact passed p4_6_0
  · exact passed p4_6_1
  · exact passed p4_6_2
  · exact passed p4_6_3
  · exact passed p4_6_5
  · exact passed p4_6_8
  · exact passed p4_6_10
  · exact passed p4_6_11
  · exact passed p4_6_12
  · exact passed p4_6_13
set_option maxRecDepth 4096 in
def cp4_7_0 := Cert.fork [.tip 230140944,.tip 95771184,.fork [.tip 250054928,.tip 112040464,.tip 230005264,.tip 230005264,.tip 107684880,.tip 246651408],.fork [.tip 230140176,.tip 112040464,.tip 94722848,.tip 104145584,.tip 112040464,.tip 116754704],.fork [.tip 116861200,.tip 112036112,.tip 109659312,.tip 111430320,.tip 229993488,.tip 116754704],.fork [.tip 250054928,.tip 112040464,.tip 230001168,.tip 230001168,.tip 107684880,.tip 116759568],.fork [.tip 116750608,.tip 112034832,.tip 229993488,.tip 229993488,.tip 229993488,.tip 246253840],.tip 95642400]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_7_0 : Checked 4 [[4], [7], [0]] [[13], [6], [9]] [1, 2, 3, 5, 8, 10, 11, 12] := ⟨cp4_7_0, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_7_1 := Cert.fork [.tip 250563600,.tip 95771440,.fork [.tip 250444304,.tip 229583120,.tip 91706144,.tip 250164000,.tip 250164000,.tip 250444304],.fork [.tip 250440720,.tip 95763744,.tip 229587472,.tip 111911968,.tip 95771936,.tip 229480720],.fork [.tip 250440720,.tip 229587472,.tip 229585680,.tip 229454608,.tip 116738336,.tip 250440720],.fork [.tip 229476624,.tip 111649568,.tip 97155489,.tip 95925280,.tip 95920928,.tip 250440720],.fork [.tip 250440720,.tip 91042864,.tip 95758881,.tip 87112881,.tip 86405808,.tip 250440720],.tip 95781664]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_7_1 : Checked 4 [[4], [7], [1]] [[12], [6], [9]] [0, 2, 3, 5, 8, 10, 11, 13] := ⟨cp4_7_1, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_7_2 := Cert.fork [.tip 87387185,.tip 112024096,.fork [.tip 250444304,.tip 78330400,.tip 112020512,.tip 112020512,.tip 95118384,.tip 250444304],.fork [.tip 229456400,.tip 94722336,.fork [.tip 98654736,.tip 86311952,.tip 220505104,.tip 229589520],.fork [.tip 229579280,.tip 220370192,.tip 237667344,.tip 95109648],.tip 112036496,.tip 116878096],.fork [.tip 250439952,.tip 112015648,.fork [.tip 90723088,.tip 77808656,.tip 212116496,.tip 89608976],.fork [.tip 86266640,.tip 203756560,.tip 233903120,.tip 94974736],.tip 78730416,.tip 116878096],.fork [.tip 229456400,.tip 112015648,.fork [.tip 47465232,.tip 203643152,.tip 74135568,.tip 99107600],.fork [.tip 202654480,.tip 241239056,.tip 237151504,.tip 94651152],.tip 112039056,.tip 250444304],.fork [.tip 229465104,.tip 91437584,.tip 229345552,.tip 87276336,.tip 91306512,.tip 103631120],.tip 111963297]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_7_2 : Checked 4 [[4], [7], [2]] [[11], [6], [9]] [0, 1, 3, 5, 8, 10, 12, 13] := ⟨cp4_7_2, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_7_3 := Cert.fork [.tip 87514418,.fork [.tip 116877584,.tip 91708448,.tip 91702304,.tip 91706400,.tip 250317088,.tip 116879888],.fork [.tip 116880144,.tip 86465568,.tip 112020528,.tip 112020528,.tip 111893536,.tip 116880144],.fork [.tip 111508768,.tip 250036752,.tip 94732608,.tip 112034192,.tip 95503504,.tip 93424272],.fork [.tip 111508768,.tip 78467649,.tip 112012352,.fork [.tip 250823952,.tip 90739472,.tip 86197264,.tip 250583568],.tip 112034960,.tip 112174112],.fork [.tip 78621216,.tip 87255344,.tip 112167457,.tip 112040864,.tip 95507600,.tip 112175648],.fork [.tip 116879888,.tip 116884256,.tip 87249968,.tip 87249456,.tip 116884256,.tip 116759312],.tip 93220002]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_7_3 : Checked 4 [[4], [7], [3]] [[10], [6], [9]] [0, 1, 2, 5, 8, 11, 12, 13] := ⟨cp4_7_3, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_7_5 := Cert.fork [.fork [.tip 250169616,.tip 221333776,.tip 115972880,.tip 221338384,.tip 115968528,.tip 116869648],.fork [.tip 116754704,.tip 111917600,.tip 250307616,.tip 91708192,.tip 111917600,.tip 91702304],.fork [.tip 78330416,.tip 111496256,.tip 111774512,.tip 111774512,.tip 111764528,.tip 116738336],.fork [.tip 116874000,.tip 78217536,.tip 103776576,.tip 111765808,.tip 111778448,.tip 116874000],.fork [.tip 116734736,.tip 111516224,.tip 111512384,.tip 116863776,.tip 78223936,.tip 104168000],.fork [.tip 87398704,.fork [.tip 47100944,.tip 173298192,.tip 164647440,.tip 206475792],.tip 87245360,.tip 87267904,.tip 78220097,.tip 78228528],.fork [.tip 87139376,.tip 87066928,.tip 250373152,.tip 116876064,.tip 110258592,.tip 116754960],.fork [.tip 246098192,.tip 111778320,.tip 87138608,.tip 104151344,.tip 111778320,.tip 245991696]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_7_5 : Checked 4 [[4], [7], [5]] [[8], [6], [9]] [0, 1, 2, 3, 10, 11, 12, 13] := ⟨cp4_7_5, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_7_8 := Cert.fork [.fork [.tip 220932368,.tip 221333776,.tip 109877664,.tip 115968528,.tip 115968528,.tip 116869648],.fork [.tip 116754704,.tip 250174240,.tip 86335792,.tip 86808880,.tip 250174240,.tip 111772720],.fork [.tip 78330416,.tip 111496256,.tip 111772208,.tip 111772208,.fork [.tip 85369360,.tip 237679376,.tip 237654800,.tip 73441808],.tip 111712816],.fork [.tip 111499568,.tip 87122240,.tip 111750208,.tip 111753520,.tip 87128720,.tip 78750016],.fork [.tip 116730384,.tip 78740032,.tip 103377200,.tip 250295056,.tip 78223936,.tip 78990128],.fork [.tip 103586096,.tip 87122992,.fork [.tip 74400544,.tip 241394704,.tip 116876304,.tip 116888848],.tip 103766320,.tip 78220097,.tip 78228528],.fork [.tip 87139376,.tip 87066928,.tip 87071280,.tip 103242032,.tip 78740529,.tip 246503696],.fork [.tip 116738320,.tip 111778320,.tip 87138608,.tip 104151344,.tip 111778320,.tip 245991696]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_7_8 : Checked 4 [[4], [7], [8]] [[5], [6], [9]] [0, 1, 2, 3, 10, 11, 12, 13] := ⟨cp4_7_8, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_7_10 := Cert.fork [.tip 95527840,.fork [.tip 246496016,.tip 250315552,.tip 95583136,.tip 95583136,.tip 250315552,.tip 78887456],.fork [.tip 246379280,.tip 225532704,.tip 250425872,.fork [.tip 246389520,.tip 208471056,.tip 72811792,.tip 246376720],.tip 82549536,.tip 246379280],.fork [.fork [.tip 208179728,.tip 237438992,.tip 202785552,.tip 99127824],.tip 246364688,.fork [.tip 227955728,.tip 233378320,.tip 212029968,.tip 227693584],.fork [.tip 242000656,.tip 246367248,.tip 73966608,.tip 250831632],.tip 112280720,.tip 78482752],.fork [.tip 95529616,.tip 246362896,.tip 111509824,.tip 95500864,.tip 78480193,.tip 95529536],.fork [.tip 116751120,.tip 90479392,.fork [.tip 228898064,.tip 228669712,.tip 228669712,.tip 242174224],.tip 95000880,.tip 112284816,.tip 116751120],.fork [.tip 116742928,.tip 91724576,.tip 95638576,.tip 86874672,.tip 91724576,.tip 116742928],.tip 86871344]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_7_10 : Checked 4 [[4], [7], [10]] [[3], [6], [9]] [0, 1, 2, 5, 8, 11, 12, 13] := ⟨cp4_7_10, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_7_11 := Cert.fork [.tip 95527840,.fork [.tip 246253840,.tip 111891504,.tip 111891504,.tip 95574432,.tip 95566240,.tip 116746512],.fork [.tip 246373136,.tip 212551968,.fork [.tip 228898064,.tip 69677584,.tip 228669712,.tip 99174672],.fork [.tip 220947728,.tip 249784336,.tip 72811792,.tip 246368784],.tip 94734880,.tip 246373136],.fork [.tip 246233616,.tip 111512128,.fork [.tip 229327376,.tip 212141072,.tip 216605712,.tip 99566096],.fork [.tip 99566096,.tip 71996688,.tip 68584464,.tip 229327376],.fork [.tip 82359568,.tip 116759056,.tip 173323040,.tip 74122512],.tip 95788320],.fork [.tip 116746512,.tip 103323936,.fork [.tip 99570448,.tip 77808656,.tip 116728848,.tip 232215312],.fork [.tip 99431184,.tip 77747216,.tip 116700176,.tip 99431184],.tip 94734880,.tip 95788320],.fork [.tip 94861840,.tip 95508768,.fork [.tip 219587344,.tip 74134032,.tip 228808976,.tip 99566352],.fork [.tip 246194960,.tip 208474896,.tip 182498064,.tip 233202448],.tip 94734880,.tip 246381072],.fork [.tip 116746768,.tip 86809393,.tip 86985778,.tip 86985778,.tip 99195186,.tip 95504656],.tip 86874673]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_7_11 : Checked 4 [[4], [7], [11]] [[2], [6], [9]] [0, 1, 3, 5, 8, 10, 12, 13] := ⟨cp4_7_11, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_7_12 := Cert.fork [.tip 95527712,.fork [.tip 116759568,.tip 97020320,.tip 111754417,.fork [.tip 228635664,.tip 227971856,.tip 228791056,.tip 74232848],.tip 94853920,.tip 246258704],.fork [.tip 246258192,.tip 97076368,.tip 100094752,.tip 100094752,.tip 83317536,.tip 246258192],.fork [.tip 116747280,.fork [.tip 228635920,.tip 233329424,.tip 217010960,.tip 216990992],.tip 111494320,.tip 94872608,.fork [.tip 228635920,.tip 107954704,.tip 107955216,.tip 74228752],.tip 116747280],.fork [.tip 116747280,.tip 91523360,.tip 95134752,.tip 78357536,.fork [.tip 73970960,.tip 107959056,.tip 219173648,.tip 233350160],.tip 246257936],.fork [.tip 116746512,.tip 91711776,.tip 113796256,.tip 113801632,.tip 95140640,.tip 104315936],.fork [.tip 246258704,.tip 94935840,.fork [.tip 76981008,.tip 229057296,.tip 229062672,.tip 228893456],.tip 94996769,.tip 94976800,.tip 116759568],.tip 86871328]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_7_12 : Checked 4 [[4], [7], [12]] [[1], [6], [9]] [0, 2, 3, 5, 8, 10, 11, 13] := ⟨cp4_7_12, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_7_13 := Cert.fork [.tip 104102432,.tip 111692977,.fork [.tip 250054928,.tip 95638032,.tip 95640336,.tip 95640336,.tip 223028240,.tip 246651408],.fork [.tip 100083984,.tip 95633936,.tip 76108464,.tip 95529248,.tip 112411152,.tip 99977488],.fork [.tip 112175376,.tip 95494672,.tip 112040720,.tip 112040720,.tip 111917856,.tip 99977488],.fork [.tip 250054928,.tip 112040464,.tip 112040720,.tip 112040720,.tip 107684880,.tip 99982352],.fork [.tip 112179472,.tip 112034832,.tip 112034320,.tip 112034320,.tip 103266848,.tip 99977488],.tip 94997792]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_7_13 : Checked 4 [[4], [7], [13]] [[0], [6], [9]] [1, 2, 3, 5, 8, 10, 11, 12] := ⟨cp4_7_13, by decide +kernel⟩
theorem p4_7 : Pass 5 [[4], [7]] [[6], [9]] [0, 1, 2, 3, 5, 8, 10, 11, 12, 13] := by
  apply branch
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact passed p4_7_0
  · exact passed p4_7_1
  · exact passed p4_7_2
  · exact passed p4_7_3
  · exact passed p4_7_5
  · exact passed p4_7_8
  · exact passed p4_7_10
  · exact passed p4_7_11
  · exact passed p4_7_12
  · exact passed p4_7_13
set_option maxRecDepth 4096 in
def cp4_8_0 := Cert.fork [.tip 234200080,.fork [.tip 246627344,.tip 82820128,.tip 91208736,.tip 234175520,.tip 229992720,.tip 116759568],.fork [.tip 107448592,.tip 95124768,.tip 95118112,.tip 230118416,.tip 229997072,.tip 246651408],.fork [.tip 246627344,.tip 99441952,.tip 103523136,.tip 99435552,.tip 229992720,.tip 116759568],.fork [.tip 246627344,.tip 112036144,.tip 94857760,.tip 99435552,.tip 229992720,.tip 116759568],.tip 103391920,.tip 87138992,.tip 234200080]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_8_0 : Checked 4 [[4], [8], [0]] [[13], [5], [9]] [1, 2, 3, 6, 7, 10, 11, 12] := ⟨cp4_8_0, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_8_1 := Cert.fork [.tip 250563600,.tip 95771184,.fork [.tip 107555344,.tip 111918112,.tip 91722528,.tip 91722528,.tip 91719968,.tip 229853712],.fork [.tip 250446864,.tip 83188000,.tip 95763744,.tip 95921184,.tip 95922720,.tip 250452240],.fork [.tip 250446864,.tip 111655200,.tip 95763744,.tip 95921184,.tip 95922464,.tip 250452240],.fork [.tip 116878352,.tip 111649568,.tip 95787809,.tip 95787809,.tip 95920928,.tip 116878352],.fork [.tip 229730832,.tip 229349904,.tip 229345552,.tip 91061296,.tip 114172832,.tip 103635984],.tip 116878352]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_8_1 : Checked 4 [[4], [8], [1]] [[12], [5], [9]] [0, 2, 3, 6, 7, 10, 11, 13] := ⟨cp4_8_1, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_8_2 := Cert.fork [.fork [.tip 246627344,.tip 87014432,.tip 87014432,.tip 100108576,.tip 87008288,.tip 246643728],.fork [.tip 246643728,.tip 95115552,.tip 233916688,.tip 112024096,.tip 112024096,.tip 246643728],.fork [.tip 233391120,.tip 94723104,.tip 112024608,.tip 112024608,.tip 112024608,.tip 233396496],.fork [.tip 95509824,.tip 112011808,.fork [.tip 107828496,.tip 68179216,.tip 220636432,.tip 228767760],.fork [.tip 82224144,.tip 220222736,.tip 90875152,.tip 89596944],.tip 94934048,.tip 112174112],.fork [.tip 112179744,.tip 94722592,.fork [.tip 228611344,.tip 233870608,.tip 236213264,.tip 72815632],.fork [.tip 210412560,.tip 241251600,.tip 69509648,.tip 72819728],.tip 112024096,.tip 99916320],.fork [.tip 250561552,.tip 250054928,.tip 103514672,.fork [.tip 74101776,.tip 220242704,.tip 223650576,.tip 73970704],.tip 250583568,.tip 250566928],.fork [.tip 246643728,.tip 234047760,.tip 233911056,.tip 108362800,.tip 87272240,.tip 246643728],.fork [.tip 245995792,.tip 99965472,.tip 99957792,.tip 100108576,.tip 246127136,.tip 245996304]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_8_2 : Checked 4 [[4], [8], [2]] [[11], [5], [9]] [0, 1, 3, 6, 7, 10, 12, 13] := ⟨cp4_8_2, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_8_3 := Cert.fork [.tip 87514418,.fork [.tip 246638864,.tip 250321184,.tip 91708448,.tip 91708448,.tip 91703584,.tip 108493856],.fork [.tip 250385168,.tip 111754272,.tip 112024624,.tip 112024624,.tip 95116336,.tip 250557200],.fork [.tip 99959584,.tip 111504449,.tip 112009536,.fork [.tip 220374032,.tip 241386768,.tip 69771792,.tip 78332944],.tip 113674688,.tip 99959584],.fork [.tip 111508768,.tip 111504449,.tip 112009536,.fork [.tip 72651536,.tip 68436752,.tip 72655632,.tip 94671632],.tip 113674688,.tip 112174112],.fork [.tip 116876304,.tip 217135632,.tip 87261744,.fork [.tip 102921488,.tip 68441104,.tip 177493008,.tip 97301520],.tip 87129136,.tip 116881680],.fork [.tip 246638864,.tip 116859680,.tip 116885792,.tip 88947888,.tip 116884256,.tip 246504208],.tip 111965090]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_8_3 : Checked 4 [[4], [8], [3]] [[10], [5], [9]] [0, 1, 2, 6, 7, 11, 12, 13] := ⟨cp4_8_3, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_8_6 := Cert.fork [.fork [.tip 221461520,.tip 87370544,.tip 109929632,.tip 87385136,.tip 111913248,.tip 250190864],.fork [.tip 116742688,.tip 111749936,.tip 86336560,.tip 111769904,.tip 111764528,.tip 116738336],.fork [.tip 78215472,.tip 111496000,.fork [.tip 116757776,.tip 26391568,.tip 182498320,.tip 246486288],.fork [.tip 246494480,.tip 77763856,.tip 69641488,.tip 246486288],.tip 111712816,.tip 111764528],.fork [.tip 116736800,.tip 78210096,.tip 86335808,.tip 111878448,.tip 86806832,.tip 245711648],.fork [.tip 103490608,.tip 103318064,.tip 113934752,.tip 103365184,.tip 103105584,.tip 116732704],.fork [.tip 116738320,.tip 246103056,.fork [.tip 72262416,.tip 160609296,.tip 223130640,.tip 72770320],.tip 87251248,.tip 78220081,.tip 87141168],.fork [.tip 246498320,.tip 87122992,.tip 87122992,.tip 87108400,.tip 87108400,.tip 246503696],.fork [.tip 87243792,.tip 104162352,.tip 87141168,.tip 111507760,.tip 111753744,.tip 245996560]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_8_6 : Checked 4 [[4], [8], [6]] [[7], [5], [9]] [0, 1, 2, 3, 10, 11, 12, 13] := ⟨cp4_8_6, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_8_7 := Cert.fork [.tip 104098720,.fork [.tip 108480800,.tip 111749936,.tip 111749936,.tip 111767856,.tip 111764528,.tip 111774512],.fork [.tip 78215472,.tip 111495985,.fork [.tip 246486288,.tip 39228176,.tip 26645264,.tip 102938640],.fork [.tip 103195664,.tip 81154832,.tip 169235216,.tip 102933520],.tip 111712816,.tip 104168768],.fork [.tip 111499568,.tip 111494192,.tip 111894832,.tip 91169072,.tip 111706672,.tip 78752576],.fork [.tip 78275360,.tip 86806832,.tip 110060097,.tip 103512368,.tip 78210096,.tip 246047520],.fork [.tip 116738320,.tip 246103056,.fork [.tip 89039632,.tip 160609296,.tip 181187600,.tip 72770320],.tip 107960624,.tip 78220096,.tip 87141168],.fork [.tip 246498320,.tip 87122992,.tip 87122992,.tip 103119152,.tip 87108400,.tip 246503696],.tip 87141168]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_8_7 : Checked 4 [[4], [8], [7]] [[6], [5], [9]] [0, 1, 2, 3, 10, 11, 12, 13] := ⟨cp4_8_7, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_8_10 := Cert.fork [.tip 95527840,.fork [.tip 103627536,.tip 91431712,.tip 111819712,.tip 111819712,.tip 250168096,.tip 246512400],.fork [.tip 99390224,.tip 250046736,.tip 111903280,.fork [.tip 72004624,.tip 68588304,.tip 46830352,.tip 74232592],.tip 111893552,.tip 99562256],.fork [.tip 112436256,.fork [.tip 219304976,.tip 232862736,.tip 212227088,.tip 82514448],.fork [.tip 220353808,.tip 228635152,.tip 223654416,.tip 233509392],.tip 246362640,.tip 113674688,.tip 79011104],.fork [.tip 112437792,.fork [.tip 228889360,.tip 203862800,.tip 249901840,.tip 229053200],.fork [.tip 156664336,.tip 216838672,.tip 212120080,.tip 206209552],.tip 246362640,.tip 113674688,.tip 112437792],.fork [.tip 90997264,.tip 103324448,.tip 91453984,.tip 103521056,.tip 86481696,.tip 91169296],.fork [.tip 86850320,.tip 91700000,.tip 114113712,.tip 91719968,.tip 86997520,.tip 246512400],.tip 86871344]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_8_10 : Checked 4 [[4], [8], [10]] [[3], [5], [9]] [0, 1, 2, 6, 7, 11, 12, 13] := ⟨cp4_8_10, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_8_11 := Cert.fork [.tip 95527840,.fork [.tip 246258704,.tip 107702560,.tip 87006000,.tip 111770672,.tip 95640352,.tip 246258704],.fork [.tip 99312656,.tip 250054928,.tip 111909680,.fork [.tip 228766736,.tip 208470544,.tip 177496592,.tip 73970704],.tip 94739488,.tip 99318032],.fork [.tip 116746512,.tip 111557040,.fork [.tip 229184784,.tip 220501264,.tip 90776848,.tip 74364944],.fork [.tip 233219088,.tip 78337296,.tip 78333200,.tip 89596944],.tip 78730272,.tip 95534368],.fork [.tip 116746512,.tip 95459872,.fork [.tip 246256912,.tip 203461904,.tip 237151504,.tip 102938640],.fork [.tip 82224144,.tip 237311248,.tip 237413648,.tip 72819728],.tip 94738976,.tip 104315424],.fork [.tip 99566608,.tip 95509280,.tip 103521072,.tip 95509552,.tip 78732064,.tip 99571984],.fork [.tip 95509520,.tip 91441424,.tip 91304720,.tip 113854912,.tip 95001376,.tip 95509520],.tip 86985778]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_8_11 : Checked 4 [[4], [8], [11]] [[2], [5], [9]] [0, 1, 3, 6, 7, 10, 12, 13] := ⟨cp4_8_11, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_8_12 := Cert.fork [.tip 116870160,.fork [.tip 246649616,.tip 86989872,.tip 86989872,.tip 86989872,.tip 111770160,.tip 116757264],.fork [.tip 107555344,.tip 108501792,.tip 108499744,.tip 108499744,.tip 83335968,.tip 246630928],.fork [.tip 116753424,.tip 108304672,.tip 95659040,.tip 95501600,.tip 95501600,.tip 116758800],.fork [.tip 116753424,.tip 85141792,.tip 95659040,.tip 95501600,.tip 103262752,.tip 116758800],.fork [.tip 87334176,.tip 91711776,.tip 95509792,.tip 95509792,.tip 103529248,.tip 78232864],.fork [.tip 116754960,.tip 87071520,.tip 154041760,.tip 154041760,.tip 87112480,.tip 246504464],.tip 116739088]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_8_12 : Checked 4 [[4], [8], [12]] [[1], [5], [9]] [0, 2, 3, 6, 7, 10, 11, 13] := ⟨cp4_8_12, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_8_13 := Cert.fork [.tip 99982352,.fork [.tip 116758800,.tip 104315936,.tip 245865248,.tip 116890400,.tip 111655968,.tip 95923216],.fork [.tip 107448592,.tip 95900176,.tip 95902480,.tip 116093968,.tip 103136544,.tip 246651408],.fork [.tip 246627344,.tip 104315680,.tip 104154144,.tip 95906064,.tip 79149856,.tip 116759568],.fork [.tip 246627344,.tip 111917856,.tip 104154144,.tip 95906064,.tip 111917856,.tip 116759568],.tip 95505696,.fork [.tip 246627344,.tip 87276576,.tip 108501792,.tip 108501792,.tip 103267360,.tip 116759568],.tip 99982352]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_8_13 : Checked 4 [[4], [8], [13]] [[0], [5], [9]] [1, 2, 3, 6, 7, 10, 11, 12] := ⟨cp4_8_13, by decide +kernel⟩
theorem p4_8 : Pass 5 [[4], [8]] [[5], [9]] [0, 1, 2, 3, 6, 7, 10, 11, 12, 13] := by
  apply branch
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact passed p4_8_0
  · exact passed p4_8_1
  · exact passed p4_8_2
  · exact passed p4_8_3
  · exact passed p4_8_6
  · exact passed p4_8_7
  · exact passed p4_8_10
  · exact passed p4_8_11
  · exact passed p4_8_12
  · exact passed p4_8_13
set_option maxRecDepth 4096 in
def cp4_10_0 := Cert.fork [.tip 107985936,.tip 95769024,.tip 104092080,.tip 104090288,.tip 109662640,.tip 109662640,.tip 103391920,.tip 107985936]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_10_0 : Checked 4 [[4], [10], [0]] [[13], [3], [9]] [1, 2, 5, 6, 7, 8, 11, 12] := ⟨cp4_10_0, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_10_1 := Cert.fork [.tip 108493328,.tip 111893536,.fork [.tip 87276576,.tip 108501280,.tip 112442400,.tip 108499744,.tip 112442400,.tip 36420640],.fork [.tip 78887968,.tip 108501280,.tip 112442400,.tip 108497184,.tip 112442400,.tip 110345248],.fork [.tip 78887968,.tip 108501280,.tip 112442400,.tip 112442400,.tip 112442400,.tip 110345248],.fork [.tip 111516960,.tip 107946512,.tip 95788320,.tip 95788320,.tip 95788320,.tip 95722784],.fork [.tip 229411088,.tip 107977232,.tip 95781664,.tip 107972880,.tip 107977232,.tip 246387728],.tip 87276304]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_10_1 : Checked 4 [[4], [10], [1]] [[12], [3], [9]] [0, 2, 5, 6, 7, 8, 11, 13] := ⟨cp4_10_1, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_10_2 := Cert.fork [.fork [.tip 237537552,.tip 87391280,.tip 87008288,.tip 87391280,.tip 87385136,.tip 250579472],.tip 112024096,.fork [.tip 250431760,.tip 237720592,.tip 97155520,.tip 97072064,.tip 108501520,.tip 229284112],.fork [.tip 112024384,.tip 217090320,.tip 112083904,.tip 97067968,.tip 103119680,.tip 103267088],.fork [.tip 250427920,.tip 250059280,.fork [.tip 203600912,.tip 202675472,.tip 237540368,.tip 108336144],.tip 112093632,.tip 108501520,.tip 83325968],.fork [.tip 250427920,.tip 36131856,.tip 112024000,.tip 103508288,.tip 108501520,.tip 231954704],.tip 86991408,.fork [.tip 250038544,.tip 107946768,.tip 107897872,.tip 99963680,.tip 107897616,.tip 250565392]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_10_2 : Checked 4 [[4], [10], [2]] [[11], [3], [9]] [0, 1, 5, 6, 7, 8, 12, 13] := ⟨cp4_10_2, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_10_5 := Cert.fork [.tip 101609633,.fork [.tip 250321696,.tip 225655584,.tip 250321696,.tip 250321696,.tip 86807696,.tip 250166304],.fork [.tip 108352272,.tip 85013520,.tip 111770160,.tip 111770160,.tip 108346384,.tip 246100752],.fork [.tip 104163984,.tip 108471312,.tip 113599424,.tip 145564608,.tip 113673408,.tip 103267088],.fork [.tip 104156048,.fork [.tip 207946256,.tip 108476944,.tip 224416272,.tip 216814096],.tip 116865568,.tip 113600960,.fork [.tip 210276880,.tip 224834064,.tip 74129936,.tip 82592784],.tip 103267088],.fork [.tip 87530288,.tip 236147728,.tip 145398208,.tip 108353808,.tip 86481424,.tip 103266576],.fork [.tip 108501792,.tip 103491856,.tip 116890400,.tip 103363088,.tip 116890400,.tip 108346400],.tip 109932705]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_10_5 : Checked 4 [[4], [10], [5]] [[8], [3], [9]] [0, 1, 2, 6, 7, 11, 12, 13] := ⟨cp4_10_5, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_10_6 := Cert.fork [.tip 101608353,.fork [.tip 246111264,.tip 107299600,.tip 111768624,.tip 250319904,.tip 111770160,.tip 90782752],.fork [.tip 108349712,.tip 217138192,.tip 111911985,.tip 111888688,.tip 108346384,.tip 83186704],.fork [.fork [.tip 241215760,.tip 219444496,.tip 245585936,.tip 220635920],.tip 250036752,.tip 111502144,.fork [.tip 48825104,.tip 241259792,.tip 250698256,.tip 73966096],.tip 245842960,.tip 78752576],.fork [.tip 104156048,.tip 249860880,.fork [.tip 245928976,.tip 250816528,.tip 250815760,.tip 89437200],.tip 111420320,.tip 108340240,.tip 78752576],.fork [.tip 245971472,.tip 90670096,.fork [.tip 245962000,.tip 219329552,.tip 241734672,.tip 108354064],.tip 103523377,.tip 245971984,.tip 103265296],.fork [.tip 112442400,.tip 103496208,.tip 103380016,.tip 112015776,.tip 250690336,.tip 108346400],.tip 87247665]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_10_6 : Checked 4 [[4], [10], [6]] [[7], [3], [9]] [0, 1, 2, 5, 8, 11, 12, 13] := ⟨cp4_10_6, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_10_7 := Cert.fork [.tip 101544097,.fork [.tip 250166304,.tip 107438864,.tip 250315808,.tip 250319904,.tip 111770160,.tip 108485664],.fork [.tip 94974736,.tip 242041872,.tip 111911985,.tip 111888688,.tip 245865232,.tip 95064848],.fork [.fork [.tip 202713104,.tip 208188688,.tip 246225424,.tip 241775888],.tip 246364688,.fork [.tip 250118928,.tip 216864016,.tip 241662480,.tip 70206736],.fork [.tip 73688080,.tip 208614672,.tip 233514000,.tip 73966608],.tip 78595088,.fork [.tip 47392784,.tip 83191056,.tip 73860368,.tip 99784976]],.fork [.fork [.tip 241251088,.tip 249607440,.tip 246220048,.tip 237413648],.tip 98865936,.fork [.tip 82621216,.tip 99826448,.tip 99826448,.tip 70165776],.tip 103113536,.tip 245720080,.fork [.tip 206779152,.tip 83191056,.tip 73863952,.tip 240330000]],.fork [.tip 245983504,.tip 90670096,.fork [.tip 99161360,.tip 224695568,.tip 224814096,.tip 108350224],.tip 103523377,.tip 245971984,.tip 246323728],.fork [.tip 245972000,.tip 90667536,.tip 103380016,.tip 103375888,.tip 103512592,.tip 108354592],.fork [.tip 250059280,.tip 87126800,.fork [.tip 236401936,.tip 202711824,.tip 82092816,.tip 241632528],.fork [.tip 77804816,.tip 223290128,.tip 223290128,.tip 182498320],.tip 111911968,.tip 245864976]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_10_7 : Checked 4 [[4], [10], [7]] [[6], [3], [9]] [0, 1, 2, 5, 8, 11, 12, 13] := ⟨cp4_10_7, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_10_8 := Cert.fork [.tip 28209313,.fork [.tip 108362512,.tip 212560144,.tip 88423360,.tip 103770384,.tip 111893552,.tip 83196688],.fork [.tip 246379280,.tip 227619856,.tip 111819200,.fork [.tip 108488976,.tip 49173264,.tip 76960528,.tip 99431184],.tip 103053888,.tip 99562256],.fork [.tip 108356624,.tip 108471312,.tip 108357904,.tip 108362000,.tip 113673408,.tip 103262992],.fork [.tip 108358160,.fork [.tip 208106000,.tip 233001488,.tip 212550928,.tip 73751312],.tip 108357904,.tip 113589696,.fork [.tip 245832464,.tip 78338320,.tip 233519120,.tip 233247248],.tip 83192336],.fork [.tip 86991376,.tip 210981904,.tip 108354320,.tip 246118672,.tip 86473232,.tip 99557904],.fork [.tip 91585296,.tip 103377168,.tip 103381776,.tip 86993168,.tip 103381776,.tip 91585296],.tip 87128625]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_10_8 : Checked 4 [[4], [10], [8]] [[5], [3], [9]] [0, 1, 2, 6, 7, 11, 12, 13] := ⟨cp4_10_8, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_10_11 := Cert.fork [.tip 103660576,.tip 86983216,.fork [.tip 100100368,.tip 217273360,.tip 103791376,.tip 103791376,.tip 250837520,.tip 250517776],.fork [.tip 103791376,.tip 217090320,.tip 250426128,.tip 100102928,.tip 100113168,.tip 94878480],.fork [.tip 99957264,.tip 250059280,.tip 103791120,.tip 111827856,.tip 100112912,.tip 94876688],.fork [.tip 250427920,.tip 36131856,.tip 100104720,.tip 100104720,.tip 250837520,.tip 231954704],.tip 103521040,.tip 103660576]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_10_11 : Checked 4 [[4], [10], [11]] [[2], [3], [9]] [0, 1, 5, 6, 7, 8, 12, 13] := ⟨cp4_10_11, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_10_12 := Cert.fork [.tip 104102944,.fork [.tip 250644752,.tip 108226832,.tip 95634208,.tip 108226832,.tip 107510560,.tip 219112480],.fork [.tip 108354064,.tip 217008400,.tip 95665184,.tip 108499744,.tip 107829776,.tip 104315936],.fork [.tip 110345248,.tip 250816800,.tip 95665184,.tip 95665184,.tip 95665184,.tip 104315936],.fork [.tip 110345248,.tip 107440400,.tip 95665184,.tip 95665184,.tip 108501792,.tip 104315936],.fork [.tip 110189856,.tip 250046752,.tip 112292512,.tip 112292512,.tip 95664928,.tip 104160544],.tip 95509536,.tip 95534112]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_10_12 : Checked 4 [[4], [10], [12]] [[1], [3], [9]] [0, 2, 5, 6, 7, 8, 11, 13] := ⟨cp4_10_12, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_10_13 := Cert.fork [.tip 95665168,.tip 113856960,.tip 19550640,.tip 95529504,.tip 95529504,.tip 95529504,.tip 95505712,.tip 103529488]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_10_13 : Checked 4 [[4], [10], [13]] [[0], [3], [9]] [1, 2, 5, 6, 7, 8, 11, 12] := ⟨cp4_10_13, by decide +kernel⟩
theorem p4_10 : Pass 5 [[4], [10]] [[3], [9]] [0, 1, 2, 5, 6, 7, 8, 11, 12, 13] := by
  apply branch
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact passed p4_10_0
  · exact passed p4_10_1
  · exact passed p4_10_2
  · exact passed p4_10_5
  · exact passed p4_10_6
  · exact passed p4_10_7
  · exact passed p4_10_8
  · exact passed p4_10_11
  · exact passed p4_10_12
  · exact passed p4_10_13
set_option maxRecDepth 4096 in
def cp4_11_0 := Cert.fork [.tip 116869648,.tip 107850256,.fork [.tip 107855120,.tip 229983248,.tip 107854352,.tip 111630608,.tip 229976592,.tip 107855120],.fork [.tip 230144272,.tip 94862624,.tip 99592480,.tip 107850000,.tip 107850000,.tip 107855120],.fork [.tip 230144272,.tip 82819616,.tip 234175008,.tip 107850000,.tip 107850000,.tip 107855120],.fork [.tip 230144272,.tip 107848720,.tip 107850000,.tip 229980432,.tip 107850000,.tip 107855120],.tip 103391920,.tip 103398672]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_11_0 : Checked 4 [[4], [11], [0]] [[13], [2], [9]] [1, 3, 5, 6, 7, 8, 10, 12] := ⟨cp4_11_0, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_11_1 := Cert.fork [.tip 250563344,.tip 95915041,.tip 95915041,.tip 95915041,.tip 95915041,.tip 107825936,.tip 116608033,.tip 116878096]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_11_1 : Checked 4 [[4], [11], [1]] [[12], [2], [9]] [0, 3, 5, 6, 7, 8, 10, 13] := ⟨cp4_11_1, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_11_3 := Cert.fork [.tip 104286736,.fork [.tip 233923344,.tip 111893296,.tip 111888672,.tip 111888672,.tip 111888672,.tip 237794320],.fork [.tip 244402448,.tip 212814096,.tip 103508288,.tip 103438768,.tip 83196432,.tip 116742416],.fork [.tip 104309776,.tip 212814096,.tip 112091584,.fork [.tip 90772240,.tip 98784016,.tip 229421840,.tip 90723088],.tip 103262992,.tip 103133872],.fork [.tip 104309776,.tip 249915664,.fork [.tip 72774672,.tip 82523152,.tip 211186704,.tip 218788880],.fork [.tip 82383632,.tip 229579280,.tip 223654672,.tip 82334480],.tip 103262992,.tip 112175648],.fork [.tip 244398608,.tip 249920016,.tip 238377761,.fork [.tip 116701712,.tip 82351120,.tip 82351120,.tip 116872208],.tip 83196432,.tip 116873488],.fork [.tip 233929232,.tip 103381520,.tip 103377168,.tip 103381520,.tip 103381520,.tip 233929232],.tip 87138864]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_11_3 : Checked 4 [[4], [11], [3]] [[10], [2], [9]] [0, 1, 5, 6, 7, 8, 12, 13] := ⟨cp4_11_3, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_11_5 := Cert.fork [.fork [.tip 116869904,.tip 115950608,.tip 115946000,.tip 220672528,.tip 115943952,.tip 116869904],.fork [.tip 116874256,.tip 90929440,.tip 108229136,.tip 242168336,.tip 111896864,.tip 116751376],.fork [.tip 116869648,.tip 108472848,.fork [.tip 225270032,.tip 86455312,.tip 237581328,.tip 99314192],.fork [.tip 78148624,.tip 203973648,.tip 237323280,.tip 225268752],.tip 103262736,.tip 116873488],.fork [.tip 101878417,.tip 250059536,.fork [.tip 44901392,.tip 241379600,.tip 233071888,.tip 99426832],.fork [.tip 244677392,.tip 250811152,.tip 227324688,.tip 116744720],.tip 83335952,.tip 103120192],.fork [.tip 78998081,.tip 250059536,.fork [.tip 35668752,.tip 207959056,.tip 219444240,.tip 178566160],.fork [.tip 228606992,.tip 250807312,.tip 233349904,.tip 97805328],.tip 83335952,.tip 110193297],.fork [.tip 116742672,.tip 108353808,.tip 108354064,.tip 108354064,.tip 103266832,.tip 246110480],.fork [.tip 87538704,.tip 244554032,.tip 242119184,.tip 242168336,.tip 86490160,.tip 116751376],.tip 87252017]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_11_5 : Checked 4 [[4], [11], [5]] [[8], [2], [9]] [0, 1, 3, 6, 7, 10, 12, 13] := ⟨cp4_11_5, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_11_6 := Cert.fork [.tip 104098720,.fork [.tip 250182672,.tip 221068064,.tip 111916080,.tip 116485169,.tip 91702320,.tip 116751376],.fork [.tip 99314192,.tip 108472848,.fork [.tip 229286416,.tip 241256720,.tip 237582352,.tip 225264912],.fork [.tip 229138960,.tip 99813904,.tip 99702800,.tip 84878608],.tip 103262736,.tip 246373136],.fork [.tip 116750864,.tip 108477456,.fork [.tip 49234960,.tip 207910160,.tip 99826192,.tip 99566864],.fork [.tip 49234960,.tip 223519760,.tip 245464080,.tip 233350160],.tip 103267344,.tip 104311568],.fork [.tip 104311568,.tip 246103056,.fork [.tip 34235152,.tip 208040976,.tip 91436048,.tip 232027152],.fork [.tip 227042320,.tip 241337360,.tip 70081552,.tip 232023056],.tip 83188752,.tip 104311568],.fork [.tip 245988112,.tip 108353808,.fork [.tip 72635408,.tip 203895824,.tip 82252816,.tip 99398672],.fork [.tip 72106768,.tip 99812112,.tip 240583440,.tip 214737680],.tip 105288624,.tip 245988112],.tip 113339553,.tip 87141168]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_11_6 : Checked 4 [[4], [11], [6]] [[7], [2], [9]] [0, 1, 3, 5, 8, 10, 12, 13] := ⟨cp4_11_6, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_11_7 := Cert.fork [.tip 104098720,.fork [.tip 246367248,.tip 86463536,.fork [.tip 202179600,.tip 218964496,.tip 67975440,.tip 99116048],.tip 101530530,.tip 111887408,.tip 104311568],.fork [.tip 40593936,.tip 108472848,.fork [.tip 225269008,.tip 86450704,.tip 216048144,.tip 99173648],.fork [.tip 208366096,.tip 208486928,.tip 89588240,.tip 220931344],.tip 103262736,.tip 246373136],.fork [.tip 246192656,.fork [.tip 220230672,.tip 211047440,.tip 216556816,.tip 216577040],.fork [.tip 233342992,.tip 249771280,.tip 216556816,.tip 91178256],.fork [.tip 233374224,.tip 249779472,.tip 245531152,.tip 91178256],.fork [.tip 224723728,.tip 246105360,.tip 84714000,.tip 246110480],.tip 104311568],.fork [.tip 116745232,.tip 246096912,.fork [.tip 208438032,.tip 90387472,.tip 69940240,.tip 232027152],.fork [.tip 208560912,.tip 116742160,.tip 69895440,.tip 99525392],.tip 103262736,.tip 104311568],.fork [.tip 86809360,.tip 108353808,.fork [.tip 98637072,.tip 208478736,.tip 229048848,.tip 86992144],.fork [.tip 203756304,.tip 90399248,.tip 232825360,.tip 233202960],.tip 216607265,.tip 245988112],.fork [.tip 116745232,.tip 103322672,.tip 108219185,.tip 108219185,.tip 103358768,.tip 87534352],.tip 87141168]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_11_7 : Checked 4 [[4], [11], [7]] [[6], [2], [9]] [0, 1, 3, 5, 8, 10, 12, 13] := ⟨cp4_11_7, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_11_8 := Cert.fork [.tip 104286992,.fork [.tip 99130384,.tip 250321200,.tip 88824768,.tip 88824768,.tip 250125360,.tip 116751376],.fork [.tip 93543184,.tip 108477200,.fork [.tip 208368144,.tip 82203664,.tip 242037776,.tip 225391120],.fork [.tip 220689424,.tip 227312144,.tip 82608656,.tip 225211408],.tip 103267088,.tip 246372624],.fork [.tip 116745232,.tip 250055184,.fork [.tip 228886544,.tip 212251408,.tip 210547472,.tip 246237456],.fork [.tip 48318480,.tip 241399056,.tip 90989840,.tip 116751120],.tip 83331600,.tip 104311568],.fork [.tip 116745232,.tip 250053648,.fork [.tip 228885264,.tip 216610064,.tip 242165008,.tip 246327568],.fork [.tip 93783056,.tip 233481232,.tip 74671376,.tip 177497104],.tip 103267344,.tip 104311568],.fork [.tip 86809104,.tip 108353808,.tip 108354064,.tip 246110480,.tip 103266832,.tip 86989072],.fork [.tip 246193168,.tip 244554032,.tip 103518992,.tip 103520528,.tip 86490160,.tip 116751376],.tip 103394064]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_11_8 : Checked 4 [[4], [11], [8]] [[5], [2], [9]] [0, 1, 3, 6, 7, 10, 12, 13] := ⟨cp4_11_8, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_11_10 := Cert.fork [.tip 95898128,.tip 111886640,.fork [.tip 36399376,.tip 217008400,.tip 103791376,.tip 103791376,.tip 83327504,.tip 246118672],.fork [.tip 116693776,.tip 217008400,.tip 100102928,.tip 103791376,.tip 94878480,.tip 104315664],.fork [.tip 116693776,.tip 250046736,.tip 100104720,.tip 100104720,.tip 94878480,.tip 104315664],.fork [.tip 244398608,.tip 100088336,.tip 103791120,.tip 103791120,.tip 94878224,.tip 116873488],.fork [.tip 41122320,.tip 86997520,.tip 86993168,.tip 86997520,.tip 86997520,.tip 250837520],.tip 86883088]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_11_10 : Checked 4 [[4], [11], [10]] [[3], [2], [9]] [0, 1, 5, 6, 7, 8, 12, 13] := ⟨cp4_11_10, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_11_12 := Cert.fork [.tip 95926800,.fork [.tip 241920528,.tip 103631120,.tip 103631120,.tip 103766816,.tip 88353200,.tip 241923088],.tip 113855424,.fork [.tip 249863184,.tip 241649936,.tip 103778832,.tip 103778832,.tip 103782928,.tip 95927312],.fork [.tip 249863184,.tip 103778576,.tip 153960896,.tip 113863360,.tip 94722848,.tip 95927312],.tip 238139954,.tip 238135858,.tip 103660816]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_11_12 : Checked 4 [[4], [11], [12]] [[1], [2], [9]] [0, 3, 5, 6, 7, 8, 10, 13] := ⟨cp4_11_12, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_11_13 := Cert.fork [.tip 104311312,.tip 95534112,.fork [.tip 104315152,.tip 104154128,.tip 95533584,.tip 111630608,.tip 104147472,.tip 103136528],.fork [.tip 104315152,.tip 95534368,.tip 116735008,.tip 95529232,.tip 95529232,.tip 103136528],.fork [.tip 104315152,.tip 104315424,.tip 95534368,.tip 95529232,.tip 95529232,.tip 103136528],.fork [.tip 95534352,.tip 95527952,.tip 95529232,.tip 104151312,.tip 95529232,.tip 103136528],.tip 103398432,.tip 103398672]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_11_13 : Checked 4 [[4], [11], [13]] [[0], [2], [9]] [1, 3, 5, 6, 7, 8, 10, 12] := ⟨cp4_11_13, by decide +kernel⟩
theorem p4_11 : Pass 5 [[4], [11]] [[2], [9]] [0, 1, 3, 5, 6, 7, 8, 10, 12, 13] := by
  apply branch
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact passed p4_11_0
  · exact passed p4_11_1
  · exact passed p4_11_3
  · exact passed p4_11_5
  · exact passed p4_11_6
  · exact passed p4_11_7
  · exact passed p4_11_8
  · exact passed p4_11_10
  · exact passed p4_11_12
  · exact passed p4_11_13
set_option maxRecDepth 4096 in
def cp4_12_0 := Cert.tip 104309264
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_12_0 : Checked 4 [[4], [12], [0]] [[13], [1], [9]] [2, 3, 5, 6, 7, 8, 10, 11] := ⟨cp4_12_0, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_12_2 := Cert.fork [.tip 116878096,.tip 112017856,.tip 112017856,.tip 112017856,.tip 107825936,.tip 105495729,.tip 103508752,.tip 87538448]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_12_2 : Checked 4 [[4], [12], [2]] [[11], [1], [9]] [0, 3, 5, 6, 7, 8, 10, 13] := ⟨cp4_12_2, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_12_3 := Cert.fork [.tip 116869648,.tip 112022208,.fork [.tip 116693264,.tip 112441632,.tip 112079552,.tip 112440096,.tip 112163888,.tip 103136528],.fork [.tip 244527632,.tip 91198000,.tip 112079552,.tip 96881088,.tip 103240208,.tip 79147536],.fork [.tip 244527632,.tip 229085744,.tip 112079552,.tip 112077456,.tip 91198000,.tip 79147536],.fork [.tip 116693264,.tip 112441632,.tip 112437536,.tip 112079808,.tip 112075920,.tip 103136528],.tip 108112689,.tip 103398672]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_12_3 : Checked 4 [[4], [12], [3]] [[10], [1], [9]] [0, 2, 5, 6, 7, 8, 11, 13] := ⟨cp4_12_3, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_12_5 := Cert.fork [.tip 104315408,.fork [.tip 244527888,.tip 111893280,.tip 86987312,.tip 86987312,.tip 111893280,.tip 79147792],.fork [.tip 40323600,.tip 87122224,.tip 116880160,.tip 116880160,.tip 87124272,.tip 116869648],.fork [.tip 116693264,.tip 113584832,.fork [.tip 250643216,.tip 202449424,.tip 210843664,.tip 241607440],.tip 112292240,.tip 145394112,.tip 79149328],.fork [.tip 116693264,.tip 103491856,.fork [.tip 236089872,.tip 17740816,.tip 202281488,.tip 215380496],.tip 112292240,.tip 113674688,.tip 79149328],.fork [.tip 116693264,.tip 103496208,.tip 112290208,.tip 238135873,.tip 112075920,.tip 78232848],.tip 108219697,.tip 103398672]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_12_5 : Checked 4 [[4], [12], [5]] [[8], [1], [9]] [0, 2, 3, 6, 7, 10, 11, 13] := ⟨cp4_12_5, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_12_6 := Cert.fork [.tip 104315408,.fork [.tip 244414736,.tip 78396096,.tip 90936368,.tip 111893552,.tip 87175824,.tip 116749328],.fork [.tip 216754704,.tip 103752464,.tip 103584816,.tip 250254112,.tip 103113488,.tip 99314192],.fork [.tip 244414736,.tip 111503936,.tip 145062592,.tip 112292240,.tip 112021904,.tip 116750608],.fork [.tip 244414736,.tip 86808848,.tip 103752720,.tip 112292240,.tip 103107344,.tip 116750608],.fork [.tip 36649744,.tip 103381264,.tip 112288928,.tip 112294304,.tip 245856544,.tip 116751120],.tip 108219697,.tip 103398672]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_12_6 : Checked 4 [[4], [12], [6]] [[7], [1], [9]] [0, 2, 3, 5, 8, 10, 11, 13] := ⟨cp4_12_6, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_12_7 := Cert.fork [.tip 104315408,.fork [.tip 116693264,.tip 111778624,.tip 90936368,.tip 111893552,.tip 111776144,.tip 116749328],.fork [.tip 99048208,.tip 103752464,.tip 250123040,.tip 250254112,.tip 103113488,.tip 246373136],.fork [.tip 244414736,.tip 145050560,.tip 113585088,.tip 103113744,.tip 145323200,.tip 116750608],.fork [.tip 244414736,.tip 94935312,.tip 103752720,.tip 145654976,.tip 103115280,.tip 116750608],.fork [.tip 36649744,.tip 103381264,.tip 147798704,.tip 112220576,.tip 145654720,.tip 116751120],.tip 108219697,.tip 103398672]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_12_7 : Checked 4 [[4], [12], [7]] [[6], [1], [9]] [0, 2, 3, 5, 8, 10, 11, 13] := ⟨cp4_12_7, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_12_8 := Cert.fork [.tip 112179728,.tip 104967073,.fork [.tip 216619792,.tip 107440400,.tip 145324992,.tip 103627680,.tip 103115328,.tip 100092432],.fork [.tip 99916048,.tip 101918992,.tip 113585088,.tip 113599680,.tip 103115328,.tip 112179472],.fork [.tip 99916048,.tip 85141776,.tip 113585088,.tip 113599680,.tip 143821248,.tip 112179472],.fork [.tip 99916048,.tip 103496208,.tip 112278432,.tip 113662640,.tip 113674688,.tip 87391504],.tip 108112689,.tip 87391504]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_12_8 : Checked 4 [[4], [12], [8]] [[5], [1], [9]] [0, 2, 3, 6, 7, 10, 11, 13] := ⟨cp4_12_8, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_12_10 := Cert.fork [.tip 95926800,.fork [.tip 40139536,.tip 109534256,.tip 103696800,.tip 107563296,.tip 109534256,.tip 32408592],.fork [.tip 244529936,.tip 99051792,.fork [.tip 233223184,.tip 111638544,.tip 69694480,.tip 250557456],.tip 108352288,.tip 108354336,.tip 95927056],.fork [.tip 244529936,.tip 217008400,.fork [.tip 250565648,.tip 95909904,.tip 95755024,.tip 250565648],.tip 113589184,.tip 103774736,.tip 95927056],.fork [.tip 244529936,.tip 99051792,.tip 238239809,.tip 238250529,.tip 103620928,.tip 95927056],.fork [.tip 116693264,.tip 95107600,.tip 96819856,.tip 113609392,.tip 103635472,.tip 78494992],.tip 103635728,.tip 95927056]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_12_10 : Checked 4 [[4], [12], [10]] [[3], [1], [9]] [0, 2, 5, 6, 7, 8, 11, 13] := ⟨cp4_12_10, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_12_11 := Cert.fork [.tip 103660816,.tip 111774512,.fork [.tip 244525328,.tip 112288064,.tip 86932416,.tip 145322944,.tip 105214608,.tip 95925264],.tip 113855424,.fork [.tip 40192272,.tip 95101968,.tip 147420096,.tip 113592752,.tip 112339856,.tip 116741136],.tip 242055729,.fork [.tip 217283088,.tip 103635472,.tip 103635472,.tip 103635472,.tip 103636016,.tip 231949328],.tip 86883600]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_12_11 : Checked 4 [[4], [12], [11]] [[2], [1], [9]] [0, 3, 5, 6, 7, 8, 10, 13] := ⟨cp4_12_11, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp4_12_13 := Cert.tip 107973921
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_12_13 : Checked 4 [[4], [12], [13]] [[0], [1], [9]] [2, 3, 5, 6, 7, 8, 10, 11] := ⟨cp4_12_13, by decide +kernel⟩
theorem p4_12 : Pass 5 [[4], [12]] [[1], [9]] [0, 2, 3, 5, 6, 7, 8, 10, 11, 13] := by
  apply branch
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact passed p4_12_0
  · exact passed p4_12_2
  · exact passed p4_12_3
  · exact passed p4_12_5
  · exact passed p4_12_6
  · exact passed p4_12_7
  · exact passed p4_12_8
  · exact passed p4_12_10
  · exact passed p4_12_11
  · exact passed p4_12_13
set_option maxRecDepth 4096 in
def cp4_13 := Cert.fork [.tip 108284688,.fork [.tip 32213520,.tip 112020512,.fork [.tip 116889872,.tip 104299536,.tip 116472336,.tip 104307216,.tip 111639568,.tip 79150096],.tip 141669281,.tip 155421857,.fork [.tip 246126864,.tip 111901712,.tip 111905040,.tip 111909136,.tip 111639568,.tip 116743184],.fork [.tip 250817296,.tip 116365584,.tip 116361488,.tip 116365584,.tip 116210704,.tip 250579728],.tip 87538704],.fork [.tip 111778592,.tip 112020528,.tip 112077504,.tip 112077504,.tip 112077504,.fork [.tip 246118672,.tip 111909648,.tip 104160016,.tip 104160016,.tip 78355216,.tip 116742928],.tip 112077984,.tip 112077984],.fork [.tip 108296720,.tip 111766576,.tip 105092001,.fork [.tip 104315152,.tip 116865824,.tip 104160016,.tip 111500048,.tip 95560848,.tip 103136528],.fork [.tip 104315152,.tip 245840672,.tip 104160016,.tip 111500048,.tip 95560848,.tip 103136528],.fork [.tip 87537936,.tip 103394064,.tip 87374608,.tip 103398160,.tip 103107344,.tip 78232848],.tip 113601696,.tip 113537984],.fork [.tip 108296720,.tip 111778352,.tip 105092001,.fork [.tip 104315152,.tip 112171536,.tip 113584832,.tip 238500641,.tip 78617104,.tip 103136528],.fork [.tip 116742416,.tip 111770640,.tip 104154128,.tip 238500641,.tip 78216208,.tip 79145488],.fork [.tip 87537936,.tip 87391248,.tip 113587136,.tip 103393552,.tip 87005456,.tip 78232848],.tip 103394064,.tip 113537984],.fork [.tip 108296720,.tip 111778352,.fork [.tip 104315152,.tip 112171536,.tip 113592768,.tip 104151568,.tip 99834128,.tip 79149584],.fork [.tip 104315152,.tip 99828240,.tip 113584832,.tip 105090465,.tip 99828240,.tip 103136528],.fork [.tip 116742416,.tip 95126032,.tip 104154128,.tip 238239025,.tip 95126032,.tip 79145488],.fork [.tip 87537936,.tip 87391248,.tip 113587136,.tip 103393552,.tip 87005456,.tip 78232848],.tip 103394064,.tip 113537984],.fork [.tip 108296720,.tip 104213408,.tip 105092001,.fork [.tip 104315152,.tip 104315168,.tip 104154128,.tip 104147472,.tip 104147776,.tip 103136528],.fork [.tip 104315152,.tip 104315168,.tip 104154128,.tip 104147472,.tip 104311072,.tip 103136528],.fork [.tip 87537936,.tip 103398416,.tip 103393552,.tip 113586880,.tip 103111696,.tip 78232848],.tip 103394096,.tip 113537984],.fork [.tip 99908112,.tip 103657888,.tip 113595072,.tip 113595072,.tip 238250785,.tip 238250785,.tip 103632176,.tip 103382288],.fork [.tip 32217872,.tip 103655968,.tip 107834657,.tip 107834657,.tip 107834657,.tip 107834657,.tip 103632144,.tip 116890384],.tip 107834657]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p4_13 : Checked 5 [[4], [13]] [[0], [9]] [1, 2, 3, 5, 6, 7, 8, 10, 11, 12] := ⟨cp4_13, by decide +kernel⟩
theorem p4 : Pass 6 [[4]] [[9]] [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13] := by
  apply branch
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact passed p4_0
  · exact passed p4_1
  · exact p4_2
  · exact p4_3
  · exact p4_5
  · exact p4_6
  · exact p4_7
  · exact p4_8
  · exact p4_10
  · exact p4_11
  · exact p4_12
  · exact passed p4_13
set_option maxRecDepth 4096 in
def cp5_0 := Cert.fork [.tip 103660816,.tip 103660560,.fork [.tip 87391504,.tip 104168464,.tip 104163856,.tip 104163856,.tip 104163856,.tip 238250785,.tip 104168464,.tip 104168720],.fork [.tip 87391504,.tip 111909392,.tip 104163856,.fork [.tip 78617872,.tip 104168720,.tip 242572048,.tip 242572048,.tip 112172304,.tip 99653904],.fork [.tip 78617872,.tip 104168720,.tip 242572048,.tip 242572048,.tip 112172304,.tip 99653904],.tip 242596657,.tip 104168464,.tip 104168720],.fork [.tip 103398672,.tip 111905552,.fork [.tip 91470096,.tip 78216464,.tip 91307280,.tip 111910160,.tip 238003216,.tip 111903760],.fork [.tip 237746448,.tip 100088336,.tip 116481296,.tip 116481296,.tip 99916304,.tip 237541648],.fork [.tip 83081488,.tip 78625040,.tip 237480464,.tip 116632080,.tip 99914512,.tip 116431120],.fork [.tip 83081488,.tip 78625040,.tip 116473104,.tip 104307984,.tip 238003216,.tip 104301584],.tip 104303376,.tip 87399217],.fork [.tip 103398672,.tip 111905552,.tip 238271025,.fork [.tip 237746448,.tip 100088336,.tip 116481296,.tip 116481296,.tip 99916304,.tip 237541648],.fork [.tip 83081488,.tip 100082704,.tip 237480464,.tip 116632080,.tip 238003216,.tip 116431120],.fork [.tip 83081488,.tip 78625040,.tip 116473104,.tip 104307984,.tip 238003216,.tip 104301584],.tip 104303376,.tip 104305313],.fork [.tip 103398672,.tip 111909392,.tip 104160304,.fork [.tip 83081488,.tip 111651600,.tip 237480464,.tip 116632080,.tip 116632336,.tip 116431120],.fork [.tip 83081488,.tip 111651600,.tip 237480464,.tip 116632080,.tip 116632336,.tip 116431120],.tip 242592561,.tip 86875184,.tip 104305313],.fork [.tip 103398672,.tip 104160272,.tip 237877793,.fork [.tip 242571536,.tip 83187984,.tip 237480464,.tip 116632080,.tip 242566160,.tip 116427280],.fork [.tip 242571536,.tip 246102544,.tip 237480464,.tip 116632080,.tip 244406800,.tip 116427280],.tip 242592561,.tip 242576673,.tip 87526432],.fork [.tip 87530768,.tip 104160272,.tip 104303120,.fork [.tip 242694928,.tip 83187984,.tip 104307984,.tip 116631824,.tip 116632080,.tip 116431632],.tip 158436769,.tip 95764928,.tip 95003072,.tip 116632080],.tip 116673296]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_0 : Checked 5 [[5], [0]] [[13], [8]] [1, 2, 3, 4, 6, 7, 9, 10, 11, 12] := ⟨cp5_0, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_1 := Cert.fork [.tip 107973921,.fork [.tip 87006480,.tip 103655952,.tip 95771408,.tip 103660304,.tip 103660304,.tip 103660304,.tip 112171808,.tip 103783696],.fork [.tip 99858960,.tip 112024080,.fork [.tip 91699728,.tip 104168720,.tip 91568400,.tip 112024848,.tip 91568400,.tip 237541904],.tip 238133297,.fork [.tip 99858704,.tip 104168720,.tip 112175376,.tip 104168720,.tip 104168720,.tip 112165904],.fork [.tip 242690576,.tip 100090640,.tip 112175376,.tip 104168720,.tip 100096272,.tip 99650064],.tip 104163856,.tip 103783696],.fork [.tip 87006480,.tip 108092721,.fork [.tip 91470096,.tip 112024848,.tip 112024848,.tip 112024848,.tip 91568400,.tip 95126544],.fork [.tip 99858704,.tip 246118928,.tip 112016656,.tip 104168720,.tip 91179280,.tip 112165904],.fork [.tip 99858704,.tip 83327504,.tip 112016656,.tip 104168720,.tip 100104720,.tip 112165904],.fork [.tip 99858704,.tip 112016656,.tip 112177680,.tip 112177680,.tip 99957008,.tip 112165904],.fork [.tip 242694672,.tip 112016656,.tip 100102672,.tip 100102672,.tip 104168720,.tip 99654160],.tip 103783696],.fork [.tip 103521552,.tip 108092721,.tip 104155920,.fork [.tip 87013648,.tip 111508752,.tip 86342928,.tip 111770896,.tip 111770896,.tip 237538064],.fork [.tip 238008592,.tip 111508752,.tip 111508752,.tip 104168720,.tip 112174096,.tip 116427536],.fork [.tip 100086288,.tip 78623248,.tip 245789200,.tip 112177936,.tip 104168720,.tip 236024336],.fork [.tip 238008592,.tip 111508752,.tip 112175376,.tip 104168720,.tip 112174096,.tip 104301584],.tip 104100770],.fork [.tip 103521552,.tip 108092721,.fork [.tip 99048208,.tip 91585296,.tip 82534928,.tip 99312144,.tip 91585296,.tip 91261712],.fork [.tip 91584784,.tip 111651600,.tip 83190288,.tip 91578896,.tip 111913744,.tip 237538064],.fork [.tip 242579728,.tip 111651600,.tip 83190288,.tip 116744720,.tip 116745232,.tip 116427536],.fork [.tip 242579728,.tip 83196688,.tip 82596624,.tip 99373840,.tip 246380816,.tip 236026640],.fork [.tip 242579728,.tip 104152336,.tip 104311056,.tip 87386560,.tip 104309776,.tip 116427536],.fork [.tip 242580240,.tip 108084496,.tip 245856528,.tip 242705424,.tip 108247824,.tip 242580240]],.fork [.tip 103521552,.tip 108092721,.fork [.tip 242694928,.tip 111917840,.tip 111917840,.tip 111917840,.tip 250427664,.tip 111903760],.fork [.tip 116635920,.tip 83188240,.tip 104152336,.fork [.tip 246350864,.tip 86996240,.tip 86995984,.tip 99390736],.tip 85149968,.tip 104301584],.fork [.tip 116635920,.tip 111655440,.tip 104152336,.fork [.tip 246350864,.tip 246371600,.tip 246371344,.tip 246191376],.tip 116693520,.tip 104301584],.fork [.tip 116635920,.tip 111655696,.tip 104315664,.tip 104315664,.tip 250427664,.tip 116431632],.fork [.tip 242694672,.tip 104152336,.tip 87448512,.tip 104233888,.tip 104211344,.tip 116431376],.tip 91319601],.fork [.tip 91470352,.tip 104159760,.fork [.tip 91699728,.tip 104152336,.tip 91568400,.tip 104160528,.tip 111917328,.tip 237541904],.tip 238133297,.fork [.tip 116635920,.tip 104152336,.tip 104311056,.tip 104233648,.tip 104315152,.tip 104301584],.fork [.tip 242690576,.tip 111649552,.tip 104311056,.tip 111815104,.tip 104315152,.tip 116427280],.fork [.tip 116632080,.tip 245717264,.tip 245717264,.tip 116730384,.tip 116737040,.tip 236016656],.tip 108243472],.fork [.tip 103521552,.tip 104155920,.tip 104155920,.tip 104155920,.fork [.tip 242690832,.tip 116738832,.tip 78213904,.tip 116738832,.tip 245982224,.tip 110185232],.tip 95044032,.tip 238005553,.tip 108243728],.tip 104309264]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_1 : Checked 5 [[5], [1]] [[12], [8]] [0, 2, 3, 4, 6, 7, 9, 10, 11, 13] := ⟨cp5_1, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_2_0 := Cert.fork [.tip 91200784,.tip 95534096,.tip 95534096,.tip 95534096,.tip 95534096,.tip 95534096,.tip 95534096,.tip 234072592]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_2_0 : Checked 4 [[5], [2], [0]] [[13], [11], [8]] [1, 3, 4, 6, 7, 9, 10, 12] := ⟨cp5_2_0, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_2_1 := Cert.fork [.tip 242711056,.tip 95771408,.tip 103660304,.tip 103660304,.tip 103660304,.tip 103660304,.tip 103660304,.tip 116636432]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_2_1 : Checked 4 [[5], [2], [1]] [[12], [11], [8]] [0, 3, 4, 6, 7, 9, 10, 13] := ⟨cp5_2_1, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_2_3 := Cert.fork [.tip 87391248,.tip 103398448,.fork [.tip 104306960,.tip 112011792,.fork [.tip 208053264,.tip 245831952,.tip 99961104,.tip 246096912],.fork [.tip 90354704,.tip 100079888,.tip 90477584,.tip 245961744],.tip 94976272,.tip 112165904],.fork [.tip 104306960,.tip 104163600,.fork [.tip 99853072,.tip 249734416,.tip 104168720,.tip 242680592],.fork [.tip 242684944,.tip 100074768,.tip 104168720,.tip 242684944],.tip 108112673,.tip 99653904],.fork [.tip 104306960,.tip 104163600,.fork [.tip 246110480,.tip 208315664,.tip 112179728,.tip 242571536],.fork [.tip 246092816,.tip 100074768,.tip 104168720,.tip 246068240],.tip 238384161,.tip 99653904],.fork [.tip 116599312,.tip 94722576,.tip 112024080,.tip 104163856,.tip 95115536,.tip 99654160],.fork [.tip 216820240,.tip 112023824,.tip 78332944,.tip 112024080,.tip 104163856,.tip 40659472],.tip 112167440]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_2_3 : Checked 4 [[5], [2], [3]] [[10], [11], [8]] [0, 1, 4, 6, 7, 9, 12, 13] := ⟨cp5_2_3, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_2_4 := Cert.fork [.tip 87391248,.tip 103397936,.fork [.tip 95131920,.tip 104149776,.tip 104159504,.fork [.tip 232960784,.tip 111917328,.tip 91697936,.tip 203461392],.tip 111883024,.tip 112024592],.fork [.tip 112171280,.tip 111500048,.fork [.tip 249603088,.tip 211051024,.tip 210534928,.tip 49087504],.fork [.tip 203891984,.tip 169107984,.tip 214983184,.tip 244660496],.tip 104160016,.tip 104168464],.fork [.tip 112171280,.tip 104151824,.fork [.tip 242686480,.tip 218936080,.tip 48526096,.tip 244808208],.fork [.tip 250550800,.tip 38843152,.tip 48927504,.tip 242530832],.tip 104308000,.tip 104168464],.fork [.tip 112171280,.tip 90726928,.fork [.tip 84845584,.tip 74793744,.tip 116697616,.tip 90203152],.fork [.tip 84845072,.tip 245916176,.tip 244668944,.tip 202146320],.tip 224682512,.tip 112167440],.fork [.tip 116635920,.tip 104145424,.tip 104308000,.tip 104308000,.tip 104104464,.tip 104307984],.tip 104168464]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_2_4 : Checked 4 [[5], [2], [4]] [[9], [11], [8]] [0, 1, 3, 6, 7, 10, 12, 13] := ⟨cp5_2_4, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_2_6 := Cert.fork [.tip 103398416,.tip 104308017,.fork [.tip 237976336,.tip 111629072,.fork [.tip 82535696,.tip 250520848,.tip 91708176,.tip 94853136],.fork [.tip 227971856,.tip 91710736,.tip 250311440,.tip 224563984],.tip 111891216,.tip 93550864],.fork [.tip 99042320,.tip 104147472,.fork [.tip 233514256,.tip 74908944,.tip 116742416,.tip 99567632],.fork [.tip 224822544,.tip 202581264,.tip 104311312,.tip 233518096],.fork [.tip 215003664,.tip 73708048,.tip 206852624,.tip 90505744],.tip 93536784],.fork [.tip 237970448,.tip 237844768,.fork [.tip 233071888,.tip 207906064,.tip 104309520,.tip 242580240],.fork [.tip 208569616,.tip 249595152,.tip 104313872,.tip 246379536],.tip 108243744,.tip 237802256],.fork [.tip 116488464,.tip 104147472,.fork [.tip 78325008,.tip 246064400,.tip 104311312,.tip 90641168],.fork [.tip 203994128,.tip 74794256,.tip 104311312,.tip 182613008],.tip 242575648,.tip 93411600],.tip 104229793,.tip 104100769]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_2_6 : Checked 4 [[5], [2], [6]] [[7], [11], [8]] [0, 1, 3, 4, 9, 10, 12, 13] := ⟨cp5_2_6, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_2_7 := Cert.fork [.tip 103398416,.tip 104308017,.fork [.tip 237976336,.tip 111631120,.tip 104160016,.tip 104160016,.tip 111893264,.tip 91322640],.fork [.tip 99042320,.tip 104147472,.fork [.tip 224699408,.tip 246380560,.tip 49226768,.tip 48776208],.fork [.tip 208307472,.tip 232821776,.tip 86817552,.tip 233472528],.tip 104168496,.tip 116488720],.fork [.tip 237970448,.tip 111508801,.fork [.tip 90481680,.tip 246356240,.tip 246195216,.tip 86000656],.fork [.tip 90604816,.tip 98599696,.tip 48526096,.tip 210666000],.tip 104106897,.tip 116486928],.fork [.tip 116488464,.tip 104151824,.fork [.tip 94856464,.tip 99382544,.tip 93807376,.tip 82776848],.fork [.tip 208450576,.tip 246375184,.tip 93807376,.tip 232944656],.tip 78263232,.tip 237992208],.fork [.tip 242579728,.tip 104151568,.tip 87399472,.tip 87399472,.tip 87370800,.tip 116632336],.tip 104100769]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_2_7 : Checked 4 [[5], [2], [7]] [[6], [11], [8]] [0, 1, 3, 4, 9, 10, 12, 13] := ⟨cp5_2_7, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_2_9 := Cert.fork [.tip 103398416,.tip 103397936,.fork [.tip 91437840,.tip 111637264,.tip 111900944,.tip 104160016,.tip 91173648,.tip 111903760],.fork [.tip 104306960,.tip 104147728,.fork [.tip 227058704,.tip 218669840,.tip 218653712,.tip 242525200],.fork [.tip 203703568,.tip 22061840,.tip 76186384,.tip 244803856],.tip 104162320,.tip 104301584],.fork [.tip 104306960,.tip 111503888,.fork [.tip 242686480,.tip 17609488,.tip 210268944,.tip 44779536],.fork [.tip 208351760,.tip 22065936,.tip 22172432,.tip 48968208],.tip 104163856,.tip 104301584],.fork [.tip 104306960,.tip 82789136,.fork [.tip 227451920,.tip 74808080,.tip 99383312,.tip 232809488],.fork [.tip 25866768,.tip 99562512,.tip 31872016,.tip 202150416],.tip 233513744,.tip 116431632],.fork [.tip 116632336,.tip 104147728,.tip 87397424,.tip 112098208,.tip 104162320,.tip 244413456],.tip 104100769]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_2_9 : Checked 4 [[5], [2], [9]] [[4], [11], [8]] [0, 1, 3, 6, 7, 10, 12, 13] := ⟨cp5_2_9, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_2_10 := Cert.fork [.tip 87530256,.tip 104155920,.fork [.tip 104306960,.tip 78215952,.fork [.tip 215253776,.tip 82778384,.tip 86850320,.tip 233079568],.fork [.tip 208426256,.tip 99549712,.tip 86991888,.tip 85420048],.tip 99432720,.tip 116431632],.fork [.tip 104306960,.tip 104147728,.fork [.tip 242688784,.tip 202024208,.tip 246174224,.tip 48694032],.fork [.tip 242684944,.tip 246351120,.tip 116748816,.tip 47649808],.tip 78486849,.tip 116431120],.fork [.tip 104306960,.tip 111508240,.tip 104297232,.tip 104297232,.tip 104168208,.tip 236157200],.fork [.tip 104306960,.tip 78608912,.tip 104299024,.fork [.tip 208421648,.tip 246380560,.tip 99370000,.tip 228615184],.tip 99571984,.tip 236157456],.fork [.tip 249914128,.tip 104167696,.tip 94848016,.tip 104167952,.tip 104162192,.tip 244409104],.tip 104307472]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_2_10 : Checked 4 [[5], [2], [10]] [[3], [11], [8]] [0, 1, 4, 6, 7, 9, 12, 13] := ⟨cp5_2_10, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_2_12 := Cert.fork [.tip 116632336,.tip 104155920,.tip 104155920,.fork [.tip 249907984,.tip 111495952,.tip 78215952,.tip 111770384,.tip 111769872,.tip 242567952],.fork [.tip 242690832,.tip 104147728,.tip 78607120,.tip 112161552,.tip 104167696,.tip 116632336],.fork [.tip 116632336,.tip 111507984,.tip 112163344,.tip 104168208,.tip 112149520,.tip 246371344],.tip 99699745,.tip 116632336]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_2_12 : Checked 4 [[5], [2], [12]] [[1], [11], [8]] [0, 3, 4, 6, 7, 9, 10, 13] := ⟨cp5_2_12, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_2_13 := Cert.fork [.tip 111910160,.tip 104153776,.tip 111694512,.tip 104092336,.tip 104092336,.tip 99704097,.tip 104303120,.tip 116632080]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_2_13 : Checked 4 [[5], [2], [13]] [[0], [11], [8]] [1, 3, 4, 6, 7, 9, 10, 12] := ⟨cp5_2_13, by decide +kernel⟩
theorem p5_2 : Pass 5 [[5], [2]] [[11], [8]] [0, 1, 3, 4, 6, 7, 9, 10, 12, 13] := by
  apply branch
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact passed p5_2_0
  · exact passed p5_2_1
  · exact passed p5_2_3
  · exact passed p5_2_4
  · exact passed p5_2_6
  · exact passed p5_2_7
  · exact passed p5_2_9
  · exact passed p5_2_10
  · exact passed p5_2_12
  · exact passed p5_2_13
set_option maxRecDepth 4096 in
def cp5_3_0 := Cert.fork [.tip 103513360,.tip 95529504,.tip 95906320,.tip 95529504,.tip 95529504,.tip 104299553,.tip 104299553,.tip 112426256]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_3_0 : Checked 4 [[5], [3], [0]] [[13], [10], [8]] [1, 2, 4, 6, 7, 9, 11, 12] := ⟨cp5_3_0, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_3_1 := Cert.fork [.tip 112441872,.tip 95529504,.fork [.tip 250583568,.tip 112429328,.tip 112433424,.tip 111702816,.tip 108078096,.tip 250583568],.tip 95531808,.fork [.tip 250583312,.tip 108079632,.tip 112429328,.tip 111704720,.tip 112429584,.tip 108493840],.fork [.tip 250583312,.tip 112429328,.tip 112433424,.tip 88373904,.tip 112428048,.tip 108493840],.fork [.tip 250583312,.tip 103228176,.tip 95529248,.tip 95529248,.tip 104110624,.tip 250577936],.tip 95447584]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_3_1 : Checked 4 [[5], [3], [1]] [[12], [10], [8]] [0, 2, 4, 6, 7, 9, 11, 13] := ⟨cp5_3_1, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_3_2 := Cert.fork [.tip 104167968,.tip 112024352,.fork [.tip 94869776,.tip 94845472,.tip 103654177,.tip 104166432,.tip 112294160,.tip 103778576],.fork [.tip 94869776,.tip 94861600,.fork [.tip 242161936,.tip 78291728,.tip 85263120,.tip 242169872],.tip 103657505,.tip 104168224,.tip 104162336],.fork [.tip 94869776,.tip 112290320,.fork [.tip 232872464,.tip 78337296,.tip 77023248,.tip 242041616],.tip 112292624,.tip 112290320,.tip 103782672],.fork [.tip 94869776,.tip 82663712,.tip 104163872,.tip 112022560,.tip 112294160,.tip 103778576],.tip 104168224,.fork [.tip 250554896,.tip 112294928,.tip 112294928,.tip 112294928,.tip 112294928,.tip 100100624]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_3_2 : Checked 4 [[5], [3], [2]] [[11], [10], [8]] [0, 1, 4, 6, 7, 9, 12, 13] := ⟨cp5_3_2, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_3_4 := Cert.fork [.tip 87141168,.fork [.tip 87014416,.tip 87001360,.tip 87005456,.tip 103382032,.tip 99689488,.tip 87014416],.fork [.tip 103258384,.tip 103361296,.tip 103381264,.tip 112282384,.tip 86849808,.tip 87001360],.fork [.tip 99826448,.tip 103113488,.tip 112294928,.tip 103778576,.tip 112288528,.tip 103783184],.fork [.tip 99826448,.tip 112274192,.tip 103782928,.tip 103782928,.fork [.tip 250550544,.tip 90912016,.tip 44516112,.tip 100083728],.tip 103783184],.fork [.tip 241523216,.tip 103113488,.tip 112290320,.tip 112290320,.tip 86450960,.tip 108091920],.fork [.tip 250821136,.tip 99691024,.tip 103782672,.tip 112294928,.tip 237577232,.tip 100112912],.tip 111965089]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_3_4 : Checked 4 [[5], [3], [4]] [[9], [10], [8]] [0, 1, 2, 6, 7, 11, 12, 13] := ⟨cp5_3_4, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_3_6 := Cert.fork [.tip 87141169,.tip 103394096,.fork [.tip 82934032,.tip 86465296,.fork [.tip 208610576,.tip 232957200,.tip 241739792,.tip 99563536],.tip 104159536,.tip 103504656,.tip 103516944],.fork [.tip 82925840,.tip 112274192,.tip 104147776,.tip 104166288,.tip 86803344,.tip 104106640],.fork [.tip 103258384,.tip 112274192,.tip 111508032,.fork [.tip 98607632,.tip 99550224,.tip 237990672,.tip 250774032],.tip 78988096,.tip 78992576],.fork [.tip 237971984,.tip 112278288,.fork [.tip 229328144,.tip 202286352,.tip 49103632,.tip 229333008],.fork [.tip 229328144,.tip 202269968,.tip 229143312,.tip 90903568],.tip 112421392,.tip 237852944],.fork [.tip 250819088,.tip 82792976,.tip 237842960,.tip 108098064,.tip 108231184,.tip 112277792],.tip 104098721]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_3_6 : Checked 4 [[5], [3], [6]] [[7], [10], [8]] [0, 1, 2, 4, 9, 11, 12, 13] := ⟨cp5_3_6, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_3_7 := Cert.fork [.tip 104287025,.fork [.tip 250821392,.tip 91306768,.tip 91306768,.tip 103521040,.tip 112286736,.tip 91724560],.fork [.tip 83049232,.tip 86465296,.tip 112286480,.tip 112286480,.tip 112286224,.tip 91453712],.fork [.tip 82925840,.tip 111493952,.fork [.tip 233260304,.tip 242160656,.tip 250631184,.tip 49232400],.tip 104284817,.tip 84951952,.tip 110185360],.fork [.tip 103258384,.tip 93463440,.tip 104151616,.fork [.tip 98731280,.tip 241206544,.tip 108496912,.tip 250701072],.tip 111764288,.tip 110193296],.fork [.tip 83049232,.tip 89015488,.fork [.tip 224698896,.tip 202286352,.tip 77030160,.tip 224854544],.fork [.tip 233349648,.tip 202269968,.tip 49050384,.tip 182616592],.tip 78228288,.tip 104166560],.fork [.tip 250821392,.tip 237328912,.tip 108083984,.tip 112433936,.tip 237730320,.tip 108501776],.tip 109996961]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_3_7 : Checked 4 [[5], [3], [7]] [[6], [10], [8]] [0, 1, 2, 4, 9, 11, 12, 13] := ⟨cp5_3_7, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_3_9 := Cert.fork [.tip 87145009,.fork [.tip 91724048,.tip 103516432,.tip 103520528,.tip 112286736,.tip 91300880,.tip 103529488],.fork [.tip 103258384,.tip 112281872,.fork [.tip 249640208,.tip 202675216,.tip 224433168,.tip 237438992],.fork [.tip 206869520,.tip 211174160,.tip 82199312,.tip 81826832],.tip 103364880,.tip 103516432],.fork [.tip 83044880,.tip 112272144,.fork [.tip 90387472,.tip 208163856,.tip 250698256,.tip 216077328],.tip 112429328,.fork [.tip 246096656,.tip 211198736,.tip 42496528,.tip 67662352],.tip 104106640],.fork [.tip 103258384,.fork [.tip 249844240,.tip 208188688,.tip 48780304,.tip 83309840],.tip 112433680,.tip 112433680,.tip 112362416,.tip 110186896],.fork [.tip 83048976,.tip 112272144,.fork [.tip 237270288,.tip 219452432,.tip 31495184,.tip 82511888],.fork [.tip 240423952,.tip 208348432,.tip 250829072,.tip 224433168],.tip 103228176,.tip 78324272],.fork [.tip 83335696,.tip 108079632,.tip 112433424,.tip 86868768,.tip 237577232,.tip 108501520],.tip 104100769]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_3_9 : Checked 4 [[5], [3], [9]] [[4], [10], [8]] [0, 1, 2, 6, 7, 11, 12, 13] := ⟨cp5_3_9, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_3_11 := Cert.fork [.fork [.tip 108477200,.tip 112433680,.tip 112433680,.tip 112433680,.tip 112433680,.tip 112442128],.tip 87384624,.fork [.tip 103258384,.tip 112294672,.tip 104217008,.fork [.tip 180917264,.tip 108361744,.tip 227955728,.tip 233382928],.tip 103774480,.tip 104106640],.fork [.tip 103258384,.tip 112294672,.fork [.tip 241398288,.tip 202023696,.tip 44188432,.tip 242160144],.fork [.tip 241398288,.tip 94913296,.tip 44188432,.tip 232936464],.tip 112294672,.tip 110187664],.fork [.tip 103258384,.tip 112294672,.fork [.tip 224809744,.tip 218805008,.tip 220353296,.tip 214463248],.fork [.tip 241398288,.tip 108356112,.tip 227873296,.tip 232150032],.tip 112294672,.tip 104108464],.fork [.tip 103258384,.tip 112294672,.tip 104159664,.fork [.tip 21533712,.tip 246354960,.tip 227873296,.tip 228869136],.tip 103774480,.tip 78470464],.tip 104161952,.tip 104100513]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_3_11 : Checked 4 [[5], [3], [11]] [[2], [10], [8]] [0, 1, 4, 6, 7, 9, 12, 13] := ⟨cp5_3_11, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_3_12 := Cert.fork [.tip 87399696,.fork [.tip 212818704,.tip 103504144,.tip 90781968,.tip 103498768,.tip 112286224,.tip 237984528],.fork [.tip 250821136,.tip 112429328,.tip 112433424,.tip 95785760,.tip 112428048,.tip 79010592],.fork [.tip 83335440,.tip 112429328,.tip 108077840,.tip 112427792,.tip 78861088,.tip 107434784],.fork [.tip 83335440,.tip 108079632,.tip 112429328,.tip 95783200,.tip 112429584,.tip 112407584],.fork [.tip 103267344,.tip 112429328,.tip 112433424,.tip 87106336,.tip 112428048,.tip 111778592],.fork [.tip 212822544,.tip 78324496,.tip 112281872,.tip 112280592,.tip 112280336,.tip 237988368],.tip 86879264]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_3_12 : Checked 4 [[5], [3], [12]] [[1], [10], [8]] [0, 2, 4, 6, 7, 9, 11, 13] := ⟨cp5_3_12, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_3_13 := Cert.fork [.tip 112286992,.tip 104153776,.tip 104153776,.tip 104090288,.tip 104090288,.tip 95832768,.tip 104223665,.tip 95005728]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_3_13 : Checked 4 [[5], [3], [13]] [[0], [10], [8]] [1, 2, 4, 6, 7, 9, 11, 12] := ⟨cp5_3_13, by decide +kernel⟩
theorem p5_3 : Pass 5 [[5], [3]] [[10], [8]] [0, 1, 2, 4, 6, 7, 9, 11, 12, 13] := by
  apply branch
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact passed p5_3_0
  · exact passed p5_3_1
  · exact passed p5_3_2
  · exact passed p5_3_4
  · exact passed p5_3_6
  · exact passed p5_3_7
  · exact passed p5_3_9
  · exact passed p5_3_11
  · exact passed p5_3_12
  · exact passed p5_3_13
set_option maxRecDepth 4096 in
def cp5_4_0 := Cert.fork [.tip 95649040,.tip 112286496,.tip 112286496,.tip 95787808,.tip 95787808,.tip 95787808,.tip 95787808,.tip 95649040]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_4_0 : Checked 4 [[5], [4], [0]] [[13], [9], [8]] [1, 2, 3, 6, 7, 10, 11, 12] := ⟨cp5_4_0, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_4_1 := Cert.fork [.tip 87276048,.tip 95783456,.tip 95783456,.fork [.tip 83327248,.tip 103111712,.tip 95783200,.tip 112426273,.tip 103516448,.tip 112442128],.fork [.tip 83327248,.tip 112278560,.tip 95783200,.tip 112426273,.tip 112429344,.tip 112442128],.fork [.tip 83327248,.tip 103053600,.tip 116361744,.tip 116361744,.tip 229333264,.tip 250431760],.fork [.tip 250583312,.tip 112278048,.tip 95788064,.tip 95788064,.tip 116345104,.tip 108493840],.tip 87397296]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_4_1 : Checked 4 [[5], [4], [1]] [[12], [9], [8]] [0, 2, 3, 6, 7, 10, 11, 13] := ⟨cp5_4_1, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_4_2 := Cert.fork [.tip 112040736,.tip 112020512,.tip 112036384,.fork [.tip 112433424,.tip 78354720,.tip 112040480,.fork [.tip 232868112,.tip 73446672,.tip 228922384,.tip 85272592],.tip 95509536,.tip 95652112],.fork [.tip 112433424,.tip 103258400,.fork [.tip 78332688,.tip 219591440,.tip 233116432,.tip 78332688],.fork [.tip 204161808,.tip 202814224,.tip 220369680,.tip 44778256],.tip 112040992,.tip 95652112],.fork [.tip 112433424,.tip 229327376,.tip 112285968,.tip 95503136,.tip 82518544,.tip 108090384],.tip 95785888,.tip 112040736]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_4_2 : Checked 4 [[5], [4], [2]] [[11], [9], [8]] [0, 1, 3, 6, 7, 10, 12, 13] := ⟨cp5_4_2, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_4_3 := Cert.fork [.tip 87395120,.tip 87395120,.fork [.tip 112278544,.tip 112290320,.tip 103635216,.tip 112290320,.tip 94976272,.tip 95130640],.fork [.tip 103119120,.tip 112294928,.tip 112290112,.tip 112294160,.tip 112294928,.tip 99828512],.fork [.tip 78586640,.tip 112294928,.tip 112294416,.tip 112294416,.tip 112294928,.tip 112288528],.fork [.tip 78616848,.tip 103635472,.tip 112294160,.tip 112286240,.tip 95115536,.tip 112432144],.fork [.tip 100088336,.tip 78330400,.tip 112292001,.tip 112292001,.tip 112015632,.tip 103791120],.tip 112288673]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_4_3 : Checked 4 [[5], [4], [3]] [[10], [9], [8]] [0, 1, 2, 6, 7, 11, 12, 13] := ⟨cp5_4_3, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_4_6 := Cert.fork [.tip 87395120,.tip 87395120,.fork [.tip 91437584,.tip 103107392,.tip 112286512,.tip 112285968,.tip 112280624,.tip 91441424],.fork [.tip 112277776,.tip 112429584,.tip 112286512,.tip 112285968,.tip 112429584,.tip 85025680],.fork [.tip 112277776,.tip 112274240,.tip 103248704,.tip 86471488,.tip 112288912,.tip 78987568],.fork [.tip 103258384,.tip 112274240,.tip 112228929,.tip 112407312,.fork [.tip 250811408,.tip 112411152,.tip 112411152,.tip 108496144],.tip 112429328],.fork [.tip 103266576,.tip 103117728,.tip 112274336,.fork [.tip 223122448,.tip 219047184,.tip 108100112,.tip 72127504],.tip 112292768,.tip 78228528],.tip 112225185]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_4_6 : Checked 4 [[5], [4], [6]] [[7], [9], [8]] [0, 1, 2, 3, 10, 11, 12, 13] := ⟨cp5_4_6, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_4_7 := Cert.fork [.fork [.tip 108484880,.tip 111893520,.tip 111888656,.tip 111893536,.tip 111893520,.tip 87275792],.fork [.tip 86489360,.tip 112278064,.tip 87394608,.fork [.tip 38953744,.tip 225387792,.tip 216175376,.tip 38953744],.tip 112237104,.tip 112286992],.fork [.tip 91437584,.tip 112273984,.fork [.tip 99293968,.tip 211198992,.tip 233112592,.tip 246127120],.tip 112285968,.tip 112280624,.tip 91441424],.fork [.tip 112277776,.tip 112429584,.tip 112281920,.tip 88767120,.tip 112429584,.tip 85025680],.fork [.tip 112277776,.tip 111764624,.tip 103052096,.tip 112226960,.tip 78209328,.tip 78987568],.fork [.tip 103258384,.tip 111506337,.tip 112350368,.tip 112407312,.tip 78228288,.tip 112429328],.fork [.tip 103266576,.tip 112276384,.tip 87122320,.tip 87370544,.tip 87370544,.tip 87387184],.fork [.tip 112441872,.tip 87385136,.tip 87385136,.tip 87370544,.tip 86354736,.tip 108484880]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_4_7 : Checked 4 [[5], [4], [7]] [[6], [9], [8]] [0, 1, 2, 3, 10, 11, 12, 13] := ⟨cp5_4_7, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_4_10 := Cert.fork [.fork [.tip 250181904,.tip 111893520,.tip 111892752,.tip 95640608,.tip 111893520,.tip 87272208],.fork [.tip 86489360,.tip 84894752,.fork [.tip 229024528,.tip 91448080,.tip 103514896,.tip 236415248],.fork [.tip 241399056,.tip 91449616,.tip 103516432,.tip 250657552],.tip 91044112,.tip 103524624],.fork [.tip 78354704,.tip 103381776,.tip 112285968,.tip 112284592,.tip 99432720,.tip 112432144],.fork [.tip 112277776,.fork [.tip 83043088,.tip 237519632,.tip 86000400,.tip 241476368],.tip 112294210,.fork [.tip 108495632,.tip 90395920,.tip 94943760,.tip 73417488],.fork [.tip 250807056,.tip 210387728,.tip 67781392,.tip 250651408],.tip 112171552],.fork [.tip 103228176,.tip 112276400,.fork [.tip 218796816,.tip 223646736,.tip 67671056,.tip 250827536],.tip 107688464,.fork [.tip 241246992,.tip 233325328,.tip 220218128,.tip 250652944],.tip 99779360],.fork [.tip 112278544,.tip 103774736,.tip 112337568,.fork [.tip 219063312,.tip 246355216,.tip 233351184,.tip 73425936],.tip 99571984,.tip 112432144],.fork [.tip 83311120,.tip 91044384,.fork [.tip 233469200,.tip 108091920,.tip 237730320,.tip 236417808],.fork [.tip 219051280,.tip 237717776,.tip 91179280,.tip 49050384],.tip 116209936,.tip 112441872],.fork [.tip 246364688,.tip 112036128,.tip 95650592,.tip 95656224,.tip 87387168,.tip 108362256]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_4_10 : Checked 4 [[5], [4], [10]] [[3], [9], [8]] [0, 1, 2, 6, 7, 11, 12, 13] := ⟨cp5_4_10, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_4_11 := Cert.fork [.tip 87397040,.tip 112294448,.fork [.tip 112433424,.tip 112284432,.tip 112280112,.tip 112286512,.tip 86455056,.tip 112432144],.fork [.tip 112433424,.tip 103107392,.fork [.tip 208425488,.tip 18261008,.tip 67781648,.tip 237466128],.fork [.tip 82072080,.tip 210285840,.tip 210392080,.tip 44511760],.tip 94743104,.tip 112429328],.fork [.tip 112433424,.tip 95131936,.fork [.tip 233456400,.tip 18264848,.tip 67785488,.tip 67781392],.fork [.tip 224805648,.tip 18264848,.tip 21664528,.tip 210387728],.tip 94723104,.tip 112429328],.fork [.tip 95771440,.tip 112286224,.tip 112285968,.tip 112280496,.tip 86464784,.tip 108090384],.tip 112292768,.fork [.tip 250821136,.tip 103183024,.tip 86878512,.tip 105796016,.tip 86878512,.tip 108501520]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_4_11 : Checked 4 [[5], [4], [11]] [[2], [9], [8]] [0, 1, 3, 6, 7, 10, 12, 13] := ⟨cp5_4_11, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_4_12 := Cert.fork [.tip 111779088,.fork [.tip 83187984,.tip 86342448,.tip 112282416,.tip 112282416,.tip 86850352,.tip 112437776],.fork [.tip 83311120,.tip 95713568,.tip 112284080,.tip 112284080,.tip 111753488,.tip 112437520],.fork [.tip 103266576,.tip 95914272,.fork [.tip 69669904,.tip 227063056,.tip 246376464,.tip 94704656],.fork [.tip 73433872,.tip 82097424,.tip 229061648,.tip 44073744],.tip 95763488,.tip 94743584],.fork [.tip 103266576,.tip 111905056,.fork [.tip 204153616,.tip 216552720,.tip 233261072,.tip 78185232],.fork [.tip 73483024,.tip 233518352,.tip 233518096,.tip 44630800],.tip 111500320,.tip 94743584],.fork [.tip 103266576,.tip 95770912,.fork [.tip 86455568,.tip 88650768,.tip 214590480,.tip 44644624],.fork [.tip 204125200,.tip 95048720,.tip 95048720,.tip 93671952],.tip 111892752,.tip 108349712],.fork [.tip 103266576,.tip 95009312,.tip 95009824,.tip 95009824,.tip 87374368,.tip 78228512],.tip 86879264]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_4_12 : Checked 4 [[5], [4], [12]] [[1], [9], [8]] [0, 2, 3, 6, 7, 10, 11, 13] := ⟨cp5_4_12, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_4_13 := Cert.fork [.tip 112286992,.tip 103305904,.tip 103305904,.tip 112218800,.tip 112218800,.tip 95767600,.tip 112218800,.tip 95005744]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_4_13 : Checked 4 [[5], [4], [13]] [[0], [9], [8]] [1, 2, 3, 6, 7, 10, 11, 12] := ⟨cp5_4_13, by decide +kernel⟩
theorem p5_4 : Pass 5 [[5], [4]] [[9], [8]] [0, 1, 2, 3, 6, 7, 10, 11, 12, 13] := by
  apply branch
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact passed p5_4_0
  · exact passed p5_4_1
  · exact passed p5_4_2
  · exact passed p5_4_3
  · exact passed p5_4_6
  · exact passed p5_4_7
  · exact passed p5_4_10
  · exact passed p5_4_11
  · exact passed p5_4_12
  · exact passed p5_4_13
set_option maxRecDepth 4096 in
def cp5_6_0 := Cert.fork [.tip 116370448,.tip 112159760,.tip 95771424,.fork [.tip 234174736,.tip 116341264,.tip 95783456,.tip 95783456,.tip 112163344,.tip 234174736],.fork [.tip 246495504,.tip 229847824,.tip 112159760,.tip 112159760,.tip 229716752,.tip 234195216],.fork [.tip 246651152,.tip 116234512,.tip 112159760,.tip 112159760,.tip 112159760,.tip 234200080],.tip 112159760,.tip 95781664]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_6_0 : Checked 4 [[5], [6], [0]] [[13], [7], [8]] [1, 2, 3, 4, 9, 10, 11, 12] := ⟨cp5_6_0, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_6_1 := Cert.fork [.tip 86874656,.fork [.tip 250559504,.tip 229853456,.tip 95766816,.tip 95767585,.tip 107684880,.tip 250453008],.fork [.tip 250558992,.tip 111754304,.tip 99566096,.tip 99566096,.tip 111555504,.tip 100100368],.fork [.tip 112179984,.tip 95758880,.tip 95766816,.tip 112286497,.tip 95766816,.tip 100101136],.fork [.tip 100104464,.tip 111708592,.tip 112278305,.tip 95787809,.tip 99457552,.tip 100101136],.fork [.tip 100104464,.tip 95758912,.tip 99455760,.tip 99455760,.tip 99453200,.tip 250448144],.fork [.tip 250559504,.tip 112278305,.tip 99453456,.tip 99453456,.tip 229843984,.tip 250453008],.tip 87397296]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_6_1 : Checked 4 [[5], [6], [1]] [[12], [7], [8]] [0, 2, 3, 4, 9, 10, 11, 13] := ⟨cp5_6_1, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_6_2 := Cert.fork [.tip 87390752,.fork [.tip 99571984,.tip 94975008,.tip 95783216,.tip 86998322,.tip 95781936,.tip 246381072],.fork [.tip 91200032,.tip 94734880,.tip 95509280,.tip 95509280,.tip 95509280,.tip 112015632],.fork [.tip 99041808,.tip 94739232,.tip 95509280,.tip 103512352,.tip 95509280,.tip 94847504],.fork [.tip 112145168,.tip 94739232,.tip 95642400,.tip 107772192,.tip 95642656,.tip 112034848],.fork [.tip 112040736,.tip 78866976,.tip 95644192,.tip 95644192,.tip 112036384,.tip 112015632],.fork [.tip 99432720,.tip 94860320,.tip 95783328,.fork [.tip 232862736,.tip 220226832,.tip 233338128,.tip 95646736],.tip 107955216,.tip 95643920],.tip 95710369]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_6_2 : Checked 4 [[5], [6], [2]] [[11], [7], [8]] [0, 1, 3, 4, 9, 10, 12, 13] := ⟨cp5_6_2, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_6_3 := Cert.fork [.tip 87390752,.tip 87387185,.fork [.tip 78469664,.tip 111754272,.tip 112020528,.tip 95000880,.tip 112020528,.tip 87071536],.fork [.tip 112036416,.tip 95509568,.tip 95496768,.tip 112277792,.tip 79010880,.tip 95455888],.fork [.tip 78998592,.tip 112041024,.tip 95494976,.tip 112277792,.tip 112286784,.tip 112034960],.fork [.tip 85146416,.tip 111639584,.tip 112284448,.tip 112284448,.tip 116361760,.tip 95458448],.fork [.tip 87393328,.tip 112012448,.tip 112036256,.tip 112038049,.tip 112018576,.tip 116754704],.tip 111963297]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_6_3 : Checked 4 [[5], [6], [3]] [[10], [7], [8]] [0, 1, 2, 4, 9, 11, 12, 13] := ⟨cp5_6_3, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_6_4 := Cert.fork [.tip 87387184,.tip 87387185,.fork [.tip 78215968,.tip 78212160,.tip 87129152,.tip 111774608,.tip 111772720,.tip 111770400],.fork [.tip 94994752,.tip 111503920,.tip 112290352,.tip 95106080,.tip 79003968,.tip 87064976],.fork [.tip 111712816,.tip 111504448,.tip 112153376,.tip 224826144,.tip 78990400,.tip 78993968],.fork [.tip 78998592,.tip 111504448,.tip 87245360,.tip 110048032,.tip 78228544,.tip 95460240],.fork [.tip 78740000,.tip 94736800,.tip 112036256,.tip 87367984,.tip 112036256,.tip 116754704],.tip 111963297]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_6_4 : Checked 4 [[5], [6], [4]] [[9], [7], [8]] [0, 1, 2, 3, 10, 11, 12, 13] := ⟨cp5_6_4, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_6_9 := Cert.fork [.fork [.tip 87111952,.tip 111512368,.tip 112271664,.tip 220551456,.tip 111773968,.tip 87393328],.fork [.tip 116742416,.tip 87370800,.tip 87394608,.tip 95689122,.tip 112232752,.tip 112237104],.fork [.tip 111496240,.tip 111496256,.tip 111772208,.tip 87054640,.tip 111772720,.tip 111772720],.fork [.tip 78990400,.tip 111496256,.tip 112280112,.tip 99562528,.tip 111772816,.tip 111772816],.fork [.tip 94935600,.tip 87064976,.tip 91181856,.tip 224826144,.tip 78469680,.tip 112024112],.fork [.tip 79006528,.fork [.tip 103109648,.tip 220361232,.tip 206475792,.tip 116886032],.fork [.tip 116880656,.tip 210539024,.tip 210539024,.tip 116885520],.tip 87251248,.tip 78228544,.tip 111495968],.fork [.tip 87393328,.tip 111514016,.tip 95762738,.tip 87367984,.tip 86875185,.tip 116754704],.fork [.tip 116742416,.tip 95781936,.tip 95781936,.tip 95759408,.tip 86879280,.tip 116742416]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_6_9 : Checked 4 [[5], [6], [9]] [[4], [7], [8]] [0, 1, 2, 3, 10, 11, 12, 13] := ⟨cp5_6_9, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_6_10 := Cert.fork [.tip 93220002,.fork [.tip 116742416,.tip 87370800,.tip 87394608,.tip 111825328,.tip 87399729,.tip 79010336],.fork [.tip 112024096,.tip 111496256,.tip 95581344,.tip 111778096,.tip 111774609,.tip 78998048],.fork [.tip 79006272,.tip 78732352,.tip 103111488,.tip 101671232,.tip 95788096,.tip 112233104],.fork [.tip 112018464,.tip 111516736,.tip 76511808,.tip 91177280,.tip 112286784,.tip 78998048],.fork [.tip 94935344,.tip 95005840,.tip 95001136,.tip 87251248,.tip 95005760,.tip 78998048],.fork [.tip 95781936,.tip 86875441,.tip 86883120,.fork [.tip 224821776,.tip 214721808,.tip 164917776,.tip 232948240],.tip 86878512,.tip 86879280],.tip 86985778]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_6_10 : Checked 4 [[5], [6], [10]] [[3], [7], [8]] [0, 1, 2, 4, 9, 11, 12, 13] := ⟨cp5_6_10, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_6_11 := Cert.fork [.fork [.tip 103627024,.tip 87128336,.tip 87122960,.tip 111774480,.tip 111774480,.tip 94738976],.fork [.tip 246241552,.tip 103516432,.tip 87394608,.fork [.tip 208482832,.tip 242025744,.tip 206979856,.tip 242029072],.tip 103515152,.tip 246242320],.fork [.tip 40983072,.tip 111496256,.tip 112281904,.tip 94663584,.tip 94743616,.tip 112015632],.fork [.tip 112146960,.tip 111512128,.tip 103437488,.tip 95451424,.tip 94743616,.tip 112015888],.fork [.tip 112145168,.tip 95783568,.tip 112419648,.tip 95508768,.tip 79006272,.tip 78466112],.fork [.tip 95770928,.tip 95767696,.tip 111895360,.tip 94976560,.tip 78990400,.tip 112015632],.fork [.tip 116750608,.tip 225287218,.tip 99314738,.tip 99314738,.tip 108217360,.tip 103778576],.fork [.tip 246241552,.tip 112294160,.tip 103760912,.tip 112294416,.tip 94870048,.tip 246508048]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_6_11 : Checked 4 [[5], [6], [11]] [[2], [7], [8]] [0, 1, 3, 4, 9, 10, 12, 13] := ⟨cp5_6_11, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_6_12 := Cert.fork [.tip 112228896,.fork [.tip 116750608,.tip 97158336,.tip 229989682,.tip 229989682,.tip 107684880,.tip 116747280],.fork [.tip 246364688,.tip 111496369,.tip 95633936,.tip 95633936,.tip 94739489,.tip 246253840],.fork [.tip 116750608,.tip 111512241,.tip 112284337,.tip 112284337,.fork [.tip 95619600,.tip 89167120,.tip 103453968,.tip 95504400],.tip 116747280],.fork [.tip 112280608,.tip 95648272,.tip 112276145,.tip 95766816,.tip 95648272,.tip 116747280],.fork [.tip 116750608,.tip 111901216,.tip 111499840,.tip 97149632,.tip 111901216,.tip 116746512],.fork [.tip 116750608,.tip 156140736,.tip 99179826,.tip 95004960,.tip 95004960,.tip 116747280],.tip 86879264]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_6_12 : Checked 4 [[5], [6], [12]] [[1], [7], [8]] [0, 2, 3, 4, 9, 10, 11, 13] := ⟨cp5_6_12, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_6_13 := Cert.fork [.tip 112228896,.tip 111694512,.tip 111694512,.tip 111694512,.fork [.tip 116734224,.tip 112145168,.tip 95765536,.tip 95771424,.tip 112014096,.tip 116734224],.fork [.tip 246651152,.tip 112040208,.tip 101266096,.tip 95004960,.tip 94719264,.tip 116759568],.tip 229591602,.tip 95005728]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_6_13 : Checked 4 [[5], [6], [13]] [[0], [7], [8]] [1, 2, 3, 4, 9, 10, 11, 12] := ⟨cp5_6_13, by decide +kernel⟩
theorem p5_6 : Pass 5 [[5], [6]] [[7], [8]] [0, 1, 2, 3, 4, 9, 10, 11, 12, 13] := by
  apply branch
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact passed p5_6_0
  · exact passed p5_6_1
  · exact passed p5_6_2
  · exact passed p5_6_3
  · exact passed p5_6_4
  · exact passed p5_6_9
  · exact passed p5_6_10
  · exact passed p5_6_11
  · exact passed p5_6_12
  · exact passed p5_6_13
set_option maxRecDepth 4096 in
def cp5_7_0 := Cert.fork [.tip 87398944,.tip 95771440,.tip 95771440,.fork [.tip 234301712,.tip 229587472,.tip 95643952,.tip 103043760,.tip 116226576,.tip 234174736],.fork [.tip 234301712,.tip 98906896,.tip 95758880,.tip 103305904,.tip 116224784,.tip 116369680],.fork [.tip 116373776,.tip 111901744,.tip 87392944,.tip 111896880,.tip 111901744,.tip 95781920],.fork [.tip 229619984,.tip 116226320,.tip 95763488,.tip 95914272,.tip 112272048,.tip 116227344],.tip 95781664]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_7_0 : Checked 4 [[5], [7], [0]] [[13], [6], [8]] [1, 2, 3, 4, 9, 10, 11, 12] := ⟨cp5_7_0, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_7_1 := Cert.fork [.tip 86874656,.fork [.tip 250444048,.tip 95766816,.tip 95923250,.tip 95923250,.tip 111896865,.tip 111772704],.fork [.tip 98908688,.tip 95771680,.tip 229589520,.tip 229589520,.tip 95771680,.tip 111772704],.fork [.tip 103496224,.tip 95758880,.tip 95766816,.tip 234207538,.tip 95766816,.tip 112280608],.fork [.tip 250444048,.tip 111708592,.tip 112276640,.tip 112284225,.tip 95717664,.tip 95781920],.fork [.tip 229583120,.tip 95763488,.tip 229397264,.tip 229397264,.tip 95788065,.tip 112237600],.fork [.tip 250444048,.tip 97334464,.tip 95841442,.tip 95841442,.tip 87372464,.tip 95781920],.tip 87392816]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_7_1 : Checked 4 [[5], [7], [1]] [[12], [6], [8]] [0, 2, 3, 4, 9, 10, 11, 13] := ⟨cp5_7_1, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_7_2 := Cert.fork [.tip 87390752,.fork [.tip 224741648,.tip 112022560,.tip 112024352,.tip 112024352,.tip 112024352,.tip 246381072],.fork [.tip 91200032,.tip 94723104,.tip 87260192,.tip 87260192,.tip 229069584,.tip 85162528],.fork [.tip 112018464,.tip 112016160,.tip 95509280,.tip 103512352,.tip 112024352,.tip 94935840],.fork [.tip 98906896,.tip 112016160,.tip 95642400,.tip 107772192,.tip 79006272,.tip 95718544],.fork [.tip 95787328,.tip 94862368,.tip 95648800,.tip 95648800,.tip 78990400,.tip 93551648],.fork [.tip 246380816,.tip 112234800,.fork [.tip 232850448,.tip 72131344,.tip 216179984,.tip 228664336],.fork [.tip 99554320,.tip 233349904,.tip 220374288,.tip 99423248],.tip 87396656,.tip 246376720],.fork [.tip 246380816,.tip 111769872,.tip 111770128,.tip 86983696,.tip 229349920,.tip 86993168]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_7_2 : Checked 4 [[5], [7], [2]] [[11], [6], [8]] [0, 1, 3, 4, 9, 10, 12, 13] := ⟨cp5_7_2, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_7_3 := Cert.fork [.tip 87390752,.fork [.tip 87252000,.tip 87386416,.tip 111754272,.tip 86915984,.tip 111764624,.tip 95459888],.fork [.tip 78470176,.tip 86473760,.tip 112020528,.tip 95000880,.tip 112020624,.tip 95132192],.fork [.tip 112020544,.tip 112036416,.tip 78725440,.tip 112170032,.tip 103322000,.tip 93408400],.fork [.tip 112036416,.tip 103322000,.tip 78668096,.tip 101597584,.tip 79006272,.tip 93424272],.fork [.tip 87071536,.tip 111502145,.tip 111964992,.tip 87251248,.tip 78228544,.tip 78224176],.fork [.tip 107445280,.tip 111960641,.tip 87397424,.fork [.tip 42894352,.tip 90772240,.tip 72262928,.tip 210666512],.tip 87370800,.tip 93350544],.tip 93220002]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_7_3 : Checked 4 [[5], [7], [3]] [[10], [6], [8]] [0, 1, 2, 4, 9, 11, 12, 13] := ⟨cp5_7_3, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_7_4 := Cert.fork [.fork [.tip 87251232,.tip 99312672,.tip 112012336,.tip 112034864,.tip 86989600,.tip 116742416],.fork [.tip 78740000,.tip 112016432,.tip 112009520,.tip 111769888,.tip 111975472,.tip 111774496],.fork [.tip 111495968,.tip 78212160,.tip 105142928,.tip 111767952,.tip 111766672,.tip 93428624],.fork [.tip 115686160,.tip 111503920,.tip 112024624,.tip 95106080,.tip 94994832,.tip 94932112],.fork [.tip 115686160,.tip 111504448,.tip 112153376,.tip 224826144,.tip 78990400,.tip 78993968],.fork [.tip 111508256,.tip 111504448,.tip 87245360,.tip 110048032,.tip 78228544,.tip 111971472],.fork [.tip 103758368,.tip 87399472,.tip 112009632,.tip 87394608,.tip 111516720,.tip 111969168],.fork [.tip 87393328,.tip 112157728,.tip 112230704,.tip 112271664,.tip 79004720,.tip 116738320]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_7_4 : Checked 4 [[5], [7], [4]] [[9], [6], [8]] [0, 1, 2, 3, 10, 11, 12, 13] := ⟨cp5_7_4, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_7_9 := Cert.fork [.fork [.tip 116742416,.tip 111512368,.tip 87370800,.tip 87393328,.tip 87395120,.tip 87393328],.fork [.tip 87398960,.tip 87374896,.tip 87367984,.tip 112204194,.tip 87333936,.tip 112237104],.fork [.tip 111774528,.tip 111496256,.tip 111772208,.tip 87054640,.fork [.tip 250172432,.tip 211960336,.tip 216154640,.tip 116741136],.tip 85035920],.fork [.tip 78990400,.tip 111496256,.tip 111903280,.tip 99562528,.tip 111772816,.tip 111709328],.fork [.tip 115681808,.tip 111509824,.tip 91181856,.tip 224826144,.tip 78469680,.tip 112024112],.fork [.tip 111765792,.fork [.tip 116724752,.tip 164774416,.tip 160842256,.tip 112286496],.tip 87126416,.tip 87251248,.tip 78228544,.tip 111495968],.fork [.tip 103758368,.tip 87399472,.tip 103701137,.tip 87394608,.tip 111516720,.tip 86346528],.tip 86879280]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_7_9 : Checked 4 [[5], [7], [9]] [[4], [6], [8]] [0, 1, 2, 3, 10, 11, 12, 13] := ⟨cp5_7_9, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_7_10 := Cert.fork [.fork [.tip 116742416,.tip 112023824,.tip 87394608,.tip 95783328,.tip 112237616,.tip 94738976],.fork [.tip 112417824,.tip 78740785,.tip 111754416,.tip 95787424,.tip 95759520,.tip 79010848],.fork [.tip 111778112,.tip 111496256,.tip 95581344,.tip 111778096,.tip 111825328,.tip 112171552],.fork [.tip 78990400,.tip 111512128,.tip 103506240,.tip 103054144,.tip 103322000,.tip 110185616],.fork [.tip 95455888,.tip 103322000,.tip 32457024,.tip 99783216,.tip 95783488,.tip 78998048],.fork [.tip 112024608,.tip 95005840,.tip 87266080,.tip 87266080,.tip 95005760,.tip 112024608],.fork [.tip 112409632,.tip 86879280,.tip 95786032,.tip 95787824,.tip 95759408,.tip 87399456],.tip 86879280]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_7_10 : Checked 4 [[5], [7], [10]] [[3], [6], [8]] [0, 1, 2, 4, 9, 11, 12, 13] := ⟨cp5_7_10, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_7_11 := Cert.fork [.fork [.tip 116742416,.tip 99179552,.tip 86926528,.tip 99324960,.tip 112276128,.tip 78863392],.fork [.tip 246360336,.tip 95782048,.fork [.tip 98791952,.tip 233071888,.tip 210674960,.tip 74265104],.fork [.tip 208474640,.tip 112436272,.tip 206980368,.tip 94597648],.tip 87331120,.tip 112237104],.fork [.tip 112142608,.tip 111496256,.tip 111776432,.tip 103052192,.tip 94739488,.tip 85038224],.fork [.tip 99041808,.tip 111512128,.tip 103437488,.tip 95451424,.tip 94743616,.tip 110185616],.fork [.tip 98906896,.tip 95503392,.tip 105411760,.tip 95508768,.tip 79006272,.tip 95503392],.fork [.tip 95503392,.tip 95509536,.tip 95509536,.tip 95509536,.tip 78732320,.tip 95509536],.fork [.tip 246241552,.tip 112234800,.tip 86985778,.tip 86985778,.tip 95785264,.tip 78212160],.tip 86879280]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_7_11 : Checked 4 [[5], [7], [11]] [[2], [6], [8]] [0, 1, 3, 4, 9, 10, 12, 13] := ⟨cp5_7_11, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_7_12 := Cert.fork [.tip 112228896,.fork [.tip 112236832,.tip 95643937,.fork [.tip 232850448,.tip 211854096,.tip 233219344,.tip 225248272],.fork [.tip 228668432,.tip 225223440,.tip 228762896,.tip 225260560],.tip 111823281,.tip 94743584],.fork [.tip 249903632,.tip 95918880,.tip 153901760,.tip 93012416,.tip 111647520,.tip 79006240],.fork [.tip 112179472,.fork [.tip 98776080,.tip 244757520,.tip 248796176,.tip 245576720],.fork [.tip 210780944,.tip 249864720,.tip 206980368,.tip 177226512],.fork [.tip 74088976,.tip 249864720,.tip 206984208,.tip 223364112],.fork [.tip 203457296,.tip 169255696,.tip 177488656,.tip 72647440],.tip 94743584],.fork [.tip 103323936,.tip 111708448,.tip 112276640,.tip 95766816,.tip 95758880,.tip 79006240],.fork [.tip 100083984,.tip 111909408,.tip 95771680,.tip 95771680,.tip 111909408,.tip 111778848],.fork [.tip 100084240,.tip 95009568,.tip 229596466,.tip 229596466,.tip 87374624,.tip 78228512],.tip 86879264]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_7_12 : Checked 4 [[5], [7], [12]] [[1], [6], [8]] [0, 2, 3, 4, 9, 10, 11, 13] := ⟨cp5_7_12, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_7_13 := Cert.fork [.tip 112228896,.tip 111692977,.fork [.tip 95781920,.tip 112237088,.tip 111692208,.tip 95783200,.tip 94743584,.tip 94743616],.fork [.tip 116861200,.tip 95781920,.tip 19223217,.tip 112278304,.tip 79004704,.tip 94747424],.fork [.tip 116861200,.tip 115684112,.tip 112280608,.tip 112286496,.tip 112280608,.tip 116734224],.fork [.tip 116881680,.tip 87393312,.tip 95005728,.tip 87394592,.tip 78228512,.tip 94719264],.fork [.tip 112236832,.tip 87399456,.tip 87399456,.tip 112278560,.tip 112278560,.tip 78232608],.tip 95005728]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_7_13 : Checked 4 [[5], [7], [13]] [[0], [6], [8]] [1, 2, 3, 4, 9, 10, 11, 12] := ⟨cp5_7_13, by decide +kernel⟩
theorem p5_7 : Pass 5 [[5], [7]] [[6], [8]] [0, 1, 2, 3, 4, 9, 10, 11, 12, 13] := by
  apply branch
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact passed p5_7_0
  · exact passed p5_7_1
  · exact passed p5_7_2
  · exact passed p5_7_3
  · exact passed p5_7_4
  · exact passed p5_7_9
  · exact passed p5_7_10
  · exact passed p5_7_11
  · exact passed p5_7_12
  · exact passed p5_7_13
set_option maxRecDepth 4096 in
def cp5_9_0 := Cert.fork [.tip 107985936,.tip 99331378,.fork [.tip 241652496,.tip 95758880,.tip 95771440,.tip 86450976,.tip 95765536,.tip 250827536],.fork [.tip 234325008,.tip 95758880,.tip 112040752,.tip 116204304,.tip 95765536,.tip 234330384],.fork [.tip 250815504,.tip 95759424,.tip 95758880,.tip 112041376,.tip 95782032,.tip 234330384],.tip 103391920,.tip 103391920,.tip 107985936]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_9_0 : Checked 4 [[5], [9], [0]] [[13], [4], [8]] [1, 2, 3, 6, 7, 10, 11, 12] := ⟨cp5_9_0, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_9_1 := Cert.fork [.tip 86874656,.fork [.tip 250559504,.tip 95766816,.tip 111778864,.tip 95767600,.tip 87262256,.tip 103267088],.fork [.tip 216615184,.tip 111909152,.tip 95771680,.tip 95771680,.tip 95771680,.tip 103267088],.fork [.tip 108493072,.tip 95758880,.fork [.tip 207946512,.tip 212145424,.tip 233120272,.tip 107914000],.fork [.tip 202703632,.tip 229586192,.tip 229585936,.tip 229024528],.tip 111708448,.tip 103267088],.fork [.tip 108493072,.tip 78732096,.fork [.tip 232850448,.tip 208213264,.tip 233325840,.tip 107914256],.fork [.tip 81831952,.tip 99300624,.tip 224822544,.tip 107820304],.tip 95717664,.tip 103267088],.fork [.tip 250554640,.tip 82868512,.tip 104160432,.tip 104160432,.tip 229333264,.tip 103267088],.fork [.tip 108493072,.tip 234047760,.tip 87004208,.tip 95503248,.tip 103382064,.tip 83328016],.tip 87138864]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_9_1 : Checked 4 [[5], [9], [1]] [[12], [4], [8]] [0, 2, 3, 6, 7, 10, 11, 13] := ⟨cp5_9_1, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_9_2 := Cert.fork [.tip 87391008,.fork [.tip 224754704,.tip 99689232,.tip 95902768,.tip 116630561,.tip 229606160,.tip 250567696],.fork [.tip 95124512,.tip 86283024,.tip 112024608,.tip 112024608,.tip 237712144,.tip 94935840],.fork [.tip 78490176,.tip 107838480,.fork [.tip 77611792,.tip 77616400,.tip 99632400,.tip 229024528],.fork [.tip 44057360,.tip 67802384,.tip 99632400,.tip 229024528],.tip 107838480,.tip 111975200],.fork [.tip 78490145,.tip 107838480,.fork [.tip 250436112,.tip 220222736,.tip 210285072,.tip 90722832],.fork [.tip 203995664,.tip 67802384,.tip 241714448,.tip 78332432],.tip 107838480,.tip 111975200],.fork [.tip 104160304,.tip 237454352,.tip 112165664,.tip 112171552,.tip 234051856,.tip 93553440],.fork [.tip 233143312,.tip 91061264,.tip 91061264,.tip 91061264,.tip 91061264,.tip 91716624],.fork [.tip 250558992,.tip 112077248,.tip 99433504,.tip 99584288,.tip 87374352,.tip 108493328]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_9_2 : Checked 4 [[5], [9], [2]] [[11], [4], [8]] [0, 1, 3, 6, 7, 10, 12, 13] := ⟨cp5_9_2, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_9_3 := Cert.fork [.tip 87390770,.fork [.tip 108472592,.tip 82549040,.tip 87389232,.tip 111768000,.tip 111748128,.tip 111971376],.fork [.tip 78470192,.tip 237577232,.tip 112024624,.tip 112022720,.tip 108091664,.tip 112276496],.fork [.tip 112403216,.fork [.tip 249866512,.tip 102777616,.tip 48788256,.tip 249897744],.tip 97426368,.tip 112157729,.fork [.tip 108463376,.tip 208188192,.tip 250582320,.tip 91036192],.tip 112272144],.fork [.tip 78998080,.fork [.tip 108471568,.tip 219218448,.tip 219170064,.tip 112441616],.fork [.tip 233374224,.tip 82490384,.tip 86463504,.tip 233485328],.fork [.tip 233374224,.tip 48931856,.tip 237716496,.tip 250565904],.fork [.tip 108463376,.tip 224723472,.tip 224675088,.tip 112162848],.tip 111970960],.fork [.tip 103324720,.tip 91440144,.fork [.tip 220374032,.tip 44217360,.tip 86217744,.tip 182494224],.fork [.tip 208213264,.tip 208188688,.tip 245963792,.tip 223806736],.tip 91445520,.tip 103109648],.fork [.tip 91699728,.tip 84884000,.tip 87143472,.fork [.tip 44463376,.tip 90899216,.tip 224699152,.tip 80519952],.tip 104145456,.tip 86489616],.tip 111965090]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_9_3 : Checked 4 [[5], [9], [3]] [[10], [4], [8]] [0, 1, 2, 6, 7, 11, 12, 13] := ⟨cp5_9_3, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_9_6 := Cert.fork [.fork [.tip 108495888,.tip 87370544,.tip 87370544,.tip 87385136,.tip 111972656,.tip 108501264],.fork [.tip 112286240,.tip 111508016,.tip 87370544,.tip 111763856,.tip 111974960,.tip 103365152],.fork [.tip 107432208,.tip 111496000,.tip 111844032,.tip 111900976,.fork [.tip 202805776,.tip 241472016,.tip 108212752,.tip 108501520],.tip 112278032],.fork [.tip 111764288,.tip 78209328,.tip 111754048,.tip 103054144,.tip 111763760,.tip 111493920],.fork [.tip 112285968,.tip 104154256,.tip 82793280,.tip 91182128,.tip 103131712,.tip 78752304],.fork [.tip 103491856,.fork [.tip 91432208,.tip 223253008,.tip 224555536,.tip 91435536],.fork [.tip 246092560,.tip 211973392,.tip 224814352,.tip 108352272],.tip 103494416,.tip 103107904,.tip 112273936],.fork [.tip 103528720,.tip 111506336,.fork [.tip 160461328,.tip 90900496,.tip 223130128,.tip 160461328],.tip 87140656,.tip 87140656,.tip 103365904],.fork [.tip 241648656,.tip 104162352,.tip 104162352,.tip 87374352,.tip 87108912,.tip 250829072]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_9_6 : Checked 4 [[5], [9], [6]] [[7], [4], [8]] [0, 1, 2, 3, 10, 11, 12, 13] := ⟨cp5_9_6, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_9_7 := Cert.fork [.fork [.tip 108471312,.tip 87368752,.tip 87370544,.tip 87385136,.tip 87385136,.tip 112441616],.fork [.tip 78228528,.tip 87374384,.fork [.tip 228627472,.tip 99549968,.tip 103769360,.tip 248812560],.tip 104147872,.tip 87333424,.tip 87329840],.fork [.tip 107432208,.tip 111495985,.tip 111844032,.fork [.tip 202725648,.tip 73831696,.tip 74392336,.tip 91169552],.tip 103131968,.tip 112278032],.fork [.tip 111764288,.tip 111493424,.fork [.tip 208475152,.tip 227882256,.tip 108331792,.tip 232199184],.tip 111827600,.tip 103131968,.tip 85025680],.fork [.tip 112285968,.tip 111764624,.tip 76501824,.tip 103502896,.tip 103107376,.tip 78752304],.fork [.tip 103491856,.tip 103394192,.fork [.tip 208474896,.tip 220362000,.tip 74404624,.tip 246067984],.tip 103494416,.tip 78228288,.tip 112273936],.fork [.tip 103528720,.tip 87141168,.tip 87141168,.tip 104147760,.tip 104147760,.tip 103365904],.tip 87141168]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_9_7 : Checked 4 [[5], [9], [7]] [[6], [4], [8]] [0, 1, 2, 3, 10, 11, 12, 13] := ⟨cp5_9_7, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_9_10 := Cert.fork [.fork [.tip 100112656,.tip 112150816,.tip 104167968,.tip 104167968,.tip 104167968,.tip 103791632],.fork [.tip 100083984,.tip 99427088,.fork [.tip 49050896,.tip 103635728,.tip 104143904,.tip 250373392],.fork [.tip 202863888,.tip 95123472,.tip 237467936,.tip 100099344],.tip 87507504,.tip 103120144],.fork [.tip 112165664,.tip 242033680,.tip 103631137,.fork [.tip 77624592,.tip 232830224,.tip 245598480,.tip 182478096],.tip 99842320,.tip 103117840],.fork [.tip 103752464,.tip 103654544,.fork [.tip 203576336,.tip 47600656,.tip 74601488,.tip 248975888],.fork [.tip 99943184,.tip 47481616,.tip 74482448,.tip 100055056],.fork [.tip 100074768,.tip 98898448,.tip 103756304,.tip 112295184],.tip 103113488],.fork [.tip 112294160,.tip 103654544,.fork [.tip 249779216,.tip 220378128,.tip 229069840,.tip 103791120],.tip 99299856,.fork [.tip 100074768,.tip 232998928,.tip 95123984,.tip 112295184],.tip 112274192],.fork [.tip 112290320,.tip 242172944,.tip 103520800,.tip 103635760,.tip 242178320,.tip 112276496],.fork [.tip 100088336,.tip 86993168,.tip 87125296,.tip 103660336,.tip 86997264,.tip 78625296],.tip 87125296]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_9_10 : Checked 4 [[5], [9], [10]] [[3], [4], [8]] [0, 1, 2, 6, 7, 11, 12, 13] := ⟨cp5_9_10, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_9_11 := Cert.fork [.fork [.tip 112441616,.tip 107568160,.tip 95640608,.tip 107559968,.tip 95636000,.tip 95501344],.tip 87390768,.fork [.tip 112405008,.tip 86283024,.tip 95650592,.fork [.tip 72766224,.tip 86291728,.tip 80261904,.tip 89436944],.tip 237712144,.tip 94735776],.fork [.tip 112404752,.tip 95508768,.fork [.tip 228999952,.tip 77767184,.tip 214475280,.tip 228999952],.fork [.tip 48644880,.tip 215130640,.tip 214475280,.tip 233194256],.tip 95496736,.tip 113674688],.fork [.tip 112404752,.tip 103323936,.fork [.tip 233378320,.tip 208213264,.tip 74597648,.tip 233484816],.fork [.tip 220410384,.tip 73831696,.tip 224806160,.tip 223818256],.tip 95496736,.tip 112013728],.fork [.tip 95503392,.tip 82346512,.tip 95509536,.tip 103520800,.tip 241902096,.tip 95509536],.fork [.tip 108477456,.tip 107959328,.tip 95534128,.tip 86869041,.tip 87259680,.tip 95534128],.tip 86871344]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_9_11 : Checked 4 [[5], [9], [11]] [[2], [4], [8]] [0, 1, 3, 6, 7, 10, 12, 13] := ⟨cp5_9_11, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_9_12 := Cert.fork [.tip 95788304,.fork [.tip 108477456,.tip 103783216,.tip 103781424,.tip 111774512,.tip 95529248,.tip 112278800],.fork [.tip 216615184,.tip 116422944,.tip 95534112,.tip 95534112,.tip 104152096,.tip 112278800],.fork [.tip 112441616,.tip 104106272,.fork [.tip 107021072,.tip 228922640,.tip 100100368,.tip 108438288],.tip 95529248,.tip 95529248,.tip 112278800],.fork [.tip 112441616,.tip 111708448,.fork [.tip 90506256,.tip 216601872,.tip 233260304,.tip 246064144],.tip 95529248,.tip 104147488,.tip 112278800],.fork [.tip 108472592,.tip 91433248,.tip 104160288,.tip 104160288,.tip 95115536,.tip 112278800],.fork [.tip 108353808,.tip 91441424,.tip 95132432,.tip 95132432,.tip 95132176,.tip 83188752],.tip 87399696]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_9_12 : Checked 4 [[5], [9], [12]] [[1], [4], [8]] [0, 2, 3, 6, 7, 10, 11, 13] := ⟨cp5_9_12, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_9_13 := Cert.fork [.tip 95665168,.fork [.tip 250292752,.tip 95534112,.tip 111639584,.tip 104299552,.tip 104299552,.tip 108481040],.fork [.tip 241652496,.tip 95527968,.tip 95529248,.tip 95533344,.tip 95497504,.tip 250827536],.fork [.tip 250815504,.tip 95527968,.tip 104154144,.tip 95757072,.tip 95497504,.tip 108501264],.fork [.tip 108495888,.tip 104154144,.tip 104154144,.tip 95533856,.tip 103131680,.tip 108501264],.tip 95505696,.tip 95505696,.tip 103529488]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_9_13 : Checked 4 [[5], [9], [13]] [[0], [4], [8]] [1, 2, 3, 6, 7, 10, 11, 12] := ⟨cp5_9_13, by decide +kernel⟩
theorem p5_9 : Pass 5 [[5], [9]] [[4], [8]] [0, 1, 2, 3, 6, 7, 10, 11, 12, 13] := by
  apply branch
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact passed p5_9_0
  · exact passed p5_9_1
  · exact passed p5_9_2
  · exact passed p5_9_3
  · exact passed p5_9_6
  · exact passed p5_9_7
  · exact passed p5_9_10
  · exact passed p5_9_11
  · exact passed p5_9_12
  · exact passed p5_9_13
set_option maxRecDepth 4096 in
def cp5_10_0 := Cert.fork [.tip 104299792,.tip 95771440,.tip 95771681,.tip 104090288,.tip 104090288,.tip 104153776,.tip 103391920,.tip 87522576]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_10_0 : Checked 4 [[5], [10], [0]] [[13], [3], [8]] [1, 2, 4, 6, 7, 9, 11, 12] := ⟨cp5_10_0, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_10_1 := Cert.fork [.tip 104315408,.fork [.tip 241732112,.tip 220930832,.tip 107562000,.tip 107563280,.tip 107561744,.tip 234048016],.fork [.tip 250436112,.tip 111499808,.tip 86274848,.tip 95769376,.tip 103110928,.tip 250436112],.fork [.tip 116881680,.tip 111629088,.tip 111629088,.tip 82604864,.tip 95900448,.tip 79149840],.fork [.tip 116881680,.tip 78871616,.tip 82805568,.tip 112229008,.tip 82805056,.tip 79149840],.fork [.tip 116881680,.tip 95758880,.tip 99582784,.tip 104159920,.tip 111498160,.tip 79149840],.fork [.tip 233276432,.tip 95826592,.tip 103490576,.tip 94667056,.tip 95722016,.tip 116882448],.tip 87145744]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_10_1 : Checked 4 [[5], [10], [1]] [[12], [3], [8]] [0, 2, 4, 6, 7, 9, 11, 13] := ⟨cp5_10_1, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_10_2 := Cert.fork [.tip 87390752,.tip 95124512,.fork [.tip 104278288,.tip 234043936,.fork [.tip 82224144,.tip 93788432,.tip 104311568,.tip 220668944],.tip 112170016,.tip 112163360,.tip 94936096],.fork [.tip 78490176,.tip 103629840,.fork [.tip 86450960,.tip 44373264,.tip 246227472,.tip 229324816],.fork [.tip 232870928,.tip 85395472,.tip 246227472,.tip 229292048],.tip 103131968,.tip 95718032],.fork [.tip 78494016,.tip 82811168,.fork [.tip 250550800,.tip 220373776,.tip 90718992,.tip 111393552],.fork [.tip 232952592,.tip 67932944,.tip 17601296,.tip 74937104],.tip 103131968,.tip 103135504],.fork [.tip 104278288,.tip 94869792,.fork [.tip 203899920,.tip 93788688,.tip 116750864,.tip 229065744],.tip 112170016,.tip 103766288,.tip 103135760],.tip 112163872,.tip 95711905]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_10_2 : Checked 4 [[5], [10], [2]] [[11], [3], [8]] [0, 1, 4, 6, 7, 9, 12, 13] := ⟨cp5_10_2, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_10_4 := Cert.fork [.fork [.tip 116745232,.tip 111770144,.tip 104298768,.tip 87390912,.tip 79076512,.tip 111651600],.fork [.tip 86342432,.tip 103359504,.tip 86868768,.tip 111766560,.tip 103110928,.tip 103136528],.fork [.tip 104278288,.tip 103621392,.fork [.tip 81040144,.tip 232862736,.tip 81835024,.tip 249598736],.fork [.tip 237311248,.tip 202318864,.tip 233088016,.tip 245826320],.tip 78586640,.tip 111878704],.fork [.tip 104282896,.tip 111502272,.tip 112079808,.tip 112077248,.fork [.tip 249770512,.tip 42643984,.tip 90907408,.tip 250552848],.tip 103136016],.fork [.tip 104282896,.fork [.tip 245383952,.tip 218800912,.tip 223375888,.tip 232026640],.fork [.tip 208098320,.tip 246367248,.tip 233329680,.tip 233264144],.tip 112077248,.fork [.tip 67662352,.tip 177238544,.tip 74130192,.tip 250553104],.tip 103136016],.fork [.tip 111884816,.tip 103377168,.fork [.tip 208315408,.tip 233002000,.tip 224441360,.tip 250807312],.fork [.tip 82384144,.tip 224690960,.tip 211059472,.tip 250689552],.tip 86341904,.tip 103135760],.fork [.tip 116865552,.tip 103359504,.tip 103494160,.tip 87314992,.tip 91306528,.tip 87538192],.fork [.tip 116745232,.tip 112034592,.tip 104298768,.tip 104297232,.tip 87140624,.tip 111651600]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_10_4 : Checked 4 [[5], [10], [4]] [[9], [3], [8]] [0, 1, 2, 6, 7, 11, 12, 13] := ⟨cp5_10_4, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_10_6 := Cert.fork [.tip 101608353,.fork [.tip 104315152,.tip 111508016,.tip 225203248,.tip 225202736,.tip 103248400,.tip 79147536],.fork [.tip 104278544,.tip 225264656,.fork [.tip 229319184,.tip 90207504,.tip 84718608,.tip 216048144],.fork [.tip 229278224,.tip 229311248,.tip 220751120,.tip 182493712],.tip 103242512,.tip 103131664],.fork [.tip 78990145,.tip 78209856,.fork [.tip 204159504,.tip 202445840,.tip 250393616,.tip 216556816],.fork [.tip 98654736,.tip 232849936,.tip 116877840,.tip 223388176],.tip 103136320,.tip 78752577],.fork [.tip 111879184,.tip 84951952,.tip 111508032,.fork [.tip 245987344,.tip 232993552,.tip 116881680,.tip 86934800],.tip 78988096,.tip 103131664],.fork [.tip 104159504,.tip 103506960,.fork [.tip 208618000,.tip 48305424,.tip 250393616,.tip 224436752],.fork [.tip 233472528,.tip 48304912,.tip 82732304,.tip 224436752],.tip 103365392,.tip 103135504],.fork [.tip 116863504,.tip 91181584,.tip 227161136,.tip 103363088,.tip 86473232,.tip 103398672],.tip 87247665]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_10_6 : Checked 4 [[5], [10], [6]] [[7], [3], [8]] [0, 1, 2, 4, 9, 11, 12, 13] := ⟨cp5_10_6, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_10_7 := Cert.fork [.fork [.tip 104315408,.tip 104286992,.tip 87370544,.tip 101542305,.tip 104286992,.tip 104152336],.fork [.tip 116865808,.tip 78625328,.tip 218772528,.tip 103627536,.tip 112179760,.tip 79149840],.fork [.tip 112147216,.tip 107701264,.fork [.tip 99818256,.tip 232813840,.tip 225207568,.tip 99550480],.fork [.tip 241398800,.tip 232809488,.tip 227320848,.tip 99550480],.tip 78996288,.tip 112163088],.fork [.tip 78990144,.tip 111493952,.fork [.tip 216556048,.tip 232821776,.tip 116749328,.tip 216572432],.fork [.tip 223379984,.tip 246356240,.tip 233088016,.tip 219447824],.tip 103131968,.tip 110185360],.fork [.tip 104159504,.tip 86803344,.fork [.tip 208036368,.tip 202535952,.tip 116749328,.tip 241476112],.tip 103119424,.tip 86999872,.tip 103131664],.fork [.tip 86981392,.tip 103394192,.fork [.tip 208623888,.tip 232854800,.tip 91710736,.tip 224855312],.fork [.tip 208622608,.tip 232854288,.tip 82732304,.tip 223806736],.tip 103365392,.tip 79002384],.fork [.tip 116865808,.tip 87391536,.tip 103381776,.tip 86850320,.tip 86473232,.tip 87538448],.fork [.tip 87145744,.tip 104167696,.tip 109915041,.tip 87140656,.tip 104147728,.tip 104152336]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_10_7 : Checked 4 [[5], [10], [7]] [[6], [3], [8]] [0, 1, 2, 4, 9, 11, 12, 13] := ⟨cp5_10_7, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_10_9 := Cert.fork [.tip 103576481,.fork [.tip 100088592,.tip 91038736,.tip 103774480,.tip 87507504,.tip 103623184,.tip 112179984],.fork [.tip 115829008,.tip 99427088,.fork [.tip 208577552,.tip 232862736,.tip 81835024,.tip 229049360],.fork [.tip 77771792,.tip 207917584,.tip 211063312,.tip 81818640],.tip 78586640,.tip 79002384],.fork [.tip 112141328,.fork [.tip 227611152,.tip 48935440,.tip 94458896,.tip 216831248],.fork [.tip 233124880,.tip 220501008,.tip 90776848,.tip 212276240],.fork [.tip 208610320,.tip 246104848,.tip 211051536,.tip 232989712],.fork [.tip 250554384,.tip 85415184,.tip 91169552,.tip 250556944],.tip 103131920],.fork [.tip 112142864,.fork [.tip 249852432,.tip 223638032,.tip 90866448,.tip 90612496],.tip 111647296,.tip 103258688,.tip 103113488,.tip 78998032],.fork [.tip 99056144,.tip 103377168,.tip 86997264,.tip 103381776,.tip 78608656,.tip 79133200],.fork [.tip 100104720,.tip 86844432,.tip 86997264,.tip 103381776,.tip 94861584,.tip 100104720],.tip 87125296]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_10_9 : Checked 4 [[5], [10], [9]] [[4], [3], [8]] [0, 1, 2, 6, 7, 11, 12, 13] := ⟨cp5_10_9, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_10_11 := Cert.fork [.fork [.tip 225655568,.tip 95897872,.tip 103660048,.tip 103660048,.tip 103660048,.tip 116890384],.tip 87384624,.fork [.tip 115689744,.tip 103770640,.fork [.tip 220636176,.tip 244668432,.tip 116877840,.tip 220611600],.tip 103781408,.tip 99440912,.tip 94743056],.fork [.tip 103659792,.tip 103769104,.fork [.tip 228999952,.tip 203756816,.tip 250425872,.tip 250548752],.fork [.tip 208557072,.tip 76874768,.tip 82723856,.tip 250548752],.tip 103624000,.tip 94746896],.fork [.tip 103659792,.tip 103582241,.fork [.tip 224809744,.tip 72643344,.tip 222851856,.tip 233198352],.fork [.tip 208557072,.tip 85263120,.tip 91112208,.tip 250524176],.tip 103627808,.tip 103623952],.fork [.tip 95889680,.tip 103774736,.fork [.tip 224695056,.tip 244783632,.tip 250566928,.tip 224805904],.tip 103781408,.tip 99571984,.tip 94747152],.tip 103636000,.tip 87125296]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_10_11 : Checked 4 [[5], [10], [11]] [[2], [3], [8]] [0, 1, 4, 6, 7, 9, 12, 13] := ⟨cp5_10_11, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_10_12 := Cert.fork [.tip 104098336,.fork [.tip 217275152,.tip 107684624,.tip 27761440,.tip 76520224,.tip 111442976,.tip 250829584],.fork [.tip 249911824,.tip 104159776,.tip 104305440,.tip 111645472,.tip 111909408,.tip 116742672],.fork [.tip 104315152,.tip 116347680,.tip 95531808,.tip 111629088,.tip 116347680,.tip 115823392],.fork [.tip 104315152,.tip 111516736,.tip 95534112,.tip 104152096,.tip 95534112,.tip 116601888],.fork [.tip 85170976,.tip 104155424,.tip 111903520,.tip 104160288,.tip 103242000,.tip 104307488],.tip 95509536,.tip 87145744]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_10_12 : Checked 4 [[5], [10], [12]] [[1], [3], [8]] [0, 2, 4, 6, 7, 9, 11, 13] := ⟨cp5_10_12, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_10_13 := Cert.fork [.tip 95534352,.tip 95648801,.tip 95648801,.tip 95529504,.tip 95529504,.tip 95529504,.tip 95505696,.tip 103398672]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_10_13 : Checked 4 [[5], [10], [13]] [[0], [3], [8]] [1, 2, 4, 6, 7, 9, 11, 12] := ⟨cp5_10_13, by decide +kernel⟩
theorem p5_10 : Pass 5 [[5], [10]] [[3], [8]] [0, 1, 2, 4, 6, 7, 9, 11, 12, 13] := by
  apply branch
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact passed p5_10_0
  · exact passed p5_10_1
  · exact passed p5_10_2
  · exact passed p5_10_4
  · exact passed p5_10_6
  · exact passed p5_10_7
  · exact passed p5_10_9
  · exact passed p5_10_11
  · exact passed p5_10_12
  · exact passed p5_10_13
set_option maxRecDepth 4096 in
def cp5_11_0 := Cert.fork [.tip 87399200,.tip 95771424,.tip 95914529,.fork [.tip 78224160,.tip 78871584,.tip 111516448,.tip 95787808,.tip 112426016,.tip 36404512],.fork [.tip 111516448,.tip 107971360,.tip 111516448,.tip 112421152,.tip 112426016,.tip 110329120],.tip 104153776,.tip 103391920,.tip 95783456]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_11_0 : Checked 4 [[5], [11], [0]] [[13], [2], [8]] [1, 3, 4, 6, 7, 9, 10, 12] := ⟨cp5_11_0, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_11_1 := Cert.fork [.tip 107957008,.tip 99699745,.fork [.tip 107776784,.tip 229450768,.tip 107973392,.tip 107973392,.tip 229083920,.tip 233927696],.fork [.tip 227748624,.tip 78731808,.tip 233925136,.tip 233925136,.tip 82934032,.tip 107973392],.fork [.tip 40192784,.tip 107825936,.tip 237597456,.tip 237597456,.tip 237598992,.tip 233917200],.fork [.tip 40200464,.tip 229590032,.tip 107837968,.tip 112228768,.tip 228948496,.tip 107837968],.tip 103508752,.tip 103508752]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_11_1 : Checked 4 [[5], [11], [1]] [[12], [2], [8]] [0, 3, 4, 6, 7, 9, 10, 13] := ⟨cp5_11_1, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_11_3 := Cert.fork [.tip 87390752,.tip 112167985,.fork [.tip 101919248,.tip 103631120,.tip 112088000,.fork [.tip 72651792,.tip 78316048,.tip 94721040,.tip 84448272],.tip 78469392,.tip 113546432],.fork [.tip 100088624,.tip 238382113,.fork [.tip 78354464,.tip 103748880,.tip 102851856,.tip 102848528],.fork [.tip 69965856,.tip 103744016,.tip 70010128,.tip 69932048],.tip 238382113,.tip 112180016],.fork [.tip 108477232,.tip 112014016,.fork [.tip 208347920,.tip 98784528,.tip 70206736,.tip 102966032],.fork [.tip 74646304,.tip 103744016,.tip 70010128,.tip 102937616],.tip 238382113,.tip 112442160],.fork [.tip 104315184,.tip 103381520,.tip 112017856,.fork [.tip 203461648,.tip 86849552,.tip 70066704,.tip 84448272],.tip 86989072,.tip 104152368],.fork [.tip 40332048,.tip 103381264,.tip 103381520,.tip 94848016,.tip 107829792,.tip 103508752],.tip 87138864]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_11_3 : Checked 4 [[5], [11], [3]] [[10], [2], [8]] [0, 1, 4, 6, 7, 9, 12, 13] := ⟨cp5_11_3, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_11_4 := Cert.fork [.tip 87388608,.tip 112167985,.fork [.tip 111508512,.tip 103314192,.fork [.tip 203978000,.tip 103311376,.tip 102848528,.tip 202130448],.fork [.tip 30708496,.tip 103315728,.tip 69939984,.tip 202150672],.tip 90469136,.tip 103133600],.fork [.tip 104237713,.tip 111504449,.fork [.tip 241248272,.tip 76563216,.tip 210265360,.tip 74672400],.fork [.tip 242161936,.tip 207901712,.tip 210404624,.tip 102996240],.tip 82934544,.tip 112080064],.fork [.tip 111508256,.tip 112024640,.fork [.tip 49486352,.tip 34108176,.tip 18117392,.tip 233325840],.fork [.tip 232997904,.tip 168596240,.tip 169112336,.tip 218670096],.tip 82934544,.tip 112080064],.fork [.tip 111508512,.tip 86981424,.tip 108100401,.tip 108100401,.tip 83056912,.tip 103136560],.tip 112069793,.tip 87252017]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_11_4 : Checked 4 [[5], [11], [4]] [[9], [2], [8]] [0, 1, 3, 6, 7, 10, 12, 13] := ⟨cp5_11_4, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_11_6 := Cert.fork [.fork [.tip 90794272,.tip 221214992,.tip 87386416,.tip 107570192,.tip 107576080,.tip 103119888],.tip 116485169,.fork [.tip 99052048,.tip 107565840,.fork [.tip 225264144,.tip 229143824,.tip 225264400,.tip 220923152],.fork [.tip 84579088,.tip 99435280,.tip 229143312,.tip 202806032],.tip 241783568,.tip 103774480],.fork [.tip 103758352,.tip 111504449,.fork [.tip 211837456,.tip 98599696,.tip 70198032,.tip 242173200],.fork [.tip 214975504,.tip 98771984,.tip 112289824,.tip 215000080],.tip 105198768,.tip 103760912],.fork [.tip 103756560,.tip 111504449,.fork [.tip 208609808,.tip 98771984,.tip 103773472,.tip 86992144],.fork [.tip 231752720,.tip 86967312,.tip 102855696,.tip 231777296],.tip 105198768,.tip 103107392],.fork [.tip 103381264,.tip 104160144,.fork [.tip 208040976,.tip 103380240,.tip 103379984,.tip 216052752],.fork [.tip 240026384,.tip 103375632,.tip 94590240,.tip 202801936],.tip 103107376,.tip 103381264],.fork [.tip 103381264,.tip 103520784,.tip 101594016,.tip 103393584,.tip 86481424,.tip 103382032],.tip 87141168]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_11_6 : Checked 4 [[5], [11], [6]] [[7], [2], [8]] [0, 1, 3, 4, 9, 10, 12, 13] := ⟨cp5_11_6, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_11_7 := Cert.fork [.fork [.tip 112286240,.tip 220952848,.tip 99312144,.tip 99312656,.tip 103762448,.tip 103258896],.fork [.tip 103586064,.tip 87370800,.tip 87398960,.tip 87398960,.tip 87393328,.tip 87329584],.fork [.tip 93534992,.fork [.tip 216757520,.tip 87267376,.tip 107706384,.tip 216757520],.fork [.tip 225391632,.tip 111740224,.tip 225227792,.tip 216052752],.fork [.tip 241923088,.tip 103332160,.tip 74147088,.tip 182498320],.tip 83057424,.tip 112433696],.fork [.tip 40321552,.fork [.tip 107434768,.tip 47215392,.tip 216707872,.tip 176993040],.fork [.tip 91183376,.tip 107938832,.tip 74392848,.tip 237716752],.fork [.tip 204166160,.tip 232813584,.tip 227320336,.tip 219055376],.fork [.tip 241382160,.tip 68449056,.tip 73835024,.tip 241603344],.tip 103760912],.fork [.tip 93532944,.fork [.tip 40178448,.tip 103322896,.tip 40019216,.tip 40281360],.fork [.tip 98773008,.tip 90383376,.tip 72833072,.tip 69821712],.fork [.tip 208048912,.tip 103068720,.tip 73708304,.tip 98993424],.fork [.tip 207950608,.tip 83002656,.tip 206877456,.tip 78328848],.tip 103107392],.fork [.tip 86808848,.tip 111569600,.fork [.tip 241398544,.tip 103511312,.tip 103507216,.tip 242156816],.fork [.tip 242119696,.tip 102978336,.tip 103507216,.tip 232829968],.tip 103258896,.tip 86997264],.tip 108219185,.tip 87141168]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_11_7 : Checked 4 [[5], [11], [7]] [[6], [2], [8]] [0, 1, 3, 4, 9, 10, 12, 13] := ⟨cp5_11_7, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_11_9 := Cert.fork [.tip 103576481,.fork [.tip 78232112,.tip 108036624,.tip 103765040,.tip 112294448,.tip 103252496,.tip 87333424],.fork [.tip 93534992,.tip 107770640,.fork [.tip 227455760,.tip 69804368,.tip 74216208,.tip 202150672],.fork [.tip 227451920,.tip 103364640,.tip 102982416,.tip 232809488],.tip 233075472,.tip 111508512],.fork [.tip 103586064,.tip 111506112,.fork [.tip 208482832,.tip 34488848,.tip 218931728,.tip 237580816],.fork [.tip 49371152,.tip 232948240,.tip 231776784,.tip 102996752],.tip 103254544,.tip 104147744],.fork [.tip 103586064,.tip 111504064,.fork [.tip 241387536,.tip 219181840,.tip 211055376,.tip 74663184],.fork [.tip 208348176,.tip 168596240,.tip 169112336,.tip 224699408],.tip 103254544,.tip 104147744],.fork [.tip 94935312,.tip 91177488,.tip 103512336,.fork [.tip 72651280,.tip 233198608,.tip 233518096,.tip 232821264],.tip 233513488,.tip 103635728],.fork [.tip 103381792,.tip 91259408,.tip 103529248,.tip 103391536,.tip 86475280,.tip 86342432],.tip 225544737]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_11_9 : Checked 4 [[5], [11], [9]] [[4], [2], [8]] [0, 1, 3, 6, 7, 10, 12, 13] := ⟨cp5_11_9, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_11_10 := Cert.fork [.tip 104167968,.fork [.tip 40135184,.tip 103635216,.tip 103631120,.tip 94716944,.tip 101139504,.tip 79125536],.fork [.tip 103586064,.tip 103770384,.fork [.tip 208614672,.tip 99555600,.tip 116480032,.tip 103774480],.fork [.tip 68068368,.tip 94861328,.tip 103627536,.tip 99378192],.tip 94861584,.tip 112167456],.fork [.tip 103586064,.tip 111512129,.fork [.tip 44767504,.tip 98742800,.tip 104302880,.tip 95107088],.fork [.tip 93672464,.tip 103748112,.tip 104307232,.tip 89592848],.tip 103115329,.tip 79002656],.fork [.tip 103586064,.tip 237931041,.tip 103772944,.tip 103772944,.tip 103627536,.tip 79002656],.fork [.tip 103586064,.tip 95123984,.tip 103774736,.fork [.tip 208471056,.tip 86472720,.tip 103627536,.tip 95118352],.tip 91183376,.tip 79002656],.fork [.tip 86808848,.tip 86997264,.tip 86997520,.tip 82789392,.tip 103381776,.tip 103111984],.tip 103381776]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_11_10 : Checked 4 [[5], [11], [10]] [[3], [2], [8]] [0, 1, 4, 6, 7, 9, 12, 13] := ⟨cp5_11_10, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_11_12 := Cert.fork [.tip 87395120,.tip 111823808,.fork [.tip 95717664,.tip 99689488,.tip 103660832,.tip 95925280,.tip 95762976,.tip 103628064],.fork [.tip 95717920,.tip 116742688,.tip 103783184,.tip 103783184,.tip 103627024,.tip 94874144],.fork [.tip 103754256,.tip 103778832,.tip 237728528,.tip 237728528,.tip 94722320,.tip 103778832],.fork [.tip 103631120,.tip 95110160,.tip 95123984,.tip 103635728,.tip 94976528,.tip 95114256],.fork [.tip 95107856,.tip 95131920,.tip 91306256,.tip 91300880,.tip 103635984,.tip 95132432],.tip 147483584]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_11_12 : Checked 4 [[5], [11], [12]] [[1], [2], [8]] [0, 3, 4, 6, 7, 9, 10, 13] := ⟨cp5_11_12, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_11_13 := Cert.fork [.tip 95529504,.tip 111694512,.tip 111694512,.fork [.tip 95527968,.tip 95534112,.tip 95533856,.tip 104151840,.tip 111641376,.tip 95501328],.fork [.tip 104106528,.tip 95534112,.tip 112290368,.tip 95529248,.tip 104152096,.tip 95501328],.tip 95529504,.tip 95505696,.tip 95505696]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_11_13 : Checked 4 [[5], [11], [13]] [[0], [2], [8]] [1, 3, 4, 6, 7, 9, 10, 12] := ⟨cp5_11_13, by decide +kernel⟩
theorem p5_11 : Pass 5 [[5], [11]] [[2], [8]] [0, 1, 3, 4, 6, 7, 9, 10, 12, 13] := by
  apply branch
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact passed p5_11_0
  · exact passed p5_11_1
  · exact passed p5_11_3
  · exact passed p5_11_4
  · exact passed p5_11_6
  · exact passed p5_11_7
  · exact passed p5_11_9
  · exact passed p5_11_10
  · exact passed p5_11_12
  · exact passed p5_11_13
set_option maxRecDepth 4096 in
def cp5_12 := Cert.fork [.fork [.tip 244026128,.tip 243886608,.tip 108284688,.tip 108284688,.tip 108284688,.tip 108284688,.tip 91507472,.tip 234118160],.fork [.tip 108497680,.tip 112024352,.tip 95764928,.tip 95764928,.fork [.tip 242166544,.tip 250438672,.tip 116878096,.tip 82670352,.tip 116878096,.tip 250833680],.tip 103508752,.fork [.tip 242166544,.tip 250444048,.tip 229456144,.tip 250439952,.tip 245852944,.tip 250704912],.tip 87538704],.fork [.tip 116869648,.tip 105794993,.fork [.tip 115694096,.tip 104309520,.tip 104315920,.tip 116885776,.tip 111655184,.tip 116742672],.fork [.tip 95638304,.tip 103240480,.tip 104315920,.tip 116734992,.tip 111655184,.tip 103136528],.fork [.tip 95509280,.tip 112012352,.tip 104315920,.tip 116734992,.tip 104152336,.tip 103136528],.fork [.tip 104159504,.tip 104160528,.tip 91724048,.tip 91719952,.tip 111655184,.tip 78994704],.tip 112093888,.tip 103398672],.fork [.tip 111778336,.fork [.tip 78215712,.tip 111778608,.tip 116879888,.tip 116879888,.tip 104152336,.tip 103136528],.fork [.tip 104278544,.tip 104311056,.tip 112022208,.tip 112022208,.tip 111655184,.tip 79145488],.fork [.tip 111507744,.tip 250562832,.fork [.tip 40276496,.tip 246363408,.tip 99562000,.tip 39227920],.tip 104152336,.tip 83327504,.tip 103136528],.fork [.tip 111507744,.tip 246118928,.fork [.tip 202584592,.tip 99046672,.tip 216560144,.tip 227717648],.tip 104152336,.tip 246118928,.tip 103136528],.fork [.tip 104159504,.tip 111913232,.tip 111915536,.tip 111915536,.tip 111917328,.tip 78994704],.tip 108091953,.tip 103398672],.fork [.tip 105672097,.fork [.tip 112171280,.tip 116868112,.tip 86843840,.tip 104311056,.tip 83319056,.tip 116751376],.fork [.tip 216756752,.tip 104311568,.tip 99828240,.tip 241717776,.tip 246362640,.tip 246379024],.fork [.tip 104167696,.tip 104311568,.tip 246383120,.tip 246383120,.tip 111651600,.tip 79145744],.fork [.tip 111769872,.tip 91579408,.tip 246383120,.tip 246383120,.tip 111651600,.tip 111913744],.fork [.tip 86979088,.tip 91582992,.tip 235565584,.tip 82858768,.tip 111913744,.tip 91582992],.tip 108091953,.tip 103398672],.fork [.tip 105672097,.fork [.tip 104306960,.tip 100090896,.tip 104168720,.tip 112175376,.tip 100096272,.tip 112180240],.fork [.tip 216619792,.tip 112179984,.tip 241918480,.tip 241918480,.tip 78625552,.tip 112175632],.fork [.tip 104167696,.tip 104168720,.tip 112180240,.tip 78625808,.tip 111508752,.tip 79002896],.fork [.tip 111769872,.tip 87008272,.tip 87014416,.tip 78625808,.tip 111508752,.tip 111770896],.fork [.tip 111769872,.tip 87014160,.tip 250835728,.tip 83063568,.tip 100104464,.tip 87014160],.tip 108091953,.tip 103398672],.fork [.tip 87530289,.fork [.tip 104306960,.tip 112284592,.tip 111776816,.tip 111778352,.tip 104152336,.tip 79150096],.fork [.tip 115694352,.tip 116877584,.tip 116890384,.tip 116890384,.tip 83327248,.tip 79145488],.fork [.tip 104167712,.tip 244533520,.tip 104315920,.tip 111655952,.tip 111655440,.tip 103136528],.fork [.tip 104167712,.tip 245930512,.tip 104315920,.tip 111655952,.tip 83188240,.tip 103136528],.fork [.tip 104159504,.tip 91711760,.tip 91724560,.tip 91724560,.tip 91715856,.tip 111917840],.tip 108088113,.tip 103398672],.fork [.tip 116874000,.tip 103762448,.tip 238251297,.tip 238251297,.tip 238251297,.tip 238251297,.tip 107703585,.tip 95927056],.fork [.tip 95927312,.tip 111817392,.tip 111823808,.fork [.tip 95918352,.tip 116737040,.tip 95922704,.tip 116730384,.tip 116742416,.tip 116886032],.fork [.tip 116480272,.tip 116737040,.tip 116740880,.tip 116730384,.tip 116742416,.tip 116886032],.tip 238139954,.fork [.tip 111909648,.tip 111917328,.tip 91568400,.tip 111913232,.tip 111913232,.tip 250835984],.tip 87014416],.tip 107973921]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_12 : Checked 5 [[5], [12]] [[1], [8]] [0, 2, 3, 4, 6, 7, 9, 10, 11, 13] := ⟨cp5_12, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp5_13 := Cert.fork [.tip 116673296,.fork [.tip 116886032,.tip 112020512,.tip 112040736,.tip 95822272,.tip 95822272,.tip 112040736,.tip 112036384,.tip 87538704],.fork [.tip 87387185,.tip 112020528,.tip 108154273,.fork [.tip 36403472,.tip 244406544,.tip 104311312,.tip 111651344,.tip 79145488,.tip 116742928],.fork [.tip 36403472,.tip 85146128,.tip 104311312,.tip 111651344,.tip 116742672,.tip 116742928],.tip 104213168,.tip 112075200,.tip 103398672],.fork [.tip 237612081,.tip 111766576,.tip 139309729,.fork [.tip 112277792,.tip 104315920,.tip 104311312,.tip 111651344,.tip 79150096,.tip 79149328],.fork [.tip 112277792,.tip 104315920,.tip 104311312,.tip 111651344,.tip 79150096,.tip 79149328],.tip 238243121,.tip 112038304,.tip 103398672],.fork [.tip 104167968,.tip 111815616,.tip 239234465,.fork [.tip 104110352,.tip 250648848,.tip 104207249,.tip 104152336,.tip 100107280,.tip 79149328],.fork [.tip 111712528,.tip 250648848,.tip 111911952,.tip 104160528,.tip 87014416,.tip 111917328],.tip 238243121,.tip 103394064,.tip 103398672],.fork [.tip 237615921,.tip 88353728,.tip 108137889,.fork [.tip 104110352,.tip 250648848,.tip 104207249,.tip 104152336,.tip 112180240,.tip 79149328],.fork [.tip 111712528,.tip 250648848,.tip 111911952,.tip 104160528,.tip 87014416,.tip 111917328],.fork [.tip 87333136,.tip 250648848,.tip 103398672,.tip 87375120,.tip 112180240,.tip 78232848],.tip 103394064,.tip 103398672],.fork [.tip 103660816,.tip 103660048,.tip 238251297,.tip 238251297,.tip 238251297,.tip 103632144,.tip 113521600,.tip 86883600],.fork [.tip 103660816,.tip 111813056,.tip 107834657,.tip 103655952,.tip 103655952,.tip 103655952,.tip 104163872,.tip 86883600],.fork [.tip 95927312,.tip 111813056,.tip 113590720,.tip 238250785,.tip 238250785,.tip 103655952,.tip 103632144,.tip 95927312],.tip 103660816]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p5_13 : Checked 5 [[5], [13]] [[0], [8]] [1, 2, 3, 4, 6, 7, 9, 10, 11, 12] := ⟨cp5_13, by decide +kernel⟩
theorem p5 : Pass 6 [[5]] [[8]] [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 12, 13] := by
  apply branch
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact passed p5_0
  · exact passed p5_1
  · exact p5_2
  · exact p5_3
  · exact p5_4
  · exact p5_6
  · exact p5_7
  · exact p5_9
  · exact p5_10
  · exact p5_11
  · exact passed p5_12
  · exact passed p5_13
set_option maxRecDepth 4096 in
def cp6_0 := Cert.fork [.tip 103660832,.fork [.tip 103378192,.tip 103655952,.tip 95771920,.tip 107837985,.tip 238250785,.tip 103660816,.tip 103655968,.tip 103654160],.fork [.tip 103378192,.tip 104160288,.tip 95771920,.tip 103655952,.tip 238250785,.tip 103660816,.tip 238250785,.tip 103654160],.fork [.tip 87391504,.tip 103398672,.tip 112024848,.tip 238254625,.tip 104168720,.tip 104168720,.tip 104168720,.tip 111967504],.fork [.tip 237615921,.tip 103394064,.tip 238271281,.tip 104160528,.fork [.tip 112179472,.tip 104152336,.tip 94874128,.tip 112175632,.tip 112174096,.tip 111975696],.tip 108163233,.fork [.tip 100104464,.tip 94877968,.tip 112015888,.tip 112179728,.tip 104168720,.tip 93567760],.tip 87518257],.fork [.tip 108088625,.fork [.tip 116881680,.tip 100104464,.tip 78600976,.tip 250308880,.tip 112179984,.tip 87334160],.fork [.tip 111917328,.tip 78216464,.tip 104155408,.tip 104160528,.tip 99916048,.tip 111713552],.tip 104160528,.fork [.tip 79149328,.tip 111508752,.tip 111651344,.tip 104311312,.tip 112174096,.tip 104111376],.tip 239997601,.tip 111766576,.tip 104305313],.fork [.tip 103398672,.tip 103398672,.tip 104160528,.fork [.tip 78993680,.tip 111495952,.tip 104212912,.tip 108378673,.tip 104155920,.tip 104154128],.fork [.tip 79149328,.tip 111651600,.tip 104152336,.tip 112011968,.tip 104311568,.tip 104111376],.tip 240013473,.tip 87388608,.tip 104103184],.fork [.tip 112434464,.tip 238116145,.tip 104160528,.fork [.tip 103131664,.tip 104147472,.tip 104155408,.tip 95761088,.tip 111712528,.tip 104154128],.tip 239710369,.tip 242592561,.tip 237854001,.tip 112434464],.fork [.tip 95822784,.tip 95783456,.tip 104160528,.fork [.tip 103131664,.tip 104151312,.tip 95787808,.tip 104155408,.tip 95915040,.tip 104154128],.tip 105518001,.tip 95769024,.tip 95767584,.tip 104098320],.tip 104090384]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_0 : Checked 5 [[6], [0]] [[13], [7]] [1, 2, 3, 4, 5, 8, 9, 10, 11, 12] := ⟨cp6_0, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_1 := Cert.fork [.tip 107973921,.fork [.tip 86883344,.tip 95771920,.tip 103655952,.tip 103655952,.tip 103783712,.tip 103783712,.tip 103660816,.tip 95912720],.fork [.tip 87391504,.tip 112024848,.tip 104168464,.tip 112172304,.tip 112172304,.tip 112172304,.tip 112175632,.tip 111967504],.fork [.tip 103394064,.tip 87014193,.tip 111910160,.fork [.tip 99858704,.tip 82926864,.tip 112016400,.tip 112172304,.tip 91523344,.tip 41138448],.fork [.tip 99858704,.tip 242571792,.tip 112016400,.tip 112172304,.tip 242571792,.tip 93560080],.tip 104307984,.tip 237746993,.tip 104162064],.fork [.tip 103381552,.tip 108092721,.tip 111910160,.tip 242596385,.fork [.tip 79142160,.tip 111648016,.tip 104152080,.tip 104307984,.tip 242518288,.tip 41138448],.tip 104307984,.fork [.tip 79142160,.tip 104152080,.tip 104307984,.tip 104307984,.tip 116636176,.tip 104111376],.tip 103576480],.fork [.tip 103517489,.tip 237722929,.tip 111910160,.fork [.tip 111909136,.tip 104152080,.tip 86477584,.tip 111905552,.tip 111905040,.tip 85170448],.fork [.tip 116635920,.tip 111648016,.tip 111643408,.tip 116632336,.tip 116631824,.tip 41138448],.tip 104307984,.fork [.tip 116632336,.tip 104152080,.tip 104307984,.tip 104307984,.tip 116636176,.tip 110340880],.fork [.tip 32865040,.tip 82868752,.tip 235911952,.tip 235911952,.tip 32987920,.tip 32865040]],.fork [.tip 103517489,.tip 237722929,.tip 111910160,.fork [.tip 116635920,.tip 82926864,.tip 104152080,.tip 104307984,.tip 91523344,.tip 41138448],.fork [.tip 116635920,.tip 242571792,.tip 104152080,.tip 104307984,.tip 242571792,.tip 110337296],.tip 104307984,.tip 237600049,.tip 104100513],.fork [.tip 103398672,.tip 104160528,.fork [.tip 111909136,.tip 111646992,.tip 104160272,.tip 104160272,.tip 111909136,.tip 111713296],.tip 104307984,.tip 104307984,.tip 104307984,.tip 104311312,.tip 110078480],.fork [.tip 103398416,.tip 111913744,.tip 104155920,.tip 104155920,.fork [.tip 116632336,.tip 104166160,.tip 116751120,.tip 116751120,.tip 116749072,.tip 41134864],.tip 95132960,.tip 104311568,.tip 116419344],.fork [.tip 104153616,.tip 111692560,.tip 104090384,.tip 104090384,.tip 104090384,.tip 104090384,.tip 109668880,.tip 104090384]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_1 : Checked 5 [[6], [1]] [[12], [7]] [0, 2, 3, 4, 5, 8, 9, 10, 11, 13] := ⟨cp6_1, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_2_0 := Cert.fork [.tip 87530768,.tip 95529504,.tip 95529504,.tip 95534352,.tip 95534352,.tip 95534352,.tip 95534352,.tip 104303120]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_2_0 : Checked 4 [[6], [2], [0]] [[13], [11], [7]] [1, 3, 4, 5, 8, 9, 10, 12] := ⟨cp6_2_0, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_2_1 := Cert.fork [.tip 95919376,.tip 95771936,.tip 95140624,.tip 103791376,.tip 103791376,.tip 103791376,.tip 103660832,.tip 103660560]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_2_1 : Checked 4 [[6], [2], [1]] [[12], [11], [7]] [0, 3, 4, 5, 8, 9, 10, 13] := ⟨cp6_2_1, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_2_3 := Cert.fork [.tip 103394064,.tip 103398704,.fork [.tip 111508784,.tip 112011792,.fork [.tip 208352272,.tip 97825808,.tip 86316048,.tip 233518096],.tip 104162320,.tip 95103248,.tip 104168752],.fork [.tip 91710000,.tip 104163600,.tip 108114977,.tip 108110625,.tip 104315680,.tip 91710000],.fork [.tip 241521424,.tip 104163600,.tip 104166160,.tip 104166160,.tip 104166160,.tip 99701520],.fork [.tip 103110944,.tip 104163600,.tip 108112417,.tip 104158240,.tip 112142608,.tip 78994752],.fork [.tip 210717200,.tip 100092432,.tip 245844496,.tip 100092432,.tip 100092432,.tip 32069904],.tip 104163856]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_2_3 : Checked 4 [[6], [2], [3]] [[10], [11], [7]] [0, 1, 4, 5, 8, 9, 12, 13] := ⟨cp6_2_3, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_2_4 := Cert.fork [.tip 104168497,.fork [.tip 91470352,.tip 87537936,.tip 103398672,.tip 103398672,.tip 87532560,.tip 103515152],.fork [.tip 91437840,.tip 103528992,.fork [.tip 215266320,.tip 76968976,.tip 206992400,.tip 82785296],.fork [.tip 232039184,.tip 210928400,.tip 206996240,.tip 228795152],.tip 104159504,.tip 91265808],.fork [.tip 99046432,.tip 104147472,.fork [.tip 232961040,.tip 111232272,.tip 85267728,.tip 116618256],.fork [.tip 203858704,.tip 111236112,.tip 44479504,.tip 242033424],.tip 104154128,.tip 104163616],.fork [.tip 111507744,.tip 104163904,.fork [.tip 176993296,.tip 111362832,.tip 104117520,.tip 220230672],.fork [.tip 223634704,.tip 67941392,.tip 48935952,.tip 233374480],.tip 104163984,.tip 104163616],.fork [.tip 104147744,.tip 104147472,.fork [.tip 30716944,.tip 90862608,.tip 206992400,.tip 78148624],.fork [.tip 237675792,.tip 219198480,.tip 224572432,.tip 104303120],.tip 104159504,.tip 108038672],.fork [.tip 78625056,.tip 104315152,.tip 87397424,.tip 104167840,.tip 104309776,.tip 108241936],.tip 104162209]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_2_4 : Checked 4 [[6], [2], [4]] [[9], [11], [7]] [0, 1, 3, 5, 8, 10, 12, 13] := ⟨cp6_2_4, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_2_5 := Cert.fork [.tip 103394064,.fork [.tip 99858960,.tip 103398672,.tip 116734480,.tip 87538192,.tip 87538192,.tip 87000080],.fork [.tip 87005968,.tip 104151568,.tip 111655216,.tip 108110897,.tip 104159760,.tip 99654416],.fork [.tip 111508528,.tip 104147472,.fork [.tip 232957200,.tip 104138000,.tip 104155152,.tip 91449360],.fork [.tip 232862992,.tip 104138000,.tip 104155408,.tip 242034704],.tip 104154128,.tip 103777296],.fork [.tip 111505824,.tip 103791136,.fork [.tip 202286352,.tip 111174928,.tip 78337312,.tip 99681040],.fork [.tip 203715856,.tip 111174928,.tip 90879008,.tip 237306640],.tip 103791136,.tip 103777296],.fork [.tip 103783184,.tip 104147472,.fork [.tip 78292240,.tip 74275088,.tip 229316880,.tip 237464080],.fork [.tip 237675792,.tip 229138960,.tip 202179088,.tip 99838480],.tip 103786784,.tip 236153360],.fork [.tip 103129920,.tip 104315408,.tip 104311056,.tip 103787040,.tip 104315408,.tip 99853328],.fork [.tip 111502096,.tip 250312976,.tip 99858960,.tip 112172304,.tip 250307600,.tip 99908112]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_2_5 : Checked 4 [[6], [2], [5]] [[8], [11], [7]] [0, 1, 3, 4, 9, 10, 12, 13] := ⟨cp6_2_5, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_2_8 := Cert.fork [.tip 87145521,.fork [.tip 91470352,.tip 87534352,.tip 116750864,.tip 116750864,.tip 116750864,.tip 103515152],.fork [.tip 91437840,.tip 78608912,.tip 104160016,.tip 104160016,.tip 86997520,.tip 103515152],.fork [.tip 104152112,.tip 104147472,.fork [.tip 232956432,.tip 111371536,.tip 85423376,.tip 91292176],.fork [.tip 81020176,.tip 111371536,.tip 49100048,.tip 228917776],.tip 104154128,.tip 104302896],.fork [.tip 112167216,.tip 104147728,.fork [.tip 202285584,.tip 111371536,.tip 228619536,.tip 94396944],.fork [.tip 30688528,.tip 111371536,.tip 228881680,.tip 77619728],.tip 104162320,.tip 111508528],.fork [.tip 103131968,.tip 111508240,.fork [.tip 232015120,.tip 74392848,.tip 232994064,.tip 237986320],.fork [.tip 232015120,.tip 74212624,.tip 232813840,.tip 237986320],.tip 104168208,.tip 108043024],.fork [.tip 78932800,.tip 116750864,.tip 104311568,.tip 104311568,.tip 116750864,.tip 108241936],.fork [.tip 111508240,.tip 250173712,.tip 242703120,.tip 116636432,.tip 220947472,.tip 246373136]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_2_8 : Checked 4 [[6], [2], [8]] [[5], [11], [7]] [0, 1, 3, 4, 9, 10, 12, 13] := ⟨cp6_2_8, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_2_9 := Cert.fork [.tip 87145521,.fork [.tip 91470352,.tip 87537936,.tip 103398672,.tip 103398672,.tip 87532560,.tip 103515152],.fork [.tip 103520528,.tip 78216496,.tip 108112689,.tip 108112689,.tip 104159504,.tip 103515152],.fork [.tip 212292640,.tip 104147472,.fork [.tip 241194000,.tip 69747984,.tip 104158480,.tip 104305680],.fork [.tip 203703056,.tip 69751824,.tip 86422544,.tip 116466448],.tip 104154128,.tip 110185360],.fork [.tip 112142624,.tip 104163904,.fork [.tip 17609744,.tip 111366928,.tip 22311696,.tip 220230672],.fork [.tip 17609232,.tip 47338256,.tip 30561040,.tip 90768144],.tip 104163984,.tip 104106896],.fork [.tip 103131968,.tip 104147472,.fork [.tip 84718608,.tip 90723344,.tip 67810320,.tip 237532176],.fork [.tip 237548048,.tip 17871376,.tip 202027536,.tip 237539856],.tip 104159504,.tip 108038672],.fork [.tip 103790880,.tip 104315152,.tip 112038960,.tip 112036144,.tip 104309776,.tip 108241936],.fork [.tip 104145680,.tip 104307216,.tip 116611344,.tip 104307216,.tip 104307216,.tip 104102416]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_2_9 : Checked 4 [[6], [2], [9]] [[4], [11], [7]] [0, 1, 3, 5, 8, 10, 12, 13] := ⟨cp6_2_9, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_2_10 := Cert.fork [.tip 87145521,.fork [.tip 99302160,.tip 116750864,.tip 116750864,.tip 116750864,.tip 116750864,.tip 36665616],.fork [.tip 78994752,.tip 111495952,.fork [.tip 208352272,.tip 81048592,.tip 111768592,.tip 82523152],.fork [.tip 208164112,.tip 93496592,.tip 111768848,.tip 241763344],.tip 86976784,.tip 110183056],.fork [.tip 108215056,.tip 104147728,.fork [.tip 111384592,.tip 86991632,.tip 99549968,.tip 104307472],.tip 104110512,.tip 78481985,.tip 108043024],.fork [.tip 241660688,.tip 111506192,.fork [.tip 208319248,.tip 17609488,.tip 22311696,.tip 241988368],.tip 104159664,.tip 104154288,.tip 236155664],.fork [.tip 108215056,.tip 104147728,.tip 109353664,.fork [.tip 203707408,.tip 30716944,.tip 112157456,.tip 228922384],.tip 112142608,.tip 108043024],.fork [.tip 99056144,.tip 104167952,.tip 112015888,.tip 104167952,.tip 104167952,.tip 99571984],.tip 104100513]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_2_10 : Checked 4 [[6], [2], [10]] [[3], [11], [7]] [0, 1, 4, 5, 8, 9, 12, 13] := ⟨cp6_2_10, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_2_12 := Cert.fork [.tip 103394064,.tip 99830817,.tip 103525136,.tip 108350224,.tip 95001888,.tip 95001888,.tip 99699745,.tip 104311568]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_2_12 : Checked 4 [[6], [2], [12]] [[1], [11], [7]] [0, 3, 4, 5, 8, 9, 10, 13] := ⟨cp6_2_12, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_2_13 := Cert.fork [.tip 103398416,.tip 104153776,.tip 104153776,.fork [.tip 104152336,.tip 116635920,.tip 104307984,.tip 104307984,.tip 116630544,.tip 94743584],.fork [.tip 104152336,.tip 242571536,.tip 104307984,.tip 104307984,.tip 242566160,.tip 78990368],.fork [.tip 95765536,.tip 111778592,.tip 104302864,.tip 111778592,.tip 111778592,.tip 111778592],.tip 104311312,.tip 116632080]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_2_13 : Checked 4 [[6], [2], [13]] [[0], [11], [7]] [1, 3, 4, 5, 8, 9, 10, 12] := ⟨cp6_2_13, by decide +kernel⟩
theorem p6_2 : Pass 5 [[6], [2]] [[11], [7]] [0, 1, 3, 4, 5, 8, 9, 10, 12, 13] := by
  apply branch
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact passed p6_2_0
  · exact passed p6_2_1
  · exact passed p6_2_3
  · exact passed p6_2_4
  · exact passed p6_2_5
  · exact passed p6_2_8
  · exact passed p6_2_9
  · exact passed p6_2_10
  · exact passed p6_2_12
  · exact passed p6_2_13
set_option maxRecDepth 4096 in
def cp6_3_0 := Cert.fork [.tip 111901968,.tip 95505696,.tip 95906320,.tip 95529504,.tip 95648801,.tip 95648801,.tip 95648801,.tip 95533840]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_3_0 : Checked 4 [[6], [3], [0]] [[13], [10], [7]] [1, 2, 4, 5, 8, 9, 11, 12] := ⟨cp6_3_0, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_3_1 := Cert.fork [.tip 87145744,.tip 95529504,.fork [.tip 95533344,.tip 104315152,.tip 104315920,.tip 104315920,.tip 116734224,.tip 95529504],.fork [.tip 91173664,.tip 104297248,.tip 116885776,.tip 104315920,.tip 104297248,.tip 104157984],.fork [.tip 104298784,.tip 104311312,.tip 250685968,.tip 116886032,.tip 95533856,.tip 104311312],.fork [.tip 104298784,.tip 116742416,.tip 116886032,.tip 116886032,.tip 116742416,.tip 104311312],.fork [.tip 250837264,.tip 104311056,.tip 116734480,.tip 104315408,.tip 250378784,.tip 116890384],.tip 104098336]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_3_1 : Checked 4 [[6], [3], [1]] [[12], [10], [7]] [0, 2, 4, 5, 8, 9, 11, 13] := ⟨cp6_3_1, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_3_2 := Cert.fork [.tip 103660064,.tip 103636256,.fork [.tip 111647248,.tip 95763744,.tip 103658529,.tip 95720480,.tip 104280848,.tip 116609808],.fork [.tip 111646992,.tip 95763744,.fork [.tip 104301840,.tip 111449104,.tip 203461648,.tip 103655968],.fork [.tip 241345808,.tip 210928400,.tip 215384848,.tip 116466704],.tip 103660832,.tip 103785520],.fork [.tip 83044880,.tip 104157968,.fork [.tip 90875152,.tip 111499792,.tip 90772752,.tip 116474640],.tip 104157968,.tip 104108816,.tip 116478736],.fork [.tip 83044880,.tip 95763744,.tip 103658529,.tip 103658528,.tip 104159504,.tip 116476176],.fork [.tip 241650192,.tip 245844496,.tip 116869648,.tip 116869648,.tip 116869648,.tip 40458512],.fork [.tip 242047248,.tip 104315920,.tip 104315920,.tip 104315920,.tip 116885776,.tip 242174480]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_3_2 : Checked 4 [[6], [3], [2]] [[11], [10], [7]] [0, 1, 4, 5, 8, 9, 12, 13] := ⟨cp6_3_2, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_3_4 := Cert.fork [.fork [.tip 104147728,.tip 87145488,.tip 104167696,.tip 87141136,.tip 112167184,.tip 104162320],.fork [.tip 87013904,.tip 100104464,.tip 87014416,.tip 87014416,.tip 250427664,.tip 104155920],.fork [.tip 104152080,.tip 86342416,.tip 104155920,.tip 104155920,.tip 86997264,.tip 87001360],.fork [.tip 104147728,.tip 111508496,.tip 104152384,.tip 104163600,.tip 104168464,.tip 104162320],.fork [.tip 104147728,.tip 111508496,.tip 104167952,.tip 104167952,.tip 104168464,.tip 104162320],.fork [.tip 99822096,.tip 111508240,.tip 104163856,.tip 104163856,.tip 99440912,.tip 116476176],.fork [.tip 104147728,.tip 250435856,.tip 112180240,.tip 112180240,.tip 229194000,.tip 104168720],.tip 111965089]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_3_4 : Checked 4 [[6], [3], [4]] [[9], [10], [7]] [0, 1, 2, 5, 8, 11, 12, 13] := ⟨cp6_3_4, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_3_5 := Cert.fork [.tip 87141169,.fork [.tip 87013904,.tip 100096784,.tip 241857040,.tip 224817680,.tip 250311184,.tip 111768080],.fork [.tip 111508496,.tip 86465296,.tip 111770928,.tip 111770928,.tip 111895568,.tip 111770640],.fork [.tip 111503888,.tip 104152080,.tip 111508800,.tip 104163600,.tip 111711120,.tip 112018448],.fork [.tip 104147728,.tip 104152080,.tip 104147776,.fork [.tip 177103376,.tip 112166160,.tip 99698704,.tip 30564880],.tip 78990144,.tip 104162320],.fork [.tip 78613008,.tip 111639056,.fork [.tip 90350096,.tip 219447824,.tip 206340624,.tip 242047504],.fork [.tip 208314896,.tip 35029520,.tip 206471696,.tip 242041872],.tip 116218384,.tip 112167440],.fork [.tip 78598672,.tip 100102672,.tip 82473488,.tip 224817680,.tip 112179984,.tip 112179728],.tip 109933473]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_3_5 : Checked 4 [[6], [3], [5]] [[8], [10], [7]] [0, 1, 2, 4, 9, 11, 12, 13] := ⟨cp6_3_5, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_3_8 := Cert.fork [.fork [.tip 87140624,.tip 104315920,.tip 87145744,.tip 87145744,.tip 250689808,.tip 78933056],.fork [.tip 91708176,.tip 91708176,.tip 241922832,.tip 225391376,.tip 111917584,.tip 104160016],.fork [.tip 83049232,.tip 86465296,.tip 104160016,.tip 104160016,.tip 104154128,.tip 111909648],.fork [.tip 104147472,.tip 104152080,.tip 104152384,.tip 111508800,.tip 111768464,.tip 104154128],.fork [.tip 104163904,.tip 104152080,.fork [.tip 26514192,.tip 242000912,.tip 237150736,.tip 210539280],.fork [.tip 206857488,.tip 104301840,.tip 228762128,.tip 112157456],.fork [.tip 227705360,.tip 250680080,.tip 232805136,.tip 220365328],.tip 78998080],.fork [.tip 83049232,.tip 104151568,.tip 111770928,.tip 111770928,.tip 104299024,.tip 104307472],.fork [.tip 111631120,.tip 111436096,.tip 225337872,.tip 233202192,.tip 104315664,.tip 116874000],.tip 104100769]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_3_8 : Checked 4 [[6], [3], [8]] [[5], [10], [7]] [0, 1, 2, 4, 9, 11, 12, 13] := ⟨cp6_3_8, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_3_9 := Cert.fork [.fork [.tip 104147728,.tip 104315920,.tip 104315152,.tip 87145744,.tip 104315920,.tip 104162320],.fork [.tip 111917584,.tip 91715856,.tip 111918096,.tip 111918096,.tip 250427664,.tip 87529776],.fork [.tip 111646992,.tip 86342416,.fork [.tip 91453456,.tip 86991376,.tip 98738704,.tip 91449360],.fork [.tip 91453456,.tip 86991376,.tip 98738704,.tip 242025488],.tip 86997264,.tip 111905040],.fork [.tip 99826208,.tip 104152080,.tip 104152384,.fork [.tip 111380752,.tip 94651664,.tip 203596304,.tip 112010272],.tip 79002432,.tip 78617120],.fork [.tip 112171296,.tip 104152080,.tip 104152384,.fork [.tip 111385104,.tip 99566096,.tip 220373520,.tip 112010272],.tip 79002432,.tip 111508512],.fork [.tip 104152080,.tip 111508240,.fork [.tip 232997648,.tip 104161808,.tip 232956432,.tip 242173968],.fork [.tip 232997648,.tip 104161808,.tip 232956432,.tip 233374736],.tip 112163088,.tip 104302864],.fork [.tip 112142624,.tip 116881680,.tip 104315920,.tip 104315920,.tip 250427664,.tip 86338592],.tip 104100769]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_3_9 : Checked 4 [[6], [3], [9]] [[4], [10], [7]] [0, 1, 2, 5, 8, 11, 12, 13] := ⟨cp6_3_9, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_3_11 := Cert.fork [.fork [.tip 116095248,.tip 87145744,.tip 87145744,.tip 87145744,.tip 87145744,.tip 104291088],.tip 87384624,.fork [.tip 82268944,.tip 104166160,.tip 104088497,.tip 95769632,.tip 112145168,.tip 78488384],.fork [.tip 104151312,.tip 116742944,.fork [.tip 111346960,.tip 21533712,.tip 71865360,.tip 111895328],.fork [.tip 111322384,.tip 38437648,.tip 181043984,.tip 104145936],.tip 104162320,.tip 78494784],.fork [.tip 82137872,.tip 104166160,.tip 104157968,.fork [.tip 111232272,.tip 224810000,.tip 224810000,.tip 111887120],.tip 94933776,.tip 95771712],.fork [.tip 95770912,.tip 78470208,.fork [.tip 208053008,.tip 229028368,.tip 229028368,.tip 104276752],.fork [.tip 111346448,.tip 99529232,.tip 227840528,.tip 104096784],.tip 104167696,.tip 78490176],.tip 104161952,.tip 104100513]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_3_11 : Checked 4 [[6], [3], [11]] [[2], [10], [7]] [0, 1, 4, 5, 8, 9, 12, 13] := ⟨cp6_3_11, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_3_12 := Cert.fork [.tip 109939232,.fork [.tip 83048976,.tip 111753744,.tip 104159760,.tip 104159760,.tip 104159760,.tip 91265552],.fork [.tip 104152336,.tip 104315152,.tip 104315920,.tip 104315920,.tip 104315152,.tip 94739232],.fork [.tip 104152336,.tip 95785760,.tip 116885776,.tip 104315920,.tip 111514400,.tip 94737184],.fork [.tip 104152336,.tip 111493440,.tip 116885776,.tip 104315920,.tip 95759392,.tip 78224160],.fork [.tip 111651344,.tip 116742416,.tip 116886032,.tip 116886032,.tip 116742416,.tip 78224160],.tip 95001904,.tip 86879264]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_3_12 : Checked 4 [[6], [3], [12]] [[1], [10], [7]] [0, 2, 4, 5, 8, 9, 11, 13] := ⟨cp6_3_12, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_3_13 := Cert.fork [.tip 95788320,.tip 103391920,.tip 104153776,.tip 104090288,.fork [.tip 104151824,.tip 250837520,.tip 104315664,.tip 104315664,.tip 242178320,.tip 111779104],.tip 95832768,.tip 95769280,.tip 87399712]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_3_13 : Checked 4 [[6], [3], [13]] [[0], [10], [7]] [1, 2, 4, 5, 8, 9, 11, 12] := ⟨cp6_3_13, by decide +kernel⟩
theorem p6_3 : Pass 5 [[6], [3]] [[10], [7]] [0, 1, 2, 4, 5, 8, 9, 11, 12, 13] := by
  apply branch
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact passed p6_3_0
  · exact passed p6_3_1
  · exact passed p6_3_2
  · exact passed p6_3_4
  · exact passed p6_3_5
  · exact passed p6_3_8
  · exact passed p6_3_9
  · exact passed p6_3_11
  · exact passed p6_3_12
  · exact passed p6_3_13
set_option maxRecDepth 4096 in
def cp6_4_0 := Cert.fork [.tip 95783440,.tip 95505696,.tip 116369936,.tip 95529504,.fork [.tip 107985168,.tip 95911184,.tip 95922448,.tip 95911184,.tip 95911184,.tip 112426256],.tip 95911184,.fork [.tip 107981328,.tip 95922448,.tip 116374032,.tip 116374032,.tip 95911184,.tip 107981328],.tip 95534368]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_4_0 : Checked 4 [[6], [4], [0]] [[13], [9], [7]] [1, 2, 3, 5, 8, 10, 11, 12] := ⟨cp6_4_0, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_4_1 := Cert.fork [.tip 87399696,.tip 95529504,.tip 95529504,.fork [.tip 112272400,.tip 250434576,.tip 104147488,.tip 95529504,.tip 100100624,.tip 112441616],.fork [.tip 103228432,.tip 100103184,.tip 95529248,.fork [.tip 250545424,.tip 250680336,.tip 233903120,.tip 250578192],.tip 100098832,.tip 95788304],.fork [.tip 112277776,.tip 229333264,.tip 108483632,.tip 87276080,.tip 229333264,.tip 246098192],.fork [.tip 103250192,.tip 100104464,.tip 95534368,.tip 95534368,.tip 100100368,.tip 108493072],.tip 87392816]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_4_1 : Checked 4 [[6], [4], [1]] [[12], [9], [7]] [0, 2, 3, 5, 8, 10, 11, 13] := ⟨cp6_4_1, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_4_2 := Cert.fork [.tip 86879264,.tip 95001888,.fork [.tip 111516976,.tip 78363168,.tip 95783456,.tip 95783456,.tip 86451216,.tip 95503392],.fork [.tip 233264160,.tip 107824144,.fork [.tip 215266320,.tip 229147152,.tip 229147152,.tip 77018128],.fork [.tip 82224400,.tip 229261840,.tip 80888336,.tip 77800464],.tip 103523360,.tip 101939744],.fork [.tip 107951136,.tip 112278816,.fork [.tip 215266320,.tip 74224400,.tip 107778832,.tip 77018128],.fork [.tip 107128080,.tip 74339088,.tip 231887632,.tip 102040592],.tip 112436256,.tip 95460128],.fork [.tip 78482752,.tip 103262752,.tip 95783456,.tip 95783456,.tip 90907664,.tip 95455776],.fork [.tip 95664416,.tip 103266848,.tip 112436256,.tip 95788320,.tip 250160160,.tip 112442384],.tip 95450016]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_4_2 : Checked 4 [[6], [4], [2]] [[11], [9], [7]] [0, 1, 3, 5, 8, 10, 12, 13] := ⟨cp6_4_2, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_4_3 := Cert.fork [.tip 87125297,.tip 87141168,.fork [.tip 78731552,.tip 86489632,.tip 103636272,.tip 103636272,.tip 86451216,.tip 112290320],.fork [.tip 103119632,.tip 104163904,.tip 103628096,.fork [.tip 232994064,.tip 103613456,.tip 103744528,.tip 103774480],.tip 104163984,.tip 112294672],.fork [.tip 103119632,.fork [.tip 233247760,.tip 73573648,.tip 100082960,.tip 99398672],.tip 112290112,.fork [.tip 208057104,.tip 103613456,.tip 112288784,.tip 99562256],.fork [.tip 232858896,.tip 206742800,.tip 249869328,.tip 100100368],.tip 112294672],.fork [.tip 112274192,.tip 103266848,.tip 112290337,.tip 111917360,.tip 86451216,.tip 111915312],.fork [.tip 78592528,.tip 103111200,.fork [.tip 203711760,.tip 86406416,.tip 245969680,.tip 100090640],.tip 103654561,.tip 103498784,.tip 100092176],.tip 103654305]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_4_3 : Checked 4 [[6], [4], [3]] [[10], [9], [7]] [0, 1, 2, 5, 8, 11, 12, 13] := ⟨cp6_4_3, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_4_5 := Cert.fork [.tip 87141169,.fork [.tip 86459408,.tip 87140656,.tip 87140656,.tip 111778448,.tip 87140656,.tip 112285968],.fork [.tip 78215696,.tip 112282416,.tip 103381808,.tip 103381808,.tip 112282416,.tip 86984976],.fork [.tip 78730288,.tip 112273968,.tip 112286512,.tip 103363632,.tip 112284720,.tip 104156048],.fork [.tip 78752576,.tip 103053728,.tip 103119680,.tip 111754048,.tip 78337072,.tip 78987568],.fork [.tip 103119376,.tip 112274336,.tip 111895088,.tip 111895088,.tip 104168849,.tip 112294416],.fork [.tip 112272400,.tip 103120192,.tip 112015777,.tip 87370544,.tip 87375168,.tip 112441616],.tip 104098721]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_4_5 : Checked 4 [[6], [4], [5]] [[8], [9], [7]] [0, 1, 2, 3, 10, 11, 12, 13] := ⟨cp6_4_5, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_4_8 := Cert.fork [.fork [.tip 112441616,.tip 87112240,.tip 87533840,.tip 112010144,.tip 87071280,.tip 111963296],.fork [.tip 82519056,.tip 87140656,.tip 104147760,.tip 87141168,.tip 104106288,.tip 112285968],.fork [.tip 103111184,.tip 104147520,.tip 112280112,.tip 112280112,.tip 112280624,.tip 103500048],.fork [.tip 78730288,.tip 112273968,.tip 103365952,.tip 112281904,.tip 112284720,.tip 104154256],.fork [.tip 111711280,.tip 104147776,.tip 86913680,.tip 111749952,.tip 78337072,.tip 78987568],.fork [.tip 112278032,.tip 87391633,.tip 112345760,.tip 112345760,.tip 78228289,.tip 78228288],.fork [.tip 112272400,.tip 87253792,.tip 104147872,.tip 87241504,.tip 87254048,.tip 112441616],.fork [.tip 87387184,.tip 87385136,.tip 116869648,.tip 116869648,.tip 87370544,.tip 112441872]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_4_8 : Checked 4 [[6], [4], [8]] [[5], [9], [7]] [0, 1, 2, 3, 10, 11, 12, 13] := ⟨cp6_4_8, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_4_10 := Cert.fork [.fork [.tip 112438032,.tip 103239984,.tip 87537936,.tip 95709600,.tip 101929264,.tip 87395088],.fork [.tip 86464784,.tip 104152112,.tip 87143472,.tip 111772080,.tip 87145520,.tip 112281872],.fork [.tip 112273936,.tip 103382064,.fork [.tip 177488656,.tip 70215952,.tip 229048848,.tip 90456848],.fork [.tip 206853136,.tip 70218256,.tip 99370000,.tip 84448272],.tip 94839824,.tip 78495040],.fork [.tip 112273936,.tip 104147520,.tip 112278848,.fork [.tip 215241232,.tip 70214672,.tip 202396176,.tip 90460688],.tip 104154256,.tip 104106640],.fork [.tip 110186896,.tip 95765648,.tip 112278705,.fork [.tip 176837392,.tip 70214672,.tip 227562000,.tip 210391824],.fork [.tip 107029776,.tip 206742800,.tip 44204560,.tip 107939104],.tip 78490176],.fork [.tip 111710512,.tip 91716128,.fork [.tip 215261712,.tip 99566352,.tip 90898960,.tip 103490064],.fork [.tip 206853136,.tip 233337360,.tip 90719248,.tip 84448272],.tip 86451216,.tip 78991664],.fork [.tip 103234064,.tip 90776608,.tip 86881328,.tip 104111009,.tip 86878512,.tip 112412944],.fork [.tip 95787312,.tip 87394592,.tip 116742416,.tip 86878512,.tip 111423792,.tip 108362256]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_4_10 : Checked 4 [[6], [4], [10]] [[3], [9], [7]] [0, 1, 2, 5, 8, 11, 12, 13] := ⟨cp6_4_10, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_4_11 := Cert.fork [.fork [.tip 112442384,.tip 87533840,.tip 87533840,.tip 87536400,.tip 87392656,.tip 87399440],.tip 87141168,.fork [.tip 78732592,.tip 245971488,.tip 112287024,.tip 112287024,.tip 86451216,.tip 78495040],.fork [.tip 115823648,.tip 103769104,.fork [.tip 22328336,.tip 227165200,.tip 99501072,.tip 48518160],.fork [.tip 76195088,.tip 70214160,.tip 99431440,.tip 77612048],.tip 95763744,.tip 78494272],.fork [.tip 115831840,.tip 103769104,.fork [.tip 22328336,.tip 99390224,.tip 227054352,.tip 48518160],.fork [.tip 210412816,.tip 99504912,.tip 21664528,.tip 73679888],.tip 103768848,.tip 78490176],.fork [.tip 95765648,.tip 95771936,.fork [.tip 90613008,.tip 82330384,.tip 224412432,.tip 236280080],.fork [.tip 220230688,.tip 218657296,.tip 17601040,.tip 236274704],.tip 90907664,.tip 78994736],.fork [.tip 112441632,.tip 116868128,.tip 95010080,.tip 95010080,.tip 111655456,.tip 112442384],.fork [.tip 86875424,.tip 103052192,.tip 116873488,.tip 95763760,.tip 95763760,.tip 108501520]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_4_11 : Checked 4 [[6], [4], [11]] [[2], [9], [7]] [0, 1, 3, 5, 8, 10, 12, 13] := ⟨cp6_4_11, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_4_12 := Cert.fork [.tip 95710368,.fork [.tip 103110928,.tip 95926816,.tip 103380016,.tip 112282416,.tip 111655456,.tip 103528720],.fork [.tip 103234064,.tip 95713824,.tip 111916080,.tip 111911216,.tip 111442464,.tip 108476944],.fork [.tip 103228432,.tip 95766816,.tip 104147632,.fork [.tip 108463376,.tip 76067856,.tip 77747216,.tip 108311056],.tip 95758880,.tip 112441616],.fork [.tip 112272400,.tip 111706912,.fork [.tip 81995024,.tip 235578640,.tip 250679824,.tip 77017616],.tip 95758880,.tip 95757088,.tip 78990400],.fork [.tip 112277776,.tip 250831920,.tip 91706416,.fork [.tip 103498256,.tip 202290192,.tip 29922320,.tip 218776592],.tip 111750208,.tip 103491856],.fork [.tip 103250192,.tip 87538208,.tip 95010080,.tip 95010080,.tip 111655456,.tip 108493072],.tip 86879280]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_4_12 : Checked 4 [[6], [4], [12]] [[1], [9], [7]] [0, 2, 3, 5, 8, 10, 11, 13] := ⟨cp6_4_12, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_4_13 := Cert.fork [.tip 95788320,.tip 103391920,.tip 104153776,.tip 104090288,.fork [.tip 112441616,.tip 111713056,.tip 116877584,.tip 111500064,.tip 111500064,.tip 87276320],.tip 95767600,.fork [.tip 108358160,.tip 246376720,.tip 116750864,.tip 116750864,.tip 116751120,.tip 108358160],.tip 87399712]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_4_13 : Checked 4 [[6], [4], [13]] [[0], [9], [7]] [1, 2, 3, 5, 8, 10, 11, 12] := ⟨cp6_4_13, by decide +kernel⟩
theorem p6_4 : Pass 5 [[6], [4]] [[9], [7]] [0, 1, 2, 3, 5, 8, 10, 11, 12, 13] := by
  apply branch
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact passed p6_4_0
  · exact passed p6_4_1
  · exact passed p6_4_2
  · exact passed p6_4_3
  · exact passed p6_4_5
  · exact passed p6_4_8
  · exact passed p6_4_10
  · exact passed p6_4_11
  · exact passed p6_4_12
  · exact passed p6_4_13
set_option maxRecDepth 4096 in
def cp6_5_0 := Cert.fork [.tip 95788304,.tip 95005728,.tip 95911184,.tip 95783456,.fork [.tip 249971728,.tip 116369680,.tip 95922448,.tip 95911184,.tip 95911184,.tip 107983376],.tip 95911184,.fork [.tip 107985168,.tip 95926544,.tip 116374032,.tip 116374032,.tip 95911184,.tip 112426256],.tip 112229664]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_5_0 : Checked 4 [[6], [5], [0]] [[13], [8], [7]] [1, 2, 3, 4, 9, 10, 11, 12] := ⟨cp6_5_0, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_5_1 := Cert.fork [.tip 86879264,.fork [.tip 108493072,.tip 87112992,.tip 87112992,.tip 111779104,.tip 87270432,.tip 112442128],.fork [.tip 111901728,.tip 112286496,.tip 112286496,.tip 112286496,.tip 112286496,.tip 103324704],.fork [.tip 112441616,.tip 112273952,.tip 103365408,.tip 112286496,.tip 103319840,.tip 112441616],.fork [.tip 112441616,.tip 95783200,.tip 112278304,.tip 95787808,.tip 95781920,.tip 112441616],.fork [.tip 108472848,.tip 112278304,.tip 112278304,.tip 95787808,.tip 95787808,.tip 108341776],.fork [.tip 250583312,.tip 103267104,.tip 112278816,.tip 95788320,.tip 108487712,.tip 108493840],.tip 95781664]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_5_1 : Checked 4 [[6], [5], [1]] [[12], [8], [7]] [0, 2, 3, 4, 9, 10, 11, 13] := ⟨cp6_5_1, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_5_2 := Cert.fork [.tip 86874657,.fork [.tip 250829072,.tip 91719952,.tip 91724304,.tip 250829072,.tip 91724304,.tip 112036368],.fork [.tip 103520800,.tip 78732576,.tip 112285984,.tip 95783456,.tip 112287008,.tip 85170720],.fork [.tip 95509280,.tip 111516960,.tip 95783456,.tip 112285984,.tip 103523360,.tip 103324448],.fork [.tip 78490688,.tip 111516960,.tip 95781664,.tip 95787296,.tip 112436256,.tip 95460128],.fork [.tip 112142864,.tip 108489248,.tip 112285984,.tip 95783456,.tip 112437792,.tip 112018448],.fork [.tip 112040208,.tip 103267104,.tip 95788320,.tip 95788320,.tip 112442144,.tip 112041232],.tip 95781793]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_5_2 : Checked 4 [[6], [5], [2]] [[11], [8], [7]] [0, 1, 3, 4, 9, 10, 12, 13] := ⟨cp6_5_2, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_5_3 := Cert.fork [.tip 86879281,.tip 87387184,.fork [.tip 112023824,.tip 83335968,.tip 112285984,.tip 112285984,.tip 91724576,.tip 112018448],.fork [.tip 112163088,.tip 95509568,.tip 103112000,.tip 103765040,.tip 95507344,.tip 112280608],.fork [.tip 112163088,.tip 112278048,.tip 95494976,.tip 112034704,.tip 112415776,.tip 78990400],.fork [.tip 78731808,.tip 83335968,.tip 112285984,.tip 112285984,.tip 250698528,.tip 112286240],.fork [.tip 103758352,.tip 112036160,.tip 100094736,.tip 87375152,.tip 87375152,.tip 103791120],.tip 95781793]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_5_3 : Checked 4 [[6], [5], [3]] [[10], [8], [7]] [0, 1, 2, 4, 9, 11, 12, 13] := ⟨cp6_5_3, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_5_4 := Cert.fork [.tip 87395121,.fork [.tip 91707664,.tip 112290096,.tip 112290096,.tip 87395120,.tip 112290096,.tip 112285968],.fork [.tip 111495968,.tip 78220096,.tip 87006016,.tip 103379600,.tip 111774608,.tip 111765792],.fork [.tip 103633968,.tip 103115312,.tip 112290352,.tip 94975024,.tip 103633968,.tip 112022560],.fork [.tip 79006528,.tip 111512384,.tip 82329904,.tip 90723376,.tip 103584400,.tip 78990400],.fork [.tip 112146960,.tip 111512384,.tip 112294720,.tip 111690032,.fork [.tip 208351760,.tip 206615824,.tip 241996560,.tip 233517584],.tip 87395136],.fork [.tip 103752736,.tip 112278848,.tip 112290208,.tip 86343729,.tip 87375168,.tip 112441616],.tip 112288673]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_5_4 : Checked 4 [[6], [5], [4]] [[9], [8], [7]] [0, 1, 2, 3, 10, 11, 12, 13] := ⟨cp6_5_4, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_5_9 := Cert.fork [.fork [.tip 103752720,.tip 87108400,.tip 111891232,.tip 78336800,.tip 87398961,.tip 111774480],.fork [.tip 91707664,.tip 87394608,.tip 87394608,.tip 94732449,.tip 112232752,.tip 112285968],.fork [.tip 87395136,.tip 111496256,.tip 111772208,.tip 111772208,.tip 111772720,.tip 78998592],.fork [.tip 111512112,.tip 112273968,.tip 103506480,.tip 82596912,.tip 79002432,.tip 111506464],.fork [.tip 94934064,.tip 111516480,.tip 82788656,.tip 91182128,.tip 78468144,.tip 111506464],.fork [.tip 111765792,.fork [.tip 208175632,.tip 95094032,.tip 94925584,.tip 220234256],.tip 112433984,.tip 112015921,.tip 78228288,.tip 111495968],.fork [.tip 111769888,.tip 111970608,.tip 86872864,.tip 86872864,.tip 87386416,.tip 112441616],.fork [.tip 103752720,.tip 87385136,.tip 87385136,.tip 87386416,.tip 78490673,.tip 112294416]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_5_9 : Checked 4 [[6], [5], [9]] [[4], [8], [7]] [0, 1, 2, 3, 10, 11, 12, 13] := ⟨cp6_5_9, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_5_10 := Cert.fork [.fork [.tip 86350384,.tip 115942432,.tip 87398961,.tip 95709600,.tip 76427936,.tip 111655456],.fork [.tip 91707664,.tip 112278832,.tip 91706128,.tip 91706128,.fork [.tip 203731728,.tip 82248720,.tip 216044304,.tip 77771536],.tip 112237872],.fork [.tip 78224688,.tip 87129392,.tip 111779120,.tip 111779120,.tip 111774512,.tip 87072048],.fork [.tip 79006272,.tip 78732352,.tip 78363456,.tip 111655744,.tip 103322512,.tip 95783488],.fork [.tip 79006272,.tip 78879296,.tip 112278336,.tip 78340416,.tip 111909440,.tip 95767616],.fork [.tip 111713584,.tip 111512480,.tip 111911216,.tip 111911216,.tip 112280752,.tip 78993952],.fork [.tip 112409104,.fork [.tip 90382864,.tip 228791056,.tip 26632720,.tip 233218576],.tip 86883632,.tip 224813584,.tip 95763760,.tip 86875440],.fork [.tip 95781936,.tip 87368736,.tip 87387280,.tip 86878512,.tip 86878512,.tip 112441872]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_5_10 : Checked 4 [[6], [5], [10]] [[3], [8], [7]] [0, 1, 2, 4, 9, 11, 12, 13] := ⟨cp6_5_10, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_5_11 := Cert.fork [.fork [.tip 108484912,.tip 116098080,.tip 95902496,.tip 95902496,.tip 95757216,.tip 111516192],.tip 87395120,.fork [.tip 116480544,.tip 116742944,.tip 95770912,.tip 95770912,.tip 83188512,.tip 95918624],.fork [.tip 79006272,.tip 95921184,.tip 103236144,.tip 107501872,.tip 95763744,.tip 78490688],.fork [.tip 95771424,.tip 91527712,.tip 80499872,.tip 95770912,.tip 111655456,.tip 95771424],.fork [.tip 95771680,.tip 111917856,.tip 95770912,.tip 95770912,.tip 78363424,.tip 95771680],.fork [.tip 112441632,.tip 95010080,.tip 95010080,.tip 95010080,.tip 87375136,.tip 87399712],.fork [.tip 86875424,.tip 116873488,.tip 116869392,.tip 86883632,.tip 86850592,.tip 112441872]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_5_11 : Checked 4 [[6], [5], [11]] [[2], [8], [7]] [0, 1, 3, 4, 9, 10, 12, 13] := ⟨cp6_5_11, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_5_12 := Cert.fork [.tip 95781664,.fork [.tip 246241552,.tip 95927072,.tip 111774128,.tip 95763744,.tip 111655712,.tip 108358160],.fork [.tip 112441616,.tip 111754544,.tip 111754544,.tip 95508800,.tip 95758912,.tip 94739488],.fork [.tip 112441616,.tip 111500608,.tip 103363248,.tip 112284336,.tip 95763776,.tip 112441616],.fork [.tip 112441616,.fork [.tip 207901712,.tip 201999632,.tip 246223376,.tip 218780688],.tip 112276144,.tip 95766816,.tip 95758880,.tip 112441616],.fork [.tip 112405008,.tip 95765648,.tip 95771424,.tip 95771424,.tip 95766848,.tip 112273936],.fork [.tip 246389008,.tip 87538464,.tip 95010080,.tip 87375136,.tip 111655712,.tip 108362768],.tip 86879264]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_5_12 : Checked 4 [[6], [5], [12]] [[1], [8], [7]] [0, 2, 3, 4, 9, 10, 11, 13] := ⟨cp6_5_12, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_5_13 := Cert.fork [.tip 112229664,.tip 87392944,.tip 112280240,.tip 112280240,.fork [.tip 112403472,.tip 111713056,.tip 111895584,.tip 95771424,.tip 111500064,.tip 87276320],.tip 229596466,.fork [.tip 112441616,.tip 100104464,.tip 112179728,.tip 112179728,.tip 112179984,.tip 112442400],.tip 87399712]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_5_13 : Checked 4 [[6], [5], [13]] [[0], [8], [7]] [1, 2, 3, 4, 9, 10, 11, 12] := ⟨cp6_5_13, by decide +kernel⟩
theorem p6_5 : Pass 5 [[6], [5]] [[8], [7]] [0, 1, 2, 3, 4, 9, 10, 11, 12, 13] := by
  apply branch
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact passed p6_5_0
  · exact passed p6_5_1
  · exact passed p6_5_2
  · exact passed p6_5_3
  · exact passed p6_5_4
  · exact passed p6_5_9
  · exact passed p6_5_10
  · exact passed p6_5_11
  · exact passed p6_5_12
  · exact passed p6_5_13
set_option maxRecDepth 4096 in
def cp6_8_0 := Cert.fork [.tip 87399712,.fork [.tip 107976976,.tip 87374880,.tip 87374880,.tip 229591312,.tip 95009824,.tip 112237856],.fork [.tip 107976976,.tip 111499808,.tip 95766816,.tip 111778608,.tip 111712800,.tip 87072032],.fork [.tip 107975184,.tip 95758880,.tip 95763248,.tip 95765536,.tip 95765536,.tip 233980944],.tip 104153776,.tip 104153776,.tip 87138992,.tip 112229664]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_8_0 : Checked 4 [[6], [8], [0]] [[13], [5], [7]] [1, 2, 3, 4, 9, 10, 11, 12] := ⟨cp6_8_0, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_8_1 := Cert.fork [.tip 86879264,.fork [.tip 99588368,.tip 86489888,.tip 95771936,.tip 95771936,.tip 91710496,.tip 95767584],.fork [.tip 107293200,.tip 111901728,.tip 111901728,.tip 111901728,.tip 111901728,.tip 95767584],.fork [.tip 111778080,.tip 95758880,.tip 111754016,.tip 95771424,.fork [.tip 172528400,.tip 99584016,.tip 237261840,.tip 172528400],.tip 95767584],.fork [.tip 79010080,.tip 95763776,.tip 95763232,.tip 112282032,.tip 111500608,.tip 78865456],.fork [.tip 112421408,.tip 111639584,.tip 95910944,.tip 95910944,.tip 95910944,.tip 112286752],.fork [.tip 103774480,.tip 95763744,.fork [.tip 17974032,.tip 82084624,.tip 76194576,.tip 201999120],.fork [.tip 67785744,.tip 234050576,.tip 218805264,.tip 235557904],.tip 233912848,.tip 103775248],.tip 95781664]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_8_1 : Checked 4 [[6], [8], [1]] [[12], [5], [7]] [0, 2, 3, 4, 9, 10, 11, 13] := ⟨cp6_8_1, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_8_2 := Cert.fork [.fork [.tip 108485664,.tip 86883360,.tip 95902752,.tip 95902752,.tip 95896608,.tip 112442400],.fork [.tip 234051856,.tip 87538464,.tip 234048016,.tip 241785104,.tip 234047760,.tip 87072032],.fork [.tip 95132192,.tip 91716640,.tip 111909152,.tip 95771680,.tip 111918112,.tip 94935584],.fork [.tip 95767616,.tip 95763744,.tip 95762721,.tip 95770912,.tip 111911968,.tip 94935840],.fork [.tip 78490688,.tip 95763744,.tip 112284848,.tip 103242032,.tip 95921184,.tip 78752320],.fork [.tip 78490688,.tip 111655968,.tip 95918368,.tip 86489648,.tip 95927328,.tip 112287024],.fork [.tip 103520528,.tip 95927072,.tip 87395120,.tip 87395120,.tip 95927072,.tip 95460640],.fork [.tip 111516704,.tip 94663328,.tip 95910944,.tip 95910944,.tip 111903776,.tip 95788064]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_8_2 : Checked 4 [[6], [8], [2]] [[11], [5], [7]] [0, 1, 3, 4, 9, 10, 12, 13] := ⟨cp6_8_2, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_8_3 := Cert.fork [.fork [.tip 78887456,.tip 94870320,.tip 104100769,.tip 104098208,.tip 115942432,.tip 87399712],.fork [.tip 107686160,.tip 112016688,.tip 111754272,.tip 87391536,.fork [.tip 203584016,.tip 224729104,.tip 224686864,.tip 232157712],.tip 111778848],.fork [.tip 111500320,.tip 83335968,.tip 111909152,.tip 111909152,.tip 111917856,.tip 95140656],.fork [.tip 95767616,.tip 112341904,.tip 94716224,.tip 112272192,.tip 95040400,.tip 78752320],.fork [.tip 95783488,.tip 112284048,.tip 94872384,.tip 103112000,.tip 112286272,.tip 78752320],.fork [.tip 111647264,.tip 111655712,.tip 111779120,.tip 111779120,.tip 116890400,.tip 87276336],.fork [.tip 78879008,.tip 87393424,.tip 90858000,.tip 87399728,.tip 112278832,.tip 78224688],.fork [.tip 111516960,.tip 104307504,.tip 87145009,.tip 87140656,.tip 111647536,.tip 87267856]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_8_3 : Checked 4 [[6], [8], [3]] [[10], [5], [7]] [0, 1, 2, 4, 9, 11, 12, 13] := ⟨cp6_8_3, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_8_4 := Cert.fork [.fork [.tip 78486064,.tip 87390752,.tip 111629088,.tip 87511840,.tip 87390752,.tip 95459888],.fork [.tip 99296288,.tip 112016432,.tip 87386416,.tip 111770256,.tip 111975472,.tip 111770144],.fork [.tip 111495968,.tip 111496000,.tip 111770432,.tip 86913680,.tip 87385235,.tip 111765792],.fork [.tip 78468144,.tip 111503920,.tip 95125808,.tip 95130672,.tip 112022576,.tip 112022560],.fork [.tip 112280624,.tip 103322256,.tip 91439664,.tip 241718320,.tip 79006272,.tip 79006256],.fork [.tip 111772720,.fork [.tip 220218128,.tip 206480144,.tip 227582736,.tip 233325328],.tip 111772208,.tip 111772208,.tip 78228544,.tip 78990384],.fork [.tip 78586912,.tip 112237616,.tip 87140658,.tip 87394608,.tip 112278576,.tip 78220608],.fork [.tip 87267600,.tip 87141168,.tip 87139376,.tip 87140656,.tip 104147760,.tip 108217360]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_8_4 : Checked 4 [[6], [8], [4]] [[9], [5], [7]] [0, 1, 2, 3, 10, 11, 12, 13] := ⟨cp6_8_4, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_8_9 := Cert.fork [.tip 104162208,.fork [.tip 103766304,.tip 87374896,.fork [.tip 76321808,.tip 99693344,.tip 237438240,.tip 82080784],.tip 112290208,.tip 112278848,.tip 103760928],.fork [.tip 87395136,.fork [.tip 77763344,.tip 206746400,.tip 34506000,.tip 86414096],.tip 111690032,.tip 112290209,.tip 79006528,.tip 78752576],.fork [.tip 111778624,.tip 111500096,.tip 241975600,.tip 241980464,.tip 112294720,.tip 111506464],.fork [.tip 103633968,.tip 103629968,.tip 91454000,.tip 242177072,.tip 78468144,.tip 111506464],.fork [.tip 111765792,.tip 87395216,.tip 103379600,.tip 111778608,.tip 87395136,.tip 111495968],.fork [.tip 87128352,.tip 112294960,.tip 87395120,.tip 112290096,.tip 103627824,.tip 78734368],.tip 87141168]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_8_9 : Checked 4 [[6], [8], [9]] [[4], [5], [7]] [0, 1, 2, 3, 10, 11, 12, 13] := ⟨cp6_8_9, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_8_10 := Cert.fork [.tip 95527840,.fork [.tip 99297552,.tip 87375152,.tip 111754416,.tip 87537968,.tip 95783328,.tip 79010848],.fork [.tip 78228544,.tip 108495904,.tip 111911216,.tip 111911216,.tip 111813808,.tip 79010848],.fork [.tip 78990400,.tip 101856144,.tip 111500096,.tip 112278336,.tip 85078928,.tip 95529536],.fork [.tip 112280608,.tip 103322000,.tip 103782960,.tip 99832880,.tip 103240736,.tip 79006240],.fork [.tip 95101968,.tip 103523360,.tip 103520544,.tip 103520544,.tip 86490144,.tip 103520800],.fork [.tip 86981136,.tip 86879280,.tip 95788336,.tip 99300112,.tip 112278832,.tip 87399456],.tip 86871344]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_8_10 : Checked 4 [[6], [8], [10]] [[3], [5], [7]] [0, 1, 2, 4, 9, 11, 12, 13] := ⟨cp6_8_10, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_8_11 := Cert.fork [.tip 95527840,.fork [.tip 108222736,.tip 95788320,.tip 95788320,.tip 241924368,.tip 95788320,.tip 95788320],.fork [.tip 98911248,.tip 108501792,.tip 112433440,.tip 112433440,.tip 108501792,.tip 95787552],.fork [.tip 95787808,.tip 112436256,.tip 95781664,.tip 95787296,.tip 111516960,.tip 95787808],.fork [.tip 95783456,.tip 91527712,.tip 95783456,.tip 112285984,.tip 78887456,.tip 95783456],.fork [.tip 95783456,.tip 91724576,.tip 103520544,.tip 103520544,.tip 91724576,.tip 112286752],.fork [.tip 103520528,.tip 87399712,.tip 87399712,.tip 91453712,.tip 112442144,.tip 95509520],.tip 86871344]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_8_11 : Checked 4 [[6], [8], [11]] [[2], [5], [7]] [0, 1, 3, 4, 9, 10, 12, 13] := ⟨cp6_8_11, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_8_12 := Cert.fork [.tip 95781664,.fork [.tip 101955872,.tip 112442144,.tip 95788320,.tip 95788320,.tip 103267104,.tip 87071024],.fork [.tip 107293200,.tip 95788064,.tip 112426016,.tip 112426016,.tip 112278560,.tip 94857760],.fork [.tip 95459616,.tip 95781920,.tip 111751856,.tip 95783200,.tip 95783200,.tip 94735680],.fork [.tip 103323936,.tip 103319840,.tip 95783456,.tip 112281888,.tip 112273952,.tip 111510576],.fork [.tip 95503392,.tip 112286752,.tip 112286752,.tip 112286752,.tip 112286752,.tip 94723104],.fork [.tip 103512336,.tip 112442144,.tip 87399712,.tip 87399712,.tip 91306512,.tip 103513104],.tip 86879264]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_8_12 : Checked 4 [[6], [8], [12]] [[1], [5], [7]] [0, 2, 3, 4, 9, 10, 11, 13] := ⟨cp6_8_12, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_8_13 := Cert.fork [.tip 104103200,.fork [.tip 110189600,.tip 95534112,.tip 116361504,.tip 111639584,.tip 104152096,.tip 78752288],.fork [.tip 107976976,.tip 104110624,.tip 95533856,.tip 104151840,.tip 104151584,.tip 95648784],.fork [.tip 104111392,.tip 104110880,.tip 104294944,.tip 111634976,.tip 104151840,.tip 95650832],.tip 95529504,.tip 95529504,.tip 94997792,.tip 95010080]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_8_13 : Checked 4 [[6], [8], [13]] [[0], [5], [7]] [1, 2, 3, 4, 9, 10, 11, 12] := ⟨cp6_8_13, by decide +kernel⟩
theorem p6_8 : Pass 5 [[6], [8]] [[5], [7]] [0, 1, 2, 3, 4, 9, 10, 11, 12, 13] := by
  apply branch
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact passed p6_8_0
  · exact passed p6_8_1
  · exact passed p6_8_2
  · exact passed p6_8_3
  · exact passed p6_8_4
  · exact passed p6_8_9
  · exact passed p6_8_10
  · exact passed p6_8_11
  · exact passed p6_8_12
  · exact passed p6_8_13
set_option maxRecDepth 4096 in
def cp6_9_0 := Cert.fork [.tip 87399712,.fork [.tip 246368784,.tip 116750864,.tip 234191376,.tip 246368528,.tip 246233616,.tip 234187280],.tip 95767600,.fork [.tip 107985168,.tip 116370192,.tip 95758880,.tip 116369680,.tip 116370192,.tip 112426256],.tip 104090288,.tip 116369936,.tip 103391920,.tip 112229664]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_9_0 : Checked 4 [[6], [9], [0]] [[13], [4], [7]] [1, 2, 3, 5, 8, 10, 11, 12] := ⟨cp6_9_0, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_9_1 := Cert.fork [.tip 86879264,.fork [.tip 108493072,.tip 250427664,.tip 95771936,.tip 95771936,.tip 111917600,.tip 103250192],.fork [.tip 107305488,.tip 95771168,.tip 111916080,.tip 229485618,.tip 95771168,.tip 103234064],.fork [.tip 79006240,.tip 95757088,.tip 95758880,.fork [.tip 77006864,.tip 94966800,.tip 94917648,.tip 228934928],.tip 111706912,.tip 103228432],.fork [.tip 112441616,.tip 229331984,.fork [.tip 250394640,.tip 90772752,.tip 86196752,.tip 108487952],.tip 104147632,.tip 250436112,.tip 112272400],.fork [.tip 108472592,.tip 250566928,.tip 91706416,.tip 91701552,.tip 250566928,.tip 112277776],.fork [.tip 250583312,.tip 250427664,.tip 91711760,.tip 111764528,.tip 95926816,.tip 91199760],.tip 95711905]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_9_1 : Checked 4 [[6], [9], [1]] [[12], [4], [7]] [0, 2, 3, 5, 8, 10, 11, 13] := ⟨cp6_9_1, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_9_2 := Cert.fork [.fork [.tip 112441872,.tip 95763232,.tip 116863760,.tip 86883104,.tip 86883104,.tip 116873504],.fork [.tip 250829072,.tip 250689808,.tip 95010080,.tip 95010080,.tip 87532576,.tip 94936352],.fork [.tip 111500592,.tip 103359504,.fork [.tip 90612752,.tip 42492944,.tip 224412432,.tip 112285968],.fork [.tip 102061328,.tip 17601552,.tip 201880592,.tip 103490832],.tip 111917600,.tip 95765648],.fork [.tip 233264160,.tip 111500576,.fork [.tip 210416656,.tip 85217808,.tip 74535440,.tip 17871888],.fork [.tip 73684240,.tip 42632208,.tip 74531856,.tip 90457360],.tip 111911968,.tip 93551136],.fork [.tip 99562528,.tip 95763744,.fork [.tip 210416656,.tip 48911120,.tip 84562704,.tip 17871888],.fork [.tip 220222736,.tip 47223568,.tip 218665744,.tip 82330896],.tip 108086288,.tip 104160320],.fork [.tip 78495040,.tip 103498768,.fork [.tip 82224144,.tip 44319760,.tip 220660240,.tip 103364880],.fork [.tip 103331088,.tip 42505232,.tip 224416784,.tip 112280848],.tip 103504144,.tip 104160560],.fork [.tip 112285968,.tip 95926816,.tip 104166448,.tip 87141168,.tip 250160160,.tip 78220080],.fork [.tip 111442720,.tip 87538192,.tip 87538192,.tip 116869392,.tip 87538192,.tip 112441872]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_9_2 : Checked 4 [[6], [9], [2]] [[11], [4], [7]] [0, 1, 3, 5, 8, 10, 12, 13] := ⟨cp6_9_2, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_9_3 := Cert.fork [.fork [.tip 112438032,.tip 94847280,.tip 116881680,.tip 104098208,.tip 87394592,.tip 87538208],.fork [.tip 107686160,.tip 112016176,.tip 87389232,.tip 95900721,.tip 91300896,.tip 93428016],.fork [.tip 111499552,.tip 94970896,.fork [.tip 215237648,.tip 44319760,.tip 103621392,.tip 86450704],.fork [.tip 90350096,.tip 48514064,.tip 94831376,.tip 90481168],.tip 103635216,.tip 78757184],.fork [.tip 95771712,.fork [.tip 216085520,.tip 203445520,.tip 73860368,.tip 107820048],.fork [.tip 203596304,.tip 103580176,.tip 70190096,.tip 242000400],.fork [.tip 208052752,.tip 112288272,.tip 102856720,.tip 242164240],.fork [.tip 112424976,.tip 72373520,.tip 73565456,.tip 108487952],.tip 112278288],.fork [.tip 104106640,.fork [.tip 216085520,.tip 250287376,.tip 224412944,.tip 107820048],.tip 112016704,.tip 104152384,.tip 103131712,.tip 112278288],.fork [.tip 78495040,.tip 86844432,.fork [.tip 215237648,.tip 44319760,.tip 70207760,.tip 237445648],.fork [.tip 90350096,.tip 219431952,.tip 70211600,.tip 91267600],.tip 103381264,.tip 112273936],.fork [.tip 90654992,.tip 116423200,.tip 87143472,.tip 95722401,.tip 235881504,.tip 103365136],.fork [.tip 87395088,.tip 30162080,.tip 116881680,.tip 87538448,.tip 87140656,.tip 108362256]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_9_3 : Checked 4 [[6], [9], [3]] [[10], [4], [7]] [0, 1, 2, 5, 8, 11, 12, 13] := ⟨cp6_9_3, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_9_5 := Cert.fork [.fork [.tip 108362000,.tip 111773984,.tip 87110432,.tip 116730384,.tip 86809136,.tip 111917600],.fork [.tip 112441872,.tip 111508800,.tip 111771968,.tip 111778448,.tip 87329072,.tip 103228432],.fork [.tip 112412944,.tip 78228289,.tip 111770416,.tip 111770416,.tip 111764528,.tip 112278032],.fork [.tip 111498288,.tip 111493424,.tip 86342464,.tip 111899696,.tip 103131968,.tip 78756256],.fork [.tip 111711280,.tip 104156048,.tip 78625600,.tip 86489920,.tip 78337072,.tip 78752304],.fork [.tip 112286224,.tip 78999617,.tip 111895088,.tip 111895088,.tip 103375888,.tip 103111184],.fork [.tip 112034624,.tip 104106288,.tip 87141168,.tip 104147760,.tip 87140656,.tip 86451216],.fork [.tip 112294160,.tip 87538192,.tip 87538192,.tip 87538192,.tip 87538192,.tip 108362256]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_9_5 : Checked 4 [[6], [9], [5]] [[8], [4], [7]] [0, 1, 2, 3, 10, 11, 12, 13] := ⟨cp6_9_5, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_9_8 := Cert.fork [.tip 104162208,.fork [.tip 108484880,.tip 87375168,.tip 87370544,.tip 111778448,.tip 111508800,.tip 103228432],.fork [.tip 103762192,.fork [.tip 216175120,.tip 108471568,.tip 249992464,.tip 103764496],.tip 104166048,.tip 104166048,.tip 104147872,.tip 103119376],.fork [.tip 111498288,.tip 111493424,.tip 104166032,.tip 104147776,.tip 104168001,.tip 78752576],.fork [.tip 104158256,.tip 104154256,.tip 111768208,.tip 78625856,.tip 78337072,.tip 78752304],.fork [.tip 103381520,.tip 104155952,.tip 104155952,.tip 104155952,.tip 104155952,.tip 78215696],.fork [.tip 79004480,.tip 87140656,.tip 87128369,.tip 87140656,.tip 87140656,.tip 86451216],.tip 87141168]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_9_8 : Checked 4 [[6], [9], [8]] [[5], [4], [7]] [0, 1, 2, 3, 10, 11, 12, 13] := ⟨cp6_9_8, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_9_10 := Cert.fork [.tip 103654304,.fork [.tip 250292496,.tip 87375152,.fork [.tip 48260112,.tip 250549520,.tip 245589008,.tip 100090640],.fork [.tip 219611920,.tip 229028880,.tip 229061648,.tip 220488976],.tip 95761056,.tip 112274192],.fork [.tip 104159520,.tip 94970896,.tip 111769905,.fork [.tip 90354704,.tip 86287376,.tip 74261264,.tip 94942224],.tip 103635216,.tip 112274192],.fork [.tip 103654544,.tip 103654544,.fork [.tip 203600400,.tip 90477072,.tip 74384400,.tip 237548048],.fork [.tip 208056848,.tip 103769360,.tip 229315088,.tip 237711888],.fork [.tip 103634960,.tip 232953104,.tip 206615056,.tip 99960080],.tip 112274192],.fork [.tip 112290320,.tip 95765648,.tip 111566001,.tip 111655488,.tip 103656000,.tip 103115280],.fork [.tip 112290320,.tip 94970896,.tip 103631120,.tip 111917360,.tip 103635216,.tip 78752288],.fork [.tip 99043600,.tip 233382944,.tip 103660848,.tip 103660848,.tip 108231200,.tip 86342160],.tip 87125296]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_9_10 : Checked 4 [[6], [9], [10]] [[3], [4], [7]] [0, 1, 2, 5, 8, 11, 12, 13] := ⟨cp6_9_10, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_9_11 := Cert.fork [.tip 95527840,.fork [.tip 108484880,.tip 250689808,.tip 250833168,.tip 104309792,.tip 104152352,.tip 95534368],.fork [.tip 104303136,.tip 103359504,.tip 95529504,.tip 95529504,.tip 83188256,.tip 95534112],.fork [.tip 217011232,.tip 108225296,.fork [.tip 208057360,.tip 85344784,.tip 229261840,.tip 210809872],.fork [.tip 48305424,.tip 47219216,.tip 229147152,.tip 103105808],.tip 108225552,.tip 104299040],.fork [.tip 104281120,.tip 111911968,.fork [.tip 224834576,.tip 228021008,.tip 74674960,.tip 210809872],.fork [.tip 220411152,.tip 156275472,.tip 222860048,.tip 82519312],.tip 108225552,.tip 104160320],.fork [.tip 104160288,.tip 103498768,.tip 95529504,.tip 95529504,.tip 103504144,.tip 104160288],.tip 95001888,.tip 86871344]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_9_11 : Checked 4 [[6], [9], [11]] [[2], [4], [7]] [0, 1, 3, 5, 8, 10, 12, 13] := ⟨cp6_9_11, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_9_12 := Cert.fork [.tip 95527712,.fork [.tip 112441616,.tip 99957008,.tip 95534368,.tip 95534368,.tip 111655456,.tip 112277776],.fork [.tip 249911824,.tip 99965200,.tip 87274544,.tip 111779120,.tip 99965200,.tip 103234064],.fork [.tip 112441616,.tip 95529504,.fork [.tip 44761616,.tip 245962000,.tip 69879056,.tip 244728336],.tip 95529248,.tip 104147488,.tip 103228432],.fork [.tip 95788304,.tip 246109200,.tip 95529504,.tip 104147488,.tip 99965456,.tip 112272400],.fork [.tip 112404752,.tip 95115536,.tip 95529504,.tip 95529504,.tip 95115536,.tip 112277776],.fork [.tip 91724048,.tip 91568400,.tip 95136016,.tip 103398688,.tip 111655456,.tip 78354704],.tip 87399696]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_9_12 : Checked 4 [[6], [9], [12]] [[1], [4], [7]] [0, 2, 3, 5, 8, 10, 11, 13] := ⟨cp6_9_12, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_9_13 := Cert.fork [.tip 104103200,.fork [.tip 108481040,.tip 116881936,.tip 95926800,.tip 116869392,.tip 250427920,.tip 112437776],.tip 95927056,.fork [.tip 112441616,.tip 104110880,.tip 95927056,.tip 116877584,.tip 104151840,.tip 95788304],.tip 95529504,.tip 95927056,.tip 95505696,.tip 95783440]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_9_13 : Checked 4 [[6], [9], [13]] [[0], [4], [7]] [1, 2, 3, 5, 8, 10, 11, 12] := ⟨cp6_9_13, by decide +kernel⟩
theorem p6_9 : Pass 5 [[6], [9]] [[4], [7]] [0, 1, 2, 3, 5, 8, 10, 11, 12, 13] := by
  apply branch
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact passed p6_9_0
  · exact passed p6_9_1
  · exact passed p6_9_2
  · exact passed p6_9_3
  · exact passed p6_9_5
  · exact passed p6_9_8
  · exact passed p6_9_10
  · exact passed p6_9_11
  · exact passed p6_9_12
  · exact passed p6_9_13
set_option maxRecDepth 4096 in
def cp6_10_0 := Cert.fork [.tip 104299792,.fork [.tip 116367888,.tip 104299792,.tip 104299792,.tip 104299792,.tip 104299792,.tip 111632912],.fork [.tip 78994720,.tip 104299024,.tip 112286528,.tip 95783568,.tip 116347664,.tip 104151824],.fork [.tip 78994720,.tip 234169360,.tip 104299792,.tip 104299792,.tip 116373776,.tip 104151824],.tip 104090288,.tip 104153776,.tip 103391920,.tip 103398160]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_10_0 : Checked 4 [[6], [10], [0]] [[13], [3], [7]] [1, 2, 4, 5, 8, 9, 11, 12] := ⟨cp6_10_0, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_10_1 := Cert.fork [.tip 86879264,.tip 95001904,.fork [.tip 111778080,.tip 246096912,.tip 111778592,.tip 111778592,.tip 108353808,.tip 79145488],.fork [.tip 107950880,.tip 107975456,.tip 112278304,.tip 112423712,.tip 107975456,.tip 103136528],.fork [.tip 112425248,.tip 78871584,.tip 112278304,.tip 95787808,.tip 112426016,.tip 103136528],.fork [.tip 79010080,.tip 108471312,.tip 113597888,.fork [.tip 233912336,.tip 116885776,.tip 237057296,.tip 234046224],.tip 95788064,.tip 103136528],.fork [.tip 91060496,.tip 250583584,.tip 108493856,.tip 103365136,.tip 250583584,.tip 79129360],.tip 95783456]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_10_1 : Checked 4 [[6], [10], [1]] [[12], [3], [7]] [0, 2, 4, 5, 8, 9, 11, 13] := ⟨cp6_10_1, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_10_2 := Cert.fork [.tip 86882848,.fork [.tip 219359760,.tip 246368784,.tip 246368784,.tip 99166736,.tip 246368784,.tip 237852944],.fork [.tip 78490176,.tip 95763744,.tip 104159664,.tip 95720480,.tip 103756560,.tip 79123216],.fork [.tip 78490176,.tip 83335968,.fork [.tip 108077840,.tip 44373008,.tip 81810448,.tip 95771680],.fork [.tip 241345296,.tip 77018128,.tip 208057360,.tip 95771680],.tip 95927328,.tip 110240400],.fork [.tip 110186896,.tip 111655968,.fork [.tip 108221712,.tip 99157008,.tip 99112208,.tip 102794512],.fork [.tip 111383840,.tip 82523152,.tip 82523152,.tip 102974736],.tip 95927328,.tip 95719824],.fork [.tip 104278288,.tip 111655968,.tip 104110512,.fork [.tip 91423504,.tip 112014608,.tip 112010000,.tip 102843152],.tip 116885792,.tip 104160576],.tip 103375408,.tip 87143344]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_10_2 : Checked 4 [[6], [10], [2]] [[11], [3], [7]] [0, 1, 4, 5, 8, 9, 12, 13] := ⟨cp6_10_2, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_10_4 := Cert.fork [.fork [.tip 104162320,.tip 87390752,.tip 87386417,.tip 104100512,.tip 87390752,.tip 104147728],.fork [.tip 104315408,.tip 90514448,.tip 86874400,.tip 86916544,.tip 250435856,.tip 93428016],.fork [.tip 86981408,.tip 111496000,.fork [.tip 203596816,.tip 112157200,.tip 232956432,.tip 111721264],.fork [.tip 107025680,.tip 99557904,.tip 232956432,.tip 102791440],.tip 78608656,.tip 111770400],.fork [.tip 95107616,.tip 104108688,.fork [.tip 102053136,.tip 77616144,.tip 206853136,.tip 112148784],.tip 104152384,.tip 111973008,.tip 112024096],.fork [.tip 111507744,.tip 104108688,.fork [.tip 103503120,.tip 220222480,.tip 176731152,.tip 102849040],.tip 104152384,.tip 111973008,.tip 78287792],.fork [.tip 111880464,.tip 103381776,.fork [.tip 220374032,.tip 99374096,.tip 206853136,.tip 111770416],.fork [.tip 208213264,.tip 99557904,.tip 232956432,.tip 103504144],.tip 78608656,.tip 78994480],.fork [.tip 104108944,.tip 233120784,.tip 103396400,.tip 103449008,.tip 91715856,.tip 103398672],.fork [.tip 104162320,.tip 87145744,.tip 87145744,.tip 87145744,.tip 87145744,.tip 111507984]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_10_4 : Checked 4 [[6], [10], [4]] [[9], [3], [7]] [0, 1, 2, 5, 8, 11, 12, 13] := ⟨cp6_10_4, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_10_5 := Cert.fork [.fork [.tip 111779104,.tip 116728848,.tip 86850096,.tip 104098208,.tip 104315152,.tip 111779104],.fork [.tip 104315408,.tip 87375152,.tip 250245648,.tip 224817680,.tip 108483088,.tip 103133712],.fork [.tip 87384384,.tip 107562000,.tip 111770928,.tip 111770928,.tip 103129920,.tip 103131664],.fork [.tip 78998080,.fork [.tip 77619728,.tip 237568528,.tip 250681360,.tip 84959760],.fork [.tip 215249680,.tip 111739408,.tip 245711648,.tip 210547472],.fork [.tip 206861072,.tip 104137232,.tip 104154384,.tip 84718352],.tip 103131968,.tip 104163904],.fork [.tip 104154128,.tip 104156048,.tip 111508800,.tip 104152384,.tip 111770176,.tip 103131664],.fork [.tip 111713584,.tip 111505824,.tip 104160560,.tip 104160560,.tip 103365136,.tip 78994736],.fork [.tip 87511568,.tip 103526928,.tip 223105552,.tip 214716944,.tip 87375152,.tip 87538192],.fork [.tip 87139376,.tip 116728848,.tip 87145744,.tip 87145744,.tip 104315152,.tip 104151568]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_10_5 : Checked 4 [[6], [10], [5]] [[8], [3], [7]] [0, 1, 2, 4, 9, 11, 12, 13] := ⟨cp6_10_5, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_10_8 := Cert.fork [.tip 104162208,.fork [.tip 100096784,.tip 250174224,.tip 250311440,.tip 225391376,.tip 100092432,.tip 79002384],.fork [.tip 112147216,.tip 107701264,.fork [.tip 107943184,.tip 112155408,.tip 232957200,.tip 70214672],.fork [.tip 232960784,.tip 82539536,.tip 206877712,.tip 70218512],.tip 103129920,.tip 79002384],.fork [.tip 104162320,.tip 111496000,.fork [.tip 208053008,.tip 112158736,.tip 112108816,.tip 242164496],.tip 104147776,.tip 103129921,.tip 103131920],.fork [.tip 112018448,.tip 111508032,.tip 104284305,.tip 111508800,.tip 78993984,.tip 78998032],.fork [.tip 86981392,.tip 104155952,.tip 111770928,.tip 111770928,.tip 86473232,.tip 79002384],.fork [.tip 112155408,.tip 103382288,.tip 250311440,.tip 225391376,.tip 87014160,.tip 100096784],.tip 87141168]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_10_8 : Checked 4 [[6], [10], [8]] [[5], [3], [7]] [0, 1, 2, 4, 9, 11, 12, 13] := ⟨cp6_10_8, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_10_9 := Cert.fork [.tip 104162208,.fork [.tip 112179728,.tip 233120784,.tip 104162466,.fork [.tip 241924112,.tip 241924112,.tip 250681872,.tip 250831632],.tip 100104464,.tip 103131920],.fork [.tip 115689744,.tip 103770640,.fork [.tip 90244112,.tip 112159248,.tip 95098128,.tip 99435280],.fork [.tip 229312528,.tip 99439120,.tip 90354192,.tip 99435280],.tip 78608656,.tip 78998032],.fork [.tip 104162320,.tip 104162448,.fork [.tip 99813648,.tip 212145168,.tip 81966096,.tip 70224144],.tip 104152384,.tip 79002432,.tip 103131920],.fork [.tip 104162320,.tip 104162448,.fork [.tip 99818000,.tip 220369424,.tip 177639952,.tip 70228496],.tip 111655488,.tip 79002432,.tip 103131920],.fork [.tip 111765776,.tip 103381776,.tip 104160560,.tip 111917360,.tip 78608656,.tip 111495968],.fork [.tip 103394064,.tip 233120784,.tip 103382288,.tip 103382288,.tip 100104464,.tip 87391504],.tip 87141168]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_10_9 : Checked 4 [[6], [10], [9]] [[4], [3], [7]] [0, 1, 2, 5, 8, 11, 12, 13] := ⟨cp6_10_9, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_10_11 := Cert.fork [.tip 103660064,.tip 87384624,.fork [.tip 212554512,.tip 103633680,.tip 103633680,.tip 103633680,.tip 95105808,.tip 78993936],.fork [.tip 103659792,.tip 116890400,.tip 103658528,.fork [.tip 103719696,.tip 48649232,.tip 215372816,.tip 103777552],.tip 83335968,.tip 103623952],.fork [.tip 103659792,.tip 116890400,.fork [.tip 98784528,.tip 220238352,.tip 233484816,.tip 99648784],.fork [.tip 233219104,.tip 224810000,.tip 224810000,.tip 99829008],.tip 83335968,.tip 103623952],.fork [.tip 103655696,.tip 116885792,.tip 103654432,.tip 103658528,.tip 111655968,.tip 103623952],.tip 103636256,.tip 103660848]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_10_11 : Checked 4 [[6], [10], [11]] [[2], [3], [7]] [0, 1, 4, 5, 8, 9, 12, 13] := ⟨cp6_10_11, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_10_12 := Cert.fork [.tip 95529504,.fork [.tip 244529680,.tip 242172960,.tip 250833184,.tip 116890400,.tip 108345872,.tip 95656736],.fork [.tip 104311312,.tip 246096912,.tip 111776432,.tip 111776432,.tip 108353808,.tip 108345648],.fork [.tip 40842016,.tip 104305440,.tip 95533856,.tip 111637280,.tip 104305440,.tip 95646496],.fork [.tip 101800224,.tip 95534112,.tip 103176880,.tip 95529248,.tip 95534112,.tip 94735680],.fork [.tip 85162272,.tip 249898000,.tip 95529504,.tip 95529504,.tip 104160288,.tip 83304752],.fork [.tip 104298768,.tip 250837536,.tip 250833184,.tip 116890400,.tip 250837536,.tip 91724576],.tip 87145744]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_10_12 : Checked 4 [[6], [10], [12]] [[1], [3], [7]] [0, 2, 4, 5, 8, 9, 11, 13] := ⟨cp6_10_12, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_10_13 := Cert.fork [.tip 95534368,.tip 95648801,.tip 95648801,.tip 95648801,.tip 95529504,.tip 95529504,.tip 95505696,.tip 103398672]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_10_13 : Checked 4 [[6], [10], [13]] [[0], [3], [7]] [1, 2, 4, 5, 8, 9, 11, 12] := ⟨cp6_10_13, by decide +kernel⟩
theorem p6_10 : Pass 5 [[6], [10]] [[3], [7]] [0, 1, 2, 4, 5, 8, 9, 11, 12, 13] := by
  apply branch
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact passed p6_10_0
  · exact passed p6_10_1
  · exact passed p6_10_2
  · exact passed p6_10_4
  · exact passed p6_10_5
  · exact passed p6_10_8
  · exact passed p6_10_9
  · exact passed p6_10_11
  · exact passed p6_10_12
  · exact passed p6_10_13
set_option maxRecDepth 4096 in
def cp6_11_0 := Cert.fork [.tip 116886032,.tip 104311312,.fork [.tip 104299536,.tip 95767584,.tip 95767584,.tip 104302864,.tip 95767584,.tip 111639568],.fork [.tip 116374544,.tip 250698000,.tip 104315920,.tip 104315920,.tip 116886032,.tip 82820112],.fork [.tip 116374544,.tip 116889872,.tip 104315920,.tip 104315920,.tip 104315920,.tip 82820112],.tip 104153776,.tip 104153776,.tip 103398416]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_11_0 : Checked 4 [[6], [11], [0]] [[13], [2], [7]] [1, 3, 4, 5, 8, 9, 10, 12] := ⟨cp6_11_0, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_11_1 := Cert.fork [.tip 116886288,.tip 95771936,.tip 108489488,.tip 108489488,.tip 108489488,.tip 91712272,.tip 99830817,.tip 87526160]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_11_1 : Checked 4 [[6], [11], [1]] [[12], [2], [7]] [0, 3, 4, 5, 8, 9, 10, 13] := ⟨cp6_11_1, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_11_3 := Cert.fork [.tip 104096416,.fork [.tip 225387280,.tip 104167952,.tip 104167952,.tip 104167952,.tip 104167952,.tip 99383568],.fork [.tip 115692304,.tip 112019728,.fork [.tip 208352272,.tip 84849680,.tip 94925840,.tip 90911760],.tip 104157968,.tip 95105808,.tip 103134384],.fork [.tip 104278544,.tip 111655712,.fork [.tip 229311248,.tip 112018192,.tip 95093520,.tip 82875424],.fork [.tip 90350352,.tip 90469392,.tip 215249936,.tip 237446176],.tip 104147728,.tip 95117872],.fork [.tip 104280848,.tip 83188512,.fork [.tip 223761168,.tip 99119888,.tip 177099536,.tip 116282128],.fork [.tip 232936208,.tip 223499024,.tip 99259152,.tip 233460496],.tip 111506192,.tip 78994496],.fork [.tip 104106640,.tip 111765776,.fork [.tip 82228240,.tip 93500432,.tip 70169616,.tip 82088976],.fork [.tip 232854032,.tip 86946320,.tip 70070800,.tip 82596368],.tip 78215440,.tip 78994752],.fork [.tip 99564048,.tip 116750864,.tip 116750864,.tip 246233616,.tip 116750864,.tip 99571984],.tip 87138864]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_11_3 : Checked 4 [[6], [11], [3]] [[10], [2], [7]] [0, 1, 4, 5, 8, 9, 12, 13] := ⟨cp6_11_3, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_11_4 := Cert.fork [.tip 87391281,.fork [.tip 250706448,.tip 116750608,.tip 104311568,.tip 104311568,.tip 104311568,.tip 87129376],.fork [.tip 241658384,.tip 111500592,.fork [.tip 229291024,.tip 17986576,.tip 22443024,.tip 229159952],.fork [.tip 229143824,.tip 90461200,.tip 202028048,.tip 84878608],.tip 111499536,.tip 78998080],.fork [.tip 111507744,.tip 104162320,.fork [.tip 72643600,.tip 94651152,.tip 74544400,.tip 17609744],.fork [.tip 72639504,.tip 17728528,.tip 237941776,.tip 17605648],.tip 104147728,.tip 112015904],.fork [.tip 78591008,.tip 111764496,.fork [.tip 208319504,.tip 237599248,.tip 86791440,.tip 233329680],.fork [.tip 224830224,.tip 237597712,.tip 218805264,.tip 224674576],.tip 111495952,.tip 78990144],.fork [.tip 111909136,.tip 103382320,.fork [.tip 48673808,.tip 17986576,.tip 22443024,.tip 241480720],.fork [.tip 44213008,.tip 218792720,.tip 22446864,.tip 237282064],.tip 104151312,.tip 103136560],.fork [.tip 103398416,.tip 87537936,.tip 103398672,.tip 103398672,.tip 103398672,.tip 103529488],.fork [.tip 103398416,.tip 250829584,.tip 250829072,.tip 116890128,.tip 250829584,.tip 83335696]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_11_4 : Checked 4 [[6], [11], [4]] [[9], [2], [7]] [0, 1, 3, 5, 8, 10, 12, 13] := ⟨cp6_11_4, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_11_5 := Cert.fork [.fork [.tip 116886288,.tip 250837264,.tip 104315920,.tip 104315920,.tip 116890384,.tip 111643408],.fork [.tip 116890128,.tip 104311568,.tip 116750864,.tip 246372624,.tip 116750864,.tip 103382304],.fork [.tip 116615696,.tip 112024080,.tip 111655216,.fork [.tip 229286416,.tip 229327632,.tip 90899216,.tip 94913808],.tip 78469648,.tip 79002688],.fork [.tip 111508528,.tip 104162320,.fork [.tip 68067856,.tip 116466448,.tip 104143888,.tip 76301584],.fork [.tip 30688272,.tip 67932944,.tip 74658576,.tip 227296272],.tip 104147728,.tip 103131968],.fork [.tip 110185360,.tip 104154128,.fork [.tip 77767184,.tip 111905040,.tip 104143888,.tip 237258000],.fork [.tip 203596304,.tip 111909136,.tip 111384848,.tip 111903248],.tip 104147472,.tip 104152112],.fork [.tip 111909648,.tip 104155920,.fork [.tip 97796880,.tip 242168848,.tip 208044816,.tip 227058448],.fork [.tip 97796880,.tip 91448080,.tip 91453456,.tip 227058448],.tip 104147728,.tip 103521040],.fork [.tip 103398416,.tip 116750864,.tip 87534352,.tip 116750608,.tip 116750864,.tip 91720464],.fork [.tip 87526160,.tip 241924368,.tip 116890128,.tip 87538704,.tip 250829584,.tip 250706448]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_11_5 : Checked 4 [[6], [11], [5]] [[8], [2], [7]] [0, 1, 3, 4, 9, 10, 12, 13] := ⟨cp6_11_5, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_11_8 := Cert.fork [.tip 104162208,.fork [.tip 100112912,.tip 87370800,.tip 104315408,.tip 245848336,.tip 104315408,.tip 87390512],.fork [.tip 99826448,.tip 104299024,.tip 111655216,.fork [.tip 44528912,.tip 49234704,.tip 224425232,.tip 237462800],.tip 111639056,.tip 78994496],.fork [.tip 104168464,.tip 80040880,.fork [.tip 77624592,.tip 236415248,.tip 241988880,.tip 237576976],.fork [.tip 203453712,.tip 236419344,.tip 233075984,.tip 90989840],.tip 111764672,.tip 111505824],.fork [.tip 104168464,.tip 104154128,.fork [.tip 203756816,.tip 236415248,.tip 74675472,.tip 95127824],.fork [.tip 203596816,.tip 233112592,.tip 242169104,.tip 242000912],.tip 104147472,.tip 111508528],.fork [.tip 87005456,.tip 104160016,.tip 104160016,.tip 104160016,.tip 104151824,.tip 87005968],.fork [.tip 87391248,.tip 87538192,.tip 103398672,.tip 116734224,.tip 87538192,.tip 87014416],.tip 103394064]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_11_8 : Checked 4 [[6], [11], [8]] [[5], [2], [7]] [0, 1, 3, 4, 9, 10, 12, 13] := ⟨cp6_11_8, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_11_9 := Cert.fork [.fork [.tip 116890128,.tip 116890384,.tip 250819344,.tip 250688272,.tip 116890384,.tip 111647248],.fork [.tip 116890128,.tip 104315152,.tip 112292912,.tip 87395120,.tip 87395120,.tip 111508768],.fork [.tip 241658384,.tip 108354080,.fork [.tip 229278224,.tip 86283280,.tip 206995984,.tip 35029520],.fork [.tip 84820496,.tip 82661904,.tip 206979600,.tip 26624528],.tip 111499536,.tip 104147744],.fork [.tip 112142624,.tip 104163984,.fork [.tip 77624336,.tip 116466192,.tip 240411152,.tip 76330000],.fork [.tip 207946512,.tip 116556304,.tip 177111568,.tip 90465552],.tip 104163904,.tip 111508000],.fork [.tip 98907168,.tip 104154128,.fork [.tip 233002000,.tip 90854160,.tip 89543440,.tip 233476624],.fork [.tip 224683024,.tip 72389392,.tip 223777552,.tip 224683024],.tip 104147472,.tip 104147744],.fork [.tip 91437840,.tip 103523360,.fork [.tip 48661008,.tip 219316752,.tip 224572432,.tip 35029520],.fork [.tip 77619728,.tip 233333264,.tip 224568080,.tip 227828240],.tip 104151312,.tip 103521040],.fork [.tip 103398416,.tip 87537936,.tip 103398672,.tip 103398672,.tip 103398672,.tip 103529488],.tip 87129137]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_11_9 : Checked 4 [[6], [11], [9]] [[4], [2], [7]] [0, 1, 3, 5, 8, 10, 12, 13] := ⟨cp6_11_9, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_11_10 := Cert.fork [.tip 103654304,.fork [.tip 224881168,.tip 116869648,.tip 116869648,.tip 116869648,.tip 116869648,.tip 242047248],.fork [.tip 116601616,.tip 111751952,.tip 104157968,.fork [.tip 208213264,.tip 78148880,.tip 237532432,.tip 237328912],.tip 111499536,.tip 108090128],.fork [.tip 116603664,.tip 105194144,.fork [.tip 104118288,.tip 68047888,.tip 242156304,.tip 241988112],.fork [.tip 110564624,.tip 241988624,.tip 206861328,.tip 116613904],.tip 78495041,.tip 111911984],.fork [.tip 241660688,.tip 104153744,.fork [.tip 208319248,.tip 220230416,.tip 223638288,.tip 116618000],.fork [.tip 48386832,.tip 215110416,.tip 224826128,.tip 242176784],.tip 78495041,.tip 108229392],.fork [.tip 116603664,.tip 104155408,.fork [.tip 215381008,.tip 39220240,.tip 242136080,.tip 210924560],.fork [.tip 203576336,.tip 215372816,.tip 104307472,.tip 233198608],.tip 111499536,.tip 111508784],.fork [.tip 241662480,.tip 103397904,.tip 103397904,.tip 87374352,.tip 103397904,.tip 242178320],.tip 103660848]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_11_10 : Checked 4 [[6], [11], [10]] [[3], [2], [7]] [0, 1, 4, 5, 8, 9, 12, 13] := ⟨cp6_11_10, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_11_12 := Cert.fork [.tip 103660560,.fork [.tip 242166288,.tip 95922704,.tip 116742672,.tip 245717520,.tip 116730384,.tip 100113168],.tip 103685026,.fork [.tip 116890384,.tip 95927056,.tip 95927056,.tip 116734736,.tip 95927056,.tip 100113168],.tip 103787024,.tip 103636240,.tip 103636256,.tip 95927312]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_11_12 : Checked 4 [[6], [11], [12]] [[1], [2], [7]] [0, 3, 4, 5, 8, 9, 10, 13] := ⟨cp6_11_12, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_11_13 := Cert.fork [.tip 104303120,.tip 95534352,.tip 95534352,.tip 95534352,.tip 95534352,.tip 95529504,.tip 95529504,.tip 87538704]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_11_13 : Checked 4 [[6], [11], [13]] [[0], [2], [7]] [1, 3, 4, 5, 8, 9, 10, 12] := ⟨cp6_11_13, by decide +kernel⟩
theorem p6_11 : Pass 5 [[6], [11]] [[2], [7]] [0, 1, 3, 4, 5, 8, 9, 10, 12, 13] := by
  apply branch
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact passed p6_11_0
  · exact passed p6_11_1
  · exact passed p6_11_3
  · exact passed p6_11_4
  · exact passed p6_11_5
  · exact passed p6_11_8
  · exact passed p6_11_9
  · exact passed p6_11_10
  · exact passed p6_11_12
  · exact passed p6_11_13
set_option maxRecDepth 4096 in
def cp6_12 := Cert.fork [.fork [.tip 109808400,.tip 109668880,.tip 104090384,.tip 104090384,.tip 104090384,.tip 104090384,.tip 111692560,.tip 87317520],.fork [.tip 104098576,.tip 95001888,.tip 95764928,.tip 95764928,.fork [.tip 91712272,.tip 250442512,.tip 91712272,.tip 91712272,.tip 91058960,.tip 78359312],.tip 237980705,.tip 103525136,.tip 95822784],.fork [.tip 110078480,.fork [.tip 227494416,.tip 250168336,.tip 250169616,.tip 116869648,.tip 116869648,.tip 227494416],.tip 105518001,.fork [.tip 101948688,.tip 104307984,.tip 104307984,.tip 104307984,.tip 111648016,.tip 103259408],.fork [.tip 101948688,.tip 111910160,.tip 104307984,.tip 104307984,.tip 78355728,.tip 103259408],.fork [.tip 85170448,.tip 111909136,.tip 104160272,.tip 104160272,.tip 111646992,.tip 103111696],.tip 108088113,.tip 103398672],.fork [.tip 91335473,.tip 105779873,.fork [.tip 249911824,.tip 242690320,.tip 104307984,.tip 104307984,.tip 83081488,.tip 242571792],.fork [.tip 41138448,.tip 242567440,.tip 104307984,.tip 104152080,.tip 83077648,.tip 83081488],.fork [.tip 41138448,.tip 242522640,.tip 104307984,.tip 104152080,.tip 91470352,.tip 103259408],.fork [.tip 41138448,.tip 242690320,.tip 111910160,.tip 111910160,.tip 91470096,.tip 91470096],.tip 108091953,.tip 91442481],.fork [.tip 105751457,.fork [.tip 41134864,.tip 104315408,.tip 111766576,.tip 111766576,.tip 104151568,.tip 83077904],.fork [.tip 242709008,.tip 116636176,.tip 116632336,.tip 242577936,.tip 83079696,.tip 242709008],.fork [.tip 101948688,.tip 116631824,.tip 116632336,.tip 111643408,.tip 111648016,.tip 83081488],.fork [.tip 103324688,.tip 111905040,.tip 111905552,.tip 86477584,.tip 104152080,.tip 78354704],.fork [.tip 242709008,.tip 91468304,.tip 242577936,.tip 91466512,.tip 111910160,.tip 242709008],.tip 108091953,.tip 91442481],.fork [.tip 104162208,.fork [.tip 101948688,.tip 104315408,.tip 111815104,.fork [.tip 244259088,.tip 244275472,.tip 32154896,.tip 244262160],.tip 104151568,.tip 103259408],.fork [.tip 242572048,.tip 242711056,.tip 116636432,.tip 116636432,.tip 83082000,.tip 83077648],.fork [.tip 41138448,.tip 242518288,.tip 104307984,.tip 104152080,.tip 111648016,.tip 83081488],.fork [.tip 85170448,.tip 91261200,.tip 104160272,.tip 111754256,.tip 104152080,.tip 78354704],.fork [.tip 85171472,.tip 91470608,.tip 91470608,.tip 91470608,.tip 91470608,.tip 91470608],.tip 108088113,.tip 103394096],.fork [.tip 104162064,.fork [.tip 41138448,.tip 112179472,.tip 104168720,.tip 104168720,.tip 104163600,.tip 99858704],.fork [.tip 250051088,.tip 242690320,.tip 112172304,.tip 112172304,.tip 83081488,.tip 250558992],.fork [.tip 41138448,.tip 242567440,.tip 112172304,.tip 112016400,.tip 83077648,.tip 99858704],.fork [.tip 41138448,.tip 242522640,.tip 112172304,.tip 112016400,.tip 91470352,.tip 78617872],.fork [.tip 242694928,.tip 242690320,.tip 95132944,.tip 95132944,.tip 91470096,.tip 91470608],.tip 237599537,.tip 103394064],.fork [.tip 95714576,.tip 103787024,.fork [.tip 41138448,.tip 242690320,.tip 95919376,.tip 95919376,.tip 116635920,.tip 78617872],.fork [.tip 41138960,.tip 95919376,.tip 95919376,.tip 95919376,.tip 95919376,.tip 99859216],.fork [.tip 41138960,.tip 111910160,.tip 95919376,.tip 95919376,.tip 111910160,.tip 99859216],.tip 238254625,.tip 103636240,.tip 86883600],.fork [.tip 95714320,.fork [.tip 41134608,.tip 95921168,.tip 95926800,.tip 95926800,.tip 103660816,.tip 99854864],.fork [.tip 242690320,.tip 95926544,.tip 95927056,.tip 95927056,.tip 116635936,.tip 78617872],.fork [.tip 93560080,.tip 103660816,.tip 95927056,.tip 95927056,.tip 95919392,.tip 78617872],.tip 103636256,.tip 103636256,.tip 103636240,.tip 86883344],.tip 107973921]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_12 : Checked 5 [[6], [12]] [[1], [7]] [0, 2, 3, 4, 5, 8, 9, 10, 11, 13] := ⟨cp6_12, by decide +kernel⟩
set_option maxRecDepth 4096 in
def cp6_13 := Cert.fork [.tip 104090384,.fork [.tip 116419088,.tip 95767584,.tip 104307984,.fork [.tip 110337296,.tip 116635920,.tip 116631824,.tip 112172336,.tip 111648016,.tip 79142160],.tip 238008865,.tip 111910160,.tip 104160272,.tip 103398416],.fork [.tip 237611809,.tip 112020528,.tip 239734177,.fork [.tip 110340624,.tip 104307984,.tip 104315664,.tip 104151824,.tip 83081488,.tip 79145488],.tip 239734177,.tip 104160528,.tip 103398416,.tip 103395760],.fork [.tip 104103184,.tip 104307984,.tip 108163745,.tip 105493425,.fork [.tip 111712528,.tip 111905552,.tip 238271025,.tip 104212912,.tip 78351120,.tip 103131664],.tip 104160528,.tip 87530768,.tip 103398672],.fork [.tip 166834849,.tip 111766576,.tip 108163745,.tip 108114593,.tip 104160528,.tip 238247217,.tip 103398416,.tip 237718833],.fork [.tip 105876897,.tip 104168464,.fork [.tip 93567248,.tip 99853328,.tip 104168720,.tip 104163600,.tip 83081488,.tip 79002896],.fork [.tip 111975696,.tip 99853328,.tip 112175632,.tip 94874128,.tip 111648016,.tip 79002896],.tip 104160528,.tip 107723569,.tip 87391248,.tip 90815281],.fork [.tip 111967504,.tip 112172304,.tip 104168720,.tip 104168720,.tip 107854369,.tip 112024848,.tip 87530768,.tip 87391504],.fork [.tip 103654160,.tip 103660560,.tip 103660816,.tip 238250785,.tip 103655952,.tip 95771920,.tip 103660560,.tip 103378192],.fork [.tip 95912720,.tip 103660560,.tip 95919376,.tip 103660560,.tip 103660560,.tip 111910160,.tip 95771664,.tip 86883344],.tip 103660832]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def p6_13 : Checked 5 [[6], [13]] [[0], [7]] [1, 2, 3, 4, 5, 8, 9, 10, 11, 12] := ⟨cp6_13, by decide +kernel⟩
theorem p6 : Pass 6 [[6]] [[7]] [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13] := by
  apply branch
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact passed p6_0
  · exact passed p6_1
  · exact p6_2
  · exact p6_3
  · exact p6_4
  · exact p6_5
  · exact p6_8
  · exact p6_9
  · exact p6_10
  · exact p6_11
  · exact passed p6_12
  · exact passed p6_13
theorem allCases (a : Nat) (ha : a < 7) :
    Pass 6 [[a]] [[13-a]] (((List.range 14).erase a).erase (13-a)) := by
  interval_cases a
  · exact p0
  · exact p1
  · exact p2
  · exact p3
  · exact p4
  · exact p5
  · exact p6
end Four

theorem OMA.solution : OMA.R_oeis_a320574_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro n hn hmin hmax
  obtain ⟨m,hm⟩ := hn
  have he : n = 14 := by omega
  rw [he]
  exact Four.finish Four.allCases
