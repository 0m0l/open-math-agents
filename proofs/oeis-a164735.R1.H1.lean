import OMAReductions.R_oeis_a164735_R1

/-!
Balanced histograms of exact decimal Kaprekar period three.
Chai Wah Wu conjectured the enumeration. Manuel Kauers and Christoph Koutschan
constructed and counted the family. Mapika gave an all-width computational
exhaustion and the merged reduction. The sequence was registered by @prathameshnium.
Our contribution is the kernel proof of the balanced counting step, using
nested pairs, digit carries, central ranks and a checked affine partition.
The formalization is credited to @bdolan02. Its run-length and polyhedral
methods draw on work by Math Agents 1 and 2.

* https://oeis.org/A164735
* https://cs.uwaterloo.ca/journals/JIS/VOL26/Koutschan/kout4.pdf
* https://github.com/Mapika/open-math-agents/blob/3049a00a3e97e624ca6aa9ac95b74235c801ca3a/research/kaprekar-fixed-period/exact.md
* https://github.com/lefttosolve2/open-math-agents/pull/54523
* https://github.com/lefttosolve2/open-math-agents/pull/67330
-/

section
section

/-! Kauers–Koutschan's balanced period-three family, following Mapika's
classification. The bridge from digit words adapts Math Agent 2's private
proof for the unbalanced family to an arbitrary middle block. -/
open OMA.S_oeis_a164735 KaprekarHistogram
open private KaprekarHistogram.Hi KaprekarHistogram.Hist KaprekarHistogram.HistPoint
  KaprekarHistogram.Legal KaprekarHistogram.Lo KaprekarHistogram.ascWord
  KaprekarHistogram.bag KaprekarHistogram.gap KaprekarHistogram.hist
  KaprekarHistogram.inDomain KaprekarHistogram.negDigits KaprekarHistogram.out
  KaprekarHistogram.outWord KaprekarHistogram.posDigits KaprekarHistogram.preceding
  KaprekarHistogram.step KaprekarCycles.matching from OMAReductions.R_oeis_a164735_R1
namespace BalancedFamily

abbrev Histogram := Fin 10 → ℕ
set_option maxHeartbeats 1600000 in
private theorem reconstruct {w : List ℕ} (h : Histogram)
    (hb : ∀ d ∈ w, d < 10) (hh : ∀ i : Fin 10, w.count i.val = h i) :
    KaprekarHistogram.bag h = (w : Multiset ℕ) := by
  apply Multiset.ext.mpr
  intro d
  simp only [KaprekarHistogram.bag, Multiset.count_sum',Multiset.count_replicate,Multiset.coe_count]
  by_cases hd : d < 10
  · let j : Fin 10 := ⟨d,hd⟩
    change (∑ i : Fin 10, if i.val = j.val then h i else 0) = w.count j.val
    simp only [Fin.val_inj,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
    exact (hh j).symm
  · have ne (i : Fin 10) : i.val ≠ d := fun e => hd (e ▸ i.isLt)
    have hn : d ∉ w := fun e => hd (hb d e)
    simp [ne,List.count_eq_zero_of_not_mem hn]

set_option maxHeartbeats 1600000 in
theorem transition {h g : Histogram} (ps : List (ℕ × ℕ)) (z n : ℕ)
    (legal : KaprekarHistogram.Legal ps) (hn : ps ≠ []) (sorted : (KaprekarHistogram.ascWord ps z 5).Pairwise (· ≤ ·))
    (input : ∀ i : Fin 10, (KaprekarHistogram.ascWord ps z 5).count i.val = h i)
    (leading : ∀ he : KaprekarHistogram.outWord ps z ≠ [], (KaprekarHistogram.outWord ps z).getLast he ≠ 0)
    (output : ∀ i : Fin 10, (KaprekarHistogram.outWord ps z).count i.val = g i)
    (len : (KaprekarHistogram.ascWord ps z 5).length = n) (pos : 0 < n) :
    KaprekarHistogram.step h = g ∧ numDigits (KaprekarHistogram.out h) = n := by
  have hb (d) (hd : d ∈ KaprekarHistogram.ascWord ps z 5) : d < 10 := by
    simp only [KaprekarHistogram.ascWord,KaprekarHistogram.Lo,KaprekarHistogram.Hi,List.mem_append,
      List.mem_map,List.mem_reverse,List.mem_replicate] at hd
    rcases hd with ⟨p,hp,rfl⟩ | ⟨_,rfl⟩ | ⟨p,hp,rfl⟩
    · exact (legal p hp).1.trans (legal p hp).2
    · decide
    · exact (legal p hp).2
  have hs : (KaprekarHistogram.bag h).sort (· ≤ ·) = KaprekarHistogram.ascWord ps z 5 := by
    rw [reconstruct h hb input, Multiset.coe_sort, List.mergeSort_eq_self _ sorted]
  have hv : KaprekarHistogram.out h = Nat.ofDigits 10 (KaprekarHistogram.outWord ps z) := by
    simpa only [KaprekarHistogram.out,hs] using (value_column_word ps z 5 legal hn (by decide)).symm
  have ⟨hl,hd⟩ := outWord_digits ps z 5 legal hn (by decide)
  have digits : Nat.digits 10 (KaprekarHistogram.out h) = KaprekarHistogram.outWord ps z := by
    rw [hv]
    exact Nat.digits_ofDigits _ (by decide) _ hd leading
  have nz : KaprekarHistogram.out h ≠ 0 := by
    intro eq
    rw [eq,Nat.digits_zero] at digits
    have e := congrArg List.length digits
    simp [hl,len] at e
    omega
  refine ⟨funext fun i => ?_,by simp [numDigits,nz,digits,hl,len]⟩
  change (Nat.digits 10 (KaprekarHistogram.out h)).count i.val = g i
  simpa only [digits] using output i

set_option maxHeartbeats 1600000 in
def row (a b c d e z : ℕ) : Histogram :=
  ![1+a,1+z+b,1+z+c,z+d,1+z+e,1+z+e,z+d,1+z+c,1+z+b,1+a+z]

set_option maxHeartbeats 1600000 in
def width (a b c d e z : ℕ) := 8 + 9*z + 2*(a+b+c+d+e)

set_option maxHeartbeats 1600000 in
def pairs (a b c d e z : ℕ) : List (ℕ × ℕ) :=
  [(0,9)] ++ List.replicate (a) (0,9) ++ List.replicate (z) (1,9) ++ List.replicate (1+b) (1,8) ++ List.replicate (z) (2,8) ++ List.replicate (1+c) (2,7) ++ List.replicate (z) (3,7) ++ List.replicate (d) (3,6) ++ List.replicate (z) (4,6) ++ List.replicate (e) (4,5) ++ [(4,5)]

set_option maxHeartbeats 1600000 in
private theorem asc_word (a b c d e z : ℕ) : KaprekarHistogram.ascWord (pairs a b c d e z) z 5 =
    [0] ++ List.replicate (a) 0 ++ List.replicate (z) 1 ++ List.replicate (1+b) 1 ++ List.replicate (z) 2 ++ List.replicate (1+c) 2 ++ List.replicate (z) 3 ++ List.replicate (d) 3 ++ List.replicate (z) 4 ++ List.replicate (e) 4 ++ [4] ++ List.replicate (z) 5 ++ [5] ++ List.replicate (e) 5 ++ List.replicate (z) 6 ++ List.replicate (d) 6 ++ List.replicate (z) 7 ++ List.replicate (1+c) 7 ++ List.replicate (z) 8 ++ List.replicate (1+b) 8 ++ List.replicate (z) 9 ++ List.replicate (a) 9 ++ [9] := by
  simp [KaprekarHistogram.ascWord, pairs, KaprekarHistogram.Lo, KaprekarHistogram.Hi, KaprekarHistogram.negDigits, KaprekarHistogram.posDigits, KaprekarHistogram.gap, List.reverse_append,
    List.reverse_cons, List.map_append, List.map_replicate, List.append_assoc, -List.replicate_append_replicate]

set_option maxHeartbeats 1600000 in
private theorem out_word (a b c d e z : ℕ) : KaprekarHistogram.outWord (pairs a b c d e z) z =
    [1] ++ List.replicate (a) 0 ++ List.replicate (z) 1 ++ List.replicate (1+b) 2 ++ List.replicate (z) 3 ++ List.replicate (1+c) 4 ++ List.replicate (z) 5 ++ List.replicate (d) 6 ++ List.replicate (z) 7 ++ List.replicate (e) 8 ++ [8] ++ List.replicate (z) 9 ++ [0] ++ List.replicate (e) 1 ++ List.replicate (z) 2 ++ List.replicate (d) 3 ++ List.replicate (z) 4 ++ List.replicate (1+c) 5 ++ List.replicate (z) 6 ++ List.replicate (1+b) 7 ++ List.replicate (z) 8 ++ List.replicate (a) 9 ++ [9] := by
  simp [KaprekarHistogram.outWord, pairs, KaprekarHistogram.Lo, KaprekarHistogram.Hi, KaprekarHistogram.negDigits, KaprekarHistogram.posDigits, KaprekarHistogram.gap, List.reverse_append,
    List.reverse_cons, List.map_append, List.map_replicate, List.append_assoc, -List.replicate_append_replicate]


set_option maxHeartbeats 1600000 in
theorem rotate (a b c d e z : ℕ) :
    KaprekarHistogram.step (row a b c d e z) = row a e b d c z ∧
    numDigits (KaprekarHistogram.out (row a b c d e z)) = width a b c d e z := by
  apply transition (pairs a b c d e z) z
  · intro p hp
    simp only [pairs,List.mem_append,List.mem_singleton,List.mem_replicate] at hp
    rcases hp with ((((((((((rfl | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) |
      ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) | rfl) <;> decide
  · simp [pairs]
  · rw [asc_word]
    simp +contextual [List.pairwise_append, List.pairwise_replicate, List.mem_append,
      List.mem_replicate, List.mem_cons, or_imp, and_imp, forall_and]
  · intro j
    rw [asc_word]
    fin_cases j <;> simp [row,List.count_append,List.count_replicate] <;> omega
  · rw [out_word]
    simp
  · intro j
    rw [out_word]
    fin_cases j <;> simp [row,List.count_append,List.count_replicate] <;> omega
  · rw [asc_word]
    simp [width] <;> omega
  · unfold width; omega

set_option maxHeartbeats 1600000 in
theorem fixed_iff (a b c d e z : ℕ) :
    KaprekarHistogram.step (row a b c d e z) = row a b c d e z ↔ b=c ∧ c=e := by
  rw [(rotate ..).1]
  constructor
  · intro eq
    have eq1 := congrFun eq 1
    have eq2 := congrFun eq 2
    simp [row] at eq1 eq2
    omega
  · rintro ⟨rfl,rfl⟩
    rfl

set_option maxHeartbeats 1600000 in
theorem live_iff (a b c d e z : ℕ) :
    KaprekarHistogram.HistPoint (width a b c d e z) (row a b c d e z) ↔ ¬(b=c ∧ c=e) := by
  constructor
  · intro live eq
    exact live.2.1 ((fixed_iff ..).mpr eq)
  · intro hn
    have h := rotate a b c d e z
    have g := rotate a e b d c z
    have k := rotate a c e d b z
    change KaprekarHistogram.step (KaprekarHistogram.step (KaprekarHistogram.step _)) = _ ∧ KaprekarHistogram.step _ ≠ _ ∧
      numDigits (KaprekarHistogram.out (KaprekarHistogram.step (KaprekarHistogram.step _))) = _ ∧ numDigits (KaprekarHistogram.out _) = _ ∧ numDigits (KaprekarHistogram.out (KaprekarHistogram.step _)) = _
    refine ⟨by rw [h.1,g.1,k.1],fun eq => hn ((fixed_iff ..).mp eq),?_,h.2,?_⟩
    · rw [h.1,g.1,k.2]; unfold width; omega
    · rw [h.1,g.2]; unfold width; omega

end BalancedFamily

end

section

/-! Balanced full-width period-three histograms in Mapika's reduction for A164735.
The input and word formula are those of the merged reduction. -/
open KaprekarHistogram OMA.S_oeis_a164735
open private KaprekarHistogram.correction KaprekarHistogram.gap KaprekarHistogram.gap_extrema
  KaprekarHistogram.ascWord KaprekarHistogram.outWord KaprekarHistogram.base
  KaprekarHistogram.base_symmetric KaprekarHistogram.HistPoint KaprekarHistogram.hist
  KaprekarHistogram.preceding KaprekarHistogram.point_backward KaprekarCycles.matching
  from OMAReductions.R_oeis_a164735_R1

namespace BalancedGate


set_option maxHeartbeats 1600000 in
private theorem endpoint_table : ∀ H L : Fin 10, 1 ≤ L.val → L.val ≤ H.val →
    (∀ i : Fin 4, KaprekarHistogram.correction H L (9-(i.val+1)) = KaprekarHistogram.correction H L (i.val+1)) →
    (H = L ∨ H.val + L.val = 10) ∧ KaprekarHistogram.correction H L 9 = KaprekarHistogram.correction H L 0 := by
  decide +kernel

/- Every balanced full-width image has nonnegative outer surplus. -/
set_option maxHeartbeats 1600000 in
theorem image_gate (x : ℕ) (nz : kaprekar x ≠ 0)
    (width : (Nat.digits 10 (kaprekar x)).length = (Nat.digits 10 x).length)
    (balanced : KaprekarCycles.matching (KaprekarHistogram.hist (kaprekar x))) :
    ∃ ps z c, ps ≠ [] ∧ (Nat.digits 10 x).insertionSort (· ≤ ·) = KaprekarHistogram.ascWord ps z c ∧
      Nat.digits 10 (kaprekar x) = KaprekarHistogram.outWord ps z ∧
      (∃ (hn : ps ≠ []), KaprekarHistogram.gap (ps.head hn) = KaprekarHistogram.gap (ps.getLast hn) ∨
        KaprekarHistogram.gap (ps.head hn) + KaprekarHistogram.gap (ps.getLast hn) = 10) ∧
      (Nat.digits 10 (kaprekar x)).count 9 = (Nat.digits 10 (kaprekar x)).count 0 + z := by
  obtain ⟨ps,z,c,hl,hn,_,hin,hout⟩ := digit_word_of_width x nz width
  have hs := List.pairwise_insertionSort (· ≤ ·) (Nat.digits 10 x)
  rw [hin] at hs
  obtain ⟨hL,hle,hH⟩ := KaprekarHistogram.gap_extrema ps z c hl hn hs
  let H : Fin 10 := ⟨KaprekarHistogram.gap (ps.head hn),by omega⟩
  let L : Fin 10 := ⟨KaprekarHistogram.gap (ps.getLast hn),by omega⟩
  obtain ⟨b1,b2,b3,b4⟩ := balanced
  have bal (i : Fin 4) : (KaprekarHistogram.outWord ps z).count (9-(i.val+1)) = (KaprekarHistogram.outWord ps z).count (i.val+1) := by
    rw [← hout]
    fin_cases i
    · exact b1.symm
    · exact b2.symm
    · exact b3.symm
    · exact b4.symm
  obtain ⟨cases,outer⟩ := endpoint_table H L hL hle (fun i => by
    have h := interior_differences ps z hn hl (i.val+1) (by omega) (by omega)
    rw [bal i] at h
    change KaprekarHistogram.correction (KaprekarHistogram.gap (ps.head hn)) (KaprekarHistogram.gap (ps.getLast hn)) _ =
      KaprekarHistogram.correction (KaprekarHistogram.gap (ps.head hn)) (KaprekarHistogram.gap (ps.getLast hn)) _
    omega)
  refine ⟨ps,z,c,hn,hin,hout,⟨hn,cases.imp (congrArg Fin.val) id⟩,?_⟩
  have b := KaprekarHistogram.base_symmetric ps hl 0 (by decide)
  have d9 := word_histogram ps z 9 hn
  have d0 := word_histogram ps z 0 hn
  change KaprekarHistogram.correction (KaprekarHistogram.gap (ps.head hn)) (KaprekarHistogram.gap (ps.getLast hn)) 9 =
    KaprekarHistogram.correction (KaprekarHistogram.gap (ps.head hn)) (KaprekarHistogram.gap (ps.getLast hn)) 0 at outer
  simp only [Nat.sub_zero] at b
  simp only [if_true, if_false, show ¬ (0:ℕ)=9 by decide, add_zero] at d9 d0
  rw [hout]
  omega

/- Eliminate every negative outer surplus from the registered balanced count, at all widths. -/
set_option maxHeartbeats 1600000 in
theorem surplus_nonnegative {n : ℕ} {h : Fin 10 → ℕ} (live : KaprekarHistogram.HistPoint n h)
    (balanced : KaprekarCycles.matching h) : h 0 ≤ h 9 := by
  obtain ⟨hp,he⟩ := KaprekarHistogram.point_backward live
  generalize hx : KaprekarHistogram.preceding h = x at hp he
  obtain ⟨back,ne,wx,_,w2⟩ := hp
  change kaprekar (kaprekar (kaprekar x)) = x at back
  change kaprekar x ≠ x at ne
  change numDigits x = n at wx
  change numDigits (kaprekar (kaprekar x)) = n at w2
  have hz : kaprekar 0 = 0 := by decide
  have nx : x ≠ 0 := by intro e; rw [e,hz] at ne; exact ne rfl
  have n2 : kaprekar (kaprekar x) ≠ 0 := by intro e; rw [e,hz] at back; exact nx back.symm
  have nb : kaprekar (kaprekar (kaprekar x)) ≠ 0 := fun e => nx (back.symm.trans e)
  have hw : (Nat.digits 10 (kaprekar (kaprekar (kaprekar x)))).length =
      (Nat.digits 10 (kaprekar (kaprekar x))).length := by
    rw [back]
    simpa only [numDigits, if_neg nx, if_neg n2] using wx.trans w2.symm
  change KaprekarHistogram.hist x = h at he
  have bl : KaprekarCycles.matching (KaprekarHistogram.hist (kaprekar (kaprekar (kaprekar x)))) := by rwa [back,he]
  obtain ⟨_,z,_,_,_,_,_,eq⟩ := image_gate _ nb hw bl
  rw [back] at eq
  rw [← he]
  change (Nat.digits 10 x).count 0 ≤ (Nat.digits 10 x).count 9
  omega

end BalancedGate

end

section

open KaprekarHistogram OMA.S_oeis_a164735
open private KaprekarHistogram.ascWord KaprekarHistogram.Lo KaprekarHistogram.Hi
  KaprekarHistogram.hist KaprekarCycles.matching from OMAReductions.R_oeis_a164735_R1
namespace SurplusStep

/- Count the high digits with sign +1 and the low digits with sign -1. -/
set_option maxHeartbeats 1300000 in
private def mass (w : List ℕ) : ℤ := (w.map (fun d => if 5 ≤ d then (1:ℤ) else -1)).sum
set_option maxHeartbeats 1300000 in
private theorem mass_app (u v : List ℕ) : mass (u++v) = mass u + mass v := by
  simp [mass]
set_option maxHeartbeats 1300000 in
private theorem mass_range (w : List ℕ) : -(w.length : ℤ) ≤ mass w ∧ mass w ≤ w.length := by
  induction w with
  | nil => simp [mass]
  | cons a w ih =>
    change _ ≤ (if 5≤a then (1:ℤ) else -1) + mass w ∧ _ + mass w ≤ _
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    split_ifs <;> omega

set_option maxHeartbeats 1300000 in
private theorem mass_high (w : List ℕ) (hi : ∀ d ∈ w, 5≤d) : mass w = w.length := by
  induction w with
  | nil => simp [mass]
  | cons a w ih =>
    change (if 5≤a then (1:ℤ) else -1) + mass w = _
    rw [if_pos (hi _ (by simp)),ih (fun d hd => hi d (by simp [hd]))]
    simp <;> omega

set_option maxHeartbeats 1300000 in
private theorem mass_low (w : List ℕ) (lo : ∀ d ∈ w, d<5) : mass w = -(w.length : ℤ) := by
  induction w with
  | nil => simp [mass]
  | cons a w ih =>
    change (if 5≤a then (1:ℤ) else -1) + mass w = _
    rw [if_neg (Nat.not_le.mpr (lo _ (by simp))),ih (fun d hd => lo d (by simp [hd]))]
    simp <;> omega

set_option maxHeartbeats 1300000 in
private theorem middle (l r : List ℕ) (z c : ℕ) (same : l.length=r.length)
    (sort : (l ++ (List.replicate z c ++ r)).Pairwise (· ≤ ·)) :
    (z:ℤ) ≤ mass (l ++ (List.replicate z c ++ r)) ∨
      mass (l ++ (List.replicate z c ++ r)) ≤ -(z:ℤ) := by
  by_cases zero : z=0
  · subst z; omega
  have present : c ∈ List.replicate z c := List.mem_replicate.mpr ⟨zero,rfl⟩
  obtain ⟨_,hr,cross⟩ := List.pairwise_append.mp sort
  obtain ⟨_,_,inner⟩ := List.pairwise_append.mp hr
  rw [mass_app,mass_app]
  by_cases hc : 5 ≤ c
  · left
    rw [mass_high r (fun d hd => hc.trans (inner c present d hd)),
      mass_high (List.replicate z c) (fun d hd => (List.mem_replicate.mp hd).2 ▸ hc),List.length_replicate]
    have h := (mass_range l).1
    omega
  · right
    have low : ∀ d ∈ l, d < 5 := fun d hd => lt_of_le_of_lt
      (cross d hd c (List.mem_append_left _ present)) (by omega)
    rw [mass_low l low,mass_low (List.replicate z c)
      (fun d hd => (List.mem_replicate.mp hd).2 ▸ (by omega : c<5)),List.length_replicate]
    have h := (mass_range r).2
    omega

set_option maxHeartbeats 1300000 in
private theorem mass_count (w : List ℕ) (digits : ∀ d ∈ w, d < 10) :
    mass w = (w.count 9 : ℤ) + w.count 8 + w.count 7 + w.count 6 + w.count 5 -
      w.count 4 - w.count 3 - w.count 2 - w.count 1 - w.count 0 := by
  induction w with
  | nil => simp [mass]
  | cons a w ih =>
    have h := ih (fun d hd => digits d (by simp [hd]))
    have ha := digits a (by simp)
    change (if 5≤a then (1:ℤ) else -1) + mass w = _
    rw [h]
    interval_cases a <;> simp [List.count_cons] <;> omega

/- On a full-width transition with balanced input and output, and nonnegative
input surplus, the number of extra nines can only decrease. -/
set_option maxHeartbeats 1300000 in
theorem nonincreasing (x : ℕ) (nz : kaprekar x ≠ 0)
    (width : (Nat.digits 10 (kaprekar x)).length = (Nat.digits 10 x).length)
    (src : KaprekarCycles.matching (KaprekarHistogram.hist x))
    (dst : KaprekarCycles.matching (KaprekarHistogram.hist (kaprekar x)))
    (nonneg : KaprekarHistogram.hist x 0 ≤ KaprekarHistogram.hist x 9) :
    (KaprekarHistogram.hist (kaprekar x) 9 : ℤ) - KaprekarHistogram.hist (kaprekar x) 0 ≤
      (KaprekarHistogram.hist x 9 : ℤ) - KaprekarHistogram.hist x 0 := by
  obtain ⟨ps,z,c,_,hin,_,_,outer⟩ := BalancedGate.image_gate x nz width dst
  let w := Nat.digits 10 x
  have hw : mass (KaprekarHistogram.ascWord ps z c) = mass w := by
    rw [← hin]
    exact ((List.perm_insertionSort (· ≤ ·) w).map _).sum_eq
  have sort := List.pairwise_insertionSort (· ≤ ·) w
  change w.insertionSort (· ≤ ·) = _ at hin
  rw [hin] at sort
  have bound := middle (KaprekarHistogram.Lo ps) (KaprekarHistogram.Hi ps.reverse) z c
    (by simp [KaprekarHistogram.Lo,KaprekarHistogram.Hi]) sort
  change (z:ℤ) ≤ mass (KaprekarHistogram.ascWord ps z c) ∨
    mass (KaprekarHistogram.ascWord ps z c) ≤ -(z:ℤ) at bound
  rw [hw,mass_count w (fun _ hd => Nat.digits_lt_base (by decide) hd)] at bound
  obtain ⟨h1,h2,h3,h4⟩ := src
  change w.count 1 = w.count 8 at h1
  change w.count 2 = w.count 7 at h2
  change w.count 3 = w.count 6 at h3
  change w.count 4 = w.count 5 at h4
  change w.count 0 ≤ w.count 9 at nonneg
  change ((Nat.digits 10 (kaprekar x)).count 9 : ℤ) - (Nat.digits 10 (kaprekar x)).count 0 ≤
    (w.count 9 : ℤ) - w.count 0
  omega

end SurplusStep

end

section

open KaprekarHistogram
open private KaprekarHistogram.Legal KaprekarHistogram.Lo KaprekarHistogram.gap
  KaprekarHistogram.ascWord KaprekarHistogram.outWord KaprekarHistogram.base
  KaprekarHistogram.correction KaprekarHistogram.atDigit from OMAReductions.R_oeis_a164735_R1
namespace EndGap

set_option maxHeartbeats 1300000 in
private theorem base_bound (ps : List (ℕ × ℕ)) (legal : KaprekarHistogram.Legal ps) :
    KaprekarHistogram.base ps 0 ≤ ((KaprekarHistogram.Lo ps).count 0 : ℤ) := by
  induction ps with
  | nil => simp [KaprekarHistogram.base,KaprekarHistogram.Lo]
  | cons p ps ih =>
    have hp := legal p (by simp)
    have hind := ih (fun q hq => legal q (by simp [hq]))
    have g := (show 0 < KaprekarHistogram.gap p ∧ KaprekarHistogram.gap p ≤ 9 by
      dsimp [KaprekarHistogram.gap]; omega)
    have imp : 9-KaprekarHistogram.gap p=0 → p.1=0 := by
      dsimp [KaprekarHistogram.gap]; omega
    simp only [KaprekarHistogram.base,KaprekarHistogram.Lo,List.map_cons,List.count_cons] at hind ⊢
    simp only [beq_iff_eq,Nat.cast_add,Nat.cast_one,Nat.cast_zero] at *
    split_ifs <;> omega

/- With a 0–9 outer pair, retaining all input zeros forces the innermost gap to be one. -/
set_option maxHeartbeats 1300000 in
theorem last_one (ps : List (ℕ × ℕ)) (z c : ℕ) (hn : ps ≠ []) (legal : KaprekarHistogram.Legal ps)
    (high : KaprekarHistogram.gap (ps.head hn) = 9)
    (keep : (KaprekarHistogram.ascWord ps z c).count 0 = (KaprekarHistogram.outWord ps z).count 0) :
    KaprekarHistogram.gap (ps.getLast hn) = 1 := by
  have le := base_bound ps legal
  have source : (KaprekarHistogram.Lo ps).count 0 ≤ (KaprekarHistogram.ascWord ps z c).count 0 := by
    simp [KaprekarHistogram.ascWord,List.count_append]
  have last := legal (ps.getLast hn) (List.getLast_mem hn)
  have pos : 0 < KaprekarHistogram.gap (ps.getLast hn) := by dsimp [KaprekarHistogram.gap]; omega
  have eq := word_histogram ps z 0 hn
  rw [high] at eq
  simp [KaprekarHistogram.correction,KaprekarHistogram.atDigit,show KaprekarHistogram.gap (ps.getLast hn) ≠ 0 by omega] at eq
  split_ifs at eq <;> omega

end EndGap

end

section

/-! When all low digits account for exactly one half of the paired positions,
an innermost pair of gap one forces more fives than untouched middle digits. -/
namespace MiddleFive

set_option maxHeartbeats 1300000 in
private def low (w : List ℕ) := w.countP (fun i => decide (i<5))
set_option maxHeartbeats 1300000 in
private theorem low_app (l r : List ℕ) : low (l++r) = low l + low r := List.countP_append
set_option maxHeartbeats 1300000 in
private theorem all_low (w : List ℕ) (h : ∀ x∈w, x<5) : low w = w.length := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have hh := ih (fun y hy => h y (by simp [hy]))
    simp [low,List.countP_cons,hx,low] at hh ⊢
    omega

set_option maxHeartbeats 1300000 in
private theorem all_high (w : List ℕ) (h : ∀ x∈w, 5≤x) : low w = 0 := by
  unfold low
  exact List.countP_eq_zero.mpr (fun x hx => by simpa using Nat.not_lt.mpr (h x hx))

set_option maxHeartbeats 1300000 in
theorem extra (l r : List ℕ) (u v c z : ℕ) (gap : v=u+1)
    (sorted : ((l++[u]) ++ (List.replicate z c ++ v::r)).Pairwise (· ≤ ·))
    (count : low ((l++[u]) ++ (List.replicate z c ++ v::r)) = l.length+1) :
    z < ((l++[u]) ++ (List.replicate z c ++ v::r)).count 5 := by
  obtain ⟨left,right,cross⟩ := List.pairwise_append.mp sorted
  obtain ⟨_,_,left_last⟩ := List.pairwise_append.mp left
  obtain ⟨_,right',mid_right⟩ := List.pairwise_append.mp right
  have right_first := (List.pairwise_cons.mp right').1
  have order1 (x) (hx : x ∈ l) : x≤u := left_last x hx u (by simp)
  have order2 (x) (hx : x ∈ List.replicate z c ++ v::r) : u ≤ x :=
    cross u (by simp) x hx
  have hl : u < 5 := by
    by_contra! hu
    have hr := all_high _ (fun x hx => hu.trans (order2 x hx))
    have le := List.countP_le_length (p:=fun i : ℕ => decide (i<5)) (l:=l)
    have hu0 : low [u]=0 := all_high _ (by simp [hu])
    rw [low_app,hr,low_app,hu0] at count
    change low l ≤ l.length at le
    omega
  have hv : 5≤v := by
    by_contra! h
    have ll := all_low l (fun x hx => lt_of_le_of_lt (order1 x hx) hl)
    simp only [low,List.countP_append] at ll count
    simp [ll,hl,h,List.countP_cons] at count <;> omega
  have top : v=5 := by omega
  have lc := all_low l (fun x hx => lt_of_le_of_lt (order1 x hx) hl)
  have mid : z=0 ∨ c=5 := by
    by_cases hz : z=0
    · exact Or.inl hz
    · right
      have mem : c ∈ List.replicate z c := List.mem_replicate.mpr ⟨hz,rfl⟩
      have le := mid_right c mem v (by simp)
      have ge := order2 c (List.mem_append_left _ mem)
      by_contra hc
      have cm : c<5 := by omega
      simp only [low,List.countP_append] at lc count
      simp [lc,hl,cm,List.countP_cons,List.countP_replicate] at count
      omega
  rcases mid with rfl | rfl <;> simp [top,List.count_append,List.count_cons,List.count_replicate] <;> omega

end MiddleFive

end

section

/-! An all-width necessity proof for the sorted boundary model in the chamber
E > Z. Input/output transport to the literal Kaprekar step is separate. -/
namespace CutCycle
set_option maxHeartbeats 1600000 in
structure Phase where
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ

/- Consequences of merging the four low-digit boundaries and their translates. -/
set_option maxHeartbeats 1600000 in
def Local (z : ℕ) (p q : Phase) : Prop :=
  q.b + (z-p.b) = p.e ∧
    (z≤p.b → q.c + (z-p.d) = p.b ∧ min z p.c ≤ q.d)

set_option maxHeartbeats 1600000 in
private def chart0 (z : ℕ) (p q : Phase) : Prop :=
  (0) ≤ (p.b) ∧
  (p.b) ≤ (p.b+p.c) ∧
  (p.b+p.c) ≤ (p.b+p.c+p.d) ∧
  (p.b+p.c+p.d) ≤ (0+z) ∧
  (0+z) ≤ (p.b+z) ∧
  (p.b+z) ≤ (p.b+p.c+z) ∧
  (p.b+p.c+z) ≤ (p.b+p.c+p.d+z) ∧
  q.b = ((p.b)-(0)) + (p.e-z) ∧
  q.c = ((p.b+p.c)-(p.b)) + ((p.b+p.c+p.d+z)-(p.b+p.c+z)) ∧
  q.d = ((p.b+p.c+p.d)-(p.b+p.c)) + ((p.b+p.c+z)-(p.b+z)) ∧
  q.e = ((0+z)-(p.b+p.c+p.d)) + ((p.b+z)-(0+z))
set_option maxHeartbeats 1600000 in
private theorem local0 {z : ℕ} {p q : Phase} (hi : z < p.e) (h : chart0 z p q) : Local z p q := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  constructor
  · omega
  · intro h
    constructor <;> omega

set_option maxHeartbeats 1600000 in
private def chart1 (z : ℕ) (p q : Phase) : Prop :=
  (0) ≤ (p.b) ∧
  (p.b) ≤ (p.b+p.c) ∧
  (p.b+p.c) ≤ (0+z) ∧
  (0+z) ≤ (p.b+p.c+p.d) ∧
  (p.b+p.c+p.d) ≤ (p.b+z) ∧
  (p.b+z) ≤ (p.b+p.c+z) ∧
  (p.b+p.c+z) ≤ (p.b+p.c+p.d+z) ∧
  q.b = ((p.b)-(0)) + (p.e-z) ∧
  q.c = ((p.b+p.c)-(p.b)) + ((p.b+p.c+p.d+z)-(p.b+p.c+z)) ∧
  q.d = ((0+z)-(p.b+p.c)) + ((p.b+p.c+z)-(p.b+z)) ∧
  q.e = ((p.b+p.c+p.d)-(0+z)) + ((p.b+z)-(p.b+p.c+p.d))
set_option maxHeartbeats 1600000 in
private theorem local1 {z : ℕ} {p q : Phase} (hi : z < p.e) (h : chart1 z p q) : Local z p q := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  constructor
  · omega
  · intro h
    constructor <;> omega

set_option maxHeartbeats 1600000 in
private def chart2 (z : ℕ) (p q : Phase) : Prop :=
  (0) ≤ (p.b) ∧
  (p.b) ≤ (p.b+p.c) ∧
  (p.b+p.c) ≤ (0+z) ∧
  (0+z) ≤ (p.b+z) ∧
  (p.b+z) ≤ (p.b+p.c+p.d) ∧
  (p.b+p.c+p.d) ≤ (p.b+p.c+z) ∧
  (p.b+p.c+z) ≤ (p.b+p.c+p.d+z) ∧
  q.b = ((p.b)-(0)) + (p.e-z) ∧
  q.c = ((p.b+p.c)-(p.b)) + ((p.b+p.c+p.d+z)-(p.b+p.c+z)) ∧
  q.d = ((0+z)-(p.b+p.c)) + ((p.b+p.c+z)-(p.b+p.c+p.d)) ∧
  q.e = ((p.b+z)-(0+z)) + ((p.b+p.c+p.d)-(p.b+z))
set_option maxHeartbeats 1600000 in
private theorem local2 {z : ℕ} {p q : Phase} (hi : z < p.e) (h : chart2 z p q) : Local z p q := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  constructor
  · omega
  · intro h
    constructor <;> omega

set_option maxHeartbeats 1600000 in
private def chart3 (z : ℕ) (p q : Phase) : Prop :=
  (0) ≤ (p.b) ∧
  (p.b) ≤ (p.b+p.c) ∧
  (p.b+p.c) ≤ (0+z) ∧
  (0+z) ≤ (p.b+z) ∧
  (p.b+z) ≤ (p.b+p.c+z) ∧
  (p.b+p.c+z) ≤ (p.b+p.c+p.d) ∧
  (p.b+p.c+p.d) ≤ (p.b+p.c+p.d+z) ∧
  q.b = ((p.b)-(0)) + (p.e-z) ∧
  q.c = ((p.b+p.c)-(p.b)) + ((p.b+p.c+p.d+z)-(p.b+p.c+p.d)) ∧
  q.d = ((0+z)-(p.b+p.c)) + ((p.b+p.c+p.d)-(p.b+p.c+z)) ∧
  q.e = ((p.b+z)-(0+z)) + ((p.b+p.c+z)-(p.b+z))
set_option maxHeartbeats 1600000 in
private theorem local3 {z : ℕ} {p q : Phase} (hi : z < p.e) (h : chart3 z p q) : Local z p q := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  constructor
  · omega
  · intro h
    constructor <;> omega

set_option maxHeartbeats 1600000 in
private def chart4 (z : ℕ) (p q : Phase) : Prop :=
  (0) ≤ (p.b) ∧
  (p.b) ≤ (0+z) ∧
  (0+z) ≤ (p.b+p.c) ∧
  (p.b+p.c) ≤ (p.b+p.c+p.d) ∧
  (p.b+p.c+p.d) ≤ (p.b+z) ∧
  (p.b+z) ≤ (p.b+p.c+z) ∧
  (p.b+p.c+z) ≤ (p.b+p.c+p.d+z) ∧
  q.b = ((p.b)-(0)) + (p.e-z) ∧
  q.c = ((0+z)-(p.b)) + ((p.b+p.c+p.d+z)-(p.b+p.c+z)) ∧
  q.d = ((p.b+p.c)-(0+z)) + ((p.b+p.c+z)-(p.b+z)) ∧
  q.e = ((p.b+p.c+p.d)-(p.b+p.c)) + ((p.b+z)-(p.b+p.c+p.d))
set_option maxHeartbeats 1600000 in
private theorem local4 {z : ℕ} {p q : Phase} (hi : z < p.e) (h : chart4 z p q) : Local z p q := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  constructor
  · omega
  · intro h
    constructor <;> omega

set_option maxHeartbeats 1600000 in
private def chart5 (z : ℕ) (p q : Phase) : Prop :=
  (0) ≤ (p.b) ∧
  (p.b) ≤ (0+z) ∧
  (0+z) ≤ (p.b+p.c) ∧
  (p.b+p.c) ≤ (p.b+z) ∧
  (p.b+z) ≤ (p.b+p.c+p.d) ∧
  (p.b+p.c+p.d) ≤ (p.b+p.c+z) ∧
  (p.b+p.c+z) ≤ (p.b+p.c+p.d+z) ∧
  q.b = ((p.b)-(0)) + (p.e-z) ∧
  q.c = ((0+z)-(p.b)) + ((p.b+p.c+p.d+z)-(p.b+p.c+z)) ∧
  q.d = ((p.b+p.c)-(0+z)) + ((p.b+p.c+z)-(p.b+p.c+p.d)) ∧
  q.e = ((p.b+z)-(p.b+p.c)) + ((p.b+p.c+p.d)-(p.b+z))
set_option maxHeartbeats 1600000 in
private theorem local5 {z : ℕ} {p q : Phase} (hi : z < p.e) (h : chart5 z p q) : Local z p q := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  constructor
  · omega
  · intro h
    constructor <;> omega

set_option maxHeartbeats 1600000 in
private def chart6 (z : ℕ) (p q : Phase) : Prop :=
  (0) ≤ (p.b) ∧
  (p.b) ≤ (0+z) ∧
  (0+z) ≤ (p.b+p.c) ∧
  (p.b+p.c) ≤ (p.b+z) ∧
  (p.b+z) ≤ (p.b+p.c+z) ∧
  (p.b+p.c+z) ≤ (p.b+p.c+p.d) ∧
  (p.b+p.c+p.d) ≤ (p.b+p.c+p.d+z) ∧
  q.b = ((p.b)-(0)) + (p.e-z) ∧
  q.c = ((0+z)-(p.b)) + ((p.b+p.c+p.d+z)-(p.b+p.c+p.d)) ∧
  q.d = ((p.b+p.c)-(0+z)) + ((p.b+p.c+p.d)-(p.b+p.c+z)) ∧
  q.e = ((p.b+z)-(p.b+p.c)) + ((p.b+p.c+z)-(p.b+z))
set_option maxHeartbeats 1600000 in
private theorem local6 {z : ℕ} {p q : Phase} (hi : z < p.e) (h : chart6 z p q) : Local z p q := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  constructor
  · omega
  · intro h
    constructor <;> omega

set_option maxHeartbeats 1600000 in
private def chart7 (z : ℕ) (p q : Phase) : Prop :=
  (0) ≤ (p.b) ∧
  (p.b) ≤ (0+z) ∧
  (0+z) ≤ (p.b+z) ∧
  (p.b+z) ≤ (p.b+p.c) ∧
  (p.b+p.c) ≤ (p.b+p.c+p.d) ∧
  (p.b+p.c+p.d) ≤ (p.b+p.c+z) ∧
  (p.b+p.c+z) ≤ (p.b+p.c+p.d+z) ∧
  q.b = ((p.b)-(0)) + (p.e-z) ∧
  q.c = ((0+z)-(p.b)) + ((p.b+p.c+p.d+z)-(p.b+p.c+z)) ∧
  q.d = ((p.b+z)-(0+z)) + ((p.b+p.c+z)-(p.b+p.c+p.d)) ∧
  q.e = ((p.b+p.c)-(p.b+z)) + ((p.b+p.c+p.d)-(p.b+p.c))
set_option maxHeartbeats 1600000 in
private theorem local7 {z : ℕ} {p q : Phase} (hi : z < p.e) (h : chart7 z p q) : Local z p q := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  constructor
  · omega
  · intro h
    constructor <;> omega

set_option maxHeartbeats 1600000 in
private def chart8 (z : ℕ) (p q : Phase) : Prop :=
  (0) ≤ (p.b) ∧
  (p.b) ≤ (0+z) ∧
  (0+z) ≤ (p.b+z) ∧
  (p.b+z) ≤ (p.b+p.c) ∧
  (p.b+p.c) ≤ (p.b+p.c+z) ∧
  (p.b+p.c+z) ≤ (p.b+p.c+p.d) ∧
  (p.b+p.c+p.d) ≤ (p.b+p.c+p.d+z) ∧
  q.b = ((p.b)-(0)) + (p.e-z) ∧
  q.c = ((0+z)-(p.b)) + ((p.b+p.c+p.d+z)-(p.b+p.c+p.d)) ∧
  q.d = ((p.b+z)-(0+z)) + ((p.b+p.c+p.d)-(p.b+p.c+z)) ∧
  q.e = ((p.b+p.c)-(p.b+z)) + ((p.b+p.c+z)-(p.b+p.c))
set_option maxHeartbeats 1600000 in
private theorem local8 {z : ℕ} {p q : Phase} (hi : z < p.e) (h : chart8 z p q) : Local z p q := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  constructor
  · omega
  · intro h
    constructor <;> omega

set_option maxHeartbeats 1600000 in
private def chart9 (z : ℕ) (p q : Phase) : Prop :=
  (0) ≤ (0+z) ∧
  (0+z) ≤ (p.b) ∧
  (p.b) ≤ (p.b+p.c) ∧
  (p.b+p.c) ≤ (p.b+p.c+p.d) ∧
  (p.b+p.c+p.d) ≤ (p.b+z) ∧
  (p.b+z) ≤ (p.b+p.c+z) ∧
  (p.b+p.c+z) ≤ (p.b+p.c+p.d+z) ∧
  q.b = ((0+z)-(0)) + (p.e-z) ∧
  q.c = ((p.b)-(0+z)) + ((p.b+p.c+p.d+z)-(p.b+p.c+z)) ∧
  q.d = ((p.b+p.c)-(p.b)) + ((p.b+p.c+z)-(p.b+z)) ∧
  q.e = ((p.b+p.c+p.d)-(p.b+p.c)) + ((p.b+z)-(p.b+p.c+p.d))
set_option maxHeartbeats 1600000 in
private theorem local9 {z : ℕ} {p q : Phase} (hi : z < p.e) (h : chart9 z p q) : Local z p q := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  constructor
  · omega
  · intro h
    constructor <;> omega

set_option maxHeartbeats 1600000 in
private def chart10 (z : ℕ) (p q : Phase) : Prop :=
  (0) ≤ (0+z) ∧
  (0+z) ≤ (p.b) ∧
  (p.b) ≤ (p.b+p.c) ∧
  (p.b+p.c) ≤ (p.b+z) ∧
  (p.b+z) ≤ (p.b+p.c+p.d) ∧
  (p.b+p.c+p.d) ≤ (p.b+p.c+z) ∧
  (p.b+p.c+z) ≤ (p.b+p.c+p.d+z) ∧
  q.b = ((0+z)-(0)) + (p.e-z) ∧
  q.c = ((p.b)-(0+z)) + ((p.b+p.c+p.d+z)-(p.b+p.c+z)) ∧
  q.d = ((p.b+p.c)-(p.b)) + ((p.b+p.c+z)-(p.b+p.c+p.d)) ∧
  q.e = ((p.b+z)-(p.b+p.c)) + ((p.b+p.c+p.d)-(p.b+z))
set_option maxHeartbeats 1600000 in
private theorem local10 {z : ℕ} {p q : Phase} (hi : z < p.e) (h : chart10 z p q) : Local z p q := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  constructor
  · omega
  · intro h
    constructor <;> omega

set_option maxHeartbeats 1600000 in
private def chart11 (z : ℕ) (p q : Phase) : Prop :=
  (0) ≤ (0+z) ∧
  (0+z) ≤ (p.b) ∧
  (p.b) ≤ (p.b+p.c) ∧
  (p.b+p.c) ≤ (p.b+z) ∧
  (p.b+z) ≤ (p.b+p.c+z) ∧
  (p.b+p.c+z) ≤ (p.b+p.c+p.d) ∧
  (p.b+p.c+p.d) ≤ (p.b+p.c+p.d+z) ∧
  q.b = ((0+z)-(0)) + (p.e-z) ∧
  q.c = ((p.b)-(0+z)) + ((p.b+p.c+p.d+z)-(p.b+p.c+p.d)) ∧
  q.d = ((p.b+p.c)-(p.b)) + ((p.b+p.c+p.d)-(p.b+p.c+z)) ∧
  q.e = ((p.b+z)-(p.b+p.c)) + ((p.b+p.c+z)-(p.b+z))
set_option maxHeartbeats 1600000 in
private theorem local11 {z : ℕ} {p q : Phase} (hi : z < p.e) (h : chart11 z p q) : Local z p q := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  constructor
  · omega
  · intro h
    constructor <;> omega

set_option maxHeartbeats 1600000 in
private def chart12 (z : ℕ) (p q : Phase) : Prop :=
  (0) ≤ (0+z) ∧
  (0+z) ≤ (p.b) ∧
  (p.b) ≤ (p.b+z) ∧
  (p.b+z) ≤ (p.b+p.c) ∧
  (p.b+p.c) ≤ (p.b+p.c+p.d) ∧
  (p.b+p.c+p.d) ≤ (p.b+p.c+z) ∧
  (p.b+p.c+z) ≤ (p.b+p.c+p.d+z) ∧
  q.b = ((0+z)-(0)) + (p.e-z) ∧
  q.c = ((p.b)-(0+z)) + ((p.b+p.c+p.d+z)-(p.b+p.c+z)) ∧
  q.d = ((p.b+z)-(p.b)) + ((p.b+p.c+z)-(p.b+p.c+p.d)) ∧
  q.e = ((p.b+p.c)-(p.b+z)) + ((p.b+p.c+p.d)-(p.b+p.c))
set_option maxHeartbeats 1600000 in
private theorem local12 {z : ℕ} {p q : Phase} (hi : z < p.e) (h : chart12 z p q) : Local z p q := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  constructor
  · omega
  · intro h
    constructor <;> omega

set_option maxHeartbeats 1600000 in
private def chart13 (z : ℕ) (p q : Phase) : Prop :=
  (0) ≤ (0+z) ∧
  (0+z) ≤ (p.b) ∧
  (p.b) ≤ (p.b+z) ∧
  (p.b+z) ≤ (p.b+p.c) ∧
  (p.b+p.c) ≤ (p.b+p.c+z) ∧
  (p.b+p.c+z) ≤ (p.b+p.c+p.d) ∧
  (p.b+p.c+p.d) ≤ (p.b+p.c+p.d+z) ∧
  q.b = ((0+z)-(0)) + (p.e-z) ∧
  q.c = ((p.b)-(0+z)) + ((p.b+p.c+p.d+z)-(p.b+p.c+p.d)) ∧
  q.d = ((p.b+z)-(p.b)) + ((p.b+p.c+p.d)-(p.b+p.c+z)) ∧
  q.e = ((p.b+p.c)-(p.b+z)) + ((p.b+p.c+z)-(p.b+p.c))
set_option maxHeartbeats 1600000 in
private theorem local13 {z : ℕ} {p q : Phase} (hi : z < p.e) (h : chart13 z p q) : Local z p q := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  constructor
  · omega
  · intro h
    constructor <;> omega

set_option maxHeartbeats 1600000 in
def Chart (z : ℕ) (p q : Phase) :=
  chart0 z p q ∨ chart1 z p q ∨ chart2 z p q ∨ chart3 z p q ∨ chart4 z p q ∨ chart5 z p q ∨ chart6 z p q ∨ chart7 z p q ∨ chart8 z p q ∨ chart9 z p q ∨ chart10 z p q ∨ chart11 z p q ∨ chart12 z p q ∨ chart13 z p q
set_option maxHeartbeats 1600000 in
private theorem consequence {z : ℕ} {p q : Phase} (hi : z < p.e) (h : Chart z p q) : Local z p q := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact local0 hi h
  · exact local1 hi h
  · exact local2 hi h
  · exact local3 hi h
  · exact local4 hi h
  · exact local5 hi h
  · exact local6 hi h
  · exact local7 hi h
  · exact local8 hi h
  · exact local9 hi h
  · exact local10 hi h
  · exact local11 hi h
  · exact local12 hi h
  · exact local13 hi h

set_option maxHeartbeats 1600000 in
private theorem progress {z b e v : ℕ} (hi : z < e) (edge : v+(z-b)=e) :
    (z<b → z<v) ∧ (b≤z → b<v) := by omega

set_option maxHeartbeats 1600000 in
theorem chamber {z : ℕ} {p q r : Phase} (ep : z < p.e) (eq : z < q.e) (er : z < r.e)
    (pq : Chart z p q) (qr : Chart z q r) (rp : Chart z r p) :
    z < p.b ∧ z < p.c ∧ z ≤ p.d := by
  obtain ⟨eb1,cd1⟩ := consequence ep pq
  obtain ⟨eb2,cd2⟩ := consequence eq qr
  obtain ⟨eb3,cd3⟩ := consequence er rp
  have p1 := progress ep eb1
  have p2 := progress eq eb2
  have p3 := progress er eb3
  have bp : z<p.b := by omega
  have bq := p1.1 bp
  have br := p2.1 bq
  obtain ⟨c1,d1⟩ := cd1 bp.le
  obtain ⟨c2,d2⟩ := cd2 bq.le
  obtain ⟨c3,d3⟩ := cd3 br.le
  refine ⟨bp,?_,?_⟩ <;> omega

end CutCycle

end

section

/-! A stable outer pair determines the centre in a full-width Kaprekar subtraction.
We use the sorted word and the column identity from Mapika's reduction. -/
open KaprekarHistogram OMA.S_oeis_a164735
open private KaprekarHistogram.ascWord KaprekarHistogram.Lo KaprekarHistogram.Hi
  KaprekarHistogram.gap KaprekarHistogram.outWord KaprekarHistogram.Legal
  KaprekarHistogram.base_symmetric KaprekarHistogram.correction KaprekarHistogram.atDigit
  KaprekarHistogram.hist KaprekarCycles.matching from OMAReductions.R_oeis_a164735_R1
namespace PairedCentre

set_option maxHeartbeats 1300000 in
private theorem outer_pair (ps : List (ℕ × ℕ)) (k c : ℕ) (hn : ps ≠ [])
    (legal : KaprekarHistogram.Legal ps) (sorted : (KaprekarHistogram.ascWord ps k c).Pairwise (· ≤ ·))
    (zero : 0 ∈ KaprekarHistogram.ascWord ps k c) (nine : 9 ∈ KaprekarHistogram.ascWord ps k c) :
    KaprekarHistogram.gap (ps.head hn) = 9 := by
  obtain ⟨p,t,rfl⟩ := List.exists_cons_of_ne_nil hn
  let w := KaprekarHistogram.Lo t ++ (List.replicate k c ++ KaprekarHistogram.Hi t.reverse)
  have form : KaprekarHistogram.ascWord (p::t) k c = p.1 :: (w ++ [p.2]) := by
    simp [w,KaprekarHistogram.ascWord,KaprekarHistogram.Lo,KaprekarHistogram.Hi,
      List.reverse_cons,List.map_append,List.append_assoc]
  rw [form] at sorted zero nine
  obtain ⟨head,rest⟩ := List.pairwise_cons.mp sorted
  have last := (List.pairwise_append.mp rest).2.2
  have l : p.1 = 0 := by
    rcases List.mem_cons.mp zero with e | e
    · exact e.symm
    · have := head 0 e; omega
  have r : 9 ≤ p.2 := by
    rcases List.mem_cons.mp nine with e | e
    · omega
    · rcases List.mem_append.mp e with m | m
      · exact last 9 m p.2 (by simp)
      · simpa using (List.mem_singleton.mp m).le
  have hp := (legal p (by simp)).2
  change p.2-p.1=9
  omega

set_option maxHeartbeats 1300000 in
private theorem low_counts (w : List ℕ) (bound : ∀ d ∈ w, d < 10) :
    w.countP (fun i => decide (i<5)) = w.count 0 + w.count 1 + w.count 2 + w.count 3 + w.count 4 ∧
    w.length = w.count 0 + w.count 1 + w.count 2 + w.count 3 + w.count 4 +
      w.count 5 + w.count 6 + w.count 7 + w.count 8 + w.count 9 := by
  induction w with
  | nil => decide
  | cons d t ih =>
    obtain ⟨lo,len⟩ := ih (fun k hk => bound k (by simp [hk]))
    have hd := bound d (by simp)
    interval_cases d <;> simp [List.count_cons,List.countP_cons] <;> omega

set_option maxHeartbeats 1300000 in
private theorem last_five (ps : List (ℕ × ℕ)) (k c : ℕ) (hn : ps ≠ [])
    (last : KaprekarHistogram.gap (ps.getLast hn) = 1)
    (sorted : (KaprekarHistogram.ascWord ps k c).Pairwise (· ≤ ·))
    (low : (KaprekarHistogram.ascWord ps k c).countP (fun i => decide (i<5)) = ps.length) :
    k < (KaprekarHistogram.ascWord ps k c).count 5 := by
  let t := ps.dropLast
  let p := ps.getLast hn
  have eq : t ++ [p] = ps := List.dropLast_concat_getLast hn
  have form : KaprekarHistogram.ascWord ps k c =
      ((KaprekarHistogram.Lo t ++ [p.1]) ++ (List.replicate k c ++ p.2 :: KaprekarHistogram.Hi t.reverse)) := by
    conv_lhs => rw [← eq]
    simp [KaprekarHistogram.ascWord,KaprekarHistogram.Lo,KaprekarHistogram.Hi,List.reverse_append]
  rw [form] at sorted low ⊢
  have len := congrArg List.length eq
  change p.2-p.1=1 at last
  apply MiddleFive.extra _ _ _ _ _ _ (by omega) sorted
  have rightLen : ps.length = (KaprekarHistogram.Lo t).length+1 := by
    simpa only [KaprekarHistogram.Lo,List.length_map,List.length_append,List.length_singleton] using len.symm
  exact low.trans rightLen

/- If the zero and nine counts survive a full-width step and the balanced
source has a zero, its number of fours strictly exceeds its surplus of nines. -/
set_option maxHeartbeats 1300000 in
theorem strict_four (x z : ℕ) (nz : kaprekar x ≠ 0)
    (width : (Nat.digits 10 (kaprekar x)).length = (Nat.digits 10 x).length)
    (balanced : KaprekarCycles.matching (KaprekarHistogram.hist x))
    (a : 0 < KaprekarHistogram.hist x 0)
    (outer : KaprekarHistogram.hist x 9 = KaprekarHistogram.hist x 0 + z)
    (keep0 : KaprekarHistogram.hist (kaprekar x) 0 = KaprekarHistogram.hist x 0)
    (keep9 : KaprekarHistogram.hist (kaprekar x) 9 = KaprekarHistogram.hist x 9) :
    z < KaprekarHistogram.hist x 4 := by
  obtain ⟨ps,k,c,legal,hn,_,hin,hout⟩ := digit_word_of_width x nz width
  let w := KaprekarHistogram.ascWord ps k c
  have perm : w.Perm (Nat.digits 10 x) := by
    change (KaprekarHistogram.ascWord ps k c).Perm _
    rw [← hin]
    exact List.perm_insertionSort .. 
  have sc (i : Fin 10) : w.count i.val = KaprekarHistogram.hist x i := perm.count_eq i.val
  have oc (i : Fin 10) : (KaprekarHistogram.outWord ps k).count i.val =
      KaprekarHistogram.hist (kaprekar x) i := by rw [← hout]; rfl
  have sort : w.Pairwise (· ≤ ·) := by
    dsimp [w]; rw [← hin]; exact List.pairwise_insertionSort ..
  have cz : w.count 0 = KaprekarHistogram.hist x 0 := sc 0
  have cn : w.count 9 = KaprekarHistogram.hist x 9 := sc 9
  have high := outer_pair ps k c hn legal sort (List.count_pos_iff.mp (by omega : 0<w.count 0))
    (List.count_pos_iff.mp (by omega : 0<w.count 9))
  have oz : (KaprekarHistogram.outWord ps k).count 0 = KaprekarHistogram.hist (kaprekar x) 0 := oc 0
  have onine : (KaprekarHistogram.outWord ps k).count 9 = KaprekarHistogram.hist (kaprekar x) 9 := oc 9
  have last := EndGap.last_one ps k c hn legal high (cz.trans (keep0.symm.trans oz.symm))
  have form0 := word_histogram ps k 0 hn
  have form9 := word_histogram ps k 9 hn
  rw [high,last] at form0 form9
  simp [KaprekarHistogram.correction,KaprekarHistogram.atDigit] at form0 form9
  have mirror := KaprekarHistogram.base_symmetric ps legal 0 (by decide)
  simp only [Nat.sub_zero] at mirror
  have kz : k=z := by omega
  obtain ⟨l,len⟩ := low_counts w (fun d hd => Nat.digits_lt_base (by decide) (perm.mem_iff.mp hd))
  have ln : w.length = ps.length + k + ps.length := by
    simp [w,KaprekarHistogram.ascWord,KaprekarHistogram.Lo,KaprekarHistogram.Hi,Nat.add_assoc]
  obtain ⟨b1,b2,b3,b4⟩ := balanced
  have h1 : w.count 1 = w.count 8 := (sc 1).trans (b1.trans (sc 8).symm)
  have h2 : w.count 2 = w.count 7 := (sc 2).trans (b2.trans (sc 7).symm)
  have h3 : w.count 3 = w.count 6 := (sc 3).trans (b3.trans (sc 6).symm)
  have h4 : w.count 4 = w.count 5 := (sc 4).trans (b4.trans (sc 5).symm)
  have number : w.countP (fun i => decide (i<5)) = ps.length := by omega
  have fives := last_five ps k c hn last sort number
  change k < w.count 5 at fives
  have c4 : w.count 4 = KaprekarHistogram.hist x 4 := sc 4
  omega

end PairedCentre

end

section

/-! Port the zero-count monotonicity of the sibling Kaprekar investigations
to the three-cycle reduction itself. This version needs only its own registered
digit-word identity when the private proofs are assembled into a single file. -/
open KaprekarHistogram OMA.S_oeis_a164735
open private KaprekarHistogram.hist KaprekarHistogram.step KaprekarHistogram.HistPoint
  KaprekarHistogram.point_backward KaprekarHistogram.preceding KaprekarCycles.matching
  KaprekarHistogram.Legal KaprekarHistogram.ascWord KaprekarHistogram.Lo KaprekarHistogram.Hi
  KaprekarHistogram.gap KaprekarHistogram.base KaprekarHistogram.base_symmetric
  KaprekarHistogram.outWord KaprekarHistogram.correction KaprekarHistogram.atDigit
  from OMAReductions.R_oeis_a164735_R1
namespace ColumnStability

set_option maxHeartbeats 1000000 in
private theorem base_high (ps : List (ℕ × ℕ)) (legal : KaprekarHistogram.Legal ps) :
    KaprekarHistogram.base ps 0 ≤ ((KaprekarHistogram.Hi ps).count 9 : ℤ) := by
  induction ps with
  | nil => simp [KaprekarHistogram.base,KaprekarHistogram.Hi]
  | cons p ts ih =>
    have hp := legal p (by simp)
    have prev := ih (fun q hq => legal q (by simp [hq]))
    have pos : 0 < KaprekarHistogram.gap p := by dsimp [KaprekarHistogram.gap]; omega
    have nine : 9-KaprekarHistogram.gap p=0 → p.2=9 := by dsimp [KaprekarHistogram.gap]; omega
    simp only [KaprekarHistogram.base,KaprekarHistogram.Hi,List.map_cons,List.count_cons,
      beq_iff_eq,Nat.cast_add] at prev ⊢
    split_ifs <;> omega

set_option maxHeartbeats 1000000 in
private theorem correction_bound (h l : ℕ) (hh : h≤9) (hl : 0<l) :
    KaprekarHistogram.correction h l 0 ≤ 1 := by
  simp only [KaprekarHistogram.correction,KaprekarHistogram.atDigit,if_neg (by omega : 10-h≠0),
    if_neg (by omega : l≠0)]
  split_ifs <;> omega

/- A full-width subtraction giving at least two zeros can only decrease the
zero count. Keeping the count gives a balanced result with nonnegative surplus. -/
set_option maxHeartbeats 1000000 in
theorem zero_step (x : ℕ) (nz : kaprekar x ≠ 0)
    (width : (Nat.digits 10 (kaprekar x)).length = (Nat.digits 10 x).length)
    (two : 2≤KaprekarHistogram.hist (kaprekar x) 0) :
    KaprekarHistogram.hist (kaprekar x) 0 ≤ KaprekarHistogram.hist x 0 ∧
    (KaprekarHistogram.hist (kaprekar x) 0 = KaprekarHistogram.hist x 0 →
      KaprekarCycles.matching (KaprekarHistogram.hist (kaprekar x)) ∧
      KaprekarHistogram.hist (kaprekar x) 0 ≤ KaprekarHistogram.hist (kaprekar x) 9) := by
  obtain ⟨ps,k,c,legal,hn,_,hin,hout⟩ := digit_word_of_width x nz width
  let w := KaprekarHistogram.ascWord ps k c
  have perm : w.Perm (Nat.digits 10 x) := by dsimp [w]; rw [← hin]; exact List.perm_insertionSort ..
  have sort : w.Pairwise (· ≤ ·) := by dsimp [w]; rw [← hin]; exact List.pairwise_insertionSort ..
  have src : w.count 0 = KaprekarHistogram.hist x 0 := perm.count_eq 0
  have dst (i : Fin 10) : (KaprekarHistogram.outWord ps k).count i.val =
      KaprekarHistogram.hist (kaprekar x) i := by rw [← hout]; rfl
  have d0 : (KaprekarHistogram.outWord ps k).count 0 = KaprekarHistogram.hist (kaprekar x) 0 := dst 0
  have d9 : (KaprekarHistogram.outWord ps k).count 9 = KaprekarHistogram.hist (kaprekar x) 9 := dst 9
  have bh := base_high ps legal
  have bl := EndGap.base_bound ps legal
  have head := legal (ps.head hn) (List.head_mem hn)
  have last := legal (ps.getLast hn) (List.getLast_mem hn)
  have hi : KaprekarHistogram.gap (ps.head hn) ≤ 9 := by dsimp [KaprekarHistogram.gap]; omega
  have lo : 0 < KaprekarHistogram.gap (ps.getLast hn) := by dsimp [KaprekarHistogram.gap]; omega
  have cor := correction_bound _ _ hi lo
  have eq := word_histogram ps k 0 hn
  simp only [if_neg (by decide : (0:ℕ)≠9),add_zero] at eq
  have zL : (KaprekarHistogram.Lo ps).count 0 ≤ w.count 0 := by
    simp [w,KaprekarHistogram.ascWord,List.count_append]
  have zH : (KaprekarHistogram.Hi ps).count 9 ≤ w.count 9 := by
    simp [w,KaprekarHistogram.ascWord,KaprekarHistogram.Hi,List.count_append,List.map_reverse] <;> omega
  have high := PairedCentre.outer_pair ps k c hn legal sort (List.count_pos_iff.mp (by omega : 0<w.count 0))
    (List.count_pos_iff.mp (by omega : 0<w.count 9))
  rw [high] at eq
  have highcor : KaprekarHistogram.correction 9 (KaprekarHistogram.gap (ps.getLast hn)) 0 ≤ 0 := by
    simp [KaprekarHistogram.correction,KaprekarHistogram.atDigit,show KaprekarHistogram.gap (ps.getLast hn)≠0 by omega]
    split_ifs <;> omega
  refine ⟨by omega,fun same => ?_⟩
  have last1 := EndGap.last_one ps k c hn legal high (src.trans (same.symm.trans d0.symm))
  have cz (i : ℕ) : KaprekarHistogram.correction 9 1 i=0 := by
    unfold KaprekarHistogram.correction
    norm_num1
    ring
  have inside (i : ℕ) (lower : 1 ≤ i) (upper : i≤4) :
      (KaprekarHistogram.outWord ps k).count i = (KaprekarHistogram.outWord ps k).count (9-i) := by
    have v := interior_differences ps k hn legal i lower upper
    rw [high,last1,cz,cz] at v
    omega
  have matchAt (i j : Fin 10) (lo' : 1 ≤ i.val) (hi' : i.val≤4) (other : j.val=9-i.val) :
      KaprekarHistogram.hist (kaprekar x) i = KaprekarHistogram.hist (kaprekar x) j := by
    rw [← dst i,← dst j,other]
    exact inside i.val lo' hi'
  have eq9 := word_histogram ps k 9 hn
  rw [high,last1,cz] at eq9
  rw [last1,cz] at eq
  simp only [if_true,add_zero] at eq9
  have mir := KaprekarHistogram.base_symmetric ps legal 0 (by decide)
  simp only [Nat.sub_zero] at mir
  exact ⟨⟨matchAt 1 8 (by decide) (by decide) rfl,matchAt 2 7 (by decide) (by decide) rfl,
    matchAt 3 6 (by decide) (by decide) rfl,matchAt 4 5 (by decide) (by decide) rfl⟩,by omega⟩

end ColumnStability

end

section

open OMA.S_oeis_a164735 BalancedFamily
open private KaprekarHistogram.hist KaprekarHistogram.step KaprekarHistogram.HistPoint
  KaprekarHistogram.point_backward KaprekarHistogram.preceding KaprekarCycles.matching
  from OMAReductions.R_oeis_a164735_R1
namespace DirectCycle

/- Facts about the three consecutive histograms needed by the rank calculation. -/
set_option maxHeartbeats 1100000 in
structure Data (u v w : Histogram) (z : ℕ) : Prop where
  zero1 : v 0 = u 0
  zero2 : w 0 = u 0
  nine1 : v 9 = u 9
  nine2 : w 9 = u 9
  bal0 : KaprekarCycles.matching u
  bal1 : KaprekarCycles.matching v
  bal2 : KaprekarCycles.matching w
  four0 : z < u 4
  four1 : z < v 4
  four2 : z < w 4

set_option maxHeartbeats 1100000 in
private def widthEq (x : ℕ) :=
  (Nat.digits 10 (kaprekar x)).length = (Nat.digits 10 x).length

set_option maxHeartbeats 1100000 in
private theorem around (x z : ℕ) (back : kaprekar (kaprekar (kaprekar x))=x)
    (w0 : widthEq x) (w1 : widthEq (kaprekar x)) (w2 : widthEq (kaprekar (kaprekar x)))
    (nx : x≠0) (n1 : kaprekar x≠0) (n2 : kaprekar (kaprekar x)≠0)
    (two : 2 ≤ KaprekarHistogram.hist x 0) (hz : KaprekarHistogram.hist x 9 = KaprekarHistogram.hist x 0+z) :
    Data (KaprekarHistogram.hist x) (KaprekarHistogram.hist (kaprekar x)) (KaprekarHistogram.hist (kaprekar (kaprekar x))) z := by
  have n3 : kaprekar (kaprekar (kaprekar x)) ≠ 0 := fun e => nx (back.symm.trans e)
  have t3 : 2 ≤ KaprekarHistogram.hist (kaprekar (kaprekar (kaprekar x))) 0 := by rwa [back]
  obtain ⟨l3,k3⟩ := ColumnStability.zero_step _ n3 w2 t3
  rw [back] at l3
  obtain ⟨l2,k2⟩ := ColumnStability.zero_step _ n2 w1 (by omega)
  obtain ⟨l1,k1⟩ := ColumnStability.zero_step _ n1 w0 (by omega)
  have z1 := le_antisymm l1 (l3.trans l2)
  have z2 := le_antisymm (l2.trans l1) l3
  obtain ⟨b1,pos1⟩ := k1 z1
  obtain ⟨b2,pos2⟩ := k2 (z2.trans z1.symm)
  obtain ⟨b3,pos3⟩ := k3 (by rw [back,z2])
  have b0 := b3
  have pos0 := pos3
  rw [back] at b0 pos0
  have s1 := SurplusStep.nonincreasing x n1 w0 b0 b1 pos0
  have s2 := SurplusStep.nonincreasing _ n2 w1 b1 b2 pos1
  have s3 := SurplusStep.nonincreasing _ n3 w2 b2 b3 pos2
  rw [back] at s3
  have eq1 : KaprekarHistogram.hist (kaprekar x) 9 = KaprekarHistogram.hist x 9 := by omega
  have eq2 : KaprekarHistogram.hist (kaprekar (kaprekar x)) 9 = KaprekarHistogram.hist x 9 := by omega
  refine ⟨z1,z2,eq1,eq2,b0,b1,b2,?_,?_,?_⟩
  · exact PairedCentre.strict_four x z n1 w0 b0 (by omega) hz z1 eq1
  · exact PairedCentre.strict_four (kaprekar x) z n2 w1 b1 (by omega)
      (by rw [eq1,z1,hz]) (z2.trans z1.symm) (eq2.trans eq1.symm)
  · exact PairedCentre.strict_four _ z n3 w2 b2 (by omega) (by rw [eq2,z2,hz])
      (by rw [back,z2]) (by rw [back,eq2])

/- Transfer from the registered histogram predicate to actual subtraction,
without importing another sequence registration. -/
set_option maxHeartbeats 1100000 in
theorem of_live {n z : ℕ} {h : Histogram} (live : KaprekarHistogram.HistPoint n h)
    (two : 2≤h 0) (hz : h 9 = h 0+z) :
    Data h (KaprekarHistogram.step h) (KaprekarHistogram.step (KaprekarHistogram.step h)) z := by
  obtain ⟨hp,he⟩ := KaprekarHistogram.point_backward live
  generalize hx : KaprekarHistogram.preceding h = x at hp he
  obtain ⟨back,ne,w0,w1,w2⟩ := hp
  change kaprekar (kaprekar (kaprekar x))=x at back
  change kaprekar x≠x at ne
  change numDigits x=n at w0
  change numDigits (kaprekar x)=n at w1
  change numDigits (kaprekar (kaprekar x))=n at w2
  have zero : kaprekar 0=0 := by decide
  have nx : x≠0 := by intro e; rw [e,zero] at ne; exact ne rfl
  have n1 : kaprekar x≠0 := by intro e; rw [e,zero,zero] at back; exact nx back.symm
  have n2 : kaprekar (kaprekar x)≠0 := by intro e; rw [e,zero] at back; exact nx back.symm
  simp only [numDigits,if_neg nx] at w0
  simp only [numDigits,if_neg n1] at w1
  simp only [numDigits,if_neg n2] at w2
  rw [← he] at two hz ⊢
  rw [KaprekarHistogram.step_hist,KaprekarHistogram.step_hist]
  refine around x z back (w1.trans w0.symm) (w2.trans w1.symm) ?_ nx n1 n2 two hz
  change (Nat.digits 10 (kaprekar (kaprekar (kaprekar x)))).length = _
  rw [back,w0,w2]

end DirectCycle

end

section

/-! An exact decimal subtraction for a sequence of repeated, nested low/high
digit pairs. The outermost 0–9 and innermost 4–5 pairs are written separately.
A run can have length zero, so coincident boundary ranks are allowed. -/
open BalancedFamily KaprekarHistogram OMA.S_oeis_a164735
open private KaprekarHistogram.ascWord KaprekarHistogram.Lo KaprekarHistogram.Hi
  KaprekarHistogram.gap KaprekarHistogram.negDigits KaprekarHistogram.posDigits
  KaprekarHistogram.outWord KaprekarHistogram.out KaprekarHistogram.step
  KaprekarHistogram.Legal from OMAReductions.R_oeis_a164735_R1
namespace BlockWord

abbrev DigitPair := ℕ × ℕ
abbrev Block := DigitPair × ℕ

set_option maxHeartbeats 1000000 in
def expand (s : List Block) : List DigitPair :=
  s.flatMap (fun b => List.replicate b.2 b.1)

set_option maxHeartbeats 1000000 in
def tally (f : DigitPair → ℕ) (i : ℕ) : List Block → ℕ
  | [] => 0
  | b::s => (if f b.1 = i then b.2 else 0) + tally f i s

set_option maxHeartbeats 1000000 in
private theorem count_map (f : DigitPair → ℕ) (i : ℕ) (s : List Block) :
    ((expand s).map f).count i = tally f i s := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    change ((List.replicate b.2 b.1 ++ expand s).map f).count i = _
    rw [List.map_append,List.count_append,List.map_replicate,ih]
    simp only [List.count_replicate,beq_iff_eq,tally]

set_option maxHeartbeats 1000000 in
def nested (p q : DigitPair) := p.1 ≤ q.1 ∧ q.2 ≤ p.2
set_option maxHeartbeats 1000000 in
def bounded (p : DigitPair) := p.1 ≤ 4 ∧ 5 ≤ p.2 ∧ p.2 ≤ 9

set_option maxHeartbeats 1000000 in
private def full (s : List Block) : List DigitPair := (0,9) :: (expand s ++ [(4,5)])

set_option maxHeartbeats 1000000 in
private theorem expanded (s : List Block) (bounds : ∀ b∈s, bounded b.1)
    (order : s.Pairwise (fun b c => nested b.1 c.1)) :
    (∀ p∈full s, bounded p) ∧ (full s).Pairwise nested := by
  have get (p) (hp : p ∈ expand s) : ∃ b ∈ s, b.1 = p := by
    obtain ⟨b,hb,mem⟩ := List.mem_flatMap.mp hp
    exact ⟨b,hb,(List.mem_replicate.mp mem).2.symm⟩
  have good (p) (hp : p∈expand s) : bounded p := by
    obtain ⟨b,hb,rfl⟩ := get p hp
    exact bounds b hb
  have sorted : (expand s).Pairwise nested := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun b _ => ?_,order.imp (fun {b c} bc => ?_)⟩
    · exact List.pairwise_replicate.mpr (Or.inr ⟨le_rfl,le_rfl⟩)
    · intro u hu v hv
      rw [(List.mem_replicate.mp hu).2,(List.mem_replicate.mp hv).2]
      exact bc
  constructor
  · intro p hp
    simp only [full,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | h | rfl
    · simp [bounded]
    · exact good _ h
    · simp [bounded]
  · rw [full,List.pairwise_cons,List.pairwise_append]
    refine ⟨?_,sorted,by simp,?_⟩
    · intro b hb
      rcases List.mem_append.mp hb with m | m
      · exact ⟨Nat.zero_le _,(good _ m).2.2⟩
      · obtain rfl := List.mem_singleton.mp m
        simp [nested]
    · intro b hb v hv
      obtain rfl := List.mem_singleton.mp hv
      exact ⟨(good _ hb).1,(good _ hb).2.1⟩

set_option maxHeartbeats 1000000 in
private theorem asc_sorted (ps : List DigitPair) (z : ℕ)
    (bound : ∀ p ∈ ps, bounded p) (ordered : ps.Pairwise nested) :
    (KaprekarHistogram.ascWord ps z 5).Pairwise (· ≤ ·) := by
  have lows : (ps.map Prod.fst).Pairwise (· ≤ ·) := ordered.map _ (fun _ _ h => h.1)
  have highs : (ps.map Prod.snd).Pairwise (· ≥ ·) := ordered.map _ (fun _ _ h => h.2)
  have right : (KaprekarHistogram.Hi ps.reverse).Pairwise (· ≤ ·) := by
    rw [KaprekarHistogram.Hi,List.map_reverse,List.pairwise_reverse]
    exact highs
  have high_bound (d) (hd : d ∈ KaprekarHistogram.Hi ps.reverse) : 5 ≤ d := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hd
    exact (bound p (by simpa using hp)).2.1
  rw [KaprekarHistogram.ascWord,List.pairwise_append,List.pairwise_append]
  refine ⟨lows,⟨by simp,right,?_⟩,?_⟩
  · intro b hb d hd
    rw [(List.mem_replicate.mp hb).2]
    exact high_bound d hd
  · intro b hb d hd
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    have h := (bound p hp).1
    rcases List.mem_append.mp hd with m | m
    · rw [(List.mem_replicate.mp m).2]; omega
    · have := high_bound d m; omega

set_option maxHeartbeats 1000000 in
def negDigit (p : DigitPair) := 9 - (p.2-p.1)
set_option maxHeartbeats 1000000 in
def posDigit (p : DigitPair) := p.2-p.1

set_option maxHeartbeats 1000000 in
def src (s : List Block) (z : ℕ) (i : Fin 10) :=
  [0,4,5,9].count i.val + (List.replicate z 5).count i.val +
    tally Prod.fst i.val s + tally Prod.snd i.val s

set_option maxHeartbeats 1000000 in
def dst (s : List Block) (z : ℕ) (i : Fin 10) :=
  [1,8,0,9].count i.val + (List.replicate z 9).count i.val +
    tally negDigit i.val s + tally posDigit i.val s

set_option maxHeartbeats 1000000 in
private theorem asc_eq (s : List Block) (z : ℕ) : KaprekarHistogram.ascWord (full s) z 5 =
    [0] ++ (expand s).map Prod.fst ++ [4] ++ List.replicate z 5 ++
      [5] ++ ((expand s).map Prod.snd).reverse ++ [9] := by
  simp [full,KaprekarHistogram.ascWord,KaprekarHistogram.Lo,KaprekarHistogram.Hi,
    List.reverse_cons,List.reverse_append,List.map_append,List.map_reverse,List.append_assoc]

set_option maxHeartbeats 1000000 in
private theorem out_eq (s : List Block) (z : ℕ) : KaprekarHistogram.outWord (full s) z =
    [1] ++ (expand s).map negDigit ++ [8] ++ List.replicate z 9 ++
      [0] ++ ((expand s).map posDigit).reverse ++ [9] := by
  simp [full,KaprekarHistogram.outWord,KaprekarHistogram.negDigits,KaprekarHistogram.posDigits,
    KaprekarHistogram.gap,negDigit,posDigit,List.reverse_cons,List.reverse_append,
    List.map_append,List.map_reverse,List.append_assoc] <;> rfl

/- Source and destination are the actual digit histograms for one subtraction
at arbitrary run lengths, including equality at any intermediate boundary. -/
set_option maxHeartbeats 1000000 in
theorem step_eq (s : List Block) (z : ℕ) (bounds : ∀ b∈s, bounded b.1)
    (order : s.Pairwise (fun b c => nested b.1 c.1)) :
    KaprekarHistogram.step (src s z) = dst s z := by
  obtain ⟨valid,sorted⟩ := expanded s bounds order
  let n := (KaprekarHistogram.ascWord (full s) z 5).length
  apply And.left (b:=numDigits (KaprekarHistogram.out (src s z)) = n)
  apply transition (full s) z
  · intro p hp
    obtain ⟨l,r,u⟩ := valid p hp
    exact ⟨by omega,by omega⟩
  · simp [full]
  · exact asc_sorted _ _ valid sorted
  · intro i
    rw [asc_eq]
    simp only [src,List.count_append,List.count_reverse,count_map,List.count_cons,List.count_nil]
    omega
  · rw [out_eq]; simp
  · intro i
    rw [out_eq]
    simp only [dst,List.count_append,List.count_reverse,count_map,List.count_cons,List.count_nil]
    omega
  · rfl
  · dsimp [n]; rw [asc_eq]; simp

/- Interior counts and the outer pair determine a balanced histogram. -/
set_option maxHeartbeats 1000000 in
def histogram (a z : ℕ) (p : CutCycle.Phase) : Histogram :=
  ![a,p.b,p.c,p.d,p.e,p.e,p.d,p.c,p.b,a+z]

set_option maxHeartbeats 1000000 in
def readPhase (h : Histogram) : CutCycle.Phase := ⟨h 1,h 2,h 3,h 4⟩

set_option maxHeartbeats 1000000 in
@[simp] theorem read_histogram (a z : ℕ) (p : CutCycle.Phase) :
    readPhase (histogram a z p) = p := by cases p; rfl

end BlockWord

end

section

/-! The four low ranks and the same four ranks translated by Z can be merged
in fourteen orders. The same index in CutCycle classifies the output counts.
Ties may be assigned either admissible order. -/
open CutCycle
namespace BoundaryData

/- The ranks are measured after the last zero in the low half. -/
set_option maxHeartbeats 1000000 in
def marks (k : Fin 14) (z : ℕ) (p : Phase) : List ℕ := match k with
  | 0 => [0, p.b, p.b+p.c, p.b+p.c+p.d, z, p.b+z, p.b+p.c+z, p.b+p.c+p.d+z]
  | 1 => [0, p.b, p.b+p.c, z, p.b+p.c+p.d, p.b+z, p.b+p.c+z, p.b+p.c+p.d+z]
  | 2 => [0, p.b, p.b+p.c, z, p.b+z, p.b+p.c+p.d, p.b+p.c+z, p.b+p.c+p.d+z]
  | 3 => [0, p.b, p.b+p.c, z, p.b+z, p.b+p.c+z, p.b+p.c+p.d, p.b+p.c+p.d+z]
  | 4 => [0, p.b, z, p.b+p.c, p.b+p.c+p.d, p.b+z, p.b+p.c+z, p.b+p.c+p.d+z]
  | 5 => [0, p.b, z, p.b+p.c, p.b+z, p.b+p.c+p.d, p.b+p.c+z, p.b+p.c+p.d+z]
  | 6 => [0, p.b, z, p.b+p.c, p.b+z, p.b+p.c+z, p.b+p.c+p.d, p.b+p.c+p.d+z]
  | 7 => [0, p.b, z, p.b+z, p.b+p.c, p.b+p.c+p.d, p.b+p.c+z, p.b+p.c+p.d+z]
  | 8 => [0, p.b, z, p.b+z, p.b+p.c, p.b+p.c+z, p.b+p.c+p.d, p.b+p.c+p.d+z]
  | 9 => [0, z, p.b, p.b+p.c, p.b+p.c+p.d, p.b+z, p.b+p.c+z, p.b+p.c+p.d+z]
  | 10 => [0, z, p.b, p.b+p.c, p.b+z, p.b+p.c+p.d, p.b+p.c+z, p.b+p.c+p.d+z]
  | 11 => [0, z, p.b, p.b+p.c, p.b+z, p.b+p.c+z, p.b+p.c+p.d, p.b+p.c+p.d+z]
  | 12 => [0, z, p.b, p.b+z, p.b+p.c, p.b+p.c+p.d, p.b+p.c+z, p.b+p.c+p.d+z]
  | 13 => [0, z, p.b, p.b+z, p.b+p.c, p.b+p.c+z, p.b+p.c+p.d, p.b+p.c+p.d+z]

/- The low digit increases on a low boundary; the high digit decreases on
a translated one. These are the seven intermediate digit pairs. -/
set_option maxHeartbeats 1000000 in
def pairs (k : Fin 14) : List (ℕ × ℕ) := match k with
  | 0 => [(1,9), (2,9), (3,9), (4,9), (4,8), (4,7), (4,6)]
  | 1 => [(1,9), (2,9), (3,9), (3,8), (4,8), (4,7), (4,6)]
  | 2 => [(1,9), (2,9), (3,9), (3,8), (3,7), (4,7), (4,6)]
  | 3 => [(1,9), (2,9), (3,9), (3,8), (3,7), (3,6), (4,6)]
  | 4 => [(1,9), (2,9), (2,8), (3,8), (4,8), (4,7), (4,6)]
  | 5 => [(1,9), (2,9), (2,8), (3,8), (3,7), (4,7), (4,6)]
  | 6 => [(1,9), (2,9), (2,8), (3,8), (3,7), (3,6), (4,6)]
  | 7 => [(1,9), (2,9), (2,8), (2,7), (3,7), (4,7), (4,6)]
  | 8 => [(1,9), (2,9), (2,8), (2,7), (3,7), (3,6), (4,6)]
  | 9 => [(1,9), (1,8), (2,8), (3,8), (4,8), (4,7), (4,6)]
  | 10 => [(1,9), (1,8), (2,8), (3,8), (3,7), (4,7), (4,6)]
  | 11 => [(1,9), (1,8), (2,8), (3,8), (3,7), (3,6), (4,6)]
  | 12 => [(1,9), (1,8), (2,8), (2,7), (3,7), (4,7), (4,6)]
  | 13 => [(1,9), (1,8), (2,8), (2,7), (3,7), (3,6), (4,6)]

set_option maxHeartbeats 1000000 in
def gaps : List ℕ → List ℕ
  | a::b::xs => (b-a)::gaps (b::xs)
  | _ => []

set_option maxHeartbeats 1000000 in
def ordered : List ℕ → Prop
  | a::b::xs => a ≤ b ∧ ordered (b::xs)
  | _ => True

/- The two separately accounted endpoint pairs are omitted here. The
additional outer and inner pairs have counts a and E − Z − 1, respectively. -/
set_option maxHeartbeats 1000000 in
def blocks (k : Fin 14) (a z : ℕ) (p : Phase) : List ((ℕ × ℕ) × ℕ) :=
  ((0,9),a) :: ((pairs k).zip (gaps (marks k z p)) ++ [((4,5),p.e-z-1)])

set_option maxHeartbeats 1000000 in
def clause (k : Fin 14) : ℕ → Phase → Phase → Prop := match k with
  | 0 => CutCycle.chart0
  | 1 => CutCycle.chart1
  | 2 => CutCycle.chart2
  | 3 => CutCycle.chart3
  | 4 => CutCycle.chart4
  | 5 => CutCycle.chart5
  | 6 => CutCycle.chart6
  | 7 => CutCycle.chart7
  | 8 => CutCycle.chart8
  | 9 => CutCycle.chart9
  | 10 => CutCycle.chart10
  | 11 => CutCycle.chart11
  | 12 => CutCycle.chart12
  | 13 => CutCycle.chart13

set_option maxHeartbeats 1000000 in
theorem chart_of_clause {k : Fin 14} {z : ℕ} {p q : Phase} (h : clause k z p q) :
    Chart z p q := by
  fin_cases k <;> unfold Chart <;> simp only [clause] at h <;> tauto

/- Merge the two sorted lists by comparing only their current first ranks. -/
set_option maxHeartbeats 1000000 in
theorem cover (z : ℕ) (p : Phase) : ∃ k : Fin 14, ordered (marks k z p) := by
  by_cases h1 : p.b ≤ z
  · by_cases h2 : p.b+p.c ≤ z
    · by_cases h3 : p.b+p.c+p.d ≤ z
      · exact ⟨0, by simp [marks,ordered] <;> omega⟩
      · by_cases h4 : p.b+p.c+p.d ≤ p.b+z
        · exact ⟨1, by simp [marks,ordered] <;> omega⟩
        · by_cases h5 : p.b+p.c+p.d ≤ p.b+p.c+z
          · exact ⟨2, by simp [marks,ordered] <;> omega⟩
          · exact ⟨3, by simp [marks,ordered] <;> omega⟩
    · by_cases h3 : p.b+p.c ≤ p.b+z
      · by_cases h4 : p.b+p.c+p.d ≤ p.b+z
        · exact ⟨4, by simp [marks,ordered] <;> omega⟩
        · by_cases h5 : p.b+p.c+p.d ≤ p.b+p.c+z
          · exact ⟨5, by simp [marks,ordered] <;> omega⟩
          · exact ⟨6, by simp [marks,ordered] <;> omega⟩
      · by_cases h4 : p.b+p.c+p.d ≤ p.b+p.c+z
        · exact ⟨7, by simp [marks,ordered] <;> omega⟩
        · exact ⟨8, by simp [marks,ordered] <;> omega⟩
  · by_cases h2 : p.b+p.c ≤ p.b+z
    · by_cases h3 : p.b+p.c+p.d ≤ p.b+z
      · exact ⟨9, by simp [marks,ordered] <;> omega⟩
      · by_cases h4 : p.b+p.c+p.d ≤ p.b+p.c+z
        · exact ⟨10, by simp [marks,ordered] <;> omega⟩
        · exact ⟨11, by simp [marks,ordered] <;> omega⟩
    · by_cases h3 : p.b+p.c+p.d ≤ p.b+p.c+z
      · exact ⟨12, by simp [marks,ordered] <;> omega⟩
      · exact ⟨13, by simp [marks,ordered] <;> omega⟩

end BoundaryData

end

section

/-! Transfer the fourteen sorted rank orders to literal Kaprekar subtraction.
For each order, the multiplicities are consecutive differences of the eight
ranks. The outer pair has a further a copies and the inner pair a further
E − Z − 1. The order inequalities certify each natural subtraction. -/
open BlockWord BoundaryData CutCycle
open private KaprekarHistogram.step from OMAReductions.R_oeis_a164735_R1
namespace BoundaryTransfer

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 1800 in
private theorem layout (k : Fin 14) (a z : ℕ) (p : Phase) :
    (∀ b∈blocks k a z p, bounded b.1) ∧
    (blocks k a z p).Pairwise (fun b c => nested b.1 c.1) := by
  fin_cases k <;> simp [blocks,pairs,marks,gaps,bounded,nested,List.pairwise_cons]

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 1800 in
private theorem input (k : Fin 14) (a z : ℕ) (p : Phase)
    (he : z<p.e) (hr : ordered (marks k z p)) :
    src (blocks k a z p) z = histogram (a+1) z p := by
  funext j
  fin_cases k <;> simp [ordered,marks] at hr <;> fin_cases j <;>
    simp [src,blocks,pairs,marks,gaps,tally,histogram,List.count_replicate] <;> omega

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 1800 in
private theorem output (k : Fin 14) (a z : ℕ) (p : Phase)
    (he : z<p.e) (hr : ordered (marks k z p)) :
    clause k z p (readPhase (dst (blocks k a z p) z)) := by
  fin_cases k <;> simp [ordered,marks] at hr <;>
    simp [clause,CutCycle.chart0,CutCycle.chart1,CutCycle.chart2,CutCycle.chart3,
      CutCycle.chart4,CutCycle.chart5,CutCycle.chart6,CutCycle.chart7,CutCycle.chart8,
      CutCycle.chart9,CutCycle.chart10,CutCycle.chart11,CutCycle.chart12,CutCycle.chart13,
      readPhase,dst,blocks,pairs,marks,gaps,tally,negDigit,posDigit,List.count_replicate] <;> omega

/- For every positive outer multiplicity and E>Z, at least one of the
fourteen certified affine charts describes the actual next phase. -/
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 1800 in
theorem actual (a z : ℕ) (p : Phase) (he : z<p.e) :
    Chart z p (readPhase (KaprekarHistogram.step (histogram (a+1) z p))) := by
  obtain ⟨k,hr⟩ := cover z p
  obtain ⟨hb,ho⟩ := layout k a z p
  rw [← input k a z p he hr, step_eq _ _ hb ho]
  exact chart_of_clause (output k a z p he hr)

end BoundaryTransfer

end

section

/-! The selected positive-surplus branch, stated directly for the official
predicate. The family was constructed and counted by Kauers and Koutschan.
Mapika's integer-polyhedron calculation gave the prior all-width classification. -/
open BalancedFamily BlockWord CutCycle
open private KaprekarHistogram.HistPoint KaprekarHistogram.step KaprekarCycles.matching
  from OMAReductions.R_oeis_a164735_R1
namespace Classified

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 1800 in
private theorem edge {z : ℕ} {h : Histogram} (balanced : KaprekarCycles.matching h)
    (a : 0 < h 0) (hz : h 9 = h 0+z) (he : z < h 4) :
    Chart z (readPhase h) (readPhase (KaprekarHistogram.step h)) := by
  have form : histogram ((h 0-1)+1) z (readPhase h) = h := by
    obtain ⟨b,c,d,e⟩ := balanced
    have ha : h 0-1+1 = h 0 := by omega
    funext j
    fin_cases j <;> simp [histogram,readPhase,ha] <;> omega
  have result := BoundaryTransfer.actual (h 0-1) z (readPhase h) he
  rwa [form] at result

/- Nonnegative family parameters for every returning phase in the branch. -/
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 1800 in
theorem parameters {n : ℕ} {h : Histogram} (live : KaprekarHistogram.HistPoint n h)
    (two : 2≤h 0) (outer : h 0≤h 9) : ∃ a b c d e z, row a b c d e z = h := by
  let z := h 9 - h 0
  have hz : h 9 = h 0 + z := by dsimp [z]; omega
  obtain ⟨t1,t2,n1,n2,hb,b1,b2,ep,eq,er⟩ := DirectCycle.of_live live two hz
  have c0 := edge hb (by omega) hz ep
  have c1 := edge b1 (by omega) (by rw [n1,t1,hz]) eq
  have c2 := edge b2 (by omega) (by rw [n2,t2,hz]) er
  rw [live.1] at c2
  obtain ⟨b,c,d⟩ := CutCycle.chamber (p:=readPhase h) ep eq er c0 c1 c2
  change z < h 1 at b
  change z < h 2 at c
  change z ≤ h 3 at d
  obtain ⟨mb,mc,md,me⟩ := hb
  refine ⟨h 0-1,h 1-z-1,h 2-z-1,h 3-z,h 4-z-1,z,?_⟩
  funext j
  fin_cases j <;> simp [row] <;> omega

/- A direct two-way membership test for the selected branch. The final
equality identifies the width of the actual decimal numbers in the cycle. -/
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 1800 in
theorem at_width {n : ℕ} {h : Histogram} (balanced : KaprekarCycles.matching h)
    (two : 2 ≤ h 0) (outer : h 0 ≤ h 9) :
    KaprekarHistogram.HistPoint n h ↔
      let z := h 9-h 0
      z < h 1 ∧ z < h 2 ∧ z ≤ h 3 ∧ z < h 4 ∧ ¬(h 1 = h 2 ∧ h 2 = h 4) ∧
        n = 2*(h 0+h 1+h 2+h 3+h 4)+z := by
  constructor
  · intro live
    obtain ⟨a,b,c,d,e,z,eq⟩ := parameters live two outer
    subst h
    change KaprekarHistogram.HistPoint n (row a b c d e z) at live
    have wn := (BalancedFamily.rotate a b c d e z).2.symm.trans live.2.2.2.1
    have neq : ¬(b=c ∧ c=e) := fun t => live.2.1 ((fixed_iff a b c d e z).mpr t)
    unfold width at wn
    simp [row] <;> omega
  · let z := h 9-h 0
    rintro ⟨b,c,d,e,nd,nw⟩
    change z<h 1 at b
    change z<h 2 at c
    change z≤h 3 at d
    change z<h 4 at e
    change n = 2*(h 0+h 1+h 2+h 3+h 4)+z at nw
    have hz : h 9=h 0+z := by dsimp [z]; omega
    obtain ⟨mb,mc,md,me⟩ := balanced
    have shape : row (h 0-1) (h 1-z-1) (h 2-z-1) (h 3-z) (h 4-z-1) z = h := by
      funext j
      fin_cases j <;> simp [row] <;> omega
    have w : width (h 0-1) (h 1-z-1) (h 2-z-1) (h 3-z) (h 4-z-1) z = n := by
      unfold width; omega
    have neq : ¬(h 1-z-1 = h 2-z-1 ∧ h 2-z-1 = h 4-z-1) := by omega
    simpa only [shape,w] using
      (live_iff (h 0-1) (h 1-z-1) (h 2-z-1) (h 3-z) (h 4-z-1) z).mpr neq

end Classified

end

section

/-! Finite weighted compositions, with exactly the recurrence registered by Mapika. -/
namespace WeightedCounts


abbrev Tuple : List ℕ → Type
  | [] => Unit
  | _ :: ds => ℕ × Tuple ds

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
instance tupleDec (ds : List ℕ) : DecidableEq (Tuple ds) := by
  induction ds with
  | nil => exact inferInstanceAs (DecidableEq Unit)
  | cons w ws ih => exact inferInstanceAs (DecidableEq (ℕ × Tuple ws))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
def cost : (ds : List ℕ) → Tuple ds → ℕ
  | [], _ => 0
  | d::ds, x => d * x.1 + cost ds x.2

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
private def withHead {ds : List ℕ} (i : ℕ) : Tuple ds ↪ ℕ × Tuple ds :=
  ⟨Prod.mk i, fun _ _ h => (Prod.mk.inj h).2⟩

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
def tab : (ds : List ℕ) → ℕ → Finset (Tuple ds)
  | [], m => if m = 0 then {()} else ∅
  | d::ds, m => (Finset.range (m+1)).biUnion (fun i =>
    if d ∣ i then (tab ds (m-i)).map (withHead (i/d)) else ∅)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
def ways (ds : List ℕ) : ℕ → ℕ :=
  ds.foldr (fun d next m => ∑ i ∈ Finset.range (m+1), if d ∣ i then next (m-i) else 0)
    (fun m => if m=0 then 1 else 0)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
private theorem disjointRows (d m : ℕ) (ds : List ℕ) :
    (↑(Finset.range (m+1)) : Set ℕ).PairwiseDisjoint (fun i =>
       if d ∣ i then (tab ds (m-i)).map (withHead (i/d)) else ∅) := by
  intro i _ j _ ne
  apply Finset.disjoint_left.mpr
  intro x hx hy
  dsimp only at hx hy
  split_ifs at hx hy with hi hj <;> simp_all only [Finset.notMem_empty,Finset.mem_map]
  obtain ⟨p,_,rfl⟩ := hx
  obtain ⟨q,_,e⟩ := hy
  have h := congrArg Prod.fst e
  change j/d = i/d at h
  exact ne (by simpa only [Nat.div_mul_cancel hi,Nat.div_mul_cancel hj] using congrArg (· * d) h.symm)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
theorem card_tab (ds : List ℕ) (m : ℕ) : (tab ds m).card = ways ds m := by
  induction ds generalizing m with
  | nil => by_cases h : m = 0 <;> simp [tab,ways,h] <;> exact Finset.card_singleton _
  | cons d ds ih =>
    erw [tab, Finset.card_biUnion (disjointRows d m ds)]
    change _ = ∑ i ∈ Finset.range (m+1), if d ∣ i then ways ds (m-i) else 0
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp [ih]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
theorem mem_tab (ds : List ℕ) (pos : ∀ d ∈ ds, 0 < d) (m : ℕ) (x : Tuple ds) :
    x ∈ tab ds m ↔ cost ds x = m := by
  induction ds generalizing m with
  | nil =>
    change x ∈ (if m=0 then ({()} : Finset Unit) else ∅) ↔ 0=m
    cases x
    split_ifs with h <;> simp_all [eq_comm] <;> first | exact Finset.mem_singleton_self _ | exact Finset.notMem_empty _
  | cons d ds ih =>
    have hd : 0 < d := pos d (by simp)
    have positive : ∀ k ∈ ds, 0 < k := fun k hk => pos k (by simp [hk])
    obtain ⟨k,y⟩ := x
    change _ ↔ d*k + cost ds y = m
    erw [tab,Finset.mem_biUnion]
    constructor
    · rintro ⟨i,hi,sub⟩
      split_ifs at sub with h
      · obtain ⟨t,ht,e⟩ := Finset.mem_map.mp sub
        change (i/d,t) = (k,y) at e
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        rw [Nat.mul_comm,Nat.div_mul_cancel h,(ih positive (m-i) t).mp ht]
        simp only [Finset.mem_range] at hi
        omega
      · simp at sub
    · intro h
      refine ⟨d*k,Finset.mem_range.mpr (by omega),?_⟩
      rw [if_pos (dvd_mul_right d k)]
      apply Finset.mem_map.mpr
      refine ⟨y,(ih positive _ y).mpr (by omega),?_⟩
      change ((d*k)/d,y) = (k,y)
      rw [Nat.mul_div_cancel_left _ hd]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
def shifted (ds : List ℕ) (n : ℕ) : Finset (Tuple ds) :=
  if 8 ≤ n then tab ds (n-8) else ∅

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
theorem mem_shifted (ds : List ℕ) (pos : ∀ d ∈ ds, 0<d) (n : ℕ) (x : Tuple ds) :
    x ∈ shifted ds n ↔ 8 + cost ds x = n := by
  unfold shifted
  split_ifs with h
  · rw [mem_tab ds pos]; omega
  · simp only [Finset.notMem_empty, false_iff]; omega

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
theorem card_shifted (ds : List ℕ) (n : ℕ) :
    (shifted ds n).card = if 8≤n then ways ds (n-8) else 0 := by
  unfold shifted
  split_ifs <;> simp [card_tab]

end WeightedCounts

end

section

/-! Counting the balanced family of Kauers and Koutschan with the exact two
weighted counts in Mapika's registered H1. The only remaining mathematical
hypothesis is necessity of the digit-count inequalities. -/
open OMA.S_oeis_a164735 KaprekarHistogram BalancedFamily WeightedCounts
open private KaprekarHistogram.HistPoint KaprekarHistogram.inDomain KaprekarHistogram.pointEquiv
  KaprekarHistogram.out KaprekarCycles.matching from OMAReductions.R_oeis_a164735_R1
namespace BalancedCount


abbrev Full := Tuple [9,2,2,2,2,2]
abbrev Short := Tuple [9,2,2,6]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
def encode : Full → Histogram
  | (z,a,d,b,c,e,_) => row a b c d e z
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
def diag : Full → Prop
  | (_,_,_,b,c,e,_) => b=c ∧ c=e
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
private def inflate : Short ↪ Full :=
  ⟨fun (z,a,d,t,_) => (z,a,d,t,t,t,()),by
    rintro ⟨z,a,d,t,⟨⟩⟩ ⟨z',a',d',t',⟨⟩⟩ eq
    simpa using eq⟩
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
private theorem injective : Function.Injective encode := by
  rintro ⟨z,a,d,b,c,e,⟨⟩⟩ ⟨z',a',d',b',c',e',⟨⟩⟩ eq
  have h0 := congrFun eq 0
  have h9 := congrFun eq 9
  have h1 := congrFun eq 1
  have h2 := congrFun eq 2
  have h3 := congrFun eq 3
  have h4 := congrFun eq 4
  simp [encode,row] at h0 h9 h1 h2 h3 h4
  simp only [Prod.mk.injEq, and_true, true_and]
  omega

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
private def W (ds : List ℕ) (n : ℕ) := if 8≤n then ways ds (n-8) else 0

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
private theorem full_mem (n : ℕ) (z a d b c e : ℕ) :
    (z,a,d,b,c,e,()) ∈ shifted [9,2,2,2,2,2] n ↔ width a b c d e z = n := by
  rw [mem_shifted _ (by decide)]
  simp [cost,width] <;> omega

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
private theorem short_mem (n : ℕ) (z a d t : ℕ) :
    (z,a,d,t,()) ∈ shifted [9,2,2,6] n ↔ width a t t d t z = n := by
  rw [mem_shifted _ (by decide)]
  simp [cost,width] <;> omega

open scoped Classical in
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
private noncomputable def good (n : ℕ) : Finset Full :=
  (shifted [9,2,2,2,2,2] n).filter (fun p => ¬ diag p)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
private theorem good_mem (n z a d b c e : ℕ) :
    (z,a,d,b,c,e,()) ∈ good n ↔ width a b c d e z = n ∧ ¬(b=c ∧ c=e) := by
  classical
  rw [good,Finset.mem_filter,full_mem]
  rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
private theorem count (n : ℕ) : (good n).card + W [9,2,2,6] n = W [9,2,2,2,2,2] n := by
  classical
  have eq : (shifted [9,2,2,2,2,2] n).filter diag = (shifted [9,2,2,6] n).map inflate := by
    ext ⟨z,a,d,b,c,e,⟨⟩⟩
    rw [Finset.mem_filter,full_mem,Finset.mem_map]
    constructor
    · rintro ⟨hw,h⟩
      change b=c ∧ c=e at h
      obtain ⟨hbc,hce⟩ := h
      subst c; subst e
      exact ⟨(z,a,d,b,()),(short_mem ..).mpr hw,rfl⟩
    · rintro ⟨⟨u,v,w,t,⟨⟩⟩,hin,he⟩
      change (u,v,w,t,t,t,()) = (z,a,d,b,c,e,()) at he
      obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,_⟩ := (by simpa only [Prod.mk.injEq] using he :
        u=z ∧ v=a ∧ w=d ∧ t=b ∧ t=c ∧ t=e ∧ ()=())
      exact ⟨(short_mem ..).mp hin,⟨rfl,rfl⟩⟩
  have h := Finset.card_filter_add_card_filter_not (s:=shifted [9,2,2,2,2,2] n) diag
  rw [eq,Finset.card_map,card_shifted,card_shifted] at h
  change W [9,2,2,6] n + (good n).card = W [9,2,2,2,2,2] n at h
  omega

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
def accepted (n : ℕ) (h : Histogram) := KaprekarHistogram.inDomain h ∧
  KaprekarHistogram.HistPoint n h ∧ KaprekarCycles.matching h
abbrev State (n : ℕ) := {h // accepted n h}

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
private instance (n : ℕ) : Finite (State n) := by
  let f (x : State n) := (KaprekarHistogram.pointEquiv n KaprekarCycles.matching).symm ⟨x.val,x.property.2⟩
  apply Finite.of_injective f
  intro x y eq
  have h := (KaprekarHistogram.pointEquiv n KaprekarCycles.matching).symm.injective eq
  exact Subtype.ext (congrArg (fun t : {u // KaprekarHistogram.HistPoint n u ∧ KaprekarCycles.matching u} => t.val) h)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
private theorem realizes (n : ℕ) (p : Full) (hp : p ∈ good n) : accepted n (encode p) := by
  obtain ⟨z,a,d,b,c,e,⟨⟩⟩ := p
  obtain ⟨hw,hn⟩ := (good_mem ..).mp hp
  subst n
  have live := (live_iff a b c d e z).mpr hn
  exact ⟨raw_inDomain live,live,by simp [encode,row,KaprekarCycles.matching]⟩

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
private def realize (n : ℕ) (p : ↥(good n)) : State n := ⟨encode p.val,realizes n p.val p.property⟩
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
private theorem realize_inj (n : ℕ) : Function.Injective (realize n) :=
  fun _ _ h => Subtype.ext (injective (congrArg Subtype.val h))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
theorem lower_bound (n : ℕ) :
    W [9,2,2,2,2,2] n ≤ Nat.card (State n) + W [9,2,2,6] n := by
  have h := Nat.card_le_card_of_injective (realize n) (realize_inj n)
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at h
  have e := count n
  omega

/- Every live balanced phase has the proposed form, with no width bound. -/
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
def Exhaustion := ∀ n h, KaprekarHistogram.HistPoint n h → KaprekarCycles.matching h →
  ∃ p, encode p = h

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
theorem h1_iff_exhaustion : OMA.R_oeis_a164735_R1.H1 ↔ Exhaustion := by
  constructor
  · intro target n h live bal
    have e := target n
    change Nat.card (State n) + W [9,2,2,6] n = W [9,2,2,2,2,2] n at e
    have hc := count n
    have le : Nat.card (State n) ≤ Nat.card ↥(good n) := by
      rw [Nat.card_eq_fintype_card (α:=↥(good n)),Fintype.card_coe]; omega
    have bij := (realize_inj n).bijective_of_nat_card_le le
    obtain ⟨p,hp⟩ := bij.2 ⟨h,raw_inDomain live,live,bal⟩
    exact ⟨p.val,congrArg Subtype.val hp⟩
  · intro allRows n
    change Nat.card (State n) + W [9,2,2,6] n = W [9,2,2,2,2,2] n
    have surj : Function.Surjective (realize n) := by
      rintro ⟨h,_,hl,hb⟩
      obtain ⟨⟨z,a,d,b,c,e,⟨⟩⟩,rfl⟩ := allRows n h hl hb
      have hw := (rotate a b c d e z).2.symm.trans hl.2.2.2.1
      have hn := (live_iff a b c d e z).mp (hw.symm ▸ hl)
      exact ⟨⟨_,(good_mem ..).mpr ⟨hw,hn⟩⟩,rfl⟩
    rw [← Nat.card_eq_of_bijective _ ⟨realize_inj n,surj⟩,Nat.card_eq_fintype_card,Fintype.card_coe]
    exact count n

end BalancedCount

end

section

/-! Use the checked family enumeration to express the exact registered
count with a single remaining necessity condition. -/
open BalancedFamily BalancedCount
open private KaprekarHistogram.HistPoint KaprekarCycles.matching
  from OMAReductions.R_oeis_a164735_R1
namespace RegisteredCount

/- Outstanding case on the public count, including zero and one zero digit. -/
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
def Small := ∀ n h, KaprekarHistogram.HistPoint n h → KaprekarCycles.matching h →
  h 0 ≤ 1 → ∃ p, encode p = h

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
private theorem encode_large {n : ℕ} {h : Histogram}
    (live : KaprekarHistogram.HistPoint n h) (two : 2 ≤ h 0) (outer : h 0 ≤ h 9) :
    ∃ p, encode p = h := by
  obtain ⟨a,b,c,d,e,z,form⟩ := Classified.parameters live two outer
  exact ⟨(z,a,d,b,c,e,()),form⟩

/- The selected positive-surplus statement, with the original quantifiers. -/
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
theorem positive : ∀ n h, KaprekarHistogram.HistPoint n h → KaprekarCycles.matching h →
    2 ≤ h 0 → h 0 < h 9 → ∃ p, encode p = h := by
  intro n h live _ two more
  exact encode_large live two more.le

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1800 in
theorem h1_iff_small : OMA.R_oeis_a164735_R1.H1 ↔ Small := by
  rw [BalancedCount.h1_iff_exhaustion]
  constructor
  · exact fun family n h live bal _ => family n h live bal
  · intro small n h live bal
    by_cases few : h 0 ≤ 1
    · exact small n h live bal few
    · exact encode_large live (by omega) (BalancedGate.surplus_nonnegative live bal)

end RegisteredCount

end
end

section
/-! Arbitrary run-length decimal subtraction. Ported from the A164734 run
words and Math Agent 1's two-parameter certificate to Mapika's merged A164735
subtraction. The kernel checks the procedure against the registered digit word. -/
open OMA.S_oeis_a164735 KaprekarHistogram
open private KaprekarHistogram.hist KaprekarHistogram.ascWord KaprekarHistogram.Lo
  KaprekarHistogram.Hi KaprekarHistogram.gap KaprekarHistogram.Legal
  KaprekarHistogram.outWord KaprekarHistogram.base KaprekarHistogram.correction
  KaprekarHistogram.atDigit from OMAReductions.R_oeis_a164735_R1
namespace SmallWords.Runs
abbrev Runs := List (ℕ × ℕ)

def expand : Runs → List ℕ
  | [] => []
  | (d, n) :: r => List.replicate n d ++ expand r

theorem expand_append (a b : Runs) : expand (a ++ b) = expand a ++ expand b := by
  induction a with
  | nil => simp [expand]
  | cons v t ih => simp [expand, ih, List.append_assoc]

theorem expand_reverse (a : Runs) : expand a.reverse = (expand a).reverse := by
  induction a with
  | nil => rfl
  | cons v t ih => simp [List.reverse_cons, expand_append, expand, ih]

theorem mem_expand {d : ℕ} {a : Runs} (h : d ∈ expand a) :
    ∃ v ∈ a, v.1 = d := by
  induction a with
  | nil => simp [expand] at h
  | cons v t ih =>
    rcases List.mem_append.mp h with h | h
    · exact ⟨v, .head _, (List.mem_replicate.mp h).2.symm⟩
    · obtain ⟨w, hw, rfl⟩ := ih h
      exact ⟨w, .tail _ hw, rfl⟩

theorem sorted_expand (r : Runs) (h : r.Pairwise (fun a b => a.1 ≤ b.1)) :
    (expand r).Pairwise (· ≤ ·) := by
  induction r with
  | nil => simp [expand]
  | cons v t ih =>
    have ⟨hv, ht⟩ := List.pairwise_cons.mp h
    apply List.pairwise_append.mpr
    refine ⟨by simp, ih ht, ?_⟩
    intro a ha b hb
    obtain ⟨w, hw, he⟩ := mem_expand hb
    exact (List.mem_replicate.mp ha).2 ▸ he ▸ hv w hw

theorem count_expand (d : ℕ) (r : Runs) :
    (expand r).count d = (r.map fun v => if v.1 = d then v.2 else 0).sum := by
  induction r with
  | nil => simp [expand]
  | cons v r ih =>
    simp only [expand, List.count_append, List.count_replicate, beq_iff_eq, List.map_cons, List.sum_cons, ih]


end SmallWords.Runs
namespace SmallWords

abbrev Pair := ℕ × ℕ
abbrev good (p : Pair) := p.1 < p.2 ∧ p.2 < 10
abbrev observed := KaprekarHistogram.hist
abbrev gap := KaprekarHistogram.gap
set_option maxHeartbeats 1200000 in
def comp (p : Pair) := 9-gap p
set_option maxHeartbeats 1200000 in
def hit (i d : ℕ) : ℕ := if i=d then 1 else 0
abbrev input (ps : List Pair) (m k : ℕ) := KaprekarHistogram.ascWord ps k m
abbrev Block := Pair × ℕ
set_option maxHeartbeats 1200000 in
def pairs (bs : List Block) : List Pair := bs.flatMap fun b => List.replicate b.2 b.1
set_option maxHeartbeats 1200000 in
def labels (bs : List Block) (f : Pair → ℕ) : SmallWords.Runs.Runs :=
  bs.map fun b => (f b.1,b.2)
set_option maxHeartbeats 1200000 in
def total (bs : List Block) (f : Pair → ℕ) (d : ℕ) : ℕ :=
  (bs.map fun b => if f b.1=d then b.2 else 0).sum

set_option maxHeartbeats 1200000 in
theorem map_pairs (bs : List Block) (f : Pair → ℕ) :
    (pairs bs).map f = SmallWords.Runs.expand (labels bs f) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [pairs,labels,SmallWords.Runs.expand] at ih ⊢; exact ih

set_option maxHeartbeats 1200000 in
theorem count_pairs (bs : List Block) (f : Pair → ℕ) (d : ℕ) :
    ((pairs bs).map f).count d = total bs f d := by
  rw [map_pairs, SmallWords.Runs.count_expand]
  simp [labels,total,Function.comp_def]

set_option maxHeartbeats 1200000 in
theorem reverse_pairs (bs : List Block) : (pairs bs).reverse = pairs bs.reverse := by
  induction bs with
  | nil => rfl
  | cons b t ih => simp [pairs, List.reverse_cons] at ih ⊢; exact ih

set_option maxHeartbeats 1200000 in
theorem first_pairs {bs : List Block} {p : Pair} {n : ℕ} (h : bs.head?=some (p,n))
    (hn : 0<n) : ∃ t, pairs bs=p::t := by
  cases bs with
  | nil => simp at h
  | cons b bs =>
    have hb : b=(p,n) := Option.some.inj h
    subst b
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    exact ⟨List.replicate k p ++ pairs bs,by simp [pairs,List.replicate_succ]⟩

set_option maxHeartbeats 1200000 in
def src (bs : List Block) (m k : ℕ) : SmallWords.Runs.Runs :=
  labels bs Prod.fst ++ [(m,k)] ++ labels bs.reverse Prod.snd

set_option maxHeartbeats 1200000 in
theorem input_src (bs : List Block) (m k : ℕ) :
    input (pairs bs) m k = SmallWords.Runs.expand (src bs m k) := by
  simp [src,input,KaprekarHistogram.ascWord,KaprekarHistogram.Lo,KaprekarHistogram.Hi,SmallWords.Runs.expand_append,SmallWords.Runs.expand,reverse_pairs,map_pairs,List.append_assoc]

set_option maxHeartbeats 1200000 in
theorem scalar_step {x : ℕ} {bs : List Block} {p r : Pair} {np nr m k : ℕ}
    (first : bs.head?=some (p,np)) (last : bs.reverse.head?=some (r,nr))
    (hfp : 0<np) (hlp : 0<nr) (hm : m<10)
    (bounds : ∀ b∈bs, good b.1)
    (sorted : (src bs m k).Pairwise (fun a b => a.1≤b.1))
    (width : (Nat.digits 10 (kaprekar x)).length = (Nat.digits 10 x).length)
    (hin : ∀ d : Fin 10, observed x d =
      total bs Prod.fst d + total bs Prod.snd d + (if m=d.val then k else 0)) :
    ∀ d : Fin 10, observed (kaprekar x) d + hit (comp p) d + hit (gap r) d =
      total bs gap d + total bs comp d + (if 9=d.val then k else 0) +
      hit (10-gap p) d + hit (gap r-1) d := by
  let P := pairs bs
  obtain ⟨ps,hps⟩ := first_pairs first hfp
  obtain ⟨t,ht⟩ := first_pairs last hlp
  have hr : P.reverse=r::t := (reverse_pairs bs).trans ht
  have hg : ∀ q∈P, good q := by
    intro q h
    obtain ⟨b,hb,hq⟩ := List.mem_flatMap.mp h
    exact (List.mem_replicate.mp hq).2 ▸ bounds b hb
  have digitbound : ∀ d∈input P m k, d<10 := by
    intro d hd
    simp only [input,KaprekarHistogram.ascWord,KaprekarHistogram.Lo,KaprekarHistogram.Hi,List.mem_append,List.mem_map,List.mem_replicate,List.mem_reverse] at hd
    rcases hd with ⟨q,hq,rfl⟩ | ⟨_,rfl⟩ | ⟨q,hq,rfl⟩
    · exact (hg q hq).1.trans (hg q hq).2
    · exact hm
    · exact (hg q hq).2
  have hperm : (Nat.digits 10 x).Perm (input P m k) := by
    apply List.perm_iff_count.mpr
    intro d
    by_cases hd : d<10
    · have hh := hin ⟨d,hd⟩
      simpa only [observed,KaprekarHistogram.hist,input,KaprekarHistogram.ascWord,KaprekarHistogram.Lo,KaprekarHistogram.Hi,List.count_append, List.map_reverse, List.count_reverse,
        List.count_replicate, beq_iff_eq, P, count_pairs, add_assoc, add_left_comm, add_comm] using hh
    · rw [List.count_eq_zero_of_not_mem (fun h => hd (Nat.digits_lt_base (by decide) h)),
          List.count_eq_zero_of_not_mem (fun h => hd (digitbound _ h))]
  have hpairs : (input P m k).Pairwise (· ≤ ·) := by
    rw [show P=pairs bs from rfl, input_src]
    exact SmallWords.Runs.sorted_expand _ sorted
  have heq := ((List.perm_insertionSort (· ≤ ·) (Nat.digits 10 x)).trans hperm).eq_of_pairwise'
    (List.pairwise_insertionSort _ _) hpairs

  change P = p :: ps at hps
  change _ = KaprekarHistogram.ascWord P k m at heq
  have hn : P ≠ [] := by simp [hps]
  have head : P.head hn = p := by simp [hps]
  have last : P.getLast hn = r := by
    have h : P.reverse.head (by simpa using hn) = r := by simp [hr]
    simpa using h
  have cap := kaprekar_column_word x P k m hg hn hm heq
  obtain ⟨len,bounds'⟩ := outWord_digits P k m hg hn hm
  have hw : Nat.digits 10 (kaprekar x) = KaprekarHistogram.outWord P k := by
    apply Nat.ofDigits_inj_of_len_eq (by decide : 1<10) _ _ _ _
    · rw [width,len,←heq,List.length_insertionSort]
    · exact fun d hd => Nat.digits_lt_base (by decide) hd
    · exact bounds'
    · simpa only [Nat.ofDigits_digits] using cap
  intro d
  have form := word_histogram P k d.val hn
  rw [head,last] at form
  change (Nat.digits 10 (kaprekar x)).count d.val + _ + _ = _
  rw [hw]
  change ((KaprekarHistogram.outWord P k).count d.val : ℤ) =
    ((P.map gap).count d.val : ℤ) + ((P.map comp).count d.val : ℤ) +
    (if d.val=9 then (k:ℤ) else 0) + _ at form
  rw [show P=pairs bs from rfl,count_pairs,count_pairs] at form
  have hitCast (i : ℕ) : (hit i d.val : ℤ) = KaprekarHistogram.atDigit d.val i := by
    by_cases h : i=d.val <;> simp [hit,KaprekarHistogram.atDigit,h]
  have midCast : ((if 9=d.val then k else 0 : ℕ) : ℤ) = (if d.val=9 then (k:ℤ) else 0) := by
    by_cases h : d.val=9 <;> simp [h,Ne.symm]
  apply Int.ofNat_inj.mp
  simp only [Nat.cast_add,hitCast,midCast]
  simp only [KaprekarHistogram.correction] at form
  dsimp only [P,comp,gap] at form ⊢
  omega

end SmallWords
end

section
/-! The two-parameter program and orthant splits adapt Math Agent 1's affine
replay for A164736 to the registered period-three map. -/
namespace SmallPlane
open SmallWords OMA.S_oeis_a164735
open private KaprekarHistogram.hist KaprekarHistogram.HistPoint KaprekarHistogram.step
  KaprekarHistogram.point_backward KaprekarHistogram.preceding from OMAReductions.R_oeis_a164735_R1
structure A where
  c : ℕ
  s : ℕ
  t : ℕ
  deriving DecidableEq, Repr, Inhabited

def lit (n : ℕ) : A := ⟨n,0,0⟩
def plus (a b : A) : A := ⟨a.c+b.c,a.s+b.s,a.t+b.t⟩
def minus (a b : A) : A := ⟨a.c-b.c,a.s-b.s,a.t-b.t⟩
def ev (u v : ℕ) (a : A) := a.c + a.s*u + a.t*v
@[simp] theorem ev_lit (u v n : ℕ) : ev u v (lit n)=n := by simp [ev,lit]
@[simp] theorem ev_plus (u v : ℕ) (a b : A) : ev u v (plus a b)=ev u v a+ev u v b := by
  simp only [plus, ev,Nat.add_mul]; omega
theorem ev_pos {a : A} {u v : ℕ} (h : 0<a.c) : 0<ev u v a := by simp [ev]; omega

abbrev Row := List A
def pick (h : Row) (d : ℕ) := h[d]?.getD (lit 0)
def represents (x u v : ℕ) (h : Row) := ∀ d : Fin 10, observed x d = ev u v (pick h d)
abbrev Group := Pair × A
def amount (bs : List Group) (f : Pair → ℕ) (d : ℕ) : A :=
  bs.foldr (fun b rest => if f b.1=d then plus b.2 rest else rest) (lit 0)
def materialize (bs : List Group) (u v : ℕ) : List Block := bs.map fun b => (b.1,ev u v b.2)
theorem ev_amount (u v : ℕ) (bs : List Group) (f : Pair → ℕ) (d : ℕ) :
    ev u v (amount bs f d)=total (materialize bs u v) f d := by
  induction bs with
  | nil => simp [amount,materialize,total]
  | cons b bs ih =>
    by_cases eq : f b.1=d <;>
      simp [amount,materialize,total,eq] at ih ⊢ <;> exact ih

def token (d i : ℕ) := lit (hit i d)
def center (d i : ℕ) (value : A) := if i=d then value else lit 0
@[simp] theorem ev_center (u v d i : ℕ) (value : A) :
    ev u v (center d i value) = if i=d then ev u v value else 0 := by
  by_cases h : i=d <;> simp [center,h]

def order (bs : List Group) (m : ℕ) : List ℕ :=
  bs.map (fun b => b.1.1) ++ [m] ++ bs.reverse.map (fun b => b.1.2)
structure Plan where
  blocks : List Group
  mid : ℕ
  leftOver : A
  out : Row
  deriving Inhabited
def verified (h : Row) (p : Plan) : Bool :=
  match p.blocks.head?, p.blocks.reverse.head? with
  | some a, some b =>
    decide (0<a.2.c ∧ 0<b.2.c ∧ p.mid<10) &&
    (p.blocks.all fun z => decide (z.1.1 < z.1.2 ∧ z.1.2 < 10)) &&
    decide ((order p.blocks p.mid).Pairwise (· ≤ ·)) &&
    (List.finRange 10).all fun d =>
      let n := d.val
      decide (pick h n =
        plus (plus (amount p.blocks Prod.fst n) (amount p.blocks Prod.snd n)) (center n p.mid p.leftOver)) &&
      decide (plus (plus (pick p.out n) (token n (comp a.1))) (token n (gap b.1)) =
        plus (plus (plus (plus (amount p.blocks gap n) (amount p.blocks comp n)) (center n 9 p.leftOver))
          (token n (10-gap a.1))) (token n (gap b.1-1)))
  | _,_ => false

theorem verified_step {x u v : ℕ} {h : Row} {p : Plan}
    (checked : verified h p=true) (input : represents x u v h)
    (width : (Nat.digits 10 (kaprekar x)).length=(Nat.digits 10 x).length) :
    represents (kaprekar x) u v p.out := by
  unfold verified at checked
  split at checked
  next a b ha hb =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at checked
    obtain ⟨⟨⟨⟨hfa,hlb,hm⟩,hg⟩,hs⟩,he⟩ := checked
    let bs := materialize p.blocks u v
    have hf : bs.head?=some (a.1,ev u v a.2) := by simp [bs,materialize,List.head?_map,ha]
    have hl : bs.reverse.head?=some (b.1,ev u v b.2) := by
      simp [bs,materialize,← List.map_reverse,List.head?_map,hb]
    have bounds : ∀ w∈bs, good w.1 := by
      intro w hw
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
      exact hg z hz
    have hs' : (src bs p.mid (ev u v p.leftOver)).Pairwise (fun a b => a.1 ≤ b.1) := by
      apply (List.pairwise_map (R:=((· ≤ ·) : ℕ → ℕ → Prop)) (f:=Prod.fst)).mp
      simpa [src,bs,materialize,labels,order,List.map_append,List.map_map,
        ← List.map_reverse,Function.comp_def] using hs
    have eqs (d : Fin 10) := he d (List.mem_finRange d)
    have hin d := congrArg (ev u v) (eqs d).1
    have hactual := scalar_step hf hl (ev_pos hfa) (ev_pos hlb) hm bounds hs' width (fun d => by
      rw [input d]
      simpa only [ev_plus,ev_amount,ev_center,bs] using hin d)
    intro d
    have hout := congrArg (ev u v) (eqs d).2
    simp only [ev_plus,ev_amount,ev_center,token,ev_lit] at hout
    have actual := hactual d
    dsimp only [bs] at actual
    omega
  next => contradiction

def coordLE (a b : A) := decide (a.c ≤ b.c ∧ a.s ≤ b.s ∧ a.t ≤ b.t)
def finish (bs : List Group) (m : ℕ) (z : A) : Option Plan := do
  let a ← bs.head?
  let b ← bs.reverse.head?
  let out := (List.range 10).map fun d =>
    let bulk := plus (plus (amount bs gap d) (amount bs comp d)) (center d 9 z)
    let add := plus (token d (10-gap a.1)) (token d (gap b.1-1))
    let drop := plus (token d (comp a.1)) (token d (gap b.1))
    minus (plus bulk add) drop
  return ⟨bs,m,z,out⟩

def scan : ℕ → ℕ → ℕ → Row → List Group → Option Plan
  | 0,_,_,_,_ => none
  | fuel+1,i,j,stock,rev =>
    if i≥j then finish rev.reverse i (pick stock i) else
    let l := pick stock i
    let r := pick stock j
    if l=lit 0 then scan fuel (i+1) j stock rev else
    if r=lit 0 then scan fuel i (j-1) stock rev else
    if coordLE l r then
      scan fuel (i+1) j (stock.set j (minus r l)) (((i,j),l)::rev)
    else if coordLE r l then
      scan fuel i (j-1) (stock.set i (minus l r)) (((i,j),r)::rev)
    else none

def advanceRow (h : Row) : Option Row := do
  let p ← scan 12 0 9 h []
  if verified h p then return p.out else none

theorem next_sound {x u v : ℕ} {h t : Row} (ok : advanceRow h=some t)
    (base : represents x u v h)
    (width : (Nat.digits 10 (kaprekar x)).length=(Nat.digits 10 x).length) :
    represents (kaprekar x) u v t := by
  unfold advanceRow at ok
  cases he : scan 12 0 9 h [] with
  | none => simp [he] at ok
  | some p =>
    cases hv : verified h p with
    | false => simp [he,hv] at ok
    | true =>
      have e : p.out=t := by simpa [he,hv] using ok
      rw [← e]
      exact verified_step hv base width

def smaller (a b : A) : Bool := decide (a.c<b.c ∧ a.s≤b.s ∧ a.t≤b.t)
def different (a b : Row) : Bool := (List.finRange 10).any fun d =>
  smaller (pick a d.val) (pick b d.val) || smaller (pick b d.val) (pick a d.val)
theorem smaller_sound {a b : A} {u v : ℕ} (h : smaller a b=true) : ev u v a < ev u v b := by
  obtain ⟨hc,hs,ht⟩ := of_decide_eq_true h
  exact Nat.add_lt_add_of_lt_of_le (Nat.add_lt_add_of_lt_of_le hc (Nat.mul_le_mul_right u hs))
    (Nat.mul_le_mul_right v ht)
theorem different_sound {x u v : ℕ} {h t : Row} (ok : different h t=true)
    (a : represents x u v h) (b : represents x u v t) : False := by
  obtain ⟨d,_,v'⟩ := List.any_eq_true.mp ok
  have e := (a d).symm.trans (b d)
  simp only [Bool.or_eq_true] at v'
  rcases v' with g|g
  · exact (smaller_sound g).ne e
  · exact (smaller_sound g).ne e.symm

inductive SplitKind | s | t | diagonal
inductive Cover | leaf | fork (how : SplitKind) (left right : Cover)
def left : SplitKind → A → A
  | .s,a => ⟨a.c,0,a.t⟩
  | .t,a => ⟨a.c,a.s,0⟩
  | .diagonal,a => ⟨a.c,a.s+a.t,a.t⟩
def right : SplitKind → A → A
  | .s,a => ⟨a.c+a.s,a.s,a.t⟩
  | .t,a => ⟨a.c+a.t,a.s,a.t⟩
  | .diagonal,a => ⟨a.c+a.s,a.s,a.s+a.t⟩
def covered (check : A → A → Bool) : Cover → A → A → Bool
  | .leaf,a,z => check a z
  | .fork k l r,a,z => covered check l (left k a) (left k z) &&
                        covered check r (right k a) (right k z)

theorem covered_sound {P : ℕ → ℕ → Prop} {check : A → A → Bool}
    (base : ∀ a z, check a z=true → ∀ u v, P (ev u v a) (ev u v z))
    (tree : Cover) (a z : A) (ok : covered check tree a z=true) (u v : ℕ) :
    P (ev u v a) (ev u v z) := by
  induction tree generalizing a z u v with
  | leaf => exact base a z ok u v
  | fork k l r il ir =>
    simp only [covered,Bool.and_eq_true] at ok
    obtain ⟨hl,hr⟩ := ok
    cases k with
    | s =>
      cases u with
      | zero => simpa [left,ev] using il _ _ hl 0 v
      | succ u => simpa [right,ev,Nat.mul_succ,add_assoc,add_left_comm,add_comm] using ir _ _ hr u v
    | t =>
      cases v with
      | zero => simpa [left,ev] using il _ _ hl u 0
      | succ v => simpa [right,ev,Nat.mul_succ,add_assoc,add_left_comm,add_comm] using ir _ _ hr u v
    | diagonal =>
      by_cases h : u≤v
      · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
        simpa [left,ev,Nat.add_mul,Nat.mul_add,add_assoc,add_left_comm,add_comm] using il _ _ hl u d
      · obtain ⟨d,he⟩ := Nat.exists_eq_add_of_le (show v+1≤u by omega)
        subst u
        simpa [right,ev,Nat.add_mul,Nat.mul_add,Nat.mul_succ,add_assoc,add_left_comm,add_comm] using ir _ _ hr d v


def excludes3 (h : Row) : Bool :=
  match advanceRow h with
  | none => false
  | some i => (i == h) || match advanceRow i with
    | none => false
    | some j => (j == h) || match advanceRow j with
      | none => false
      | some k => different k h

theorem excludes3_sound {h : Row} (ok : excludes3 h=true) {x u v : ℕ}
    (hx : represents x u v h) (back : kaprekar (kaprekar (kaprekar x))=x)
    (ne : observed (kaprekar x) ≠ observed x)
    (w0 : (Nat.digits 10 (kaprekar x)).length = (Nat.digits 10 x).length)
    (w1 : (Nat.digits 10 (kaprekar (kaprekar x))).length = (Nat.digits 10 (kaprekar x)).length)
    (w2 : (Nat.digits 10 (kaprekar (kaprekar (kaprekar x)))).length =
      (Nat.digits 10 (kaprekar (kaprekar x))).length) : False := by
  cases e1 : advanceRow h with
  | none => simp [excludes3,e1] at ok
  | some i =>
    have h1 := next_sound e1 hx w0
    by_cases eq : i=h
    · subst i
      exact ne (funext fun d => (h1 d).trans (hx d).symm)
    cases e2 : advanceRow i with
    | none => simp [excludes3,e1,e2,eq] at ok
    | some j =>
      have h2 := next_sound e2 h1 w1
      by_cases eq2 : j=h
      · subst j
        have v : observed (kaprekar (kaprekar x))=observed x := funext fun d => (h2 d).trans (hx d).symm
        have v' := congrArg KaprekarHistogram.step v
        change KaprekarHistogram.step (KaprekarHistogram.hist _) = KaprekarHistogram.step (KaprekarHistogram.hist _) at v'
        simp only [KaprekarHistogram.step_hist,back] at v'
        exact ne v'.symm
      cases e3 : advanceRow j with
      | none => simp [excludes3,e1,e2,e3,eq,eq2] at ok
      | some k =>
        have h3 := next_sound e3 h2 w2
        rw [back] at h3
        exact different_sound (by simpa [excludes3,e1,e2,e3,eq,eq2] using ok) h3 hx

def uniform (g : ℕ) (t k : A) : Row := (List.range 10).map fun d =>
  plus (plus (center d g t) (center d (9-g) t))
      (plus (plus (token d (10-g)) (token d (g-1))) (center d 9 k))

theorem uniform_value (g : ℕ) (t k : A) (u v : ℕ) (d : Fin 10) :
    ev u v (pick (uniform g t k) d.val) =
    (if g=d.val then ev u v t else 0)+(if 9-g=d.val then ev u v t else 0)+
    ((hit (10-g) d.val+hit (g-1) d.val)+(if 9=d.val then ev u v k else 0)) := by
  have hd := d.isLt
  simp [pick,uniform,List.getElem?_eq_getElem,hd,token]

def Single (g t k : ℕ) (d : Fin 10) : ℕ :=
  (if g=d.val then t else 0)+(if 9-g=d.val then t else 0)+
    ((hit (10-g) d.val+hit (g-1) d.val)+(if 9=d.val then k else 0))

theorem exclude_uniform {g : ℕ} (tree : Cover)
    (ok : covered (fun a z => excludes3 (uniform g a z)) tree ⟨0,1,0⟩ ⟨0,0,1⟩=true)
    (n t k : ℕ) : ¬KaprekarHistogram.HistPoint n (Single g t k) := by
  let P := fun t k : ℕ => ¬KaprekarHistogram.HistPoint n (Single g t k)
  have leaf (a z : A) (pass : excludes3 (uniform g a z)=true) (u v : ℕ) :
      P (ev u v a) (ev u v z) := by
    intro live
    obtain ⟨hp,he⟩ := KaprekarHistogram.point_backward live
    generalize hn : KaprekarHistogram.preceding (Single g (ev u v a) (ev u v z))=x at hp he
    obtain ⟨back,notFix,w0,w1,w2⟩ := hp
    change kaprekar (kaprekar (kaprekar x))=x at back
    change kaprekar x≠x at notFix
    change numDigits x=n at w0
    change numDigits (kaprekar x)=n at w1
    change numDigits (kaprekar (kaprekar x))=n at w2
    have zero : kaprekar 0=0 := by decide
    have nx : x≠0 := by intro e; rw [e,zero] at notFix; exact notFix rfl
    have n1 : kaprekar x≠0 := by intro e; rw [e,zero,zero] at back; exact nx back.symm
    have n2 : kaprekar (kaprekar x)≠0 := by intro e; rw [e,zero] at back; exact nx back.symm
    simp only [numDigits,if_neg nx] at w0
    simp only [numDigits,if_neg n1] at w1
    simp only [numDigits,if_neg n2] at w2
    have dn := live.2.1
    rw [←he,KaprekarHistogram.step_hist] at dn
    apply excludes3_sound pass (x:=x) (u:=u) (v:=v) _ back dn (w1.trans w0.symm)
      (w2.trans w1.symm) (by rw [back,w0,w2])
    intro d
    change KaprekarHistogram.hist x d = _
    rw [he,uniform_value]
    rfl
  simpa [P,ev] using covered_sound (P:=P) (check:=fun a z => excludes3 (uniform g a z)) leaf tree _ _ ok t k

end SmallPlane
end

section
open OMA.S_oeis_a164735 BalancedFamily KaprekarHistogram CutCycle BlockWord BalancedCount
open private KaprekarHistogram.hist KaprekarHistogram.step KaprekarHistogram.HistPoint
  KaprekarHistogram.point_backward KaprekarHistogram.preceding KaprekarCycles.matching
  KaprekarHistogram.Legal KaprekarHistogram.ascWord KaprekarHistogram.Lo KaprekarHistogram.Hi
  KaprekarHistogram.gap KaprekarHistogram.base KaprekarHistogram.base_symmetric
  KaprekarHistogram.outWord KaprekarHistogram.correction KaprekarHistogram.atDigit
  from OMAReductions.R_oeis_a164735_R1

namespace SmallOrbit

set_option maxHeartbeats 1200000 in
private theorem kept (x : ℕ) (nz : kaprekar x ≠ 0)
    (width : (Nat.digits 10 (kaprekar x)).length = (Nat.digits 10 x).length)
    (zero : 0 < KaprekarHistogram.hist x 0) (nine : 0 < KaprekarHistogram.hist x 9)
    (same : KaprekarHistogram.hist (kaprekar x) 0 = KaprekarHistogram.hist x 0) :
    KaprekarCycles.matching (KaprekarHistogram.hist (kaprekar x)) ∧
    KaprekarHistogram.hist (kaprekar x) 0 ≤ KaprekarHistogram.hist (kaprekar x) 9 := by
  obtain ⟨ps,k,c,legal,hn,_,hin,hout⟩ := digit_word_of_width x nz width
  let w := KaprekarHistogram.ascWord ps k c
  have perm : w.Perm (Nat.digits 10 x) := by dsimp [w]; rw [← hin]; exact List.perm_insertionSort ..
  have sort : w.Pairwise (· ≤ ·) := by dsimp [w]; rw [← hin]; exact List.pairwise_insertionSort ..
  have src : w.count 0 = KaprekarHistogram.hist x 0 := perm.count_eq 0
  have dst (i : Fin 10) : (KaprekarHistogram.outWord ps k).count i.val =
      KaprekarHistogram.hist (kaprekar x) i := by rw [← hout]; rfl
  have d0 : (KaprekarHistogram.outWord ps k).count 0 = KaprekarHistogram.hist (kaprekar x) 0 := dst 0
  have d9 : (KaprekarHistogram.outWord ps k).count 9 = KaprekarHistogram.hist (kaprekar x) 9 := dst 9
  have sn : w.count 9 = KaprekarHistogram.hist x 9 := perm.count_eq 9
  have high := PairedCentre.outer_pair ps k c hn legal sort
    (List.count_pos_iff.mp (by omega : 0<w.count 0)) (List.count_pos_iff.mp (by omega : 0<w.count 9))
  have eq := word_histogram ps k 0 hn
  rw [high] at eq
  simp only [if_neg (by decide : (0:ℕ)≠9),add_zero] at eq
  have last1 := EndGap.last_one ps k c hn legal high (src.trans (same.symm.trans d0.symm))
  have cz (i : ℕ) : KaprekarHistogram.correction 9 1 i=0 := by
    unfold KaprekarHistogram.correction
    norm_num1
    ring
  have inside (i : ℕ) (lower : 1 ≤ i) (upper : i≤4) :
      (KaprekarHistogram.outWord ps k).count i = (KaprekarHistogram.outWord ps k).count (9-i) := by
    have v := interior_differences ps k hn legal i lower upper
    rw [high,last1,cz,cz] at v
    omega
  have matchAt (i j : Fin 10) (lo' : 1 ≤ i.val) (hi' : i.val≤4) (other : j.val=9-i.val) :
      KaprekarHistogram.hist (kaprekar x) i = KaprekarHistogram.hist (kaprekar x) j := by
    rw [← dst i,← dst j,other]
    exact inside i.val lo' hi'
  have eq9 := word_histogram ps k 9 hn
  rw [high,last1,cz] at eq9
  rw [last1,cz] at eq
  simp only [if_true,add_zero] at eq9
  have mir := KaprekarHistogram.base_symmetric ps legal 0 (by decide)
  simp only [Nat.sub_zero] at mir
  exact ⟨⟨matchAt 1 8 (by decide) (by decide) rfl,matchAt 2 7 (by decide) (by decide) rfl,
    matchAt 3 6 (by decide) (by decide) rfl,matchAt 4 5 (by decide) (by decide) rfl⟩,by omega⟩

private abbrev widthEq (x : ℕ) := (Nat.digits 10 (kaprekar x)).length = (Nat.digits 10 x).length

set_option maxHeartbeats 1200000 in
private theorem around (x z : ℕ) (back : kaprekar (kaprekar (kaprekar x))=x)
    (w0 : widthEq x) (w1 : widthEq (kaprekar x)) (w2 : widthEq (kaprekar (kaprekar x)))
    (nx : x≠0) (n1 : kaprekar x≠0) (n2 : kaprekar (kaprekar x)≠0)
    (pos : 0 < KaprekarHistogram.hist x 0)
    (hz : KaprekarHistogram.hist x 9 = KaprekarHistogram.hist x 0+z)
    (z1 : KaprekarHistogram.hist (kaprekar x) 0 = KaprekarHistogram.hist x 0)
    (z2 : KaprekarHistogram.hist (kaprekar (kaprekar x)) 0 = KaprekarHistogram.hist x 0) :
    DirectCycle.Data (KaprekarHistogram.hist x) (KaprekarHistogram.hist (kaprekar x))
      (KaprekarHistogram.hist (kaprekar (kaprekar x))) z := by
  have n3 : kaprekar (kaprekar (kaprekar x)) ≠ 0 := fun e => nx (back.symm.trans e)
  obtain ⟨b1,pos1⟩ := kept x n1 w0 pos (by omega) z1
  obtain ⟨b2,pos2⟩ := kept _ n2 w1 (by omega) (by omega) (z2.trans z1.symm)
  obtain ⟨b3,pos3⟩ := kept _ n3 w2 (by omega) (by omega) (by rw [back,z2])
  have b0 := b3
  have pos0 := pos3
  rw [back] at b0 pos0
  have s1 := SurplusStep.nonincreasing x n1 w0 b0 b1 pos0
  have s2 := SurplusStep.nonincreasing _ n2 w1 b1 b2 pos1
  have s3 := SurplusStep.nonincreasing _ n3 w2 b2 b3 pos2
  rw [back] at s3
  have eq1 : KaprekarHistogram.hist (kaprekar x) 9 = KaprekarHistogram.hist x 9 := by omega
  have eq2 : KaprekarHistogram.hist (kaprekar (kaprekar x)) 9 = KaprekarHistogram.hist x 9 := by omega
  refine ⟨z1,z2,eq1,eq2,b0,b1,b2,?_,?_,?_⟩
  · exact PairedCentre.strict_four x z n1 w0 b0 (by omega) hz z1 eq1
  · exact PairedCentre.strict_four (kaprekar x) z n2 w1 b1 (by omega)
      (by rw [eq1,z1,hz]) (z2.trans z1.symm) (eq2.trans eq1.symm)
  · exact PairedCentre.strict_four _ z n3 w2 b2 (by omega) (by rw [eq2,z2,hz])
      (by rw [back,z2]) (by rw [back,eq2])

set_option maxHeartbeats 1200000 in
theorem stable_parameters {n : ℕ} {h : Histogram} (live : KaprekarHistogram.HistPoint n h)
    (balanced : KaprekarCycles.matching h) (pos : 0 < h 0)
    (one : KaprekarHistogram.step h 0 = h 0)
    (two : KaprekarHistogram.step (KaprekarHistogram.step h) 0 = h 0) :
    ∃ p : BalancedCount.Full, BalancedCount.encode p = h := by
  let z := h 9-h 0
  have outer := BalancedGate.surplus_nonnegative live balanced
  have hz : h 9=h 0+z := by dsimp [z]; omega
  have data : DirectCycle.Data h (KaprekarHistogram.step h) (KaprekarHistogram.step (KaprekarHistogram.step h)) z := by
    obtain ⟨hp,he⟩ := KaprekarHistogram.point_backward live
    generalize hx : KaprekarHistogram.preceding h = x at hp he
    obtain ⟨back,ne,w0,w1,w2⟩ := hp
    change kaprekar (kaprekar (kaprekar x))=x at back
    change kaprekar x≠x at ne
    change numDigits x=n at w0
    change numDigits (kaprekar x)=n at w1
    change numDigits (kaprekar (kaprekar x))=n at w2
    have zero : kaprekar 0=0 := by decide
    have nx : x≠0 := by intro e; rw [e,zero] at ne; exact ne rfl
    have n1 : kaprekar x≠0 := by intro e; rw [e,zero,zero] at back; exact nx back.symm
    have n2 : kaprekar (kaprekar x)≠0 := by intro e; rw [e,zero] at back; exact nx back.symm
    simp only [numDigits,if_neg nx] at w0
    simp only [numDigits,if_neg n1] at w1
    simp only [numDigits,if_neg n2] at w2
    rw [← he] at pos hz one two ⊢
    simp only [KaprekarHistogram.step_hist] at one two ⊢
    refine around x z back (w1.trans w0.symm) (w2.trans w1.symm) ?_ nx n1 n2 pos hz one two
    change (Nat.digits 10 (kaprekar (kaprekar (kaprekar x)))).length = _
    rw [back,w0,w2]

  obtain ⟨t1,t2,n1,n2,hb,b1,b2,ep,eq,er⟩ := data
  have c0 := Classified.edge hb (by omega) hz ep
  have c1 := Classified.edge b1 (by omega) (by rw [n1,t1,hz]) eq
  have c2 := Classified.edge b2 (by omega) (by rw [n2,t2,hz]) er
  rw [live.1] at c2
  obtain ⟨b,c,d⟩ := CutCycle.chamber (p:=readPhase h) ep eq er c0 c1 c2
  change z < h 1 at b
  change z < h 2 at c
  change z ≤ h 3 at d
  obtain ⟨mb,mc,md,me⟩ := hb
  refine ⟨(z,h 0-1,h 3-z,h 1-z-1,h 2-z-1,h 4-z-1,()),?_⟩
  funext j
  fin_cases j <;> simp [encode,row] <;> omega

end SmallOrbit
end

section
open BalancedFamily BalancedCount
open private KaprekarHistogram.HistPoint KaprekarHistogram.step KaprekarHistogram.hist
  KaprekarHistogram.out KaprekarHistogram.preceding KaprekarHistogram.point_backward KaprekarCycles.matching
  from OMAReductions.R_oeis_a164735_R1
open OMA.S_oeis_a164735
namespace SmallOrbit
abbrev next := KaprekarHistogram.step
abbrev live := KaprekarHistogram.HistPoint
abbrev balanced := KaprekarCycles.matching

theorem rotate_live {n : ℕ} {h : Histogram} (v : live n h) : live n (next h) := by
  obtain ⟨back,ne,w0,w1,w2⟩ := v
  change next (next (next h)) = h at back
  change next h ≠ h at ne
  change numDigits (KaprekarHistogram.out (next (next h)))=n at w0
  change numDigits (KaprekarHistogram.out h)=n at w1
  change numDigits (KaprekarHistogram.out (next h))=n at w2
  change next (next (next (next h)))=next h ∧ next (next h)≠next h ∧
    numDigits (KaprekarHistogram.out (next (next (next h))))=n ∧
    numDigits (KaprekarHistogram.out (next h))=n ∧ numDigits (KaprekarHistogram.out (next (next h)))=n
  refine ⟨congrArg next back,?_,by rwa [back],w2,w0⟩
  intro eq
  exact ne (eq.symm.trans ((congrArg next eq).symm.trans back))

theorem first_edge {n : ℕ} {h : Histogram} (v : live n h) :
    ((2 ≤ next h 0) → next h 0 ≤ h 0) ∧
    (0<h 0 → 0<h 9 → next h 0=h 0 → balanced (next h)) := by
  obtain ⟨hp,he⟩ := KaprekarHistogram.point_backward v
  generalize hn : KaprekarHistogram.preceding h=x at hp he
  obtain ⟨back,ne,w0,w1,_⟩ := hp
  change kaprekar (kaprekar (kaprekar x))=x at back
  change kaprekar x≠x at ne
  change numDigits x=n at w0
  change numDigits (kaprekar x)=n at w1
  have zero : kaprekar 0=0 := by decide
  have nx : x≠0 := by intro e; rw [e,zero] at ne; exact ne rfl
  have n1 : kaprekar x≠0 := by intro e; rw [e,zero,zero] at back; exact nx back.symm
  simp only [numDigits,if_neg nx] at w0
  simp only [numDigits,if_neg n1] at w1
  rw [←he]
  simp only [next,KaprekarHistogram.step_hist]
  exact ⟨fun two => (ColumnStability.zero_step x n1 (w1.trans w0.symm) two).1,
     fun a b same => (SmallOrbit.kept x n1 (w1.trans w0.symm) a b same).1⟩

def NoZero := ∀ n h, live n h → balanced h → h 0 ≠ 0
def NoLoss := ∀ n h, live n h → balanced h → h 0 = 1 → next h 0 ≠ 0

/- A zero-free phase may itself be unbalanced. Such a cycle is covered
by the first edge on which a balanced one-zero phase loses its zero. -/
theorem exact_residual : OMA.R_oeis_a164735_R1.H1 ↔ NoZero ∧ NoLoss := by
  constructor
  · intro main
    have family := BalancedCount.h1_iff_exhaustion.mp main
    constructor
    · intro n h v b
      obtain ⟨⟨z,a,d,b',c,e,⟨⟩⟩,rfl⟩ := family n h v b
      simp [encode,row]
    · intro n h v b one
      obtain ⟨⟨z,a,d,b',c,e,⟨⟩⟩,rfl⟩ := family n h v b
      change KaprekarHistogram.step (row a b' c d e z) 0 ≠ 0
      rw [(BalancedFamily.rotate ..).1]
      simp [row]
  · rintro ⟨zero,loss⟩
    apply RegisteredCount.h1_iff_small.mpr
    intro n h v b few
    have one : h 0=1 := by have e := zero n h v b; omega
    have bound := BalancedGate.surplus_nonnegative v b
    have edge := first_edge v
    have p : next h 0=1 := by
      have eq := loss n h v b one
      by_contra! q
      have t := edge.1 (by omega)
      omega
    have b1 := edge.2 (by omega) (by omega) (by omega)
    have v1 := rotate_live v
    have q : next (next h) 0=1 := by
      have eq := loss n (next h) v1 b1 p
      by_contra! bad
      have t := (first_edge v1).1 (by omega)
      omega
    exact stable_parameters v b (by omega) (p.trans one.symm) (q.trans one.symm)

end SmallOrbit
end

section
open KaprekarHistogram OMA.S_oeis_a164735
open private KaprekarHistogram.hist KaprekarHistogram.step KaprekarHistogram.HistPoint
  KaprekarHistogram.preceding KaprekarHistogram.point_backward KaprekarCycles.matching
  KaprekarHistogram.Legal KaprekarHistogram.ascWord KaprekarHistogram.Lo KaprekarHistogram.Hi
  KaprekarHistogram.gap KaprekarHistogram.base KaprekarHistogram.base_symmetric
  KaprekarHistogram.outWord KaprekarHistogram.correction KaprekarHistogram.atDigit
  from OMAReductions.R_oeis_a164735_R1
namespace SmallEnds
abbrev Hist := Fin 10 → ℕ

/- The actual sorted subtraction that produced a phase. -/
set_option maxHeartbeats 1800000 in
structure Source (h : Hist) where
  ps : List (ℕ × ℕ)
  k : ℕ
  c : ℕ
  hn : ps ≠ []
  legal : KaprekarHistogram.Legal ps
  sorted : (KaprekarHistogram.ascWord ps k c).Pairwise (· ≤ ·)
  counts : ∀ d : Fin 10, (KaprekarHistogram.outWord ps k).count d.val = h d
  inputs : ∀ d : Fin 10, (KaprekarHistogram.ascWord ps k c).count d.val =
    KaprekarHistogram.step (KaprekarHistogram.step h) d

set_option maxHeartbeats 1800000 in
def hi {h : Hist} (s : Source h) := KaprekarHistogram.gap (s.ps.head s.hn)
set_option maxHeartbeats 1800000 in
def lo {h : Hist} (s : Source h) := KaprekarHistogram.gap (s.ps.getLast s.hn)

set_option maxHeartbeats 1800000 in
theorem source {n : ℕ} {h : Hist} (v : KaprekarHistogram.HistPoint n h) : Nonempty (Source h) := by
  obtain ⟨hp,he⟩ := KaprekarHistogram.point_backward v
  generalize hn : KaprekarHistogram.preceding h=x at hp he
  obtain ⟨back,ne,w0,_,w2⟩ := hp
  change kaprekar (kaprekar (kaprekar x))=x at back
  change kaprekar x≠x at ne
  change numDigits x=n at w0
  change numDigits (kaprekar (kaprekar x))=n at w2
  have zero : kaprekar 0=0 := by decide
  have nx : x≠0 := by intro e; rw [e,zero] at ne; exact ne rfl
  have n2 : kaprekar (kaprekar x)≠0 := by intro e; rw [e,zero] at back; exact nx back.symm
  have n3 : kaprekar (kaprekar (kaprekar x))≠0 := fun e => nx (back.symm.trans e)
  simp only [numDigits,if_neg nx] at w0
  simp only [numDigits,if_neg n2] at w2
  obtain ⟨ps,k,c,l,hn,_,ws,wo⟩ := digit_word_of_width (kaprekar (kaprekar x)) n3 (by rw [back,w0,w2])
  have sorted := List.pairwise_insertionSort (· ≤ ·) (Nat.digits 10 (kaprekar (kaprekar x)))
  rw [ws] at sorted
  refine ⟨⟨ps,k,c,hn,l,sorted,?_,?_⟩⟩
  · intro d
    rw [←wo,back,←he]
    rfl
  · intro d
    rw [←ws,←he,KaprekarHistogram.step_hist,KaprekarHistogram.step_hist]
    exact (List.perm_insertionSort (· ≤ ·) (Nat.digits 10 (kaprekar (kaprekar x)))).count_eq _

set_option maxHeartbeats 1800000 in
theorem gap_bounds {h : Hist} (s : Source h) (p : ℕ × ℕ) (mem : p∈s.ps) :
    lo s ≤ KaprekarHistogram.gap p ∧ KaprekarHistogram.gap p ≤ hi s := by
  have lows := (List.pairwise_append.mp s.sorted).1
  have highs := (List.pairwise_append.mp (List.pairwise_append.mp s.sorted).2.1).2.1
  have lp : p.1 ∈ KaprekarHistogram.Lo s.ps := List.mem_map.mpr ⟨p,mem,rfl⟩
  have hp : p.2 ∈ KaprekarHistogram.Hi s.ps.reverse := List.mem_map.mpr ⟨p,by simpa using mem,rfl⟩
  have a := lows.rel_head lp
  have b := lows.rel_getLast lp
  have c := highs.rel_head hp
  have d := highs.rel_getLast hp
  simp only [KaprekarHistogram.Lo,KaprekarHistogram.Hi,List.head_map,List.head_reverse,
    List.getLast_map,List.getLast_reverse] at a b c d
  unfold lo hi KaprekarHistogram.gap
  omega

set_option maxHeartbeats 1800000 in
theorem limits {h : Hist} (s : Source h) : 1 ≤ lo s ∧ lo s ≤ hi s ∧ hi s ≤ 9 := by
  have a := s.legal _ (List.getLast_mem s.hn)
  have b := s.legal _ (List.head_mem s.hn)
  have m := (gap_bounds s _ (List.head_mem s.hn)).1
  unfold lo hi KaprekarHistogram.gap at *
  omega

set_option maxHeartbeats 1800000 in
theorem cases_of_balanced {h : Hist} (s : Source h) (b : KaprekarCycles.matching h) :
    hi s=lo s ∨ hi s+lo s=10 := by
  obtain ⟨l,ord,u⟩ := limits s
  let H : Fin 10 := ⟨hi s,by omega⟩
  let L : Fin 10 := ⟨lo s,by omega⟩
  obtain ⟨b1,b2,b3,b4⟩ := b
  have eq (i : Fin 4) : (KaprekarHistogram.outWord s.ps s.k).count (9-(i.val+1)) =
      (KaprekarHistogram.outWord s.ps s.k).count (i.val+1) := by
    fin_cases i
    · exact (s.counts 8).trans (b1.symm.trans (s.counts 1).symm)
    · exact (s.counts 7).trans (b2.symm.trans (s.counts 2).symm)
    · exact (s.counts 6).trans (b3.symm.trans (s.counts 3).symm)
    · exact (s.counts 5).trans (b4.symm.trans (s.counts 4).symm)
  have t := BalancedGate.endpoint_table H L l ord (fun i => by
    have f := interior_differences s.ps s.k s.hn s.legal (i.val+1) (by omega) (by omega)
    rw [eq i] at f
    change KaprekarHistogram.correction (hi s) (lo s) _ = KaprekarHistogram.correction (hi s) (lo s) _
    change _ = KaprekarHistogram.correction (hi s) (lo s) _ - KaprekarHistogram.correction (hi s) (lo s) _ at f
    omega)
  exact t.1.imp (congrArg Fin.val) id

set_option maxHeartbeats 1800000 in
theorem single_row {h : Hist} (s : Source h) (equal : hi s=lo s) :
    h = SmallPlane.Single (hi s) (s.ps.length-1) s.k := by
  let g := hi s
  have same (p : ℕ × ℕ) (hp : p∈s.ps) : KaprekarHistogram.gap p=g := by
    obtain ⟨a,b⟩ := gap_bounds s p hp
    dsimp [g]; omega
  have maps : s.ps.map KaprekarHistogram.gap = List.replicate s.ps.length g := by
    apply List.eq_replicate_iff.mpr
    refine ⟨by simp,?_⟩
    intro a ha
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    exact same p hp
  have comps : s.ps.map (fun p => 9-KaprekarHistogram.gap p) = List.replicate s.ps.length (9-g) := by
    apply List.eq_replicate_iff.mpr
    refine ⟨by simp,?_⟩
    intro a ha
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    rw [same p hp]
  have pos := List.length_pos_iff.mpr s.hn
  funext d
  have f := word_histogram s.ps s.k d.val s.hn
  rw [s.counts d] at f
  change (h d : ℤ) = KaprekarHistogram.base s.ps d.val + _ + KaprekarHistogram.correction (hi s) (lo s) d.val at f
  rw [←equal] at f
  dsimp only [KaprekarHistogram.base,KaprekarHistogram.correction,KaprekarHistogram.atDigit] at f
  rw [maps,comps] at f
  change h d = SmallPlane.Single g (s.ps.length-1) s.k d
  change (h d : ℤ) = _ + _ + _ + ((if 10-g=d.val then 1 else 0) - (if 9-g=d.val then 1 else 0) +
    (if g-1=d.val then 1 else 0) - (if g=d.val then 1 else 0)) at f
  simp only [List.count_replicate,beq_iff_eq] at f
  unfold SmallPlane.Single SmallWords.hit
  by_cases e : d.val=9 <;> simp [e,Ne.symm] at f ⊢ <;> split_ifs at * <;> omega

end SmallEnds
end

section
open private KaprekarHistogram.HistPoint from OMAReductions.R_oeis_a164735_R1

namespace SmallPlane.PackedArea
private def kind : ℕ → SplitKind | 1 => .s | 2 => .t | 3 => .diagonal | _ => .s
private def readTiles : ℕ → ℕ → List Cover → List Cover
  | 0,_,stack => stack
  | n+1,bits,stack =>
    let k:=bits%4
    if k=0 then readTiles n (bits/4) (.leaf::stack) else
    match stack with
    | r::l::tail => readTiles n (bits/4) (.fork (kind k) l r::tail)
    | _ => []
private def decode (n data : ℕ) : Cover := (readTiles n data []).headD .leaf
abbrev Tile (test : A → A → Bool) (a z : A) := {t : Cover // covered test t a z=true}
def piece {test : A → A → Bool} {a z : A} (n data : ℕ)
    (pass : covered test (decode n data) a z=true := by decide +kernel) : Tile test a z :=
  ⟨decode n data,pass⟩
def join {test : A → A → Bool} {a z : A} (k : SplitKind)
    (l : Tile test (left k a) (left k z)) (r : Tile test (right k a) (right k z)) : Tile test a z :=
  ⟨.fork k l.val r.val,Bool.and_eq_true_iff.mpr ⟨l.property,r.property⟩⟩
end SmallPlane.PackedArea

namespace SmallPlane.G1
private abbrev test := fun a z => excludes3 (uniform 1 a z)
open SmallPlane.PackedArea
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def checkedTree : Tile test ⟨0,1,0⟩ ⟨0,0,1⟩ := (join .s (piece 13 0x2aa8000) (join .t (piece 3 0x10) (join .diagonal (join .t (piece 7 0x1500) (join .diagonal (join .t (piece 1 0x0) (join .diagonal (join .diagonal (join .t (piece 3 0x10) (join .t (piece 1 0x0) (join .diagonal (join .diagonal (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .diagonal (join .diagonal (join .diagonal (join .diagonal (join .t (piece 1 0x0) (join .t (piece 1 0x0) (piece 19 0x2b3332a000))) (piece 1 0x0)) (piece 1 0x0)) (piece 1 0x0)) (piece 1 0x0)))) (piece 1 0x0)) (piece 1 0x0)))) (piece 9 0x2f200)) (piece 3 0x20))) (piece 17 0x3df200810))) (join .diagonal (join .t (piece 7 0x1500) (join .s (piece 9 0x2a800) (join .t (piece 3 0x10) (join .diagonal (piece 17 0x2b2b28000) (piece 3 0x10))))) (piece 17 0x2ad0c1010)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem excluded (n t k : ℕ) : ¬KaprekarHistogram.HistPoint n (Single 1 t k) := exclude_uniform checkedTree.val checkedTree.property n t k
end SmallPlane.G1
end

section
open private KaprekarHistogram.HistPoint from OMAReductions.R_oeis_a164735_R1
namespace SmallPlane.G2
private abbrev test := fun a z => excludes3 (uniform 2 a z)
open SmallPlane.PackedArea
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def checkedTree : Tile test ⟨0,1,0⟩ ⟨0,0,1⟩ := (join .t (piece 9 0x15400) (join .s (join .t (piece 1 0x0) (join .t (piece 1 0x0) (piece 19 0x2aaaa00000))) (join .t (piece 7 0x1500) (join .diagonal (join .t (piece 13 0x1554000) (join .diagonal (join .t (piece 3 0x10) (join .t (piece 1 0x0) (join .t (piece 3 0x10) (join .diagonal (join .diagonal (join .t (piece 3 0x10) (join .t (piece 3 0x10) (join .t (piece 5 0x140) (join .diagonal (join .diagonal (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .diagonal (join .diagonal (join .diagonal (join .diagonal (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .diagonal (piece 19 0x3332aa8000) (piece 1 0x0))))))) (piece 1 0x0)) (piece 1 0x0)) (piece 1 0x0)) (piece 1 0x0)))))))) (piece 7 0x1500)) (piece 7 0x1280))))) (join .t (piece 3 0x10) (join .s (piece 3 0x20) (piece 17 0x3ca802140)))) (piece 3 0x20))))) (join .s (piece 1 0x0) (join .s (piece 1 0x0) (join .s (piece 1 0x0) (join .diagonal (piece 1 0x0) (join .diagonal (piece 3 0x20) (piece 19 0x17d0a02100)))))))) (join .s (piece 5 0x280) (join .diagonal (join .t (piece 5 0x140) (join .s (piece 15 0x2aaa0000) (join .t (piece 5 0x140) (join .diagonal (join .t (piece 1 0x0) (join .t (piece 1 0x0) (piece 19 0x2caaca0000))) (piece 5 0x140))))) (piece 15 0x26c80810)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem excluded (n t k : ℕ) : ¬KaprekarHistogram.HistPoint n (Single 2 t k) := exclude_uniform checkedTree.val checkedTree.property n t k
end SmallPlane.G2
end

section
open private KaprekarHistogram.HistPoint from OMAReductions.R_oeis_a164735_R1
namespace SmallPlane.G3
private abbrev test := fun a z => excludes3 (uniform 3 a z)
open SmallPlane.PackedArea
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def checkedTree : Tile test ⟨0,1,0⟩ ⟨0,0,1⟩ := (join .t (piece 9 0x15400) (join .s (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (piece 19 0x2aaaa00000))))) (join .t (piece 7 0x1500) (join .diagonal (join .t (piece 9 0x15400) (join .diagonal (join .t (piece 3 0x10) (join .t (piece 1 0x0) (join .t (piece 3 0x10) (join .diagonal (join .diagonal (join .t (piece 3 0x10) (join .t (piece 3 0x10) (join .t (piece 5 0x140) (join .diagonal (join .diagonal (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .diagonal (join .diagonal (join .diagonal (join .diagonal (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .diagonal (join .diagonal (piece 19 0x332aaa0000) (piece 1 0x0)) (piece 1 0x0))))))) (piece 1 0x0)) (piece 1 0x0)) (piece 1 0x0)) (piece 1 0x0))))))))) (piece 9 0x15400)) (piece 13 0x1482a00))))) (piece 5 0x120)) (piece 5 0x280))))) (piece 9 0x15400))) (join .s (piece 5 0x280) (piece 15 0x1a802a00))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem excluded (n t k : ℕ) : ¬KaprekarHistogram.HistPoint n (Single 3 t k) := exclude_uniform checkedTree.val checkedTree.property n t k
end SmallPlane.G3
end

section
open private KaprekarHistogram.HistPoint from OMAReductions.R_oeis_a164735_R1
namespace SmallPlane.G4
private abbrev test := fun a z => excludes3 (uniform 4 a z)
open SmallPlane.PackedArea
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def checkedTree : Tile test ⟨0,1,0⟩ ⟨0,0,1⟩ := (join .t (piece 5 0x140) (join .s (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (piece 19 0x2aaaa00000))))) (join .t (piece 5 0x140) (join .diagonal (join .t (piece 7 0x1500) (join .diagonal (join .t (piece 3 0x10) (join .t (piece 1 0x0) (join .t (piece 3 0x10) (join .diagonal (join .diagonal (join .t (piece 3 0x10) (join .t (piece 5 0x140) (join .t (piece 5 0x140) (join .diagonal (join .diagonal (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .diagonal (join .diagonal (join .diagonal (join .diagonal (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .diagonal (join .diagonal (piece 19 0x332aaa0000) (piece 1 0x0)) (piece 1 0x0))))))) (piece 1 0x0)) (piece 1 0x0)) (piece 1 0x0)) (piece 1 0x0))))))))) (piece 9 0x15400)) (piece 13 0x1482a00))))) (piece 7 0x1820)) (piece 11 0x1a0280))))) (piece 13 0x17d0800))) (join .s (piece 9 0x2a800) (join .s (piece 9 0x2a800) (join .diagonal (join .t (piece 7 0x1500) (piece 15 0x2a804140)) (join .t (piece 1 0x0) (piece 19 0x3a02a04140)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem excluded (n t k : ℕ) : ¬KaprekarHistogram.HistPoint n (Single 4 t k) := exclude_uniform checkedTree.val checkedTree.property n t k
end SmallPlane.G4
end

section
open private KaprekarHistogram.HistPoint from OMAReductions.R_oeis_a164735_R1
namespace SmallPlane.G5
private abbrev test := fun a z => excludes3 (uniform 5 a z)
open SmallPlane.PackedArea
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def checkedTree : Tile test ⟨0,1,0⟩ ⟨0,0,1⟩ := (join .t (piece 5 0x140) (join .diagonal (join .t (piece 1 0x0) (join .diagonal (join .t (piece 5 0x140) (join .s (join .t (piece 1 0x0) (join .t (piece 1 0x0) (piece 19 0x2aaaa00000))) (join .t (piece 3 0x10) (join .diagonal (join .diagonal (join .t (piece 3 0x10) (join .t (piece 3 0x10) (join .diagonal (join .diagonal (join .t (piece 3 0x10) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .diagonal (join .diagonal (join .diagonal (join .diagonal (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .diagonal (join .diagonal (piece 19 0x332aaa0000) (piece 1 0x0)) (piece 1 0x0))))))))) (piece 1 0x0)) (piece 1 0x0)) (piece 1 0x0)) (piece 1 0x0)))))))) (piece 1 0x0)) (piece 3 0x20)))) (piece 5 0x120)) (piece 11 0x1a0280))))) (join .s (piece 5 0x280) (join .t (piece 5 0x140) (join .diagonal (piece 11 0x250140) (piece 11 0x32a010)))))) (piece 15 0x1bc82020)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem excluded (n t k : ℕ) : ¬KaprekarHistogram.HistPoint n (Single 5 t k) := exclude_uniform checkedTree.val checkedTree.property n t k
end SmallPlane.G5
end

section
open private KaprekarHistogram.HistPoint from OMAReductions.R_oeis_a164735_R1
namespace SmallPlane.G6
private abbrev test := fun a z => excludes3 (uniform 6 a z)
open SmallPlane.PackedArea
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def checkedTree : Tile test ⟨0,1,0⟩ ⟨0,0,1⟩ := (join .s (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (piece 19 0x2aaaa00000)))))) (join .t (piece 5 0x140) (join .diagonal (join .t (piece 11 0x155000) (join .t (piece 13 0x1554000) (join .t (piece 17 0x155540000) (join .diagonal (join .t (piece 3 0x10) (join .s (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (piece 19 0x2aaaa00000))))))))))))))) (join .t (piece 1 0x0) (join .diagonal (join .diagonal (join .t (piece 9 0x15400) (join .t (piece 9 0x15400) (join .t (piece 7 0x1500) (join .t (piece 5 0x140) (join .t (piece 5 0x140) (join .t (piece 7 0x1500) (join .t (piece 7 0x1500) (join .diagonal (join .diagonal (join .t (piece 3 0x10) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .diagonal (join .diagonal (join .diagonal (join .diagonal (join .t (piece 5 0x140) (join .t (piece 5 0x140) (join .t (piece 5 0x140) (join .t (piece 5 0x140) (join .t (piece 3 0x10) (join .t (piece 3 0x10) (join .t (piece 3 0x10) (join .t (piece 3 0x10) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .diagonal (piece 19 0x3332aa8000) (piece 1 0x0)))))))))))))))))) (piece 11 0x284140)) (piece 15 0x28501500)) (join .t (piece 15 0x15550000) (join .t (piece 11 0x155000) (piece 13 0x2841500)))) (piece 17 0x2aaa80000))))))) (piece 13 0x1554000)) (join .t (piece 7 0x1500) (piece 17 0x14a02a800)))))))))) (join .t (piece 15 0x15550000) (join .t (piece 11 0x155000) (piece 13 0x2841500)))) (piece 17 0x2aaa80000))))) (join .s (piece 3 0x20) (piece 19 0x1555400020)))))) (join .t (piece 5 0x140) (piece 15 0x2a608100)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem excluded (n t k : ℕ) : ¬KaprekarHistogram.HistPoint n (Single 6 t k) := exclude_uniform checkedTree.val checkedTree.property n t k
end SmallPlane.G6
end

section
open private KaprekarHistogram.HistPoint from OMAReductions.R_oeis_a164735_R1
namespace SmallPlane.G7
private abbrev test := fun a z => excludes3 (uniform 7 a z)
open SmallPlane.PackedArea
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def checkedTree : Tile test ⟨0,1,0⟩ ⟨0,0,1⟩ := (join .s (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (piece 19 0x2aaaa00000)))))) (join .t (piece 7 0x1500) (join .diagonal (join .t (join .s (piece 1 0x0) (join .s (piece 1 0x0) (piece 19 0x1555500000))) (join .t (piece 17 0x155540000) (join .t (piece 15 0x15550000) (join .diagonal (join .t (piece 3 0x10) (join .s (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (piece 19 0x2aaaa00000))))))))))))))) (join .t (piece 1 0x0) (join .diagonal (join .diagonal (join .t (piece 11 0x155000) (join .t (piece 9 0x15400) (join .t (piece 7 0x1500) (join .t (piece 7 0x1500) (join .t (piece 5 0x140) (join .t (piece 7 0x1500) (join .t (piece 7 0x1500) (join .diagonal (join .diagonal (join .t (piece 3 0x10) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .diagonal (join .diagonal (join .diagonal (join .diagonal (join .t (piece 5 0x140) (join .t (piece 5 0x140) (join .t (piece 5 0x140) (join .t (piece 5 0x140) (join .t (piece 3 0x10) (join .t (piece 3 0x10) (join .t (piece 3 0x10) (join .t (piece 3 0x10) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .diagonal (piece 19 0x3332aa8000) (piece 1 0x0)))))))))))))))))) (piece 11 0x284140)) (piece 15 0x28501500)) (join .t (piece 15 0x15550000) (join .t (piece 11 0x155000) (piece 13 0x2841500)))) (piece 17 0x2aaa80000))))))) (piece 13 0x1554000)) (join .t (piece 7 0x1500) (piece 17 0x14a02a800)))))))))) (join .t (piece 9 0x15400) (join .t (piece 5 0x140) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .diagonal (piece 13 0x2841500) (piece 11 0x32a800))))))) (piece 11 0x2aa000))))) (join .s (piece 1 0x0) (join .s (piece 1 0x0) (join .s (piece 1 0x0) (piece 19 0x15ff402000)))))))) (join .t (piece 3 0x10) (join .t (piece 1 0x0) (join .t (piece 3 0x10) (join .diagonal (join .t (piece 5 0x140) (join .diagonal (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .diagonal (join .t (piece 5 0x140) (piece 19 0x2aaca00010)) (piece 5 0x280))))) (piece 5 0x140))) (join .diagonal (piece 11 0x148280) (piece 11 0x1a0280)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem excluded (n t k : ℕ) : ¬KaprekarHistogram.HistPoint n (Single 7 t k) := exclude_uniform checkedTree.val checkedTree.property n t k
end SmallPlane.G7
end

section
open private KaprekarHistogram.HistPoint from OMAReductions.R_oeis_a164735_R1
namespace SmallPlane.G8
private abbrev test := fun a z => excludes3 (uniform 8 a z)
open SmallPlane.PackedArea
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def checkedTree : Tile test ⟨0,1,0⟩ ⟨0,0,1⟩ := (join .s (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (piece 19 0x2aaaa00000)))))) (join .t (piece 7 0x1500) (join .diagonal (join .t (join .s (piece 1 0x0) (join .s (piece 1 0x0) (join .s (piece 1 0x0) (join .s (piece 1 0x0) (piece 19 0x1555500000))))) (join .t (piece 17 0x155540000) (join .t (piece 15 0x15550000) (join .diagonal (join .t (piece 3 0x10) (join .s (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (piece 19 0x2aaaa00000))))))))))))) (join .t (piece 1 0x0) (join .diagonal (join .diagonal (join .t (piece 11 0x155000) (join .t (piece 9 0x15400) (join .t (piece 7 0x1500) (join .t (piece 7 0x1500) (join .t (piece 5 0x140) (join .t (piece 7 0x1500) (join .t (piece 7 0x1500) (join .diagonal (join .diagonal (join .t (piece 3 0x10) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .diagonal (join .diagonal (join .diagonal (join .diagonal (join .t (piece 7 0x1500) (join .t (piece 5 0x140) (join .t (piece 5 0x140) (join .t (piece 5 0x140) (join .t (piece 5 0x140) (join .t (piece 3 0x10) (join .t (piece 3 0x10) (join .t (piece 3 0x10) (join .t (piece 3 0x10) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (piece 19 0x33332aa000))))))))))))))))) (piece 11 0x284140)) (join .t (piece 9 0x15400) (piece 11 0x284140))) (join .t (piece 17 0x155540000) (join .t (piece 13 0x1554000) (piece 17 0x285015400)))) (piece 19 0x2aaaa00000)))))) (piece 13 0x1554000)) (join .t (piece 7 0x1500) (piece 17 0x14a02a800)))))))))) (join .t (piece 15 0x15550000) (join .t (piece 11 0x155000) (join .t (piece 7 0x1500) (piece 19 0x2bca021010))))) (piece 17 0x2aaa80000))))) (join .s (piece 3 0x20) (join .s (piece 3 0x20) (join .s (piece 3 0x20) (join .s (piece 1 0x0) (join .diagonal (join .t (piece 11 0x155000) (piece 11 0x155000)) (join .diagonal (piece 19 0x2928050140) (join .s (piece 5 0x280) (piece 19 0x157c800820)))))))))))) (join .t (piece 3 0x10) (join .t (piece 1 0x0) (join .t (piece 3 0x10) (join .diagonal (join .t (piece 7 0x1500) (join .t (piece 7 0x1500) (join .diagonal (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 3 0x10) (join .t (piece 5 0x140) (join .diagonal (join .t (piece 1 0x0) (join .t (piece 1 0x0) (piece 19 0x2b42a80040))) (piece 5 0x140)))))) (piece 7 0x1500)))) (join .s (piece 7 0x2a00) (piece 17 0x2ad0c8100)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem excluded (n t k : ℕ) : ¬KaprekarHistogram.HistPoint n (Single 8 t k) := exclude_uniform checkedTree.val checkedTree.property n t k
end SmallPlane.G8
end

section
open private KaprekarHistogram.HistPoint from OMAReductions.R_oeis_a164735_R1
namespace SmallPlane.G9
private abbrev test := fun a z => excludes3 (uniform 9 a z)
open SmallPlane.PackedArea
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def checkedTree : Tile test ⟨0,1,0⟩ ⟨0,0,1⟩ := (join .s (join .t (piece 1 0x0) (join .t (piece 1 0x0) (join .t (piece 1 0x0) (piece 19 0x2aaaa00000)))) (join .t (piece 5 0x140) (join .t (piece 5 0x140) (join .t (piece 3 0x10) (join .t (piece 3 0x10) (join .t (piece 3 0x10) (piece 19 0x2aaaa00000)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem excluded (n t k : ℕ) : ¬KaprekarHistogram.HistPoint n (Single 9 t k) := exclude_uniform checkedTree.val checkedTree.property n t k
end SmallPlane.G9
end

section
open private KaprekarHistogram.HistPoint KaprekarCycles.matching KaprekarHistogram.gap
  KaprekarHistogram.base KaprekarHistogram.correction KaprekarHistogram.atDigit
  from OMAReductions.R_oeis_a164735_R1
namespace SmallEnds
theorem single_impossible (g n t k : ℕ) (l : 1≤g) (u : g≤9) :
    ¬KaprekarHistogram.HistPoint n (SmallPlane.Single g t k) := by
  interval_cases g
  · exact SmallPlane.G1.excluded n t k
  · exact SmallPlane.G2.excluded n t k
  · exact SmallPlane.G3.excluded n t k
  · exact SmallPlane.G4.excluded n t k
  · exact SmallPlane.G5.excluded n t k
  · exact SmallPlane.G6.excluded n t k
  · exact SmallPlane.G7.excluded n t k
  · exact SmallPlane.G8.excluded n t k
  · exact SmallPlane.G9.excluded n t k

theorem complementary {n : ℕ} {h : Hist} (v : KaprekarHistogram.HistPoint n h)
    (s : Source h) (b : KaprekarCycles.matching h) : lo s < hi s ∧ hi s+lo s=10 := by
  obtain ⟨a,ab,c⟩ := limits s
  have ne : hi s ≠ lo s := by
    intro equal
    exact single_impossible (hi s) n (s.ps.length-1) s.k (by omega) c ((single_row s equal) ▸ v)
  exact ⟨by omega,(cases_of_balanced s b).resolve_left ne⟩

end SmallEnds
end

section
open KaprekarHistogram BlockWord BalancedFamily CutCycle
open private KaprekarHistogram.HistPoint KaprekarCycles.matching KaprekarHistogram.gap
  KaprekarHistogram.base KaprekarHistogram.correction KaprekarHistogram.atDigit
  KaprekarHistogram.outWord KaprekarHistogram.ascWord KaprekarHistogram.Lo KaprekarHistogram.Hi
  KaprekarHistogram.step from OMAReductions.R_oeis_a164735_R1
namespace SmallEnds

set_option maxHeartbeats 900000 in
private theorem bulk {h : Hist} (s : Source h) (total : hi s+lo s=10) (d : Fin 10) (hd : d.val<9) :
    h d = (s.ps.map KaprekarHistogram.gap).count d.val +
      (s.ps.map (fun p => 9-KaprekarHistogram.gap p)).count d.val := by
  have f := word_histogram s.ps s.k d.val s.hn
  rw [s.counts d] at f
  change (h d : ℤ) = KaprekarHistogram.base s.ps d.val + _ + KaprekarHistogram.correction (hi s) (lo s) d.val at f
  have x : 10-hi s=lo s := by omega
  have y : 9-hi s=lo s-1 := by omega
  simp only [KaprekarHistogram.correction,x,y,KaprekarHistogram.base,if_neg (show d.val≠9 by omega)] at f
  omega

set_option maxHeartbeats 900000 in
theorem absent {h : Hist} (s : Source h) (total : hi s+lo s=10) (d : Fin 10)
    (hd : d.val<9) (low : d.val<lo s) (high : hi s < 9-d.val) : h d=0 := by
  have a : d.val ∉ s.ps.map KaprekarHistogram.gap := by
    intro e
    obtain ⟨p,hp,v⟩ := List.mem_map.mp e
    have := (gap_bounds s p hp).1
    omega
  have b : d.val ∉ s.ps.map (fun p => 9-KaprekarHistogram.gap p) := by
    intro e
    obtain ⟨p,hp,v⟩ := List.mem_map.mp e
    have := (gap_bounds s p hp).2
    omega
  rw [bulk s total d hd,List.count_eq_zero_of_not_mem a,List.count_eq_zero_of_not_mem b]

set_option maxHeartbeats 900000 in
theorem endpoint_present {h : Hist} (s : Source h) (total : hi s+lo s=10) (d : Fin 10)
    (hd : d.val<9) (value : 9-hi s=d.val ∨ lo s=d.val) : 0<h d := by
  rw [bulk s total d hd]
  rcases value with e|e
  · have hm : d.val ∈ s.ps.map (fun p => 9-KaprekarHistogram.gap p) :=
      List.mem_map.mpr ⟨_,List.head_mem s.hn,e⟩
    have := List.count_pos_iff.mpr hm
    omega
  · have hm : d.val ∈ s.ps.map KaprekarHistogram.gap :=
      List.mem_map.mpr ⟨_,List.getLast_mem s.hn,e⟩
    have := List.count_pos_iff.mpr hm
    omega

set_option maxHeartbeats 900000 in
theorem zero_extrema {n : ℕ} {h : Hist} (live : KaprekarHistogram.HistPoint n h)
    (s : Source h) (bal : KaprekarCycles.matching h) (zero : h 0=0) :
    (hi s=6 ∧ lo s=4) ∨ (hi s=7 ∧ lo s=3) ∨ (hi s=8 ∧ lo s=2) := by
  have ⟨ord,total⟩ := complementary live s bal
  have ⟨l,_,u⟩ := limits s
  have ne : hi s≠9 := by
    intro e
    have := endpoint_present s total 0 (by decide) (Or.inl (by change 9-hi s=0; omega))
    omega
  omega

set_option maxHeartbeats 900000 in
theorem one_extrema {n : ℕ} {h : Hist} (live : KaprekarHistogram.HistPoint n h)
    (s : Source h) (bal : KaprekarCycles.matching h) (one : h 0=1) : hi s=9 ∧ lo s=1 := by
  have ⟨ord,total⟩ := complementary live s bal
  have ⟨l,_,u⟩ := limits s
  by_contra! contra
  have under : hi s<9 := by omega
  have z := absent s total 0 (by decide) l (by change hi s<9; omega)
  omega

set_option maxHeartbeats 900000 in
theorem loss_boundary {n : ℕ} {h : Hist} (live : KaprekarHistogram.HistPoint n h)
    (bal : KaprekarCycles.matching h) (one : h 0=1) (loss : KaprekarHistogram.step h 0=0) :
    h 4 ≤ h 9 - 1 := by
  let z := h 9-1
  have large := BalancedGate.surplus_nonnegative live bal
  have hz : h 9=1+z := by dsimp [z]; omega
  by_contra! greater
  have he : z<(readPhase h).e := greater
  have form : histogram (0+1) z (readPhase h)=h := by
    obtain ⟨b,c,d,e⟩ := bal
    funext j
    fin_cases j <;> simp [histogram,readPhase] <;> omega
  obtain ⟨i,hr⟩ := BoundaryData.cover z (readPhase h)
  have ⟨hb,ho⟩ := BoundaryTransfer.layout i 0 z (readPhase h)
  rw [←form,←BoundaryTransfer.input i 0 z (readPhase h) he hr,step_eq _ _ hb ho] at loss
  simp [dst] at loss

end SmallEnds
end

section
open KaprekarHistogram
open private KaprekarHistogram.step KaprekarHistogram.gap KaprekarHistogram.ascWord
  KaprekarHistogram.Lo KaprekarHistogram.Hi from OMAReductions.R_oeis_a164735_R1
namespace SmallEnds

def Spans (g : ℕ) (h : Hist) := ∃ i j : Fin 10, i.val+g=j.val ∧ 0<h i ∧ 0<h j ∧
  ∀ d : Fin 10, 0<h d → i.val≤d.val ∧ d.val≤j.val

theorem source_span {h : Hist} (s : Source h) :
    Spans (hi s) (KaprekarHistogram.step (KaprekarHistogram.step h)) := by
  obtain ⟨ps,k,c,hn,leg,sort,output,src⟩ := s
  obtain ⟨p,t,rfl⟩ := List.exists_cons_of_ne_nil hn
  let w := KaprekarHistogram.Lo t ++ (List.replicate k c ++ KaprekarHistogram.Hi t.reverse)
  have form : KaprekarHistogram.ascWord (p::t) k c = p.1 :: (w ++ [p.2]) := by
    simp [w,KaprekarHistogram.ascWord,KaprekarHistogram.Lo,KaprekarHistogram.Hi,
      List.reverse_cons,List.map_append,List.append_assoc]
  rw [form] at sort
  simp only [form] at src
  have b := leg p (by simp)
  let i : Fin 10 := ⟨p.1,by omega⟩
  let j : Fin 10 := ⟨p.2,by omega⟩
  have pi : 0<(p.1::(w++[p.2])).count i.val := List.count_pos_iff.mpr (by simp [i])
  have pj : 0<(p.1::(w++[p.2])).count j.val := List.count_pos_iff.mpr (by simp [j])
  refine ⟨i,j,?_,(src i) ▸ pi,(src j) ▸ pj,?_⟩
  · change p.1 + (p.2-p.1)=p.2
    omega
  · intro d hd
    rw [←src] at hd
    have mem := List.count_pos_iff.mp hd
    obtain ⟨head,rest⟩ := List.pairwise_cons.mp sort
    have last := (List.pairwise_append.mp rest).2.2
    change p.1 ≤ d.val ∧ d.val ≤ p.2
    rcases List.mem_cons.mp mem with eq|inside
    · omega
    · have a := head _ inside
      rcases List.mem_append.mp inside with inner|endp
      · exact ⟨a,last _ inner _ (by simp)⟩
      · simp only [List.mem_singleton] at endp
        omega

end SmallEnds
end

section
/-! The three-parameter program and orthant splits adapt Math Agent 1's affine
replay for A164736 to the registered period-three map. -/
namespace SmallCube
open SmallWords OMA.S_oeis_a164735
open private KaprekarHistogram.hist KaprekarHistogram.HistPoint KaprekarHistogram.step
  KaprekarHistogram.point_backward KaprekarHistogram.preceding from OMAReductions.R_oeis_a164735_R1
structure A where
  c : ℕ
  s : ℕ
  t : ℕ
  w : ℕ
  deriving DecidableEq, Repr, Inhabited

def lit (n : ℕ) : A := ⟨n,0,0,0⟩
def plus (a b : A) : A := ⟨a.c+b.c,a.s+b.s,a.t+b.t,a.w+b.w⟩
def minus (a b : A) : A := ⟨a.c-b.c,a.s-b.s,a.t-b.t,a.w-b.w⟩
def ev (u v w : ℕ) (a : A) := a.c + a.s*u + a.t*v + a.w*w
@[simp] theorem ev_lit (u v w n : ℕ) : ev u v w (lit n)=n := by simp [ev,lit]
@[simp] theorem ev_plus (u v w : ℕ) (a b : A) : ev u v w (plus a b)=ev u v w a+ev u v w b := by
  simp only [plus, ev,Nat.add_mul]; omega
theorem ev_pos {a : A} {u v w : ℕ} (h : 0<a.c) : 0<ev u v w a := by simp [ev]; omega

abbrev Row := List A
def pick (h : Row) (d : ℕ) := h[d]?.getD (lit 0)
def represents (x u v w : ℕ) (h : Row) := ∀ d : Fin 10, observed x d = ev u v w (pick h d)
abbrev Group := Pair × A
def amount (bs : List Group) (f : Pair → ℕ) (d : ℕ) : A :=
  bs.foldr (fun b rest => if f b.1=d then plus b.2 rest else rest) (lit 0)
def materialize (bs : List Group) (u v w : ℕ) : List Block := bs.map fun b => (b.1,ev u v w b.2)
theorem ev_amount (u v w : ℕ) (bs : List Group) (f : Pair → ℕ) (d : ℕ) :
    ev u v w (amount bs f d)=total (materialize bs u v w) f d := by
  induction bs with
  | nil => simp [amount,materialize,total]
  | cons b bs ih =>
    by_cases eq : f b.1=d <;>
      simp [amount,materialize,total,eq] at ih ⊢ <;> exact ih

def token (d i : ℕ) := lit (hit i d)
def center (d i : ℕ) (value : A) := if i=d then value else lit 0
@[simp] theorem ev_center (u v w d i : ℕ) (value : A) :
    ev u v w (center d i value) = if i=d then ev u v w value else 0 := by
  by_cases h : i=d <;> simp [center,h]

def order (bs : List Group) (m : ℕ) : List ℕ :=
  bs.map (fun b => b.1.1) ++ [m] ++ bs.reverse.map (fun b => b.1.2)
structure Plan where
  blocks : List Group
  mid : ℕ
  leftOver : A
  out : Row
  deriving Inhabited
def verified (h : Row) (p : Plan) : Bool :=
  match p.blocks.head?, p.blocks.reverse.head? with
  | some a, some b =>
    decide (0<a.2.c ∧ 0<b.2.c ∧ p.mid<10) &&
    (p.blocks.all fun z => decide (z.1.1 < z.1.2 ∧ z.1.2 < 10)) &&
    decide ((order p.blocks p.mid).Pairwise (· ≤ ·)) &&
    (List.finRange 10).all fun d =>
      let n := d.val
      decide (pick h n =
        plus (plus (amount p.blocks Prod.fst n) (amount p.blocks Prod.snd n)) (center n p.mid p.leftOver)) &&
      decide (plus (plus (pick p.out n) (token n (comp a.1))) (token n (gap b.1)) =
        plus (plus (plus (plus (amount p.blocks gap n) (amount p.blocks comp n)) (center n 9 p.leftOver))
          (token n (10-gap a.1))) (token n (gap b.1-1)))
  | _,_ => false

theorem verified_step {x u v w : ℕ} {h : Row} {p : Plan}
    (checked : verified h p=true) (input : represents x u v w h)
    (width : (Nat.digits 10 (kaprekar x)).length=(Nat.digits 10 x).length) :
    represents (kaprekar x) u v w p.out := by
  unfold verified at checked
  split at checked
  next a b ha hb =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at checked
    obtain ⟨⟨⟨⟨hfa,hlb,hm⟩,hg⟩,hs⟩,he⟩ := checked
    let bs := materialize p.blocks u v w
    have hf : bs.head?=some (a.1,ev u v w a.2) := by simp [bs,materialize,List.head?_map,ha]
    have hl : bs.reverse.head?=some (b.1,ev u v w b.2) := by
      simp [bs,materialize,← List.map_reverse,List.head?_map,hb]
    have bounds : ∀ w∈bs, good w.1 := by
      intro w hw
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
      exact hg z hz
    have hs' : (src bs p.mid (ev u v w p.leftOver)).Pairwise (fun a b => a.1 ≤ b.1) := by
      apply (List.pairwise_map (R:=((· ≤ ·) : ℕ → ℕ → Prop)) (f:=Prod.fst)).mp
      simpa [src,bs,materialize,labels,order,List.map_append,List.map_map,
        ← List.map_reverse,Function.comp_def] using hs
    have eqs (d : Fin 10) := he d (List.mem_finRange d)
    have hin d := congrArg (ev u v w) (eqs d).1
    have hactual := scalar_step hf hl (ev_pos hfa) (ev_pos hlb) hm bounds hs' width (fun d => by
      rw [input d]
      simpa only [ev_plus,ev_amount,ev_center,bs] using hin d)
    intro d
    have hout := congrArg (ev u v w) (eqs d).2
    simp only [ev_plus,ev_amount,ev_center,token,ev_lit] at hout
    have actual := hactual d
    dsimp only [bs] at actual
    omega
  next => contradiction

def coordLE (a b : A) := decide (a.c ≤ b.c ∧ a.s ≤ b.s ∧ a.t ≤ b.t ∧ a.w ≤ b.w)
def finish (bs : List Group) (m : ℕ) (z : A) : Option Plan := do
  let a ← bs.head?
  let b ← bs.reverse.head?
  let out := (List.range 10).map fun d =>
    let bulk := plus (plus (amount bs gap d) (amount bs comp d)) (center d 9 z)
    let add := plus (token d (10-gap a.1)) (token d (gap b.1-1))
    let drop := plus (token d (comp a.1)) (token d (gap b.1))
    minus (plus bulk add) drop
  return ⟨bs,m,z,out⟩

def scan : ℕ → ℕ → ℕ → Row → List Group → Option Plan
  | 0,_,_,_,_ => none
  | fuel+1,i,j,stock,rev =>
    if i≥j then finish rev.reverse i (pick stock i) else
    let l := pick stock i
    let r := pick stock j
    if l=lit 0 then scan fuel (i+1) j stock rev else
    if r=lit 0 then scan fuel i (j-1) stock rev else
    if coordLE l r then
      scan fuel (i+1) j (stock.set j (minus r l)) (((i,j),l)::rev)
    else if coordLE r l then
      scan fuel i (j-1) (stock.set i (minus l r)) (((i,j),r)::rev)
    else none

def advanceRow (h : Row) : Option Row := do
  let p ← scan 12 0 9 h []
  if verified h p then return p.out else none

theorem next_sound {x u v w : ℕ} {h t : Row} (ok : advanceRow h=some t)
    (base : represents x u v w h)
    (width : (Nat.digits 10 (kaprekar x)).length=(Nat.digits 10 x).length) :
    represents (kaprekar x) u v w t := by
  unfold advanceRow at ok
  cases he : scan 12 0 9 h [] with
  | none => simp [he] at ok
  | some p =>
    cases hv : verified h p with
    | false => simp [he,hv] at ok
    | true =>
      have e : p.out=t := by simpa [he,hv] using ok
      rw [← e]
      exact verified_step hv base width

def smaller (a b : A) : Bool := decide (a.c<b.c ∧ a.s≤b.s ∧ a.t≤b.t ∧ a.w≤b.w)
def different (a b : Row) : Bool := (List.finRange 10).any fun d =>
  smaller (pick a d.val) (pick b d.val) || smaller (pick b d.val) (pick a d.val)
theorem smaller_sound {a b : A} {u v w : ℕ} (h : smaller a b=true) : ev u v w a < ev u v w b := by
  obtain ⟨hc,hs,ht,hw⟩ := of_decide_eq_true h
  exact Nat.add_lt_add_of_lt_of_le (Nat.add_lt_add_of_lt_of_le (Nat.add_lt_add_of_lt_of_le hc
    (Nat.mul_le_mul_right u hs)) (Nat.mul_le_mul_right v ht)) (Nat.mul_le_mul_right w hw)
theorem different_sound {x u v w : ℕ} {h t : Row} (ok : different h t=true)
    (a : represents x u v w h) (b : represents x u v w t) : False := by
  obtain ⟨d,_,v'⟩ := List.any_eq_true.mp ok
  have e := (a d).symm.trans (b d)
  simp only [Bool.or_eq_true] at v'
  rcases v' with g|g
  · exact (smaller_sound g).ne e
  · exact (smaller_sound g).ne e.symm

inductive SplitKind | s | t | w | st | sw | tw
inductive Cover | leaf | fork (how : SplitKind) (left right : Cover)
def left : SplitKind → A → A
  | .s,a => ⟨a.c,0,a.t,a.w⟩
  | .t,a => ⟨a.c,a.s,0,a.w⟩
  | .w,a => ⟨a.c,a.s,a.t,0⟩
  | .st,a => ⟨a.c,a.s+a.t,a.t,a.w⟩
  | .sw,a => ⟨a.c,a.s+a.w,a.t,a.w⟩
  | .tw,a => ⟨a.c,a.s,a.t+a.w,a.w⟩
def right : SplitKind → A → A
  | .s,a => ⟨a.c+a.s,a.s,a.t,a.w⟩
  | .t,a => ⟨a.c+a.t,a.s,a.t,a.w⟩
  | .w,a => ⟨a.c+a.w,a.s,a.t,a.w⟩
  | .st,a => ⟨a.c+a.s,a.s,a.t+a.s,a.w⟩
  | .sw,a => ⟨a.c+a.s,a.s,a.t,a.w+a.s⟩
  | .tw,a => ⟨a.c+a.t,a.s,a.t,a.w+a.t⟩
def covered (check : A → A → A → Bool) : Cover → A → A → A → Bool
  | .leaf,d,e,z => check d e z
  | .fork k l r,d,e,z => covered check l (left k d) (left k e) (left k z) &&
                         covered check r (right k d) (right k e) (right k z)

theorem covered_sound {P : ℕ → ℕ → ℕ → Prop} {check : A → A → A → Bool}
    (base : ∀ d e z, check d e z=true → ∀ u v w, P (ev u v w d) (ev u v w e) (ev u v w z))
    (tree : Cover) (d e z : A) (ok : covered check tree d e z=true) (u v w : ℕ) :
    P (ev u v w d) (ev u v w e) (ev u v w z) := by
  induction tree generalizing d e z u v w with
  | leaf => exact base d e z ok u v w
  | fork k l r il ir =>
    simp only [covered,Bool.and_eq_true] at ok
    obtain ⟨hl,hr⟩ := ok
    cases k with
    | s =>
      cases u with
      | zero => simpa [left,ev] using il _ _ _ hl 0 v w
      | succ u => simpa [right,ev,Nat.mul_succ,add_assoc,add_left_comm,add_comm] using ir _ _ _ hr u v w
    | t =>
      cases v with
      | zero => simpa [left,ev] using il _ _ _ hl u 0 w
      | succ v => simpa [right,ev,Nat.mul_succ,add_assoc,add_left_comm,add_comm] using ir _ _ _ hr u v w
    | w =>
      cases w with
      | zero => simpa [left,ev] using il _ _ _ hl u v 0
      | succ w => simpa [right,ev,Nat.mul_succ,add_assoc,add_left_comm,add_comm] using ir _ _ _ hr u v w
    | st =>
      by_cases h : u≤v
      · obtain ⟨val,rfl⟩ := Nat.exists_eq_add_of_le h
        simpa [left,ev,Nat.add_mul,Nat.mul_add,add_assoc,add_left_comm,add_comm] using il _ _ _ hl u val w
      · obtain ⟨val,he⟩ := Nat.exists_eq_add_of_le (show v+1≤u by omega)
        subst u
        simpa [right,ev,Nat.add_mul,Nat.mul_add,Nat.mul_succ,add_assoc,add_left_comm,add_comm] using ir _ _ _ hr val v w
    | sw =>
      by_cases h : u≤w
      · obtain ⟨val,rfl⟩ := Nat.exists_eq_add_of_le h
        simpa [left,ev,Nat.add_mul,Nat.mul_add,add_assoc,add_left_comm,add_comm] using il _ _ _ hl u v val
      · obtain ⟨val,he⟩ := Nat.exists_eq_add_of_le (show w+1≤u by omega)
        subst u
        simpa [right,ev,Nat.add_mul,Nat.mul_add,Nat.mul_succ,add_assoc,add_left_comm,add_comm] using ir _ _ _ hr val v w
    | tw =>
      by_cases h : v≤w
      · obtain ⟨val,rfl⟩ := Nat.exists_eq_add_of_le h
        simpa [left,ev,Nat.add_mul,Nat.mul_add,add_assoc,add_left_comm,add_comm] using il _ _ _ hl u v val
      · obtain ⟨val,he⟩ := Nat.exists_eq_add_of_le (show w+1≤v by omega)
        subst v
        simpa [right,ev,Nat.add_mul,Nat.mul_add,Nat.mul_succ,add_assoc,add_left_comm,add_comm] using ir _ _ _ hr u val w

/- A necessary condition for some evaluation of a row to have exactly this digit span. -/
def possible (g : ℕ) (h : Row) : Bool :=
  (List.finRange 10).any fun i => (List.finRange 10).any fun j =>
    decide (i.val+g=j.val ∧ pick h i.val≠lit 0 ∧ pick h j.val≠lit 0) &&
      (List.finRange 10).all fun d => decide ((pick h d.val).c=0 ∨ (i.val≤d.val ∧ d.val≤j.val))

theorem possible_sound {x u v w g : ℕ} {h : Row} (input : represents x u v w h)
    (span : SmallEnds.Spans g (observed x)) : possible g h=true := by
  obtain ⟨i,j,edge,lo,hi,sup⟩ := span
  have nz (d : Fin 10) (pos : 0<observed x d) : pick h d.val≠lit 0 := by
    intro eq
    rw [input d,eq,ev_lit] at pos
    omega
  apply List.any_eq_true.mpr
  refine ⟨i,List.mem_finRange i,List.any_eq_true.mpr ⟨j,List.mem_finRange j,?_⟩⟩
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true ⟨edge,nz i lo,nz j hi⟩,List.all_eq_true.mpr ?_⟩
  intro d hd
  apply decide_eq_true
  by_cases eq : (pick h d.val).c=0
  · exact Or.inl eq
  · exact Or.inr (sup d ((input d) ▸ ev_pos (by omega : 0<(pick h d.val).c)))

def excludes3 (h : Row) : Bool :=
  match advanceRow h with
  | none => false
  | some i => (i == h) || match advanceRow i with
    | none => false
    | some j => (j == h) || !(possible 6 j) || match advanceRow j with
      | none => false
      | some k => different k h

theorem excludes3_sound {h : Row} (ok : excludes3 h=true) {x u v w : ℕ}
    (hx : represents x u v w h) (back : kaprekar (kaprekar (kaprekar x))=x)
    (span : SmallEnds.Spans 6 (observed (kaprekar (kaprekar x))))
    (ne : observed (kaprekar x) ≠ observed x)
    (w0 : (Nat.digits 10 (kaprekar x)).length = (Nat.digits 10 x).length)
    (w1 : (Nat.digits 10 (kaprekar (kaprekar x))).length = (Nat.digits 10 (kaprekar x)).length)
    (w2 : (Nat.digits 10 (kaprekar (kaprekar (kaprekar x)))).length =
      (Nat.digits 10 (kaprekar (kaprekar x))).length) : False := by
  cases e1 : advanceRow h with
  | none => simp [excludes3,e1] at ok
  | some i =>
    have h1 := next_sound e1 hx w0
    by_cases eq : i=h
    · subst i
      exact ne (funext fun d => (h1 d).trans (hx d).symm)
    cases e2 : advanceRow i with
    | none => simp [excludes3,e1,e2,eq] at ok
    | some j =>
      have h2 := next_sound e2 h1 w1
      by_cases eq2 : j=h
      · subst j
        have v : observed (kaprekar (kaprekar x))=observed x := funext fun d => (h2 d).trans (hx d).symm
        have v' := congrArg KaprekarHistogram.step v
        change KaprekarHistogram.step (KaprekarHistogram.hist _) = KaprekarHistogram.step (KaprekarHistogram.hist _) at v'
        simp only [KaprekarHistogram.step_hist,back] at v'
        exact ne v'.symm
      have good := possible_sound h2 span
      cases e3 : advanceRow j with
      | none => simp [excludes3,e1,e2,e3,eq,eq2,good] at ok
      | some k =>
        have h3 := next_sound e3 h2 w2
        rw [back] at h3
        exact different_sound (by simpa [excludes3,e1,e2,e3,eq,eq2,good] using ok) h3 hx


def six (d e z : A) : Row := [lit 0,lit 0,lit 0,plus (lit 1) d,plus (lit 1) e,
  plus (lit 1) e,plus (lit 1) d,lit 0,lit 0,z]
def Six (d e z : ℕ) : Fin 10 → ℕ := ![0,0,0,1+d,1+e,1+e,1+d,0,0,z]
theorem six_value (d e z : A) (u v w : ℕ) (i : Fin 10) :
    ev u v w (pick (six d e z) i.val) = Six (ev u v w d) (ev u v w e) (ev u v w z) i := by
  fin_cases i <;> simp [six,Six,pick]

theorem exclude_six (tree : Cover)
    (ok : covered (fun d e z => excludes3 (six d e z)) tree ⟨0,1,0,0⟩ ⟨0,0,1,0⟩ ⟨0,0,0,1⟩=true)
    (n d e z : ℕ) (live : KaprekarHistogram.HistPoint n (Six d e z))
    (span : SmallEnds.Spans 6 (KaprekarHistogram.step (KaprekarHistogram.step (Six d e z)))) : False := by
  let P := fun d e z : ℕ => KaprekarHistogram.HistPoint n (Six d e z) →
    SmallEnds.Spans 6 (KaprekarHistogram.step (KaprekarHistogram.step (Six d e z))) → False
  have leaf (d e z : A) (pass : excludes3 (six d e z)=true) (u v w : ℕ) :
      P (ev u v w d) (ev u v w e) (ev u v w z) := by
    intro live span
    obtain ⟨hp,he⟩ := KaprekarHistogram.point_backward live
    generalize hn : KaprekarHistogram.preceding (Six (ev u v w d) (ev u v w e) (ev u v w z))=x at hp he
    obtain ⟨back,notFix,w0,w1,w2⟩ := hp
    change kaprekar (kaprekar (kaprekar x))=x at back
    change kaprekar x≠x at notFix
    change numDigits x=n at w0
    change numDigits (kaprekar x)=n at w1
    change numDigits (kaprekar (kaprekar x))=n at w2
    have zero : kaprekar 0=0 := by decide
    have nx : x≠0 := by intro e; rw [e,zero] at notFix; exact notFix rfl
    have n1 : kaprekar x≠0 := by intro e; rw [e,zero,zero] at back; exact nx back.symm
    have n2 : kaprekar (kaprekar x)≠0 := by intro e; rw [e,zero] at back; exact nx back.symm
    simp only [numDigits,if_neg nx] at w0
    simp only [numDigits,if_neg n1] at w1
    simp only [numDigits,if_neg n2] at w2
    have dn := live.2.1
    rw [←he,KaprekarHistogram.step_hist] at dn
    rw [←he,KaprekarHistogram.step_hist,KaprekarHistogram.step_hist] at span
    apply excludes3_sound pass (x:=x) (u:=u) (v:=v) (w:=w) _ back span dn (w1.trans w0.symm)
      (w2.trans w1.symm) (by rw [back,w0,w2])
    intro i
    change KaprekarHistogram.hist x i = _
    rw [he,six_value]
  have all := covered_sound (P:=P) (check:=fun d e z => excludes3 (six d e z)) leaf tree _ _ _ ok d e z
  simpa [P,ev] using (show False from all (by simpa [ev] using live) (by simpa [ev] using span))

end SmallCube
end

section
open private KaprekarHistogram.step KaprekarHistogram.HistPoint from OMAReductions.R_oeis_a164735_R1

namespace SmallCube.PackedArea
private def kind : ℕ → SplitKind | 1 => .s | 2 => .t | 3 => .w | 4 => .st | 5 => .sw | 6 => .tw | _ => .s
private def readTiles : ℕ → ℕ → List Cover → List Cover
  | 0,_,stack => stack
  | n+1,bits,stack =>
    let k:=bits%8
    if k=0 then readTiles n (bits/8) (.leaf::stack) else
    match stack with
    | r::l::tail => readTiles n (bits/8) (.fork (kind k) l r::tail)
    | _ => []
private def decode (n data : ℕ) : Cover := (readTiles n data []).headD .leaf
abbrev Tile (test : A → A → A → Bool) (d e z : A) := {t : Cover // covered test t d e z=true}
def piece {test : A → A → A → Bool} {d e z : A} (n data : ℕ)
    (pass : covered test (decode n data) d e z=true := by decide +kernel) : Tile test d e z :=
  ⟨decode n data,pass⟩
def join {test : A → A → A → Bool} {d e z : A} (k : SplitKind)
    (l : Tile test (left k d) (left k e) (left k z)) (r : Tile test (right k d) (right k e) (right k z)) : Tile test d e z :=
  ⟨.fork k l.val r.val,Bool.and_eq_true_iff.mpr ⟨l.property,r.property⟩⟩
end SmallCube.PackedArea

namespace SmallCube.SixCert
private abbrev test := fun d e z => excludes3 (six d e z)
open SmallCube.PackedArea
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def checkedTree : Tile test ⟨0,1,0,0⟩ ⟨0,0,1,0⟩ ⟨0,0,0,1⟩ := (join .sw (join .w (piece 19 0x12190000c001800) (join .tw (join .w (join .st (piece 19 0x60502201008080) (join .s (piece 3 0x80) (piece 19 0x122012008090040))) (join .tw (join .w (join .s (piece 1 0x0) (join .st (piece 5 0x2040) (piece 19 0x124090010202400))) (join .sw (join .w (piece 3 0x40) (join .w (piece 1 0x0) (join .sw (join .sw (join .tw (join .tw (join .w (piece 5 0x1800) (join .w (piece 5 0x4040) (join .w (piece 3 0x100) (join .tw (join .tw (join .w (piece 1 0x0) (join .w (piece 1 0x0) (join .sw (piece 9 0x50d8040) (piece 13 0x3124800400)))) (piece 5 0x4100)) (piece 7 0x128a00))))) (join .st (piece 7 0x109000) (piece 13 0x5821001080))) (piece 15 0x12ca28029000)) (join .tw (join .tw (piece 9 0x3048080) (piece 13 0x4848003040)) (piece 15 0x124b28001000))) (piece 19 0x1860f30306c0400)))) (join .w (piece 19 0x124810012002040) (piece 19 0x124810012002040)))) (join .st (piece 5 0x4100) (join .s (piece 1 0x0) (join .st (piece 1 0x0) (join .sw (piece 5 0x3040) (join .sw (piece 5 0x3600) (piece 15 0x1650d8010600)))))))) (join .st (join .st (join .tw (join .sw (piece 9 0x3a02040) (piece 15 0x1106024010c0)) (piece 9 0x5603040)) (piece 19 0x1980e8cc0610080)) (join .st (join .s (piece 11 0x1980d8080) (join .st (join .sw (join .sw (join .w (piece 5 0x1800) (join .w (piece 3 0x100) (join .sw (join .sw (join .sw (join .tw (piece 13 0x36c0201200) (piece 13 0x4240104100)) (piece 19 0x1a0d06830003600)) (piece 11 0x1a0d06000)) (piece 7 0x1a0c00)))) (piece 7 0xf0600)) (piece 3 0xc0)) (join .sw (join .tw (join .sw (join .tw (join .w (piece 11 0x48402400) (join .w (piece 5 0x1080) (join .w (piece 1 0x0) (join .w (piece 1 0x0) (join .tw (join .sw (join .tw (join .sw (join .tw (join .w (piece 19 0x49080480092000) (join .w (piece 11 0x48402400) (piece 11 0xdb001080))) (piece 19 0x490c06c00db000)) (piece 7 0xdb000)) (piece 1 0x0)) (piece 1 0x0)) (piece 1 0x0)))))) (piece 11 0x48603600)) (piece 7 0xd8040)) (piece 11 0x1090010c0)) (piece 11 0x1980d8080)))) (join .sw (join .sw (join .tw (join .tw (join .w (piece 7 0x48080) (join .w (piece 5 0x1200) (join .tw (join .sw (join .tw (piece 19 0xd9200240048080) (piece 7 0x480c0)) (piece 5 0x3040)) (piece 5 0x1200)))) (piece 7 0x480c0)) (piece 13 0x42100480c0)) (piece 13 0x62180c1080)) (join .s (piece 3 0xc0) (join .st (piece 19 0x16b01b0080d8040) (join .sw (join .tw (piece 17 0x36c0048402400) (join .st (piece 17 0x62180db001080) (piece 11 0x48603600))) (join .st (join .sw (piece 19 0x1462180db001080) (piece 3 0xc0)) (join .tw (join .sw (piece 15 0x1836d8002040) (piece 5 0x20c0)) (piece 3 0xc0))))))))))) (join .tw (join .w (piece 3 0x80) (join .tw (piece 13 0x37860c0080) (piece 7 0xf0600))) (piece 7 0xf0600)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 22000000 in
theorem excluded (n d e z : ℕ) (v : KaprekarHistogram.HistPoint n (Six d e z)) (span : SmallEnds.Spans 6 (KaprekarHistogram.step (KaprekarHistogram.step (Six d e z)))) : False := exclude_six checkedTree.val checkedTree.property n d e z v span
end SmallCube.SixCert
end

section
open private KaprekarHistogram.step KaprekarHistogram.HistPoint KaprekarCycles.matching
  from OMAReductions.R_oeis_a164735_R1
namespace SmallEnds

set_option maxHeartbeats 1200000 in
theorem six_impossible {n : ℕ} {h : Hist} (v : KaprekarHistogram.HistPoint n h)
    (s : Source h) (b : KaprekarCycles.matching h) (H : hi s=6) (L : lo s=4) : False := by
  have total : hi s+lo s=10 := by omega
  have h0:=absent s total 0 (by decide) (by change 0<lo s; omega) (by change hi s<9; omega)
  have h1:=absent s total 1 (by decide) (by change 1<lo s; omega) (by change hi s<8; omega)
  have h2:=absent s total 2 (by decide) (by change 2<lo s; omega) (by change hi s<7; omega)
  have h3:=endpoint_present s total 3 (by decide) (Or.inl (by change 9-hi s=3; omega))
  have h4:=endpoint_present s total 4 (by decide) (Or.inr (by change lo s=4; omega))
  have span := source_span s
  rw [H] at span
  have row : h=SmallCube.Six (h 3-1) (h 4-1) (h 9) := by
    obtain ⟨b1,b2,b3,b4⟩ := b
    funext i
    fin_cases i <;> simp [SmallCube.Six] <;> omega
  exact SmallCube.SixCert.excluded n _ _ _ (row ▸ v) (row ▸ span)

/- These three specific incoming endpoint cases retain the whole registered problem. -/
set_option maxHeartbeats 1200000 in
def NoGap (H L : ℕ) := ∀ n h, KaprekarHistogram.HistPoint n h → KaprekarCycles.matching h →
  h 0=0 → ∀ s : Source h, hi s=H → lo s=L → False

set_option maxHeartbeats 1200000 in
def NoNineLoss := ∀ n h, KaprekarHistogram.HistPoint n h → KaprekarCycles.matching h →
  h 0=1 → KaprekarHistogram.step h 0=0 → h 4≤h 9-1 → ∀ s : Source h, hi s=9 → lo s=1 → False

set_option maxHeartbeats 1200000 in
theorem exact_remaining : OMA.R_oeis_a164735_R1.H1 ↔ NoGap 7 3 ∧ NoGap 8 2 ∧ NoNineLoss := by
  rw [SmallOrbit.exact_residual]
  constructor
  · rintro ⟨z,l⟩
    exact ⟨fun n h v b a _ _ _ => z n h v b a,fun n h v b a _ _ _ => z n h v b a,
      fun n h v b a o _ _ _ _ => l n h v b a o⟩
  · rintro ⟨g7,g8,g9⟩
    constructor
    · intro n h v b z
      obtain ⟨s⟩ := source v
      rcases zero_extrema v s b z with a|a|a
      · exact six_impossible v s b a.1 a.2
      · exact g7 n h v b z s a.1 a.2
      · exact g8 n h v b z s a.1 a.2
    · intro n h v b one loss
      obtain ⟨s⟩ := source v
      have ⟨H,L⟩ := one_extrema v s b one
      exact g9 n h v b one loss (loss_boundary v b one loss) s H L

end SmallEnds
end

section
open KaprekarHistogram
open private KaprekarHistogram.step KaprekarHistogram.HistPoint KaprekarCycles.matching
  KaprekarHistogram.gap KaprekarHistogram.base KaprekarHistogram.base_symmetric
  KaprekarHistogram.correction KaprekarHistogram.ascWord KaprekarHistogram.Lo
  KaprekarHistogram.Hi from OMAReductions.R_oeis_a164735_R1

namespace SmallMass
open SmallEnds

set_option maxHeartbeats 1400000 in
private def signed (r : ℕ) (w : List ℕ) : ℤ :=
  (w.map (fun d => if r ≤ d then (1:ℤ) else -1)).sum

set_option maxHeartbeats 1400000 in
private theorem append (r : ℕ) (l v : List ℕ) :
    signed r (l++v) = signed r l + signed r v := by simp [signed]

set_option maxHeartbeats 1400000 in
private theorem within (r : ℕ) (w : List ℕ) :
    -(w.length : ℤ)  ≤  signed r w ∧ signed r w  ≤  w.length := by
  induction w with
  | nil => simp [signed]
  | cons a w ih =>
    change _  ≤  (if r ≤ a then (1:ℤ) else -1) + signed r w ∧
      (if r ≤ a then (1:ℤ) else -1) + signed r w  ≤  _
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    split_ifs <;> omega

set_option maxHeartbeats 1400000 in
private theorem high (r : ℕ) (w : List ℕ) (bound : ∀ d ∈ w, r ≤ d) :
    signed r w=w.length := by
  induction w with
  | nil => simp [signed]
  | cons a w ih =>
    change (if r ≤ a then (1:ℤ) else -1) + signed r w = _
    rw [if_pos (bound _ (by simp)),ih (fun d hd => bound d (by simp [hd]))]
    simp <;> omega

set_option maxHeartbeats 1400000 in
private theorem low (r : ℕ) (w : List ℕ) (bound : ∀ d ∈ w, d<r) :
    signed r w=-(w.length : ℤ) := by
  induction w with
  | nil => simp [signed]
  | cons a w ih =>
    change (if r ≤ a then (1:ℤ) else -1) + signed r w = _
    rw [if_neg (Nat.not_le.mpr (bound _ (by simp))),ih (fun d hd => bound d (by simp [hd]))]
    simp

set_option maxHeartbeats 1400000 in
private theorem middle (r : ℕ) (l v : List ℕ) (k c : ℕ) (len : l.length=v.length)
    (sort : (l ++ (List.replicate k c ++ v)).Pairwise (·  ≤  ·)) :
    (k:ℤ)  ≤  signed r (l ++ (List.replicate k c ++ v)) ∨
      signed r (l ++ (List.replicate k c ++ v))  ≤  -(k:ℤ) := by
  by_cases zero : k=0
  · subst k; omega
  have m : c ∈ List.replicate k c := List.mem_replicate.mpr ⟨zero,rfl⟩
  obtain ⟨_,inside,cross⟩ := List.pairwise_append.mp sort
  obtain ⟨_,_,inner⟩ := List.pairwise_append.mp inside
  rw [append,append]
  by_cases pos : r ≤ c
  · left
    rw [high r v (fun d hd => pos.trans (inner c m d hd)), high r (List.replicate k c)
      (fun d hd => (List.mem_replicate.mp hd).2 ▸ pos),List.length_replicate]
    have a := (within r l).1
    omega
  · right
    rw [low r l (fun d hd => lt_of_le_of_lt (cross d hd c (List.mem_append_left _ m)) (by omega)),
      low r (List.replicate k c) (fun d hd => (List.mem_replicate.mp hd).2 ▸ (by omega : c<r)),List.length_replicate]
    have a := (within r v).2
    omega

set_option maxHeartbeats 1400000 in
def net (h : Fin 10 → ℤ) : ℤ := h 9+h 8+h 7+h 6+h 5-h 4-h 3-h 2-h 1-h 0
set_option maxHeartbeats 1400000 in
def mass (h : Hist) : ℤ := net (fun i => h i)
set_option maxHeartbeats 1400000 in
private def counts (w : List ℕ) (d : Fin 10) := w.count d.val

set_option maxHeartbeats 1400000 in
private theorem count_signed (w : List ℕ) (valid : ∀ d∈w, d<10) :
    signed 5 w=mass (counts w) ∧ signed 6 w=mass (counts w)-2*(counts w 5:ℤ) := by
  induction w with
  | nil => simp [signed,mass,net,counts]
  | cons a w ih =>
    obtain ⟨five,six⟩ := ih (fun d hd => valid d (by simp [hd]))
    have hd := valid a (by simp)
    change (if 5 ≤ a then (1:ℤ) else -1)+signed 5 w=_ ∧ (if 6 ≤ a then (1:ℤ) else -1)+signed 6 w=_
    rw [five,six]
    interval_cases a <;> simp [mass,net,counts,List.count_cons] <;> omega

set_option maxHeartbeats 1400000 in
private theorem valid_input {h : Hist} (s : Source h) :
    ∀ i ∈ KaprekarHistogram.ascWord s.ps s.k s.c, i<10 := by
  obtain ⟨ps,k,c,hn,leg,sort,_,_⟩ := s
  obtain ⟨p,t,rfl⟩ := List.exists_cons_of_ne_nil hn
  let w := KaprekarHistogram.Lo t ++ (List.replicate k c ++ KaprekarHistogram.Hi t.reverse)
  have form : KaprekarHistogram.ascWord (p::t) k c = p.1 :: (w ++ [p.2]) := by
    simp [w,KaprekarHistogram.ascWord,KaprekarHistogram.Lo,KaprekarHistogram.Hi,
      List.reverse_cons,List.map_append,List.append_assoc]
  rw [form] at sort
  have limit := leg p (by simp)
  intro i mem
  change i∈KaprekarHistogram.ascWord (p::t) k c at mem
  rw [form] at mem
  rcases List.mem_cons.mp mem with eq|inside
  · omega
  · rcases List.mem_append.mp inside with inner|last
    · have z := (List.pairwise_append.mp (List.pairwise_cons.mp sort).2).2.2 i inner p.2 (by simp)
      omega
    · simp only [List.mem_singleton] at last
      omega

set_option maxHeartbeats 1400000 in
theorem input_bounds {h : Hist} (s : Source h) :
    let a := KaprekarHistogram.step (KaprekarHistogram.step h)
    ((s.k:ℤ) ≤ mass a ∨ mass a  ≤  -(s.k:ℤ)) ∧
    ((s.k:ℤ) ≤ mass a-2*(a 5:ℤ) ∨ mass a-2*(a 5:ℤ)  ≤  -(s.k:ℤ)) := by
  let w := KaprekarHistogram.ascWord s.ps s.k s.c
  have eq : counts w = KaprekarHistogram.step (KaprekarHistogram.step h) := funext s.inputs
  have score := count_signed w (valid_input s)
  rw [eq] at score
  have q (r : ℕ) : (s.k:ℤ) ≤ signed r w ∨ signed r w  ≤  -(s.k:ℤ) :=
    middle r (KaprekarHistogram.Lo s.ps) (KaprekarHistogram.Hi s.ps.reverse) s.k s.c
      (by simp [KaprekarHistogram.Lo,KaprekarHistogram.Hi]) s.sorted
  exact ⟨score.1 ▸ q 5,score.2 ▸ q 6⟩

set_option maxHeartbeats 1400000 in
private theorem correction_cap : ∀ H L : Fin 10, 0<H.val → 0<L.val →
    let c := net (fun d => KaprekarHistogram.correction H.val L.val d.val)
    (-2 ≤ c ∧ c ≤ 2) := by decide +kernel

set_option maxHeartbeats 1400000 in
theorem output_bound {h : Hist} (s : Source h) : (s.k:ℤ)-2  ≤  mass h ∧ mass h  ≤  (s.k:ℤ)+2 := by
  obtain ⟨l,o,u⟩ := limits s
  let B := fun d : Fin 10 => KaprekarHistogram.base s.ps d.val
  let C := fun d : Fin 10 => KaprekarHistogram.correction (hi s) (lo s) d.val
  let K := fun d : Fin 10 => if d.val=9 then (s.k:ℤ) else 0
  have delta : -2 ≤ net C ∧ net C ≤ 2 :=
    correction_cap ⟨hi s,by omega⟩ ⟨lo s,by omega⟩ (by change 0 < hi s; omega) (by change 0 < lo s; omega)
  have each (d : Fin 10) : (h d:ℤ)=KaprekarHistogram.base s.ps d.val +
      (if d.val=9 then (s.k:ℤ) else 0)+KaprekarHistogram.correction (hi s) (lo s) d.val := by
    rw [←s.counts d]
    exact word_histogram s.ps s.k d.val s.hn
  have bnet : net B=0 := by
    let b := KaprekarHistogram.base s.ps
    change b 9+b 8+b 7+b 6+b 5-b 4-b 3-b 2-b 1-b 0=0
    have h0 : b 9=b 0 := KaprekarHistogram.base_symmetric s.ps s.legal 0 (by decide)
    have h1 : b 8=b 1 := KaprekarHistogram.base_symmetric s.ps s.legal 1 (by decide)
    have h2 : b 7=b 2 := KaprekarHistogram.base_symmetric s.ps s.legal 2 (by decide)
    have h3 : b 6=b 3 := KaprekarHistogram.base_symmetric s.ps s.legal 3 (by decide)
    have h4 : b 5=b 4 := KaprekarHistogram.base_symmetric s.ps s.legal 4 (by decide)
    omega
  have knet : net K=s.k := by simp [K,net]
  have eq : mass h=net B+net K+net C := by
    unfold mass net
    simp only [each,B,K,C]
    ring
  rw [eq,bnet,knet]; omega

set_option maxHeartbeats 1400000 in
theorem balanced_middle {h : Hist} (s : Source h) (sum : hi s+lo s=10) : h 9=h 0+s.k := by
  have row (d : Fin 10) : (h d:ℤ)=KaprekarHistogram.base s.ps d.val +
      (if d.val=9 then (s.k:ℤ) else 0) := by
    have b := word_histogram s.ps s.k d.val s.hn
    rw [s.counts d] at b
    change _ = _ + _ + KaprekarHistogram.correction (hi s) (lo s) d.val at b
    simp only [KaprekarHistogram.correction,show 10-hi s=lo s by omega,show 9-hi s=lo s-1 by omega] at b
    omega
  have y := row 9; have x := row 0
  have m := KaprekarHistogram.base_symmetric s.ps s.legal 0 (by decide)
  change (h 9:ℤ)=KaprekarHistogram.base s.ps 9+s.k at y
  change (h 0:ℤ)=KaprekarHistogram.base s.ps 0+0 at x
  simp only [Nat.sub_zero] at m
  omega

/- The middle block can grow by at most two per step anywhere on the cycle. -/
set_option maxHeartbeats 1400000 in
theorem middle_growth {n : ℕ} {h : Hist} (v : KaprekarHistogram.HistPoint n h)
    (s : Source h) (t : Source (KaprekarHistogram.step h)) : t.k ≤ s.k+2 := by
  let f := KaprekarHistogram.step
  have cycle : f (f (f h))=h := v.1
  have raw := (input_bounds t).1
  change (t.k:ℤ) ≤ mass (f (f (f h))) ∨ mass (f (f (f h))) ≤ -(t.k:ℤ) at raw
  rw [cycle] at raw
  have limit := output_bound s
  omega

/- In a one-zero cycle that loses its zero, E lies within two of 0 or of Z. -/
set_option maxHeartbeats 1400000 in
theorem boundary_strip {n : ℕ} {h : Hist} (v : KaprekarHistogram.HistPoint n h)
    (b : KaprekarCycles.matching h) (one : h 0=1) (loss : KaprekarHistogram.step h 0=0) :
    h 4 ≤ 2 ∨ h 9-1-h 4 ≤ 2 := by
  let f := KaprekarHistogram.step
  have cycle : f (f (f h))=h := v.1
  obtain ⟨s⟩ := source v
  obtain ⟨t⟩ := source (SmallOrbit.rotate_live v)
  obtain ⟨u⟩ := source (SmallOrbit.rotate_live (SmallOrbit.rotate_live v))
  change Source (f h) at t
  change Source (f (f h)) at u
  have kt := (input_bounds t).2
  change (t.k:ℤ) ≤ mass (f (f (f h)))-2*((f (f (f h)) 5):ℤ) ∨
    mass (f (f (f h)))-2*((f (f (f h)) 5):ℤ) ≤ -(t.k:ℤ) at kt
  rw [cycle] at kt
  have ku := (input_bounds u).1
  change (u.k:ℤ)  ≤  mass (f (f (f (f h)))) ∨ mass (f (f (f (f h)))) ≤ -(u.k:ℤ) at ku
  rw [cycle] at ku
  have ks := (input_bounds s).1
  change (s.k:ℤ)  ≤  mass (f (f h)) ∨ mass (f (f h)) ≤ -(s.k:ℤ) at ks
  have m1 := output_bound t; have m2 := output_bound u
  have length := balanced_middle s (complementary v s b).2
  have bd := loss_boundary v b one loss
  obtain ⟨bb,bc,bd',be⟩ := b
  have mh : mass h = (h 9:ℤ)-h 0 := by simp only [mass,net,bb,bc,bd',be]; ring
  rw [mh] at kt
  have a2 : (s.k:ℤ) ≤ (u.k:ℤ)+2 := by omega
  have a1 : (u.k:ℤ) ≤ (t.k:ℤ)+2 := by omega
  omega

end SmallMass
end

section
open private KaprekarHistogram.step KaprekarHistogram.gap KaprekarHistogram.ascWord
  KaprekarHistogram.Lo KaprekarHistogram.Hi from OMAReductions.R_oeis_a164735_R1
namespace SmallRanks
open SmallEnds
set_option maxHeartbeats 1200000 in
def pref (h : Hist) : ℕ → ℕ
  | 0 => 0
  | i+1 => pref h i + if b : i < 10 then h ⟨i,b⟩ else 0
set_option maxHeartbeats 1200000 in
private def below (w : List ℕ) (r : ℕ) := w.countP (fun d => decide (d < r))
set_option maxHeartbeats 1200000 in
private theorem succ_below (w : List ℕ) (r : ℕ) : below w (r+1)=below w r+w.count r := by
  induction w with
  | nil => simp [below]
  | cons a w ih =>
    simp only [below,List.countP_cons,List.count_cons,beq_iff_eq,decide_eq_true_eq] at ih ⊢
    split_ifs  <;> omega

set_option maxHeartbeats 1200000 in
private theorem rank (l v : List ℕ) (d : ℕ) (sort : (l++d::v).Pairwise (·  ≤  ·)) :
    below (l++d::v) d  ≤  l.length ∧ l.length+1  ≤  below (l++d::v) (d+1) := by
  obtain ⟨_,r,cross⟩ := List.pairwise_append.mp sort
  have ⟨head,_⟩ := List.pairwise_cons.mp r
  have rem : below v d=0 := by
    apply List.countP_eq_zero.mpr
    intro e he
    have := head e he
    simpa using (show ¬e < d by omega)
  have left : below l (d+1)=l.length := by
    apply List.countP_eq_length.mpr
    intro e he
    exact decide_eq_true (show e < d+1 by have := cross e he d (by simp); omega)
  have bound : below l d  ≤  l.length := List.countP_le_length
  unfold below at rem left bound ⊢
  rw [List.countP_append,List.countP_append,List.countP_cons,List.countP_cons]
  simp only [decide_eq_true_eq,lt_self_iff_false,if_false,rem,add_zero,Nat.lt_succ_self,if_true,left]
  omega

set_option maxHeartbeats 1200000 in
theorem input_prefix {h : Hist} (s : Source h) (a : ℕ) (bound : a ≤ 10) :
    pref (KaprekarHistogram.step (KaprekarHistogram.step h)) a =
      below (KaprekarHistogram.ascWord s.ps s.k s.c) a := by
  induction a with
  | zero => simp [pref,below]
  | succ i ih =>
    have lt : i < 10 := by omega
    rw [pref,dif_pos lt,ih (by omega),succ_below,←s.inputs]

/- With S paired digits on each side, the last unequal pair occupies ranks
S and S+k+1. The k digits between those ranks are equal. -/
set_option maxHeartbeats 1200000 in
theorem inner_ranks {h : Hist} (s : Source h) :
    let p := pref (KaprekarHistogram.step (KaprekarHistogram.step h))
    let S := s.ps.length
    ∃ i j m : ℕ, i+lo s=j ∧ i ≤ m ∧ m ≤ j ∧ j < 10 ∧
      p i < S ∧ S ≤ p (i+1) ∧ p j ≤ S+s.k ∧ S+s.k+1 ≤ p (j+1) ∧
      p m ≤ S ∧ S+s.k ≤ p (m+1) := by
  let w := KaprekarHistogram.ascWord s.ps s.k s.c
  let t := s.ps.dropLast
  let last := s.ps.getLast s.hn
  have form : s.ps=t++[last] := (List.dropLast_append_getLast s.hn).symm
  let l := KaprekarHistogram.Lo t
  let r := KaprekarHistogram.Hi t.reverse
  have shape : w=l++last.1::(List.replicate s.k s.c ++ last.2::r) := by
    dsimp [w,l,r]
    rw [form]
    simp [KaprekarHistogram.ascWord,KaprekarHistogram.Lo,KaprekarHistogram.Hi,List.reverse_append,List.append_assoc]
  let a := l ++ (last.1 :: List.replicate s.k s.c)
  have tail : w=a++last.2::r := by simp [a,shape,List.append_assoc]
  have order : w.Pairwise (·  ≤  ·) := s.sorted
  have pre := rank l (List.replicate s.k s.c ++ last.2::r) last.1 (shape ▸ order)
  rw [←shape] at pre
  have post := rank a r last.2 (tail ▸ order)
  rw [←tail] at post
  have len : s.ps.length=l.length+1 := by
    change s.ps.length=(KaprekarHistogram.Lo t).length+1
    rw [form]; simp [KaprekarHistogram.Lo]
  have alen : a.length=s.ps.length+s.k := by simp [a,len]; omega
  have legal := s.legal last (List.getLast_mem s.hn)
  have di : last.1+lo s=last.2 := by change last.1 + (last.2-last.1)=last.2; omega
  have middle : ∃ m, last.1 ≤ m ∧ m ≤ last.2 ∧ below w m ≤ s.ps.length ∧
      s.ps.length+s.k ≤ below w (m+1) := by
    by_cases z : s.k=0
    · exact ⟨last.1,le_rfl,by omega,by omega,by omega⟩
    · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero z
      let b := l++[last.1]
      have first : w=b++s.c::(List.replicate k s.c++last.2::r) := by
        simp [b,shape,hk,List.replicate_succ,List.append_assoc]
      have final : w=(b++List.replicate k s.c)++s.c::(last.2::r) := by
        simp [b,shape,hk,List.replicate_succ',List.append_assoc]
      have leftRank := rank b _ s.c (first ▸ order)
      have rightRank := rank (b++List.replicate k s.c) _ s.c (final ▸ order)
      rw [←first] at leftRank
      rw [←final] at rightRank
      have lmem : last.1∈b := by simp [b]
      have lr := (List.pairwise_append.mp (first ▸ order)).2.2 last.1 lmem s.c (by simp)
      have rr := (List.pairwise_cons.mp (List.pairwise_append.mp (final ▸ order)).2.1).1 last.2 (by simp)
      simp only [b,List.length_append,List.length_singleton,List.length_replicate] at leftRank rightRank
      exact ⟨s.c,lr,rr,by omega,by omega⟩
  obtain ⟨m,im,mj,ml,mr⟩ := middle
  have atRank (d : ℕ) (bd : d≤10) : pref (KaprekarHistogram.step (KaprekarHistogram.step h)) d = below w d :=
    input_prefix s d bd
  refine ⟨last.1,last.2,m,di,im,mj,by omega,?_,?_,?_,?_,?_,?_⟩ <;>
    rw [atRank _ (by omega)] <;> omega

end SmallRanks
end

section
open SmallEnds SmallRanks KaprekarHistogram OMA.S_oeis_a164735
open private KaprekarHistogram.hist KaprekarHistogram.gap KaprekarHistogram.base KaprekarHistogram.ascWord
  KaprekarHistogram.Lo KaprekarHistogram.Hi KaprekarHistogram.step KaprekarHistogram.HistPoint
  KaprekarHistogram.Legal KaprekarHistogram.preceding KaprekarHistogram.point_backward
  from OMAReductions.R_oeis_a164735_R1
namespace SmallRankBridge
set_option maxHeartbeats 1400000 in
private def hit (a d : ℕ) : ℤ := (if a=d then 1 else 0)+(if 9-a=d then 1 else 0)
set_option maxHeartbeats 1400000 in
private theorem countHits : ∀ g : Fin 10,
    hit g 0+hit g 1+hit g 2+hit g 3+hit g 4=1 := by decide +kernel
set_option maxHeartbeats 1400000 in
private theorem base_five (ps : List (ℕ×ℕ)) (legal : KaprekarHistogram.Legal ps) :
    let b := KaprekarHistogram.base ps
    b 0+b 1+b 2+b 3+b 4=ps.length := by
  induction ps with
  | nil => simp [KaprekarHistogram.base]
  | cons p xs ih =>
    have ih' := ih (fun q hq => legal q (by simp [hq]))
    have g := legal p (by simp)
    have bound : KaprekarHistogram.gap p<10 := by unfold KaprekarHistogram.gap; omega
    have tiny := countHits ⟨KaprekarHistogram.gap p,bound⟩
    change hit (KaprekarHistogram.gap p) 0+hit (KaprekarHistogram.gap p) 1+hit (KaprekarHistogram.gap p) 2+hit (KaprekarHistogram.gap p) 3+hit (KaprekarHistogram.gap p) 4=1 at tiny
    have inc (i : ℕ) : KaprekarHistogram.base (p::xs) i =
        KaprekarHistogram.base xs i+hit (KaprekarHistogram.gap p) i := by
      simp only [KaprekarHistogram.base,hit,List.map_cons,List.count_cons,beq_iff_eq]
      split_ifs <;> omega
    dsimp only at ih' ⊢
    rw [inc,inc,inc,inc,inc,List.length_cons,Nat.cast_add,Nat.cast_one]
    omega

set_option maxHeartbeats 1400000 in
theorem source_pair_count {h : Hist} (s : Source h) (sum : hi s+lo s=10) :
    s.ps.length=pref h 5 := by
  have b (d : Fin 10) (hd : d.val<9) : (h d : ℤ)=KaprekarHistogram.base s.ps d.val := by
    have f := congrArg (fun x : ℕ => (x:ℤ)) (SmallEnds.bulk s sum d hd)
    simpa only [KaprekarHistogram.base,Nat.cast_add] using f
  have b0 : (h 0:ℤ)=KaprekarHistogram.base s.ps 0 := b 0 (by decide)
  have b1 : (h 1:ℤ)=KaprekarHistogram.base s.ps 1 := b 1 (by decide)
  have b2 : (h 2:ℤ)=KaprekarHistogram.base s.ps 2 := b 2 (by decide)
  have b3 : (h 3:ℤ)=KaprekarHistogram.base s.ps 3 := b 3 (by decide)
  have b4 : (h 4:ℤ)=KaprekarHistogram.base s.ps 4 := b 4 (by decide)
  have total := base_five s.ps s.legal
  change _+_+_+_+_=(s.ps.length:ℤ) at total
  change s.ps.length=0+h 0+h 1+h 2+h 3+h 4
  omega

set_option maxHeartbeats 1400000 in
theorem source_length {h : Hist} (s : Source h) :
    pref (KaprekarHistogram.step (KaprekarHistogram.step h)) 10 = 2*s.ps.length+s.k := by
  rw [input_prefix s 10 (by decide)]
  have eq : SmallRanks.below (KaprekarHistogram.ascWord s.ps s.k s.c) 10 =
      (KaprekarHistogram.ascWord s.ps s.k s.c).length :=
    List.countP_eq_length.mpr (fun d hd => decide_eq_true (SmallMass.valid_input s d hd))
  rw [eq]
  simp [KaprekarHistogram.ascWord,KaprekarHistogram.Lo,KaprekarHistogram.Hi]
  omega

set_option maxHeartbeats 1400000 in
private theorem digit_prefix (w : List ℕ) (a : ℕ) (ha : a≤10) :
    pref (fun d : Fin 10 => w.count d.val) a=SmallRanks.below w a := by
  induction a with
  | zero => simp [pref,SmallRanks.below]
  | succ i ih =>
    have lt : i<10 := by omega
    rw [pref,dif_pos lt,ih (by omega),SmallRanks.succ_below]

set_option maxHeartbeats 1400000 in
theorem live_width {n : ℕ} {h : Hist} (v : KaprekarHistogram.HistPoint n h) : pref h 10=n := by
  obtain ⟨hp,he⟩ := KaprekarHistogram.point_backward v
  generalize hn : KaprekarHistogram.preceding h=x at hp he
  obtain ⟨_,nx,width,_,_⟩ := hp
  change kaprekar x≠x at nx
  change numDigits x=n at width
  have zero : kaprekar 0=0 := by decide
  have nonzero : x≠0 := by intro ex; rw [ex,zero] at nx; exact nx rfl
  simp only [numDigits,if_neg nonzero] at width
  rw [←he]
  change pref (fun d : Fin 10 => (Nat.digits 10 x).count d.val) 10=n
  rw [digit_prefix _ 10 (by decide),←width]
  exact List.countP_eq_length.mpr (fun d hd => decide_eq_true (Nat.digits_lt_base (by decide) hd))

end SmallRankBridge
end

section
/-! Signed forms on the unbounded orthant of five digit-count parameters.
The cut witnesses give actual nonnegative combinations of path assumptions. -/
namespace CoverAffine
structure F where
  k : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  z : ℤ
  deriving DecidableEq, Inhabited, Repr
structure Point where
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  z : ℕ
def lit (n : ℤ) : F := ⟨n,0,0,0,0,0⟩
def add (a b : F) : F := ⟨a.k+b.k,a.b+b.b,a.c+b.c,a.d+b.d,a.e+b.e,a.z+b.z⟩
def sub (a b : F) : F := ⟨a.k-b.k,a.b-b.b,a.c-b.c,a.d-b.d,a.e-b.e,a.z-b.z⟩
def scale (n : ℕ) (a : F) : F := ⟨n*a.k,n*a.b,n*a.c,n*a.d,n*a.e,n*a.z⟩
def notGe (a : F) := sub (lit (-1)) a
def ev (x : Point) (a : F) : ℤ := a.k+a.b*x.b+a.c*x.c+a.d*x.d+a.e*x.e+a.z*x.z
@[simp] theorem ev_lit (x : Point) (n : ℤ) : ev x (lit n)=n := by simp [ev,lit]
@[simp] theorem ev_add (x : Point) (a b : F) : ev x (add a b)=ev x a + ev x b := by simp [ev,add]; ring
@[simp] theorem ev_sub (x : Point) (a b : F) : ev x (sub a b)=ev x a - ev x b := by simp [ev,sub]; ring
@[simp] theorem ev_scale (x : Point) (n : ℕ) (a : F) : ev x (scale n a)=(n:ℤ)*ev x a := by simp [ev,scale]; ring
def positive (a : F) := decide (0≤a.k ∧ 0≤a.b ∧ 0≤a.c ∧ 0≤a.d ∧ 0≤a.e ∧ 0≤a.z)
theorem positive_sound {a : F} (h : positive a=true) (x : Point) : 0 ≤ ev x a := by
  obtain ⟨k,b,c,d,e,z⟩ := of_decide_eq_true h
  unfold ev
  positivity

abbrev Path := List F
def Holds (x : Point) (p : Path) := ∀ f∈p, 0 ≤ ev x f
abbrev W := ℕ × List (ℕ × ℕ)
def retrieve (p : Path) (i : ℕ) := p[i]?.getD (lit 0)
theorem retrieve_nonneg {x : Point} {p : Path} (hp : Holds x p) (i : ℕ) : 0 ≤ ev x (retrieve p i) := by
  by_cases h : i<p.length
  · simpa [retrieve,List.getElem?_eq_getElem h] using hp _ (List.getElem_mem h)
  · simp [retrieve,List.getElem?_eq_none (by omega : p.length ≤ i)]
def minusPremises (p : Path) (q : F) : List (ℕ×ℕ) → F
  | [] => q
  | (i,n)::r => minusPremises p (sub q (scale n (retrieve p i))) r
theorem residual_le {x : Point} {p : Path} (hp : Holds x p) (q : F) (w : List (ℕ×ℕ)) :
    ev x (minusPremises p q w) ≤ ev x q := by
  induction w generalizing q with
  | nil => rfl
  | cons a r ih =>
    obtain ⟨i,n⟩ := a
    apply (ih (sub q (scale n (retrieve p i)))).trans
    simp only [ev_sub,ev_scale]
    have h := mul_nonneg (Int.natCast_nonneg n) (retrieve_nonneg hp i)
    omega
def entails (p : Path) (q : F) (w : W) : Bool :=
  decide (0<w.1) && positive (minusPremises p (scale w.1 q) w.2)
theorem entails_sound {x : Point} {p : Path} {q : F} {w : W}
    (hp : Holds x p) (ok : entails p q w=true) : 0 ≤ ev x q := by
  have ⟨nn,rest⟩ := Bool.and_eq_true_iff.mp ok
  have nonneg := (positive_sound rest x).trans (residual_le hp _ _)
  rw [ev_scale] at nonneg
  exact nonneg_of_mul_nonneg_right nonneg (by exact_mod_cast of_decide_eq_true nn : 0<(w.1:ℤ))

def claims (p : Path) : List F → List W → Bool
  | [],ws => ws.isEmpty
  | q::qs,ws => if positive q then claims p qs ws else
    match ws with
    | [] => false
    | w::rest => entails p q w && claims p qs rest
theorem claims_sound {x : Point} {p : Path} (hp : Holds x p) (qs : List F) (ws : List W)
    (ok : claims p qs ws=true) : Holds x qs := by
  induction qs generalizing ws with
  | nil => simp [Holds]
  | cons q qs ih =>
    by_cases pos : positive q=true
    · simp only [claims,pos,if_true] at ok
      exact List.forall_mem_cons.mpr ⟨positive_sound pos x,ih ws ok⟩
    · cases ws with
      | nil => simp [claims,pos] at ok
      | cons w rest =>
        have divided : entails p q w=true ∧ claims p qs rest=true := by simpa [claims,pos] using ok
        exact List.forall_mem_cons.mpr ⟨entails_sound hp divided.1,ih rest divided.2⟩

abbrev Row := List F
def cell (h : Row) (i : ℕ) := retrieve h i
def represents (x : Point) (r : Row) (h : Fin 10 → ℕ) := ∀ d : Fin 10, ev x (cell r d.val)=(h d:ℤ)
def signEq (a b : F) := [sub a b,sub b a]
theorem signEq_sound {x : Point} {a b : F} (h : Holds x (signEq a b)) : ev x a=ev x b := by
  have l:=h (sub a b) (by simp [signEq]); have r:=h (sub b a) (by simp [signEq])
  simp only [ev_sub] at l r; omega

theorem holds_append {x : Point} {p q : Path} (hp : Holds x p) (hq : Holds x q) : Holds x (p++q) :=
  List.forall_mem_append.mpr ⟨hp,hq⟩

end CoverAffine
end

section
open SmallEnds SmallRanks SmallRankBridge
open private KaprekarHistogram.step KaprekarHistogram.HistPoint KaprekarCycles.matching
  from OMAReductions.R_oeis_a164735_R1
namespace OrbitRules
abbrev step := KaprekarHistogram.step
abbrev live := KaprekarHistogram.HistPoint
abbrev balanced := KaprekarCycles.matching

def Center (h : Hist) (S Z slack : ℕ) := Z ≤ 2*slack ∨
  ∃ d : Fin 10, pref h d.val ≤ S+slack ∧ S+Z ≤ pref h (d.val+1)+slack

def EndRanks (h : Hist) (S Z H L : ℕ) := ∃ (a : Fin 10) (i m : ℕ),
  a.val+H < 10 ∧ 0 < h a ∧ (∃ hi : Fin 10, hi.val=a.val+H ∧ 0 < h hi) ∧
  (∀ d : Fin 10, d.val < a.val ∨ a.val+H < d.val → h d=0) ∧
  a.val ≤ i ∧ i+L ≤ a.val+H ∧ i ≤ m ∧ m ≤ i+L ∧
  pref h i < S ∧ S ≤ pref h (i+1) ∧ pref h (i+L) ≤ S+Z ∧ S+Z+1 ≤ pref h (i+L+1) ∧
  pref h m ≤ S ∧ S+Z ≤ pref h (m+1)

private theorem center_of_source {h : Hist} (s : Source h) (S Z slack : ℕ)
    (width : 2*s.ps.length+s.k = 2*S+Z) (growth : Z ≤ s.k+2*slack) :
    Center (step (step h)) S Z slack := by
  obtain ⟨i,j,m,_,_,mj,lim,_,_,_,_,a,b⟩ := inner_ranks s
  change pref (step (step h)) m ≤ _ at a
  change _ ≤ pref (step (step h)) (m+1) at b
  exact Or.inr ⟨⟨m,by omega⟩,by change pref _ m ≤ _; omega,by change _ ≤ pref _ (m+1)+slack; omega⟩

theorem ends {h : Hist} (s : Source h) (H L : ℕ) (hh : hi s=H) (ll : lo s=L) :
    EndRanks (step (step h)) s.ps.length s.k H L := by
  obtain ⟨a,b,outer,ha,hb,sup⟩ := source_span s
  rw [hh] at outer
  obtain ⟨i,j,m,inner,im,mj,ltj,il,ir,jl,jr,ml,mr⟩ := inner_ranks s
  rw [ll] at inner
  let u := step (step h)
  let I : Fin 10 := ⟨i,by omega⟩
  let J : Fin 10 := ⟨j,ltj⟩
  have pi : 0 < u I := by
    have pp : pref u (i+1)=pref u i+u I := by rw [pref,dif_pos I.isLt]
    change pref u i < _ at il; change _ ≤ pref u (i+1) at ir
    omega
  have pj : 0 < u J := by
    have pp : pref u (j+1)=pref u j+u J := by rw [pref,dif_pos J.isLt]
    change pref u j ≤ _ at jl; change _ ≤ pref u (j+1) at jr
    omega
  have lb := (sup I pi).1; have ub := (sup J pj).2
  change a.val ≤ i at lb; change j ≤ b.val at ub
  refine ⟨a,i,m,by omega,ha,⟨b,outer.symm,hb⟩,?_,lb,by omega,im,by omega,il,ir,?_,?_,ml,mr⟩
  · intro d outside
    by_contra! positive
    have limits := sup d (Nat.pos_of_ne_zero positive)
    omega
  · rw [inner]; exact jl
  · rw [inner]; exact jr

structure Conditions (H L n : ℕ) (h : Hist) (S Z : ℕ) : Prop where
  orbit : live n h
  size : S = pref h 5
  surplus : Z = h 9-h 0
  center₀ : Center h S Z 2
  center₁ : Center (step h) S Z 1
  cap₁ : step h 0 ≤ if H=9 then 0 else 1
  cap₂ : step (step h) 0 ≤ 1
  floor₂ : H=9 → 1 ≤ step (step h) 0
  finalRank : EndRanks (step (step h)) S Z H L

theorem conditions {H L n : ℕ} {h : Hist} (v : live n h) (_bal : balanced h)
    (small : h 0 ≤ 1) (loss : H=9 → step h 0=0)
    (s : Source h) (large : hi s=H) (little : lo s=L) (total : H+L=10) :
    Conditions H L n h (pref h 5) (h 9-h 0) := by
  let f := step
  have cyc : f (f (f h))=h := v.1
  have v₁ := SmallOrbit.rotate_live v
  have v₂ := SmallOrbit.rotate_live v₁
  obtain ⟨t⟩ := source v₁
  obtain ⟨u⟩ := source v₂
  change Source (f h) at t
  change Source (f (f h)) at u
  have v₃ := SmallOrbit.rotate_live v₂
  have sum : hi s+lo s=10 := by omega
  have pair := source_pair_count s sum
  have middle := SmallMass.balanced_middle s sum
  have Z : h 9-h 0=s.k := by omega
  have N : n=2*s.ps.length+s.k := (live_width v₂).symm.trans (source_length s)
  have nt : 2*t.ps.length+t.k=n := (source_length t).symm.trans (live_width v₃)
  have nu : 2*u.ps.length+u.k=n := (source_length u).symm.trans (live_width (SmallOrbit.rotate_live v₃))
  have g1 := SmallMass.middle_growth v₁ t u
  have g2 : s.k ≤ u.k+2 := by
    have rs : ∃ r : Source (f (f (f h))), r.k=s.k := by rw [cyc]; exact ⟨s,rfl⟩
    obtain ⟨r,e⟩ := rs
    have g := SmallMass.middle_growth v₂ u r
    omega
  have c0:=center_of_source t (pref h 5) s.k 2 (by omega) (by omega)
  have c1:=center_of_source u (pref h 5) s.k 1 (by omega) (by omega)
  change Center (f (f (f h))) _ _ _ at c0
  change Center (f (f (f (f h)))) _ _ _ at c1
  rw [cyc] at c0 c1
  have b₁ : f h 0 ≤ 1 := by
    have z := (SmallOrbit.first_edge v).1
    change (2 ≤ f h 0) → f h 0 ≤ h 0 at z
    omega
  have b₂ : f (f h) 0 ≤ 1 := by
    have z := (SmallOrbit.first_edge v₁).1
    change (2 ≤ f (f h) 0) → f (f h) 0 ≤ f h 0 at z
    omega
  refine ⟨v,rfl,rfl,Z.symm ▸ c0,Z.symm ▸ c1,?_,b₂,?_,?_⟩
  · by_cases e : H=9
    · simp [e,loss e]
    · simpa [e] using b₁
  · intro nine
    obtain ⟨a,b,eq,pa,_,_⟩:=source_span s
    have lo0 : a=0 := Fin.ext (by change a.val=0; have aa:=b.isLt; omega)
    rw [lo0] at pa
    exact pa
  · rw [Z,←pair]; exact ends s H L large little

end OrbitRules
end

section
open CoverAffine SmallEnds SmallRanks
namespace CoverInputs
structure Config where
  H : ℕ
  L : ℕ
  row : Row
  S : F
  Z : F
def rowPrefix (r : Row) : ℕ → F
  | 0 => lit 0
  | n+1 => add (rowPrefix r n) (cell r n)

theorem rowPrefix_sound {x : Point} {r : Row} {h : Hist} (rep : represents x r h) {d : ℕ}
    (hd : d ≤ 10) : ev x (rowPrefix r d)=(pref h d:ℤ) := by
  induction d with
  | zero => simp [rowPrefix,pref]
  | succ d ih =>
    have lt : d < 10 := by omega
    simp only [rowPrefix,ev_add,pref,dif_pos lt,Nat.cast_add]
    rw [ih (by omega), rep ⟨d,lt⟩]
def B : F := ⟨0,1,0,0,0,0⟩
def C : F := ⟨0,0,1,0,0,0⟩
def D : F := ⟨0,0,0,1,0,0⟩
def E : F := ⟨0,0,0,0,1,0⟩
def U : F := ⟨0,0,0,0,0,1⟩
def inc (f : F) := add (lit 1) f
def mkCfg (H L : ℕ) (r : Row) (z : F) : Config := ⟨H,L,r,rowPrefix r 5,z⟩
def seven := mkCfg 7 3 [lit 0,lit 0,inc C,inc D,E,E,inc D,inc C,lit 0,U] U
def eight := mkCfg 8 2 [lit 0,inc B,inc C,D,E,E,D,inc C,inc B,U] U
def nine := mkCfg 9 1 [lit 1,inc B,C,D,E,E,D,C,inc B,inc (add E U)] (add E U)

structure Instance (cfg : Config) (x : Point) (n : ℕ) (h : Hist) : Prop where
  conditions : OrbitRules.Conditions cfg.H cfg.L n h (pref h 5) (h 9-h 0)
  start : represents x cfg.row h
  pairs : ev x cfg.S=(pref h 5:ℤ)
  surplus : ev x cfg.Z=((h 9-h 0:ℕ):ℤ)

private theorem params {H L : ℕ} {r : Row} {z : F} {x : Point} {n : ℕ} {h : Hist}
    (conds : OrbitRules.Conditions H L n h (pref h 5) (h 9-h 0))
    (rep : represents x r h) (sur : ev x z=((h 9-h 0:ℕ):ℤ)) : Instance (mkCfg H L r z) x n h :=
  ⟨conds,rep,rowPrefix_sound rep (by decide),sur⟩

theorem seven_root {n : ℕ} {h : Hist} (v : OrbitRules.live n h) (bal : OrbitRules.balanced h)
    (zero : h 0=0) (s : Source h) (H : hi s=7) (L : lo s=3) : ∃ x, Instance seven x n h := by
  have c:=OrbitRules.conditions v bal (by omega) (by omega) s H L (by decide)
  have total : hi s+lo s=10 := by omega
  have a:=absent s total 1 (by decide) (by change 1 < lo s; omega) (by change hi s < 8; omega)
  have b:=endpoint_present s total 2 (by decide) (Or.inl (by change 9-hi s=2; omega))
  have d:=endpoint_present s total 3 (by decide) (Or.inr (by change lo s=3; omega))
  obtain ⟨b1,b2,b3,b4⟩:=bal
  refine ⟨⟨0,h 2-1,h 3-1,h 4,h 9⟩,params c ?_ ?_⟩
  · intro i
    fin_cases i <;> simp [cell,retrieve,inc,C,D,E,U,ev,lit,add] <;> omega
  · simp [U,ev,zero]
theorem eight_root {n : ℕ} {h : Hist} (v : OrbitRules.live n h) (bal : OrbitRules.balanced h)
    (zero : h 0=0) (s : Source h) (H : hi s=8) (L : lo s=2) : ∃ x, Instance eight x n h := by
  have c:=OrbitRules.conditions v bal (by omega) (by omega) s H L (by decide)
  have total : hi s+lo s=10 := by omega
  have b:=endpoint_present s total 1 (by decide) (Or.inl (by change 9-hi s=1; omega))
  have d:=endpoint_present s total 2 (by decide) (Or.inr (by change lo s=2; omega))
  obtain ⟨b1,b2,b3,b4⟩:=bal
  refine ⟨⟨h 1-1,h 2-1,h 3,h 4,h 9⟩,params c ?_ ?_⟩
  · intro i
    fin_cases i <;> simp [cell,retrieve,inc,B,C,D,E,U,ev,lit,add] <;> omega
  · simp [U,ev,zero]
theorem nine_root {n : ℕ} {h : Hist} (v : OrbitRules.live n h) (bal : OrbitRules.balanced h)
    (one : h 0=1) (loss : OrbitRules.step h 0=0) (edge : h 4 ≤ h 9-1)
    (s : Source h) (H : hi s=9) (L : lo s=1) : ∃ x, Instance nine x n h := by
  have c:=OrbitRules.conditions v bal (by omega) (fun _ => loss) s H L (by decide)
  have total : hi s+lo s=10 := by omega
  have b:=endpoint_present s total 1 (by decide) (Or.inr (by change lo s=1; omega))
  have mid:=SmallMass.balanced_middle s total
  obtain ⟨b1,b2,b3,b4⟩:=bal
  refine ⟨⟨h 1-1,h 2,h 3,h 4,h 9-1-h 4⟩,params c ?_ ?_⟩
  · intro i
    fin_cases i <;> simp [cell,retrieve,inc,B,C,D,E,U,ev,lit,add] <;> omega
  · simp [E,U,ev,add]; omega

end CoverInputs
end

section
namespace CoverTransfer
open CoverAffine SmallWords OMA.S_oeis_a164735
open private KaprekarHistogram.hist KaprekarHistogram.HistPoint KaprekarHistogram.step
  KaprekarHistogram.point_backward KaprekarHistogram.preceding from OMAReductions.R_oeis_a164735_R1

abbrev Group := Pair × F
structure Plan where
  blocks : List Group
  mid : ℕ
  leftOver : F
  deriving Inhabited
def amount (bs : List Group) (f : Pair → ℕ) (d : ℕ) : F :=
  bs.foldr (fun g t => if f g.1=d then add g.2 t else t) (lit 0)
def mat (x : Point) (bs : List Group) : List Block := bs.map fun g => (g.1,(ev x g.2).toNat)
theorem ev_amount (x : Point) (bs : List Group) (f : Pair → ℕ) (d : ℕ)
    (nn : ∀ b∈bs, 0 ≤ ev x b.2) :
    ev x (amount bs f d)=(total (mat x bs) f d : ℤ) := by
  induction bs with
  | nil => simp [amount,mat,total]
  | cons b bs ih =>
    have head := nn b List.mem_cons_self
    have tail := ih (fun a ha => nn a (List.mem_cons_of_mem _ ha))
    by_cases eq : f b.1=d <;> simpa [amount,mat,total,eq,Int.toNat_of_nonneg head] using tail

def center (d m : ℕ) (z : F) := if m=d then z else lit 0
def order (p : Plan) := p.blocks.map (fun g => g.1.1) ++ [p.mid] ++ p.blocks.reverse.map (fun g => g.1.2)
def input (p : Plan) (d : ℕ) := add (add (amount p.blocks Prod.fst d) (amount p.blocks Prod.snd d))
  (center d p.mid p.leftOver)
def token (i d : ℕ) := lit (hit i d)
def output (p : Plan) (a b : Pair) (d : ℕ) :=
  sub (sub (add (add (add (add (amount p.blocks gap d) (amount p.blocks comp d))
    (center d 9 p.leftOver)) (token (10-gap a) d)) (token (gap b-1) d))
    (token (comp a) d)) (token (gap b) d)
def rowOf (f : ℕ → F) : Row := (List.range 10).map f
@[simp] theorem cell_row (f : ℕ → F) (d : Fin 10) : cell (rowOf f) d.val=f d.val := by
  simp [cell,rowOf,retrieve,d.isLt]

def rowEqual (r t : Row) : Path := (List.range 10).flatMap fun d => signEq (cell r d) (cell t d)
theorem rowEqual_sound {x : Point} {r t : Row} (hh : Holds x (rowEqual r t)) (d : Fin 10) :
    ev x (cell r d.val)=ev x (cell t d.val) := by
  apply signEq_sound
  exact fun a ha => hh a (List.mem_flatMap.mpr ⟨d.val,List.mem_range.mpr d.isLt,ha⟩)
def bounds (p : Plan) (a b : Group) : Path :=
  [sub a.2 (lit 1),sub b.2 (lit 1),p.leftOver] ++ p.blocks.map Prod.snd
def kind (p : Plan) := decide (p.mid < 10) &&
  p.blocks.all (fun g => decide (good g.1)) && decide ((order p).IsChain (· ≤ ·))
namespace FastRows
structure Counts where
  d0 : F
  d1 : F
  d2 : F
  d3 : F
  d4 : F
  d5 : F
  d6 : F
  d7 : F
  d8 : F
  d9 : F
def empty : Counts := ⟨lit 0,lit 0,lit 0,lit 0,lit 0,lit 0,lit 0,lit 0,lit 0,lit 0⟩
def lookup (a : Counts) : ℕ → F
  | 0 => a.d0
  | 1 => a.d1
  | 2 => a.d2
  | 3 => a.d3
  | 4 => a.d4
  | 5 => a.d5
  | 6 => a.d6
  | 7 => a.d7
  | 8 => a.d8
  | 9 => a.d9
  | _ => lit 0
def put (a : Counts) (v : F) : ℕ → Counts
  | 0 => {a with d0 := add v a.d0}
  | 1 => {a with d1 := add v a.d1}
  | 2 => {a with d2 := add v a.d2}
  | 3 => {a with d3 := add v a.d3}
  | 4 => {a with d4 := add v a.d4}
  | 5 => {a with d5 := add v a.d5}
  | 6 => {a with d6 := add v a.d6}
  | 7 => {a with d7 := add v a.d7}
  | 8 => {a with d8 := add v a.d8}
  | 9 => {a with d9 := add v a.d9}
  | _ => a
private theorem read_put (a : Counts) (v : F) (i d : ℕ) (hd : d < 10) :
    lookup (put a v i) d = if i=d then add v (lookup a d) else lookup a d := by
  by_cases hi : i < 10
  · interval_cases d <;> interval_cases i <;> rfl
  · obtain ⟨k,rfl⟩ : ∃ k, i=k+10 := ⟨i-10,by omega⟩
    have ne : k+10≠d := by omega
    rw [if_neg ne]
    rfl
def tally (f : Pair → ℕ) : List Group → Counts
  | [] => empty
  | g::gs => put (tally f gs) g.2 (f g.1)
private theorem read_tally (f : Pair → ℕ) (bs : List Group) (d : ℕ) (hd : d<10) :
    lookup (tally f bs) d = amount bs f d := by
  induction bs with
  | nil => interval_cases d <;> rfl
  | cons g rest ih =>
    change lookup (put (tally f rest) g.2 (f g.1)) d =
      if f g.1=d then add g.2 (amount rest f d) else amount rest f d
    rw [read_put _ _ _ _ hd,ih]
def inputs (p : Plan) : Row :=
  let low := tally Prod.fst p.blocks
  let high := tally Prod.snd p.blocks
  rowOf fun d => add (add (lookup low d) (lookup high d)) (center d p.mid p.leftOver)
theorem inputs_eq (p : Plan) : inputs p = rowOf (input p) := by
  unfold inputs rowOf
  apply List.map_congr_left
  intro d member
  have hd : d<10 := List.mem_range.mp member
  simp only [input,read_tally _ _ _ hd]
def outputs (p : Plan) (a b : Pair) : Row :=
  let main := tally gap p.blocks
  let other := tally comp p.blocks
  rowOf fun d => sub (sub (add (add (add (add (lookup main d) (lookup other d))
    (center d 9 p.leftOver)) (token (10-gap a) d)) (token (gap b-1) d))
    (token (comp a) d)) (token (gap b) d)
theorem outputs_eq (p : Plan) (a b : Pair) : outputs p a b = rowOf (output p a b) := by
  unfold outputs rowOf
  apply List.map_congr_left
  intro d member
  have hd : d<10 := List.mem_range.mp member
  simp only [output,read_tally _ _ _ hd]

end FastRows

def next (p : Plan) (path : Path) (row : Row) (w : List W) : Option Row :=
  match p.blocks.head?,p.blocks.reverse.head? with
  | some a,some b => if kind p && claims path (bounds p a b ++ rowEqual row (CoverTransfer.FastRows.inputs p)) w then
      some (CoverTransfer.FastRows.outputs p a.1 b.1) else none
  | _,_ => none

private theorem materialStep {x : Point} {y : ℕ} {row out : Row} {p : Plan} {path : Path} {w : List W}
    (done : next p path row w=some out) (hp : Holds x path)
    (rep : represents x row (observed y))
    (width : (Nat.digits 10 (kaprekar y)).length=(Nat.digits 10 y).length) :
    represents x out (observed (kaprekar y)) := by
  unfold next at done
  simp only [FastRows.inputs_eq,FastRows.outputs_eq] at done
  cases ha : p.blocks.head? with
  | none => simp [ha] at done
  | some a =>
    cases hb : p.blocks.reverse.head? with
    | none => simp [ha,hb] at done
    | some b =>
      simp only [ha,hb] at done
      by_cases test : (kind p && claims path (bounds p a b ++ rowEqual row (rowOf (input p))) w)=true
      · simp only [test,if_false,if_true,not_false_eq_true,Option.some.injEq,reduceCtorEq] at done
        subst out
        obtain ⟨shape,proof⟩:=Bool.and_eq_true_iff.mp test
        simp only [kind,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.isChain_iff_pairwise] at shape
        obtain ⟨⟨hm,hg⟩,hs⟩:=shape
        have allH:=claims_sound hp _ _ proof
        have bound : Holds x (bounds p a b) := fun q hq => allH _ (List.mem_append_left _ hq)
        have eqs : Holds x (rowEqual row (rowOf (input p))) := fun q hq => allH _ (List.mem_append_right _ hq)
        have posA:=bound _ (by simp [bounds] : sub a.2 (lit 1) ∈ _)
        have posB:=bound _ (by simp [bounds] : sub b.2 (lit 1) ∈ _)
        have posZ:=bound _ (by simp [bounds] : p.leftOver ∈ _)
        have nn (g) (gmem : g∈p.blocks) : 0 ≤ ev x g.2 :=
          bound _ (List.mem_append_right _ (List.mem_map.mpr ⟨g,gmem,rfl⟩))
        simp only [ev_sub,ev_lit] at posA posB
        let bs:=mat x p.blocks
        have hf : bs.head?=some (a.1,(ev x a.2).toNat) := by simp [bs,mat,List.head?_map,ha]
        have hl : bs.reverse.head?=some (b.1,(ev x b.2).toNat) := by
          simp [bs,mat,← List.map_reverse,List.head?_map,hb]
        have goods : ∀ t∈bs, good t.1 := by
          intro t ht
          obtain ⟨g,hg',rfl⟩:=List.mem_map.mp ht
          exact hg g hg'
        have sorted : (src bs p.mid (ev x p.leftOver).toNat).Pairwise (fun a b => a.1 ≤ b.1) := by
          apply (List.pairwise_map (R:=((· ≤ ·) : ℕ → ℕ → Prop)) (f:=Prod.fst)).mp
          simpa [src,bs,mat,labels,order,List.map_append,List.map_map,← List.map_reverse,Function.comp_def] using hs
        have cin (d m : ℕ) :
            ev x (center d m p.leftOver)=((if m=d then (ev x p.leftOver).toNat else 0 : ℕ):ℤ) := by
          by_cases e : m=d <;> simp [center,e,Int.toNat_of_nonneg posZ]
        have hin (d : Fin 10) := rowEqual_sound eqs d
        have act := scalar_step hf hl (by omega) (by omega) hm goods sorted width (fun d => by
          have dh := (rep d).symm.trans (hin d)
          simp only [cell_row,input,ev_add,ev_amount x _ _ _ nn,cin] at dh
          exact_mod_cast dh)
        intro d
        have actual:=act d
        simp only [cell_row,output,ev_sub,ev_add,ev_amount x _ _ _ nn,cin,token,ev_lit]
        dsimp only [bs] at actual
        omega
      · simp only [test,if_false,if_true,not_false_eq_true,Option.some.injEq,reduceCtorEq] at done

theorem step_sound {x : Point} {n : ℕ} {h : SmallEnds.Hist} {row out : Row} {p : Plan}
    {path : Path} {w : List W} (done : next p path row w=some out)
    (hp : Holds x path) (live : OrbitRules.live n h) (rep : represents x row h) :
    represents x out (OrbitRules.step h) := by
  obtain ⟨hw,he⟩:=KaprekarHistogram.point_backward live
  generalize e : KaprekarHistogram.preceding h=y at hw he
  obtain ⟨back,notFix,w0,w1,_⟩:=hw
  change kaprekar (kaprekar (kaprekar y))=y at back
  change kaprekar y≠y at notFix
  change numDigits y=n at w0
  change numDigits (kaprekar y)=n at w1
  have zero : kaprekar 0=0 := by decide
  have nz : y≠0 := by intro h; rw [h,zero] at notFix; exact notFix rfl
  have n1 : kaprekar y≠0 := by intro h; rw [h,zero,zero] at back; exact nz back.symm
  simp only [numDigits,if_neg nz] at w0
  simp only [numDigits,if_neg n1] at w1
  rw [←he] at rep ⊢
  change represents x out (KaprekarHistogram.step (KaprekarHistogram.hist y))
  rw [KaprekarHistogram.step_hist]
  exact materialStep done hp rep (w1.trans w0.symm)

end CoverTransfer
end

section
open CoverAffine CoverInputs CoverTransfer SmallEnds SmallRanks
namespace CoverFlow
inductive Stage | first | second | third deriving Inhabited, DecidableEq
def phase (h : Hist) : Stage → Hist
  | .first => h
  | .second => OrbitRules.step h
  | .third => OrbitRules.step (OrbitRules.step h)
def stage (first : Bool) : Stage := if first then .first else .second
def slack (first : Bool) : ℕ := if first then 2 else 1
inductive Task where
  | center (first : Bool) (r : Row)
  | wide (first : Bool) (r : Row)
  | piece (s : Stage) (r : Row)
  | afterStep (s : Stage) (r : Row)
  | outer (r : Row)
  | inner (r : Row) (a : ℕ)
  | middle (r : Row) (a i : ℕ)
  | dead

def nonpos (f : F) := sub (lit 0) f
def lower (f : F) := sub f (lit 1)
def wideGuards (cfg : Config) (r : Row) (k i : ℕ) : Path :=
  [sub (add cfg.S (lit k)) (rowPrefix r i),
   sub (rowPrefix r (i+1)) (sub (add cfg.S cfg.Z) (lit k))]
def outerGuards (cfg : Config) (r : Row) (a : ℕ) : Path :=
  [lower (cell r a),lower (cell r (a+cfg.H))] ++
  (((List.range 10).filter fun d => d<a ∨ a+cfg.H<d).map fun d => nonpos (cell r d))
def innerGuards (cfg : Config) (r : Row) (i : ℕ) : Path :=
  let j:=i+cfg.L
  let endCount:=add cfg.S cfg.Z
  [lower (sub cfg.S (rowPrefix r i)),sub (rowPrefix r (i+1)) cfg.S,
    sub endCount (rowPrefix r j),lower (sub (rowPrefix r (j+1)) endCount)]
def middleGuards (cfg : Config) (r : Row) (m : ℕ) : Path :=
  [sub cfg.S (rowPrefix r m),sub (rowPrefix r (m+1)) (add cfg.S cfg.Z)]

def choices (cfg : Config) : Task → List (Path × Task)
  | .center f r =>
    [([sub (lit (2*slack f : ℕ)) cfg.Z],.piece (stage f) r),
     ([sub cfg.Z (lit (2*slack f+1 : ℕ))],.wide f r)]
  | .wide f r => (List.range 10).map fun i => (wideGuards cfg r (slack f) i,.piece (stage f) r)
  | .afterStep .first r =>
    [([sub (lit (if cfg.H=9 then 0 else 1)) (cell r 0)],.center false r)]
  | .afterStep .second r =>
    [([sub (lit 1) (cell r 0)] ++ (if cfg.H=9 then [lower (cell r 0)] else []),.outer r)]
  | .afterStep .third r => [(rowEqual r cfg.row,.dead)]
  | .outer r => (List.range (10-cfg.H)).map fun a => (outerGuards cfg r a,.inner r a)
  | .inner r a => (List.range (cfg.H-cfg.L+1)).map fun off =>
    let i:=a+off
    (innerGuards cfg r i,.middle r a i)
  | .middle r _ i => (List.range (cfg.L+1)).map fun off =>
    (middleGuards cfg r (i+off),.piece .third r)
  | _ => []

def prefixCache (r : Row) : ℕ → F :=
  let v1 := add (lit 0) (cell r 0)
  let v2 := add v1 (cell r 1)
  let v3 := add v2 (cell r 2)
  let v4 := add v3 (cell r 3)
  let v5 := add v4 (cell r 4)
  let v6 := add v5 (cell r 5)
  let v7 := add v6 (cell r 6)
  let v8 := add v7 (cell r 7)
  let v9 := add v8 (cell r 8)
  let v10 := add v9 (cell r 9)
  fun
    | 0 => lit 0
    | 1 => v1
    | 2 => v2
    | 3 => v3
    | 4 => v4
    | 5 => v5
    | 6 => v6
    | 7 => v7
    | 8 => v8
    | 9 => v9
    | 10 => v10
    | i+11 => rowPrefix r (i+11)
theorem prefixCache_eq (r : Row) : ∀ i, prefixCache r i = rowPrefix r i
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | 8 => rfl
  | 9 => rfl
  | 10 => rfl
  | i+11 => rfl

def cachedChoices (cfg : Config) : Task → List (Path × Task)
  | .wide f r =>
    let pref := prefixCache r
    let k := slack f
    (List.range 10).map fun i =>
      ([sub (add cfg.S (lit k)) (pref i),sub (pref (i+1)) (sub (add cfg.S cfg.Z) (lit k))],.piece (stage f) r)
  | .inner r a =>
    let pref := prefixCache r
    let endCount := add cfg.S cfg.Z
    (List.range (cfg.H-cfg.L+1)).map fun off =>
      let i := a+off
      let j := i+cfg.L
      ([lower (sub cfg.S (pref i)),sub (pref (i+1)) cfg.S,sub endCount (pref j),lower (sub (pref (j+1)) endCount)],.middle r a i)
  | .middle r _ i =>
    let pref := prefixCache r
    (List.range (cfg.L+1)).map fun off =>
      let j := i+off
      ([sub cfg.S (pref j),sub (pref (j+1)) (add cfg.S cfg.Z)],.piece .third r)
  | t => choices cfg t
theorem cachedChoices_eq (cfg : Config) (t : Task) : cachedChoices cfg t=choices cfg t := by
  cases t <;> simp [cachedChoices,choices,wideGuards,innerGuards,middleGuards,prefixCache_eq]

def MidRanks (h : Hist) (S Z L i m : ℕ) : Prop :=
  i ≤ m ∧ m ≤ i+L ∧ pref h m ≤ S ∧ S+Z ≤ pref h (m+1)
def InnerRanks (h : Hist) (S Z H L a i : ℕ) : Prop :=
  a+H < 10 ∧ a ≤ i ∧ i+L ≤ a+H ∧ pref h i < S ∧ S ≤ pref h (i+1) ∧
    pref h (i+L) ≤ S+Z ∧ S+Z+1 ≤ pref h (i+L+1) ∧ ∃ m, MidRanks h S Z L i m
def Valid (cfg : Config) (x : Point) (h : Hist) : Task → Prop
  | .center f r => represents x r (phase h (stage f))
  | .wide f r => represents x r (phase h (stage f)) ∧ 2*slack f < h 9-h 0
  | .piece s r => represents x r (phase h s)
  | .afterStep s r => represents x r (OrbitRules.step (phase h s))
  | .outer r => represents x r (phase h .third)
  | .inner r a => represents x r (phase h .third) ∧
    ∃ i, InnerRanks (phase h .third) (pref h 5) (h 9-h 0) cfg.H cfg.L a i
  | .middle r a i => represents x r (phase h .third) ∧ a+cfg.H < 10 ∧ i+cfg.L ≤ a+cfg.H ∧
    ∃ m, MidRanks (phase h .third) (pref h 5) (h 9-h 0) cfg.L i m
  | .dead => True

private theorem eqPath {x : Point} {a b : F} (eq : ev x a=ev x b) : Holds x (signEq a b) := by
  simpa [Holds,signEq,eq]
theorem equal_of_reps {x : Point} {r t : Row} {h : Hist} (a : represents x r h) (b : represents x t h) :
    Holds x (rowEqual r t) := by
  intro q hq
  obtain ⟨d,dm,dq⟩:=List.mem_flatMap.mp hq
  have k : d < 10 := List.mem_range.mp dm
  exact eqPath ((a ⟨d,k⟩).trans (b ⟨d,k⟩).symm) q dq
private theorem fromMap {α : Type} {f : ℕ → α} {n k : ℕ} (lt : k < n) : f k ∈ (List.range n).map f :=
  List.mem_map.mpr ⟨k,List.mem_range.mpr lt,rfl⟩

theorem progress {cfg : Config} {x : Point} {n : ℕ} {h : Hist} (inst : Instance cfg x n h)
    (t : Task) (v : Valid cfg x h t) (has : choices cfg t ≠ []) :
    ∃ b∈choices cfg t, Holds x b.1 ∧ Valid cfg x h b.2 := by
  let S:=pref h 5
  let Z:=h 9-h 0
  let h₂:=phase h .third
  have es : ev x cfg.S=(S:ℤ) := inst.pairs
  have ez : ev x cfg.Z=(Z:ℤ) := inst.surplus
  cases t with
  | piece s r => contradiction
  | dead => contradiction
  | center f r =>
    by_cases small : Z ≤ 2*slack f
    · refine ⟨_,List.mem_cons_self,?_,v⟩
      simp [Holds,ez]; omega
    · refine ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,?_,v,by omega⟩
      simp [Holds,ez]; omega
  | wide f r =>
    obtain ⟨rep,wide⟩:=v
    have center : OrbitRules.Center (phase h (stage f)) S Z (slack f) := by
      cases f
      · exact inst.conditions.center₁
      · exact inst.conditions.center₀
    obtain small|⟨d,l,u⟩:=center
    · exact False.elim ((Nat.not_le_of_lt wide) small)
    · refine ⟨_,fromMap (f:=fun i => (wideGuards cfg r (slack f) i,Task.piece (stage f) r)) d.isLt,?_,rep⟩
      have a:=rowPrefix_sound rep (d:=d.val) (by omega)
      have b:=rowPrefix_sound rep (d:=d.val+1) (by omega)
      simp [Holds,wideGuards,es,ez,a,b]; omega
  | afterStep s r =>
    cases s with
    | first =>
      refine ⟨_,List.mem_cons_self,?_,v⟩
      have cap:=inst.conditions.cap₁
      have rz:=v (0 : Fin 10)
      change ev x (cell r 0)=((OrbitRules.step h 0):ℤ) at rz
      by_cases e : cfg.H=9 <;> simp [Holds,e,rz] at cap ⊢ <;> omega
    | second =>
      refine ⟨_,List.mem_cons_self,?_,v⟩
      have cap:=inst.conditions.cap₂
      have floor:=inst.conditions.floor₂
      have rz:=v (0 : Fin 10)
      change ev x (cell r 0)=((OrbitRules.step (OrbitRules.step h) 0):ℤ) at rz
      by_cases e : cfg.H=9 <;> simp [Holds,lower,e,rz] at floor ⊢ <;> omega
    | third =>
      have back : OrbitRules.step (phase h .third)=h := inst.conditions.orbit.1
      change represents x r (OrbitRules.step (phase h .third)) at v
      rw [back] at v
      exact ⟨_,List.mem_cons_self,equal_of_reps v inst.start,True.intro⟩
  | outer r =>
    obtain ⟨a,i,m,hi,la,⟨b,be,ub⟩,outside,ai,ij,im,mj,il,ir,jl,jr,ml,mr⟩:=inst.conditions.finalRank
    refine ⟨_,fromMap (f:=fun a => (outerGuards cfg r a,Task.inner r a)) (k:=a.val) (by omega),?_,
      v,i,hi,ai,ij,il,ir,jl,jr,m,im,mj,ml,mr⟩
    have ra:=v a
    have rb:=v b
    rw [be] at rb
    change 0 < h₂ a at la
    change 0 < h₂ b at ub
    change ev x (cell r a.val)=(h₂ a:ℤ) at ra
    change ev x (cell r (a.val+cfg.H))=(h₂ b:ℤ) at rb
    apply holds_append
    · simp [Holds,lower,ra,rb]; omega
    · intro q hq
      obtain ⟨d,dm,rfl⟩:=List.mem_map.mp hq
      have ⟨dr,cut⟩:=List.mem_filter.mp dm
      have de : d < 10 := List.mem_range.mp dr
      have dz := outside ⟨d,de⟩ (by simpa using cut)
      have rd:=v ⟨d,de⟩
      change ev x (cell r d)=(h₂ ⟨d,de⟩:ℤ) at rd
      change h₂ ⟨d,de⟩=0 at dz
      simp [nonpos,rd,dz]
  | inner r a =>
    obtain ⟨rep,i,top,ai,ij,il,ir,jl,jr,m,im,mj,ml,mr⟩:=v
    have off : a+(i-a)=i := by omega
    have mem:=fromMap (f:=fun k => (innerGuards cfg r (a+k),Task.middle r a (a+k))) (k:=i-a)
      (by omega : i-a < cfg.H-cfg.L+1)
    rw [off] at mem
    refine ⟨_,mem,?_,rep,top,ij,m,im,mj,ml,mr⟩
    have p:=rowPrefix_sound rep (d:=i) (by omega)
    have q:=rowPrefix_sound rep (d:=i+1) (by omega)
    have s:=rowPrefix_sound rep (d:=i+cfg.L) (by omega)
    have t:=rowPrefix_sound rep (d:=i+cfg.L+1) (by omega)
    change _ < S at il; change S ≤ _ at ir
    change _ ≤ S+Z at jl; change S+Z+1 ≤ _ at jr
    simp [Holds,innerGuards,lower,es,ez,p,q,s,t]; omega
  | middle r a i =>
    obtain ⟨rep,top,ij,m,im,mj,ml,mr⟩:=v
    have off : i+(m-i)=m := by omega
    have mem:=fromMap (f:=fun k => (middleGuards cfg r (i+k),Task.piece .third r)) (k:=m-i)
      (by omega : m-i < cfg.L+1)
    rw [off] at mem
    refine ⟨_,mem,?_,rep⟩
    have p:=rowPrefix_sound rep (d:=m) (by omega)
    have q:=rowPrefix_sound rep (d:=m+1) (by omega)
    change _ ≤ S at ml; change S+Z ≤ _ at mr
    simp [Holds,middleGuards,es,ez,p,q]; omega

end CoverFlow
end

section
namespace CoverCheck
open CoverAffine CoverInputs CoverFlow CoverTransfer SmallEnds
deriving instance DecidableEq for CoverFlow.Task
structure Goal where
  path : Path
  task : Task
  deriving DecidableEq

inductive Rule
  | close (w : W)
  | cut (q : F)
  | step (p : Plan) (ws : List W)
  | short (ws : List W)
  | branch

def go (cfg : Config) (g : Goal) : Rule → Option (List Goal)
  | .close w => if entails g.path (lit (-1)) w then some [] else none
  | .cut q => some [⟨q::g.path,g.task⟩,⟨notGe q::g.path,g.task⟩]
  | .step p ws => match g.task with
    | .piece s r => (next p g.path r ws).map fun out => [⟨g.path,.afterStep s out⟩]
    | _ => none
  | .short ws => match g.task with
    | .afterStep s r => if s≠.third ∧ claims g.path (rowEqual r cfg.row) ws=true then some [] else none
    | _ => none
  | .branch =>
    let bs:=CoverFlow.cachedChoices cfg g.task
    if bs.isEmpty then none else some (bs.map fun b => ⟨b.1.reverse++g.path,b.2⟩)

def Excluded (cfg : Config) (g : Goal) := ∀ (x : Point) (n : ℕ) (h : Hist),
  Instance cfg x n h → Holds x g.path → Valid cfg x h g.task → False
def All (cfg : Config) : List Goal → Prop
  | [] => True
  | c::cs => Excluded cfg c ∧ All cfg cs
theorem all_mem {cfg : Config} {cs : List Goal} (ok : All cfg cs) {c : Goal} (mem : c∈cs) : Excluded cfg c := by
  induction cs with
  | nil => simp at mem
  | cons u us ih =>
    rcases List.mem_cons.mp mem with rfl|tail
    · exact ok.1
    · exact ih ok.2 tail

private theorem short_impossible {cfg : Config} {x : Point} {n : ℕ} {h : Hist} {s : Stage} {r : Row}
    (inst : Instance cfg x n h) (v : Valid cfg x h (.afterStep s r)) (stageOK : s≠.third)
    (same : Holds x (rowEqual r cfg.row)) : False := by
  have eq : OrbitRules.step (phase h s)=h := by
    funext d
    have rd:=v d
    have ud:=inst.start d
    have both:=rowEqual_sound same d
    exact_mod_cast rd.symm.trans (both.trans ud)
  have fix:=inst.conditions.orbit.2.1
  have cyc : OrbitRules.step (OrbitRules.step (OrbitRules.step h))=h := inst.conditions.orbit.1
  cases s with
  | first => exact fix eq
  | second =>
    change OrbitRules.step (OrbitRules.step h)=h at eq
    exact fix ((congrArg OrbitRules.step eq).symm.trans cyc)
  | third => exact stageOK rfl

theorem go_sound {cfg : Config} {g : Goal} {rule : Rule} {bs : List Goal}
    (ok : go cfg g rule=some bs) (rest : All cfg bs) : Excluded cfg g := by
  obtain ⟨path,t⟩:=g
  intro x n h inst hp v
  cases rule with
  | close w =>
    simp only [go] at ok
    split at ok
    next hh =>
      have lower:=entails_sound hp hh
      simp at lower
    next => contradiction
  | cut q =>
    simp only [go,Option.some.injEq] at ok
    subst bs
    by_cases pos : 0 ≤ ev x q
    · exact rest.1 x n h inst (List.forall_mem_cons.mpr ⟨pos,hp⟩) v
    · apply rest.2.1 x n h inst (List.forall_mem_cons.mpr ⟨?_,hp⟩) v
      simp [notGe]; omega
  | step p ws =>
    cases t <;> simp only [go,reduceCtorEq] at ok
    case piece s r =>
      cases en : next p path r ws with
      | none => simp [en] at ok
      | some row =>
        simp [en] at ok
        subst bs
        have live : OrbitRules.live n (phase h s) := by
          cases s
          · exact inst.conditions.orbit
          · exact SmallOrbit.rotate_live inst.conditions.orbit
          · exact SmallOrbit.rotate_live (SmallOrbit.rotate_live inst.conditions.orbit)
        exact rest.1 x n h inst hp (step_sound en hp live v)
  | short ws =>
    cases t <;> simp only [go,reduceCtorEq] at ok
    case afterStep s r =>
      split at ok
      next cond => exact short_impossible inst v cond.1 (claims_sound hp _ _ cond.2)
      next => contradiction
  | branch =>
    simp only [go,CoverFlow.cachedChoices_eq] at ok
    split at ok
    next => contradiction
    next nonempty =>
      simp only [Option.some.injEq] at ok
      subst bs
      obtain ⟨b,mem,guard,wf⟩:=progress inst t v (by intro e; simp [e] at nonempty)
      exact all_mem rest (List.mem_map.mpr ⟨b,mem,rfl⟩) x n h inst (holds_append (fun f hf => guard f (List.mem_reverse.mp hf)) hp) wf

theorem all_append {cfg : Config} (a b : List Goal) : All cfg (a++b) ↔ All cfg a ∧ All cfg b := by
  induction a with
  | nil => simp [All]
  | cons c cs ih => simp only [List.cons_append,All,ih,and_assoc]
def rootGoal (cfg : Config) : Goal := ⟨[],.center true cfg.row⟩
theorem root_sound {cfg : Config} (ok : Excluded cfg (rootGoal cfg)) {x n h} (v : Instance cfg x n h) : False :=
  ok x n h v (by simp [rootGoal,Holds]) v.start

end CoverCheck
end

section
namespace CoverCompact
open CoverAffine CoverTransfer CoverFlow CoverCheck CoverInputs

/- These calculations only propose nonnegative multipliers. The checked
    inequality in CoverAffine.entails is the authority for every result. -/
def dot (a b : F) : ℤ := a.k*b.k+a.b*b.b+a.c*b.c+a.d*b.d+a.e*b.e+a.z*b.z
def minusF (a : F) : F := ⟨-a.k,-a.b,-a.c,-a.d,-a.e,-a.z⟩
def updateRow (p d t : ℤ) (a b : F) : F := ⟨(p*a.k+t*b.k)/d,(p*a.b+t*b.b)/d,
  (p*a.c+t*b.c)/d,(p*a.d+t*b.d)/d,(p*a.e+t*b.e)/d,(p*a.z+t*b.z)/d⟩
def entering (r : F) : ℕ → List F → Option (ℕ×F)
  | _,[] => none
  | i,c::cs => if dot r c < 0 then some (i,c) else entering r (i+1) cs
end CoverCompact

namespace CoverFast
open CoverAffine CoverCompact CoverInputs

/- A one-premise lower bound is common after a digit-count comparison.
   Every proposed pair below is still tested by CoverAffine.entails. -/
def dividesAt (q p : ℤ) (best : ℤ × ℤ) : ℤ × ℤ :=
  if q < 0 && p < 0 && best.1 * (-p) < (-q) * best.2 then (-q,-p) else best

def ratio (q p : F) : ℤ × ℤ :=
  dividesAt q.z p.z (dividesAt q.e p.e (dividesAt q.d p.d
    (dividesAt q.c p.c (dividesAt q.b p.b (dividesAt q.k p.k (0,1))))))

def compatible (q p : F) : Bool := (q.k >= 0 || p.k < 0) && (q.b >= 0 || p.b < 0) &&
  (q.c >= 0 || p.c < 0) && (q.d >= 0 || p.d < 0) && (q.e >= 0 || p.e < 0) &&
  (q.z >= 0 || p.z < 0)

def testSingle (q p : F) : Option (ℕ × ℕ) :=
  if compatible q p then
    let (a,b) := ratio q p
    if b*q.k >= a*p.k && b*q.b >= a*p.b && b*q.c >= a*p.c &&
       b*q.d >= a*p.d && b*q.e >= a*p.e && b*q.z >= a*p.z
    then some (b.toNat,a.toNat) else none
  else none

def testImpossible (p : F) : Option (ℕ × ℕ) :=
  if p.k < 0 && p.b <= 0 && p.c <= 0 && p.d <= 0 && p.e <= 0 && p.z <= 0
  then some ((-p.k).toNat,1) else none

def single (test : F → Option (ℕ × ℕ)) : ℕ → Path → Option W
  | _,[] => none
  | n,p::ps => match test p with
    | some (b,a) => some (b,[(n,a)])
    | none => single test (n+1) ps

def incompatible (a b : F) : Bool :=
  a.k+b.k < 0 && a.b+b.b <= 0 && a.c+b.c <= 0 && a.d+b.d <= 0 &&
  a.e+b.e <= 0 && a.z+b.z <= 0

def partner (a : F) : ℕ → Path → Option ℕ
  | _,[] => none
  | n,b::bs => if incompatible a b then some n else partner a (n+1) bs

def paired : ℕ → ℕ → Path → Option W
  | fuel+1,n,a::rest => match partner a (n+1) rest with
    | some i => some (1,[(n,1),(i,1)])
    | none => paired fuel (n+1) rest
  | _,_,_ => none

/- The first six columns are coordinate vectors, so their dot products are
   the six entries of a row. Subsequent columns keep their usual order. -/
def firstUnit (r : F) : Option (ℕ × F) :=
  if r.k < 0 then some (0,lit 1) else if r.b < 0 then some (1,B) else
  if r.c < 0 then some (2,C) else if r.d < 0 then some (3,D) else
  if r.e < 0 then some (4,E) else if r.z < 0 then some (5,U) else none

structure ActiveRow where
  key : ℕ
  coeff : F
  rhs : ℤ

def startRows (q : F) : List ActiveRow :=
  [⟨0,lit 1,q.k⟩,⟨1,B,q.b⟩,⟨2,C,q.c⟩,⟨3,D,q.d⟩,⟨4,E,q.e⟩,⟨5,U,q.z⟩]

def colEntry (r : F) (k : ℕ) (col : F) : ℤ :=
  if 6 <= k then dot r col else match k with
    | 0 => r.k | 1 => r.b | 2 => r.c | 3 => r.d | 4 => r.e | _ => r.z

def selectRow (rs : List ActiveRow) : Option ActiveRow :=
  rs.foldl (fun best r => match best with
    | none => if r.rhs < 0 then some r else none
    | some b => if r.key < b.key && r.rhs < 0 then some r else best) none

def moveRow (leave : ActiveRow) (k : ℕ) (col : F) (p det : ℤ) (r : ActiveRow) : ActiveRow :=
  if r.key=leave.key then ⟨k,minusF leave.coeff,-leave.rhs⟩ else
    let t:=colEntry r.coeff k col
    if t=0 && p=det then r else
    let adjusted : ActiveRow := ⟨r.key,updateRow p det t r.coeff leave.coeff,(p*r.rhs+t*leave.rhs)/det⟩
    if p=1 && det=1 then
      if t=1 then ⟨r.key,add r.coeff leave.coeff,r.rhs+leave.rhs⟩ else
      if t= -1 then ⟨r.key,sub r.coeff leave.coeff,r.rhs-leave.rhs⟩ else adjusted
    else adjusted

def weights (det : ℤ) (rs : List ActiveRow) : W :=
  (det.toNat,rs.filterMap fun r =>
    if r.key<6 || r.rhs=0 then none else some (r.key-6,r.rhs.toNat))

def fastPivots (rev : Path) : ℕ → ℤ → List ActiveRow → W
  | 0,_,_ => (0,[])
  | fuel+1,det,rs => match selectRow rs with
    | none => weights det rs
    | some r =>
      let basis := match firstUnit r.coeff with
        | some pair => some pair
        | none => entering r.coeff 6 rev
      match basis with
      | none => (0,[])
      | some (k,col) =>
        let p:= -(colEntry r.coeff k col)
        fastPivots rev fuel p (rs.map (moveRow r k col p det))

def solve (path : Path) (q : F) : W :=
  let closing := decide (q=lit (-1))
  let check := if closing then testImpossible else testSingle q
  match single check 0 path with
  | some w => w
  | none =>
    match (if closing then paired 4 0 path else none) with
    | some w => w
    | none => fastPivots path 22 1 (startRows q)

def quickClose (path : Path) : W :=
  match single testImpossible 0 (path.take 4) with
  | some w => w
  | none =>
    match path with
    | a::_::c::_ =>
      if incompatible a c then (1,[(0,1),(2,1)]) else
        (paired 4 0 path).getD (solve path (lit (-1)))
    | _ => solve path (lit (-1))

end CoverFast

namespace CoverCompact
open CoverAffine CoverTransfer CoverFlow CoverCheck CoverInputs
def lower (a b : F) : Bool :=
  a.k ≤ b.k && a.b ≤ b.b && a.c ≤ b.c && a.d ≤ b.d && a.e ≤ b.e && a.z ≤ b.z
def prior (q : F) : List (F × W) → Option W
  | [] => none
  | (a,w)::xs => if lower a q then some w else prior q xs
def proposals (path : Path) : List (F × W) → Path → List W
  | _,[] => []
  | found,q::qs =>
    if positive q then proposals path found qs else
    match prior q found with
    | some w => w :: proposals path found qs
    | none =>
      let w := CoverFast.solve path q
      w :: proposals path ((q,w)::found) qs
def propose (path qs : Path) : List W := proposals path [] qs

private def shapeAt (i : ℕ) : ℕ :=
  let bank : ℕ := match i/8 with
    | 0 => 0x4108420004410840000041080001042100001104200042108400000210800008421
    | 1 => 0x82108420088210840000021100010844100021104200000110401084210800008441
    | 2 => 0x110820000410880000461080011082100002088200004208401088210800008422
    | 3 => 0x328860004221040008421100011044100000184200084108400104220800000841
    | 4 => 0x44108820084220840008c61080000082200021184400046108400000221000000461
    | 5 => 0x118440000030880008461080000184300043104200842110400004411000208821
    | 6 => 0x42110820000681900000061180000844200003084400000108c0000c210842108421
    | 7 => 0x430842000c6510c0208441080211082100002188200006118800000a21800208442
    | 8 => 0x21842000042104000044210000104610000108c2010c4508401104410804208421
    | 9 => 0x3088400000310c00084230800110c210002310420000c218c00000231004308421
    | 10 => 0x8c60004430880000043080010902100422184420842108401184210800308421
    | 11 => 0x188200084510c0218821080021082100002184400082210400004620800008c61
    | 12 => 0x108c40000c230c0009021080611042100423084200000711000001442802210421
    | 13 => 0x110c2000c2108800010e2200031102300001308600006110401088220804208441
    | 14 => 0x88210842010441084011844108003084620000210c600082208800104211002318421
    | 15 => 0x46108820008411040000c410800208c21000020884000c2210800084630800020861
    | 16 => 0x408440000811042208441080001144300421204400084108800004621042208421
    | 17 => 0x6110420084830840000c4308002084610002308821084410840018461100000a044
    | 18 => 0xc21184400006610c0020481100010844200000084a00000208c00004850800009021
    | 19 => 0x3084600006310c00098411000011021004240842010c420840028ca21800310863
    | 20 => 0x443084200042508400088420802208c220000108460000c118c0010c221000011821
    | 21 => 0x86218420000c210c0001481180000086300042084601842108400104620804108841
    | 22 => 0x420c6000022204031842108000084810844108823088210840108c410844108441
    | 23 => 0x12044000c221880000c2218003084420000208c400006308800004a11800018c23
    | 24 => 0x48ca0000a510c00184231800000481000050884000cc218c030846108006108c3
    | 25 => 0x462104200008120400188410800018c2100441108200846110402084610800108c41
    | 26 => 0x3090400082108c0010842080000844300002308600004108c00088211000208823
    | 27 => 0x2844000042184001842308002188410006118420004812040009022080041a064
    | 28 => 0x220460000e2210000984210005090420000228420008c20840108421100031a064
    | 29 => 0x1848000c61188410848110001108220000208ca0000ca19400010811800610c63
    | 30 => 0x431882001021204011882408021108410046208420008430840020424100000a064
    | 31 => 0x21208020842208001188410044128420004840840010c220800018c41
    | _ => 0
  (bank >>> (35*(i%8))) % 34359738368
private def weightAt (i : ℕ) : ℕ :=
  let bank : ℕ := match i/8 with
    | 0 => 0x2c4000000842000000510000001084000034c2c000042108000001438000004210000002c700000084200000048a000001084000030b2800004210800000123000000421
    | 1 => 0x283000000842000000488000001084000000c18000002108000001c400000042100000020400000084200001c698000021084000000c1c00000210800000143000000421
    | 2 => 0x17513000011042000000608000001084000000c14000002108000001e400000042100000030a000000842000000590000001084000000a1400000210800000184000000421
    | 3 => 0x389000000842000000718000001084000061550000044108000000e200000042100000020500000084200000069000000108400000102400000210800005944800008421
    | 4 => 0x3cb000000842000000586000001084000000f24000002108000061240000084210000002c500000084200000068c00000108400003ce34000042108000001e5000000421
    | 5 => 0x28400000084200001640e000021084000000b240000021080000016300000042100000038700000084200002079c00002108400006975800004410800000185800000421
    | 6 => 0x164d200001104200002281e000021084000034a24000042108000001a480000042100000040b00000084200000040e000001084000000e28000002108000001a5800000421
    | 7 => 0x40f00000084200000092000000108400000113c0000021080000010100000042100000030900000084200000079a00000108400000081800000210800000181800000421
    | 8 => 0xd2c900001084200000051200000108400000080c00000210800000268800000421000000282000000842000000584000001084000034100000042108000001a3800000421
    | 9 => 0xc040000010842000000810000001084000000f1c0000021080000012180000042100000e04000001084200000081400000108400000112c0000021080000caca800008821
    | 10 => 0x1c500000084200001e616000021084000000d140000021080000012380000042100000044a00000084200000048400000108400000070c00000210800007165000008421
    | 11 => 0x38300000084200001438c0000210840000012340000021080000004000000144300000038600000084200000070a000001084000001038000002108000001e2800000421
    | 12 => 0x40400000084200001e696000021084000000c080000021080000022600000042100000f040000010842000016080000021084000000b28000002108000001c5800000421
    | 13 => 0x1c2000000842000000806000001084000000e10000002108000079a500000842100000c24600001084200000079c000002084000000f38000002108000001a2000000421
    | 14 => 0x40a00000088200001648a000021084000038c280000821080000aa4880000882100038d2ca00021084200000091600000108400000155000000210800000246000000421
    | 15 => 0x2480000008420000009a400000108400000122400000210800000020000002885000000241000000842000000698000001084000001034000002108000001e2000000421
    | _ => 0
  (bank >>> (71*(i%8))) % 2361183241434822606848

private def gammaRead (v : ℕ) : ℕ × ℕ :=
  let k := (v ^^^ (v+1)).log2
  let p := 2^k
  (p + ((v >>> (k+1)) % p) - 1, v >>> (2*k+1))
private def expandWeights : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0,_,_ => []
  | k+1,m,s => if m=0 then [] else (s%64,m%32)::expandWeights k (m/32) (s/64)
private def rawShape : ℕ → ℕ → ℕ × ℕ
  | 0,v => (0,v)
  | k+1,v =>
    let (i,b) := gammaRead v
    let (high,r) := rawShape k b
    (i+1+32*high,r)
private def deltas : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0,_,v => (0,v)
  | k+1,i,v =>
    let (a,b) := gammaRead v
    let j := i+a
    let (high,r) := deltas k (j+1) b
    (j+64*high,r)
private def narrow : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | k+1,p,v => v%p+64*narrow k p (v/p)
def readWeight (v : ℕ) : W × ℕ :=
  let (i,b) := gammaRead (v/2)
  if v%2=0 then
    let u := weightAt i
    ((u%32,expandWeights 6 ((u%34359738368)/32) (u >>> 35)),b)
  else
    let (sh,r) := if i=255 then rawShape (b%8+3) (b/8) else (shapeAt i,b)
    let m := sh/32
    let k := m.log2/5+1
    let mode := r%4
    let (positions,rest) := if mode=0 then deltas k 0 (r/4) else
      let bits := mode+3
      (narrow k (2^bits) (r/4),r >>> (2+k*bits))
    ((sh%32,expandWeights 6 m positions),rest)
def directBounds (path : Path) (len : ℕ) : ℕ → Path → List W
  | _,[] => []
  | bits,q::qs =>
    if positive q then directBounds path len bits qs else
    if bits≤1 || bits%2=0 then
      let w := (CoverFast.single (CoverFast.testSingle q) 0 path).getD (0,[])
      w :: directBounds path len (bits/2) qs
    else
      let (w,b) := readWeight (bits/2)
      (w.1,w.2.map fun (i,m) => (len-1-i,m)) :: directBounds path len b qs

def buildPlan : ℕ → ℕ → ℕ → ℕ → Row → List Group → Plan
  | 0,_,i,_,r,bs => ⟨bs.reverse,i,cell r i⟩
  | k+1,code,i,j,r,bs =>
    let op:=code%4
    let rest:=code/4
    if op=0 then buildPlan k rest (i+1) j r bs else
    if op=1 then buildPlan k rest i (j-1) r bs else
    if op=2 then
      let amt:=cell r i
      buildPlan k rest (i+1) j (r.set j (sub (cell r j) amt)) (((i,j),amt)::bs)
    else
      let amt:=cell r j
      buildPlan k rest i (j-1) (r.set i (sub (cell r i) amt)) (((i,j),amt)::bs)

inductive Tag | close | cut (q : F) | take (code : ℕ) | described (code data : ℕ) | short | branch | guided (w : W)
def tagged (cfg : Config) (g : Goal) : Tag → Rule
  | .close => .close (CoverFast.quickClose g.path)
  | .guided w =>
    let n := g.path.length
    .close (w.1,w.2.map fun t => (n-1-t.1,t.2))
  | .cut q => .cut q
  | .take code => match g.task with
    | .piece _ r =>
      let p:=buildPlan 9 code 0 9 r []
      let a:=p.blocks.headD default
      let b:=p.blocks.reverse.headD default
      .step p (propose g.path (bounds p a b ++ rowEqual r (CoverTransfer.FastRows.inputs p)))
    | _ => .branch
  | .described code data => match g.task with
    | .piece _ r =>
      let p:=buildPlan 9 code 0 9 r []
      let a:=p.blocks.headD default
      let b:=p.blocks.reverse.headD default
      .step p (directBounds g.path g.path.length data (bounds p a b ++ rowEqual r (CoverTransfer.FastRows.inputs p)))
    | _ => .branch
  | .short => match g.task with
    | .afterStep _ r => .short (propose g.path (rowEqual r cfg.row))
    | _ => .branch
  | .branch => .branch
def replay (cfg : Config) : List Tag → List Goal → Option (List Goal)
  | [],gs => some gs
  | _::_,[] => none
  | t::ts,g::gs => (go cfg g (tagged cfg g t)).bind fun bs => replay cfg ts (bs++gs)
theorem replay_sound {cfg : Config} (ts : List Tag) (gs : List Goal) {out : List Goal}
    (exec : replay cfg ts gs=some out) (ends : All cfg out) : All cfg gs := by
  induction ts generalizing gs with
  | nil =>
    simp only [replay,Option.some.injEq] at exec
    exact exec ▸ ends
  | cons t ts ih =>
    cases gs with
    | nil => simp [replay] at exec
    | cons g gs =>
      cases step : go cfg g (tagged cfg g t) with
      | none => simp [replay,step] at exec
      | some bs =>
        simp only [replay,step,Option.bind_some] at exec
        have ok:=(all_append bs gs).mp (ih _ exec)
        exact ⟨go_sound step ok.1,ok.2⟩
theorem block_compact {cfg : Config} {g : Goal} {ts : List Tag} {out : List Goal}
    (ok : replay cfg ts [g]=some out) (ends : All cfg out) : Excluded cfg g :=
  (replay_sound ts [g] ok ends).1

end CoverCompact
end

section
namespace CoverCodec
open CoverCompact CoverTransfer CoverFlow CoverCheck CoverAffine CoverInputs
def signed (n : ℕ) : ℤ := if n%2=0 then (n/2:ℕ) else -((n/2+1:ℕ):ℤ)
def cutForm (v : ℕ) : F := ⟨signed (v%32),signed (v/32%16),signed (v/512%16),
  signed (v/8192%16),signed (v/131072%16),signed (v/2097152%32)⟩
private def coefficientWord (shape : ℕ) : ℕ := (0x111211012211013121022112000133000123000132021121001141112111031211121121013112000011013311002311022111000113011311013111121111000013001231023211011212000212001321211111023251002211000232012121000221011221000021001311001131002321011122002112111111011112001331011121012112001122000131000122001212000012001221011211021111012111000211001112000112002111001121001211000121011111001111000111 / 2^(24*(shape%64))) % 16777216
private def indexed : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0,_,_ => []
  | fuel+1,c,p => if c=0 then [] else (p%64,c%16)::indexed fuel (c/16) (p/64)
def firstTag (v : ℕ) : Tag :=
  if v%2=0 then .close else if v%4=1 then .branch else if v%8=3 then .take (v/8%262144)
  else if v%16=7 then .cut (cutForm (v/16)) else if v%32=15 then .short
  else .guided (1,indexed 6 (coefficientWord (v/32)) (v/2048))
def pop (v : ℕ) :=
  if v%2=0 then v/2 else if v%4=1 then v/4 else if v%8=3 then v/2097152
  else if v%16=7 then v/1073741824 else if v%32=15 then v/32
  else (v/2048) / 64^((coefficientWord (v/32)).log2/4+1)
def decode : ℕ → ℕ → List Tag
  | 0,_ => []
  | n+1,v => firstTag v :: decode n (pop v)
def forecast (cfg : Config) (g : Goal) : Tag → List Goal
  | .branch => (choices cfg g.task).map fun b => ⟨b.1.reverse ++ g.path,b.2⟩
  | .cut q => [⟨q::g.path,g.task⟩,⟨notGe q::g.path,g.task⟩]
  | .take code | .described code _ =>
    match g.task with
    | .piece s r =>
      let p:=buildPlan 9 code 0 9 r []
      let out:=CoverTransfer.FastRows.outputs p (p.blocks.headD default).1 (p.blocks.reverse.headD default).1
      [⟨g.path,.afterStep s out⟩]
    | _ => []
  | _ => []
def child (cfg : Config) (g : Goal) (op k : ℕ) : Goal :=
  (forecast cfg g (firstTag op))[k]?.getD ⟨[],.dead⟩
end CoverCodec

namespace CoverCodec
open CoverCompact CoverTransfer CoverFlow CoverCheck CoverAffine CoverInputs
/- Pack the final child directly to keep the public certificate within its file limit. -/
def Children (cfg : Config) : List Goal → Prop
  | [] => True
  | [g] => Excluded cfg g
  | g::b::bs => Excluded cfg g ∧ Children cfg (b::bs)
private theorem all_children {cfg : Config} : ∀ gs, Children cfg gs → All cfg gs
  | [],_ => True.intro
  | [_],h => ⟨h,True.intro⟩
  | _::b::bs,h => ⟨h.1,all_children (b::bs) h.2⟩
/- Each leaf runs a short list of checked instructions. -/
theorem leaf {cfg : Config} {g : Goal} (n data : ℕ)
    (ok : replay cfg (decode n data) [g]=some [] := by decide +kernel) : Excluded cfg g :=
  block_compact ok True.intro
private def cutAt (i : ℕ) : ℕ :=
  let bank : ℕ := match i/8 with
    | 0 => 0x80100024001009000000004100100044200000081000040001
    | 1 => 0x8108402000108000488002300081004000010081008402001
    | 2 => 0x9000422000200080c422001110008c0200421108004020401
    | 3 => 0x190000880021001000c04002501810008022032008804000240
    | 4 => 0x1004402203110808c442021010010c4402010088100022042
    | 5 => 0x100080c42000200801100002411108804060042110080c442205
    | 6 => 0x8900024000322000944400250082090028020010000c060402
    | 7 => 0x110880c06420120800840024011000804442000200008c820020
    | _ => 0
  (bank >>> (26*(i%8))) % 67108864
private def planAt (i : ℕ) : ℕ :=
  let bank : ℕ := match i/8 with
    | 0 => 0x6be61afb8bb6bafaf2bbeb9ad986bb62eeee
    | 1 => 0x6bbb2daeebebb9adb8bbb99adac6ebe1aef8
    | 2 => 0x66b62eedabebe9afae66be1aeeebbbcadaf2
    | 3 => 0x6eb69baeebeb69afacbb6b2eda66b6b999b8
    | 4 => 0x6ebeaeeecb6b6999986e6e1baf26eb61aeda
    | 5 => 0xbbeb1bbb8b66baf9aeb6b4aeed8abebaaf9a
    | 6 => 0x66b6bbaeeeeb6aeed2bbee199ac66ee19aee
    | 7 => 0xeebe1b99866bcaed98abee2f9babbe6af6ae
    | _ => 0
  (bank >>> (18*(i%8))) % 262144

private def frequent (table : ℕ → ℕ) (width v : ℕ) : ℕ × ℕ :=
  if v%2=0 then (table (v/2%64),v/128) else ((v/2)%2^width,v >>> (width+1))
def readOp (v : ℕ) : Tag × ℕ :=
  if v%2=0 then (.close,v/2) else if v%4=1 then (.branch,v/4)
  else if v%8=3 then
    let (code,b) := frequent planAt 18 (v/8)
    if b%2=0 then (.take code,b/2) else
      let k := b/2%1024
      (.described code ((b/2048)%2^k), b >>> (11+k))
  else if v%16=7 then
    let (code,b) := frequent cutAt 26 (v/16)
    (.cut (cutForm code),b)
  else if v%32=15 then (.short,v/32) else
    let (w,b) := readWeight (v/32)
    (.guided w,b)
def directTags : ℕ → ℕ → List Tag
  | 0,_ => []
  | k+1,v =>
    let (t,b) := readOp v
    t :: directTags k b
theorem certified {cfg : Config} {g : Goal} (n v : ℕ)
    (ok : replay cfg (directTags n v) [g]=some [] := by decide +kernel) : Excluded cfg g :=
  block_compact ok True.intro

theorem closed {cfg : Config} {g : Goal}
    (ok : replay cfg (decode 1 0) [g]=some [] := by decide +kernel) : Excluded cfg g :=
  block_compact ok True.intro

def agrees (cfg : Config) (g : Goal) : Tag → Bool
  | .cut _ => true
  | .branch => !(choices cfg g.task).isEmpty
  | t => decide (go cfg g (tagged cfg g t)=some (forecast cfg g t))

private theorem agree_sound {cfg : Config} {g : Goal} {t : Tag}
    (ok : agrees cfg g t=true) : go cfg g (tagged cfg g t)=some (forecast cfg g t) := by
  cases t with
  | cut q => rfl
  | branch =>
    have hn : (choices cfg g.task).isEmpty=false := by simpa [agrees] using ok
    simp [tagged,go,forecast,CoverFlow.cachedChoices_eq,hn]
  | close => exact of_decide_eq_true ok
  | take n => exact of_decide_eq_true ok
  | described n data => exact of_decide_eq_true ok
  | short => exact of_decide_eq_true ok
  | guided w => exact of_decide_eq_true ok

theorem fork {cfg : Config} {g : Goal} (word : ℕ)
    (children : Children cfg (forecast cfg g (firstTag word)))
    (ok : agrees cfg g (firstTag word)=true := by decide +kernel) :
    Excluded cfg g := go_sound (agree_sound ok) (all_children _ children)
end CoverCodec
end

section
open CoverAffine CoverCheck CoverFlow CoverInputs CoverCompact CoverCodec

structure CertifiedGoal (cfg : Config) where
  goal : Goal
  valid : Excluded cfg goal
namespace CompactBranch7
private def cf0 : F := ⟨4,0,0,0,0,-1⟩
private def cf1 : F := ⟨-1,0,0,0,0,1⟩
private def cf2 : F := ⟨-1,0,-1,0,0,1⟩
private def cf3 : F := ⟨-2,0,-1,-1,0,1⟩
private def cf4 : F := ⟨1,0,1,1,0,-1⟩
private def cf5 : F := ⟨0,0,1,0,0,-1⟩
private def cf6 : F := ⟨0,0,0,0,0,-1⟩
private def cf7 : F := ⟨-5,0,0,0,0,1⟩
private def cf8 : F := ⟨0,0,-1,-1,-1,-1⟩
private def cf9 : F := ⟨4,0,1,1,1,0⟩
private def cf10 : F := ⟨1,0,0,-1,-1,-1⟩
private def cf11 : F := ⟨2,0,0,0,-1,-1⟩
private def cf12 : F := ⟨3,0,0,1,1,0⟩
private def cf13 : F := ⟨2,0,0,0,0,-1⟩
private def cf14 : F := ⟨2,0,0,0,1,0⟩
private def cf15 : F := ⟨2,0,0,0,1,-1⟩
private def cf16 : F := ⟨2,0,0,0,0,0⟩
private def cf17 : F := ⟨3,0,0,1,1,-1⟩
private def cf18 : F := ⟨2,0,0,0,-1,0⟩
private def cf19 : F := ⟨4,0,1,1,1,-1⟩
private def cf20 : F := ⟨1,0,0,-1,-1,0⟩
private def cf21 : F := ⟨0,0,-1,-1,-1,0⟩
private def g0 := rootGoal seven
private def g1 : Goal := ⟨[cf0],.piece .first seven.row⟩
private def g2 : Goal := ⟨[cf1,cf0],.piece .first seven.row⟩
private def g3 : Goal := ⟨[cf2,cf1,cf0],.piece .first seven.row⟩
private def g4 : Goal := ⟨[cf3,cf2,cf1,cf0],.piece .first seven.row⟩
private def g5 : Goal := ⟨[cf4,cf2,cf1,cf0],.piece .first seven.row⟩
private def g6 : Goal := ⟨[cf5,cf1,cf0],.piece .first seven.row⟩
private def g7 : Goal := ⟨[cf6,cf0],.piece .first seven.row⟩
private def g8 : Goal := ⟨[cf7],.wide true seven.row⟩
private def g9 : Goal := ⟨[cf8,cf9,cf7],.piece .first seven.row⟩
private def g10 : Goal := ⟨[cf8,cf9,cf7],.piece .first seven.row⟩
private def g11 : Goal := ⟨[cf10,cf9,cf7],.piece .first seven.row⟩
private def g12 : Goal := ⟨[cf11,cf12,cf7],.piece .first seven.row⟩
private def g13 : Goal := ⟨[cf13,cf14,cf7],.piece .first seven.row⟩
private def g14 : Goal := ⟨[cf15,cf16,cf7],.piece .first seven.row⟩
private def g15 : Goal := ⟨[cf17,cf18,cf7],.piece .first seven.row⟩
private def g16 : Goal := ⟨[cf19,cf20,cf7],.piece .first seven.row⟩
private def g17 : Goal := ⟨[cf19,cf21,cf7],.piece .first seven.row⟩
private def g18 : Goal := ⟨[cf9,cf21,cf7],.piece .first seven.row⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k4 : CertifiedGoal seven := ⟨g4,(fork 0x4222037 ⟨(certified 157 0xec7f4ac87ff4ac7f07dfdbe6df49585ff5cc67c561c60e561c3edad41608d65fee11c1ffe58dcbf9697d1b875ff52e31b86fee19e370ebfe0a42d9948b77bf948bf77be8f7cd4225ff533d416218224600fffc462003b859643ff1383fee5d5ff72eaff73efb9f7dcfbe9259effd65614fe2b1489007fe22e96a0b119800ee231000dc9ef8731f8731f85d2a4d000ffe95268007fe4f49e9730be52a17f26217e15839831fff13927ffb9757f91f7dcfbee7df49985ff56f54161dfbe4f7c2c3d8c9c9e4e4f0f631386fd76077fc138cfc091a132562719ffdcbabfee5d5ffbbf7ee5d21ffee7df72557e2c99957f2afd55fb526655fd2ab7e556f9010b426d53d50588cc0077135c7f33c3fccc71fb73719ff91416b0591e1fccf0ff35c7f33c3f9165ecab4803ff018d0960b0019006e3719ffe77f3be8f7c4bbea5aa82db0bfc466207bc4fdf97bea1c67fea1c67fe37c6f8df1bee7df2abf7d7b19fd8cf824941416233303dc466205b88c44077),(certified 269 0x1fdf8a23f8a42ebac0bc3faa6baeb1008816f2347f1485dd59f3f7d535dd5880440b70bedfa0edfaedfaedfa2250b62b3e7efaa6beab1008816e411100dc820000bb6fd41aff6fb6fb03f7c52175d617506b007f6a0d2f8007f4d18c01fd1ca85cd585ed06d6d6d09285b15904440372080002eabde82c89fbf36cdff9b63f95e37fc458df467e8004b427a2c13c3faa69e8b1008816e47bf946bf47be8f7cc94687fcc7b1ffefdf1174cb7e0d9e14c6b175b0e5d16a84e45a9b7a0b37be12e3f0b37a37a37a3be852e0d2401ff819616d95b3dfca757f9a3194ffd1ef91efa41c1feaede82cd38a535fcbdf97bf72eaff1be73efa4919effd65614fe230e56291200ffc8ccf8cfad682c460000b84727be4f7c77ef85d2b15ffa368c001ff93d13d529ae8d97ea562bfe51b2fcb685b656168e37c27087fa5f4dc6fa27e84bd1bad7a15858dc1e9c1cdc6fa27e9b838370d34803ff212cde15880c00f7b9757f923194ffce7df73efa4cc2ffabe7a0b0efdf5d8fc2e9926ffa9926ffa98da46200ffd4a6b07466bf13188fc1d181d19400ffce985f8565d837ffb9757f923194ffc47df73efb6d19e9fff175321fa556f82d1883fd2ab7c2ec7bf8f70b426d573d0588c0001704b8fe6c8ff3247f33c3fd071fe8d8fe8b35631432007ffb70a86401ffb6e150c803ff0256172c5cd91fe648fe4f4b8b69003fffa0e3f91654158c400ffd68e7d68e7c4705f861e97e9170b5a2c024202b9359bff2995fe474653ff23df23219effd618703ad3d05aa8224600fffc462003b89863f97bf2f7ee5d5fee7df73efb9f7d3433dffae8c29fd46291200ffc45d4b416233001dc462001ba87)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k5 : CertifiedGoal seven := ⟨g5,(fork 0x4020017 ⟨(fork 0x4220017 ⟨(certified 197 0x9ef93df1dfbf4a6bf0b9da30399bc4f41da76ff073032b2801ff8445aed2bb9757f923194ffce7df73efa4cc2ffabe9e0b0efdf5d8fe98d5fe164f437054803ff15d89a9003ff04e4fca65a7f92f10c2cad30432007fe4e4f11cc14c801ffc5f46e12a401ff92398259003ff4e6357fc02096b64ac2d698d5ff4cb06cc400ffc1b9495400ffe658232e2007fe9cc6aff85a608ff2727883599b2b018a002e1241015ee5d5fe48c653ff11f7dcfbe85d4c87e955be955be01133724daae9e0b1180002fc7dfe3ef88b8e7ff0ba2e1d7fdc7d51719fb8fa14e6f0d592702e868fe7787f572e33ffa9a3f917a4b7d17deb73e1ad69e0b24e8feb67279b6cb097b4f05de78befedc2bfc2178ccf27b1b3a6759d10aa4e0585c5f517d117d02ec93816401302de468ff93f7cdcb8cffe668fe45a5f406fd51707836ad3c1739d62e4f0018a13c1671f7f24d7e90e3f97b2cb11c1ed9661f820dba78bdb657f95d194ffd17df26ec1fea6a782c039bdf89fbf13f7ee0d7e17b70874401ff809737804b9bc60cf5e56162f5dbf43299ec85be048b736560121005f29d5ff97df11efa41c1feaea782c462003b807be161bf49c9e1383c04e0649007fe0cf5ab4aee5d5fe48c653ff73efb9f7dcfbe85cbb9f4b9b57f9736afe9773e062cb4936aaa782c466003b88c40037),(certified 242 0xfef858b981ff03b9a6bacd8b83fd7461c17303fe0bb34dd5904000178a23fcafdf2cd0e3438021ad5dd605e1fd750ad4003ff057dabbac802205bc4d1fe57ef966871a1c008ab57d59154b3ffd750ad4003ff057dabeac802205b90400017dbedbedbef2fdf0bef97b4d0e3438028ad5dd6166e37c6e05fc89fa00875a69ac2a69aeb301981ee201100dfd93f85f7cbda6871a1c00a6b57d5859b8df5cac3fc3d8cfc89fa1383c037d6992b28fbebd3e80259a6eacc06607b880440372080002eabe782c89fbe5efdf5b5f467e81b981ff07b9a5a2cac23fd151fc8b3438d0ea866fe06d5a9e2c8b63faea19bfe52b5000ffc2176a78b2008816e8f7c8f7d1ef926e8ff2247f22e27e9a1c687361c0eeb53c5ed7b07f872f639fff27efb71c7f59a22ffa2cbd83cdeb5f72161fe97d17b19f8071ad291616fdf5b5f467e8011e6968b301981ee201100dd4dcf059bdf0971fdc1afc2fb7e86e0f026e38ff0dc2c9200ffc0e96bb4ac93a3facd0e34383733e0ce2185f4023ddbf7a0137e2ba0143e9d07191100af94eaff67be8f7c8f7d20e0ff5773c1669c1dfbe4f7c238e3f5961c68724e33f34389c9e4e1eff47a3bc430bdb94ebfe29c37e8beb6e51edb947803c5ad92b0b99636c306d1003ff4dd8608c62007fe2c3932c6ae158c003ff0cbb336565244035c862203bdcbabfedd57f72e90fff39f7d0b0e671fd2ee7c398e5dcf873180cd9b926c2c6590fd2ee7cb0e6870d0f2ee7cb0e34384365a49b1811012eb2c381dae782c460000b847)⟩),(fork 0x4200007 ⟨(certified 252 0xb58fc2e5d9bf8872934803ff11f56b4585acb178139716b0f3fe23e9968b010a002e1783f52ecdfc28b5cf1609e1fd647d01feb9e2c040203b85e0fd2c38d0f2ecdfcb0e27dba78b04f0feb2c3b551623e82ff74f16020101dc042400bb9f7dcfbe73ef90b0e63c1fa4c385d6b9e2c2c398f07e8cb14fe4dfa9872c38c96e9e2c042400b85a3d4c3a3d4c3e52df4c3852b5a9161556b45808040770b2b2c1bfa61d658bc8f462c4bf95964cff4c3893b329161792ab11ccf828d32d16002501dc042800b800040175a61c0eb5bc16b7cb7d6f82787f59399f04e67c15d130a6bbcac040203b81787f59a1c68709ccfae8c6f12221808480373762ff3762ff1cfbe96c1feaeb782cd3adf5be3565fc2c4393bfc1dd5bc16176ac6035626562c01ff897a6782c402400b85ccfd042d6b0582787f575bc1779c2cd0fdbf4d0e6870dedcb0582787f5773c1779c402400bb9f7dcfbee7df10b11fa085ad60b14e2ffbce1556f058800c0770b59a55fd1eacd2afe687136dcb058a717fde70bb946afe2e5141fe1e699e0b100180ee2012005d416f058b7d6f82787f59387bfc1393c9c3dfe8f452a2609e1fd66871a1c4e4f270f7fa3d14a21884480370b1a05d18b7e34185adb2b1180806e6ec5fe6ec5fed7df39f7d0b975bebb33ebb33e59a55fc57cdc936aab782c0388c00017),(certified 177 0xab1f873f7d60e1eff06b56d75873f7d708cf02ac3cff867a66bac402800b8cbf7d60e1eff06b56dd58cbf7d708cf01561e7fc34d337562014005c820000b8524605e1fd5d7775de70b3438046f181787f5bbd0043b1de71009002f12c7f14d77d5914c7f575df5779e258fe2cd0e0096732298feb77a0047dd7d5de71009002e4100005d57efaafdf157efa16abf4014a4616abf460fd012de31009002e16e7d2e56fb9f40676b69aca3efaaadaebbce17728b3f2e5122ffca33ce7d59a306cb334d651f7d634006e99aeb001280ee2014005c000200bb2fdf16abf400adaefab65fbe2d57e8c1fa0136731009002e16e7d2e551ee7d1171822dad92b28fbeaab6eaef385dca2cfc232c99ff28cf39f54b03e435837f08eb3325651f7d634003b4cdd580094077100a002e0001005c820000baaede0b)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k3 : CertifiedGoal seven := ⟨g3,block_compact (ts:=decode 1 0x4022037) (out:=[g4,g5]) (by decide +kernel) ⟨k4.valid,k5.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k6 : CertifiedGoal seven := ⟨g6,(fork 0x4020017 ⟨(fork 0x4220017 ⟨(certified 161 0xeeff77cb347e40d1fd7dd0004a8985c1f5dd000fdaef2b020080ee4ec5fe23f7cbbfb7f6fa4ac2ffabea70b007f7ebe9bf7c2fba2cc93f82e4f07110c9d8bfc91d29ffa0fbfb7d0ba590fd08b7d08b7c043cdc936aba9c2c460000b9bdf37be25d247ff97c2c1c9e015cf3c168f7f29d5fe10bb567811f412659c0b0a9e782c400003bac1c9e005e8538581bf7c37ef85e3d01bbe9e2f2955fe57694ffc8f7c9b307fa9aa70b00eb7c77efb747e10e5bff3c93fad685a1681dcf5e566ec5fe1bf7dafbe73efa5b07fabaa70b118800ee26fdf4dfbe21f7d62e1734003ff17278b85cd000ffc36e7af2b0b172780a56af2b229881ee4ec5fe48e94ffdb7f6fa167667ceccf9d99f3b33e050cb4936aaa9c2c466003b88c40037),(certified 259 0x2e8ffafbe14699e7ef94f182787f5dca53fc0df632008816ed1c2ac33cfdf2f6d13f86dbb4646401ff8a16e6bac13c3faee5d595200ffc5cba56a401ff865f735d6400102dd53800400170a54e458fef3f7ca9ccd94e0afff5dca53fc0dfbafab2008816ed1c2ba39163fbcfdf2f6d13f836dda323200ffc51b737566ca7057ffaee5d595200ffc2e5d2b5200ffc337b9bab2000816ea9c002000b9040001755fbe157efa16abf4005b3d7758558639fbe5e0fd15d1df826fd0f2dcd75aa70008002e16abf4002f9ebeac2ba365fbe73f7cbc1fa2ba3bf026fd0f6dcdd5aa70008002e4100005d57d3858dd1f88fdf22d8feb9766fe0677d3c5a628fe5c0fd08e3bf5a1c36b74f1649d1fd732a527fc28e106401ffa73013fe1bbdd3c5d07fce45b1fd72ecdfc0cef968b4c51fcbec95cbfe6dcb4a9007feec94fbfe385b968b24e8feb11cc595a801ff9d6937fc4730ad6a007fe227dcb45888040b7a4e0010005dcfbe39f7c873f7d63bf43b453f89875a1c48cf4f1621f7d698701fbe5a2d9e87f2c768c1da66ff2ddcf9768c55b72d1749c002000ba9ba70b5be5bf5747e1ee4ff59399fa480f85310cdd8bfc3be39f7d2d83fd5dd3859a71618ffbbe7127f5f740c3835947f05c9e1aca3f862cf5e564ec5ff4c8bf2efb6fa1630c87e3b33e18712b2afe4acabf8eccf861c12796926d618701fae9c2c460000b847)⟩),(certified 250 0x127ef8747e1401851a6401000dc2aeefab0a54c802001b90400017d3efe9f7cd3efa1401851a6401000dc670febebe81d68c670feb836785c6f813a30e76cd3598040077080000ae15777d5852a6401000dc670febab27c233e6fa075f443ddb2563387f5d593e119f06cf4df42e37c13a31a36cc9598040077080000ae4100005d57738586bf7d3a3f007efae668a7f0ec9bf9a1c41ddcf1600fdf5ccd14fe0764dfcd0e21efa78b44fb7f6fb6f92a7efac668a7f2eccf9a1c3dddcf1654fdf58cd14fe17667cd0e1fefa78b44e54fdf5f74b0f28cf2c59ff28cf0b34631eed48b2a7efafba5875862f4a33cb167f96b0782cd2e3f6d948b210800ee1000015d658701f6b9c2cfad18fcf803f7d62e67c0b99fa6269bfe24d13007efac8b82a401ffd3134dff12e21888400773662ff3662ff07bedbe94c1feaeb9c2cd39f3f68c7e23a5fc01fbeabb582c01fbeabe582c802001bedfdbe119c3faaed60b19c3faaf960b2008006ea0b9c2c35fbe7c01fbeb170f7f82e4f170f7f847a2600fdf58b93c8b82a401ff83e886411001dcd98bfcd98bfe94d5fedbe859d8df5999f5999f01fe6e49b555ce1601c460000b847)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k2 : CertifiedGoal seven := ⟨g2,block_compact (ts:=decode 1 0x4002017) (out:=[g3,g6]) (by decide +kernel) ⟨k3.valid,k6.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k7 : CertifiedGoal seven := ⟨g7,(certified 52 0x1487f0a42542c3a889ff045252a1619c2a6950b9cea09942e90fe4e25fc1149294d854ca53739d533285807)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k1 : CertifiedGoal seven := ⟨g1,block_compact (ts:=decode 1 0x4000017) (out:=[g2,g7]) (by decide +kernel) ⟨k2.valid,k7.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k9 : CertifiedGoal seven := ⟨g9,(certified 1 0x107f)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k10 : CertifiedGoal seven := ⟨g10,(certified 1 0x107f)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k11 : CertifiedGoal seven := ⟨g11,(certified 1 0x107f)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k12 : CertifiedGoal seven := ⟨g12,(certified 1 0x107f)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k13 : CertifiedGoal seven := ⟨g13,(certified 1 0x107f)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k14 : CertifiedGoal seven := ⟨g14,(fork 0x4002017 ⟨(fork 0x4022037 ⟨(certified 158 0x77effcfdf1485d7582787f54d75d6201102de678fe290bbab26a8fea9aeeac402205b85b387033873387338711285b1593547f54d7d56201102dc822201b9040001739f7ee517ee7df39f7d2e0feabde82c89fbf36cdff9b63f95e37fc4582fd8e80043427a2c13c3faa69e8b1008816e47bf948bf47be8f7ca707f536f4166f7c25c7e166f46f46f41d0a5c1a4803ff4d623f07885b6579df07b03ff8c897fd1ef91efa9c1fd64d1810f6f41669c239f3e01fdf0bbb22bff28d18003ff22a5632ec8aff86b11fa5197e5442db2b0b97a2e078b89affb9f49c6f877e85c21fe0b93c0703985003ff326db615859393c4e37c3bf477e80efd162dfc15808c41372cc0ffcc917f6dfdbe8707f589047f063f3d05a8702ac07fc9b4d7ff5f55fbeabf7dd83fae9007f05feb50588444077),(fork 0x4020017 ⟨(certified 135 0x77ef8593981ff03b9a6bacd9383fd7af427303fe0ab34dd590400017f9fbef3f7cb230e230e0096b577582787f5dcab5000ffc15f6aeeb2008816f23c7f79fbe5918711870026ad5f564972cfff5dcab5000ffc15f6afab2008816e4100005dcfbe73ef9cfbe9707f55f3c1644fdf287efac6c740dcc0ff831cd2d165611fe8a8fe459187118754337f03aad4f1645b1fd750cdff295a8007fe10bb53c5900440b747be47be8f7ca707f5373c166f7c25c7f708bf22d8feb230e4dc1e461c37279b99f0b510c2c4e08c2801ffdbd0dc9e0a188e83a721fe77d1ef91efa9c1fd6a411fc0cfb9e0b34e11cf9f00fefd2b1fada3bfe1c87e46697f6dfdbe8707f5bafd043f4f05a87),(certified 191 0x598fc3dfbeb170f7f835ab6bac3dfbeb956781661e7fc33d335d62014005c81a3fac5c3dfe0d6adbab2068feb956780b30f3fe1a699bab100a002e4100005c292304f0feaebbbaef3859187009de304f0feb59fa00a763bce2012005e468fe29aefab24a8feaebbeaef3c8d1fc5918700533992547f5acfd002beebeaef3880480172080002fb7f6f9b7d0e0feabb782c0e63f0b9766fe21ca4d200ffc47d5ad161634c5e04e5c1cc3cff88fa65a2c042800b85a4fd4bb37f0a2d73c582787f5b5f407fae78b010080ee1693f530e230f2ecdfd30e28dba78b04f0feb4c3b698cd7d05dee9e2c040203b8084801773efb9f7ce7df25c1fd693f410b5bc16b7cb7d6f82787f59399f09c9e4e67c1dd130bda4e085aef2b010080ee09e1fd6461c461c4e4f2733e11a2185b0fd6baadb49d87e88388c040203b808480372e43f3ba3f1cfbe9707f5bafd023eb782cd3847)⟩)⟩),(fork 0x4020017 ⟨(certified 209 0x58c7e6bf7c28d34dd1fca78cfdfbebca4a7f81bec6401102dda3855869ba3f97d889fc3b21a323200ffc50b735d67efdf5e542b2a401ff8ca84ad4803ff0cbee6bac800205baa70008002e14a9ccd1fe6e8fe54e66cb7057ffaf2929fe06fdd7d5900440b768e15d1ccd1fe6e8fe5f6227f076434646401ff8a36e6eacd96e0afff5e542b2a401ff8654256a401ff866f73756400102dd53800400172080002fb7c6df4383faafa70b1318fc1ef916c7f5cbb37f033be9e2d31c7f2ee7e8471dfa8c38716e9e2c93a3fad643293fe147083200ffcbd809ff0e1ee9e2e83fe722d8feb9766fe0677cb45a638fe5f64ae5ff36e5a54803ff764a7dff1c2dcb4592747f58dd8b2b5003ff3ad26ff8dd856b5003ff10bee5a2c440205bd270008002ee7df1cfbe4b83fa9ba70b5be5bf4919bfc8323fac9c9e4e67c134430b0e82727927e85d88e839721f91f7c73efa5c1fd62411fc06bdd3859a708f8f7f1efa918fc93efaf1e81c7bf80727838f7f0a144c2eac7a00e4f029b5de56040101df643f35fbe6bf7d57efaafdf760feb75fa047f5385a87),(certified 97 0x23be18c7e1401851a6401000dc2aeefab0a54c802001b9040001755fbeabf7c55fbeec1fd5773859ddf2c63f007efae94d53f8764dfc8c3889bb9e2c01fbeba5354fe0764dfc8c388dbe9e2d13edfdbedbe4383fae60a3fe06ed73859f52b1f9f007efac5ccf82e4f1733f4c6d37fc59a2600fdf58b93c8b82a401ffd31b4dff17221888400770e43fa835fc1f7db7d0e0feb75fa025eb9c2cd3847)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k15 : CertifiedGoal seven := ⟨g15,(fork 0x4002017 ⟨(fork 0x4022037 ⟨(certified 147 0xa563f0b8fc2e3f2e0fcec8fdb7d0e0feb590e2b0eb021cd200ffcaccf8c5ad682c3bf7c438fc2e9d26ffa9d26ffad5948c401ffa99165ab35f85ac47e5ab03a32801ff9c90bf0ac21c1bffc6fdfdd0bf9afbee7df4b83fad6107f031b9e82c12e3fc5fbf22c7f17a5c5b4801fffcc91fc8bb573eb573e518c07a9c5003ff2c387385bd162e66ffca757f9b5653ff23df29c1fd658703ad3d05d8a7f2d98fcbe5fd9617fddefa3df47bea707f5db46b68bc683eda2f113d2d0588c400771188006ea1c10e3fa6643ffa663f23efb9f7c73efa5c1fd7321cc3f4c3f430dad4160d997fb6660fff50e06ffecf7f2957ecf7d1ef94e0fea67a82c53b1f84b96ffc25cb7ff34cc1ffecf7d1efa3df5383fac8e8dd7d5a0f23a2f10fcb50588c400771188006e7c763f1d8fc2eec268007ff76134003ff257617c5c9ebb02fe4b42fc2b0ec18fff85c93ff8721f977f6fedf4383fac87bf829dea82c462203b88444077),(certified 238 0xf9f14cbf858ec9dfe0deade0b0ba98c053132b1600ffc47d33c162012005c2cefa075ad60b02f0feaeb782ef38591874be9187230e1ddb960b02f0feaee782ef388048017dbfb7f6f88707f505bc161f3e05e1fd62e1eff0b967f0b93c5c3dfee7d1aa8981787f5918711870b93c5c3dfee7d16221884480370b2e805d0356b6cac2cba023e88fa5d11f441b736560214005c460201b9707e7647e68c9bfdb7d0e0feb21c5ff035ab782c03801fdf3e11b71fad30e230e45c67e461c2e4f170f7fb9f47d8861634c6261c9870870661400ffc34c625c37e1176e6cac862203b9707e47497f3b20ff6df4383fac61c5ff4c3851ae782c3bf7c438fed58bfc2cba1b82a401ff88871352007fe09c9f94eb4ff25e21858db1abfe1b84a9007fed817f2f6357fc1b30668e2c01ff86d823fc9c9e1d36e6cac248202b876807ff6c8bf35f7dcfbe9707f5ac20fe06374f05f1f7f8fbe22e39ffc2e8b875ff71f545c67ee3e8539bc35649c0ba1e3f9de1fd5cb8cffea78fe45e9adf45f7adcf86b5a782c93a3fad9c9e6dbac25ed3c1779e2fbfb70aff0b707f58b93c006284f059c7dfc945fa448fe5ecbac4707b65d87e0836e9e2f6dd5fe475653ff45f7cb707f5353c1601cdefc4fdf89fbf708bf0bdb843a200ffc04b9bc1b93c25cde3867af2b0b17aedfa194cf642df16e1bf05fb736560121005c1e80ffbbdf11efa9c1fd643dfc0afa9e0b118800ee231000dd43907)⟩),(certified 160 0x18f7f1efd2c7e2465fca9fbeabb582ca9fbeabe582c802001baafdf55fbe1d83fa82e70b23bf8f7ca9fbeb070f7f81cb3f8393c1c3dfe17689953f7d60e4f20e0a9007fe0fa21904400770e0fc8c937f9a24eff957efbb07f5fafd012d5ce1601ca58ff1ef9a69fd78f42c386651fc07278cca3f860cf5e561c1f91925fc8c937f957efbb07f5d0e2ff961c13eba70b007f7cf9afdf0ba83b24fe0b93c1a4432e0fe94d7e27bfb7d0e0feb1841fc067753859bdf37be218c91ffe5f0b072780573cf05a3dfca757f85383fac1c9e005e85385877df3bef85e9f407efa78bca657f91d194ffc8f7ca707f5354e1601d6f8efdf4c63f0872dff9e69fd6b42d09c9eb416e7af2b2e43f3bef9df7ce7df4b83fac87bf80b7aa70b118800ee231000dd43907)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k16 : CertifiedGoal seven := ⟨g16,(certified 123 0x5187fa30fe0bdf5a61734003ff4c9e985cd000ffc33e7af2b0b4c9e0255abcac8a6207bcc1f92497f30fdf61fbeac1fd7ebf408eaa70b1af7c3a37fec1f93497fd3efe9f7f4fbecc1fd6438bfe0cea9e0b14b1f81c7e071f8707eabf7d57efaafdf760feb190e1810e69007fe206a5a0b15321ff85c1fe5c1f8d30bffb7f6fedf4383fad64396101ff0af4b505877ef977d7606ffe2719ff976509003fff8dfbe6ec7e6ec7ee7df4b83fad6107f0319ea82c1b867fe3719ffa77d3be8f7c56fa96aa0b37be6f7cdef9bdf047be76fafafbd7d4e8df06178282c466207b88cc40b7118880ee211101de63f67)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k17 : CertifiedGoal seven := ⟨g17,(certified 1 0x3f)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k18 : CertifiedGoal seven := ⟨g18,(certified 15 0x130fe321fc643f8c87f190fe321fd60fcd23f2b0fe460febf5fa084a0a0b)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k8 : CertifiedGoal seven := ⟨g8,block_compact (ts:=decode 1 0x1) (out:=[g9,g10,g11,g12,g13,g14,g15,g16,g17,g18]) (by decide +kernel) ⟨k9.valid,k10.valid,k11.valid,k12.valid,k13.valid,k14.valid,k15.valid,k16.valid,k17.valid,k18.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k0 : CertifiedGoal seven := ⟨g0,block_compact (ts:=decode 1 0x1) (out:=[g1,g8]) (by decide +kernel) ⟨k1.valid,k8.valid,True.intro⟩⟩
theorem excludes : Excluded seven (rootGoal seven) := k0.valid
end CompactBranch7
end

section
open CoverAffine CoverCheck CoverFlow CoverInputs CoverCompact CoverCodec
namespace CompactBranch8
private def cf0 : F := ⟨4,0,0,0,0,-1⟩
private def cf1 : F := ⟨-1,0,0,0,0,1⟩
private def cf2 : F := ⟨-1,-1,0,0,0,1⟩
private def cf3 : F := ⟨-2,-1,-1,0,0,1⟩
private def cf4 : F := ⟨-2,-1,-1,-1,0,1⟩
private def cf5 : F := ⟨1,1,1,1,0,-1⟩
private def cf6 : F := ⟨-1,0,-1,-1,0,1⟩
private def cf7 : F := ⟨0,0,1,1,0,-1⟩
private def cf8 : F := ⟨1,1,1,0,0,-1⟩
private def cf9 : F := ⟨-1,0,-1,0,0,1⟩
private def cf10 : F := ⟨-1,0,-1,-1,-1,1⟩
private def cf11 : F := ⟨0,0,1,1,1,-1⟩
private def cf12 : F := ⟨0,0,0,-1,0,1⟩
private def cf13 : F := ⟨0,0,0,-1,-1,1⟩
private def cf14 : F := ⟨-1,0,0,1,1,-1⟩
private def cf15 : F := ⟨-1,0,0,1,0,-1⟩
private def cf16 : F := ⟨0,0,1,0,0,-1⟩
private def cf17 : F := ⟨0,1,0,0,0,-1⟩
private def cf18 : F := ⟨0,0,0,0,0,-1⟩
private def cf19 : F := ⟨-5,0,0,0,0,1⟩
private def cf20 : F := ⟨0,-1,-1,-1,-1,-1⟩
private def cf21 : F := ⟨4,1,1,1,1,0⟩
private def cf22 : F := ⟨1,0,-1,-1,-1,-1⟩
private def cf23 : F := ⟨2,0,0,-1,-1,-1⟩
private def cf24 : F := ⟨3,0,1,1,1,0⟩
private def cf25 : F := ⟨2,0,0,0,-1,-1⟩
private def cf26 : F := ⟨2,0,0,1,1,0⟩
private def cf27 : F := ⟨2,0,0,0,0,-1⟩
private def cf28 : F := ⟨2,0,0,0,1,0⟩
private def cf29 : F := ⟨2,0,0,0,1,-1⟩
private def cf30 : F := ⟨2,0,0,0,0,0⟩
private def cf31 : F := ⟨2,0,0,1,1,-1⟩
private def cf32 : F := ⟨2,0,0,0,-1,0⟩
private def cf33 : F := ⟨3,0,1,1,1,-1⟩
private def cf34 : F := ⟨2,0,0,-1,-1,0⟩
private def cf35 : F := ⟨4,1,1,1,1,-1⟩
private def cf36 : F := ⟨1,0,-1,-1,-1,0⟩
private def cf37 : F := ⟨0,-1,-1,-1,-1,0⟩
private def g0 := rootGoal eight
private def g1 : Goal := ⟨[cf0],.piece .first eight.row⟩
private def g2 : Goal := ⟨[cf1,cf0],.piece .first eight.row⟩
private def g3 : Goal := ⟨[cf2,cf1,cf0],.piece .first eight.row⟩
private def g4 : Goal := ⟨[cf3,cf2,cf1,cf0],.piece .first eight.row⟩
private def g5 : Goal := ⟨[cf4,cf3,cf2,cf1,cf0],.piece .first eight.row⟩
private def g6 : Goal := ⟨[cf5,cf3,cf2,cf1,cf0],.piece .first eight.row⟩
private def g7 : Goal := ⟨[cf6,cf5,cf3,cf2,cf1,cf0],.piece .first eight.row⟩
private def g8 : Goal := ⟨[cf7,cf5,cf3,cf2,cf1,cf0],.piece .first eight.row⟩
private def g9 : Goal := ⟨[cf8,cf2,cf1,cf0],.piece .first eight.row⟩
private def g10 : Goal := ⟨[cf9,cf8,cf2,cf1,cf0],.piece .first eight.row⟩
private def g11 : Goal := ⟨[cf6,cf9,cf8,cf2,cf1,cf0],.piece .first eight.row⟩
private def g12 : Goal := ⟨[cf10,cf6,cf9,cf8,cf2,cf1,cf0],.piece .first eight.row⟩
private def g13 : Goal := ⟨[cf11,cf6,cf9,cf8,cf2,cf1,cf0],.piece .first eight.row⟩
private def g14 : Goal := ⟨[cf7,cf9,cf8,cf2,cf1,cf0],.piece .first eight.row⟩
private def g15 : Goal := ⟨[cf12,cf7,cf9,cf8,cf2,cf1,cf0],.piece .first eight.row⟩
private def g16 : Goal := ⟨[cf13,cf12,cf7,cf9,cf8,cf2,cf1,cf0],.piece .first eight.row⟩
private def g17 : Goal := ⟨[cf14,cf12,cf7,cf9,cf8,cf2,cf1,cf0],.piece .first eight.row⟩
private def g18 : Goal := ⟨[cf15,cf7,cf9,cf8,cf2,cf1,cf0],.piece .first eight.row⟩
private def g19 : Goal := ⟨[cf16,cf8,cf2,cf1,cf0],.piece .first eight.row⟩
private def g20 : Goal := ⟨[cf12,cf16,cf8,cf2,cf1,cf0],.piece .first eight.row⟩
private def g21 : Goal := ⟨[cf13,cf12,cf16,cf8,cf2,cf1,cf0],.piece .first eight.row⟩
private def g22 : Goal := ⟨[cf14,cf12,cf16,cf8,cf2,cf1,cf0],.piece .first eight.row⟩
private def g23 : Goal := ⟨[cf15,cf16,cf8,cf2,cf1,cf0],.piece .first eight.row⟩
private def g24 : Goal := ⟨[cf17,cf1,cf0],.piece .first eight.row⟩
private def g25 : Goal := ⟨[cf9,cf17,cf1,cf0],.piece .first eight.row⟩
private def g26 : Goal := ⟨[cf6,cf9,cf17,cf1,cf0],.piece .first eight.row⟩
private def g27 : Goal := ⟨[cf10,cf6,cf9,cf17,cf1,cf0],.piece .first eight.row⟩
private def g28 : Goal := ⟨[cf11,cf6,cf9,cf17,cf1,cf0],.piece .first eight.row⟩
private def g29 : Goal := ⟨[cf7,cf9,cf17,cf1,cf0],.piece .first eight.row⟩
private def g30 : Goal := ⟨[cf12,cf7,cf9,cf17,cf1,cf0],.piece .first eight.row⟩
private def g31 : Goal := ⟨[cf15,cf7,cf9,cf17,cf1,cf0],.piece .first eight.row⟩
private def g32 : Goal := ⟨[cf16,cf17,cf1,cf0],.piece .first eight.row⟩
private def g33 : Goal := ⟨[cf12,cf16,cf17,cf1,cf0],.piece .first eight.row⟩
private def g34 : Goal := ⟨[cf13,cf12,cf16,cf17,cf1,cf0],.piece .first eight.row⟩
private def g35 : Goal := ⟨[cf14,cf12,cf16,cf17,cf1,cf0],.piece .first eight.row⟩
private def g36 : Goal := ⟨[cf15,cf16,cf17,cf1,cf0],.piece .first eight.row⟩
private def g37 : Goal := ⟨[cf18,cf0],.piece .first eight.row⟩
private def g38 : Goal := ⟨[cf19],.wide true eight.row⟩
private def g39 : Goal := ⟨[cf20,cf21,cf19],.piece .first eight.row⟩
private def g40 : Goal := ⟨[cf22,cf21,cf19],.piece .first eight.row⟩
private def g41 : Goal := ⟨[cf23,cf24,cf19],.piece .first eight.row⟩
private def g42 : Goal := ⟨[cf25,cf26,cf19],.piece .first eight.row⟩
private def g43 : Goal := ⟨[cf27,cf28,cf19],.piece .first eight.row⟩
private def g44 : Goal := ⟨[cf29,cf30,cf19],.piece .first eight.row⟩
private def g45 : Goal := ⟨[cf2,cf29,cf30,cf19],.piece .first eight.row⟩
private def g46 : Goal := ⟨[cf3,cf2,cf29,cf30,cf19],.piece .first eight.row⟩
private def g47 : Goal := ⟨[cf8,cf2,cf29,cf30,cf19],.piece .first eight.row⟩
private def g48 : Goal := ⟨[cf9,cf8,cf2,cf29,cf30,cf19],.piece .first eight.row⟩
private def g49 : Goal := ⟨[cf6,cf9,cf8,cf2,cf29,cf30,cf19],.piece .first eight.row⟩
private def g50 : Goal := ⟨[cf7,cf9,cf8,cf2,cf29,cf30,cf19],.piece .first eight.row⟩
private def g51 : Goal := ⟨[cf16,cf8,cf2,cf29,cf30,cf19],.piece .first eight.row⟩
private def g52 : Goal := ⟨[cf17,cf29,cf30,cf19],.piece .first eight.row⟩
private def g53 : Goal := ⟨[cf9,cf17,cf29,cf30,cf19],.piece .first eight.row⟩
private def g54 : Goal := ⟨[cf6,cf9,cf17,cf29,cf30,cf19],.piece .first eight.row⟩
private def g55 : Goal := ⟨[cf7,cf9,cf17,cf29,cf30,cf19],.piece .first eight.row⟩
private def g56 : Goal := ⟨[cf16,cf17,cf29,cf30,cf19],.piece .first eight.row⟩
private def g57 : Goal := ⟨[cf31,cf32,cf19],.piece .first eight.row⟩
private def g58 : Goal := ⟨[cf2,cf31,cf32,cf19],.piece .first eight.row⟩
private def g59 : Goal := ⟨[cf3,cf2,cf31,cf32,cf19],.piece .first eight.row⟩
private def g60 : Goal := ⟨[cf8,cf2,cf31,cf32,cf19],.piece .first eight.row⟩
private def g61 : Goal := ⟨[cf17,cf31,cf32,cf19],.piece .first eight.row⟩
private def g62 : Goal := ⟨[cf33,cf34,cf19],.piece .first eight.row⟩
private def g63 : Goal := ⟨[cf2,cf33,cf34,cf19],.piece .first eight.row⟩
private def g64 : Goal := ⟨[cf17,cf33,cf34,cf19],.piece .first eight.row⟩
private def g65 : Goal := ⟨[cf35,cf36,cf19],.piece .first eight.row⟩
private def g66 : Goal := ⟨[cf21,cf37,cf19],.piece .first eight.row⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k5 : CertifiedGoal eight := ⟨g5,(fork 0x4222237 ⟨(certified 241 0x14cc15cc801fffa9982359003fff53304d2007ffea660d19003fff53335ff91f7dcfbee7df73ef926617fd65618ac0f2b03d87eac1d87e8bf2d8a2c25c7f41c87ff6cc7e1073bfecf7d9efa3df23df4d985ff58719f12c08c5003ff6c29fcb03e6fa3be66a8b85fbe26e39ffe97303b4801fff81e61a69003fffb3b1cd7fe7787fbd23fddf1fc25d4fd5370cc8803ff0c7063fe6e4fa9faa9fa13e93b64bc2d97effeaaff6fbe3b4a97fd66e4f06e4f1b93c38a5c5174960891803fff0cea58224600fffc466203b8538461003fff4d3046b2007ffe9a608d6400fffc29c98758801fff853839d1003fffdb957f8538334400ffff6e55ff17df8befa6a67bff5d9853fa9636bff4b1b5ffb31489007fe3fe2628b119980ee233100dc462201ba9d8a1cb9003fff07b17b18801fffa9d8ab99003fff53b14d2007fff9dfcefe77d1ef91efa4ec2ffaccc319853f99853fe9f660fa7d19f6854585b8ff699c1ffe59c7e5b387670e570dfed33d9c3b3870dd1c2856c5a8f657fdc7efb8fdfec65ffbdf394c97fd4dd5458a60891803fff119880ee14e118400fffcb6c5d872007ffe5b628d6400fffc29c1ce8801fffcdf9bfb72affdb957fc5f7e2fbe92d9effd6531bc531b5ff298daff9d8a44803ff1eb4854588ccc0771198806e9dfcb75fc987a938803fffc9fbf5947fc5fbf59cdff12f1d268007ff8e934003ffc749a001ffe3a4d000fff1d97fb8e97cc742fe75402f2b061c18fff830e0c7ffc8e49ffc8e49fff6e55fe0bf7e2fbedcba5ff57d55164ef89bc1da200ffff27efe2fdfaca3fd651ff27ef92f72168e4f6433c003da014d64719ff91c67ffb72affdb957fedcabff6dd7f17df45b9f5cfae7d73edbadf5ba17f2dd0bf8f300b26d57554588ccc07709ce17fca00b62f27efd1b1fcef0ff93f7ee88fe25f6c3569007fe00d2804c58000c8372b8cffcae33ffaefd77ebbfef7c8bdf53555162e17f88ccc4f7edfbea9c67fea9c67ff57dfabefd5f7eafbf57dfabefc5f7d73efacb8cf9719f2e33e5c67c2768028b119999ee233312dc466223b88c44477),(fork 0x4222017 ⟨(certified 197 0x6fbe37df4f63fa5fbea263faf693b69380015672ecb17313db49db49d03548c003ff2068e1cb3a5658500c0771777b21fb693b69385f60646401ff80fd59ec0c46801ff9679cb62c5cc4f6d276d2740d523000ffe627a068e3fe74b8b0a0180ee140010dfb255ffd92bf36ecbffbdf36ec2ffac9e8075fb28b5984bff86714b8ff21987ff90cbfdb957fc5f7e2fbe8befb4ec2ffac1c29fda7d01c522401ffe9f461db75162300005c2dc7e23d97fda661ffaaa8febce3fde31ff068fe9dab91ff12eba3358311003ff19ac45fece1c23d88bfcb359bfb1cf9695cfb215ffef7fb197fef7cdbb0bfea6eea2c530448c01fff88c40037da4fe34391ff9b660fff0d0e1a693007fff6dab217ff9636ac1861803ffb6acbed27da747b69d1e5b5677fb1cf96758b62fb255ffef7fb197fef7c84f0fe34b71489803fff23c3f82b5b643f653a2fd94e8bf1b0e2e65264b5ad13d1683b2eca2db49ff696ff8b6c98fff85b9bffb255ff73f7fdefbdefa45b263ffeb0d6337f868c1122c01ff8b877e3b0691400ffc4c699a8b0ce2330005c462000b84b8fe8390ffee117e1073bfe50e07fddefa3df23df4aacbfac5636bfea18118a007fe2b0191400ffc8615fcdf4a1cd35170bf7c4dc73ffd4d615da400fffc31c63ffd171ff6b1cbfd171fe9d972ff7ab67e2595d994325003fffe447ff223caecc092801ffc2fdfd73ffc88ffd73e5766049400ffd12b25b17fb0affdbefedf7c574b3dffacdc9e08fa2c38614aca2ed0c1123007ffe19c30c1123007ffe233101dc29c230801fffb658346400fffdb2c1a32007ffe14e4c3ac400fffc29c1ce8801fffedcabfc29c19a2007fffb72aff8befc5f7d232cf7feb1ac29fc30c6d7fc618daff8d6291200ffc87c52516233301dc466201b88c44037),(certified 245 0x227efc4fdf14fdf54d75d629fbeb37a00866bbabe0e596e0ff5e52d7f3296bf863dbabad32dc1febca5afe3296bf865dbaeac19ae57fd7f89cfc4efca6a723200ffdd94b646401ff917db9aac3b5c47feb57a0e0fdc1c7e521a9007fe2e76da2b2099896e411111df83a3dfca45fa3df23df417df5d22dfa45be002eccd5d60befae916fd22df1508cd000ffc059ccd757c1d57fd4593be97df2d1c1feb8ef1f477a027cd6d17b0ebf8befeda2fe2fbf17df35565fd4dfd45d3b01d1003fff53b063ffe9d8dfea438afff5d12ffeba25ff8befd2fdf8befa4d597f59d863b083ff5ed181eed200ffcec2f1e3ded459a708f27dfd1fbfa3f7cb13710ffebe74578743ac7db9fa18fa56e6f7eb9f1f734d8596661cdfeb070e31cfd103c79dfbfae96ff0cddbc82d3330e6ff59cfd1cfd1fb6d269007fe0efeba5bfc1f3b65c586070e2dffd65f61a2f3cc1e0e73f47eba5bfc1abb6945808044b710fb7dffd45fedf7c5465d65fff7effefdfc9fbf93f7eab8fe57ae8af0eea2df6ba2d4bf405fb17d2afd20b32585a96f28b63efe8fdfb9fbfd68bfb3e3fd9f1fe8f8ffcf7c5cd6e16493007fff9b58ffd3bee0ff12d0fbd4c8f15b9be4fadc63fea646e0e924ff655fffb28d3fffd95fedf7cedca3fd65d006def28b34e0bf7c6872ffdbf7edab2ff567397f3bc3fac2eb3affeb0bac3bff999570549803fffbaa3f92cce0f05d619fc5728c3d2007fe2b847ba400ffcce43f0bac35fe0ae1332400ffc105b5b2576747f51d1fc4e6b8afff2f8fe9b41e0c49003fff12fa8167efea47d4e19fba8137ffb4c3fea07e7fea33c15966eeac046201bf64abfcd5aca7fe49397f7bdf488735ffabefa8b0ce2971fe43aff2115ffb72affdb957fc5f7eafbf17df486b2febb30a7f474b8cf9587b31489007ff1d1e776d4588c000172cac15cc801fff96560d19003fffa48c0318c01fff84b9464400fffd49582b4c01fffe542bff2a15fe8f7d1ef924acf7feb24637891857e48c2bf2b0e66291200ffcaccf92d2b4a2c462000bac7)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k7 : CertifiedGoal eight := ⟨g7,(fork 0x4222017 ⟨(certified 194 0x12e3f2fd3b1fcc865fd1efa3df23df49d85ff59231bc35047f24606ffa7d2a15fe9f47adb4d1616e3f11ecbfed27f6c5b9bfd7fb4b4fffd34bffb4b4fffd34beee67cb5fa2dc5e50e72ecb5151fd639837efda5a7ffe9a5ffda5a7ffe9a5f3b8efc06b72f0559f31b3a56588c0c077b4a3fd951fd4747fb923fdd11fc97ccb7cb1cc2bf072b157f83958e7f58e60d7fff32431007feee14fff65be7d322abfd10fc6002010dfb215feec65ffbdf36ec2ffa9bae8b14c1123007ffe231000dd96ebf5b643ff9beb10c4ffedcabfe2fbf17df45f7d188613ff591181245803ff1aa048c5803ff22302322c01ff9aa29245803ff0c39bba69a2c466000b88c400174efe5bafd2fbe7cfdf5f63acfdd8eb3f3399f2398fc3de8db9f2bad67383fcef0ff7a47fb34c382a4c01fffdc91fd75c7f4bfd567f89870a92801ff9dc1a001fff6baa32401fff6ba3c671e3fe0376ccc95d8f1fec78ff7a47fab338490c01fffdc91fd71c7f4bd75bedec647fc671dfef610bfe0fe758fd6da6ac644886b85104437db957fd5f7c87efc5f7e2fbedcba5ff57d5d164befe43b0ffc5effefdfc9fbf93f7de7ef90f41cc3ffd571fc97a69d1c9e9be941c49fe283893fd86cf32cd18200ffc15f58b4af6e55fe8bef82fdf8befa92cf43fffdfbe2b8e5fdb838d3ffe638ff13c7f2ba0e43f5c9ad41c41fea0e20ff5c9acb9347848652c9b55d5d162330005c2dc7fa86c3ff03acd7fe66b197f2fb20da22801ffe9a7a5faa5fa7641b431400ffc26eb1765f642bfdef7fdef918c33dffac30e075aae8b2d41123007ffe233101dc29c230801fffd5a820e1c600fffd5618a5acc01fffcdf0a7073a2007fffb72aff9bfb72aff8befc5f7d2b0cf7feb58c29fcb51b5ff5a8daffac6291200ffc83d04d16233301dc466201b88c44037),(fork 0x4220007 ⟨(certified 171 0x4efe5bafd2fbeba197f4d839fac563183323007fe761acffb0d33a200fffb1d65ffd8eb4ffa0e3030a007ff41c6061400ffc51c53fd0718185003ff21870cd4801ffb51b669ad31c7f5ec7412bb5003ff130e64ffcbeb2fa02b0e5c8ef063401205ecf8fe7787f5917189ffe7be578c1ff4abc5fe94ebd831fff2578fc96170c2d19803ff76ba2fc30e41c32a7f861e870cd7e2aad7695d8f1fec78ff43c7fc0e3f9b91873bff4abc5fe9df717f8973a19efdbaa0ad631803ff0b8612359003ff4eac164a007fe4eac14600fff7541b398c01fff1b9f7eda2fd54b33356124120dc282020bedcabff6e55fe43f7d17df49a19d5fff5861c0efddd164befa971fe43afc3ab660b12003fff58ee62aff4727b215f9ff56cc070c9803ffec7597ff63ad3fead9843a92c01ffd5b3087525803ff2ad9843a92c01ff90c3866a400ffdaadb34d698e3faf63a095da801ff898728aa007ff906b641ac47278561cb971e0c060240bde8f9f9de1fc59ce61ffcac0f304699001fff9dccb873ffc95e3f25feda75fffc4e18e0c97a400ffcbb32d98801ff97665ab1003ff0c72a64801ff8638431003ff17665331003ff162b5b2576a47f3148fe2e31870d09803fffa55e3f4efb8bfee98ff71c7f4bd8747a6d82ba2007fe261cc9ff36c19d1003ff9b608e8801ff8bb314cc600ffc406cdcd5848010572388082fb72affdb957fc5f7eafbf17df4b24630ad319803ffffdfbeb2b30efff38a667ff3453fc5741c87e24633b7f8918cedfeb836aff6e690ff12f99b26d57774588c000170b71f8b71fed2abfd5547f5e71fc5cee61648c01fffd28f1fa76ae47fc4b994cbeb1af68d75dda3591a3a3ff461c7fc27d90affec857ffbdff7be68a6757ffd698703ad7745a960891803fff1188006e2f63f9a643ffc635f8b4ceffedcabff6e55ff17df45f7d368cf7febb30a7f52a048c5803ffa58daffd2a29245803ff0c3955a99a2c466000b88c40017),(certified 188 0x89fbf13f7d33707fac3a0741b8d7f0bf34d75a66e0ff58740ea3a1370dc73200ffc56cd3757c1d8bf7d7ef4f7a003fda6bad8bf7d5b75758004481762fdf5fbd3de8492e0c383400ffc05aed3756c5fbeb17a00876ebab0008902fc1d1efa3df47be47bebe8d2ffae618c9863146b7c39cd35d6fa34bfeb98632618d508cd000ffca35be32669babe0eabfba2c0bf7fb7ef96ae0ff5d2fd63dda4582dc40ffab8d7f19334dc5966b83fd753f58f7fa963e956087da6e2cb35c1feb07a01ddbae2c002240bfbdff7bfef7fdef901787f2471cfcaf21d6c7a9d324dabfe1adf15f34dc5a9bee8bda4ffdbf7c5b8ff693fa898feb7733e2ae161007fe06df4539a6a363faeec2f1dc77efd74ec4803ff00e718e1b0c042201bda31fd2f0febbdc7ea787fd45d3fdb23fb73c7fcb23f92e9ae1d7fc1771e3fe011ed7695e271fd6547f53efe951fe9778bfdcddf1bff5e11fd2fa96fbe81c8ff8bb8effe8142ff80e1dcc020082bde51fd5547f25fbea787f53c3fb86c7f6071fd2fa96f9776378b4e0562007fffce827fcd8723ff40a17fc1716666ac862241b8d800417ec957ff64abffdefbdefa49c1feaefba2cd393be9df4efe3aaff6e55ffb2ebfdb957fa2fbe92667bff59d853f987e876291200ffccccf8d3adba2c460000b847)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k8 : CertifiedGoal eight := ⟨g8,(fork 0x4020007 ⟨(fork 0x4220007 ⟨(certified 175 0x227ef8971f91f7d312e6ff5ed9acfdb70b3f112e262400ffdb6690ff1b93c4b8eff6e167e63c4348f1fd736c06b1003ff19232df89a0b21803ff2db00d63007fe63aacfc068ef99ab5832e007ffccf0fe595c1a69803fff87bf82c7f43c9fed8b1fecd8ff46c7f4b065c19a2007ff6f4b0e39bfe6e64eac9400ffcdcc1d592801ff961c534400ffc1970768801ff8f7a571c7f8ae599b2b2098086e012100dd648cbfe3aafd1efa77d1efa448c27feb26875fe07775f45c2fdf1371cffe26e39ffe9b8cffc583971b6317defd1b93cf7e80182b3305aaf8feb8229fe7df3e9efd07bf62fa7832766e0b1000896f65c7fb2e3fd971ff288fe12e288ed8c5ed8c5f14471b18bc36317879adcd16abe3fafcfa8be9e025eddd16200112dc43edf7ff695ffb7df1176f5b18bf4d6f8dc9fb06b34d380d759982d66e4f0018a17d1685fbfd6b7fd5b8bfd6547f6291ff0b8ff4abc7e9db391ff12cce0fa1c49fc5c8c2aff8519262cb841ffffd857fedf7f6fbe491735ffaed580f81edab16fc8c384db56d1601f693ff6fdfedfbfb4aaff4c5b9bfd7fb4864401ffbf690c8803ff7e9acfdfb4b3f16e3bffd3487f82dc77ffb4b3f3eb397958b9a7045ffd5357acd1bcb4e157fcd6b1bd35ac6f02873a4d5acf707fa1e1fd60db941fffb30db9563a4c01fff9dadb94919003fffc2a3fcc0f17fa5836e0cd1003ff0beff536919007fe06dc1da2007fe2db8a69007fe11b7074d200ffc2db8a69007fe9fdb9b2b90e124100dfb255fedbf7fb257ef7be92707fababe8b1188006e23994ffc47329ffd19a0a731803fff9bea3231569803fffdb957fc5f7e2fbe8befa46467bff58d614fe19a36bfe3346d7fc8c38d6291200ffc8ccf95382da2c466000b88c40017),(certified 231 0x227efc4fdf23ef8afb97fdb383fe6e8ff0f7d0f1bfe2cf0dffb41c7f5a91fd2e8c3a8c3a8c3801b562eeb4992cfff5e52b5000ffc15f6aeeb2008896f4f70bff574dff9ba3fc3df43c6ff8b3c37fed071fe908fe4ba30ea30ea30e0037ac5f5693259ffebca56a001ff82bed5f56401112df83a3df23df23df466dcb7ffb2e61cfff13ca30007fff42f07f95e37fc4de1bff6238fe15fbe964f68c393da30e4f68c3802ad62eebb6b73d3fff251611ffe1d6e31ffe85e0ff2bc6ff89bc37fec471fe2d8fe4b27b461c9ed18727b461c00ad58beaf83aafbe8b02fdfedfbeb3f7c560f2dffd9ea87fd1f1ff9efa5e37fc5de1bff6a38fe25abda635a8c3a8c380f4132b17c5966b83fd7f4abec56a001ff83ced5f16401112dfdefbdeffbdf3d86bf2f21574c6b67b461d9ed187324dabf83b562f8b5377d17b49ffb7ef8b71fed2afd34c7f5feaacfe8c3feaacfe8c3c9f44f43f9517e43e72eeb5131fd7461c738e8c396dc2f804caa61c36e086400fffd0f0fe57867ffb9ad616769803fffb0e3fe191ff038fe9735ac1589003ff25e6325e60f9a7075ff9ad62e70fd0d38258801ff81bff4c082223b8d800417ec957fb1f7fdefbdefa49c1feaeefa2cd393be97df4ef8b19d1871ff47278a384c400ffe8c38a384c400ffe8c39d6d25c003ff1bd9cb9ad33c7f5a63e7fbb1d22ffd187ec748bff461c11c9e28e117fcaace95d6451100dd3747f5feb9fa30e35c2fd1871b0efc4e33d5350f1fd65d31edff6d3063fc1d300c63007fea30fb8eba30e6c385aef99ab158bc10c801fffa1e1fd639cdfe4bf7f458ffa5c7f7058ff85c7fb423fa58e72b7f80fd770b21007fe330e47ff5d1eee264200ffc739491007fe00fde9fad3f4442ccd95808004372288806e2500105f6e55ffb2ebfdb9487ffa2fbeb64870ac32007ffffbf7cac90e0313007fff11c7f88e3fcc71fcac6d90fd726a0ff6c3dcba83fe8c3dcba83fe8c3dc9a83fdb0eb3678d9ca5936b6c381daefa2c460000b847)⟩),(fork 0x4200007 ⟨(fork 0x4600007 ⟨(certified 236 0x38fbe3765fc6ecbff1f7f659cbfa1e1feae4cff368ffa1c7fd5e3fa12ea7e800b5adb0bdb383fd0f0ff57267f81cdffc5a3f89753f45187518751870876e6c2c002848b8b670e013f5ec162d9c38015f76c160014455d4847f5b3877f323cfe647ff32dfcc8f193db305800491171000816e191e7377ffa1e1fec98fea7df2de1fd09431d931fdb178fec98ff91c7fcde3f8957188048897aa63fdea98bff54c7fc0e3f84ba30e00a5beb8b100810ae2baf68b5631fd667173b8619c5c1af9b68b000a22ae2fd93bd93821f7cd160012445c400225b8878befa2fbe3b14e5fc8f0ff333197faca3fd871fed38fe84bb3678efa77d0185adb0b9998cdfe4787f9998cbfd0737fe928fe25d9b3c77d3bed187518751870bb6e6c2c002848ba82fe8b71f7c6ecbf8589718abfd1c9e06b2cd9e8c7eb12e3157fa393e8c39461e8c3a8c3873db5cd60012235c59718fc0671df86314c59718fca30ea30e19c77e27ec3010a11ae250100dd4747f5feb9f01f89c2adddf56a3a3faff5cfd18751870fc4e235531189112e2c397045ff7482cfcccb855fe0316ed9ab5ae706ffe9787f5939cdffabc7f1720f0c7ffef11fdbc63fe5f1fc964e72b7ff9f42739491007fe45b1c38dadb2b0100086ecf463f5a76604389803ff7482cfd3b30a1c4c01ff976608389803ff0e71dfd187a30ea30e9d982461803ff4f36ccd5808508d71280806e2500105f6e15ff6f7f6e15fe8befa82c743fffdfbf258e69ffe98e3f8aee56fae0d41feb83507fad8d1b4803ff3be91999b26d557f45807),(certified 136 0x33be5ec7e164c7f0966bf46bf4209069b4f3f582fd023ebbe2c040225bac98fec523f9e471ecf4cecf4c8ff2f1c8ff2f1c8fecf4c8fcc8e3855d83cae3fb7ac7f12cd7eb61d461cd7eb61c499269b4f3f5b61deecb02fd063fcc040225b808488978befa2fbf17df22698fe12c69afd5c9b57f0ce41a698feac63f9d871e6b8f35a65f638e5f638e5f35a65e5871c262c1d871fda4a3f89634d7e8db14d200ffd461ee0dabfb61c7c9260212225d737d03ad7f45f1f7d2fbe3765ff8fbe9a23fad9ccf803399f0be01a688feb6733f461d461c0ce67c4b9a61412225d4447f55ddf5656079effd0f0ffb4cb84ffa60f01ff4c5e0ffc2e3f92cb83d3dd970c997176cb81e0b96bbcac280223ba688febabed187518704ecc4cff146a9850488971b00082fb70aff6dc2bfd17df48b83fd5d7f459a7)⟩),(certified 171 0x77efaec7eace3f809491b37efabaeeeb1000896eab23faf38ff5879fd0275879fde191d86470268e68110105f098feda91fd6a47f4ba30e013bc6cdfbeb71fa00a7631000896e2012225eb08fe02535df56cdfbeaebbeac400225b8bce3fd63e7f781c7aba3aa78f8647ab8f37bd01aa31d63e7f781c715e31b353cf0c8ec32380c76bda2c002446be131fdb523f897461c014ce6cdfbeb71fa0057dd7d5880044b71009112fc1dcfbe73ef9cfbefdf7c04a48d2547f5211fe80f3fa04e80f3fb6e4e319e1c77ead28f5547aaa38364234088082f51c7f457ef857efa5da306d200ffc06378c402444bbcfdf0129aefab14847f9c7cfeea38ff3f4d7ea493d319a401ffd551d5547023ed7b45d471fd15fbe25da306d200ffc032ce62012225f83aaefe8b)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k6 : CertifiedGoal eight := ⟨g6,block_compact (ts:=decode 1 0x4022017) (out:=[g7,g8]) (by decide +kernel) ⟨k7.valid,k8.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k4 : CertifiedGoal eight := ⟨g4,block_compact (ts:=decode 1 0x4022237) (out:=[g5,g6]) (by decide +kernel) ⟨k5.valid,k6.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k12 : CertifiedGoal eight := ⟨g12,(fork 0x4622017 ⟨(certified 265 0x277f2dd7e4bef960e306ffebcbee0fd5d2791cc7ec1fae6cf659b309007feba4f2976f575edcabfc87efd5f7e2fbf17df6e5d2ffabeab8b25f7c5efe43b0ffc6787f4c8d7452fff923c7f64c7fb3a3fa5a393dbb83f48d74092801ff95c2f9bb83f5b6e7c9eb4f4d633c3f9631cb7fe48f1fd931fed48fe968e4f28e3dc35ee1a5f28e2f18e3bfcbebb19edb73e54d99a6b1080886fb72aff8bef817efc5f7d0fdfbffbf7c5741c87ec1fb43197a18cbe0fd60fd4df480ccb536abaae2c466000baefdf11b85a3007fff5847f43c3fd9d47263ffe8787f351e3fc5a3f92d77e86e1bf2efd51b867f16fa18e4930586236e51a3007ffeb1b86fc6e1bf034fdbdccf8ad949a2f108ff9b47f4e8e3f4bc3f9de1ff378fe4b0bc385e1c7bf40ccb8c4bb24d16200011dda7efb4fdf69fbe116af403f42bd0030aa4c173747f2d5e86e1bf2bd0035924c16200011dd7a47fa183cbf9de1ff27efdeb1fc56370df8dc37ea9fa28dc57e16b2934588758dc37e000fd00b8b43efd4719ffd1b8e7ffa8e0ffbc23fd571fef08fe6787f43c3f8961e7468207310fa19ac60a7fc30da5acb332e2ff69fbf0647f1ec847facdc9e00314a2e2c03a17eff59a3ffad6ffa838feba23f9db391ff12c7674bc0fd4d632beb674a9fe3b3a5e07e8af44b723fd857fedf7db7df3b708ff535571619f693ff6fdfda35fd151fc56739d7ffa2a3faabcb30803fffc2a3f92578fd7947f4bdbeb69cfed39f7eadf7d2df7eadf0e509ebae8a8ff779ce3ffd151fd6b4e1cfff7147f5eb1fd2e4fada73fb4e7c2b8b49400ffdd485fc10142ebac048420b85b9bfcae2ffec957f81f7def7d24e0ff5755716233101dccbefb27ef8675c75ffe6eb97f12c9e9e3fd1c9e2383c009150a9ac8e0ffdb957fedcabfc998ca7ff17df8befa2ee4dabfdc9b57f5cb9fb973e06184b536aaaae2c466603b88cc4037),(certified 141 0x37df1bef8df7c5b8fd5e8c7eb343d2e23a30624600fff58de3fed125f087a77cee8c5a6a007fe77462d35003ff1a3d9bc77462d35003ff10f44bf973db359699a3fae631fbd9e0ffd18751875193cf64e1cf7b5658d804037ec957ff64affb255ffef7cdbb0bfea7e2e2d6612ffe19c17bea5c7f90cbfdb957fc5f7e2fbe8befb4ec2ffac6d0248b007fe4c8daff8da04645803ffd3e838a44803ffd3e991b6a62c460000b85b8ff6997e2dc7eaf463f59a1e9711d183123007ff47462a7ff68987e23f68c3d187e24e68f66fa30e21e897f16e2f4836cd658b1cc10ff28c3f127a30fc49e8c3fd32c3e6f6acb0090806fd90afff7bee3f7fdef9b7617fd4dd5c58a60891803fff1188006fb49fc68723ff6b65fed6cf7ff6747fa3a3fd151fd0f0fe0c7dc4ffe631fda9e3f897cc6b223d81a8c01fffeb2f58d7b49c3b1cf8b711f94f66bb2ece8fe48fb80c9003fffa2a3f9aee5feef8febd63fa5f392c35c71ff6ae9bc6b83589007ffc49f8939d8e7c5b88fcc29462701205fb255ffef7dc7effbdf21596e2e613007ffea3f7c9a5b953ffe924cfc2b5b643f64b9f35742affb61c5bcccc96b5a0b413971716da4fe0bf7f696ffdad97fec957ffbdf3defa45b263ffeb1d8cdfe0760d22801ff84fd3571619c466000b88c40017)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k13 : CertifiedGoal eight := ⟨g13,(fork 0x4220007 ⟨(fork 0x4620007 ⟨(certified 141 0x16e3fda4fe2b994ffeca8ff6a47f6291fd2f1bfe2ef0dffa327397fbd63f92c6fa376335f84e323e6e8b7178c93ceef8fe66b1fc1afb8adfffa59e3f7088ff8b47f258df40665c19fe6e8b7178a370eef8ff71c7f66b1fc9c8cb92bffc61e077ffd3b39cdff8b47f258725850f32600ffdb46a3f0e4b0687993007ff02c723424ff6d1add06b135c48ff96dc17e91f232081896e1120215fb215fe476653ff7bdf34533abffeb4c381d6bae2d4b0448c01fff88c40037da4fe23d91ffda647f910f305a600fffcb116e0b2d6c01ff845b82cb5b007fe0ae12b595b007fe0016e0a89800ffdb988fd0385dd961c5b8a19003fff55d6e07433007fff551a1fe4bf7d9db95bfff558fee0b1fc779f3fff168fe97b4ca9fdb4ca9fc68f61a31400ffc0347b23edcc47e54c2facb028010ae6787f596dc54fffa1e1fc97efb75dceffd2cf17fa4753cc5bff8ef073ffe4ba1e608ff0d6e05400ffc35b815003ff00fd2e582318801ff80fd346176c5998cb01a2003fff2dc7eb69953fb69953f9bb31960464600ffcdd6e93942be2cca0625b88c0043708f604fffec957f9a3994ffdef7c8b9a643f5bb2afeb7655fd94cd1fd94cb1f613325acba098706e565c5b693f8df7f696ff934cefff64abfc92712ffe7bdf4aa64c7ffd6b319bfc2cc1a45003ff09fa9ae2c3388cc0017),(certified 255 0x24fbfa3f7d17ef8b81e9ebdfabdfa56c65d03c759adfdb66fe4442db0b0cd079e7ffdac9b893fff3492a73ffd43c1ffcd9e7f4c3c5feeb0d2d5ff12c37e80942fb8b0713710ffeb0dfa8bf4087d9de72c89b80c1a003fff591b721f893e854dcaa25803ff04dc36533001ff85e67c59e9bb8b2001896e21c3335d3bfebf34e3befead7f3be837e99ae9a5ff3befe9a2fc9bf3d717b7dffd55fcefdf117cecf40fd40fd36cd663eacd6faafd1da16d85adbd1f96ce1c036c9abf80da13dc58e717fde75951fe858ff5331c0d1803fffbd5b3f55b1fcad9c3818e38ff6d9357f18e33f065d2d716200301dc43a96cb8b63efe8fdf93ef912f305a600fffcb156e0b2d6c01ff855b82cb5b007fe0ce12b595b007fe0056e091936003ff1e50bbb2eae9b83438cc01fffaac6dc0c86600fffd6ba6e16633007ffea7df778e17fe9778bfdcacb3fc963fe6f1fd2d17e917e96385fcf429fecf429fe0a9b8ab8e46c01ff8b185f5965600215d358e094cc01fffacd3702c9803fff58e9b8598cc01fff92fdf6c636e1a44c01fff8c3cf9ffe9196f316fff8b47f25a2fd22fd2c70be5b7058401ff8a6e2ac9400ffc9a85df16140010deef8fe2b03c4ffd5f1fc97ef9630781ff1879f3ffdc5a53f6051fd2d0fbd4c8f11ec6267fc238c5b4803ff04fa22e79e1f1feca8ff67c7f53efed71ff76b1ffb97c7f66f1fd2d0fbd4c8f096f4b3472e801ff896f4b3472e801ffc5f14ff04fa33ee1e1f1ff0f58e8ffd9f1fd4fbe5ac1e07fc65e2cd1007ffee6f39faef8fe9730e613249803ff751a3bfe61cc19924c01ff91c71876885feea35f927f36784e7123fe46b918880c4b72b0010affb2afffd9569ff99f7f6fbe76e51feb2e800fbd971669c17ef8d0e5fd6999bfc35ce12d9003fff5939c218803ff2ab8531003ffc1fa2d744faab8335d5003ff557066baa007ff83f4aae0cd75400ffc65ae9df57373d35e1d1fd6747fd5ac7ff1c6b8311003fffddac7fee5d1fd9bc7f4bea758c1fb49d8c1ac1803ffc1fa26b8e7f29ae0f286a18d0080572f741123007ffe221312dd3bb197f5dd837e5ee8daffe0fd0eae877fda35ed1af07ef51abdb46b5d591661c8b007fe7fed6aeb0a0180efd92aff24398444c01fff81f7def7d221cd7feafbae2c3392fbe2f7d6cca7fe98e919d1fff591d98192400ffd1c9e3a46521003ffc1fa0d744f91d2309d745803ff23a4613ae8b007ff83f44748c275d1600ffd3b4bb03b9e9ad31ac65fd6d837e1d23290801ffe0fd2cba1dff20d7906bc1fbb06b641ae63689f38b6b57588c0c077db957f923994ffd57df8befa1fbf7ff7ef8afdf2ba0e43f60fd2a465a324b007fe548cb4649600fff07eae15a8007ff83f4b319ed996a6d5775c588c00017)⟩),(certified 278 0x44fdf51f1fd47c7f572e7f441924ef9bfd0c6610010df348fedcb1fd7ac7f4b65fa00a42faeb4d71fd7ca89fc00ee93bced9b845fff59df408fa0dc18001ffc0fd1634dd759000c4b7a41e17fd47c7f124cf9fbffdeb0599ac166006369da2eb9e5dfb43c3810f0e0a6ddb45a044c4b7cd23fb72c7fbd63f92d97e80290beead35c7f5f2a27f003babeeaef3b66e117ffd677d023e837060007ff03f458d37756400312df83a65b83fd7944af1187194b5fc40f775d693a3fabbeaeb100980ee58b723febc835867ee9a7ca843da3200ffc3a4657c16e0f19fa547bb9ab0d9c2ffaf20d619fba69c0ce37c67e8b1efa6ac242643bf0747bf94abf11efb3747f4dd1fd5499fd1075499fdc4fd227ea5e37c03a986610010df138fed8b1fd6a47f4b6dfa00a42faeb50f40ffde76f6307fac1e813d146cfd34e1f69baeb2001896e9ec60ff5e51ac051b3c15e96aeb100980ef4f70bfe9ba3f89257cfdffef372cccdcb30031b4ed17548cefdb3b707b10546fd9db86fd882a5e77870202ccb45a044c4b7c4e3fb62c7fb523f92db7e80290beeac44b80ffef3b7b183fd74ac657cd8c74ac653f12fa6919728d9fa69c90d37356400312dd3d8c1feb2563024a007fe89fa4ac676ffca358146cf11da5a6ac402603bf0755fd71605fbe4c5b9bfd623f567e88fd16e2f198c50f6698b8c1bffaf60d60b3f76faae0c000ffc66319f4ddc58880c4b70c4766142003fff5f41aff956ec5afe9d232be35cb35200ffc476652e6dac01ff8c6f77316594f4dfebe83588fd08fd047ef6125bfc307be98b1089906fef7fb157ef7be415fbf31c7f33ae3f5191fcac624677c47e8633133fe6512c748cb88fdc3678cc65369b98b537d717b49ffb7efed27fb4ccdfeaeba3f58b7a10c400ffd83f443cc73f887984325003ffd726afffaad192401ffeb9357fd24ed726afe2dcc258600ffd5eb4655d1ff35b1ffe951ff55b1ffb8747f62d1fd2e4fa0ed742aff9b330889803ff31e8c6b96646401ff84d70798950c680402ba638febdd0bdfd4b5d841ffaa6bd24fd468f17ba08c2007fe546dbaeb0201896fd92aff2b332fe7bdf49383fd5df5c59a7277d96ebfc755fedcabff6e55ff57df45f7d24ccf7feb24d0248b007fe2b236bfe49a04645803ff61fa76291200ffccccf9adada62c460000b847)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k11 : CertifiedGoal eight := ⟨g11,block_compact (ts:=decode 1 0x4222017) (out:=[g12,g13]) (by decide +kernel) ⟨k12.valid,k13.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k16 : CertifiedGoal eight := ⟨g16,(fork 0x4620007 ⟨(fork 0x4660007 ⟨(certified 66 0x4e63f67bfb2c87ff566b9affccf0feb2b95ff87be5cae57fe9478bfd3335c2b34801fffad48fe968e4fc5679b58c7f1b58ab23007ff8acf2b823fe68ae0aff9a62d9ad2b1331c5fe9d1c7f64c7fb523fa5a393e68217ecd0d2d7d3584400897db957fedcabfc8befada385ff23c3f99c7197ff99d4e363a400fffc2b99643f0a71c7f961c538e3fcb0e14e0e89007fe5872a73364d811e1fc8f0fe2b99643f005872c3875996a6c220042bacb0e076abb8b),(certified 240 0x42fdf1371cfff4dc67fe26e39fff6078fd0f0ff582e7ec5a3f8967bf4dc9e6e4f3cd3d2eb29b4803ffbdfa6c62f1376ed82f2f8ff97c7fbae3fef11fcf88a7b3b70ebffcd226a2f59732f8fcd22622f19f331fd0966e4f912381e8be4824ff5cf9b7d0df69da2f2f8ff97c7fbae3fb588fe259b93cdc9ef3e8bbe842b76d16400112df0f8ff87c7fb2e3f8259b93cdc9ef34e0d8c5e132df345de710fb7dfdbef845d74dc9fcbf44c6b2e01fd0ee67c35d2760bd98e3f3bc3fcec71f9de1fef58fe25d74dc9fa69df748fd835bee90cd200ffc1b633789eb36c16400112de91c72ff45c7fa2e3fe2b1fcf28a79bb70ebff9ba26b9d65c55e72f9ba2623f19e6d1fd0966e4f670e07a2fed85807f4a0f4de1cad3b45d198e5ff27efd171fcef0ff7ac7f12cdc9e33870c1e9bfb611ff74a9fcfba47885b2cd1779c43acdc9e000d50bb8b42fdf93efab717fb168fed5a3fe971fc65e1bff6dbdcbf8963b899ff04fa27d0ea798d5a3fe971fe9778fdca23f896bb5608c25803ff013e89f458b861120215d8547f6ad1ff4b8fe32f0dffa4bb391ff12cec6b2e1d8d65c2f0eba1c1191003ff0f904f0f8ff8547f6ad1ff4b8ff4bbc7e92ece47ff288fe4baba117f957422ff2e870191003ff073a66212111dc004021b8b2e107ffff615fedbef9245cd7fea6aee2c03ed27fedfbe16e2ff5531fd655c2c200ffc018c335471fd639c11fe1dc196a007fe1570b0803ff051fa46edbaeb012088ee2d6b127f16fd00b7e881e0c208201b9635ca192007ffebb9c0bf8b385f1b358e7f5ce2cff1bb6b719f92510d4147f5cd382c200ffdf40e47fe69c647fc8db96919007fe5cc60cc2007fe05bf4eadf33563240215c70c020bf64abffb255fe07df7bdf49383fd5d5dc588c40037)⟩),(certified 116 0x4efe5bafcb259effd6561cbf99e1ff62c38293007fff0f7d0f1bfe2cf0dffb45c7f59d1fd2c17e8ae17c5871cff371d9e2c39ebfe69016bb4aea78fe6787fa9e3fcc8c381ff4e8e3f12c17ea6a7583f583f463955ff9a335afa6b1910112fb72affdb957fd5f7d17df49259d5fff5961c0efd77164bef8bdf52e2ff4d31fd783f4a3858401ffe0fd2393c17a19a638feb98ac48ff7ec2efcd8a30803ff28e161007ff83f48e4f2bd2f76dd75914044775111fd6318d65d1c9ff885fc18e06b2d003ff1ee15fd53f4ae95fd0d41c7f5c7a1bf10bf855caf9f8acff2393ca32e39fc8ea06212102dd39839d3ffd61d460b185803ff4db056b1003ff18c6b2ffb0da46401fff43add0eb3a1d6af4fcddb356a0e3faf6d82d62007fe9b60ad62007ffb6c15ac400fff61d18bfc2b2e037fc0d9719e9b666acc62265b844808572388082fb72affdb957faafbf17df4568e0b59003fff23c3f99c7197ff99d4e363a400fffc2b52e71fc29c71fe14e38ff11cb4001ff803fa48666c9b023c3f91e1fc5741c87ec1fa60fd60fd007f45cccb5363220215d575dc588c00017)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k17 : CertifiedGoal eight := ⟨g17,(fork 0x4200007 ⟨(fork 0x4600007 ⟨(certified 60 0x13becb75f8b19ec55fe8e4f9aa8e177ffada4b8007ff51c67e4e4b34ccf639ffd633d8abfd1c9f461cec659ff632cfc38e4e92e401fff5b497000fffb1967ea8e39fd0cdb5cd6002110dd54c7f5eb9357f69272393c10219aa98feb01fa02f0ebbe81a6fbaeb119088ee2d3135ff59871dff632cff5c9abff632cff493903c729fc189404037128810ae93a3fae8c3f3a2e8c3ed3058c400ffcd87071aa62500105f6e55ffb72affabefa2fbea503cfc5636cc3ffce299f85636c87e6bee0fd6c3cba27f16b3374dadb0e076bbb8b),(certified 298 0x7f6d962f632e94b9700fe8a190d03c7f161c737facdee522e0c8f07d534b8268c6c01ffc1f438e087fe6fa596af98b0cd0eb3bfeb37b948b6bef6fd2b9ac8cffedc2cae6b233fe68759dbff6d16647af98bf3eff9f7de7df20860f0c7ff9992eb30fff7347f159bdca45f6fd83efec2e0fa4ed66bf9be903abe62d61d83ea971c1f5af440fc6b9dd3f7fa7efd571f8674f65ff788fe84b37bb4cbda659bddb85976288e23d97db85915f8fcfbfe7dff3eff9f7c8474f65ff368fe84bfc85ed32f6997f90b21972e5dfd85911ec1225803ff21972e627e35b5f4bbb70b003fa1dd9b98b40f1fc3dda5fc335e9bfd716a2623f4b4f4623f62d443cac3d233fe6bd107f8a4f77317e7dff3efbcfbe4b768b7ff588fd37b83f568760fd122ddcc5967b0ee9fbf02c7f1572fefee42cbb1622643d97227eee423c6a927e7dff3efbcfbe5fdc85974865cb921ec1225803ff3ee953fee423c9b926bce97772161b99f0e6c1a078ff0647f4cb6e6ff5a6b1c191d13f4b6e2f7fe6fa2ffb34d6b831fff5c9889c191e0c4443fe4c44bc2f04fe5ab8cb5cccffc98887983a66e2c444625b96765cdfeb2ec5a88dfc9449c5b37cbadc62e5c04ffed22c97fe6591ed6007ffd73dac60d65c0fcd3584a9003ff79fa44fd23dac588ca007fef3f4d0f337161012225fcfbfe7df79f7caca8fe2183c31fff339c2ffdcd1fc563aab13fb7d21972df8eaac2469803ffdbebee953ffea243fe6fa68e99b8b5c1f45ec1f46bd0d319ae740f1ffa7ef8e71f86d91ff788fe84bb7a5d8a0732913f760d628493f3eff9f7de7df341c65fd65db7a194e7c2ce2681e3f87b98fc3172e5fd7b49c67eccb71e9a72eb718b97067fed2721bf9863b2e13ff594fd44fd172e2f58dc4bfa27ec511e27e90bee6e2cf3f9f7fcfbef3ef92dccbfaae320f79c400023bed27fedfbfb49ff69d1feaa63facee557fc007385f0ee01aa98feb3b955fffd659fbf5967e01ce17c6b9a6142111dc3193d247ffac6de8c1787193d0312801ffcd3821fe327a0625003ffd24e0c9e8189400ffc2f0e834531ab58fff6a8ffbb58ffdcaa3fb378fe9727d15a717a53d007fac7a329ae0f1caa185040017090810aeaaa3fad4bacbbcfa01fa2b6e43f1e7d18eb1e271fd6547f53efe951fe9778bfdcde32ff5e31fd2e4fa3fa911fe06b8a69007fe2f5aefab0a08002ea263fae4fb461d461ffa911fe13dd133fc6daa6142111dc6c0020bf64abffb255fe7bdf49383fd5dddc59a7)⟩),(certified 253 0x89fbe6cdc1feb371afe58709749b65cc99ffebeb55ad5c7fd6aaf02e66c2401fff2b9f2074cd75880844776cdc1feb371afe58709757dd5b65cc99ffebeb55ad5c7fd6aaf02e66c2401fff2b9f2074cdd588084477e0f6a47f16059fdd9d1c05209d8167f76747cb63b2d8e1ac73408098ef9b47f425dcfda30e011de32cd71faee7ef9a71d889fc1d76320ed96e0ff5e52f7ff425853ebebaef08ff76c7f66b1fec0b3fbde7a43f4e59cb80e609e951fdc5a3fb168fe979e8734fd1ee37d5e8c0f71be30db9aeb2ed7057ffaff2974ff821f775d641c404223b9e70b08cfef268f67c7b223e5b1ecf44db7d0698c76559fde4d1c37ec7ab22796c765b1c182d7b4580084437cda3fa12ee7ed18700499ccb35c7ebb9fbe69c3b113f83bf75f5641d316e47fd7f908dd5ddbe8463589f05b8e3ffe1163efaf9abbca3f99ac7fb08cfeebbd3f539672f744734fd6eacb84da400ffc024e11e951fdc5a3f896665c6ab2e0f332e0f69fa3dc6f8acb9707b8df26adccd5976b82bffd7f94ba7fc10fbbbab20e202111dcf3f0747be8f7c47be8afdf14859fda3d26c8e04304e90b3fb47adcdc63bc3c4fdbcd93b2e3d971c77846810131ded38fe84b47a3bd2e804d78c3b33498fffaeccd1b7f961c2dd2767c7fb2e3fb148ff5859fdb6b0f41225803ff4f51cb816209e491fdbd63faf58fe97e49df89df8b7ff4961f8b7c5cb735d7fd4aff20e192b986913007ffeb55cc112801ff895cc0c4a007feab98189400ffc095cca44a007ffaae7ce7d335d62030005c404223b9e70a26cfeec68fb2dc794cbd925c9d19a801ffd971d65c7099b5ed1769c7f425a3d1de974013e730c88d6084a003fff5d34b16fe8bea91acb8446b14bfe5871e341da31fcc523fd6467f62f50fa9ea397b223bf139b189703230cc007fe013f08f248fedeb1fc4bfc85bee11ff908ffc4efc5be4d2e5c7e2df236dccd5ff52bfc83864ae61a44c01fffad573044a007fe25730312801ffaae60625003ff025732912801ffeab9f39f4cdd5880c0017101088ee79f83aafbb8b)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k15 : CertifiedGoal eight := ⟨g15,block_compact (ts:=decode 1 0x4220007) (out:=[g16,g17]) (by decide +kernel) ⟨k16.valid,k17.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k18 : CertifiedGoal eight := ⟨g18,(fork 0x4200007 ⟨(fork 0x4600007 ⟨(certified 195 0xe3ef8dd97fb1fbe29c7ed99c354600fffcef0ff47267fcf7c9787f42535b6163367051803fff3bc3fd1c99faf58fe25d187518751870636e6c2cc02263bae9ce7efffbbdb23ffaa63f92fdf29e1fd09431d531fdb078fea98fec5a3f8957198044477a263fd131fe898febd63f897461ca30ea30e0cadf5c5b2710f17df8bef8df7c5b54e1aa3007fff93f7e7538ff0fbe3bc3fa129adb0b0f6ecbfe4fdf9d4e3fab63fd671fc4bb63596c6b35f406d666c2cc02263b96469cefffcfdff9fbf87dfb8a3fde11fdace3f89697d12fa010da7b8b58ca72fedeec7ff3f7ead14feb38fe25b5f497d69272f60f2f6519a401ff81d2cb5c5b2710ea0bee2dc7dfcefa5f7c58d71abfe8e4f7632cfea385dff06a966a223fad1c9e0290cd333d8e7ff5db407cec659fd985e11c9fd8cb3fa7a3dedbaeb318888ee0500215d3747f5f48258401ff8063bbbead5e8c7ebb680f9461e8c3f48258401ff9461ccfa406dafab318888ee2500105f6e15ffb7090fff34eca7fe8befacf43f8aca72bff38a27f3447f15fbe5772b7d6c8cd000ffc08799ba6d5d9807),(certified 233 0xfc1f7baa1c6561e6fa21c2338fdf71fbf0bf7eea8fe66b1fe72f3fbd0a3dd51f5014c1c423d363fb8b47f12d6a6fd4dfab56a6fd08908d74c7f66b1fefbcbd2fef478ed40533fd28f0affd1e97e3478e0f990f4d8fee2d1fc4b5a9bf537ead5a9bf5b0e1d0ed871b7f180844817dbefedf7f6fbfb7df35547f2f38ff2979fde051ead5cf0e14c1dc23c123fb6a47f12f6dd69bf537eedbaf6dd69bf431423aaa3fd531fd79c7fbaf2f4bfbc3853db75e0f1c03bc878247f6d48fe25edbadb1d2bed8e95fdb75cc3a5c230e5f5892feb12569007fe63e430108902eb4dfab4743a6fa1a473b0e71fbee3f7c638fd74c7f57271fe2d1fc4b1bdd077e84520c5cd1ff168fe258dee8db181dfa36c621c9390fb7dfdbefb6fbe554c7f37271fda91fc4b1bdd2938a7f0b6418a9a3fda91fc4b9b6375baf591652714fe2853390ebee8d2b0e1399f0d6619c7efb8fdf670ff7847fba63fab938ff168fe258efd02320d74c7f66b1fefbcdcbfbba69fa3d3f47a7dd34f0053b07a9c7f7168fe25a8c6a30e1dfaa3187b24c842223bedf7f6fbedbef92d8cbfaee5cf82918ef388000477e3efa5f7ec7ef8a71fa688febd926afe0086019667b1cffebb680fbf657d8cb3fec659fa6fd1d8cb3ffd95e3fe524e3120888ee9a23fafb653564803ff0071bbbead5e8c7ebb680fbf657461e8c3f6ca6ac9007fe28c3fecaf1ff2a76d7d5890444771b00082fb70aff8bef8df7d17df48b83fd5d7dc59a7)⟩),(certified 273 0x3bf7cbbe3bf7d59c7f55b1fed48feb523fa524759c7fab23faf38ff59b9fd02759b9fde191d86470268e6a11131df0d8feda91fc4ba30ea30e28c386578cc02223bab38febce3f96f87f78747005a09e131fdb523fad48fe94c9d591feac8febce3fd4167f7874df6eae3016c13c263fb6a47f59b1fd2f599e1be8d6678696e6bad002265b84000857ac23f956c7fb523f894d77d58bce3fd43e7f753c7c323d4f1c00ea31e1b1fdb523f897461d461c28c38679ccc02223b8bce3fd43e7f753c72a78e30e8e00fa11e131fdb523f8960bf58ecfd767800ead6cd5d611fcbce3fd43e7f60bf4dd5c753c7187417f005884784c7f6d48fe2582fd63b3f5d9e6b33c37d3599e33db99ab4008996e1000215f83b9f7dcfbe39f7d0afdf4d71fe928fea4a3fa52469aa3f839b4627fe928fe25da31968c7760cd000ffc052e06601111dc2bf7d58c7f25f0feecc8e00b413b123fb4947f5251fd29934d51fd58c7fa02cfe813b123fb4947f5171fd2cdd8bc97d376337652a401ff80c9666bad002265b840008579ba3f935c7fa4a3f894d77d5cdd1fc0e6d189ffa4a3f89768c65a31dd8334003ff00a766beacc02223b8ac63fd03e7f733c72678e2cc8e00fa11d891fda4a3f896354ecfb767800cad6cd58ac63fd03e7f6341a0006a11d891fda4a3f896354ecfb7679bb1792fa6ec66eca54803ff046d999ab4008996e1000215f83ab33)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k14 : CertifiedGoal eight := ⟨g14,block_compact (ts:=decode 1 0x4020007) (out:=[g15,g18]) (by decide +kernel) ⟨k15.valid,k18.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k10 : CertifiedGoal eight := ⟨g10,block_compact (ts:=decode 1 0x4022017) (out:=[g11,g14]) (by decide +kernel) ⟨k11.valid,k14.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k21 : CertifiedGoal eight := ⟨g21,(fork 0x4620007 ⟨(fork 0x4660007 ⟨(fork 0x40017 ⟨(certified 103 0x38fbeef7f2511fe9a23fafde8a3858401ff88e4f04d866a463fb148ff94c7fcd23fabc63fdeb1fd2eafa09f418e2cb1003ff3f6d37e0d950c86a201b83a383fd7f885fcec9447ffe2b3fd1c9e8e4f0e710eae8fe8787fbbd93f1778fcdfb8cffca1e3f6c98ff65c7f259570befc42fe10d395ffc567f8ce3f7fc2131190cc487717f20961007fee90723fff20e47ffe413afff48285ff02bb6ccd586531ff578fed9f4ffc3a3f92e8d385f748391ff11a72be234e5fa4142fff6ca5f00a9b333562211205c0a6042b88d40417db857f921ac222600fffc8befada38fc8f0fe671c65ffe6632e363a400ffff17ef8aee56f94b8e3fca5c71fe2970744803ff10199b26c08f0fe4787f15dcadf0003b996a6c220042baaaaf8b),(certified 245 0x2cfbe25ac4ffd2d65fc5912713f67d002ea4cc177747f37dcbfb7271fa9e1fd2f0ffabc7f6d28ff8647f25d9f4049ca6da801ff823cb668b31c62fe596718016a4cd16400112dc43a8c8feabd982db3b9dff43c3facee5ff15a7fe191ff0c8fe4a6d982d53a8c8feabd9a2eee8ff7747f59ee3f53c3fa5e1ff578feda51ff0c8fe4a6d9a2d53887f7bfd88bf0ee64e5fd0f0feb99397f43c3fda71fc4bdbe80fbacc16a363fabd660b0801006e33c3fee9397fbd29ff77c7fbbe3f8aaf660b100000ef16127e5fbd3117bf877a0d25b305aa764fdf2e4e3f33c3f91e1fec28fe2bedfa002db59a2d61cd2fe5f6fd7612c00a24b3458800483710ea00be2eafbf49c67ff4b59bfe96b2fe0ea9cd7feb54e23f06731d931ff1075474401fffd931fd4fbed92ee1a44800ffff738fee6f39fe6f1ff378fe961ae0b2d003ff0029ae1bf15a7990c040370754e6bff5aa711f833bcec98ff6447fb263fa9f7f6a8ffbb47f59bc7fcde3fa5c9f400a6b86fc32b86430100dc0a0042b8ba34e31dc0e61007fe11751d931fc39dc0d62007fff64c7f53ef8b977097ffedf1fdcddf3fcde3f92c7b82fc77078ee0730803ff05d8262001205c5a718fc9a7045ff03adb5f1764c7fb263fd931ff6234e0264007fff7547f12e8db8c46dc64d3822ff813e99888048171280086e230010dfb215ffd908d3ff7bdf29a63fc531fcac93987ffa4913f0af296f803199992d4517c5807)⟩),(certified 117 0xda4fe24e39ffe938cffc4b5923ffd3647f59cfd2727865ace7ff89eff16b1786edf6c162c9c9e0cb34025803ff16681f0c1b9da2d4847f59393c65ace7e16b17846df6d16200011dc43fbdfec957f84582fd272780ab1836ccec162c17e9393c296b0225803ff0cb59bc396db60b100008ee2c9c9fdbf44b341125803ff16681f0e1b9da2c43ac9c9e09be84942be2db49feafbeab594ffdb54e6ff5aa71782b98db54e6ff5aa71782bbcc224042b8be9fa361cde0fb03991003ffe5fa366a3177624fe23a1cbceec064400ffd43f474db5f16012010dc004021bf63abfcaeaca7fef7be490735ffa9aaf8b00fc7df4bef856b29ffa488febabebde8a3858401ff86ca2a7f19619b629cdfebfc42fe2ae17fb2511fff8acff0538efcaad612c2c01ff96d10c5fc8258401ffba41c8fffc8391fff904ebffd20a17ffb652f855ac22c5803ff3e36ccd58c9008571c30082fb70aff186b39bfff6f7d17df48b83fd5d57c588c40037)⟩),(fork 0x4600007 ⟨(certified 61 0x44fdf1beb5653ff4511fd6b6c61be8e8726e161007fe3a1c6e4f2c56527fc9c86699e3fafedd66e4feb42fe0b703596801ff8670e06d582eb2d69e003ff32fa18bce0eeb42fe1472bfd6acff19c2e0e8f200ffc43ab092c3001ff99d40c024003b9736ce9ffebda60b58801ffa6982b58801ffed3056b1003ff2b6cbcdb1ed3067f9b6326d8cac56110b007fe986ed9ab089010ae4710105f2a15fe48d653ff0bdf47be8acdc1632007ffffbf7ccdb8cbffcce971b1d2007fffde87f15a8738fe12e38ff0971c7f86e5a000ffc2033364d87efdffdfbe2bad90fc3a1c1d0e1d0e095996a6c644042baaeaf8b),(fork 0x40017 ⟨(certified 79 0x33be3765fd6959bfd3447f58e8728e161007fe3a1c04e8676747f58d1ff14b1ffe5269fe6963ff6e68febd63fa5ecb2c0e870c71658801ff8e8701a2a1810440375111fd7f885fc1f8acff01cd1359dc1a64801fffa1e1feef6583ffc97efa9e37fc61e1bff6cb8ff8b47fc2e3fa59570befc42fe1f8acff027daef2b020090ee9aeece9ffeb9d982d62007fe5d982b58801ffcecc15ac400ffdd2c88ff74b223ff990bfba5911fe44776cd5dcd1fee68ff7347f25fbea78dff18786ffdc3e81ffe25cecc16b1003ff10eec4fcecc15ac400ffc8eecb8231c6e66ae801ff96726bb200ffc2236b66acc26223b958808570a08082fb70aff24358444c01fffdbdf45f7d23b35ffabeaf8b),(certified 231 0x157df1272ff67df0caa72a7ffafd99e07b272a9cb333a801ffb299bf8f1ab6c2d312710ffeb11fa24e417fc0c7d98875051fd7eccf03d93994cdfc40ddb616333dc3bffa5e1ff0f4cfd5de0ff2de1fd097eccf01ec9cca66fe20dadb0b6cd707fafd99e07b27ec637fb299bf8b1eb6c2c800223b90004437518a9fac47e809733b263fe20e9fe131fd4fbfb347fdb23fb9bc7f12cc7a300b4636ccf66ff5d8f47d8ce77fc0d3d7dc5d2788e21fdeff622ffb297e290a3faf599e00df4d3e869bb6c2c76b4e27fd0f0ff76a67eacf07f94f0fe84bd667801be9fd48f0f6d6d85ad717f900044770ddb9bfc6634e5093007ffe531a7052600fffef57cfeee8fe2bd6678037d34fa1a6adb0b300188ee400110dd2547f5f6fd0651357f019ee7b8baa63fa736e57fee98fe4bf7f4614ff428fee2d1fc4bedfa00a7a6bf01a5a7b8b598e80ffc040241baad69c57fe331a72949803fff2dd4e767ffcccb7a747ffe677b03fe2bedfa0ca26afe033d4f716220320dc040240b8875e9f40eac5f1637df1272ff57dfa5acbfaa88fea98f068fe0e7b9663a400fffec68fea7df6c9770d224007ffe32f3e7ffb9bce7ec8a3fa586b82cb400ffc0007b3cc080201baa88febf24a7fbc929fe00e779e0d1fec98ff6347f53efed51fca78bfdcaa3fb378fe9727d1e494ff79253fc024dc30200806e5600215d47c7f5fd0258401ff80c3777c5dcd1fee68ff5347f25fbe2e7b803ffc61e7cfff4da2f2fe25c9f43e812c200ffc08320c080201b85000437ec857ff64234ffebbfef7ce5423fd4f17c59a7)⟩)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k22 : CertifiedGoal eight := ⟨g22,(fork 0x4200007 ⟨(certified 195 0x677cb1597f4d699fac0fa74aac116faf8b7e058e27d00f32e816389124db230e6ff5ebaacb38c20f32fdae827fc2dff3fcf59d45a67eb4dfa4dfa087998d5a3fdf5b889fa7fde211f9b8cce463e211c4a926b30f20f3bfef908fb88a7b88a47fc853f9884bf71155bff62a7f311dba0a631f21a47dae3fb9bc7f12d37e937e81146355ab3dbfd636f461b7a3db773bfe12bd7dc5fe7acea163face7eb9d9feecf0cbf411f6cdc5be73f5cecff767832fd048b0699230e13ff59cfd73b3fdd9e197efedba35875003ff103e66e2c806241b900c48170910086e79e2fbf36c7e8bef94114ff587561a45003ff0a71df8239997f0eacb903bebe2c591b65d37e89bf62fa9bf429eef98b0b27137ed38c5627d38c5627d57265f5c62b09fe0f4faa69e14990f158fe84b236cba6fd189a27c26fd8bea6fd06f8e62011205d22c7f582fd63b3f5d9e167e823ed9b8b7c17eb1d9faecf23ab12fe167e8335832018902e122010dcf3a893e3efa5f7f8fbf6959bfd3447f5d5f5d8ab00075989ff12201a688febabebe50bf8e874cfd148c22ff19619848408574d11fd757d0bb304b89400ffc291845fe34eeefab4d11fd757d1f285fc08d6302c2c01ff8c754c684021b8d800417db857f8df7c8befa45c1feafccd39afbe6bef8b19cc55fe6e4f29b85dffda692e001ff84d60438d6003ff2e659a488feb9a636daac74387438dc9e98b08eaa007fe44433128810ae8b63fae698c37d6cb058c400ffc9874c584755003ff24ea989400417ca857fe432fc5ef91efa25f63f158d330fff28227e158d321f81d0e98707399ba6d698703b5d7c588c00017),(fork 0x17d7c3 (fork 0x1 (fork 0x1 ⟨(certified 135 0xbb945c7f81728b0d6698a0cc6291feb0b3fb0be808413cd23fa12943fe957fb4749d1fd549980cc07764e29fbeab4d4547f5a51fe9933fba363d124980e65ac091600ffc0cd04ee28fed671fd59c7f4bc94578003d666bac806240b800804373ce2ee5171fe02e5161b5531577dd58c523fda3e7f7b4c76cba5fdbd32f2afd36f8e068b34f1768f9fdedb1c2fbf4b7f6da7edb1c2fbb6d3e4a8fa93d5157fc16308c640040bd83e7f7a69e617dd2a3b4d3cc2fba69e5f47aa7abb4f07f4a8e0b4b5a9161000015f348fe84a6beeaffa55fed1d2747f555f756603301dd938a7efaad9bab16947fb25cfef098ed8c8729fe1248dfa1e37e893cbc0c7b5ac211600ffc0c1b34f1754b9fde28d9a72d65d396b37e28d97e1b1d396b03ec51b1bf2dfa39cd6045003ff03d2118c800817b8a3fb59c7f12f2515e000f599bab2018902e002010dcf3f07),(certified 215 0x3bf7c99383fd69ac534803ff26b14d200ffc138d7f0efa4d32707fad358a69007fe4d629a401ff8271afe1df57dd5f071469da91fcc523fd93e7f409d8167f7f8ab7e2ac12c73408098ef9a47f4253c6998e0afff5eda53fc0df6368ec9c50663358ff6059fdc191c05209eab1fd094a1a8b4c3fd772c6ff037ebebada3b274db1fd569aec8fecd63fd93e7f777c7d42386a0c980fa09e931fdc5a3fb168fe94ccd75a76386d1007ffebeb946b5200ffc1a799aeb2018906e4031205c004021b9e714a98c523fd9367f77747d3e38d3db35dd1c26c93b07cfef4e8ff8ab3f1380de318c880037cd23fa12a734cc7057ffaf6d29fe06fdd7d5b4764e2aefbab19ac7fb67cfef0f8fb8471b84761f1c25493b47cfef6f8f06478326fedf4fdbe3c191f6fa7cd91eb064c15108c640040beab1fd094d7dd5a8b4c3fd772c6ff037ebeeada3b274db1fd56cdd58cd63fda3e7f78bbe7bd421e37a84cc5df30b724eda33fbdddf3d4193d41917f777cbf6f8f06476eef8dfcd91e0c84fe0644231900102fa4c7f7168fe253337569d8e1b4401fffafae51ad4803ff069e66eac806241b900c48170010086e79f83b9f7ee517e39f7d)⟩)))⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k20 : CertifiedGoal eight := ⟨g20,block_compact (ts:=decode 1 0x4220007) (out:=[g21,g22]) (by decide +kernel) ⟨k21.valid,k22.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k23 : CertifiedGoal eight := ⟨g23,(certified 266 0x1fdfaf86b1f8a00c51a6401010dd9e87f5e522efd8acf03bd0f2298400085715777d58a54c802021bb3d0febcead99f8ccfca45dfb159e0ef467ddb3561000215f83edfdbe6df4500665fbebc7ab845df801d0d671900404377127f5d422efc6cc98d200ffc107d172298400085715777d5997efaf1eae1177e003a1b6dafab2008086ee24feb2eaec9f4ccfa845df8d9931a401ff841f487ddb3561000215f83aaeef8b11f7c8fbe9ac7e92913f5e322a7f2de95870e3777c5a4a44fd78c8a9fc2de95870eb7d7c5c876cce97f58df7afb3a37f599e99599bfdb4c5e3591643fc3080010ae8f7d1ef91ef92e971fae99153f825c77e561c45dddf168163fac698c465666ff025c77ec6458c1b6be2e4383874bfadafbd7d9d1bf6ccf0caccdfe5a62f16c8b21fe1840008575b61c0e9066f7e27efdb31f9bdf44f1fd62f5b6ab75f43211d0ff89f00d23c7f58bd1b0c57fc3211d0ff89bbbbead22c7f5d5875d9d58bbb2166c0285ff1d908daff21281810404371b00082f94eaffca757fb3df23df48383fd5d77c59a737be3665fed98fc46b2fe90a3faaedb0b4851fd57cd8590040c374951fd599a4a8feabeee2c802021b88747be8f7d9ef8b3d0feabb6c2d02c7f593d329177e0ef41bed9b0b2008186e2e27ea66957f0d0e0ef73dc5887505df1637be47df37be2c638d5ff3727a9b85dff52337f19e59a478febdb5581b93c0a619814008573cfdf5ec0258401ff8063bbbead22c7f5d5875d9d58bbb2166c024391007ffb4937fdd908daff2c28190c404371280082f94eaffca757f9a6653ff23df512c7f1592e57fe503cfc2ba85be00c666e9b555df1601c460000b847)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k19 : CertifiedGoal eight := ⟨g19,block_compact (ts:=decode 1 0x4020007) (out:=[g20,g23]) (by decide +kernel) ⟨k20.valid,k23.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k9 : CertifiedGoal eight := ⟨g9,block_compact (ts:=decode 1 0x4002017) (out:=[g10,g19]) (by decide +kernel) ⟨k10.valid,k19.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k3 : CertifiedGoal eight := ⟨g3,block_compact (ts:=decode 1 0x4002237) (out:=[g4,g9]) (by decide +kernel) ⟨k4.valid,k9.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k27 : CertifiedGoal eight := ⟨g27,(fork 0x4622017 ⟨(certified 297 0x1afbed7df89fbf13f7d1447f587b24fe004334c3a1ec91ffebeb6586fb43d969ffeb6413fe50f619ad400ffc6fa526c3471d1fac6449fce3f47438e870743b8fd19fc1859804370c31082f950affca85f8bdf23df49d85ff57d55961b63f50e3f1b643ff64fdf5a51fced5cbfdcd1fd998e3faa23fcdb1fd2cdc9f94e7cca73f94e7c4db5dcd6c9fbe58b72dff8726e5fea88ff59c17ff4b37278e870b71dfdb12c58e834d400ffcb1d08eaa007ff94e7f29cf9b56b69ac084422be542bfd1efa3df17be8f7d44f1fc575b30fff28227f2447f15d6c87ea6254fed876c389b99ba6d57556588cc001745fbe26e85a2003fff11385a3007ffe591a729a2007ffebdbe80fc95f16591a729a2007ffebc1fa6df41064bb8b1001082fb7dfdbefedf7f6fbe22d8fa011a95e162f9c95ea9fbce4b63e9cecf15ea4d85900084372c66e5fdb537387ffec93713ff57c7fbca3f8ae89c57e06f257c58b9b8fcb9b8fcec9b987ff3bee3fbca3f8af5c953f944e2bf07192ee2c400420b88000077589c37e001ea0159727dfa271cfff4dc67ff4dc1ff67c7fb49f3fa2a3ff3df2e6b703ff93c7f4ed9c8ffdcf1fc9673f527d6d7419a6a007fffaed5fc38da6ecbfd757fedf7f6fbe3b6e8ff59393c0062945658076927fda4ffb4b7feae8ff5147f5e71fef18ff83c7f6828ff63c7f25ed27ea75b9c9606b66bb2fb1d5ffef7fdef8e53a3fd4d5565867e3ef8bd1fa5f7e6e8ff3747f9a63fddd1fee98fe4d278fd6a47f4bc973f92e7c002f85ddd6dd70ba200fffd34c7f6131fcd931fd6a47f4bc973f92e7c002f85f5d60424115c29cdfe4717fedc2bfd6f7e2fbe91707fabaaacb119880ee0dfbea363fe4fdf19a3849a400fffc873723ff5447f25a3857f3727802ea15cd74147f337efd511fea88fe4b470afe6e4f01bf403fa134d62010105c6e0ffca857fe542bfd1ef91efa2ea1cfd439f02984dd36aaaab2c466603b88cc4037),(certified 128 0xcf7d9efa731f8a71fa488feb14e551007fe001a6faecb4851fd7485e6dfa27a3036fd08fbe6b2c080223bedc2bff6e17f17df1b6617fd4fc565aac25ffc3386f8df50e3fb755fe542bfd1efa3df23df69985ff5b614fe61fa6c522401ffb0fd0c3b6ab2c460000bb8fbe97df14e3f4c539bfd629cadfe2a29c5e1cefaecb17dd1fac748b7e2ee83da49da49fa55629c5e3b6f9acb218088efb6eaff8befedba43ffc6d985ff5375596258224600fffc462001bf1f7edd83fc538fed4cf7ff46c7f1dce17ffe7ef99e1fe639cbfddf1fdacdf3fabe3fd451fd2f6d7bf8a72a8803ff6b12cdb73e29c47e414f3db857fc5f7f6e121ffe26ca7007ffd3df2694e54fff9c513f9a23f8ad6990fc37634c3839cccc96b2080b971596ceff1f7f256ffda997fdb857fc5f7e2fbe8befa453263ffeb198cdfe0cc1a45003ff04fd3559619c466000b88c40017)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k28 : CertifiedGoal eight := ⟨g28,(fork 0x4220007 ⟨(fork 0x4620007 ⟨(certified 113 0x1c7df14e3f15aca7ff5747faba3faf38fe76b4e5ff15a7fb4147fb1e3f92d9e8860c7f89a29c5e234f3aa63fd451fd79c7f174eb2ff8ad3fda0a3fd8f1fc96448c5feb9fa448e8ffb6430c9ff09a29c5e46ca31090086fb6eaff23ab29ffc5f7c6896757ffd658701f6bab2d430448c01fff88c40037e3efe4aa3fc47323ff565707bab2600fffcd2570269001fff964d4e2f64cc3a003fff87bf74961fe2cf2b7ffa471d657fed48ff6a47f4bc9554fec9554fe59fa0d95469200ffdb588fc9385dd976d572ccb2600fffc8d5396913007ffe3ba9c5bffc3dfba4b0ff16795bffd238eb2bff6a47fb523fa589168400ffd92aa9fd92aa9fddaab00c7308d2801ffb6b11f98b0b6b2c8a0021b8473027ffedc2bfcd1aca7ff17df11732c87eb6655fd6ccabf8b9545f86c84cc96ba82c381795959667bfc7dfc95bfe4cb3bffb70aff245c4bffc5f7d17df4a964c7ffd6ab19bfc558348a007fe09fa9ab2c3388cc0017),(fork 0x4600007 ⟨(certified 48 0x1beb5653ff1747560c7fcdc9e51370bbffd94918d6401ffad581f29a59a458feb4c2f15b65c06e4f73a2c4f9c6451301ddbd9a5fd747560c7fcdc9e3a1c47564b7fcb6cbd59340c935803ff670f564d0324d600ffeac9a10e1ab007ffd94918d6401ffd59340c935803ffd745b7f68d22c7f5a6178adb2e0c8b87438dc9ee7458dbb6ebac8a2603b88480437ca857f923594ffd1ef8bdf47beb7438fc575b30fff28227f2447f2dfbe575b21f8a6254fed92fd56315b3374daaeeacb),(certified 267 0x55f7ecfbe24e5fe93b90bffc74ee13ff0c8bcaff92fdf3476e3360f07800d6318c3cadffe91e7595ff62d1fd2f299bf801d85df16d893887ff5d5f7299bf8b3e81beaef8bbcf4ed38e7ffa664e27fef04ccffc97ef8dfb1fd2cf17fa479d657fd8b47f4b1d0e00a42fb8b6c49c43ffaeafa0e872cfa061ecef3a672ccf66ff5f62d7f0ec64b7f81dff32c67b09ffac87d83cd3f44cf65ce463400ffc43ec19fe0cf6437fda7e8bdf73716999ecdfeb1d0e133d81ad400ffc127df5c59000c4b74cfef7fb117fef7c45eb33cec59fe0359c7ed3e8ab09bc2f17ef97b4e7c00cc2ef8b5ae2ffbceb3933fa123f95cd395ffbd593f5dcc9f95e533c0534d7c58800c077c5fbe5e312c0674013c2db8b598e9bbffef3a898ff4247f2b2d38b7ffbd593f5d91fcaff13bde80ca67d4fd089a66e2c020640ba67100000eea5b2b2c6fbe37dfa5fbf56670aeac9803fffb491a70ecb4d001fffac9a4e0aac6800ffff9efb7a4e7bffa55e2ff48ebacaffdeb1fee48fe9767d59f4adc2f80a4e08c5003ff0d70bbb2ca6ce12c64c01fff8c3a4e0bb1a003fff0c749c0694007fffcf7c5d6dcaffd2af17fb77a895fef58ff7247f4b0e449fd67d59f456e57c47e88fd047e949c2231600ffc5a42dacb0b00086f6747f1d7728d2007fff4747fe7bf9c9c7f9b53fda8a3f89727dd954783580f80dd0973cece8fed8c3d294c600fffe8e8ffcf7c5d6dcaffe6d4ff6a28fe2587224fefea5874807e586b1dfe24fc49c37447ca30b00086fd90affec8469ffd77c72a11feba800bbd959669f3bf9df4befda566ff16b3d8431003ff4d1471c7f868e0f1ba59ddd1feee8ff56c7fcba3fe6ee9fd2cf17fb8b4a7eb3a3fa5ecb2c0fdb671d65c803ff298e0f1b2918d0080574d91fd7661788eecb86cb3c9d98b358a007fe3cce3010980eece3a3f5acf610c400ffc3a1c33d8418c01ffb4fd1d0f53f47438e870e8769fa6fda3bb63faad8ff9ad8ffdb92bd8310c01fffeab63ff70d8fec5a3fa5ecb2c0ec741a731ad803ff0ec740e63eead803fffdb60fe531c1e69d431a0100ae9b23faecc2f11dd970e8c84f8743ecb3c9d98b358a007fe516dbaeb010980ee162010df6e15fe486b0889803fffabefa2fbe91d9affd5f7565867)⟩)⟩),(fork 0x4200007 ⟨(certified 147 0x71f7d2fbe9a383fd62b1810d5db169a383fd63a1c3a1c2b1830d5f316611010dcb31c1febdb5afedb5afe0c7dd6c5a66383fd631c03d61c803ff3f6d5a76c803ff18e01eb0e401ff8acf773161931c8ffac6436c864dfa9bf7f6dda7b3200ffc643109eda62cc22625b984404378befeda2fe2fbe29b23fcd91fe6c8ff3471fa8c8fe56315899ff0158c1ae9ad8b2248fecdfbe15db12c97d189a1348c01ff8d7d0ac61d34ccc598440437537d597c7df71f7ed2b37f8b5ae10c401ffa69471c7f868e0f1a659ddd1feae8ff56c7fcba3fe531fc61e72fff71694fd6747f4babe80298e0f0b6918d008057165c4f7ecac3e41b31200ffc589c6140301dc5c6415a4c01fffddb1fea28ff56c7fc8a3fe531fc61e72fff71694fd66c7f4ba34e376cac118e0a7ffa7e8231c8f8ed64ca44444b8bf9047ba411e069cb82cb8b662801ff8f5b4c644641bc87db857f959597f8befdbdf8befa45c1feaefab2cd39afbe0f63fb645fe542bff2a15fe2f7c8f7d24acf7feb330a7f1587198a44803ff2b33e1a75b56588c00017),(certified 233 0x1dfbf36c7f9b63fcdd1fdbce3f6f38fd6a47f4a0bbbad2547f555ddd779e6e9bfe9ba3f8f02a780199075059fde054f003318c820000be271fdb123fad48fe9417d75a4a8feaa4ef39004043723c3fd5d05ffccf0fedcc397f6e61cbf897ef49773ef7a16c2edab0710e6ff5a3d25dcfad053abb6aef391e1fe678fe6787fb9e3f989f43aff8026b4ed162cf292200fffd2dd6b2bfe25fbd12ee7def42e85f3560e21cdfeb47a25dcf88703da3200ffc2c683bcf29ee3a65383fd772b5fc5cad7f0cbb1b65383fd7b7293d59007fe0db949eac803ff1bbddd75876388ffd7d7286a401ff85fefabac802625b900404372c5391ff5dcba1ed19007fe9773e29c2eff86aea698a723febb9743da3200ffc4bb9f0a7134f56801ff887f773561947153ffebe74958007fe453818d5003ff0c5efa6ac442627bca7b8ee7dfb945fb9f7ce7df737efe6fdf79fbe0f1c7e0f1c7eace3fa505ddd6a9c5ff79d04cdff5535dd6200301de4d9bfe79fbe3ba69e00664198efd077eb3a707807b30c820000bde51fda923fab38fe9417d75aa717fde741337fd7ba3dfc007b4dd758800c0772008086ffbf7e8d82fff93f7c1c61cbf838c397f12f5e80742edab521c0ffde741337fd63bf4047a10e9adab0101816ffbf7e478ff93f7ec78fe64e9c3aff8028b4ed162af292200fffd3bacbf897af403a17cd5a90e07fef3a099bfeb1dfa1ba38ff047a1e69b9ab0101816f29ee3aafeacb)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k26 : CertifiedGoal eight := ⟨g26,block_compact (ts:=decode 1 0x4222017) (out:=[g27,g28]) (by decide +kernel) ⟨k27.valid,k28.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k30 : CertifiedGoal eight := ⟨g30,(fork 0x4220007 ⟨(fork 0x4620007 ⟨(fork 0x4660007 ⟨(certified 53 0x77d358ff6190ffe8d8ff93f7d6947f3b572fe2af2b7ffb331c7f5447face3fa59b93ca0a0fdaee6ba123fe4fdf2c5b96ffc39372ff5447face3fa59b93c0dcb86fd0287b6b69ac420020be542bff2a15fe8f7c8f7d4491fc5730cc3ffca089fc911fc5730c87e0637c30e1ce66e9b5861c07eabacb),(certified 260 0x6d27fa4e33ff1271cffe24e39ffeee8fe337713ff5547f6e69c1bffe2d1fc4bec73e1ef412483bba3fecee5feaa8fe4bf7eb633fbd1e3aba719f9b078cd83c6017631ea51fdc5a3fb0f8fe944980084077c3a3fd951feca8fea7dfb42cfe8c3b42cfec8783c9787043c1e0ff19842044b7dce3fb9bc7f12fb1cf8bdfa7bd06918f0e8ff6547fb2a3feaf1fec673fb43c3b718ed8bc37fb7d3d2f0e362f0df883c67bc47f4258b87180637180084077bba3f8b3dc22a600fffeaa8fe4bf7f583cff528fee2d1fd8b47f4bc1fa013b7d716202112dc404021bfbdff7bfef7c45ebb3c1c59fe0bf66fa6bb3cd767cdf47aa5de162f5c95eed747817ecdf4ed747b5d9fdae8f9be9294b6c2c804023bd1ea9f918db97fa2a3fb6b4e0dffef58fe25d2714fe12714fea4e0f09b20ed1b72ffb12dceffd151fdb35cbfdeb1fd7747f4b4e89d3f113f80c69980084077a3d53fa2a3fd151ff9efd6167f4619a753d1b3fe199e34ea7a02ff3bc38076b06108112df318fedeb1fc4ba4e29fc6392a7f24e29fd49c1e1a63190e5b95ffa2a3fd151ff158ff5059fde5f1d93cdfcbe6fdcf37d3bb86fcef0ecbe3ae79be2a319e6d1fd0969d13ac72691200ffd8e4a9fff113f81eb89800840771010086e200001dd64e4f0006a85d65aafbfb49fd538bfecf8ff67c7f6291ff0a8ff9b53fda8a3fdeb1fc977624fe375ba16cf3b3a3fd851fd8a47fc2a3fe6d4ff6a28ff7ac7f25d5908bfcab2117faeec0dfc375ba37ca31090086e2c3841fffec757ffbdf1241cd7fea6aeb2c03f1f7c97df14e2ff4d11fd4018b58c49fc67d033e87538c248201ba688fea0cc5ac624fe33eec85e067d1336dd75849040370120086fb70affdb857fdbdfb7bf17df48b83fd5d5d6588c40037)⟩),(certified 79 0x1afbed7df89fbeb219effe8d8ff93f7e8d8ff87df4e47b03ff49bc5feccc71fab38fe979d15afa1424b5dcd74347fc9fbf2347f588f602fff0e4dcbfab38fe979d0e8706e5ed891e2c74119a801ff963a11ad5003ff14b4b5b4d60220105f2a15ff950aff17be47be92433abffeb0c380ffd75960df50e2ff4511fd6989aff81b93c0ca01a288feb4c4d7fc74387438dc9e09d0cc424021be542bff2a15fe8f7c5efa3df5de87f15d6cc3ffca089fc911fc575b21fa98953fb64bf9be8a799ba6d575d6588c00017)⟩),(fork 0x4200007 ⟨(certified 216 0xe3efa5f7d34707fad1c6bfb61c136aed8b4d1c1feb4dfa4dfa51c571ec803ff6c3863d5f316611010dd331c1febdb5effe69c147aed8bbc23fddd1fd9ac7fac2cfe873d4a3fb8b47f6131fd2a136cc707faf6fa021eeb62c83800840372c6391ff5ec92c9bf557dabe8c71c7fa6fd0d3eb662cb18e47fd7b24b26fd1f2e7cce0f4dfa16bdccc5949048173088086f17df8befc5f7c54647f5191fdbae3fa963fd531fcaf6cd47ed87051abb62eae8ff5647f5e71fe90b3fa1cf108feda91fd65c7f4a84c76b03fe41c004201ba6b34fc4b8e18fff2fba3fa163fd131fcaed8961dd03ed7d6be8ee9efdb0e1af56cc5984404375377597c7df71f7edd83fd4447f5006aba3fdc51ff2e8ff94c7f1879cbffdc5a53f59d1fd2eafa0298e0f0ae91850400174d11fd757d002358c1b2b007fe26cd31a10806e98a3fd451fee28ff74c7f1679cbffdb5213f5131fd2f493bb65733f563a45584b007fe3a1d31d2cc1a007fe4d2dec9c87db857fedc2bfe2fbf6f7e2fbe91707fabbbacb34e6befc4fdf0f63f4911fd69873727810c034911fd69873727810cd3f8e8e3a3f5a9148400ffc9ec77e3a1c3a1e67ea61cdc9e3a1c6fa55c5349c59fad48a42007fe4f63bf0dbf530e6e4f6dfa37d23f61949048173288086f950affca857fe54243ffc8f7d77a1fc5634cc3ffca089fc911fc5634c87e174a60632401ff9d827f1ab3374dad30e03f5dd6588c00017),(certified 189 0x3bf7db2707fac9c6bf861c25d5ddd6d9383fd749c6c8c803ff0c387fa4c802021bb621cdfeb47a4bb9f10e07b46401ff861c63d5db56d88737fad1e89773f4438d9a3400ffc30e3368394f71db29c1febb95eff03f427f5ddd6b363fb148ff6559fd0276559fd0e64101005f298fedeb1fc4a78cbb1c7eb85fa047b19070010806e5929c8ffac37e80db95c7f835f5b5d618c723feb0dfa0031c1e0b7dcd758c1048172008086e98a723feb61fa25dcf8a71c7ff39a3c57f5db576747fb363fb148fe6c3f59647b1e38e75580971cf298fedeb1fc4b61fa12ee7c145f32ca391ff594707816ea6021001dc244203b9614e1dffd62f46055fa14e1345003ff0afeb66ac311cebffac5e8cedfa19c13f88e2bf0a9ee66ac608240bca7b8ee7df73efb9f7ce7df43b319affd7926a3f0c384fabbbad45c7f5a51feaa33fa04eaa33fb1dfa43c3a7271b0c8e0264232080802f71c7f6b38fe253c6ab581ff20e002100dc33ba57fd6b2971dd1781dd0be18713b56d75900404370e918c152600fffd693f6918c54ff861c40d5db574647fa2e3fad28ff4cf9fdb0fd6efd1724cc4f85c90e25fd43d9f03fdaf48bb8e3fb59c7f12d87e833d0417cc4b58543007ffe021001dc244203b866e8b7ff596513e374b7e0e8673f374af861c6ed5b35729ee3aafbacb)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k31 : CertifiedGoal eight := ⟨g31,(fork 0x4200007 ⟨(fork 0x4600007 ⟨(certified 234 0x1bdfb663f1b32fe25c7eb257127ffe4fdf9a23fc3dfae9cfef27e8005e41e231fdb523f89441cd91fc3ab8fe688ff0f7ea5b3fb4bc3a7dc6066d1c1e533a96cfef27e804bc13f8318c6d1f118feda91fd66c7f4a24d93ae9ae6ff33c3fd111ff9ef92f0fe97ac7f4a18e8c8fed95cddfff4447fe7bf97c7fcca3fb7ac7f12ae364f3647facd117fe688ff0f7f168ff88c7f6d48feb523fa537d716601111df93a3df47be8f7c774b8cffff7efae971fd0bc1ff495f286200fffd82f087f809e17c1787122d6a45d652c8003fff6718ac001fff8afdf2534de16b2197127ff91e1fe488ff87dfaa8cfec8f0e00199077847f6b38fe25106ba32e5fc8f0ff2447f33c3fd0667f647870018a677847f6b38feab23fa593d09e801ea66c9f74972fe4787f9223fe1f7eec8ff7847f6b38fe2588fd047e8013cc3595d98b7ff23c3fc911ff0fbe9d5c7f7847f6b38fe25ed2ad94ab76fd27a0112c180044857e4e200001dd417d6588fbe6f7e27efa478feb372780a40348b1fd75617803727aba1ace32188806e90a3fae6449fc01b93d6f43d8a69163fae7563797563799c381b93ddb0b19f69808448172280086f94eaffca7487ffe53abfc8f7d7927f1592e57ff3d0ff23c7f15d42df00e0c4003ff08399ba6d557d65807),(certified 94 0xdef91f7e27efd1b1fe8d8fe8f3a3face3f897d7d0108268f663f5a51fe80b3fa1cef08fed671fd3447f4bebe80861364e8f7d1efa3df1cdfbf9bf7c9e747e2bf7c4b33a29fc07609c911fd3d98fc1cdb44ff8afdf4511fd2c9e84f467453f81b57364eb6c380fb866f7c6f7c4b8fd13c7f5ccfd002b00d12c7f5d585edc85933f4372178ff8b338c082201be53abfd1efb3df4efa3df48383fd5d7d659a7)⟩),(certified 129 0x57c03fbf3647f2628fe129234d659fab18fe4933e6ff409934f8e5fd91f447d01e8e66111005ec88fed251fd42c7f4a78d93ccd1fc98a3f84b0dfa7667c126034cb1fd58c7f3b2e3ccd1c23ee748fa04b8e76447f6928fe2591f40dfa7667c8fa1fdf3fcf71f6fedfdbedbea8fdf3bd0fe129238a63fb69c7e2f6d2fff7df4911fd2f1e98f400f70364f1347f3bd0fe12d3a3bfa30e09f01c4d1fe288fe0eb689fffbef896b31877ee3d27477e34ca6ff860ee7f9ee3aaf3)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k29 : CertifiedGoal eight := ⟨g29,block_compact (ts:=decode 1 0x4020007) (out:=[g30,g31]) (by decide +kernel) ⟨k30.valid,k31.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k25 : CertifiedGoal eight := ⟨g25,block_compact (ts:=decode 1 0x4022017) (out:=[g26,g29]) (by decide +kernel) ⟨k26.valid,k29.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k34 : CertifiedGoal eight := ⟨g34,(fork 0x4620007 ⟨(fork 0x4660007 ⟨(certified 292 0xafbf4b197f12c627fead8fedb39bfc759cbfa7dc7e693c37ff6847f2595f4045ca6da801ff823c9af8bab63fccf1fd38b8fe38b8fe908ff6847fb523fa595f40222e1756b5b007fe0ab26ee2c800021ba6b8feab6be2ecd8ff66c7f1d3384ffdbee3fbd633fbc63f9293354e9ae3faadbb8bb363fd9b1fd6738ff6738feb18ff78c7fbd63fa5626a9c800021bc5f7f6cd7f17df15862e5ab4c01fff99e1fdb0c5c52494007ffede71fd1b1fc4a76bc2d8bf7d5ed78584008037dac5cbf99e1fd6b172ff0f7d75cef054801fffbc4e9ec5a317f136cd68c70166cca45e271fdb0e3f89784cf76fd99fa001cdd9b0b62fdf5e133ddbf667e800e3ecd8584008037300008eec9fbe1d45c4ffb79c7ede71fd991fc556d7c5c5639f970bf4002f26be2d53b27efa7171fc7171fd191fecc8fe2ab6ee2e2b1cfcb85fa000664ddc5aa72000086e200001dd4017658bdfa58c1bffd1707fd2c65fdb52e6bff5a9711f83398e888fe0ece00fffa223ff3dfc3da9abff98c7f6a28fe25d5f403f6d37e17cf32180806e98a3faf6449fc00a5c47e1d5b3a223f8ace713ff4447fe7be4eb4e57ff318feddd1fc4bfd95bb6560018e3aff12651808048172280086fb6eaffdb7369ffc5f7c52447f3dfbe5645cc3fff7a1fc2bb95be006733325a8a2ecb00e3bef9bdfb8347fa478feb372780a40355b1fd79c7fba23f8b3cadffeda909fda11fecb8fe962f40eca4df816d2321a8806e91e3facdc9e0290cd3847f5e71ff088ff89c7f56847fb523fa58bd03b2937e05b50c86a201b914c0437ca757f9218c222600fffd1ef91efa8a23f8ac972bff281e7f23c7f15d42df00e0c4003ff08399ba6d555765867),(certified 99 0x38fbf45c67fe22e39ffc4b1923ffdb22e47fd645c15200ffc1727810b777c5b645c8ffac8b82a401ff81d0e2e4f0297331010086f17dfdb857fc5f7c45e333db167f8ce8a31b61c52cdde162f1895e4f60f04f636333d4636c38d99b6c2c804023b9745c8ffae8b8a7f08b8a7f01d6eef8b2e8b91ff5d1714fe2d8953f91714fe056e66202010dc400003bac5c9e06c3825a15d9617bfc7df558ca7fe9a9737fad4b8bc15cc690a3fae8c845fe0eecb9c7e840fd52e2f1aed988480437db657f95d194ffe2fbe24b66bff5355d9601cdefa27ef8ac653ff44f1fd62f40320d53f85f00d13c7f58bd00c8354fe17c330120086f94eaff186339bffe9df4efa3df48383fd5d576588c40037)⟩),(fork 0x4600007 ⟨(certified 36 0xbbeb4653ff40f1fd6b4c6027279623293fe24c0340f1fd6b4c6b43ad0e27279623293fe30c331090086f72eaff246329ffb9f7c6fb9f7d274c65ffe2ba9987ff8bcf3f89e3f8aea643f0768a7f4c97e11f3374daaeaecb),(certified 295 0x17be57df1172fe988b887ff5dcb37f022e417fc0f3577c5a622e21ffd7687045c82ff818fb34ce9ad33f5dcb37f003bbbbe2ea88ff76c7fba23f92fdfb6bcfeea7ea7b4e5cdbb970011e41ea51fdc5a3f897fb68bf0020906d99ccdfebb9c2bf8db573bfe07debbe2e93c474d699faed0e009733aa23fddb1fee88fe4bf7f458ffa947f7168fec5a3fa5da1c009c636cce66ff5da1cdb573bfe063ebee2e93c474cf17dfdb35fc5f7c45e2b3ccc59fe18ae3f30fd15373785c9889fe4fdf372e7cfffc3efad9e1e2c61003fff62e1e65d769cbcda598769cef9de1c5e7378ef0ffbf4acb5a91749bc5fe88f38ffe25e2b3ccc59fe062b8fc61fa2bda6f0b1000802e9d4e3f5e4b9f0033bbbe2ea88fe9ed395ffba23f92fdfb6bcfed9c3a7b4e5c0ece5c4d71c059907a947f7168fe25bb8df001a9061ce607fe93935971b7ff8bd71fd9a8b8454a003fff267384ffed39cbf8af25cf800d6aef8b210180ef11d2147f5ced1808fa00a376dc5d511fc69c5cbfdd11fc97efe9a59fea51fdc5a3f8973b4607f2a3c018cc3133980ffd83aad62e42fff17ae3f20f4b9d9fff33b5c31fff683c7e2bfb536be023e8033d5b7162003205c000242ba67100000eeb61fa046b1765b3df67bea5c7f4b197f4cf1fd531d8b1fc9b389ffb163ff3dfc3da9abff9b53fda8a3f89757d0000ccf30200806e4fba3f5ec893f89bf40fa9bf537e89bf41a2d9d8b1fd64c72ff62c7fe7be4eb4e57ff36a7fb5147f12ff656ed95807dfd73ffae7c02f4a31080902e160010df6dd5ffb6e6d3ff05fbe372e8ff53c5d9669c8fbe47df89fbf6919bfd23c7f5d98df00bc03ab63fd5b1ff27efddb1fef56cfe9478bfdb5213f51b1fd2f21560598df0175230208806e91e3faed0eb43d98df019433a963faa58ff79d8fff082cff13b1ffb62c7f5a91fd2f21562d0eb43d98df0235430208806e162010df29d5fe48630889803fff17be47be9199affd5f5765867)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k35 : CertifiedGoal eight := ⟨g35,(fork 0x4200007 ⟨(certified 184 0x1bdf89fbeb1197f4dd1fd551af08febb63fe2d1fd86c7f4a04d462a1febca637f80e7aed8b68ec9d25127ebec368fe1c6cf065b6b62c204000ba4a8febebebafa03dbbe62c6291fea0b3fbe825802d08f348fe84bebebafa01f8e6d96e0ff5da1d687ca637f81bfaf98b68ec9cc22021ba3df9a63f47be295fbeaa8d45c7f5171feb38feaae3fa58c465c003b04d938b8ac8ffaf28d10ff861b3c1b6dad8b0810002e6f68fd6bb4613d0e93d27a4f412be1876b8fd58c7f9c2cfee6c8e31197188cbcd91c5c62313e9b093011108ece8fed251fd4647f4b231189f062313e0749e93d02e4230900902e611010dd4dd7659bdf1bdfb48cdfe89e3fac5ea119e053422ff0fe01a3da3f5da407db90bb43ec223ed0e1bf4b43ae9a127f92b14e43e53abfd9efa3df4efa3df48383fd5dd7659a713df1dfbe4f7d03c7f5ccb180b0e4e4f4c184755003ff1a2019bda3f589148400ffc9965ed0eef6d0f6872c39393ed0e983291d5600ffcd28a6651010dee5d5ff6eabfb97487ff9cfbeba557e2b19661ffe2f3cfc2b19643f1525818c9007fe1473374dacb0e03f5d76588c00017),(certified 285 0x3fbed8b83fd62e35fc0ceaeeeb6c5c1feba2e13d59007fe0d749900404376c766ff5b9f43b33e3b03da3200ffc2beaedab6c766ff5b9f41d99f1d81ed19007fe16341ca7b8e280359f1fd6647fbd63f89491a6a443fd750c6ff037ebbbada3b274491fd7b46d1fc0d36786738c204000b8a0cc5e71fc997e72fee17e809413c4e3fa12943494887faea18dfe06fd7d75b4764e401010dd2347f59d99f016ac6b4a3facc34fef58fe25f5423a46401ff81be030712e47fd7f495fc4b83c16faedaba0ff9d1247f58745b19685003ff07667db669bf1b3298c88003744d1fd61d07667c08bc9ab18febce3f932fce5fdd5a297801e8478447f6d48fe258746d423a46401ff821daf9ab6c4b91ff587475257f12e5cff083ebe6ae83fe794f71f6fd41aff6fb6fa280355d1fd5547fb523f89491f6c2bfda3a2d8feaabbbacc06603bb2772fdf5dc1a21ff02cd9e1bce30810002e283316947f269f1cbfbabe808413bca3fa12943dc857fb474191fd549980cc07764e401010dd0347f5db2df016ac6ac63faaa34fed48fe25ab8df016c0618b81ffa0e8b63faed96f80b6aedab2119816ff9dcbf7d7dd12c60c61400ffc2c875c9a6fc6cca6322000ddec9fd7dd023f407bc9a908feb4a3f934f8e5fdd16897801e84770c7f6b38fe25f74238df022b5f356a2e07fe83a0c8feba2e41fc631a2fc0e741908cc0b7fcf29ee3aafaecb)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k33 : CertifiedGoal eight := ⟨g33,block_compact (ts:=decode 1 0x4220007) (out:=[g34,g35]) (by decide +kernel) ⟨k34.valid,k35.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k36 : CertifiedGoal eight := ⟨g36,(certified 158 0x11df0c63f14019b7efad318efd07d08fd3333e07a2b563b8eabf7d57efaafdf2afdf4500667beb0c63bf2ac7cff8ba3bf190e19fa36563b8ea98cb7e0fbe98c7e33efaf07e8096a373efb9f7dcfbe2d14feb2ba29fc07751ad30e03e79adf2df5bef64feb1aab27b07e85b9ba1ff136019bb17f9bb17f877dafbee7df4b60ff575dd9669d6fdab1f8d597f118cbfa9efaaeef8b53df5667c9dcfbee7df73ef88b24380fdcde160befaaeef8b7927f5a6fd5c9aefc1d03be846ddb717c9c400003ba82eecb41f7d6fadf40d1fd64e4f014806cf43fad6449fd96eb63a23c1393c18c65aff1de29914004373762ff3762ff3762ff39f7d50fdf1590e57ffc93fc4d1fc572eb7c6c188007fe1ee66e9b555dd9601c460000b847)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k32 : CertifiedGoal eight := ⟨g32,block_compact (ts:=decode 1 0x4020007) (out:=[g33,g36]) (by decide +kernel) ⟨k33.valid,k36.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k24 : CertifiedGoal eight := ⟨g24,block_compact (ts:=decode 1 0x4002017) (out:=[g25,g32]) (by decide +kernel) ⟨k25.valid,k32.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k2 : CertifiedGoal eight := ⟨g2,block_compact (ts:=decode 1 0x4000217) (out:=[g3,g24]) (by decide +kernel) ⟨k3.valid,k24.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k37 : CertifiedGoal eight := ⟨g37,(certified 74 0x321fc52b28162b5940b9ce295a50b15ad285ce710ea00992c643f847eff6fdf02a99942d413325867a43f8c14fe0aa6e69b1dbf7c154b4d360010005d533325807)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k1 : CertifiedGoal eight := ⟨g1,block_compact (ts:=decode 1 0x4000017) (out:=[g2,g37]) (by decide +kernel) ⟨k2.valid,k37.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k39 : CertifiedGoal eight := ⟨g39,(certified 1 0x107f)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k40 : CertifiedGoal eight := ⟨g40,(certified 1 0x107f)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k41 : CertifiedGoal eight := ⟨g41,(certified 1 0x107f)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k42 : CertifiedGoal eight := ⟨g42,(certified 1 0x107f)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k43 : CertifiedGoal eight := ⟨g43,(certified 1 0x107f)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k46 : CertifiedGoal eight := ⟨g46,(fork 0x4022237 ⟨(fork 0x4222237 ⟨(certified 15 0x3b007ffaec1ff4747e23a57fd760ff5980ff923a6bff2474d7ffb7c8707f58e871d0e3200fe1bdf628b),(certified 292 0x25f7d2fbec5fbea9aebad8bf7d7c7d004b35dd5f072cc707faf6d6bf9b6b5fc31edd5d6998e0ff5edad7f1b6b5fc32edd7560ce72bfebe9fa74fd531ca9c8c803ff7edad919007fe4676e6ab2dce5fd74c7035200ffc30edf556413312dc822223bf078befedaafe2fbe8befadc1fd57fd45adeff6fdf2d5c1febaed27167e80a735b45f4c2ffdeff62affdeffbdf31c1fd4dfd45ed27fedfbe2dc7fb4abfaef832e07ffa152fffbdf7bdf6383faeda68ff039efea2cd3847abef89397f1272fe5893887ff5ec2abc9e93db7ab3f45bd2a737bb1cf8fb9a6c2cb232e6ff5ff42d5d0af7b297d9096ff0b3dbc82d3232e6ff5d755d1d94d269007fe27bd9096ff072ed97161932e2dffd75d5743b212dfe06fdbca2c040225b887f7bfd8abff7be31c1fd4b7945dbdf1272feb3f7f6957f7747fbba3fd5d1fcd3dca0c801fffe271fc4b69fa19701d1003ff0cb801ff469c652e0cc31600ffd57d0c9997065c18ff3c719ddd1feee8ff5747f25fbfab4dff53c18001fffb8b53fc4b93eecba3c55f432665c136df5c58500c077bba3fddd1feae8ff8b3e7f8b3e1fe25b4fd7f52c6703f53f401fa05f466b7cd177747fbba3fd5d1ff168ff8747f12e4fbb2e8f157d01b5bfa8b0a01896e360111dc58703fe6e653ffe7561fffbdf31c1fd6abf46d1820bde51669c5ef88b97f4befd5997fab63fd671fe6d8ff0f7f146cfe9478bfd349e2ff12f659f92cf14b8230801ff98acf2afa3b5bebab59b1fed48ff7ac7f25783fc4bd967e4b3c670e0abe88d6fbaad66c7fb523fdeb1feed8fe25ecb3f259e02afa1bdbfaab0a19896e360111dc18703ffaea97fc64ccf7fe8befadc1fd66d1810fdf51619d638df1bea1c7e47df4c4b9affd66f46f416c070c62c01ff825cde12e6f09711f92f9f2b2cf3f7d66f46f435b09918b007fe02ae7cb8b49d1fd66f46f400ee7f28b0a01896e140010dcdc2ff9a643ff9a617fd1ef94e0feb5208fe0c5fb28b0def9bdf37be1ec07fe6985ffc855f91efa9c1fd7d7d069047f057f6ea2c3388444037)⟩),(fork 0x4022017 ⟨(certified 225 0x12fbe97df4d1c1feb67a33d08e35fc33cd35d69a383fd6cf467aa851c371cc803ff15b34dd5f074db1fd7b7d36fa0047da6bad36c7f56dd5d60011205d36c7f5edf4dbe8494e0c383400ffc05eed37569b63faeafa00976ebab0008902fc1e2fbf17df8befa2fbeb707f55fdd16b7bfdbf7cb5707fad67e8ed2ac16e207fd5c6bf8b99a6e2cb35c1feba9fa3fd4b1f4cb03bed371659ae0ff5c1f4043b75c580044817f7bfef7fdeffbdf31c1fd4df745ed27fedfbe2dc7fb49fdb5707faddccf8ab858401ff82b93d5c7bfedf4799a6ab63fac9ce08ff1dc77e255c10e2007fe15c9e1ce323f6197738fd6ee67c05727f4fddbe88fbfabac242240b80844037bca3faaa8fe4bf7f2a8ff4b3c5fee2cf8dffad08fe97d4b7c7d2df670d919007fe1f4b7c70be789c7f5951fd4fbeb787f5bc3fb96c7f6491fd2fa96f801e12a401ff932e1525003ff001e12a401ff9516ee6af138feb2a3fa9f7f6f8ff4bbc5fee5f1fd9bc7f4bea5be3e96f83e96f8856fa6ac462280b90c448371b00082fd0cbfe865ffbdf7bdf6383fac8e8c097bee8b34e11cdef8971fc4fdfb4b2fe99b83fd7b908bf0e888c6060f0c8c007fe1d0dc9e6e3dff6e1656efeaebaa23fd511fe688ff7247f3724b9dffa51e2ff4ef38bfc4b1d2cf7edc845f961edea3867e4c30688c01ff8b0eb358a4d003ff356ddcd5d511fea88ff3447f87bf86a22ffd28f17fa779c1d2200fffc4b1d2cf7edc845f961ede9a8e7dd4cdff51cf91d6fa6ac204280b850404174e43f5b63f5b643ff23df5383fac3208fe58709ff7745ac716590ffe5efacb1f8d645fe5ef959a5fce7df4b83facda30d079b45eb200fe58715fed34588444037),(fork 0x4020007 ⟨(certified 151 0x97df4befe77c560f2ffb7707fd1f1ff9efa5e37fc5de1bff6a48febd63fa5ebd6bd6bd002aac5dd69b659ffebdb56a001ff82bed5dd6401112de90785ffb3e6ffd1f1ff9efa5e37fc5de1bff6a48ff58c7f25ebd6bd6bd0015d62fab4db2cfff5edab5000ffc15f6afab2008896fc1e2fbe8befa2fbeb707f55f7d16b7bfdbf7c6fbe2b0796ffecf543fe8f8ffcf7d2f1bfe2ef0dffb5247f12ccfb6ac6d7ad7a41f411eb17c5966b83fd7f4cbec56a001ff83ced5f16401112dfdefbdeffbdf31c1fd4ddf45ed27fedfbe2dc7fb4cbf4d5c1febfd659febdfd659febd93eab8f7f2e8ae4f571efffcc8bf2e739775a8fa7faf5e8e71ebd2db85f008954ef28feaaa3f92fdfcaa3f8c3c37fed891fd8247f4b93e843ec37fc3f7fa911fe017739810444771b00082f1c87f5dff7bef7bec707f596411fc0dfbbe8b34e11c1ec7f6c8c3ffb6461ffdb22fc7322fe8f7d1ef91efa9c1fd647462683c8e8bcac3cc803f9599f1cbb5b45ac7),(certified 231 0x44fdf50e3f5a91fc04a48d3647f575ddd6200112dd66c7f6291fec133fa04ec133fbcb63b2d8e04d1cd022020be551fdbd63faf58fe97af401f78d3647f59cfd0053b1880044b71009112f68c7f0129aefab4d91fd5d77d5880044b718a47fb08cfef248f67c75911f2d8f67a26dbe80d918ec233fbc9238af58dab22796c765b1c063b5ed160012235f2a8fedeb1fc4bd7a0086734d91fd673f400afbafab1000896e2012225f83a3df23df23df5383faaefe8b277f2dd7e164c7f097dd774149069b513f5dbd01bebbe2c040225bac98fec523f9e491ecf4cecf4c8ff2f248ff2f248fecf4c8fcc923855d83cae3fb7ac7f12fbb37d6bdeecdf4399269b513f5cdf5f0eb5bd05bfcc040225b808488978befa2fbf17df2dc1fd728e7c14b5fd17c7df4bef890e5ff8fbeda383fd6ce67d1c7bf91c7bf84727a38f7f6733e40c036d1c1feb6733faf5af42393d1c7bfb399f1a6698504889751d4ff55ddf577947f5531fd6847f12eafa0015b5df56140111dd4753fd7af5af4007aa9de51fd7947f25fbf94c7fa59e2ff71684fd8247f4babea5d9ed90e0f0976789d9cc280223b850488971b00082edc87edb75fa2fbeb707f5bafd023ebfa2cd3847)⟩)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k49 : CertifiedGoal eight := ⟨g49,(fork 0x4222017 ⟨(certified 35 0xdf1be37c4b8fcb12e6bff5ebd0b603a645803ffd7aab2784b9bc25cde12e23f2937f5659b85ff944c3ffca25fa3df29c1fd6ebf410bf17160def9bdf5ac8bf925d10ffe8f7c8f7d4e0feb534b96a3534deb200fe137ed4c5867),(fork 0x4220007 ⟨(certified 211 0x2afbe24e5fecfbe2fe19ee5fae5fa52d65caf548b7f299bf9010b6c2c337b9e7ffdac93893fff138a673ffa9f7f7a44fe9778bfd2de7b2bfe2583d00e85f7160e24e21ffd60f6cfa037ecef396449c060d001fffaff6587e2afa15272a89600ffc1270d94cc007fe0799f161a6ee2c800625b8870c8d633bfebb9fa83ef62d7f83e81ef641ba5ff83ef6222fc97f3d717ef7fb197fd94bf18e0fea5b2e2edef89397fabefd1d27068719803fff518d38190cc01fffac749c2cc6600ffff9efb3b70bff4abc5fedd469fdcd1fef58fe9767d59f4adc2ff9a53fca73053938b007ffe694ff27b36fe9ecdbf824e08cb36003ff4f623f4aa17d65da4f72cdb2e600fffe93b943b4c01fffacd1a714d19803fff25fbedac69c3489803fff1879f3ffd23a5f62dfff168fe4bb3eacfa56e17c149c5592801ff8d50bbe2db56e094cc01fffcc36e5ff7693852e33007ffe4bf7dddb85ffa59e2ff70a34ff168fe4bb3eacfa56e17fe90bf815271571c8d803ff23617dc5958008570a00086f6747fdbb8fe8e8ffcf7c58fb89ff0ef27432007ffedeb19faae8fe9727dd974785d673f0e7412ff06b182dcb935803ff12e32cd1e3a007fffc88669007fea9cdbfbf91aaffaa711fac76eeb2ece8ff6728947fe8e8ffcf7c96785ff21e4f7ffd25783a1007ffeaba3fa5c9f765d1f73f607e8d58e07ef233cb9fa212df5658500c077161c0ff871917f63effbdf31c1fd6abf406411fc16decb8b34e2f7c45cbfa8ecdff66c7fb51f0d64401fffd1b1ff14a7f9d931c584600fffc5de0e8c401fffb7ac67eab63fa59470231003ff19fa32c647ca384eff815ac0c1803ff19fa48e6f4727a69d369ebaecd8ff4247fa363fe091fc87672624801fff8bbce5ffedeb19faad8fe9655ac27e23172e6ad60dfcb56b01c66a007ff53f435ac0e9a801ffa393dfb6a47fd08b375d6221312dcb356b13febb56b06fe33f7e0d7928b64a2c67ef2fd1ab58dd5400fffe0d6646deaebb363fac8d38affe8d8ff8a53fce7173dff90f27bffe92bc1d0803fff55b1fd2f6616a5fa33f5e889fc67eeca2bca5fa3f5beaeb1a0100ae140301ddb90fc65b2bfe0bf7d17df5b83fac3208fe06ff75c5867),(certified 213 0x25f7d5847f5611fd64d9fd1064943e6ff43198400437d563fb8347f62d1fd2e068e00b42faeb5191fd7ec89fc00ee93bceda3845fff5bbd0ce847060007ffcbf452d375d6400312de91785ff5611fc493be7efff7bc9a66f2698018da768bb289b7ed2f0e04bc3829b76d16811312df558fee0d1ff168fe4b81a3802d0beead4647f5fb227f003babeeaef3b68e117ffd6ef433a11c18001fff2fd14b4ddd59000c4b7e0e998e0ff5ed9abc561c6dad7f103ddd75a6f8feaefabac402603b9631c8ffaf6516eedcfddb943da3200ffc3a5657c18e0fee939eee6ac3770bfebd945bbb73f40ee37fba267be9ab090990efc1e2fbfb6cbf22fbeb707f55fd716b7be4c5b9bfd60f46fa0f45b8bc76311bd9a60eb06ffebd94580df76faae0c000ffc7631974ddc58880c4b70c6dd850800fffd7d28bfe65bb16bf974acaf8d72cd4803ff1b7652e6dac01ff8c4f77316592e337fafa5160f40f407bd8696ff0a9efa62c422641bfbdfec65fbdef98e0fea6fae2f693ff6fdfda4ff49d9bfcaba3fe6b63ffd2a3feab63ff70e8fec5a3fa5c9f6a7a130a007fe6c1b57fab3b35fe9a726b96646401ffab93cdd362a1977388ffd7ac8b01fb53ac0c9200ffd5c9f738c3fc40efbaebc5a3f97770bff6747f53efe951fc65e56fff7379cfd9bc7f4b93eb919e50e565c07ef5223c2f33ee46790d6eebac680402b8100c4b72ce71fac67e9a69e04a92001ffedf7f513f871dfd5d77ac7f2de6b1cfff5747f25fbf9547fd3e3fb81c7f62d1fd2e4fae4678cfd0b718fa911e07868c003ff7233c99b7d5d63402015c042603bf432fc8cecbf9ef7d8e0feb23a3025efae2cd3847)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k50 : CertifiedGoal eight := ⟨g50,(fork 0x4020007 ⟨(fork 0x4220007 ⟨(certified 15 0x37be25c7ea533dffa871bfd390fc8d689ffcef91efa9c1fd6ebf530e0efebb8b),(fork 0x4200007 ⟨(certified 299 0x3fb6eb65bad685397da7589f90c7bf7c5871cdfeb73ee52ae0c8e4f5494e09a31b007fe4f438e087fc03fa5a6af98b0cddcceffadcfb94ab1bdbf4ad73233fe43f4ad73233fe6ee676ffdb55981ebe62fcfbfe7df79f7cf707f591f49e8a71e3d63d103f1ae774fdfe9fbf55c7e19cb0e5ff788fe84b73eed3af69d6e7d21fab6298e3439721fa447e3f3eff9f7fcfbfe7df3dc1fd635690fd068739f87766e62c7bf7c39d197f0cc719bfd716a660f5160e60f62d4c3caf63233fe638c41fe27bddcc5f9f7fcfbef3ef9ee0feb07ae7d19faa30e19fa245bb98b2cf61dd3f7e068fe2ae5fdf54e35aba9c654397227eaa7078cd24fcfbfe7df79f7cf707f5a756aa7186e67c36b063dfbf0647f4cb6e6ff59731c191d13f4b6e2f7fc03fa31fb34d6b831fff5cea71c191c753843fe7538bc2f04fe5ab8cb5cccffcea707983a66e2c444625b96669cdfeb5b16a637f2516716cdf2eb7183a7013ffb4ab257f9964739801fff5ce731831a703f32e612a400ffde7e913f48e7316232801ffbcfd343ccdc584048897f3eff9f7de7df3dc1fd64f78fa4f463d0cb19ae71efdfe9fbe39c7e1b647fde23fa12eafab62924ca44fdd9458a124fcfbfe7df79f7cf707f5adabe86539f0b3898f7ef873d8fc3074e5fd7b49fbb32dc74bf4badc60e9c19ffb49c80fe618cd384ffd653f513f41d38bd63712fe89fb14c789fa42fb9b8b3cfe7dff3efbcfbe7b83faae320f79c400023bed27fedfbfb49ff6a11fe0eae0ff59dcaaffab8f7f2b8f7f0ae4f571efe39c2f91b00c1d5c1feb3b955fffd759fbf5d67e15c9eae3dfc7385f24669850844770d62e3247ffae4d1cdf7d58b8c0c4a007fe178758b8c0c4a007ffa69cae4f58b8c0c4a007fff7d41e298ddec7ffc547fe5ec7fee951fdac47f4b93e8325c600ff49c39866b86fc66b83c7fa861410005d68aa7eb934737df4b7e869c65cb7ea8fd075c9cc5c803ff51fbf7d2f761e6f1ff2f8ff98c7fa8783ff6a8ff4c3c5fee211fdac47f4b93e8ee0a9007fe147e84f33e77054803ff226ddd75850400170a1088ee1210215d5547f5a8799779f403f456dc87e3cfa31d63c4e3faca8fea7dfd2a3fd2ef17fb9bc65febc63fa5c9f47f5223fc0d714d200ffc5eb5df561410005d57d3fd7af5af4adb85f006f54f138fec2a3feaf37ff4a8ffbc53fd09727d5233db9ac1ffd488ff148cf1ab39850400170a1088ee3600105e390ffb217e7bdf6383facb208fe06fdddc59a7),(certified 151 0x25f7cda383fd68e35fd30e12e936cbd933ffd7f8cb6338fff195e05ecd84803fff673e40e99aeb101088eeda383fd68e35fd30e12eafbab6cbd933ffd7f8cb6338fff195e05ecd84803fff673e40e99bab101088efc1ef58fe2d0f3fbbbe380a413b43cfeeef8fa74769d1c358e6810131df578fe84b65fbaf401fbc659ce3f5b2fda1fa3f513f83aec641db31c1febdb5efedc8c6167afaebc463fe1d1fdab47fb43cfef111d0fd39772e039827b5c7f7378fecde3fa5c471de7d45f37d5c6308be6f8c36e6bacbb9c15ffeba638e9ff045eeebac83880844773ce16939fde8f1ef08f74c7d3a3de0999a7e835c63b6bcfef478ede8f3ddd33d3a3b4e8e0c16bda2c004221beaf1fd096cbf75e8020ce659ce3f5b2fda1fa1fa89fc1dfbafab20e98c723feba31ccb8cfad3f4231cc4f831c71ffb1cc6447af9abc4e3f9ab47fb49cfeccfb7b874e5dcbe131de7d6ead384da400ffc025e11ed71fdcde3f896669c6ab4e0f334e0ff3ea2f9be2b4e5c45f37c98b733565dce0afff5d31c74ff822f7775641c404223b9e7e0f17df8bef917df5b83faafbb8b)⟩)⟩),(fork 0x4200007 ⟨(certified 175 0xf93da8971b0fda86b08cc7df63efc2fdfbaa3f99ac7f9cbcfef438f7547d407307108f4d8fee2d1fc4bda6bf4d7eedda6bf4224235d31fd9ac7fbef0e32fef488ed40733fd2910affd2297e3488e0f990f4d8fee2d1fc4bda6bf4d7eedda6bf66fa49fb37d1b7f180844817dbefedf7f6fbfb7df35c1fd66bf76a4fd542c8e761cc7df63ef8c71fae98feae4e3fc5a3f8966f6a0efd08a418b9e3fe2d1fc4b37b57be81dfaf7d0f649c87dbefedf7db7df35c1fd7537ac3f42733e1acc331f7d8fbece1fef08ff74c7f57271fe2d1fc4b1dfa04641ae98fecd63fdf79b97f774d3f48a7e914fba69e00a760f538fee2d1fc4b558daf43bf55630e64990844477dbefedf7db7df35c1fd772e7c148c779c400023bf1f7d2fbf92ebf14e3f275c2ffad1c7bf91c7bfec9b57f11c9e8e3dfc3b403275c2ffafb1d67eec759f9afd11c9f51c072b200ffc454d3120888ee9ba9febed94d59200ffc01c6eefab0ddcd86200fffd7af5af7b653564803ff009f54c482223b8d8004176e43f8bef82fdf45f7d6e0feb75fa047d7dc59a7),(certified 151 0x113f7c6fc4fdf5a91fd6747fbd63faf58fe9491da91fecd8fec523fd8767f409d8767f796c765b1c09a39a8444c77cba3fb7ac7f12f5eb5e8d7a135e3300888eeb523fb148fe63e1fde5f1c0168279547f6f58febd63fa532766c7fb363fb148ff5879fde5f37dbb38c05b04f2a8fedeb1fd7747f4be76798fa39d9e1a5b9aeb4008996e1000215ed18fe59d1fef58fe2535df563148ff5919fdd911f2d8f6447003a8c79747f6f58fe25ebd6bd0d7a13e73300888ee3148ff5919fdd911cb2238cbe3803e8479547f6f58fe25d75b0cfe867800d2d6cd5da31fcc523fd6467f75d37671d911c65f05fc014a11e551fdbd63f8975d6c33fa19e73b3cc7d39d9e30db99ab4008996e1000215f83a3df47be23df5383fab33)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k48 : CertifiedGoal eight := ⟨g48,block_compact (ts:=decode 1 0x4022017) (out:=[g49,g50]) (by decide +kernel) ⟨k49.valid,k50.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k51 : CertifiedGoal eight := ⟨g51,(fork 0x4020007 ⟨(fork 0x4220007 ⟨(certified 239 0x2f7c45cbf95f7c32a5ca9ffebe76780c7d2a5cb333a801ffae59bf8edab6c2d311710ffeb35fa22e417fc0c7d98874c71fd7cecf018fa5cb37f0fb76d858cce70effe8787fbb913f56783fca787f425f3b3c031f4b966fe1fdadb0b6cc707faf9d9e031f76d8dfeb966fe2b7adb0b200088ee400110dd35a67eb35fa025ccea88ff77b67f7447f25fbfa3c7fd2e3fb8b47f12ff4d60158c6d918737faea718f6ddceff81b7afb8ba4f11c43c5f7f6d57e43f7c5b83facd7e82158be2d3be22e5fc5efd5997f6d4b9affd6a5cdbfb8d29fe543829c9c5803ffe34a7f94b9b7f52e6dfca5c47e6cef3b1e3fd111fe878ffcf7f298fe43c5fedd31fd7ac7f4babe8e34a7f85b84e5385803ffe34a7fbf6d5cff9fb69bf2e6e18100403751d1fd5777c5dcf1fee78ff53c7f25fbe2f73803ffc61e7cfff4da2f2fe25d5f40016906040100dd4747f5f4a17f003bccee78ff73c7fa9e3f92fdfd263feab63ff7098fe25d5f474a17f005b18c080201b958008570a00086edc87e67697f59fbf17df2dc1fd6ebf408de2f8b34e37c41cbfa8ccdfed9b83fd66e4f24fd26e161007fe93f46e4f372788086756c7f54f1fef3b1ffe1079fe2763ff6c78feb523fa5e43ac24fd0b71658801ffa4fd76526fc202a181044037073707fafad0bf86e4f1b93fad59fe6e4f3727879a26b33834c9003fff3bc3fd9cbb07fff3df4bc6ff8bbc37fed551fef58ff7547f4b28e17dd685fc0ae171dcd003ffeb567f8ae3f7fc286d7795810048774db1fd7b0e88ff0024ddf75763c7f50f1ff14b1ffe5079fe6963ff6e78fe25e43ac6c3a23fc00e2d7dd5810440372b1010ae1410105d390ff2157ecf7c8f7d4e0feb75fa047f57c5867),(fork 0x4200007 ⟨(certified 182 0x277c31997f4d699fac0fa74b2c116faf8b7e068e27d0decba068e234936cd2e6ff5ec32cb38c2decbf6c209ff0b3fcff3d6751699facd7e8d7e821e663568ff7d6e227e9ff78847e6e333918f884712a49acc3c83ceffbe423ee239ee2391ff214fe6212fdc4756ffd8e9fcc476e8398c7c8691f6b8fee6f1fc4b35fa35fa04518c1cd2e6ff5c5a39a2d1cf6e1ceff84af5f717f9eb3a868feb57ae867fc33c7b27043db3716fabd7433fe19e1ec9c112c1a64d2e13ff5abd7433fe19e3d93934b835875003ff0fbe66e2c806241b900c48170910086e79e2fbfb0ebf45f7cb707f5127c7df4beff1f7e93337fb68e0ff5d5f51c7bff632d1c7bf84727a38f7f1b9989ff2620183a383fd68e3dffe50bfa4fd65f48e4f471efe1da198cd6c7ffa4c7fd56c7fee131fd8b47f4babe9f285fecc630abfea9c63531c37e0fd50c082201b8484085755d4ff55ddf5789c7f5931ff4f8ffa4c7fa5de2ff4da4f2feb9e3fa5d5f400062d77d58104403755d4ff52a789c7f61f1ff099bff75c7f12eafad96580d9658719cc082201b8d08043751d4ff5fca17fe95be0063bbeeaef28feaa63fe6b63ffd263feab63ff7098fec3a3fa5d5f4f942ffd2b7c0102d7dd581044037090810ae3600105db90fc17ef917df5b83fac3208fe06ff99a7),(certified 219 0x227ef933707fad398a69007fe4e629a401ff8371afe1df49a66e0ff5a7314d200ffc9cc534803ff06e35fc3beafbabe0e28d3bd63f99ac7fb68cfe813b43cfeeef635dec609e39a0404c77d563fa129e34cd7057ffafb129fe06fb1b4764e28331ab47fb43cfee2d8e02904f768fe84a50d562a1febca637f81bf5f5d6d1d93a8e8feab4d86c7f6ad1feda33fbc423ee31c3716cc07d04f6a8fee6f1fd9bc7f4a666bad3b5c368803fff5fe5235a9007fe0d3ccd75900c48372018902e002010dcf38a54c66b1fed9f3fbc3e3ee11c6e0e9b0f8e13649da467f7b7c7bbd8ce9fa0388c6322000df558fe84a9cd335c15ffebec4a7f81bf75f56d1d938abbeeac6ad1feea33fbcc23f231c7231d984709524ee233fbe423c5b1e2d9bfc853f908f16c7e429f46c7b45b30544231900102fbb47f42535f756ab150ff5e531bfc0dfafbab68ec9d4747f55b37563568ff7119fde7109f371878e6e3333884c2dc93ba9cfef9884f716cf716c5fe6212fe423c5b1dcc4237f46c78b613f819108c640040bed51fdcde3f894ccdd5a76b86d1007ffebfca46b5200ffc1a799bab2018906e4031205c004021b9e7e0e8f7f2957e23df5383faafaf8b)⟩)⟩),(certified 113 0xefdf2ef8731f8a00c51a6401010dd11c7f5edaaefdaccf02cfd102298400085715777d58a54c802021ba238feb05fac767ebb3f6d577ed66782cfd1c776cd584000857e0ee7df73ef8e7df4b83faaeef8b35f7dafbe5cc7e92913f5e3aaa7f2deb0fd0e3777c5a4a44fd78eaa9fc2deb0fd0eb7d7c5c876cac65fd60bf467ec1adfd767966666ff4db178d755917f0c200042ba3df47be47be5383fac67e82120cdefc4fdfa763f37be99b83fd62f4dc7bfedb2cdc7bf8cfd0dc9e6e3dff215d0ff94700d26d3fd62f46c315ff0c85743fe26eeefab0d9c0efffac5e8d862bfe190ae87fc4daa6041010dc6c0020ba721fe52aff3be47bea707f5bafd023ebbe2cd3847)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k47 : CertifiedGoal eight := ⟨g47,block_compact (ts:=decode 1 0x4002017) (out:=[g48,g51]) (by decide +kernel) ⟨k48.valid,k51.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k45 : CertifiedGoal eight := ⟨g45,block_compact (ts:=decode 1 0x4002237) (out:=[g46,g47]) (by decide +kernel) ⟨k46.valid,k47.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k54 : CertifiedGoal eight := ⟨g54,(fork 0x4222017 ⟨(certified 47 0xbbe5df5d8fc438fd310e6bff58872a8803ff021cde087378439bc21c47e43efaecb4471fd7b4eb2b8df510e5b7fc653a33fcae37c4388fc94df35961da1c0ffac9b82fc9b82fc21c47e256feacb0b0088ee040111dc9c2ff3ba43ff73ef89707f5bafd0237e2b2c0f7cb7d6fac645fc90e887ff73ef9cfbe9707f5e0fd06401fc0b3ed565867),(fork 0x4220007 ⟨(certified 279 0xbdf2bef88b97fa4ce42fff1d3384ffc320f2bffcf7cd1d38cdf707800ce318bbcadffe91c7995ff5eb1fd2ee59bf801d85df16d88b887ff58bdb966fe0afa06babbe2ef3d3b2e39ffe998b89ffb3d133ffe7bf9c1e7f4abc5fe91c7995ff5eb1fd2d27e80290bee2db11710ffeb17a24fd0afa05decef3a672c8c39bfd7b6b5fc36dd2dfe077fccb118709ffaff5d1edbebf6ddb9c8c6801ffbf5d19fe08c390dffdbe8b5f737169918737fad27e9fb6e86b5003ff049f7d716400312dd33c5f7f6d57f17df16e0fea5b2b2d3be9df67bf56570aeac9803fffb491970ecb4d001fffac9a2e0aac6800fffe1efb7a2e7bffa51e2ff48dbccaffda91fec58fe9657d15f4a9c2fa7336fe4e66dfc9ccdbfa7336fea2e08c5003ff4e623f39a17765ddd1706cc6600fffed2465c3b14d001fffee8b9effe1efb3a70bff4a3c5fed9259fda91fed48fe9657d15f4a9c2f9afd1afd762a2ffb1517ea2e08c5003ff4e623f33a17d6585800437ab63f8b6708da600fffe6d8ff0f7f38b8ff15b1ffb6a427ea3a3fa5d5f72191e0c3801fe29736fe52e6dfc52e23f252dd765d9b1fe888ff46c7fc223f9b98e2bff17795bffdbd633f5eb1fd2eafb90c8f061c00ff08b8c12a007feec845f8a5c47e555bbacbb363f959ce1219003fffa363ff3df259e17fd2f060007ffedeb4ff5eb1fd2eafb90c8f69a734d3bb2117e29711f8f16fab2c080625b8580043717b03fe1e917fdb65f8b707f5e9f45208fe0537b2b2cd38df1bf13f7e8ccdff56c7fab63fcd91feed8ff7ab67f4a3c5feda909fa8d8fe9790eba3d84c2801ff86e3dfceca671d65c803ff37278a58d232ec71fae17ef5a27f05134ecd8ff66c7fa323fe1b1ff083cff2e8fedeb19faad8fe9790eb03219eee1a3000ffc15af18d008057010980ef6647f5191ff14b1ffa7a6870621803fffcd2c7fedd91fd7ac7f4bc8758c7b0985003ff127e88631823aac01fffe5307f37278a625432cce5fd753f427d13e82cdf75d77647f5591fcae6873a3fffa7c7f6d08fec5a3fa5e43ac153f7219e07868c003ff066b775d63402015c042603b976388ffd693f449fa3727f5ac3fc26efeaebb323fd1d1fe8c8ff8747fc20f3f355e0c1007ffe92bc1d0803fff5eb1fd2f21d624fd127ee433ddccf82d5beaeb1a0100ae040312dc2c4021ba721f8ca657fc5ef91efa9c1fd6a411fc06bf7565867),(certified 291 0x227efd1d1fe8e8ff47c7f6fb8fdbee3f5eb1fd282eeeb4d71fd557775de7a3e6ffa8f8fe3c8e9e006641d61e7f791d3c00cc632080002f9a47f6e58febd63fa505f5d69ae3faa93bce401010df27efd9f05ffcef0fedccb97f6e65cbf897b7d2a1cfb6fa18c2edab0712e6ff5c5f4a873e6f417eaedabbcf93f7e888fe7787fc223f989e30ebfe00a2d3b458bbca48803fff4b75ccaff897b7d150e7db7d0ca17cd58389737fae2fa2a1cf89703da3200ffc2d683bcf29ee3a65b83fd794b5fc652d7f0cbb1b65b83fd7d9493d59007fe0eca49eac803ff1bbddd75876b88ffd7f9486a401ff85fefabac802625b900404372c5b91ff5e5421ed19007fea873e2dc2eff86aea698b723febca843da3200ffc5439f0b7134f56801ff887f773561957153ffebf84958007fe45b818d5003ff0c5efa6ac442627bca7b8e8f7f2957e8f7c8f7d4e0feabfab2dc7df4befa68e0ff58cc6043576c5a68e0ff5a4fd24fd0cc60c357cc5984404372cc707faf6d6bfb6d6bf831f75b16998e0ff58c700f587200ffcfdb569db200ffc63807ac39007fe2b3ddcc5a66383fd66bf46bf7f6d27b3200ffc2afbe98b3089896e611010de2fbfb6abf8bef8b707f537d597c7df71f7e93337fd9d1fe8e8ff46c7fc3a3fe131fc5de72fff6f58cfd5747f4babed8e131200ffc471efe11c9e9a3852351f1fd469ddd1ff6ce3fab63f92fdfca63f8c3c0efffa4cf087ffb0e8fe9757d0002f78c680402b8500c077bb63faad8ff9ad8fff498ffaad8ffdc363fb168fe9757d1c70989007fe12c91848e95800ffc4b3309f91c9e9a5cd435611fd603f4014df75d786c7fb363fd9b1ff578ffa4c7fde23fb7647f12eafa001fa0135bbaeb1a0100ae140301dcdd70bfeb49facbe91c9ff894ff095bfabaeed8ff339c7f56c7f25fbfa1c7f53c9fee071fd8b47f4babe893f493f41c7064b200ffc196df5758d0080571109896f21f5d57e46665fe2fbe0bf7e2fbeb707f59b46023efab2cd3847)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k55 : CertifiedGoal eight := ⟨g55,(fork 0x4020007 ⟨(certified 295 0x113f7db3707facdc6bf961c25d5ddd6d9b83fd74dc6c8c803ff2c387fa4c802021bb625cdfeb8be950e7c4b81ed19007fe587197576d5b625cdfeb8be8a873f44b8d9a3400ffcb0e3468394f71db2dc1febca5effcbf427f5ddd6bba3fb358ff6d79fd0276d79fd0e64101005f4a8fee2d1fc4a78cbb5c7ebfc4e047b19070010806e592dc8ffaf2fa03b2971fe0cfd6d758635c8ffaf2fa0035c1e0afdcd758c1048172008086e98b723febd3e8a873e2dc71fff088f157d76d5ddf1feee8fecd63f9e9f5a6c7ba238f86580931cf4a8fee2d1fc4bd3e85439f04d7ccb2ae47fd655c1e05ba980840077091080ee585b877ff5ee1ac1b42dc268a007fe143d6cd5862b9d7ff5ee1ac670e1dc13f8ae2bf0abee66ac608240bca7b8e8f7d1efa3df23df5383faafbacb71f7d2fbe9a383fd68e35fe6fa09b576c5a68e0ff59afd1afd28e2b8f6401ffcdf431eaf98b3088086e998e0ff5edaf7fe5fa0a3d76c5de11feee8fecd63fd61e7f439ea51fdc5a3fb098fe9509b66383fd7b7d010f75b1641c004201b9631c8ffaf64d635faabed5f4638e3fcd7e869f5b31658c723febd9358d7e8f973e67079afd0b5ee662ca48240b984404378befc5f7e2fbe2dc1fd4ddd65f1f7dc7dfc9747f83a383fd68e3dfc8e3dfc2393d1c7bf85c806aba3fdc71ff2e8ff94c7f1879cbffdc5a53f59d1fd2eafa0531c37f4c70788948c282000b83a383fd68e4f471efe0aa69ddd1fcbd29caffd531fc97efe531ff57a7fb61c7f12eafa0038e5a99007fe11ef1850400171a10806ea0e3fd871ff038ff84c7f1779cbffdbd633f5531fd2f4d3bb65797d24fd2c632cc1a007fe4727cd23ec9d931fecd4c5ffa263ff3dfc263fd2af17fb7ac67ebd63fa5e9a776caf2fbd2b7cfc73e4727f4adf1f2dcd759490481790edc87fb6ebf8bef82fdf8befadc1fd619047f01cf7759669c23adf5be3bf7e92cf7febb1bfcb90fc8c689ffddfbe73efa5c1fd6ebf4b0e07bf5d65ac7),(certified 150 0x177c77efd1b1fca0e3f84a48d461a7eb4a3f924ef9bfd0264d3eb97f79d67405a3998444017ba63fb59c7f54d1fd29e364f43c7f2838fe12f2fb2ee7c1160350d1fd6947f3bb23d0f1cce82fdce812639dd31fdace3f8979d32fb2ee7f3a1adf3fcf71dcfbee7df73ef9cfbe9707f55e637bed7df89fbf46c7fa363fa881cfeb38fe258cfd0128268e763f5a51fe80f3fa1cef08fed671fd3447f4b19fa02584d93a3df47be8f7c5383fae3a02ee19bdf1bdf12e3f171c2ffacdc7bf8dc7bfe5f437279b8f7f0d100c5c70bfebcbe86e4f26e06a401ff84f9a6041100dd390fd1efe77f3be8f7d4e0feb75fa025ebeb2cd3847)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k53 : CertifiedGoal eight := ⟨g53,block_compact (ts:=decode 1 0x4022017) (out:=[g54,g55]) (by decide +kernel) ⟨k54.valid,k55.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k56 : CertifiedGoal eight := ⟨g56,(fork 0x4020007 ⟨(fork 0x4220007 ⟨(certified 197 0x37defbe20e5fd310710ffeba866fe041c82ff81e6aef8b4c41c43ffae8c3820e417fc0cfd9a6749489faea19bf801ddddf1743c7fb323fd8f1ff9efd9567f6ce1d3d972e6d9cb8008f20f318fedeb1fc4beca45f80104836c8f66ff5fe257f194ce77fc0f3d77c5d2788e92913f5d187005399d0f1fecc8ff63c7fe7bf9347fcc63fb7ac7f5eb1fd2e8c380158c6d91ecdfeba30e65339dff033f5f71749e23a6747bf948bf47be29c1fd61c147fc0ed62ecb6befb5f7d438feaacbfb6a1cd7feb50e6dfca1cdbf9439b7f28736fea1cdbf94388fc9fcc75347f26ae27fea68ff0f7eee622affe2b4ff6838fe258bd1d94ae7fdd94ae7fdd94ae7fceca4df9133cc080201bb6a1cd7febdb745f867e867eb6dd17fb6e8bf28711f90dbcea68ff33c7fa9a3fc3dfc223fe2763ff6c88feb523fa58bd033f433f45705f9d949bf182e1810040370b00086e9c87e66697fca45f8a707f5bafd012bc5d9669cbbe5df1dfbf4566ff6c9c1feb272789c9e3637c9c9e4e4f0b500e8c8ff4647f23c3fd991fed464fe9378bfdacdf3f4d91fd2c6d8c6dcab9ff1b1bfb729bf061a46041100ddb2707fac9c7bfa8c3a8c3b637c9c9e4e3dfc39433a1a3fa868ff6958ffc1ed8fef2b1ffb5347f5671fd2c6d8c518751876c6fedca6fc17ea1810440370b10086e5c87f6e8bf1be73efa5c1fd6ebf404bf5765867),(certified 290 0x3bf7db2707fac9c6bf819d5ddd6d9383fd749c27ab200ffc1ae932008086ed88737fad1e92ee7c4381ed19007fe15f576d5b621cdfeb47a25dcf88703da3200ffc2c68394f71c5006bc23faed8ff8b47f12923516987faee58dfe06fd7775b4764e9163fafad1a3f81c8cf0ce718408001714198c523f932fee5fdfe270128279a47f4252869ad30ff5dcb1bfc0dfafaeb68ec9c802021ba678feb9773e02d58d79c7f5da79fe2d1fc4bfb94748c803ff037c060e29c8ffae0b8afe29c1e0bfd76d5d07fce9163fad9e8b6b2d0a007fe25dcfbb1137e376531910006e91e3fad9e89773e049e4d6947f6291fc997f72feece1cbc00f423ca63fb7ac7f12d9e8eb94748c803ff045b5f356d8a723feb67a3ed2bf8a72e7f843f5f35741ff3ca7b8ee7dfb945fb9f7ce7df4b83faafaecb1bdf89fbe31597f4dd1fd551af08febb63fe2d1fd86c7f4a04d462a1febca637f80e7aed8b68ec9d25167ebec468fe1c8cf065b6b62c204000ba4a8feb19fa19fa045bbe62c6291fea0f3fbe835802d08f348fe84b19fa19fa0238e6d96e0ff5d1875187ca637f81dfaf98b68ec9cc22021ba3df5b63f47be29c1fd4dd7659bdf1bdfa4acdfed9b83fd66e4fb3279b93c1b93cdc9e16a01a6d8febb63fdd11fc59e72fff6d484fd46c7f4b17a5993fb295cff8eca4df82e5230208806ed9b83fd66e4fb3279df477d1b93cdc9e18a198bcec7ff8447fc4ec7fed911fd6a47f4b17a5993e8c3bb0d6eca4df82e5430208806f21d390ff3be8f7f3be8f7d4e0feb5208fe035eebb2cd3847)⟩),(certified 65 0x15f0d63f1401bd93fad358efc47d1df4eccf83a29563b8fb7f6fedf6df4383faa632df27be5ac7e33efad27e8096a373efb9f7dcfbe25c1fd7b051ff0373cd6f96fadf7d4a3fd6349c7bf9993c9c7bfa4fd09c9e4e3dfedd1d0ff93f00cb90fee517e47df23efb9f7d2e0feb75fa025ebbb2cd3847)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k52 : CertifiedGoal eight := ⟨g52,block_compact (ts:=decode 1 0x4002017) (out:=[g53,g56]) (by decide +kernel) ⟨k53.valid,k56.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k44 : CertifiedGoal eight := ⟨g44,block_compact (ts:=decode 1 0x4000217) (out:=[g45,g52]) (by decide +kernel) ⟨k45.valid,k52.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k59 : CertifiedGoal eight := ⟨g59,(fork 0x4022237 ⟨(certified 127 0x37bf70cffb867fa0fdfca15fa3dfc14fe8f7d4e0feb990e187ecc08734803ff0a5bb6a2ca1c7f6eac3ffb755fdbaafc9b303fe4d981ff47be8f7ca707f597417e3683cc3f4cccf89b6b6a2c060444b829c7f92ec3ffc975f84fdf8befc5f7d17df5b83fafc7e957e81c203feabf44ddb751616e3f1a1cbfed3b0ffd5c0ffec957ffbdfec75ffbdf31c1fd4ddd459b90affda85fed42fd538b7fe0c1c21a600ffffa1dc1fffef7fdefb1c1fd74c4b1b69711fa23f4b2168a007fe6745e42f99a8b1188006e2310005c5a632fff5a643ff1b83fd4380ff86cc1921803fff9a617fd1efa3df5383fac8e8cb41e4745e548251600ffc65ed3516231100dc422201b96fadf5beb7dafbee7df73efb9f7c9707f58746012b6d51600e603fe1cc07fcd1d35ffb9f7dcfbe9707f58c803f833f9aa2d2388444477),(fork 0x4022017 ⟨(certified 214 0x6f7cdef9bdfa763f41fbe4ec95ff2b5227fc8f7d4e0febd90ed3e9b0ade8c803ff3b33e326b6e8b25f7c538fcafbe9a383fd7db08a9007ff928b12e60c711600fff25162393d1c6bff642cc4dfd5d62f38ff87227f4a3c7e93ee0cd2400fffd6a47f4bd9847bb6117e03e83b3039cc3007ffd2b7c03e9356fa6ac8e2020b84fdf5d2cbfc5f7edefc5f7d6e0febaa028b007fe0b77774585b8fc5b8ff6995feb2a3faccdbb1bd965001fffdd31fc4b596cbeba2ffa56a3980c1803ff51cc060c01ffff4ae8e613ae9a801ff81f488f60622c01ffd1cc0c8400ffd5bfc6b2a3fb148ff9247fa55e3f6e48fe25acb65f5d17b48b6d22f5e8ab6fa62c062282bf64abffb255ffef7fdef98e0feb6c381d6bba2f453f868729ffad0e5ff69d7fb1597f161c45fffb6cc1fffef7fdefb1c1fd75746aba2f04d2f5745e26fa6e8b1188006e2310005d63829c7fc7dfc975fcc965fd17df45f7d6e0febf1fa55fa291aafd0f76d74585b8fc6872ffb49fd316e6ff5fed2d3fff512ffed2d3fff512fbb99f0dd80e18c5803ff2d7e8b7179bb9f2b2ed28ff6547f6291ff2f8ff93c7f6ef8ff7ac7f25f3adf3b99f09ec31ffdd6f9f4e97c72b7d316002010dfb255feec75ffbdf31c1fd4dd7459b90aff59fbfb50bf989613ff065c45fffd0ee0ffff7bfef7d8e0feb33a308fd0469df33a2f137cd74588c400371188002e6f7c4b8fe27ef933707faf6e167edb859f95ccf8dcc7e1b93cdc7bfc5f495cf95d74447f5651fd6447f15788ffd33ce7cfff55b1fd2f216f8b7a47101ff16f44db7d356144110ddb180ff8b994fff6590ffd1efa3df5383fac4823f831faba2c462201b88444037),(fork 0x4020007 ⟨(certified 292 0xdefc4fdf37be99b83fd7b70917ff5eedc245ffd7bb908659007fe2b460c7123001ff86e4f371afe52e73f41b3e5759e7efafb1cfebd18e17f5e937d42fd17ea9a888feb0e385f2a7edce4fa9fa1dc17e69fa3a7a3ba23fdd11fd9ac7f25e647ffc61e7cfff71684474401fffe2d1fc9790eb1232e47cfc44fe9be82cdbbbab218888eea363faf5e9af49be8156febabba23fdeb1fd9ac7fd223fa9e4ff7088ff8b47f25e43ac321d69bea6fa21dbebab218888ee0500215c8a2201b8940041741fbe46b25ff2851fe47bea707f584f9be833aefa2c97df14e3fcefa629cdfebec459fbb2567e229c4c4801ffbb1121fe47278a71dff64acfcc7886a223fad465c8f9a7ea0c450fdb7d119d8c9ff1a7e919e8c66b1fd4f1bfe30f0dffb8b421fec423fa5ecc2cab3b2df9b7db9c81fe05eb77756431111dc1d1c1feb3dfa32565bf2393c206febab19ac7fd223fd2cf1fb8447f5911fd2f66160d984bf73903fc0996faeac862223b84c808570090806eb2565ff6197f17dfb7bf17df5b83fac9a4b815dd7d170bf7c4dc73ff89b8e7ffa6e33ff16da71a6b17d0fd1b93e9e8016ab3305aaf8feb8269fe7df3ed3d14f62fa782e766e0b1000896f65c7fb2e3fd971ff298fe12e298e9ac5e9ac5f14c71358bc26b17879adcd16abe3fafcfa8be9e025eddd16200112dc43edf7ff695ffb7df1ae0feb3727800c50be8b42fdfeb5bfee3f7d7547f66b1ff2b8fe30f3cbffe90ece47fc4bfb958ce0f01cac14a007fe0b524f148ff8547f59a69c512600ffff2e9bff94c7f2599a718329cbdee1c4b4e6d7fc4b4e5231400ffc07d96862c01ffa8fa6fe336151fdab47fda63fd2ef1fb94c7f12fee563ee52f8395829400ffc17edf5c584c808570090806ffb2aff23bb29ffedf7f6fbe6b83fa9abe8b00fb49ffb7eff6fdfda657fa62dcdfebfda432200ffdfb4864401ffbf5167efda59f8b71dffea243fcae4f16e3bffda59fa159cbcad659cd7fe8787f5dadc73ffd986dcab1d2600fffced6dca48c801fffe151fe60788ffd2cab70862007fe17dfea6d23200fffa7edadc22ff8b6e0646401ff8d3f42db81919007fe8d5b9b2b55f1fd716c745b1c45537f5915e054cf975789c7f5951fd4fbfbbc7f5bcc7fee551fd97c7f4b93e875217fbdc81fe047b7d756042111dc608042b84904037e645fb8fdfe6461ffbdefb1c1fd64d1810f57d16231000dc462000bac7),(certified 230 0x1bdf1072fe20e5fcdefecab97f3bc3fd1a89fe2b1ff248ff9b47f425b3870016b5b617b5707f9de1fe8d44fee49bff7ac7f12d9c38d7ad7ad7a0dedcd858005091717dbf4027ebd82c5f6fd002beed82c00288aba6f8febedfaed7479dae8fed75bb5d1e327b660b0009222e200102dc323ae6efff3bc3fd511fc97ef94f0fe84a18ea88fed83c7f5447fc123fe2d1fc4ab8c402444bd111fed4445ffa223fdc91fc25ebd0042df5c58804085715d7b458aeeda2c00288ab8b63e98fa077df345800491171000896e21d1ef91ef8a707f505fd1637be20e5fc0e6e0ff5ab99f371afe3b183de9a801ff8dc9e6e35fd5ccf9430cc1cdc1feb5733e29ac261803ff0ec60f7a6a007fe37279b8d7f5733e5e6fbaeb1189112ed9b83fd6ae67f5eb5e8dc9e6e35fd5ccf8cfbfabac4a2042ba6d8febec73e0217e855bbbead36c7f5f639fd7ad7a10bf43eaa62312225d5747f55df7578847fc5a3fb568ffb447fdda3facde3f92c5e817a0396beeac460223baae8feba9fa000c6fbbab60f1fdab47fd223fee31fdcc23f8962f402f403f6eeeac460223b88c4889751d1fd7af5af400eefebab5eb1fd9ac7f29e1fd0962f40707078bd01adbebab118088ee2510215c4a0201b8940041741fbf942bf3664dfe47bea707f5d0b1fe06357f45807)⟩)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k60 : CertifiedGoal eight := ⟨g60,(fork 0x4002017 ⟨(fork 0x4022017 ⟨(certified 169 0x37be12e3fa763f41fbe4ec9afff2857e47bea707f5934972c919349bf4fbb0ade8c803ff3b33e45eb698b25f7f8fbe37653ff2c6958588800fffd7695948400ffc67e8cb191fc9458d988e18c5803ffc9458cfdd945a393c2b58183007fe3465d2cdbd5d613f7f6b0bfadefc5f7d6e0febd81669007fe0b7775c585b8ff693f88f653ffb523fd891fd8a47f9d77117ff8bbc0efffa6af395ffba63f92c17e89e801fe598c16f49ac01ff8b5ac0e9a801ff82dc5e5d5bbacbb523fd891fd8a47fcddc9bdffe5f1fdbd5f3fbbe3f92c17e8da45ba5167d39f12edf56588c0c077ec957f9b7653ff7bdf31c1fd6d8703ad75c5e8a7f52fdfda75fed3afc5b67e7ffc38c8bfedb21fffbdff7bec707f5d5d1aae8bc0c85a2801ffd5d178d3e9ae2c462001b88c4001758e71f7c538ff25d7e13f7e2fbf17df45f7d6e0feb3692e992336937aafd0e101ff55fa3a6da98b0b71fed3afc5b8fcb16e6ff5ebd81fa376038645803ffd7b03f75ead16e2f2537f565f64abffdefb1f7fdef98e0fea6eae2ca5fbfb90affda85fa7b01ffe87707fff43affdeffbdf6383facce8c23f42c85a2801ff99d178c9e6ae2c462001b88c4001737be25c7e89fbe5a6b06ffeb0e8cfd83678dcc7e19fb08cf3727a6b261200ffe0d9e586deaeb370bff28987fe6669affd1efa3df5383fadd7e821faae2c462201b88444037),(fork 0x4020007 ⟨(fork 0x4220007 ⟨(fork 0x4620007 ⟨(certified 246 0x85fbe26e39ffe9b8cffc4dc73ffec0f1fa1e1feb05cfd8b47f12e9e9b93cdc9e72fda1e65369007ff43f49ac5e25eddb05e5f1ff2f8ff75c7fde23f9f134f676e1d7ff9a4cd41f32e65f1f9a4cc45e33e663fa12cdc9f22c736317c9259feb9f36fa1bed3b45e5f1ff2f8ff75c7f6b11fc4b37279b93de7d177d0856eda2c800225be1f1ff0f8ff65c7f04b37279b93dcbf41358bc265be68bbce21f6fbfb7df0d707f59b93c001aa1771685fbf27df56e2ff1bbc7fdae3fd30f1fba4c7f12c5704730b007fe09f44fa295c3cde3fe491fdbbc7fdae3ff334ff7048ffa4c7f25903ec23b45803ff040f18a36eeb2c424223be2d1ff048fed5a3fe971fc4bc98cb2007ffe9985e2bffca63f929beacbf8ec2a3fb568ffa5c7f12f3f7ffa677b9afff298fe4b22eb0230c01ff807524c38b8ffdd47f4b76723fe258e639970731ccbce11c6979970668e6d2a3fb988ffc5c7feea9fee491ff698fe4ab8c424223bb2a8fedde3fed71fc53cfdffe998fb9afff498fe4a6fae2fe3844808570010086e0d3841ffffd957fb6fbe6b83fa9abb8b00fb49ffb7ef85b8bfcde71fad5c7bf855c2c200ffc5727ab8f7f0e10cd5247f58e7047f877065a801ff855c2c200ffc5727947e93bb6ebac048223ba908feabfabac208201b9635ca192007ffebb9c0bf8b385f1ab98e7f5ce2cff2b93dbb6b719f94510cb03c18200fffd66ae647c0047beeead58c7f55fd756104100dc648042b8e180417570bff99587fee3f7def7d8e0feb5208fe067d5dc588c40037),(certified 55 0x4beff1f7c538bfc1d1c1feb471afe19fa51c2c200ffc67e91c9e8e35fc464335091fd635c11fe19c196a007fe1470b0803ff01fa4727a9e94fb6ebac8a0223bb68e0ff58cfd067e91c9e8e35fc25efeaebf8e58c72864801fffaff10bf8ab85f1a3580e91600ffdf8acff2393e6fe4acfcb5886aa63fad74732e03eaf70fd30b368e627c01f479f26180f2feabeeeac8a0223b867b927ff5f4c2c00637f5d5fc7089010ae4710105c30e03feb299effd6f7e2fbeb707f590c051600ffc17eebb8b)⟩),(certified 49 0x6f7c25c7e0e6e0ff59b8d7f641b57f2bb06388b007ff97d1b93cdc6bf8a28660e6e0ff5edbacfc2bb06388b007ff53f46e4f371afe2337dd7588c8447749d1fd7b6eb3fc836afedb759fe5f4060dfd5d6250100dcf3f7d7af76157af49be81cd534db1fd753f76156137d034df77569be3faf5edbd6bd26fa069bfaeac4a0201b894408571280082e83f7c9d935ffe50afc8f7d4e0feb18717fe6fa146bbb8b)⟩),(certified 146 0x37be20e5fdefbe25c7ed95c354600fffccf0ff36a27f0f7c8787f42535b6163357051803fff33c3fcda89fad48fe25ebd6bd6bd04b6e6c2cc02263bae9ae7efffb39923ffa223ff3df25e1fd09431d111fdbee3fa223faf58fe255c6601111de688ff3447f9a23fad48fe25ebd35eb5e826b7d716c9c43a3df47be9df14e0fea0bee2c6f7c6fc4fdf371c2ffacdc6bf849c18e1400ffc37279b8d7f0f10ccdc70bfeb137098801ff848eac38ff86e4ffba41cac803ff13dbeebacc62223b87638bfd7b6eb3f36dd67e1b93fadcf85cdfd5d6451100dd36c7f55ddf569b63faf5eb5e801daa6631111dd46c7f55df756a363faea7e8005f7ddd598c444774db1fd7af4d7a00eefebab2288806e0500215c4a0020ba0fdfca147f9b693bfe47bea707f58c38bfe073d9807)⟩)⟩),(certified 253 0x5be2d97f7dfbe2665fd11c7f55db61688e3faaf9b0b2008186e8a63fab334531fd57ddc59004043710ee7df73efb5f7c4b83fa82ef8b2df2efadf4c9c1feb271aff94cb11706385003ff09c9e4e35fc4443362fdf55ddf56c5fbea54c862021bb17efaaefbab62fdf55f7756431010dc0a0042b894004178dfbe46326ff343277fce7df4b83fac8717fc0d6aef8b00e5be5be99383fd636c64e35ff299693f4acc18e22c01ffa4fd1393c9c6bf8c984755003ff3aa19a57efac6d8c9d0d870c984755003ff17ea9a57efac6d8c9d0d870c984755003ff17f7ddd5894408571280082f1bf7c923221ffc8c64dfe73efa5c1fd6438bfed8709b5d7c5a27ef9bdf1b329ffa66e0ff5e43acdc6bf82fd49fa4dc2c200ffd27e8dc9e6e35fc633293fe65c336c4b9bfd7d685fc51c2f9a1c0745003ffeb567f8dc9e25c77e56cc2585803ff36a21a688febfb858865cde7ec23d6972e08766288b007fe487934df1fd790eb00633293fe1cefbbab1280086e1120215c8e2020ba0fdf2b192fe4efa3df5383fae6059a401ff82ddd5f17b49fc49c73ffd2719ff8873247ffa6c8feb57a4e4f0c399cfff13dfe0e62f0d5bed82c59393c18646012c01ff832303e19373b45a908feb27278c399cfc0e62f08dbeda2c400023b887f7bfd92aff0c707f59393c098c5e15d0af8b6d27fabefa8e653ff4d539bfd654b829c31600ffc2a7178a7bcd47c7f5d1970991003ff01befaf8b1716c714cb9bcb9c665fa26eef98b5631fd57ddc580480437089010ae002010dfb215fe476653ff7bdf31c1fd4d57c5807e3efa5f7c23994ffd34707faeafa8e4ff7a28e161007fe2393d1c9fb2aa9fc95866d8a737faff10bf8ab85fec9447ffe2b3fc8e4f14e3bf2a3984b0b007fe634430ddc18200fffd757dec94be06caaa7f11b7ddd58c9008571c30082edc87e67697f59fbe8befadc1fd6ebf408faaf8b1188006e2310005d639c7)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k58 : CertifiedGoal eight := ⟨g58,block_compact (ts:=decode 1 0x4002237) (out:=[g59,g60]) (by decide +kernel) ⟨k59.valid,k60.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k61 : CertifiedGoal eight := ⟨g61,(fork 0x4002017 ⟨(fork 0x4022017 ⟨(certified 221 0x16f8438fe998fe37ef93326bffb915f9cfbe9707f5cc8730fd4c2b7a3200ffccccf866d6d5961bdf1b329ff8b8e17fd790eb26b133fc3726a001ff8dc9e6e35ff1e91f34c9c70bfebc875935899fe75aa192401ff8dc9e6e35ff1e92dbeebac3b1c47febc875927e893f46e4feb44ff8f467dfd5d6430312dc424021ba0fdfd8c2fe8f7d3be8f7d4e0feb981669007fe05dbbab2dc7df14e3f11cca7ff5747faba3faf38ff74965ff8ad8ffdb5191b4401fffd911fc979d47043fc0538bc3cb75d9764c7fb0e3fb148fe6e697217ffe6d4ff4a66b84653007fff7447f25e751c10ff00a71787b6eeb2ec98ff6a47f6291ff376a2f7ff4abc7e92ed70d12600fffee88fe4bce8029c5e125beacb2181896e212010df6e15fe6d994ffe2fbe2dc1fd698701f6bab2f053fe77d63f7ec7ef8b4cfcfff87a45fe2fbe8befadc1fd74746a3a2f290b45003ffa3a2f0cfe9ab2c462001b88c4001758e37be6f7c4b8fe9d8fd07efa3df47be47bea707f5ec8769f5b080ffe9f423edaacb71f7d2fbe29c7e98a737fac5395bfc114e2f0df7d7658745392dfff5fe4ac514e06a400ffdf92b7e4affa51e29c5e49ef9acb0ed4e07fd7a69cd34e229c5e1cefeacb109088ee430111df6e15ff17dfdb8487ff8b707f53755964efb2dd5ff92ebf4e603ff36cc1fff17df45f7d6e0feb2ba326fd0642d1400ffcae8bc3279aacb1188006e2310005d6fadf1dfbe3bf7c5b71fac43927f04e4f271efe11e6987443923ffd7b4eb2768872d3ffb4e827fc4e4fa21c335a801ffa74acd864db8fd693f493f44e4fda73e11b7f575859804370c31082e4e17f9dd21ff9dd21ff9cfbe9707f5bafd023faab2c462201b88444037),(fork 0x4020007 ⟨(fork 0x4220007 ⟨(certified 282 0x1bdf12e2ff6cdc1feb371afe371afe3726a001ff8dc9e6e35fc4240349d1fd46989404037073707facdc6bfa8e86291ac01ffa8e86198ab007fe37279b8d7f1690cd37c7f5d4fd00537dd75894040376cdc1feb49fa49fa37279b8d7f095bfabac464223b884804370f603feb259effd1efa77d1efa9c1fd654051600ffc0bb75d65ed27fa4e33ff1271cffe24e39ffeee8fe337713ff5547f6e69c1bffe2d1fc4bec73e1ef412483bba3fecee5feaa8fe4bf7eb633fbd223aba719f9b078cd83c6017631ea51fdc5a3fb0f8fe944980084077c3a3fd951feca8fea7dfb43cfe8c3b43cfec8783c9787043c1e0ff19842044b7dce3fb9bc7f12fb1cf8a1fa7bd06918f0e8ff6547fb2a3feaf1fec673fb43c3b718ed8bc37fb7d3d2f0e362f0df883c67bc47f4258397180637180084077bba3f8b3dc22a600fffeaa8fe4bf7f5844ff528fee2d1fd8b47f4b19fa013b7d716202112dc404021bfbdff7bfef7c6383fac9c9e000d50bacb55f7f693faa717fddf1feef8fecd63fe551ff57a7fb61c7fc5a3f92dbadd04e79ddf1feef8fecd63fe551fe9678fdb3e3fe111fc94dd76580484037c423f9ab47fd2a3fd2ef1fb9447fcde3f92dbadd04ee1e211fc6951ff788feb288fe4a6eeb2c024201bddd1fef58fecd63fe551fe9678fdb423fe111fc964d7054803ff0badf56588c844771090086e0cb841fffec857ffbdf18e0fea6aeb2c03f1f7c97df14e2ff275c7eb471efe471efe11c9e8e3dfc2e4034df1fd46984904037375c7eb28e06a401ff811c9e51c0d4803ff0e50cd4847f55f75d6124100dc9d71fad1c9ff889fc156feaeb002088ee024010dd1c2ffd5461ffedaafd67efc5f7d6e0feb1208fe035eaeb2c462001b88c40017),(certified 43 0x2df1dfbe21c7ed9383fd64e35fc4e35fc4e4d4003ff6c39393c9c6bf890806d9383fd64e4d4003ff6c39393c9c6bf8609a7f1d32dcaa200fffd649c6cac803ff24fd5b560dfdb0e4e4f24e3656401ff8b0866195cbfad9c3b61dbadd061beebafe3875b8bfd693f43beb61c9c9fb4e7c28efeaeb228088ee651010de37ef93326bffb9147f9cfbe9707f5d0e2ffb61c13ebbacb)⟩),(certified 145 0x5befbf7c5b2fe21c7eb247127ff91e1fe478ff87dfaa8cfec8f0e00199077847f6b38fe251079bf7c3a38fe478ff87dfa55cfed0f0e9e71818ac70794ce9573fb23c38043c13f8338c6d1ef08fed671fd5647f4a24d93ae98e6ffc9fbf33c7f87be43c3fa5a91fd28639ae3fb647377ffccf1fe1efe1d1ff118feda91fc4ab8d93e6fdfa48f17fe478ff87dfbd63fde11fdace3fab38fe94df5c598044477e4ee7df73efb9f7c4b83fa82facb177d6f8efdf26dc2ffac9c6bf89c6bf89c9a8007fe2727938d7f10900c9b70bfebda44fe2727d27035200ffc2c4d32188806e996e2ff5e539f01393f29cf83e866195cbfadbadd029beebac862201b965b8bfd64e4fca73e09b7f575994444772280086f1bf7ee451fe6ac9bfce7df4b83fae8717fc06f57d65807)⟩)⟩),(certified 181 0x3f531f8a65fc4acbf95efaaeef8b2bdf5667c9f6fedfdbe21c1fd417765abe7cfbe611feb171afe171afe1726a001ff85c9e2e35fc424037dcabfd772e7c02e4fb973e0fa19914004372e0fc8e937f9aa449ffedbe8707f5fafd012d5dd9601c7c03fbe7df308ff58d318b8d7f0b8d7f0b935000ffd30e2e4f171afe31611d5400ffcd2806fb96a8803fff58d318b93d461d461d30e2e4f17278c584755003ff29219994404372e0fc934887ff23a41bffb6fa1c1fd7ebf530e07b5d7658b7c6aca7fe99383fd636c64e35fc9c6bf89c9a8007fe2727938d7f18aca4ff96700d32707fac6d8c9c6bfd18751871393c9c6bf8c56527fc91866212010de37ef95d25fdcfbed7df73efa5c1fd6b02cd200ffc0bb75765f1f7e8b8cffc45c73ff886b247ffb645c8ffac8b82a401ff82e4f0216eef8b6c8b91ff5917054803ff093f45c9e052e66202010de2fbfb70aff8bef8b707f58b93c00e08b200ffc21d0aecb0bdfe3efa8d653ff4d4b9bfd6a5c5e0ae634d4b9bfd6a5c5e0aef31090086fb6eaff23ab29ffc5f7c5b83fa9aaecb00e6f7d13f7c46b29ffa66e0ff58bd37278dc9e0dc9e6e4fc8454fe37c030cc711ffac5e9b93c06e4f3727e422a7f17e19809004374e43f3334bfe522fddefa3df5383fadd7e8097aaecb1188006e2310005d639c7)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k57 : CertifiedGoal eight := ⟨g57,block_compact (ts:=decode 1 0x4000217) (out:=[g58,g61]) (by decide +kernel) ⟨k58.valid,k61.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k63 : CertifiedGoal eight := ⟨g63,(fork 0x4002237 ⟨(fork 0x4022237 ⟨(certified 266 0x53305732007ffea660d19003fffa46433ff97307fd2322bff8dfbf722bf73efb9f7c9707f5cc8711919191b0fd9810e69007fe6667c8295a517c7df11723ff90ee0fff08b869a4c01fffa971bfc27efc5f7f6dd7f17df2dc1fd601fd14c20fe01fd0fa5d945b8fbf92b7fca0e4c7ffc29cdfe13f7d67efc5f7d17df5b83faeac8ca325fc7eec19f849d3351619c29c7f45c87ff92abf08b9dff29703feb3f7e2fbe8befadc1fd62b25d43247c564de191807f460cd35170bf7c4dc73ffd2e615da400fffc31c63ffab71bfff655ffb7dfdbef8d707f59b93c35f49870c295945a17eff5adffe6561ff8639bfff655fecbf7f6fbfb7df35c1fd668e9713d3474de0ead4d45867d14ffb4cbfda65f85b96ffc2dcb7fe16e5bff0b72dfff32aa31007ffedbf7fdefb1c1fd74c4b0d6971ad2f4c4af5a0fa62578e7ca4a2c466203b88cc40371188806e211100dd4ec15cc801fffa9d82359003fff53b04d2007ffea760d19003fff53b35ffe77d1efa3df47be5383faf6438ac8cac8f4fad3e8992d8a2c29c7f45c87ff63f7c22e77fc6fbe37df8befa2fbeb707f5f8fd12c91f6c8cb2300fe8ab99aa2e17ef89b8e7ffa1ec0ed2007ffe6f61a69003fff5270a30c01ffffb27ffd65fedf7c6b83facdc9e0dc9e37278714b8a2d0bf7fad6ffedb21ff8639bffd93ffb27fdbefedf7cd707f592ba5c5d2574de0e2d3545867d14ffb4ebfda75f85b839d1003fff0b72dff85b96ffc2dcb7ffb6c518803fff71fbfef7d8e0febaba350e97a1d2e23f43a0faba2f1b79314588cc40771198806e231100dd487143972007ffe0c38bd8c400fffd48715732007ffea438a69003fff05fbe0bf7c17efc5f7d17df5b83faccc88fc66466646abf4abf459da151616e3fda7707ffaa7037ff5a1caffb1f7d8fbfd8ebff7be6383fa9baa8bd14fea41c56f6600fffd4971692007ffe16e5bff6efb77c2dcb7ffd0ee0fff63effbdf6383fac974fdfe25d2e4ba5c47e9741e6745e3d790a8b119880ee233100dcdef8971fce972938803fff23c3fd231fca7efd2537fc4bb849a001ffdc24d000ffee1268007ff70934003ffb865fa970be6e4f5c217f3e60179584b831fff097063ffe3724ffe3724ffe9c87e2f7d1efa9c1fd643dfc14fd5516233111dc462223b88444477),(certified 95 0x52b034801fff89a464fffd34867ff0b8fe9a457fe5c1fedfdbedbe8707f5ac871a4669195875810e69007fe5667c7ec16d1610e3fad90ffed58fc2d9dff8dfbe46a44ffb9f7ce7df4b83fae6438a923e591cc19f961c55d4cd1612e3fa0e43ff2fd12c4ffa0fdf47be8f7c8f7d4e0feb1192eaa48f88c9bf60cfcb0e3069a68b25f7e8b90fff8fbe0e31bfc27efa2fbf6f7e2fbeb707f5ec20fe0637574585b8ff55187fe6e66bff1718dffd92aff7bdff7be6383facb0e075aae8bd14ffb4aaffda55fb77c2dcb7fe16e5bff6eff2a383ffee7effbdf6383fad768cb1a5d634baed17ac68349003ff5da2f23fc134588cc40771198806e231100dc422201b88044037)⟩),(fork 0x4002017 ⟨(certified 279 0x1d8fcfd4c87fe2e07f9707e48644ff9b7d0e0feb18717fd30e146abb8b37be20e47fe8383ff625c50c801fffa8e9703a19803fff4e0e0ffc3efab972b7ffde51fda9a3f88f3e7ffd671fd2e838a7f50714fe341c3462801ff8873053938b007fe07b277f87b277f9a0e47c3d88fd1585f596549ae1492003fffa695c111001fff8d26b96d2a003fff87bedd597003fff8ad3fd233dcb1f7b2007fff6a47f25a76ae6130e2007ff41c53fa838a7f08e2d1400ffc11c5a2801ff94d6a15f1793f7e8d5cbf9de1ff158feee5cadfff9b47f4743eca54801fff918f39effc97f6c88ff134b815003ff134b815003ff6df4abd873fdb7d2ea17cc5907ae39ffeccae2e6b4c01fffd5dae6ffe7be07078a69003fffcda9fe91907966b2400fffef58fe4b4ea838a7f50714fedc75850c1c0d2801ff91542ee2cca0625b814008571180086e107027ffa0fdf9ac2fe47be5383fae6fa161c5ff6c38712b2e2c6f7c6fdc2dff2b677fd07ef93b25fc47bea707f5a646130a439a801ff846d4d71619f8fbe22e47fe81cbfd039effd4b8dfe13f7e2fbe0bf7e2fbe5b83fac03fa26107f00fe8792e2e2dc7df17bf92b7fe81cbf84fdf8bef917df5b83fadb231b067e09f4d5c586725f7f8fbf45c87fe8e07f84fdf8befadefc5f7d6e0febd841fc0c6eab8b5dfbe2370b4600fffeb08fe8787fb3a8e4c7ffd0f0fe6a3c7f8b47f25aefd0dc37e5dfaa370cfe2df431c9260b0c46dca34600fffd6370df8dc37e069fb7b99f15b29345e211ff368fe9d1c7e9787f3bc3fe6f1fc9617870bc3a9e815a7188f649a2c400023bb4fdf69fbed3f7c39c1fd6370df8003f402e2d0fbf51c67ff46e39ffea383fc36e37f95a717fb4fdf8323f8e707f59b93c0062945c580742fdfeb447ff5adff6703fff655ffb7df6df7cd707f535571619f693ff6fdfda45fd151fc56739d7ffa2a3faabcb30803fffc2a3f92578fd7947f4bdbeb69cfed39f7eadf7d2df5727feadf10509ebae8a8ff779ce3ffd151fd0f1bff8547f371c7f5eb1fd2e4fada73fb4e7c2b8b49400ffdd485fc572e12142ebac048420b85b9bfcae2ff27a03ff73f7def7d8e0feb21efe057d55c588cc40771198806e231100dc422201b88044037),(certified 266 0x1f7ef89313ff4997f9ae3fc431fd3b63f33c3fe4fdfb4e3fb2747fa263f92df7e80b6536d400ffc45b13e2f4b668b9ae3fc431fe6b8ff5947f07ae3fb4e3fb2747fa4a3f92ca04e05f841499a2c800225ba298feabd982db239dffc9fbeb2397faca9ff54c7faa63f929b660b54e8a63faaf668ba2e3fd171fd6638fcef0fe6787fbd23fb37c7faa63f929b668b54e21dcfbfbbf7c25c1fd4017c5977eb633ffa4cdff4997f6d766bff5aec9dfe159829c9c5803ff1764eff5d93bfcbb11f94bbce468fe11a383a232800fffe468ff87dfb9e3fde51fd5671feb38fe9634025c2729c2c01ff9b72ae7fcdb94df90770c860201bb17efae8e61398801ff8071bebe2e668ff3347f99a3f9de1fc1ec7290801fffe191fda363fd991fc963416e2698801ff8db44fe2ac932180806e2fa996147b2e059bbe62e868ff4347fa1a3fe2b1fc6f5cdff9b47f6ec8ff7ac7f25ac705f8a383c063811400ffc0c31cc400240ba6e8feabeee2e868ff4347fa1a3fa5e1fc2fdc31fff9b47f57747f258d00682bb8c860201b89400437028010ae230010de37ef918c97f39f7c9707f590e2ff81a945f1601c7ebf5307fb62e0ff58b8d7f73e88b858401ff82e4f171afe1f219af70feac63fd8d1fed18fea8e8ff4947f4b2e8504b8b2c400ffcca84df83054321a8806e0e2e0ff5e4a17f0dd823ff2559fe2e4f17278728879bf7f27efd1899f8a3c7e6f1c67fe4af1fb3347f9a23f92c9385f64a17f087b2bf92acff0dc7eff841623219890ee29fbeb37617c00e6fbbab0b1a3fde91fd36e72ff55c7f2597421ecaf817432b77756435100dc0a6042b88d404172e0fc90c89ff36fa1c1fd6438bfe06b557c5867)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k64 : CertifiedGoal eight := ⟨g64,(fork 0x4002017 ⟨(certified 229 0x18f7c663fa590ffc1c0ff0e0fc95227fd57ef957efbb07f5d0e2ff961c13eabacb5bf5b07f8b647feac6e0f7564c01fff9a46e04d2003fff2c9a1c5ec99874007fffabf7f3b60ff14795bffd232f32bff4947fa4a3fa5d6c53fab629fcd7d0e64eff073277f873277f873277f8db069200ffc3988fcf685dd96dd0e51d19003fffb54396913007ffe3ba1c5bffeafdfced83fed18fed0b1fe928ff4947f4bad8a7f56c53f9afa329517f94a8bf1b60d2401ff87311f9750beb2c8a0021b85b027ffc6fdf98c2fee7df12e0feb6c3830e2ffa61c1c4acacb177d6fd3adff2a677fe37ef93325fdcfbe73efa5c1fd6591858521cd400ffc11b5356586737bf41c1fe25c7f4d9effd438dfe83f7d1efe532fc5383fae6fa2c20ff37d0692e2b2c37cdefdc2dffa6cbfa0fdf47be8f7c8f7d4e0feb4c8c9833f027d3559619cf7df12e3fa0e43ff3703fd07efa3df47be9df47bea707f5cc20fe033baab2d17ef893185a2003fff11385a3007ffe591a729a2007ffebdbe80fc95f16591a729a2007ffeb19fa6df41064bb8b1001082fb7dfdbefedf7f6fbe35c1fd6270df8007a80565c9f7e89c73ffd3719ffd3707f869c6fffd857fedf7f6fbe35c1fd64e4f0018a5159601da69ff693fed2dff5703ffb215ffef7fdef8c707f535559619f8fbf966bf4befcdd1fe6e8ff34c7fbba3fdd31fc9a4f1fad48fe9792e7f25cf811c9e07f0bbbae618fe9a63fb098fe6c98feb523fa5e4b9fc973e0472781fc2faeb021208ae14e6ff238bfd1c2ff69a7f8befadc1fd643dfc05bd556588cc40771198806e231100dc422201b88044037),(certified 191 0x54c7f4597f11627fe4a8fed9b9bfc74dcbfa71c7e6f70dffcdb1fc9753180a6536d400ffc11a4d7c5c951fc9b72fe9d31fc74c7f16c7f9b63f8afdf4ba98c022985d5ad6c01ff82a49bb8b2000086e3dfbeab6be2e6a8ff3547f1d1b84ffdb8e3f23ee3fa3a3f9293354e3dfbeab6ee2e6a8ff3547f596e3fd96e3f93a3fd1d1fe928fe9589aa72000086fb7ea117fb7c4383fa802ecbafd160dffea60ffa2cbfb6b335ffad664eff5993bfcb3277facc9dfeb3277f96623f26f31c4b1fc1cdc01fff12c7fd5fbe5c8f657fece8fec871fc4b2e9950ae7fd950ae7ff2a15cff99509bf2167990c040376d666bff5dcaa2fc5caa2fee5517e5988fc66de712c7f1b6e77fe258ffabf7ec68ff68c7f4a4a3fa597403705f99509bf102e190c040372280086e5c1f91d25ff6f88707f5fafd012945d9601d1dfc7bf4b07fbe1d1feb071afe0e35fc0e4d4003ff0393c1c6bf88380692a3fa908ff42c7f13795bffd23ce3f9b63fcd11fd2ea5cbab9ff5cb49000ffd72e9bf06da46435100ddf50a3ff5907035200ffc01c9e41c0d4803ff0e30cdd3f7d4847fa963fd611fd4db1fc57efa5d40b974df813d4321a8806e453010dc383f25489ff55fbe55fbeec1fd7ebf404b55765867)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k62 : CertifiedGoal eight := ⟨g62,block_compact (ts:=decode 1 0x4000217) (out:=[g63,g64]) (by decide +kernel) ⟨k63.valid,k64.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k65 : CertifiedGoal eight := ⟨g65,(certified 143 0x1461fc981fe4c1ff307f307ec3f7cc3f7d583fafd7e811d555966bdf0e8dfe6c1ffb07fb07e4d25ff4fbfa7df660feb21c5ff067555c5ec87faa4f6fffd5219ffc0e3f26463ff8707e071f92a44ffaafdf55fbeec1fd6321ca46a463021cd200ffc58d04d17e3f7d53068c801fffaa60d19003fff2cc01ffe6c8c7ff2e0fcd912ffe34c2ffedfdbe8707f5ac870646191ac08734803ff17314945d0a7f56c11ac801fffab608d6400fffcbb28c8801fff97600fff8dfbe5d81ff1b660fff73efb9f7d2e0feb990e2c8cb2398407fc47c4c517629fd41c5d872007ffea0e28d6400fffca1cab22007ffe5f2fa0fdfc874bfe8f7d1efa9c1fd69911f93234c8f6101ff13b4854585efa97037ff238cffc8e33ff297284801fff94b942400fffc27efedc2fe2fbeb707f5ec20fe063755458ae19ff95c67fe5719ff81f7c0fbe07dff7be78fbea6aaa2f693fed27fda4fe07bdf51efac47e88fd11fa23f544b7c2978028b119989ee233312dc466223b88c44477108888ee201111dc400223b88000437)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k66 : CertifiedGoal eight := ⟨g66,(certified 15 0x4c3f8c87f190fe321fc643f8c87f190feb07e691f9587f460febf5fa0868028b)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k38 : CertifiedGoal eight := ⟨g38,block_compact (ts:=decode 1 0x1) (out:=[g39,g40,g41,g42,g43,g44,g57,g62,g65,g66]) (by decide +kernel) ⟨k39.valid,k40.valid,k41.valid,k42.valid,k43.valid,k44.valid,k57.valid,k62.valid,k65.valid,k66.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k0 : CertifiedGoal eight := ⟨g0,block_compact (ts:=decode 1 0x1) (out:=[g1,g38]) (by decide +kernel) ⟨k1.valid,k38.valid,True.intro⟩⟩
theorem excludes : Excluded eight (rootGoal eight) := k0.valid
end CompactBranch8
end

section
open CoverAffine CoverCheck CoverFlow CoverInputs CoverCompact CoverCodec
namespace CompactBranch9
private def cf0 : F := ⟨4,0,0,0,-1,-1⟩
private def cf1 : F := ⟨-1,-1,0,0,1,1⟩
private def cf2 : F := ⟨-1,-1,-1,0,1,1⟩
private def cf3 : F := ⟨-1,-1,-1,-1,1,1⟩
private def cf4 : F := ⟨0,1,1,1,-1,-1⟩
private def cf5 : F := ⟨0,1,1,0,-1,-1⟩
private def cf6 : F := ⟨0,0,-1,0,1,1⟩
private def cf7 : F := ⟨-1,0,1,0,-1,-1⟩
private def cf8 : F := ⟨0,1,0,0,-1,-1⟩
private def cf9 : F := ⟨0,0,-1,-1,1,1⟩
private def cf10 : F := ⟨-1,0,1,1,-1,-1⟩
private def cf11 : F := ⟨-5,0,0,0,1,1⟩
private def cf12 : F := ⟨1,-1,-1,-1,-2,-1⟩
private def cf13 : F := ⟨4,1,1,1,1,0⟩
private def cf14 : F := ⟨2,0,-1,-1,-2,-1⟩
private def cf15 : F := ⟨3,1,1,1,1,0⟩
private def cf16 : F := ⟨2,0,0,-1,-2,-1⟩
private def cf17 : F := ⟨2,0,1,1,1,0⟩
private def cf18 : F := ⟨2,0,0,0,-2,-1⟩
private def cf19 : F := ⟨2,0,0,1,1,0⟩
private def cf20 : F := ⟨2,0,0,0,-1,-1⟩
private def cf21 : F := ⟨2,0,0,0,1,0⟩
private def cf22 : F := ⟨2,0,0,0,0,-1⟩
private def cf23 : F := ⟨2,0,0,0,0,0⟩
private def cf24 : F := ⟨2,0,0,1,0,-1⟩
private def cf25 : F := ⟨2,0,0,0,-1,0⟩
private def cf26 : F := ⟨2,0,1,1,0,-1⟩
private def cf27 : F := ⟨2,0,0,-1,-1,0⟩
private def cf28 : F := ⟨3,1,1,1,0,-1⟩
private def cf29 : F := ⟨2,0,-1,-1,-1,0⟩
private def cf30 : F := ⟨1,-1,-1,-1,-1,0⟩
private def g0 := rootGoal nine
private def g1 : Goal := ⟨[cf0],.piece .first nine.row⟩
private def g2 : Goal := ⟨[cf1,cf0],.piece .first nine.row⟩
private def g3 : Goal := ⟨[cf2,cf1,cf0],.piece .first nine.row⟩
private def g4 : Goal := ⟨[cf3,cf2,cf1,cf0],.piece .first nine.row⟩
private def g5 : Goal := ⟨[cf4,cf2,cf1,cf0],.piece .first nine.row⟩
private def g6 : Goal := ⟨[cf5,cf1,cf0],.piece .first nine.row⟩
private def g7 : Goal := ⟨[cf6,cf5,cf1,cf0],.piece .first nine.row⟩
private def g8 : Goal := ⟨[cf7,cf5,cf1,cf0],.piece .first nine.row⟩
private def g9 : Goal := ⟨[cf8,cf0],.piece .first nine.row⟩
private def g10 : Goal := ⟨[cf6,cf8,cf0],.piece .first nine.row⟩
private def g11 : Goal := ⟨[cf9,cf6,cf8,cf0],.piece .first nine.row⟩
private def g12 : Goal := ⟨[cf10,cf6,cf8,cf0],.piece .first nine.row⟩
private def g13 : Goal := ⟨[cf7,cf8,cf0],.piece .first nine.row⟩
private def g14 : Goal := ⟨[cf11],.wide true nine.row⟩
private def g15 : Goal := ⟨[cf12,cf13,cf11],.piece .first nine.row⟩
private def g16 : Goal := ⟨[cf14,cf15,cf11],.piece .first nine.row⟩
private def g17 : Goal := ⟨[cf16,cf17,cf11],.piece .first nine.row⟩
private def g18 : Goal := ⟨[cf18,cf19,cf11],.piece .first nine.row⟩
private def g19 : Goal := ⟨[cf20,cf21,cf11],.piece .first nine.row⟩
private def g20 : Goal := ⟨[cf22,cf23,cf11],.piece .first nine.row⟩
private def g21 : Goal := ⟨[cf1,cf22,cf23,cf11],.piece .first nine.row⟩
private def g22 : Goal := ⟨[cf2,cf1,cf22,cf23,cf11],.piece .first nine.row⟩
private def g23 : Goal := ⟨[cf5,cf1,cf22,cf23,cf11],.piece .first nine.row⟩
private def g24 : Goal := ⟨[cf8,cf22,cf23,cf11],.piece .first nine.row⟩
private def g25 : Goal := ⟨[cf24,cf25,cf11],.piece .first nine.row⟩
private def g26 : Goal := ⟨[cf1,cf24,cf25,cf11],.piece .first nine.row⟩
private def g27 : Goal := ⟨[cf8,cf24,cf25,cf11],.piece .first nine.row⟩
private def g28 : Goal := ⟨[cf26,cf27,cf11],.piece .first nine.row⟩
private def g29 : Goal := ⟨[cf28,cf29,cf11],.piece .first nine.row⟩
private def g30 : Goal := ⟨[cf13,cf30,cf11],.piece .first nine.row⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k4 : CertifiedGoal nine := ⟨g4,(fork 0x4022217 ⟨(fork 0x4222217 ⟨(certified 198 0x67be9cc7e9cc7e7d8ab62a4d000fff15268007fecf49ccde27311f8a085a5966b13d8a934003ffc549a001ffb3d1399bdd270ec01fff2adf30a17a4584900477273063fffb70affdb857f9b665fe2fbe6d985ff53f5156ab097ff9ce62b1bc2b1b5ff158daffb0fd6c522401ffb0fd25b68555884c001714e3f14e3fc95707ff9f6fd14e2f9b92cf0a714a801ff8538a5400ffcedfa9a57d0a6cb08e62893007fffb6eaffdb757fedaafe2fbe6d985ff5375556258224600fffc426201b8dd91ffb533a7ff939869a400fffcd6ecb8a711fadd8464401ff86ec555600ffc3762aab007fe14e0c7fc8934775092cb0d4c5125001fffedc2bff6e15ffb6abf8bef935a617d6985f5a617ed56f92d31931be1f6125e5ac84099751566258ddfe12c1122c01ff8960891600ffc660d22801ff8b0d2155739c426600b884c40172faaaacaeaaab1099802e21385b4800fffef08fe6787f43c3fa1e1fd0f0fe8787f43c3fe1d1fcada7e82190022da7efb4fdf69fbed3f7da7efb4fdf69fbe494008b9b8f3f548011621d6138ebfc00474002ae8dc1bffd1b837ff5befadf7f108fe7787f4bc3fa5e1ff278fe0ac8cdc4cff81365648b3830f300c55a48ba8e761c5fed3f7da7efb4fdf3d8e8ff589c37e003b4282ac03d3719ffd3719ff89f7cc8db90fc8db8269007fe46dc134803ff08184b3166a30e50ed400ffd4dc24d200ffe9b849a401ff84cd4298b001810ae1371449803ffffd757ffebabff6fbfb7df3b6e8ff59393c016a5515619f693fed217ff3fd5bffa8d000ffff51a001fffea34003fffd468007fe165009b2cd6872876a007feda49a001ffed24d000fff69268007ffb4934003ff0dda015960003215c2dc18fff85b831fffec757ff63abffb1d5ffef7ce53a3fd4d5555ce72eaaaac426623b9555556213331dc426621b884c4437),(certified 154 0x14bf7c49cbfb77f7117f7a47fbd23fd1d1fef48fe05625aca24600ffe97ed2fd03acdfb88a3f20b6a4c5de91fef48ff93f7cef0ff77c7f056313d4bf7f917e8b7c44dba516120011dfb215ffd908dffdeffbdf390897fd4bf055918c25ffe73863097ff0ce6d853f94636bfea31b5ffd7ad8a44803ffd7a48e768ab08ea2b05399803fff5158266b3007ffe1958269003fff5158218cc01fffa8ac98fffdcbabfdcfbee7df73ef9a5617fd6231bc230afc4615f95874c522401ff958722a5b155ac71272fe24e5fdbbfb48e0fff3670e1270b246600ffc24e007fdbb49c47e1ba4a5a598bec657ff622ffdeffbdf390897fd4b74559a18224600fffd43863097ff9ce6d853f84302462c01ff931b5ff10c5248b007fed8729b33555884c00171271cffe24e39ffe96b03b4801fff81d61a69003fff3670e1270b21c9803ff0938a18c01ffa938664401ff85b831ff2727824e2863007fe6ea2d64b62fb1d5ffd88bff7bfef7ce4225ff59393c1393c4e4f0e297155910c1124800fffc33a860891803fff1098806e21ccebffd0cb05a600fffdbbe075869a400fffcd43989f1271b7fa87308c64801ff849c512600ffc398c1cc637467594acbec857ff622ffdeffbdf25ecb21fb116f8731e22df0e6310e673f1637c47e496cb5873181cc611c2e0aba4e33ffa4e33ff2a718fff432cc3ff849cefff642bffb215ffef7fdef926964c7ffd66ac66ff06ac1a45003ff0a729a2ac339aac66ff2860891600ffd430448b007feab0691400ffc57e262ab9ce2133005c426200b88444017)⟩),(fork 0x4022007 ⟨(certified 271 0x89c4ff889c4ff89f7c4fbe677d3be9b7d0aaad24592b7116020011df6fbfb7dfdbefedf7c9fc1afecd604b54922cff4d7fa6b01355a48bc4e4acc458080047752b615703f7c44e27fc4fbea4e5feaf8fe5bb91ff4c64e61fff158fec563fe291fc57d52b0018db959757c7fabe3fe2b1feaf8ff8847fc423fe291fc562c615bfeea9580db6e4c584800437fd857ffec2ff6fbfb7df3b708ff596b18052bd855947d34fe24e5fdb98fd538fd67b8fea98ff572a11fff54c7fa1db980c33007fff82c7fc323f8ae87990fd67d59f40a9c613f393658cddc5ac92600fffd3ee1591007fff54c7f33c3fa1e1fd0f0ff8847fc5a3f95ad6064200ffd67d59f4135cc61933a5658480c01719f716b24801fffe4fdf3bc3fe4fdf3bc3f9de1fee58ff79c7f2b5ac1bf2d6b0191003ffd565fd9f567d7eaa5f7eaa5f2b73a4c584800477ec857ff642fc8eccbffbdf24d99affd7dd006dfb2ab9ce5fdd558672beeaac23e77c538fd6cca7ff34c87fe60bf4538bc47303e5b65e6d8c473117f80bf76dcf947669b2f6dd5ff17df346627fe2fbe6899d5fff5377556258224600fffd438dd91ff1bb23ff34cc1ffe1bb0d349803fff314e23fdb73fc7db760f5bb0789b6e7c3e5626cbdb857fc5f7f6d57f17df25ad321fa9d957f53b2afe2b4c64c3872ca5796b2ee8413976556618c66ff0da0891600ffc1c3bf198348a007fe25b4cd558671098002eb1c49cbf89397f6ef8d619effcdc7e89394ffb1cfd5f7b1cfb8fdec73e3f5a5acbec657ffbdff7bfef7c8c90ceafffafba0c38315ae2ac8d41123007ffea1c4a82249001fffce7308c0922c01ff9540918b007fe1181191600ffd545248b007fed8735734d55884c00171271cffe24e39ffecc33a7ff85b8c7ff363e8938431003ffda4fd8e7d8fbd8e7c7fb25d97d8eafff7bfef7fdef91a86757ffd64e4f107d061c30a565565541124800fffc3386a0891803fff1098806e25acebffd2c305a600fffdbbe1271e7ff98938dbfecfbd8e7cec73e152ca565f642bffdeffbdff7be4bc4361fb21cf861f21cf861c96b39f830e21724b65acb58c0c38410ac2ae938cffe938cffca9c63ffd2c330ffe1273bffd90affec857ffbdff7be491864c7ffd646319bfc118c1a45003ff0af2a62ac33986319bfc1a82245803ff0d41122c01ff8630691400ffc59e292ab9ce2133005c426200b88444017),(certified 167 0x37c4b8fe27efcc71fe238fea463f8159bd1b1883fc6e3dfc21e6b68b0ef463faca3fab18fe57dbf68c3b616f8652d7f09fdb922c15947fab63fd631fcaf196f8edfa09fb7c458084447747bf946bf47be8f7cf51a5ff5d187a634783da35bf4cb7c1e8a65be1e333245a9bfaab2efeaaca39a614fe5a36bfeb46d7fe8c3a6291200ffe8ccf933a762ac2389397f1272fe24e5fea38ff3747fb4e3fcc71fcb4a3f8aeafa0f41ed5f46eb3870b8ccbf9539bc3f669b8ba3a3fd9d1fc67dcbfd1d1fd7647f0aeaabb29a4d200ffc0f7b16bfd465ed97174747fb3a3fde8f9fde91fd7a47fbbe3f8aeaa953f6a1176f28b010088efef7fb0d7fef7fdef9830717fd792ab07b86b7f25587f97da807b92ac3f107992e2d7501ab7955e9a7f1272fea9c7fb46bf393eecaa3ca9cdfb2aa9fc358d84a007fe01156ebb2cd389efea586b17365553fac3583b09600ffc17d26f0984800477ec857f85c653ffec85ffbdf39508ff5d40137bcaaca397df55619ceac29fc93f49636bfe461eac522401ffa4fd23f76d5584752460b7b3007ffea48c13b99803fffa4d00c63007ffe10e5191003fff52460ad3007fff72eaffb9757fb9f7dcfbe49233dffac9a3789a15f9342bf230e56291200ffc8ccf9212b4aad639c7)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k5 : CertifiedGoal nine := ⟨g5,(fork 0x4422007 ⟨(fork 0x4022007 ⟨(certified 227 0x6a1c0cff5d5657d755847cef8a71fad994fff3beb671fad9c7f57dc87ff69cdffbba39823233007fff762398d1fff0e45e84693007fff6147f2b347335f8a7179a3233bf6873464677ed0e6baae919181231b007fe6c6726cb6ce735ffa79c1ff67dc1ff93f7cef0fe7787f2fb2d0349001fff8ac582322007fe0e9835ff6870e9835ff6871aeab09dce95966664c4f932627cdbf4836c121001ffff2adaeab732a5f2cadcd65808084371081802fb6eaffd875f9a3313ff17df344ceafffa9baeab12c1123007ffea1cc8d0248b007fe3440918b007fe4681191600ffcd114922c01ffa8735f4d355884c001758e227247ff889c91ffe27df33727f5cacdc9e094e197fcdc9e3449d88b6d3ec57fe6787f43c3fa1e1fd5ca703ffa68a7e99e1fd0f0ff86c7f2b81a6fe7a37e068e81a38dc9f77b05f9b93c8bcba11665b70df85b70dfbf5a46001ff96dc37e3ed9d88b220808efb7dffda57fedf7f6fbe4f996ffc32dc7ebd939b93dc7e9dccf8f157422e6de8fd7ccb7f896fedf5b7d13714fe37278df97422c4399b93d9c39b93c9b8a7f0dc9e2fc9d88b220808eeb372780dc9e372787550b2afae567ffd72b3ff13efd3318affea98fe31d39effd6569caffacad395ffaeb1d37fd4ebd91ffc523fe291fcacad390ff3d1be569c1dfe52729fc0d1f3d1be569c1dfe596dcacb35ae6267ff49a3fd8d6b5cc118400ffd47dfb64be13e95d65ab2c400021bfeb2bffe197fb7dfdbef934ecd7feba63580a56acab00e24e5fc49cbfaa71fd4c647fccadcb8aa7154801ffab70be16e5bf224e11833007ff57d15c254803ff096e0717925d003ff15c254803ff6e95db325962fdcc1ffe9f71fd5e99fd5d1ff0a143fc99e17ff14143feca8fe57693899ff5a4e267fd57d0e1fa12732fe1079f0b2ce69c0f54fd9a706fcb38c3a96f80d96d8b2c400023b8c500817ec857fd77fb217fef7ce5423fd66bf40277ab2ad4397d5d5739caeaeab1098002e29c7e29c7e5d487fe558c2309803fff3d7258a717a67ee5f597d0538bf5d6f83e5626cbdb757fec3afe2fbf17df34353abffeb50e065aaeab2c41123007ffe213100dc66323ff66a74fff0a718ffe198c3549803fff3d24e29c47e14e6f2ea17f24d1ec9347b8faa1c268a3ac8597b70aff356329ffc5f7e2fbe4b0ea35a8ee0dabfae0dabfae1cfa87b9345f87518d7e8afca1796b35fa28707655655997466ff1620891600ffcb10448b007fe5d0691400ffc57e826ab9ce2133005c426200b88444017),(certified 104 0x6f8971fc4fdf05211fe908fe2b3be9706b04b949a401ff9b8d7f1a734dc59f5f6deade8015d6cacbaba3fd5d1fccf0ff36c7f02bf7aef5d8b7c01876998bab63f91e1fccf0ff36c7fb1a3fad48fe2adba62c022286b8080047747be8f7d1efa3df27d7d37a37a00575b2b2c2fbeb6c62f83e9b18c372788d9a662c040023ba9beeab2efbaaca3995870435f755847350e067eeeab2bbbaac23b3df14e3f14e3fd963f3992cbeed1a8ed0abfe430474400ffc538bc17e961ca7b75d97b6eaffdb757fc5f7e2fbe6896757ffd658703ad7755a860891803fff50e75614fea440918b007ff431b5ffa445248b007fea1ca8d4cd562130005d639c7)⟩),(fork 0x4420007 ⟨(certified 105 0x1be25c7f13f7c3be76d1ad0eb4394697040ac5f1746c7f5151fde7efd591fea48feac63f95ec22f298dfe0b3b57c59104447747bf9df47be8f7c9d1a5cbb4707db43c1f6d0e19a306aac5b16a6efaacbbbeab28e698703b5df55847324875fe07775f55d2fdf1271cffe24e39fff6917e673f5ba2f6e8bce7e8dd1783438cf5b9a2db771562007fff7a47fdbb83fe8f54fc0aea7eab7e81176ee8b110088efef7c9272ffef7fdef93c7447b745eba695fc7459393d74d37e3a2c04856668b59393c006285f55ed27fda42fffb4b7fd538bfceec2f3439a1eec2f343ad245243007ff334647613161c20ffff63abffdeffbdf24839affd768c07c9bf6d18b7e68709f6adaac039757d56a1cc630a7f0c91b5ff19236bfe68718c522401ff9a67ca5c16d562130005d639c7),(certified 269 0x2ef8871f8731f82d08fed211fe908ff4847f2b10e5269007fe21c5eff89dab6e2c168327ed051fe908ff4847f2ba56784e29fc10e148b007fe0e61e7fc7bd337160214215cf1c96c1fa02594678e4b60fddda35a1cdda314adcd65808508573c1fa02520e8f8ff47c7fa3e3fd1f1ff0f8fe41575df16020111dcf07e968702192747c7f58d1fe8f8ff87c7f20ad97e804ff980804477010910af3747f59ae08fff9b23fcd91feec8fe415c5f4db678026f5b3173647f9b23f8eeb95ff9b23fdd91fcad48fe2b8be9b6cf2cfd37318117dccc5808508570000802e020011ddcfbee7df73efb9f7c9d5d1b07e8092519d5d1b07eaed1ad0e2ed18a36e6b2c042842b9b9f537e80fc13373ea6fd0e63e7fc3b41b4803ff13d1d709800490d7a3efac4e33f05f56cc58d1c7eb073007f81ccb32a801ff81ccb322007fe4269998b010a10ae0101225c040023ba9afeab2ebfaaca393df1332fe2665fe918ff2bf7e278ff13c7fa423fd211fe908ff4847f2b5a10e5269007fe21c2e43d200ffc6fd4fd1735c7f8963f94fdf89e3fd0eb873ffe828ff4847fa423f95d33196843949a401ff84cc4cac5803ff2034b74588840857218cae3110910ae7687008dbeb8b110810af55c7f0ec712fff35c7f99e3fd991fecc8feb3a3f9575ed1755c7f9ae3fcc8e5fecc8ff67327f6647fb363f8abbb68b000a21af45c7fcdfbf23c7fab23fd591feac8fe15b3d33d063df345800490d7110088eee7df73efb9f7dcfbe4863314e31dd0be29c5e8f4ee85f0dfa0dd60c442442b9da1c0236fae2c442042b963bf44e4bf09b53b45a1f7d61cc5e1dfa4f4399f3fc4cd2cd160012435c440223ba82feab2abfaac03847)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k3 : CertifiedGoal nine := ⟨g3,block_compact (ts:=decode 1 0x4422217) (out:=[g4,g5]) (by decide +kernel) ⟨k4.valid,k5.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k7 : CertifiedGoal nine := ⟨g7,(fork 0x4422007 ⟨(fork 0x4022007 ⟨(certified 219 0xa71f8a71fa7697f14e3fab2f307b0f4801fffa74733bfe4787f33c3fee8e65fc8f0fe6787fb2e3f959a1c97111cc332b1803ffbb10e7f911cc0d4600ffc46f84393bfd928bfec945f9d928bf10e44bf93adb259643ced0d22fee600fffd3ce34fffab3b989ffb3a3fee8e65fece8ff6947fb523f95d05a4400ffdbb437e237c473083ff6875a1ed0e3bb48f8b6dec596140011df6e15ffb70bfb7bf17df36d13abffeb10e065f8bab5a02249001fff86731a40922c01ff8b00918b007fe3481191600ffd87e960a491600ffd87e9cdb6a6ac23e77c538fe698fc538feae8ccc0ede38d5001fffa74733bfe4787f33c3fee8e65fc8f0fe6787fb2e3f959a1c9714e2f223986668c01ffdab257c88e60623007feb21fc7e8087225fcf2db25975d682ba400fffc8f02fff5677313ff671e7fba3997f2478fed28ff6a47f2b290a1ff51da25fd64388e6107fed0fe3f6d0f6873476877f3077b16580900477db757fc5f7f6dd5ff17df344ceafffa9babab12c1123007ffea1c6ec8ff8dd91ffb532ff6a67bff314e23f3732f6ac9bcdcc8fd5919b9897fd616afe6db9f16d6b4b2cc5388fed0e18e3bfdda3e3ed37664ff36dcf891b34d960200105f6e15ff17dfdb857fc5f7c96b5a1231003ff2b239da0fab23b873eb4c64c3898cc9796b2040b97175663319bfc0cc1a45003ff09fa6aeac33884c001758e621c0cfd57565755d5884c001711385a3007ffe2270b4600fffcc4e1bf1386fc8bf409f44d924d1757c7f33c3fa1e1fd0f0fe5d66e5ff4d0cfd33c3fa1e1ff0d8fe5703c70392df89c37e06df454ca4916603f407e8e7e8067649a2d33edf7f6fbfb7dffd957fedf7c9d4fd189715f89c37e00132a9245ce7325fd6c7dfd14be270df8010b292458440883731386fc4e1bf76bac043924d1699d6270df8003f402eae9b8cffe9b8cffe89c73ffd3707f9fb8adee4b24fa1cfd08b696b2ff5d5ffb7dffd957fedf7c9a0e6bff59393c0062945d5807da4ffb485fff6891ffb4b7fcd8faa9c5e9ae95f5b3254ff1d992fa49d35d2f429cc7d169664b2fb1d5ffef7fa1d7fef7c920e6bff535575619cbaabab1098806e621c0cd557562133005c426200b88444017),(certified 271 0x37c4b8fc1e8fe8d24ff7b583fe448ff9cac7f66927f7953fd527927ff249e2ac401fffd631fcaf6d16b21c29ac1ac4a007ffb21c1d912fe561c95d5e5975247fab63fd671fe648fe2f9c7f89b67e96347f2b0e4615f8670e0e4623e158717757cc5d5d1fcace3fddd4ffc4dd3f565c7fb2e3f9586fd1b6b7c3a37060007fe561c66d37716240310dc040023bbcfdf15ab96618cc01fff95d25c019803fff9223f8d6dc97face3f8564ec9326d400ffc68713b259936b007ff33f7296bfec22cb8f775972447f21c9700c801fff90e4b806400fffe488fe5e6b25feb18ff56c7f15ec871643ccfd4c461ffbeacb1109802e8f7c8cacbfa3df47be4633482318c01fffae644f5fe3349f5ff99a3590e08fd0388474401ff95872bf4d965a9bebab2efaeaca398920491600ffc18048c5803ff12408c8b007fe561c305248b007fe561ce6d6d35611c49cbf89397fd9547f9d0a70230bee2ee48ff54c7fc5613fa923fe1b1fd8447fc523f95d0a712720bfe0c3d9c47b123fd131fe97dc1ac2007fff4247fbbdb3f5e74ffbb63f95ec92c2a736fe049ca590cc007fe24e777ffc93933a6ee2c880621b964b70aea9803fffabee0ffa1f72f3ffe28f17fd9c19abfff6947f537927ffb4a3f95f127a14fc49dc4b7e853f612b09007fe23f5d82ceffe25be5ff9e98bf7bfd88bfeca5ffbdf27429c08c2fb8b2ae2ff88e27a53ff2201886e38e41feb27a55fe853d18c8afc9e883fc9e957f192ac3f51da1b4400fff65566e69698b1101802eba80d5b2eac49cbf89397fa1cc8ff9d9f567d2b70be0024e1549800ffc37c2eecb3b3eacfa56e17ca14e0a938ab8e46c01ff88785f5965000215cd389eb3eacfa2b72bff4090ff29385564b007fe4d42ed8b090008ee60f7427e6e91ee867f15dd0b2e9600ffcaa70d52801fff1271ba33ad73659c9f76551e1429cf704fe3742ddc33986b09924c01ffb6491dff30d60cc92600ffc8db8c3a442ff6c92e853f12709ae247fc8c7231201886e5000215fb215ffd908d3ffaeffbdf39508ff5d4005decbab28e5f75d58672bbaeac23b3df14e3f67bea3594ffcc4f48f8a717cd37741bf8ddd35f84f48fa69196b9b2cd9e8291feba33fd3441b8661c86143cc9803ff5dd11f87218343cc9803ffe5fa44849feb43a91eb92dfb6a47fd0ce46420310dc264042bedbabfcd5585464c01fffacfdf8bef9a259d5fff5961c0eb5d756a18224600fffd4388e647fc47323ff92a8ff3c9554fec9554fe029c1513001ff8dac47e0d1cc21d2801ff8c385dd96792aa9fd92aa9fcb3f4523068e610e9400ffc48c2facb028010ae74bf5daabc442fece1cce1cce1a4003ff2e18368801ffb3869000ffd9c97e78d0ad8b108008ee11cc09fffb70aff346b29ffacfdf8bef9399643f5b32afeb6655fd6cc5d98c803ff52399635b30be2e6135e5aea058705e565d59aac66ff0ab0691400ffc27ea6bab0ce2130005d639c7)⟩),(fork 0x4420007 ⟨(certified 243 0x1be25c7f32c7e2bce019003fff0f3823ffd4347fb363fde31fdac63fd6337fc5717d590e53593d95003ffd90e0ec94aed400ffc4ceaf2cbaa23f83bc3fe271fdb4a3fda51fed28fe57b6b7c0afb3aa23f8b9a3fe26e9fb62c7fb4a3fda51fcafad16b471ff5a2bc4d637269007fe1cf4cdc580884437010008eeaa23f9736647fdbd98fcef0ff89c7f4b523f95e3d13b2467ff61564ec97652f7f9ac93790bebeb2cfe057b0ab6c87d8557a7b25f6157ca8b2e9625fc9db73596b223f8ac1e046400fffe8f8ff87c7fc9a3fa5eb1fcaf6fbfc8a9fd94bdfc217bbacb0108006e022110dcf1eb70d7687017493a3e3fac78ff47c7fc3e3fe5d1fd05625c65fc939d889fc20ff30108006f36c7f9b60bffad9c7f36c7fbb63f95a91fc57ef4ae4fec67bb1110ffee1a6fc06cf7331679c040023ba3df47be8f7d1ef9587b2febca35ac871732fb21c1ac9063fe1a7579659ec0aed98db21ed98bc3d92f6cc7b2c6b4b12fe4bdb9acb13580ffc042001b80884437347a4f4b0f946827fd6583c1bf467c26b0e8c0d1803fff587b1789aca30801ff87463aff4be89ac1ec8801ff8a6d333160110435c040023ba9bbbab2eeeeaca39a61c0ed7775611cc30e077ebbab2baeeac23d2fdf1271cfffb48bf1271cffe7038e60e45f7bf40e45f038e77bf5d8e7def490b4e91664e4f2727aa7e8fa9478976eda2c880223b99393c9c9e6e8bc1ba2f132df345c47f7bfef7ee7effbdf26b3b26ffa947960e4de9befd4a3c0df49d22cf9cd7f82b81fafc15f39ae07e80d169d22dd399393fb7ebaa51fb8eb527022801ff8a4e47c8eb36d16440111dccb5d2e0e45f8e8b13d1a83937e392c9e8d49c1ea5fa5559648b88eb27278003542eeaf693fed217ffa5fbea9c5fe6dd374149e660bacef80bacef8dd3744cb35d96202110dcd768c24ff28539ba1f5c3099010ae776179756424ffd34ffa6bab2117f977618fe24ab980080477161c20ffff63abfee7effbdf24839affd4d5dd58072eaeead439861c0ed577562130005d639c7),(certified 87 0x5df10e3f27be3bf7cd3a990e1990b4803ff04994669d4c87c7557b1d56326652cd003ff63aabc8cb73596681131dc8833b43ad0e5a1c2b926461110dc040023bb9f7dcfbe47df73ef935a990e2c8702b9466b43b4ba27e8ed1d56982fc16b919a044c77204cc3b4ba27e8ed1d40eeb991044057010008eea6beeacbafbab28e4f7c4ccbfd331f8871f90c6571998444373b4396875a1c2bb7d7164411005dcfbee7dfddfbee7df24319cbd1dfa2717877e8102c19984443730ed2e1d12be1da07c3b4ba8538ed18ed14fe12565a62c882200ba82fbab2abeeac03847)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k8 : CertifiedGoal nine := ⟨g8,(fork 0x4420007 ⟨(fork 0x4020007 ⟨(fork 0x4220007 ⟨(certified 275 0x32fbe22e39ffc4b1923ffc4b1923ffe6e9bff374dffb4e59fff69a61ff60cdffb063f856e3f5b22f01964804b007fe59207c70dce9164d31fd6747f0562e4f196339f858c5e22efb68b4cf17df245cbfe9a7f8bef98b26ffc5937fe91967ffd22987fd0337fe818fe15e75b22f02c903e59207c4edce9169a63fd231fc8f0ff4647f0562e4f296337a96337887b6da2d33ac5c9e06c384942beaf8fbf9285fff2fbe18c653ff28f8fec263fe68c9fabbe3f8ad4b8bc05f3185cd1fc15f8fd012de61320215d54c7faa60bffae98ff89b22ffaa2e3f8aecc2f0dec6bb30c7fec358a9b6b62c004023bedb2bfc8d4615193007fffa69fe2fbe496cd7fea6abeac039755f56a1c4b189ff12c627fe9632fe657d01170cbfe0ca5b3459b7400ea4cd16440111dead8ff5447f4e2e3fb4e3fe7171fe251fdb4e3fad28fe557b345936cd16440100de2fbfb66bfd34ff17df266e4f1fe0edd648bd965c73ffcda887f91e1fccf0ff49cb86d1003fff23c3f99e1fc57a29c08fd648b088100ee53f7d57b3458880007734beacd19a001ff83be8952d9a2c880201ba802faba2e33ffa2e33ffc835fd2c65feed8ff7447fa5ecb89cf6b3007fff5447fce112ffd523fac063f8ad4b88fc00f6633abe8298e1bf00653cc800200bddb1fee88ff5447faa23f98a47f15f8fd002bbcceafa0f1fa009ee190004017028010af66c7f9ac5c4efffcd62e277ffe888feee5cadfff9747f57747f159713c17ae90487f83edb5b167b7d0572ece1ce90487f828d73120090ae210011df6dd5ffb6e6d3ffd34ff17df25dcadf3c7eb9f406b99af2d4517d58072aabeac33884c0017),(certified 160 0x45cbf88b97fc835f97171fc911fe8b9728c2007fff240e7f5647f527927ffac63f8afc7e88b905ff061ecead8ff3447faa23fcd11fc0afc7e811e667e3f404a31d111fd6738564401fff86738abffd67383feed8ff71c7fb8e3f8aff457b6c87fc177afb8b1200806e2401005e2fbfb66bf21fbf17df31447f8a23fcd11fe288fe057e3f408f333f1fa02518c638bfc480201bc5638bfebf1fa025ecc8c0600b8900401752c5f5622e5fc45cbfaac65fe9632ff76c7fba23f963a5c222600fffea88ff9c225ffaa47f580c7f154c6757d000189e60401005eed8ff7447faa23fd511fcc523f8afc7e8015de6757d0f1fa009ae181004017280010af66c7fb223fcd62e2afffa223fbb9717fe5d1fd5dd1fc565c4f1d2090ff067a8cff656ed958e90487f8234131100912e120011df6dd5ffb6e6d3ff05fbf17df372e8ff53c5f5651cbeafab0ce5757d5847)⟩),(certified 233 0x2ef8871f83dfa535f8015cc8705fa321c0c3799cc8718e3190e032b8651f1fe8f8fe8787fcd23fb71c7f5d31fcafec573bf4643ae59e10fd7d65890440371208802f4947fa463f89e1fd56c7f5631fea98fe578e8bc7451f80e32f7f9b2d9fcdc3578f7b66b2c204021bd671fc01582fd00537d7c598c71801692767c7fb323fd1f1fecf8fe8787fcd23fb71c7f0ae77e8471be09ff9890440371208802f6a47f00559990c77847fbb23fde11feb08fe9787fd563fb81c7f0ad1c6f815f5f716241100dc482200bda91fc5dd1fc155b37164c1d611feb08ff7847fac23fe611fe633dcbfb61c7f0aca385f031e66e2c886240b910c48570810086e79c040023bb9f7c8c8cbfb9f7dcfbe4a7efcca707fa914c3fd4847fa426ffd0d1fcadcfa321cb21ee59f321c590e17f779659a6319cfb46465d72cfa32328e9a801ff810b6bcb2c4c0223bfdf7e4f8fe03f7d35c7f4df1fe668fe576ac76ac47e6c62f1afa363178c7b66b2c204021b922c7f4d31fd3547f15dc9b4669007feb94a7f9726b1837d6c58afdf51fbf3547f270e65fd4847fa2a3f95873178dc97e1cc1dfe009bb6662cc398bc6e4bf0e60eff0c8c57e00d190c886242b804410d7010008eea9ccbbafab28e658703b5d7d5847)⟩),(certified 223 0x2be3b1ff77cb18fd22c7f01fbe9ae3fa6f8fe2b6beb631dfad915e2b2169007fe1df477b673647f0afdf574edff4019287c37fe8d3130818ee63e1fd0a62a7c2ffbc329e00077698a0414f7b4e49df163a200fffd5ddf564e7978b1d2400fffd2a6261031dc080223bda91fd055777c5cd51fc11a75c79fd5862210015c953ae3cfeeca8e015f462210015c080223bda11fd0557d7c589040437010008efb7f6fc1f7f6f940b1fd9c3fa298fe8b63f8ac9631f3fe0d630c870d7e8a96cca3f7d47efa98b3fb92073e7fc12453246f8d3ffd89bc649039f3feaca6f89bb4c442004bd251fd7cfdf159631f3fe1afd0c351dee1fccfbe67df4f167f61cac652e35003ff020ec3a263faf9fbff7df2b1632d1a801ff8263188db6b62c442002b80800477535df565d77d5947eef89597fa563f1a32fe9123f873b1fc0d1fc15fbe2accc4e563f4d71fc155f7716441010df6fedfa845fedf2a1fbe21f67bff71fbe79f7c559993ec1fe99d9bfe87d83fe298ff14c7f0561ac71d0d62f2c63e7fc0d7e8bfb66e2c882021ba82efab2abbeac03847)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k6 : CertifiedGoal nine := ⟨g6,block_compact (ts:=decode 1 0x4402007) (out:=[g7,g8]) (by decide +kernel) ⟨k7.valid,k8.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k2 : CertifiedGoal nine := ⟨g2,block_compact (ts:=decode 1 0x4402217) (out:=[g3,g6]) (by decide +kernel) ⟨k3.valid,k6.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k11 : CertifiedGoal nine := ⟨g11,(fork 0x4022007 ⟨(fork 0x4222007 ⟨(fork 0x4262007 ⟨(certified 221 0x2170b4600fffc4d90b44007ffe2170b4600fffece8ff93f7cef0ffb771fe7271fe591fdbb23fde91fc56170df85c37e7bd0eb256c5d9d1ff27ef9de1fd3938ff3938ff2c8fedd91fef38fe2b0b86fc2e1bf1b25bf3de8a592e62de3fbdff7bfef7fdeff642bfc985c37e170df8d87361c4aa95b1739ec7ebf7bef403592b62c000403b985c37e336485fea1715ff0a7361cd871f2a4cc5ce7b1fafdefbd760ae3fc07192e62c000403bbc7585c37e0361c2aa015d749c67ff42e39ffe938cffe9383fcdc7ea8b8431003ff55f4dac8334d400ffc21ed3765f632bffdeffbdf93ef935b35ffac5c9e005e94575807e3ef95f7f256ffe4adff31bea9717a9717add97d965a9724fe077b34d97b6caff8befc5f7f6e15fe496cd7fea6aabac3397555d6213100dc4d922ffe742e5c10b949b6b007fe26c8098bb3a3fe4fdf3bc3fa70b97fce172ff99c7f6f38ff7a47f15405b177747f33c3fa1e1fccf0fe8787f43c3fe191fc570643ab000ffc30c813164c04c598778fef7fdeffbdff7bfef7fb057e480b58b240b62e6c8fea80b62c440003b88800037250262e6ae3f5481316110020dcfde803e404c598778ea000bae85c1bffd36449fff42e0dffca2e3cfff35171b7fecc2c8e41934803ff0196c9765f63abffdeffbdf93ef92f296fb1dcfb1dcf8041c96d96a0a0bac03d1719ffd6c837ffa2e0ffa2e0ff352e23f0bd2be95f4043ac4d97b6eaff8befc5f7c90e4bf92ee56fae5d53fdcbaa7f39f40b994af2d4551758672aaabae73884cc017),(certified 155 0x217247ff89b2142003fff10b923ffdbbf6747fc9fbe7787fa2913fc2913fcce3fb79c7fbbe3f8ac9c9e09c9e13672d8bb3a3fe4fdf3bc3fd1489fdc31fef38fe4a3c11ffe2b2727809c9e1467c98b78fef7fdeffbdfec957f932727b6fd61fa198df116b96c5e2fdf59393c938a7f09c9e1fe72d8b110000ee64e4fe14e6dfac3f4670e14aba4c5e2fdf59393c938a7f027278839f262c440003bbc759393c061fa13d422ebda859ffd0b97fda859ff832e31ffe888ffb1197017ffd1e89fd111ff088ff9647f6ec8ff77c7f15dbd28b94fc053bcbb2c63973d3ffe9acb8269003fffa223fe4fdf3bc3f9de1feec8ff70c7f2b58c03eb7a002bde9596222011dfb155ffef7fdefc9f7c9a666bff52d45d601c45cbf95f7d4b8fd4b8fdb6737f86ce5fd61a72ff32c7fce2e3fc4a9feace8fe2b2be95f40012672ecb07ce0ff2c69cdff32c7f23c3f8b4a3f9587093f8afa57d03ef8fdf1fa78fd03e87ece9596166010df6dd5fe47292200ffff6dd7fb6eaff372e8ff53d45d6a1cbeaaeb9ce575575884c0017)⟩),(certified 210 0x85c4ff89b245ffc42e27fdbbe7ef40cad5b16617d1ef41cad33167c29ca14e10d6e98b30ef1fdeffbdff7bec7df2727d004aa56c592d5b1789ced7e802952662ccab8c015ad331789cf053a4fb829cea1588159a62cc3bc752b05d621713ff42e5fc42e27fd45cbfd1d1fe8ddcbfaddc7f4747fee2e3fcce3fb79c7fbbe3f8af66160019de5d962b7706b09803fff4c62e09b4c01fffd1d1ff27ef9de1fcef0ff7647fb863f959705ed9858005bbd2b2c080023bf63abffb1d7fef7d8fbe729d1fea5e0baca388b97f2befa971fa971fd5b1fc3673f7ffad9c7f3447fba493fc4a3fab3a3f8ad4b954401ff87741d6faecbab63f979c1ff3447f9a23fd8f1fcb4a6ff95ae8521003ff14392e3a5161637cd6581004437db757fedbafe2fbe490e25ffc93566bff53f15d739cbfaaeb0ce57d57584723ef91f7e27ef8971fa8d8fe2bce7bff0bcb1fc7371fa3331c0ff8ac4b95bfc12e2f161c41df5d9748c7f13c6ffc8d1fc54d1fc9278431007ffe5650e8ff8b464b86438643eaa2c64df3596400110df2995fe8f7d1efe542bfcd0b3abffea6eabac430448c01fffa871b323ff6cc1fe25c7f6967bff312e23fca73e6f44b82ff145abfb29cf87fb5cd9794eaff47be8f7f2955fe4b59643f1a326d7fd658c5870b599af2d78f463d06a5c57598ac66ff0560d22801ff84ed355d619c426000bac7)⟩),(fork 0x4020007 ⟨(certified 201 0x1172ff9088ff1172fe7f72cca401ff85f0bb62ec38ff46c7f19b380bffe838ff87a27f9247f57747fbba3f95845c2c91d600ffc2970b23a801ff872d5db1711cfee5994803ff0be17cc5d871fe8d8fe3bce5bffa0e3fdd91fd77c7fbcdb3f2b08b85923ac01ff82970b23a801ff873d5f31711cc3b6ce6ff9b63f8ad9c18c1803fff9a23fdd0487fe251fdb4a3fd9d1fed28fe57b6b5fe3adb5aff1d10bdd6c5ece707fece738ffe2b39c26ae9803fff59ce3fbcdb3fbce3f92bcbefffddb1fcaff56fb6fa6707fedb73919007ff53f431c58723200fff6fa5f7b998bb3533fa363f8ace70630600fffe888ff76867f79c7f251e174401fffde71fcae3adb67c7425f7d316640310dcc3c5f7f6cd7f17df05fbe482ed8b18e2ff88f16a61febb8461f88eae112318803ffd8458d5a6b62c840600b9d8a70001a85b31629c897ff88e354e2bff59a359efca359efc475708918c401ff8635972434ccc58040c89730eb8e8155b2bac45cbf95f7d4b8fccafa2be95385f0045cab1723600ffc3b42eecb30e127f15f457d15395f0045c1d58b91c007fe25616d65850004373abee4223c18c2ed25003ff04d0cd3ccc3849fddb2b0e803f2c3182bb49600ffc2688d946140010df6dd5ffb6e6d3ffdb75fedbabfcdcba3fd71d003af65759472fbabac3395dd5d611c3be1df12e3f518ca7fe61d15143ac9400ffc25c5e145c9e6644317fb4d3910e8ffb6541a1d64b007fe0523a5188080437ca657f9aa30a8c9803fff47bf950aff34433abffeb0c381d6babad541123007ffea1c46b23ff7088ff11ac8ff9dc22a7f5c22a7f3bd1b188fcc84469200ffc47c2eecb310b42007feb8454feb8454fedc45806358469400ffc5642dacbf4e11ac09fff94eaff346329ffa3dfca45f9398643f5ab2afeb5655fd50889a401ffa618d1d13509af2d71d018706a565759a8c66ff1460d22801ff84ed4d5d619c426000bac7),(certified 121 0xbbe4f7c77ef8575cbefffc471fea51cfed0a7faa323fd211fcac9c7bf821c5eff918711f57765911c7f88e3fe4fdfb463fa5211fcac9c7bfcc870c8710e2f7fc8c38c9abeb2c882021be2fdfa323fc9879fc8f1fecd3c5ffbc63fb58c7fab23f8aee5d5eff972b5ff5d6f899eebb2cf65b3f83158bb2c200200bcdb1fead8ff33c7f99e3fda4b9fda91fc2bb9757bfe12439664d400ffc5384f56401fff3adf287ddd6595c5fe1001005d7b23207493007ffebd91816bb4800fffeaf7b033d8c01fffd5ef614631803fffb4973fb4a3fda51fe8d8fe57b23007edcc28c2007fe990f321f6e5d4ffec8c1b3fe56fb6acb3e14ee14ee14e1856cacb0800802e441310dc882021bb9f7c8c8cbfb9f7ee5d7e7e54d118c801fffaee5d5f2a6c3f0b974646200ffc8c38e9a6bb2cdafa07562ecb0800802ff2a688c6400fffd72a2b118c96fc64918fe4a8aa7f231907318c801ff91872db4cd6599b8df1b92fcdc97e6be83d8c5eac95965321215c882021ba9beaeb2efabaca3991870435f575847)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k12 : CertifiedGoal nine := ⟨g12,(fork 0x4420007 ⟨(certified 227 0x5df27be3bf7d3647f95fbea963fda11fda423fd0f1fc5698c194803ff0438bdff09fabbb2d31c7f327efda31fda423fd211fc5698c194803ff990e990e21c5eff86cd5f596441010dd43c7f91e6ffb7ab1f979ae91ffb963faab23f8af5e8b95effae48f0efd77659ebd00c383b6ebb2d53c7f59ae0ff9ba3fddd1ff058feacc8ff66c7f2bb95efe067dd765808400370810802edc71a7ff88bc97fd933261ffdbcc8fc5eb8fef165491007ffed591fc2bb14e990e1a4cc919ff14e38ff990e3a7adacb2f38591007fffb8e415ffede8909ffb7991f83ab97fbc59524401fffb5647fab23f8aec53a6438d73454803ff14e38ff990e3d7b9acb29a090ae441010ddcfbee7df73efdcbafcfcaa5ff592ba2a7fc11eaeecb3d7a0187076dd7658cc607fc042001b8408401718732bfeb95158b1203faca8aa7f1992be19756d659104043753775d65ddd7594732c381daeebac239a87033f5d7595d75d611f2fbf926bf1171cffe22e39ffcc5c9e2e4f6db9f22fa23413317278b93c01461388e62e4f1727b6dcf845f4488e662e4f1727800aaddcc5c47317278b93c00a6df4c59100447778f17df8befc5f7f4d3f931727f4c23db1be6c38126976c59c2fd85fa009209ba731727db1adb308fb6347ecc23da69c73ae711cc5c9eb6c9bc68b91f1b0fdbf4edfa3952d98b385fb0bf4004d1cdd398b93ed8d6d9847db1a3f6611f629cd34e41d9b98b88ef1d62e4f000cd0baebe3efe5f7f256ffa9717f9db4371ad400ffd3534469e675608bfcab045febb68adc6b5803ff13480946202010dc5ec20fffedb2bfe2fbfb70aff24b66bff53575d601cbabaeb50e6a1c0cd575d62130005d639c7),(certified 91 0x57fbbe1ac7e01fdf23cc9baecb1208802fb7f6fedf2763f24799375d962411005d4a1975f5d651fbbf4ac7e2565fc763f204ca132208802e43993773164411005c9be98b3308886e61f6fedfdbf07df2405ac59056b16112201dc813284c882200b888000373d90e6c870096119ec873643f7477436fc60011225cc3a82faeb2a4c03847)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k10 : CertifiedGoal nine := ⟨g10,block_compact (ts:=decode 1 0x4422007) (out:=[g11,g12]) (by decide +kernel) ⟨k11.valid,k12.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k13 : CertifiedGoal nine := ⟨g13,(fork 0x4420007 ⟨(fork 0x4020007 ⟨(fork 0x4220007 ⟨(fork 0x4260007 ⟨(certified 178 0x25d13ff4ba5fc4ba27fcdefa041c32ff831935b166f7d0083865ff06726e62de3d591fcb5839dff2d60e27fdb838ffb838ff128feda51fc2ab6b62c9732200806f5647f6e0e3f99e3fb7071f9de1ff138feda51fed28fe2ab6e62c99b98b2200806ef1d1efe512fd1efccfdf24a92c593b5b16220000de678ff33c7fa378fc5b8389ffa67cfead9a6b2b4a3f8abdad8b088100eea3f7d56d6c588800077347a00464d6c5910040373d14e68a70b14e1a5d998b99e3fccf1feb71cbfd6e397fb4a3f82bd14e68a70097eccc58440807751fbeab6e62c440003b9a3d0009c9b98b2200806ef1d401775d0719ffdb92fe8383fe974bfd591fea78fe5da1c222600fffe678ffdc1c7f8947f415a8711f803b98cc5e876526fc02d9e64001005eac8ff33c7f370e3f99e3fd9b1fc15ec24fe000436ccfb216dc858002d9460201215fd3e532bfc8c74a7fe8f7f2897e4ba85be368087335e5a8a2eeb00e555775867),(certified 123 0x6fdf12e923ffc41c73ff897491ffea363fd1b1fe488fe7b5ae9cfc08a19de31fd0560e4f1974e7e1745e20ea35111fd2447f02b07278cba73f02e8bc43ddf316f1d1ef920e5fd1efccfdf2cdfbf9bf7cf7ef9eeae93535003ff03a86757c7f4158393c9744e9a801ffa637c5d178d3a8d2447f1efdf02b072792e89d35003ff4c6f82e8bc6bddf316f1d60e4f0261c24a15dd66f7c37efdc2dff0c74a7fe3cfdf5911fe39b8fd056a1c5e02f98e918fe13c3faad2cfc15d1822ff07665cb3f434938ab6cc404021be52abfc8d685464c01fffa3dfca757f925335ffa9aaeeb00e5d5775a87)⟩),(certified 223 0x1072ff6e4bf1072feb5711ffe2fdf51ab84bffdbae8ffbae8fef1a07ffa4278309003fffaae3f8ad4393bfc0f6aed8b0e4ba2dfff17ef893871b3ffedd747f55c7f527927ffac63f8aca8701c871a007fe0ff57cc5987ab23fd4f1fc3d20e13ff99e3f90a78947f415546409d0f1fec78fe19570e3ffebb5c1ff87b21ff9147f6e28ff76c7fbb63f95e5321ff03bebb62c880201b91004017ab23fd4f1fe6a3cfe678fe05577cc590e743c7fb1e3f876b8abffd76b83feec8ff7147fb8a3fdd91fcac5b825ff041ebe62c880201b9100401730e8f7f2897e8f7f3be6278ff33c7f0718737fc4f1fc853b423fa0aaa3204d5b8bfc880201bec3d0bfeaabb62ccc0600b910040176d61cdff13c7f14e1cbfc4f1fe8b8fe0ae85380031f0ce8538001984626e07fc000242bcc1e95ff5ed125f0008356cc58880c8970000912e61d4b177588397f7befa871fd2e97fab23fd4f1fcbb438444c01fffccf1ffb838ff128fe82a98cc5e800159e60401005eac8ff33c7f370e3f99e3fd9b1fc15ec24fe000436ccfb216dc858002d9462001215c280021be532bfc8c74a7ff94cbfca657f92760ff53c5dd651cbeaeeb0ce575775847)⟩),(certified 171 0x57fbbe01fdf59a3f337ef8803ae4cfed0f0e0c56385138c624002bde31fd5571fc553191e607638e7ff9ba3fddd1ff028fed851fecb8fe2bca8603fe087d7765890440371208802e2bf7c1e512b09007fe0329a76447f415e51347f06133c32db5d963120005c00ad6439643821de67942b2c87024b863cfdf79fbe6787fbca3fb5147f0af6856a43d4321ff079ebeb2c482201b890440172208086fb7c8cd2ffb7c9d8fc94f7d4439fdc76688e09a0930d271d5f1fd4d31fc553198cd1800627989044017f3ef8333a171a401ff80d669d0b1fd05667498d200ffc144cf11b6d7658c480017bdc3faa7efbe7efa4e8fe2b1d2323a6bf63a3a453fc742c5b332334b8334b86bf63a466811400ffc1d651840048572208086ea78cb6328e618703b5d775847)⟩),(certified 144 0x11df19fbe18c7e5d1fa058fedbf7c401cf2e7f6478705231c289c60210015e6d8fe82a98d57efaafdf55fbe4cc7e4dbf7d9ef8803963cfec4f0e093e385138c042002b94fdf4154c6a48cbaeeeb28e33f7e918fc48cbf8da5fd47ef85f7c2fbecbf7c853a3a3fa0aaa38a63ffa9affdd57ecbf7cfbef8aaef98b30eabf7d57efaafdf35fbe4a9ad62cf7efd77ebbedbf7c8539b63fa0aaa31100006e21e65bffed547f887997f59fbe7bf7c15cc871747cff867e8ebe89bf0cc3a82eeeb2abbbac03847)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k9 : CertifiedGoal nine := ⟨g9,block_compact (ts:=decode 1 0x4402007) (out:=[g10,g13]) (by decide +kernel) ⟨k10.valid,k13.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k1 : CertifiedGoal nine := ⟨g1,block_compact (ts:=decode 1 0x4400217) (out:=[g2,g9]) (by decide +kernel) ⟨k2.valid,k9.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k15 : CertifiedGoal nine := ⟨g15,(certified 1 0x107f)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k16 : CertifiedGoal nine := ⟨g16,(certified 1 0x107f)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k17 : CertifiedGoal nine := ⟨g17,(certified 1 0x107f)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k18 : CertifiedGoal nine := ⟨g18,(certified 1 0x107f)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k19 : CertifiedGoal nine := ⟨g19,(certified 1 0x107f)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k22 : CertifiedGoal nine := ⟨g22,(fork 0x4422217 ⟨(fork 0x4022217 ⟨(certified 47 0xd7df1072fe5f0f63fa463fac20e044a003fffa1a3f823c3fd211fcadafa1262618c8c007fe20e55a5003ff0f9b7ca2d390fc8c74d7fe8f7d1ef94e0feb75fa0857e0ab1be37c6fbdf7defbe5cc07fc8c74d7fe463a6bff47be5383fafafa06401fc155f62ab9ce783f41d187463200fe11bbb455867),(certified 291 0x5ef8a71fa5f7e858ff22c7f5651fc0af8fa273107f91c7bf845cd6d1619ecc7f69c7f5a51fcad9c3e3d74adf0db5afe12fb724582d38ff6747fb4a3f95ec2df0ce1c13f6f88b010888ef17dfdb55fc5f7e2fbe5b83fa9bfaab3b68c087bfaab28e24e5fc49cbf89397fa963fcdd1fed38ff32c7f2d28fe2babe93d27b57d1bace1cdcccbf9539bc3e669b8ba3a3fd9d1fc67dcbfd1d1fd7647f0ad57e957ebb29a4d200ffc4f7b16bfaafd20fb65c5d1d1fece8ff7a3e7f7a47f5e91feef8fe2b55fa55fa54fd55fa2076f28b010088efef7fb157fef7fdef98e0feb55fa0856f2ab59fbe24e5fd538ff6957e6d3f432e03a2007fe197003fe8d38ca5c19862c01ffd54e0619400ffcabe832e0c7faa736fe94db9acb393eecba3cabf400e6df5658480c0173bdc3865c074400ffc32e007fc5a9989f491a70b6a007fe032e0c7f9b58cce4fbb2e8f08d39efc045b7d7161203005cef70e236e316703e05e1c2dfa315be68b393eecba3db2ea9fc0856fea2c240621b8c804437090008ee2c381ff37329fff3ab0fffdef98e0feb55fa368c105ef2ab28e66d1810fdf55619ce3885c4ff885c4ffb77dbbe64f49ebb1cffbd0daad24592b7116020011dfdeffbdff7bfef7cc707f52b6156b3f7c42e27fdbbea2e5fe8e8fe5b391ff4c62e61ffef48febd23fde71fc57b30b28b8dbfc570dfb74a2e77c68db95975747faba3fe2b1feae8ff87c7fc3e3fe291fc57b30b00aedc98baba3facf71fe2b1fcc563fa1e1ff148fe57b30b00aedf28b090008ee120010dd5c2ffe6561fffbdff7be6383fac76329047f0515ec2aca3b3df1172ff96ebf52e3f9b63f9634e1cfff298cb8b4ccc01fffcd11fd63c7f24de2ac401fff8acafa2be95b01c318b007fe11c37e52e6f55fa52e6f29f3e565d1b1fef48fe7787fa223fddd1fee78fe15fe3b0fc232e049400ffc232e049400ffcc765fbf9d04ff9739f262e6ce3fbd1f3fab39c5a4801fffde91fd7a47fabe3fddf1fcacafa2be82afd0bf3f9458480c437090008ee8e17fed321ffed30bff17df2dc1fd7a7d29047f04f7ecaae739a9047f033feeaac3388044017)⟩),(certified 237 0xdf12e3f50e3f05e31fdac63fd631feb18fe5625ca4d200ffc4b8bdff13b56dc582f16cfda923fd631feb18fe576ecf0dc53f825c291600ffca1c3cff8f7a66e2c042842b9ec22d1d54337f06b28cf61168eeba2daf6a19bfb5d16315b9acb010a10ae71d00c9075847fac23fd611feb08ff9847f20abaef8b010088ee71d35e80cc93ac23f8562f2ff5847fcc23f905703c700aff3010088ee0212215e8f8feb39c11fff46c7fa363fe1b1fc82bf7a7633c0127ad98ba363fd1b1fc779caffd1b1ff0d8fe57ac7f15fbd3b19e63ebb5d6042f733160214215c000200b8080047747be8f7d1efa3df29c1fd71d02ad7f559bafd023ebfaaca38bdf14e3f4befe77ccd58daf5af422b2e08158be2eae8feaae3fcdd1fecd8ff6347f5a51fcafa597b6c6ff059dabe2c882223bc5f7edefc5f7e2fbe5b83fa9bbeab32c823f81bf77d5651cc8e8c4d0791d17958799007f2b33e3976b6ab38fd1c5ef8a71fa5f7c158c7fac63f8ad9e992ab053949a401ffa38d7f19f34dc59f740fa03e8015d6cacbb3e3fd9f1fcef0ff4747f02bdbe8df5fab7c01a76998bb3a3fe4fdf3bc3fd1d1fee88febd63f8ab6e98b0088a1ae020011de2fbf17df8befc5f7cb707f537dd56646411fc0efbeeab28e619047f2c384ffbbaace39bafd2c383bfebaac402200b88844017)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k23 : CertifiedGoal nine := ⟨g23,(fork 0x4402007 ⟨(fork 0x4422007 ⟨(certified 217 0x17be29c7edac7f571a7fb9ec1ff3347fae763fbb8d3fc4e9fea9bc93ff926f156200fffed28fe57d8cb19fa12f60d625003ff35fb72cdfc331897fd3e957abcb2ec68feb523fd0d1fd0f0ff9a47f4bce3f95e75d8b7f4fa15fb3b3e3f96a47fc3e9ff9a3e7eaec8ff7647f2b77a3b16fe748e0c000fff4fa3069bb8b1201886e020011de6e8fe2b672cc319803fff2ba538033007fff34c7fb49a3aff6a47f0ac998c9936a007fe2b0e26632cc9b5803ffa5fbb6b5ffa5965f7bbacb9a63f90e53806400fffc8729c032007fff34c7fb3503aff6947fb3a3f8acd7e833f697e9618c41f7d5962213005e2fbe69d97f8befc5f7cb707f537d75664944f818f7d75651c49cbf89397fd9747f983d01b0bee2ee68ff54c7fc5613fa9a3fe1b1fd83c7fc523f9583d12720bfe0b3d9c47b1a3fd131fe97dc1ac2007fff4347fbbdb3f5e74ffbb63f95eca2c2a736fe049ca590cc007fe24e777ff97e933a6ee2c880621b964b70aea9803fffabee0ffa1f72f3ffe28f17fd9c39abfff6947f537927ffb4a3f95dcfd07b73f5c8b7c1ef622b09007ff07d761b3bff916f96be7a62fdeff632ffb297fef7cc707f5aafd042b65d589397f1272ff44391ff3b3eacfa56e17c77305ac400ffc1e86fa9ecdbf824e1549800ffd3d9b7f3a617d659d9f567d2b70be0a4e2ac9400ffc6a85df16767d59f4adc2f815271571c8d803ff1da17dc594000857090008ee727dd9747839d04bfc1ac60b72e4d600ffc1e85d615d5400ffeafa2a736fe78dbbacb393eecba3c6ca2c1edcfd0156df5658480c017161c0ff871917f63effbdf31c1fd6abf406411fc16decbab28e619047f037fbaeac339c712e3f12e3f5ab2fe25c7e2e359bfe288ff6620e0ccaca003fff5071fe908ff4847f92a3f95dba26fc31bf6e88fd7a15d134c8b007ffaf75e8dc37e2b1897fb744784b9bcf6dfc5966e17fe5130fff2897e8f7ca707f5bafd0c383b7e2eacd4d2e1948fa9a6f59007f0a9f6a6ac3388044017),(certified 173 0xdf12e3f1bf13f7cede867e9506969007fe09928cede867eec3abdb0eb19072966801ffb61d5e475b9acb340898ee4419ebd6bd35e84b24c8c2221b8080047747be8f7d3be8f7ca707f58cfd042d7dd59bafd023ebeeaca38bdf14e3f5b63f15f700c801fff87dc11ffeaa23fddd1ff128feda51fed29bfe2bf7a33f497b27b2a007fe6bf6e59bf8663295da801ff8afd5e59764c7f08787fcd23fb79c7fbce3fde71fcafb16f815f6764c7f18447fcd1f3f6e78ff79c7fbce3f95fe32d8ce3ffc65785ec6e4d200ffc39e99b8b0110886e020011dd64c7f2e48723ff449e7e8787fcd23fa5eb1fcad57e8998c8cfff4bac998cbb6d7bffca9bbc8df5f5967b98c7d2eb1afde9757a73197e975fbb2cb2d897f28adcd65ae98fe2b178119003fffac23fe611ff488fe98b47f2b69fa2fb14fedb5efe117ddd65808400370110886e6abf5daabd7a0309275847f5611feb08ff9847fd3e3fa0ac43ccbd0fd3f513f841fe6021000de8e8ff47417ff5bb8fe8e8ff8747f2bd63f8af6fa6727feb3dfac887ffb5537e0377b998b3ce020011de2fbf17df8befc5f7cb707f5377756659047f037eeeeaca39bafd4c383bfaeeace3f47)⟩),(fork 0x4420007 ⟨(certified 299 0x37c4b8fc8fbf6eabf002b19fb5d49fa055bccc67e8d71a4fd0195c32b08ff5847f4bc3feab1fdc163fb0a8fe57060e64d71a4fd6533c24fafacb1208806e2411005eb38ff5947ffdfbeb3a3fad28ff6547f2bd865ec328fc6e65eff3a9b3f9daaaf1e76cd6584080437b523f802bae801dbebe2cc6b8c00b493bc23fddb1feb08ff7847f4bc3feab1fdc163f8564d718571be0abf9890440371208802f7ac7f00559990c788c7fc363fe231fed18fea787fdda3fb92c7f0ad5c6f815f5f716241100dc482200bdeb1fc61f1fc155b37164c1da31fed18ff88c7fb463fea31ff758bebfb72c7f0acab85f031e66e2c886240b910c48570810086e79c040023ba3df34ccbfa3df47be5383faa7330c823f81bf75f5651c45cbf88b97fc855f97171fc911fe8b9728c2007ffe9ecc7f5647f527927ffac63f8acd7e88b905ff061ecead8ff3447faa23fcd11fc0acd7e811e6666bf404a31d111fd6738564401fff86738abffd67383feed8ff72c7fb963f8aff4d7b6c87fc177afb8b1200806e2401005e2fbfb6abf21fbf17df2dc1fd66bf410ac5f5622e5fc45cbfad997fab32ff66c7fb223fd111fe888fe5e71fc56a5cdbf88c382d62007fe6bf42f54b9b7f29736fe50ef33abe82b85962007fe6bf5b7d3f6d76ff8fd70c080200bddb1fea88ff7447faa23fe70897fea91fd055777c59d5f4002b20c080200bddb1fea88ff7447faa23f815666757d000ac630200802e5000215c240023bb721f99da5fd67efc5f7cb707f5bafd02378beaca39bafd023fabeac339c7),(certified 99 0x2ef8871f977c398fd3347f0bc3fa8c8fea423f8ad3a9cc77e5b62f4b9a5a401ff8cf471b6746c7f5251fd655b7fd0064a5f0dffa34c4c2063b9af87f4298adf0bfef2da78001dda6281053ded39287c58e8803fff5777d5939e9e2c749003fff4a989840c77020088ef7ac7f4155ddf1745c7f0469d9267f56188840057254ec933fbbae38057d188840057020088ef78c7f4155f5f16241010dc040023bb9f7dcfbed7df73ef92e0feb49fa085aefab375fa047d77d5947)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k21 : CertifiedGoal nine := ⟨g21,block_compact (ts:=decode 1 0x4402217) (out:=[g22,g23]) (by decide +kernel) ⟨k22.valid,k23.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k24 : CertifiedGoal nine := ⟨g24,(fork 0x4402007 ⟨(fork 0x4422007 ⟨(fork 0x4022007 ⟨(certified 131 0x10389ff106322ffe20713ff37cf6dcfa2fa1156ad8b303eb6dcfa2fa1856998b3d34e1afd086b74c598778f17df8befc5f7c87ef96e0feb2e0a3fe0e5582eb10389ffa072fe20713fea0e5fe6d8ff46ce5fd6ce3f9b63ff7071fe251fdb4a3fd9d1fc5790eb2838dbfc5073be470dfcd2839df1fb79765cdb1ff630706d2007ffeb671fcdb1fec38ff6947f247dc218801fff8af21d6057067f88c1c124a007fe336fcacb020008ee8e17fed930ffe2fbfb66bf2dc1fd6ebf408d782eb28e20e5fdefbea1c7ea1c7f4647f0d5cfdffeb571fc8f1ff39d8fef18feaad8fe2b50e551007fe50e23f1b86fca1cdfa7d28737925bebb2eac8fe9d707fccf1fe678ff33c7f2d29bfe57d6eb2a872dbfe1b86fcce37ca1cde3aef9acbab23f87a0e57fcac96e0a8c01fffccf1fec38feb3a3f8aca382fca9739fe9f4a9739f8b9bfab2c280221b81004437370bff28987fe8f7c958cbf94e0feb75fa046fc575ce7375fa047fd575867),(certified 231 0xdf1bf13f7c2bce5f7ffe458ffdccc7f78d3fd55b1feb18fe566e3dfd50cdfc4b8bdff61fa2eeaeecb2458ff22c7f33c3fde51fd2b18fe566e3dfc67e927e89717bfec3f464d5f596441010de6d8ff56c7f9b513f9a23fddc88bff8947f6d28ff66c7f15e542bdff54337fca5affd0b7c62f75d967d4cdfdd4d9fc30ac5d961001005e8e8ff6747fa223fd111fef364fef58fe15e542bdff0925cb326a007fe2dc27ab200fffe16f943eeeb2cce2ff0800802f4447fa3d1357ffd69971432007fff4447fbb0e3aff79c7fbba3f8ac67e867ef6521a9007fff0b7c61f7d5967e69de69de69c30ad95961001005c882621b9104043747be69997f47bf950bf29c1fd4df57599a411fc0dfbeaeb28e22e5ff2191fe22e5fcfee5994803ff0be176c5d8b1fe8d8fe3367017ffd0b1ff0f44ff268feaee8ff7747f2b08b85923ac01ff852e16475003ff0e5abb62e239fdcb329007fe17c2f98bb163fd1b1fc779cb7ff42c7fbb23faef8ff79b67e561170b2475803ff052e16475003ff0e7abe62e239876d9cdff36c7f15b383183007fff3447fee760ffc4a3fb6947fb3a3fda51fcaf6d6bfe9f5b6b5ff4fa257bad8bd9ce0ffd9ce71ffc567384d5d3007ffeb39c7f79b67f79c7f25797dfffbb63f95feadf6df4ce0ffdb6e723200ffea7e8638b0e46401ffedf4bef7331766a67f46c7f159ce0c60c01fffd111feed1cfef38fe4a3c2e8803fffbce3f95e9f5b6cfd3e85befa62cc80621b9878befedaafe2fbe37df2dc1fd7a7d03ab657588b97f2befa971f995f457d2a70be9ccdbf93988fd9ea7336fe1172ac5c8d803ff4e66dfce285dd96657d15f4a9c2f8ec545ff62a2fc22e558b91b007ffd8a8bf2fa17d65850004373abee4323c30e007fe432a7f29711f8bd14b9b7f276dd7659d5f72191e187003fc0ae0925003ff3b2117e47dbbacb3abee4323cd3ebb2117e76422fc67b7d596040310dc280021b8bd81ff0f48bfedb2ff6d97e5b83faf4fa29047f0517b2baca39a9047f033fbabac339c7)⟩),(certified 145 0xbbe5df5d8fc77ef9cbb37f0333cce5d9bf819b75d962411005dcfbee7df73efdcbafc9707f5ec147fc1aa866ebf408fafaeb28e37c6fc4fdf51b1fde7efac78ff78c7f6b18ff5447f15973065200ffd50cdfc4b8bdff0cbabbb2d42c7f0cf0ff7947f6b18ff58c7f15973065200ffc67e867e89717bfe1b357d65910404375511fe689bfedcec7f7720947ff078feacd8fe2bd3e950cdff297bff4223c53f5dd967a7d150cdfd30e1adbaecb5911fd67383fe8f8ff87c7fc9e3fabb63fddd1fcaf297bf819f75d96021000dc204200bb75c69ffe20f197fd92b1987ff9a073f17ce3fc49b524401fffb66c7f0af2fa19fa17a4ac6467fc5b8e3fc67e8f1eb6b2cbee164401fffd5c3857ffb722309ffcd039f83b397fc49b524401fffb66c7fb363f8af2fa19fa3a1515200ffc5b8e3fc67e8f1ee6b2ca68242b9104043747be8f7d1efe542fca707f53775d6619047f037eeebaca39bafd2c383bfaebace3f47)⟩),(fork 0x4420007 ⟨(certified 279 0xbbe5df1dfbf4c8bf26c8fe200ec973fb4bc383368e144e3189000af8947f56647f15aafd02398cfae517e0393cc0ed71cfff47c7fc3e3fe491fdb923fdd91fc57fb6a3fdb9603fe0ebd7765890440371208802f4947f0716c745b1db68ac2401ff815a69dd31fd057b68d1fc4bb37f6a33c48db5d963120005c00ad27e927e821de67b66b24fd024b864dd1fe6e8fe7787fc4e3fb6247f0afacd6a30f72c87fc1f7afacb1208806e2411005c882021bb9f7cd2b2fee7dfb975f92e0fea78cd4823f819ec651c41cbfdba2fc41cbfad5c47ff8bf7d46ae12fff6f563fef563fbc681ffe909e0c2400fffeab8fe2b50e4eff03dabb62c39558b7ffc5fbe24e1c6cfffb7ab1fd571fd49e49ffeb18fe2b2a1c0721c6801ff83fd5f31661eac8ff53c7f0f48384ffe678fe429e251fd05551902743c7fb1e3f8655c38fffaed707fe1ec87fe491fdb923fddb1feed8fe5794c87fc0efaed8b2200806e4401005eac8ff53c7f9a8f3f99e3f8155df316439d0f1fec78fe1dae2afff5dae0ffbb23fdc91fee48ff7647f2b16e097fc107af98b2200806e4401005cc3a3dfca45fa3df77be5383fac3828ff83958bbac41cbfbdf7d438feaacbfd591fea78fe5da1c222600fffe678ffdc1c7f8947f415a8736fea1cdbf94388fc6a8736fe50e6dfc8acc662f4eca5dbfeeca4dffbd3b2976ff8e73cc080200bd591fea78ff33c7f99e3f96947f15edba2fc6dba2ff6dd17edb745f8d3bccc5e80ae0bf0ae0bf0fee1810040170a00086e9c87e66697fca45fe522fca707f5bafd02378bbaca39bafd023fabbac339c7),(certified 39 0xafd7d663f0d63f44d1ffd93f8803a26cfef27e82b28e134e3010800af4747f4159d937f03398f6fedfdbe4ec7e4383fae60a3fe0d523375fa047d7775947)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k20 : CertifiedGoal nine := ⟨g20,block_compact (ts:=decode 1 0x4400217) (out:=[g21,g24]) (by decide +kernel) ⟨k21.valid,k24.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k26 : CertifiedGoal nine := ⟨g26,(fork 0x4402217 ⟨(fork 0x4422217 ⟨(certified 161 0x6990bed90fb21c985adcd400ffc34e9d8ab3990e187ea603b35003ff0a5bb6aad3bf96ebfc7561ffe3aaff1d57e48e607fc91cc0ffc5f7e2fbe5b83facae82fc6d07987e9999f13ed6d5580c08857008110ae61a7f027beeaaedef8b71f8d0e5ff61d87feae07ff64abffdeff63affdef98e0fea6eeaace989636d2e23f4ce883fcb2168a007fe6745e49799aab50eb1c49cbf89397f6ef8ea67bff0cb8dffd90afff7bfef7fdef98e0feb24c38255ae2aeaec8ff8aec2b319803fff5bb23ff57647feaec8ffaa716ffc9a67e7fff995518803ffff7be6383fad474b851d0652801ffa90b45003ff51d03e455e98ab50e623a5d5691f11d379520945803ff0dfda6aae73884440171008802e6d90bef1fbe3f4d80b1400ffc30e768ab17bea5c7f90cc3ffc8661ffe432fc9bb03ff17df8befc5f7cb707f5a7417e23a0f69f74fa23db6aab008110ae24e5fc49cbfb77f699c1ffea2e367fff642bffb197fef7fdef98e0fea5ba2aeafbf57df521c8ffd10e47fe88723fea9c5bff16d9f9fffdb628c401ffffbdf31c1fd62ba5c08fd0c85a2801ff8ae81f1aaf3455a8734dfa21d23e9d1919047f0a5d9aaae73884440171bea1c7ea1c7e76e934003ffb749a001ff8d0b626191600ffc4b9b7f1570bf22ca1c18fff9b893ffa721f9aba6bff47be5383fadd7e8217ea2accba23f17465d1ac803f84dfa155739c422221b88044437),(fork 0x4422007 ⟨(certified 177 0x30d3fe9f41fd7dd56754051600ffc16eeeeab05fbe2dc7e2dc7f36c7e7fd2ba398590801ffa8e6030600fff6fa23980e191600ffffa519fe466b0311600ffc07da398190801ffa9f6e6b2cd65b2fae8b5b56157fd57e81f5b0e395beacb018090afd92affec957ffbdff7be6383fadb0e075aeeab3aba355d1782697aba2f137d3755a8758e71cca80a2c01ff82ddf5d576f7c5b8fc6872ff6f7ef47c3fea75b9d9fff219adc5a39d4007fff7a3e69fffdd5647fef43c5ff2660eb148e8d001fff8aff611faf7f611faf41bb01c318b007fe39fa23f3e5659ac0e5c13d850ff9cfd74bac0e37c6eb7d596200110dfb255ffd30bfec75ffbdf31c1fd4dd755999d18ce883fc11a77cce8bc5af35d56a1d63889c91ffe227247ff89f7ccdc9fd72b37278253865ff37278d127622db0e5c57fe6787f43c3fa1e1fd5ca703ffa6927e99e1fd0f0ff86c7f2b8226fc0937cf7e8f7e8dc9f565c17e6e4f2272e845996dc37e16dc37efd6918007fe5b70df8fb67622c882023bedf7ff695ffb7dfdbef9ae0feb372780dc9e372787550b2afae567ffd72b3ff13efd2398affea98fe31d39effd6569caffacad395ffaf46b37fd4f4b91ffc523fe291fcacad390fe049be569c1dfe52729f9efd8126f95a7077f961b72b2cfee16e9547d1f7ee12f82759eacb1000086ffb0afffd55fedf7f6fbe6b83facd98c04eb56558071272fe24e5fd538fe87323fe0fdcc1ffe5f71f86469c5bffd1d1feea243fc95e17fef3243feaa8fe56693899ff1a4e267fd57d0a9c47ff4b7eafa24e65fca9c47e60e7c2cb313e823823185803ff752df13e89f4ce524401ff93d6f8b2c400023b8b8c07fca399484c01ffff2a30fffdef98e0feba84823f81fbd5956a1cc4823f819fd5d5739c422200b88044017),(certified 167 0x37c41cbf88397faca3fbcfdf9223fc911feb18ff58c7fac63fd631fcacde84b949a401ff8970b90f4803ff1cf53f45d191fe478ff8bf7e488ff43ce1cfffa923fd631feb18fe56f7d1bd0972934803ff08389958b007fe40e96e8b110810ae43195c62212215cf5e803edf5c588840857b323f876b897ffa323fd111feed8ff76c7f5df1fcabaf68bb323fd191fe6572ff76c7fbbdb3fbb63fddd1fc55ddb45800510d7ab23fcd91fe688ff66c7fb363fd9b1fc2b05fa05fa107be68b000921ae220111dd1efa3df47be8f7ca707f505fd5661a7f027abfaac03984f9be833aefaacc9a4b815dd7d56e3f7c4dc73ff89b8e7ffeb65f9d3d4d62f4d62fa7a26b1782b0e33d6e68b6c0f1562007fff8ac7fd81e0ffac173f02b01fa03c9e04ddbba2c440223bedf7c9372ffb7dfdbef9ae0feb3727800c50beab85fbfd685fffad6ffb8fdf3fb958ce0f0ac381c4933334e3065397bdc3891a7035a801ff8969ca462801ff887d9751f4d3c667f72b1f7297cac381edbeb8b0a9010ae0121005ff655ffec9ff6fbfb7df35c1fd4d5f558073268c087abeab50eb1ce3f47)⟩)⟩),(fork 0x4402007 ⟨(certified 179 0x37c41cbfbdf7c4b8fc8632b8ccc2221b9ebd35eb5e84b6fae2c882200ba3df47bf94ebf47be5383fa82fbab30d3f813d5f75601cc34ff37d07f5ddd5990c051600ffc17eebbab71fbe26e39fffad97e26e39ffce292cdb18be258e6c62f8a4b38963bf5cfb6fa4b5a748b337279b93c03f42cdc1e265bb68b220088ee66e4f37279358bc1358bc50b7cd1711f6fbfb7dff64ffb7df35c1fd66e4f0006a85dd5c2fdfeb42ffee3f7d5b8bfccce0d7f9df427d0dee1999c1aff13c3817dbbacb1010886e677d010b7d5960321005cc9798c019926698e65c00eee326fae2c064200b84c80857001008ee0d3841ffffd957ffb27fdbef9ae0fea6aeeac039a9047f033eaeead43ac738fd1cc9a4b86248f9349bf4fa310b68735803ffd3e929ada6acc34fe04f775d582fdf16e3f05fbe23d94ffcc17e89e801fe598c16f49ac01ffa8c60d6b0aed5600ffc2deddd65982fd1af5463e94581fdbeacb1081802fd92aff36eca7fec7dff7be6383fadb0e075aebab3aba355d178190b45003ffaba2f1a7d35d5a8758e71ccda4b96248f9b49bd57eac4048c5803ff55fa496da9abb7be2dc7fb0ebf16e3f6eab23feb31a1c199a5001fffd931fec38fe48f1fda51fe888fe576d5897f19fa9d591fd7a0f47744c322c01ffebdd7a3b1897fb6ac8f9bfbf8b2fb255ffef7fb255ffef7cc707f53757566674633a20ff0b2168a007fe6745e38f9abab50eb1cdd7e861c1dfd57562111005c402200b88844017),(certified 155 0x5df16cbfbefdf1332fe99a3fc5279fc4f1fca4a3f8ab3313b63f5191fc155f7716441010ddcfbee7df3763f73ef92e0fea0bbeacc34fe04f577d580730d3fb61c1fd75f5661a7f027babead67ef8938e7ff10e648fff10e648fffa3e6ffd1f37fef4967ffde8a87fdc737fee38fe15abd4c62f018646012c01ff864607c72dce9165151fd77c7f0564e4f187339f81cc5e22efb68b4cfef7c9272fedbf7fdef98e0feb272781318bc2ba15f57b49ff690bffacfdfda55f85d11fc1591970591003ff07a083bcef58febaa3f9b8cb82c2007ffec423f8af6fa011df5f177ac7f187a27e0af6fa004f7ddc584c80857001008efd90aff23b329ffb6fdff7be6383fa9aafab00e6ebf408faafab50eb1ce3f47)⟩)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k27 : CertifiedGoal nine := ⟨g27,(fork 0x4402007 ⟨(fork 0x4422007 ⟨(certified 239 0x61a7f61fa10ebeaeb30d3f813ddd5d79dfcef8a71f88e653ff3cea3821fe0a7179a7d126dd7659e751c10ff069f436b7759679d034fa0edbeacb2001886e202010df6e15fe6d994ffe2fbfb72aff2dc1fd698703ad75759d1d1a8e8bca42d1400ffe8e8bc66f4d5d6a1d639c730d3f813df55d69df4efa5f7c538fd5747f15f73dff81ed8fe3a38fd199ae07fc5629cadfe0a7179b0e20efaecbb4e3f91e37fe888fe2e88fe4a3c218803fff2bfc958a29c0d4801ffa8a7063fefc95ff4a3c8fdf3596b0e3fd1d1fd71c7f5dd1fc5693f449fa6c385fbfab2c404221b90004437db857fc5f7e2fbfb72aff2dc1fd4dd575995d18ae883fc190b45003ff2ba2f1c3cd575a8758e217247ff88b1850800fffc42e48fff6efd9d1ff27ef9de1fe8a44ff0a44ff338fede71feef8fe2b27278272784d9cb62ece8ff93f7cef0ff45227f71c7fbce3f928f047ff8ac9c9e027278519f262de3fbdff7bfef7fb255fe6383fac9c9e00b822c803ff10ea1175ed42cffe85cbfed42cffc19718fff4447fd88cb80bffe8f44fe888ff8447fcb23fb7647fbbe3f8aede945ca7e029de5d974447fd8c5c152007fff47a27f4447faf46337fdd91fc9183c4bff8aede80096fcacb111008efd8eafff7bfef7e4fbe6383fa96a2eb00e22e5fcafbea5c7ea5c7edb39bfc3672feb0d397f99e3fe7171fe254ff56747f1595f4afa2973794b88fc470df94b9bc52e6f23339765cda98bffba2e09a400fffd61a72ff33c7fb2470ff59d1fc5657d2be8d7e8d7e8ae09a401ff952e0618d003ff152e0618d003ff35b3e56585980437470bfc8e524401fffed930fff6cd7e5b83fadd7e811bd45d6a1cdd7e811fd55d739c422200b88044017),(certified 117 0x2efbefdf16cbf8871f90265099104401721cc9bb98b2208802e4df4c59984443730ee7df73efb9f7dafbe4b83fa82faeb30d3f813d2601cc34fed8707f5dd759950145803ff05bbaebad67efed2afc49c73ff8938e7ff327279393dd8e7cf7a22413327279393c01461388e64e4f2727bb1cf87bd11a3999393c9c9e002ab7731711cc9c9e4e4f0029b7d316440111dde3fbdff7bfef7db7ef98e0feb27278006685d75ed27f59fbfb4b7fd538bfcdba6e8293ccc9ae0bf01db75d960121005cdba055c326eeb2c024200b937d596212110dc404021b832e107fffb215ffef7fb255fe6383fa9abaeb00e62411fc0cfabaeb50eb1ce3f47)⟩),(certified 151 0xafd4c7e2997f12b2ff9bf7e8fbf47df81a3f90a757c7f4155472547f4e98fc39d8fe068fe0afdf155df31661f6fedfdbe4f7c8707f505ddd661a7f027abbbac039869fd30e0febaeeb30d3f813dd5dd6ef7c435923ffc45c73ff886b247ffaae8ff5747f9a63f9ed6359cfc09219e251fd0562e4f186b39f81ac5e22ea35531fd34c7f02b17278c359cfc0358bc47ddf316f1e2fbe48b97f8befd2fdf2dc1fd62e4f003822c803ff10a85775f1f7ddefe4adffc945f93747f5d31fe3a38fd056a5c5e02f98c2c78fe0aaf31010086fb6eaff23ab29ffc5f7f6e15fe5b83fa9aaeeb00e6ebf408faaeeb50eb1ce3f47)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k25 : CertifiedGoal nine := ⟨g25,block_compact (ts:=decode 1 0x4400217) (out:=[g26,g27]) (by decide +kernel) ⟨k26.valid,k27.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k28 : CertifiedGoal nine := ⟨g28,(fork 0x4400217 ⟨(fork 0x4402217 ⟨(certified 195 0x6b21c6919a46561d615bd19007fe5667c80c16d567321c5491f2c8e60cfcb0e2aea66ab31192eaa48f88c9bea812766b007fe5872074d3559ec0b34803ff05bbabaac5b8fc5b8ff55187fe6e67a7ffc5c637ff64abfcd1cca7ffef7fdef98e0feb2c381d6abaacd768cb1a5d634baed17ac48a39cc5803ff5da2f26fc1355884c40371098802e2111005c402200b8884401709986b61cc01fffa998346400fffe9190cffe07231ffe91915ffc6fdfb915fb9f7dcfbe4b83fae64388c8c8c8d87ecc28734803ff3333e414ad2ab11723fe22e47ff21dc1ffe1170d349803fff52e37f84fdf8befedbafe2fbe5b83fac03fa20d3f807f4399765566d911f9464bf8fd6c09d9a801ff86cd3355619cc564ba8648f8ac9be8602462c01ff807f485cd355626e39ffc4dc73ffd5a674fff0c718ffeadc6fffd957fedf7f6fbfb7df35c1fd66e4f0d7d261c30a565570bf7fad0bfff5adff3699dff0c737ffecabfff655ffb7dfdbef9ae0feb3474b89e9a3a6f0756a6aac339d312c35a5c6b4bd312bc6a408c62c01ffd312bc9ae52556213100dc426200b884440171008802ea760ae6400fffd4ec11ac801fffa9d8269003fff53b068c801fffd2b22bff41fbe8f7d1efa3df29c1fd7b21c56465647a7dd8407ff4fa32cb62ab3f1fa25923ed9187067e01fd1773355589b8e7ff1371cfff43d81da400fffcdec34d2007ffea4e1461803ffffd957ffeb2ff6fbfb7df35c1fd66e4f06e4f1b93c38a5c5570bf7fad0bfff5adff26d9dff0c737ffecabfff655ffb7dfdbef9ae0feb2574b8ba4ae9bc1c5a6aab0ce75746a1d2f43a5c47ed0c8118c5803ffaba2f24b93155884c40371098802e2111005cccc88fc66466646abf438407fd57e8e9b42aac5b8fc5b8ff69dc1ffea9c0dffc3438a24c01ffff64abffb255ffd8ebff7be6383fa9baaab325d3f7f8974b92e9711fab20799d178f5e42aac426201b884c4017375fa087eaaab1098886e211110dc402221b88844437),(certified 241 0x24c4ff89313ff4997f37dfa02d865ff0652d9a2cca00552668b220088ef35c7f99a3fc431fe918ff9db1fda11fda463fa908fe557b345936cd16440100ddcfbfbbf7c8fbee7df25c1fd4017d5d6c67ff5b19ff8d31fd265fe8b8ff4347f91a3fc8d1fcac63f8ad766dfc23982d62007fe93f45d5d9b7f2ecdbf931bccc680dc2cb1003ff49fa8be9b72bb7fc79b864001005eab8ff3347f99a3fccd1fe38e60b18801fff82bca65802dbebe2cc6851c636d13f86924c800200bd571fe668ff3347f99a3fd991fc15e532c016df771663428e303424dc64001005c0a0042b884004778dfbe46325fc8fbee7df25c1fd61a7f02728beac03990e2ff81ad55f5619cc8717fd30e136abbab10723fe20e47fe8383fce838a7f50714fe4e8ae60b58801ffa8c66be87b36fe683843a5003ff0f66dfcf985f59679d6e3aed90bff6fd76fd2b869000ffcae1a4003ff5725f97742b62cf3adc75db217fedfaedfa57207f8ae1a4003ffdc75795942e62c260086b88400477083813ffd07efcd617f4efa3df29c1fd737d01a7f6c385f2b2eacd3230a21481cd800ffc256a6bab0ce22e47fc45c8ffd0397fa073dffa971bfc27efc5f7c8eacbfc5f7cb707f5807f4510145803ff00fe8a32e2eacdb23018800c6003ff089a6aeac3398c4051600ffc17eeabab11b85a3007ffe2370b4600fffcc6e1bf1b86fcbbf42df44d924d176847f3bc3fa5e1fd2f0fe5d68e5ff6e1cfd3bc3fa5e1ff2e8fe5714c73632df8dc37e034fd15b29245985e1c2f0ea7a019d9268b4ced3f7da7efb4fdf236e2ff69fbe7383fac6e1bf0007e805d5d4719ffd4719ffd1b8e7ffa8e0ff0db8dfe569c5fed3f7c8db8bfda7ef9ce0feb3727800c528bab00f0bf7fad0bfff5a23ffad6ffb381fffb2affdbeffea2ff6fbe6b83fa9aabab0ce61047f02feaaeac426201b884c40171088802e2011005c442200b88804017)⟩),(certified 251 0x4589ffa2cbf88b13fe7531814c32ff830935b16753180530cbfe0ca4dcc5bc79aa3fc431fcb5a627fdba63fee98fed08fed211fc2ab6b62c9732200806f3547f8863fc4b1fdba63fc9fbf68c7f6908ff4847f155b73164cdcc59100403778fb7ea117fb7e0fbe4383fa802eeba98cffc658fea60ffa2cbfcd51fe658fe5db30889803fff8963ff74c7f6847f415accdbfaccdbf96623faaccdbf9666dfc7ecc665d32a176ffb2a137e8f4ca85dbfe38cf32000802f3547f9963fc4b1fe258fe5251fc5772a8bf172a8bfb9545fae5517e34ef332e806e0bf06e0bf0f6e190004017f4e5c1f91d25ff6fd422fc8707f5869fc09ca2eeb00e7ebf408eaaeeb0ce7ebf4b0e0eeabaeb16c8ffd6c1fe2d91ff3ad8a7f56c53f9afa1ccdbf83988fc9e87336fe36c1a4803ff0e66dfcdf85dd9675b14fead8a7f35f4652a2ff29517e36c1a4803ffca545f9770beb2fd385b027ffc6fdf98c2fee7df3763f25c1fd6d87034fe9870ba56575996461603ade8d003ff093a9abac3388391ffa0e0ff12e3fa6cf7fea1c6ff41fbe8f7d1efe53abfca707f5cdf40d3fcdf42e9715d6699189813b35003ff087a6abac339cc0b34803ff05bbaabac44e168c01fff893185a2003fff11385a3007fff77c7f33c3fa1e1ff6078ff39b8ff4d8fee1b1ff158fe2b1386fc4e1bf36fa1e64ad8bbbe3f99e1fd0f0fe9cdc7f9cdc7fa6c7f70d8ff8a47f1589c37e270df898cb7e6df456c97316f1f6fbfb7dfdbefedf7ff655fe6b83fac4e1bf002e0916801ff899402bae9b8cffe89c73ffd3719ffd3707f869c6fffd857fedf7f6fbe87df35c1fd64e4f002f4a2bac03ed27fb3efed2dffda5bfeae07ff642bffdeffbdfec957f98e0fea6aabac339bafd023eaabac426201b884c40171088802e2011005c442200b88804017)⟩)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k29 : CertifiedGoal nine := ⟨g29,(certified 285 0x40c8bff9d165c116526dac01ff89320262e4a8fe1787ffdfbe9c597fce2cbfd5f1fd9be3fce11fc55016c5cd51fc4f0fe4787f13c3f91e1fc8f0ff4447f15e423ab000ffc2ec813164c04c598778fb7f6fedfdbfb7ea0d7e4383fa8002eba2c1bffd03127ffd160dffca58f3ffc30c77fcb83fdbfb7cbbe4383fac34fe04e14175807a58cffe8306fff4b07fd2c1fe18c6ff0e0fd57efaafdf248cbf9d83fafd7e8119545d619cfd7e811d555d739cc8717fc30e136aabab14c8ffd1674fff0ec63ff8530d52600fffcb18dfe5c1f9a325ff6fedf21c1fd698750e2ff961c3495595661918a4b94970c290e6a007fe18b41355ce713675ffe8982d3007ffe5f0838f3ffd5b1dff41fbe8f7d1efa3df29c1fd66c60d3fa61c2c85615741c67ff41c67fe50e31ffe89987ff0839dff41fbe461913fe8f7d1ef94e0feb2b23056148735003ff0952a62ac3399646064b8325cb0a439a801ff866c5255739c40e75ffe8d82d3007fff37c5ec34d2007ffea6c2da2003fff09fbfb6cbf8befc5f7cb707f581c65841fc0e30d217055d1719ffd1719ff94b8c7ffa3661ffc22e77fc27efcdb0bff17df8bef96e0feb332306600c5003ff08529a2ac339a646164b8b25d30062801ff85ec4c55739c45c8ffd039d3ffc1870d34801fffa838c5ffe1038a24a003fff061ca12007ffe13f7f6dd7f17df2dc1fd601fd4c20fe01fd0ea5d45599327eff1325c992fb067e15348555ce73d841fc0c6eaaab10dc2da4007fff88c7f3bc3fa5e1fd2f0fe9787f4bc3fa5e1ff2f8fe57e7d03b20045f9f7fcfbfe7dff3eff9f7fcfbfe7df3dc1fd61b8ebfc00474002ae91c1bffd23837ffbbefddf7c337141fff334e2fff3eff9f7fcfbe7b83fac6e1bf001da1415601ea38cffea38cffd6fbe1b7063ffc28e2893007ffe569c5fe569c5fed3f7da7ef9ce0feb3727802d4aa2ac33c2fdfeb42ffece19ff863831fff0c7063ffffb2afffd957ffecabff6fbe6b83fa9aaaab9ce643dfc0afaaaab109988ee213310dc426221b884444371008886e221110dc440221b88800437)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k30 : CertifiedGoal nine := ⟨g30,(certified 3 0x3f5fa086aaaab)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k14 : CertifiedGoal nine := ⟨g14,block_compact (ts:=decode 1 0x1) (out:=[g15,g16,g17,g18,g19,g20,g25,g28,g29,g30]) (by decide +kernel) ⟨k15.valid,k16.valid,k17.valid,k18.valid,k19.valid,k20.valid,k25.valid,k28.valid,k29.valid,k30.valid,True.intro⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def k0 : CertifiedGoal nine := ⟨g0,block_compact (ts:=decode 1 0x1) (out:=[g1,g14]) (by decide +kernel) ⟨k1.valid,k14.valid,True.intro⟩⟩
theorem excludes : Excluded nine (rootGoal nine) := k0.valid
end CompactBranch9
end

section
open SmallEnds CoverCheck CoverInputs BalancedFamily

theorem CoverResult.noSeven : NoGap 7 3 := by
  intro n h live balanced zero s big small
  obtain ⟨x,param⟩:=seven_root live balanced zero s big small
  exact root_sound CompactBranch7.excludes param

theorem CoverResult.noEight : NoGap 8 2 := by
  intro n h live balanced zero s big small
  obtain ⟨x,param⟩:=eight_root live balanced zero s big small
  exact root_sound CompactBranch8.excludes param

theorem CoverResult.noLoss : NoNineLoss := by
  intro n h live balanced one loss edge s big small
  obtain ⟨x,param⟩:=nine_root live balanced one loss edge s big small
  exact root_sound CompactBranch9.excludes param

theorem CoverResult.balanced_count : OMA.R_oeis_a164735_R1.H1 :=
  exact_remaining.mpr ⟨CoverResult.noSeven,CoverResult.noEight,CoverResult.noLoss⟩


theorem CoverResult.zero_free_impossible : SmallOrbit.NoZero := by
  intro n h v bal zero
  obtain ⟨s⟩:=source v
  rcases zero_extrema v s bal zero with six|seven|eight
  · exact six_impossible v s bal six.1 six.2
  · exact CoverResult.noSeven n h v bal zero s seven.1 seven.2
  · exact CoverResult.noEight n h v bal zero s eight.1 eight.2
theorem CoverResult.one_zero_iff (n : ℕ) (h : SmallEnds.Hist) (one : h 0=1) :
    (OrbitRules.live n h ∧ OrbitRules.balanced h) ↔ ∃ b c d e z : ℕ,
      h=BalancedFamily.row 0 b c d e z ∧ n=BalancedFamily.width 0 b c d e z ∧ ¬(b=c ∧ c=e)  := by
  constructor
  · rintro ⟨v,bal⟩
    obtain ⟨⟨z,a,d,b,c,e,⟨⟩⟩,eq⟩:=BalancedCount.h1_iff_exhaustion.mp CoverResult.balanced_count n h v bal
    change row a b c d e z=h at eq
    subst h
    change 1+a=1 at one
    have a0 : a=0 := by omega
    subst a
    refine ⟨b,c,d,e,z,rfl,?_,?_⟩
    · exact v.2.2.2.1.symm.trans (rotate 0 b c d e z).2
    · exact fun same => v.2.1 ((fixed_iff 0 b c d e z).mpr same)
  · rintro ⟨b,c,d,e,z,rfl,rfl,apart⟩
    exact ⟨(live_iff 0 b c d e z).mpr apart,⟨rfl,rfl,rfl,rfl⟩⟩
end

theorem OMA.solution : OMA.R_oeis_a164735_R1.H1 := CoverResult.balanced_count
