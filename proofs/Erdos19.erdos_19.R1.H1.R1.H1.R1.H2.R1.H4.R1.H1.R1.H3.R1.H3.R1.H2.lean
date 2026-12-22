import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1


/-!
The seven high points each have six blocks meeting another high point and two
blocks meeting only one high point. The five low points determine the possible
projections of those two-block rows. For each projection, the remaining high
points at a low point form a matching of high pairs.
The high rows use lexicographic order to remove equivalent labelings.

The finite certificates list the proper colorings of these configurations.
Every certificate is checked in the kernel by accumulating the point mask
already used by each color.
-/


section

open private Block Space Frame CriticalCore E2 highPoints deg inc volume Colorable IsProper counts
  Frame.size Frame.linear Frame.cover Frame.size_le Frame.card_le Frame.has_four
  CriticalCore.sub CriticalCore.degree_le CriticalCore.uncolorable CriticalCore.erase_colorable
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1

open private IsLinSpace.mk sum_inc_card_sub_one_eq_11 kempe_color_hits_partner_12
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1

open private incident_sum
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1

namespace E19SevenHigh

open Finset
open scoped Classical

private lemma pair_unique {L : Space} (h : Frame L) {a b : Block} {v w : Fin 12}
    (ha : a ∈ L) (hb : b ∈ L) (hne : v ≠ w)
    (hva : v ∈ a) (hwa : w ∈ a) (hvb : v ∈ b) (hwb : w ∈ b) :
    a = b := by
  by_contra hab
  have hsub : ({v, w} : Block) ⊆ a ∩ b := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact mem_inter.mpr ⟨by assumption, by assumption⟩
  have hcard := card_le_card hsub
  rw [card_pair hne] at hcard
  have := Frame.linear h a ha b hb hab
  omega

private lemma through_sum {L : Space} (h : Frame L) (U : Block) (v : Fin 12) :
    ∑ b ∈ inc L v, ((b ∩ U).erase v).card = (U.erase v).card := by
  have hdisj : ((inc L v : Set Block)).PairwiseDisjoint
      (fun b => (b ∩ U).erase v) := by
    intro a ha b hb hne
    rw [Function.onFun, disjoint_left]
    intro w hwa hwb
    have ha' := mem_filter.mp (mem_coe.mp ha)
    have hb' := mem_filter.mp (mem_coe.mp hb)
    exact hne (pair_unique h ha'.1 hb'.1 (mem_erase.mp hwa).1.symm
      ha'.2 (mem_inter.mp (mem_of_mem_erase hwa)).1
      hb'.2 (mem_inter.mp (mem_of_mem_erase hwb)).1)
  rw [← card_biUnion hdisj]
  congr 1
  ext w
  simp only [mem_biUnion, inc, mem_filter, mem_erase, mem_inter]
  constructor
  · rintro ⟨b, ⟨hb, hvb⟩, hwv, hwb, hwU⟩
    exact ⟨hwv, hwU⟩
  · rintro ⟨hwv, hwU⟩
    obtain ⟨b, hb, hvb, hwb⟩ := Frame.cover h v w hwv.symm
    exact ⟨b, ⟨hb, hvb⟩, hwv, hwb, hwU⟩

private def single (L : Space) (U : Block) : Space :=
  L.filter fun b => (b ∩ U).card = 1

private def double (L : Space) (U : Block) : Space :=
  L.filter fun b => (b ∩ U).card = 2

private lemma double_degree {L : Space} (h : Frame L) {U : Block} (hU : U.card = 7)
    (hs : ∀ b ∈ L, 1 ≤ (b ∩ U).card ∧ (b ∩ U).card ≤ 2) (v : Fin 12) :
    (v ∈ U → deg (double L U) v = 6) ∧
    (v ∉ U → deg L v + deg (double L U) v = 7) := by
  have heval (b : Block) (hb : b ∈ inc L v) :
      ((b ∩ U).erase v).card =
        (if v ∈ U then 0 else 1) + (if (b ∩ U).card = 2 then 1 else 0) := by
    have hb' := mem_filter.mp hb
    have hh := hs b hb'.1
    by_cases hv : v ∈ U
    · rw [if_pos hv, card_erase_of_mem (mem_inter.mpr ⟨hb'.2, hv⟩)]
      split_ifs <;> omega
    · rw [if_neg hv, erase_eq_of_notMem (fun hm => hv (mem_inter.mp hm).2)]
      split_ifs <;> omega
  have heq : (inc L v).filter (fun b => (b ∩ U).card = 2) = inc (double L U) v := by
    ext b
    simp only [inc, double, mem_filter]
    tauto
  have hh := through_sum h U v
  rw [sum_congr rfl heval, sum_add_distrib, sum_boole, heq, sum_const, smul_eq_mul] at hh
  change deg L v * (if v ∈ U then 0 else 1) + deg (double L U) v =
    (U.erase v).card at hh
  constructor
  · intro hv
    rw [card_erase_of_mem hv, hU, if_pos hv] at hh
    omega
  · intro hv
    rw [erase_eq_of_notMem hv, hU, if_neg hv] at hh
    omega

end E19SevenHigh

end

namespace E19Compute

abbrev Mask := Nat
abbrev Pair := Nat × Nat

def bit (i : Nat) : Mask := 2 ^ i
def hits (m i : Nat) : Bool := m.testBit i
def meet (a b : Mask) : Bool := a &&& b != 0

def lowIndices : List Nat := List.range 5
def highIndices : List Nat := List.range 7

def points (n : Nat) (m : Mask) : List Nat := (List.range n).filter (hits m)
def lowPairs : List Mask := (List.range 32).filter fun m => (points 5 m).length == 2

def highPairs : List Pair := highIndices.flatMap fun i =>
  ((List.range (6-i)).map fun j => (i, j+i+1))

def smallQuads : List Mask := (List.range 32).filter fun m =>
  (points 5 m).length == 2 || (points 5 m).length == 3

def hasSubpair (m p : Mask) : Bool := m &&& p == p

def singleLarger (qs : List Mask) : List Mask :=
  (qs.filter fun q => (points 5 q).length == 3) ++
    (lowPairs.filter fun p => !qs.any (fun q => hasSubpair q p))

def singles (qs degrees : List Nat) : List Mask :=
  let large := singleLarger qs
  List.insertionSort (· ≤ ·) (large ++ lowIndices.flatMap (fun i =>
    List.replicate (2 * degrees[i]! - 7 - (large.filter (fun m => hits m i)).length) (bit i)))

def layouts (n : Nat) (xs : List Nat) (ok : Pair → Bool) : List (List Pair) :=
  match n, xs with
  | 0, [] => [[]]
  | n+1, a :: as =>
    as.eraseDups.flatMap fun b =>
      if ok (a,b) then (layouts n (as.erase b) ok).map ((a,b) :: ·) else []
  | _, _ => []

def rowKey (r : Pair) : Nat := 32*r.1+r.2

def sortedRows (rows : List Pair) : Bool :=
  decide (rows.Pairwise fun a b => rowKey a ≤ rowKey b)

lemma layouts_sorted {xs : List Nat} {rows : List Pair}
    (hxs : xs.Pairwise (· ≤ ·))
    (hs : rows.Pairwise fun a b => rowKey a ≤ rowKey b)
    (hperm : (rows.flatMap fun p => [p.1,p.2]).Perm xs)
    (hrows : ∀ p ∈ rows, p.1 ≤ p.2 ∧ p.2 < 32 ∧ (!meet p.1 p.2) = true) :
    rows ∈ layouts rows.length xs (fun (a,b) => !meet a b) := by
  induction rows generalizing xs with
  | nil =>
    have hh : xs = [] := List.eq_nil_of_length_eq_zero hperm.length_eq.symm
    subst xs
    simp [layouts]
  | cons row rest ih =>
    obtain ⟨a,b⟩ := row
    cases xs with
    | nil =>
      have hh := hperm.length_eq
      simp at hh
    | cons x xs =>
      have hm (k : Nat) (hk : k ∈ [a,b] ++ (rest.flatMap fun p => [p.1,p.2])) :
          a ≤ k := by
        rcases List.mem_append.mp hk with hk | hk
        · simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
          rcases hk with rfl | rfl
          · exact le_rfl
          · exact (hrows _ List.mem_cons_self).1
        · obtain ⟨p,hp,hk⟩ := List.mem_flatMap.mp hk
          have hq := (List.pairwise_cons.mp hs).1 p hp
          unfold rowKey at hq
          have hpb := (hrows p (List.mem_cons_of_mem _ hp))
          dsimp at hq
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
          rcases hk with rfl | rfl <;> omega
      have ha := hperm.mem_iff.mp (show a ∈ ((a,b)::rest).flatMap (fun p => [p.1,p.2]) by simp)
      have hp : a ≤ x := hm x (hperm.mem_iff.mpr List.mem_cons_self)
      have hx : x ≤ a := by
        rcases List.mem_cons.mp ha with he | he
        · rw [he]
        · exact (List.pairwise_cons.mp hxs).1 a he
      obtain rfl : x = a := le_antisymm hx hp
      have hh : (b::rest.flatMap (fun p => [p.1,p.2])).Perm xs := hperm.cons_inv
      have hbx := hh.mem_iff.mp (show b ∈ b::rest.flatMap (fun p => [p.1,p.2]) from List.mem_cons_self)
      have hrem := (hh.trans (List.perm_cons_erase hbx)).cons_inv
      have htail := ih ((List.pairwise_cons.mp hxs).2.sublist List.erase_sublist)
        (List.pairwise_cons.mp hs).2 hrem (fun p hp => hrows p (List.mem_cons_of_mem _ hp))
      simp only [List.length_cons, layouts, List.mem_flatMap, List.mem_eraseDups]
      refine ⟨b,hbx,?_⟩
      rw [if_pos (hrows _ List.mem_cons_self).2.2]
      exact List.mem_map.mpr ⟨rest,htail,rfl⟩

def rowLayouts (qs degrees : List Nat) : List (List Pair) :=
  layouts 7 (singles qs degrees) fun (a,b) => !meet a b

def remaining (rows : List Pair) (v : Nat) : List Nat :=
  highIndices.filter fun i => !(hits rows[i]!.1 v || hits rows[i]!.2 v)

def highMatchings (rows : List Pair) (v : Nat) : List (List Pair) :=
  let xs := remaining rows v
  layouts (xs.length / 2) xs fun _ => true

inductive MatchTable where
  | leaf (ms : List (List Pair))
  | node (zero one : MatchTable)

def MatchTable.lookup : MatchTable → Nat → List (List Pair)
  | .leaf ms, _ => ms
  | .node a b, m => if m % 2 = 0 then a.lookup (m/2) else b.lookup (m/2)

def matchTable : MatchTable :=
  .node (.node (.node (.node (.node (.node (.node (.leaf [[]]) (.leaf [])) (.node (.leaf []) (.leaf [[(5, 6)]]))) (.node (.node (.leaf []) (.leaf [[(4, 6)]])) (.node (.leaf [[(4, 5)]]) (.leaf [])))) (.node (.node (.node (.leaf []) (.leaf [[(3, 6)]])) (.node (.leaf [[(3, 5)]]) (.leaf []))) (.node (.node (.leaf [[(3, 4)]]) (.leaf [])) (.node (.leaf []) (.leaf [[(3, 4), (5, 6)], [(3, 5), (4, 6)], [(3, 6), (4, 5)]]))))) (.node (.node (.node (.node (.leaf []) (.leaf [[(2, 6)]])) (.node (.leaf [[(2, 5)]]) (.leaf []))) (.node (.node (.leaf [[(2, 4)]]) (.leaf [])) (.node (.leaf []) (.leaf [[(2, 4), (5, 6)], [(2, 5), (4, 6)], [(2, 6), (4, 5)]])))) (.node (.node (.node (.leaf [[(2, 3)]]) (.leaf [])) (.node (.leaf []) (.leaf [[(2, 3), (5, 6)], [(2, 5), (3, 6)], [(2, 6), (3, 5)]]))) (.node (.node (.leaf []) (.leaf [[(2, 3), (4, 6)], [(2, 4), (3, 6)], [(2, 6), (3, 4)]])) (.node (.leaf [[(2, 3), (4, 5)], [(2, 4), (3, 5)], [(2, 5), (3, 4)]]) (.leaf [])))))) (.node (.node (.node (.node (.node (.leaf []) (.leaf [[(1, 6)]])) (.node (.leaf [[(1, 5)]]) (.leaf []))) (.node (.node (.leaf [[(1, 4)]]) (.leaf [])) (.node (.leaf []) (.leaf [[(1, 4), (5, 6)], [(1, 5), (4, 6)], [(1, 6), (4, 5)]])))) (.node (.node (.node (.leaf [[(1, 3)]]) (.leaf [])) (.node (.leaf []) (.leaf [[(1, 3), (5, 6)], [(1, 5), (3, 6)], [(1, 6), (3, 5)]]))) (.node (.node (.leaf []) (.leaf [[(1, 3), (4, 6)], [(1, 4), (3, 6)], [(1, 6), (3, 4)]])) (.node (.leaf [[(1, 3), (4, 5)], [(1, 4), (3, 5)], [(1, 5), (3, 4)]]) (.leaf []))))) (.node (.node (.node (.node (.leaf [[(1, 2)]]) (.leaf [])) (.node (.leaf []) (.leaf [[(1, 2), (5, 6)], [(1, 5), (2, 6)], [(1, 6), (2, 5)]]))) (.node (.node (.leaf []) (.leaf [[(1, 2), (4, 6)], [(1, 4), (2, 6)], [(1, 6), (2, 4)]])) (.node (.leaf [[(1, 2), (4, 5)], [(1, 4), (2, 5)], [(1, 5), (2, 4)]]) (.leaf [])))) (.node (.node (.node (.leaf []) (.leaf [[(1, 2), (3, 6)], [(1, 3), (2, 6)], [(1, 6), (2, 3)]])) (.node (.leaf [[(1, 2), (3, 5)], [(1, 3), (2, 5)], [(1, 5), (2, 3)]]) (.leaf []))) (.node (.node (.leaf [[(1, 2), (3, 4)], [(1, 3), (2, 4)], [(1, 4), (2, 3)]]) (.leaf [])) (.node (.leaf []) (.leaf [[(1, 2), (3, 4), (5, 6)], [(1, 2), (3, 5), (4, 6)], [(1, 2), (3, 6), (4, 5)], [(1, 3), (2, 4), (5, 6)], [(1, 3), (2, 5), (4, 6)], [(1, 3), (2, 6), (4, 5)], [(1, 4), (2, 3), (5, 6)], [(1, 4), (2, 5), (3, 6)], [(1, 4), (2, 6), (3, 5)], [(1, 5), (2, 3), (4, 6)], [(1, 5), (2, 4), (3, 6)], [(1, 5), (2, 6), (3, 4)], [(1, 6), (2, 3), (4, 5)], [(1, 6), (2, 4), (3, 5)], [(1, 6), (2, 5), (3, 4)]]))))))) (.node (.node (.node (.node (.node (.node (.leaf []) (.leaf [[(0, 6)]])) (.node (.leaf [[(0, 5)]]) (.leaf []))) (.node (.node (.leaf [[(0, 4)]]) (.leaf [])) (.node (.leaf []) (.leaf [[(0, 4), (5, 6)], [(0, 5), (4, 6)], [(0, 6), (4, 5)]])))) (.node (.node (.node (.leaf [[(0, 3)]]) (.leaf [])) (.node (.leaf []) (.leaf [[(0, 3), (5, 6)], [(0, 5), (3, 6)], [(0, 6), (3, 5)]]))) (.node (.node (.leaf []) (.leaf [[(0, 3), (4, 6)], [(0, 4), (3, 6)], [(0, 6), (3, 4)]])) (.node (.leaf [[(0, 3), (4, 5)], [(0, 4), (3, 5)], [(0, 5), (3, 4)]]) (.leaf []))))) (.node (.node (.node (.node (.leaf [[(0, 2)]]) (.leaf [])) (.node (.leaf []) (.leaf [[(0, 2), (5, 6)], [(0, 5), (2, 6)], [(0, 6), (2, 5)]]))) (.node (.node (.leaf []) (.leaf [[(0, 2), (4, 6)], [(0, 4), (2, 6)], [(0, 6), (2, 4)]])) (.node (.leaf [[(0, 2), (4, 5)], [(0, 4), (2, 5)], [(0, 5), (2, 4)]]) (.leaf [])))) (.node (.node (.node (.leaf []) (.leaf [[(0, 2), (3, 6)], [(0, 3), (2, 6)], [(0, 6), (2, 3)]])) (.node (.leaf [[(0, 2), (3, 5)], [(0, 3), (2, 5)], [(0, 5), (2, 3)]]) (.leaf []))) (.node (.node (.leaf [[(0, 2), (3, 4)], [(0, 3), (2, 4)], [(0, 4), (2, 3)]]) (.leaf [])) (.node (.leaf []) (.leaf [[(0, 2), (3, 4), (5, 6)], [(0, 2), (3, 5), (4, 6)], [(0, 2), (3, 6), (4, 5)], [(0, 3), (2, 4), (5, 6)], [(0, 3), (2, 5), (4, 6)], [(0, 3), (2, 6), (4, 5)], [(0, 4), (2, 3), (5, 6)], [(0, 4), (2, 5), (3, 6)], [(0, 4), (2, 6), (3, 5)], [(0, 5), (2, 3), (4, 6)], [(0, 5), (2, 4), (3, 6)], [(0, 5), (2, 6), (3, 4)], [(0, 6), (2, 3), (4, 5)], [(0, 6), (2, 4), (3, 5)], [(0, 6), (2, 5), (3, 4)]])))))) (.node (.node (.node (.node (.node (.leaf [[(0, 1)]]) (.leaf [])) (.node (.leaf []) (.leaf [[(0, 1), (5, 6)], [(0, 5), (1, 6)], [(0, 6), (1, 5)]]))) (.node (.node (.leaf []) (.leaf [[(0, 1), (4, 6)], [(0, 4), (1, 6)], [(0, 6), (1, 4)]])) (.node (.leaf [[(0, 1), (4, 5)], [(0, 4), (1, 5)], [(0, 5), (1, 4)]]) (.leaf [])))) (.node (.node (.node (.leaf []) (.leaf [[(0, 1), (3, 6)], [(0, 3), (1, 6)], [(0, 6), (1, 3)]])) (.node (.leaf [[(0, 1), (3, 5)], [(0, 3), (1, 5)], [(0, 5), (1, 3)]]) (.leaf []))) (.node (.node (.leaf [[(0, 1), (3, 4)], [(0, 3), (1, 4)], [(0, 4), (1, 3)]]) (.leaf [])) (.node (.leaf []) (.leaf [[(0, 1), (3, 4), (5, 6)], [(0, 1), (3, 5), (4, 6)], [(0, 1), (3, 6), (4, 5)], [(0, 3), (1, 4), (5, 6)], [(0, 3), (1, 5), (4, 6)], [(0, 3), (1, 6), (4, 5)], [(0, 4), (1, 3), (5, 6)], [(0, 4), (1, 5), (3, 6)], [(0, 4), (1, 6), (3, 5)], [(0, 5), (1, 3), (4, 6)], [(0, 5), (1, 4), (3, 6)], [(0, 5), (1, 6), (3, 4)], [(0, 6), (1, 3), (4, 5)], [(0, 6), (1, 4), (3, 5)], [(0, 6), (1, 5), (3, 4)]]))))) (.node (.node (.node (.node (.leaf []) (.leaf [[(0, 1), (2, 6)], [(0, 2), (1, 6)], [(0, 6), (1, 2)]])) (.node (.leaf [[(0, 1), (2, 5)], [(0, 2), (1, 5)], [(0, 5), (1, 2)]]) (.leaf []))) (.node (.node (.leaf [[(0, 1), (2, 4)], [(0, 2), (1, 4)], [(0, 4), (1, 2)]]) (.leaf [])) (.node (.leaf []) (.leaf [[(0, 1), (2, 4), (5, 6)], [(0, 1), (2, 5), (4, 6)], [(0, 1), (2, 6), (4, 5)], [(0, 2), (1, 4), (5, 6)], [(0, 2), (1, 5), (4, 6)], [(0, 2), (1, 6), (4, 5)], [(0, 4), (1, 2), (5, 6)], [(0, 4), (1, 5), (2, 6)], [(0, 4), (1, 6), (2, 5)], [(0, 5), (1, 2), (4, 6)], [(0, 5), (1, 4), (2, 6)], [(0, 5), (1, 6), (2, 4)], [(0, 6), (1, 2), (4, 5)], [(0, 6), (1, 4), (2, 5)], [(0, 6), (1, 5), (2, 4)]])))) (.node (.node (.node (.leaf [[(0, 1), (2, 3)], [(0, 2), (1, 3)], [(0, 3), (1, 2)]]) (.leaf [])) (.node (.leaf []) (.leaf [[(0, 1), (2, 3), (5, 6)], [(0, 1), (2, 5), (3, 6)], [(0, 1), (2, 6), (3, 5)], [(0, 2), (1, 3), (5, 6)], [(0, 2), (1, 5), (3, 6)], [(0, 2), (1, 6), (3, 5)], [(0, 3), (1, 2), (5, 6)], [(0, 3), (1, 5), (2, 6)], [(0, 3), (1, 6), (2, 5)], [(0, 5), (1, 2), (3, 6)], [(0, 5), (1, 3), (2, 6)], [(0, 5), (1, 6), (2, 3)], [(0, 6), (1, 2), (3, 5)], [(0, 6), (1, 3), (2, 5)], [(0, 6), (1, 5), (2, 3)]]))) (.node (.node (.leaf []) (.leaf [[(0, 1), (2, 3), (4, 6)], [(0, 1), (2, 4), (3, 6)], [(0, 1), (2, 6), (3, 4)], [(0, 2), (1, 3), (4, 6)], [(0, 2), (1, 4), (3, 6)], [(0, 2), (1, 6), (3, 4)], [(0, 3), (1, 2), (4, 6)], [(0, 3), (1, 4), (2, 6)], [(0, 3), (1, 6), (2, 4)], [(0, 4), (1, 2), (3, 6)], [(0, 4), (1, 3), (2, 6)], [(0, 4), (1, 6), (2, 3)], [(0, 6), (1, 2), (3, 4)], [(0, 6), (1, 3), (2, 4)], [(0, 6), (1, 4), (2, 3)]])) (.node (.leaf [[(0, 1), (2, 3), (4, 5)], [(0, 1), (2, 4), (3, 5)], [(0, 1), (2, 5), (3, 4)], [(0, 2), (1, 3), (4, 5)], [(0, 2), (1, 4), (3, 5)], [(0, 2), (1, 5), (3, 4)], [(0, 3), (1, 2), (4, 5)], [(0, 3), (1, 4), (2, 5)], [(0, 3), (1, 5), (2, 4)], [(0, 4), (1, 2), (3, 5)], [(0, 4), (1, 3), (2, 5)], [(0, 4), (1, 5), (2, 3)], [(0, 5), (1, 2), (3, 4)], [(0, 5), (1, 3), (2, 4)], [(0, 5), (1, 4), (2, 3)]]) (.leaf [])))))))
def maskOf (xs : List Nat) : Nat := xs.foldr (fun i m => bit i ||| m) 0

def highMatchingsFast (rows : List Pair) (v : Nat) : List (List Pair) :=
  matchTable.lookup (maskOf (remaining rows v))

@[simp] private lemma hits_maskOf (xs : List Nat) (i : Nat) :
    hits (maskOf xs) i = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [maskOf,hits]
  | cons a rest ih =>
    simp only [maskOf,List.foldr_cons,hits,Nat.testBit_or,Bool.or_eq_true,
      bit,Nat.testBit_two_pow,decide_eq_true_eq,List.mem_cons]
    exact or_congr eq_comm ih

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedMatchTable :
    (List.range 128).all (fun m =>
      let xs := points 7 m
      matchTable.lookup m == layouts (xs.length/2) xs (fun _ => true)) = true := by
  decide +kernel

lemma highMatchingsFast_eq (rows : List Pair) (v : Nat) :
    highMatchingsFast rows v = highMatchings rows v := by
  let xs := remaining rows v
  have hbd : maskOf xs < 128 := by
    apply Nat.lt_pow_two_of_testBit (n := 7)
    intro i hi
    by_contra hn
    have hh : hits (maskOf xs) i = true := by simpa [hits] using hn
    have hi7 := List.mem_range.mp (List.mem_filter.mp ((hits_maskOf xs i).mp hh)).1
    omega
  have he : points 7 (maskOf xs) = xs := by
    apply List.filter_congr
    intro i hi
    apply Bool.eq_iff_iff.mpr
    rw [hits_maskOf]
    exact ⟨fun h => (List.mem_filter.mp h).2,fun h => List.mem_filter.mpr ⟨hi,h⟩⟩
  have hcheck := List.all_eq_true.mp checkedMatchTable (maskOf xs) (List.mem_range.mpr hbd)
  change matchTable.lookup (maskOf xs) = layouts (xs.length/2) xs (fun _ => true)
  exact beq_iff_eq.mp (by simpa only [he] using hcheck)


def extensions (rows : List Pair) : List (List (List Pair)) :=
  lowIndices.foldr (fun v lists => (highMatchingsFast rows v).flatMap fun m => lists.map (m :: ·)) [[]]

def quadShare (qs : List Mask) (hm : List (List Pair)) (i j : Nat) : Bool :=
  let count := (hm[i]!.filter fun e => hm[j]!.contains e).length
  count == (if qs.contains (bit i ||| bit j) then 1 else 0)

def valid (qs : List Mask) (_rows : List Pair) (hm : List (List Pair)) : Bool :=
  lowIndices.all (fun i => (List.range i).all (quadShare qs hm i))

def rowBlocks (rows : List Pair) : List Mask :=
  highIndices.flatMap fun i => [bit (5+i) ||| rows[i]!.1, bit (5+i) ||| rows[i]!.2]

def highBlocks (hm : List (List Pair)) : List Mask :=
  highPairs.map fun (i,j) =>
    bit (5+i) ||| bit (5+j) ||| (lowIndices.filter fun k => hm[k]!.contains (i,j)).foldl
      (fun m k => m ||| bit k) 0

def profiles : List (List Nat × List Nat) := [
  ([3], [5, 5, 6, 6, 7]),
  ([3], [5, 6, 6, 6, 6]),
  ([3, 5, 9], [4, 5, 5, 7, 7]),
  ([3, 5, 9], [4, 5, 6, 6, 7]),
  ([3, 5, 9], [4, 5, 6, 7, 6]),
  ([3, 5, 9], [4, 6, 6, 6, 6]),
  ([3, 5, 9], [6, 5, 5, 5, 7]),
  ([3, 5, 9], [6, 5, 5, 6, 6]),
  ([3, 5, 9], [7, 5, 5, 5, 6]),
  ([3, 5, 10], [6, 6, 5, 5, 6]),
  ([3, 5, 24], [6, 5, 5, 5, 7]),
  ([3, 5, 24], [6, 5, 5, 6, 6]),
  ([3, 5, 24], [6, 5, 6, 5, 6]),
  ([3, 5, 24], [6, 5, 7, 5, 5]),
  ([3, 5, 24], [6, 6, 6, 5, 5]),
  ([3, 5, 24], [7, 5, 5, 5, 6]),
  ([3, 5, 24], [7, 5, 6, 5, 5]),
  ([3, 5, 25], [4, 5, 5, 7, 7]),
  ([3, 5, 25], [4, 5, 6, 6, 7]),
  ([3, 5, 25], [4, 5, 7, 5, 7]),
  ([3, 5, 25], [4, 5, 7, 6, 6]),
  ([3, 5, 25], [4, 6, 6, 5, 7]),
  ([3, 5, 25], [4, 6, 6, 6, 6]),
  ([3, 5, 25], [4, 6, 7, 5, 6]),
  ([3, 5, 25], [4, 7, 7, 5, 5]),
  ([3, 5, 25], [6, 5, 5, 5, 7]),
  ([3, 5, 25], [6, 5, 5, 6, 6]),
  ([3, 5, 25], [6, 5, 6, 5, 6]),
  ([3, 5, 25], [6, 5, 7, 5, 5]),
  ([3, 5, 25], [6, 6, 6, 5, 5]),
  ([3, 5, 25], [7, 5, 5, 5, 6]),
  ([3, 5, 25], [7, 5, 6, 5, 5]),
  ([3, 5, 26], [6, 6, 5, 5, 6]),
  ([3, 5, 26], [6, 6, 6, 5, 5]),
  ([3, 5, 26], [6, 7, 5, 5, 5]),
  ([3, 5, 26], [7, 6, 5, 5, 5]),
  ([3, 12, 21], [6, 5, 6, 5, 6]),
  ([3, 12, 21], [6, 5, 6, 6, 5]),
  ([3, 12, 21], [6, 5, 7, 5, 5]),
  ([3, 13, 22], [6, 6, 6, 5, 5]),
  ([7], [5, 5, 5, 7, 7]),
  ([7], [5, 5, 6, 6, 7]),
  ([7], [5, 5, 7, 6, 6]),
  ([7], [5, 6, 6, 6, 6])]

end E19Compute

namespace E19Compute

open Finset
open scoped Classical

private def ends (p : Pair) : List Nat := [p.1,p.2]

lemma layouts_complete {α : Type} (key : α → Pair) (ok : Pair → Bool)
    (hflip : ∀ a b, ok (a,b) = ok (b,a)) {n : Nat} {xs : List Nat} {ys : List α}
    (hn : ys.length = n) (hperm : (ys.flatMap (ends ∘ key)).Perm xs)
    (hok : ∀ y ∈ ys, ok (key y) = true) :
    ∃ out ∈ layouts n xs ok, ∃ zs : List α, zs.Perm ys ∧
      List.Forall₂ (fun y (p : Pair) => p = key y ∨ p = (key y).swap) zs out := by
  classical
  induction n generalizing xs ys with
  | zero =>
    have hy : ys = [] := List.length_eq_zero_iff.mp hn
    subst ys
    have hx : xs = [] := List.eq_nil_of_length_eq_zero hperm.length_eq.symm
    subst xs
    exact ⟨[], by simp [layouts], [], .nil, .nil⟩
  | succ n ih =>
    cases xs with
    | nil =>
      have he := List.eq_nil_of_length_eq_zero hperm.length_eq
      have hne : ys ≠ [] := fun e => by simp [e] at hn
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil ys hne
      have hx : (key y).1 ∈ ys.flatMap (ends ∘ key) :=
        List.mem_flatMap.mpr ⟨y, hy, by simp [ends]⟩
      simp [he] at hx
    | cons a as =>
      obtain ⟨y, hy, hay⟩ := List.mem_flatMap.mp
        ((hperm.mem_iff).mpr List.mem_cons_self)
      have hkey : a = (key y).1 ∨ a = (key y).2 := by
        simpa [ends] using hay
      let b := if a = (key y).1 then (key y).2 else (key y).1
      have hab : (a,b) = key y ∨ (a,b) = (key y).swap := by
        rcases hkey with h | h
        · exact Or.inl (by simp [b, h])
        · by_cases h' : a = (key y).1
          · exact Or.inl (by simp [b,h'])
          · exact Or.inr (by simp [b, if_neg h', h, Prod.swap])
      have he : (ends (key y)).Perm [a,b] := by
        rcases hab with e | e
        · rw [← e]; rfl
        · rw [show [a,b] = ends (key y).swap from congrArg ends e]
          exact List.Perm.swap ..
      have hOk : ok (a,b) = true := by
        rcases hab with e | e
        · simpa [e] using hok y hy
        · rw [e, Prod.swap, hflip]
          exact hok y hy
      let zs := ys.erase y
      have hp : (y :: zs).Perm ys := (List.perm_cons_erase hy).symm
      have hl : (b :: zs.flatMap (ends ∘ key)).Perm as := by
        have hh := ((he.append_right (zs.flatMap (ends ∘ key))).symm.trans
          ((hp.flatMap (fun _ _ => List.Perm.refl _)).trans hperm))
        exact hh.cons_inv
      have hb : b ∈ as := hl.mem_iff.mp List.mem_cons_self
      have hp' : (zs.flatMap (ends ∘ key)).Perm (as.erase b) :=
        (hl.trans (List.perm_cons_erase hb)).cons_inv
      have hz : zs.length = n := by have := hp.length_eq; simp at this; omega
      obtain ⟨out, hout, ts, ht, hf⟩ := ih hz hp' (fun z hz' => hok z (List.mem_of_mem_erase hz'))
      refine ⟨(a,b)::out, ?_, y::ts, (ht.cons y).trans hp, .cons hab hf⟩
      simp only [layouts, List.mem_flatMap, List.mem_eraseDups]
      exact ⟨b, hb, by simpa [hOk] using List.mem_map_of_mem (f := fun xs => (a,b) :: xs) hout⟩

def encodeList (xs : List Nat) : Mask :=
  xs.foldr (fun i m => bit i ||| m) 0

noncomputable def encode (s : Finset Nat) : Mask := encodeList s.toList

@[simp] lemma hits_encodeList (xs : List Nat) (i : Nat) :
    hits (encodeList xs) i = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [encodeList, hits]
  | cons a rest ih =>
    simp only [encodeList, List.foldr_cons, hits, Nat.testBit_or, Bool.or_eq_true,
      bit, Nat.testBit_two_pow, decide_eq_true_eq, List.mem_cons]
    exact or_congr eq_comm ih

@[simp] lemma hits_encode (s : Finset Nat) (i : Nat) :
    hits (encode s) i = true ↔ i ∈ s := by simp [encode]

lemma meet_encode {s t : Finset Nat} :
    meet (encode s) (encode t) = true ↔ (s ∩ t).Nonempty := by
  constructor
  · intro he
    have hn : encode s &&& encode t ≠ 0 := by simpa [meet] using he
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hn
    rw [Nat.testBit_and, Bool.and_eq_true] at hi
    exact ⟨i, mem_inter.mpr ⟨(hits_encode s i).mp hi.1, (hits_encode t i).mp hi.2⟩⟩
  · rintro ⟨i, hi⟩
    have hi' := mem_inter.mp hi
    have hbit : (encode s &&& encode t).testBit i = true := by
      rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨(hits_encode s i).mpr hi'.1, (hits_encode t i).mpr hi'.2⟩
    by_contra hn
    have he : encode s &&& encode t = 0 := by simpa [meet] using hn
    simp [he] at hbit

lemma mask_ext {m n : Mask} (h : ∀ i, hits m i = true ↔ hits n i = true) : m = n := by
  apply Nat.eq_of_testBit_eq
  intro i
  have := h i
  change m.testBit i = true ↔ n.testBit i = true at this
  simpa using this

lemma encode_inj : Function.Injective encode := by
  intro s t h
  ext i
  rw [← hits_encode, ← hits_encode, h]

lemma encode_lt {s : Finset Nat} {n : Nat} (h : ∀ i ∈ s, i < n) :
    encode s < 2^n := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  by_contra hn
  have he : hits (encode s) i = true := by simpa [hits] using hn
  exact (Nat.not_lt_of_ge hi) (h _ ((hits_encode s i).mp he))

lemma mem_points {n i m : Nat} :
    i ∈ points n m ↔ i < n ∧ hits m i = true := by
  simp [points]

lemma points_encode {s : Finset Nat} {n : Nat} (h : ∀ i ∈ s, i < n) :
    (points n (encode s)).toFinset = s := by
  ext i
  simp only [List.mem_toFinset, mem_points, hits_encode]
  exact ⟨And.right, fun hi => ⟨h i hi, hi⟩⟩

lemma points_nodup (n m : Nat) : (points n m).Nodup :=
  List.Nodup.filter _ List.nodup_range

lemma points_length {s : Finset Nat} {n : Nat} (h : ∀ i ∈ s, i < n) :
    (points n (encode s)).length = s.card := by
  rw [← List.toFinset_card_of_nodup (points_nodup _ _), points_encode h]

end E19Compute

noncomputable section

open private Block Space Frame CriticalCore E2 highPoints deg inc volume Colorable IsProper counts
  Frame.size Frame.linear Frame.cover Frame.size_le Frame.card_le Frame.has_four
  CriticalCore.sub CriticalCore.degree_le CriticalCore.uncolorable CriticalCore.erase_colorable
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1

open private IsLinSpace.mk sum_inc_card_sub_one_eq_11
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1

open E19Compute Finset
open scoped Classical


namespace E19SevenHigh

structure Profile (L : Space) (U : Block) : Prop where
  frame : Frame L
  card : L.card = 35
  high_card : U.card = 7
  quad_count : (L.filter fun b => b.card = 4).card = 1 ∨
    (L.filter fun b => b.card = 4).card = 3
  high_degrees : ∀ v ∈ U, deg L v = 8
  low_degrees : ∀ v ∉ U, deg L v ≤ 7
  split : ∀ b ∈ L, 1 ≤ (b ∩ U).card ∧ (b ∩ U).card ≤ 2
  low_pairs : ∀ b ∈ L, b.card = 2 → ∀ v ∈ b, v ∉ U → 6 ≤ deg L v

private lemma deg_split {L : Space} {U : Block} (h : Profile L U) (v : Fin 12) :
    deg (single L U) v + deg (double L U) v = deg L v := by
  have hd : Disjoint (inc (single L U) v) (inc (double L U) v) := by
    rw [disjoint_left]
    intro b hb1 hb2
    have he1 := (mem_filter.mp (mem_filter.mp hb1).1).2
    have he2 := (mem_filter.mp (mem_filter.mp hb2).1).2
    omega
  have he : inc (single L U) v ∪ inc (double L U) v = inc L v := by
    ext b
    simp only [inc, single, double, mem_union, mem_filter]
    constructor
    · rintro (⟨⟨hb,_⟩,hv⟩ | ⟨⟨hb,_⟩,hv⟩) <;> exact ⟨hb,hv⟩
    · rintro ⟨hb,hv⟩
      have := h.split b hb
      exact (show (b ∩ U).card = 1 ∨ (b ∩ U).card = 2 by omega).elim
        (fun hh => Or.inl ⟨⟨hb,hh⟩,hv⟩) (fun hh => Or.inr ⟨⟨hb,hh⟩,hv⟩)
  rw [deg, deg, ← card_union_of_disjoint hd, he]
  rfl

private lemma high_single {L : Space} {U : Block} (h : Profile L U) {v : Fin 12} (hv : v ∈ U) :
    deg (single L U) v = 2 := by
  have := (double_degree h.frame h.high_card h.split v).1 hv
  have := deg_split h v
  have := h.high_degrees v hv
  omega

private lemma low_single {L : Space} {U : Block} (h : Profile L U) {v : Fin 12} (hv : v ∉ U) :
    deg (single L U) v = 2 * deg L v - 7 := by
  have := (double_degree h.frame h.high_card h.split v).2 hv
  have := deg_split h v
  omega

private lemma low_sum {L : Space} {U : Block} (h : Profile L U) :
    2 * (∑ v ∈ univ \ U, deg L v) + (L.filter fun b => b.card = 4).card = 59 := by
  have hh : (∑ v ∈ U, deg L v) = 56 := by
    rw [sum_congr rfl h.high_degrees, sum_const, smul_eq_mul, h.high_card]
  have hvol : (∑ v ∈ U, deg L v) + (∑ v ∈ univ \ U, deg L v) = volume L := by
    rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ _)]
    exact (E19Wave5.sum_card_eq_sum_deg L).symm
  have hc := (counts h.frame).2.2
  rw [h.card] at hc
  omega

private lemma quad_degree_bound {L : Space} (h : Frame L) (v : Fin 12) :
    11 ≤ 2 * deg L v + deg (L.filter fun b => b.card = 4) v := by
  have hsum := sum_inc_card_sub_one_eq_11
    (IsLinSpace.mk (Frame.size h) (Frame.linear h) (Frame.cover h)) v
  change (∑ b ∈ inc L v, (b.card - 1)) = 11 at hsum
  have hp : ∀ b ∈ inc L v, b.card - 1 ≤ 2 + (if b.card = 4 then 1 else 0) := by
    intro b hb
    have hh := Frame.size_le h b (mem_filter.mp hb).1
    split_ifs <;> omega
  have he : (inc L v).filter (fun b => b.card = 4) =
      inc (L.filter fun b => b.card = 4) v := by
    ext b
    simp only [inc, mem_filter]
    tauto
  have hh := sum_le_sum hp
  rw [hsum, sum_add_distrib, sum_boole, he, sum_const, smul_eq_mul] at hh
  change 11 ≤ deg L v * 2 + deg (L.filter fun b => b.card = 4) v at hh
  omega

private lemma degree_ge_four {L : Space} {U : Block} (h : Profile L U) (v : Fin 12) :
    4 ≤ deg L v := by
  have hh := quad_degree_bound h.frame v
  have hle : deg (L.filter fun b => b.card = 4) v ≤ 3 :=
    (card_le_card (filter_subset _ _)).trans (by rcases h.quad_count with hp | hp <;> omega)
  omega

private lemma degree_four_quads {L : Space} {U : Block} (h : Profile L U) {v : Fin 12}
    (hv : deg L v = 4) {b : Block} (hb : b ∈ L) (hb4 : b.card = 4) : v ∈ b := by
  have hh := quad_degree_bound h.frame v
  have he : inc (L.filter fun b => b.card = 4) v = L.filter fun b => b.card = 4 := by
    apply eq_of_subset_of_card_le (filter_subset _ _)
    change 11 ≤ 2 * deg L v + (inc (L.filter fun b => b.card = 4) v).card at hh
    change (L.filter fun b => b.card = 4).card ≤ (inc (L.filter fun b => b.card = 4) v).card
    rcases h.quad_count with hp | hp <;> rw [hp] <;> omega
  have hi : b ∈ inc (L.filter fun b => b.card = 4) v := he.symm ▸ mem_filter.mpr ⟨hb,hb4⟩
  exact (mem_filter.mp hi).2

private lemma degree_four_unique {L : Space} {U : Block} (h : Profile L U) {v w : Fin 12}
    (hv : deg L v = 4) (hw : deg L w = 4) : v = w := by
  by_contra hne
  let Q := L.filter fun b => b.card = 4
  have hpos : 3 ≤ Q.card := by
    have hh := quad_degree_bound h.frame v
    have hle : deg Q v ≤ Q.card := card_le_card (filter_subset _ _)
    change 11 ≤ 2 * deg L v + deg Q v at hh
    omega
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < Q.card by omega)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (Q.erase b).card by
    rw [card_erase_of_mem hb]; omega)
  obtain ⟨hbL,hb4⟩ := mem_filter.mp hb
  obtain ⟨haL,ha4⟩ := mem_filter.mp (mem_of_mem_erase ha)
  exact (mem_erase.mp ha).1 (pair_unique h.frame haL hbL hne
    (degree_four_quads h hv haL ha4) (degree_four_quads h hw haL ha4)
    (degree_four_quads h hv hbL hb4) (degree_four_quads h hw hbL hb4))

structure LowLabel (U : Block) where
  p : Fin 5 → Fin 12
  inj : Function.Injective p
  low : ∀ i, p i ∉ U
  cover : ∀ v ∉ U, ∃ i, p i = v

private lemma low_exists {U : Block} (hU : U.card = 7) : Nonempty (LowLabel U) := by
  let W := univ \ U
  have hW : W.card = 5 := by
    simp [W, card_sdiff_of_subset (subset_univ U), hU]
  let eqv : W ≃ Fin 5 := Fintype.equivFinOfCardEq (by simpa using hW)
  refine ⟨⟨fun i => (eqv.symm i).1, ?_, ?_, ?_⟩⟩
  · intro a b hab
    exact eqv.symm.injective (Subtype.ext hab)
  · intro i
    exact (mem_sdiff.mp (eqv.symm i).2).2
  · intro v hv
    refine ⟨eqv ⟨v,mem_sdiff.mpr ⟨mem_univ _,hv⟩⟩, ?_⟩
    simp

private def lowSet {U : Block} (l : LowLabel U) (b : Block) : Finset Nat :=
  (univ.filter fun i : Fin 5 => l.p i ∈ b).image Fin.val

private def lowMask {U : Block} (l : LowLabel U) (b : Block) : Mask := encode (lowSet l b)

private lemma mem_lowSet {U : Block} (l : LowLabel U) (b : Block) (i : Fin 5) :
    i.val ∈ lowSet l b ↔ l.p i ∈ b := by simp [lowSet, Fin.val_inj]

private lemma lowSet_lt {U : Block} (l : LowLabel U) (b : Block) {i : Nat}
    (hi : i ∈ lowSet l b) : i < 5 := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp hi
  exact x.isLt

private lemma lowSet_card {U : Block} (l : LowLabel U) (b : Block) :
    (lowSet l b).card = (b \ U).card := by
  rw [lowSet, card_image_of_injective _ Fin.val_injective]
  have heq : ((univ.filter fun i : Fin 5 => l.p i ∈ b).image l.p) = b \ U := by
    ext v
    constructor
    · intro hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      exact mem_sdiff.mpr ⟨(mem_filter.mp hi).2, l.low i⟩
    · intro hv
      obtain ⟨i,rfl⟩ := l.cover v (mem_sdiff.mp hv).2
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _, (mem_sdiff.mp hv).1⟩,rfl⟩
  rw [← heq, card_image_of_injective _ l.inj]

private lemma hits_lowMask {U : Block} (l : LowLabel U) (b : Block) (i : Fin 5) :
    hits (lowMask l b) i.val = true ↔ l.p i ∈ b := by
  rw [lowMask, hits_encode, mem_lowSet]

private lemma lowMask_lt {U : Block} (l : LowLabel U) (b : Block) : lowMask l b < 32 :=
  encode_lt (fun _ hi => lowSet_lt l b hi)

private lemma lowMask_size {U : Block} (l : LowLabel U) (b : Block) :
    (points 5 (lowMask l b)).length + (b ∩ U).card = b.card := by
  rw [lowMask, points_length (fun _ hi => lowSet_lt l b hi), lowSet_card, add_comm,
    card_inter_add_card_sdiff]

end E19SevenHigh


end

namespace E19Compute

def listsOf (vals : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => vals.flatMap fun v => (listsOf vals n).map (v::·)

def rawQuadLayout (n : Nat) : List (List Nat) :=
  (smallQuads.sublistsLen n).filter fun qs =>
    qs.all fun m => qs.all fun p => m == p || (points 5 (m &&& p)).length ≤ 1

def enumeratedDegrees (target : Nat) : List (List Nat) :=
  (listsOf [4,5,6,7] 5).filter fun ds => ds.sum == target

def quadLayout (q : Nat) : List (List Nat) :=
  if q = 1 then [[28], [26], [25], [24], [22], [21], [20], [19], [18], [17], [14], [13], [12], [11], [10], [9], [7], [6], [5], [3]]
  else if q = 3 then [[19, 20, 24],
 [18, 21, 24],
 [18, 20, 25],
 [18, 20, 24],
 [17, 22, 24],
 [17, 20, 26],
 [17, 20, 24],
 [17, 18, 28],
 [17, 18, 24],
 [17, 18, 20],
 [14, 21, 24],
 [14, 20, 25],
 [14, 20, 24],
 [14, 19, 24],
 [14, 19, 20],
 [14, 18, 25],
 [14, 18, 24],
 [14, 18, 21],
 [14, 18, 20],
 [14, 17, 24],
 [14, 17, 20],
 [14, 17, 18],
 [13, 22, 24],
 [13, 20, 26],
 [13, 20, 24],
 [13, 19, 24],
 [13, 19, 20],
 [13, 18, 24],
 [13, 18, 20],
 [13, 17, 26],
 [13, 17, 24],
 [13, 17, 22],
 [13, 17, 20],
 [13, 17, 18],
 [12, 22, 25],
 [12, 22, 24],
 [12, 21, 26],
 [12, 21, 24],
 [12, 20, 26],
 [12, 20, 25],
 [12, 20, 24],
 [12, 19, 24],
 [12, 19, 20],
 [12, 18, 25],
 [12, 18, 24],
 [12, 18, 21],
 [12, 18, 20],
 [12, 17, 26],
 [12, 17, 24],
 [12, 17, 22],
 [12, 17, 20],
 [12, 17, 18],
 [11, 22, 24],
 [11, 21, 24],
 [11, 20, 24],
 [11, 18, 28],
 [11, 18, 24],
 [11, 18, 21],
 [11, 18, 20],
 [11, 17, 28],
 [11, 17, 24],
 [11, 17, 22],
 [11, 17, 20],
 [11, 17, 18],
 [11, 12, 24],
 [11, 12, 22],
 [11, 12, 21],
 [11, 12, 20],
 [11, 12, 18],
 [11, 12, 17],
 [10, 22, 25],
 [10, 22, 24],
 [10, 21, 24],
 [10, 20, 25],
 [10, 20, 24],
 [10, 19, 28],
 [10, 19, 24],
 [10, 19, 20],
 [10, 18, 28],
 [10, 18, 25],
 [10, 18, 24],
 [10, 18, 21],
 [10, 18, 20],
 [10, 17, 28],
 [10, 17, 24],
 [10, 17, 22],
 [10, 17, 20],
 [10, 17, 18],
 [10, 13, 24],
 [10, 13, 22],
 [10, 13, 20],
 [10, 13, 19],
 [10, 13, 18],
 [10, 13, 17],
 [10, 12, 25],
 [10, 12, 24],
 [10, 12, 22],
 [10, 12, 21],
 [10, 12, 20],
 [10, 12, 19],
 [10, 12, 18],
 [10, 12, 17],
 [9, 22, 24],
 [9, 21, 26],
 [9, 21, 24],
 [9, 20, 26],
 [9, 20, 24],
 [9, 19, 28],
 [9, 19, 24],
 [9, 19, 20],
 [9, 18, 28],
 [9, 18, 24],
 [9, 18, 21],
 [9, 18, 20],
 [9, 17, 28],
 [9, 17, 26],
 [9, 17, 24],
 [9, 17, 22],
 [9, 17, 20],
 [9, 17, 18],
 [9, 14, 24],
 [9, 14, 21],
 [9, 14, 20],
 [9, 14, 19],
 [9, 14, 18],
 [9, 14, 17],
 [9, 12, 26],
 [9, 12, 24],
 [9, 12, 22],
 [9, 12, 21],
 [9, 12, 20],
 [9, 12, 19],
 [9, 12, 18],
 [9, 12, 17],
 [9, 10, 28],
 [9, 10, 24],
 [9, 10, 22],
 [9, 10, 21],
 [9, 10, 20],
 [9, 10, 19],
 [9, 10, 18],
 [9, 10, 17],
 [9, 10, 12],
 [7, 20, 26],
 [7, 20, 25],
 [7, 20, 24],
 [7, 18, 28],
 [7, 18, 25],
 [7, 18, 24],
 [7, 18, 20],
 [7, 17, 28],
 [7, 17, 26],
 [7, 17, 24],
 [7, 17, 20],
 [7, 17, 18],
 [7, 12, 26],
 [7, 12, 25],
 [7, 12, 24],
 [7, 12, 20],
 [7, 12, 18],
 [7, 12, 17],
 [7, 10, 28],
 [7, 10, 25],
 [7, 10, 24],
 [7, 10, 20],
 [7, 10, 18],
 [7, 10, 17],
 [7, 10, 12],
 [7, 9, 28],
 [7, 9, 26],
 [7, 9, 24],
 [7, 9, 20],
 [7, 9, 18],
 [7, 9, 17],
 [7, 9, 12],
 [7, 9, 10],
 [6, 21, 26],
 [6, 21, 24],
 [6, 20, 26],
 [6, 20, 25],
 [6, 20, 24],
 [6, 19, 28],
 [6, 19, 24],
 [6, 19, 20],
 [6, 18, 28],
 [6, 18, 25],
 [6, 18, 24],
 [6, 18, 21],
 [6, 18, 20],
 [6, 17, 28],
 [6, 17, 26],
 [6, 17, 24],
 [6, 17, 20],
 [6, 17, 18],
 [6, 13, 26],
 [6, 13, 24],
 [6, 13, 20],
 [6, 13, 19],
 [6, 13, 18],
 [6, 13, 17],
 [6, 12, 26],
 [6, 12, 25],
 [6, 12, 24],
 [6, 12, 21],
 [6, 12, 20],
 [6, 12, 19],
 [6, 12, 18],
 [6, 12, 17],
 [6, 11, 28],
 [6, 11, 24],
 [6, 11, 21],
 [6, 11, 20],
 [6, 11, 18],
 [6, 11, 17],
 [6, 11, 12],
 [6, 10, 28],
 [6, 10, 25],
 [6, 10, 24],
 [6, 10, 21],
 [6, 10, 20],
 [6, 10, 19],
 [6, 10, 18],
 [6, 10, 17],
 [6, 10, 13],
 [6, 10, 12],
 [6, 9, 28],
 [6, 9, 26],
 [6, 9, 24],
 [6, 9, 21],
 [6, 9, 20],
 [6, 9, 19],
 [6, 9, 18],
 [6, 9, 17],
 [6, 9, 12],
 [6, 9, 10],
 [5, 22, 25],
 [5, 22, 24],
 [5, 20, 26],
 [5, 20, 25],
 [5, 20, 24],
 [5, 19, 28],
 [5, 19, 24],
 [5, 19, 20],
 [5, 18, 28],
 [5, 18, 25],
 [5, 18, 24],
 [5, 18, 20],
 [5, 17, 28],
 [5, 17, 26],
 [5, 17, 24],
 [5, 17, 22],
 [5, 17, 20],
 [5, 17, 18],
 [5, 14, 25],
 [5, 14, 24],
 [5, 14, 20],
 [5, 14, 19],
 [5, 14, 18],
 [5, 14, 17],
 [5, 12, 26],
 [5, 12, 25],
 [5, 12, 24],
 [5, 12, 22],
 [5, 12, 20],
 [5, 12, 19],
 [5, 12, 18],
 [5, 12, 17],
 [5, 11, 28],
 [5, 11, 24],
 [5, 11, 22],
 [5, 11, 20],
 [5, 11, 18],
 [5, 11, 17],
 [5, 11, 12],
 [5, 10, 28],
 [5, 10, 25],
 [5, 10, 24],
 [5, 10, 22],
 [5, 10, 20],
 [5, 10, 19],
 [5, 10, 18],
 [5, 10, 17],
 [5, 10, 12],
 [5, 9, 28],
 [5, 9, 26],
 [5, 9, 24],
 [5, 9, 22],
 [5, 9, 20],
 [5, 9, 19],
 [5, 9, 18],
 [5, 9, 17],
 [5, 9, 14],
 [5, 9, 12],
 [5, 9, 10],
 [5, 6, 28],
 [5, 6, 26],
 [5, 6, 25],
 [5, 6, 24],
 [5, 6, 20],
 [5, 6, 19],
 [5, 6, 18],
 [5, 6, 17],
 [5, 6, 12],
 [5, 6, 11],
 [5, 6, 10],
 [5, 6, 9],
 [3, 22, 25],
 [3, 22, 24],
 [3, 21, 26],
 [3, 21, 24],
 [3, 20, 26],
 [3, 20, 25],
 [3, 20, 24],
 [3, 18, 28],
 [3, 18, 25],
 [3, 18, 24],
 [3, 18, 21],
 [3, 18, 20],
 [3, 17, 28],
 [3, 17, 26],
 [3, 17, 24],
 [3, 17, 22],
 [3, 17, 20],
 [3, 17, 18],
 [3, 14, 25],
 [3, 14, 24],
 [3, 14, 21],
 [3, 14, 20],
 [3, 14, 18],
 [3, 14, 17],
 [3, 13, 26],
 [3, 13, 24],
 [3, 13, 22],
 [3, 13, 20],
 [3, 13, 18],
 [3, 13, 17],
 [3, 12, 26],
 [3, 12, 25],
 [3, 12, 24],
 [3, 12, 22],
 [3, 12, 21],
 [3, 12, 20],
 [3, 12, 18],
 [3, 12, 17],
 [3, 10, 28],
 [3, 10, 25],
 [3, 10, 24],
 [3, 10, 22],
 [3, 10, 21],
 [3, 10, 20],
 [3, 10, 18],
 [3, 10, 17],
 [3, 10, 13],
 [3, 10, 12],
 [3, 9, 28],
 [3, 9, 26],
 [3, 9, 24],
 [3, 9, 22],
 [3, 9, 21],
 [3, 9, 20],
 [3, 9, 18],
 [3, 9, 17],
 [3, 9, 14],
 [3, 9, 12],
 [3, 9, 10],
 [3, 6, 28],
 [3, 6, 26],
 [3, 6, 25],
 [3, 6, 24],
 [3, 6, 21],
 [3, 6, 20],
 [3, 6, 18],
 [3, 6, 17],
 [3, 6, 13],
 [3, 6, 12],
 [3, 6, 10],
 [3, 6, 9],
 [3, 5, 28],
 [3, 5, 26],
 [3, 5, 25],
 [3, 5, 24],
 [3, 5, 22],
 [3, 5, 20],
 [3, 5, 18],
 [3, 5, 17],
 [3, 5, 14],
 [3, 5, 12],
 [3, 5, 10],
 [3, 5, 9],
 [3, 5, 6]]
  else rawQuadLayout q

def rawDegrees (t : Nat) : List (List Nat) :=
  if t = 28 then [[4, 4, 6, 7, 7],
 [4, 4, 7, 6, 7],
 [4, 4, 7, 7, 6],
 [4, 5, 5, 7, 7],
 [4, 5, 6, 6, 7],
 [4, 5, 6, 7, 6],
 [4, 5, 7, 5, 7],
 [4, 5, 7, 6, 6],
 [4, 5, 7, 7, 5],
 [4, 6, 4, 7, 7],
 [4, 6, 5, 6, 7],
 [4, 6, 5, 7, 6],
 [4, 6, 6, 5, 7],
 [4, 6, 6, 6, 6],
 [4, 6, 6, 7, 5],
 [4, 6, 7, 4, 7],
 [4, 6, 7, 5, 6],
 [4, 6, 7, 6, 5],
 [4, 6, 7, 7, 4],
 [4, 7, 4, 6, 7],
 [4, 7, 4, 7, 6],
 [4, 7, 5, 5, 7],
 [4, 7, 5, 6, 6],
 [4, 7, 5, 7, 5],
 [4, 7, 6, 4, 7],
 [4, 7, 6, 5, 6],
 [4, 7, 6, 6, 5],
 [4, 7, 6, 7, 4],
 [4, 7, 7, 4, 6],
 [4, 7, 7, 5, 5],
 [4, 7, 7, 6, 4],
 [5, 4, 5, 7, 7],
 [5, 4, 6, 6, 7],
 [5, 4, 6, 7, 6],
 [5, 4, 7, 5, 7],
 [5, 4, 7, 6, 6],
 [5, 4, 7, 7, 5],
 [5, 5, 4, 7, 7],
 [5, 5, 5, 6, 7],
 [5, 5, 5, 7, 6],
 [5, 5, 6, 5, 7],
 [5, 5, 6, 6, 6],
 [5, 5, 6, 7, 5],
 [5, 5, 7, 4, 7],
 [5, 5, 7, 5, 6],
 [5, 5, 7, 6, 5],
 [5, 5, 7, 7, 4],
 [5, 6, 4, 6, 7],
 [5, 6, 4, 7, 6],
 [5, 6, 5, 5, 7],
 [5, 6, 5, 6, 6],
 [5, 6, 5, 7, 5],
 [5, 6, 6, 4, 7],
 [5, 6, 6, 5, 6],
 [5, 6, 6, 6, 5],
 [5, 6, 6, 7, 4],
 [5, 6, 7, 4, 6],
 [5, 6, 7, 5, 5],
 [5, 6, 7, 6, 4],
 [5, 7, 4, 5, 7],
 [5, 7, 4, 6, 6],
 [5, 7, 4, 7, 5],
 [5, 7, 5, 4, 7],
 [5, 7, 5, 5, 6],
 [5, 7, 5, 6, 5],
 [5, 7, 5, 7, 4],
 [5, 7, 6, 4, 6],
 [5, 7, 6, 5, 5],
 [5, 7, 6, 6, 4],
 [5, 7, 7, 4, 5],
 [5, 7, 7, 5, 4],
 [6, 4, 4, 7, 7],
 [6, 4, 5, 6, 7],
 [6, 4, 5, 7, 6],
 [6, 4, 6, 5, 7],
 [6, 4, 6, 6, 6],
 [6, 4, 6, 7, 5],
 [6, 4, 7, 4, 7],
 [6, 4, 7, 5, 6],
 [6, 4, 7, 6, 5],
 [6, 4, 7, 7, 4],
 [6, 5, 4, 6, 7],
 [6, 5, 4, 7, 6],
 [6, 5, 5, 5, 7],
 [6, 5, 5, 6, 6],
 [6, 5, 5, 7, 5],
 [6, 5, 6, 4, 7],
 [6, 5, 6, 5, 6],
 [6, 5, 6, 6, 5],
 [6, 5, 6, 7, 4],
 [6, 5, 7, 4, 6],
 [6, 5, 7, 5, 5],
 [6, 5, 7, 6, 4],
 [6, 6, 4, 5, 7],
 [6, 6, 4, 6, 6],
 [6, 6, 4, 7, 5],
 [6, 6, 5, 4, 7],
 [6, 6, 5, 5, 6],
 [6, 6, 5, 6, 5],
 [6, 6, 5, 7, 4],
 [6, 6, 6, 4, 6],
 [6, 6, 6, 5, 5],
 [6, 6, 6, 6, 4],
 [6, 6, 7, 4, 5],
 [6, 6, 7, 5, 4],
 [6, 7, 4, 4, 7],
 [6, 7, 4, 5, 6],
 [6, 7, 4, 6, 5],
 [6, 7, 4, 7, 4],
 [6, 7, 5, 4, 6],
 [6, 7, 5, 5, 5],
 [6, 7, 5, 6, 4],
 [6, 7, 6, 4, 5],
 [6, 7, 6, 5, 4],
 [6, 7, 7, 4, 4],
 [7, 4, 4, 6, 7],
 [7, 4, 4, 7, 6],
 [7, 4, 5, 5, 7],
 [7, 4, 5, 6, 6],
 [7, 4, 5, 7, 5],
 [7, 4, 6, 4, 7],
 [7, 4, 6, 5, 6],
 [7, 4, 6, 6, 5],
 [7, 4, 6, 7, 4],
 [7, 4, 7, 4, 6],
 [7, 4, 7, 5, 5],
 [7, 4, 7, 6, 4],
 [7, 5, 4, 5, 7],
 [7, 5, 4, 6, 6],
 [7, 5, 4, 7, 5],
 [7, 5, 5, 4, 7],
 [7, 5, 5, 5, 6],
 [7, 5, 5, 6, 5],
 [7, 5, 5, 7, 4],
 [7, 5, 6, 4, 6],
 [7, 5, 6, 5, 5],
 [7, 5, 6, 6, 4],
 [7, 5, 7, 4, 5],
 [7, 5, 7, 5, 4],
 [7, 6, 4, 4, 7],
 [7, 6, 4, 5, 6],
 [7, 6, 4, 6, 5],
 [7, 6, 4, 7, 4],
 [7, 6, 5, 4, 6],
 [7, 6, 5, 5, 5],
 [7, 6, 5, 6, 4],
 [7, 6, 6, 4, 5],
 [7, 6, 6, 5, 4],
 [7, 6, 7, 4, 4],
 [7, 7, 4, 4, 6],
 [7, 7, 4, 5, 5],
 [7, 7, 4, 6, 4],
 [7, 7, 5, 4, 5],
 [7, 7, 5, 5, 4],
 [7, 7, 6, 4, 4]]
  else if t = 29 then [[4, 4, 7, 7, 7],
 [4, 5, 6, 7, 7],
 [4, 5, 7, 6, 7],
 [4, 5, 7, 7, 6],
 [4, 6, 5, 7, 7],
 [4, 6, 6, 6, 7],
 [4, 6, 6, 7, 6],
 [4, 6, 7, 5, 7],
 [4, 6, 7, 6, 6],
 [4, 6, 7, 7, 5],
 [4, 7, 4, 7, 7],
 [4, 7, 5, 6, 7],
 [4, 7, 5, 7, 6],
 [4, 7, 6, 5, 7],
 [4, 7, 6, 6, 6],
 [4, 7, 6, 7, 5],
 [4, 7, 7, 4, 7],
 [4, 7, 7, 5, 6],
 [4, 7, 7, 6, 5],
 [4, 7, 7, 7, 4],
 [5, 4, 6, 7, 7],
 [5, 4, 7, 6, 7],
 [5, 4, 7, 7, 6],
 [5, 5, 5, 7, 7],
 [5, 5, 6, 6, 7],
 [5, 5, 6, 7, 6],
 [5, 5, 7, 5, 7],
 [5, 5, 7, 6, 6],
 [5, 5, 7, 7, 5],
 [5, 6, 4, 7, 7],
 [5, 6, 5, 6, 7],
 [5, 6, 5, 7, 6],
 [5, 6, 6, 5, 7],
 [5, 6, 6, 6, 6],
 [5, 6, 6, 7, 5],
 [5, 6, 7, 4, 7],
 [5, 6, 7, 5, 6],
 [5, 6, 7, 6, 5],
 [5, 6, 7, 7, 4],
 [5, 7, 4, 6, 7],
 [5, 7, 4, 7, 6],
 [5, 7, 5, 5, 7],
 [5, 7, 5, 6, 6],
 [5, 7, 5, 7, 5],
 [5, 7, 6, 4, 7],
 [5, 7, 6, 5, 6],
 [5, 7, 6, 6, 5],
 [5, 7, 6, 7, 4],
 [5, 7, 7, 4, 6],
 [5, 7, 7, 5, 5],
 [5, 7, 7, 6, 4],
 [6, 4, 5, 7, 7],
 [6, 4, 6, 6, 7],
 [6, 4, 6, 7, 6],
 [6, 4, 7, 5, 7],
 [6, 4, 7, 6, 6],
 [6, 4, 7, 7, 5],
 [6, 5, 4, 7, 7],
 [6, 5, 5, 6, 7],
 [6, 5, 5, 7, 6],
 [6, 5, 6, 5, 7],
 [6, 5, 6, 6, 6],
 [6, 5, 6, 7, 5],
 [6, 5, 7, 4, 7],
 [6, 5, 7, 5, 6],
 [6, 5, 7, 6, 5],
 [6, 5, 7, 7, 4],
 [6, 6, 4, 6, 7],
 [6, 6, 4, 7, 6],
 [6, 6, 5, 5, 7],
 [6, 6, 5, 6, 6],
 [6, 6, 5, 7, 5],
 [6, 6, 6, 4, 7],
 [6, 6, 6, 5, 6],
 [6, 6, 6, 6, 5],
 [6, 6, 6, 7, 4],
 [6, 6, 7, 4, 6],
 [6, 6, 7, 5, 5],
 [6, 6, 7, 6, 4],
 [6, 7, 4, 5, 7],
 [6, 7, 4, 6, 6],
 [6, 7, 4, 7, 5],
 [6, 7, 5, 4, 7],
 [6, 7, 5, 5, 6],
 [6, 7, 5, 6, 5],
 [6, 7, 5, 7, 4],
 [6, 7, 6, 4, 6],
 [6, 7, 6, 5, 5],
 [6, 7, 6, 6, 4],
 [6, 7, 7, 4, 5],
 [6, 7, 7, 5, 4],
 [7, 4, 4, 7, 7],
 [7, 4, 5, 6, 7],
 [7, 4, 5, 7, 6],
 [7, 4, 6, 5, 7],
 [7, 4, 6, 6, 6],
 [7, 4, 6, 7, 5],
 [7, 4, 7, 4, 7],
 [7, 4, 7, 5, 6],
 [7, 4, 7, 6, 5],
 [7, 4, 7, 7, 4],
 [7, 5, 4, 6, 7],
 [7, 5, 4, 7, 6],
 [7, 5, 5, 5, 7],
 [7, 5, 5, 6, 6],
 [7, 5, 5, 7, 5],
 [7, 5, 6, 4, 7],
 [7, 5, 6, 5, 6],
 [7, 5, 6, 6, 5],
 [7, 5, 6, 7, 4],
 [7, 5, 7, 4, 6],
 [7, 5, 7, 5, 5],
 [7, 5, 7, 6, 4],
 [7, 6, 4, 5, 7],
 [7, 6, 4, 6, 6],
 [7, 6, 4, 7, 5],
 [7, 6, 5, 4, 7],
 [7, 6, 5, 5, 6],
 [7, 6, 5, 6, 5],
 [7, 6, 5, 7, 4],
 [7, 6, 6, 4, 6],
 [7, 6, 6, 5, 5],
 [7, 6, 6, 6, 4],
 [7, 6, 7, 4, 5],
 [7, 6, 7, 5, 4],
 [7, 7, 4, 4, 7],
 [7, 7, 4, 5, 6],
 [7, 7, 4, 6, 5],
 [7, 7, 4, 7, 4],
 [7, 7, 5, 4, 6],
 [7, 7, 5, 5, 5],
 [7, 7, 5, 6, 4],
 [7, 7, 6, 4, 5],
 [7, 7, 6, 5, 4],
 [7, 7, 7, 4, 4]]
  else enumeratedDegrees t

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma quadLayout_eq (q : Nat) : quadLayout q = rawQuadLayout q := by
  by_cases h1 : q = 1
  · subst q
    decide +kernel
  · by_cases h3 : q = 3
    · subst q
      decide +kernel
    · simp [quadLayout,h1,h3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rawDegrees_eq (t : Nat) : rawDegrees t = enumeratedDegrees t := by
  by_cases h1 : t = 28
  · subst t
    decide +kernel
  · by_cases h3 : t = 29
    · subst t
      decide +kernel
    · simp [rawDegrees,h1,h3]

def admissible (qs ds : List Nat) : Bool :=
  let large := singleLarger qs
  (ds.filter (· == 4)).length ≤ 1 &&
  lowIndices.all (fun i =>
    let d := ds[i]!
    let count := (large.filter (fun m => hits m i)).length
    count ≤ 2 * d - 7 &&
    (d >= 6 || count == 2 * d - 7) &&
    (d != 4 || qs.all (fun q => hits q i)))

def renameMask (p : List Nat) (m : Nat) : Nat :=
  encodeList (lowIndices.filter fun i => hits m p[i]!)

def promote (p qs ds : List Nat) : List Nat × List Nat :=
  (List.insertionSort (· ≤ ·) (qs.map (renameMask p)), p.map fun i => ds[i]!)

lemma listsOf_complete {vals ds : List Nat} (h : ∀ x ∈ ds, x ∈ vals) :
    ds ∈ listsOf vals ds.length := by
  induction ds with
  | nil => simp [listsOf]
  | cons a tail ih =>
    simp only [listsOf, List.length_cons, List.mem_flatMap, List.mem_map]
    exact ⟨a, h a List.mem_cons_self, tail, ih (fun v hv => h v (List.mem_cons_of_mem _ hv)), rfl⟩

lemma quadLayout_complete {qs : List Mask} {q : Nat}
    (hlen : qs.length = q) (hsub : qs.Sublist smallQuads)
    (hlin : ∀ a ∈ qs, ∀ b ∈ qs, a ≠ b → (points 5 (a &&& b)).length ≤ 1) :
    qs ∈ quadLayout q := by
  rw [quadLayout_eq]
  apply List.mem_filter.mpr
  refine ⟨List.mem_sublistsLen.mpr ⟨hsub,hlen⟩, ?_⟩
  apply List.all_eq_true.mpr
  intro a ha
  apply List.all_eq_true.mpr
  intro b hb
  by_cases e : a = b
  · simp [e]
  · simp [e, hlin a ha b hb e]

end E19Compute

namespace E19Compute

def rawProfiles (target : Nat) (qss : List (List Nat)) : List (List Nat × List Nat) :=
  qss.flatMap fun qs => ((rawDegrees target).filter (admissible qs)).map (qs,·)

def unpackPerm (c : Nat) : List Nat :=
  (List.range 5).map fun i => ((c / 64) >>> (3*i)) &&& 7

def checkName (qs ds : List Nat) (c : Nat) : Bool :=
  let p := unpackPerm c
  List.insertionSort (· ≤ ·) p == lowIndices &&
    (profiles[c%64]!) == promote p qs ds && c%64 < profiles.length

def verifyNames (target : Nat) (qss : List (List Nat)) (cs : List Nat) : Bool :=
  let ps := rawProfiles target qss
  ps.length == cs.length && (ps.zip cs).all fun ((qs,ds),c) => checkName qs ds c

lemma verifyNames_sound {target : Nat} {qss : List (List Nat)} {cs : List Nat}
    (h : verifyNames target qss cs = true) {qs ds : List Nat}
    (hq : qs ∈ qss) (hd : ds ∈ rawDegrees target) (ha : admissible qs ds = true) :
    ∃ p, p.Perm lowIndices ∧ promote p qs ds ∈ profiles := by
  obtain ⟨hlen,hall⟩ := Bool.and_eq_true_iff.mp h
  have hm : (qs,ds) ∈ rawProfiles target qss :=
    List.mem_flatMap.mpr ⟨qs,hq,List.mem_map.mpr ⟨ds,List.mem_filter.mpr ⟨hd,ha⟩,rfl⟩⟩
  have he : ((rawProfiles target qss).zip cs).map Prod.fst = rawProfiles target qss :=
    List.map_fst_zip (beq_iff_eq.mp hlen).le
  rw [← he] at hm
  obtain ⟨⟨p,c⟩,hp,rfl⟩ := List.mem_map.mp hm
  have hh : checkName qs ds c = true := List.all_eq_true.mp hall ((qs,ds),c) hp
  simp only [checkName, Bool.and_eq_true_iff, beq_iff_eq, decide_eq_true_eq] at hh
  have hl := List.perm_insertionSort (· ≤ ·) (unpackPerm c)
  rw [hh.1.1] at hl
  refine ⟨unpackPerm c,hl.symm,?_⟩
  rw [← hh.1.2]
  rw [getElem!_pos profiles (c % 64) hh.2]
  exact List.getElem_mem _

end E19Compute

noncomputable section

open private Block Space Frame CriticalCore highPoints deg inc IsProper Colorable
  Frame.size Frame.size_le Frame.linear Frame.cover
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1



open Finset E19Compute
open scoped Classical

namespace E19SevenHigh

private def quads (L : Space) : Space := L.filter fun b => b.card = 4

private def QuadCode {U : Block} (l : LowLabel U) (L : Space) (qs : List Mask) : Prop :=
  qs.Nodup ∧ ∀ m, m ∈ qs ↔ ∃ b ∈ quads L, lowMask l b = m

private lemma lowMask_injective_large {L : Space} {U : Block} (h : Frame L) (l : LowLabel U)
    {a b : Block} (ha : a ∈ L) (hb : b ∈ L)
    (hcard : 2 ≤ (lowSet l a).card) (heq : lowMask l a = lowMask l b) : a = b := by
  have he : lowSet l a = lowSet l b := encode_inj heq
  obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (lowSet l a).card)
  obtain ⟨y, hy⟩ := card_pos.mp
    (show 0 < ((lowSet l a).erase x).card by rw [card_erase_of_mem hx]; omega)
  have hy' := mem_erase.mp hy
  let i : Fin 5 := ⟨x, lowSet_lt l a hx⟩
  let j : Fin 5 := ⟨y,lowSet_lt l a hy'.2⟩
  have hij : l.p i ≠ l.p j := fun hh => hy'.1 (congrArg Fin.val (l.inj hh)).symm
  exact pair_unique h ha hb hij
    ((mem_lowSet l a i).mp hx) ((mem_lowSet l a j).mp hy'.2)
    ((mem_lowSet l b i).mp (he ▸ hx)) ((mem_lowSet l b j).mp (he ▸ hy'.2))

private lemma quad_sizes {L : Space} {U : Block} (h : Profile L U) (l : LowLabel U)
    {b : Block} (hb : b ∈ quads L) : (points 5 (lowMask l b)).length = 2 ∨
      (points 5 (lowMask l b)).length = 3 := by
  have hsz := h.split b (mem_filter.mp hb).1
  have hq := (mem_filter.mp hb).2
  have he := lowMask_size l b
  omega

private lemma quads_code {L : Space} {U : Block} (h : Profile L U) (l : LowLabel U) :
    ∃ qs, QuadCode l L qs ∧
      (qs ∈ quadLayout 1 ∨ qs ∈ quadLayout 3) ∧ qs.length = (quads L).card := by
  let Q := (quads L).image (lowMask l)
  let qs := smallQuads.filter (fun m => decide (m ∈ Q))
  have hq (b : Block) (hb : b ∈ quads L) : lowMask l b ∈ smallQuads := by
    rcases quad_sizes h l hb with hsz | hsz <;>
      simp [smallQuads, lowMask_lt, hsz]
  have hmem (m : Mask) : m ∈ qs ↔ ∃ b ∈ quads L, lowMask l b = m := by
    simp only [qs,List.mem_filter,decide_eq_true_eq,Q,mem_image]
    exact ⟨And.right, by rintro ⟨b,hb,rfl⟩; exact ⟨hq b hb,b,hb,rfl⟩⟩
  have hnd : qs.Nodup := (List.nodup_range.filter _).filter _
  have hcard : qs.length = (quads L).card := by
    rw [← List.toFinset_card_of_nodup hnd, show qs.toFinset = Q from by
      ext m; rw [List.mem_toFinset, hmem, mem_image]]
    apply card_image_of_injOn
    intro a ha b hb e
    refine lowMask_injective_large h.frame l (mem_filter.mp ha).1 (mem_filter.mp hb).1 ?_ e
    rw [← points_length (fun _ hi => lowSet_lt l a hi)]
    change 2 ≤ (points 5 (lowMask l a)).length
    rcases quad_sizes h l ha with hh | hh <;> omega
  have hlin : ∀ a ∈ qs, ∀ b ∈ qs, a ≠ b → (points 5 (a &&& b)).length ≤ 1 := by
    intro a ha b hb hne
    obtain ⟨A,hA,rfl⟩ := (hmem _).mp ha
    obtain ⟨B,hB,rfl⟩ := (hmem _).mp hb
    have he : lowMask l A &&& lowMask l B = lowMask l (A ∩ B) := by
      apply mask_ext
      intro i
      by_cases hi : i < 5
      · let j : Fin 5 := ⟨i,hi⟩
        change hits (lowMask l A &&& lowMask l B) j.val = true ↔ hits (lowMask l (A ∩ B)) j.val = true
        rw [show hits (lowMask l A &&& lowMask l B) j.val =
          (hits (lowMask l A) j.val && hits (lowMask l B) j.val) from Nat.testBit_and ..,
          Bool.and_eq_true, hits_lowMask, hits_lowMask, hits_lowMask, mem_inter]
      · have aux (C : Block) : (lowMask l C).testBit i = false := by
          have hh : 2^5 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
          exact Nat.testBit_lt_two_pow ((lowMask_lt l C).trans_le hh)
        simp [hits, aux, Nat.testBit_and]
    rw [he, lowMask, points_length (fun _ hi => lowSet_lt l (A ∩ B) hi), lowSet_card]
    exact (card_le_card sdiff_subset).trans
      (Frame.linear h.frame A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 (fun e => hne (congrArg (lowMask l) e)))
  refine ⟨qs, ⟨hnd,hmem⟩, ?_, hcard⟩
  rcases h.quad_count with hh | hh
  · exact Or.inl (quadLayout_complete (hcard.trans hh) List.filter_sublist hlin)
  · exact Or.inr (quadLayout_complete (hcard.trans hh) List.filter_sublist hlin)

private lemma subpair_lowMask {U : Block} (l : LowLabel U) {m : Mask} (hm : m < 32)
    (b : Block) :
    hasSubpair (lowMask l b) m = true ↔ ∀ i (hi : i ∈ points 5 m), l.p ⟨i,(mem_points.mp hi).1⟩ ∈ b := by
  constructor
  · intro hh i hi
    have he : lowMask l b &&& m = m := beq_iff_eq.mp hh
    have ht := congrArg (fun n : Nat => n.testBit i) he
    rw [Nat.testBit_and, show m.testBit i = true from (mem_points.mp hi).2] at ht
    exact (hits_lowMask l b ⟨i,(mem_points.mp hi).1⟩).mp (by simpa [hits] using ht)
  · intro hh
    apply beq_iff_eq.mpr
    apply mask_ext
    intro i
    simp only [hits,Nat.testBit_and,Bool.and_eq_true]
    constructor
    · exact And.right
    · intro hi
      have hib : i < 5 := by
        by_contra hn
        have hzero := Nat.testBit_lt_two_pow (x := m) (i := i) (hm.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ i)))
        simp [hzero] at hi
      exact ⟨(hits_lowMask l b ⟨i,hib⟩).mpr (hh i (mem_points.mpr ⟨hib,hi⟩)),hi⟩

private lemma largeMask_spec {U : Block} {L : Space} (h : Profile L U) (l : LowLabel U)
    {qs : List Mask} (hq : QuadCode l L qs) (m : Mask) :
    m ∈ singleLarger qs ↔ ∃ b ∈ single L U, 3 ≤ b.card ∧ lowMask l b = m := by
  constructor
  · intro hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨hmq,hsz⟩ := List.mem_filter.mp hm
      obtain ⟨b,hb,e⟩ := (hq.2 m).mp hmq
      refine ⟨b, mem_filter.mpr ⟨(mem_filter.mp hb).1, ?_⟩, by have := (mem_filter.mp hb).2; omega, e⟩
      have hh := lowMask_size l b
      rw [e, beq_iff_eq.mp hsz, (mem_filter.mp hb).2] at hh
      omega
    · obtain ⟨hm, hnot⟩ := List.mem_filter.mp hm
      obtain ⟨hm, hsz⟩ := List.mem_filter.mp hm
      have hm32 := List.mem_range.mp hm
      have hc : (points 5 m).toFinset.card = 2 := by
        rw [List.toFinset_card_of_nodup (points_nodup _ _), beq_iff_eq.mp hsz]
      obtain ⟨i,j,hij,hijSet⟩ := card_eq_two.mp hc
      have hi : i ∈ points 5 m := List.mem_toFinset.mp (hijSet.symm ▸ mem_insert_self _ _)
      have hj : j ∈ points 5 m := List.mem_toFinset.mp (hijSet.symm ▸ mem_insert_of_mem (mem_singleton_self _))
      let iv : Fin 5 := ⟨i,(mem_points.mp hi).1⟩
      let jv : Fin 5 := ⟨j,(mem_points.mp hj).1⟩
      obtain ⟨b,hb,hib,hjb⟩ := Frame.cover h.frame (l.p iv) (l.p jv)
        (fun e => hij (congrArg Fin.val (l.inj e)))
      have hsub : hasSubpair (lowMask l b) m = true := by
        apply (subpair_lowMask l hm32 b).mpr
        intro k hk
        have hh := List.mem_toFinset.mpr hk
        rw [hijSet, mem_insert, mem_singleton] at hh
        rcases hh with rfl | rfl <;> assumption
      have hb4 : b.card ≠ 4 := by
        intro hb4
        have hmq := (hq.2 _).mpr ⟨b,mem_filter.mpr ⟨hb,hb4⟩,rfl⟩
        have he : qs.any (fun q => hasSubpair q m) = true := List.any_eq_true.mpr ⟨_, hmq,hsub⟩
        simp [he] at hnot
      have hsub' : (points 5 m).toFinset ⊆ lowSet l b :=
        fun i hi => (mem_lowSet l b ⟨i,(mem_points.mp (List.mem_toFinset.mp hi)).1⟩).mpr
          ((subpair_lowMask l hm32 b).mp hsub i (List.mem_toFinset.mp hi))
      have hlow : 2 ≤ (lowSet l b).card := hc ▸ card_le_card hsub'
      have hsize := lowMask_size l b
      rw [lowMask, points_length (fun _ hi' => lowSet_lt l b hi')] at hsize
      have hhi := h.split b hb
      have hle := Frame.size_le h.frame b hb
      have heq : (points 5 m).toFinset = lowSet l b :=
        eq_of_subset_of_card_le hsub' (by omega)
      refine ⟨b,mem_filter.mpr ⟨hb,by omega⟩,by omega, ?_⟩
      apply mask_ext
      intro k
      rw [lowMask,hits_encode,← heq,List.mem_toFinset,mem_points]
      exact ⟨And.right, fun hh => ⟨by
        by_contra! hn
        have hz := Nat.testBit_lt_two_pow (x := m) (i := k)
          (hm32.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hn))
        simp [hits, hz] at hh, hh⟩⟩
  · rintro ⟨b,hb,hsize,rfl⟩
    obtain ⟨hbL,hone⟩ := mem_filter.mp hb
    have hs := lowMask_size l b
    have hle := Frame.size_le h.frame b hbL
    by_cases hb4 : b.card = 4
    · apply List.mem_append_left
      exact List.mem_filter.mpr ⟨(hq.2 _).mpr ⟨b, mem_filter.mpr ⟨hbL,hb4⟩,rfl⟩,
        beq_iff_eq.mpr (by omega)⟩
    · apply List.mem_append_right
      refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (lowMask_lt l b),
        beq_iff_eq.mpr (by omega)⟩, ?_⟩
      by_contra hn
      have hany : qs.any (fun q => hasSubpair q (lowMask l b)) = true := by simpa using hn
      obtain ⟨m,hm,hsub⟩ := List.any_eq_true.mp hany
      obtain ⟨A,hA,rfl⟩ := (hq.2 _).mp hm
      have hsub' : lowSet l b ⊆ lowSet l A := by
        intro i hi
        have hh : i ∈ points 5 (lowMask l b) := mem_points.mpr
          ⟨lowSet_lt l b hi, (hits_encode _ _).mpr hi⟩
        exact (mem_lowSet l A ⟨i,(mem_points.mp hh).1⟩).mpr
          ((subpair_lowMask l (lowMask_lt l b) A).mp hsub i hh)
      obtain ⟨i,j,hij,he⟩ := card_eq_two.mp (show (lowSet l b).card = 2 by
        rw [lowMask, points_length (fun _ hi' => lowSet_lt l b hi')] at hs
        omega)
      have hi : i ∈ lowSet l b := he.symm ▸ mem_insert_self _ _
      have hj : j ∈ lowSet l b := he.symm ▸ mem_insert_of_mem (mem_singleton_self _)
      let iv : Fin 5 := ⟨i,lowSet_lt l b hi⟩
      let jv : Fin 5 := ⟨j,lowSet_lt l b hj⟩
      have hEq := pair_unique h.frame hbL (mem_filter.mp hA).1
        (show l.p iv ≠ l.p jv from fun e => hij (congrArg Fin.val (l.inj e)))
        ((mem_lowSet l b iv).mp hi) ((mem_lowSet l b jv).mp hj)
        ((mem_lowSet l A iv).mp (hsub' hi)) ((mem_lowSet l A jv).mp (hsub' hj))
      exact hb4 (hEq ▸ (mem_filter.mp hA).2)

private lemma largeMask_perm {U : Block} {L : Space} (h : Profile L U) (l : LowLabel U)
    {qs : List Mask} (hq : QuadCode l L qs) :
    (((single L U).filter fun b => 3 ≤ b.card).toList.map (lowMask l)).Perm (singleLarger qs) := by
  apply List.perm_of_nodup_nodup_toFinset_eq
  · apply List.Nodup.map_on
    · intro a ha b hb he
      obtain ⟨ha,ha3⟩ := mem_filter.mp (mem_toList.mp ha)
      obtain ⟨hb,hb3⟩ := mem_filter.mp (mem_toList.mp hb)
      have hh := lowMask_size l a
      rw [lowMask, points_length (fun _ hi => lowSet_lt l a hi)] at hh
      exact lowMask_injective_large h.frame l (mem_filter.mp ha).1 (mem_filter.mp hb).1 (by
        have := (mem_filter.mp ha).2; omega) he
    · exact nodup_toList _
  · unfold singleLarger
    apply List.nodup_append.mpr
    refine ⟨hq.1.filter _, (List.nodup_range.filter _).filter _, ?_⟩
    intro a ha b hb he
    subst b
    have h3 := beq_iff_eq.mp (List.mem_filter.mp ha).2
    have h2 := beq_iff_eq.mp (List.mem_filter.mp (List.mem_filter.mp hb).1).2
    omega
  · ext m
    simpa only [List.mem_toFinset, List.mem_map, mem_toList, mem_filter, exists_prop,
      and_assoc] using (largeMask_spec h l hq m).symm

end E19SevenHigh

end

noncomputable section

open private Block Space Frame deg inc Colorable IsProper
  Frame.size Frame.size_le Frame.linear Frame.cover
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1



open E19Compute Finset
open scoped Classical

namespace E19SevenHigh

private def actualSingles {U : Block} (l : LowLabel U) (L : Space) : List Nat :=
  (single L U).toList.map (lowMask l)

private lemma high_in_single_unique {U : Block} {L : Space} {a : Block}
    (ha : a ∈ single L U) :
    ∃ v ∈ U, v ∈ a ∧ ∀ w ∈ U, w ∈ a → w = v := by
  obtain ⟨v,hv⟩ := card_eq_one.mp (mem_filter.mp ha).2
  have hv' : v ∈ a ∩ U := hv.symm ▸ mem_singleton_self _
  refine ⟨v,(mem_inter.mp hv').2,(mem_inter.mp hv').1, ?_⟩
  intro w hw hwa
  have h := mem_inter.mpr ⟨hwa,hw⟩
  rw [hv,mem_singleton] at h
  exact h

private def blocksFor {L : Space} {U : Block} (h : Profile L U) (v : ↑U) :
    Block × Block :=
  let e := card_eq_two.mp (high_single h v.2)
  (Classical.choose e, Classical.choose (Classical.choose_spec e))

private lemma blocksFor_spec {L : Space} {U : Block} (h : Profile L U) (v : ↑U) :
    (blocksFor h v).1 ≠ (blocksFor h v).2 ∧
    inc (single L U) v = {(blocksFor h v).1, (blocksFor h v).2} :=
  Classical.choose_spec (Classical.choose_spec (card_eq_two.mp (high_single h v.2)))

private lemma blocksFor_mem {L : Space} {U : Block} (h : Profile L U) (v : ↑U) :
    (blocksFor h v).1 ∈ single L U ∧ (blocksFor h v).2 ∈ single L U ∧
    v.1 ∈ (blocksFor h v).1 ∧ v.1 ∈ (blocksFor h v).2 := by
  have h1 : (blocksFor h v).1 ∈ inc (single L U) v := by rw [(blocksFor_spec h v).2]; simp
  have h2 : (blocksFor h v).2 ∈ inc (single L U) v := by rw [(blocksFor_spec h v).2]; simp
  exact ⟨(mem_filter.mp h1).1,(mem_filter.mp h2).1,(mem_filter.mp h1).2,(mem_filter.mp h2).2⟩

private lemma rowBlocks_perm {L : Space} {U : Block} (h : Profile L U) :
    (U.attach.toList.flatMap (fun v => [(blocksFor h v).1,(blocksFor h v).2])).Perm
      (single L U).toList := by
  apply (List.perm_ext_iff_of_nodup ?_ (nodup_toList _)).mpr
  · intro b
    simp only [List.mem_flatMap, mem_toList, mem_attach, true_and]
    constructor
    · rintro ⟨v,hv⟩
      have hb : b ∈ inc (single L U) v := by simpa [(blocksFor_spec h v).2] using hv
      exact (mem_filter.mp hb).1
    · intro hb
      obtain ⟨v,hv,hvb,_⟩ := high_in_single_unique hb
      have hinc : b ∈ inc (single L U) v := mem_filter.mpr ⟨hb,hvb⟩
      exact ⟨⟨v,hv⟩, by simpa [(blocksFor_spec h (⟨v,hv⟩ : ↑U)).2] using hinc⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun v _ => by simp [(blocksFor_spec h v).1], ?_⟩
    have hinj (x y : ↑U) (hxy : x ≠ y) : List.Disjoint
        [(blocksFor h x).1,(blocksFor h x).2] [(blocksFor h y).1,(blocksFor h y).2] := by
      intro b hx hy
      have xmem : b ∈ inc (single L U) x := by simpa [(blocksFor_spec h x).2] using hx
      have ymem : b ∈ inc (single L U) y := by simpa [(blocksFor_spec h y).2] using hy
      obtain ⟨v,_,_,hu⟩ := high_in_single_unique (mem_filter.mp xmem).1
      exact hxy (Subtype.ext ((hu _ x.2 (mem_filter.mp xmem).2).trans
        (hu _ y.2 (mem_filter.mp ymem).2).symm))
    exact (nodup_toList _).pairwise_of_forall_ne (fun x _ y _ e => hinj x y e)

structure HighLabel (U : Block) where
  p : Fin 7 → Fin 12
  inj : Function.Injective p
  high : ∀ i, p i ∈ U
  cover : ∀ v ∈ U, ∃ i, p i = v

private def RowSpec {U : Block} (l : LowLabel U) (L : Space) (v : Fin 12) (r : Pair) : Prop :=
  ∃ a b, inc (single L U) v = {a,b} ∧ a ≠ b ∧ lowMask l a = r.1 ∧ lowMask l b = r.2

private lemma sortedRowSpec {L : Space} {U : Block} (h : Profile L U) (l : LowLabel U)
    {qs ds : List Nat} (hp : (actualSingles l L).Perm (singles qs ds)) :
    ∃ r ∈ rowLayouts qs ds, sortedRows r = true ∧
      ∃ hl : HighLabel U, r.length = 7 ∧
        ∀ i : Fin 7, RowSpec l L (hl.p i) r[i.val]! := by
  let x (v : ↑U) := lowMask l (blocksFor h v).1
  let y (v : ↑U) := lowMask l (blocksFor h v).2
  let key (v : ↑U) : Pair := if x v ≤ y v then (x v,y v) else (y v,x v)
  have hk (v : ↑U) : (!meet (x v) (y v)) = true := by
    by_contra hh
    have he : meet (x v) (y v) = true := by simpa using hh
    obtain ⟨i,hi⟩ := meet_encode.mp he
    have hi' := mem_inter.mp hi
    let w : Fin 5 := ⟨i,lowSet_lt l _ hi'.1⟩
    have hn : v.1 ≠ l.p w := fun eq => l.low w (eq ▸ v.2)
    have hm := blocksFor_mem h v
    have he := pair_unique h.frame (mem_filter.mp hm.1).1 (mem_filter.mp hm.2.1).1 hn
      hm.2.2.1 ((hits_lowMask l _ w).mp ((hits_encode _ _).mpr hi'.1))
      hm.2.2.2 ((hits_lowMask l _ w).mp ((hits_encode _ _).mpr hi'.2))
    exact (blocksFor_spec h v).1 he
  let cmp (v w : ↑U) : Bool := decide (rowKey (key v) ≤ rowKey (key w))
  let Z := U.attach.toList.mergeSort cmp
  have hZ : Z.Perm U.attach.toList := List.mergeSort_perm _ _
  have hs : Z.Pairwise fun v w => rowKey (key v) ≤ rowKey (key w) := by
    have htrans (u v w : ↑U) (huv : cmp u v = true) (hvw : cmp v w = true) :
        cmp u w = true := by
      exact decide_eq_true (Nat.le_trans (of_decide_eq_true huv) (of_decide_eq_true hvw))
    have htotal (u v : ↑U) : (cmp u v || cmp v u) = true := by
      rcases Nat.le_total (rowKey (key u)) (rowKey (key v)) with h | h
      · exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true h))
      · exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true h))
    simpa [cmp] using List.pairwise_mergeSort htrans htotal U.attach.toList
  let r := Z.map key
  have hpairs : r.Pairwise (fun a b => rowKey a ≤ rowKey b) := List.pairwise_map.mpr hs
  have hor (p : Pair) (hp' : p ∈ r) : p.1 ≤ p.2 ∧ p.2 < 32 ∧ (!meet p.1 p.2) = true := by
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hp'
    dsimp only [key]
    split_ifs with hv
    · exact ⟨hv,lowMask_lt l _,hk v⟩
    · exact ⟨Nat.le_of_lt (Nat.lt_of_not_ge hv),lowMask_lt l _,by simpa [meet,Nat.and_comm] using hk v⟩
  have hlist : (r.flatMap fun p => [p.1,p.2]).Perm (singles qs ds) := by
    have hh := (rowBlocks_perm h).map (lowMask l)
    rw [List.map_flatMap] at hh
    have hswap : (U.attach.toList.flatMap (fun v => [(key v).1,(key v).2])).Perm
        (U.attach.toList.flatMap (fun v => [x v,y v])) := by
      apply List.Perm.flatMap_left
      intro v hv
      dsimp only [key]
      split_ifs
      · rfl
      · exact List.Perm.swap ..
    rw [show r = Z.map key from rfl, List.flatMap_map]
    exact ((hZ.flatMap (fun _ _ => List.Perm.refl _)).trans hswap).trans (hh.trans hp)
  have hlen : Z.length = 7 := by rw [hZ.length_eq]; simp [h.high_card]
  have hrlen : r.length = 7 := by simpa [r] using hlen
  have hlayout : r ∈ rowLayouts qs ds := by
    have hs' : (singles qs ds).Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
    have hh := layouts_sorted hs' hpairs hlist hor
    rw [hrlen] at hh
    exact hh
  let g (i : Fin 7) : ↑U := Z[i.val]'(by simpa [hlen] using i.isLt)
  let hl : HighLabel U := ⟨fun i => (g i).1, by
    intro i j e
    have hn := hZ.nodup_iff.mpr (nodup_toList _)
    apply Fin.ext
    exact (hn.getElem_inj_iff (i := i.val) (j := j.val)).mp (Subtype.ext e),
    fun i => (g i).2,
    by
      intro v hv
      have hmem : (⟨v,hv⟩ : ↑U) ∈ Z := hZ.mem_iff.mpr (mem_toList.mpr (mem_attach _ _))
      obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hmem
      exact ⟨⟨i,by simpa [hlen] using hi⟩, congrArg Subtype.val e⟩⟩
  refine ⟨r,hlayout,decide_eq_true hpairs,hl,hrlen,fun i => ?_⟩
  have he : r[i.val]! = key (g i) := by
    rw [getElem!_pos _ _ (by simpa [hrlen] using i.isLt)]
    exact List.getElem_map ..
  rw [he]
  dsimp only [key]
  split_ifs
  · exact ⟨_,_,(blocksFor_spec h (g i)).2,(blocksFor_spec h (g i)).1,rfl,rfl⟩
  · exact ⟨_,_,(blocksFor_spec h (g i)).2.trans (pair_comm _ _),(blocksFor_spec h (g i)).1.symm,rfl,rfl⟩

end E19SevenHigh

end

noncomputable section

open private Block Space Frame deg inc Frame.size Frame.size_le
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1


open E19Compute Finset
open scoped Classical

namespace E19SevenHigh

private def degrees {U : Block} (l : LowLabel U) (L : Space) : List Nat :=
  List.ofFn fun i : Fin 5 => deg L (l.p i)

private lemma degrees_get {U : Block} (l : LowLabel U) (L : Space) (i : Fin 5) :
    (degrees l L)[i.val]! = deg L (l.p i) := by
  rw [getElem!_pos _ _ (by simp [degrees])]
  exact List.getElem_ofFn ..

private lemma degrees_sum {L : Space} {U : Block} (h : Profile L U) (l : LowLabel U) :
    2 * (degrees l L).sum + (quads L).card = 59 := by
  have he : (univ : Finset (Fin 5)).image l.p = univ \ U := by
    ext v
    simp only [mem_image, mem_univ, true_and, mem_sdiff]
    exact ⟨by rintro ⟨i,rfl⟩; exact l.low i, l.cover v⟩
  have he' : (degrees l L).sum = ∑ v ∈ univ \ U, deg L v := by
    rw [← he, sum_image (fun a _ b _ e => l.inj e)]
    simp [degrees,Fin.sum_univ_succ, Nat.add_assoc]
  rw [he']
  exact low_sum h

private lemma degrees_mem {L : Space} {U : Block} (h : Profile L U) (l : LowLabel U)
    {t : Nat} (ht : (degrees l L).sum = t) : degrees l L ∈ rawDegrees t := by
  rw [rawDegrees_eq]
  apply List.mem_filter.mpr
  refine ⟨?_,beq_iff_eq.mpr ht⟩
  change _ ∈ listsOf _ 5
  have hdLen : (degrees l L).length = 5 := List.length_ofFn
  have hMem : ∀ d ∈ degrees l L, d ∈ ([4,5,6,7] : List Nat) := by
    intro d hd
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hd
    have hge := degree_ge_four h (l.p i)
    have hle := h.low_degrees (l.p i) (l.low i)
    interval_cases deg L (l.p i) <;> simp
  have h := listsOf_complete hMem
  rw [hdLen] at h
  exact h

private lemma lowSingleton {L : Space} {U : Block} (h : Profile L U) (l : LowLabel U) {b : Block}
    (hb : b ∈ single L U) (hb2 : b.card = 2) :
    ∃ i : Fin 5, lowMask l b = bit i.val := by
  have hx := lowMask_size l b
  have hhi := (mem_filter.mp hb).2
  rw [lowMask, points_length (fun _ hi => lowSet_lt l b hi)] at hx
  obtain ⟨i,hi⟩ := card_eq_one.mp (show (lowSet l b).card = 1 by omega)
  have hv : i ∈ lowSet l b := hi.symm ▸ mem_singleton_self _
  refine ⟨⟨i,lowSet_lt l b hv⟩, ?_⟩
  rw [lowMask,hi,encode]
  simp [encodeList]

private lemma lowSingleton_mem {L : Space} {U : Block} (h : Profile L U) (l : LowLabel U) {b : Block}
    (hb : b ∈ single L U) (i : Fin 5) :
    lowMask l b = bit i.val ↔ b.card = 2 ∧ l.p i ∈ b := by
  constructor
  · intro he
    have hpt := (hits_lowMask l b i).mp (by simp [he,hits,bit])
    have hh := lowMask_size l b
    have hs : (points 5 (bit i.val)).length = 1 := by
      have he' : bit i.val = encode {i.val} := by simp [encode,encodeList]
      rw [he',points_length (by simp [i.isLt]),card_singleton]
    rw [he,hs,(mem_filter.mp hb).2] at hh
    exact ⟨hh.symm,hpt⟩
  · rintro ⟨hb2,hbi⟩
    obtain ⟨j,hj⟩ := lowSingleton h l hb hb2
    have he := (hits_lowMask l b i).mpr hbi
    simp [hj,hits,bit,Nat.testBit_two_pow] at he
    simpa [he] using hj

private lemma mask_count {L : Space} {U : Block} (h : Profile L U) (l : LowLabel U)
    {qs : List Nat} (hq : QuadCode l L qs) (i : Fin 5) :
    2 * deg L (l.p i) - 7 =
      ((singleLarger qs).filter (fun m => hits m i.val)).length +
        (actualSingles l L).count (bit i.val) := by
  have hall : ((actualSingles l L).filter (fun m => hits m i.val)).length =
      deg (single L U) (l.p i) := by
    rw [actualSingles,List.filter_map,List.length_map, ← List.toFinset_card_of_nodup
      ((nodup_toList _).filter _)]
    congr 1
    ext b
    simp [inc,hits_lowMask]
  have hfilter :
      ((actualSingles l L).filter (fun m => 2 ≤ (points 5 m).length)).Perm (singleLarger qs) := by
    rw [actualSingles,List.filter_map]
    have he : ((single L U).toList.filter (fun b => decide (2 ≤ (points 5 (lowMask l b)).length))) =
        (single L U).toList.filter (fun b => decide (3 ≤ b.card)) := by
      apply List.filter_congr
      intro b hb
      have hh := lowMask_size l b
      have hhi := (mem_filter.mp (mem_toList.mp hb)).2
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      omega
    change (List.map _ (List.filter (fun b => decide (2 ≤ (points 5 (lowMask l b)).length)) _)).Perm _
    rw [he]
    apply (List.Perm.map _ ?_).trans (largeMask_perm h l hq)
    apply (List.perm_ext_iff_of_nodup ((nodup_toList _).filter _) (nodup_toList _)).mpr
    simp
  have hp := (List.filter_append_perm
    (fun m => decide (2 ≤ (points 5 m).length))
    ((actualSingles l L).filter (fun m => hits m i.val)))
  have hlarge :
      (((actualSingles l L).filter (fun m => hits m i.val)).filter
        (fun m => decide (2 ≤ (points 5 m).length))).length =
        ((singleLarger qs).filter (fun m => hits m i.val)).length := by
    have he := (hfilter.filter (fun m => hits m i.val)).length_eq
    simp only [List.filter_filter] at he ⊢
    simpa [Bool.and_comm] using he
  have hsmall :
      (((actualSingles l L).filter (fun m => hits m i.val)).filter
        (fun m => !decide (2 ≤ (points 5 m).length))).length =
        (actualSingles l L).count (bit i.val) := by
    rw [List.count_eq_length_filter, List.filter_filter]
    congr 1
    apply List.filter_congr
    intro b hb
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hb
    have hB' := mem_toList.mp hB
    have hsize := Frame.size h.frame B (mem_filter.mp hB').1
    have hh := lowMask_size l B
    have hhi := (mem_filter.mp hB').2
    change (!decide (2 ≤ (points 5 (lowMask l B)).length) && hits (lowMask l B) i.val) =
      (lowMask l B == bit i.val)
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true_iff,beq_iff_eq,lowSingleton_mem h l hB',hits_lowMask]
    have hx : (!decide (2 ≤ (points 5 (lowMask l B)).length)) = true ↔
        ¬ 2 ≤ (points 5 (lowMask l B)).length := by simp
    rw [hx]
    constructor
    · rintro ⟨hn,hi⟩; exact ⟨by omega,hi⟩
    · rintro ⟨h2,hi⟩; exact ⟨by omega,hi⟩
  have hh := hp.length_eq
  rw [List.length_append, hlarge,hsmall,hall,low_single h (l.low i)] at hh
  exact hh.symm

private lemma admissible_actual {L : Space} {U : Block} (h : Profile L U) (l : LowLabel U)
    {qs : List Nat} (hq : QuadCode l L qs) : admissible qs (degrees l L) = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply decide_eq_true_eq.mpr
    rw [degrees,List.ofFn_eq_map,List.filter_map,List.length_map, ← List.toFinset_card_of_nodup
      ((List.nodup_finRange _).filter _)]
    -- Four-degree points appear in every quad, so there is at most one.
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have ha' : deg L (l.p a) = 4 := by simpa using ha
    have hb' : deg L (l.p b) = 4 := by simpa using hb
    exact l.inj (degree_four_unique h ha' hb')
  · apply List.all_eq_true.mpr
    intro n hn
    let i : Fin 5 := ⟨n,List.mem_range.mp hn⟩
    change _ = true
    simp only [show n = i.val from rfl, degrees_get, Bool.and_eq_true_iff,
      Bool.or_eq_true_iff, beq_iff_eq, bne_iff_ne, decide_eq_true_eq]
    have hc := mask_count h l hq i
    refine ⟨⟨by omega, ?_⟩,?_⟩
    · by_cases hi : 6 ≤ deg L (l.p i)
      · exact Or.inl hi
      · right
        have hzero : (actualSingles l L).count (bit i.val) = 0 := by
          apply List.count_eq_zero.mpr
          intro hm
          obtain ⟨b,hb,e⟩ := List.mem_map.mp hm
          have hb' := mem_toList.mp hb
          obtain ⟨hb2,hib⟩ := (lowSingleton_mem h l hb' i).mp e
          exact hi (h.low_pairs b (mem_filter.mp hb').1 hb2 (l.p i) hib (l.low i))
        omega
    · by_cases hi : deg L (l.p i) = 4
      · right
        apply List.all_eq_true.mpr
        intro m hm
        obtain ⟨b,hb,rfl⟩ := (hq.2 m).mp hm
        exact (hits_lowMask l b i).mpr
          (degree_four_quads h hi (mem_filter.mp hb).1 (mem_filter.mp hb).2)
      · exact Or.inl hi

private lemma dec_extras_count (is : List Nat) (h : is.Nodup) (f : Nat → Nat) (i : Nat) :
    (is.flatMap (fun k => List.replicate (f k) (bit k))).count (bit i) =
      if i ∈ is then f i else 0 := by
  induction is with
  | nil => simp
  | cons a as ih =>
    have hh : bit a = bit i ↔ a = i := by
      constructor
      · intro he
        have ht := congrArg (fun n => hits n i) he
        simpa [hits,bit,Nat.testBit_two_pow] using ht
      · rintro rfl; rfl
    rw [List.flatMap_cons,List.count_append,List.count_replicate,ih (List.nodup_cons.mp h).2]
    by_cases ha : a = i
    · subst a
      simp [(List.nodup_cons.mp h).1]
    · simp [hh,ha,Ne.symm ha]

private lemma singles_actual {L : Space} {U : Block} (h : Profile L U) (l : LowLabel U)
    {qs : List Nat} (hq : QuadCode l L qs) :
    (actualSingles l L).Perm (singles qs (degrees l L)) := by
  unfold singles
  refine (List.perm_iff_count.mpr ?_).trans (List.perm_insertionSort _ _).symm
  intro m
  rw [List.count_append]
  by_cases hm : ∃ i : Fin 5, m = bit i.val
  · obtain ⟨i,rfl⟩ := hm
    rw [dec_extras_count lowIndices (List.nodup_range (n := 5)) _ i.val,if_pos (show i.val ∈ lowIndices from List.mem_range.mpr i.isLt),degrees_get]
    have hc : (singleLarger qs).count (bit i.val) = 0 := by
      apply List.count_eq_zero.mpr
      intro hmem
      obtain ⟨b,hb,hb3,he⟩ := (largeMask_spec h l hq _).mp hmem
      have := (lowSingleton_mem h l hb i).mp he
      omega
    rw [hc]
    have hh := mask_count h l hq i
    omega
  · have hs : (lowIndices.flatMap (fun i => List.replicate
        (2 * (degrees l L)[i]! - 7 - (List.filter (fun m => hits m i) (singleLarger qs)).length)
        (bit i))).count m = 0 := by
      apply List.count_eq_zero.mpr
      intro hmem
      obtain ⟨i,hi,hh⟩ := List.mem_flatMap.mp hmem
      exact hm ⟨⟨i,List.mem_range.mp hi⟩, (List.mem_replicate.mp hh).2⟩
    rw [hs,add_zero]
    have hfilter : (actualSingles l L).count m =
        (((single L U).filter fun b => 3 ≤ b.card).toList.map (lowMask l)).count m := by
      rw [List.count_eq_length_filter,List.count_eq_length_filter,actualSingles,
        List.filter_map,List.filter_map,List.length_map,List.length_map,
        ← List.toFinset_card_of_nodup ((nodup_toList _).filter _),
        ← List.toFinset_card_of_nodup ((nodup_toList _).filter _)]
      congr 1
      ext b
      simp only [List.mem_toFinset,List.mem_filter,mem_toList,mem_filter,
        Function.comp_apply,beq_iff_eq]
      refine ⟨?_,fun ⟨⟨hb,_⟩,he⟩ => ⟨hb,he⟩⟩
      rintro ⟨hb,he⟩
      refine ⟨⟨hb,?_⟩,he⟩
      have hMin := Frame.size h.frame b (mem_filter.mp hb).1
      by_contra! hh
      obtain ⟨i,hi⟩ := lowSingleton h l hb (by omega)
      exact hm ⟨i,he.symm.trans hi⟩
    rw [hfilter,(largeMask_perm h l hq).count_eq]

private def checkedNamesProp : Prop :=
  ∀ q t qs ds, (q = 1 ∧ t = 29 ∨ q = 3 ∧ t = 28) →
    qs ∈ quadLayout q → ds ∈ rawDegrees t → admissible qs ds = true →
    ∃ p, p.Perm lowIndices ∧ promote p qs ds ∈ profiles

private lemma relabel_low {U : Block} (lo : LowLabel U) {p : List Nat} (hp : p.Perm lowIndices) :
    ∃ new : LowLabel U,
      (∀ b, renameMask p (lowMask lo b) = lowMask new b) ∧
      (∀ L : Space, p.map (fun i => (degrees lo L)[i]!) = degrees new L) := by
  have hlen : p.length = 5 := by simpa [lowIndices] using hp.length_eq
  have hbd (i : Fin 5) : p[i.val]! < 5 := by
    rw [getElem!_pos _ _ (by simp [hlen])]
    exact List.mem_range.mp (hp.mem_iff.mp (List.getElem_mem _))
  let e (i : Fin 5) : Fin 5 := ⟨p[i.val]!,hbd i⟩
  have hinj : Function.Injective e := by
    intro i j hEq
    have he := congrArg Fin.val hEq
    change p[i.val]! = p[j.val]! at he
    rw [getElem!_pos _ _ (by simp [hlen]), getElem!_pos _ _ (by simp [hlen])] at he
    have hn := hp.nodup_iff.mpr (List.nodup_range (n := 5))
    exact Fin.ext (hn.getElem_inj_iff.mp he)
  have hsurj : Function.Surjective e := Finite.surjective_of_injective hinj
  let new : LowLabel U := ⟨lo.p ∘ e,lo.inj.comp hinj, fun i => lo.low (e i), by
    intro v hv
    obtain ⟨x,rfl⟩ := lo.cover v hv
    obtain ⟨i,rfl⟩ := hsurj x
    exact ⟨i,rfl⟩⟩
  refine ⟨new,?_ ,?_⟩
  · intro b
    apply mask_ext
    intro i
    rw [renameMask,hits_encodeList,List.mem_filter]
    by_cases hi : i < 5
    · let j : Fin 5 := ⟨i,hi⟩
      have hh := hits_lowMask lo b (e j)
      change (i ∈ lowIndices ∧ hits (lowMask lo b) (e j).val = true) ↔
        hits (lowMask new b) j.val = true
      rw [hits_lowMask new b j,hh]
      simp [new,lowIndices,hi]
    · have hzero : (lowMask new b).testBit i = false :=
        Nat.testBit_lt_two_pow ((lowMask_lt new b).trans_le
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ i)))
      simp [hits,hzero,lowIndices,hi]
  · intro L
    apply List.ext_getElem (by simp [hlen,degrees])
    intro i h1 h2
    have hi : i < 5 := by simpa [degrees] using h2
    let j : Fin 5 := ⟨i,hi⟩
    rw [List.getElem_map, ← getElem!_pos p i (by simpa [hlen] using hi)]
    change (degrees lo L)[(e j).val]! = _
    rw [degrees_get]
    exact (show (degrees new L)[i] = deg L (new.p j) from List.getElem_ofFn ..).symm

private lemma renaming_quad {U : Block} {L : Space} (lo new : LowLabel U)
    {qs p : List Nat} (hq : QuadCode lo L qs)
    (hr : ∀ b, renameMask p (lowMask lo b) = lowMask new b) :
    QuadCode new L (promote p qs (degrees lo L)).1 := by
  change QuadCode new L (List.insertionSort (· ≤ ·) (qs.map (renameMask p)))
  have hsort := List.perm_insertionSort (· ≤ ·) (qs.map (renameMask p))
  refine ⟨hsort.nodup_iff.mpr ?_, ?_⟩
  · apply List.Nodup.map_on _ hq.1
    intro a ha b hb he
    obtain ⟨A,hA,rfl⟩ := (hq.2 a).mp ha
    obtain ⟨B,hB,rfl⟩ := (hq.2 b).mp hb
    rw [hr,hr] at he
    -- Equal renamed masks have equal low sets.
    have hs : lowSet new A = lowSet new B := encode_inj he
    apply mask_ext
    intro i
    by_cases hi : i < 5
    · let j : Fin 5 := ⟨i,hi⟩
      obtain ⟨k,hk⟩ := new.cover (lo.p j) (lo.low j)
      have hEq := (mem_lowSet new A k).symm.trans ((show k.val ∈ lowSet new A ↔ k.val ∈ lowSet new B by rw [hs]).trans
        (mem_lowSet new B k))
      change hits (lowMask lo A) j.val = true ↔ hits (lowMask lo B) j.val = true
      rw [hits_lowMask,hits_lowMask]
      simpa [hk] using hEq
    · have hz (X : Block) : (lowMask lo X).testBit i = false :=
        Nat.testBit_lt_two_pow ((lowMask_lt lo X).trans_le
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ i)))
      simp [hits,hz]
  · intro m
    rw [hsort.mem_iff,List.mem_map]
    constructor
    · rintro ⟨m,hm,rfl⟩
      obtain ⟨b,hb,rfl⟩ := (hq.2 m).mp hm
      exact ⟨b,hb,(hr b).symm⟩
    · rintro ⟨b,hb,rfl⟩
      exact ⟨lowMask lo b,(hq.2 _).mpr ⟨b,hb,rfl⟩,hr b⟩

private lemma canonicalProfile {L : Space} {U : Block} (h : Profile L U) (checked : checkedNamesProp) :
    ∃ lo : LowLabel U, ∃ qs ds, (qs,ds) ∈ profiles ∧ QuadCode lo L qs ∧
      (actualSingles lo L).Perm (singles qs ds) := by
  obtain ⟨lo⟩ := low_exists h.high_card
  obtain ⟨qs,hq,hcom,hqLen⟩ := quads_code h lo
  have hsum := degrees_sum h lo
  have hn : ∃ p, p.Perm lowIndices ∧ promote p qs (degrees lo L) ∈ profiles := by
    rcases hcom with h1 | h3
    · have hLen := (List.mem_sublistsLen.mp (List.mem_filter.mp ((quadLayout_eq 1) ▸ h1)).1).2
      exact checked 1 29 qs _ (Or.inl ⟨rfl,rfl⟩) h1
        (degrees_mem h lo (by omega)) (admissible_actual h lo hq)
    · have hLen := (List.mem_sublistsLen.mp (List.mem_filter.mp ((quadLayout_eq 3) ▸ h3)).1).2
      exact checked 3 28 qs _ (Or.inr ⟨rfl,rfl⟩) h3
        (degrees_mem h lo (by omega)) (admissible_actual h lo hq)
  obtain ⟨p,hp,hmem⟩ := hn
  obtain ⟨new,hnew,hdegs⟩ := relabel_low lo hp
  have hq' := renaming_quad lo new hq hnew
  have he : (promote p qs (degrees lo L)).2 = degrees new L := hdegs L
  refine ⟨new,(promote p qs (degrees lo L)).1,(promote p qs (degrees lo L)).2,hmem,hq',?_⟩
  rw [he]
  exact singles_actual h new hq'

end E19SevenHigh

end

noncomputable section

open private Block Space Frame deg inc Frame.size Frame.size_le Frame.cover
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1


open E19Compute Finset
open scoped Classical

namespace E19SevenHigh

private lemma highPairs_mem {i j : Nat} : (i,j) ∈ highPairs ↔ i < j ∧ j < 7 := by
  constructor
  · intro h
    obtain ⟨a,ha,hh⟩ := List.mem_flatMap.mp h
    obtain ⟨b,hb,e⟩ := List.mem_map.mp hh
    have ei := congrArg Prod.fst e
    have ej := congrArg Prod.snd e
    have h1 := List.mem_range.mp ha
    have h2 := List.mem_range.mp hb
    dsimp at ei ej
    omega
  · rintro ⟨hij,hj⟩
    refine List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨j-i-1,List.mem_range.mpr (by omega),?_⟩⟩
    congr 1
    omega

private lemma highPairs_nodup : highPairs.Nodup := by decide

private def highBlock {L : Space} {U : Block} (h : Frame L) (hl : HighLabel U) (i j : Nat) :
    Block :=
  if hij : i < j ∧ j < 7 then
    Classical.choose (Frame.cover h (hl.p ⟨i,by omega⟩) (hl.p ⟨j,hij.2⟩)
      (fun eq => (Nat.ne_of_lt hij.1) (congrArg Fin.val (hl.inj eq))))
  else ∅

private lemma highBlock_spec {L : Space} {U : Block} (h : Frame L) (hl : HighLabel U)
    {i j : Nat} (hij : i < j ∧ j < 7) :
    highBlock h hl i j ∈ L ∧ hl.p ⟨i,by omega⟩ ∈ highBlock h hl i j ∧
      hl.p ⟨j,hij.2⟩ ∈ highBlock h hl i j := by
  unfold highBlock
  rw [dif_pos hij]
  exact Classical.choose_spec (Frame.cover h (hl.p ⟨i,by omega⟩) (hl.p ⟨j,hij.2⟩)
    (fun eq => (Nat.ne_of_lt hij.1) (congrArg Fin.val (hl.inj eq))))

private lemma highBlock_inter {L : Space} {U : Block} (h : Profile L U) (hl : HighLabel U)
    {i j : Nat} (hij : i < j ∧ j < 7) :
    highBlock h.frame hl i j ∩ U = {hl.p ⟨i,by omega⟩,hl.p ⟨j,hij.2⟩} := by
  have hs := highBlock_spec h.frame hl hij
  have hne : hl.p ⟨i,by omega⟩ ≠ hl.p ⟨j,hij.2⟩ :=
    fun eq => (Nat.ne_of_lt hij.1) (congrArg Fin.val (hl.inj eq))
  apply Eq.symm
  apply eq_of_subset_of_card_le
  · intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact mem_inter.mpr ⟨hs.2.1,hl.high _⟩
    · exact mem_inter.mpr ⟨hs.2.2,hl.high _⟩
  · rw [card_pair hne]
    exact (h.split _ hs.1).2

private lemma highBlock_unique {L : Space} {U : Block} (h : Profile L U) (hl : HighLabel U)
    {a : Block} (ha : a ∈ double L U) :
    ∃ i j : Nat, i < j ∧ j < 7 ∧ highBlock h.frame hl i j = a := by
  obtain ⟨hb,hh⟩ := mem_filter.mp ha
  obtain ⟨u,v,huv,heq⟩ := card_eq_two.mp hh
  have hu : u ∈ a ∩ U := heq.symm ▸ mem_insert_self _ _
  have hv : v ∈ a ∩ U := heq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨i,hi⟩ := hl.cover u (mem_inter.mp hu).2
  obtain ⟨j,hj⟩ := hl.cover v (mem_inter.mp hv).2
  have hne : i.val ≠ j.val := fun e => huv (hi.symm.trans ((congrArg hl.p (Fin.ext e)).trans hj))
  rcases lt_or_gt_of_ne hne with hij | hij
  · have hs := highBlock_spec h.frame hl ⟨hij,j.isLt⟩
    exact ⟨i,j,hij,j.isLt,pair_unique h.frame hs.1 hb huv (by simpa [hi] using hs.2.1)
      (by simpa [hj] using hs.2.2) (mem_inter.mp hu).1 (mem_inter.mp hv).1⟩
  · have hs := highBlock_spec h.frame hl ⟨hij,i.isLt⟩
    exact ⟨j,i,hij,i.isLt,pair_unique h.frame hs.1 hb huv.symm (by simpa [hj] using hs.2.1)
      (by simpa [hi] using hs.2.2) (mem_inter.mp hv).1 (mem_inter.mp hu).1⟩

private lemma highBlock_inj {L : Space} {U : Block} (h : Profile L U) (hl : HighLabel U)
    {a b : Pair} (ha : a ∈ highPairs) (hb : b ∈ highPairs)
    (e : highBlock h.frame hl a.1 a.2 = highBlock h.frame hl b.1 b.2) : a = b := by
  obtain ⟨i,j⟩ := a
  obtain ⟨k,l⟩ := b
  have h1 := highPairs_mem.mp ha
  have h2 := highPairs_mem.mp hb
  have he := congrArg (fun s : Block => s ∩ U) e
  rw [highBlock_inter h hl h1, highBlock_inter h hl h2] at he
  have hm1 : hl.p ⟨i,by omega⟩ ∈ ({hl.p ⟨k,by omega⟩, hl.p ⟨l,by omega⟩} : Block) := he ▸ mem_insert_self _ _
  have hm2 : hl.p ⟨j,by omega⟩ ∈ ({hl.p ⟨k,by omega⟩, hl.p ⟨l,by omega⟩} : Block) :=
    he ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [mem_insert,mem_singleton] at hm1 hm2
  have aux (a b : Fin 7) (h : hl.p a = hl.p b) : a.val = b.val := congrArg Fin.val (hl.inj h)
  rcases hm1 with h3 | h3 <;> rcases hm2 with h4 | h4 <;>
    have h5 := aux _ _ h3 <;> have h6 := aux _ _ h4 <;> simp at h5 h6 <;>
    first | exact Prod.ext h5 h6 | omega

private def actualMatches {L : Space} {U : Block} (h : Profile L U) (lo : LowLabel U)
    (hl : HighLabel U) (v : Fin 5) : List Pair :=
  highPairs.filter fun (i,j) => hits (lowMask lo (highBlock h.frame hl i j)) v.val

private lemma match_mem {L : Space} {U : Block} (h : Profile L U) (lo : LowLabel U)
    (hl : HighLabel U) (v : Fin 5) (e : Pair) :
    e ∈ actualMatches h lo hl v ↔
      e ∈ highPairs ∧ lo.p v ∈ highBlock h.frame hl e.1 e.2 := by
  cases e
  simp [actualMatches,hits_lowMask]

private lemma high_in_edge {L : Space} {U : Block} (h : Profile L U) (hl : HighLabel U)
    {a : Pair} (ha : a ∈ highPairs) {i : Fin 7} :
    i.val ∈ [a.1,a.2] ↔ hl.p i ∈ highBlock h.frame hl a.1 a.2 := by
  obtain ⟨a,b⟩ := a
  have hab := highPairs_mem.mp ha
  rw [← show hl.p i ∈ highBlock h.frame hl a b ∩ U ↔ hl.p i ∈ highBlock h.frame hl a b from by
    simp [hl.high i]]
  rw [highBlock_inter h hl hab]
  simp [hl.inj.eq_iff, Fin.ext_iff]

private lemma match_flat_perm {L : Space} {U : Block} (h : Profile L U) (lo : LowLabel U)
    (hl : HighLabel U) {r : List Pair} (hr : ∀ i : Fin 7, RowSpec lo L (hl.p i) r[i.val]!)
    (v : Fin 5) :
    ((actualMatches h lo hl v).flatMap fun (i,j) => [i,j]).Perm (remaining r v.val) := by
  apply (List.perm_ext_iff_of_nodup ?_ (List.nodup_range.filter _)).mpr
  · intro i
    have hright : i ∈ remaining r v.val ↔ i < 7 ∧
        ¬∃ a ∈ inc (single L U) (if hi : i < 7 then hl.p ⟨i,hi⟩ else 0), lo.p v ∈ a := by
      simp only [remaining,List.mem_filter,highIndices,List.mem_range]
      by_cases hi : i < 7
      · obtain ⟨a,b,heq,_,ha,hb⟩ := hr ⟨i,hi⟩
        change (_ ∧ _ ) ↔ _
        rw [dif_pos hi, heq, ← ha, ← hb]
        simp [hi,← Bool.not_eq_true, hits_lowMask]
      · simp [hi]
    change _ ↔ i ∈ remaining r v.val
    rw [hright]
    constructor
    · intro hi
      obtain ⟨e,he,him⟩ := List.mem_flatMap.mp hi
      obtain ⟨he,hem⟩ := (match_mem h lo hl v e).mp he
      have hei : i < 7 := by
        obtain ⟨a,b⟩ := e
        have hh := highPairs_mem.mp he
        simp at him
        rcases him with rfl | rfl <;> omega
      refine ⟨hei, ?_⟩
      rw [dif_pos hei]
      rintro ⟨a,ha,hv⟩
      have hup := (mem_filter.mp ha).2
      obtain ⟨has,ha1⟩ := mem_filter.mp (mem_filter.mp ha).1
      have hes := highBlock_spec h.frame hl (highPairs_mem.mp he)
      have heq := pair_unique h.frame has hes.1
        (show hl.p ⟨i,hei⟩ ≠ lo.p v from fun e => lo.low v (e ▸ hl.high _))
        hup hv ((high_in_edge h hl he).mp him) hem
      have hab := highPairs_mem.mp he
      have hc := highBlock_inter h hl hab
      have hc := congrArg Finset.card hc
      rw [← heq, ha1] at hc
      simp [hl.inj.ne (show (⟨e.1,by omega⟩ : Fin 7) ≠ ⟨e.2,by omega⟩ from
        fun e => (Nat.ne_of_lt hab.1) (congrArg Fin.val e))] at hc
    · rintro ⟨hi,hno⟩
      rw [dif_pos hi] at hno
      obtain ⟨a,ha,hia,hva⟩ := Frame.cover h.frame (hl.p ⟨i,hi⟩) (lo.p v)
        (fun e => lo.low v (e ▸ hl.high _))
      have hha := h.split a ha
      have hdual : a ∈ double L U := by
        apply mem_filter.mpr
        refine ⟨ha,?_⟩
        by_contra hn
        have hp : a ∈ inc (single L U) (hl.p ⟨i,hi⟩) :=
          mem_filter.mpr ⟨mem_filter.mpr ⟨ha,by omega⟩,hia⟩
        exact hno ⟨a,hp,hva⟩
      obtain ⟨j,k,hjk,hk,e⟩ := highBlock_unique h hl hdual
      have hmem := highPairs_mem.mpr ⟨hjk,hk⟩
      exact List.mem_flatMap.mpr ⟨(j,k),(match_mem h lo hl v _).mpr ⟨hmem,e.symm ▸ hva⟩,
        (high_in_edge h hl hmem).mpr (e.symm ▸ hia)⟩
  · rw [List.nodup_flatMap]
    refine ⟨?_,?_⟩
    · intro e he
      obtain ⟨i,j⟩ := e
      have hh := highPairs_mem.mp ((match_mem h lo hl v _).mp he).1
      simpa using Nat.ne_of_lt hh.1
    · apply List.Pairwise.imp_of_mem _ (highPairs_nodup.filter (fun e =>
          hits (lowMask lo (highBlock h.frame hl e.1 e.2)) v.val))
      intro a b ha hb hne i ha' hb'
      obtain ⟨hpa,hva⟩ := (match_mem h lo hl v a).mp ha
      obtain ⟨hpb,hvb⟩ := (match_mem h lo hl v b).mp hb
      have hi : i < 7 := by
        have hh := highPairs_mem.mp hpa
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha'
        rcases ha' with he | he <;> omega
      let iv : Fin 7 := ⟨i,hi⟩
      have hes := highBlock_spec h.frame hl (highPairs_mem.mp hpa)
      have hfs := highBlock_spec h.frame hl (highPairs_mem.mp hpb)
      exact hne (highBlock_inj h hl hpa hpb (pair_unique h.frame hes.1 hfs.1
        (show hl.p iv ≠ lo.p v from fun e => lo.low v (e ▸ hl.high _))
        ((high_in_edge h hl hpa).mp ha') hva ((high_in_edge h hl hpb).mp hb') hvb))

end E19SevenHigh

end

noncomputable section

open private Block Space Frame deg inc Frame.size_le
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1

open E19Compute Finset
open scoped Classical

namespace E19SevenHigh

private lemma layouts_increasing {n : Nat} {xs : List Nat} {ok : Pair → Bool} {ys : List Pair}
    (hs : xs.Pairwise (· < ·)) (hy : ys ∈ layouts n xs ok) :
    ∀ y ∈ ys, y.1 < y.2 := by
  induction n generalizing xs ys with
  | zero =>
    cases xs <;> simp [layouts] at hy
    subst ys
    simp
  | succ n ih =>
    cases xs with
    | nil => simp [layouts] at hy
    | cons a as =>
      obtain ⟨b,hb,hh⟩ := List.mem_flatMap.mp hy
      have hOK : ok (a,b) = true := by
        by_contra! hn
        simp [hn] at hh
      rw [if_pos hOK] at hh
      obtain ⟨tail,ht,rfl⟩ := List.mem_map.mp hh
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact (List.pairwise_cons.mp hs).1 b (List.mem_eraseDups.mp hb)
      · exact ih (List.Pairwise.sublist List.erase_sublist (List.pairwise_cons.mp hs).2) ht y hy

private lemma layout_matches {L : Space} {U : Block} (h : Profile L U) (lo : LowLabel U)
    (hl : HighLabel U) {r : List Pair}
    (hr : ∀ i : Fin 7, RowSpec lo L (hl.p i) r[i.val]!) (v : Fin 5) :
    ∃ es ∈ highMatchings r v.val, es.Perm (actualMatches h lo hl v) := by
  let xs := remaining r v.val
  let ys := actualMatches h lo hl v
  have hp := match_flat_perm h lo hl hr v
  have hlen : ys.length = xs.length / 2 := by
    have he : (ys.flatMap fun p => [p.1,p.2]).length = 2 * ys.length := by
      induction ys with
      | nil => rfl
      | cons a as ih => simp [ih]; omega
    have hs := hp.length_eq
    change (ys.flatMap fun p => [p.1,p.2]).length = xs.length at hs
    omega
  obtain ⟨es,hes,zs,hz,hRel⟩ := layouts_complete (fun p : Pair => p) (fun _ => true)
    (fun _ _ => rfl) hlen hp (fun _ _ => rfl)
  have hord := layouts_increasing (xs := xs)
    ((List.pairwise_lt_range (n := 7)).filter _) hes
  have hys : ∀ y ∈ zs, y.1 < y.2 := fun y hy =>
    (highPairs_mem.mp ((match_mem h lo hl v y).mp (hz.mem_iff.mp hy)).1).1
  have aux {xs ys : List Pair} (hr : List.Forall₂ (fun (a b : Pair) => b = a ∨ b = a.swap) xs ys)
      (hx : ∀ x ∈ xs, x.1 < x.2) (hy : ∀ y ∈ ys, y.1 < y.2) : xs = ys := by
    induction hr with
    | nil => rfl
    | cons ha _ ih =>
      have heq := ha.elim id (fun e => by
        have hlt := hy _ List.mem_cons_self
        rw [e] at hlt
        have hlt' := hx _ List.mem_cons_self
        exact (Nat.lt_asymm hlt' hlt).elim)
      rw [heq,ih (fun x hx' => hx x (List.mem_cons_of_mem _ hx'))
        (fun y hy' => hy y (List.mem_cons_of_mem _ hy'))]
  have eqLists := aux hRel hys hord
  exact ⟨es,hes,eqLists ▸ hz⟩

private lemma cartesian_mem {α β : Type} (xs : List α) (choices : α → List β)
    (f : α → β) (hf : ∀ a ∈ xs, f a ∈ choices a) :
    xs.map f ∈ xs.foldr (fun a ls => (choices a).flatMap fun b => ls.map (b::·)) [[]] := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    exact List.mem_flatMap.mpr ⟨f a,hf a List.mem_cons_self,
      List.mem_map.mpr ⟨_,ih (fun b hb => hf b (List.mem_cons_of_mem _ hb)),rfl⟩⟩

private lemma extensions_complete {L : Space} {U : Block} (h : Profile L U) (lo : LowLabel U)
    (hl : HighLabel U) {r : List Pair}
    (hr : ∀ i : Fin 7, RowSpec lo L (hl.p i) r[i.val]!) :
    ∃ hm ∈ extensions r, hm.length = 5 ∧
      ∀ v : Fin 5, hm[v.val]!.Perm (actualMatches h lo hl v) := by
  choose es hmem hp using layout_matches h lo hl hr
  let f (v : Nat) := if hv : v < 5 then es ⟨v,hv⟩ else []
  refine ⟨lowIndices.map f, cartesian_mem lowIndices (highMatchingsFast r) f ?_, by simp [lowIndices], ?_⟩
  · intro a ha
    rw [highMatchingsFast_eq]
    simpa only [f,dif_pos (List.mem_range.mp ha)] using hmem ⟨a,List.mem_range.mp ha⟩
  · intro v
    rw [getElem!_pos _ _ (by simp [lowIndices]), List.getElem_map]
    change (f (List.range 5)[v.val]).Perm _
    rw [List.getElem_range]
    simpa only [f,dif_pos v.isLt] using hp v

private lemma pairMask_card (i j : Fin 5) (hne : i ≠ j) :
    (points 5 (bit i.val ||| bit j.val)).length = 2 := by
  have he : bit i.val ||| bit j.val = encode ({i.val,j.val} : Finset Nat) := by
    apply mask_ext
    intro k
    rw [hits_encode]
    simp only [hits,bit,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,
      mem_insert,mem_singleton]
    exact or_congr eq_comm eq_comm
  have hbd : ∀ x ∈ ({i.val,j.val} : Finset Nat), x < 5 := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact i.isLt
    · exact j.isLt
  rw [he,points_length hbd,card_pair (fun e => hne (Fin.ext e))]

private lemma matched_quads {L : Space} {U : Block} (h : Profile L U) (lo : LowLabel U)
    (hl : HighLabel U) {qs : List Nat} (hq : QuadCode lo L qs)
    {hm : List (List Pair)} (hh : ∀ v : Fin 5, hm[v.val]!.Perm (actualMatches h lo hl v))
    (i j : Fin 5) (hne : i ≠ j) :
    quadShare qs hm i.val j.val = true := by
  let sel := hm[i.val]!.filter fun e => hm[j.val]!.contains e
  have hmem (e : Pair) : e ∈ sel ↔ e ∈ highPairs ∧
      lo.p i ∈ highBlock h.frame hl e.1 e.2 ∧ lo.p j ∈ highBlock h.frame hl e.1 e.2 := by
    simp only [sel,List.mem_filter,List.contains_iff_mem,(hh i).mem_iff,(hh j).mem_iff,match_mem]
    tauto
  have hn : sel.Nodup := ((hh i).nodup_iff.mpr (highPairs_nodup.filter _)).filter _
  have hle : sel.length ≤ 1 := by
    rw [← List.toFinset_card_of_nodup hn, Finset.card_le_one]
    intro a ha b hb
    obtain ⟨ha,hai,haj⟩ := (hmem a).mp (List.mem_toFinset.mp ha)
    obtain ⟨hb,hbi,hbj⟩ := (hmem b).mp (List.mem_toFinset.mp hb)
    exact highBlock_inj h hl ha hb (pair_unique h.frame
      (highBlock_spec h.frame hl (highPairs_mem.mp ha)).1
      (highBlock_spec h.frame hl (highPairs_mem.mp hb)).1
      (fun e => hne (lo.inj e)) hai haj hbi hbj)
  have hiff : (∃ a, a ∈ sel) ↔ (bit i.val ||| bit j.val) ∈ qs := by
    constructor
    · rintro ⟨a,ha⟩
      obtain ⟨ha,hi,hj⟩ := (hmem a).mp ha
      let b := highBlock h.frame hl a.1 a.2
      have hbound := highPairs_mem.mp ha
      have hs := highBlock_spec h.frame hl hbound
      have hhigh : (b ∩ U).card = 2 := by
        rw [highBlock_inter h hl hbound,card_pair]
        exact (fun e => (Nat.ne_of_lt hbound.1) (congrArg Fin.val (hl.inj e)))
      have hsublow : ({i.val,j.val} : Finset Nat) ⊆ lowSet lo b := by
        intro k hk
        simp only [mem_insert,mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact (mem_lowSet lo b i).mpr hi
        · exact (mem_lowSet lo b j).mpr hj
      have hp := lowMask_size lo b
      rw [lowMask, points_length (fun _ hx => lowSet_lt lo b hx),hhigh] at hp
      have hleB := Frame.size_le h.frame b hs.1
      have hc := card_le_card hsublow
      rw [card_pair (show i.val ≠ j.val from fun e => hne (Fin.ext e))] at hc
      have hlow : lowSet lo b = {i.val,j.val} :=
        (eq_of_subset_of_card_le hsublow (by
          rw [card_pair (show i.val ≠ j.val from fun e => hne (Fin.ext e))]
          omega)).symm
      refine (hq.2 _).mpr ⟨b,mem_filter.mpr ⟨hs.1,by omega⟩,?_⟩
      rw [lowMask,hlow]
      apply mask_ext
      intro k
      rw [hits_encode]
      simp only [hits,bit,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,
      mem_insert,mem_singleton]
      exact or_congr eq_comm eq_comm
    · intro hq'
      obtain ⟨b,hb,he⟩ := (hq.2 _).mp hq'
      have hsz := lowMask_size lo b
      rw [he,pairMask_card i j hne,(mem_filter.mp hb).2] at hsz
      have du : b ∈ double L U := mem_filter.mpr ⟨(mem_filter.mp hb).1,by omega⟩
      obtain ⟨a,c,hac,hc,e⟩ := highBlock_unique h hl du
      refine ⟨(a,c),(hmem _).mpr ⟨highPairs_mem.mpr ⟨hac,hc⟩,?_⟩⟩
      rw [e,← hits_lowMask,← hits_lowMask,he]
      simp [hits,bit]
  unfold quadShare
  change (sel.length == (if qs.contains (bit i.val ||| bit j.val) then 1 else 0)) = true
  apply beq_iff_eq.mpr
  by_cases hx : (bit i.val ||| bit j.val) ∈ qs
  · have hp : 0 < sel.length := List.length_pos_iff_exists_mem.mpr (hiff.mpr hx)
    simp [hx,show sel.length = 1 by omega]
  · have he : sel = [] := by
      by_contra hn
      exact hx (hiff.mp (List.exists_mem_of_ne_nil _ hn))
    simp [he,hx]

private lemma valid_actual {L : Space} {U : Block} (h : Profile L U) (lo : LowLabel U)
    (hl : HighLabel U) {qs : List Nat} (hq : QuadCode lo L qs) {r : List Pair}
    {hm : List (List Pair)} (hh : ∀ v : Fin 5, hm[v.val]!.Perm (actualMatches h lo hl v)) :
    valid qs r hm = true := by
  apply List.all_eq_true.mpr
  intro i hi
  apply List.all_eq_true.mpr
  intro j hj
  have hi' := List.mem_range.mp hi
  have hj' := List.mem_range.mp hj
  exact matched_quads h lo hl hq hh ⟨i,hi'⟩ ⟨j,by omega⟩
    (fun e => (Nat.ne_of_gt hj') (congrArg Fin.val e))

end E19SevenHigh

end

namespace E19Compute

def decodeColors (cert : Nat) (n : Nat) : List Nat :=
  (List.range n).map fun i => (cert >>> (4*i)) &&& 15

def occupied : List (Mask × Nat) → Option Nat
  | [] => some 0
  | (m,c)::rest => do
    let used ← occupied rest
    let next := m <<< (12*c)
    if c < 12 && !meet next used then some (next ||| used) else none

def verifyPacked (ms : List Mask) (c : Nat) : Bool :=
  (occupied (ms.zip (decodeColors c ms.length))).isSome

end E19Compute

namespace E19Compute

private lemma hit_of_no_meet {m n : Nat} (h : meet m n = false) {i : Nat}
    (hm : hits m i = true) (hn : hits n i = true) : False := by
  have hz : m &&& n = 0 := by simpa [meet] using h
  have he := congrArg (fun x : Nat => x.testBit i) hz
  simp [hits] at hm hn
  simp [Nat.testBit_and, hm, hn] at he

private lemma packedHit (mask c i : Nat) :
    hits (mask <<< (12*c)) (12*c+i) = hits mask i := by
  have hle : 12*c ≤ 12*c+i := by omega
  simp [hits,Nat.testBit_shiftLeft,hle]

private lemma occupied_sound {ps : List (Mask × Nat)} {ms : Mask}
    (h : occupied ps = some ms) :
    (∀ p ∈ ps, p.2 < 12 ∧ ∀ i, hits p.1 i = true → hits ms (12*p.2+i) = true) ∧
    (∀ p ∈ ps, ∀ q ∈ ps, p.1 ≠ q.1 → p.2 = q.2 → meet p.1 q.1 = false) := by
  induction ps generalizing ms with
  | nil => simp
  | cons p tail ih =>
    obtain ⟨m,c⟩ := p
    cases e : occupied tail with
    | none => simp [occupied,e] at h
    | some prev =>
      have hh := ih e
      rw [occupied,e] at h
      let next := m <<< (12*c)
      change (if (decide (c < 12) && !meet next prev) = true then
        some (next ||| prev) else none) = some ms at h
      split at h
      · rename_i hp
        have hc : c < 12 := of_decide_eq_true (Bool.and_eq_true_iff.mp hp).1
        have hdis : meet next prev = false := by simpa using (Bool.and_eq_true_iff.mp hp).2
        have he := Option.some.inj h
        subst ms
        have conflict (q : Mask × Nat) (hq : q ∈ tail) (he : c = q.2) :
            meet m q.1 = false := by
          by_contra hn
          have hn' : meet m q.1 = true := by simpa using hn
          have hne : m &&& q.1 ≠ 0 := by simpa [meet] using hn'
          obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero hne
          rw [Nat.testBit_and, Bool.and_eq_true] at hi
          have hav : hits next (12*c+i) = true := by rw [packedHit]; exact hi.1
          have hprev := (hh.1 q hq).2 i hi.2
          rw [← he] at hprev
          exact hit_of_no_meet hdis hav hprev
        refine ⟨?_,?_⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · refine ⟨hc, fun i hi => ?_⟩
            change hits (next ||| prev) (12*c+i) = true
            rw [show hits (next ||| prev) (12*c+i) =
              (hits next (12*c+i) || hits prev (12*c+i)) from Nat.testBit_or ..,
              Bool.or_eq_true_iff]
            exact Or.inl (by rw [packedHit]; exact hi)
          · have hrest := hh.1 p hp
            refine ⟨hrest.1, fun i hi => ?_⟩
            change hits (next ||| prev) (12*p.2+i) = true
            rw [show hits (next ||| prev) (12*p.2+i) =
              (hits next (12*p.2+i) || hits prev (12*p.2+i)) from Nat.testBit_or ..,
              Bool.or_eq_true_iff]
            exact Or.inr (hrest.2 i hi)
        · intro p hp q hq hne heq
          rcases List.mem_cons.mp hp with rfl | hp
          · rcases List.mem_cons.mp hq with rfl | hq
            · exact (hne rfl).elim
            · exact conflict q hq heq
          · rcases List.mem_cons.mp hq with rfl | hq
            · simpa [meet,Nat.and_comm] using conflict p hp heq.symm
            · exact hh.2 p hp q hq hne heq
      · contradiction

lemma verifyPacked_sound {ms : List Mask} {cert : Nat} (h : verifyPacked ms cert = true) :
    ∃ lab : Mask → Fin 12,
      ∀ a ∈ ms, ∀ b ∈ ms, a ≠ b → meet a b = true → lab a ≠ lab b := by
  let pairs := ms.zip (decodeColors cert ms.length)
  obtain ⟨out,hou⟩ : ∃ out, occupied pairs = some out := by
    cases e : occupied pairs with
    | none => change (occupied pairs).isSome = true at h; simp [e] at h
    | some st => exact ⟨st,rfl⟩
  have hs := occupied_sound hou
  have hfst : pairs.map Prod.fst = ms := List.map_fst_zip (by simp [decodeColors])
  let lab (m : Mask) : Fin 12 := Fin.ofNat 12 (((pairs.find? (fun p => p.1 == m)).map Prod.snd).getD 0)
  refine ⟨lab, ?_⟩
  intro a ha b hb hab hm
  have find (m : Mask) (hmem : m ∈ ms) :
      ∃ p, pairs.find? (fun p => p.1 == m) = some p := by
    by_contra! hn
    rw [← hfst] at hmem
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hmem
    have he : pairs.find? (fun w => w.1 == p.1) = none := by
      cases h : pairs.find? (fun w => w.1 == p.1) with
      | none => rfl
      | some q => exact (hn q h).elim
    exact (List.find?_eq_none.mp he) p hp (by simp)
  obtain ⟨p,hp⟩ := find a ha
  obtain ⟨q,hq⟩ := find b hb
  have hpa : p.1 = a := by simpa using List.find?_some hp
  have hqb : q.1 = b := by simpa using List.find?_some hq
  have hpz := List.mem_of_find?_eq_some hp
  have hqz := List.mem_of_find?_eq_some hq
  intro he
  have hcol : p.2 = q.2 := by
    simpa [lab,hp,hq,Fin.ofNat,Nat.mod_eq_of_lt (hs.1 p hpz).1,
      Nat.mod_eq_of_lt (hs.1 q hqz).1] using congrArg Fin.val he
  have hne := hs.2 p hpz q hqz (by simpa [hpa,hqb] using hab) hcol
  rw [hpa,hqb,hm] at hne
  contradiction


end E19Compute

namespace E19Compute

def rowOK (e : Pair) : Bool := !meet e.1 e.2

def successors : List Nat → List (Pair × List Nat)
  | [] => []
  | a::as => (as.eraseDups.filter (fun b => rowOK (a,b))).map fun b => ((a,b),as.erase b)

def branches (qs ds : List Nat) : List (Pair × Pair × List Nat) :=
  (successors (singles qs ds)).flatMap fun (a,rest) =>
    (successors rest).map fun (b,tail) => (a,b,tail)

def chunkRows (a b : Pair) (tail : List Nat) : List (List Pair) :=
  (layouts 5 tail rowOK).map (fun r => a :: b :: r)

def chunkConfigs (qs : List Nat) (a b : Pair) (tail : List Nat) :
    List (List Pair × List (List Pair)) :=
  ((chunkRows a b tail).filter sortedRows).flatMap fun r =>
    ((extensions r).filter (valid qs r)).map (r,·)

def checkZip {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | a::as,b::bs => f a b && checkZip f as bs
  | [],[] => true
  | _,_ => false

def palettes : List Nat := [85611574950825974707218, 85611574952118506972418, 85611727474044176655648, 86592624139258164372048, 5072430418991271125533473, 5072430418997794889421873, 5072430801199796861686803, 5073689484112152215572803, 6073316253365220883445328]
def inflate (c : Nat) : Nat :=
  c / 16 + palettes[c % 16]! * 2^56

def verifyChunk (qs : List Nat) (branch : Pair × Pair × List Nat) (certs : List Nat) : Bool :=
  checkZip (fun (r,hm) c => verifyPacked (rowBlocks r ++ highBlocks hm) (inflate c))
    (chunkConfigs qs branch.1 branch.2.1 branch.2.2) certs

lemma checkZip_sound {α β : Type} {f : α → β → Bool} {xs : List α} {ys : List β}
    (h : checkZip f xs ys = true) {x : α} (hx : x ∈ xs) : ∃ y ∈ ys, f x y = true := by
  induction xs generalizing ys with
  | nil => simp at hx
  | cons a as ih =>
    cases ys with
    | nil => contradiction
    | cons b bs =>
      obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨b,List.mem_cons_self,ha⟩
      · obtain ⟨y,hy,hval⟩ := ih hb hx
        exact ⟨y,List.mem_cons_of_mem _ hy,hval⟩

lemma layout_cons {n : Nat} {xs : List Nat} {r : List Pair}
    (h : r ∈ layouts (n+1) xs rowOK) :
    ∃ step ∈ successors xs, ∃ tail ∈ layouts n step.2 rowOK, r = step.1 :: tail := by
  cases xs with
  | nil => contradiction
  | cons a as =>
    obtain ⟨b,hb,hb'⟩ := List.mem_flatMap.mp h
    by_cases hOK : rowOK (a,b) = true
    · rw [if_pos hOK] at hb'
      obtain ⟨tail,ht,rfl⟩ := List.mem_map.mp hb'
      exact ⟨((a,b),as.erase b),List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨hb,hOK⟩,rfl⟩,tail,ht,rfl⟩
    · simp [hOK] at hb'

lemma chunks_complete {qs ds : List Nat} {rows : List Pair} {hm : List (List Pair)}
    (hr : rows ∈ rowLayouts qs ds) (hs : sortedRows rows = true) (hm' : hm ∈ extensions rows) (hv : valid qs rows hm = true) :
    ∃ branch ∈ branches qs ds, (rows,hm) ∈ chunkConfigs qs branch.1 branch.2.1 branch.2.2 := by
  obtain ⟨⟨a,rest⟩,ha,tail,ht,rfl⟩ := layout_cons hr
  obtain ⟨⟨b,after⟩,hb,rr,hh,rfl⟩ := layout_cons ht
  exact ⟨(a,b,after),List.mem_flatMap.mpr ⟨_,ha,List.mem_map.mpr ⟨_,hb,rfl⟩⟩,
    List.mem_flatMap.mpr ⟨_,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨rr,hh,rfl⟩,hs⟩,
      List.mem_map.mpr ⟨hm,List.mem_filter.mpr ⟨hm',hv⟩,rfl⟩⟩⟩

end E19Compute

noncomputable section

open private Block Space Frame CriticalCore highPoints deg inc Colorable IsProper
  CriticalCore.uncolorable
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1


open E19Compute Finset
open scoped Classical

namespace E19SevenHigh

private def highSet {U : Block} (hi : HighLabel U) (b : Block) : Finset Nat :=
  (univ.filter fun x : Fin 7 => hi.p x ∈ b).image (fun x => x.val + 5)

private def blockCode {U : Block} (lo : LowLabel U) (hi : HighLabel U) (b : Block) : Mask :=
  lowMask lo b ||| encode (highSet hi b)

private lemma highSet_mem {U : Block} (hi : HighLabel U) (b : Block) (j : Fin 7) :
    j.val + 5 ∈ highSet hi b ↔ hi.p j ∈ b := by
  simp only [highSet,mem_image,mem_filter,mem_univ,true_and, Nat.add_right_cancel_iff]
  exact ⟨by rintro ⟨i,hi',e⟩; exact (Fin.ext e : i = j) ▸ hi', fun hj => ⟨j,hj,rfl⟩⟩

private lemma code_low {U : Block} (lo : LowLabel U) (hi : HighLabel U) (b : Block) (i : Fin 5) :
    hits (blockCode lo hi b) i.val = true ↔ lo.p i ∈ b := by
  rw [show hits (blockCode lo hi b) i.val =
    (hits (lowMask lo b) i.val || hits (encode (highSet hi b)) i.val) from Nat.testBit_or ..]
  rw [Bool.or_eq_true_iff, hits_lowMask, hits_encode]
  have hn : i.val ∉ highSet hi b := by
    intro hn
    obtain ⟨j,_,e⟩ := mem_image.mp hn
    have hi := i.isLt
    omega
  simp [hn]

private lemma code_high {U : Block} (lo : LowLabel U) (hi : HighLabel U) (b : Block) (i : Fin 7) :
    hits (blockCode lo hi b) (i.val+5) = true ↔ hi.p i ∈ b := by
  rw [show hits (blockCode lo hi b) (i.val+5) =
    (hits (lowMask lo b) (i.val+5) || hits (encode (highSet hi b)) (i.val+5)) from Nat.testBit_or ..]
  rw [Bool.or_eq_true_iff, hits_encode, highSet_mem]
  have hz : (lowMask lo b).testBit (i.val+5) = false :=
    Nat.testBit_lt_two_pow ((lowMask_lt lo b).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ i.val + 5)))
  simp [hits,hz]

private lemma code_inj {U : Block} (lo : LowLabel U) (hi : HighLabel U) :
    Function.Injective (blockCode lo hi) := by
  intro a b e
  ext v
  by_cases hv : v ∈ U
  · obtain ⟨i,rfl⟩ := hi.cover v hv
    rw [← code_high lo hi a, ← code_high lo hi b, e]
  · obtain ⟨i,rfl⟩ := lo.cover v hv
    rw [← code_low lo hi a, ← code_low lo hi b, e]

private lemma code_meet {U : Block} (lo : LowLabel U) (hi : HighLabel U) {a b : Block}
    (h : (a ∩ b).Nonempty) : meet (blockCode lo hi a) (blockCode lo hi b) = true := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨ha,hb⟩ := mem_inter.mp hv
  have hit (i : Nat) (ha : hits (blockCode lo hi a) i = true)
      (hb : hits (blockCode lo hi b) i = true) : meet (blockCode lo hi a) (blockCode lo hi b) = true := by
    have hne : blockCode lo hi a &&& blockCode lo hi b ≠ 0 := by
      intro h
      have hh := congrArg (fun n => n.testBit i) h
      simp [hits] at ha hb
      simp [Nat.testBit_and,ha,hb] at hh
    simpa [meet] using hne
  by_cases hv' : v ∈ U
  · obtain ⟨i,rfl⟩ := hi.cover v hv'
    exact hit _ ((code_high lo hi a i).mpr ha) ((code_high lo hi b i).mpr hb)
  · obtain ⟨i,rfl⟩ := lo.cover v hv'
    exact hit _ ((code_low lo hi a i).mpr ha) ((code_low lo hi b i).mpr hb)

private lemma highSet_single {U : Block} {L : Space} (hi : HighLabel U) {a : Block}
    (ha : a ∈ single L U) (u : Fin 7) (hu : hi.p u ∈ a) :
    highSet hi a = {u.val+5} := by
  obtain ⟨w,_,_,hw⟩ := high_in_single_unique ha
  ext k
  simp only [highSet,mem_image,mem_filter,mem_univ,true_and,mem_singleton]
  constructor
  · rintro ⟨v,hv,rfl⟩
    have h := (hw _ (hi.high v) hv).trans (hw _ (hi.high u) hu).symm
    rw [hi.inj h]
  · rintro rfl
    exact ⟨u,hu,rfl⟩

private lemma row_code_mem {U : Block} {L : Space} (lo : LowLabel U) (hi : HighLabel U)
    {r : List Pair} (hr : ∀ i : Fin 7, RowSpec lo L (hi.p i) r[i.val]!)
    {a : Block} (ha : a ∈ single L U) :
    blockCode lo hi a ∈ rowBlocks r := by
  obtain ⟨u,hu,hua,_⟩ := high_in_single_unique ha
  obtain ⟨i,rfl⟩ := hi.cover u hu
  obtain ⟨b,c,he,_,hb,hc⟩ := hr i
  have hm : a ∈ inc (single L U) (hi.p i) := mem_filter.mpr ⟨ha,hua⟩
  rw [he,mem_insert,mem_singleton] at hm
  refine List.mem_flatMap.mpr ⟨i.val,List.mem_range.mpr i.isLt,?_⟩
  rw [blockCode,highSet_single hi ha i hua,encode]
  simp only [toList_singleton,encodeList,List.foldr_cons,List.foldr_nil,Nat.or_zero]
  rcases hm with rfl | rfl
  · exact List.mem_cons.mpr (Or.inl (by rw [hb,Nat.or_comm, Nat.add_comm i.val]))
  · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl (by rw [hc,Nat.or_comm,Nat.add_comm i.val]))))

private lemma foldl_code (xs : List Nat) (m : Mask) :
    xs.foldl (fun m k => m ||| bit k) m = m ||| encodeList xs := by
  induction xs generalizing m with
  | nil => simp [encodeList]
  | cons a as ih =>
    rw [List.foldl_cons,ih]
    simp [encodeList,Nat.or_assoc]

private lemma high_code_mem {U : Block} {L : Space} (h : Profile L U)
    (lo : LowLabel U) (hi : HighLabel U) {hm : List (List Pair)}
    (hMatch : ∀ v : Fin 5, hm[v.val]!.Perm (actualMatches h lo hi v))
    {a : Block} (ha : a ∈ double L U) :
    blockCode lo hi a ∈ highBlocks hm := by
  obtain ⟨i,j,hij,hj,e⟩ := highBlock_unique h hi ha
  have hmem := highPairs_mem.mpr ⟨hij,hj⟩
  apply List.mem_map.mpr
  refine ⟨(i,j),hmem,?_⟩
  change bit (5+i) ||| bit (5+j) |||
    ((lowIndices.filter fun k => hm[k]!.contains (i,j)).foldl (fun m k => m ||| bit k) 0)
      = blockCode lo hi a
  rw [foldl_code,Nat.zero_or]
  have hlm : encodeList (lowIndices.filter fun k => hm[k]!.contains (i,j)) = lowMask lo a := by
    apply mask_ext
    intro k
    rw [hits_encodeList,List.mem_filter]
    by_cases hk : k < 5
    · let v : Fin 5 := ⟨k,hk⟩
      change (k ∈ lowIndices ∧ hm[v.val]!.contains (i,j) = true) ↔ hits (lowMask lo a) v.val = true
      rw [List.contains_iff_mem,(hMatch v).mem_iff,match_mem,hits_lowMask,e]
      simp only [lowIndices,List.mem_range,hk,true_and,hmem]
    · have hz : (lowMask lo a).testBit k = false :=
        Nat.testBit_lt_two_pow ((lowMask_lt lo a).trans_le
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ k)))
      simp [lowIndices,hk,hits,hz]
  rw [hlm,blockCode]
  have hHi : encode (highSet hi a) = bit (5+i) ||| bit (5+j) := by
    apply mask_ext
    intro k
    rw [hits_encode]
    have hEq := highBlock_inter h hi ⟨hij,hj⟩
    rw [e] at hEq
    simp only [highSet,mem_image,mem_filter,mem_univ,true_and,
      hits,Nat.testBit_or,bit,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨x,hx,rfl⟩
      have hPt := mem_inter.mpr ⟨hx,hi.high x⟩
      rw [hEq,mem_insert,mem_singleton] at hPt
      rcases hPt with hPt | hPt
      · left
        have h' := congrArg Fin.val (hi.inj hPt)
        simp at h'
        omega
      · right
        have h' := congrArg Fin.val (hi.inj hPt)
        simp at h'
        omega
    · rintro (rfl | rfl)
      · exact ⟨⟨i,by omega⟩,(mem_inter.mp (hEq.symm ▸ mem_insert_self _ _)).1,Nat.add_comm i 5⟩
      · exact ⟨⟨j,hj⟩,(mem_inter.mp (hEq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1,Nat.add_comm j 5⟩
  rw [hHi,Nat.or_comm (lowMask lo a)]

private def checkedChunksProp : Prop :=
  ∀ qs ds, (qs,ds) ∈ profiles → ∀ b ∈ branches qs ds, ∃ certs, verifyChunk qs b certs = true

private lemma colorProfile {L : Space} {U : Block} (h : Profile L U)
    (checkedNames : checkedNamesProp) (checkedChunks : checkedChunksProp) :
    Colorable L := by
  obtain ⟨lo,qs,ds,hprof,hq,hproj⟩ := canonicalProfile h checkedNames
  obtain ⟨r,hr,hs,hi,_,hR⟩ := sortedRowSpec h lo hproj
  obtain ⟨hm,hm',_,hM⟩ := extensions_complete h lo hi hR
  obtain ⟨branch,hb,hconf⟩ := chunks_complete hr hs hm' (valid_actual h lo hi hq hM)
  obtain ⟨certs,hcerts⟩ := checkedChunks qs ds hprof branch hb
  obtain ⟨c,_,hc⟩ := checkZip_sound hcerts hconf
  obtain ⟨lab,hlab⟩ := verifyPacked_sound hc
  have hmem (a : Block) (ha : a ∈ L) : blockCode lo hi a ∈ rowBlocks r ++ highBlocks hm := by
    have hcase := h.split a ha
    rcases (show (a ∩ U).card = 1 ∨ (a ∩ U).card = 2 by omega) with hs | hs
    · exact List.mem_append_left _ (row_code_mem lo hi hR (mem_filter.mpr ⟨ha,hs⟩))
    · exact List.mem_append_right _ (high_code_mem h lo hi hM (mem_filter.mpr ⟨ha,hs⟩))
  exact ⟨lab ∘ blockCode lo hi,fun a ha b hb hne hn =>
    hlab _ (hmem a ha) _ (hmem b hb) (fun e => hne (code_inj lo hi e)) (code_meet lo hi hn)⟩

private lemma closeSeven (names : checkedNamesProp) (chunks : checkedChunksProp) :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro L S h hc hU hEq h35 hq hhi hsplit hmin _
  subst S
  let U := highPoints L
  have hlo : ∀ v ∉ U, deg L v ≤ 7 := by
    intro v hv
    by_contra! hh
    exact hv (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  have hp (b : Block) (hb : b ∈ L) (hb2 : b.card = 2) (v : Fin 12) (hv : v ∈ b)
      (hvU : v ∉ U) : 6 ≤ deg L v := by
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (b ∩ U).card from (hsplit b hb).1)
    obtain ⟨hwb,hwU⟩ := mem_inter.mp hw
    have hn : v ≠ w := fun e => hvU (e.symm ▸ hwU)
    have hb' : ({v,w} : Block) = b := by
      apply eq_of_subset_of_card_le
      · intro x hx
        simp only [mem_insert,mem_singleton] at hx
        exact hx.elim (· ▸ hv) (· ▸ hwb)
      · rw [card_pair hn,hb2]
    have hsum := hmin b hb
    rw [← hb',sum_pair hn,hhi w hwU] at hsum
    omega
  exact CriticalCore.uncolorable hc (colorProfile ⟨h,h35,hU,hq,hhi,hlo,hsplit,hp⟩ names chunks)

end E19SevenHigh

end

namespace E19Compute
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem name1_0 : ∃ cs, verifyNames 29 (((quadLayout 1).drop 0).take 16) cs = true :=
  ⟨[280234, 280235, 276650, 279787, 275755, 272618, 280233, 276649, 272617, 50857, 47273, 43241, 280232, 542314, 542315,
 538730, 542313, 538729, 541419, 537387, 530665, 530666, 83561, 79977, 542312, 71913, 575018, 575019, 571434, 575017,
 571433, 345641, 342057, 575016, 573675, 569643, 559337, 329961, 559338, 559297, 558849, 559296, 329920, 71872, 803946,
 803945, 803947, 796777, 796778, 803499, 792745, 795435, 792746, 115817, 803944, 108649, 104617, 836650, 836649, 836651,
 829481, 829482, 377897, 836648, 370729, 835755, 821417, 827691, 362665, 821418, 821377, 821376, 820481, 362624, 104576,
 868906, 868905, 639529, 868904, 868907, 858153, 628777, 858154, 868459, 854121, 624745, 856363, 854122, 854081, 854080,
 624704, 852737, 108608, 858113, 858112, 628736, 370688, 856321, 1061993, 1061994, 1058409, 1061995, 1058410, 1054377,
 1061547, 1057515, 1054378, 1061992, 144489, 140905, 136873, 1094697, 1094698, 1091113, 1094699, 1091114, 1094696,
 406569, 402985, 1083049, 1093803, 1089771, 394921, 1083050, 1083008, 1083009, 1082561, 394880, 136832, 1126953,
 1126954, 1126952, 668201, 1119785, 1126955, 661033, 1119786, 1115753, 1126507, 657001, 1118443, 1115754, 1115712,
 1115713, 656960, 1114817, 140864, 1119744, 1119745, 660992, 402944, 1118401], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem name1_1 : ∃ cs, verifyNames 29 (((quadLayout 1).drop 16).take 16) cs = true :=
  ⟨[1155624, 1155625, 926249, 1155626, 1152041, 922665, 1155627, 1152042, 1148009, 918633, 1155179, 1151147, 1148010,
 1147968, 918592, 1147969, 1147521, 144448, 1152000, 922624, 1152001, 406528, 1151105, 1155584, 926208, 668160, 1155585,
 1155137], by decide +kernel⟩

private theorem name1_all (k : Nat) (hk : k < 2) :
    ∃ cs, verifyNames 29 (((quadLayout 1).drop (16*k)).take 16) cs = true := by
  interval_cases k
  · exact name1_0
  · exact name1_1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem name3_0 : ∃ cs, verifyNames 28 (((quadLayout 3).drop 0).take 16) cs = true :=
  ⟨[275743, 275740, 272159, 275741, 272156, 275736, 275742, 275739, 272155, 275735, 272151, 275737, 275731, 275733, 272147,
 46366, 46363, 42779, 46359, 42775, 275738, 275732, 275734, 272148, 275730, 272146, 46361, 46355, 46357, 42771, 46354,
 42770, 275729, 537375, 537372, 537374, 537371, 537369, 537363, 530207, 537373, 530203, 537367, 537365, 530204, 537368,
 530199, 530195, 78622, 78619, 537370, 537364, 537362, 71451, 78615, 537366, 530194, 71447, 530196, 78617, 78611, 78610,
 537361, 78613, 71442, 71443, 795422, 795417, 795423, 795419, 795420, 795411, 791839, 791835, 795421, 795413, 795415,
 791836, 791827, 791831, 795416, 107294, 795418, 107291, 795410, 795412, 103707, 791826, 795414, 107287, 791828, 103703,
 107289, 795409, 107282, 107283, 103698, 107285, 103699, 107272, 107271, 78599, 107268, 78596, 46343, 103684, 107269,
 71428, 46340, 42756, 107270, 107266, 107267, 78594, 103683, 71427, 46338, 569631, 569628, 569630, 569627, 569625,
 569619, 340254, 340251, 569626, 569620, 569618, 340249, 340243, 340242, 569617, 558879, 569629, 558875, 569623, 569621,
 329499, 340247, 569622, 558866, 340245, 329490, 558876, 569624, 558871, 558867, 329495, 558868, 329491, 827678, 827673,
 827679, 827675, 827676, 827667, 368926, 827674, 368923, 827666, 827668, 368921, 827665, 368914, 368915, 820511, 820507,
 827677, 827669, 827671, 361755, 820498, 827670, 368919, 361746, 368917, 820508, 820499, 820503, 827672, 820500, 361751,
 361747, 368904, 368903, 340231, 368900, 340228, 368902, 368898, 368899, 340226, 275719, 361732, 368901, 329476, 361731,
 329475, 275716, 272132, 275714, 856350, 856345, 626974, 856346, 626969, 856337, 856351, 856347, 626971, 856338, 626962,
 856348, 856339, 856340, 626963, 852767, 852763, 623387, 852754, 623378, 856349, 856341, 856342, 626965, 856343, 626967,
 852764, 852755, 852756, 623379, 852759, 623383, 856344, 626952, 626951, 626950, 626946, 569607, 626948, 626947, 569604,
 569602, 537351, 623364, 623363, 626949, 558851, 558852, 537348, 537346, 530180, 856328, 856326, 856327, 856322, 827655,
 856323, 856324, 827650, 827652, 795399, 852739, 852740, 820483, 856325, 820484, 795394, 795396, 791812, 43239, 47271,
 71911, 104615, 79975], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem name3_1 : ∃ cs, verifyNames 28 (((quadLayout 3).drop 16).take 16) cs = true :=
  ⟨[108647, 558883, 558882, 558880, 329504, 558881, 820515, 820512, 820514, 361760, 820513, 852771, 852768, 623392, 852770,
 852769, 272615, 276647, 329959, 362663, 530211, 530210, 530208, 530209, 71456, 791843, 791840, 791842, 791841, 103712,
 569639, 827687], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem name3_2 : ∃ cs, verifyNames 28 (((quadLayout 3).drop 32).take 16) cs = true :=
  ⟨[856355, 856352, 626976, 856353, 856354, 50855, 280231, 272610, 272611, 272609, 272608, 43232, 276642, 276641, 276643,
 276640, 47264, 50406, 78630, 78629, 50405, 50404, 43209, 50854, 107301, 107302, 50853, 50852, 47241, 279782, 340262,
 340261, 279780, 279781], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem name3_3 : ∃ cs, verifyNames 28 (((quadLayout 3).drop 48).take 16) cs = true :=
  ⟨[272585, 280230, 368933, 368934, 280228, 280229, 276617, 856335, 856330, 626959, 856331, 626954, 856336, 856332, 626956,
 856333, 852752, 852748, 623372, 856334, 852749, 530663, 559335, 272163, 272162, 272161, 272160, 42784, 538727, 852775,
 795427, 795424, 795425, 795426, 107296, 571431, 856359, 827683, 827680, 827681, 368928, 827682], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem name3_4 : ∃ cs, verifyNames 28 (((quadLayout 3).drop 64).take 16) cs = true :=
  ⟨[279772, 279775, 279773, 272607, 279768, 272604, 279771, 279774, 279767, 272603, 272599, 279763, 279769, 279765, 272595,
 50395, 50398, 50391, 43227, 43223, 279764, 279770, 279766, 272596, 279762, 272594, 50387, 50393, 50389, 43219, 50386,
 43218, 279761, 136871, 394919, 280225, 280226, 280227, 280224, 50848, 136421, 79974, 79973, 136422, 136420, 394469,
 342054, 342053, 394468, 394470, 83559, 530658, 530659, 530656, 530657, 71904, 82662, 46374, 82661, 46373, 82660, 71881,
 542311, 83558, 103717, 83557, 103718, 83556], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem name3_5 : ∃ cs, verifyNames 28 (((quadLayout 3).drop 80).take 16) cs = true :=
  ⟨[538722, 538721, 538720, 538723, 79968, 107273, 541414, 569638, 541412, 569637, 541413, 530633, 542310, 626981, 542308,
 626982, 542309, 827663, 827658, 827664, 827660, 827661, 368911, 827659, 368908, 368906, 820496, 820492, 827662, 361740,
 820493, 538697, 541404, 541407, 541403, 541406, 541395, 541401, 541405, 530655, 541399, 530651, 541397, 541400, 530652,
 530647, 530643, 82651, 82654, 541396, 541402, 541394, 82647, 71899, 541398, 530642, 71895, 530644, 82643, 82649, 82642,
 541393, 82645, 71890, 71891, 140903, 140005, 47270, 140006, 47269, 140004, 1114855, 542305, 542306, 542304, 542307,
 83552, 656101, 571430, 656100, 571429, 656102, 1057497, 1057502, 1057499, 1057503, 1057491, 1057500, 1053915, 1053919,
 1057493, 1057501, 1057495, 1053907, 1053916, 1053911, 1057496, 1057498, 139998, 1057490, 139995, 1057492, 1053906,
 136411, 1057494, 139991, 1053908, 136407, 1057489, 139993, 139986, 139987, 136402, 139989, 136403, 139975, 139976,
 139972, 82631, 82628, 136388, 50375, 139973, 71876, 50372, 43204, 139970, 139974, 139971, 82626, 136387, 71875, 50370], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem name3_6 : ∃ cs, verifyNames 28 (((quadLayout 3).drop 96).take 16) cs = true :=
  ⟨[1053920, 1053923, 1053922, 1053921, 136416, 50825, 1057504, 1057507, 1057505, 1057506, 140000, 139977, 1057482,
 1057487, 1057484, 1057488, 1057485, 1053900, 1053904, 1057486, 1053901, 1057483, 139983, 139980, 136396, 139978,
 559330, 559331, 559328, 329952, 559329, 573671, 344294, 275750, 344293, 344292, 275749, 329929, 575015, 345638, 361765,
 345637, 345636, 361766, 573670, 537382, 573668, 573669, 537381, 559305], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem name3_7 : ∃ cs, verifyNames 28 (((quadLayout 3).drop 112).take 16) cs = true :=
  ⟨[575014, 623397, 575012, 575013, 623398, 795407, 795402, 795408, 795404, 795405, 791824, 791820, 795406, 791821, 107279,
 795403, 107276, 103692, 107274, 571426, 571425, 571424, 342048, 571427, 368905, 626953, 573660, 573663, 573659, 573662,
 573651, 573657, 344283, 344286, 573652, 573658, 573650, 344275, 344281, 344274, 573649, 573661, 559327, 573655, 559323,
 573653, 344279, 329947, 573654, 559314, 344277, 329938, 573656, 559324, 559319, 559315, 329943, 559316, 329939,
 1089767, 401637, 276646, 401638, 401636, 276645, 1118439, 659685, 538726, 659684, 659686, 538725, 575009, 575010,
 575008, 345632, 575011, 1089753, 1089758, 1089755, 1089759, 1089747, 1089756, 1089754, 401630, 1089746, 401627,
 1089748, 1089745, 401625, 401618, 401619, 1082587, 1082591, 1089749, 1089757, 1089751, 1082578, 394459, 1089750,
 401623, 394450, 401621, 1082579, 1082588, 1082583, 1089752, 1082580, 394455, 394451, 401607, 401608, 401604, 344263,
 344260, 401602, 401606, 401603, 344258, 394436, 279751, 401605, 329924, 394435, 329923, 279748, 272580, 279746], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem name3_8 : ∃ cs, verifyNames 28 (((quadLayout 3).drop 128).take 16) cs = true :=
  ⟨[1082592, 1082595, 1082594, 394464, 1082593, 280201, 1089760, 1089763, 1089761, 401632, 1089762, 1089738, 1089743,
 1089740, 1089744, 1089741, 1089739, 401615, 401612, 401610, 1082572, 1082576, 1089742, 394444, 1082573, 401609,
 1118425, 1118430, 1118426, 659678, 1118417, 659673, 1118427, 1118431, 1118418, 659675, 659666, 1118419, 1118428,
 1118420, 659667, 1114843, 1114847, 1114834, 656091, 656082, 1118421, 1118429, 1118422, 659669, 1118423, 659671,
 1114835, 1114844, 1114836, 656083, 1114839, 656087, 1118424, 659655, 659656, 659650, 659654, 659652, 573639, 659651,
 573636, 573634, 656068, 541383, 656067, 659653, 559299, 559300, 541380, 541378, 530628, 1114848, 1114851, 656096,
 1114850, 1114849, 1118432, 1118435, 659680, 1118433, 1118434, 1118410, 1118415, 1118411, 659663, 659658, 1118412,
 1118416, 659660, 1118413, 1114828, 1114832, 656076, 1118414, 1114829, 542281, 659657, 1118406, 1118408, 1118407,
 1118402, 1089735, 1118403, 1118404, 1089730, 1089732, 1057479, 1114819, 1114820, 1082563, 1118405, 1082564, 1057474,
 1057476, 1053892, 792743], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem name3_9 : ∃ cs, verifyNames 28 (((quadLayout 3).drop 144).take 16) cs = true :=
  ⟨[821415, 275747, 275745, 275746, 275744, 46368, 796775, 854119, 537379, 537377, 537376, 537378, 78624, 829479, 858151,
 569635, 569633, 569632, 340256, 569634, 1054375, 1083047, 279777, 279779, 279778, 279776, 50400, 280216, 280220,
 280221, 276636, 280223, 276639, 280215, 276631, 280219, 276635, 280222, 280211, 280213, 276627, 280217, 50839, 47255,
 50843, 47259, 50846, 280212, 280214, 276628, 280218, 280210, 276626, 50835, 50837, 47251, 50841, 50834, 47250, 280209,
 136869, 108645, 108646, 136870, 136868], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem name3_10 : ∃ cs, verifyNames 28 (((quadLayout 3).drop 160).take 16) cs = true :=
  ⟨[394917, 370725, 370726, 394916, 394918, 1058407, 1115751, 541409, 541411, 541408, 541410, 82656, 140901, 104613,
 140902, 104614, 140900, 542296, 542295, 538711, 542291, 542293, 538707, 542300, 542301, 538716, 542299, 538715, 542297,
 542303, 538719, 542302, 83543, 79959, 542292, 542294, 538708, 542290, 538706, 83547, 79963, 542298, 83550, 83539,
 83541, 79955, 83538, 79954, 542289, 83545, 656997, 628773, 656996, 628774, 656998, 1091111, 1119783, 573665, 573667,
 573664, 344288, 573666, 402981, 362661, 402982, 402980, 362662, 661029, 624741, 661028, 661030, 624742, 575000, 574999,
 571415, 574995, 574997, 571411, 345623, 342039, 574996, 574998, 571412, 574994, 571410, 345619, 345621, 342035, 345618,
 342034, 574993, 575004, 575005, 571420, 575003, 571419, 575001, 345627, 342043, 575002, 345625, 575007, 571423, 575006,
 345630], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem name3_11 : ∃ cs, verifyNames 28 (((quadLayout 3).drop 176).take 16) cs = true :=
  ⟨[115815, 115366, 115365, 42790, 42789, 115364, 792738, 792736, 792739, 792737, 104608, 104585, 803943, 115814, 115813,
 71461, 71462, 115812, 796770, 796768, 796769, 796771, 108640, 108617, 803494, 803492, 827686, 827685, 803493, 803942,
 803940, 856357, 856358, 803941, 569616, 569613, 569615, 569612, 569610, 340239, 340236, 569611, 340234, 558864, 569614,
 558860, 329484, 558861], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem name3_12 : ∃ cs, verifyNames 28 (((quadLayout 3).drop 192).take 16) cs = true :=
  ⟨[792713, 796745, 144487, 144037, 144038, 43238, 43237, 144036, 803475, 803484, 803483, 803481, 803487, 803486, 803479,
 803477, 803485, 792731, 792735, 803480, 792727, 792723, 792732, 803476, 803474, 115355, 803482, 115358, 115351, 803478,
 792722, 104603, 104599, 792724, 115347, 115346, 803473, 115353, 115349, 104594, 104595, 1147559, 803937, 803936,
 803938, 803939, 115808, 918181, 918180, 829478, 829477, 918182, 1054368, 1054370, 1054371, 1054369, 136864, 136841,
 1061523, 1061529, 1061531, 1061532, 1061534, 1061535, 1061525, 1061527, 1054363, 1061533, 1054367, 1054355, 1054359,
 1061528, 1054364, 1061522, 1061524, 1061530, 144027, 144030, 1054354, 1061526, 144023, 136859, 1054356, 136855,
 1061521, 144018, 144019, 144025, 136850, 144021, 136851, 144004, 115332, 144007, 115335, 144008, 136836, 144005,
 104580, 50823, 50820, 47236, 144002, 144003, 115330, 144006, 136835, 104579, 50818, 1061536, 1061537, 1061539, 1061538,
 144032, 144009, 1061514, 1061516, 1061517, 1061519, 1061520, 1054348, 1061518, 1054352, 1054349, 1061515, 144012,
 144015, 136844, 144010], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem name3_13 : ∃ cs, verifyNames 28 (((quadLayout 3).drop 208).take 16) cs = true :=
  ⟨[1061991, 144485, 144486, 71909, 71910, 144484, 1148007, 803489, 803488, 803491, 803490, 115360, 803923, 803927, 803925,
 803928, 796759, 796755, 803932, 803931, 803929, 803933, 796763, 796764, 803935, 803934, 796767, 803924, 803922, 115799,
 803926, 796754, 108631, 796756, 115803, 803930, 108635, 115806, 115795, 115794, 803921, 115797, 108626, 108627, 115801,
 918629, 918628, 858149, 858150, 918630, 1058400, 1058402, 1058401, 1058403, 140896, 140873, 1061984, 1061985, 1061986,
 1061987, 144480, 144457, 1061971, 1061973, 1061975, 1058387, 1058391, 1061976, 1061977, 1061979, 1061980, 1058395,
 1061981, 1058396, 1061982, 1061983, 1058399, 1061970, 1061972, 1058386, 1061974, 144471, 1058388, 140887, 1061978,
 144475, 140891, 144478, 1061969, 144466, 144467, 140882, 144469, 140883, 144473, 144452, 115780, 140868, 144453,
 108612, 83524, 79940, 144455, 115783, 83527, 144456, 144450, 144451, 115778, 140867, 108611, 83522, 144454, 1061962,
 1061964, 1061965, 1058380, 1061966, 1058381, 1061967, 1061968, 1058384, 1061963, 144460, 140876, 144463, 144458], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem name3_14 : ∃ cs, verifyNames 28 (((quadLayout 3).drop 224).take 16) cs = true :=
  ⟨[1061540, 1061542, 1089766, 1089765, 1061541, 1061988, 1061990, 1118437, 1118438, 1061989, 573645, 573648, 573644,
 573647, 573642, 344268, 344271, 573643, 344266, 573646, 559312, 559308, 329932, 559309, 1147556, 1147557, 1091110,
 1091109, 1147558, 803469, 803468, 803466, 803472, 803471, 803470, 792716, 792720, 792717, 115340, 803467, 115343,
 104588, 115338, 1148004, 1148005, 1119781, 1119782, 1148006, 803917, 803916, 803914, 803918, 796748, 796749, 803920,
 803919, 796752, 115788, 803915, 108620, 115791, 115786, 574989, 574990, 571405, 574988, 571404, 574986, 345612, 342028,
 574987, 345610, 574992, 571408, 574991, 345615, 1054345, 1058377, 835751, 376998, 376997, 272166, 376996, 272165,
 821410, 821408, 821411, 362656, 821409, 362633], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem name3_15 : ∃ cs, verifyNames 28 (((quadLayout 3).drop 240).take 16) cs = true :=
  ⟨[836647, 377894, 377893, 329509, 377892, 329510, 835750, 835748, 795430, 835749, 795429, 836646, 836644, 852773, 836645,
 852774, 537360, 537357, 537359, 537356, 537354, 530192, 537358, 530188, 530189, 78607, 78604, 537355, 71436, 78602,
 821385, 829474, 829472, 829473, 370720, 829475, 370697, 856329, 1093799, 405669, 405670, 272614, 405668, 272613,
 835731, 835740, 835739, 835737, 835743, 835742, 835732, 835730, 376987, 835738, 376990, 376979, 376978, 835729, 376985,
 835735, 835733, 835741, 821403, 821407, 376983, 835734, 821394, 362651, 376981, 362642, 835736, 821399, 821395, 821404,
 362647, 821396, 362643], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem name3_16 : ∃ cs, verifyNames 28 (((quadLayout 3).drop 256).take 16) cs = true :=
  ⟨[1151143, 921765, 921764, 796774, 921766, 796773, 836641, 836640, 836642, 377888, 836643, 1083040, 1083042, 1083043,
 394912, 1083041, 394889, 1093779, 1093785, 1093787, 1093788, 1093790, 1093791, 1093778, 1093780, 1093786, 405659,
 405662, 1093777, 405650, 405651, 405657, 1093781, 1093783, 1083035, 1093789, 1083039, 1083026, 1093782, 405655, 394907,
 394898, 405653, 1083027, 1083031, 1093784, 1083036, 1083028, 394903, 394899, 405636, 376964, 405639, 376967, 405640,
 405634, 405635, 376962, 405638, 394884, 405637, 362628, 280199, 394883, 362627, 280196, 276612, 280194, 1093792,
 1093793, 1093795, 405664, 1093794, 1093770, 1093772, 1093773, 1093775, 1093776, 1093771, 405644, 405647, 405642,
 1083020, 1093774, 1083024, 394892, 1083021, 405641, 1094695, 406565, 406566, 329957, 406564, 329958, 1152039, 835745,
 835744, 835747, 376992, 835746, 922661, 922660, 854117, 922662, 854118], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem name3_17 : ∃ cs, verifyNames 28 (((quadLayout 3).drop 272).take 16) cs = true :=
  ⟨[836627, 836631, 836629, 836632, 829463, 829459, 836628, 836626, 377879, 836630, 829458, 370711, 829460, 377875, 377874,
 836625, 377877, 370706, 370707, 836636, 836635, 836633, 836637, 829467, 829468, 377883, 836634, 370715, 377881, 836639,
 836638, 829471, 377886, 1093796, 1093798, 1057510, 1093797, 1057509, 1094692, 1094694, 1114853, 1094693, 1114854,
 541389, 541392, 541388, 541391, 541386, 541390, 530640, 530636, 530637, 82636, 82639, 541387, 71884, 82634, 1151140,
 1151141, 1058406, 1151142, 1058405, 835725, 835724, 835722, 835728, 835727, 376972, 835723, 376975, 376970, 835726,
 821388, 821392, 362636, 821389, 1152036, 1152037, 1115749, 1152038, 1115750, 542285, 542286, 538701, 542284, 538700,
 542282, 542288, 538704, 542287, 83532, 79948, 542283, 83535, 83530, 836621, 836620, 836618, 836622, 829452, 829453,
 377868, 836619, 370700, 377866, 836624, 836623, 829456, 377871, 1083017, 1091104, 1091106, 1091105, 402976, 1091107,
 402953, 1094688, 1094689, 1094690, 406560, 1094691, 406537], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem name3_18 : ∃ cs, verifyNames 28 (((quadLayout 3).drop 288).take 16) cs = true :=
  ⟨[1094675, 1094677, 1094679, 1091091, 1091095, 1094680, 1094674, 1094676, 1091090, 1094678, 406551, 1091092, 402967,
 1094673, 406546, 406547, 402962, 406549, 402963, 1094681, 1094683, 1094684, 1091099, 1094685, 1091100, 1094682, 406555,
 402971, 406553, 1094686, 1094687, 1091103, 406558, 1094666, 1094668, 1094669, 1091084, 1094670, 1091085, 1094667,
 406540, 402956, 406538, 1094671, 1094672, 1091088, 406543, 406532, 377860, 402948, 406533, 370692, 345604, 342020,
 406530, 406531, 377858, 402947, 370691, 345602, 406535, 377863, 345607, 406534, 406536, 1118409, 1151121, 1151129,
 1151130, 921753, 1151134, 921758, 1151122, 921746, 1151131, 921755, 1151135, 1151123, 1151124, 921747, 1151132,
 1147538, 918162, 1147547, 918171, 1147551, 1151125, 1151126, 921749, 1151133, 1151127, 921751, 1147539, 1147540,
 918163, 1147548, 1147543, 918167, 1151128, 1147552, 918176, 1147555, 1147554, 1147553, 1151136, 921760, 1151139,
 1151137, 1151138, 1151114, 1151115, 921738, 1151119, 921743, 1151116, 921740, 1151120, 1151117, 1147532, 918156,
 1147536, 1151118, 1147533, 921730, 921735, 921734, 921736, 921732, 921731, 835719, 835716, 835714, 918148, 918147,
 803463, 921733, 821379, 821380, 803460, 803458, 792708, 803913, 921737, 1151106, 1151110, 1151111, 1151112, 1151107,
 1151108, 1093767, 1093762, 1093764, 1147523, 1147524, 1061511, 1083011, 1151109, 1083012, 1061506, 1061508, 1054340], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem name3_19 : ∃ cs, verifyNames 28 (((quadLayout 3).drop 304).take 16) cs = true :=
  ⟨[1061961, 1151113, 868455, 639078, 639077, 639076, 530214, 530213, 868903, 639526, 639525, 639524, 558885, 558886,
 868454, 868452, 868453, 791846, 791845, 868902, 868900, 868901, 820517, 820518, 275728, 275725, 272144, 275726, 272141,
 275727, 275724, 272140, 275722, 46351, 46348, 42764, 275723, 46346, 854114, 854112, 624736, 854115, 854113, 624713,
 854089, 858146, 858144, 628768, 858145, 858147], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem name3_20 : ∃ cs, verifyNames 28 (((quadLayout 3).drop 320).take 16) cs = true :=
  ⟨[628745, 858121, 1126503, 667749, 667750, 667748, 530662, 530661, 1155175, 925797, 925796, 925798, 792742, 792741,
 868435, 868436, 868434, 639059, 639058, 868433, 868444, 868443, 868441, 639067, 868442, 639065, 868447, 868446, 639070,
 868439, 868437, 639063, 868438, 854098, 639061, 624722, 868445, 854107, 624731, 854111, 868440, 854103, 854099, 624727,
 854100, 624723, 854108, 868897, 868896, 639520, 868898, 868899, 1126951, 668197, 668198, 668196, 559333, 559334,
 1155623, 926245, 926244, 926246, 821413, 821414, 868449, 868448, 639072, 868451, 868450, 868883, 868884, 868882,
 639507, 639506, 868881, 868887, 868885, 639511, 868886, 858130, 639509, 628754, 868888, 858135, 858131, 628759, 858132,
 628755, 868892, 868891, 868889, 639515, 868890, 639513, 868893, 858139, 628763, 858140, 868895, 868894, 639518, 858143], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem name3_21 : ∃ cs, verifyNames 28 (((quadLayout 3).drop 336).take 16) cs = true :=
  ⟨[1126500, 1126502, 1126501, 1053926, 1053925, 1126948, 1126950, 1126949, 1082597, 1082598, 279757, 279760, 279758,
 272592, 272589, 279756, 279759, 272588, 279754, 50380, 50383, 43212, 279755, 50378, 1155172, 1155173, 1155174, 1054374,
 1054373, 1155620, 1155621, 1155622, 1083045, 1083046, 280205, 280206, 276621, 280208, 276624, 280204, 276620, 280207,
 280202, 50828, 47244, 50831, 280203, 50826, 868429, 868428, 868426, 639052, 868427, 639050, 868432, 868431, 639055,
 868430, 854092, 624716, 854096, 854093, 868877, 868876, 868874, 639500, 868875, 639498, 868878, 858124, 628748, 858125,
 868880, 868879, 639503, 858128, 1115744, 1115746, 656992, 1115747, 1115745, 656969, 1126483, 1126482, 1126484, 1126481,
 667730, 667731, 1126489, 1126491, 1126492, 1126490, 667739, 667737, 1126494, 1126495, 667742, 1126485, 1126487,
 1115730, 1126486, 667735, 656978, 667733, 1115739, 1126493, 656987, 1115743, 1115731, 1115735, 1126488, 1115732,
 656983, 656979, 1115740, 1126496, 1126497, 667744, 1126499, 1126498, 1126474, 1126476, 1126477, 1126475, 667724,
 667722, 1126479, 1126480, 667727, 1115724, 1126478, 656972, 1115728, 1115725, 667716, 639044, 667714, 667715, 639042,
 667719, 639047, 667718, 667720, 656964, 667717, 624708, 656963, 624707, 542279, 542276, 538692, 542274, 667721], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem name3_22 : ∃ cs, verifyNames 28 (((quadLayout 3).drop 352).take 16) cs = true :=
  ⟨[1115721, 1119776, 1119778, 661024, 1119777, 1119779, 661001, 1126944, 1126945, 668192, 1126946, 1126947, 1126931,
 1126930, 1126932, 1126929, 668178, 668179, 1126933, 1126935, 1119762, 1126934, 668183, 661010, 668181, 1119763,
 1119767, 1126936, 1119764, 661015, 661011, 1126937, 1126939, 1126940, 1126938, 668187, 668185, 1119771, 1126941,
 661019, 1119772, 1126942, 1126943, 668190, 1119775, 1126922, 1126924, 1126925, 1126923, 668172, 668170, 1119756,
 1126926, 661004, 1119757, 1126927, 1126928, 668175, 1119760, 668169, 668164, 639492, 668162, 668163, 639490, 660996,
 668165, 628740, 660995, 628739, 574980, 571396, 574978, 668167, 639495, 668166, 574983, 668168, 1119753, 1148000,
 918624, 1148002, 1148003, 1148001, 1155153, 1155154, 925778, 1155155, 1155156, 925779, 1155161, 1155162, 925785,
 1155163, 925787, 1155164, 1155166, 925790, 1155167, 1147986, 918610, 1155157, 1155158, 925781, 1155159, 925783,
 1147995, 918619, 1155165, 1147999, 1147987, 1147988, 918611, 1147991, 918615, 1155160, 1147996, 1155168, 925792,
 1155169, 1155171, 1155170], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem name3_23 : ∃ cs, verifyNames 28 (((quadLayout 3).drop 368).take 16) cs = true :=
  ⟨[1155146, 1155147, 925770, 1155148, 925772, 1155149, 1155151, 925775, 1155152, 1147980, 918604, 1155150, 1147984,
 1147981, 918601, 925762, 925764, 925763, 868420, 868418, 925767, 925766, 868423, 925768, 918596, 918595, 925765,
 854083, 854084, 803911, 803908, 803906, 796740, 925769, 1147977, 1155138, 1155139, 1155140, 1126466, 1126468, 1155142,
 1155143, 1126471, 1155144, 1147971, 1147972, 1115715, 1155141, 1115716, 1061959, 1061954, 1061956, 1058372, 1155145,
 1152032, 922656, 1152034, 1152033, 1152035, 1155616, 926240, 1155617, 1155618, 1155619, 1155601, 1155602, 926226,
 1155603, 1155604, 926227, 1152018, 922642, 1155605, 1155606, 926229, 1155607, 926231, 1152019, 1152020, 922643,
 1152023, 922647, 1155608, 1155609, 1155610, 926233, 1155611, 926235, 1155612, 1152027, 922651, 1155613, 1152028,
 1155614, 926238, 1155615, 1152031, 1155594, 1155595, 926218, 1155596, 926220, 1155597, 1152012, 922636, 1155598,
 1152013, 1155599, 926223, 1155600, 1152016, 922633, 926217], by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem name3_24 : ∃ cs, verifyNames 28 (((quadLayout 3).drop 384).take 16) cs = true :=
  ⟨[926210, 926212, 926211, 868868, 868866, 922628, 922627, 926213, 858115, 858116, 836612, 836610, 829444, 926215, 926214,
 868871, 836615, 926216, 1152009, 1155593, 1155586, 1155587, 1155588, 1126914, 1126916, 1152003, 1152004, 1119747,
 1155589, 1119748, 1094658, 1094660, 1091076, 1155590, 1155591, 1126919, 1094663, 1155592], by decide +kernel⟩

private theorem name3_all (k : Nat) (hk : k < 25) :
    ∃ cs, verifyNames 28 (((quadLayout 3).drop (16*k)).take 16) cs = true := by
  interval_cases k
  · exact name3_0
  · exact name3_1
  · exact name3_2
  · exact name3_3
  · exact name3_4
  · exact name3_5
  · exact name3_6
  · exact name3_7
  · exact name3_8
  · exact name3_9
  · exact name3_10
  · exact name3_11
  · exact name3_12
  · exact name3_13
  · exact name3_14
  · exact name3_15
  · exact name3_16
  · exact name3_17
  · exact name3_18
  · exact name3_19
  · exact name3_20
  · exact name3_21
  · exact name3_22
  · exact name3_23
  · exact name3_24

private lemma nameSlice {q : Nat} {qs : List Nat} (hq : qs ∈ quadLayout q) :
    ∃ k, k < ((quadLayout q).length + 15) / 16 ∧ qs ∈ (((quadLayout q).drop (16*k)).take 16) := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hq
  let k := i / 16
  let j := i % 16
  have hEq : 16*k + j = i := by dsimp [k,j]; omega
  refine ⟨k,by dsimp [k]; omega,?_⟩
  refine List.mem_iff_getElem.mpr ⟨j,?_ ,?_⟩
  · rw [List.length_take,List.length_drop]
    dsimp [j,k] at *
    omega
  · rw [List.getElem_take,List.getElem_drop]
    congr 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedNames :
    ∀ q t qs ds, (q = 1 ∧ t = 29 ∨ q = 3 ∧ t = 28) →
      qs ∈ quadLayout q → ds ∈ rawDegrees t → admissible qs ds = true →
      ∃ p, p.Perm lowIndices ∧ promote p qs ds ∈ profiles := by
  intro q t qs ds hCase hq hd ha
  obtain ⟨k,hk,hmem⟩ := nameSlice hq
  rcases hCase with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hLen : (quadLayout 1).length = 20 := by decide +kernel
    rw [hLen] at hk
    obtain ⟨cs,hcs⟩ := name1_all k (by omega)
    exact verifyNames_sound hcs hmem hd ha
  · have hLen : (quadLayout 3).length = 390 := by decide +kernel
    rw [hLen] at hk
    obtain ⟨cs,hcs⟩ := name3_all k (by omega)
    exact verifyNames_sound hcs hmem hd ha

end E19Compute

namespace E19Compute

private def certForall {α : Type} (p : α → Prop) : List α → Prop
  | [] => True
  | x::xs => p x ∧ certForall p xs

private lemma readForall {α : Type} {p : α → Prop} {xs : List α}
    (h : certForall p xs) : ∀ x ∈ xs, p x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h.1
    · exact ih h.2 y hy


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem profile0 : ∀ b ∈ branches [3] [5, 5, 6, 6, 7], ∃ cs, verifyChunk [3] b cs = true := by
  have hc : certForall (fun b => ∃ cs, verifyChunk [3] b cs = true) (branches [3] [5, 5, 6, 6, 7]) := by
    change certForall _ [((4, 8), (5, 10), [6, 9, 12, 16, 16, 16, 17, 18, 20, 24]),
      ((4, 8), (5, 16), [6, 9, 10, 12, 16, 16, 17, 18, 20, 24]),
      ((4, 8), (5, 18), [6, 9, 10, 12, 16, 16, 16, 17, 20, 24]),
      ((4, 8), (5, 24), [6, 9, 10, 12, 16, 16, 16, 17, 18, 20]),
      ((4, 9), (5, 8), [6, 10, 12, 16, 16, 16, 17, 18, 20, 24]),
      ((4, 9), (5, 10), [6, 8, 12, 16, 16, 16, 17, 18, 20, 24]),
      ((4, 9), (5, 16), [6, 8, 10, 12, 16, 16, 17, 18, 20, 24]),
      ((4, 9), (5, 18), [6, 8, 10, 12, 16, 16, 16, 17, 20, 24]),
      ((4, 9), (5, 24), [6, 8, 10, 12, 16, 16, 16, 17, 18, 20]),
      ((4, 10), (5, 8), [6, 9, 12, 16, 16, 16, 17, 18, 20, 24]),
      ((4, 10), (5, 16), [6, 8, 9, 12, 16, 16, 17, 18, 20, 24]),
      ((4, 10), (5, 18), [6, 8, 9, 12, 16, 16, 16, 17, 20, 24]),
      ((4, 10), (5, 24), [6, 8, 9, 12, 16, 16, 16, 17, 18, 20]),
      ((4, 16), (5, 8), [6, 9, 10, 12, 16, 16, 17, 18, 20, 24]),
      ((4, 16), (5, 10), [6, 8, 9, 12, 16, 16, 17, 18, 20, 24]),
      ((4, 16), (5, 16), [6, 8, 9, 10, 12, 16, 17, 18, 20, 24]),
      ((4, 16), (5, 18), [6, 8, 9, 10, 12, 16, 16, 17, 20, 24]),
      ((4, 16), (5, 24), [6, 8, 9, 10, 12, 16, 16, 17, 18, 20]),
      ((4, 17), (5, 8), [6, 9, 10, 12, 16, 16, 16, 18, 20, 24]),
      ((4, 17), (5, 10), [6, 8, 9, 12, 16, 16, 16, 18, 20, 24]),
      ((4, 17), (5, 16), [6, 8, 9, 10, 12, 16, 16, 18, 20, 24]),
      ((4, 17), (5, 18), [6, 8, 9, 10, 12, 16, 16, 16, 20, 24]),
      ((4, 17), (5, 24), [6, 8, 9, 10, 12, 16, 16, 16, 18, 20]),
      ((4, 18), (5, 8), [6, 9, 10, 12, 16, 16, 16, 17, 20, 24]),
      ((4, 18), (5, 10), [6, 8, 9, 12, 16, 16, 16, 17, 20, 24]),
      ((4, 18), (5, 16), [6, 8, 9, 10, 12, 16, 16, 17, 20, 24]),
      ((4, 18), (5, 24), [6, 8, 9, 10, 12, 16, 16, 16, 17, 20]),
      ((4, 24), (5, 8), [6, 9, 10, 12, 16, 16, 16, 17, 18, 20]),
      ((4, 24), (5, 10), [6, 8, 9, 12, 16, 16, 16, 17, 18, 20]),
      ((4, 24), (5, 16), [6, 8, 9, 10, 12, 16, 16, 17, 18, 20]),
      ((4, 24), (5, 18), [6, 8, 9, 10, 12, 16, 16, 16, 17, 20])]
    refine And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[412503346413996148, 627595239608121728, 412696916024596852, 484300424378677888, 699653860157917072, 410807817913137044, 412496658929579924, 699062528777091220], by decide +kernel⟩
      (And.intro ⟨[484863228838115473, 474438901099497585, 699634931953531024, 483480051532724608, 484317947843148432, 483462451024328848, 478959882473224065, 699628777265395856, 483481077793921136, 479515418239342976], by decide +kernel⟩
      (And.intro ⟨[406339411513940084, 557226529169897856, 700927292125715316, 475547208734242720, 678553192538545056, 838648756198471604, 408274616319506356, 699080052042135444, 699646236625967216, 406339411513948276, 408482410428598644, 412705566155577460, 551052771514153344, 678817144721866864, 699646223740017568, 401800764953491380, 401849211113995140, 554912083901709220], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[484863365740206192, 483480038646840208, 483481214946740112], by decide +kernel⟩
      (And.intro ⟨[410823361141643380, 392843111670843316], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[483462451024133008, 483461492709555088], by decide +kernel⟩
      (And.intro ⟨[478924839819196784, 474491676615276448, 474438901113010560], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[412778271296030836, 627595205316016000, 412767280507361396, 484564303208806272, 627588638275508096, 410825555841742724, 412703448084744309, 412496658880297604, 410843147775014804, 534690802331388016, 406304295828949108, 556890160518367604, 412778134124403060, 605059615230228352, 480605993099167856, 627577613366032256, 410825555841742724, 410857372741367684, 410843147775014804], by decide +kernel⟩
      (And.intro ⟨[484863224576702353, 485151206428612721, 483480111460939648, 469970412878985120, 484564307453572992, 484306850218211216, 771686225843820449, 483478947793237888, 485162300059719552, 475557106586126240, 483481078062360688, 480641309540522096, 478995133452810112, 478942427728213888, 478992944628012928, 469969458823800720, 474435675357808544], by decide +kernel⟩
      True.intro))))))))))))))))))))))))))))))
  exact fun b hb => readForall hc b hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem profile1 : ∀ b ∈ branches [3] [5, 6, 6, 6, 6], ∃ cs, verifyChunk [3] b cs = true := by
  have hc : certForall (fun b => ∃ cs, verifyChunk [3] b cs = true) (branches [3] [5, 6, 6, 6, 6]) := by
    change certForall _ [((2, 4), (2, 5), [6, 8, 9, 10, 12, 16, 17, 18, 20, 24]),
      ((2, 4), (2, 8), [5, 6, 9, 10, 12, 16, 17, 18, 20, 24]),
      ((2, 4), (2, 9), [5, 6, 8, 10, 12, 16, 17, 18, 20, 24]),
      ((2, 4), (2, 12), [5, 6, 8, 9, 10, 16, 17, 18, 20, 24]),
      ((2, 4), (2, 16), [5, 6, 8, 9, 10, 12, 17, 18, 20, 24]),
      ((2, 4), (2, 17), [5, 6, 8, 9, 10, 12, 16, 18, 20, 24]),
      ((2, 4), (2, 20), [5, 6, 8, 9, 10, 12, 16, 17, 18, 24]),
      ((2, 4), (2, 24), [5, 6, 8, 9, 10, 12, 16, 17, 18, 20]),
      ((2, 5), (2, 4), [6, 8, 9, 10, 12, 16, 17, 18, 20, 24]),
      ((2, 5), (2, 8), [4, 6, 9, 10, 12, 16, 17, 18, 20, 24]),
      ((2, 5), (2, 9), [4, 6, 8, 10, 12, 16, 17, 18, 20, 24]),
      ((2, 5), (2, 12), [4, 6, 8, 9, 10, 16, 17, 18, 20, 24]),
      ((2, 5), (2, 16), [4, 6, 8, 9, 10, 12, 17, 18, 20, 24]),
      ((2, 5), (2, 17), [4, 6, 8, 9, 10, 12, 16, 18, 20, 24]),
      ((2, 5), (2, 20), [4, 6, 8, 9, 10, 12, 16, 17, 18, 24]),
      ((2, 5), (2, 24), [4, 6, 8, 9, 10, 12, 16, 17, 18, 20]),
      ((2, 8), (2, 4), [5, 6, 9, 10, 12, 16, 17, 18, 20, 24]),
      ((2, 8), (2, 5), [4, 6, 9, 10, 12, 16, 17, 18, 20, 24]),
      ((2, 8), (2, 9), [4, 5, 6, 10, 12, 16, 17, 18, 20, 24]),
      ((2, 8), (2, 12), [4, 5, 6, 9, 10, 16, 17, 18, 20, 24]),
      ((2, 8), (2, 16), [4, 5, 6, 9, 10, 12, 17, 18, 20, 24]),
      ((2, 8), (2, 17), [4, 5, 6, 9, 10, 12, 16, 18, 20, 24]),
      ((2, 8), (2, 20), [4, 5, 6, 9, 10, 12, 16, 17, 18, 24]),
      ((2, 8), (2, 24), [4, 5, 6, 9, 10, 12, 16, 17, 18, 20]),
      ((2, 9), (2, 4), [5, 6, 8, 10, 12, 16, 17, 18, 20, 24]),
      ((2, 9), (2, 5), [4, 6, 8, 10, 12, 16, 17, 18, 20, 24]),
      ((2, 9), (2, 8), [4, 5, 6, 10, 12, 16, 17, 18, 20, 24]),
      ((2, 9), (2, 12), [4, 5, 6, 8, 10, 16, 17, 18, 20, 24]),
      ((2, 9), (2, 16), [4, 5, 6, 8, 10, 12, 17, 18, 20, 24]),
      ((2, 9), (2, 17), [4, 5, 6, 8, 10, 12, 16, 18, 20, 24]),
      ((2, 9), (2, 20), [4, 5, 6, 8, 10, 12, 16, 17, 18, 24]),
      ((2, 9), (2, 24), [4, 5, 6, 8, 10, 12, 16, 17, 18, 20]),
      ((2, 12), (2, 4), [5, 6, 8, 9, 10, 16, 17, 18, 20, 24]),
      ((2, 12), (2, 5), [4, 6, 8, 9, 10, 16, 17, 18, 20, 24]),
      ((2, 12), (2, 8), [4, 5, 6, 9, 10, 16, 17, 18, 20, 24]),
      ((2, 12), (2, 9), [4, 5, 6, 8, 10, 16, 17, 18, 20, 24]),
      ((2, 12), (2, 16), [4, 5, 6, 8, 9, 10, 17, 18, 20, 24]),
      ((2, 12), (2, 17), [4, 5, 6, 8, 9, 10, 16, 18, 20, 24]),
      ((2, 12), (2, 20), [4, 5, 6, 8, 9, 10, 16, 17, 18, 24]),
      ((2, 12), (2, 24), [4, 5, 6, 8, 9, 10, 16, 17, 18, 20]),
      ((2, 16), (2, 4), [5, 6, 8, 9, 10, 12, 17, 18, 20, 24]),
      ((2, 16), (2, 5), [4, 6, 8, 9, 10, 12, 17, 18, 20, 24]),
      ((2, 16), (2, 8), [4, 5, 6, 9, 10, 12, 17, 18, 20, 24]),
      ((2, 16), (2, 9), [4, 5, 6, 8, 10, 12, 17, 18, 20, 24]),
      ((2, 16), (2, 12), [4, 5, 6, 8, 9, 10, 17, 18, 20, 24]),
      ((2, 16), (2, 17), [4, 5, 6, 8, 9, 10, 12, 18, 20, 24]),
      ((2, 16), (2, 20), [4, 5, 6, 8, 9, 10, 12, 17, 18, 24]),
      ((2, 16), (2, 24), [4, 5, 6, 8, 9, 10, 12, 17, 18, 20]),
      ((2, 17), (2, 4), [5, 6, 8, 9, 10, 12, 16, 18, 20, 24]),
      ((2, 17), (2, 5), [4, 6, 8, 9, 10, 12, 16, 18, 20, 24]),
      ((2, 17), (2, 8), [4, 5, 6, 9, 10, 12, 16, 18, 20, 24]),
      ((2, 17), (2, 9), [4, 5, 6, 8, 10, 12, 16, 18, 20, 24]),
      ((2, 17), (2, 12), [4, 5, 6, 8, 9, 10, 16, 18, 20, 24]),
      ((2, 17), (2, 16), [4, 5, 6, 8, 9, 10, 12, 18, 20, 24]),
      ((2, 17), (2, 20), [4, 5, 6, 8, 9, 10, 12, 16, 18, 24]),
      ((2, 17), (2, 24), [4, 5, 6, 8, 9, 10, 12, 16, 18, 20]),
      ((2, 20), (2, 4), [5, 6, 8, 9, 10, 12, 16, 17, 18, 24]),
      ((2, 20), (2, 5), [4, 6, 8, 9, 10, 12, 16, 17, 18, 24]),
      ((2, 20), (2, 8), [4, 5, 6, 9, 10, 12, 16, 17, 18, 24]),
      ((2, 20), (2, 9), [4, 5, 6, 8, 10, 12, 16, 17, 18, 24]),
      ((2, 20), (2, 12), [4, 5, 6, 8, 9, 10, 16, 17, 18, 24]),
      ((2, 20), (2, 16), [4, 5, 6, 8, 9, 10, 12, 17, 18, 24]),
      ((2, 20), (2, 17), [4, 5, 6, 8, 9, 10, 12, 16, 18, 24]),
      ((2, 20), (2, 24), [4, 5, 6, 8, 9, 10, 12, 16, 17, 18]),
      ((2, 24), (2, 4), [5, 6, 8, 9, 10, 12, 16, 17, 18, 20]),
      ((2, 24), (2, 5), [4, 6, 8, 9, 10, 12, 16, 17, 18, 20]),
      ((2, 24), (2, 8), [4, 5, 6, 9, 10, 12, 16, 17, 18, 20]),
      ((2, 24), (2, 9), [4, 5, 6, 8, 10, 12, 16, 17, 18, 20]),
      ((2, 24), (2, 12), [4, 5, 6, 8, 9, 10, 16, 17, 18, 20]),
      ((2, 24), (2, 16), [4, 5, 6, 8, 9, 10, 12, 17, 18, 20]),
      ((2, 24), (2, 17), [4, 5, 6, 8, 9, 10, 12, 16, 18, 20]),
      ((2, 24), (2, 20), [4, 5, 6, 8, 9, 10, 12, 16, 17, 18])]
    refine And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[696575352154650784], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[701341735061059744], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[557226417884527008, 546547965250534304], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[835551354733439620], by decide +kernel⟩
      (And.intro ⟨[835849540307757712, 840401368676595616, 772530654231050624, 471393244764796800, 840407900765129616, 821196280409204624], by decide +kernel⟩
      (And.intro ⟨[700215839500512132, 836114441286941364, 772274399586397072, 772799081905485696], by decide +kernel⟩
      (And.intro ⟨[840353007328196512], by decide +kernel⟩
      (And.intro ⟨[764391171515975856, 678823736928401312, 836114458466565024, 471638449009031040, 764390072002394768, 773380581284673456], by decide +kernel⟩
      (And.intro ⟨[701253778410015344, 483955091841841808, 840615919200349072, 773396030295751312], by decide +kernel⟩
      (And.intro ⟨[840355192725026708, 534689732365940624, 822338604034923424, 772465783382448032], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[822636696473021056], by decide +kernel⟩
      (And.intro ⟨[764391102797618032, 831648229068733104], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[686987486729713552, 700216879371351952, 822372689131309425, 773395970705041777], by decide +kernel⟩
      (And.intro ⟨[772833012159846833], by decide +kernel⟩
      (And.intro ⟨[836113419134806656, 628668363257129072, 831681017920657280, 628717969358882928, 831609549163568000, 822636696473021056], by decide +kernel⟩
      (And.intro ⟨[618536491906730672, 556608625109023137, 835199527089220244, 759872110007515824], by decide +kernel⟩
      (And.intro ⟨[552704130890119044, 556663476524197764, 772833012209981873, 745534410467162020], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[696536748976212128, 629247788724103056], by decide +kernel⟩
      (And.intro ⟨[750861556650702720, 773362958765431152, 826296837169851056, 701305382761965456], by decide +kernel⟩
      (And.intro ⟨[831115937162360720, 629247788726200208], by decide +kernel⟩
      (And.intro ⟨[822602349875398800, 836185772393019296], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[763267401914030512, 827178787600430976, 484866599869188465, 840617851939817364], by decide +kernel⟩
      (And.intro ⟨[530149977415661988, 746343651022059428, 822637534798911873, 836115351840794500], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[839845019534342304, 831400770266442352], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      True.intro)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  exact fun b hb => readForall hc b hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem profile2 : ∀ b ∈ branches [3, 5, 9] [4, 5, 5, 7, 7], ∃ cs, verifyChunk [3, 5, 9] b cs = true := by
  have hc : certForall (fun b => ∃ cs, verifyChunk [3, 5, 9] b cs = true) (branches [3, 5, 9] [4, 5, 5, 7, 7]) := by
    change certForall _ [((6, 8), (8, 16), [8, 8, 10, 12, 16, 16, 17, 18, 20, 24]),
      ((6, 8), (8, 17), [8, 8, 10, 12, 16, 16, 16, 18, 20, 24]),
      ((6, 8), (8, 18), [8, 8, 10, 12, 16, 16, 16, 17, 20, 24]),
      ((6, 8), (8, 20), [8, 8, 10, 12, 16, 16, 16, 17, 18, 24]),
      ((6, 16), (8, 16), [8, 8, 8, 10, 12, 16, 17, 18, 20, 24]),
      ((6, 16), (8, 17), [8, 8, 8, 10, 12, 16, 16, 18, 20, 24]),
      ((6, 16), (8, 18), [8, 8, 8, 10, 12, 16, 16, 17, 20, 24]),
      ((6, 16), (8, 20), [8, 8, 8, 10, 12, 16, 16, 17, 18, 24]),
      ((6, 17), (8, 16), [8, 8, 8, 10, 12, 16, 16, 18, 20, 24]),
      ((6, 17), (8, 18), [8, 8, 8, 10, 12, 16, 16, 16, 20, 24]),
      ((6, 17), (8, 20), [8, 8, 8, 10, 12, 16, 16, 16, 18, 24]),
      ((6, 24), (8, 16), [8, 8, 8, 10, 12, 16, 16, 17, 18, 20]),
      ((6, 24), (8, 17), [8, 8, 8, 10, 12, 16, 16, 16, 18, 20]),
      ((6, 24), (8, 18), [8, 8, 8, 10, 12, 16, 16, 16, 17, 20]),
      ((6, 24), (8, 20), [8, 8, 8, 10, 12, 16, 16, 16, 17, 18])]
    refine And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      True.intro))))))))))))))
  exact fun b hb => readForall hc b hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem profile3 : ∀ b ∈ branches [3, 5, 9] [4, 5, 6, 6, 7], ∃ cs, verifyChunk [3, 5, 9] b cs = true := by
  have hc : certForall (fun b => ∃ cs, verifyChunk [3, 5, 9] b cs = true) (branches [3, 5, 9] [4, 5, 6, 6, 7]) := by
    change certForall _ [((4, 8), (4, 8), [6, 10, 12, 16, 16, 16, 17, 18, 20, 24]),
      ((4, 8), (4, 10), [6, 8, 12, 16, 16, 16, 17, 18, 20, 24]),
      ((4, 8), (4, 16), [6, 8, 10, 12, 16, 16, 17, 18, 20, 24]),
      ((4, 8), (4, 17), [6, 8, 10, 12, 16, 16, 16, 18, 20, 24]),
      ((4, 8), (4, 18), [6, 8, 10, 12, 16, 16, 16, 17, 20, 24]),
      ((4, 8), (4, 24), [6, 8, 10, 12, 16, 16, 16, 17, 18, 20]),
      ((4, 10), (4, 8), [6, 8, 12, 16, 16, 16, 17, 18, 20, 24]),
      ((4, 10), (4, 16), [6, 8, 8, 12, 16, 16, 17, 18, 20, 24]),
      ((4, 10), (4, 17), [6, 8, 8, 12, 16, 16, 16, 18, 20, 24]),
      ((4, 10), (4, 18), [6, 8, 8, 12, 16, 16, 16, 17, 20, 24]),
      ((4, 10), (4, 24), [6, 8, 8, 12, 16, 16, 16, 17, 18, 20]),
      ((4, 16), (4, 8), [6, 8, 10, 12, 16, 16, 17, 18, 20, 24]),
      ((4, 16), (4, 10), [6, 8, 8, 12, 16, 16, 17, 18, 20, 24]),
      ((4, 16), (4, 16), [6, 8, 8, 10, 12, 16, 17, 18, 20, 24]),
      ((4, 16), (4, 17), [6, 8, 8, 10, 12, 16, 16, 18, 20, 24]),
      ((4, 16), (4, 18), [6, 8, 8, 10, 12, 16, 16, 17, 20, 24]),
      ((4, 16), (4, 24), [6, 8, 8, 10, 12, 16, 16, 17, 18, 20]),
      ((4, 17), (4, 8), [6, 8, 10, 12, 16, 16, 16, 18, 20, 24]),
      ((4, 17), (4, 10), [6, 8, 8, 12, 16, 16, 16, 18, 20, 24]),
      ((4, 17), (4, 16), [6, 8, 8, 10, 12, 16, 16, 18, 20, 24]),
      ((4, 17), (4, 18), [6, 8, 8, 10, 12, 16, 16, 16, 20, 24]),
      ((4, 17), (4, 24), [6, 8, 8, 10, 12, 16, 16, 16, 18, 20]),
      ((4, 18), (4, 8), [6, 8, 10, 12, 16, 16, 16, 17, 20, 24]),
      ((4, 18), (4, 10), [6, 8, 8, 12, 16, 16, 16, 17, 20, 24]),
      ((4, 18), (4, 16), [6, 8, 8, 10, 12, 16, 16, 17, 20, 24]),
      ((4, 18), (4, 17), [6, 8, 8, 10, 12, 16, 16, 16, 20, 24]),
      ((4, 18), (4, 24), [6, 8, 8, 10, 12, 16, 16, 16, 17, 20]),
      ((4, 24), (4, 8), [6, 8, 10, 12, 16, 16, 16, 17, 18, 20]),
      ((4, 24), (4, 10), [6, 8, 8, 12, 16, 16, 16, 17, 18, 20]),
      ((4, 24), (4, 16), [6, 8, 8, 10, 12, 16, 16, 17, 18, 20]),
      ((4, 24), (4, 17), [6, 8, 8, 10, 12, 16, 16, 16, 18, 20]),
      ((4, 24), (4, 18), [6, 8, 8, 10, 12, 16, 16, 16, 17, 20])]
    refine And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[771128773364394884], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[699052616326818452], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      True.intro)))))))))))))))))))))))))))))))
  exact fun b hb => readForall hc b hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem profile4 : ∀ b ∈ branches [3, 5, 9] [4, 5, 6, 7, 6], ∃ cs, verifyChunk [3, 5, 9] b cs = true := by
  have hc : certForall (fun b => ∃ cs, verifyChunk [3, 5, 9] b cs = true) (branches [3, 5, 9] [4, 5, 6, 7, 6]) := by
    change certForall _ [((4, 8), (4, 8), [6, 8, 8, 10, 12, 16, 17, 18, 20, 24]),
      ((4, 8), (4, 10), [6, 8, 8, 8, 12, 16, 17, 18, 20, 24]),
      ((4, 8), (4, 16), [6, 8, 8, 8, 10, 12, 17, 18, 20, 24]),
      ((4, 8), (4, 17), [6, 8, 8, 8, 10, 12, 16, 18, 20, 24]),
      ((4, 8), (4, 18), [6, 8, 8, 8, 10, 12, 16, 17, 20, 24]),
      ((4, 8), (4, 24), [6, 8, 8, 8, 10, 12, 16, 17, 18, 20]),
      ((4, 10), (4, 8), [6, 8, 8, 8, 12, 16, 17, 18, 20, 24]),
      ((4, 10), (4, 16), [6, 8, 8, 8, 8, 12, 17, 18, 20, 24]),
      ((4, 10), (4, 17), [6, 8, 8, 8, 8, 12, 16, 18, 20, 24]),
      ((4, 10), (4, 18), [6, 8, 8, 8, 8, 12, 16, 17, 20, 24]),
      ((4, 10), (4, 24), [6, 8, 8, 8, 8, 12, 16, 17, 18, 20]),
      ((4, 16), (4, 8), [6, 8, 8, 8, 10, 12, 17, 18, 20, 24]),
      ((4, 16), (4, 10), [6, 8, 8, 8, 8, 12, 17, 18, 20, 24]),
      ((4, 16), (4, 17), [6, 8, 8, 8, 8, 10, 12, 18, 20, 24]),
      ((4, 16), (4, 18), [6, 8, 8, 8, 8, 10, 12, 17, 20, 24]),
      ((4, 16), (4, 24), [6, 8, 8, 8, 8, 10, 12, 17, 18, 20]),
      ((4, 17), (4, 8), [6, 8, 8, 8, 10, 12, 16, 18, 20, 24]),
      ((4, 17), (4, 10), [6, 8, 8, 8, 8, 12, 16, 18, 20, 24]),
      ((4, 17), (4, 16), [6, 8, 8, 8, 8, 10, 12, 18, 20, 24]),
      ((4, 17), (4, 18), [6, 8, 8, 8, 8, 10, 12, 16, 20, 24]),
      ((4, 17), (4, 24), [6, 8, 8, 8, 8, 10, 12, 16, 18, 20]),
      ((4, 18), (4, 8), [6, 8, 8, 8, 10, 12, 16, 17, 20, 24]),
      ((4, 18), (4, 10), [6, 8, 8, 8, 8, 12, 16, 17, 20, 24]),
      ((4, 18), (4, 16), [6, 8, 8, 8, 8, 10, 12, 17, 20, 24]),
      ((4, 18), (4, 17), [6, 8, 8, 8, 8, 10, 12, 16, 20, 24]),
      ((4, 18), (4, 24), [6, 8, 8, 8, 8, 10, 12, 16, 17, 20]),
      ((4, 24), (4, 8), [6, 8, 8, 8, 10, 12, 16, 17, 18, 20]),
      ((4, 24), (4, 10), [6, 8, 8, 8, 8, 12, 16, 17, 18, 20]),
      ((4, 24), (4, 16), [6, 8, 8, 8, 8, 10, 12, 17, 18, 20]),
      ((4, 24), (4, 17), [6, 8, 8, 8, 8, 10, 12, 16, 18, 20]),
      ((4, 24), (4, 18), [6, 8, 8, 8, 8, 10, 12, 16, 17, 20])]
    refine And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      True.intro))))))))))))))))))))))))))))))
  exact fun b hb => readForall hc b hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem profile5 : ∀ b ∈ branches [3, 5, 9] [4, 6, 6, 6, 6], ∃ cs, verifyChunk [3, 5, 9] b cs = true := by
  have hc : certForall (fun b => ∃ cs, verifyChunk [3, 5, 9] b cs = true) (branches [3, 5, 9] [4, 6, 6, 6, 6]) := by
    change certForall _ [((2, 4), (2, 4), [6, 8, 8, 10, 12, 16, 17, 18, 20, 24]),
      ((2, 4), (2, 8), [4, 6, 8, 10, 12, 16, 17, 18, 20, 24]),
      ((2, 4), (2, 12), [4, 6, 8, 8, 10, 16, 17, 18, 20, 24]),
      ((2, 4), (2, 16), [4, 6, 8, 8, 10, 12, 17, 18, 20, 24]),
      ((2, 4), (2, 17), [4, 6, 8, 8, 10, 12, 16, 18, 20, 24]),
      ((2, 4), (2, 20), [4, 6, 8, 8, 10, 12, 16, 17, 18, 24]),
      ((2, 4), (2, 24), [4, 6, 8, 8, 10, 12, 16, 17, 18, 20]),
      ((2, 8), (2, 4), [4, 6, 8, 10, 12, 16, 17, 18, 20, 24]),
      ((2, 8), (2, 8), [4, 4, 6, 10, 12, 16, 17, 18, 20, 24]),
      ((2, 8), (2, 12), [4, 4, 6, 8, 10, 16, 17, 18, 20, 24]),
      ((2, 8), (2, 16), [4, 4, 6, 8, 10, 12, 17, 18, 20, 24]),
      ((2, 8), (2, 17), [4, 4, 6, 8, 10, 12, 16, 18, 20, 24]),
      ((2, 8), (2, 20), [4, 4, 6, 8, 10, 12, 16, 17, 18, 24]),
      ((2, 8), (2, 24), [4, 4, 6, 8, 10, 12, 16, 17, 18, 20]),
      ((2, 12), (2, 4), [4, 6, 8, 8, 10, 16, 17, 18, 20, 24]),
      ((2, 12), (2, 8), [4, 4, 6, 8, 10, 16, 17, 18, 20, 24]),
      ((2, 12), (2, 16), [4, 4, 6, 8, 8, 10, 17, 18, 20, 24]),
      ((2, 12), (2, 17), [4, 4, 6, 8, 8, 10, 16, 18, 20, 24]),
      ((2, 12), (2, 20), [4, 4, 6, 8, 8, 10, 16, 17, 18, 24]),
      ((2, 12), (2, 24), [4, 4, 6, 8, 8, 10, 16, 17, 18, 20]),
      ((2, 16), (2, 4), [4, 6, 8, 8, 10, 12, 17, 18, 20, 24]),
      ((2, 16), (2, 8), [4, 4, 6, 8, 10, 12, 17, 18, 20, 24]),
      ((2, 16), (2, 12), [4, 4, 6, 8, 8, 10, 17, 18, 20, 24]),
      ((2, 16), (2, 17), [4, 4, 6, 8, 8, 10, 12, 18, 20, 24]),
      ((2, 16), (2, 20), [4, 4, 6, 8, 8, 10, 12, 17, 18, 24]),
      ((2, 16), (2, 24), [4, 4, 6, 8, 8, 10, 12, 17, 18, 20]),
      ((2, 17), (2, 4), [4, 6, 8, 8, 10, 12, 16, 18, 20, 24]),
      ((2, 17), (2, 8), [4, 4, 6, 8, 10, 12, 16, 18, 20, 24]),
      ((2, 17), (2, 12), [4, 4, 6, 8, 8, 10, 16, 18, 20, 24]),
      ((2, 17), (2, 16), [4, 4, 6, 8, 8, 10, 12, 18, 20, 24]),
      ((2, 17), (2, 20), [4, 4, 6, 8, 8, 10, 12, 16, 18, 24]),
      ((2, 17), (2, 24), [4, 4, 6, 8, 8, 10, 12, 16, 18, 20]),
      ((2, 20), (2, 4), [4, 6, 8, 8, 10, 12, 16, 17, 18, 24]),
      ((2, 20), (2, 8), [4, 4, 6, 8, 10, 12, 16, 17, 18, 24]),
      ((2, 20), (2, 12), [4, 4, 6, 8, 8, 10, 16, 17, 18, 24]),
      ((2, 20), (2, 16), [4, 4, 6, 8, 8, 10, 12, 17, 18, 24]),
      ((2, 20), (2, 17), [4, 4, 6, 8, 8, 10, 12, 16, 18, 24]),
      ((2, 20), (2, 24), [4, 4, 6, 8, 8, 10, 12, 16, 17, 18]),
      ((2, 24), (2, 4), [4, 6, 8, 8, 10, 12, 16, 17, 18, 20]),
      ((2, 24), (2, 8), [4, 4, 6, 8, 10, 12, 16, 17, 18, 20]),
      ((2, 24), (2, 12), [4, 4, 6, 8, 8, 10, 16, 17, 18, 20]),
      ((2, 24), (2, 16), [4, 4, 6, 8, 8, 10, 12, 17, 18, 20]),
      ((2, 24), (2, 17), [4, 4, 6, 8, 8, 10, 12, 16, 18, 20]),
      ((2, 24), (2, 20), [4, 4, 6, 8, 8, 10, 12, 16, 17, 18])]
    refine And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      True.intro)))))))))))))))))))))))))))))))))))))))))))
  exact fun b hb => readForall hc b hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem profile6 : ∀ b ∈ branches [3, 5, 9] [6, 5, 5, 5, 7], ∃ cs, verifyChunk [3, 5, 9] b cs = true := by
  have hc : certForall (fun b => ∃ cs, verifyChunk [3, 5, 9] b cs = true) (branches [3, 5, 9] [6, 5, 5, 5, 7]) := by
    change certForall _ [((1, 6), (1, 10), [1, 1, 12, 16, 16, 16, 17, 18, 20, 24]),
      ((1, 6), (1, 12), [1, 1, 10, 16, 16, 16, 17, 18, 20, 24]),
      ((1, 6), (1, 16), [1, 1, 10, 12, 16, 16, 17, 18, 20, 24]),
      ((1, 6), (1, 18), [1, 1, 10, 12, 16, 16, 16, 17, 20, 24]),
      ((1, 6), (1, 20), [1, 1, 10, 12, 16, 16, 16, 17, 18, 24]),
      ((1, 6), (1, 24), [1, 1, 10, 12, 16, 16, 16, 17, 18, 20]),
      ((1, 10), (1, 6), [1, 1, 12, 16, 16, 16, 17, 18, 20, 24]),
      ((1, 10), (1, 12), [1, 1, 6, 16, 16, 16, 17, 18, 20, 24]),
      ((1, 10), (1, 16), [1, 1, 6, 12, 16, 16, 17, 18, 20, 24]),
      ((1, 10), (1, 18), [1, 1, 6, 12, 16, 16, 16, 17, 20, 24]),
      ((1, 10), (1, 20), [1, 1, 6, 12, 16, 16, 16, 17, 18, 24]),
      ((1, 10), (1, 24), [1, 1, 6, 12, 16, 16, 16, 17, 18, 20]),
      ((1, 12), (1, 6), [1, 1, 10, 16, 16, 16, 17, 18, 20, 24]),
      ((1, 12), (1, 10), [1, 1, 6, 16, 16, 16, 17, 18, 20, 24]),
      ((1, 12), (1, 16), [1, 1, 6, 10, 16, 16, 17, 18, 20, 24]),
      ((1, 12), (1, 18), [1, 1, 6, 10, 16, 16, 16, 17, 20, 24]),
      ((1, 12), (1, 20), [1, 1, 6, 10, 16, 16, 16, 17, 18, 24]),
      ((1, 12), (1, 24), [1, 1, 6, 10, 16, 16, 16, 17, 18, 20]),
      ((1, 16), (1, 6), [1, 1, 10, 12, 16, 16, 17, 18, 20, 24]),
      ((1, 16), (1, 10), [1, 1, 6, 12, 16, 16, 17, 18, 20, 24]),
      ((1, 16), (1, 12), [1, 1, 6, 10, 16, 16, 17, 18, 20, 24]),
      ((1, 16), (1, 16), [1, 1, 6, 10, 12, 16, 17, 18, 20, 24]),
      ((1, 16), (1, 18), [1, 1, 6, 10, 12, 16, 16, 17, 20, 24]),
      ((1, 16), (1, 20), [1, 1, 6, 10, 12, 16, 16, 17, 18, 24]),
      ((1, 16), (1, 24), [1, 1, 6, 10, 12, 16, 16, 17, 18, 20]),
      ((1, 18), (1, 6), [1, 1, 10, 12, 16, 16, 16, 17, 20, 24]),
      ((1, 18), (1, 10), [1, 1, 6, 12, 16, 16, 16, 17, 20, 24]),
      ((1, 18), (1, 12), [1, 1, 6, 10, 16, 16, 16, 17, 20, 24]),
      ((1, 18), (1, 16), [1, 1, 6, 10, 12, 16, 16, 17, 20, 24]),
      ((1, 18), (1, 20), [1, 1, 6, 10, 12, 16, 16, 16, 17, 24]),
      ((1, 18), (1, 24), [1, 1, 6, 10, 12, 16, 16, 16, 17, 20]),
      ((1, 20), (1, 6), [1, 1, 10, 12, 16, 16, 16, 17, 18, 24]),
      ((1, 20), (1, 10), [1, 1, 6, 12, 16, 16, 16, 17, 18, 24]),
      ((1, 20), (1, 12), [1, 1, 6, 10, 16, 16, 16, 17, 18, 24]),
      ((1, 20), (1, 16), [1, 1, 6, 10, 12, 16, 16, 17, 18, 24]),
      ((1, 20), (1, 18), [1, 1, 6, 10, 12, 16, 16, 16, 17, 24]),
      ((1, 20), (1, 24), [1, 1, 6, 10, 12, 16, 16, 16, 17, 18]),
      ((1, 24), (1, 6), [1, 1, 10, 12, 16, 16, 16, 17, 18, 20]),
      ((1, 24), (1, 10), [1, 1, 6, 12, 16, 16, 16, 17, 18, 20]),
      ((1, 24), (1, 12), [1, 1, 6, 10, 16, 16, 16, 17, 18, 20]),
      ((1, 24), (1, 16), [1, 1, 6, 10, 12, 16, 16, 17, 18, 20]),
      ((1, 24), (1, 18), [1, 1, 6, 10, 12, 16, 16, 16, 17, 20]),
      ((1, 24), (1, 20), [1, 1, 6, 10, 12, 16, 16, 16, 17, 18])]
    refine And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      True.intro))))))))))))))))))))))))))))))))))))))))))
  exact fun b hb => readForall hc b hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem profile7 : ∀ b ∈ branches [3, 5, 9] [6, 5, 5, 6, 6], ∃ cs, verifyChunk [3, 5, 9] b cs = true := by
  have hc : certForall (fun b => ∃ cs, verifyChunk [3, 5, 9] b cs = true) (branches [3, 5, 9] [6, 5, 5, 6, 6]) := by
    change certForall _ [((1, 6), (1, 8), [1, 1, 8, 10, 12, 16, 17, 18, 20, 24]),
      ((1, 6), (1, 10), [1, 1, 8, 8, 12, 16, 17, 18, 20, 24]),
      ((1, 6), (1, 12), [1, 1, 8, 8, 10, 16, 17, 18, 20, 24]),
      ((1, 6), (1, 16), [1, 1, 8, 8, 10, 12, 17, 18, 20, 24]),
      ((1, 6), (1, 18), [1, 1, 8, 8, 10, 12, 16, 17, 20, 24]),
      ((1, 6), (1, 20), [1, 1, 8, 8, 10, 12, 16, 17, 18, 24]),
      ((1, 6), (1, 24), [1, 1, 8, 8, 10, 12, 16, 17, 18, 20]),
      ((1, 8), (1, 6), [1, 1, 8, 10, 12, 16, 17, 18, 20, 24]),
      ((1, 8), (1, 8), [1, 1, 6, 10, 12, 16, 17, 18, 20, 24]),
      ((1, 8), (1, 10), [1, 1, 6, 8, 12, 16, 17, 18, 20, 24]),
      ((1, 8), (1, 12), [1, 1, 6, 8, 10, 16, 17, 18, 20, 24]),
      ((1, 8), (1, 16), [1, 1, 6, 8, 10, 12, 17, 18, 20, 24]),
      ((1, 8), (1, 18), [1, 1, 6, 8, 10, 12, 16, 17, 20, 24]),
      ((1, 8), (1, 20), [1, 1, 6, 8, 10, 12, 16, 17, 18, 24]),
      ((1, 8), (1, 24), [1, 1, 6, 8, 10, 12, 16, 17, 18, 20]),
      ((1, 10), (1, 6), [1, 1, 8, 8, 12, 16, 17, 18, 20, 24]),
      ((1, 10), (1, 8), [1, 1, 6, 8, 12, 16, 17, 18, 20, 24]),
      ((1, 10), (1, 12), [1, 1, 6, 8, 8, 16, 17, 18, 20, 24]),
      ((1, 10), (1, 16), [1, 1, 6, 8, 8, 12, 17, 18, 20, 24]),
      ((1, 10), (1, 18), [1, 1, 6, 8, 8, 12, 16, 17, 20, 24]),
      ((1, 10), (1, 20), [1, 1, 6, 8, 8, 12, 16, 17, 18, 24]),
      ((1, 10), (1, 24), [1, 1, 6, 8, 8, 12, 16, 17, 18, 20]),
      ((1, 12), (1, 6), [1, 1, 8, 8, 10, 16, 17, 18, 20, 24]),
      ((1, 12), (1, 8), [1, 1, 6, 8, 10, 16, 17, 18, 20, 24]),
      ((1, 12), (1, 10), [1, 1, 6, 8, 8, 16, 17, 18, 20, 24]),
      ((1, 12), (1, 16), [1, 1, 6, 8, 8, 10, 17, 18, 20, 24]),
      ((1, 12), (1, 18), [1, 1, 6, 8, 8, 10, 16, 17, 20, 24]),
      ((1, 12), (1, 20), [1, 1, 6, 8, 8, 10, 16, 17, 18, 24]),
      ((1, 12), (1, 24), [1, 1, 6, 8, 8, 10, 16, 17, 18, 20]),
      ((1, 16), (1, 6), [1, 1, 8, 8, 10, 12, 17, 18, 20, 24]),
      ((1, 16), (1, 8), [1, 1, 6, 8, 10, 12, 17, 18, 20, 24]),
      ((1, 16), (1, 10), [1, 1, 6, 8, 8, 12, 17, 18, 20, 24]),
      ((1, 16), (1, 12), [1, 1, 6, 8, 8, 10, 17, 18, 20, 24]),
      ((1, 16), (1, 18), [1, 1, 6, 8, 8, 10, 12, 17, 20, 24]),
      ((1, 16), (1, 20), [1, 1, 6, 8, 8, 10, 12, 17, 18, 24]),
      ((1, 16), (1, 24), [1, 1, 6, 8, 8, 10, 12, 17, 18, 20]),
      ((1, 18), (1, 6), [1, 1, 8, 8, 10, 12, 16, 17, 20, 24]),
      ((1, 18), (1, 8), [1, 1, 6, 8, 10, 12, 16, 17, 20, 24]),
      ((1, 18), (1, 10), [1, 1, 6, 8, 8, 12, 16, 17, 20, 24]),
      ((1, 18), (1, 12), [1, 1, 6, 8, 8, 10, 16, 17, 20, 24]),
      ((1, 18), (1, 16), [1, 1, 6, 8, 8, 10, 12, 17, 20, 24]),
      ((1, 18), (1, 20), [1, 1, 6, 8, 8, 10, 12, 16, 17, 24]),
      ((1, 18), (1, 24), [1, 1, 6, 8, 8, 10, 12, 16, 17, 20]),
      ((1, 20), (1, 6), [1, 1, 8, 8, 10, 12, 16, 17, 18, 24]),
      ((1, 20), (1, 8), [1, 1, 6, 8, 10, 12, 16, 17, 18, 24]),
      ((1, 20), (1, 10), [1, 1, 6, 8, 8, 12, 16, 17, 18, 24]),
      ((1, 20), (1, 12), [1, 1, 6, 8, 8, 10, 16, 17, 18, 24]),
      ((1, 20), (1, 16), [1, 1, 6, 8, 8, 10, 12, 17, 18, 24]),
      ((1, 20), (1, 18), [1, 1, 6, 8, 8, 10, 12, 16, 17, 24]),
      ((1, 20), (1, 24), [1, 1, 6, 8, 8, 10, 12, 16, 17, 18]),
      ((1, 24), (1, 6), [1, 1, 8, 8, 10, 12, 16, 17, 18, 20]),
      ((1, 24), (1, 8), [1, 1, 6, 8, 10, 12, 16, 17, 18, 20]),
      ((1, 24), (1, 10), [1, 1, 6, 8, 8, 12, 16, 17, 18, 20]),
      ((1, 24), (1, 12), [1, 1, 6, 8, 8, 10, 16, 17, 18, 20]),
      ((1, 24), (1, 16), [1, 1, 6, 8, 8, 10, 12, 17, 18, 20]),
      ((1, 24), (1, 18), [1, 1, 6, 8, 8, 10, 12, 16, 17, 20]),
      ((1, 24), (1, 20), [1, 1, 6, 8, 8, 10, 12, 16, 17, 18])]
    refine And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      True.intro))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  exact fun b hb => readForall hc b hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem profile8 : ∀ b ∈ branches [3, 5, 9] [7, 5, 5, 5, 6], ∃ cs, verifyChunk [3, 5, 9] b cs = true := by
  have hc : certForall (fun b => ∃ cs, verifyChunk [3, 5, 9] b cs = true) (branches [3, 5, 9] [7, 5, 5, 5, 6]) := by
    change certForall _ [((1, 6), (1, 10), [1, 1, 1, 1, 12, 16, 17, 18, 20, 24]),
      ((1, 6), (1, 12), [1, 1, 1, 1, 10, 16, 17, 18, 20, 24]),
      ((1, 6), (1, 16), [1, 1, 1, 1, 10, 12, 17, 18, 20, 24]),
      ((1, 6), (1, 18), [1, 1, 1, 1, 10, 12, 16, 17, 20, 24]),
      ((1, 6), (1, 20), [1, 1, 1, 1, 10, 12, 16, 17, 18, 24]),
      ((1, 6), (1, 24), [1, 1, 1, 1, 10, 12, 16, 17, 18, 20]),
      ((1, 10), (1, 6), [1, 1, 1, 1, 12, 16, 17, 18, 20, 24]),
      ((1, 10), (1, 12), [1, 1, 1, 1, 6, 16, 17, 18, 20, 24]),
      ((1, 10), (1, 16), [1, 1, 1, 1, 6, 12, 17, 18, 20, 24]),
      ((1, 10), (1, 18), [1, 1, 1, 1, 6, 12, 16, 17, 20, 24]),
      ((1, 10), (1, 20), [1, 1, 1, 1, 6, 12, 16, 17, 18, 24]),
      ((1, 10), (1, 24), [1, 1, 1, 1, 6, 12, 16, 17, 18, 20]),
      ((1, 12), (1, 6), [1, 1, 1, 1, 10, 16, 17, 18, 20, 24]),
      ((1, 12), (1, 10), [1, 1, 1, 1, 6, 16, 17, 18, 20, 24]),
      ((1, 12), (1, 16), [1, 1, 1, 1, 6, 10, 17, 18, 20, 24]),
      ((1, 12), (1, 18), [1, 1, 1, 1, 6, 10, 16, 17, 20, 24]),
      ((1, 12), (1, 20), [1, 1, 1, 1, 6, 10, 16, 17, 18, 24]),
      ((1, 12), (1, 24), [1, 1, 1, 1, 6, 10, 16, 17, 18, 20]),
      ((1, 16), (1, 6), [1, 1, 1, 1, 10, 12, 17, 18, 20, 24]),
      ((1, 16), (1, 10), [1, 1, 1, 1, 6, 12, 17, 18, 20, 24]),
      ((1, 16), (1, 12), [1, 1, 1, 1, 6, 10, 17, 18, 20, 24]),
      ((1, 16), (1, 18), [1, 1, 1, 1, 6, 10, 12, 17, 20, 24]),
      ((1, 16), (1, 20), [1, 1, 1, 1, 6, 10, 12, 17, 18, 24]),
      ((1, 16), (1, 24), [1, 1, 1, 1, 6, 10, 12, 17, 18, 20]),
      ((1, 18), (1, 6), [1, 1, 1, 1, 10, 12, 16, 17, 20, 24]),
      ((1, 18), (1, 10), [1, 1, 1, 1, 6, 12, 16, 17, 20, 24]),
      ((1, 18), (1, 12), [1, 1, 1, 1, 6, 10, 16, 17, 20, 24]),
      ((1, 18), (1, 16), [1, 1, 1, 1, 6, 10, 12, 17, 20, 24]),
      ((1, 18), (1, 20), [1, 1, 1, 1, 6, 10, 12, 16, 17, 24]),
      ((1, 18), (1, 24), [1, 1, 1, 1, 6, 10, 12, 16, 17, 20]),
      ((1, 20), (1, 6), [1, 1, 1, 1, 10, 12, 16, 17, 18, 24]),
      ((1, 20), (1, 10), [1, 1, 1, 1, 6, 12, 16, 17, 18, 24]),
      ((1, 20), (1, 12), [1, 1, 1, 1, 6, 10, 16, 17, 18, 24]),
      ((1, 20), (1, 16), [1, 1, 1, 1, 6, 10, 12, 17, 18, 24]),
      ((1, 20), (1, 18), [1, 1, 1, 1, 6, 10, 12, 16, 17, 24]),
      ((1, 20), (1, 24), [1, 1, 1, 1, 6, 10, 12, 16, 17, 18]),
      ((1, 24), (1, 6), [1, 1, 1, 1, 10, 12, 16, 17, 18, 20]),
      ((1, 24), (1, 10), [1, 1, 1, 1, 6, 12, 16, 17, 18, 20]),
      ((1, 24), (1, 12), [1, 1, 1, 1, 6, 10, 16, 17, 18, 20]),
      ((1, 24), (1, 16), [1, 1, 1, 1, 6, 10, 12, 17, 18, 20]),
      ((1, 24), (1, 18), [1, 1, 1, 1, 6, 10, 12, 16, 17, 20]),
      ((1, 24), (1, 20), [1, 1, 1, 1, 6, 10, 12, 16, 17, 18])]
    refine And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      True.intro)))))))))))))))))))))))))))))))))))))))))
  exact fun b hb => readForall hc b hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem profile9 : ∀ b ∈ branches [3, 5, 10] [6, 6, 5, 5, 6], ∃ cs, verifyChunk [3, 5, 10] b cs = true := by
  have hc : certForall (fun b => ∃ cs, verifyChunk [3, 5, 10] b cs = true) (branches [3, 5, 10] [6, 6, 5, 5, 6]) := by
    change certForall _ [((1, 2), (1, 2), [1, 2, 6, 9, 12, 16, 17, 18, 20, 24]),
      ((1, 2), (1, 6), [1, 2, 2, 9, 12, 16, 17, 18, 20, 24]),
      ((1, 2), (1, 12), [1, 2, 2, 6, 9, 16, 17, 18, 20, 24]),
      ((1, 2), (1, 16), [1, 2, 2, 6, 9, 12, 17, 18, 20, 24]),
      ((1, 2), (1, 18), [1, 2, 2, 6, 9, 12, 16, 17, 20, 24]),
      ((1, 2), (1, 20), [1, 2, 2, 6, 9, 12, 16, 17, 18, 24]),
      ((1, 2), (1, 24), [1, 2, 2, 6, 9, 12, 16, 17, 18, 20]),
      ((1, 6), (1, 2), [1, 2, 2, 9, 12, 16, 17, 18, 20, 24]),
      ((1, 6), (1, 12), [1, 2, 2, 2, 9, 16, 17, 18, 20, 24]),
      ((1, 6), (1, 16), [1, 2, 2, 2, 9, 12, 17, 18, 20, 24]),
      ((1, 6), (1, 18), [1, 2, 2, 2, 9, 12, 16, 17, 20, 24]),
      ((1, 6), (1, 20), [1, 2, 2, 2, 9, 12, 16, 17, 18, 24]),
      ((1, 6), (1, 24), [1, 2, 2, 2, 9, 12, 16, 17, 18, 20]),
      ((1, 12), (1, 2), [1, 2, 2, 6, 9, 16, 17, 18, 20, 24]),
      ((1, 12), (1, 6), [1, 2, 2, 2, 9, 16, 17, 18, 20, 24]),
      ((1, 12), (1, 16), [1, 2, 2, 2, 6, 9, 17, 18, 20, 24]),
      ((1, 12), (1, 18), [1, 2, 2, 2, 6, 9, 16, 17, 20, 24]),
      ((1, 12), (1, 20), [1, 2, 2, 2, 6, 9, 16, 17, 18, 24]),
      ((1, 12), (1, 24), [1, 2, 2, 2, 6, 9, 16, 17, 18, 20]),
      ((1, 16), (1, 2), [1, 2, 2, 6, 9, 12, 17, 18, 20, 24]),
      ((1, 16), (1, 6), [1, 2, 2, 2, 9, 12, 17, 18, 20, 24]),
      ((1, 16), (1, 12), [1, 2, 2, 2, 6, 9, 17, 18, 20, 24]),
      ((1, 16), (1, 18), [1, 2, 2, 2, 6, 9, 12, 17, 20, 24]),
      ((1, 16), (1, 20), [1, 2, 2, 2, 6, 9, 12, 17, 18, 24]),
      ((1, 16), (1, 24), [1, 2, 2, 2, 6, 9, 12, 17, 18, 20]),
      ((1, 18), (1, 2), [1, 2, 2, 6, 9, 12, 16, 17, 20, 24]),
      ((1, 18), (1, 6), [1, 2, 2, 2, 9, 12, 16, 17, 20, 24]),
      ((1, 18), (1, 12), [1, 2, 2, 2, 6, 9, 16, 17, 20, 24]),
      ((1, 18), (1, 16), [1, 2, 2, 2, 6, 9, 12, 17, 20, 24]),
      ((1, 18), (1, 20), [1, 2, 2, 2, 6, 9, 12, 16, 17, 24]),
      ((1, 18), (1, 24), [1, 2, 2, 2, 6, 9, 12, 16, 17, 20]),
      ((1, 20), (1, 2), [1, 2, 2, 6, 9, 12, 16, 17, 18, 24]),
      ((1, 20), (1, 6), [1, 2, 2, 2, 9, 12, 16, 17, 18, 24]),
      ((1, 20), (1, 12), [1, 2, 2, 2, 6, 9, 16, 17, 18, 24]),
      ((1, 20), (1, 16), [1, 2, 2, 2, 6, 9, 12, 17, 18, 24]),
      ((1, 20), (1, 18), [1, 2, 2, 2, 6, 9, 12, 16, 17, 24]),
      ((1, 20), (1, 24), [1, 2, 2, 2, 6, 9, 12, 16, 17, 18]),
      ((1, 24), (1, 2), [1, 2, 2, 6, 9, 12, 16, 17, 18, 20]),
      ((1, 24), (1, 6), [1, 2, 2, 2, 9, 12, 16, 17, 18, 20]),
      ((1, 24), (1, 12), [1, 2, 2, 2, 6, 9, 16, 17, 18, 20]),
      ((1, 24), (1, 16), [1, 2, 2, 2, 6, 9, 12, 17, 18, 20]),
      ((1, 24), (1, 18), [1, 2, 2, 2, 6, 9, 12, 16, 17, 20]),
      ((1, 24), (1, 20), [1, 2, 2, 2, 6, 9, 12, 16, 17, 18])]
    refine And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      True.intro))))))))))))))))))))))))))))))))))))))))))
  exact fun b hb => readForall hc b hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem profile10 : ∀ b ∈ branches [3, 5, 24] [6, 5, 5, 5, 7], ∃ cs, verifyChunk [3, 5, 24] b cs = true := by
  have hc : certForall (fun b => ∃ cs, verifyChunk [3, 5, 24] b cs = true) (branches [3, 5, 24] [6, 5, 5, 5, 7]) := by
    change certForall _ [((1, 6), (1, 10), [1, 9, 12, 16, 16, 16, 16, 17, 18, 20]),
      ((1, 6), (1, 12), [1, 9, 10, 16, 16, 16, 16, 17, 18, 20]),
      ((1, 6), (1, 16), [1, 9, 10, 12, 16, 16, 16, 17, 18, 20]),
      ((1, 6), (1, 18), [1, 9, 10, 12, 16, 16, 16, 16, 17, 20]),
      ((1, 6), (1, 20), [1, 9, 10, 12, 16, 16, 16, 16, 17, 18]),
      ((1, 10), (1, 6), [1, 9, 12, 16, 16, 16, 16, 17, 18, 20]),
      ((1, 10), (1, 12), [1, 6, 9, 16, 16, 16, 16, 17, 18, 20]),
      ((1, 10), (1, 16), [1, 6, 9, 12, 16, 16, 16, 17, 18, 20]),
      ((1, 10), (1, 18), [1, 6, 9, 12, 16, 16, 16, 16, 17, 20]),
      ((1, 10), (1, 20), [1, 6, 9, 12, 16, 16, 16, 16, 17, 18]),
      ((1, 12), (1, 6), [1, 9, 10, 16, 16, 16, 16, 17, 18, 20]),
      ((1, 12), (1, 10), [1, 6, 9, 16, 16, 16, 16, 17, 18, 20]),
      ((1, 12), (1, 16), [1, 6, 9, 10, 16, 16, 16, 17, 18, 20]),
      ((1, 12), (1, 18), [1, 6, 9, 10, 16, 16, 16, 16, 17, 20]),
      ((1, 12), (1, 20), [1, 6, 9, 10, 16, 16, 16, 16, 17, 18]),
      ((1, 16), (1, 6), [1, 9, 10, 12, 16, 16, 16, 17, 18, 20]),
      ((1, 16), (1, 10), [1, 6, 9, 12, 16, 16, 16, 17, 18, 20]),
      ((1, 16), (1, 12), [1, 6, 9, 10, 16, 16, 16, 17, 18, 20]),
      ((1, 16), (1, 16), [1, 6, 9, 10, 12, 16, 16, 17, 18, 20]),
      ((1, 16), (1, 18), [1, 6, 9, 10, 12, 16, 16, 16, 17, 20]),
      ((1, 16), (1, 20), [1, 6, 9, 10, 12, 16, 16, 16, 17, 18]),
      ((1, 18), (1, 6), [1, 9, 10, 12, 16, 16, 16, 16, 17, 20]),
      ((1, 18), (1, 10), [1, 6, 9, 12, 16, 16, 16, 16, 17, 20]),
      ((1, 18), (1, 12), [1, 6, 9, 10, 16, 16, 16, 16, 17, 20]),
      ((1, 18), (1, 16), [1, 6, 9, 10, 12, 16, 16, 16, 17, 20]),
      ((1, 18), (1, 20), [1, 6, 9, 10, 12, 16, 16, 16, 16, 17]),
      ((1, 20), (1, 6), [1, 9, 10, 12, 16, 16, 16, 16, 17, 18]),
      ((1, 20), (1, 10), [1, 6, 9, 12, 16, 16, 16, 16, 17, 18]),
      ((1, 20), (1, 12), [1, 6, 9, 10, 16, 16, 16, 16, 17, 18]),
      ((1, 20), (1, 16), [1, 6, 9, 10, 12, 16, 16, 16, 17, 18]),
      ((1, 20), (1, 18), [1, 6, 9, 10, 12, 16, 16, 16, 16, 17])]
    refine And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      True.intro))))))))))))))))))))))))))))))
  exact fun b hb => readForall hc b hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem profile11 : ∀ b ∈ branches [3, 5, 24] [6, 5, 5, 6, 6], ∃ cs, verifyChunk [3, 5, 24] b cs = true := by
  have hc : certForall (fun b => ∃ cs, verifyChunk [3, 5, 24] b cs = true) (branches [3, 5, 24] [6, 5, 5, 6, 6]) := by
    change certForall _ [((1, 6), (1, 8), [1, 8, 9, 10, 12, 16, 16, 17, 18, 20]),
      ((1, 6), (1, 10), [1, 8, 8, 9, 12, 16, 16, 17, 18, 20]),
      ((1, 6), (1, 12), [1, 8, 8, 9, 10, 16, 16, 17, 18, 20]),
      ((1, 6), (1, 16), [1, 8, 8, 9, 10, 12, 16, 17, 18, 20]),
      ((1, 6), (1, 18), [1, 8, 8, 9, 10, 12, 16, 16, 17, 20]),
      ((1, 6), (1, 20), [1, 8, 8, 9, 10, 12, 16, 16, 17, 18]),
      ((1, 8), (1, 6), [1, 8, 9, 10, 12, 16, 16, 17, 18, 20]),
      ((1, 8), (1, 8), [1, 6, 9, 10, 12, 16, 16, 17, 18, 20]),
      ((1, 8), (1, 10), [1, 6, 8, 9, 12, 16, 16, 17, 18, 20]),
      ((1, 8), (1, 12), [1, 6, 8, 9, 10, 16, 16, 17, 18, 20]),
      ((1, 8), (1, 16), [1, 6, 8, 9, 10, 12, 16, 17, 18, 20]),
      ((1, 8), (1, 18), [1, 6, 8, 9, 10, 12, 16, 16, 17, 20]),
      ((1, 8), (1, 20), [1, 6, 8, 9, 10, 12, 16, 16, 17, 18]),
      ((1, 10), (1, 6), [1, 8, 8, 9, 12, 16, 16, 17, 18, 20]),
      ((1, 10), (1, 8), [1, 6, 8, 9, 12, 16, 16, 17, 18, 20]),
      ((1, 10), (1, 12), [1, 6, 8, 8, 9, 16, 16, 17, 18, 20]),
      ((1, 10), (1, 16), [1, 6, 8, 8, 9, 12, 16, 17, 18, 20]),
      ((1, 10), (1, 18), [1, 6, 8, 8, 9, 12, 16, 16, 17, 20]),
      ((1, 10), (1, 20), [1, 6, 8, 8, 9, 12, 16, 16, 17, 18]),
      ((1, 12), (1, 6), [1, 8, 8, 9, 10, 16, 16, 17, 18, 20]),
      ((1, 12), (1, 8), [1, 6, 8, 9, 10, 16, 16, 17, 18, 20]),
      ((1, 12), (1, 10), [1, 6, 8, 8, 9, 16, 16, 17, 18, 20]),
      ((1, 12), (1, 16), [1, 6, 8, 8, 9, 10, 16, 17, 18, 20]),
      ((1, 12), (1, 18), [1, 6, 8, 8, 9, 10, 16, 16, 17, 20]),
      ((1, 12), (1, 20), [1, 6, 8, 8, 9, 10, 16, 16, 17, 18]),
      ((1, 16), (1, 6), [1, 8, 8, 9, 10, 12, 16, 17, 18, 20]),
      ((1, 16), (1, 8), [1, 6, 8, 9, 10, 12, 16, 17, 18, 20]),
      ((1, 16), (1, 10), [1, 6, 8, 8, 9, 12, 16, 17, 18, 20]),
      ((1, 16), (1, 12), [1, 6, 8, 8, 9, 10, 16, 17, 18, 20]),
      ((1, 16), (1, 16), [1, 6, 8, 8, 9, 10, 12, 17, 18, 20]),
      ((1, 16), (1, 18), [1, 6, 8, 8, 9, 10, 12, 16, 17, 20]),
      ((1, 16), (1, 20), [1, 6, 8, 8, 9, 10, 12, 16, 17, 18]),
      ((1, 18), (1, 6), [1, 8, 8, 9, 10, 12, 16, 16, 17, 20]),
      ((1, 18), (1, 8), [1, 6, 8, 9, 10, 12, 16, 16, 17, 20]),
      ((1, 18), (1, 10), [1, 6, 8, 8, 9, 12, 16, 16, 17, 20]),
      ((1, 18), (1, 12), [1, 6, 8, 8, 9, 10, 16, 16, 17, 20]),
      ((1, 18), (1, 16), [1, 6, 8, 8, 9, 10, 12, 16, 17, 20]),
      ((1, 18), (1, 20), [1, 6, 8, 8, 9, 10, 12, 16, 16, 17]),
      ((1, 20), (1, 6), [1, 8, 8, 9, 10, 12, 16, 16, 17, 18]),
      ((1, 20), (1, 8), [1, 6, 8, 9, 10, 12, 16, 16, 17, 18]),
      ((1, 20), (1, 10), [1, 6, 8, 8, 9, 12, 16, 16, 17, 18]),
      ((1, 20), (1, 12), [1, 6, 8, 8, 9, 10, 16, 16, 17, 18]),
      ((1, 20), (1, 16), [1, 6, 8, 8, 9, 10, 12, 16, 17, 18]),
      ((1, 20), (1, 18), [1, 6, 8, 8, 9, 10, 12, 16, 16, 17])]
    refine And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      True.intro)))))))))))))))))))))))))))))))))))))))))))
  exact fun b hb => readForall hc b hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem profile12 : ∀ b ∈ branches [3, 5, 24] [6, 5, 6, 5, 6], ∃ cs, verifyChunk [3, 5, 24] b cs = true := by
  have hc : certForall (fun b => ∃ cs, verifyChunk [3, 5, 24] b cs = true) (branches [3, 5, 24] [6, 5, 6, 5, 6]) := by
    change certForall _ [((1, 4), (1, 4), [1, 6, 9, 10, 12, 16, 16, 17, 18, 20]),
      ((1, 4), (1, 6), [1, 4, 9, 10, 12, 16, 16, 17, 18, 20]),
      ((1, 4), (1, 10), [1, 4, 6, 9, 12, 16, 16, 17, 18, 20]),
      ((1, 4), (1, 12), [1, 4, 6, 9, 10, 16, 16, 17, 18, 20]),
      ((1, 4), (1, 16), [1, 4, 6, 9, 10, 12, 16, 17, 18, 20]),
      ((1, 4), (1, 18), [1, 4, 6, 9, 10, 12, 16, 16, 17, 20]),
      ((1, 4), (1, 20), [1, 4, 6, 9, 10, 12, 16, 16, 17, 18]),
      ((1, 6), (1, 4), [1, 4, 9, 10, 12, 16, 16, 17, 18, 20]),
      ((1, 6), (1, 10), [1, 4, 4, 9, 12, 16, 16, 17, 18, 20]),
      ((1, 6), (1, 12), [1, 4, 4, 9, 10, 16, 16, 17, 18, 20]),
      ((1, 6), (1, 16), [1, 4, 4, 9, 10, 12, 16, 17, 18, 20]),
      ((1, 6), (1, 18), [1, 4, 4, 9, 10, 12, 16, 16, 17, 20]),
      ((1, 6), (1, 20), [1, 4, 4, 9, 10, 12, 16, 16, 17, 18]),
      ((1, 10), (1, 4), [1, 4, 6, 9, 12, 16, 16, 17, 18, 20]),
      ((1, 10), (1, 6), [1, 4, 4, 9, 12, 16, 16, 17, 18, 20]),
      ((1, 10), (1, 12), [1, 4, 4, 6, 9, 16, 16, 17, 18, 20]),
      ((1, 10), (1, 16), [1, 4, 4, 6, 9, 12, 16, 17, 18, 20]),
      ((1, 10), (1, 18), [1, 4, 4, 6, 9, 12, 16, 16, 17, 20]),
      ((1, 10), (1, 20), [1, 4, 4, 6, 9, 12, 16, 16, 17, 18]),
      ((1, 12), (1, 4), [1, 4, 6, 9, 10, 16, 16, 17, 18, 20]),
      ((1, 12), (1, 6), [1, 4, 4, 9, 10, 16, 16, 17, 18, 20]),
      ((1, 12), (1, 10), [1, 4, 4, 6, 9, 16, 16, 17, 18, 20]),
      ((1, 12), (1, 16), [1, 4, 4, 6, 9, 10, 16, 17, 18, 20]),
      ((1, 12), (1, 18), [1, 4, 4, 6, 9, 10, 16, 16, 17, 20]),
      ((1, 12), (1, 20), [1, 4, 4, 6, 9, 10, 16, 16, 17, 18]),
      ((1, 16), (1, 4), [1, 4, 6, 9, 10, 12, 16, 17, 18, 20]),
      ((1, 16), (1, 6), [1, 4, 4, 9, 10, 12, 16, 17, 18, 20]),
      ((1, 16), (1, 10), [1, 4, 4, 6, 9, 12, 16, 17, 18, 20]),
      ((1, 16), (1, 12), [1, 4, 4, 6, 9, 10, 16, 17, 18, 20]),
      ((1, 16), (1, 16), [1, 4, 4, 6, 9, 10, 12, 17, 18, 20]),
      ((1, 16), (1, 18), [1, 4, 4, 6, 9, 10, 12, 16, 17, 20]),
      ((1, 16), (1, 20), [1, 4, 4, 6, 9, 10, 12, 16, 17, 18]),
      ((1, 18), (1, 4), [1, 4, 6, 9, 10, 12, 16, 16, 17, 20]),
      ((1, 18), (1, 6), [1, 4, 4, 9, 10, 12, 16, 16, 17, 20]),
      ((1, 18), (1, 10), [1, 4, 4, 6, 9, 12, 16, 16, 17, 20]),
      ((1, 18), (1, 12), [1, 4, 4, 6, 9, 10, 16, 16, 17, 20]),
      ((1, 18), (1, 16), [1, 4, 4, 6, 9, 10, 12, 16, 17, 20]),
      ((1, 18), (1, 20), [1, 4, 4, 6, 9, 10, 12, 16, 16, 17]),
      ((1, 20), (1, 4), [1, 4, 6, 9, 10, 12, 16, 16, 17, 18]),
      ((1, 20), (1, 6), [1, 4, 4, 9, 10, 12, 16, 16, 17, 18]),
      ((1, 20), (1, 10), [1, 4, 4, 6, 9, 12, 16, 16, 17, 18]),
      ((1, 20), (1, 12), [1, 4, 4, 6, 9, 10, 16, 16, 17, 18]),
      ((1, 20), (1, 16), [1, 4, 4, 6, 9, 10, 12, 16, 17, 18]),
      ((1, 20), (1, 18), [1, 4, 4, 6, 9, 10, 12, 16, 16, 17])]
    refine And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      True.intro)))))))))))))))))))))))))))))))))))))))))))
  exact fun b hb => readForall hc b hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem profile13 : ∀ b ∈ branches [3, 5, 24] [6, 5, 7, 5, 5], ∃ cs, verifyChunk [3, 5, 24] b cs = true := by
  have hc : certForall (fun b => ∃ cs, verifyChunk [3, 5, 24] b cs = true) (branches [3, 5, 24] [6, 5, 7, 5, 5]) := by
    change certForall _ [((1, 4), (1, 4), [1, 4, 4, 6, 9, 10, 12, 17, 18, 20]),
      ((1, 4), (1, 6), [1, 4, 4, 4, 9, 10, 12, 17, 18, 20]),
      ((1, 4), (1, 10), [1, 4, 4, 4, 6, 9, 12, 17, 18, 20]),
      ((1, 4), (1, 12), [1, 4, 4, 4, 6, 9, 10, 17, 18, 20]),
      ((1, 4), (1, 18), [1, 4, 4, 4, 6, 9, 10, 12, 17, 20]),
      ((1, 4), (1, 20), [1, 4, 4, 4, 6, 9, 10, 12, 17, 18]),
      ((1, 6), (1, 4), [1, 4, 4, 4, 9, 10, 12, 17, 18, 20]),
      ((1, 6), (1, 10), [1, 4, 4, 4, 4, 9, 12, 17, 18, 20]),
      ((1, 6), (1, 12), [1, 4, 4, 4, 4, 9, 10, 17, 18, 20]),
      ((1, 6), (1, 18), [1, 4, 4, 4, 4, 9, 10, 12, 17, 20]),
      ((1, 6), (1, 20), [1, 4, 4, 4, 4, 9, 10, 12, 17, 18]),
      ((1, 10), (1, 4), [1, 4, 4, 4, 6, 9, 12, 17, 18, 20]),
      ((1, 10), (1, 6), [1, 4, 4, 4, 4, 9, 12, 17, 18, 20]),
      ((1, 10), (1, 12), [1, 4, 4, 4, 4, 6, 9, 17, 18, 20]),
      ((1, 10), (1, 18), [1, 4, 4, 4, 4, 6, 9, 12, 17, 20]),
      ((1, 10), (1, 20), [1, 4, 4, 4, 4, 6, 9, 12, 17, 18]),
      ((1, 12), (1, 4), [1, 4, 4, 4, 6, 9, 10, 17, 18, 20]),
      ((1, 12), (1, 6), [1, 4, 4, 4, 4, 9, 10, 17, 18, 20]),
      ((1, 12), (1, 10), [1, 4, 4, 4, 4, 6, 9, 17, 18, 20]),
      ((1, 12), (1, 18), [1, 4, 4, 4, 4, 6, 9, 10, 17, 20]),
      ((1, 12), (1, 20), [1, 4, 4, 4, 4, 6, 9, 10, 17, 18]),
      ((1, 18), (1, 4), [1, 4, 4, 4, 6, 9, 10, 12, 17, 20]),
      ((1, 18), (1, 6), [1, 4, 4, 4, 4, 9, 10, 12, 17, 20]),
      ((1, 18), (1, 10), [1, 4, 4, 4, 4, 6, 9, 12, 17, 20]),
      ((1, 18), (1, 12), [1, 4, 4, 4, 4, 6, 9, 10, 17, 20]),
      ((1, 18), (1, 20), [1, 4, 4, 4, 4, 6, 9, 10, 12, 17]),
      ((1, 20), (1, 4), [1, 4, 4, 4, 6, 9, 10, 12, 17, 18]),
      ((1, 20), (1, 6), [1, 4, 4, 4, 4, 9, 10, 12, 17, 18]),
      ((1, 20), (1, 10), [1, 4, 4, 4, 4, 6, 9, 12, 17, 18]),
      ((1, 20), (1, 12), [1, 4, 4, 4, 4, 6, 9, 10, 17, 18]),
      ((1, 20), (1, 18), [1, 4, 4, 4, 4, 6, 9, 10, 12, 17])]
    refine And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      True.intro))))))))))))))))))))))))))))))
  exact fun b hb => readForall hc b hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem profile14 : ∀ b ∈ branches [3, 5, 24] [6, 6, 6, 5, 5], ∃ cs, verifyChunk [3, 5, 24] b cs = true := by
  have hc : certForall (fun b => ∃ cs, verifyChunk [3, 5, 24] b cs = true) (branches [3, 5, 24] [6, 6, 6, 5, 5]) := by
    change certForall _ [((1, 2), (1, 2), [1, 4, 4, 6, 9, 10, 12, 17, 18, 20]),
      ((1, 2), (1, 4), [1, 2, 4, 6, 9, 10, 12, 17, 18, 20]),
      ((1, 2), (1, 6), [1, 2, 4, 4, 9, 10, 12, 17, 18, 20]),
      ((1, 2), (1, 10), [1, 2, 4, 4, 6, 9, 12, 17, 18, 20]),
      ((1, 2), (1, 12), [1, 2, 4, 4, 6, 9, 10, 17, 18, 20]),
      ((1, 2), (1, 18), [1, 2, 4, 4, 6, 9, 10, 12, 17, 20]),
      ((1, 2), (1, 20), [1, 2, 4, 4, 6, 9, 10, 12, 17, 18]),
      ((1, 4), (1, 2), [1, 2, 4, 6, 9, 10, 12, 17, 18, 20]),
      ((1, 4), (1, 4), [1, 2, 2, 6, 9, 10, 12, 17, 18, 20]),
      ((1, 4), (1, 6), [1, 2, 2, 4, 9, 10, 12, 17, 18, 20]),
      ((1, 4), (1, 10), [1, 2, 2, 4, 6, 9, 12, 17, 18, 20]),
      ((1, 4), (1, 12), [1, 2, 2, 4, 6, 9, 10, 17, 18, 20]),
      ((1, 4), (1, 18), [1, 2, 2, 4, 6, 9, 10, 12, 17, 20]),
      ((1, 4), (1, 20), [1, 2, 2, 4, 6, 9, 10, 12, 17, 18]),
      ((1, 6), (1, 2), [1, 2, 4, 4, 9, 10, 12, 17, 18, 20]),
      ((1, 6), (1, 4), [1, 2, 2, 4, 9, 10, 12, 17, 18, 20]),
      ((1, 6), (1, 10), [1, 2, 2, 4, 4, 9, 12, 17, 18, 20]),
      ((1, 6), (1, 12), [1, 2, 2, 4, 4, 9, 10, 17, 18, 20]),
      ((1, 6), (1, 18), [1, 2, 2, 4, 4, 9, 10, 12, 17, 20]),
      ((1, 6), (1, 20), [1, 2, 2, 4, 4, 9, 10, 12, 17, 18]),
      ((1, 10), (1, 2), [1, 2, 4, 4, 6, 9, 12, 17, 18, 20]),
      ((1, 10), (1, 4), [1, 2, 2, 4, 6, 9, 12, 17, 18, 20]),
      ((1, 10), (1, 6), [1, 2, 2, 4, 4, 9, 12, 17, 18, 20]),
      ((1, 10), (1, 12), [1, 2, 2, 4, 4, 6, 9, 17, 18, 20]),
      ((1, 10), (1, 18), [1, 2, 2, 4, 4, 6, 9, 12, 17, 20]),
      ((1, 10), (1, 20), [1, 2, 2, 4, 4, 6, 9, 12, 17, 18]),
      ((1, 12), (1, 2), [1, 2, 4, 4, 6, 9, 10, 17, 18, 20]),
      ((1, 12), (1, 4), [1, 2, 2, 4, 6, 9, 10, 17, 18, 20]),
      ((1, 12), (1, 6), [1, 2, 2, 4, 4, 9, 10, 17, 18, 20]),
      ((1, 12), (1, 10), [1, 2, 2, 4, 4, 6, 9, 17, 18, 20]),
      ((1, 12), (1, 18), [1, 2, 2, 4, 4, 6, 9, 10, 17, 20]),
      ((1, 12), (1, 20), [1, 2, 2, 4, 4, 6, 9, 10, 17, 18]),
      ((1, 18), (1, 2), [1, 2, 4, 4, 6, 9, 10, 12, 17, 20]),
      ((1, 18), (1, 4), [1, 2, 2, 4, 6, 9, 10, 12, 17, 20]),
      ((1, 18), (1, 6), [1, 2, 2, 4, 4, 9, 10, 12, 17, 20]),
      ((1, 18), (1, 10), [1, 2, 2, 4, 4, 6, 9, 12, 17, 20]),
      ((1, 18), (1, 12), [1, 2, 2, 4, 4, 6, 9, 10, 17, 20]),
      ((1, 18), (1, 20), [1, 2, 2, 4, 4, 6, 9, 10, 12, 17]),
      ((1, 20), (1, 2), [1, 2, 4, 4, 6, 9, 10, 12, 17, 18]),
      ((1, 20), (1, 4), [1, 2, 2, 4, 6, 9, 10, 12, 17, 18]),
      ((1, 20), (1, 6), [1, 2, 2, 4, 4, 9, 10, 12, 17, 18]),
      ((1, 20), (1, 10), [1, 2, 2, 4, 4, 6, 9, 12, 17, 18]),
      ((1, 20), (1, 12), [1, 2, 2, 4, 4, 6, 9, 10, 17, 18]),
      ((1, 20), (1, 18), [1, 2, 2, 4, 4, 6, 9, 10, 12, 17])]
    refine And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      True.intro)))))))))))))))))))))))))))))))))))))))))))
  exact fun b hb => readForall hc b hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem profile15 : ∀ b ∈ branches [3, 5, 24] [7, 5, 5, 5, 6], ∃ cs, verifyChunk [3, 5, 24] b cs = true := by
  have hc : certForall (fun b => ∃ cs, verifyChunk [3, 5, 24] b cs = true) (branches [3, 5, 24] [7, 5, 5, 5, 6]) := by
    change certForall _ [((1, 6), (1, 10), [1, 1, 1, 9, 12, 16, 16, 17, 18, 20]),
      ((1, 6), (1, 12), [1, 1, 1, 9, 10, 16, 16, 17, 18, 20]),
      ((1, 6), (1, 16), [1, 1, 1, 9, 10, 12, 16, 17, 18, 20]),
      ((1, 6), (1, 18), [1, 1, 1, 9, 10, 12, 16, 16, 17, 20]),
      ((1, 6), (1, 20), [1, 1, 1, 9, 10, 12, 16, 16, 17, 18]),
      ((1, 10), (1, 6), [1, 1, 1, 9, 12, 16, 16, 17, 18, 20]),
      ((1, 10), (1, 12), [1, 1, 1, 6, 9, 16, 16, 17, 18, 20]),
      ((1, 10), (1, 16), [1, 1, 1, 6, 9, 12, 16, 17, 18, 20]),
      ((1, 10), (1, 18), [1, 1, 1, 6, 9, 12, 16, 16, 17, 20]),
      ((1, 10), (1, 20), [1, 1, 1, 6, 9, 12, 16, 16, 17, 18]),
      ((1, 12), (1, 6), [1, 1, 1, 9, 10, 16, 16, 17, 18, 20]),
      ((1, 12), (1, 10), [1, 1, 1, 6, 9, 16, 16, 17, 18, 20]),
      ((1, 12), (1, 16), [1, 1, 1, 6, 9, 10, 16, 17, 18, 20]),
      ((1, 12), (1, 18), [1, 1, 1, 6, 9, 10, 16, 16, 17, 20]),
      ((1, 12), (1, 20), [1, 1, 1, 6, 9, 10, 16, 16, 17, 18]),
      ((1, 16), (1, 6), [1, 1, 1, 9, 10, 12, 16, 17, 18, 20]),
      ((1, 16), (1, 10), [1, 1, 1, 6, 9, 12, 16, 17, 18, 20]),
      ((1, 16), (1, 12), [1, 1, 1, 6, 9, 10, 16, 17, 18, 20]),
      ((1, 16), (1, 16), [1, 1, 1, 6, 9, 10, 12, 17, 18, 20]),
      ((1, 16), (1, 18), [1, 1, 1, 6, 9, 10, 12, 16, 17, 20]),
      ((1, 16), (1, 20), [1, 1, 1, 6, 9, 10, 12, 16, 17, 18]),
      ((1, 18), (1, 6), [1, 1, 1, 9, 10, 12, 16, 16, 17, 20]),
      ((1, 18), (1, 10), [1, 1, 1, 6, 9, 12, 16, 16, 17, 20]),
      ((1, 18), (1, 12), [1, 1, 1, 6, 9, 10, 16, 16, 17, 20]),
      ((1, 18), (1, 16), [1, 1, 1, 6, 9, 10, 12, 16, 17, 20]),
      ((1, 18), (1, 20), [1, 1, 1, 6, 9, 10, 12, 16, 16, 17]),
      ((1, 20), (1, 6), [1, 1, 1, 9, 10, 12, 16, 16, 17, 18]),
      ((1, 20), (1, 10), [1, 1, 1, 6, 9, 12, 16, 16, 17, 18]),
      ((1, 20), (1, 12), [1, 1, 1, 6, 9, 10, 16, 16, 17, 18]),
      ((1, 20), (1, 16), [1, 1, 1, 6, 9, 10, 12, 16, 17, 18]),
      ((1, 20), (1, 18), [1, 1, 1, 6, 9, 10, 12, 16, 16, 17])]
    refine And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      True.intro))))))))))))))))))))))))))))))
  exact fun b hb => readForall hc b hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem profile16 : ∀ b ∈ branches [3, 5, 24] [7, 5, 6, 5, 5], ∃ cs, verifyChunk [3, 5, 24] b cs = true := by
  have hc : certForall (fun b => ∃ cs, verifyChunk [3, 5, 24] b cs = true) (branches [3, 5, 24] [7, 5, 6, 5, 5]) := by
    change certForall _ [((1, 4), (1, 4), [1, 1, 1, 6, 9, 10, 12, 17, 18, 20]),
      ((1, 4), (1, 6), [1, 1, 1, 4, 9, 10, 12, 17, 18, 20]),
      ((1, 4), (1, 10), [1, 1, 1, 4, 6, 9, 12, 17, 18, 20]),
      ((1, 4), (1, 12), [1, 1, 1, 4, 6, 9, 10, 17, 18, 20]),
      ((1, 4), (1, 18), [1, 1, 1, 4, 6, 9, 10, 12, 17, 20]),
      ((1, 4), (1, 20), [1, 1, 1, 4, 6, 9, 10, 12, 17, 18]),
      ((1, 6), (1, 4), [1, 1, 1, 4, 9, 10, 12, 17, 18, 20]),
      ((1, 6), (1, 10), [1, 1, 1, 4, 4, 9, 12, 17, 18, 20]),
      ((1, 6), (1, 12), [1, 1, 1, 4, 4, 9, 10, 17, 18, 20]),
      ((1, 6), (1, 18), [1, 1, 1, 4, 4, 9, 10, 12, 17, 20]),
      ((1, 6), (1, 20), [1, 1, 1, 4, 4, 9, 10, 12, 17, 18]),
      ((1, 10), (1, 4), [1, 1, 1, 4, 6, 9, 12, 17, 18, 20]),
      ((1, 10), (1, 6), [1, 1, 1, 4, 4, 9, 12, 17, 18, 20]),
      ((1, 10), (1, 12), [1, 1, 1, 4, 4, 6, 9, 17, 18, 20]),
      ((1, 10), (1, 18), [1, 1, 1, 4, 4, 6, 9, 12, 17, 20]),
      ((1, 10), (1, 20), [1, 1, 1, 4, 4, 6, 9, 12, 17, 18]),
      ((1, 12), (1, 4), [1, 1, 1, 4, 6, 9, 10, 17, 18, 20]),
      ((1, 12), (1, 6), [1, 1, 1, 4, 4, 9, 10, 17, 18, 20]),
      ((1, 12), (1, 10), [1, 1, 1, 4, 4, 6, 9, 17, 18, 20]),
      ((1, 12), (1, 18), [1, 1, 1, 4, 4, 6, 9, 10, 17, 20]),
      ((1, 12), (1, 20), [1, 1, 1, 4, 4, 6, 9, 10, 17, 18]),
      ((1, 18), (1, 4), [1, 1, 1, 4, 6, 9, 10, 12, 17, 20]),
      ((1, 18), (1, 6), [1, 1, 1, 4, 4, 9, 10, 12, 17, 20]),
      ((1, 18), (1, 10), [1, 1, 1, 4, 4, 6, 9, 12, 17, 20]),
      ((1, 18), (1, 12), [1, 1, 1, 4, 4, 6, 9, 10, 17, 20]),
      ((1, 18), (1, 20), [1, 1, 1, 4, 4, 6, 9, 10, 12, 17]),
      ((1, 20), (1, 4), [1, 1, 1, 4, 6, 9, 10, 12, 17, 18]),
      ((1, 20), (1, 6), [1, 1, 1, 4, 4, 9, 10, 12, 17, 18]),
      ((1, 20), (1, 10), [1, 1, 1, 4, 4, 6, 9, 12, 17, 18]),
      ((1, 20), (1, 12), [1, 1, 1, 4, 4, 6, 9, 10, 17, 18]),
      ((1, 20), (1, 18), [1, 1, 1, 4, 4, 6, 9, 10, 12, 17])]
    refine And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      True.intro))))))))))))))))))))))))))))))
  exact fun b hb => readForall hc b hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem profile17 : ∀ b ∈ branches [3, 5, 25] [4, 5, 5, 7, 7], ∃ cs, verifyChunk [3, 5, 25] b cs = true := by
  have hc : certForall (fun b => ∃ cs, verifyChunk [3, 5, 25] b cs = true) (branches [3, 5, 25] [4, 5, 5, 7, 7]) := by
    change certForall _ [((6, 8), (8, 16), [8, 8, 10, 12, 16, 16, 16, 18, 20, 25]),
      ((6, 8), (8, 18), [8, 8, 10, 12, 16, 16, 16, 16, 20, 25]),
      ((6, 8), (8, 20), [8, 8, 10, 12, 16, 16, 16, 16, 18, 25]),
      ((6, 16), (8, 16), [8, 8, 8, 10, 12, 16, 16, 18, 20, 25]),
      ((6, 16), (8, 18), [8, 8, 8, 10, 12, 16, 16, 16, 20, 25]),
      ((6, 16), (8, 20), [8, 8, 8, 10, 12, 16, 16, 16, 18, 25]),
      ((6, 25), (8, 16), [8, 8, 8, 10, 12, 16, 16, 16, 18, 20]),
      ((6, 25), (8, 18), [8, 8, 8, 10, 12, 16, 16, 16, 16, 20]),
      ((6, 25), (8, 20), [8, 8, 8, 10, 12, 16, 16, 16, 16, 18])]
    refine And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[471655609737574769, 479838174479874419, 479838175268403569, 403838626727426164, 404102509519075444, 480629823643351409, 627031799290169237, 828793556708137624, 627031799290431382, 838682281374283892, 838663598266554260, 626131573608188568, 401851816309405815, 465427976026700432, 401851816309405815, 465427976026700432, 469912888220031632, 397348213999908756, 469912888220031632, 477531481895844216], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      True.intro))))))))
  exact fun b hb => readForall hc b hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem profile18 : ∀ b ∈ branches [3, 5, 25] [4, 5, 6, 6, 7], ∃ cs, verifyChunk [3, 5, 25] b cs = true := by
  have hc : certForall (fun b => ∃ cs, verifyChunk [3, 5, 25] b cs = true) (branches [3, 5, 25] [4, 5, 6, 6, 7]) := by
    change certForall _ [((4, 8), (4, 8), [6, 10, 12, 16, 16, 16, 16, 18, 20, 25]),
      ((4, 8), (4, 10), [6, 8, 12, 16, 16, 16, 16, 18, 20, 25]),
      ((4, 8), (4, 16), [6, 8, 10, 12, 16, 16, 16, 18, 20, 25]),
      ((4, 8), (4, 18), [6, 8, 10, 12, 16, 16, 16, 16, 20, 25]),
      ((4, 8), (4, 25), [6, 8, 10, 12, 16, 16, 16, 16, 18, 20]),
      ((4, 10), (4, 8), [6, 8, 12, 16, 16, 16, 16, 18, 20, 25]),
      ((4, 10), (4, 16), [6, 8, 8, 12, 16, 16, 16, 18, 20, 25]),
      ((4, 10), (4, 18), [6, 8, 8, 12, 16, 16, 16, 16, 20, 25]),
      ((4, 10), (4, 25), [6, 8, 8, 12, 16, 16, 16, 16, 18, 20]),
      ((4, 16), (4, 8), [6, 8, 10, 12, 16, 16, 16, 18, 20, 25]),
      ((4, 16), (4, 10), [6, 8, 8, 12, 16, 16, 16, 18, 20, 25]),
      ((4, 16), (4, 16), [6, 8, 8, 10, 12, 16, 16, 18, 20, 25]),
      ((4, 16), (4, 18), [6, 8, 8, 10, 12, 16, 16, 16, 20, 25]),
      ((4, 16), (4, 25), [6, 8, 8, 10, 12, 16, 16, 16, 18, 20]),
      ((4, 18), (4, 8), [6, 8, 10, 12, 16, 16, 16, 16, 20, 25]),
      ((4, 18), (4, 10), [6, 8, 8, 12, 16, 16, 16, 16, 20, 25]),
      ((4, 18), (4, 16), [6, 8, 8, 10, 12, 16, 16, 16, 20, 25]),
      ((4, 18), (4, 25), [6, 8, 8, 10, 12, 16, 16, 16, 16, 20]),
      ((4, 25), (4, 8), [6, 8, 10, 12, 16, 16, 16, 16, 18, 20]),
      ((4, 25), (4, 10), [6, 8, 8, 12, 16, 16, 16, 16, 18, 20]),
      ((4, 25), (4, 16), [6, 8, 8, 10, 12, 16, 16, 16, 18, 20]),
      ((4, 25), (4, 18), [6, 8, 8, 10, 12, 16, 16, 16, 16, 20])]
    refine And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[404103192750041734, 484835856760797064, 485133751649073536, 627595273700080000], by decide +kernel⟩
      (And.intro ⟨[699634931953531024, 483444923263842688], by decide +kernel⟩
      (And.intro ⟨[478956866634226050, 699646236625967217, 478959955505289329, 474473943785777265], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      True.intro)))))))))))))))))))))
  exact fun b hb => readForall hc b hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem profile19 : ∀ b ∈ branches [3, 5, 25] [4, 5, 7, 5, 7], ∃ cs, verifyChunk [3, 5, 25] b cs = true := by
  have hc : certForall (fun b => ∃ cs, verifyChunk [3, 5, 25] b cs = true) (branches [3, 5, 25] [4, 5, 7, 5, 7]) := by
    change certForall _ [((4, 10), (4, 16), [4, 4, 6, 12, 16, 16, 16, 18, 20, 25]),
      ((4, 10), (4, 18), [4, 4, 6, 12, 16, 16, 16, 16, 20, 25]),
      ((4, 10), (4, 25), [4, 4, 6, 12, 16, 16, 16, 16, 18, 20]),
      ((4, 16), (4, 10), [4, 4, 6, 12, 16, 16, 16, 18, 20, 25]),
      ((4, 16), (4, 16), [4, 4, 6, 10, 12, 16, 16, 18, 20, 25]),
      ((4, 16), (4, 18), [4, 4, 6, 10, 12, 16, 16, 16, 20, 25]),
      ((4, 16), (4, 25), [4, 4, 6, 10, 12, 16, 16, 16, 18, 20]),
      ((4, 18), (4, 10), [4, 4, 6, 12, 16, 16, 16, 16, 20, 25]),
      ((4, 18), (4, 16), [4, 4, 6, 10, 12, 16, 16, 16, 20, 25]),
      ((4, 18), (4, 25), [4, 4, 6, 10, 12, 16, 16, 16, 16, 20]),
      ((4, 25), (4, 10), [4, 4, 6, 12, 16, 16, 16, 16, 18, 20]),
      ((4, 25), (4, 16), [4, 4, 6, 10, 12, 16, 16, 16, 18, 20]),
      ((4, 25), (4, 18), [4, 4, 6, 10, 12, 16, 16, 16, 16, 20])]
    refine And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      True.intro))))))))))))
  exact fun b hb => readForall hc b hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem profile20 : ∀ b ∈ branches [3, 5, 25] [4, 5, 7, 6, 6], ∃ cs, verifyChunk [3, 5, 25] b cs = true := by
  have hc : certForall (fun b => ∃ cs, verifyChunk [3, 5, 25] b cs = true) (branches [3, 5, 25] [4, 5, 7, 6, 6]) := by
    change certForall _ [((4, 8), (4, 8), [4, 4, 6, 10, 12, 16, 16, 18, 20, 25]),
      ((4, 8), (4, 10), [4, 4, 6, 8, 12, 16, 16, 18, 20, 25]),
      ((4, 8), (4, 16), [4, 4, 6, 8, 10, 12, 16, 18, 20, 25]),
      ((4, 8), (4, 18), [4, 4, 6, 8, 10, 12, 16, 16, 20, 25]),
      ((4, 8), (4, 25), [4, 4, 6, 8, 10, 12, 16, 16, 18, 20]),
      ((4, 10), (4, 8), [4, 4, 6, 8, 12, 16, 16, 18, 20, 25]),
      ((4, 10), (4, 16), [4, 4, 6, 8, 8, 12, 16, 18, 20, 25]),
      ((4, 10), (4, 18), [4, 4, 6, 8, 8, 12, 16, 16, 20, 25]),
      ((4, 10), (4, 25), [4, 4, 6, 8, 8, 12, 16, 16, 18, 20]),
      ((4, 16), (4, 8), [4, 4, 6, 8, 10, 12, 16, 18, 20, 25]),
      ((4, 16), (4, 10), [4, 4, 6, 8, 8, 12, 16, 18, 20, 25]),
      ((4, 16), (4, 16), [4, 4, 6, 8, 8, 10, 12, 18, 20, 25]),
      ((4, 16), (4, 18), [4, 4, 6, 8, 8, 10, 12, 16, 20, 25]),
      ((4, 16), (4, 25), [4, 4, 6, 8, 8, 10, 12, 16, 18, 20]),
      ((4, 18), (4, 8), [4, 4, 6, 8, 10, 12, 16, 16, 20, 25]),
      ((4, 18), (4, 10), [4, 4, 6, 8, 8, 12, 16, 16, 20, 25]),
      ((4, 18), (4, 16), [4, 4, 6, 8, 8, 10, 12, 16, 20, 25]),
      ((4, 18), (4, 25), [4, 4, 6, 8, 8, 10, 12, 16, 16, 20]),
      ((4, 25), (4, 8), [4, 4, 6, 8, 10, 12, 16, 16, 18, 20]),
      ((4, 25), (4, 10), [4, 4, 6, 8, 8, 12, 16, 16, 18, 20]),
      ((4, 25), (4, 16), [4, 4, 6, 8, 8, 10, 12, 16, 18, 20]),
      ((4, 25), (4, 18), [4, 4, 6, 8, 8, 10, 12, 16, 16, 20])]
    refine And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      True.intro)))))))))))))))))))))
  exact fun b hb => readForall hc b hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem profile21 : ∀ b ∈ branches [3, 5, 25] [4, 6, 6, 5, 7], ∃ cs, verifyChunk [3, 5, 25] b cs = true := by
  have hc : certForall (fun b => ∃ cs, verifyChunk [3, 5, 25] b cs = true) (branches [3, 5, 25] [4, 6, 6, 5, 7]) := by
    change certForall _ [((2, 4), (2, 4), [6, 10, 12, 16, 16, 16, 16, 18, 20, 25]),
      ((2, 4), (2, 12), [4, 6, 10, 16, 16, 16, 16, 18, 20, 25]),
      ((2, 4), (2, 16), [4, 6, 10, 12, 16, 16, 16, 18, 20, 25]),
      ((2, 4), (2, 20), [4, 6, 10, 12, 16, 16, 16, 16, 18, 25]),
      ((2, 4), (2, 25), [4, 6, 10, 12, 16, 16, 16, 16, 18, 20]),
      ((2, 12), (2, 4), [4, 6, 10, 16, 16, 16, 16, 18, 20, 25]),
      ((2, 12), (2, 16), [4, 4, 6, 10, 16, 16, 16, 18, 20, 25]),
      ((2, 12), (2, 20), [4, 4, 6, 10, 16, 16, 16, 16, 18, 25]),
      ((2, 12), (2, 25), [4, 4, 6, 10, 16, 16, 16, 16, 18, 20]),
      ((2, 16), (2, 4), [4, 6, 10, 12, 16, 16, 16, 18, 20, 25]),
      ((2, 16), (2, 12), [4, 4, 6, 10, 16, 16, 16, 18, 20, 25]),
      ((2, 16), (2, 16), [4, 4, 6, 10, 12, 16, 16, 18, 20, 25]),
      ((2, 16), (2, 20), [4, 4, 6, 10, 12, 16, 16, 16, 18, 25]),
      ((2, 16), (2, 25), [4, 4, 6, 10, 12, 16, 16, 16, 18, 20]),
      ((2, 20), (2, 4), [4, 6, 10, 12, 16, 16, 16, 16, 18, 25]),
      ((2, 20), (2, 12), [4, 4, 6, 10, 16, 16, 16, 16, 18, 25]),
      ((2, 20), (2, 16), [4, 4, 6, 10, 12, 16, 16, 16, 18, 25]),
      ((2, 20), (2, 25), [4, 4, 6, 10, 12, 16, 16, 16, 16, 18]),
      ((2, 25), (2, 4), [4, 6, 10, 12, 16, 16, 16, 16, 18, 20]),
      ((2, 25), (2, 12), [4, 4, 6, 10, 16, 16, 16, 16, 18, 20]),
      ((2, 25), (2, 16), [4, 4, 6, 10, 12, 16, 16, 16, 18, 20]),
      ((2, 25), (2, 20), [4, 4, 6, 10, 12, 16, 16, 16, 16, 18])]
    refine And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[556621866861304496, 695110922657311344, 474438887422990768, 478940356746652304], by decide +kernel⟩
      (And.intro ⟨[699614453349005937, 555501464296405649, 465481166494603648, 465463506142673280], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      True.intro)))))))))))))))))))))
  exact fun b hb => readForall hc b hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem profile22 : ∀ b ∈ branches [3, 5, 25] [4, 6, 6, 6, 6], ∃ cs, verifyChunk [3, 5, 25] b cs = true := by
  have hc : certForall (fun b => ∃ cs, verifyChunk [3, 5, 25] b cs = true) (branches [3, 5, 25] [4, 6, 6, 6, 6]) := by
    change certForall _ [((2, 4), (2, 4), [6, 8, 8, 10, 12, 16, 16, 18, 20, 25]),
      ((2, 4), (2, 8), [4, 6, 8, 10, 12, 16, 16, 18, 20, 25]),
      ((2, 4), (2, 12), [4, 6, 8, 8, 10, 16, 16, 18, 20, 25]),
      ((2, 4), (2, 16), [4, 6, 8, 8, 10, 12, 16, 18, 20, 25]),
      ((2, 4), (2, 20), [4, 6, 8, 8, 10, 12, 16, 16, 18, 25]),
      ((2, 4), (2, 25), [4, 6, 8, 8, 10, 12, 16, 16, 18, 20]),
      ((2, 8), (2, 4), [4, 6, 8, 10, 12, 16, 16, 18, 20, 25]),
      ((2, 8), (2, 8), [4, 4, 6, 10, 12, 16, 16, 18, 20, 25]),
      ((2, 8), (2, 12), [4, 4, 6, 8, 10, 16, 16, 18, 20, 25]),
      ((2, 8), (2, 16), [4, 4, 6, 8, 10, 12, 16, 18, 20, 25]),
      ((2, 8), (2, 20), [4, 4, 6, 8, 10, 12, 16, 16, 18, 25]),
      ((2, 8), (2, 25), [4, 4, 6, 8, 10, 12, 16, 16, 18, 20]),
      ((2, 12), (2, 4), [4, 6, 8, 8, 10, 16, 16, 18, 20, 25]),
      ((2, 12), (2, 8), [4, 4, 6, 8, 10, 16, 16, 18, 20, 25]),
      ((2, 12), (2, 16), [4, 4, 6, 8, 8, 10, 16, 18, 20, 25]),
      ((2, 12), (2, 20), [4, 4, 6, 8, 8, 10, 16, 16, 18, 25]),
      ((2, 12), (2, 25), [4, 4, 6, 8, 8, 10, 16, 16, 18, 20]),
      ((2, 16), (2, 4), [4, 6, 8, 8, 10, 12, 16, 18, 20, 25]),
      ((2, 16), (2, 8), [4, 4, 6, 8, 10, 12, 16, 18, 20, 25]),
      ((2, 16), (2, 12), [4, 4, 6, 8, 8, 10, 16, 18, 20, 25]),
      ((2, 16), (2, 16), [4, 4, 6, 8, 8, 10, 12, 18, 20, 25]),
      ((2, 16), (2, 20), [4, 4, 6, 8, 8, 10, 12, 16, 18, 25]),
      ((2, 16), (2, 25), [4, 4, 6, 8, 8, 10, 12, 16, 18, 20]),
      ((2, 20), (2, 4), [4, 6, 8, 8, 10, 12, 16, 16, 18, 25]),
      ((2, 20), (2, 8), [4, 4, 6, 8, 10, 12, 16, 16, 18, 25]),
      ((2, 20), (2, 12), [4, 4, 6, 8, 8, 10, 16, 16, 18, 25]),
      ((2, 20), (2, 16), [4, 4, 6, 8, 8, 10, 12, 16, 18, 25]),
      ((2, 20), (2, 25), [4, 4, 6, 8, 8, 10, 12, 16, 16, 18]),
      ((2, 25), (2, 4), [4, 6, 8, 8, 10, 12, 16, 16, 18, 20]),
      ((2, 25), (2, 8), [4, 4, 6, 8, 10, 12, 16, 16, 18, 20]),
      ((2, 25), (2, 12), [4, 4, 6, 8, 8, 10, 16, 16, 18, 20]),
      ((2, 25), (2, 16), [4, 4, 6, 8, 8, 10, 12, 16, 18, 20]),
      ((2, 25), (2, 20), [4, 4, 6, 8, 8, 10, 12, 16, 16, 18])]
    refine And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[701026243943442549, 835849540307757713], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[772430590920849797, 831042472029685649], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[399052053563480436], by decide +kernel⟩
      (And.intro ⟨[606430946223691936, 831610914975751072, 687528725133687680, 628668363257129072], by decide +kernel⟩
      (And.intro ⟨[701286840851216769, 759043160647642000], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[466609338421053600, 557206832852662149], by decide +kernel⟩
      (And.intro ⟨[758761685738104720], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[547673857342356384], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      True.intro))))))))))))))))))))))))))))))))
  exact fun b hb => readForall hc b hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem profile23 : ∀ b ∈ branches [3, 5, 25] [4, 6, 7, 5, 6], ∃ cs, verifyChunk [3, 5, 25] b cs = true := by
  have hc : certForall (fun b => ∃ cs, verifyChunk [3, 5, 25] b cs = true) (branches [3, 5, 25] [4, 6, 7, 5, 6]) := by
    change certForall _ [((2, 4), (2, 4), [4, 4, 6, 10, 12, 16, 16, 18, 20, 25]),
      ((2, 4), (2, 12), [4, 4, 4, 6, 10, 16, 16, 18, 20, 25]),
      ((2, 4), (2, 16), [4, 4, 4, 6, 10, 12, 16, 18, 20, 25]),
      ((2, 4), (2, 20), [4, 4, 4, 6, 10, 12, 16, 16, 18, 25]),
      ((2, 4), (2, 25), [4, 4, 4, 6, 10, 12, 16, 16, 18, 20]),
      ((2, 12), (2, 4), [4, 4, 4, 6, 10, 16, 16, 18, 20, 25]),
      ((2, 12), (2, 16), [4, 4, 4, 4, 6, 10, 16, 18, 20, 25]),
      ((2, 12), (2, 20), [4, 4, 4, 4, 6, 10, 16, 16, 18, 25]),
      ((2, 12), (2, 25), [4, 4, 4, 4, 6, 10, 16, 16, 18, 20]),
      ((2, 16), (2, 4), [4, 4, 4, 6, 10, 12, 16, 18, 20, 25]),
      ((2, 16), (2, 12), [4, 4, 4, 4, 6, 10, 16, 18, 20, 25]),
      ((2, 16), (2, 16), [4, 4, 4, 4, 6, 10, 12, 18, 20, 25]),
      ((2, 16), (2, 20), [4, 4, 4, 4, 6, 10, 12, 16, 18, 25]),
      ((2, 16), (2, 25), [4, 4, 4, 4, 6, 10, 12, 16, 18, 20]),
      ((2, 20), (2, 4), [4, 4, 4, 6, 10, 12, 16, 16, 18, 25]),
      ((2, 20), (2, 12), [4, 4, 4, 4, 6, 10, 16, 16, 18, 25]),
      ((2, 20), (2, 16), [4, 4, 4, 4, 6, 10, 12, 16, 18, 25]),
      ((2, 20), (2, 25), [4, 4, 4, 4, 6, 10, 12, 16, 16, 18]),
      ((2, 25), (2, 4), [4, 4, 4, 6, 10, 12, 16, 16, 18, 20]),
      ((2, 25), (2, 12), [4, 4, 4, 4, 6, 10, 16, 16, 18, 20]),
      ((2, 25), (2, 16), [4, 4, 4, 4, 6, 10, 12, 16, 18, 20]),
      ((2, 25), (2, 20), [4, 4, 4, 4, 6, 10, 12, 16, 16, 18])]
    refine And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      True.intro)))))))))))))))))))))
  exact fun b hb => readForall hc b hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem profile24 : ∀ b ∈ branches [3, 5, 25] [4, 7, 7, 5, 5], ∃ cs, verifyChunk [3, 5, 25] b cs = true := by
  have hc : certForall (fun b => ∃ cs, verifyChunk [3, 5, 25] b cs = true) (branches [3, 5, 25] [4, 7, 7, 5, 5]) := by
    change certForall _ [((2, 4), (2, 4), [2, 2, 4, 4, 6, 10, 12, 18, 20, 25]),
      ((2, 4), (2, 12), [2, 2, 4, 4, 4, 6, 10, 18, 20, 25]),
      ((2, 4), (2, 20), [2, 2, 4, 4, 4, 6, 10, 12, 18, 25]),
      ((2, 4), (2, 25), [2, 2, 4, 4, 4, 6, 10, 12, 18, 20]),
      ((2, 12), (2, 4), [2, 2, 4, 4, 4, 6, 10, 18, 20, 25]),
      ((2, 12), (2, 20), [2, 2, 4, 4, 4, 4, 6, 10, 18, 25]),
      ((2, 12), (2, 25), [2, 2, 4, 4, 4, 4, 6, 10, 18, 20]),
      ((2, 20), (2, 4), [2, 2, 4, 4, 4, 6, 10, 12, 18, 25]),
      ((2, 20), (2, 12), [2, 2, 4, 4, 4, 4, 6, 10, 18, 25]),
      ((2, 20), (2, 25), [2, 2, 4, 4, 4, 4, 6, 10, 12, 18]),
      ((2, 25), (2, 4), [2, 2, 4, 4, 4, 6, 10, 12, 18, 20]),
      ((2, 25), (2, 12), [2, 2, 4, 4, 4, 4, 6, 10, 18, 20]),
      ((2, 25), (2, 20), [2, 2, 4, 4, 4, 4, 6, 10, 12, 18])]
    refine And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      True.intro))))))))))))
  exact fun b hb => readForall hc b hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem profile25 : ∀ b ∈ branches [3, 5, 25] [6, 5, 5, 5, 7], ∃ cs, verifyChunk [3, 5, 25] b cs = true := by
  have hc : certForall (fun b => ∃ cs, verifyChunk [3, 5, 25] b cs = true) (branches [3, 5, 25] [6, 5, 5, 5, 7]) := by
    change certForall _ [((1, 6), (1, 10), [1, 1, 12, 16, 16, 16, 16, 18, 20, 25]),
      ((1, 6), (1, 12), [1, 1, 10, 16, 16, 16, 16, 18, 20, 25]),
      ((1, 6), (1, 16), [1, 1, 10, 12, 16, 16, 16, 18, 20, 25]),
      ((1, 6), (1, 18), [1, 1, 10, 12, 16, 16, 16, 16, 20, 25]),
      ((1, 6), (1, 20), [1, 1, 10, 12, 16, 16, 16, 16, 18, 25]),
      ((1, 10), (1, 6), [1, 1, 12, 16, 16, 16, 16, 18, 20, 25]),
      ((1, 10), (1, 12), [1, 1, 6, 16, 16, 16, 16, 18, 20, 25]),
      ((1, 10), (1, 16), [1, 1, 6, 12, 16, 16, 16, 18, 20, 25]),
      ((1, 10), (1, 18), [1, 1, 6, 12, 16, 16, 16, 16, 20, 25]),
      ((1, 10), (1, 20), [1, 1, 6, 12, 16, 16, 16, 16, 18, 25]),
      ((1, 12), (1, 6), [1, 1, 10, 16, 16, 16, 16, 18, 20, 25]),
      ((1, 12), (1, 10), [1, 1, 6, 16, 16, 16, 16, 18, 20, 25]),
      ((1, 12), (1, 16), [1, 1, 6, 10, 16, 16, 16, 18, 20, 25]),
      ((1, 12), (1, 18), [1, 1, 6, 10, 16, 16, 16, 16, 20, 25]),
      ((1, 12), (1, 20), [1, 1, 6, 10, 16, 16, 16, 16, 18, 25]),
      ((1, 16), (1, 6), [1, 1, 10, 12, 16, 16, 16, 18, 20, 25]),
      ((1, 16), (1, 10), [1, 1, 6, 12, 16, 16, 16, 18, 20, 25]),
      ((1, 16), (1, 12), [1, 1, 6, 10, 16, 16, 16, 18, 20, 25]),
      ((1, 16), (1, 16), [1, 1, 6, 10, 12, 16, 16, 18, 20, 25]),
      ((1, 16), (1, 18), [1, 1, 6, 10, 12, 16, 16, 16, 20, 25]),
      ((1, 16), (1, 20), [1, 1, 6, 10, 12, 16, 16, 16, 18, 25]),
      ((1, 18), (1, 6), [1, 1, 10, 12, 16, 16, 16, 16, 20, 25]),
      ((1, 18), (1, 10), [1, 1, 6, 12, 16, 16, 16, 16, 20, 25]),
      ((1, 18), (1, 12), [1, 1, 6, 10, 16, 16, 16, 16, 20, 25]),
      ((1, 18), (1, 16), [1, 1, 6, 10, 12, 16, 16, 16, 20, 25]),
      ((1, 18), (1, 20), [1, 1, 6, 10, 12, 16, 16, 16, 16, 25]),
      ((1, 20), (1, 6), [1, 1, 10, 12, 16, 16, 16, 16, 18, 25]),
      ((1, 20), (1, 10), [1, 1, 6, 12, 16, 16, 16, 16, 18, 25]),
      ((1, 20), (1, 12), [1, 1, 6, 10, 16, 16, 16, 16, 18, 25]),
      ((1, 20), (1, 16), [1, 1, 6, 10, 12, 16, 16, 16, 18, 25]),
      ((1, 20), (1, 18), [1, 1, 6, 10, 12, 16, 16, 16, 16, 25])]
    refine And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      True.intro))))))))))))))))))))))))))))))
  exact fun b hb => readForall hc b hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem profile26 : ∀ b ∈ branches [3, 5, 25] [6, 5, 5, 6, 6], ∃ cs, verifyChunk [3, 5, 25] b cs = true := by
  have hc : certForall (fun b => ∃ cs, verifyChunk [3, 5, 25] b cs = true) (branches [3, 5, 25] [6, 5, 5, 6, 6]) := by
    change certForall _ [((1, 6), (1, 8), [1, 1, 8, 10, 12, 16, 16, 18, 20, 25]),
      ((1, 6), (1, 10), [1, 1, 8, 8, 12, 16, 16, 18, 20, 25]),
      ((1, 6), (1, 12), [1, 1, 8, 8, 10, 16, 16, 18, 20, 25]),
      ((1, 6), (1, 16), [1, 1, 8, 8, 10, 12, 16, 18, 20, 25]),
      ((1, 6), (1, 18), [1, 1, 8, 8, 10, 12, 16, 16, 20, 25]),
      ((1, 6), (1, 20), [1, 1, 8, 8, 10, 12, 16, 16, 18, 25]),
      ((1, 8), (1, 6), [1, 1, 8, 10, 12, 16, 16, 18, 20, 25]),
      ((1, 8), (1, 8), [1, 1, 6, 10, 12, 16, 16, 18, 20, 25]),
      ((1, 8), (1, 10), [1, 1, 6, 8, 12, 16, 16, 18, 20, 25]),
      ((1, 8), (1, 12), [1, 1, 6, 8, 10, 16, 16, 18, 20, 25]),
      ((1, 8), (1, 16), [1, 1, 6, 8, 10, 12, 16, 18, 20, 25]),
      ((1, 8), (1, 18), [1, 1, 6, 8, 10, 12, 16, 16, 20, 25]),
      ((1, 8), (1, 20), [1, 1, 6, 8, 10, 12, 16, 16, 18, 25]),
      ((1, 10), (1, 6), [1, 1, 8, 8, 12, 16, 16, 18, 20, 25]),
      ((1, 10), (1, 8), [1, 1, 6, 8, 12, 16, 16, 18, 20, 25]),
      ((1, 10), (1, 12), [1, 1, 6, 8, 8, 16, 16, 18, 20, 25]),
      ((1, 10), (1, 16), [1, 1, 6, 8, 8, 12, 16, 18, 20, 25]),
      ((1, 10), (1, 18), [1, 1, 6, 8, 8, 12, 16, 16, 20, 25]),
      ((1, 10), (1, 20), [1, 1, 6, 8, 8, 12, 16, 16, 18, 25]),
      ((1, 12), (1, 6), [1, 1, 8, 8, 10, 16, 16, 18, 20, 25]),
      ((1, 12), (1, 8), [1, 1, 6, 8, 10, 16, 16, 18, 20, 25]),
      ((1, 12), (1, 10), [1, 1, 6, 8, 8, 16, 16, 18, 20, 25]),
      ((1, 12), (1, 16), [1, 1, 6, 8, 8, 10, 16, 18, 20, 25]),
      ((1, 12), (1, 18), [1, 1, 6, 8, 8, 10, 16, 16, 20, 25]),
      ((1, 12), (1, 20), [1, 1, 6, 8, 8, 10, 16, 16, 18, 25]),
      ((1, 16), (1, 6), [1, 1, 8, 8, 10, 12, 16, 18, 20, 25]),
      ((1, 16), (1, 8), [1, 1, 6, 8, 10, 12, 16, 18, 20, 25]),
      ((1, 16), (1, 10), [1, 1, 6, 8, 8, 12, 16, 18, 20, 25]),
      ((1, 16), (1, 12), [1, 1, 6, 8, 8, 10, 16, 18, 20, 25]),
      ((1, 16), (1, 16), [1, 1, 6, 8, 8, 10, 12, 18, 20, 25]),
      ((1, 16), (1, 18), [1, 1, 6, 8, 8, 10, 12, 16, 20, 25]),
      ((1, 16), (1, 20), [1, 1, 6, 8, 8, 10, 12, 16, 18, 25]),
      ((1, 18), (1, 6), [1, 1, 8, 8, 10, 12, 16, 16, 20, 25]),
      ((1, 18), (1, 8), [1, 1, 6, 8, 10, 12, 16, 16, 20, 25]),
      ((1, 18), (1, 10), [1, 1, 6, 8, 8, 12, 16, 16, 20, 25]),
      ((1, 18), (1, 12), [1, 1, 6, 8, 8, 10, 16, 16, 20, 25]),
      ((1, 18), (1, 16), [1, 1, 6, 8, 8, 10, 12, 16, 20, 25]),
      ((1, 18), (1, 20), [1, 1, 6, 8, 8, 10, 12, 16, 16, 25]),
      ((1, 20), (1, 6), [1, 1, 8, 8, 10, 12, 16, 16, 18, 25]),
      ((1, 20), (1, 8), [1, 1, 6, 8, 10, 12, 16, 16, 18, 25]),
      ((1, 20), (1, 10), [1, 1, 6, 8, 8, 12, 16, 16, 18, 25]),
      ((1, 20), (1, 12), [1, 1, 6, 8, 8, 10, 16, 16, 18, 25]),
      ((1, 20), (1, 16), [1, 1, 6, 8, 8, 10, 12, 16, 18, 25]),
      ((1, 20), (1, 18), [1, 1, 6, 8, 8, 10, 12, 16, 16, 25])]
    refine And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      True.intro)))))))))))))))))))))))))))))))))))))))))))
  exact fun b hb => readForall hc b hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem profile27 : ∀ b ∈ branches [3, 5, 25] [6, 5, 6, 5, 6], ∃ cs, verifyChunk [3, 5, 25] b cs = true := by
  have hc : certForall (fun b => ∃ cs, verifyChunk [3, 5, 25] b cs = true) (branches [3, 5, 25] [6, 5, 6, 5, 6]) := by
    change certForall _ [((1, 4), (1, 4), [1, 1, 6, 10, 12, 16, 16, 18, 20, 25]),
      ((1, 4), (1, 6), [1, 1, 4, 10, 12, 16, 16, 18, 20, 25]),
      ((1, 4), (1, 10), [1, 1, 4, 6, 12, 16, 16, 18, 20, 25]),
      ((1, 4), (1, 12), [1, 1, 4, 6, 10, 16, 16, 18, 20, 25]),
      ((1, 4), (1, 16), [1, 1, 4, 6, 10, 12, 16, 18, 20, 25]),
      ((1, 4), (1, 18), [1, 1, 4, 6, 10, 12, 16, 16, 20, 25]),
      ((1, 4), (1, 20), [1, 1, 4, 6, 10, 12, 16, 16, 18, 25]),
      ((1, 6), (1, 4), [1, 1, 4, 10, 12, 16, 16, 18, 20, 25]),
      ((1, 6), (1, 10), [1, 1, 4, 4, 12, 16, 16, 18, 20, 25]),
      ((1, 6), (1, 12), [1, 1, 4, 4, 10, 16, 16, 18, 20, 25]),
      ((1, 6), (1, 16), [1, 1, 4, 4, 10, 12, 16, 18, 20, 25]),
      ((1, 6), (1, 18), [1, 1, 4, 4, 10, 12, 16, 16, 20, 25]),
      ((1, 6), (1, 20), [1, 1, 4, 4, 10, 12, 16, 16, 18, 25]),
      ((1, 10), (1, 4), [1, 1, 4, 6, 12, 16, 16, 18, 20, 25]),
      ((1, 10), (1, 6), [1, 1, 4, 4, 12, 16, 16, 18, 20, 25]),
      ((1, 10), (1, 12), [1, 1, 4, 4, 6, 16, 16, 18, 20, 25]),
      ((1, 10), (1, 16), [1, 1, 4, 4, 6, 12, 16, 18, 20, 25]),
      ((1, 10), (1, 18), [1, 1, 4, 4, 6, 12, 16, 16, 20, 25]),
      ((1, 10), (1, 20), [1, 1, 4, 4, 6, 12, 16, 16, 18, 25]),
      ((1, 12), (1, 4), [1, 1, 4, 6, 10, 16, 16, 18, 20, 25]),
      ((1, 12), (1, 6), [1, 1, 4, 4, 10, 16, 16, 18, 20, 25]),
      ((1, 12), (1, 10), [1, 1, 4, 4, 6, 16, 16, 18, 20, 25]),
      ((1, 12), (1, 16), [1, 1, 4, 4, 6, 10, 16, 18, 20, 25]),
      ((1, 12), (1, 18), [1, 1, 4, 4, 6, 10, 16, 16, 20, 25]),
      ((1, 12), (1, 20), [1, 1, 4, 4, 6, 10, 16, 16, 18, 25]),
      ((1, 16), (1, 4), [1, 1, 4, 6, 10, 12, 16, 18, 20, 25]),
      ((1, 16), (1, 6), [1, 1, 4, 4, 10, 12, 16, 18, 20, 25]),
      ((1, 16), (1, 10), [1, 1, 4, 4, 6, 12, 16, 18, 20, 25]),
      ((1, 16), (1, 12), [1, 1, 4, 4, 6, 10, 16, 18, 20, 25]),
      ((1, 16), (1, 16), [1, 1, 4, 4, 6, 10, 12, 18, 20, 25]),
      ((1, 16), (1, 18), [1, 1, 4, 4, 6, 10, 12, 16, 20, 25]),
      ((1, 16), (1, 20), [1, 1, 4, 4, 6, 10, 12, 16, 18, 25]),
      ((1, 18), (1, 4), [1, 1, 4, 6, 10, 12, 16, 16, 20, 25]),
      ((1, 18), (1, 6), [1, 1, 4, 4, 10, 12, 16, 16, 20, 25]),
      ((1, 18), (1, 10), [1, 1, 4, 4, 6, 12, 16, 16, 20, 25]),
      ((1, 18), (1, 12), [1, 1, 4, 4, 6, 10, 16, 16, 20, 25]),
      ((1, 18), (1, 16), [1, 1, 4, 4, 6, 10, 12, 16, 20, 25]),
      ((1, 18), (1, 20), [1, 1, 4, 4, 6, 10, 12, 16, 16, 25]),
      ((1, 20), (1, 4), [1, 1, 4, 6, 10, 12, 16, 16, 18, 25]),
      ((1, 20), (1, 6), [1, 1, 4, 4, 10, 12, 16, 16, 18, 25]),
      ((1, 20), (1, 10), [1, 1, 4, 4, 6, 12, 16, 16, 18, 25]),
      ((1, 20), (1, 12), [1, 1, 4, 4, 6, 10, 16, 16, 18, 25]),
      ((1, 20), (1, 16), [1, 1, 4, 4, 6, 10, 12, 16, 18, 25]),
      ((1, 20), (1, 18), [1, 1, 4, 4, 6, 10, 12, 16, 16, 25])]
    refine And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      True.intro)))))))))))))))))))))))))))))))))))))))))))
  exact fun b hb => readForall hc b hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem profile28 : ∀ b ∈ branches [3, 5, 25] [6, 5, 7, 5, 5], ∃ cs, verifyChunk [3, 5, 25] b cs = true := by
  have hc : certForall (fun b => ∃ cs, verifyChunk [3, 5, 25] b cs = true) (branches [3, 5, 25] [6, 5, 7, 5, 5]) := by
    change certForall _ [((1, 4), (1, 4), [1, 1, 4, 4, 6, 10, 12, 18, 20, 25]),
      ((1, 4), (1, 6), [1, 1, 4, 4, 4, 10, 12, 18, 20, 25]),
      ((1, 4), (1, 10), [1, 1, 4, 4, 4, 6, 12, 18, 20, 25]),
      ((1, 4), (1, 12), [1, 1, 4, 4, 4, 6, 10, 18, 20, 25]),
      ((1, 4), (1, 18), [1, 1, 4, 4, 4, 6, 10, 12, 20, 25]),
      ((1, 4), (1, 20), [1, 1, 4, 4, 4, 6, 10, 12, 18, 25]),
      ((1, 6), (1, 4), [1, 1, 4, 4, 4, 10, 12, 18, 20, 25]),
      ((1, 6), (1, 10), [1, 1, 4, 4, 4, 4, 12, 18, 20, 25]),
      ((1, 6), (1, 12), [1, 1, 4, 4, 4, 4, 10, 18, 20, 25]),
      ((1, 6), (1, 18), [1, 1, 4, 4, 4, 4, 10, 12, 20, 25]),
      ((1, 6), (1, 20), [1, 1, 4, 4, 4, 4, 10, 12, 18, 25]),
      ((1, 10), (1, 4), [1, 1, 4, 4, 4, 6, 12, 18, 20, 25]),
      ((1, 10), (1, 6), [1, 1, 4, 4, 4, 4, 12, 18, 20, 25]),
      ((1, 10), (1, 12), [1, 1, 4, 4, 4, 4, 6, 18, 20, 25]),
      ((1, 10), (1, 18), [1, 1, 4, 4, 4, 4, 6, 12, 20, 25]),
      ((1, 10), (1, 20), [1, 1, 4, 4, 4, 4, 6, 12, 18, 25]),
      ((1, 12), (1, 4), [1, 1, 4, 4, 4, 6, 10, 18, 20, 25]),
      ((1, 12), (1, 6), [1, 1, 4, 4, 4, 4, 10, 18, 20, 25]),
      ((1, 12), (1, 10), [1, 1, 4, 4, 4, 4, 6, 18, 20, 25]),
      ((1, 12), (1, 18), [1, 1, 4, 4, 4, 4, 6, 10, 20, 25]),
      ((1, 12), (1, 20), [1, 1, 4, 4, 4, 4, 6, 10, 18, 25]),
      ((1, 18), (1, 4), [1, 1, 4, 4, 4, 6, 10, 12, 20, 25]),
      ((1, 18), (1, 6), [1, 1, 4, 4, 4, 4, 10, 12, 20, 25]),
      ((1, 18), (1, 10), [1, 1, 4, 4, 4, 4, 6, 12, 20, 25]),
      ((1, 18), (1, 12), [1, 1, 4, 4, 4, 4, 6, 10, 20, 25]),
      ((1, 18), (1, 20), [1, 1, 4, 4, 4, 4, 6, 10, 12, 25]),
      ((1, 20), (1, 4), [1, 1, 4, 4, 4, 6, 10, 12, 18, 25]),
      ((1, 20), (1, 6), [1, 1, 4, 4, 4, 4, 10, 12, 18, 25]),
      ((1, 20), (1, 10), [1, 1, 4, 4, 4, 4, 6, 12, 18, 25]),
      ((1, 20), (1, 12), [1, 1, 4, 4, 4, 4, 6, 10, 18, 25]),
      ((1, 20), (1, 18), [1, 1, 4, 4, 4, 4, 6, 10, 12, 25])]
    refine And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      True.intro))))))))))))))))))))))))))))))
  exact fun b hb => readForall hc b hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem profile29 : ∀ b ∈ branches [3, 5, 25] [6, 6, 6, 5, 5], ∃ cs, verifyChunk [3, 5, 25] b cs = true := by
  have hc : certForall (fun b => ∃ cs, verifyChunk [3, 5, 25] b cs = true) (branches [3, 5, 25] [6, 6, 6, 5, 5]) := by
    change certForall _ [((1, 2), (1, 2), [1, 1, 4, 4, 6, 10, 12, 18, 20, 25]),
      ((1, 2), (1, 4), [1, 1, 2, 4, 6, 10, 12, 18, 20, 25]),
      ((1, 2), (1, 6), [1, 1, 2, 4, 4, 10, 12, 18, 20, 25]),
      ((1, 2), (1, 10), [1, 1, 2, 4, 4, 6, 12, 18, 20, 25]),
      ((1, 2), (1, 12), [1, 1, 2, 4, 4, 6, 10, 18, 20, 25]),
      ((1, 2), (1, 18), [1, 1, 2, 4, 4, 6, 10, 12, 20, 25]),
      ((1, 2), (1, 20), [1, 1, 2, 4, 4, 6, 10, 12, 18, 25]),
      ((1, 4), (1, 2), [1, 1, 2, 4, 6, 10, 12, 18, 20, 25]),
      ((1, 4), (1, 4), [1, 1, 2, 2, 6, 10, 12, 18, 20, 25]),
      ((1, 4), (1, 6), [1, 1, 2, 2, 4, 10, 12, 18, 20, 25]),
      ((1, 4), (1, 10), [1, 1, 2, 2, 4, 6, 12, 18, 20, 25]),
      ((1, 4), (1, 12), [1, 1, 2, 2, 4, 6, 10, 18, 20, 25]),
      ((1, 4), (1, 18), [1, 1, 2, 2, 4, 6, 10, 12, 20, 25]),
      ((1, 4), (1, 20), [1, 1, 2, 2, 4, 6, 10, 12, 18, 25]),
      ((1, 6), (1, 2), [1, 1, 2, 4, 4, 10, 12, 18, 20, 25]),
      ((1, 6), (1, 4), [1, 1, 2, 2, 4, 10, 12, 18, 20, 25]),
      ((1, 6), (1, 10), [1, 1, 2, 2, 4, 4, 12, 18, 20, 25]),
      ((1, 6), (1, 12), [1, 1, 2, 2, 4, 4, 10, 18, 20, 25]),
      ((1, 6), (1, 18), [1, 1, 2, 2, 4, 4, 10, 12, 20, 25]),
      ((1, 6), (1, 20), [1, 1, 2, 2, 4, 4, 10, 12, 18, 25]),
      ((1, 10), (1, 2), [1, 1, 2, 4, 4, 6, 12, 18, 20, 25]),
      ((1, 10), (1, 4), [1, 1, 2, 2, 4, 6, 12, 18, 20, 25]),
      ((1, 10), (1, 6), [1, 1, 2, 2, 4, 4, 12, 18, 20, 25]),
      ((1, 10), (1, 12), [1, 1, 2, 2, 4, 4, 6, 18, 20, 25]),
      ((1, 10), (1, 18), [1, 1, 2, 2, 4, 4, 6, 12, 20, 25]),
      ((1, 10), (1, 20), [1, 1, 2, 2, 4, 4, 6, 12, 18, 25]),
      ((1, 12), (1, 2), [1, 1, 2, 4, 4, 6, 10, 18, 20, 25]),
      ((1, 12), (1, 4), [1, 1, 2, 2, 4, 6, 10, 18, 20, 25]),
      ((1, 12), (1, 6), [1, 1, 2, 2, 4, 4, 10, 18, 20, 25]),
      ((1, 12), (1, 10), [1, 1, 2, 2, 4, 4, 6, 18, 20, 25]),
      ((1, 12), (1, 18), [1, 1, 2, 2, 4, 4, 6, 10, 20, 25]),
      ((1, 12), (1, 20), [1, 1, 2, 2, 4, 4, 6, 10, 18, 25]),
      ((1, 18), (1, 2), [1, 1, 2, 4, 4, 6, 10, 12, 20, 25]),
      ((1, 18), (1, 4), [1, 1, 2, 2, 4, 6, 10, 12, 20, 25]),
      ((1, 18), (1, 6), [1, 1, 2, 2, 4, 4, 10, 12, 20, 25]),
      ((1, 18), (1, 10), [1, 1, 2, 2, 4, 4, 6, 12, 20, 25]),
      ((1, 18), (1, 12), [1, 1, 2, 2, 4, 4, 6, 10, 20, 25]),
      ((1, 18), (1, 20), [1, 1, 2, 2, 4, 4, 6, 10, 12, 25]),
      ((1, 20), (1, 2), [1, 1, 2, 4, 4, 6, 10, 12, 18, 25]),
      ((1, 20), (1, 4), [1, 1, 2, 2, 4, 6, 10, 12, 18, 25]),
      ((1, 20), (1, 6), [1, 1, 2, 2, 4, 4, 10, 12, 18, 25]),
      ((1, 20), (1, 10), [1, 1, 2, 2, 4, 4, 6, 12, 18, 25]),
      ((1, 20), (1, 12), [1, 1, 2, 2, 4, 4, 6, 10, 18, 25]),
      ((1, 20), (1, 18), [1, 1, 2, 2, 4, 4, 6, 10, 12, 25])]
    refine And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      True.intro)))))))))))))))))))))))))))))))))))))))))))
  exact fun b hb => readForall hc b hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem profile30 : ∀ b ∈ branches [3, 5, 25] [7, 5, 5, 5, 6], ∃ cs, verifyChunk [3, 5, 25] b cs = true := by
  have hc : certForall (fun b => ∃ cs, verifyChunk [3, 5, 25] b cs = true) (branches [3, 5, 25] [7, 5, 5, 5, 6]) := by
    change certForall _ [((1, 6), (1, 10), [1, 1, 1, 1, 12, 16, 16, 18, 20, 25]),
      ((1, 6), (1, 12), [1, 1, 1, 1, 10, 16, 16, 18, 20, 25]),
      ((1, 6), (1, 16), [1, 1, 1, 1, 10, 12, 16, 18, 20, 25]),
      ((1, 6), (1, 18), [1, 1, 1, 1, 10, 12, 16, 16, 20, 25]),
      ((1, 6), (1, 20), [1, 1, 1, 1, 10, 12, 16, 16, 18, 25]),
      ((1, 10), (1, 6), [1, 1, 1, 1, 12, 16, 16, 18, 20, 25]),
      ((1, 10), (1, 12), [1, 1, 1, 1, 6, 16, 16, 18, 20, 25]),
      ((1, 10), (1, 16), [1, 1, 1, 1, 6, 12, 16, 18, 20, 25]),
      ((1, 10), (1, 18), [1, 1, 1, 1, 6, 12, 16, 16, 20, 25]),
      ((1, 10), (1, 20), [1, 1, 1, 1, 6, 12, 16, 16, 18, 25]),
      ((1, 12), (1, 6), [1, 1, 1, 1, 10, 16, 16, 18, 20, 25]),
      ((1, 12), (1, 10), [1, 1, 1, 1, 6, 16, 16, 18, 20, 25]),
      ((1, 12), (1, 16), [1, 1, 1, 1, 6, 10, 16, 18, 20, 25]),
      ((1, 12), (1, 18), [1, 1, 1, 1, 6, 10, 16, 16, 20, 25]),
      ((1, 12), (1, 20), [1, 1, 1, 1, 6, 10, 16, 16, 18, 25]),
      ((1, 16), (1, 6), [1, 1, 1, 1, 10, 12, 16, 18, 20, 25]),
      ((1, 16), (1, 10), [1, 1, 1, 1, 6, 12, 16, 18, 20, 25]),
      ((1, 16), (1, 12), [1, 1, 1, 1, 6, 10, 16, 18, 20, 25]),
      ((1, 16), (1, 16), [1, 1, 1, 1, 6, 10, 12, 18, 20, 25]),
      ((1, 16), (1, 18), [1, 1, 1, 1, 6, 10, 12, 16, 20, 25]),
      ((1, 16), (1, 20), [1, 1, 1, 1, 6, 10, 12, 16, 18, 25]),
      ((1, 18), (1, 6), [1, 1, 1, 1, 10, 12, 16, 16, 20, 25]),
      ((1, 18), (1, 10), [1, 1, 1, 1, 6, 12, 16, 16, 20, 25]),
      ((1, 18), (1, 12), [1, 1, 1, 1, 6, 10, 16, 16, 20, 25]),
      ((1, 18), (1, 16), [1, 1, 1, 1, 6, 10, 12, 16, 20, 25]),
      ((1, 18), (1, 20), [1, 1, 1, 1, 6, 10, 12, 16, 16, 25]),
      ((1, 20), (1, 6), [1, 1, 1, 1, 10, 12, 16, 16, 18, 25]),
      ((1, 20), (1, 10), [1, 1, 1, 1, 6, 12, 16, 16, 18, 25]),
      ((1, 20), (1, 12), [1, 1, 1, 1, 6, 10, 16, 16, 18, 25]),
      ((1, 20), (1, 16), [1, 1, 1, 1, 6, 10, 12, 16, 18, 25]),
      ((1, 20), (1, 18), [1, 1, 1, 1, 6, 10, 12, 16, 16, 25])]
    refine And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      True.intro))))))))))))))))))))))))))))))
  exact fun b hb => readForall hc b hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem profile31 : ∀ b ∈ branches [3, 5, 25] [7, 5, 6, 5, 5], ∃ cs, verifyChunk [3, 5, 25] b cs = true := by
  have hc : certForall (fun b => ∃ cs, verifyChunk [3, 5, 25] b cs = true) (branches [3, 5, 25] [7, 5, 6, 5, 5]) := by
    change certForall _ [((1, 4), (1, 4), [1, 1, 1, 1, 6, 10, 12, 18, 20, 25]),
      ((1, 4), (1, 6), [1, 1, 1, 1, 4, 10, 12, 18, 20, 25]),
      ((1, 4), (1, 10), [1, 1, 1, 1, 4, 6, 12, 18, 20, 25]),
      ((1, 4), (1, 12), [1, 1, 1, 1, 4, 6, 10, 18, 20, 25]),
      ((1, 4), (1, 18), [1, 1, 1, 1, 4, 6, 10, 12, 20, 25]),
      ((1, 4), (1, 20), [1, 1, 1, 1, 4, 6, 10, 12, 18, 25]),
      ((1, 6), (1, 4), [1, 1, 1, 1, 4, 10, 12, 18, 20, 25]),
      ((1, 6), (1, 10), [1, 1, 1, 1, 4, 4, 12, 18, 20, 25]),
      ((1, 6), (1, 12), [1, 1, 1, 1, 4, 4, 10, 18, 20, 25]),
      ((1, 6), (1, 18), [1, 1, 1, 1, 4, 4, 10, 12, 20, 25]),
      ((1, 6), (1, 20), [1, 1, 1, 1, 4, 4, 10, 12, 18, 25]),
      ((1, 10), (1, 4), [1, 1, 1, 1, 4, 6, 12, 18, 20, 25]),
      ((1, 10), (1, 6), [1, 1, 1, 1, 4, 4, 12, 18, 20, 25]),
      ((1, 10), (1, 12), [1, 1, 1, 1, 4, 4, 6, 18, 20, 25]),
      ((1, 10), (1, 18), [1, 1, 1, 1, 4, 4, 6, 12, 20, 25]),
      ((1, 10), (1, 20), [1, 1, 1, 1, 4, 4, 6, 12, 18, 25]),
      ((1, 12), (1, 4), [1, 1, 1, 1, 4, 6, 10, 18, 20, 25]),
      ((1, 12), (1, 6), [1, 1, 1, 1, 4, 4, 10, 18, 20, 25]),
      ((1, 12), (1, 10), [1, 1, 1, 1, 4, 4, 6, 18, 20, 25]),
      ((1, 12), (1, 18), [1, 1, 1, 1, 4, 4, 6, 10, 20, 25]),
      ((1, 12), (1, 20), [1, 1, 1, 1, 4, 4, 6, 10, 18, 25]),
      ((1, 18), (1, 4), [1, 1, 1, 1, 4, 6, 10, 12, 20, 25]),
      ((1, 18), (1, 6), [1, 1, 1, 1, 4, 4, 10, 12, 20, 25]),
      ((1, 18), (1, 10), [1, 1, 1, 1, 4, 4, 6, 12, 20, 25]),
      ((1, 18), (1, 12), [1, 1, 1, 1, 4, 4, 6, 10, 20, 25]),
      ((1, 18), (1, 20), [1, 1, 1, 1, 4, 4, 6, 10, 12, 25]),
      ((1, 20), (1, 4), [1, 1, 1, 1, 4, 6, 10, 12, 18, 25]),
      ((1, 20), (1, 6), [1, 1, 1, 1, 4, 4, 10, 12, 18, 25]),
      ((1, 20), (1, 10), [1, 1, 1, 1, 4, 4, 6, 12, 18, 25]),
      ((1, 20), (1, 12), [1, 1, 1, 1, 4, 4, 6, 10, 18, 25]),
      ((1, 20), (1, 18), [1, 1, 1, 1, 4, 4, 6, 10, 12, 25])]
    refine And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      True.intro))))))))))))))))))))))))))))))
  exact fun b hb => readForall hc b hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem profile32 : ∀ b ∈ branches [3, 5, 26] [6, 6, 5, 5, 6], ∃ cs, verifyChunk [3, 5, 26] b cs = true := by
  have hc : certForall (fun b => ∃ cs, verifyChunk [3, 5, 26] b cs = true) (branches [3, 5, 26] [6, 6, 5, 5, 6]) := by
    change certForall _ [((1, 2), (1, 2), [1, 2, 6, 9, 12, 16, 16, 17, 20, 26]),
      ((1, 2), (1, 6), [1, 2, 2, 9, 12, 16, 16, 17, 20, 26]),
      ((1, 2), (1, 12), [1, 2, 2, 6, 9, 16, 16, 17, 20, 26]),
      ((1, 2), (1, 16), [1, 2, 2, 6, 9, 12, 16, 17, 20, 26]),
      ((1, 2), (1, 20), [1, 2, 2, 6, 9, 12, 16, 16, 17, 26]),
      ((1, 2), (1, 26), [1, 2, 2, 6, 9, 12, 16, 16, 17, 20]),
      ((1, 6), (1, 2), [1, 2, 2, 9, 12, 16, 16, 17, 20, 26]),
      ((1, 6), (1, 12), [1, 2, 2, 2, 9, 16, 16, 17, 20, 26]),
      ((1, 6), (1, 16), [1, 2, 2, 2, 9, 12, 16, 17, 20, 26]),
      ((1, 6), (1, 20), [1, 2, 2, 2, 9, 12, 16, 16, 17, 26]),
      ((1, 6), (1, 26), [1, 2, 2, 2, 9, 12, 16, 16, 17, 20]),
      ((1, 12), (1, 2), [1, 2, 2, 6, 9, 16, 16, 17, 20, 26]),
      ((1, 12), (1, 6), [1, 2, 2, 2, 9, 16, 16, 17, 20, 26]),
      ((1, 12), (1, 16), [1, 2, 2, 2, 6, 9, 16, 17, 20, 26]),
      ((1, 12), (1, 20), [1, 2, 2, 2, 6, 9, 16, 16, 17, 26]),
      ((1, 12), (1, 26), [1, 2, 2, 2, 6, 9, 16, 16, 17, 20]),
      ((1, 16), (1, 2), [1, 2, 2, 6, 9, 12, 16, 17, 20, 26]),
      ((1, 16), (1, 6), [1, 2, 2, 2, 9, 12, 16, 17, 20, 26]),
      ((1, 16), (1, 12), [1, 2, 2, 2, 6, 9, 16, 17, 20, 26]),
      ((1, 16), (1, 16), [1, 2, 2, 2, 6, 9, 12, 17, 20, 26]),
      ((1, 16), (1, 20), [1, 2, 2, 2, 6, 9, 12, 16, 17, 26]),
      ((1, 16), (1, 26), [1, 2, 2, 2, 6, 9, 12, 16, 17, 20]),
      ((1, 20), (1, 2), [1, 2, 2, 6, 9, 12, 16, 16, 17, 26]),
      ((1, 20), (1, 6), [1, 2, 2, 2, 9, 12, 16, 16, 17, 26]),
      ((1, 20), (1, 12), [1, 2, 2, 2, 6, 9, 16, 16, 17, 26]),
      ((1, 20), (1, 16), [1, 2, 2, 2, 6, 9, 12, 16, 17, 26]),
      ((1, 20), (1, 26), [1, 2, 2, 2, 6, 9, 12, 16, 16, 17]),
      ((1, 26), (1, 2), [1, 2, 2, 6, 9, 12, 16, 16, 17, 20]),
      ((1, 26), (1, 6), [1, 2, 2, 2, 9, 12, 16, 16, 17, 20]),
      ((1, 26), (1, 12), [1, 2, 2, 2, 6, 9, 16, 16, 17, 20]),
      ((1, 26), (1, 16), [1, 2, 2, 2, 6, 9, 12, 16, 17, 20]),
      ((1, 26), (1, 20), [1, 2, 2, 2, 6, 9, 12, 16, 16, 17])]
    refine And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      True.intro)))))))))))))))))))))))))))))))
  exact fun b hb => readForall hc b hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem profile33 : ∀ b ∈ branches [3, 5, 26] [6, 6, 6, 5, 5], ∃ cs, verifyChunk [3, 5, 26] b cs = true := by
  have hc : certForall (fun b => ∃ cs, verifyChunk [3, 5, 26] b cs = true) (branches [3, 5, 26] [6, 6, 6, 5, 5]) := by
    change certForall _ [((1, 2), (1, 2), [1, 2, 4, 4, 6, 9, 12, 17, 20, 26]),
      ((1, 2), (1, 4), [1, 2, 2, 4, 6, 9, 12, 17, 20, 26]),
      ((1, 2), (1, 6), [1, 2, 2, 4, 4, 9, 12, 17, 20, 26]),
      ((1, 2), (1, 12), [1, 2, 2, 4, 4, 6, 9, 17, 20, 26]),
      ((1, 2), (1, 20), [1, 2, 2, 4, 4, 6, 9, 12, 17, 26]),
      ((1, 2), (1, 26), [1, 2, 2, 4, 4, 6, 9, 12, 17, 20]),
      ((1, 4), (1, 2), [1, 2, 2, 4, 6, 9, 12, 17, 20, 26]),
      ((1, 4), (1, 4), [1, 2, 2, 2, 6, 9, 12, 17, 20, 26]),
      ((1, 4), (1, 6), [1, 2, 2, 2, 4, 9, 12, 17, 20, 26]),
      ((1, 4), (1, 12), [1, 2, 2, 2, 4, 6, 9, 17, 20, 26]),
      ((1, 4), (1, 20), [1, 2, 2, 2, 4, 6, 9, 12, 17, 26]),
      ((1, 4), (1, 26), [1, 2, 2, 2, 4, 6, 9, 12, 17, 20]),
      ((1, 6), (1, 2), [1, 2, 2, 4, 4, 9, 12, 17, 20, 26]),
      ((1, 6), (1, 4), [1, 2, 2, 2, 4, 9, 12, 17, 20, 26]),
      ((1, 6), (1, 12), [1, 2, 2, 2, 4, 4, 9, 17, 20, 26]),
      ((1, 6), (1, 20), [1, 2, 2, 2, 4, 4, 9, 12, 17, 26]),
      ((1, 6), (1, 26), [1, 2, 2, 2, 4, 4, 9, 12, 17, 20]),
      ((1, 12), (1, 2), [1, 2, 2, 4, 4, 6, 9, 17, 20, 26]),
      ((1, 12), (1, 4), [1, 2, 2, 2, 4, 6, 9, 17, 20, 26]),
      ((1, 12), (1, 6), [1, 2, 2, 2, 4, 4, 9, 17, 20, 26]),
      ((1, 12), (1, 20), [1, 2, 2, 2, 4, 4, 6, 9, 17, 26]),
      ((1, 12), (1, 26), [1, 2, 2, 2, 4, 4, 6, 9, 17, 20]),
      ((1, 20), (1, 2), [1, 2, 2, 4, 4, 6, 9, 12, 17, 26]),
      ((1, 20), (1, 4), [1, 2, 2, 2, 4, 6, 9, 12, 17, 26]),
      ((1, 20), (1, 6), [1, 2, 2, 2, 4, 4, 9, 12, 17, 26]),
      ((1, 20), (1, 12), [1, 2, 2, 2, 4, 4, 6, 9, 17, 26]),
      ((1, 20), (1, 26), [1, 2, 2, 2, 4, 4, 6, 9, 12, 17]),
      ((1, 26), (1, 2), [1, 2, 2, 4, 4, 6, 9, 12, 17, 20]),
      ((1, 26), (1, 4), [1, 2, 2, 2, 4, 6, 9, 12, 17, 20]),
      ((1, 26), (1, 6), [1, 2, 2, 2, 4, 4, 9, 12, 17, 20]),
      ((1, 26), (1, 12), [1, 2, 2, 2, 4, 4, 6, 9, 17, 20]),
      ((1, 26), (1, 20), [1, 2, 2, 2, 4, 4, 6, 9, 12, 17])]
    refine And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      True.intro)))))))))))))))))))))))))))))))
  exact fun b hb => readForall hc b hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem profile34 : ∀ b ∈ branches [3, 5, 26] [6, 7, 5, 5, 5], ∃ cs, verifyChunk [3, 5, 26] b cs = true := by
  have hc : certForall (fun b => ∃ cs, verifyChunk [3, 5, 26] b cs = true) (branches [3, 5, 26] [6, 7, 5, 5, 5]) := by
    change certForall _ [((1, 2), (1, 2), [1, 2, 2, 2, 6, 9, 12, 17, 20, 26]),
      ((1, 2), (1, 6), [1, 2, 2, 2, 2, 9, 12, 17, 20, 26]),
      ((1, 2), (1, 12), [1, 2, 2, 2, 2, 6, 9, 17, 20, 26]),
      ((1, 2), (1, 20), [1, 2, 2, 2, 2, 6, 9, 12, 17, 26]),
      ((1, 2), (1, 26), [1, 2, 2, 2, 2, 6, 9, 12, 17, 20]),
      ((1, 6), (1, 2), [1, 2, 2, 2, 2, 9, 12, 17, 20, 26]),
      ((1, 6), (1, 12), [1, 2, 2, 2, 2, 2, 9, 17, 20, 26]),
      ((1, 6), (1, 20), [1, 2, 2, 2, 2, 2, 9, 12, 17, 26]),
      ((1, 6), (1, 26), [1, 2, 2, 2, 2, 2, 9, 12, 17, 20]),
      ((1, 12), (1, 2), [1, 2, 2, 2, 2, 6, 9, 17, 20, 26]),
      ((1, 12), (1, 6), [1, 2, 2, 2, 2, 2, 9, 17, 20, 26]),
      ((1, 12), (1, 20), [1, 2, 2, 2, 2, 2, 6, 9, 17, 26]),
      ((1, 12), (1, 26), [1, 2, 2, 2, 2, 2, 6, 9, 17, 20]),
      ((1, 20), (1, 2), [1, 2, 2, 2, 2, 6, 9, 12, 17, 26]),
      ((1, 20), (1, 6), [1, 2, 2, 2, 2, 2, 9, 12, 17, 26]),
      ((1, 20), (1, 12), [1, 2, 2, 2, 2, 2, 6, 9, 17, 26]),
      ((1, 20), (1, 26), [1, 2, 2, 2, 2, 2, 6, 9, 12, 17]),
      ((1, 26), (1, 2), [1, 2, 2, 2, 2, 6, 9, 12, 17, 20]),
      ((1, 26), (1, 6), [1, 2, 2, 2, 2, 2, 9, 12, 17, 20]),
      ((1, 26), (1, 12), [1, 2, 2, 2, 2, 2, 6, 9, 17, 20]),
      ((1, 26), (1, 20), [1, 2, 2, 2, 2, 2, 6, 9, 12, 17])]
    refine And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      True.intro))))))))))))))))))))
  exact fun b hb => readForall hc b hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem profile35 : ∀ b ∈ branches [3, 5, 26] [7, 6, 5, 5, 5], ∃ cs, verifyChunk [3, 5, 26] b cs = true := by
  have hc : certForall (fun b => ∃ cs, verifyChunk [3, 5, 26] b cs = true) (branches [3, 5, 26] [7, 6, 5, 5, 5]) := by
    change certForall _ [((1, 2), (1, 2), [1, 1, 1, 2, 6, 9, 12, 17, 20, 26]),
      ((1, 2), (1, 6), [1, 1, 1, 2, 2, 9, 12, 17, 20, 26]),
      ((1, 2), (1, 12), [1, 1, 1, 2, 2, 6, 9, 17, 20, 26]),
      ((1, 2), (1, 20), [1, 1, 1, 2, 2, 6, 9, 12, 17, 26]),
      ((1, 2), (1, 26), [1, 1, 1, 2, 2, 6, 9, 12, 17, 20]),
      ((1, 6), (1, 2), [1, 1, 1, 2, 2, 9, 12, 17, 20, 26]),
      ((1, 6), (1, 12), [1, 1, 1, 2, 2, 2, 9, 17, 20, 26]),
      ((1, 6), (1, 20), [1, 1, 1, 2, 2, 2, 9, 12, 17, 26]),
      ((1, 6), (1, 26), [1, 1, 1, 2, 2, 2, 9, 12, 17, 20]),
      ((1, 12), (1, 2), [1, 1, 1, 2, 2, 6, 9, 17, 20, 26]),
      ((1, 12), (1, 6), [1, 1, 1, 2, 2, 2, 9, 17, 20, 26]),
      ((1, 12), (1, 20), [1, 1, 1, 2, 2, 2, 6, 9, 17, 26]),
      ((1, 12), (1, 26), [1, 1, 1, 2, 2, 2, 6, 9, 17, 20]),
      ((1, 20), (1, 2), [1, 1, 1, 2, 2, 6, 9, 12, 17, 26]),
      ((1, 20), (1, 6), [1, 1, 1, 2, 2, 2, 9, 12, 17, 26]),
      ((1, 20), (1, 12), [1, 1, 1, 2, 2, 2, 6, 9, 17, 26]),
      ((1, 20), (1, 26), [1, 1, 1, 2, 2, 2, 6, 9, 12, 17]),
      ((1, 26), (1, 2), [1, 1, 1, 2, 2, 6, 9, 12, 17, 20]),
      ((1, 26), (1, 6), [1, 1, 1, 2, 2, 2, 9, 12, 17, 20]),
      ((1, 26), (1, 12), [1, 1, 1, 2, 2, 2, 6, 9, 17, 20]),
      ((1, 26), (1, 20), [1, 1, 1, 2, 2, 2, 6, 9, 12, 17])]
    refine And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      True.intro))))))))))))))))))))
  exact fun b hb => readForall hc b hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem profile36 : ∀ b ∈ branches [3, 12, 21] [6, 5, 6, 5, 6], ∃ cs, verifyChunk [3, 12, 21] b cs = true := by
  have hc : certForall (fun b => ∃ cs, verifyChunk [3, 12, 21] b cs = true) (branches [3, 12, 21] [6, 5, 6, 5, 6]) := by
    change certForall _ [((1, 4), (1, 4), [1, 4, 6, 9, 10, 16, 16, 18, 21, 24]),
      ((1, 4), (1, 6), [1, 4, 4, 9, 10, 16, 16, 18, 21, 24]),
      ((1, 4), (1, 10), [1, 4, 4, 6, 9, 16, 16, 18, 21, 24]),
      ((1, 4), (1, 16), [1, 4, 4, 6, 9, 10, 16, 18, 21, 24]),
      ((1, 4), (1, 18), [1, 4, 4, 6, 9, 10, 16, 16, 21, 24]),
      ((1, 4), (1, 24), [1, 4, 4, 6, 9, 10, 16, 16, 18, 21]),
      ((1, 6), (1, 4), [1, 4, 4, 9, 10, 16, 16, 18, 21, 24]),
      ((1, 6), (1, 10), [1, 4, 4, 4, 9, 16, 16, 18, 21, 24]),
      ((1, 6), (1, 16), [1, 4, 4, 4, 9, 10, 16, 18, 21, 24]),
      ((1, 6), (1, 18), [1, 4, 4, 4, 9, 10, 16, 16, 21, 24]),
      ((1, 6), (1, 24), [1, 4, 4, 4, 9, 10, 16, 16, 18, 21]),
      ((1, 10), (1, 4), [1, 4, 4, 6, 9, 16, 16, 18, 21, 24]),
      ((1, 10), (1, 6), [1, 4, 4, 4, 9, 16, 16, 18, 21, 24]),
      ((1, 10), (1, 16), [1, 4, 4, 4, 6, 9, 16, 18, 21, 24]),
      ((1, 10), (1, 18), [1, 4, 4, 4, 6, 9, 16, 16, 21, 24]),
      ((1, 10), (1, 24), [1, 4, 4, 4, 6, 9, 16, 16, 18, 21]),
      ((1, 16), (1, 4), [1, 4, 4, 6, 9, 10, 16, 18, 21, 24]),
      ((1, 16), (1, 6), [1, 4, 4, 4, 9, 10, 16, 18, 21, 24]),
      ((1, 16), (1, 10), [1, 4, 4, 4, 6, 9, 16, 18, 21, 24]),
      ((1, 16), (1, 16), [1, 4, 4, 4, 6, 9, 10, 18, 21, 24]),
      ((1, 16), (1, 18), [1, 4, 4, 4, 6, 9, 10, 16, 21, 24]),
      ((1, 16), (1, 24), [1, 4, 4, 4, 6, 9, 10, 16, 18, 21]),
      ((1, 18), (1, 4), [1, 4, 4, 6, 9, 10, 16, 16, 21, 24]),
      ((1, 18), (1, 6), [1, 4, 4, 4, 9, 10, 16, 16, 21, 24]),
      ((1, 18), (1, 10), [1, 4, 4, 4, 6, 9, 16, 16, 21, 24]),
      ((1, 18), (1, 16), [1, 4, 4, 4, 6, 9, 10, 16, 21, 24]),
      ((1, 18), (1, 24), [1, 4, 4, 4, 6, 9, 10, 16, 16, 21]),
      ((1, 24), (1, 4), [1, 4, 4, 6, 9, 10, 16, 16, 18, 21]),
      ((1, 24), (1, 6), [1, 4, 4, 4, 9, 10, 16, 16, 18, 21]),
      ((1, 24), (1, 10), [1, 4, 4, 4, 6, 9, 16, 16, 18, 21]),
      ((1, 24), (1, 16), [1, 4, 4, 4, 6, 9, 10, 16, 18, 21]),
      ((1, 24), (1, 18), [1, 4, 4, 4, 6, 9, 10, 16, 16, 21])]
    refine And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[678821691969407088], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[836132038036137872], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      True.intro)))))))))))))))))))))))))))))))
  exact fun b hb => readForall hc b hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem profile37 : ∀ b ∈ branches [3, 12, 21] [6, 5, 6, 6, 5], ∃ cs, verifyChunk [3, 12, 21] b cs = true := by
  have hc : certForall (fun b => ∃ cs, verifyChunk [3, 12, 21] b cs = true) (branches [3, 12, 21] [6, 5, 6, 6, 5]) := by
    change certForall _ [((1, 4), (1, 4), [1, 4, 6, 8, 8, 9, 10, 18, 21, 24]),
      ((1, 4), (1, 6), [1, 4, 4, 8, 8, 9, 10, 18, 21, 24]),
      ((1, 4), (1, 8), [1, 4, 4, 6, 8, 9, 10, 18, 21, 24]),
      ((1, 4), (1, 10), [1, 4, 4, 6, 8, 8, 9, 18, 21, 24]),
      ((1, 4), (1, 18), [1, 4, 4, 6, 8, 8, 9, 10, 21, 24]),
      ((1, 4), (1, 24), [1, 4, 4, 6, 8, 8, 9, 10, 18, 21]),
      ((1, 6), (1, 4), [1, 4, 4, 8, 8, 9, 10, 18, 21, 24]),
      ((1, 6), (1, 8), [1, 4, 4, 4, 8, 9, 10, 18, 21, 24]),
      ((1, 6), (1, 10), [1, 4, 4, 4, 8, 8, 9, 18, 21, 24]),
      ((1, 6), (1, 18), [1, 4, 4, 4, 8, 8, 9, 10, 21, 24]),
      ((1, 6), (1, 24), [1, 4, 4, 4, 8, 8, 9, 10, 18, 21]),
      ((1, 8), (1, 4), [1, 4, 4, 6, 8, 9, 10, 18, 21, 24]),
      ((1, 8), (1, 6), [1, 4, 4, 4, 8, 9, 10, 18, 21, 24]),
      ((1, 8), (1, 8), [1, 4, 4, 4, 6, 9, 10, 18, 21, 24]),
      ((1, 8), (1, 10), [1, 4, 4, 4, 6, 8, 9, 18, 21, 24]),
      ((1, 8), (1, 18), [1, 4, 4, 4, 6, 8, 9, 10, 21, 24]),
      ((1, 8), (1, 24), [1, 4, 4, 4, 6, 8, 9, 10, 18, 21]),
      ((1, 10), (1, 4), [1, 4, 4, 6, 8, 8, 9, 18, 21, 24]),
      ((1, 10), (1, 6), [1, 4, 4, 4, 8, 8, 9, 18, 21, 24]),
      ((1, 10), (1, 8), [1, 4, 4, 4, 6, 8, 9, 18, 21, 24]),
      ((1, 10), (1, 18), [1, 4, 4, 4, 6, 8, 8, 9, 21, 24]),
      ((1, 10), (1, 24), [1, 4, 4, 4, 6, 8, 8, 9, 18, 21]),
      ((1, 18), (1, 4), [1, 4, 4, 6, 8, 8, 9, 10, 21, 24]),
      ((1, 18), (1, 6), [1, 4, 4, 4, 8, 8, 9, 10, 21, 24]),
      ((1, 18), (1, 8), [1, 4, 4, 4, 6, 8, 9, 10, 21, 24]),
      ((1, 18), (1, 10), [1, 4, 4, 4, 6, 8, 8, 9, 21, 24]),
      ((1, 18), (1, 24), [1, 4, 4, 4, 6, 8, 8, 9, 10, 21]),
      ((1, 24), (1, 4), [1, 4, 4, 6, 8, 8, 9, 10, 18, 21]),
      ((1, 24), (1, 6), [1, 4, 4, 4, 8, 8, 9, 10, 18, 21]),
      ((1, 24), (1, 8), [1, 4, 4, 4, 6, 8, 9, 10, 18, 21]),
      ((1, 24), (1, 10), [1, 4, 4, 4, 6, 8, 8, 9, 18, 21]),
      ((1, 24), (1, 18), [1, 4, 4, 4, 6, 8, 8, 9, 10, 21])]
    refine And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      True.intro)))))))))))))))))))))))))))))))
  exact fun b hb => readForall hc b hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem profile38 : ∀ b ∈ branches [3, 12, 21] [6, 5, 7, 5, 5], ∃ cs, verifyChunk [3, 12, 21] b cs = true := by
  have hc : certForall (fun b => ∃ cs, verifyChunk [3, 12, 21] b cs = true) (branches [3, 12, 21] [6, 5, 7, 5, 5]) := by
    change certForall _ [((1, 4), (1, 4), [1, 4, 4, 4, 6, 9, 10, 18, 21, 24]),
      ((1, 4), (1, 6), [1, 4, 4, 4, 4, 9, 10, 18, 21, 24]),
      ((1, 4), (1, 10), [1, 4, 4, 4, 4, 6, 9, 18, 21, 24]),
      ((1, 4), (1, 18), [1, 4, 4, 4, 4, 6, 9, 10, 21, 24]),
      ((1, 4), (1, 24), [1, 4, 4, 4, 4, 6, 9, 10, 18, 21]),
      ((1, 6), (1, 4), [1, 4, 4, 4, 4, 9, 10, 18, 21, 24]),
      ((1, 6), (1, 10), [1, 4, 4, 4, 4, 4, 9, 18, 21, 24]),
      ((1, 6), (1, 18), [1, 4, 4, 4, 4, 4, 9, 10, 21, 24]),
      ((1, 6), (1, 24), [1, 4, 4, 4, 4, 4, 9, 10, 18, 21]),
      ((1, 10), (1, 4), [1, 4, 4, 4, 4, 6, 9, 18, 21, 24]),
      ((1, 10), (1, 6), [1, 4, 4, 4, 4, 4, 9, 18, 21, 24]),
      ((1, 10), (1, 18), [1, 4, 4, 4, 4, 4, 6, 9, 21, 24]),
      ((1, 10), (1, 24), [1, 4, 4, 4, 4, 4, 6, 9, 18, 21]),
      ((1, 18), (1, 4), [1, 4, 4, 4, 4, 6, 9, 10, 21, 24]),
      ((1, 18), (1, 6), [1, 4, 4, 4, 4, 4, 9, 10, 21, 24]),
      ((1, 18), (1, 10), [1, 4, 4, 4, 4, 4, 6, 9, 21, 24]),
      ((1, 18), (1, 24), [1, 4, 4, 4, 4, 4, 6, 9, 10, 21]),
      ((1, 24), (1, 4), [1, 4, 4, 4, 4, 6, 9, 10, 18, 21]),
      ((1, 24), (1, 6), [1, 4, 4, 4, 4, 4, 9, 10, 18, 21]),
      ((1, 24), (1, 10), [1, 4, 4, 4, 4, 4, 6, 9, 18, 21]),
      ((1, 24), (1, 18), [1, 4, 4, 4, 4, 4, 6, 9, 10, 21])]
    refine And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      True.intro))))))))))))))))))))
  exact fun b hb => readForall hc b hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem profile39 : ∀ b ∈ branches [3, 13, 22] [6, 6, 6, 5, 5], ∃ cs, verifyChunk [3, 13, 22] b cs = true := by
  have hc : certForall (fun b => ∃ cs, verifyChunk [3, 13, 22] b cs = true) (branches [3, 13, 22] [6, 6, 6, 5, 5]) := by
    change certForall _ [((1, 2), (1, 2), [1, 2, 4, 4, 4, 10, 13, 17, 22, 24]),
      ((1, 2), (1, 4), [1, 2, 2, 4, 4, 10, 13, 17, 22, 24]),
      ((1, 2), (1, 10), [1, 2, 2, 4, 4, 4, 13, 17, 22, 24]),
      ((1, 2), (1, 22), [1, 2, 2, 4, 4, 4, 10, 13, 17, 24]),
      ((1, 2), (1, 24), [1, 2, 2, 4, 4, 4, 10, 13, 17, 22]),
      ((1, 4), (1, 2), [1, 2, 2, 4, 4, 10, 13, 17, 22, 24]),
      ((1, 4), (1, 4), [1, 2, 2, 2, 4, 10, 13, 17, 22, 24]),
      ((1, 4), (1, 10), [1, 2, 2, 2, 4, 4, 13, 17, 22, 24]),
      ((1, 4), (1, 22), [1, 2, 2, 2, 4, 4, 10, 13, 17, 24]),
      ((1, 4), (1, 24), [1, 2, 2, 2, 4, 4, 10, 13, 17, 22]),
      ((1, 10), (1, 2), [1, 2, 2, 4, 4, 4, 13, 17, 22, 24]),
      ((1, 10), (1, 4), [1, 2, 2, 2, 4, 4, 13, 17, 22, 24]),
      ((1, 10), (1, 22), [1, 2, 2, 2, 4, 4, 4, 13, 17, 24]),
      ((1, 10), (1, 24), [1, 2, 2, 2, 4, 4, 4, 13, 17, 22]),
      ((1, 22), (1, 2), [1, 2, 2, 4, 4, 4, 10, 13, 17, 24]),
      ((1, 22), (1, 4), [1, 2, 2, 2, 4, 4, 10, 13, 17, 24]),
      ((1, 22), (1, 10), [1, 2, 2, 2, 4, 4, 4, 13, 17, 24]),
      ((1, 22), (1, 24), [1, 2, 2, 2, 4, 4, 4, 10, 13, 17]),
      ((1, 24), (1, 2), [1, 2, 2, 4, 4, 4, 10, 13, 17, 22]),
      ((1, 24), (1, 4), [1, 2, 2, 2, 4, 4, 10, 13, 17, 22]),
      ((1, 24), (1, 10), [1, 2, 2, 2, 4, 4, 4, 13, 17, 22]),
      ((1, 24), (1, 22), [1, 2, 2, 2, 4, 4, 4, 10, 13, 17])]
    refine And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      True.intro)))))))))))))))))))))
  exact fun b hb => readForall hc b hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem profile40 : ∀ b ∈ branches [7] [5, 5, 5, 7, 7], ∃ cs, verifyChunk [7] b cs = true := by
  have hc : certForall (fun b => ∃ cs, verifyChunk [7] b cs = true) (branches [7] [5, 5, 5, 7, 7]) := by
    change certForall _ [((7, 8), (8, 16), [8, 9, 10, 12, 16, 16, 17, 18, 20, 24]),
      ((7, 8), (8, 17), [8, 9, 10, 12, 16, 16, 16, 18, 20, 24]),
      ((7, 8), (8, 18), [8, 9, 10, 12, 16, 16, 16, 17, 20, 24]),
      ((7, 8), (8, 20), [8, 9, 10, 12, 16, 16, 16, 17, 18, 24]),
      ((7, 16), (8, 16), [8, 8, 9, 10, 12, 16, 17, 18, 20, 24]),
      ((7, 16), (8, 17), [8, 8, 9, 10, 12, 16, 16, 18, 20, 24]),
      ((7, 16), (8, 18), [8, 8, 9, 10, 12, 16, 16, 17, 20, 24]),
      ((7, 16), (8, 20), [8, 8, 9, 10, 12, 16, 16, 17, 18, 24]),
      ((7, 24), (8, 16), [8, 8, 9, 10, 12, 16, 16, 17, 18, 20]),
      ((7, 24), (8, 17), [8, 8, 9, 10, 12, 16, 16, 16, 18, 20]),
      ((7, 24), (8, 18), [8, 8, 9, 10, 12, 16, 16, 16, 17, 20]),
      ((7, 24), (8, 20), [8, 8, 9, 10, 12, 16, 16, 16, 17, 18])]
    refine And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[403258578552519541, 407780874172660084, 407780872564275575, 407780874172660084, 529871862093064580, 745812577727490932, 393989832986233220, 413074054684375415, 408307527357463412, 601962303771315061, 413074056292759924, 413074056292759924, 476120112352033393, 677990253859412593, 412503332449122932, 471387745586739569, 817827298865035892, 484828171446487425, 678781958065994353, 677919867938708385, 822087845454264689, 475328262116702833, 484300276999354993, 474993937617628065, 606759488270612849, 821806301759191425, 469967253873064305, 412813467695130740, 412215187342961300, 483446089608493425, 412514327517932148, 412514327517932148, 484325569982826865, 475328262116702833, 475333768185842289, 469984575509469841, 392863920195012996, 600011786249812341, 672034256045193844, 392826399394147236, 599991999335479925, 527954123493521797, 406374594501966198, 816147382536739445, 527954123426412934, 744089719779335029, 771137495433447812, 745523358699141494, 404059224881527413, 407770974273632628, 399045310125144692, 817880005126625911, 404059224877333110, 673448172163938932, 530142357791226244, 745804820479712116, 821231317306292848, 469969444306385264, 821212771637508464, 474435664833378928, 474491529472866928, 483480037030066544, 478995056102640000, 483461345332394608, 474435381415750560, 677097656576088688, 677118328253692528, 677097364521655200, 605043288058607984, 605021370842712720, 485079826369583728, 485080925881215344, 485131649444944240, 474435664833378928, 470726947609491824, 475561573251226224, 470754508526819984, 485079826369583728, 485080925881215344, 485078653845736080, 830968739149625716, 686153096982198897, 408298731264899956, 475609732798446193, 606759488270612849, 542037771500952209, 403496270633335412, 831007221217737073, 840538815343343732, 829684578335095156, 474436760050039408, 478941459189037424, 830272747450341744, 821266501678373488, 479556979463494000, 474489330449742448, 471110458126572176, 686122448016841328, 605043288058607984, 541967677634681488, 474436760050039408, 478941459189037424, 471568074004740464, 476072627114850928, 470726947609491824, 475511876184685168, 471005197065755248, 466219022952270480, 471004905011321760, 474489330449742448, 478994029588740464, 483463544355519088, 474436480927312800, 483481063543966080, 408562828823693685, 399467599919298933, 403971199563446390, 411975442368055686, 412503345353656949, 401814022154582645, 412256986063120756, 403971199563446388, 412415302869424756, 412503345353673334, 412239393860291189, 406335003531311989, 412256986063120756, 530071844459555188, 469988075896248688, 478995129155656048, 478995129155656048, 478942086276036976, 474994216757066352, 469950765515348592, 469988002881804912, 465446946831211424, 469988075896248688, 465428474175756944, 483461345404459632, 474491529511508592, 483442580694571664, 478995056142326144, 821243412068415857, 474487131460041329, 605070642839533937, 542043269041789585, 401814030744386164, 816156118584113268, 829684578354932084, 677093121191295601, 406335003531311988, 830250826037922161, 817176320704424308, 401866588276095604, 605070642839533937, 686153097004124785, 469970071393384816, 483481136596982128, 469967258223319408, 469967258223319408, 474489330521807472, 483446098220226928, 483428506018519424, 474436772956674672, 469914481617083024, 475046782878579312, 483481136596982128, 483463544394160752, 475838358219238304, 483481063583652224, 474434561060338288, 821208365135280496, 821225824143784560, 830268349504493936, 821261004254456176, 821243420624796016, 821208158928747152, 483476747101895024, 821261004254456176, 605035595906398576, 541973175175584400, 677110644657863280, 605035595906398576, 686118050070993520, 474434561060338288, 485127242942716272, 471563676058892656, 480570729318300016, 475504192588855920, 475504110971030432, 470719255457282416, 470719255457282416, 475504179754285680, 485144701951220336, 474437584683641760, 485109646462818688, 485074337502046576, 485074260178078352], by decide +kernel⟩
      (And.intro ⟨[478937693626612080, 474434573945043568, 478938160721197424, 469965678710536560, 483459150620883568, 478955285812721776, 469965673397270896, 478938160721197424, 483459150620883568, 605070556958210432, 821718403108206960, 483476738562226544, 478937693626612080, 478921201220565376, 483425887759862416, 474434093982464624, 469916192902454176, 478937693626612080, 478937693626612080, 483441284680817264], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      True.intro)))))))))))
  exact fun b hb => readForall hc b hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem profile41 : ∀ b ∈ branches [7] [5, 5, 6, 6, 7], ∃ cs, verifyChunk [7] b cs = true := by
  have hc : certForall (fun b => ∃ cs, verifyChunk [7] b cs = true) (branches [7] [5, 5, 6, 6, 7]) := by
    change certForall _ [((4, 8), (4, 9), [7, 10, 12, 16, 16, 16, 17, 18, 20, 24]),
      ((4, 8), (4, 10), [7, 9, 12, 16, 16, 16, 17, 18, 20, 24]),
      ((4, 8), (4, 16), [7, 9, 10, 12, 16, 16, 17, 18, 20, 24]),
      ((4, 8), (4, 17), [7, 9, 10, 12, 16, 16, 16, 18, 20, 24]),
      ((4, 8), (4, 18), [7, 9, 10, 12, 16, 16, 16, 17, 20, 24]),
      ((4, 8), (4, 24), [7, 9, 10, 12, 16, 16, 16, 17, 18, 20]),
      ((4, 9), (4, 8), [7, 10, 12, 16, 16, 16, 17, 18, 20, 24]),
      ((4, 9), (4, 10), [7, 8, 12, 16, 16, 16, 17, 18, 20, 24]),
      ((4, 9), (4, 16), [7, 8, 10, 12, 16, 16, 17, 18, 20, 24]),
      ((4, 9), (4, 17), [7, 8, 10, 12, 16, 16, 16, 18, 20, 24]),
      ((4, 9), (4, 18), [7, 8, 10, 12, 16, 16, 16, 17, 20, 24]),
      ((4, 9), (4, 24), [7, 8, 10, 12, 16, 16, 16, 17, 18, 20]),
      ((4, 10), (4, 8), [7, 9, 12, 16, 16, 16, 17, 18, 20, 24]),
      ((4, 10), (4, 9), [7, 8, 12, 16, 16, 16, 17, 18, 20, 24]),
      ((4, 10), (4, 16), [7, 8, 9, 12, 16, 16, 17, 18, 20, 24]),
      ((4, 10), (4, 17), [7, 8, 9, 12, 16, 16, 16, 18, 20, 24]),
      ((4, 10), (4, 18), [7, 8, 9, 12, 16, 16, 16, 17, 20, 24]),
      ((4, 10), (4, 24), [7, 8, 9, 12, 16, 16, 16, 17, 18, 20]),
      ((4, 16), (4, 8), [7, 9, 10, 12, 16, 16, 17, 18, 20, 24]),
      ((4, 16), (4, 9), [7, 8, 10, 12, 16, 16, 17, 18, 20, 24]),
      ((4, 16), (4, 10), [7, 8, 9, 12, 16, 16, 17, 18, 20, 24]),
      ((4, 16), (4, 16), [7, 8, 9, 10, 12, 16, 17, 18, 20, 24]),
      ((4, 16), (4, 17), [7, 8, 9, 10, 12, 16, 16, 18, 20, 24]),
      ((4, 16), (4, 18), [7, 8, 9, 10, 12, 16, 16, 17, 20, 24]),
      ((4, 16), (4, 24), [7, 8, 9, 10, 12, 16, 16, 17, 18, 20]),
      ((4, 17), (4, 8), [7, 9, 10, 12, 16, 16, 16, 18, 20, 24]),
      ((4, 17), (4, 9), [7, 8, 10, 12, 16, 16, 16, 18, 20, 24]),
      ((4, 17), (4, 10), [7, 8, 9, 12, 16, 16, 16, 18, 20, 24]),
      ((4, 17), (4, 16), [7, 8, 9, 10, 12, 16, 16, 18, 20, 24]),
      ((4, 17), (4, 18), [7, 8, 9, 10, 12, 16, 16, 16, 20, 24]),
      ((4, 17), (4, 24), [7, 8, 9, 10, 12, 16, 16, 16, 18, 20]),
      ((4, 18), (4, 8), [7, 9, 10, 12, 16, 16, 16, 17, 20, 24]),
      ((4, 18), (4, 9), [7, 8, 10, 12, 16, 16, 16, 17, 20, 24]),
      ((4, 18), (4, 10), [7, 8, 9, 12, 16, 16, 16, 17, 20, 24]),
      ((4, 18), (4, 16), [7, 8, 9, 10, 12, 16, 16, 17, 20, 24]),
      ((4, 18), (4, 17), [7, 8, 9, 10, 12, 16, 16, 16, 20, 24]),
      ((4, 18), (4, 24), [7, 8, 9, 10, 12, 16, 16, 16, 17, 20]),
      ((4, 24), (4, 8), [7, 9, 10, 12, 16, 16, 16, 17, 18, 20]),
      ((4, 24), (4, 9), [7, 8, 10, 12, 16, 16, 16, 17, 18, 20]),
      ((4, 24), (4, 10), [7, 8, 9, 12, 16, 16, 16, 17, 18, 20]),
      ((4, 24), (4, 16), [7, 8, 9, 10, 12, 16, 16, 17, 18, 20]),
      ((4, 24), (4, 17), [7, 8, 9, 10, 12, 16, 16, 16, 18, 20]),
      ((4, 24), (4, 18), [7, 8, 9, 10, 12, 16, 16, 16, 17, 20])]
    refine And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[412707833562831220, 556882485494061172, 629265375807178661, 629265375807309732, 699646305026873456, 483481146749454448, 771686367008364656, 483463550537992304, 412696859921389940, 412696859921447061, 627595239608121728, 483480051532724608, 627595239608121728, 483444579398023552, 474473943738779760, 478959955475007600, 771703890474932336, 699628781560305776, 483480038648019328, 483480051532724608, 627559780358125952, 627559780358125952, 403503689071557300, 413092602283460516, 557216526575376501, 557216526575499412, 410860671208093844, 554923151478388884, 413101475905501332, 410860671208093844], by decide +kernel⟩
      (And.intro ⟨[483463552953845872, 700965684620531824, 484863365740206192, 771651191259502704, 478924771136342128, 412707902047361140, 410807825429137524, 410807890405202036, 772791295128864884, 483480038648019328, 699652867736959120, 483480111392979088, 474473943738779760, 478959955475007600, 484792928276551792, 484868837528541296, 483428507394218096, 483480038648019328, 483480038648019328, 483480111392979088, 483480111392979088, 699646300479264640, 677128306637309840, 771686366755661696, 749133193122650224, 821190782865610864, 410843147741526164, 410825555824900484, 410825555824900484, 410825555824900484], by decide +kernel⟩
      (And.intro ⟨[484797300553259376, 771703761659205744, 701036122084186224, 483480119982782608, 483480051532724608, 749193494699473280, 699634931953531024, 627559745999042944, 408307450656569460, 403415723426691700, 408307519106627461, 410840746905020532, 483481077793921136, 484863365740206192, 483481077793921136, 484863365740206192, 478995139308059008, 483480119982782608, 483480051532724608, 478995139308059008, 483462175609550992, 771703890222229376, 771703890222229376, 749185763522353264, 677110783170742160, 677110783170742160, 398341700333369780, 413101407455443332, 413101338499979381, 413101407455443332], by decide +kernel⟩
      (And.intro ⟨[628966433568037762, 478956866634226050, 401851414714230900, 412813455432063092, 701043831499888756, 701032836501051508, 627013598173440644, 554937243720591989, 407919597928823444, 701304346866915237, 401850315201558948, 699052616326818452, 700965684687378544, 484863374363433072, 699646305077008496, 478959955508430960, 771686367075211376, 483463687488116848, 412813455432063092, 412696859954878580, 401868938180798580, 412813455432063092, 556890160518232965, 700997652397455253, 555519743642598288, 699599747916789648, 699652730633353104, 555536472959646624, 555519950606334864, 483462382371764112, 699593511892712080, 474421296076716448, 484792928343398512, 484863374363433072, 484792936899778672, 483481210954684528, 478995207791548528, 701036122151032944, 771703890541779056, 699628781610440816, 699652730633353104, 474473866476419488, 699635138715744144, 555537679426026384, 699628558825847440, 551015525573491376, 408342704015509684, 406337203933264516, 408007559127480980, 408342712488016772, 401815131366341028, 401815131366341028, 550443531479055236, 554929675301455989, 407489564060973748, 557199140195965301, 699027344740349844, 554947340466158484, 699646163628357522, 483426308673009554, 406335214290762420, 699079915140052884, 554920952640076692, 554964863932726164, 406338238957517700, 699080052042135444, 412703448082447268, 412538388848605076, 410805764681660308, 699080052042135444], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[471563472067860592, 480570941065824368, 476067063119980912, 471563472067860592, 606742004886051184, 469917297002706832, 478924487665547152, 474420896613365632, 478994859866749568, 483479763768933264, 469915582789613472, 478921682246596496, 478921682246596496, 465463659922434704, 478955766820804992, 478991776112679536, 478990813753870992, 483476812605401728], by decide +kernel⟩
      (And.intro ⟨[677093119097276528, 556850359441070448, 484863360169908592, 677093119097276528, 484570801763747952, 556891260297182101, 700997652397455253, 410825550774896756, 412696916091443572, 406320791491676276, 408572433698228340, 699652867535435664, 699646304808630160, 699652867535435664, 555519743642598288, 699600091782608784, 484798468852254832, 474437865810921584, 478940374230337648, 484867738083760496, 478959873917753712, 484867738083760496, 476073638396209520, 484570801763747952, 699652867535435664, 478924835574544272, 474421308944840608, 699652867535435664, 483427335438628752, 699600091782608784, 699646300530440080, 695160297367304080, 699646300797765776, 623102635145664896, 483443892251241360, 474490444747090304, 627595205313796480, 773375075586382240, 401849211144419701, 412239527575787893, 408554991787734916, 699080052042135444, 406303199302547348, 406303199302547348], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[556885749971589488, 484792924585302384, 678799492273113200, 484792924585302384, 556850496343153008, 699635138715744144, 699652730633353104, 474473879344543648, 555537679426026384, 699646167906547600, 413092594465614468, 773361804174260117, 408007559127480980, 407919597928823444, 771110210364742052, 403203792560634245, 556885749971589488, 484797300620106096, 750857056095275120, 484797300620106096, 469951858369599600, 478924826984618352, 485151206428669840, 699634931752007568, 699634931752007568, 485151206428669840, 699652730633353104, 474421296076716448, 483462382371764112, 478959882507679632, 475838652161173888, 699646232346724496, 699646163628357520, 485144699552115344, 484599341533080464, 699646163628357520, 623102703596706176, 695160160465221520, 413083952203986836, 413048768067897461, 413083952203986836, 407489564060973748, 699062528575567764, 411975507078908021], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      True.intro))))))))))))))))))))))))))))))))))))))))))
  exact fun b hb => readForall hc b hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem profile42 : ∀ b ∈ branches [7] [5, 5, 7, 6, 6], ∃ cs, verifyChunk [7] b cs = true := by
  have hc : certForall (fun b => ∃ cs, verifyChunk [7] b cs = true) (branches [7] [5, 5, 7, 6, 6]) := by
    change certForall _ [((4, 8), (4, 9), [4, 4, 7, 10, 12, 16, 17, 18, 20, 24]),
      ((4, 8), (4, 10), [4, 4, 7, 9, 12, 16, 17, 18, 20, 24]),
      ((4, 8), (4, 16), [4, 4, 7, 9, 10, 12, 17, 18, 20, 24]),
      ((4, 8), (4, 17), [4, 4, 7, 9, 10, 12, 16, 18, 20, 24]),
      ((4, 8), (4, 18), [4, 4, 7, 9, 10, 12, 16, 17, 20, 24]),
      ((4, 8), (4, 24), [4, 4, 7, 9, 10, 12, 16, 17, 18, 20]),
      ((4, 9), (4, 8), [4, 4, 7, 10, 12, 16, 17, 18, 20, 24]),
      ((4, 9), (4, 10), [4, 4, 7, 8, 12, 16, 17, 18, 20, 24]),
      ((4, 9), (4, 16), [4, 4, 7, 8, 10, 12, 17, 18, 20, 24]),
      ((4, 9), (4, 17), [4, 4, 7, 8, 10, 12, 16, 18, 20, 24]),
      ((4, 9), (4, 18), [4, 4, 7, 8, 10, 12, 16, 17, 20, 24]),
      ((4, 9), (4, 24), [4, 4, 7, 8, 10, 12, 16, 17, 18, 20]),
      ((4, 10), (4, 8), [4, 4, 7, 9, 12, 16, 17, 18, 20, 24]),
      ((4, 10), (4, 9), [4, 4, 7, 8, 12, 16, 17, 18, 20, 24]),
      ((4, 10), (4, 16), [4, 4, 7, 8, 9, 12, 17, 18, 20, 24]),
      ((4, 10), (4, 17), [4, 4, 7, 8, 9, 12, 16, 18, 20, 24]),
      ((4, 10), (4, 18), [4, 4, 7, 8, 9, 12, 16, 17, 20, 24]),
      ((4, 10), (4, 24), [4, 4, 7, 8, 9, 12, 16, 17, 18, 20]),
      ((4, 16), (4, 8), [4, 4, 7, 9, 10, 12, 17, 18, 20, 24]),
      ((4, 16), (4, 9), [4, 4, 7, 8, 10, 12, 17, 18, 20, 24]),
      ((4, 16), (4, 10), [4, 4, 7, 8, 9, 12, 17, 18, 20, 24]),
      ((4, 16), (4, 17), [4, 4, 7, 8, 9, 10, 12, 18, 20, 24]),
      ((4, 16), (4, 18), [4, 4, 7, 8, 9, 10, 12, 17, 20, 24]),
      ((4, 16), (4, 24), [4, 4, 7, 8, 9, 10, 12, 17, 18, 20]),
      ((4, 17), (4, 8), [4, 4, 7, 9, 10, 12, 16, 18, 20, 24]),
      ((4, 17), (4, 9), [4, 4, 7, 8, 10, 12, 16, 18, 20, 24]),
      ((4, 17), (4, 10), [4, 4, 7, 8, 9, 12, 16, 18, 20, 24]),
      ((4, 17), (4, 16), [4, 4, 7, 8, 9, 10, 12, 18, 20, 24]),
      ((4, 17), (4, 18), [4, 4, 7, 8, 9, 10, 12, 16, 20, 24]),
      ((4, 17), (4, 24), [4, 4, 7, 8, 9, 10, 12, 16, 18, 20]),
      ((4, 18), (4, 8), [4, 4, 7, 9, 10, 12, 16, 17, 20, 24]),
      ((4, 18), (4, 9), [4, 4, 7, 8, 10, 12, 16, 17, 20, 24]),
      ((4, 18), (4, 10), [4, 4, 7, 8, 9, 12, 16, 17, 20, 24]),
      ((4, 18), (4, 16), [4, 4, 7, 8, 9, 10, 12, 17, 20, 24]),
      ((4, 18), (4, 17), [4, 4, 7, 8, 9, 10, 12, 16, 20, 24]),
      ((4, 18), (4, 24), [4, 4, 7, 8, 9, 10, 12, 16, 17, 20]),
      ((4, 24), (4, 8), [4, 4, 7, 9, 10, 12, 16, 17, 18, 20]),
      ((4, 24), (4, 9), [4, 4, 7, 8, 10, 12, 16, 17, 18, 20]),
      ((4, 24), (4, 10), [4, 4, 7, 8, 9, 12, 16, 17, 18, 20]),
      ((4, 24), (4, 16), [4, 4, 7, 8, 9, 10, 12, 17, 18, 20]),
      ((4, 24), (4, 17), [4, 4, 7, 8, 9, 10, 12, 16, 18, 20]),
      ((4, 24), (4, 18), [4, 4, 7, 8, 9, 10, 12, 16, 17, 20])]
    refine And.intro ⟨[546531535645812848, 831610432282917520, 471112661521250208, 618589060944410528, 618589060944410528, 771146361319430260, 831678946432694644, 683307613287062148, 609598425224816784, 628668361347766384, 609598425224816784, 700444549128395120, 686159679036303728, 480049573645588592, 627542521568340592, 480049573645588592, 555502519735257712, 479504284614334848, 412811126985169524, 412548343706134900, 827177477080689332, 755383765833419685, 696800613824698757], by decide +kernel⟩
      (And.intro ⟨[831678946432694644, 771146361319430260, 683307613287062148, 831610432282917520, 618589060944410528, 546531535645812848, 471112661521250208, 618589060944410528, 839807778184178580, 552703027061663636, 772781472062450292, 762155799684811380, 611268587147700388, 412811126985169524, 755383765833419685, 412548343706134900, 827177477080689332, 696800613824698757, 480049573645588592, 627542521568340592, 555502519735257712, 480049573645588592, 479504284614334848], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[839791083075910548, 687563895829338484, 408571405870275444, 755348577178069652, 763232083331492529, 619152217100302208, 686143252943435664, 762669124797757344, 547903726147844720, 687778024844274576, 687813342377244576, 687813342377244576, 759326751156844912, 683309747028068512, 611234496379591072, 619961320168995440, 683309747028068512, 611234496379591072, 484571860666132849, 695096442967791985, 678806078688307825, 772837413407402356, 836183503841798836, 606730965477730929, 772274463487666068, 556910994122241921, 695166811711829904, 628687186181060480, 484571860666251168, 484571860666251168, 484026571635001504, 678770894316350064, 606713373291752048, 556910994122050160], by decide +kernel⟩
      (And.intro ⟨[534690890647238544, 534673371458860928, 555502519735449472, 534690890647238544, 555520038923827088, 701042602648762260, 628967489439233924, 683018322224622260, 628967489439233924, 628967489439233924], by decide +kernel⟩
      (And.intro ⟨[412812226496919444, 827126972554984068, 827126972554984068, 412794707325253508, 412794707325253508, 623057613641906050, 627560113756600194, 695132726851434386], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[701042602648762260, 683018322224622260, 628967489439233924, 628967489439233924, 628967489439233924, 534690890647238544, 534673371458860928, 534690890647238544, 555502519735449472, 555520038923827088], by decide +kernel⟩
      (And.intro ⟨[836185775073073072, 836185775073073072, 551017538809132944, 551000019620755328, 551017538809132944, 555520038923827088, 555502519735449472, 555520038923827088], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      True.intro)))))))))))))))))))))))))))))))))))))))))
  exact fun b hb => readForall hc b hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem profile43 : ∀ b ∈ branches [7] [5, 6, 6, 6, 6], ∃ cs, verifyChunk [7] b cs = true := by
  have hc : certForall (fun b => ∃ cs, verifyChunk [7] b cs = true) (branches [7] [5, 6, 6, 6, 6]) := by
    change certForall _ [((2, 4), (2, 4), [7, 8, 9, 10, 12, 16, 17, 18, 20, 24]),
      ((2, 4), (2, 8), [4, 7, 9, 10, 12, 16, 17, 18, 20, 24]),
      ((2, 4), (2, 9), [4, 7, 8, 10, 12, 16, 17, 18, 20, 24]),
      ((2, 4), (2, 12), [4, 7, 8, 9, 10, 16, 17, 18, 20, 24]),
      ((2, 4), (2, 16), [4, 7, 8, 9, 10, 12, 17, 18, 20, 24]),
      ((2, 4), (2, 17), [4, 7, 8, 9, 10, 12, 16, 18, 20, 24]),
      ((2, 4), (2, 20), [4, 7, 8, 9, 10, 12, 16, 17, 18, 24]),
      ((2, 4), (2, 24), [4, 7, 8, 9, 10, 12, 16, 17, 18, 20]),
      ((2, 8), (2, 4), [4, 7, 9, 10, 12, 16, 17, 18, 20, 24]),
      ((2, 8), (2, 9), [4, 4, 7, 10, 12, 16, 17, 18, 20, 24]),
      ((2, 8), (2, 12), [4, 4, 7, 9, 10, 16, 17, 18, 20, 24]),
      ((2, 8), (2, 16), [4, 4, 7, 9, 10, 12, 17, 18, 20, 24]),
      ((2, 8), (2, 17), [4, 4, 7, 9, 10, 12, 16, 18, 20, 24]),
      ((2, 8), (2, 20), [4, 4, 7, 9, 10, 12, 16, 17, 18, 24]),
      ((2, 8), (2, 24), [4, 4, 7, 9, 10, 12, 16, 17, 18, 20]),
      ((2, 9), (2, 4), [4, 7, 8, 10, 12, 16, 17, 18, 20, 24]),
      ((2, 9), (2, 8), [4, 4, 7, 10, 12, 16, 17, 18, 20, 24]),
      ((2, 9), (2, 12), [4, 4, 7, 8, 10, 16, 17, 18, 20, 24]),
      ((2, 9), (2, 16), [4, 4, 7, 8, 10, 12, 17, 18, 20, 24]),
      ((2, 9), (2, 17), [4, 4, 7, 8, 10, 12, 16, 18, 20, 24]),
      ((2, 9), (2, 20), [4, 4, 7, 8, 10, 12, 16, 17, 18, 24]),
      ((2, 9), (2, 24), [4, 4, 7, 8, 10, 12, 16, 17, 18, 20]),
      ((2, 12), (2, 4), [4, 7, 8, 9, 10, 16, 17, 18, 20, 24]),
      ((2, 12), (2, 8), [4, 4, 7, 9, 10, 16, 17, 18, 20, 24]),
      ((2, 12), (2, 9), [4, 4, 7, 8, 10, 16, 17, 18, 20, 24]),
      ((2, 12), (2, 16), [4, 4, 7, 8, 9, 10, 17, 18, 20, 24]),
      ((2, 12), (2, 17), [4, 4, 7, 8, 9, 10, 16, 18, 20, 24]),
      ((2, 12), (2, 20), [4, 4, 7, 8, 9, 10, 16, 17, 18, 24]),
      ((2, 12), (2, 24), [4, 4, 7, 8, 9, 10, 16, 17, 18, 20]),
      ((2, 16), (2, 4), [4, 7, 8, 9, 10, 12, 17, 18, 20, 24]),
      ((2, 16), (2, 8), [4, 4, 7, 9, 10, 12, 17, 18, 20, 24]),
      ((2, 16), (2, 9), [4, 4, 7, 8, 10, 12, 17, 18, 20, 24]),
      ((2, 16), (2, 12), [4, 4, 7, 8, 9, 10, 17, 18, 20, 24]),
      ((2, 16), (2, 17), [4, 4, 7, 8, 9, 10, 12, 18, 20, 24]),
      ((2, 16), (2, 20), [4, 4, 7, 8, 9, 10, 12, 17, 18, 24]),
      ((2, 16), (2, 24), [4, 4, 7, 8, 9, 10, 12, 17, 18, 20]),
      ((2, 17), (2, 4), [4, 7, 8, 9, 10, 12, 16, 18, 20, 24]),
      ((2, 17), (2, 8), [4, 4, 7, 9, 10, 12, 16, 18, 20, 24]),
      ((2, 17), (2, 9), [4, 4, 7, 8, 10, 12, 16, 18, 20, 24]),
      ((2, 17), (2, 12), [4, 4, 7, 8, 9, 10, 16, 18, 20, 24]),
      ((2, 17), (2, 16), [4, 4, 7, 8, 9, 10, 12, 18, 20, 24]),
      ((2, 17), (2, 20), [4, 4, 7, 8, 9, 10, 12, 16, 18, 24]),
      ((2, 17), (2, 24), [4, 4, 7, 8, 9, 10, 12, 16, 18, 20]),
      ((2, 20), (2, 4), [4, 7, 8, 9, 10, 12, 16, 17, 18, 24]),
      ((2, 20), (2, 8), [4, 4, 7, 9, 10, 12, 16, 17, 18, 24]),
      ((2, 20), (2, 9), [4, 4, 7, 8, 10, 12, 16, 17, 18, 24]),
      ((2, 20), (2, 12), [4, 4, 7, 8, 9, 10, 16, 17, 18, 24]),
      ((2, 20), (2, 16), [4, 4, 7, 8, 9, 10, 12, 17, 18, 24]),
      ((2, 20), (2, 17), [4, 4, 7, 8, 9, 10, 12, 16, 18, 24]),
      ((2, 20), (2, 24), [4, 4, 7, 8, 9, 10, 12, 16, 17, 18]),
      ((2, 24), (2, 4), [4, 7, 8, 9, 10, 12, 16, 17, 18, 20]),
      ((2, 24), (2, 8), [4, 4, 7, 9, 10, 12, 16, 17, 18, 20]),
      ((2, 24), (2, 9), [4, 4, 7, 8, 10, 12, 16, 17, 18, 20]),
      ((2, 24), (2, 12), [4, 4, 7, 8, 9, 10, 16, 17, 18, 20]),
      ((2, 24), (2, 16), [4, 4, 7, 8, 9, 10, 12, 17, 18, 20]),
      ((2, 24), (2, 17), [4, 4, 7, 8, 9, 10, 12, 16, 18, 20]),
      ((2, 24), (2, 20), [4, 4, 7, 8, 9, 10, 12, 16, 17, 18])]
    refine And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[687811294742952352, 835849540306705312, 479799985613285760, 476123420575639696, 547288005031205504, 543627932667976064, 605623693953448096, 825767633681414288, 822387038885541792, 682219797633071264, 835622830459226768, 763564145498557344, 773380572426438832, 628983922258786464], by decide +kernel⟩
      (And.intro ⟨[479520709911488880, 483442732562884720, 835340260550879856, 763265078621878896, 816180166629235060, 484008981067966576, 484008981067966576, 484008981067966576, 686156392857839488, 686156392857839488, 686156392857839488, 484567532974876784, 484567532974876784, 484567532974876784, 825767981306378400, 825768045998274704, 681652793230522528, 753710451960346768, 480121095064156320, 840401368672401568, 627011394438932852, 543171472935852401, 556664709162964912, 840091245714573728, 772536160381209008, 839845024114383216, 835622830459226768, 620011907377170592, 840651103576500596, 701304364000262564], by decide +kernel⟩
      (And.intro ⟨[822105435309316464, 485150205132908912, 466328834076620704, 822110936893991536, 822112032379083120, 822338604520417904, 822620144190069104, 629265393208764784, 701304364536932464, 682501616190404512, 754559274920228752, 485168892535609760, 629242372450396800, 628669526894487424, 772272209153076112, 772274399586397072, 701338449144687248, 701338449144687248, 628159216093800320, 700216809846581136], by decide +kernel⟩
      (And.intro ⟨[620240807657978016, 831083157401348736, 483442732562884720, 831644702950787488, 834213192143444132, 821230158842661280, 470813746302269312, 830272745120434064, 466328834094377584, 485168952947275936, 831644943418767776, 687811294743148960, 629265392940529824, 840353135640353184], by decide +kernel⟩
      (And.intro ⟨[834706048499029920, 479802151314892672, 628669526642763664, 822041869274290080, 677927647566084000, 484272863858632576, 484272863858632576, 484272863858632576, 681653892742097008, 681653892742097008, 681653892742097008, 484551040300459904, 484551040300459904, 484551040300459904, 757637829965150852, 678804095755597729, 772714337902495636, 699653984715569057, 745815812224874372, 475561506498910081, 610584690719959412, 683307597152361329, 836114458470754192, 836130950860089488, 840090154792815008, 827177619370256752, 835621735241517984, 773345530073298832, 836130950860090000, 840090154792814752], by decide +kernel⟩
      (And.intro ⟨[485131234797132144, 628686775480986224, 701247250059725424, 485131582421052016, 485131647113992560, 484850172137281904, 484568632467630704, 835621735510813300, 817605137977157525, 699653988991601264, 701335142270470768, 484800616551971504, 555486097656281520, 628669526911199344, 773343266622519952, 840615919200349072, 773396030295751312, 557173783043619472, 557208829976754800, 484796218237102736], by decide +kernel⟩
      (And.intro ⟨[836184676653050752, 763564145549748864, 629266488205228448, 628983922306820784, 700498421992635008, 628983922306824608, 624762888594635168, 399299440440486260, 696818494013421732, 629284149078243472, 629266488205228448, 772536160429259392, 840126498820565904, 772556011735595664, 755347615967193200, 683232847022565744, 773345521500190624, 557225322671011744, 476160602138983040, 687828882683312784, 836131015318022800, 835849540358089360, 764355931326101648, 840090154842958208, 836130950893512848, 764355931326101664, 620275790214838912, 687564866616531360, 773363121990908048, 629265392988564144, 755381648985979312, 755381777834998192, 835341291359860640, 840686141936531872, 840686141936531872, 826334229544073632], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[759027484285646752, 759027484285646752, 759322298640214388, 831397480569158004, 685575854742022516, 696800614902634884, 755366173915982484, 485112954628897424, 485112890205436320], by decide +kernel⟩
      (And.intro ⟨[606764918871922608, 678788419425908640, 759887297882068912, 677096554245945728, 484833550394693744], by decide +kernel⟩
      (And.intro ⟨[678770895958288560, 627542522926184864, 606712348202735792, 687778164234496432, 750266777513466288, 759834727211834032, 683064489420499312, 620223147034524560, 610725566416918640, 471605377825798528, 471605377825798528, 611004707096729712, 555484869044054128, 755293680034151040, 831608583345437568], by decide +kernel⟩
      (And.intro ⟨[763707070198814836, 686864547584641396, 687497857191099008, 687497857191099008, 475547198100576944, 471043531666336176, 618042674534393972, 619591890712893556, 763847807687170676, 687005285072996724, 687005285072996724, 686934915827612272, 475599839349422240, 683029437624122032, 754823080687729072, 686125666646071936, 686124636120259456, 695941977643399280, 772500976863516784, 687005285073000880, 763847807687174832], by decide +kernel⟩
      (And.intro ⟨[699653860176213888, 699652816498096048, 771711450187609984, 555537637280610224, 701043698724009904, 484798366005831792], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[547621162136074144, 686934710169541040, 475000618144724896, 542009322971559840, 701299898307811696, 701299898307811696, 686687461000837024, 619679851643124336, 619679851643124336, 552687771310585728, 620240740011182960, 696820479346318192, 557190344441690000, 556612001325480080, 555521217875441568, 772239352657508256, 557172752251451536], by decide +kernel⟩
      (And.intro ⟨[601997440414357668, 674284819764984228, 678821413331122561, 478940356796786576, 687813211102624672, 840081423124105380, 817819466257111460, 701021725671340401, 484321315398453360, 700494097512302704, 552706390275831712, 552688870819018656, 547955401069139872, 822673877721786256, 696748735136958352], by decide +kernel⟩
      (And.intro ⟨[678770895941511600, 606712348185958576, 750845115563022256, 678770964946200752, 683064489420499312, 610725566416918640, 821795441231820704, 750842856426994304, 606432931303897456, 750266777530251376, 831678952089614208, 755346456592284288, 547955401102567312, 552688870852442016, 836080429156632464, 831576833825216384], by decide +kernel⟩
      (And.intro ⟨[547622395091400592, 687497857742649732, 759273908068661892, 772781420495485569, 619961459812014000, 687533042114697136, 618554084928460720, 696504988260083888, 687005284571748224, 687005285072996720, 475564654760269744, 826299041664498592, 624482582070237104, 686987692385703856, 403788540211079828, 399302596926876292, 484848943826057585, 548209529972094868, 683309744905550756, 701040485772802689, 682202587716958320, 682202587716958320, 682202587716958320, 610109672153266544, 471392218584156048, 826281449244621696, 826316633850543008, 835901836113721248, 836184677678561936, 687005284571748272, 547657433451509648, 547955400800708496, 543451874171004800, 547955400800708496, 763846707102066576, 764393165488068528, 835798954179987344, 763846707102066576], by decide +kernel⟩
      (And.intro ⟨[556663545777403796, 552705294557820836, 624236159140599969, 772837410222946192, 772837410222946192, 696820474578515872, 840404611926357924, 836182482997507988, 821213735455005041, 700490798977222768, 771690704974350448, 700490798977222768, 831682242001086336, 764393160921626512, 831682242001086336, 831682242001086336, 764393160921626512], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[471605381282900848, 610665160958773664, 629266420241762464, 629266420241762464, 466609338421053600, 476108844311218336, 816148280506820980, 817589864803829876, 629231234025228448, 629231234025228448, 485151364505634976, 485167925898479760, 822621097992681360, 826280283427339152, 466592777027172464, 772797844199872880, 827144492000328340, 827126972827613828, 827126972827613828, 701340571111430048, 557208890678802320], by decide +kernel⟩
      (And.intro ⟨[683309679407246224, 484306875971999648, 484306875971999648, 629266488977987488, 629266488977987488, 827177478202562992, 466838930478045616, 611252158383762304, 466856591383562416, 484270596012087920, 485151365328738208, 484270596012087920, 629230209018075760, 701324145562425248, 629230209018075760, 827071924300913072, 609598630333487744, 827070897803724976, 413110327850858388, 763844727706945409, 816165933107672996, 484602786617014385, 407779976798505108, 836182618154760369, 554973733292898196, 764388906907498673, 827122574848195204, 763847807736416177, 836184677727807380, 480120133276706929, 470549854719358880, 830837824858797984, 750879277701371808, 840124300050204592, 772238253045282688, 678559859016697760, 701324078437013408, 555520040818669456], by decide +kernel⟩
      (And.intro ⟨[484007877815084928, 839228327525382016, 839228327525382016, 750284296705058688, 484570819178571648, 479557054729074560, 475053592271169408, 479522969868613504, 695695756277364608, 834778603917440896, 485151361301260160, 485151361301260160, 629248897044687220, 835904508102420596, 763265285315143552, 839845024918714240, 763265285315143552, 475053592271157136, 821795442037127072, 821232483493771168, 475616533634643856, 701324143415031712, 835904503824283552, 763265285315131280, 839845024918697888, 552706390565156752, 699080040179730548, 771120110751025268, 771120110751025268, 548131528837265280, 557208890680899472], by decide +kernel⟩
      (And.intro ⟨[836184673164490672, 696820475118516112, 557225391658923920, 701338380711524240, 839843860462483344, 835341356335937440, 838683935321340020, 412268110284294260, 699091107257489524, 557225391658923920, 557225391658923920, 557225391658923920, 485167784736094112, 479555894567810976, 840407897579485088, 836184673432926096, 763558845557999728, 771690704710109296, 835887805027104672, 763846703947757472, 403137636878232180, 398986018394118516, 398915649649744244, 696434631313426548, 763707219466750068], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[624482441121871760, 763742185584113568, 624478192609765748, 629263262918818164, 624482578560694640, 763562960941193604, 552176425102977684, 835852770123233152, 475609743544006816], by decide +kernel⟩
      (And.intro ⟨[556660247242521232, 700442403285941120, 700476488129624960, 822390213433653136, 821827396608490112, 835285418966157424], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[682465268166522784, 619116832968317360, 629266480386123664, 609563317382117280, 836126412152215920, 836126412152215920, 763830348658816896, 763830352937990256, 696540172598622320, 754558106170259328, 687003086049741680, 763846708175543152, 826614673711921040, 826300213386377360, 826792726680336288, 835852770123233152, 835904301140981664], by decide +kernel⟩
      (And.intro ⟨[696820474578515872, 701043698724026272, 696820474578515872, 624692580197185440, 696750105800783776, 682499488586823552, 556378840968575616, 556660247242521232, 831397541520766864, 772551605902490496, 772833012176436112, 822108875325536144, 822337565707892608, 822390213433653136, 821792212270090352, 821792212270090352, 821809671313070448], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[624442995135593328, 552460167824390256, 672034200567130740, 601120236044458356, 599994336137419124, 627596463673276304, 840686145929590896, 557198994219645348, 557191374947596452, 556379939659168384, 556927427732355488, 484040857759627888, 543343086160025968, 674321240570706548, 746360070685112740, 556379939659164336, 556362416192657840, 831397540988090240, 836182482733266832, 831397540988090240, 484321985113467536, 772835228080715680, 700477604538005392, 557205733039061104, 484022247684216944], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      (And.intro ⟨[], by decide +kernel⟩
      True.intro))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  exact fun b hb => readForall hc b hb

theorem checkedChunks : ∀ qs ds, (qs,ds) ∈ profiles → ∀ b ∈ branches qs ds,
    ∃ cs, verifyChunk qs b cs = true := by
  intro qs ds hp
  simp only [profiles,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e
  · injection e with e₁ e₂; subst qs; subst ds; exact profile0
  · injection e with e₁ e₂; subst qs; subst ds; exact profile1
  · injection e with e₁ e₂; subst qs; subst ds; exact profile2
  · injection e with e₁ e₂; subst qs; subst ds; exact profile3
  · injection e with e₁ e₂; subst qs; subst ds; exact profile4
  · injection e with e₁ e₂; subst qs; subst ds; exact profile5
  · injection e with e₁ e₂; subst qs; subst ds; exact profile6
  · injection e with e₁ e₂; subst qs; subst ds; exact profile7
  · injection e with e₁ e₂; subst qs; subst ds; exact profile8
  · injection e with e₁ e₂; subst qs; subst ds; exact profile9
  · injection e with e₁ e₂; subst qs; subst ds; exact profile10
  · injection e with e₁ e₂; subst qs; subst ds; exact profile11
  · injection e with e₁ e₂; subst qs; subst ds; exact profile12
  · injection e with e₁ e₂; subst qs; subst ds; exact profile13
  · injection e with e₁ e₂; subst qs; subst ds; exact profile14
  · injection e with e₁ e₂; subst qs; subst ds; exact profile15
  · injection e with e₁ e₂; subst qs; subst ds; exact profile16
  · injection e with e₁ e₂; subst qs; subst ds; exact profile17
  · injection e with e₁ e₂; subst qs; subst ds; exact profile18
  · injection e with e₁ e₂; subst qs; subst ds; exact profile19
  · injection e with e₁ e₂; subst qs; subst ds; exact profile20
  · injection e with e₁ e₂; subst qs; subst ds; exact profile21
  · injection e with e₁ e₂; subst qs; subst ds; exact profile22
  · injection e with e₁ e₂; subst qs; subst ds; exact profile23
  · injection e with e₁ e₂; subst qs; subst ds; exact profile24
  · injection e with e₁ e₂; subst qs; subst ds; exact profile25
  · injection e with e₁ e₂; subst qs; subst ds; exact profile26
  · injection e with e₁ e₂; subst qs; subst ds; exact profile27
  · injection e with e₁ e₂; subst qs; subst ds; exact profile28
  · injection e with e₁ e₂; subst qs; subst ds; exact profile29
  · injection e with e₁ e₂; subst qs; subst ds; exact profile30
  · injection e with e₁ e₂; subst qs; subst ds; exact profile31
  · injection e with e₁ e₂; subst qs; subst ds; exact profile32
  · injection e with e₁ e₂; subst qs; subst ds; exact profile33
  · injection e with e₁ e₂; subst qs; subst ds; exact profile34
  · injection e with e₁ e₂; subst qs; subst ds; exact profile35
  · injection e with e₁ e₂; subst qs; subst ds; exact profile36
  · injection e with e₁ e₂; subst qs; subst ds; exact profile37
  · injection e with e₁ e₂; subst qs; subst ds; exact profile38
  · injection e with e₁ e₂; subst qs; subst ds; exact profile39
  · injection e with e₁ e₂; subst qs; subst ds; exact profile40
  · injection e with e₁ e₂; subst qs; subst ds; exact profile41
  · injection e with e₁ e₂; subst qs; subst ds; exact profile42
  · injection e with e₁ e₂; subst qs; subst ds; exact profile43

end E19Compute

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1.H2 :=
  E19SevenHigh.closeSeven E19Compute.checkedNames E19Compute.checkedChunks

