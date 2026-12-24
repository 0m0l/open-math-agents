import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
# Thirteen colors with a six-point block and no disjoint four-point block

Prepared with Codex for @sturdy4days. This proves H3 of @bigdegenenergy’s PR #306964.
The further split in @bigdegenenergy's PR #323382 separates existence and
absence of four-point blocks. The argument here treats both cases together.
It does not use the peeling obstruction, support bound or total block counts.

Project every block with at least two points outside the six-point block A
onto the seven outside points. The result is a family of pairs and triples
covering each pair exactly once. Blocks meeting the same point of A give
an additional constraint on their projections, which must receive distinct
colors. The seven-point lemma below checks this by classifying the partial
triple systems and testing colorings against the possible label classes.

Each projected point has at least one free color. We pair free slots and use
them on some pairs crossing from A to the outside. This brings both degrees
of the remaining bipartite graph down to five, or six when A can share a color
with a class disjoint from it. Section 1 of @sanchan's PR #24969, the reduction
`Erdos19.erdos_19.R1.H1.R1.H3.R1`, supplies König's bipartite edge-coloring
theorem. All finite calculations are checked by the Lean kernel.
-/

namespace SevenOutside
open Finset
open scoped Classical

private abbrev Block := Finset (Fin 13)
private abbrev Family := Finset Block
private abbrev Small := Finset (Fin 7)
private abbrev Board := Finset Small
private abbrev Labels := Finset Board
private abbrev Gifts := Finset (Fin 13 × Fin 13 × Fin 7)

private def linear {α : Type} [DecidableEq α] (D : Finset (Finset α)) : Prop :=
  ∀ e ∈ D, ∀ b ∈ D, e ≠ b → (e ∩ b).card ≤ 1

private def proper {α : Type} [DecidableEq α] (D : Finset (Finset α))
    (c : Finset α → Fin 7) : Prop :=
  ∀ e ∈ D, ∀ b ∈ D, e ≠ b → (e ∩ b).Nonempty → c e ≠ c b

private def vacant {α : Type} (D : Finset (Finset α)) (c : Finset α → Fin 7)
    (v : α) (i : Fin 7) : Prop := ∀ e ∈ D, v ∈ e → c e ≠ i

private def offers {α : Type} (C : Finset α) (free : α → Fin 7 → Prop) (k : ℕ) : Prop :=
  ∃ g : Fin k → Fin 2 → α × Fin 7,
    (∀ a j, (g a j).1 ∈ C ∧ free (g a j).1 (g a j).2) ∧
    (∀ a, Function.Injective (fun j => (g a j).1)) ∧
    (∀ a, Function.Injective (fun j => (g a j).2)) ∧
    (∀ a j b k, g a j = g b k → a = b)

private def supply {α : Type} (C : Finset α) (free : α → Fin 7 → Prop) (q : ℕ) : Prop :=
  (∀ v ∈ C, ∃ i, free v i) ∧
  (∀ k : ℕ, k ≤ 6 → (4 ≤ k → 1 ≤ q) → (6 ≤ k → 2 ≤ q) → offers C free k) ∧
  (q = 0 → ∀ i : Fin 7, ∃ g : Fin 6 → α × Fin 7, Function.Injective (fun j => (g j).1) ∧
    ∀ j, (g j).1 ∈ C ∧ (g j).2 ≠ i ∧ free (g j).1 (g j).2)

private def shape (D : Board) (G : Labels) : Prop :=
  (∀ e ∈ D, e.card = 2 ∨ e.card = 3) ∧ linear D ∧
  (∀ i j : Fin 7, i ≠ j → ∃ e ∈ D, i ∈ e ∧ j ∈ e) ∧
  (∀ g ∈ G, g ⊆ D) ∧
  (∀ g ∈ G, ∀ e ∈ g, ∀ b ∈ g, e ≠ b → Disjoint e b) ∧
  (∀ g ∈ G, ∀ h ∈ G, g ≠ h → Disjoint g h) ∧
  (G.biUnion id).card ≤ 12

private def table : Prop := ∀ (D : Board) (G : Labels), shape D G →
  ∃ c : Small → Fin 7, proper D c ∧ (∀ i, ∃ e ∈ D, c e = i) ∧
    (∀ g ∈ G, ∀ e ∈ g, ∀ b ∈ g, e ≠ b → c e ≠ c b) ∧
    supply univ (vacant D c) (D.filter (fun e => e.card = 3)).card

private def extBlocks (L : Family) (C : Block) : Family :=
  L.filter (fun e => 2 ≤ (e ∩ C).card)

private def untouched (A : Block) (E : Family) (v : Fin 13) : Prop :=
  ∀ e ∈ E, v ∈ e → Disjoint A e

private def valid (A C : Block) (E : Family) (c : Block → Fin 7) (U : Gifts) : Prop :=
  (∀ a v i, (a,v,i) ∈ U → a ∈ A ∧ v ∈ C ∧ vacant E c a i ∧ vacant E c v i) ∧
  (∀ a v w i, (a,v,i) ∈ U → (a,w,i) ∈ U → v = w) ∧
  (∀ a b v i, (a,v,i) ∈ U → (b,v,i) ∈ U → a = b)

private def leftOver (L : Family) (A C : Block) (U : Gifts) :=
  (A ×ˢ C).filter (fun p => ({p.1,p.2} : Block) ∈ L ∧ ∀ i, (p.1,p.2,i) ∉ U)

private def degBound (R : Finset (Fin 13 × Fin 13)) (d : ℕ) : Prop :=
  (∀ a, (R.filter (fun p => p.1 = a)).card ≤ d) ∧
  (∀ v, (R.filter (fun p => p.2 = v)).card ≤ d)

private def plan (L : Family) (A C : Block) (E : Family) (c : Block → Fin 7) : Prop :=
  ∃ U : Gifts, valid A C E c U ∧
    (degBound (leftOver L A C U) 5 ∨
      (degBound (leftOver L A C U) 6 ∧ ∃ i : Fin 7,
        (∀ e ∈ E, c e = i → Disjoint A e) ∧ (∀ a v, (a,v,i) ∉ U)))

private def bSel (n : ℕ) : List (Fin 7) :=
  (List.finRange 7).filter fun i => n.testBit i.val

private def bMask (n : ℕ) : Small := (bSel n).toFinset

private def bSys (B : List ℕ) : Board := (B.map bMask).toFinset

private def bPacks : List (List ℕ) :=
  [[3, 5, 9, 17, 33, 65, 6, 10, 18, 34, 66, 12, 20, 36, 68, 24, 40, 72, 48, 80, 96],
   [7, 9, 17, 33, 65, 10, 18, 34, 66, 12, 20, 36, 68, 24, 40, 72, 48, 80, 96],
   [7, 25, 33, 65, 10, 18, 34, 66, 12, 20, 36, 68, 40, 72, 48, 80, 96],
   [7, 56, 9, 17, 33, 65, 10, 18, 34, 66, 12, 20, 36, 68, 72, 80, 96],
   [7, 25, 42, 33, 65, 18, 66, 12, 20, 36, 68, 72, 48, 80, 96],
   [7, 25, 97, 10, 18, 34, 66, 12, 20, 36, 68, 40, 72, 48, 80],
   [7, 25, 98, 33, 65, 10, 18, 12, 20, 36, 68, 40, 72, 48, 80],
   [7, 25, 42, 52, 33, 65, 18, 66, 12, 68, 72, 80, 96],
   [7, 25, 42, 76, 33, 65, 18, 66, 20, 36, 48, 80, 96],
   [7, 25, 42, 84, 33, 65, 18, 66, 12, 36, 72, 48, 96],
   [7, 25, 42, 52, 76, 33, 65, 18, 66, 80, 96],
   [7, 25, 42, 76, 112, 33, 65, 18, 66, 20, 36],
   [7, 25, 42, 52, 76, 82, 33, 65, 96],
   [7, 25, 42, 52, 76, 82, 97]]

private def bStarts (B : List ℕ) : List (List ℕ) :=
  if B.length = 21 then [[3, 12, 48], [3, 12]]
  else if B.length = 19 then [[7, 24, 96], [9, 18, 36], [9, 18, 96], [7, 24], [9, 18], [9, 48], [24, 96]]
  else []

private def bReady (B : List ℕ) (G : Labels) : Prop :=
  bStarts B = [] ∨ (∀ g ∈ G, g.card ≤ 1) ∨
    (∃ S ∈ bStarts B, bSys S ∈ G ∧ ∀ g ∈ G, g.card ≤ (bSys S).card)

private def bSol (D : Board) (G : Labels) : Prop :=
  ∃ c : Small → Fin 7, proper D c ∧ (∀ i, ∃ e ∈ D, c e = i) ∧
    (∀ g ∈ G, ∀ e ∈ g, ∀ b ∈ g, e ≠ b → c e ≠ c b) ∧
    supply univ (vacant D c) (D.filter (fun e => e.card = 3)).card

private def bGoal (B : List ℕ) : Prop :=
  ∀ G : Labels, shape (bSys B) G → bReady B G → bSol (bSys B) G

private noncomputable def slotSet (D : Board) (c : Small → Fin 7) : Finset (Fin 7 × Fin 7) :=
  univ.filter (fun p => vacant D c p.1 p.2)

private def slotBounds (S : Finset (Fin 7 × Fin 7)) (q : ℕ) : Prop :=
  7 + 3*q ≤ S.card ∧
  (∀ v, 1 ≤ (S.filter (fun p => p.1 = v)).card) ∧
  (∀ v, (S.filter (fun p => p.1 = v)).card ≤ 5) ∧
  (∀ i, (S.filter (fun p => p.2 = i)).card ≤ 5) ∧
  (q = 0 → S.card = 7 ∧
    (∀ v, (S.filter (fun p => p.1 = v)).card = 1) ∧
    (∀ i, (S.filter (fun p => p.2 = i)).card = 1))

private theorem mem_outside_slot {D : Board} {c : Small → Fin 7} {p : Fin 7 × Fin 7} :
    p ∈ slotSet D c ↔ vacant D c p.1 p.2 :=
  ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _, h⟩⟩

/- The six neighbors of a point are partitioned by its punctured blocks.
   Each triple through the point therefore creates one additional vacancy. -/
private theorem slot_row_count {D : Board} {G : Labels} (hs : shape D G)
    {c : Small → Fin 7} (hc : proper D c) (v : Fin 7) :
    let r := ((slotSet D c).filter fun p => p.1 = v).card
    r = 1 + ((D.filter fun e => e.card = 3).filter fun e => v ∈ e).card ∧ r ≤ 5 := by
  let E := D.filter fun e => v ∈ e
  let t := E.filter fun e => e.card = 3
  have hE : ∀ e ∈ E, e ∈ D ∧ v ∈ e := fun _ he => mem_filter.mp he
  have hi : Set.InjOn c ↑E := by
    intro e x d y h
    by_contra ne
    exact hc _ (hE e x).1 _ (hE d y).1 ne
      ⟨v, mem_inter.mpr ⟨(hE e x).2, (hE d y).2⟩⟩ h
  have hrow : ((slotSet D c).filter fun p => p.1 = v).card = 7 - E.card := by
    have eq : ((slotSet D c).filter fun p => p.1 = v) =
        (E.image c)ᶜ.image (fun i => (v, i)) := by
      ext ⟨x, i⟩
      by_cases hv : x = v
      · subst x
        rw [mem_filter, mem_outside_slot]
        simp [vacant, E]
      · simp [hv, Ne.symm hv]
    rw [eq, card_image_of_injective _ (fun i j h => congrArg Prod.snd h),
      Finset.card_compl, card_image_of_injOn hi, Fintype.card_fin]
  have hcover : (E.biUnion fun e => e.erase v) = univ.erase v := by
    ext u
    constructor
    · intro h
      obtain ⟨e, _, hx⟩ := mem_biUnion.mp h
      exact mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ u⟩
    · intro h
      have hne := (mem_erase.mp h).1
      obtain ⟨e, hx, hu, hv⟩ := hs.2.2.1 u v hne
      exact mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨hx, hv⟩, mem_erase.mpr ⟨hne, hu⟩⟩
  have hd : (E : Set Small).PairwiseDisjoint (fun e => e.erase v) := by
    intro e x d y ne
    apply disjoint_left.mpr
    intro u hu hu'
    have bound := hs.2.1 e (hE e x).1 d (hE d y).1 ne
    exact (mem_erase.mp hu).1 (card_le_one_iff.mp bound
      (mem_inter.mpr ⟨(mem_erase.mp hu).2, (mem_erase.mp hu').2⟩)
      (mem_inter.mpr ⟨(hE e x).2, (hE d y).2⟩))
  have h6 : 6 = E.card + t.card := by
    calc
      6 = ((univ : Small).erase v).card := by simp
      _ = ∑ e ∈ E, (e.erase v).card := by rw [← hcover, card_biUnion hd]
      _ = ∑ e ∈ E, (1 + if e.card = 3 then 1 else 0 : ℕ) := by
        refine sum_congr rfl ?_
        intro e x
        rw [card_erase_of_mem (hE e x).2]
        rcases hs.1 e (hE e x).1 with h | h <;> simp [h]
      _ = E.card + t.card := by rw [sum_add_distrib]; simp [t]
  have ht : ((D.filter fun e => e.card = 3).filter fun e => v ∈ e) = t := by
    ext e
    simp [t, E, and_left_comm, and_comm]
  have hle : t.card ≤ E.card := card_le_card (filter_subset _ _)
  dsimp only
  rw [ht, hrow]
  omega

private theorem slot_col_count {D : Board} {G : Labels} (hs : shape D G)
    {c : Small → Fin 7} (hc : proper D c) (hon : ∀ i, ∃ e ∈ D, c e = i) (i : Fin 7) :
    let n := ((slotSet D c).filter fun p => p.2 = i).card
    n ≤ 5 ∧ ((D.filter fun e => e.card = 3).card = 0 → 1 ≤ n) := by
  let F := D.filter fun e => c e = i
  let U := F.biUnion id
  have hcol : ((slotSet D c).filter fun p => p.2 = i).card = 7 - U.card := by
    have eq : ((slotSet D c).filter fun p => p.2 = i) =
        Uᶜ.image (fun v => (v, i)) := by
      ext ⟨v, j⟩
      by_cases hj : j = i
      · subst j
        rw [mem_filter, mem_outside_slot]
        simp [vacant, U, F]
        exact ⟨fun h e x y z => h e x z y, fun h e x y z => h e x z y⟩
      · simp [hj, Ne.symm hj]
    rw [eq, card_image_of_injective _ (fun v w h => congrArg Prod.fst h),
      Finset.card_compl, Fintype.card_fin]
  obtain ⟨e, he, hce⟩ := hon i
  have sub : e ⊆ U := fun _ h => mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨he, hce⟩, h⟩
  have hle : 2 ≤ U.card := le_trans (by rcases hs.1 e he with h | h <;> omega : 2 ≤ e.card)
    (card_le_card sub)
  dsimp only
  rw [hcol]
  refine ⟨by omega, ?_⟩
  intro hz
  have hd : (F : Set Small).PairwiseDisjoint id := by
    intro a x b y ne
    apply disjoint_left.mpr
    intro v hv hv'
    exact hc _ (mem_filter.mp x).1 _ (mem_filter.mp y).1 ne
      ⟨v, mem_inter.mpr ⟨hv, hv'⟩⟩ ((mem_filter.mp x).2.trans (mem_filter.mp y).2.symm)
  have h2 : U.card = F.card * 2 := by
    calc
      _ = ∑ a ∈ F, a.card := card_biUnion hd
      _ = ∑ _a ∈ F, (2 : ℕ) := by
        refine sum_congr rfl ?_
        intro a x
        have ha := (mem_filter.mp x).1
        rcases hs.1 a ha with h | h
        · exact h
        · have hpos : 0 < (D.filter fun e => e.card = 3).card :=
            card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, h⟩⟩
          omega
      _ = F.card * 2 := by simp
  have hu : U.card ≤ 7 := by simpa using card_le_univ U
  omega

private theorem count_slots {D : Board} {G : Labels} (hs : shape D G)
    {c : Small → Fin 7} (hc : proper D c) (hon : ∀ i, ∃ e ∈ D, c e = i) :
    slotBounds (slotSet D c) (D.filter (fun e => e.card = 3)).card := by
  let S := slotSet D c
  let T := D.filter fun e => e.card = 3
  let r := fun v => (S.filter fun p => p.1 = v).card
  let k := fun i => (S.filter fun p => p.2 = i).card
  have hr : ∀ v, r v = 1 + (T.filter fun e => v ∈ e).card :=
    fun v => (slot_row_count hs hc v).1
  have hsum : S.card = 7 + 3 * T.card := by
    calc
      S.card = ∑ v, r v :=
        card_eq_sum_card_fiberwise (f := Prod.fst) (s := S) (t := univ) (fun _ _ => mem_univ _)
      _ = ∑ v : Fin 7, (1 + ∑ e ∈ T, if v ∈ e then 1 else 0 : ℕ) := by
        refine sum_congr rfl ?_
        intro v _
        rw [hr, sum_boole, Nat.cast_id]
      _ = 7 + ∑ e ∈ T, ∑ v : Fin 7, if v ∈ e then 1 else 0 := by
        rw [sum_add_distrib, sum_comm (s := univ) (t := T)]
        simp
      _ = 7 + ∑ _e ∈ T, (3 : ℕ) := by
        congr 1
        refine sum_congr rfl ?_
        intro e x
        simpa using (mem_filter.mp x).2
      _ = 7 + 3 * T.card := by simp [mul_comm]
  refine ⟨hsum.ge, fun v => le_trans (Nat.le_add_right _ _) (hr v).ge,
    fun v => (slot_row_count hs hc v).2, fun i => (slot_col_count hs hc hon i).1, ?_⟩
  intro hq
  have h7 : S.card = 7 := by change T.card = 0 at hq; omega
  refine ⟨h7, ?_, ?_⟩
  · intro v
    have hzero : T = ∅ := card_eq_zero.mp hq
    change r v = 1
    simp [hr, hzero]
  · have hc1 : ∀ i ∈ (univ : Finset (Fin 7)), 1 ≤ k i :=
      fun i _ => (slot_col_count hs hc hon i).2 hq
    have htotal : (∑ _i : Fin 7, (1 : ℕ)) = ∑ i, k i := by
      have h2 : S.card = ∑ i, k i :=
        card_eq_sum_card_fiberwise (f := Prod.snd) (s := S) (t := univ) (fun _ _ => mem_univ _)
      rw [← h2, h7]
      simp
    exact fun i => ((sum_eq_sum_iff_of_le hc1).mp htotal i (mem_univ i)).symm

/- View free slots as the edges of a bipartite graph. Pick two disjoint
   edges, one through a maximum row and one through a maximum column.
   A row missed by both lies disjoint from the chosen maximum row, and
   together they miss an edge, so its degree is less than half the total. -/
private abbrev Slot := Fin 7 × Fin 7
private def lineOf (S : Finset Slot) (f : Slot → Fin 7) (v : Fin 7) :=
  S.filter (fun x => f x = v)

private theorem single_lines (S : Finset Slot) (f g : Slot → Fin 7) (k : ℕ)
    (size : 2*(k+1) ≤ S.card)
    (low : ∀ v, (lineOf S f v).card ≤ 1)
    (hd : ∀ i, (lineOf S g i).card + (k+1) ≤ S.card) :
    ∃ p ∈ S, ∃ q ∈ S, f p ≠ f q ∧ g p ≠ g q ∧
      (∀ v, (lineOf S f v).card ≤ (lineOf S f (f p)).card) ∧
      (∀ i, (lineOf S g i).card ≤ (lineOf S g (g q)).card) := by
  have pos : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨q,hq,maxi⟩ := S.exists_max_image (fun a => (lineOf S g (g a)).card) pos
  have ht := hd (g q)
  obtain ⟨p,hp,out⟩ := exists_mem_notMem_of_card_lt_card (show (lineOf S g (g q)).card < S.card by omega)
  have neq : g p ≠ g q := fun e => out (mem_filter.mpr ⟨hp,e⟩)
  refine ⟨p,hp,q,hq,?_,neq,?_,?_⟩
  · intro eq
    have e : p = q := card_le_one.mp (low (f q)) p (mem_filter.mpr ⟨hp,eq⟩)
      q (mem_filter.mpr ⟨hq,rfl⟩)
    exact neq (congrArg g e)
  · intro v
    exact (low v).trans (card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,rfl⟩⟩)
  · intro i
    by_cases nz : (lineOf S g i).Nonempty
    · obtain ⟨a,ha⟩ := nz
      obtain ⟨ha,eq⟩ := mem_filter.mp ha
      rw [← eq]
      exact maxi a ha
    · rw [not_nonempty_iff_eq_empty.mp nz,card_empty]
      exact Nat.zero_le _

private theorem pick_two (S : Finset Slot) (k : ℕ) (size : 2*(k+1) ≤ S.card)
    (row : ∀ i, (lineOf S Prod.fst i).card + (k+1) ≤ S.card)
    (col : ∀ j, (lineOf S Prod.snd j).card + (k+1) ≤ S.card) :
    ∃ p ∈ S, ∃ q ∈ S, p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧
      (∀ i, (lineOf S Prod.fst i).card ≤ (lineOf S Prod.fst p.1).card) ∧
      (∀ j, (lineOf S Prod.snd j).card ≤ (lineOf S Prod.snd q.2).card) := by
  by_cases small : ∀ i, (lineOf S Prod.fst i).card ≤ 1
  · exact single_lines S Prod.fst Prod.snd k size small col
  by_cases small' : ∀ j, (lineOf S Prod.snd j).card ≤ 1
  · obtain ⟨q,hq,p,hp,cs,rs,mc,mr⟩ := single_lines S Prod.snd Prod.fst k size small' row
    exact ⟨p,hp,q,hq,rs.symm,cs.symm,mr,mc⟩
  obtain ⟨i,_,mi⟩ := (univ : Finset (Fin 7)).exists_max_image
    (fun i => (lineOf S Prod.fst i).card) univ_nonempty
  obtain ⟨j,_,mj⟩ := (univ : Finset (Fin 7)).exists_max_image
    (fun j => (lineOf S Prod.snd j).card) univ_nonempty
  have im : 1 < (lineOf S Prod.fst i).card :=
    lt_of_not_ge fun h => small (fun a => (mi a (mem_univ a)).trans h)
  have jm : 1 < (lineOf S Prod.snd j).card :=
    lt_of_not_ge fun h => small' (fun a => (mj a (mem_univ a)).trans h)
  obtain ⟨p,hp,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({(i,j)} : Finset Slot).card < (lineOf S Prod.fst i).card by simpa using im)
  obtain ⟨q,hq,hn'⟩ := exists_mem_notMem_of_card_lt_card
    (show ({(i,j)} : Finset Slot).card < (lineOf S Prod.snd j).card by simpa using jm)
  obtain ⟨hp,pi⟩ := mem_filter.mp hp
  obtain ⟨hq,qj⟩ := mem_filter.mp hq
  refine ⟨p,hp,q,hq,?_,?_,?_,?_⟩
  · intro eq
    exact hn' (mem_singleton.mpr (Prod.ext (eq.symm.trans pi) qj))
  · intro eq
    exact hn (mem_singleton.mpr (Prod.ext pi (eq.trans qj)))
  · rw [pi]
    exact fun v => mi v (mem_univ _)
  · rw [qj]
    exact fun v => mj v (mem_univ _)

private theorem line_after_two {S T : Finset Slot} {p q : Slot} {k : ℕ}
    (f : Slot → Fin 7) (size : 2*(k+1) ≤ S.card)
    (hp : p ∈ S) (hq : q ∈ S) (ne : f p ≠ f q)
    (hT : T ⊆ S) (tp : p ∉ T) (tq : q ∉ T) (sz : T.card + 2 = S.card)
    (maxi : ∀ v, (lineOf S f v).card ≤ (lineOf S f (f p)).card)
    (bound : ∀ v, (lineOf S f v).card + (k+1) ≤ S.card) :
    ∀ v, (lineOf T f v).card + k ≤ T.card := by
  intro v
  have sub : lineOf T f v ⊆ lineOf S f v := filter_subset_filter _ hT
  by_cases hit : f p = v ∨ f q = v
  · have small : lineOf T f v ⊂ lineOf S f v := by
      apply (ssubset_iff_of_subset sub).mpr
      rcases hit with h | h
      · exact ⟨p,mem_filter.mpr ⟨hp,h⟩,fun t => tp (mem_filter.mp t).1⟩
      · exact ⟨q,mem_filter.mpr ⟨hq,h⟩,fun t => tq (mem_filter.mp t).1⟩
    have := card_lt_card small
    specialize bound v
    omega
  · have sep : Disjoint (lineOf T f v) (lineOf S f (f p)) := by
      apply disjoint_left.mpr
      intro a h1 h2
      exact hit (Or.inl ((mem_filter.mp h2).2.symm.trans (mem_filter.mp h1).2))
    have small : lineOf T f v ∪ lineOf S f (f p) ⊂ S := by
      have both : lineOf T f v ∪ lineOf S f (f p) ⊆ S :=
        union_subset ((filter_subset _ _).trans hT) (filter_subset _ _)
      refine (ssubset_iff_of_subset both).mpr ⟨q,hq,?_⟩
      intro h
      rcases mem_union.mp h with hv | hp'
      · exact tq (mem_filter.mp hv).1
      · exact ne (mem_filter.mp hp').2.symm
    have few := card_lt_card small
    rw [card_union_of_disjoint sep] at few
    have := (card_le_card sub).trans (maxi v)
    omega

private theorem slot_induction (k : ℕ) (S : Finset Slot)
    (size : 2*k ≤ S.card)
    (row : ∀ i, (lineOf S Prod.fst i).card + k ≤ S.card)
    (col : ∀ j, (lineOf S Prod.snd j).card + k ≤ S.card) :
    offers univ (fun v i => (v,i) ∈ S) k := by
  induction k generalizing S with
  | zero =>
    refine ⟨fun i => Fin.elim0 i,?_,?_,?_,?_⟩ <;> intro i <;> exact Fin.elim0 i
  | succ k ih =>
    obtain ⟨p,hp,q,hq,dx,dy,mx,my⟩ := pick_two S k size row col
    have ne : q ≠ p := fun h => dx (congrArg Prod.fst h.symm)
    let T := (S.erase p).erase q
    have sub : T ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
    have tp : p ∉ T := fun h => notMem_erase p S (mem_of_mem_erase h)
    have tq : q ∉ T := notMem_erase _ _
    have sz : T.card + 2 = S.card := by
      unfold T
      rw [card_erase_of_mem (mem_erase.mpr ⟨ne,hq⟩),card_erase_of_mem hp]
      omega
    obtain ⟨g,good,ix,iy,unique⟩ := ih T (by omega)
      (line_after_two Prod.fst size hp hq dx sub tp tq sz mx row)
      (line_after_two Prod.snd size hq hp dy.symm sub tq tp sz my col)
    let u : Fin 2 → Slot := ![p,q]
    let h : Fin (k+1) → Fin 2 → Slot := Fin.cons u g
    have head (j : Fin 2) : h 0 j = u j := by simp [h]
    have tail (a : Fin k) (j : Fin 2) : h a.succ j = g a j := by simp [h]
    have gmem (a : Fin k) (j : Fin 2) : g a j ∈ T := (good a j).2
    have dis (j : Fin 2) (a : Fin k) (l : Fin 2) : u j ≠ g a l := by
      intro eq
      have hmem := gmem a l
      rw [← eq] at hmem
      fin_cases j
      · exact tp hmem
      · exact tq hmem
    refine ⟨h,?_,?_,?_,?_⟩
    · intro a j
      refine ⟨mem_univ _,?_⟩
      change h a j ∈ S
      cases a using Fin.cases with
      | zero => rw [head]; fin_cases j; exact hp; exact hq
      | succ b => rw [tail]; exact sub (gmem b j)
    · intro a
      cases a using Fin.cases with
      | zero =>
        intro i j eq
        simp only [head] at eq
        fin_cases i <;> fin_cases j <;> simp [u,dx,dx.symm] at eq ⊢
      | succ b => simpa only [tail] using ix b
    · intro a
      cases a using Fin.cases with
      | zero =>
        intro i j eq
        simp only [head] at eq
        fin_cases i <;> fin_cases j <;> simp [u,dy,dy.symm] at eq ⊢
      | succ b => simpa only [tail] using iy b
    · intro a j b l eq
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => rfl
        | succ y =>
          rw [head,tail] at eq
          exact (dis j y l eq).elim
      | succ x =>
        cases b using Fin.cases with
        | zero =>
          rw [head,tail] at eq
          exact (dis l x j eq.symm).elim
        | succ y =>
          rw [tail,tail] at eq
          exact congrArg Fin.succ (unique _ _ _ _ eq)
private theorem pair_slots {D : Board} {c : Small → Fin 7} {q : ℕ}
    (h : slotBounds (slotSet D c) q) : supply univ (vacant D c) q := by
  let S := slotSet D c
  obtain ⟨many,positive,row,col,thin⟩ := h
  refine ⟨?_,?_,?_⟩
  · intro v _
    obtain ⟨p,hp⟩ := card_pos.mp (positive v)
    obtain ⟨ps,pv⟩ := mem_filter.mp hp
    exact ⟨p.2,pv ▸ (mem_filter.mp ps).2⟩
  · intro k hk hk4 hk6
    have enough : 2*k ≤ S.card := by
      unfold S
      omega
    have rbound (v : Fin 7) : (lineOf S Prod.fst v).card + k ≤ S.card := by
      unfold lineOf S
      by_cases q0 : q = 0
      · rw [(thin q0).2.1 v]; omega
      · exact (Nat.add_le_add_right (row v) k).trans (by omega)
    have cbound (i : Fin 7) : (lineOf S Prod.snd i).card + k ≤ S.card := by
      unfold lineOf S
      by_cases q0 : q = 0
      · rw [(thin q0).2.2 i]; omega
      · exact (Nat.add_le_add_right (col i) k).trans (by omega)
    obtain ⟨g,good,ix,iy,inj⟩ := slot_induction k S enough rbound cbound
    exact ⟨g,fun a j => ⟨mem_univ _,(mem_filter.mp (good a j).2).2⟩,ix,iy,inj⟩
  · intro hq i
    obtain ⟨seven,rows,cols⟩ := thin hq
    let F := S.filter fun p => p.2 ≠ i
    have six : F.card = 6 := by
      have hsum := S.card_filter_add_card_filter_not (fun p => p.2 = i)
      have hcol : (S.filter (fun p => p.2 = i)).card = 1 := cols i
      have hseven : S.card = 7 := seven
      change _ + F.card = _ at hsum
      omega
    obtain ⟨f⟩ : Nonempty (Fin 6 ↪ F) :=
      Function.Embedding.nonempty_of_card_le (by simp [six])
    have mem (j : Fin 6) : (f j).val ∈ S ∧ (f j).val.2 ≠ i :=
      mem_filter.mp (f j).property
    refine ⟨fun j => (f j).val,?_,?_⟩
    · intro a b eq
      apply f.injective
      apply Subtype.ext
      exact card_le_one.mp (rows (f b).val.1).le
        _ (mem_filter.mpr ⟨(mem a).1,eq⟩) _ (mem_filter.mpr ⟨(mem b).1,rfl⟩)
    · intro j
      exact ⟨mem_univ _,(mem j).2,(mem_filter.mp (mem j).1).2⟩

private structure Book where
  width : ℕ
  loc : ℕ
  clash : ℕ
  small : ℕ
  totals : ℕ
  hits : ℕ

private def low (w : ℕ) := 2^w - 1

private def word (w u i : ℕ) := (u >>> (w*i)) &&& low w

private def column (R : Book) (x : ℕ) := word R.width R.loc x

private def removals (R : Book) (i : ℕ) := word R.width R.clash i

private def failures (R : Book) (t : ℕ) := word R.width R.hits t

private def paintCheck (R : Book) (H : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, _, _, seen => seen == 127
  | x :: X, q, used, busy, seen =>
    let i := q % 7
    let pos := x <<< (7*i)
    let shift := R.width * i
    let col := column R x
    let dirty := (busy >>> shift) &&& col
    used &&& pos == 0 && (dirty ||| H) == H &&
      paintCheck R H X (q / 7) (used ||| pos) (busy ||| (col <<< shift)) (seen ||| (1 <<< i))

private def certifies (R : Book) (B : List ℕ) (H : ℕ) : Prop :=
  ∃ c : Small → Fin 7, proper (bSys B) c ∧ (∀ i, ∃ e ∈ bSys B, c e = i) ∧
    ∀ i < R.width, H.testBit i = false →
      ∀ a ∈ B, ∀ b ∈ B, (column R a).testBit i = true → (column R b).testBit i = true →
        bMask a ≠ bMask b → c (bMask a) ≠ c (bMask b)

/- A label class that contains at least two blocks is represented by one
   row of the incidence matrix. The row's cost is its number of blocks.
   Rows meeting it cannot occur in any other class. The search records
   possible classes, classes already exposed and the remaining budget. -/
private def price (R : Book) (i : ℕ) := if R.small.testBit i then 2 else 3

private def known (R : Book) (B : List ℕ) (g : Board) (i : ℕ) : Prop :=
  i < R.width ∧ price R i = g.card ∧
  (∀ a ∈ B, (column R a).testBit i = true ↔ bMask a ∈ g) ∧
  (∀ j, (removals R i).testBit j = true →
    ∃ a ∈ B, bMask a ∈ g ∧ (column R a).testBit j = true)

private def ready (R : Book) (B : List ℕ) (G K : Labels) (P F r : ℕ) : Prop :=
  K ⊆ G ∧ (∑ g ∈ K, g.card) ≤ r ∧
    (∀ g ∈ G, g ∉ K → ∃ i, known R B g i ∧ P.testBit i = true) ∧
    (∀ g ∈ K, ∃ i, known R B g i ∧ F.testBit i = true)

private def noPaint (R : Book) (B : List ℕ) (G : Labels) : Prop :=
  ∀ t < R.totals, ∃ g ∈ G, ∀ i, known R B g i → (failures R t).testBit i = true

private def canPay (R : Book) (r : ℕ) : ℕ :=
  if r < 2 then 0 else if r = 2 then R.small else low R.width

private def beyond (R : Book) (F i : ℕ) :=
  F &&& (low R.width ^^^ removals R i)

private abbrev Probe := ℕ → ℕ → ℕ → ℕ → ℕ

private def walk (R : Book) (next : Probe) : ℕ → ℕ → Probe
  | 0, bits, _, _, _, z => if bits == 0 then z else 0
  | n+1, bits, P, F, r, z =>
    if bits == 0 then z else
    let i := bits.log2
    let tag := 2 ^ i
    let w := next (P ||| tag) (beyond R F i) (r - price R i) z
    if w == 0 then 0 else walk R next n (bits ^^^ tag) P (F ^^^ tag) r w

private def seek (R : Book) : ℕ → Probe
  | 0, _, _, _, _ => 0
  | d+1, P, F, r, z =>
    let t := z % 256
    let H := failures R t
    if t < R.totals && H &&& P == 0 then
      walk R (seek R d) R.width (H &&& F &&& canPay R r) P F r (z / 256)
    else 0

private def bundles : List ℕ → List (List ℕ)
  | [] => [[]]
  | a :: B =>
    let rest := bundles B
    rest ++ ((rest.filter (fun S => S.all (fun b => a &&& b == 0))).map (a :: ·))

private def entries (B : List ℕ) : List (List ℕ × ℕ) :=
  ((bundles B).filter fun S => 2 ≤ S.length).zipIdx

private def rowTest (R : Book) (B S : List ℕ) (i : ℕ) : Bool :=
  i < R.width && price R i == S.length &&
  B.all (fun a => (column R a).testBit i == S.contains a) &&
  removals R i == S.foldr (fun a z => column R a ||| z) 0

private def allRows (R : Book) (B : List ℕ) : Bool :=
  (entries B).all (fun p => rowTest R B p.1 p.2)

private def paintAll (R : Book) (B : List ℕ) (L : List ℕ) : Bool :=
  L.length == R.totals &&
  L.zipIdx.all (fun p => paintCheck R (failures R p.2) B p.1 0 0 0)

private def initCheck (R : Book) (B : List ℕ) (S : List ℕ) (i z : ℕ) : Bool :=
  2 ≤ S.length && decide S.Nodup && S.all B.contains && rowTest R B S i &&
  seek R 7 (2^i) (beyond R (canPay R S.length) i) (12 - price R i) z != 0

private def rootCheck (R : Book) (B : List ℕ) (roots : List (ℕ × ℕ)) : Bool :=
  if (bStarts B).isEmpty then seek R 7 0 (low R.width) 12 (roots.headD (0,0)).2 != 0
  else (bStarts B).all (fun S => roots.any (fun p => initCheck R B S p.1 p.2))

private def rowsCheck (R : Book) (B : List ℕ) : Bool :=
  0 < R.totals && decide B.Nodup && B.all (· < 128) && allRows R B

private def checkBoard (B : List ℕ) (R : Book) (L : List ℕ) (roots : List (ℕ × ℕ)) : Bool :=
  rowsCheck R B && paintAll R B L && rootCheck R B roots

private def apart (G : Labels) : Prop :=
  ∀ g ∈ G, ∀ h ∈ G, g ≠ h → Disjoint g h

private theorem saved_index {R : Book} {B : List ℕ} {g h : Board} {i j F : ℕ}
    (gi : known R B g i) (hj : known R B h j) (dis : Disjoint g h)
    (hf : F.testBit j = true) : (beyond R F i).testBit j = true := by
  have z : (removals R i).testBit j = false := by
    by_contra! nz
    simp only [Bool.not_eq_false] at nz
    obtain ⟨a,ha,hag,har⟩ := gi.2.2.2 j nz
    exact disjoint_left.mp dis hag ((hj.2.2.1 a ha).mp har)
  simp [beyond,low,Nat.testBit_two_pow_sub_one,hj.1,hf,z]

private theorem choose_index {R : Book} {B : List ℕ} {G K : Labels} {P F r : ℕ}
    (dis : apart G) (state : ready R B G K P F r)
    {g : Board} (hg : g ∈ K) {i : ℕ} (hi : known R B g i) :
    ready R B G (K.erase g) (P ||| 2^i) (beyond R F i) (r - price R i) := by
  obtain ⟨incl,budget,old,now⟩ := state
  refine ⟨(erase_subset _ _).trans incl, ?_, ?_, ?_⟩
  · have add := K.add_sum_erase (fun h => h.card) hg
    rw [hi.2.1]
    omega
  · intro h hG hK
    by_cases eq : h = g
    · subst h
      exact ⟨i,hi,by simp⟩
    obtain ⟨j, hj, jp⟩ := old h hG (fun hh => hK (mem_erase.mpr ⟨eq,hh⟩))
    exact ⟨j,hj,by simp [jp]⟩
  · intro h hh
    obtain ⟨ne,hk⟩ := mem_erase.mp hh
    obtain ⟨j,hj,jf⟩ := now h hk
    exact ⟨j,hj,saved_index hi hj (dis g (incl hg) h (incl hk) ne.symm) jf⟩

private theorem reject_walk {R : Book} {B : List ℕ} {G K : Labels} {next : Probe}
    (dis : apart G)
    (fail : ∀ (U : Labels) (p f r z : ℕ), ready R B G U p f r → next p f r z = 0)
    (n bits P F r z : ℕ) (state : ready R B G K P F r)
    (hit : ∃ g ∈ K, ∃ i, known R B g i ∧ bits.testBit i = true) :
    walk R next n bits P F r z = 0 := by
  induction n generalizing bits F z with
  | zero =>
    obtain ⟨g,hg,i,_,hi⟩ := hit
    have h : bits ≠ 0 := by rintro rfl; simp at hi
    simp [walk,h]
  | succ n ih =>
    obtain ⟨g,hg,j,gj,active⟩ := hit
    have hn : bits ≠ 0 := by rintro rfl; simp at active
    rw [walk]
    simp only [beq_iff_eq,hn,if_false]
    let i := bits.log2
    by_cases marked : ∃ h ∈ K, known R B h i
    · obtain ⟨h,hh,ihh⟩ := marked
      have bad := fail _ _ _ _ z (choose_index dis state hh ihh)
      simp only [i] at bad
      simp [bad]
    · split
      · rfl
      · apply ih
        · refine ⟨state.1,state.2.1,state.2.2.1,?_⟩
          intro h hh
          obtain ⟨k,hk,fk⟩ := state.2.2.2 h hh
          have neq : bits.log2 ≠ k := fun eq => marked ⟨h,hh,by rw [show i = k from eq]; exact hk⟩
          exact ⟨k,hk,by simp [neq,fk]⟩
        · have neq : bits.log2 ≠ j := fun eq => marked ⟨g,hg,by rw [show i = j from eq]; exact gj⟩
          exact ⟨g,hg,j,gj,by simp [neq,active]⟩

private theorem price_available {R : Book} {i r : ℕ}
    (hi : i < R.width) (h : price R i ≤ r) : (canPay R r).testBit i = true := by
  unfold price at h
  split at h
  · rename_i he
    have hr : ¬r < 2 := by omega
    by_cases eq : r = 2 <;> simp [canPay,hr,eq,he,low,Nat.testBit_two_pow_sub_one,hi]
  · have hr : ¬r < 2 := by omega
    have neq : r ≠ 2 := by omega
    simp [canPay,hr,neq,low,Nat.testBit_two_pow_sub_one,hi]

private theorem reject_seek {R : Book} {B : List ℕ} {G : Labels}
    (dis : apart G) (bad : noPaint R B G)
    (d : ℕ) (K : Labels) (P F r z : ℕ)
    (state : ready R B G K P F r) : seek R d P F r z = 0 := by
  induction d generalizing K P F r z with
  | zero => rfl
  | succ d ih =>
    rw [seek]
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    split
    · rename_i good
      obtain ⟨g,hg,hfail⟩ := bad _ good.1
      have hk : g ∈ K := by
        by_contra out
        obtain ⟨i,gi,ip⟩ := state.2.2.1 g hg out
        have hc := congrArg (fun n : ℕ => n.testBit i) good.2
        simp [hfail i gi,ip] at hc
      obtain ⟨i,gi,ifree⟩ := state.2.2.2 g hk
      have bound : price R i ≤ r := by
        rw [gi.2.1]
        exact le_trans (single_le_sum (f := fun g => g.card) (fun _ _ => Nat.zero_le _) hk)
          state.2.1
      apply reject_walk dis ih _ _ _ _ _ _ state
      exact ⟨g,hk,i,gi,by simp [hfail i gi,ifree,price_available gi.1 bound]⟩
    · rfl

/-
Read the base-seven digits from left to right. The two masks record
points and label groups already used by each colour. A recurring group
is allowed precisely when the corresponding bit in H admits it.
-/

private def pHit (R : Book) (H a b : ℕ) : Prop :=
  (bMask a ∩ bMask b).Nonempty ∨ ∃ j < R.width, H.testBit j = false ∧
    (column R a).testBit j = true ∧ (column R b).testBit j = true

private theorem pFlip {R : Book} {H a b : ℕ} (h : pHit R H a b) : pHit R H b a := by
  rcases h with h|⟨j,hj,hh,ha,hb⟩
  · rw [inter_comm] at h
    exact Or.inl h
  · exact Or.inr ⟨j,hj,hh,hb,ha⟩

private def pFree (R : Book) (H used busy x : ℕ) (i : Fin 7) : Prop :=
  (∀ v ∈ bMask x, used.testBit (7*i.val + v.val) = false) ∧
  (∀ j < R.width, H.testBit j = false → (column R x).testBit j = true →
    busy.testBit (R.width*i.val + j) = false)

private theorem pMaskBit {x : ℕ} {v : Fin 7} (h : v ∈ bMask x) :
    x.testBit v.val = true := by
  simpa [bMask, bSel] using h

private theorem pCheck {R : Book} {H used busy x : ℕ} {i : Fin 7}
    (hu : used &&& (x <<< (7*i.val)) = 0)
    (hb : (((busy >>> (R.width*i.val)) &&& column R x) ||| H) = H) :
    pFree R H used busy x i := by
  constructor
  · intro v hv
    have h := congrArg (fun u : ℕ => u.testBit (7*i.val + v.val)) hu
    simpa [pMaskBit hv] using h
  · intro j _ hj hx
    have h := congrArg (fun u : ℕ => u.testBit j) hb
    simpa [hj,hx] using h

private theorem pWeaken {R : Book} {H used busy s t x : ℕ} {i : Fin 7}
    (h : pFree R H (used ||| s) (busy ||| t) x i) : pFree R H used busy x i := by
  constructor
  · intro v hv
    exact (Bool.or_eq_false_iff.mp ((Nat.testBit_or ..) ▸ h.1 v hv)).1
  · intro j hj hH hx
    exact (Bool.or_eq_false_iff.mp ((Nat.testBit_or ..) ▸ h.2 j hj hH hx)).1

private theorem pApart {R : Book} {H used busy x y : ℕ} {i : Fin 7}
    (h : pFree R H (used ||| (x <<< (7*i.val)))
      (busy ||| (column R x <<< (R.width*i.val))) y i) : ¬ pHit R H x y := by
  rintro (⟨v,hv⟩|⟨j,hj,hH,hx,hy⟩)
  · obtain ⟨hx,hy⟩ := mem_inter.mp hv
    have hv' := h.1 v hy
    simp [pMaskBit hx] at hv'
  · have h' := h.2 j hj hH hy
    simp [hx] at h'

private theorem pBuild {R : Book} {B : List ℕ} {H q used busy seen : ℕ}
    (nd : B.Nodup) (inj : Set.InjOn bMask {a | a ∈ B})
    (good : paintCheck R H B q used busy seen = true) :
    ∃ c : Small → Fin 7,
      (∀ x ∈ B, pFree R H used busy x (c (bMask x))) ∧
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → pHit R H a b → c (bMask a) ≠ c (bMask b)) ∧
      (∀ i : Fin 7, seen.testBit i.val = false → ∃ a ∈ B, c (bMask a) = i) := by
  induction B generalizing q used busy seen with
  | nil =>
    have h : seen = 127 := eq_of_beq good
    subst seen
    refine ⟨fun _ => 0, by simp, by simp, ?_⟩
    intro i hi
    have h : ∀ k : Fin 7, (127 : ℕ).testBit k.val = true := by decide
    rw [h i] at hi
    contradiction
  | cons x X ih =>
    let i : Fin 7 := ⟨q % 7, Nat.mod_lt _ (by decide)⟩
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp nd
    have inX : ∀ a ∈ X, a ∈ x :: X := fun a ha => List.mem_cons_of_mem _ ha
    have hX : Set.InjOn bMask {a | a ∈ X} :=
      fun a ha b hb => inj (inX a ha) (inX b hb)
    simp only [paintCheck, Bool.and_eq_true, beq_iff_eq] at good
    obtain ⟨⟨hu,hb⟩,tail⟩ := good
    obtain ⟨c,hfree,hcol,hseen⟩ := ih hn hX tail
    let d := Function.update c (bMask x) i
    have hd : d (bMask x) = i := Function.update_self _ _ _
    have rest : ∀ y ∈ X, d (bMask y) = c (bMask y) := by
      intro y hy
      apply Function.update_of_ne
      intro heq
      have hyx : y = x := inj (inX y hy) (List.mem_cons_self ..) heq
      exact hx (hyx ▸ hy)
    have apart : ∀ y ∈ X, pHit R H x y → d (bMask x) ≠ d (bMask y) := by
      intro y hy hhit heq
      rw [hd,rest y hy] at heq
      have hf := hfree y hy
      rw [← heq] at hf
      exact pApart (i := i) hf hhit
    refine ⟨d,?_,?_,?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · rw [hd]
        exact pCheck hu hb
      · rw [rest a ha]
        exact pWeaken (hfree _ ha)
    · intro a ha0 b hb0 hne hhit
      rcases List.mem_cons.mp ha0 with rfl|ha <;> rcases List.mem_cons.mp hb0 with rfl|hb'
      · exact (hne rfl).elim
      · exact apart b hb' hhit
      · exact (apart a ha (pFlip hhit)).symm
      · rw [rest a ha,rest b hb']
        exact hcol _ ha _ hb' hne hhit
    · intro j hj
      by_cases heq : i = j
      · exact ⟨x,List.mem_cons_self ..,hd.trans heq⟩
      have hbit : (1 <<< i.val : ℕ).testBit j.val = false := by
        rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
        exact decide_eq_false (fun h => heq (Fin.ext h))
      obtain ⟨a,ha,ha'⟩ := hseen j (show (seen ||| (1 <<< i.val)).testBit j.val = false by
        rw [Nat.testBit_or, hj, hbit]; rfl)
      exact ⟨a,inX _ ha,(rest _ ha).trans ha'⟩

private theorem palette_valid {R : Book} {B : List ℕ} {H q : ℕ}
    (nd : B.Nodup) (inj : Set.InjOn bMask {a | a ∈ B})
    (good : paintCheck R H B q 0 0 0 = true) : certifies R B H := by
  obtain ⟨c,_,hcol,hseen⟩ := pBuild nd inj good
  refine ⟨c,?_,?_,?_⟩
  · intro e he b hb hne hm
    rw [bSys,List.mem_toFinset,List.mem_map] at he hb
    obtain ⟨x,hx,rfl⟩ := he
    obtain ⟨y,hy,rfl⟩ := hb
    exact hcol _ hx _ hy (fun h => hne (congrArg bMask h)) (Or.inl hm)
  · intro i
    obtain ⟨a,ha,h⟩ := hseen i (by simp)
    exact ⟨bMask a,List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩),h⟩
  · intro j hj hH a ha b hb hx hy hne
    exact hcol _ ha _ hb (fun h => hne (congrArg bMask h)) (Or.inr ⟨j,hj,hH,hx,hy⟩)

/- The row checker lists disjoint subfamilies. A tag with several blocks
   is represented by the sublist of their masks in the order of the board. -/
private theorem read_removed_column {R : Book} {S : List ℕ} {j : ℕ}
    (h : (S.foldr (fun a z => column R a ||| z) 0).testBit j = true) :
    ∃ a ∈ S, (column R a).testBit j = true := by
  induction S with
  | nil => simp at h
  | cons a S ih =>
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨a, List.mem_cons_self, h⟩
    · obtain ⟨b, hb, ht⟩ := ih h
      exact ⟨b, List.mem_cons_of_mem _ hb, ht⟩

private theorem valid_bundle {S B : List ℕ} (sub : S.Sublist B)
    (hp : S.Pairwise (fun a b => a &&& b = 0)) : S ∈ bundles B := by
  induction sub with
  | slnil => simp [bundles]
  | cons a h ih =>
    rw [bundles]
    exact List.mem_append_left _ (ih hp)
  | @cons_cons S B a h ih =>
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp hp
    rw [bundles]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨S, List.mem_filter.mpr
      ⟨ih ht, List.all_eq_true.mpr (fun b hb => beq_iff_eq.mpr (ha b hb))⟩, rfl⟩)

private theorem separate_masks {a b : ℕ} (ha : a < 128) (hd : Disjoint (bMask a) (bMask b)) :
    a &&& b = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases h : j < 7
  · by_contra he
    have hboth : a.testBit j = true ∧ b.testBit j = true := by
      simpa using Bool.eq_true_of_not_eq_false he
    have hja : (⟨j, h⟩ : Fin 7) ∈ bMask a := by simp [bMask, bSel, hboth.1]
    exact disjoint_left.mp hd hja (by simp [bMask, bSel, hboth.2])
  · have hj : a < 2 ^ j :=
      lt_of_lt_of_le (show a < 2 ^ 7 from ha) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow hj, Bool.false_and]

private theorem locate_start {R : Book} {B S : List ℕ} {i : ℕ}
    (inj : Set.InjOn bMask {a | a ∈ B}) (ht : rowTest R B S i = true)
    (sub : ∀ a ∈ S, a ∈ B) (nd : S.Nodup) :
    known R B (bSys S) i := by
  simp only [rowTest, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at ht
  obtain ⟨⟨⟨hw, hp⟩, hc⟩, hr⟩ := ht
  have hn : (S.map bMask).Nodup := nd.map_on
    (fun a ha b hb eq => inj (sub a ha) (sub b hb) eq)
  refine ⟨hw, ?_, ?_, ?_⟩
  · rw [bSys, List.toFinset_card_of_nodup hn, List.length_map, hp]
  · intro a ha
    rw [hc a ha, List.contains_iff_mem]
    constructor
    · exact fun h => List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, h, rfl⟩)
    · intro h
      obtain ⟨b, hb, eq⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      have hba : b = a := inj (sub b hb) ha eq
      exact hba ▸ hb
  · intro j hj
    rw [hr] at hj
    obtain ⟨a, ha, h⟩ := read_removed_column hj
    exact ⟨a, sub a ha, List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, ha, rfl⟩), h⟩

private theorem locate_row {R : Book} {B : List ℕ}
    (hsmall : ∀ a ∈ B, a < 128) (inj : Set.InjOn bMask {a | a ∈ B}) (ht : allRows R B = true)
    {g : Board} (sub : g ⊆ bSys B) (hd : ∀ e ∈ g, ∀ f ∈ g, e ≠ f → Disjoint e f)
    (h2 : 2 ≤ g.card) : ∃ i, known R B g i := by

  let S := (B.filter fun a => decide (bMask a ∈ g)).dedup
  have hsub : S.Sublist B := (List.dedup_sublist _).trans List.filter_sublist
  have hn : S.Nodup := List.nodup_dedup _
  have hs : ∀ a, a ∈ S ↔ a ∈ B ∧ bMask a ∈ g := by simp [S]
  have hg : bSys S = g := by
    ext e
    constructor
    · intro h
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      exact ((hs a).mp ha).2
    · intro h
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (sub h))
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, (hs a).mpr ⟨ha, h⟩, rfl⟩)
  have hp : S.Pairwise (fun a b => a &&& b = 0) := by
    refine List.Pairwise.imp_of_mem ?_ hn
    intro a b ha hb ne
    obtain ⟨x, y⟩ := (hs a).mp ha
    obtain ⟨z, w⟩ := (hs b).mp hb
    exact separate_masks (hsmall a x) (hd _ y _ w (fun eq => ne (inj x z eq)))
  have hlen : 2 ≤ S.length := by
    rw [← hg, bSys] at h2
    simpa using h2.trans (List.toFinset_card_le _)
  have hm : S ∈ (bundles B).filter (fun s => decide (2 ≤ s.length)) :=
    List.mem_filter.mpr ⟨valid_bundle hsub hp, decide_eq_true hlen⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
  have hi' : (S,i) ∈ entries B := List.mk_mem_zipIdx_iff_getElem?.mpr hi
  have hrow : rowTest R B S i = true := List.all_eq_true.mp ht _ hi'
  rw [← hg]
  exact ⟨i, locate_start inj hrow (fun _ h => hsub.subset h) hn⟩

private theorem maskInj {B : List ℕ} (small : ∀ a ∈ B, a < 128) :
    Set.InjOn bMask {a | a ∈ B} := by
  intro a ha b hb hab
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 7
  · have hp := Finset.ext_iff.mp hab ⟨i,hi⟩
    simpa [bMask,bSel] using hp
  · have ub : 128 ≤ 2^i := by
      change 2^7 ≤ (2 : ℕ)^i
      exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow ((small a ha).trans_le ub),
      Nat.testBit_lt_two_pow ((small b hb).trans_le ub)]

private theorem requires_clash {R : Book} {B : List ℕ} {G : Labels} {H : ℕ}
    (hs : shape (bSys B) G) (hc : certifies R B H) (hn : ¬ bSol (bSys B) G) :
    ∃ g ∈ G.filter (fun g => 2 ≤ g.card), ∀ i, known R B g i → H.testBit i = true := by
  obtain ⟨c,pr,on,ok⟩ := hc
  have conflict : ¬ (∀ g ∈ G, ∀ e ∈ g, ∀ b ∈ g, e ≠ b → c e ≠ c b) :=
    fun clean => hn ⟨c,pr,on,clean,pair_slots (count_slots hs pr on)⟩
  push Not at conflict
  obtain ⟨g,hg,e,eg,f,fg,ne,eq⟩ := conflict
  have sub := hs.2.2.2.1 g hg
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (sub eg))
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (sub fg))
  refine ⟨g,mem_filter.mpr ⟨hg,one_lt_card.mpr ⟨_,eg,_,fg,ne⟩⟩,?_⟩
  intro i gi
  by_cases hp : H.testBit i = false
  · exact (ok i gi.1 hp a ha b hb ((gi.2.2.1 a ha).mpr eg) ((gi.2.2.1 b hb).mpr fg)
      ne eq).elim
  · simpa using hp

private theorem init_blocked {R : Book} {B S : List ℕ} {G : Labels} {r i z : ℕ}
    (inj : Set.InjOn bMask {a | a ∈ B}) (dis : apart G) (bad : noPaint R B G)
    (state : ready R B G G 0 (canPay R r) 12)
    (hS : bSys S ∈ G) (test : initCheck R B S i z = true)
    (eq : r = (bSys S).card) : False := by
  simp only [initCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.contains_iff_mem,bne_iff_ne] at test
  obtain ⟨⟨⟨⟨_,nd⟩,sub⟩,ok⟩,pass⟩ := test
  have link := locate_start inj ok sub nd
  have len : (bSys S).card = S.length := by
    rw [bSys,List.toFinset_card_of_nodup, List.length_map]
    exact nd.map_on (fun _ a _ b => inj (sub _ a) (sub _ b))
  have next := choose_index dis state hS link
  rw [eq,len] at next
  simp only [Nat.zero_or] at next
  exact pass (reject_seek dis bad _ _ _ _ _ z next)

private theorem solved_board {B : List ℕ} {R : Book} {L : List ℕ} {roots : List (ℕ × ℕ)}
    (h : checkBoard B R L roots = true) : bGoal B := by
  simp only [checkBoard,rowsCheck,paintAll,Bool.and_eq_true,decide_eq_true_eq,
    beq_iff_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨pos,nd⟩,small⟩,rows⟩,⟨len,paints⟩⟩,root⟩ := h
  have inj := maskInj small
  intro G hs hr
  by_contra hn
  let K := G.filter (fun g => 2 ≤ g.card)
  have sub : K ⊆ G := filter_subset _ _
  have bad : noPaint R B K := by
    intro i hi
    have li : i < L.length := by omega
    have hi' : (L[i],i) ∈ L.zipIdx :=
      List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem li)
    exact requires_clash hs (palette_valid nd inj (paints _ hi')) hn
  obtain ⟨mem,thin,disG,total⟩ := hs.2.2.2
  have dis : apart K := fun g hg b hb => disG g (sub hg) b (sub hb)
  have budget : (∑ g ∈ K, g.card) ≤ 12 := by
    have pd : (G : Set Board).PairwiseDisjoint id := fun _ hg _ hb ne => disG _ hg _ hb ne
    rw [card_biUnion pd] at total
    exact le_trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)) total
  have prepared (f : ℕ) (permit : ∀ g ∈ K, ∀ i, known R B g i → f.testBit i = true) :
      ready R B K K 0 f 12 := by
    refine ⟨Subset.refl _,budget,fun _ hg no => (no hg).elim,?_⟩
    intro g hg
    obtain ⟨i,gi⟩ := locate_row small inj rows (mem g (sub hg)) (thin g (sub hg))
      (mem_filter.mp hg).2
    exact ⟨i,gi,permit g hg i gi⟩
  rcases hr with empty | trivial | ⟨S,hsS,memb,card⟩
  · have state := prepared (low R.width)
      (fun g _ i gi => by simp [low,Nat.testBit_two_pow_sub_one,gi.1])
    simp only [rootCheck,empty,List.isEmpty,if_true,bne_iff_ne] at root
    exact root (reject_seek dis bad _ _ _ _ _ _ state)
  · obtain ⟨g,hg,_⟩ := bad 0 pos
    exact (trivial g (sub hg)).not_gt (mem_filter.mp hg).2
  · have state := prepared (canPay R (bSys S).card) (fun g hg i gi =>
      price_available gi.1 (gi.2.1.trans_le (card g (sub hg))))
    have nonempty : (bStarts B).isEmpty = false := by
      exact List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hsS)
    simp only [rootCheck,nonempty,Bool.false_eq_true,if_false,List.all_eq_true,
      List.any_eq_true] at root
    obtain ⟨⟨i,z⟩,_,hz⟩ := root S hsS
    obtain ⟨g,hg,_⟩ := bad 0 pos
    have lg : 2 ≤ (bSys S).card := le_trans (mem_filter.mp hg).2 (card g (sub hg))
    exact init_blocked inj dis bad state (mem_filter.mpr ⟨memb,lg⟩) hz rfl

private theorem lift_outside_supply {α : Type} {C : Finset α} {f : Fin 7 → α}
    (hfi : Function.Injective f) (hfC : ∀ i, f i ∈ C)
    (honto : ∀ v ∈ C, ∃ i, f i = v)
    {free : Fin 7 → Fin 7 → Prop} {free' : α → Fin 7 → Prop}
    (hfree : ∀ v i, free v i → free' (f v) i)
    {q : ℕ} (hs : supply univ free q) : supply C free' q := by
  rcases hs with ⟨hv, hk, hz⟩
  refine ⟨?_, ?_, ?_⟩
  · intro v h
    obtain ⟨j, rfl⟩ := honto v h
    obtain ⟨i, hi⟩ := hv j (mem_univ j)
    exact ⟨i, hfree j i hi⟩
  · intro k h6 h4 h2
    obtain ⟨g, hg, hx, hy, hj⟩ := hk k h6 h4 h2
    refine ⟨fun a j => (f (g a j).1, (g a j).2), ?_, ?_, hy, ?_⟩
    · exact fun a j => ⟨hfC _, hfree _ _ (hg a j).2⟩
    · exact fun a => hfi.comp (hx a)
    · intro a j b k h
      have hsnd := congrArg Prod.snd h
      exact hj a j b k (Prod.ext (hfi (congrArg Prod.fst h)) hsnd)
  · intro h i
    obtain ⟨g, hx, hg⟩ := hz h i
    exact ⟨fun j => (f (g j).1, (g j).2), hfi.comp hx,
      fun j => ⟨hfC _, (hg j).2.1, hfree _ _ (hg j).2.2⟩⟩

/-
The 14 rows are built by adjoining one triple to a smaller linear
triple system. Every legal insertion has a successor code whose low
seven base-7 digits describe a vertex permutation. The next digits give
the target row. Lean checks every candidate insertion, the bijectivity
of each permutation, and the pairs completing the resulting systems.
-/

private def nAll : List ℕ :=
  [7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 35, 37, 38, 41, 42, 44, 49, 50, 52, 56, 67, 69, 70, 73, 74, 76, 81, 82, 84, 88, 97, 98, 100, 104, 112]

private def nRows : List (List ℕ) :=
  [[],
   [7],
   [7, 25],
   [7, 56],
   [7, 25, 42],
   [7, 25, 97],
   [7, 25, 98],
   [7, 25, 42, 52],
   [7, 25, 42, 76],
   [7, 25, 42, 84],
   [7, 25, 42, 52, 76],
   [7, 25, 42, 76, 112],
   [7, 25, 42, 52, 76, 82],
   [7, 25, 42, 52, 76, 82, 97]]

private def nCodes : List (List (ℕ × ℕ)) :=
  [[(7, 1624210), (11, 1623916), (13, 1623832), (14, 1623814), (19, 1619800), (21, 1619716), (22, 1619698), (25, 1618834), (26, 1618816), (28, 1618648), (35, 1576582), (37, 1576498), (38, 1576480), (41, 1575616), (42, 1575598), (44, 1575430), (49, 1567384), (50, 1567366), (52, 1567198), (56, 1565728), (67, 1173214), (69, 1173130), (70, 1173112), (73, 1172248), (74, 1172230), (76, 1172062), (81, 1164016), (82, 1163998), (84, 1163830), (88, 1162360), (97, 1091986), (98, 1091968), (100, 1091800), (104, 1090330), (112, 1077982)],
   [(25, 2447753), (26, 2447747), (28, 2447663), (41, 2433347), (42, 2433341), (44, 2433257), (49, 2429231), (50, 2429225), (52, 2429141), (56, 3271296), (73, 2231663), (74, 2231657), (76, 2231573), (81, 2227547), (82, 2227541), (84, 2227457), (88, 3170454), (97, 2184329), (98, 2184323), (100, 2184239), (104, 3141642), (112, 3135468)],
   [(42, 4094839), (44, 4094797), (50, 4092781), (52, 4092739), (74, 3993997), (76, 3993955), (82, 3991939), (84, 3991897), (97, 4918382), (98, 5741925), (100, 5741883), (104, 5736549), (112, 5734491)],
   [(73, 5289963), (74, 5289945), (76, 5289777), (81, 5281731), (82, 5281713), (84, 5281545), (97, 5209701), (98, 5209683), (100, 5209515)],
   [(52, 6565468), (76, 7389011), (82, 7383635), (84, 8212554), (97, 7340399), (100, 8198142), (112, 8190078)],
   [(42, 7340399), (44, 7340231), (50, 7332167), (52, 7331999), (74, 6937031), (76, 6936863), (82, 6928799), (84, 6928631)],
   [(44, 8198058), (52, 8193942), (76, 7996374), (84, 7992258)],
   [(76, 9036097), (82, 9033997), (97, 9005173)],
   [(52, 9036097), (82, 8935213), (97, 8906389), (112, 9859640)],
   [(97, 9811028)],
   [(82, 10683183), (97, 10668771)],
   [],
   [(97, 11506726)],
   []]

private def nRow (i : Fin 14) : Board := bSys (nRows[i.val]?.getD [])

private def nPack (i : Fin 14) := bPacks[i.val]?.getD []

private def nComplete (T : Board) : Board :=
  T ∪ ((univ : Small).powersetCard 2).filter (fun e => ∀ b ∈ T, ¬ e ⊆ b)

private def nCode (i : Fin 14) (a : ℕ) :=
  ((nCodes[i.val]?.getD []).lookup a).getD 0

private def nPoint (z : ℕ) (v : Fin 7) : Fin 7 :=
  ⟨(z / 7^v.val) % 7, Nat.mod_lt _ (by decide)⟩

private def nDest (z : ℕ) : Fin 14 :=
  ⟨(z / 823543) % 14, Nat.mod_lt _ (by decide)⟩

private abbrev nPass (i : Fin 14) (a : ℕ) : Prop :=
  let z := nCode i a
  (univ.image (nPoint z) = univ) ∧
  (insert (bMask a) (nRow i)).image (fun e => e.image (nPoint z)) = nRow (nDest z)

set_option maxHeartbeats 800000 in
private theorem nExhaust : bSys nAll = (univ : Small).powersetCard 3 := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem nClosed : ∀ i : Fin 14, nPack i ∈ bPacks ∧ nComplete (nRow i) = bSys (nPack i) := by
  decide +kernel

set_option maxHeartbeats 5000000 in
private theorem nNext : ∀ i : Fin 14, ∀ a ∈ nAll,
    (∀ b ∈ nRow i, (bMask a ∩ b).card ≤ 1) → nPass i a := by
  decide +kernel

private theorem nClassify (T : Board) (ht : ∀ e ∈ T, e.card = 3) (hl : linear T) :
    ∃ (p : Equiv.Perm (Fin 7)) (i : Fin 14), T.image (Finset.map p.toEmbedding) = nRow i := by
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨Equiv.refl _, 0, by rw [image_empty]; decide⟩
  | @insert x T hx ih =>
    have hm : ∀ b ∈ T, b ∈ insert x T := fun _ hb => mem_insert_of_mem hb
    obtain ⟨p,i,hp⟩ := ih (fun b hb => ht b (hm b hb))
      (fun b hb c hc => hl b (hm b hb) c (hm c hc))
    have hs : x.map p.toEmbedding ∈ bSys nAll := by
      rw [nExhaust, mem_powersetCard, Finset.card_map]
      exact ⟨subset_univ _, ht _ (mem_insert_self _ _)⟩
    rw [bSys, List.mem_toFinset, List.mem_map] at hs
    obtain ⟨a,ha,hax⟩ := hs
    have hf : ∀ b ∈ nRow i, (bMask a ∩ b).card ≤ 1 := by
      rw [← hp, hax]
      intro b hb
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hb
      rw [← Finset.map_inter, Finset.card_map]
      exact hl x (mem_insert_self _ _) c (hm c hc) (fun h => hx (h.symm ▸ hc))
    obtain ⟨hu,hv⟩ := nNext i a ha hf
    let z := nCode i a
    have surj : Function.Surjective (nPoint z) := by
      intro v
      have hm' : v ∈ univ.image (nPoint z) := by rw [hu]; exact mem_univ _
      obtain ⟨u,_,h⟩ := mem_image.mp hm'
      exact ⟨u,h⟩
    let q := Equiv.ofBijective _ (Finite.surjective_iff_bijective.mp surj)
    refine ⟨p.trans q, nDest z, ?_⟩
    have comp : (insert x T).image (Finset.map (p.trans q).toEmbedding) =
        ((insert x T).image (Finset.map p.toEmbedding)).image (Finset.map q.toEmbedding) := by
      rw [image_image]
      exact image_congr (fun b _ => (Finset.map_map p.toEmbedding q.toEmbedding b).symm)
    rw [comp, image_insert, hp, ← hax, funext (Finset.map_eq_image q.toEmbedding)]
    exact hv

private theorem nRecover {D : Board} (hs : ∀ e ∈ D, e.card = 2 ∨ e.card = 3)
    (hl : linear D) (hcov : ∀ i j : Fin 7, i ≠ j → ∃ e ∈ D, i ∈ e ∧ j ∈ e)
    (p : Equiv.Perm (Fin 7)) :
    D.image (Finset.map p.toEmbedding) =
      nComplete ((D.filter fun e => e.card = 3).image (Finset.map p.toEmbedding)) := by
  ext e
  rw [nComplete, mem_union]
  constructor
  · intro he
    obtain ⟨b,hb,rfl⟩ := mem_image.mp he
    rcases hs b hb with h|h
    · right
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by rw [Finset.card_map,h]⟩,?_⟩
      intro t ht hsub
      obtain ⟨c,hc,rfl⟩ := mem_image.mp ht
      obtain ⟨hc,hc'⟩ := mem_filter.mp hc
      have ne : b ≠ c := fun heq => by rw [heq,hc'] at h; contradiction
      have hi := hl b hb c hc ne
      rw [inter_eq_left.mpr (map_subset_map.mp hsub),h] at hi
      omega
    · exact Or.inl (mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,h⟩,rfl⟩)
  · rintro (he|he)
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp he
      exact mem_image.mpr ⟨b,(mem_filter.mp hb).1,rfl⟩
    obtain ⟨he,hn⟩ := mem_filter.mp he
    have h2 := (mem_powersetCard.mp he).2
    obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp h2
    obtain ⟨b,hb,hi,hj⟩ := hcov _ _ (p.symm.injective.ne hij)
    have hsub : ({i,j} : Small) ⊆ b.map p.toEmbedding := by
      intro u hu
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl|rfl
      · exact mem_map.mpr ⟨_,hi,p.apply_symm_apply _⟩
      · exact mem_map.mpr ⟨_,hj,p.apply_symm_apply _⟩
    rcases hs b hb with h|h
    · exact mem_image.mpr ⟨b,hb,(eq_of_subset_of_card_le hsub (by rw [Finset.card_map,h,h2])).symm⟩
    · exact (hn _ (mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,h⟩,rfl⟩) hsub).elim

private theorem normal_board {D : Board}
    (hs : ∀ e ∈ D, e.card = 2 ∨ e.card = 3) (hl : linear D)
    (hcov : ∀ i j : Fin 7, i ≠ j → ∃ e ∈ D, i ∈ e ∧ j ∈ e) :
    ∃ (p : Equiv.Perm (Fin 7)) (B : List ℕ), B ∈ bPacks ∧
      D.image (Finset.map p.toEmbedding) = bSys B := by
  obtain ⟨p,i,hp⟩ := nClassify (D.filter fun e => e.card = 3)
    (fun _ he => (mem_filter.mp he).2)
    (fun e he b hb => hl e (mem_filter.mp he).1 b (mem_filter.mp hb).1)
  refine ⟨p,nPack i,(nClosed i).1,?_⟩
  rw [nRecover hs hl hcov p,hp,(nClosed i).2]

/- The two largest boards consist of all pairs, or a single triple
together with the pairs outside its internal triangle. To normalize
a largest nonsingleton label it suffices to fix that triple setwise. -/
private def oBoard (T : Small) : Board :=
  ((univ : Small).powersetCard 2).filter (fun s => ¬s ⊆ T) ∪
    (if T = ∅ then ∅ else {T})

private def oRows (B : List ℕ) : List (List ℕ) :=
  (B.sublistsLen 2 ++ B.sublistsLen 3).filter fun xs =>
    decide (xs.Pairwise fun x y => (x &&& y) % 128 = 0)

private def oPt (p : ℕ) (i : Fin 7) : Fin 7 :=
  ⟨(p / (7^i.val)) % 7, Nat.mod_lt _ (by decide)⟩

private def oMove (p a : ℕ) : ℕ :=
  (bSel a).foldr (fun i s => 2^(oPt p i).val ||| s) 0

private def oTest (B : List ℕ) (t : ℕ) (l : List ℕ) (p : ℕ) : Bool :=
  decide (((List.finRange 7).map (oPt p)).Nodup) &&
    (oMove p t == t) && (bStarts B).contains (l.map (oMove p))

private def oAudit (B : List ℕ) (t : ℕ) : List (List ℕ) → List ℕ → Bool
  | [], [] => true
  | l::ls, p::ps => oTest B t l p && oAudit B t ls ps
  | _, _ => false

private def oConf (B : List ℕ) (t : ℕ) (Z : List ℕ) : Bool :=
  decide (bSys B = oBoard (bMask t)) && decide (B.map bMask).Nodup &&
    oAudit B t (oRows B) Z

private def oB21 : List ℕ := [3, 5, 9, 17, 33, 65, 6, 10, 18, 34, 66, 12, 20, 36, 68, 24, 40, 72, 48, 80, 96]
private def oZ21 : List ℕ :=
  [173205,374889,389295,174969,183201,226419,376653,384885,730629,391059,456915,759441,
   401349,458973,761499,175179,183411,226629,184293,227511,231627,376863,385095,730839,
   385977,731721,735837,391269,457125,759651,458007,760533,793461,401559,459183,761709,
   466239,768765,797577,402735,460359,762885,466533,769059,797871,175203,183435,226653,
   184317,227535,231651,184401,227619,231735,232029,376887,385119,730863,386001,731745,
   735861,386085,731829,735945,736239,391293,457149,759675,458031,760557,793485,458115,
   760641,793569,793863,401583,459207,761733,466263,768789,797601,466347,768873,797685,
   800037,402759,460383,762909,466557,769083,797895,467229,769755,798567,800625,402885,
   460509,763035,466683,769209,798021,467271,769797,798609,800667,181551,210363,212421,
   383235,613731,615789,440859,642543,659007,447033,648717,663123,447327,649011,663417,
   181587,210399,212457,181755,182343,184401,210567,211155,227619,212625,217329,231735,
   213507,217623,232029,383271,613767,615825,383439,384027,386085,613935,614523,731829,
   615993,620697,735945,616875,620991,736239,440895,642579,659043,441063,441651,458115,
   642747,643335,760641,659211,692727,793569,660093,693021,793863,447069,648753,663159,
   447237,451941,466347,648921,653625,768873,663327,696843,797685,670383,699195,800037,
   447363,649047,663453,448707,452823,467229,650391,654507,769755,664797,697725,798567,
   670971,699783,800625,447573,649257,663663,448749,452865,467271,650433,654549,769797,
   664839,697767,798609,671013,699825,800667]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem oCheck21 : oConf oB21 0 oZ21 = true := by decide +kernel

private def oB19 : List ℕ := [7, 9, 17, 33, 65, 10, 18, 34, 66, 12, 20, 36, 68, 24, 40, 72, 48, 80, 96]
private def oZ19 : List ℕ :=
  [584577,786261,800667,448659,452775,467181,650343,654459,769707,664749,697677,798519,
   670923,699735,800577,448743,452859,467265,436347,465159,467217,650427,654543,769791,
   537189,767685,769743,664833,697761,798603,580407,782091,798555,671007,699819,800661,
   584523,786207,800613,448749,452865,467271,436359,465171,467229,436401,465213,467271,
   650433,654549,769797,537201,767697,769755,537243,767739,769797,664839,697767,798609,
   580419,782103,798567,580461,782145,798609,671013,699825,800667,584535,786219,800625,
   584577,786261,800667,537243,580461,782145,584577,786261,800667,436347,465159,467217,
   537189,767685,769743,580407,782091,798555,584523,786207,800613,436359,465171,467229,
   436401,434343,436401,465213,448749,465213,467271,452865,467271,537201,767697,769755,
   537243,535185,537243,767739,650433,767739,769797,654549,769797,580419,782103,798567,
   580461,563997,580461,782145,664839,782145,798609,697767,798609,584535,786219,800625,
   584577,570171,584577,786261,671013,786261,800667,699825,800667,584577,786261,800667]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem oCheck19 : oConf oB19 7 oZ19 = true := by decide +kernel

private abbrev oAction (p : Equiv.Perm (Fin 7)) (D : Board) :=
  D.image (Finset.map p.toEmbedding)

private theorem oShape (p : Equiv.Perm (Fin 7)) {D : Board} {G : Labels}
    (h : shape D G) : shape (oAction p D) (G.image (oAction p)) := by
  obtain ⟨size,line,cover,sub,within,apart,cap⟩ := h
  have inj := Finset.map_injective p.toEmbedding
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro e he
    obtain ⟨b,hb,rfl⟩ := mem_image.mp he
    simpa using size b hb
  · intro e he b hb ne
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    rw [← map_inter,card_map]
    exact line x hx y hy (fun eq => ne (by rw [eq]))
  · intro i j ne
    obtain ⟨e,he,hi,hj⟩ := cover (p.symm i) (p.symm j) (p.symm.injective.ne ne)
    exact ⟨_,mem_image_of_mem _ he,
      mem_map.mpr ⟨_,hi,p.apply_symm_apply i⟩,
      mem_map.mpr ⟨_,hj,p.apply_symm_apply j⟩⟩
  · intro g hg
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hg
    exact image_mono _ (sub b hb)
  · intro g hg e he b hb ne
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hg
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact (disjoint_map _).mpr (within k hk x hx y hy (fun eq => ne (by rw [eq])))
  · intro g hg k hk ne
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hk
    exact (disjoint_image inj).mpr (apart x hx y hy (fun eq => ne (by rw [eq])))
  · have bound : (G.image (oAction p)).biUnion id ⊆ oAction p (G.biUnion id) := by
      intro e he
      obtain ⟨g,hg,h⟩ := mem_biUnion.mp he
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact mem_image_of_mem _ (mem_biUnion.mpr ⟨x,hx,hy⟩)
    exact (card_le_card bound).trans (card_image_le.trans cap)

private theorem oBack (p : Equiv.Perm (Fin 7)) {D : Board} {G : Labels}
    (h : bSol (oAction p D) (G.image (oAction p))) : bSol D G := by
  obtain ⟨c,ok,sur,unique,give⟩ := h
  have inj := Finset.map_injective p.toEmbedding
  refine ⟨fun e => c (e.map p.toEmbedding),?_,?_,?_,?_⟩
  · intro e he b hb ne meet
    apply ok _ (mem_image_of_mem _ he) _ (mem_image_of_mem _ hb) (inj.ne ne)
    obtain ⟨v,hv⟩ := meet
    rw [← map_inter]
    exact ⟨_,mem_map_of_mem _ hv⟩
  · intro i
    obtain ⟨e,he,hi⟩ := sur i
    obtain ⟨b,hb,rfl⟩ := mem_image.mp he
    exact ⟨b,hb,hi⟩
  · intro g hg e he b hb ne
    exact unique _ (mem_image_of_mem _ hg) _ (mem_image_of_mem _ he)
      _ (mem_image_of_mem _ hb) (inj.ne ne)
  · have same : ((oAction p D).filter (fun e => e.card = 3)).card =
        (D.filter (fun e => e.card = 3)).card := by
      unfold oAction
      rw [Finset.filter_image,card_image_of_injective _ inj]
      simp
    rw [same] at give
    refine lift_outside_supply (f:=p.symm) p.symm.injective (fun _ => mem_univ _)
      (fun v _ => ⟨p v,p.symm_apply_apply v⟩) ?_ give
    intro v i free e he hve
    exact free _ (mem_image_of_mem _ he) (mem_map.mpr ⟨_,hve,p.apply_symm_apply v⟩)

private theorem oBit {i : Fin 7} {a : ℕ} : i ∈ bMask a ↔ a.testBit i.val = true := by
  simp [bMask,bSel]

private theorem oApart {a b : ℕ} (h : Disjoint (bMask a) (bMask b)) :
    (a &&& b) % 128 = 0 := by
  change (a &&& b) % (2^7) = 0
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,Nat.testBit_and]
  by_cases hi : i < 7
  · by_cases ha : a.testBit i = true
    · have hb : b.testBit i ≠ true := fun e =>
        disjoint_left.mp h ((oBit (i:=⟨i,hi⟩)).mpr ha) ((oBit (i:=⟨i,hi⟩)).mpr e)
      simp [hi,ha,Bool.eq_false_iff.mpr hb]
    · simp [Bool.eq_false_iff.mpr ha]
  · simp [hi]

private theorem oChoose {B : List ℕ} {g : Board} (nodup : (B.map bMask).Nodup)
    (hg : g ⊆ bSys B) (large : 2 ≤ g.card)
    (size : ∀ e ∈ g, 2 ≤ e.card)
    (apart : ∀ e ∈ g, ∀ f ∈ g, e ≠ f → Disjoint e f) :
    ∃ l ∈ oRows B, bSys l = g := by
  let l := B.filter fun x => decide (bMask x ∈ g)
  have sub : List.Sublist l B := List.filter_sublist
  have nd : (l.map bMask).Nodup := nodup.sublist (sub.map _)
  have good : ∀ x ∈ l, bMask x ∈ g :=
    fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have found : bSys l = g := by
    ext s
    constructor
    · intro hs
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
      exact good _ hx
    · intro hs
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hg hs))
      exact List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨x,List.mem_filter.mpr ⟨hx,decide_eq_true hs⟩,rfl⟩)
  have len : g.card = l.length := by
    rw [← found,bSys,List.toFinset_card_of_nodup nd,List.length_map]
  have upper : g.card * 2 ≤ 7 := by
    have pw : (↑g : Set Small).PairwiseDisjoint id := fun a ha b hb h => apart a ha b hb h
    calc
      _ = ∑ _e ∈ g, (2:ℕ) := by simp
      _ ≤ ∑ e ∈ g, (id e).card := sum_le_sum size
      _ = (g.biUnion id).card := (card_biUnion pw).symm
      _ ≤ 7 := by simpa using card_le_univ (g.biUnion id)
  refine ⟨l,List.mem_filter.mpr ⟨?_,decide_eq_true ?_⟩,found⟩
  · rw [List.mem_append,List.mem_sublistsLen,List.mem_sublistsLen]
    rcases (show l.length = 2 ∨ l.length = 3 by omega) with h|h
    · exact Or.inl ⟨sub,h⟩
    · exact Or.inr ⟨sub,h⟩
  · refine (List.Nodup.of_map _ nd).pairwise_of_forall_ne ?_
    intro a ha b hb ne
    exact oApart (apart _ (good _ ha) _ (good _ hb)
      (fun eq => ne (List.inj_on_of_nodup_map nd ha hb eq)))

private theorem oFixed {T : Small} (p : Equiv.Perm (Fin 7))
    (ht : T.map p.toEmbedding = T) :
    oAction p (oBoard T) = oBoard T := by
  have inj := map_injective p.toEmbedding
  apply eq_of_subset_of_card_le
  · intro e he
    obtain ⟨s,hs,rfl⟩ := mem_image.mp he
    rcases mem_union.mp hs with pair|triple
    · obtain ⟨two,no⟩ := mem_filter.mp pair
      refine mem_union.mpr (Or.inl (mem_filter.mpr ⟨?_,?_⟩))
      · exact mem_powersetCard.mpr ⟨subset_univ _,by
          rw [card_map]; exact (mem_powersetCard.mp two).2⟩
      · exact fun sub => no (map_subset_map.mp (by rwa [ht] : s.map p.toEmbedding ⊆ T.map p.toEmbedding))
    · apply mem_union.mpr
      right
      split at triple
      · simp at triple
      · rename_i ne
        rw [if_neg ne,mem_singleton.mp triple,ht]
        exact mem_singleton_self _
  · unfold oAction
    exact (card_image_of_injective _ inj).symm.le

private theorem oFind {B : List ℕ} {t : ℕ} {l : List ℕ} {X : List (List ℕ)}
    {Z : List ℕ} (good : oAudit B t X Z) (hl : l ∈ X) :
    ∃ p, oTest B t l p := by
  induction X generalizing Z with
  | nil => simp at hl
  | cons y ys ih =>
    cases Z with
    | nil => simp [oAudit] at good
    | cons p ps =>
      simp only [oAudit,Bool.and_eq_true] at good
      obtain ⟨check,tail⟩ := good
      rcases List.mem_cons.mp hl with eq|hl
      · exact ⟨p,eq.symm ▸ check⟩
      · exact ih tail hl

private theorem oMoveBit (p a : ℕ) (i : Fin 7) :
    (oMove p a).testBit i.val ↔ ∃ j ∈ bSel a, oPt p j = i := by
  unfold oMove
  generalize bSel a = S
  induction S with
  | nil => simp
  | cons j S ih =>
    have hbit : ((2:ℕ)^(oPt p j).val).testBit i.val = true ↔ oPt p j = i := by
      simp [Nat.testBit_two_pow, Fin.ext_iff]
    simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih, hbit, List.mem_cons]
    constructor
    · rintro (h | ⟨k,hk,he⟩)
      · exact ⟨j,Or.inl rfl,h⟩
      · exact ⟨k,Or.inr hk,he⟩
    · rintro ⟨k,rfl|hk,he⟩
      · exact Or.inl he
      · exact Or.inr ⟨k,hk,he⟩

private theorem oUse {B : List ℕ} {t p : ℕ} {l : List ℕ}
    (ht : bSys B = oBoard (bMask t)) (h : oTest B t l p) :
    ∃ (π : Equiv.Perm (Fin 7)) (S : List ℕ), S ∈ bStarts B ∧
      oAction π (bSys B) = bSys B ∧ oAction π (bSys l) = bSys S := by
  unfold oTest at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.contains_iff_mem] at h
  obtain ⟨⟨nd,fixT⟩,mem⟩ := h
  have inj : Function.Injective (oPt p) :=
    fun _ _ h => List.inj_on_of_nodup_map nd (by simp) (by simp) h
  let π := Equiv.ofBijective (oPt p) (Finite.injective_iff_bijective.mp inj)
  have moved (n : ℕ) : bMask (oMove p n) = (bMask n).map π.toEmbedding := by
    ext i
    rw [oBit,oMoveBit,Finset.mem_map]
    simp only [bMask,List.mem_toFinset]
    rfl
  refine ⟨π,_,mem,?_,?_⟩
  · rw [ht]
    apply oFixed
    rw [← moved,fixT]
  · ext e
    simp only [oAction,Finset.mem_image,bSys,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨x,⟨a,ha,rfl⟩,rfl⟩
      exact ⟨_,⟨a,ha,rfl⟩,moved a⟩
    · rintro ⟨x,⟨a,ha,rfl⟩,rfl⟩
      exact ⟨_,⟨a,ha,rfl⟩,(moved a).symm⟩

private theorem oFocused {B : List ℕ} {G : Labels} {t : ℕ} {Z : List ℕ}
    (check : oConf B t Z) (goal : bGoal B) (good : shape (bSys B) G) :
    bSol (bSys B) G := by
  by_cases trivial : ∀ g ∈ G, g.card ≤ 1
  · exact goal G good (Or.inr (Or.inl trivial))
  push Not at trivial
  obtain ⟨g0,h0,lo⟩ := trivial
  obtain ⟨g,hg,largest⟩ := Finset.exists_max_image G Finset.card ⟨g0,h0⟩
  have large := lo.trans_le (largest _ h0)
  unfold oConf at check
  simp only [Bool.and_eq_true,decide_eq_true_eq] at check
  obtain ⟨⟨ht,nd⟩,acc⟩ := check
  have old := good
  obtain ⟨size,_,_,sub,apart,_⟩ := old
  have two (e : Small) (he : e ∈ g) : 2 ≤ e.card := by
    have := size e (sub g hg he)
    omega
  obtain ⟨l,hl,eq⟩ := oChoose nd (sub g hg) large two (apart g hg)
  obtain ⟨p,hp⟩ := oFind acc hl
  obtain ⟨π,S,hs,aut,rep⟩ := oUse ht hp
  rw [eq] at rep
  have hnew := oShape π good
  rw [aut] at hnew
  refine oBack π ?_
  rw [aut]
  refine goal _ hnew (Or.inr (Or.inr ⟨S,hs,mem_image.mpr ⟨g,hg,rep⟩,?_⟩))
  intro b hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  rw [← rep]
  unfold oAction
  rw [card_image_of_injective _ (map_injective _),card_image_of_injective _ (map_injective _)]
  exact largest x hx

private theorem oGoals (h : ∀ B ∈ bPacks, bGoal B) {B : List ℕ} (hb : B ∈ bPacks)
    {G : Labels} (good : shape (bSys B) G) : bSol (bSys B) G := by
  have split : ∀ b ∈ bPacks, bStarts b = [] ∨ b = oB21 ∨ b = oB19 := by decide +kernel
  have goal := h B hb
  rcases split B hb with done|rfl|rfl
  · exact goal G good (Or.inl done)
  · exact oFocused oCheck21 goal good
  · exact oFocused oCheck19 goal good


private theorem to_table (h : ∀ B ∈ bPacks, bGoal B) : table := by
  intro D G good
  obtain ⟨π,B,hB,hπ⟩ := normal_board good.1 good.2.1 good.2.2.1
  have perm := oShape π good
  apply oBack π
  change oAction π D = bSys B at hπ
  rw [hπ] at perm ⊢
  exact oGoals h hB perm

/- A bijection onto the outside points pulls the external blocks back to seven points.
   Keep the original six points as tags, so intersecting at a deleted point still
   forces two different colors. -/
private theorem project_seven (htab : table) {L : Family} {A C : Block} {E : Family}
    (hA : A.card = 6) (hC : C = Aᶜ) (ha : A ∈ L)
    (hl : linear L) (he : E = extBlocks L C) (hsz : ∀ e ∈ E, (e ∩ C).card ≤ 3)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : (L.filter fun e => 3 ≤ e.card).card ≤ 13) :
    ∃ c : Block → Fin 7, proper E c ∧ (∀ i, ∃ e ∈ E, c e = i) ∧
      supply C (vacant E c) (E.filter (fun e => (e ∩ C).card = 3)).card := by
  have h7 : Fintype.card ↥C = 7 := by simp [hC, hA]
  let b : Fin 7 ≃ ↥C := (Fintype.equivFinOfCardEq h7).symm
  let f : Fin 7 → Fin 13 := fun j => (b j).1
  have hfi : Function.Injective f := fun _ _ h => b.injective (Subtype.ext h)
  have hfC : ∀ j, f j ∈ C := fun j => (b j).2
  have honto : ∀ v ∈ C, ∃ j, f j = v := by
    intro v hv
    exact ⟨b.symm ⟨v, hv⟩, congrArg Subtype.val (b.apply_symm_apply ⟨v, hv⟩)⟩
  have hnot : ∀ j, f j ∉ A := by
    intro j
    have hj := hfC j
    rwa [hC, mem_compl] at hj
  let proj : Block → Small := fun e => univ.filter fun j => f j ∈ e
  have hp : ∀ e j, j ∈ proj e ↔ f j ∈ e := by simp [proj]
  have hcard : ∀ e, (proj e).card = (e ∩ C).card := by
    intro e
    have eq : (proj e).image f = e ∩ C := by
      ext v
      constructor
      · intro hv
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
        exact mem_inter.mpr ⟨(hp e j).mp hj, hfC j⟩
      · intro hv
        obtain ⟨hj, hc⟩ := mem_inter.mp hv
        obtain ⟨j, rfl⟩ := honto v hc
        exact mem_image.mpr ⟨j, (hp e j).mpr hj, rfl⟩
    rw [← eq, card_image_of_injective _ hfi]
  have hE : ∀ e ∈ E, e ∈ L ∧ 2 ≤ (e ∩ C).card := by
    rw [he]
    exact fun _ h => mem_filter.mp h
  have hne : ∀ e ∈ E, e ≠ A := by
    rintro e h rfl
    have hmin := (hE e h).2
    simp [hC] at hmin
  have heq : ∀ e ∈ E, ∀ d ∈ E, e ≠ d → (proj e ∩ proj d).card ≤ 1 := by
    intro e x d y h
    apply card_le_one_iff.mpr
    intro j k hj hk
    rw [mem_inter, hp, hp] at hj hk
    exact hfi (card_le_one_iff.mp (hl e (hE e x).1 d (hE d y).1 h)
      (mem_inter.mpr hj) (mem_inter.mpr hk))
  have hinj : Set.InjOn proj ↑E := by
    intro e x d y h
    by_contra ne
    have ht := heq e x d y ne
    rw [← h, inter_self, hcard] at ht
    exact (Nat.not_succ_le_self 1) (le_trans (hE e x).2 ht)
  let group : Fin 13 → Board := fun a => (E.filter fun e => a ∈ e).image proj
  let D := E.image proj
  let G := A.image group
  have hs : shape D G := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro s h
      obtain ⟨e, x, rfl⟩ := mem_image.mp h
      rw [hcard]
      have h2 := (hE e x).2
      have h3 := hsz e x
      omega
    · intro s x t y ne
      obtain ⟨e, he', rfl⟩ := mem_image.mp x
      obtain ⟨d, hd', rfl⟩ := mem_image.mp y
      exact heq e he' d hd' (fun h => ne (congrArg proj h))
    · intro i j h
      obtain ⟨e, x, hi, hj⟩ := hcov _ _ (hfi.ne h)
      have h2 : 2 ≤ (e ∩ C).card :=
        one_lt_card.mpr ⟨f i, mem_inter.mpr ⟨hi, hfC i⟩,
          f j, mem_inter.mpr ⟨hj, hfC j⟩, hfi.ne h⟩
      have hE' : e ∈ E := by rw [he]; exact mem_filter.mpr ⟨x, h2⟩
      exact ⟨proj e, mem_image_of_mem proj hE', (hp e i).mpr hi, (hp e j).mpr hj⟩
    · intro g hg s x
      obtain ⟨a, _, rfl⟩ := mem_image.mp hg
      obtain ⟨e, z, rfl⟩ := mem_image.mp x
      exact mem_image_of_mem proj (mem_filter.mp z).1
    · intro g hg s x t y h
      obtain ⟨a, htag, rfl⟩ := mem_image.mp hg
      obtain ⟨e, z, rfl⟩ := mem_image.mp x
      obtain ⟨d, w, rfl⟩ := mem_image.mp y
      obtain ⟨he', h1⟩ := mem_filter.mp z
      obtain ⟨hd', h2⟩ := mem_filter.mp w
      have bound := hl _ (hE e he').1 _ (hE d hd').1 (fun eq => h (congrArg proj eq))
      apply disjoint_left.mpr
      intro j hj hj'
      have hja : f j = a := card_le_one_iff.mp bound
        (mem_inter.mpr ⟨(hp e j).mp hj, (hp d j).mp hj'⟩) (mem_inter.mpr ⟨h1, h2⟩)
      exact hnot j (hja.symm ▸ htag)
    · intro g hg k hk h
      obtain ⟨a, ha', rfl⟩ := mem_image.mp hg
      obtain ⟨u, hu', rfl⟩ := mem_image.mp hk
      apply disjoint_left.mpr
      intro s x y
      obtain ⟨e, z, rfl⟩ := mem_image.mp x
      obtain ⟨d, w, eq⟩ := mem_image.mp y
      obtain ⟨he', h1⟩ := mem_filter.mp z
      obtain ⟨hd', h2⟩ := mem_filter.mp w
      have hde : d = e := hinj hd' he' eq
      subst d
      have bound := hl _ (hE e he').1 _ ha (hne e he')
      have hau : a = u := card_le_one_iff.mp bound
        (mem_inter.mpr ⟨h1, ha'⟩) (mem_inter.mpr ⟨h2, hu'⟩)
      exact h (congrArg group hau)
    · let T := L.filter (fun e => 3 ≤ e.card)
      have hta : A ∈ T := mem_filter.mpr ⟨ha, by omega⟩
      have hsub : G.biUnion id ⊆ (T.erase A).image proj := by
        intro s h
        obtain ⟨g, hg, x⟩ := mem_biUnion.mp h
        obtain ⟨a, ha', rfl⟩ := mem_image.mp hg
        obtain ⟨e, z, rfl⟩ := mem_image.mp x
        obtain ⟨he', ha''⟩ := mem_filter.mp z
        have hn : a ∉ e ∩ C := by simp [hC, ha']
        have sub : insert a (e ∩ C) ⊆ e :=
          insert_subset ha'' inter_subset_left
        have bound := card_le_card sub
        rw [card_insert_of_notMem hn] at bound
        have hmin := (hE e he').2
        exact mem_image.mpr ⟨e, mem_erase.mpr ⟨hne e he',
          mem_filter.mpr ⟨(hE e he').1, by omega⟩⟩, rfl⟩
      refine le_trans (card_le_card hsub) (le_trans card_image_le ?_)
      rw [card_erase_of_mem hta]
      exact Nat.sub_le_sub_right hmax 1
  obtain ⟨c, hc, hall, hr, hsupply⟩ := htab D G hs
  refine ⟨fun e => c (proj e), ?_, ?_, ?_⟩
  · intro e x d y h hemeet
    obtain ⟨v, hv⟩ := hemeet
    obtain ⟨hv1, hv2⟩ := mem_inter.mp hv
    have ne : proj e ≠ proj d := fun eq => h (hinj x y eq)
    by_cases htag : v ∈ A
    · exact hr _ (mem_image_of_mem group htag) _
        (mem_image_of_mem proj (mem_filter.mpr ⟨x, hv1⟩)) _
        (mem_image_of_mem proj (mem_filter.mpr ⟨y, hv2⟩)) ne
    · have hvC : v ∈ C := by rwa [hC, mem_compl]
      obtain ⟨j, rfl⟩ := honto v hvC
      exact hc _ (mem_image_of_mem proj x) _ (mem_image_of_mem proj y) ne
        ⟨j, mem_inter.mpr ⟨(hp e j).mpr hv1, (hp d j).mpr hv2⟩⟩
  · intro i
    obtain ⟨s, hx, hx'⟩ := hall i
    obtain ⟨e, he', rfl⟩ := mem_image.mp hx
    exact ⟨e, he', hx'⟩
  · have ht : (D.filter fun e => e.card = 3).card =
        (E.filter fun e => (e ∩ C).card = 3).card := by
      unfold D
      rw [filter_image, card_image_of_injOn (hinj.mono (coe_subset.mpr (filter_subset _ _)))]
      simp only [hcard]
    rw [ht] at hsupply
    refine lift_outside_supply hfi hfC honto ?_ hsupply
    exact fun j i h e x hj => h (proj e) (mem_image_of_mem proj x) ((hp e j).mpr hj)

/- A free color at v is used on a block meeting C in at least two points.
Set aside one of its points y. If every a were blocked, both previous
assignments and blocking blocks could be injected into the five points
of C other than v and y, one point for each of the six choices of a. -/
private theorem slot_available {A C : Block} {E : Family} {c : Block → Fin 7}
    (hA : A.card = 6) (hC : C.card = 7)
    (he : ∀ e ∈ E, 2 ≤ (e ∩ C).card) (ht : ∀ e ∈ E, (e ∩ A).card ≤ 1)
    (hc : proper E c) (hon : ∀ i, ∃ e ∈ E, c e = i)
    {U : Gifts} (hu : valid A C E c U) {v : Fin 13} (hv : v ∈ C)
    (none : ∀ a i, (a,v,i) ∉ U) {i : Fin 7} (free : vacant E c v i) :
    ∃ a ∈ A, vacant E c a i ∧ ∀ w, (a,w,i) ∉ U := by
  obtain ⟨t,tm,ct⟩ := hon i
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (t ∩ C).card from lt_of_lt_of_le (by decide) (he t tm))
  obtain ⟨yt,yc⟩ := mem_inter.mp hy
  have yv : y ≠ v := by
    intro e
    exact free t tm (e ▸ yt) ct
  let D := (C.erase v).erase y
  have nd : D.card = 5 := by
    unfold D
    rw [card_erase_of_mem (mem_erase.mpr ⟨yv,yc⟩),card_erase_of_mem hv,hC]
  by_contra bad
  have choose_point : ∀ a ∈ A, ∃ w, w ∈ D ∧
      ((a,w,i) ∈ U ∨ ∃ e ∈ E, c e = i ∧ a ∈ e ∧ w ∈ e) := by
    intro a ha
    by_cases busy : ∃ e ∈ E, a ∈ e ∧ c e = i
    · obtain ⟨e,em,ae,ce⟩ := busy
      obtain ⟨w,hw,wy⟩ := Finset.exists_mem_ne (he e em) y
      obtain ⟨we,wc⟩ := mem_inter.mp hw
      have wv : w ≠ v := fun eq => free e em (eq ▸ we) ce
      exact ⟨w,mem_erase.mpr ⟨wy,mem_erase.mpr ⟨wv,wc⟩⟩,Or.inr ⟨e,em,ce,ae,we⟩⟩
    · have idle : vacant E c a i := fun e h he' eq => busy ⟨e,h,he',eq⟩
      have old : ∃ w, (a,w,i) ∈ U := by
        by_contra no
        exact bad ⟨a,ha,idle,fun w h => no ⟨w,h⟩⟩
      obtain ⟨w,hw⟩ := old
      obtain ⟨_,wc,_,wf⟩ := hu.1 a w i hw
      have wy : w ≠ y := fun eq => wf t tm (eq.symm ▸ yt) ct
      have wv : w ≠ v := fun eq => none a i (eq ▸ hw)
      exact ⟨w,mem_erase.mpr ⟨wy,mem_erase.mpr ⟨wv,wc⟩⟩,Or.inl hw⟩
  choose! p pp using choose_point
  have recalc : A.card ≤ D.card := by
    refine card_le_card_of_injOn p (fun a ha => (pp a ha).1) ?_
    intro a ha b hb eq
    have left := (pp a ha).2
    rw [eq] at left
    rcases left with old | ⟨e,em,ce,ae,we⟩ <;>
      rcases (pp b hb).2 with old' | ⟨f,fm,cf,bf,wf⟩
    · exact hu.2.2 a b (p b) i old old'
    · exact ((hu.1 _ _ _ old).2.2.2 f fm wf cf).elim
    · exact ((hu.1 _ _ _ old').2.2.2 e em we ce).elim
    · have ef : e = f := by
        by_contra ne
        exact hc e em f fm ne ⟨p b,mem_inter.mpr ⟨we,wf⟩⟩ (ce.trans cf.symm)
      subst f
      exact card_le_one.mp (ht e em) _ (mem_inter.mpr ⟨ae,ha⟩) _ (mem_inter.mpr ⟨bf,hb⟩)
  omega

private theorem slot_insert {A C : Block} {E : Family} {c : Block → Fin 7}
    {U : Gifts} (hu : valid A C E c U) {v a : Fin 13} {i : Fin 7}
    (ha : a ∈ A) (hv : v ∈ C) (fa : vacant E c a i) (fv : vacant E c v i)
    (av : ∀ w, (a,w,i) ∉ U) (none : ∀ b j, (b,v,j) ∉ U) :
    valid A C E c (insert (a,v,i) U) := by
  refine ⟨?_,?_,?_⟩
  · intro b w j h
    rcases mem_insert.mp h with eq|old
    · simp only [Prod.mk.injEq] at eq
      obtain ⟨rfl,rfl,rfl⟩ := eq
      exact ⟨ha,hv,fa,fv⟩
    · exact hu.1 b w j old
  · intro b w z j h k
    simp only [mem_insert,Prod.mk.injEq] at h k
    rcases h with hd|old <;> rcases k with kd|old'
    · exact hd.2.1.trans kd.2.1.symm
    · obtain ⟨rfl,rfl,rfl⟩ := hd
      exact (av _ old').elim
    · obtain ⟨rfl,rfl,rfl⟩ := kd
      exact (av _ old).elim
    · exact hu.2.1 b w z j old old'
  · intro b d w j h k
    simp only [mem_insert,Prod.mk.injEq] at h k
    rcases h with hd|old <;> rcases k with kd|old'
    · exact hd.1.trans kd.1.symm
    · obtain ⟨rfl,rfl,rfl⟩ := hd
      exact (none _ _ old').elim
    · obtain ⟨rfl,rfl,rfl⟩ := kd
      exact (none _ _ old).elim
    · exact hu.2.2 b d w j old old'

private theorem extend_unused {A C : Block} {E : Family} {c : Block → Fin 7}
    (hA : A.card = 6) (hC : C.card = 7)
    (he : ∀ e ∈ E, 2 ≤ (e ∩ C).card) (ht : ∀ e ∈ E, (e ∩ A).card ≤ 1)
    (hc : proper E c) (hon : ∀ i, ∃ e ∈ E, c e = i)
    (hfre : ∀ v ∈ C, ∃ i, vacant E c v i)
    (U : Gifts) (hu : valid A C E c U) :
    ∃ V : Gifts, U ⊆ V ∧ valid A C E c V ∧
      ∀ v ∈ C, untouched A E v → ∃ a i, (a,v,i) ∈ V := by
  have extend (W : Block) (sub : W ⊆ C) :
      ∃ V : Gifts, U ⊆ V ∧ valid A C E c V ∧
        ∀ v ∈ W, ∃ a i, (a,v,i) ∈ V := by
    induction W using Finset.induction_on with
    | empty => exact ⟨U,Subset.rfl,hu,by simp⟩
    | @insert v W _ ih =>
      obtain ⟨V,hUV,ok,done⟩ := ih (fun _ h => sub (mem_insert_of_mem h))
      have hv := sub (mem_insert_self v W)
      by_cases has : ∃ a i, (a,v,i) ∈ V
      · refine ⟨V,hUV,ok,?_⟩
        intro w hw
        rcases mem_insert.mp hw with rfl|hw
        · exact has
        · exact done w hw
      have none : ∀ a i, (a,v,i) ∉ V := fun a i h => has ⟨a,i,h⟩
      obtain ⟨i,fv⟩ := hfre v hv
      obtain ⟨a,ha,fa,av⟩ := slot_available hA hC he ht hc hon ok hv none fv
      refine ⟨insert (a,v,i) V,fun _ h => mem_insert_of_mem (hUV h),
        slot_insert ok ha hv fa fv av none,?_⟩
      intro w hw
      rcases mem_insert.mp hw with rfl|hw
      · exact ⟨a,i,mem_insert_self _ _⟩
      · obtain ⟨b,j,h⟩ := done w hw
        exact ⟨b,j,mem_insert_of_mem h⟩
  obtain ⟨V,hUV,ok,done⟩ := extend (C.filter (untouched A E)) (filter_subset _ _)
  exact ⟨V,hUV,ok,fun v hv hit => done v (mem_filter.mpr ⟨hv,hit⟩)⟩

/- Convert disjoint vertex/color slots into absorptions at previously
   unused points. Fixed-size arrays of length one and two handle the two
   palette sizes uniformly. -/
private def unusedAt (A : Block) (E : Family) : Block :=
  A.filter (fun a => ∀ e ∈ E, a ∉ e)

private def credits (C D : Block) (U : Gifts) (k : ℕ) : Prop :=
  ∀ a ∈ D, ∃ P ⊆ C, k ≤ P.card ∧ ∀ v ∈ P, ∃ i, (a,v,i) ∈ U

private theorem assign_gifts {A C D : Block} {E : Family} {c : Block → Fin 7}
    {k : ℕ} (hD : D = unusedAt A E) (g : D → Fin k → Fin 13 × Fin 7)
    (good : ∀ a j, (g a j).1 ∈ C ∧ vacant E c (g a j).1 (g a j).2)
    (distinctV : ∀ a, Function.Injective (fun j => (g a j).1))
    (distinctI : ∀ a, Function.Injective (fun j => (g a j).2))
    (unique : ∀ a j b l, g a j = g b l → a = b) :
    ∃ U : Gifts, valid A C E c U ∧ credits C D U k ∧
      ∀ i : Fin 7, (∀ a j, (g a j).2 ≠ i) → ∀ a v, (a,v,i) ∉ U := by
  let U : Gifts := univ.filter (fun t => ∃ a j, a.val = t.1 ∧ g a j = t.2)
  have get {a v i} (h : (a,v,i) ∈ U) : ∃ b j, b.val = a ∧ g b j = (v,i) :=
    (mem_filter.mp h).2
  refine ⟨U,⟨?_,?_,?_⟩,?_,?_⟩
  · intro a v i h
    obtain ⟨b,j,hb,eq⟩ := get h
    have bD : b.val ∈ unusedAt A E := Eq.mp (congrArg (fun J : Block => b.val ∈ J) hD) b.property
    obtain ⟨bA,free⟩ := mem_filter.mp bD
    have hg := good b j
    rw [eq] at hg
    subst a
    exact ⟨bA,hg.1,fun e he hbe => (free e he hbe).elim,hg.2⟩
  · intro a v w i h h'
    obtain ⟨b,j,hb,eq⟩ := get h
    obtain ⟨b',l,hb',eq'⟩ := get h'
    have eqb : b = b' := Subtype.ext (hb.trans hb'.symm)
    subst b'
    have eqj : j = l := distinctI b (by dsimp; rw [eq,eq'])
    subst l
    exact congrArg Prod.fst (eq.symm.trans eq')
  · intro a b v i h h'
    obtain ⟨x,j,hx,eq⟩ := get h
    obtain ⟨y,l,hy,eq'⟩ := get h'
    have hxy := unique x j y l (eq.trans eq'.symm)
    exact hx.symm.trans ((congrArg Subtype.val hxy).trans hy)
  · intro a ha
    let b : D := ⟨a,ha⟩
    refine ⟨univ.image (fun j => (g b j).1),?_,?_,?_⟩
    · intro x hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact (good b j).1
    · rw [card_image_of_injective _ (distinctV b), card_univ, Fintype.card_fin]
    · intro v hv
      obtain ⟨j,_,rfl⟩ := mem_image.mp hv
      exact ⟨(g b j).2,mem_filter.mpr ⟨mem_univ _,b,j,rfl,rfl⟩⟩
  · intro i hi a v h
    obtain ⟨b,j,_,eq⟩ := get h
    exact hi b j (congrArg Prod.snd eq)

private theorem left_data {L : Family} {A C : Block} {U : Gifts} {a v : Fin 13}
    (h : (a,v) ∈ leftOver L A C U) :
    a ∈ A ∧ v ∈ C ∧ ({a,v} : Block) ∈ L ∧ ∀ i, (a,v,i) ∉ U := by
  obtain ⟨h1,h2⟩ := mem_filter.mp h
  exact ⟨(mem_product.mp h1).1,(mem_product.mp h1).2,h2⟩

private theorem left_blocked {L E : Family} {A C : Block} {U : Gifts}
    (hl : linear L) (he : E ⊆ L) (hC : C = Aᶜ)
    (he2 : ∀ e ∈ E, 2 ≤ (e ∩ C).card)
    {e : Block} (ee : e ∈ E) {a v : Fin 13} (ae : a ∈ e) (ve : v ∈ e) :
    (a,v) ∉ leftOver L A C U := by
  intro h
  obtain ⟨aA,vC,hp,_⟩ := left_data h
  have na : a ∉ C := by rw [hC]; simpa using aA
  have neq : ({a,v} : Block) ≠ e := by
    intro eq
    have hs : e ∩ C ⊆ {v} := by
      intro x hx
      obtain ⟨xe,xc⟩ := mem_inter.mp hx
      rw [← eq] at xe
      exact (mem_insert.mp xe).resolve_left (fun h => na (h ▸ xc))
    have := (he2 e ee).trans (card_le_card hs)
    simp at this
  have hv : a = v := card_le_one.mp (hl _ hp e (he ee) neq)
    a (mem_inter.mpr ⟨by simp,ae⟩) v (mem_inter.mpr ⟨by simp,ve⟩)
  exact na (hv.symm ▸ vC)

private theorem left_rows {L E : Family} {A C D : Block} {U : Gifts}
    (hl : linear L) (he : E ⊆ L) (hC : C = Aᶜ) (c7 : C.card = 7)
    (he2 : ∀ e ∈ E, 2 ≤ (e ∩ C).card) (hD : D = unusedAt A E)
    {k : ℕ} (hk : k ≤ 2) (paid : credits C D U k) :
    ∀ a, ((leftOver L A C U).filter (fun p => p.1 = a)).card ≤ 7-k := by
  intro a
  let R := (leftOver L A C U).filter (fun p => p.1 = a)
  have mem {v} (h : (a,v) ∈ leftOver L A C U) := left_data h
  have use (P : Block) (hP : P ⊆ C) (hp : k ≤ P.card)
      (hx : ∀ v ∈ P, (a,v) ∉ leftOver L A C U) : R.card ≤ 7-k := by
    have bound : R.card ≤ (C \ P).card := by
      apply card_le_card_of_injOn Prod.snd
      · rintro ⟨b,v⟩ h
        obtain ⟨hr,ha⟩ := mem_filter.mp h
        change b = a at ha
        subst b
        exact mem_sdiff.mpr ⟨(mem hr).2.1,fun h => hx _ h hr⟩
      · intro p hp q hq eq
        exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) eq
    rw [card_sdiff_of_subset hP,c7] at bound
    omega
  by_cases ha : a ∈ D
  · obtain ⟨P,sub,sz,hP⟩ := paid a ha
    refine use P sub sz ?_
    intro v hv h
    obtain ⟨i,hi⟩ := hP v hv
    exact (mem h).2.2.2 i hi
  by_cases hA : a ∈ A
  · rw [hD] at ha
    have hit : ∃ e ∈ E, a ∈ e := by
      by_contra! hn
      exact ha (mem_filter.mpr ⟨hA,hn⟩)
    obtain ⟨e,ee,ae⟩ := hit
    exact use (e ∩ C) inter_subset_right (hk.trans (he2 e ee))
      (fun _ h => left_blocked hl he hC he2 ee ae (mem_inter.mp h).1)
  exact use C (Subset.refl _) (by omega) (fun _ _ h => hA (mem h).1)

private theorem left_cols {L : Family} {A C : Block} {U : Gifts}
    {d : ℕ} (test : ∀ v ∈ C, ∃ P ⊆ A, P.card ≤ d ∧
      ∀ a, (a,v) ∈ leftOver L A C U → a ∈ P) :
    ∀ v, ((leftOver L A C U).filter (fun p => p.2 = v)).card ≤ d := by
  intro v
  by_cases hv : v ∈ C
  · obtain ⟨P,_,sz,hP⟩ := test v hv
    refine le_trans ?_ sz
    apply card_le_card_of_injOn Prod.fst
    · rintro ⟨a,w⟩ h
      obtain ⟨hr,hw⟩ := mem_filter.mp h
      change w = v at hw
      subst w
      exact hP a hr
    · intro p hp q hq eq
      exact Prod.ext eq ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  have empty : (leftOver L A C U).filter (fun p => p.2 = v) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro ⟨a,w⟩ h
    obtain ⟨hr,hw⟩ := mem_filter.mp h
    change w = v at hw
    subst w
    exact hv (left_data hr).2.1
  rw [empty,card_empty]
  exact Nat.zero_le _

/- At most three projected blocks meet a fixed point of A because their
   outside parts are disjoint and each has at least two points. -/
private theorem spare_label {A C D : Block} {E : Family} {c : Block → Fin 7}
    (hA : A.card = 6) (hC : C = Aᶜ) (c7 : C.card = 7)
    (hl : linear E) (he2 : ∀ e ∈ E, 2 ≤ (e ∩ C).card)
    (hD : D = unusedAt A E) (many : 4 ≤ D.card) :
    ∃ i : Fin 7, ∀ e ∈ E, c e = i → Disjoint A e := by
  let F := fun a : Fin 13 => E.filter (fun e => a ∈ e)
  have bound (a : Fin 13) (ha : a ∈ A) : (F a).card ≤ 3 := by
    let P := fun e : Block => e ∩ C
    have sep : (F a : Set Block).PairwiseDisjoint P := by
      intro e he b hb ne
      obtain ⟨ee,ae⟩ := mem_filter.mp he
      obtain ⟨be,ab⟩ := mem_filter.mp hb
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨xe,xc⟩ := mem_inter.mp hx
      have eq := card_le_one.mp (hl e ee b be ne)
        x (mem_inter.mpr ⟨xe,(mem_inter.mp hy).1⟩) a (mem_inter.mpr ⟨ae,ab⟩)
      rw [hC] at xc
      exact (mem_compl.mp xc) (eq.symm ▸ ha)
    have sub : (F a).biUnion P ⊆ C := biUnion_subset.mpr fun _ _ => inter_subset_right
    have small := card_le_card sub
    rw [card_biUnion sep,c7] at small
    have two : (∑ _ ∈ F a, (2:ℕ)) ≤ ∑ e ∈ F a, (P e).card :=
      sum_le_sum fun e h => he2 e (mem_filter.mp h).1
    simp only [sum_const,smul_eq_mul] at two
    omega
  let Z := (A \ D).biUnion F
  have count : Z.card ≤ 6 := by
    refine Finset.card_biUnion_le.trans ?_
    have hsum : (∑ a ∈ A \ D, (F a).card) ≤ ∑ _ ∈ A \ D, (3:ℕ) :=
      sum_le_sum fun a ha => bound a (mem_sdiff.mp ha).1
    have sub : D ⊆ A := by rw [hD]; exact filter_subset _ _
    rw [sum_const,card_sdiff_of_subset sub,hA,smul_eq_mul] at hsum
    omega
  by_contra! bad
  have sub : univ ⊆ Z.image c := by
    intro i _
    obtain ⟨e,ee,eq,nd⟩ := bad i
    obtain ⟨a,ah⟩ := not_disjoint_iff_nonempty_inter.mp nd
    obtain ⟨aA,ae⟩ := mem_inter.mp ah
    have outside : a ∉ D := by
      rw [hD]
      exact fun h => (mem_filter.mp h).2 e ee ae
    exact mem_image.mpr ⟨e,mem_biUnion.mpr
      ⟨a,mem_sdiff.mpr ⟨aA,outside⟩,mem_filter.mpr ⟨ee,ae⟩⟩,eq⟩
  have h := (card_le_card sub).trans (card_image_le.trans count)
  simp at h

private theorem must_project {L E : Family} {A C D : Block}
    (hA : A.card = 6) (hC : C = Aᶜ) (ha : A ∈ L)
    (hl : linear L) (he : E = extBlocks L C)
    (hsz : ∀ e ∈ E, (e ∩ C).card ≤ 3)
    (hmin : 4 ≤ (L.filter fun e => 3 ≤ e.card).card)
    (hD : D = unusedAt A E) (all : 6 ≤ D.card) :
    2 ≤ (E.filter fun e => (e ∩ C).card = 3).card := by
  have sub : D ⊆ A := by rw [hD]; exact filter_subset _ _
  have same := eq_of_subset_of_card_le sub (hA.le.trans all)
  have nohits (a : Fin 13) (ha : a ∈ A) (e : Block) (ee : e ∈ E) : a ∉ e := by
    have h : a ∈ unusedAt A E := by rw [← hD,same]; exact ha
    exact (mem_filter.mp h).2 e ee
  have covered : (L.filter fun e => 3 ≤ e.card) ⊆
      insert A (E.filter fun e => (e ∩ C).card = 3) := by
    intro e h
    obtain ⟨eL,sz⟩ := mem_filter.mp h
    by_cases eq : e = A
    · exact mem_insert.mpr (.inl eq)
    have small := hl e eL A ha eq
    have hsd := card_sdiff_add_card_inter e A
    have cut : e ∩ C = e \ A := by ext; simp [hC]
    have ee : e ∈ E := by
      rw [he]
      exact mem_filter.mpr ⟨eL,by rw [cut]; omega⟩
    have hc : e ∩ C = e := inter_eq_left.mpr (by
      intro a ae
      rw [hC]
      exact mem_compl.mpr fun aA => nohits a aA e ee ae)
    exact mem_insert.mpr (.inr (mem_filter.mpr ⟨ee,le_antisymm (hsz e ee) (by rwa [hc])⟩))
  have hbound := (hmin.trans (card_le_card covered)).trans (card_insert_le _ _)
  omega
private theorem make_plan {L : Family} {A C : Block} {E : Family} {c : Block → Fin 7}
    (hA : A.card = 6) (hC : C = Aᶜ) (ha : A ∈ L)
    (_hs : ∀ e ∈ L, 2 ≤ e.card) (hl : linear L) (he : E = extBlocks L C)
    (hsz : ∀ e ∈ E, (e ∩ C).card ≤ 3)
    (hmin : 4 ≤ (L.filter fun e => 3 ≤ e.card).card)
    (hc : proper E c) (hon : ∀ i, ∃ e ∈ E, c e = i)
    (hsup : supply C (vacant E c) (E.filter (fun e => (e ∩ C).card = 3)).card) :
    plan L A C E c := by
  have c7 : C.card = 7 := by simp [hC,card_compl,hA]
  have sub : E ⊆ L := by rw [he]; exact filter_subset _ _
  have he2 (e : Block) (ee : e ∈ E) : 2 ≤ (e ∩ C).card := by
    rw [he] at ee
    exact (mem_filter.mp ee).2
  have ht (e : Block) (ee : e ∈ E) : (e ∩ A).card ≤ 1 := by
    have ne : e ≠ A := by
      intro eq
      have h := he2 e ee
      rw [eq,hC,Finset.inter_compl] at h
      simp at h
    exact hl e (sub ee) A ha ne
  let D := unusedAt A E
  let q := (E.filter (fun e => (e ∩ C).card = 3)).card
  have hd : D.card ≤ 6 := (card_le_card (show D ⊆ A from filter_subset _ _)).trans hA.le
  by_cases special : 4 ≤ D.card ∧ q = 0
  · have lin : linear E := fun e x b y => hl e (sub x) b (sub y)
    obtain ⟨i,hi⟩ := spare_label (c:=c) hA hC c7 lin he2 rfl special.1
    obtain ⟨g,inj,good⟩ := hsup.2.2 special.2 i
    obtain ⟨z⟩ : Nonempty (D ↪ Fin 6) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hd)
    obtain ⟨U,ok,paid,avoidColor⟩ := assign_gifts (A:=A) (E:=E) (c:=c) (C:=C) (D:=D) rfl
      (fun b (_ : Fin 1) => g (z b))
      (fun b _ => ⟨(good (z b)).1,(good (z b)).2.2⟩)
      (fun _ _ _ _ => Subsingleton.elim _ _) (fun _ _ _ _ => Subsingleton.elim _ _)
      (fun x _ y _ eq => z.injective (inj (congrArg Prod.fst eq)))
    refine ⟨U,ok,Or.inr ⟨⟨left_rows hl sub hC c7 he2 rfl (by decide) paid,?_⟩,
      i,hi,avoidColor i (fun b _ => (good (z b)).2.1)⟩⟩
    apply left_cols
    intro v _
    exact ⟨A,Subset.refl _,hA.le,fun _ h => (left_data h).1⟩
  · have h4 (h : 4 ≤ D.card) : 1 ≤ q :=
      Nat.one_le_iff_ne_zero.mpr (fun eq => special ⟨h,eq⟩)
    have h6 (h : 6 ≤ D.card) : 2 ≤ q :=
      must_project hA hC ha hl he hsz hmin rfl h
    obtain ⟨g,good,injV,injI,inj⟩ := hsup.2.1 D.card hd h4 h6
    let z := D.equivFin
    obtain ⟨U,ok,paid,_⟩ := assign_gifts (A:=A) (E:=E) (c:=c) (C:=C) (D:=D)
      rfl (fun b => g (z b)) (fun b => good (z b)) (fun b => injV (z b))
      (fun b => injI (z b)) (fun x j y l eq => z.injective (inj _ j _ l eq))
    obtain ⟨V,inc,validV,done⟩ := extend_unused hA c7 he2 ht hc hon hsup.1 U ok
    have paidV : credits C D V 2 := by
      intro a aD
      obtain ⟨P,sub',sz,hP⟩ := paid a aD
      refine ⟨P,sub',sz,?_⟩
      intro v hv
      obtain ⟨i,hi⟩ := hP v hv
      exact ⟨i,inc hi⟩
    refine ⟨V,validV,Or.inl ⟨left_rows hl sub hC c7 he2 rfl (by decide) paidV,?_⟩⟩
    apply left_cols
    intro v hv
    have cut : ∃ a ∈ A, (a,v) ∉ leftOver L A C V := by
      by_cases free : untouched A E v
      · obtain ⟨a,i,hi⟩ := done v hv free
        exact ⟨a,(validV.1 a v i hi).1,fun h => (left_data h).2.2.2 i hi⟩
      unfold untouched at free
      push Not at free
      obtain ⟨e,ee,ve,nd⟩ := free
      obtain ⟨a,ah⟩ := not_disjoint_iff_nonempty_inter.mp nd
      obtain ⟨aA,ae⟩ := mem_inter.mp ah
      exact ⟨a,aA,left_blocked hl sub hC he2 ee ae ve⟩
    obtain ⟨a,aA,absent⟩ := cut
    refine ⟨A.erase a,erase_subset _ _,by rw [card_erase_of_mem aA,hA],?_⟩
    intro b hb
    exact mem_erase.mpr ⟨fun eq => absent (eq ▸ hb),(left_data hb).1⟩

/-
Complete the colouring using König's bipartite edge-colouring theorem
from Section 1 of the imported Erdos19.erdos_19.R1.H1.R1.H3.R1.
Each chosen gift places a cross pair in a free colour of the seven-point
colouring. The remaining cross pairs use a fresh palette. The six-point
block either uses its own colour or shares a colour disjoint from it.
-/

private theorem cross_share {A C : Block} (hC : C = Aᶜ) {a v b w : Fin 13}
    (ha : a ∈ A) (hv : v ∈ C) (hb : b ∈ A) (hw : w ∈ C)
    (hm : (({a,v} : Block) ∩ {b,w}).Nonempty) : a = b ∨ v = w := by
  obtain ⟨z,hz⟩ := hm
  simp only [mem_inter, mem_insert, mem_singleton] at hz
  rw [hC, mem_compl] at hv hw
  rcases hz with ⟨h|h,k|k⟩
  · exact Or.inl (h.symm.trans k)
  · exact (hw ((h.symm.trans k) ▸ ha)).elim
  · exact (hv ((k.symm.trans h) ▸ hb)).elim
  · exact Or.inr (h.symm.trans k)

private theorem cross_only {L : Family} {A C e : Block} (hC : C = Aᶜ) (ha : A ∈ L)
    (hs : 2 ≤ e.card) (hl : linear L) (he : e ∈ L) (hne : e ≠ A)
    (hnot : e ∉ extBlocks L C) :
    ∃ a ∈ A, ∃ v ∈ C, e = {a,v} := by
  have split : e = (e ∩ A) ∪ (e ∩ C) := by
    ext v
    rw [hC, mem_union, mem_inter, mem_inter, mem_compl]
    tauto
  have hsum : e.card ≤ (e ∩ A).card + (e ∩ C).card :=
    (congrArg card split).le.trans (card_union_le _ _)
  have h1 := hl e he A ha hne
  have h2 : ¬ 2 ≤ (e ∩ C).card := fun h => hnot (mem_filter.mpr ⟨he,h⟩)
  obtain ⟨a,ha'⟩ := card_eq_one.mp (show (e ∩ A).card = 1 by omega)
  obtain ⟨v,hv'⟩ := card_eq_one.mp (show (e ∩ C).card = 1 by omega)
  have haa : a ∈ e ∩ A := by rw [ha']; exact mem_singleton_self _
  have hvv : v ∈ e ∩ C := by rw [hv']; exact mem_singleton_self _
  refine ⟨a,(mem_inter.mp haa).2,v,(mem_inter.mp hvv).2,?_⟩
  rw [ha', hv', singleton_union] at split
  exact split

private def cross_tag (E : Family) (c : Block → Fin 7) (U : Gifts)
    (e : Block) (i : Fin 7) : Prop :=
  (e ∈ E ∧ c e = i) ∨ ∃ a v, (a,v,i) ∈ U ∧ e = {a,v}

private theorem cross_proper {A C : Block} {E : Family} {c : Block → Fin 7} {U : Gifts}
    (hC : C = Aᶜ) (hc : proper E c) (hu : valid A C E c U)
    {e b : Block} {i : Fin 7} (he : cross_tag E c U e i) (hb : cross_tag E c U b i)
    (hm : (e ∩ b).Nonempty) : e = b := by
  have sep : ∀ x ∈ E, c x = i → ∀ a v, (a,v,i) ∈ U → ¬ (x ∩ {a,v}).Nonempty := by
    rintro x hx hx' a v h ⟨z,hz⟩
    obtain ⟨_,_,ha,hv⟩ := hu.1 a v i h
    simp only [mem_inter, mem_insert, mem_singleton] at hz
    rcases hz with ⟨hz,rfl|rfl⟩
    · exact ha x hx hz hx'
    · exact hv x hx hz hx'
  rcases he with ⟨he,he'⟩|⟨a,v,hav,rfl⟩ <;>
    rcases hb with ⟨hb,hb'⟩|⟨d,w,hdw,rfl⟩
  · by_contra hne
    exact hc e he b hb hne hm (he'.trans hb'.symm)
  · exact (sep _ he he' d w hdw hm).elim
  · rw [inter_comm] at hm
    exact (sep _ hb hb' a v hav hm).elim
  · obtain ⟨ha,hv,_⟩ := hu.1 _ _ _ hav
    obtain ⟨hd,hw,_⟩ := hu.1 _ _ _ hdw
    rcases cross_share hC ha hv hd hw hm with rfl|rfl
    · rw [hu.2.1 _ _ _ _ hav hdw]
    · rw [hu.2.2 _ _ _ _ hav hdw]

private theorem cross_finish {L : Family} {A C : Block} {E : Family} {c : Block → Fin 7}
    {U : Gifts} (hC : C = Aᶜ) (ha : A ∈ L)
    (hs : ∀ e ∈ L, 2 ≤ e.card) (hl : linear L) (he : E = extBlocks L C)
    (hc : proper E c) (hu : valid A C E c U) {d t : ℕ} (hd : d ≤ 6) (ht : t < 13)
    (hgap : t < 7 ∨ 7 + d ≤ t)
    (hsafe : ∀ e i, cross_tag E c U e i → (A ∩ e).Nonempty → i.val ≠ t)
    (hdeg : degBound (leftOver L A C U) d) :
    ∃ f : L → Fin 13, ∀ a b : L, a ≠ b → (a.val ∩ b.val).Nonempty → f a ≠ f b := by
  let R := leftOver L A C U
  obtain ⟨g,hgL,hgR⟩ := E19AsympBlock.bipartite_edge_coloring R d hdeg.1 hdeg.2
  let paint (e : Block) (j : ℕ) : Prop :=
    (e = A ∧ j = t) ∨
    (∃ i : Fin 7, cross_tag E c U e i ∧ j = i.val) ∨
    ∃ p : R, e = {p.val.1,p.val.2} ∧ j = 7 + (g p).val
  have total : ∀ e : L, ∃ j : Fin 13, paint e.val j.val := by
    intro e
    by_cases heA : e.val = A
    · exact ⟨⟨t,ht⟩, Or.inl ⟨heA,rfl⟩⟩
    by_cases heE : e.val ∈ E
    · exact ⟨⟨(c e.val).val,by omega⟩, Or.inr (Or.inl ⟨c e.val, Or.inl ⟨heE,rfl⟩,rfl⟩)⟩
    rw [he] at heE
    obtain ⟨a,haa,v,hvv,hev⟩ := cross_only hC ha (hs _ e.property) hl e.property heA heE
    by_cases h : ∃ i, (a,v,i) ∈ U
    · obtain ⟨i,hi⟩ := h
      exact ⟨⟨i.val,by omega⟩, Or.inr (Or.inl ⟨i, Or.inr ⟨a,v,hi,hev⟩,rfl⟩)⟩
    have hR : (a,v) ∈ R := by
      refine mem_filter.mpr ⟨mem_product.mpr ⟨haa,hvv⟩,?_,fun i hi => h ⟨i,hi⟩⟩
      exact hev ▸ e.property
    let p : R := ⟨(a,v),hR⟩
    exact ⟨⟨7 + (g p).val,by omega⟩, Or.inr (Or.inr ⟨p,hev,rfl⟩)⟩
  choose f hf using total
  refine ⟨f,?_⟩
  intro e b hne hm hcol
  have hval := congrArg Fin.val hcol
  apply hne
  apply Subtype.ext
  rcases hf e with ⟨heA,he'⟩|⟨i,hei,he'⟩|⟨p,hep,he'⟩ <;>
    rcases hf b with ⟨hbA,hb'⟩|⟨j,hbj,hb'⟩|⟨q,hbq,hb'⟩
  · exact heA.trans hbA.symm
  · rw [heA] at hm
    exact (hsafe _ _ hbj hm (by omega)).elim
  · omega
  · rw [hbA, inter_comm] at hm
    exact (hsafe _ _ hei hm (by omega)).elim
  · have hij : i = j := Fin.ext (by omega)
    subst j
    exact cross_proper hC hc hu hei hbj hm
  · omega
  · omega
  · omega
  · have hpq : p ≠ q := by
      rintro rfl
      exact hne (Subtype.ext (hep.trans hbq.symm))
    rw [hep,hbq] at hm
    obtain ⟨ha₁,hv₁⟩ := mem_product.mp (mem_filter.mp p.property).1
    obtain ⟨ha₂,hv₂⟩ := mem_product.mp (mem_filter.mp q.property).1
    have hgpq : g p = g q := Fin.ext (by omega)
    rcases cross_share hC ha₁ hv₁ ha₂ hv₂ hm with h|h
    · exact (hgL _ _ hpq h hgpq).elim
    · exact (hgR _ _ hpq h hgpq).elim

private theorem complete_plan {L : Family} {A C : Block} {E : Family} {c : Block → Fin 7}
    (_hA : A.card = 6) (hC : C = Aᶜ) (ha : A ∈ L)
    (hs : ∀ e ∈ L, 2 ≤ e.card) (hl : linear L) (he : E = extBlocks L C)
    (hc : proper E c) (hp : plan L A C E c) :
    ∃ f : L → Fin 13, ∀ a b : L, a ≠ b → (a.val ∩ b.val).Nonempty → f a ≠ f b := by
  obtain ⟨U,hu,h⟩ := hp
  rcases h with h|⟨h,i,hE,hU⟩
  · refine cross_finish (d := 5) (t := 12) hC ha hs hl he hc hu (by decide) (by decide)
      (by decide) ?_ h
    intro e i _ _
    omega
  · refine cross_finish (d := 6) (t := i.val) hC ha hs hl he hc hu (by decide) (by omega)
      (Or.inl i.isLt) ?_ h
    intro e j hj hm heq
    have hij : j = i := Fin.ext heq
    subst j
    rcases hj with ⟨he',hc'⟩|⟨a,v,hav,_⟩
    · exact hm.ne_empty (disjoint_iff_inter_eq_empty.mp (hE _ he' hc'))
    · exact hU _ _ hav

private theorem consequence (checked : ∀ B ∈ bPacks, bGoal B) :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro L _ hs hl hcov _ hmin hmax _ _ _ hex
  obtain ⟨A,ha,hA,hother,hfour⟩ := hex
  let C := Aᶜ
  let E := extBlocks L C
  have bound : ∀ e ∈ E, (e ∩ C).card ≤ 3 := by
    intro e he
    obtain ⟨el,en⟩ := mem_filter.mp he
    have ne : e ≠ A := by
      rintro rfl
      simp [C] at en
    have sz := hother e el ne
    have split : (e ∩ C).card + (e ∩ A).card = e.card := by
      rw [show e ∩ C = e \ A by ext x; simp [C]]
      exact card_sdiff_add_card_inter e A
    by_cases four : e.card = 4
    · have pos := card_pos.mpr (hfour e el four)
      rw [inter_comm] at pos
      omega
    · omega
  obtain ⟨c,hc,hon,supplyE⟩ :=
    project_seven (to_table checked) hA rfl ha hl rfl bound hcov hmax
  have hplan := make_plan hA rfl ha hs hl rfl bound hmin hc hon supplyE
  exact complete_plan hA rfl ha hs hl rfl hc hplan

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem board0 : bGoal (bPacks[0]?.getD []) := by
  have h : checkBoard (bPacks[0]?.getD []) ⟨0xd2,0x880202440101220080910040400000000000080c0602000012040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100808480404240202100000008802020000002110801010020420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011003008801800000020101090080840000000c000844200048100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c0000000004400c022006011003000000000060301800003800000000000000000000000000000000000000000000000000000000000001e00000f000007800003c00000000000000000ff800000000000000000000000000000000007fffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200082900041480020a00000000000004401010a050000080c009000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002010c010086000000040010500000008040423000028002108120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c000000000080430040218000000008801800180c0000c01c00000000000000000000000000000000000000000000000000000000000001e00000f0000078000000000001e000000001ff0000000000000000000000000000000ffffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000223000111800000000000002000829000414c000000140a0124000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c00000000000088c000000002010c0100860006000060300e00000000000000000000000000000000000000000000000000000000000001e00000f0000000000003c00001e00000003fe000000000000000000000000001ffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c000000000000000000044600022300011180000030180c0700000000000000000000000000000000000000000000000000000000000001e0000000000007800003c00001e0000007fc00000000000000000000003fffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f000007800003c00001e00000ff80000000000000000007fffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xffffffc0010520008280111800088c011446042814c060303c027fffffe80404240202100446008a23020111802110b0181c07042ffffff91004048802024511810088c000446020301c0e0301c813fffffe0000000000000044600022300011180000030180c07000ffffff84021800223010004140804302412188c1800a180c4384bfffffe0880180088c020101092090c41008600c6008462300e81ffffff91004048a23024401010804300402182038180980c07813fffffe0000000088c000000002010c0100860006000060300e00ffffff80446002010c010086080020a4221073006030050380793fffffe08801808043024121890080840880180c180c4420c05c1ffffffa0101092090c4100860220080822006084623040430870bfffffe000000080430040218000000008801800180c0000c01c0ffffff804460011003008801884420e400105300180c0702804f3fffffe10086004400c422107011003080404230060381821083affffffc00105211083808801804400c1100404281c0c0620300e7fffffe00000004400c0220060110030000000000603018000038ffffff914460488020244010180020a4001053030180850284c93fffffe0111800000000000002000829000414c000000140a0124ffffffa412189008085000414220080a010108c4420a40484a14bfffffe1008600000004001050000000804042300002800210812ffffffc221072000828804042402021110040438142110a031227fffffe08801800000020101090080840000000c0008442000481ffffffc0010520008280000000000001100404281400002030027fffffe8040424020210000000880202000000211080101002042ffffff91004048802024401010000000000002030180800004812000829ffffff80020a07800003c00005e01010a7fc000080c0094020217fffffd0080841e00002f0080878000085ff00404008108880203ffffff22008097804043c00001e000080ffe02000012040000007fffffc0000001e00000f0000078000001ff000000000002010c1ffffff0f0000400105003c00081e04230003fe0021081204400c7fffffc3c000080404240f02100780003000ff908001204880203ffffff2f0080910040403c00001e00080c07fe000012040000007fffffc3c000000000000f00000780000000ff800000000022301ffffff00f0000078002000829001e14c000001ff0a012404400c7fffffc03c00081e04240202100078003000217fc001205008085ffffff40f0210078000880202001e002110801ff0020420000007fffffc03c00001e00000000000078000000007fc000000022301ffffff000f000007802003c29000414c00000014ff81240804307fffffc003c01001e14000f002010108c0000a003fe204a000829ffffff800f0a0007800003c004401010a0500000ffc0090000007fffffc003c00001e00000f000000000000000003fe00008a2303ffffff2200809100406000829000414c0c0602140a13240088c07fffffc00000000000080020a40010530000000502804912090c5ffffff40202140010508802028040423110829012128520804307fffffc0000010004140000002010108c0000a00084204a110839ffffff80020a20101090080844401010e050844280c48904400c7fffffc0000008040424020210000000300021108001206000829ffffff80020a00000000000004401010a050000080c0094020217fffffd0080840000002200808000000844200404008108880203ffffff220080910040400000000000080c06020000120480020a4001053ffffffe00000f000007900407fe1400002030025008084804042fffffff800003c80203e00000ff90801010020422200809100407ffffffe40101f000007800003ff0180800004810000000000000fffffff800003c00001e00000ff800000000000000f0000780003fffffe10086000f00002780600060ff800300700003c001e0000ffffff822006013c03001e00000063fe180000382200809780407fffffe44010100f00000780020301ff8000048100000001e0000ffffff800000003c00001e00000003fe000000000f00000078003fffffe01e00008043004079800180007fcc03800003c0001e000ffffff8278060110030001e000006031ff000038402021207810bfffffe01e00022008080078008442007fc00810800000001e000ffffff8078000000000001e000000001ff0000000f00000007803fffffe001e00080f300402180018000183fe380003c000001e00ffffff8407980003c0008801800180c000ff81c080020a4007853fffffe001e00000f001100404281400003ff0024000000001e00ffffff8007800003c00000000000000000ff80002f00809100407fffffe4401010804300402182038180980c078103c0000000000ffffff80000002010c0100860006000060300e0040f021201010bfffffe100860220080822006084623040430870803c000000000ffffff840218000000008801800180c0000c01c0800f0a4001053fffffe08801804400c1100404281c0c0620300e4003c00000000ffffff822006011003000000000060301800003880020a4001053fffffe0000000000001100404281400002030025008084804042ffffff80000008802020000002110801010020422200809100407fffffe44010100000000000020301808000048102010c0100860f000007ffffffc00001e04042ff800280021081204400c0220063c00001fffffff020217800003fe0021108001204880202440101f20080fffffffc00001e00000ffc0602000012040000000000003c00001fffffff000007800003fe000000000000003c001e000000804307fffffc3c00001e8018007fcc0000c01c0000f007800000110031ffffff0f400c078000001ff0c0600000e0880203e40101220080ffffffc3c00001e000080ffe02000012040000007800000000001ffffff0f0000078000001ff00000000003c0000001e00000f0007fffffc022300011f800000301ffc07000000f00007800013c031ffffff04400c000780000180c7fc0000e011003009e01800f0007fffffd008084001e000c00085ff000481000000007800003c001ffffff00000000078000000007fc000003c00000001e00000f007fffffc023f00011180000030180fff00000f0000007800203cc1ffffff000f000220060006030003fe07002010c0101e60000f007fffffc003c00804042300002800ff88120000000007800003c01ffffff000f000000000000000003fe0003c80202440101220080ffffffc02230001118080c070380c07204f000000000000000001ffffff0088c000446000000c060301c00013c0300880180804307fffffd0080840880180c180c4420c05c100f00000000002010c1ffffff0000000220060006030000300700203cc010086004400c7fffffc11003080404230060381821083a000f000000000110031ffffff04400c000000000180c0600000e02010c01008600000007fffffc00000080404230000280021081204400c0220060000001ffffff4020210000000300021108001204880202440101220080ffffffc00000000000080c0602000012040088c00044603c00001e00000fffffff801053fe0000050280490110030088018f00000781010bffffffe00000ff8008442000481402021201010bc08085e00000fffffff800003fe4200404008108000000000000f000007800003ffffffe00000ff80000000000000f000078000000223001e0000ffffff878218001ff00180c03800003c01e0000004400c07a0063fffffe1e0000007fc301800003840202178101090080841e0000ffffff878000085ff00404008108000001e000000000000780003fffffe1e0000007fc0000000000f0000007800003c0000011180ffffff807c6000000ffe0301c000003c001e00000f400c0220063fffffe01e00000063fe1800003804400c07a00603c0000804042ffffff80780003000ff9080012040000001e00000f00000000003fffffe01e00000003fe00000000f000000007800003c00011f80ffffff80446000000c0603ffc0003c0000001e00008fc00007803fffffe100860006000060ff8e000088c00047e00003c00001e00ffffffc001053000000053fe0490000000001e00000f000007803fffffe000000000000000ff8000f020212010109008084011180ffffff80446008442c060701c10bc000000000000000000044603fffffe011180000030180c070000f400c0220060022300804042ffffff8402180318021188c03a043c00000000000088c00000003fffffe100860006000060300e00008fc00044600110030088018ffffffc00105300180c0702804f0003c0000000004400c0220063fffffe0000000006030180000380088c00044600000000000000ffffffc001053000000050280490110030088018000000201010bfffffe0000000c00084420004814020212010109008084000000ffffff8000000844200404008108022300011180f000007800003c00829ffffffff80000140a01240804300402183c00001e00414f000007fffffffe000a00084204a000829000414f0020a7800003c00001ffffffff850000080c0090000000000003c00001e00000f000007fffffffe00000000000003c0001e000000088c007800003c10c1ffffff007fc0060300e0000f00078000002010c01e08600f00007fffffc01ff30000300702000829e0041480020a07800003c0001ffffff0a7fc000080c00900000078000000000001e00000f00007fffffc01ff00000000003c000001e00000f0000004460003e301ffffff00003ff80c0700000f00007800003c10c010086000f0007fffffc0060ff8003007002010c01e08600f0000400105003c001ffffff30003fe0021081200000007800003c000000000000f0007fffffc0000ff800000003c0000001e00000f000007c600022301ffffff0000301ffc070000f0000007800003e30001e0000804307fffffc0180007fcc0380002230001f18000f0000078002000829ffffffc000001ff0a0124000000007800003c00001e0000000007fffffc0000007fc000003c0082900041480020a0044600022301ffffff0a0530180c0f009f0000000000000000000111800088c07fffffc0000c060301c0003c10c01008600088c040010502010c1ffffff306002860310e120f000000000000223000000000804307fffffc018000180c0380003e3000111800804300402182000829ffffffc0180c0140e01e400f00000000002010c01008600000007fffffc0060300003007000223000111800000000000002000829ffffffc000000140a012408043004021800000010004140000007fffffcc0000a00084204a00082900041480020a0000000000001ffffff0a050000080c0092288c09144607c80203e40101f0020a7801053ff0180850284c90022300011180f000007800003c00829e00414ff80000140a0124482431241218bc08085e00414f20080f81010bfe420a40484a1482010c0100860f000007801053c00001e04042ff800280021081284420e4221073c00829e04042f020217900407fe142110a031224110030088018f00000781010bc08085e00000ff800844200048180020a4001053c00829e00000f000007900407fe1400002030025008084804042f020217800003c80203e00000ff90801010020422200809100407c80203e40101f000007800003ff0180800004810bc0203e401012288c097804043c10c01e086080ffe0260301e040f000078000000223001e00000f0430078218001ff00180c0380103c085e040424824310782180bc02021e8018217fcc1010c21c200f00078000002010c01e08600f000007a006001ff30000300702003c29e0041484420e07a00603d00305e01010a7fc301880c039000f0078000001100301e80180f400c078000001ff0c0600000e2000829e0041480020a07800003c00005e01010a7fc000080c00940202178101090080841e00002f0080878000085ff00404008108880203e4010122008097804043c00001e000080ffe0200001204f200809780404bc020245118100f8c0007c6020301ffe0301c813c000001e00000f0000004460003e30001f18000003ff80c0700004f00c07a00603c10c090486240f02102780603060ff90830170403c0001e00000f0430040218003c00009e01800183fe000c01c0080f3007821803d003108841c04f00c2078108c018ff8608420e8003c001e00000f400c022006013c03001e00000063fe1800003808043007821803c000100041400f0002078108c000ff8008420481100301e80180f0000201010903c08401e0000c003fe420004812200809780404bc020244010100f00000780020301ff800004813c0808481e04240f021007c6008a2302011f802110b01ffc07042f00000007800003c00001f1800088c00047e000000c07ff01c0003d003009e01800f8c020781092090c4101e600c60085ff300e810f0000007800003e30001e00008043004079800180007fcc03800023f0001f18004f00c0278062110839001e14c006031ff0a013c000f00007800013c03009e01804400c000780000180c7fc0000e002230001f18000f0000078002000829001e14c000001ff0a012404400c027806003c00081e04240202100078003000217fc00120500808481e04240f0210078000880202001e002110801ff002042f0020a4007852003c28011f80008fc011446042814c0603ffc027c00000001e00000f000047e00023f00011180000030180fff0000f04300407980023f01001e14080f302412188c1800a183fe38483c0000001e00008fc00007800203cc0100860006000060ff8e0000f8c00047e00203cc0101e60800f0a4221073006030053fe079003c000001e00080f300407980003c0008801800180c000ff81c00088c00047e00003c00001e00800f0a4001053000000053fe04902010c0101e60000f004007850003c00804042300002800ff881280020a4007852003c28001e00000f001100404281400003ff0027c0082900041480020a00446000223004511810a0530180c0f009f0202120101090080840111802288c080446008442c060701c10bc80202440101220080914460402230001118080c070380c072040f043004021800223010004140804302412188c1800a180c438483d00300880180088c020101092090c41008600c6008462300e812f008091004048a23024401010804300402182038180980c0781003e300011180080430040218200082908841cc0180c0140e01e404f00c02200602010c0904862402021022006030603110830170503c084804042482431040218088020208801821188c1010c21c2008fc0004460011003008801884420e400105300180c0702804f0203cc010086004400c422107011003080404230060381821083a800f0a400105211083808801804400c1100404281c0c0620300e48a23024511812200809100406000829000414c0c0602140a13244824312412189008085000414220080a010108c4420a40484a14a11083908841c80020a20101090080844401010e050844280c489,0x44455e2222af1111578888abc44455e2222af57abd5eaf57ffff,0xcc,0xf2c3017e00632190c45e910100afc8790150429412107380218208bc289f80182288e8fc050500abf01881e14305c88414c002488f843017914050bc885e850424f480c4221570301880c07a3240093e301809e140fc20c5154604bd0283e048523010a3062889500282f3041278512898c481e1528f84307c4105301c0c890a0241420be301f0444222cac0a27c063c8a08481e1520c5082818c8c30086422e34121c8213ec00de818f8820a447c603a181c006030080e10bc289f0860f200a89447e0128b0c5085e14809c82854c004484c0f307911050bc9202111e70c824b17905053001488f04309041033f01ec0901f8820a41079508aa322509e600a404c5702120a00f40ac5144705213cc109e81820f8e037c0406c414c01603010193d0231101f602f443012790628a23835e8101c0850c1582124044826b10278562911838505e6088f8c047c21838390c0108300039023f21f4011180fcc025079818a2322c1e8420e40429700c202106f80c179218303c284051fc08c4a0e7d1040429812a447000a80bc2222105e70c0f0a1278318313083849f1800e58301112102212f4280c786183c082a4994862a40f0a0157e00851c2a600280a223e10c05e450142f22127a4063d0a08508855c0c0620301e8c90048a43917805461bc030819f804f0c305621070b9808086320040e223f000de8186f08808793183c812224d11c1211820252b1482002afc0127a0632092c5045e1408f8c87d4040429c1c01488409828a2382904d6208fac027a4063d0a08409e918ac060c060c0c00620cfc005179830bc084904d620f84387d404042980e0c44844282213cc1e444422f8280a4161cbc82829101f60c010aa260c0c09064f0210547983c808a81e85184ca43150478502858c09508451013d2031111e602f443079214048a23a25e850180850c15c2124200f2630227c0629108b9f44101828f0a027c7020272c0108a82122203e29e0c142280f38307a10a0be301914862c094b00422c080c4ca4317805150bd1031e509014866310147e4282140c70038140823e3205e4111c2f0212247e013d2030d048720e0620301e80901288fc00379063083c281e4960f28088a6521888460c094a82608208bc28819f802288e8e4781080beb01e94042305cb00420a0248af2080a7a406013c2b1f08414822f0a3344604c162210622909019a2302109f608f843007b10609a2383e489018a060c162212404082f38107c64320b0c4de0111488f30107d6003941c8050c0014493e03085e442822f0a78015523308389f08603060383118090a0822f0a27c21808a23a2911f80f22821421785031720a05300092113d031111f8024f8c079005448b2b025e490180850b9600a20902f402c255218bc81828181f600fc02c5047850a818c095030500893e031111e14f062211164704bc10e091e44221602a81c8090a06f088087b106200be29f1041484628e27a4060c1602164602888208bc2889e8182288e8c417853ca082909f180c05cb00422102488c620e790244521b0c40de41880fcc078411532141c0060c421043d18c1051f806f0088a65218bd80a02051fc02107283802a08882688e0f801551213cc109e81868a431217c602c414c0160301018223ce085e052af2080a047e413c30c158841c0e6022301c80111482c394261173c922025e8860088f38027d602a260c0070c0008d3c12c01e8518a04f0a16780628aa3031e8058c09808518a0a80422cac0c407d8103e320984c62f68080817e602841ce018084023233c03085e8422f288087a1163d018294511c1c00628301b1488004f28c247850a918838411fc08f0c30647810b03902a407000230bc920281f580800faa6621073ca808409f5800c58b20148082502f2880a279062003ea9f0441486c20e227c600c162c014a02098113c8305e490186620e40479523c12c1f01414c06428381212088cc420e179044428bcc01f8818f4028a641618b201880e04b0a0050bc8851f08602288e8fa14109123f01045e140c5702814c0024808cfc07b01407203c2805f1c0f22088a436188850131642822282103ca9e501414f04384147e01a0b0c5809e1431444c054c0040a0fc02c641618bc9120249e81800fae017c04468214c016038140882bf000de818ca24314017c503e10e1f501010a70302522110606a88c0c017c503c98c1e940424f408c243618a30183060682a012023ca85e805840f8c8578440482bf01888c1c314448460c8010a68f0217a0305013e0b0459581c0f42179011530054a1060c461010bc884491f808442ae417c60123c885f050423074485800a02484f443079144063d8030954862804f8a790450429012c604a8a20113c285e00d1424f02c50278532290c505f180c095300582104442f8480c27c063c0928508cc1c20fac017c04448514c8108380c408a23a29049728f84302247e013d2030509e60ae060c060c00007a4422e0047f413e10c14d11812f420c2427980e418b018028400da098c4051fc086c20e2782583c28884191e602c1c302600a100a6688c0f8114503d9031111e604864b1791410ac0140c70430901033c2314519814f480c007d703c912025e1141a1050b18031088460f4210679062103ca84551918f44307c1105301c08e10a0241421128b8914872fa40809067e003c30e019e418a8e00c01cc0002308afc06207853c80a8251f18042f029261618a026221642822180123f81e404546f0480c447981a090e4851f803105203d00c04220f44b01345607203c281f8058f620808067f028418316028222113d2030511e60f8420a17a14048a23a249e4180a404c15c2124208f243037844041bc0b1f0c042c20f0a1344704306280862a921011bc031015f8026a8c0f84115013ca30de110130450b1810a228084c22e79005453d203105f180284f306225070e5010c600e0040c123f8190c862f28480941798003e3a05f0901a085300720c042224f02c251318a0a3c281e8158f4820a44479838018e0982024208bd2203f10414f060a12436188823f2085e44221450a81cc002a04864b11344707e208281e905804afc01427982a818311830002198a23221e0970888f3027a20619a2302505e608e06029600c200520fac047b006103e0a54d11810c2f307910148c01ca1404e0442320b0c41e8458f28280978618211a838181f60a09808470c0c0220a0f3852610713c12c0051f90fa0880c427850a58138053000844bd083085f18086460e4407d80be0283e144423014b02540c140804f0ac1145707023c291e805824f8c02447982c418e018202021a0be300581e60f060a10379061a3c084551191216048418a9430060f8210647983c108a845958148f029178318029c0a107084418093d031f01414f4a0211144746813c28145e6021052b8600a1090840f2a0147f01bc02231f08606826312247e00c47080f0028102923c0a405f190af00a0a247e013d2030d04c620e1620214e0084108cfc0607a10bc8a202d04c6200fcc817c05060214e0444c4228093d031051f8042f8c04221573ca0a025f090121053a2600a10908c428e781054893d030509e6082f8c0645218b2242c0060b020150bc8851e18602288e8fa5010b103c28055f800c57029800a02484866314047f03ca0222d8486204fac00547982821ce0180280228123f81401e544f063057c0405a090e4819f8031404c1d08084220f8438217814abc8202891f804f480c5221170381880c07a0240483f3000de418c20f0a4231473ea02021f0870216032242889110c40f0a179218020bce05f0901c824b1781505301110a7043090212198c409f1c0ac420e790450422bf001e8c60a0e40c414c0008a24f40c417c603c8a08508855c288f3017c14048414e8850c04242118a38101f706c2431107d60233c0311e1860c8f0031802100450cf80c7941051bd0202019fc0f20888a5131888414a087380228013e0b0954862af40808067f003c30e1f405012a602821cc000a2af00a087a416113c2311e8860a02f0a3344604c5602106229080a3f0030de110106f40c7823050bc0a82c511913010a02588e450042f2211447e02110ab885f180f82221247c10831d10a60028092093e03085e842f2220a4007d523308385f08600a60383112110a00fc20c7d0440711183805f980f202a0a07c14885110a7003814208aa322101f70c8643122790613e10c051f1808e70300182100450f448c6078508bc90c148941c808fe057a0407021438507001051123f005e4501822f0a47c21812092e5e850423018203d180a4200f448c4017c5183c88558841c80f8e047e00630260c8506021052203ec04595814f0630207c14be822021e8960a1600e042c0c0140cf80c37c0407c90828019fc02f0888b4131882842a087380228123c885e50901844a2e791110903f301011e540c5470014310848448fc04792180a0bcc1e509014824b9179440602140a744309082be02021e586040f4a127a2063d088844551910c46029018e43000f44b04017c5183c884d848628fc00c407c7030218e0406822211123f00509e60f8820a17914048a23a249e8180a404c1722124204c263117a05061b08381e5860808fe07a0305380708098b001028293cc0891f80aa88c0807c740bc8a03e491010a508e5800a02900a4f30501785103ca84944872f8820a447c6030181e8406020a432290c41e905820fcc07b024043d8830451991a086084608e410224f20c791210a1b0839001f54f2820a44479830052e0980844223110a384551910c2f30784305033c2309e1860b860031810c200584468e7810548be10c148941c828fc044279832242381830000543f103181f042f22480d22307003eb805f01118085321410e05104f8430037c062bc12021ec818268ac0f900544281880d08b8a4032092c41e8158284f30127a0623c90c1551181e0e0084188c4006480f3852310703cb0c05f0111880fb07825053210138604c08045203ec0455581882f0a78501493c12c019f0188c600e18180a01420cfc0217910a08bc299049620f84387c50108c180e0c46024282203e2845598140f8297c1110903f3001f80588c1c3010131080c0fc40c7d01407103c2805f190f240a0c23507085010e702221440213ec0cd118188f8c00047f40bca203e489018a108e460c0009424f40c441785113c8844511d18f44307c110530180ae40602424003f320de0111828fc06261071bc1202411f900e10a23803801114c0f30179140608bc281f0870c824b17a05053006088f060290403d1231801f142f06305261072bc0283019f80c0908e1c080841424f40c79410510a3f0108855cf28480c1478508414e8850c04240293cc1e904146a88c08047f43c8a203049e1421450e414c002900c8f30781505183d085e4091148a631017c6420214c8504381441bc22031f0860084fb078321098a23225e45010c450291c0c2220c40f0a0157e00bc82231f08604826b17a14108c07080f0428902123c28545198104f82c783110903f3005f01418c15300183108448f600c37844041bc0b1f08414820f2a3344604c062809622911008a2b8209e158c4460e4417980be10c091f180b164300420c000e822f0a24279808a23a291e442f2820a427c6030172c0108840921223f0109e8182f0c3079114048a33225e814180850c1523128200c0fb0207950a80bc285e0870c8a431427c6030260c8506021050be02221e4870c0f0a12247e013d203148c41c0e4602901c8030148f8217941050bd0282819f80f0282925131883054808738021812192c5e005542fc00c341618a033f01141e60e0850b060c00086484f304117850bc8a02914872f8028a47861830180a8e06028242bc82021f0c604826b17a141093d2031005f140c5602814c0c2400cf80c307a10bc0a8285e054184c60e107c7002901e0444c422823d203085e4422f2280c7861821128b9e84142301820351c0c4204f0c3047e0060a13cc1e4890122a8c89781506021421470b0a0800b3f00981e60aa88c0807d700bc8223e491010a508c5902102a060f4214147e000be38188851cf0a22117c24043054c89802841403e10e1e44052af4080a27c0610a3f0148845c0e10a0218e80901c2f021178618013c2b1e4c042c80f0a155460431c10a062290900bd2203e84442880f8a7841152198838819f8030508c5908082a0884f30327810822bf005e0151f0260a5164607010139406c10241023f21e4091188f8c061078518a232249e8180e404c1702120214c24b11164707e20828095f800f482c127a062a8183018b00101803e3a0944872af8080a7a4061123f00501e702e0620260c8010384468e1544647d0a0841f0870284f300257e02a4600e600c000563f0031e4450144f221790505013e0b188851c304043141c8c50020afc02783182023ca8d51181f22029061798030628a1c20241801bc0b0d05862f0428a0378162223c2851f1802a60780180a028248a43917805460be300891f804f480c5223070b8188098320040c8b2383001f544f420c6452188bd10c0911f80b1600b1808080866f028087b4062118a39f10414802f8a27a4060c1702160428882030bcc15e81014aa4310057e43c028a95e0901c01522262c00450af4080fa1210833c231009e54f2220a5164607014231062850a02330839e05052f24480927a0600beb009148728890b00182e090104afc03781406083ca9f104144a24392247e00c06280f42021182093c28981e602a88c8807d702bc8203e09414c0548c58021028822a8c887825c32290c49e9018448fc0141798238580a183000116023f800de0586f0480c417980bc10e0d511813160202528c40224824b94221570a13cc049e81888f8c047c2183a380c006030001c0a3f81e084546a88c0e07c108823f208de01831450c052c002228c620e178244528b0c41f8418f4060a4047f03205880e00c42105123f00149e60af808087931808a23a3ec09010a1820372212420848fc0247910bc88a025e1860482c39227850a02600a54703108219883841f1904c24b14147e0033e031f04442387043014c002414864b1134470623e3001e905804afc07922406a8183118300021a111a385511914c0f30007e643e902021e5860a960039800c001508afc0127a06320b0c45e450100fcc879405042941c0148c42182803ca8091fc040f8c8554460583c8849e8818311c284600a100a2a8ac0a07a50a11a839f0444240fcc007e01623070c0404c420323d803011f5806826317b044043d20b081e542809602854c0c4404f063007b4062918839f50101802f8a07a4162027021604a8a022203ec0459581f82221207c148bc30c019e118a1600e042c0c0140fc02c7901151bd020309f018208fe06321070c41480963201409223cc11e901820fcc079024448aab025e091180850a5600e2110⟩ [0x412481556b5a0fd,0x33086f81093e215,0x191aedd3c30df85,0x451e3f0acf16b0b,0x3c6c2b36be2b045,0x374323e23cb1c7,0x44973c8c9226681,0x3c1e4c1623e4023,0x1be3532a0224321,0x13d63ffc4290379,0x6f67c7fd2c5bf3f,0x286107b12f00b11,0x2faf36c7b4bcf21,0x16d41d93ce66d13,0x332ea486dbf0229,0x6ab9879a947a9b3,0x348671d72ea8c0d,0x78ca738f1d47a9,0x2de1c0ebe10437f,0x21db1b03847ac85,0x260280180d5d293,0x4acf9440e68f2b,0x18e6d448877bbed,0xffceaf72879eeb,0xfbf6146a774871,0x1433ed4aeef22ab,0x6d922986cf46007,0x4546a88ac84b9c9,0x18fa27fe2bf18b3,0x16d36ced38a18c7,0x2874053c8045287,0x12c0979c2d9456b,0x1e57e63f5f090e9,0x39ce3a007b076a1,0x3975b6479c520d,0x6c47892b12ef7cd,0x2873811afd2dd7b,0x6c57c36a6791aa1,0x2faf3a2c8bb2ae1,0x4124b67e64e145d,0x282d5dd49287901,0x3874a68828ba1a9,0x7665dec2e37427,0x33246115f01173b,0x6ad3f197af87469,0x240c16dc8d49a1d,0x78e0db5e2a48b7,0x6dc59b2eeb95b7f,0x412e339965a2d1b,0x32c9b7bf4123c2b,0x10017f6134cce1d,0x22bd0f079a14883,0x13b9d86da7938df,0x32ddac529f66873,0xc1a0da68262a49,0x3aca03c3c4a4a21,0x2e3c6ddd56c41a9,0x74d17fc45d1aee3,0x74d1c73cab04c21,0x21d6c56f7d3be7b,0x1e57fcd518296b5,0x3aa06218af7be35,0x1df5f15eb33f151,0x1c9d8bcdefd1d93,0x16fae09199dabf9,0x6dc0357d69edff1,0x21c87ab114985bf,0x44c1dc6dc4b0eb3,0x6c2bc993d419fb3,0x2f6cf43e5cc117b,0x27cd8a9036850af,0x6cdd5c6bf1998e7,0x20ed7c37b62d831,0x6d95e6afeb0dddb,0x3704d9d08134685,0x6fe33b69227f70b,0x2fad9ba846d5197,0x12c1956da731617,0x405132490b7484d,0x6fe3ebda2753d2b,0x717476e67bf6ad,0x465c5465d72d7a3,0x12a53b2a235b2a1,0x1c9be740300932f,0x1e2ad14fbd5d075,0x6fc1e3ec6be8b35,0x21dede04d58fced,0x6eac2e186e79377,0x78ca709611d8b9,0x1c9bc73c7bdf8ef,0x6d95fa6c7be2a1b,0x6b45cfdc9acda7b,0x1dadb1b27ed9537,0x1118448861eddc5,0x27c9d9461da5eed,0x2df701025a77f5d,0x6f6192ccc5cf973,0x7132c6770af9adf,0x362fd9b3270f5bf,0x448edb252b26575,0x7539f0b1d060d2b,0x28738af0db6089b,0x44f3843b584d51b,0x25c2e92170b1cc9,0x25c59732d70f88f,0x6ce11b29791333b,0x7642ad9034bffe1,0x27f921e24ce969b,0x25f3eecfb714f8f,0x32df8fe56ba55a7,0x3aa01d39cd03b2f,0x3618c34627be505,0x71639f6a0571a9d,0x21ac3b5a109e447,0x7530bd1fc436727,0x74d8f41ce64ab41,0x25a93249f205879,0x3c7930fa4a79799,0xc9c8eba2272175,0x12c08efb437a5eb,0x59f73d2132f43b,0x6d922958d279827,0x28175b84eaa7a3b,0x20f42b946f37b1f,0x3473f5c48360665,0x22df0fe14041b95,0x4003b37e38faf8d,0x1ce05d054d09a79,0x333bdb5ada30b15,0x3339fc1dd6e26dd,0x25fb0da3fc8a08b,0x35fa4457de35e69,0x1db1fbc46508d65,0xfcab6ee2608cc1,0x6b3c61f6b3fa1b9,0x44627b865e792b3,0x504bd4d7b39e53,0x6f362f2fedb94b,0x6ae6d1365e930b1,0x22df0bae68083a3,0x6b45cfdc956af4b,0x35c5386833c05ef,0x4470a5469caf301,0xfbd903ba25aff7,0x713f9fce49682d5,0x27c9c35be2cd43b,0x2128f87c7edf181,0x1ce96d49dde8dcf,0x25c5dc4184d002f,0x20f208cfd36b6e7,0x21a79ae108ffab7,0xffd00131ebd193,0x1023d29affb2dc3,0x6d9a37c65c9598f,0x27d2a3fa1f18069,0xc7501817c57bef,0x7535ea637cdec8d,0x23dafd4780a60c5,0x28736444cbfefdb,0xfcca2f54bc7a23,0x2fe2b72d8a099b7,0x16d462a23e3840b,0x32b30c854ad5173,0xffcfeb2358c5ab,0x3a9ec394feb8893,0x6d927b87811c185,0x412177098e599f5,0x32d736011552f27,0x6d95fa6b6e9babb,0x3cb1e9ced287a6d,0xc3ffe63703136b,0x11129df4449a029,0x32d076defcf7dc3,0x753d9e858566601,0x194be6f1901acab,0x35ba2ffe040f0a7,0x6d08b1ab10f6d9d,0x451e406bb8476f3,0x411960df7aedf27,0x6b3f5f59642b46f,0x284b7101b0f900f,0x71564c7109ca72d,0x4ea44b78150a33,0x713fa026a4b0e55,0x2f768abe2a9555b,0x1433d9f4e74164b,0x1929583161c9537,0x7662df2c41a95d,0x78dc5daabec00b,0x712fd8b3265bb8b,0x1e5baaa21e99a1d,0x6b160faf125965d,0x76404225e3addb5,0x22c1eec5f8621e3,0x1ce5a61df5151c1,0x3331df32b59df6f,0x32d736683542847,0x6cd90b43d4367b3,0x286120ab448eecf,0x6fe37eb6a580e5b,0x3ffc3cd1f3f6b8f,0x191c28d7c3fba67,0x32b3519589cea8b,0x3c14cefd32eafc5] [(209,0x103070703c000004900000c000000000003430000000045030343000057030c8dc300000c000700002603074607c70c43070749070cc3240507780c5f051157c01107110c0707070e0707417107397f079f0303c39f0c780c0c5f0c0c78180e030c139f03c30303c3038503030303030e03035f0c0c0e035f0703c08003490385035f0c03800757039d030303030f0757079d03c003030303030e1ac10378240003000900001803031a00004c000009240000001e03031e0000000078000f94240303032d0300001e001e03031e030700004c0009942405030f031e0003000026002400001e0000001800240e050e9c050e095f050505267e390958075f09090c057905070e2d5e05050505660c0909090c18090e050e079c05052d07075307090e57050505070705050ec000033800220c07072020050505052605052094000099000043008b004200070000570303390000572c00001100000000c307070c00070707074d0c0c11000003000000190000199405650765050505941180004f00002f0500006500000057032c00000003110000006e0000004d0c0768000013033e05053e0000190000000007620000000005001e03030700050705190903090500002c000300650500000000091e03006503030366070739003800380303b3801e000000730300001965073907c3090780073803038005890c07070707076c03050303031e03036503116e030303030516071e03036e07056561036c03c303035a03030c030380650e000511050303002c1117000517460546057c091711050505250505250589114309c711112c11091e09c809090909c82c00006509001e000009001e11090911098b0545053b00001e180000650500006e05090500180005000509090903030303036a00090045000011000045000300161716004d57032b030303220322032d0505052d6503032d050303033903039e0f0f0f0f9e0303030303032d0f94031818530394030303396124070752000000380303570026000303004e0303260303030752200000007f0303090942090905030000090f004200004c090900050000890303bb3f1194030000033e00007700380300033e009400002000001a05052009008b00004300006805170009341818420f0f380f0f4203031a056200003805000038053f0703075903030338070720030303032203a3000300030007001f0007001f03030000000037090909173f0759039f0300009f00000700173f0793070738070707071f0707070743093f0303930393078403050303039f03039f0307030f050f430303032c050507373f03035b03116e0303031a030303113703115903033f030303180503033f03039f11941818261118771a18941a11119f11090e030303c00303c303c3030749099d03030703720c165e030307070305b20303092b2d0979000c0000001349090000099e0000000c0f0013009e0f0f9e009e1e05260507580705052d05c0090f091e00c31100910307032c099e05072c099e0305000000051e03001e000000050c03001e03031e659e0000001e0000001e0003650303cb0000090f00090f00000000110500030300030000570000000f0000000009099c090905031111110305090905090505571a11944300a90c460c09004609000000940900572403395707380303c30303030303395f390507052d5f03a505490305001e031e0000030c031e65001e00001e03650303037e000000930593033803030f03050943030003035903038d0303593f0505117903030505940339030300031100000000000505940305000000039e0305051a0303571e0057094600094300001e09009e03b303032b030303b303030303460555000061000000c003000f3f0000000303340c073f070707070c5b07079400000326070700030700070f00000f3f03030359840000110000520000000038000c0c0f110c94242b03073a0703032dc005050707c00349050000490000000c036500000003658a0003200000003d07002003030352038d245f6a0c0c9f0c4900009f250f25259f6a001e0303036c03036c0000000016030045250003590000810300590000000700680000000000000f0000000f5b1e00001e0000595f000e000e0000002c0300035903030303031f0303030e5f000e000e000000001f0300035903000003001f0300465f0e0e0c0c6c1a0c0c1f0c5f000380000e00001e0080000000000062000003030503af00008000000303910000001f1109916c00c2030e0003002c00000018030000030e1f052700aa05270000051127050c05050505053603030303580305050f0000000300000078000300000303004505050545b200af03af03000009030f09095900000e006e032c033003aa0305057e03050322030305033005b2098009090745070759070780075f002c00052c030003002c0009090309090e2d002d072d0046c300729f001685090938070700002b07073800000000000f00006c0f002b2d00002b850f2b0f0f6c182d0000002c0000119f0f0f5200000f9f0f9f00009f85070c2d07000000072b0f2d000f0085072dc30f0f000f2c00c300c3002c070f0000072c00007a2d00002b26000057c300006c38380000000000320000070c3800002b070007590707070007004600003a0000885f003809002c0f000f380f00c30000096c0707000000250000076c0000250000070fbe0700000738070738000cc02d184d18ae0c0c590c0c0c590c180c0c0c6c0c1611003809450700380000001107003807002d003a00007207073200000078070000000f07002caa0000000026000913b200aa0f0707b20f0f0f26070f0000000076070f0707071e0009c00707071a07070758000f0000070700451109131e090707450c0f940f0f00110000001800009100000f00000043001e80091a80098086072b0c070916092507810707076e07071b095b0c5707097807075f0780095e09096c09079307077a075f0c110c0c0c5f073a07096c0f0707096e800707070909720727072c0f09079307070722070907073007b20f0f090909090f2c07070707802d00002605200c000589035703038b0303053000004100030700755700000c00050f00008b03030700c1050505c10303030305054503070305000020030303460c0000a6000000910025250020050325030000466a00000c0025002000034500033e00000303030009030307005707070707070903031a030346050505a803031a030c0307030f570303030c0c030c03570e005f00008500000011498b008b008b00008b134d07398b18076b13138d0f2727180f071111075211118513521813161318114d072700000049800000006700005f07070739002d07072d0c0c6e00000000001800c30f8d0000002d0700070000114d0c11111818114d0707074d006e0707940f0000000f0700000000940f07000700810011070707070f070761000000270000912c07076e07070722452911186c0739181a072d075841181a181841180758181876181107073a18410709bb09077f09090707261879070726070729110707070709071a0709090709078007070718071845114c07079009261109180707114507073a2218091807073a0907094345092209094526112611097707091807451e031a03035803030fc005050539032c05036505001e0005001e03031a00002c050303030f1b0003032003033f05110503033903030011031e0f0f000f1e0305030303031e0061000f3003003f0000009c0f0000000f001103840000000f0019c0245f6a0e610e008025009f6a001e0305370300001e00250059008100000e6e00030059005b000000005f000e0000006c00030e5f0e0e0e5f0030001e0000590500000018030303370300a00000001100000e7803030303030305b20000030000180e2d0022000093052600003e00003900033800000000004c00650000001e00005f00000300072b002407030f0500002c000500001a0000001a00244c0000072b05001a0000001a0526000000000526075f0007000f00070000000f000000002600003807070707094c03034c050000380003001e00000026002400000000000526070000000000003c07070709091145000000000300380e000085070713000085073a0000002d002dc3000000720000009f0f9f180016c30086050500390700380f182ba0a0000065c3a039055f00000722000059050007590759000707af07075900000f9f1807078500004905222b00000000220505220000002d0c0781c300003a00007f050c45000005008407000700af00050000a5000739000c7aa0072b0500003a00002d07c3070785052b000000008505072d000000055f0c0c2dc305002b0000002b05000046000000070c0f8507850507850505078507c3c000000f007a00050f000f3c0091000505370507050f05050022220f050000050500003c0505051305050505056600003a1352000000002d00058a05058d00000f070700000037af00aa0700aa000007000000300000000000aa0000454c0000c0000f0f0f3c0f00003900000f0f160f370f000016301f0f2680075e075f053a053a0580057f053f380505075f0505053c052d050526050505052605052605053c050505072d2d0c640720050c052d055f05050707076505380505380505c30505c305800707070707073a5f056c0505930f07075f05059f0505072d05050507071805050f3900ae00196c00655f00002500000c002200ae6500650065006c00193a00255900be0000595b00000000005f0000380000450c002b0000935f0c38000c200000710c00460f0000000f003f000000000000c10000000000380f00000000910c0f0c0c0c0c4500000c0000000049000c000c220c00912d85035e030307036b03c30911170f0f1309099e13c30f0f1e05050705055e09099103c3099e05090303af03036509090303036503bd0503bd0307bc0303030394030303033d032e0f1e090303031f0303990303460303030391096c07850907810f070785070907072209c309090707091a811309191317091355030303030303059107070f070fc3071a07070709071e24c3072d00002d2d00c3850000a000003800380307032203032b0000002c0000180000185f03030505130303030e031805136605051305050e05180566033803032d0303030318055f03050000850000031803031800000e00031800220003000307af0300af05052266000005002c030503050522050522032d0000050003220000002d0785c35f0003af00030300039300005e000000030c008a070c078a0005af0003af2d004900008100038a07002d000000002d0c03032d05052b0003050000850003850c0c2d000585c300007c03058a00008a008503053b0503038503850705c3038a00002c05052c03032c05030505af000000005e00001800052c000000039300030003002c030000490000000000005e000000003800000e0000002b030303650300000c0707073800032c000c002c5f5f0000070065000000009300005f00005f00000500190e0000002b0000000c00002c0000000e00000c2b2d00a0009300002c0000000e000000005f00861b00590c00670000007c000c0c0c0c000000a00c0c5f160c200c0c0c165e0c0c5f0c0c0c0c5f0c18160c0c0c5f0c180e5f0000860303be00005f0000000c00000000002d03032c03054305030303032203032c0703c3076e0000670303031800000e000000007800030703002c03200c0c0e0303030e030368030505057e0305030303030e0c05bc802d8607ada0055903070e030393052d03052c0703810303032c030c2d03035e03034e07260e0303030e05180c0303070e03030c03050305050e19070707190c076503038f07038103030e0303072d0303030303032d032c03031805030307030e0303030e030303800303030503030385030303030307030c5e050505050505af030c0c030c0c0c2c5f49002d07110005110000056c6c5f5f038888030303034903b3795f050c057900031100110000090000002c050576770000056f00a800a8000000002c05051b0000008600054600000500a85a0000004900008b00000003035f035f000049000000790000030c2c004900001100004900000c2d2c07072d0709072d075765030557050c0000000005035e030300033800000000050c030305949e5e090009200009380000000c099e09072907099407099d0907070c0909650000072d00c30000005f0000059b00000000070c00000007c30000002d05004680b3076505074e0c070705050505070ca52b006f1b1b460c191b0c220000000c5a002b000080000000002f00002b00000000008b050c004100001800009900006b00075e00004d000000b50300090045000013030000000003033e0000000007aa090707450000000000112d00000000110000002d00000018030000380ca0002d000000c2052d00000000162d0000050000200907072003030303072d000000180303030307000003050003800303036c07000067050000455f1303090003090000720903130300000303038003000345074605770505055a0505052d070505056b0705050505090507671e00381300c3002d0037c3032013034303091303661109096611b2030037030937000300002f001166032d0303430900008a0300002d09c303430903033800002d09c3000000202d0000000000008a00090900af003803003800002d0000003800005f0000192200005a000000000000002d0303030311030322030303030303030309b380002200004f056e0049000c4d0000002b008b003705072f0007300005af0505050505370705170c0c680505072b0513050505c3058b00000500496e0000850500006e0c0000006e0067070c13078b004313007a050300650000650000002f000094002900000000000c0c94070707070707650000050000056e00000c00a0000000180500af0500af00008005050505c300000c000000a000000505af00000300000003000300a52c41034105b5008000002d0e0000139e03c300002b00009e032600003200000022000303260000990303000000420518130513139e0000000300162d00000505990099002b0000800500000000320518030500001b001b9e00000500185f0000050303be00005f0000000e000000002d0000000e00005a000016001b001b7a00002b0080130000033d0e000300320003000000002b000018002d005a000081050300c800030303031803000000001853000013000000000e8b000013000e000000001800001300000003002b050e05050505050e055a5e092b0945a00f452d0c070c07071ea08b070c07070c070c072c1109a0097f073f090707590911930f0707112d0c7309074e090707c30707c3070c0c380707070907070c1a07072407077e090909070707090c0924071e071e09090707810707c30707072d0f090f092409a0070707070707072b0f0c0c0c0c0c0c1e5f0000003d00390505056e076e00006e4900370f11520305070305050003050500070707074d07071105070516af030707af050505050505b50505b5030303057803033f05050707af05050f37050713bf8b05188d0503034b030505054f05058b030000001100000077000000002200030300000509000300110303220000bb7803031f030305070303050f0303031a050377053b053b070505560505053f0505050f054d0705160303520305005200030005114907050503006e006e0700000007076e0000780303520505af0000001b8b07070505030505050507054b05054b0000000778000000050943030303090505054d050500050507073705000937050705be0000004d8b3b000943000000a90000001300091f090918184d00008b00000000054d00050500058b030303090505053f000000000005054d00000005000509370303034105050557780705030000001a000000000903058b0705030505850503037803050505073705058b073b093b0707075609070707091f074d030059006e000005030305000578050505070737004b0000079b05058a0000054b0000000005520000001805000000002e00000018000000850500be00000000340000009b4f180f050fbe0f07070718130507be0507070739075200001f0000490f00004b0000be000000c200000000004f110059000359000000410003000020000000007800370000180952050000780500007805af00009f00039f009f0007002f03370000320003009f0300000000003b0000003b0000850303003700000000000000c2000000c20700000703000700000903030903008a0009090005a600000000005900003700000519030307050530031a05270000000000009f03030530030300000000760003c2030305030303030537000000370305030309030503220003000009030f09030020038a078a009f030007af0000000020070000070037090925090305030307550907070709070303035b1103031107050703033400007700097600000076000000200000090303032200030300c20f5800001f0f00008a0f0f0f3e000000001f0000000f0f0f0f000f0000428a8a0707072f090707850707090707930f079f2c05053d05056e03056e49033711520707850705af0311031103033a030303110503770303030503770505070705af03050505034903af1111520303520305118b070503050585050303054303050505073705058b030303058b030303030311af05370752050737050507050537050707078507af050f0705070752030303030303930505050505af039f039f07032f030f030307370307038503070307038a038a058a079f030305af0303030393051103050f3703070703030307070f370303030703110303030334030303110311030303c20f0f0f0f0f0f0f0f0f0f0f4207070707160707079f2c800c0764070e070c073c65640e0e0c110c0c460c0c645a0e0e0e0e803f0707070e07380c0c1307073f079707073a070797070c97070c070707073a070c0c22070c070707070c94070761074607070c64070707460c07076457070707070c07570e0e110e0e0e640707220707610707070e0707076c110707070e0707076e070e800c1b0c0c220c5a070e0e07070707076107c3070741070761070707070e0707070e0707076e070e80070707070711071e220707070e0c07072207070707070707460c0c290e0e0e0c0e0e0e0c0e0c1111160e0e0c0c0c0c0e0c0e0e0e0e0c0c07070707070707110707460e0e0e110e0e0e0e1e07070707070707077939030393092e0305030719072003030393c2030e050507072203072253032000030000190300000598000019050e3c0000030707007a0300001b3fc203003f00000052000000930000c203052707073f39035900009303000016070016073e03056e05050516030000000700006e3f007f0000160016090005031111003f007600003e0003031100057f03030000003e000097000000490009001600001305000505003e0305000000003c00003c05058a0000130000000000008d2207001603038a030000160700008a00054953031603535300000000007f000059000000000000bd000000031600000009000000000000bd3e53530f09077f0707be07070f0707273e0303030353030000053f00000000530000190303050505000e0720050000003e00003e0000530505071900000000000000009c0303070016031f00590000930000030307001605030e05037805030303990303b9030503030727033f27036e0327030e05200505050536110003031a030303032e0303030309990505830303030903099903030703030303790303030907072e03030303030322030349030e051b050e0568030303030303030707075a0303030332bd031a0303030e03030309030303031103030303035a03bd00000000220303038a000000001f03030353030353000003030000090e00190303b900000000000799000000000007002e0000002e05050507193e09032e03031303071303030303031903030303038d22002200004c0000001f0000070000c707070307006e000e07510507000505052e0000000e050505090e0500370e07059d03070e030303038d030505050526051903780751078a00009f07079f0703070707000700000700370707075107070351030307070303030000000700099d031a032705050505059f0713070e07070961000000000000000000290300000000006e0300006e0303050500030303070009090909003700bb000e009f00000e00000e00000303090900000003781709b10717070907070768070505053905050e09090905090903111100000f0e039c111113110e000e0e1311110e00030e0e03000303000e913807072e07075107073d07032f0351032705030707420703036e03030005052707072e07070505755107050303032003070517030507050503038a050505058a00070f0707071a0700008a0000000020009f03031a1a05036207070f07095103031f00001f0500030707070007070703000736004203930307000505c2050000001b000500050300006e030505000000006e05050707050705200f0f0f1b221b1b0005050000070509030300000007000700003d0307030303030305034f0907090707050505050903bd070755090907200707074f07090707200907070909090907094b0707070709070f079f0707070707090707074b050f072005050705050f2909000000000000001b000000093e37070736070736070789070e00110011000009000f530000a4077707680000001100000e00bb000009099d0097000011000000a80707070025000009cb0022000000000000074f07009f000000110f0000009400000011090e000000090e000000000e00090000000f0f3900002e00003e00b50000000036000000000736070000be260707130707070738000000001900009b07070907070707092207092f07075107079d070000001307079f0707000000001107000007003700200076000707000007090726070709070e070700000000000700360700070700070000070037070907070707070707076800000000000000001309000022000000000e0f0000003607070707070f07079f00000e0e000e110e000e0e9178ae001900a5001903be0000be0000000000bc00b900001913130003170000030332031313a5130000727a00bd000053000353000000130000bdae0000000000ae0000000000ae131b0000b900130000530003000000531a05031a1a00003c00000000002f00b900003b051b05030013001a000003051b0000bd030303030303bd00000500000000051a000000000005251b0000000029000000320303561a0003001391030505055913000000680000006800000037001a1a1a2f0000001a1a030000000000000500bd1a1a1a1a291a1a2955030005a31313130000131313191300000013000500192919192519297c000000131300000019192f171300000000000000000019133f2e11980505390705055905053911058d053909058d050593092505053905050558050505055820050505050520aa05054305053b05050518160505a9090566050509090505053f05050505050593059309930593050505050522053f05090505098d0707071813113b053e7f05053f0505c105070505053e16050505c70511090734073405050984050707710705110505070511c10505050505079316161619221616c111111111111116113f0505050505050511c10705171316850505054305130707071605130505073f05070585051605138b050505050505070505be0505050505051105051105090509520505731109094d0905050905200705090549160539090909090909091909390505050513050507050505be050505050505050516051305189f03030903030509030309090305050c038b790000000c000057000f009e0f001e05050505050905490019000000c303032c099e05000300001e000000000c0003650000000000000365038d00090f0000008d0000050017000505050909438a0000001e00005b0300000f000c0003002c00032d008b1313130f0f0000090f090000090057002c0f0f090909092c00000c0000090057030003000500000057000f0f00002c2222090909091e000c8d00190f000c00250005000549000000000085008a05050505050c058a00000c000000004900009700002c190505130003004905000000002d00030000050085050c052203030303030c03030c032d0000000c03001e0000002c050000008a00090000002c00050049000000000000000009002d00000500000c000500002c00000500000300050000052b2400004f0016036c03ae030016006c007200006407001600136e00000007ae03036c07030072070007ae000016ae006e00003a000303a40300033e03c2071613130772001600003e0000003a0000133e030090000000000000030016030303030390373707070707070713200000250000370096030016000325000016000000007f07000707070003036100000000070003610707000000070325070000000700000000590000130000890003008907000707074207070000006e000061030303030707030303610003070000000000000372070707070707070707076c0003030300000000000000033e03a60013300013a607030025070707073f07070000000000000007000084071307070707071613070713078453057c078105057c050507050505576f2f0505bf05055b0e0705af054b05055b07071a05050f050e2c05052f0505372c077c05b1050530050505b10505050e05300ea6260707070729263705077c05af050530050505053d050505050e05300ea60e0e0e0e0e180e0e7c050505050505051aa60e070e0707070e0e0507850707830e07075b07070e8807070e07078c0e070e990707070707071818990707220707070722c805370507b205070530050507050f05300505af050705051807050f990f0f2222260f0fa6050505052205b10707070707070f070f460e0e8507070e78070e2c0e810707072c0e07070707180707070e5b070707071a070f071a0f850f07070f0707070707071a5bbc0f0f0e4e0e0e221a220e221a0e070e074e0e0e070e43070f07070e220e0e0e0f0e29070e0e070707070707070e0e0e4e6200000000610000005a00075b005b050505bb0c4b0303582903037e00000f11420000110ccb000007001f00005b050c00000c910f0c1e580061000000004d00000000002905070003000000b10303589d0505610505050707320505057a05052605050505057e090909980509070905092905050f9d07072f057e05070705057e0c5803034e00000009005a00000909009700000009005a00099700094e05090905095a0009b10c094b0303bc2900001100001105051e0000110000001f0011007707b10505b305051e0c050507053205070f07585b0c0507050500030305054b00005800b1000007000311000000071e00001e030303030303b3030303530505000307071e0303054377001e001e0303b303070377000c07070c00001e0f07071e070700114500a5000005096f0000a500a50505530000000000006f00000000050005532705057e000900000f050500090000005bb34600004c09059c050505058c0005090005000f0500910505009c000505054e000000005a0007006f0005002f0c0505450000001f0500000500450500053c0000b30505050c05050c460c180c0c320c0f0c9129a505053c05050505260505050f050505b31600460c0c250c0025000000001f0c0c0c0c0c000c0c005a460000260505580005004605050005008c0500910000006f00a800a80000000000005300000000000000620505059700000005290000001f0303290000000000050000960505056f0000000018181318130c00030003275a036f0303ae0303810503034e030303030329030353004e00034e0303032e00070300000065000003004e0000031f00050303a60000004e000000000009410000720300000003033e0705760000000500004e00000005004e00004e0000000c0000004e030309050503096f050505050003030303110000000009530000b300007700007100000000b300000000005a00006f00034e00a8000000001f050000290005050505000500005a038303aa0303bf030f0f0503030f030503030511111111031103030307071e1f1e071e0707072b0707070c430c070c0c130c07070c0707110303270303033e090509052703033e053e030305052703032705050505a60303270505c80707071b0303052703030305030303030351050c05070c0c0c3d0505050505050905090c090f03030303070907050503001109421109171109091709090909340707071807090716090909421109070707070907090905032709050309052709050305030327030505055103050903050c050505090f0303001a179e0ca30c9e0c0c0f052e05650505050562170000110000110cb10000620f0c050c0c680c0c05050f05b10c050fb100007200b1000c0c6800620c0c0c620c0c000c0c170c000000000c0c0f6800006f0000bf0505059400000027050005050505000005000000620000000000000500009e00005100008600000032000000410c0000000000bf0000050c0c0c0c0c0c05056500000000000000860c0c0c0c110c0cb100000005000000050000005e0c990c0c580c0f112f0f0c0c180c0c0c0c0c720f0c0c320c0c0c0c0c0c0c0c0c320c0c0c0c0c0c0f0c990000551111c00c000011006400000055002600000000260c0011000000110c000f0f0f0f0f0f0f180f0f0f0f0f1b0c0c0c0c0c0c0c0c0c0c0c0c110000000000000f0f00000000260300430000001600004583008309008909b7030343000011090016cb000303030f00098900830000c10309b709090000000989000309097500000000580fcb000000000083030f0fcb0000000009b700036803a9030f000003030000000f0f000300bf030003110000000000000fa9000011110000110003000f0000000000830c00000c000c000c001603cb00006c0000001100000066000309a90c0c110c110c0ca9000000000009a909093209090932090909320f090c11090c09090911090c090c58000000000000000000a9000017000000000000710909090909180909090c90b9032e0003001f0000bd000300000000b900000003030c0900000919090309030303030309030309a003030303030303110303030c00000000000000000000322e0701),(206,0x15d010333ab4a02040851060f443602033017023003a60255a6a617ab30032701010851080f4436044851052a07054f05051608086b04027a0262020562050721043001a301556202a3057402756202a3020275020562747a09090b09092c6b9c27b1307506b206b230030201196a037525013401b23006c0b20306b20334b23057b2b2076b0b1707076e0330a60358055704b1080f034401c00302025a029c033001014501a39c02629cca9c629c0b4602af6b0357c0010437010104033027c0017c017c67b25136017a0240057a340134b2300134c0020f36016b017c0101053430015136510b30570105af05012337b24034480136510123013705373430a633b1ab025c02023d026950ae0402210204a350041c020250040445140317b1620221040c21043e064406043a9c0302aea30420052e192004052e190904123e8e17023302155d02022e040409043e060426063e028ecb0302a39c0462b102ca02020505050462049c027004050702025c6f04043c02a304cb9c031c02022805052ec9bc053a02be4f022a051c0c87072f058305b10805650b02c802020c05026402020520451c052e07be05053c19020219131f08082a0808c84e0417020f0505559c0206028302b18e50027d057e020220230b083a07070f0707730807cb43034a057c26011526095c192e021f050502192e015c19054d051f01010619162602b901085c020210010210261501021001545c4c2e024e200165010102536a0153018420082a07be07076ca701100201360101340107202301340101c8015401020136161f0806050506343c01a2ca0806caa201080505088407c107c1010719060636085c05191916015d0110cb010707080505780207b60e01ba052e01014550063402c10250250202b50223027c025d340915bd012001054d1615019505450701702107011c01010a01010c0501457c011601b801010a01015045055d055d05083433090984010625c10184024534055c02ca0502643c6a055d01bd36bb050705176801010c017d01050e8b015c0505457d05052a0505380c0707050c05b536014501b80126110707150c01680101890c07072a01014536233e17014201433d0442041d04040540052e049ca3011305051b059cca75020213ca01970204749cb101010502c9af02370a0a0e02021368019901011b014005012c01013d01010b01012c0402400d014d010159010101112cb12a0275040202110f0d750208118e022c0101370101af0401200dbf01990d0d010f6902011a025201021a08018e4e62013ca3ca02310201054d0202680e02110175010a598ebb019401010e6817021b048c040419068e018d06013d0118020119c80240018e0201b90101010a1c1902020402028a0204020f2e018101c8086605081b0105018d0675063802ae69026304370b0f6f063d0205390404a38337020285020559af1b02a302af020204200604650204060202060202060404043c058d029d02a34301220148010176a3027401ca01ca8e02780101110101110204040194040d021e04024304029c1101680401080606010404040f0606041b6e025502023d0202140202020d02020229377503025002502e02230404116e046eab502a0202070b023e04370444090238047374024f027f0926042204040415123e041d04ca753e017f01120902020902c902020a0209024404041b0101738e7404041c75c20193042620073d04092175021b073e0738198e01020e029dcb0204cb02022abd02022a2e041c0204020202043701450101120101290b0bca4475aebe07040153ae020401010402013f0101921c5c0b02040101393c01043a07012e01040101012e8f1907071f8ec92e0709be3e01024501ae02ae530139075c0202263c1933028dab5d095dab025d8e50017d01023d0101332350027d0202a40707071523095d01ca0b0b0b01090b1b8e754aab074f550225025102040903027102021507047409031502025102442106023202320202021083015701045102a302cb0404158e052a05050d0505070505900401010b02010b0102157444010901a35d022502022502021b03015d0221758e0301011501014f210602ca02104421cb01012115022a03340303152301440101215d0101010d01012102017544ab015107055105513702880101c90107198702c9015101872a023701011001010bb10133014f05053d37018f0d0d19028701017d2a0417058e0121447d0142013323075d073d0707623702230101820101ab0101010751037d0296970107b913020294020206ca016101021c02021501075009017002bd01011623010111078e0102024301010110cb33020203020222068e03011906028f0201190168c9020601010301013d8e021b04023d02022e02021b03754a0202343c013c133c025c13ab5f7801092402021773010901c901b919020224022602027709020210021202021202027709385d1708970101010d01a374ab0123012a1305019205731c0150024d010150330113012e0101010bc4010502180505200808470ea72e2a2368020105010909380209400e016108080101010e01013809025702051d05050e0808570205080e0194362a2368020e0e0909120224010238023802020e020209010224080e0909240208090e019408020d0b7402081923502eba092302bb68ba080219050212a7020212020223050212a794bd3e021e1e022011029c0202100202b745021102022302020e02050e1e080c05be0a055008088b455c027d02233302680808170808170202680e0905bd3e2e010220010120192e026c0102200101201901010c05010c01011945012001200101b70101903e0278010117050501020202310e050578050501050b1705050b1a05050b1a0e09050513026a05394c057605195c02050d02a702020d130244027602022a0202ba0d054f02020f02020f05050813020202130d08024f0202440202130808130202130d34056a0202190a026a05050bc6253cca02632e50ae02023d2e029002021b020212cb12bd078d2e75ae2e2e021f070b0e09be01be07013f20240724070a0e011907bd3e02063e11020220770731060638060612070707060e09027502615dbd44015d210aa90102437501085d0b087b0b089c24bd017501019c02020121cb022408014d190119be92027b02027e43021f01010d02b9190707240a010707b60e022e02021f02082e0202b91920014dba2e3e02020e02060e09022402080e02020e02022401020108ba02020225b91902020d0215cb02cb079d0202067402a206067502020609740b0b0d0a080208078408085607070e1d3e08cb02028b070a0e09069c020211020202110202023ccb5d073e11cb0707740acb5d076107a90b08447507500750081e0807080d11073808cb07be070a07153e07072507075007071e0707780b0b0b1e1107bb0750070c0d07076e0b0b0b2c1109023b026a02643906060706ba060f560b061b0d7f021b023906063b0d260231022602023a12020207060216020244060202180d02022502022502023502022007070b20060b07064506062106060c06060a350706060612103c8e0314c057c03a0447c0023a0404140270479c035903535c04590101535c012d013391145d0770cb2701b20430cb030181010d01013aa15d70159c28029a0b03b5030c030310bc02bf02020702300404571605054502460505450202021d2f026202750202620202300302510403460204033074c004025801910182040123049114012301012301040258042b076b02025102026b4f4701014302040d0201af2c04043f04041f040442040883020f013401010a0d45b8013201010210010d01011e05050dcb01a9015d0101450202020dcb9001160190010101131001013401010c01011a0101013d580790010c9001b55e0153410229023204038b020202270701010201019e0203079002b801700102330101450701013402010c01011a0303080158105502143a019501a10403951403a101018101a158023d02027502023b830201020102021c020271a124020264027b02029f0202710103030101016401017f04040b0301010103730f0113037d16011e0195790116019579030f0507030707072c9c031101540101527103ba0116039c010345950179030755019c0303032f030307010f0d042202020ba32707072707079d0302c405051d02058602020b9d07071502020237024902026722023b05330502160802160202051d13170502280202750202bda3022704540505540404480702021c040404042c0874047504230305230a050c0503770530450b5d045d04632303160330030310900336038904040304040432bf0404030404170404520303040b0303035205040503031004042704040403bf04ad03a3030c270303035a04040475640744025701214462b10246049c44030817444436510317b23001460146c0020f01b2367c015136c0017c363017440202749c02022402021a024eb10443040407b114020207029c0205022f0f02450205290202630204020f070368010d36011f05051f050501c1080554055f84050a0d0505320202537390019001b801014510b8026401b8451617010f02749c040101010504041b0202046e02020401040d014e6201a30201020e01026401011117010b02022a01016202010f02020202010402580202120204a404044e040204486f030145b101290b77020b53450183010126ca01681e02020c02022411019d017301830101b1430245022902044e0204023207cb13021b020b970401a29713021b020b97011002100202290101011a3298a2010132010101079701a801016f0101210101010383b1450202360202369096029601010290010b018201021899010d019a0105b80101011316909001014510013b010f01013b0101010296019a019a01950101160101013c0d01160505010505740108170505080d1344012102087f01014445012901011a0144211001012108017044010d01b8020243020102430101b7079001890190010116102402020e02022d02020e0a0202110102450b0221020210020210020a0b0f07cb27a46504372e04040104041a04011a3782015806c9184f82a4089905052e05583e012901614ebb01a505ae2e0529012901701a5b014e0101261a1f6f700104041a9f6504ae041d2e040401040418c7057806051d060518a458052005260404200b04120405067b6e040101781d048105050b04041231040b160b05051204042631042904060404340404840d06061f050ec504121a043a040414c70596052a040460c79504110404a10504110d0a51052e0a050a1f0505052a042605054209130b05092612580a040b0a04580a1ab5089658080a0909086026044c0404310404b012049f040837090411080a0458c7010a01186001660c54013b1806b901014d08015e9626014c01050d0905b012011801080105260101012a54565601016d05093b0101051335c70460a101c5063f0101231a069b048b05058b0404214b040601013901016b01017f6a124c0404240405040926045b04015304044b0401771a0405080a050e0404c20404042c0405042e6e70050c0623c00584016a01011d6101500691616a06051d06061d610a0a250a05050d0505500a059a0a05051109085b05011401016f0505054b1abb6e050566050505050a0505051c1d7004040d0404231e061e051e760677771ea8054705066f060606060c5a040d060649045704044b0404041c167804780405a40404a96105ba0479044f05054b0404041c0d053b05330905c40505800505050b06090609051311087c093301a6253408011308010c0501050101810101056f1801088001089f010187660b520b3408081b080808210508b40809590808a7091209c8090909511b093f01014e01015b01010121010101631b0108087b080866080808120b09090809090909130e6d6d01800508052f0105018a010501011a1306045204ac056a040116a60134045501011b050152010134010455050134018b0101b2010101040101013721080408088d04045109090913040404211b01011c01015201011b010187010101210401c8010172080187010101210101013d04aa01017f01015001015705050501050508050c09060202640404020202463f025502143f5f0281026114242d02040bc3023104020802780e3804040e5f05a4056106048a789f05580512247b050502240e02022002120202393802020905021c022c7b0439048004c338046e05051005053f04041d020e0458029d0404091a041a0402091e026502042b0202281e04041a04040b04120608090224046b046b04819104047e0404040f047704048b1a2604580909c612047704770404090405051c1e240505020270c62d02021a05023a81047702470402090202651e070b04070207074002023955244691021a91024702c0815702022c0202020947020e02c002026e91028905056e02021e0707061e0202021a0e54040f040560040409040404600814049181041a91040f04c081040b0707460704b481081e040f04046791540707480707090707074807070759085404043804040f040409040704c608140235654502c502022f02022b2102026d02021202020215790231028a05051002022115021004045e02025e457304055f040412040460020202120804a80402480402b402040208020202122b9a02022d02b40202412b077c050c050c35026d0202310797ac0204070402071c0808410a02310202690402340202042b0202022915065202a802020c020252020249020206020705040b055a0206b40405b42b02022d02380202730504053502020235a0280645aa0545053e0707452004090a061045043e07aa45050435046704047f05050510a005056504047706052004045f050404351ea0042d04380404041e5f043204041804046d040404150405041e100c053f0222024f1c02a48f0572050572050505880505870a8f05051f02021f0707072202054f1c02024802026f0202470205021d02050230620222420548020202301c025b02580502700605053002020570050607051d1a05054808086f05050508050505370506053062073e0202aa020202070202570202022c060606070209040100)] = true := by
    decide +kernel
  exact solved_board h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem board1 : bGoal (bPacks[1]?.getD []) := by
  have h : checkBoard (bPacks[1]?.getD []) ⟨0x90,0x8090040480202000000000040602000012040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002101010800000401010000010801010020420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00000008084040420000000084420004810000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022006110030880180000006030180000380000000000000000000000000000000000000000780003c0001e00000000000000ff8000000000000000000000fffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a001050000000000020080850000080c00900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000008280000002021000280021081200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000402182010c0000004400c180c0000c01c0000000000000000000000000000000000000000780003c0000000000f0000001ff0000000000000000001fffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c000000000000004140020a00000140a0124000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000446000000100860804306000060300e0000000000000000000000000000000000000000780000000001e0000f000003fe0000000000000003ffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002230011180088c00030180c0700000000000000000000000000000000000000000000003c0001e0000f00007fc0000000000007ffffc0000000000000000000000000000000000000000000000000000000000000000ff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xff90040480202004140020a40602140a1324ff80000000000004140020a00000140a0124ff8101080082840101020211082901212852ff8000000082800000020210002800210812ff801050080840404220080850844280c489ff8000000808404042000000008442000481ff801050000000000020080850000080c009ff8101080000040101000001080101002042ff9004048020200000000004060200001204007ffffe010c01e0004f00c183fe000c01c0007ffffd100309e0180f000063fe1800003880fffffc802021e0000f000407fe00001204007ffffc000001e0000f000003fe00000000007ffffc3c0010086080f3060001ff300e00007ffffd3c0308801800f0006031ff000038217ffffc3c0004010100f0010801ff002042007ffffc3c0000000000f0000001ff000000007ffffc03c0101e60804306000060ff8e00007ffffe03cc001e004400c180c000ff81c00a7ffffc03c0001e00200808500000ffc009007ffffc03c0001e00000000000000ff800080fffffc8020300860804306060260301e04007ffffc0000100860804306000060300e00217ffffe010c0401014400c188c1010c21c2007ffffe010c0000004400c180c0000c01c00a7ffffd100308801820080870301880c039007ffffd10030880180000006030180000380a7ffffc000000000020080850000080c009217ffffc000004010100000108010100204280fffffc802020000000000406020000120400402183fffffe0000f400c7fcc0000c01c000220063fffffe8018f00007fc301800003880900407fffffe0000f00007fe020000120400000003fffffe0000f00007fc000000000000078003ffffe1118008fc000301ffc0700000278063ffffe8801800f0006031ff0000380c078003ffffe0404200f0000085ff00048100078003ffffe0000000f0000001ff00000000007803ffffe11f80088c00030180fff00000407983ffffe01e004400c180c000ff81c030007803ffffe01e00020210002800ff881200007803ffffe01e00000000000000ff800080900407ffffe11180088c04070380c0720400000003ffffe11180088c00030180c070000c402183ffffe040424400c180c4420c05c100402183ffffe000004400c180c0000c01c030220063ffffe8801802021060381821083a00220063ffffe8801800000060301800003830000003ffffe000000202100028002108120c000003ffffe0404200000000844200048180900407ffffe0000000000406020000120400044603c0001ffffff04307fc0060300e0000220063d0031ffffff00007fc30180000382101010bc0001ffffff00007fc010100204200000003c0001ffffff00007fc00000000000078000022301fffff0f8c0003ff80c07000007a006110031fffff0f000063fe180000380c78000008085fffff0f000003fe420004810078000000001fffff0f000003fe000000000000780023f01fffff088c00030180fff00000047e0003c01fffff804306000060ff8e00c000780003c01fffff0020a0000014ff81240000780003c01fffff000000000000ff80002101010822301fffff088c010b0181c070420000000022301fffff088c00030180c070000c04460008085fffff804306008462300e810004460000001fffff804306000060300e00c022006110031fffff0020a060301c0a013c0022006110031fffff000000603018000038c000000000001fffff0020a00000140a01240c00000008085fffff0000000084420004812101010800001fffff00000108010100204200044603c0001e0860fffffffc0060300e0000402183c10c1e0000fffffffcc0000c01c00a001053c0001e0000fffffffc000080c00900000003c0001e0000fffffffc000000000000780000223001f180fffff803ff80c0700000782182010c01e000fffff983fe000c01c030780000008281e000fffff803fe0021081200780000000001e000fffff803fe00000000000780003e30011180fffff80301ffc070000007c6003c00100860fffffe0001ff300e00c00780003c00000414fffff80001ff0a0124000780003c00000000fffff80001ff0000000a0010502230011180fffff8530180c0f009000000002230011180fffff8030180c07000300446000082900860fffffe002860310e12000446000000100860fffffe000060300e00c0402182010c000414fffff980c0140e01e400402182010c000000fffff980c0000c01c0c00000000000000414fffff80000140a0124300000000082800000fffff80028002108120a0010500000000000fffff850000080c00980944607c0203e0860f04307fe0260301e0400044603c0001e0860f04307fc0060300e002141218bc10c1e0101f400c7fcc1010c21c200402183c10c1e0000f400c7fcc0000c01c00a221073d0031e8018f0080ffc301880c03900220063d0031e8018f00007fc30180000380a001053c0001e0000f0080ffc000080c0092101010bc0001e0101f00007fc010100204280900407c0203e0000f00007fe020000120480f80404a23021f1800f8c0407ff80c0720400780000223001f1800f8c0003ff80c070000c782182090c41e0424f00c183fe420c05c100782182010c01e0004f00c183fe000c01c0307a0061108389e0180f021063fe1821083a007a0061100309e0180f000063fe1800003830780000008281e0000f021003fe002108120c780000080841e0420f000003fe4200048180f80404802021e0000f000407fe00001204210781083e3005118108fc010b01ffc07042000780003e3001118008fc000301ffc070000c07c6003c0850486280f3060085ff300e810007c6003c0010086080f3060001ff300e00c02780613c0308841c00f0a06031ff0a013c002780613c0308801800f0006031ff000038c00780003c0000041400f0a00001ff0a01240c0780003c0840404200f0000085ff000481210781083c0004010100f0010801ff0020420a00785023f0011f80288c08530180fff0090000780023f0011f80088c00030180fff00030047e0003c2901e60824316002860ff8e1200047e0003c0101e60804306000060ff8e00c040798203cc001e144420e180c014ff81e40040798203cc001e004400c180c000ff81c0c000780003c0001e140020a0000014ff81243000780003c2801e00020210002800ff88120a00785003c0001e00200808500000ffc0090a0010502230011180288c08530180c0f009210101082230051181088c010b0181c0704280900404a230211180088c04070380c07204300446000082900860824316002860310e120c0446000808504862804306008462300e81809446048020300860804306060260301e04c0402182010c0004144420e180c0140e01e40c402182090c4040424400c180c4420c05c12141218a010c0401014400c188c1010c21c2c0220061100308841c0020a060301c0a013c30220061108388801802021060381821083a0a221071100308801820080870301880c039c090040480202004140020a40602140a13243101010800828401010202110829012128520e001050080840404220080850844280c489,0x57888abc4455e222af11157abd5eaf57ffff,0xf9,0x31545607d20b08500004f8a460c414c0c282c087e60203ce01e142f0480850a5600c20148087910912839e5860c428e600a501c8c11031621073e020304c624f80c444c1c00a040a0e607983c1202591818263140431142c2801c0857e02210e01e942f0880850a58130201429344607e10e009e144afc058039800a021130261173c820211e540fcc054700620a0448311446470b0c491f802f2004708014c0028a0e07a508818299841c8f8c060701110c022131201450abf019f018c420e6043042c80302c01647073c8305e042688c0d888418a1424031661073c02821558084f30444c4600a008a0e7a218093c005119186631404c11c202821315221813c23114c62f808085302580a14023947c603c22028941c4f40c404c070c00023c011244723cc09e142a2c3107085812c2808317a04029b0c511f90a0280e04801cc002a22127c600a23a209e14f2480852b8600a10900e3045062232149e6042f0a1883814300051387c2407d1030d158180f3806203600e2101317821c13c28481e14a4430072c0420a100a31261072a230205e14c0f301c284600a100a0c65318bc22220941482fb05043860c0c05031007c50bc0819841c8f8c060780108082a2304521c9a23029e442a0f3017284600a1048315446043e38005e10f4880c50c5900002a23817c10bd023191e604c20e06303013811010e5079803f300c841c82c3110a03902c082130661073c028205f1484f30444c5600a20880e41410be0a0288c1c4f82c404c190310821c0661073c0a825518184f30444c5602120888e27c10a22b009e818f402c18031013108050e14780110a39f010188f3810b2260081111c0a7810a0b0e5e9860a2080e00b901c00094003211723c28451e14ca4311cb02422a1848c0a211722bf005f000c24311c80042e0084c301278513c231f01414c20e10b02588895002e786181a2303e881804f0a062c0143010030e780507d203091f8000f2a1620214e00841c0f910030b0c5e9018824b10608101e0c884c0c479c109828d11c12f40007001620c240c31225073e02021e84208fc8444858038010a21207852092e5e886082f0a602b814809090c0e131883e085e9000824b11003042e0c844317c0447090c481e1428cc007282600a008a0a210508be0a519f80c620e6043842c8031021780447290c481e1428fe007283802a088831261073ca20211fc04460e4440062c8050a31007c52a90c51e01088fc060481908082a20e51040423c298851cf4c30600c1912120212a544607f00b085e140cfc0460c5800a028231107853c92c09841cc843018302528090220a5161893ca85f88180822a1630242311840c0e17980290a508960f288085039810c2014c0847953108385e04248cc0188a4608080540e7a050613c294087048ac018a021c2100613137a06213ec1148622820a05302580c14020c794407c18c088c1c688e09820311b14820c0a7c002090e549e602a8c0908b800b040943007854b090c491e142f8c047381010a0288c0e121882bf009f018f00a09503042e00844c0867e02190c4519812f021050a918302084317a1060be085098604428e4043042c8c1020e414108beb0088c1c4f82c404c1903108210e16460013e29f01014c20e10b0218291101c0a447023e0a459f80620809883842c00054c06610708bc28511c14f40c444c162212408b927c063d10c111e604f8c01830018300007c0e031803e0a5e9101824b01083842c0c0140e790406210e101f14f0c3060223810a2011c0c78149028a895f80a4430070c501c0008cc0e521882a32009e40f24809503862000454c087d6030b0c4c11010f4a1060a860c0c08480c3010813ca9e4870acac0e00c41ca140a0e0e7806013c81e4860ac8c0e00c41880408631007c50bc08598018cc20e60700428883023107d603c22028d0184468e4048460c8c102307a15073e031458624028a18a0258c0c4400a617983e12230c96202a0a40439c10c24100a7a4062898c45998100f2a404b1143128800e17c10910a3911e60f80080032301381111c0a610700bc29f01414c40c14b006221040cc0e2107023c81e410186c31148c58020088c30427850b2303448724f20c10ac05c8094200e257e00a08289e91844a0e4043181382101317814051a031e1860c428e6020242c8c10231642180aa30209e54f048085230620a1402c0a79162323005e042c24311888418a088440e564607d0800511914f20c400c11c2122210e15660521829e85180f80846001810e23010a7805063e08451f90c243118a0252e008600e34470623c28de01848fc058831802102418e27c063d10c101f604f02118029183020050e378063d12c050501ca43118302182a1801c0e25073c8800519814f02c040c14231280cc0c79109028a9ed018844b0060c501c0c08421345607c30e00d04242f8a5803814c0c21021261073c8a021f1c04c60e447006229050880a07952223214c86242f0a188385480845039247e03c12c09e81840f0a182301430100321241052aa32209e54f640c18238620a14100e16470613c005f1904a22158b001c0002610c261172a230241e14c2f301ca28600a104831125052192c511e70f8200003821c3010a23047850883c818c41cac8c0e04c5118042a00e27c000a232349e604620e10a38003811110e15460203e289841cfc00c1830311211021c0a31072290c501f008f821640a98100208c0e36206001a29f050188f3810b02600e1101315044453e38185e6024a0a070c58030008a80a17853e10e10c96242a0a18039c180a410c0c7814803ca915180f4430640c50121008c293446063e32009e14f680c58039800a0211c0417d81b18391e142a0880e04a5810c2210c087c74103c289e04228cc0170846021004c0e27c003c022309f604620e40439003821110e10790110a39f086088f0a7032214001051317c21c3c820201e540ccc0444c0620a040a317e0062890c009e5428cc0c0430628a4402312214723c08411e14fc00c5c300420a020a0e7a4060a2b03e890100f2810a30003919010e057e03c12c088c1c4f0211822911301021c08121493f301848622f82107029c00c040cc0a25072098c45f98008f2014b800031088c0a027902b2303448724f22118a285c001460c081214b23cc1848622afc007029c00c040c0e1546073003001f144f82158029810a22010e78258103c28d118104f0a460c1142122010e27a060912025f5808a43910b00182e0901c010795310a395486248f0018b2240809450c0fa11603e085e9860820a17003042c0c0440e78258083c295119184f00604c11021222180a07852090e5e896082f0a600b91480a090317c3181aa303e80580460a062c0628094020c1278513c231f01018a43910b0218a899000e210508a3c299e018c4a0e60431802903012e47c603c220211f904f40c404c070c000238e61618be08009e81808fe010031803108450a17810903e29948624c20e06303412915000e278108a232309e00c620e6023901081111c8847f03108385f98048f0018b2000300055c0c521891a83811fc0f04809502062c00454c087d6031083855181f440c180a56080a014c0a47802090e1e81412acc09083862804414c0fc10031a83841141f448c1802062c0c4140e422580b3f01411118f221604281cc002210e612188be32009e1482c3050439800a00510e792181a0203e851886c31060c1812a2801314794008a0858941ccf08c604c010c0c22231279063d0203148624c20e407005888850230631070a028305f14f4c30640c5810a2088c08211533e03051fc04f0211882858c00444c0e131883e0849f018824b11003042e0c8440e514407f083080d144f82c060c18131280131407c50a80858841c8cfc0604c1908082220e27a063d1202505010f8e840700182e0901315446453e30081e146f80c470c1800a020a0e7a24053d030515818243900203182e29010c7a14053e031e1101824b910a0218e8c9000e164607d30c011f904f221580281cc002212e542183d023091e1488f3006302600a10030a412589928391f04280f0a704a414c002500e7a4060a2b03e890100f2a10a3014311801e0223472a3cc11e04288fc064485800c020a0e5161883ca0098c1cf8020103021031186130079509920311f042c428e6048501c8c3000a17810a092e511e14f8430603a3010a1090c087a10bd10309e042288e08608501ac4804315079c1092859086028f0a07302140c100ac0f821c13c084d1181a6431070c14220280cc8c16183f003181f600f821060298130200531261070a3f001f04280f384448460c8010a311646073c03005e14f408c58084188a42020c796180a2b0288c1cf40a0852c1113118200e11240623cc18851cf2c3060029910c202131341407ca0009f0584468e0003062c8c502c0c4785118838511c1f4400000e16280a4140e27a06091203e0d608f02960029180e21010e7a2000b3303e01118263110a001c2c1821c0c47853d00b0d518184f30060c56080a084212214708bc291f180cc20e64700422903080027850a890e509e14aa8c0e04b9018a4290c0c121c923f009f042a24311708400e0084cc0c7c04108884d19816f02c070c10031280cae6079803f3019e018f0c3060031800c0007e0a610722bf001f040f440c1c00062c0040e31661073c228215f8084f30444c460c0008a0e7b0063c220219f804422e4043101e809010e247f00a2323e880002f0a102381430105139620460be30101e14cf80c604c1800a0203c0a57e03c10e00c8426a8c09803901b040140e1646053e031e11014620e5082818c803010c027c51bc03151181c620e604291888a3000a230462a90c501f148f821604a9810a228031323073e100104c6208fc804203c00e050ac0c121c82bf01e18608f0217402842c0004cc0c7c14922b00848426f02c070c10131080ce0661073c228215f8084f30444c460c0008a2e3446063e3009e418f480c58031800a02030c7a258013c29e01112cac0d08c01ca14220c0a07853c10e10c96242f00180394080a4140e21050be10e009e144afc058039800a0211c08141493c8849f9806c02c073004231080cc0e079803d085e8101824b11083042ac480431247e03c02829e81800f8a404b014b04082c0a230703f3005e04282c3114885802c080c315446453e08491f802420a470c042c0020a0a407d80bd0858851c8f02160429520c2220312214628b0c51f00080f8a6048014c0c2820e17c10a00a2898c1cfc00c1830311301021c08478531083855181c0f30180a56080a0140e407d81918395010188f0a60720140c0211313620620bec010454f848085302620c1402c04531898a203e90580f4a11602862c0c440303610702bf01e11414460e14a0262c805082e782580a3f018901884f0a604c014c0020331441053ca20211fd04f40c404c072c004220e792001a3303e84188243906201012e1901c0c121c923c298486028fc0170858021004cc8c7c60023f21e11014f40c108e060c000150e15460623c288851cf480c58001912122210c7a240613cc051191a2631052031c2c28202e37c063d020111e604c20e0030218381103c0fa218013c28511c1f4080850c158212404ae7a206223cc1e886088fc060031800c0007312456028b0c49f01800f8a404b014c0c0820e247f02a022248c144afc0188398030005131027852190c51f190f8630603801c8080a2c0a47852080a459181c2f30180396080a0140e147f033083840c1448fc018a23803000510e1224053d031e0d608f02960029180e21013112240613cc114872f8280853005c0c0422311466003d2849841cf808085302520c1022e05279813d23114862f808085302580c1402c0314406298c49e918f08a0850b1813128800e447983c12028851c82f3040429700c20210a147f023c284d8c1c4a02118b02523010600e3466043d02059581f200840039000e23110c65218bc022209e1482fb050438608a40500e07c10aa2b0288c1cf402c18201113118210c17c70003e289841cf848095302702110600e16660613cc1f01110a22150b001c0c02210e344607c30e04910142f0a5803814c0021130447850aa303e01514f40c10ac0728094200e14660531031e05010afc850829800e0301c0c161893c885e88180f0a01600042b14844e0a7d6020b0c49f018f0480000b060c0c086c0c079c03d085f01018a43114b00422c080c⟩ [0x33b42e9bcb53c,0x598f63a4d27e5,0x194b03646d7c7,0x8476959d9973c,0xe41391f729019,0x84744142c485c,0x846d67e527d44,0x225d12a0a35517,0xc69a7c241e957,0xd1e68aea39917,0x84773025cd011,0x26e37f3fa3a56b,0x108ae9ed9052f0,0xa7031fce7a2e0,0x226c3555c0494f,0x1d6f047e1ad5b4,0x64f7f27cd929d,0xac16f1b328f32,0x26d99d6dff1b9a,0x2a56055d942f4,0x22dd9209daeed9,0xfb7ff9ecb5e9e,0x1dab8c823de2fb,0x21e6c8a58c811c,0x30ed634651ab0,0x21e6b304dbb123,0x8ddf6e51a7818,0xac008cb48a33b,0x34d2444fb4d9e,0x185e8a2ff741c,0xfb6fe73ae88c3,0xbc67e9916afa6,0x21e6b82f87f682,0x1fa0671875792a,0xd33179bc6ab23,0x1d80420a89f37f,0x1f6982d16829b8,0x2b4214fb77a08,0x1dc249e6a4fefb,0x1dab8653943e7d,0x21ee0898a3f087,0x66938c6227001,0x44f8d4266e966,0xc4380713e019e,0x33b3fb3232c62,0x1771c580b3a38,0x238d31bb6f52c0,0x523c9b28fb8e7,0x25ab9241f9bdaf,0xac2ad8588da76,0x10bf1011347ae7,0x17b6db65059c2,0x1a10fee052a22,0x1d18e64a37b116,0x21ee029d5f2e3a,0x1f8a3575ab567f,0x8473b54c6c8e0,0x57e767b3d5ee8,0x1dbcb62862d7e4,0x108b08ffc47ec4,0xfb805ed6c7966,0xbc66ee10ae341,0x52cfe7d5ed4fa,0x21e6cead4cf144,0x31e435e4d51e0,0x17a305f709fb7,0x1e46538c2e44a3,0x1d26e8530e3ab9,0x2b24793f87e8f,0xe0fc7505b4310,0x108a747831bbcb,0x2b421717b04a0,0x6945f7b4ca9d0,0xac1e1cdd085d3,0x1030db0189d94a,0x694456ec0004c,0x1d18e654dbc048,0x4f3a27ee05ae0,0x31d06089797db,0x2356618f6665a6,0x15d2ae09797bc,0x1dcd6ce9a7c5bd,0x1e836f5c051fa5,0x1dc4c02a19f371,0x221185c33c9f11,0xe1041d6fdab2f,0x1dcf4feef4a861,0x21e69e5e3d186e,0xac1773b3561d5,0x8ddebde286597,0x846cba095ed93,0x67a66cbd5785f,0xe10f5eeeefd76,0x1d1457ce5ee70f,0x9eeea07348873,0x194123c887d03,0x45c844ac19e0c,0x10bba04e2772c7,0xc54beb9a4f4ee,0x1dab77222127b2,0xfb6fc2d9bb7a5,0x1dc4c9ab344112,0x1f6af89ccb5d1d,0x346efcc084cc5,0x310b068206854,0x346ef814d0d94,0x167a583801b3b,0x4f2685c97b715,0xc69c7ea72a8a5,0x2398636e6bbb22,0x238d6e70822c0b,0x108bbc8f44f97a,0x1dc260661b208c,0x1f8927a0edd997,0xc5d66a6248725,0x51fd28dfc39f3,0x1f69bccc96fb21,0x597b5eef09b6d,0x270487ae8c8f7b,0xfb6f803e58e5c,0x2532951c6701d4,0xac141daf7012a,0x17b6c9baf5d52,0xfc3fbb8821b76,0x44c7600ebc68c,0x17a329d13d672,0x26dadb1cc2de06,0xe106ef50f9cfd,0x22dd591a84dbe4,0x1d804208733e5c,0xc5d59c5e6bf45,0x21e43f840f0038,0x108b083fe2b18a,0x59ad83c0b3393,0x2269bdd5083395,0x69bb5ff16875f,0x19fd60603c370,0x52423eeccbe71,0x67a7e6845b778,0x1f69aef23a6b06,0x51ecda708a491,0x21e42b2114fab8,0xfb815d55fecdf,0x1e53ddc3a6a2d1,0x1d14a330918368,0xfd629552d9341,0x9edfee15f9db5,0xbcd9eb069841c,0x1dbcd200fc1dd6,0x45132e5c3ad9d,0xbc9f4d67d43cb,0x68ed78b00da72,0x19fcc6396c23f,0x2b244088aa6e4,0x1f6ae8ed23a0c0,0x26db18779d98ba,0x9ecb9662cc609,0x9f6a1d573b2b9,0x9ecb9dfddd625,0x847f970fed053,0x4e6ad059a2f5d,0xc2534afad1f45,0x6945c209b9652,0x21e441b22a66aa,0xfdfbd42b0c31c,0x2b108902231f7,0x2b41dc7c55390,0x1dc28b12eb45a7,0x1f749a7ffad4ec,0x1097fb0005afbb,0xaad9b64a2e387,0xc5d67cdd21703,0x1d146d76670368,0x587abc53f045f,0x163ea07feb55a,0x33b3ff82610b1,0x16988e7d89f4a,0x185eafeea4295,0x9eef5dcc9363f,0x33bdd9e19cc78,0x1dbce23dd34344,0x1fa148b135a934,0x4a734194ab346,0x1f6990d1ae3ec6,0x1dc4c184740177,0x1dab871d8248b9,0x31d098371a08a,0x165cefdf51a48,0x2429df27994d9d,0x4a732dbbf81b3,0xa67d2e6276b70,0x235aa68226c9cc,0x9ecc332f29f1a,0x44e5458055ed5,0x57a24cb2695d8,0x1dcd797a91f31f,0x1d259b6b771b4d,0xad8148c2338ff,0xac00973a6f0a5,0x1d14a34f09d518,0xbca92cf9a90e3,0x66cd42dcae8b9,0x1dcd84707d5264,0x66920b66b34c1,0x19418ae8e2119,0x22e090ff63c4ef,0xbbdcca9618802,0x32d0fd924d6c1,0x4e260bf1f6c2b,0xac1f7051cc952,0x108b9e6e684664,0x1fa06a5823c483,0x45c80ed84a24c,0x2701b2a5d930ff,0x15843b2bac517,0x1f69b22983e162,0x238d6fcd2053ab,0xe445588c91395,0xc69a7c9a91c29,0x10bba04e0dcd8b,0x26dadacfa99e58,0x1e90635912c50b,0x658232211affe,0xd0a51420c0055,0x1d259d5120bedb,0xd1e68afab7d5a,0xbca7c92426e02,0x23564b11c1796f,0x9137f18e54f59,0x9ef0db55436aa,0xc284c36c33a45,0x1d6f503c7806a2,0xb651b04b867be,0xc61a29cbf40ba,0x1d7394274e836e,0x1f6af88e577ec0,0xbc66ee212c784,0xa74812f747d81,0x1d25b2f02b6f12,0x1dc24abf1cb407,0x669640cf49c2d,0x10bba0cffaebeb,0x69bb518476b5f,0x4ab841caf214f,0xe0fdb92dd981a,0xbbdcb9ecbeb82,0x1a022e0078632,0x4ab841cd4d434,0x6945c74c518ad] [(143,0x10404070728040707281a30070b070707710407110bef5a0404c304dc030b030b53c3030b0b07280a078dc30407ac0507045d530705ac31169007290b0353078731c906e6060707101b0a0506060307060703101b03030c108f0310070903a3031203c5030703070331de1b03082603510a0a14da510324900383064f08060326030390030603265304044a4a0a0a31040416ee040311041a0a161604031a040ade8d8d0b05d303c705ab0303165d260315050508035d040a3105240316e00305030c03c4030803030319030331036353ac38030b4b08d303032b3731240903e0030303c403060319080a0353ac0befef2805efe00326e0040a5d4f030303620331031e0bc40505260531050b030803036303b86353ac0b37040a05370536080c0a140505080a140405a4040b0505050b0805200a53ac2948161a9d091b0a090a0a0c09160a0a16210a203104040b1604160921ac383804160b093738ab38167104048b04940b2b0b5db7043004450bb70909ac0909110b0bc50b192979df160b120b270b570409ac04b70405090992095b0616ac160b041a0b0b360b0603030c030b0571e003e003055d031e03160363ac2809062403060306034f03dc091e030c16ef030c06c903034f060606090903e3091e03032720030320e0d3034f940603127e041503152b0403035c031f031903abc3030303190b044b09cd094f09090929370404350438ca030429053738e606090538065b065a06065b068a064b14124b29102910104f10214b043504050438ca0404049f0303045903380935060906064f0304350405043804040419030a0459103735292904290603043819383704042904597b121a03455b03034f10034b030303ea030303cb11a40928093009210430040430150805c5c5046104360438112808110404350497040405049e040c040c5b04158703097b0910aa374b09050587901905370909053a1010e7144b10104b0ab7d70404030404038b0405383803ea052305790505084b05051b0505050508051e10e90a0a1e100a109e040304030505101b0c0c0ab7040304030707050ab70731108d10b75a08050a0707082e790707079e07071b07071b078d0931099e92072e072e08074b080707c50405c50c083808039205ea05052305de05054b05051b0805108d0907de084b08081010051905051092100a050805051b07053105055705054b0503650457030370031203090c06b7070a090738030a03030707ea030307ea31078704081f040303dd09030357030303a403030303c004120403071b08b70303070ab70307b7030303030303314b04d308370908380412de04080812ab31046f0404870404195b0b04090412040bf80404f8040404f80408380404090909d24b04070709042104ce0721040707720704350704040455120404300412060423c50607078f071b050507050709102e10bc9e8f104910c5109e040421049f05050510070c0c1a069f05051b0c060730100710b797161b091a0c0507091610095807079e07071b121207080708ab099e9248090707c507070707160707ab0507090c0c05090c0507059205071b09070909260907c5071b9709f21010104310051609070507090c05050507051b0312051b05030357f2068d07f20608f29f586f05056f03f2080505b23b03a3039e0605032b0303030303e4030306032b09101010050305050303032ec5040407042307db04350416042304ef9704163b072305230507051e0707168d050505070905054907070707169707f207080807070507090907071b07050505949e090907071a0707071607bf0730b7090c05050526091005100710100c0c5709ab05070cb7070510b7071007ab07160909070907070709920705e40714581009090907091010050505050507066204040904dd046d8404acdd041f1f3c09f110090909351409090935821057100c0c0c09610c093c09db1a0909c9098204779604da100c0c5c10100c1a0c1e0c1a62040c040c04045c35db0409080804040ca90409040904042008080c04045904082104041e040404551055101010100810102645104a046c04210410104510080421047220111e111e0404e31962076d070507b758166ddd1f97165808841605053c05520596051f05ab050505ab2108088405050505ab0505050505ab073807b708080707212608074b07070707070819103d094c098f098b097491100909e209ee631a661093103a101010101046090909e20921091a10094c104510106609090909093c110909570911620911270935090909090957201a2411a9102410241010a92e36be14142e14f511111111aa61117b10361011111a3a111111f51a1a3c45143c14da1414141e145a1e2020283737373c373a1a1a10144a104a10101055101e101010105528111111d2350f),(134,0x1dd070326036dbcdd036d03bc060689068907060605077e97067303890b5c050705bc0305101907120507260726ed3b070797124206c4064b075c2b505858031b0b0b892e03d803070d54038c032ae8036d89f30542428952e850035001030101763501e806a089013601a007a0420742164207ed07012f054205897601350648890a010a42011010422f070a060d872e0308030d54e8036df3075c620648a6350715031403030106ed130354039b359b3519032bed03032a035468070b01010f070712ba2fed9562960585ed0168014b0601060160970335050b580576890362e80303010b1985038403ba08080b0101012e039a080801130101ce050594940101017635061103050808050805734801059558032e012e2e0a030b0b0b4805080194080101123505050b050108051201057c2f9589066201520152a00705060107010701130b84dd0b19f3060d19080d97050505970601050d0605070a0607051305e6070d010123f32f7b89bf0b196d0506190819081306080805587e0a0b0b130505050b912f077b0707520b7b0f77f60601520b580b19d4010152071407ba0a0723af07070701a0760373a003060311620b03060b110373122a03ce035403037306059503030b055405050303037c0b0b0b542f199b010501059b36010501059a01030503510b010601059b8401030179380106602e050105120101518b840305010119a36001050179070da607132b230d0f7307070d010707010f0f0d0d0df1487e9a0549369a01150b0179010b1505010d8b01010136070d07ab070d16137c0d017e032103430f5c0107016806060101970505ab07540507070a0103010169d3012101050501a003030705a6080f08160f0d0b061416213e06bf01e8017d06e808010801010101149206067c06d5e8015406062a0801080b2a0601a00606080d0d0b2d0606701010b70b0b230d2307edc10303e0c10676c103035403767a0354080603542a06e806a00676762a06e876062a0d7b067b7d06075106d4f71101012d0131010126060601070101800a030701070303012d85c1c1c1767a03032aa0f7012a06062a067d01f71131010b0107010f0a01012d850d68010b017b0b7bf70701010b490d01070154b70701a6010149010b0154015101260701d60d0701b60101070d0d0110010f130b01b601010b0b0d0110010f0d0101010f06070b0776071010c407f1f10796f1620707620307620746b40b0b9607050705195803100a0346620707073507050505050f07052e0715030dbc0d0d0a0d2e0a0362032b03036203199706062b07070a0d0a060816050658080a0a06050b9606960758060a62626207070f840d0d2e0707074607c419076207620f07ce12b40d060606050d05056262620f08070f0d07073607192b07a305430515080705940707ac079e07700606ee06ee06ee100306060a21030a060d3731077b070b07b7070707080f07065c0707070b0707072b0f0b160bc421051006311006312b0706060503360307580358c448100503c42b03ac0f050303057b0b480505480bc42b030397940f072b94212190219b10841003581058190706050348030503c490369b1084100a05051997031610060a06101016100510d3077b07030731070303b70707030707106c07080f06d3030b07070303070b0f070607ac070b0a08070707081007067e070b070b0b072b070605033605ab0305abac0305060b05ab2b030794079462218403620319030305ab1005050519d3030b0707030307080f07060707070707067e39),(132,0x1f3040250f3015039a02fb83b1c3b240214280401501313631463019304012b02d8ef04525209c18f012f0c0c2ff70c4cf7010152c286883e04880147f7048804040101012f01477d04529809b18501014dbba09850017798b19898b10139860154545228507d2fc10439410165501c09b0f7012a00002f0c2f3e98980caf018852e601854c41016901986a091c3e2298099804043eb101023a930401011c4c950185a0a4013ea4627d04020402ceac04000002001c0101022a01017b01933bdfdf22b3cc85001c1c1cdf93012b1f011f011c012d02850404000400010800a50162016201041362a40122011c860125000002c11c0000526c50089508390201adc17b012f01040108023901a49502390839347b011c01011339a00400f700baa501620104a42a2a091f0808341ca4093e6b2a86018608081c08540808a414d8c101a90101010801a401047ba9a4347ba01c01520139010401a401011c0125a408c12f04397b087ba0500041f3003201013209012f0132012f001df3a001ce2f013f2a953201a0d4000241012aa0011dc100f7012c2a39012fc17b00394101c1000000150154012a013901ad010136540101015401010185a0048604520456f72f01040195151c15043ea401a4f7042f042f151f0424011f1fc18504000c00542f09049509091c0024022ac10000c104090495a0a5500244ad022200223400ad0c020c2a0044bd00000986545f6622d600001c00018c002804000204020000008c36ba002800362828014760c20c01018c01b000ba0002001ca5020204a608023b018801431c150415b0011c681c026b7c0199af00044d00016001b30c140104010499026b02024d026b0460342c02d401d48c01080902ba08b301012d010201020832012d0802085f4401320101888c01018c00660c221c042c00a53e2a0c22001ca001a001010188a60c1301011c00001c41131f14243e8cba092aa01425152f362a15158614146b097c13390925136b1f15b013c10939152f0909152f60508c398c3901015601b60127c1540085006839005201880156002f000013540044020015094d13161d7a2f8cad00680000440044024dd62c02000102015f01400160011339861401012c0c00f4132a650c0132013209141414650c141401042f04c201000014322828ac0404bd002f042a0009040000ba002700000062130914605f500c02c1500244860c8600a30999092d098c00004d0900500902ba090247154d020c022c39b50922c185ba09396813011399094401131f4701220c39090109c109090109092fafb300d6004604138c0028081c01a47b08082a045408081308ad0415013ea001a5047c00010101000101000000c2341416612842041609e6ac04044304430470703a04a13a04431f04ca9304047b8e91e614146514361409e216090c2b0c0c09093b160404042b8e0404041604040466040404940c2b04046628660808043b141404044c044c0466048f0c040c152b0c080428a309160c0893089104e004e00408160404080c7b08085c0909095c0915ab09092b281fab362809090914a909142e1609360c2e5c2828090937092b24e11f0c1f0c141f0909166c33),(142,0x1c9aebe89309507c997307304360430a83ddbcedb073661c90414040997c5525610284381c9275dc5c9979509c55d970442973035090796db0491233521a84c040917553535455cdc35179573e109950449120c8b95300907d3ae30210b29557159c5be2138090430169c154895080bc5151204093021d345b7a2210459073009070b10071011090c093b0b063804a20407bf30eb10160630314c1e0743045e5e48640770d7213010c016640b17070635d50412a84512d35955b708281b56249e792e8261084a09b26157071fdd090f0c09574bdd57a7d10705d15e799416904b6657092b05cb5248a394074c0746ce16074f942bc537045909de21d30459715911040709040f040f07041e04163b0b0a5a0f04078b59ea071957071f05095bd1790507052b05100f4b071a0921044507041a9f079f04051a05631005090706380452217159043607282904f61a042104104b7159590704457159041104d371111107300406715a5ab7715a591a100f07374b074b07795e07a2074b5e0731794b1138090bbc364b5bf0913b7e0b079d0791467b09160b480f167b0b9d09104b110b101607aaae078dc0070b125b120b076d129d08120b92a20f1f100709073a360f10560756531f072b6f1109800709104b090907080807124b088d0707ae0907490f1609160fd13b1b0710070908aa07913180076c079d310757070fc509ab09100849074b795237523707379f0a0c1fab090808c05a1007c01a62070919aa87530719eaa407193731804807528793078a8e0752a3ab319f5ae408160f0531d10b0a0724560f075309d15751052805100f070a0c050fc50992097907058f071a49091b054a07c90549e60c08056f05491b104b97cd210c0f0c0809910816071a093b9504e2890435a80cf2040b2b782b5d0620e206485c070616940773044310040f8b04161a0a044a040a045c30060407210480045b48046d040b080429048d0793100a7e048f0407041a061ba172c80794073b8a079e8abc070fcb0848940831162905c409e1044f2bdb0435571f3d944c2b093d2b572e3ddb09625108240b282b3c0b287e08a9086e0828351994946e4c5d202b074a5d205d044a07041f07260b6e2bdaab074a0428da040704084a070b07c47ee962046d846d6209a40437842e142e145c09198d0f121e0f0f0f080b042804208f042604080b5d1e044f1243045614042124070c62090456043727db041e913d354c1017200904275d202e203ddb09f5481f35be6eda72084a8e105591106d10a217101a26d2144a8f621f0814ef28104a041e102608da73842e8424ec04a1044510c95552961004713c09cb901a1159372151dd8111363a90901136515917172117591010201a196d4a8f1049c6f610491e80eeac8f106410281e041a0414043004042410080c03),(131,0x1138c69af892204075197738f420f22630b287e2207090407040a030706360db58d7008360543080570e60d0853071648065652e17608043ec102ac4c8b684884890c096005079609481f6f471c07b03e2208d8040fef8851c226047e36030a51c2514949e8c280070f0bb513003200a100a10ebb0d2608530b0d2307021be80f0c0b020688000f0e0d23070b0739030f020e2a856a000d23001db5000a000d2307f70408073307b00742c24f2314100902f7070f6c420336500254030a007e68390c930a03e24044d9091d0b49e8130d370f532d0ec214030b0f0300020ebb280f0f5fc2c32873000b0511280002052803280b280516002800282d5f0d290b090405974294047e2b0232e83304367e89e833030973002954031c542f5d28282c5d542f4c02731600420904a6320500041316360094ba6839214f4632d90636bc7377040437460446cf03bfe8cf40e642001904120e190015048a12bd0a040656df0400e80300e8414673731397543904420400392f9004a74f044f335403100e0457037603391340ba9789078983767bbf041904191d04073222ae04a4ad7df803221d76ed9a032e7a2e052639033b0311340e3b04711103867a030707227a03560311340e0407f750f70433041989ae0422890e216f0421a69903dc040507051fb5030903ed05070c6b1c2f001db6a6007692030f04082b760e763b370407044f2b0b2b0b0792330b0892022dd91c041f09031d0776443209430eac37325002370202310e50860202280e44042843040207c1ae04ca0a69b604d50222020e0088c1045604860b040903d5ed2a0e0bed2c0750020f08980e1c6b040b040dc30776e5090d6e3b6e05946e94580712053b4f57ab03570c0304055c0e03051f09d9db0332034c090409c4045d0419da0cd9dbece904090409070b5d035dda0c80f5040d045c9a040fee08ac04040d3f0748070b060a1fa3311f090404389f090403379f365e0537f59703090309056fac040e5b0d030304d8040f70063704280428ee54030d0606163f040e046603032903040e06312b97f035c5f8070810065816e17e3d043b09948904c435c594e2042b092e0436c7070404f15c0406213707040f1104f48b0428043b045c060304070451c451c419211f109f58048f04230a0a04069ac490b4111f2bbf091448c5078907573589072e07c4351909dc281f07042892777b080f070c280309030f032b07044b0484044b0303090a0b04280414100711710b217138030f122803210b0427072304041224108f10100b081008081107060501),(116,0x1c2ba5f0d423642a80d280d0d81b905030a0506030d8f20060d056505530d0708030a070a07e6162623a3311b0805310770073103050ab0090a070785f7870a5f3f2600086a31bb08d80742c23f233f811710313f0a0f0d081b6ed8c30bb902165f28490f16c25f0d26100f061e08074607270703380be7582207676f6722280b06360307f7ba3628030002000b0828f34e5c27100f780e4a0212330e24031d18020f071d0310070e404a0bbca70e1049020f020b0ef3afbe9e640b22271e641e1e41502827030527af11341c226d7a1e0317330900061736e816060b034f4f220b27024802051600d081c906970609e642388e38036803300e03427a03681a85c91d5c001250001000aecb308442050a420e4f194050390609e60605b0ca000e2d06a8060e40afbd033cf00508d205281e0320583622003422033b0b1aa80323069e5b0b07e41d403628030b754e7e4200064275280b9bb20000510539030aa80e3b33034f050e7a0e19034203693940af528f089eef6d031a3cef05be8f1e0a0edf0352030c063985050805be5205521d8530eddf035641851b3068ad390352031539ed53d1e8050cdf7d07050767053f31410618050a189f07191803070369b0030c030c030305220e505a0a0b0b7b0eaa4b9f745a5a4e69c088edb700318d0007ed0e5ae68e157703195a6700674b0a260a0bab070308000008690b07000769679d29240b030b0b031c30091d2402110212021c220300074b071e8f8f850231071202020c0e074b090ead19070b08980e507baa8500110726000f073403c2bb030b220398000e18050cd79206249b05dd20831953070807170c031e0b03380e090309bc290f0365036e78053b03df8a9e031778030508167829240703070f0803091208380506037f09090805830307744a4ac63a0f030fef1e030b03260815090a0e300a0e0903633c0666380807082806290f0a069b0a0706190807bc0606290fb9e40906576e085707570994078206632b0658f406da3c0a550308032303083f070c030a0703058606a7ea1b2303a70703087403e603050ade033805aa030317a20307050703053f030372230e4f8b0c240c050706830378d1290329cb0316050378d1092078c9cbc0cb78090807f0c906240824050305030c639e032b782e03241524050324035bf816082e0317d10329cb033b0503175b033bd1c90ce10c03a217160848171638073b03122005a3063c6507062810060a0f0807062807bc0f060f075806e346b956a80329060552700c740305035794a30652067e811b03030a0331090b03082745057706053809074be6038103032ba1e603b203080aa1051103f603a26209072403df06064b2b104f01),(2,0x10409300986c9cbd3bcc9040d730f95938f0409429789a9043035040407078f04aa520797220b0730542b0421e80f0436c9044207563054c5b5040907095630300b55c538090495c50512d371073021373007711a09050b063871070b760721300476048b5e06078b59a80416308356042bd724550c081b56249e792e295707e60509d14b66582e070a0579974b6636092e07242b053507562b2607071a7456160e11051bc571215937090407e621050b0a45070404071e59f007ca295b4b070f050f1b79041007041a07049f051a0551070638f6a25271597137040a0b0671300445b70707364b5b4b0d110d080779388907900d070728f5897b360bed927b0707aa76700b076d940b92f58636070e6f090f36119e090709074b8d07c50749160ed13b1b090707764b910709310709c526094a0b9279d59d76079daa070b260fdd570d438d10073697890a080f8d070b08240705092809423620c5796d096d430705c58d2905280f080e26240d280d580a091608080e050b92910d0709959707040d89040b060a1a04d5164a5507042b04200fc30b9a210f0d4a0909040709280a0a0a0730060d1b0f040b0f041a040d0a0b040a0607d5076d0b092958090f073a07073629650d6508910992056204040935d90996dbe8041a86281e3519320e3508542009043232192e200432db190904d9f5320804190ebe144a53da0d6d4a8f041f190e280d0826da738455570432570e5204373c096d4af61e710420c30e4a0e1a1e040e045904551a080c0d594a37370d1a090d04be04040d4a0491090d0d1a4a070407d50d4a04290780140d10144b104b091410097609149007041a870d2987045d043004040d4ade090904047104f2370904630973e009300916635d21370471593a96094f3709e6094c0edb8a09ed09974b29049104b5044a61041f0482db0787874b04f2041f1a09915b049504f804ab2bde0d4a044f2390044f23040d044816090409c409be5df204e204e69707094c04040ea16304db5d094309100d0d0923a41a911f91040404090edf09a4a10d3709e40937090d271a4a0f2156512821c3280dd50d6dc30b0d29acc40d63ac0b0428870d0416160404280dde046d0ba4161f0422c4280bc3213a168f80ac0428280b04ca5d4f16040b2161211621ab63ac94280428224fac0416041f16288f212916c3630b049d7656ca36046d8a219d3587f004ca14ed4b2904360d0436f214c9f20482f204510d930d0d231f049704040d04106216c590901f2781360481049dc90456044c040414270428041f0e930e0e043a510f03)] = true := by
    decide +kernel
  exact solved_board h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem board2 : bGoal (bPacks[2]?.getD []) := by
  have h : checkBoard (bPacks[2]?.getD []) ⟨0x5e,0x8100000000080c040002400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000210020104000021002080412000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00020480000001089000a1000000000000000000000000000000000000000000000000000000000000000000000000424401000000c06020000c00000000000000000000000001800e0000000000007f00000000000ffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a000000080410a0000418050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000008120005001210a000000000000000000000000000000000000000000000000000000000000000000000000140000110043018000403000000000000000000000000006000000038000003f800000003ffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000804620118c0000c181c00000000000000000000000000000f0003c00007fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008980226000603060e00000000000000000000000000000f0003c000ff80000000000000000000000000000000000000000000000000000000fe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xfe008041020488414824946bf800000008120005001210afe0008122010428422506297f80020480000001089000a1fe0000002010428000106017f8020104000021002080412fe040000000020301000090007f4401003800c063f8000c01fc000000e000000fe0000007f00e0110043018007f03001fc038000000000001fc00007f0000110043018000403001fd100400000301808000300ff00000000080c040002400003fffff0463fe003060700042fffffc000ff86020000c8403fffff0003fe008201048000fffffc000ff8000000000003ffff0f98001ffc183800042ffffc3c000c7fc20000c3003ffff0f00001ff2400284000ffffc3c00007fc0000000063ffff089800180c1ff800018ffffe0118c0000c7f1c00063ffff00000000001fc002100ffffc2260216030e0e120003ffff089800180c183800c00ffffe0118c0108d181e10003ffff8046300003060700042ffffc00000c06020000c3003ffff0000000422400286100ffffc0000210020804120003c118ffffffe003060700014f0003ffffff9800040302803c000ffffffe000106014000f0003ffffff80000000000003e60ffffc01ffc1838000140f003ffff307fc004030c0003c00ffffc01ff00484280000f003ffff007fc00000001802260ffffc0180ff8380006080463ffffc0003f981c001800000ffffc0000fe00000a0008983ffff0a603061e0500002260ffffc0180c18380300080463ffffc0050c1a1ca00020118fffff0000306070001400003ffff30180004030c0000000ffffc00140048428a0000003ffff0a0000418050207c118f0463ff013060f00000f0463c118ff800c181c08453c041f4013fe6082110c8014f0003d004ff980004030290bd004f0107fe180906034042f4013c000ff86020000c2803c000f0107fe000106016100f0107c000ff8020804120207c000f0003ff0100009000810f9803e6080fff060e4000003e600f98001ffc183800c140f0493c04307fc9040b100503c004f010c1ff00100c30424f0103c120c7fc21210e01093c040f00031ff08000330000f0003c12007fc01210a30003c120f00001ff24002840810f0003c0080ffc0002408580a26108f808580ff838480600898023e000603fe0e003182091a80e630042fe60784060804620398c0003f981c00189100400e003018fe00030c600204803800010bf800a18580804100e008400fe01048a1808f80a2610a60307fe05006023e0089800180c1ff80301880e62091ac0050c7f1ca0062039880463000031fc70001c00e0110043018007f030c060038002048001401fc428a1800e0080410a00007f80528002260289842980c187816100289842260216030e0e1202042260089820381c18390300080462091ac0050c1a1ca3002091a8046300423460784081804620118c0c04c183c03050081244010c06224102c611420105100431182084432c109100402048301c0848438a424401080410e06024180dc40080410204884148249468e000204880410a1089418a5,0x17af112bc44af57abd7affff,0xab,0xe18fc01023902c604010311398883804f040c5000840c44e6208f803c10a080027011185880a128656a026009c640001c8604aaa61c08720c484882713e60a84603980241001b11c0f04a03188890b004006398a03c0cf01302608801104a42f250433f02118b01a120c0071844f4c630062c305082e18c40133e04c0983000043398a80418c98302600848104e14f050423e021447018009380591040cfc08460c068404e1cf010423e02144700400903880940f4144286288694800e2f0906195a21180271900a80433f0f4410c0183580208c0168985bd040e182c1240438413c4482c6a0218c2514061628a46be0410a604a1228003883f60f8144a980086844311c42000a3e08e10b004046b86310048cf830260c00010ce18f44622be0e0073000019a873f00488e60318130108088e2a0e612a60310502180110262195af6810c01ce201222e5488e63e00000604218203c5883e008056202400986088a58aa9861812c098a200460286290418af83025cc0001a2160f681018528c188061860380613808af83801cc000064894f49060b9821070c60009c4713c04f0102001825121080e2f08403c5220050a618900383d9042c9c43062016a482e1c4800223980c604c042030272291a2f9802990a2102200c2f09043d5221150c618200273e0510fd80a58034102121410f44bd0543010825a90039888141f4050c1000868c04a4288f823c12c09520e00600201aa61a4e603862b049090a1c8214a3e12c085308444039caa2618f04b0014881100610108fc13d1238050d6008429888a124f04ac41409801400e0a64692a6031070841098398a8041cf0130160084880710148e40bf600e600d00086845103902f44839143400a10094f4944095221060d618803188a1416c05029810868c00e4280f021a12c0983080441818a3e12c41130242098610a1014af82991a0e1880701248473d01022504011c3410a230118f14bc318c810b084404e5c33c04f04630118001080f95c88463e00000604204203e5622260cf0130260080010ce01f05633e04c01c30804093051a041a8e6039813048813101f6010b3610c188c40822b95223e08f0030200098010f14282e6093800a5880182222871a2710f4483014b411200e60fc41130140c60401a301380233e0c6013021c838012401c289c43d1288852d04484038bc958a41070062884908216288f828841c0950260060827130142fd8029803410208e00a0e6123e031447018019c062a261cf0132260a401110c620f983e041aa600212050c5703e70f81042980281020b14208f83c1410a504c60022c188bc1268986c4420902143042f290413c0a1188061860e57221180f9820380081000f1620ad809041809882180223807d11888f838018c04804711c8604a23e0c08630040423807c318cf0130070838002481cc41123e12c08530844413908a2614f4120260b0490071428246923e030407841082b0713c00a0e603900301081b1708f04bc118c8508004206840413906ad84c01c3502223101c6813d158c0188061822c4603c12f4410e142300081b00160945bd040e180d60084c00592144f51084603586200e6228d853c1230052218401838a0b18f410000620986088c41a0c613c523105026181038713c0482c6a0218c05040710186c6903c0300608618822188a3e0c2468c50109c04471140cfc3c1410a060d600822861bc1442448c5183400a420804af8293980e188c60026318a03982a986821409620420e2f0c633c44c0180261802c46118042cf822862c000188a18289c53d04809c2d00488b18a239868104c1810860808e014f40023f02c00301a1113803d1444f8503060c26940488084f63da0430073098409c407f0140fd803180350420b16208f81bc048a180260042c0068b980cf80a462c060092162f2002191a005882513203073c0410f448a514301081310184e63d04430060958802e5c3f004884603181001080c0e0aa4693e60316408410980073d0412a986841c25121220984f9c1b1040e600d000862862191af6010c11ca200a20e1c04103ca008007308444938471044f2c630014c2110071728204aa261c040424480203cbc8418256884420952400c1c601068b980e450c04204398bc0418646885600840c0409cf45628a41c0073084408b9cbe1188f9830180081000e160fc410a0510c70401a320c071901428d8485013512203818f41113e048c18308044183cbc918a898700420912008e014f113d20430063092401298a03c08f04b025488011808e2284013e703160021a11130723e608a04b23808210110e60f44103c102c40001a311c071a041a8e6039813010813001c0f60be000e103098424398803c08646a026088414060804f853d14430060d61882858a0b180614a02620986080c6228d8590140a40621a500305303982f04839148260813062a09073c44c09802618403180b261f6012c01c8105122e1c0f982239880e00c04003038a82418f14b005409860800d2f0144ab6121050d44880b98a23e08f0030200098010f11488e03e118c86049002062860bc12c0e60c55230008600806f851095231060d61890c4613c12644103942300081a0e2f2c629041c01882600223006939862904c41cc060060e016f4110a1231063018011c5882390f810429812800a0b0620f44bc0412a508218210c4733c04a01070218241010a10186c690bc030070861888c4453014f85042980341020a9010cf830b9830070c60009c4043d1248f80e042c060018e016f41103903106001a111⟩ [0x2f90825605a3,0x221d4e6261ef,0x22872c64ae5a,0x20858a677dfe,0x222cef6b2a57,0x7b322351af47,0xb3103da429fa,0x7b320362e7ca,0x2f8a12736600,0x316b984e7d49,0x1c3052336f7d,0xb800b94bfc3c,0x1574ae03d262,0xa8a93f93eec7,0x7d0db371eab1,0x92e302e10a64,0xafb14a2ccb6,0xc4a3b5c5a39,0x92e494859639,0xc1212b20b579,0x8526f1ebc707,0xcd7400fd36cb,0xa24ead590023,0x7d1552f82ec0,0x1d6c8e8ad519,0x92d956d5d10c,0x36d1caeaf041,0xa2c3eb02ed67,0xb116bdb6c29a,0x923d7889e285,0x159138185d1d,0x8f0f63398268,0x2f9073395ea7,0x1c306259bcec,0xaca1b95dcc79,0xaac7de08e15c,0x7b5925738f71,0xcb019dfe657c,0x1806cc703c2c,0xbe070d515ebd,0xc0865330f4e4,0xcbaf3a3622a,0x9927f8c05372,0x33dec6a20452,0xcaff9e3df352,0xcb2cd4b554a7,0x1ce6213ba4f7,0xc05602505740,0x149e91c9c46f,0x7d22ae83d840,0x225ff89edd1d,0xa382fc6ebaf8,0xb8d416400180,0x33a687d5ecac,0x9a1fed7d55e8,0x21aacb0dc421,0x19e0a9e5b759,0xc6b0a9ed4b2b,0x3834502118de,0xb2f64f05a0ea,0x8210792f4bb0,0xb8439db92c7c,0x18a6ae903ef4,0x94b991fb63a8,0x1ce63e225b15,0xc71b146d18af,0xb7a65a28d29e,0xacaaf9e49b7a,0x221cd264c1b2,0x92d988fa6376,0x333ee2384cf7,0x1d6c24b11580,0xbe0710c0d362,0x33a4972f7e36,0x29c6eef9d254,0x9b03cfb9c991,0x2248914ee91c,0x20ad783cdab0,0x9b03de48956d,0xb39569b294aa,0x9b018e046117,0x819d60f7350d,0x92c2fc596b7d,0x2f957a624b0f,0x7cc9927b4eda,0x383448ea4b95,0x7b31f4770d82,0x7d23c9d2c7bc,0xc16d338e4fc1,0xc8a703ba148f,0x7b4891c32173,0xb7a65a19f2c8,0xb2f004f733b4,0x85b09838b189,0xa87c1e77a61c,0x1ce514302e4f,0x7b58ac5ae795,0x1c2d198a1e1d,0x85ba23f7d351,0x92e17fab3be0,0x92e0214c778b,0xbe790ad2bf3f,0xb8431f530803,0x92e496fdbf40,0x206ed95a0f13,0xa24fe7139d96,0x2f957a0a544e,0x7d23eff6c56b,0x7d23ca2af6c3,0x9b5c42fe06ad,0x3362dda1681f,0xb7b33f8133ce,0x212df3db899c,0x96258eade366,0x92d959468a28,0xa24eae60e466,0xcd2a5c982db,0xb84defcb1c10,0x21245ed3129a,0xbe0d70e54470,0x1538cc38c24d,0xc6d6f3b1b128,0x226aa607542a,0xbe071f2f4f0c,0x8eb7202b2457,0xba0bb760e15,0x8f0f6238cc69,0xbe0d734d3bfd,0x222c6fe4fce8,0xc284ab0ab08,0xc4a3b61aa2a,0x1851d694d3ea,0xb11dc4b8205b,0x1c2d95951446,0x1cdb47f648aa,0xb8cab54700df,0xcec689c267b,0x3834c370083e,0xb8d492fae52b,0x822389cb3458,0x8206ed7278c7,0x7c8460972e7e,0x92e492de667a,0x19866db542c6,0x159130bbefb1,0x8f15f4200794,0xcaffd74453f5,0x92e3790c2735,0xb844461779e6,0x1805b21bf72a,0x7afe6c3cdaca,0x8e887cb0bac7,0x29697874cb93,0x38a82152f418,0xc4a174853f5,0x1c2d20c16553,0x819f8caa87cf,0x2f93cd9ab9a5,0x819f8cdccbab,0x819d808d3773,0x92e35812b2a9,0x37df748d276e,0xbe67bf430408,0x8e918184d48e,0x7cca06a1ebd9,0x1ce5fabfb087,0x94e838188889,0x7cd1a8450352,0x92dfdd1dbc7b,0xa879db786757,0x92e053a07ba4] [(0,0x1262f6f092f2828262d7c6e266e268c288c282d18180c0c3c1328a6a1a16e295f161062291010338708287c1533527c16731552060c87450a0c0c06877c52065205157c151f157c452b216e281528154f2615152609092d2b03076c6c87106faa1d0a53129c24219292259225331d5b09081da609021da62841122f8f393501200b0620474719721a35464646152d5e155e3b0918180c001819167118132008007f6320180c0c08160618130041422d0b324c7e72040902340299322d2046041a041509060b410063389928989860511f050c0c41165e093218009916328709160242090709070903287f1c270f056f055d8b298b653c2810626565090808657b040d5b2f28120e234718320d918b418733236f332f870a046fa233042810041c92136f0d2d0d4f0d1928042728001d2f1d2f11135c024d8d135c198d06199913022f161300189128656300151f100c65150f131da63c8e632d4707510f633e98132f27918e6f233c514a53316f233c000d4600287f272f281e104100281141000d1312280d5b0b020d0a43028d2f0269283b05102f413f1432423f2f2347328833746c8e33746c12831d3c23a4a13249a1a1068d1c0b0d401908234f0600000e401912230b008d121a24060d6e8720a1030b5c20aa3d3d3218930b2003000c23225f1e061c4100051a170630058564a0661a06078c3598671d422e1b678e0d353b8c670d42678e45060b141128060b031128731414119f14118e0648360607250f140f4e33331d0e16293373298c19151506837906522b33129c280747570b5636193f791d0f1961156c3b60150b151da32812017916753c0d3c7d107da57d6912519e2b011501107c46333c156a103d015f930b2e2e0d01120d6a012e6e1212150b28775f1269017040179b3d0106649b3da0641d06a0842793aa3d2e014b2e6b59611a3a1e0b562e8d2a190a0e070f0e9b0a230a9b811e0b179b2a8564a04f9c9c884a74470000152769886c0069699a291510090341337f02000000408006031c4f281447063ca71f0f1f0f032da84115411f0f0fa8162e2929273b4607433b3b165c5b6251641d27481614659a5c05131d130b1d150c1398053c98051c031d411c0e641d6799651923160d5b0b0e032e01000d3201000d560e20000d3d0a160d569901509316353a9f5401563a9f54850d683d1b693baa5b0b03000d24063566440a0d54010d6920698e063d239154033d9c1210298b2f6210107b529c517488748808023d8b1409698214a28b16160573151129088b279e8b2509797c00452751981a01a29e9e690a29340f145d69278c452f8b12259124703d223b000d17390c085e157c01087c1d287b529c8888935d679e8222481c0108279e671d11467c9e001912000d129c149d93275846628b1222021c39001992931d330a230a1d7c0a107c2f3d7c520a2823890a23159d271b05111d912f059128282817211a12258b2611281110289c8b93839c2f834865091c099848093f463f150b0c81013c0b419e16a29d734a0108483c1509010109040b371c0c0b0c151c3a330b94244f0a2d0c041523410d919104153d010d0c0893010e2d660a04925459550555924b053d2d6c323b32870a080a3b0a5f2d23051509150605093f8eaa833f0a403c62161610983f1a33112865331b0f650f62361633693b33533348794811461016660f1a3c1698671b8e0a10660a3c8e539c30481146153f3f3b160a713b493b303f2a4706340629803c0646101f460b2d1f797779148c3017161fa8250f0d360f460c410c410c410d09012049006a020904aa2d2d3c027a026aaa3c090453495e0808080c0120590c0c020008000879561f14342177190403043c041c1aa0a30fa31a092109903f060c0a004b59085c0459021335090009044d6e04022a2d8c2b1008992b4108020219000d010d9b030a18990d6e5a200a01070a3b065c000b40191647020a0906022016160906040a0404081329780118580c08080c0c0804730d47461c73581c8c130104208c1301131613010a061304060c4846030a06175108068c06169f031603117f0034299a0c41820313518c030d490d5c13580b030d270185730b0630318501301c01610155205520062d25645c7104060206190199021aa0045002172b502a2006042ba3a91f7017162a3f801109060a599b29163f3b11791729107911560411041656565619165619160f020702564811600f76011001580c0c0185104d10100c1a985163637e750999031598200e1c207202047451090998355315397e029e1c3a9b0a1107115c163b3e218e0c010c0998151ca9111416980f100406291600409915a93f60011a639901093b0fa79b020a13560243732943564009706e2b02699799040a0256161309695c856964190180019d5a003b240307183a0a000016560695093b010c083b01025c04013b2b43a79b020a71090970042b971604081306000216091921293535040135100a062439013a0030a29d099d581c350a0401010401033a031a150a11661003201011257f20730621063f86259e04015e3f093503070a240615081c04011c1c1555173b6135101c350a045515116609110910102b0911779ea83b3b3f47111149165c463b0f021a0f460117161f1e4d0c094909495104089808989d59791f01090c00a811140a77044a1a39a30f1a093b093e3f010901060c3b320904010216200202133b010a09093f00591801064c24473b0106009b04060c044c20170909081704320204325c013b0f061a071720a94686141e101516300c1e06130213290659062473261190903f3f1773731647a65003684f23135804440e754d3d269409010232238513107850090c090c033d041069011a0e046e1a0102014d101035041a0354141e066b1322490115760b6e594e051d10118a062601262171143602584d01011a3d0411012621520c14a460383f1729100796310710013001060401571e59031e031ea750021502291007960307070b064996509616115a69150e0b0242061a175c6e03023696981b229814160c336e051b03079616115a5c36960314165c1d030706136e0b02060b04a744044e8204041e10103b16101e3001040b04015061617d7d3d85033d401d246f13870209090c32059b7d581307100356100c245a29020e108510580a6085055c241388024002134002020240050243245a8d091686021060820e1a5a740911103f107410070602430c5949065b5c0c011b0201184213071b038d1d265da6022f02041b2f2f1302096f6d04020c090c18024c021832800415281a1301043d023d022802013d02014f0b4e8015016e026f240901020402312f230c02048502220130680901052f2315681d35050422010b0c4d781a098315680485021302096c023002150402310e4a5702374a091a09156f0409262604681a879b0932024632350c0417350c04170613021801144c1113584c02090211093201024980471b1a15261b2f526e1b4d10281b1b284f350258356609010e1a3d23764d0210765f234d5f2f230c350218354d0904050210022350697d28030e886e021a03020e1b280b0202884f02104d024237040101020901544294a64d2f01040368012302024d0201323d234d5f235f010923280b02021b4f28024f021a4a37942a101a06301006064a101e0d10063c3c813c6f063c8c0d043c2d416f410c18060c233c180c6f4c18680d68416f4106050d0c238703627d3c100c0c5f100c8d3d2e7c1f066e066d8b2a6e792d80a10e80661e8b05595750110a1e014e8b3c8c6b0c3c221a3c3d1e100d342d41110c684d99010c59230a0429110a4e80225d4b410c1003188f0a0e3d3d2d6b5d4b100d0d0c2918800c040a180c0d56048061180541812330596e011e1e01235f02040c2f8750055ba40201573d0d7c061a80178c6b8c6b07221a2d060606470680574102238b010654035b0503050d0d7c02350d8a01025d0c37810c0d810d01040101170d0149a4101b7c2f2305100581230a5fa407177a37037a621023900e3d57498c6b02100757496611070e99023d992d03750231322d6c5702616c266f8c07226b65113d5f3c0e300730576b5d1057300e10071a071a4a1a10074a116510576c0a11071f83573c046849351a350a5849040a2d0a2d2d320a260a26235223222d8f99386b562d5d8c01068b0d06561f02040d5b4b9b063556740104016603021a40350201408a43031e1a041a32013279610204667506580104660a02660275346602350304010447360103030401044702021a0e7a66070103474402010429600203244e020101106e024302064e024e8d060c0203010102024a8d1702613417069604026632021a6661350a35171e3517a70102010c010299340c01020170470b234d06230606594906626f740404296f6f1b100c627d4a2e6e066e068004300534014e5d4949054a144a3d10046e296f4b0c040a180c06018006180506060c23303d0106a4a40c0c043d06015b0617045f2a32611a052105212a050680236e010601040623070687032611102f408181a475235f32110e36490426040e3d61241a110385032103047a306f96174761110a1017101a104a76070410686868110a04753d0a171a06046035065b6001068d0759170647429b040340351a0344048032440435010417351735010417290c010140064e8d0c060c428d479b043235170117060c494c0180470b2c)] = true := by
    decide +kernel
  exact solved_board h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem board3 : bGoal (bPacks[3]?.getD []) := by
  have h : checkBoard (bPacks[3]?.getD []) ⟨0x67,0x8201048041000000020c1001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100204800002010400090082210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000081202048000012240a00000000000000000000000000000000000000000000000000000000000000000000000000000014401110044401000020408000000000000000000000000000008038000e00038000000000700200000000000001ffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000470000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080462011800001204c18004300000000000000000000000000003c000f00000000380003f80000000000007fffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000898000008046204b000308c0000000000000000000000000003c000000003c001c001fc0000000001ffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000226008980490060c13000000000000000000000000000000000f0003c000e00fe00000007fffe000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1fc000000000000000000000003c00000040901024000009120578020480000201040009008221f04020900820000000418200291c0000000000000fff0000000238070001c00070000000000e04744011100444010000204080001ffffc02301e002e098fe008607ffff440113c041c009fc200047fffe40208780038107f800a00ffffc00000f00070007f000001ffff87801008c41d6001fd1807ffff4f01110040380813f80087fffe1e00100820704807f1080ffffc3c00000000e0000fe0005ffff8070101cc409600063980bffff80e6003804813060070c17fffe01c00070000000000e008ffffc80418046204b0c1309c01ffff80001008c4096000611843ffff8046080414813462098c07ffff008c0000090260c002181ffffd100444010000204080021ffff8000040208001201044223ffff20104000000083040050040231fffff8001d03fcc00218144013fffff4013803f840800104020fffffe0007007f820028000000fffffc000e00fe000000007801ffff844c02780307f98014f013ffff440100e0204fe00401e007fffe040901c0025fc14003c00ffffc00000380003f800100701ffff847c024803060f80280e63ffff00e01204c1801c30401c07fffe01c000000000380208041ffffc2260124838704d0000001ffff844c024803060982080463ffff02049204c1a244b01008c7fffe000024098300086051004ffffd100400008102001000001ffff8102400000912050820107ffff000000020c1001400113078001fffff097f006118051004f4013ffffe00fe102000801025e0007ffffc01fc041108000003c000fffff803f80000001e000044c1ffff8f200ff826007d00444013ffff1c009fc200107800004097fffe38003f920500f00000000ffffc70007f00000401c0047c1ffff89200c183e00823e000e03ffff812c000c73010070001c07fffe00000000e010020482260ffffc490960c331000000044c1ffff89200c182608022600204bffff812c048d2380044c000007ffff025800184601440111004ffffc000204080040000001025ffff8000024481440081200003ffff000240208842044c1e00078231ffffc018460480463c118f0003ffff98004308000078001e0007ffff00000013c000089803e60fff01ff04c0278231008c07801ffe63f802184f000000000f003ffc07f0000081e0007cc011307ff80c1fe60103e600f0020118fffc003fa302078001e0000001ffe0007f000400000226008983ffc060c13008113000001008c7ffe0006118120118804600000fff3060010c4144c3e020f8231c25fe0984e0008983c000f046384bf80308c21048d78231e020f40ff3104c6020118f0463c000e81fe60010c0a2009e8027a009c01fc20400100204bc000f0107803f808221104020f8083e0007007f82002823c041289843e601e483ff04d0078000113007cc03c803fe09820f0462091a0f049704c7f244b01e08c402301e002e098fe008607d004440113c041c009fc200107800004090782438003f920508f010480410f0007020ff0014201e0907cc0513089e12c1fe62003c000f980226013c0183fcc1007cc01e09412350758097f47000f9803c00804620eb000fe8c029e0227808880201c0409fc00803c000f0480812038004bf8288078241e00100820704807f108200e0023e008f80490060c1f00411f00070101cc409600063980a039880e6003804813060070c8010241130144c22484b061988820104a261089804920e1c13440113001025048d4096024691c20a261201060118812c304c271040231048d0102490260d1225908246a011820105204d188263,0x7f112bc44af112bc93d7af5fff,0xaf,0x10098128cf820b1ae813104a420627825e18c27c2880060251842084f61bd04a8986703080886481858d1782509cc09251084903009390cf110a812d1235842044607a2581cc652342001305124144f51293988f04a0030920844449f30780825930a48c1096040913e70a898493804103510c0460457c1f020a2288bc304c61500a88463d804689c4740200b42814880a07825f08c4f270c0480300a912c2f63f0141100984d16057b009048d7a23124980a410109f046023e0a2c682e091821081109cc27a09548d0f212c050902213984f412aa61e12c04a21820447c05138f92821704ad004940f48123c122cd87a04c04a4a081e8a2507315930c1c610900c903d251cf0108912524350422050f928311cc402b1c40020e13040685060b984f153840004b468159802054c1e028ae8923068110019526f4123c12924c24821112467c09e22782821004ac04484082f01b0048214b787098c22413058d07825f0800f210c0490249a0418a9813c14e913010d02097a009f08c43234a78602700420c2c6be0414f4104f2884c08125e820e78081138740988250109303d80fd81bc04020a413011207a4829e0a782822484a8844140a0e611144aa4684e0961205881f802157c04928a48c1086a100bd041cf012095ae813106a0a20047e15020b3208a78689604092c4010be6082469786098e00825e0ac7e00884090de44318008929b1a4f1122398100218422451430249e2278231b8382c040814c8e60ab61f4040040044345823e020c4701048d7509883c0103023f0cc010bd12420344b020604782481e87b00912412d410920a64693e0488f8384b8410901810c2937c2915f04406134120d023c52448502be0e80806a0c185620081f3051234bc248c7004110f802891a88e607920f000821111cc7a208d530c1d042560c00aaa614a04bd0445e188630892047824d138a170112412d4109110f1028b1a88f82703090010681e820e78085138f40988350508b1804f810601585e18263088202228941cc478a5071849403212cf010b271f200224805a0812119802057c1e128ae892306a10283e60c246bf0041f409c0c00a05408285c07a0a8ba210c5a140c0fd83d1044f148040212b0608141cc07aa55020f8960c248a1020b1a4f14bd1041c0290092460147c1f80a30282278128e041406f812185228507e04c61089081e120e1234d1b081c04a301444bd0418c982091ae813104a020545235ec02278202685001a0492689863c124f011492c042404485489607b1f80208804c260a087c31828987c1410b825600242041700d130e1234b8212c510c404f41293988a4687920e0284881948d784820d0941d510862024aa261489c3d8040b8886800190c1635e02087ec027147000408882c6bd804c8e60790a60248129f802784a219f000841286204462398f05003c1283a0148c142062409f0289128237904d60410a0a04bc9184c0517d0c60340825f802544c20c0961d1888602101a0410af81be144912410d4208f8483153040731d02620924001f81060b1a28f820e89513102159e02064e1e420c491234100500a390c4110a812d3a3584c0460140a38c0214720be86b01a04c04af82095a4f4138000548292421ea9407301f3078040c1048900bd12f4513291a10009868962027c09e828946c238104844511468987cb180cf81002c04250429f802554c209c82081888683101310422507e0511f42580d1209144c29f307b0089431096002242cf833c0428d85000c4188a080d1b0c17305930f00400948c8220b98fc4113c52832084b09809642305530a7829c200221a0c402c9c73e042af81002d12090581ed02544c20c897409889052013d904f8506195a020821389a2061235f020c32342794427004c06f01013d0f8106448971081215f0007b008d138a4884016850813e14f410623981e4a3802204a507309ea07e028200130902c11a810423f0f28022e801a31021819f0278285fb008012e01104933e04f410603d808082622282064731e0a0830a507504258300af44613c048214ba4b0188820808c82547301e29419412584c1009a12cf1122398f8131842240a6788859f84140110184d04834086c6bd04182e6049289208818115f0144e28c8274000b5052407e0418af808251e913104d42057c23084097a08917410c581040c61108a1288f837070988304815930a7c0845092e0d230120849bc04f4102291a5810184a062047824882a41701d2582d410921f05060398a898784b04180601211f807825f0800f210c04902810952a8e633c0493cc2130110a7a08319f041634800620948409820483e1288f83a4b0182500814520fa02985cc0d20435050426091808e023c52e32c04b0881237a0909cc544c3001820c4300cf24612380c2568280218e228805530e523481e00f04421844c283260cf0103c52e81304a2081237a0909ec542302004b0842802a64693c448a04bc4b86108118051c0412b5f020c9d12e26024443c4088f803e12e81b04804112478a5e902247c010110c418212c04603c52cf01384b0442410814c8d27c090509709708212030023f0cc010bd1253c344b020457e009048d164c307400a581140c6013c2510af8224a09a83021111f07b008d1b0ae084314941003e12f014623981e483c20a088fc231e520847e012104c1a8424f414633e0a0c61000d410901181f096123591cc08004e10504513c4028fc33e04800c250041a0544c3e90a257c017110d00830cc8e63c9004f150040004b468245930fa23014092f258c0100890b271cf810be00400b40024144847c11e09146c2b80600525024f09453e60f4410080a41c08105f802412b5e820c1d12a8602410be12f4153239810009c60a485420009e0a554c3d2580d441140625042912cf1138cb004c26015808c078259e2270960094841022812648502be08ba8268c408627c290c0954730a006b00440c0441523c1228e01792d60240515f802792304828a9a180868102a2812489c3d8048ba0868c00a021701f020c32b494304271140a440503e608f04b8cb812c00181058d7e00985cc09e142581030223e028147c9411bc246b020a0344c211c83780827948a6003090f84a08120fd83e04c608280⟩ [0xaa63f14c54d,0x37dbc2cad83a,0x4d152ee9ad15,0xbcf2d1ec42b6,0x1ca2e0dbc858,0x58b4c49a8d11,0xcc64f5409cb,0x1532df5981d5,0xcc564ee64a3b,0x17b021828451,0x9f679843517b,0x1c25642c7c24,0x35659a2dd7f8,0x155291e27252,0xa3cfab575422,0xc8b29c627b12,0x56cbad8084e5,0x134a58de39ad,0x525f5831277a,0x3f7d38e3737e,0x1d6139bd27d1,0x3b7563deb0a9,0x9b43caaf7234,0xaf93a73f21f,0x52a3b8381f0a,0x5e8079e22b58,0x44735ceadb98,0x154dfaadcfdd,0x5999dc1df88a,0x13589c98ab4c,0xcd0875b7e07d,0x9d7df87c2281,0xb796fdff93e0,0xbe537ac3b1d9,0xb7fb2cf7c370,0xa5e029a2f2f8,0xc0c119bdd3a6,0xcb29cf7cbadb,0x1cb507d3542c,0x39d5dd64c819,0x1cd96c55e10c,0xc6d8c2f43d59,0x1c7fa627c291,0x3b76611c124a,0xaa8fddc0af8,0x3f84799d233b,0xbe63a73a52c3,0x1bed2b2025ea,0x4ddba103ec32,0xbd004c752892,0xb810fe12403a,0x35e530aafa91,0xb26a4c452c4c,0x1c2564c17c27,0x5195ef84b400,0x59c582faf236,0x44667aaa1dd0,0x9b16acb6a254,0x9f60d153507a,0xb3017db42e59,0x1cacbe492fa0,0x58ab8ec263c3,0x74d4b57e0dff,0x19a29354d781,0x40532fa45038,0x9b377c2d6109,0x74d7ddaa21cb,0x154fcf8ed00d,0xa7f3e8d64b41,0x43141faad89a,0x72fe279e6028,0x540a51790827,0x37c1ebc7e0eb,0x5ec40f0c5657,0x1cacc1ce5df6,0x2f592b596a04,0xc6f4605d2837,0x40923cabb0f7,0x4ca9807ead3c,0x5ea0a31b5237,0x40a272b81381,0x4d47551ddac0,0x9d8d8e7525bb,0xbe1fe83f7d49,0xcc779280d3c2,0x37c44b2ee3e5,0xcd09f91cdf09,0x153bf1a97c28,0x5858204133aa,0x404f8356a93d,0x37d77d15ce8b,0x5d678c36feb6,0xcbd3c21de1a,0x4ca6bd0bd057,0xb7f13d378d23,0x5ea376bbaacf,0xca28f97a1b9,0x636fc869479b,0x4095765ce69a,0x4314b732eb13,0xb300e480db12,0x58b4813a7309,0x6c1278eafebb,0xa02a0294bf3c,0x3ebbdb87793b,0xca3740b0c1b,0x3f8474ceab49,0x2ce3dc66d702,0xa576c7308396,0xa80904148cdd,0xbb30b6b14b60,0xa5dceff388e6,0x1cb51115bcc9,0x3b8ac1bcf6b2,0x1c272a778234,0x153934a69939,0x5ea35ddb63cf,0xb301f2dfdd6e,0x74d4afa7b1ca,0x2f1e43303d79,0xb756e502bb9d,0x44fe446fa479,0x58a0f8bb236d,0x1545b0f16775,0xb7560a21bd60,0x1c9f320d4028,0xbd0105a9b0ed,0x9f680d6f0090,0xbe495a4d6255,0xbd16d91496a1,0x1863aa8a4ce3,0x3f13e0f3fe27,0x5edaa086cd4f,0xbe52a9dc79a6,0xbe49061d3504,0xb81ebdcdff62,0xb810cbe057e4,0x56122c8d0138,0x59293d7c666e,0xa7ee31916865,0xccfc9f3c21ee,0x2f24502ba084,0xcb546b99026f,0x407d95b6ed12,0x63b3865a6d41,0xb80a7c0f156e,0x4094150ab139,0xa9ca549e402,0xb31ef24025c9,0xc6f481fb4191,0x9d8e699a5b7e,0x15392fd71aab,0x3b844fafa10a,0x567e0e440deb,0x35ea952428de,0xa7e759d988fb,0xc3afd26be23c,0x4d150d3d3733,0x1545b0451115,0x1cac3a2695d5,0x1c7efd5a2809,0x1bfaf956f1b3,0x9f724ee2df10,0x1c04a37898b8,0x154624b0aa8f,0x560f049b6628,0x70dc72c08b7c,0x6c8b1ba553db,0x99d1619ebc34,0xb97214b0129,0xcd09f86cf187,0x9d39acb04406,0xc6ec8cbe0366,0xcbd4453689f,0x9de11e30340d] [(0,0x16749041f2c201f365c076712135641975e18044fa05c97925c97494a332a264d005c4156354d04048874887404047d6603020b3c106e0d022f576274747a01023c1e027a5762610719630e67636920492013107d8e100b0f0f9f12202f976060416908166ea0a11067171d72a10f0910007235902e412510250410936e2f0f900e63036e610e4110042f72724772040301049300130400236e61455353520b72042e2a000b202401000c205c0c5a6e4d3d036ea267a3930b0b14670b0b200b205c7d04072904977d9307979b516c1d0004040424132a0f4493290b070b325c2ca32c0b16092a0c0045ad1305402a04a320091309225b3274042020112c3c260d0707040b57936e936e1328695c914d9067491614104992101392927d4902091322162692138292326aa1880e32720232854f885f84070528881639324988162e497d07a14e67072e0201475d432f66030200180105010210660302102f69027a9762979707070b086c53070004936744200b24070b0b07070707760d0ba70da3881f1088043c2a0da1a114143c0b045c32040b0b097d0432320409257d243c3c490b682092496a0b1f697a057a5a104d37854169711f692f4d57687a10105959137d684132a3540000853788160037889326a3107e34a3850512100e1b2f7d4d24240d976e00143a00361136113a3a3c2c240d3249a4974300740d122c26095717093626718100241b1b2600240d0b902e2e10100490240b070f252e0e0b3f0f0b20102341900b6368046820204967725014079101767a6290017a627d038702280712820903606603698221601002691325872165030189625c7da0180966a0977da0180917699707083b033a09180925442518186c60ae092c240da32c6a240da40e0d43002a432a2a1da7402a043c1d2a2a0d7d07090921005126a7177053532197530000000026887d1829170903041f2407257d09070742a797111d0d3fa00704263f180512110707041d03611250024f4602043f431f0404a35543473c2857092c34a117857a7676072c7643171d0e29a1a1a3a307093e3417851d170f111918582c2c1b2c350e0e2c35722f192c2f107a111035977d973c7603284340740d7643760d33886017210e4317978588887d153e522132112f0d2fa07b2fa42f111f7d3a3c285717701c27270a1d171617a91d0b1349071119140b042a0d0d8204120909240724205c0021a8291886182521210e182d0980203f0909002222090409200b1f090000312116007d1b0404820480004812090b0d200b0b07600743042060114982140b11860d2c12a90a170061a93f691e7b1a0026000d110b5c2c45011f1f042203005c2a0b2c072c0007000704000101000500070aad701617a94a2a0400002113702d0e260b031a002222000b3c160b80003c31007e210b0b6869046819140b001a21700e38322245450b005c000b0b03000b031a050000271c00341c2aad0d2c24240d2424240a072c113c2c8024917d2209613f0707264200007d2c1226240d0d36005b1d008b5b291d05220a090005220a090007135b4522a791a70aa72a041200002226008f14ad8e135014ad8e507021131301ad5ba40a001921375b4921003721374926221b2622003313005151011c3d633d4c00ad0100126901140111121401434a0a0021a792031e7d87124a049663494912124996047b047026044a7d2285263c243c262643281f0443491941736021609f327d854260438873437d184332184f7d45a02812196312631226387d12222404690b031311720a11295f020b3f08132c0e0e67292821280f280a0991020200702626351d0a2a00ad112c32767aad210e2c0e2c030e0ead003b00781a422e1f01170d13760d690d692f356e03436985721b720d7a1b0da42160780900a9173c3c35352143700d07261d0126000b24244567696761630b28173f17720e2e01752e72233f35a9a90769602ca309292569a9071d5f691f1f05a73a1f26000d85172e01150b0d0b0b0b0f0f11612c0a28a9a3a3a30987280d15281f3a3a0d0e0008080796531d071d070507070864080500095c600d43110d0a294c07096ba41217033b690758787c5327606069094c0053120009295801012e53703f1269294a29a92e2e1470290909295c28070dac0dacac873512351413504c2e0150012e3528a4140a7e1f1f2e1f000b272755300011001b2e300d2e005c2c7f0713273b031313158f7e1778750750031501007096073b6d3b01960a214a607b7b096060053e0972143f3f0b700f7ba70b720b0d3f00095c1470021b11950d1b9590869061020227026b022b2b07144c4a7b35a4a414083a1193616f319c031a3a851b1d030d3a1b1b2f60111b052f031100175100781a3d003e0a7200721a13726069a472a40f0e003535ad7053ad721769a41717171d0a1b000a43a95300211d231d72310e0ea40e0a431d0a130a09000a0900075c7d0b2004049730080b7d092097440b0c0b0404204420200b7d2e9393979393a111007d9b162e040f442c000b7c2c0b222200221600160b0b000404a604207d080409442597a12c20012e682f202f2c11a1970fa00b5725291828358e070468070ba63619141d0f0768501d0f071082823f6668a613113f120714681295431b7b0d7b0dac957b1dac41624a4da612100b0b14143c6235128e468e10281895109935180907140f254d142f8e4d8e4fa7111d1409a609041618191d1410181d5b82727076a1355b1b435b1d5b1d1d35351d57280782822a021828281828822a7016a18976355b141d141d351d071d13a4a729290f350f092507160b18228e1622168e098e251829353c0b28974d287a41577a7a0b0c720b0b0b07a10c3c0b0891a11d0b085708a50777773c1d430f433c267732131b131b3c05010b2a26051c07130c3c77a7a7261ea7074391263d3c57074a054e6a7d2601442a051e5704010230a10f470b355704040b0482a158356b6b090707a1082a570d2a0b722611051b0527110d22570d0b0b092611130757271307020727a102283b2872540808440d1b152b086b09070707a192434a707305091108117d269c47022b7d020402021b113597283c1d4ca116160d160d119ca1130c4d570d583371292913131b131b3f6b729113072607a10d0707294b0d68270c9c119c113936734b0d9c11917207577a0f720f7272a16c913b72070f0f76072554130d29774c020d401b131b117a020762a192075770436a1b431b7d26161302763b70a7133b571d01a01d8b4f364f041207acac180843971d1b0704260d3f3f1d1d2636140b26044c1d357b1da33535040f2f353514350b1402040f2f40020f0f0f7d020466137d3c04402604266687a407977d7d437326977d3c020d351d010f0b08144d4d33a307070b710207430b1d08145aa407021443101435110424048a248a040b1f2491914a9a94871003032887202c0d2b2e102e60031060030b04606024a1a185a304059193282c0b0b200b0ba1047d2e2c180b0ba13c0150227853294b1108121325093f6c2f2e090513097209724425721617720c235409132272720154090129227222135c4b53325425010401135c722f325c5c32702626980e3b4e26133232320e22050156011e13323270702626500c170929085004093f26163f0101261205967001093f010170702325261300172d086000550801530855002f95091e153f15010a338967270223510223008978530202004c172702337e1727021802014812097860600909550a082f2f031c150a15212f1c73512f5f341b210a21052c341b6c9a006d9c2c001c6b9c4737095844056c6b669b9d0301030214012c3f010901096b03a6a603034f535858365836543637374c663d0a1c9b226b2a058b363015150227171502022f002f3f8c542f8c2f051f0a28010c0e03052c2117000a2f0350160016541610168e14ad0c37a83b010c0982545440730128175403025409a0172e03022e02011727a53b99a0230302104054232354015a7c01012d252f091e0917091e0117a01e54542f66053737053637052837101003183310332727271f27100205222203177817220c1f03140c140c0002011e706d1b021846104c011e1533229622032a70050a1b0a1405054c4c5e3703015d98750570050537021a6d3703828d1b02601b1b958d4c1b950237376d03031622031470016d03022828143f143e7022125e612a03601b141270414105181b1b8618180305107019032182211e1e1418031b197015a60009141b150002290950050c0502664fa64b7b05000c6c001b147037171416ad701709a9170070002909009b4b613402030214380a6d02021e023b82161ea902376d656d026d1e18053b700c3b50670000176150000001161784a90228176b17270228795027400001a64f4f02020105271700ad14a952001a090a0a4e21007053230a0a53000970531519511514152315140951581c1b1702ac02737337338e013f013f8e372f3737011001012f7e012f376e02013933022c952d165a0018225a5a091f19223628a928472a640e28280c0c1fae00000e31141f2ca917092a2d39444f00001871032c03035a1673580917172c0c2d2a1421250803605f090009179b00a95300037829215200093d17a017001f0309292579a2410a0a090a195e00194f2a52145e4f0a5fab5f190a03035e1a000919030e001403250528003e033e05141f312984832a962a28289f08036003036f1c03039e34102c45082d0c0c8e08412c10462c0c180c0cab1f112b912e4d62051a0168155f151c014b1646162d12010c5b301616012d1e87475b5b225085ac37018701104d62624905204d6d6b2753016287021532620e192523231533ac4b7a4b294b2915760c1c1a9405326b51321922292915502721500c27056132321521520c05160c0e470a5e763d330f3d56122112535e15a70e2274331f163212191c2150531221a732470215620515621ca7011c01123b9c030c0c5d190a21a76387545e5b46452e120c249001611e1e03033d0324010138565e47471562153b50053030155b011641020e0f150215759687276d212123620e01685d8f2b1c1501161641022515954b0a29374b0262154c0827081a6d210241150e78746285010220020f7c50026b3154206b314d542751780a5f67785f010a081c236b6b4b844b0e2541414b420e230f6b4c08277808760f7c50714d595b5d334d053e62864ca68e6216410e6f0e0305214d108e4d4c4d4d85188f086e414c8518184d0e036a21aa015b247a1f20620140016d0859030515331238aa4c49494d7171030347653203225b228f1e054d3849ae33a60e031021103733106e95343333100515210537031f0215020a5905153312052e0545495b0549541a162e2e0550a7051ca7051962190f2771272e050c50017fae010c3325299524013a4c160a0c4d6801378e954d10334c084d184f10088f334c18624d010f29010f221695780833220f0f48682002300f08080833085902334d120101340f2916200c20181620200f16594402186a3608599902025b18686262491020711633ac0a66391f336e3466418d334d4545054505030e425e63102e380c0c385e63053d0f258c843e1908415d6103195f081a7c08080e198703053e4f4949050f054984250f29250f10416a0c220c5918185b08085b84811f206e74324f310f16398b7940633939164f085f9b082552290c0f0c0f4f250a290a160c0a341f6a360c0a400c30087808190f190c40832d668441194d84204920494950505050678705020c032768027a197a4d680187872010763a34057f2b761f057f96051f0c054146411f0385669920201066990c184747032008340399033a8886405901396601590e0e592d79a64f4b29302d03595999108d058d30530e9901011066160e309901610110661619415e391684390101400110160303160346030c2d2201195e011536504b8d05216b61010e86999b032503290505864c020216018405160216164f191521253d3e0e300e215f0a666616340a1f950a33109b013e013e01250502011c0127296605378e033d8e010501501003082241670167a8022102390822012203032261011205210a0a21166161020e383802120233210516a6010116160101505022181306)] = true := by
    decide +kernel
  exact solved_board h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem board4 : bGoal (bPacks[4]?.getD []) := by
  have h : checkBoard (bPacks[4]?.getD []) ⟨0x3a,0x21000000104050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004008082000008400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300010240048029000000000000000000000000000000000000000000000212008001000200000000000000018007000003e0000300007f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000280000002202303000000000000000000000000000000000000000000000000000000000000000000000000000f8000000000000000000000000000000000000000000000000000000000000000000000000000000000001400000846040c000000000000000000000000000000001fff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c000000000000000000000000000000000000000000000000000000000000000000000000a023008008300000000000000000007801c1fc000000000000000000000000000000000000000000000000000000000000000000000000000000044c131831c00000000000000000000000000000000000000000000000000000000000f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xf80040908928cafe0010240048029f80000008808c0fe0080820000084f840000004101401f007008463e0c07c01c00000f8001f00000846040c07c4802000400083f000000104050003e08c7f8020c000f8001fe00000003e08c020020c002fa0080010002103e020800002100007ffff1ff1c00085ffff07f000b0007fffc1fc0290001ffff07f00001807fff3183fc00629fff8200f8c01807ffe0003e001003fffcc60c7100007fff31831c0c029fff821220e400a7ffe08008300085fff8004000b0007ffe00480291003fff8000021000c7cc1ffff1c00531e007fff103000c7801fffc000a0311307fe0cf0c00c44c1ff831c0003808c7f8020c014c0001fe6040ca0300007f808c0c2107cc1f1ff1d00001f307c7fc7031407825c5fc42d0501e00717f10300217809c1fc002c001e09707f00a42107801c1fc050a6011f04ce0ff0c18047c13183fc006281cc0200f8c01c007008463e0ca6001c00880fc0e80044c133833c31003130cc60c71021044c131871d0c02848d021220e421a02300904870c500409211a10b45408082846048ca08480208848c0f8001024224a32b,0x1ef7895e5ebdfff,0x6e,0xe0821c071180047140e7c022130100f00cad0884128234e7c080813001088218c7918cc0038a3088a268088144448d7800948318e7800090004608b85c00a12841022c1730204a9040f02c8d4c04108054c36342013320c0a8120a941cc005411701324a11008a3f30427088202289424a8633000e044ac289a02231ce2088090448008044ad71188a803cc12b000484828d051cc7c60200451e54c00848402e5040a0f0402107980e009858001188a91c07c60001441e1424a863300c0429027918cc0314e40830984042c604020f918844041c1634a0633200cb84208a12940382c078080600910d38c2902048a0054e7c082813300070380a48e1118020c17b0806888a88b8120a218c00798e78080810005e46513082001204340a73132129008d309ec00042207810c7c1c4630011045e894c92a40054112253306900c0421cc7118200a5ca78093010401e628820a1440106818b408886b00810b05cc281aa42001e57c0886b00a0f2993088841202220c731858080115395f00212c00b92c408301844410f04028f800948038e78082852108a0b85c0225a01239c0e00901804110e05530a89a022392a0083c1004410e38c022a1a842041a47c1c04300ae605e004c0000543c0f821300042210815f0289ac06054c523501862601730c02081294404111701b26a1080f0348d4060108b828c701098404108025cc6c1a202a81e3424081300400431f87118c08b940f8093010011c0a81c04cc184104110731e462900a4b11388041128038e502509800060f0380a7c60108022a10a5c462280e0b1f000000c05798144c1c460011a48348d4061118382c028281608410e29530a01a022a98112b5c4600a00083f092912cc4038a1083b26a108170440978009440388fcc109c000aa63980242610113140a20933069000e0308c7c7000285cc523501844608725020c2611107920c23101844418d038827c60200441e7c00084300a10441c8791884803cc40a30180422c0789020a00cc13810fec18580801080290a7918cc803ce10800848482a60448d704001905ce78082812500a078d02221ac02298e30088968048a0831cc616121004011731b26a908⟩ [0x3c2d7bc34a9,0x3458b346af8,0x39efcf1a8fc,0x12757fd9dfc,0x3c2de974e8b,0x39e7b675985,0x866101cc44,0x403cb87ba8,0xcb77dc8c47,0x135a26512d3,0x59b9c6ca59,0xb0f70b8618,0xb3fe86e7da,0x436e1dfe3c,0x342cce3a0af,0x36f7a387160,0x28cb469b747,0x4333acf3ce,0x34fc789cdfe,0x2eb72bc4942,0x4333f817f1,0x3c51c77e2f1,0x53505ba759,0x3f230f1c440,0x425d0cdb061,0x59c251a6a4,0x3f7411647d8,0x3442e767674,0x39d159bd0c6,0x39d09a6b3a4,0x98f449c990,0x42f83b3361,0x85f4b89bd2,0x2be345859e3,0xb0f603a1d5,0x3a9eca2ba64,0x3e0ccc12cec,0xe11b2af685,0x126f7c7bae4,0x4333b0cc97,0x342cd3634bd,0x423e639022,0xad4a8a1157,0x3c5a329a7b7,0x2898c45d85b,0x3c2c7e14d04,0x432abda28d,0x39d1a779ea4,0xb3fe78dfbb,0x998bbe0a0c,0x3f74276359e,0x530e5605a2,0x3e0ccc712ed,0x39edb48ca3c,0x96caf34b2b,0x56b3accd85,0x2bb713f3f50,0x3c5c360b7c9,0x4353021429,0x53abb57aec,0x1379693c373,0x3c587b02289,0xcd94dbb4b1,0x3f78360757e,0x3c61798a96e,0xdecd4a1bfe,0x323fa347704,0xac60e5b483,0xcb77d936cc,0x872b681d73,0x3d1d14a0df,0xe1c8067016,0x4248213f8b3,0x59e1b65908,0x86689497fc,0x3528ab310aa,0x3c2de9cb13e,0x991f9529cc,0x4245f70084e,0x58f8737018,0xafd7cd3c34,0x4076f3735b6,0x2cf10773eab,0xdb62d19e6f,0xafd7754573,0x87021ff4c6,0x3e0d3fe50c2,0x3f74ab557b6,0xb388a0c784,0x99e9db3d8b,0x866159c305,0x990577fb42,0x2fbfc0be259,0x96ba8ebef9,0x41f440e816,0x401f12333d,0x3c2cf251bd0,0x36cacd96604,0x3c53d239012,0x422d80c43a,0x996f3ca09b,0x996ee4a9da,0x2fc3820bdaa,0xb2cfe9fb91,0x96cb0d0329,0x401a042183,0x99fa5af8e3,0x95f7bb3982,0x3edd2631e87,0x3e0b255305b] [(0,0x1044f584f35350931036536040a2048200a1959160a155b2e0d07462463374c071f203707450a456b2b2b0a4511004a34413a2934292c000b100d455a2f16153b0f19110d0d163b0f40152f301e2e12160d1f070015371157110d076959155b2e071537432a1867051e11470b181c470533160b0b1c1933140819222a0b2614071c3e0c320b1c020220686816111302253a315d64623a465b644a4c21394d3c6a09642c5b644a612807410d6c1e550b233a0107254642170c0b170c0c6260453a3a3a27645f1e5e2d3e54300b0c3d49691b0141501d4424174e2d1713090802430b08213e032809173221413e53512123150b1a660c1a1352380c1d324b120b560b15243e2b2215023f053f5c34530b171d2d611a6d0e06)] = true := by
    decide +kernel
  exact solved_board h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem board5 : bGoal (bPacks[5]?.getD []) := by
  have h : checkBoard (bPacks[5]?.getD []) ⟨0x38,0xfc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008400108082011200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000212400610000000000000000000000000000000000000000000210060c08000c0000000000000000c0000001fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002800050001060500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c000000a00488a00000000000000000000000000000000000000000000a018300010300000000000000003000000fe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f0000000000000000000000000000000000000000000000000000000000000000000000860003060c0000000000000000003007f000000000000000000000000000000000000000000000000000000000000000000000000000000028040c1830000000000000000000c3f800000000000000000000000000000000000fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xfc00108a82499afc00000a00488afc000521250665fc000021240061fc000500010605fc00108082011203f0060cfe000c03f00000fe000003f0183001fc3003f0000001fc0003f0183000103003f0060c08000c000fff803060c0000fff80000000000fc07fc18300000fc07f000000000fc040c18300000fe0003060c0000c7f803060c084ac3fb082113200ac3fb00010302a1c3f8c09060d021c3f8c08000c280c3f80010605840c3f808201120003807fc1830030a3187f24107100a3187f001030c213067f08488e0213067f08000cc003007f00488a3003007f240061870290c0ff831203028040ff830033086021fe60e103086000fe60c00310060cfe000c33000021fe006187001080fe011228c28540c1ff0500c28040c1ff00c0c8600a31fcca00c8600031fcc000e0183001fc30c0c0000a01fc8a28c0050001fe0528028540c18705840290c0c38312c008600a3068ca300860213460e130a0183124107184a018b0821132c210060e08488e2a10070c09060dc400108a82499a38000521250665,0x5d75ebd75ebfff,0x3e,0x84c8580e250208c31c6020098620c2131880358050c613050035804232e3108009528086ec0021095280c7838640201042031858a1098610321c0030836a80c31e1040290450870286310068a030e390c830100800c84731c20124a8838640341042e31c60308801013a1b3000c048113b021640006891e702980c0060032a1a58c0244810c21390c035044038e306008051813aa290800868812b1398c008409038a30008c2610930c2988e300018a2eba04008100380a30600358642aa1318003580423b8c600c801101e0ec600c80110128a2908e340048e31b3000098011e613984000600300e387408250843ae8508a0810010318453188492038cc600ec0000930eb2008c2110832131880314a10c2185821838600c0ca5cc0240014031398c0094490c0cc0431b001243b185880084811aa1c0031c0602228cbb048240018baae604008000384a30700358044c31858a109801030eb200883120884ac000e2186482a1c0031c26120c0ac000ce305403b0e7040004811c48ba44024100600e30508e21148c4a3844024600630a394c000688487139840290440b2aba04009040284ec60082512083b0c7008018019⟩ [0x318c35591ab,0x80dab67d3a,0x4274cb726d0,0x6d3635eb5f,0x263cc847b91,0x94a783222f,0x2ce9b9c5813,0x94b07231c9,0x317d791c786,0x2fbfd6662b4,0x2842d266b43,0x85ba0a902c,0x2eb9c0484b1,0x26e12fd016a,0x538ad8ee55,0x3b6813eec8d,0x325a794e13a,0x3bfffa407e5,0x1dc2218ab66,0x3a70151f61b,0x249b51801dc,0x271a01ab7a1,0x3a9e58a0130,0x2637cff2085,0x301a44f1519,0x3b5187a3ba6,0x406715ce0d9,0x1dbeac0545d,0x2d12c2630dc,0x9aca260a4a,0x3b05c963453,0x1ebf7cf1c4d,0x3b07453b19b,0x3188e77b288,0x3c33859e232,0x4342063b609,0x3b2d2a63751,0x26339c50dcb,0x27ad18232fd,0x1ef78f41e40,0x1dcd7ae1e88,0x318889ba9ef,0x2578bb63328,0x1ecb4e460e1,0x9afca808ea,0x3b607a78c65,0x3b5e54bdb34,0x3b0577b5805,0x3c35eb023bd,0x3691f936c62,0x263bb4f1b9b,0x96c9810bf1,0x41df1ccec91,0x3016695eda1,0x25a4719b40d,0x97b53666cc,0x7d81689a3b,0x24d922124c1,0x50b20d894c,0x26e13ada11f,0x41dee69d9fe,0x999a396b16] [(0,0x13d110b31170a16310a0b1a161104350e0b093c060a1a010e09020b1302091f0c310136341a1e1a2f08161a0a011a010f21341101310a1001010f0a0208210f08341a0f081a1a0a011a010f1a212b36221b1a130d220d1b260a09151f0a09350a2b390b311f090b2d0b31251513041b120404021f102d17040917220a050a03220a060a03352d1d2832110a0430300a02261f0b020e060c0604271a1417021b1a39100d02060d22180c251f160e17042b17100c1f0225310402041b12261d301c30252d1704332506221732261f042739092924020a172e1c1c130f020a042217392831011f1511090f15111f1909011b01311909090a061704222818183223311f0e05042610260c0b311f1931093d311906042c3133132035163c130504050604042c033116062c091a131a0937043d16092f2f0902041a31310c3c020b041a13160b2f15011e02162c2c33383813153c33011509203c2c312f0b3513130d0d130b312f091a1516153d132f17071303251d170d161e171e1d163517170d0e0a1a01340123160d011313071303130d0113160d1d301e2f010d3a34071f153b20050934102b2a22310d161d06330e06273b221d0605060505053106150b051f011f0901331f1313010b0e01051f0e05010606051f051f13110605010333061609093c052a011a0109030b3815093313090b1a0b09072a3b163a161316131516130316163b33330d0e00)] = true := by
    decide +kernel
  exact solved_board h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem board6 : bGoal (bPacks[6]?.getD []) := by
  have h : checkBoard (bPacks[6]?.getD []) ⟨0x41,0x1300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001080820800042011200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060008900000084610000000000000000000000000000000000000000000000000011102000018300c000000000000000000000000000000000000000fffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005000001041140205000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001800000011200288a0000000000000000000000000000000000000000000000000020000220460c030000000000000000000000000000000000007fff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000600c40188000c000000000000000000000f001e0007f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000823004600103000000000000000000000f001e003f8000000000000000000000000000000000000fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1f80820811242299afc000000890014457e002244104521997f0011200000108c3f800001041140205fc0410400021008901f000000000000000e00004408c18060071102000018300c02611802300081800138031006200030000fffff031fc0180013ffff800fe300c841ffffc007f0089000ffffe003f80000017fff0fc003fe00013fff878019fc0c301fffc3c000fe30800fffe1e0007f002117fff08c086062400bfff8460010300303fffe00c404270801ffff0062000300027fff0000306018603fff8000008461841fffc000210089001f031fffff80300047800fffffd8060503c007ffffe0205001e003fffff00000020fc1fffc07fc00040780fffec3f8618003c07fff01fc8a0001e03fff80fe0014208c1fffc540c14010460fffe02060180600c7fff8028ca0030063fffc000600080001fffd8300c3000000fffe0051145000007fff140205003e063c0c7f0060428f083e813fb04c8047800f409fd8060513d027841fe320d009e813c007f1806140f001e107f80816107841f001fc02240083f007e001ff003101e493c230fe388080f009e1187f0c30227840f2433f91c0113c2078019fc0cc001e003c900fe451800f241e0007f184a1046028c22a060b088a308460430312c03006208d40146518182350062021384c401124408c188e30a0820a20462c132c0888100890c1c471444408410470c83710104102248453347000891041148665,0xbfc45788afaf5fff,0x87,0x1452ac20c480314839378188401018006517e20851243802028c41453c93014201c5f08219810b000714279028c230048562b3c27818803002c205587d02384282529fc081f80640007087a58a0830162405188082792622850e21f81220c2c800898960821f4860a800e15241f2310070138c3182424080c622c510c6bc208a18216250f24518052100b12411af4822980845420ad7a0000e148c6114693f030802172508c09e1003000ce496600224846002543d22411a1881a0b0a1f81b020a80011502a2594698c024313790084300188456243f07c001100060204c49a38b119486260225486053000a148512f8822a4010624b30911214310032051813ca2960426308a25f062440018c4b4610f243052018c328d14001d00463929f000890c0080d29f400158000e02408330468e2c50d21527f0207e0190002c529813e208a80017092cc3e00000c407087958c409210a08740920a560603809c02c504b308c631014af0a21e0108812384a7c4f0000062030c12b0431a18c4a0c4a1e4923030420114168c21e4862a482182112a634398108724a30078042200938d4060189216000d448a35f81184010a08611a2cc23184850c1089435a18c280c4284493e20c61014290cc1e50450e0231287e0fc08c2000472a820c7808020093a089113c9301480f10a8309f818c0047147a140f80300484743d2c41008039092a05587d0a3042c01892482558050e0229847e0f83102401252990a0792422840c095586920c062905468231e81182100a13079260a2c109006253e21112143100a8d04693c20060211c1f8821f810c80271378188f0101004451bc08079240285038c410708d3000408052ac3e904531480c460582f243852087142307b046028010158468bc90e14221506ac20c48631482184312aac30074118a3d0814610032423a0598508930188094622249e4188024214a560222439080964123037841cc006861e0623c94854121d0a03019810b802612411a6ac2c054810c20807a5880e6288600c49ab0b01d0415028e29e4980a5031820104f883184850a53c914601c8404861ec103380c62501862083e944530200021561f4a2298b407253e201120031013925984089001880e10f4a2518508c900e834618430318203c13c2c678480c1018601e4b02c305304150c0b01e4862a483987e040fc0320006740b302214423081c528448a300e00031902400d58588e860e30780c234c00102640b30fb0460390838d41073c24060008104689e944531683180560843021884c71bc20c21842c001c61e0623e0404111190f8311f834400538866048fc18200230903f0551a1580a0c0be104b30a16100010a634c50588e16318651a28823200850c208d7b44602a40861f0623f040d0141d06c0914690c0204e17818cf0901c01381a08c7841548410c608040b300e60235d088309f8184000cc83604ca34c601218853027c4115802230d0060bc92a1408190f0319f12038820c85461f43101c210543cac420080e528⟩ [0x325a4ffc555,0x1c5d8f4bd43,0x4105d356367,0x4263a82820a,0x6dd415ad97,0x3008d603001,0x3b69948ce00,0x6de3cad76e,0x41df1130956,0x3b623ba2c06,0x27937f9d925,0x96ea2ece23,0x7981d15333,0x4a71ddc434,0x2c4703659c5,0x2476bb110c3,0x8619741911,0x3b06db6d64b,0x2eb91f78a93,0x6acb1ea0b2,0x1dc9d41f37f,0x97e97381c3,0x3691021e0f1,0x1dc9b30e2b6,0x1c5508b13f6,0x3b56d441170,0x2bdff6df1a2,0x7acdb603db,0x27ac5ba5346,0x9adf7c4b68,0x32a9891403b,0x7a7044ecee,0x3b05a3b9c13,0x13ee62e15fe,0x18ff04bacaf,0x1dbfb79d63e,0x3b584d3e090,0x246f728ffe0,0x236da160644,0x96b8b5cd24,0x7d90d64cb2,0x846e19dc93,0x14dc192b5d9,0x4ccc7548a0,0x80e24ad2ab,0x66c870be97,0x27ada0cc2b8,0x994ac36845,0x410c32a0ab0,0x86501bbda3,0x3221b720dc3,0x13d9411a026,0x6deb0e6f7c,0x4cd094d9ac,0x14da2a98d21,0x4301cd889ce,0x3b5e017e7b0,0x4267206f547,0x246f5c924dc,0x1dbb18d0930,0x3c58d0b7860,0x97954258bf,0x1dcf0d8830f,0x3c00141388a,0x4265000bd13,0x66c95a1e39,0x3c6734552b6,0x2476f167235,0x32af2cc25be,0x9d5c7b3a45,0x24db26a7ce6,0x14b71e27189,0x317b866744f,0x845875b7e7,0x312b3e30c04,0x3171d6d7609,0x1dce828cb96,0x97928da9c4,0x7036ec541b,0x91640bc563,0x8f7e884d1f,0x400a9fb646f,0x3c001687559,0x317861a6e58,0x318b9ab14ec,0x6260765b51,0x1ef4cae7154,0x9122ffab67,0x992959e1a6,0x3b074575375,0x1ed052eb0ed,0x247b1740aad,0x13e7fd56a4b,0x3aa39a82fee,0x274c370a1e9,0x6dc80ef134,0x32b676085f1,0x2ce5fcd460b,0x9d550a9539,0x3b5a6805672,0x6100e6bd1b,0x26344d5d995,0x8e3e86be16,0x301ba8f3927,0x24cc6a6b2c1,0x6712b3752e,0x7a96faa00e,0x2c4e74c1e7b,0x4275d3e7797,0x97959c1b11,0x27fe885d69d,0x427211d0b4f,0x32a773e095d,0x317cdf772e0,0x9acb90ff1d,0x8e2ae2b23c,0x31f32fd76ba,0x64056227c3,0x7a965e71c7,0x643f1c166b,0x97a6a4d09c,0x1dc6d27439a,0x26344fb8c7a,0x3b06d6cb8c4,0x32adabeacf8,0x36ce41a9d6e,0x9d335c53c6,0x1d07ece3800,0x39f6c23ec3f,0x6deb0b5ba8,0x1dc9cab27eb,0x1ef08411056,0x1ef096fefc1,0x9ace456c71,0x1ef09591cb2] [(0,0x14646373728393731322b595b242476626281625b0f0f416b7e570f344e5762200f6962000f0f4161345f316e4f52326641445469636310445431315e59594e3250576249624f713c56496360620b4c043404403404340404312343143804101910190f0a115978587b45156d7e5e23624e774d694e775e500c200e740801550c10417303500c0c851f321f0c4113324300053d08056d030a3d550e3737070e1f0d501d44587b45150b2f0227646a787529864b672a47184d4d7f08162c150f840c4a574a57080c031e0f6a090502260036016a6a08016a852d5b167825151f153a080772686586632546543a46546c5e083e123e001a0f00220f402460030f543c00145a32080814084c220151147d5a5d80483b3f4308060f0602060f1742174216210f6f6f6f8214236846717a65403154244060242d2860627a65466231401f1f2f2c791f5c010e703c4802350a03804c3226830341532d2e034201050c0530671e383b236865407a24654c4403000e001403700133483b32267c031c1c863b231b)] = true := by
    decide +kernel
  exact solved_board h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem board7 : bGoal (bPacks[7]?.getD []) := by
  have h : checkBoard (bPacks[7]?.getD []) ⟨0x22,0x90000089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010200880200000000000000000000000000000000000000000000000000000000000200481010000000000000000000000000002410202000000000040830004024001c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c00000000000000000000000000000000000000000000000000000000000000000000000000000000000e00000000000000000000000000000000000000000000000000000000000000000000000000000ffe000000000000000000000000000000000000000000000000000000000000001c0000000000000000000000000000000000000000000000000000000000003c06f800000000000000000000000000000000000000000000022c5c70000000000000000000000000000000000e0000000000000000000000000000000000000000000000000000000000000000000,0xe0120404382008802e40000224708300041d0408080f000008903c001c002e10202043802200809c007001070c001201c81010000fffffc243ffef8801fffbe0003ffef8102fff71c40bff804408fff71c003ffdc7090ffe082007ff810408ffe008093ec7ff024f01fe00922c7c7240fb1ffc003ec7ff090f09be2007c16f8240f01be440a3c5c74088b371c9022c5cf,0x3ffc57b7f,0x1b,0x11898201008c2c0245282bc0149048233262803808a514204204a10a88143118b180114bc0500114f24048a87e0004321f0808022bc10912a1f20008230a108c28c8c130118b2c0202a222004828a814c9441cf0090827e20243142220422223c60491002362088528824882023a05152ac010⟩ [0x393b516ee,0x15321dc9de,0x2185cb4f7,0x1534163c07,0x1445c33425,0x2329359d8,0x12a3cb5e6,0x37b90cb19,0x1327d3eaf9,0x31bfbb406,0x3ab9c9b28,0x155185878,0x1150e363ea,0x2fa669481,0x1489bdb0e3,0x3011397b9,0x2fa0e9dc0,0x15ed46a9f2,0x3a4bc4d78,0x2fbeeb2f0,0x2306a6f64,0x13a0565d51,0x12e4df86ed,0x1204b1a223,0x13ae3a5cb7,0x149aa1c50e,0x3990e8e72] [(0,0x1020313111513080208060f0d02130802010202140b090f18100e08021904000c0b090017121203080107040c1a0a0108040c01161505)] = true := by
    decide +kernel
  exact solved_board h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem board8 : bGoal (bPacks[8]?.getD []) := by
  have h : checkBoard (bPacks[8]?.getD []) ⟨0x20,0x2200002200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040201001000000000000000000000000001e00000000000000000000000000000000000000000000000000000000000000000000000000001800c01c01800f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080020084000000000000000000000000000000000000000001e0000000000000000000000000000000000000000000001400094900000000000000000019f000000000000000000000000000000000000000000000000000000000001e000000000000000000000000000000000000000140a2120000000000150c6000000000000000000000000000000000000000000000000000000000000000000000000000000000e000000000000000000000000000000000000000000000000000000000000000,0xe0020084e0201001e20000221e00c95d1e00c01c1e0009493e00002201e0af9201e00f8001e0a21241e01001001ffc60001ff000001f0c60801e0084001dfc601959f21e1819f01c0159f2124039f00115950fe901950fe001c0af9215800fc981820f8414150d6922150c621940e21e1c00c95d9802c09c2340a23254201949,0xeeef77ff,0x23,0x2022ec10953802209434c0028234e01021380a449580903021c2c201435409049520c220933402085dc202083822a9003422ac004394a0043c220c088340cc018220ad409d80100a5d820028993802209c31000a43d4020480380d42103d008a4182e85058020d420393801159d80a4083d1020143580904531302084002e93043400d4480388930983d0900⟩ [0x144d28d3ac,0x1114c1ee41,0x3ab132580,0x13962f7477,0x37bfe4ca6,0x3a8ab1b31,0x60b8c0d2e,0x13b49a2533,0x63f16a244,0x1396b7e383,0x13962ce3f1,0x149373b954,0x144db4d9da,0x39c93bcc8,0x14464ba331,0x1118a2aa7a,0x105416d951,0x153203e2fb,0x43274ea8a,0x60b820cbd,0x122c86ecf,0x39d43aa4a,0x122575620,0x12bb949fa,0x138bb8466e,0x435310970,0x14461cf677,0x3ab0f8e5e,0x30502b07a,0x11f9416fad,0x15e78b907,0x434bff0c1,0x14466f8a85,0x110cdac2ea,0x12e44f095] [(0,0x10f0c0b21210c000e19201f1a1612050813131d11061b1c180d041e0a1517220703140916100201)] = true := by
    decide +kernel
  exact solved_board h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem board9 : bGoal (bPacks[9]?.getD []) := by
  have h : checkBoard (bPacks[9]?.getD []) ⟨0x27,0x880002104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006004200a03000000000000000000000000000000000000000000000000018060003c00100fe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005000024099000000000000000000000000000000000000000000000000001800000000000000000000000000000000000000000000000000000000500088c220000000000000000000000ff000000000000000000000000000000000000000000000000000000000000000000000000003c000000000000000000000000000000000000000000000000000000000000000000003870fc0000000000000000000000000000000000000000000000000000095330cc000000000000000000000000000000000000000f00000000000000000000000000000000000000000000000000000000000000000000000000000,0x1e010892a6fc02100501f800024099f1000042081e062233c83c0c000780780088c221f0000420801c00000000300fe000005fe00000003ffe7f99807ff0fc0c00ffe1f80061ff330fc0c3fc001e0007fccc33300ff00501802f5fffcc0a5c3ffe4400b87ffc02814aff86e80295ff0cc0a403f984540807f0264447af9fe6000f5f3fccca1c797e46143872fc8b0071e1f81888e1c3f04ac13a6e1fa18274cc3f0380c4467956018240f9a012a6e1ba22254cc733282144711f004224a9b,0x3bf2e5d77f,0x2c,0x9c9c1100023c908802a27200d8600ce30080c019c92b800039cc0008482820c994814d09dc00c1ec8011420202d0203a4b2580100540d419e0088ea928042022054293b0a6a0ce00008f2d400a20ca6000412918c020b01468a81056c0d2dc00ac00a620443b02110f23242294c81882e0b1080cc0a1621019801910aa86228678004614849c880c19e302060423910f802232a700104a75210021c1cc203958082106782228426a4454845419c2005a18b1114003d108900806a7a8184808450a4ec2cc2014d809926049c0833200da64460a18a0c88⟩ [0x60a796385,0x153af36b2b,0x520eb8eb8,0x153ba35a04,0x23a09a36f,0x2b604717f,0x20e7f5b9e,0x3990f0708,0x13497f0de0,0x322513913,0x2c2a3c507,0x12eb97c978,0x1021d2fd51,0x15a80ea4e2,0x29007f246,0x32c615035,0x33301c11f,0x3ae725492,0x131e743b46,0x3a9a41f9e,0x607c46982,0x13498cf1d2,0x28bc2ae55,0xf9abac91f,0x31b58577b,0x31c21e0d8,0x13509ca7d0,0x15a80fee7c,0x31b32a496,0x32c78a53b,0x23a09a4c6,0x1020cb91a4,0x2b69d08a4,0x60a841f8a,0x5d599af70,0x1028cbdee9,0x32c2f5761,0x109209f389,0xfab5ec034,0x3354e92e7,0x333963f2b,0x335a85539,0x30b0c5727,0x33394f591] [(0,0x116040e27091d1c1d1b14020b140f0f28192a2621002b0129090e2228151918182405051808201711100a0a001e04130c020d1f1207082312031a231125131b06)] = true := by
    decide +kernel
  exact solved_board h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem board10 : bGoal (bPacks[10]?.getD []) := by
  have h : checkBoard (bPacks[10]?.getD []) ⟨0x10,0x5001000000000000000000000000000000000000000000000000000000000000840400000000000000e000000000000000000000000000000000000021080a0200000000000000000000000000000000000000000000000003000000000000000000000000000000000000000c000000000000000000000000000000000000dc0000000000000000000000000000300000000000000000000000000000b30000000000000000000000000000000000000000c0000000000000000000000000000000,0xc404d001310870010e028c040b02230800ff00fc00f300ff21dc84dc0ab350b3,0xff7f,0x8,0x9900649015906006920848a4140a14a8⟩ [0x179c06bb,0x17b528a9,0xe4dd21c,0x12e04768,0xcb65089,0x16f8aa30,0x57281bd,0x122e8e55] [(0,0x10005030702060401)] = true := by
    decide +kernel
  exact solved_board h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem board11 : bGoal (bPacks[11]?.getD []) := by
  have h : checkBoard (bPacks[11]?.getD []) ⟨0x15,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000380000000000000000000000000000000000000000000000000300c0c300f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007000000000000000000000000000000a004d0000000000006f000000000000000000000000000000000000001c0000000000000000000000000142920000000b1900000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000,0x100000701a7b80c0dc009a1c2fa0e03c070a4807fc803f8001e3200ff91aef26c37830bbc92eb1f4358f81c2fa5c03ea8b1b5a8726e034f,0x16ddbf,0x19,0xc02ec5a1b02e0e0985590b6b00001f7280f89860d81f05469e082dc18325023183440193740f80a060d9930110d5c17501820078cd7c00815a42ec809464c4b7c00⟩ [0x17e51da6,0x219d3cb0,0x2197d9fd,0x642d3527,0x6a5c7296,0x7059a46f,0x6a75b0a7,0x72eeac0a,0x70faf3c2,0x53b974b6,0x72f19a5a,0x64f62874,0x6440f462,0x734b9e53,0x17fe3f94,0x7193b06b,0x5b51c8a5,0x633e56af,0x1eec667e,0x731b8d33,0x178f75c4,0x7195ff4a,0x1ee5383a,0x17b528a9,0x71bbb22f] [(0,0x10c0d0a04080906050e0e1417021601120f15181107100b130003)] = true := by
    decide +kernel
  exact solved_board h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem board12 : bGoal (bPacks[12]?.getD []) := by
  have h : checkBoard (bPacks[12]?.getD []) ⟨0x6,0x300000000000000000000010000000020000000000000003000000000000000000040000000000000080000000000000c0000000000400000000000000000000000000800000000000,0xc3030c0c3,0x3f,0x4,0x8914a1⟩ [0x55d1d4,0xabfd04,0xadc895,0x540643] [(0,0x103020100)] = true := by
    decide +kernel
  exact solved_board h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem board13 : bGoal (bPacks[13]?.getD []) := by
  have h : checkBoard (bPacks[13]?.getD []) ⟨0x0,0x0,0x0,0x0,0x1,0x0⟩ [0xc379b] [(0,0x100)] = true := by
    decide +kernel
  exact solved_board h

private theorem all_checked : ∀ B ∈ bPacks, bGoal B := by
  intro B h
  simp only [bPacks,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact board0
  · exact board1
  · exact board2
  · exact board3
  · exact board4
  · exact board5
  · exact board6
  · exact board7
  · exact board8
  · exact board9
  · exact board10
  · exact board11
  · exact board12
  · exact board13

end SevenOutside

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 :=
  SevenOutside.consequence SevenOutside.all_checked
