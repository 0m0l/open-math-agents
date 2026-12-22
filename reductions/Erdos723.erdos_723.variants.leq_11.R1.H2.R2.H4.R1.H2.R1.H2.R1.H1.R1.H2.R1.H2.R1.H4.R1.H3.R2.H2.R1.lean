import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R2
import Mathlib

/-!
The four-secants label all support points by their nonedges in the exterior graph.
Through the crossing of rows 0 and 1, the eight remaining support points pair off
on two-secants, and every pair has disjoint labels. Classify that perfect matching.
-/
-- Credit: @denstu473

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R2_H2_R1

open Finset
open OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R2

private abbrev Incidence := Fin 111 → Fin 111 → Bool
private abbrev Order := Fin 8 ↪ Fin 111

private def edge (a b : Fin 8) : Bool :=
  (0x2e69807 : ℕ).testBit (a.val * (15 - a.val) / 2 + b.val - a.val - 1)

private def Base (I : Incidence) (S : Finset (Fin 111)) (order : Order) : Prop :=
  (∀ l, (univ.filter fun p => I l p = true).card = 11) ∧
  (∀ p, (univ.filter fun l => I l p = true).card = 11) ∧
  (∀ l m, l ≠ m → ∃! p, I l p = true ∧ I m p = true) ∧
  (∀ p q, p ≠ q → ∃! l, I l p = true ∧ I l q = true) ∧
  S.card = 16 ∧
  (∀ l, (S.filter fun p => I l p = true).card ∈ ({0, 2, 4} : Finset ℕ)) ∧
  (∀ a, (S.filter fun p => I (order a) p = true).card = 4) ∧
  (∀ a b, a < b → ((∃ p, p ∉ S ∧ I (order a) p = true ∧ I (order b) p = true) ↔
    edge a b = true)) ∧
  (∀ p, p ∉ S → (univ.filter fun a : Fin 8 => I (order a) p = true).card ≤ 2)

private def cross (I : Incidence) (order : Order) (a b : Fin 8) (p : Fin 111) : Prop :=
  I (order a) p = true ∧ I (order b) p = true

private def on (I : Incidence) (x p q : Fin 111) : Prop :=
  ∃ l, I l x = true ∧ I l p = true ∧ I l q = true

private lemma cross_unique {I : Incidence} {S : Finset (Fin 111)} {order : Order}
    (base : Base I S order) {a b : Fin 8} (ab : a ≠ b) {p q : Fin 111}
    (hp : cross I order a b p) (hq : cross I order a b q) : p = q := by
  obtain ⟨_, _, u⟩ := base.2.2.1 _ _ (fun h => ab (order.injective h))
  exact (u p hp).trans (u q hq).symm

private lemma shape {I : Incidence} {S : Finset (Fin 111)} {order : Order}
    (base : Base I S order) (l : Fin 111) :
    (S.filter fun p => I l p = true).card = 0 ∨
    (S.filter fun p => I l p = true).card = 2 ∨
    (S.filter fun p => I l p = true).card = 4 := by
  simpa only [mem_insert, mem_singleton] using base.2.2.2.2.2.1 l

private lemma evenShape {I : Incidence} {S : Finset (Fin 111)} {order : Order}
    (base : Base I S order) (l : Fin 111) :
    2 ∣ (S.filter fun p => I l p = true).card ∧ (S.filter fun p => I l p = true).card ≤ 6 := by
  rcases shape base l with h | h | h <;> rw [h] <;> decide

private lemma allFour {I : Incidence} {S : Finset (Fin 111)} {order : Order}
    (base : Base I S order) {l : Fin 111} (h : (S.filter fun p => I l p = true).card = 4) :
    ∃ a, order a = l := by
  let F := univ.filter fun l : Fin 111 => (S.filter fun p => I l p = true).card = 4
  have count := (OrderTenCaseShapes.sixteen_even_line_counts I base.2.1 base.2.2.2.1
    S base.2.2.2.2.1 (evenShape base)).1
  change F.card + 3 * (univ.filter fun l => (S.filter fun p => I l p = true).card = 6).card = 8 at count
  have incl : univ.map order ⊆ F := by
    intro k hk
    obtain ⟨a, _, rfl⟩ := mem_map.mp hk
    exact mem_filter.mpr ⟨mem_univ _, base.2.2.2.2.2.2.1 a⟩
  have eq : univ.map order = F := eq_of_subset_of_card_le incl (by
    simp only [card_map, card_univ, Fintype.card_fin]
    omega)
  have hl : l ∈ F := mem_filter.mpr ⟨mem_univ _, h⟩
  rw [← eq] at hl
  obtain ⟨a, _, e⟩ := mem_map.mp hl
  exact ⟨a, e⟩

private lemma supportDegree {I : Incidence} {S : Finset (Fin 111)} {order : Order}
    (base : Base I S order) {p : Fin 111} (hp : p ∈ S) :
    (univ.filter fun a : Fin 8 => I (order a) p = true).card = 2 := by
  have h := OrderTenCaseShapes.sixteen_even_point_degrees I base.2.1 base.2.2.2.1
    S base.2.2.2.2.1 (evenShape base) p hp
  let through (k : ℕ) := univ.filter fun l : Fin 111 =>
    (S.filter fun q => I l q = true).card = k ∧ I l p = true
  have same : (univ.filter fun a : Fin 8 => I (order a) p = true).map order =
      through 4 := by
    ext l
    simp only [through, mem_filter, mem_univ, true_and]
    constructor
    · intro hl
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hl
      exact ⟨base.2.2.2.2.2.2.1 a, (mem_filter.mp ha).2⟩
    · rintro ⟨size, hit⟩
      obtain ⟨a, rfl⟩ := allFour base size
      exact mem_map.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, hit⟩, rfl⟩
  have convert (k : ℕ) := Finset.ext fun l =>
    (@OrderTenCaseShapes.mem_supportDegree I S k p l).trans
      (show _ ↔ l ∈ through k by
        change ((S.filter fun q => I l q = true).card = k ∧ I l p = true) ↔ _
        simp only [through, mem_filter, mem_univ, true_and])
  have zero : through 6 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro l hl
    have e := (mem_filter.mp hl).2.1
    rcases shape base l with a | a | a <;> omega
  rw [convert 4, convert 6, ← same, card_map, zero, card_empty] at h
  omega

private lemma supportCross {I : Incidence} {S : Finset (Fin 111)} {order : Order}
    (base : Base I S order) {a b : Fin 8} (ab : a < b) (no : edge a b = false) :
    ∃ p ∈ S, cross I order a b p := by
  obtain ⟨p, hp, _⟩ := base.2.2.1 _ _ (fun h => (ne_of_lt ab) (order.injective h))
  refine ⟨p, ?_, hp⟩
  by_contra outside
  have yes := (base.2.2.2.2.2.2.2.1 a b ab).mp ⟨p, outside, hp⟩
  simp [no] at yes

private lemma labels {I : Incidence} {S : Finset (Fin 111)} {order : Order}
    (base : Base I S order) {p : Fin 111} (hp : p ∈ S) :
    ∃ a b : Fin 8, a < b ∧ edge a b = false ∧
      ∀ j, I (order j) p = true ↔ j = a ∨ j = b := by
  obtain ⟨a, b, ne, eq⟩ := card_eq_two.mp (supportDegree base hp)
  have same (j : Fin 8) : I (order j) p = true ↔ j = a ∨ j = b := by
    have h := Finset.ext_iff.mp eq j
    simpa only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton] using h
  suffices claim : ∀ a b : Fin 8, a < b →
      (∀ j, I (order j) p = true ↔ j = a ∨ j = b) → edge a b = false by
    rcases lt_or_gt_of_ne ne with ab | ba
    · exact ⟨a,b,ab,claim a b ab same,same⟩
    · have flipped (j : Fin 8) := (same j).trans or_comm
      exact ⟨b,a,ba,claim b a ba flipped,flipped⟩
  intro u v uv h
  cases e : edge u v
  · rfl
  · obtain ⟨q,hq,out⟩ := (base.2.2.2.2.2.2.2.1 u v uv).mpr e
    have eq := cross_unique base (ne_of_lt uv) ⟨(h u).mpr (Or.inl rfl), (h v).mpr (Or.inr rfl)⟩ out
    exact (hq (eq ▸ hp)).elim

private def left (i : Fin 8) : Fin 8 := ([2,2,2,3,3,4,5,6] : List (Fin 8))[i.val]!
private def right (i : Fin 8) : Fin 8 := ([3,4,6,5,6,7,7,7] : List (Fin 8))[i.val]!

private def Named (I : Incidence) (S : Finset (Fin 111)) (order : Order)
    (x : Fin 111) (p : Fin 8 → Fin 111) : Prop :=
  x ∉ S ∧ cross I order 0 1 x ∧ ∀ i, p i ∈ S ∧ cross I order (left i) (right i) (p i)

private lemma names {I : Incidence} {S : Finset (Fin 111)} {order : Order}
    (base : Base I S order) : ∃ x p, Named I S order x p := by
  obtain ⟨x, hx, crossX⟩ := (base.2.2.2.2.2.2.2.1 0 1 (by decide)).mpr (by decide)
  have supply (i : Fin 8) : ∃ p ∈ S, cross I order (left i) (right i) p :=
    supportCross base ((by decide : ∀ i : Fin 8, left i < right i) i)
      ((by decide : ∀ i : Fin 8, edge (left i) (right i) = false) i)
  choose p hp hc using supply
  exact ⟨x,p,hx,crossX,fun i => ⟨hp i,hc i⟩⟩

private lemma exactLabels {I : Incidence} {S : Finset (Fin 111)} {order : Order}
    {x : Fin 111} {p : Fin 8 → Fin 111} (base : Base I S order) (n : Named I S order x p)
    (i a : Fin 8) : I (order a) (p i) = true ↔ a = left i ∨ a = right i := by
  let Q := univ.filter fun j : Fin 8 => I (order j) (p i) = true
  have hlr := (by decide : ∀ i : Fin 8, left i ≠ right i) i
  have sub : ({left i, right i} : Finset (Fin 8)) ⊆ Q := by
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact mem_filter.mpr ⟨mem_univ _, (n.2.2 i).2.1⟩
    · obtain rfl := mem_singleton.mp hj
      exact mem_filter.mpr ⟨mem_univ _, (n.2.2 i).2.2⟩
  have eq := eq_of_subset_of_card_le sub (by rw [card_pair hlr]; exact (supportDegree base (n.2.2 i).1).le)
  have h := Finset.ext_iff.mp eq a
  simpa only [Q, mem_insert, mem_singleton, mem_filter, mem_univ, true_and] using h.symm

private lemma distinct {I : Incidence} {S : Finset (Fin 111)} {order : Order}
    {x : Fin 111} {p : Fin 8 → Fin 111} (base : Base I S order) (n : Named I S order x p)
    {i j : Fin 8} (ij : i ≠ j) : p i ≠ p j := by
  intro eq
  have h₁ := (exactLabels base n j (left i)).mp (eq ▸ (n.2.2 i).2.1)
  have h₂ := (exactLabels base n j (right i)).mp (eq ▸ (n.2.2 i).2.2)
  exact (by decide : ∀ i j : Fin 8, i ≠ j → (left i = left j ∨ left i = right j) →
    (right i = left j ∨ right i = right j) → False) i j ij h₁ h₂

private lemma pencilLine {I : Incidence} {S : Finset (Fin 111)} {order : Order}
    {x : Fin 111} {p : Fin 8 → Fin 111} (base : Base I S order) (n : Named I S order x p)
    {i : Fin 8} {l : Fin 111} (hx : I l x = true) (hp : I l (p i) = true) :
    (S.filter fun t => I l t = true).card = 2 := by
  have noMark (a : Fin 8) (ha : I (order a) x = true) : a = 0 ∨ a = 1 := by
    let Q := univ.filter fun j : Fin 8 => I (order j) x = true
    have sub : ({0,1} : Finset (Fin 8)) ⊆ Q := by
      intro j hj
      simp only [mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _, n.2.1.1⟩
      · exact mem_filter.mpr ⟨mem_univ _, n.2.1.2⟩
    have eq := eq_of_subset_of_card_le sub (by
      rw [card_pair (by decide : (0 : Fin 8) ≠ 1)]
      exact base.2.2.2.2.2.2.2.2 x n.1)
    have h : a ∈ Q := mem_filter.mpr ⟨mem_univ _, ha⟩
    rw [← eq] at h
    simpa only [mem_insert, mem_singleton] using h
  rcases shape base l with h | h | h
  · have positive : 0 < (S.filter fun t => I l t = true).card :=
      card_pos.mpr ⟨p i, mem_filter.mpr ⟨(n.2.2 i).1,hp⟩⟩
    omega
  · exact h
  · obtain ⟨a, rfl⟩ := allFour base h
    have impossible := (exactLabels base n i a).mp hp
    exact ((by decide : ∀ i a : Fin 8, (a = 0 ∨ a = 1) →
      (a = left i ∨ a = right i) → False) i a (noMark a hx) impossible).elim

private abbrev compatible (i j : Fin 8) : Prop :=
  left i ≠ left j ∧ left i ≠ right j ∧ right i ≠ left j ∧ right i ≠ right j

private lemma mate {I : Incidence} {S : Finset (Fin 111)} {order : Order}
    {x : Fin 111} {p : Fin 8 → Fin 111} (base : Base I S order) (n : Named I S order x p)
    (i : Fin 8) : ∃ j, compatible i j ∧ on I x (p i) (p j) := by
  have ne : x ≠ p i := fun e => n.1 (e.symm ▸ (n.2.2 i).1)
  obtain ⟨l, ⟨hx, hi⟩, unique⟩ := base.2.2.2.1 x (p i) ne
  let Q := S.filter fun q => I l q = true
  have hQ : Q.card = 2 := pencilLine base n hx hi
  have pin : p i ∈ Q := mem_filter.mpr ⟨(n.2.2 i).1,hi⟩
  obtain ⟨q, hq⟩ := card_eq_one.mp (show (Q.erase (p i)).card = 1 by rw [card_erase_of_mem pin, hQ])
  have part := mem_erase.mp (show q ∈ Q.erase (p i) by simp [hq])
  have qS := (mem_filter.mp part.2).1
  have ql := (mem_filter.mp part.2).2
  obtain ⟨a,b,ab,no,hits⟩ := labels base qS
  have avoid (j : Fin 8) (hj : j = 0 ∨ j = 1) : I (order j) q ≠ true := by
    intro h
    have xj : I (order j) x = true := by
      rcases hj with rfl | rfl
      · exact n.2.1.1
      · exact n.2.1.2
    obtain ⟨_, _, uq⟩ := base.2.2.2.1 x q (fun e => n.1 (e.symm ▸ qS))
    have eq := (uq l ⟨hx,ql⟩).trans (uq (order j) ⟨xj,h⟩).symm
    have impossible := (exactLabels base n i j).mp (eq ▸ hi)
    exact (by decide : ∀ i j : Fin 8, (j = 0 ∨ j = 1) →
      (j = left i ∨ j = right i) → False) i j hj impossible
  have aok : a ≠ 0 ∧ a ≠ 1 := ⟨fun h => avoid a (Or.inl h) ((hits a).mpr (Or.inl rfl)),
    fun h => avoid a (Or.inr h) ((hits a).mpr (Or.inl rfl))⟩
  have bok : b ≠ 0 ∧ b ≠ 1 := ⟨fun h => avoid b (Or.inl h) ((hits b).mpr (Or.inr rfl)),
    fun h => avoid b (Or.inr h) ((hits b).mpr (Or.inr rfl))⟩
  have select : ∀ a b : Fin 8, a < b → edge a b = false → a ≠ 0 → a ≠ 1 →
      b ≠ 0 → b ≠ 1 → ∃ j : Fin 8, left j = a ∧ right j = b := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide
  obtain ⟨j, jl, jr⟩ := select a b ab no aok.1 aok.2 bok.1 bok.2
  have qj : q = p j := cross_unique base (ne_of_lt ab)
    ⟨(hits a).mpr (Or.inl rfl), (hits b).mpr (Or.inr rfl)⟩
    (by simpa only [cross,jl,jr] using (n.2.2 j).2)
  have apart (u : Fin 8) (hiu : I (order u) (p i) = true) (hju : I (order u) q = true) : False := by
    obtain ⟨_,_,uq⟩ := base.2.2.2.1 q (p i) part.1
    have eq := (uq l ⟨ql,hi⟩).trans (uq (order u) ⟨hju,hiu⟩).symm
    have size := pencilLine base n hx hi
    rw [eq, base.2.2.2.2.2.2.1] at size
    omega
  refine ⟨j, ⟨?_,?_,?_,?_⟩, l, hx, hi, qj ▸ ql⟩
  · intro e
    exact apart _ (n.2.2 i).2.1 (qj.symm ▸ e.symm ▸ (n.2.2 j).2.1)
  · intro e
    exact apart _ (n.2.2 i).2.1 (qj.symm ▸ e.symm ▸ (n.2.2 j).2.2)
  · intro e
    exact apart _ (n.2.2 i).2.2 (qj.symm ▸ e.symm ▸ (n.2.2 j).2.1)
  · intro e
    exact apart _ (n.2.2 i).2.2 (qj.symm ▸ e.symm ▸ (n.2.2 j).2.2)

private lemma flip {I : Incidence} {x p q : Fin 111} : on I x p q → on I x q p := by
  rintro ⟨l,hx,hp,hq⟩
  exact ⟨l,hx,hq,hp⟩

private lemma clash {I : Incidence} {S : Finset (Fin 111)} {order : Order}
    {x : Fin 111} {p : Fin 8 → Fin 111} (base : Base I S order) (n : Named I S order x p)
    {i j k : Fin 8} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (one : on I x (p i) (p j)) (two : on I x (p i) (p k)) : False := by
  obtain ⟨l,hx,hi,hj⟩ := one
  obtain ⟨m,hx',hi',hk⟩ := two
  have ne : x ≠ p i := fun e => n.1 (e.symm ▸ (n.2.2 i).1)
  obtain ⟨_,_,u⟩ := base.2.2.2.1 x (p i) ne
  have eq := (u l ⟨hx,hi⟩).trans (u m ⟨hx',hi'⟩).symm
  subst m
  have sub : ({p i, p j, p k} : Finset (Fin 111)) ⊆ S.filter (fun t => I l t = true) := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨(n.2.2 i).1,hi⟩
    · exact mem_filter.mpr ⟨(n.2.2 j).1,hj⟩
    · exact mem_filter.mpr ⟨(n.2.2 k).1,hk⟩
  have h := card_le_card sub
  simp [distinct base n ij, distinct base n ik, distinct base n jk, pencilLine base n hx hi] at h

private def Marked (I : Incidence) (order : Order) : Prop :=
  ∃ x u v, cross I order 0 1 x ∧ cross I order 2 3 u ∧ cross I order 4 7 v ∧ on I x u v

private lemma marked_iff {I : Incidence} {S : Finset (Fin 111)} {order : Order}
    {x : Fin 111} {p : Fin 8 → Fin 111} (base : Base I S order) (n : Named I S order x p) :
    Marked I order ↔ on I x (p 0) (p 5) := by
  constructor
  · rintro ⟨y,u,v,hy,hu,hv,line⟩
    have ey := cross_unique base (by decide : (0 : Fin 8) ≠ 1) hy n.2.1
    have eu := cross_unique base (by decide : (2 : Fin 8) ≠ 3) hu (n.2.2 0).2
    have ev := cross_unique base (by decide : (4 : Fin 8) ≠ 7) hv (n.2.2 5).2
    exact ey ▸ eu ▸ ev ▸ line
  · intro h
    exact ⟨x,p 0,p 5,n.2.1,(n.2.2 0).2,(n.2.2 5).2,h⟩

private def rowFlip : Equiv.Perm (Fin 8) := Equiv.swap 2 3 * Equiv.swap 4 5
private def pointFlip : Fin 8 → Fin 8 := fun i =>
  ([0,3,4,1,2,6,5,7] : List (Fin 8))[i.val]!

private def flipOrder (order : Order) : Order := rowFlip.toEmbedding.trans order

private lemma flipBase {I : Incidence} {S : Finset (Fin 111)} {order : Order}
    (base : Base I S order) : Base I S (flipOrder order) := by
  obtain ⟨rows,cols,meets,joins,cardS,shape,four,graph,sparse⟩ := base
  refine ⟨rows,cols,meets,joins,cardS,shape,fun a => four (rowFlip a),?_,?_⟩
  · have g (a b : Fin 8) (ab : a ≠ b) :
        (∃ p, p ∉ S ∧ I (order a) p = true ∧ I (order b) p = true) ↔
          edge (min a b) (max a b) = true := by
      rcases lt_or_gt_of_ne ab with h | h
      · simpa only [min_eq_left h.le, max_eq_right h.le] using graph a b h
      · rw [min_eq_right h.le, max_eq_left h.le, ← graph b a h]
        constructor <;> rintro ⟨p,hp,ha,hb⟩ <;> exact ⟨p,hp,hb,ha⟩
    intro a b ab
    change (∃ p, p ∉ S ∧ I (order (rowFlip a)) p = true ∧ I (order (rowFlip b)) p = true) ↔
      edge a b = true
    rw [g _ _ (fun h => (ne_of_lt ab) (rowFlip.injective h))]
    have masks : ∀ a b : Fin 8, a < b →
        edge (min (rowFlip a) (rowFlip b)) (max (rowFlip a) (rowFlip b)) = edge a b := by
      intro a b
      fin_cases a <;> fin_cases b <;> decide
    rw [masks a b ab]
  · intro p hp
    change (univ.filter fun a : Fin 8 => I (order (rowFlip a)) p = true).card ≤ 2
    have mapped := Finset.filter_map (s := (univ : Finset (Fin 8)))
      (p := fun a => I (order a) p = true) (f := rowFlip.toEmbedding)
    rw [Finset.map_univ_equiv] at mapped
    have bound := sparse p hp
    rw [mapped, Finset.card_map] at bound
    exact bound

private lemma flipNamed {I : Incidence} {S : Finset (Fin 111)} {order : Order}
    {x : Fin 111} {p : Fin 8 → Fin 111} (n : Named I S order x p) :
    Named I S (flipOrder order) x (p ∘ pointFlip) := by
  refine ⟨n.1,n.2.1,?_⟩
  intro i
  have hp := n.2.2 (pointFlip i)
  refine ⟨hp.1,?_⟩
  change cross I order (rowFlip (left i)) (rowFlip (right i)) (p (pointFlip i))
  have orientation : ∀ i : Fin 8,
      (rowFlip (left i) = left (pointFlip i) ∧ rowFlip (right i) = right (pointFlip i)) ∨
      (rowFlip (left i) = right (pointFlip i) ∧ rowFlip (right i) = left (pointFlip i)) := by decide
  rcases orientation i with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · rw [hl,hr]
    exact hp.2
  · rw [hl,hr]
    exact ⟨hp.2.2,hp.2.1⟩

private lemma choices0 {I : Incidence} {S : Finset (Fin 111)} {order : Order}
    {x : Fin 111} {p : Fin 8 → Fin 111} (base : Base I S order) (n : Named I S order x p) :
    on I x (p 0) (p 5) ∨ on I x (p 0) (p 6) ∨ on I x (p 0) (p 7) := by
  obtain ⟨j, c, h⟩ := mate base n 0
  have opts : ∀ j : Fin 8, compatible 0 j → j = 5 ∨ j = 6 ∨ j = 7 := by
    intro j
    fin_cases j <;> decide
  rcases opts j c with rfl | rfl | rfl
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (h))

private lemma choices1 {I : Incidence} {S : Finset (Fin 111)} {order : Order}
    {x : Fin 111} {p : Fin 8 → Fin 111} (base : Base I S order) (n : Named I S order x p) :
    on I x (p 1) (p 3) ∨ on I x (p 1) (p 4) ∨ on I x (p 1) (p 6) ∨ on I x (p 1) (p 7) := by
  obtain ⟨j, c, h⟩ := mate base n 1
  have opts : ∀ j : Fin 8, compatible 1 j → j = 3 ∨ j = 4 ∨ j = 6 ∨ j = 7 := by
    intro j
    fin_cases j <;> decide
  rcases opts j c with rfl | rfl | rfl | rfl
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (h)))

private lemma choices2 {I : Incidence} {S : Finset (Fin 111)} {order : Order}
    {x : Fin 111} {p : Fin 8 → Fin 111} (base : Base I S order) (n : Named I S order x p) :
    on I x (p 2) (p 3) ∨ on I x (p 2) (p 5) ∨ on I x (p 2) (p 6) := by
  obtain ⟨j, c, h⟩ := mate base n 2
  have opts : ∀ j : Fin 8, compatible 2 j → j = 3 ∨ j = 5 ∨ j = 6 := by
    intro j
    fin_cases j <;> decide
  rcases opts j c with rfl | rfl | rfl
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (h))

private lemma choices3 {I : Incidence} {S : Finset (Fin 111)} {order : Order}
    {x : Fin 111} {p : Fin 8 → Fin 111} (base : Base I S order) (n : Named I S order x p) :
    on I x (p 3) (p 1) ∨ on I x (p 3) (p 2) ∨ on I x (p 3) (p 5) ∨ on I x (p 3) (p 7) := by
  obtain ⟨j, c, h⟩ := mate base n 3
  have opts : ∀ j : Fin 8, compatible 3 j → j = 1 ∨ j = 2 ∨ j = 5 ∨ j = 7 := by
    intro j
    fin_cases j <;> decide
  rcases opts j c with rfl | rfl | rfl | rfl
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (h)))

private lemma choices4 {I : Incidence} {S : Finset (Fin 111)} {order : Order}
    {x : Fin 111} {p : Fin 8 → Fin 111} (base : Base I S order) (n : Named I S order x p) :
    on I x (p 4) (p 1) ∨ on I x (p 4) (p 5) ∨ on I x (p 4) (p 6) := by
  obtain ⟨j, c, h⟩ := mate base n 4
  have opts : ∀ j : Fin 8, compatible 4 j → j = 1 ∨ j = 5 ∨ j = 6 := by
    intro j
    fin_cases j <;> decide
  rcases opts j c with rfl | rfl | rfl
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (h))

private lemma choices5 {I : Incidence} {S : Finset (Fin 111)} {order : Order}
    {x : Fin 111} {p : Fin 8 → Fin 111} (base : Base I S order) (n : Named I S order x p) :
    on I x (p 5) (p 0) ∨ on I x (p 5) (p 2) ∨ on I x (p 5) (p 3) ∨ on I x (p 5) (p 4) := by
  obtain ⟨j, c, h⟩ := mate base n 5
  have opts : ∀ j : Fin 8, compatible 5 j → j = 0 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by
    intro j
    fin_cases j <;> decide
  rcases opts j c with rfl | rfl | rfl | rfl
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (h)))

private lemma choices6 {I : Incidence} {S : Finset (Fin 111)} {order : Order}
    {x : Fin 111} {p : Fin 8 → Fin 111} (base : Base I S order) (n : Named I S order x p) :
    on I x (p 6) (p 0) ∨ on I x (p 6) (p 1) ∨ on I x (p 6) (p 2) ∨ on I x (p 6) (p 4) := by
  obtain ⟨j, c, h⟩ := mate base n 6
  have opts : ∀ j : Fin 8, compatible 6 j → j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 4 := by
    intro j
    fin_cases j <;> decide
  rcases opts j c with rfl | rfl | rfl | rfl
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (h)))

private def Pattern1 (I : Incidence) (_order : Order) (x : Fin 111) (p : Fin 8 → Fin 111) : Prop :=
  (on I x (p 0) (p 6) ∧ on I x (p 1) (p 4) ∧ on I x (p 2) (p 5) ∧ on I x (p 3) (p 7)) ∨
  (on I x (p 0) (p 6) ∧ on I x (p 1) (p 7) ∧ on I x (p 2) (p 3) ∧ on I x (p 4) (p 5))

private def Pattern2 (I : Incidence) (_order : Order) (x : Fin 111) (p : Fin 8 → Fin 111) : Prop :=
  (on I x (p 0) (p 7) ∧ on I x (p 1) (p 3) ∧ on I x (p 2) (p 5) ∧ on I x (p 4) (p 6)) ∨
  (on I x (p 0) (p 7) ∧ on I x (p 1) (p 3) ∧ on I x (p 2) (p 6) ∧ on I x (p 4) (p 5)) ∨
  (on I x (p 0) (p 7) ∧ on I x (p 1) (p 4) ∧ on I x (p 2) (p 6) ∧ on I x (p 3) (p 5))

def H1 : Prop := ∀ (incidence : Incidence) (S : Finset (Fin 111))
  (order : Order) (x : Fin 111) (p : Fin 8 → Fin 111),
  Base incidence S order → Named incidence S order x p → Pattern1 incidence order x p → False

def H2 : Prop := ∀ (incidence : Incidence) (S : Finset (Fin 111))
  (order : Order) (x : Fin 111) (p : Fin 8 → Fin 111),
  Base incidence S order → Named incidence S order x p → Pattern2 incidence order x p → False

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R2.H2 := by
  intro h1 h2
  rintro ⟨incidence,S,order,rows,cols,meets,joins,cardS,shape,four,graph,sparse,marked⟩
  have base : Base incidence S order := ⟨rows,cols,meets,joins,cardS,shape,four,graph,sparse⟩
  obtain ⟨x,p,named⟩ := names base
  have forbid : ¬ on incidence x (p 0) (p 5) := by
    intro h
    obtain ⟨y,u,v,hy,hu,hv,l,ly,lu,lv⟩ := (marked_iff base named).mpr h
    exact marked ⟨y,u,v,l,hy.1,hy.2,hu.1,hu.2,hv.1,hv.2,ly,lu,lv⟩
  rcases choices0 base named with m0_5 | m0_6 | m0_7
  · exact forbid m0_5
  · rcases choices2 base named with m2_3 | m2_5 | m2_6
    · rcases choices5 base named with m5_0 | m5_2 | m5_3 | m5_4
      · exact forbid (flip m5_0)
      · exact clash base named (by decide) (by decide) (by decide) (flip m5_2) m2_3
      · exact clash base named (by decide) (by decide) (by decide) (flip m5_3) (flip m2_3)
      · rcases choices1 base named with m1_3 | m1_4 | m1_6 | m1_7
        · exact clash base named (by decide) (by decide) (by decide) (flip m1_3) (flip m2_3)
        · exact clash base named (by decide) (by decide) (by decide) (flip m1_4) (flip m5_4)
        · exact clash base named (by decide) (by decide) (by decide) (flip m1_6) (flip m0_6)
        · exact h1 incidence S order x p base named (Or.inr (⟨m0_6, m1_7, m2_3, (flip m5_4)⟩))
    · rcases choices4 base named with m4_1 | m4_5 | m4_6
      · rcases choices3 base named with m3_1 | m3_2 | m3_5 | m3_7
        · exact clash base named (by decide) (by decide) (by decide) (flip m3_1) (flip m4_1)
        · exact clash base named (by decide) (by decide) (by decide) (flip m3_2) m2_5
        · exact clash base named (by decide) (by decide) (by decide) (flip m3_5) (flip m2_5)
        · exact h1 incidence S order x p base named (Or.inl ⟨m0_6, (flip m4_1), m2_5, m3_7⟩)
      · exact clash base named (by decide) (by decide) (by decide) (flip m4_5) (flip m2_5)
      · exact clash base named (by decide) (by decide) (by decide) (flip m4_6) (flip m0_6)
    · exact clash base named (by decide) (by decide) (by decide) (flip m2_6) (flip m0_6)
  · rcases choices1 base named with m1_3 | m1_4 | m1_6 | m1_7
    · rcases choices2 base named with m2_3 | m2_5 | m2_6
      · exact clash base named (by decide) (by decide) (by decide) (flip m2_3) (flip m1_3)
      · rcases choices4 base named with m4_1 | m4_5 | m4_6
        · exact clash base named (by decide) (by decide) (by decide) (flip m4_1) m1_3
        · exact clash base named (by decide) (by decide) (by decide) (flip m4_5) (flip m2_5)
        · exact h2 incidence S order x p base named (Or.inl ⟨m0_7, m1_3, m2_5, m4_6⟩)
      · rcases choices4 base named with m4_1 | m4_5 | m4_6
        · exact clash base named (by decide) (by decide) (by decide) (flip m4_1) m1_3
        · exact h2 incidence S order x p base named (Or.inr (Or.inl ⟨m0_7, m1_3, m2_6, m4_5⟩))
        · exact clash base named (by decide) (by decide) (by decide) (flip m4_6) (flip m2_6)
    · rcases choices6 base named with m6_0 | m6_1 | m6_2 | m6_4
      · exact clash base named (by decide) (by decide) (by decide) (flip m6_0) m0_7
      · exact clash base named (by decide) (by decide) (by decide) (flip m6_1) m1_4
      · rcases choices3 base named with m3_1 | m3_2 | m3_5 | m3_7
        · exact clash base named (by decide) (by decide) (by decide) (flip m3_1) m1_4
        · exact clash base named (by decide) (by decide) (by decide) (flip m3_2) (flip m6_2)
        · exact h2 incidence S order x p base named (Or.inr (Or.inr (⟨m0_7, m1_4, (flip m6_2), m3_5⟩)))
        · exact clash base named (by decide) (by decide) (by decide) (flip m3_7) (flip m0_7)
      · exact clash base named (by decide) (by decide) (by decide) (flip m6_4) (flip m1_4)
    · rcases choices4 base named with m4_1 | m4_5 | m4_6
      · exact clash base named (by decide) (by decide) (by decide) (flip m4_1) m1_6
      · rcases choices2 base named with m2_3 | m2_5 | m2_6
        · exact h2 incidence S (flipOrder order) x (p ∘ pointFlip) (flipBase base) (flipNamed named) (Or.inr (Or.inr (⟨m0_7, (flip m2_3), m4_5, m1_6⟩)))
        · exact clash base named (by decide) (by decide) (by decide) (flip m2_5) (flip m4_5)
        · exact clash base named (by decide) (by decide) (by decide) (flip m2_6) (flip m1_6)
      · exact clash base named (by decide) (by decide) (by decide) (flip m4_6) (flip m1_6)
    · exact clash base named (by decide) (by decide) (by decide) (flip m1_7) (flip m0_7)

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R2_H2_R1
