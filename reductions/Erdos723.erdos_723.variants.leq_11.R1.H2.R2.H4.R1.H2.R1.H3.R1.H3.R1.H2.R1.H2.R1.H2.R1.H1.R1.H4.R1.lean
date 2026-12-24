import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H4.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H4
-- Credit: @denstu473

/-!
Determine the exterior support of the fifth 3-secant from its unique intersections
with the preceding four 3-secants and the six heavy lines. The unused exterior
points form a single packing class, so the line size forces its remaining support.
-/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1

open Finset
open scoped Classical

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev Model := Rows → Points → Bool

private abbrev T (M : Model) (b : Fin 37) := M (.inr (.inl b))

private abbrev D (p : Fin 19) : Finset (Fin 6) :=
  (([[0,1,2,3],[0,4,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],
    [0],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset

private abbrev g (c : Fin 68) : Fin 19 :=
  ((List.finRange 19).flatMap fun p => List.replicate ((D p).card + 2) p)[c.val]!

private abbrev ext0 (q : Fin 92) : Prop := 36 ≤ q.val ∧ q.val < 44

private abbrev ext1 (q : Fin 92) : Prop := q.val = 18 ∨ q.val = 36 ∨ (44 ≤ q.val ∧ q.val < 50)

private abbrev ext2 (q : Fin 92) : Prop := q.val = 12 ∨ q.val = 37 ∨ (50 ≤ q.val ∧ q.val < 56)

private abbrev ext3 (q : Fin 92) : Prop := q.val = 6 ∨ q.val = 38 ∨ (56 ≤ q.val ∧ q.val < 62)

private abbrev bucket (q : Fin 92) : Nat := if q.val < 36 then q.val / 6 else 6

private abbrev Same (q r : Fin 92) : Prop :=
  bucket q = bucket r ∧ (ext0 q ↔ ext0 r) ∧ (ext1 q ↔ ext1 r) ∧
  (ext2 q ↔ ext2 r) ∧ (ext3 q ↔ ext3 r) ∧
  (q = 0 ↔ r = 0) ∧ (q = 19 ↔ r = 19) ∧ (q = 39 ↔ r = 39)

private abbrev Base (M : Model) : Prop :=
  (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
  (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
  (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
  (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
  (∀ b : Fin 37, (univ.filter fun p : Fin 19 => T M b (.inl p) = true).card = 3) ∧
  (∀ p : Fin 19, (univ.filter fun b : Fin 37 => T M b (.inl p) = true).card + 2*(D p).card = 9) ∧
  (∀ q : Fin 92, (univ.filter fun b : Fin 37 => T M b (.inr q) = true).card = if q.val < 36 then 2 else 4) ∧
  (∀ a p, M (.inl a) (.inl p) = decide (a ∈ D p)) ∧
  (∀ a q, M (.inl a) (.inr q) = decide (q.val < 36 ∧ q.val / 6 = a.val)) ∧
  (∀ c p, M (.inr (.inr c)) (.inl p) = decide (g c = p)) ∧
  (∀ p, T M 0 (.inl p) = decide (p = 0 ∨ p = 17 ∨ p = 18)) ∧
  (∀ p, T M 1 (.inl p) = decide (p = 1 ∨ p = 11 ∨ p = 13)) ∧
  (∀ p, T M 2 (.inl p) = decide (p = 1 ∨ p = 12 ∨ p = 15)) ∧
  (∀ p, T M 3 (.inl p) = decide (p = 1 ∨ p = 14 ∨ p = 16)) ∧
  (∀ q, T M 0 (.inr q) = decide (ext0 q)) ∧
  (∀ q, T M 1 (.inr q) = decide (ext1 q)) ∧
  (∀ q, T M 2 (.inr q) = decide (ext2 q)) ∧
  (∀ q, T M 3 (.inr q) = decide (ext3 q))

private abbrev Leaf (M : Model) : Prop :=
  (∀ p, T M 4 (.inl p) = decide (p = 2 ∨ p = 5 ∨ p = 8)) ∧
  (T M 4 (.inr 18) = true ∨ T M 4 (.inr 19) = true) ∧
  (T M 4 (.inr 36) = true ∨ T M 4 (.inr 37) = true ∨ T M 4 (.inr 38) = true)

private abbrev Packed (M : Model) : Prop :=
  ∀ q r : Fin 92, Same q r → q < r → T M 4 (.inr r) = true → T M 4 (.inr q) = true

private abbrev Triple (M : Model) (p q r : Fin 19) : Prop :=
  ∃ b : Fin 37, T M b (.inl p) = true ∧ T M b (.inl q) = true ∧ T M b (.inl r) = true

private theorem same_point {M : Model}
    (meet : ∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true)
    {l m : Rows} (ne : l ≠ m) {p q : Points}
    (lp : M l p = true) (mp : M m p = true)
    (lq : M l q = true) (mq : M m q = true) : p = q := by
  obtain ⟨_, _, unique⟩ := meet l m ne
  exact (unique p ⟨lp, mp⟩).trans (unique q ⟨lq, mq⟩).symm

private theorem card_filter_sum {α β : Type} [Fintype α] [Fintype β]
    (P : α ⊕ β → Prop) [DecidablePred P] :
    (univ.filter P).card =
      (univ.filter fun a : α => P (.inl a)).card +
      (univ.filter fun b : β => P (.inr b)).card := by
  have eq : (univ.filter P) =
      ((univ.filter fun a : α => P (.inl a)).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
       (univ.filter fun b : β => P (.inr b)).map ⟨Sum.inr, Sum.inr_injective⟩) := by
    ext x
    cases x <;> simp
  rw [eq, card_union_of_disjoint, card_map, card_map]
  simp [disjoint_left]

private abbrev Support (M : Model) : Finset (Fin 92) :=
  univ.filter fun q => T M 4 (.inr q) = true

private theorem support_card {M : Model}
    (rows : ∀ l, (univ.filter fun p => M l p = true).card = 11)
    (inner : ∀ p, T M 4 (.inl p) = decide (p = 2 ∨ p = 5 ∨ p = 8)) :
    (Support M).card = 8 := by
  have h := rows (.inr (.inl 4))
  rw [card_filter_sum] at h
  simp only [inner] at h
  have three : (univ.filter fun p : Fin 19 => decide (p = 2 ∨ p = 5 ∨ p = 8) = true).card = 3 := by decide
  change _ + (Support M).card = 11 at h
  omega

private theorem exterior_meet {M : Model}
    (meet : ∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true)
    (inner : ∀ p, T M 4 (.inl p) = decide (p = 2 ∨ p = 5 ∨ p = 8))
    {b : Fin 37} (ne : b ≠ 4)
    {P : Fin 19 → Prop} [DecidablePred P]
    (other : ∀ p, T M b (.inl p) = decide (P p))
    (no2 : ¬ P 2) (no5 : ¬ P 5) (no8 : ¬ P 8)
    {E : Fin 92 → Prop} [DecidablePred E]
    (outside : ∀ q, T M b (.inr q) = decide (E q)) :
    ∃ q, T M 4 (.inr q) = true ∧ E q := by
  obtain ⟨p, ⟨hp, hb⟩, _⟩ := meet (.inr (.inl 4)) (.inr (.inl b))
    (fun h => ne (Sum.inl.inj (Sum.inr.inj h)).symm)
  rcases p with p | q
  · change T M 4 (.inl p) = true at hp
    change T M b (.inl p) = true at hb
    rw [inner, decide_eq_true_eq] at hp
    rw [other, decide_eq_true_eq] at hb
    rcases hp with rfl | rfl | rfl
    · exact (no2 hb).elim
    · exact (no5 hb).elim
    · exact (no8 hb).elim
  · exact ⟨q, hp, decide_eq_true_eq.mp ((outside q).symm.trans hb)⟩

private theorem canonical {M : Model} (packed : Packed M) {q r : Fin 92}
    (hit : T M 4 (.inr q) = true) (same : Same r q) (le : r ≤ q) :
    T M 4 (.inr r) = true := by
  rcases lt_or_eq_of_le le with h | rfl
  · exact packed _ _ same h hit
  · exact hit

private theorem tail_same {q r : Fin 92} (hq : 62 ≤ q.val) (hr : 62 ≤ r.val) :
    Same r q := by
  have r19 : r ≠ 19 := fun h => by subst r; contradiction
  have q19 : q ≠ 19 := fun h => by subst q; contradiction
  have r0 : r ≠ 0 := fun h => by subst r; contradiction
  have q0 : q ≠ 0 := fun h => by subst q; contradiction
  have r39 : r ≠ 39 := fun h => by subst r; contradiction
  have q39 : q ≠ 39 := fun h => by subst q; contradiction
  have clear (x : Fin 92) (hx : 62 ≤ x.val) : ¬ ext0 x ∧ ¬ ext1 x ∧ ¬ ext2 x ∧ ¬ ext3 x := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold ext0
      omega
    · unfold ext1
      omega
    · unfold ext2
      omega
    · unfold ext3
      omega
  obtain ⟨ra, rb, rc, rd⟩ := clear r hr
  obtain ⟨qa, qb, qc, qd⟩ := clear q hq
  refine ⟨?_, iff_of_false ra qa, iff_of_false rb qb, iff_of_false rc qc,
    iff_of_false rd qd, iff_of_false r0 q0, iff_of_false r19 q19, iff_of_false r39 q39⟩
  simp [bucket, show ¬ r.val < 36 by omega, show ¬ q.val < 36 by omega]

private theorem exact_support {M : Model} (packed : Packed M) (size : (Support M).card = 8)
    (head full excess : Finset (Fin 92)) (cutoff : Nat)
    (heads : ∀ q ∈ head, T M 4 (.inr q) = true)
    (low : ∀ q, q.val < 62 → T M 4 (.inr q) = true → q ∈ head)
    (head_sub : head ⊆ full)
    (tail_sub : ∀ q : Fin 92, 62 ≤ q.val → q.val < cutoff → q ∈ full)
    (excess_sub : ∀ q ∈ excess, q ∈ head ∨ (62 ≤ q.val ∧ q.val ≤ cutoff))
    (full_size : full.card = 8) (excess_size : excess.card = 9) :
    Support M = full := by
  apply eq_of_subset_of_card_le _ (by omega)
  intro q hq
  have hit := (mem_filter.mp hq).2
  by_cases lo : q.val < 62
  · exact head_sub (low q lo hit)
  by_cases below : q.val < cutoff
  · exact tail_sub q (by omega) below
  have sub : excess ⊆ Support M := by
    intro r hr
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    rcases excess_sub r hr with hh | ⟨ht, hc⟩
    · exact heads r hh
    · exact canonical packed hit (tail_same (by omega) ht) (by change r.val ≤ q.val; omega)
  have := card_le_card sub
  omega
private theorem heavy_unique {M : Model}
    (meet : ∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true)
    (heavy : ∀ a p, M (.inl a) (.inl p) = decide (a ∈ D p))
    (ext : ∀ a q, M (.inl a) (.inr q) = decide (q.val < 36 ∧ q.val / 6 = a.val))
    (inner : ∀ p, T M 4 (.inl p) = decide (p = 2 ∨ p = 5 ∨ p = 8))
    {r : Fin 92} (rlt : r.val < 36) (rdiv : r.val / 6 = 3)
    (rh : T M 4 (.inr r) = true) {q : Fin 92} (qlt : q.val < 36)
    (qh : T M 4 (.inr q) = true) : q = r := by
  let a : Fin 6 := ⟨q.val / 6, by omega⟩
  have aq : M (.inl a) (.inr q) = true :=
    (ext a q).trans (decide_eq_true ⟨qlt, rfl⟩)
  by_cases a3 : a = 3
  · have ar : M (.inl a) (.inr r) = true :=
      (ext a r).trans (decide_eq_true ⟨rlt, by rw [a3]; exact rdiv⟩)
    exact Sum.inr.inj (same_point meet (by intro e; cases e) qh aq rh ar)
  · have interior : ∀ a : Fin 6, a ≠ 3 →
        ∃ p : Fin 19, (p = 2 ∨ p = 5 ∨ p = 8) ∧ a ∈ D p := by decide
    obtain ⟨p, hp, ha⟩ := interior a a3
    have eq := same_point meet (by intro e; cases e) qh aq
      ((inner p).trans (decide_eq_true hp)) ((heavy a p).trans (decide_eq_true ha))
    cases eq

private theorem fixed_unique {M : Model}
    (meet : ∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true)
    {b : Fin 37} (ne : b ≠ 4) {E : Fin 92 → Prop} [DecidablePred E]
    (out : ∀ q, T M b (.inr q) = decide (E q))
    {r : Fin 92} (hr : E r) (rh : T M 4 (.inr r) = true)
    {q : Fin 92} (hq : E q) (qh : T M 4 (.inr q) = true) : q = r := by
  exact Sum.inr.inj (same_point meet (fun e => ne (Sum.inl.inj (Sum.inr.inj e)).symm)
    qh ((out q).trans (decide_eq_true hq)) rh ((out r).trans (decide_eq_true hr)))

private theorem below_keys {M : Model}
    {r a b c d : Fin 92}
    (heavy : ∀ {q}, q.val < 36 → T M 4 (.inr q) = true → q = r)
    (first : ∀ {q}, ext0 q → T M 4 (.inr q) = true → q = a)
    (second : ∀ {q}, ext1 q → T M 4 (.inr q) = true → q = b)
    (third : ∀ {q}, ext2 q → T M 4 (.inr q) = true → q = c)
    (fourth : ∀ {q}, ext3 q → T M 4 (.inr q) = true → q = d)
    (q : Fin 92) (lt : q.val < 62) (hit : T M 4 (.inr q) = true) :
    q ∈ ({r, a, b, c, d} : Finset (Fin 92)) := by
  have cover : ∀ q : Fin 92, q.val < 62 →
      q.val < 36 ∨ ext0 q ∨ ext1 q ∨ ext2 q ∨ ext3 q := by decide
  rcases cover q lt with h | h | h | h | h
  · simp [heavy h hit]
  · simp [first h hit]
  · simp [second h hit]
  · simp [third h hit]
  · simp [fourth h hit]

private theorem keys_hit {M : Model} {r a b c d : Fin 92}
    (hr : T M 4 (.inr r) = true) (ha : T M 4 (.inr a) = true) (hb : T M 4 (.inr b) = true)
    (hc : T M 4 (.inr c) = true) (hd : T M 4 (.inr d) = true) :
    ∀ q ∈ ({r, a, b, c, d} : Finset (Fin 92)), T M 4 (.inr q) = true := by
  intro q h
  simp only [mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> assumption




def H1 : Prop :=
  ¬ ∃ M : Model, Base M ∧ Leaf M ∧ Packed M ∧ (Triple M 2 7 13 ∨ Triple M 2 7 14) ∧ (Triple M 5 6 11 ∨ Triple M 5 6 12) ∧
    (Support M = {19, 36, 50, 56, 62, 63, 64, 65})

def H2 : Prop :=
  ¬ ∃ M : Model, Base M ∧ Leaf M ∧ Packed M ∧ (Triple M 2 7 13 ∨ Triple M 2 7 14) ∧ (Triple M 5 6 11 ∨ Triple M 5 6 12) ∧
    (Support M = {18, 37, 56, 62, 63, 64, 65, 66} ∨
    Support M = {19, 37, 44, 56, 62, 63, 64, 65})

def H3 : Prop :=
  ¬ ∃ M : Model, Base M ∧ Leaf M ∧ Packed M ∧ (Triple M 2 7 13 ∨ Triple M 2 7 14) ∧ (Triple M 5 6 11 ∨ Triple M 5 6 12) ∧
    (Support M = {18, 38, 50, 62, 63, 64, 65, 66} ∨
    Support M = {19, 38, 44, 50, 62, 63, 64, 65})

theorem main : H1 → H2 → H3 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro h1 h2 h3 witness
  obtain ⟨M, base, leaf, packed, u, v⟩ := witness
  have base' : Base M := base
  have leaf' : Leaf M := leaf
  have packed' : Packed M := packed
  obtain ⟨rows, _, meet, _, _, _, _, heavy, ext, _, _, t1, t2, t3, q0, q1, q2, q3⟩ := base'
  obtain ⟨inner, hr, ha⟩ := leaf'
  have size := support_card rows inner
  have meet1 : T M 4 (.inr 18) = true ∨ T M 4 (.inr 36) = true ∨ T M 4 (.inr 44) = true := by
    obtain ⟨q, hit, h | h | h⟩ := exterior_meet meet inner (by decide) t1
      (by decide) (by decide) (by decide) q1
    · exact Or.inl ((show q = 18 from Fin.ext h) ▸ hit)
    · exact Or.inr (Or.inl ((show q = 36 from Fin.ext h) ▸ hit))
    · have bounded : ∀ q : Fin 92, 44 ≤ q.val ∧ q.val < 50 →
          Same 44 q ∧ (show Fin 92 from 44) ≤ q := by decide
      exact Or.inr (Or.inr (canonical packed' hit (bounded q h).1 (bounded q h).2))
  have meet2 : T M 4 (.inr 12) = true ∨ T M 4 (.inr 37) = true ∨ T M 4 (.inr 50) = true := by
    obtain ⟨q, hit, h | h | h⟩ := exterior_meet meet inner (by decide) t2
      (by decide) (by decide) (by decide) q2
    · exact Or.inl ((show q = 12 from Fin.ext h) ▸ hit)
    · exact Or.inr (Or.inl ((show q = 37 from Fin.ext h) ▸ hit))
    · have bounded : ∀ q : Fin 92, 50 ≤ q.val ∧ q.val < 56 →
          Same 50 q ∧ (show Fin 92 from 50) ≤ q := by decide
      exact Or.inr (Or.inr (canonical packed' hit (bounded q h).1 (bounded q h).2))
  have meet3 : T M 4 (.inr 6) = true ∨ T M 4 (.inr 38) = true ∨ T M 4 (.inr 56) = true := by
    obtain ⟨q, hit, h | h | h⟩ := exterior_meet meet inner (by decide) t3
      (by decide) (by decide) (by decide) q3
    · exact Or.inl ((show q = 6 from Fin.ext h) ▸ hit)
    · exact Or.inr (Or.inl ((show q = 38 from Fin.ext h) ▸ hit))
    · have bounded : ∀ q : Fin 92, 56 ≤ q.val ∧ q.val < 62 →
          Same 56 q ∧ (show Fin 92 from 56) ≤ q := by decide
      exact Or.inr (Or.inr (canonical packed' hit (bounded q h).1 (bounded q h).2))
  rcases ha with ha | ha | ha
  · have not18 : T M 4 (.inr 18) ≠ true := by
      intro hit
      have eq := fixed_unique meet (by decide) q1 (r := 36) (by decide) ha (q := 18) (by decide) hit
      exact (by decide : (18 : Fin 92) ≠ 36) eq
    have hr := hr.resolve_left not18
    have heavyAt := fun {q} => heavy_unique meet heavy ext inner (r := 19) (by decide) (by decide) hr (q := q)
    have at0 := fun {q} => fixed_unique meet (by decide) q0 (r := 36) (by decide) ha (q := q)
    have at1 := fun {q} => fixed_unique meet (by decide) q1 (r := 36) (by decide) ha (q := q)
    have miss2a : T M 4 (.inr 12) ≠ true := fun h =>
      (by decide : (12 : Fin 92) ≠ 19) (heavyAt (q := 12) (by decide) h)
    have miss2b : T M 4 (.inr 37) ≠ true := fun h =>
      (by decide : (37 : Fin 92) ≠ 36) (at0 (q := 37) (by decide) h)
    have hit2 := (meet2.resolve_left miss2a).resolve_left miss2b
    have at2 := fun {q} => fixed_unique meet (by decide) q2 (r := 50) (by decide) hit2 (q := q)
    have miss3a : T M 4 (.inr 6) ≠ true := fun h =>
      (by decide : (6 : Fin 92) ≠ 19) (heavyAt (q := 6) (by decide) h)
    have miss3b : T M 4 (.inr 38) ≠ true := fun h =>
      (by decide : (38 : Fin 92) ≠ 36) (at0 (q := 38) (by decide) h)
    have hit3 := (meet3.resolve_left miss3a).resolve_left miss3b
    have at3 := fun {q} => fixed_unique meet (by decide) q3 (r := 56) (by decide) hit3 (q := q)
    have exactSupport : Support M = {19, 36, 50, 56, 62, 63, 64, 65} := by
      refine exact_support packed' size {19, 36, 36, 50, 56} {19, 36, 50, 56, 62, 63, 64, 65} {19, 36, 50, 56, 62, 63, 64, 65, 66} 66 ?_ ?_
        (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact keys_hit hr ha ha hit2 hit3
      · exact below_keys heavyAt at0 at1 at2 at3
    exact h1 ⟨M, base, leaf, packed, u, v, exactSupport⟩
  · rcases hr with hr | hr
    · have heavyAt := fun {q} => heavy_unique meet heavy ext inner (r := 18) (by decide) (by decide) hr (q := q)
      have at0 := fun {q} => fixed_unique meet (by decide) q0 (r := 37) (by decide) ha (q := q)
      have at1 := fun {q} => fixed_unique meet (by decide) q1 (r := 18) (by decide) hr (q := q)
      have at2 := fun {q} => fixed_unique meet (by decide) q2 (r := 37) (by decide) ha (q := q)
      have miss3a : T M 4 (.inr 6) ≠ true := fun h =>
        (by decide : (6 : Fin 92) ≠ 18) (heavyAt (q := 6) (by decide) h)
      have miss3b : T M 4 (.inr 38) ≠ true := fun h =>
        (by decide : (38 : Fin 92) ≠ 37) (at0 (q := 38) (by decide) h)
      have hit3 := (meet3.resolve_left miss3a).resolve_left miss3b
      have at3 := fun {q} => fixed_unique meet (by decide) q3 (r := 56) (by decide) hit3 (q := q)
      have exactSupport : Support M = {18, 37, 56, 62, 63, 64, 65, 66} := by
        refine exact_support packed' size {18, 37, 18, 37, 56} {18, 37, 56, 62, 63, 64, 65, 66} {18, 37, 56, 62, 63, 64, 65, 66, 67} 67 ?_ ?_
          (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact keys_hit hr ha hr ha hit3
        · exact below_keys heavyAt at0 at1 at2 at3
      exact h2 ⟨M, base, leaf, packed, u, v, Or.inl exactSupport⟩
    · have heavyAt := fun {q} => heavy_unique meet heavy ext inner (r := 19) (by decide) (by decide) hr (q := q)
      have at0 := fun {q} => fixed_unique meet (by decide) q0 (r := 37) (by decide) ha (q := q)
      have miss1a : T M 4 (.inr 18) ≠ true := fun h =>
        (by decide : (18 : Fin 92) ≠ 19) (heavyAt (q := 18) (by decide) h)
      have miss1b : T M 4 (.inr 36) ≠ true := fun h =>
        (by decide : (36 : Fin 92) ≠ 37) (at0 (q := 36) (by decide) h)
      have hit1 := (meet1.resolve_left miss1a).resolve_left miss1b
      have at1 := fun {q} => fixed_unique meet (by decide) q1 (r := 44) (by decide) hit1 (q := q)
      have at2 := fun {q} => fixed_unique meet (by decide) q2 (r := 37) (by decide) ha (q := q)
      have miss3a : T M 4 (.inr 6) ≠ true := fun h =>
        (by decide : (6 : Fin 92) ≠ 19) (heavyAt (q := 6) (by decide) h)
      have miss3b : T M 4 (.inr 38) ≠ true := fun h =>
        (by decide : (38 : Fin 92) ≠ 37) (at0 (q := 38) (by decide) h)
      have hit3 := (meet3.resolve_left miss3a).resolve_left miss3b
      have at3 := fun {q} => fixed_unique meet (by decide) q3 (r := 56) (by decide) hit3 (q := q)
      have exactSupport : Support M = {19, 37, 44, 56, 62, 63, 64, 65} := by
        refine exact_support packed' size {19, 37, 44, 37, 56} {19, 37, 44, 56, 62, 63, 64, 65} {19, 37, 44, 56, 62, 63, 64, 65, 66} 66 ?_ ?_
          (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact keys_hit hr ha hit1 ha hit3
        · exact below_keys heavyAt at0 at1 at2 at3
      exact h2 ⟨M, base, leaf, packed, u, v, Or.inr exactSupport⟩
  · rcases hr with hr | hr
    · have heavyAt := fun {q} => heavy_unique meet heavy ext inner (r := 18) (by decide) (by decide) hr (q := q)
      have at0 := fun {q} => fixed_unique meet (by decide) q0 (r := 38) (by decide) ha (q := q)
      have at1 := fun {q} => fixed_unique meet (by decide) q1 (r := 18) (by decide) hr (q := q)
      have miss2a : T M 4 (.inr 12) ≠ true := fun h =>
        (by decide : (12 : Fin 92) ≠ 18) (heavyAt (q := 12) (by decide) h)
      have miss2b : T M 4 (.inr 37) ≠ true := fun h =>
        (by decide : (37 : Fin 92) ≠ 38) (at0 (q := 37) (by decide) h)
      have hit2 := (meet2.resolve_left miss2a).resolve_left miss2b
      have at2 := fun {q} => fixed_unique meet (by decide) q2 (r := 50) (by decide) hit2 (q := q)
      have at3 := fun {q} => fixed_unique meet (by decide) q3 (r := 38) (by decide) ha (q := q)
      have exactSupport : Support M = {18, 38, 50, 62, 63, 64, 65, 66} := by
        refine exact_support packed' size {18, 38, 18, 50, 38} {18, 38, 50, 62, 63, 64, 65, 66} {18, 38, 50, 62, 63, 64, 65, 66, 67} 67 ?_ ?_
          (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact keys_hit hr ha hr hit2 ha
        · exact below_keys heavyAt at0 at1 at2 at3
      exact h3 ⟨M, base, leaf, packed, u, v, Or.inl exactSupport⟩
    · have heavyAt := fun {q} => heavy_unique meet heavy ext inner (r := 19) (by decide) (by decide) hr (q := q)
      have at0 := fun {q} => fixed_unique meet (by decide) q0 (r := 38) (by decide) ha (q := q)
      have miss1a : T M 4 (.inr 18) ≠ true := fun h =>
        (by decide : (18 : Fin 92) ≠ 19) (heavyAt (q := 18) (by decide) h)
      have miss1b : T M 4 (.inr 36) ≠ true := fun h =>
        (by decide : (36 : Fin 92) ≠ 38) (at0 (q := 36) (by decide) h)
      have hit1 := (meet1.resolve_left miss1a).resolve_left miss1b
      have at1 := fun {q} => fixed_unique meet (by decide) q1 (r := 44) (by decide) hit1 (q := q)
      have miss2a : T M 4 (.inr 12) ≠ true := fun h =>
        (by decide : (12 : Fin 92) ≠ 19) (heavyAt (q := 12) (by decide) h)
      have miss2b : T M 4 (.inr 37) ≠ true := fun h =>
        (by decide : (37 : Fin 92) ≠ 38) (at0 (q := 37) (by decide) h)
      have hit2 := (meet2.resolve_left miss2a).resolve_left miss2b
      have at2 := fun {q} => fixed_unique meet (by decide) q2 (r := 50) (by decide) hit2 (q := q)
      have at3 := fun {q} => fixed_unique meet (by decide) q3 (r := 38) (by decide) ha (q := q)
      have exactSupport : Support M = {19, 38, 44, 50, 62, 63, 64, 65} := by
        refine exact_support packed' size {19, 38, 44, 50, 38} {19, 38, 44, 50, 62, 63, 64, 65} {19, 38, 44, 50, 62, 63, 64, 65, 66} 66 ?_ ?_
          (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact keys_hit hr ha hit1 hit2 ha
        · exact below_keys heavyAt at0 at1 at2 at3
      exact h3 ⟨M, base, leaf, packed, u, v, Or.inr exactSupport⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
