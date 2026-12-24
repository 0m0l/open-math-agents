import OMAReductions.R_Erdos64_erdos_64_R3_H1_R1
import Mathlib

/-!
# Deletion of cubic vertices with only higher-degree neighbors

Credit: @treybeathard-jpg

The counting argument in the first branch follows Ducoffe and Dumitru,
arXiv:2609.28594, Proposition 3.4. Here minimality is restricted to the
biconnected class. If deletion creates a cut vertex, a minimal side yields
a three-edge cut with one edge to the deleted vertex and two to the attachment.
Both cycle-existence questions remain open.
-/

namespace OMA.R_Erdos64_erdos_64_R3_H1_R1_H1_R3

open SimpleGraph Finset
open scoped Classical

/-- A cubic neighbor at every cubic vertex and the resulting density bound. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ a b, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ x, G.degree x = 3 → ∃ y, G.Adj x y ∧ G.degree y = 3) →
    2 * Fintype.card V ≤ 3 * (univ.filter (fun x => G.degree x = 3)).card →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- Every cubic vertex with only high neighbors has a three-edge cut of a fixed form. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ a b, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∃ x, G.degree x = 3 ∧ ∀ y, G.Adj x y → 3 < G.degree y) →
    (∀ x, G.degree x = 3 → (∀ y, G.Adj x y → 3 < G.degree y) →
      ∃ (z : V) (S : Set V), z ≠ x ∧ S.Nonempty ∧ x ∉ S ∧ z ∉ S ∧
        (∃ b, b ≠ x ∧ b ≠ z ∧ b ∉ S) ∧
        (∀ a ∈ S, ∀ b, G.Adj a b → b ∈ S ∨ b = x ∨ b = z) ∧
        ((G.neighborFinset x).filter (· ∈ S)).card = 1 ∧
        ((G.neighborFinset z).filter (· ∈ S)).card = 2) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma density (low : 3 ≤ G.minDegree)
    (edges : ∀ a b, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (local3 : ∀ x, G.degree x = 3 → ∃ y, G.Adj x y ∧ G.degree y = 3) :
    2 * Fintype.card V ≤ 3 * (univ.filter (fun x => G.degree x = 3)).card := by
  let L := univ.filter (fun x => G.degree x = 3)
  let H := univ.filter (fun x => ¬ G.degree x = 3)
  have total : L.card + H.card = Fintype.card V := by
    rw [← card_univ]
    exact card_filter_add_card_filter_not (s := univ) (fun x => G.degree x = 3)
  have bound : H.card * 4 ≤ L.card * 2 := by
    calc
      H.card * 4 = ∑ _ ∈ H, (4 : ℕ) := by simp
      _ ≤ ∑ a ∈ H, (bipartiteAbove G.Adj L a).card := by
        refine sum_le_sum fun a ha => ?_
        have high := (mem_filter.mp ha).2
        have lower := low.trans (G.minDegree_le_degree a)
        have sub : G.neighborFinset a ⊆ bipartiteAbove G.Adj L a := by
          intro b hb
          have hab := (G.mem_neighborFinset a b).mp hb
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (edges a b hab).resolve_left high⟩, hab⟩
        exact le_trans (by rw [card_neighborFinset_eq_degree]; omega) (card_le_card sub)
      _ = ∑ b ∈ L, (bipartiteBelow G.Adj H b).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
      _ ≤ ∑ _ ∈ L, (2 : ℕ) := by
        refine sum_le_sum fun b hb => ?_
        have db := (mem_filter.mp hb).2
        obtain ⟨c, hbc, dc⟩ := local3 b db
        have sub : bipartiteBelow G.Adj H b ⊆ (G.neighborFinset b).erase c := by
          intro a ha
          obtain ⟨haH, hab⟩ := mem_filter.mp ha
          exact mem_erase.mpr ⟨fun e => (mem_filter.mp haH).2 (e.symm ▸ dc),
            (G.mem_neighborFinset b a).mpr hab.symm⟩
        refine (card_le_card sub).trans ?_
        rw [card_erase_of_mem ((G.mem_neighborFinset b c).mpr hbc),
          card_neighborFinset_eq_degree, db]
      _ = L.card * 2 := by simp
  change 2 * Fintype.card V ≤ 3 * L.card
  omega

private lemma degreeOn (T : Set V) (a : T) :
    (G.induce T).degree a = ((G.neighborFinset a.val).filter (· ∈ T)).card := by
  rw [← card_neighborFinset_eq_degree, ← card_map (Function.Embedding.subtype (· ∈ T)),
    map_neighborFinset_induce]
  congr 1
  ext v
  simp

private lemma of_loss (T : Set V) (x a : V) (ha : a ∈ T)
    (low : 3 ≤ G.minDegree) (high : ∀ v, G.Adj x v → 3 < G.degree v)
    (inside : ∀ b, G.Adj a b → b ∈ T ∨ b = x) :
    3 ≤ (G.induce T).degree ⟨a, ha⟩ := by
  rw [degreeOn]
  have sub : (G.neighborFinset a).erase x ⊆ (G.neighborFinset a).filter (· ∈ T) := by
    intro b hb
    obtain ⟨ne, h⟩ := mem_erase.mp hb
    exact mem_filter.mpr ⟨h, (inside b ((G.mem_neighborFinset a b).mp h)).resolve_right ne⟩
  refine le_trans ?_ (card_le_card sub)
  by_cases hx : x ∈ G.neighborFinset a
  · have big := high a ((G.mem_neighborFinset a x).mp hx).symm
    rw [card_erase_of_mem hx, card_neighborFinset_eq_degree]
    omega
  · rw [erase_eq_of_notMem hx, card_neighborFinset_eq_degree]
    exact low.trans (G.minDegree_le_degree a)

/-- In a smallest counterexample every smaller induced graph of minimum
degree three has a cut. Express both sides in the original vertex type. -/
private lemma split_subgraph (T : Set V) (x : V) (hx : x ∉ T) (ne : T.Nonempty)
    (edges : ∀ a b, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (low : ∀ a : T, 3 ≤ (G.induce T).degree a)
    (bad : ¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (ih : ∀ n < Fintype.card V, ∀ (W : Type) (D : SimpleGraph W) [Fintype W] [DecidableRel D.Adj],
      Fintype.card W = n → 3 ≤ D.minDegree →
      (∀ (z : W) (S : Set W), z ∈ S → (∃ a ∈ S, a ≠ z) → (∃ b : W, b ∉ S) →
        ∃ a ∈ S, a ≠ z ∧ ∃ b ∉ S, D.Adj a b) →
      (∀ a b, D.Adj a b → D.degree a = 3 ∨ D.degree b = 3) →
      ∃ (k : ℕ) (v : W) (c : D.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) :
    ∃ (z : V) (A B : Set V), z ∈ T ∧ A.Nonempty ∧ B.Nonempty ∧
      A ⊆ T ∧ B ⊆ T ∧ z ∉ A ∧ z ∉ B ∧
      (∀ a ∈ A, a ∉ B) ∧
      (∀ a ∈ A, ∀ b ∈ T, G.Adj a b → b ∈ A ∨ b = z) ∧
      (∀ a ∈ B, ∀ b ∈ T, G.Adj a b → b ∈ B ∨ b = z) := by
  let D := G.induce T
  have : Nonempty T := ne.to_subtype
  have bound : ∀ v : T, D.degree v ≤ G.degree v.val := by
    intro v
    change (G.induce T).degree v ≤ G.degree v.val
    rw [degreeOn, ← card_neighborFinset_eq_degree]
    exact card_le_card (filter_subset _ _)
  have edgeD : ∀ a b, D.Adj a b → D.degree a = 3 ∨ D.degree b = 3 := by
    intro a b hab
    rcases edges a.val b.val hab with h | h
    · exact Or.inl (le_antisymm ((bound a).trans h.le) (low a))
    · exact Or.inr (le_antisymm ((bound b).trans h.le) (low b))
  by_contra nope
  apply bad
  have cutD : ∀ (z : T) (S : Set T), z ∈ S → (∃ a ∈ S, a ≠ z) → (∃ b : T, b ∉ S) →
      ∃ a ∈ S, a ≠ z ∧ ∃ b ∉ S, D.Adj a b := by
    rintro z S hz ⟨a, ha, az⟩ ⟨b, hb⟩
    by_contra fail
    have noAB (i j : T) (h : i ∈ S) (e : i ≠ z) (f : j ∉ S) (adj : G.Adj i.val j.val) :
        False := fail ⟨i, h, e, j, f, adj⟩
    let A : Set V := {v | ∃ hv : v ∈ T, (⟨v, hv⟩ : T) ∈ S ∧ v ≠ z.val}
    let B : Set V := {v | ∃ hv : v ∈ T, (⟨v, hv⟩ : T) ∉ S}
    refine nope ⟨z.val, A, B, z.property, ⟨a.val, a.property, ha, fun e => az (Subtype.ext e)⟩,
      ⟨b.val, b.property, hb⟩, fun _ h => h.choose, fun _ h => h.choose,
      fun h => h.choose_spec.2 rfl, fun h => h.choose_spec hz,
      fun _ h k => k.choose_spec h.choose_spec.1, ?_, ?_⟩
    · rintro i ⟨hi, inS, ine⟩ j hj adj
      by_cases ji : (⟨j,hj⟩ : T) ∈ S
      · by_cases e : j = z.val
        · exact Or.inr e
        exact Or.inl ⟨hj, ji, e⟩
      exact (noAB ⟨i,hi⟩ ⟨j,hj⟩ inS (fun e => ine (congrArg Subtype.val e)) ji adj).elim
    · rintro i ⟨hi, outS⟩ j hj adj
      by_cases e : j = z.val
      · exact Or.inr e
      exact Or.inl ⟨hj, fun ji => noAB ⟨j,hj⟩ ⟨i,hi⟩ ji
        (fun eq => e (congrArg Subtype.val eq)) outS adj.symm⟩
  have smaller : Fintype.card T < Fintype.card V :=
    Fintype.card_subtype_lt (p := fun v => v ∈ T) hx
  obtain ⟨k, v, c, hk, hc, len⟩ := ih _ smaller T D rfl
    (D.le_minDegree_of_forall_le_degree 3 low) cutD edgeD
  let f : D ↪g G := SimpleGraph.Embedding.induce T
  exact ⟨k, f v, c.map f.toHom, hk, hc.map f.injective, by rw [Walk.length_map, len]⟩

/-- A cubic vertex sends at most one edge to one of two disjoint sets. -/
private lemma sparse_side (x : V) (dx : G.degree x = 3)
    (A B : Set V) (disj : ∀ a ∈ A, a ∉ B) :
    ((G.neighborFinset x).filter (· ∈ A)).card ≤ 1 ∨
      ((G.neighborFinset x).filter (· ∈ B)).card ≤ 1 := by
  let N := G.neighborFinset x
  have sub : N.filter (· ∈ B) ⊆ N.filter (fun a => a ∉ A) := by
    intro b h
    obtain ⟨hb, hbB⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hb, fun ha => disj b ha hbB⟩
  have size := card_le_card sub
  have sum := card_filter_add_card_filter_not (s := N) (· ∈ A)
  have three : N.card = 3 := dx
  change (N.filter (· ∈ A)).card ≤ 1 ∨ (N.filter (· ∈ B)).card ≤ 1
  omega

set_option maxHeartbeats 1000000 in
private lemma descent (dense : H1) (separated : H2) (n : ℕ) :
    ∀ (W : Type) (D : SimpleGraph W) [Fintype W] [DecidableRel D.Adj],
      Fintype.card W = n → 3 ≤ D.minDegree →
      (∀ (z : W) (S : Set W), z ∈ S → (∃ a ∈ S, a ≠ z) → (∃ b : W, b ∉ S) →
        ∃ a ∈ S, a ≠ z ∧ ∃ b ∉ S, D.Adj a b) →
      (∀ a b, D.Adj a b → D.degree a = 3 ∨ D.degree b = 3) →
      ∃ (k : ℕ) (v : W) (c : D.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W D finite dec size low cuts edges
    subst n
    by_cases good : ∀ x, D.degree x = 3 → ∃ y, D.Adj x y ∧ D.degree y = 3
    · exact dense W D low cuts edges good (density D low edges good)
    have exceptional : ∃ x, D.degree x = 3 ∧ ∀ y, D.Adj x y → 3 < D.degree y := by
      push Not at good
      obtain ⟨x, dx, h⟩ := good
      refine ⟨x, dx, fun y adj => ?_⟩
      exact lt_of_le_of_ne (low.trans (D.minDegree_le_degree y)) (Ne.symm (h y adj))
    by_contra bad
    apply bad
    apply separated W D low cuts edges exceptional
    intro x dx high
    let P (z : W) (S : Set W) : Prop :=
      z ≠ x ∧ S.Nonempty ∧ x ∉ S ∧ z ∉ S ∧
      (∃ b, b ≠ x ∧ b ≠ z ∧ b ∉ S) ∧
      (∀ a ∈ S, ∀ b, D.Adj a b → b ∈ S ∨ b = x ∨ b = z) ∧
      ((D.neighborFinset x).filter (· ∈ S)).card ≤ 1
    -- Deleting x preserves minimum degree. A cut then supplies a sparse side.
    have start : ∃ m : ℕ, ∃ (z : W) (S : Set W), P z S ∧ S.ncard = m := by
      let T : Set W := {v | v ≠ x}
      let : DecidablePred (fun v => v ∈ T) := fun _ => Classical.propDecidable _
      have ne : T.Nonempty := by
        obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (D.neighborFinset x).card from
          (show 0 < D.degree x by omega))
        exact ⟨a, ((D.mem_neighborFinset x a).mp ha).ne.symm⟩
      have bound : ∀ v : T, 3 ≤ (D.induce T).degree v := by
        intro v
        exact of_loss D T x v.val v.property low high (fun b _ => ne_or_eq b x)
      obtain ⟨z, A, B, hz, ha, hb, sa, sb, za, zb, disj, ca, cb⟩ :=
        split_subgraph D T x (fun h => h rfl) ne edges bound bad ih
      have close (U : Set W) (h : ∀ a ∈ U, ∀ b ∈ T, D.Adj a b → b ∈ U ∨ b = z) :
          ∀ a ∈ U, ∀ b, D.Adj a b → b ∈ U ∨ b = x ∨ b = z := by
        intro a hA b e
        by_cases eq : b = x
        · exact Or.inr (Or.inl eq)
        exact (h a hA b eq e).imp_right Or.inr
      rcases sparse_side D x dx A B disj with small | small
      · obtain ⟨b, hB⟩ := hb
        exact ⟨A.ncard, z, A, ⟨hz, ha, fun h => sa h rfl, za,
          ⟨b, sb hB, fun e => zb (e ▸ hB), fun h => disj b h hB⟩, close A ca, small⟩, rfl⟩
      · obtain ⟨a, hA⟩ := ha
        exact ⟨B.ncard, z, B, ⟨hz, hb, fun h => sb h rfl, zb,
          ⟨a, sa hA, fun e => za (e ▸ hA), disj a hA⟩, close B cb, small⟩, rfl⟩
    obtain ⟨z, S, prop, ms⟩ := Nat.find_spec start
    obtain ⟨zx, ne, xs, zs, outside, closed, small⟩ := prop
    obtain ⟨o, ox, oz, os⟩ := outside
    obtain ⟨s, hs⟩ := ne
    -- Any still smaller side avoiding z would contradict the choice of S.
    have forbid (w : W) (hw : w ≠ x) (U : Set W) (un : U.Nonempty)
        (sub : U ⊂ S) (wu : w ∉ U) (ow : o ≠ w)
        (uc : ∀ a ∈ U, ∀ b, D.Adj a b → b ∈ U ∨ b = x ∨ b = w) : False := by
      have su : (D.neighborFinset x).filter (· ∈ U) ⊆
          (D.neighborFinset x).filter (· ∈ S) := by
        intro v hv
        exact mem_filter.mpr ⟨(mem_filter.mp hv).1, sub.1 (mem_filter.mp hv).2⟩
      have pu : P w U := ⟨hw, un, fun h => xs (sub.1 h), wu,
        ⟨o, ox, ow, fun h => os (sub.1 h)⟩, uc, (card_le_card su).trans small⟩
      have minimal : Nat.find start ≤ U.ncard := Nat.find_min' start ⟨w, U, pu, rfl⟩
      exact (Set.ncard_lt_ncard sub).not_ge (ms.le.trans minimal)
    let T : Set W := insert z S
    let : DecidablePred (fun v => v ∈ T) := fun _ => Classical.propDecidable _
    let : Fintype T := Subtype.fintype (fun v => v ∈ T)
    have xt : x ∉ T := fun h => (Set.mem_insert_iff.mp h).elim zx.symm xs
    have ot : o ∉ T := fun h => (Set.mem_insert_iff.mp h).elim oz os
    have interior (a : W) (ha : a ∈ S) :
        3 ≤ (D.induce T).degree ⟨a, Set.mem_insert_of_mem z ha⟩ := by
      refine of_loss D T x a (Set.mem_insert_of_mem z ha) low high ?_
      intro b e
      rcases closed a ha b e with h | h | h
      · exact Or.inl (Set.mem_insert_of_mem z h)
      · exact Or.inr h
      · exact Or.inl (Set.mem_insert_iff.mpr (Or.inl h))
    have cross (a : W) (na : a ∉ S) (b : W) (nb : b ∉ S) (ab : a ≠ b)
        (cl : ∀ i ∈ S, ∀ j, D.Adj i j → j ∈ S ∨ j = a ∨ j = b) :
        ∃ v ∈ S, D.Adj b v := by
      obtain ⟨u, hu, ua, v, hv, e⟩ := cuts a (insert a S) (Set.mem_insert a S)
        ⟨s, Set.mem_insert_of_mem a hs, fun eq => na (eq ▸ hs)⟩
        ⟨b, fun h => (Set.mem_insert_iff.mp h).elim ab.symm nb⟩
      have us := (Set.mem_insert_iff.mp hu).resolve_left ua
      have vb := ((cl u us v e).resolve_left
        (fun h => hv (Set.mem_insert_of_mem a h))).resolve_left
          (fun h => hv (Set.mem_insert_iff.mpr (Or.inl h)))
      exact ⟨u, us, vb ▸ e.symm⟩
    obtain ⟨p, ps, xp⟩ := cross z zs x xs zx
      (fun i hi j e => (closed i hi j e).imp_right Or.symm)
    have one : ((D.neighborFinset x).filter (· ∈ S)).card = 1 :=
      le_antisymm small (card_pos.mpr ⟨p, mem_filter.mpr ⟨(D.mem_neighborFinset x p).mpr xp, ps⟩⟩)
    refine ⟨z, S, zx, ⟨s,hs⟩, xs, zs, ⟨o,ox,oz,os⟩, closed, one, ?_⟩
    -- If z has three or more neighbors inside, the induced piece has a cut.
    apply le_antisymm
    ·
      by_contra! big
      have bound : ∀ v : T, 3 ≤ (D.induce T).degree v := by
        rintro ⟨v,hv⟩
        rcases Set.mem_insert_iff.mp hv with h | h
        · subst v
          rw [degreeOn]
          refine le_trans big (card_le_card ?_)
          intro a ha
          exact mem_filter.mpr ⟨(mem_filter.mp ha).1, Set.mem_insert_of_mem z (mem_filter.mp ha).2⟩
        · exact interior v h
      obtain ⟨w,A,B,hw,ha,hb,sa,sb,wa,wb,disj,ca,cb⟩ :=
        split_subgraph D T x xt (Set.insert_nonempty z S) edges bound bad ih
      have impossible (U : Set W) (un : U.Nonempty) (su : U ⊆ T) (wu : w ∉ U)
          (zu : z ∉ U) (other : ∃ b ∈ S, b ∉ U)
          (cu : ∀ a ∈ U, ∀ b ∈ T, D.Adj a b → b ∈ U ∨ b = w) : False := by
        have incl : U ⊆ S := by
          intro v hv
          exact (Set.mem_insert_iff.mp (su hv)).resolve_left (fun e => zu (e ▸ hv))
        have strict : U ⊂ S := by
          refine ⟨incl, fun h => ?_⟩
          obtain ⟨b,bs,bu⟩ := other
          exact bu (h bs)
        apply forbid w (fun e => xt (e ▸ hw)) U un strict wu (fun e => ot (e.symm ▸ hw))
        intro a au b e
        by_cases eq : b = x
        · exact Or.inr (Or.inl eq)
        have bt : b ∈ T := by
          rcases closed a (incl au) b e with h | h | h
          · exact Set.mem_insert_of_mem z h
          · exact (eq h).elim
          · exact Set.mem_insert_iff.mpr (Or.inl h)
        exact (cu a au b bt e).imp_right Or.inr
      by_cases za : z ∈ A
      · apply impossible B hb sb wb (disj z za) _ cb
        have ws := (Set.mem_insert_iff.mp hw).resolve_left (fun e => wa (e.symm ▸ za))
        exact ⟨w, ws, wb⟩
      · apply impossible A ha sa wa za _ ca
        obtain ⟨b, bb⟩ := hb
        by_cases bz : b = z
        · have ws := (Set.mem_insert_iff.mp hw).resolve_left (fun e => wb ((bz.trans e.symm) ▸ bb))
          exact ⟨w, ws, wa⟩
        exact ⟨b, (Set.mem_insert_iff.mp (sb bb)).resolve_left bz, fun ba => disj b ba bb⟩
    ·
      -- A unique neighbor a would make S with a removed a smaller side.
      by_contra! few
      obtain ⟨a, ha, za⟩ := cross x xs z zs zx.symm closed
      have only : ∀ b ∈ S, D.Adj z b → b = a := by
        intro b hb e
        exact card_le_one.mp (Nat.le_of_lt_succ few) b
          (mem_filter.mpr ⟨(D.mem_neighborFinset z b).mpr e, hb⟩) a
          (mem_filter.mpr ⟨(D.mem_neighborFinset z a).mpr za, ha⟩)
      let U : Set W := {b | b ∈ S ∧ b ≠ a}
      have un : U.Nonempty := by
        by_contra none
        have deg := interior a ha
        rw [degreeOn] at deg
        have sub : (D.neighborFinset a).filter (· ∈ T) ⊆ ({z,a} : Finset W) := by
          intro v hv
          rcases Set.mem_insert_iff.mp (mem_filter.mp hv).2 with e | vs
          · exact mem_insert.mpr (Or.inl e)
          · have e : v = a := Classical.byContradiction fun ne => none ⟨v,vs,ne⟩
            exact mem_insert.mpr (Or.inr (mem_singleton.mpr e))
        exact (show ¬ 3 ≤ 2 by decide) (deg.trans ((card_le_card sub).trans card_le_two))
      apply forbid a (fun e => xs (e ▸ ha)) U un
        ⟨fun _ h => h.1, fun h => (h ha).2 rfl⟩ (fun h => h.2 rfl) (fun e => os (e.symm ▸ ha))
      intro i hi b adj
      rcases closed i hi.1 b adj with bs | bx | bz
      · by_cases ba : b = a
        · exact Or.inr (Or.inr ba)
        exact Or.inl ⟨bs,ba⟩
      · exact Or.inr (Or.inl bx)
      · exact (hi.2 (only i hi.1 (bz ▸ adj.symm))).elim

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H1_R1.H1 := by
  intro dense separated W D finite dec
  exact descent dense separated (Fintype.card W) W D rfl

end OMA.R_Erdos64_erdos_64_R3_H1_R1_H1_R3
