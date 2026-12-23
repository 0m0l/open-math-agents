import OMAReductions.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2

/-!
The connectivity-five case. The induced pentagon, minimum-degree and
induced path lemmas below are adapted from selius-lab's parent reduction,
commit e8d43b3909fee72d847d69e3866687c9f1508215 (Apache 2.0).
-/
namespace PentagonFive

open SimpleGraph Finset
open scoped BigOperators
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1

section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

private theorem connectivity_le_neighbor_card [DecidableRel G.Adj] (v : V) :
    vertexConnectivity G ≤ (G.neighborFinset v).card := by
  classical
  let N := G.neighborFinset v
  let K := G.induce ((N : Set V)ᶜ)
  let x : ↥((N : Set V)ᶜ) := ⟨v, by simp [N]⟩
  unfold vertexConnectivity
  split_ifs
  · omega
  apply csInf_le'
  refine ⟨N, rfl, ?_⟩
  by_cases hK : K.Connected
  · right
    have hx (y : ↥((N : Set V)ᶜ)) : x = y := by
      have hreach := (K.reachable_iff_reflTransGen x y).mp (hK x y)
      induction hreach with
      | refl => rfl
      | tail _ he ih =>
        rename_i a b hab
        rw [← ih] at he
        have hadj : G.Adj v b.val := he
        exact (b.property ((G.mem_neighborFinset v b.val).mpr hadj)).elim
    have hset : insert v N = univ := by
      ext y
      simp only [mem_insert, mem_univ, iff_true]
      by_cases hy : y ∈ N
      · exact Or.inr hy
      · exact Or.inl (congrArg Subtype.val (hx ⟨y, hy⟩)).symm
    have hv : v ∉ N := by simp [N]
    have hcard := congrArg Finset.card hset
    rw [card_insert_of_notMem hv, card_univ] at hcard
    omega
  · exact Or.inl hK

omit [Fintype V] [DecidableEq V] in
private theorem singleton_isTree (v : V) :
    (G.induce (↑({v} : Finset V) : Set V)).IsTree := by
  rw [coe_singleton]
  let _ : Nonempty ↥({v} : Set V) := ⟨⟨v, by simp⟩⟩
  let _ : Subsingleton ↥({v} : Set V) := ⟨fun x y => Subtype.ext
    ((Set.mem_singleton_iff.mp x.property).trans (Set.mem_singleton_iff.mp y.property).symm)⟩
  exact IsTree.of_subsingleton

omit [Fintype V] in
private theorem tree_add_unique_leaves (T S : Finset V)
    (hT : (G.induce (↑T : Set V)).IsTree)
    (hdis : Disjoint S T)
    (hi : G.IsIndepSet (S : Set V))
    (huniq : ∀ x ∈ S, ∃ v ∈ T, G.Adj x v ∧ ∀ y ∈ T, G.Adj x y → y = v) :
    (G.induce (↑(T ∪ S) : Set V)).IsTree := by
  induction S using Finset.induction_on with
  | empty => rwa [Finset.union_empty]
  | @insert a S haS ih =>
    have hST : Disjoint S T := hdis.mono_left (subset_insert _ _)
    have hSi : G.IsIndepSet (S : Set V) :=
      hi.mono (by simpa only [coe_insert] using Set.subset_insert a (S : Set V))
    have htree := ih hST hSi (fun x hx => huniq x (mem_insert_of_mem hx))
    obtain ⟨v, hvT, hav, hvuniq⟩ := huniq a (mem_insert_self a S)
    have haT : a ∉ T := fun h => Finset.disjoint_left.mp hdis (mem_insert_self _ _) h
    have haU : a ∉ (T ∪ S) := by simp [haS, haT]
    have hvU : v ∈ T ∪ S := mem_union.mpr (Or.inl hvT)
    have hnew := htree.induce_insert_of_unique_adj haU hvU hav (by
      intro y hy hay
      rcases mem_union.mp hy with hyT | hyS
      · exact hvuniq y hyT hay
      · exact (hi (mem_insert_self a S) (mem_insert_of_mem hyS) hay.ne hay).elim)
    rwa [union_insert]

omit [Fintype V] in
private theorem induced_p2_isTree {a b : V} (hab : G.Adj a b) :
    (G.induce (↑({a, b} : Finset V) : Set V)).IsTree := by
  have h1 := singleton_isTree (G := G) b
  have hna : a ∉ ({b} : Finset V) := by simp [hab.ne]
  exact h1.induce_insert_of_unique_adj hna (mem_singleton_self b) hab (by
    intro y hy _
    exact mem_singleton.mp hy)

omit [Fintype V] in
private theorem induced_p4_isTree {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hnac : ¬ G.Adj a c) (hnad : ¬ G.Adj a d) (hnbd : ¬ G.Adj b d)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) :
    (G.induce (↑({a, b, c, d} : Finset V) : Set V)).IsTree := by
  have h2 := induced_p2_isTree hcd
  have hnb : b ∉ ({c, d} : Finset V) := by simp [hbc.ne, hbd]
  have h3 := h2.induce_insert_of_unique_adj hnb (mem_insert_self c {d}) hbc (by
    intro y hy hby
    rcases mem_insert.mp hy with rfl | hy
    · rfl
    · rw [mem_singleton.mp hy] at hby
      exact (hnbd hby).elim)
  have hna : a ∉ ({b, c, d} : Finset V) := by simp [hab.ne, hac, had]
  exact h3.induce_insert_of_unique_adj hna (mem_insert_self b {c, d}) hab (by
    intro y hy hay
    rcases mem_insert.mp hy with rfl | hy
    · rfl
    rcases mem_insert.mp hy with rfl | hy
    · exact (hnac hay).elim
    · rw [mem_singleton.mp hy] at hay
      exact (hnad hay).elim)

omit [Fintype V] in
private theorem exists_induced_c5 (htf : G.CliqueFree 3)
    (h5 : ∃ a : V, ∃ p : G.Walk a a, p.IsCycle ∧ p.length = 5) :
    ∃ v : Fin 5 → V, Function.Injective v ∧
      (∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1) := by
  obtain ⟨a, p, hp, hlen⟩ := h5
  cases p with
  | nil => simp at hlen
  | @cons _ b _ hab p1 =>
    cases p1 with
    | nil => simp at hlen
    | @cons _ c _ hbc p2 =>
      cases p2 with
      | nil => simp at hlen
      | @cons _ d _ hcd p3 =>
        cases p3 with
        | nil => simp at hlen
        | @cons _ e _ hde p4 =>
          cases p4 with
          | nil => simp at hlen
          | @cons _ f _ hef p5 =>
            cases p5 with
            | cons _ _ => simp at hlen
            | nil =>
              have hnd : [b, c, d, e, a].Nodup := by
                simpa using hp.support_nodup
              let v : Fin 5 → V := ![a, b, c, d, e]
              have hinj : Function.Injective v := by
                intro i j hij
                fin_cases i <;> fin_cases j <;> simp [v] at hij ⊢ <;>
                  (simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
                    not_or] at hnd; tauto)
              have hadj_succ : ∀ i : Fin 5, G.Adj (v i) (v (i + 1)) := by
                intro i
                fin_cases i
                · exact hab
                · exact hbc
                · exact hcd
                · exact hde
                · exact hef
              have hno_two : ∀ i : Fin 5, ¬ G.Adj (v i) (v (i + 2)) := by
                intro i hadj
                have h1 := hadj_succ i
                have h2 : G.Adj (v (i + 1)) (v (i + 2)) :=
                  (show i + 1 + 1 = i + 2 by fin_cases i <;> decide) ▸ hadj_succ (i + 1)
                have htri : G.IsNClique 3 {v i, v (i + 1), v (i + 2)} := by
                  refine ⟨?_, ?_⟩
                  · intro x hx y hy hne
                    simp only [mem_coe, mem_insert, mem_singleton] at hx hy
                    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
                    · exact (hne rfl).elim
                    · exact h1
                    · exact hadj
                    · exact h1.symm
                    · exact (hne rfl).elim
                    · exact h2
                    · exact hadj.symm
                    · exact h2.symm
                    · exact (hne rfl).elim
                  · have hne01 : v i ≠ v (i + 1) := fun h => absurd (hinj h) (by fin_cases i <;> decide)
                    have hne02 : v i ≠ v (i + 2) := fun h => absurd (hinj h) (by fin_cases i <;> decide)
                    have hne12 : v (i + 1) ≠ v (i + 2) := fun h => absurd (hinj h) (by fin_cases i <;> decide)
                    rw [card_insert_of_notMem (by simp [hne01, hne02]),
                      card_insert_of_notMem (by simp [hne12]), card_singleton]
                exact htf {v i, v (i + 1), v (i + 2)} htri
              refine ⟨v, hinj, fun i j => ?_⟩
              constructor
              · intro h
                by_contra hnot
                fin_cases i <;> fin_cases j <;> simp at hnot <;>
                  first
                  | exact h.ne rfl
                  | exact hno_two 0 h
                  | exact hno_two 1 h
                  | exact hno_two 2 h
                  | exact hno_two 3 h
                  | exact hno_two 4 h
                  | exact hno_two 0 h.symm
                  | exact hno_two 1 h.symm
                  | exact hno_two 2 h.symm
                  | exact hno_two 3 h.symm
                  | exact hno_two 4 h.symm
              · rintro (rfl | rfl)
                · exact hadj_succ i
                · exact (hadj_succ j).symm

/- Count attachments to the ten induced paths, with multiplicity two on
three-vertex paths. A vertex off the cycle contributes ten whether it has
one or two contacts. A cycle vertex contributes four. -/
private def path (k : Bool) (i : Fin 5) : Finset (Fin 5) :=
  if k then {i,i+1,i+2,i+3} else {i,i+1,i+2}

private def cost (s e : Finset (Fin 5)) (k : Bool) (i : Fin 5) : ℕ :=
  if Disjoint e (path k i) ∧ (path k i ∩ s).card = 1 then 1 else 0

private def weight (s e : Finset (Fin 5)) : ℕ :=
  ∑ i, (2 * cost s e false i + cost s e true i)

set_option maxHeartbeats 2000000 in
private theorem cost_external : ∀ s : Finset (Fin 5),
    s.Nonempty → (∀ i ∈ s, i + 1 ∉ s) → weight s ∅ = 10 := by
  decide +kernel

private theorem cost_internal : ∀ j : Fin 5,
    weight (univ.filter fun i => i = j + 1 ∨ j = i + 1) {j} = 4 := by
  decide +kernel

private theorem cycle_alpha : ∀ s : Finset (Fin 5),
    (∀ i ∈ s, i + 1 ∉ s) → s.card ≤ 2 := by
  decide +kernel

omit [Fintype V] in
private lemma no_triangle (htf : G.CliqueFree 3) {x y z : V}
    (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z) : False := by
  apply htf {x,y,z}
  constructor
  · intro a ha b hb hn
    simp only [mem_coe, mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact (hn rfl).elim | exact xy | exact xy.symm | exact xz | exact xz.symm |
        exact yz | exact yz.symm
  · simp [xy.ne, xz.ne, yz.ne]

set_option maxHeartbeats 1100000 in
omit [Fintype V] in
private lemma path_tree (v : Fin 5 → V) (hv : Function.Injective v)
    (ha : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1)
    (k : Bool) (i : Fin 5) :
    (G.induce (↑((path k i).image v) : Set V)).IsTree := by
  have h1 : G.Adj (v i) (v (i+1)) := (ha _ _).mpr (Or.inl rfl)
  have h2 : G.Adj (v (i+1)) (v (i+2)) := (ha _ _).mpr (by fin_cases i <;> decide)
  have h3 : G.Adj (v (i+2)) (v (i+3)) := (ha _ _).mpr (by fin_cases i <;> decide)
  have n2 : ¬ G.Adj (v i) (v (i+2)) := by rw [ha]; fin_cases i <;> decide
  have ne : v i ≠ v (i+2) := fun h => absurd (hv h) (by fin_cases i <;> decide)
  cases k
  · rw [show path false i = {i,i+1,i+2} from rfl, image_insert, image_insert, image_singleton]
    apply (induced_p2_isTree h2).induce_insert_of_unique_adj
      (show v i ∉ ({v (i+1),v (i+2)} : Finset V) by simp [h1.ne, ne]) (mem_insert_self _ _) h1
    intro y hy hiy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl|rfl
    · rfl
    · exact (n2 hiy).elim
  · rw [show path true i = {i,i+1,i+2,i+3} from rfl, image_insert, image_insert, image_insert, image_singleton]
    exact induced_p4_isTree h1 h2 h3 n2
      (by rw [ha]; fin_cases i <;> decide) (by rw [ha]; fin_cases i <;> decide)
      ne (fun h => absurd (hv h) (by fin_cases i <;> decide))
      (fun h => absurd (hv h) (by fin_cases i <;> decide))

variable [DecidableRel G.Adj]

private def contacts (G : SimpleGraph V) [DecidableRel G.Adj] (v : Fin 5 → V) (x : V) :=
  univ.filter fun i => G.Adj x (v i)

private def place (v : Fin 5 → V) (x : V) := univ.filter fun i => v i = x

private lemma cost_path_le (ht : largestInducedTreeSize G ≤ 7)
    (v : Fin 5 → V) (hv : Function.Injective v)
    (ha : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1)
    (I : Finset V) (hi : G.IsIndepSet (I : Set V)) (k : Bool) (i : Fin 5) :
    (∑ x ∈ I, cost (contacts G v x) (place v x) k i) + (path k i).card ≤ 7 := by
  let T := (path k i).image v
  let S := I.filter fun x =>
    Disjoint (place v x) (path k i) ∧ (path k i ∩ contacts G v x).card = 1
  have hd : Disjoint S T := by
    refine disjoint_left.mpr fun x hx h => ?_
    obtain ⟨j, hj, hjx⟩ := mem_image.mp h
    exact disjoint_left.mp (mem_filter.mp hx).2.1
      (mem_filter.mpr ⟨mem_univ _, hjx⟩) hj
  have hsi : G.IsIndepSet (S : Set V) := hi.mono (by exact_mod_cast filter_subset _ _)
  have ht' := tree_add_unique_leaves T S (path_tree v hv ha k i) hd hsi (by
    intro x hx
    obtain ⟨j, hj⟩ := card_eq_one.mp (mem_filter.mp hx).2.2
    have hj' := mem_inter.mp (hj.symm ▸ mem_singleton_self j :
      j ∈ path k i ∩ contacts G v x)
    refine ⟨v j, mem_image_of_mem _ hj'.1, (mem_filter.mp hj'.2).2, ?_⟩
    intro y hy hxy
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hy
    have hm : l ∈ path k i ∩ contacts G v x :=
      mem_inter.mpr ⟨hl, mem_filter.mpr ⟨mem_univ l, hxy⟩⟩
    rw [hj, mem_singleton] at hm
    rw [hm])
  have he := (card_le_largestInducedTreeSize ht').trans ht
  rw [card_union_of_disjoint hd.symm, show T.card = (path k i).card from
    card_image_of_injective _ hv, Nat.add_comm, show S.card = _ from card_filter _ _] at he
  exact he

private lemma far_vertex (ht : largestInducedTreeSize G ≤ 7)
    (htf : G.CliqueFree 3) (hα : 7 ≤ G.indepNum)
    (v : Fin 5 → V) (hv : Function.Injective v)
    (ha : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1) :
    ∃ x : V, ∀ i, ¬ G.Adj x (v i) := by
  by_contra! h
  obtain ⟨I, hI⟩ := G.maximumIndepSet_exists
  have hi := hI.isIndepSet
  have hc := G.maximumIndepSet_card_eq_indepNum I hI
  let C := univ.image v
  let J := univ.filter fun i => v i ∈ I
  have hj : J.card ≤ 2 := by
    apply cycle_alpha
    intro i hu hw
    have he := (ha i (i+1)).mpr (Or.inl rfl)
    exact hi (mem_filter.mp hu).2 (mem_filter.mp hw).2 he.ne he
  have hic : (I ∩ C).card ≤ 2 := by
    have hsub : I ∩ C ⊆ J.image v := by
      intro x hx
      obtain ⟨hi', hm⟩ := mem_inter.mp hx
      obtain ⟨i, hu, rfl⟩ := mem_image.mp hm
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hu, hi'⟩)
    exact (card_le_card hsub).trans (card_image_le.trans hj)
  have hw (x : V) : weight (contacts G v x) (place v x) + (if x ∈ C then 6 else 0) = 10 := by
    by_cases hx : x ∈ C
    · rw [if_pos hx]
      obtain ⟨j, _, rfl⟩ := mem_image.mp hx
      have hp : place v (v j) = {j} := by ext; simp [place, hv.eq_iff]
      have hm : contacts G v (v j) = univ.filter fun i => i = j + 1 ∨ j = i + 1 := by
        ext; simp [contacts, ha]
      rw [hp, hm, cost_internal]
    · have hp : place v x = ∅ := by
        ext i
        have hn : v i ≠ x := fun he => hx (mem_image.mpr ⟨i, mem_univ _, he⟩)
        simp [place, hn]
      rw [hp, if_neg hx, Nat.add_zero]
      apply cost_external
      · obtain ⟨j, hj'⟩ := h x
        exact ⟨j, mem_filter.mpr ⟨mem_univ _,hj'⟩⟩
      · intro i hi' hj'
        exact no_triangle htf (mem_filter.mp hi').2 (mem_filter.mp hj').2
          ((ha i (i+1)).mpr (Or.inl rfl))
  have hup : (∑ x ∈ I, weight (contacts G v x) (place v x)) ≤ 55 := by
    unfold weight
    rw [sum_comm]
    have hb : ∀ k i, (path k i).card = if k then 4 else 3 := by decide +kernel
    have h55 : 55 = ∑ _i : Fin 5, (11 : ℕ) := by simp
    rw [h55]
    refine sum_le_sum fun i _ => ?_
    rw [sum_add_distrib, ← mul_sum]
    have h3 := cost_path_le ht v hv ha I hi false i
    have h4 := cost_path_le ht v hv ha I hi true i
    rw [hb] at h3 h4
    simp only [Bool.false_eq_true, ↓reduceIte] at h3 h4
    omega
  have hsum := sum_congr (s₁ := I) rfl (fun x _ => hw x)
  rw [sum_add_distrib, sum_ite_mem] at hsum
  simp only [sum_const, smul_eq_mul] at hsum
  omega

omit [DecidableEq V] in
private lemma boundary (hg : G.Connected) (v : Fin 5 → V)
    (ha : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1)
    (hf : ∃ x : V, ∀ i, ¬ G.Adj x (v i)) :
    ∃ x y : V, (∀ i, ¬ G.Adj x (v i)) ∧ G.Adj x y ∧ ∃ i, G.Adj y (v i) := by
  obtain ⟨a, ha'⟩ := hf
  by_contra hn
  have spread (b : V) : ∀ i, ¬ G.Adj b (v i) := by
    have hr := (G.reachable_iff_reflTransGen a b).mp (hg a b)
    induction hr with
    | refl => exact ha'
    | tail _ he ih => exact fun i h => hn ⟨_, _, ih, he, i, h⟩
  exact spread (v 0) (0+1) ((ha _ _).mpr (Or.inl rfl))

/- Finite extension argument. The graph on labels below n is specified by
its lower triangle. A row is a bit set of earlier neighbours. The first
five labels form the pentagon and label 5 is a vertex missing it.

An ask node chooses a vertex of degree below five in the labelled set.
It must have another neighbour. We enumerate all independent sets of
earlier labels for that neighbour. For requests at label 5 we take a
neighbour maximizing its pentagon mask, so later requests of this type
can use the previous maximum as an upper bound. The first request has a
positive maximum by the boundary condition.

A tree node packs an order of eight vertices into eight hex digits.
Reading from the most significant digit, every vertex after the first
has exactly one neighbour among earlier digits. -/

private abbrev Rows := ℕ → ℕ

private def extend (r : Rows) (n m : ℕ) : Rows :=
  fun j => if j = n then m else r j

private def edge (r : Rows) (i j : ℕ) : Bool :=
  (r (max i j)).testBit (min i j)

private def neighbours (r : Rows) (n u : ℕ) :=
  (List.range n).filter (edge r u)

private def masks (r : Rows) : ℕ → List ℕ
  | 0 => [0]
  | i + 1 => (masks r i).flatMap fun m =>
    if r i &&& m = 0 then [m, m ||| 2^i] else [m]

private def options (r : Rows) (n u b : ℕ) : List ℕ :=
  (masks r n).filter fun m =>
    m.testBit u && (u != 5 || (decide (m % 32 ≤ b) && (n != 6 || m % 32 != 0)))

private def nextBound (u m : ℕ) : ℕ := if u = 5 then m % 32 else 31

private def unpack : ℕ → ℕ → List ℕ
  | 0, _ => []
  | d + 1, w => (w % 16) :: unpack d (w / 16)

private def isTreeOrder (r : Rows) (n : ℕ) : List ℕ → Bool
  | [] => false
  | i :: rest => decide (i < n) &&
    (rest.isEmpty || (!rest.contains i &&
      ((rest.filter (edge r i)).length == 1) && isTreeOrder r n rest))

private inductive Cert
  | tree (order : ℕ)
  | ask (vertex : ℕ) (subtrees : List Cert)

private def covered (p : ℕ → Cert → Bool) : List ℕ → List Cert → Bool
  | [], _ => true
  | _ :: _, [] => false
  | m :: ms, c :: cs => p m c && covered p ms cs

private def verify : ℕ → Rows → ℕ → ℕ → Cert → Bool
  | 0, _, _, _, _ => false
  | _ + 1, r, n, _, .tree w => isTreeOrder r n (unpack 8 w)
  | d + 1, r, n, b, .ask u cs =>
    decide (u < n) && decide ((neighbours r n u).length < 5) &&
    covered (fun m c => verify d (extend r n m) (n+1) (nextBound u m) c)
      (options r n u b) cs

private def start : Rows
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | 4 => 9
  | _ => 0

private structure Labelled (G : SimpleGraph V) (r : Rows) (n : ℕ) (f : ℕ → V) : Prop where
  inj : ∀ i < n, ∀ j < n, f i = f j → i = j
  adj : ∀ i < n, ∀ j < n, edge r i j = true ↔ G.Adj (f i) (f j)

private lemma length_unpack (d w : ℕ) : (unpack d w).length = d := by
  induction d generalizing w with
  | zero => rfl
  | succ d ih => simp [unpack, ih]

omit [Fintype V] [DecidableRel G.Adj] in
private lemma tree_of_order {n : ℕ} {r : Rows} {f : ℕ → V} (hl : Labelled G r n f)
    (l : List ℕ) (ht : isTreeOrder r n l = true) :
    (∀ i ∈ l, i < n) ∧ (l.toFinset.image f).card = l.length ∧
      (G.induce (↑(l.toFinset.image f) : Set V)).IsTree := by
  induction l with
  | nil => simp [isTreeOrder] at ht
  | cons i l ih =>
    rw [isTreeOrder, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨hi, ht⟩ := ht
    by_cases h : l = []
    · subst l
      rw [show [i].toFinset = {i} by ext; simp, image_singleton]
      simpa [hi] using singleton_isTree (G := G) (f i)
    have hempty : l.isEmpty = false := by simpa using h
    simp only [hempty, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true',
      beq_iff_eq] at ht
    obtain ⟨⟨hnot, hone⟩, hl'⟩ := ht
    have hne : i ∉ l := by simpa using hnot
    obtain ⟨hb, hc, htree⟩ := ih hl'
    have hn : f i ∉ l.toFinset.image f := by
      intro hm
      obtain ⟨j,hj,he⟩ := mem_image.mp hm
      have hj' := List.mem_toFinset.mp hj
      exact hne ((hl.inj j (hb j hj') i hi he) ▸ hj')
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hm
      · exact hi
      · exact hb _ hm
    · rw [List.toFinset_cons, image_insert, card_insert_of_notMem hn, hc, List.length_cons]
    · obtain ⟨j,hj⟩ := List.length_eq_one_iff.mp hone
      have hj' : j ∈ l.filter (edge r i) := by rw [hj]; simp
      obtain ⟨hm, he⟩ := List.mem_filter.mp hj'
      rw [List.toFinset_cons, image_insert]
      apply htree.induce_insert_of_unique_adj hn
        (mem_image_of_mem _ (List.mem_toFinset.mpr hm)) ((hl.adj _ hi j (hb j hm)).mp he)
      intro y hy hay
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
      have hk' := List.mem_toFinset.mp hk
      have hm' : k ∈ l.filter (edge r i) :=
        List.mem_filter.mpr ⟨hk', (hl.adj i hi k (hb k hk')).mpr hay⟩
      rw [hj, List.mem_singleton] at hm'
      rw [hm']

private lemma covered_mem {p : ℕ → Cert → Bool} {l : List ℕ} {cs : List Cert}
    (h : covered p l cs = true) {m : ℕ} (hm : m ∈ l) : ∃ c, p m c = true := by
  induction l generalizing cs with
  | nil => simp at hm
  | cons a l ih =>
    cases cs with
    | nil => simp [covered] at h
    | cons c cs =>
      rw [covered, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hm with rfl | hs
      · exact ⟨_, h.1⟩
      · exact ih h.2 hs

private def observe (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℕ → V) (y : V) :
    ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    if G.Adj y (f k) then observe G f y k ||| 2^k else observe G f y k

omit [Fintype V] [DecidableEq V] in
private lemma observe_bit (f : ℕ → V) (y : V) (k i : ℕ) :
    (observe G f y k).testBit i = true ↔ i < k ∧ G.Adj y (f i) := by
  induction k with
  | zero => simp [observe]
  | succ k ih =>
    rw [observe]
    split
    · rename_i hk
      rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq]
      by_cases he : k = i
      · subst i; simp [hk]
      · rw [or_iff_left he, show (i < k+1) = (i < k) by apply propext; omega]
    · rename_i hk
      rw [ih]
      by_cases he : k = i
      · subst i; simp [hk]
      · rw [show (i < k+1) = (i < k) by apply propext; omega]

omit [Fintype V] [DecidableEq V] in
private lemma observe_five (f : ℕ → V) (y : V) {n : ℕ} (hn : 5 ≤ n) :
    observe G f y n % 32 = observe G f y 5 := by
  change observe G f y n % 2^5 = _
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Bool.eq_iff_iff, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq,
    observe_bit, observe_bit]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1.trans_le hn, h.2⟩⟩

omit [Fintype V] in
private lemma masks_cover (htf : G.CliqueFree 3)
    {r : Rows} {n : ℕ} {f : ℕ → V} (hl : Labelled G r n f)
    (y : V) {k : ℕ} (hk : k ≤ n) : observe G f y k ∈ masks r k := by
  induction k with
  | zero => exact List.mem_singleton.mpr rfl
  | succ k ih =>
    rw [masks, List.mem_flatMap]
    refine ⟨observe G f y k, ih (by omega), ?_⟩
    rw [observe]
    by_cases hy : G.Adj y (f k)
    · have heq : r k &&& observe G f y k = 0 := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Bool.eq_iff_iff, Nat.testBit_and, Bool.and_eq_true, observe_bit]
        simp only [Nat.zero_testBit, Bool.false_eq_true, iff_false]
        rintro ⟨hb, hi, hyi⟩
        have he : edge r k i = true := by
          simpa [edge, max_eq_left hi.le, min_eq_right hi.le] using hb
        exact no_triangle htf hy hyi ((hl.adj k (by omega) i (by omega)).mp he)
      simp [hy, heq]
    · rw [if_neg hy]
      split <;> simp

private def Outside (n : ℕ) (f : ℕ → V) (x : V) := ∀ i < n, f i ≠ x

private def more (f : ℕ → V) (n : ℕ) (y : V) : ℕ → V := fun i => if i = n then y else f i

omit [Fintype V] [DecidableEq V] in
private lemma labelled_more {r : Rows} {n : ℕ} {f : ℕ → V} {y : V}
    (hl : Labelled G r n f) (ho : Outside n f y) :
    Labelled G (extend r n (observe G f y n)) (n+1) (more f n y) := by
  constructor
  · intro i hi j hj he
    rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl | hi <;>
      rcases Nat.lt_succ_iff.mp hj |>.eq_or_lt with rfl | hj
    · rfl
    · simp [more, hj.ne, (ho j hj).symm] at he
    · simp [more, hi.ne, ho i hi] at he
    · exact hl.inj i hi j hj (by simpa [more, hi.ne, hj.ne] using he)
  · intro i hi j hj
    rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl | hi <;>
      rcases Nat.lt_succ_iff.mp hj |>.eq_or_lt with rfl | hj
    · simp [edge, extend, observe_bit, more]
    · simp [edge, extend, observe_bit, more, hj, hj.ne, max_eq_left hj.le, min_eq_right hj.le]
    · simp [edge, extend, observe_bit, more, hi, hi.ne, max_eq_right hi.le, min_eq_left hi.le, adj_comm]
    · have hmax : max i j ≠ n := (max_lt hi hj).ne
      simpa [edge, more, extend, hmax, hi.ne, hj.ne] using hl.adj i hi j hj

private lemma new_neighbour (hdeg : ∀ x : V, 5 ≤ (G.neighborFinset x).card)
    {r : Rows} {n u : ℕ} {f : ℕ → V}
    (hl : Labelled G r n f) (hu : u < n) (hsmall : (neighbours r n u).length < 5) :
    ∃ y, Outside n f y ∧ G.Adj (f u) y := by
  let S := (neighbours r n u).toFinset.image f
  have hs : S.card < (G.neighborFinset (f u)).card :=
    (card_image_le.trans (List.toFinset_card_le _)).trans_lt (hsmall.trans_le (hdeg _))
  obtain ⟨y,hy,hny⟩ := exists_mem_notMem_of_card_lt_card hs
  have he := (G.mem_neighborFinset _ _).mp hy
  refine ⟨y, ?_, he⟩
  intro i hi hei
  subst y
  apply hny
  exact mem_image_of_mem _ (List.mem_toFinset.mpr (List.mem_filter.mpr
    ⟨List.mem_range.mpr hi, (hl.adj _ hu i hi).mpr he⟩))

private def Bound (G : SimpleGraph V) [DecidableRel G.Adj] (n b : ℕ) (f : ℕ → V) : Prop :=
  (∀ y : V, Outside n f y → G.Adj (f 5) y → observe G f y 5 ≤ b) ∧
    (n = 6 → ∃ y, Outside n f y ∧ G.Adj (f 5) y ∧ 0 < observe G f y 5)

omit [Fintype V] [DecidableEq V] in
private lemma observe_more (x y : V) {n : ℕ} (hn : 6 ≤ n) (f : ℕ → V) :
    observe G (more f n x) y 5 = observe G f y 5 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Bool.eq_iff_iff, observe_bit, observe_bit]
  by_cases hi : i < 5
  · simp [more, show i ≠ n by omega]
  · simp [hi]

private lemma choose_extension (hdeg : ∀ x : V, 5 ≤ (G.neighborFinset x).card)
    (htf : G.CliqueFree 3) {r : Rows} {n b u : ℕ} {f : ℕ → V}
    (hn : 6 ≤ n) (hl : Labelled G r n f) (hb : Bound G n b f)
    (hu : u < n) (hsmall : (neighbours r n u).length < 5) :
    ∃ m ∈ options r n u b, ∃ g : ℕ → V,
      Labelled G (extend r n m) (n+1) g ∧ Bound G (n+1) (nextBound u m) g := by
  classical
  let S := univ.filter fun y => Outside n f y ∧ G.Adj (f u) y
  have hm (y : V) : y ∈ S ↔ Outside n f y ∧ G.Adj (f u) y := by simp [S]
  obtain ⟨z,hz⟩ := new_neighbour hdeg hl hu hsmall
  obtain ⟨y,hy,hmax⟩ := exists_max_image S (fun y => observe G f y 5) ⟨z,(hm _).mpr hz⟩
  obtain ⟨ho,ha⟩ := (hm y).mp hy
  have heq := observe_five (G := G) f y (show 5 ≤ n by omega)
  refine ⟨observe G f y n, ?_, more f n y, labelled_more hl ho, ?_⟩
  · rw [options, List.mem_filter]
    refine ⟨masks_cover htf hl y le_rfl, ?_⟩
    rw [Bool.and_eq_true, observe_bit]
    refine ⟨⟨hu, ha.symm⟩, ?_⟩
    by_cases h5 : u = 5
    · subst u
      have hyb := hb.1 y ho ha
      by_cases h6 : n = 6
      · obtain ⟨w,hw,hw',hp⟩ := hb.2 h6
        have hp' := hp.trans_le (hmax w ((hm w).mpr ⟨hw, hw'⟩))
        simp [heq, hyb, hp'.ne']
      · simp [heq, hyb, h6]
    · simp [h5]
  · refine ⟨?_, fun h => by omega⟩
    intro w hw he
    rw [observe_more _ _ hn, nextBound, heq]
    split
    · rename_i h5
      subst u
      apply hmax w
      apply (hm w).mpr
      refine ⟨fun i hi => ?_, ?_⟩
      · simpa [more, hi.ne] using hw i (by omega)
      · simpa [more, show 5 ≠ n by omega] using he
    · have hw' := observe_five (G := G) f w (show 5 ≤ n by omega)
      omega

private theorem verify_sound (hdeg : ∀ x : V, 5 ≤ (G.neighborFinset x).card)
    (htf : G.CliqueFree 3) (ht : largestInducedTreeSize G ≤ 7)
    {r : Rows} {n b : ℕ} {f : ℕ → V} (hn : 6 ≤ n)
    (hl : Labelled G r n f) (hb : Bound G n b f) {d : ℕ} {c : Cert}
    (hv : verify d r n b c = true) : False := by
  induction d generalizing r n b f c with
  | zero => simp [verify] at hv
  | succ d ih =>
    cases c with
    | tree w =>
      rw [verify] at hv
      obtain ⟨_, hc, ht'⟩ := tree_of_order hl _ hv
      have h := (card_le_largestInducedTreeSize ht').trans ht
      rw [hc, length_unpack] at h
      omega
    | ask u cs =>
      rw [verify, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hv
      obtain ⟨m,hm,g,hg,hb'⟩ := choose_extension hdeg htf hn hl hb hv.1.1 hv.1.2
      obtain ⟨c',hc'⟩ := covered_mem hv.2 hm
      exact ih (by omega) hg hb' hc'

omit [Fintype V] [DecidableEq V] in
private lemma seed (v : Fin 5 → V) (hv : Function.Injective v)
    (ha : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1)
    {x y : V} (hx : ∀ i, ¬ G.Adj x (v i)) (hxy : G.Adj x y)
    (hy : ∃ i, G.Adj y (v i)) :
    ∃ f : ℕ → V, Labelled G start 6 f ∧ Bound G 6 31 f := by
  let f : ℕ → V := fun i => if h : i < 5 then v ⟨i,h⟩ else x
  have hf (i : ℕ) (hi : i < 5) : f i = v ⟨i,hi⟩ := dif_pos hi
  have h5 : f 5 = x := dif_neg (by decide)
  have hne (i : Fin 5) : x ≠ v i := by
    intro he
    have had := (ha i (i+1)).mpr (Or.inl rfl)
    rw [← he] at had
    exact hx _ had
  have he : ∀ i j : Fin 5, edge start i j = true ↔ j = i+1 ∨ i = j+1 := by decide +kernel
  have he5 : ∀ i : Fin 6, edge start 5 i = false ∧ edge start i 5 = false := by decide +kernel
  refine ⟨f, ⟨?_,?_⟩,?_,?_⟩
  · intro i hi j hj hij
    rcases (show i ≤ 5 by omega).eq_or_lt with rfl | hi' <;>
      rcases (show j ≤ 5 by omega).eq_or_lt with rfl | hj'
    · rfl
    · rw [h5, hf _ hj'] at hij
      exact (hne _ hij).elim
    · rw [h5, hf _ hi'] at hij
      exact (hne _ hij.symm).elim
    · rw [hf _ hi', hf _ hj'] at hij
      exact congrArg Fin.val (hv hij)
  · intro i hi j hj
    rcases (show i ≤ 5 by omega).eq_or_lt with rfl | hi' <;>
      rcases (show j ≤ 5 by omega).eq_or_lt with rfl | hj'
    · simp [edge, start]
    · rw [(he5 ⟨j,hj⟩).1, h5, hf _ hj']
      simp [hx]
    · rw [(he5 ⟨i,hi⟩).2, h5, hf _ hi']
      simp [adj_comm, hx]
    · rw [hf _ hi', hf _ hj', ha]
      exact he ⟨i,hi'⟩ ⟨j,hj'⟩
  · intro w _ _
    have hm := observe_five (G := G) f w le_rfl
    omega
  · intro _
    refine ⟨y, ?_, by rwa [h5], ?_⟩
    · intro i hi
      rcases (show i ≤ 5 by omega).eq_or_lt with rfl | hi'
      · rw [h5]; exact hxy.ne
      · rw [hf _ hi']
        intro h
        exact hx _ (h.symm ▸ hxy)
    · obtain ⟨i,hi⟩ := hy
      have ho := (observe_bit (G := G) f y 5 i).mpr ⟨i.isLt, by rwa [hf _ i.isLt]⟩
      by_contra! hz
      rw [show observe G f y 5 = 0 by omega] at ho
      simp at ho

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private def branch0 : Cert :=
  .ask 5 [.ask 5 [.tree 0x85640127], .ask 5 [.ask 5 [.tree 0x95640128], .ask 5 [.ask 5 [.tree
    0xa5640129], .tree 0x94012678, .tree 0x93210567, .tree 0x92103567, .tree 0x91023567, .tree
    0x91024678, .tree 0x90123567, .tree 0x90124678, .tree 0x90143678], .tree 0x83210567, .tree
    0x82103567, .tree 0x81023567, .ask 5 [.tree 0x95678102, .tree 0x93210567, .tree 0x92103567, .tree
    0x91023567, .tree 0x91024678, .tree 0x90123567, .tree 0x90124678, .ask 5 [.tree 0xa5678102, .tree
    0xa2103567, .tree 0xa1023567, .tree 0xa0123567, .tree 0xa0143679]], .tree 0x80123567, .ask 5
    [.tree 0x95678012, .tree 0x93210567, .tree 0x92103567, .tree 0x91023567, .tree 0x90123567, .tree
    0x90124678, .tree 0x92134678], .ask 5 [.tree 0x95678023, .tree 0x92103567, .tree 0x91023567,
    .tree 0x90123567, .tree 0x90143678]], .ask 5 [.tree 0x85673210, .tree 0x85640127, .ask 5 [.tree
    0x95673210, .tree 0x95640138, .tree 0x91056738, .tree 0x90156738], .ask 5 [.tree 0x95673210,
    .tree 0x91043678, .tree 0x90143678], .ask 5 [.tree 0x95673210, .tree 0x90143678], .ask 5 [.tree
    0x95673210, .tree 0x95673801, .tree 0x91043678, .tree 0x90143678, .tree 0x90143678]], .ask 5
    [.tree 0x85672103, .tree 0x85640137, .ask 5 [.tree 0x95672103, .tree 0x91024678, .tree
    0x90124678], .ask 5 [.tree 0x95672103, .tree 0x90124678]], .ask 5 [.tree 0x85671023, .tree
    0x85640327, .ask 5 [.tree 0x95671023, .tree 0x90124678]], .ask 5 [.ask 5 [.tree 0x95640128], .ask
    5 [.tree 0x95683210, .tree 0x95640128, .tree 0x92340678, .ask 5 [.tree 0xa5683210, .tree
    0xa1024679, .tree 0xa0124679], .tree 0x90432678, .ask 5 [.tree 0xa5683210, .tree 0xa5683901,
    .tree 0xa1043689, .tree 0xa0143689, .tree 0xa0143689]], .ask 5 [.tree 0x95682103, .tree
    0x92104678, .tree 0x91024678, .tree 0x90124678], .ask 5 [.tree 0x95681023, .tree 0x91024678,
    .tree 0x90124678], .ask 5 [.ask 5 [.tree 0xa5640129], .tree 0x93240678, .tree 0x92104678, .tree
    0x91024678, .tree 0x91024678, .tree 0x90124678, .tree 0x90124678, .ask 5 [.tree 0xa5789024, .tree
    0xa2104678, .tree 0xa1024678, .tree 0xa0124678, .tree 0xa0146789]], .ask 5 [.tree 0x95680123,
    .tree 0x90124678], .ask 5 [.tree 0x95647128, .tree 0x95647128, .tree 0x92104678, .tree
    0x91024678, .tree 0x90124678, .tree 0x90124678, .ask 5 [.tree 0xa5647128, .tree 0xa2104678, .tree
    0xa1024678, .tree 0xa0124678, .tree 0xa0146789]], .ask 5 [.ask 5 [.tree 0xa5640129], .ask 5
    [.tree 0xa5692103, .tree 0xa2104679, .tree 0xa1024679, .tree 0xa0124679], .ask 5 [.tree
    0xa5691023, .tree 0xa1024679, .tree 0xa0124679], .ask 5 [.tree 0xa5690123, .tree 0xa0124679],
    .ask 5 [.tree 0xa5713489, .tree 0xa2134689, .tree 0xa1043689, .tree 0xa0143689, .tree
    0xa0143689]]], .ask 5 [.tree 0x85670123, .tree 0x85643217], .ask 5 [.ask 5 [.tree 0x95640128],
    .ask 5 [.tree 0x95683210, .tree 0x95640128, .tree 0x92134678, .tree 0x91234678, .ask 5 [.tree
    0xa5683210, .tree 0xa0124679], .tree 0x92134678], .ask 5 [.tree 0x95682103, .tree 0x92104678,
    .tree 0x91024678, .tree 0x90124678], .ask 5 [.tree 0x95681023, .tree 0x91024678, .tree
    0x90124678], .ask 5 [.tree 0x95680123, .tree 0x90124678], .ask 5 [.ask 5 [.tree 0xa5640129],
    .tree 0x93214678, .tree 0x92104678, .tree 0x91024678, .tree 0x90124678, .tree 0x90124678, .tree
    0x92134678], .ask 5 [.tree 0x95647821, .tree 0x92134678, .tree 0x91234678, .tree 0x95647821,
    .tree 0x92134678]], .ask 5 [.ask 5 [.tree 0x95640128], .ask 5 [.tree 0x95682103, .tree
    0x95640138, .tree 0x91234678, .ask 5 [.tree 0xa5682103, .tree 0xa0124689]], .ask 5 [.tree
    0x95681023, .tree 0x91043678, .tree 0x90143678], .ask 5 [.tree 0x95680123, .tree 0x90143678],
    .ask 5 [.ask 5 [.tree 0xa5640129], .tree 0x92134678, .tree 0x91043678, .tree 0x90143678, .tree
    0x90143678]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private def branch1 : Cert :=
  .ask 5 [.ask 5 [.tree 0x85632107], .ask 5 [.ask 5 [.tree 0x95632108], .ask 5 [.ask 5 [.tree
    0xa5632109], .tree 0x93210678, .tree 0x92103678, .tree 0x91023678, .tree 0x90123678, .tree
    0x90143678], .tree 0x82104567, .tree 0x81024567, .tree 0x80124567, .ask 5 [.tree 0x95678014,
    .tree 0x92104567, .tree 0x91024567, .tree 0x90124567, .tree 0x90143678]], .ask 5 [.tree
    0x85672104, .tree 0x85634017, .ask 5 [.tree 0x95672104, .tree 0x91023678, .tree 0x90123678], .ask
    5 [.tree 0x95672104, .tree 0x90123678]], .ask 5 [.tree 0x85671024, .tree 0x85632407, .ask 5
    [.tree 0x95671024, .tree 0x90123678]], .ask 5 [.tree 0x85670124, .tree 0x85632147], .ask 5 [.ask
    5 [.tree 0x95632108], .ask 5 [.tree 0x95682104, .tree 0x95634018, .tree 0x91234678, .ask 5 [.tree
    0xa5682104, .tree 0xa0123689]], .ask 5 [.tree 0x95681024, .tree 0x91043678, .tree 0x90143678],
    .ask 5 [.tree 0x95680124, .tree 0x90143678], .ask 5 [.ask 5 [.tree 0xa5632109], .tree 0x92134678,
    .tree 0x91043678, .tree 0x90143678, .tree 0x90143678]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private def branch2 : Cert :=
  .ask 5 [.ask 5 [.tree 0x85621037], .ask 5 [.ask 5 [.tree 0x95621038], .ask 5 [.ask 5 [.tree
    0xa5621039], .tree 0x92103678, .tree 0x91023678, .tree 0x90123678], .tree 0x81043567, .tree
    0x80143567], .ask 5 [.tree 0x85671043, .tree 0x85623407, .ask 5 [.tree 0x95671043, .tree
    0x90123678]], .ask 5 [.tree 0x85670143, .tree 0x85621347]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private def branch3 : Cert :=
  .ask 5 [.ask 5 [.tree 0x85621037], .ask 5 [.tree 0x85621037, .tree 0x85621037, .ask 5 [.tree
    0x95621037, .tree 0x95740128, .ask 5 [.tree 0xa5621037, .tree 0xa2103689, .tree 0xa1023689, .tree
    0xa0123689], .tree 0x91043678, .tree 0x90143678, .tree 0x90143678], .ask 5 [.tree 0x95621037,
    .tree 0x95640138, .ask 5 [.tree 0xa5621037, .tree 0xa1023689, .tree 0xa0123689], .ask 5 [.tree
    0xa5621037, .tree 0xa0123689]], .ask 5 [.tree 0x95621037, .tree 0x91043678, .tree 0x90143678],
    .ask 5 [.tree 0x95621037, .ask 5 [.tree 0xa5621037, .tree 0xa5740129, .tree 0xa5678103, .tree
    0xa1043679, .tree 0xa0143679, .tree 0xa0143679], .tree 0x95678103, .ask 5 [.tree 0xa5621037,
    .tree 0xa1024789, .tree 0xa0124789], .ask 5 [.tree 0xa5621037, .tree 0xa3240789, .tree
    0xa2104789, .tree 0xa1024789, .tree 0xa1024789, .tree 0xa0124789, .tree 0xa0124789, .tree
    0xa0146789], .ask 5 [.tree 0xa5621037, .tree 0xa0124789], .ask 5 [.tree 0xa5621037, .tree
    0xa5627890, .tree 0xa2104789, .tree 0xa1024789, .tree 0xa0124789, .tree 0xa0124789, .tree
    0xa0146789], .ask 5 [.tree 0xa5621037, .tree 0xa5678103, .tree 0xa1043679, .tree 0xa0143679,
    .tree 0xa0143679]], .ask 5 [.tree 0x95621037, .tree 0x90143678], .ask 5 [.tree 0x95621037, .ask 5
    [.tree 0xa5621037, .tree 0xa5740129, .tree 0xa5678013, .tree 0xa1043679, .tree 0xa0143679, .tree
    0xa0143679], .tree 0x95678013, .ask 5 [.tree 0xa5621037, .tree 0xa1024789, .tree 0xa0124789],
    .ask 5 [.tree 0xa5621037, .tree 0xa0124789], .ask 5 [.tree 0xa5621037, .tree 0xa3214789, .tree
    0xa2104789, .tree 0xa1024789, .tree 0xa0124789, .tree 0xa0124789, .tree 0xa0146789], .ask 5
    [.tree 0xa5621037, .tree 0xa5678013, .tree 0xa1043679, .tree 0xa0143679, .tree 0xa0143679]], .ask
    5 [.tree 0x95621037, .ask 5 [.tree 0xa5621037, .tree 0xa5640139, .tree 0xa1043678, .tree
    0xa0143678], .tree 0x91043678, .tree 0x90143678, .tree 0x90143678]], .ask 5 [.ask 5 [.tree
    0x95621038], .ask 5 [.tree 0x95621078, .tree 0x93210678, .tree 0x92103678, .tree 0x91023678,
    .tree 0x90123678, .tree 0x90143678], .ask 5 [.tree 0x95782104, .tree 0x92103678, .tree
    0x91023678, .tree 0x90123678], .ask 5 [.tree 0x95781024, .tree 0x91023678, .tree 0x90123678],
    .ask 5 [.tree 0x95780124, .tree 0x90123678], .ask 5 [.tree 0x95673801, .tree 0x95673801, .tree
    0x91043678, .tree 0x90143678, .tree 0x90143678]], .ask 5 [.tree 0x85640137, .tree 0x85640137,
    .ask 5 [.tree 0x95640137, .tree 0x91023678, .tree 0x90123678], .ask 5 [.tree 0x95640137, .tree
    0x90123678]], .ask 5 [.ask 5 [.tree 0x95621038], .ask 5 [.tree 0x95621038, .tree 0x95621038,
    .tree 0x93401678, .ask 5 [.tree 0xa5621038, .tree 0xa2103679, .tree 0xa1023679, .tree
    0xa0123679], .tree 0x91043678, .tree 0x91035678, .tree 0x90143678, .tree 0x90135678, .tree
    0x90143678], .ask 5 [.ask 5 [.tree 0xa5621039], .tree 0x93210678, .tree 0x92103678, .tree
    0x91023678, .tree 0x90123678, .tree 0x90143678], .ask 5 [.tree 0x95640138, .tree 0x92103678,
    .tree 0x91023678, .tree 0x90123678], .ask 5 [.ask 5 [.tree 0xa5621039], .tree 0x94013678, .tree
    0x93210678, .tree 0x92103678, .tree 0x92103678, .tree 0x91023678, .tree 0x91023678, .tree
    0x91035678, .tree 0x90123678, .tree 0x90135678, .tree 0x90143678], .ask 5 [.ask 5 [.tree
    0xa5621039], .tree 0x91023678, .tree 0x90123678], .ask 5 [.ask 5 [.tree 0xa5621039], .ask 5
    [.tree 0xa5621039, .tree 0xa5621039, .tree 0xa3210678, .tree 0xa2103678, .tree 0xa1023678, .tree
    0xa1035679, .tree 0xa0123678, .tree 0xa0135679, .tree 0xa0143679], .tree 0x93210678, .tree
    0x92103678, .tree 0x91023678, .tree 0x91023678, .ask 5 [.tree 0xa5679103, .tree 0xa3210678, .tree
    0xa2103678, .tree 0xa1023678, .tree 0xa1026789, .tree 0xa0123678, .tree 0xa0126789, .tree
    0xa0436789], .tree 0x90123678, .ask 5 [.tree 0xa5679013, .tree 0xa3210678, .tree 0xa2103678,
    .tree 0xa1023678, .tree 0xa0123678, .tree 0xa0126789, .tree 0xa2136789], .ask 5 [.ask 0 [.tree
    0xb012365a, .tree 0xb0123678, .tree 0xb012365a, .tree 0xb012367a, .tree 0xb012365a, .tree
    0xb012368a, .tree 0xb012365a, .tree 0xb014369a, .tree 0xb012375a, .tree 0xb012378a, .tree
    0xb012375a, .tree 0xb014379a, .tree 0xb012385a, .tree 0xb016789a, .tree 0xb014395a, .tree
    0xba592134, .tree 0xb0123678, .tree 0xb0138567, .tree 0xb012678a, .tree 0xb0139567, .tree
    0xb0139567, .tree 0xb013756a, .tree 0xb013789a, .tree 0xb013756a, .ask 0 [.tree 0xc012365a, .tree
    0xc0123678, .tree 0xc012365a, .tree 0xc012367a, .tree 0xc012365a, .tree 0xc012368a, .tree
    0xc012365a, .tree 0xc014369a, .tree 0xc012375a, .tree 0xc012378a, .tree 0xc012375a, .tree
    0xc014379a, .tree 0xc012385a, .tree 0xc016789a, .tree 0xc0124ba5, .tree 0xca592134, .tree
    0xc0123678, .tree 0xc0124ba5, .tree 0xc012678a, .tree 0xc0124ba5, .tree 0xc0139567, .tree
    0xc0124ba5, .tree 0xc013789a, .tree 0xc0124ba5, .tree 0xc321495b, .tree 0xc0124ba5, .tree
    0xc013689a, .tree 0xc0124ba5, .tree 0xc321495b, .tree 0xc0124ba5, .tree 0xc0136789, .tree
    0xc0124ba5, .tree 0xc013679a, .tree 0xc013567a, .tree 0xc014365a, .tree 0xc0143679, .tree
    0xc014365a, .tree 0xc0143679, .tree 0xc0143679], .tree 0xb013657a, .tree 0xb013689a, .tree
    0xb013657a, .ask 0 [.tree 0xc012365a, .tree 0xc0123678, .tree 0xc012365a, .tree 0xc012367a, .tree
    0xc012365a, .tree 0xc012368a, .tree 0xc012365a, .tree 0xc014369a, .tree 0xc012375a, .tree
    0xc012378a, .tree 0xc012375a, .tree 0xc014379a, .tree 0xc012385a, .tree 0xc016789a, .tree
    0xc0124ba5, .tree 0xca592134, .tree 0xc0123678, .tree 0xc0124ba5, .tree 0xc012678a, .tree
    0xc0124ba5, .tree 0xc0139567, .tree 0xc0124ba5, .tree 0xc013789a, .tree 0xc0124ba5, .tree
    0xc321495b, .tree 0xc0124ba5, .tree 0xc013689a, .tree 0xc0124ba5, .tree 0xc321495b, .tree
    0xc0124ba5, .tree 0xc0136789, .tree 0xc0124ba5, .tree 0xc013679a, .tree 0xc013567a, .tree
    0xc014365a, .tree 0xc0143679, .tree 0xc014365a, .tree 0xc0143679, .tree 0xc0143679], .tree
    0xb0136789, .tree 0xb0136789, .tree 0xb321495a, .tree 0xb013679a, .tree 0xb013567a, .tree
    0xb014365a, .tree 0xb0143679, .tree 0xb014365a, .tree 0xb0143679, .tree 0xb0143679], .tree
    0xa2103678, .tree 0xa1023678, .tree 0xa0123678, .tree 0xa0143679]], .ask 5 [.tree 0x95678103,
    .ask 5 [.tree 0xa5810249, .tree 0xa3210679, .tree 0xa2103679, .tree 0xa1023679, .tree 0xa0123679,
    .tree 0xa0143679], .tree 0x95678103, .ask 5 [.tree 0xa5678103, .tree 0xa1023679, .tree
    0xa0123679], .ask 5 [.tree 0xa5678103, .tree 0xa5624089, .tree 0xa2106789, .tree 0xa1026789,
    .tree 0xa1026789, .tree 0xa0126789, .tree 0xa0126789, .tree 0xa0146789], .ask 5 [.tree
    0xa5678103, .tree 0xa0123679], .ask 5 [.tree 0xa5678103, .tree 0xa3267890, .tree 0xa2106789,
    .tree 0xa1026789, .tree 0xa0126789, .tree 0xa0126789, .tree 0xa0146789], .ask 5 [.tree
    0xa5678103, .tree 0xa5678103, .tree 0xa1043679, .tree 0xa0143679, .tree 0xa0143679]], .ask 5
    [.ask 5 [.tree 0xa5621039], .tree 0x90123678], .ask 5 [.tree 0x95678013, .ask 5 [.tree
    0xa5801249, .tree 0xa3210679, .tree 0xa2103679, .tree 0xa1023679, .tree 0xa0123679, .tree
    0xa0143679], .tree 0x95678013, .ask 5 [.tree 0xa5678013, .tree 0xa1023679, .tree 0xa0123679],
    .ask 5 [.tree 0xa5678013, .tree 0xa0123679], .ask 5 [.tree 0xa5678013, .tree 0xa3216789, .tree
    0xa2106789, .tree 0xa1026789, .tree 0xa0126789, .tree 0xa0126789, .tree 0xa0146789], .ask 5
    [.tree 0xa5678013, .tree 0xa5678013, .tree 0xa1043679, .tree 0xa0143679, .tree 0xa0143679]], .ask
    5 [.ask 5 [.tree 0xa5621039], .ask 5 [.tree 0xa5640139, .tree 0xa2103679, .tree 0xa1023679, .tree
    0xa0123679], .tree 0x91043678, .tree 0x90143678, .tree 0x90143678]], .ask 5 [.ask 5 [.tree
    0x95621038], .ask 5 [.tree 0x95624078, .tree 0x91023678, .tree 0x90123678], .ask 5 [.tree
    0x95780432, .tree 0x90123678]], .ask 5 [.ask 5 [.tree 0x95621038], .ask 5 [.tree 0x95621038,
    .tree 0x95621038, .tree 0x93567108, .ask 5 [.tree 0xa5621038, .tree 0xa2103679, .tree 0xa1023679,
    .tree 0xa0123679], .ask 5 [.tree 0xa5621038, .tree 0xa1023679, .tree 0xa0123679], .ask 5 [.tree
    0xa5621038, .tree 0xa3567108, .tree 0xa5689103, .ask 2 [.tree 0xb2103658, .tree 0xb2103658, .tree
    0xb2103658, .tree 0xb2103658, .tree 0xb2103678, .tree 0xb2103678, .tree 0xb2103678, .tree
    0xb2103678, .tree 0xb2103658, .tree 0xb2103658, .tree 0xb2103658, .tree 0xb2103658, .tree
    0xb210368a, .tree 0xb8569103, .tree 0xb210368a, .ask 2 [.tree 0xc2103658, .tree 0xc2103658, .tree
    0xc2103658, .tree 0xc2103658, .tree 0xc210365b, .tree 0xc210365b, .tree 0xc210365b, .tree
    0xc210365b, .tree 0xc2103658, .tree 0xc2103658, .tree 0xc2103658, .tree 0xc2103658, .tree
    0xc210365b, .tree 0xc210365b, .tree 0xc210365b, .tree 0xc210365b, .tree 0xc210367a, .tree
    0xc2103658, .tree 0xc2103658, .tree 0xc2103658, .tree 0xc2103658, .tree 0xc210367a, .tree
    0xc014385b, .tree 0xc014385b, .tree 0xc014385b, .tree 0xc014385b, .tree 0xc0143a5b, .tree
    0xc019356b, .tree 0xc0143a5b, .tree 0xca15643b, .tree 0xc014385b, .tree 0xc014385b, .tree
    0xc014385b, .tree 0xc014385b, .tree 0xc0143a5b, .tree 0xc019356b, .tree 0xc0143a5b, .tree
    0xc023678a, .tree 0xc014368a], .tree 0xb210367a, .tree 0xb2103658, .tree 0xb2103658, .tree
    0xb2103658, .tree 0xb2103658, .tree 0xb210367a, .tree 0xb014368a, .tree 0xb0193568, .tree
    0xb014368a, .tree 0xb0236578, .tree 0xb017893a, .tree 0xb023689a, .tree 0xb023657a, .ask 2 [.tree
    0xc2103658, .tree 0xc2103658, .tree 0xc2103658, .tree 0xc2103658, .tree 0xc2103678, .tree
    0xc2103678, .tree 0xc2103678, .tree 0xc2103678, .tree 0xc2103658, .tree 0xc2103658, .tree
    0xc2103658, .tree 0xc2103658, .tree 0xc210368a, .tree 0xc8569103, .tree 0xc210368a, .tree
    0xca15643b, .tree 0xc210367a, .tree 0xc2103658, .tree 0xc2103658, .tree 0xc2103658, .tree
    0xc2103658, .tree 0xc210367a, .tree 0xc014365b, .tree 0xc014365b, .tree 0xc014365b, .tree
    0xc014365b, .tree 0xc014365b, .tree 0xc014365b, .tree 0xc014365b, .tree 0xc014365b, .tree
    0xc014365b, .tree 0xc014365b, .tree 0xc014365b, .tree 0xc014365b, .tree 0xc014365b, .tree
    0xc014365b, .tree 0xc014365b, .tree 0xc014365b, .tree 0xc014368a], .tree 0xb014368a, .tree
    0xb0193568, .tree 0xb014368a, .ask 2 [.tree 0xc2103658, .tree 0xc2103658, .tree 0xc2103658, .tree
    0xc2103658, .tree 0xc2103678, .tree 0xc2103678, .tree 0xc2103678, .tree 0xc2103678, .tree
    0xc2103658, .tree 0xc2103658, .tree 0xc2103658, .tree 0xc2103658, .tree 0xc210368a, .tree
    0xc840135b, .tree 0xc210368a, .tree 0xc840135b, .tree 0xc210367a, .tree 0xc2103658, .tree
    0xc2103658, .tree 0xc2103658, .tree 0xc2103658, .tree 0xc210367a, .tree 0xc014365b, .tree
    0xc014365b, .tree 0xc014365b, .tree 0xc014365b, .tree 0xc014365b, .tree 0xc014365b, .tree
    0xc014365b, .tree 0xc014365b, .tree 0xc014365b, .tree 0xc014365b, .tree 0xc014365b, .tree
    0xc014365b, .tree 0xc014365b, .tree 0xc014365b, .tree 0xc014365b, .tree 0xc014365b, .tree
    0xc014368a], .tree 0xb0236789, .tree 0xb0236789, .ask 2 [.tree 0xc2103658, .tree 0xc2103658,
    .tree 0xc2103658, .tree 0xc2103658, .tree 0xc2103678, .tree 0xc2103678, .tree 0xc2103678, .tree
    0xc2103678, .tree 0xc2103658, .tree 0xc2103658, .tree 0xc2103658, .tree 0xc2103658, .tree
    0xc210368a, .tree 0xca10435b, .tree 0xc210368a, .tree 0xca10435b, .tree 0xc210367a, .tree
    0xc2103658, .tree 0xc2103658, .tree 0xc2103658, .tree 0xc2103658, .tree 0xc210367a, .tree
    0xc014365b, .tree 0xc014365b, .tree 0xc014365b, .tree 0xc014365b, .tree 0xc014365b, .tree
    0xc014365b, .tree 0xc014365b, .tree 0xc014365b, .tree 0xc014365b, .tree 0xc014365b, .tree
    0xc014365b, .tree 0xc014365b, .tree 0xc014365b, .tree 0xc014365b, .tree 0xc014365b, .tree
    0xc014365b, .tree 0xc014368a], .tree 0xb023678a, .tree 0xb014368a], .tree 0xa3240789, .tree
    0xa0432789, .tree 0xa0562789, .tree 0xa0436789], .tree 0x90562378, .ask 5 [.tree 0xa5621038,
    .tree 0xa3567108, .tree 0xa5689013, .tree 0xa5789032, .tree 0xa0562378, .tree 0xa0462789, .tree
    0xa5671893], .ask 5 [.tree 0xa5621038, .ask 0 [.tree 0xb0123658, .tree 0xb0123658, .tree
    0xb0123678, .tree 0xb0123678, .tree 0xb0123658, .tree 0xb0123658, .tree 0xb012368a, .tree
    0xb014369a, .tree 0xb0123758, .tree 0xb0123758, .tree 0xb012378a, .tree 0xb016789a, .tree
    0xb0123a58, .tree 0xb014389a, .tree 0xb014395a, .ask 0 [.tree 0xc0123658, .tree 0xc0123658, .tree
    0xc0123678, .tree 0xc0123678, .tree 0xc0123658, .tree 0xc0123658, .tree 0xc012368a, .tree
    0xc014395b, .tree 0xc0123758, .tree 0xc0123758, .tree 0xc012378a, .tree 0xc014395b, .tree
    0xc0123a58, .tree 0xc0123b85, .tree 0xc014395a, .tree 0xc014395b, .tree 0xc012367a, .tree
    0xc0137568, .tree 0xc0137568, .tree 0xc012678a, .tree 0xc013789a, .tree 0xc0139568, .tree
    0xc0139568, .tree 0xc013856a, .tree 0xc845921b, .tree 0xc013658a, .tree 0xc013679a, .tree
    0xc0136789, .tree 0xc0136789, .tree 0xc013658a, .tree 0xc321485b, .tree 0xc3214a5b, .tree
    0xc013689a, .tree 0xc013568a, .tree 0xc014365a, .tree 0xc014365a, .tree 0xc014365a, .tree
    0xc014365a, .tree 0xc0143689], .tree 0xb012367a, .tree 0xb0137568, .tree 0xb0137568, .tree
    0xb012678a, .tree 0xb013789a, .tree 0xb0139568, .tree 0xb0139568, .tree 0xb013856a, .ask 0 [.tree
    0xc0123658, .tree 0xc0123658, .tree 0xc0123678, .tree 0xc0123678, .tree 0xc0123658, .tree
    0xc0123658, .tree 0xc012368a, .tree 0xc014369a, .tree 0xc0123758, .tree 0xc0123758, .tree
    0xc012378a, .tree 0xc016789a, .tree 0xc0123a58, .tree 0xc014389a, .tree 0xc014395a, .tree
    0xc845921b, .tree 0xc012367a, .tree 0xc0137568, .tree 0xc0137568, .tree 0xc012678a, .tree
    0xc013789a, .tree 0xc0139568, .tree 0xc0139568, .tree 0xc013856a, .tree 0xc321495b, .tree
    0xc013658a, .tree 0xc013679a, .tree 0xc0136789, .tree 0xc0136789, .tree 0xc013658a, .tree
    0xc321495b, .tree 0xc321495b, .tree 0xc013689a, .tree 0xc013568a, .tree 0xc014365a, .tree
    0xc014365a, .tree 0xc014365a, .tree 0xc014365a, .tree 0xc0143689], .tree 0xb013658a, .tree
    0xb013679a, .tree 0xb0136789, .tree 0xb0136789, .tree 0xb013658a, .ask 0 [.tree 0xc0123658, .tree
    0xc0123658, .tree 0xc0123678, .tree 0xc0123678, .tree 0xc0123658, .tree 0xc0123658, .tree
    0xc012368a, .tree 0xc014369a, .tree 0xc0123758, .tree 0xc0123758, .tree 0xc012378a, .tree
    0xc016789a, .tree 0xc0123a58, .tree 0xc012485b, .tree 0xc014395a, .tree 0xc843215b, .tree
    0xc012367a, .tree 0xc012485b, .tree 0xc012485b, .tree 0xc012678a, .tree 0xc013789a, .tree
    0xc012485b, .tree 0xc012485b, .tree 0xc013856a, .tree 0xc321495b, .tree 0xc012485b, .tree
    0xc012485b, .tree 0xc0136789, .tree 0xc0136789, .tree 0xc012485b, .tree 0xc012485b, .tree
    0xc321495b, .tree 0xc013689a, .tree 0xc013568a, .tree 0xc014365a, .tree 0xc014365a, .tree
    0xc014365a, .tree 0xc014365a, .tree 0xc0143689], .ask 0 [.tree 0xc0123658, .tree 0xc0123658,
    .tree 0xc0123678, .tree 0xc0123678, .tree 0xc0123658, .tree 0xc0123658, .tree 0xc012368a, .tree
    0xc014369a, .tree 0xc0123758, .tree 0xc0123758, .tree 0xc012378a, .tree 0xc016789a, .tree
    0xc0123a58, .tree 0xc014389a, .tree 0xc0124a5b, .tree 0xca21345b, .tree 0xc012367a, .tree
    0xc0124a5b, .tree 0xc0137568, .tree 0xc0124a5b, .tree 0xc013789a, .tree 0xc0124a5b, .tree
    0xc0139568, .tree 0xc0124a5b, .tree 0xc321495b, .tree 0xc0124a5b, .tree 0xc013679a, .tree
    0xc0124a5b, .tree 0xc0136789, .tree 0xc0124a5b, .tree 0xc321495b, .tree 0xc0124a5b, .tree
    0xc013689a, .tree 0xc013568a, .tree 0xc014365a, .tree 0xc014365a, .tree 0xc014365a, .tree
    0xc014365a, .tree 0xc0143689], .tree 0xb013689a, .tree 0xb013568a, .tree 0xb014365a, .tree
    0xb014365a, .tree 0xb014365a, .tree 0xb014365a, .tree 0xb0143689], .tree 0xa1043689, .tree
    0xa0143689, .tree 0xa0143689]], .ask 5 [.tree 0x95671083, .tree 0x93210678, .tree 0x92103678,
    .tree 0x91023678, .tree 0x90123678, .ask 5 [.tree 0xa5671083, .tree 0xa2103678, .tree 0xa1023678,
    .tree 0xa0123678, .tree 0xa0143689]], .ask 5 [.tree 0x95640138, .tree 0x92103678, .tree
    0x91023678, .tree 0x90123678], .ask 5 [.tree 0x95740328, .tree 0x91023678, .tree 0x90123678],
    .ask 5 [.ask 5 [.tree 0xa5621039], .ask 5 [.tree 0xa5621039, .tree 0xa5621039, .tree 0xa3210678,
    .tree 0xa2103678, .tree 0xa1023678, .tree 0xa3240789, .tree 0xa0123678, .tree 0xa0325789, .tree
    0xa0235789], .tree 0x93210678, .tree 0x92103678, .tree 0x91023678, .tree 0x91023678, .ask 5 [.ask
    2 [.tree 0xb210365a, .tree 0xb2103678, .tree 0xb210365a, .tree 0xb2103678, .tree 0xb210365a,
    .tree 0xb210367a, .tree 0xb210365a, .tree 0xb210367a, .tree 0xb210365a, .tree 0xb210368a, .tree
    0xb210365a, .tree 0xb210368a, .tree 0xb210365a, .tree 0xba564013, .tree 0xb210365a, .tree
    0xba564013, .tree 0xb2103678, .tree 0xb210365a, .tree 0xb2103678, .tree 0xb210365a, .tree
    0xb2103678, .tree 0xb2103678, .tree 0xb014365a, .tree 0xb017893a, .tree 0xb014365a, .tree
    0xb0236578, .tree 0xb014365a, .tree 0xb023689a, .tree 0xb014365a, .ask 2 [.tree 0xc210365a, .tree
    0xc2103678, .tree 0xc210365a, .tree 0xc2103678, .tree 0xc210365a, .tree 0xc210367a, .tree
    0xc210365a, .tree 0xc210367a, .tree 0xc210365a, .tree 0xc210368a, .tree 0xc210365a, .tree
    0xc210368a, .tree 0xc210365a, .tree 0xca564013, .tree 0xc210365a, .tree 0xca564013, .tree
    0xc2103678, .tree 0xc210365a, .tree 0xc2103678, .tree 0xc210365a, .tree 0xc2103678, .tree
    0xc2103678, .tree 0xc014365a, .tree 0xc014365b, .tree 0xc014365a, .tree 0xc014365b, .tree
    0xc014365a, .tree 0xc014365b, .tree 0xc014365a, .tree 0xc014365b, .tree 0xc014365a, .tree
    0xc014365b, .tree 0xc014365a, .tree 0xc014365b, .tree 0xc014365a, .tree 0xc014365b, .tree
    0xc014365a, .tree 0xc014365b, .tree 0xc01436ba], .tree 0xb014365a, .tree 0xb023679a, .tree
    0xb014365a, .ask 2 [.tree 0xc210365a, .tree 0xc2103678, .tree 0xc210365a, .tree 0xc2103678, .tree
    0xc210365a, .tree 0xc210367a, .tree 0xc210365a, .tree 0xc210367a, .tree 0xc210365a, .tree
    0xc210368a, .tree 0xc210365a, .tree 0xc210368a, .tree 0xc210365a, .tree 0xca564013, .tree
    0xc210365a, .tree 0xca564013, .tree 0xc2103678, .tree 0xc210365a, .tree 0xc2103678, .tree
    0xc210365a, .tree 0xc2103678, .tree 0xc2103678, .tree 0xc014365a, .tree 0xc014365b, .tree
    0xc014365a, .tree 0xc014365b, .tree 0xc014365a, .tree 0xc014365b, .tree 0xc014365a, .tree
    0xc014365b, .tree 0xc014365a, .tree 0xc014365b, .tree 0xc014365a, .tree 0xc014365b, .tree
    0xc014365a, .tree 0xc014365b, .tree 0xc014365a, .tree 0xc014365b, .tree 0xc01436ba], .tree
    0xb014365a, .tree 0xb0236789, .tree 0xb014365a, .tree 0xb023678a, .tree 0xb023578a], .tree
    0xa3210678, .tree 0xa2103678, .tree 0xa1023678, .tree 0xa1026789, .tree 0xa0123678, .tree
    0xa0126789, .tree 0xa0436789], .tree 0x90123678, .ask 5 [.tree 0xa5789032, .tree 0xa3210678,
    .tree 0xa2103678, .tree 0xa1023678, .tree 0xa0123678, .tree 0xa0126789, .tree 0xa2136789], .ask 5
    [.tree 0xa5789023, .tree 0xa2103678, .tree 0xa1023678, .tree 0xa0123678, .tree 0xa0436789]], .ask
    5 [.ask 5 [.tree 0xa5621039], .ask 5 [.tree 0xa5810249, .tree 0xa3210679, .tree 0xa2103679, .tree
    0xa1023679, .tree 0xa0123679, .tree 0xa0436789], .ask 5 [.tree 0xa5640139, .tree 0xa2103679,
    .tree 0xa1023679, .tree 0xa0123679], .ask 5 [.tree 0xa5740329, .tree 0xa1023679, .tree
    0xa0123679], .ask 5 [.tree 0xa5624089, .tree 0xa3240789, .tree 0xa2106789, .tree 0xa1026789,
    .tree 0xa1026789, .tree 0xa0126789, .tree 0xa0126789, .tree 0xa0436789], .ask 5 [.tree
    0xa5623790, .tree 0xa0123679], .ask 5 [.tree 0xa5627890, .tree 0xa5627890, .tree 0xa2106789,
    .tree 0xa1026789, .tree 0xa0126789, .tree 0xa0126789, .ask 0 [.tree 0xb0126789, .tree 0xb0462789,
    .tree 0xb014689a, .tree 0xb0789a26, .tree 0xb016783a, .tree 0xb016793a, .tree 0xb067938a, .ask 2
    [.tree 0xc210495b, .tree 0xc2106789, .tree 0xc9013ab6, .tree 0xcb0143a5, .tree 0xc210495b, .tree
    0xc9013ab6, .tree 0xc210495b, .tree 0xc9013ab6, .tree 0xc210495b, .tree 0xc9013ab6, .tree
    0xc2106789, .tree 0xc2106789, .tree 0xc2106789, .tree 0xc2106789, .tree 0xc4013a5b, .tree
    0xc403678a, .tree 0xc4013a5b, .tree 0xc4013a5b, .tree 0xc2106789, .tree 0xc2106789, .tree
    0xc0143a5b, .tree 0xc0143a5b, .tree 0xc0143a5b, .tree 0xc0143a5b, .tree 0xc0193ab6], .tree
    0xb0126789, .tree 0xb0126789, .tree 0xb014689a, .tree 0xb016789a, .tree 0xb645819a, .tree
    0xb0126789, .tree 0xb014689a, .tree 0xb046789a, .tree 0xb014689a, .tree 0xb715693a, .tree
    0xb014689a]], .ask 5 [.tree 0xa5678390, .tree 0xa5678390, .tree 0xa5678390, .tree 0xa0436789,
    .tree 0xa0436789]], .ask 5 [.tree 0x95623780, .tree 0x90123678], .ask 5 [.ask 5 [.tree
    0xa5621039], .ask 5 [.tree 0xa5801249, .tree 0xa3210679, .tree 0xa2103679, .tree 0xa1023679,
    .tree 0xa0123679, .tree 0xa2136789], .ask 5 [.tree 0xa5640139, .tree 0xa2103679, .tree
    0xa1023679, .tree 0xa0123679], .ask 5 [.tree 0xa5740329, .tree 0xa1023679, .tree 0xa0123679],
    .ask 5 [.tree 0xa5623790, .tree 0xa0123679], .ask 5 [.tree 0xa5621489, .tree 0xa3216789, .tree
    0xa2106789, .tree 0xa1026789, .tree 0xa0126789, .tree 0xa0126789, .tree 0xa2136789], .ask 5
    [.tree 0xa5671839, .tree 0xa2136789, .tree 0xa1236789, .tree 0xa5671839, .tree 0xa2136789]], .ask
    5 [.ask 5 [.tree 0xa5621039], .ask 5 [.tree 0xa5640139, .tree 0xa2103679, .tree 0xa1023679, .tree
    0xa0123679], .ask 5 [.tree 0xa5740329, .tree 0xa1023679, .tree 0xa0123679], .ask 5 [.tree
    0xa5623790, .tree 0xa0123679], .ask 5 [.tree 0xa5714389, .tree 0xa2136789, .tree 0xa1043689,
    .tree 0xa0143689, .tree 0xa0143689]]], .ask 5 [.ask 5 [.tree 0x95621038], .ask 5 [.tree
    0x95710248, .tree 0x95710248, .ask 5 [.tree 0xa5710248, .tree 0xa2103689, .tree 0xa1023689, .tree
    0xa0123689], .tree 0x95624078, .ask 5 [.tree 0xa5710248, .tree 0xa0123689], .ask 5 [.tree
    0xa5710248, .tree 0xa5683901, .tree 0xa1043689, .tree 0xa0143689, .tree 0xa0143689]], .ask 5
    [.tree 0x95640138, .tree 0x95640138, .ask 5 [.tree 0xa5640138, .tree 0xa1023689, .tree
    0xa0123689], .ask 5 [.tree 0xa5640138, .tree 0xa0123689]], .ask 5 [.tree 0x95732408, .tree
    0x95732408, .ask 5 [.tree 0xa5732408, .tree 0xa0123689]], .ask 5 [.tree 0x95624078, .tree
    0x95624078, .ask 5 [.tree 0xa5640139, .tree 0xa2104789, .tree 0xa1024789, .tree 0xa0124789],
    .tree 0x95624078, .tree 0x95624078, .ask 5 [.tree 0xa5624078, .tree 0xa0124789], .ask 5 [.tree
    0xa5624078, .tree 0xa3267890, .tree 0xa2104789, .tree 0xa1024789, .tree 0xa0124789, .tree
    0xa0124789, .tree 0xa0146789], .ask 5 [.tree 0xa5624078, .tree 0xa2367890, .tree 0xa1046789,
    .tree 0xa0146789, .tree 0xa0146789]], .ask 5 [.ask 5 [.tree 0xa5621039], .ask 5 [.tree
    0xa5621389, .tree 0xa0123689]], .ask 5 [.ask 5 [.tree 0xa5621039], .ask 5 [.tree 0xa5710249,
    .tree 0xa5710249, .tree 0xa2367809, .tree 0xa5624079, .tree 0xa0832679, .tree 0xa5647189], .ask 5
    [.tree 0xa5640139, .tree 0xa2104789, .tree 0xa1024789, .tree 0xa0124789], .ask 5 [.tree
    0xa5732409, .tree 0xa1024789, .tree 0xa0124789], .ask 5 [.tree 0xa5832149, .tree 0xa0124789],
    .ask 5 [.tree 0xa5621489, .tree 0xa5621489, .tree 0xa2104789, .tree 0xa1024789, .tree 0xa0124789,
    .tree 0xa0124789, .tree 0xa0146789], .ask 5 [.tree 0xa5647189, .tree 0xa5647189, .tree
    0xa1046789, .tree 0xa0146789, .tree 0xa0146789]], .ask 5 [.ask 5 [.tree 0xa5621039], .ask 5
    [.tree 0xa5640139, .tree 0xa5640139, .tree 0xa5673809, .tree 0xa0823679], .ask 5 [.tree
    0xa5732409, .tree 0xa1043689, .tree 0xa0143689], .ask 5 [.tree 0xa5821349, .tree 0xa0143689],
    .ask 5 [.tree 0xa5713489, .tree 0xa2164789, .tree 0xa1043689, .tree 0xa0143689, .tree
    0xa0143689]]], .ask 5 [.ask 5 [.tree 0x95621038], .ask 5 [.tree 0x95621378, .tree 0x90123678]],
    .ask 5 [.ask 5 [.tree 0x95621038], .ask 5 [.tree 0x95701248, .tree 0x95701248, .ask 5 [.tree
    0xa5701248, .tree 0xa2103689, .tree 0xa1023689, .tree 0xa0123689], .ask 5 [.tree 0xa5701248,
    .tree 0xa1023689, .tree 0xa0123689], .tree 0x95621478, .ask 5 [.tree 0xa5701248, .tree
    0xa5683901, .tree 0xa1043689, .tree 0xa0143689, .tree 0xa0143689]], .ask 5 [.tree 0x95640138,
    .tree 0x95640138, .ask 5 [.tree 0xa5640138, .tree 0xa1023689, .tree 0xa0123689], .ask 5 [.tree
    0xa5640138, .tree 0xa0123689]], .ask 5 [.ask 5 [.tree 0xa5621039], .ask 5 [.tree 0xa5703289,
    .tree 0xa1023689, .tree 0xa0123689], .ask 5 [.tree 0xa5890432, .tree 0xa0123689]], .ask 5 [.tree
    0x95732148, .tree 0x95732148], .ask 5 [.tree 0x95621478, .tree 0x95621478, .ask 5 [.tree
    0xa5640139, .tree 0xa2104789, .tree 0xa1024789, .tree 0xa0124789], .ask 5 [.tree 0xa5621478,
    .tree 0xa1024789, .tree 0xa0124789], .tree 0x95621478, .tree 0x95621478, .ask 5 [.tree
    0xa5621478, .tree 0xa2134789, .tree 0xa1046789, .tree 0xa0146789, .tree 0xa0146789]], .ask 5
    [.ask 5 [.tree 0xa5621039], .ask 5 [.tree 0xa5640139, .tree 0xa5640139, .tree 0xa1234789, .ask 3
    [.tree 0xb321069a, .tree 0xba012479, .tree 0xb921047a, .tree 0xb3401689, .tree 0xb321069a, .tree
    0xba012479, .tree 0xb921047a, .tree 0xb8014679, .tree 0xb621079a, .tree 0xba012479, .tree
    0xb921047a, .tree 0xb3670189, .tree 0xb621079a, .tree 0xba012479, .tree 0xb921047a, .ask 3 [.tree
    0xc321069a, .tree 0xca01245b, .tree 0xc921045b, .tree 0xc921045b, .tree 0xc321069a, .tree
    0xca01245b, .tree 0xc921045b, .tree 0xc921045b, .tree 0xc621079a, .tree 0xca01245b, .tree
    0xc921045b, .tree 0xc921045b, .tree 0xc621079a, .tree 0xca01245b, .tree 0xc921045b, .tree
    0xc921045b, .tree 0xc321069a, .tree 0xc102495b, .tree 0xc102495b, .tree 0xc1024a5b, .tree
    0xc1046789, .tree 0xc102495b, .tree 0xc102495b, .tree 0xc1024a5b, .tree 0xc925704b, .tree
    0xc102495b, .tree 0xc102495b, .tree 0xc1024a5b, .tree 0xc925704b, .tree 0xc102495b, .tree
    0xc102495b, .tree 0xc1024a5b, .tree 0xc925704b, .tree 0xc102479a, .tree 0xc012495b, .tree
    0xc0124a5b, .tree 0xc012495b, .tree 0xc0124a5b, .tree 0xc012479a], .tree 0xb321069a, .tree
    0xb102479a, .tree 0xb1038569, .tree 0xb1046789, .tree 0xb1046789, .tree 0xb102479a, .tree
    0xba046279, .tree 0xb104679a, .tree 0xb1346789, .tree 0xb102479a, .tree 0xba047829, .tree
    0xb103689a, .ask 3 [.tree 0xc321069a, .tree 0xca012479, .tree 0xc921047a, .tree 0xc3401689, .tree
    0xc321069a, .tree 0xca012479, .tree 0xc921047a, .tree 0xc8014679, .tree 0xc621079a, .tree
    0xca012479, .tree 0xc921047a, .tree 0xc3670189, .tree 0xc621079a, .tree 0xca012479, .tree
    0xc921047a, .tree 0xc925704b, .tree 0xc321069a, .tree 0xc102475b, .tree 0xc102475b, .tree
    0xc102475b, .tree 0xc102475b, .tree 0xc102475b, .tree 0xc102475b, .tree 0xc102475b, .tree
    0xc102475b, .tree 0xc102475b, .tree 0xc102475b, .tree 0xc102475b, .tree 0xc102475b, .tree
    0xc102475b, .tree 0xc102475b, .tree 0xc102475b, .tree 0xc102475b, .tree 0xc102479a, .tree
    0xc012475b, .tree 0xc012475b, .tree 0xc012475b, .tree 0xc012475b, .tree 0xc012479a], .tree
    0xb102479a, .ask 3 [.tree 0xc321069a, .tree 0xca012479, .tree 0xc921045b, .tree 0xc921045b, .tree
    0xc321069a, .tree 0xca012479, .tree 0xc921045b, .tree 0xc921045b, .tree 0xc621079a, .tree
    0xca012479, .tree 0xc921045b, .tree 0xc921045b, .tree 0xc621079a, .tree 0xca012479, .tree
    0xc921045b, .tree 0xc921045b, .tree 0xc321069a, .tree 0xc102475b, .tree 0xc102475b, .tree
    0xc102475b, .tree 0xc102475b, .tree 0xc102475b, .tree 0xc102475b, .tree 0xc102475b, .tree
    0xc102475b, .tree 0xc102475b, .tree 0xc102475b, .tree 0xc102475b, .tree 0xc102475b, .tree
    0xc102475b, .tree 0xc102475b, .tree 0xc102475b, .tree 0xc102475b, .tree 0xc102479a, .tree
    0xc012475b, .tree 0xc012475b, .tree 0xc012475b, .tree 0xc012475b, .tree 0xc012479a], .ask 3
    [.tree 0xc321069a, .tree 0xca01245b, .tree 0xc921047a, .tree 0xca01245b, .tree 0xc321069a, .tree
    0xca01245b, .tree 0xc921047a, .tree 0xca01245b, .tree 0xc621079a, .tree 0xca01245b, .tree
    0xc921047a, .tree 0xca01245b, .tree 0xc621079a, .tree 0xca01245b, .tree 0xc921047a, .tree
    0xca01245b, .tree 0xc321069a, .tree 0xc102475b, .tree 0xc102475b, .tree 0xc102475b, .tree
    0xc102475b, .tree 0xc102475b, .tree 0xc102475b, .tree 0xc102475b, .tree 0xc102475b, .tree
    0xc102475b, .tree 0xc102475b, .tree 0xc102475b, .tree 0xc102475b, .tree 0xc102475b, .tree
    0xc102475b, .tree 0xc102475b, .tree 0xc102475b, .tree 0xc102479a, .tree 0xc012475b, .tree
    0xc012475b, .tree 0xc012475b, .tree 0xc012475b, .tree 0xc012479a], .tree 0xb134789a, .tree
    0xb102479a, .tree 0xb012479a, .tree 0xb0146789, .tree 0xb012479a, .tree 0xb013689a, .tree
    0xb012479a]], .ask 5 [.tree 0xa5643891, .tree 0xa1043689, .tree 0xa0143689], .ask 5 [.tree
    0xa5732149, .tree 0xa0143689], .ask 5 [.ask 3 [.tree 0xb321065a, .tree 0xba570124, .tree
    0xb321065a, .tree 0xba570124, .tree 0xb321065a, .tree 0xba570124, .tree 0xb321065a, .tree
    0xba570124, .tree 0xb340185a, .tree 0xba570124, .tree 0xb340185a, .tree 0xba570124, .tree
    0xb340195a, .tree 0xba570124, .tree 0xb321475a, .tree 0xba570124, .tree 0xb570124a, .tree
    0xb102475a, .tree 0xb1046789, .tree 0xb102475a, .tree 0xb104678a, .tree 0xb102475a, .tree
    0xb104679a, .tree 0xb102475a, .tree 0xb1346789, .tree 0xb102475a, .tree 0xb103689a, .tree
    0xb102475a, .ask 3 [.tree 0xc321065a, .tree 0xca570124, .tree 0xc321065a, .tree 0xca570124, .tree
    0xc321065a, .tree 0xca570124, .tree 0xc321065a, .tree 0xca570124, .tree 0xc340185a, .tree
    0xca570124, .tree 0xc340185a, .tree 0xca570124, .tree 0xc340195a, .tree 0xca570124, .tree
    0xc80147ba, .tree 0xca570124, .tree 0xc570124a, .tree 0xc102475a, .tree 0xc102475b, .tree
    0xc102475a, .tree 0xc102475b, .tree 0xc102475a, .tree 0xc102475b, .tree 0xc102475a, .tree
    0xc102475b, .tree 0xc102475a, .tree 0xc102475b, .tree 0xc102475a, .tree 0xc102475b, .tree
    0xc102475a, .tree 0xc102475b, .tree 0xc102475a, .tree 0xc102475b, .tree 0xc10247ba, .tree
    0xc012475a, .tree 0xc012475b, .tree 0xc012475a, .tree 0xc012475b, .tree 0xc01247ba], .tree
    0xb102475a, .ask 3 [.tree 0xc321065a, .tree 0xca570124, .tree 0xc321065a, .tree 0xca570124, .tree
    0xc321065a, .tree 0xca570124, .tree 0xc321065a, .tree 0xca570124, .tree 0xc340185a, .tree
    0xca570124, .tree 0xc340185a, .tree 0xca570124, .tree 0xc340195a, .tree 0xca570124, .tree
    0xc90147ba, .tree 0xca570124, .tree 0xc570124a, .tree 0xc102475a, .tree 0xc102475b, .tree
    0xc102475a, .tree 0xc102475b, .tree 0xc102475a, .tree 0xc102475b, .tree 0xc102475a, .tree
    0xc102475b, .tree 0xc102475a, .tree 0xc102475b, .tree 0xc102475a, .tree 0xc102475b, .tree
    0xc102475a, .tree 0xc102475b, .tree 0xc102475a, .tree 0xc102475b, .tree 0xc10247ba, .tree
    0xc012475a, .tree 0xc012475b, .tree 0xc012475a, .tree 0xc012475b, .tree 0xc01247ba], .tree
    0xb102475a, .tree 0xb134789a, .tree 0xb1046789, .tree 0xb012475a, .tree 0xb0146789, .tree
    0xb012475a, .tree 0xb013689a, .tree 0xb0146789], .tree 0xa2134789, .tree 0xa1043689, .tree
    0xa0143689, .tree 0xa0143689]]], .ask 5 [.ask 5 [.tree 0x95621038], .ask 5 [.tree 0x95640138,
    .tree 0x95640138, .tree 0x91564378, .ask 5 [.tree 0xa5640138, .tree 0xa0123689]], .ask 5 [.tree
    0x95643781, .tree 0x91043678, .tree 0x90143678], .ask 5 [.tree 0x95721348, .tree 0x90143678],
    .ask 5 [.ask 5 [.tree 0xa5621039], .ask 5 [.tree 0xa5640139, .tree 0xa5640139, .tree 0xa1043678,
    .tree 0xa0143678], .tree 0x91043678, .tree 0x90143678, .tree 0x90143678]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private def branch4 : Cert :=
  .ask 5 [.ask 5 [.tree 0x85610237], .ask 5 [.ask 5 [.tree 0x95610238], .ask 5 [.ask 5 [.tree
    0xa5610239], .tree 0x91023678, .tree 0x90123678], .tree 0x80432567], .ask 5 [.tree 0x85670432,
    .tree 0x85612347]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private def branch5 : Cert :=
  .ask 5 [.ask 5 [.tree 0x85610237], .ask 5 [.tree 0x85610237, .tree 0x85610237, .ask 5 [.tree
    0x95610237, .tree 0x95740128, .tree 0x95610783, .ask 5 [.tree 0xa5610237, .tree 0xa1023689, .tree
    0xa0123689], .tree 0x90432678, .ask 5 [.tree 0xa5610237, .tree 0xa5610783, .tree 0xa1043789,
    .tree 0xa0143789, .tree 0xa0143789]], .ask 5 [.tree 0x95610237, .tree 0x95740138, .ask 5 [.tree
    0xa5610237, .tree 0xa1023689, .tree 0xa0123689], .tree 0x90432678], .ask 5 [.tree 0x95610237,
    .tree 0x95640328, .ask 5 [.tree 0xa5610237, .tree 0xa0123689]], .ask 5 [.tree 0x95610237, .tree
    0x93240678, .tree 0x92340678, .ask 5 [.tree 0xa5610237, .tree 0xa1024789, .tree 0xa0124789],
    .tree 0x93240678, .tree 0x90432678, .ask 5 [.tree 0xa5610237, .tree 0xa3240678, .tree 0xa2104789,
    .tree 0xa1024789, .tree 0xa0124789, .tree 0xa0124789, .tree 0xa2346789], .ask 5 [.tree
    0xa5610237, .tree 0xa2340678, .tree 0xa5679023, .tree 0xa0432678, .tree 0xa0436789]], .ask 5
    [.tree 0x95610237, .tree 0x90432678], .ask 5 [.tree 0x95610237, .ask 5 [.tree 0xa5610237, .tree
    0xa5740129, .tree 0xa5610793, .tree 0xa5678032, .tree 0xa0432679, .tree 0xa2134789], .ask 5
    [.tree 0xa5610237, .tree 0xa2104789, .tree 0xa1024789, .tree 0xa0124789], .tree 0x95678032, .ask
    5 [.tree 0xa5610237, .tree 0xa0124789], .ask 5 [.tree 0xa5610237, .tree 0xa3214789, .tree
    0xa2104789, .tree 0xa1024789, .tree 0xa0124789, .tree 0xa0124789, .tree 0xa0246789], .ask 5
    [.tree 0xa5610237, .tree 0xa2904678, .tree 0xa5678032, .tree 0xa0467892, .tree 0xa2134789]], .ask
    5 [.tree 0x95610237, .ask 5 [.tree 0xa5610237, .tree 0xa5740139, .tree 0xa5678023, .tree
    0xa0432679], .tree 0x95678023, .ask 5 [.tree 0xa5610237, .tree 0xa0143789], .ask 5 [.tree
    0xa5610237, .tree 0xa2134789, .tree 0xa1043789, .tree 0xa0143789, .tree 0xa0143789]]], .ask 5
    [.ask 5 [.tree 0x95610238], .ask 5 [.tree 0x95610278, .tree 0x93210678, .tree 0x92103678, .tree
    0x91023678, .tree 0x90123678, .ask 5 [.tree 0xa5610278, .tree 0xa2103678, .tree 0xa1023678, .tree
    0xa0123678, .tree 0xa0143789]], .ask 5 [.tree 0x95782104, .tree 0x92103678, .tree 0x91023678,
    .tree 0x90123678], .ask 5 [.tree 0x95781024, .tree 0x91023678, .tree 0x90123678], .ask 5 [.tree
    0x95780124, .tree 0x90123678], .ask 5 [.ask 5 [.tree 0xa5610239], .ask 5 [.tree 0xa5792104, .tree
    0xa2103679, .tree 0xa1023679, .tree 0xa0123679], .ask 5 [.tree 0xa5791024, .tree 0xa1023679,
    .tree 0xa0123679], .ask 5 [.tree 0xa5790124, .tree 0xa0123679], .ask 5 [.tree 0xa5614389, .tree
    0xa2134789, .tree 0xa1043789, .tree 0xa0143789, .tree 0xa0143789]]], .ask 5 [.ask 5 [.tree
    0x95610238], .ask 5 [.tree 0x95640378, .tree 0x92103678, .tree 0x91023678, .tree 0x90123678],
    .ask 5 [.tree 0x95781043, .tree 0x91023678, .tree 0x90123678], .ask 5 [.tree 0x95780143, .tree
    0x90123678]], .ask 5 [.tree 0x85640327, .tree 0x85640327, .ask 5 [.tree 0x95640327, .tree
    0x90123678]], .ask 5 [.ask 5 [.tree 0x95610238], .ask 5 [.tree 0x95610238, .tree 0x95610238,
    .tree 0x93240678, .tree 0x92340678, .ask 5 [.tree 0xa5610238, .tree 0xa1023679, .tree
    0xa0123679], .tree 0x93240678, .tree 0x90432678, .tree 0x90325678, .tree 0x90235678], .ask 5
    [.ask 5 [.tree 0xa5610239], .tree 0x93210678, .tree 0x92103678, .tree 0x91023678, .tree
    0x90123678, .ask 5 [.tree 0xa5679023, .tree 0xa2103678, .tree 0xa1023678, .tree 0xa0123678, .tree
    0xa0436789]], .ask 5 [.ask 5 [.tree 0xa5610239], .tree 0x92103678, .tree 0x91023678, .tree
    0x90123678], .ask 5 [.tree 0x95640328, .tree 0x91023678, .tree 0x90123678], .ask 5 [.ask 5 [.tree
    0xa5610239], .tree 0x94032678, .tree 0x93210678, .tree 0x92103678, .tree 0x91023678, .tree
    0x91023678, .tree 0x93240678, .tree 0x90123678, .tree 0x90325678, .tree 0x90235678], .ask 5 [.ask
    5 [.tree 0xa5610239], .tree 0x93240678, .tree 0x92340678, .ask 5 [.tree 0xa5640329, .tree
    0xa1023679, .tree 0xa0123679], .tree 0x93240678, .tree 0x90432678, .ask 5 [.tree 0xa5679032,
    .tree 0xa3240678, .tree 0xa2106789, .tree 0xa1026789, .tree 0xa0126789, .tree 0xa0126789, .tree
    0xa2346789], .ask 5 [.tree 0xa5679023, .tree 0xa2340678, .tree 0xa1067839, .tree 0xa0167839,
    .tree 0xa0167839]], .ask 5 [.ask 5 [.tree 0xa5610239], .tree 0x90123678], .ask 5 [.tree
    0x95678032, .ask 5 [.tree 0xa5801249, .tree 0xa3210679, .tree 0xa2103679, .tree 0xa1023679, .tree
    0xa0123679, .tree 0xa0167839], .ask 5 [.tree 0xa5678032, .tree 0xa2103679, .tree 0xa1023679,
    .tree 0xa0123679], .tree 0x95678032, .ask 5 [.tree 0xa5678032, .tree 0xa0123679], .ask 5 [.tree
    0xa5678032, .tree 0xa3216789, .tree 0xa2106789, .tree 0xa1026789, .tree 0xa0126789, .tree
    0xa0126789, .tree 0xa0246789], .ask 5 [.tree 0xa5678032, .tree 0xa2904678, .tree 0xa1067839,
    .tree 0xa0167839, .tree 0xa0167839]], .ask 5 [.tree 0x95678023, .ask 5 [.tree 0xa5801439, .tree
    0xa2103679, .tree 0xa1023679, .tree 0xa0123679], .tree 0x95678023, .ask 5 [.tree 0xa5678023,
    .tree 0xa0123679], .ask 5 [.tree 0xa5678023, .tree 0xa2136789, .tree 0xa5678023, .tree
    0xa0436789, .tree 0xa0436789]]], .ask 5 [.ask 5 [.tree 0x95610238], .ask 5 [.tree 0x95710248,
    .tree 0x95710248, .tree 0x92340678, .ask 5 [.tree 0xa5710248, .tree 0xa1023689, .tree
    0xa0123689], .tree 0x90432678, .ask 5 [.tree 0xa5710248, .tree 0xa2340678, .tree 0xa1067389,
    .tree 0xa0167389, .tree 0xa0167389]], .ask 5 [.tree 0x95640782, .tree 0x92340678, .tree
    0x95640782, .tree 0x90432678], .ask 5 [.tree 0x95640328, .tree 0x95640328, .tree 0x90567328],
    .ask 5 [.ask 5 [.tree 0xa5610239], .tree 0x93240678, .tree 0x92340678, .ask 5 [.tree 0xa5640329,
    .tree 0xa1024789, .tree 0xa0124789], .tree 0x93240678, .tree 0x90432678, .ask 5 [.ask 0 [.tree
    0xb012365a, .tree 0xb0124789, .tree 0xb012365a, .tree 0xb012479a, .tree 0xb012365a, .tree
    0xb012489a, .tree 0xb012365a, .tree 0xb046789a, .tree 0xb012475a, .tree 0xb0124789, .tree
    0xb012475a, .tree 0xb012479a, .tree 0xb012485a, .tree 0xb012489a, .tree 0xb012495a, .tree
    0xba593214, .tree 0xb0124789, .tree 0xb012475a, .tree 0xb0124789, .tree 0xb012475a, .tree
    0xb0124789, .tree 0xb0124789, .tree 0xb023756a, .tree 0xb014789a, .tree 0xb023756a, .tree
    0xb024689a, .tree 0xb023856a, .tree 0xb024679a, .tree 0xb0246789, .tree 0xb0246789, .tree
    0xb0249578, .tree 0xb014789a, .tree 0xb024857a, .ask 0 [.tree 0xc012365a, .tree 0xc0124789, .tree
    0xc012365a, .tree 0xc012479a, .tree 0xc012365a, .tree 0xc012489a, .tree 0xc012365a, .tree
    0xc046789a, .tree 0xc012475a, .tree 0xc0124789, .tree 0xc012475a, .tree 0xc012479a, .tree
    0xc012485a, .tree 0xc012489a, .tree 0xc012495a, .tree 0xca593214, .tree 0xc0124789, .tree
    0xc012475a, .tree 0xc0124789, .tree 0xc012475a, .tree 0xc0124789, .tree 0xc0124789, .tree
    0xc0143ba5, .tree 0xc014789a, .tree 0xc0143ba5, .tree 0xc024689a, .tree 0xc0143ba5, .tree
    0xc024679a, .tree 0xc0143ba5, .tree 0xc0246789, .tree 0xc0143ba5, .tree 0xc014789a, .tree
    0xc0143ba5, .tree 0xc213495b, .tree 0xc0143ba5, .tree 0xc213495b, .tree 0xc0143ba5, .tree
    0xc024789a, .tree 0xc01479ba], .tree 0xb024758a, .ask 0 [.tree 0xc012365a, .tree 0xc0124789,
    .tree 0xc012365a, .tree 0xc012479a, .tree 0xc012365a, .tree 0xc012489a, .tree 0xc012365a, .tree
    0xc046789a, .tree 0xc012475a, .tree 0xc0124789, .tree 0xc012475a, .tree 0xc012479a, .tree
    0xc012485a, .tree 0xc012489a, .tree 0xc012495a, .tree 0xca593214, .tree 0xc0124789, .tree
    0xc012475a, .tree 0xc0124789, .tree 0xc012475a, .tree 0xc0124789, .tree 0xc0124789, .tree
    0xc0143ba5, .tree 0xc014789a, .tree 0xc0143ba5, .tree 0xc024689a, .tree 0xc0143ba5, .tree
    0xc024679a, .tree 0xc0143ba5, .tree 0xc0246789, .tree 0xc0143ba5, .tree 0xc014789a, .tree
    0xc0143ba5, .tree 0xc213495b, .tree 0xc0143ba5, .tree 0xc213495b, .tree 0xc0143ba5, .tree
    0xc024789a, .tree 0xc01489ba], .tree 0xb213495a, .tree 0xb024789a, .tree 0xb024578a], .tree
    0xa3240678, .tree 0xa2104789, .tree 0xa1024789, .tree 0xa0124789, .tree 0xa0124789, .tree
    0xa2346789], .ask 5 [.tree 0xa5789024, .tree 0xa2340678, .tree 0xa5789024, .tree 0xa0432678,
    .tree 0xa0436789]], .ask 5 [.tree 0x95673280, .tree 0x90432678], .ask 5 [.ask 5 [.tree
    0xa5610239], .ask 5 [.tree 0xa5710249, .tree 0xa5710249, .tree 0xa2340679, .ask 0 [.tree
    0xb012369a, .tree 0xb0124759, .tree 0xb0124789, .tree 0xb0124789, .tree 0xb012369a, .tree
    0xb0124859, .tree 0xb012489a, .tree 0xb046789a, .tree 0xb0124759, .tree 0xb0124759, .tree
    0xb0124789, .tree 0xb0124789, .tree 0xb0124859, .tree 0xb0124859, .tree 0xb012489a, .ask 0 [.tree
    0xc012369a, .tree 0xc0124759, .tree 0xc012485b, .tree 0xc012485b, .tree 0xc012369a, .tree
    0xc0124859, .tree 0xc012485b, .tree 0xc012485b, .tree 0xc0124759, .tree 0xc0124759, .tree
    0xc012485b, .tree 0xc012485b, .tree 0xc0124859, .tree 0xc0124859, .tree 0xc012485b, .tree
    0xc012485b, .tree 0xc012369a, .tree 0xc0124759, .tree 0xc0124759, .tree 0xc0124759, .tree
    0xc0124759, .tree 0xc012478a, .tree 0xc016739a, .tree 0xc0246579, .tree 0xc014789a, .tree
    0xc024689a, .tree 0xc016839a, .tree 0xc024678a, .tree 0xc0246789, .tree 0xc0246789, .tree
    0xc0248579, .tree 0xc023679a, .tree 0xc014789a, .tree 0xca15834b, .tree 0xc024759a, .tree
    0xc213495b, .tree 0xc2134a5b, .tree 0xc024789a, .tree 0xc016739a], .tree 0xb012369a, .tree
    0xb0124759, .tree 0xb0124759, .tree 0xb0124759, .tree 0xb0124759, .tree 0xb012478a, .tree
    0xb016739a, .tree 0xb0246579, .tree 0xb014789a, .tree 0xb024689a, .tree 0xb016839a, .tree
    0xb024678a, .tree 0xb0246789, .tree 0xb0246789, .tree 0xb0248579, .tree 0xb023679a, .tree
    0xb014789a, .ask 0 [.tree 0xc012369a, .tree 0xc0124759, .tree 0xc0124789, .tree 0xc0124789, .tree
    0xc012369a, .tree 0xc0124859, .tree 0xc012489a, .tree 0xc046789a, .tree 0xc0124759, .tree
    0xc0124759, .tree 0xc0124789, .tree 0xc0124789, .tree 0xc0124859, .tree 0xc0124859, .tree
    0xc012489a, .tree 0xca15834b, .tree 0xc012369a, .tree 0xc0124759, .tree 0xc0124759, .tree
    0xc0124759, .tree 0xc0124759, .tree 0xc012478a, .tree 0xc016739a, .tree 0xc01478b9, .tree
    0xc014789a, .tree 0xc024689a, .tree 0xc016839a, .tree 0xc024678a, .tree 0xc0246789, .tree
    0xc0246789, .tree 0xc01478b9, .tree 0xc01478b9, .tree 0xc014789a, .tree 0xc213485b, .tree
    0xc024759a, .tree 0xc213485b, .tree 0xc213485b, .tree 0xc024789a, .tree 0xc016739a], .tree
    0xb024759a, .ask 0 [.tree 0xc012369a, .tree 0xc0124759, .tree 0xc0124789, .tree 0xc0124789, .tree
    0xc012369a, .tree 0xc0124859, .tree 0xc012489a, .tree 0xc046789a, .tree 0xc0124759, .tree
    0xc0124759, .tree 0xc0124789, .tree 0xc0124789, .tree 0xc0124859, .tree 0xc0124859, .tree
    0xc012489a, .tree 0xc932145b, .tree 0xc012369a, .tree 0xc0124759, .tree 0xc0124759, .tree
    0xc0124759, .tree 0xc0124759, .tree 0xc012478a, .tree 0xc014395b, .tree 0xc014395b, .tree
    0xc014789a, .tree 0xc024689a, .tree 0xc014395b, .tree 0xc014395b, .tree 0xc0246789, .tree
    0xc0246789, .tree 0xc014395b, .tree 0xc014395b, .tree 0xc014789a, .tree 0xc213485b, .tree
    0xc014395b, .tree 0xc014395b, .tree 0xc213485b, .tree 0xc024789a, .tree 0xc016739a], .ask 0
    [.tree 0xc012369a, .tree 0xc0124759, .tree 0xc0124789, .tree 0xc0124789, .tree 0xc012369a, .tree
    0xc0124859, .tree 0xc012489a, .tree 0xc046789a, .tree 0xc0124759, .tree 0xc0124759, .tree
    0xc0124789, .tree 0xc0124789, .tree 0xc0124859, .tree 0xc0124859, .tree 0xc012489a, .tree
    0xca12345b, .tree 0xc012369a, .tree 0xc0124759, .tree 0xc0124759, .tree 0xc0124759, .tree
    0xc0124759, .tree 0xc012478a, .tree 0xc0143a5b, .tree 0xc0246579, .tree 0xc0143a5b, .tree
    0xc024689a, .tree 0xc0143a5b, .tree 0xc024678a, .tree 0xc0143a5b, .tree 0xc0246789, .tree
    0xc0143a5b, .tree 0xc023679a, .tree 0xc0143a5b, .tree 0xc213485b, .tree 0xc0143a5b, .tree
    0xc213485b, .tree 0xc0143a5b, .tree 0xc024789a, .tree 0xc016739a], .tree 0xb024789a, .tree
    0xb016739a], .tree 0xa0432679, .tree 0xa2346789], .ask 5 [.tree 0xa5640792, .tree 0xa2104789,
    .tree 0xa1024789, .tree 0xa0124789], .ask 5 [.tree 0xa5640329, .tree 0xa1024789, .tree
    0xa0124789], .ask 5 [.tree 0xa5673290, .tree 0xa0124789], .ask 5 [.tree 0xa5612489, .tree
    0xa5612489, .tree 0xa2104789, .tree 0xa1024789, .tree 0xa0124789, .tree 0xa0124789, .tree
    0xa2346789], .ask 5 [.tree 0xa5647892, .tree 0xa2346789, .tree 0xa5647892, .tree 0xa5647892,
    .tree 0xa2346789]], .ask 5 [.ask 5 [.tree 0xa5610239], .ask 5 [.tree 0xa5801439, .tree
    0xa5801439, .tree 0xa5640792, .tree 0xa0432679], .ask 5 [.tree 0xa5640329, .tree 0xa1067389,
    .tree 0xa0167389], .ask 5 [.tree 0xa5673290, .tree 0xa0167389], .ask 5 [.tree 0xa5614389, .tree
    0xa2164789, .tree 0xa1067389, .tree 0xa0167389, .tree 0xa0167389]]], .ask 5 [.ask 5 [.tree
    0x95610238], .ask 5 [.tree 0x95612378, .tree 0x90123678]], .ask 5 [.ask 5 [.tree 0x95610238],
    .ask 5 [.tree 0x95701248, .tree 0x95701248, .ask 5 [.tree 0xa5701248, .tree 0xa2103689, .tree
    0xa1023689, .tree 0xa0123689], .ask 5 [.tree 0xa5701248, .tree 0xa1023689, .tree 0xa0123689],
    .tree 0x95612478, .ask 5 [.tree 0xa5701248, .tree 0xa2134789, .tree 0xa1067389, .tree 0xa0167389,
    .tree 0xa0167389]], .ask 5 [.ask 5 [.tree 0xa5610239], .ask 5 [.tree 0xa5701389, .tree
    0xa2103689, .tree 0xa1023689, .tree 0xa0123689], .ask 5 [.tree 0xa5891043, .tree 0xa1023689,
    .tree 0xa0123689], .ask 5 [.tree 0xa5890143, .tree 0xa0123689]], .ask 5 [.tree 0x95640328, .tree
    0x95640328, .ask 5 [.tree 0xa5640328, .tree 0xa0123689]], .ask 5 [.tree 0x95732148, .tree
    0x95732148], .ask 5 [.tree 0x95612478, .tree 0x95612478, .ask 5 [.tree 0xa5612478, .tree
    0xa2104789, .tree 0xa1024789, .tree 0xa0124789], .ask 5 [.tree 0xa5640329, .tree 0xa1024789,
    .tree 0xa0124789], .tree 0x95612478, .tree 0x95612478, .ask 5 [.tree 0xa5612478, .tree
    0xa2904678, .tree 0xa1234789, .tree 0xa0467892, .tree 0xa2134789]], .ask 5 [.ask 5 [.tree
    0xa5610239], .ask 5 [.tree 0xa5801439, .tree 0xa5801439, .tree 0xa1234789, .tree 0xa0467829],
    .ask 5 [.tree 0xa5640329, .tree 0xa1067389, .tree 0xa0167389], .ask 5 [.tree 0xa5732149, .tree
    0xa0167389], .ask 5 [.tree 0xa5614389, .tree 0xa2134789, .tree 0xa1067389, .tree 0xa0167389,
    .tree 0xa0167389]]], .ask 5 [.ask 5 [.tree 0x95610238], .ask 5 [.tree 0x95701438, .tree
    0x95701438, .ask 5 [.tree 0xa5701438, .tree 0xa1023689, .tree 0xa0123689], .tree 0x95614378],
    .ask 5 [.tree 0x95640328, .tree 0x95640328, .ask 5 [.tree 0xa5640328, .tree 0xa0123689]], .ask 5
    [.tree 0x95721348, .tree 0x95721348], .ask 5 [.tree 0x95614378, .tree 0x95614378, .ask 5 [.tree
    0xa5640329, .tree 0xa1043789, .tree 0xa0143789], .tree 0x95614378, .tree 0x95614378]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private def branch6 : Cert :=
  .ask 5 [.ask 5 [.tree 0x85610247], .ask 5 [.tree 0x85610247, .tree 0x85610247, .ask 5 [.tree
    0x95610247, .tree 0x95734018, .ask 5 [.tree 0xa5610247, .tree 0xa1023789, .tree 0xa0123789],
    .tree 0x90432678], .ask 5 [.tree 0x95610247, .tree 0x95632408, .ask 5 [.tree 0xa5610247, .tree
    0xa0123789]], .ask 5 [.tree 0x95610247, .tree 0x90432678], .ask 5 [.tree 0x95610247, .ask 5
    [.tree 0xa5610247, .tree 0xa5734019, .tree 0xa5678024, .tree 0xa0432679], .tree 0x95678024, .ask
    5 [.tree 0xa5610247, .tree 0xa0143789], .ask 5 [.tree 0xa5610247, .tree 0xa2134789, .tree
    0xa1043789, .tree 0xa0143789, .tree 0xa0143789]]], .ask 5 [.ask 5 [.tree 0x95721038], .ask 5
    [.tree 0x95610378, .tree 0x92104678, .tree 0x91024678, .tree 0x90124678], .ask 5 [.tree
    0x95781043, .tree 0x91024678, .tree 0x90124678], .ask 5 [.tree 0x95780143, .tree 0x90124678]],
    .ask 5 [.tree 0x85632407, .tree 0x85632407, .ask 5 [.tree 0x95632407, .tree 0x90124678]], .ask 5
    [.ask 5 [.tree 0x95610248], .ask 5 [.tree 0x95610248, .tree 0x95610248, .tree 0x92340678, .ask 5
    [.tree 0xa5610248, .tree 0xa1024679, .tree 0xa0124679], .tree 0x90432678, .tree 0x90245678], .ask
    5 [.ask 5 [.tree 0xa5821039], .tree 0x92104678, .tree 0x91024678, .tree 0x90124678], .ask 5
    [.tree 0x95632408, .tree 0x91024678, .tree 0x90124678], .ask 5 [.ask 5 [.tree 0xa5610249], .tree
    0x93240678, .tree 0x92104678, .tree 0x91024678, .tree 0x91024678, .tree 0x90124678, .tree
    0x90124678, .tree 0x90245678], .ask 5 [.ask 5 [.tree 0xa5801239], .tree 0x90124678], .ask 5 [.ask
    5 [.tree 0xa5610249], .ask 5 [.tree 0xa5610249, .tree 0xa5610249, .tree 0xa2104678, .tree
    0xa1024678, .tree 0xa0124678, .tree 0xa0245679], .tree 0x92104678, .tree 0x91024678, .tree
    0x90124678, .tree 0x90124678, .ask 5 [.tree 0xa5679024, .tree 0xa2104678, .tree 0xa1024678, .tree
    0xa0124678, .tree 0xa0146789]], .ask 5 [.tree 0x95678024, .ask 5 [.tree 0xa5801439, .tree
    0xa2104679, .tree 0xa1024679, .tree 0xa0124679], .tree 0x95678024, .ask 5 [.tree 0xa5678024,
    .tree 0xa0124679], .ask 5 [.tree 0xa5678024, .tree 0xa5613489, .tree 0xa1046789, .tree
    0xa0146789, .tree 0xa0146789]]], .ask 5 [.ask 5 [.tree 0x95701238], .ask 5 [.tree 0x95613478,
    .tree 0x90124678]], .ask 5 [.ask 5 [.tree 0x95610248], .ask 5 [.tree 0x95610248, .tree
    0x95610248, .tree 0x92567048, .ask 5 [.tree 0xa5610248, .tree 0xa1024679, .tree 0xa0124679], .ask
    5 [.tree 0xa5610248, .tree 0xa0124679], .ask 5 [.tree 0xa5610248, .tree 0xa2567048, .tree
    0xa5689024, .ask 1 [.tree 0xb1024658, .tree 0xb1024658, .tree 0xb1024658, .tree 0xb1024658, .tree
    0xb1024678, .tree 0xb1024678, .tree 0xb1024678, .tree 0xb1024678, .tree 0xb1024658, .tree
    0xb1024658, .tree 0xb1024658, .tree 0xb1024658, .tree 0xb102468a, .tree 0xb8569024, .tree
    0xb102468a, .ask 1 [.tree 0xc1024658, .tree 0xc1024658, .tree 0xc1024658, .tree 0xc1024658, .tree
    0xc102465b, .tree 0xc102465b, .tree 0xc102465b, .tree 0xc102465b, .tree 0xc1024658, .tree
    0xc1024658, .tree 0xc1024658, .tree 0xc1024658, .tree 0xc102465b, .tree 0xc102465b, .tree
    0xc102465b, .tree 0xc102465b, .tree 0xc102467a, .tree 0xc106389a, .tree 0xc403285b, .tree
    0xc403285b, .tree 0xc403285b, .tree 0xc102678a, .tree 0xca05632b, .tree 0xc102678a, .tree
    0xca05632b, .tree 0xc106389a, .tree 0xc403285b, .tree 0xc403285b, .tree 0xc403285b, .tree
    0xc4032a5b, .tree 0xca05632b, .tree 0xc4032a5b, .tree 0xca05632b, .tree 0xc106389a, .tree
    0xc1024658, .tree 0xc1024658, .tree 0xc1024658, .tree 0xc1024658, .tree 0xc102467a], .tree
    0xb102467a, .tree 0xb106389a, .tree 0xba073268, .tree 0xb403268a, .tree 0xba073268, .tree
    0xb102678a, .tree 0xb124689a, .tree 0xb102678a, .ask 1 [.tree 0xc1024658, .tree 0xc1024658, .tree
    0xc1024658, .tree 0xc1024658, .tree 0xc1024678, .tree 0xc1024678, .tree 0xc1024678, .tree
    0xc1024678, .tree 0xc1024658, .tree 0xc1024658, .tree 0xc1024658, .tree 0xc1024658, .tree
    0xc102468a, .tree 0xca05632b, .tree 0xc102468a, .tree 0xca05632b, .tree 0xc102467a, .tree
    0xc10267b8, .tree 0xc10267b8, .tree 0xc10267b8, .tree 0xc10267b8, .tree 0xc102678a, .tree
    0xc403265b, .tree 0xc102678a, .tree 0xc403265b, .tree 0xc106389a, .tree 0xc403265b, .tree
    0xc403265b, .tree 0xc403265b, .tree 0xc403265b, .tree 0xc403265b, .tree 0xc403265b, .tree
    0xc403265b, .tree 0xc10267b8, .tree 0xc1024658, .tree 0xc1024658, .tree 0xc1024658, .tree
    0xc1024658, .tree 0xc102467a], .tree 0xb106389a, .tree 0xba092368, .tree 0xb403268a, .ask 1
    [.tree 0xc102385b, .tree 0xc102385b, .tree 0xc102385b, .tree 0xc102385b, .tree 0xc1024678, .tree
    0xc1024678, .tree 0xc1024678, .tree 0xc1024678, .tree 0xc102385b, .tree 0xc102385b, .tree
    0xc102385b, .tree 0xc102385b, .tree 0xc102468a, .tree 0xc832405b, .tree 0xc102468a, .tree
    0xc832405b, .tree 0xc102467a, .tree 0xc102385b, .tree 0xc102385b, .tree 0xc102385b, .tree
    0xc102385b, .tree 0xc102678a, .tree 0xc403265b, .tree 0xc102678a, .tree 0xc403265b, .tree
    0xc102385b, .tree 0xc102385b, .tree 0xc102385b, .tree 0xc102385b, .tree 0xc403265b, .tree
    0xc403265b, .tree 0xc403265b, .tree 0xc403265b, .tree 0xc106389a, .tree 0xc1024658, .tree
    0xc1024658, .tree 0xc1024658, .tree 0xc1024658, .tree 0xc102467a], .tree 0xb832690a, .tree
    0xb1246789, .ask 1 [.tree 0xc1023a5b, .tree 0xc1024658, .tree 0xc1023a5b, .tree 0xc1024658, .tree
    0xc1023a5b, .tree 0xc1024678, .tree 0xc1023a5b, .tree 0xc1024678, .tree 0xc1023a5b, .tree
    0xc1024658, .tree 0xc1023a5b, .tree 0xc1024658, .tree 0xc1023a5b, .tree 0xca04325b, .tree
    0xc1023a5b, .tree 0xca04325b, .tree 0xc102467a, .tree 0xc1023a5b, .tree 0xc403265b, .tree
    0xc1023a5b, .tree 0xc403265b, .tree 0xc1023a5b, .tree 0xc403265b, .tree 0xc1023a5b, .tree
    0xc403265b, .tree 0xc1023a5b, .tree 0xc403265b, .tree 0xc1023a5b, .tree 0xc403265b, .tree
    0xc1023a5b, .tree 0xc403265b, .tree 0xc1023a5b, .tree 0xc403265b, .tree 0xc1026ab8, .tree
    0xc1024658, .tree 0xc1024658, .tree 0xc1024658, .tree 0xc1024658, .tree 0xc102467a], .tree
    0xb124678a, .tree 0xb106389a, .tree 0xb1024658, .tree 0xb1024658, .tree 0xb1024658, .tree
    0xb1024658, .tree 0xb102467a], .tree 0xa2134789]], .ask 5 [.tree 0x95670482, .tree 0x92104678,
    .tree 0x91024678, .tree 0x90124678], .ask 5 [.tree 0x95632408, .tree 0x91024678, .tree
    0x90124678], .ask 5 [.tree 0x95732148, .tree 0x90124678], .ask 5 [.ask 5 [.tree 0xa5610249], .ask
    5 [.tree 0xa5610249, .tree 0xa5610249, .tree 0xa2104678, .tree 0xa1024678, .tree 0xa0124678,
    .tree 0xa2134789], .tree 0x92104678, .tree 0x91024678, .tree 0x90124678, .tree 0x90124678, .ask 5
    [.ask 1 [.tree 0xb102465a, .tree 0xb1024678, .tree 0xb102465a, .tree 0xb1024678, .tree
    0xb102465a, .tree 0xb102467a, .tree 0xb102465a, .tree 0xb102467a, .tree 0xb102465a, .tree
    0xb102468a, .tree 0xb102465a, .tree 0xb102468a, .tree 0xb102465a, .tree 0xba563240, .tree
    0xb102465a, .tree 0xba563240, .tree 0xb1024678, .tree 0xb403265a, .tree 0xb102678a, .tree
    0xb403265a, .tree 0xb102678a, .tree 0xb403265a, .tree 0xb124689a, .tree 0xb403265a, .ask 1 [.tree
    0xc1023ba5, .tree 0xc1024678, .tree 0xc1023ba5, .tree 0xc1024678, .tree 0xc1023ba5, .tree
    0xc102467a, .tree 0xc1023ba5, .tree 0xc102467a, .tree 0xc1023ba5, .tree 0xc102468a, .tree
    0xc1023ba5, .tree 0xc102468a, .tree 0xc1023ba5, .tree 0xca563240, .tree 0xc1023ba5, .tree
    0xca563240, .tree 0xc1024678, .tree 0xc1023ba5, .tree 0xc102678a, .tree 0xc1023ba5, .tree
    0xc102678a, .tree 0xc1023ba5, .tree 0xc403265b, .tree 0xc1023ba5, .tree 0xc403265b, .tree
    0xc1023ba5, .tree 0xc403265b, .tree 0xc1023ba5, .tree 0xc403265b, .tree 0xc1023ba5, .tree
    0xc403265b, .tree 0xc1023ba5, .tree 0xc403265b, .tree 0xc10267ba, .tree 0xc102465a, .tree
    0xc1024678, .tree 0xc102465a, .tree 0xc1024678, .tree 0xc1024678], .tree 0xb403265a, .tree
    0xb124679a, .tree 0xb403265a, .ask 1 [.tree 0xc1023ba5, .tree 0xc1024678, .tree 0xc1023ba5, .tree
    0xc1024678, .tree 0xc1023ba5, .tree 0xc102467a, .tree 0xc1023ba5, .tree 0xc102467a, .tree
    0xc1023ba5, .tree 0xc102468a, .tree 0xc1023ba5, .tree 0xc102468a, .tree 0xc1023ba5, .tree
    0xca563240, .tree 0xc1023ba5, .tree 0xca563240, .tree 0xc1024678, .tree 0xc1023ba5, .tree
    0xc102678a, .tree 0xc1023ba5, .tree 0xc102678a, .tree 0xc1023ba5, .tree 0xc403265b, .tree
    0xc1023ba5, .tree 0xc403265b, .tree 0xc1023ba5, .tree 0xc403265b, .tree 0xc1023ba5, .tree
    0xc403265b, .tree 0xc1023ba5, .tree 0xc403265b, .tree 0xc1023ba5, .tree 0xc403265b, .tree
    0xc10268ba, .tree 0xc102465a, .tree 0xc1024678, .tree 0xc102465a, .tree 0xc1024678, .tree
    0xc1024678], .tree 0xb403265a, .tree 0xb1246789, .tree 0xb403265a, .tree 0xb124678a, .tree
    0xb124578a, .tree 0xb102465a, .tree 0xb1024678, .tree 0xb102465a, .tree 0xb1024678, .tree
    0xb1024678], .tree 0xa2104678, .tree 0xa1024678, .tree 0xa0124678, .tree 0xa0146789]], .ask 5
    [.ask 5 [.tree 0xa5610249], .ask 5 [.tree 0xa5801439, .tree 0xa2104679, .tree 0xa1024679, .tree
    0xa0124679], .ask 5 [.tree 0xa5632409, .tree 0xa1024679, .tree 0xa0124679], .ask 5 [.tree
    0xa5732149, .tree 0xa0124679], .ask 5 [.tree 0xa5613489, .tree 0xa2134789, .tree 0xa1046789,
    .tree 0xa0146789, .tree 0xa0146789]]], .ask 5 [.ask 5 [.tree 0x95610248], .ask 5 [.tree
    0x95701438, .tree 0x95701438, .ask 5 [.tree 0xa5701438, .tree 0xa1024689, .tree 0xa0124689],
    .tree 0x95613478], .ask 5 [.tree 0x95632408, .tree 0x95632408, .ask 5 [.tree 0xa5632408, .tree
    0xa0124689]], .ask 5 [.tree 0x95721348, .tree 0x95721348], .ask 5 [.tree 0x95613478, .tree
    0x95613478, .ask 5 [.tree 0xa5632409, .tree 0xa1043789, .tree 0xa0143789], .tree 0x95613478,
    .tree 0x95613478]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private def branch7 : Cert :=
  .ask 5 [.ask 5 [.tree 0x85601237], .ask 5 [.ask 5 [.tree 0x95601238], .ask 5 [.ask 5 [.tree
    0xa5601239], .tree 0x90123678]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private def branch8 : Cert :=
  .ask 5 [.ask 5 [.tree 0x85601247], .ask 5 [.tree 0x85601247, .tree 0x85601247, .ask 5 [.tree
    0x95601247, .tree 0x95734018, .tree 0x95604782, .ask 5 [.tree 0xa5601247, .tree 0xa0123789]],
    .ask 5 [.tree 0x95601247, .tree 0x95732408, .ask 5 [.tree 0xa5601247, .tree 0xa0123789]], .ask 5
    [.tree 0x95601247, .tree 0x95632148], .ask 5 [.tree 0x95601247, .tree 0x92134678, .tree
    0x91234678, .ask 5 [.tree 0xa5601247, .tree 0xa0143789], .tree 0x92134678]], .ask 5 [.ask 5
    [.tree 0x95721038], .ask 5 [.tree 0x95601378, .tree 0x92104678, .tree 0x91024678, .tree
    0x90124678], .ask 5 [.tree 0x95781043, .tree 0x91024678, .tree 0x90124678], .ask 5 [.tree
    0x95780143, .tree 0x90124678]], .ask 5 [.ask 5 [.tree 0x95710238], .ask 5 [.tree 0x95603278,
    .tree 0x91024678, .tree 0x90124678], .ask 5 [.tree 0x95780432, .tree 0x90124678]], .ask 5 [.tree
    0x85632147, .tree 0x85632147], .ask 5 [.ask 5 [.tree 0x95601248], .ask 5 [.tree 0x95601248, .tree
    0x95601248, .tree 0x92134678, .tree 0x91234678, .ask 5 [.tree 0xa5601248, .tree 0xa0124679],
    .tree 0x92134678], .ask 5 [.ask 5 [.tree 0xa5821039], .tree 0x92104678, .tree 0x91024678, .tree
    0x90124678], .ask 5 [.ask 5 [.tree 0xa5810239], .tree 0x91024678, .tree 0x90124678], .ask 5
    [.tree 0x95632148, .tree 0x90124678], .ask 5 [.ask 5 [.tree 0xa5601249], .tree 0x93214678, .tree
    0x92104678, .tree 0x91024678, .tree 0x90124678, .tree 0x90124678, .tree 0x92134678], .ask 5 [.ask
    5 [.tree 0xa5601249], .tree 0x92134678, .tree 0x91234678, .ask 5 [.tree 0xa5632149, .tree
    0xa0124679], .tree 0x92134678]], .ask 5 [.ask 5 [.tree 0x95601248], .ask 5 [.tree 0x95701438,
    .tree 0x95701438, .tree 0x91234678, .ask 5 [.tree 0xa5701438, .tree 0xa0124689]], .ask 5 [.tree
    0x95634781, .tree 0x91234678, .tree 0x95634781], .ask 5 [.tree 0x95632148, .tree 0x95632148],
    .ask 5 [.ask 5 [.tree 0xa5601249], .tree 0x92134678, .tree 0x91234678, .ask 5 [.tree 0xa5632149,
    .tree 0xa0143789], .tree 0x92134678]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private def branch9 : Cert :=
  .ask 5 [.ask 5 [.tree 0x85601437], .ask 5 [.tree 0x85601437, .tree 0x85601437, .ask 5 [.tree
    0x95601437, .tree 0x95723408, .ask 5 [.tree 0xa5601437, .tree 0xa0123789]], .ask 5 [.tree
    0x95601437, .tree 0x95621348]], .ask 5 [.ask 5 [.tree 0x95710238], .ask 5 [.tree 0x95602378,
    .tree 0x91043678, .tree 0x90143678], .ask 5 [.tree 0x95780432, .tree 0x90143678]], .ask 5 [.tree
    0x85621347, .tree 0x85621347], .ask 5 [.ask 5 [.tree 0x95601438], .ask 5 [.tree 0x95601438, .tree
    0x95601438, .tree 0x91234678, .ask 5 [.tree 0xa5601438, .tree 0xa0143679]], .ask 5 [.ask 5 [.tree
    0xa5810239], .tree 0x91043678, .tree 0x90143678], .ask 5 [.tree 0x95621348, .tree 0x90143678],
    .ask 5 [.ask 5 [.tree 0xa5601439], .tree 0x92134678, .tree 0x91043678, .tree 0x90143678, .tree
    0x90143678]]]

private def evidence : Cert := .ask 5 [branch0, branch1, branch2, branch3, branch4, branch5, branch6, branch7, branch8, branch9]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 90000000 in
private theorem checked : verify 8 start 6 31 evidence = true := by
  decide +kernel

/-- A triangle-free connected graph of minimum degree at least five
containing a pentagon and an independent seven-set has an induced tree
on at least eight vertices. -/
private theorem eight (hg : G.Connected) (htf : G.CliqueFree 3)
    (hdeg : ∀ x : V, 5 ≤ (G.neighborFinset x).card) (hα : 7 ≤ G.indepNum)
    (h5 : ∃ a : V, ∃ p : G.Walk a a, p.IsCycle ∧ p.length = 5)
    (cert : verify 8 start 6 31 evidence = true) :
    8 ≤ largestInducedTreeSize G := by
  by_contra! ht
  have ht' : largestInducedTreeSize G ≤ 7 := by omega
  obtain ⟨v,hv,ha⟩ := exists_induced_c5 htf h5
  obtain ⟨x,y,hx,hxy,hy⟩ := boundary hg v ha (far_vertex ht' htf hα v hv ha)
  obtain ⟨f,hl,hb⟩ := seed v hv ha hx hxy hy
  exact verify_sound hdeg htf ht' le_rfl hl hb cert

end
end PentagonFive

open SimpleGraph PentagonFive

theorem OMA.solution : OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2.H1 := by
  classical
  intro V _ _ G hg _ hk hα ht _ _ htf _ h5
  have hd (x : V) : 5 ≤ (G.neighborFinset x).card :=
    by rw [← hk]; exact connectivity_le_neighbor_card (G := G) x
  have he := eight hg htf hd (by omega) h5 checked
  omega
