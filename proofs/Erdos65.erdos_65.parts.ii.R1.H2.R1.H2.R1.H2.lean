import OMAReductions.R_Erdos65_erdos_65_parts_ii_R1_H2_R1_H2_R1
import Mathlib

/-!
Brandt (1997): a non-bipartite graph with 4e > (n-1)^2 + 4 is weakly pancyclic.

This file is an assembly of existing work, each part credited:
* the induction on the order (Hamiltonian case, low-degree vertex outside a non-spanning
  longest cycle, bipartite remainder, deletion), the helper lemmas `retain_density`,
  `induced_card`, `induced_edges`, `cycle_length_bound`, `longest_cycle`,
  `cycle_avoiding_vertex`, `cycle_of_induced`, `triangleFree_edge_bound`,
  `triangle_of_dense` and the statements H2R, H3R, H4R are copied from
  reductions/Erdos65.erdos_65.parts.ii.R1.H2.R1.H2.R2.lean (`main`, its `aux`);
* H2R (Hamiltonian case, Haggkvist-Faudree-Schelp) is the proof of open PR 328093
  (proofs/Erdos65.erdos_65.parts.ii.R1.H2.R1.H2.R2.H2.lean, @zepedroc);
* H3R (light vertex outside a longest cycle) is the proof of open PR 324241
  (proofs/Erdos65.erdos_65.parts.ii.R1.H2.R1.H2.R2.H3.lean, @Falcury);
* H4R (bipartite remainder) is the proof of open PR 324454
  (proofs/Erdos65.erdos_65.parts.ii.R1.H2.R1.H2.R2.H4.lean, @Qwert-ly).
Only renaming and wrapping in sections was done here.
-/

namespace OMA.E65Asm
open SimpleGraph Finset
/-- Häggkvist, Faudree and Schelp's Hamiltonian case, for proper cycle lengths above three. -/
def H2R : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (Fintype.card V - 1) ^ 2 + 4 < 4 * G.edgeSet.ncard →
    3 ∈ G.cycleLengths → Fintype.card V ∈ G.cycleLengths →
    ∀ j, 4 ≤ j → j < Fintype.card V → j ∈ G.cycleLengths

/-- A nonspanning longest cycle in a graph above the density threshold omits a
vertex whose degree is strictly less than half the order.

The Erdős–Gallai cycle bound gives a longest cycle of length at least half the
order. Consider a longest path on its complement with `p` vertices. If both
endpoints have degree at least half the order, each must meet the cycle.
Fix a cycle neighbor of the last endpoint. Each distinct cycle neighbor of the
first endpoint must be separated from it by at least `p + 1` edges in both
directions, since a shorter arc could be replaced by the outside path. The
neighbors of the first endpoint are nonconsecutive, so this bounds its degree
by half the cycle length. If it has only the fixed neighbor, its degree is at
most `p`. A degree of at least half the order then forces `p` to equal the
cycle length, but the path closes through the fixed neighbor to give a cycle
with `p + 1` vertices. -/
def H3R : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a : V) (w : G.Walk a a),
    (Fintype.card V - 1) ^ 2 + 4 < 4 * G.edgeSet.ncard →
    w.IsCycle → (∀ k ∈ G.cycleLengths, k ≤ w.length) → w.length < Fintype.card V →
    ∃ x ∉ w.support, 2 * G.degree x < Fintype.card V

/-- When a vertex of degree less than half the order meets every odd cycle, the
dense graph has all intermediate lengths below any cycle avoiding that vertex. -/
def H4R : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V),
    (Fintype.card V - 1) ^ 2 + 4 < 4 * G.edgeSet.ncard →
    3 ∈ G.cycleLengths → 2 * G.degree x < Fintype.card V →
    (G.induce ({x}ᶜ : Set V)).IsBipartite →
    ∀ c ∈ (G.induce ({x}ᶜ : Set V)).cycleLengths,
      ∀ j, 4 ≤ j → j < c → j ∈ G.cycleLengths

end OMA.E65Asm

section PartH2

/-!
The Hamiltonian case of the Erdős 65 reduction follows the approach of
Häggkvist, Faudree and Schelp, Pancyclic graphs and connected Ramsey number,
Ars Combinatoria 11 (1981), 37–49, Section 3.

The degree count along the Hamiltonian cycle gives a cycle omitting two
adjacent vertices with large degree sum. If the graph has no cycle of
length one less than its order, the neighborhoods of the omitted pair
satisfy cyclic exclusion rules. An alternating neighborhood pattern
forces all edges to cross a bipartition. When the two uncovered vertices
are consecutive in an odd cycle, their degrees bound the total edge count.
Orders nine through eleven use a verified search over the chords of the Hamiltonian cycle.

The list-to-cycle and bipartite-deletion arguments use
proofs/Erdos65.erdos_65.parts.ii.R1.H2.R1.H2.R2.H4.lean,
proofs/Erdos65.erdos_65.parts.ii.R1.H2.R1.H2.R2.H3.lean, and
proofs/Erdos65.erdos_65.parts.ii.R1.H2.R1.H2.R2.H1.lean, with credit to
proofs/opg-forcing-a-2-regular-minor.R1.H1.lean.
The deletion lemmas use reductions/Erdos65.erdos_65.parts.ii.R1.H2.R1.H2.R2.lean.
-/
namespace OMA.Erdos65H2

open SimpleGraph Finset

variable {V : Type*} {G : SimpleGraph V}

private lemma cycle_of_list_with_support {C : List V} {a b : V}
    (hnd : C.Nodup) (hch : C.IsChain G.Adj) (h3 : 3 ≤ C.length)
    (ha : C.head? = some a) (hb : C.getLast? = some b) (hba : G.Adj b a) :
    ∃ (a : V) (w : G.Walk a a), w.IsCycle ∧ w.length = C.length ∧ ∀ x ∈ w.support, x ∈ C := by
  have hne : C ≠ [] := by intro h; simp [h] at h3
  let p := Walk.ofSupport C hne hch
  have hplen : p.length = C.length - 1 := Walk.length_ofSupport hne hch
  have hp : p.IsPath := Walk.IsPath.mk' (by rwa [Walk.support_ofSupport])
  have hadj : G.Adj (C.getLast hne) (C.head hne) := by
    rw [List.getLast?_eq_some_getLast hne] at hb
    rw [List.head?_eq_some_head hne] at ha
    rwa [Option.some.inj hb, Option.some.inj ha]
  refine ⟨C.getLast hne, Walk.cons hadj p, ?_, ?_, ?_⟩
  · apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨by simpa using hp, ?_⟩
    simp only [Walk.length_cons, hplen]
    omega
  · simp only [Walk.length_cons, hplen]
    omega

  · simp only [Walk.support_cons, p, Walk.support_ofSupport, List.mem_cons]
    intro x hx
    rcases hx with rfl | hx
    · exact List.getLast_mem hne
    · exact hx

private lemma cycle_of_list {C : List V} {a b : V}
    (hnd : C.Nodup) (hch : C.IsChain G.Adj) (h3 : 3 ≤ C.length)
    (ha : C.head? = some a) (hb : C.getLast? = some b) (hba : G.Adj b a) :
    C.length ∈ G.cycleLengths := by
  obtain ⟨x, w, hw, hlen, _⟩ := cycle_of_list_with_support hnd hch h3 ha hb hba
  exact ⟨x, w, hw, hlen⟩

private lemma insert_at_neighbor {z u v : V} (hzu : G.Adj z u) (huv : G.Adj u v) :
    ∀ {p : List V}, p.IsChain G.Adj → 2 ≤ p.length → z ∈ p →
      (∀ w ∈ p, G.Adj z w → G.Adj v w) →
      ∃ q : List V, q.Perm (u :: v :: p) ∧ q.IsChain G.Adj ∧
        q.head? = p.head? ∧ q.getLast? = p.getLast? := by
  intro p
  induction p with
  | nil => simp
  | cons r l ih =>
    intro hc hl hz h
    cases l with
    | nil => simp at hl
    | cons s l =>
      have hrs : G.Adj r s := hc.rel
      by_cases hr : z = r
      · subst r
        refine ⟨z :: u :: v :: s :: l, ?_, ?_, rfl, by simp⟩
        · exact (List.Perm.cons z (List.Perm.refl _)).trans
            ((List.Perm.swap u z (v :: s :: l)).trans
              (List.Perm.cons u (List.Perm.swap v z (s :: l))))
        · exact .cons_cons hzu (.cons_cons huv (.cons_cons (h s (by simp) hrs) hc.tail))
      by_cases hs : z = s
      · subst s
        refine ⟨r :: v :: u :: z :: l, ?_, ?_, rfl, by simp⟩
        · exact (List.Perm.swap v r (u :: z :: l)).trans
            ((List.Perm.cons v (List.Perm.swap u r (z :: l))).trans
              (List.Perm.swap u v (r :: z :: l)))
        · exact .cons_cons (h r (by simp) hrs.symm).symm
            (.cons_cons huv.symm (.cons_cons hzu.symm hc.tail))
      have hzl : z ∈ l := by simpa [hr, hs] using hz
      have hlen : 2 ≤ (s :: l).length := by
        cases l <;> simp_all
      obtain ⟨q, hqperm, hq, hhead, hlast⟩ :=
        ih hc.tail hlen (List.mem_cons_of_mem _ hzl) (fun w hw => h w (List.mem_cons_of_mem _ hw))
      refine ⟨r :: q, (hqperm.cons r).trans ?_, ?_, rfl, ?_⟩
      · exact (List.Perm.swap u r (v :: s :: l)).trans
          (List.Perm.cons u (List.Perm.swap v r (s :: l)))
      · exact hq.cons fun w hw => by simpa [hhead] using hc.rel_head? (hhead ▸ hw)
      · have hqne : q ≠ [] := by intro he; simp [he] at hhead
        simpa [List.getLast?_cons_of_ne_nil hqne] using hlast

private def missing (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    Finset (V × V) :=
  (A ×ˢ B).filter fun p => ¬ G.Adj p.1 p.2

private lemma mem_missing [DecidableRel G.Adj] {A B : Finset V} {u v : V} :
    (u, v) ∈ missing G A B ↔ u ∈ A ∧ v ∈ B ∧ ¬ G.Adj u v := by
  simp [missing, and_assoc]

private lemma missing_mono [DecidableRel G.Adj] {A B A' B' : Finset V}
    (ha : A' ⊆ A) (hb : B' ⊆ B) : missing G A' B' ⊆ missing G A B :=
  filter_subset_filter _ (product_subset_product ha hb)

private lemma missing_swap [DecidableRel G.Adj] (A B : Finset V) :
    (missing G B A).card = (missing G A B).card := by
  let f : V × V ↪ V × V := (Equiv.prodComm V V).toEmbedding
  have h : (missing G A B).map f = missing G B A := by
    ext ⟨u, v⟩
    rw [mem_map]
    constructor
    · rintro ⟨⟨a, b⟩, hab, he⟩
      change (b, a) = (u, v) at he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      obtain ⟨ha, hb, hn⟩ := mem_missing.mp hab
      exact mem_missing.mpr ⟨hb, ha, fun h => hn h.symm⟩
    · intro huv
      obtain ⟨hu, hv, hn⟩ := mem_missing.mp huv
      exact ⟨(v, u), mem_missing.mpr ⟨hv, hu, fun h => hn h.symm⟩, rfl⟩
  rw [← h, card_map]

private lemma density_deficit (a b m d : ℕ) (hd : 2 * d ≤ a + b)
    (he : (a + b)^2 + 4 + 4 * m < 4 * (a * b + d)) :
    m + 2 ≤ a := by
  by_contra! h
  zify at hd he h
  have hab := sq_nonneg ((a : ℤ) - b)
  have had : (a : ℤ) + 1 ≤ d := by nlinarith
  have hgap : 0 ≤ (b : ℤ) - a - 2 := by omega
  have hm := mul_nonneg hgap (show 0 ≤ (b : ℤ) - a by omega)
  nlinarith

private def CanInsert (G : SimpleGraph V) (S : Finset V) (u v : V) : Prop :=
  ∃ r ∈ S, G.Adj r u ∧ G.Adj u v ∧ (∀ w ∈ S, G.Adj r w → G.Adj v w)

/-- Delete a chosen vertex of the left side together with a universal vertex
of the right side. A second universal vertex is available for reinsertion. -/
private lemma trim_left [DecidableEq V] [DecidableRel G.Adj]
    {A B : Finset V} {u b : V} (hu : u ∈ A)
    (hB : G.IsIndepSet (B : Set V)) (hcard : B.card = A.card)
    (hm : (missing G A B).card + 2 ≤ A.card)
    (hdrop : (missing G A B).card + 3 ≤ A.card ∨ ∃ w, (u, w) ∈ missing G A B) :
    ∃ v ∈ B.erase b, (missing G (A.erase u) (B.erase v)).card + 3 ≤ A.card ∧
      CanInsert G (A.erase u ∪ B.erase v) u v := by
  let bad := (missing G A B).image Prod.snd
  have hbad : bad.card + 2 ≤ B.card :=
    (Nat.add_le_add_right card_image_le 2).trans (hcard ▸ hm)
  have choose (t : V) : ∃ v ∈ B, v ∉ insert t bad :=
    exists_mem_notMem_of_card_lt_card
      (lt_of_le_of_lt (card_insert_le t bad) (by omega))
  have universal (v : V) (hv : v ∈ B) (hn : v ∉ bad) (w : V) (hw : w ∈ A) :
      G.Adj w v := by
    by_contra h
    exact hn (mem_image.mpr ⟨(w, v), mem_missing.mpr ⟨hw, hv, h⟩, rfl⟩)
  obtain ⟨v, hv, hvout⟩ := choose b
  obtain ⟨r, hr, hrout⟩ := choose v
  have hvb : v ≠ b := fun he => hvout (mem_insert.mpr (Or.inl he))
  have hrv : r ≠ v := fun he => hrout (mem_insert.mpr (Or.inl he))
  have hvbad : v ∉ bad := fun h => hvout (mem_insert_of_mem h)
  have hrbad : r ∉ bad := fun h => hrout (mem_insert_of_mem h)
  refine ⟨v, mem_erase.mpr ⟨hvb, hv⟩, ?_, ?_⟩
  · have hsub := missing_mono (G := G) (erase_subset u A) (erase_subset v B)
    rcases hdrop with h | ⟨w, hw⟩
    · exact (Nat.add_le_add_right (card_le_card hsub) 3).trans h
    · have hlt : (missing G (A.erase u) (B.erase v)).card < (missing G A B).card := by
        apply card_lt_card
        refine lt_of_le_of_ne hsub ?_
        intro he
        have hmem : (u, w) ∈ missing G (A.erase u) (B.erase v) := he ▸ hw
        exact (notMem_erase u A) (mem_missing.mp hmem).1
      omega
  · refine ⟨r, mem_union_right _ (mem_erase.mpr ⟨hrv, hr⟩),
      (universal r hr hrbad u hu).symm, universal v hv hvbad u hu, ?_⟩
    intro w hw hrw
    rcases mem_union.mp hw with hw | hw
    · exact (universal v hv hvbad w (mem_of_mem_erase hw)).symm
    · exact (hB hr (mem_of_mem_erase hw) hrw.ne hrw).elim

private lemma trim_pair [DecidableEq V] [DecidableRel G.Adj]
    {A B : Finset V} {a b : V} (hA : G.IsIndepSet (A : Set V))
    (hB : G.IsIndepSet (B : Set V)) (ha : a ∈ A)
    (hcard : B.card = A.card) (hlarge : 3 ≤ A.card)
    (hab : G.Adj a b) (hm : (missing G A B).card + 2 ≤ A.card) :
    ∃ u ∈ A.erase a, ∃ v ∈ B.erase b,
      (missing G (A.erase u) (B.erase v)).card + 3 ≤ A.card ∧
      (CanInsert G (A.erase u ∪ B.erase v) u v ∨
        CanInsert G (A.erase u ∪ B.erase v) v u) := by
  have left (u : V) (hu : u ∈ A.erase a)
      (hdrop : (missing G A B).card + 3 ≤ A.card ∨ ∃ w, (u, w) ∈ missing G A B) :
      ∃ u ∈ A.erase a, ∃ v ∈ B.erase b,
        (missing G (A.erase u) (B.erase v)).card + 3 ≤ A.card ∧
        (CanInsert G (A.erase u ∪ B.erase v) u v ∨
          CanInsert G (A.erase u ∪ B.erase v) v u) := by
    obtain ⟨v, hv, hsmall, hins⟩ := trim_left (mem_of_mem_erase hu) hB hcard hm hdrop
    exact ⟨u, hu, v, hv, hsmall, Or.inl hins⟩
  by_cases hslack : (missing G A B).card + 3 ≤ A.card
  · obtain ⟨u, hu⟩ : (A.erase a).Nonempty :=
      card_pos.mp (by have := card_erase_add_one ha; omega)
    exact left u hu (Or.inl hslack)
  · obtain ⟨⟨u, v⟩, huv⟩ : (missing G A B).Nonempty := card_pos.mp (by omega)
    obtain ⟨hu, hv, hn⟩ := mem_missing.mp huv
    by_cases he : u = a
    · subst u
      have hvb : v ≠ b := fun h => hn (h ▸ hab)
      have hm' : (missing G B A).card + 2 ≤ B.card := by rwa [missing_swap, hcard]
      obtain ⟨u, hu, hsmall, hins⟩ := trim_left (b := a) hv hA hcard.symm hm'
        (Or.inr ⟨a, mem_missing.mpr ⟨hv, ha, fun h => hn h.symm⟩⟩)
      exact ⟨u, hu, v, mem_erase.mpr ⟨hvb, hv⟩,
        by rwa [missing_swap, hcard] at hsmall,
        Or.inr (by simpa only [union_comm] using hins)⟩
    · exact left u (mem_erase.mpr ⟨he, hu⟩) (Or.inr ⟨v, huv⟩)

/-- On balanced sides there are paths of every even vertex count from four
up to the total order, with the two prescribed ends. -/
private lemma balanced_paths [DecidableEq V] [DecidableRel G.Adj]
    (n : ℕ) {A B : Finset V} (haCard : A.card = n) (hbCard : B.card = n)
    (hd : Disjoint A B) (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V))
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) (hab : G.Adj a b)
    (hm : (missing G A B).card + 2 ≤ n) {k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    ∃ p : List V, p.Nodup ∧ p.IsChain G.Adj ∧ p.head? = some a ∧ p.getLast? = some b ∧
      p.length = 2 * k ∧ (∀ z ∈ p, z ∈ A ∪ B) ∧ (k = n → ∀ z ∈ A ∪ B, z ∈ p) := by
  induction n using Nat.strong_induction_on generalizing A B k with
  | h n ih =>
    by_cases hn : n ≤ 2
    · have he : n = 2 := by omega
      have hk' : k = 2 := by omega
      obtain ⟨u, hu⟩ : (A.erase a).Nonempty :=
        card_pos.mp (by have := card_erase_add_one ha; omega)
      obtain ⟨v, hv⟩ : (B.erase b).Nonempty :=
        card_pos.mp (by have := card_erase_add_one hb; omega)
      obtain ⟨hua, huA⟩ := mem_erase.mp hu
      obtain ⟨hvb, hvB⟩ := mem_erase.mp hv
      have across (r s : V) (hr : r ∈ A) (hs : s ∈ B) : G.Adj r s := by
        by_contra h
        have hpos := card_pos.mpr ⟨(r, s), mem_missing.mpr ⟨hr, hs, h⟩⟩
        omega
      have hAs : {a, u} = A :=
        eq_of_subset_of_card_le (by simp [insert_subset_iff, ha, huA])
          (by simp [Ne.symm hua, haCard, he])
      have hBs : {b, v} = B :=
        eq_of_subset_of_card_le (by simp [insert_subset_iff, hb, hvB])
          (by simp [Ne.symm hvb, hbCard, he])
      refine ⟨[a, v, u, b], ?_,
        .cons_cons (across a v ha hvB)
          (.cons_cons (across u v huA hvB).symm
            (.cons_cons (across u b huA hb) (.singleton _))),
        rfl, rfl, by simp [hk'], ?_, ?_⟩
      · have cross (r s : V) (hr : r ∈ A) (hs : s ∈ B) : r ≠ s :=
          fun h => Finset.disjoint_left.mp hd hr (h ▸ hs)
        simp [List.nodup_cons, hua.symm, hvb,
          cross a v ha hvB, cross a b ha hb, cross u b huA hb, (cross u v huA hvB).symm]
      · intro z hz
        simp only [← hAs, ← hBs, mem_union, mem_insert, mem_singleton]
        simp at hz
        tauto
      · intro _ z hz
        simp only [← hAs, ← hBs, mem_union, mem_insert, mem_singleton] at hz
        simp
        tauto
    · obtain ⟨u, hu, v, hv, hsmall, hins⟩ := trim_pair hA hB ha
        (hbCard.trans haCard.symm) (by omega) hab (by omega)
      let A' := A.erase u
      let B' := B.erase v
      have hAa : a ∈ A' := mem_erase.mpr ⟨(mem_erase.mp hu).1.symm, ha⟩
      have hBb : b ∈ B' := mem_erase.mpr ⟨(mem_erase.mp hv).1.symm, hb⟩
      have hA' : A'.card = n - 1 := by
        have := card_erase_add_one (mem_of_mem_erase hu)
        change (A.erase u).card = n - 1
        omega
      have hB' : B'.card = n - 1 := by
        have := card_erase_add_one (mem_of_mem_erase hv)
        change (B.erase v).card = n - 1
        omega
      have hsubA : A' ⊆ A := erase_subset _ _
      have hsubB : B' ⊆ B := erase_subset _ _
      have hsub : A' ∪ B' ⊆ A ∪ B := union_subset_union hsubA hsubB
      have hrec (t : ℕ) (ht : 2 ≤ t) (htn : t ≤ n - 1) :=
        ih (n - 1) (by omega) hA' hB' (hd.mono hsubA hsubB)
          (fun _ hu _ hv hn => hA (hsubA hu) (hsubA hv) hn)
          (fun _ hu _ hv hn => hB (hsubB hu) (hsubB hv) hn)
          hAa hBb (by change (missing G (A.erase u) (B.erase v)).card + 2 ≤ n - 1; omega)
          ht htn
      by_cases hlt : k < n
      · obtain ⟨p, hp, hc, hpa, hpb, hlen, hmem, _⟩ := hrec k hk (by omega)
        exact ⟨p, hp, hc, hpa, hpb, hlen, fun z hz => hsub (hmem z hz), fun h => by omega⟩
      · have hkn' : k = n := by omega
        obtain ⟨p, hp, hc, hpa, hpb, hlen, hmem, hfull⟩ := hrec (n - 1) (by omega) le_rfl
        have add_pair (r s : V) (hi : CanInsert G (A' ∪ B') r s) :
            ∃ q : List V, q.Perm (r :: s :: p) ∧ q.IsChain G.Adj ∧
              q.head? = some a ∧ q.getLast? = some b := by
          obtain ⟨w, hw, hwr, hrs, hsw⟩ := hi
          obtain ⟨q, hq, hqc, hqa, hqb⟩ := insert_at_neighbor hwr hrs hc
            (by omega) (hfull rfl w hw) (fun z hz => hsw z (hmem z hz))
          exact ⟨q, hq, hqc, hqa.trans hpa, hqb.trans hpb⟩
        obtain ⟨q, hqp, hqc, hqa, hqb⟩ :
            ∃ q : List V, q.Perm (u :: v :: p) ∧ q.IsChain G.Adj ∧
              q.head? = some a ∧ q.getLast? = some b := by
          rcases hins with hi | hi
          · exact add_pair u v hi
          · obtain ⟨q, hqp, hqc, hqa, hqb⟩ := add_pair v u hi
            exact ⟨q, hqp.trans (List.Perm.swap u v p), hqc, hqa, hqb⟩
        have huB : u ∉ B := fun h => Finset.disjoint_left.mp hd (mem_of_mem_erase hu) h
        have hvA : v ∉ A := fun h => Finset.disjoint_left.mp hd h (mem_of_mem_erase hv)
        have huP : u ∉ p := fun h => by simpa [A', B', huB] using hmem u h
        have hvP : v ∉ p := fun h => by simpa [A', B', hvA] using hmem v h
        have huv : u ≠ v := fun h => huB (h ▸ mem_of_mem_erase hv)
        have hql := hqp.length_eq
        refine ⟨q, hqp.nodup_iff.mpr (by simp [huv, huP, hvP, hp]), hqc, hqa, hqb, ?_, ?_, ?_⟩
        · simp only [List.length_cons] at hql
          omega
        · intro z hz
          rcases (show z = u ∨ z = v ∨ z ∈ p by simpa using hqp.mem_iff.mp hz) with rfl | rfl | hz
          · exact mem_union_left _ (mem_of_mem_erase hu)
          · exact mem_union_right _ (mem_of_mem_erase hv)
          · exact hsub (hmem z hz)
        · intro _ z hz
          apply hqp.mem_iff.mpr
          by_cases hzu : z = u
          · simp [hzu]
          by_cases hzv : z = v
          · simp [hzv]
          have hz' : z ∈ A' ∪ B' := by simpa [A', B', hzu, hzv] using hz
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hfull rfl z hz'))

private lemma subset_card_with [DecidableEq V] {A : Finset V} {a : V} {k : ℕ}
    (ha : a ∈ A) (hk : 1 ≤ k) (hle : k ≤ A.card) :
    ∃ B ⊆ A, a ∈ B ∧ B.card = k := by
  have hcard := card_erase_add_one ha
  obtain ⟨B, hB, he⟩ := exists_subset_card_eq (s := A.erase a) (n := k - 1) (by omega)
  have hab : a ∉ B := fun h => notMem_erase a A (hB h)
  refine ⟨insert a B, insert_subset_iff.mpr ⟨ha, hB.trans (erase_subset a A)⟩,
    mem_insert_self _ _, ?_⟩
  rw [card_insert_of_notMem hab, he]
  omega

private lemma partition_at [Fintype V] [DecidableEq V] {x : V}
    (hb : (G.induce ({x}ᶜ : Set V)).IsBipartite) :
    ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = univ.erase x ∧
      ∀ ⦃u v : V⦄, u ≠ x → v ≠ x → G.Adj u v →
        (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) := by
  classical
  obtain ⟨s, t, hst⟩ := hb.exists_isBipartiteWith
  let f : ↑({x}ᶜ : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let A := (univ.filter fun z => z ∈ s).map f
  let B := univ.erase x \ A
  have hsub : A ⊆ univ.erase x := by
    intro u hu
    obtain ⟨v, _, rfl⟩ := mem_map.mp hu
    exact mem_erase.mpr ⟨v.property, mem_univ _⟩
  have hA (u : ↑({x}ᶜ : Set V)) : (u : V) ∈ A ↔ u ∈ s := by
    change f u ∈ (univ.filter fun z => z ∈ s).map f ↔ u ∈ s
    simp
  refine ⟨A, B, ?_, ?_, ?_⟩
  · exact Finset.disjoint_left.mpr fun _ hu hv => (mem_sdiff.mp hv).2 hu
  · ext u
    simp only [B, mem_union, mem_sdiff]
    exact ⟨fun h => h.elim (fun hu => hsub hu) And.left, fun h => by tauto⟩
  · intro u v hu hv huv
    let u' : ↑({x}ᶜ : Set V) := ⟨u, hu⟩
    let v' : ↑({x}ᶜ : Set V) := ⟨v, hv⟩
    have ht (w : ↑({x}ᶜ : Set V)) (hw : w ∈ t) : (w : V) ∈ B :=
      mem_sdiff.mpr ⟨mem_erase.mpr ⟨w.property, mem_univ _⟩,
        fun h => Set.disjoint_left.mp hst.disjoint ((hA w).mp h) hw⟩
    rcases hst.mem_of_adj (v := u') (w := v') huv with ⟨hs, htv⟩ | ⟨htu, hs⟩
    · exact Or.inl ⟨(hA u').mpr hs, ht v' htv⟩
    · exact Or.inr ⟨ht u' htu, (hA v').mpr hs⟩

private lemma triangle_ends [DecidableEq V] {A B : Finset V} {x : V}
    (hd : Disjoint A B)
    (hcross : ∀ ⦃u v : V⦄, u ≠ x → v ≠ x → G.Adj u v →
      (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) (ht : 3 ∈ G.cycleLengths) :
    ∃ a ∈ A, ∃ b ∈ B, G.Adj a b ∧ G.Adj x a ∧ G.Adj x b := by
  have at_x (r s : V) (hr : G.Adj x r) (hs : G.Adj x s) (hrs : G.Adj r s) :
      ∃ a ∈ A, ∃ b ∈ B, G.Adj a b ∧ G.Adj x a ∧ G.Adj x b := by
    rcases hcross hr.ne.symm hs.ne.symm hrs with ⟨hr', hs'⟩ | ⟨hr', hs'⟩
    · exact ⟨r, hr', s, hs', hrs, hr, hs⟩
    · exact ⟨s, hs', r, hr', hrs.symm, hs, hr⟩
  classical
  obtain ⟨s, hs⟩ := is3Clique_iff_exists_cycle_length_three.mpr ht
  obtain ⟨u, v, w, huv, huw, hvw, _⟩ := is3Clique_iff.mp hs
  by_cases hu : u = x
  · subst u
    exact at_x v w huv huw hvw
  by_cases hv : v = x
  · subst v
    exact at_x u w huv.symm hvw huw
  by_cases hw : w = x
  · subst w
    exact at_x u v huw.symm hvw.symm huv
  have h1 := hcross hu hv huv
  have h2 := hcross hu hw huw
  have h3 := hcross hv hw hvw
  have hdis (z : V) : z ∉ A ∨ z ∉ B := by
    by_cases hz : z ∈ A
    · exact Or.inr (Finset.disjoint_left.mp hd hz)
    · exact Or.inl hz
  have hdu := hdis u
  have hdv := hdis v
  have hdw := hdis w
  tauto

private lemma edge_count [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {A B : Finset V} {x : V}
    (hcross : ∀ ⦃u v : V⦄, u ≠ x → v ≠ x → G.Adj u v →
      (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) :
    G.edgeSet.ncard + (missing G A B).card ≤ A.card * B.card + G.degree x := by
  let P := (A ×ˢ B).filter fun p => G.Adj p.1 p.2
  let E := P.image fun p => s(p.1, p.2)
  have hp (u v : V) (hu : u ∈ A) (hv : v ∈ B) (huv : G.Adj u v) : s(u, v) ∈ E :=
    mem_image.mpr ⟨(u, v), mem_filter.mpr ⟨mem_product.mpr ⟨hu, hv⟩, huv⟩, rfl⟩
  have cover : G.edgeFinset ⊆ G.incidenceFinset x ∪ E := by
    intro e
    refine Sym2.inductionOn e ?_
    intro u v he
    have huv : G.Adj u v := (mem_edgeSet (G := G)).mp (mem_edgeFinset.mp he)
    by_cases hu : u = x
    · subst u
      exact mem_union_left _ ((G.mem_incidenceFinset x _).mpr ((G.mem_incidenceSet x v).mpr huv))
    by_cases hv : v = x
    · subst v
      rw [Sym2.eq_swap]
      exact mem_union_left _ ((G.mem_incidenceFinset x _).mpr ((G.mem_incidenceSet x u).mpr huv.symm))
    rcases hcross hu hv huv with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
    · exact mem_union_right _ (hp u v huA hvB huv)
    · rw [Sym2.eq_swap]
      exact mem_union_right _ (hp v u hvA huB huv.symm)
  have hsum : P.card + (missing G A B).card = A.card * B.card := by
    rw [← card_product]
    exact card_filter_add_card_filter_not (s := A ×ˢ B) (fun p => G.Adj p.1 p.2)
  have he := (card_le_card cover).trans (card_union_le (G.incidenceFinset x) E)
  have himage : E.card ≤ P.card := card_image_le
  rw [G.card_incidenceFinset_eq_degree] at he
  rw [Set.ncard_eq_toFinset_card']
  change G.edgeFinset.card + _ ≤ _
  omega

private lemma chain_filter_bound [DecidableEq V] (S : Finset V) :
    ∀ l : List V, l.IsChain (fun u v => u ∈ S ∨ v ∈ S) →
      l.length ≤ 2 * (l.filter fun v => v ∈ S).length + 1
  | [], _ => by simp
  | [_], _ => by simp
  | u :: v :: l, h => by
    have htail := chain_filter_bound S l h.tail.tail
    have huv := h.rel
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;>
      simp [hu, hv] at huv ⊢ <;> omega

private lemma chain_card_bound [DecidableEq V] {S : Finset V} {l : List V}
    (hn : l.Nodup) (hc : l.IsChain (fun u v => u ∈ S ∨ v ∈ S)) :
    l.length ≤ 2 * S.card + 1 := by
  let f := l.filter fun v => v ∈ S
  have hsub : f.toFinset ⊆ S := by
    intro v hv
    simpa [f] using (List.mem_filter.mp (List.mem_toFinset.mp hv)).2
  have hl := card_le_card hsub
  rw [List.toFinset_card_of_nodup (hn.filter _)] at hl
  have h := chain_filter_bound S l hc
  omega

private lemma cycle_sides_bound [DecidableEq V] {x : V} {S : Finset V}
    (hS : ∀ ⦃u v : V⦄, u ≠ x → v ≠ x → G.Adj u v → u ∈ S ∨ v ∈ S)
    {c : ℕ} (hc : c ∈ (G.induce ({x}ᶜ : Set V)).cycleLengths) :
    c ≤ 2 * S.card + 1 := by
  obtain ⟨a, w, hw, rfl⟩ := hc
  let p := w.support.dropLast
  let l := p.map Subtype.val
  have hn : l.Nodup := (List.nodup_map_iff Subtype.val_injective).mpr hw.nodup_dropLast_support
  have hchain : l.IsChain (fun u v => u ∈ S ∨ v ∈ S) := by
    rw [List.isChain_map]
    exact w.isChain_adj_support.dropLast.imp (fun u v huv => hS u.property v.property huv)
  have hl := chain_card_bound hn hchain
  have happ := congrArg List.length w.dropLast_support_concat
  simp only [List.length_append, List.length_singleton, Walk.length_support] at happ
  change p.length + 1 = w.length + 1 at happ
  rw [show l.length = w.length from (List.length_map _).trans (by omega)] at hl
  exact hl


private theorem bipartite_deletion [Fintype V] [DecidableRel G.Adj] {x : V}
    (he : (Fintype.card V - 1) ^ 2 + 4 < 4 * G.edgeSet.ncard)
    (htri : 3 ∈ G.cycleLengths) (hd : 2 * G.degree x < Fintype.card V)
    (hb : (G.induce ({x}ᶜ : Set V)).IsBipartite)
    {c : ℕ} (hc : c ∈ (G.induce ({x}ᶜ : Set V)).cycleLengths)
    {j : ℕ} (hj : 4 ≤ j) (hjc : j ≤ c) : j ∈ G.cycleLengths := by
  classical
  obtain ⟨A, B, hdis, hpart, hcross⟩ := partition_at hb
  have avoid (v : V) (hv : v ∈ A ∪ B) : v ≠ x := (mem_erase.mp (hpart ▸ hv)).1
  have hA : G.IsIndepSet (A : Set V) := by
    intro u hu v hv _ huv
    rcases hcross (avoid u (mem_union_left _ hu)) (avoid v (mem_union_left _ hv)) huv with h | h
    · exact Finset.disjoint_left.mp hdis hv h.2
    · exact Finset.disjoint_left.mp hdis hu h.1
  have hB : G.IsIndepSet (B : Set V) := by
    intro u hu v hv _ huv
    rcases hcross (avoid u (mem_union_right _ hu)) (avoid v (mem_union_right _ hv)) huv with h | h
    · exact Finset.disjoint_left.mp hdis h.1 hu
    · exact Finset.disjoint_left.mp hdis h.2 hv
  have hcard : A.card + B.card = Fintype.card V - 1 := by
    rw [← card_union_of_disjoint hdis, hpart, card_erase_of_mem (mem_univ _), card_univ]
  have hd' : 2 * G.degree x ≤ A.card + B.card := by omega
  have edges := edge_count hcross
  have density : (A.card + B.card)^2 + 4 + 4 * (missing G A B).card <
      4 * (A.card * B.card + G.degree x) := by
    rw [← hcard] at he
    omega
  have hmA := density_deficit _ _ _ _ hd' density
  have hmB : (missing G A B).card + 2 ≤ B.card :=
    density_deficit _ _ _ _ (by rwa [Nat.add_comm])
      (by rwa [Nat.add_comm B.card, Nat.mul_comm B.card])
  obtain ⟨a, ha, b, hb, hab, hxa, hxb⟩ := triangle_ends hdis hcross htri
  have hcA : c ≤ 2 * A.card + 1 := cycle_sides_bound (by
    intro u v hu hv hadj
    exact (hcross hu hv hadj).elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)) hc
  have hcB : c ≤ 2 * B.card + 1 := cycle_sides_bound (by
    intro u v hu hv hadj
    exact (hcross hu hv hadj).elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)) hc
  let k := j / 2
  let n := min A.card B.card
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hkn : k ≤ n := le_min (by dsimp [k]; omega) (by dsimp [k]; omega)
  obtain ⟨A', hAs, ha', hAc⟩ := subset_card_with ha (by omega : 1 ≤ n) (min_le_left _ _)
  obtain ⟨B', hBs, hb', hBc⟩ := subset_card_with hb (by omega : 1 ≤ n) (min_le_right _ _)
  have hm : (missing G A' B').card + 2 ≤ n := by
    have h := card_le_card (missing_mono (G := G) hAs hBs)
    exact le_min (by omega) (by omega)
  obtain ⟨p, hp, hpc, hpa, hpb, hpl, hpm, _⟩ := balanced_paths n hAc hBc
    (hdis.mono hAs hBs)
    (fun _ hu _ hv hn => hA (hAs hu) (hAs hv) hn)
    (fun _ hu _ hv hn => hB (hBs hu) (hBs hv) hn)
    ha' hb' hab hm hk hkn
  by_cases hjEven : j = 2 * k
  · rw [hjEven, ← hpl]
    exact cycle_of_list hp hpc (by omega) hpa hpb hab.symm
  · have hxo : x ∉ p := fun h =>
      avoid x (union_subset_union hAs hBs (hpm x h)) rfl
    have hne : p ≠ [] := by intro h; simp [h] at hpa
    have hch : (x :: p).IsChain G.Adj := hpc.cons fun z hz => by
      have heq : a = z := by simpa [hpa] using hz
      simpa [heq] using hxa
    have hlen : (x :: p).length = j := by simp only [List.length_cons]; dsimp [k] at *; omega
    rw [← hlen]
    exact cycle_of_list (List.nodup_cons.mpr ⟨hxo, hp⟩) hch (by omega)
      rfl (by simpa [List.getLast?_cons_of_ne_nil hne] using hpb) hxb.symm

private theorem retain_density (n e d : ℕ) (hn : 2 ≤ n) (hd : 2 * d < n)
    (hde : d ≤ e) (he : (n - 1) ^ 2 + 4 < 4 * e) :
    (n - 2) ^ 2 + 4 < 4 * (e - d) := by
  by_cases h : 2 * d + 2 ≤ n
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [show k + 2 - 1 = k + 1 by omega] at he
    rw [show k + 2 - 2 = k by omega]
    zify [hde] at *
    nlinarith
  · have hn' : n = 2 * d + 1 := by omega
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    rw [hn', show 2 * (k + 1) + 1 - 1 = 2 * (k + 1) by omega] at he
    rw [show (2 * (k + 1)) ^ 2 = 4 * ((k + 1) ^ 2) by ring] at he
    have he' : (k + 1) ^ 2 + 2 ≤ e := by omega
    rw [hn', show 2 * (k + 1) + 1 - 2 = 2 * k + 1 by omega]
    zify [hde] at he' ⊢
    nlinarith

private theorem induced_card {V : Type} [Fintype V] (x : V)
    [Fintype ↑({x}ᶜ : Set V)] :
    Fintype.card ↑({x}ᶜ : Set V) = Fintype.card V - 1 := by
  classical
  have h : Fintype.card ↑({x} : Set V) = 1 := by simp
  have hc := @Fintype.card_subtype_compl V _ (· ∈ ({x} : Set V)) _
    ‹Fintype ↑({x}ᶜ : Set V)›
  exact hc.trans (by rw [h])

private theorem induced_edges {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableEq V] [DecidableRel G.Adj] (x : V) :
    (G.induce ({x}ᶜ : Set V)).edgeSet.ncard = G.edgeSet.ncard - G.degree x := by
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card' G.edgeSet]
  exact (G.card_edgeFinset_induce_compl_singleton x).trans
    (G.card_edgeFinset_deleteIncidenceSet x)

private theorem cycle_avoiding_vertex {V : Type} {G : SimpleGraph V} {a x : V}
    {w : G.Walk a a} (hw : w.IsCycle) (hx : x ∉ w.support) :
    w.length ∈ (G.induce ({x}ᶜ : Set V)).cycleLengths := by
  let s : Set V := {x}ᶜ
  have hs : ∀ v ∈ w.support, v ∈ s := by
    intro v hv
    simp only [s, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact fun h => hx (h ▸ hv)
  let z := w.induce s hs
  have hmap : z.map (SimpleGraph.Embedding.induce s).toHom = w := w.map_induce hs
  have hz : z.IsCycle := Walk.IsCycle.of_map (f := (SimpleGraph.Embedding.induce s).toHom)
    (hmap.symm ▸ hw)
  have hl := (Walk.length_map (SimpleGraph.Embedding.induce s).toHom z).symm.trans
    (congrArg (fun t : G.Walk a a => t.length) hmap)
  exact ⟨_, z, hz, hl⟩

private theorem cycle_of_induced {V : Type} {G : SimpleGraph V} {s : Set V} {j : ℕ}
    (hj : j ∈ (G.induce s).cycleLengths) : j ∈ G.cycleLengths := by
  obtain ⟨a, w, hw, hj⟩ := hj
  let f : G.induce s ↪g G := SimpleGraph.Embedding.induce s
  exact ⟨f.toHom a, w.map f.toHom, hw.map f.injective, (Walk.length_map f.toHom w).trans hj⟩

/-- Count edges using the independent neighborhood of a maximum-degree vertex.
Non-bipartiteness supplies an edge outside that neighborhood. Each neighbor
of the maximum-degree vertex can see at most one endpoint of this edge. -/
private theorem triangleFree_edge_bound {V : Type} [Fintype V] (G : SimpleGraph V)
    (hnb : ¬ G.IsBipartite) (hfree : G.CliqueFree 3) :
    4 * G.edgeSet.ncard ≤ (Fintype.card V - 1) ^ 2 + 4 := by
  classical
  have outside_edge (s : Set V) (hs : G.IsIndepSet s) :
      ∃ x y, x ∉ s ∧ y ∉ s ∧ G.Adj x y := by
    by_contra! h
    apply hnb
    refine isBipartite_iff_exists_isBipartiteWith.mpr
      ⟨s, sᶜ, ⟨disjoint_compl_right, ?_⟩⟩
    intro x y hxy
    by_cases hx : x ∈ s
    · exact Or.inl ⟨hx, fun hy => hs hx hy hxy.ne hxy⟩
    · exact Or.inr ⟨hx, by by_contra hy; exact h x y hx hy hxy⟩
  obtain ⟨a, _, _⟩ := outside_edge ∅ (by simp [SimpleGraph.IsIndepSet])
  let _ : Nonempty V := ⟨a⟩
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  let A := G.neighborFinset v
  have hA (z : V) : z ∈ A ↔ G.Adj v z := G.mem_neighborFinset v z
  have hi := G.isIndepSet_neighborSet_of_triangleFree hfree v
  obtain ⟨x, y, hx, hy, hxy⟩ := outside_edge _ hi
  have hxA : x ∈ Aᶜ := by simpa [hA] using hx
  have hyA : y ∈ Aᶜ := by simpa [hA] using hy
  let S := (Aᶜ.erase x).erase y
  have hSy : y ∈ Aᶜ.erase x := mem_erase.mpr ⟨hxy.ne.symm, hyA⟩
  have hS (z : V) : z ∈ S ↔ z ≠ y ∧ z ≠ x ∧ z ∉ A := by simp [S]
  have remaining (z : V) (hz : z ∉ A) (hzS : z ∉ S) : z = y ∨ z = x := by
    by_cases h : z = y
    · exact Or.inl h
    · exact Or.inr (by simpa [hS, h, hz] using hzS)
  have hcard : S.card + A.card + 2 = Fintype.card V := by
    calc
      S.card + A.card + 2 = A.card + ((S.card + 1) + 1) := by omega
      _ = A.card + (Aᶜ).card := by
        rw [show S.card + 1 = (Aᶜ.erase x).card from Finset.card_erase_add_one hSy,
          Finset.card_erase_add_one hxA]
      _ = Fintype.card V := Finset.card_add_card_compl A
  have indep (z t : V) (hz : z ∈ A) (ht : t ∈ A) : ¬G.Adj z t :=
    fun h => hi ((hA z).mp hz) ((hA t).mp ht) h.ne h
  let f (z : V) := if G.Adj x z then s(x, z) else s(y, z)
  let I := S.biUnion (fun z => G.incidenceFinset z)
  have incident (z t : V) (hz : z ∈ S) (h : G.Adj z t) : s(z, t) ∈ I :=
    mem_biUnion.mpr ⟨z, hz, (G.mem_incidenceFinset z _).mpr ((G.mem_incidenceSet z t).mpr h)⟩
  have side (z t : V) (hz : z ∉ A) (hzS : z ∉ S) (ht : t ∈ A) (h : G.Adj z t) :
      s(z, t) ∈ A.image f := by
    refine mem_image.mpr ⟨t, ht, ?_⟩
    have hzt := remaining z hz hzS
    rcases hzt with rfl | rfl
    · have hnot : ¬ G.Adj x t := fun hxt =>
        G.isIndepSet_neighborSet_of_triangleFree hfree t hxt.symm h.symm hxy.ne hxy
      simp [f, hnot]
    · simp [f, h]
  have covered : G.edgeFinset ⊆ I ∪ (insert s(x, y) (A.image f)) := by
    intro e
    refine Sym2.inductionOn e ?_
    intro z t he
    have hzt : G.Adj z t := (mem_edgeSet (G := G)).mp (mem_edgeFinset.mp he)
    by_cases hzS : z ∈ S
    · exact mem_union_left _ (incident z t hzS hzt)
    by_cases htS : t ∈ S
    · exact mem_union_left _ (by simpa only [Sym2.eq_swap] using incident t z htS hzt.symm)
    apply mem_union_right
    by_cases hz : z ∈ A
    · have ht : t ∉ A := fun ht => indep z t hz ht hzt
      exact mem_insert_of_mem (by simpa only [Sym2.eq_swap] using side t z ht htS hz hzt.symm)
    by_cases ht : t ∈ A
    · exact mem_insert_of_mem (side z t hz hzS ht hzt)
    have hz' := remaining z hz hzS
    have ht' := remaining t ht htS
    rcases hz' with rfl | rfl <;> rcases ht' with rfl | rfl
    · exact (G.irrefl hzt).elim
    · rw [Sym2.eq_swap]
      exact mem_insert_self _ _
    · exact mem_insert_self _ _
    · exact (G.irrefl hzt).elim
  have hI : I.card ≤ S.card * A.card := by
    calc
      I.card ≤ ∑ z ∈ S, (G.incidenceFinset z).card := card_biUnion_le
      _ ≤ ∑ _z ∈ S, A.card := by
        apply sum_le_sum
        intro z _
        rw [G.card_incidenceFinset_eq_degree]
        exact (G.degree_le_maxDegree z).trans_eq hv
      _ = S.card * A.card := by simp
  have he : G.edgeSet.ncard ≤ (S.card + 1) * A.card + 1 := by
    rw [Set.ncard_eq_toFinset_card']
    change G.edgeFinset.card ≤ _
    have hcover := card_le_card covered
    have hsum := card_union_le I (insert s(x, y) (A.image f))
    have hins := card_insert_le s(x, y) (A.image f)
    have himage : (A.image f).card ≤ A.card := card_image_le
    rw [Nat.add_mul, one_mul]
    omega
  have hn : Fintype.card V - 1 = S.card + 1 + A.card := by omega
  rw [hn]
  have hsquare := sq_nonneg ((S.card : ℤ) + 1 - A.card)
  zify at he ⊢
  nlinarith

private theorem triangle_of_dense {V : Type} [Fintype V] (G : SimpleGraph V)
    (hnb : ¬ G.IsBipartite) (he : (Fintype.card V - 1) ^ 2 + 4 < 4 * G.edgeSet.ncard) :
    3 ∈ G.cycleLengths := by
  classical
  by_contra h
  exact (not_le_of_gt he) (triangleFree_edge_bound G hnb (by
    intro s hs
    exact h (SimpleGraph.is3Clique_iff_exists_cycle_length_three.mp ⟨s, hs⟩)))


/-- A cyclic enumeration extends an injective list of vertices periodically. -/
private structure CycleOrder (G : SimpleGraph V) (n : ℕ) where
  vertex : Fin n ↪ V
  positive : 0 < n
  adj : ∀ i : ℕ, G.Adj (vertex ⟨i % n, Nat.mod_lt _ positive⟩)
    (vertex ⟨(i + 1) % n, Nat.mod_lt _ positive⟩)

private def CycleOrder.atIndex {n : ℕ} (C : CycleOrder G n) (i : ℕ) : V :=
  C.vertex ⟨i % n, Nat.mod_lt _ C.positive⟩

private lemma CycleOrder.atIndex_fin {n : ℕ} (C : CycleOrder G n) (i : Fin n) :
    C.atIndex i = C.vertex i := by
  simp [CycleOrder.atIndex, Nat.mod_eq_of_lt i.isLt]

private lemma CycleOrder.window_injective {n : ℕ} (C : CycleOrder G n) (s : ℕ) :
    Function.Injective (fun i : Fin n => C.atIndex (s + i)) := by
  intro i j h
  have he : s + (i : ℕ) ≡ s + (j : ℕ) [MOD n] :=
    congrArg Fin.val (C.vertex.injective h)
  have := Nat.ModEq.add_left_cancel' s he
  exact Fin.ext (by simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using this)

private lemma CycleOrder.atIndex_congr {n : ℕ} (C : CycleOrder G n) {i j : ℕ}
    (h : i ≡ j [MOD n]) : C.atIndex i = C.atIndex j :=
  congrArg C.vertex (Fin.ext h)

private def CycleOrder.rotate {n : ℕ} (C : CycleOrder G n) (s : ℕ) : CycleOrder G n where
  vertex := ⟨fun i => C.atIndex (s + i), C.window_injective s⟩
  positive := C.positive
  adj i := by
    change G.Adj (C.atIndex (s + i % n)) (C.atIndex (s + (i + 1) % n))
    rw [C.atIndex_congr (Nat.ModEq.rfl.add (Nat.mod_modEq i n)),
      C.atIndex_congr (Nat.ModEq.rfl.add (Nat.mod_modEq (i + 1) n)), ← Nat.add_assoc]
    exact C.adj (s + i)

private lemma CycleOrder.rotate_atIndex {n : ℕ} (C : CycleOrder G n) (s i : ℕ) :
    (C.rotate s).atIndex i = C.atIndex (s + i) :=
  C.atIndex_congr (Nat.ModEq.rfl.add (Nat.mod_modEq i n))

private def orderOfCycle {a : V} {w : G.Walk a a} (hw : w.IsCycle) :
    CycleOrder G w.length where
  vertex := ⟨fun i => w.getVert i,
    fun {i j} h => Fin.ext (hw.getVert_injOn' (by simp; omega) (by simp; omega) h)⟩
  positive := by have := hw.three_le_length; omega
  adj i := by
    change G.Adj (w.getVert (i % w.length)) (w.getVert ((i + 1) % w.length))
    have hi : i % w.length < w.length := Nat.mod_lt _ (by have := hw.three_le_length; omega)
    rw [← Nat.mod_add_mod i w.length 1]
    by_cases h : i % w.length + 1 = w.length
    · simpa only [h, Nat.mod_self, w.getVert_zero, w.getVert_length] using w.adj_getVert_succ hi
    · have hlt : i % w.length + 1 < w.length := by omega
      rw [Nat.mod_eq_of_lt hlt]
      exact w.adj_getVert_succ hi

private lemma orderOfCycle_mem {a : V} {w : G.Walk a a} (hw : w.IsCycle) (i : Fin w.length) :
    (orderOfCycle hw).vertex i ∈ w.support :=
  w.getVert_mem_support _

private def CycleOrder.arc {n : ℕ} (C : CycleOrder G n) (s k : ℕ) : List V :=
  List.ofFn fun i : Fin k => C.atIndex (s + i)

private lemma CycleOrder.arc_length {n : ℕ} (C : CycleOrder G n) (s k : ℕ) :
    (C.arc s k).length = k := List.length_ofFn

private lemma CycleOrder.arc_mem {n : ℕ} (C : CycleOrder G n) {s k : ℕ} {x : V} :
    x ∈ C.arc s k ↔ ∃ i : ℕ, i < k ∧ C.atIndex (s + i) = x := by
  rw [CycleOrder.arc, List.mem_ofFn]
  exact ⟨fun ⟨i, hi⟩ => ⟨i, i.isLt, hi⟩, fun ⟨i, hi, he⟩ => ⟨⟨i, hi⟩, he⟩⟩

private lemma CycleOrder.arc_chain {n : ℕ} (C : CycleOrder G n) (s k : ℕ) :
    (C.arc s k).IsChain G.Adj := by
  simp only [CycleOrder.arc, List.isChain_iff_getElem, List.length_ofFn, List.getElem_ofFn]
  intro i hi
  simpa only [CycleOrder.atIndex, ← Nat.add_assoc] using C.adj (s + i)

private lemma CycleOrder.arc_nodup {n : ℕ} (C : CycleOrder G n) (s : ℕ) {k : ℕ}
    (hk : k ≤ n) : (C.arc s k).Nodup := by
  apply List.nodup_ofFn_ofInjective
  intro i j h
  have h' := C.window_injective s (a₁ := Fin.castLE hk i) (a₂ := Fin.castLE hk j) h
  exact Fin.ext (congrArg (fun t : Fin n => t.val) h')

private lemma CycleOrder.arc_head {n : ℕ} (C : CycleOrder G n) (s : ℕ) {k : ℕ} (hk : 0 < k) :
    (C.arc s k).head? = some (C.atIndex s) := by
  have h : 0 < (C.arc s k).length := by simpa [C.arc_length] using hk
  simp [CycleOrder.arc, List.head?_eq_getElem?, Nat.ne_of_gt hk]

private lemma CycleOrder.arc_last {n : ℕ} (C : CycleOrder G n) (s : ℕ) {k : ℕ} (hk : 0 < k) :
    (C.arc s k).getLast? = some (C.atIndex (s + (k - 1))) := by
  rw [List.getLast?_eq_getElem?, C.arc_length]
  have hi : k - 1 < (C.arc s k).length := by rw [C.arc_length]; omega
  rw [List.getElem?_eq_getElem hi]
  simp [CycleOrder.arc]

private lemma CycleOrder.outside_cycle {n : ℕ} (C : CycleOrder G n) {x : V}
    (hx : ∀ i : Fin n, x ≠ C.vertex i) {s k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    (h₁ : G.Adj x (C.atIndex s)) (h₂ : G.Adj x (C.atIndex (s + (k - 1)))) :
    k + 1 ∈ G.cycleLengths := by
  let l := C.arc s k
  have hlen : l.length = k := C.arc_length s k
  have hhead := C.arc_head s (by omega : 0 < k)
  have hlast := C.arc_last s (by omega : 0 < k)
  have hne : l ≠ [] := by intro h; simp [h] at hlen; omega
  have hx' : x ∉ l := by
    intro hm
    obtain ⟨i, _, hi⟩ := C.arc_mem.mp hm
    exact hx ⟨(s + i) % n, Nat.mod_lt _ C.positive⟩ hi.symm
  have hc : (x :: l).IsChain G.Adj :=
    (C.arc_chain s k).cons (fun y hy => by
      have he := Option.some.inj (hhead.symm.trans hy)
      exact he ▸ h₁)
  rw [← hlen]
  exact cycle_of_list (List.nodup_cons.mpr ⟨hx', C.arc_nodup s hkn⟩)
    hc (by simp only [List.length_cons]; omega) rfl
    (by simpa [List.getLast?_cons_of_ne_nil hne] using hlast) h₂.symm

private lemma CycleOrder.degree_le_half [Fintype V] [DecidableRel G.Adj]
    {n : ℕ} (C : CycleOrder G n) (hn : Fintype.card V = n + 1)
    {x : V} (hx : ∀ i : Fin n, x ≠ C.vertex i)
    {j : ℕ} (hj : 3 ≤ j) (hjn : j ≤ n) (hmiss : j ∉ G.cycleLengths) :
    2 * G.degree x ≤ n := by
  classical
  have hcover : insert x (univ.map C.vertex) = (univ : Finset V) := by
    refine eq_of_subset_of_card_le (subset_univ _) ?_
    have hnot : x ∉ univ.map C.vertex := by
      intro h
      obtain ⟨i, _, hi⟩ := mem_map.mp h
      exact hx i hi.symm
    rw [card_insert_of_notMem hnot, card_map, card_univ, card_univ, Fintype.card_fin, hn]
  let A := (univ : Finset (Fin n)).filter fun i => G.Adj x (C.vertex i)
  have hmap : A.map C.vertex = G.neighborFinset x := by
    ext y
    simp only [A, mem_map, mem_filter, mem_univ, true_and, G.mem_neighborFinset]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hy
      have hy' : y ∈ insert x (univ.map C.vertex) := by rw [hcover]; exact mem_univ _
      obtain ⟨i, _, rfl⟩ := mem_map.mp ((mem_insert.mp hy').resolve_left hy.ne.symm)
      exact ⟨i, hy, rfl⟩
  have hA : A.card = G.degree x := by rw [← card_map (s := A) C.vertex, hmap]; rfl
  let rot (i : Fin n) : Fin n := ⟨((j - 2) + i) % n, Nat.mod_lt _ C.positive⟩
  have hrot : Function.Injective rot :=
    fun _ _ h => C.window_injective (j - 2) (congrArg C.vertex h)
  let B := A.map ⟨rot, hrot⟩
  have hd : Disjoint A B := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hzb
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hzb
    have ha := (mem_filter.mp hi).2
    have hb := (mem_filter.mp hz).2
    apply hmiss
    have h₁ : G.Adj x (C.atIndex i) := (C.atIndex_fin i).symm ▸ ha
    have h₂ : G.Adj x (C.atIndex (↑i + (j - 1 - 1))) := by
      rw [show (i : ℕ) + (j - 1 - 1) = j - 2 + i by omega]
      exact hb
    convert C.outside_cycle hx (s := i) (k := j - 1) (by omega) (by omega) h₁ h₂ using 1
    omega
  have hle := card_le_card (subset_univ (A ∪ B))
  rw [card_union_of_disjoint hd, show B.card = A.card from card_map _, hA, card_univ,
    Fintype.card_fin] at hle
  omega

private lemma not_on_cycle_of_length_pred [Fintype V] {a : V} {w : G.Walk a a}
    (hw : w.IsCycle) (hn : w.length + 1 = Fintype.card V) :
    ∃ x : V, x ∉ w.support := by
  classical
  let s := w.support.dropLast.toFinset
  have hs : s.card = w.length := by
    rw [List.toFinset_card_of_nodup hw.nodup_dropLast_support]
    simp
  have hlt : s.card < (univ : Finset V).card := by rw [hs, card_univ]; omega
  obtain ⟨x, _, hx⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨x, fun hm => hx (List.mem_toFinset.mpr ?_)⟩
  rw [← w.dropLast_support_concat, List.mem_append, List.mem_singleton] at hm
  rcases hm with hm | rfl
  · exact hm
  · have hlen : 0 < w.support.dropLast.length := by
      simpa using Nat.lt_of_lt_of_le (by decide : 0 < 3) hw.three_le_length
    have he : w.support.dropLast[0] = x := by
      rw [List.getElem_dropLast, Walk.support_getElem_zero]
    exact (congrArg (fun y => y ∈ w.support.dropLast) he).mp (List.getElem_mem hlen)

/-- The induction step for a graph that already has a cycle omitting one vertex. -/
private theorem prespanning_step {V : Type} [Fintype V] {G : SimpleGraph V} {n j : ℕ} (hn : Fintype.card V = n)
    (ih : ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
      Fintype.card W < n → (Fintype.card W - 1) ^ 2 + 4 < 4 * H.edgeSet.ncard →
      3 ∈ H.cycleLengths → Fintype.card W ∈ H.cycleLengths →
      ∀ k, 4 ≤ k → k < Fintype.card W → k ∈ H.cycleLengths)
    (he : (n - 1) ^ 2 + 4 < 4 * G.edgeSet.ncard) (ht : 3 ∈ G.cycleLengths)
    (hc : n - 1 ∈ G.cycleLengths) (hj : 4 ≤ j) (hjn : j < n) :
    j ∈ G.cycleLengths := by
  classical
  by_cases hj' : j = n - 1
  · exact hj' ▸ hc
  by_contra hm
  obtain ⟨a, w, hw, hlen⟩ := hc
  have hn' : w.length + 1 = Fintype.card V := by omega
  obtain ⟨x, hx⟩ := not_on_cycle_of_length_pred hw hn'
  let H := G.induce ({x}ᶜ : Set V)
  have hd : 2 * G.degree x < Fintype.card V := by
    have hb := (orderOfCycle hw).degree_le_half hn'.symm
      (x := x) (fun i h => hx (h.symm ▸ orderOfCycle_mem hw i)) (by omega) (by omega) hm
    omega
  have hcard := induced_card x
  have hch : Fintype.card ↑({x}ᶜ : Set V) ∈ H.cycleLengths := by
    rw [hcard, ← hn', Nat.add_sub_cancel]
    exact cycle_avoiding_vertex hw hx
  by_cases hb : H.IsBipartite
  · exact hm (bipartite_deletion (x := x) (hn.symm ▸ he) ht hd hb hch hj (by omega))
  have hde : G.degree x ≤ G.edgeSet.ncard := by
    rw [Set.ncard_eq_toFinset_card', ← G.card_incidenceFinset_eq_degree]
    exact card_le_card (G.incidenceFinset_subset x)
  have he' : (Fintype.card ↑({x}ᶜ : Set V) - 1) ^ 2 + 4 < 4 * H.edgeSet.ncard := by
    rw [hcard, induced_edges]
    have h := retain_density _ _ _ (by omega) hd hde (hn.symm ▸ he)
    simpa only [Nat.sub_sub] using h
  exact hm (cycle_of_induced (ih _ H (by omega) he' (triangle_of_dense H hb he') hch j hj (by omega)))

private lemma chain_reverse {p : List V} (h : p.IsChain G.Adj) : p.reverse.IsChain G.Adj :=
  List.isChain_reverse.mpr (h.imp (fun _ _ h => h.symm))

private lemma chain_append {p q : List V} {a b : V}
    (hp : p.IsChain G.Adj) (hq : q.IsChain G.Adj)
    (ha : p.getLast? = some a) (hb : q.head? = some b) (hab : G.Adj a b) :
    (p ++ q).IsChain G.Adj := by
  apply hp.append hq
  intro x hx y hy
  rw [ha] at hx
  rw [hb] at hy
  have hx' : x = a := by simpa using hx.symm
  have hy' : y = b := by simpa using hy.symm
  simpa [hx', hy'] using hab

private lemma CycleOrder.period {n : ℕ} (C : CycleOrder G n) (i : ℕ) :
    C.atIndex (i + n) = C.atIndex i :=
  C.atIndex_congr (Nat.add_modulus_modEq_iff.mpr Nat.ModEq.rfl)

private lemma CycleOrder.arc_cycle {n : ℕ} (C : CycleOrder G n)
    (s : ℕ) {k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n)
    (h : G.Adj (C.atIndex (s + (k - 1))) (C.atIndex s)) :
    k ∈ G.cycleLengths := by
  rw [← C.arc_length s k]
  exact cycle_of_list (C.arc_nodup s hkn) (C.arc_chain s k)
    (by simpa only [C.arc_length] using hk) (C.arc_head s (by omega)) (C.arc_last s (by omega)) h

private lemma CycleOrder.no_shortcut {n : ℕ} (C : CycleOrder G n) (hn : 4 ≤ n)
    (hm : n - 1 ∉ G.cycleLengths) (s : ℕ) :
    ¬ G.Adj (C.atIndex s) (C.atIndex (s + 2)) := by
  intro h
  apply hm
  exact C.arc_cycle (s + 2) (by omega) (by omega) (by
    rw [show s + 2 + (n - 1 - 1) = s + n by omega, C.period]
    exact h)

private lemma CycleOrder.two_chord_cycle {n i : ℕ} (C : CycleOrder G n)
    (hi : 2 ≤ i) (hin : i + 3 ≤ n)
    (h₁ : G.Adj (C.atIndex 0) (C.atIndex i))
    (h₂ : G.Adj (C.atIndex 1) (C.atIndex (i + 2))) :
    n - 1 ∈ G.cycleLengths := by
  let p := (C.arc 1 i).reverse
  let q := C.arc (i + 2) (n - (i + 1))
  have hpHead : p.head? = some (C.atIndex i) := by
    simpa [p, show 1 + (i - 1) = i by omega] using C.arc_last 1 (by omega : 0 < i)
  have hpLast : p.getLast? = some (C.atIndex 1) := by
    simpa [p] using C.arc_head 1 (by omega : 0 < i)
  have hqHead : q.head? = some (C.atIndex (i + 2)) := C.arc_head _ (by omega)
  have hqLast : q.getLast? = some (C.atIndex 0) := by
    simpa only [q, show i + 2 + (n - (i + 1) - 1) = 0 + n by omega, C.period] using
      C.arc_last (i + 2) (by omega : 0 < n - (i + 1))
  have hpNe : p ≠ [] := by intro h; simp [h] at hpHead
  have hqNe : q ≠ [] := by intro h; simp [h] at hqHead
  have hc := chain_append (chain_reverse (C.arc_chain 1 i)) (C.arc_chain (i + 2) (n - (i + 1)))
    hpLast hqHead h₂
  have hnd : (p ++ q).Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_reverse.mpr (C.arc_nodup 1 (by omega)),
      C.arc_nodup _ (by omega), ?_⟩
    intro x hxp y hxq hxy
    subst y
    have hp' : x ∈ C.arc 1 i := List.mem_reverse.mp hxp
    obtain ⟨u, hu, he⟩ := C.arc_mem.mp hp'
    obtain ⟨v, hv, hf⟩ := C.arc_mem.mp hxq
    have hEq : (⟨u, by omega⟩ : Fin n) = ⟨i + 1 + v, by omega⟩ := by
      apply C.window_injective 1
      simpa only [Fin.val_mk, show 1 + (i + 1 + v) = i + 2 + v by omega] using he.trans hf.symm
    have heq : u = i + 1 + v := congrArg (fun t : Fin n => t.val) hEq
    omega
  have hlen : (p ++ q).length = n - 1 := by
    simp only [p, q, List.length_append, List.length_reverse, C.arc_length]
    omega
  rw [← hlen]
  exact cycle_of_list hnd hc (by omega)
    (by rwa [List.head?_append_of_ne_nil _ hpNe]) (by rwa [List.getLast?_append_of_ne_nil _ hqNe]) h₁

private lemma CycleOrder.degree_as_filter [Fintype V] [DecidableRel G.Adj]
    {n : ℕ} (C : CycleOrder G n) (hn : Fintype.card V = n) (x : V) (s : ℕ) :
    ((univ : Finset (Fin n)).filter fun (i : Fin n) => G.Adj x (C.atIndex (s + i))).card = G.degree x := by
  classical
  let f : Fin n ↪ V := ⟨fun i => C.atIndex (s + i), C.window_injective s⟩
  have hcover : univ.map f = (univ : Finset V) := by
    apply eq_of_subset_of_card_le (subset_univ _)
    simp [hn]
  let S := (univ : Finset (Fin n)).filter fun i => G.Adj x (f i)
  have hmap : S.map f = G.neighborFinset x := by
    ext y
    simp only [S, mem_map, mem_filter, mem_univ, true_and, G.mem_neighborFinset]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hy
      have hy' : y ∈ univ.map f := hcover.symm ▸ mem_univ y
      obtain ⟨i, _, rfl⟩ := mem_map.mp hy'
      exact ⟨i, hy, rfl⟩
  change S.card = _
  rw [← card_map (s := S) f, hmap]
  rfl

/-- The two shifted neighbor sets are disjoint. At most one may contain
each index. Two indices can be filled only by the indicated chords. -/
private lemma CycleOrder.chord_count [Fintype V] [DecidableRel G.Adj]
    {n : ℕ} (C : CycleOrder G n) (hc : Fintype.card V = n) (hn : 6 ≤ n)
    (hm : n - 1 ∉ G.cycleLengths) :
    G.degree (C.atIndex 0) + G.degree (C.atIndex 1) ≤ n ∧
    (n ≤ G.degree (C.atIndex 0) + G.degree (C.atIndex 1) →
      G.Adj (C.atIndex 0) (C.atIndex (n - 3)) ∧ G.Adj (C.atIndex 1) (C.atIndex 4)) ∧
    (n - 1 ≤ G.degree (C.atIndex 0) + G.degree (C.atIndex 1) →
      G.Adj (C.atIndex 0) (C.atIndex (n - 3)) ∨ G.Adj (C.atIndex 1) (C.atIndex 4)) := by
  classical
  let A := (univ : Finset (Fin n)).filter fun (i : Fin n) => G.Adj (C.atIndex 0) (C.atIndex i)
  let B := (univ : Finset (Fin n)).filter fun (i : Fin n) => G.Adj (C.atIndex 1) (C.atIndex (2 + i))
  have hA : A.card = G.degree (C.atIndex 0) := by simpa only [A, zero_add] using C.degree_as_filter hc _ 0
  have hB : B.card = G.degree (C.atIndex 1) := C.degree_as_filter hc _ 2
  have nd (s : ℕ) := C.no_shortcut (by omega) hm s
  have hdis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have ha := (mem_filter.mp hi).2
    have hb := (mem_filter.mp hj).2
    by_cases h0 : (i : ℕ) = 0
    · rw [h0] at ha
      exact G.irrefl ha
    by_cases h1 : (i : ℕ) = 1
    · rw [h1] at hb
      exact nd 1 hb
    by_cases hin : (i : ℕ) + 3 ≤ n
    · exact hm (C.two_chord_cycle (by omega) hin ha (by rwa [Nat.add_comm]))
    have hil := i.isLt
    by_cases hie : (i : ℕ) + 2 = n
    · apply nd (i : ℕ)
      have heq := (congrArg C.atIndex (hie.trans (Nat.zero_add n).symm)).trans (C.period 0)
      exact heq.symm ▸ ha.symm
    · have he : 2 + (i : ℕ) = 1 + n := by omega
      exact G.irrefl (by rwa [he, C.period] at hb)
  have card : (A ∪ B).card = G.degree (C.atIndex 0) + G.degree (C.atIndex 1) := by
    rw [card_union_of_disjoint hdis, hA, hB]
  let p : Fin n := ⟨n - 3, by omega⟩
  let q : Fin n := ⟨2, by omega⟩
  have hp : p ∈ A ∪ B ↔ G.Adj (C.atIndex 0) (C.atIndex (n - 3)) := by
    have hpn := nd (n - 1)
    rw [show n - 1 + 2 = 1 + n by omega, C.period] at hpn
    have hnot : ¬ G.Adj (C.atIndex 1) (C.atIndex (2 + (n - 3))) := by
      rw [show 2 + (n - 3) = n - 1 by omega]
      exact fun h => hpn h.symm
    simp [p, A, B, hnot]
  have hq : q ∈ A ∪ B ↔ G.Adj (C.atIndex 1) (C.atIndex 4) := by
    have hnot := nd 0
    simp [q, A, B, hnot]
  have hpq : p ≠ q := by intro h; have := congrArg Fin.val h; dsimp [p, q] at this; omega
  refine ⟨by simpa [card] using card_le_card (subset_univ (A ∪ B)), ?_, ?_⟩
  · intro hd
    have he := eq_of_subset_of_card_le (subset_univ (A ∪ B)) (by rwa [card_univ, Fintype.card_fin, card])
    rw [he] at hp hq
    exact ⟨hp.mp (mem_univ _), hq.mp (mem_univ _)⟩
  · intro hd
    by_contra! h
    have hsub : A ∪ B ⊆ ((univ : Finset (Fin n)).erase p).erase q := by
      intro i hi
      have hnp : i ≠ p := fun e => h.1 (hp.mp (e ▸ hi))
      have hnq : i ≠ q := fun e => h.2 (hq.mp (e ▸ hi))
      simp [hnp, hnq]
    have h₁ := card_erase_add_one (mem_univ p)
    have h₂ := card_erase_add_one (show q ∈ (univ : Finset (Fin n)).erase p by simp [hpq.symm])
    have hh := card_le_card hsub
    rw [card] at hh
    rw [card_univ, Fintype.card_fin] at h₁
    omega

private lemma sum_shift {n : ℕ} (hn : 0 < n) (f : ℕ → ℕ)
    (hf : ∀ ⦃i j⦄, i ≡ j [MOD n] → f i = f j) (s : ℕ) :
    (∑ i : Fin n, f (i + s)) = ∑ i : Fin n, f i := by
  let rot (i : Fin n) : Fin n := ⟨(i + s) % n, Nat.mod_lt _ hn⟩
  have hi : Function.Injective rot := by
    intro i j h
    have he := Nat.ModEq.add_right_cancel' s (show ↑i + s ≡ ↑j + s [MOD n] from congrArg Fin.val h)
    exact Fin.ext (by simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using he)
  exact Fintype.sum_bijective rot ⟨hi, Finite.surjective_of_injective hi⟩ _ _
    (fun i => hf (Nat.mod_modEq (i + s) n).symm)

private lemma CycleOrder.sum_degrees [Fintype V] [DecidableRel G.Adj]
    {n : ℕ} (C : CycleOrder G n) (hn : Fintype.card V = n) :
    (∑ i : Fin n, G.degree (C.atIndex i)) = 2 * G.edgeSet.ncard := by
  classical
  have hcard := G.sum_degrees_eq_twice_card_edges
  rw [Set.ncard_eq_toFinset_card']
  change _ = 2 * G.edgeFinset.card
  rw [← hcard]
  have hsurj : Function.Surjective C.vertex := by
    intro v
    have he : univ.map C.vertex = (univ : Finset V) := by
      apply eq_of_subset_of_card_le (subset_univ _)
      simp [hn]
    simpa only [mem_map, mem_univ, true_and] using (he.symm ▸ mem_univ v : v ∈ univ.map C.vertex)
  exact Fintype.sum_bijective C.vertex ⟨C.vertex.injective, hsurj⟩ _ _
    (fun i => congrArg (fun y => G.degree y) (C.atIndex_fin i))

/-- The missing cycle forces a shortening chord omitting two consecutive
vertices whose degree sum is large. The proof sums the local deficits of
the consecutive degree sums along the Hamiltonian cycle. -/
private lemma CycleOrder.heavy_shortcut [Fintype V] [DecidableRel G.Adj]
    {n : ℕ} (C : CycleOrder G n) (hc : Fintype.card V = n) (hn : 6 ≤ n)
    (he : (n - 1) ^ 2 + 4 < 4 * G.edgeSet.ncard)
    (hm : n - 1 ∉ G.cycleLengths) :
    ∃ s : ℕ,
      (G.Adj (C.atIndex s) (C.atIndex (s + (n - 3))) ∧
        n - 3 ≤ G.degree (C.atIndex (s + (n - 2))) + G.degree (C.atIndex (s + (n - 1)))) ∨
      (G.Adj (C.atIndex (s + 1)) (C.atIndex (s + 4)) ∧
        n - 3 ≤ G.degree (C.atIndex (s + 2)) + G.degree (C.atIndex (s + 3))) := by
  classical
  by_contra! h
  let d (i : ℕ) := G.degree (C.atIndex i)
  let D (i : ℕ) := d i + d (i + 1)
  let L (i : ℕ) := if D i < n - 3 then 1 else 0
  have dmod {i j : ℕ} (hij : i ≡ j [MOD n]) : d i = d j := congrArg (fun y => G.degree y) (C.atIndex_congr hij)
  have Lmod {i j : ℕ} (hij : i ≡ j [MOD n]) : L i = L j := by
    simp only [L, D, dmod hij, dmod (hij.add Nat.ModEq.rfl)]
  have local_bound (s : ℕ) :
      D s + 2 * L s ≤ n - 2 + L (s + (n - 2)) + L (s + 2) := by
    obtain ⟨hmax, htwo, hone⟩ := (C.rotate s).chord_count hc hn hm
    have hdeg (k : ℕ) : G.degree ((C.rotate s).atIndex k) = d (s + k) :=
      congrArg (fun y : V => G.degree y) (C.rotate_atIndex s k)
    simp only [hdeg, Nat.add_zero, CycleOrder.rotate_atIndex] at hmax htwo hone
    have hl := (h s).1
    have hr := (h s).2
    have hleft : s + (n - 2) + 1 = s + (n - 1) := by omega
    have hright : s + 2 + 1 = s + 3 := by omega
    have hm' : D s ≤ n := hmax
    have htwo' (hh : D s = n) : D (s + (n - 2)) < n - 3 ∧ D (s + 2) < n - 3 := by
      obtain ⟨ha, hb⟩ := htwo (by change n ≤ D s; omega)
      constructor
      · change d (s + (n - 2)) + d (s + (n - 2) + 1) < n - 3
        rw [hleft]
        exact hl (by simpa only [Nat.add_zero] using ha)
      · change d (s + 2) + d (s + 2 + 1) < n - 3
        rw [hright]
        exact hr hb
    have hone' (hh : D s = n - 1) : D (s + (n - 2)) < n - 3 ∨ D (s + 2) < n - 3 := by
      rcases hone (by change n - 1 ≤ D s; omega) with ha | hb
      · left
        change d (s + (n - 2)) + d (s + (n - 2) + 1) < n - 3
        rw [hleft]
        exact hl (by simpa only [Nat.add_zero] using ha)
      · right
        change d (s + 2) + d (s + 2 + 1) < n - 3
        rw [hright]
        exact hr hb
    by_cases hlt : D s < n - 3
    · simp [L, hlt]; omega
    simp only [L, if_neg hlt, mul_zero, add_zero]
    by_cases hs : D s ≤ n - 2
    · omega
    by_cases hs' : D s = n
    · obtain ⟨ha, hb⟩ := htwo' hs'
      simp only [if_pos ha, if_pos hb]
      omega
    · rcases hone' (by omega) with ha | hb
      · simp only [if_pos ha]; omega
      · simp only [if_pos hb]; omega
  have hh := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => local_bound i)
  have hs₁ : (∑ i : Fin n, d (↑i + 1)) = ∑ i : Fin n, d i := by
    exact sum_shift C.positive d (fun _ _ h => dmod h) 1
  have hs₂ : (∑ i : Fin n, L (↑i + (n - 2))) = ∑ i : Fin n, L i := by
    exact sum_shift C.positive L (fun _ _ h => Lmod h) (n - 2)
  have hs₃ : (∑ i : Fin n, L (↑i + 2)) = ∑ i : Fin n, L i := by
    exact sum_shift C.positive L (fun _ _ h => Lmod h) 2
  have hconst : (∑ _ : Fin n, (n - 2)) = n * (n - 2) := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  have hdeg : (∑ i : Fin n, d i) = 2 * G.edgeSet.ncard := C.sum_degrees hc
  simp only [D, sum_add_distrib, ← mul_sum, hconst, hs₁, hs₂, hs₃, hdeg] at hh
  have hbound : 4 * G.edgeSet.ncard ≤ n * (n - 2) := by omega
  have hd : n * (n - 2) ≤ (n - 1) ^ 2 + 4 := by
    obtain ⟨m, hm'⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [hm', show m + 2 - 1 = m + 1 by omega, Nat.add_sub_cancel]
    nlinarith
  exact (not_le_of_gt he) (hbound.trans hd)

/-- A shorter cycle leaving out a pair of adjacent high-degree vertices,
expressed by the list of vertices of that cycle. -/
private lemma CycleOrder.heavy_omissions [Fintype V] [DecidableRel G.Adj]
    {n : ℕ} (C : CycleOrder G n) (hc : Fintype.card V = n) (hn : 6 ≤ n)
    (he : (n - 1) ^ 2 + 4 < 4 * G.edgeSet.ncard) (hm : n - 1 ∉ G.cycleLengths) :
    ∃ a b : V, G.Adj a b ∧ n - 3 ≤ G.degree a + G.degree b ∧
      ∃ (l : List V) (u v : V), l.length = n - 2 ∧ l.Nodup ∧ l.IsChain G.Adj ∧
        l.head? = some u ∧ l.getLast? = some v ∧ G.Adj v u ∧ a ∉ l ∧ b ∉ l := by
  obtain ⟨s, hs⟩ := C.heavy_shortcut hc hn he hm
  let R := C.rotate s
  rcases hs with ⟨hclose, hd⟩ | ⟨hclose, hd⟩
  · have avoid (j : ℕ) (hj : n - 2 ≤ j) (hjn : j < n) : R.atIndex j ∉ R.arc 0 (n - 2) := by
      intro h
      obtain ⟨i, hi, he'⟩ := R.arc_mem.mp h
      have hf : (⟨i, by omega⟩ : Fin n) = ⟨j, hjn⟩ :=
        R.window_injective 0 (by simpa only [Fin.val_mk, zero_add] using he')
      have heq := congrArg (fun i : Fin n => i.val) hf
      change i = j at heq
      omega
    refine ⟨R.atIndex (n - 2), R.atIndex (n - 1), ?_, ?_,
      R.arc 0 (n - 2), R.atIndex 0, R.atIndex (n - 3), R.arc_length _ _,
      R.arc_nodup _ (by omega), R.arc_chain _ _, R.arc_head _ (by omega), ?_, ?_,
      avoid _ le_rfl (by omega), avoid _ (by omega) (by omega)⟩
    · simpa only [show n - 2 + 1 = n - 1 by omega, CycleOrder.atIndex] using R.adj (n - 2)
    · change n - 3 ≤ G.degree ((C.rotate s).atIndex _) + G.degree ((C.rotate s).atIndex _)
      simp only [show ∀ k, G.degree ((C.rotate s).atIndex k) = G.degree (C.atIndex (s + k)) from
        fun k => congrArg (fun y : V => G.degree y) (C.rotate_atIndex s k)]
      exact hd
    · simpa only [zero_add, show n - 2 - 1 = n - 3 by omega] using
        R.arc_last 0 (by omega : 0 < n - 2)
    · simpa only [R, CycleOrder.rotate_atIndex, Nat.add_zero] using hclose.symm
  · have avoid (j : ℕ) (hj : j ≤ 1) : R.atIndex (2 + j) ∉ R.arc 4 (n - 2) := by
      intro h
      obtain ⟨i, hi, he'⟩ := R.arc_mem.mp h
      have hf : (⟨2 + i, by omega⟩ : Fin n) = ⟨j, by omega⟩ :=
        R.window_injective 2 (by simpa only [Fin.val_mk, ← Nat.add_assoc] using he')
      have heq := congrArg (fun i : Fin n => i.val) hf
      change 2 + i = j at heq
      omega
    refine ⟨R.atIndex 2, R.atIndex 3, R.adj 2, ?_,
      R.arc 4 (n - 2), R.atIndex 4, R.atIndex 1, R.arc_length _ _,
      R.arc_nodup _ (by omega), R.arc_chain _ _, R.arc_head _ (by omega), ?_, ?_,
      avoid 0 (by omega), avoid 1 (by omega)⟩
    · change n - 3 ≤ G.degree ((C.rotate s).atIndex _) + G.degree ((C.rotate s).atIndex _)
      simp only [show ∀ k, G.degree ((C.rotate s).atIndex k) = G.degree (C.atIndex (s + k)) from
        fun k => congrArg (fun y : V => G.degree y) (C.rotate_atIndex s k)]
      exact hd
    · simpa only [show 4 + (n - 2 - 1) = 1 + n by omega, R.period] using
        R.arc_last 4 (by omega : 0 < n - 2)
    · simpa only [R, CycleOrder.rotate_atIndex] using hclose

private lemma CycleOrder.prespanning_five [Fintype V] [DecidableRel G.Adj]
    (C : CycleOrder G 5) (hc : Fintype.card V = 5)
    (he : 20 < 4 * G.edgeSet.ncard) : 4 ∈ G.cycleLengths := by
  classical
  by_contra hm
  have two (s : ℕ) : G.degree (C.atIndex s) ≤ 2 := by
    let R := C.rotate s
    let F := (univ : Finset (Fin 5)).filter fun (i : Fin 5) => G.Adj (R.atIndex 0) (R.atIndex i)
    have hF : F.card = G.degree (C.atIndex s) := by
      have hf := R.degree_as_filter hc (R.atIndex 0) 0
      have hdeg := congrArg (fun y : V => G.degree y) (C.rotate_atIndex s 0)
      simpa only [F, R, zero_add, Nat.add_zero, hdeg] using hf
    have hsub : F ⊆ {1, 4} := by
      intro i hi
      have ha := (mem_filter.mp hi).2
      have hbad (k : ℕ) := R.no_shortcut (by decide) hm k
      have hi' := i.isLt
      have hei : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega
      rcases hei with h | h | h | h | h
      · rw [h] at ha
        exact (G.irrefl ha).elim
      · exact mem_insert.mpr (Or.inl (Fin.ext h))
      · rw [h] at ha
        exact (hbad 0 ha).elim
      · rw [h] at ha
        have hbad' := hbad 3
        rw [show 3 + 2 = 0 + 5 by omega, R.period] at hbad'
        exact (hbad' ha.symm).elim
      · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (Fin.ext h)))
    have hh := card_le_card hsub
    rw [hF] at hh
    exact hh.trans (by decide)
  have hh := sum_le_sum (s := (univ : Finset (Fin 5))) (fun i _ => two i)
  rw [C.sum_degrees hc] at hh
  norm_num at hh
  omega

private lemma CycleOrder.atIndex_surjective [Fintype V] {n : ℕ} (C : CycleOrder G n)
    (hn : Fintype.card V = n) : ∀ x : V, ∃ i : Fin n, C.atIndex i = x := by
  classical
  intro x
  have he : univ.map C.vertex = (univ : Finset V) := by
    apply eq_of_subset_of_card_le (subset_univ _)
    simp [hn]
  obtain ⟨i, _, rfl⟩ := mem_map.mp (he.symm ▸ mem_univ x : x ∈ univ.map C.vertex)
  exact ⟨i, C.atIndex_fin i⟩

private lemma CycleOrder.edge_bound [Fintype V] [DecidableRel G.Adj]
    {n : ℕ} (C : CycleOrder G n) (hn : Fintype.card V = n) (F : Finset (Sym2 V))
    (hf : ∀ i j : Fin n, i.val < j.val → G.Adj (C.atIndex i) (C.atIndex j) →
      j.val = i.val + 1 ∨ (i.val = 0 ∧ j.val + 1 = n) ∨ s(C.atIndex i, C.atIndex j) ∈ F) :
    G.edgeSet.ncard ≤ n + F.card := by
  classical
  let P := (univ : Finset (Fin n)).image fun (i : Fin n) => s(C.atIndex i, C.atIndex (i.val + 1))
  have around (i : Fin n) : s(C.atIndex i, C.atIndex (i.val + 1)) ∈ P :=
    mem_image.mpr ⟨i, mem_univ _, rfl⟩
  have hin (i j : Fin n) (hi : i.val < j.val) (h : G.Adj (C.atIndex i) (C.atIndex j)) :
      s(C.atIndex i, C.atIndex j) ∈ P ∪ F := by
    rcases hf i j hi h with hi | ⟨h₁, h₂⟩ | he
    · exact mem_union_left _ (hi.symm ▸ around i)
    · apply mem_union_left
      rw [Sym2.eq_swap]
      have hp := around j
      rwa [h₂, show C.atIndex n = C.atIndex 0 from (by simpa only [zero_add] using C.period 0), ← h₁] at hp
    · exact mem_union_right _ he
  have hsub : G.edgeFinset ⊆ P ∪ F := by
    intro e
    refine Sym2.inductionOn e ?_
    intro x y he
    have ha := (mem_edgeSet (G := G)).mp (mem_edgeFinset.mp he)
    obtain ⟨i, rfl⟩ := C.atIndex_surjective hn x
    obtain ⟨j, rfl⟩ := C.atIndex_surjective hn y
    rcases lt_trichotomy i.val j.val with hl | heq | hr
    · exact hin i j hl ha
    · exact (ha.ne (congrArg C.atIndex heq)).elim
    · rw [Sym2.eq_swap]
      exact hin j i hr ha.symm
  have hP : P.card ≤ n := by
    simpa only [card_univ, Fintype.card_fin] using
      card_image_le (s := (univ : Finset (Fin n))) (f := fun i => s(C.atIndex i, C.atIndex (i.val + 1)))
  rw [Set.ncard_eq_toFinset_card']
  exact ((card_le_card hsub).trans (card_union_le _ _)).trans (Nat.add_le_add_right hP _)

private lemma CycleOrder.ordered_two [Fintype V] [DecidableRel G.Adj]
    {n : ℕ} (C : CycleOrder G n) (hn : 4 ≤ n) (hm : n - 1 ∉ G.cycleLengths)
    {i j : Fin n} (h : G.Adj (C.atIndex i) (C.atIndex j)) :
    j.val ≠ i.val + 2 ∧ j.val + 2 ≠ i.val + n := by
  constructor
  · intro he
    exact C.no_shortcut hn hm i (he ▸ h)
  · intro he
    apply C.no_shortcut hn hm j
    rw [he, C.period]
    exact h.symm

private lemma CycleOrder.triangle_same_parity [Fintype V]
    {n : ℕ} (C : CycleOrder G n) (hn : Fintype.card V = n) (ht : 3 ∈ G.cycleLengths) :
    ∃ i j : Fin n, i.val < j.val ∧ i.val % 2 = j.val % 2 ∧ G.Adj (C.atIndex i) (C.atIndex j) := by
  classical
  obtain ⟨s, hs⟩ := is3Clique_iff_exists_cycle_length_three.mpr ht
  obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ := is3Clique_iff.mp hs
  obtain ⟨i, rfl⟩ := C.atIndex_surjective hn x
  obtain ⟨j, rfl⟩ := C.atIndex_surjective hn y
  obtain ⟨k, rfl⟩ := C.atIndex_surjective hn z
  have pair (i j : Fin n) (he : i.val % 2 = j.val % 2) (ha : G.Adj (C.atIndex i) (C.atIndex j)) :
      ∃ u v : Fin n, u.val < v.val ∧ u.val % 2 = v.val % 2 ∧ G.Adj (C.atIndex u) (C.atIndex v) := by
    rcases lt_trichotomy i.val j.val with hi | h | hj
    · exact ⟨i, j, hi, he, ha⟩
    · exact (ha.ne (congrArg C.atIndex h)).elim
    · exact ⟨j, i, hj, he.symm, ha.symm⟩
  by_cases hij : i.val % 2 = j.val % 2
  · exact pair i j hij hxy
  by_cases hik : i.val % 2 = k.val % 2
  · exact pair i k hik hxz
  exact pair j k (by omega) hyz

private lemma CycleOrder.prespanning_six [Fintype V] [DecidableRel G.Adj]
    (C : CycleOrder G 6) (hn : Fintype.card V = 6) (ht : 3 ∈ G.cycleLengths) :
    5 ∈ G.cycleLengths := by
  by_contra hm
  obtain ⟨i, j, hij, hp, ha⟩ := C.triangle_same_parity hn ht
  obtain ⟨h₂, h₄⟩ := C.ordered_two (by decide) hm ha
  have := i.isLt
  have := j.isLt
  omega

private lemma CycleOrder.prespanning_seven [Fintype V] [DecidableRel G.Adj]
    (C : CycleOrder G 7) (hc : Fintype.card V = 7)
    (he : 40 < 4 * G.edgeSet.ncard) : 6 ∈ G.cycleLengths := by
  classical
  by_contra hm
  let A := (univ : Finset (Fin 7)).filter fun (i : Fin 7) => G.Adj (C.atIndex i) (C.atIndex (i.val + 3))
  let rot (i : Fin 7) : Fin 7 := ⟨(i.val + 2) % 7, Nat.mod_lt _ (by decide)⟩
  have hi : Function.Injective rot :=
    fun _ _ h => C.window_injective 2 (by simpa only [rot, CycleOrder.atIndex, Nat.add_comm] using congrArg C.vertex h)
  let B := A.map ⟨rot, hi⟩
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro z hz hzb
    obtain ⟨i, hip, rfl⟩ := mem_map.mp hzb
    have heq : G.Adj (C.atIndex (i.val + 2)) (C.atIndex (i.val + 5)) := by
      have hh := (mem_filter.mp hz).2
      dsimp [rot] at hh
      rwa [C.atIndex_congr (Nat.mod_modEq _ _),
        C.atIndex_congr ((Nat.mod_modEq (i.val + 2) 7).add_right 3)] at hh
    let R := C.rotate (i.val + 2)
    apply hm
    have h₁ : G.Adj (R.atIndex 0) (R.atIndex 3) := by
      simpa only [R, CycleOrder.rotate_atIndex, Nat.add_zero, Nat.add_assoc] using heq
    have h₂ : G.Adj (R.atIndex 1) (R.atIndex (3 + 2)) := by
      have hh := (mem_filter.mp hip).2
      simp only [R, CycleOrder.rotate_atIndex]
      rw [show i.val + 2 + 1 = i.val + 3 by omega, show i.val + 2 + (3 + 2) = i.val + 7 by omega, C.period]
      exact hh.symm
    exact R.two_chord_cycle (by decide) (by decide) h₁ h₂
  have hcard := card_le_card (subset_univ (A ∪ B))
  rw [card_union_of_disjoint hd, show B.card = A.card from card_map _, card_univ, Fintype.card_fin] at hcard
  let F := A.image fun (i : Fin 7) => s(C.atIndex i, C.atIndex (i.val + 3))
  have hb : G.edgeSet.ncard ≤ 7 + F.card := C.edge_bound hc F (by
    intro i j hlt hij
    obtain ⟨h₂, h₅⟩ := C.ordered_two (by decide) hm hij
    have hil := i.isLt
    have hjl := j.isLt
    have hs : j.val = i.val + 1 ∨ (i.val = 0 ∧ j.val + 1 = 7) ∨
        j.val = i.val + 3 ∨ j.val + 3 = i.val + 7 := by omega
    rcases hs with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · apply Or.inr ∘ Or.inr
      refine mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · simpa only [← h] using hij
      · simp only [← h]
    · apply Or.inr ∘ Or.inr
      refine mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · rw [h, C.period]
        exact hij.symm
      · rw [h, C.period, Sym2.eq_swap])
  have hf : F.card ≤ A.card := card_image_le
  omega

private lemma filtered_pair_card {α : Type*} [DecidableEq α] (p : α → Prop) [DecidablePred p]
    {a b : α} (h : ¬ (p a ∧ p b)) : (({a, b} : Finset α).filter p).card ≤ 1 := by
  by_cases ha : p a
  · have hb : ¬ p b := fun hb => h ⟨ha, hb⟩
    simp [Finset.filter_insert, Finset.filter_singleton, ha, hb]
  · rw [Finset.filter_insert, if_neg ha]
    exact (card_filter_le _ _).trans (by simp)

private lemma CycleOrder.prespanning_eight [Fintype V] [DecidableRel G.Adj]
    (C : CycleOrder G 8) (hc : Fintype.card V = 8)
    (he : 53 < 4 * G.edgeSet.ncard) (ht : 3 ∈ G.cycleLengths) : 7 ∈ G.cycleLengths := by
  classical
  by_contra hm
  obtain ⟨i, j, hij, hp, ha⟩ := C.triangle_same_parity hc ht
  obtain ⟨h₂, h₆⟩ := C.ordered_two (by decide) hm ha
  have hil := i.isLt
  have hjl := j.isLt
  have hd : j.val = i.val + 4 := by omega
  let R := C.rotate i
  have hdiam : G.Adj (R.atIndex 0) (R.atIndex 4) := by
    simpa only [R, CycleOrder.rotate_atIndex, Nat.add_zero, ← hd] using ha
  have pair (s t : ℕ) (ht₂ : 2 ≤ t) (ht₈ : t + 3 ≤ 8) :
      ¬ (G.Adj (R.atIndex s) (R.atIndex (s + t)) ∧
        G.Adj (R.atIndex (s + 1)) (R.atIndex (s + (t + 2)))) := by
    intro ⟨ha, hb⟩
    apply hm
    apply (R.rotate s).two_chord_cycle ht₂ ht₈
    · simpa only [CycleOrder.rotate_atIndex, Nat.add_zero] using ha
    · simpa only [CycleOrder.rotate_atIndex] using hb
  have k₁ : ¬ G.Adj (R.atIndex 1) (R.atIndex 6) :=
    fun h => pair 0 4 (by decide) (by decide) ⟨hdiam, h⟩
  have k₂ : ¬ G.Adj (R.atIndex 2) (R.atIndex 5) := by
    intro h
    apply pair 4 4 (by decide) (by decide)
    have h₀ : R.atIndex 8 = R.atIndex 0 := R.period 0
    have h₂ : R.atIndex 10 = R.atIndex 2 := R.period 2
    exact ⟨h₀.symm ▸ hdiam.symm, h₂.symm ▸ h.symm⟩
  have k₃ : ¬ G.Adj (R.atIndex 3) (R.atIndex 6) := by
    intro h
    apply pair 3 3 (by decide) (by decide)
    exact ⟨h, (R.period 0).symm ▸ hdiam.symm⟩
  have k₄ : ¬ G.Adj (R.atIndex 2) (R.atIndex 7) := by
    intro h
    apply pair 7 3 (by decide) (by decide)
    exact ⟨(R.period 2).symm ▸ h.symm, (R.period 0).symm ▸ (R.period 4).symm ▸ hdiam⟩
  let pred (p : Fin 8 × Fin 8) : Prop := G.Adj (R.atIndex p.1) (R.atIndex p.2)
  let P := ({(0, 3), (1, 5)} : Finset (Fin 8 × Fin 8)).filter pred
  let Q := ({(2, 6), (4, 7)} : Finset (Fin 8 × Fin 8)).filter pred
  let S := ({(0, 5), (3, 7)} : Finset (Fin 8 × Fin 8)).filter pred
  let T : Finset (Fin 8 × Fin 8) := {(0, 4), (1, 4)}
  have hpCard : P.card ≤ 1 := filtered_pair_card pred (pair 0 3 (by decide) (by decide))
  have hqCard : Q.card ≤ 1 := filtered_pair_card pred (by
    intro ⟨h₂, h₄⟩
    apply pair 6 4 (by decide) (by decide)
    exact ⟨(R.period 2).symm ▸ h₂.symm, (R.period 4).symm ▸ h₄.symm⟩)
  have hsCard : S.card ≤ 1 := filtered_pair_card pred (by
    intro ⟨h₀, h₃⟩
    apply pair 7 4 (by decide) (by decide)
    exact ⟨(R.period 3).symm ▸ h₃.symm, (R.period 0).symm ▸ (R.period 5).symm ▸ h₀⟩)
  have htCard : T.card ≤ 2 := by decide
  let U := P ∪ Q ∪ S ∪ T
  let F := U.image fun p => s(R.atIndex p.1, R.atIndex p.2)
  have hU : U.card ≤ 5 := by
    have h₁ := card_union_le P Q
    have h₂ := card_union_le (P ∪ Q) S
    have h₃ := card_union_le (P ∪ Q ∪ S) T
    change (P ∪ Q ∪ S ∪ T).card ≤ 5
    omega
  have hF : F.card ≤ U.card := card_image_le
  have hbound : G.edgeSet.ncard ≤ 8 + F.card := R.edge_bound hc F (by
    intro i j hij hadj
    obtain ⟨h₂, h₆⟩ := R.ordered_two (by decide) hm hadj
    have enum : ∀ i j : Fin 8, i.val < j.val → j.val ≠ i.val + 2 → j.val + 2 ≠ i.val + 8 →
        j.val = i.val + 1 ∨ (i.val = 0 ∧ j.val + 1 = 8) ∨
          (i,j) ∈ ({(0,3),(0,4),(0,5),(1,4),(1,5),(1,6),(2,5),(2,6),
            (2,7),(3,6),(3,7),(4,7)} : Finset (Fin 8 × Fin 8)) := by decide
    rcases enum i j hij h₂ h₆ with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · apply Or.inr ∘ Or.inr
      refine mem_image.mpr ⟨(i, j), ?_, rfl⟩
      simp only [mem_insert, mem_singleton] at h
      rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;>
        simp_all only [U, P, Q, S, T, mem_union, mem_filter, mem_insert, mem_singleton, pred,
          Prod.mk.injEq] <;> tauto)
  omega

private lemma cycle_order_of_list {n : ℕ} {l : List V} {u v : V}
    (hlen : l.length = n) (h3 : 3 ≤ n) (hnd : l.Nodup) (hch : l.IsChain G.Adj)
    (hu : l.head? = some u) (hv : l.getLast? = some v) (hc : G.Adj v u) :
    ∃ C : CycleOrder G n, ∀ i : Fin n, C.vertex i ∈ l := by
  obtain ⟨a, w, hw, hwlen, hs⟩ := cycle_of_list_with_support hnd hch (hlen.symm ▸ h3) hu hv hc
  have he := hwlen.trans hlen
  clear hlen
  subst n
  exact ⟨orderOfCycle hw, fun i => hs _ (orderOfCycle_mem hw i)⟩

private lemma CycleOrder.extend_arc {n : ℕ} (C : CycleOrder G n)
    {x y : V} (hx : ∀ i : Fin n, x ≠ C.vertex i) (hy : ∀ i : Fin n, y ≠ C.vertex i)
    (hxy : G.Adj x y) {s k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (h₁ : G.Adj y (C.atIndex s)) :
    let l := x :: y :: C.arc s k
    l.length = k + 2 ∧ l.Nodup ∧ l.IsChain G.Adj ∧ l.head? = some x ∧
      l.getLast? = some (C.atIndex (s + (k - 1))) := by
  let l := C.arc s k
  have hlen : l.length = k := C.arc_length s k
  have hhead : l.head? = some (C.atIndex s) := C.arc_head s hk
  have hlast : l.getLast? = some (C.atIndex (s + (k - 1))) := C.arc_last s hk
  have hne : l ≠ [] := by intro h; simp [h] at hhead
  have avoid (z : V) (hz : ∀ i : Fin n, z ≠ C.vertex i) : z ∉ l := by
    intro hm
    obtain ⟨i, _, hi⟩ := C.arc_mem.mp hm
    exact hz ⟨(s + i) % n, Nat.mod_lt _ C.positive⟩ hi.symm
  have hnd : (x :: y :: l).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨avoid y hy, C.arc_nodup s hkn⟩⟩
    simp [hxy.ne, avoid x hx]
  have hc : (y :: l).IsChain G.Adj :=
    (C.arc_chain s k).cons (fun z hz => Option.some.inj (hhead.symm.trans hz) ▸ h₁)
  have he : (x :: y :: l).length = k + 2 := by simp [hlen]
  refine ⟨he, hnd, .cons_cons hxy hc, rfl, ?_⟩
  change (x :: y :: l).getLast? = _
  rwa [List.getLast?_cons_of_ne_nil (by simp : y :: l ≠ []), List.getLast?_cons_of_ne_nil hne]

private lemma CycleOrder.two_outside_cycle {n : ℕ} (C : CycleOrder G n)
    {x y : V} (hx : ∀ i : Fin n, x ≠ C.vertex i) (hy : ∀ i : Fin n, y ≠ C.vertex i)
    (hxy : G.Adj x y) {s k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (h₁ : G.Adj y (C.atIndex s)) (h₂ : G.Adj x (C.atIndex (s + (k - 1)))) :
    k + 2 ∈ G.cycleLengths := by
  obtain ⟨he, hnd, hch, hhead, hlast⟩ := C.extend_arc hx hy hxy hk hkn h₁
  rw [← he]
  exact cycle_of_list hnd hch (by omega) hhead hlast h₂.symm

/-- Two consecutive vertices of the cycle can be exchanged for the omitted
adjacent pair when the two boundary adjacencies are present. -/
private lemma CycleOrder.exchange_omissions {n : ℕ} (C : CycleOrder G n) (hn : 3 ≤ n)
    {x y : V} (hx : ∀ i : Fin n, x ≠ C.vertex i) (hy : ∀ i : Fin n, y ≠ C.vertex i)
    (hxy : G.Adj x y) {s : ℕ}
    (h₁ : G.Adj x (C.atIndex s)) (h₂ : G.Adj y (C.atIndex (s + 3))) :
    ∃ R : CycleOrder G n,
      (∀ i, C.atIndex (s + 1) ≠ R.vertex i) ∧ (∀ i, C.atIndex (s + 2) ≠ R.vertex i) := by
  obtain ⟨he, hnd, hch, hhead, hlast⟩ := C.extend_arc hx hy hxy
    (k := n - 2) (by omega) (by omega) h₂
  have hn' : n - 2 + 2 = n := by omega
  have hclose : G.Adj (C.atIndex (s + 3 + (n - 2 - 1))) x := by
    rw [show s + 3 + (n - 2 - 1) = s + n by omega, C.period]
    exact h₁.symm
  obtain ⟨R, hR⟩ := cycle_order_of_list (he.trans hn') hn hnd hch hhead hlast hclose
  have avoid (j : ℕ) (hj : j ≤ 1) : C.atIndex (s + 1 + j) ∉ C.arc (s + 3) (n - 2) := by
    intro h
    obtain ⟨i, hi, hh⟩ := C.arc_mem.mp h
    have same : (⟨2 + i, by omega⟩ : Fin n) = ⟨j, by omega⟩ :=
      C.window_injective (s + 1) (by
        simpa only [Fin.val_mk, show s + 1 + (2 + i) = s + 3 + i by omega] using hh)
    have hval : 2 + i = j := congrArg (fun i : Fin n => i.val) same
    omega
  have avoid' (j : ℕ) (hj : j ≤ 1) (i : Fin n) : C.atIndex (s + 1 + j) ≠ R.vertex i := by
    intro heq
    have hm : C.atIndex (s + 1 + j) ∈ x :: y :: C.arc (s + 3) (n - 2) :=
      heq.symm ▸ hR i
    rcases List.mem_cons.mp hm with hm | hm
    · exact hx ⟨_, Nat.mod_lt _ C.positive⟩ hm.symm
    rcases List.mem_cons.mp hm with hm | hm
    · exact hy ⟨_, Nat.mod_lt _ C.positive⟩ hm.symm
    exact avoid j hj hm
  exact ⟨R, fun i => by simpa only [Nat.add_zero] using avoid' 0 (by decide) i,
    fun i => by simpa only [Nat.add_assoc] using avoid' 1 (by decide) i⟩

/-- Two consecutive neighbors of an omitted vertex would insert it into the cycle. -/
private lemma CycleOrder.not_consecutive_neighbors {n : ℕ} (C : CycleOrder G n)
    (hn : 2 ≤ n) (hm : n + 1 ∉ G.cycleLengths)
    {x : V} (hx : ∀ i : Fin n, x ≠ C.vertex i) (s : ℕ) :
    ¬ (G.Adj x (C.atIndex s) ∧ G.Adj x (C.atIndex (s + 1))) := by
  intro ⟨hs, ht⟩
  apply hm
  have hlast : (s + 1) + (n - 1) = s + n := by omega
  exact C.outside_cycle hx hn le_rfl ht (by rwa [hlast, C.period])

/-- Linking the two omitted vertices across a gap of length two would
replace the middle vertex and increase the cycle length by one. -/
private lemma CycleOrder.not_cross_neighbors {n : ℕ} (C : CycleOrder G n)
    (hn : 2 ≤ n) (hm : n + 1 ∉ G.cycleLengths) {x y : V} (hxy : G.Adj x y)
    (hx : ∀ i : Fin n, x ≠ C.vertex i) (hy : ∀ i : Fin n, y ≠ C.vertex i) (s : ℕ) :
    ¬ (G.Adj x (C.atIndex s) ∧ G.Adj y (C.atIndex (s + 2))) := by
  intro ⟨hs, ht⟩
  apply hm
  have hlast : (s + 2) + (n - 1 - 1) = s + n := by omega
  have hcycle := C.two_outside_cycle hx hy hxy (k := n - 1) (by omega) (by omega)
    ht (by rwa [hlast, C.period])
  rwa [show n - 1 + 2 = n + 1 by omega] at hcycle

private noncomputable def slots (m : ℕ) (p : ℕ → Prop) : Finset (Fin m) := by
  classical
  exact univ.filter fun i => p i

private lemma mem_slots {m : ℕ} {p : ℕ → Prop} {i : Fin m} :
    i ∈ slots m p ↔ p i := by
  classical
  simp [slots]

private lemma slots_shift {m : ℕ} (hm : 0 < m) (p : ℕ → Prop)
    (hp : ∀ ⦃i j⦄, i ≡ j [MOD m] → (p i ↔ p j)) (s : ℕ) :
    (slots m (fun i => p (s + i))).card = (slots m p).card := by
  classical
  let rot (i : Fin m) : Fin m := ⟨(s + i) % m, Nat.mod_lt _ hm⟩
  have hi : Function.Injective rot := by
    intro i j h
    have he := Nat.ModEq.add_left_cancel' s
      (show s + ↑i ≡ s + ↑j [MOD m] from congrArg Fin.val h)
    exact Fin.ext (by simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using he)
  apply Finset.card_bij (fun i _ => rot i)
  · intro i h
    exact mem_slots.mpr ((hp (Nat.mod_modEq _ _)).mpr (mem_slots.mp h))
  · intro _ _ _ _ h
    exact hi h
  · intro j hj
    obtain ⟨i, rfl⟩ := Finite.surjective_of_injective hi j
    exact ⟨i, mem_slots.mpr ((hp (Nat.mod_modEq _ _)).mp (mem_slots.mp hj)), rfl⟩

private lemma slots_complement {m : ℕ} (p : ℕ → Prop) :
    (slots m (fun i => ¬ p i)).card + (slots m p).card = m := by
  classical
  have hh : (slots m (fun i => ¬ p i)) ∪ slots m p = univ := by
    ext i
    simp only [mem_union, mem_slots, mem_univ, iff_true]
    exact (em _).symm
  have hd : Disjoint (slots m (fun i => ¬ p i)) (slots m p) :=
    Finset.disjoint_left.mpr fun i hi hj => (mem_slots (p := fun j => ¬ p j)).mp hi (mem_slots.mp hj)
  rw [← card_union_of_disjoint hd, hh, card_univ, Fintype.card_fin]

private lemma slots_disjoint {m : ℕ} {p q : ℕ → Prop} (hpq : ∀ i, ¬ (p i ∧ q i)) :
    (slots m p).card + (slots m q).card = (slots m (fun i => p i ∨ q i)).card := by
  classical
  have hh : slots m p ∪ slots m q = slots m (fun i => p i ∨ q i) := by
    ext i
    simp [mem_slots]
  rw [← hh, card_union_of_disjoint]
  exact disjoint_left.mpr fun i hi hj => hpq i ⟨mem_slots.mp hi, mem_slots.mp hj⟩

private lemma slots_mk {m : ℕ} {p : ℕ → Prop} {i : ℕ} (hi : i < m) :
    (⟨i, hi⟩ : Fin m) ∈ slots m p ↔ p i :=
  mem_slots

private lemma slots_small {m : ℕ} {p : ℕ → Prop} {i j : ℕ}
    (hc : (slots m p).card ≤ 1) (hi : i < m) (hj : j < m) (hp : p i) (hq : p j) : i = j :=
  Fin.ext_iff.mp (Finset.card_le_one.mp hc _ (slots_mk hi |>.mpr hp) _ (slots_mk hj |>.mpr hq))

private lemma CycleOrder.outside_cover [Fintype V] [DecidableEq V] {m : ℕ} (C : CycleOrder G m)
    (hn : Fintype.card V = m + 2) {x y : V}
    (hx : ∀ i, x ≠ C.vertex i) (hy : ∀ i, y ≠ C.vertex i) (hxy : x ≠ y) :
    insert x (insert y ((univ : Finset (Fin m)).map C.vertex)) = univ := by
  classical
  let S := (univ : Finset (Fin m)).map C.vertex
  have hout (z : V) (hz : ∀ i, z ≠ C.vertex i) : z ∉ S := by
    intro h
    obtain ⟨i, _, hi⟩ := mem_map.mp h
    exact hz i hi.symm
  change insert x (insert y S) = univ
  apply eq_of_subset_of_card_le (subset_univ _)
  rw [card_insert_of_notMem (by simp [hxy, hout x hx]),
    card_insert_of_notMem (hout y hy), card_map, card_univ, card_univ, Fintype.card_fin, hn]

private lemma CycleOrder.outside_cases [Fintype V] {m : ℕ} (C : CycleOrder G m)
    (hn : Fintype.card V = m + 2) {x y : V} (hx : ∀ i, x ≠ C.vertex i)
    (hy : ∀ i, y ≠ C.vertex i) (hxy : x ≠ y) (v : V) :
    v = x ∨ v = y ∨ ∃ i : Fin m, v = C.atIndex i := by
  classical
  have h := (C.outside_cover hn hx hy hxy).symm ▸ (mem_univ v)
  rcases mem_insert.mp h with he | he
  · exact Or.inl he
  rcases mem_insert.mp he with he | he
  · exact Or.inr (Or.inl he)
  obtain ⟨i, _, rfl⟩ := mem_map.mp he
  exact Or.inr (Or.inr ⟨i, (C.atIndex_fin i).symm⟩)

private lemma CycleOrder.outside_neighbor_count [Fintype V] [DecidableRel G.Adj]
    {m : ℕ} (C : CycleOrder G m) (hn : Fintype.card V = m + 2)
    {x y : V} (hx : ∀ i, x ≠ C.vertex i) (hy : ∀ i, y ≠ C.vertex i) (hxy : G.Adj x y) :
    (slots m (fun i => G.Adj x (C.atIndex i))).card + 1 = G.degree x := by
  classical
  have hcover := C.outside_cover hn hx hy hxy.ne
  let A := slots m (fun i => G.Adj x (C.atIndex i))
  have hA : insert y (A.map C.vertex) = G.neighborFinset x := by
    ext z
    constructor
    · intro hz
      apply (G.mem_neighborFinset x z).mpr
      rcases mem_insert.mp hz with rfl | hz
      · exact hxy
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hz
      exact C.atIndex_fin i ▸ mem_slots.mp hi
    · intro hz
      have ha := (G.mem_neighborFinset x z).mp hz
      have hall := hcover.symm ▸ (mem_univ z)
      rcases mem_insert.mp ((mem_insert.mp hall).resolve_left ha.ne.symm) with rfl | hz'
      · exact mem_insert_self _ _
      obtain ⟨i, _, rfl⟩ := mem_map.mp hz'
      exact mem_insert_of_mem (mem_map.mpr ⟨i, mem_slots.mpr (C.atIndex_fin i ▸ ha), rfl⟩)
  have hyA : y ∉ A.map C.vertex := by
    intro h
    obtain ⟨i, _, rfl⟩ := mem_map.mp h
    exact hy i rfl
  change A.card + 1 = _
  rw [← card_map (s := A) C.vertex, ← card_insert_of_notMem hyA, hA]
  rfl


private lemma slots_gap_card {m : ℕ} (hm : 0 < m) {p : ℕ → Prop}
    (hp : ∀ ⦃i j⦄, i ≡ j [MOD m] → (p i ↔ p j))
    (hseq : ∀ i, ¬ (p i ∧ p (i + 1))) (s : ℕ) :
    (slots m (fun i => ¬ p (s + i) ∧ ¬ p (s + i + 1))).card + 2 * (slots m p).card = m := by
  classical
  have he := slots_complement (m := m) (fun i => p (s + i) ∨ p (s + i + 1))
  have hc := slots_disjoint (m := m) (fun i => hseq (s + i))
  have hs := slots_shift hm p hp s
  have ht := slots_shift hm p hp (s + 1)
  simp only [not_or] at he
  simp only [show ∀ i : ℕ, s + i + 1 = (s + 1) + i by omega] at he hc ⊢
  omega

/-- Two almost saturated sets of neighbors obey the same parity pattern
as the two sides of an even cycle. -/
private lemma omitted_neighbor_pattern {m : ℕ} (hm : 7 ≤ m) {p q : ℕ → Prop}
    (hp : ∀ ⦃i j⦄, i ≡ j [MOD m] → (p i ↔ p j))
    (hq : ∀ ⦃i j⦄, i ≡ j [MOD m] → (q i ↔ q j))
    (hpp : ∀ i, ¬ (p i ∧ p (i + 1))) (hqq : ∀ i, ¬ (q i ∧ q (i + 1)))
    (hpq : ∀ i, ¬ (p i ∧ q (i + 2))) (hqp : ∀ i, ¬ (q i ∧ p (i + 2)))
    (hlarge : m - 1 ≤ (slots m p).card + (slots m q).card) :
    2 * (slots m p).card = m ∨ 2 * (slots m q).card = m := by
  classical
  have ha := slots_gap_card (by omega) hp hpp 0
  have hb := slots_gap_card (by omega) hq hqq 0
  by_contra! h
  have hpone (s : ℕ) :
      (slots m (fun i => ¬ p (s + i) ∧ ¬ p (s + i + 1))).card = 1 := by
    have := slots_gap_card (by omega) hp hpp s
    omega
  obtain ⟨i, hi⟩ := card_pos.mp (by rw [hpone 0]; decide)
  have he : ¬ p i ∧ ¬ p ((i : ℕ) + 1) := by
    simpa only [zero_add] using (mem_slots.mp hi)
  let s := (i : ℕ) + (m - 3)
  have hperiod (j : ℕ) : p (j + m) ↔ p j :=
    hp (Nat.add_modulus_modEq_iff.mpr Nat.ModEq.rfl)
  have hg₃ : ¬ p (s + 3) := by
    rw [show s + 3 = i.val + m by dsimp [s]; omega, hperiod]
    exact he.1
  have hg₄ : ¬ p (s + 4) := by
    rw [show s + 4 = i.val + 1 + m by dsimp [s]; omega, hperiod]
    exact he.2
  have unique_gap (j : ℕ) (hj : j + 1 < m) (hj₃ : j ≠ 3) :
      p (s + j) ∨ p (s + (j + 1)) := by
    by_contra! hgap
    apply hj₃
    exact slots_small (p := fun i => ¬ p (s + i) ∧ ¬ p (s + i + 1)) (by rw [hpone s]) (by omega) (by omega)
      ⟨hgap.1, by simpa only [Nat.add_assoc] using hgap.2⟩
      ⟨hg₃, by simpa only [Nat.add_assoc] using hg₄⟩
  have h₂ : p (s + 2) := (unique_gap 2 (by omega) (by decide)).resolve_right hg₃
  have h₅ : p (s + 5) := (unique_gap 4 (by omega) (by decide)).resolve_left hg₄
  have hn₁ : ¬ p (s + 1) := fun h => hpp (s + 1) ⟨h, by simpa only [Nat.add_assoc] using h₂⟩
  have h₀ : p (s + 0) := (unique_gap 0 (by omega) (by decide)).resolve_right hn₁
  have hn₆ : ¬ p (s + 6) := fun h => hpp (s + 5) ⟨h₅, by simpa only [Nat.add_assoc] using h⟩
  let P (j : ℕ) := p (s + j + 2)
  let Q (j : ℕ) := q (s + j)
  have hc := slots_disjoint (m := m) (fun j => fun hj : P j ∧ Q j => hqp (s + j) ⟨hj.2, hj.1⟩)
  have hmiss := slots_complement (m := m) (fun j => P j ∨ Q j)
  have hP : (slots m P).card = (slots m p).card := by
    simpa only [P, show ∀ j : ℕ, s + j + 2 = (s + 2) + j by omega] using
      slots_shift (by omega) p hp (s + 2)
  have hQ : (slots m Q).card = (slots m q).card := slots_shift (by omega) q hq s
  have htwo : 2 = 4 := slots_small (m := m) (p := fun j => ¬ (P j ∨ Q j)) (by omega)
    (by omega) (by omega)
    (by
      push Not
      exact ⟨by simpa only [P, Nat.add_assoc] using hg₄,
        fun h => hpq s ⟨by simpa only [Nat.add_zero] using h₀, h⟩⟩)
    (by
      push Not
      exact ⟨by simpa only [P, Nat.add_assoc] using hn₆,
        fun h => hpq (s + 2) ⟨h₂, by simpa only [Q, Nat.add_assoc] using h⟩⟩)
  omega

private lemma alternating_neighbors {m : ℕ} (hm : 0 < m) {p q : ℕ → Prop}
    (hp : ∀ ⦃i j⦄, i ≡ j [MOD m] → (p i ↔ p j))
    (hpp : ∀ i, ¬ (p i ∧ p (i + 1))) (hqp : ∀ i, ¬ (q i ∧ p (i + 2)))
    (hlarge : m - 1 ≤ (slots m p).card + (slots m q).card)
    (hfull : 2 * (slots m p).card = m) :
    (∀ i, p (i + 1) ↔ ¬ p i) ∧ (∀ i, q i → ¬ p i) ∧
      (slots m (fun i => ¬ p i ∧ ¬ q i)).card ≤ 1 := by
  classical
  have toggle (i : ℕ) : p (i + 1) ↔ ¬ p i := by
    refine ⟨fun h h' => hpp i ⟨h', h⟩, fun h => ?_⟩
    by_contra h'
    have hcard := slots_gap_card hm hp hpp i
    have hmem : (⟨0, hm⟩ : Fin m) ∈ slots m (fun j => ¬ p (i + j) ∧ ¬ p (i + j + 1)) := by
      exact mem_slots.mpr (by simpa only [Fin.val_mk, Nat.add_zero] using And.intro h h')
    have := card_pos.mpr ⟨_, hmem⟩
    omega
  have disj (i : ℕ) (hq : q i) (hp : p i) : False :=
    hqp i ⟨hq, (toggle (i + 1)).mpr (fun h => (toggle i).mp h hp)⟩
  have hc := slots_disjoint (m := m) (fun i => not_and.mpr (fun hi hj => disj i hj hi))
  have hmiss := slots_complement (m := m) (fun i => p i ∨ q i)
  simp only [not_or] at hmiss
  exact ⟨toggle, disj, by omega⟩


private lemma CycleOrder.arcs_disjoint {m : ℕ} (C : CycleOrder G m)
    {s t k l : ℕ} (hst : s + k ≤ t) (hspan : t + l ≤ s + m) :
    (C.arc s k).Disjoint (C.arc t l) := by
  intro v hv₁ hv₂
  obtain ⟨i, hi, he⟩ := C.arc_mem.mp hv₁
  obtain ⟨j, hj, hf⟩ := C.arc_mem.mp hv₂
  have heq : (⟨i, by omega⟩ : Fin m) = ⟨t + j - s, by omega⟩ := by
    apply C.window_injective s
    simpa only [Fin.val_mk, show s + (t + j - s) = t + j by omega] using he.trans hf.symm
  have := congrArg Fin.val heq
  change i = t + j - s at this
  omega

private lemma CycleOrder.outside_arc {m : ℕ} (C : CycleOrder G m) {z : V}
    (hz : ∀ i, z ≠ C.vertex i) (s k : ℕ) : z ∉ C.arc s k := by
  intro h
  obtain ⟨i, _, hi⟩ := C.arc_mem.mp h
  exact hz ⟨(s + i) % m, Nat.mod_lt _ C.positive⟩ hi.symm

private lemma outside_list_cycle {z u v : V} {p : List V} (hnd : p.Nodup) (hz : z ∉ p)
    (hlen : 2 ≤ p.length) (hch : p.IsChain G.Adj)
    (hu : p.head? = some u) (hv : p.getLast? = some v) (hzu : G.Adj z u) (hzv : G.Adj z v) :
    p.length + 1 ∈ G.cycleLengths := by
  have hpne : p ≠ [] := by intro hf; simp [hf] at hlen
  have hchain : (z :: p).IsChain G.Adj :=
    hch.cons (fun w hw => Option.some.inj (hu.symm.trans hw) ▸ hzu)
  change (z :: p).length ∈ G.cycleLengths
  exact cycle_of_list (List.nodup_cons.mpr ⟨hz, hnd⟩) hchain
    (by simp only [List.length_cons]; omega) rfl
    (by simpa only [List.getLast?_cons_of_ne_nil hpne] using hv) hzv.symm

/-- A chord and a common neighbor of the two successors produce a cycle
using all vertices of the order and that outside neighbor. -/
private lemma CycleOrder.cycle_via_successors {m : ℕ} (C : CycleOrder G m) (hm : 2 ≤ m)
    {z : V} (hz : ∀ i, z ≠ C.vertex i) {s d : ℕ} (hd : 0 < d) (hdm : d < m)
    (hc : G.Adj (C.atIndex s) (C.atIndex (s + d)))
    (ha : G.Adj z (C.atIndex (s + 1))) (hb : G.Adj z (C.atIndex (s + d + 1))) :
    m + 1 ∈ G.cycleLengths := by
  let p := C.arc (s + 1) d
  let q := C.arc (s + d + 1) (m - d)
  have hp₁ : p.head? = some (C.atIndex (s + 1)) := C.arc_head _ hd
  have hp₂ : p.getLast? = some (C.atIndex (s + d)) := by
    simpa only [show s + 1 + (d - 1) = s + d by omega] using C.arc_last (s + 1) hd
  have hq₁ : q.head? = some (C.atIndex (s + d + 1)) := C.arc_head _ (by omega)
  have hq₂ : q.getLast? = some (C.atIndex s) := by
    simpa only [show s + d + 1 + (m - d - 1) = s + m by omega, C.period] using
      C.arc_last (s + d + 1) (by omega : 0 < m - d)
  have hpne : p ≠ [] := by intro h; simp [h] at hp₁
  have hqne : q.reverse ≠ [] := by
    have h : q.reverse.getLast? = some (C.atIndex (s + d + 1)) := by simpa using hq₁
    intro he
    simp [he] at h
  have hlen : (p ++ q.reverse).length = m := by
    simp only [List.length_append, List.length_reverse, p, q, C.arc_length]
    omega
  have hdis : p.Disjoint q := C.arcs_disjoint (by omega) (by omega)
  have hnd : (p ++ q.reverse).Nodup := List.nodup_append.mpr
    ⟨C.arc_nodup _ hdm.le, List.nodup_reverse.mpr (C.arc_nodup _ (by omega)),
      fun _ h₁ _ h₂ he => hdis h₁ (he.symm ▸ List.mem_reverse.mp h₂)⟩
  have hch : (p ++ q.reverse).IsChain G.Adj := chain_append (C.arc_chain _ _)
    (chain_reverse (C.arc_chain _ _)) hp₂ (by simpa using hq₂) hc.symm
  rw [← hlen]
  exact outside_list_cycle hnd (by simp [p, q, C.outside_arc hz]) (hlen.symm ▸ hm) hch
    (by rwa [List.head?_append_of_ne_nil _ hpne])
    (by simpa [List.getLast?_append_of_ne_nil _ hqne] using hq₁) ha hb

private lemma CycleOrder.cycle_via_predecessors {m : ℕ} (C : CycleOrder G m) (hm : 2 ≤ m)
    {z : V} (hz : ∀ i, z ≠ C.vertex i) {s d : ℕ} (hd : 0 < d) (hdm : d < m)
    (hc : G.Adj (C.atIndex s) (C.atIndex (s + d)))
    (ha : G.Adj z (C.atIndex (s + (d - 1))))
    (hb : G.Adj z (C.atIndex (s + (m - 1)))) :
    m + 1 ∈ G.cycleLengths := by
  let p := C.arc s d
  let q := C.arc (s + d) (m - d)
  have hp₁ : p.head? = some (C.atIndex s) := C.arc_head _ hd
  have hp₂ : p.getLast? = some (C.atIndex (s + (d - 1))) := C.arc_last s hd
  have hq₁ : q.head? = some (C.atIndex (s + d)) := C.arc_head _ (by omega)
  have hq₂ : q.getLast? = some (C.atIndex (s + (m - 1))) := by
    simpa only [show s + d + (m - d - 1) = s + (m - 1) by omega] using
      C.arc_last (s + d) (by omega : 0 < m - d)
  have hpne : p.reverse ≠ [] := by
    have h : p.reverse.head? = some (C.atIndex (s + (d - 1))) := by simpa using hp₂
    intro he
    simp [he] at h
  have hqne : q ≠ [] := by intro h; simp [h] at hq₁
  have hlen : (p.reverse ++ q).length = m := by
    simp only [List.length_append, List.length_reverse, p, q, C.arc_length]
    omega
  have hdis : p.Disjoint q := C.arcs_disjoint (by omega) (by omega)
  have hnd : (p.reverse ++ q).Nodup := List.nodup_append.mpr
    ⟨List.nodup_reverse.mpr (C.arc_nodup _ hdm.le), C.arc_nodup _ (by omega),
      fun _ h₁ _ h₂ he => hdis (List.mem_reverse.mp h₁) (he.symm ▸ h₂)⟩
  have hch : (p.reverse ++ q).IsChain G.Adj := chain_append (chain_reverse (C.arc_chain _ _))
    (C.arc_chain _ _) (by simpa using hp₁) hq₁ hc
  rw [← hlen]
  exact outside_list_cycle hnd (by simp [p, q, C.outside_arc hz]) (hlen.symm ▸ hm) hch
    (by simpa [List.head?_append_of_ne_nil _ hpne] using hp₂)
    (by rwa [List.getLast?_append_of_ne_nil _ hqne]) ha hb

/-- Use a chord to bypass one vertex and insert the omitted pair at a
separate edge of the cycle. -/
private lemma CycleOrder.cycle_via_inserting_pair {m : ℕ} (C : CycleOrder G m)
    {x y : V} (hx : ∀ i, x ≠ C.vertex i) (hy : ∀ i, y ≠ C.vertex i) (hxy : G.Adj x y)
    {s r : ℕ} (hr : 2 ≤ r) (hrm : r < m)
    (hc : G.Adj (C.atIndex s) (C.atIndex (s + 2)))
    (ha : G.Adj x (C.atIndex (s + r))) (hb : G.Adj y (C.atIndex (s + r + 1))) :
    m + 1 ∈ G.cycleLengths := by
  let p := C.arc (s + r + 1) (m - r)
  let q := C.arc (s + 2) (r - 1)
  obtain ⟨he, hnd, hch, hhead, hlast⟩ := C.extend_arc hx hy hxy
    (k := m - r) (by omega) (by omega) hb
  have hp₂ : (x :: y :: p).getLast? = some (C.atIndex s) := by
    simpa only [p, show s + r + 1 + (m - r - 1) = s + m by omega, C.period] using hlast
  have hq₁ : q.head? = some (C.atIndex (s + 2)) := C.arc_head _ (by omega)
  have hq₂ : q.getLast? = some (C.atIndex (s + r)) := by
    simpa only [show s + 2 + (r - 1 - 1) = s + r by omega] using
      C.arc_last (s + 2) (by omega : 0 < r - 1)
  have hqne : q ≠ [] := by intro h; simp [h] at hq₁
  have hdis : q.Disjoint p := C.arcs_disjoint (by omega) (by omega)
  have disjoint : (x :: y :: p).Disjoint q := by
    intro v hv hq
    rcases List.mem_cons.mp hv with rfl | hv
    · exact C.outside_arc hx _ _ hq
    rcases List.mem_cons.mp hv with rfl | hv
    · exact C.outside_arc hy _ _ hq
    exact hdis hq hv
  have hlen : ((x :: y :: p) ++ q).length = m + 1 := by
    rw [List.length_append, show (x :: y :: p).length = m - r + 2 from he,
      show q.length = r - 1 from C.arc_length _ _]
    omega
  rw [← hlen]
  exact cycle_of_list (List.nodup_append.mpr ⟨hnd, C.arc_nodup _ (by omega), fun _ hv _ hq h => disjoint hv (h.symm ▸ hq)⟩)
    (chain_append hch (C.arc_chain _ _) hp₂ hq₁ hc) (by omega)
    (by simp) (by rwa [List.getLast?_append_of_ne_nil _ hqne]) ha.symm


/-- Close two disjoint paths using a chord and an adjacent pair outside the paths. -/
private lemma cycle_with_two_paths {x y u v w z : V} {p q : List V}
    (hxy : G.Adj x y) (hx : x ∉ p ++ q) (hy : y ∉ p ++ q)
    (hnd : (p ++ q).Nodup) (hp : p.IsChain G.Adj) (hq : q.IsChain G.Adj)
    (hpu : p.head? = some u) (hpv : p.getLast? = some v)
    (hqw : q.head? = some w) (hqz : q.getLast? = some z)
    (hyu : G.Adj y u) (hvw : G.Adj v w) (hzx : G.Adj z x)
    (hlen : 1 ≤ (p ++ q).length) : (p ++ q).length + 2 ∈ G.cycleLengths := by
  have hpne : p ≠ [] := by intro h; simp [h] at hpu
  have hqne : q ≠ [] := by intro h; simp [h] at hqz
  have huv : (p ++ q).head? = some u := by rwa [List.head?_append_of_ne_nil _ hpne]
  have hlast : (p ++ q).getLast? = some z := by rwa [List.getLast?_append_of_ne_nil _ hqne]
  have hchain := (chain_append hp hq hpv hqw hvw).cons
    (fun t ht => Option.some.inj (huv.symm.trans ht) ▸ hyu)
  have he : (x :: y :: (p ++ q)).length = (p ++ q).length + 2 := by simp
  rw [← he]
  have hne : p ++ q ≠ [] := List.append_ne_nil_of_left_ne_nil hpne q
  have hz : (x :: y :: (p ++ q)).getLast? = some z := by
    rw [List.getLast?_cons_of_ne_nil (by simp : y :: (p ++ q) ≠ []),
      List.getLast?_cons_of_ne_nil hne]
    exact hlast
  exact cycle_of_list (by simp [List.nodup_cons, hxy.ne, hx, hy, hnd])
    (.cons_cons hxy hchain) (by omega) rfl hz hzx

/-- Use the chord as one junction and join the two forward endpoints through the
omitted pair, bypassing one vertex at the other junction. -/
private lemma CycleOrder.cycle_via_forward_pair {m : ℕ} (C : CycleOrder G m)
    {a b : V} (ha : ∀ i, a ≠ C.vertex i) (hb : ∀ i, b ≠ C.vertex i) (hab : G.Adj a b)
    {s d δ ε : ℕ} (hδε : δ + ε = 1) (hd : δ < d) (hdm : d + ε < m)
    (hc : G.Adj (C.atIndex s) (C.atIndex (s + d)))
    (h₁ : G.Adj a (C.atIndex (s + 1 + δ)))
    (h₂ : G.Adj b (C.atIndex (s + d + 1 + ε))) :
    m + 1 ∈ G.cycleLengths := by
  let p := C.arc (s + 1 + δ) (d - δ)
  let q := C.arc (s + d + 1 + ε) (m - d - ε)
  have hdis : p.Disjoint q := C.arcs_disjoint (by omega) (by omega)
  have hplen : p.length = d - δ := C.arc_length _ _
  have hqlen : q.length = m - d - ε := C.arc_length _ _
  have hlen : (p ++ q.reverse).length + 2 = m + 1 := by
    simp only [List.length_append, List.length_reverse, hplen, hqlen]
    omega
  have hp₁ : p.head? = some (C.atIndex (s + 1 + δ)) := C.arc_head _ (by omega)
  have hp₂ : p.getLast? = some (C.atIndex (s + d)) := by
    simpa only [show s + 1 + δ + (d - δ - 1) = s + d by omega] using
      C.arc_last (s + 1 + δ) (by omega : 0 < d - δ)
  have hq₁ : q.head? = some (C.atIndex (s + d + 1 + ε)) := C.arc_head _ (by omega)
  have hq₂ : q.getLast? = some (C.atIndex s) := by
    simpa only [show s + d + 1 + ε + (m - d - ε - 1) = s + m by omega, C.period] using
      C.arc_last (s + d + 1 + ε) (by omega : 0 < m - d - ε)
  rw [← hlen]
  apply cycle_with_two_paths hab.symm (p := p) (q := q.reverse)
    (by simp [p, q, C.outside_arc hb]) (by simp [p, q, C.outside_arc ha])
    (List.nodup_append.mpr ⟨C.arc_nodup _ (by omega),
      List.nodup_reverse.mpr (C.arc_nodup _ (by omega)),
      fun _ h _ h' he => hdis h (he.symm ▸ List.mem_reverse.mp h')⟩)
    (C.arc_chain _ _) (chain_reverse (C.arc_chain _ _))
    hp₁ hp₂ (by simpa using hq₂) (by simpa using hq₁) h₁ hc.symm h₂.symm
  omega

/-- The predecessor version of the chord construction uses the same two paths
with their ends reversed. -/
private lemma CycleOrder.cycle_via_backward_pair {m : ℕ} (C : CycleOrder G m)
    {a b : V} (ha : ∀ i, a ≠ C.vertex i) (hb : ∀ i, b ≠ C.vertex i) (hab : G.Adj a b)
    {s d δ ε : ℕ} (hδε : δ + ε = 1) (hd : δ < d) (hdm : d + ε < m)
    (hc : G.Adj (C.atIndex s) (C.atIndex (s + d)))
    (h₁ : G.Adj a (C.atIndex (s + (d - δ - 1))))
    (h₂ : G.Adj b (C.atIndex (s + (m - ε - 1)))) :
    m + 1 ∈ G.cycleLengths := by
  let p := C.arc s (d - δ)
  let q := C.arc (s + d) (m - d - ε)
  have hdis : p.Disjoint q := C.arcs_disjoint (by omega) (by omega)
  have hplen : p.length = d - δ := C.arc_length _ _
  have hqlen : q.length = m - d - ε := C.arc_length _ _
  have hlen : (p.reverse ++ q).length + 2 = m + 1 := by
    simp only [List.length_append, List.length_reverse, hplen, hqlen]
    omega
  have hp₁ : p.head? = some (C.atIndex s) := C.arc_head _ (by omega)
  have hp₂ : p.getLast? = some (C.atIndex (s + (d - δ - 1))) := C.arc_last _ (by omega)
  have hq₁ : q.head? = some (C.atIndex (s + d)) := C.arc_head _ (by omega)
  have hq₂ : q.getLast? = some (C.atIndex (s + (m - ε - 1))) := by
    simpa only [show s + d + (m - d - ε - 1) = s + (m - ε - 1) by omega] using
      C.arc_last (s + d) (by omega : 0 < m - d - ε)
  rw [← hlen]
  apply cycle_with_two_paths hab.symm (p := p.reverse) (q := q)
    (by simp [p, q, C.outside_arc hb]) (by simp [p, q, C.outside_arc ha])
    (List.nodup_append.mpr ⟨List.nodup_reverse.mpr (C.arc_nodup _ (by omega)),
      C.arc_nodup _ (by omega), fun _ h _ h' he => hdis (List.mem_reverse.mp h) (he.symm ▸ h')⟩)
    (chain_reverse (C.arc_chain _ _)) (C.arc_chain _ _)
    (by simpa using hp₂) (by simpa using hp₁) hq₁ hq₂ h₁ hc h₂.symm
  omega

set_option maxHeartbeats 800000 in
private lemma CycleOrder.coloring_of_omissions [Fintype V] [DecidableRel G.Adj]
    {m : ℕ} (C : CycleOrder G m) (hm : 7 ≤ m) (hn : Fintype.card V = m + 2)
    {a b : V} (ha : ∀ i, a ≠ C.vertex i) (hb : ∀ i, b ≠ C.vertex i) (hab : G.Adj a b)
    (hmiss : m + 1 ∉ G.cycleLengths)
    (hlarge : m - 1 ≤ (slots m (fun i => G.Adj a (C.atIndex i))).card +
      (slots m (fun i => G.Adj b (C.atIndex i))).card)
    (hfull : 2 * (slots m (fun i => G.Adj a (C.atIndex i))).card = m) :
    3 ∉ G.cycleLengths := by
  classical
  let p (i : ℕ) := G.Adj a (C.atIndex i)
  let q (i : ℕ) := G.Adj b (C.atIndex i)
  have hp {i j : ℕ} (h : i ≡ j [MOD m]) : p i ↔ p j := by simp only [p, C.atIndex_congr h]
  have hq {i j : ℕ} (h : i ≡ j [MOD m]) : q i ↔ q j := by simp only [q, C.atIndex_congr h]
  obtain ⟨alt, qside, hone⟩ :=
    alternating_neighbors (p := p) (q := q) C.positive (fun _ _ h => hp h) (C.not_consecutive_neighbors (by omega) hmiss ha)
      (C.not_cross_neighbors (by omega) hmiss hab.symm hb ha) hlarge hfull
  have pstep (i : ℕ) : p (i + 2) ↔ p i := by
    rw [show i + 2 = (i + 1) + 1 by omega, alt, alt, not_not]
  have pred (i d : ℕ) (hd : 0 < d) : p (i + (d - 1)) ↔ ¬ p (i + d) := by
    have h := alt (i + (d - 1))
    rw [show i + (d - 1) + 1 = i + d by omega] at h
    tauto
  have gap (s i j : ℕ) (hi : i < m) (hj : j < m)
      (h₁ : ¬ p (s + i) ∧ ¬ q (s + i)) (h₂ : ¬ p (s + j) ∧ ¬ q (s + j)) : i = j := by
    apply slots_small (p := fun k => ¬ p (s + k) ∧ ¬ q (s + k)) _ hi hj h₁ h₂
    exact (slots_shift C.positive (fun i => ¬ p i ∧ ¬ q i) (fun _ _ h => by rw [hp h, hq h]) s).trans_le hone
  have no_shortcut (s : ℕ) (hc : G.Adj (C.atIndex s) (C.atIndex (s + 2))) : False := by
    have insert_right (r : ℕ) (hr : 2 ≤ r) (hrm : r < m) (hp : p (s + r)) :
        ¬ q (s + r + 1) :=
      fun hq => hmiss (C.cycle_via_inserting_pair ha hb hab hr hrm hc hp hq)
    have insert_left (r : ℕ) (hr : 2 ≤ r) (hrm : r < m) (hp : p (s + r + 1)) :
        ¬ q (s + r) :=
      fun hq => hmiss (C.cycle_via_inserting_pair hb ha hab.symm hr hrm hc hq hp)
    have he : p (s + 4) ↔ p (s + 2) := by simpa only [Nat.add_assoc] using pstep (s + 2)
    by_cases h : p (s + 2)
    · have h' := he.mpr h
      have hh := gap s 3 5 (by omega) (by omega)
        ⟨by simpa only [Nat.add_assoc] using (fun ht => (alt (s + 2)).mp ht h),
          by simpa only [Nat.add_assoc] using insert_right 2 (by decide) (by omega) h⟩
        ⟨by simpa only [Nat.add_assoc] using (fun ht => (alt (s + 4)).mp ht h'),
          by simpa only [Nat.add_assoc] using insert_right 4 (by decide) (by omega) h'⟩
      omega
    · have h' : ¬ p (s + 4) := he.not.mpr h
      have hh := gap s 2 4 (by omega) (by omega)
        ⟨h, insert_left 2 (by decide) (by omega) ((alt (s + 2)).mpr h)⟩
        ⟨h', insert_left 4 (by decide) (by omega) ((alt (s + 4)).mpr h')⟩
      omega
  have cross (s d : ℕ) (hd : 0 < d) (hdm : d < m)
      (hc : G.Adj (C.atIndex s) (C.atIndex (s + d))) : ¬ (p s ↔ p (s + d)) := by
    intro he
    by_cases hs : p s
    · have ht := he.mp hs
      have hd₁ : 2 ≤ d := by
        by_contra! h
        have h' : d = 1 := by omega
        exact (alt s).mp (h' ▸ ht) hs
      have hend : p (s + m) ↔ p s :=
        hp (Nat.add_modulus_modEq_iff.mpr Nat.ModEq.rfl)
      have hd₂ : d + 2 ≤ m := by
        by_contra! h
        have h' : d = m - 1 := by omega
        have hn : ¬ p (s + d + 1) := fun h => (alt (s + d)).mp h ht
        rw [show s + d + 1 = s + m by omega] at hn
        exact hn (hend.mpr hs)
      have hforward : ¬ q (s + 1) ∨ ¬ q (s + (d + 1)) := by
        by_contra! h
        exact hmiss (C.cycle_via_successors (by omega) hb hd hdm hc h.1
          (by simpa only [Nat.add_assoc] using h.2))
      have hback : ¬ q (s + (d - 1)) ∨ ¬ q (s + (m - 1)) := by
        by_contra! h
        exact hmiss (C.cycle_via_predecessors (by omega) hb hd hdm hc h.1 h.2)
      have hs₁ : ¬ p (s + 1) := fun h => (alt s).mp h hs
      have ht₁ : ¬ p (s + (d + 1)) := by
        intro h
        exact (alt (s + d)).mp (by simpa only [Nat.add_assoc] using h) ht
      have hs₂ : ¬ p (s + (m - 1)) := fun h => (pred s m (by omega)).mp h (hend.mpr hs)
      have ht₂ : ¬ p (s + (d - 1)) := fun h => (pred s d hd).mp h ht
      have hd₃ : d ≠ 2 := fun h => no_shortcut s (by simpa only [h] using hc)
      have hd₄ : d + 2 ≠ m := fun h => no_shortcut (s + d) (by
        rw [Nat.add_assoc, h, C.period]
        exact hc.symm)
      rcases hforward with hf | hf <;> rcases hback with hk | hk
      · have := gap s 1 (d - 1) (by omega) (by omega) ⟨hs₁, hf⟩ ⟨ht₂, hk⟩
        omega
      · have := gap s 1 (m - 1) (by omega) (by omega) ⟨hs₁, hf⟩ ⟨hs₂, hk⟩
        omega
      · have := gap s (d + 1) (d - 1) (by omega) (by omega) ⟨ht₁, hf⟩ ⟨ht₂, hk⟩
        omega
      · have := gap s (d + 1) (m - 1) (by omega) (by omega) ⟨ht₁, hf⟩ ⟨hs₂, hk⟩
        omega
    · exact hmiss (C.cycle_via_successors (by omega) ha hd hdm hc
        ((alt s).mpr hs) ((alt (s + d)).mpr (fun ht => hs (he.mpr ht))))
  let color (v : V) := v = b ∨ ∃ i : Fin m, v = C.atIndex i ∧ p i
  have on_cycle (i : Fin m) : color (C.atIndex i) ↔ p i := by
    constructor
    · rintro (he | ⟨j, hej, hj⟩)
      · exact (hb i (he.symm.trans (C.atIndex_fin i))).elim
      · have hji : i = j := C.window_injective 0 (by simpa only [zero_add] using hej)
        exact hji.symm ▸ hj
    · exact fun h => Or.inr ⟨i, rfl, h⟩
  have ca : ¬ color a := by
    rintro (he | ⟨i, he, _⟩)
    · exact hab.ne he
    · exact ha i (he.trans (C.atIndex_fin i))
  have cb : color b := Or.inl rfl
  have chords (i j : Fin m) (hij : G.Adj (C.atIndex i) (C.atIndex j)) :
      ¬ (p i ↔ p j) := by
    rcases lt_trichotomy i.val j.val with h | h | h
    · have he : i.val + (j.val - i.val) = j.val := by omega
      have hadj : G.Adj (C.atIndex i) (C.atIndex (i.val + (j.val - i.val))) := by rwa [he]
      simpa only [he] using cross i (j.val - i.val) (by omega) (by have := j.isLt; omega) hadj
    · exact (hij.ne (congrArg C.atIndex h)).elim
    · intro he
      have hi : j.val + (i.val - j.val) = i.val := by omega
      have hadj : G.Adj (C.atIndex j) (C.atIndex (j.val + (i.val - j.val))) := by
        simpa only [hi] using hij.symm
      have hcross := cross j (i.val - j.val) (by omega) (by have := i.isLt; omega) hadj
      rw [hi] at hcross
      exact hcross he.symm
  have colors {u v : V} (h : G.Adj u v) : ¬ (color u ↔ color v) := by
    rcases C.outside_cases hn ha hb hab.ne u with rfl | rfl | ⟨i, rfl⟩ <;>
      rcases C.outside_cases hn ha hb hab.ne v with rfl | rfl | ⟨j, rfl⟩
    · exact (G.irrefl h).elim
    · exact fun he => ca (he.mpr cb)
    · exact fun he => ca (he.mpr ((on_cycle j).mpr h))
    · exact fun he => ca (he.mp cb)
    · exact (G.irrefl h).elim
    · exact fun he => qside j h ((on_cycle j).mp (he.mp cb))
    · exact fun he => ca (he.mp ((on_cycle i).mpr h.symm))
    · exact fun he => qside i h.symm ((on_cycle i).mp (he.mpr cb))
    · rw [on_cycle i, on_cycle j]
      exact chords i j h
  intro ht
  obtain ⟨T, hT⟩ := is3Clique_iff_exists_cycle_length_three.mpr ht
  obtain ⟨u, v, w, huv, huw, hvw, _⟩ := is3Clique_iff.mp hT
  apply colors hvw
  have h₁ := colors huv
  have h₂ := colors huw
  by_cases hu : color u
  · have hv : ¬ color v := fun hv => h₁ ⟨fun _ => hv, fun _ => hu⟩
    have hw : ¬ color w := fun hw => h₂ ⟨fun _ => hw, fun _ => hu⟩
    exact ⟨fun hv' => (hv hv').elim, fun hw' => (hw hw').elim⟩
  · have hv : color v := by
      by_contra hv
      exact h₁ ⟨fun hu' => (hu hu').elim, fun hv' => (hv hv').elim⟩
    have hw : color w := by
      by_contra hw
      exact h₂ ⟨fun hu' => (hu hu').elim, fun hw' => (hw hw').elim⟩
    exact ⟨fun _ => hw, fun _ => hv⟩

private lemma CycleOrder.prespanning_of_heavy_pair [Fintype V] [DecidableRel G.Adj]
    {m : ℕ} (C : CycleOrder G m) (hm : 7 ≤ m) (hn : Fintype.card V = m + 2)
    {a b : V} (ha : ∀ i, a ≠ C.vertex i) (hb : ∀ i, b ≠ C.vertex i) (hab : G.Adj a b)
    (hd : m + 1 ≤ G.degree a + G.degree b) (ht : 3 ∈ G.cycleLengths) :
    m + 1 ∈ G.cycleLengths := by
  classical
  by_contra hmiss
  let p (i : ℕ) := G.Adj a (C.atIndex i)
  let q (i : ℕ) := G.Adj b (C.atIndex i)
  have hp {i j : ℕ} (h : i ≡ j [MOD m]) : p i ↔ p j := by simp only [p, C.atIndex_congr h]
  have hq {i j : ℕ} (h : i ≡ j [MOD m]) : q i ↔ q j := by simp only [q, C.atIndex_congr h]
  have hlarge : m - 1 ≤ (slots m p).card + (slots m q).card := by
    have h₁ : (slots m p).card + 1 = G.degree a := C.outside_neighbor_count hn ha hb hab
    have h₂ : (slots m q).card + 1 = G.degree b := C.outside_neighbor_count hn hb ha hab.symm
    omega
  rcases omitted_neighbor_pattern (p := p) (q := q) hm (fun _ _ h => hp h) (fun _ _ h => hq h)
      (C.not_consecutive_neighbors (by omega) hmiss ha) (C.not_consecutive_neighbors (by omega) hmiss hb)
      (C.not_cross_neighbors (by omega) hmiss hab ha hb)
      (C.not_cross_neighbors (by omega) hmiss hab.symm hb ha) hlarge with hpfull | hqfull
  · exact C.coloring_of_omissions hm hn ha hb hab hmiss hlarge hpfull ht
  · exact C.coloring_of_omissions hm hn hb ha hab.symm hmiss
      (by rwa [Nat.add_comm]) hqfull ht

/-- Insert an omitted adjacent pair ahead of the first vertex of the order. -/
private def CycleOrder.insertPair {m : ℕ} (C : CycleOrder G m)
    {a b : V} (ha : ∀ i, a ≠ C.vertex i) (hb : ∀ i, b ≠ C.vertex i) (hab : G.Adj a b)
    (hbc : G.Adj b (C.atIndex 0)) (hca : G.Adj (C.atIndex (m - 1)) a) :
    CycleOrder G (m + 2) := by
  let f (i : ℕ) := if i = 0 then a else if i = 1 then b else C.atIndex (i - 2)
  have fzero : f 0 = a := by simp [f]
  have fone : f 1 = b := by simp [f]
  have fadd (i : ℕ) : f (i + 2) = C.atIndex i := by
    simp [f, show i + 2 ≠ 1 by omega]
  have outside (i : ℕ) : a ≠ C.atIndex i ∧ b ≠ C.atIndex i :=
    ⟨ha ⟨_, Nat.mod_lt _ C.positive⟩, hb ⟨_, Nat.mod_lt _ C.positive⟩⟩
  refine ⟨⟨fun i => f i, ?_⟩, by omega, ?_⟩
  · intro i j he
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    change f i.val = f j.val at he
    rcases show i.val = 0 ∨ i.val = 1 ∨ 2 ≤ i.val by omega with hi' | hi' | hi' <;>
      rcases show j.val = 0 ∨ j.val = 1 ∨ 2 ≤ j.val by omega with hj' | hj' | hj'
    all_goals first | omega | skip
    · exact (hab.ne (by simpa only [hi', hj', fzero, fone] using he)).elim
    · rw [hi', fzero, show j.val = (j.val - 2) + 2 by omega, fadd] at he
      exact ((outside _).1 he).elim
    · exact (hab.ne (by simpa only [hi', hj', fzero, fone] using he.symm)).elim
    · rw [hi', fone, show j.val = (j.val - 2) + 2 by omega, fadd] at he
      exact ((outside _).2 he).elim
    · rw [hj', fzero, show i.val = (i.val - 2) + 2 by omega, fadd] at he
      exact ((outside _).1 he.symm).elim
    · rw [hj', fone, show i.val = (i.val - 2) + 2 by omega, fadd] at he
      exact ((outside _).2 he.symm).elim
    · rw [show i.val = (i.val - 2) + 2 by omega, show j.val = (j.val - 2) + 2 by omega,
        fadd, fadd] at he
      have h := C.window_injective 0 (a₁ := ⟨i.val - 2, by omega⟩)
        (a₂ := ⟨j.val - 2, by omega⟩) (by simpa only [Fin.val_mk, zero_add] using he)
      have hv : i.val - 2 = j.val - 2 := congrArg Fin.val h
      omega
  · intro i
    change G.Adj (f (i % (m + 2))) (f ((i + 1) % (m + 2)))
    rw [← Nat.mod_add_mod i (m + 2) 1]
    let j := i % (m + 2)
    change G.Adj (f j) (f ((j + 1) % (m + 2)))
    have hj : j < m + 2 := Nat.mod_lt _ (by omega)
    have hm := C.positive
    by_cases h : j + 1 = m + 2
    · rw [h, Nat.mod_self, fzero, show j = (m - 1) + 2 by omega, fadd]
      exact hca
    rw [Nat.mod_eq_of_lt (by omega : j + 1 < m + 2)]
    rcases show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega with hj₀ | hj₁ | hj₂
    · simpa only [hj₀, Nat.zero_add, fzero, fone] using hab
    · rw [hj₁, fone, show 1 + 1 = 0 + 2 by omega, fadd]
      exact hbc
    · rw [show j + 1 = (j - 2 + 1) + 2 by omega, fadd,
        show j = (j - 2) + 2 by omega, fadd]
      exact C.adj _

private lemma CycleOrder.insertPair_atIndex {m : ℕ} (C : CycleOrder G m)
    {a b : V} (ha : ∀ i, a ≠ C.vertex i) (hb : ∀ i, b ≠ C.vertex i) (hab : G.Adj a b)
    (hbc : G.Adj b (C.atIndex 0)) (hca : G.Adj (C.atIndex (m - 1)) a)
    {i : ℕ} (hi : i < m) :
    (C.insertPair ha hb hab hbc hca).atIndex (i + 2) = C.atIndex i := by
  change (if (i + 2) % (m + 2) = 0 then a else if (i + 2) % (m + 2) = 1 then b
    else C.atIndex ((i + 2) % (m + 2) - 2)) = C.atIndex i
  rw [Nat.mod_eq_of_lt (by omega : i + 2 < m + 2)]
  simp [show i + 2 ≠ 1 by omega]

private def oppositeAt (p q : ℕ → Prop) (i j : ℕ) : Prop :=
  (p i ∧ q j) ∨ (q i ∧ p j)

private lemma CycleOrder.degree_pair_le_of_insert [Fintype V] [DecidableRel G.Adj]
    {m : ℕ} (C : CycleOrder G m) (hm : 4 ≤ m) (hn : Fintype.card V = m + 2)
    {a b : V} (ha : ∀ i, a ≠ C.vertex i) (hb : ∀ i, b ≠ C.vertex i) (hab : G.Adj a b)
    (hmiss : m + 1 ∉ G.cycleLengths) {i d : ℕ} (hd : 0 < d) (hdm : d < m)
    (h₁ : G.Adj a (C.atIndex (i + d))) (h₂ : G.Adj b (C.atIndex (i + d + 1))) :
    G.degree (C.atIndex i) + G.degree (C.atIndex (i + 1)) ≤ m + 2 := by
  let R := C.rotate (i + d + 1)
  have haR (j : Fin m) : a ≠ R.vertex j := ha ⟨_, Nat.mod_lt _ C.positive⟩
  have hbR (j : Fin m) : b ≠ R.vertex j := hb ⟨_, Nat.mod_lt _ C.positive⟩
  have hbc : G.Adj b (R.atIndex 0) := by
    simpa only [R, CycleOrder.rotate_atIndex, Nat.add_zero] using h₂
  have hca : G.Adj (R.atIndex (m - 1)) a := by
    rw [show R.atIndex (m - 1) = C.atIndex (i + d) by
      simp only [R, CycleOrder.rotate_atIndex, show i + d + 1 + (m - 1) = i + d + m by omega, C.period]]
    exact h₁.symm
  let H := R.insertPair haR hbR hab hbc hca
  let j := m - (d + 1)
  have h₀ : H.atIndex (j + 2) = C.atIndex i := by
    rw [R.insertPair_atIndex _ _ _ _ _ (by dsimp [j]; omega)]
    simp only [R, CycleOrder.rotate_atIndex, show i + d + 1 + j = i + m by dsimp [j]; omega, C.period]
  have h₁ : H.atIndex (j + 2 + 1) = C.atIndex (i + 1) := by
    rw [show j + 2 + 1 = (j + 1) + 2 by omega,
      R.insertPair_atIndex _ _ _ _ _ (by dsimp [j]; omega)]
    simp only [R, CycleOrder.rotate_atIndex, show i + d + 1 + (j + 1) = i + 1 + m by dsimp [j]; omega, C.period]
  have hd := ((H.rotate (j + 2)).chord_count hn (by omega)
    (by simpa only [show m + 2 - 1 = m + 1 by omega] using hmiss)).1
  rw [CycleOrder.rotate_atIndex, CycleOrder.rotate_atIndex] at hd
  change G.degree (H.atIndex (j + 2)) + G.degree (H.atIndex (j + 2 + 1)) ≤ m + 2 at hd
  rwa [h₀, h₁] at hd

private lemma CycleOrder.degree_pairs_le_of_two_insertions [Fintype V] [DecidableRel G.Adj]
    {m : ℕ} (C : CycleOrder G m) (hm : 4 ≤ m) (hn : Fintype.card V = m + 2)
    {a b : V} (ha : ∀ i, a ≠ C.vertex i) (hb : ∀ i, b ≠ C.vertex i) (hab : G.Adj a b)
    (hmiss : m + 1 ∉ G.cycleLengths)
    (hins : 2 ≤ (slots m (fun i => oppositeAt
      (fun j => G.Adj a (C.atIndex j)) (fun j => G.Adj b (C.atIndex j)) i (i + 1))).card) :
    ∀ i, G.degree (C.atIndex i) + G.degree (C.atIndex (i + 1)) ≤ m + 2 := by
  classical
  let p (j : ℕ) := G.Adj a (C.atIndex j)
  let q (j : ℕ) := G.Adj b (C.atIndex j)
  let ins (j : ℕ) := oppositeAt p q j (j + 1)
  intro i
  let S := slots m (fun j => ins (i + j))
  have hmod (u v : ℕ) (h : u ≡ v [MOD m]) : ins u ↔ ins v := by
    simp only [ins, oppositeAt, p, q, C.atIndex_congr h, C.atIndex_congr (h.add Nat.ModEq.rfl)]
  have hcard : 2 ≤ S.card := (slots_shift C.positive ins hmod i).symm ▸ hins
  obtain ⟨j, hj, hj₀⟩ := Finset.exists_mem_ne hcard (⟨0, C.positive⟩ : Fin m)
  have hj' : 0 < j.val := by
    by_contra! h
    exact hj₀ (Fin.ext (by change j.val = 0; omega))
  have h : oppositeAt p q (i + j.val) (i + j.val + 1) := mem_slots.mp hj
  rcases h with h | h
  · exact C.degree_pair_le_of_insert hm hn ha hb hab hmiss hj' j.isLt h.1 h.2
  · exact C.degree_pair_le_of_insert hm hn hb ha hab.symm hmiss hj' j.isLt h.1 h.2

private lemma CycleOrder.sum_degree_pairs_omitting [Fintype V] [DecidableRel G.Adj]
    {m : ℕ} (C : CycleOrder G m) (hn : Fintype.card V = m + 2)
    {a b : V} (ha : ∀ i, a ≠ C.vertex i) (hb : ∀ i, b ≠ C.vertex i) (hab : a ≠ b) :
    (∑ i : Fin m, (G.degree (C.atIndex i) + G.degree (C.atIndex (i.val + 1)))) +
      2 * (G.degree a + G.degree b) = 4 * G.edgeSet.ncard := by
  classical
  let S := (univ : Finset (Fin m)).map C.vertex
  have outside (z : V) (hz : ∀ i, z ≠ C.vertex i) : z ∉ S := by
    intro h
    obtain ⟨i, _, hi⟩ := mem_map.mp h
    exact hz i hi.symm
  have hsum : G.degree a + (G.degree b + ∑ v ∈ S, G.degree v) = 2 * G.edgeSet.ncard := by
    calc
      _ = ∑ v ∈ insert a (insert b S), G.degree v := by
        rw [sum_insert (show a ∉ insert b S by simp [hab, outside a ha]), sum_insert (outside b hb)]
      _ = _ := by
        rw [show insert a (insert b S) = univ from C.outside_cover hn ha hb hab,
          G.sum_degrees_eq_twice_card_edges, Set.ncard_eq_toFinset_card']
        rfl
  have hS : (∑ v ∈ S, G.degree v) = ∑ i : Fin m, G.degree (C.atIndex i) := by
    rw [show S = univ.map C.vertex from rfl, sum_map]
    exact sum_congr rfl fun i _ => congrArg (fun v => G.degree v) (C.atIndex_fin i).symm
  have hshift := sum_shift C.positive (fun i => G.degree (C.atIndex i))
    (fun _ _ h => congrArg (fun v => G.degree v) (C.atIndex_congr h)) 1
  rw [hS] at hsum
  rw [sum_add_distrib, hshift]
  omega

private lemma CycleOrder.edge_bound_with_exchange_deficit [Fintype V] [DecidableRel G.Adj]
    {m : ℕ} (C : CycleOrder G m) (hm : 4 ≤ m) (hn : Fintype.card V = m + 2)
    {a b : V} (ha : ∀ i, a ≠ C.vertex i) (hb : ∀ i, b ≠ C.vertex i) (hab : G.Adj a b)
    (hmiss : m + 1 ∉ G.cycleLengths) {M B deficit : ℕ}
    (hM : G.degree a + G.degree b = M) (hMn : M ≤ m + 2)
    (hmax : ∀ x y, G.Adj x y → ∀ R : CycleOrder G m,
      (∀ i, x ≠ R.vertex i) → (∀ i, y ≠ R.vertex i) → G.degree x + G.degree y ≤ M)
    (hins : 2 ≤ (slots m (fun i => oppositeAt
      (fun j => G.Adj a (C.atIndex j)) (fun j => G.Adj b (C.atIndex j)) i (i + 1))).card)
    (hbad : (slots m (fun i => ¬ oppositeAt
      (fun j => G.Adj a (C.atIndex j)) (fun j => G.Adj b (C.atIndex j)) i (i + 3))).card ≤ B)
    (hdeficit : deficit = 0 ∨ ∃ i : Fin m,
      G.degree (C.atIndex (i.val + 1)) + G.degree (C.atIndex (i.val + 2)) + deficit ≤ M ∨
      (¬ oppositeAt (fun j => G.Adj a (C.atIndex j)) (fun j => G.Adj b (C.atIndex j)) i (i.val + 3) ∧
        G.degree (C.atIndex (i.val + 1)) + G.degree (C.atIndex (i.val + 2)) + deficit ≤ m + 2)) :
    4 * G.edgeSet.ncard + deficit ≤ m * M + (m + 2 - M) * B + 2 * M := by
  classical
  let p (j : ℕ) := G.Adj a (C.atIndex j)
  let q (j : ℕ) := G.Adj b (C.atIndex j)
  let bad (i : ℕ) := ¬ oppositeAt p q i (i + 3)
  let d (i : ℕ) := G.degree (C.atIndex i)
  have hpair := C.degree_pairs_le_of_two_insertions hm hn ha hb hab hmiss hins
  have hlocal (i : ℕ) : d (i + 1) + d (i + 2) ≤ M + if bad i then m + 2 - M else 0 := by
    by_cases h : bad i
    · simpa only [if_pos h, Nat.add_sub_of_le hMn, show i + 1 + 1 = i + 2 by omega] using hpair (i + 1)
    simp only [if_neg h, add_zero]
    have h' : oppositeAt p q i (i + 3) := by simpa only [bad, not_not] using h
    rcases h' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · obtain ⟨R, hx, hy⟩ := C.exchange_omissions (by omega) ha hb hab h₁ h₂
      exact hmax _ _ (C.adj _) R hx hy
    · obtain ⟨R, hx, hy⟩ := C.exchange_omissions (by omega) hb ha hab.symm h₁ h₂
      exact hmax _ _ (C.adj _) R hx hy
  have hs : (∑ i : Fin m, (d (i.val + 1) + d (i.val + 2))) + deficit ≤
      ∑ i : Fin m, (M + if bad i then m + 2 - M else 0) := by
    rcases hdeficit with rfl | ⟨j, hj⟩
    · simpa only [add_zero] using sum_le_sum (s := (univ : Finset (Fin m))) (fun i _ => hlocal i)
    have hbound (i : Fin m) :
        d (i.val + 1) + d (i.val + 2) + (if i = j then deficit else 0) ≤
        M + (if bad i then m + 2 - M else 0) := by
      by_cases h : i = j
      · subst i
        simp only [if_true]
        rcases hj with hj | ⟨hbj, hj⟩
        · exact hj.trans (Nat.le_add_right _ _)
        · have hb' : bad j := hbj
          simpa only [if_pos hb', Nat.add_sub_of_le hMn] using hj
      · simpa only [if_neg h, add_zero] using hlocal i
    have hs := sum_le_sum (s := (univ : Finset (Fin m))) (fun i _ => hbound i)
    simpa only [sum_add_distrib, sum_ite_eq', mem_univ, if_true] using hs
  have shift (k : ℕ) : (∑ i : Fin m, d (i.val + k)) = ∑ i : Fin m, d i :=
    sum_shift C.positive d (fun _ _ h => congrArg (fun v => G.degree v) (C.atIndex_congr h)) k
  have hbad_sum :
      (∑ i : Fin m, if bad i then m + 2 - M else 0) = (m + 2 - M) * (slots m bad).card := by
    have hf : (univ.filter fun i : Fin m => bad i) = slots m bad := by
      ext i
      rw [mem_slots]
      simp
    rw [← sum_filter, sum_const, hf, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]
  have hsum := C.sum_degree_pairs_omitting hn ha hb hab.ne
  change (∑ i : Fin m, (d i + d (i.val + 1))) + 2 * (G.degree a + G.degree b) =
    4 * G.edgeSet.ncard at hsum
  rw [sum_add_distrib, shift 1, hM] at hsum
  simp only [sum_add_distrib, shift 1, shift 2, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_id, hbad_sum] at hs
  have hbad' : (slots m bad).card ≤ B := hbad
  have hmul := Nat.mul_le_mul_left (m + 2 - M) hbad'
  omega

private lemma CycleOrder.edge_bound_with_exchanges [Fintype V] [DecidableRel G.Adj]
    {m : ℕ} (C : CycleOrder G m) (hm : 4 ≤ m) (hn : Fintype.card V = m + 2)
    {a b : V} (ha : ∀ i, a ≠ C.vertex i) (hb : ∀ i, b ≠ C.vertex i) (hab : G.Adj a b)
    (hmiss : m + 1 ∉ G.cycleLengths) {M B : ℕ}
    (hM : G.degree a + G.degree b = M) (hMn : M ≤ m + 2)
    (hmax : ∀ x y, G.Adj x y → ∀ R : CycleOrder G m,
      (∀ i, x ≠ R.vertex i) → (∀ i, y ≠ R.vertex i) → G.degree x + G.degree y ≤ M)
    (hins : 2 ≤ (slots m (fun i => oppositeAt
      (fun j => G.Adj a (C.atIndex j)) (fun j => G.Adj b (C.atIndex j)) i (i + 1))).card)
    (hbad : (slots m (fun i => ¬ oppositeAt
      (fun j => G.Adj a (C.atIndex j)) (fun j => G.Adj b (C.atIndex j)) i (i + 3))).card ≤ B) :
    4 * G.edgeSet.ncard ≤ m * M + (m + 2 - M) * B + 2 * M :=
  C.edge_bound_with_exchange_deficit hm hn ha hb hab hmiss hM hMn hmax hins hbad (Or.inl rfl)

private lemma slots_mono {m : ℕ} {p q : ℕ → Prop} (h : ∀ i, p i → q i) :
    slots m p ⊆ slots m q :=
  fun i hi => mem_slots.mpr (h i (mem_slots.mp hi))

private lemma slots_or_le {m : ℕ} (p q : ℕ → Prop) :
    (slots m (fun i => p i ∨ q i)).card ≤ (slots m p).card + (slots m q).card := by
  classical
  have he : slots m (fun i => p i ∨ q i) = slots m p ∪ slots m q := by
    ext i
    simp only [mem_union, mem_slots]
  rw [he]
  exact card_union_le _ _

private lemma middle_gaps_of_failed_exchange {p q : ℕ → Prop} (i : ℕ)
    (hpp : ∀ i, ¬ (p i ∧ p (i + 1))) (hqq : ∀ i, ¬ (q i ∧ q (i + 1)))
    (hpq : ∀ i, ¬ (p i ∧ q (i + 2))) (hqp : ∀ i, ¬ (q i ∧ p (i + 2)))
    (ha : p i ∨ q i) (hb : p (i + 3) ∨ q (i + 3))
    (hne : ¬ oppositeAt p q i (i + 3)) :
    (¬ p (i + 1) ∧ ¬ q (i + 1)) ∧ (¬ p (i + 2) ∧ ¬ q (i + 2)) := by
  have h₁ := hpp i
  have h₂ := hqq i
  have h₃ : ¬ (p (i + 2) ∧ p (i + 3)) := hpp (i + 2)
  have h₄ : ¬ (q (i + 2) ∧ q (i + 3)) := hqq (i + 2)
  have h₅ := hpq i
  have h₆ := hqp i
  have h₇ : ¬ (p (i + 1) ∧ q (i + 3)) := hpq (i + 1)
  have h₈ : ¬ (q (i + 1) ∧ p (i + 3)) := hqp (i + 1)
  unfold oppositeAt at hne
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> tauto

set_option maxHeartbeats 1500000 in
private lemma insertion_and_exchange_counts {m : ℕ} (hm : 0 < m) {p q : ℕ → Prop}
    (hp : ∀ i j, i ≡ j [MOD m] → (p i ↔ p j))
    (hq : ∀ i j, i ≡ j [MOD m] → (q i ↔ q j))
    (hpp : ∀ i, ¬ (p i ∧ p (i + 1))) (hqq : ∀ i, ¬ (q i ∧ q (i + 1)))
    (hpq : ∀ i, ¬ (p i ∧ q (i + 2))) (hqp : ∀ i, ¬ (q i ∧ p (i + 2))) :
    let g := (slots m fun i => ¬ p i ∧ ¬ q i).card
    m ≤ (slots m fun i => oppositeAt p q i (i + 1)).card + 2 * g ∧
      (slots m fun i => ¬ oppositeAt p q i (i + 3)).card ≤ 2 * g + g / 2 := by
  classical
  let gap (i : ℕ) := ¬ p i ∧ ¬ q i
  let inside (i : ℕ) := (p i ∨ q i) ∧ gap (i + 1) ∧ gap (i + 2) ∧ (p (i + 3) ∨ q (i + 3))
  have gapmod (i j : ℕ) (h : i ≡ j [MOD m]) : gap i ↔ gap j := by
    simp only [gap, hp _ _ h, hq _ _ h]
  have midmod (i j : ℕ) (h : i ≡ j [MOD m]) : inside i ↔ inside j := by
    simp only [inside, hp _ _ h, hq _ _ h, gapmod _ _ (h.add Nat.ModEq.rfl),
      hp _ _ (h.add Nat.ModEq.rfl : i + 3 ≡ j + 3 [MOD m]),
      hq _ _ (h.add Nat.ModEq.rfl : i + 3 ≡ j + 3 [MOD m])]
  have gshift (d : ℕ) : (slots m (fun i => gap (i + d))).card = (slots m gap).card := by
    simpa only [Nat.add_comm] using slots_shift hm gap gapmod d
  have ins (i : ℕ) : ¬ oppositeAt p q i (i + 1) → gap i ∨ gap (i + 1) := by
    have h₁ := hpp i
    have h₂ := hqq i
    unfold oppositeAt gap
    tauto
  have ex (i : ℕ) : ¬ oppositeAt p q i (i + 3) → gap i ∨ gap (i + 3) ∨ inside i := by
    intro h
    by_cases h₁ : gap i
    · exact Or.inl h₁
    by_cases h₂ : gap (i + 3)
    · exact Or.inr (Or.inl h₂)
    have h₁' : p i ∨ q i := by simpa only [gap, not_and_or, not_not] using h₁
    have h₂' : p (i + 3) ∨ q (i + 3) := by simpa only [gap, not_and_or, not_not] using h₂
    obtain ⟨hl, hr⟩ := middle_gaps_of_failed_exchange i hpp hqq hpq hqp h₁' h₂' h
    exact Or.inr (Or.inr ⟨h₁', hl, hr, h₂'⟩)
  have hmid (i : ℕ) : ¬ (inside i ∧ inside (i + 1)) := by
    unfold inside gap
    tauto
  have hmid_sub : slots m (fun i => inside i ∨ inside (i + 1)) ⊆ slots m (fun i => gap (i + 2)) := by
    apply slots_mono
    rintro i (h | h)
    · exact h.2.2.1
    · simpa only [show i + 1 + 1 = i + 2 by omega] using h.2.1
  have hmid_cnt := slots_disjoint (m := m) hmid
  have hmid_shift : (slots m (fun i => inside (i + 1))).card = (slots m inside).card := by
    simpa only [Nat.add_comm] using slots_shift hm inside midmod 1
  have hmid_card := card_le_card hmid_sub
  rw [← hmid_cnt, hmid_shift, gshift] at hmid_card
  have hcompl := slots_complement (m := m) (fun i => oppositeAt p q i (i + 1))
  have hi := card_le_card (slots_mono (m := m) ins)
  have hj := slots_or_le (m := m) gap (fun i => gap (i + 1))
  have hx := card_le_card (slots_mono (m := m) ex)
  have hy := slots_or_le (m := m) gap (fun i => gap (i + 3) ∨ inside i)
  have hz := slots_or_le (m := m) (fun i => gap (i + 3)) inside
  rw [gshift] at hj hz
  change _ ≤ _ + 2 * (slots m gap).card ∧ _ ≤ 2 * (slots m gap).card + (slots m gap).card / 2
  constructor <;> omega

private lemma CycleOrder.no_shortcut_with_insertions {m : ℕ} (C : CycleOrder G m)
    {a b : V} (ha : ∀ i, a ≠ C.vertex i) (hb : ∀ i, b ≠ C.vertex i) (hab : G.Adj a b)
    (hmiss : m + 1 ∉ G.cycleLengths)
    (hins : 3 ≤ (slots m (fun i => oppositeAt
      (fun j => G.Adj a (C.atIndex j)) (fun j => G.Adj b (C.atIndex j)) i (i + 1))).card)
    (s : ℕ) : ¬ G.Adj (C.atIndex s) (C.atIndex (s + 2)) := by
  classical
  intro hc
  let ins (i : ℕ) := oppositeAt (fun j => G.Adj a (C.atIndex j)) (fun j => G.Adj b (C.atIndex j)) i (i + 1)
  let S := slots m (fun i => ins (s + i))
  have hmod (i j : ℕ) (h : i ≡ j [MOD m]) : ins i ↔ ins j := by
    simp only [ins, oppositeAt, C.atIndex_congr h, C.atIndex_congr (h.add Nat.ModEq.rfl)]
  have hcard : 3 ≤ S.card := (slots_shift C.positive ins hmod s).symm ▸ hins
  by_cases hex : ∃ i ∈ S, 2 ≤ (i : Fin m).val
  · obtain ⟨i, hi, hi'⟩ := hex
    have h : ins (s + i.val) := mem_slots.mp hi
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact hmiss (C.cycle_via_inserting_pair ha hb hab hi' i.isLt hc h₁ h₂)
    · exact hmiss (C.cycle_via_inserting_pair hb ha hab.symm hi' i.isLt hc h₁ h₂)
  have hm : 2 < m := hcard.trans (by simpa using card_le_univ S)
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  have hsub : S ⊆ {i₀, i₁} := by
    intro i hi
    have hi' : i.val < 2 := by by_contra! h; exact hex ⟨i, hi, h⟩
    simp only [mem_insert, mem_singleton]
    rcases show i.val = 0 ∨ i.val = 1 by omega with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  have := (card_le_card hsub).trans (card_insert_le _ _)
  rw [card_singleton] at this
  omega

set_option maxHeartbeats 1200000 in
private lemma CycleOrder.no_same_side_chord [Fintype V]
    {m : ℕ} (C : CycleOrder G m) (hm : 7 ≤ m)
    {a b : V} (ha : ∀ i, a ≠ C.vertex i) (hb : ∀ i, b ≠ C.vertex i) (hab : G.Adj a b)
    (hmiss : m + 1 ∉ G.cycleLengths) {r : ℕ → Prop}
    (hmod : ∀ i j, i ≡ j [MOD m] → (r i ↔ r j)) (halt : ∀ i, r (i + 1) ↔ ¬ r i)
    (ha_r : ∀ i, G.Adj a (C.atIndex i) → r i) (hb_r : ∀ i, G.Adj b (C.atIndex i) → ¬ r i)
    (hins : 3 ≤ (slots m (fun i => oppositeAt
      (fun j => G.Adj a (C.atIndex j)) (fun j => G.Adj b (C.atIndex j)) i (i + 1))).card)
    (hgap : (slots m (fun i => ¬ G.Adj a (C.atIndex i) ∧ ¬ G.Adj b (C.atIndex i))).card ≤ 3)
    (hsep : ∀ i, ¬ ((¬ G.Adj a (C.atIndex i) ∧ ¬ G.Adj b (C.atIndex i)) ∧
      (¬ G.Adj a (C.atIndex (i + 1)) ∧ ¬ G.Adj b (C.atIndex (i + 1)))))
    (s d : ℕ) (hd : 0 < d) (hdm : d < m)
    (hu : r s) (hv : r (s + d)) : ¬ G.Adj (C.atIndex s) (C.atIndex (s + d)) := by
  classical
  intro hc
  let p (i : ℕ) := G.Adj a (C.atIndex i)
  let q (i : ℕ) := G.Adj b (C.atIndex i)
  let gap (i : ℕ) := ¬ p i ∧ ¬ q i
  have nd := C.no_shortcut_with_insertions ha hb hab hmiss hins
  have hstep (i : ℕ) : r (i + 2) ↔ r i := by
    rw [show i + 2 = (i + 1) + 1 by omega, halt, halt, not_not]
  have hp (i : ℕ) : r i → ¬ (p i) → gap i := fun hi hpi => ⟨hpi, fun h => hb_r i h hi⟩
  have hq (i : ℕ) : ¬ r i → ¬ (q i) → gap i := fun hi hqi => ⟨fun h => hi (ha_r i h), hqi⟩
  have left (i : ℕ) (hi : r i) (hg : gap (i + 1)) : p i := by
    by_contra h
    exact hsep i ⟨hp i hi h, hg⟩
  have right (i : ℕ) (hi : r (i + 1)) (hg : gap i) : p (i + 1) := by
    by_contra h
    exact hsep i ⟨hg, hp _ hi h⟩
  have hper : r (s + m) := (hmod _ _ (Nat.add_modulus_modEq_iff.mpr Nat.ModEq.rfl)).mpr hu
  have hd₂ : 3 ≤ d := by
    by_contra! ht
    rcases show d = 1 ∨ d = 2 by omega with rfl | rfl
    · exact (halt s).mp hv hu
    · exact nd s hc
  have hd₃ : d + 3 ≤ m := by
    by_contra! ht
    rcases show d + 1 = m ∨ d + 2 = m by omega with he | he
    · have h := (halt (s + d)).1 (show r (s + d + 1) from (by
        rw [show s + d + 1 = s + m by omega]
        exact hper)) hv
      exact h
    · apply nd (s + d)
      rw [Nat.add_assoc, he, C.period]
      exact hc.symm
  have n₁ : ¬ r (s + 1) := fun h => (halt s).mp h hu
  have n₂ : ¬ r (s + d + 1) := fun h => (halt (s + d)).mp h hv
  have n₃ : ¬ r (s + (d - 1)) := fun h => (halt (s + (d - 1))).mp
    (by simpa only [show s + (d - 1) + 1 = s + d by omega] using hv) h
  have n₄ : ¬ r (s + (m - 1)) := fun h => (halt (s + (m - 1))).mp
    (by simpa only [show s + (m - 1) + 1 = s + m by omega] using hper) h
  have gf₁ : gap (s + 1) := hq _ n₁ (fun hb₁ => by
    have hb₂ : ¬ q (s + d + 1) := fun h => hmiss (C.cycle_via_successors (by omega) hb hd hdm hc hb₁ h)
    have ha₂ : p (s + d + 2) := right _ (by simpa only [Nat.add_assoc] using (hstep (s + d)).mpr hv) (hq _ n₂ hb₂)
    exact hmiss (C.cycle_via_forward_pair hb ha hab.symm (δ := 0) (ε := 1) (by decide)
      (by omega) (by omega) hc (by simpa only [Nat.add_zero] using hb₁)
      (by simpa only [Nat.add_assoc] using ha₂)))
  have gf₂ : gap (s + d + 1) := hq _ n₂ (fun hb₂ => by
    have ha₁ : p (s + 2) := right _ ((hstep s).mpr hu) gf₁
    exact hmiss (C.cycle_via_forward_pair ha hb hab (δ := 1) (ε := 0) (by decide)
      (by omega) (by omega) hc ha₁ (by simpa only [Nat.add_zero] using hb₂)))
  have gb₁ : gap (s + (d - 1)) := hq _ n₃ (fun hb₁ => by
    have hb₂ : ¬ q (s + (m - 1)) := fun h => hmiss (C.cycle_via_predecessors (by omega) hb hd hdm hc hb₁ h)
    have hr₂ : r (s + (m - 2)) := (hstep _).mp (by rwa [show s + (m - 2) + 2 = s + m by omega])
    have ha₂ : p (s + (m - 2)) := left _ hr₂ (by simpa only [show s + (m - 2) + 1 = s + (m - 1) by omega] using hq _ n₄ hb₂)
    exact hmiss (C.cycle_via_backward_pair hb ha hab.symm (δ := 0) (ε := 1) (by decide)
      (by omega) (by omega) hc (by simpa only [Nat.sub_zero] using hb₁)
      (by simpa only [show m - 1 - 1 = m - 2 by omega] using ha₂)))
  have gb₂ : gap (s + (m - 1)) := hq _ n₄ (fun hb₂ => by
    have hr₁ : r (s + (d - 2)) := (hstep _).mp (by rwa [show s + (d - 2) + 2 = s + d by omega])
    have ha₁ : p (s + (d - 2)) := left _ hr₁ (by simpa only [show s + (d - 2) + 1 = s + (d - 1) by omega] using gb₁)
    exact hmiss (C.cycle_via_backward_pair ha hb hab (δ := 1) (ε := 0) (by decide)
      (by omega) (by omega) hc (by simpa only [show d - 1 - 1 = d - 2 by omega] using ha₁)
      (by simpa only [Nat.sub_zero] using hb₂)))
  let S := slots m (fun i => gap (s + i))
  have hcard : S.card ≤ 3 := (slots_shift C.positive gap
    (fun _ _ h => by simp only [gap, p, q, C.atIndex_congr h]) s).trans_le hgap
  let i₁ : Fin m := ⟨1, by omega⟩
  let i₂ : Fin m := ⟨d + 1, by omega⟩
  let i₃ : Fin m := ⟨d - 1, by omega⟩
  let i₄ : Fin m := ⟨m - 1, by omega⟩
  have hsub : {i₁, i₂, i₃, i₄} ⊆ S := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact mem_slots.mpr gf₁
    · exact mem_slots.mpr (by simpa only [i₂, Fin.val_mk, ← Nat.add_assoc] using gf₂)
    · exact mem_slots.mpr gb₁
    · exact mem_slots.mpr gb₂
  have neq (i j : Fin m) (h : i.val ≠ j.val) : i ≠ j := fun he => h (congrArg Fin.val he)
  have h12 := neq i₁ i₂ (by dsimp [i₁, i₂]; omega)
  have h13 := neq i₁ i₃ (by dsimp [i₁, i₃]; omega)
  have h14 := neq i₁ i₄ (by dsimp [i₁, i₄]; omega)
  have h23 := neq i₂ i₃ (by dsimp [i₂, i₃]; omega)
  have h24 := neq i₂ i₄ (by dsimp [i₂, i₄]; omega)
  have h34 := neq i₃ i₄ (by dsimp [i₃, i₄]; omega)
  have hfour : 4 ≤ S.card := by
    simpa [card_insert_of_notMem, h12, h13, h14, h23, h24, h34] using card_le_card hsub
  omega

private lemma CycleOrder.triangle_free_of_colored_cycle [Fintype V]
    {m : ℕ} (C : CycleOrder G m) (hn : Fintype.card V = m + 2)
    {a b : V} (ha : ∀ i, a ≠ C.vertex i) (hb : ∀ i, b ≠ C.vertex i) (hab : G.Adj a b)
    (r : ℕ → Prop) (rp : ∀ i, G.Adj a (C.atIndex i) → r i)
    (rq : ∀ i, G.Adj b (C.atIndex i) → ¬ r i)
    (cross : ∀ s d : ℕ, 0 < d → d < m → G.Adj (C.atIndex s) (C.atIndex (s + d)) →
      ¬ (r s ↔ r (s + d))) : 3 ∉ G.cycleLengths := by
  classical
  let color (v : V) := v = b ∨ ∃ i : Fin m, v = C.atIndex i ∧ r i
  have on_cycle (i : Fin m) : color (C.atIndex i) ↔ r i := by
    constructor
    · rintro (he | ⟨j, hej, hj⟩)
      · exact (hb i (he.symm.trans (C.atIndex_fin i))).elim
      · have heq : i = j := C.window_injective 0 (by simpa only [zero_add] using hej)
        exact heq.symm ▸ hj
    · exact fun h => Or.inr ⟨i, rfl, h⟩
  have ca : ¬ color a := by
    rintro (he | ⟨i, he, _⟩)
    · exact hab.ne he
    · exact ha i (he.trans (C.atIndex_fin i))
  have cb : color b := Or.inl rfl
  have chords (i j : Fin m) (h : G.Adj (C.atIndex i) (C.atIndex j)) : ¬ (r i ↔ r j) := by
    rcases lt_trichotomy i.val j.val with hlt | he | hlt
    · have he : i.val + (j.val - i.val) = j.val := by omega
      have h' := cross i (j.val - i.val) (by omega) (by have := j.isLt; omega) (by rwa [he])
      simpa only [he] using h'
    · exact (h.ne (congrArg C.atIndex he)).elim
    · intro he
      have he' : j.val + (i.val - j.val) = i.val := by omega
      exact cross j (i.val - j.val) (by omega) (by have := i.isLt; omega)
        (by simpa only [he'] using h.symm) (by simpa only [he'] using he.symm)
  have colors {u v : V} (h : G.Adj u v) : ¬ (color u ↔ color v) := by
    rcases C.outside_cases hn ha hb hab.ne u with rfl | rfl | ⟨i, rfl⟩ <;>
      rcases C.outside_cases hn ha hb hab.ne v with rfl | rfl | ⟨j, rfl⟩
    · exact (G.irrefl h).elim
    · exact fun he => ca (he.mpr cb)
    · exact fun he => ca (he.mpr ((on_cycle j).mpr (rp j h)))
    · exact fun he => ca (he.mp cb)
    · exact (G.irrefl h).elim
    · exact fun he => rq j h ((on_cycle j).mp (he.mp cb))
    · exact fun he => ca (he.mp ((on_cycle i).mpr (rp i h.symm)))
    · exact fun he => rq i h.symm ((on_cycle i).mp (he.mpr cb))
    · rw [on_cycle i, on_cycle j]
      exact chords i j h
  intro ht
  obtain ⟨T, hT⟩ := is3Clique_iff_exists_cycle_length_three.mpr ht
  obtain ⟨u, v, w, huv, huw, hvw, _⟩ := is3Clique_iff.mp hT
  have h₁ := colors huv
  have h₂ := colors huw
  apply colors hvw
  by_cases hu : color u
  · have hv : ¬ color v := fun hv => h₁ ⟨fun _ => hv, fun _ => hu⟩
    have hw : ¬ color w := fun hw => h₂ ⟨fun _ => hw, fun _ => hu⟩
    exact ⟨fun h => (hv h).elim, fun h => (hw h).elim⟩
  · have hv : color v := Classical.byContradiction fun h => h₁ ⟨fun k => (hu k).elim, fun k => (h k).elim⟩
    have hw : color w := Classical.byContradiction fun h => h₂ ⟨fun k => (hu k).elim, fun k => (h k).elim⟩
    exact ⟨fun _ => hw, fun _ => hv⟩

set_option maxHeartbeats 1500000 in
private lemma CycleOrder.prespanning_of_isolated_gaps [Fintype V] [DecidableRel G.Adj]
    {m : ℕ} (C : CycleOrder G m) (hm : 7 ≤ m) (hn : Fintype.card V = m + 2)
    {a b : V} (ha : ∀ i, a ≠ C.vertex i) (hb : ∀ i, b ≠ C.vertex i) (hab : G.Adj a b)
    (ht : 3 ∈ G.cycleLengths)
    (hdisj : ∀ i, ¬ (G.Adj a (C.atIndex i) ∧ G.Adj b (C.atIndex i)))
    (hsep : ∀ i, ¬ ((¬ G.Adj a (C.atIndex i) ∧ ¬ G.Adj b (C.atIndex i)) ∧
      (¬ G.Adj a (C.atIndex (i + 1)) ∧ ¬ G.Adj b (C.atIndex (i + 1)))))
    (hgap : let g := (slots m (fun i => ¬ G.Adj a (C.atIndex i) ∧ ¬ G.Adj b (C.atIndex i))).card
      g ≤ 3 ∧ 2 * g + 3 ≤ m) : m + 1 ∈ G.cycleLengths := by
  classical
  by_contra hmiss
  let p (i : ℕ) := G.Adj a (C.atIndex i)
  let q (i : ℕ) := G.Adj b (C.atIndex i)
  let gap (i : ℕ) := ¬ p i ∧ ¬ q i
  let r (i : ℕ) := p i ∨ (gap i ∧ q (i + 1))
  have rp (i : ℕ) (h : p i) : r i := Or.inl h
  have rq (i : ℕ) (h : q i) : ¬ r i := by
    change ¬ (p i ∨ (¬ p i ∧ ¬ q i) ∧ q (i + 1))
    have hd := hdisj i
    change ¬ (p i ∧ q i) at hd
    tauto
  have hp (i j : ℕ) (h : i ≡ j [MOD m]) : p i ↔ p j := by simp only [p, C.atIndex_congr h]
  have hq (i j : ℕ) (h : i ≡ j [MOD m]) : q i ↔ q j := by simp only [q, C.atIndex_congr h]
  have hr (i j : ℕ) (h : i ≡ j [MOD m]) : r i ↔ r j := by
    simp only [r, gap, hp _ _ h, hq _ _ h, hq _ _ (h.add Nat.ModEq.rfl)]
  have hpp := C.not_consecutive_neighbors (by omega) hmiss ha
  have hqq := C.not_consecutive_neighbors (by omega) hmiss hb
  have hpq := C.not_cross_neighbors (by omega) hmiss hab ha hb
  have hqp := C.not_cross_neighbors (by omega) hmiss hab.symm hb ha
  have alt (i : ℕ) : r (i + 1) ↔ ¬ r i := by
    by_cases hi : p i
    · refine ⟨?_, fun h => (h (rp i hi)).elim⟩
      rintro (h | ⟨_, h⟩)
      · exact fun _ => hpp i ⟨hi, h⟩
      · exact fun _ => hpq i ⟨hi, h⟩
    by_cases hj : q i
    · refine ⟨fun _ => rq i hj, fun _ => ?_⟩
      by_cases h : p (i + 1)
      · exact rp _ h
      · have hg : gap (i + 1) := ⟨h, fun hq' => hqq i ⟨hj, hq'⟩⟩
        have hq₂ : q (i + 2) := by
          by_contra ht
          exact hsep (i + 1) ⟨hg, fun hp₂ => hqp i ⟨hj, hp₂⟩, ht⟩
        exact Or.inr ⟨hg, hq₂⟩
    have hg : gap i := ⟨hi, hj⟩
    by_cases h : p (i + 1)
    · refine ⟨fun _ => ?_, fun _ => rp _ h⟩
      rintro (h' | ⟨_, h'⟩)
      · exact hi h'
      · exact hdisj (i + 1) ⟨h, h'⟩
    · have hq' : q (i + 1) := by
        by_contra hq'
        exact hsep i ⟨hg, h, hq'⟩
      exact ⟨fun h' => (rq _ hq' h').elim, fun h' => (h' (Or.inr ⟨hg, hq'⟩)).elim⟩
  have hins : 3 ≤ (slots m (fun i => oppositeAt p q i (i + 1))).card := by
    have h := (insertion_and_exchange_counts C.positive hp hq hpp hqq hpq hqp).1
    change m ≤ (slots m (fun i => oppositeAt p q i (i + 1))).card + 2 * (slots m gap).card at h
    change (slots m gap).card ≤ 3 ∧ 2 * (slots m gap).card + 3 ≤ m at hgap
    omega
  have cross (s d : ℕ) (hd : 0 < d) (hdm : d < m)
      (hc : G.Adj (C.atIndex s) (C.atIndex (s + d))) : ¬ (r s ↔ r (s + d)) := by
    intro he
    by_cases hs : r s
    · exact C.no_same_side_chord hm ha hb hab hmiss hr alt rp rq hins hgap.1 hsep s d hd hdm hs (he.mp hs) hc
    · have hswap : 3 ≤ (slots m (fun i => oppositeAt q p i (i + 1))).card := by
        simpa only [oppositeAt, or_comm] using hins
      have hgap' : (slots m (fun i => ¬ q i ∧ ¬ p i)).card ≤ 3 := by simpa only [and_comm] using hgap.1
      exact C.no_same_side_chord hm hb ha hab.symm hmiss
        (r := fun i => ¬ r i) (fun i j h => (hr i j h).not)
        (fun i => by rw [alt, not_not]) rq (fun i h h' => h' (rp i h))
        hswap hgap' (by simpa only [and_comm] using hsep) s d hd hdm hs
        (fun ht => hs (he.mpr ht)) hc
  exact C.triangle_free_of_colored_cycle hn ha hb hab r rp rq cross ht

private lemma gap_count_with_overlap {m : ℕ} (p q : ℕ → Prop) :
    (slots m (fun i => ¬ p i ∧ ¬ q i)).card + (slots m p).card + (slots m q).card =
      m + (slots m (fun i => p i ∧ q i)).card := by
  classical
  have hcompl := slots_complement (m := m) (fun i => p i ∨ q i)
  simp only [not_or] at hcompl
  have hU : slots m (fun i => p i ∨ q i) = slots m p ∪ slots m q := by
    ext i
    simp only [mem_union, mem_slots]
  have hI : slots m (fun i => p i ∧ q i) = slots m p ∩ slots m q := by
    ext i
    simp only [mem_inter, mem_slots]
  have hs := card_union_add_card_inter (slots m p) (slots m q)
  rw [← hU, ← hI] at hs
  omega

private lemma overlap_le_gaps {m : ℕ} (hm : 0 < m) {p q : ℕ → Prop}
    (hp : ∀ i j, i ≡ j [MOD m] → (p i ↔ p j))
    (hq : ∀ i j, i ≡ j [MOD m] → (q i ↔ q j))
    (hpp : ∀ i, ¬ (p i ∧ p (i + 1))) (hqq : ∀ i, ¬ (q i ∧ q (i + 1)))
    (hpq : ∀ i, ¬ (p i ∧ q (i + 2))) (hqp : ∀ i, ¬ (q i ∧ p (i + 2))) :
    2 * (slots m (fun i => p i ∧ q i)).card ≤ (slots m (fun i => ¬ p i ∧ ¬ q i)).card := by
  let gap (i : ℕ) := ¬ p i ∧ ¬ q i
  let both (i : ℕ) := p i ∧ q i
  have hg (i j : ℕ) (h : i ≡ j [MOD m]) : gap i ↔ gap j := by simp only [gap, hp _ _ h, hq _ _ h]
  have hb (i j : ℕ) (h : i ≡ j [MOD m]) : both i ↔ both j := by simp only [both, hp _ _ h, hq _ _ h]
  have gshift : (slots m (fun i => gap (i + 2))).card = (slots m gap).card := by
    simpa only [Nat.add_comm] using slots_shift hm gap hg 2
  have bshift : (slots m (fun i => both (i + 1))).card = (slots m both).card := by
    simpa only [Nat.add_comm] using slots_shift hm both hb 1
  have f₁ (i : ℕ) (h : both i) : gap (i + 1) :=
    ⟨fun h' => hpp i ⟨h.1, h'⟩, fun h' => hqq i ⟨h.2, h'⟩⟩
  have f₂ (i : ℕ) (h : both i) : gap (i + 2) :=
    ⟨fun h' => hqp i ⟨h.2, h'⟩, fun h' => hpq i ⟨h.1, h'⟩⟩
  have hsub : slots m (fun i => both i ∨ both (i + 1)) ⊆ slots m (fun i => gap (i + 2)) := by
    apply slots_mono
    rintro i (h | h)
    · exact f₂ i h
    · simpa only [show i + 1 + 1 = i + 2 by omega] using f₁ (i + 1) h
  have hsum' := card_le_card hsub
  rw [← slots_disjoint (fun i h => (f₁ i h.1).1 h.2.1), bshift, gshift] at hsum'
  change 2 * (slots m both).card ≤ (slots m gap).card
  omega

set_option maxHeartbeats 1200000 in
private lemma disjoint_of_two_neighbor_deficits {m : ℕ} (hm : 7 ≤ m) {p q : ℕ → Prop}
    (hp : ∀ i j, i ≡ j [MOD m] → (p i ↔ p j))
    (hq : ∀ i j, i ≡ j [MOD m] → (q i ↔ q j))
    (hpp : ∀ i, ¬ (p i ∧ p (i + 1))) (hqq : ∀ i, ¬ (q i ∧ q (i + 1)))
    (hpq : ∀ i, ¬ (p i ∧ q (i + 2))) (hqp : ∀ i, ¬ (q i ∧ p (i + 2)))
    (hcount : (slots m p).card + (slots m q).card = m - 2) :
    ∀ i, ¬ (p i ∧ q i) := by
  classical
  let gap (i : ℕ) := ¬ p i ∧ ¬ q i
  let both (i : ℕ) := p i ∧ q i
  have hg (i j : ℕ) (h : i ≡ j [MOD m]) : gap i ↔ gap j := by simp only [gap, hp _ _ h, hq _ _ h]
  have hb (i j : ℕ) (h : i ≡ j [MOD m]) : both i ↔ both j := by simp only [both, hp _ _ h, hq _ _ h]
  have hsum := gap_count_with_overlap (m := m) p q
  change (slots m gap).card + (slots m p).card + (slots m q).card = m + (slots m both).card at hsum
  have hsum' := overlap_le_gaps (by omega : 0 < m) hp hq hpp hqq hpq hqp
  change 2 * (slots m both).card ≤ (slots m gap).card at hsum'
  have f₁ (i : ℕ) (h : both i) : gap (i + 1) :=
    ⟨fun h' => hpp i ⟨h.1, h'⟩, fun h' => hqq i ⟨h.2, h'⟩⟩
  have f₂ (i : ℕ) (h : both i) : gap (i + 2) :=
    ⟨fun h' => hqp i ⟨h.2, h'⟩, fun h' => hpq i ⟨h.1, h'⟩⟩
  have b₁ (i : ℕ) (h : both (i + 1)) : gap i :=
    ⟨fun h' => hpp i ⟨h', h.1⟩, fun h' => hqq i ⟨h', h.2⟩⟩
  have b₂ (i : ℕ) (h : both (i + 2)) : gap i :=
    ⟨fun h' => hpq i ⟨h', h.2⟩, fun h' => hqp i ⟨h', h.1⟩⟩
  have hbcard : (slots m both).card ≤ 2 := by omega
  intro s hs
  let S := slots m (fun j => gap (s + j))
  have hS : S.card ≤ 4 := (slots_shift (by omega) gap hg s).trans_le (by omega)
  let i₁ : Fin m := ⟨1, by omega⟩
  let i₂ : Fin m := ⟨2, by omega⟩
  let i₃ : Fin m := ⟨m - 2, by omega⟩
  let i₄ : Fin m := ⟨m - 1, by omega⟩
  have hper : both (s + m) := (hb _ _ (Nat.add_modulus_modEq_iff.mpr Nat.ModEq.rfl)).mpr hs
  have hs₃ : gap (s + (m - 2)) := b₂ _ (by rwa [show s + (m - 2) + 2 = s + m by omega])
  have hs₄ : gap (s + (m - 1)) := b₁ _ (by rwa [show s + (m - 1) + 1 = s + m by omega])
  let T : Finset (Fin m) := {i₁, i₂, i₃, i₄}
  have hT : T ⊆ S := by
    intro j hj
    simp only [T, mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact mem_slots.mpr (f₁ s hs)
    · exact mem_slots.mpr (f₂ s hs)
    · exact mem_slots.mpr hs₃
    · exact mem_slots.mpr hs₄
  have neq (i j : Fin m) (h : i.val ≠ j.val) : i ≠ j := fun he => h (congrArg Fin.val he)
  have h12 := neq i₁ i₂ (by dsimp [i₁, i₂]; omega)
  have h13 := neq i₁ i₃ (by dsimp [i₁, i₃]; omega)
  have h14 := neq i₁ i₄ (by dsimp [i₁, i₄]; omega)
  have h23 := neq i₂ i₃ (by dsimp [i₂, i₃]; omega)
  have h24 := neq i₂ i₄ (by dsimp [i₂, i₄]; omega)
  have h34 := neq i₃ i₄ (by dsimp [i₃, i₄]; omega)
  have hTcard : T.card = 4 := by simp [T, card_insert_of_notMem, h12, h13, h14, h23, h24, h34]
  have hTS := eq_of_subset_of_card_le hT (hTcard.symm ▸ hS)
  have hScard : S.card = 4 := hTS ▸ hTcard
  have hcard : 2 ≤ (slots m (fun j => both (s + j))).card := by
    rw [slots_shift (by omega) both hb s]
    have hh := slots_shift (by omega) gap hg s
    change S.card = (slots m gap).card at hh
    omega
  obtain ⟨j, hj, hj₀⟩ := Finset.exists_mem_ne hcard (⟨0, by omega⟩ : Fin m)
  have hjz : j.val ≠ 0 := fun h => hj₀ (Fin.ext h)
  have hj' : both (s + j.val) := mem_slots.mp hj
  have hnot : j ∉ T := fun ht => (mem_slots.mp (hTS ▸ ht)).1 hj'.1
  have no (i : Fin m) (hi : i ∈ T) : j.val ≠ i.val := fun he => hnot (Fin.ext he ▸ hi)
  have h₁ := no i₁ (by simp [T])
  have h₂ := no i₂ (by simp [T])
  have h₃ := no i₃ (by simp [T])
  have h₄ := no i₄ (by simp [T])
  dsimp [i₁, i₂, i₃, i₄] at h₁ h₂ h₃ h₄
  have hjlt := j.isLt
  have hleft : (⟨j.val - 1, by omega⟩ : Fin m) ∈ T := by
    rw [hTS]
    apply mem_slots.mpr
    exact b₁ (s + (j.val - 1)) (by rwa [show s + (j.val - 1) + 1 = s + j.val by omega])
  have hright : (⟨j.val + 1, by omega⟩ : Fin m) ∈ T := by
    rw [hTS]
    apply mem_slots.mpr
    simpa only [Fin.val_mk, Nat.add_assoc] using f₁ _ hj'
  have hvals (i : Fin m) (hi : i ∈ T) :
      i.val = 1 ∨ i.val = 2 ∨ i.val = m - 2 ∨ i.val = m - 1 := by
    simp only [T, mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> simp [i₁, i₂, i₃, i₄]
  have hl := hvals _ hleft
  have hr := hvals _ hright
  change j.val - 1 = 1 ∨ j.val - 1 = 2 ∨ j.val - 1 = m - 2 ∨ j.val - 1 = m - 1 at hl
  change j.val + 1 = 1 ∨ j.val + 1 = 2 ∨ j.val + 1 = m - 2 ∨ j.val + 1 = m - 1 at hr
  omega

private lemma CycleOrder.gap_count_add_degrees [Fintype V] [DecidableRel G.Adj]
    {m : ℕ} (C : CycleOrder G m) (hn : Fintype.card V = m + 2)
    {a b : V} (ha : ∀ i, a ≠ C.vertex i) (hb : ∀ i, b ≠ C.vertex i) (hab : G.Adj a b)
    (hdisj : ∀ i, ¬ (G.Adj a (C.atIndex i) ∧ G.Adj b (C.atIndex i))) :
    (slots m (fun i => ¬ G.Adj a (C.atIndex i) ∧ ¬ G.Adj b (C.atIndex i))).card +
      G.degree a + G.degree b = m + 2 := by
  have hpc := C.outside_neighbor_count hn ha hb hab
  have hqc := C.outside_neighbor_count hn hb ha hab.symm
  have hcover := slots_disjoint (m := m) hdisj
  have hcompl := slots_complement (m := m) (fun i => G.Adj a (C.atIndex i) ∨ G.Adj b (C.atIndex i))
  simp only [not_or] at hcompl
  omega

set_option maxHeartbeats 1500000 in
private lemma overlap_at_most_one {m : ℕ} (hm : 10 ≤ m) {p q : ℕ → Prop}
    (hp : ∀ i j, i ≡ j [MOD m] → (p i ↔ p j))
    (hq : ∀ i j, i ≡ j [MOD m] → (q i ↔ q j))
    (hpp : ∀ i, ¬ (p i ∧ p (i + 1))) (hqq : ∀ i, ¬ (q i ∧ q (i + 1)))
    (hpq : ∀ i, ¬ (p i ∧ q (i + 2))) (hqp : ∀ i, ¬ (q i ∧ p (i + 2)))
    (hcount : (slots m p).card + (slots m q).card = m - 3) :
    (slots m (fun i => p i ∧ q i)).card ≤ 1 := by
  classical
  let gap (i : ℕ) := ¬ p i ∧ ¬ q i
  let both (i : ℕ) := p i ∧ q i
  let paired (i : ℕ) := both (i + 1) ∨ both (i + 2)
  let extra (i : ℕ) := gap i ∧ ¬ paired i
  have hg (i j : ℕ) (h : i ≡ j [MOD m]) : gap i ↔ gap j := by simp only [gap, hp _ _ h, hq _ _ h]
  have hb (i j : ℕ) (h : i ≡ j [MOD m]) : both i ↔ both j := by simp only [both, hp _ _ h, hq _ _ h]
  have hx (i j : ℕ) (h : i ≡ j [MOD m]) : extra i ↔ extra j := by
    simp only [extra, hg _ _ h, paired, hb _ _ (h.add Nat.ModEq.rfl)]
  have f₁ (i : ℕ) (h : both i) : gap (i + 1) :=
    ⟨fun h' => hpp i ⟨h.1, h'⟩, fun h' => hqq i ⟨h.2, h'⟩⟩
  have f₂ (i : ℕ) (h : both i) : gap (i + 2) :=
    ⟨fun h' => hqp i ⟨h.2, h'⟩, fun h' => hpq i ⟨h.1, h'⟩⟩
  have b₁ (i : ℕ) (h : both (i + 1)) : gap i :=
    ⟨fun h' => hpp i ⟨h', h.1⟩, fun h' => hqq i ⟨h', h.2⟩⟩
  have b₂ (i : ℕ) (h : both (i + 2)) : gap i :=
    ⟨fun h' => hpq i ⟨h', h.2⟩, fun h' => hqp i ⟨h', h.1⟩⟩
  have hcnt := gap_count_with_overlap (m := m) p q
  change (slots m gap).card + (slots m p).card + (slots m q).card = m + (slots m both).card at hcnt
  have hpair : (slots m paired).card = 2 * (slots m both).card := by
    change (slots m (fun i => both (i + 1) ∨ both (i + 2))).card = _
    rw [← slots_disjoint (fun i h => (f₁ (i + 1) h.1).1 h.2.1)]
    have shift (d : ℕ) : (slots m (fun i => both (i + d))).card = (slots m both).card := by
      simpa only [Nat.add_comm] using slots_shift (by omega) both hb d
    rw [shift, shift]
    omega
  have hsplit : 2 * (slots m both).card + (slots m extra).card = (slots m gap).card := by
    have dis : ∀ i, ¬ (paired i ∧ extra i) := fun i h => h.2.2 h.1
    have he : slots m (fun i => paired i ∨ extra i) = slots m gap := by
      ext i
      simp only [mem_slots, extra]
      have h : paired i → gap i := by
        rintro (h | h)
        · exact b₁ i h
        · exact b₂ i h
      tauto
    rw [← hpair, slots_disjoint dis, he]
  by_contra! hbig
  change 2 ≤ (slots m both).card at hbig
  obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < (slots m both).card)
  let s := i.val
  have hs : both s := mem_slots.mp hi
  have nonempty (t : ℕ) (ht : extra t) : 0 < (slots m extra).card := by
    apply card_pos.mpr
    exact ⟨⟨t % m, Nat.mod_lt _ (by omega)⟩, mem_slots.mpr ((hx _ _ (Nat.mod_modEq t m)).mpr ht)⟩
  by_cases hthree : (slots m both).card = 3
  · have step (t : ℕ) (ht : both t) : both (t + 3) := by
      by_contra hn
      have h : extra (t + 1) := ⟨f₁ t ht, fun hx' => hx'.elim (fun h => (f₂ t ht).1 h.1) hn⟩
      have := nonempty _ h
      omega
    let O := slots m (fun j => both (s + j))
    have hO : O.card = 3 := (slots_shift (by omega) both hb s).trans hthree
    let j₀ : Fin m := ⟨0, by omega⟩
    let j₁ : Fin m := ⟨3, by omega⟩
    let j₂ : Fin m := ⟨6, by omega⟩
    let j₃ : Fin m := ⟨9, by omega⟩
    have hsub : {j₀, j₁, j₂, j₃} ⊆ O := by
      intro j hj
      simp only [mem_insert, mem_singleton] at hj
      have hs₁ := step s hs
      have hs₂ := step (s + 3) hs₁
      have hs₃ := step (s + 3 + 3) hs₂
      rcases hj with rfl | rfl | rfl | rfl
      · exact mem_slots.mpr (by simpa only [j₀, Fin.val_mk, add_zero] using hs)
      · exact mem_slots.mpr hs₁
      · exact mem_slots.mpr hs₂
      · exact mem_slots.mpr hs₃
    have hcard : ({j₀, j₁, j₂, j₃} : Finset (Fin m)).card = 4 := by
      simp [card_insert_of_notMem, j₀, j₁, j₂, j₃, Fin.ext_iff]
    have := card_le_card hsub
    omega
  have htwo : (slots m both).card = 2 := by omega
  have choose : ∃ t, both t ∧ ¬ both (t + 3) ∧ ¬ both (t + 4) := by
    by_cases h : both (s + 3) ∨ both (s + 4)
    · obtain ⟨d, hd, ht⟩ : ∃ d : ℕ, (d = 3 ∨ d = 4) ∧ both (s + d) :=
        h.elim (fun h => ⟨3, Or.inl rfl, h⟩) (fun h => ⟨4, Or.inr rfl, h⟩)
      let O := slots m (fun j => both (s + j))
      have hO : O.card = 2 := (slots_shift (by omega) both hb s).trans htwo
      let i₀ : Fin m := ⟨0, by omega⟩
      let i₁ : Fin m := ⟨d, by omega⟩
      have hne : i₀ ≠ i₁ := fun he => by have : 0 = d := congrArg Fin.val he; omega
      have hsub : {i₀, i₁} ⊆ O := by
        intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · exact mem_slots.mpr (by simpa only [i₀, Fin.val_mk, add_zero] using hs)
        · exact (mem_singleton.mp hi).symm ▸ mem_slots.mpr ht
      have hEq : ({i₀, i₁} : Finset (Fin m)) = O := eq_of_subset_of_card_le hsub (by simp [hO, hne])
      have unique (j : ℕ) (hj : j < m) (hj' : both (s + j)) : j = 0 ∨ j = d := by
        have hmem : (⟨j, hj⟩ : Fin m) ∈ O := mem_slots.mpr hj'
        rw [← hEq] at hmem
        simpa [i₀, i₁, Fin.ext_iff] using hmem
      have no (k : ℕ) (hk : k = 3 ∨ k = 4) : ¬ both (s + d + k) := by
        intro h'
        have hh := unique (d + k) (by omega) (by simpa only [Nat.add_assoc] using h')
        omega
      exact ⟨s + d, ht, no 3 (Or.inl rfl), no 4 (Or.inr rfl)⟩
    · exact ⟨s, hs, fun h' => h (Or.inl h'), fun h' => h (Or.inr h')⟩
  obtain ⟨t, ht, h₃, h₄⟩ := choose
  have h₁ : extra (t + 1) := ⟨f₁ t ht, fun h => h.elim (fun h => (f₂ t ht).1 h.1) h₃⟩
  have h₂ : extra (t + 2) := ⟨f₂ t ht, fun h => h.elim h₃ h₄⟩
  have hsmall : (slots m (fun j => extra (t + j))).card ≤ 1 :=
    (slots_shift (by omega) extra hx t).trans_le (by omega)
  have := slots_small hsmall (by omega : 1 < m) (by omega : 2 < m) h₁ h₂
  omega

private lemma CycleOrder.disjoint_neighbors_of_degree_sum [Fintype V] [DecidableRel G.Adj]
    {m : ℕ} (C : CycleOrder G m) (hm : 7 ≤ m) (hn : Fintype.card V = m + 2)
    {a b : V} (ha : ∀ i, a ≠ C.vertex i) (hb : ∀ i, b ≠ C.vertex i) (hab : G.Adj a b)
    (hmiss : m + 1 ∉ G.cycleLengths) (hs : G.degree a + G.degree b = m) :
    ∀ i, ¬ (G.Adj a (C.atIndex i) ∧ G.Adj b (C.atIndex i)) := by
  have hpc := C.outside_neighbor_count hn ha hb hab
  have hqc := C.outside_neighbor_count hn hb ha hab.symm
  exact disjoint_of_two_neighbor_deficits hm
    (fun _ _ h => by simp only [C.atIndex_congr h]) (fun _ _ h => by simp only [C.atIndex_congr h])
    (C.not_consecutive_neighbors (by omega) hmiss ha) (C.not_consecutive_neighbors (by omega) hmiss hb)
    (C.not_cross_neighbors (by omega) hmiss hab ha hb) (C.not_cross_neighbors (by omega) hmiss hab.symm hb ha)
    (by omega)

private lemma CycleOrder.no_same_side_if_one_gap
    {m : ℕ} (C : CycleOrder G m) (hm : 7 ≤ m) {b : V} (hb : ∀ i, b ≠ C.vertex i)
    (hmiss : m + 1 ∉ G.cycleLengths) {r : ℕ → Prop}
    (hr : ∀ i j, i ≡ j [MOD m] → (r i ↔ r j)) (halt : ∀ i, r (i + 1) ↔ ¬ r i)
    (nd : ∀ i, ¬ G.Adj (C.atIndex i) (C.atIndex (i + 2)))
    (hgap : (slots m (fun i => ¬ r i ∧ ¬ G.Adj b (C.atIndex i))).card ≤ 1)
    (s d : ℕ) (hd : 0 < d) (hdm : d < m)
    (hu : r s) (hv : r (s + d)) : ¬ G.Adj (C.atIndex s) (C.atIndex (s + d)) := by
  intro hc
  have hper : r (s + m) := (hr _ _ (Nat.add_modulus_modEq_iff.mpr Nat.ModEq.rfl)).mpr hu
  have hd₂ : 3 ≤ d := by
    by_contra! h
    rcases show d = 1 ∨ d = 2 by omega with rfl | rfl
    · exact (halt s).mp hv hu
    · exact nd s hc
  have hd₃ : d + 3 ≤ m := by
    by_contra! h
    rcases show d + 1 = m ∨ d + 2 = m by omega with he | he
    · exact (halt (s + d)).mp (by rwa [Nat.add_assoc, he]) hv
    · apply nd (s + d)
      rw [Nat.add_assoc, he, C.period]
      exact hc.symm
  let q (i : ℕ) := G.Adj b (C.atIndex i)
  let gap (i : ℕ) := ¬ r i ∧ ¬ q i
  have card : (slots m (fun i => gap (s + i))).card ≤ 1 := (slots_shift C.positive gap
    (fun _ _ h => by simp only [gap, q, hr _ _ h, C.atIndex_congr h]) s).trans_le hgap
  have f : ¬ q (s + 1) ∨ ¬ q (s + (d + 1)) := by
    by_contra! h
    exact hmiss (C.cycle_via_successors (by omega) hb hd hdm hc h.1
      (by simpa only [Nat.add_assoc] using h.2))
  have b : ¬ q (s + (d - 1)) ∨ ¬ q (s + (m - 1)) := by
    by_contra! h
    exact hmiss (C.cycle_via_predecessors (by omega) hb hd hdm hc h.1 h.2)
  have neg_f₁ : ¬ r (s + 1) := fun h => (halt s).mp h hu
  have neg_f₂ : ¬ r (s + (d + 1)) := fun h => (halt (s + d)).mp (by simpa only [Nat.add_assoc] using h) hv
  have neg_b₁ : ¬ r (s + (d - 1)) := fun h =>
    (halt (s + (d - 1))).mp (by simpa only [show s + (d - 1) + 1 = s + d by omega] using hv) h
  have neg_b₂ : ¬ r (s + (m - 1)) := fun h =>
    (halt (s + (m - 1))).mp (by simpa only [show s + (m - 1) + 1 = s + m by omega] using hper) h
  rcases f with hf | hf <;> rcases b with hb' | hb'
  · have := slots_small card (by omega : 1 < m) (by omega : d - 1 < m) ⟨neg_f₁, hf⟩ ⟨neg_b₁, hb'⟩
    omega
  · have := slots_small card (by omega : 1 < m) (by omega : m - 1 < m) ⟨neg_f₁, hf⟩ ⟨neg_b₂, hb'⟩
    omega
  · have := slots_small card (by omega : d + 1 < m) (by omega : d - 1 < m) ⟨neg_f₂, hf⟩ ⟨neg_b₁, hb'⟩
    omega
  · have := slots_small card (by omega : d + 1 < m) (by omega : m - 1 < m) ⟨neg_f₂, hf⟩ ⟨neg_b₂, hb'⟩
    omega

private lemma CycleOrder.rotate_after_two_gaps {m : ℕ} (C : CycleOrder G m) (hm : 7 ≤ m)
    {a b : V} (hcard : (slots m (fun i => ¬ G.Adj a (C.atIndex i) ∧ ¬ G.Adj b (C.atIndex i))).card = 2)
    {s : ℕ} (h₁ : ¬ G.Adj a (C.atIndex s) ∧ ¬ G.Adj b (C.atIndex s))
    (h₂ : ¬ G.Adj a (C.atIndex (s + 1)) ∧ ¬ G.Adj b (C.atIndex (s + 1))) :
    ∀ i < m, (¬ G.Adj a ((C.rotate (s + 2)).atIndex i) ∧ ¬ G.Adj b ((C.rotate (s + 2)).atIndex i)) ↔
      i = m - 2 ∨ i = m - 1 := by
  classical
  let gap (i : ℕ) := ¬ G.Adj a (C.atIndex i) ∧ ¬ G.Adj b (C.atIndex i)
  let S := slots m (fun i => gap (s + 2 + i))
  let i₁ : Fin m := ⟨m - 2, by omega⟩
  let i₂ : Fin m := ⟨m - 1, by omega⟩
  have hS : S.card = 2 := (slots_shift C.positive gap
    (fun _ _ h => by simp only [gap, C.atIndex_congr h]) (s + 2)).trans hcard
  have hs₁ : i₁ ∈ S := mem_slots.mpr (by
    simpa only [gap, i₁, Fin.val_mk, show s + 2 + (m - 2) = s + m by omega, C.period] using h₁)
  have hs₂ : i₂ ∈ S := mem_slots.mpr (by
    simpa only [gap, i₂, Fin.val_mk, show s + 2 + (m - 1) = s + 1 + m by omega, C.period] using h₂)
  have hne : i₁ ≠ i₂ := fun h => by have h' : m - 2 = m - 1 := congrArg Fin.val h; omega
  have hEq : ({i₁, i₂} : Finset (Fin m)) = S := eq_of_subset_of_card_le
    (by intro i hi; rcases mem_insert.mp hi with rfl | hi; exacts [hs₁, (mem_singleton.mp hi).symm ▸ hs₂])
    (by simp [hS, hne])
  intro i hi
  rw [C.rotate_atIndex]
  change gap (s + 2 + i) ↔ _
  rw [← slots_mk (p := fun j => gap (s + 2 + j)) hi]
  change (⟨i, hi⟩ ∈ S) ↔ _
  rw [← hEq]
  simp [i₁, i₂, Fin.ext_iff]

private lemma alternating_on_prefix {p q : ℕ → Prop} {k : ℕ}
    (hmark : ∀ i < k, p i ∨ q i) (hdisj : ∀ i, ¬ (p i ∧ q i))
    (hpp : ∀ i, ¬ (p i ∧ p (i + 1))) (hqq : ∀ i, ¬ (q i ∧ q (i + 1))) :
    ∀ i < k, (p i ↔ (p 0 ↔ i % 2 = 0)) ∧ (q i ↔ ¬ (p 0 ↔ i % 2 = 0)) := by
  intro i
  induction i with
  | zero =>
    intro hi
    have hd := hdisj 0
    have hm := hmark 0 hi
    norm_num
    tauto
  | succ i ih =>
    intro hi
    have hp := (ih (by omega)).1
    have hq (j : ℕ) (hj : j < k) : q j ↔ ¬ p j :=
      ⟨fun h h' => hdisj j ⟨h', h⟩, fun h => (hmark j hj).resolve_left h⟩
    have ht : p (i + 1) ↔ ¬ p i :=
      ⟨fun h h' => hpp i ⟨h', h⟩,
        fun h => (hmark (i + 1) hi).resolve_right (fun h' => hqq i ⟨(hq i (by omega)).mpr h, h'⟩)⟩
    have hpar : (i + 1) % 2 = 0 ↔ ¬ i % 2 = 0 := by omega
    change (p (i + 1) ↔ (p 0 ↔ (i + 1) % 2 = 0)) ∧ (q (i + 1) ↔ ¬ (p 0 ↔ (i + 1) % 2 = 0))
    rw [hq (i + 1) hi, ht, hp, hpar]
    by_cases h : p 0 <;> simp [h]

set_option maxHeartbeats 1400000 in
private lemma CycleOrder.prespanning_of_even_with_final_gaps [Fintype V]
    {m : ℕ} (C : CycleOrder G m) (hm : 7 ≤ m) (hn : Fintype.card V = m + 2)
    (he : m % 2 = 0) {a b : V} (ha : ∀ i, a ≠ C.vertex i) (hb : ∀ i, b ≠ C.vertex i) (hab : G.Adj a b)
    (hmiss : m + 1 ∉ G.cycleLengths) (ht : 3 ∈ G.cycleLengths)
    (hdisj : ∀ i, ¬ (G.Adj a (C.atIndex i) ∧ G.Adj b (C.atIndex i)))
    (hg : ∀ i < m, (¬ G.Adj a (C.atIndex i) ∧ ¬ G.Adj b (C.atIndex i)) ↔ i = m - 2 ∨ i = m - 1) :
    False := by
  let p (i : ℕ) := G.Adj a (C.atIndex i)
  let q (i : ℕ) := G.Adj b (C.atIndex i)
  let r (i : ℕ) := p 0 ↔ i % 2 = 0
  have hmod (i j : ℕ) (h : i ≡ j [MOD m]) : r i ↔ r j := by
    have h₂ : i % 2 = j % 2 := h.of_dvd (by exact Nat.dvd_of_mod_eq_zero he)
    simp only [r, h₂]
  have alt (i : ℕ) : r (i + 1) ↔ ¬ r i := by
    have hpar : (i + 1) % 2 = 0 ↔ ¬ i % 2 = 0 := by omega
    unfold r
    rw [hpar]
    tauto
  have hmark (i : ℕ) (hi : i < m - 2) : p i ∨ q i := by
    by_contra! h
    have h' := (hg i (by omega)).mp h
    omega
  have hp (i j : ℕ) (h : i ≡ j [MOD m]) : p i ↔ p j := by simp only [p, C.atIndex_congr h]
  have hq (i j : ℕ) (h : i ≡ j [MOD m]) : q i ↔ q j := by simp only [q, C.atIndex_congr h]
  have hpp := C.not_consecutive_neighbors (by omega) hmiss ha
  have hqq := C.not_consecutive_neighbors (by omega) hmiss hb
  have pref (i : ℕ) (hi : i < m - 2) : (p i ↔ r i) ∧ (q i ↔ ¬ r i) :=
    alternating_on_prefix hmark hdisj hpp hqq i hi
  have colors (i : ℕ) : (p i → r i) ∧ (q i → ¬ r i) := by
    have hm₀ := C.positive
    have h := Nat.mod_modEq i m
    rw [← hp _ _ h, ← hq _ _ h, ← hmod _ _ h]
    have hi := Nat.mod_lt i hm₀
    by_cases hj : i % m < m - 2
    · exact ⟨(pref _ hj).1.mp, (pref _ hj).2.mp⟩
    · have h' := (hg _ hi).mpr (by omega)
      exact ⟨fun h => (h'.1 h).elim, fun h => (h'.2 h).elim⟩
  have holes (r' : ℕ → Prop) (q' : ℕ → Prop) (h₁ : ∀ i < m - 2, ¬ r' i → q' i)
      (h₂ : ¬ (r' (m - 2) ↔ r' (m - 1))) :
      (slots m (fun i => ¬ r' i ∧ ¬ q' i)).card ≤ 1 := by
    classical
    let S := slots m (fun i => ¬ r' i ∧ ¬ q' i)
    by_cases h : r' (m - 2)
    · have sub : S ⊆ {⟨m - 1, by omega⟩} := by
        intro i hi
        have hmem := mem_slots.mp hi
        have hil := i.isLt
        have h₃ : ¬ i.val < m - 2 := fun hit => hmem.2 (h₁ i hit hmem.1)
        have h₄ : i.val ≠ m - 2 := fun hit => hmem.1 (hit.symm ▸ h)
        exact mem_singleton.mpr (Fin.ext (by change i.val = m - 1; omega))
      exact (card_le_card sub).trans (by simp)
    · have h' : r' (m - 1) := Classical.byContradiction fun h' => h₂ ⟨fun hi => (h hi).elim, fun hi => (h' hi).elim⟩
      have sub : S ⊆ {⟨m - 2, by omega⟩} := by
        intro i hi
        have hmem := mem_slots.mp hi
        have hil := i.isLt
        have h₃ : ¬ i.val < m - 2 := fun hit => hmem.2 (h₁ i hit hmem.1)
        have h₄ : i.val ≠ m - 1 := fun hit => hmem.1 (hit.symm ▸ h')
        exact mem_singleton.mpr (Fin.ext (by change i.val = m - 2; omega))
      exact (card_le_card sub).trans (by simp)
  have hlast : r (m - 1) ↔ ¬ r (m - 2) := by
    simpa only [show m - 2 + 1 = m - 1 by omega] using alt (m - 2)
  have hqgap := holes r q (fun i hi => (pref i hi).2.mpr) (by rw [hlast]; tauto)
  have hpgap := holes (fun i => ¬ r i) p (fun i hi h => (pref i hi).1.mpr (not_not.mp h)) (by rw [hlast]; tauto)
  have hpq := C.not_cross_neighbors (by omega) hmiss hab ha hb
  have hqp := C.not_cross_neighbors (by omega) hmiss hab.symm hb ha
  have hgap : (slots m (fun i => ¬ p i ∧ ¬ q i)).card ≤ 2 := by
    classical
    have hsub : slots m (fun i => ¬ p i ∧ ¬ q i) ⊆ {⟨m - 2, by omega⟩, ⟨m - 1, by omega⟩} := by
      intro i hi
      have h := (hg i i.isLt).mp (mem_slots.mp hi)
      rcases h with h | h
      · exact mem_insert.mpr (Or.inl (Fin.ext h))
      · exact mem_insert_of_mem (mem_singleton.mpr (Fin.ext h))
    exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp))
  have hins : 3 ≤ (slots m (fun i => oppositeAt p q i (i + 1))).card := by
    have h := (insertion_and_exchange_counts C.positive hp hq hpp hqq hpq hqp).1
    change m ≤ (slots m (fun i => oppositeAt p q i (i + 1))).card + 2 * (slots m (fun i => ¬ p i ∧ ¬ q i)).card at h
    omega
  have nd := C.no_shortcut_with_insertions ha hb hab hmiss hins
  apply C.triangle_free_of_colored_cycle hn ha hb hab r (fun i => (colors i).1) (fun i => (colors i).2) _ ht
  intro s d hd hdm hc h
  by_cases hs : r s
  · exact C.no_same_side_if_one_gap hm hb hmiss hmod alt nd hqgap s d hd hdm hs (h.mp hs) hc
  · exact C.no_same_side_if_one_gap hm ha hmiss
      (r := fun i => ¬ r i) (fun i j heq => (hmod i j heq).not) (fun i => by rw [alt, not_not])
      nd hpgap s d hd hdm hs (fun ht' => hs (h.mpr ht')) hc

private lemma CycleOrder.degree_bound_from_omissions [Fintype V] [DecidableRel G.Adj]
    {m : ℕ} (C : CycleOrder G m) (hn : Fintype.card V = m + 2)
    {a b u : V} (ha : ∀ i, a ≠ C.vertex i) (hb : ∀ i, b ≠ C.vertex i) (hab : a ≠ b)
    (h₁ : ¬ G.Adj a u) (h₂ : ¬ G.Adj b u) (S : Finset V)
    (h : ∀ i : Fin m, G.Adj u (C.atIndex i) → C.atIndex i ∈ S) :
    G.degree u ≤ S.card := by
  have hsub : G.neighborFinset u ⊆ S := by
    intro x hx
    have hadj := (G.mem_neighborFinset u x).mp hx
    rcases C.outside_cases hn ha hb hab x with rfl | rfl | ⟨i, rfl⟩
    · exact (h₁ hadj.symm).elim
    · exact (h₂ hadj.symm).elim
    · exact h i hadj
  simpa only [G.card_neighborFinset_eq_degree] using card_le_card hsub

private lemma CycleOrder.degree_le_two_from_omissions [Fintype V] [DecidableRel G.Adj]
    {m : ℕ} (C : CycleOrder G m) (hn : Fintype.card V = m + 2)
    {a b u v w : V} (ha : ∀ i, a ≠ C.vertex i) (hb : ∀ i, b ≠ C.vertex i) (hab : a ≠ b)
    (h₁ : ¬ G.Adj a u) (h₂ : ¬ G.Adj b u)
    (h : ∀ i : Fin m, G.Adj u (C.atIndex i) → C.atIndex i = v ∨ C.atIndex i = w) :
    G.degree u ≤ 2 := by
  classical
  have hd := C.degree_bound_from_omissions hn ha hb hab h₁ h₂ {v, w}
    (fun i hi => by simpa only [mem_insert, mem_singleton] using h i hi)
  exact hd.trans ((card_insert_le v ({w} : Finset V)).trans (by simp))

set_option maxHeartbeats 1800000 in
private lemma CycleOrder.prespanning_of_odd_with_final_gaps [Fintype V] [DecidableRel G.Adj]
    {m : ℕ} (C : CycleOrder G m) (hm : 7 ≤ m) (hn : Fintype.card V = m + 2)
    (he : m % 2 = 1) {a b : V} (ha : ∀ i, a ≠ C.vertex i) (hb : ∀ i, b ≠ C.vertex i) (hab : G.Adj a b)
    (hmiss : m + 1 ∉ G.cycleLengths) (hdens : (m + 1) ^ 2 + 4 < 4 * G.edgeSet.ncard)
    (hM : G.degree a + G.degree b = m)
    (hmax : ∀ x y, G.Adj x y → ∀ R : CycleOrder G m, (∀ i, x ≠ R.vertex i) →
      (∀ i, y ≠ R.vertex i) → G.degree x + G.degree y ≤ G.degree a + G.degree b)
    (hdisj : ∀ i, ¬ (G.Adj a (C.atIndex i) ∧ G.Adj b (C.atIndex i)))
    (hg : ∀ i < m, (¬ G.Adj a (C.atIndex i) ∧ ¬ G.Adj b (C.atIndex i)) ↔ i = m - 2 ∨ i = m - 1)
    (ha₀ : G.Adj a (C.atIndex 0)) : False := by
  let p (i : ℕ) := G.Adj a (C.atIndex i)
  let q (i : ℕ) := G.Adj b (C.atIndex i)
  let gap (i : ℕ) := ¬ p i ∧ ¬ q i
  have hmark (i : ℕ) (hi : i < m - 2) : p i ∨ q i := by
    by_contra! h
    have h' := (hg i (by omega)).mp h
    omega
  have hp (i j : ℕ) (h : i ≡ j [MOD m]) : p i ↔ p j := by simp only [p, C.atIndex_congr h]
  have hq (i j : ℕ) (h : i ≡ j [MOD m]) : q i ↔ q j := by simp only [q, C.atIndex_congr h]
  have hpp := C.not_consecutive_neighbors (by omega) hmiss ha
  have hqq := C.not_consecutive_neighbors (by omega) hmiss hb
  have hpq := C.not_cross_neighbors (by omega) hmiss hab ha hb
  have hqp := C.not_cross_neighbors (by omega) hmiss hab.symm hb ha
  have hcnt := C.gap_count_add_degrees hn ha hb hab hdisj
  change (slots m gap).card + G.degree a + G.degree b = m + 2 at hcnt
  have hgap : (slots m gap).card = 2 := by omega
  obtain ⟨hins, hex⟩ := insertion_and_exchange_counts C.positive hp hq hpp hqq hpq hqp
  change m ≤ (slots m (fun i => oppositeAt p q i (i + 1))).card + 2 * (slots m gap).card at hins
  change (slots m (fun i => ¬ oppositeAt p q i (i + 3))).card ≤
    2 * (slots m gap).card + (slots m gap).card / 2 at hex
  rw [hgap] at hins hex
  have nd := C.no_shortcut_with_insertions ha hb hab hmiss
    (by change 3 ≤ (slots m (fun i => oppositeAt p q i (i + 1))).card; omega)
  have pref (i : ℕ) (hi : i < m - 2) : (p i ↔ i % 2 = 0) ∧ (q i ↔ i % 2 = 1) := by
    have ha₀' : p 0 := ha₀
    obtain ⟨hp', hq'⟩ := alternating_on_prefix hmark hdisj hpp hqq i hi
    rw [iff_true_left ha₀'] at hp' hq'
    exact ⟨hp', hq'.trans (by omega)⟩
  have hend : p (m - 3) := (pref _ (by omega)).1.mpr (by omega)
  have hg₁ : gap (m - 2) := (hg _ (by omega)).mpr (Or.inl rfl)
  have hg₂ : gap (m - 1) := (hg _ (by omega)).mpr (Or.inr rfl)
  have d₁ : G.degree (C.atIndex (m - 2)) ≤ 2 := by
    apply C.degree_le_two_from_omissions hn ha hb hab.ne hg₁.1 hg₁.2
      (v := C.atIndex (m - 3)) (w := C.atIndex (m - 1))
    intro i hi
    let j := i.val
    have hj : j < m := i.isLt
    change G.Adj (C.atIndex (m - 2)) (C.atIndex j) at hi
    change C.atIndex j = C.atIndex (m - 3) ∨ C.atIndex j = C.atIndex (m - 1)
    rcases show j = m - 3 ∨ j = m - 1 ∨ j = m - 2 ∨ j = 0 ∨ (1 ≤ j ∧ j ≤ m - 4) by omega with
      h | h | h | h | ⟨hj₁, hj₂⟩
    · exact Or.inl (congrArg C.atIndex h)
    · exact Or.inr (congrArg C.atIndex h)
    · exact (G.irrefl (h ▸ hi)).elim
    · exact (nd (m - 2) (by rwa [show m - 2 + 2 = 0 + m by omega, C.period, ← h])).elim
    have hc : G.Adj (C.atIndex (m - 2)) (C.atIndex (m - 2 + (j + 2))) := by
      simpa only [show m - 2 + (j + 2) = j + m by omega, C.period] using hi
    exfalso
    by_cases h : p (j - 1)
    · apply hmiss (C.cycle_via_predecessors (by omega) ha (s := m - 2) (d := j + 2)
        (by omega) (by omega) hc _ _)
      · rw [show m - 2 + (j + 2 - 1) = j - 1 + m by omega, C.period]
        exact h
      · rw [show m - 2 + (m - 1) = m - 3 + m by omega, C.period]
        exact hend
    · have hq' : q (j + 1) := (pref _ (by omega)).2.mpr (by
        have hpar : (j - 1) % 2 ≠ 0 := fun h' => h ((pref _ (by omega)).1.mpr h')
        omega)
      apply hmiss (C.cycle_via_forward_pair ha hb hab (s := m - 2) (d := j + 2) (δ := 1) (ε := 0)
        (by decide) (by omega) (by omega) hc _ _)
      · simpa only [show m - 2 + 1 + 1 = 0 + m by omega, C.period] using ha₀
      · rw [show m - 2 + (j + 2) + 1 + 0 = j + 1 + m by omega, C.period]
        exact hq'
  have d₂ : G.degree (C.atIndex (m - 1)) ≤ 2 := by
    apply C.degree_le_two_from_omissions hn ha hb hab.ne hg₂.1 hg₂.2
      (v := C.atIndex (m - 2)) (w := C.atIndex 0)
    intro i hi
    let j := i.val
    have hj : j < m := i.isLt
    change G.Adj (C.atIndex (m - 1)) (C.atIndex j) at hi
    change C.atIndex j = C.atIndex (m - 2) ∨ C.atIndex j = C.atIndex 0
    rcases show j = m - 3 ∨ j = m - 1 ∨ j = m - 2 ∨ j = 0 ∨ (1 ≤ j ∧ j ≤ m - 4) by omega with
      h | h | h | h | ⟨hj₁, hj₂⟩
    · exact (nd j (by rwa [show j + 2 = m - 1 by omega, G.adj_comm])).elim
    · exact (G.irrefl (h ▸ hi)).elim
    · exact Or.inl (congrArg C.atIndex h)
    · exact Or.inr (congrArg C.atIndex h)
    have hc : G.Adj (C.atIndex (m - 1)) (C.atIndex (m - 1 + (j + 1))) := by
      simpa only [show m - 1 + (j + 1) = j + m by omega, C.period] using hi
    exfalso
    by_cases h : p (j + 1)
    · apply hmiss (C.cycle_via_successors (by omega) ha (s := m - 1) (d := j + 1)
        (by omega) (by omega) hc _ _)
      · simpa only [show m - 1 + 1 = 0 + m by omega, C.period] using ha₀
      · rw [show m - 1 + (j + 1) + 1 = j + 1 + m by omega, C.period]
        exact h
    · have hq' : q (j - 1) := (pref _ (by omega)).2.mpr (by
        have hpar : (j + 1) % 2 ≠ 0 := fun h' => h ((pref _ (by omega)).1.mpr h')
        omega)
      apply hmiss (C.cycle_via_backward_pair hb ha hab.symm (s := m - 1) (d := j + 1) (δ := 0) (ε := 1)
        (by decide) (by omega) (by omega) hc _ _)
      · rw [show m - 1 + (j + 1 - 0 - 1) = j - 1 + m by omega, C.period]
        exact hq'
      · rw [show m - 1 + (m - 1 - 1) = m - 3 + m by omega, C.period]
        exact hend
  have hbonus : ¬ oppositeAt p q (m - 3) (m - 3 + 3) := by
    rw [show m - 3 + 3 = 0 + m by omega]
    simp only [oppositeAt, p, q, C.period]
    rintro (h | h)
    · exact hdisj 0 ⟨ha₀, h.2⟩
    · exact hdisj (m - 3) ⟨hend, h.1⟩
  have hbound := C.edge_bound_with_exchange_deficit (by omega) hn ha hb hab hmiss hM (by omega)
    (by simpa only [hM] using hmax)
    (by change 2 ≤ (slots m (fun i => oppositeAt p q i (i + 1))).card; omega)
    (B := 5) (by exact hex) (deficit := m - 2)
    (Or.inr ⟨⟨m - 3, by omega⟩, Or.inr ⟨hbonus, by
      change G.degree (C.atIndex (m - 3 + 1)) + G.degree (C.atIndex (m - 3 + 2)) + (m - 2) ≤ m + 2
      rw [show m - 3 + 1 = m - 2 by omega, show m - 3 + 2 = m - 1 by omega]
      omega⟩⟩)
  rw [show m + 2 - m = 2 by omega] at hbound
  have hsq : (m + 1) ^ 2 + 4 = m * m + 2 * m + 5 := by ring
  omega

private lemma CycleOrder.prespanning_of_degree_sum_eq [Fintype V] [DecidableRel G.Adj]
    {m : ℕ} (C : CycleOrder G m) (hm : 7 ≤ m) (hn : Fintype.card V = m + 2)
    {a b : V} (ha : ∀ i, a ≠ C.vertex i) (hb : ∀ i, b ≠ C.vertex i) (hab : G.Adj a b)
    (ht : 3 ∈ G.cycleLengths) (hdens : (m + 1) ^ 2 + 4 < 4 * G.edgeSet.ncard)
    (hM : G.degree a + G.degree b = m)
    (hmax : ∀ x y, G.Adj x y → ∀ R : CycleOrder G m, (∀ i, x ≠ R.vertex i) →
      (∀ i, y ≠ R.vertex i) → G.degree x + G.degree y ≤ G.degree a + G.degree b) :
    m + 1 ∈ G.cycleLengths := by
  by_contra hmiss
  have hdisj := C.disjoint_neighbors_of_degree_sum hm hn ha hb hab hmiss hM
  let gap (i : ℕ) := ¬ G.Adj a (C.atIndex i) ∧ ¬ G.Adj b (C.atIndex i)
  have hcnt := C.gap_count_add_degrees hn ha hb hab hdisj
  change (slots m gap).card + G.degree a + G.degree b = m + 2 at hcnt
  have hgap : (slots m gap).card = 2 := by omega
  by_cases hsep : ∀ i, ¬ (gap i ∧ gap (i + 1))
  · apply hmiss (C.prespanning_of_isolated_gaps hm hn ha hb hab ht hdisj hsep _)
    change (slots m gap).card ≤ 3 ∧ 2 * (slots m gap).card + 3 ≤ m
    omega
  push Not at hsep
  obtain ⟨s, hs₁, hs₂⟩ := hsep
  let R := C.rotate (s + 2)
  have haR (i : Fin m) : a ≠ R.vertex i := ha ⟨_, Nat.mod_lt _ C.positive⟩
  have hbR (i : Fin m) : b ≠ R.vertex i := hb ⟨_, Nat.mod_lt _ C.positive⟩
  have hdisR (i : ℕ) : ¬ (G.Adj a (R.atIndex i) ∧ G.Adj b (R.atIndex i)) := by
    simpa only [R, CycleOrder.rotate_atIndex] using hdisj (s + 2 + i)
  have hgR := C.rotate_after_two_gaps (a := a) (b := b) hm hgap hs₁ hs₂
  by_cases hpar : m % 2 = 0
  · exact R.prespanning_of_even_with_final_gaps hm hn hpar haR hbR hab hmiss ht hdisR hgR
  · have hodd : m % 2 = 1 := by omega
    have hmark : G.Adj a (R.atIndex 0) ∨ G.Adj b (R.atIndex 0) := by
      by_contra! h
      have h' := (hgR 0 (by omega)).mp h
      omega
    rcases hmark with h | h
    · exact R.prespanning_of_odd_with_final_gaps hm hn hodd haR hbR hab hmiss hdens hM hmax hdisR hgR h
    · exact R.prespanning_of_odd_with_final_gaps hm hn hodd hbR haR hab.symm hmiss hdens
        (by rwa [add_comm]) (by simpa only [add_comm] using hmax)
        (by simpa only [and_comm] using hdisR) (by simpa only [and_comm] using hgR) h

private lemma disjoint_pred_density_arithmetic {m e : ℕ} (hm : 11 ≤ m)
    (he : 4 * e ≤ m * m + m + 19) (hdens : (m + 1) ^ 2 + 4 < 4 * e) : False := by
  by_cases h : 14 ≤ m
  · have hsq : (m + 1) ^ 2 + 4 = m * m + 2 * m + 5 := by ring
    omega
  · interval_cases m <;> norm_num at he hdens <;> omega

set_option maxHeartbeats 1500000 in
private lemma alternate_of_local_markings {p q : ℕ → Prop} (i : ℕ)
    (hpp : ¬ (p i ∧ p (i + 1))) (hqq : ¬ (q i ∧ q (i + 1)))
    (hpq : ¬ (p i ∧ q (i + 2))) (hqp : ¬ (q i ∧ p (i + 2)))
    (hd : ¬ (p (i + 1) ∧ q (i + 1)))
    (hsep₁ : ¬ ((¬ p i ∧ ¬ q i) ∧ (¬ p (i + 1) ∧ ¬ q (i + 1))))
    (hsep₂ : ¬ ((¬ p (i + 1) ∧ ¬ q (i + 1)) ∧ (¬ p (i + 2) ∧ ¬ q (i + 2)))) :
    (p (i + 1) ∨ (¬ p (i + 1) ∧ ¬ q (i + 1)) ∧ q (i + 2)) ↔
      ¬ (p i ∨ (¬ p i ∧ ¬ q i) ∧ q (i + 1)) := by
  by_cases h : p i <;> by_cases h' : q i <;> tauto

private lemma parity_of_toggle {r : ℕ → Prop} {k : ℕ}
    (h : ∀ i < k, r (i + 1) ↔ ¬ r i) : ∀ i ≤ k, r i ↔ (r 0 ↔ i % 2 = 0) := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have hp : (i + 1) % 2 = 0 ↔ ¬ i % 2 = 0 := by omega
    rw [h i (by omega), ih (by omega), hp]
    tauto

set_option maxHeartbeats 1500000 in
private lemma no_failed_exchange_bracket_of_even {m : ℕ} (hm : 7 ≤ m) (he : m % 2 = 0)
    {p q : ℕ → Prop}
    (hp : ∀ i j, i ≡ j [MOD m] → (p i ↔ p j))
    (hq : ∀ i j, i ≡ j [MOD m] → (q i ↔ q j))
    (hpp : ∀ i, ¬ (p i ∧ p (i + 1))) (hqq : ∀ i, ¬ (q i ∧ q (i + 1)))
    (hpq : ∀ i, ¬ (p i ∧ q (i + 2))) (hqp : ∀ i, ¬ (q i ∧ p (i + 2)))
    (hdisj : ∀ i, ¬ (p i ∧ q i)) (hcard : (slots m (fun i => ¬ p i ∧ ¬ q i)).card ≤ 3) :
    ∀ i, ¬ oppositeAt p q i (i + 3) → (¬ p i ∧ ¬ q i) ∨ (¬ p (i + 3) ∧ ¬ q (i + 3)) := by
  classical
  let gap (i : ℕ) := ¬ p i ∧ ¬ q i
  let color (i : ℕ) := p i ∨ gap i ∧ q (i + 1)
  have hg (i j : ℕ) (h : i ≡ j [MOD m]) : gap i ↔ gap j := by simp only [gap, hp _ _ h, hq _ _ h]
  have hc (i j : ℕ) (h : i ≡ j [MOD m]) : color i ↔ color j := by
    simp only [color, hg _ _ h, hp _ _ h, hq _ _ (h.add Nat.ModEq.rfl)]
  have colorP (i : ℕ) (h : p i) : color i := Or.inl h
  have colorQ (i : ℕ) (h : q i) : ¬ color i := by
    rintro (h' | ⟨hg', _⟩)
    · exact hdisj i ⟨h', h⟩
    · exact hg'.2 h
  intro s h
  by_contra hnot
  have h' : ¬ gap s ∧ ¬ gap (s + 3) := ⟨fun h => hnot (Or.inl h), fun h => hnot (Or.inr h)⟩
  have hs : p s ∨ q s := by simpa only [gap, not_and_or, not_not] using h'.1
  have ht : p (s + 3) ∨ q (s + 3) := by simpa only [gap, not_and_or, not_not] using h'.2
  obtain ⟨hg₁, hg₂⟩ := middle_gaps_of_failed_exchange s hpp hqq hpq hqp hs ht h
  let t := s + 3
  let S := slots m (fun j => gap (t + j))
  let v : Fin m := ⟨m - 2, by omega⟩
  let w : Fin m := ⟨m - 1, by omega⟩
  have hS : S.card ≤ 3 := (slots_shift (by omega) gap hg t).trans_le hcard
  have hv : v ∈ S := mem_slots.mpr (by
    change gap (t + (m - 2))
    rw [show t + (m - 2) = s + 1 + m by dsimp [t]; omega]
    exact (hg _ _ (Nat.add_modulus_modEq_iff.mpr Nat.ModEq.rfl)).mpr hg₁)
  have hw : w ∈ S := mem_slots.mpr (by
    change gap (t + (m - 1))
    rw [show t + (m - 1) = s + 2 + m by dsimp [t]; omega]
    exact (hg _ _ (Nat.add_modulus_modEq_iff.mpr Nat.ModEq.rfl)).mpr hg₂)
  have hvw : w ≠ v := fun h => by have : m - 1 = m - 2 := congrArg Fin.val h; omega
  have hprefix : (slots m (fun j => gap (t + j) ∧ j < m - 2)).card ≤ 1 := by
    have hsub : slots m (fun j => gap (t + j) ∧ j < m - 2) ⊆ (S.erase v).erase w := by
      intro i hi
      have h := mem_slots.mp hi
      have hn₁ : i ≠ v := fun he => by have h' : i.val = m - 2 := congrArg Fin.val he; omega
      have hn₂ : i ≠ w := fun he => by have h' : i.val = m - 1 := congrArg Fin.val he; omega
      exact mem_erase.mpr ⟨hn₂, mem_erase.mpr ⟨hn₁, mem_slots.mpr h.1⟩⟩
    have hi := card_le_card hsub
    have h₁ := card_erase_add_one hv
    have h₂ := card_erase_add_one (mem_erase.mpr ⟨hvw, hw⟩)
    omega
  have sep (j : ℕ) (hj : j + 1 < m - 2) : ¬ (gap (t + j) ∧ gap (t + (j + 1))) := by
    intro h
    have he := slots_small hprefix (by omega : j < m) (by omega : j + 1 < m)
      ⟨h.1, by omega⟩ ⟨h.2, hj⟩
    omega
  have hlast : ¬ gap (t + (m - 3)) := by
    rw [show t + (m - 3) = s + m by dsimp [t]; omega]
    exact (hg _ _ (Nat.add_modulus_modEq_iff.mpr Nat.ModEq.rfl)).not.mpr h'.1
  have step (i : ℕ) (hi : i < m - 3) : color (t + (i + 1)) ↔ ¬ color (t + i) := by
    have h₁ := sep i (by omega)
    have h₂ : ¬ (gap (t + (i + 1)) ∧ gap (t + (i + 2))) := by
      by_cases hj : i + 2 < m - 2
      · exact sep (i + 1) hj
      · exact fun h => hlast (by simpa only [show i + 1 = m - 3 by omega] using h.1)
    rw [← Nat.add_assoc] at h₁
    have h₂' : ¬ (gap (t + i + 1) ∧ gap (t + i + 2)) := by simpa only [Nat.add_assoc] using h₂
    simpa only [color, gap, Nat.add_assoc] using
      alternate_of_local_markings (t + i) (hpp _) (hqq _) (hpq _) (hqp _) (hdisj _) h₁ h₂'
  have hpar := parity_of_toggle (r := fun j => color (t + j)) (k := m - 3) step (m - 3) le_rfl
  change color (t + (m - 3)) ↔ (color (t + 0) ↔ (m - 3) % 2 = 0) at hpar
  rw [show t + (m - 3) = s + m by dsimp [t]; omega,
    hc (s + m) s (Nat.add_modulus_modEq_iff.mpr Nat.ModEq.rfl), Nat.add_zero] at hpar
  have hpar' : color s ↔ ¬ color (s + 3) := hpar.trans (by
    have hfalse : ¬ (m - 3) % 2 = 0 := by omega
    simp only [t, hfalse, iff_false])
  rcases hs with hs | hs <;> rcases ht with ht | ht
  · exact (hpar'.mp (colorP _ hs)) (colorP _ ht)
  · exact h (Or.inl ⟨hs, ht⟩)
  · exact h (Or.inr ⟨hs, ht⟩)
  · exact colorQ _ hs (hpar'.mpr (colorQ _ ht))

private lemma CycleOrder.prespanning_of_disjoint_degree_sum_pred [Fintype V] [DecidableRel G.Adj]
    {m : ℕ} (C : CycleOrder G m) (hm : 10 ≤ m) (hn : Fintype.card V = m + 2)
    {a b : V} (ha : ∀ i, a ≠ C.vertex i) (hb : ∀ i, b ≠ C.vertex i) (hab : G.Adj a b)
    (hM : G.degree a + G.degree b = m - 1)
    (hmax : ∀ x y, G.Adj x y → ∀ R : CycleOrder G m, (∀ i, x ≠ R.vertex i) →
      (∀ i, y ≠ R.vertex i) → G.degree x + G.degree y ≤ G.degree a + G.degree b)
    (hdens : (m + 1) ^ 2 + 4 < 4 * G.edgeSet.ncard)
    (hdisj : ∀ i, ¬ (G.Adj a (C.atIndex i) ∧ G.Adj b (C.atIndex i))) :
    m + 1 ∈ G.cycleLengths := by
  by_contra hmiss
  let p (i : ℕ) := G.Adj a (C.atIndex i)
  let q (i : ℕ) := G.Adj b (C.atIndex i)
  have hcount := C.gap_count_add_degrees hn ha hb hab hdisj
  change (slots m (fun i => ¬ p i ∧ ¬ q i)).card + G.degree a + G.degree b = m + 2 at hcount
  have hgap : (slots m (fun i => ¬ p i ∧ ¬ q i)).card = 3 := by
    omega
  obtain ⟨hins, hex⟩ := insertion_and_exchange_counts C.positive
    (fun _ _ h => by simp only [C.atIndex_congr h]) (fun _ _ h => by simp only [C.atIndex_congr h])
    (C.not_consecutive_neighbors (by omega) hmiss ha) (C.not_consecutive_neighbors (by omega) hmiss hb)
    (C.not_cross_neighbors (by omega) hmiss hab ha hb) (C.not_cross_neighbors (by omega) hmiss hab.symm hb ha)
  change m ≤ (slots m (fun i => oppositeAt p q i (i + 1))).card + 2 * (slots m (fun i => ¬ p i ∧ ¬ q i)).card at hins
  rw [hgap] at hins hex
  by_cases hten : m = 10
  · have hh := no_failed_exchange_bracket_of_even (p := p) (q := q) (by omega : 7 ≤ m)
      (by omega) (fun _ _ h => by simp only [p, C.atIndex_congr h])
      (fun _ _ h => by simp only [q, C.atIndex_congr h])
      (C.not_consecutive_neighbors (by omega) hmiss ha) (C.not_consecutive_neighbors (by omega) hmiss hb)
      (C.not_cross_neighbors (by omega) hmiss hab ha hb)
      (C.not_cross_neighbors (by omega) hmiss hab.symm hb ha) hdisj hgap.le
    let gap (i : ℕ) := ¬ p i ∧ ¬ q i
    have hs := card_le_card (slots_mono (m := m) hh)
    have hu := slots_or_le (m := m) gap (fun i => gap (i + 3))
    have hshift : (slots m (fun i => gap (i + 3))).card = (slots m gap).card := by
      simpa only [Nat.add_comm] using slots_shift C.positive gap
        (fun _ _ h => by simp only [gap, p, q, C.atIndex_congr h]) 3
    change (slots m gap).card = 3 at hgap
    have hb' : (slots m (fun i => ¬ oppositeAt p q i (i + 3))).card ≤ 6 := by
      change (slots m (fun i => ¬ oppositeAt p q i (i + 3))).card ≤
        (slots m (fun i => gap i ∨ gap (i + 3))).card at hs
      omega
    have e := C.edge_bound_with_exchanges (by omega) hn ha hb hab hmiss hM (by omega)
      (by simpa only [hM] using hmax)
      (by change 2 ≤ (slots m (fun i => oppositeAt p q i (i + 1))).card; omega) (B := 6) hb'
    rw [hten] at hdens e
    norm_num at hdens e
    omega
  have he := C.edge_bound_with_exchanges (by omega) hn ha hb hab hmiss hM (by omega)
    (by simpa only [hM] using hmax) (by change 2 ≤ (slots m (fun i => oppositeAt p q i (i + 1))).card; omega)
    (B := 7) (by exact hex)
  have hsub : m + 2 - (m - 1) = 3 := by omega
  rw [hsub, Nat.mul_sub_left_distrib, Nat.mul_one] at he
  have hmul : m ≤ m * m := by simpa using Nat.mul_le_mul_left m (show 1 ≤ m by omega)
  have he' : 4 * G.edgeSet.ncard ≤ m * m + m + 19 := by omega
  exact disjoint_pred_density_arithmetic (by omega) he' hdens

set_option maxHeartbeats 1800000 in
private lemma CycleOrder.prespanning_of_one_overlap_at_zero [Fintype V] [DecidableRel G.Adj]
    {m : ℕ} (C : CycleOrder G m) (hm : 9 ≤ m) (hn : Fintype.card V = m + 2)
    {a b : V} (ha : ∀ i, a ≠ C.vertex i) (hb : ∀ i, b ≠ C.vertex i) (hab : G.Adj a b)
    (hmiss : m + 1 ∉ G.cycleLengths)
    (hM : G.degree a + G.degree b = m - 1)
    (hmax : ∀ x y, G.Adj x y → ∀ R : CycleOrder G m, (∀ i, x ≠ R.vertex i) →
      (∀ i, y ≠ R.vertex i) → G.degree x + G.degree y ≤ G.degree a + G.degree b)
    (hdens : (m + 1) ^ 2 + 4 < 4 * G.edgeSet.ncard)
    (hzero : G.Adj a (C.atIndex 0) ∧ G.Adj b (C.atIndex 0))
    (hcard : (slots m (fun i => ¬ G.Adj a (C.atIndex i) ∧ ¬ G.Adj b (C.atIndex i))).card = 4) :
    False := by
  classical
  let p (i : ℕ) := G.Adj a (C.atIndex i)
  let q (i : ℕ) := G.Adj b (C.atIndex i)
  let gap (i : ℕ) := ¬ p i ∧ ¬ q i
  let marked (i : ℕ) := p i ∨ q i
  have hp (i j : ℕ) (h : i ≡ j [MOD m]) : p i ↔ p j := by simp only [p, C.atIndex_congr h]
  have hq (i j : ℕ) (h : i ≡ j [MOD m]) : q i ↔ q j := by simp only [q, C.atIndex_congr h]
  have gmod (i j : ℕ) (h : i ≡ j [MOD m]) : gap i ↔ gap j := by simp only [gap, hp _ _ h, hq _ _ h]
  have hpp := C.not_consecutive_neighbors (by omega) hmiss ha
  have hqq := C.not_consecutive_neighbors (by omega) hmiss hb
  have hpq := C.not_cross_neighbors (by omega) hmiss hab ha hb
  have hqp := C.not_cross_neighbors (by omega) hmiss hab.symm hb ha
  have hm₀ : p m ∧ q m := by
    have h := C.period 0
    rw [zero_add] at h
    change G.Adj a (C.atIndex m) ∧ G.Adj b (C.atIndex m)
    rwa [h]
  have g₁ : gap 1 := ⟨fun h => hpp 0 ⟨hzero.1, h⟩, fun h => hqq 0 ⟨hzero.2, h⟩⟩
  have g₂ : gap 2 := ⟨fun h => hqp 0 ⟨hzero.2, h⟩, fun h => hpq 0 ⟨hzero.1, h⟩⟩
  have g₃ : gap (m - 2) := by
    have h₁ := hpq (m - 2)
    have h₂ := hqp (m - 2)
    rw [show m - 2 + 2 = m by omega] at h₁ h₂
    exact ⟨fun h => h₁ ⟨h, hm₀.2⟩, fun h => h₂ ⟨h, hm₀.1⟩⟩
  have g₄ : gap (m - 1) := by
    have h₁ := hpp (m - 1)
    have h₂ := hqq (m - 1)
    rw [show m - 1 + 1 = m by omega] at h₁ h₂
    exact ⟨fun h => h₁ ⟨h, hm₀.1⟩, fun h => h₂ ⟨h, hm₀.2⟩⟩
  have gap_iff (i : ℕ) (hi : i < m) : gap i ↔ i = 1 ∨ i = 2 ∨ i = m - 2 ∨ i = m - 1 := by
    let i₁ : Fin m := ⟨1, by omega⟩
    let i₂ : Fin m := ⟨2, by omega⟩
    let i₃ : Fin m := ⟨m - 2, by omega⟩
    let i₄ : Fin m := ⟨m - 1, by omega⟩
    let T : Finset (Fin m) := {i₁, i₂, i₃, i₄}
    have hsub : T ⊆ slots m gap := by
      intro j hj
      simp only [T, mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl
      · exact mem_slots.mpr g₁
      · exact mem_slots.mpr g₂
      · exact mem_slots.mpr g₃
      · exact mem_slots.mpr g₄
    have hT : T.card = 4 := by
      have h13 : ¬ 1 = m - 2 := by omega
      have h14 : ¬ 1 = m - 1 := by omega
      have h23 : ¬ 2 = m - 2 := by omega
      have h24 : ¬ 2 = m - 1 := by omega
      have h34 : ¬ m - 2 = m - 1 := by omega
      simp [T, card_insert_of_notMem, i₁, i₂, i₃, i₄, Fin.ext_iff, h13, h14, h23, h24, h34]
    have hEq : T = slots m gap := eq_of_subset_of_card_le hsub (by rw [hT]; exact hcard.le)
    rw [← slots_mk (p := gap) hi, ← hEq]
    simp [T, i₁, i₂, i₃, i₄, Fin.ext_iff]
  have mark (i : ℕ) (hi : 3 ≤ i) (him : i ≤ m - 3) : marked i := by
    by_contra h
    have h' := (gap_iff i (by omega)).mp ⟨fun h' => h (Or.inl h'), fun h' => h (Or.inr h')⟩
    omega
  have has_insert (i : ℕ) (hi : 3 ≤ i) (him : i ≤ m - 4) : oppositeAt p q i (i + 1) := by
    have hi₁ := mark i hi (by omega)
    have hi₂ := mark (i + 1) (by omega) (by omega)
    have h₁ : ¬ (p i ∧ p (i + 1)) := hpp i
    have h₂ : ¬ (q i ∧ q (i + 1)) := hqq i
    unfold marked at hi₁ hi₂
    unfold oppositeAt
    tauto
  have hins : 3 ≤ (slots m (fun i => oppositeAt p q i (i + 1))).card := by
    let j₁ : Fin m := ⟨3, by omega⟩
    let j₂ : Fin m := ⟨4, by omega⟩
    let j₃ : Fin m := ⟨5, by omega⟩
    have hsub : {j₁, j₂, j₃} ⊆ slots m (fun i => oppositeAt p q i (i + 1)) := by
      intro j hj
      simp only [mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;> exact mem_slots.mpr (has_insert _
        (by dsimp [j₁, j₂, j₃]; omega) (by dsimp [j₁, j₂, j₃]; omega))
    simpa [card_insert_of_notMem, j₁, j₂, j₃, Fin.ext_iff] using card_le_card hsub
  have nd := C.no_shortcut_with_insertions ha hb hab hmiss hins
  have d₁ : G.degree (C.atIndex 1) ≤ 2 := by
    apply C.degree_le_two_from_omissions hn ha hb hab.ne g₁.1 g₁.2
      (v := C.atIndex 0) (w := C.atIndex 2)
    intro i hi
    let j := i.val
    have hj : j < m := i.isLt
    change G.Adj (C.atIndex 1) (C.atIndex j) at hi
    change C.atIndex j = C.atIndex 0 ∨ C.atIndex j = C.atIndex 2
    rcases show j = 0 ∨ j = 2 ∨ j = 1 ∨ j = 3 ∨ j = m - 1 ∨ (4 ≤ j ∧ j ≤ m - 2) by omega with
      h | h | h | h | h | ⟨hj₁, hj₂⟩
    · exact Or.inl (congrArg C.atIndex h)
    · exact Or.inr (congrArg C.atIndex h)
    · exact (G.irrefl (h ▸ hi)).elim
    · exact (nd 1 (by rwa [h] at hi)).elim
    · apply (nd j _).elim
      rw [show j + 2 = 1 + m by omega, C.period]
      exact hi.symm
    have hc : G.Adj (C.atIndex 1) (C.atIndex (1 + (j - 1))) := by rwa [show 1 + (j - 1) = j by omega]
    rcases mark (j - 1) (by omega) (by omega) with h | h
    · apply (hmiss (C.cycle_via_predecessors (by omega) ha (s := 1) (d := j - 1)
        (by omega) (by omega) hc _ _)).elim
      · rwa [show 1 + (j - 1 - 1) = j - 1 by omega]
      · rw [show 1 + (m - 1) = m by omega]
        exact hm₀.1
    · apply (hmiss (C.cycle_via_predecessors (by omega) hb (s := 1) (d := j - 1)
        (by omega) (by omega) hc _ _)).elim
      · rwa [show 1 + (j - 1 - 1) = j - 1 by omega]
      · rw [show 1 + (m - 1) = m by omega]
        exact hm₀.2
  have d₂ : G.degree (C.atIndex 2) ≤ 3 := by
    let S : Finset V := {C.atIndex 1, C.atIndex 3, C.atIndex (m - 1)}
    have hSc : S.card ≤ 3 := (card_insert_le _ _).trans
      (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)
    apply (C.degree_bound_from_omissions hn ha hb hab.ne g₂.1 g₂.2 S _).trans hSc
    intro i hi
    let j := i.val
    have hj : j < m := i.isLt
    change G.Adj (C.atIndex 2) (C.atIndex j) at hi
    change C.atIndex j ∈ S
    rcases show j = 1 ∨ j = 3 ∨ j = m - 1 ∨ j = 2 ∨ j = 0 ∨ j = 4 ∨ (5 ≤ j ∧ j ≤ m - 2) by omega with
      h | h | h | h | h | h | ⟨hj₁, hj₂⟩
    · simp [S, h]
    · simp [S, h]
    · simp [S, h]
    · exact (G.irrefl (h ▸ hi)).elim
    · exact (nd 0 (by rw [h] at hi; exact hi.symm)).elim
    · exact (nd 2 (by rwa [h] at hi)).elim
    have hc : G.Adj (C.atIndex 2) (C.atIndex (2 + (j - 2))) := by rwa [show 2 + (j - 2) = j by omega]
    rcases mark (j - 1) (by omega) (by omega) with h | h
    · apply (hmiss (C.cycle_via_backward_pair ha hb hab (s := 2) (d := j - 2) (δ := 0) (ε := 1)
        (by decide) (by omega) (by omega) hc _ _)).elim
      · rwa [show 2 + (j - 2 - 0 - 1) = j - 1 by omega]
      · rw [show 2 + (m - 1 - 1) = m by omega]
        exact hm₀.2
    · apply (hmiss (C.cycle_via_backward_pair hb ha hab.symm (s := 2) (d := j - 2) (δ := 0) (ε := 1)
        (by decide) (by omega) (by omega) hc _ _)).elim
      · rwa [show 2 + (j - 2 - 0 - 1) = j - 1 by omega]
      · rw [show 2 + (m - 1 - 1) = m by omega]
        exact hm₀.1
  have hex₀ : oppositeAt p q 0 3 := (mark 3 (by decide) (by omega)).elim
    (fun h => Or.inr ⟨hzero.2, h⟩) (fun h => Or.inl ⟨hzero.1, h⟩)
  have hexLast : oppositeAt p q (m - 3) (m - 3 + 3) := by
    rw [show m - 3 + 3 = m by omega]
    exact (mark (m - 3) (by omega) le_rfl).elim
      (fun h => Or.inl ⟨h, hm₀.2⟩) (fun h => Or.inr ⟨h, hm₀.1⟩)
  have subBad : slots m (fun i => ¬ oppositeAt p q i (i + 3)) ⊆
      slots m gap ∪ slots m (fun i => gap (i + 3)) := by
    intro i hi
    have hbad := mem_slots.mp hi
    rw [mem_union, mem_slots, mem_slots]
    by_contra! h
    have hmark₁ : marked i := by simpa only [gap, not_and_or, not_not] using h.1
    have hmark₂ : marked (i.val + 3) := by simpa only [gap, not_and_or, not_not] using h.2
    have hg : gap (i.val + 1) ∧ gap (i.val + 2) :=
      middle_gaps_of_failed_exchange i hpp hqq hpq hqp hmark₁ hmark₂ hbad
    have hi₀ := i.isLt
    have hi₂ : i.val + 2 < m := by
      by_contra! hh
      exact h.1 ((gap_iff i hi₀).mpr (by omega))
    have h' := (gap_iff (i.val + 1) (by omega)).mp hg.1
    have h'' := (gap_iff (i.val + 2) hi₂).mp hg.2
    rcases show i.val = 0 ∨ i.val = m - 3 by omega with h | h
    · rw [h] at hbad
      exact hbad hex₀
    · rw [h] at hbad
      exact hbad hexLast
  have gshift : (slots m (fun i => gap (i + 3))).card = (slots m gap).card := by
    simpa only [Nat.add_comm] using slots_shift C.positive gap gmod 3
  let j₁ : Fin m := ⟨m - 2, by omega⟩
  let j₂ : Fin m := ⟨m - 1, by omega⟩
  have hsub : {j₁, j₂} ⊆ slots m gap ∩ slots m (fun i => gap (i + 3)) := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact mem_inter.mpr ⟨mem_slots.mpr g₃, mem_slots.mpr (by
        change gap (m - 2 + 3)
        rw [show m - 2 + 3 = 1 + m by omega]
        exact (gmod _ _ (Nat.add_modulus_modEq_iff.mpr Nat.ModEq.rfl)).mpr g₁)⟩
    · exact mem_inter.mpr ⟨mem_slots.mpr g₄, mem_slots.mpr (by
        change gap (m - 1 + 3)
        rw [show m - 1 + 3 = 2 + m by omega]
        exact (gmod _ _ (Nat.add_modulus_modEq_iff.mpr Nat.ModEq.rfl)).mpr g₂)⟩
  have hne : j₁ ≠ j₂ := fun h => by have : m - 2 = m - 1 := congrArg Fin.val h; omega
  have hI : 2 ≤ (slots m gap ∩ slots m (fun i => gap (i + 3))).card := by simpa [hne] using card_le_card hsub
  have hU := card_union_add_card_inter (slots m gap) (slots m (fun i => gap (i + 3)))
  have hbad : (slots m (fun i => ¬ oppositeAt p q i (i + 3))).card ≤ 6 := by
    have h := card_le_card subBad
    change (slots m gap).card = 4 at hcard
    omega
  have hbound := C.edge_bound_with_exchange_deficit (by omega) hn ha hb hab hmiss hM (by omega)
    (by simpa only [hM] using hmax)
    (by change 2 ≤ (slots m (fun i => oppositeAt p q i (i + 1))).card; omega)
    (B := 6) hbad (deficit := m - 6)
    (Or.inr ⟨⟨0, by omega⟩, Or.inl (by
      change G.degree (C.atIndex 1) + G.degree (C.atIndex 2) + (m - 6) ≤ m - 1
      omega)⟩)
  rw [show m + 2 - (m - 1) = 3 by omega, Nat.mul_sub_left_distrib, Nat.mul_one] at hbound
  have hmul : m ≤ m * m := by simpa using Nat.mul_le_mul_left m (show 1 ≤ m by omega)
  have hsq : (m + 1) ^ 2 + 4 = m * m + 2 * m + 5 := by ring
  omega

private lemma CycleOrder.prespanning_of_large_degree_sum_pred [Fintype V] [DecidableRel G.Adj]
    {m : ℕ} (C : CycleOrder G m) (hm : 10 ≤ m) (hn : Fintype.card V = m + 2)
    {a b : V} (ha : ∀ i, a ≠ C.vertex i) (hb : ∀ i, b ≠ C.vertex i) (hab : G.Adj a b)
    (hM : G.degree a + G.degree b = m - 1)
    (hmax : ∀ x y, G.Adj x y → ∀ R : CycleOrder G m, (∀ i, x ≠ R.vertex i) →
      (∀ i, y ≠ R.vertex i) → G.degree x + G.degree y ≤ G.degree a + G.degree b)
    (hdens : (m + 1) ^ 2 + 4 < 4 * G.edgeSet.ncard) : m + 1 ∈ G.cycleLengths := by
  by_contra hmiss
  let p (i : ℕ) := G.Adj a (C.atIndex i)
  let q (i : ℕ) := G.Adj b (C.atIndex i)
  let gap (i : ℕ) := ¬ p i ∧ ¬ q i
  let both (i : ℕ) := p i ∧ q i
  by_cases hdisj : ∀ i, ¬ both i
  · exact hmiss (C.prespanning_of_disjoint_degree_sum_pred hm hn ha hb hab hM hmax hdens hdisj)
  push Not at hdisj
  obtain ⟨s, hs⟩ := hdisj
  have hpc : (slots m p).card + 1 = G.degree a := C.outside_neighbor_count hn ha hb hab
  have hqc : (slots m q).card + 1 = G.degree b := C.outside_neighbor_count hn hb ha hab.symm
  have hcount := gap_count_with_overlap (m := m) p q
  change (slots m gap).card + (slots m p).card + (slots m q).card = m + (slots m both).card at hcount
  have hp (i j : ℕ) (h : i ≡ j [MOD m]) : p i ↔ p j := by simp only [p, C.atIndex_congr h]
  have hq (i j : ℕ) (h : i ≡ j [MOD m]) : q i ↔ q j := by simp only [q, C.atIndex_congr h]
  have hpp := C.not_consecutive_neighbors (by omega) hmiss ha
  have hqq := C.not_consecutive_neighbors (by omega) hmiss hb
  have hpq := C.not_cross_neighbors (by omega) hmiss hab ha hb
  have hqp := C.not_cross_neighbors (by omega) hmiss hab.symm hb ha
  have hov : (slots m both).card ≤ 1 := overlap_at_most_one (by omega) hp hq hpp hqq hpq hqp (by omega)
  have hpos : 0 < (slots m both).card := card_pos.mpr
    ⟨⟨s % m, Nat.mod_lt _ C.positive⟩, mem_slots.mpr
      ⟨(hp _ _ (Nat.mod_modEq s m)).mpr hs.1, (hq _ _ (Nat.mod_modEq s m)).mpr hs.2⟩⟩
  have hgap : (slots m gap).card = 4 := by omega
  let R := C.rotate s
  have haR (i : Fin m) : a ≠ R.vertex i := ha ⟨_, Nat.mod_lt _ C.positive⟩
  have hbR (i : Fin m) : b ≠ R.vertex i := hb ⟨_, Nat.mod_lt _ C.positive⟩
  have hRgap : (slots m (fun i => ¬ G.Adj a (R.atIndex i) ∧ ¬ G.Adj b (R.atIndex i))).card = 4 := by
    simp only [R, CycleOrder.rotate_atIndex]
    exact (slots_shift C.positive gap (fun _ _ h => by simp only [gap, hp _ _ h, hq _ _ h]) s).trans hgap
  have hs₀ : G.Adj a (R.atIndex 0) ∧ G.Adj b (R.atIndex 0) := by
    simpa only [R, CycleOrder.rotate_atIndex, add_zero] using hs
  exact R.prespanning_of_one_overlap_at_zero (by omega) hn haR hbR hab hmiss hM hmax hdens hs₀ hRgap

private def CycleOrder.disjoint_neighbors {m : ℕ} (C : CycleOrder G m) (a b : V) : Prop :=
  ∀ i, ¬ (G.Adj a (C.atIndex i) ∧ G.Adj b (C.atIndex i))

private def CycleOrder.isolated_gaps {m : ℕ} (C : CycleOrder G m) (a b : V) : Prop :=
  ∀ i, ¬ ((¬ G.Adj a (C.atIndex i) ∧ ¬ G.Adj b (C.atIndex i)) ∧
    (¬ G.Adj a (C.atIndex (i + 1)) ∧ ¬ G.Adj b (C.atIndex (i + 1))))

private abbrev Chord := ℕ × ℕ

private def chord (n i j : ℕ) : Chord := (min (i % n) (j % n), max (i % n) (j % n))

private def rim (n : ℕ) (e : Chord) : Bool :=
  decide (e.2 = e.1 + 1 ∨ (e.1 = 0 ∧ e.2 + 1 = n))

private def chords (n : ℕ) : List Chord :=
  (List.range n).flatMap fun i =>
    ((List.range n).filter fun j => decide (i + 3 ≤ j ∧ j + 3 ≤ i + n)).map fun j => (i, j)

private lemma mem_chords {n : ℕ} {e : Chord} :
    e ∈ chords n ↔ e.1 < n ∧ e.2 < n ∧ e.1 + 3 ≤ e.2 ∧ e.2 + 3 ≤ e.1 + n := by
  rcases e with ⟨i, j⟩
  simp [chords, and_assoc, and_left_comm, and_comm]

private def crosses (n : ℕ) (e f : Chord) : Bool :=
  (f == chord n (e.1 + 1) (e.2 + 2)) || (f == chord n (e.2 + 1) (e.1 + 2))

private def incompatible (n : ℕ) (e f : Chord) : Bool := crosses n e f || crosses n f e

private def pathChords (n : ℕ) : List ℕ → List Chord
  | i :: j :: t => chord n i j :: pathChords n (j :: t)
  | _ => []

private def cycleChords (n : ℕ) (l : List ℕ) : List Chord :=
  pathChords n l ++ [chord n (l.getLastD 0) (l.headD 0)]

private def witnessCloses (n : ℕ) (witnesses : List (List Chord)) (present : List Chord) : Bool :=
  witnesses.any fun path => path.all fun e => rim n e || present.contains e

private def chordCapacity (n : ℕ) : ℕ → List Chord → ℕ
  | 0, l => l.length
  | _, [] => 0
  | fuel + 1, e :: rest =>
    1 + chordCapacity n fuel (match rest.find? (incompatible n e) with
      | none => rest
      | some f => rest.erase f)

private lemma chordCapacity_bound {n : ℕ} (S : Finset Chord)
    (hpair : ∀ e ∈ S, ∀ f ∈ S, incompatible n e f = false)
    (fuel : ℕ) (chosen remaining : List Chord)
    (hr : ∀ e ∈ S, e ∈ chosen ∨ e ∈ remaining) :
    S.card ≤ chosen.length + chordCapacity n fuel remaining := by
  induction fuel generalizing chosen remaining with
  | zero =>
    have hsub : S ⊆ (chosen ++ remaining).toFinset := by
      intro e he
      simpa only [List.mem_toFinset, List.mem_append] using hr e he
    simpa only [chordCapacity, List.length_append] using
      (card_le_card hsub).trans (List.toFinset_card_le (chosen ++ remaining))
  | succ fuel ih =>
    cases remaining with
    | nil =>
      have hsub : S ⊆ chosen.toFinset := by
        intro e he
        exact List.mem_toFinset.mpr ((hr e he).resolve_right (List.not_mem_nil))
      simp only [chordCapacity, add_zero]
      exact (card_le_card hsub).trans (List.toFinset_card_le chosen)
    | cons e rest =>
      simp only [chordCapacity]
      split
      · have hb := ih (e :: chosen) rest (fun f hf => by
          simpa only [List.mem_cons, or_assoc, or_left_comm] using hr f hf)
        simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb
      · rename_i f hf
        have hbad : incompatible n e f = true := List.find?_some hf
        by_cases he : e ∈ S
        · have hf' : f ∉ S := fun h => by rw [hpair e he f h] at hbad; contradiction
          have hb := ih (e :: chosen) (rest.erase f) (fun g hg => by
            rcases hr g hg with h | h
            · exact Or.inl (List.mem_cons_of_mem _ h)
            rcases List.mem_cons.mp h with rfl | h
            · exact Or.inl (List.mem_cons_self ..)
            · have hne : g ≠ f := fun heq => hf' (heq ▸ hg)
              exact Or.inr ((List.mem_erase_of_ne hne).mpr h))
          simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb
        · have hb := ih (f :: chosen) (rest.erase f) (fun g hg => by
            rcases hr g hg with h | h
            · exact Or.inl (List.mem_cons_of_mem _ h)
            have h' := (List.mem_cons.mp h).resolve_left (fun h => he (h ▸ hg))
            by_cases h : g = f
            · exact Or.inl (List.mem_cons.mpr (Or.inl h))
            · exact Or.inr ((List.mem_erase_of_ne h).mpr h'))
          simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb

private def chordSearch (n k : ℕ) (witnesses : List (List Chord)) : ℕ → List Chord → List Chord → Bool
  | fuel, chosen, remaining =>
    if chosen.length + chordCapacity n fuel remaining < k then true
    else if witnessCloses n witnesses chosen then true
    else
      match fuel, remaining with
      | fuel + 1, e :: rest =>
        chordSearch n k witnesses fuel chosen rest &&
          chordSearch n k witnesses fuel (e :: chosen) (rest.filter fun f => !(incompatible n e f))
      | _, _ => false

private lemma chordSearch_sound {n k : ℕ} {witnesses : List (List Chord)} (S : Finset Chord)
    (hd : k ≤ S.card) (hpair : ∀ e ∈ S, ∀ f ∈ S, incompatible n e f = false)
    (hclosed : ∀ chosen : List Chord, (∀ e ∈ chosen, e ∈ S) → witnessCloses n witnesses chosen = false)
    (fuel : ℕ) (chosen remaining : List Chord)
    (hc : ∀ e ∈ chosen, e ∈ S) (hr : ∀ e ∈ S, e ∈ chosen ∨ e ∈ remaining) :
    chordSearch n k witnesses fuel chosen remaining = false := by
  have size (f : ℕ) {l r : List Chord} (hs : ∀ e ∈ S, e ∈ l ∨ e ∈ r) :
      k ≤ l.length + chordCapacity n f r := hd.trans (chordCapacity_bound S hpair f l r hs)
  induction fuel generalizing chosen remaining with
  | zero =>
    simp only [chordSearch, if_neg (not_lt_of_ge (size 0 hr)), hclosed _ hc, Bool.false_eq_true, if_false]
  | succ fuel ih =>
    cases remaining with
    | nil =>
      simp only [chordSearch, if_neg (not_lt_of_ge (size (fuel + 1) hr)), hclosed _ hc, Bool.false_eq_true, if_false]
    | cons e rest =>
      simp only [chordSearch, if_neg (not_lt_of_ge (size (fuel + 1) hr)), hclosed _ hc, Bool.false_eq_true, if_false]
      by_cases he : e ∈ S
      · have hc' : ∀ f ∈ e :: chosen, f ∈ S := by
          intro f hf
          rcases List.mem_cons.mp hf with rfl | hf
          · exact he
          · exact hc _ hf
        have hr' : ∀ f ∈ S, f ∈ e :: chosen ∨ f ∈ rest.filter (fun f => !(incompatible n e f)) := by
          intro f hf
          rcases hr f hf with h | h
          · exact Or.inl (List.mem_cons_of_mem _ h)
          rcases List.mem_cons.mp h with rfl | h
          · exact Or.inl (List.mem_cons_self ..)
          · exact Or.inr (List.mem_filter.mpr ⟨h, by simp only [hpair e he f hf, Bool.not_false]⟩)
        simp only [ih _ _ hc' hr', Bool.and_false]
      · have hr' : ∀ f ∈ S, f ∈ chosen ∨ f ∈ rest := by
          intro f hf
          rcases hr f hf with h | h
          · exact Or.inl h
          · exact Or.inr ((List.mem_cons.mp h).resolve_left (fun h => he (h ▸ hf)))
        simp only [ih _ _ hc hr', Bool.false_and]

private def triangleChords (n i j : ℕ) : List Chord := [chord n 0 i, chord n 0 j, chord n i j]

private def initialChords (n i j : ℕ) : List Chord := (triangleChords n i j).filter fun e => !(rim n e)

private def checkTriangle (n k : ℕ) (witnesses : List (List Chord)) (i j : ℕ) : Bool :=
  if 0 < i ∧ i < j then
    let chosen := initialChords n i j
    let all := chords n
    if chosen.all (fun e => all.contains e && chosen.all (fun f => !(incompatible n e f))) then
      chordSearch n k witnesses all.length chosen
        (all.filter fun e => !(chosen.contains e) && chosen.all (fun f => !(incompatible n f e)))
    else true
  else true

private def checkSmallOrder (n k : ℕ) (witnesses : List (List ℕ)) : Bool :=
  (List.range n).all fun i =>
    (List.range n).all fun j => checkTriangle n k (witnesses.map (cycleChords n)) i j

private lemma smallOrder_sound {n k : ℕ} {witnesses : List (List ℕ)}
    (hcheck : checkSmallOrder n k witnesses = true) (S : Finset Chord)
    (hd : k ≤ S.card) (hall : ∀ e ∈ S, e ∈ chords n)
    (hpair : ∀ e ∈ S, ∀ f ∈ S, incompatible n e f = false)
    (hclosed : ∀ chosen : List Chord, (∀ e ∈ chosen, e ∈ S) →
      witnessCloses n (witnesses.map (cycleChords n)) chosen = false)
    {i j : ℕ} (hi : 0 < i) (hij : i < j) (hj : j < n)
    (htri : ∀ e ∈ triangleChords n i j, rim n e = false → e ∈ S) : False := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp hcheck i (List.mem_range.mpr (by omega))) j
    (List.mem_range.mpr hj)
  change checkTriangle n k (witnesses.map (cycleChords n)) i j = true at h
  let chosen := initialChords n i j
  let all := chords n
  have hc : ∀ e ∈ chosen, e ∈ S := by
    intro e he
    obtain ⟨h₁, h₂⟩ := List.mem_filter.mp he
    exact htri _ h₁ (by simpa using h₂)
  have valid : chosen.all (fun e => all.contains e && chosen.all (fun f => !(incompatible n e f))) = true := by
    apply List.all_eq_true.mpr
    intro e he
    exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr (hall _ (hc _ he)),
      List.all_eq_true.mpr (fun f hf => by simp only [hpair e (hc _ he) f (hc _ hf), Bool.not_false])⟩
  have hr : ∀ e ∈ S, e ∈ chosen ∨
      e ∈ all.filter (fun e => !(chosen.contains e) && chosen.all (fun f => !(incompatible n f e))) := by
    intro e he
    by_cases h : e ∈ chosen
    · exact Or.inl h
    · exact Or.inr (List.mem_filter.mpr ⟨hall _ he, Bool.and_eq_true_iff.mpr
        ⟨by simp [h],
          List.all_eq_true.mpr (fun f hf => by simp only [hpair f (hc _ hf) e he, Bool.not_false])⟩⟩)
  unfold checkTriangle at h
  rw [if_pos ⟨hi, hij⟩] at h
  change (if chosen.all (fun e => all.contains e && chosen.all (fun f => !(incompatible n e f))) then
    chordSearch n k (witnesses.map (cycleChords n)) all.length chosen
      (all.filter fun e => !(chosen.contains e) && chosen.all (fun f => !(incompatible n f e)))
    else true) = true at h
  rw [if_pos valid, chordSearch_sound S hd hpair hclosed _ _ _ hc hr] at h
  contradiction

private def witnesses9 : List (List ℕ) :=
  [[1, 2, 3, 6, 5, 8, 7, 4]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma check_order_9 : checkSmallOrder 9 9 witnesses9 = true := by
  decide +kernel

private def witnesses10 : List (List ℕ) :=
  [[0, 3, 2, 7, 6, 5, 8, 9, 4],
   [0, 3, 2, 5, 4, 7, 8, 9, 6],
   [1, 2, 3, 7, 4, 5, 6, 9, 8],
   [1, 2, 3, 4, 5, 9, 6, 7, 8],
   [1, 2, 3, 4, 9, 8, 5, 6, 7],
   [0, 3, 2, 5, 6, 7, 4, 8, 9],
   [0, 3, 2, 6, 5, 4, 9, 8, 7],
   [1, 2, 3, 9, 4, 5, 8, 7, 6],
   [1, 2, 3, 4, 7, 6, 9, 8, 5],
   [0, 5, 2, 8, 3, 4, 7, 6, 9]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma check_order_10 : checkSmallOrder 10 12 witnesses10 = true := by
  decide +kernel

private def witnesses11 : List (List ℕ) :=
  [[1, 2, 3, 6, 5, 8, 9, 10, 7, 4]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma check_order_11 : checkSmallOrder 11 16 witnesses11 = true := by
  decide +kernel

private lemma CycleOrder.chord_adj {n : ℕ} (C : CycleOrder G n) (i j : ℕ) :
    G.Adj (C.atIndex (chord n i j).1) (C.atIndex (chord n i j).2) ↔
      G.Adj (C.atIndex i) (C.atIndex j) := by
  have hi := C.atIndex_congr (Nat.mod_modEq i n)
  have hj := C.atIndex_congr (Nat.mod_modEq j n)
  by_cases h : i % n ≤ j % n
  · simp only [chord, min_eq_left h, max_eq_right h, hi, hj]
  · have h' : j % n ≤ i % n := by omega
    simp only [chord, min_eq_right h', max_eq_left h', hi, hj, G.adj_comm]

private lemma CycleOrder.adj_rim {n : ℕ} (C : CycleOrder G n) {e : Chord}
    (h : rim n e = true) : G.Adj (C.atIndex e.1) (C.atIndex e.2) := by
  have h' : e.2 = e.1 + 1 ∨ (e.1 = 0 ∧ e.2 + 1 = n) := of_decide_eq_true h
  rcases h' with h | ⟨h₁, h₂⟩
  · rw [h]
    exact C.adj _
  · have he := (C.adj e.2).symm
    change G.Adj (C.atIndex (e.2 + 1)) (C.atIndex e.2) at he
    have hper : C.atIndex n = C.atIndex 0 := by simpa only [zero_add] using C.period 0
    rwa [h₂, hper, ← h₁] at he

private lemma CycleOrder.mem_chords_of_adj {n : ℕ} (C : CycleOrder G n) (hn : 4 ≤ n)
    (hmiss : n - 1 ∉ G.cycleLengths) {e : Chord} (h₁ : e.1 < e.2) (h₂ : e.2 < n)
    (ha : G.Adj (C.atIndex e.1) (C.atIndex e.2)) (hr : rim n e = false) : e ∈ chords n := by
  have hnot : ¬ (e.2 = e.1 + 1 ∨ (e.1 = 0 ∧ e.2 + 1 = n)) := of_decide_eq_false hr
  have nd := C.no_shortcut hn hmiss
  have h₃ : e.1 + 3 ≤ e.2 := by
    by_contra! h
    rcases show e.2 = e.1 + 1 ∨ e.2 = e.1 + 2 by omega with he | he
    · exact hnot (Or.inl he)
    · exact nd e.1 (by rwa [← he])
  have h₄ : e.2 + 3 ≤ e.1 + n := by
    by_contra! h
    rcases show e.2 + 1 = e.1 + n ∨ e.2 + 2 = e.1 + n by omega with he | he
    · exact hnot (Or.inr ⟨by omega, by omega⟩)
    · exact nd e.2 (by rw [he, C.period]; exact ha.symm)
  exact mem_chords.mpr ⟨by omega, h₂, h₃, h₄⟩

private lemma CycleOrder.incompatible_chords {n : ℕ} (C : CycleOrder G n)
    (hmiss : n - 1 ∉ G.cycleLengths) {e f : Chord} (he : e ∈ chords n) (hf : f ∈ chords n)
    (ha : G.Adj (C.atIndex e.1) (C.atIndex e.2))
    (hb : G.Adj (C.atIndex f.1) (C.atIndex f.2)) : incompatible n e f = false := by
  have clash {u v : Chord} (hu : u ∈ chords n)
      (h₁ : G.Adj (C.atIndex u.1) (C.atIndex u.2))
      (h₂ : G.Adj (C.atIndex v.1) (C.atIndex v.2)) : crosses n u v = false := by
    obtain ⟨hi, hj, hu₁, hu₂⟩ := mem_chords.mp hu
    by_contra hf'
    have h : crosses n u v = true := by cases h : crosses n u v <;> simp_all
    have h' : v = chord n (u.1 + 1) (u.2 + 2) ∨ v = chord n (u.2 + 1) (u.1 + 2) := by
      simpa only [crosses, Bool.or_eq_true_iff, beq_iff_eq] using h
    rcases h' with rfl | rfl
    · let d := u.2 - u.1
      let R := C.rotate u.1
      have h₁' : G.Adj (R.atIndex 0) (R.atIndex d) := by
        simpa only [R, CycleOrder.rotate_atIndex, Nat.add_zero, show u.1 + d = u.2 by dsimp [d]; omega] using h₁
      have h₂' : G.Adj (R.atIndex 1) (R.atIndex (d + 2)) := by
        simpa only [R, CycleOrder.rotate_atIndex, show u.1 + (d + 2) = u.2 + 2 by dsimp [d]; omega]
          using (C.chord_adj _ _).mp h₂
      exact hmiss (R.two_chord_cycle (by dsimp [d]; omega) (by dsimp [d]; omega) h₁' h₂')
    · let d := u.1 + n - u.2
      let R := C.rotate u.2
      have h₁' : G.Adj (R.atIndex 0) (R.atIndex d) := by
        simpa only [R, CycleOrder.rotate_atIndex, Nat.add_zero, show u.2 + d = u.1 + n by dsimp [d]; omega,
          C.period] using h₁.symm
      have h₂' : G.Adj (R.atIndex 1) (R.atIndex (d + 2)) := by
        simpa only [R, CycleOrder.rotate_atIndex, show u.2 + (d + 2) = u.1 + 2 + n by dsimp [d]; omega,
          C.period] using (C.chord_adj _ _).mp h₂
      exact hmiss (R.two_chord_cycle (by dsimp [d]; omega) (by dsimp [d]; omega) h₁' h₂')
  simp only [incompatible, clash he ha hb, clash hf hb ha, Bool.false_or]

private lemma CycleOrder.path_of_chords {n : ℕ} (C : CycleOrder G n) (l : List ℕ)
    (h : ∀ e ∈ pathChords n l, G.Adj (C.atIndex e.1) (C.atIndex e.2)) :
    (l.map C.atIndex).IsChain G.Adj := by
  match l with
  | [] => exact .nil
  | [_] => exact .singleton ..
  | i :: j :: t =>
    exact .cons_cons ((C.chord_adj i j).mp (h _ (List.mem_cons_self ..)))
      (C.path_of_chords (j :: t) (fun e he => h e (List.mem_cons_of_mem _ he)))

private lemma CycleOrder.cycle_of_chords {n : ℕ} (C : CycleOrder G n) (hn : 4 ≤ n)
    {l : List ℕ} (hlen : l.length = n - 1) (hnd : l.Nodup) (hlt : ∀ i ∈ l, i < n)
    (h : ∀ e ∈ cycleChords n l, G.Adj (C.atIndex e.1) (C.atIndex e.2)) :
    n - 1 ∈ G.cycleLengths := by
  have hne : l ≠ [] := by intro hf; simp [hf] at hlen; omega
  have hm : (l.map C.atIndex).length = n - 1 := by rw [List.length_map, hlen]
  have hd : (l.map C.atIndex).Nodup := hnd.map_on fun i hi j hj he => by
    have h' : (⟨i, hlt i hi⟩ : Fin n) = ⟨j, hlt j hj⟩ :=
      C.window_injective 0 (by simpa only [Fin.val_mk, zero_add] using he)
    exact congrArg Fin.val h'
  have hchain := C.path_of_chords l (fun e he => h e (List.mem_append_left _ he))
  have hclose : G.Adj (C.atIndex (l.getLastD 0)) (C.atIndex (l.headD 0)) :=
    (C.chord_adj _ _).mp (h _ (List.mem_append_right _ (List.mem_singleton_self _)))
  have hl : l.getLast? = some (l.getLast hne) := List.getLast?_eq_some_getLast hne
  cases l with
  | nil => exact (hne rfl).elim
  | cons i l =>
    rw [← hm]
    apply cycle_of_list hd hchain (by omega) (a := C.atIndex i) (b := C.atIndex ((i :: l).getLast hne)) rfl
    · simp only [List.getLast?_map, hl, Option.map_some]
    · simpa only [List.getLastD_eq_getLast?, hl, Option.getD_some, List.headD_cons] using hclose

private lemma CycleOrder.prespanning_checked [Fintype V] [DecidableRel G.Adj]
    {n k : ℕ} (C : CycleOrder G n) (hn : 4 ≤ n) (hc : Fintype.card V = n)
    (ht : 3 ∈ G.cycleLengths) (hdens : n + k ≤ G.edgeSet.ncard)
    (witnesses : List (List ℕ)) (hw : ∀ l ∈ witnesses, l.length = n - 1 ∧ l.Nodup ∧ ∀ i ∈ l, i < n)
    (hcheck : checkSmallOrder n k witnesses = true) : n - 1 ∈ G.cycleLengths := by
  classical
  by_contra hmiss
  obtain ⟨T, hT⟩ := is3Clique_iff_exists_cycle_length_three.mpr ht
  obtain ⟨u, v, w, huv, huw, hvw, _⟩ := is3Clique_iff.mp hT
  obtain ⟨s, hs⟩ := C.atIndex_surjective hc u
  let R := C.rotate s
  have h0 : R.atIndex 0 = u := by simpa only [R, CycleOrder.rotate_atIndex, Nat.add_zero] using hs
  obtain ⟨i, hi⟩ := R.atIndex_surjective hc v
  obtain ⟨j, hj⟩ := R.atIndex_surjective hc w
  have hi₀ : i.val ≠ 0 := fun h => huv.ne (h0.symm.trans ((congrArg R.atIndex h).symm.trans hi))
  have hj₀ : j.val ≠ 0 := fun h => huw.ne (h0.symm.trans ((congrArg R.atIndex h).symm.trans hj))
  have hne : i.val ≠ j.val := fun h => hvw.ne (hi.symm.trans ((congrArg R.atIndex h).trans hj))
  let adj (e : Chord) := G.Adj (R.atIndex e.1) (R.atIndex e.2)
  let S := (chords n).toFinset.filter adj
  have hall (e : Chord) (he : e ∈ S) : e ∈ chords n := List.mem_toFinset.mp (mem_filter.mp he).1
  have hadj (e : Chord) (he : e ∈ S) : adj e := (mem_filter.mp he).2
  have hpair (e : Chord) (he : e ∈ S) (f : Chord) (hf : f ∈ S) : incompatible n e f = false :=
    R.incompatible_chords hmiss (hall _ he) (hall _ hf) (hadj _ he) (hadj _ hf)
  have hGood {e : Chord} (h₁ : e.1 < e.2) (h₂ : e.2 < n) (h₃ : adj e) (h₄ : rim n e = false) : e ∈ S :=
    mem_filter.mpr ⟨List.mem_toFinset.mpr (R.mem_chords_of_adj hn hmiss h₁ h₂ h₃ h₄), h₃⟩
  let F := S.image fun e => s(R.atIndex e.1, R.atIndex e.2)
  have hb : G.edgeSet.ncard ≤ n + F.card := by
    apply R.edge_bound hc F
    intro x y he hxy
    by_cases h : rim n (x.val, y.val) = true
    · exact (of_decide_eq_true h : y.val = x.val + 1 ∨ (x.val = 0 ∧ y.val + 1 = n)).imp_right Or.inl
    exact Or.inr (Or.inr (mem_image.mpr ⟨(x, y), hGood he y.isLt hxy (Bool.eq_false_of_not_eq_true h), rfl⟩))
  have hd : k ≤ S.card := by have h' : F.card ≤ S.card := card_image_le; omega
  have hclosed (chosen : List Chord) (hchosen : ∀ e ∈ chosen, e ∈ S) :
      witnessCloses n (witnesses.map (cycleChords n)) chosen = false := by
    by_contra hfalse
    have h : witnessCloses n (witnesses.map (cycleChords n)) chosen = true := by
      cases h' : witnessCloses n (witnesses.map (cycleChords n)) chosen <;> simp_all
    obtain ⟨edges, hedges, he⟩ := List.any_eq_true.mp h
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hedges
    obtain ⟨hlen, hnd, hlt⟩ := hw l hl
    apply hmiss (R.cycle_of_chords hn hlen hnd hlt _)
    intro e he'
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp he e he') with h | h
    · exact R.adj_rim h
    · exact hadj _ (hchosen _ (List.contains_iff_mem.mp h))
  have use (x y : Fin n) (hxy : x.val < y.val) (hx₀ : 0 < x.val)
      (hux : G.Adj (R.atIndex 0) (R.atIndex x))
      (huy : G.Adj (R.atIndex 0) (R.atIndex y))
      (hxy' : G.Adj (R.atIndex x) (R.atIndex y)) : False := by
    apply smallOrder_sound hcheck S hd hall hpair hclosed hx₀ hxy y.isLt
    intro e he hr
    simp only [triangleChords, List.mem_cons, List.not_mem_nil, or_false] at he
    have code (x y : ℕ) (h : x < y) (hy : y < n) : chord n x y = (x, y) := by
      simp [chord, Nat.mod_eq_of_lt (by omega : x < n), Nat.mod_eq_of_lt hy, min_eq_left h.le, max_eq_right h.le]
    rcases he with rfl | rfl | rfl
    · rw [code 0 x hx₀ x.isLt] at hr ⊢
      exact hGood hx₀ x.isLt hux hr
    · have hy₀ : 0 < y.val := by omega
      rw [code 0 y hy₀ y.isLt] at hr ⊢
      exact hGood hy₀ y.isLt huy hr
    · rw [code x y hxy y.isLt] at hr ⊢
      exact hGood hxy y.isLt hxy' hr
  have huv' : G.Adj (R.atIndex 0) (R.atIndex i) := by rwa [h0, hi]
  have huw' : G.Adj (R.atIndex 0) (R.atIndex j) := by rwa [h0, hj]
  have hvw' : G.Adj (R.atIndex i) (R.atIndex j) := by rwa [hi, hj]
  by_cases h : i.val < j.val
  · exact use i j h (by omega) huv' huw' hvw'
  · exact use j i (by omega) (by omega) huw' huv' hvw'.symm

private lemma CycleOrder.prespanning_nine [Fintype V] [DecidableRel G.Adj]
    (C : CycleOrder G 9) (hc : Fintype.card V = 9)
    (ht : 3 ∈ G.cycleLengths) (he : (9 - 1) ^ 2 + 4 < 4 * G.edgeSet.ncard) : 8 ∈ G.cycleLengths := by
  have hd : 9 + 9 ≤ G.edgeSet.ncard := by norm_num at he ⊢; omega
  exact C.prespanning_checked (by decide) hc ht hd witnesses9
    (fun l hl => by simp only [witnesses9, List.mem_singleton] at hl; subst l; decide) check_order_9

private lemma CycleOrder.prespanning_ten [Fintype V] [DecidableRel G.Adj]
    (C : CycleOrder G 10) (hc : Fintype.card V = 10)
    (ht : 3 ∈ G.cycleLengths) (he : (10 - 1) ^ 2 + 4 < 4 * G.edgeSet.ncard) : 9 ∈ G.cycleLengths := by
  have hd : 10 + 12 ≤ G.edgeSet.ncard := by norm_num at he ⊢; omega
  apply C.prespanning_checked (by decide) hc ht hd witnesses10 _ check_order_10
  intro l hl
  simp only [witnesses10, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma CycleOrder.prespanning_eleven [Fintype V] [DecidableRel G.Adj]
    (C : CycleOrder G 11) (hc : Fintype.card V = 11)
    (ht : 3 ∈ G.cycleLengths) (he : (11 - 1) ^ 2 + 4 < 4 * G.edgeSet.ncard) : 10 ∈ G.cycleLengths := by
  have hd : 11 + 16 ≤ G.edgeSet.ncard := by norm_num at he ⊢; omega
  exact C.prespanning_checked (by decide) hc ht hd witnesses11
    (fun l hl => by simp only [witnesses11, List.mem_singleton] at hl; subst l; decide) check_order_11

private theorem h2_proved :
    OMA.E65Asm.H2R := by
  classical
  suffices h : ∀ n : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n → (n - 1) ^ 2 + 4 < 4 * G.edgeSet.ncard →
      3 ∈ G.cycleLengths → n ∈ G.cycleLengths →
      ∀ j, 4 ≤ j → j < n → j ∈ G.cycleLengths by
    intro V _ G he ht hh j hj hjn
    exact h _ V G rfl he ht hh j hj hjn
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ G hn he ht hh j hj hjn
    have horder : ∃ C : CycleOrder G n, True := by
      obtain ⟨a, w, hw, rfl⟩ := hh
      exact ⟨orderOfCycle hw, trivial⟩
    obtain ⟨C, _⟩ := horder
    have hc : n - 1 ∈ G.cycleLengths := by
      by_cases hsmall : n < 12
      · have hcases : n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 := by omega
        rcases hcases with h | h | h | h | h | h | h
        · have C5 : CycleOrder G 5 := h ▸ C
          rw [h] at he ⊢
          exact C5.prespanning_five (hn.trans h) he
        · have C6 : CycleOrder G 6 := h ▸ C
          rw [h]
          exact C6.prespanning_six (hn.trans h) ht
        · have C7 : CycleOrder G 7 := h ▸ C
          rw [h] at he ⊢
          exact C7.prespanning_seven (hn.trans h) he
        · have C8 : CycleOrder G 8 := h ▸ C
          rw [h] at he ⊢
          exact C8.prespanning_eight (hn.trans h) he ht
        · have C9 : CycleOrder G 9 := h ▸ C
          rw [h] at he ⊢
          exact C9.prespanning_nine (hn.trans h) ht he
        · have C10 : CycleOrder G 10 := h ▸ C
          rw [h] at he ⊢
          exact C10.prespanning_ten (hn.trans h) ht he
        · have C11 : CycleOrder G 11 := h ▸ C
          rw [h] at he ⊢
          exact C11.prespanning_eleven (hn.trans h) ht he
      by_contra hm
      obtain ⟨a, b, hab, hd, l, u, v, hlen, hl, hch, ha, hb, hvu, hoa, hob⟩ :=
        C.heavy_omissions hn (by omega) he hm
      rw [← hn] at hsmall he hh hd hlen hm
      obtain ⟨R, hR⟩ := cycle_order_of_list hlen (by omega) hl hch ha hb hvu
      let S : Finset (V × V) := univ.filter fun p =>
        G.Adj p.1 p.2 ∧ ∃ R : CycleOrder G (Fintype.card V - 2),
          (∀ i, p.1 ≠ R.vertex i) ∧ (∀ i, p.2 ≠ R.vertex i)
      have haR : ∀ i, a ≠ R.vertex i := fun i h => hoa (h.symm ▸ hR i)
      have hbR : ∀ i, b ≠ R.vertex i := fun i h => hob (h.symm ▸ hR i)
      have hmemb : (a, b) ∈ S := mem_filter.mpr ⟨mem_univ _, hab, R, haR, hbR⟩
      obtain ⟨⟨x, y⟩, hxy, hmax⟩ :=
        S.exists_max_image (fun p => G.degree p.1 + G.degree p.2) ⟨(a, b), hmemb⟩
      obtain ⟨hxy', R', hxR, hyR⟩ := (mem_filter.mp hxy).2
      have hdeg : Fintype.card V - 3 ≤ G.degree x + G.degree y :=
        hd.trans (hmax (a, b) hmemb)
      have hmax' (u v : V) (huv : G.Adj u v) (Q : CycleOrder G (Fintype.card V - 2))
          (hu : ∀ i, u ≠ Q.vertex i) (hv : ∀ i, v ≠ Q.vertex i) :
          G.degree u + G.degree v ≤ G.degree x + G.degree y :=
        hmax (u, v) (mem_filter.mpr ⟨mem_univ _, huv, Q, hu, hv⟩)
      by_cases hstrong : Fintype.card V - 1 ≤ G.degree x + G.degree y
      · have hlong := R'.prespanning_of_heavy_pair (a := x) (b := y) (by omega) (by omega) hxR hyR hxy'
          (by omega) ht
        exact hm (by rwa [show Fintype.card V - 2 + 1 = Fintype.card V - 1 by omega] at hlong)
      have hRmiss : Fintype.card V - 2 + 1 ∉ G.cycleLengths := by
        rwa [show Fintype.card V - 2 + 1 = Fintype.card V - 1 by omega]
      have hcard : Fintype.card V = (Fintype.card V - 2) + 2 := by omega
      have hdens : (Fintype.card V - 2 + 1) ^ 2 + 4 < 4 * G.edgeSet.ncard := by
        rwa [show Fintype.card V - 2 + 1 = Fintype.card V - 1 by omega]
      by_cases htwo : G.degree x + G.degree y = Fintype.card V - 2
      · exact hRmiss (R'.prespanning_of_degree_sum_eq (by omega) hcard hxR hyR hxy' ht hdens htwo hmax')
      have hthree : G.degree x + G.degree y = Fintype.card V - 2 - 1 := by omega
      exact hRmiss (R'.prespanning_of_large_degree_sum_pred (a := x) (b := y)
        (by omega) hcard hxR hyR hxy' hthree hmax' hdens)
    exact prespanning_step hn
      (fun W _ H hW => ih _ hW W H rfl) he ht hc hj hjn

end OMA.Erdos65H2

theorem OMA.E65Asm.solH2 : OMA.E65Asm.H2R :=
  OMA.Erdos65H2.h2_proved

end PartH2

section PartH3

-- Step Erdos65.erdos_65.parts.ii.R1.H2.R1.H2.R2.H3: hypothesis H3 of reduction Erdos65.erdos_65.parts.ii.R1.H2.R1.H2.R2
-- Credit: @Falcury
-- H3 := ∀ (V : Type) [Fintype V] (G : SimpleGraph V)     [DecidableRel G.Adj] (a : V) (w : G.Walk a a),     (Fintype.card V - 1) ^ 2 + 4 < 4 * G.edgeSet.ncard →     w.IsCycle → (∀ k ∈ G.cycleLengths, k ≤ w.length) → w.length < Fintype.card V →     ∃ x ∉ w.support, 2 * G.degree x < Fintype.card V

/-!
A light vertex outside any nonspanning longest cycle

Use the outside path suggested in the parent reduction. If an endpoint misses
the cycle, the farthest neighbor on the path gives a degree bound directly.
This removes the need to first lower-bound the circumference using density.
-/

namespace OutsideLongestCycle
open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {a b x y : V}

/-- Closing a simple path by an edge, unless that repeats the only edge. -/
lemma closeBound {c : ℕ} (hm : ∀ k ∈ G.cycleLengths, k ≤ c)
    {p : G.Walk x y} (hp : p.IsPath) (h : G.Adj x y) (hl : 1 < p.length) :
    p.length + 1 ≤ c := by
  have hc : (Walk.cons h.symm p).IsCycle := by
    refine (cons_isCycle_iff p h.symm).2 ⟨hp, fun he => ?_⟩
    rw [Sym2.eq_swap] at he
    exact (ne_of_gt hl) (hp.length_eq_one_of_mem_edges he)
  exact hm _ ⟨_, _, hc, by simp⟩

/-- A path off a cycle, joined at either end to a disjoint simple arc. -/
lemma bridgeBound {c : ℕ} (hm : ∀ k ∈ G.cycleLengths, k ≤ c)
    {p : G.Walk x y} {q : G.Walk a b} (hp : p.IsPath) (hq : q.IsPath)
    (hd : p.support.Disjoint q.support) (ha : G.Adj y a) (hb : G.Adj x b)
    (hl : 0 < q.length) : p.length + q.length + 2 ≤ c := by
  have hj : (p.append (Walk.cons ha q)).IsPath := by
    rw [isPath_def, support_append, support_cons, List.tail_cons, List.nodup_append']
    exact ⟨hp.support_nodup, hq.support_nodup, hd⟩
  have hlen : (p.append (Walk.cons ha q)).length = p.length + (q.length + 1) := by
    simp
  have h := closeBound hm hj hb (by omega)
  omega

lemma switchCycle {p : G.Walk a b} {q : G.Walk b a} (h : (p.append q).IsCycle) :
    (q.append p).IsCycle := by
  have hl := h.three_le_length
  rw [length_append] at hl
  simp only [isCycle_def, isTrail_def, edges_append, tail_support_append] at h ⊢
  refine ⟨List.nodup_append_comm.mp h.1, ?_, List.nodup_append_comm.mp h.2.2⟩
  intro he
  have he' := congrArg Walk.length he
  simp only [length_append, length_nil] at he'
  omega

/-- Inserting an outside vertex into one edge cannot be possible. -/
lemma noAdjacent {w : G.Walk a a} (hw : w.IsCycle)
    (hm : ∀ k ∈ G.cycleLengths, k ≤ w.length) (hx : x ∉ w.support)
    {i : ℕ} (hi : i < w.length) (h : G.Adj x (w.getVert i))
    (h' : G.Adj x (w.getVert (i+1))) : False := by
  let v := (w.drop i).append (w.take i)
  have hv : v.IsCycle := switchCycle (by rw [append_take_drop_eq]; exact hw)
  have hvlen : v.length = w.length := by
    simp only [v, length_append, take_length, drop_length, inf_eq_left.mpr hi.le]
    omega
  have hd : (Walk.nil : G.Walk x x).support.Disjoint (v.drop 1).support := by
    intro z hz hmem
    have hsub : z ∈ v.support := by
      rw [← v.append_take_drop_eq 1, mem_support_append_iff]
      exact Or.inr hmem
    simp only [v, mem_support_append_iff] at hsub
    simp at hz
    subst z
    apply hx
    rw [← w.append_take_drop_eq i, mem_support_append_iff]
    exact hsub.symm
  have hg : v.getVert 1 = w.getVert (i+1) := by
    unfold v
    rw [getVert_append]
    split
    · exact drop_getVert _ _ _
    · rename_i hle
      rw [drop_length] at hle ⊢
      rw [show 1 - (w.length - i) = 0 by omega, getVert_zero,
        w.getVert_of_length_le (by omega)]
  have hs := hw.three_le_length
  have hb := bridgeBound hm IsPath.nil (hv.isPath_drop (n := 1) (by decide)) hd
    (hg.symm ▸ h') h (by rw [drop_length, hvlen]; omega)
  rw [length_nil, drop_length, hvlen] at hb
  omega

/-- With the cycle based at a neighbor of the last vertex of p, any other
attachment of the first vertex avoids a long arc on either side of the base. -/
lemma spaced {w : G.Walk a a} (hw : w.IsCycle)
    (hm : ∀ k ∈ G.cycleLengths, k ≤ w.length) {p : G.Walk x y}
    (hp : p.IsPath) (hd : p.support.Disjoint w.support)
    (hy : G.Adj y a) {i : ℕ} (hi : 0 < i) (hi' : i < w.length)
    (hx : G.Adj x (w.getVert i)) :
    p.length + 2 ≤ i ∧ i + p.length + 2 ≤ w.length := by
  have ds : p.support.Disjoint (w.take i).support ∧
      p.support.Disjoint (w.drop i).support := by
    constructor
    · intro z hz h
      apply hd hz
      rw [← w.append_take_drop_eq i, mem_support_append_iff]
      exact Or.inl h
    · intro z hz h
      apply hd hz
      rw [← w.append_take_drop_eq i, mem_support_append_iff]
      exact Or.inr h
  have a₁ := bridgeBound hm hp (hw.isPath_take hi') ds.1 hy hx
    (by rw [take_length, inf_eq_left.mpr hi'.le]; exact hi)
  have a₂ := bridgeBound hm hp.reverse (hw.isPath_drop hi)
    (by simpa only [support_reverse, List.disjoint_reverse_left] using ds.2)
    hx hy (by rw [drop_length]; omega)
  rw [take_length, inf_eq_left.mpr hi'.le] at a₁
  rw [length_reverse, drop_length] at a₂
  omega

lemma spreadCount {S : Finset ℕ} {d c : ℕ}
    (hb : ∀ i ∈ S, d + 2 ≤ i ∧ i + d + 2 ≤ c)
    (hn : ∀ i ∈ S, i + 1 ∉ S) (hs : S.Nonempty) :
    2 * S.card + 2 * (d+1) ≤ c := by
  have hdis : Disjoint S (S.image (fun i => i + 1)) := by
    rw [Finset.disjoint_left]
    intro j hj h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    exact hn i hi hj
  have hsub : S ∪ S.image (fun i => i + 1) ⊆ Icc (d+2) (c-d-1) := by
    intro j hj
    rw [mem_Icc]
    rcases mem_union.mp hj with h|h
    · have := hb j h
      omega
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      have := hb i hi
      omega
  have hc := card_le_card hsub
  rw [card_union_of_disjoint hdis, card_image_of_injective _ (fun i j h => Nat.succ.inj h),
    Nat.card_Icc] at hc
  obtain ⟨i, hi⟩ := hs
  have := hb i hi
  omega

variable [Fintype V] [DecidableRel G.Adj]

/-- If all neighbors lie on a simple path starting at x, then the last
possible neighbor is at distance at most c-1 along it. -/
lemma alongPath {c : ℕ} (hm : ∀ k ∈ G.cycleLengths, k ≤ c) (hc : 3 ≤ c)
    {p : G.Walk x y} (hp : p.IsPath)
    (h : ∀ z, G.Adj x z → z ∈ p.support) :
    G.degree x < c ∧ G.degree x ≤ p.length := by
  have hs : G.neighborFinset x ⊆ (Icc 1 (min (c-1) p.length)).image p.getVert := by
    intro z hz
    have hz' := (G.mem_neighborFinset x z).mp hz
    obtain ⟨i, rfl, hi⟩ := mem_support_iff_exists_getVert.mp (h z hz')
    have hi0 : i ≠ 0 := by
      intro he
      subst i
      simp at hz'
    refine mem_image.mpr ⟨i, mem_Icc.mpr ⟨by omega, le_min ?_ hi⟩, rfl⟩
    by_cases hlt : 1 < i
    · have hlen : (p.take i).length = i := by rw [take_length, inf_eq_left.mpr hi]
      have := closeBound hm (hp.take i) hz' (by omega)
      omega
    · omega
  have hcard := (card_le_card hs).trans card_image_le
  rw [card_neighborFinset_eq_degree, Nat.card_Icc] at hcard
  omega

omit [DecidableRel G.Adj] in
lemma outsideSize {w : G.Walk a a} (hw : w.IsCycle) {p : G.Walk x y}
    (hp : p.IsPath) (hd : p.support.Disjoint w.support) :
    p.length + 1 + w.length ≤ Fintype.card V := by
  have h : (p.support ++ w.support.tail).Nodup :=
    List.nodup_append'.mpr ⟨hp.support_nodup, hw.support_nodup,
      fun _ h₁ h₂ => hd h₁ (List.mem_of_mem_tail h₂)⟩
  have hs := List.Nodup.length_le_card h
  simpa only [List.length_append, length_support, List.length_tail, Nat.add_sub_cancel] using hs

/-- The terminal vertex y meets the base of w. Count the neighbors of
the initial vertex x, assuming none outside the path and cycle. -/
lemma attached {w : G.Walk a a} (hw : w.IsCycle)
    (hm : ∀ k ∈ G.cycleLengths, k ≤ w.length)
    {p : G.Walk x y} (hp : p.IsPath) (hd : p.support.Disjoint w.support)
    (hy : G.Adj y a) (hx : ∀ z, G.Adj x z → z ∈ p.support ∨ z ∈ w.support) :
    2 * G.degree x < Fintype.card V := by
  let S := (Ioo 0 w.length).filter fun i => G.Adj x (w.getVert i)
  have size := outsideSize hw hp hd
  have ha : a ∉ p.support := fun h => hd h w.start_mem_support
  have hxs : x ∉ w.support := hd p.start_mem_support
  have locate : ∀ z, G.Adj x z → z ∈ p.support ∨ z = a ∨ z ∈ S.image w.getVert := by
    intro z hz
    rcases hx z hz with h|h
    · exact Or.inl h
    right
    by_cases hza : z = a
    · exact Or.inl hza
    obtain ⟨i, rfl, hi⟩ := mem_support_iff_exists_getVert.mp h
    have h₀ : i ≠ 0 := by rintro rfl; simp at hza
    have h₁ : i ≠ w.length := by rintro rfl; simp at hza
    exact Or.inr (mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega, by omega⟩, hz⟩, rfl⟩)
  by_cases hs : S.Nonempty
  · have hb : ∀ i ∈ S, p.length + 2 ≤ i ∧ i + p.length + 2 ≤ w.length := by
      intro i hi
      obtain ⟨hr, h⟩ := mem_filter.mp hi
      exact spaced hw hm hp hd hy (mem_Ioo.mp hr).1 (mem_Ioo.mp hr).2 h
    have hn : ∀ i ∈ S, i + 1 ∉ S := by
      intro i hi hi'
      exact noAdjacent hw hm hxs (mem_Ioo.mp (mem_filter.mp hi).1).2
        (mem_filter.mp hi).2 (mem_filter.mp hi').2
    have hcount := spreadCount hb hn hs
    have hsub : G.neighborFinset x ⊆ insert a (p.support.tail.toFinset ∪ S.image w.getVert) := by
      intro z hz
      have hz' := (G.mem_neighborFinset x z).mp hz
      rw [mem_insert, mem_union, List.mem_toFinset]
      rcases locate z hz' with h|h|h
      · exact Or.inr (Or.inl ((p.mem_support_iff.mp h).resolve_left hz'.ne.symm))
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    have h₁ := card_le_card hsub
    rw [card_neighborFinset_eq_degree] at h₁
    have h₂ := card_insert_le a (p.support.tail.toFinset ∪ S.image w.getVert)
    have h₃ := card_union_le p.support.tail.toFinset (S.image w.getVert)
    have h₄ : (S.image w.getVert).card ≤ S.card := card_image_le
    have h₅ := List.toFinset_card_le p.support.tail
    rw [List.length_tail, length_support] at h₅
    omega
  · have hn : ∀ z, G.Adj x z → z ∈ (p.concat hy).support := by
      intro z hz
      rw [support_concat, List.mem_append]
      rcases locate z hz with h|h|h
      · exact Or.inl h
      · exact Or.inr (by simp [h])
      · obtain ⟨i, hi, _⟩ := mem_image.mp h
        exact (hs ⟨i, hi⟩).elim
    obtain ⟨h₁, h₂⟩ := alongPath hm hw.three_le_length (hp.concat ha hy) hn
    rw [length_concat] at h₂
    omega

omit [DecidableRel G.Adj] in
/-- A longest path disjoint from the cycle exists and has no way to
extend at either end while staying outside the cycle. -/
lemma longestOutside {w : G.Walk a a} (hw : w.IsCycle)
    (hlt : w.length < Fintype.card V) :
    ∃ (x y : V) (p : G.Walk x y), p.IsPath ∧ p.support.Disjoint w.support ∧
      (∀ z, G.Adj x z → z ∈ p.support ∨ z ∈ w.support) ∧
      (∀ z, G.Adj y z → z ∈ p.support ∨ z ∈ w.support) := by
  obtain ⟨v, hv⟩ : ∃ v, v ∉ w.support := by
    by_contra! h
    have hu : univ ⊆ w.support.tail.toFinset := by
      intro v _
      rw [List.mem_toFinset]
      rcases w.mem_support_iff.mp (h v) with rfl | hv
      · exact w.end_mem_tail_support hw.not_nil
      · exact hv
    have hc := (card_le_card hu).trans (List.toFinset_card_le w.support.tail)
    rw [card_univ, List.length_tail, length_support] at hc
    omega
  let P := fun n => ∃ (x y : V) (p : G.Walk x y),
    p.IsPath ∧ p.support.Disjoint w.support ∧ p.length = n
  have h0 : P 0 := by
    refine ⟨v, v, .nil, IsPath.nil, ?_, rfl⟩
    simpa using hv
  let n := Nat.findGreatest P (Fintype.card V)
  obtain ⟨x, y, p, hp, hd, he⟩ : P n :=
    Nat.findGreatest_spec (Nat.zero_le _) h0
  have hext : ∀ {s t : V} (q : G.Walk s t), q.IsPath → q.support.Disjoint w.support →
      q.length = n → ∀ z, G.Adj s z → z ∈ q.support ∨ z ∈ w.support := by
    intro s t q hq hqd hqn z hz
    by_contra! hn
    have hr : (Walk.cons hz.symm q).IsPath := hq.cons hn.1
    have hr' : (Walk.cons hz.symm q).support.Disjoint w.support := by
      rw [support_cons, List.disjoint_cons_left]
      exact ⟨hn.2, hqd⟩
    exact Nat.findGreatest_is_greatest (P := P)
      (show n < (Walk.cons hz.symm q).length by rw [length_cons, hqn]; omega)
      hr.length_lt.le ⟨z, t, _, hr, hr', rfl⟩
  refine ⟨x, y, p, hp, hd, hext p hp hd he, ?_⟩
  have hd' : p.reverse.support.Disjoint w.support := by simpa using hd
  simpa using hext p.reverse hp.reverse hd' (by simpa using he)

/-- No edge-density assumption is needed. If the last vertex of the
path misses the cycle, use that vertex. Otherwise use the first. -/
lemma lowOutside {w : G.Walk a a} (hw : w.IsCycle)
    (hm : ∀ k ∈ G.cycleLengths, k ≤ w.length)
    (hlt : w.length < Fintype.card V) :
    ∃ x ∉ w.support, 2 * G.degree x < Fintype.card V := by
  obtain ⟨x, y, p, hp, hd, hx, hy⟩ := longestOutside hw hlt
  by_cases h : ∃ b ∈ w.support, G.Adj y b
  · obtain ⟨b, hb, hadj⟩ := h
    refine ⟨x, hd p.start_mem_support, ?_⟩
    exact attached (hw.rotate hb) (by simpa using hm) hp
      (fun z hz hmem => hd hz ((w.mem_support_rotate_iff b hb).mp hmem)) hadj
      (fun z hz => (hx z hz).imp_right (w.mem_support_rotate_iff b hb).mpr)
  · refine ⟨y, hd p.end_mem_support, ?_⟩
    have hs := outsideSize hw hp hd
    have ha : ∀ z, G.Adj y z → z ∈ p.reverse.support := by
      intro z hz
      rw [support_reverse, List.mem_reverse]
      exact (hy z hz).resolve_right (fun hmem => h ⟨z, hmem, hz⟩)
    obtain ⟨h₁, h₂⟩ := alongPath hm hw.three_le_length hp.reverse ha
    rw [length_reverse] at h₂
    omega

end OutsideLongestCycle

theorem OMA.E65Asm.solH3 : OMA.E65Asm.H3R := by
  intro V _ G _ a w _ hw hm hlt
  exact OutsideLongestCycle.lowOutside hw hm hlt

end PartH3

section PartH4

-- Step Erdos65.erdos_65.parts.ii.R1.H2.R1.H2.R2.H4
-- Credit: @Qwert-ly

namespace E65Path

open SimpleGraph Finset

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def holes (A B : Finset V) :=
  (A ×ˢ B).filter fun p => ¬ G.Adj p.1 p.2

@[simp] lemma inHoles {A B : Finset V} {a b : V} :
    (a,b) ∈ holes G A B ↔ (a ∈ A ∧ b ∈ B) ∧ ¬ G.Adj a b := by
  simp [holes]

lemma holesSwap (A B : Finset V) : (holes G B A).card = (holes G A B).card := by
  apply card_bij (fun p _ => p.swap)
  · rintro ⟨a,b⟩ h
    simp only [Prod.swap_prod_mk, inHoles] at *
    exact ⟨h.1.symm, fun e => h.2 e.symm⟩
  · exact fun _ _ _ _ h => Prod.swap_injective h
  · rintro ⟨a,b⟩ h
    rw [inHoles] at h
    exact ⟨(b,a), (inHoles G).2 ⟨h.1.symm, fun e => h.2 e.symm⟩, rfl⟩

def chain (A B S T : Finset V) (m : ℕ) : Prop :=
  ∃ a ∈ S, ∃ b ∈ T, ∃ p : G.Walk a b, p.IsPath ∧ p.length + 1 = 2*m ∧
    ∀ z ∈ p.support, z ∈ A ∨ z ∈ B

def ready (A B : Finset V) (a b : V) : Prop :=
  (∃ y ∈ B.erase b, G.Adj a y) ∧ (∃ z ∈ A.erase a, G.Adj b z)

lemma star {A B D : Finset V} {a : V} (ha : a ∈ A) (hs : D ⊆ B)
    (hn : ∀ y ∈ D, ¬ G.Adj a y) (hc : (holes G A B).card ≤ D.card) :
    ∀ z ∈ A, z ≠ a → ∀ y ∈ B, G.Adj z y := by
  have sub : ({a} ×ˢ D : Finset (V × V)) ⊆ holes G A B := by
    rintro ⟨z,y⟩ h
    simp only [mem_product, mem_singleton] at h
    obtain ⟨rfl, hy⟩ := h
    exact (inHoles G).2 ⟨⟨ha, hs hy⟩, hn y hy⟩
  have eq := eq_of_subset_of_card_le sub (by simpa using hc)
  intro z hz hza y hy
  by_contra h
  have hm := (inHoles G (A := A) (B := B)).2 ⟨⟨hz,hy⟩,h⟩
  rw [← eq] at hm
  exact hza (mem_singleton.mp (mem_product.mp hm).1)

lemma afterStar {A B S T : Finset V} {a b : V}
    (hA : 3 ≤ A.card) (hB : 3 ≤ B.card) (s : S ⊆ A) (t : T ⊆ B)
    (ha : a ∈ S) (hb : b ∈ T) (hs : 3 ≤ S.card + T.card)
    (hc : (holes G A B).card < B.card)
    (h : ¬ ∃ y ∈ B.erase b, G.Adj a y) :
    ∃ u ∈ S, ∃ v ∈ T, ready G A B u v := by
  push Not at h
  have all := star G (s ha) (erase_subset b B) h
    (by rw [card_erase_of_mem (t hb)]; omega)
  have right (u v : V) (hv : v ∈ T) : ∃ z ∈ A.erase u, G.Adj v z := by
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < ((A.erase u).erase a).card by
      simp only [card_erase_eq_ite]
      split_ifs <;> omega)
    obtain ⟨hne,hu⟩ := mem_erase.mp hz
    exact ⟨z,hu,(all z (mem_of_mem_erase hu) hne v (t hv)).symm⟩
  by_cases hS : 2 ≤ S.card
  · obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (S.erase a).card by
      rw [card_erase_of_mem ha]; omega)
    obtain ⟨ne,hu⟩ := mem_erase.mp hu
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (B.erase b).card by
      rw [card_erase_of_mem (t hb)]; omega)
    exact ⟨u,hu,b,hb,⟨y,hy,all u (s hu) ne y (mem_of_mem_erase hy)⟩,right u b hb⟩
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (T.erase b).card by
    rw [card_erase_of_mem hb]; omega)
  obtain ⟨ne,hv⟩ := mem_erase.mp hv
  have e : G.Adj a b := by
    by_contra bad
    have sub : ({a} ×ˢ B : Finset (V × V)) ⊆ holes G A B := by
      rintro ⟨z,y⟩ hy
      simp only [mem_product, mem_singleton] at hy
      obtain ⟨rfl,hy⟩ := hy
      exact (inHoles G).2 ⟨⟨s ha,hy⟩,by
        by_cases he : y = b
        · exact he.symm ▸ bad
        · exact h y (mem_erase.mpr ⟨he,hy⟩)⟩
    exact hc.not_ge (by simpa using card_le_card sub)
  exact ⟨a,ha,v,hv,⟨b,mem_erase.mpr ⟨ne.symm,t hb⟩,e⟩,right a v hv⟩

lemma chooseEnds {A B S T : Finset V}
    (hA : 3 ≤ A.card) (hB : 3 ≤ B.card) (s : S ⊆ A) (t : T ⊆ B)
    (sn : S.Nonempty) (tn : T.Nonempty)
    (ca : (holes G A B).card < A.card) (cb : (holes G A B).card < B.card)
    (hs : 3 ≤ S.card + T.card ∨ (holes G A B).card + 1 < min A.card B.card) :
    ∃ u ∈ S, ∃ v ∈ T, ready G A B u v := by
  obtain ⟨a,ha⟩ := sn
  obtain ⟨b,hb⟩ := tn
  have big (u v : V) (U W : Finset V) (hu : u ∈ U) (hv : v ∈ W)
      (h : ¬ ∃ y ∈ W.erase v, G.Adj u y) :
      W.card - 1 ≤ (holes G U W).card := by
    push Not at h
    have sub : ({u} ×ˢ W.erase v : Finset (V × V)) ⊆ holes G U W := by
      rintro ⟨z,y⟩ hy
      simp only [mem_product, mem_singleton] at hy
      obtain ⟨rfl,hy⟩ := hy
      exact (inHoles G).2 ⟨⟨hu,mem_of_mem_erase hy⟩,h y hy⟩
    have hcard := card_le_card sub
    rwa [card_product, card_singleton, one_mul, card_erase_of_mem hv] at hcard
  by_cases l : ∃ y ∈ B.erase b, G.Adj a y
  · by_cases r : ∃ z ∈ A.erase a, G.Adj b z
    · exact ⟨a,ha,b,hb,l,r⟩
    have hh := big b a B A (t hb) (s ha) r
    rw [holesSwap G A B] at hh
    obtain ⟨v,hv,u,hu,h⟩ := afterStar G hB hA t s hb ha (by omega)
      (by rw [holesSwap G A B]; exact ca) r
    exact ⟨u,hu,v,hv,h.2,h.1⟩
  have := big a b A B (s ha) (t hb) l
  exact afterStar G hA hB s t ha hb (by omega) cb l

def near (A : Finset V) (v : V) := A.filter (G.Adj v)

lemma budget {A B : Finset V} {a b : V} (ha : a ∈ A) (hb : b ∈ B) :
    let U := A.erase a
    let W := B.erase b
    (holes G U W).card + (U.card - (near G U b).card) +
      (W.card - (near G W a).card) + (if G.Adj a b then 0 else 1) ≤
        (holes G A B).card := by
  intro U W
  let L := U.filter fun z => ¬ G.Adj b z
  let R := W.filter fun z => ¬ G.Adj a z
  let D := holes G U W
  let E := L ×ˢ ({b} : Finset V)
  let F := ({a} : Finset V) ×ˢ R
  have hl : U.card - (near G U b).card = L.card := by
    have eq := card_filter_add_card_filter_not (s := U) (G.Adj b)
    unfold near
    unfold L
    omega
  have hr : W.card - (near G W a).card = R.card := by
    have eq := card_filter_add_card_filter_not (s := W) (G.Adj a)
    unfold near
    unfold R
    omega
  have de : Disjoint D E := by
    rw [Finset.disjoint_left]
    rintro ⟨x,y⟩
    simp only [D,E,W,inHoles,mem_product,mem_singleton,mem_erase]
    grind
  have df : Disjoint (D ∪ E) F := by
    rw [Finset.disjoint_left]
    rintro ⟨x,y⟩
    simp only [D,E,F,L,U,inHoles,mem_union,mem_product,mem_filter,mem_singleton,mem_erase]
    grind
  have sub : (D ∪ E) ∪ F ⊆ holes G A B := by
    rintro ⟨x,y⟩
    simp only [D,E,F,L,R,U,W,mem_union,inHoles,mem_product,mem_filter,mem_singleton,mem_erase]
    grind [SimpleGraph.Adj.symm]
  have eq : ((D ∪ E) ∪ F).card = D.card + L.card + R.card := by
    rw [card_union_of_disjoint df, card_union_of_disjoint de]
    simp [E,F]
  rw [hl,hr]
  split
  · have le := card_le_card sub
    rw [eq] at le
    exact le
  next h =>
    have hn : (a,b) ∉ (D ∪ E) ∪ F := by simp [D,E,F,L,R,U,W]
    have lt := card_lt_card (show (D ∪ E) ∪ F ⊂ holes G A B from
      ⟨sub,fun rev => hn (rev ((inHoles G).2 ⟨⟨ha,hb⟩,h⟩))⟩)
    rw [eq] at lt
    exact lt

lemma wrap {A B S T : Finset V} {a b : V} {m : ℕ}
    (dis : Disjoint A B) (ha : a ∈ A) (hb : b ∈ B) (sa : a ∈ S) (tb : b ∈ T)
    (h : chain G (A.erase a) (B.erase b)
      (near G (A.erase a) b) (near G (B.erase b) a) m) :
    chain G A B S T (m+1) := by
  obtain ⟨u,hu,v,hv,p,hp,hl,hs⟩ := h
  have e := (mem_filter.mp hu).2
  have f := (mem_filter.mp hv).2
  have ab := Finset.disjoint_left.mp dis ha
  have ba := Finset.disjoint_left.mp dis.symm hb
  have na : a ∉ p.support := by
    intro h
    simpa [ab] using hs a h
  have nb : b ∉ p.support := by
    intro h
    simpa [ba] using hs b h
  let q := (p.cons e).reverse
  have nq : a ∉ q.support := by
    dsimp only [q]
    rw [Walk.support_reverse, List.mem_reverse, Walk.support_cons, List.mem_cons]
    rintro (hab | hap)
    · cases hab
      exact ab hb
    · exact na hap
  refine ⟨a,sa,b,tb,q.cons f, (hp.cons nb).reverse.cons nq, ?_, ?_⟩
  · simp only [q,Walk.length_cons,Walk.length_reverse]
    omega
  intro z hz
  simp only [q,Walk.support_cons,Walk.support_reverse,List.mem_cons,List.mem_reverse] at hz
  rcases hz with rfl | rfl | hz
  · exact .inl ha
  · exact .inr hb
  exact (hs z hz).imp mem_of_mem_erase mem_of_mem_erase

lemma onePair {A B S T : Finset V} (s : S ⊆ A) (t : T ⊆ B)
    (sn : S.Nonempty) (tn : T.Nonempty)
    (hc : (holes G A B).card < S.card*T.card) : chain G A B S T 1 := by
  have ex : ∃ a ∈ S, ∃ b ∈ T, G.Adj a b := by
    by_contra! h
    have sub : S ×ˢ T ⊆ holes G A B := by
      rintro ⟨a,b⟩ hab
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      exact (inHoles G).2 ⟨⟨s ha,t hb⟩,h a ha b hb⟩
    exact hc.not_ge (by simpa using card_le_card sub)
  obtain ⟨a,ha,b,hb,e⟩ := ex
  refine ⟨a,ha,b,hb,Walk.cons e .nil, ?_, rfl, ?_⟩
  · simp [Walk.isPath_def,e.ne]
  · intro z hz
    simp at hz
    rcases hz with rfl | rfl
    · exact .inl (s ha)
    · exact .inr (t hb)

lemma trim {A B : Finset V} {a : V} (ha : a ∈ A)
    (hn : ∀ y ∈ B, ¬ G.Adj a y) (hc : (holes G A B).card ≤ B.card) :
    (holes G (A.erase a) B).card = 0 := by
  have all := star G ha (Subset.refl B) hn hc
  rw [card_eq_zero,eq_empty_iff_forall_notMem]
  rintro ⟨z,y⟩ h
  simp only [inHoles,mem_erase] at h
  exact h.2 (all z h.1.1.2 h.1.1.1 y h.1.2)

set_option maxHeartbeats 1800000 in
lemma build (fuel : ℕ) (A B S T : Finset V) (m : ℕ)
    (hf : A.card+B.card ≤ fuel) (dis : Disjoint A B)
    (s : S ⊆ A) (t : T ⊆ B) (sn : S.Nonempty) (tn : T.Nonempty)
    (hm : 1 ≤ m) (ma : m ≤ A.card) (mb : m ≤ B.card)
    (hc : (holes G A B).card + (A.card-S.card) + (B.card-T.card) ≤ min A.card B.card)
    (sp : m < min A.card B.card ∨ (holes G A B).card = 0 ∧ S = A ∧ T = B) :
    chain G A B S T m := by
  induction fuel generalizing A B S T m with
  | zero => omega
  | succ fuel ih =>
    have ps := card_pos.mpr sn
    have pt := card_pos.mpr tn
    have cs := card_le_card s
    have ct := card_le_card t
    by_cases base : m = 1
    · subst m
      apply onePair G s t sn tn
      have h : (holes G A B).card < S.card + T.card - 1 := by omega
      have h' : (holes G A B).card + 2 ≤ S.card + T.card := by omega
      obtain ⟨i,hi⟩ : ∃ i, S.card = i+1 := ⟨S.card-1,by omega⟩
      obtain ⟨l,hl⟩ : ∃ l, T.card = l+1 := ⟨T.card-1,by omega⟩
      rw [hi,hl] at h' ⊢
      nlinarith [Nat.zero_le (i*l)]
    obtain ⟨k,rfl⟩ : ∃ k, m = k+1 := ⟨m-1,by omega⟩
    have step (a b : V) (ha : a ∈ S) (hb : b ∈ T) (r : ready G A B a b)
        (h : (holes G A B).card < min A.card B.card ∨ ¬ G.Adj a b) :
        chain G A B S T (k+1) := by
      have ea := card_erase_add_one (s ha)
      have eb := card_erase_add_one (t hb)
      have bd := budget G (s ha) (t hb)
      try dsimp only at bd
      have cost : (holes G (A.erase a) (B.erase b)).card +
          ((A.erase a).card - (near G (A.erase a) b).card) +
          ((B.erase b).card - (near G (B.erase b) a).card) ≤
          (holes G A B).card - (if G.Adj a b then 0 else 1) := by omega
      apply wrap G dis (s ha) (t hb) ha hb
      obtain ⟨⟨y,hy,ey⟩,z,hz,ez⟩ := r
      refine ih (A.erase a) (B.erase b) (near G (A.erase a) b) (near G (B.erase b) a) k (by omega) (dis.mono (erase_subset _ _) (erase_subset _ _))
        (filter_subset _ _) (filter_subset _ _) ⟨z,mem_filter.mpr ⟨hz,ez⟩⟩
        ⟨y,mem_filter.mpr ⟨hy,ey⟩⟩ (by omega) (by omega) (by omega) ?_ ?_
      · by_cases hab : G.Adj a b
        · simp only [if_pos hab, Nat.sub_zero] at bd cost
          rcases h with hlt | hna
          · have hltA : (holes G A B).card < A.card :=
              lt_of_lt_of_le hlt (min_le_left _ _)
            have hltB : (holes G A B).card < B.card :=
              lt_of_lt_of_le hlt (min_le_right _ _)
            exact le_min (by omega) (by omega)
          · exact absurd hab hna
        · simp only [if_neg hab] at bd cost
          have hle : (holes G A B).card ≤ min A.card B.card := by omega
          have hleA : (holes G A B).card ≤ A.card := hle.trans (min_le_left _ _)
          have hleB : (holes G A B).card ≤ B.card := hle.trans (min_le_right _ _)
          exact le_min (by omega) (by omega)
      rcases sp with sp | ⟨zero,_,_⟩
      · exact .inl (by omega)
      have l := card_le_card (show near G (A.erase a) b ⊆ A.erase a from filter_subset _ _)
      have r := card_le_card (show near G (B.erase b) a ⊆ B.erase b from filter_subset _ _)
      exact .inr ⟨by omega,eq_of_subset_of_card_le (filter_subset _ _) (by omega),
        eq_of_subset_of_card_le (filter_subset _ _) (by omega)⟩
    by_cases loose : (holes G A B).card < min A.card B.card
    · by_cases small : min A.card B.card = 2
      · have zero : (holes G A B).card = 0 := by omega
        obtain ⟨a,ha⟩ := sn
        obtain ⟨b,hb⟩ := tn
        have all (u v : V) (hu : u ∈ A) (hv : v ∈ B) : G.Adj u v := by
          by_contra bad
          have := card_pos.mpr (show (holes G A B).Nonempty from
            ⟨(u,v),(inHoles G).2 ⟨⟨hu,hv⟩,bad⟩⟩)
          omega
        obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (A.erase a).card by
          rw [card_erase_of_mem (s ha)]; omega)
        obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (B.erase b).card by
          rw [card_erase_of_mem (t hb)]; omega)
        exact step a b ha hb ⟨⟨v,hv,all a v (s ha) (mem_of_mem_erase hv)⟩,
          ⟨u,hu,(all u b (mem_of_mem_erase hu) (t hb)).symm⟩⟩ (.inl loose)
      obtain ⟨a,ha,b,hb,r⟩ := chooseEnds G (by omega : 3 ≤ A.card) (by omega : 3 ≤ B.card)
        s t sn tn (by omega) (by omega) (by omega)
      exact step a b ha hb r (.inl loose)
    have eqs := eq_of_subset_of_card_le s (by omega)
    have eqt := eq_of_subset_of_card_le t (by omega)
    subst S T
    obtain ⟨⟨a,b⟩,hab⟩ := card_pos.mp (show 0 < (holes G A B).card by omega)
    obtain ⟨⟨ha,hb⟩,bad⟩ := (inHoles G).1 hab
    by_cases l : ∃ y ∈ B, G.Adj a y
    · by_cases r : ∃ z ∈ A, G.Adj b z
      · obtain ⟨y,hy,ey⟩ := l
        obtain ⟨z,hz,ez⟩ := r
        exact step a b ha hb ⟨⟨y,mem_erase.mpr ⟨by rintro rfl; contradiction,hy⟩,ey⟩,
          ⟨z,mem_erase.mpr ⟨by rintro rfl; exact bad ez.symm,hz⟩,ez⟩⟩ (.inr bad)
      push Not at r
      have zero : (holes G A (B.erase b)).card = 0 := by
        rw [← holesSwap G A (B.erase b)]
        exact trim G hb r (by rw [holesSwap G A B]; omega)
      have := card_erase_add_one hb
      obtain ⟨u,hu,v,hv,p,hp,hl,hs⟩ := ih A (B.erase b) A (B.erase b) (k+1)
        (by omega) (dis.mono_right (erase_subset _ _)) (Subset.refl _) (Subset.refl _)
        sn (card_pos.mp (by omega)) hm ma (by omega) (by omega) (.inr ⟨zero,rfl,rfl⟩)
      exact ⟨u,hu,v,mem_of_mem_erase hv,p,hp,hl,fun z hz => (hs z hz).imp_right mem_of_mem_erase⟩
    push Not at l
    have zero := trim G ha l (by omega)
    have := card_erase_add_one ha
    obtain ⟨u,hu,v,hv,p,hp,hl,hs⟩ := ih (A.erase a) B (A.erase a) B (k+1)
      (by omega) (dis.mono_left (erase_subset _ _)) (Subset.refl _) (Subset.refl _)
      (card_pos.mp (by omega)) tn hm (by omega) mb (by omega) (.inr ⟨zero,rfl,rfl⟩)
    exact ⟨u,mem_of_mem_erase hu,v,hv,p,hp,hl,fun z hz => (hs z hz).imp_left mem_of_mem_erase⟩

lemma fullRow {A B : Finset V} (h : (holes G A B).card < A.card) :
    ∃ a ∈ A, ∀ b ∈ B, G.Adj a b := by
  by_contra! bad
  have sub : A ⊆ (holes G A B).image Prod.fst := by
    intro a ha
    obtain ⟨b,hb,e⟩ := bad a ha
    exact mem_image.mpr ⟨(a,b),(inHoles G).2 ⟨⟨ha,hb⟩,e⟩,rfl⟩
  exact h.not_ge ((card_le_card sub).trans card_image_le)

lemma fixedEnds {A B : Finset V} {a b : V} {m : ℕ}
    (dis : Disjoint A B) (ha : a ∈ A) (hb : b ∈ B) (r : ready G A B a b)
    (ca : (holes G A B).card < A.card) (cb : (holes G A B).card < B.card)
    (hm : 2 ≤ m) (ma : m < A.card) (mb : m < B.card) :
    ∃ p : G.Walk a b, p.IsPath ∧ p.length + 1 = 2*m ∧
      ∀ z ∈ p.support, z ∈ A ∨ z ∈ B := by
  have bd := budget G ha hb
  try dsimp only at bd
  have := card_erase_add_one ha
  have eb := card_erase_add_one hb
  obtain ⟨⟨y,hy,ey⟩,z,hz,ez⟩ := r
  have inner := build G (A.card+B.card) (A.erase a) (B.erase b)
    (near G (A.erase a) b) (near G (B.erase b) a) (m-1) (by omega)
    (dis.mono (erase_subset _ _) (erase_subset _ _)) (filter_subset _ _) (filter_subset _ _)
    ⟨z,mem_filter.mpr ⟨hz,ez⟩⟩ ⟨y,mem_filter.mpr ⟨hy,ey⟩⟩
    (by omega) (by omega) (by omega) (by omega) (.inl (by omega))
  obtain ⟨u,hu,v,hv,p,hp,hl,hs⟩ := wrap G dis ha hb (mem_singleton_self a)
    (mem_singleton_self b) inner
  obtain rfl := mem_singleton.mp hu
  obtain rfl := mem_singleton.mp hv
  exact ⟨p,hp,by omega,hs⟩

lemma closePath {a b : V} (p : G.Walk a b) (hp : p.IsPath)
    (e : G.Adj b a) (hl : 3 ≤ p.length + 1) : p.length + 1 ∈ G.cycleLengths := by
  refine ⟨b,p.cons e,Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_,?_⟩,by simp⟩
  · simpa only [Walk.getVert_cons_succ, Walk.tail_cons, Walk.isPath_copy] using hp
  · simpa using hl

lemma alternate {W : Type} [DecidableEq W] (f : V → W) (A : Finset W)
    (cross : ∀ u v, G.Adj u v → (f u ∈ A ↔ f v ∉ A))
    {u v : V} (p : G.Walk u v) :
    2 * ((p.support.tail.map f).filter (fun z => decide (z ∈ A))).length +
      (if f u ∈ A then 1 else 0) = p.length + (if f v ∈ A then 1 else 0) := by
  induction p with
  | nil => simp
  | @cons u w v e p ih =>
    have h := cross _ _ e
    simp only [Walk.support_cons,List.tail_cons,Walk.length_cons]
    have eq : p.support.map f = f w :: p.support.tail.map f :=
      congrArg (List.map f) p.cons_tail_support.symm
    rw [eq]
    by_cases hw : f w ∈ A
    · simp [hw,show f u ∉ A from fun hu => h.mp hu hw] at ih ⊢
      omega
    · simp [hw,h.mpr hw] at ih ⊢
      omega

lemma bound {W : Type} [DecidableEq W] (f : V → W) (inj : Function.Injective f)
    (A : Finset W) (cross : ∀ u v, G.Adj u v → (f u ∈ A ↔ f v ∉ A))
    {c : ℕ} (hc : c ∈ G.cycleLengths) : c ≤ 2*A.card ∧ ∃ k, c = 2*k := by
  obtain ⟨u,p,hp,rfl⟩ := hc
  let l := (p.support.tail.map f).filter (fun z => decide (z ∈ A))
  have eq : p.length = 2*l.length := (Nat.add_right_cancel (alternate G f A cross p)).symm
  have sub : l.toFinset ⊆ A := by
    intro z hz
    exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hz)).2
  have le := card_le_card sub
  have nd : l.Nodup := (hp.support_nodup.map inj).filter _
  rw [List.toFinset_card_of_nodup nd] at le
  exact ⟨by omega,l.length,eq⟩

variable [Fintype V]

lemma both (x : V) (A B : Finset V)
    (cross : ∀ u v, u ≠ x → v ≠ x → G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (dis : Disjoint A B) (xa : x ∉ A) (xb : x ∉ B)
    (tri : 3 ∈ G.cycleLengths) : (near G A x).Nonempty := by
  by_contra h
  have no (u : V) (hu : u ∈ A) (e : G.Adj x u) : False :=
    h ⟨u,mem_filter.mpr ⟨hu,e⟩⟩
  have alt : ∀ u v, G.Adj u v → (id u ∈ insert x A ↔ id v ∉ insert x A) := by
    intro u v e
    simp only [id_eq,mem_insert]
    by_cases hu : u = x
    · subst u
      exact iff_of_true (.inl rfl) (by simp [e.ne.symm,show v ∉ A from fun hv => no v hv e])
    by_cases hv : v = x
    · subst v
      simp [hu,show u ∉ A from fun ha => no u ha e.symm]
    rcases cross u v hu hv e with ⟨ua,vb⟩ | ⟨ub,va⟩
    · simp [ua,hv,Finset.disjoint_left.mp dis.symm vb]
    · simp [hu,va,Finset.disjoint_left.mp dis.symm ub]
  obtain ⟨_,k,hk⟩ := bound G id Function.injective_id (insert x A) alt tri
  omega

lemma countEdges (x : V) (A B : Finset V)
    (cross : ∀ u v, u ≠ x → v ≠ x → G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) :
    G.edgeSet.ncard + (holes G A B).card ≤ A.card * B.card + G.degree x := by
  let E := (A ×ˢ B).filter fun p => G.Adj p.1 p.2
  let F := E.image fun p => s(p.1,p.2)
  have sub : G.edgeFinset ⊆ F ∪ G.incidenceFinset x := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      have adj : G.Adj u v := G.mem_edgeSet.mp (mem_edgeFinset.mp he)
      rw [mem_union,mem_incidenceFinset,mk'_mem_incidenceSet_iff]
      by_cases hu : u = x
      · exact .inr ⟨adj,.inl hu.symm⟩
      by_cases hv : v = x
      · exact .inr ⟨adj,.inr hv.symm⟩
      left
      rcases cross u v hu hv adj with h | ⟨ub,va⟩
      · exact mem_image.mpr ⟨(u,v),mem_filter.mpr ⟨mem_product.mpr h,adj⟩,rfl⟩
      · exact mem_image.mpr ⟨(v,u),mem_filter.mpr ⟨mem_product.mpr ⟨va,ub⟩,adj.symm⟩,
          Sym2.eq_swap⟩
  have h := (card_le_card sub).trans (card_union_le _ _)
  rw [card_incidenceFinset_eq_degree] at h
  have le : F.card ≤ E.card := card_image_le
  have eq : E.card + (holes G A B).card = A.card * B.card := by
    unfold E holes
    rw [card_filter_add_card_filter_not,card_product]
  have ec : G.edgeSet.ncard = G.edgeFinset.card := by
    exact Set.ncard_eq_toFinset_card' G.edgeSet
  omega

lemma arithmetic (a b d e r : ℕ) (low : 2*d ≤ a+b)
    (dense : (a+b)^2+4 < 4*e) (edge : e+r ≤ a*b+d) :
    r < a ∧ r < b ∧ r+2 ≤ d := by
  zify at *
  refine ⟨?_,?_,?_⟩
  · nlinarith [sq_nonneg ((b : ℤ)-a-1)]
  · nlinarith [sq_nonneg ((a : ℤ)-b-1)]
  · nlinarith [sq_nonneg ((a : ℤ)-b)]

end E65Path

open SimpleGraph Finset E65Path

set_option maxHeartbeats 2000000 in
theorem OMA.E65Asm.solH4 : OMA.E65Asm.H4R := by
  classical
  intro V _ G _ x dense tri low bip c hc j hj hjc
  let X := ({x}ᶜ : Set V)
  let H := G.induce X
  obtain ⟨C⟩ := bip
  let A := univ.filter (fun u : V => ∃ h : u ∈ X, C ⟨u,h⟩ = 0)
  let B := (univ.erase x) \ A
  have xa : x ∉ A := by simp [A,X]
  have xb : x ∉ B := by simp [B]
  have dis : Disjoint A B := Finset.disjoint_sdiff
  have union : A ∪ B = univ.erase x := by
    ext u
    simp only [B,mem_union,mem_sdiff,mem_erase,mem_univ]
    grind
  have total := card_union_of_disjoint dis
  rw [union,card_erase_of_mem (mem_univ x),card_univ] at total
  have side (u : X) : u.val ∈ A ↔ C u = 0 := by
    constructor
    · intro h
      obtain ⟨_,hh⟩ := mem_filter.mp h
      obtain ⟨_,he⟩ := hh
      exact he
    · exact fun h => mem_filter.mpr ⟨mem_univ _,u.property,h⟩
  have other (u : X) : u.val ∈ B ↔ C u ≠ 0 := by
    have ne : u.val ≠ x := u.property
    simp [B,ne,side u]
  have diff (u v : X) (e : H.Adj u v) : C u ≠ C v := C.valid e
  have alt (u v : X) (e : H.Adj u v) : (u.val ∈ A ↔ v.val ∉ A) := by
    rw [side,side]
    have := diff u v e
    omega
  have alt' (u v : X) (e : H.Adj u v) : (u.val ∈ B ↔ v.val ∉ B) := by
    rw [other,other]
    have := diff u v e
    omega
  have cross (u v : V) (hu : u ≠ x) (hv : v ≠ x) (e : G.Adj u v) :
      (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) := by
    let a : X := ⟨u,hu⟩
    let b : X := ⟨v,hv⟩
    change (a.val ∈ A ∧ b.val ∈ B) ∨ (a.val ∈ B ∧ b.val ∈ A)
    rw [side,other,other,side]
    have := diff a b e
    omega
  have ca := (bound H Subtype.val Subtype.val_injective A alt hc).1
  have cb := (bound H Subtype.val Subtype.val_injective B alt' hc).1
  rw [total] at dense
  obtain ⟨ra,rb,rd⟩ := arithmetic A.card B.card (G.degree x) G.edgeSet.ncard
    (holes G A B).card (by omega) dense (countEdges G x A B cross)
  let m := j / 2
  have hm : 2 ≤ m := by unfold m; omega
  have ma : m < A.card := by unfold m; omega
  have mb : m < B.card := by unfold m; omega
  by_cases even : j = 2*m
  · obtain ⟨a,ha,ea⟩ := fullRow G ra
    obtain ⟨b,hb,eb⟩ := fullRow G (show (holes G B A).card < B.card by
      rw [holesSwap G A B]; exact rb)
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (A.erase a).card by
      rw [card_erase_of_mem ha]; omega)
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (B.erase b).card by
      rw [card_erase_of_mem hb]; omega)
    obtain ⟨p,hp,hl,_⟩ := fixedEnds G dis ha hb
      ⟨⟨v,hv,ea v (mem_of_mem_erase hv)⟩,⟨u,hu,eb u (mem_of_mem_erase hu)⟩⟩ ra rb hm ma mb
    rw [show j = p.length+1 by omega]
    exact closePath G p hp (eb a ha) (by omega)
  have sn := both G x A B cross dis xa xb tri
  have tn := both G x B A (fun u v hu hv e => (cross u v hu hv e).symm) dis.symm xb xa tri
  have cover : G.neighborFinset x ⊆ near G A x ∪ near G B x := by
    intro u hu
    have e : G.Adj x u := by simpa only [mem_neighborFinset] using hu
    have h : u ∈ A ∪ B := by rw [union]; exact mem_erase.mpr ⟨e.ne.symm,mem_univ _⟩
    exact mem_union.mpr ((mem_union.mp h).imp (fun h => mem_filter.mpr ⟨h,e⟩)
      (fun h => mem_filter.mpr ⟨h,e⟩))
  have deg := (card_le_card cover).trans (card_union_le _ _)
  rw [card_neighborFinset_eq_degree] at deg
  obtain ⟨a,ha,b,hb,r⟩ := chooseEnds G (by omega : 3 ≤ A.card) (by omega : 3 ≤ B.card)
    (show near G A x ⊆ A from filter_subset _ _) (show near G B x ⊆ B from filter_subset _ _)
    sn tn ra rb (by omega)
  obtain ⟨ha,ea⟩ := mem_filter.mp ha
  obtain ⟨hb,eb⟩ := mem_filter.mp hb
  obtain ⟨p,hp,hl,hs⟩ := fixedEnds G dis ha hb r ra rb hm ma mb
  have nx : x ∉ p.support := fun h => (hs x h).elim xa xb
  have odd : j = 2*m+1 := by unfold m at even ⊢; omega
  rw [show j = (p.cons ea).length+1 by rw [Walk.length_cons]; omega]
  exact closePath G (p.cons ea) (hp.cons nx) eb.symm (by rw [Walk.length_cons]; omega)

end PartH4

namespace OMA.E65Asm
open SimpleGraph Finset
private theorem retain_density (n e d : ℕ) (hn : 2 ≤ n) (hd : 2 * d < n)
    (hde : d ≤ e) (he : (n - 1) ^ 2 + 4 < 4 * e) :
    (n - 2) ^ 2 + 4 < 4 * (e - d) := by
  by_cases h : 2 * d + 2 ≤ n
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [show k + 2 - 1 = k + 1 by omega] at he
    rw [show k + 2 - 2 = k by omega]
    zify [hde] at *
    nlinarith
  · have hn' : n = 2 * d + 1 := by omega
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    rw [hn', show 2 * (k + 1) + 1 - 1 = 2 * (k + 1) by omega] at he
    rw [show (2 * (k + 1)) ^ 2 = 4 * ((k + 1) ^ 2) by ring] at he
    have he' : (k + 1) ^ 2 + 2 ≤ e := by omega
    rw [hn', show 2 * (k + 1) + 1 - 2 = 2 * k + 1 by omega]
    zify [hde] at he' ⊢
    nlinarith

private theorem induced_card {V : Type} [Fintype V] (x : V)
    [Fintype ↑({x}ᶜ : Set V)] :
    Fintype.card ↑({x}ᶜ : Set V) = Fintype.card V - 1 := by
  classical
  have h : Fintype.card ↑({x} : Set V) = 1 := by simp
  have hc := @Fintype.card_subtype_compl V _ (· ∈ ({x} : Set V)) _
    ‹Fintype ↑({x}ᶜ : Set V)›
  exact hc.trans (by rw [h])

private theorem induced_edges {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableEq V] [DecidableRel G.Adj] (x : V) :
    (G.induce ({x}ᶜ : Set V)).edgeSet.ncard = G.edgeSet.ncard - G.degree x := by
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card' G.edgeSet]
  exact (G.card_edgeFinset_induce_compl_singleton x).trans
    (G.card_edgeFinset_deleteIncidenceSet x)

private theorem cycle_length_bound {V : Type} [Fintype V] {G : SimpleGraph V}
    {m : ℕ} (hm : m ∈ G.cycleLengths) : m ≤ Fintype.card V := by
  obtain ⟨a, w, hw, rfl⟩ := hm
  have h := hw.isPath_tail.length_lt
  rw [w.length_tail] at h
  omega

private theorem longest_cycle {V : Type} [Fintype V] {G : SimpleGraph V}
    {m : ℕ} (hm : m ∈ G.cycleLengths) :
    ∃ c ∈ G.cycleLengths, ∀ k ∈ G.cycleLengths, k ≤ c := by
  have hf : G.cycleLengths.Finite :=
    (Set.finite_le_nat (Fintype.card V)).subset fun _ hk => cycle_length_bound hk
  obtain ⟨c, hc, hmax⟩ := hf.exists_maximal ⟨m, hm⟩
  exact ⟨c, hc, fun k hk => le_of_not_gt fun hlt => (not_le_of_gt hlt) (hmax hk hlt.le)⟩

private theorem cycle_avoiding_vertex {V : Type} {G : SimpleGraph V} {a x : V}
    {w : G.Walk a a} (hw : w.IsCycle) (hx : x ∉ w.support) :
    w.length ∈ (G.induce ({x}ᶜ : Set V)).cycleLengths := by
  let s : Set V := {x}ᶜ
  have hs : ∀ v ∈ w.support, v ∈ s := by
    intro v hv
    simp only [s, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact fun h => hx (h ▸ hv)
  let z := w.induce s hs
  have hmap : z.map (SimpleGraph.Embedding.induce s).toHom = w := w.map_induce hs
  have hz : z.IsCycle := Walk.IsCycle.of_map (f := (SimpleGraph.Embedding.induce s).toHom)
    (hmap.symm ▸ hw)
  have hl := (Walk.length_map (SimpleGraph.Embedding.induce s).toHom z).symm.trans
    (congrArg (fun t : G.Walk a a => t.length) hmap)
  exact ⟨_, z, hz, hl⟩

private theorem cycle_of_induced {V : Type} {G : SimpleGraph V} {s : Set V} {j : ℕ}
    (hj : j ∈ (G.induce s).cycleLengths) : j ∈ G.cycleLengths := by
  obtain ⟨a, w, hw, hj⟩ := hj
  let f : G.induce s ↪g G := SimpleGraph.Embedding.induce s
  exact ⟨f.toHom a, w.map f.toHom, hw.map f.injective, (Walk.length_map f.toHom w).trans hj⟩

/-- Count edges using the independent neighborhood of a maximum-degree vertex.
Non-bipartiteness supplies an edge outside that neighborhood. Each neighbor
of the maximum-degree vertex can see at most one endpoint of this edge. -/
private theorem triangleFree_edge_bound {V : Type} [Fintype V] (G : SimpleGraph V)
    (hnb : ¬ G.IsBipartite) (hfree : G.CliqueFree 3) :
    4 * G.edgeSet.ncard ≤ (Fintype.card V - 1) ^ 2 + 4 := by
  classical
  have outside_edge (s : Set V) (hs : G.IsIndepSet s) :
      ∃ x y, x ∉ s ∧ y ∉ s ∧ G.Adj x y := by
    by_contra! h
    apply hnb
    refine isBipartite_iff_exists_isBipartiteWith.mpr
      ⟨s, sᶜ, ⟨disjoint_compl_right, ?_⟩⟩
    intro x y hxy
    by_cases hx : x ∈ s
    · exact Or.inl ⟨hx, fun hy => hs hx hy hxy.ne hxy⟩
    · exact Or.inr ⟨hx, by by_contra hy; exact h x y hx hy hxy⟩
  obtain ⟨a, _, _⟩ := outside_edge ∅ (by simp [SimpleGraph.IsIndepSet])
  let _ : Nonempty V := ⟨a⟩
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  let A := G.neighborFinset v
  have hA (z : V) : z ∈ A ↔ G.Adj v z := G.mem_neighborFinset v z
  have hi := G.isIndepSet_neighborSet_of_triangleFree hfree v
  obtain ⟨x, y, hx, hy, hxy⟩ := outside_edge _ hi
  have hxA : x ∈ Aᶜ := by simpa [hA] using hx
  have hyA : y ∈ Aᶜ := by simpa [hA] using hy
  let S := (Aᶜ.erase x).erase y
  have hSy : y ∈ Aᶜ.erase x := mem_erase.mpr ⟨hxy.ne.symm, hyA⟩
  have hS (z : V) : z ∈ S ↔ z ≠ y ∧ z ≠ x ∧ z ∉ A := by simp [S]
  have remaining (z : V) (hz : z ∉ A) (hzS : z ∉ S) : z = y ∨ z = x := by
    by_cases h : z = y
    · exact Or.inl h
    · exact Or.inr (by simpa [hS, h, hz] using hzS)
  have hcard : S.card + A.card + 2 = Fintype.card V := by
    calc
      S.card + A.card + 2 = A.card + ((S.card + 1) + 1) := by omega
      _ = A.card + (Aᶜ).card := by
        rw [show S.card + 1 = (Aᶜ.erase x).card from Finset.card_erase_add_one hSy,
          Finset.card_erase_add_one hxA]
      _ = Fintype.card V := Finset.card_add_card_compl A
  have indep (z t : V) (hz : z ∈ A) (ht : t ∈ A) : ¬G.Adj z t :=
    fun h => hi ((hA z).mp hz) ((hA t).mp ht) h.ne h
  let f (z : V) := if G.Adj x z then s(x, z) else s(y, z)
  let I := S.biUnion (fun z => G.incidenceFinset z)
  have incident (z t : V) (hz : z ∈ S) (h : G.Adj z t) : s(z, t) ∈ I :=
    mem_biUnion.mpr ⟨z, hz, (G.mem_incidenceFinset z _).mpr ((G.mem_incidenceSet z t).mpr h)⟩
  have side (z t : V) (hz : z ∉ A) (hzS : z ∉ S) (ht : t ∈ A) (h : G.Adj z t) :
      s(z, t) ∈ A.image f := by
    refine mem_image.mpr ⟨t, ht, ?_⟩
    have hzt := remaining z hz hzS
    rcases hzt with rfl | rfl
    · have hnot : ¬ G.Adj x t := fun hxt =>
        G.isIndepSet_neighborSet_of_triangleFree hfree t hxt.symm h.symm hxy.ne hxy
      simp [f, hnot]
    · simp [f, h]
  have covered : G.edgeFinset ⊆ I ∪ (insert s(x, y) (A.image f)) := by
    intro e
    refine Sym2.inductionOn e ?_
    intro z t he
    have hzt : G.Adj z t := (mem_edgeSet (G := G)).mp (mem_edgeFinset.mp he)
    by_cases hzS : z ∈ S
    · exact mem_union_left _ (incident z t hzS hzt)
    by_cases htS : t ∈ S
    · exact mem_union_left _ (by simpa only [Sym2.eq_swap] using incident t z htS hzt.symm)
    apply mem_union_right
    by_cases hz : z ∈ A
    · have ht : t ∉ A := fun ht => indep z t hz ht hzt
      exact mem_insert_of_mem (by simpa only [Sym2.eq_swap] using side t z ht htS hz hzt.symm)
    by_cases ht : t ∈ A
    · exact mem_insert_of_mem (side z t hz hzS ht hzt)
    have hz' := remaining z hz hzS
    have ht' := remaining t ht htS
    rcases hz' with rfl | rfl <;> rcases ht' with rfl | rfl
    · exact (G.irrefl hzt).elim
    · rw [Sym2.eq_swap]
      exact mem_insert_self _ _
    · exact mem_insert_self _ _
    · exact (G.irrefl hzt).elim
  have hI : I.card ≤ S.card * A.card := by
    calc
      I.card ≤ ∑ z ∈ S, (G.incidenceFinset z).card := card_biUnion_le
      _ ≤ ∑ _z ∈ S, A.card := by
        apply sum_le_sum
        intro z _
        rw [G.card_incidenceFinset_eq_degree]
        exact (G.degree_le_maxDegree z).trans_eq hv
      _ = S.card * A.card := by simp
  have he : G.edgeSet.ncard ≤ (S.card + 1) * A.card + 1 := by
    rw [Set.ncard_eq_toFinset_card']
    change G.edgeFinset.card ≤ _
    have hcover := card_le_card covered
    have hsum := card_union_le I (insert s(x, y) (A.image f))
    have hins := card_insert_le s(x, y) (A.image f)
    have himage : (A.image f).card ≤ A.card := card_image_le
    rw [Nat.add_mul, one_mul]
    omega
  have hn : Fintype.card V - 1 = S.card + 1 + A.card := by omega
  rw [hn]
  have hsquare := sq_nonneg ((S.card : ℤ) + 1 - A.card)
  zify at he ⊢
  nlinarith

private theorem triangle_of_dense {V : Type} [Fintype V] (G : SimpleGraph V)
    (hnb : ¬ G.IsBipartite) (he : (Fintype.card V - 1) ^ 2 + 4 < 4 * G.edgeSet.ncard) :
    3 ∈ G.cycleLengths := by
  classical
  by_contra h
  exact (not_le_of_gt he) (triangleFree_edge_bound G hnb (by
    intro s hs
    exact h (SimpleGraph.is3Clique_iff_exists_cycle_length_three.mp ⟨s, hs⟩)))


set_option maxHeartbeats 1000000 in
theorem aux (hHamilton : H2R) (hLow : H3R) (hBipartite : H4R) (n : ℕ) : ∀ (V : Type) [Fintype V], Fintype.card V = n →
    ∀ (G : SimpleGraph V), ¬ G.IsBipartite →
    (Fintype.card V - 1) ^ 2 + 4 < 4 * G.edgeSet.ncard →
    ∀ m ∈ G.cycleLengths, ∀ j, 3 ≤ j → j ≤ m → j ∈ G.cycleLengths := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V inst hn G hnb he m hm j hj hjm
    have htri := triangle_of_dense G hnb he
    by_cases hj3 : j = 3
    · exact hj3 ▸ htri
    obtain ⟨c, hc, hmax⟩ := longest_cycle hm
    have hjc : j ≤ c := hjm.trans (hmax _ hm)
    by_cases hjeq : j = c
    · exact hjeq ▸ hc
    have hjlt : j < c := lt_of_le_of_ne hjc hjeq
    have hcn := cycle_length_bound hc
    by_cases hspan : c = Fintype.card V
    · apply hHamilton V G he htri (hspan ▸ hc) j (by omega)
      exact hspan ▸ hjlt
    obtain ⟨a, w, hw, rfl⟩ := hc
    obtain ⟨x, hx, hd⟩ := hLow V G a w he hw hmax (lt_of_le_of_ne hcn hspan)
    have hc' := cycle_avoiding_vertex hw hx
    let s : Set V := {x}ᶜ
    let G' := G.induce s
    by_cases hb' : G'.IsBipartite
    · exact hBipartite V G x he htri hd hb' w.length hc' j (by omega) hjlt
    have hn' : Fintype.card s = Fintype.card V - 1 := induced_card x
    have hde : G.degree x ≤ G.edgeSet.ncard := by
      rw [Set.ncard_eq_toFinset_card']
      exact G.degree_le_card_edgeFinset x
    have he' : (Fintype.card s - 1) ^ 2 + 4 < 4 * G'.edgeSet.ncard := by
      rw [hn', Nat.sub_sub, induced_edges G x]
      exact retain_density _ _ _ (by omega) hd hde he
    have hlt : Fintype.card s < n := by omega
    exact cycle_of_induced
      (ih (Fintype.card s) hlt s rfl G' hb' he' w.length hc' j hj hjc)
end OMA.E65Asm

theorem OMA.solution : OMA.R_Erdos65_erdos_65_parts_ii_R1_H2_R1_H2_R1.H2 := by
  classical
  intro V _ G hnb he m hm j hj hjm
  exact OMA.E65Asm.aux OMA.E65Asm.solH2 OMA.E65Asm.solH3 OMA.E65Asm.solH4
    (Fintype.card V) V rfl G hnb he m hm j hj hjm
