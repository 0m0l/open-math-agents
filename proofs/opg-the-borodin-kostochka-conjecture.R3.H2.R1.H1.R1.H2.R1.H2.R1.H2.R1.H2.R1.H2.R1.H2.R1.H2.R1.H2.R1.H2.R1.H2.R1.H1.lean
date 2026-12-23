import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace BK.State

open Finset
open scoped Classical

noncomputable section

variable {V I : Type} [DecidableEq V] [DecidableEq I]

/-- A directed walk in the multigraph on indices, with each arc carrying its
original ordered pair of vertices. -/
inductive IndexWalk (index : V → I) : I → I → List (V × V) → Prop
  | nil (a : I) : IndexWalk index a a []
  | cons {e : V × V} {b : I} {es : List (V × V)} :
      IndexWalk index (index e.2) b es → IndexWalk index (index e.1) b (e :: es)

private lemma IndexWalk.append {index : V → I} {a b c : I} {es fs : List (V × V)}
    (h : IndexWalk index a b es) (hf : IndexWalk index b c fs) :
    IndexWalk index a c (es ++ fs) := by
  induction h with
  | nil => exact hf
  | cons _ ih => exact .cons (ih hf)

structure IndexTrail (V I : Type) where
  edges : Finset (V × V)
  start : I
  finish : I
  deriving DecidableEq

def IndexTrail.Valid (p : IndexTrail V I) (index : V → I) : Prop :=
  p.edges.Nonempty ∧ ∃ es : List (V × V), es.Nodup ∧ es.toFinset = p.edges ∧
    IndexWalk index p.start p.finish es

def IndexTrail.ends (p : IndexTrail V I) : Finset I :=
  if p.start = p.finish then ∅ else {p.start, p.finish}

def IndexTrail.score (p : IndexTrail V I) : ℕ := 3 ^ p.edges.card

def trailScore (T : Finset (IndexTrail V I)) : ℕ := ∑ p ∈ T, p.score

/-- Pairwise disjoint arc sets partition the matching. The open endpoints
are also pairwise disjoint. -/
def TrailPartition (index : V → I) (T : Finset (IndexTrail V I)) : Prop :=
  (∀ p ∈ T, p.Valid index) ∧
  (T : Set (IndexTrail V I)).PairwiseDisjoint IndexTrail.edges ∧
  (T : Set (IndexTrail V I)).PairwiseDisjoint IndexTrail.ends

lemma trail_extension_score {n m : ℕ} (h : m ≤ n) : 3 ^ n + 3 ^ m < 3 ^ (n + 1) := by
  have hle : (3 : ℕ) ^ m ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) h
  have hp : (0 : ℕ) < 3 ^ n := pow_pos (by decide) _
  rw [pow_succ]
  omega
section Splice

variable {index : V → I}

private lemma IndexTrail.end_subset (p : IndexTrail V I) : p.ends ⊆ {p.start, p.finish} := by
  unfold IndexTrail.ends
  split
  · exact empty_subset _
  · exact Subset.rfl

private lemma IndexTrail.append_arc {p : IndexTrail V I} (hp : p.Valid index)
    {e : V × V} (hfresh : e ∉ p.edges) (he : p.finish = index e.1) :
    (⟨insert e p.edges, p.start, index e.2⟩ : IndexTrail V I).Valid index := by
  obtain ⟨_, es, hn, hs, hw⟩ := hp
  refine ⟨insert_nonempty _ _, es ++ [e], ?_, by simp [hs, union_comm], ?_⟩
  · rw [List.nodup_append]
    refine ⟨hn, by simp, ?_⟩
    intro a ha b hb hab
    have hae := hab.trans (List.mem_singleton.mp hb)
    exact hfresh (hae ▸ (hs ▸ List.mem_toFinset.mpr ha))
  · exact hw.append (he ▸ IndexWalk.cons (.nil _))

private lemma IndexTrail.prepend_arc {p : IndexTrail V I} (hp : p.Valid index)
    {e : V × V} (hfresh : e ∉ p.edges) (he : p.start = index e.2) :
    (⟨insert e p.edges, index e.1, p.finish⟩ : IndexTrail V I).Valid index := by
  obtain ⟨_, es, hn, hs, hw⟩ := hp
  exact ⟨insert_nonempty _ _, e :: es, List.nodup_cons.mpr
    ⟨fun h => hfresh (hs ▸ List.mem_toFinset.mpr h), hn⟩, by simp [hs], .cons (he ▸ hw)⟩

/-- Extend an incident open trail at either end, reversing the new edge
if necessary. When the new edge closes the trail, its endpoint set is empty. -/
private lemma IndexTrail.extend {p : IndexTrail V I} (hp : p.Valid index) {e : V × V}
    (hf : e ∉ p.edges) (hfr : e.swap ∉ p.edges)
    (hit : index e.1 ∈ p.ends ∨ index e.2 ∈ p.ends) :
    ∃ f ∈ ({e, e.swap} : Finset (V × V)), ∃ q : IndexTrail V I,
      q.Valid index ∧ q.edges = insert f p.edges ∧
      q.ends ⊆ p.ends ∪ {index e.1, index e.2} := by
  have hopen : p.start ≠ p.finish := by
    intro he
    simp [IndexTrail.ends, he] at hit
  have extendAt (a : V × V) (ha : a ∉ p.edges) (hrev : a.swap ∉ p.edges)
      (hh : index a.1 ∈ p.ends) :
      ∃ f ∈ ({a, a.swap} : Finset (V × V)), ∃ q : IndexTrail V I,
        q.Valid index ∧ q.edges = insert f p.edges ∧
        q.ends ⊆ p.ends ∪ {index a.1, index a.2} := by
    have hs := p.end_subset hh
    rcases mem_insert.mp hs with h | h
    · let q : IndexTrail V I := ⟨insert a.swap p.edges, index a.2, p.finish⟩
      refine ⟨a.swap, by simp, q, IndexTrail.prepend_arc hp hrev h.symm, rfl, q.end_subset.trans ?_⟩
      simp [q, IndexTrail.ends, hopen, insert_subset_iff]
    · have he := mem_singleton.mp h
      let q : IndexTrail V I := ⟨insert a p.edges, p.start, index a.2⟩
      refine ⟨a, by simp, q, IndexTrail.append_arc hp ha he.symm, rfl, q.end_subset.trans ?_⟩
      simp [q, IndexTrail.ends, hopen, insert_subset_iff]
  rcases hit with h | h
  · exact extendAt e hf hfr h
  · obtain ⟨f, hf', q, hq, hqe, hqs⟩ := extendAt e.swap hfr (by simpa using hf) h
    refine ⟨f, ?_, q, hq, hqe, ?_⟩
    · simpa [pair_comm] using hf'
    · simpa [pair_comm] using hqs

/-- The directed-trail splice used in Theorem 5.5. The surviving arcs come
from the old partition and the one new graph edge in either orientation. -/
lemma TrailPartition.splice {T : Finset (IndexTrail V I)} (hT : TrailPartition index T)
    (e : V × V) (hf : e ∉ T.biUnion IndexTrail.edges)
    (hfr : e.swap ∉ T.biUnion IndexTrail.edges) :
    ∃ f ∈ ({e, e.swap} : Finset (V × V)), ∃ U : Finset (IndexTrail V I),
      TrailPartition index U ∧
      f ∈ U.biUnion IndexTrail.edges ∧
      U.biUnion IndexTrail.edges ⊆ insert f (T.biUnion IndexTrail.edges) ∧
      trailScore T < trailScore U := by
  let hits (p : IndexTrail V I) := index e.1 ∈ p.ends ∨ index e.2 ∈ p.ends
  let A := T.filter hits
  let K := T.filter fun p => ¬ hits p
  have hK : K ⊆ T := filter_subset _ _
  have hA : A ⊆ T := filter_subset _ _
  have hpart : trailScore T = trailScore A + trailScore K := by
    exact (sum_filter_add_sum_filter_not T hits IndexTrail.score).symm
  have fresh {f : V × V} (hm : f ∈ ({e, e.swap} : Finset (V × V))) :
      f ∉ T.biUnion IndexTrail.edges := by
    rcases mem_insert.mp hm with he | he
    · exact he.symm ▸ hf
    · exact (mem_singleton.mp he).symm ▸ hfr
  have install {f : V × V} (hf' : f ∈ ({e, e.swap} : Finset (V × V)))
      {q : IndexTrail V I} (hq : q.Valid index) (heq : f ∈ q.edges)
      (hsub : q.edges ⊆ insert f (T.biUnion IndexTrail.edges))
      (hedges : ∀ r ∈ K, Disjoint q.edges r.edges)
      (hends : ∀ r ∈ K, Disjoint q.ends r.ends)
      (hscore : trailScore A < q.score) :
      ∃ U : Finset (IndexTrail V I), TrailPartition index U ∧
        f ∈ U.biUnion IndexTrail.edges ∧
        U.biUnion IndexTrail.edges ⊆ insert f (T.biUnion IndexTrail.edges) ∧
        trailScore T < trailScore U := by
    have hn : q ∉ K := fun h => fresh hf' (mem_biUnion.mpr ⟨q, hK h, heq⟩)
    refine ⟨insert q K, ⟨?_, ?_, ?_⟩, mem_biUnion.mpr ⟨q, mem_insert_self _ _, heq⟩, ?_, ?_⟩
    · intro r hr
      exact (mem_insert.mp hr).elim (fun h => h.symm ▸ hq) (fun h => hT.1 r (hK h))
    · intro r hr s hs hne
      change r ∈ insert q K at hr
      change s ∈ insert q K at hs
      rcases mem_insert.mp hr with he | hrK
      · subst r
        exact hedges _ ((mem_insert.mp hs).resolve_left hne.symm)
      · rcases mem_insert.mp hs with he | hsK
        · subst s
          exact (hedges _ hrK).symm
        · exact hT.2.1 (hK hrK) (hK hsK) hne
    · intro r hr s hs hne
      change r ∈ insert q K at hr
      change s ∈ insert q K at hs
      rcases mem_insert.mp hr with he | hrK
      · subst r
        exact hends _ ((mem_insert.mp hs).resolve_left hne.symm)
      · rcases mem_insert.mp hs with he | hsK
        · subst s
          exact (hends _ hrK).symm
        · exact hT.2.2 (hK hrK) (hK hsK) hne
    · intro z hz
      obtain ⟨r, hr, hze⟩ := mem_biUnion.mp hz
      rcases mem_insert.mp hr with he | hrK
      · subst r
        exact hsub hze
      · exact mem_insert_of_mem (mem_biUnion.mpr ⟨r, hK hrK, hze⟩)
    · rw [hpart]
      change trailScore A + trailScore K < ∑ p ∈ insert q K, p.score
      rw [sum_insert hn]
      exact Nat.add_lt_add_right hscore _
  have avoid {r : IndexTrail V I} (hr : r ∈ K) :
      Disjoint ({index e.1, index e.2} : Finset I) r.ends := by
    have hh := (mem_filter.mp hr).2
    exact disjoint_left.mpr fun _ hj hr' => hh ((mem_insert.mp hj).elim
      (fun eq => Or.inl (eq ▸ hr')) (fun eq => Or.inr (mem_singleton.mp eq ▸ hr')))
  by_cases ha : A.Nonempty
  · obtain ⟨p, hp, hmax⟩ := A.exists_max_image (fun p => p.edges.card) ha
    have hpt := hA hp
    have hhit := (mem_filter.mp hp).2
    obtain ⟨f, hfe, q, hq, hqe, hqs⟩ := IndexTrail.extend (hT.1 p hpt)
      (fun h => hf (mem_biUnion.mpr ⟨p, hpt, h⟩))
      (fun h => hfr (mem_biUnion.mpr ⟨p, hpt, h⟩)) hhit
    have hd {r : IndexTrail V I} (hr : r ∈ K) : p ≠ r :=
      fun eq => (mem_filter.mp hr).2 (eq ▸ hhit)
    have hscore : trailScore A < q.score := by
      have one_end (j k : I) (hj : j ∈ p.ends)
          (hh : ∀ r ∈ A, j ∈ r.ends ∨ k ∈ r.ends) : (A.erase p).card ≤ 1 := by
        have uses_other {r : IndexTrail V I} (hr : r ∈ A.erase p) : k ∈ r.ends := by
          obtain ⟨hne, hrA⟩ := mem_erase.mp hr
          exact (hh r hrA).resolve_left fun h => disjoint_left.mp
            (hT.2.2 (hA hrA) hpt hne) h hj
        apply card_le_one.mpr
        intro r hr s hs
        by_contra hn
        exact disjoint_left.mp (hT.2.2 (hA (mem_of_mem_erase hr))
          (hA (mem_of_mem_erase hs)) hn) (uses_other hr) (uses_other hs)
      have h1 : (A.erase p).card ≤ 1 := by
        rcases hhit with h | h
        · exact one_end _ _ h (fun r hr => (mem_filter.mp hr).2)
        · exact one_end _ _ h (fun r hr => (mem_filter.mp hr).2.symm)
      have hle : ∑ r ∈ A.erase p, r.score ≤ p.score := by
        calc
          _ ≤ ∑ _r ∈ A.erase p, p.score := sum_le_sum fun r hr =>
            Nat.pow_le_pow_right (by decide) (hmax r (mem_of_mem_erase hr))
          _ ≤ _ := by simpa using Nat.mul_le_mul_right p.score h1
      have hn : f ∉ p.edges := fun h => fresh hfe (mem_biUnion.mpr ⟨p,hpt,h⟩)
      rw [trailScore, ← sum_erase_add _ _ hp]
      change _ + p.score < 3 ^ q.edges.card
      rw [hqe, card_insert_of_notMem hn]
      exact (Nat.add_le_add_right hle p.score).trans_lt (trail_extension_score le_rfl)
    refine ⟨f, hfe, install hfe hq (hqe.symm ▸ mem_insert_self _ _) ?_ ?_ ?_ hscore⟩
    · rw [hqe]
      exact insert_subset_insert _ (subset_biUnion_of_mem _ hpt)
    · intro r hr
      rw [hqe, disjoint_insert_left]
      exact ⟨fun hz => fresh hfe (mem_biUnion.mpr ⟨r,hK hr,hz⟩), hT.2.1 hpt (hK hr) (hd hr)⟩
    · intro r hr
      exact (disjoint_union_left.mpr ⟨hT.2.2 hpt (hK hr) (hd hr), avoid hr⟩).mono_left hqs
  · let q : IndexTrail V I := ⟨{e}, index e.1, index e.2⟩
    have hq : q.Valid index := ⟨by simp [q], [e], by simp, by simp [q],
      IndexWalk.cons (.nil _)⟩
    refine ⟨e, mem_insert_self _ _, install (mem_insert_self _ _) hq (mem_singleton_self _) ?_ ?_ ?_ ?_⟩
    · exact singleton_subset_iff.mpr (mem_insert_self _ _)
    · intro r hr
      exact disjoint_singleton_left.mpr fun h => hf (mem_biUnion.mpr ⟨r,hK hr,h⟩)
    · exact fun r hr => (avoid hr).mono_left q.end_subset
    · rw [not_nonempty_iff_eq_empty.mp ha, trailScore, sum_empty]
      exact pow_pos (by decide) _

end Splice

end

end BK.State


section TupleInterface

open Finset
open scoped Classical
namespace BK.State

variable {V I : Type} [DecidableEq V] [DecidableEq I]

private lemma walk_iff (index : V → I) (a b : I) (es : List (V × V)) :
    IndexWalk index a b es ↔
      es.map (fun e => index e.1) ++ [b] = a :: es.map (fun e => index e.2) := by
  constructor
  · intro h
    induction h with
    | nil => rfl
    | cons _ ih => simpa only [List.map_cons, List.cons_append, List.cons.injEq, true_and] using ih
  · induction es generalizing a with
    | nil =>
      intro h
      have ha : b = a := by simpa using h
      subst a
      exact .nil _
    | cons e es ih =>
      intro h
      have he := List.cons.inj h
      exact he.1 ▸ IndexWalk.cons (ih _ he.2)

private def trailTuple : IndexTrail V I ≃ Finset (V × V) × I × I where
  toFun p := (p.edges, p.start, p.finish)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv := by rintro ⟨_, _, _⟩; rfl
  right_inv := by rintro ⟨_, _, _⟩; rfl

/-- The splice theorem on ordinary lists, finite sets, and triples. -/
theorem tuple_trail_splice (index : V → I) :
    let E := V × V
    let Q := Finset E × I × I
    let edges (p : Q) := p.1
    let ends (p : Q) : Finset I := if p.2.1 = p.2.2 then ∅ else {p.2.1, p.2.2}
    let legal (p : Q) :=
      p.1.Nonempty ∧ ∃ l : List E, l.Nodup ∧ l.toFinset = p.1 ∧
        l.map (fun e => index e.1) ++ [p.2.2] =
          p.2.1 :: l.map (fun e => index e.2)
    let good (T : Finset Q) := (∀ p ∈ T, legal p) ∧
      (T : Set Q).PairwiseDisjoint edges ∧ (T : Set Q).PairwiseDisjoint ends
    let score (T : Finset Q) := ∑ p ∈ T, 3 ^ (edges p).card
    ∀ (T : Finset Q) (e : E), good T → e ∉ T.biUnion edges → e.swap ∉ T.biUnion edges →
      ∃ f ∈ ({e, e.swap} : Finset E), ∃ U : Finset Q, good U ∧ f ∈ U.biUnion edges ∧
        U.biUnion edges ⊆ insert f (T.biUnion edges) ∧ score T < score U := by
  dsimp only
  intro T e hT hf hr
  let eq := trailTuple (V := V) (I := I)
  let W := T.map eq.symm.toEmbedding
  have memW (p : IndexTrail V I) : p ∈ W ↔ eq p ∈ T := by
    simp [W, Finset.mem_map, Equiv.symm_apply_eq]
  have partition : TrailPartition index W := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨nonempty, l, hn, hl, hw⟩ := hT.1 (eq p) ((memW p).mp hp)
      exact ⟨nonempty, l, hn, hl, (walk_iff index _ _ _).mpr hw⟩
    · intro p hp q hq hne
      exact hT.2.1 (show eq p ∈ (T : Set _) from (memW p).mp hp)
        (show eq q ∈ (T : Set _) from (memW q).mp hq) (fun h => hne (eq.injective h))
    · intro p hp q hq hne
      exact hT.2.2 (show eq p ∈ (T : Set _) from (memW p).mp hp)
        (show eq q ∈ (T : Set _) from (memW q).mp hq) (fun h => hne (eq.injective h))
  have edgesAt (L : Finset (IndexTrail V I)) :
      (L.map eq.toEmbedding).biUnion Prod.fst = L.biUnion IndexTrail.edges := by
    ext f
    simp only [mem_biUnion, mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, hm⟩
      exact ⟨p, hp, hm⟩
    · rintro ⟨p, hp, hm⟩
      exact ⟨eq p, ⟨p, hp, rfl⟩, hm⟩
  have mapped : W.map eq.toEmbedding = T := by
    ext p
    change p ∈ W.map eq.toEmbedding ↔ p ∈ T
    simp only [mem_map, Equiv.toEmbedding_apply, memW]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq
    · intro hp
      exact ⟨eq.symm p, by simpa using hp, eq.apply_symm_apply p⟩
  have wEdges : W.biUnion IndexTrail.edges = T.biUnion Prod.fst := by
    rw [← edgesAt, mapped]
  obtain ⟨f, hm, L, part, hEdge, hSub, hScore⟩ := partition.splice e (wEdges.symm ▸ hf) (wEdges.symm ▸ hr)
  refine ⟨f, hm, L.map eq.toEmbedding, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_map.mp hp
    obtain ⟨nonempty, es, hn, he, hw⟩ := part.1 q hq
    exact ⟨nonempty, es, hn, he, (walk_iff index _ _ _).mp hw⟩
  · intro p hp q hq hpq
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hp
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hq
    exact part.2.1 (show a ∈ (L : Set _) from ha) (show b ∈ (L : Set _) from hb)
      (fun h => hpq (congrArg eq h))
  · intro p hp q hq hpq
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hp
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hq
    exact part.2.2 (show a ∈ (L : Set _) from ha) (show b ∈ (L : Set _) from hb)
      (fun h => hpq (congrArg eq h))
  · rwa [edgesAt]
  · rwa [edgesAt, ← wEdges]
  · have scoreMap (Z : Finset (IndexTrail V I)) :
        (∑ p ∈ Z.map eq.toEmbedding, 3 ^ p.1.card) = trailScore Z := by
      rw [sum_map]
      rfl
    have wScore : (∑ p ∈ T, 3 ^ p.1.card) = trailScore W := mapped ▸ scoreMap W
    rw [wScore, scoreMap]
    exact hScore

end BK.State
end TupleInterface


theorem OMA.solution : OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V I _ _ index
  exact BK.State.tuple_trail_splice index
