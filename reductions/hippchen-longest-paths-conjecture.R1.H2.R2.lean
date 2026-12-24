import OMAReductions.R_hippchen_longest_paths_conjecture_R1

/-!
# Exposing both ends of both longest paths

A rotation fixing the start can put the other end outside any prescribed
set containing fewer than k vertices of the path. Rotate twice on each
support. Thus a minimal connectivity obstruction has four private ends.
The case of seven shared vertices is separated because closing either
path through a new universal vertex now gives four nonempty private
arcs at that vertex. The case of eight shared vertices has the same finite formulation.
The higher case needs only connectivity exactly
one above the intersection size.

Adapted from the degree and split arguments by @TheBeems in the parent
reduction, Apache-2.0. The endpoint rotation is the classical Posa move.
For the cone correspondence see Gutierrez and Valqui, Discrete Math.
347 (2024), 114148. This reduction asserts no solution of the four steps.
-/

open SimpleGraph OMA.S_hippchen_longest_paths_conjecture

namespace OMA.R_hippchen_longest_paths_conjecture_R1_H2_R2

private theorem start_not_mem_tail {V : Type} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) : u ∉ p.support.tail := by
  have h := hp.support_nodup
  rw [← p.cons_tail_support, List.nodup_cons] at h
  exact h.1

private theorem path_append {V : Type} {G : SimpleGraph V} {u v w : V}
    {p : G.Walk u v} {q : G.Walk v w} (hp : p.IsPath) (hq : q.IsPath)
    (h : ∀ t, t ∈ p.support → t ∈ q.support → t = v) : (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append']
  refine ⟨hp.support_nodup, hq.support_nodup.tail, List.disjoint_left.mpr ?_⟩
  intro t ht hs
  have he := h t ht (List.mem_of_mem_tail hs)
  exact start_not_mem_tail hq (he ▸ hs)

variable {n k : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}

private theorem degree_ge_k [DecidableRel G.Adj] (hG : IsKConnected G k) (v : Fin n) :
    k ≤ G.degree v := by
  classical
  by_contra! hdeg
  let S := G.neighborFinset v
  have hv : v ∉ S := G.notMem_neighborFinset_self v
  have hSmall : (insert v S).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_insert_of_notMem hv, Finset.card_univ, Fintype.card_fin]
    change G.degree v + 1 < n
    have := hG.1
    omega
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hSmall
  have hw' : w ≠ v ∧ w ∉ S := by simpa only [Finset.mem_insert, not_or] using hw
  let v' : ↥((S : Set (Fin n))ᶜ) := ⟨v, hv⟩
  let w' : ↥((S : Set (Fin n))ᶜ) := ⟨w, hw'.2⟩
  have hvw : v' ≠ w' := fun e => hw'.1 (congrArg Subtype.val e).symm
  have hconn := hG.2 S hdeg
  obtain ⟨r⟩ := hconn.preconnected v' w'
  have ha := r.adj_snd (r.not_nil_of_ne hvw)
  exact r.snd.property ((G.mem_neighborFinset v r.snd.val).mpr ha)

private theorem end_neighbor_mem {p : G.Walk a b} (hp : IsLongestPath G p)
    {v : Fin n} (ha : G.Adj b v) : v ∈ p.support := by
  by_contra hnot
  have hl := hp.2 a v (p.concat ha) (hp.1.concat hnot ha)
  rw [Walk.length_concat] at hl
  omega

private theorem rotateEnd {p : G.Walk a b} (hp : IsLongestPath G p)
    (i : ℕ) (hi : i < p.length) (hb : G.Adj b (p.getVert i)) :
    ∃ q : G.Walk a (p.getVert (i+1)), IsLongestPath G q ∧
      q.support.toFinset = p.support.toFinset := by
  let l := p.take i
  let r := p.drop (i + 1)
  have hSplit : l.support ++ r.support = p.support := by
    have hle : (i + 1) ⊓ p.length = i + 1 := inf_eq_left.mpr (by omega)
    rw [show l.support = p.support.take (i + 1) from p.support_take i,
      show r.support = p.support.drop ((i + 1) ⊓ p.length) from p.drop_support_eq_support_drop_min _,
      hle, List.take_append_drop]
  have hDis : l.support.Disjoint r.support :=
    List.disjoint_of_nodup_append (hSplit.symm ▸ hp.1.support_nodup)
  have hNot : b ∉ l.support := fun h => hDis h r.end_mem_support
  let q := (l.concat hb.symm).append r.reverse
  have hq : q.IsPath := by
    refine path_append ((hp.1.take i).concat hNot hb.symm) (hp.1.drop (i + 1)).reverse ?_
    intro z hzl hzr
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hzl
    rw [Walk.support_reverse] at hzr
    exact hzl.resolve_left (fun ht => hDis ht (List.mem_reverse.mp hzr))
  have hqSupport (z) : z ∈ q.support ↔ z ∈ p.support := by
    rw [← hSplit]
    simp only [q, Walk.mem_support_append_iff, Walk.support_concat, List.mem_append,
      List.mem_singleton, Walk.support_reverse, List.mem_reverse]
    constructor
    · rintro ((hz | rfl) | hz)
      · exact Or.inl hz
      · exact Or.inr r.end_mem_support
      · exact Or.inr hz
    · rintro (hz | hz)
      · exact Or.inl (Or.inl hz)
      · exact Or.inr hz
  have hqLen : q.length = p.length := by
    simp only [q, l, r, Walk.length_append, Walk.length_concat, Walk.length_reverse,
      Walk.take_length, Walk.drop_length, inf_eq_left.mpr hi.le]
    omega
  refine ⟨q, ⟨hq, ?_⟩, ?_⟩
  · intro x y r hr
    rw [hqLen]
    exact hp.2 _ _ _ hr
  · ext z
    simpa only [List.mem_toFinset] using hqSupport z

private theorem freeEnd (hG : IsKConnected G k) {p : G.Walk a b}
    (hp : IsLongestPath G p) (T : Finset (Fin n))
    (small : (p.support.toFinset ∩ T).card < k) :
    ∃ (y : Fin n) (q : G.Walk a y), IsLongestPath G q ∧
      q.support.toFinset = p.support.toFinset ∧ y ∉ T := by
  classical
  let R := (Finset.range p.length).filter (fun i => G.Adj b (p.getVert i))
  have hR : G.degree b ≤ R.card := by
    change (G.neighborFinset b).card ≤ R.card
    have hSub : G.neighborFinset b ⊆ R.image p.getVert := by
      intro w hw
      have hb := (G.mem_neighborFinset b w).mp hw
      obtain ⟨j, he, hj⟩ := Walk.mem_support_iff_exists_getVert.mp (end_neighbor_mem hp hb)
      have hne : j ≠ p.length := by
        intro e
        apply hb.ne
        simpa only [e, Walk.getVert_length] using he
      refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, he⟩
      rwa [he]
    exact (Finset.card_le_card hSub).trans Finset.card_image_le
  let f : ℕ → Fin n := fun i => p.getVert (i+1)
  have finj : Set.InjOn f (R : Set ℕ) := by
    intro i hi j hj he
    have li := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have lj := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have e : i+1 = j+1 := hp.1.getVert_injOn (show i+1 ≤ p.length by omega)
      (show j+1 ≤ p.length by omega) he
    omega
  have hlarge : k ≤ (R.image f).card := by
    rw [Finset.card_image_of_injOn finj]
    exact (degree_ge_k hG b).trans hR
  obtain ⟨y, hy, hyout⟩ := Finset.exists_mem_notMem_of_card_lt_card (small.trans_le hlarge)
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨hr, hadj⟩ := Finset.mem_filter.mp hi
  obtain ⟨q, hq, hs⟩ := rotateEnd hp i (Finset.mem_range.mp hr) hadj
  refine ⟨f i, q, hq, hs, ?_⟩
  intro h
  exact hyout (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (p.getVert_mem_support (i+1)), h⟩)

private theorem freeBoth (hG : IsKConnected G k) {p : G.Walk a b}
    (hp : IsLongestPath G p) (T : Finset (Fin n))
    (small : (p.support.toFinset ∩ T).card < k) :
    ∃ (x y : Fin n) (q : G.Walk x y), IsLongestPath G q ∧
      q.support.toFinset = p.support.toFinset ∧ x ∉ T ∧ y ∉ T := by
  obtain ⟨x, r, hr, hs, hx⟩ := freeEnd hG hp T small
  have hrev : IsLongestPath G r.reverse := by
    refine ⟨hr.1.reverse, ?_⟩
    intro v w u hu
    rw [Walk.length_reverse]
    exact hr.2 _ _ _ hu
  have he : r.reverse.support.toFinset = p.support.toFinset := by
    rw [← hs, Walk.support_reverse]
    ext z
    simp only [List.mem_toFinset, List.mem_reverse]
  obtain ⟨y, q, hq, hqs, hy⟩ := freeEnd hG hrev T (by rw [he]; exact small)
  exact ⟨x, y, q, hq, hqs.trans he, hx, hy⟩

/-- The previously studied range, with private endpoints. -/
def H1 : Prop :=
  ∀ (n : ℕ), ∀ (G : SimpleGraph (Fin n)), IsKConnected G 7 →
    ∀ (a b c d : Fin n) (p : G.Walk a b) (q : G.Walk c d),
      IsLongestPath G p → IsLongestPath G q →
      a ∉ q.support.toFinset → b ∉ q.support.toFinset →
      c ∉ p.support.toFinset → d ∉ p.support.toFinset →
      (p.support.toFinset ∩ q.support.toFinset).card ≤ 6 → False

/-- Exactly seven common vertices, at connectivity eight. -/
def H2 : Prop :=
  ∀ (n : ℕ), ∀ (G : SimpleGraph (Fin n)), IsKConnected G 8 →
    ∀ (a b c d : Fin n) (p : G.Walk a b) (q : G.Walk c d),
      IsLongestPath G p → IsLongestPath G q →
      a ∉ q.support.toFinset → b ∉ q.support.toFinset →
      c ∉ p.support.toFinset → d ∉ p.support.toFinset →
      (p.support.toFinset ∩ q.support.toFinset).card = 7 → False

/-- Exactly eight common vertices, at connectivity nine. -/
def H3 : Prop :=
  ∀ (n : ℕ), ∀ (G : SimpleGraph (Fin n)), IsKConnected G 9 →
    ∀ (a b c d : Fin n) (p : G.Walk a b) (q : G.Walk c d),
      IsLongestPath G p → IsLongestPath G q →
      a ∉ q.support.toFinset → b ∉ q.support.toFinset →
      c ∉ p.support.toFinset → d ∉ p.support.toFinset →
      (p.support.toFinset ∩ q.support.toFinset).card = 8 → False

/-- All larger intersections, with connectivity normalized to one more. -/
def H4 : Prop :=
  ∀ (n t : ℕ), 9 ≤ t → ∀ (G : SimpleGraph (Fin n)), IsKConnected G (t+1) →
    ∀ (a b c d : Fin n) (p : G.Walk a b) (q : G.Walk c d),
      IsLongestPath G p → IsLongestPath G q →
      a ∉ q.support.toFinset → b ∉ q.support.toFinset →
      c ∉ p.support.toFinset → d ∉ p.support.toFinset →
      (p.support.toFinset ∩ q.support.toFinset).card = t → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_hippchen_longest_paths_conjecture_R1.H2 := by
  intro h1 h2 h3 h4 n k hk G hG a b c d p q hp hq _ _
  by_contra! small
  obtain ⟨x, y, r, hr, hsr, hx, hy⟩ := freeBoth hG hp q.support.toFinset small
  obtain ⟨z, w, s, hs, hss, hz, hw⟩ :=
    freeBoth hG hq p.support.toFinset (by rw [Finset.inter_comm]; exact small)
  rw [← hsr] at hz hw small
  rw [← hss] at hx hy small
  have down (j : ℕ) (le : j ≤ k) : IsKConnected G j :=
    ⟨le.trans_lt hG.1, fun S h => hG.2 S (h.trans_le le)⟩
  let t := (r.support.toFinset ∩ s.support.toFinset).card
  change t < k at small
  by_cases lo : t ≤ 6
  · exact h1 n G (down 7 hk) x y z w r s hr hs hx hy hz hw lo
  by_cases mid : t = 7
  · exact h2 n G (down 8 (by omega)) x y z w r s hr hs hx hy hz hw mid
  by_cases eight : t = 8
  · exact h3 n G (down 9 (by omega)) x y z w r s hr hs hx hy hz hw eight
  exact h4 n t (by omega) G (down (t+1) (by omega)) x y z w r s hr hs hx hy hz hw rfl

end OMA.R_hippchen_longest_paths_conjecture_R1_H2_R2

