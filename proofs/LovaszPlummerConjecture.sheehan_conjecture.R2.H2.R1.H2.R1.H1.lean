import OMAReductions.R_LovaszPlummerConjecture_sheehan_conjecture_R2_H2_R1_H2_R1

-- Step LovaszPlummerConjecture.sheehan_conjecture.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction LovaszPlummerConjecture.sheehan_conjecture.R2.H2.R1.H2.R1
-- Credit: @zepedroc
-- H1 := 

-- H1: deleting at most one edge on each cycle of a 2-factor preserves reachability.
-- Proof: an edge of a graph with all degrees two is never a bridge (parity of the
-- degrees in the component of one end after deleting the edge), and the detour
-- around a deleted edge avoids every other deleted edge.

open SimpleGraph Finset
open scoped Classical

/-- In a finite graph with all degrees equal to two, no edge is a bridge: after deleting the
edge `ab`, its ends are still joined. Parity argument: the component of `a` in the graph without
`ab` would have exactly one vertex of odd degree. -/
private lemma sh_no_bridge {V : Type} [Fintype V] [DecidableEq V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (hdeg : ∀ x, F.degree x = 2) {a b : V} (hab : F.Adj a b) :
    (F.deleteEdges {s(a, b)}).Reachable a b := by
  by_contra hnr
  let H : SimpleGraph V :=
    { Adj := fun u v => (F.deleteEdges {s(a, b)}).Adj u v ∧
        (F.deleteEdges {s(a, b)}).Reachable a u
      symm := ⟨fun u v h => ⟨h.1.symm, h.2.trans h.1.reachable⟩⟩
      loopless := ⟨fun u h => h.1.ne rfl⟩ }
  have hHa : H.neighborFinset a = (F.neighborFinset a).erase b := by
    ext v
    simp only [mem_neighborFinset, Finset.mem_erase, H, deleteEdges_adj, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨hav, hne⟩, -⟩
      refine ⟨?_, hav⟩
      rintro rfl
      exact hne rfl
    · rintro ⟨hvb, hav⟩
      refine ⟨⟨hav, ?_⟩, Reachable.refl a⟩
      intro h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨-, h⟩ | ⟨h, -⟩
      · exact hvb h
      · exact hab.ne h
  have hodd : Odd (H.degree a) := by
    rw [← card_neighborFinset_eq_degree, hHa, Finset.card_erase_of_mem
      ((mem_neighborFinset ..).mpr hab), card_neighborFinset_eq_degree, hdeg a]
    decide
  obtain ⟨w, hwa, hw⟩ := H.exists_ne_odd_degree_of_exists_odd_degree a hodd
  by_cases hrw : (F.deleteEdges {s(a, b)}).Reachable a w
  · have hwb : w ≠ b := by
      rintro rfl
      exact hnr hrw
    have hHw : H.neighborFinset w = F.neighborFinset w := by
      ext v
      simp only [mem_neighborFinset, H, deleteEdges_adj, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨hwv, -⟩, -⟩
        exact hwv
      · intro hwv
        refine ⟨⟨hwv, ?_⟩, hrw⟩
        intro h
        rw [Sym2.eq_iff] at h
        rcases h with ⟨h, -⟩ | ⟨h, -⟩
        · exact hwa h
        · exact hwb h
    rw [← card_neighborFinset_eq_degree, hHw, card_neighborFinset_eq_degree, hdeg w] at hw
    exact absurd hw (by decide)
  · have hHw : H.neighborFinset w = ∅ := by
      ext v
      simp only [mem_neighborFinset, H, Finset.notMem_empty, iff_false]
      rintro ⟨-, h⟩
      exact hrw h
    rw [← card_neighborFinset_eq_degree, hHw] at hw
    simp at hw

theorem OMA.solution : OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R2_H2_R1_H2_R1.H1 := by
  intro V _ _ F D _ hdeg _ huniq
  have step : ∀ a b, F.Adj a b → (F \ D).Reachable a b := by
    intro a b hab
    by_cases hD : D.Adj a b
    · have key : ∀ {u v : V} (q : (F.deleteEdges {s(a, b)}).Walk u v),
          F.Reachable a u → (F \ D).Reachable u v := by
        intro u v q
        induction q with
        | nil => intro _; exact Reachable.refl _
        | @cons u w v huw q ih =>
          intro hau
          rw [deleteEdges_adj] at huw
          have hnD : ¬ D.Adj u w := fun hD' => huw.2 (huniq a b u w hD hD' hau).symm
          have h1 : (F \ D).Adj u w := (sdiff_adj ..).mpr ⟨huw.1, hnD⟩
          exact h1.reachable.trans (ih (hau.trans huw.1.reachable))
      obtain ⟨p⟩ := sh_no_bridge F hdeg hab
      exact key p (Reachable.refl a)
    · exact ((sdiff_adj ..).mpr ⟨hab, hD⟩ : (F \ D).Adj a b).reachable
  intro x y hxy
  obtain ⟨p⟩ := hxy
  induction p with
  | nil => exact Reachable.refl _
  | cons h p ih => exact (step _ _ h).trans ih
