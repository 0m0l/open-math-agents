import OMAStatements.S_mo_201882

/-! Shortens the merged matching proof using inclusion-maximality and
the incidence double-counting identity for regular uniform hypergraphs. -/

open Finset OMA.S_mo_201882

private def incident {n : ℕ} (E : Edges n) (v : Fin n) : Edges n := E.filter (v ∈ ·)

private lemma equal_degrees {n : ℕ} (E : Edges n) (hE : VertexTransitive E) (a b : Fin n) :
    (incident E a).card = (incident E b).card := by
  obtain ⟨f, hfa, hf⟩ := hE a b
  apply Finset.card_bijective f.finsetCongr f.finsetCongr.bijective
  intro s
  have hmem : a ∈ s ↔ b ∈ f.finsetCongr s := by
    rw [← hfa, Equiv.finsetCongr_apply]
    simp
  exact (Finset.mem_filter.trans (and_congr (hf s) hmem)).trans Finset.mem_filter.symm

private lemma insert_matching {n : ℕ} {E M : Edges n} (hM : IsMatching E M)
    {s : Finset (Fin n)} (hs : s ∈ E) (hdisj : ∀ e ∈ M, Disjoint s e) :
    IsMatching E (insert s M) := by
  refine ⟨Finset.insert_subset hs hM.1, ?_⟩
  grind [IsMatching, Disjoint.symm]

private theorem regular_matching {n r : ℕ} (hr : 0 < r) (E : Edges n)
    (hsize : ∀ e ∈ E, e.card = r)
    (regular : ∀ a b, (incident E a).card = (incident E b).card) :
    E = ∅ ∨ ∃ M, IsMatching E M ∧ n ≤ r * r * M.card := by
  classical
  by_cases hE : E = ∅
  · exact Or.inl hE
  right
  obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hE
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < e.card by simpa only [hsize e he] using hr)
  let d := (incident E v).card
  have hd : 0 < d := Finset.card_pos.mpr ⟨e, mem_filter.mpr ⟨he, hv⟩⟩
  have hreg (w : Fin n) : (incident E w).card = d := regular w v
  obtain ⟨M, hM, hmax⟩ := (Set.toFinite {M : Edges n | IsMatching E M}).exists_maximal
    ⟨∅, by simp [IsMatching]⟩
  change IsMatching E M at hM
  let covered := M.biUnion id
  have hcover : E ⊆ covered.biUnion (incident E) := by
    intro s hs
    by_contra! h
    have hdisj (e' : Finset (Fin n)) (he' : e' ∈ M) : Disjoint s e' := by
      apply Finset.disjoint_left.mpr
      intro w hw hs'
      exact h (Finset.mem_biUnion.mpr ⟨w, Finset.mem_biUnion.mpr ⟨e', he', hs'⟩,
        mem_filter.mpr ⟨hs, hw⟩⟩)
    have hsm : s ∈ M :=
      hmax (insert_matching hM hs hdisj) (Finset.subset_insert s M) (mem_insert_self _ _)
    have empty : s = ∅ := (Finset.disjoint_self_iff_empty s).mp (hdisj s hsm)
    have zero : 0 = r := by simpa [empty] using hsize s hs
    omega
  have hcard1 := (card_le_card hcover).trans
    (card_biUnion_le_card_mul covered (incident E) d fun w _ => (hreg w).le)
  have hcard2 := card_biUnion_le_card_mul M id r fun s hs => (hsize s (hM.1 hs)).le
  have hcount : n * d = E.card * r := by
    simpa using Finset.card_mul_eq_card_mul (s := (univ : Finset (Fin n))) (t := E)
      (fun w s => w ∈ s) (fun w _ => hreg w)
      (fun s hs => by simpa [Finset.bipartiteBelow] using hsize s hs)
  refine ⟨M, hM, (Nat.le_of_mul_le_mul_right ?_ hd)⟩
  calc
    n * d = E.card * r := hcount
    _ ≤ (covered.card * d) * r := Nat.mul_le_mul_right r hcard1
    _ ≤ ((M.card * r) * d) * r := Nat.mul_le_mul_right r (Nat.mul_le_mul_right d hcard2)
    _ = (r * r * M.card) * d := by ring

theorem OMA.solution : type_of% @OMA.S_mo_201882.main :=
  fun _ E hs ht => regular_matching (by decide : 0 < 3) E hs (equal_degrees E ht)
