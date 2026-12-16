import OMAReductions.R_opg_a_generalization_of_vizings_theorem_R1_H2_R1

-- Reduction target: https://lefttosolve.com/p/opg-a-generalization-of-vizings-theorem.R1.H2.R1.H2

/-
A conflicting hyperedge meets the given edge in a facet of size d - 1.
Only facets contained in at least two hyperedges can contribute. Each
such facet contributes at most r - 1 other edges, so a greedy coloring
works whenever the product of those two bounds is smaller than the palette
at every edge. The remaining cases both have a hyperedge whose product
reaches the palette size.

Scope: the grid counterexample in upstream PR #252142 disproves the
unrestricted conjecture. The small-facet coloring bound below remains
valid. The conditional reduction does not assert that both remaining
hypotheses hold.
-/

namespace OMA.R_opg_a_generalization_of_vizings_theorem_R1_H2_R1_H2_R1

private theorem greedy {W : Type} [DecidableEq W] (S : Finset W) (k : ℕ) (hk : 0 < k)
    (R : W → W → Prop) [DecidableRel R] (hSym : Symmetric R) (hIr : Irreflexive R)
    (hDegree : ∀ x ∈ S, (S.filter fun y => R x y).card < k) :
    ∃ c : W → Fin k, ∀ x ∈ S, ∀ y ∈ S, R x y → c x ≠ c y := by
  classical
  have color (T : Finset W) (hTS : T ⊆ S) :
      ∃ c : W → Fin k, ∀ x ∈ T, ∀ y ∈ T, R x y → c x ≠ c y := by
    induction T using Finset.induction_on with
    | empty => exact ⟨fun _ => ⟨0, hk⟩, by simp⟩
    | @insert x T hx ih =>
      have hsub : T ⊆ S := fun _ h => hTS (Finset.mem_insert.mpr (Or.inr h))
      obtain ⟨c, hc⟩ := ih hsub
      let used := (T.filter fun y => R x y).image c
      have hUsed : used.card < k := by
        have hN : (T.filter fun y => R x y) ⊆ S.filter (fun y => R x y) := by
          intro y hy
          obtain ⟨hyT, hyR⟩ := Finset.mem_filter.mp hy
          exact Finset.mem_filter.mpr ⟨hsub hyT, hyR⟩
        exact (Finset.card_image_le.trans (Finset.card_le_card hN)).trans_lt
          (hDegree x (hTS (Finset.mem_insert_self _ _)))
      obtain ⟨z, hz⟩ : ∃ z : Fin k, z ∉ used := by
        by_contra! h
        have hu : used = Finset.univ := by
          ext x
          exact ⟨fun _ => Finset.mem_univ x, fun _ => h x⟩
        rw [hu, Finset.card_univ, Fintype.card_fin] at hUsed
        exact (lt_irrefl k) hUsed
      let c' (y : W) := if y = x then z else c y
      have different (y : W) (hy : y ∈ T) (hR : R x y) : z ≠ c y := by
        intro he
        have hm : c y ∈ used := Finset.mem_image.mpr
          ⟨y, Finset.mem_filter.mpr ⟨hy, hR⟩, rfl⟩
        exact hz (he.symm ▸ hm)
      refine ⟨c', ?_⟩
      intro a ha b hb hab
      by_cases hax : a = x
      · subst a
        have hbx : b ≠ x := fun h => hIr x (h ▸ hab)
        simpa only [c', if_pos rfl, if_neg hbx] using
          different b ((Finset.mem_insert.mp hb).resolve_left hbx) hab
      · have haT : a ∈ T := (Finset.mem_insert.mp ha).resolve_left hax
        by_cases hbx : b = x
        · subst b
          simpa only [c', if_pos rfl, if_neg hax] using
            (different a haT (hSym hab)).symm
        · simpa only [c', if_neg hax, if_neg hbx] using
            hc a haT b ((Finset.mem_insert.mp hb).resolve_left hbx) hab
  exact color S (fun _ h => h)

private def repeatedFacets {V : Type} [DecidableEq V] (d : ℕ)
    (E : Finset (Finset V)) (e : Finset V) : Finset (Finset V) :=
  e.powerset.filter fun T => T.card = d - 1 ∧ 2 ≤ (E.filter fun f => T ⊆ f).card

private def conflict {V : Type} [DecidableEq V] (d : ℕ) (e f : Finset V) : Prop :=
  e ≠ f ∧ (e ∩ f).card = d - 1

private theorem conflict_bound {V : Type} [DecidableEq V] (d r : ℕ) (E : Finset (Finset V))
    (hcode : ∀ T : Finset V, T.card = d - 1 → (E.filter fun e => T ⊆ e).card ≤ r)
    (e : Finset V) (he : e ∈ E) :
    (E.filter fun f => e ≠ f ∧ (e ∩ f).card = d - 1).card ≤
      (repeatedFacets d E e).card * (r - 1) := by
  classical
  let F (T : Finset V) := E.filter (fun f => T ⊆ f)
  let choices (T : Finset V) := (F T).erase e
  let A := repeatedFacets d E e
  have hsub : (E.filter fun f => e ≠ f ∧ (e ∩ f).card = d - 1) ⊆ A.biUnion choices := by
    intro f hf
    obtain ⟨hfE, hef, hfcard⟩ := Finset.mem_filter.mp hf
    let T := e ∩ f
    have heT : e ∈ F T := Finset.mem_filter.mpr ⟨he, Finset.inter_subset_left⟩
    have hfT : f ∈ F T := Finset.mem_filter.mpr ⟨hfE, Finset.inter_subset_right⟩
    have hp : ({e, f} : Finset (Finset V)) ⊆ F T := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact heT
      · rw [Finset.mem_singleton] at hx
        exact hx.symm ▸ hfT
    have hTwo : 2 ≤ (F T).card := by
      have hh := Finset.card_le_card hp
      rwa [Finset.card_pair hef] at hh
    have hTA : T ∈ A := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr Finset.inter_subset_left, hfcard, hTwo⟩
    exact Finset.mem_biUnion.mpr ⟨T, hTA, Finset.mem_erase.mpr ⟨hef.symm, hfT⟩⟩
  have hCard (T : Finset V) (hT : T ∈ A) : (choices T).card ≤ r - 1 := by
    obtain ⟨hTe, hTd, _⟩ := Finset.mem_filter.mp hT
    have heT : e ∈ F T := Finset.mem_filter.mpr ⟨he, Finset.mem_powerset.mp hTe⟩
    change ((F T).erase e).card ≤ r - 1
    rw [Finset.card_erase_of_mem heT]
    exact Nat.sub_le_sub_right (hcode T hTd) 1
  exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul A choices (r - 1) hCard)

private theorem color_with_few_facets {V : Type} [DecidableEq V] (d r : ℕ)
    (E : Finset (Finset V)) (hpos : 0 < r + d - 1)
    (hcode : ∀ T : Finset V, T.card = d - 1 → (E.filter fun e => T ⊆ e).card ≤ r)
    (hsmall : ∀ e ∈ E, (repeatedFacets d E e).card * (r - 1) < r + d - 1) :
    ∃ c : Finset V → Fin (r + d - 1), ∀ e ∈ E, ∀ f ∈ E, e ≠ f →
      (e ∩ f).card = d - 1 → c e ≠ c f := by
  classical
  have hSym : Symmetric (conflict d : Finset V → Finset V → Prop) := by
    intro e f h
    exact ⟨h.1.symm, by simpa only [Finset.inter_comm f e] using h.2⟩
  have hIr : Irreflexive (conflict d : Finset V → Finset V → Prop) :=
    fun _ h => h.1 rfl
  have hDegree (e : Finset V) (he : e ∈ E) :
      (E.filter (conflict d e)).card < r + d - 1 := by
    have hfilter : E.filter (conflict d e) =
        E.filter (fun f => e ≠ f ∧ (e ∩ f).card = d - 1) := by
      ext f
      simp only [Finset.mem_filter, conflict]
    rw [hfilter]
    exact (conflict_bound d r E hcode e he).trans_lt (hsmall e he)
  obtain ⟨c, hc⟩ := greedy E (r + d - 1) hpos (conflict d) hSym hIr hDegree
  exact ⟨c, fun e he f hf hne hint => hc e he f hf ⟨hne, hint⟩⟩

/-- Codegree exceeds uniformity, with a large local facet bound. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (d r : ℕ) (E : Finset (Finset V)),
    4 ≤ d → 3 ≤ r → r + d - 1 < Fintype.card V → (∀ e ∈ E, e.card = d) →
    (∀ T : Finset V, T.card = d - 1 → (E.filter fun e => T ⊆ e).card ≤ r) →
    (¬ ∃ label : V → Fin (r + d - 1), ∀ x y,
      (∃ e ∈ E, ∃ f ∈ E, e \ f = {x} ∧ f \ e = {y}) → label x ≠ label y) →
    d < r →
    (∃ e ∈ E, r + d - 1 ≤ (e.powerset.filter fun T =>
      T.card = d - 1 ∧ 2 ≤ (E.filter fun f => T ⊆ f).card).card * (r - 1)) →
    ∃ c : Finset V → Fin (r + d - 1), ∀ e ∈ E, ∀ f ∈ E, e ≠ f →
      (e ∩ f).card = d - 1 → c e ≠ c f

/-- Codegree at most the uniformity, with a large local facet bound. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (d r : ℕ) (E : Finset (Finset V)),
    4 ≤ d → 3 ≤ r → r + d - 1 < Fintype.card V → (∀ e ∈ E, e.card = d) →
    (∀ T : Finset V, T.card = d - 1 → (E.filter fun e => T ⊆ e).card ≤ r) →
    (¬ ∃ label : V → Fin (r + d - 1), ∀ x y,
      (∃ e ∈ E, ∃ f ∈ E, e \ f = {x} ∧ f \ e = {y}) → label x ≠ label y) →
    r ≤ d →
    (∃ e ∈ E, r + d - 1 ≤ (e.powerset.filter fun T =>
      T.card = d - 1 ∧ 2 ≤ (E.filter fun f => T ⊆ f).card).card * (r - 1)) →
    ∃ c : Finset V → Fin (r + d - 1), ∀ e ∈ E, ∀ f ∈ E, e ≠ f →
      (e ∩ f).card = d - 1 → c e ≠ c f

theorem main : H1 → H2 → OMA.R_opg_a_generalization_of_vizings_theorem_R1_H2_R1.H2 := by
  classical
  intro hHigh hLow V _ _ d r E hd hr hV huniform hcode hlabel
  by_cases h : ∃ e ∈ E, r + d - 1 ≤ (repeatedFacets d E e).card * (r - 1)
  · by_cases hl : r ≤ d
    · exact hLow V d r E hd hr hV huniform hcode hlabel hl h
    · exact hHigh V d r E hd hr hV huniform hcode hlabel (Nat.lt_of_not_ge hl) h
  · exact color_with_few_facets d r E (by omega) hcode
      (fun e he => Nat.lt_of_not_ge (fun hh => h ⟨e, he, hh⟩))

end OMA.R_opg_a_generalization_of_vizings_theorem_R1_H2_R1_H2_R1
