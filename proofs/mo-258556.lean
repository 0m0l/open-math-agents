import OMAStatements.S_mo_258556

open Finset
open scoped symmDiff

theorem OMA.solution : type_of% @OMA.S_mo_258556.main := by
  classical
  intro n a b c _ han hb hthreshold
  let k := (a + 1) / 2 + (b - 1) / 2
  have hka : k ≤ a := hthreshold.trans (min_le_left _ _)
  have hkc : k ≤ c := hthreshold.trans (min_le_right _ _)
  let admissible (F : Finset (Finset (Fin n))) : Prop :=
    (∀ S ∈ F, #S = a) ∧
    (∀ S ∈ F, ∀ U ∈ F, S ≠ U → b ≤ #(S ∆ U))
  let families := univ.filter admissible
  have mem_families (F : Finset (Finset (Fin n))) :
      F ∈ families ↔ admissible F := by simp [families]
  have hne : families.Nonempty := ⟨∅, (mem_families _).2 (by simp [admissible])⟩
  obtain ⟨F, hF, hmax⟩ := families.exists_max_image card hne
  obtain ⟨hweight, hsep⟩ := (mem_families _).1 hF
  have cover (U : Finset (Fin n)) (hU : #U = a) : ∃ S ∈ F, #(U ∆ S) < b := by
    by_cases hUF : U ∈ F
    · exact ⟨U, hUF, by simpa [symmDiff_self] using hb⟩
    by_contra! hfar
    have hins : admissible (insert U F) := by
      constructor
      · intro S hS
        rcases mem_insert.mp hS with rfl | hS
        · exact hU
        · exact hweight S hS
      · intro S hS V hV hSV
        rcases mem_insert.mp hS with rfl | hSF <;>
          rcases mem_insert.mp hV with rfl | hVF
        · exact (hSV rfl).elim
        · exact hfar V hVF
        · rw [symmDiff_comm]
          exact hfar S hSF
        · exact hsep S hSF V hVF hSV
    have hcard := hmax (insert U F) ((mem_families _).2 hins)
    rw [card_insert_of_notMem hUF] at hcard
    omega
  refine ⟨F, hweight, hsep, ?_⟩
  intro T hT
  obtain ⟨W, hWT, hW⟩ := exists_subset_card_eq (hkc.trans hT)
  have hauniv : a ≤ #(univ : Finset (Fin n)) := by simpa using han
  obtain ⟨U, hWU, _, hU⟩ :=
    exists_subsuperset_card_eq (subset_univ W) (hW.symm ▸ hka) hauniv
  obtain ⟨S, hS, hclose⟩ := cover U hU
  have hdiff : #(U \ S) = #(S \ U) := card_sdiff_comm (hU.trans (hweight S hS).symm)
  have hd : Disjoint (U \ S) (S \ U) :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  rw [Finset.symmDiff_def, card_union_of_disjoint hd, ← hdiff] at hclose
  have hloss := card_le_card (sdiff_subset_sdiff_left (u := S) hWU)
  have hsplit := card_sdiff_add_card_inter W S
  have hoverlap : #(W ∩ S) ≤ #(S ∩ T) := by
    rw [inter_comm W S]
    exact card_le_card (inter_subset_inter Subset.rfl hWT)
  change #W = (a + 1) / 2 + (b - 1) / 2 at hW
  exact ⟨S, hS, by omega⟩
