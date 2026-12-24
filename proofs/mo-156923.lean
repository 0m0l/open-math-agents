import OMAStatements.S_mo_156923
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_156923.main := by
  intro k m
  have h : (OMA.S_mo_156923.boxDiagrams k m).card
      = (Finset.univ : Finset (Sym (Fin (m + 1)) k)).card := by
    refine Finset.card_bij (fun l _ => (⟨(List.ofFn l : Multiset (Fin (m + 1))), by simp⟩ :
      Sym (Fin (m + 1)) k)) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro a ha b hb hab
      simp only [OMA.S_mo_156923.boxDiagrams, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have hp : (List.ofFn a).Perm (List.ofFn b) := Multiset.coe_eq_coe.1 (congrArg Subtype.val hab)
      apply List.ofFn_injective
      refine hp.eq_of_pairwise (le := fun x y => y ≤ x) (fun x y _ _ h1 h2 => le_antisymm h2 h1) ?_ ?_
      · exact List.pairwise_ofFn.2 (fun i j hij => ha i j hij.le)
      · exact List.pairwise_ofFn.2 (fun i j hij => hb i j hij.le)
    · rintro ⟨s, hs⟩ -
      have hl : (s.sort (fun x y => y ≤ x)).length = k := by simp [hs]
      have hsort := s.pairwise_sort (fun x y => y ≤ x)
      have he := s.sort_eq (fun x y => y ≤ x)
      generalize s.sort (fun x y => y ≤ x) = L at hl hsort he
      subst hl
      refine ⟨L.get, ?_, ?_⟩
      · simp only [OMA.S_mo_156923.boxDiagrams, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i j hij
        rcases hij.eq_or_lt with rfl | hlt
        · exact le_rfl
        · exact List.pairwise_iff_get.1 hsort i j hlt
      · apply Subtype.ext
        simpa using he
  rw [h, Finset.card_univ, Sym.card_sym_eq_choose, Fintype.card_fin]
  congr 1
  omega
