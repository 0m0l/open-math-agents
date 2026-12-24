import OMAStatements.S_mo_156923
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_156923.main := by
  intro k m
  classical
  let F : {f : Fin k → Fin (m+1) // Antitone f} → Sym (Fin (m+1)) k :=
    fun f => ⟨(List.ofFn f.1 : Multiset (Fin (m+1))), by simp⟩
  have hF : Function.Bijective F := by
    constructor
    · intro f g h
      have h1 : (List.ofFn f.1 : Multiset (Fin (m+1))) = (List.ofFn g.1 : Multiset (Fin (m+1))) :=
        congrArg Subtype.val h
      have h2 := Multiset.coe_eq_coe.mp h1
      have h3 : List.ofFn f.1 = List.ofFn g.1 :=
        h2.eq_of_pairwise (le := (· ≥ ·)) (fun a b _ _ x y => le_antisymm y x)
          (List.pairwise_ofFn.mpr fun i j hij => f.2 hij.le)
          (List.pairwise_ofFn.mpr fun i j hij => g.2 hij.le)
      exact Subtype.ext (List.ofFn_injective h3)
    · intro s
      let l := s.1.sort (· ≥ ·)
      have hl : l.length = k := by simp [l]
      have hs : l.Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
      refine ⟨⟨fun i => l[i.1]'(by omega), ?_⟩, ?_⟩
      · intro i j hij
        rcases eq_or_lt_of_le hij with h | h
        · subst h; exact le_rfl
        · exact List.pairwise_iff_getElem.mp hs i.1 j.1 (by omega) (by omega) h
      · apply Subtype.ext
        have : List.ofFn (fun i : Fin k => l[i.1]'(by omega)) = l := by
          apply List.ext_getElem
          · simp [hl]
          · intro n h1 h2; simp
        show (List.ofFn (fun i : Fin k => l[i.1]'(by omega)) : Multiset (Fin (m+1))) = s.1
        rw [this]
        exact Multiset.sort_eq _ _
  have h := Fintype.card_of_bijective hF
  rw [Sym.card_sym_eq_choose, Fintype.card_subtype, Fintype.card_fin] at h
  have e : m + 1 + k - 1 = m + k := by omega
  rw [e] at h
  rw [← h]
  rfl
