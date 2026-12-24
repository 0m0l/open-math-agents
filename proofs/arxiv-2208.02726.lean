import OMAStatements.S_arxiv_2208_02726
import Mathlib

open OMA.S_arxiv_2208_02726

private lemma shrinkSet {p n : ℕ} {V : Finset (Fin n → ZMod p)} {T} (S : Finset (Fin n)) (h : Fits V T S) : ∃ U ⊆ S, IsMinset V T U := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hm : ∀ U, U ⊂ S → ¬ Fits V T U
    · exact ⟨S, Finset.Subset.rfl, h, hm⟩
    · push_neg at hm
      obtain ⟨U, hus, hu⟩ := hm
      obtain ⟨W, hw, hm⟩ := ih U hus hu
      exact ⟨W, hw.trans (le_of_lt hus), hm⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_02726.main := by
  classical
  intro p hp n V hV hD
  obtain ⟨a, ha, hd⟩ := hD
  let T : (Fin n → ZMod p) → ZMod p := fun x => if x = a then 1 else 0
  have hfull : Fits V T Finset.univ := ⟨T, fun x y h => congrArg T (funext fun i => h i (Finset.mem_univ i)), by simp⟩
  obtain ⟨S, _, hs⟩ := shrinkSet _ hfull
  have hn : S.Nonempty := by
    by_contra hn
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    obtain ⟨b, hb, hba⟩ : ∃ b ∈ V, b ≠ a := by
      by_contra hh
      push_neg at hh
      have hsub : V ⊆ {a} := fun b hb => Finset.mem_singleton.mpr (hh b hb)
      have := Finset.card_le_card hsub
      simp at this
      omega
    obtain ⟨f, hf, hv⟩ := hs.1
    have hh := hf a b (by simp [he])
    rw [hv a ha, hv b hb] at hh
    simp [T,hba] at hh
  obtain ⟨j,hj⟩ := hn
  let R := (Finset.univ : Finset (Fin n)).erase j
  let P := fun x : Fin n → ZMod p => ∀ i ∈ R, x i = a i
  have hr : Fits V T R := by
    refine ⟨fun x => if P x then 1 else 0, ?_, ?_⟩
    · intro x y h
      have hh : P x ↔ P y := forall₂_congr fun i hi => by rw [h i hi]
      simp only [hh]
    · intro b hb
      by_cases e : b = a
      · subst b
        simp [P,T]
      · have np : ¬ P b := by
          intro h
          have hsub : (Finset.univ.filter fun i => a i ≠ b i) ⊆ {j} := by
            intro i hi
            by_contra hn
            have hij : i ≠ j := by simpa using hn
            exact (Finset.mem_filter.mp hi).2 (h i (by simp [R,hij])).symm
          have hc := Finset.card_le_card hsub
          simp only [Finset.card_singleton] at hc
          have := hd b hb e
          omega
        simp [np,T,e]
  obtain ⟨U,hu,hm⟩ := shrinkSet R hr
  refine ⟨T,S,U,?_,hs,hm⟩
  rintro rfl
  have := hu hj
  simpa [R] using this
