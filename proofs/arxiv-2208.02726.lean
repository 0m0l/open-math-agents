import OMAStatements.S_arxiv_2208_02726
import Mathlib

namespace OMA.X220802726
open OMA.S_arxiv_2208_02726

theorem fitsIff {p n : ℕ} [Fact p.Prime] (V : Finset (Fin n → ZMod p)) (a : Fin n → ZMod p)
    (ha : a ∈ V) (S : Finset (Fin n)) :
    Fits V (fun v => if v = a then (1 : ZMod p) else 0) S ↔
      ∀ b ∈ V, b ≠ a → ∃ i ∈ S, a i ≠ b i := by
  constructor
  · rintro ⟨f, hf, hV⟩ b hb hba
    by_contra hc
    push Not at hc
    have h1 : f a = 1 := by simpa using hV a ha
    have h2 : f b = 0 := by simpa [hba] using hV b hb
    have := hf a b hc
    rw [h1, h2] at this
    exact one_ne_zero this
  · intro h
    classical
    refine ⟨fun x => if ∀ i ∈ S, x i = a i then 1 else 0, ?_, ?_⟩
    · intro x y hxy
      have e : (∀ i ∈ S, x i = a i) ↔ (∀ i ∈ S, y i = a i) :=
        ⟨fun h i hi => (hxy i hi).symm.trans (h i hi), fun h i hi => (hxy i hi).trans (h i hi)⟩
      by_cases hx : ∀ i ∈ S, x i = a i
      · simp only [if_pos hx, if_pos (e.1 hx)]
      · simp only [if_neg hx, if_neg (fun h => hx (e.2 h))]
    · intro v hv
      by_cases hva : v = a
      · subst hva
        simp
      · obtain ⟨i, hi, hne⟩ := h v hv hva
        simp only [if_neg hva]
        rw [if_neg]
        intro hall
        exact hne (hall i hi).symm

end OMA.X220802726

open OMA.S_arxiv_2208_02726 OMA.X220802726 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2208_02726.main := by
  intro p _ n V hV hdiag
  obtain ⟨a, ha, hdiag⟩ := hdiag
  obtain ⟨b, hb, hba⟩ : ∃ b ∈ V, b ≠ a := Finset.exists_mem_ne hV a
  have hmin : ∀ U : Finset (Fin n), Fits V (fun v => if v = a then (1 : ZMod p) else 0) U →
      ∃ M ⊆ U, IsMinset V (fun v => if v = a then (1 : ZMod p) else 0) M := by
    intro U hU
    obtain ⟨M, ⟨hMU, hM⟩, hm⟩ := (wellFounded_lt (α := Finset (Fin n))).has_min
      {S | S ⊆ U ∧ Fits V (fun v => if v = a then (1 : ZMod p) else 0) S} ⟨U, subset_rfl, hU⟩
    exact ⟨M, hMU, hM, fun S' hS' hf => hm S' ⟨hS'.subset.trans hMU, hf⟩ hS'⟩
  have hoff : ∀ c ∈ V, c ≠ a → ∀ j : Fin n, ∃ i, i ≠ j ∧ a i ≠ c i := by
    intro c hc hca j
    obtain ⟨i, hi, hij⟩ := Finset.exists_mem_ne (hdiag c hc hca) j
    exact ⟨i, hij, (Finset.mem_filter.1 hi).2⟩
  obtain ⟨M1, -, hM1⟩ := hmin Finset.univ ((fitsIff V a ha _).2 (fun c hc hca => by
    obtain ⟨i, -, hi⟩ := hoff c hc hca ⟨0, by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        exact absurd (Subsingleton.elim c a) hca
      · exact h⟩
    exact ⟨i, Finset.mem_univ _, hi⟩))
  obtain ⟨j, hj, -⟩ := (fitsIff V a ha M1).1 hM1.1 b hb hba
  obtain ⟨M2, hM2U, hM2⟩ := hmin (Finset.univ.erase j) ((fitsIff V a ha _).2 (fun c hc hca => by
    obtain ⟨i, hij, hi⟩ := hoff c hc hca j
    exact ⟨i, Finset.mem_erase.2 ⟨hij, Finset.mem_univ _⟩, hi⟩))
  refine ⟨fun v => if v = a then (1 : ZMod p) else 0, M1, M2, ?_, hM1, hM2⟩
  intro h
  rw [h] at hj
  exact (Finset.mem_erase.1 (hM2U hj)).1 rfl
