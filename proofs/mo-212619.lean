import OMAStatements.S_mo_212619

/-!
Source: https://mathoverflow.net/questions/212619
Credit: @Kay0k1

Finite twist family criterion: a vanishing sum of real root signs forces a positive sign, and the conjugate-inverse identity persists under twisting. Assumes cancellation, not a Hecke root number formula.
-/

open OMA.S_mo_212619

theorem OMA.solution : type_of% @OMA.S_mo_212619.main := by
  intro G _ c L S W hl hc hs hf hw hz
  have ex : ∃ χ ∈ S, W (L * χ) = 1 := by
    by_contra! h
    have e : ∀ χ ∈ S, W (L * χ) = -1 := fun χ hχ => (hw χ hχ).resolve_right (h χ hχ)
    have lt : (∑ χ ∈ S, W (L * χ)) < 0 := Finset.sum_neg (fun χ hχ => by rw [e χ hχ]; norm_num) hs
    exact (ne_of_lt lt) hz
  obtain ⟨χ,hχ,e⟩ := ex
  refine ⟨χ,hχ,?_,(hf χ hχ).1,e,?_⟩
  · intro he
    have eq : L * χ = L := by ext x; simp [he]
    rw [eq, hl] at e
    norm_num at e
  · intro x
    simp [hc, (hf χ hχ).2, mul_comm]
