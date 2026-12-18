import OMAStatements.S_arxiv_1810_13406
import Mathlib

open OMA.S_arxiv_1810_13406 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1810_13406.main := by
  intro E V edges src dst label n h
  set I := vertexIdeal edges src dst label n with hI
  let cut : ℕ → Finset E := fun k => edges.filter (fun e => src e < k ∧ k ≤ dst e)
  have key : ∀ k, 1 ≤ k → k ≤ n + 1 →
      Ideal.Quotient.mk I (edgeProduct label (cut k)) =
        Ideal.Quotient.mk I (edgeProduct label (outgoing edges src 0)) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      congr 2
      ext e
      simp only [cut, outgoing, Finset.mem_filter]
      constructor
      · rintro ⟨he, h1, _⟩; exact ⟨he, by omega⟩
      · rintro ⟨he, h1⟩; have := h e he; exact ⟨he, by omega, by omega⟩
    | succ k hk1 ih =>
      intro hk2
      rw [← ih (by omega)]
      let mid := edges.filter (fun e => src e < k ∧ k < dst e)
      have eA : (cut k).filter (fun e => dst e = k) = incoming edges dst k := by
        ext e
        simp only [cut, incoming, Finset.mem_filter]
        constructor
        · rintro ⟨⟨he, _, _⟩, h2⟩; exact ⟨he, h2⟩
        · rintro ⟨he, h2⟩; have := h e he; exact ⟨⟨he, by omega, by omega⟩, h2⟩
      have eB : (cut k).filter (fun e => ¬ dst e = k) = mid := by
        ext e
        simp only [cut, mid, Finset.mem_filter]
        constructor
        · rintro ⟨⟨he, _, _⟩, h2⟩; exact ⟨he, by omega, by omega⟩
        · rintro ⟨he, _, _⟩; exact ⟨⟨he, by omega, by omega⟩, by omega⟩
      have eC : (cut (k+1)).filter (fun e => src e = k) = outgoing edges src k := by
        ext e
        simp only [cut, outgoing, Finset.mem_filter]
        constructor
        · rintro ⟨⟨he, _, _⟩, h2⟩; exact ⟨he, h2⟩
        · rintro ⟨he, h2⟩; have := h e he; exact ⟨⟨he, by omega, by omega⟩, h2⟩
      have eD : (cut (k+1)).filter (fun e => ¬ src e = k) = mid := by
        ext e
        simp only [cut, mid, Finset.mem_filter]
        constructor
        · rintro ⟨⟨he, _, _⟩, h2⟩; exact ⟨he, by omega, by omega⟩
        · rintro ⟨he, _, _⟩; exact ⟨⟨he, by omega, by omega⟩, by omega⟩
      have pk : edgeProduct label (cut k) =
          edgeProduct label (incoming edges dst k) * edgeProduct label mid := by
        unfold edgeProduct
        rw [← eA, ← eB, Finset.prod_filter_mul_prod_filter_not]
      have pk1 : edgeProduct label (cut (k+1)) =
          edgeProduct label (outgoing edges src k) * edgeProduct label mid := by
        unfold edgeProduct
        rw [← eC, ← eD, Finset.prod_filter_mul_prod_filter_not]
      have hrel : Ideal.Quotient.mk I (edgeProduct label (incoming edges dst k)) =
          Ideal.Quotient.mk I (edgeProduct label (outgoing edges src k)) := by
        rw [Ideal.Quotient.eq]
        exact Ideal.subset_span ⟨k, by omega, by omega, rfl⟩
      rw [pk, pk1, map_mul, map_mul, hrel]
  have hend : cut (n + 1) = incoming edges dst (n + 1) := by
    ext e
    simp only [cut, incoming, Finset.mem_filter]
    constructor
    · rintro ⟨he, _, _⟩; have := h e he; exact ⟨he, by omega⟩
    · rintro ⟨he, h2⟩; have := h e he; exact ⟨he, by omega, by omega⟩
  rw [← hend, key (n + 1) (by omega) le_rfl]
