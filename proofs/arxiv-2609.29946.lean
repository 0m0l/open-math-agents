import OMAStatements.S_arxiv_2609_29946
import Mathlib

open OMA.S_arxiv_2609_29946

private lemma resolve_eq_of_ne_sing {m k : ℕ} (K : SingularGaussDiagram m k)
    (ε : Fin k → Bool) (j₀ : Fin k) {i : Fin m} (hi : i ≠ K.sing j₀) :
    (resolve K (Function.update ε j₀ (!ε j₀))).foot i = (resolve K ε).foot i ∧
    (resolve K (Function.update ε j₀ (!ε j₀))).head i = (resolve K ε).head i ∧
    (resolve K (Function.update ε j₀ (!ε j₀))).sign i = (resolve K ε).sign i := by
  have hflip :
      (open Classical in
        if h : ∃ j : Fin k, K.sing j = i then !(Function.update ε j₀ (!ε j₀) h.choose)
        else false) =
      (open Classical in
        if h : ∃ j : Fin k, K.sing j = i then !ε h.choose else false) := by
    by_cases h : ∃ j : Fin k, K.sing j = i
    · have hne : h.choose ≠ j₀ := by
        intro heq
        apply hi
        rw [← h.choose_spec, heq]
      simp [h, Function.update_of_ne hne]
    · simp [h]
  simp only [resolve]
  simp only [hflip, and_self]

private lemma matchesAt_update_of_not_mem {n m k : ℕ} (G : SignedGaussDiagram n)
    (K : SingularGaussDiagram m k) (ε : Fin k → Bool) (j₀ : Fin k)
    {S : Finset (Fin m)} (hnot : K.sing j₀ ∉ S) :
    MatchesAt G (resolve K (Function.update ε j₀ (!ε j₀))) S ↔
      MatchesAt G (resolve K ε) S := by
  have hmem_ne : ∀ {f : Fin n ↪ Fin m}, Finset.univ.map f = S → ∀ i : Fin n, f i ≠ K.sing j₀ := by
    intro f hmap i heq
    apply hnot
    rw [← hmap, Finset.mem_map]
    exact ⟨i, Finset.mem_univ i, heq⟩
  have hend : ∀ {f : Fin n ↪ Fin m}, Finset.univ.map f = S → ∀ x : Fin n ⊕ Fin n,
      (resolve K (Function.update ε j₀ (!ε j₀))).endpoint (Sum.map f f x) =
        (resolve K ε).endpoint (Sum.map f f x) := by
    intro f hmap x
    cases x with
    | inl i =>
      exact (resolve_eq_of_ne_sing K ε j₀ (hmem_ne hmap i)).1
    | inr i =>
      exact (resolve_eq_of_ne_sing K ε j₀ (hmem_ne hmap i)).2.1
  constructor
  · rintro ⟨f, hmap, hsign, hord⟩
    refine ⟨f, hmap, ?_, ?_⟩
    · intro i
      rw [hsign i, (resolve_eq_of_ne_sing K ε j₀ (hmem_ne hmap i)).2.2]
    · intro x y
      rw [hord x y, hend hmap x, hend hmap y]
  · rintro ⟨f, hmap, hsign, hord⟩
    refine ⟨f, hmap, ?_, ?_⟩
    · intro i
      rw [hsign i, ← (resolve_eq_of_ne_sing K ε j₀ (hmem_ne hmap i)).2.2]
    · intro x y
      rw [hord x y, ← hend hmap x, ← hend hmap y]

private lemma prod_signInt_update {k : ℕ} (ε : Fin k → Bool) (j₀ : Fin k) :
    (∏ j : Fin k, signInt (Function.update ε j₀ (!ε j₀) j)) =
      -(∏ j : Fin k, signInt (ε j)) := by
  have h1 :
      (∏ j : Fin k, signInt (Function.update ε j₀ (!ε j₀) j)) =
        signInt (!ε j₀) * ∏ j ∈ Finset.univ.erase j₀, signInt (ε j) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    simp only [Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have h2 :
      (∏ j : Fin k, signInt (ε j)) =
        signInt (ε j₀) * ∏ j ∈ Finset.univ.erase j₀, signInt (ε j) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
  have hneg : signInt (!ε j₀) = -signInt (ε j₀) := by
    cases ε j₀ <;> rfl
  rw [h1, h2, hneg, neg_mul]

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_29946.main := by
  intro n m G K
  classical
  simp only [singularPairing, pairing, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro S hS
  have hcard : S.card = n := (Finset.mem_powersetCard.mp hS).2
  have hex : ∃ j₀ : Fin (n + 1), K.sing j₀ ∉ S := by
    by_contra h
    push Not at h
    have hsub : Finset.univ.map K.sing ⊆ S := by
      intro x hx
      rw [Finset.mem_map] at hx
      rcases hx with ⟨j, _, rfl⟩
      exact h j
    have hle := Finset.card_le_card hsub
    simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin, hcard] at hle
    omega
  rcases hex with ⟨j₀, hnot⟩
  refine Finset.sum_involution
    (fun ε _ => Function.update ε j₀ (!ε j₀))
    (fun ε _ => ?_)
    (fun ε _ _ => ?_)
    (fun _ _ => Finset.mem_univ _)
    (fun ε _ => ?_)
  · have hm := matchesAt_update_of_not_mem G K ε j₀ hnot
    have hp := prod_signInt_update ε j₀
    rw [hp]
    by_cases hM : MatchesAt G (resolve K ε) S
    · simp [hM, hm.mpr hM]
    · simp [hM, mt hm.mp hM]
  · intro heq
    have hval := congrFun heq j₀
    simp only [Function.update_self] at hval
    cases ε j₀ <;> simp at hval
  · funext j
    by_cases hj : j = j₀
    · subst hj
      simp [Function.update_self]
    · simp [Function.update_of_ne hj]
