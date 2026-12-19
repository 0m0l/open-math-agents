import OMAStatements.S_arxiv_2511_08515
import Mathlib

namespace OMA.P_arxiv_2511_08515

open FirstOrder
open scoped FirstOrder

theorem relmap_replace {L : Language} {A : Type*} [L.Structure A] (g : A → A)
    (hg : ∀ a : A, OMA.S_arxiv_2511_08515.Indistinguishable (L := L) a (g a))
    {n : ℕ} (r : L.Relations n) (x : Fin n → A) :
    Language.Structure.RelMap r (g ∘ x) ↔ Language.Structure.RelMap r x := by
  classical
  have key : ∀ s : Finset (Fin n),
      (Language.Structure.RelMap r (fun j => if j ∈ s then g (x j) else x j) ↔
        Language.Structure.RelMap r x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      have h1 : (fun j => if j ∈ insert i s then g (x j) else x j) =
          Function.update (fun j => if j ∈ s then g (x j) else x j) i (g (x i)) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      have h2 : (fun j => if j ∈ s then g (x j) else x j) =
          Function.update (fun j => if j ∈ s then g (x j) else x j) i (x i) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [hi]
        · simp [Function.update_of_ne hj]
      rw [h1, ← (hg (x i) r _ i), ← h2]
      exact ih
  have := key Finset.univ
  simpa [Function.comp_def] using this

theorem solution_main : type_of% @OMA.S_arxiv_2511_08515.main := by
  intro L _ A B _ _
  constructor
  · rintro ⟨f, hs, hf⟩
    let s := Function.surjInv hs
    have hfs : ∀ b, f (s b) = b := Function.surjInv_eq hs
    refine ⟨{ toFun := s, inj' := Function.injective_surjInv hs,
              map_fun' := fun {n} g _ => isEmptyElim g,
              map_rel' := ?_ }, ?_⟩
    · intro n r x
      rw [← hf r (s ∘ x)]
      have : f ∘ s ∘ x = x := by funext j; simp [hfs]
      rw [this]
    · intro a _
      refine ⟨f a, ?_⟩
      intro n r x i
      change Language.Structure.RelMap r (Function.update x i a) ↔
        Language.Structure.RelMap r (Function.update x i (s (f a)))
      rw [← hf r (Function.update x i a), ← hf r (Function.update x i (s (f a))),
        Function.comp_update, Function.comp_update, hfs]
  · rintro ⟨e, he⟩
    classical
    let f : A → B := fun a =>
      if h : a ∈ Set.range e then Classical.choose h else Classical.choose (he a h)
    have hfe : ∀ b, f (e b) = b := by
      intro b
      have h : e b ∈ Set.range e := ⟨b, rfl⟩
      simp only [f, dif_pos h]
      exact e.injective (Classical.choose_spec h)
    have hind : ∀ a, OMA.S_arxiv_2511_08515.Indistinguishable (L := L) a (e (f a)) := by
      intro a
      by_cases h : a ∈ Set.range e
      · obtain ⟨b, rfl⟩ := h
        rw [hfe]
        intro _ _ _
        exact Iff.rfl
      · have hf : f a = Classical.choose (he a h) := by simp only [f, dif_neg h]
        rw [hf]
        exact Classical.choose_spec (he a h)
    refine ⟨f, fun b => ⟨e b, hfe b⟩, ?_⟩
    intro n r x
    rw [← e.map_rel r (f ∘ x)]
    exact relmap_replace (L := L) (fun a => e (f a)) hind r x

end OMA.P_arxiv_2511_08515

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_08515.main :=
  OMA.P_arxiv_2511_08515.solution_main
