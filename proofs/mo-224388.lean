import OMAStatements.S_mo_224388
import Mathlib

namespace OMA.S_mo_224388

universe u

theorem eval_hom {I : Type u} {P S : I → Type u} {A B : Type u} {X : Set A}
    (a : Ops P S A) (b' : Ops P S B) (μ : X → B) (g : A → B)
    (hgX : ∀ x : X, g x.val = μ x) (hg : IsHom a b' g) :
    ∀ t : Term P S X, g (t.eval a Subtype.val) = t.eval b' μ := by
  intro t
  induction t with
  | var x => exact hgX x
  | app i f args ih =>
    simp only [Term.eval]
    rw [hg]
    congr 1
    funext j
    exact ih j

theorem all_terms {I : Type u} {P S : I → Type u} {A : Type u} {X : Set A}
    (a : Ops P S A) (hgen : Generates a X) :
    ∀ y : A, ∃ t : Term P S X, t.eval a Subtype.val = y := by
  have h := hgen {y | ∃ t : Term P S X, t.eval a Subtype.val = y}
    (fun x hx => ⟨Term.var ⟨x, hx⟩, rfl⟩)
    (by
      intro i f x hx
      refine ⟨Term.app i f (fun j => Classical.choose (hx j)), ?_⟩
      simp only [Term.eval]
      congr 1
      funext j
      exact Classical.choose_spec (hx j))
  intro y
  have : y ∈ {y | ∃ t : Term P S X, t.eval a Subtype.val = y} := by rw [h]; trivial
  exact this

end OMA.S_mo_224388

open OMA.S_mo_224388 in
theorem OMA.solution : type_of% @OMA.S_mo_224388.main := by
  intro I P F S G inc T A B a b X μ hX _ hgen
  have hall := all_terms a hgen
  constructor
  · rintro ⟨g, ⟨hgX, hghom⟩, -⟩ s t hst
    rw [← eval_hom a _ μ g hgX hghom s, ← eval_hom a _ μ g hgX hghom t, hst]
  · intro H
    let g : A → B := fun y => (Classical.choose (hall y)).eval (fun i f => b i (T i f)) μ
    have hwd : ∀ (t : Term P S X) (y : A), t.eval a Subtype.val = y →
        g y = t.eval (fun i f => b i (T i f)) μ := by
      intro t y ht
      apply H
      rw [Classical.choose_spec (hall y), ht]
    have hgX : ∀ x : X, g x.val = μ x := fun x => hwd (Term.var x) x.val rfl
    have hghom : IsHom a (fun i f => b i (T i f)) g := by
      intro i f x
      have hx : (Term.app i f (fun j => Classical.choose (hall (x j)))).eval a Subtype.val =
          a i f x := by
        simp only [Term.eval]
        congr 1
        funext j
        exact Classical.choose_spec (hall (x j))
      rw [hwd _ _ hx]
      rfl
    refine ⟨g, ⟨hgX, hghom⟩, ?_⟩
    rintro g' ⟨hg'X, hg'hom⟩
    funext y
    obtain ⟨t, rfl⟩ := hall y
    rw [eval_hom a _ μ g' hg'X hg'hom t, hwd t _ rfl]
