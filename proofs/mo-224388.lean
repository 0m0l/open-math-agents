import OMAStatements.S_mo_224388

open OMA.S_mo_224388

namespace OMA.P_mo_224388

theorem key {I : Type u} {P S G : I → Type u} {A B : Type u} (T : ∀ i, S i → G i)
    (a : Ops P S A) (b : Ops P G B) (X : Set A) (μ : X → B) (g : A → B)
    (hgμ : ∀ x : X, g x.val = μ x) (hg : IsHom a (fun i f => b i (T i f)) g) :
    ∀ r : Term P S X, g (r.eval a Subtype.val) = r.eval (fun i f => b i (T i f)) μ := by
  intro r
  induction r with
  | var x => simp only [Term.eval]; exact hgμ x
  | app i f args ih =>
    simp only [Term.eval]
    rw [hg]
    congr 1
    funext j
    exact ih j

end OMA.P_mo_224388

theorem OMA.solution : type_of% @OMA.S_mo_224388.main := by
  intro I P F S G inc T A B a b X μ hX _hμ hgen
  have hsurj : ∀ y : A, ∃ s : Term P S X, s.eval a Subtype.val = y := by
    have hC := hgen {y | ∃ s : Term P S X, s.eval a Subtype.val = y}
      (fun y hy => ⟨Term.var ⟨y, hy⟩, rfl⟩)
      (fun i f x hx => by
        choose s hs using hx
        refine ⟨Term.app i f s, ?_⟩
        simp only [Term.eval]
        congr 1
        funext j
        exact hs j)
    intro y
    have hy : y ∈ ({y | ∃ s : Term P S X, s.eval a Subtype.val = y} : Set A) := by
      rw [hC]; trivial
    exact hy
  constructor
  · rintro ⟨g, ⟨hgμ, hg⟩, _⟩ s t hst
    rw [← OMA.P_mo_224388.key T a b X μ g hgμ hg s,
      ← OMA.P_mo_224388.key T a b X μ g hgμ hg t, hst]
  · intro hcond
    choose sel hsel using hsurj
    refine ⟨fun y => (sel y).eval (fun i f => b i (T i f)) μ, ⟨?_, ?_⟩, ?_⟩
    · intro x
      have h := hcond (sel x.val) (Term.var x) (by rw [hsel]; rfl)
      simpa [Term.eval] using h
    · intro i f x
      have h := hcond (sel (a i f x)) (Term.app i f (fun j => sel (x j))) (by
        rw [hsel]
        simp only [Term.eval]
        congr 1
        funext j
        rw [hsel])
      dsimp only
      rw [h]
      simp only [Term.eval]
    · rintro g ⟨hgμ, hg⟩
      funext y
      exact (congrArg g (hsel y)).symm.trans (OMA.P_mo_224388.key T a b X μ g hgμ hg (sel y))
