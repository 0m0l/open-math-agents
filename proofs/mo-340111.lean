import OMAStatements.S_mo_340111

/-!
# Counterexample to representables being sheaves and slice fibrations being stacks (MO 340111)

Refutes the disjunction using the discrete two-object category `Discrete Bool` equipped with the
indiscrete/top Grothendieck topology `⊤` and base object `U = Discrete.mk true`.
At `X = Discrete.mk false`, the empty sieve `⊥` covers `X`.
- If `yoneda.obj U` were a `⊤`-sheaf, the empty compatible family over `⊥` would admit an
  amalgamation `Discrete.mk false ⟶ Discrete.mk true`, impossible since `false ≠ true`.
- If `fibresOfOver U` were a `⊤`-stack, the functor `toDescentData` along `⊥` would be
  essentially surjective, so the empty descent datum over `⊥` would lie in the essential image of
  some object in the fibre over `Discrete.mk false`, again giving a morphism
  `Discrete.mk false ⟶ Discrete.mk true`.
-/

open CategoryTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_340111.main) := by
  intro hmain
  rcases hmain with hsheaf | hstack
  · have hs := hsheaf (Discrete Bool) ⊤ (Discrete.mk true) (X := Discrete.mk false)
      (S := ⊥) trivial
    obtain ⟨t, -, -⟩ := hs (fun _ _ hp => False.elim hp)
      (fun {_ _ _} _ _ {_ _} h₁ _ _ => False.elim h₁)
    exact Bool.noConfusion (Discrete.eq_of_hom t)
  · have hst := hstack (Discrete Bool) ⊤ (Discrete.mk true)
    have hess := hst.essSurj_of_sieve (⊥ : Sieve (Discrete.mk false)) trivial
    obtain ⟨M, -⟩ := hess.mem_essImage
      { obj := fun i => False.elim i.property
        hom := fun {_} _ {i₁ _} _ _ _ _ => False.elim i₁.property
        pullHom_hom := fun {_ _} _ _ _ _ {i₁ _} _ _ _ _ _ _ _ _ => False.elim i₁.property
        hom_self := fun {_} _ {i} _ _ => False.elim i.property
        hom_comp := fun {_} _ {i₁ _ _} _ _ _ _ _ _ => False.elim i₁.property }
    exact Bool.noConfusion (Discrete.eq_of_hom M.as)
