import Mathlib

/-!
# Bauer's "pushout diagram" (MO 346338): exact columns + iso on cokernels give a pushout square

Source: https://mathoverflow.net/questions/346338
Question (quoted): "as David Roberts correctly pointed out, this diagram was in the excerpt called 'pushout diagram'.
I still not know why it is called 'pushout diagram', but I'm pretty sure, that the answer to this question would
also provide an answer of my primary question."
Proved here: Let `A' → A → A''` be exact with `A → A''` surjective, `0 → B' → B → B''` exact with `B' → B`
injective, and let `f : A' → B'`, `g : A → B`, `h : A'' → B''` make both squares commute, with `h` bijective.
Then the square `A' → A`, `A' → B'`, `B' → B`, `A → B` is a pushout of abelian groups: for every abelian group
`T` and homomorphisms `u : B' → T`, `v : A → T` with `u ∘ f = v ∘ i` there is exactly one `w : B → T` with
`w ∘ j = u` and `w ∘ g = v`.
Relation to the question: a standard algebraic fact that explains why such a diagram can be called a pushout
diagram (Bauer's paper itself was not consulted). In the post's diagram the second and third
columns are the short exact sequences `H₄(X̄)⊗ℤ → H₄(X) → H₄(X, X̄)` and `H₄(B̄)⊗ℤ → H₄(B) → H₄(B, B̄)`, and the
bottom map `H₄(X, X̄) → H₄(B, B̄)` is an isomorphism; with `A' = H₄(X̄)⊗_{ℤG}ℤ`, `A = H₄(X)`, `B' = H₄(B̄)⊗_{ℤG}ℤ`,
`B = H₄(B)` the lemma shows the upper-left square is a pushout square.
Not settled here: why the columns of the diagram are exact (the construction of the vertical sequences), why the
`H₃(B, X)` terms vanish, and the rest of the proof of Bauer's Proposition 1; these are topological inputs taken as
hypotheses of the lemma.
Modelling choices: abelian groups as `AddCommGroup`s, maps as `AddMonoidHom`s; exactness written as
`range i = ker p` and `range j = ker q`; "pushout" written as its universal property (`∃!`). Injectivity of
`A' → A` is not needed and not assumed.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_346338

theorem main :
    ∀ {A' A A'' B' B B'' T : Type}
      [AddCommGroup A'] [AddCommGroup A] [AddCommGroup A''] [AddCommGroup B'] [AddCommGroup B]
      [AddCommGroup B''] [AddCommGroup T]
      (i : A' →+ A) (p : A →+ A'') (j : B' →+ B) (q : B →+ B'')
      (f : A' →+ B') (g : A →+ B) (h : A'' →+ B''),
      i.range = p.ker → Function.Surjective p →
      j.range = q.ker → Function.Injective j →
      g.comp i = j.comp f → q.comp g = h.comp p → Function.Bijective h →
      ∀ (u : B' →+ T) (v : A →+ T), u.comp f = v.comp i →
        ∃! w : B →+ T, w.comp j = u ∧ w.comp g = v := by
  sorry

end OMA.S_mo_346338
