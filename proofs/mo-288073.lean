import OMAStatements.S_mo_288073
import Mathlib

/-!
The range of the closed immersion `z` is closed, so its complement `U` is open in `L`. Let `W`
be the preimage of `U` under the second projection of the pullback of `e` and `q`, and take
`Q = W` with the two projections restricted to `W`. A compatible pair `(a, b)` with `b` avoiding
the range of `z` gives a map to the pullback whose range lies in `W`, so it lifts uniquely
through the open immersion `W.ι`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry in
theorem OMA.solution : type_of% @OMA.S_mo_288073.main := by
  intro B L E q z _ e
  let U : L.Opens := ⟨(Set.range z)ᶜ, z.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  let W : (pullback e q).Opens := (pullback.snd e q) ⁻¹ᵁ U
  refine ⟨W.toScheme, W.ι ≫ pullback.fst e q, W.ι ≫ pullback.snd e q, ?_, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, pullback.condition]
  · intro x
    rw [Scheme.Hom.comp_apply]
    exact x.2
  · intro T a b hab hb
    have H' : Set.range (pullback.lift a b hab) ⊆ Set.range W.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨t, rfl⟩
      have := hb t
      rw [← pullback.lift_snd a b hab, Scheme.Hom.comp_apply] at this
      exact this
    refine ⟨IsOpenImmersion.lift W.ι (pullback.lift a b hab) H', ⟨?_, ?_⟩, ?_⟩
    · rw [← Category.assoc, IsOpenImmersion.lift_fac, pullback.lift_fst]
    · rw [← Category.assoc, IsOpenImmersion.lift_fac, pullback.lift_snd]
    · rintro h ⟨h1, h2⟩
      apply IsOpenImmersion.lift_uniq
      apply pullback.hom_ext
      · rw [Category.assoc, h1, pullback.lift_fst]
      · rw [Category.assoc, h2, pullback.lift_snd]
