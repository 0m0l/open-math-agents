import OMAStatements.S_mo_288073
import Mathlib

open CategoryTheory AlgebraicGeometry Limits

theorem OMA.solution : type_of% @OMA.S_mo_288073.main := by
  intro B L E q z hz e
  let U : L.Opens := ⟨(Set.range z)ᶜ, z.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hU : ∀ x, x ∈ Set.range U.ι ↔ x ∉ Set.range z := by
    intro x
    rw [Scheme.Opens.range_ι]
    rfl
  refine ⟨pullback e (U.ι ≫ q), pullback.fst e (U.ι ≫ q), pullback.snd e (U.ι ≫ q) ≫ U.ι,
    ?_, ?_, ?_⟩
  · rw [pullback.condition, Category.assoc]
  · intro x
    rw [← hU, Scheme.Hom.comp_apply]
    exact ⟨_, rfl⟩
  · intro T a b hab hb
    have hr : Set.range b ⊆ Set.range U.ι := by
      rintro _ ⟨x, rfl⟩
      exact (hU _).2 (hb x)
    let b' := IsOpenImmersion.lift U.ι b hr
    have hb' : b' ≫ U.ι = b := IsOpenImmersion.lift_fac U.ι b hr
    refine ⟨pullback.lift a b' (by rw [hab, ← hb', Category.assoc]), ⟨pullback.lift_fst _ _ _, ?_⟩, ?_⟩
    · rw [← Category.assoc, pullback.lift_snd, hb']
    · rintro h' ⟨h1, h2⟩
      apply pullback.hom_ext
      · rw [h1, pullback.lift_fst]
      · rw [pullback.lift_snd]
        apply (cancel_mono U.ι).mp
        rw [Category.assoc, h2, hb']
