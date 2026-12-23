import OMAStatements.S_mo_475192
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

-- Problem: Finite-dimensional commutative k-algebras are Artinian, Noetherian, 0-dim (MathOverflow 475192)
-- Upstream: statements/mo-475192.lean (declaration OMA.S_mo_475192.main)
-- Credit: @yhay81

open OMA.S_mo_475192 in
theorem OMA.solution : type_of% @OMA.S_mo_475192.main := by
  intro k A _ _ _ _
  have : IsArtinian k A := inferInstance
  have : IsNoetherian k A := inferInstance
  let emb : Submodule A A ↪o Submodule k A :=
    { toFun := Submodule.restrictScalars k
      inj' := fun I J h => by
        ext x
        have := congrArg (fun S : Submodule k A => x ∈ S) h
        simpa using this
      map_rel_iff' := by
        intro I J
        constructor
        · intro h x hx; exact h hx
        · intro h x hx; exact h hx }
  have hArt : IsArtinianRing A :=
    ⟨RelHomClass.wellFounded emb.ltEmbedding.toRelHom
      (wellFounded_lt (α := Submodule k A))⟩
  have hNoeth : IsNoetherianRing A := by
    refine ⟨fun I => ?_⟩
    obtain ⟨S, hS⟩ := IsNoetherian.noetherian (I.restrictScalars k)
    refine ⟨S, le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le]
      intro x hx
      have : x ∈ Submodule.span k (S : Set A) := Submodule.subset_span hx
      rw [hS] at this
      exact this
    · intro x hx
      have hxk : x ∈ Submodule.span k (S : Set A) := by rw [hS]; exact hx
      exact Submodule.span_subset_span k A (S : Set A) hxk
  refine ⟨hArt, hNoeth, fun P hP => ?_⟩
  have : P.IsPrime := hP
  have : Module.Finite k (A ⧸ P) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ k P).toLinearMap Ideal.Quotient.mk_surjective
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  refine ⟨exists_pair_ne (A ⧸ P), mul_comm, fun {a} ha => ?_⟩
  have hinj : Function.Injective (LinearMap.mulLeft k a) := by
    intro x y hxy
    have hsub : a * (x - y) = 0 := by
      rw [mul_sub, sub_eq_zero]
      exact hxy
    rcases mul_eq_zero.1 hsub with ha0 | hxy0
    · exact (ha ha0).elim
    · exact sub_eq_zero.1 hxy0
  have hsurj : Function.Surjective (LinearMap.mulLeft k a) :=
    LinearMap.injective_iff_surjective.1 hinj
  obtain ⟨b, hb⟩ := hsurj 1
  exact ⟨b, hb⟩
