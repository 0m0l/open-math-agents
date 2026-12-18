import OMAStatements.S_mo_154179
import Mathlib

-- Problem: mo-154179
-- Upstream: https://mathoverflow.net/questions/154179
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_154179.main := by
  intro k A _ _ _ n x hx hne V graph ideal
  have hg : ∀ a : V, ∀ p, MvPolynomial.aeval (R := k) (graph a) (MvPolynomial.rename some p)
      = MvPolynomial.aeval x p := by
    intro a p
    rw [MvPolynomial.aeval_rename]; rfl
  have hrange : ∀ a : V, Submodule.span k (Set.range (graph a)) = V := by
    intro a
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      cases i with
      | none => exact a.2
      | some i => exact Submodule.subset_span ⟨i, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨some i, rfl⟩
  have hinj : Function.Injective ideal := by
    intro a b hab
    obtain ⟨q, hq⟩ := hx (a : A)
    have h1 : (MvPolynomial.X none - MvPolynomial.rename some q :
        MvPolynomial (Option (Fin (n + 1))) k) ∈ ideal a := by
      show _ ∈ RingHom.ker _
      rw [RingHom.mem_ker]
      simp only [map_sub, MvPolynomial.aeval_X]
      erw [hg a q, hq]; simp [graph]
    rw [hab] at h1
    change _ ∈ RingHom.ker _ at h1
    rw [RingHom.mem_ker] at h1
    simp only [map_sub, MvPolynomial.aeval_X] at h1
    erw [hg b q, hq] at h1
    apply Subtype.ext
    simp only [graph, Option.elim] at h1
    exact (sub_eq_zero.mp h1).symm
  refine ⟨fun a => ⟨?_, fun d => ⟨by rw [hrange a], by rw [hrange a]⟩⟩, hinj, ?_⟩
  · intro y
    obtain ⟨p, rfl⟩ := hx y
    exact ⟨MvPolynomial.rename some p, hg a p⟩
  · intro hk S hS
    apply le_antisymm
    · calc Cardinal.mk S ≤ Cardinal.mk (Ideal (MvPolynomial (Option (Fin (n + 1))) k)) :=
            Cardinal.mk_set_le S
        _ ≤ Cardinal.mk (Finset (MvPolynomial (Option (Fin (n + 1))) k)) := by
          refine Cardinal.mk_le_of_surjective
            (f := fun s : Finset (MvPolynomial (Option (Fin (n + 1))) k) =>
              Ideal.span (s : Set (MvPolynomial (Option (Fin (n + 1))) k))) ?_
          intro I
          obtain ⟨s, hs⟩ := (IsNoetherian.noetherian I)
          exact ⟨s, hs⟩
        _ ≤ Cardinal.mk k := by
          rw [Cardinal.mk_finset_of_infinite, MvPolynomial.cardinalMk_eq_max]
          simp
          have h2 : ((n + 2 : ℕ) : Cardinal) ≤ Cardinal.mk k :=
            (Cardinal.natCast_lt_aleph0 (n := n + 2)).le.trans (Cardinal.aleph0_le_mk k)
          exact_mod_cast h2
    · obtain ⟨j, hj⟩ := hne
      have hxj : x j ∈ V := Submodule.subset_span ⟨j, rfl⟩
      calc Cardinal.mk k ≤ Cardinal.mk V := by
            apply Cardinal.mk_le_of_injective (f := fun c : k => c • (⟨x j, hxj⟩ : V))
            intro c d hcd
            have := congrArg Subtype.val hcd
            simp only [SetLike.val_smul] at this
            exact smul_left_injective k hj this
        _ ≤ Cardinal.mk S := by
          calc Cardinal.mk V = Cardinal.mk (Set.range ideal) :=
                (Cardinal.mk_range_eq ideal hinj).symm
            _ ≤ Cardinal.mk S := Cardinal.mk_le_mk_of_subset hS
