import OMAStatements.S_mo_215162
import Mathlib

namespace OMA.P_mo_215162
open OMA.S_mo_215162

theorem part1 {X T : Type} [TopologicalSpace X] (D : Operations X T) {n : ℕ} (s : Fin n → T)
    (hc : ∀ i, IsCompact (D.supp (s i))) (hF : Full D s) : IsCompact (Set.univ : Set X) := by
  have hK : IsCompact (⋃ i, D.supp (s i)) := isCompact_iUnion hc
  have hP : ∀ E, D.supp E ⊆ ⋃ i, D.supp (s i) := by
    apply hF (fun E => D.supp E ⊆ ⋃ i, D.supp (s i))
    · intro i; exact Set.subset_iUnion (fun i => D.supp (s i)) i
    · intro E i h; exact (D.shiftSupp E i).trans h
    · intro E F hr h; exact (D.retractSupp E F hr).trans h
    · intro A B C ht hA hC; exact (D.triangleSupp A B C ht).trans (Set.union_subset hA hC)
  apply hK.of_isClosed_subset isClosed_univ
  intro x _
  obtain ⟨E, hE⟩ := D.point x
  exact hP E hE

theorem fd_all {X T : Type} [TopologicalSpace X] (D : Operations X T) {n : ℕ} (s : Fin n → T)
    (H : ExtData D) (hF : Full D s) (E : T) (hb : ∀ i, FiniteDimensional ℂ (H.H (s i) E)) :
    ∀ A, FiniteDimensional ℂ (H.H A E) := by
  apply hF (fun A => FiniteDimensional ℂ (H.H A E))
  · exact hb
  · intro A i h
    obtain ⟨e⟩ := H.shift A E i
    exact LinearEquiv.finiteDimensional e.symm
  · intro A B hr h
    obtain ⟨f, hf⟩ := H.retract A B E hr
    exact FiniteDimensional.of_injective f hf
  · intro A B C ht hA hC
    obtain ⟨f, g, hfg⟩ := H.triangle A B C E ht
    have hex : Function.Exact f g.rangeRestrict := by
      intro y
      rw [← hfg y, Subtype.ext_iff]
      rfl
    exact Module.Finite.of_exact hex g.surjective_rangeRestrict

end OMA.P_mo_215162

/-- Supports of all generators lie in the union of the s i; by induction each s k has compact support, else the curve operator u on the finite-dimensional H(C, s k) has a non-eigenvalue a, killing H(Z a, s k), contradicting overlap. -/
theorem OMA.solution : type_of% @OMA.S_mo_215162.main := by
  intro X T _ D n s
  refine ⟨fun hc hF => OMA.P_mo_215162.part1 D s hc hF, ?_⟩
  intro H hself hsub hF
  have hcomp : ∀ k, IsCompact (D.supp (s k)) := by
    intro k
    induction k using WellFoundedLT.induction with
    | _ k ih =>
    by_contra hnc
    obtain ⟨Cc, Z, p, hCsub, hZ, hu⟩ := H.curve (s k) hnc
    have hb : ∀ i, FiniteDimensional ℂ (H.H (s i) (s k)) := by
      intro i
      rcases lt_trichotomy i k with hik | rfl | hik
      · exact H.proper _ _ (ih i hik)
      · obtain ⟨e⟩ := hself i
        exact LinearEquiv.finiteDimensional e.symm
      · have := hsub k i hik
        have : Finite (H.H (s i) (s k)) := Finite.of_subsingleton
        exact Module.Finite.of_finite
    have hfd := OMA.P_mo_215162.fd_all D s H hF (s k) hb Cc
    obtain ⟨u, hu'⟩ := hu (s k)
    obtain ⟨a, ha⟩ := (Module.End.finite_hasEigenvalue u).infinite_compl.nonempty
    have hinj : Function.Injective (u - a • (1 : Module.End ℂ (H.H Cc (s k)))) := by
      rw [← LinearMap.ker_eq_bot]
      have : ¬ u.HasEigenvalue a := ha
      rw [Module.End.hasEigenvalue_iff, not_not, Module.End.eigenspace_def] at this
      exact this
    have hsurj : Function.Surjective (u - a • (1 : Module.End ℂ (H.H Cc (s k)))) := LinearMap.injective_iff_surjective.mp hinj
    obtain ⟨g, h, e1, e2, e3⟩ := hu' a
    have hW : ∀ w : H.H (Z a) (s k), w = 0 := by
      intro w
      have hw1 : (u - a • 1) (h w) = 0 := (e3 (h w)).mpr ⟨w, rfl⟩
      have hw2 : h w = 0 := hinj (by rw [hw1, map_zero])
      obtain ⟨v, rfl⟩ := (e2 w).mp hw2
      exact (e1 v).mpr (hsurj v)
    have hnt := H.overlap (Z a) (s k) (p a) (hZ a).2.2 (hZ a).2.1 (hCsub (hZ a).1)
    obtain ⟨x, y, hxy⟩ := hnt.exists_pair_ne
    exact hxy ((hW x).trans (hW y).symm)
  exact ⟨hcomp, OMA.P_mo_215162.part1 D s hcomp hF⟩
