import OMAStatements.S_mo_215162

open OMA.S_mo_215162

namespace OMA.P_mo_215162

theorem compact_of_full {X T : Type} [TopologicalSpace X] (D : Operations X T)
    {n : ℕ} (s : Fin n → T) (hc : ∀ i, IsCompact (D.supp (s i)))
    (hf : Full D s) : IsCompact (Set.univ : Set X) := by
  let U : Set X := ⋃ i, D.supp (s i)
  have hs : ∀ E, D.supp E ⊆ U := by
    apply hf (fun E => D.supp E ⊆ U)
    · intro i
      exact Set.subset_iUnion (fun j => D.supp (s j)) i
    · intro E i hE
      exact (D.shiftSupp E i).trans hE
    · intro E F hEF hF
      exact (D.retractSupp E F hEF).trans hF
    · intro A B C hABC hA hC
      exact (D.triangleSupp A B C hABC).trans (Set.union_subset hA hC)
  have hU : U = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨E, hx⟩ := D.point x
    exact hs E hx
  rw [← hU]
  exact isCompact_iUnion hc

theorem finite_ext_of_full {X T : Type} [TopologicalSpace X] {D : Operations X T}
    (H : ExtData D) {n : ℕ} {s : Fin n → T} (hf : Full D s) (E : T)
    (hfin : ∀ i, FiniteDimensional ℂ (H.H (s i) E)) :
    ∀ A, FiniteDimensional ℂ (H.H A E) := by
  apply hf (fun A => FiniteDimensional ℂ (H.H A E)) hfin
  · intro A i hA
    obtain ⟨e⟩ := H.shift A E i
    exact FiniteDimensional.of_injective e.toLinearMap e.injective
  · intro A B hAB hB
    obtain ⟨f, hf⟩ := H.retract A B E hAB
    exact FiniteDimensional.of_injective f hf
  · intro A B C hABC hA hC
    obtain ⟨f, g, hex⟩ := H.triangle A B C E hABC
    constructor
    apply Submodule.fg_of_fg_map_of_fg_inf_ker g
    · rw [Submodule.map_top]
      exact IsNoetherian.noetherian (LinearMap.range g)
    · rw [top_inf_eq, hex.linearMap_ker_eq]
      exact Submodule.fg_range f

theorem compact_of_finite_ext {X T : Type} [TopologicalSpace X] {D : Operations X T}
    (H : ExtData D) (E : T) (hfin : ∀ A, FiniteDimensional ℂ (H.H A E)) :
    IsCompact (D.supp E) := by
  classical
  by_contra hc
  obtain ⟨C, Z, p, hC, hp, hseq⟩ := H.curve E hc
  obtain ⟨u, hu⟩ := hseq E
  letI := hfin C
  obtain ⟨a, ha⟩ := u.finite_spectrum.exists_notMem
  have ha' : IsUnit (algebraMap ℂ (Module.End ℂ (H.H C E)) a - u) :=
    not_not.mp (mt spectrum.mem_iff.mpr ha)
  let f : Module.End ℂ (H.H C E) := u - a • 1
  have hf : IsUnit f := by
    change IsUnit (u - algebraMap ℂ (Module.End ℂ (H.H C E)) a)
    rwa [IsUnit.sub_iff]
  have hinj : Function.Injective f :=
    LinearMap.ker_eq_bot.mp ((LinearMap.isUnit_iff_ker_eq_bot f).mp hf)
  have hsurj : Function.Surjective f :=
    LinearMap.range_eq_top.mp ((LinearMap.isUnit_iff_range_eq_top f).mp hf)
  obtain ⟨g, h, hfg, hgh, hhf⟩ := hu a
  haveI := H.overlap (Z a) E (p a) (hp a).2.2 (hp a).2.1 (hC (hp a).1)
  obtain ⟨w, hw⟩ := exists_ne (0 : H.H (Z a) E)
  have hz : h w = 0 := hinj (by
    rw [map_zero]
    exact (hhf (h w)).2 ⟨w, rfl⟩)
  obtain ⟨v, rfl⟩ := (hgh w).1 hz
  obtain ⟨b, hb⟩ := hsurj v
  exact hw ((hfg v).2 ⟨b, hb⟩)

end OMA.P_mo_215162

theorem OMA.solution : type_of% @OMA.S_mo_215162.main := by
  intro X T _ D n s
  refine ⟨OMA.P_mo_215162.compact_of_full D s, ?_⟩
  intro H hdiag hlater hfull
  have hc : ∀ i, IsCompact (D.supp (s i)) := by
    intro i
    induction i using Fin.strong_induction_on with
    | _ i ih =>
      apply OMA.P_mo_215162.compact_of_finite_ext H
      apply OMA.P_mo_215162.finite_ext_of_full H hfull
      intro j
      rcases lt_trichotomy j i with hj | rfl | hj
      · exact H.proper (s j) (s i) (ih j hj)
      · obtain ⟨e⟩ := hdiag j
        exact FiniteDimensional.of_injective e.toLinearMap e.injective
      · exact FiniteDimensional.of_injective (0 : H.H (s j) (s i) →ₗ[ℂ] ℂ)
          (fun _ _ _ => (hlater i j hj).elim _ _)
  exact ⟨hc, OMA.P_mo_215162.compact_of_full D s hc hfull⟩
