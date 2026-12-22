import OMAReductions.R_wp_is_every_finitely_presented_periodic_group_finite_R1_H2_R1

namespace PeriodicFinite

open Subgroup

/-- Schreier applies at every step because each successive index is finite. -/
lemma derived_index {G : Type*} [Group G] [Group.FG G] (ht : IsMulTorsion G)
    (n : ℕ) : (derivedSeries G n).FiniteIndex := by
  induction n with
  | zero => rw [derivedSeries_zero]; infer_instance
  | succ n ih =>
    let H := derivedSeries G n
    have hs : Function.Surjective (Abelianization.of : H →* Abelianization H) :=
      QuotientGroup.mk_surjective
    have : Group.FG (Abelianization H) := Group.fg_of_surjective hs
    have hf : Finite (Abelianization H) :=
      CommGroup.finite_of_fg_isMulTorsion _ ((ht.subgroup H).of_surjective hs)
    have hc : (commutator H).FiniteIndex := finiteIndex_iff_finite_quotient.mpr hf
    rw [derivedSeries_succ, ← map_subtype_commutator, finiteIndex_iff, index_map_subtype]
    exact mul_ne_zero hc.index_ne_zero ih.index_ne_zero

end PeriodicFinite

theorem OMA.solution :
    OMA.R_wp_is_every_finitely_presented_periodic_group_finite_R1_H2_R1.H1 := by
  rintro G _ hfg ht ⟨N, hN, hs⟩
  refine (N.finite_iff_finite_and_finiteIndex).mpr ⟨?_, hN⟩
  obtain ⟨n, hn⟩ := hs.solvable
  have hi := PeriodicFinite.derived_index (ht.subgroup N) n
  rw [hn] at hi
  exact (Subgroup.finite_iff_finite_and_finiteIndex (⊥ : Subgroup N)).mpr ⟨inferInstance, hi⟩
