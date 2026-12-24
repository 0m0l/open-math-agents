import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy


theorem OMA.solution : OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  intro G H _ _ f hs hk ht
  let : Group.FG f.ker := (Group.fg_iff_subgroup_fg f.ker).mpr hk
  let N := (powMonoidHom (α := f.ker) 2).range
  let : N.FiniteIndex := Subgroup.finiteIndex_range_powMonoidHom_of_fg _ (by decide)
  let : Finite (f.ker ⧸ N) := Subgroup.finiteIndex_iff_finite_quotient.mp inferInstance
  let rep (q : f.ker ⧸ N) := (QuotientGroup.mk'_surjective N q).choose
  have hrep (q : f.ker ⧸ N) : QuotientGroup.mk' N (rep q) = q :=
    (QuotientGroup.mk'_surjective N q).choose_spec
  have hfiber (c : G) : {g : G | g ^ 2 = c}.Finite := by
    by_cases he : ∃ a : G, a ^ 2 = c
    · obtain ⟨a, ha⟩ := he
      apply (ht.image (fun t => t * a)).subset
      intro b hb
      change b ^ 2 = c at hb
      refine ⟨b / a, ?_, div_mul_cancel _ _⟩
      · change (b / a) ^ 2 = 1
        rw [div_pow, hb, ← ha, div_self']
    · exact Set.finite_empty.subset (fun b hb => (he ⟨b, hb⟩).elim)
  let S := ⋃ q : f.ker ⧸ N, {g : G | g ^ 2 = (rep q : G)}
  have hS : S.Finite := Set.finite_iUnion (fun q => hfiber (rep q))
  apply (hS.image f).subset
  intro h hh
  change h ^ 2 = 1 at hh
  obtain ⟨a, rfl⟩ := hs h
  let u : f.ker := ⟨a ^ 2, by rw [MonoidHom.mem_ker, map_pow, hh]⟩
  let q := QuotientGroup.mk' N u
  have hrange : u / rep q ∈ N := QuotientGroup.eq_iff_div_mem.mp (hrep q).symm
  obtain ⟨v, hv⟩ := hrange
  have hv' : (v : G) ^ 2 = a ^ 2 / (rep q : G) := congrArg Subtype.val hv
  refine ⟨a / (v : G), Set.mem_iUnion.mpr ⟨q, ?_⟩, ?_⟩
  · change (a / (v : G)) ^ 2 = (rep q : G)
    rw [div_pow, hv', div_div_cancel]
  · rw [map_div, MonoidHom.mem_ker.mp v.property, div_one]
