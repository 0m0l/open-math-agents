import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H2_R2_H1_R1
import Mathlib.Data.Fintype.EquivFin

/-! Fix the distinguished vertex 0. First replace coverage of disjoint edge
pairs by a bound on intersections of rows. Then index each nine-row block
separately, so the remaining search chooses eleven local factorizations. -/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H2_R2_H1_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ (mate : Fin 99 → Fin 12) (R : Fin 99 → Finset (Finset (Fin 12))),
    (∀ t, mate t ≠ 0) →
    (∀ t e, e ∈ R t → e.card = 2 ∧ 0 ∉ e ∧ mate t ∉ e) →
    (∀ t i, i ≠ 0 → i ≠ mate t → ∃! e, e ∈ R t ∧ i ∈ e) →
    (∀ j, j ≠ 0 → ∀ e : Finset (Fin 12), e.card = 2 → 0 ∉ e → j ∉ e →
      ∃! t, mate t = j ∧ e ∈ R t) →
    (∀ j, j ≠ 0 → (univ.filter fun t => mate t = j).card = 9) →
    ((∀ e f : Finset (Fin 12), e.card = 2 → f.card = 2 → 0 ∉ e → 0 ∉ f → Disjoint e f →
      ∃! t, e ∈ R t ∧ f ∈ R t) ↔
      ∀ t u, mate t ≠ mate u → (R t ∩ R u).card ≤ 1)

def H2 : Prop :=
  ¬ ∃ B : Fin 11 → Fin 9 → Finset (Finset (Fin 12)),
    (∀ j r e, e ∈ B j r → e.card = 2 ∧ 0 ∉ e ∧ j.succ ∉ e) ∧
    (∀ j r i, i ≠ 0 → i ≠ j.succ → ∃! e, e ∈ B j r ∧ i ∈ e) ∧
    (∀ j (e : Finset (Fin 12)), e.card = 2 → 0 ∉ e → j.succ ∉ e →
      ∃! r, e ∈ B j r) ∧
    (∀ j k, j ≠ k → ∀ r s, (B j r ∩ B k s).card ≤ 1)

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H2_R2_H1_R1.H2 := by
  classical
  rintro criterion exclude ⟨mate,R,⟨nonzero,edges,matching,cover,pairs⟩,nine⟩
  have bound := (criterion mate R nonzero edges matching cover nine).mp pairs
  let fiber (j : Fin 11) := univ.filter fun t => mate t = j.succ
  let index (j : Fin 11) : Fin 9 ≃ ↥(fiber j) :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_coe]
      exact nine j.succ (Fin.succ_ne_zero j))).symm
  let row (j : Fin 11) (r : Fin 9) : Fin 99 := (index j r).val
  have label (j : Fin 11) (r : Fin 9) : mate (row j r) = j.succ :=
    (mem_filter.mp (index j r).property).2
  apply exclude
  refine ⟨fun j r => R (row j r), ?_, ?_, ?_, ?_⟩
  · intro j r e he
    simpa only [← label j r] using edges (row j r) e he
  · intro j r i hi hj
    exact matching _ i hi (by rwa [label])
  · intro j e ec he0 hej
    obtain ⟨t, ⟨ht,he⟩, only⟩ := cover j.succ (Fin.succ_ne_zero j) e ec he0 hej
    let b : ↥(fiber j) := ⟨t, mem_filter.mpr ⟨mem_univ _, ht⟩⟩
    refine ⟨(index j).symm b, ?_, ?_⟩
    · simpa [row,b] using he
    · intro s hs
      apply (index j).injective
      rw [Equiv.apply_symm_apply]
      exact Subtype.ext (only (row j s) ⟨label j s,hs⟩)
  · intro j k hjk r s
    apply bound
    rw [label,label]
    exact fun eq => hjk (Fin.succ_inj.mp eq)

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H2_R2_H1_R1_H2_R1
