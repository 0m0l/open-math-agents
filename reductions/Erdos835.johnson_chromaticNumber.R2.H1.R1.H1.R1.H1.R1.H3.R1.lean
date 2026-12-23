-- Credit: @MBimrose
import OMAReductions.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1_H1_R1
import Mathlib.Data.Fintype.Card

/-!
# Reduction of the S(4,5,17) obstruction to a fixed-block obstruction

The target is the non-existence of a Steiner system `S(4,5,17)`.
`H1` is the same obstruction with the block `{0,1,2,3,4}` prescribed; it is
the fixed-base form used by finite refutation checkers.  `H2` records that
any 5-subset of `Fin 17` can be sent to this prescribed block by a
permutation.  The main proof transports both the block sizes and the unique
4-set covering property across such a permutation.
-/

open Finset

namespace OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1_H1_R1_H3_R1

/-- Fixed-block special case: no `S(4,5,17)` contains `{0,1,2,3,4}`. -/
def H1 : Prop :=
  ¬ ∃ S : Finset (Finset (Fin 17)),
    (∀ B ∈ S, B.card = 5) ∧
    (∀ T : Finset (Fin 17), T.card = 4 → ∃! B ∈ S, T ⊆ B) ∧
    ({0, 1, 2, 3, 4} : Finset (Fin 17)) ∈ S

/-- A relabelling step: every 5-subset can be moved to `{0,1,2,3,4}`. -/
def H2 : Prop :=
  ∀ B : Finset (Fin 17), B.card = 5 →
    ∃ e : Equiv.Perm (Fin 17),
      B.map e.toEmbedding = ({0, 1, 2, 3, 4} : Finset (Fin 17))

/-- Transporting a design by a permutation preserves the design axioms. -/
private lemma mapped_design (e : Equiv.Perm (Fin 17))
    (S : Finset (Finset (Fin 17)))
    (hcard : ∀ B ∈ S, B.card = 5)
    (hcover : ∀ T : Finset (Fin 17), T.card = 4 → ∃! B ∈ S, T ⊆ B) :
    (∀ B' ∈ S.image (fun B => B.map e.toEmbedding), B'.card = 5) ∧
    (∀ T : Finset (Fin 17), T.card = 4 →
      ∃! B' ∈ S.image (fun B => B.map e.toEmbedding), T ⊆ B') := by
  constructor
  · intro B' hB'
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hB'
    rw [Finset.card_map]
    exact hcard B hB
  · intro T hT
    have hTcard : (T.map e.symm.toEmbedding).card = 4 := by
      rw [Finset.card_map]
      exact hT
    obtain ⟨B, ⟨hBmem, hBsub⟩, huniq⟩ := hcover (T.map e.symm.toEmbedding) hTcard
    refine ⟨B.map e.toEmbedding, ⟨Finset.mem_image.2 ⟨B, hBmem, rfl⟩, ?_⟩, ?_⟩
    · intro x hx
      refine Finset.mem_map.2 ⟨e.symm x, ?_, by simp⟩
      exact hBsub (Finset.mem_map.2 ⟨x, hx, by simp⟩)
    · rintro B' ⟨hB'mem, hB'sub⟩
      obtain ⟨C, hCmem, hCe⟩ := Finset.mem_image.1 hB'mem
      have hCB : C = B := by
        refine huniq C ⟨hCmem, ?_⟩
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
        have hx' : x ∈ B' := hB'sub hx
        rw [← hCe] at hx'
        obtain ⟨c, hc, hce⟩ := Finset.mem_map.1 hx'
        have hc' : c = e.symm x := by
          rw [← hce]
          simp
        rw [hc'] at hc
        exact hc
      rw [← hCe, hCB]

theorem main : H1 → H2 → OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2
  rintro ⟨S, hcard, hcover⟩
  have hnon : S.Nonempty := by
    have h4 : ({0, 1, 2, 3} : Finset (Fin 17)).card = 4 := by decide
    obtain ⟨B, ⟨hB, -⟩, -⟩ := hcover {0, 1, 2, 3} h4
    exact ⟨B, hB⟩
  obtain ⟨B, hBmem⟩ := hnon
  have hB5 : B.card = 5 := hcard B hBmem
  obtain ⟨e, he⟩ := h2 B hB5
  let S' := S.image (fun C => C.map e.toEmbedding)
  have hS' := mapped_design e S hcard hcover
  have hfixed : ({0, 1, 2, 3, 4} : Finset (Fin 17)) ∈ S' := by
    refine Finset.mem_image.2 ⟨B, hBmem, ?_⟩
    exact he
  exact h1 ⟨S', hS'.1, hS'.2, hfixed⟩

end OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1_H1_R1_H3_R1
