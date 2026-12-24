import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Disjoint shifted triples

For each point of `T`, the shifted triple consisting of the point and its translates by
`s` and `2s` lies in `B`. The exclusion hypothesis says that the three shifted copies of
`T` are pairwise disjoint, so their total cardinality is `3 * T.card`.
-/

open Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro T B s _hs hmem hfree
  let T1 : Finset ℕ := T.image (fun x => x + s)
  let T2 : Finset ℕ := T.image (fun x => x + 2 * s)
  have hinj1 : Function.Injective (fun x : ℕ => x + s) := by
    intro x y hxy
    exact Nat.add_right_cancel hxy
  have hinj2 : Function.Injective (fun x : ℕ => x + 2 * s) := by
    intro x y hxy
    exact Nat.add_right_cancel hxy
  have hcard1 : T1.card = T.card := Finset.card_image_of_injective T hinj1
  have hcard2 : T2.card = T.card := Finset.card_image_of_injective T hinj2
  have hd01 : Disjoint T T1 := by
    rw [Finset.disjoint_left]
    intro z hz0 hz1
    rcases Finset.mem_image.mp hz1 with ⟨x, hx, hzx⟩
    subst z
    exact (hfree x hx).1 hz0
  have hd02 : Disjoint T T2 := by
    rw [Finset.disjoint_left]
    intro z hz0 hz2
    rcases Finset.mem_image.mp hz2 with ⟨x, hx, hzx⟩
    subst z
    exact (hfree x hx).2 hz0
  have hd12 : Disjoint T1 T2 := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases Finset.mem_image.mp hz1 with ⟨x, hx, hzx⟩
    rcases Finset.mem_image.mp hz2 with ⟨y, hy, hzy⟩
    have hxy : x = y + s := by omega
    have hymem : y + s ∈ T := by
      simpa [hxy] using hx
    exact (hfree y hy).1 hymem
  have hd012 : Disjoint (T ∪ T1) T2 :=
    Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
  have hsub : T ∪ T1 ∪ T2 ⊆ B := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz01 | hz2
    · rcases Finset.mem_union.mp hz01 with hz0 | hz1
      · exact (hmem z hz0).1
      · rcases Finset.mem_image.mp hz1 with ⟨x, hx, hzx⟩
        subst z
        exact (hmem x hx).2.1
    · rcases Finset.mem_image.mp hz2 with ⟨x, hx, hzx⟩
      subst z
      exact (hmem x hx).2.2
  have hcardU : (T ∪ T1 ∪ T2).card = 3 * T.card := by
    rw [Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01,
      hcard1, hcard2]
    omega
  calc
    3 * T.card = (T ∪ T1 ∪ T2).card := hcardU.symm
    _ ≤ B.card := Finset.card_le_card hsub
