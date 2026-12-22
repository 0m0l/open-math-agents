import OMAReductions.R_OeisA212844_conjecture_R1_H2_R1_H2_R2_H2_R1
import Mathlib

/-!
# A212844 for v = 3

As noted in @RainRat's reduction, this slice admits a finite table.
The sibling reduction R1.H2.R1.H2.R1 also uses numerical witnesses.
Here we scan n in increasing order, recording the first occurrence of
each remainder 312 + 16i for i < 45. The kernel checks the resulting
indices directly against the definition of the sequence. This covers the
whole interval of odd h without a restriction on the factors of 128 - h.
-/

private def indexAt (i : Fin 45) : ℕ :=
  ([712, 414, 406, 664, 930, 495, 1484, 714, 584,
    568, 612, 536, 1000, 602, 890, 14668, 805, 676,
    3268, 738, 854, 6862, 1320, 26727, 850, 7592, 41425,
    13124, 966, 830, 1708, 1452, 1640, 1702, 4110, 3255,
    693482, 1720, 7748, 39833, 5917, 2085, 1580, 1032, 2530] : List ℕ).getD i.val 0

private theorem table_checked : ∀ i : Fin 45,
    1 ≤ indexAt i ∧ OeisA212844.a (indexAt i) = 312 + 16 * i.val := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA212844_conjecture_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro h v hv ho _ _ hlo hhi _
  subst v
  change 300 < 8 * h at hlo
  change h < 128 at hhi
  obtain ⟨k,hk⟩ := ho
  let i : Fin 45 := ⟨k - 19, by omega⟩
  have he : 2 ^ 3 * h = 312 + 16 * i.val := by
    dsimp [i]
    omega
  rw [he]
  exact ⟨indexAt i, table_checked i⟩
