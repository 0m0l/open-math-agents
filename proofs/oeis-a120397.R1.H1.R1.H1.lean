import OMAReductions.R_oeis_a120397_R1_H1_R1
import Mathlib

private def a120397Witnesses : List ℕ :=
  [5, 5, 11, 5, 11, 17, 5, 7, 7, 13, 5, 5, 11, 17, 5, 11, 17, 23, 5, 11, 7, 5, 11, 5, 11]

private theorem a120397_check :
    ∀ k : Fin 25,
      let a := a120397Witnesses[k.val]'(by simpa [a120397Witnesses] using k.isLt)
      a.Prime ∧ (4098 + 6 * k.val - a).Prime ∧ a ≤ 4098 + 6 * k.val := by
  intro k
  fin_cases k <;> norm_num [a120397Witnesses]

theorem OMA.solution : OMA.R_oeis_a120397_R1_H1_R1.H1 := by
  intro d hd1 hd2 h6
  obtain ⟨m, rfl⟩ := h6
  have hm_lo : 683 ≤ m := by omega
  have hm_hi : m ≤ 707 := by omega
  let k : Fin 25 := ⟨m - 683, by omega⟩
  have hk := a120397_check k
  dsimp only at hk
  have hkm : 6 * m = 4098 + 6 * k.val := by dsimp [k]; omega
  let a := a120397Witnesses[k.val]'(by simpa [a120397Witnesses] using k.isLt)
  refine ⟨a, 6 * m - a, hk.1, ?_, ?_⟩
  · simpa only [hkm] using hk.2.1
  · have hle : a ≤ 6 * m := hkm ▸ hk.2.2
    omega
