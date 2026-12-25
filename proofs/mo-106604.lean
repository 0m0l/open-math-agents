import OMAStatements.S_mo_106604

open OMA.S_mo_106604

private theorem extEuler_four (e : Fin 4 → ℤ) :
    extEuler 3 e = e 0 - e 1 + e 2 - e 3 := by
  unfold extEuler
  rw [Fin.sum_univ_four]
  norm_num
  ring

theorem OMA.solution : type_of% @OMA.S_mo_106604.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intros
    unfold hrrSurf
    ring
  · intro r l homF ext1F ext2F homDD ext1DD ext2DD hr hl hF h1F hDD h1DD h2DD hEuler
    have hr0 : 0 ≤ r := by omega
    have hrl : 0 ≤ r * l := mul_nonneg hr0 hl
    rw [hF, h1F, hDD] at hEuler
    have hz : r * l = 0 := by linarith
    have hrne : r ≠ 0 := by omega
    exact ⟨by linarith, by linarith, hz, (mul_eq_zero.mp hz).resolve_left hrne⟩
  · intro n e hzero hrest
    unfold extEuler
    rw [Finset.sum_eq_single (0 : Fin (n + 1))]
    · simpa using hzero
    · intro i _ hi
      have hpos : 1 ≤ i.val := by
        by_contra hn
        apply hi
        apply Fin.ext
        change i.val = 0
        omega
      rw [hrest i hpos, mul_zero]
    · simp
  · intro e h03 h12
    refine ⟨?_, ?_⟩
    · rw [extEuler_four]
      linarith
    · rintro ⟨h0, hrest⟩
      have h3 := hrest 3 (by decide)
      omega
  · intro r l
    refine ⟨by unfold chiShift3; ring, ?_⟩
    intro e h0 h3 he
    rw [extEuler_four, h0, h3] at he
    omega
  · intro r l hr hl
    constructor
    · exact mul_pos (mul_pos (by decide) (by omega)) (by omega)
    · unfold chiShift3
      ring
