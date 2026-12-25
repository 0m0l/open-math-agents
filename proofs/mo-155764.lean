import OMAStatements.S_mo_155764

open OMA.S_mo_155764

private theorem degree_length_le_excess (d : List ℕ)
    (hd : ∀ x ∈ d, 2 ≤ x) : d.length ≤ excessDeg d := by
  induction d with
  | nil => simp [excessDeg]
  | cons x xs ih =>
    have hx := hd x (by simp)
    have ht := ih (fun y hy => hd y (by simp [hy]))
    simp only [excessDeg, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

theorem OMA.solution : type_of% @OMA.S_mo_155764.main := by
  have pair_criterion (n : ℕ) : isHodgeLevelZeroCI n [2, 2] ↔ 2 ≤ n ∧ Even n := by
    change (2 ≤ n ∧ (n - 1) / 2 * 2 ≤ n - 2) ↔ 2 ≤ n ∧ Even n
    constructor
    · rintro ⟨hn, h⟩
      exact ⟨hn, n / 2, by omega⟩
    · rintro ⟨hn, k, hk⟩
      constructor <;> omega
  refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro N hN ⟨k, hk⟩
    exact ⟨k - 1, by omega⟩
  · rintro n _ ⟨k, hk⟩
    exact ⟨k, by omega⟩
  · norm_num [ciCurveGenus]
  · norm_num [canonicalDeg]
  · simp [pair_criterion]
  · intro n _ hn
    constructor
    · norm_num [canonicalDeg]
      omega
    · exact fun h => hn ((pair_criterion n).mp h).2
  · intro n d hn hd hdeg
    constructor
    · intro h
      have hm : 2 ≤ maxDeg d := by
        cases d with
        | nil => exact (hd rfl).elim
        | cons x xs =>
          have hx := hdeg x (by simp)
          exact hx.trans (le_max_left _ _)
      obtain ⟨he, hb⟩ := h
      have hb' := (Nat.mul_le_mul_left ((n - 1) / 2) hm).trans hb
      have he' : excessDeg d ≤ 2 := by omega
      have hl := (degree_length_le_excess d hdeg).trans he'
      cases d with
      | nil => exact (hd rfl).elim
      | cons x xs =>
        have hx := hdeg x (by simp)
        cases xs with
        | nil =>
          have hxe : x - 1 ≤ 2 := by simpa [excessDeg] using he'
          have hcases : x = 2 ∨ x = 3 := by omega
          rcases hcases with rfl | rfl
          · exact Or.inl rfl
          · right
            left
            refine ⟨rfl, ?_⟩
            norm_num [excessDeg, maxDeg] at he hb
            omega
        | cons y ys =>
          have hy := hdeg y (by simp)
          cases ys with
          | nil =>
            have hexy : x - 1 + (y - 1) ≤ 2 := by
              simpa [excessDeg] using he'
            have hxx : x = 2 := by omega
            have hyy : y = 2 := by omega
            subst x
            subst y
            exact Or.inr (Or.inr ⟨rfl, ((pair_criterion n).mp ⟨he, hb⟩).2⟩)
          | cons z zs =>
            simp only [List.length_cons] at hl
            omega
    · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, k, hk⟩)
      · norm_num [isHodgeLevelZeroCI, excessDeg, maxDeg]
        constructor <;> omega
      · norm_num [isHodgeLevelZeroCI, excessDeg, maxDeg]
      · exact (pair_criterion n).mpr ⟨by omega, k, hk⟩
  · intro A B C _ _ _ e hc ha
    letI : AddGroup.FG A := ha
    let f : A →+ C := (AddMonoidHom.snd B C).comp e.toAddMonoidHom
    have hf : Function.Surjective f := by
      intro c
      refine ⟨e.symm (0, c), ?_⟩
      simp [f]
    apply hc
    exact AddGroup.fg_of_surjective hf
