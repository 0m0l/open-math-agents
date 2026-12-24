import OMAStatements.S_mo_322291

open OMA.S_mo_322291

theorem OMA.solution : type_of% @OMA.S_mo_322291.main := by
  have det (k : ℤ) : (hirzMat k).det = -1 := by
    simp [hirzMat, Matrix.det_fin_two]
  have evenForm (k : ℤ) : (∀ v : Fin 2 → ℤ, 2 ∣ hirzForm k v) ↔ 2 ∣ k := by
    constructor
    · intro h
      have hh := h ![0, 1]
      simp [hirzForm] at hh
      omega
    · rintro ⟨a, rfl⟩ v
      refine ⟨v 0 * v 1 - a * v 1 ^ 2, ?_⟩
      unfold hirzForm
      ring
  have notCong (k : ℤ) (hk : 2 ∣ k) : ¬ IntCongruent (hirzMat 1) (hirzMat k) := by
    rintro ⟨P, hd, hP⟩
    have diagonal (i : Fin 2) : 2 ∣ P 1 i := by
      have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M i i) hP
      have hf : 2 ∣ hirzForm 1 (fun j => P j i) := by
        have hs : ((P.transpose * hirzMat 1 * P) i i) =
            hirzForm 1 (fun j => P j i) := by
          simp [Matrix.mul_apply, Fin.sum_univ_two, hirzMat, hirzForm]
          ring
        change (P.transpose * hirzMat 1 * P) i i = hirzMat k i i at he
        rw [← hs, he]
        fin_cases i
        · simp [hirzMat]
        · simpa [hirzMat] using hk
      simp only [hirzForm, one_mul] at hf
      by_contra hn
      have hr : P 1 i % 2 = 1 := by omega
      have hh : (P 1 i ^ 2) % 2 = 1 := by
        rw [pow_two, Int.mul_emod, hr]
        decide
      obtain ⟨w, hw⟩ := hf
      have hsq : 2 ∣ P 1 i ^ 2 :=
        ⟨P 0 i * P 1 i - w, by linear_combination -hw⟩
      rw [Int.dvd_iff_emod_eq_zero, hh] at hsq
      contradiction
    obtain ⟨a, ha⟩ := diagonal 0
    obtain ⟨b, hb⟩ := diagonal 1
    rw [Matrix.det_fin_two, ha, hb] at hd
    have he : P 0 0 * (2 * b) - P 0 1 * (2 * a) =
        2 * (P 0 0 * b - P 0 1 * a) := by ring
    rw [he] at hd
    omega
  refine ⟨?_, fun k => ⟨det k, evenForm k⟩, ?_, ?_, ?_⟩
  · intro k
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      first
      | simp [Matrix.det_fin_two, hirzRay]
      | funext i
        fin_cases i <;> simp [hirzRay] <;> ring
  · refine ⟨?_, ?_, notCong 0 (by decide), notCong 2 (by decide)⟩
    · refine ⟨Matrix.of ![![1, 0], ![1, -1]], Or.inr (by decide), ?_⟩
      decide
    · refine ⟨Matrix.of ![![1, 1], ![0, 1]], Or.inl (by decide), ?_⟩
      decide
  · refine ⟨?_, ?_, by intros; ring, ?_⟩
    · intro v h
      have he := (evenForm 2).2 (by decide) v
      omega
    · ext v
      simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro h
        have hp : v 1 * (v 0 - v 1) = -1 := by
          have hh : hirzForm 2 v = 2 * (v 1 * (v 0 - v 1)) := by
            unfold hirzForm
            ring
          omega
        have hle : v 1 ≤ 1 := by
          by_contra! h
          by_cases hb : 0 ≤ v 0 - v 1
          · nlinarith [mul_nonneg (show 0 ≤ v 1 by omega) hb]
          · have hb' : 0 ≤ -(v 0 - v 1) - 1 := by omega
            nlinarith [mul_nonneg (show 0 ≤ v 1 - 2 by omega) hb']
        have hge : -1 ≤ v 1 := by
          by_contra! h
          by_cases hb : v 0 - v 1 ≤ 0
          · nlinarith [mul_nonneg (show 0 ≤ -v 1 by omega)
              (show 0 ≤ -(v 0 - v 1) by omega)]
          · nlinarith [mul_nonneg (show 0 ≤ -v 1 - 2 by omega)
              (show 0 ≤ v 0 - v 1 - 1 by omega)]
        interval_cases hv : v 1
        · right
          funext i
          fin_cases i <;> simp [hv] <;> omega
        · norm_num at hp
        · left
          funext i
          fin_cases i <;> simp [hv] <;> omega
      · rintro (rfl | rfl) <;> decide
    · intro x y z h
      have sq (a : ℂ) : ∃ b : ℂ, b ^ 2 = a := by
        exact IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < (2 : ℕ))
      by_cases hx : x = 0
      · subst x
        have hy : y = 0 := by
          simp only [zero_mul] at h
          exact sq_eq_zero_iff.mp (by simpa using h.symm)
        obtain ⟨t, ht⟩ := sq z
        exact ⟨0, t, by simp, by simp [hy], ht⟩
      · obtain ⟨s, hs⟩ := sq x
        have hn : s ≠ 0 := by
          intro he
          simp [he] at hs
          exact hx hs.symm
        refine ⟨s, y / s, hs, ?_, ?_⟩
        · field_simp
        · rw [div_pow, hs]
          exact (div_eq_iff hx).2 (by simpa [mul_comm] using h.symm)
  · exact ⟨fun a b z hz => (zpow_add₀ hz a b).symm, by decide, by decide⟩
