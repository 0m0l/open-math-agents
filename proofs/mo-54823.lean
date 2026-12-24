import OMAStatements.S_mo_54823
import Mathlib

namespace OMA_H_S
open OMA.S_mo_54823 Matrix

theorem keyA {k : Type} [Field k] [CharZero k] (a b c d : k) (B₁ B₂ C₁ C₂ : Matrix (Fin 2) (Fin 2) k) :
    traceless2 ((a • B₁ + b • adj2 C₁) * (c • adj2 B₂ + d • C₂) + (a • B₂ + b • adj2 C₂) * (c • adj2 B₁ + d • C₁))
      = (a * d - b * c) • traceless2 (B₁ * C₂ + B₂ * C₁) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [traceless2, adj2, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem keyD {k : Type} [Field k] [CharZero k] (a b c d : k) (B₁ B₂ C₁ C₂ : Matrix (Fin 2) (Fin 2) k) :
    traceless2 ((c • adj2 B₁ + d • C₁) * (a • B₂ + b • adj2 C₂) + (c • adj2 B₂ + d • C₂) * (a • B₁ + b • adj2 C₁))
      = (a * d - b * c) • traceless2 (C₁ * B₂ + C₂ * B₁) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [traceless2, adj2, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

end OMA_H_S

open OMA.S_mo_54823 Matrix in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_54823.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k _ _
    have tr : ∀ M : Matrix (Fin 2) (Fin 2) k, M.trace = 0 → M 1 1 = -M 0 0 := by
      intro M h
      rw [Matrix.trace_fin_two] at h
      exact eq_neg_of_add_eq_zero_right h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y _ _
      constructor <;>
      · simp [superBr, traceless2, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
        ring
    iterate 3
      · intro x y
        simp only [superBr, evenPart, oddPart, traceless2, adj2, Prod.ext_iff, Prod.fst_neg, Prod.snd_neg, ← Matrix.ext_iff, Fin.forall_fin_two]
        simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
        try (repeat' constructor)
        all_goals ring
    iterate 4
      · intro x y z hx hy hz
        have h1 := tr _ hx.1
        have h2 := tr _ hx.2
        have h3 := tr _ hy.1
        have h4 := tr _ hy.2
        have h5 := tr _ hz.1
        have h6 := tr _ hz.2
        simp only [superBr, evenPart, oddPart, traceless2, adj2, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero, ← Matrix.ext_iff, Fin.forall_fin_two]
        simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, h1, h2, h3, h4, h5, h6]
        try (repeat' constructor)
        all_goals ring
    · intro c p q y
      simp only [superBr, traceless2, adj2, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, ← Matrix.ext_iff, Fin.forall_fin_two]
      simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    · refine ⟨((0,0), (1,0), (0,0,0)), ((0,0), (0,1), (0,0,0)), by simp [InExtPSL22], by simp [InExtPSL22], ?_⟩
      simp [superBr, adj2, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    · refine ⟨((0,0), (!![1,0;0,0],0), (0,0,0)), ((0,0), (!![0,0;0,1],0), (0,0,0)), by simp [InExtPSL22], by simp [InExtPSL22], ?_⟩
      simp [superBr, adj2, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    · refine ⟨((0,0), (0,!![1,0;0,0]), (0,0,0)), ((0,0), (0,!![0,0;0,1]), (0,0,0)), by simp [InExtPSL22], by simp [InExtPSL22], ?_⟩
      simp [superBr, adj2, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  · intro k _ _ g h hg hh
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x
      simp [outerAut]
    · intro x
      simp only [outerAut, adj2, Prod.ext_iff, ← Matrix.ext_iff, Fin.forall_fin_two]
      simp [Matrix.mul_apply, Fin.sum_univ_two]
      try (repeat' constructor)
      all_goals ring
    · intro x hx
      exact hx
    · intro x y hx hy
      have tr : ∀ M : Matrix (Fin 2) (Fin 2) k, M.trace = 0 → M 1 1 = -M 0 0 := by
        intro M h
        rw [Matrix.trace_fin_two] at h
        exact eq_neg_of_add_eq_zero_right h
      have h1 := tr _ hx.1
      have h2 := tr _ hx.2
      have h3 := tr _ hy.1
      have h4 := tr _ hy.2
      rw [Matrix.det_fin_two] at hg
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (Prod.ext ?_ ?_)))
      · simp only [outerAut, superBr]
        rw [OMA_H_S.keyA, hg, one_smul]
      · simp only [outerAut, superBr]
        rw [OMA_H_S.keyD, hg, one_smul]
      all_goals
        simp only [outerAut, superBr, adj2, ← Matrix.ext_iff, Fin.forall_fin_two]
        simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, h1, h2, h3, h4]
        try (repeat' constructor)
        all_goals ring
    · intro z
      obtain ⟨c, p, q⟩ := z
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [outerAut, centralMat, adj2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · intro c p
    by_cases hp : p = 0
    · subst hp
      have hr : Real.sqrt (c ^ 2 + ‖(0:ℂ)‖ ^ 2) = |c| := by
        simp [Real.sqrt_sq_eq_abs]
      rw [hr]
      rcases le_total 0 c with h | h
      · refine ⟨1, by simp, by simp, ?_⟩
        simp [outerAut, abs_of_nonneg h]
      · refine ⟨!![0,1;-1,0], by simp [Matrix.det_fin_two], ?_, ?_⟩
        · ext i j
          fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
        · simp [outerAut, abs_of_nonpos h]
    · set r := Real.sqrt (c ^ 2 + ‖p‖ ^ 2) with hr
      have hr2 : r ^ 2 = c ^ 2 + ‖p‖ ^ 2 := Real.sq_sqrt (by positivity)
      have hn : 0 < ‖p‖ := norm_pos_iff.mpr hp
      set N := Real.sqrt ((c + r) ^ 2 + ‖p‖ ^ 2) with hN
      have hN2 : N ^ 2 = (c + r) ^ 2 + ‖p‖ ^ 2 := Real.sq_sqrt (by positivity)
      have hN0 : N ≠ 0 := by
        have : 0 < N := Real.sqrt_pos.mpr (by positivity)
        exact this.ne'
      have hNc : (N:ℂ) ≠ 0 := by exact_mod_cast hN0
      have hpp : p * starRingEnd ℂ p = ((‖p‖:ℝ):ℂ) ^ 2 := Complex.mul_conj' p
      have h2 : (r:ℂ) ^ 2 = (c:ℂ) ^ 2 + p * starRingEnd ℂ p := by
        rw [hpp]; exact_mod_cast hr2
      have h3 : (N:ℂ) ^ 2 = ((c:ℂ) + r) ^ 2 + p * starRingEnd ℂ p := by
        rw [hpp]; exact_mod_cast hN2
      set a : ℂ := ((c:ℂ) + r) / N with ha
      set b : ℂ := -p / N with hb
      have hca : starRingEnd ℂ a = a := by
        simp [ha, map_div₀, Complex.conj_ofReal]
      have hcb : starRingEnd ℂ b = -starRingEnd ℂ p / N := by
        simp [hb, map_div₀, Complex.conj_ofReal]
      have hdet : a * a + b * starRingEnd ℂ b = 1 := by
        rw [hcb, ha, hb]
        field_simp
        linear_combination -h3
      refine ⟨!![a, b; -starRingEnd ℂ b, a], ?_, ?_, ?_⟩
      · rw [Matrix.det_fin_two_of]
        linear_combination hdet
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hca]
        · linear_combination hdet
        · ring
        · ring
        · linear_combination hdet
      · simp only [outerAut, Prod.ext_iff]
        simp
        rw [hcb, ha, hb]
        refine ⟨?_, ?_, ?_⟩
        · field_simp
          rw [h3]
          linear_combination (-((c:ℂ) + r)) * h2
        · field_simp
          linear_combination p * h2
        · field_simp
          linear_combination (-(starRingEnd ℂ p)) * h2
  · intro k _ _ _ c p q hne
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (c ^ 2 - p * q) (n := 2) (by norm_num)
    have hs0 : s ≠ 0 := by
      intro h
      apply hne
      rw [← hs, h]
      ring
    have h2 : (2:k) ≠ 0 := two_ne_zero
    by_cases hp : p = 0
    · by_cases hq : q = 0
      · refine ⟨1, c, by simp, by simp [hp, hq], ?_⟩
        simp [outerAut, hp, hq]
      · obtain ⟨y1, hy1⟩ : ∃ y, y = (-c + s) / q := ⟨_, rfl⟩
        obtain ⟨y2, hy2⟩ : ∃ y, y = (-c - s) / q := ⟨_, rfl⟩
        obtain ⟨m, hm⟩ : ∃ m, m = -q / (2 * s) := ⟨_, rfl⟩
        refine ⟨!![1, y1; m, m * y2], s, ?_, hs, ?_⟩
        · rw [Matrix.det_fin_two_of, hy1, hy2, hm]
          field_simp
          ring
        · simp only [outerAut, Prod.ext_iff]
          simp [hp]
          rw [hp] at hs
          rw [hy1, hy2, hm]
          refine ⟨?_, ?_, ?_⟩
          · field_simp
            linear_combination (-1 : k) * hs
          · field_simp
            linear_combination hs
          · field_simp
            linear_combination q * hs
    · obtain ⟨x1, hx1⟩ : ∃ y, y = (-c + s) / p := ⟨_, rfl⟩
      obtain ⟨x2, hx2⟩ : ∃ y, y = (-c - s) / p := ⟨_, rfl⟩
      obtain ⟨m, hm⟩ : ∃ m, m = p / (2 * s) := ⟨_, rfl⟩
      refine ⟨!![x1, 1; m * x2, m], -s, ?_, by rw [neg_sq]; exact hs, ?_⟩
      · rw [Matrix.det_fin_two_of, hx1, hx2, hm]
        field_simp
        ring
      · simp only [outerAut, Prod.ext_iff]
        simp
        rw [hx1, hx2, hm]
        refine ⟨?_, ?_, ?_⟩
        · field_simp
          linear_combination hs
        · field_simp
          linear_combination hs
        · field_simp
          linear_combination p * hs
  · intro n k _ _ hn ω _ hinv
    have key : ∀ i l a b : Fin n, ω (Matrix.single i l 1) (Matrix.single a b 1) = 0 := by
      intro i l a b
      obtain ⟨j, hji, hja⟩ : ∃ j : Fin n, j ≠ i ∧ j ≠ a := by
        have : ({i, a} : Finset (Fin n))ᶜ.Nonempty := by
          rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]
          have := Finset.card_le_two (a := i) (b := a)
          omega
        obtain ⟨j, hj⟩ := this
        simp at hj
        exact ⟨j, hj.1, hj.2⟩
      have h := hinv (Matrix.single i j 1) (Matrix.single j l 1) (Matrix.single a b 1)
        (Matrix.trace_single_eq_of_ne i j 1 hji.symm)
      rw [Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ hja] at h
      simpa using h
    refine (Matrix.stdBasis k (Fin n) (Fin n)).ext fun x => ?_
    refine (Matrix.stdBasis k (Fin n) (Fin n)).ext fun y => ?_
    obtain ⟨i, l⟩ := x
    obtain ⟨a, b⟩ := y
    rw [Matrix.stdBasis_eq_single, Matrix.stdBasis_eq_single]
    simpa using key i l a b
