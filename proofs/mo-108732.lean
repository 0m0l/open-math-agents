import OMAStatements.S_mo_108732
import Mathlib
/-- Eigen-splitting of an involution in char 0; signed permutation matrix squares to 1 with trace −#fixed, moved points pair up; sl_n bracket/Jordan identities via trace cyclicity; explicit witnesses. -/
theorem OMA.solution : type_of% @OMA.S_mo_108732.main := by
  open OMA.S_mo_108732 in
  refine ⟨?_, ?_, ?_⟩
  · intro K A L _ _ _ _ _ _ τ ρ hττ hτm hρ
    have two : (2 : K) ≠ 0 := two_ne_zero
    refine ⟨fun x a => ?_, ?_, fun φ => ?_⟩
    · rw [map_sub, hτm, hτm, hρ]; noncomm_ring
    · rw [isCompl_iff]
      constructor
      · rw [Submodule.disjoint_def]
        intro v h1 h2
        simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.add_apply,
          Module.End.one_apply] at h1 h2
        have h3 : (2 : K) • v = 0 := by
          rw [two_smul]
          calc v + v = (τ v + v) - (τ v - v) := by abel
            _ = 0 := by rw [h1, h2, sub_zero]
        exact (smul_eq_zero.mp h3).resolve_left two
      · rw [codisjoint_iff, eq_top_iff]
        intro v _
        refine Submodule.mem_sup.mpr ⟨(2⁻¹ : K) • (v + τ v), ?_, (2⁻¹ : K) • (v - τ v), ?_, ?_⟩
        · simp only [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, map_smul,
            map_add, hττ]
          module
        · simp only [LinearMap.mem_ker, LinearMap.add_apply, Module.End.one_apply, map_smul,
            map_sub, hττ]
          module
        · module
    · refine ⟨((2⁻¹ : K) • (φ + τ ∘ₗ φ), (2⁻¹ : K) • (φ - τ ∘ₗ φ)), ⟨fun x => ?_, fun x => ?_,
        fun x => ?_⟩, ?_⟩
      · simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply, map_smul,
          map_add, hττ]
        module
      · simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_smul,
          map_sub, hττ]
        module
      · simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply,
          LinearMap.comp_apply]
        module
      · rintro ⟨q1, q2⟩ ⟨h1, h2, h3⟩
        have h4 : ∀ x, τ (φ x) = q1 x - q2 x := by
          intro x; rw [h3, map_add, h1, h2, sub_eq_add_neg]
        refine Prod.ext ?_ ?_
        · ext x
          simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply, h4]
          rw [h3]; module
        · ext x
          simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply, h4]
          rw [h3]; module
  · intro K S _ _ _ _ σ hσ
    intro M Palt Psym nFix nMov
    have two : (2 : K) ≠ 0 := two_ne_zero
    have hMM : M * M = 1 := by
      ext i k
      simp only [M, signedPermMat, Matrix.mul_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (σ i) (fun b _ hb => by simp [hb]) (by simp)]
      simp [hσ, eq_comm]
    have hcard : nFix + nMov = Fintype.card S := by
      simp only [nFix, nMov]
      exact Finset.card_filter_add_card_filter_not _
    have heven : Even nMov := by
      let P := Function.Involutive.toPerm σ hσ
      have hP : P ^ 2 = 1 := by
        ext x; simp only [sq, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]; exact hσ x
      have hs : P.support = Finset.univ.filter fun i : S => σ i ≠ i := by
        ext x
        simp only [Equiv.Perm.mem_support, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Iff.rfl
      have := Equiv.Perm.two_dvd_card_support hP
      rw [hs] at this
      exact even_iff_two_dvd.mpr this
    obtain ⟨m, hm⟩ := heven
    have hm2 : nMov / 2 = m := by omega
    have htrM : M.trace = -(nFix : K) := by
      have hd : ∀ i, M i i = -(if σ i = i then (1 : K) else 0) := by
        intro i
        by_cases h : σ i = i
        · simp [M, signedPermMat, h]
        · simp [M, signedPermMat, h, Ne.symm h]
      simp only [Matrix.trace, Matrix.diag, hd]
      rw [Finset.sum_neg_distrib, Finset.sum_boole]
    have hn : (Fintype.card S : K) = nFix + 2 * m := by
      rw [← hcard, hm]; push_cast; ring
    have hsq : (1 - M) * (1 - M) = (2 : K) • (1 - M) := by
      simp only [sub_mul, mul_sub, hMM, Matrix.one_mul, Matrix.mul_one]
      module
    have hsq' : (1 + M) * (1 + M) = (2 : K) • (1 + M) := by
      simp only [add_mul, mul_add, hMM, Matrix.one_mul, Matrix.mul_one]
      module
    have hpm : (1 - M) * (1 + M) = 0 := by
      simp only [sub_mul, mul_add, hMM, Matrix.one_mul, Matrix.mul_one]
      abel
    have hmp : (1 + M) * (1 - M) = 0 := by
      simp only [add_mul, mul_sub, hMM, Matrix.one_mul, Matrix.mul_one]
      abel
    have hPsym0 : Psym = 0 ↔ ∀ i : S, σ i = i := by
      constructor
      · intro h i
        by_contra hi
        have := congrArg (fun N => N i i) h
        simp [Psym, M, signedPermMat, Matrix.one_apply, Ne.symm hi] at this
      · intro h
        ext i j
        simp only [Psym, M]
        by_cases hij : i = j
        · subst hij; simp [signedPermMat, h]
        · simp [signedPermMat, Matrix.one_apply, hij, h, Ne.symm hij]
    have hfix : nMov = 0 ↔ ∀ i : S, σ i = i := by
      simp only [nMov, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
        true_implies, not_not]
    refine ⟨hMM, ?_, ?_, ?_, ?_, ?_, ⟨m, hm⟩, ?_, ?_, ?_, hPsym0, ?_⟩
    · simp only [Palt, Matrix.smul_mul, Matrix.mul_smul, hsq, smul_smul]
      congr 1; field_simp
    · simp only [Psym, Matrix.smul_mul, Matrix.mul_smul, hsq', smul_smul]
      congr 1; field_simp
    · simp only [Palt, Psym, Matrix.smul_mul, Matrix.mul_smul, hpm, smul_zero]
    · simp only [Palt, Psym, Matrix.smul_mul, Matrix.mul_smul, hmp, smul_zero]
    · simp only [Palt, Psym, ← smul_add]
      rw [show (1 - M) + (1 + M) = (2 : K) • (1 : Matrix S S K) by module, smul_smul,
        inv_mul_cancel₀ two, one_smul]
    · simp only [Palt, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, htrM, hn, hm2,
        smul_eq_mul]
      push_cast
      field_simp
      ring
    · simp only [Psym, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, htrM, hn, hm2,
        smul_eq_mul]
      field_simp
      ring
    · omega
    · rw [hm2, ← hfix]; omega
  · intro K _ _ n hn
    have hn0 : (n : K) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have htr1 : (1 : Matrix (Fin n) (Fin n) K).trace = n := by simp
    refine ⟨fun X Y Z => ?_, ?_, ?_, fun h3 => ?_⟩
    · have cyc : ∀ A B C : Matrix (Fin n) (Fin n) K, (A * B * C).trace = (B * C * A).trace := by
        intro A B C; rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun hY hZ => ?_⟩
      · simp [isTraceless, slBracket, Matrix.trace_sub, Matrix.trace_mul_comm X Y]
      · simp only [isTraceless, slJordan, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul,
          htr1, Matrix.trace_mul_comm Y X, smul_eq_mul]
        field_simp; ring
      · simp only [slBracket]; abel
      · simp only [slJordan, Matrix.trace_mul_comm Y X]; rw [add_comm (Y * X)]
      · simp only [slBracket]; noncomm_ring
      · simp only [slBracket, slJordan, Matrix.trace_add, Matrix.trace_sub, sub_mul, mul_sub,
          add_mul, mul_add, ← Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, Matrix.one_mul]
        rw [cyc Z X Y, cyc X Z Y]
        simp only [smul_sub, sub_smul, smul_add, add_smul]
        abel
      · simp only [slBracket, sub_mul, mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc]
        rw [cyc Y Z X, cyc Z X Y]; ring
      · simp only [isTraceless] at hY hZ
        simp only [slJordan, sub_mul, mul_sub, add_mul, mul_add, Matrix.trace_sub,
          Matrix.trace_add, ← Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.trace_smul, Matrix.one_mul, Matrix.mul_one, hY, hZ, smul_zero, sub_zero]
        rw [cyc Y Z X, cyc Z X Y]; ring
    · obtain ⟨i0, i1, h01⟩ : ∃ a b : Fin n, a ≠ b :=
        ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
      refine ⟨Matrix.single i0 i1 1, Matrix.single i1 i0 1, ?_, ?_, ?_⟩
      · simp [isTraceless, Matrix.trace_single_eq_of_ne (h := h01)]
      · simp [isTraceless, Matrix.trace_single_eq_of_ne (h := h01.symm)]
      · intro h
        have := congrArg (fun N => N i0 i0) h
        simp [slBracket, Matrix.single_mul_single_same, Matrix.single_apply, h01, h01.symm,
          Matrix.single_mul_single_of_ne] at this
    · intro X Y hX hY
      simp only [isTraceless, Matrix.trace_fin_two] at hX hY
      rw [Matrix.eta_fin_two X, Matrix.eta_fin_two Y]
      ext i j
      have hX' : X 1 1 = -X 0 0 := by linear_combination hX
      have hY' : Y 1 1 = -Y 0 0 := by linear_combination hY
      fin_cases i <;> fin_cases j <;>
        simp [slJordan, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hX', hY'] <;>
        ring
    · obtain ⟨i0, i1, i2, h01, h02, h12⟩ : ∃ a b c : Fin n, a ≠ b ∧ a ≠ c ∧ b ≠ c :=
        ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, by simp [Fin.ext_iff],
          by simp [Fin.ext_iff], by simp [Fin.ext_iff]⟩
      refine ⟨Matrix.single i0 i0 1 - Matrix.single i1 i1 1, ?_, fun h => ?_⟩
      · simp [isTraceless, Matrix.trace_sub, Matrix.trace_single_eq_same]
      · have hXX : (Matrix.single i0 i0 (1 : K) - Matrix.single i1 i1 1) *
            (Matrix.single i0 i0 1 - Matrix.single i1 i1 1) =
            Matrix.single i0 i0 1 + Matrix.single i1 i1 1 := by
          simp [sub_mul, mul_sub, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne,
            h01, h01.symm]
        have := congrArg (fun N => N i2 i2) h
        simp only [slJordan, hXX] at this
        simp [Matrix.trace_add, Matrix.trace_single_eq_same, Matrix.single_apply, h02.symm,
          h12.symm, Matrix.one_apply, h02, h12] at this
        omega
