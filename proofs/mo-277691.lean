import OMAStatements.S_mo_277691
import Mathlib

open OMA.S_mo_277691

theorem OMA.solution : type_of% @OMA.S_mo_277691.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: GL(2, Z) is infinite
    let f : ℤ → Matrix.GeneralLinearGroup (Fin 2) ℤ := fun m =>
      ⟨!![1, m; 0, 1], !![1, -m; 0, 1],
        by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
        by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
    have hf : Function.Injective f := by
      intro m1 m2 h
      have := congrArg (fun A : Matrix.GeneralLinearGroup (Fin 2) ℤ => A.val 0 1) h
      simpa [f] using this
    exact Infinite.of_injective f hf
  · -- Part 2: For any symmetric positive-definite H in M_n(Z), {A in GL(n,Z) | A^T H A = H} is finite
    intro n H ⟨_, hpos⟩
    cases n with
    | zero =>
      have : Subsingleton (Matrix (Fin 0) (Fin 0) ℤ) :=
        ⟨fun A B => by ext i; exact Fin.elim0 i⟩
      have : Subsingleton (Matrix.GeneralLinearGroup (Fin 0) ℤ) :=
        ⟨fun A B => Units.ext (Subsingleton.elim A.val B.val)⟩
      infer_instance
    | succ k =>
      let q : (Fin (k + 1) → ℝ) → ℝ :=
        fun v => ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), v i * (H i j : ℝ) * v j
      have hq_cont : Continuous q := by
        refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
        exact ((continuous_apply i).mul continuous_const).mul (continuous_apply j)
      have hsph_compact : IsCompact (Metric.sphere (0 : Fin (k + 1) → ℝ) 1) :=
        isCompact_sphere 0 1
      have hsph_ne : (Metric.sphere (0 : Fin (k + 1) → ℝ) 1).Nonempty := by
        refine ⟨fun _ => 1, ?_⟩
        rw [Metric.mem_sphere, dist_zero_right]
        simp [Pi.norm_def, Finset.sup_const Finset.univ_nonempty]
      obtain ⟨v0, hv0_mem, hv0_min⟩ := hsph_compact.exists_isMinOn hsph_ne hq_cont.continuousOn
      have hv0_ne : v0 ≠ 0 := by
        intro h0
        rw [h0, Metric.mem_sphere, dist_self] at hv0_mem
        norm_num at hv0_mem
      have hc_pos : 0 < q v0 := hpos v0 hv0_ne
      set c := q v0
      have hbound : ∀ v : Fin (k + 1) → ℝ, c * ‖v‖ ^ 2 ≤ q v := by
        intro v
        by_cases hv : v = 0
        · subst hv; simp [q]
        · have hn_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
          let w : Fin (k + 1) → ℝ := ‖v‖⁻¹ • v
          have hw_mem : w ∈ Metric.sphere (0 : Fin (k + 1) → ℝ) 1 := by
            rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
              inv_mul_cancel₀ (ne_of_gt hn_pos)]
          have hle : c ≤ q w := hv0_min hw_mem
          have hqw : q w = (‖v‖⁻¹) ^ 2 * q v := by
            simp only [q, w, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          rw [hqw] at hle
          have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg ‖v‖)
          have hcancel : ‖v‖ ^ 2 * ((‖v‖⁻¹) ^ 2 * q v) = q v := by
            field_simp [ne_of_gt hn_pos]
          linarith
      let B : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (k + 1) => (H j j : ℝ))
      let M : ℤ := Int.ofNat (Nat.ceil (max B 0 / c))
      have hM_bound : ∀ (A : {A : Matrix.GeneralLinearGroup (Fin (k + 1)) ℤ // A.val.transpose * H * A.val = H})
          (i j : Fin (k + 1)), A.1.val i j ∈ Finset.Icc (-M) M := by
        rintro ⟨A, hA⟩ i j
        let v : Fin (k + 1) → ℝ := fun r => (A.val r j : ℝ)
        have hqv : q v = (H j j : ℝ) := by
          have hent : (A.val.transpose * H * A.val) j j = H j j :=
            congrArg (fun X => X j j) hA
          have hcast : ((A.val.transpose * H * A.val) j j : ℝ) = (H j j : ℝ) := by
            exact_mod_cast hent
          rw [← hcast]
          simp only [Matrix.mul_apply, Matrix.transpose_apply, q, v]
          push_cast
          rw [Finset.sum_comm]
          simp_rw [Finset.sum_mul]
        have hle1 : c * ‖v‖ ^ 2 ≤ B := by
          have hB : (H j j : ℝ) ≤ B := Finset.le_sup' (fun j => (H j j : ℝ)) (Finset.mem_univ j)
          linarith [hbound v]
        have hle2 : ‖v‖ ^ 2 ≤ max B 0 / c := by
          rw [le_div_iff₀ hc_pos]
          have : B ≤ max B 0 := le_max_left _ _
          linarith
        have hent_le : |(A.val i j : ℝ)| ^ 2 ≤ max B 0 / c := by
          have hni : |(A.val i j : ℝ)| ≤ ‖v‖ := by
            have := norm_le_pi_norm v i
            simpa [v, Real.norm_eq_abs] using this
          exact (pow_le_pow_left₀ (abs_nonneg _) hni 2).trans hle2
        have hent_int_le : |A.val i j| ≤ M := by
          have hsq : |A.val i j| ≤ |A.val i j| ^ 2 := by
            have h0 : 0 ≤ |A.val i j| := abs_nonneg _
            nlinarith
          have hreal : (|A.val i j| : ℝ) ≤ (M : ℝ) := by
            calc (|A.val i j| : ℝ) ≤ ((|A.val i j| ^ 2 : ℤ) : ℝ) := by exact_mod_cast hsq
              _ = |(A.val i j : ℝ)| ^ 2 := by push_cast; rfl
              _ ≤ max B 0 / c := hent_le
              _ ≤ (Nat.ceil (max B 0 / c) : ℝ) := Nat.le_ceil _
              _ = (M : ℝ) := by simp [M]
          exact_mod_cast hreal
        rw [Finset.mem_Icc]
        exact abs_le.mp hent_int_le
      let enc : {A : Matrix.GeneralLinearGroup (Fin (k + 1)) ℤ // A.val.transpose * H * A.val = H} →
          (Fin (k + 1) → Fin (k + 1) → ↥(Finset.Icc (-M) M)) :=
        fun A i j => ⟨A.1.val i j, hM_bound A i j⟩
      have henc_inj : Function.Injective enc := by
        intro A B h
        apply Subtype.ext; apply Units.ext; ext i j
        exact congrArg Subtype.val (congrFun (congrFun h i) j)
      exact Finite.of_injective enc henc_inj
  · -- Part 3: exact order 8 for product polarization H = 1 on Z^2
    let S8 : Finset (Matrix (Fin 2) (Fin 2) ℤ) :=
      {!![1, 0; 0, 1], !![1, 0; 0, -1], !![-1, 0; 0, 1], !![-1, 0; 0, -1],
       !![0, 1; 1, 0], !![0, 1; -1, 0], !![0, -1; 1, 0], !![0, -1; -1, 0]}
    have hS8_card : S8.card = 8 := by decide
    have hmem_iff : ∀ M : Matrix (Fin 2) (Fin 2) ℤ,
        M.transpose * 1 * M = 1 ↔ M ∈ S8 := by
      intro M
      constructor
      · intro hM
        have h00 : M 0 0 ^ 2 + M 1 0 ^ 2 = 1 := by
          have := congrArg (fun X => X 0 0) hM
          simpa [Matrix.mul_apply, Fin.sum_univ_two, pow_two] using this
        have h11 : M 0 1 ^ 2 + M 1 1 ^ 2 = 1 := by
          have := congrArg (fun X => X 1 1) hM
          simpa [Matrix.mul_apply, Fin.sum_univ_two, pow_two] using this
        have h01 : M 0 0 * M 0 1 + M 1 0 * M 1 1 = 0 := by
          have := congrArg (fun X => X 0 1) hM
          simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
        have hint : ∀ a b : ℤ, a ^ 2 + b ^ 2 = 1 →
            (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1) := by
          intro a b h
          have ha1 : -1 ≤ a := by nlinarith
          have ha2 : a ≤ 1 := by nlinarith
          have hb1 : -1 ≤ b := by nlinarith
          have hb2 : b ≤ 1 := by nlinarith
          interval_cases a <;> interval_cases b <;> simp at h ⊢
        have hc1 := hint _ _ h00
        have hc2 := hint _ _ h11
        have hMeq : M = !![M 0 0, M 0 1; M 1 0, M 1 1] := by
          ext i j; fin_cases i <;> fin_cases j <;> rfl
        rw [hMeq]
        rcases hc1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        rcases hc2 with ⟨hc, hd⟩ | ⟨hc, hd⟩ | ⟨hc, hd⟩ | ⟨hc, hd⟩ <;>
        simp [ha, hb, hc, hd] at h01 ⊢ <;> simp [S8]
      · intro hM
        simp only [S8, Finset.mem_insert, Finset.mem_singleton] at hM
        rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (ext i j; fin_cases i <;> fin_cases j <;> decide)
    have hbij : Nonempty ({A : Matrix.GeneralLinearGroup (Fin 2) ℤ //
        A.val.transpose * (1 : Matrix (Fin 2) (Fin 2) ℤ) * A.val = 1} ≃ ↥S8) := by
      refine ⟨⟨fun A => ⟨A.1.val, (hmem_iff A.1.val).mp A.2⟩,
        fun M => ⟨⟨M.1, M.1.transpose,
          by have h := (hmem_iff M.1).mpr M.2
             simp only [mul_one] at h
             have hdet : M.1.det ^ 2 = 1 := by
               have := congrArg Matrix.det h
               rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← pow_two] at this
               exact this
             have hMM : M.1 * M.1.transpose = 1 := by
               have hinv : M.1.transpose * M.1 = 1 := h
               exact mul_eq_one_comm.mp hinv
             exact hMM,
          by have h := (hmem_iff M.1).mpr M.2; simpa using h⟩, (hmem_iff M.1).mpr M.2⟩,
        fun A => Subtype.ext (Units.ext rfl),
        fun M => Subtype.ext rfl⟩⟩
    obtain ⟨e⟩ := hbij
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, hS8_card]
  · -- Part 4: diag(±1, ±1) preserves every diagonal polarization
    intro ε₁ ε₂ h1 h2 d₁ d₂ D
    ext i j
    fin_cases i <;> fin_cases j <;>
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
      simp [D, Matrix.mul_apply, Matrix.diagonal_apply]
  · -- Part 5: -1 preserves every polarization H
    intro n H
    simp [Matrix.transpose_neg]
  · -- Part 6: dependence on polarization
    refine ⟨⟨by ext i j; fin_cases i <;> fin_cases j <;> decide, ?_⟩, ?_, ?_, ?_⟩
    · intro v hv
      have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra h; push Not at h
        apply hv; ext i; fin_cases i <;> [exact h.1; exact h.2]
      have hsq : ∑ i : Fin 2, ∑ j : Fin 2, v i * ((![![2, 1], ![1, 2]] : Matrix (Fin 2) (Fin 2) ℤ) i j : ℝ) * v j =
          v 0 ^ 2 + v 1 ^ 2 + (v 0 + v 1) ^ 2 := by
        simp [Fin.sum_univ_two]; ring
      rw [hsq]
      rcases hne with h0 | h1 <;> positivity
    · ext i j; fin_cases i <;> fin_cases j <;> decide
    · intro h
      let S : Matrix (Fin 2) (Fin 2) ℤ := Matrix.diagonal ![1, -1]
      let H₀ : Matrix (Fin 2) (Fin 2) ℤ := ![![2, 1], ![1, 2]]
      change S.transpose * H₀ * S = H₀ at h
      have h01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ => X 0 1) h
      have hm : S.transpose * H₀ * S = ![![2, -1], ![-1, 2]] := by
        ext i j; fin_cases i <;> fin_cases j <;> decide
      rw [hm] at h01; norm_num [H₀] at h01
    · intro h
      let U : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 1], ![0, 1]]
      change U.transpose * (1 : Matrix (Fin 2) (Fin 2) ℤ) * U = 1 at h
      have h11 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ => X 1 1) h
      have hm : U.transpose * (1 : Matrix (Fin 2) (Fin 2) ℤ) * U = ![![1, 1], ![1, 2]] := by
        ext i j; fin_cases i <;> fin_cases j <;> decide
      rw [hm] at h11; norm_num at h11
