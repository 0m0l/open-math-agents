import OMAStatements.S_mo_25242
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_25242.main) := by
  rintro ⟨r, hr, M, hM⟩
  have hM2 : (0:ℝ) < (M:ℝ) + 2 := by positivity
  let a : Fin (M+1) ↪ ℂ :=
    ⟨fun i => ((r * (i : ℕ) / ((M:ℝ) + 2) : ℝ) : ℂ), by
      intro i j hij
      have h := Complex.ofReal_injective hij
      have h'' : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := by
        have h' : r * ((i : ℕ) : ℝ) / ((M:ℝ) + 2) * ((M:ℝ) + 2) = r * ((j : ℕ) : ℝ) / ((M:ℝ) + 2) * ((M:ℝ) + 2) := by rw [h]
        rw [div_mul_cancel₀ _ hM2.ne', div_mul_cancel₀ _ hM2.ne'] at h'
        exact mul_left_cancel₀ hr.ne' h'
      exact Fin.ext (by exact_mod_cast h'')⟩
  have ha : ∀ i, ‖a i‖ < r := by
    intro i
    show ‖((r * (i : ℕ) / ((M:ℝ) + 2) : ℝ) : ℂ)‖ < r
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [div_lt_iff₀ hM2]
    have hi : ((i : ℕ) : ℝ) ≤ M := by exact_mod_cast Nat.lt_succ_iff.mp i.2
    nlinarith
  let H : ℂ × ℂ → ℂ × ℂ := fun p => (-p.1 + ∏ i, (p.1 - a i), 0)
  have hH : ∀ p, AnalyticAt ℂ H p := by
    intro p
    apply AnalyticAt.prod
    · apply AnalyticAt.add
      · exact analyticAt_fst.neg
      · apply Finset.analyticAt_fun_prod
        intro i _
        exact analyticAt_fst.sub analyticAt_const
    · exact analyticAt_const
  have hz : OMA.S_mo_25242.zeros (fun p => (p.1, 0) + H p) r = ⋃ i, OMA.S_mo_25242.slice r (a i) := by
    ext p
    simp only [OMA.S_mo_25242.zeros, OMA.S_mo_25242.slice, Set.mem_setOf_eq, Set.mem_iUnion, H,
      Prod.mk_add_mk, Prod.mk_eq_zero, add_zero, add_neg_cancel_left, and_true]
    constructor
    · rintro ⟨_, h2, h3⟩
      obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.1 h3
      exact ⟨i, sub_eq_zero.1 hi, h2⟩
    · rintro ⟨i, h1, h2⟩
      refine ⟨h1 ▸ ha i, h2, Finset.prod_eq_zero_iff.2 ⟨i, Finset.mem_univ _, sub_eq_zero.2 h1⟩⟩
  have := hM H hH (M+1) a ha hz
  omega
