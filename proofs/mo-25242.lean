import OMAStatements.S_mo_25242
import Mathlib
open OMA.S_mo_25242 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_25242.main) := by
  intro ⟨r, hr, M, h⟩
  let a : Fin (M+1) ↪ ℂ := ⟨fun i => ((r * ((i:ℕ)+1) / (M+2) : ℝ) : ℂ), by
    intro i j hij
    have h0 := Complex.ofReal_injective hij
    have h2 : (0:ℝ) < M+2 := by positivity
    field_simp at h0
    have : ((i:ℕ):ℝ) = (j:ℕ) := by
      linarith
    exact Fin.ext (by exact_mod_cast this)⟩
  have ha : ∀ i, ‖a i‖ < r := by
    intro i
    show ‖((r * ((i:ℕ)+1) / (M+2) : ℝ) : ℂ)‖ < r
    rw [Complex.norm_real, Real.norm_eq_abs]
    have : (i:ℕ) < M+1 := i.2
    have h1 : ((i:ℕ):ℝ) + 1 ≤ M+1 := by exact_mod_cast this
    rw [abs_of_nonneg (by positivity), div_lt_iff₀ (by positivity)]
    nlinarith
  have := h (fun p => (∏ i, (p.1 - a i) - p.1, 0)) (by
    intro p
    have h1 : AnalyticAt ℂ (fun q : ℂ × ℂ => q.1) p := analyticAt_fst
    have h2 : AnalyticAt ℂ (fun q : ℂ × ℂ => ∏ i : Fin (M+1), (q.1 - a i)) p :=
      Finset.analyticAt_fun_prod _ (fun i _ => h1.sub analyticAt_const)
    exact AnalyticAt.prod (h2.sub h1) analyticAt_const) (M+1) a ha (by
    ext p
    simp [zeros, slice, Prod.ext_iff, Finset.prod_eq_zero_iff, sub_eq_zero, eq_comm]
    constructor
    · rintro ⟨-, h2, h3⟩
      refine ⟨?_, h2⟩
      rw [eq_comm, Finset.prod_eq_zero_iff] at h3
      obtain ⟨i, -, hi⟩ := h3
      exact ⟨i, sub_eq_zero.mp hi⟩
    · rintro ⟨⟨i, hi⟩, h2⟩
      refine ⟨hi ▸ ha i, h2, ?_⟩
      rw [eq_comm, Finset.prod_eq_zero_iff]
      exact ⟨i, Finset.mem_univ _, sub_eq_zero.mpr hi⟩)
  omega
