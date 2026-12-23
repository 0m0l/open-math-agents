import OMAStatements.S_mo_376856
import Mathlib
open OMA.S_mo_376856

theorem OMA.solution : type_of% @OMA.S_mo_376856.main := by
  intro K _ _ p _ _
  have nc : ¬ ∃ F, S (K := K) = zeros F := by
    rintro ⟨F, hF⟩
    have ev (t : K) (f : MvPolynomial (Fin 5) K) : (MvPolynomial.eval₂ Polynomial.C ![1, 0, 1, Polynomial.X, 1] f).eval t = MvPolynomial.eval ![1, 0, 1, t, 1] f := by
      rw [MvPolynomial.polynomial_eval_eval₂]
      congr
      · ext; simp
      ext i; fin_cases i <;> simp
    have h0 : ![(1 : K), 0, 1, 0, 1] ∈ S := hF ▸ fun f hf => by
      rw [← ev, Polynomial.eq_zero_of_infinite_isRoot _ ((Set.infinite_univ.sdiff (Set.finite_singleton 0)).mono fun t ht => (ev t f).trans ((hF ▸ fun s hs => ⟨s, (1 - s) / t, 0, 1, by simpa using hs, by ext i; fin_cases i <;> simp [act, div_mul_cancel₀ _ (show t ≠ 0 by simpa using ht.2)]⟩ : ![1, 0, 1, t, 1] ∈ zeros F) f hf)), Polynomial.eval_zero]
    classical
    obtain ⟨s, -, hs⟩ := (Set.infinite_univ (α := K)).exists_notMem_finset {0, 1}
    obtain ⟨a, b, c, d, -, e⟩ := h0 s (by rintro rfl; simp at hs)
    have A := congrFun e 0
    have B := congrFun e 2
    have C := congrFun e 4
    simp [act] at A B C hs
    rw [C, A] at B
    exact hs.2 (mul_left_cancel₀ hs.1 (by simpa using B))
  exact ⟨fun h => nc ⟨_, h⟩, nc⟩
