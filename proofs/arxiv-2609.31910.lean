import OMAStatements.S_arxiv_2609_31910
import Mathlib

namespace OMA.P_arxiv_2609_31910

open Polynomial

theorem val_eval {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation F Γ) (f : F) (hf : 1 < v f) (G : F[X])
    (hc : ∀ i, v (G.coeff i) ≤ 1) (hl : v G.leadingCoeff = 1) :
    v (G.eval f) = v f ^ G.natDegree := by
  have key : v (G.coeff G.natDegree * f ^ G.natDegree) = v f ^ G.natDegree := by
    rw [map_mul, map_pow, ← Polynomial.leadingCoeff, hl, one_mul]
  rw [eval_eq_sum_range, ← key]
  apply Valuation.map_sum_eq_of_lt _ (by simp)
  intro i hi
  simp only [Finset.mem_sdiff, Finset.mem_range, Nat.lt_add_one_iff, Finset.mem_singleton,
    ← lt_iff_le_and_ne] at hi
  rw [key, map_mul, map_pow]
  calc v (G.coeff i) * v f ^ i ≤ 1 * v f ^ i := mul_le_mul_left (hc i) _
    _ = v f ^ i := one_mul _
    _ < v f ^ G.natDegree := pow_lt_pow_right₀ hf hi

theorem solution_main : type_of% @OMA.S_arxiv_2609_31910.main := by
  intro F Γ _ _ v f hf
  refine ⟨?_, ?_⟩
  · intro G H hG hH hGl hHl
    have hf0 : v f ≠ 0 := ne_of_gt (lt_trans zero_lt_one hf)
    rw [map_div₀, val_eval v f hf G hG hGl, val_eval v f hf H hH hHl, zpow_sub₀ hf0,
      zpow_natCast, zpow_natCast]
  · intro k _ G hG hmem
    obtain ⟨c, hc⟩ : ∃ c : k, (c : F) = G.aeval f := ⟨⟨_, hmem⟩, rfl⟩
    set p : k[X] := G - Polynomial.C c with hp
    have hdeg : p.natDegree = G.natDegree := by
      rw [hp, natDegree_sub_C]
    have hp0 : p ≠ 0 := by
      intro h
      rw [h, natDegree_zero] at hdeg
      omega
    have h1 := Polynomial.valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X
      (v := v) f hf hp0
    have h2 : p.aeval f = 0 := by
      rw [hp, map_sub, aeval_C, ← hc]
      exact sub_self _
    rw [h2, map_zero] at h1
    have : v f ^ p.natDegree ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hf))
    exact this h1.symm

end OMA.P_arxiv_2609_31910

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31910.main :=
  OMA.P_arxiv_2609_31910.solution_main
