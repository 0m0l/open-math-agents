import OMAReductions.R_Erdos643_erdos_643_parts_ii_R4_H2_R1

/-!
Bridge from the natural-number 2-core bound to the asymptotic one: if for every `m ≥ 1`
eventually `m * |2-core| ≤ C(n, t - 1)`, then for `ε > 0` take `m = ⌈1/ε⌉ + 1`, so that
`|2-core| ≤ C(n, t - 1) / m ≤ ε * C(n, t - 1)` for all large `n`.
-/

namespace OMAH1Bridge

theorem real_of_nat (ε : ℝ) (hε : 0 < ε) (m a c : ℕ) (hm : 1 / ε ≤ (m : ℝ))
    (h : m * a ≤ c) : (a : ℝ) ≤ ε * (c : ℝ) := by
  have hR : (m : ℝ) * a ≤ c := by exact_mod_cast h
  have h1 : 1 ≤ ε * m := by
    rw [div_le_iff₀ hε] at hm
    linarith
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  nlinarith

end OMAH1Bridge

theorem OMA.solution : OMA.R_Erdos643_erdos_643_parts_ii_R4_H2_R1.H1 := by
  intro h t ht ε hε
  obtain ⟨N, hN⟩ := h t ht (⌈1 / ε⌉₊ + 1) (by omega)
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn H hH hfree => ?_⟩
  refine OMAH1Bridge.real_of_nat ε hε _ _ _ ?_ (hN n hn H hH hfree)
  push_cast
  linarith [Nat.le_ceil (1 / ε)]
