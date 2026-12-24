import OMAStatements.S_mo_381266
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_381266.main := by
  intro n hn B
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨a, ha1, ha⟩ : ∃ a : ℝ, 1 ≤ a ∧ 2 * |B| + 2 ≤ a := ⟨2 * |B| + 2, by linarith [abs_nonneg B], le_rfl⟩
  have hapos : 0 < a := by linarith
  have hsq : 2 * |B| + 2 ≤ a ^ 2 := by nlinarith
  have hB : B < a ^ 2 / 2 := by linarith [le_abs_self B]
  refine ⟨a, hapos, a ^ 2 / 2, 0, a ^ 2, ?_, ?_, ?_, by linarith, by linarith⟩
  · constructor
    · have hsc : StrongConvexOn Set.univ 1 (fun x : ℝ => x ^ 2 / 2) := by
        refine ⟨convex_univ, ?_⟩
        intro x _ y _ p q hp hq hpq
        simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]
        have : q = 1 - p := by linarith
        subst this
        nlinarith [sq_nonneg (x - y)]
      refine ⟨_, _, hsc, hsc, ?_, ?_⟩
      · intro x y; nlinarith [sq_nonneg (x - y)]
      · ring
    · rintro v ⟨f, g, -, -, h, rfl⟩
      have h1 := h 0 0
      have h2 := h a a
      linarith
  · constructor
    · refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, ?_, ?_, ?_, ?_⟩
      · intro i j; simp
      · intro i j; simp
      · intro i j; simp
      · simp
    · rintro v ⟨f, g, df, dg, h, -, -, rfl⟩
      have : 0 ≤ (∑ i, f i) + ∑ i, g i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_nonneg (fun i _ => by simpa using h i i)
      positivity
  · constructor
    · refine ⟨fun _ => a ^ 2, fun _ => 0, fun _ => 0, fun _ => 0, ?_, ?_, ?_, ?_⟩
      · intro i j; simp [sq]
      · intro i j; simp
      · intro i j; simp
      · simp; field_simp
    · rintro v ⟨f, g, df, dg, h, -, -, rfl⟩
      have : (n : ℝ) * a ^ 2 ≤ (∑ i, f i) + ∑ i, g i := by
        rw [← Finset.sum_add_distrib]
        have := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (by simpa [sq] using h i i : a ^ 2 ≤ f i + g i))
        simpa using this
      rw [le_div_iff₀ hn']
      linarith

