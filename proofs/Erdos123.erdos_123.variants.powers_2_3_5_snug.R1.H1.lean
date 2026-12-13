import OMAReductions.R_Erdos123_erdos_123_variants_powers_2_3_5_snug_R1
import Mathlib

open scoped Pointwise

theorem OMA.solution : OMA.R_Erdos123_erdos_123_variants_powers_2_3_5_snug_R1.H1 := by
  intro hyp ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := hyp (m + 1) (by omega)
  refine Filter.eventually_atTop.2 ⟨N + 1, fun n hn => ?_⟩
  obtain ⟨A, hA5, hAk, rfl⟩ := hN n (by omega)
  have hne : A.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h => by simp [h] at hn
  refine ⟨A, fun x hx => ?_, ⟨hne, fun a ha => ?_⟩, rfl⟩
  · obtain ⟨a, b, c, rfl⟩ := hA5 x hx
    exact Set.mul_mem_mul (Set.mul_mem_mul ⟨a, rfl⟩ ⟨b, rfl⟩) ⟨c, rfl⟩
  have h1 := hAk _ (A.min'_mem hne) a ha
  obtain ⟨p, q, r, h⟩ := hA5 _ (A.min'_mem hne)
  have : (0 : ℝ) < A.min' hne := by rw [h]; positivity
  have : (m + 1 : ℝ) * a < (m + 1 + 1) * A.min' hne := by exact_mod_cast h1
  rw [div_lt_iff₀ (by positivity)] at hm
  nlinarith
