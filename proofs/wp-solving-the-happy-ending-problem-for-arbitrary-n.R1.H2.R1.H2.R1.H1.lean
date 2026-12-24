import OMAReductions.R_wp_solving_the_happy_ending_problem_for_arbitrary_n_R1_H2_R1_H2_R1
import Mathlib

namespace PlaneOrient

open OMA.S_wp_solving_the_happy_ending_problem_for_arbitrary_n

lemma comp_eq (a b : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (i : Fin 2) :
    ((r • (b - a)) +ᵥ a) i = r * (b i - a i) + a i := by
  rw [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]

lemma on_line (a b c : EuclideanSpace ℝ (Fin 2))
    (hdet : (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0)
    (hab : a ≠ b) : ∃ r : ℝ, c = r • (b - a) +ᵥ a := by
  by_cases h0 : b 0 - a 0 = 0
  · have h1 : b 1 - a 1 ≠ 0 := by
      intro h1
      apply hab
      refine PiLp.ext ?_
      rw [Fin.forall_fin_two]
      exact ⟨by linarith, by linarith⟩
    refine ⟨(c 1 - a 1) / (b 1 - a 1), PiLp.ext ?_⟩
    have hr : (c 1 - a 1) / (b 1 - a 1) * (b 1 - a 1) = c 1 - a 1 := div_mul_cancel₀ _ h1
    have hx : (c 0 - a 0 - (c 1 - a 1) / (b 1 - a 1) * (b 0 - a 0)) * (b 1 - a 1) = 0 := by
      linear_combination -hdet - (b 0 - a 0) * hr
    have hx' := (mul_eq_zero.mp hx).resolve_right h1
    rw [Fin.forall_fin_two, comp_eq, comp_eq]
    exact ⟨by linarith, by linarith⟩
  · refine ⟨(c 0 - a 0) / (b 0 - a 0), PiLp.ext ?_⟩
    have hr : (c 0 - a 0) / (b 0 - a 0) * (b 0 - a 0) = c 0 - a 0 := div_mul_cancel₀ _ h0
    have hx : (c 1 - a 1 - (c 0 - a 0) / (b 0 - a 0) * (b 1 - a 1)) * (b 0 - a 0) = 0 := by
      linear_combination hdet - (b 1 - a 1) * hr
    have hx' := (mul_eq_zero.mp hx).resolve_right h0
    rw [Fin.forall_fin_two, comp_eq, comp_eq]
    exact ⟨by linarith, by linarith⟩

end PlaneOrient

theorem OMA.solution : OMA.R_wp_solving_the_happy_ending_problem_for_arbitrary_n_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_wp_solving_the_happy_ending_problem_for_arbitrary_n_R1_H2_R1_H2_R1.H1
  intro S hS a ha b hb c hc hab hbc hca hdet
  have hT : ({a, b, c} : Finset (EuclideanSpace ℝ (Fin 2))) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h <;> rw [h] <;> assumption
  have hcard : ({a, b, c} : Finset (EuclideanSpace ℝ (Fin 2))).card = 3 := by
    rw [Finset.card_eq_three]
    exact ⟨a, b, c, hab, hca.symm, hbc, rfl⟩
  apply hS _ hT hcard
  rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton]
  rw [collinear_iff_of_mem (p₀ := a) (Set.mem_insert a _)]
  refine ⟨b - a, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with h | h | h
  · exact ⟨0, by rw [h, zero_smul, zero_vadd]⟩
  · exact ⟨1, by rw [h, one_smul, vadd_eq_add, sub_add_cancel]⟩
  · rw [h]
    exact PlaneOrient.on_line a b c hdet hab
