import OMAReductions.R_OeisA2_density_one_R1_H1_R1
import Mathlib

namespace OMAH_A2

lemma num_eq (P : ℕ → Prop) [DecidablePred P] (b : ℕ) :
    (({n : ℕ | P n} : Set ℕ) ∩ Set.univ ∩ Set.Iio b).ncard = ((Finset.range b).filter P).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext n
  simp [and_comm]

lemma den_eq (b : ℕ) : ((Set.univ : Set ℕ) ∩ Set.Iio b).ncard = b := by
  simp

end OMAH_A2

theorem OMA.solution : OMA.R_OeisA2_density_one_R1_H1_R1.H1 := by
  unfold OMA.R_OeisA2_density_one_R1_H1_R1.H1
  intro h ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hk0 : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hk1 : 1 ≤ k := by exact_mod_cast hk0
  have hkε : 1 < (k : ℝ) * ε := by
    rw [div_lt_iff₀ hε] at hk; linarith
  obtain ⟨B, hB⟩ := h k hk1
  rw [Filter.eventually_atTop]
  refine ⟨max B 1, fun b hb => ?_⟩
  have hb1 : 1 ≤ b := le_trans (le_max_right _ _) hb
  have hc := hB b (le_trans (le_max_left _ _) hb)
  rw [Set.partialDensity, OMAH_A2.num_eq, OMAH_A2.den_eq]
  set c := ((Finset.range b).filter (fun n => OeisA2.a n = 1)).card
  have hcR : (2 * k * c : ℝ) ≤ (k + 2) * b := by exact_mod_cast hc
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right hkε.le (by linarith : (0:ℝ) ≤ b)]
