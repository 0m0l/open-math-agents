import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R2_H3_R1

-- Step LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R2.H3.R1.H1: hypothesis H1 of reduction LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R2.H3.R1
-- Credit: @danwahl

open Finset

private lemma unitAddCircle_dist_ge_of_mod (a q w : ℕ) (hq : 0 < q)
    (hlo : q ≤ 8 * ((a * w) % q)) (hhi : 8 * ((a * w) % q) ≤ 7 * q) :
    dist ((((a : ℝ) / (q : ℝ)) * (w : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((7 + 1 : ℕ) : ℝ) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  set m : ℕ := (a * w) / q
  set r : ℕ := (a * w) % q
  have hdiv : q * m + r = a * w := Nat.div_add_mod (a * w) q
  have hreal : ((a : ℝ) / (q : ℝ)) * (w : ℝ) = (m : ℝ) + (r : ℝ) / (q : ℝ) := by
    field_simp [hq0]
    have hdivR : (q : ℝ) * (m : ℝ) + (r : ℝ) = (a : ℝ) * (w : ℝ) := by exact_mod_cast hdiv
    linarith
  have hloR : (q : ℝ) ≤ 8 * (r : ℝ) := by exact_mod_cast hlo
  have hhiR : 8 * (r : ℝ) ≤ 7 * (q : ℝ) := by exact_mod_cast hhi
  have hr_ge : (1 : ℝ) / 8 ≤ (r : ℝ) / (q : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hqpos]; linarith
  have hr_le : (r : ℝ) / (q : ℝ) ≤ 7 / 8 := by
    rw [div_le_div_iff₀ hqpos (by norm_num)]; linarith
  rw [ge_iff_le, dist_zero_right, UnitAddCircle.norm_eq]
  set k : ℤ := round (((a : ℝ) / (q : ℝ)) * (w : ℝ))
  rcases le_or_gt k (m : ℤ) with hk | hk
  · have hkR : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk
    have hge : (1 : ℝ) / 8 ≤ ((a : ℝ) / (q : ℝ)) * (w : ℝ) - (k : ℝ) := by linarith
    exact le_trans (by norm_num) (le_trans hge (le_abs_self _))
  · have hk1 : (m : ℤ) + 1 ≤ k := by omega
    have hkR : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk1
    have hge : (1 : ℝ) / 8 ≤ -(((a : ℝ) / (q : ℝ)) * (w : ℝ) - (k : ℝ)) := by linarith
    exact le_trans (by norm_num) (le_trans hge (neg_le_abs _))

private lemma filter_dvd_card_le (w : Fin 7 → ℕ) (p k : ℕ)
    (h : ∀ S : Finset (Fin 7), S.card = k + 1 → ¬ p ∣ S.gcd w) :
    (Finset.univ.filter fun i : Fin 7 => p ∣ w i).card ≤ k := by
  by_contra hlt
  have hge : k + 1 ≤ (Finset.univ.filter fun i : Fin 7 => p ∣ w i).card := by omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hge
  refine h S hScard (Finset.dvd_gcd fun i hi => ?_)
  exact (Finset.mem_filter.mp (hSsub hi)).2

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R2_H3_R1.H1 := by
  constructor
  · intro w a q hq hmod
    refine ⟨(a : ℝ) / (q : ℝ), by positivity, fun i => ?_⟩
    exact unitAddCircle_dist_ge_of_mod a q (w i) hq (hmod i).1 (hmod i).2
  · intro w h6 h5 h4
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine filter_dvd_card_le w 2 5 fun S hScard h2dvd => ?_
      have hcompl : Sᶜ.card = 1 := by
        have := Finset.card_compl S
        simp only [Fintype.card_fin] at this
        omega
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcompl
      have hSeq : S = Finset.univ.erase i₀ := by
        ext i
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        have : i ∈ Sᶜ ↔ i = i₀ := by rw [hi₀, Finset.mem_singleton]
        simpa [Finset.mem_compl] using this.not
      rw [hSeq, h6 i₀] at h2dvd
      omega
    · exact filter_dvd_card_le w 3 4 fun S hScard => h5 S hScard 3 (by norm_num) (by omega)
    · exact filter_dvd_card_le w 5 4 fun S hScard => h5 S hScard 5 (by norm_num) (by omega)
    · exact filter_dvd_card_le w 7 3 fun S hScard => h4 S hScard 7 (by norm_num) (by omega)
