import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H1_R1_H2_R1

-- Step LonelyRunnerConjecture.lonely_runner_conjecture.R2.H1.R1.H2.R1.H1: hypothesis H1 of reduction LonelyRunnerConjecture.lonely_runner_conjecture.R2.H1.R1.H2.R1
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

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H1_R1_H2_R1.H1 := by
  constructor
  · intro w a q hq hmod
    refine ⟨(a : ℝ) / (q : ℝ), by positivity, fun i => ?_⟩
    exact unitAddCircle_dist_ge_of_mod a q (w i) hq (hmod i).1 (hmod i).2
  · intro w hpos hmono hdiv hlac hsum
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨i, hi8⟩ := hdiv 8 (by omega) (by omega)
      have h8le : 8 ≤ w i := Nat.le_of_dvd (hpos i) hi8
      have hile : i ≤ (6 : Fin 7) := Fin.le_last i
      exact le_trans h8le (hmono.monotone hile)
    · have hch : (Nat.choose 8 2) ^ 6 = 28 ^ 6 := by decide
      have hsub : (Finset.univ : Finset (Fin 7)).image (fun i => ({i} : Finset (Fin 7))) ⊆
          (Finset.univ : Finset (Fin 7)).powerset.erase ∅ := by
        intro S hS
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS
        exact Finset.mem_erase.mpr ⟨Finset.singleton_ne_empty i, Finset.mem_powerset.mpr (Finset.subset_univ _)⟩
      have hsum_eq : (∑ i : Fin 7, w i) =
          ∑ S ∈ (Finset.univ : Finset (Fin 7)).image (fun i => ({i} : Finset (Fin 7))), S.gcd w := by
        rw [Finset.sum_image (fun a _ b _ hab => Finset.singleton_injective hab)]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp
      rw [hsum_eq, ← hch]
      exact le_trans (Finset.sum_le_sum_of_subset hsub) hsum
    · obtain ⟨i, j, hij, hj, hlt⟩ := hlac
      exact ⟨i, j, hij, hj, by omega⟩
