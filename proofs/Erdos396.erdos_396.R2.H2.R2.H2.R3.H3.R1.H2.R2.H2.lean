import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R1_H2_R2

/-! Direct proof of Erdos396.erdos_396.R2.H2.R2.H2.R3.H3.R1.H2.R2.H2 (progression divisibility count).
Credit: @tsik2011-dev -/

namespace Scratch_E396WaveAR2H2

open Finset

theorem prove_h2 : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R1_H2_R2.H2 := by
  intro p M T i hp hcop hiM
  let S := (range T).filter (fun t => p ∣ M * (t + 1) - 1 - i)
  have hmaps : Set.MapsTo (fun t => t / p) (S : Set ℕ) (range (T / p + 1) : Set ℕ) := by
    intro t ht
    have htS : t ∈ S := ht
    have htT : t < T := mem_range.mp (mem_filter.mp htS).1
    have hle : t / p ≤ T / p := Nat.div_le_div_right (le_of_lt htT)
    have hlt : t / p < T / p + 1 := Nat.lt_succ_of_le hle
    exact mem_coe.mpr (mem_range.mpr hlt)
  have hstep : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≤ t₂ → t₁ / p = t₂ / p → t₁ = t₂ := by
    intro t₁ ht₁ t₂ ht₂ hle hqeq
    obtain ⟨a, ha⟩ := (mem_filter.mp ht₁).2
    obtain ⟨b, hb⟩ := (mem_filter.mp ht₂).2
    have hM1 : i + 1 ≤ M * (t₁ + 1) := by
      have : M * 1 ≤ M * (t₁ + 1) := Nat.mul_le_mul_left M (by omega)
      omega
    have hM12 : M * (t₁ + 1) ≤ M * (t₂ + 1) := Nat.mul_le_mul_left M (by omega)
    have hsub_M : (M * (t₂ + 1) - 1 - i) - (M * (t₁ + 1) - 1 - i) = M * (t₂ - t₁) := by
      have hsub_t : (t₂ + 1) - (t₁ + 1) = t₂ - t₁ := by omega
      have hdist : M * (t₂ + 1) - M * (t₁ + 1) = M * (t₂ - t₁) := by
        rw [← Nat.mul_sub_left_distrib, hsub_t]
      have hlin : (M * (t₂ + 1) - 1 - i) - (M * (t₁ + 1) - 1 - i) =
          M * (t₂ + 1) - M * (t₁ + 1) := by
        have h1 : i + 1 ≤ M * (t₁ + 1) := hM1
        have h2 : M * (t₁ + 1) ≤ M * (t₂ + 1) := hM12
        generalize M * (t₁ + 1) = B at h1 h2 ⊢
        generalize M * (t₂ + 1) = A at h2 ⊢
        omega
      exact hlin.trans hdist
    have hp_dvd_Mdiff : p ∣ M * (t₂ - t₁) := by
      refine ⟨b - a, ?_⟩
      rw [← hsub_M, ha, hb, ← Nat.mul_sub_left_distrib]
    have hp_dvd_diff : p ∣ t₂ - t₁ := hcop.dvd_of_dvd_mul_left hp_dvd_Mdiff
    obtain ⟨c, hc⟩ := hp_dvd_diff
    have hdiv1 := Nat.div_add_mod t₁ p
    have hdiv2 := Nat.div_add_mod t₂ p
    have hmod2 : t₂ % p < p := Nat.mod_lt t₂ hp.pos
    have hdiff_lt : t₂ - t₁ < p := by
      rw [hqeq] at hdiv1
      omega
    rcases c with _ | c'
    · omega
    · have hge : p * 1 ≤ p * (c' + 1) := Nat.mul_le_mul_left p (by omega)
      omega
  have hinj : Set.InjOn (fun t => t / p) (S : Set ℕ) := by
    intro t₁ ht₁ t₂ ht₂ hqeq
    rcases le_total t₁ t₂ with hle | hle
    · exact hstep t₁ ht₁ t₂ ht₂ hle hqeq
    · exact (hstep t₂ ht₂ t₁ ht₁ hle hqeq.symm).symm
  have hcard := Finset.card_le_card_of_injOn (fun t => t / p) hmaps hinj
  simpa [S] using hcard

end Scratch_E396WaveAR2H2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R1_H2_R2.H2 :=
  Scratch_E396WaveAR2H2.prove_h2
