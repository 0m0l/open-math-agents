import OMAStatements.S_arxiv_2101_06705
import Mathlib

open OMA.S_arxiv_2101_06705

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_06705.main := by
  intro S m hm
  ext a
  simp only [Set.mem_setOf_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨ha_pos, ha_ne, t, f, hf_pos, htf, ha_eq⟩
    refine ⟨ha_pos, ha_ne, ?_⟩
    have hprod : (t - (f : ℤ)) * (t + (f : ℤ)) = 4 * (m : ℤ) := by linarith
    have hprod_pos : 0 < (t - (f : ℤ)) * (t + (f : ℤ)) := by omega
    have hmod_even : 2 ∣ t - (f : ℤ) ∧ 2 ∣ t + (f : ℤ) := by
      have h01 : (t - (f : ℤ)) % 2 = 0 ∨ (t - (f : ℤ)) % 2 = 1 := Int.emod_two_eq_zero_or_one _
      rcases h01 with h0 | h1
      · constructor <;> omega
      · exfalso
        have h1' : (t + (f : ℤ)) % 2 = 1 := by omega
        have hmul : ((t - (f : ℤ)) * (t + (f : ℤ))) % 2 = 1 := by
          rw [Int.mul_emod, h1, h1']
          norm_num
        omega
    obtain ⟨k1, hk1⟩ := hmod_even.2
    obtain ⟨k2, hk2⟩ := hmod_even.1
    by_cases ht : 0 ≤ t
    · have htp_pos : 0 < t + (f : ℤ) := by omega
      have htm_pos : 0 < t - (f : ℤ) := by nlinarith
      refine ⟨k1.toNat, k2.toNat, by omega, by omega, by omega, ?_, ?_⟩
      · have e1 : t + (f : ℤ) = 2 * (k1.toNat : ℤ) := by omega
        have e2 : t - (f : ℤ) = 2 * (k2.toNat : ℤ) := by omega
        have hm' : (m : ℤ) = (k1.toNat : ℤ) * (k2.toNat : ℤ) := by nlinarith
        exact_mod_cast hm'
      · have e1 : (t : ℚ) + (f : ℚ) = 2 * (k1.toNat : ℚ) := by
          exact_mod_cast (by omega : t + (f : ℤ) = 2 * (k1.toNat : ℤ))
        have e2 : (t : ℚ) - (f : ℚ) = 2 * (k2.toNat : ℚ) := by
          exact_mod_cast (by omega : t - (f : ℤ) = 2 * (k2.toNat : ℤ))
        have hk2_ne : (k2.toNat : ℚ) ≠ 0 := by exact_mod_cast (by omega : k2.toNat ≠ 0)
        rw [ha_eq, e1, e2]
        field_simp
    · have htm_neg : t - (f : ℤ) < 0 := by omega
      have htp_neg : t + (f : ℤ) < 0 := by nlinarith
      refine ⟨(-k1).toNat, (-k2).toNat, by omega, by omega, by omega, ?_, ?_⟩
      · have e1 : t + (f : ℤ) = -2 * ((-k1).toNat : ℤ) := by omega
        have e2 : t - (f : ℤ) = -2 * ((-k2).toNat : ℤ) := by omega
        have hm' : (m : ℤ) = ((-k1).toNat : ℤ) * ((-k2).toNat : ℤ) := by nlinarith
        exact_mod_cast hm'
      · have e1 : (t : ℚ) + (f : ℚ) = -2 * ((-k1).toNat : ℚ) := by
          exact_mod_cast (by omega : t + (f : ℤ) = -2 * ((-k1).toNat : ℤ))
        have e2 : (t : ℚ) - (f : ℚ) = -2 * ((-k2).toNat : ℚ) := by
          exact_mod_cast (by omega : t - (f : ℤ) = -2 * ((-k2).toNat : ℤ))
        have hk2_ne : ((-k2).toNat : ℚ) ≠ 0 := by exact_mod_cast (by omega : (-k2).toNat ≠ 0)
        rw [ha_eq, e1, e2]
        field_simp
  · rintro ⟨ha_pos, ha_ne, d₁, d₂, hd1, hd2, hne, hm_eq, ha_eq⟩
    refine ⟨ha_pos, ha_ne, ?_⟩
    have hm_z : (m : ℤ) = (d₁ : ℤ) * (d₂ : ℤ) := by exact_mod_cast hm_eq
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨-((d₁ : ℤ) + d₂), d₂ - d₁, by omega, ?_, ?_⟩
      · have hf_z : ((d₂ - d₁ : ℕ) : ℤ) = (d₂ : ℤ) - d₁ := by omega
        rw [hf_z, hm_z]
        ring
      · have ht_q : ((-((d₁ : ℤ) + d₂) : ℤ) : ℚ) = -((d₁ : ℚ) + d₂) := by push_cast; ring
        have hf_q : ((d₂ - d₁ : ℕ) : ℚ) = (d₂ : ℚ) - d₁ := by
          rw [Nat.cast_sub hlt.le]
        rw [ha_eq, ht_q, hf_q]
        rw [show -((d₁ : ℚ) + d₂) + ((d₂ : ℚ) - d₁) = (-2 : ℚ) * d₁ by ring]
        rw [show -((d₁ : ℚ) + d₂) - ((d₂ : ℚ) - d₁) = (-2 : ℚ) * d₂ by ring]
        rw [mul_div_mul_left _ _ (by norm_num : (-2 : ℚ) ≠ 0)]
    · refine ⟨(d₁ : ℤ) + d₂, d₁ - d₂, by omega, ?_, ?_⟩
      · have hf_z : ((d₁ - d₂ : ℕ) : ℤ) = (d₁ : ℤ) - d₂ := by omega
        rw [hf_z, hm_z]
        ring
      · have ht_q : (((d₁ : ℤ) + d₂ : ℤ) : ℚ) = (d₁ : ℚ) + d₂ := by push_cast; ring
        have hf_q : ((d₁ - d₂ : ℕ) : ℚ) = (d₁ : ℚ) - d₂ := by
          rw [Nat.cast_sub hgt.le]
        rw [ha_eq, ht_q, hf_q]
        rw [show ((d₁ : ℚ) + d₂) + ((d₁ : ℚ) - d₂) = (2 : ℚ) * d₁ by ring]
        rw [show ((d₁ : ℚ) + d₂) - ((d₁ : ℚ) - d₂) = (2 : ℚ) * d₂ by ring]
        rw [mul_div_mul_left _ _ (by norm_num : (2 : ℚ) ≠ 0)]
