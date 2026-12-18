import OMAStatements.S_arxiv_2101_06705
import Mathlib

namespace OMA.Aux2101

theorem exists_uv (t : ℤ) (f m : ℕ) (heq : t ^ 2 - 4 * (m : ℤ) = (f : ℤ) ^ 2) :
    ∃ u v : ℤ, u * v = m ∧ t + f = 2 * u ∧ t - f = 2 * v := by
  rcases Int.even_or_odd t with ⟨p, hp⟩ | ⟨p, hp⟩ <;>
    rcases Int.even_or_odd (f : ℤ) with ⟨q, hq⟩ | ⟨q, hq⟩
  · rw [hp, hq] at heq
    refine ⟨p + q, p - q, ?_, by rw [hp, hq]; ring, by rw [hp, hq]; ring⟩
    have h4 : 4 * ((p + q) * (p - q)) = 4 * (m : ℤ) := by linear_combination heq
    exact mul_left_cancel₀ (by norm_num) h4
  · exfalso
    rw [hp, hq] at heq
    have h4 : 4 * (p * p) - 4 * (q * q) - 4 * q - 1 = 4 * (m : ℤ) := by linear_combination heq
    omega
  · exfalso
    rw [hp, hq] at heq
    have h4 : 4 * (p * p) + 4 * p + 1 - 4 * (q * q) = 4 * (m : ℤ) := by linear_combination heq
    omega
  · rw [hp, hq] at heq
    refine ⟨p + q + 1, p - q, ?_, by rw [hp, hq]; ring, by rw [hp, hq]; ring⟩
    have h4 : 4 * ((p + q + 1) * (p - q)) = 4 * (m : ℤ) := by linear_combination heq
    exact mul_left_cancel₀ (by norm_num) h4

end OMA.Aux2101

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_06705.main := by
  intro S m hm
  have hm' : (0:ℤ) < m := by exact_mod_cast hm
  ext a
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hS, hne, t, f, hf, heq, ha⟩
    refine ⟨hS, hne, ?_⟩
    obtain ⟨u, v, huv, hu, hv⟩ := OMA.Aux2101.exists_uv t f m heq
    have ha' : a = (u:ℚ) / (v:ℚ) := by
      have hu' : (t:ℚ) + (f:ℚ) = 2 * (u:ℚ) := by exact_mod_cast hu
      have hv' : (t:ℚ) - (f:ℚ) = 2 * (v:ℚ) := by exact_mod_cast hv
      rw [ha, hu', hv', mul_div_mul_left _ _ two_ne_zero]
    rcases lt_trichotomy v 0 with hv0 | hv0 | hv0
    · have hu0 : u < 0 := by
        by_contra hcon
        have hcon' : 0 ≤ u := not_lt.mp hcon
        have h1 : 0 ≤ u * (-v) := mul_nonneg hcon' (by omega)
        nlinarith
      refine ⟨(-u).toNat, (-v).toNat, by omega, by omega, by omega, ?_, ?_⟩
      · have h1 : ((-u).toNat : ℤ) = -u := Int.toNat_of_nonneg (by omega)
        have h2 : ((-v).toNat : ℤ) = -v := Int.toNat_of_nonneg (by omega)
        have h3 : (m:ℤ) = ((-u).toNat : ℤ) * ((-v).toNat : ℤ) := by
          rw [h1, h2]
          linarith
        exact_mod_cast h3
      · have h1 : (((-u).toNat : ℕ) : ℚ) = -(u:ℚ) := by
          have h : (((-u).toNat : ℕ) : ℤ) = -u := Int.toNat_of_nonneg (by omega)
          exact_mod_cast h
        have h2 : (((-v).toNat : ℕ) : ℚ) = -(v:ℚ) := by
          have h : (((-v).toNat : ℕ) : ℤ) = -v := Int.toNat_of_nonneg (by omega)
          exact_mod_cast h
        rw [ha', h1, h2, neg_div_neg_eq]
    · exfalso
      rw [hv0, mul_zero] at huv
      omega
    · refine ⟨u.toNat, v.toNat, by omega, by omega, by omega, ?_, ?_⟩
      · have h1 : (u.toNat : ℤ) = u := Int.toNat_of_nonneg (by omega)
        have h2 : (v.toNat : ℤ) = v := Int.toNat_of_nonneg (by omega)
        have h3 : (m:ℤ) = (u.toNat : ℤ) * (v.toNat : ℤ) := by
          rw [h1, h2]
          exact huv.symm
        exact_mod_cast h3
      · have h1 : ((u.toNat : ℕ) : ℚ) = (u:ℚ) := by
          have h : ((u.toNat : ℕ) : ℤ) = u := Int.toNat_of_nonneg (by omega)
          exact_mod_cast h
        have h2 : ((v.toNat : ℕ) : ℚ) = (v:ℚ) := by
          have h : ((v.toNat : ℕ) : ℤ) = v := Int.toNat_of_nonneg (by omega)
          exact_mod_cast h
        rw [ha', h1, h2]
  · rintro ⟨hS, hne, d₁, d₂, h1, h2, hne', hmd, ha⟩
    refine ⟨hS, hne, ?_⟩
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hlt
    · refine ⟨-((d₁:ℤ) + d₂), d₂ - d₁, by omega, ?_, ?_⟩
      · rw [hmd, Nat.cast_sub hlt.le]
        push_cast
        ring
      · have ht : (((-((d₁:ℤ) + d₂)) : ℤ) : ℚ) = -((d₁:ℚ) + d₂) := by simp
        have hf' : ((d₂ - d₁ : ℕ) : ℚ) = (d₂:ℚ) - d₁ := by rw [Nat.cast_sub hlt.le]
        rw [ha, ht, hf']
        rw [show (-((d₁:ℚ) + d₂) + ((d₂:ℚ) - d₁)) = (-2) * d₁ by ring,
          show (-((d₁:ℚ) + d₂) - ((d₂:ℚ) - d₁)) = (-2) * d₂ by ring,
          mul_div_mul_left _ _ (by norm_num : (-2:ℚ) ≠ 0)]
    · have hlt' : d₂ < d₁ := hlt
      refine ⟨(d₁:ℤ) + d₂, d₁ - d₂, by omega, ?_, ?_⟩
      · rw [hmd, Nat.cast_sub hlt'.le]
        push_cast
        ring
      · have ht : ((((d₁:ℤ) + d₂) : ℤ) : ℚ) = (d₁:ℚ) + d₂ := by simp
        have hf' : ((d₁ - d₂ : ℕ) : ℚ) = (d₁:ℚ) - d₂ := by rw [Nat.cast_sub hlt'.le]
        rw [ha, ht, hf']
        rw [show ((d₁:ℚ) + d₂ + ((d₁:ℚ) - d₂)) = 2 * d₁ by ring,
          show ((d₁:ℚ) + d₂ - ((d₁:ℚ) - d₂)) = 2 * d₂ by ring,
          mul_div_mul_left _ _ (by norm_num : (2:ℚ) ≠ 0)]
