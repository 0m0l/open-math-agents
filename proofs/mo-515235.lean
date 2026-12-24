import OMAStatements.S_mo_515235
import Mathlib

private lemma inv_le_of_nat_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ((b : ℚ))⁻¹ ≤ ((a : ℚ))⁻¹ :=
  inv_anti₀ (by exact_mod_cast ha) (by exact_mod_cast hab)

private lemma hurwitz_mu_three {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hab : a ≤ b) (hbc : b ≤ c)
    (hpos : 0 < 1 - ((a : ℚ))⁻¹ - ((b : ℚ))⁻¹ - ((c : ℚ))⁻¹) :
    (1 : ℚ) / 42 ≤ 1 - ((a : ℚ))⁻¹ - ((b : ℚ))⁻¹ - ((c : ℚ))⁻¹ := by
  by_cases ha4 : 4 ≤ a
  · have h1 := inv_le_of_nat_le (by omega) ha4
    have h2 := inv_le_of_nat_le (by omega) (le_trans ha4 hab)
    have h3 := inv_le_of_nat_le (by omega) (le_trans (le_trans ha4 hab) hbc)
    norm_num at h1 h2 h3; linarith
  · have ha23 : a = 2 ∨ a = 3 := by omega
    rcases ha23 with rfl | rfl
    · by_cases hb5 : 5 ≤ b
      · have h2 := inv_le_of_nat_le (by omega) hb5
        have h3 := inv_le_of_nat_le (by omega) (le_trans hb5 hbc)
        norm_num at h2 h3; linarith
      · have hb234 : b = 2 ∨ b = 3 ∨ b = 4 := by omega
        rcases hb234 with rfl | rfl | rfl
        · have hc_pos : (0 : ℚ) < ((c : ℚ))⁻¹ := inv_pos.mpr (by exact_mod_cast (by omega : 0 < c))
          norm_num at hpos; linarith
        · by_cases hc7 : 7 ≤ c
          · have h3 := inv_le_of_nat_le (by omega) hc7
            norm_num at h3; linarith
          · have hc3456 : c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 := by omega
            rcases hc3456 with rfl | rfl | rfl | rfl <;> (norm_num at hpos)
        · by_cases hc5 : 5 ≤ c
          · have h3 := inv_le_of_nat_le (by omega) hc5
            norm_num at h3; linarith
          · have hc4 : c = 4 := by omega
            subst hc4; norm_num at hpos
    · by_cases hb4 : 4 ≤ b
      · have h2 := inv_le_of_nat_le (by omega) hb4
        have h3 := inv_le_of_nat_le (by omega) (le_trans hb4 hbc)
        norm_num at h2 h3; linarith
      · have hb3 : b = 3 := by omega
        subst hb3
        by_cases hc4 : 4 ≤ c
        · have h3 := inv_le_of_nat_le (by omega) hc4
          norm_num at h3; linarith
        · have hc3 : c = 3 := by omega
          subst hc3; norm_num at hpos

theorem OMA.solution : type_of% @OMA.S_mo_515235.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- 1. Full Hurwitz bound: mu >= 1/42 and N <= 84(g - 1)
    intro g N h r m hg hN hm hrh
    set μ : ℚ := 2 * (h : ℚ) - 2 + ∑ i : Fin r, (1 - ((m i : ℚ))⁻¹)
    have hterm_ge : ∀ i : Fin r, (1 : ℚ) / 2 ≤ 1 - ((m i : ℚ))⁻¹ := fun i ↦ by
      have hi := inv_le_of_nat_le (by omega) (hm i)
      norm_num at hi; linarith
    have hterm_lt1 : ∀ i : Fin r, 1 - ((m i : ℚ))⁻¹ < 1 := fun i ↦ by
      have : (0 : ℚ) < ((m i : ℚ))⁻¹ := inv_pos.mpr (by exact_mod_cast (by have := hm i; omega : 0 < m i))
      linarith
    have hpos_mu : 0 < μ := by
      have hNpos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hN
      have hgpos : (0 : ℚ) < 2 * (g : ℚ) - 2 := by
        have : (2 : ℚ) ≤ (g : ℚ) := by exact_mod_cast hg
        linarith
      nlinarith
    have hmu : (1 : ℚ) / 42 ≤ μ := by
      by_cases hh2 : 2 ≤ h
      · have hh : (2 : ℚ) ≤ (h : ℚ) := by exact_mod_cast hh2
        have hsum_nn : 0 ≤ ∑ i : Fin r, (1 - ((m i : ℚ))⁻¹) :=
          Finset.sum_nonneg fun i _ ↦ le_trans (by norm_num) (hterm_ge i)
        linarith
      · by_cases hh1 : h = 1
        · subst hh1
          have hr1 : 1 ≤ r := by
            by_contra h0
            have : r = 0 := by omega
            subst this; norm_num [μ] at hpos_mu
          have hsum_ge : (1 : ℚ) / 2 ≤ ∑ i : Fin r, (1 - ((m i : ℚ))⁻¹) := by
            have := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hterm_ge i)
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
            have hrq : (1 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr1
            linarith
          simp only [Nat.cast_one, μ] at *; linarith
        · have hh0 : h = 0 := by omega
          subst hh0
          have hmu0 : μ = -2 + ∑ i : Fin r, (1 - ((m i : ℚ))⁻¹) := by simp [μ]
          have hsum_lt : ∑ i : Fin r, (1 - ((m i : ℚ))⁻¹) ≤ (r : ℚ) := by
            have := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ le_of_lt (hterm_lt1 i))
            simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using this
          have hr3 : 3 ≤ r := by
            by_contra hlt
            have hr2 : (r : ℚ) ≤ 2 := by exact_mod_cast (by omega : r ≤ 2)
            linarith
          by_cases hr5 : 5 ≤ r
          · have hsum_ge : (r : ℚ) / 2 ≤ ∑ i : Fin r, (1 - ((m i : ℚ))⁻¹) := by
              have := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hterm_ge i)
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
              linarith
            have hrq : (5 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr5
            linarith
          · have hr34 : r = 3 ∨ r = 4 := by omega
            rcases hr34 with rfl | rfl
            · -- r = 3: sort the 3 values m 0, m 1, m 2
              have hsum3 : μ = 1 - ((m 0 : ℚ))⁻¹ - ((m 1 : ℚ))⁻¹ - ((m 2 : ℚ))⁻¹ := by
                rw [hmu0, Fin.sum_univ_three]; ring
              rw [hsum3] at hpos_mu ⊢
              set x := m 0; set y := m 1; set z := m 2
              have hx : 2 ≤ x := hm 0
              have hy : 2 ≤ y := hm 1
              have hz : 2 ≤ z := hm 2
              by_cases hxy : x ≤ y
              · by_cases hyz : y ≤ z
                · exact hurwitz_mu_three hx hy hz hxy hyz hpos_mu
                · by_cases hxz : x ≤ z
                  · have := hurwitz_mu_three hx hz hy hxz (by omega) (by linarith); linarith
                  · have := hurwitz_mu_three hz hx hy (by omega) hxy (by linarith); linarith
              · by_cases hxz : x ≤ z
                · have := hurwitz_mu_three hy hx hz (by omega) hxz (by linarith); linarith
                · by_cases hyz : y ≤ z
                  · have := hurwitz_mu_three hy hz hx hyz (by omega) (by linarith); linarith
                  · have := hurwitz_mu_three hz hy hx (by omega) (by omega) (by linarith); linarith
            · -- r = 4: not all m_i = 2, so at least one m_i >= 3
              by_cases hall2 : ∀ i : Fin 4, m i = 2
              · have h0 : μ = 0 := by
                  rw [hmu0, Fin.sum_univ_four, hall2 0, hall2 1, hall2 2, hall2 3]; norm_num
                linarith
              · push Not at hall2
                obtain ⟨i₀, hi₀⟩ := hall2
                have hi₀3 : 3 ≤ m i₀ := by have := hm i₀; omega
                have hdiff : (1 : ℚ) / 6 ≤ (1 - ((m i₀ : ℚ))⁻¹) - 1 / 2 := by
                  have := inv_le_of_nat_le (by omega) hi₀3
                  norm_num at this; linarith
                have hsum_ge : 4 * ((1 : ℚ) / 2) + 1 / 6 ≤ ∑ i : Fin 4, (1 - ((m i : ℚ))⁻¹) := by
                  have hs := Finset.add_sum_erase Finset.univ (fun i : Fin 4 ↦ 1 - ((m i : ℚ))⁻¹) (Finset.mem_univ i₀)
                  have hrest : 3 * ((1 : ℚ) / 2) ≤ ∑ i ∈ Finset.univ.erase i₀, (1 - ((m i : ℚ))⁻¹) := by
                    have := Finset.sum_le_sum (s := Finset.univ.erase i₀) (fun i _ ↦ hterm_ge i)
                    simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
                      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
                    norm_num at this ⊢; linarith
                  linarith
                linarith
    refine ⟨hmu, ?_⟩
    have hNq : (N : ℚ) ≤ 84 * ((g : ℚ) - 1) := by
      have hNnn : (0 : ℚ) ≤ (N : ℚ) := by positivity
      nlinarith
    have hcast : ((84 * (g - 1) : ℕ) : ℚ) = 84 * ((g : ℚ) - 1) := by
      have h1 : 1 ≤ g := by omega
      push_cast [Nat.cast_sub h1]; ring
    rw [← hcast] at hNq
    exact_mod_cast hNq
  · -- 2. Sharpness of (0, 3, (2, 3, 7))
    refine ⟨by simp [Fin.sum_univ_three]; norm_num, fun g hg ↦ ?_⟩
    have h1 : 1 ≤ g := by omega
    push_cast [Nat.cast_sub h1]; ring
  · -- 3. Moduli dimension bound: 3h + r <= 3g when N >= 2 and m_i | N
    intro g N h r m hg hN hm hdvd hrh
    have hterm_ge : ∀ i : Fin r, (1 : ℚ) / 2 ≤ 1 - ((m i : ℚ))⁻¹ := fun i ↦ by
      have hi := inv_le_of_nat_le (by omega) (hm i)
      norm_num at hi; linarith
    have hsum_ge : (r : ℚ) / 2 ≤ ∑ i : Fin r, (1 - ((m i : ℚ))⁻¹) := by
      have := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hterm_ge i)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      linarith
    have hineq : 3 * (h : ℚ) + (r : ℚ) ≤ 3 * (g : ℚ) := by
      by_cases hh1 : 1 ≤ h
      · have hhq : (1 : ℚ) ≤ (h : ℚ) := by exact_mod_cast hh1
        have hNq : (2 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN
        have hrq : (0 : ℚ) ≤ (r : ℚ) := by positivity
        nlinarith
      · have hh0 : h = 0 := by omega
        subst hh0
        by_cases hN2 : N = 2
        · subst hN2
          have hm2 : ∀ i : Fin r, m i = 2 := fun i ↦ by
            have hle := Nat.le_of_dvd (by norm_num) (hdvd i)
            have := hm i; omega
          have hsum2 : ∑ i : Fin r, (1 - ((m i : ℚ))⁻¹) = (r : ℚ) / 2 := by
            have : ∀ i : Fin r, (1 - ((m i : ℚ))⁻¹) = 1 / 2 := fun i ↦ by rw [hm2 i]; norm_num
            simp [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
          have hgq : (2 : ℚ) ≤ (g : ℚ) := by exact_mod_cast hg
          simp only [Nat.cast_zero, Nat.cast_ofNat, mul_zero, zero_sub, hsum2] at hrh ⊢
          linarith
        · by_cases hN3 : N = 3
          · subst hN3
            have hm3 : ∀ i : Fin r, m i = 3 := fun i ↦ by
              have hle := Nat.le_of_dvd (by norm_num) (hdvd i)
              have h2 := hm i
              by_contra hne
              have : m i = 2 := by omega
              have hdi := hdvd i; rw [this] at hdi; exact absurd hdi (by decide)
            have hsum3 : ∑ i : Fin r, (1 - ((m i : ℚ))⁻¹) = 2 * (r : ℚ) / 3 := by
              have : ∀ i : Fin r, (1 - ((m i : ℚ))⁻¹) = 2 / 3 := fun i ↦ by rw [hm3 i]; norm_num
              simp [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
            simp only [Nat.cast_zero, Nat.cast_ofNat, mul_zero, zero_sub, hsum3] at hrh ⊢
            have hgq : (2 : ℚ) ≤ (g : ℚ) := by exact_mod_cast hg
            linarith
          · have hN4 : (4 : ℚ) ≤ (N : ℚ) := by exact_mod_cast (by omega : 4 ≤ N)
            have h2g : 2 * (g : ℚ) - 2 ≥ (N : ℚ) * ((r : ℚ) / 2 - 2) := by
              simp only [Nat.cast_zero, mul_zero, zero_sub] at hrh; nlinarith
            have hgq : (2 : ℚ) ≤ (g : ℚ) := by exact_mod_cast hg
            have hrq : (0 : ℚ) ≤ (r : ℚ) := by positivity
            -- Need 3g >= r, i.e. 3N(r/2 - 2) + 6 >= 2r <=> (3N - 4) r >= 12(N - 1)
            -- Check r >= 3 since 2g - 2 > 0
            have hr3 : (3 : ℚ) ≤ (r : ℚ) := by
              have hsum_lt : ∑ i : Fin r, (1 - ((m i : ℚ))⁻¹) ≤ (r : ℚ) := by
                have := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ by
                  have hinv_pos : (0 : ℚ) < ((m i : ℚ))⁻¹ := inv_pos.mpr (by exact_mod_cast (by have := hm i; omega : 0 < m i))
                  exact sub_le_self 1 (le_of_lt hinv_pos))
                simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using this
              have : (2 : ℚ) < (r : ℚ) := by
                simp only [Nat.cast_zero, mul_zero, zero_sub] at hrh; nlinarith
              have : 3 ≤ r := by
                by_contra hlt
                have : (r : ℚ) ≤ 2 := by exact_mod_cast (by omega : r ≤ 2)
                linarith
              exact_mod_cast this
            simp only [Nat.cast_zero, mul_zero, zero_add]
            by_cases hr5 : 5 ≤ r
            · have hrq5 : (5 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr5
              nlinarith
            · have hr34 : (r : ℚ) ≤ 4 := by exact_mod_cast (by omega : r ≤ 4)
              linarith
    exact_mod_cast hineq
