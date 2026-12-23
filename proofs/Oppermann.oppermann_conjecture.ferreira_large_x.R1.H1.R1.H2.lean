import OMAReductions.R_Oppermann_oppermann_conjecture_ferreira_large_x_R1_H1_R1
import Mathlib

-- Step Oppermann.oppermann_conjecture.ferreira_large_x.R1.H1.R1.H2: hypothesis H2 of reduction Oppermann.oppermann_conjecture.ferreira_large_x.R1.H1.R1
-- Credit: @Stewasev

theorem OMA.solution : OMA.R_Oppermann_oppermann_conjecture_ferreira_large_x_R1_H1_R1.H2 := by
  intro x
  let S := (Finset.Ioc x (x + x.sqrt)).filter (fun m : ℕ => IsPrimePow m ∧ ¬ m.Prime)
  let f : ℕ → ℕ := fun m => m.factorization m.minFac
  have hrep : ∀ m ∈ S, ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ m = p ^ k ∧ m.minFac = p ∧ f m = k := by
    intro m hm
    simp only [S, Finset.mem_filter, Finset.mem_Ioc] at hm
    obtain ⟨p, k, hp, hk, hpk⟩ := hm.2.1
    have hp' : p.Prime := hp.nat_prime
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1
      rw [pow_one] at hpk
      exact hm.2.2 (hpk ▸ hp')
    have hmin : m.minFac = p := by
      have hm1 : m ≠ 1 := by
        intro h1
        rw [h1] at hpk
        have := hp'.two_le
        have : 2 ^ 1 ≤ p ^ k := by
          calc 2 ^ 1 ≤ p ^ 1 := Nat.pow_le_pow_left this 1
          _ ≤ p ^ k := Nat.pow_le_pow_right hp'.pos (by omega)
        omega
      have hmp : m.minFac.Prime := Nat.minFac_prime hm1
      have hdvd : m.minFac ∣ p ^ k := hpk.symm ▸ Nat.minFac_dvd m
      have hdvd_p : m.minFac ∣ p := hmp.dvd_of_dvd_pow hdvd
      exact (hp'.eq_one_or_self_of_dvd _ hdvd_p).resolve_left hmp.ne_one
    have hfm : f m = k := by
      simp only [f]
      rw [hmin, ← hpk, hp'.factorization_pow, Finsupp.single_eq_same]
    exact ⟨p, k, hp', hk2, hpk.symm, hmin, hfm⟩
  have hmaps : Set.MapsTo f (S : Set ℕ) (Finset.Icc 1 (Nat.log 2 (x + x.sqrt)) : Set ℕ) := by
    intro m hm
    have hmS : m ∈ S := hm
    obtain ⟨p, k, hp, hk2, hpk, _, hfm⟩ := hrep m hmS
    simp only [Finset.mem_coe, Finset.mem_Icc]
    have hmle : m ≤ x + x.sqrt := by
      simp only [S, Finset.mem_filter, Finset.mem_Ioc] at hmS
      exact hmS.1.2
    have hpow : 2 ^ k ≤ x + x.sqrt := by
      calc 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
      _ = m := hpk.symm
      _ ≤ x + x.sqrt := hmle
    rw [hfm]
    exact ⟨by omega, Nat.le_log_of_pow_le (by omega) hpow⟩
  have hinj : Set.InjOn f (S : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ hfeq
    have hm₁S : m₁ ∈ S := hm₁
    have hm₂S : m₂ ∈ S := hm₂
    obtain ⟨p₁, k₁, hp₁, hk₁, hpk₁, _, hfm₁⟩ := hrep m₁ hm₁S
    obtain ⟨p₂, k₂, hp₂, hk₂, hpk₂, _, hfm₂⟩ := hrep m₂ hm₂S
    have hk : k₁ = k₂ := by rw [← hfm₁, ← hfm₂, hfeq]
    subst hk
    have hlt_absurd : ∀ a b : ℕ, 1 ≤ a → a < b → x < a ^ k₁ → b ^ k₁ ≤ x + x.sqrt → False := by
      intro a b ha hab hax hbx
      have hsq : x.sqrt ^ 2 ≤ x := by
        simpa [sq] using Nat.sqrt_le x
      have h2k : k₁ ≤ 2 * (k₁ - 1) := by omega
      have hpow_sq : x.sqrt ^ 2 < (a ^ (k₁ - 1)) ^ 2 := by
        calc x.sqrt ^ 2 ≤ x := hsq
        _ < a ^ k₁ := hax
        _ ≤ a ^ (2 * (k₁ - 1)) := Nat.pow_le_pow_right ha h2k
        _ = (a ^ (k₁ - 1)) ^ 2 := by rw [← pow_mul, mul_comm]
      have hsqrt_lt : x.sqrt < a ^ (k₁ - 1) := by
        by_contra hle
        push Not at hle
        have := Nat.pow_le_pow_left hle 2
        omega
      have hb_ge : a ^ k₁ + a ^ (k₁ - 1) ≤ b ^ k₁ := by
        have h1 : a + 1 ≤ b := hab
        have h2 : (a + 1) ^ (k₁ - 1) ≥ a ^ (k₁ - 1) := Nat.pow_le_pow_left (by omega) _
        have h3 : (a + 1) * a ^ (k₁ - 1) ≤ (a + 1) * (a + 1) ^ (k₁ - 1) :=
          Nat.mul_le_mul_left _ h2
        have h4 : (a + 1) * (a + 1) ^ (k₁ - 1) = (a + 1) ^ k₁ := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        have h5 : (a + 1) * a ^ (k₁ - 1) = a ^ k₁ + a ^ (k₁ - 1) := by
          rw [add_mul, one_mul, ← pow_succ', Nat.sub_add_cancel (by omega)]
        calc a ^ k₁ + a ^ (k₁ - 1) = (a + 1) * a ^ (k₁ - 1) := h5.symm
        _ ≤ (a + 1) ^ k₁ := h4 ▸ h3
        _ ≤ b ^ k₁ := Nat.pow_le_pow_left h1 k₁
      omega
    have hm₁_mem : x < m₁ ∧ m₁ ≤ x + x.sqrt := by
      simp only [S, Finset.mem_filter, Finset.mem_Ioc] at hm₁S; exact hm₁S.1
    have hm₂_mem : x < m₂ ∧ m₂ ≤ x + x.sqrt := by
      simp only [S, Finset.mem_filter, Finset.mem_Ioc] at hm₂S; exact hm₂S.1
    rcases lt_trichotomy p₁ p₂ with hlt | rfl | hgt
    · exact (hlt_absurd p₁ p₂ hp₁.pos hlt (hpk₁ ▸ hm₁_mem.1) (hpk₂ ▸ hm₂_mem.2)).elim
    · rw [hpk₁, hpk₂]
    · exact (hlt_absurd p₂ p₁ hp₂.pos hgt (hpk₂ ▸ hm₂_mem.1) (hpk₁ ▸ hm₁_mem.2)).elim
  calc S.card ≤ (Finset.Icc 1 (Nat.log 2 (x + x.sqrt))).card :=
        Finset.card_le_card_of_injOn f hmaps hinj
    _ = Nat.log 2 (x + x.sqrt) := by simp
