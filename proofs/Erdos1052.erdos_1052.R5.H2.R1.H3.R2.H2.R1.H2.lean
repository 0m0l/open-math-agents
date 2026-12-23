import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R1_H3_R2_H2_R1

open scoped Classical

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R5_H2_R1_H3_R2_H2_R1.H2 := by
  have hpow_bound : ∀ (n : ℕ) (x : ℚ), 1 ≤ x → (1 + 1 / x) ^ n ≤ 1 + (3 : ℚ) ^ n / x := by
    intro n x hx
    have hxpos : (0 : ℚ) < x := by linarith
    induction n with
    | zero => simp; positivity
    | succ n ih =>
      rw [pow_succ, pow_succ]
      have h1 : (1 + 1 / x) ^ n * (1 + 1 / x) ≤ (1 + (3 : ℚ) ^ n / x) * (1 + 1 / x) :=
        mul_le_mul_of_nonneg_right ih (by positivity)
      have hsq : 1 / x ≤ 1 := (div_le_one hxpos).mpr hx
      have h3n : (1 : ℚ) ≤ (3 : ℚ) ^ n := one_le_pow₀ (by norm_num)
      have hprod : (3 : ℚ) ^ n / x * (1 / x) ≤ (3 : ℚ) ^ n / x := by
        have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℚ) ≤ (3 : ℚ) ^ n / x)
        linarith
      have h1x : 1 / x ≤ (3 : ℚ) ^ n / x := div_le_div_of_nonneg_right h3n hxpos.le
      have hring : (1 + (3 : ℚ) ^ n / x) * (1 + 1 / x) =
          1 + (3 : ℚ) ^ n / x + 1 / x + (3 : ℚ) ^ n / x * (1 / x) := by ring
      have hrhs : 1 + (3 : ℚ) ^ n * 3 / x = 1 + (3 : ℚ) ^ n / x + (3 : ℚ) ^ n / x + (3 : ℚ) ^ n / x := by ring
      linarith
  have hmain : ∀ (k : ℕ) (r : ℚ), 1 < r →
      ∃ B : ℕ, ∀ (S : Finset ℕ), S.card ≤ k → ∀ x : ℕ → ℕ,
        (∀ p ∈ S, 0 < x p) →
        (∏ p ∈ S, (1 + 1 / (x p : ℚ))) = r →
        ∀ p ∈ S, x p ≤ B := by
    intro k
    induction k with
    | zero =>
      intro r _
      refine ⟨0, fun S hS _ _ _ p hp => ?_⟩
      have : S = ∅ := Finset.card_eq_zero.mp (by omega)
      subst this; exact absurd hp (Finset.notMem_empty p)
    | succ k ih =>
      intro r hr
      set M : ℕ := ⌈(3 : ℚ) ^ (k + 1) / (r - 1)⌉₊
      have hsubB : ∀ m : ℕ, ∃ B : ℕ, ∀ (S' : Finset ℕ), S'.card ≤ k → ∀ x : ℕ → ℕ,
          (∀ p ∈ S', 0 < x p) →
          (∏ p ∈ S', (1 + 1 / (x p : ℚ))) = r / (1 + 1 / (m : ℚ)) →
          ∀ p ∈ S', x p ≤ B := by
        intro m
        by_cases hr' : 1 < r / (1 + 1 / (m : ℚ))
        · exact ih (r / (1 + 1 / (m : ℚ))) hr'
        · refine ⟨0, fun S' _ x hx hprod p hp => ?_⟩
          exfalso
          have hgt1 : 1 < ∏ q ∈ S', (1 + 1 / (x q : ℚ)) := by
            have h1 : 1 < 1 + 1 / (x p : ℚ) := by
              have : (0 : ℚ) < 1 / (x p : ℚ) := by
                have := hx p hp; positivity
              linarith
            have h2 : 1 ≤ ∏ q ∈ S'.erase p, (1 + 1 / (x q : ℚ)) :=
              Finset.one_le_prod fun q _ => by linarith [show (0 : ℚ) ≤ 1 / (x q : ℚ) by positivity]
            rw [← Finset.mul_prod_erase S' (fun q => 1 + 1 / (x q : ℚ)) hp]
            nlinarith
          linarith
      choose fB hfB using hsubB
      set B : ℕ := max M ((Finset.range (M + 1)).sup fB)
      refine ⟨B, fun S hS x hx hprod p hp => ?_⟩
      have hSne : S.Nonempty := ⟨p, hp⟩
      obtain ⟨p₀, hp₀, hmin⟩ := Finset.exists_min_image S x hSne
      have hmin_pos : (0 : ℚ) < (x p₀ : ℚ) := by exact_mod_cast hx p₀ hp₀
      have hmin_ge1 : (1 : ℚ) ≤ (x p₀ : ℚ) := by exact_mod_cast hx p₀ hp₀
      have hprod_le : r ≤ (1 + 1 / (x p₀ : ℚ)) ^ (k + 1) := by
        rw [← hprod]
        calc ∏ q ∈ S, (1 + 1 / (x q : ℚ))
            ≤ ∏ _q ∈ S, (1 + 1 / (x p₀ : ℚ)) := by
              refine Finset.prod_le_prod (fun _ _ => by positivity) fun q hq => ?_
              have hle : (x p₀ : ℚ) ≤ (x q : ℚ) := by exact_mod_cast hmin q hq
              have := one_div_le_one_div_of_le hmin_pos hle
              linarith
          _ = (1 + 1 / (x p₀ : ℚ)) ^ S.card := by simp
          _ ≤ (1 + 1 / (x p₀ : ℚ)) ^ (k + 1) :=
              pow_le_pow_right₀ (by linarith [show (0 : ℚ) ≤ 1 / (x p₀ : ℚ) by positivity]) hS
      have hxp0_leM : x p₀ ≤ M := by
        have h1 := le_trans hprod_le (hpow_bound (k + 1) (x p₀ : ℚ) hmin_ge1)
        have h2 : r - 1 ≤ (3 : ℚ) ^ (k + 1) / (x p₀ : ℚ) := by linarith
        have h3 : (x p₀ : ℚ) ≤ (3 : ℚ) ^ (k + 1) / (r - 1) := by
          rw [le_div_iff₀ (by linarith : (0 : ℚ) < r - 1)]
          have := (le_div_iff₀ hmin_pos).mp h2
          linarith
        have h4 : (x p₀ : ℚ) ≤ (M : ℚ) := h3.trans (Nat.le_ceil _)
        exact_mod_cast h4
      by_cases hpp0 : p = p₀
      · subst hpp0; exact le_trans hxp0_leM (le_max_left _ _)
      · have hp_er : p ∈ S.erase p₀ := Finset.mem_erase.mpr ⟨hpp0, hp⟩
        have hcard_er : (S.erase p₀).card ≤ k := by
          have := Finset.card_erase_of_mem hp₀; omega
        have hprod_er : (∏ q ∈ S.erase p₀, (1 + 1 / (x q : ℚ))) = r / (1 + 1 / (x p₀ : ℚ)) := by
          have hmul : (1 + 1 / (x p₀ : ℚ)) * (∏ q ∈ S.erase p₀, (1 + 1 / (x q : ℚ))) = r := by
            rw [Finset.mul_prod_erase S (fun q => 1 + 1 / (x q : ℚ)) hp₀, hprod]
          have hne0 : (1 + 1 / (x p₀ : ℚ)) ≠ 0 := by positivity
          exact (eq_div_iff hne0).mpr (by linarith)
        have hle_fB : x p ≤ fB (x p₀) :=
          hfB (x p₀) (S.erase p₀) hcard_er x (fun q hq => hx q (Finset.mem_of_mem_erase hq)) hprod_er p hp_er
        have hmem_rng : x p₀ ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
        exact le_trans hle_fB (le_trans (Finset.le_sup (f := fB) hmem_rng) (le_max_right _ _))
  intro k
  obtain ⟨B, hB⟩ := hmain k 2 (by norm_num)
  refine ⟨B, fun S hS x hx hprod p hp => hB S hS x hx ?_ p hp⟩
  have hden_pos : (0 : ℚ) < ∏ q ∈ S, (x q : ℚ) :=
    Finset.prod_pos fun q hq => by exact_mod_cast hx q hq
  have hprodQ : (∏ q ∈ S, (1 + (x q : ℚ))) = 2 * (∏ q ∈ S, (x q : ℚ)) := by exact_mod_cast hprod
  have hdiv : (∏ q ∈ S, (1 + (x q : ℚ))) / (∏ q ∈ S, (x q : ℚ)) = 2 :=
    (div_eq_iff hden_pos.ne').mpr hprodQ
  rw [← hdiv, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have hqpos : (0 : ℚ) < (x q : ℚ) := by exact_mod_cast hx q hq
  field_simp [hqpos.ne']
  ring
