import OMAReductions.R_oeis_a263267_R1_H2_R1

-- OEIS A263267, reduction R1.H2.R1.H1: elementary divisor bound,
-- m - d(m) >= r^2 for m >= (r+1)^2.
-- Original proof: divisors split at sqrt m, so d(m) <= 2 * sqrt m,
-- with a one-better bound in the square case m = (r+1)^2.
-- Credit: @jeonbik

open OMA.S_oeis_a263267

theorem OMA.solution : OMA.R_oeis_a263267_R1_H2_R1.H1 := by
  intro r m hm
  set s := Nat.sqrt m with hs_def
  have hmpos : 0 < m := by
    have : 0 < (r + 1) ^ 2 := by positivity
    omega
  have hs : r + 1 ≤ s := Nat.le_sqrt'.mpr hm
  -- Divisors at most s, plus complements at most t, bound d(m) by s + t.
  have bound : ∀ t : ℕ, (∀ d e : ℕ, m = d * e → s < d → e ≤ t) →
      (Nat.divisors m).card ≤ s + t := by
    intro t ht
    have hsub : Nat.divisors m ⊆
        Finset.Icc 1 s ∪ (Finset.Icc 1 t).image (fun e => m / e) := by
      intro d hd
      obtain ⟨hdvd, -⟩ := Nat.mem_divisors.mp hd
      obtain ⟨e, he⟩ := hdvd
      have hdpos : 0 < d := by
        rcases Nat.eq_zero_or_pos d with h | h
        · rw [h] at he
          simp at he
          omega
        · exact h
      have hepos : 0 < e := by
        rcases Nat.eq_zero_or_pos e with h | h
        · rw [h] at he
          simp at he
          omega
        · exact h
      by_cases hds : d ≤ s
      · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hdpos, hds⟩)
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨e, Finset.mem_Icc.mpr ⟨hepos, ht d e he (by omega)⟩, ?_⟩)
        show m / e = d
        rw [he, mul_comm d e]
        exact Nat.mul_div_cancel_left d hepos
    calc (Nat.divisors m).card
        ≤ (Finset.Icc 1 s ∪ (Finset.Icc 1 t).image (fun e => m / e)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 s).card + ((Finset.Icc 1 t).image (fun e => m / e)).card :=
          Finset.card_union_le _ _
      _ ≤ s + t := by
          have himage := Finset.card_image_le (s := Finset.Icc 1 t)
            (f := fun e => m / e)
          simp only [Nat.card_Icc] at himage ⊢
          omega
  have hcard : (Nat.divisors m).card + r ^ 2 ≤ m := by
    by_cases hsq : m = (r + 1) ^ 2
    · have hs_eq : s = r + 1 := by
        rw [hs_def, hsq]
        exact Nat.sqrt_eq' (r + 1)
      have hb := bound r (by
        intro d e he hd
        have he_le : e ≤ s :=
          (Nat.le_sqrt_of_eq_mul he).resolve_left (by omega)
        by_contra hcon
        push_neg at hcon
        have he_eq : e = s := by omega
        have hlt : s * s < d * e := by
          rw [he_eq]
          exact mul_lt_mul_of_pos_right hd (by omega)
        rw [← he, hsq, ← hs_eq] at hlt
        simp [pow_two] at hlt)
      have hmexp : m = r ^ 2 + 2 * r + 1 := by
        rw [hsq]
        ring
      omega
    · have hb := bound s (by
        intro d e he hd
        exact (Nat.le_sqrt_of_eq_mul he).resolve_left (by omega))
      by_cases hs1 : s = r + 1
      · have hmexp : r ^ 2 + 2 * r + 2 ≤ m := by
          have h1 : (r + 1) ^ 2 + 1 ≤ m := by omega
          have h2 : (r + 1) ^ 2 = r ^ 2 + 2 * r + 1 := by ring
          omega
        omega
      · obtain ⟨k, hk⟩ : ∃ k : ℕ, s = r + 2 + k := ⟨s - (r + 2), by omega⟩
        have hsm : s ^ 2 ≤ m := Nat.sqrt_le' m
        have hexp : s ^ 2 = r ^ 2 + 2 * s + (k ^ 2 + 2 * r * k + 2 * r + 2 * k) := by
          rw [hk]
          ring
        omega
  unfold A049820
  omega
