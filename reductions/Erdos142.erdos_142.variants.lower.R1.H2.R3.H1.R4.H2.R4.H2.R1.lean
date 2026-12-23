import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R4

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R4_H2_R1

def H1 : Prop :=
  ∀ (k N : ℕ) (S : Finset ℕ), 5 ≤ k → 2 ≤ N → S ⊆ Finset.Icc 1 N →
    (S : Set ℕ).IsAPOfLengthFree k → 2 ≤ S.card →
    ∃ d₁ ∈ Finset.Icc 1 (N - 1),
      S.card * (S.card - 1) ≤ 2 * (N - 1) * (S.filter (fun x => x + d₁ ∈ S)).card ∧
      (∀ x : ℕ, ¬ ∀ i : ℕ, i < k - 1 → x + i * d₁ ∈ S.filter (fun z => z + d₁ ∈ S))

def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k →
    ∃ A B c0 : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ 0 < c0 ∧ c0 ≤ 1 / 12 ∧
      ∀ (N : ℕ) (S : Finset ℕ),
      let α := (S.card : ℝ) / N
      let E := Real.exp (A * Real.log (4 * (N : ℝ) / S.card) ^ B)
      6 * k ^ 2 ≤ N → S ⊆ Finset.Icc 1 N →
        (S : Set ℕ).IsAPOfLengthFree k → 0 < S.card →
        2 * k * S.card ≤ (2 * k - 1) * N →
        E ≤ (N : ℝ) →
        (∀ t < 3, (((Finset.Icc 1 (N / 3)).filter (fun j => t * (N / 3) + j ∈ S)).card : ℝ) <
          (1 + c0) * α * ((N / 3 : ℕ) : ℝ)) →
        (∀ t < 3, (1 - 2 * c0) * α * ((N / 3 : ℕ) : ℝ) - 2 ≤
          (((Finset.Icc 1 (N / 3)).filter (fun j => t * (N / 3) + j ∈ S)).card : ℝ)) →
        (∀ r < 3, (((Finset.Icc 1 ((N - r) / 3)).filter (fun j => r + 3 * j ∈ S)).card : ℝ) <
          (1 + c0) * α * (((N - r) / 3 : ℕ) : ℝ)) →
        (∀ r < 3, (1 - 3 * c0) * α * (((N - r) / 3 : ℕ) : ℝ) - 2 ≤
          (((Finset.Icc 1 ((N - r) / 3)).filter (fun j => r + 3 * j ∈ S)).card : ℝ)) →
        16 * N ≤ S.card ^ 2 →
      (∀ r < 6, (((Finset.Icc 1 ((N - r) / 6)).filter (fun j => r + 6 * j ∈ S)).card : ℝ) <
        (1 + c0) * α * (((N - r) / 6 : ℕ) : ℝ)) →
      (∃ d₁ ∈ Finset.Icc 1 (N - 1),
      S.card * (S.card - 1) ≤ 2 * (N - 1) * (S.filter (fun x => x + d₁ ∈ S)).card ∧
      (∀ x : ℕ, ¬ ∀ i : ℕ, i < k - 1 → x + i * d₁ ∈ S.filter (fun z => z + d₁ ∈ S))) →
      ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
          (∀ j ∈ Finset.Icc 1 M, a + d * j ∈ Finset.Icc 1 N) ∧
          (N : ℝ) / E ≤ (M : ℝ) ∧
          (1 + c0) * α * (M : ℝ) ≤
            (((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R4.H2 := by
  intro h1 h2 k hk
  obtain ⟨A, B, c0, hA, hB, hc0, hc12, hstep⟩ := h2 k hk
  let A' : ℝ := max A 4
  refine ⟨A', B, c0, hA.trans (le_max_left _ _), hB, hc0, hc12, ?_⟩
  intro N S hN hsub hfree hpos hdens hscale' hthird hlo hmod hmodlo
  let x : ℝ := Real.log (4 * (N : ℝ) / (S.card : ℝ))
  have hScard_le : S.card ≤ N := by
    have hc := Finset.card_le_card hsub
    simpa using hc
  have hSposR : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hpos
  have hSleNR : (S.card : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hScard_le
  have hfour_le : (4 : ℝ) ≤ 4 * (N : ℝ) / (S.card : ℝ) := by
    rw [le_div_iff₀ hSposR]
    linarith
  have hexp1_lt4 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
  have hx1 : (1 : ℝ) ≤ x := by
    have h1 : Real.log (Real.exp 1) ≤ Real.log (4 * (N : ℝ) / (S.card : ℝ)) :=
      Real.log_le_log (Real.exp_pos 1) (le_trans (le_of_lt hexp1_lt4) hfour_le)
    simpa [x] using h1
  have hxB1 : (1 : ℝ) ≤ x ^ B := Real.one_le_rpow hx1 (by linarith)
  have hA'_ge4 : (4 : ℝ) ≤ A' := le_max_right A 4
  have h4_le_Ax : (4 : ℝ) ≤ A' * x ^ B := by
    calc
      (4 : ℝ) = 4 * 1 := (mul_one 4).symm
      _ ≤ A' * 1 := by linarith
      _ ≤ A' * x ^ B := mul_le_mul_of_nonneg_left hxB1 (by linarith)
  have h50_lt_exp4 : (50 : ℝ) < Real.exp 4 := by
    have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : (7.29 : ℝ) < Real.exp 1 * Real.exp 1 := by nlinarith
    have h4eq : Real.exp 4 = (Real.exp 1 * Real.exp 1) * (Real.exp 1 * Real.exp 1) := by
      rw [show (4 : ℝ) = (1 + 1) + (1 + 1) by norm_num, Real.exp_add, Real.exp_add]
    rw [h4eq]
    nlinarith
  have h50_le_exp : (50 : ℝ) ≤ Real.exp (A' * x ^ B) :=
    le_trans (le_of_lt h50_lt_exp4) (Real.exp_le_exp.mpr h4_le_Ax)
  have h50_le_NR : (50 : ℝ) ≤ (N : ℝ) := le_trans h50_le_exp hscale'
  have hN50 : 50 ≤ N := by exact_mod_cast h50_le_NR
  have hE_pos : (0 : ℝ) < Real.exp (A' * x ^ B) := Real.exp_pos _
  have hAx_le : A * x ^ B ≤ A' * x ^ B :=
    mul_le_mul_of_nonneg_right (le_max_left A 4) (by linarith)
  have hexp_le : Real.exp (A * x ^ B) ≤ Real.exp (A' * x ^ B) := Real.exp_le_exp.mpr hAx_le
  have hscale : Real.exp (A * x ^ B) ≤ (N : ℝ) := le_trans hexp_le hscale'
  have h12_le_exp : (12 : ℝ) ≤ Real.exp (A' * x ^ B) := by linarith
  have hscale_div : ∀ M : ℕ, N ≤ 12 * M → (N : ℝ) / Real.exp (A' * x ^ B) ≤ (M : ℝ) := by
    intro M hNM
    rw [div_le_iff₀ hE_pos]
    have hNM_R : (N : ℝ) ≤ 12 * (M : ℝ) := by exact_mod_cast hNM
    have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    calc
      (N : ℝ) ≤ (M : ℝ) * 12 := by linarith
      _ ≤ (M : ℝ) * Real.exp (A' * x ^ B) := mul_le_mul_of_nonneg_left h12_le_exp hM0
  have hxB : x ≤ x ^ B := by
    simpa using Real.rpow_le_rpow_of_exponent_le hx1 hB
  have h2x : 2 * x ≤ A' * x ^ B := by
    calc 2 * x ≤ 2 * x ^ B := by linarith
         _ ≤ A' * x ^ B := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hratio : (4 * (N : ℝ) / S.card) ^ 2 ≤ (N : ℝ) := by
    apply le_trans _ hscale'
    calc
      _ = Real.exp (2 * x) := by
        rw [show (2 : ℝ) * x = x + x by ring, Real.exp_add, Real.exp_log (by linarith : 0 < 4 * (N : ℝ) / S.card), pow_two]
      _ ≤ _ := Real.exp_le_exp.mpr h2x
  have hsq : 16 * N ≤ S.card ^ 2 := by
    rw [div_pow, div_le_iff₀ (pow_pos hSposR 2)] at hratio
    have hNpos : 0 < (N : ℝ) := by linarith
    have hreal : (16 : ℝ) * N ≤ (S.card : ℝ) ^ 2 := by
      apply le_of_mul_le_mul_left (a := (N : ℝ)) _ hNpos
      nlinarith only [hratio]
    exact_mod_cast hreal
  have hcard : 2 ≤ S.card := by
    by_contra! h
    have he : S.card = 1 := by omega
    rw [he] at hsq
    omega
  by_cases hex : ∃ r < 6, (1 + c0) * ((S.card : ℝ) / N) * (((N - r) / 6 : ℕ) : ℝ) ≤
      (((Finset.Icc 1 ((N - r) / 6)).filter (fun j => r + 6 * j ∈ S)).card : ℝ)
  · obtain ⟨r, hr, hinc⟩ := hex
    refine ⟨r, 6, (N - r) / 6, by decide, by omega, ?_, hscale_div _ (by omega), hinc⟩
    intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · push Not at hex
    obtain ⟨a, d, M, hd, hM, hI, hlen, hinc⟩ :=
      hstep N S hN hsub hfree hpos hdens hscale hthird hlo hmod hmodlo hsq hex
        (h1 k N S hk (by omega) hsub hfree hcard)
    exact ⟨a, d, M, hd, hM, hI,
      (div_le_div_of_nonneg_left (Nat.cast_nonneg N) (Real.exp_pos _) hexp_le).trans hlen, hinc⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R4_H2_R1
