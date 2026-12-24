import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1


private lemma isAPOfLengthFree_iff {k : ℕ} (hk : 2 ≤ k) (S : Set ℕ) :
    S.IsAPOfLengthFree k ↔ ∀ a d : ℕ, 0 < d → ¬ ∀ i < k, a + i * d ∈ S := by
  constructor
  · intro h a d hd hall
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro i j hij
      have : i * d = j * d := by simpa using hij
      exact Nat.eq_of_mul_eq_mul_right hd this
    have hAP : Set.IsAPOfLength
        (((Finset.range k).image (fun i => a + i * d) : Finset ℕ) : Set ℕ) (k : ℕ∞) := by
      refine ⟨a, d, ?_, ?_⟩
      · show Set.encard _ = _
        rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hinj,
          Finset.card_range]
      · ext x
        simp [smul_eq_mul]
    have hsub : (((Finset.range k).image (fun i => a + i * d) : Finset ℕ) : Set ℕ) ⊆ S := by
      intro x hx
      simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact hall i hi
    have h1 : (k : ℕ∞) ≤ 1 := h _ hsub hAP
    have h2 : k ≤ 1 := by exact_mod_cast h1
    omega
  · intro h t ht hAP
    exfalso
    obtain ⟨a, d, hcard, heq⟩ := hAP
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      have ht1 : t = {a} := by
        rw [heq]
        ext x
        constructor
        · rintro ⟨n, -, rfl⟩
          simp
        · intro hx
          have hx' : x = a := hx
          exact ⟨0, by exact_mod_cast (by omega : 0 < k), by simp [hx']⟩
      rw [ht1] at hcard
      simp at hcard
      have : k = 1 := by exact_mod_cast hcard.symm
      omega
    · apply h a d hd
      intro i hi
      apply ht
      rw [heq]
      exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1.H1 := by
  constructor
  · intro a d M S hd hfree
    change (((Finset.Icc 1 M).filter (fun i => a + (i - 1) * d ∈ S) : Finset ℕ) : Set ℕ).IsAPOfLengthFree ((4 : ℕ) : ℕ∞)
    rw [isAPOfLengthFree_iff (by norm_num : 2 ≤ 4)]
    intro x e he hcont
    have hfree' := (isAPOfLengthFree_iff (by norm_num : 2 ≤ 4) S).mp hfree
    apply hfree' (a + (x - 1) * d) (e * d) (Nat.mul_pos he hd)
    intro i hi
    have hmem : x + i * e ∈ (((Finset.Icc 1 M).filter
        (fun i => a + (i - 1) * d ∈ S) : Finset ℕ) : Set ℕ) := hcont i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hmem
    have hxmem : x ∈ (((Finset.Icc 1 M).filter
        (fun i => a + (i - 1) * d ∈ S) : Finset ℕ) : Set ℕ) := by
      simpa using hcont 0 (by norm_num)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hxmem
    have hx1 : 1 ≤ x := hxmem.1.1
    have harith : x - 1 + i * e = x + i * e - 1 := by omega
    have hval : a + (x - 1) * d + i * (e * d) = a + (x + i * e - 1) * d := by
      rw [← harith]
      ring
    rw [hval]
    exact hmem.2
  · intro α ν c₁ L u p hα hαν hν hc₁ hL hu1 hup_le hcu
    let β : ℝ := 1 - ν + α
    have hβ0 : 0 < β := by dsimp [β]; linarith
    have hβ1 : β < 1 := by dsimp [β]; linarith
    have hp1 : 1 ≤ p := hu1.trans hup_le
    have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
    have hppos : 0 ≤ p := hp0.le
    have hupos : 0 ≤ u := by linarith
    have hterm : 0 < c₁ * p ^ ν :=
      mul_pos hc₁ (Real.rpow_pos_of_pos hp0 ν)
    have hup : u < p := by linarith
    have hdiffpos : 0 < p - u := sub_pos.mpr hup
    have hconc : ConcaveOn ℝ (Set.Ici 0) (fun x : ℝ => x ^ β) :=
      Real.concaveOn_rpow hβ0.le hβ1.le
    have hderiv : DifferentiableAt ℝ (fun x : ℝ => x ^ β) p :=
      (Real.hasDerivAt_rpow_const (Or.inl hp0.ne')).differentiableAt
    have hslope := hconc.deriv_le_slope (by exact hupos) (by exact hppos) hup hderiv
    have hslope' : β * p ^ (β - 1) ≤ (p ^ β - u ^ β) / (p - u) := by
      simpa [Real.deriv_rpow_const, slope_def_field] using hslope
    have hdiff_ge : β * p ^ (β - 1) * (p - u) ≤ p ^ β - u ^ β := by
      have h := mul_le_mul_of_nonneg_right hslope' hdiffpos.le
      rwa [div_mul_cancel₀ _ hdiffpos.ne'] at h
    have hc_le : c₁ * p ^ ν ≤ p - u := by linarith
    have hpow_alpha : p ^ α = p ^ ν * p ^ (β - 1) := by
      rw [← Real.rpow_add hp0]
      congr 1
      dsimp [β]
      ring
    have hbeta_c1_alpha : β * c₁ * p ^ α ≤ p ^ β - u ^ β := by
      calc
        β * c₁ * p ^ α = β * (c₁ * p ^ ν) * p ^ (β - 1) := by
          rw [hpow_alpha]
          ring
        _ ≤ β * (p - u) * p ^ (β - 1) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_le hβ0.le)
            (Real.rpow_nonneg hppos _)
        _ = β * p ^ (β - 1) * (p - u) := by ring
        _ ≤ p ^ β - u ^ β := hdiff_ge
    have hden : 0 < β * c₁ := mul_pos hβ0 hc₁
    have hmul := mul_le_mul_of_nonneg_left hbeta_c1_alpha hL.le
    calc
      L * p ^ α = (L * (β * c₁ * p ^ α)) / (β * c₁) := by
        field_simp [hden.ne']
      _ ≤ (L * (p ^ β - u ^ β)) / (β * c₁) :=
        div_le_div_of_nonneg_right hmul hden.le
      _ = (L / (β * c₁)) * (p ^ β - u ^ β) := by ring
      _ = (L / ((1 - ν + α) * c₁)) * (p ^ (1 - ν + α) - u ^ (1 - ν + α)) := by
        dsimp [β]

