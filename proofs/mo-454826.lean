import OMAStatements.S_mo_454826

open OMA.S_mo_454826

lemma lemA (H : ℝ) (h0 : 0 < H) (_h1 : H < 1) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ρ ^ (2 * H) + 1 - (1 - ρ) ^ (2 * H) ≤ 2 * ρ ^ H * (ρ ^ H + H * ρ ^ (1 - H)) := by
  have e1 : ρ ^ (2 * H) = ρ ^ H * ρ ^ H := by
    rw [← Real.rpow_add hρ0]; ring_nf
  have e2 : ρ ^ H * ρ ^ (1 - H) = ρ := by
    rw [← Real.rpow_add hρ0]; simp
  have e3 : 2 * ρ ^ H * (ρ ^ H + H * ρ ^ (1 - H)) = 2 * ρ ^ (2 * H) + 2 * H * ρ := by
    rw [e1]; linear_combination (2 * H) * e2
  rw [e3]
  have hp : 0 ≤ ρ ^ (2 * H) := Real.rpow_nonneg hρ0.le _
  rcases le_or_gt (2 * H) 1 with h | h
  · have h4 := Real.rpow_add_le_add_rpow hρ0.le (by linarith : (0:ℝ) ≤ 1 - ρ)
      (by linarith : (0:ℝ) ≤ 2 * H) h
    have h3 : ρ + (1 - ρ) = 1 := by ring
    rw [h3, Real.one_rpow] at h4
    nlinarith
  · have h4 := one_add_mul_self_le_rpow_one_add (s := -ρ) (by linarith) (p := 2 * H) h.le
    rw [show (1:ℝ) + -ρ = 1 - ρ by ring] at h4
    nlinarith

lemma lemB (H : ℝ) (h0 : 0 < H) (h1 : H < 1) (ρ s : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hs : 0 < s) :
    (ρ * s) ^ (2 * H) + s ^ (2 * H) - |ρ * s - s| ^ (2 * H) ≤
      2 * (ρ * s) ^ H * s ^ H * (ρ ^ H + H * ρ ^ (1 - H)) := by
  have h1' : |ρ * s - s| = (1 - ρ) * s := by
    rw [abs_of_neg (by nlinarith)]; ring
  have hs2 : s ^ (2 * H) = s ^ H * s ^ H := by
    rw [← Real.rpow_add hs]; ring_nf
  rw [h1']
  simp only [Real.mul_rpow hρ0.le hs.le, Real.mul_rpow (by linarith : (0:ℝ) ≤ 1 - ρ) hs.le]
  rw [hs2]
  have A := lemA H h0 h1 ρ hρ0 hρ1
  have hh : 0 ≤ s ^ H * s ^ H := by positivity
  have := mul_le_mul_of_nonneg_left A hh
  nlinarith

lemma lemC (H D η : ℝ) (h0 : 0 < H) (h1 : H < 1) (t s : ℝ) (ht : 0 < t) (hts : t < s)
    (hf : (t / s) ^ H + H * (t / s) ^ (1 - H) < η) :
    (t ^ H)⁻¹ * (s ^ H)⁻¹ *
      ((1 / 2) * (t ^ (2 * H) + s ^ (2 * H) - |t - s| ^ (2 * H)) + D * t ^ H * s ^ H)
      ≤ η + D := by
  have hs : 0 < s := ht.trans hts
  have hρ0 : 0 < t / s := div_pos ht hs
  have hρ1 : t / s < 1 := (div_lt_one hs).2 hts
  have hteq : t = t / s * s := by field_simp
  have B := lemB H h0 h1 (t / s) s hρ0 hρ1 hs
  rw [← hteq] at B
  have hp : 0 < t ^ H := Real.rpow_pos_of_pos ht _
  have hq : 0 < s ^ H := Real.rpow_pos_of_pos hs _
  have e : (t ^ H)⁻¹ * (s ^ H)⁻¹ *
      ((1 / 2) * (t ^ (2 * H) + s ^ (2 * H) - |t - s| ^ (2 * H)) + D * t ^ H * s ^ H) =
      (t ^ (2 * H) + s ^ (2 * H) - |t - s| ^ (2 * H)) / (2 * (t ^ H * s ^ H)) + D := by
    field_simp
  rw [e]
  have : (t ^ (2 * H) + s ^ (2 * H) - |t - s| ^ (2 * H)) / (2 * (t ^ H * s ^ H)) ≤
      (t / s) ^ H + H * (t / s) ^ (1 - H) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_454826.main := by
  intro H h0 h1 D hpd
  by_contra hD
  push Not at hD
  have hη : 0 < -D / 2 := by linarith
  have hc : Continuous (fun ρ : ℝ => ρ ^ H + H * ρ ^ (1 - H)) :=
    (Real.continuous_rpow_const h0.le).add
      (continuous_const.mul (Real.continuous_rpow_const (by linarith)))
  have hf0 : (0:ℝ) ^ H + H * (0:ℝ) ^ (1 - H) = 0 := by
    simp [Real.zero_rpow h0.ne', Real.zero_rpow (by linarith : (1 - H) ≠ 0)]
  have hev : ∀ᶠ ρ in nhds (0:ℝ), ρ ^ H + H * ρ ^ (1 - H) < -D / 2 := by
    have := hc.tendsto 0
    rw [hf0] at this
    exact this.eventually (gt_mem_nhds hη)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hev
  set L : ℝ := 2 / δ + 2 with hL
  have hL1 : 1 < L := by
    have : 0 < 2 / δ := by positivity
    linarith
  have hL0 : 0 < L := by linarith
  have hLδ : 1 / L < δ := by
    rw [div_lt_iff₀ hL0, hL]
    have : δ * (2 / δ) = 2 := by field_simp
    nlinarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 + D) / (-D))
  have hn' : 2 + D < n * (-D) := by
    rw [div_lt_iff₀ (by linarith)] at hn
    exact hn
  set m : ℕ := n + 1 with hm
  have hmpos : (0:ℝ) < m := by positivity
  have hmn : (n : ℝ) ≤ m := by rw [hm]; push_cast; linarith
  have key := hpd m (fun i => L ^ (i : ℕ)) (fun i => ((L ^ (i : ℕ)) ^ H)⁻¹)
    (fun i => (pow_pos hL0 _).le)
  -- pointwise bound
  have hterm : ∀ i j : Fin m,
      ((L ^ (i : ℕ)) ^ H)⁻¹ * ((L ^ (j : ℕ)) ^ H)⁻¹ *
        ((1 / 2) * ((L ^ (i : ℕ)) ^ (2 * H) + (L ^ (j : ℕ)) ^ (2 * H)
          - |L ^ (i : ℕ) - L ^ (j : ℕ)| ^ (2 * H))
          + D * (L ^ (i : ℕ)) ^ H * (L ^ (j : ℕ)) ^ H)
      ≤ D / 2 + (if i = j then (1 + D / 2) else 0) := by
    intro i j
    have hratio : ∀ a b : ℕ, a < b → (L ^ a) / (L ^ b) < δ := by
      intro a b hab
      have h1 : L ^ (a + 1) ≤ L ^ b := pow_le_pow_right₀ hL1.le hab
      have h2 : (L ^ a) / (L ^ b) ≤ 1 / L := by
        rw [div_le_div_iff₀ (pow_pos hL0 _) hL0]
        calc L ^ a * L = L ^ (a + 1) := by ring
          _ ≤ L ^ b := h1
          _ = 1 * L ^ b := by ring
      linarith
    rcases lt_trichotomy i j with h | h | h
    · have hij : i ≠ j := ne_of_lt h
      rw [if_neg hij]
      have hlt : (i : ℕ) < (j : ℕ) := Fin.lt_def.1 h
      have hr := hratio _ _ hlt
      have hpos : 0 < L ^ (i : ℕ) := pow_pos hL0 _
      have hlt2 : L ^ (i : ℕ) < L ^ (j : ℕ) := pow_lt_pow_right₀ hL1 hlt
      have hmem : (L ^ (i : ℕ) / L ^ (j : ℕ)) ^ H + H * (L ^ (i : ℕ) / L ^ (j : ℕ)) ^ (1 - H)
          < -D / 2 := by
        apply hδ'
        rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hpos (pow_pos hL0 _))]
        exact hr
      have := lemC H D (-D / 2) h0 h1 _ _ hpos hlt2 hmem
      linarith
    · subst h
      rw [if_pos rfl]
      have hpos : 0 < L ^ (i : ℕ) := pow_pos hL0 _
      have hp : 0 < (L ^ (i : ℕ)) ^ H := Real.rpow_pos_of_pos hpos _
      have e2 : (L ^ (i : ℕ)) ^ (2 * H) = (L ^ (i : ℕ)) ^ H * (L ^ (i : ℕ)) ^ H := by
        rw [← Real.rpow_add hpos]; ring_nf
      rw [sub_self, abs_zero, Real.zero_rpow (by linarith), e2]
      have : ((L ^ (i : ℕ)) ^ H)⁻¹ * ((L ^ (i : ℕ)) ^ H)⁻¹ *
        (1 / 2 * ((L ^ (i : ℕ)) ^ H * (L ^ (i : ℕ)) ^ H + (L ^ (i : ℕ)) ^ H * (L ^ (i : ℕ)) ^ H
          - 0) + D * (L ^ (i : ℕ)) ^ H * (L ^ (i : ℕ)) ^ H) = 1 + D := by
        field_simp
        ring
      rw [this]
      linarith
    · have hij : i ≠ j := ne_of_gt h
      rw [if_neg hij]
      have hlt : (j : ℕ) < (i : ℕ) := Fin.lt_def.1 h
      have hr := hratio _ _ hlt
      have hpos : 0 < L ^ (j : ℕ) := pow_pos hL0 _
      have hlt2 : L ^ (j : ℕ) < L ^ (i : ℕ) := pow_lt_pow_right₀ hL1 hlt
      have hmem : (L ^ (j : ℕ) / L ^ (i : ℕ)) ^ H + H * (L ^ (j : ℕ) / L ^ (i : ℕ)) ^ (1 - H)
          < -D / 2 := by
        apply hδ'
        rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hpos (pow_pos hL0 _))]
        exact hr
      have := lemC H D (-D / 2) h0 h1 _ _ hpos hlt2 hmem
      have e : ((L ^ (i : ℕ)) ^ H)⁻¹ * ((L ^ (j : ℕ)) ^ H)⁻¹ *
          (1 / 2 * ((L ^ (i : ℕ)) ^ (2 * H) + (L ^ (j : ℕ)) ^ (2 * H)
            - |L ^ (i : ℕ) - L ^ (j : ℕ)| ^ (2 * H))
            + D * (L ^ (i : ℕ)) ^ H * (L ^ (j : ℕ)) ^ H) =
          ((L ^ (j : ℕ)) ^ H)⁻¹ * ((L ^ (i : ℕ)) ^ H)⁻¹ *
          (1 / 2 * ((L ^ (j : ℕ)) ^ (2 * H) + (L ^ (i : ℕ)) ^ (2 * H)
            - |L ^ (j : ℕ) - L ^ (i : ℕ)| ^ (2 * H))
            + D * (L ^ (j : ℕ)) ^ H * (L ^ (i : ℕ)) ^ H) := by
        rw [abs_sub_comm (L ^ (i : ℕ))]; ring
      rw [e]
      linarith
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m)))
    (fun i _ => Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m)))
      (fun j _ => hterm i j))
  have hcalc : ∑ i : Fin m, ∑ j : Fin m, (D / 2 + (if i = j then (1 + D / 2) else 0))
      = m * m * (D / 2) + m * (1 + D / 2) := by
    simp [Finset.sum_add_distrib]
    ring
  rw [hcalc] at hsum
  have hneg : (m : ℝ) * m * (D / 2) + m * (1 + D / 2) < 0 := by
    have h5 : (m : ℝ) * (-D) ≥ n * (-D) := by nlinarith
    have h6 : (m : ℝ) * (D / 2) + (1 + D / 2) < 0 := by nlinarith
    nlinarith
  linarith
