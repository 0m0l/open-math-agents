import OMAReductions.R_opg_quartic_rationally_derived_polynomials_R1

open OMA.S_opg_quartic_rationally_derived_polynomials Polynomial

namespace OMA.Proof_quartic_H1

private lemma no_rat_sol_six (u v : ℚ) : u ^ 2 + u * v + v ^ 2 ≠ 6 := by
  classical
  intro huv
  let d : ℕ := u.den * v.den
  let a : ℤ := u.num * (v.den : ℤ)
  let b : ℤ := v.num * (u.den : ℤ)
  have hd_pos : 0 < d := Nat.mul_pos u.pos v.pos
  have hu_den : (u.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr u.den_nz
  have hv_den : (v.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr v.den_nz
  have hq : (a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + (b : ℚ) ^ 2 = 6 * (d : ℚ) ^ 2 := by
    have h1 : ((u.num : ℚ) / (u.den : ℚ)) ^ 2 +
        ((u.num : ℚ) / (u.den : ℚ)) * ((v.num : ℚ) / (v.den : ℚ)) +
        ((v.num : ℚ) / (v.den : ℚ)) ^ 2 = 6 := by
      rwa [Rat.num_div_den, Rat.num_div_den]
    have h2 : ((u.num : ℚ) * (v.den : ℚ)) ^ 2 +
        ((u.num : ℚ) * (v.den : ℚ)) * ((v.num : ℚ) * (u.den : ℚ)) +
        ((v.num : ℚ) * (u.den : ℚ)) ^ 2 = 6 * ((u.den : ℚ) * (v.den : ℚ)) ^ 2 := by
      field_simp [hu_den, hv_den] at h1
      linarith
    simpa [a, b, d] using h2
  have hint : a ^ 2 + a * b + b ^ 2 = 6 * (d : ℤ) ^ 2 := by exact_mod_cast hq
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ x y : ℤ, x ^ 2 + x * y + y ^ 2 = 6 * (n : ℤ) ^ 2 :=
    ⟨d, hd_pos, a, b, hint⟩
  let d₀ : ℕ := Nat.find hex
  obtain ⟨hd₀_pos, a₀, b₀, heq⟩ := Nat.find_spec hex
  have ha_mod : a₀ % 2 = 0 ∧ b₀ % 2 = 0 := by
    have hqa : a₀ = 2 * (a₀ / 2) + a₀ % 2 := by omega
    have hqb : b₀ = 2 * (b₀ / 2) + b₀ % 2 := by omega
    have hmod_eq : (a₀ % 2) ^ 2 + (a₀ % 2) * (b₀ % 2) + (b₀ % 2) ^ 2 =
        6 * (d₀ : ℤ) ^ 2 - 2 * (2 * (a₀ / 2) ^ 2 + 2 * (a₀ / 2) * (a₀ % 2) +
          2 * (a₀ / 2) * (b₀ / 2) + (a₀ / 2) * (b₀ % 2) + (a₀ % 2) * (b₀ / 2) +
          2 * (b₀ / 2) ^ 2 + 2 * (b₀ / 2) * (b₀ % 2)) := by
      have heq' : (2 * (a₀ / 2) + a₀ % 2) ^ 2 +
          (2 * (a₀ / 2) + a₀ % 2) * (2 * (b₀ / 2) + b₀ % 2) +
          (2 * (b₀ / 2) + b₀ % 2) ^ 2 = 6 * (d₀ : ℤ) ^ 2 := by
        rw [← hqa, ← hqb]
        exact heq
      linarith
    have hra : a₀ % 2 = 0 ∨ a₀ % 2 = 1 := by omega
    have hrb : b₀ % 2 = 0 ∨ b₀ % 2 = 1 := by omega
    rcases hra with ha0 | ha1 <;> rcases hrb with hb0 | hb1
    · exact ⟨ha0, hb0⟩
    · rw [ha0, hb1] at hmod_eq; omega
    · rw [ha1, hb0] at hmod_eq; omega
    · rw [ha1, hb1] at hmod_eq; omega
  let a₁ : ℤ := a₀ / 2
  let b₁ : ℤ := b₀ / 2
  have ha₀ : a₀ = 2 * a₁ := by omega
  have hb₀ : b₀ = 2 * b₁ := by omega
  have hhalf : 2 * (a₁ ^ 2 + a₁ * b₁ + b₁ ^ 2) = 3 * (d₀ : ℤ) ^ 2 := by
    rw [ha₀, hb₀] at heq
    linarith
  have hd_even : d₀ % 2 = 0 := by
    by_contra hodd
    have hd1 : d₀ % 2 = 1 := by omega
    have hd_eq : (d₀ : ℤ) = 2 * ((d₀ / 2 : ℕ) : ℤ) + 1 := by omega
    rw [hd_eq] at hhalf
    have hodd_sq : 3 * (2 * ((d₀ / 2 : ℕ) : ℤ) + 1) ^ 2 =
        2 * (6 * ((d₀ / 2 : ℕ) : ℤ) ^ 2 + 6 * ((d₀ / 2 : ℕ) : ℤ) + 1) + 1 := by ring
    omega
  let d₁ : ℕ := d₀ / 2
  have hd₀_eq : (d₀ : ℤ) = 2 * (d₁ : ℤ) := by omega
  have hd₁_pos : 0 < d₁ := by omega
  have hd₁_lt : d₁ < d₀ := by omega
  have hnext : a₁ ^ 2 + a₁ * b₁ + b₁ ^ 2 = 6 * (d₁ : ℤ) ^ 2 := by
    rw [hd₀_eq] at hhalf
    linarith
  exact Nat.find_min hex hd₁_lt ⟨hd₁_pos, a₁, b₁, hnext⟩

private lemma quartic_expand_zero {p : ℚ[X]} (hm : p.Monic) (hdeg : p.natDegree = 4)
    (h3 : p.coeff 3 = 0) (h0 : p.coeff 0 = 0) :
    p = X ^ 4 + C (p.coeff 2) * X ^ 2 + C (p.coeff 1) * X := by
  ext n
  rcases n with _ | _ | _ | _ | _ | n
  · simp [coeff_X_pow, h0]
  · simp [coeff_X_pow]
  · simp [coeff_X_pow]
  · simp [coeff_X_pow, h3]
  · simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X]
    have h4 : p.coeff 4 = 1 := by rw [← hdeg, ← leadingCoeff, hm.leadingCoeff]
    norm_num [h4]
  · have hp0 : p.coeff (n + 5) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hp0]
    simp [coeff_X_pow]

end OMA.Proof_quartic_H1

theorem OMA.solution : OMA.R_opg_quartic_rationally_derived_polynomials_R1.H1 := by
  rintro ⟨p, hm, hdeg, h3, h1, h0, hcard, hrd⟩
  set a := p.coeff 2
  set b := p.coeff 1
  have hp : p = X ^ 4 + C a * X ^ 2 + C b * X :=
    OMA.Proof_quartic_H1.quartic_expand_zero hm hdeg h3 h0
  have hp_ne : p ≠ 0 := hm.ne_zero
  have hder2 : (derivative^[2]) p = C 12 * X ^ 2 + C (2 * a) := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hp]
    ext n
    simp only [derivative_add, derivative_mul, derivative_C, derivative_X_pow, derivative_X,
      zero_mul, zero_add, mul_one, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
    rcases n with _ | _ | _ | _ | n <;> simp <;> ring
  have hder2_ne : (derivative^[2]) p ≠ 0 := by
    intro hz
    have hc2 := congrArg (fun f : ℚ[X] => f.coeff 2) hz
    rw [hder2] at hc2
    norm_num [coeff_X_pow, coeff_C] at hc2
  have hsp2 : ((derivative^[2]) p).Splits := hrd 2 hder2_ne
  rw [hder2] at hsp2
  have hdeg2 : (C 12 * X ^ 2 + C (2 * a)).natDegree = 2 := by compute_degree!
  have hdeg2_ne : (C 12 * X ^ 2 + C (2 * a)).degree ≠ 0 := by
    rw [degree_eq_natDegree (by intro hz; rw [hz, natDegree_zero] at hdeg2; omega), hdeg2]
    decide
  obtain ⟨t, ht⟩ := Splits.exists_eval_eq_zero hsp2 hdeg2_ne
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at ht
  have ha : a = -6 * t ^ 2 := by linarith
  have herase_card : 2 ≤ (p.roots.toFinset.erase 0).card := by
    have hle := Finset.card_erase_le (s := p.roots.toFinset) (a := (0 : ℚ))
    have hpred : p.roots.toFinset.card - 1 ≤ (p.roots.toFinset.erase 0).card :=
      Finset.pred_card_le_card_erase
    omega
  obtain ⟨r₁, hr₁, r₂, hr₂, hrne⟩ := Finset.one_lt_card.mp (by omega : 1 < (p.roots.toFinset.erase 0).card)
  have hr₁_ne0 : r₁ ≠ 0 := (Finset.mem_erase.mp hr₁).1
  have hr₂_ne0 : r₂ ≠ 0 := (Finset.mem_erase.mp hr₂).1
  have hr₁_eval : p.eval r₁ = 0 :=
    (mem_roots hp_ne).mp (Multiset.mem_toFinset.mp (Finset.mem_erase.mp hr₁).2)
  have hr₂_eval : p.eval r₂ = 0 :=
    (mem_roots hp_ne).mp (Multiset.mem_toFinset.mp (Finset.mem_erase.mp hr₂).2)
  rw [hp] at hr₁_eval hr₂_eval
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at hr₁_eval hr₂_eval
  have hr₁_cub : r₁ ^ 3 + a * r₁ + b = 0 := by
    have hmul : r₁ * (r₁ ^ 3 + a * r₁ + b) = 0 := by linarith [show r₁ * (r₁ ^ 3 + a * r₁ + b) = r₁ ^ 4 + a * r₁ ^ 2 + b * r₁ by ring]
    exact (mul_eq_zero.mp hmul).resolve_left hr₁_ne0
  have hr₂_cub : r₂ ^ 3 + a * r₂ + b = 0 := by
    have hmul : r₂ * (r₂ ^ 3 + a * r₂ + b) = 0 := by linarith [show r₂ * (r₂ ^ 3 + a * r₂ + b) = r₂ ^ 4 + a * r₂ ^ 2 + b * r₂ by ring]
    exact (mul_eq_zero.mp hmul).resolve_left hr₂_ne0
  have hdiff : (r₁ - r₂) * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2 + a) = 0 := by
    have hsub : (r₁ ^ 3 + a * r₁ + b) - (r₂ ^ 3 + a * r₂ + b) = 0 := by linarith
    linarith [show (r₁ - r₂) * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2 + a) =
      (r₁ ^ 3 + a * r₁ + b) - (r₂ ^ 3 + a * r₂ + b) by ring]
  have hquad : r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2 + a = 0 :=
    (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hrne)
  rw [ha] at hquad
  by_cases ht0 : t = 0
  · subst ht0
    have : (2 * r₁ + r₂) ^ 2 + 3 * r₂ ^ 2 = 0 := by nlinarith
    have : r₂ ^ 2 = 0 := by nlinarith
    exact hr₂_ne0 (sq_eq_zero_iff.mp this)
  · exact OMA.Proof_quartic_H1.no_rat_sol_six (r₁ / t) (r₂ / t) (by field_simp [ht0]; linarith)
