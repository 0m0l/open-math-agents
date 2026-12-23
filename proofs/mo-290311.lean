import OMAStatements.S_mo_290311

open OMA.S_mo_290311

private noncomputable def eChar (p : ℕ) (x : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (p : ℂ))

private lemma eChar_add (p : ℕ) [NeZero p] (x y : ZMod p) :
    eChar p (x + y) = eChar p x * eChar p y := by
  unfold eChar
  rw [← Complex.exp_add]
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hval : ((x + y).val : ℂ) = (x.val : ℂ) + (y.val : ℂ) -
      (((x.val + y.val) / p : ℕ) : ℂ) * (p : ℂ) := by
    have h1 : (x + y).val = (x.val + y.val) % p := ZMod.val_add x y
    have h2 : (x.val + y.val) % p + p * ((x.val + y.val) / p) = x.val + y.val :=
      Nat.mod_add_div (x.val + y.val) p
    have h3 : ((x + y).val : ℂ) + (p : ℂ) * (((x.val + y.val) / p : ℕ) : ℂ) =
        (x.val : ℂ) + (y.val : ℂ) := by
      exact_mod_cast (by rw [h1]; exact h2)
    linear_combination h3
  have hexp :
      2 * Real.pi * Complex.I * ((x + y).val : ℂ) / (p : ℂ) =
      (2 * Real.pi * Complex.I * (x.val : ℂ) / (p : ℂ) +
       2 * Real.pi * Complex.I * (y.val : ℂ) / (p : ℂ)) +
      ((-(((x.val + y.val) / p : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hval]
    have hneg : ((-(((x.val + y.val) / p : ℕ) : ℤ) : ℤ) : ℂ) =
        -((((x.val + y.val) / p : ℕ) : ℂ)) := by
      rw [Int.cast_neg, Int.cast_natCast]
    rw [hneg]
    field_simp [hp]
    ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma eChar_zero (p : ℕ) : eChar p 0 = 1 := by
  unfold eChar
  simp

private lemma eChar_conj (p : ℕ) [NeZero p] (x : ZMod p) :
    starRingEnd ℂ (eChar p x) = eChar p (-x) := by
  have h1 : eChar p x * eChar p (-x) = 1 := by
    rw [← eChar_add, add_neg_cancel, eChar_zero]
  have hnorm : ‖eChar p x‖ = 1 := by
    unfold eChar
    have : 2 * Real.pi * Complex.I * (x.val : ℂ) / (p : ℂ) =
        ((2 * Real.pi * (x.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have h2 : eChar p x * starRingEnd ℂ (eChar p x) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  have hne : eChar p x ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
  exact mul_left_cancel₀ hne (h2.trans h1.symm)

private lemma eChar_ne_one_of_ne_zero (p : ℕ) [Fact p.Prime] {x : ZMod p} (hx : x ≠ 0) :
    eChar p x ≠ 1 := by
  unfold eChar
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hval : (x.val : ℂ) = (k : ℂ) * (p : ℂ) := by
    have : 2 * Real.pi * Complex.I * ((x.val : ℂ) / (p : ℂ)) =
        2 * Real.pi * Complex.I * (k : ℂ) := by
      calc 2 * Real.pi * Complex.I * ((x.val : ℂ) / (p : ℂ))
          = 2 * Real.pi * Complex.I * (x.val : ℂ) / (p : ℂ) := by ring
        _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
        _ = 2 * Real.pi * Complex.I * (k : ℂ) := by ring
    have hdiv : (x.val : ℂ) / (p : ℂ) = (k : ℂ) := mul_left_cancel₀ hpi this
    exact (div_eq_iff hp).mp hdiv
  have hval_int : (x.val : ℤ) = k * (p : ℤ) := by
    exact_mod_cast hval
  have hpos : 0 < x.val := Nat.pos_of_ne_zero (fun h0 => hx ((ZMod.val_eq_zero x).mp h0))
  have hlt : x.val < p := ZMod.val_lt x
  have hk_pos : 0 < k := by
    by_contra hk0
    push_neg at hk0
    have : k * (p : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk0 (Nat.cast_nonneg p)
    omega
  have : (p : ℤ) ≤ k * (p : ℤ) := by nlinarith
  omega

private lemma sum_eChar (p : ℕ) [Fact p.Prime] (a : ZMod p) :
    ∑ x : ZMod p, eChar p (a * x) = if a = 0 then (p : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [eChar_zero, ZMod.card]
  · rw [if_neg ha]
    have hmul : eChar p a * ∑ x : ZMod p, eChar p (a * x) = ∑ x : ZMod p, eChar p (a * x) := by
      rw [Finset.mul_sum]
      have h1 : ∀ x : ZMod p, eChar p a * eChar p (a * x) = eChar p (a * (x + 1)) := by
        intro x
        rw [← eChar_add]
        ring_nf
      simp_rw [h1]
      exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod p)) _ _ (fun _ => rfl)
    have hne : eChar p a - 1 ≠ 0 := sub_ne_zero.mpr (eChar_ne_one_of_ne_zero p ha)
    have h0 : (eChar p a - 1) * ∑ x : ZMod p, eChar p (a * x) = 0 := by
      linear_combination hmul
    exact (mul_eq_zero.mp h0).resolve_left hne

private lemma kloosterman_eq_sum_eChar (p : ℕ) [NeZero p] (a b : ZMod p) :
    kloosterman p a b = ∑ r : ZMod p, if r = 0 then 0 else eChar p (a * r + b * r⁻¹) := by
  rfl

private lemma kloosterman_one_zero (p : ℕ) [Fact p.Prime] :
    kloosterman p 1 0 = -1 := by
  rw [kloosterman_eq_sum_eChar]
  have h1 : ∑ r : ZMod p, eChar p (1 * r) = 0 := by
    rw [sum_eChar]
    simp
  have hsplit : ∑ r : ZMod p, eChar p (1 * r) =
      eChar p (1 * 0) + ∑ r ∈ Finset.univ.erase (0 : ZMod p), eChar p (1 * r) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
  have hite : ∑ r : ZMod p, (if r = 0 then (0 : ℂ) else eChar p (1 * r + 0 * r⁻¹)) =
      ∑ r ∈ Finset.univ.erase (0 : ZMod p), eChar p (1 * r) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    simp only [ite_true, zero_add]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr0 : r ≠ 0 := (Finset.mem_erase.mp hr).1
    simp [hr0]
  rw [hite]
  have h2 : ∑ r ∈ Finset.univ.erase (0 : ZMod p), eChar p (1 * r) = -eChar p (1 * 0) := by
    linear_combination h1 - hsplit
  rw [h2, mul_zero, eChar_zero]

private lemma second_moment_kloosterman (p : ℕ) [Fact p.Prime] :
    ∑ b : ZMod p, (‖kloosterman p 1 b‖ ^ 2 : ℂ) = (p : ℂ) * ((p : ℂ) - 1) := by
  have hterm : ∀ b : ZMod p, (‖kloosterman p 1 b‖ ^ 2 : ℂ) =
      kloosterman p 1 b * starRingEnd ℂ (kloosterman p 1 b) := by
    intro b
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; rfl
  simp_rw [hterm, kloosterman_eq_sum_eChar]
  have hconj : ∀ b : ZMod p,
      starRingEnd ℂ (∑ s : ZMod p, if s = 0 then (0 : ℂ) else eChar p (1 * s + b * s⁻¹)) =
      ∑ s : ZMod p, if s = 0 then (0 : ℂ) else eChar p (-(1 * s + b * s⁻¹)) := by
    intro b
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs
    · simp
    · exact eChar_conj p _
  simp_rw [hconj]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap : ∀ r : ZMod p,
      ∑ b : ZMod p, ∑ s : ZMod p,
        (if r = 0 then (0 : ℂ) else eChar p (1 * r + b * r⁻¹)) *
        (if s = 0 then (0 : ℂ) else eChar p (-(1 * s + b * s⁻¹))) =
      ∑ s : ZMod p, ∑ b : ZMod p,
        (if r = 0 then (0 : ℂ) else eChar p (1 * r + b * r⁻¹)) *
        (if s = 0 then (0 : ℂ) else eChar p (-(1 * s + b * s⁻¹))) :=
    fun _ => Finset.sum_comm
  simp_rw [hswap]
  have hinner : ∀ r s : ZMod p,
      ∑ b : ZMod p,
        (if r = 0 then (0 : ℂ) else eChar p (1 * r + b * r⁻¹)) *
        (if s = 0 then (0 : ℂ) else eChar p (-(1 * s + b * s⁻¹))) =
      if r = 0 then 0 else if s = r then (p : ℂ) else 0 := by
    intro r s
    by_cases hr : r = 0
    · simp [hr]
    · by_cases hs : s = 0
      · simp [hr, hs, Ne.symm hr]
      · simp only [if_neg hr, if_neg hs]
        have hfac : ∀ b : ZMod p,
            eChar p (1 * r + b * r⁻¹) * eChar p (-(1 * s + b * s⁻¹)) =
            eChar p (r - s) * eChar p ((r⁻¹ - s⁻¹) * b) := by
          intro b
          rw [← eChar_add, ← eChar_add]
          congr 1; ring
        simp_rw [hfac, ← Finset.mul_sum, sum_eChar]
        by_cases hsr : s = r
        · subst hsr
          simp [eChar_zero]
        · have hinv : r⁻¹ - s⁻¹ ≠ 0 := by
            intro h0
            have h1 : r⁻¹ = s⁻¹ := sub_eq_zero.mp h0
            have h2 : r = s := inv_injective h1
            exact hsr h2.symm
          simp [hsr, hinv]
  simp_rw [hinner]
  have hsum : ∑ r : ZMod p, ∑ s : ZMod p, (if r = 0 then (0 : ℂ) else if s = r then (p : ℂ) else 0) =
      ∑ r : ZMod p, if r = 0 then (0 : ℂ) else (p : ℂ) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : r = 0
    · simp [hr]
    · simp [hr]
  rw [hsum]
  have hcard : ∑ r : ZMod p, (if r = 0 then (0 : ℂ) else (p : ℂ)) =
      ((Finset.univ.erase (0 : ZMod p)).card : ℂ) * (p : ℂ) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p))]
    simp only [ite_true, add_zero]
    rw [Finset.sum_congr rfl (fun r hr => if_neg (Finset.mem_erase.mp hr).1)]
    simp [Finset.sum_const]
  rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  rw [Nat.cast_sub hp1]
  push_cast
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290311.main) := by
  intro h
  obtain ⟨C, hC⟩ := h 1 1 one_ne_zero
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (Nat.ceil (C ^ 2) + 3)
  haveI : Fact p.Prime := ⟨hp_prime⟩
  have hbound : ∀ b : ZMod p, b ≠ 0 → ‖kloosterman p 1 b‖ ≤ C := by
    intro b hb
    have h1 := hC p b hb
    have hsum : (∑ t : ZMod p,
        if Polynomial.aeval t (1 : Polynomial ℤ) = 0 then (0 : ℂ)
        else kloosterman p (Polynomial.aeval t (1 : Polynomial ℤ) *
          (Polynomial.aeval t (1 : Polynomial ℤ))⁻¹) b) =
        (p : ℂ) * kloosterman p 1 b := by
      simp [Finset.sum_const, ZMod.card]
    rw [hsum, norm_mul, Complex.norm_natCast] at h1
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
    nlinarith
  have hmom_c := second_moment_kloosterman p
  have hmom : ∑ b : ZMod p, ‖kloosterman p 1 b‖ ^ 2 = (p : ℝ) * ((p : ℝ) - 1) := by
    have hre := congrArg Complex.re hmom_c
    rw [Complex.re_sum] at hre
    have hre_lhs : ∑ b : ZMod p, ((‖kloosterman p 1 b‖ : ℂ) ^ 2).re =
        ∑ b : ZMod p, ‖kloosterman p 1 b‖ ^ 2 := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hre_lhs] at hre
    simpa using hre
  have hsplit : ∑ b : ZMod p, ‖kloosterman p 1 b‖ ^ 2 =
      ‖kloosterman p 1 0‖ ^ 2 + ∑ b ∈ Finset.univ.erase (0 : ZMod p), ‖kloosterman p 1 b‖ ^ 2 :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
  rw [kloosterman_one_zero, norm_neg, norm_one, one_pow] at hsplit
  have hle : ∑ b ∈ Finset.univ.erase (0 : ZMod p), ‖kloosterman p 1 b‖ ^ 2 ≤
      ((p : ℝ) - 1) * C ^ 2 := by
    have h1 : ∑ b ∈ Finset.univ.erase (0 : ZMod p), ‖kloosterman p 1 b‖ ^ 2 ≤
        ∑ _b ∈ Finset.univ.erase (0 : ZMod p), C ^ 2 := by
      refine Finset.sum_le_sum fun b hb => ?_
      have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
      have hnb := hbound b hb0
      have hnn : 0 ≤ ‖kloosterman p 1 b‖ := norm_nonneg _
      nlinarith
    have h2 : ∑ _b ∈ Finset.univ.erase (0 : ZMod p), C ^ 2 = ((p : ℝ) - 1) * C ^ 2 := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        ZMod.card, nsmul_eq_mul, Nat.cast_sub hp_prime.one_le]
      push_cast; rfl
    linarith
  have hp_real : (C ^ 2 : ℝ) + 3 ≤ (p : ℝ) := by
    have h1 : C ^ 2 ≤ (Nat.ceil (C ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : ((Nat.ceil (C ^ 2) + 3 : ℕ) : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp_ge
    push_cast at h2
    linarith
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
  nlinarith
