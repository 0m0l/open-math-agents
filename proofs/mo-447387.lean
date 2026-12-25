import OMAStatements.S_mo_447387
import Mathlib

private lemma legendre17_of_prime_dvd_w [Fact (Nat.Prime 17)] (x w z : ℤ) (hcop : Int.gcd x z = 1)
    (heq : 2 * w ^ 2 = x ^ 4 - 17 * z ^ 4) (p : ℕ) (hp : p.Prime) (hpd : (p : ℤ) ∣ w) :
    legendreSym 17 (p : ℤ) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hp2 : p = 2
  · subst hp2
    have h2ne : ((2 : ℤ) : ZMod 17) ≠ 0 := by
      intro h0
      have hd : (17 : ℕ) ∣ 2 := (ZMod.natCast_eq_zero_iff 2 17).mp (by simpa using h0)
      omega
    have h2sq : IsSquare ((2 : ℤ) : ZMod 17) := ⟨6, by
      change ((2 : ℕ) : ZMod 17) = ((36 : ℕ) : ZMod 17)
      exact (ZMod.natCast_eq_natCast_iff 2 36 17).mpr (by norm_num [Nat.ModEq])⟩
    exact (legendreSym.eq_one_iff 17 h2ne).mpr h2sq
  · by_cases hp17 : p = 17
    · exfalso
      subst hp17
      have h17w : (17 : ℤ) ∣ w := hpd
      have h17x4 : (17 : ℤ) ∣ x ^ 4 := by
        have h : x ^ 4 = 2 * w ^ 2 + 17 * z ^ 4 := by linarith
        rw [h]; exact dvd_add (dvd_mul_of_dvd_right (dvd_pow h17w (by decide)) 2) (dvd_mul_right 17 _)
      have h17x : (17 : ℤ) ∣ x := Int.Prime.dvd_pow' (by decide) h17x4
      have h17z4 : (17 : ℤ) ^ 2 ∣ 17 * z ^ 4 := by
        have h : 17 * z ^ 4 = x ^ 4 - 2 * w ^ 2 := by linarith
        rw [h]
        exact dvd_sub (dvd_trans (by norm_num : (17 : ℤ) ^ 2 ∣ 17 ^ 4) (pow_dvd_pow_of_dvd h17x 4))
          (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h17w 2) 2)
      have h17z1 : (17 : ℤ) ∣ z ^ 4 := by
        obtain ⟨k, hk⟩ := h17z4
        exact ⟨k, by linarith⟩
      have h17z : (17 : ℤ) ∣ z := Int.Prime.dvd_pow' (by decide) h17z1
      have hg : 17 ∣ Int.gcd x z := by
        exact Nat.dvd_gcd (Int.natCast_dvd.mp h17x) (Int.natCast_dvd.mp h17z)
      rw [hcop] at hg; omega
    · have hpx4 : (p : ℤ) ∣ x ^ 4 - 17 * z ^ 4 := by
        rw [← heq]; exact dvd_mul_of_dvd_right (dvd_pow hpd (by decide)) 2
      have hz_nd : ¬ ((p : ℤ) ∣ z) := by
        intro hpz
        have hpx4' : (p : ℤ) ∣ x ^ 4 := by
          have h : x ^ 4 = (x ^ 4 - 17 * z ^ 4) + 17 * z ^ 4 := by ring
          rw [h]; exact dvd_add hpx4 (dvd_mul_of_dvd_right (dvd_pow hpz (by decide)) 17)
        have hpx : (p : ℤ) ∣ x := Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow (by simpa [Int.natAbs_pow] using Int.natCast_dvd.mp hpx4'))
        have hg : p ∣ Int.gcd x z :=
          Nat.dvd_gcd (Int.natCast_dvd.mp hpx) (Int.natCast_dvd.mp hpz)
        rw [hcop] at hg; exact hp.ne_one (Nat.eq_one_of_dvd_one hg)
      have hsq : IsSquare (17 : ZMod p) := by
        have hz0 : (z : ZMod p) ≠ 0 := fun h0 ↦ hz_nd ((ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp h0)
        have hmod : ((x ^ 4 - 17 * z ^ 4 : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpx4
        push_cast at hmod
        refine ⟨(x : ZMod p) ^ 2 * (z : ZMod p)⁻¹ ^ 2, ?_⟩
        have hx4 : (x : ZMod p) ^ 4 = 17 * (z : ZMod p) ^ 4 := sub_eq_zero.mp hmod
        field_simp [hz0]
        exact hx4.symm
      have h17_ne : ((17 : ℤ) : ZMod p) ≠ 0 := by
        intro h0
        have hd : p ∣ 17 := Int.natCast_dvd_natCast.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd 17 p).mp h0)
        have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 17)).mp hd
        exact hp17 this
      have hlp : legendreSym p 17 = 1 :=
        (legendreSym.eq_one_iff p h17_ne).mpr (by exact_mod_cast hsq)
      have h := legendreSym.quadratic_reciprocity (p := 17) (q := p) (by decide) hp2 (Ne.symm hp17)
      have h8 : (17 : ℕ) / 2 = 8 := by decide
      rw [h8] at h
      have hev : Even (8 * (p / 2)) := ⟨4 * (p / 2), by ring⟩
      rw [hev.neg_one_pow] at h; rw [show ((17 : ℕ) : ℤ) = (17 : ℤ) by norm_num] at h; rw [hlp, one_mul] at h
      exact h

private lemma lind_coprime [Fact (Nat.Prime 17)] (x w z : ℤ) (hcop : Int.gcd x z = 1)
    (heq : 2 * w ^ 2 = x ^ 4 - 17 * z ^ 4) : False := by
  by_cases hw : w = 0
  · subst hw
    have hx4 : x ^ 4 = 17 * z ^ 4 := by linarith
    have h17x4 : (17 : ℤ) ∣ x ^ 4 := ⟨z ^ 4, hx4⟩
    have h17x : (17 : ℤ) ∣ x := Int.Prime.dvd_pow' (by decide) h17x4
    obtain ⟨k, rfl⟩ := h17x
    have h17z4 : (17 : ℤ) ∣ z ^ 4 := ⟨17 ^ 2 * k ^ 4, by linarith⟩
    have h17z : (17 : ℤ) ∣ z := Int.Prime.dvd_pow' (by decide) h17z4
    have hg : 17 ∣ Int.gcd (17 * k) z :=
      Nat.dvd_gcd (Int.natCast_dvd.mp (dvd_mul_right 17 k)) (Int.natCast_dvd.mp h17z)
    rw [hcop] at hg; omega
  · have hl_nat : ∀ (n : ℕ), n ≠ 0 → (∀ p : ℕ, p.Prime → p ∣ n → legendreSym 17 (p : ℤ) = 1) →
        legendreSym 17 (n : ℤ) = 1 := by
      intro n
      induction n using Nat.strongRecOn with
      | _ n ih =>
        intro hn hps
        by_cases h1 : n = 1
        · subst h1; simp
        · let p := Nat.minFac n
          have hp : p.Prime := Nat.minFac_prime h1
          have hpd : p ∣ n := Nat.minFac_dvd n
          obtain ⟨m, hm⟩ := hpd
          have hm0 : m ≠ 0 := fun h0 ↦ hn (by rw [hm, h0, mul_zero])
          rw [hm, Nat.cast_mul, legendreSym.mul, hps p hp ⟨m, hm⟩,
            ih m (by rw [hm]; nlinarith [hp.two_le, Nat.pos_of_ne_zero hm0]) hm0 (fun q hq hqd ↦ hps q hq (dvd_trans hqd ⟨p, by rw [hm, mul_comm]⟩)),
            one_mul]
    have hlw_abs : legendreSym 17 (w.natAbs : ℤ) = 1 :=
      hl_nat w.natAbs (Int.natAbs_ne_zero.mpr hw) fun p hp hpd ↦
        legendre17_of_prime_dvd_w x w z hcop heq p hp (Int.natCast_dvd.mpr hpd)
    have hl_neg1 : legendreSym 17 (-1 : ℤ) = 1 := by
      rw [legendreSym.at_neg_one (by decide : (17 : ℕ) ≠ 2)]; decide
    have hlw : legendreSym 17 w = 1 := by
      rcases Int.natAbs_eq w with hpos | hneg
      · rw [hpos]; exact hlw_abs
      · rw [hneg, neg_eq_neg_one_mul, legendreSym.mul, hl_neg1, hlw_abs, one_mul]
    have hw_ne : (w : ZMod 17) ≠ 0 := by
      intro h0
      rw [(legendreSym.eq_zero_iff 17 w).mpr h0] at hlw; norm_num at hlw
    obtain ⟨u, hu⟩ := (legendreSym.eq_one_iff 17 hw_ne).mp hlw
    have hu_ne : u ≠ 0 := fun h0 ↦ hw_ne (by rw [hu, h0, mul_zero])
    have hmod : ((2 * w ^ 2 : ℤ) : ZMod 17) = ((x ^ 4 - 17 * z ^ 4 : ℤ) : ZMod 17) :=
      congrArg (Int.cast : ℤ → ZMod 17) heq
    push_cast at hmod
    have h170 : (17 : ZMod 17) = 0 := by exact_mod_cast CharP.cast_eq_zero (ZMod 17) 17
    rw [h170, zero_mul, sub_zero, hu] at hmod
    let t : ZMod 17 := (x : ZMod 17) * u⁻¹
    have ht4 : t ^ 4 = 2 := by
      dsimp only [t]
      rw [mul_pow, inv_pow]
      have hu4 : u ^ 4 ≠ 0 := pow_ne_zero 4 hu_ne
      field_simp [hu4]
      linear_combination -hmod
    have ht_ne : t ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow (by decide : 4 ≠ 0)] at ht4
      have : (17 : ℕ) ∣ 2 := (ZMod.natCast_eq_zero_iff 2 17).mp (by simpa using ht4.symm)
      omega
    have hflt : t ^ 16 = 1 := ZMod.pow_card_sub_one_eq_one ht_ne
    have h16_eq_1 : (2 : ZMod 17) ^ 4 = 1 := by
      rw [← ht4, ← pow_mul]; norm_num; exact hflt
    have h15_eq_0 : ((15 : ℕ) : ZMod 17) = 0 := by
      have h : (2 : ZMod 17) ^ 4 - 1 = 0 := sub_eq_zero.mpr h16_eq_1
      calc ((15 : ℕ) : ZMod 17) = (2 : ZMod 17) ^ 4 - 1 := by norm_num
        _ = 0 := h
    have hd15 : (17 : ℕ) ∣ 15 := (ZMod.natCast_eq_zero_iff 15 17).mp h15_eq_0
    omega

private lemma lind_int (x w z : ℤ) (heq : 2 * w ^ 2 = x ^ 4 - 17 * z ^ 4) :
    x = 0 ∧ w = 0 ∧ z = 0 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  by_contra hne
  have hrec : ∀ (n : ℕ), ∀ x w z : ℤ, x.natAbs + z.natAbs = n →
      2 * w ^ 2 = x ^ 4 - 17 * z ^ 4 → x = 0 ∧ w = 0 ∧ z = 0 := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro x w z hn heq
      by_cases hx0 : x = 0 ∧ z = 0
      · obtain ⟨rfl, rfl⟩ := hx0
        refine ⟨rfl, ?_, rfl⟩
        have : w ^ 2 = 0 := by linarith
        exact sq_eq_zero_iff.mp this
      · let d := Int.gcd x z
        have hd_pos : 0 < d := by
          rcases not_and_or.mp hx0 with h | h
          · exact Nat.pos_of_ne_zero fun h0 ↦ h ((Int.gcd_eq_zero_iff.mp h0).1)
          · exact Nat.pos_of_ne_zero fun h0 ↦ h ((Int.gcd_eq_zero_iff.mp h0).2)
        by_cases hd1 : d = 1
        · exact (lind_coprime x w z hd1 heq).elim
        · let p := Nat.minFac d
          have hp : p.Prime := Nat.minFac_prime hd1
          have hpd : (p : ℤ) ∣ (d : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd d)
          have hpx : (p : ℤ) ∣ x := dvd_trans hpd (Int.gcd_dvd_left x z)
          have hpz : (p : ℤ) ∣ z := dvd_trans hpd (Int.gcd_dvd_right x z)
          obtain ⟨x'', hx''⟩ := hpx
          obtain ⟨z'', hz''⟩ := hpz
          have hpw2 : (p : ℤ) ^ 4 ∣ 2 * w ^ 2 := by
            rw [heq, hx'', hz'']
            exact ⟨x'' ^ 4 - 17 * z'' ^ 4, by ring⟩
          have hpw : (p : ℤ) ^ 2 ∣ w := by
            by_cases hp2 : p = 2
            · rw [hp2] at hpw2 ⊢; push_cast at hpw2 ⊢
              have h8 : (2 : ℤ) ^ 3 ∣ w ^ 2 := by
                obtain ⟨k, hk⟩ := hpw2; exact ⟨k, by linarith⟩
              have h2w : (2 : ℤ) ∣ w :=
                Int.Prime.dvd_pow' (by decide) (dvd_trans (by norm_num : (2 : ℤ) ∣ 2 ^ 3) h8)
              obtain ⟨w1, rfl⟩ := h2w
              have h2w1 : (2 : ℤ) ∣ w1 ^ 2 := by
                obtain ⟨k, hk⟩ := h8; exact ⟨k, by linarith⟩
              have h2w1' : (2 : ℤ) ∣ w1 := Int.Prime.dvd_pow' (by decide) h2w1
              obtain ⟨w2, rfl⟩ := h2w1'
              exact ⟨w2, by ring⟩
            · have hcop2 : IsCoprime ((p : ℤ) ^ 4) 2 :=
                Int.isCoprime_iff_gcd_eq_one.mpr (by
                  have : Nat.Coprime p 2 := (Nat.coprime_primes hp (by decide)).mpr hp2
                  simpa [Int.gcd] using this.pow_left 4)
              have hp4w2 : (p : ℤ) ^ 4 ∣ w ^ 2 := hcop2.dvd_of_dvd_mul_left hpw2
              have hpw1 : (p : ℤ) ∣ w :=
                Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow
                  (by simpa [Int.natAbs_pow] using Int.natCast_dvd.mp (dvd_trans (dvd_pow_self (p : ℤ) (by decide : 4 ≠ 0)) hp4w2)))
              obtain ⟨w1, rfl⟩ := hpw1
              have hp2w1 : (p : ℤ) ^ 2 ∣ w1 ^ 2 := by
                obtain ⟨k, hk⟩ := hp4w2
                refine ⟨k, mul_left_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.ne_zero)) ?_⟩
                linarith
              have hpw1' : (p : ℤ) ∣ w1 :=
                Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow
                  (by simpa [Int.natAbs_pow] using Int.natCast_dvd.mp (dvd_trans (dvd_pow_self (p : ℤ) (by decide : 2 ≠ 0)) hp2w1)))
              obtain ⟨w2, rfl⟩ := hpw1'
              exact ⟨w2, by ring⟩
          obtain ⟨w'', rfl⟩ := hpw
          have hlt : x''.natAbs + z''.natAbs < n := by
            have h1 : x.natAbs = p * x''.natAbs := by rw [hx'', Int.natAbs_mul]; simp
            have h2 : z.natAbs = p * z''.natAbs := by rw [hz'', Int.natAbs_mul]; simp
            have hpos : 0 < x''.natAbs + z''.natAbs := by
              by_contra h0; push Not at h0
              have hx0' : x'' = 0 := Int.natAbs_eq_zero.mp (by omega)
              have hz0' : z'' = 0 := Int.natAbs_eq_zero.mp (by omega)
              exact hx0 ⟨by simp [hx'', hx0'], by simp [hz'', hz0']⟩
            nlinarith [hp.two_le]
          have heq' : 2 * w'' ^ 2 = x'' ^ 4 - 17 * z'' ^ 4 := by
            have hp4 : (p : ℤ) ^ 4 ≠ 0 := pow_ne_zero 4 (Nat.cast_ne_zero.mpr hp.ne_zero)
            rw [hx'', hz''] at heq
            exact mul_left_cancel₀ hp4 (by linarith)
          have ⟨hx0', hw0', hz0'⟩ := ih (x''.natAbs + z''.natAbs) hlt x'' w'' z'' rfl heq'
          simp [hx'', hz'', hx0', hw0', hz0']
  exact hne (hrec (x.natAbs + z.natAbs) x w z rfl heq)

theorem OMA.solution : type_of% @OMA.S_mo_447387.main := by
  refine ⟨lind_int, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, y, h⟩
    let d : ℕ := x.den * y.den
    have hd : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_ne_zero x.den_pos.ne' y.den_pos.ne')
    let X : ℤ := x.num * (y.den : ℤ)
    let W : ℤ := y.num * (x.den : ℤ) ^ 2 * (y.den : ℤ)
    let Z : ℤ := (d : ℤ)
    have hX : (X : ℚ) = x * d := by
      dsimp only [X, d]; push_cast
      rw [mul_comm (x.num : ℚ), ← mul_assoc]
      have hxden : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_pos.ne'
      have hxn : x * (x.den : ℚ) = (x.num : ℚ) := by
        calc x * (x.den : ℚ) = ((x.num : ℚ) / (x.den : ℚ)) * (x.den : ℚ) := by rw [Rat.num_div_den]
          _ = (x.num : ℚ) := div_mul_cancel₀ _ hxden
      linear_combination (y.den : ℚ) * hxn.symm
    have hW : (W : ℚ) = y * d ^ 2 := by
      dsimp only [W, d]; push_cast
      have hyden : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_pos.ne'
      have hyn : y * (y.den : ℚ) = (y.num : ℚ) := by
        calc y * (y.den : ℚ) = ((y.num : ℚ) / (y.den : ℚ)) * (y.den : ℚ) := by rw [Rat.num_div_den]
          _ = (y.num : ℚ) := div_mul_cancel₀ _ hyden
      linear_combination (x.den : ℚ) ^ 2 * (y.den : ℚ) * hyn.symm
    have heqQ : (2 * W ^ 2 : ℚ) = X ^ 4 - 17 * Z ^ 4 := by
      rw [hW, hX]; dsimp only [Z]; push_cast; linear_combination d ^ 4 * h
    have heqZ : 2 * W ^ 2 = X ^ 4 - 17 * Z ^ 4 := by exact_mod_cast heqQ
    have ⟨_, _, hZ0⟩ := lind_int X W Z heqZ
    exact hd (by change ((d : ℤ) : ℚ) = 0; rw [show (d : ℤ) = Z from rfl, hZ0]; norm_num)
  · refine ⟨Real.sqrt (Real.sqrt 17), 0, ?_⟩
    have h17 : (0 : ℝ) ≤ 17 := by norm_num
    rw [show (Real.sqrt (Real.sqrt 17)) ^ 4 = ((Real.sqrt (Real.sqrt 17)) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (Real.sqrt_nonneg 17), Real.sq_sqrt h17]
    norm_num
  · haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
    let F : Polynomial ℤ_[2] := Polynomial.X ^ 4 - Polynomial.C (17 : ℤ_[2])
    have hF3 : F.eval (3 : ℤ_[2]) = 64 := by simp [F]; norm_num
    have hFd3 : F.derivative.eval (3 : ℤ_[2]) = 108 := by
      simp [F, Polynomial.derivative_sub, Polynomial.derivative_X_pow]; norm_num
    have hlt : ‖F.eval (3 : ℤ_[2])‖ < ‖F.derivative.eval (3 : ℤ_[2])‖ ^ 2 := by
      rw [hF3, hFd3]
      have h64 : ‖(64 : ℤ_[2])‖ = (2 : ℝ) ^ (-6 : ℤ) := by
        rw [show (64 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) ^ 6 by norm_num, norm_pow, PadicInt.norm_p]
        norm_num
      have h108 : ‖(108 : ℤ_[2])‖ = (2 : ℝ) ^ (-2 : ℤ) := by
        rw [show (108 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) ^ 2 * (27 : ℤ_[2]) by norm_num, norm_mul, norm_pow,
          PadicInt.norm_p]
        have hu : ‖(27 : ℤ_[2])‖ = 1 := by
          apply le_antisymm (PadicInt.norm_le_one _)
          exact not_lt.mp (by rw [show (27 : ℤ_[2]) = ((27 : ℤ) : ℤ_[2]) by norm_num, PadicInt.norm_int_lt_one_iff_dvd]; omega)
        rw [hu, mul_one]; norm_num
      rw [h64, h108]; norm_num
    obtain ⟨x, hx, _⟩ := hensels_lemma hlt
    refine ⟨x, 0, ?_⟩
    simp [F] at hx
    rw [show (2 : ℤ_[2]) * 0 ^ 2 = 0 by norm_num]; exact hx.symm
  · exact ⟨1, 3, by decide⟩
