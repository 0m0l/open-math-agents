import OMAStatements.S_mo_420411
import Mathlib

open OMA.S_mo_420411

theorem OMA.solution : type_of% @OMA.S_mo_420411.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Weighted S^1 moment map invariance and Hamiltonian equation
    intro a b c θ z v
    have hinv : wMoment a b c (wAct a b c θ z) = wMoment a b c z := by
      have hn : ∀ (m : ℕ) (w : ℂ), Complex.normSq (Complex.exp (Complex.I * ((m : ℝ) * θ : ℝ)) * w) =
          Complex.normSq w := fun m w => by
        rw [map_mul, mul_comm Complex.I, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
        norm_num
      unfold wMoment wAct
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hn a (z 0), hn b (z 1), hn c (z 2)]
    have hns_d : ∀ k : Fin 3, HasDerivAt (fun t : ℝ => Complex.normSq (z k + (t : ℂ) * v k))
        (2 * (star (z k) * v k).re) 0 := fun k => by
      have hfn : (fun t : ℝ => Complex.normSq (z k + (t : ℂ) * v k)) =
          fun t : ℝ => Complex.normSq (z k) + 2 * (star (z k) * v k).re * t + Complex.normSq (v k) * t ^ 2 := by
        ext t
        simp [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring
      rw [hfn]
      have h1 := ((hasDerivAt_id' (0 : ℝ)).const_mul (2 * (star (z k) * v k).re)).const_add (Complex.normSq (z k))
      have h2 := (hasDerivAt_pow 2 (0 : ℝ)).const_mul (Complex.normSq (v k))
      simpa using h1.fun_add h2
    have hder : HasDerivAt (fun t : ℝ => wMoment a b c (fun k => z k + (t : ℂ) * v k))
        (∑ k : Fin 3, (![(a : ℝ), (b : ℝ), (c : ℝ)] k) * (star (z k) * v k).re) 0 := by
      unfold wMoment
      have hs := (((hns_d 0).const_mul (a : ℝ)).fun_add ((hns_d 1).const_mul (b : ℝ))).fun_add
        ((hns_d 2).const_mul (c : ℝ))
      have hd := hs.div_const 2
      have hval : ((a : ℝ) * (2 * (star (z 0) * v 0).re) + (b : ℝ) * (2 * (star (z 1) * v 1).re) +
          (c : ℝ) * (2 * (star (z 2) * v 2).re)) / 2 =
          ∑ k : Fin 3, (![(a : ℝ), (b : ℝ), (c : ℝ)] k) * (star (z k) * v k).re := by
        rw [Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      rwa [hval] at hd
    have hham : stdSymp3 (fun k => Complex.I * ((![(a : ℝ), (b : ℝ), (c : ℝ)] k : ℝ) : ℂ) * z k) v =
        -(∑ k : Fin 3, (![(a : ℝ), (b : ℝ), (c : ℝ)] k) * (star (z k) * v k).re) := by
      unfold stdSymp3
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [star_mul, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.conj_ofReal]
      ring
    exact ⟨hinv, hder, hham⟩
  · -- (2) Delzant moment triangle area and Gromov-width volume bound
    intro a b E r ha hb hE hr
    have ha' : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    have harea : (∫ t in (0 : ℝ)..(E / (a : ℝ)), (E - (a : ℝ) * t) / (b : ℝ)) =
        E ^ 2 / (2 * (a : ℝ) * (b : ℝ)) := by
      have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (E * s - (a : ℝ) * s ^ 2 / 2) / (b : ℝ))
          ((E - (a : ℝ) * t) / (b : ℝ)) t := fun t => by
        have h1 : HasDerivAt (fun s : ℝ => E * s) E t := by simpa using (hasDerivAt_id' t).const_mul E
        have h2 : HasDerivAt (fun s : ℝ => (a : ℝ) * s ^ 2 / 2) ((a : ℝ) * t) t := by
          have h := ((hasDerivAt_pow 2 t).const_mul (a : ℝ)).div_const 2
          have hval : (a : ℝ) * ((2 : ℕ) * t ^ (2 - 1)) / 2 = (a : ℝ) * t := by norm_num; ring
          rwa [hval] at h
        exact (h1.fun_sub h2).div_const (b : ℝ)
      have hcont : Continuous (fun t : ℝ => (E - (a : ℝ) * t) / (b : ℝ)) :=
        (continuous_const.sub (continuous_const.mul continuous_id)).div_const (b : ℝ)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
        (hcont.intervalIntegrable _ _)]
      field_simp [ha'.ne', hb'.ne']; ring
    have hgw : r ^ 2 / 2 ≤ E ^ 2 / (2 * (a : ℝ) * (b : ℝ)) → r ≤ E / Real.sqrt ((a : ℝ) * (b : ℝ)) := by
      intro hle
      have hab : (0 : ℝ) < (a : ℝ) * (b : ℝ) := mul_pos ha' hb'
      have hsq : r ^ 2 ≤ (E / Real.sqrt ((a : ℝ) * (b : ℝ))) ^ 2 := by
        rw [div_pow, Real.sq_sqrt hab.le]
        have : r ^ 2 / 2 ≤ (E ^ 2 / ((a : ℝ) * (b : ℝ))) / 2 := by
          have heq : E ^ 2 / (2 * (a : ℝ) * (b : ℝ)) = (E ^ 2 / ((a : ℝ) * (b : ℝ))) / 2 := by ring
          linarith
        linarith
      have hpos : 0 ≤ E / Real.sqrt ((a : ℝ) * (b : ℝ)) := div_nonneg hE.le (Real.sqrt_nonneg _)
      nlinarith
    have hcp2 : a = 1 → b = 1 → (r ^ 2 / 2 ≤ E ^ 2 / (2 * (a : ℝ) * (b : ℝ)) → r ≤ E) := by
      rintro rfl rfl hle
      have := hgw hle
      simpa using this
    exact ⟨harea, hgw, hcp2⟩
  · -- (3) General 2n-dimensional Darboux ball volume scaling and obstruction
    intro n r lam V hn hr hlam hV
    have hscale : (lam * r) ^ n / (Nat.factorial n : ℝ) = lam ^ n * (r ^ n / (Nat.factorial n : ℝ)) := by
      rw [mul_pow, mul_div_assoc]
    have hbound : r ^ n / (Nat.factorial n : ℝ) ≤ V → r ≤ ((Nat.factorial n : ℝ) * V) ^ (1 / (n : ℝ)) := by
      intro hle
      have hfp : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
      have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hmul : r ^ n ≤ (Nat.factorial n : ℝ) * V := by
        have := (div_le_iff₀ hfp).mp hle; linarith
      have hrpow := Real.rpow_le_rpow (pow_nonneg hr n) hmul (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
      have hlhs : (r ^ n) ^ (1 / (n : ℝ)) = r := by
        rw [← Real.rpow_natCast r n, ← Real.rpow_mul hr, mul_one_div_cancel hn'.ne', Real.rpow_one]
      rwa [hlhs] at hrpow
    exact ⟨hscale, hbound⟩
  · -- (4) Orbifold isotropy stabilizer gcd law
    intro s b c
    constructor
    · rintro ⟨hb, hc⟩
      by_cases hbz : b = 0
      · subst hbz; simpa using hc
      · have hs0 : s ≠ 0 := fun hz => by rw [hz, zero_pow hbz] at hb; norm_num at hb
        let u : ℂˣ := Units.mk0 s hs0
        have hub : u ^ b = 1 := Units.ext (by simpa [u] using hb)
        have huc : u ^ c = 1 := Units.ext (by simpa [u] using hc)
        have hug : u ^ Nat.gcd b c = 1 := by
          have hbez := Nat.gcd_eq_gcd_ab b c
          have hz : u ^ (Nat.gcd b c : ℤ) = 1 := by
            rw [hbez, zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, hub, huc]
            simp
          exact_mod_cast hz
        simpa [u] using congrArg (fun x : ℂˣ => (x : ℂ)) hug
    · intro hg
      have hd1 : Nat.gcd b c ∣ b := Nat.gcd_dvd_left b c
      have hd2 : Nat.gcd b c ∣ c := Nat.gcd_dvd_right b c
      obtain ⟨q1, hq1⟩ := hd1
      obtain ⟨q2, hq2⟩ := hd2
      exact ⟨by rw [hq1, pow_mul, hg, one_pow], by rw [hq2, pow_mul, hg, one_pow]⟩
