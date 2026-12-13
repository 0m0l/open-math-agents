import OMAReductions.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2

/-!
Proof of `RiemannHypothesis.lagarias_criterion.R1.H1.R2.H1`:
Lagarias's inequality `σ₁(n) < H_n + exp(H_n) * log(H_n)` for all `1 < n ≤ 5040`.
-/

private def scaleS : ℕ := 100000000
private def scaleP : ℕ := 10000000000

private def hLoStep : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | k + 1, n, acc => hLoStep k (n + 1) (acc + scaleS / (n + 1))

private lemma hLoStep_le : ∀ (k n acc : ℕ),
    (acc : ℝ) / (scaleS : ℝ) ≤ (harmonic n : ℝ) →
    (hLoStep k n acc : ℝ) / (scaleS : ℝ) ≤ (harmonic (n + k) : ℝ)
  | 0, _, _, h => by simpa [hLoStep] using h
  | k + 1, n, acc, h => by
    have hstep : ((acc + scaleS / (n + 1) : ℕ) : ℝ) / (scaleS : ℝ) ≤ (harmonic (n + 1) : ℝ) := by
      rw [harmonic_succ]
      push_cast
      rw [add_div]
      have hS : (0 : ℝ) < (scaleS : ℝ) := by norm_num [scaleS]
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hterm : ((scaleS / (n + 1) : ℕ) : ℝ) / (scaleS : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by
        rw [div_le_iff₀ hS, inv_mul_eq_div, le_div_iff₀ hn1]
        have hnat : (scaleS / (n + 1)) * (n + 1) ≤ scaleS := Nat.div_mul_le_self scaleS (n + 1)
        exact_mod_cast hnat
      linarith
    have hrec := hLoStep_le k (n + 1) (acc + scaleS / (n + 1)) hstep
    simpa [hLoStep, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrec

private lemma harmonic_mono {a b : ℕ} (h : a ≤ b) : (harmonic a : ℝ) ≤ (harmonic b : ℝ) := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [harmonic_succ]
    push_cast
    have hpos : (0 : ℝ) ≤ ((m : ℝ) + 1)⁻¹ := by positivity
    linarith

private def sigmaSqrtAux (n : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | d + 1, acc =>
    let k := d + 1
    let acc' :=
      if k * k ≤ n && n % k == 0 then
        if k * k == n then acc + k else acc + k + n / k
      else acc
    sigmaSqrtAux n d acc'

private def sigmaSqrtB (s n : ℕ) : ℕ := sigmaSqrtAux n s 0

private def pairSum (n k : ℕ) : ℕ :=
  if k * k ≤ n ∧ n % k = 0 then (if k * k = n then k else k + n / k) else 0

private lemma sigmaSqrtAux_eq (n : ℕ) : ∀ s acc,
    sigmaSqrtAux n s acc = acc + ∑ k ∈ Finset.Icc 1 s, pairSum n k
  | 0, acc => by simp [sigmaSqrtAux]
  | s + 1, acc => by
    rw [sigmaSqrtAux, sigmaSqrtAux_eq n s]
    have hIcc : Finset.Icc 1 (s + 1) = insert (s + 1) (Finset.Icc 1 s) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    simp only [pairSum, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    split_ifs <;> omega

private lemma sigma_le_sigmaSqrtB {s n : ℕ} (hn0 : 0 < n) (hs : n < (s + 1) * (s + 1)) :
    ArithmeticFunction.sigma 1 n ≤ sigmaSqrtB s n := by
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one, sigmaSqrtB, sigmaSqrtAux_eq, zero_add]
  have hmaps : ∀ d ∈ n.divisors, min d (n / d) ∈ Finset.Icc 1 s := by
    intro d hd
    have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hnd_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn0 hd_dvd) hd_pos
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
    have hsq : min d (n / d) * min d (n / d) ≤ n := by
      rcases le_total d (n / d) with h | h
      · rw [min_eq_left h]; exact le_trans (Nat.mul_le_mul_left d h) hmul.le
      · rw [min_eq_right h]; exact le_trans (Nat.mul_le_mul_right _ h) hmul.le
    simp only [Finset.mem_Icc]
    constructor
    · exact le_min hd_pos hnd_pos
    · nlinarith
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_le_sum
  intro k hk
  simp only [Finset.mem_Icc] at hk
  by_cases hcond : k * k ≤ n ∧ n % k = 0
  · have hkdvd : k ∣ n := Nat.dvd_of_mod_eq_zero hcond.2
    have hmul : k * (n / k) = n := Nat.mul_div_cancel' hkdvd
    have hsub : n.divisors.filter (fun d => min d (n / d) = k) ⊆ {k, n / k} := by
      intro d hd
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hd ⊢
      have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd.1
      have hdmul : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
      rcases le_total d (n / d) with hle | hle
      · rw [min_eq_left hle] at hd; exact Or.inl hd.2
      · rw [min_eq_right hle] at hd
        right
        have h1 : d * k = n := by rw [← hd.2, hdmul]
        have h2 : d * k = (n / k) * k := by rw [h1, mul_comm, hmul]
        exact Nat.eq_of_mul_eq_mul_right (by omega) h2
    have hsum_le : ∑ d ∈ n.divisors.filter (fun d => min d (n / d) = k), d ≤ ∑ d ∈ ({k, n / k} : Finset ℕ), d :=
      Finset.sum_le_sum_of_subset hsub
    refine le_trans hsum_le ?_
    simp only [pairSum, hcond, and_self, ↓reduceIte]
    by_cases heq : k * k = n
    · have hnk : n / k = k := by
        have : k * (n / k) = k * k := by rw [hmul, heq]
        exact Nat.eq_of_mul_eq_mul_left (by omega) this
      simp [heq, hnk]
    · have hne : k ≠ n / k := by
        intro h; apply heq; rw [← hmul, ← h]
      simp [heq, Finset.sum_pair hne]
  · have hemp : n.divisors.filter (fun d => min d (n / d) = k) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro d hd hmin
      apply hcond
      have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
      have hdmul : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
      rcases le_total d (n / d) with hle | hle
      · rw [min_eq_left hle] at hmin; subst hmin
        exact ⟨le_trans (Nat.mul_le_mul_left d hle) hdmul.le, Nat.mod_eq_zero_of_dvd hd_dvd⟩
      · rw [min_eq_right hle] at hmin
        have hkdvd : k ∣ n := ⟨d, by rw [← hmin, mul_comm, hdmul]⟩
        exact ⟨by rw [← hmin]; exact le_trans (Nat.mul_le_mul_right _ hle) hdmul.le, Nat.mod_eq_zero_of_dvd hkdvd⟩
    simp [hemp]

private def powDown : ℕ → ℕ → ℕ
  | a, 0 => a
  | a, k + 1 => powDown ((a * a) / scaleP) k

private lemma powDown_le : ∀ (k a : ℕ) (x : ℝ), 0 ≤ x → (a : ℝ) / (scaleP : ℝ) ≤ x →
    ((powDown a k : ℕ) : ℝ) / (scaleP : ℝ) ≤ x ^ (2 ^ k)
  | 0, a, x, _, h => by simpa [powDown] using h
  | k + 1, a, x, _, h => by
    rw [powDown, pow_succ', pow_mul]
    apply powDown_le k _ (x ^ 2) (sq_nonneg x)
    have hP : (0 : ℝ) < (scaleP : ℝ) := by norm_num [scaleP]
    have hdiv : (((a * a) / scaleP : ℕ) : ℝ) / (scaleP : ℝ) ≤ ((a : ℝ) / (scaleP : ℝ)) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ hP (sq_pos_of_pos hP)]
      have hnat : ((a * a) / scaleP) * scaleP ≤ a * a := Nat.div_mul_le_self (a * a) scaleP
      have hreal : (((a * a) / scaleP : ℕ) : ℝ) * (scaleP : ℝ) ≤ (a : ℝ) * (a : ℝ) := by exact_mod_cast hnat
      nlinarith
    have hsq : ((a : ℝ) / (scaleP : ℝ)) ^ 2 ≤ x ^ 2 := by
      have ha0 : 0 ≤ (a : ℝ) / (scaleP : ℝ) := by positivity
      nlinarith
    exact le_trans hdiv hsq

private def powUp : ℕ → ℕ → ℕ
  | b, 0 => b
  | b, k + 1 => powUp ((b * b + scaleP - 1) / scaleP) k

private lemma le_powUp : ∀ (k b : ℕ) (x : ℝ), 0 ≤ x → x ≤ (b : ℝ) / (scaleP : ℝ) →
    x ^ (2 ^ k) ≤ ((powUp b k : ℕ) : ℝ) / (scaleP : ℝ)
  | 0, b, x, _, h => by simpa [powUp] using h
  | k + 1, b, x, hx, h => by
    rw [powUp, pow_succ', pow_mul]
    apply le_powUp k _ (x ^ 2) (sq_nonneg x)
    have hP : (0 : ℝ) < (scaleP : ℝ) := by norm_num [scaleP]
    have hsq : x ^ 2 ≤ ((b : ℝ) / (scaleP : ℝ)) ^ 2 := by nlinarith
    have hdiv : ((b : ℝ) / (scaleP : ℝ)) ^ 2 ≤ (((b * b + scaleP - 1) / scaleP : ℕ) : ℝ) / (scaleP : ℝ) := by
      rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hP) hP]
      have hnat : b * b ≤ ((b * b + scaleP - 1) / scaleP) * scaleP := by
        have hPpos : 0 < scaleP := by norm_num [scaleP]
        have h1 := Nat.div_add_mod (b * b + scaleP - 1) scaleP
        rw [mul_comm] at h1
        have h2 := Nat.mod_lt (b * b + scaleP - 1) hPpos
        omega
      have hreal : (b : ℝ) * (b : ℝ) ≤ (((b * b + scaleP - 1) / scaleP : ℕ) : ℝ) * (scaleP : ℝ) := by exact_mod_cast hnat
      nlinarith
    exact le_trans hsq hdiv

private lemma quad_le_exp {t : ℝ} (ht : 0 ≤ t) : 1 + t + t ^ 2 / 2 ≤ Real.exp t := by
  have h := Real.sum_le_exp_of_nonneg ht 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
    div_one] at h
  linarith

private lemma exp_le_inv_one_sub {u : ℝ} (hu : u < 1) : Real.exp u ≤ (1 - u)⁻¹ := by
  have hpos : 0 < 1 - u := by linarith
  have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  rw [Real.exp_neg] at h1
  have hepos : 0 < Real.exp u := Real.exp_pos u
  rw [inv_eq_one_div, le_div_iff₀ hepos] at h1
  rw [inv_eq_one_div, le_div_iff₀ hpos]
  linarith

private def checkIntervalNoH (M Hnum a0 yNum b0 : ℕ) : Bool :=
  let D := 512 * scaleS
  0 < Hnum && 0 < yNum && yNum < D &&
  a0 * (2 * D * D) ≤ scaleP * (2 * D * D + 2 * Hnum * D + Hnum * Hnum) &&
  scaleP * D ≤ b0 * (D - yNum) &&
  powUp b0 9 * scaleS ≤ Hnum * scaleP &&
  M * (scaleP * scaleS) < Hnum * scaleP + powDown a0 9 * yNum

private lemma lagarias_of_checkInterval {lo M Hnum a0 yNum b0 n : ℕ}
    (hc : checkIntervalNoH M Hnum a0 yNum b0 = true)
    (hHbound : (Hnum : ℝ) / (scaleS : ℝ) ≤ (harmonic lo : ℝ))
    (hlo : lo ≤ n) (hsig : ArithmeticFunction.sigma 1 n ≤ M) :
    (ArithmeticFunction.sigma 1 n : ℝ) < (harmonic n : ℝ) + Real.exp (harmonic n) * Real.log (harmonic n) := by
  simp only [checkIntervalNoH, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨hHpos, hypos⟩, hyD⟩, ha0⟩, hb0⟩, hup⟩, hfinal⟩
  have hS : (0 : ℝ) < (scaleS : ℝ) := by norm_num [scaleS]
  have hP : (0 : ℝ) < (scaleP : ℝ) := by norm_num [scaleP]
  set h : ℝ := (Hnum : ℝ) / (scaleS : ℝ)
  have hh_pos : 0 < h := by positivity
  have hh_le : h ≤ (harmonic n : ℝ) := le_trans hHbound (harmonic_mono hlo)
  set t : ℝ := h / 512
  have ht_nonneg : 0 ≤ t := by positivity
  have ha0_le : (a0 : ℝ) / (scaleP : ℝ) ≤ Real.exp t := by
    refine le_trans ?_ (quad_le_exp ht_nonneg)
    have ha0_r : (a0 : ℝ) * (2 * (512 * (scaleS : ℝ)) * (512 * (scaleS : ℝ))) ≤
        (scaleP : ℝ) * (2 * (512 * (scaleS : ℝ)) * (512 * (scaleS : ℝ)) + 2 * (Hnum : ℝ) * (512 * (scaleS : ℝ)) + (Hnum : ℝ) * (Hnum : ℝ)) := by
      exact_mod_cast ha0
    have hteq : t = (Hnum : ℝ) / (512 * (scaleS : ℝ)) := by dsimp [t, h]; ring
    rw [hteq]
    have hden : (0 : ℝ) < 2 * (512 * (scaleS : ℝ)) * (512 * (scaleS : ℝ)) := by positivity
    rw [div_le_iff₀ hP]
    have hmul := (le_div_iff₀ hden).mpr ha0_r
    have hrew : (scaleP : ℝ) * (2 * (512 * (scaleS : ℝ)) * (512 * (scaleS : ℝ)) + 2 * (Hnum : ℝ) * (512 * (scaleS : ℝ)) + (Hnum : ℝ) * (Hnum : ℝ)) /
        (2 * (512 * (scaleS : ℝ)) * (512 * (scaleS : ℝ))) =
        (1 + (Hnum : ℝ) / (512 * (scaleS : ℝ)) + ((Hnum : ℝ) / (512 * (scaleS : ℝ))) ^ 2 / 2) * (scaleP : ℝ) := by
      field_simp
    linarith
  have hexp_lo : ((powDown a0 9 : ℕ) : ℝ) / (scaleP : ℝ) ≤ Real.exp h := by
    have h1 := powDown_le 9 a0 (Real.exp t) (le_of_lt (Real.exp_pos t)) ha0_le
    rw [← Real.exp_nat_mul] at h1
    have h512 : ((2 ^ 9 : ℕ) : ℝ) * t = h := by dsimp [t]; ring
    rwa [h512] at h1
  set y : ℝ := (yNum : ℝ) / (scaleS : ℝ)
  have hy_pos : 0 < y := by positivity
  set u : ℝ := y / 512
  have hu_lt : u < 1 := by
    have hyD_r : (yNum : ℝ) < 512 * (scaleS : ℝ) := by exact_mod_cast hyD
    have hD : (0 : ℝ) < 512 * (scaleS : ℝ) := by positivity
    have hueq : u = (yNum : ℝ) / (512 * (scaleS : ℝ)) := by dsimp [u, y]; ring
    rw [hueq, div_lt_one hD]; exact hyD_r
  have hb0_ge : Real.exp u ≤ (b0 : ℝ) / (scaleP : ℝ) := by
    refine le_trans (exp_le_inv_one_sub hu_lt) ?_
    have hsub_nat : ((512 * scaleS - yNum : ℕ) : ℝ) = (512 * (scaleS : ℝ) - (yNum : ℝ)) := by
      rw [Nat.cast_sub (le_of_lt hyD)]; push_cast; rfl
    have hb0_r : (scaleP : ℝ) * (512 * (scaleS : ℝ)) ≤ (b0 : ℝ) * (512 * (scaleS : ℝ) - (yNum : ℝ)) := by
      have htmp : (scaleP : ℝ) * ((512 * scaleS : ℕ) : ℝ) ≤ (b0 : ℝ) * ((512 * scaleS - yNum : ℕ) : ℝ) := by exact_mod_cast hb0
      rw [hsub_nat] at htmp; push_cast at htmp; exact htmp
    have h1u : 0 < 1 - u := by linarith
    have h1ueq : 1 - u = (512 * (scaleS : ℝ) - (yNum : ℝ)) / (512 * (scaleS : ℝ)) := by
      dsimp [u, y]; field_simp
    rw [inv_eq_one_div, div_le_iff₀ h1u, h1ueq]
    have : (b0 : ℝ) / (scaleP : ℝ) * ((512 * (scaleS : ℝ) - (yNum : ℝ)) / (512 * (scaleS : ℝ))) =
        (b0 : ℝ) * (512 * (scaleS : ℝ) - (yNum : ℝ)) / ((scaleP : ℝ) * (512 * (scaleS : ℝ))) := by ring
    rw [this, one_le_div (by positivity)]; exact hb0_r
  have hlog_lo : y ≤ Real.log h := by
    rw [Real.le_log_iff_exp_le hh_pos]
    have h1 := le_powUp 9 b0 (Real.exp u) (le_of_lt (Real.exp_pos u)) hb0_ge
    rw [← Real.exp_nat_mul] at h1
    have h512 : ((2 ^ 9 : ℕ) : ℝ) * u = y := by dsimp [u]; ring
    rw [h512] at h1
    have hup_r : ((powUp b0 9 : ℕ) : ℝ) * (scaleS : ℝ) ≤ (Hnum : ℝ) * (scaleP : ℝ) := by exact_mod_cast hup
    have h2 : ((powUp b0 9 : ℕ) : ℝ) / (scaleP : ℝ) ≤ h := by
      dsimp [h]; rw [div_le_div_iff₀ hP hS]; exact hup_r
    exact le_trans h1 h2
  have hfinal_r : (M : ℝ) * ((scaleP : ℝ) * (scaleS : ℝ)) <
      (Hnum : ℝ) * (scaleP : ℝ) + ((powDown a0 9 : ℕ) : ℝ) * (yNum : ℝ) := by exact_mod_cast hfinal
  have hM_lt : (M : ℝ) < h + ((powDown a0 9 : ℕ) : ℝ) / (scaleP : ℝ) * y := by
    have hPS : (0 : ℝ) < (scaleP : ℝ) * (scaleS : ℝ) := by positivity
    have h1 := (lt_div_iff₀ hPS).mpr hfinal_r
    have h2 : ((Hnum : ℝ) * (scaleP : ℝ) + ((powDown a0 9 : ℕ) : ℝ) * (yNum : ℝ)) / ((scaleP : ℝ) * (scaleS : ℝ)) =
        h + ((powDown a0 9 : ℕ) : ℝ) / (scaleP : ℝ) * y := by dsimp [h, y]; field_simp
    linarith
  have hsig_r : (ArithmeticFunction.sigma 1 n : ℝ) ≤ (M : ℝ) := by exact_mod_cast hsig
  have hexp_mono : Real.exp h ≤ Real.exp (harmonic n) := Real.exp_le_exp.mpr hh_le
  have hlog_mono : Real.log h ≤ Real.log (harmonic n) := Real.log_le_log hh_pos hh_le
  have hprod_le : ((powDown a0 9 : ℕ) : ℝ) / (scaleP : ℝ) * y ≤ Real.exp (harmonic n) * Real.log (harmonic n) := by
    have ha_nn : 0 ≤ ((powDown a0 9 : ℕ) : ℝ) / (scaleP : ℝ) := by positivity
    have he_nn : 0 ≤ Real.exp (harmonic n) := le_of_lt (Real.exp_pos _)
    calc ((powDown a0 9 : ℕ) : ℝ) / (scaleP : ℝ) * y ≤ Real.exp h * Real.log h := by nlinarith
      _ ≤ Real.exp (harmonic n) * Real.log (harmonic n) := by nlinarith
  linarith

private abbrev IntervalRec := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

private def intervals : List IntervalRec := [
  (2, 1, 1, 3, 150000000, 10029339790, 40530455, 10007922376),
  (3, 1, 1, 4, 183333333, 10035871399, 60577708, 10011845599),
  (4, 2, 2, 7, 208333333, 10040772888, 73344331, 10014345615),
  (6, 2, 2, 12, 244999999, 10047966050, 89530429, 10017517043),
  (8, 2, 3, 15, 271785713, 10053224038, 99886806, 10019547277),
  (10, 2, 3, 18, 292896824, 10057370039, 107352315, 10021011304),
  (12, 4, 3, 28, 310321066, 10060793259, 113118580, 10022142393),
  (16, 4, 4, 39, 338072896, 10066247859, 121664345, 10023819168),
  (20, 4, 4, 42, 359773960, 10070515233, 127870628, 10025037262),
  (24, 6, 5, 60, 377595810, 10074021128, 132693162, 10025983975),
  (30, 6, 5, 72, 399498702, 10078331501, 138316857, 10027088190),
  (36, 12, 6, 96, 417455906, 10081866749, 142701636, 10027949312),
  (48, 12, 7, 124, 445879699, 10087465076, 149269879, 10029239519),
  (60, 12, 8, 168, 467987016, 10091821446, 154094678, 10030187471),
  (72, 12, 9, 195, 486080985, 10095388350, 157876590, 10030930647),
  (84, 12, 9, 234, 501397269, 10098408660, 160969278, 10031538467),
  (96, 24, 10, 280, 514676274, 10101027950, 163574932, 10032050625),
  (120, 24, 11, 360, 536886776, 10105410486, 167786172, 10032878482),
  (144, 24, 12, 403, 555049652, 10108995751, 171102195, 10033530451),
  (168, 12, 13, 480, 570415211, 10112029821, 173823695, 10034065593),
  (180, 30, 14, 546, 577294688, 10113388529, 175018442, 10034300540),
  (210, 30, 15, 600, 592670127, 10116425855, 177637899, 10034815695),
  (240, 48, 16, 744, 605993533, 10119058544, 179853277, 10035251423),
  (288, 48, 18, 868, 624190987, 10122655432, 182801504, 10035831349),
  (336, 24, 18, 992, 639581257, 10125698442, 185228477, 10036308793),
  (360, 60, 20, 1170, 646470621, 10127060920, 186296001, 10036518815),
  (420, 60, 21, 1344, 661865838, 10130106216, 188640893, 10036980174),
  (480, 60, 23, 1560, 675204080, 10132745358, 190628718, 10037371313),
  (540, 60, 24, 1680, 686970785, 10135074114, 192349930, 10037710016),
  (600, 120, 26, 2016, 697497557, 10137157922, 193864919, 10038008157),
  (720, 120, 28, 2418, 715715769, 10140765273, 196433503, 10038513680),
  (840, 120, 30, 2880, 731120867, 10143816594, 198554858, 10038931222),
  (960, 120, 32, 3224, 744466514, 10146460726, 200356719, 10039285906),
  (1080, 180, 35, 3844, 756238970, 10148793731, 201919510, 10039593551),
  (1260, 180, 37, 4368, 771647347, 10151848083, 203928536, 10039989068),
  (1440, 240, 40, 5082, 784995444, 10154494764, 205636702, 10040325379),
  (1680, 300, 44, 6120, 800405444, 10157551129, 207572909, 10040706615),
  (1980, 180, 46, 6944, 816831101, 10160809932, 209596024, 10041104994),
  (2160, 360, 50, 7812, 825530047, 10162536195, 210651012, 10041312748),
  (2520, 360, 53, 9360, 840941638, 10165595257, 212493030, 10041675509),
  (2880, 480, 57, 10890, 854292124, 10168245942, 214061561, 10041984431),
  (3360, 420, 61, 12493, 869704485, 10171306848, 215842080, 10042335127),
  (3780, 420, 64, 14040, 881480929, 10173646270, 217181382, 10042598936),
  (4200, 480, 68, 16128, 892015451, 10175739428, 218364337, 10042831960),
  (4680, 360, 70, 16380, 902835356, 10177889732, 219564857, 10043068455),
  (5040, 1, 70, 19344, 910245224, 10179362597, 220378729, 10043228789)
]

private def checkChain : ℕ → ℕ → List IntervalRec → Bool
  | _, _, [] => true
  | curN, curAcc, t :: rest =>
    let acc' := hLoStep (t.1 - curN) curN curAcc
    (curN ≤ t.1) &&
    (t.2.2.2.2.1 ≤ acc') &&
    checkIntervalNoH t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2 &&
    checkChain t.1 acc' rest

private lemma chain_sound : ∀ (L : List IntervalRec) (curN curAcc : ℕ),
    checkChain curN curAcc L = true →
    (curAcc : ℝ) / (scaleS : ℝ) ≤ (harmonic curN : ℝ) →
    ∀ t ∈ L,
      (t.2.2.2.2.1 : ℝ) / (scaleS : ℝ) ≤ (harmonic t.1 : ℝ) ∧
      checkIntervalNoH t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2 = true
  | [], _, _, _, _, _, ht => by cases ht
  | t :: rest, curN, curAcc, hch, hacc, x, hx => by
    simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq] at hch
    rcases hch with ⟨⟨⟨hle, hHle⟩, hc⟩, hrest⟩
    have hacc' : (hLoStep (t.1 - curN) curN curAcc : ℝ) / (scaleS : ℝ) ≤ (harmonic t.1 : ℝ) := by
      have h1 := hLoStep_le (t.1 - curN) curN curAcc hacc
      rwa [Nat.add_sub_cancel' hle] at h1
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · refine ⟨le_trans ?_ hacc', hc⟩
      have hS : (0 : ℝ) < (scaleS : ℝ) := by norm_num [scaleS]
      gcongr
    · exact chain_sound rest t.1 (hLoStep (t.1 - curN) curN curAcc) hrest hacc' x hmem

private lemma all_intervals_chain : checkChain 0 0 intervals = true := by
  decide +kernel

private def checkCover (cur : ℕ) : List IntervalRec → Bool
  | [] => 5041 ≤ cur
  | t :: rest =>
    (t.1 == cur) &&
    (t.1 + t.2.1 ≤ (t.2.2.1 + 1) * (t.2.2.1 + 1)) &&
    checkCover (cur + t.2.1) rest

private lemma cover_of_checkCover : ∀ (L : List IntervalRec) (cur n : ℕ),
    checkCover cur L = true → cur ≤ n → n ≤ 5040 →
    ∃ t ∈ L, t.1 ≤ n ∧ n < t.1 + t.2.1 ∧ n < (t.2.2.1 + 1) * (t.2.2.1 + 1)
  | [], cur, n, hc, h1, h2 => by
    simp only [checkCover, decide_eq_true_eq] at hc
    omega
  | t :: rest, cur, n, hc, h1, h2 => by
    simp only [checkCover, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨heq, hsq⟩, hrest⟩
    by_cases hlt : n < cur + t.2.1
    · exact ⟨t, List.mem_cons_self .., by omega, by omega, by omega⟩
    · obtain ⟨u, hu, h1', h2', h3'⟩ := cover_of_checkCover rest (cur + t.2.1) n hrest (by omega) h2
      exact ⟨u, List.mem_cons_of_mem t hu, h1', h2', h3'⟩

private lemma cover_ok_bool : checkCover 2 intervals = true := by
  decide +kernel

private def checkSigmaRangeB (s lo : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | len + 1, M => (sigmaSqrtB s (lo + len) ≤ M) && checkSigmaRangeB s lo len M

private lemma sigmaSqrtB_le_of_check (s lo M : ℕ) : ∀ len n,
    checkSigmaRangeB s lo len M = true → lo ≤ n → n < lo + len → sigmaSqrtB s n ≤ M
  | 0, _, _, h1, h2 => by omega
  | len + 1, n, h, h1, h2 => by
    simp only [checkSigmaRangeB, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases heq : n = lo + len
    · subst heq; exact h.1
    · exact sigmaSqrtB_le_of_check s lo M len n h.2 h1 (by omega)

private lemma checkSigmaRangeB_add (s lo M len1 : ℕ) : ∀ len2,
    checkSigmaRangeB s lo len1 M = true →
    checkSigmaRangeB s (lo + len1) len2 M = true →
    checkSigmaRangeB s lo (len1 + len2) M = true
  | 0, h1, _ => h1
  | len2 + 1, h1, h2 => by
    simp only [checkSigmaRangeB, Bool.and_eq_true, decide_eq_true_eq] at h2 ⊢
    exact ⟨by simpa [Nat.add_assoc] using h2.1, checkSigmaRangeB_add s lo M len1 len2 h1 h2.2⟩

private lemma sig_c_0 : checkSigmaRangeB 1 2 1 3 = true := by decide +kernel
private lemma sig_c_1 : checkSigmaRangeB 1 3 1 4 = true := by decide +kernel
private lemma sig_c_2 : checkSigmaRangeB 2 4 2 7 = true := by decide +kernel
private lemma sig_c_3 : checkSigmaRangeB 2 6 2 12 = true := by decide +kernel
private lemma sig_c_4 : checkSigmaRangeB 3 8 2 15 = true := by decide +kernel
private lemma sig_c_5 : checkSigmaRangeB 3 10 2 18 = true := by decide +kernel
private lemma sig_c_6 : checkSigmaRangeB 3 12 4 28 = true := by decide +kernel
private lemma sig_c_7 : checkSigmaRangeB 4 16 4 39 = true := by decide +kernel
private lemma sig_c_8 : checkSigmaRangeB 4 20 4 42 = true := by decide +kernel
private lemma sig_c_9 : checkSigmaRangeB 5 24 6 60 = true := by decide +kernel
private lemma sig_c_10 : checkSigmaRangeB 5 30 6 72 = true := by decide +kernel
private lemma sig_c_11 : checkSigmaRangeB 6 36 12 96 = true := by decide +kernel
private lemma sig_c_12 : checkSigmaRangeB 7 48 12 124 = true := by decide +kernel
private lemma sig_c_13 : checkSigmaRangeB 8 60 12 168 = true := by decide +kernel
private lemma sig_c_14 : checkSigmaRangeB 9 72 12 195 = true := by decide +kernel
private lemma sig_c_15 : checkSigmaRangeB 9 84 12 234 = true := by decide +kernel
private lemma sig_c_16 : checkSigmaRangeB 10 96 24 280 = true := by decide +kernel
private lemma sig_c_17 : checkSigmaRangeB 11 120 24 360 = true := by decide +kernel
private lemma sig_c_18 : checkSigmaRangeB 12 144 24 403 = true := by decide +kernel
private lemma sig_c_19 : checkSigmaRangeB 13 168 12 480 = true := by decide +kernel
private lemma sig_c_20 : checkSigmaRangeB 14 180 30 546 = true := by decide +kernel
private lemma sig_c_21 : checkSigmaRangeB 15 210 30 600 = true := by decide +kernel
private lemma sig_c_22 : checkSigmaRangeB 16 240 48 744 = true := by decide +kernel
private lemma sig_c_23 : checkSigmaRangeB 18 288 48 868 = true := by decide +kernel
private lemma sig_c_24 : checkSigmaRangeB 18 336 24 992 = true := by decide +kernel
private lemma sig_c_25 : checkSigmaRangeB 20 360 60 1170 = true := by decide +kernel
private lemma sig_c_26 : checkSigmaRangeB 21 420 60 1344 = true := by decide +kernel
private lemma sig_c_27 : checkSigmaRangeB 23 480 60 1560 = true := by decide +kernel
private lemma sig_c_28 : checkSigmaRangeB 24 540 60 1680 = true := by decide +kernel
private lemma sig_c_29 : checkSigmaRangeB 26 600 90 2016 = true := by decide +kernel
private lemma sig_c_30 : checkSigmaRangeB 26 690 30 2016 = true := by decide +kernel
private lemma sig_int_29 : checkSigmaRangeB 26 600 120 2016 = true := checkSigmaRangeB_add 26 600 2016 90 30 (sig_c_29) sig_c_30
private lemma sig_c_31 : checkSigmaRangeB 28 720 90 2418 = true := by decide +kernel
private lemma sig_c_32 : checkSigmaRangeB 28 810 30 2418 = true := by decide +kernel
private lemma sig_int_30 : checkSigmaRangeB 28 720 120 2418 = true := checkSigmaRangeB_add 28 720 2418 90 30 (sig_c_31) sig_c_32
private lemma sig_c_33 : checkSigmaRangeB 30 840 90 2880 = true := by decide +kernel
private lemma sig_c_34 : checkSigmaRangeB 30 930 30 2880 = true := by decide +kernel
private lemma sig_int_31 : checkSigmaRangeB 30 840 120 2880 = true := checkSigmaRangeB_add 30 840 2880 90 30 (sig_c_33) sig_c_34
private lemma sig_c_35 : checkSigmaRangeB 32 960 90 3224 = true := by decide +kernel
private lemma sig_c_36 : checkSigmaRangeB 32 1050 30 3224 = true := by decide +kernel
private lemma sig_int_32 : checkSigmaRangeB 32 960 120 3224 = true := checkSigmaRangeB_add 32 960 3224 90 30 (sig_c_35) sig_c_36
private lemma sig_c_37 : checkSigmaRangeB 35 1080 90 3844 = true := by decide +kernel
private lemma sig_c_38 : checkSigmaRangeB 35 1170 90 3844 = true := by decide +kernel
private lemma sig_int_33 : checkSigmaRangeB 35 1080 180 3844 = true := checkSigmaRangeB_add 35 1080 3844 90 90 (sig_c_37) sig_c_38
private lemma sig_c_39 : checkSigmaRangeB 37 1260 90 4368 = true := by decide +kernel
private lemma sig_c_40 : checkSigmaRangeB 37 1350 90 4368 = true := by decide +kernel
private lemma sig_int_34 : checkSigmaRangeB 37 1260 180 4368 = true := checkSigmaRangeB_add 37 1260 4368 90 90 (sig_c_39) sig_c_40
private lemma sig_c_41 : checkSigmaRangeB 40 1440 90 5082 = true := by decide +kernel
private lemma sig_c_42 : checkSigmaRangeB 40 1530 90 5082 = true := by decide +kernel
private lemma sig_c_43 : checkSigmaRangeB 40 1620 60 5082 = true := by decide +kernel
private lemma sig_int_35 : checkSigmaRangeB 40 1440 240 5082 = true := checkSigmaRangeB_add 40 1440 5082 180 60 (checkSigmaRangeB_add 40 1440 5082 90 90 (sig_c_41) sig_c_42) sig_c_43
private lemma sig_c_44 : checkSigmaRangeB 44 1680 90 6120 = true := by decide +kernel
private lemma sig_c_45 : checkSigmaRangeB 44 1770 90 6120 = true := by decide +kernel
private lemma sig_c_46 : checkSigmaRangeB 44 1860 90 6120 = true := by decide +kernel
private lemma sig_c_47 : checkSigmaRangeB 44 1950 30 6120 = true := by decide +kernel
private lemma sig_int_36 : checkSigmaRangeB 44 1680 300 6120 = true := checkSigmaRangeB_add 44 1680 6120 270 30 (checkSigmaRangeB_add 44 1680 6120 180 90 (checkSigmaRangeB_add 44 1680 6120 90 90 (sig_c_44) sig_c_45) sig_c_46) sig_c_47
private lemma sig_c_48 : checkSigmaRangeB 46 1980 90 6944 = true := by decide +kernel
private lemma sig_c_49 : checkSigmaRangeB 46 2070 90 6944 = true := by decide +kernel
private lemma sig_int_37 : checkSigmaRangeB 46 1980 180 6944 = true := checkSigmaRangeB_add 46 1980 6944 90 90 (sig_c_48) sig_c_49
private lemma sig_c_50 : checkSigmaRangeB 50 2160 90 7812 = true := by decide +kernel
private lemma sig_c_51 : checkSigmaRangeB 50 2250 90 7812 = true := by decide +kernel
private lemma sig_c_52 : checkSigmaRangeB 50 2340 90 7812 = true := by decide +kernel
private lemma sig_c_53 : checkSigmaRangeB 50 2430 90 7812 = true := by decide +kernel
private lemma sig_int_38 : checkSigmaRangeB 50 2160 360 7812 = true := checkSigmaRangeB_add 50 2160 7812 270 90 (checkSigmaRangeB_add 50 2160 7812 180 90 (checkSigmaRangeB_add 50 2160 7812 90 90 (sig_c_50) sig_c_51) sig_c_52) sig_c_53
private lemma sig_c_54 : checkSigmaRangeB 53 2520 90 9360 = true := by decide +kernel
private lemma sig_c_55 : checkSigmaRangeB 53 2610 90 9360 = true := by decide +kernel
private lemma sig_c_56 : checkSigmaRangeB 53 2700 90 9360 = true := by decide +kernel
private lemma sig_c_57 : checkSigmaRangeB 53 2790 90 9360 = true := by decide +kernel
private lemma sig_int_39 : checkSigmaRangeB 53 2520 360 9360 = true := checkSigmaRangeB_add 53 2520 9360 270 90 (checkSigmaRangeB_add 53 2520 9360 180 90 (checkSigmaRangeB_add 53 2520 9360 90 90 (sig_c_54) sig_c_55) sig_c_56) sig_c_57
private lemma sig_c_58 : checkSigmaRangeB 57 2880 90 10890 = true := by decide +kernel
private lemma sig_c_59 : checkSigmaRangeB 57 2970 90 10890 = true := by decide +kernel
private lemma sig_c_60 : checkSigmaRangeB 57 3060 90 10890 = true := by decide +kernel
private lemma sig_c_61 : checkSigmaRangeB 57 3150 90 10890 = true := by decide +kernel
private lemma sig_c_62 : checkSigmaRangeB 57 3240 90 10890 = true := by decide +kernel
private lemma sig_c_63 : checkSigmaRangeB 57 3330 30 10890 = true := by decide +kernel
private lemma sig_int_40 : checkSigmaRangeB 57 2880 480 10890 = true := checkSigmaRangeB_add 57 2880 10890 450 30 (checkSigmaRangeB_add 57 2880 10890 360 90 (checkSigmaRangeB_add 57 2880 10890 270 90 (checkSigmaRangeB_add 57 2880 10890 180 90 (checkSigmaRangeB_add 57 2880 10890 90 90 (sig_c_58) sig_c_59) sig_c_60) sig_c_61) sig_c_62) sig_c_63
private lemma sig_c_64 : checkSigmaRangeB 61 3360 90 12493 = true := by decide +kernel
private lemma sig_c_65 : checkSigmaRangeB 61 3450 90 12493 = true := by decide +kernel
private lemma sig_c_66 : checkSigmaRangeB 61 3540 90 12493 = true := by decide +kernel
private lemma sig_c_67 : checkSigmaRangeB 61 3630 90 12493 = true := by decide +kernel
private lemma sig_c_68 : checkSigmaRangeB 61 3720 60 12493 = true := by decide +kernel
private lemma sig_int_41 : checkSigmaRangeB 61 3360 420 12493 = true := checkSigmaRangeB_add 61 3360 12493 360 60 (checkSigmaRangeB_add 61 3360 12493 270 90 (checkSigmaRangeB_add 61 3360 12493 180 90 (checkSigmaRangeB_add 61 3360 12493 90 90 (sig_c_64) sig_c_65) sig_c_66) sig_c_67) sig_c_68
private lemma sig_c_69 : checkSigmaRangeB 64 3780 90 14040 = true := by decide +kernel
private lemma sig_c_70 : checkSigmaRangeB 64 3870 90 14040 = true := by decide +kernel
private lemma sig_c_71 : checkSigmaRangeB 64 3960 90 14040 = true := by decide +kernel
private lemma sig_c_72 : checkSigmaRangeB 64 4050 90 14040 = true := by decide +kernel
private lemma sig_c_73 : checkSigmaRangeB 64 4140 60 14040 = true := by decide +kernel
private lemma sig_int_42 : checkSigmaRangeB 64 3780 420 14040 = true := checkSigmaRangeB_add 64 3780 14040 360 60 (checkSigmaRangeB_add 64 3780 14040 270 90 (checkSigmaRangeB_add 64 3780 14040 180 90 (checkSigmaRangeB_add 64 3780 14040 90 90 (sig_c_69) sig_c_70) sig_c_71) sig_c_72) sig_c_73
private lemma sig_c_74 : checkSigmaRangeB 68 4200 90 16128 = true := by decide +kernel
private lemma sig_c_75 : checkSigmaRangeB 68 4290 90 16128 = true := by decide +kernel
private lemma sig_c_76 : checkSigmaRangeB 68 4380 90 16128 = true := by decide +kernel
private lemma sig_c_77 : checkSigmaRangeB 68 4470 90 16128 = true := by decide +kernel
private lemma sig_c_78 : checkSigmaRangeB 68 4560 90 16128 = true := by decide +kernel
private lemma sig_c_79 : checkSigmaRangeB 68 4650 30 16128 = true := by decide +kernel
private lemma sig_int_43 : checkSigmaRangeB 68 4200 480 16128 = true := checkSigmaRangeB_add 68 4200 16128 450 30 (checkSigmaRangeB_add 68 4200 16128 360 90 (checkSigmaRangeB_add 68 4200 16128 270 90 (checkSigmaRangeB_add 68 4200 16128 180 90 (checkSigmaRangeB_add 68 4200 16128 90 90 (sig_c_74) sig_c_75) sig_c_76) sig_c_77) sig_c_78) sig_c_79
private lemma sig_c_80 : checkSigmaRangeB 70 4680 90 16380 = true := by decide +kernel
private lemma sig_c_81 : checkSigmaRangeB 70 4770 90 16380 = true := by decide +kernel
private lemma sig_c_82 : checkSigmaRangeB 70 4860 90 16380 = true := by decide +kernel
private lemma sig_c_83 : checkSigmaRangeB 70 4950 90 16380 = true := by decide +kernel
private lemma sig_int_44 : checkSigmaRangeB 70 4680 360 16380 = true := checkSigmaRangeB_add 70 4680 16380 270 90 (checkSigmaRangeB_add 70 4680 16380 180 90 (checkSigmaRangeB_add 70 4680 16380 90 90 (sig_c_80) sig_c_81) sig_c_82) sig_c_83
private lemma sig_c_84 : checkSigmaRangeB 70 5040 1 19344 = true := by decide +kernel

private def checkOneSigma (t : IntervalRec) : Bool :=
  checkSigmaRangeB t.2.2.1 t.1 t.2.1 t.2.2.2.1

private lemma all_sigma_ok : intervals.all checkOneSigma = true := by
  have hs_0 : checkOneSigma (2, 1, 1, 3, 150000000, 10029339790, 40530455, 10007922376) = true := sig_c_0
  have hs_1 : checkOneSigma (3, 1, 1, 4, 183333333, 10035871399, 60577708, 10011845599) = true := sig_c_1
  have hs_2 : checkOneSigma (4, 2, 2, 7, 208333333, 10040772888, 73344331, 10014345615) = true := sig_c_2
  have hs_3 : checkOneSigma (6, 2, 2, 12, 244999999, 10047966050, 89530429, 10017517043) = true := sig_c_3
  have hs_4 : checkOneSigma (8, 2, 3, 15, 271785713, 10053224038, 99886806, 10019547277) = true := sig_c_4
  have hs_5 : checkOneSigma (10, 2, 3, 18, 292896824, 10057370039, 107352315, 10021011304) = true := sig_c_5
  have hs_6 : checkOneSigma (12, 4, 3, 28, 310321066, 10060793259, 113118580, 10022142393) = true := sig_c_6
  have hs_7 : checkOneSigma (16, 4, 4, 39, 338072896, 10066247859, 121664345, 10023819168) = true := sig_c_7
  have hs_8 : checkOneSigma (20, 4, 4, 42, 359773960, 10070515233, 127870628, 10025037262) = true := sig_c_8
  have hs_9 : checkOneSigma (24, 6, 5, 60, 377595810, 10074021128, 132693162, 10025983975) = true := sig_c_9
  have hs_10 : checkOneSigma (30, 6, 5, 72, 399498702, 10078331501, 138316857, 10027088190) = true := sig_c_10
  have hs_11 : checkOneSigma (36, 12, 6, 96, 417455906, 10081866749, 142701636, 10027949312) = true := sig_c_11
  have hs_12 : checkOneSigma (48, 12, 7, 124, 445879699, 10087465076, 149269879, 10029239519) = true := sig_c_12
  have hs_13 : checkOneSigma (60, 12, 8, 168, 467987016, 10091821446, 154094678, 10030187471) = true := sig_c_13
  have hs_14 : checkOneSigma (72, 12, 9, 195, 486080985, 10095388350, 157876590, 10030930647) = true := sig_c_14
  have hs_15 : checkOneSigma (84, 12, 9, 234, 501397269, 10098408660, 160969278, 10031538467) = true := sig_c_15
  have hs_16 : checkOneSigma (96, 24, 10, 280, 514676274, 10101027950, 163574932, 10032050625) = true := sig_c_16
  have hs_17 : checkOneSigma (120, 24, 11, 360, 536886776, 10105410486, 167786172, 10032878482) = true := sig_c_17
  have hs_18 : checkOneSigma (144, 24, 12, 403, 555049652, 10108995751, 171102195, 10033530451) = true := sig_c_18
  have hs_19 : checkOneSigma (168, 12, 13, 480, 570415211, 10112029821, 173823695, 10034065593) = true := sig_c_19
  have hs_20 : checkOneSigma (180, 30, 14, 546, 577294688, 10113388529, 175018442, 10034300540) = true := sig_c_20
  have hs_21 : checkOneSigma (210, 30, 15, 600, 592670127, 10116425855, 177637899, 10034815695) = true := sig_c_21
  have hs_22 : checkOneSigma (240, 48, 16, 744, 605993533, 10119058544, 179853277, 10035251423) = true := sig_c_22
  have hs_23 : checkOneSigma (288, 48, 18, 868, 624190987, 10122655432, 182801504, 10035831349) = true := sig_c_23
  have hs_24 : checkOneSigma (336, 24, 18, 992, 639581257, 10125698442, 185228477, 10036308793) = true := sig_c_24
  have hs_25 : checkOneSigma (360, 60, 20, 1170, 646470621, 10127060920, 186296001, 10036518815) = true := sig_c_25
  have hs_26 : checkOneSigma (420, 60, 21, 1344, 661865838, 10130106216, 188640893, 10036980174) = true := sig_c_26
  have hs_27 : checkOneSigma (480, 60, 23, 1560, 675204080, 10132745358, 190628718, 10037371313) = true := sig_c_27
  have hs_28 : checkOneSigma (540, 60, 24, 1680, 686970785, 10135074114, 192349930, 10037710016) = true := sig_c_28
  have hs_29 : checkOneSigma (600, 120, 26, 2016, 697497557, 10137157922, 193864919, 10038008157) = true := sig_int_29
  have hs_30 : checkOneSigma (720, 120, 28, 2418, 715715769, 10140765273, 196433503, 10038513680) = true := sig_int_30
  have hs_31 : checkOneSigma (840, 120, 30, 2880, 731120867, 10143816594, 198554858, 10038931222) = true := sig_int_31
  have hs_32 : checkOneSigma (960, 120, 32, 3224, 744466514, 10146460726, 200356719, 10039285906) = true := sig_int_32
  have hs_33 : checkOneSigma (1080, 180, 35, 3844, 756238970, 10148793731, 201919510, 10039593551) = true := sig_int_33
  have hs_34 : checkOneSigma (1260, 180, 37, 4368, 771647347, 10151848083, 203928536, 10039989068) = true := sig_int_34
  have hs_35 : checkOneSigma (1440, 240, 40, 5082, 784995444, 10154494764, 205636702, 10040325379) = true := sig_int_35
  have hs_36 : checkOneSigma (1680, 300, 44, 6120, 800405444, 10157551129, 207572909, 10040706615) = true := sig_int_36
  have hs_37 : checkOneSigma (1980, 180, 46, 6944, 816831101, 10160809932, 209596024, 10041104994) = true := sig_int_37
  have hs_38 : checkOneSigma (2160, 360, 50, 7812, 825530047, 10162536195, 210651012, 10041312748) = true := sig_int_38
  have hs_39 : checkOneSigma (2520, 360, 53, 9360, 840941638, 10165595257, 212493030, 10041675509) = true := sig_int_39
  have hs_40 : checkOneSigma (2880, 480, 57, 10890, 854292124, 10168245942, 214061561, 10041984431) = true := sig_int_40
  have hs_41 : checkOneSigma (3360, 420, 61, 12493, 869704485, 10171306848, 215842080, 10042335127) = true := sig_int_41
  have hs_42 : checkOneSigma (3780, 420, 64, 14040, 881480929, 10173646270, 217181382, 10042598936) = true := sig_int_42
  have hs_43 : checkOneSigma (4200, 480, 68, 16128, 892015451, 10175739428, 218364337, 10042831960) = true := sig_int_43
  have hs_44 : checkOneSigma (4680, 360, 70, 16380, 902835356, 10177889732, 219564857, 10043068455) = true := sig_int_44
  have hs_45 : checkOneSigma (5040, 1, 70, 19344, 910245224, 10179362597, 220378729, 10043228789) = true := sig_c_84
  simp only [intervals, List.all_cons, List.all_nil, Bool.and_true, hs_0, hs_1, hs_2, hs_3, hs_4, hs_5, hs_6, hs_7, hs_8, hs_9, hs_10, hs_11, hs_12, hs_13, hs_14, hs_15, hs_16, hs_17, hs_18, hs_19, hs_20, hs_21, hs_22, hs_23, hs_24, hs_25, hs_26, hs_27, hs_28, hs_29, hs_30, hs_31, hs_32, hs_33, hs_34, hs_35, hs_36, hs_37, hs_38, hs_39, hs_40, hs_41, hs_42, hs_43, hs_44, hs_45]

theorem OMA.solution : OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2.H1 := by
  intro n h1 h2
  obtain ⟨t, ht, hlo, hhi, hsq⟩ := cover_of_checkCover intervals 2 n cover_ok_bool (by omega) h2
  have hzero : ((0 : ℕ) : ℝ) / (scaleS : ℝ) ≤ (harmonic 0 : ℝ) := by simp [harmonic]
  obtain ⟨hHbound, hc⟩ := chain_sound intervals 0 0 all_intervals_chain hzero t ht
  have hs : checkSigmaRangeB t.2.2.1 t.1 t.2.1 t.2.2.2.1 = true :=
    List.all_eq_true.mp all_sigma_ok t ht
  have hsqrt : sigmaSqrtB t.2.2.1 n ≤ t.2.2.2.1 :=
    sigmaSqrtB_le_of_check t.2.2.1 t.1 t.2.2.2.1 t.2.1 n hs hlo hhi
  have hsig : ArithmeticFunction.sigma 1 n ≤ t.2.2.2.1 :=
    le_trans (sigma_le_sigmaSqrtB (by omega) hsq) hsqrt
  exact lagarias_of_checkInterval hc hHbound hlo hsig
