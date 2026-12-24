import OMAStatements.S_oeis_a214883

-- Credit: @tarnhold
-- Agent: antigravity
-- Model: Gemini 4 Carbon

private lemma lt_four_mul_five_pow (n : ℕ) : n < 4 * 5 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    omega

private lemma mod_mul_div_of_dvd {x a b : ℕ} (hb : 0 < b) (hdvd : b ∣ x) :
    (x % (a * b)) / b = (x / b) % a := by
  obtain ⟨q, rfl⟩ := hdvd
  rw [mul_comm a b, Nat.mul_mod_mul_left, Nat.mul_div_right _ hb, Nat.mul_div_right _ hb]

private lemma sixteen_pow_eq (k : ℕ) : 16 ^ k = 2 ^ (4 * k) := by
  rw [show (16 : ℕ) = 2 ^ 4 from rfl, ← pow_mul]

private lemma a_eq_pow_mod (n : ℕ) :
    OMA.S_oeis_a214883.a n = 2 ^ (4 * 5 ^ n - n) % 5 ^ n := by
  unfold OMA.S_oeis_a214883.a
  rw [sixteen_pow_eq]
  have h10 : 10 ^ n = 5 ^ n * 2 ^ n := by
    rw [show (10 : ℕ) = 5 * 2 from rfl, mul_pow]
  have hdvd : 2 ^ n ∣ 2 ^ (4 * 5 ^ n) :=
    Nat.pow_dvd_pow 2 (le_of_lt (lt_four_mul_five_pow n))
  rw [h10, mod_mul_div_of_dvd (by positivity) hdvd,
    Nat.pow_div (le_of_lt (lt_four_mul_five_pow n)) (by omega)]

private lemma five_pow_dvd_sixteen_pow_five_pow_sub_one (n : ℕ) :
    5 ^ (n + 1) ∣ 16 ^ (5 ^ n) - 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    set X := 16 ^ (5 ^ n)
    obtain ⟨u, hu⟩ := ih
    have hX_ge1 : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
    have hX_mod5 : X % 5 = 1 := by
      have h5dvd : 5 ∣ X - 1 := by
        have hpow : 5 ∣ 5 ^ (n + 1) := ⟨5 ^ n, by ring⟩
        exact dvd_trans hpow ⟨u, hu⟩
      obtain ⟨w, hw⟩ := h5dvd
      omega
    have hsum_mod5 : (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) % 5 = 0 := by
      have h2 : X ^ 2 % 5 = 1 := by rw [sq, Nat.mul_mod, hX_mod5]
      have h3 : X ^ 3 % 5 = 1 := by rw [pow_succ, Nat.mul_mod, h2, hX_mod5]
      have h4 : X ^ 4 % 5 = 1 := by rw [pow_succ, Nat.mul_mod, h3, hX_mod5]
      omega
    obtain ⟨v, hv⟩ : 5 ∣ X ^ 4 + X ^ 3 + X ^ 2 + X + 1 :=
      Nat.dvd_of_mod_eq_zero hsum_mod5
    have hpow5 : 16 ^ (5 ^ (n + 1)) - 1 = (X - 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) := by
      have hexp : 16 ^ (5 ^ (n + 1)) = X ^ 5 := by
        dsimp [X]
        rw [pow_succ, pow_mul]
      rw [hexp]
      have hX5_ge1 : 1 ≤ X ^ 5 := Nat.one_le_pow _ _ (by omega)
      zify [hX_ge1, hX5_ge1]
      ring
    refine ⟨u * v, ?_⟩
    rw [hpow5, hu, hv]
    ring

private lemma a_inv_char {n : ℕ} (hn : 1 ≤ n) :
    OMA.S_oeis_a214883.a n < 5 ^ n ∧
      (2 ^ n * OMA.S_oeis_a214883.a n) % 5 ^ n = 1 := by
  rw [a_eq_pow_mod]
  refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_add,
    Nat.add_sub_of_le (le_of_lt (lt_four_mul_five_pow n)), ← sixteen_pow_eq]
  obtain ⟨u, hu⟩ := five_pow_dvd_sixteen_pow_five_pow_sub_one n
  have hge1 : 1 ≤ 16 ^ (5 ^ n) := Nat.one_le_pow _ _ (by omega)
  have heq : 16 ^ (5 ^ n) = 5 ^ n * (5 * u) + 1 := by
    have hpow : 5 ^ (n + 1) * u = 5 ^ n * (5 * u) := by ring
    rw [hpow] at hu
    omega
  have h5gt1 : 1 < 5 ^ n := by
    obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
    rw [pow_succ]
    have : 1 ≤ 5 ^ d := Nat.one_le_pow _ _ (by omega)
    omega
  rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt h5gt1]

private noncomputable def eChar (m : ℕ) (z : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / (m : ℂ))

private lemma two_pi_I_ne_zero : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

private lemma eChar_zero (m : ℕ) : eChar m 0 = 1 := by
  simp [eChar]

private lemma eChar_add (m : ℕ) (z₁ z₂ : ℤ) :
    eChar m (z₁ + z₂) = eChar m z₁ * eChar m z₂ := by
  unfold eChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma eChar_nat_mul (m j : ℕ) (z : ℤ) :
    eChar m ((j : ℤ) * z) = (eChar m z) ^ j := by
  induction j with
  | zero => simp [eChar_zero]
  | succ j ih =>
    have hcast : ((j + 1 : ℕ) : ℤ) * z = (j : ℤ) * z + z := by
      push_cast
      ring
    rw [hcast, eChar_add, ih, pow_succ]

private lemma eChar_eq_one_iff {m : ℕ} (hm : 1 ≤ m) (z : ℤ) :
    eChar m z = 1 ↔ (m : ℤ) ∣ z := by
  have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  unfold eChar
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨q, hq⟩
    have hmul : 2 * (Real.pi : ℂ) * Complex.I * (z : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * ((q : ℂ) * (m : ℂ)) := by
      have h1 : 2 * (Real.pi : ℂ) * Complex.I * (z : ℂ) / (m : ℂ) * (m : ℂ) =
          (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (m : ℂ) :=
        congrArg (fun w : ℂ => w * (m : ℂ)) hq
      rw [div_mul_cancel₀ _ hm_ne] at h1
      linear_combination h1
    have hzc : (z : ℂ) = (q : ℂ) * (m : ℂ) :=
      mul_left_cancel₀ two_pi_I_ne_zero hmul
    have hzi : z = (m : ℤ) * q := by
      have hcast : (z : ℂ) = (((m : ℤ) * q : ℤ) : ℂ) := by
        push_cast
        linear_combination hzc
      exact_mod_cast hcast
    exact ⟨q, hzi⟩
  · rintro ⟨q, rfl⟩
    refine ⟨q, ?_⟩
    push_cast
    field_simp

private lemma eChar_add_mul_mod {m : ℕ} (hm : 1 ≤ m) (z q : ℤ) :
    eChar m (z + (m : ℤ) * q) = eChar m z := by
  rw [eChar_add, (eChar_eq_one_iff hm ((m : ℤ) * q)).mpr ⟨q, rfl⟩, mul_one]

private lemma eChar_nat_mod {m : ℕ} (hm : 1 ≤ m) (r u : ℕ) :
    eChar m ((r : ℤ) * (u : ℤ)) = eChar m ((r : ℤ) * ((u % m : ℕ) : ℤ)) := by
  have hdiv : (u : ℤ) = ((u % m : ℕ) : ℤ) + (m : ℤ) * ((u / m : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mod_add_div u m).symm
  have hmul : (r : ℤ) * (u : ℤ) =
      (r : ℤ) * ((u % m : ℕ) : ℤ) + (m : ℤ) * ((r : ℤ) * ((u / m : ℕ) : ℤ)) := by
    rw [hdiv]
    ring
  rw [hmul, eChar_add_mul_mod hm]

private lemma sum_eChar_orthog {m : ℕ} (hm : 1 ≤ m) (z : ℤ) :
    ∑ j ∈ Finset.range m, eChar m ((j : ℤ) * z) =
      if (m : ℤ) ∣ z then (m : ℂ) else 0 := by
  simp_rw [eChar_nat_mul]
  split_ifs with hdvd
  · have h1 : eChar m z = 1 := (eChar_eq_one_iff hm z).mpr hdvd
    simp [h1]
  · have hne1 : eChar m z ≠ 1 := mt (eChar_eq_one_iff hm z).mp hdvd
    rw [geom_sum_eq hne1 m, ← eChar_nat_mul]
    have hm1 : eChar m ((m : ℤ) * z) = 1 :=
      (eChar_eq_one_iff hm ((m : ℤ) * z)).mpr ⟨z, rfl⟩
    rw [hm1, sub_self, zero_div]

private lemma int_dvd_sub_iff_mod_eq {m : ℕ} (hm : 1 ≤ m) (u k : ℕ) :
    (m : ℤ) ∣ ((u : ℤ) - (k : ℤ)) ↔ u % m = k % m := by
  have hu : (u : ℤ) = (m : ℤ) * ((u / m : ℕ) : ℤ) + ((u % m : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod u m).symm
  have hk : (k : ℤ) = (m : ℤ) * ((k / m : ℕ) : ℤ) + ((k % m : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod k m).symm
  have hum_lt : ((u % m : ℕ) : ℤ) < (m : ℤ) := by
    exact_mod_cast Nat.mod_lt u (by omega)
  have hkm_lt : ((k % m : ℕ) : ℤ) < (m : ℤ) := by
    exact_mod_cast Nat.mod_lt k (by omega)
  constructor
  · rintro ⟨q, hq⟩
    set t : ℤ := q - ((u / m : ℕ) : ℤ) + ((k / m : ℕ) : ℤ) with ht_def
    have hdiff : ((u % m : ℕ) : ℤ) - ((k % m : ℕ) : ℤ) = (m : ℤ) * t := by
      rw [ht_def]
      linear_combination hq - hu + hk
    have ht0 : t = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : t ≤ -1 := by omega
        nlinarith
      · have hge : 1 ≤ t := by omega
        nlinarith
    rw [ht0, mul_zero] at hdiff
    omega
  · intro heq
    refine ⟨((u / m : ℕ) : ℤ) - ((k / m : ℕ) : ℤ), ?_⟩
    rw [hu, hk, heq]
    ring

private noncomputable def weylAvg (d r N : ℕ) : ℂ :=
  (∑ n ∈ Finset.Icc 1 N,
    Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) *
      (OMA.S_oeis_a214883.a n : ℂ) / (d : ℂ))) / (N : ℂ)

private lemma weylAvg_eq_eChar (d r N : ℕ) :
    weylAvg d r N =
      (∑ n ∈ Finset.Icc 1 N, eChar d ((r : ℤ) * (OMA.S_oeis_a214883.a n : ℤ))) / (N : ℂ) := by
  unfold weylAvg eChar
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  congr 1
  push_cast
  ring

private lemma weylAvg_gcd_scale {d r g N : ℕ} (hg : 0 < g) :
    weylAvg (d * g) (r * g) N = weylAvg d r N := by
  unfold weylAvg
  have hg_ne : (g : ℂ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  congr 1
  push_cast
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((r : ℂ) * (g : ℂ)) *
        (OMA.S_oeis_a214883.a n : ℂ) / ((d : ℂ) * (g : ℂ)) =
      (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (OMA.S_oeis_a214883.a n : ℂ) * (g : ℂ)) /
        ((d : ℂ) * (g : ℂ)) by ring]
  exact mul_div_mul_right _ _ hg_ne

private lemma count_fourier_identity {m k N : ℕ} (hm : 1 ≤ m) :
    (m : ℂ) * (OMA.S_oeis_a214883.count m k N : ℂ) =
      (N : ℂ) + ∑ j ∈ Finset.Ico 1 m,
        eChar m (- ((j : ℤ) * (k : ℤ))) *
          (∑ n ∈ Finset.Icc 1 N, eChar m ((j : ℤ) * (OMA.S_oeis_a214883.a n : ℤ))) := by
  unfold OMA.S_oeis_a214883.count
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  have hterm : ∀ n : ℕ,
      (m : ℂ) * ((if OMA.S_oeis_a214883.a n % m = k % m then 1 else 0 : ℕ) : ℂ) =
        ∑ j ∈ Finset.range m,
          eChar m ((j : ℤ) * ((OMA.S_oeis_a214883.a n : ℤ) - (k : ℤ))) := by
    intro n
    rw [sum_eChar_orthog hm]
    by_cases hmod : OMA.S_oeis_a214883.a n % m = k % m
    · have hdvd : (m : ℤ) ∣ ((OMA.S_oeis_a214883.a n : ℤ) - (k : ℤ)) :=
        (int_dvd_sub_iff_mod_eq hm _ _).mpr hmod
      simp [hmod, hdvd]
    · have hndvd : ¬ ((m : ℤ) ∣ ((OMA.S_oeis_a214883.a n : ℤ) - (k : ℤ))) :=
        mt (int_dvd_sub_iff_mod_eq hm _ _).mp hmod
      simp [hmod, hndvd]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hrange : Finset.range m = insert 0 (Finset.Ico 1 m) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hrange, Finset.sum_insert (by simp)]
  have h0 : ∑ x ∈ Finset.Icc 1 N,
      eChar m (((0 : ℕ) : ℤ) * ((OMA.S_oeis_a214883.a x : ℤ) - (k : ℤ))) = (N : ℂ) := by
    simp [eChar_zero]
  rw [h0]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [← eChar_add]
  congr 1
  ring

private lemma main_from_hyps
    (h1 : ∀ d r : ℕ, 1 < d → Nat.Coprime d 5 → IsPrimePow d → 1 ≤ r → r < d → Nat.Coprime r d →
      Filter.Tendsto (weylAvg d r) Filter.atTop (nhds 0))
    (h2 : ∀ d r : ℕ, 1 < d → Nat.Coprime d 5 → ¬ IsPrimePow d → 1 ≤ r → r < d → Nat.Coprime r d →
      Filter.Tendsto (weylAvg d r) Filter.atTop (nhds 0)) :
    type_of% @OMA.S_oeis_a214883.main := by
  have _hinv := @a_inv_char
  intro m k hm hm_cop5
  have hm_ne_r : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hm_ne_c : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hj_tendsto : ∀ j ∈ Finset.Ico 1 m,
      Filter.Tendsto
        (fun N : ℕ => eChar m (- ((j : ℤ) * (k : ℤ))) * weylAvg m j N)
        Filter.atTop (nhds 0) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    rcases hj with ⟨hj1, hjm⟩
    set g := j.gcd m
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left m (by omega)
    set r := j / g
    set d := m / g
    have hj_eq : j = r * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left j m)).symm
    have hm_eq : m = d * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right j m)).symm
    have hcop : Nat.Coprime r d := Nat.coprime_div_gcd_div_gcd hg_pos
    have hg_le_j : g ≤ j := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left j m)
    have hr1 : 1 ≤ r := by
      rcases eq_or_lt_of_le (Nat.zero_le r) with hr0 | hpos
      · rw [← hr0, zero_mul] at hj_eq
        omega
      · omega
    have hrd : r < d := by nlinarith
    have hd_gt1 : 1 < d := by omega
    have hd_cop5 : Nat.Coprime d 5 :=
      hm_cop5.coprime_dvd_left ⟨g, hm_eq⟩
    have hw_eq : weylAvg m j = weylAvg d r := by
      funext N
      rw [hm_eq, hj_eq, weylAvg_gcd_scale hg_pos]
    have hlim0 : Filter.Tendsto (weylAvg m j) Filter.atTop (nhds 0) := by
      rw [hw_eq]
      by_cases hpp : IsPrimePow d
      · exact h1 d r hd_gt1 hd_cop5 hpp hr1 hrd hcop
      · exact h2 d r hd_gt1 hd_cop5 hpp hr1 hrd hcop
    simpa using hlim0.const_mul (eChar m (- ((j : ℤ) * (k : ℤ))))
  have hsum_tendsto :
      Filter.Tendsto
        (fun N : ℕ => ∑ j ∈ Finset.Ico 1 m,
          eChar m (- ((j : ℤ) * (k : ℤ))) * weylAvg m j N)
        Filter.atTop (nhds 0) := by
    simpa using tendsto_finsetSum (Finset.Ico 1 m) hj_tendsto
  have hc_tendsto :
      Filter.Tendsto
        (fun N : ℕ => (1 / (m : ℂ)) + (1 / (m : ℂ)) *
          ∑ j ∈ Finset.Ico 1 m, eChar m (- ((j : ℤ) * (k : ℤ))) * weylAvg m j N)
        Filter.atTop (nhds (1 / (m : ℂ))) := by
    have hmul := hsum_tendsto.const_mul (1 / (m : ℂ))
    rw [mul_zero] at hmul
    simpa using hmul.const_add (1 / (m : ℂ))
  have hre_tendsto := (Complex.continuous_re.tendsto (1 / (m : ℂ))).comp hc_tendsto
  have hre_target : (1 / (m : ℂ)).re = 1 / (m : ℝ) := by
    have hcast_m : (1 / (m : ℂ)) = (((1 / (m : ℝ)) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast_m, Complex.ofReal_re]
  rw [← hre_target]
  refine hre_tendsto.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
  have hN_ne_c : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  change (1 / (m : ℂ) + (1 / (m : ℂ)) *
      ∑ j ∈ Finset.Ico 1 m, eChar m (- ((j : ℤ) * (k : ℤ))) * weylAvg m j N).re =
    (OMA.S_oeis_a214883.count m k N : ℝ) / (N : ℝ)
  have hid := count_fourier_identity (k := k) (N := N) hm
  have hdiv : ((OMA.S_oeis_a214883.count m k N : ℂ) / (N : ℂ)) =
      (1 / (m : ℂ)) + (1 / (m : ℂ)) *
        ∑ j ∈ Finset.Ico 1 m, eChar m (- ((j : ℤ) * (k : ℤ))) * weylAvg m j N := by
    have hpull : ∀ j : ℕ, eChar m (- ((j : ℤ) * (k : ℤ))) * weylAvg m j N =
        (eChar m (- ((j : ℤ) * (k : ℤ))) *
          ∑ n ∈ Finset.Icc 1 N, eChar m ((j : ℤ) * (OMA.S_oeis_a214883.a n : ℤ))) / (N : ℂ) := by
      intro j
      rw [weylAvg_eq_eChar]
      ring
    simp_rw [hpull, ← Finset.sum_div]
    apply mul_left_cancel₀ hm_ne_c
    have lhs_eq : (m : ℂ) * ((OMA.S_oeis_a214883.count m k N : ℂ) / (N : ℂ)) =
        ((m : ℂ) * (OMA.S_oeis_a214883.count m k N : ℂ)) / (N : ℂ) := by ring
    rw [lhs_eq, hid]
    field_simp
  rw [← hdiv]
  have hcast : ((OMA.S_oeis_a214883.count m k N : ℂ) / (N : ℂ)) =
      (((OMA.S_oeis_a214883.count m k N : ℝ) / (N : ℝ) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.ofReal_re]

namespace OMA.R_oeis_a214883_R1

/-- Vanishing of normalized Weyl exponential sums of A214883 at all prime-power moduli d > 1
coprime to 5 and primitive frequencies gcd(r, d) = 1. -/
def H1 : Prop :=
  ∀ d r : ℕ, 1 < d → Nat.Coprime d 5 → IsPrimePow d → 1 ≤ r → r < d → Nat.Coprime r d →
    Filter.Tendsto
      (fun N : ℕ =>
        (∑ n ∈ Finset.Icc 1 N,
          Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) *
            (OMA.S_oeis_a214883.a n : ℂ) / (d : ℂ))) / (N : ℂ))
      Filter.atTop (nhds 0)

/-- Vanishing of normalized Weyl exponential sums of A214883 at all composite multi-prime moduli
d > 1 coprime to 5 and primitive frequencies gcd(r, d) = 1. -/
def H2 : Prop :=
  ∀ d r : ℕ, 1 < d → Nat.Coprime d 5 → ¬ IsPrimePow d → 1 ≤ r → r < d → Nat.Coprime r d →
    Filter.Tendsto
      (fun N : ℕ =>
        (∑ n ∈ Finset.Icc 1 N,
          Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) *
            (OMA.S_oeis_a214883.a n : ℂ) / (d : ℂ))) / (N : ℂ))
      Filter.atTop (nhds 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a214883.main :=
  main_from_hyps

private lemma necessity_aux
    (hmain : type_of% @OMA.S_oeis_a214883.main)
    {d r : ℕ} (hd1 : 1 < d) (hd_cop5 : Nat.Coprime d 5) (hr1 : 1 ≤ r) (hrd : r < d) :
    Filter.Tendsto (weylAvg d r) Filter.atTop (nhds 0) := by
  have hd_ge1 : 1 ≤ d := by omega
  have hpart : ∀ N : ℕ,
      weylAvg d r N =
        ∑ k ∈ Finset.range d,
          eChar d ((r : ℤ) * (k : ℤ)) * ((OMA.S_oeis_a214883.count d k N : ℂ) / (N : ℂ)) := by
    intro N
    rw [weylAvg_eq_eChar]
    have hsum_eq :
        (∑ n ∈ Finset.Icc 1 N, eChar d ((r : ℤ) * (OMA.S_oeis_a214883.a n : ℤ))) =
          ∑ k ∈ Finset.range d,
            eChar d ((r : ℤ) * (k : ℤ)) * (OMA.S_oeis_a214883.count d k N : ℂ) := by
      unfold OMA.S_oeis_a214883.count
      have hterm : ∀ n : ℕ,
          eChar d ((r : ℤ) * (OMA.S_oeis_a214883.a n : ℤ)) =
            ∑ k ∈ Finset.range d,
              if OMA.S_oeis_a214883.a n % d = k % d then eChar d ((r : ℤ) * (k : ℤ)) else 0 := by
        intro n
        set k₀ := OMA.S_oeis_a214883.a n % d
        have hk₀_lt : k₀ < d := Nat.mod_lt _ (by omega)
        rw [eChar_nat_mod hd_ge1 r (OMA.S_oeis_a214883.a n)]
        have hcong :
            (∑ k ∈ Finset.range d,
              if k₀ = k % d then eChar d ((r : ℤ) * (k : ℤ)) else 0) =
            ∑ k ∈ Finset.range d,
              if k = k₀ then eChar d ((r : ℤ) * (k : ℤ)) else 0 := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [Finset.mem_range] at hk
          rw [Nat.mod_eq_of_lt hk]
          by_cases hkk : k = k₀
          · subst hkk; simp
          · have hne : k₀ ≠ k := Ne.symm hkk
            simp [hkk, hne]
        rw [hcong, Finset.sum_ite_eq' (Finset.range d) k₀,
          if_pos (Finset.mem_range.mpr hk₀_lt)]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      split_ifs <;> simp
    rw [hsum_eq, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hterm_lim : ∀ k ∈ Finset.range d,
      Filter.Tendsto
        (fun N : ℕ => eChar d ((r : ℤ) * (k : ℤ)) *
          ((OMA.S_oeis_a214883.count d k N : ℂ) / (N : ℂ)))
        Filter.atTop (nhds (eChar d ((r : ℤ) * (k : ℤ)) * (1 / (d : ℂ)))) := by
    intro k _
    have hreal := hmain d k hd_ge1 hd_cop5
    have hcomp := (Complex.continuous_ofReal.tendsto (1 / (d : ℝ))).comp hreal
    have hcomp' : Filter.Tendsto
        (fun N : ℕ => ((OMA.S_oeis_a214883.count d k N : ℂ) / (N : ℂ)))
        Filter.atTop (nhds (1 / (d : ℂ))) := by
      convert hcomp using 1
      · funext N
        dsimp [Function.comp]
        push_cast
        rfl
      · congr 1
        push_cast
        rfl
    exact hcomp'.const_mul (eChar d ((r : ℤ) * (k : ℤ)))
  have hsum_lim := tendsto_finsetSum (Finset.range d) hterm_lim
  have hzero : (∑ k ∈ Finset.range d, eChar d ((r : ℤ) * (k : ℤ)) * (1 / (d : ℂ))) = 0 := by
    rw [← Finset.sum_mul]
    have hcomm : (∑ k ∈ Finset.range d, eChar d ((r : ℤ) * (k : ℤ))) =
        ∑ k ∈ Finset.range d, eChar d ((k : ℤ) * (r : ℤ)) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_comm (r : ℤ) (k : ℤ)]
    rw [hcomm, sum_eChar_orthog hd_ge1 (r : ℤ)]
    have hndvd : ¬ ((d : ℤ) ∣ (r : ℤ)) := by
      rintro ⟨q, hq⟩
      have hdn : d ∣ r := by
        have hq_nonneg : 0 ≤ q := by nlinarith
        lift q to ℕ using hq_nonneg
        exact ⟨q, by exact_mod_cast hq⟩
      have hle : d ≤ r := Nat.le_of_dvd hr1 hdn
      omega
    rw [if_neg hndvd, zero_mul]
  rw [hzero] at hsum_lim
  simpa [← hpart] using hsum_lim

private lemma necessity_of_hyps
    (hmain : type_of% @OMA.S_oeis_a214883.main) :
    H1 ∧ H2 := by
  exact ⟨fun _ _ hd1 hd_cop5 _ hr1 hrd _ => necessity_aux hmain hd1 hd_cop5 hr1 hrd,
    fun _ _ hd1 hd_cop5 _ hr1 hrd _ => necessity_aux hmain hd1 hd_cop5 hr1 hrd⟩

end OMA.R_oeis_a214883_R1
