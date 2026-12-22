import OMAStatements.S_oeis_a075127

-- Credit: @tarnhold
-- Agent: antigravity
-- Model: Gemini 4 Carbon

open OMA.S_oeis_a075127

private lemma perfectPower_pos {n : ℕ} (h : IsPerfectPower n) : 1 ≤ n := by
  obtain ⟨m, k, hm, _, rfl⟩ := h
  exact Nat.one_le_pow k m hm

private lemma not_perfectPower_three : ¬IsPerfectPower 3 := by
  rintro ⟨m, k, hm1, hk2, hmk⟩
  by_cases hm2 : 2 ≤ m
  · have h4 : 4 ≤ m ^ k := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ m ^ 2 := Nat.pow_le_pow_left hm2 2
        _ ≤ m ^ k := Nat.pow_le_pow_right (by omega) hk2
    omega
  · have hm_eq : m = 1 := by omega
    rw [hm_eq, one_pow] at hmk
    omega

private lemma perfectPower_sq_or_odd_prime {n : ℕ} (hn2 : 2 ≤ n) (hp : IsPerfectPower n) :
    (∃ x : ℕ, 2 ≤ x ∧ x ^ 2 = n) ∨
    (∃ u p : ℕ, 2 ≤ u ∧ p.Prime ∧ Odd p ∧ u ^ p = n) := by
  obtain ⟨m, k, hm1, hk2, rfl⟩ := hp
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have hm_eq : m = 1 := by omega
    rw [hm_eq, one_pow] at hn2
    omega
  by_cases hev : Even k
  · obtain ⟨j, rfl⟩ := hev
    have hj1 : 1 ≤ j := by omega
    left
    refine ⟨m ^ j, ?_, ?_⟩
    · calc 2 = 2 ^ 1 := by decide
        _ ≤ m ^ 1 := Nat.pow_le_pow_left hm2 1
        _ ≤ m ^ j := Nat.pow_le_pow_right (by omega) hj1
    · rw [← pow_mul, show j * 2 = j + j by omega]
  · right
    have hk_ne1 : k ≠ 1 := by omega
    set p := k.minFac
    have hp_prime : p.Prime := Nat.minFac_prime hk_ne1
    have hp_dvd : p ∣ k := Nat.minFac_dvd k
    obtain ⟨j, hk_eq⟩ := hp_dvd
    have hp_odd : Odd p := by
      rcases hp_prime.eq_two_or_odd' with hp2 | hodd
      · rw [hp2] at hk_eq
        exfalso
        exact hev ⟨j, by omega⟩
      · exact hodd
    have hj1 : 1 ≤ j := by
      by_contra hj0
      have : j = 0 := by omega
      rw [this, mul_zero] at hk_eq
      omega
    refine ⟨m ^ j, p, ?_, hp_prime, hp_odd, ?_⟩
    · calc 2 = 2 ^ 1 := by decide
        _ ≤ m ^ 1 := Nat.pow_le_pow_left hm2 1
        _ ≤ m ^ j := Nat.pow_le_pow_right (by omega) hj1
    · rw [← pow_mul, mul_comm j p, ← hk_eq]

private def pellPair : ℕ → ℕ × ℕ
  | 0 => (3, 2)
  | r + 1 =>
    let (x, y) := pellPair r
    (3 * x + 4 * y, 2 * x + 3 * y)

private lemma pellPair_spec (r : ℕ) :
    3 ≤ (pellPair r).1 ∧ 2 ≤ (pellPair r).2 ∧
    (pellPair r).1 ^ 2 = 2 * (pellPair r).2 ^ 2 + 1 ∧
    Odd (pellPair r).1 := by
  induction r with
  | zero =>
    refine ⟨by decide, by decide, by decide, ⟨1, by decide⟩⟩
  | succ r ih =>
    obtain ⟨hx, hy, hpell, ⟨u, hu⟩⟩ := ih
    simp only [pellPair]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · calc (3 * (pellPair r).1 + 4 * (pellPair r).2) ^ 2
          = 9 * (pellPair r).1 ^ 2 + 24 * (pellPair r).1 * (pellPair r).2 +
              16 * (pellPair r).2 ^ 2 := by ring
        _ = 9 * (2 * (pellPair r).2 ^ 2 + 1) + 24 * (pellPair r).1 * (pellPair r).2 +
              16 * (pellPair r).2 ^ 2 := by rw [hpell]
        _ = 8 * (2 * (pellPair r).2 ^ 2 + 1) + 24 * (pellPair r).1 * (pellPair r).2 +
              18 * (pellPair r).2 ^ 2 + 1 := by ring
        _ = 8 * (pellPair r).1 ^ 2 + 24 * (pellPair r).1 * (pellPair r).2 +
              18 * (pellPair r).2 ^ 2 + 1 := by rw [← hpell]
        _ = 2 * (2 * (pellPair r).1 + 3 * (pellPair r).2) ^ 2 + 1 := by ring
    · refine ⟨3 * u + 2 * (pellPair r).2 + 1, ?_⟩
      omega

private lemma pellPair_fst_step_lt (r : ℕ) :
    (pellPair r).1 < (pellPair (r + 1)).1 := by
  have h := pellPair_spec r
  simp only [pellPair]
  omega

private lemma pell_descent (x : ℕ) :
    ∀ y : ℕ, 2 ≤ x → 2 ≤ y → x ^ 2 = 2 * y ^ 2 + 1 →
      ∃ r : ℕ, pellPair r = (x, y) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro y hx2 hy2 hpell
    by_cases hy_eq : y = 2
    · subst hy_eq
      have hx3 : x = 3 := by nlinarith
      subst hx3
      exact ⟨0, rfl⟩
    · have hy3 : 3 ≤ y := by omega
      set x' : ℤ := 3 * (x : ℤ) - 4 * (y : ℤ)
      set y' : ℤ := 3 * (y : ℤ) - 2 * (x : ℤ)
      have hpellZ : (x : ℤ) ^ 2 = 2 * (y : ℤ) ^ 2 + 1 := by exact_mod_cast hpell
      have hy'_sq : (3 * (y : ℤ)) ^ 2 - (2 * (x : ℤ)) ^ 2 = (y : ℤ) ^ 2 - 4 := by
        linear_combination -4 * hpellZ
      have hy'_pos : 1 ≤ y' := by
        have hdiff : 5 ≤ (3 * (y : ℤ)) ^ 2 - (2 * (x : ℤ)) ^ 2 := by nlinarith
        nlinarith
      have hx'_pell : x' ^ 2 = 2 * y' ^ 2 + 1 := by
        unfold x' y'
        linear_combination hpellZ
      have hx'_nonneg : 0 ≤ x' := by
        have hdiff : (3 * (x : ℤ)) ^ 2 - (4 * (y : ℤ)) ^ 2 = 2 * (y : ℤ) ^ 2 + 9 := by
          linear_combination 9 * hpellZ
        nlinarith
      have hy'_ge2 : 2 ≤ y' := by
        by_contra hlt
        have hy1 : y' = 1 := by omega
        rw [hy1] at hx'_pell
        rcases lt_or_ge x' 2 with hx_lt2 | hx_ge2
        · have hx01 : x' = 0 ∨ x' = 1 := by omega
          rcases hx01 with h0 | h1
          · rw [h0] at hx'_pell; omega
          · rw [h1] at hx'_pell; omega
        · nlinarith
      have hx'_ge2 : 2 ≤ x' := by nlinarith
      have hx'_lt : x' < (x : ℤ) := by
        have hdiff : (4 * (y : ℤ)) ^ 2 - (2 * (x : ℤ)) ^ 2 = 8 * (y : ℤ) ^ 2 - 4 := by
          linear_combination -4 * hpellZ
        unfold x'
        nlinarith
      set ux : ℕ := x'.toNat
      set uy : ℕ := y'.toNat
      have hux : (ux : ℤ) = x' := Int.toNat_of_nonneg (by omega)
      have huy : (uy : ℤ) = y' := Int.toNat_of_nonneg (by omega)
      have hux_lt : ux < x := by zify; omega
      have hux2 : 2 ≤ ux := by zify; omega
      have huy2 : 2 ≤ uy := by zify; omega
      have hupell : ux ^ 2 = 2 * uy ^ 2 + 1 := by
        zify
        rw [hux, huy]
        exact hx'_pell
      obtain ⟨r, hr⟩ := ih ux hux_lt uy hux2 huy2 hupell
      refine ⟨r + 1, ?_⟩
      simp only [pellPair, hr]
      have hx_rec : 3 * ux + 4 * uy = x := by
        zify; rw [hux, huy]; unfold x' y'; ring
      have hy_rec : 2 * ux + 3 * uy = y := by
        zify; rw [hux, huy]; unfold x' y'; ring
      rw [hx_rec, hy_rec]

private lemma pell_sq_rec (r : ℕ) :
    ((pellPair (r + 3)).1 ^ 2 : ℤ) =
      35 * ((pellPair (r + 2)).1 ^ 2 : ℤ) -
      35 * ((pellPair (r + 1)).1 ^ 2 : ℤ) +
      ((pellPair r).1 ^ 2 : ℤ) := by
  simp only [pellPair]
  push_cast
  ring

private def safeEnum : ℕ → ℕ
  | 0 => 9
  | 1 => 243
  | r + 2 => (pellPair (r + 1)).1 ^ 2

private lemma safeEnum_step_lt (j : ℕ) : safeEnum j < safeEnum (j + 1) := by
  match j with
  | 0 => decide
  | 1 => decide
  | r + 2 =>
    simp only [safeEnum]
    exact Nat.pow_lt_pow_left (pellPair_fst_step_lt (r + 1)) (by decide)

private lemma safeEnum_strictMono : StrictMono safeEnum :=
  strictMono_nat_of_lt_succ safeEnum_step_lt

private lemma isSafe_243 : IsSafePerfectPower 243 := by
  refine ⟨⟨3, 5, by decide, by decide, by decide⟩, ⟨121, by decide⟩,
    ⟨11, 2, by decide, by decide, by decide⟩⟩

private lemma isSafe_pell (r : ℕ) : IsSafePerfectPower ((pellPair r).1 ^ 2) := by
  obtain ⟨hx, hy, hpell, ⟨u, hu⟩⟩ := pellPair_spec r
  refine ⟨⟨(pellPair r).1, 2, by omega, by decide, rfl⟩, ?_, ?_⟩
  · refine ⟨2 * u ^ 2 + 2 * u, ?_⟩
    rw [hu]; ring
  · rw [hpell, show (2 * (pellPair r).2 ^ 2 + 1 - 1) / 2 = (pellPair r).2 ^ 2 by omega]
    exact ⟨(pellPair r).2, 2, by omega, by decide, rfl⟩

private lemma isSafe_iff_in_safeEnum
    (h₁ : ∀ x u q : ℕ, 3 ≤ x → 2 ≤ u → q.Prime → Odd q → x ^ 2 ≠ 2 * u ^ q + 1)
    (h₂ : ∀ m p : ℕ, 3 ≤ m → Odd m → p.Prime → Odd p →
      IsPerfectPower ((m ^ p - 1) / 2) → m ^ p = 243)
    (n : ℕ) :
    IsSafePerfectPower n ↔ ∃ j : ℕ, safeEnum j = n := by
  constructor
  · rintro ⟨hpn, ⟨w, hw⟩, hph⟩
    have hh1 : 1 ≤ (n - 1) / 2 := perfectPower_pos hph
    have hn_eq : n = 2 * ((n - 1) / 2) + 1 := by omega
    have hh2 : 2 ≤ (n - 1) / 2 := by
      by_contra hlt
      have : n = 3 := by omega
      subst this
      exact not_perfectPower_three hpn
    have hn5 : 5 ≤ n := by omega
    rcases perfectPower_sq_or_odd_prime (by omega) hpn with ⟨x, hx2, rfl⟩ | ⟨m, p, hm2, hp_pr, hp_odd, rfl⟩
    · have hx3 : 3 ≤ x := by nlinarith
      rcases perfectPower_sq_or_odd_prime hh2 hph with ⟨y, hy2, hy_eq⟩ | ⟨u, q, hu2, hq_pr, hq_odd, hu_eq⟩
      · have hpell : x ^ 2 = 2 * y ^ 2 + 1 := by omega
        obtain ⟨r, hr⟩ := pell_descent x y hx2 hy2 hpell
        have hxr : (pellPair r).1 = x := by rw [hr]
        match r with
        | 0 =>
          have : x = 3 := by rw [← hxr]; rfl
          subst this
          exact ⟨0, rfl⟩
        | r + 1 =>
          refine ⟨r + 2, ?_⟩
          simp [safeEnum, hxr]
      · exfalso
        exact h₁ x u q hx3 hu2 hq_pr hq_odd (by omega)
    · have hm_odd : Odd m := by
        by_contra hnot_odd
        rw [Nat.not_odd_iff_even] at hnot_odd
        obtain ⟨v, hv⟩ := hnot_odd
        obtain ⟨t, ht⟩ := hp_odd
        have hdiv : 2 ∣ m ^ p := dvd_pow ⟨v, by omega⟩ (by omega : p ≠ 0)
        omega
      have hm3 : 3 ≤ m := by
        obtain ⟨v, rfl⟩ := hm_odd
        omega
      have h243 := h₂ m p hm3 hm_odd hp_pr hp_odd hph
      exact ⟨1, h243.symm⟩
  · rintro ⟨j, rfl⟩
    match j with
    | 0 => exact isSafe_pell 0
    | 1 => exact isSafe_243
    | r + 2 => exact isSafe_pell (r + 1)

private lemma strictMono_eq_of_same_pred {p : ℕ → Prop} {f : ℕ → ℕ}
    (hf : StrictMono f) (hp : ∀ m, p m ↔ ∃ k, f k = m) :
    ∀ k, Nat.nth p k = f k := by
  have hinf : (Set.ofPred p).Infinite := by
    refine Set.infinite_of_injective_forall_mem hf.injective ?_
    intro k
    exact (hp (f k)).mpr ⟨k, rfl⟩
  have hg_mono : StrictMono (Nat.nth p) := Nat.nth_strictMono hinf
  have hg_mem : ∀ k, p (Nat.nth p k) := Nat.nth_mem_of_infinite hinf
  have hg_surj : ∀ m, p m → ∃ j, Nat.nth p j = m := by
    let _ : DecidablePred p := Classical.decPred p
    intro m hm
    exact ⟨Nat.count p m, Nat.nth_count hm⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    obtain ⟨j₁, hj₁⟩ := (hp (Nat.nth p k)).mp (hg_mem k)
    have hkj₁ : k ≤ j₁ := by
      by_contra hlt
      have hlt' : j₁ < k := by omega
      have heq := ih j₁ hlt'
      rw [hj₁] at heq
      exact absurd (hg_mono.injective heq) (by omega)
    have hle₁ : f k ≤ Nat.nth p k := by
      rw [← hj₁]
      exact hf.monotone hkj₁
    obtain ⟨j₂, hj₂⟩ := hg_surj (f k) ((hp (f k)).mpr ⟨k, rfl⟩)
    have hkj₂ : k ≤ j₂ := by
      by_contra hlt
      have hlt' : j₂ < k := by omega
      have heq := ih j₂ hlt'
      rw [hj₂] at heq
      exact absurd (hf.injective heq) (by omega)
    have hle₂ : Nat.nth p k ≤ f k := by
      rw [← hj₂]
      exact hg_mono.monotone hkj₂
    omega

private def safeSeq0 (n : ℕ) : ℕ :=
  if n = 0 then 0 else safeEnum (n - 1)

private lemma a_recurrence_and_gf
    (h₁ : ∀ x u q : ℕ, 3 ≤ x → 2 ≤ u → q.Prime → Odd q → x ^ 2 ≠ 2 * u ^ q + 1)
    (h₂ : ∀ m p : ℕ, 3 ≤ m → Odd m → p.Prime → Odd p →
      IsPerfectPower ((m ^ p - 1) / 2) → m ^ p = 243) :
    type_of% @OMA.S_oeis_a075127.main := by
  have hnth := strictMono_eq_of_same_pred safeEnum_strictMono (isSafe_iff_in_safeEnum h₁ h₂)
  have hrec : ∀ n : ℕ, 5 < n →
      (a n : ℤ) = 35 * a (n - 1) - 35 * a (n - 2) + a (n - 3) := by
    intro n hn
    obtain ⟨r, rfl⟩ : ∃ r, n = r + 6 := ⟨n - 6, by omega⟩
    unfold a
    rw [show r + 6 - 3 - 1 = r + 2 by omega,
        show r + 6 - 2 - 1 = (r + 1) + 2 by omega,
        show r + 6 - 1 - 1 = (r + 2) + 2 by omega,
        show r + 6 - 1 = (r + 3) + 2 by omega,
        hnth ((r + 3) + 2), hnth ((r + 2) + 2), hnth ((r + 1) + 2), hnth (r + 2)]
    simp only [safeEnum]
    exact pell_sq_rec (r + 1)
  refine ⟨hrec, ?_⟩
  open PowerSeries in
  have hF_eq :
      (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) =
      PowerSeries.mk fun n => (safeSeq0 n : ℚ) := by
    ext n
    simp only [coeff_mk, safeSeq0, a]
    split_ifs with hn
    · simp
    · exact_mod_cast hnth (n - 1)
  open PowerSeries in
  set F : PowerSeries ℚ := PowerSeries.mk fun n => (safeSeq0 n : ℚ) with hF
  open PowerSeries in
  have hlhs :
      F * ((X - 1) * (X ^ 2 - 34 * X + 1)) =
      (1 : ℤ) • (F * X ^ 3) + (-35 : ℤ) • (F * X ^ 2) + (35 : ℤ) • (F * X ^ 1) + (-1 : ℤ) • F := by
    simp only [zsmul_eq_mul]
    push_cast
    ring
  open PowerSeries in
  have hrhs :
      (X * (234 * X ^ 4 - 8182 * X ^ 3 + 7901 * X ^ 2 + 72 * X - 9) : PowerSeries ℚ) =
      (234 : ℤ) • X ^ 5 + (-8182 : ℤ) • X ^ 4 + (7901 : ℤ) • X ^ 3 +
        (72 : ℤ) • X ^ 2 + (-9 : ℤ) • X ^ 1 := by
    simp only [zsmul_eq_mul]
    push_cast
    ring
  rw [hF_eq, hlhs, hrhs]
  ext n
  open PowerSeries in
  simp only [map_add, map_zsmul, coeff_mul_X_pow', hF, coeff_mk, coeff_X_pow]
  simp only [zsmul_eq_mul]
  by_cases hn6 : 6 ≤ n
  · have hr := hrec n (by omega)
    have hs0 : (safeSeq0 n : ℚ) = (a n : ℚ) := by
      unfold safeSeq0 a; rw [if_neg (by omega)]; exact_mod_cast (hnth (n - 1)).symm
    have hs1 : (safeSeq0 (n - 1) : ℚ) = (a (n - 1) : ℚ) := by
      unfold safeSeq0 a; rw [if_neg (by omega)]; exact_mod_cast (hnth (n - 1 - 1)).symm
    have hs2 : (safeSeq0 (n - 2) : ℚ) = (a (n - 2) : ℚ) := by
      unfold safeSeq0 a; rw [if_neg (by omega)]; exact_mod_cast (hnth (n - 2 - 1)).symm
    have hs3 : (safeSeq0 (n - 3) : ℚ) = (a (n - 3) : ℚ) := by
      unfold safeSeq0 a; rw [if_neg (by omega)]; exact_mod_cast (hnth (n - 3 - 1)).symm
    simp only [show 3 ≤ n by omega, show 2 ≤ n by omega, show 1 ≤ n by omega,
      show n ≠ 5 by omega, show n ≠ 4 by omega, show n ≠ 3 by omega,
      show n ≠ 2 by omega, show n ≠ 1 by omega, ite_true, ite_false,
      hs0, hs1, hs2, hs3]
    have hrQ : (a n : ℚ) = 35 * a (n - 1) - 35 * a (n - 2) + a (n - 3) := by
      exact_mod_cast hr
    push_cast
    linarith
  · interval_cases n <;> norm_num [safeSeq0, safeEnum, pellPair]

namespace OMA.R_oeis_a075127_R1

/-- For odd prime exponent q, the Lebesgue–Nagell equation x^2 = 2 u^q + 1 has no solution with x ≥ 3 and u ≥ 2. -/
def H1 : Prop :=
  ∀ x u q : ℕ, 3 ≤ x → 2 ≤ u → q.Prime → Odd q → x ^ 2 ≠ 2 * u ^ q + 1

/-- Among odd bases m ≥ 3 and odd prime exponents p, 243 = 3^5 is the unique power m^p with (m^p - 1)/2 a perfect power. -/
def H2 : Prop :=
  ∀ m p : ℕ, 3 ≤ m → Odd m → p.Prime → Odd p →
    OMA.S_oeis_a075127.IsPerfectPower ((m ^ p - 1) / 2) → m ^ p = 243

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a075127.main :=
  a_recurrence_and_gf

end OMA.R_oeis_a075127_R1
