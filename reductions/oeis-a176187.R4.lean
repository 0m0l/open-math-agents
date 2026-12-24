import OMAStatements.S_oeis_a176187

open OMA.S_oeis_a176187 hiding main

namespace OMA.R_oeis_a176187_R4

def H1 : Prop :=
  ∀ n₀ : ℕ, ∃ B : ℕ, ∀ m : ℕ, (2 * f^[m] n₀ + 1).Prime → f (f^[m] n₀) ≤ B

def H2 : Prop :=
  ∀ n₀ : ℕ, ∃ B : ℕ, ∀ m : ℕ,
    IsPrimePow (2 * f^[m] n₀ + 1) → ¬ (2 * f^[m] n₀ + 1).Prime → f (f^[m] n₀) ≤ B

lemma two_pow_totient_eq_one (n : ℕ) : (2 : ZMod (2 * n + 1)) ^ Nat.totient (2 * n + 1) = 1 := by
  have hcop : Nat.Coprime 2 (2 * n + 1) := by
    rw [Nat.coprime_comm]
    exact Nat.coprime_two_right.mpr ⟨n, rfl⟩
  let u : (ZMod (2 * n + 1))ˣ := ZMod.unitOfCoprime 2 hcop
  have hu : (u : ZMod (2 * n + 1)) = 2 := ZMod.coe_unitOfCoprime 2 hcop
  have hpow : u ^ Nat.totient (2 * n + 1) = 1 := ZMod.pow_totient u
  have hpow_coe : ((u ^ Nat.totient (2 * n + 1) : (ZMod (2 * n + 1))ˣ) : ZMod (2 * n + 1)) = 1 := by
    rw [hpow, Units.val_one]
  rw [Units.val_pow_eq_pow_val, hu] at hpow_coe
  exact hpow_coe

lemma f_dvd_totient (n : ℕ) : f n ∣ Nat.totient (2 * n + 1) := by
  unfold f
  exact orderOf_dvd_of_pow_eq_one (two_pow_totient_eq_one n)

lemma f_pos (n : ℕ) : 0 < f n := by
  have hdvd : f n ∣ Nat.totient (2 * n + 1) := f_dvd_totient n
  have htot_pos : 0 < Nat.totient (2 * n + 1) := Nat.totient_pos.mpr (by omega)
  exact Nat.pos_of_dvd_of_pos hdvd htot_pos

lemma f_le_two_mul {n : ℕ} (hn : 1 ≤ n) : f n ≤ 2 * n := by
  have hdvd : f n ∣ Nat.totient (2 * n + 1) := f_dvd_totient n
  have htot_pos : 0 < Nat.totient (2 * n + 1) := Nat.totient_pos.mpr (by omega)
  have hle : f n ≤ Nat.totient (2 * n + 1) := Nat.le_of_dvd htot_pos hdvd
  have htot_lt : Nat.totient (2 * n + 1) < 2 * n + 1 := Nat.totient_lt (2 * n + 1) (by omega)
  omega

lemma f_lt_of_not_isPrimePow {n : ℕ} (hn : 1 ≤ n) (hnp : ¬ IsPrimePow (2 * n + 1)) :
    f n < n := by
  set M := 2 * n + 1
  have hM_gt2 : 2 < M := by omega
  have hM_ne0 : M ≠ 0 := by omega
  set p := M.minFac
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ M := Nat.minFac_dvd M
  set k := M.factorization p
  have hk_pos : 0 < k := hp_prime.factorization_pos_of_dvd hM_ne0 hp_dvd
  set a := p ^ k
  have ha_dvd : a ∣ M := Nat.ordProj_dvd M p
  set b := M / a
  have hM_eq : M = a * b := (Nat.mul_div_cancel' ha_dvd).symm
  have h_not_dvd_b : ¬ p ∣ b := by
    intro hpb
    have ha_mul : a * p ∣ M := hM_eq ▸ mul_dvd_mul_left a hpb
    have hpow : p ^ (k + 1) ∣ M := by simpa [a, pow_succ] using ha_mul
    have hle : k + 1 ≤ M.factorization p :=
      (hp_prime.pow_dvd_iff_le_factorization hM_ne0).mp hpow
    omega
  have hcop_ab : Nat.Coprime a b :=
    Nat.Coprime.pow_left k ((hp_prime.coprime_iff_not_dvd).mpr h_not_dvd_b)
  have hb_ne0 : b ≠ 0 := by
    intro hb0
    rw [hb0, mul_zero] at hM_eq
    omega
  have hb_ne1 : b ≠ 1 := by
    intro hb1
    rw [hb1, mul_one] at hM_eq
    apply hnp
    rw [hM_eq]
    exact hp_prime.isPrimePow.pow (by omega)
  have hb_ge2 : 2 ≤ b :=
    Nat.succ_le_of_lt (lt_of_le_of_ne (Nat.pos_of_ne_zero hb_ne0) hb_ne1.symm)
  have hM_odd : M % 2 = 1 := by omega
  have ha_odd : a % 2 = 1 := by
    by_contra ha_even
    have h2a : 2 ∣ a := by omega
    have h2M : 2 ∣ M := h2a.trans ha_dvd
    omega
  have hb_odd : b % 2 = 1 := by
    by_contra hb_even
    have h2b : 2 ∣ b := by omega
    have h2M : 2 ∣ M := h2b.trans (hM_eq ▸ dvd_mul_left b a)
    omega
  have hp_ge3 : 3 ≤ p := by
    have hp_ge2 : 2 ≤ p := hp_prime.two_le
    by_contra hp2
    have hp_eq2 : p = 2 := by omega
    have h2a : 2 ∣ a := by
      rw [← hp_eq2]
      exact dvd_pow_self p (by omega)
    omega
  have ha_ge3 : 3 ≤ a := by
    have : p ≤ a := Nat.le_self_pow (by omega) p
    omega
  have hb_ge3 : 3 ≤ b := by omega
  set L := Nat.lcm a.totient b.totient
  have hL_pos : 0 < L := Nat.lcm_pos (Nat.totient_pos.mpr (by omega)) (Nat.totient_pos.mpr (by omega))
  have h2_cop_a : Nat.Coprime 2 a := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ha_odd)
  have h2_cop_b : Nat.Coprime 2 b := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hb_odd)
  have h_mod_a : 2 ^ L ≡ 1 [MOD a] := by
    have h1 : 2 ^ a.totient ≡ 1 [MOD a] := Nat.ModEq.pow_totient h2_cop_a
    rcases Nat.dvd_lcm_left a.totient b.totient with ⟨q, hq⟩
    dsimp [L]
    rw [hq, pow_mul]
    simpa using h1.pow q
  have h_mod_b : 2 ^ L ≡ 1 [MOD b] := by
    have h1 : 2 ^ b.totient ≡ 1 [MOD b] := Nat.ModEq.pow_totient h2_cop_b
    rcases Nat.dvd_lcm_right a.totient b.totient with ⟨q, hq⟩
    dsimp [L]
    rw [hq, pow_mul]
    simpa using h1.pow q
  have ha_dvd_sub : a ∣ 2 ^ L - 1 := by
    have h1 : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by decide)
    exact (Nat.modEq_iff_dvd' h1).mp h_mod_a.symm
  have hb_dvd_sub : b ∣ 2 ^ L - 1 := by
    have h1 : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by decide)
    exact (Nat.modEq_iff_dvd' h1).mp h_mod_b.symm
  have hM_dvd_sub : M ∣ 2 ^ L - 1 := by
    rw [hM_eq]
    exact hcop_ab.mul_dvd_of_dvd_of_dvd ha_dvd_sub hb_dvd_sub
  have h_pow_one : (2 : ZMod M) ^ L = 1 := by
    have h1 : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by decide)
    have hmod : 2 ^ L ≡ 1 [MOD M] := ((Nat.modEq_iff_dvd' h1).mpr hM_dvd_sub).symm
    have hz : ((2 ^ L : ℕ) : ZMod M) = ((1 : ℕ) : ZMod M) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    simpa using hz
  have hf_dvd_L : f n ∣ L := by
    unfold f
    exact orderOf_dvd_of_pow_eq_one h_pow_one
  have hf_le_L : f n ≤ L := Nat.le_of_dvd hL_pos hf_dvd_L
  have ha_even : 2 ∣ a.totient := even_iff_two_dvd.mp (Nat.totient_even (by omega))
  have hb_even : 2 ∣ b.totient := even_iff_two_dvd.mp (Nat.totient_even (by omega))
  have hgcd_even : 2 ∣ Nat.gcd a.totient b.totient := Nat.dvd_gcd ha_even hb_even
  have hgcd_pos : 0 < Nat.gcd a.totient b.totient :=
    Nat.gcd_pos_of_pos_left _ (Nat.totient_pos.mpr (by omega))
  have hgcd_ge2 : 2 ≤ Nat.gcd a.totient b.totient := Nat.le_of_dvd hgcd_pos hgcd_even
  have hL_mul : 2 * L ≤ a.totient * b.totient := by
    calc
      2 * L ≤ Nat.gcd a.totient b.totient * L := Nat.mul_le_mul_right L hgcd_ge2
      _ = a.totient * b.totient := Nat.gcd_mul_lcm a.totient b.totient
  have ha_lt : a.totient < a := Nat.totient_lt a (by omega)
  have hb_lt : b.totient < b := Nat.totient_lt b (by omega)
  have htot_mul : a.totient * b.totient ≤ (a - 1) * (b - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h_alg : (a - 1) * (b - 1) < M - 1 := by
    zify [show 1 ≤ a by omega, show 1 ≤ b by omega, show 1 ≤ M by omega]
    rw [hM_eq]
    push_cast
    nlinarith
  have hL_lt : L < n := by omega
  exact lt_of_le_of_lt hf_le_L hL_lt

lemma eventually_periodic_of_bounded (n : ℕ) (hb : ∃ B : ℕ, ∀ m : ℕ, f^[m] n ≤ B) :
    ∃ N p : ℕ, 0 < p ∧ ∀ m ≥ N, f^[m + p] n = f^[m] n := by
  obtain ⟨B, hB⟩ := hb
  let g : Fin (B + 2) → Fin (B + 1) := fun i => ⟨f^[i.1] n, Nat.lt_succ_of_le (hB i.1)⟩
  have h_not_inj : ¬ Function.Injective g := by
    intro hinj
    have hcard := Fintype.card_le_of_injective g hinj
    simp at hcard
  rw [Function.Injective] at h_not_inj
  push Not at h_not_inj
  rcases h_not_inj with ⟨i, j, hij, hne⟩
  have h_eq : f^[i.1] n = f^[j.1] n := by
    have := congrArg Fin.val hij
    simpa [g] using this
  have h_lt : i.1 < j.1 ∨ j.1 < i.1 := by
    have : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
    omega
  rcases h_lt with h1 | h2
  · refine ⟨i.1, j.1 - i.1, by omega, ?_⟩
    intro m hm
    have hstep : ∀ d : ℕ, f^[i.1 + d + (j.1 - i.1)] n = f^[i.1 + d] n := by
      intro d
      induction d with
      | zero =>
        have hsum : i.1 + 0 + (j.1 - i.1) = j.1 := by omega
        rw [hsum]
        simp only [Nat.add_zero, h_eq]
      | succ d ih =>
        have h1' : i.1 + (d + 1) + (j.1 - i.1) = (i.1 + d + (j.1 - i.1)) + 1 := by omega
        have h2' : i.1 + (d + 1) = (i.1 + d) + 1 := by omega
        rw [h1', h2', Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    have hmeq : m = i.1 + (m - i.1) := by omega
    rw [hmeq]
    exact hstep (m - i.1)
  · refine ⟨j.1, i.1 - j.1, by omega, ?_⟩
    intro m hm
    have hstep : ∀ d : ℕ, f^[j.1 + d + (i.1 - j.1)] n = f^[j.1 + d] n := by
      intro d
      induction d with
      | zero =>
        have hsum : j.1 + 0 + (i.1 - j.1) = i.1 := by omega
        rw [hsum]
        simp only [Nat.add_zero, h_eq.symm]
      | succ d ih =>
        have h1' : j.1 + (d + 1) + (i.1 - j.1) = (j.1 + d + (i.1 - j.1)) + 1 := by omega
        have h2' : j.1 + (d + 1) = (j.1 + d) + 1 := by omega
        rw [h1', h2', Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    have hmeq : m = j.1 + (m - j.1) := by omega
    rw [hmeq]
    exact hstep (m - j.1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a176187.main := by
  intro hH1 hH2 n₀
  obtain ⟨B1, hB1⟩ := hH1 n₀
  obtain ⟨B2, hB2⟩ := hH2 n₀
  refine eventually_periodic_of_bounded n₀ ⟨max 1 (max n₀ (max B1 B2)), ?_⟩
  intro m
  induction m with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    omega
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    set x := f^[m] n₀
    by_cases hx0 : x = 0
    · have hf0 : f 0 = 1 := by
        unfold f
        simp only [Nat.mul_zero]
        rw [Subsingleton.elim (2 : ZMod 1) 1, orderOf_one]
      rw [hx0, hf0]
      omega
    · have hx1 : 1 ≤ x := by omega
      by_cases hpp : IsPrimePow (2 * x + 1)
      · by_cases hp : (2 * x + 1).Prime
        · have hle : f x ≤ B1 := hB1 m hp
          omega
        · have hle : f x ≤ B2 := hB2 m hpp hp
          omega
      · have hlt : f x < x := f_lt_of_not_isPrimePow hx1 hpp
        omega

end OMA.R_oeis_a176187_R4
