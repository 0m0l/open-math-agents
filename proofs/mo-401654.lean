import OMAStatements.S_mo_401654
import Mathlib

open OMA.S_mo_401654

private lemma C_two_eq : Polynomial.C (2 : ℝ) = (2 : Polynomial ℝ) := map_ofNat Polynomial.C 2

private lemma deriv_iter_sub : ∀ (n : ℕ) (a b : Polynomial ℝ),
    Polynomial.derivative^[n] (a - b) = Polynomial.derivative^[n] a - Polynomial.derivative^[n] b
  | 0, _, _ => rfl
  | n + 1, a, b => by
    rw [Function.iterate_succ_apply, map_sub, deriv_iter_sub n, ← Function.iterate_succ_apply,
      ← Function.iterate_succ_apply]

private lemma deriv_iter_smul : ∀ (n : ℕ) (c : ℝ) (a : Polynomial ℝ),
    Polynomial.derivative^[n] (c • a) = c • Polynomial.derivative^[n] a
  | 0, _, _ => rfl
  | n + 1, c, a => by
    rw [Function.iterate_succ_apply, map_smul, deriv_iter_smul n]
    rfl

private lemma deriv_iter_neg : ∀ (n : ℕ) (a : Polynomial ℝ),
    Polynomial.derivative^[n] (-a) = -Polynomial.derivative^[n] a
  | 0, _ => rfl
  | n + 1, a => by
    rw [Function.iterate_succ_apply, map_neg, deriv_iter_neg n]
    rfl

private lemma deriv_iter_X_mul : ∀ (n : ℕ) (q : Polynomial ℝ),
    Polynomial.derivative^[n] (Polynomial.X * q) =
      Polynomial.X * Polynomial.derivative^[n] q + (n : ℝ) • Polynomial.derivative^[n - 1] q
  | 0, q => by simp
  | n + 1, q => by
    rw [Function.iterate_succ_apply', deriv_iter_X_mul n q, map_add,
      Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, map_smul,
      Nat.add_sub_cancel]
    have hsucc : Polynomial.derivative (Polynomial.derivative^[n] q) = Polynomial.derivative^[n + 1] q :=
      (Function.iterate_succ_apply' Polynomial.derivative n q).symm
    rw [hsucc]
    cases n with
    | zero => simp [Function.iterate_zero_apply, add_comm]
    | succ m =>
      have hm : Polynomial.derivative (Polynomial.derivative^[m] q) = Polynomial.derivative^[m + 1] q :=
        (Function.iterate_succ_apply' Polynomial.derivative m q).symm
      rw [show m + 1 - 1 = m from rfl, hm]
      simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      abel

private lemma deriv_iter_X_sq_mul : ∀ (n : ℕ) (q : Polynomial ℝ),
    Polynomial.derivative^[n] (Polynomial.X ^ 2 * q) =
      Polynomial.X ^ 2 * Polynomial.derivative^[n] q +
      (2 * (n : ℝ)) • (Polynomial.X * Polynomial.derivative^[n - 1] q) +
      ((n : ℝ) * ((n : ℝ) - 1)) • Polynomial.derivative^[n - 2] q
  | 0, q => by simp
  | 1, q => by
    simp only [Function.iterate_one, Nat.cast_one, mul_one, Nat.sub_self,
      Function.iterate_zero_apply, sub_self, Polynomial.derivative_mul, Polynomial.derivative_X_pow,
      Nat.cast_ofNat, Polynomial.smul_eq_C_mul, map_ofNat, mul_zero, map_zero, zero_mul, add_zero]
    norm_num; ring
  | n + 2, q => by
    have ih := deriv_iter_X_sq_mul (n + 1) q
    rw [Function.iterate_succ_apply', ih, map_add, map_add,
      Polynomial.derivative_mul, Polynomial.derivative_X_pow,
      map_smul, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
      map_smul]
    have hsucc : ∀ k : ℕ, Polynomial.derivative (Polynomial.derivative^[k] q) =
        Polynomial.derivative^[k + 1] q := fun k =>
      (Function.iterate_succ_apply' Polynomial.derivative k q).symm
    rw [show n + 2 - 1 = n + 1 from rfl, show n + 2 - 2 = n from rfl,
      show n + 1 - 1 = n from rfl, hsucc (n + 1), hsucc n]
    cases n with
    | zero =>
      simp only [Nat.zero_add, hsucc 0, Nat.cast_one, Nat.cast_ofNat,
        Polynomial.smul_eq_C_mul, map_mul, map_sub, map_one, map_ofNat]
      ring
    | succ m =>
      rw [show m + 1 + 1 - 2 = m from rfl, hsucc m]
      simp only [Polynomial.smul_eq_C_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
        map_add, map_mul, map_sub, map_one, map_ofNat]
      norm_num; ring

private lemma deriv_iter_eq_zero_iff_degree_lt : ∀ (n : ℕ) (p : Polynomial ℝ),
    Polynomial.derivative^[n] p = 0 ↔ p.degree < (n : WithBot ℕ)
  | 0, p => by
    simp only [Function.iterate_zero_apply, Nat.cast_zero]
    exact ⟨fun h => by simp [h], fun h => Polynomial.degree_eq_bot.mp (by
      cases hd : p.degree with
      | bot => rfl
      | coe k => rw [hd] at h; exact absurd h (not_lt.mpr (WithBot.coe_le_coe.mpr (Nat.zero_le k))))⟩
  | n + 1, p => by
    rw [Function.iterate_succ_apply, deriv_iter_eq_zero_iff_degree_lt n (Polynomial.derivative p)]
    constructor
    · intro h
      by_cases hp : p = 0
      · simp [hp]
      · by_cases hd0 : p.natDegree = 0
        · rw [Polynomial.degree_eq_natDegree hp, hd0]
          exact WithBot.coe_lt_coe.mpr (Nat.zero_lt_succ n)
        · have hlc : (Polynomial.derivative p).coeff (p.natDegree - 1) ≠ 0 := by
            rw [Polynomial.coeff_derivative]
            have hk : p.natDegree - 1 + 1 = p.natDegree := by omega
            rw [hk]
            have hne : ((p.natDegree : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr hd0
            have hcast : ((p.natDegree - 1 : ℕ) : ℝ) + 1 = (p.natDegree : ℝ) := by
              exact_mod_cast (show p.natDegree - 1 + 1 = p.natDegree by omega)
            rw [hcast]
            exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp) hne
          have hdp : Polynomial.derivative p ≠ 0 := fun hdz => hlc (by simp [hdz])
          have hnd : (Polynomial.derivative p).natDegree = p.natDegree - 1 :=
            le_antisymm (Polynomial.natDegree_derivative_le p) (Polynomial.le_natDegree_of_ne_zero hlc)
          rw [Polynomial.degree_eq_natDegree hdp, hnd] at h
          rw [Polynomial.degree_eq_natDegree hp]
          have hlt : p.natDegree - 1 < n := WithBot.coe_lt_coe.mp h
          have hlt' : p.natDegree < n + 1 := by omega
          exact_mod_cast hlt'
    · intro h
      by_cases hp : p = 0
      · simp [hp]
      · have hlt : p.natDegree < n + 1 := by
          rw [Polynomial.degree_eq_natDegree hp] at h; exact WithBot.coe_lt_coe.mp h
        by_cases hdp : Polynomial.derivative p = 0
        · rw [hdp]; exact WithBot.bot_lt_coe n
        · rw [Polynomial.degree_eq_natDegree hdp]
          have hle := Polynomial.natDegree_derivative_le p
          have hlt' : (Polynomial.derivative p).natDegree < n := by
            by_cases h0 : p.natDegree = 0
            · have hc := Polynomial.eq_C_of_natDegree_eq_zero h0
              exact absurd (by rw [hc, Polynomial.derivative_C]) hdp
            · omega
          exact WithBot.coe_lt_coe.mpr hlt'

theorem OMA.solution : type_of% @OMA.S_mo_401654.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Exact sl₂ commutation relations for all h : ℝ
    intro h p
    unfold virLm1 virL0 virL1
    have hdC : ∀ c : ℝ, Polynomial.derivative (Polynomial.C c) = 0 := fun c => Polynomial.derivative_C
    have hd2 : Polynomial.derivative (2 : Polynomial ℝ) = 0 := by
      rw [← C_two_eq]; exact Polynomial.derivative_C
    simp only [map_neg, map_sub, Polynomial.derivative_mul, Polynomial.derivative_X,
      Polynomial.derivative_X_pow, Polynomial.smul_eq_C_mul, Nat.cast_ofNat, map_mul, map_ofNat,
      one_mul, hdC, hd2]
    exact ⟨by ring, by ring, by ring⟩
  · -- (2) Invariance of {deg < n}, L₁(X^{n-1}) = 0, and Casimir eigenvalue (n² - 1)/4
    intro n hn
    dsimp only
    have hL1_top : virL1 (-(((n : ℝ) - 1) / 2)) (Polynomial.X ^ (n - 1)) = 0 := by
      unfold virL1
      by_cases h1 : n = 1
      · subst h1; simp
      · have hn2 : 2 ≤ n := by omega
        have hpow1 : Polynomial.X ^ 2 * Polynomial.X ^ (n - 1 - 1) = (Polynomial.X : Polynomial ℝ) ^ n := by
          rw [← pow_add]; congr 1; omega
        have hpow2 : Polynomial.X * Polynomial.X ^ (n - 1) = (Polynomial.X : Polynomial ℝ) ^ n := by
          rw [← pow_succ']; congr 1; omega
        rw [Polynomial.derivative_X_pow, Polynomial.smul_eq_C_mul]
        have hrew : -(Polynomial.X ^ 2) * (Polynomial.C ((n - 1 : ℕ) : ℝ) * Polynomial.X ^ (n - 1 - 1)) =
            -Polynomial.C ((n - 1 : ℕ) : ℝ) * (Polynomial.X ^ 2 * Polynomial.X ^ (n - 1 - 1)) := by ring
        rw [hrew, hpow1, hpow2]
        have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          exact_mod_cast (show (n - 1 : ℕ) = (n : ℤ) - 1 by omega)
        have hfact : -Polynomial.C ((n - 1 : ℕ) : ℝ) * Polynomial.X ^ n -
            Polynomial.C (2 * -(((n : ℝ) - 1) / 2)) * Polynomial.X ^ n =
            Polynomial.C (-((n - 1 : ℕ) : ℝ) - 2 * -(((n : ℝ) - 1) / 2)) * Polynomial.X ^ n := by
          rw [map_sub, map_neg]; ring
        rw [hfact, hcast, show -((n : ℝ) - 1) - 2 * -(((n : ℝ) - 1) / 2) = 0 by ring,
          map_zero, zero_mul]
    refine ⟨?_, hL1_top, ?_⟩
    · intro p hp
      have hdeg_lm1 : (virLm1 p).degree < (n : WithBot ℕ) := by
        unfold virLm1; rw [Polynomial.degree_neg]
        by_cases hdp : Polynomial.derivative p = 0
        · rw [hdp]; exact WithBot.bot_lt_coe n
        · have hp0 : p ≠ 0 := fun h => hdp (by simp [h])
          have hlt : p.natDegree < n := by
            rw [Polynomial.degree_eq_natDegree hp0] at hp; exact WithBot.coe_lt_coe.mp hp
          rw [Polynomial.degree_eq_natDegree hdp]
          have hle := Polynomial.natDegree_derivative_le p
          have hlt' : (Polynomial.derivative p).natDegree < n := by
            by_cases h0 : p.natDegree = 0
            · have hc := Polynomial.eq_C_of_natDegree_eq_zero h0
              exact absurd (by rw [hc, Polynomial.derivative_C]) hdp
            · omega
          exact WithBot.coe_lt_coe.mpr hlt'
      have hdeg_l0 : (virL0 (-(((n : ℝ) - 1) / 2)) p).degree < (n : WithBot ℕ) := by
        unfold virL0
        refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_)
        · by_cases hdp : Polynomial.derivative p = 0
          · simp [hdp]
          · have hp0 : p ≠ 0 := fun h => hdp (by simp [h])
            have hlt : p.natDegree < n := by
              rw [Polynomial.degree_eq_natDegree hp0] at hp; exact WithBot.coe_lt_coe.mp hp
            have hnd : p.natDegree ≠ 0 := fun h0 => by
              have hc := Polynomial.eq_C_of_natDegree_eq_zero h0
              exact hdp (by rw [hc, Polynomial.derivative_C])
            refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
            rw [Polynomial.degree_neg, Polynomial.degree_X, Polynomial.degree_eq_natDegree hdp]
            have hle := Polynomial.natDegree_derivative_le p
            exact_mod_cast (by omega : 1 + (Polynomial.derivative p).natDegree < n)
        · exact lt_of_le_of_lt (Polynomial.degree_smul_le _ _) hp
      have hdeg_l1 : (virL1 (-(((n : ℝ) - 1) / 2)) p).degree < (n : WithBot ℕ) := by
        rw [Polynomial.degree_lt_iff_coeff_zero]
        intro d hd
        unfold virL1
        rw [Polynomial.coeff_sub,
          show -Polynomial.X ^ 2 * Polynomial.derivative p = -(Polynomial.X ^ 2 * Polynomial.derivative p) by ring,
          Polynomial.coeff_neg, Polynomial.coeff_smul, smul_eq_mul,
          Polynomial.coeff_X_pow_mul']
        have hp_c : ∀ j : ℕ, n ≤ j → p.coeff j = 0 := fun j hj =>
          (Polynomial.degree_lt_iff_coeff_zero p n).mp hp j hj
        by_cases h2 : 2 ≤ d
        · rw [if_pos h2, Polynomial.coeff_derivative]
          have hd1 : d - 2 + 1 = d - 1 := by omega
          rw [hd1]
          have hxm : (Polynomial.X * p).coeff d = p.coeff (d - 1) := by
            have hd' : d = (d - 1) + 1 := by omega
            conv_lhs => rw [hd']
            exact Polynomial.coeff_X_mul p (d - 1)
          rw [hxm]
          by_cases heq : d = n
          · rw [heq]
            have hcast : ((n - 2 : ℕ) : ℝ) + 1 = (n : ℝ) - 1 := by
              by_cases hn2 : n = 1
              · subst hn2; omega
              · exact_mod_cast (show (n - 2 : ℕ) + 1 = (n : ℤ) - 1 by omega)
            rw [hcast]; ring
          · rw [hp_c (d - 1) (by omega)]; ring
        · rw [if_neg h2]
          have hn1 : n = 1 := by omega
          have hd1 : d = 1 := by omega
          subst hn1; subst hd1; simp
      exact ⟨hdeg_lm1, hdeg_l0, hdeg_l1⟩
    · intro p
      unfold virCas virLm1 virL0 virL1
      have hdC : ∀ c : ℝ, Polynomial.derivative (Polynomial.C c) = 0 := fun c => Polynomial.derivative_C
      have hd2 : Polynomial.derivative (2 : Polynomial ℝ) = 0 := by
        rw [← C_two_eq]; exact Polynomial.derivative_C
      simp only [map_neg, map_sub, Polynomial.derivative_mul, Polynomial.derivative_X,
        Polynomial.derivative_X_pow, Polynomial.smul_eq_C_mul, Nat.cast_ofNat, map_mul, map_ofNat,
        one_mul, hdC, hd2]
      have hhalf_eq : Polynomial.C (1 / 2 : ℝ) * 2 = 1 := by
        rw [← C_two_eq, ← map_mul]; norm_num
      have hC_half_mul : ∀ x : ℝ, Polynomial.C x * Polynomial.C (1 / 2 : ℝ) * 2 = Polynomial.C x := fun x => by
        rw [mul_assoc, hhalf_eq, mul_one]
      have hc3 : Polynomial.C (((n : ℝ) ^ 2 - 1) / 4) =
          Polynomial.C (((n : ℝ) - 1) / 2) ^ 2 + Polynomial.C (((n : ℝ) - 1) / 2) := by
        rw [← map_pow, ← map_add]; congr 1; ring
      have hc_cancel : Polynomial.C (((n : ℝ) - 1) / 2) * 2 =
          Polynomial.C (((n : ℝ) - 1) / 2) * Polynomial.C (1 / 2 : ℝ) * 4 := by
        rw [← C_two_eq, ← map_mul, ← map_mul, show (4 : Polynomial ℝ) = Polynomial.C 4 from map_ofNat Polynomial.C 4,
          ← map_mul]; congr 1; ring
      rw [hc3]
      linear_combination
        (Polynomial.X * Polynomial.derivative p - Polynomial.X ^ 2 * Polynomial.derivative (Polynomial.derivative p)) * hhalf_eq +
        (Polynomial.X * Polynomial.derivative p) * (-hc_cancel) +
        p * hC_half_mul (((n : ℝ) - 1) / 2) -
        (2 * Polynomial.X * Polynomial.derivative p) * hhalf_eq
  · -- (3) Bol intertwining theorem for ∂^[n] : ℱ_{-(n-1)/2} → ℱ_{(n+1)/2}
    intro n hn
    dsimp only
    intro p
    have hd_succ : ∀ k : ℕ, Polynomial.derivative^[k] (Polynomial.derivative p) =
        Polynomial.derivative^[k + 1] p := fun k =>
      (Function.iterate_succ_apply Polynomial.derivative k p).symm
    have hd_succ' : ∀ k : ℕ, Polynomial.derivative (Polynomial.derivative^[k] p) =
        Polynomial.derivative^[k + 1] p := fun k =>
      (Function.iterate_succ_apply' Polynomial.derivative k p).symm
    refine ⟨?_, ?_, ?_, deriv_iter_eq_zero_iff_degree_lt n p⟩
    · unfold virLm1; rw [deriv_iter_neg, hd_succ, hd_succ']
    · unfold virL0
      rw [deriv_iter_sub,
        show -Polynomial.X * Polynomial.derivative p = -(Polynomial.X * Polynomial.derivative p) by ring,
        deriv_iter_neg, deriv_iter_X_mul n (Polynomial.derivative p),
        deriv_iter_smul, hd_succ n, hd_succ' n]
      cases n with
      | zero => omega
      | succ m =>
        rw [show m + 1 - 1 = m from rfl, hd_succ m]
        simp only [Polynomial.smul_eq_C_mul, Nat.cast_add, Nat.cast_one, map_neg, map_add, map_one]
        have hc : Polynomial.C ((m : ℝ) + 1 - 1) = Polynomial.C (m : ℝ) := by congr 1; ring
        have hc_eq : -Polynomial.C (m : ℝ) - 1 + Polynomial.C (((m : ℝ) + 1 - 1) / 2) =
            -Polynomial.C (((m : ℝ) + 1 + 1) / 2) := by
          rw [← map_one Polynomial.C, ← map_neg, ← map_sub, ← map_add, ← map_neg]
          congr 1; ring
        linear_combination Polynomial.derivative^[m + 1] p * hc_eq
    · unfold virL1
      rw [deriv_iter_sub,
        show -Polynomial.X ^ 2 * Polynomial.derivative p = -(Polynomial.X ^ 2 * Polynomial.derivative p) by ring,
        deriv_iter_neg, deriv_iter_X_sq_mul n (Polynomial.derivative p),
        deriv_iter_smul, deriv_iter_X_mul n p,
        hd_succ n, hd_succ' n]
      cases n with
      | zero => omega
      | succ m =>
        rw [show m + 1 - 1 = m from rfl, hd_succ m]
        cases m with
        | zero =>
          simp only [Nat.zero_add, Nat.cast_one, sub_self, Polynomial.smul_eq_C_mul,
            map_neg, map_mul, map_zero, map_one, map_ofNat]
          rw [show (0 : ℝ) / 2 = 0 by norm_num, map_zero]
          norm_num; ring
        | succ k =>
          rw [show k + 1 + 1 - 2 = k from rfl, hd_succ k]
          simp only [Polynomial.smul_eq_C_mul, Nat.cast_add, Nat.cast_one]
          have h1_rhs : Polynomial.C (2 * (((k : ℝ) + 1 + 1 + 1) / 2)) =
              Polynomial.C ((k : ℝ) + 1 + 1) + 1 := by
            rw [← map_one Polynomial.C, ← map_add]; congr 1; ring
          have h2_lhs : Polynomial.C (2 * ((k : ℝ) + 1 + 1)) =
              2 * Polynomial.C ((k : ℝ) + 1 + 1) := by
            rw [← C_two_eq, ← map_mul]
          have h3_lhs : Polynomial.C (2 * -(((k : ℝ) + 1 + 1 - 1) / 2)) =
              -(Polynomial.C ((k : ℝ) + 1 + 1) - 1) := by
            rw [← map_one Polynomial.C, ← map_sub, ← map_neg]; congr 1; ring
          have h4_lhs : Polynomial.C (((k : ℝ) + 1 + 1) * ((k : ℝ) + 1 + 1 - 1)) =
              Polynomial.C ((k : ℝ) + 1 + 1) * (Polynomial.C ((k : ℝ) + 1 + 1) - 1) := by
            rw [← map_one Polynomial.C, ← map_sub, ← map_mul]
          rw [h1_rhs, h2_lhs, h3_lhs, h4_lhs]
          ring
