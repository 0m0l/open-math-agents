import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H4_R3

-- Credit: @Oceanswave

/-!
# Rational Abscissas of `15a1` (`X_0(15)`) via Elementary Fermat Descent

We prove `OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H4_R3.H1`:
every rational point `(X, Y)` on `Y^2 + X Y + Y = X^3 + X^2 - 10 X - 10` has
`X ∈ {-2, 3, -1, 8, -13/4}`.

1. **Duplication reduction**: Setting `t = 4 X + 4` and `u = 4 (2 Y + X + 1)` yields
   `u^2 = t (t + 9) (t - 16)`. The points with `u = 0` give `X ∈ {-1, -13/4, 3}`. Otherwise,
   `x = (t^2 + 144) / (2 u)`, `y = (t^2 + 18 t - 144) / (2 u)`, `z = (t^2 - 32 t - 144) / (2 u)`
   satisfy `x^2 + 9 = y^2` and `x^2 - 16 = z^2`; here `x ≠ 0`, `y ≠ 0`, and `z = 0` gives
   `X ∈ {8, -2}`. Clearing denominators and dividing by `gcd` reduces any remaining point to a
   positive coprime integer solution `Sol D` of `X^2 + 9 D^2 = Y^2` and `X^2 = Z^2 + 16 D^2`.
2. **Infinite descent on `D`**:
   - When `D` is even (`descent_even_D`), factoring `X^2 - Z^2 = 16 D^2` and `X^2 + 9 D^2 = Y^2`
     produces `m^2 + k^2 = u^2` and `m^2 + 16 k^2 = v^2` (ruling out `gcd = 5` mod 8), whose
     difference `v^2 - u^2 = 15 k^2` splits into four branches: two fail mod 3 and two descend
     strictly to `D' < D`.
   - When `D` is odd (`descent_odd_D`), `4 ∣ X, Z` yields `a^2 = b^2 + D^2` and
     `16 a^2 + 9 D^2 = Y^2`, factoring into `64 b^2 = (v^2 - u^2)(v^2 - 81 u^2)`. The possible
     common factors `d ∈ {1, 2, 5, 10}` fail mod 4 (`d ∈ {1, 5}`), mod 3 (`(v > 9u, d = 10)` and
     `(v < u, d = 2)`), and mod 8 (`(v > 9u, d = 2)`), while `(v < u, d = 10)` descends strictly
     to `D' < D` in both parities.
-/

namespace OMA.LeafB35_FifteenA1

private def Sol (D : ℕ) : Prop :=
  ∃ X Y Z : ℕ, 0 < X ∧ 0 < Y ∧ 0 < Z ∧ 0 < D ∧ X.Coprime D ∧
    X ^ 2 + 9 * D ^ 2 = Y ^ 2 ∧ X ^ 2 = Z ^ 2 + 16 * D ^ 2

private lemma sq_mod_two (n : ℕ) : n ^ 2 % 2 = n % 2 := by
  rw [Nat.pow_mod]
  rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h | h <;> simp [h]

private lemma sq_mod_three (n : ℕ) : n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1 := by
  have h := Nat.div_add_mod n 3
  have hm : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hm with h0 | h1 | h2
  · left; rw [← h, h0]; ring_nf; omega
  · right; rw [← h, h1]; ring_nf; omega
  · right; rw [← h, h2]; ring_nf; omega

private lemma sq_mod_three_of_not_dvd {n : ℕ} (hn : n % 3 ≠ 0) : n ^ 2 % 3 = 1 := by
  have h := Nat.div_add_mod n 3
  have hm : n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hm with h1 | h2
  · rw [← h, h1]; ring_nf; omega
  · rw [← h, h2]; ring_nf; omega

private lemma sq_mod_four (n : ℕ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  have h := Nat.div_add_mod n 4
  have hm : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hm with h0 | h1 | h2 | h3
  · left; rw [← h, h0]; ring_nf; omega
  · right; rw [← h, h1]; ring_nf; omega
  · left; rw [← h, h2]; ring_nf; omega
  · right; rw [← h, h3]; ring_nf; omega

private lemma sq_mod_eight (n : ℕ) : n ^ 2 % 8 = 0 ∨ n ^ 2 % 8 = 1 ∨ n ^ 2 % 8 = 4 := by
  have h := Nat.div_add_mod n 8
  have hm : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨
      n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 := by omega
  rcases hm with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · left; rw [← h, h0]; ring_nf; omega
  · right; left; rw [← h, h1]; ring_nf; omega
  · right; right; rw [← h, h2]; ring_nf; omega
  · right; left; rw [← h, h3]; ring_nf; omega
  · left; rw [← h, h4]; ring_nf; omega
  · right; left; rw [← h, h5]; ring_nf; omega
  · right; right; rw [← h, h6]; ring_nf; omega
  · right; left; rw [← h, h7]; ring_nf; omega

private lemma odd_sq_mod_eight {n : ℕ} (hn : n % 2 = 1) : n ^ 2 % 8 = 1 := by
  have h := Nat.div_add_mod n 8
  have hm : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  rcases hm with h1 | h3 | h5 | h7
  · rw [← h, h1]; ring_nf; omega
  · rw [← h, h3]; ring_nf; omega
  · rw [← h, h5]; ring_nf; omega
  · rw [← h, h7]; ring_nf; omega

private lemma dvd_15_cases {g : ℕ} (h : g ∣ 15) : g = 1 ∨ g = 3 ∨ g = 5 ∨ g = 15 := by
  have hle : g ≤ 15 := Nat.le_of_dvd (by decide) h
  interval_cases g <;> simp_all

private lemma dvd_10_cases {d : ℕ} (h : d ∣ 10) : d = 1 ∨ d = 2 ∨ d = 5 ∨ d = 10 := by
  have hle : d ≤ 10 := Nat.le_of_dvd (by decide) h
  interval_cases d <;> simp_all

private lemma mul_eq_15_cases {a b : ℕ} (h : a * b = 15) :
    (a = 1 ∧ b = 15) ∨ (a = 3 ∧ b = 5) ∨ (a = 5 ∧ b = 3) ∨ (a = 15 ∧ b = 1) := by
  have hle : a ≤ 15 := by
    rcases eq_or_ne b 0 with rfl | hb
    · simp at h
    · exact (Nat.le_mul_of_pos_right a (Nat.pos_of_ne_zero hb)).trans h.le
  interval_cases a <;> omega

private lemma mul_eq_5_cases {a b : ℕ} (h : a * b = 5) :
    (a = 1 ∧ b = 5) ∨ (a = 5 ∧ b = 1) := by
  have hle : a ≤ 5 := by
    rcases eq_or_ne b 0 with rfl | hb
    · simp at h
    · exact (Nat.le_mul_of_pos_right a (Nat.pos_of_ne_zero hb)).trans h.le
  interval_cases a <;> omega

private lemma coprime_of_prime_dvd {a b : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ∣ a → p ∣ b → False) : a.Coprime b := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  rcases eq_or_ne (Nat.gcd a b) 0 with h0 | h0
  · exact h 2 Nat.prime_two ((Nat.gcd_eq_zero_iff.mp h0).1 ▸ dvd_zero 2)
      ((Nat.gcd_eq_zero_iff.mp h0).2 ▸ dvd_zero 2)
  · let p := (Nat.gcd a b).minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpd : p ∣ Nat.gcd a b := Nat.minFac_dvd _
    exact h p hp (hpd.trans (Nat.gcd_dvd_left a b)) (hpd.trans (Nat.gcd_dvd_right a b))

private lemma coprime_mul_eq_sq {a b c : ℕ} (hcop : a.Coprime b) (h : a * b = c ^ 2) :
    ∃ u v : ℕ, a = u ^ 2 ∧ b = v ^ 2 := by
  have hu1 : IsUnit (gcd a b) := by rw [gcd_eq_nat_gcd, hcop.gcd_eq_one]; exact isUnit_one
  have hu2 : IsUnit (gcd b a) := by rw [gcd_eq_nat_gcd, hcop.symm.gcd_eq_one]; exact isUnit_one
  obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow hu1 h
  obtain ⟨v, hv⟩ := exists_eq_pow_of_mul_eq_pow hu2 (by rwa [mul_comm] at h)
  exact ⟨u, v, hu, hv⟩

private lemma eq_of_sq_eq_sq {a b : ℕ} (h : a ^ 2 = b ^ 2) : a = b := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have : a ^ 2 < b ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
    omega
  · rfl
  · have : b ^ 2 < a ^ 2 := Nat.pow_lt_pow_left hgt (by decide)
    omega

private lemma dvd_of_sq_dvd_sq {g y : ℕ} (h : g ^ 2 ∣ y ^ 2) : g ∣ y := by
  by_cases hg : g = 0
  · subst hg
    have hy0 : y = 0 := by simpa using h
    simp [hy0]
  set d := Nat.gcd g y
  have hd : 0 < d := Nat.gcd_pos_of_pos_left y (Nat.pos_of_ne_zero hg)
  have hcop : (g / d).Coprime (y / d) := Nat.coprime_div_gcd_div_gcd hd
  have hg_eq : g = d * (g / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left g y)).symm
  have hy_eq : y = d * (y / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right g y)).symm
  have hd_dvd_y : d ∣ y := Nat.gcd_dvd_right g y
  clear_value d
  have h' : (d * (g / d)) ^ 2 ∣ (d * (y / d)) ^ 2 := by
    conv_lhs => rw [← hg_eq]
    conv_rhs => rw [← hy_eq]
    exact h
  rw [mul_pow, mul_pow] at h'
  have hd2 : d ^ 2 ≠ 0 := (pow_pos hd 2).ne'
  have hdiv : (g / d) ^ 2 ∣ (y / d) ^ 2 := (mul_dvd_mul_iff_left hd2).mp h'
  have hcop2 : ((g / d) ^ 2).Coprime ((y / d) ^ 2) :=
    (hcop.pow_left 2).pow_right 2
  have h1 : (g / d) ^ 2 ∣ 1 := by
    have := Nat.dvd_gcd dvd_rfl hdiv
    rwa [hcop2.gcd_eq_one] at this
  have hq1 : g / d = 1 := eq_of_sq_eq_sq (by simpa using Nat.dvd_one.mp h1)
  rw [hg_eq, hq1, mul_one]
  exact hd_dvd_y

private lemma div_mul_div_eq_sq {A B b d : ℕ} (hd : 0 < d)
    (hA : d ∣ A) (hB : d ∣ B) (hb : d ∣ b) (heq : A * B = b ^ 2) :
    (A / d) * (B / d) = (b / d) ^ 2 := by
  refine Nat.eq_of_mul_eq_mul_left (pow_pos hd 2) ?_
  calc d ^ 2 * ((A / d) * (B / d))
      = (d * (A / d)) * (d * (B / d)) := by ring
    _ = A * B := by rw [Nat.mul_div_cancel' hA, Nat.mul_div_cancel' hB]
    _ = b ^ 2 := heq
    _ = (d * (b / d)) ^ 2 := by rw [Nat.mul_div_cancel' hb]
    _ = d ^ 2 * (b / d) ^ 2 := by ring

private lemma split_diff_sq_odd {a b m : ℕ} (hab : b < a) (ha : a % 2 = 1) (hb : b % 2 = 1)
    (hcop : a.Coprime b) (heq : a ^ 2 = b ^ 2 + 4 * m) :
    ((a - b) / 2) * ((a + b) / 2) = m ∧ ((a - b) / 2).Coprime ((a + b) / 2) ∧
    (a - b) / 2 + (a + b) / 2 = a ∧ (a + b) / 2 = (a - b) / 2 + b := by
  have h2m : 2 * ((a - b) / 2) = a - b := by omega
  have h2p : 2 * ((a + b) / 2) = a + b := by omega
  have hsum : (a - b) / 2 + (a + b) / 2 = a := by omega
  have hdiff : (a + b) / 2 = (a - b) / 2 + b := by omega
  have hmul : ((a - b) / 2) * ((a + b) / 2) = m := by
    have h4 : 4 * (((a - b) / 2) * ((a + b) / 2)) = (a - b) * (a + b) := by
      calc 4 * (((a - b) / 2) * ((a + b) / 2))
          = (2 * ((a - b) / 2)) * (2 * ((a + b) / 2)) := by ring
        _ = (a - b) * (a + b) := by rw [h2m, h2p]
    have hsq : (a - b) * (a + b) + b ^ 2 = a ^ 2 := by
      have ha' : a = (a - b) + b := by omega
      calc (a - b) * (a + b) + b ^ 2
          = (a - b) * ((a - b) + b + b) + b ^ 2 := by rw [← ha']
        _ = ((a - b) + b) ^ 2 := by ring
        _ = a ^ 2 := by rw [← ha']
    linarith
  have hcop' : ((a - b) / 2).Coprime ((a + b) / 2) := by
    refine coprime_of_prime_dvd fun p hp hd1 hd2 => ?_
    have hpa : p ∣ a := hsum ▸ dvd_add hd1 hd2
    have hpb : p ∣ b := (Nat.dvd_add_right hd1).mp (hdiff ▸ hd2)
    have hp1 : p ∣ 1 := by
      have := Nat.dvd_gcd hpa hpb
      rwa [hcop.gcd_eq_one] at this
    exact hp.ne_one (Nat.dvd_one.mp hp1)
  exact ⟨hmul, hcop', hsum, hdiff⟩

private lemma coprime_mul_eq_sqfree_mul_sq {A B k c : ℕ} (hcop : A.Coprime B) (hsf : Squarefree k)
    (h : A * B = k * c ^ 2) :
    ∃ d₁ d₂ p q : ℕ, d₁ * d₂ = k ∧ A = d₁ * p ^ 2 ∧ B = d₂ * q ^ 2 ∧ p * q = c ∧
      (d₁ * p).Coprime (d₂ * q) := by
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hsf.ne_zero
  let d₁ : ℕ := Nat.gcd A k
  let d₂ : ℕ := k / d₁
  have hd₁_dvd_k : d₁ ∣ k := Nat.gcd_dvd_right A k
  have hd₁_dvd_A : d₁ ∣ A := Nat.gcd_dvd_left A k
  have hd12 : d₁ * d₂ = k := Nat.mul_div_cancel' hd₁_dvd_k
  have hd₁_pos : 0 < d₁ := Nat.gcd_pos_of_pos_right A hk_pos
  have hd₂_pos : 0 < d₂ := by
    by_contra h0
    have : d₂ = 0 := Nat.eq_zero_of_not_pos h0
    rw [this, mul_zero] at hd12
    omega
  have hcop_d : d₁.Coprime d₂ := Nat.coprime_of_squarefree_mul (hd12.symm ▸ hsf)
  have hA_eq : A = d₁ * (A / d₁) := (Nat.mul_div_cancel' hd₁_dvd_A).symm
  have h1 : (A / d₁) * B = d₂ * c ^ 2 := by
    refine Nat.eq_of_mul_eq_mul_left hd₁_pos ?_
    calc d₁ * ((A / d₁) * B) = (d₁ * (A / d₁)) * B := by ring
      _ = A * B := by rw [← hA_eq]
      _ = (d₁ * d₂) * c ^ 2 := by rw [h, hd12]
      _ = d₁ * (d₂ * c ^ 2) := by ring
  have hcop_Ad2 : (A / d₁).Coprime d₂ := by
    refine coprime_of_prime_dvd fun p hp hpa hpd2 => ?_
    have hpA : p ∣ A := hA_eq ▸ dvd_mul_of_dvd_right hpa d₁
    have hpk : p ∣ k := hd12 ▸ dvd_mul_of_dvd_right hpd2 d₁
    have hpd1 : p ∣ d₁ := Nat.dvd_gcd hpA hpk
    have hp1 : p ∣ 1 := by
      have := Nat.dvd_gcd hpd1 hpd2
      rwa [hcop_d.gcd_eq_one] at this
    exact hp.ne_one (Nat.dvd_one.mp hp1)
  have hd₂_dvd_B : d₂ ∣ B := hcop_Ad2.symm.dvd_of_dvd_mul_left ⟨c ^ 2, h1⟩
  have hB_eq : B = d₂ * (B / d₂) := (Nat.mul_div_cancel' hd₂_dvd_B).symm
  have h2 : (A / d₁) * (B / d₂) = c ^ 2 := by
    refine Nat.eq_of_mul_eq_mul_left hd₂_pos ?_
    calc d₂ * ((A / d₁) * (B / d₂)) = (A / d₁) * (d₂ * (B / d₂)) := by ring
      _ = (A / d₁) * B := by rw [← hB_eq]
      _ = d₂ * c ^ 2 := h1
  have hcop_AB' : (A / d₁).Coprime (B / d₂) := by
    refine coprime_of_prime_dvd fun p hp hpa hpb => ?_
    have hpA : p ∣ A := hA_eq ▸ dvd_mul_of_dvd_right hpa d₁
    have hpB : p ∣ B := hB_eq ▸ dvd_mul_of_dvd_right hpb d₂
    have hp1 : p ∣ 1 := by
      have := Nat.dvd_gcd hpA hpB
      rwa [hcop.gcd_eq_one] at this
    exact hp.ne_one (Nat.dvd_one.mp hp1)
  obtain ⟨p, q, hp_eq, hq_eq⟩ := coprime_mul_eq_sq hcop_AB' h2
  have hpq : p * q = c :=
    eq_of_sq_eq_sq (by rw [mul_pow, ← hp_eq, ← hq_eq, h2])
  have hA_fin : A = d₁ * p ^ 2 := by rw [hA_eq, hp_eq]
  have hB_fin : B = d₂ * q ^ 2 := by rw [hB_eq, hq_eq]
  have hcop_fin : (d₁ * p).Coprime (d₂ * q) := by
    refine coprime_of_prime_dvd fun l hl h1l h2l => ?_
    have hlA : l ∣ A := by
      rw [hA_fin, show d₁ * p ^ 2 = (d₁ * p) * p by ring]
      exact dvd_mul_of_dvd_left h1l p
    have hlB : l ∣ B := by
      rw [hB_fin, show d₂ * q ^ 2 = (d₂ * q) * q by ring]
      exact dvd_mul_of_dvd_left h2l q
    have hl1 : l ∣ 1 := by
      have := Nat.dvd_gcd hlA hlB
      rwa [hcop.gcd_eq_one] at this
    exact hl.ne_one (Nat.dvd_one.mp hl1)
  exact ⟨d₁, d₂, p, q, hd12, hA_fin, hB_fin, hpq, hcop_fin⟩

private lemma squarefree_five : Squarefree (5 : ℕ) :=
  (Nat.prime_iff.mp (by decide : Nat.Prime 5)).squarefree

private lemma squarefree_fifteen : Squarefree (15 : ℕ) := by
  have h35 : (3 : ℕ).Coprime 5 := by decide
  have h := (Nat.squarefree_mul h35).mpr
    ⟨(Nat.prime_iff.mp (by decide : Nat.Prime 3)).squarefree, squarefree_five⟩
  simpa using h

private lemma not_dvd_three_sum_sq {a b : ℕ} (hcop : a.Coprime b) : ¬ 3 ∣ a ^ 2 + b ^ 2 := by
  intro hd
  have hmod : (a ^ 2 + b ^ 2) % 3 = 0 := Nat.mod_eq_zero_of_dvd hd
  have ha := sq_mod_three a
  have hb := sq_mod_three b
  have ha0 : a % 3 = 0 := by
    by_contra h
    have := sq_mod_three_of_not_dvd h
    omega
  have hb0 : b % 3 = 0 := by
    by_contra h
    have := sq_mod_three_of_not_dvd h
    omega
  have h31 : 3 ∣ 1 := by
    have := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero ha0) (Nat.dvd_of_mod_eq_zero hb0)
    rwa [hcop.gcd_eq_one] at this
  omega

private lemma sq_le_sq_of_le {a b : ℕ} (h : a ≤ b) : a ^ 2 ≤ b ^ 2 :=
  Nat.pow_le_pow_left h 2

private lemma sq_lt_sq_of_lt {a b : ℕ} (h : a < b) : a ^ 2 < b ^ 2 :=
  Nat.pow_lt_pow_left h (by decide)

private lemma pos_of_sq_pos {a : ℕ} (h : 0 < a ^ 2) : 0 < a :=
  Nat.pos_of_ne_zero fun h0 => by simp [h0] at h

private lemma lt_of_sq_lt_sq {a b : ℕ} (h : a ^ 2 < b ^ 2) : a < b :=
  lt_of_not_ge fun hge => not_lt_of_ge (Nat.pow_le_pow_left hge 2) h

private lemma mul_sq_le_sq {c a b : ℕ} (h : c * a ≤ b) : c ^ 2 * a ^ 2 ≤ b ^ 2 := by
  have := sq_le_sq_of_le h
  rwa [mul_pow] at this

private lemma mul_sq_lt_sq {c a b : ℕ} (h : c * a < b) : c ^ 2 * a ^ 2 < b ^ 2 := by
  have := sq_lt_sq_of_lt h
  rwa [mul_pow] at this

private lemma sq_le_mul_sq {c a b : ℕ} (h : a ≤ c * b) : a ^ 2 ≤ c ^ 2 * b ^ 2 := by
  have := sq_le_sq_of_le h
  rwa [mul_pow] at this

private lemma int_sub_sq_nonneg {a b : ℕ} (h : b ≤ a) : (0 : ℤ) ≤ (a : ℤ) ^ 2 - (b : ℤ) ^ 2 := by
  have : (b : ℤ) ^ 2 ≤ (a : ℤ) ^ 2 := by exact_mod_cast sq_le_sq_of_le h
  linarith

private lemma even_case_1_15 {D m u p q : ℕ}
    (hm : 0 < m) (hp_pos : 0 < p) (hq_pos : 0 < q)
    (hmk_pq : m ^ 2 + 4 * p ^ 2 * q ^ 2 = u ^ 2)
    (hD_pq : D = 2 * m * p * q)
    (hpq_opp : p % 2 ≠ q % 2)
    (hcop_pq : (1 * p).Coprime (15 * q))
    (hu_diff : 1 * p ^ 2 + u = 15 * q ^ 2) :
    ∃ D' < D, Sol D' := by
  have hmZ : (m : ℤ) ^ 2 = ((p : ℤ) ^ 2 - 9 * (q : ℤ) ^ 2) * ((p : ℤ) ^ 2 - 25 * (q : ℤ) ^ 2) := by
    have huZ' : 1 * (p : ℤ) ^ 2 + (u : ℤ) = 15 * (q : ℤ) ^ 2 := by exact_mod_cast hu_diff
    have huZ : (u : ℤ) = 15 * (q : ℤ) ^ 2 - (p : ℤ) ^ 2 := by linarith
    have hmkZ : (m : ℤ) ^ 2 + 4 * (p : ℤ) ^ 2 * (q : ℤ) ^ 2 = (u : ℤ) ^ 2 := by
      exact_mod_cast hmk_pq
    rw [huZ] at hmkZ
    linear_combination hmkZ
  have hcop_pq1 : p.Coprime (15 * q) := by simpa using hcop_pq
  have hcop_pq' : p.Coprime q := by
    refine coprime_of_prime_dvd fun l hl h1 h2 => ?_
    have hl1 : l ∣ 1 := by
      have := Nat.dvd_gcd h1 (dvd_mul_of_dvd_right h2 15)
      rwa [hcop_pq1.gcd_eq_one] at this
    exact hl.ne_one (Nat.dvd_one.mp hl1)
  have hp_not3 : p % 3 ≠ 0 := by
    intro h3
    have h31 : 3 ∣ 1 := by
      have := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h3)
        (dvd_mul_of_dvd_left (by decide : 3 ∣ 15) q)
      rwa [hcop_pq1.gcd_eq_one] at this
    omega
  rcases lt_or_ge (5 * q) p with hgt | hle
  · have h9 : 9 * q ^ 2 ≤ p ^ 2 := by simpa using mul_sq_le_sq (c := 3) (by omega : 3 * q ≤ p)
    have h25 : 25 * q ^ 2 ≤ p ^ 2 := by simpa using mul_sq_le_sq (c := 5) (by omega : 5 * q ≤ p)
    have hmulN : (p ^ 2 - 9 * q ^ 2) * (p ^ 2 - 25 * q ^ 2) = m ^ 2 := by
      zify [h9, h25]; linear_combination -hmZ
    have hcop_f : (p ^ 2 - 9 * q ^ 2).Coprime (p ^ 2 - 25 * q ^ 2) := by
      refine coprime_of_prime_dvd fun l hl h1 h2 => ?_
      have hl2 : l ≠ 2 := by
        intro h2'; subst h2'
        have hmod := Nat.mod_eq_zero_of_dvd h1
        have hp2 := sq_mod_two p; have hq2 := sq_mod_two q
        omega
      have hl16 : l ∣ 16 * q ^ 2 := by
        have : 16 * q ^ 2 = (p ^ 2 - 9 * q ^ 2) - (p ^ 2 - 25 * q ^ 2) := by omega
        exact this ▸ Nat.dvd_sub h1 h2
      have hcop_l16 : l.Coprime 16 := by
        simpa [show (2 : ℕ) ^ 4 = 16 by decide] using
          ((Nat.coprime_primes hl Nat.prime_two).mpr hl2).pow_right 4
      have hlq : l ∣ q := hl.dvd_of_dvd_pow (hcop_l16.dvd_of_dvd_mul_left hl16)
      have hlp : l ∣ p := hl.dvd_of_dvd_pow (by
        have : p ^ 2 = (p ^ 2 - 9 * q ^ 2) + 9 * q ^ 2 := by omega
        exact this.symm ▸ dvd_add h1 (dvd_mul_of_dvd_right (hlq.trans (dvd_pow_self q (by decide : 2 ≠ 0))) 9))
      have hl1 : l ∣ 1 := by
        have := Nat.dvd_gcd hlp hlq
        rwa [hcop_pq'.gcd_eq_one] at this
      exact hl.ne_one (Nat.dvd_one.mp hl1)
    obtain ⟨r, s, hr_eq, hs_eq⟩ := coprime_mul_eq_sq hcop_f hmulN
    have hr_pos : 0 < r := by
      have h9lt : 9 * q ^ 2 < p ^ 2 := by simpa using mul_sq_lt_sq (c := 3) (by omega : 3 * q < p)
      exact pos_of_sq_pos (by omega)
    have hs_pos : 0 < s := by
      have h25lt : 25 * q ^ 2 < p ^ 2 := by simpa using mul_sq_lt_sq (c := 5) (by omega : 5 * q < p)
      exact pos_of_sq_pos (by omega)
    have hcop_rq : r.Coprime q := by
      refine coprime_of_prime_dvd fun l hl h1 h2 => ?_
      have hlp : l ∣ p := hl.dvd_of_dvd_pow (by
        have : p ^ 2 = r ^ 2 + 9 * q ^ 2 := by omega
        exact this.symm ▸ dvd_add (h1.trans (dvd_pow_self r (by decide : 2 ≠ 0)))
          (dvd_mul_of_dvd_right (h2.trans (dvd_pow_self q (by decide : 2 ≠ 0))) 9))
      have hl1 : l ∣ 1 := by
        have := Nat.dvd_gcd hlp h2
        rwa [hcop_pq'.gcd_eq_one] at this
      exact hl.ne_one (Nat.dvd_one.mp hl1)
    have hq_lt_D : q < D := by
      have h1 : 1 ≤ m * p := Nat.mul_pos hm hp_pos
      have h2 : 2 * q ≤ 2 * (m * p) * q := Nat.mul_le_mul_right q (by omega)
      have h3 : 2 * (m * p) * q = D := by rw [hD_pq]; ring
      omega
    exact ⟨q, hq_lt_D, r, p, s, hr_pos, hp_pos, hs_pos, hq_pos, hcop_rq, by omega, by omega⟩
  · exfalso
    have hlt3 : p < 3 * q := by
      by_contra hge
      have hgeZ : 3 * (q : ℤ) ≤ (p : ℤ) := by omega
      have hleZ : (p : ℤ) ≤ 5 * (q : ℤ) := by omega
      have hpZ : (0 : ℤ) ≤ p := Nat.cast_nonneg p
      have hqZ : (0 : ℤ) ≤ q := Nat.cast_nonneg q
      have h1 : 0 ≤ (p : ℤ) ^ 2 - 9 * (q : ℤ) ^ 2 := by
        have : (9 * q ^ 2 : ℕ) ≤ p ^ 2 := by simpa using mul_sq_le_sq (c := 3) (by omega : 3 * q ≤ p)
        have hZ : 9 * (q : ℤ) ^ 2 ≤ (p : ℤ) ^ 2 := by exact_mod_cast this
        linarith
      have h2 : (p : ℤ) ^ 2 - 25 * (q : ℤ) ^ 2 ≤ 0 := by
        have : p ^ 2 ≤ 25 * q ^ 2 := by simpa using sq_le_mul_sq (c := 5) (by omega : p ≤ 5 * q)
        have hZ : (p : ℤ) ^ 2 ≤ 25 * (q : ℤ) ^ 2 := by exact_mod_cast this
        linarith
      have hprod : ((p : ℤ) ^ 2 - 9 * (q : ℤ) ^ 2) * ((p : ℤ) ^ 2 - 25 * (q : ℤ) ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos h1 h2
      have hmpos : (0 : ℤ) < (m : ℤ) ^ 2 := by exact_mod_cast pow_pos hm 2
      linarith
    have h9 : p ^ 2 ≤ 9 * q ^ 2 := by simpa using sq_le_mul_sq (c := 3) (by omega : p ≤ 3 * q)
    have h25 : p ^ 2 ≤ 25 * q ^ 2 := by simpa using sq_le_mul_sq (c := 5) (by omega : p ≤ 5 * q)
    have hmulN : (9 * q ^ 2 - p ^ 2) * (25 * q ^ 2 - p ^ 2) = m ^ 2 := by
      zify [h9, h25]; linear_combination -hmZ
    have hcop_f : (9 * q ^ 2 - p ^ 2).Coprime (25 * q ^ 2 - p ^ 2) := by
      refine coprime_of_prime_dvd fun l hl h1 h2 => ?_
      have hl2 : l ≠ 2 := by
        intro h2'; subst h2'
        have hmod := Nat.mod_eq_zero_of_dvd h1
        have hp2 := sq_mod_two p; have hq2 := sq_mod_two q
        omega
      have hl16 : l ∣ 16 * q ^ 2 := by
        have : 16 * q ^ 2 = (25 * q ^ 2 - p ^ 2) - (9 * q ^ 2 - p ^ 2) := by omega
        exact this ▸ Nat.dvd_sub h2 h1
      have hcop_l16 : l.Coprime 16 := by
        simpa [show (2 : ℕ) ^ 4 = 16 by decide] using
          ((Nat.coprime_primes hl Nat.prime_two).mpr hl2).pow_right 4
      have hlq : l ∣ q := hl.dvd_of_dvd_pow (hcop_l16.dvd_of_dvd_mul_left hl16)
      have hlp : l ∣ p := hl.dvd_of_dvd_pow (by
        have : p ^ 2 = 9 * q ^ 2 - (9 * q ^ 2 - p ^ 2) := by omega
        exact this.symm ▸ Nat.dvd_sub (dvd_mul_of_dvd_right (hlq.trans (dvd_pow_self q (by decide : 2 ≠ 0))) 9) h1)
      have hl1 : l ∣ 1 := by
        have := Nat.dvd_gcd hlp hlq
        rwa [hcop_pq'.gcd_eq_one] at this
      exact hl.ne_one (Nat.dvd_one.mp hl1)
    obtain ⟨r, _, hr_eq, _⟩ := coprime_mul_eq_sq hcop_f hmulN
    have h3eq : r ^ 2 + p ^ 2 = 9 * q ^ 2 := by omega
    have hr3 := sq_mod_three r
    have hp3 := sq_mod_three_of_not_dvd hp_not3
    omega

private lemma even_case_3_5 {D m u p q : ℕ}
    (hm : 0 < m) (hu_pos : 0 < u) (hp_pos : 0 < p) (hq_pos : 0 < q)
    (hmk_pq : m ^ 2 + 4 * p ^ 2 * q ^ 2 = u ^ 2)
    (hD_pq : D = 2 * m * p * q)
    (hpq_opp : p % 2 ≠ q % 2)
    (hcop_pq : (3 * p).Coprime (5 * q))
    (hu_diff : 3 * p ^ 2 + u = 5 * q ^ 2) :
    ∃ D' < D, Sol D' := by
  have hmZ : (m : ℤ) ^ 2 = ((p : ℤ) ^ 2 - (q : ℤ) ^ 2) * (9 * (p : ℤ) ^ 2 - 25 * (q : ℤ) ^ 2) := by
    have huZ' : 3 * (p : ℤ) ^ 2 + (u : ℤ) = 5 * (q : ℤ) ^ 2 := by exact_mod_cast hu_diff
    have huZ : (u : ℤ) = 5 * (q : ℤ) ^ 2 - 3 * (p : ℤ) ^ 2 := by linarith
    have hmkZ : (m : ℤ) ^ 2 + 4 * (p : ℤ) ^ 2 * (q : ℤ) ^ 2 = (u : ℤ) ^ 2 := by
      exact_mod_cast hmk_pq
    rw [huZ] at hmkZ
    linear_combination hmkZ
  have hcop_pq' : p.Coprime q := by
    refine coprime_of_prime_dvd fun l hl h1 h2 => ?_
    have hl1 : l ∣ 1 := by
      have := Nat.dvd_gcd (dvd_mul_of_dvd_right h1 3) (dvd_mul_of_dvd_right h2 5)
      rwa [hcop_pq.gcd_eq_one] at this
    exact hl.ne_one (Nat.dvd_one.mp hl1)
  have hp_lt_q : p < q := by
    by_contra hge
    have hgeZ : (q : ℤ) ≤ (p : ℤ) := by omega
    have hpZ : (0 : ℤ) ≤ p := Nat.cast_nonneg p
    have hqZ : (0 : ℤ) ≤ q := Nat.cast_nonneg q
    have h1 : 0 ≤ (p : ℤ) ^ 2 - (q : ℤ) ^ 2 := int_sub_sq_nonneg (by omega : q ≤ p)
    have h2 : 9 * (p : ℤ) ^ 2 - 25 * (q : ℤ) ^ 2 ≤ 0 := by
      have hN : 3 * p ^ 2 < 5 * q ^ 2 := by omega
      have hZ : 3 * (p : ℤ) ^ 2 < 5 * (q : ℤ) ^ 2 := by exact_mod_cast hN
      have hq0 : (0 : ℤ) ≤ (q : ℤ) ^ 2 := sq_nonneg (q : ℤ)
      linarith
    have hprod := mul_nonpos_of_nonneg_of_nonpos h1 h2
    have hmpos : (0 : ℤ) < (m : ℤ) ^ 2 := by exact_mod_cast pow_pos hm 2
    linarith
  have h1 : p ^ 2 ≤ q ^ 2 := sq_le_sq_of_le (by omega)
  have h2 : 9 * p ^ 2 ≤ 25 * q ^ 2 := by have := sq_le_sq_of_le (by omega : 3 * p ≤ 5 * q); linarith
  have hmulN : (q ^ 2 - p ^ 2) * (25 * q ^ 2 - 9 * p ^ 2) = m ^ 2 := by
    zify [h1, h2]; linear_combination -hmZ
  have hcop_f : (q ^ 2 - p ^ 2).Coprime (25 * q ^ 2 - 9 * p ^ 2) := by
    refine coprime_of_prime_dvd fun l hl hd1 hd2 => ?_
    have hl2 : l ≠ 2 := by
      intro h2'; subst h2'
      have hmod := Nat.mod_eq_zero_of_dvd hd1
      have hp2 := sq_mod_two p; have hq2 := sq_mod_two q
      omega
    have hl16 : l ∣ 16 * q ^ 2 := by
      have : 16 * q ^ 2 = (25 * q ^ 2 - 9 * p ^ 2) - 9 * (q ^ 2 - p ^ 2) := by omega
      exact this ▸ Nat.dvd_sub hd2 (dvd_mul_of_dvd_right hd1 9)
    have hcop_l16 : l.Coprime 16 := by
      simpa [show (2 : ℕ) ^ 4 = 16 by decide] using
        ((Nat.coprime_primes hl Nat.prime_two).mpr hl2).pow_right 4
    have hlq : l ∣ q := hl.dvd_of_dvd_pow (hcop_l16.dvd_of_dvd_mul_left hl16)
    have hlp : l ∣ p := hl.dvd_of_dvd_pow (by
      have : p ^ 2 = q ^ 2 - (q ^ 2 - p ^ 2) := by omega
      exact this.symm ▸ Nat.dvd_sub (hlq.trans (dvd_pow_self q (by decide : 2 ≠ 0))) hd1)
    have hl1 : l ∣ 1 := by
      have := Nat.dvd_gcd hlp hlq
      rwa [hcop_pq'.gcd_eq_one] at this
    exact hl.ne_one (Nat.dvd_one.mp hl1)
  obtain ⟨r, s, hr_eq, hs_eq⟩ := coprime_mul_eq_sq hcop_f hmulN
  have hr_pos : 0 < r := by
    have hlt1 : p ^ 2 < q ^ 2 := sq_lt_sq_of_lt hp_lt_q
    exact pos_of_sq_pos (by omega)
  have hs_pos : 0 < s := by
    have hlt2 : 9 * p ^ 2 < 25 * q ^ 2 := by
      have := sq_lt_sq_of_lt (by omega : 3 * p < 5 * q)
      linarith
    exact pos_of_sq_pos (by omega)
  have hr_odd : r % 2 = 1 := by
    have hp2 := sq_mod_two p; have hq2 := sq_mod_two q; have hr2 := sq_mod_two r
    omega
  have hcop_4qr : (4 * q).Coprime r := by
    refine coprime_of_prime_dvd fun l hl h1l h2l => ?_
    have hl2 : l ≠ 2 := by
      intro h2'; subst h2'
      have := Nat.mod_eq_zero_of_dvd h2l
      omega
    have hlq : l ∣ q := by
      have hcop4 : l.Coprime 4 := by
        simpa [show (2 : ℕ) ^ 2 = 4 by decide] using
          ((Nat.coprime_primes hl Nat.prime_two).mpr hl2).pow_right 2
      exact hcop4.dvd_of_dvd_mul_left h1l
    have hlp : l ∣ p := hl.dvd_of_dvd_pow (by
      have : p ^ 2 = q ^ 2 - r ^ 2 := by omega
      exact this.symm ▸ Nat.dvd_sub (hlq.trans (dvd_pow_self q (by decide : 2 ≠ 0)))
        (h2l.trans (dvd_pow_self r (by decide : 2 ≠ 0))))
    have hl1 : l ∣ 1 := by
      have := Nat.dvd_gcd hlp hlq
      rwa [hcop_pq'.gcd_eq_one] at this
    exact hl.ne_one (Nat.dvd_one.mp hl1)
  have hr_lt_D : r < D := by
    have hrq : r < q := lt_of_sq_lt_sq (by have : 0 < p ^ 2 := pow_pos hp_pos 2; omega)
    have hmp : 1 ≤ m * p := Nat.mul_pos hm hp_pos
    have h2q : 2 * q ≤ 2 * (m * p) * q := Nat.mul_le_mul_right q (by omega)
    have h3 : 2 * (m * p) * q = D := by rw [hD_pq]; ring
    omega
  have hr_sq : r ^ 2 + p ^ 2 = q ^ 2 := by omega
  have hs_sq : s ^ 2 + 9 * p ^ 2 = 25 * q ^ 2 := by omega
  refine ⟨r, hr_lt_D, 4 * q, s, 4 * p, by omega, hs_pos, by omega, hr_pos, hcop_4qr, ?_, ?_⟩
  · calc (4 * q) ^ 2 + 9 * r ^ 2 = 16 * q ^ 2 + 9 * r ^ 2 := by ring
      _ = s ^ 2 := by linarith
  · calc (4 * q) ^ 2 = 16 * q ^ 2 := by ring
      _ = 16 * p ^ 2 + 16 * r ^ 2 := by linarith
      _ = (4 * p) ^ 2 + 16 * r ^ 2 := by ring

private lemma even_case_5_3 {m u p q : ℕ}
    (hm : 0 < m) (hu_pos : 0 < u)
    (hmk_pq : m ^ 2 + 4 * p ^ 2 * q ^ 2 = u ^ 2)
    (hpq_opp : p % 2 ≠ q % 2)
    (hcop_pq : (5 * p).Coprime (3 * q))
    (hu_diff : 5 * p ^ 2 + u = 3 * q ^ 2) :
    False := by
  have hmZ : (m : ℤ) ^ 2 = ((q : ℤ) ^ 2 - (p : ℤ) ^ 2) * (9 * (q : ℤ) ^ 2 - 25 * (p : ℤ) ^ 2) := by
    have huZ' : 5 * (p : ℤ) ^ 2 + (u : ℤ) = 3 * (q : ℤ) ^ 2 := by exact_mod_cast hu_diff
    have huZ : (u : ℤ) = 3 * (q : ℤ) ^ 2 - 5 * (p : ℤ) ^ 2 := by linarith
    have hmkZ : (m : ℤ) ^ 2 + 4 * (p : ℤ) ^ 2 * (q : ℤ) ^ 2 = (u : ℤ) ^ 2 := by
      exact_mod_cast hmk_pq
    rw [huZ] at hmkZ
    linear_combination hmkZ
  have hcop_qp : q.Coprime p := by
    refine coprime_of_prime_dvd fun l hl h1 h2 => ?_
    have hl1 : l ∣ 1 := by
      have := Nat.dvd_gcd (dvd_mul_of_dvd_right h2 5) (dvd_mul_of_dvd_right h1 3)
      rwa [hcop_pq.gcd_eq_one] at this
    exact hl.ne_one (Nat.dvd_one.mp hl1)
  have hp_not3 : p % 3 ≠ 0 := by
    intro h3
    have h31 : 3 ∣ 1 := by
      have := Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h3) 5)
        (dvd_mul_of_dvd_left dvd_rfl q)
      rwa [hcop_pq.gcd_eq_one] at this
    omega
  have hgt : 5 * p < 3 * q := by
    by_contra hle
    have hleZ : 3 * (q : ℤ) ≤ 5 * (p : ℤ) := by omega
    have hpZ : (0 : ℤ) ≤ p := Nat.cast_nonneg p
    have hqZ : (0 : ℤ) ≤ q := Nat.cast_nonneg q
    have h1 : 0 ≤ (q : ℤ) ^ 2 - (p : ℤ) ^ 2 := by
      have hN : 5 * p ^ 2 < 3 * q ^ 2 := by omega
      have hZ : 5 * (p : ℤ) ^ 2 < 3 * (q : ℤ) ^ 2 := by exact_mod_cast hN
      have hp0 : (0 : ℤ) ≤ (p : ℤ) ^ 2 := sq_nonneg (p : ℤ)
      linarith
    have h2 : 9 * (q : ℤ) ^ 2 - 25 * (p : ℤ) ^ 2 ≤ 0 := by
      have hN : (3 * q) ^ 2 ≤ (5 * p) ^ 2 := sq_le_sq_of_le (by omega)
      have hZ : 9 * (q : ℤ) ^ 2 ≤ 25 * (p : ℤ) ^ 2 := by
        have : 9 * q ^ 2 ≤ 25 * p ^ 2 := by linarith
        exact_mod_cast this
      linarith
    have hprod := mul_nonpos_of_nonneg_of_nonpos h1 h2
    have hmpos : (0 : ℤ) < (m : ℤ) ^ 2 := by exact_mod_cast pow_pos hm 2
    linarith
  have h1 : p ^ 2 ≤ q ^ 2 := sq_le_sq_of_le (by omega)
  have h2 : 25 * p ^ 2 ≤ 9 * q ^ 2 := by have := sq_le_sq_of_le (by omega : 5 * p ≤ 3 * q); linarith
  have hmulN : (q ^ 2 - p ^ 2) * (9 * q ^ 2 - 25 * p ^ 2) = m ^ 2 := by
    zify [h1, h2]; linear_combination -hmZ
  have hcop_f : (q ^ 2 - p ^ 2).Coprime (9 * q ^ 2 - 25 * p ^ 2) := by
    refine coprime_of_prime_dvd fun l hl hd1 hd2 => ?_
    have hl2 : l ≠ 2 := by
      intro h2'; subst h2'
      have hmod := Nat.mod_eq_zero_of_dvd hd1
      have hp2 := sq_mod_two p; have hq2 := sq_mod_two q
      omega
    have hl16 : l ∣ 16 * p ^ 2 := by
      have : 16 * p ^ 2 = 9 * (q ^ 2 - p ^ 2) - (9 * q ^ 2 - 25 * p ^ 2) := by omega
      exact this ▸ Nat.dvd_sub (dvd_mul_of_dvd_right hd1 9) hd2
    have hcop_l16 : l.Coprime 16 := by
      simpa [show (2 : ℕ) ^ 4 = 16 by decide] using
        ((Nat.coprime_primes hl Nat.prime_two).mpr hl2).pow_right 4
    have hlp : l ∣ p := hl.dvd_of_dvd_pow (hcop_l16.dvd_of_dvd_mul_left hl16)
    have hlq : l ∣ q := hl.dvd_of_dvd_pow (by
      have : q ^ 2 = (q ^ 2 - p ^ 2) + p ^ 2 := by omega
      exact this.symm ▸ dvd_add hd1 (hlp.trans (dvd_pow_self p (by decide : 2 ≠ 0))))
    have hl1 : l ∣ 1 := by
      have := Nat.dvd_gcd hlq hlp
      rwa [hcop_qp.gcd_eq_one] at this
    exact hl.ne_one (Nat.dvd_one.mp hl1)
  obtain ⟨_, s, _, hs_eq⟩ := coprime_mul_eq_sq hcop_f hmulN
  have h3eq : s ^ 2 + 25 * p ^ 2 = 9 * q ^ 2 := by omega
  have hs3 := sq_mod_three s
  have hp3 := sq_mod_three_of_not_dvd hp_not3
  omega

private lemma even_case_15_1 {D m u p q : ℕ}
    (hm : 0 < m) (hu_pos : 0 < u) (hp_pos : 0 < p) (hq_pos : 0 < q)
    (hmk_pq : m ^ 2 + 4 * p ^ 2 * q ^ 2 = u ^ 2)
    (hD_pq : D = 2 * m * p * q)
    (hpq_opp : p % 2 ≠ q % 2)
    (hcop_pq : (15 * p).Coprime (1 * q))
    (hu_diff : 15 * p ^ 2 + u = 1 * q ^ 2) :
    ∃ D' < D, Sol D' := by
  have hmZ : (m : ℤ) ^ 2 = ((q : ℤ) ^ 2 - 9 * (p : ℤ) ^ 2) * ((q : ℤ) ^ 2 - 25 * (p : ℤ) ^ 2) := by
    have huZ' : 15 * (p : ℤ) ^ 2 + (u : ℤ) = 1 * (q : ℤ) ^ 2 := by exact_mod_cast hu_diff
    have huZ : (u : ℤ) = (q : ℤ) ^ 2 - 15 * (p : ℤ) ^ 2 := by linarith
    have hmkZ : (m : ℤ) ^ 2 + 4 * (p : ℤ) ^ 2 * (q : ℤ) ^ 2 = (u : ℤ) ^ 2 := by
      exact_mod_cast hmk_pq
    rw [huZ] at hmkZ
    linear_combination hmkZ
  have hcop_pq1 : (15 * p).Coprime q := by simpa using hcop_pq
  have hcop_qp : q.Coprime p := by
    refine coprime_of_prime_dvd fun l hl h1 h2 => ?_
    have hl1 : l ∣ 1 := by
      have := Nat.dvd_gcd (dvd_mul_of_dvd_right h2 15) h1
      rwa [hcop_pq1.gcd_eq_one] at this
    exact hl.ne_one (Nat.dvd_one.mp hl1)
  have hq_gt : 5 * p < q := by
    by_contra hle
    have hleZ : (q : ℤ) ≤ 5 * (p : ℤ) := by omega
    have hpZ : (0 : ℤ) ≤ p := Nat.cast_nonneg p
    have hqZ : (0 : ℤ) ≤ q := Nat.cast_nonneg q
    have h1 : 0 ≤ (q : ℤ) ^ 2 - 9 * (p : ℤ) ^ 2 := by
      have hN : 15 * p ^ 2 < q ^ 2 := by omega
      have hZ : 15 * (p : ℤ) ^ 2 < (q : ℤ) ^ 2 := by exact_mod_cast hN
      have hp0 : (0 : ℤ) ≤ (p : ℤ) ^ 2 := sq_nonneg (p : ℤ)
      linarith
    have h2 : (q : ℤ) ^ 2 - 25 * (p : ℤ) ^ 2 ≤ 0 := by
      have hN : q ^ 2 ≤ 25 * p ^ 2 := by simpa using sq_le_mul_sq (c := 5) (by omega : q ≤ 5 * p)
      have hZ : (q : ℤ) ^ 2 ≤ 25 * (p : ℤ) ^ 2 := by exact_mod_cast hN
      linarith
    have hprod := mul_nonpos_of_nonneg_of_nonpos h1 h2
    have hmpos : (0 : ℤ) < (m : ℤ) ^ 2 := by exact_mod_cast pow_pos hm 2
    linarith
  have h9 : 9 * p ^ 2 ≤ q ^ 2 := by simpa using mul_sq_le_sq (c := 3) (by omega : 3 * p ≤ q)
  have h25 : 25 * p ^ 2 ≤ q ^ 2 := by simpa using mul_sq_le_sq (c := 5) (by omega : 5 * p ≤ q)
  have hmulN : (q ^ 2 - 9 * p ^ 2) * (q ^ 2 - 25 * p ^ 2) = m ^ 2 := by
    zify [h9, h25]; linear_combination -hmZ
  have hcop_f : (q ^ 2 - 9 * p ^ 2).Coprime (q ^ 2 - 25 * p ^ 2) := by
    refine coprime_of_prime_dvd fun l hl h1 h2 => ?_
    have hl2 : l ≠ 2 := by
      intro h2'; subst h2'
      have hmod := Nat.mod_eq_zero_of_dvd h1
      have hp2 := sq_mod_two p; have hq2 := sq_mod_two q
      omega
    have hl16 : l ∣ 16 * p ^ 2 := by
      have : 16 * p ^ 2 = (q ^ 2 - 9 * p ^ 2) - (q ^ 2 - 25 * p ^ 2) := by omega
      exact this ▸ Nat.dvd_sub h1 h2
    have hcop_l16 : l.Coprime 16 := by
      simpa [show (2 : ℕ) ^ 4 = 16 by decide] using
        ((Nat.coprime_primes hl Nat.prime_two).mpr hl2).pow_right 4
    have hlp : l ∣ p := hl.dvd_of_dvd_pow (hcop_l16.dvd_of_dvd_mul_left hl16)
    have hlq : l ∣ q := hl.dvd_of_dvd_pow (by
      have : q ^ 2 = (q ^ 2 - 9 * p ^ 2) + 9 * p ^ 2 := by omega
      exact this.symm ▸ dvd_add h1 (dvd_mul_of_dvd_right (hlp.trans (dvd_pow_self p (by decide : 2 ≠ 0))) 9))
    have hl1 : l ∣ 1 := by
      have := Nat.dvd_gcd hlq hlp
      rwa [hcop_qp.gcd_eq_one] at this
    exact hl.ne_one (Nat.dvd_one.mp hl1)
  obtain ⟨r, s, hr_eq, hs_eq⟩ := coprime_mul_eq_sq hcop_f hmulN
  have hr_pos : 0 < r := by
    have hlt9 : 9 * p ^ 2 < q ^ 2 := by simpa using mul_sq_lt_sq (c := 3) (by omega : 3 * p < q)
    exact pos_of_sq_pos (by omega)
  have hs_pos : 0 < s := by
    have hlt25 : 25 * p ^ 2 < q ^ 2 := by simpa using mul_sq_lt_sq (c := 5) (by omega : 5 * p < q)
    exact pos_of_sq_pos (by omega)
  have hcop_rp : r.Coprime p := by
    refine coprime_of_prime_dvd fun l hl h1 h2 => ?_
    have hlq : l ∣ q := hl.dvd_of_dvd_pow (by
      have : q ^ 2 = r ^ 2 + 9 * p ^ 2 := by omega
      exact this.symm ▸ dvd_add (h1.trans (dvd_pow_self r (by decide : 2 ≠ 0)))
        (dvd_mul_of_dvd_right (h2.trans (dvd_pow_self p (by decide : 2 ≠ 0))) 9))
    have hl1 : l ∣ 1 := by
      have := Nat.dvd_gcd hlq h2
      rwa [hcop_qp.gcd_eq_one] at this
    exact hl.ne_one (Nat.dvd_one.mp hl1)
  have hp_lt_D : p < D := by
    have hmq : 1 ≤ m * q := Nat.mul_pos hm hq_pos
    have h2p : 2 * p ≤ 2 * (m * q) * p := Nat.mul_le_mul_right p (by omega)
    have h3 : 2 * (m * q) * p = D := by rw [hD_pq]; ring
    omega
  exact ⟨p, hp_lt_D, r, q, s, hr_pos, hq_pos, hs_pos, hp_pos, hcop_rp, by omega, by omega⟩


private lemma descent_even_D {D : ℕ} (hD_even : D % 2 = 0) (hSol : Sol D) :
    ∃ D' : ℕ, D' < D ∧ Sol D' := by
  obtain ⟨X, Y, Z, _, _, _, hD, hcop_XD, hEq1, hEq2⟩ := hSol
  have hX_odd : X % 2 = 1 := by
    by_contra h
    have h2 : 2 ∣ 1 := by
      have := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega : X % 2 = 0))
        (Nat.dvd_of_mod_eq_zero hD_even)
      rwa [hcop_XD.gcd_eq_one] at this
    omega
  have hZ_odd : Z % 2 = 1 := by
    have hX2 := sq_mod_two X
    have hZ2 := sq_mod_two Z
    omega
  have hZX : Z < X := by nlinarith
  have hcop_XZ : X.Coprime Z := by
    refine coprime_of_prime_dvd fun p hp hpX hpZ => ?_
    have hp2 : p ≠ 2 := by
      intro h2; subst h2
      have := Nat.mod_eq_zero_of_dvd hpX
      omega
    have hp16 : p ∣ 16 * D ^ 2 := by
      have hsub : 16 * D ^ 2 = X ^ 2 - Z ^ 2 := by omega
      exact hsub ▸ Nat.dvd_sub (hpX.trans (dvd_pow_self X (by decide : 2 ≠ 0)))
        (hpZ.trans (dvd_pow_self Z (by decide : 2 ≠ 0)))
    have hcop_p16 : p.Coprime 16 := by
      simpa [show (2 : ℕ) ^ 4 = 16 by decide] using
        ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow_right 4
    have hpD : p ∣ D := hp.dvd_of_dvd_pow (hcop_p16.dvd_of_dvd_mul_left hp16)
    have hp1 : p ∣ 1 := by
      have := Nat.dvd_gcd hpX hpD
      rwa [hcop_XD.gcd_eq_one] at this
    exact hp.ne_one (Nat.dvd_one.mp hp1)
  have hEq2' : X ^ 2 = Z ^ 2 + 4 * (2 * D) ^ 2 := by rw [hEq2]; ring
  obtain ⟨hAB_mul, hAB_cop, hAB_sum, _⟩ := split_diff_sq_odd hZX hX_odd hZ_odd hcop_XZ hEq2'
  obtain ⟨α, β, hα_eq, hβ_eq⟩ := coprime_mul_eq_sq hAB_cop hAB_mul
  have hαβ : α * β = 2 * D :=
    eq_of_sq_eq_sq (by rw [mul_pow, ← hα_eq, ← hβ_eq, hAB_mul])
  have hcop_αβ : α.Coprime β := by
    refine coprime_of_prime_dvd fun p hp h1 h2 => ?_
    have hp1 : p ∣ 1 := by
      have := Nat.dvd_gcd (hα_eq ▸ h1.trans (dvd_pow_self α (by decide : 2 ≠ 0)))
        (hβ_eq ▸ h2.trans (dvd_pow_self β (by decide : 2 ≠ 0)))
      rwa [hAB_cop.gcd_eq_one] at this
    exact hp.ne_one (Nat.dvd_one.mp hp1)
  have hmk : ∃ m k : ℕ, 0 < m ∧ 0 < k ∧ m % 2 = 1 ∧ k % 2 = 0 ∧ m.Coprime k ∧
      X = m ^ 2 + 4 * k ^ 2 ∧ D = m * k := by
    rcases Nat.prime_two.dvd_mul.mp (⟨D, hαβ⟩ : 2 ∣ α * β) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hβ_odd : β % 2 = 1 := by
        by_contra h
        have h21 : 2 ∣ 1 := by
          have := Nat.dvd_gcd ⟨k, hk⟩ (Nat.dvd_of_mod_eq_zero (by omega : β % 2 = 0))
          rwa [hcop_αβ.gcd_eq_one] at this
        omega
      have hD_eq : D = β * k := by
        rw [hk] at hαβ
        have : 2 * D = 2 * (β * k) := by rw [← hαβ]; ring
        omega
      have hk_even : k % 2 = 0 := by
        by_contra h
        have : (β * k) % 2 = 1 := by rw [Nat.mul_mod, hβ_odd, show k % 2 = 1 by omega]
        omega
      have hcop_βk : β.Coprime k := by
        refine coprime_of_prime_dvd fun p hp h1 h2 => ?_
        have hp1 : p ∣ 1 := by
          have := Nat.dvd_gcd (hk ▸ dvd_mul_of_dvd_right h2 2) h1
          rwa [hcop_αβ.gcd_eq_one] at this
        exact hp.ne_one (Nat.dvd_one.mp hp1)
      have hβ_pos : 0 < β := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hD_eq; omega
      have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hD_eq; omega
      refine ⟨β, k, hβ_pos, hk_pos, hβ_odd, hk_even, hcop_βk, ?_, hD_eq⟩
      rw [← hAB_sum, hα_eq, hβ_eq, hk]; ring
    · have hα_odd : α % 2 = 1 := by
        by_contra h
        have h21 : 2 ∣ 1 := by
          have := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega : α % 2 = 0)) ⟨k, hk⟩
          rwa [hcop_αβ.gcd_eq_one] at this
        omega
      have hD_eq : D = α * k := by
        rw [hk] at hαβ
        have : 2 * D = 2 * (α * k) := by rw [← hαβ]; ring
        omega
      have hk_even : k % 2 = 0 := by
        by_contra h
        have : (α * k) % 2 = 1 := by rw [Nat.mul_mod, hα_odd, show k % 2 = 1 by omega]
        omega
      have hcop_αk : α.Coprime k := by
        refine coprime_of_prime_dvd fun p hp h1 h2 => ?_
        have hp1 : p ∣ 1 := by
          have := Nat.dvd_gcd h1 (hk ▸ dvd_mul_of_dvd_right h2 2)
          rwa [hcop_αβ.gcd_eq_one] at this
        exact hp.ne_one (Nat.dvd_one.mp hp1)
      have hα_pos : 0 < α := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hD_eq; omega
      have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hD_eq; omega
      refine ⟨α, k, hα_pos, hk_pos, hα_odd, hk_even, hcop_αk, ?_, hD_eq⟩
      rw [← hAB_sum, hα_eq, hβ_eq, hk]; ring
  obtain ⟨m, k, hm, hk, hm_odd, hk_even, hcop_mk, hX_mk, hD_mk⟩ := hmk
  have hY_fac : (m ^ 2 + k ^ 2) * (m ^ 2 + 16 * k ^ 2) = Y ^ 2 := by
    rw [← hEq1, hX_mk, hD_mk]; ring
  let g := Nat.gcd (m ^ 2 + k ^ 2) (m ^ 2 + 16 * k ^ 2)
  have hg_dvd_15k2 : g ∣ 15 * k ^ 2 := by
    have hsub : 15 * k ^ 2 = (m ^ 2 + 16 * k ^ 2) - (m ^ 2 + k ^ 2) := by omega
    exact hsub ▸ Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hg_cop_k : g.Coprime k := by
    refine coprime_of_prime_dvd fun p hp hpg hpk => ?_
    have hpm2k2 : p ∣ m ^ 2 + k ^ 2 := hpg.trans (Nat.gcd_dvd_left _ _)
    have hpm : p ∣ m := hp.dvd_of_dvd_pow
      ((Nat.dvd_add_left (hpk.trans (dvd_pow_self k (by decide : 2 ≠ 0)))).mp hpm2k2)
    have hp1 : p ∣ 1 := by
      have := Nat.dvd_gcd hpm hpk
      rwa [hcop_mk.gcd_eq_one] at this
    exact hp.ne_one (Nat.dvd_one.mp hp1)
  have hg_dvd_15 : g ∣ 15 := (hg_cop_k.pow_right 2).dvd_of_dvd_mul_right hg_dvd_15k2
  have hg_not3 : ¬ 3 ∣ g := fun h3 => not_dvd_three_sum_sq hcop_mk (h3.trans (Nat.gcd_dvd_left _ _))
  have hg1 : g = 1 := by
    rcases dvd_15_cases hg_dvd_15 with h1 | h3 | h5 | h15
    · exact h1
    · exfalso; exact hg_not3 (h3 ▸ dvd_rfl)
    · exfalso
      have h5_1 : 5 ∣ m ^ 2 + k ^ 2 := h5 ▸ Nat.gcd_dvd_left _ _
      have h5_2 : 5 ∣ m ^ 2 + 16 * k ^ 2 := h5 ▸ Nat.gcd_dvd_right _ _
      have h5_Y : 5 ∣ Y := dvd_of_sq_dvd_sq (by
        rw [← hY_fac, sq]; exact mul_dvd_mul h5_1 h5_2)
      have hcop_div : ((m ^ 2 + k ^ 2) / 5).Coprime ((m ^ 2 + 16 * k ^ 2) / 5) := by
        have h := Nat.coprime_div_gcd_div_gcd (show 0 < Nat.gcd (m ^ 2 + k ^ 2) (m ^ 2 + 16 * k ^ 2) by omega)
        change ((m ^ 2 + k ^ 2) / g).Coprime ((m ^ 2 + 16 * k ^ 2) / g) at h
        rwa [h5] at h
      have hmul_div : ((m ^ 2 + k ^ 2) / 5) * ((m ^ 2 + 16 * k ^ 2) / 5) = (Y / 5) ^ 2 :=
        div_mul_div_eq_sq (by decide : 0 < 5) h5_1 h5_2 h5_Y hY_fac
      obtain ⟨_, v, _, hv⟩ := coprime_mul_eq_sq hcop_div hmul_div
      have h5v2 : m ^ 2 + 16 * k ^ 2 = 5 * v ^ 2 := by
        have := Nat.mul_div_cancel' h5_2
        rw [hv] at this
        exact this.symm
      have hm8 : m ^ 2 % 8 = 1 := odd_sq_mod_eight hm_odd
      have hv8 := sq_mod_eight v
      omega
    · exfalso; exact hg_not3 (h15 ▸ (by decide : 3 ∣ 15))
  obtain ⟨u, v, hu_eq, hv_eq⟩ := coprime_mul_eq_sq (Nat.coprime_iff_gcd_eq_one.mpr hg1) hY_fac
  have hu_pos : 0 < u := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have hm2 : 0 < m ^ 2 := pow_pos hm 2
    rw [h0] at hu_eq
    omega
  have hv_pos : 0 < v := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have hm2 : 0 < m ^ 2 := pow_pos hm 2
    rw [h0] at hv_eq
    omega
  have huv_lt : u < v := by
    have hk2 : 0 < k ^ 2 := pow_pos hk 2
    have hsq : u ^ 2 < v ^ 2 := by omega
    exact lt_of_not_ge fun h => by
      have := Nat.pow_le_pow_left h 2
      omega
  have hu_odd : u % 2 = 1 := by
    have hm2 := sq_mod_two m; have hk2 := sq_mod_two k; have hu2 := sq_mod_two u
    omega
  have hv_odd : v % 2 = 1 := by
    have hm2 := sq_mod_two m; have hv2 := sq_mod_two v
    omega
  have hcop_vu : v.Coprime u := by
    refine coprime_of_prime_dvd fun p hp hpv hpu => ?_
    have hp1 : p ∣ 1 := by
      have := Nat.dvd_gcd (hu_eq ▸ hpu.trans (dvd_pow_self u (by decide : 2 ≠ 0)))
        (hv_eq ▸ hpv.trans (dvd_pow_self v (by decide : 2 ≠ 0)))
      rwa [show Nat.gcd (m ^ 2 + k ^ 2) (m ^ 2 + 16 * k ^ 2) = 1 from hg1] at this
    exact hp.ne_one (Nat.dvd_one.mp hp1)
  let k' : ℕ := k / 2
  have hk_eq : k = 2 * k' := by omega
  have hv2_u2 : v ^ 2 = u ^ 2 + 4 * (15 * k' ^ 2) := by
    have h1 : k ^ 2 = 4 * k' ^ 2 := by rw [hk_eq]; ring
    linarith
  obtain ⟨hAB'_mul, hAB'_cop, _, hAB'_diff⟩ :=
    split_diff_sq_odd huv_lt hv_odd hu_odd hcop_vu hv2_u2
  obtain ⟨d₁, d₂, p, q, hd12, hA'_eq, hB'_eq, hpq, hcop_pq⟩ :=
    coprime_mul_eq_sqfree_mul_sq hAB'_cop squarefree_fifteen hAB'_mul
  have hu_diff : d₁ * p ^ 2 + u = d₂ * q ^ 2 := by omega
  have hk'_pos : 0 < k' := by omega
  have hp_pos : 0 < p := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hpq; omega
  have hq_pos : 0 < q := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hpq; omega
  have hmk_pq : m ^ 2 + 4 * p ^ 2 * q ^ 2 = u ^ 2 := by
    rw [← hu_eq, hk_eq, ← hpq]; ring
  have hD_pq : D = 2 * m * p * q := by
    rw [hD_mk, hk_eq, ← hpq]; ring
  have hd_odd : d₁ % 2 = 1 ∧ d₂ % 2 = 1 := by
    have h15 : (d₁ * d₂) % 2 = 1 := by rw [hd12]
    rw [Nat.mul_mod] at h15
    rcases Nat.mod_two_eq_zero_or_one d₁ with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one d₂ with h2 | h2 <;>
    simp [h1, h2] at h15 ⊢
  have hpq_opp : p % 2 ≠ q % 2 := by
    intro heq
    have hp2 := sq_mod_two p
    have hq2 := sq_mod_two q
    have h1 : (d₁ * p ^ 2 + u) % 2 = (d₂ * q ^ 2) % 2 := congrArg (· % 2) hu_diff
    have hL : (d₁ * p ^ 2 + u) % 2 = (p % 2 + 1) % 2 := by
      rw [Nat.add_mod, Nat.mul_mod, hd_odd.1, hp2, hu_odd]
      have : p % 2 < 2 := Nat.mod_lt p (by decide)
      omega
    have hR : (d₂ * q ^ 2) % 2 = q % 2 := by
      rw [Nat.mul_mod, hd_odd.2, hq2]
      have : q % 2 < 2 := Nat.mod_lt q (by decide)
      omega
    omega
  rcases mul_eq_15_cases hd12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact even_case_1_15 hm hp_pos hq_pos hmk_pq hD_pq hpq_opp hcop_pq hu_diff
  · exact even_case_3_5 hm hu_pos hp_pos hq_pos hmk_pq hD_pq hpq_opp hcop_pq hu_diff
  · exact (even_case_5_3 hm hu_pos hmk_pq hpq_opp hcop_pq hu_diff).elim
  · exact even_case_15_1 hm hu_pos hp_pos hq_pos hmk_pq hD_pq hpq_opp hcop_pq hu_diff

private lemma odd_sign_pos {b u v : ℕ}
    (hu_pos : 0 < u) (_hv_pos : 0 < v) (_hb_pos : 0 < b)
    (hu_odd : u % 2 = 1) (hv_odd : v % 2 = 1)
    (hcop_uv : u.Coprime v) (hv3 : v % 3 ≠ 0)
    (hu8 : u ^ 2 % 8 = 1) (hv8 : v ^ 2 % 8 = 1)
    (hbZ : 64 * (b : ℤ) ^ 2 = ((v : ℤ) ^ 2 - (u : ℤ) ^ 2) * ((v : ℤ) ^ 2 - 81 * (u : ℤ) ^ 2))
    (hgt9 : 9 * u < v) :
    False := by
  have h1 : u ^ 2 ≤ v ^ 2 := Nat.pow_le_pow_left (by omega : u ≤ v) 2
  have h81 : 81 * u ^ 2 ≤ v ^ 2 := by
    have hsq : (9 * u) ^ 2 ≤ v ^ 2 := Nat.pow_le_pow_left (by omega : 9 * u ≤ v) 2
    calc 81 * u ^ 2 = (9 * u) ^ 2 := by ring
      _ ≤ v ^ 2 := hsq
  let A := (v ^ 2 - u ^ 2) / 8
  let B := (v ^ 2 - 81 * u ^ 2) / 8
  have h8A : 8 * A = v ^ 2 - u ^ 2 := by omega
  have h8B : 8 * B = v ^ 2 - 81 * u ^ 2 := by omega
  have hAB_eq : A * B = b ^ 2 := by
    have h64 : (v ^ 2 - u ^ 2) * (v ^ 2 - 81 * u ^ 2) = 64 * b ^ 2 := by
      zify [h1, h81]; linear_combination -hbZ
    have : 64 * (A * B) = 64 * b ^ 2 := by
      calc 64 * (A * B) = (8 * A) * (8 * B) := by ring
        _ = (v ^ 2 - u ^ 2) * (v ^ 2 - 81 * u ^ 2) := by rw [h8A, h8B]
        _ = 64 * b ^ 2 := h64
    linarith
  have hAB_diff : A = B + 10 * u ^ 2 := by omega
  let d := Nat.gcd A B
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left B (by omega)
  have hd_dvd_10u2 : d ∣ 10 * u ^ 2 := by
    have : 10 * u ^ 2 = A - B := by omega
    exact this ▸ Nat.dvd_sub (Nat.gcd_dvd_left A B) (Nat.gcd_dvd_right A B)
  have hd_cop_u : d.Coprime u := by
    refine coprime_of_prime_dvd fun p hp hpd hpu => ?_
    have hpv : p ∣ v := hp.dvd_of_dvd_pow (by
      have hA : p ∣ v ^ 2 - u ^ 2 := h8A ▸ dvd_mul_of_dvd_right (hpd.trans (Nat.gcd_dvd_left A B)) 8
      have : v ^ 2 = (v ^ 2 - u ^ 2) + u ^ 2 := by omega
      exact this.symm ▸ dvd_add hA (hpu.trans (dvd_pow_self u (by decide : 2 ≠ 0))))
    have hp1 : p ∣ 1 := by
      have := Nat.dvd_gcd hpu hpv
      rwa [hcop_uv.gcd_eq_one] at this
    exact hp.ne_one (Nat.dvd_one.mp hp1)
  have hd_dvd_10 : d ∣ 10 := (hd_cop_u.pow_right 2).dvd_of_dvd_mul_right hd_dvd_10u2
  have hd_dvd_b : d ∣ b := dvd_of_sq_dvd_sq (by
    rw [← hAB_eq, sq]; exact mul_dvd_mul (Nat.gcd_dvd_left A B) (Nat.gcd_dvd_right A B))
  have hAB_div : (A / d) * (B / d) = (b / d) ^ 2 :=
    div_mul_div_eq_sq hd_pos (Nat.gcd_dvd_left A B) (Nat.gcd_dvd_right A B) hd_dvd_b hAB_eq
  obtain ⟨r, s, hr_eq, hs_eq⟩ := coprime_mul_eq_sq (Nat.coprime_div_gcd_div_gcd hd_pos) hAB_div
  have hA_dr : A = d * r ^ 2 := by
    have := Nat.mul_div_cancel' (Nat.gcd_dvd_left A B)
    rw [hr_eq] at this; exact this.symm
  have hB_ds : B = d * s ^ 2 := by
    have := Nat.mul_div_cancel' (Nat.gcd_dvd_right A B)
    rw [hs_eq] at this; exact this.symm
  have h10u : d * s ^ 2 + 10 * u ^ 2 = d * r ^ 2 := by omega
  have hd_2_10 : d = 2 ∨ d = 10 := by
    rcases dvd_10_cases hd_dvd_10 with h | h | h | h
    · exfalso; rw [h] at h10u
      have hr4 := sq_mod_four r; have hs4 := sq_mod_four s
      have hu4 : u ^ 2 % 4 = 1 := by omega
      omega
    · exact Or.inl h
    · exfalso; rw [h] at h10u
      have hr4 := sq_mod_four r; have hs4 := sq_mod_four s
      have hu4 : u ^ 2 % 4 = 1 := by omega
      omega
    · exact Or.inr h
  rcases hd_2_10 with hd2 | hd10
  · -- d = 2, sign +1: kills mod 8
    rw [hd2] at hA_dr hB_ds h10u
    have hv2_u2 : v ^ 2 = u ^ 2 + 4 * (2 * r) ^ 2 := by
      have : v ^ 2 = u ^ 2 + 16 * r ^ 2 := by omega
      rw [this]; ring
    have huv_lt : u < v := by omega
    obtain ⟨hM_mul, hM_cop, hM_sum, hM_diff⟩ :=
      split_diff_sq_odd huv_lt hv_odd hu_odd hcop_uv.symm hv2_u2
    obtain ⟨α, β, hα_eq, hβ_eq⟩ := coprime_mul_eq_sq hM_cop hM_mul
    have hαβ : α * β = 2 * r :=
      eq_of_sq_eq_sq (by rw [mul_pow, ← hα_eq, ← hβ_eq, hM_mul])
    have hcop_αβ : α.Coprime β := by
      refine coprime_of_prime_dvd fun l hl h1l h2l => ?_
      have hl1 : l ∣ 1 := by
        have := Nat.dvd_gcd (hα_eq ▸ h1l.trans (dvd_pow_self α (by decide : 2 ≠ 0)))
          (hβ_eq ▸ h2l.trans (dvd_pow_self β (by decide : 2 ≠ 0)))
        rwa [hM_cop.gcd_eq_one] at this
      exact hl.ne_one (Nat.dvd_one.mp hl1)
    have hpq_ex : ∃ p q : ℕ, p % 2 = 1 ∧ p.Coprime q ∧ v = p ^ 2 + 4 * q ^ 2 ∧
        (u : ℤ) ^ 2 = ((p : ℤ) ^ 2 - 4 * (q : ℤ) ^ 2) ^ 2 := by
      rcases Nat.prime_two.dvd_mul.mp (⟨r, hαβ⟩ : 2 ∣ α * β) with ⟨q, hq⟩ | ⟨q, hq⟩
      · have hβ_odd : β % 2 = 1 := by
          by_contra h
          have h21 : 2 ∣ 1 := by
            have := Nat.dvd_gcd ⟨q, hq⟩ (Nat.dvd_of_mod_eq_zero (by omega : β % 2 = 0))
            rwa [hcop_αβ.gcd_eq_one] at this
          omega
        have hcop_βq : β.Coprime q := by
          refine coprime_of_prime_dvd fun l hl h1l h2l => ?_
          have hl1 : l ∣ 1 := by
            have := Nat.dvd_gcd (hq ▸ dvd_mul_of_dvd_right h2l 2) h1l
            rwa [hcop_αβ.gcd_eq_one] at this
          exact hl.ne_one (Nat.dvd_one.mp hl1)
        refine ⟨β, q, hβ_odd, hcop_βq, by rw [← hM_sum, hα_eq, hβ_eq, hq]; ring, ?_⟩
        have huZ : (u : ℤ) = (β : ℤ) ^ 2 - 4 * (q : ℤ) ^ 2 := by
          have h1 : 4 * q ^ 2 + u = β ^ 2 := by rw [← hβ_eq, hM_diff, hα_eq, hq]; ring
          have h2 : 4 * (q : ℤ) ^ 2 + (u : ℤ) = (β : ℤ) ^ 2 := by exact_mod_cast h1
          linarith
        rw [huZ]
      · have hα_odd : α % 2 = 1 := by
          by_contra h
          have h21 : 2 ∣ 1 := by
            have := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega : α % 2 = 0)) ⟨q, hq⟩
            rwa [hcop_αβ.gcd_eq_one] at this
          omega
        have hcop_αq : α.Coprime q := by
          refine coprime_of_prime_dvd fun l hl h1l h2l => ?_
          have hl1 : l ∣ 1 := by
            have := Nat.dvd_gcd h1l (hq ▸ dvd_mul_of_dvd_right h2l 2)
            rwa [hcop_αβ.gcd_eq_one] at this
          exact hl.ne_one (Nat.dvd_one.mp hl1)
        refine ⟨α, q, hα_odd, hcop_αq, by rw [← hM_sum, hα_eq, hβ_eq, hq]; ring, ?_⟩
        have huZ : (u : ℤ) = 4 * (q : ℤ) ^ 2 - (α : ℤ) ^ 2 := by
          have h1 : α ^ 2 + u = 4 * q ^ 2 := by rw [← hα_eq, ← hM_diff, hβ_eq, hq]; ring
          have h2 : (α : ℤ) ^ 2 + (u : ℤ) = 4 * (q : ℤ) ^ 2 := by exact_mod_cast h1
          linarith
        rw [huZ]; ring
    obtain ⟨p, q, hp_odd, hcop_pq, hv_pq, hu_pqZ⟩ := hpq_ex
    have h16sN : 16 * s ^ 2 + 81 * u ^ 2 = v ^ 2 := by omega
    have h16sZ : 16 * (s : ℤ) ^ 2 + 81 * (u : ℤ) ^ 2 = (v : ℤ) ^ 2 := by exact_mod_cast h16sN
    have hvZ : (v : ℤ) = (p : ℤ) ^ 2 + 4 * (q : ℤ) ^ 2 := by exact_mod_cast hv_pq
    have hsZ : (s : ℤ) ^ 2 = (5 * (q : ℤ) ^ 2 - (p : ℤ) ^ 2) * (5 * (p : ℤ) ^ 2 - 16 * (q : ℤ) ^ 2) := by
      have h16 : 16 * (s : ℤ) ^ 2 =
          16 * ((5 * (q : ℤ) ^ 2 - (p : ℤ) ^ 2) * (5 * (p : ℤ) ^ 2 - 16 * (q : ℤ) ^ 2)) := by
        rw [hvZ, hu_pqZ] at h16sZ
        linear_combination h16sZ
      linarith
    have hB_pos : 0 < B := by
      have : 81 * u ^ 2 < v ^ 2 := by simpa using mul_sq_lt_sq (c := 9) hgt9
      omega
    have hs_pos : 0 < s := pos_of_sq_pos (by omega)
    have hpos1 : p ^ 2 < 5 * q ^ 2 ∧ 16 * q ^ 2 < 5 * p ^ 2 := by
      have hlt1 : p ^ 2 < 5 * q ^ 2 := by
        by_contra hge
        have hA : 5 * (q : ℤ) ^ 2 - (p : ℤ) ^ 2 ≤ 0 := by
          have hleN : 5 * q ^ 2 ≤ p ^ 2 := by omega
          have hleZ : 5 * (q : ℤ) ^ 2 ≤ (p : ℤ) ^ 2 := by exact_mod_cast hleN
          linarith
        have hB' : 0 ≤ 5 * (p : ℤ) ^ 2 - 16 * (q : ℤ) ^ 2 := by
          have hq0 : (0 : ℤ) ≤ (q : ℤ) ^ 2 := sq_nonneg (q : ℤ)
          linarith
        have hprod := mul_nonpos_of_nonpos_of_nonneg hA hB'
        have hspos : (0 : ℤ) < (s : ℤ) ^ 2 := by exact_mod_cast pow_pos hs_pos 2
        linarith
      have hlt2 : 16 * q ^ 2 < 5 * p ^ 2 := by
        by_contra hge
        have hB' : 5 * (p : ℤ) ^ 2 - 16 * (q : ℤ) ^ 2 ≤ 0 := by
          have : 5 * p ^ 2 ≤ 16 * q ^ 2 := by omega
          have : (5 * (p : ℤ) ^ 2 ≤ 16 * (q : ℤ) ^ 2) := by exact_mod_cast this
          linarith
        have hA : 0 ≤ 5 * (q : ℤ) ^ 2 - (p : ℤ) ^ 2 := by
          have hq0 : (0 : ℤ) ≤ (q : ℤ) ^ 2 := sq_nonneg (q : ℤ)
          linarith
        have hprod := mul_nonpos_of_nonneg_of_nonpos hA hB'
        have hspos : (0 : ℤ) < (s : ℤ) ^ 2 := by exact_mod_cast pow_pos hs_pos 2
        linarith
      exact ⟨hlt1, hlt2⟩
    have hmulN : (5 * q ^ 2 - p ^ 2) * (5 * p ^ 2 - 16 * q ^ 2) = s ^ 2 := by
      zify [hpos1.1.le, hpos1.2.le]; linear_combination -hsZ
    have hcop_f : (5 * q ^ 2 - p ^ 2).Coprime (5 * p ^ 2 - 16 * q ^ 2) := by
      refine coprime_of_prime_dvd fun l hl h1l h2l => ?_
      have hl9q : l ∣ 9 * q ^ 2 := by
        have : 9 * q ^ 2 = 5 * (5 * q ^ 2 - p ^ 2) + (5 * p ^ 2 - 16 * q ^ 2) := by omega
        exact this ▸ dvd_add (dvd_mul_of_dvd_right h1l 5) h2l
      have hl9p : l ∣ 9 * p ^ 2 := by
        have : 9 * p ^ 2 = 16 * (5 * q ^ 2 - p ^ 2) + 5 * (5 * p ^ 2 - 16 * q ^ 2) := by omega
        exact this ▸ dvd_add (dvd_mul_of_dvd_right h1l 16) (dvd_mul_of_dvd_right h2l 5)
      have hl3 : l = 3 := by
        by_contra hne3
        have hcop9 : l.Coprime 9 := by
          simpa [show (3 : ℕ) ^ 2 = 9 by decide] using
            ((Nat.coprime_primes hl (by decide : Nat.Prime 3)).mpr hne3).pow_right 2
        have hlp : l ∣ p := hl.dvd_of_dvd_pow (hcop9.dvd_of_dvd_mul_left hl9p)
        have hlq : l ∣ q := hl.dvd_of_dvd_pow (hcop9.dvd_of_dvd_mul_left hl9q)
        have hl1 : l ∣ 1 := by
          have := Nat.dvd_gcd hlp hlq
          rwa [hcop_pq.gcd_eq_one] at this
        exact hl.ne_one (Nat.dvd_one.mp hl1)
      subst hl3
      have h3_sum : 3 ∣ p ^ 2 + q ^ 2 := by
        have hmod := Nat.mod_eq_zero_of_dvd h1l
        have hp3 := sq_mod_three p; have hq3 := sq_mod_three q
        exact Nat.dvd_of_mod_eq_zero (by omega)
      exact not_dvd_three_sum_sq hcop_pq h3_sum
    obtain ⟨_, w, _, hw_eq⟩ := coprime_mul_eq_sq hcop_f hmulN
    have h5p : w ^ 2 + 16 * q ^ 2 = 5 * p ^ 2 := by have := hpos1.2; omega
    have hp8 := odd_sq_mod_eight hp_odd
    have hw8 := sq_mod_eight w
    omega
  · -- d = 10, sign +1: kills mod 3
    rw [hd10] at hA_dr hB_ds h10u
    have h3eq : v ^ 2 + s ^ 2 = 81 * r ^ 2 := by omega
    have hv3' := sq_mod_three_of_not_dvd hv3
    have hs3 := sq_mod_three s
    omega

private lemma odd_neg_even_q {D u v s p q q₁ : ℕ}
    (hv_pos : 0 < v) (hp_pos : 0 < p) (hq_pos : 0 < q)
    (hcop_pq : p.Coprime q) (huv_D : u * v = D)
    (hu_pq : u = p ^ 2 + 5 * q ^ 2)
    (h4s : 4 * s ^ 2 = (4 * p ^ 2 + 25 * q ^ 2) * (p ^ 2 + 4 * q ^ 2))
    (hq₁ : q = 2 * q₁) :
    ∃ D' < D, Sol D' := by
  have hcop_pq1 : p.Coprime q₁ := by
    refine coprime_of_prime_dvd fun l hl h1l h2l => ?_
    have hl1 : l ∣ 1 := by
      have := Nat.dvd_gcd h1l (hq₁ ▸ dvd_mul_of_dvd_right h2l 2)
      rwa [hcop_pq.gcd_eq_one] at this
    exact hl.ne_one (Nat.dvd_one.mp hl1)
  have hs_fac : (p ^ 2 + 25 * q₁ ^ 2) * (p ^ 2 + 16 * q₁ ^ 2) = s ^ 2 := by
    have h4 : 4 * ((p ^ 2 + 25 * q₁ ^ 2) * (p ^ 2 + 16 * q₁ ^ 2)) = 4 * s ^ 2 := by
      rw [h4s, hq₁]; ring
    linarith
  have hcop_f : (p ^ 2 + 25 * q₁ ^ 2).Coprime (p ^ 2 + 16 * q₁ ^ 2) := by
    refine coprime_of_prime_dvd fun l hl h1l h2l => ?_
    have hl9q : l ∣ 9 * q₁ ^ 2 := by
      have : 9 * q₁ ^ 2 = (p ^ 2 + 25 * q₁ ^ 2) - (p ^ 2 + 16 * q₁ ^ 2) := by omega
      exact this ▸ Nat.dvd_sub h1l h2l
    have hl9p : l ∣ 9 * p ^ 2 := by
      have : 9 * p ^ 2 = 25 * (p ^ 2 + 16 * q₁ ^ 2) - 16 * (p ^ 2 + 25 * q₁ ^ 2) := by omega
      exact this ▸ Nat.dvd_sub (dvd_mul_of_dvd_right h2l 25) (dvd_mul_of_dvd_right h1l 16)
    have hl3 : l = 3 := by
      by_contra hne3
      have hcop9 : l.Coprime 9 := by
        simpa [show (3 : ℕ) ^ 2 = 9 by decide] using
          ((Nat.coprime_primes hl (by decide : Nat.Prime 3)).mpr hne3).pow_right 2
      have hlp : l ∣ p := hl.dvd_of_dvd_pow (hcop9.dvd_of_dvd_mul_left hl9p)
      have hlq : l ∣ q₁ := hl.dvd_of_dvd_pow (hcop9.dvd_of_dvd_mul_left hl9q)
      have hl1 : l ∣ 1 := by
        have := Nat.dvd_gcd hlp hlq
        rwa [hcop_pq1.gcd_eq_one] at this
      exact hl.ne_one (Nat.dvd_one.mp hl1)
    subst hl3
    have h3_sum : 3 ∣ p ^ 2 + q₁ ^ 2 := by
      have hmod := Nat.mod_eq_zero_of_dvd h2l
      exact Nat.dvd_of_mod_eq_zero (by omega)
    exact not_dvd_three_sum_sq hcop_pq1 h3_sum
  obtain ⟨z, w, hz_eq, hw_eq⟩ := coprime_mul_eq_sq hcop_f hs_fac
  have hq1_pos : 0 < q₁ := by omega
  have hw_pos : 0 < w := pos_of_sq_pos (by have : 0 < p ^ 2 := pow_pos hp_pos 2; omega)
  have hz_pos : 0 < z := pos_of_sq_pos (by have : 0 < p ^ 2 := pow_pos hp_pos 2; omega)
  have hcop_wq1 : w.Coprime q₁ := by
    refine coprime_of_prime_dvd fun l hl h1l h2l => ?_
    have hlp : l ∣ p := hl.dvd_of_dvd_pow (by
      have : p ^ 2 = w ^ 2 - 16 * q₁ ^ 2 := by omega
      exact this.symm ▸ Nat.dvd_sub (h1l.trans (dvd_pow_self w (by decide : 2 ≠ 0)))
        (dvd_mul_of_dvd_right (h2l.trans (dvd_pow_self q₁ (by decide : 2 ≠ 0))) 16))
    have hl1 : l ∣ 1 := by
      have := Nat.dvd_gcd hlp h2l
      rwa [hcop_pq1.gcd_eq_one] at this
    exact hl.ne_one (Nat.dvd_one.mp hl1)
  have hq1_lt_D : q₁ < D := by
    have hqu : q < u := by
      have : q ≤ q ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) q
      omega
    have huD : u ≤ D := huv_D ▸ Nat.le_mul_of_pos_right u hv_pos
    omega
  exact ⟨q₁, hq1_lt_D, w, z, p, hw_pos, hz_pos, hp_pos, hq1_pos, hcop_wq1,
    by linarith, hw_eq.symm⟩

private lemma odd_sign_neg {D b u v : ℕ}
    (_hu_pos : 0 < u) (hv_pos : 0 < v) (hb_pos : 0 < b)
    (hu_odd : u % 2 = 1) (hv_odd : v % 2 = 1)
    (hcop_uv : u.Coprime v) (hv3 : v % 3 ≠ 0)
    (hu8 : u ^ 2 % 8 = 1) (hv8 : v ^ 2 % 8 = 1)
    (huv_D : u * v = D)
    (hbZ : 64 * (b : ℤ) ^ 2 = ((v : ℤ) ^ 2 - (u : ℤ) ^ 2) * ((v : ℤ) ^ 2 - 81 * (u : ℤ) ^ 2))
    (hle9 : v ≤ 9 * u) :
    ∃ D' < D, Sol D' := by
  have hlt_vu : v < u := by
    by_contra hge
    have hgeZ : (u : ℤ) ≤ (v : ℤ) := by omega
    have hleZ : (v : ℤ) ≤ 9 * (u : ℤ) := by omega
    have huZ : (0 : ℤ) ≤ u := Nat.cast_nonneg u
    have hvZ : (0 : ℤ) ≤ v := Nat.cast_nonneg v
    have h1 : 0 ≤ (v : ℤ) ^ 2 - (u : ℤ) ^ 2 := int_sub_sq_nonneg (by omega : u ≤ v)
    have h2 : (v : ℤ) ^ 2 - 81 * (u : ℤ) ^ 2 ≤ 0 := by
      have hN : v ^ 2 ≤ 81 * u ^ 2 := by simpa using sq_le_mul_sq (c := 9) hle9
      have hZ : (v : ℤ) ^ 2 ≤ 81 * (u : ℤ) ^ 2 := by exact_mod_cast hN
      linarith
    have hprod := mul_nonpos_of_nonneg_of_nonpos h1 h2
    have hbpos : (0 : ℤ) < 64 * (b : ℤ) ^ 2 := by
      exact_mod_cast mul_pos (by decide : 0 < 64) (pow_pos hb_pos 2)
    linarith
  have h1 : v ^ 2 ≤ u ^ 2 := sq_le_sq_of_le (by omega)
  have h81 : v ^ 2 ≤ 81 * u ^ 2 := by simpa using sq_le_mul_sq (c := 9) (by omega : v ≤ 9 * u)
  let A := (u ^ 2 - v ^ 2) / 8
  let B := (81 * u ^ 2 - v ^ 2) / 8
  have h8A : 8 * A = u ^ 2 - v ^ 2 := by omega
  have h8B : 8 * B = 81 * u ^ 2 - v ^ 2 := by omega
  have hAB_eq : A * B = b ^ 2 := by
    have h64 : (u ^ 2 - v ^ 2) * (81 * u ^ 2 - v ^ 2) = 64 * b ^ 2 := by
      zify [h1, h81]; linear_combination -hbZ
    have : 64 * (A * B) = 64 * b ^ 2 := by
      calc 64 * (A * B) = (8 * A) * (8 * B) := by ring
        _ = (u ^ 2 - v ^ 2) * (81 * u ^ 2 - v ^ 2) := by rw [h8A, h8B]
        _ = 64 * b ^ 2 := h64
    linarith
  have hAB_diff : B = A + 10 * u ^ 2 := by omega
  let d := Nat.gcd A B
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right A (by omega)
  have hd_dvd_10u2 : d ∣ 10 * u ^ 2 := by
    have : 10 * u ^ 2 = B - A := by omega
    exact this ▸ Nat.dvd_sub (Nat.gcd_dvd_right A B) (Nat.gcd_dvd_left A B)
  have hd_cop_u : d.Coprime u := by
    refine coprime_of_prime_dvd fun p hp hpd hpu => ?_
    have hpv : p ∣ v := hp.dvd_of_dvd_pow (by
      have hA : p ∣ u ^ 2 - v ^ 2 := h8A ▸ dvd_mul_of_dvd_right (hpd.trans (Nat.gcd_dvd_left A B)) 8
      have : v ^ 2 = u ^ 2 - (u ^ 2 - v ^ 2) := by omega
      exact this.symm ▸ Nat.dvd_sub (hpu.trans (dvd_pow_self u (by decide : 2 ≠ 0))) hA)
    have hp1 : p ∣ 1 := by
      have := Nat.dvd_gcd hpu hpv
      rwa [hcop_uv.gcd_eq_one] at this
    exact hp.ne_one (Nat.dvd_one.mp hp1)
  have hd_dvd_10 : d ∣ 10 := (hd_cop_u.pow_right 2).dvd_of_dvd_mul_right hd_dvd_10u2
  have hd_dvd_b : d ∣ b := dvd_of_sq_dvd_sq (by
    rw [← hAB_eq, sq]; exact mul_dvd_mul (Nat.gcd_dvd_left A B) (Nat.gcd_dvd_right A B))
  have hAB_div : (A / d) * (B / d) = (b / d) ^ 2 :=
    div_mul_div_eq_sq hd_pos (Nat.gcd_dvd_left A B) (Nat.gcd_dvd_right A B) hd_dvd_b hAB_eq
  obtain ⟨r, s, hr_eq, hs_eq⟩ := coprime_mul_eq_sq (Nat.coprime_div_gcd_div_gcd hd_pos) hAB_div
  have hA_dr : A = d * r ^ 2 := by
    have := Nat.mul_div_cancel' (Nat.gcd_dvd_left A B)
    rw [hr_eq] at this; exact this.symm
  have hB_ds : B = d * s ^ 2 := by
    have := Nat.mul_div_cancel' (Nat.gcd_dvd_right A B)
    rw [hs_eq] at this; exact this.symm
  have h10u : d * r ^ 2 + 10 * u ^ 2 = d * s ^ 2 := by omega
  have hd_2_10 : d = 2 ∨ d = 10 := by
    rcases dvd_10_cases hd_dvd_10 with h | h | h | h
    · exfalso; rw [h] at h10u
      have hr4 := sq_mod_four r; have hs4 := sq_mod_four s
      have hu4 : u ^ 2 % 4 = 1 := by omega
      omega
    · exact Or.inl h
    · exfalso; rw [h] at h10u
      have hr4 := sq_mod_four r; have hs4 := sq_mod_four s
      have hu4 : u ^ 2 % 4 = 1 := by omega
      omega
    · exact Or.inr h
  rcases hd_2_10 with hd2 | hd10
  · -- d = 2, sign -1: kills mod 3
    exfalso
    rw [hd2] at hA_dr hB_ds h10u
    have h3eq : 5 * v ^ 2 + 81 * r ^ 2 = s ^ 2 := by omega
    have hv3' := sq_mod_three_of_not_dvd hv3
    have hs3 := sq_mod_three s
    omega
  · -- d = 10, sign -1: strict descent
    rw [hd10] at hA_dr hB_ds h10u
    have hs_eq' : s ^ 2 = r ^ 2 + u ^ 2 := by omega
    have hu2_v2 : u ^ 2 = v ^ 2 + 4 * (5 * (2 * r) ^ 2) := by
      have : u ^ 2 = v ^ 2 + 80 * r ^ 2 := by omega
      rw [this]; ring
    have hA_pos : 0 < A := by
      have : v ^ 2 < u ^ 2 := sq_lt_sq_of_lt hlt_vu
      omega
    have hr_pos : 0 < r := pos_of_sq_pos (by omega)
    obtain ⟨hM_mul, hM_cop, hM_sum, _⟩ :=
      split_diff_sq_odd hlt_vu hu_odd hv_odd hcop_uv hu2_v2
    obtain ⟨d₁, d₂, p', q', hd12, hM1, hM2, hpq', hcop_pq'⟩ :=
      coprime_mul_eq_sqfree_mul_sq hM_cop squarefree_five hM_mul
    have hpq_ex : ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ p.Coprime q ∧ p * q = 2 * r ∧
        u = p ^ 2 + 5 * q ^ 2 := by
      have hcop_base : p'.Coprime q' := by
        refine coprime_of_prime_dvd fun l hl h1l h2l => ?_
        have hl1 : l ∣ 1 := by
          have := Nat.dvd_gcd (dvd_mul_of_dvd_right h1l d₁) (dvd_mul_of_dvd_right h2l d₂)
          rwa [hcop_pq'.gcd_eq_one] at this
        exact hl.ne_one (Nat.dvd_one.mp hl1)
      have hp'_pos : 0 < p' := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hpq'; omega
      have hq'_pos : 0 < q' := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hpq'; omega
      rcases mul_eq_5_cases hd12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨p', q', hp'_pos, hq'_pos, hcop_base, hpq', by rw [← hM_sum, hM1, hM2]; ring⟩
      · exact ⟨q', p', hq'_pos, hp'_pos, hcop_base.symm, by rw [mul_comm]; exact hpq',
          by rw [← hM_sum, hM1, hM2]; ring⟩
    obtain ⟨p, q, hp_pos, hq_pos, hcop_pq, hpq_2r, hu_pq⟩ := hpq_ex
    have h4s : 4 * s ^ 2 = (4 * p ^ 2 + 25 * q ^ 2) * (p ^ 2 + 4 * q ^ 2) := by
      have h1 : 4 * s ^ 2 = 4 * u ^ 2 + (2 * r) ^ 2 := by rw [hs_eq']; ring
      rw [h1, hu_pq, ← hpq_2r]; ring
    rcases Nat.prime_two.dvd_mul.mp (⟨r, hpq_2r⟩ : 2 ∣ p * q) with ⟨p₁, hp₁⟩ | ⟨q₁, hq₁⟩
    · -- 2 ∣ p
      have hq_odd : q % 2 = 1 := by
        by_contra h
        have h21 : 2 ∣ 1 := by
          have := Nat.dvd_gcd ⟨p₁, hp₁⟩ (Nat.dvd_of_mod_eq_zero (by omega : q % 2 = 0))
          rwa [hcop_pq.gcd_eq_one] at this
        omega
      have hcop_p1q : p₁.Coprime q := by
        refine coprime_of_prime_dvd fun l hl h1l h2l => ?_
        have hl1 : l ∣ 1 := by
          have := Nat.dvd_gcd (hp₁ ▸ dvd_mul_of_dvd_right h1l 2) h2l
          rwa [hcop_pq.gcd_eq_one] at this
        exact hl.ne_one (Nat.dvd_one.mp hl1)
      have hs_fac : (16 * p₁ ^ 2 + 25 * q ^ 2) * (p₁ ^ 2 + q ^ 2) = s ^ 2 := by
        have h4 : 4 * ((16 * p₁ ^ 2 + 25 * q ^ 2) * (p₁ ^ 2 + q ^ 2)) = 4 * s ^ 2 := by
          rw [h4s, hp₁]; ring
        linarith
      have hcop_f : (16 * p₁ ^ 2 + 25 * q ^ 2).Coprime (p₁ ^ 2 + q ^ 2) := by
        refine coprime_of_prime_dvd fun l hl h1l h2l => ?_
        have hl9q : l ∣ 9 * q ^ 2 := by
          have : 9 * q ^ 2 = (16 * p₁ ^ 2 + 25 * q ^ 2) - 16 * (p₁ ^ 2 + q ^ 2) := by omega
          exact this ▸ Nat.dvd_sub h1l (dvd_mul_of_dvd_right h2l 16)
        have hl9p : l ∣ 9 * p₁ ^ 2 := by
          have : 9 * p₁ ^ 2 = 25 * (p₁ ^ 2 + q ^ 2) - (16 * p₁ ^ 2 + 25 * q ^ 2) := by omega
          exact this ▸ Nat.dvd_sub (dvd_mul_of_dvd_right h2l 25) h1l
        have hl3 : l = 3 := by
          by_contra hne3
          have hcop9 : l.Coprime 9 := by
            simpa [show (3 : ℕ) ^ 2 = 9 by decide] using
              ((Nat.coprime_primes hl (by decide : Nat.Prime 3)).mpr hne3).pow_right 2
          have hlp : l ∣ p₁ := hl.dvd_of_dvd_pow (hcop9.dvd_of_dvd_mul_left hl9p)
          have hlq : l ∣ q := hl.dvd_of_dvd_pow (hcop9.dvd_of_dvd_mul_left hl9q)
          have hl1 : l ∣ 1 := by
            have := Nat.dvd_gcd hlp hlq
            rwa [hcop_p1q.gcd_eq_one] at this
          exact hl.ne_one (Nat.dvd_one.mp hl1)
        subst hl3
        exact not_dvd_three_sum_sq hcop_p1q h2l
      obtain ⟨z, w, hz_eq, hw_eq⟩ := coprime_mul_eq_sq hcop_f hs_fac
      have hp1_pos : 0 < p₁ := by omega
      have hw_pos : 0 < w := pos_of_sq_pos (by have : 0 < q ^ 2 := pow_pos hq_pos 2; omega)
      have hz_pos : 0 < z := pos_of_sq_pos (by have : 0 < q ^ 2 := pow_pos hq_pos 2; omega)
      have hcop_4wq : (4 * w).Coprime q := by
        refine coprime_of_prime_dvd fun l hl h1l h2l => ?_
        have hl2 : l ≠ 2 := by
          intro h2'; subst h2'
          have := Nat.mod_eq_zero_of_dvd h2l
          omega
        have hlw : l ∣ w := by
          have hcop4 : l.Coprime 4 := by
            simpa [show (2 : ℕ) ^ 2 = 4 by decide] using
              ((Nat.coprime_primes hl Nat.prime_two).mpr hl2).pow_right 2
          exact hcop4.dvd_of_dvd_mul_left h1l
        have hlp : l ∣ p₁ := hl.dvd_of_dvd_pow (by
          have : p₁ ^ 2 = w ^ 2 - q ^ 2 := by omega
          exact this.symm ▸ Nat.dvd_sub (hlw.trans (dvd_pow_self w (by decide : 2 ≠ 0)))
            (h2l.trans (dvd_pow_self q (by decide : 2 ≠ 0))))
        have hl1 : l ∣ 1 := by
          have := Nat.dvd_gcd hlp h2l
          rwa [hcop_p1q.gcd_eq_one] at this
        exact hl.ne_one (Nat.dvd_one.mp hl1)
      have hq_lt_D : q < D := by
        have hqu : q < u := by
          have : q ≤ q ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) q
          omega
        have huD : u ≤ D := huv_D ▸ Nat.le_mul_of_pos_right u hv_pos
        omega
      refine ⟨q, hq_lt_D, 4 * w, z, 4 * p₁, by omega, hz_pos, by omega, hq_pos, hcop_4wq, ?_, ?_⟩
      · calc (4 * w) ^ 2 + 9 * q ^ 2 = 16 * w ^ 2 + 9 * q ^ 2 := by ring
          _ = z ^ 2 := by linarith
      · calc (4 * w) ^ 2 = 16 * w ^ 2 := by ring
          _ = 16 * p₁ ^ 2 + 16 * q ^ 2 := by linarith
          _ = (4 * p₁) ^ 2 + 16 * q ^ 2 := by ring
    · -- 2 ∣ q
      exact odd_neg_even_q hv_pos hp_pos hq_pos hcop_pq huv_D hu_pq h4s hq₁

private lemma descent_odd_D {D : ℕ} (hD_odd : D % 2 = 1) (hSol : Sol D) :
    ∃ D' : ℕ, D' < D ∧ Sol D' := by
  obtain ⟨X, Y, Z, hX, _, hZ, hD, hcop_XD, hEq1, hEq2⟩ := hSol
  have hX_even : X % 2 = 0 := by
    by_contra h
    have hX4 : X ^ 2 % 4 = 1 := by have := odd_sq_mod_eight (by omega : X % 2 = 1); omega
    have hD4 : D ^ 2 % 4 = 1 := by have := odd_sq_mod_eight hD_odd; omega
    have hY4 := sq_mod_four Y
    omega
  have hZ_even : Z % 2 = 0 := by
    have hX2 := sq_mod_two X; have hZ2 := sq_mod_two Z
    omega
  let X₁ : ℕ := X / 2
  let Z₁ : ℕ := Z / 2
  have hX_2 : X = 2 * X₁ := by omega
  have hZ_2 : Z = 2 * Z₁ := by omega
  have hX1Z1 : X₁ ^ 2 = Z₁ ^ 2 + 4 * D ^ 2 := by
    rw [hX_2, hZ_2] at hEq2; ring_nf at hEq2; linarith
  have hX₁_even : X₁ % 2 = 0 := by
    by_contra h
    have hX1o : X₁ % 2 = 1 := by omega
    have hZ1o : Z₁ % 2 = 1 := by
      have h1 := sq_mod_two X₁; have h2 := sq_mod_two Z₁; omega
    have hx8 := odd_sq_mod_eight hX1o
    have hz8 := odd_sq_mod_eight hZ1o
    have hd8 := odd_sq_mod_eight hD_odd
    omega
  have hZ₁_even : Z₁ % 2 = 0 := by
    have h1 := sq_mod_two X₁; have h2 := sq_mod_two Z₁; omega
  let a : ℕ := X₁ / 2
  let b : ℕ := Z₁ / 2
  have hX_4 : X = 4 * a := by omega
  have hZ_4 : Z = 4 * b := by omega
  have ha_pos : 0 < a := by omega
  have hb_pos : 0 < b := by omega
  have ha_eq : a ^ 2 = b ^ 2 + D ^ 2 := by
    rw [show X₁ = 2 * a by omega, show Z₁ = 2 * b by omega] at hX1Z1; ring_nf at hX1Z1; linarith
  have hY_eq : 16 * a ^ 2 + 9 * D ^ 2 = Y ^ 2 := by
    rw [hX_4] at hEq1; ring_nf at hEq1; linarith
  have hcop_aD : a.Coprime D := by
    refine coprime_of_prime_dvd fun p hp hpa hpD => ?_
    have hp1 : p ∣ 1 := by
      have := Nat.dvd_gcd (hX_4 ▸ dvd_mul_of_dvd_right hpa 4) hpD
      rwa [hcop_XD.gcd_eq_one] at this
    exact hp.ne_one (Nat.dvd_one.mp hp1)
  have hcop_bD : b.Coprime D := by
    refine coprime_of_prime_dvd fun p hp hpb hpD => ?_
    have hpa : p ∣ a := hp.dvd_of_dvd_pow (ha_eq ▸ dvd_add
      (hpb.trans (dvd_pow_self b (by decide : 2 ≠ 0))) (hpD.trans (dvd_pow_self D (by decide : 2 ≠ 0))))
    have hp1 : p ∣ 1 := by
      have := Nat.dvd_gcd hpa hpD
      rwa [hcop_aD.gcd_eq_one] at this
    exact hp.ne_one (Nat.dvd_one.mp hp1)
  have ha_not3 : a % 3 ≠ 0 := fun h3 =>
    not_dvd_three_sum_sq hcop_bD (ha_eq ▸ (Nat.dvd_of_mod_eq_zero h3).trans (dvd_pow_self a (by decide : 2 ≠ 0)))
  have hY_odd : Y % 2 = 1 := by
    have hD2 := sq_mod_two D; have hY2 := sq_mod_two Y; omega
  have h4a_lt_Y : 4 * a < Y := by nlinarith
  have hYfac : (Y - 4 * a) * (Y + 4 * a) = (3 * D) ^ 2 := by
    have h1 : (Y - 4 * a) * (Y + 4 * a) + (4 * a) ^ 2 = Y ^ 2 := by
      have hY' : Y = (Y - 4 * a) + 4 * a := by omega
      calc (Y - 4 * a) * (Y + 4 * a) + (4 * a) ^ 2
          = (Y - 4 * a) * ((Y - 4 * a) + 4 * a + 4 * a) + (4 * a) ^ 2 := by rw [← hY']
        _ = ((Y - 4 * a) + 4 * a) ^ 2 := by ring
        _ = Y ^ 2 := by rw [← hY']
    have h2 : (4 * a) ^ 2 = 16 * a ^ 2 := by ring
    have h3 : (3 * D) ^ 2 = 9 * D ^ 2 := by ring
    linarith
  have hcop_Yfac : (Y - 4 * a).Coprime (Y + 4 * a) := by
    refine coprime_of_prime_dvd fun p hp h1 h2 => ?_
    have hp2 : p ≠ 2 := by
      intro h2'; subst h2'
      have := Nat.mod_eq_zero_of_dvd h1
      omega
    have hp8a : p ∣ 8 * a := by
      have : 8 * a = (Y + 4 * a) - (Y - 4 * a) := by omega
      exact this ▸ Nat.dvd_sub h2 h1
    have hpa : p ∣ a := by
      have hcop8 : p.Coprime 8 := by
        simpa [show (2 : ℕ) ^ 3 = 8 by decide] using
          ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow_right 3
      exact hcop8.dvd_of_dvd_mul_left hp8a
    have hp3D : p ∣ 3 * D := hp.dvd_of_dvd_pow (hYfac ▸ dvd_mul_of_dvd_left h1 (Y + 4 * a))
    have hp3 : p ≠ 3 := by
      intro h3; subst h3
      exact ha_not3 (Nat.mod_eq_zero_of_dvd hpa)
    have hpD : p ∣ D := ((Nat.coprime_primes hp (by decide : Nat.Prime 3)).mpr hp3).dvd_of_dvd_mul_left hp3D
    have hp1 : p ∣ 1 := by
      have := Nat.dvd_gcd hpa hpD
      rwa [hcop_aD.gcd_eq_one] at this
    exact hp.ne_one (Nat.dvd_one.mp hp1)
  obtain ⟨α, β, hα_eq, hβ_eq⟩ := coprime_mul_eq_sq hcop_Yfac hYfac
  have hαβ : α * β = 3 * D :=
    eq_of_sq_eq_sq (by rw [mul_pow, ← hα_eq, ← hβ_eq, hYfac])
  have hcop_αβ : α.Coprime β := by
    refine coprime_of_prime_dvd fun p hp h1 h2 => ?_
    have hp1 : p ∣ 1 := by
      have := Nat.dvd_gcd (hα_eq ▸ h1.trans (dvd_pow_self α (by decide : 2 ≠ 0)))
        (hβ_eq ▸ h2.trans (dvd_pow_self β (by decide : 2 ≠ 0)))
      rwa [hcop_Yfac.gcd_eq_one] at this
    exact hp.ne_one (Nat.dvd_one.mp hp1)
  have huv_ex : ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u % 2 = 1 ∧ v % 2 = 1 ∧ u.Coprime v ∧
      v % 3 ≠ 0 ∧ u * v = D ∧
      64 * (b : ℤ) ^ 2 = ((v : ℤ) ^ 2 - (u : ℤ) ^ 2) * ((v : ℤ) ^ 2 - 81 * (u : ℤ) ^ 2) := by
    have hα_odd : α % 2 = 1 := by
      have hα2 := sq_mod_two α; omega
    have hβ_odd : β % 2 = 1 := by
      have hβ2 := sq_mod_two β; omega
    have h8a_eq : 8 * a + α ^ 2 = β ^ 2 := by omega
    rcases (by decide : Nat.Prime 3).dvd_mul.mp (⟨D, hαβ⟩ : 3 ∣ α * β) with ⟨u, hu⟩ | ⟨u, hu⟩
    · have hD_uv : u * β = D := by
        rw [hu] at hαβ
        have : 3 * D = 3 * (u * β) := by rw [← hαβ]; ring
        omega
      have hu_pos : 0 < u := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hD_uv; omega
      have hβ_pos : 0 < β := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hD_uv; omega
      have hcop_uβ : u.Coprime β := by
        refine coprime_of_prime_dvd fun p hp h1 h2 => ?_
        have hp1 : p ∣ 1 := by
          have := Nat.dvd_gcd (hu ▸ dvd_mul_of_dvd_right h1 3) h2
          rwa [hcop_αβ.gcd_eq_one] at this
        exact hp.ne_one (Nat.dvd_one.mp hp1)
      have hβ3 : β % 3 ≠ 0 := by
        intro h3
        have h31 : 3 ∣ 1 := by
          have := Nat.dvd_gcd (⟨u, hu⟩ : 3 ∣ α) (Nat.dvd_of_mod_eq_zero h3)
          rwa [hcop_αβ.gcd_eq_one] at this
        omega
      refine ⟨u, β, hu_pos, hβ_pos, by omega, hβ_odd, hcop_uβ, hβ3, hD_uv, ?_⟩
      have h8aZ : 8 * (a : ℤ) = (β : ℤ) ^ 2 - 9 * (u : ℤ) ^ 2 := by
        have h1 : 8 * a + 9 * u ^ 2 = β ^ 2 := by rw [← h8a_eq, hu]; ring
        have h2 : 8 * (a : ℤ) + 9 * (u : ℤ) ^ 2 = (β : ℤ) ^ 2 := by exact_mod_cast h1
        linarith
      have haZ : (a : ℤ) ^ 2 = (b : ℤ) ^ 2 + (u : ℤ) ^ 2 * (β : ℤ) ^ 2 := by
        have : a ^ 2 = b ^ 2 + u ^ 2 * β ^ 2 := by rw [ha_eq, ← hD_uv]; ring
        exact_mod_cast this
      calc 64 * (b : ℤ) ^ 2
          = (8 * (a : ℤ)) ^ 2 - 64 * ((u : ℤ) ^ 2 * (β : ℤ) ^ 2) := by linear_combination -64 * haZ
        _ = ((β : ℤ) ^ 2 - 9 * (u : ℤ) ^ 2) ^ 2 - 64 * ((u : ℤ) ^ 2 * (β : ℤ) ^ 2) := by rw [h8aZ]
        _ = ((β : ℤ) ^ 2 - (u : ℤ) ^ 2) * ((β : ℤ) ^ 2 - 81 * (u : ℤ) ^ 2) := by ring
    · have hD_uv : u * α = D := by
        rw [hu] at hαβ
        have : 3 * D = 3 * (u * α) := by rw [← hαβ]; ring
        omega
      have hu_pos : 0 < u := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hD_uv; omega
      have hα_pos : 0 < α := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hD_uv; omega
      have hcop_uα : u.Coprime α := by
        refine coprime_of_prime_dvd fun p hp h1 h2 => ?_
        have hp1 : p ∣ 1 := by
          have := Nat.dvd_gcd h2 (hu ▸ dvd_mul_of_dvd_right h1 3)
          rwa [hcop_αβ.gcd_eq_one] at this
        exact hp.ne_one (Nat.dvd_one.mp hp1)
      have hα3 : α % 3 ≠ 0 := by
        intro h3
        have h31 : 3 ∣ 1 := by
          have := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h3) (⟨u, hu⟩ : 3 ∣ β)
          rwa [hcop_αβ.gcd_eq_one] at this
        omega
      refine ⟨u, α, hu_pos, hα_pos, by omega, hα_odd, hcop_uα, hα3, hD_uv, ?_⟩
      have h8aZ : 8 * (a : ℤ) = 9 * (u : ℤ) ^ 2 - (α : ℤ) ^ 2 := by
        have h1 : 8 * a + α ^ 2 = 9 * u ^ 2 := by rw [h8a_eq, hu]; ring
        have h2 : 8 * (a : ℤ) + (α : ℤ) ^ 2 = 9 * (u : ℤ) ^ 2 := by exact_mod_cast h1
        linarith
      have haZ : (a : ℤ) ^ 2 = (b : ℤ) ^ 2 + (u : ℤ) ^ 2 * (α : ℤ) ^ 2 := by
        have : a ^ 2 = b ^ 2 + u ^ 2 * α ^ 2 := by rw [ha_eq, ← hD_uv]; ring
        exact_mod_cast this
      calc 64 * (b : ℤ) ^ 2
          = (8 * (a : ℤ)) ^ 2 - 64 * ((u : ℤ) ^ 2 * (α : ℤ) ^ 2) := by linear_combination -64 * haZ
        _ = (9 * (u : ℤ) ^ 2 - (α : ℤ) ^ 2) ^ 2 - 64 * ((u : ℤ) ^ 2 * (α : ℤ) ^ 2) := by rw [h8aZ]
        _ = ((α : ℤ) ^ 2 - (u : ℤ) ^ 2) * ((α : ℤ) ^ 2 - 81 * (u : ℤ) ^ 2) := by ring
  obtain ⟨u, v, hu_pos, hv_pos, hu_odd, hv_odd, hcop_uv, hv3, huv_D, hbZ⟩ := huv_ex
  have hu2_pos : 0 < u ^ 2 := pow_pos hu_pos 2
  have hu8 : u ^ 2 % 8 = 1 := odd_sq_mod_eight hu_odd
  have hv8 : v ^ 2 % 8 = 1 := odd_sq_mod_eight hv_odd
  rcases lt_or_ge (9 * u) v with hgt9 | hle9
  · exact (odd_sign_pos hu_pos hv_pos hb_pos hu_odd hv_odd hcop_uv hv3 hu8 hv8 hbZ hgt9).elim
  · exact odd_sign_neg hu_pos hv_pos hb_pos hu_odd hv_odd hcop_uv hv3 hu8 hv8 huv_D hbZ hle9

private lemma no_sol : ∀ D : ℕ, ¬ Sol D := by
  intro D
  induction D using Nat.strongRecOn with
  | ind D ih =>
    intro hSol
    rcases (show D % 2 = 0 ∨ D % 2 = 1 by omega) with heven | hodd
    · obtain ⟨D', hlt, hSol'⟩ := descent_even_D heven hSol
      exact ih D' hlt hSol'
    · obtain ⟨D', hlt, hSol'⟩ := descent_odd_D hodd hSol
      exact ih D' hlt hSol'

private lemma fifteenA1_coords :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H4_R3.H1 := by
  intro X Y hEq
  let t : ℚ := 4 * X + 4
  let u : ℚ := 4 * (2 * Y + X + 1)
  have hu2 : u ^ 2 = t * (t + 9) * (t - 16) := by
    dsimp only [t, u]
    linear_combination 64 * hEq
  by_cases hu0 : u = 0
  · rw [hu0] at hu2
    have hfac : t = 0 ∨ t + 9 = 0 ∨ t - 16 = 0 := by
      have h0 : t * (t + 9) * (t - 16) = 0 := by rw [← hu2]; norm_num
      rcases mul_eq_zero.mp h0 with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    rcases hfac with h1 | h2 | h3
    · right; right; left; dsimp only [t] at h1; linarith
    · right; right; right; right; dsimp only [t] at h2; linarith
    · right; left; dsimp only [t] at h3; linarith
  · let x : ℚ := (t ^ 2 + 144) / (2 * u)
    let y : ℚ := (t ^ 2 + 18 * t - 144) / (2 * u)
    let z : ℚ := (t ^ 2 - 32 * t - 144) / (2 * u)
    have h2u : (2 * u : ℚ) ≠ 0 := mul_ne_zero (by norm_num) hu0
    have hxy : x ^ 2 + 9 = y ^ 2 := by
      dsimp only [x, y]
      have hnum : (t ^ 2 + 144) ^ 2 + 9 * (2 * u) ^ 2 = (t ^ 2 + 18 * t - 144) ^ 2 := by
        linear_combination 36 * hu2
      calc ((t ^ 2 + 144) / (2 * u)) ^ 2 + 9
          = ((t ^ 2 + 144) ^ 2 + 9 * (2 * u) ^ 2) / (2 * u) ^ 2 := by
            rw [div_pow, add_div, mul_div_cancel_right₀ _ (pow_ne_zero 2 h2u)]
        _ = (t ^ 2 + 18 * t - 144) ^ 2 / (2 * u) ^ 2 := by rw [hnum]
        _ = ((t ^ 2 + 18 * t - 144) / (2 * u)) ^ 2 := (div_pow _ _ _).symm
    have hxz : x ^ 2 - 16 = z ^ 2 := by
      dsimp only [x, z]
      have hnum : (t ^ 2 + 144) ^ 2 - 16 * (2 * u) ^ 2 = (t ^ 2 - 32 * t - 144) ^ 2 := by
        linear_combination -64 * hu2
      calc ((t ^ 2 + 144) / (2 * u)) ^ 2 - 16
          = ((t ^ 2 + 144) ^ 2 - 16 * (2 * u) ^ 2) / (2 * u) ^ 2 := by
            rw [div_pow, sub_div, mul_div_cancel_right₀ _ (pow_ne_zero 2 h2u)]
        _ = (t ^ 2 - 32 * t - 144) ^ 2 / (2 * u) ^ 2 := by rw [hnum]
        _ = ((t ^ 2 - 32 * t - 144) / (2 * u)) ^ 2 := (div_pow _ _ _).symm
    by_cases hz0 : z = 0
    · have hnum : t ^ 2 - 32 * t - 144 = 0 := by
        dsimp only [z] at hz0
        exact (div_eq_zero_iff.mp hz0).resolve_right h2u
      have hfac : (t - 36) * (t + 4) = 0 := by linear_combination hnum
      rcases mul_eq_zero.mp hfac with h36 | hm4
      · right; right; right; left; dsimp only [t] at h36; linarith
      · left; dsimp only [t] at hm4; linarith
    · exfalso
      have hx0 : x ≠ 0 := by
        dsimp only [x]
        refine div_ne_zero ?_ h2u
        nlinarith [sq_nonneg t]
      have hy0 : y ≠ 0 := by
        intro hy
        have hnum : t ^ 2 + 18 * t - 144 = 0 := by
          dsimp only [y] at hy
          exact (div_eq_zero_iff.mp hy).resolve_right h2u
        have hfac : (t - 6) * (t + 24) = 0 := by linear_combination hnum
        rcases mul_eq_zero.mp hfac with h6 | hm24
        · have ht6 : t = 6 := by linarith
          rw [ht6] at hu2
          nlinarith [sq_nonneg u]
        · have htm24 : t = -24 := by linarith
          rw [htm24] at hu2
          nlinarith [sq_nonneg u]
      let D₀ : ℕ := x.den * y.den * z.den
      let X₀ : ℕ := x.num.natAbs * y.den * z.den
      let Y₀ : ℕ := y.num.natAbs * x.den * z.den
      let Z₀ : ℕ := z.num.natAbs * x.den * y.den
      have hD₀ : 0 < D₀ := mul_pos (mul_pos x.den_pos y.den_pos) z.den_pos
      have hX₀ : 0 < X₀ :=
        mul_pos (mul_pos (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hx0)) y.den_pos) z.den_pos
      have hY₀ : 0 < Y₀ :=
        mul_pos (mul_pos (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hy0)) x.den_pos) z.den_pos
      have hZ₀ : 0 < Z₀ :=
        mul_pos (mul_pos (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hz0)) x.den_pos) y.den_pos
      have hnat_sq : ∀ a : ℤ, ((a.natAbs : ℕ) : ℚ) ^ 2 = (a : ℚ) ^ 2 := fun a => by
        simp
      have hxden : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_pos.ne'
      have hyden : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_pos.ne'
      have hzden : (z.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr z.den_pos.ne'
      have hX₀Q : (X₀ : ℚ) ^ 2 = x ^ 2 * (D₀ : ℚ) ^ 2 := by
        dsimp only [X₀, D₀]
        push_cast
        simp only [mul_pow, hnat_sq]
        calc (x.num : ℚ) ^ 2 * (y.den : ℚ) ^ 2 * (z.den : ℚ) ^ 2
            = (x.num : ℚ) ^ 2 * ((x.den : ℚ) ^ 2 / (x.den : ℚ) ^ 2) *
                (y.den : ℚ) ^ 2 * (z.den : ℚ) ^ 2 := by
              rw [div_self (pow_ne_zero 2 hxden), mul_one]
          _ = ((x.num : ℚ) / (x.den : ℚ)) ^ 2 *
                ((x.den : ℚ) ^ 2 * (y.den : ℚ) ^ 2 * (z.den : ℚ) ^ 2) := by
              rw [div_pow]; ring
          _ = x ^ 2 * ((x.den : ℚ) ^ 2 * (y.den : ℚ) ^ 2 * (z.den : ℚ) ^ 2) := by
              rw [x.num_div_den]
      have hY₀Q : (Y₀ : ℚ) ^ 2 = y ^ 2 * (D₀ : ℚ) ^ 2 := by
        dsimp only [Y₀, D₀]
        push_cast
        simp only [mul_pow, hnat_sq]
        calc (y.num : ℚ) ^ 2 * (x.den : ℚ) ^ 2 * (z.den : ℚ) ^ 2
            = (y.num : ℚ) ^ 2 * ((y.den : ℚ) ^ 2 / (y.den : ℚ) ^ 2) *
                (x.den : ℚ) ^ 2 * (z.den : ℚ) ^ 2 := by
              rw [div_self (pow_ne_zero 2 hyden), mul_one]
          _ = ((y.num : ℚ) / (y.den : ℚ)) ^ 2 *
                ((x.den : ℚ) ^ 2 * (y.den : ℚ) ^ 2 * (z.den : ℚ) ^ 2) := by
              rw [div_pow]; ring
          _ = y ^ 2 * ((x.den : ℚ) ^ 2 * (y.den : ℚ) ^ 2 * (z.den : ℚ) ^ 2) := by
              rw [y.num_div_den]
      have hZ₀Q : (Z₀ : ℚ) ^ 2 = z ^ 2 * (D₀ : ℚ) ^ 2 := by
        dsimp only [Z₀, D₀]
        push_cast
        simp only [mul_pow, hnat_sq]
        calc (z.num : ℚ) ^ 2 * (x.den : ℚ) ^ 2 * (y.den : ℚ) ^ 2
            = (z.num : ℚ) ^ 2 * ((z.den : ℚ) ^ 2 / (z.den : ℚ) ^ 2) *
                (x.den : ℚ) ^ 2 * (y.den : ℚ) ^ 2 := by
              rw [div_self (pow_ne_zero 2 hzden), mul_one]
          _ = ((z.num : ℚ) / (z.den : ℚ)) ^ 2 *
                ((x.den : ℚ) ^ 2 * (y.den : ℚ) ^ 2 * (z.den : ℚ) ^ 2) := by
              rw [div_pow]; ring
          _ = z ^ 2 * ((x.den : ℚ) ^ 2 * (y.den : ℚ) ^ 2 * (z.den : ℚ) ^ 2) := by
              rw [z.num_div_den]
      have hEq1N : X₀ ^ 2 + 9 * D₀ ^ 2 = Y₀ ^ 2 := by
        have hQ : (X₀ : ℚ) ^ 2 + 9 * (D₀ : ℚ) ^ 2 = (Y₀ : ℚ) ^ 2 := by
          rw [hX₀Q, hY₀Q]; linear_combination (D₀ : ℚ) ^ 2 * hxy
        exact_mod_cast hQ
      have hEq2N : X₀ ^ 2 = Z₀ ^ 2 + 16 * D₀ ^ 2 := by
        have hQ : (X₀ : ℚ) ^ 2 = (Z₀ : ℚ) ^ 2 + 16 * (D₀ : ℚ) ^ 2 := by
          rw [hX₀Q, hZ₀Q]; linear_combination (D₀ : ℚ) ^ 2 * hxz
        exact_mod_cast hQ
      let g : ℕ := Nat.gcd X₀ D₀
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left D₀ hX₀
      have hg_X : g ∣ X₀ := Nat.gcd_dvd_left X₀ D₀
      have hg_D : g ∣ D₀ := Nat.gcd_dvd_right X₀ D₀
      have hg_Y : g ∣ Y₀ := dvd_of_sq_dvd_sq (by
        rw [← hEq1N]
        exact dvd_add (pow_dvd_pow_of_dvd hg_X 2) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hg_D 2) 9))
      have hg_Z : g ∣ Z₀ := dvd_of_sq_dvd_sq (by
        have hsub : Z₀ ^ 2 = X₀ ^ 2 - 16 * D₀ ^ 2 := by omega
        rw [hsub]
        exact Nat.dvd_sub (pow_dvd_pow_of_dvd hg_X 2) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hg_D 2) 16))
      have hXg := Nat.mul_div_cancel' hg_X
      have hYg := Nat.mul_div_cancel' hg_Y
      have hZg := Nat.mul_div_cancel' hg_Z
      have hDg := Nat.mul_div_cancel' hg_D
      have hSol : Sol (D₀ / g) := by
        refine ⟨X₀ / g, Y₀ / g, Z₀ / g, ?_, ?_, ?_, ?_, Nat.coprime_div_gcd_div_gcd hg_pos, ?_, ?_⟩
        · exact Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hXg; omega
        · exact Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hYg; omega
        · exact Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hZg; omega
        · exact Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hDg; omega
        · refine Nat.eq_of_mul_eq_mul_left (pow_pos hg_pos 2) ?_
          calc g ^ 2 * ((X₀ / g) ^ 2 + 9 * (D₀ / g) ^ 2)
              = (g * (X₀ / g)) ^ 2 + 9 * (g * (D₀ / g)) ^ 2 := by ring
            _ = X₀ ^ 2 + 9 * D₀ ^ 2 := by rw [hXg, hDg]
            _ = Y₀ ^ 2 := hEq1N
            _ = (g * (Y₀ / g)) ^ 2 := by rw [hYg]
            _ = g ^ 2 * (Y₀ / g) ^ 2 := by ring
        · refine Nat.eq_of_mul_eq_mul_left (pow_pos hg_pos 2) ?_
          calc g ^ 2 * (X₀ / g) ^ 2
              = (g * (X₀ / g)) ^ 2 := by ring
            _ = X₀ ^ 2 := by rw [hXg]
            _ = Z₀ ^ 2 + 16 * D₀ ^ 2 := hEq2N
            _ = (g * (Z₀ / g)) ^ 2 + 16 * (g * (D₀ / g)) ^ 2 := by rw [hZg, hDg]
            _ = g ^ 2 * ((Z₀ / g) ^ 2 + 16 * (D₀ / g) ^ 2) := by ring
      exact no_sol (D₀ / g) hSol

end OMA.LeafB35_FifteenA1

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H4_R3.H1 := by
  exact OMA.LeafB35_FifteenA1.fifteenA1_coords
