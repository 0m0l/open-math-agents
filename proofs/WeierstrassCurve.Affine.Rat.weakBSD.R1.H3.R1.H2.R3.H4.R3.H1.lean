import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H4_R3

namespace FifteenA1Proof

/-!
# Elementary Fermat 2-Isogeny Descent for $X_0(15)$ (`15a1`)

Proves that every rational solution $(X, Y) \in \mathbb{Q}^2$ to
$$Y^2 + X Y + Y = X^3 + X^2 - 10 X - 10$$
satisfies $X \in \{-2, 3, -1, 8, -13/4\}$.
-/

section ArithmeticHelpers

private lemma nat_isSquare_of_even_factorization {n : ℕ} (hn : n ≠ 0)
    (heven : ∀ p : ℕ, Even (n.factorization p)) : ∃ x : ℕ, n = x ^ 2 := by
  refine ⟨∏ p ∈ n.factorization.support, p ^ (n.factorization p / 2), ?_⟩
  rw [← Finset.prod_pow]
  have h1 := Nat.prod_factorization_pow_eq_self hn
  rw [Finsupp.prod] at h1
  conv_lhs => rw [← h1]
  refine Finset.prod_congr rfl (fun p _ => ?_)
  rw [← pow_mul]
  rcases heven p with ⟨k, hk⟩
  rw [hk]
  congr 1
  omega

private lemma nat_coprime_mul_eq_sq {a b c : ℕ} (hcop : Nat.Coprime a b) (h : a * b = c ^ 2) :
    ∃ x y : ℕ, a = x ^ 2 ∧ b = y ^ 2 := by
  by_cases ha : a = 0
  · subst ha
    have hc : c = 0 := by nlinarith
    subst hc
    have hb : b = 1 := by simpa using hcop
    exact ⟨0, 1, by norm_num, by omega⟩
  by_cases hb : b = 0
  · subst hb
    have hc : c = 0 := by nlinarith
    subst hc
    have ha1 : a = 1 := by simpa using hcop
    exact ⟨1, 0, by omega, by norm_num⟩
  have hc : c ≠ 0 := by intro h0; rw [h0] at h; simp at h; omega
  have hfac : ∀ p : ℕ, a.factorization p + b.factorization p = 2 * c.factorization p := by
    intro p
    have h1 := congrArg (fun n => n.factorization p) h
    rw [Nat.factorization_mul ha hb, Nat.factorization_pow] at h1
    simpa using h1
  have hdisj : ∀ p : ℕ, a.factorization p = 0 ∨ b.factorization p = 0 := by
    intro p
    by_contra hne
    push Not at hne
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization a ▸ Finsupp.mem_support_iff.mpr hne.1)
    have hpa : p ∣ a := Nat.dvd_of_mem_primeFactors (Nat.support_factorization a ▸ Finsupp.mem_support_iff.mpr hne.1)
    have hpb : p ∣ b := Nat.dvd_of_mem_primeFactors (Nat.support_factorization b ▸ Finsupp.mem_support_iff.mpr hne.2)
    have := Nat.dvd_gcd hpa hpb
    rw [hcop.gcd_eq_one] at this
    exact hp.not_dvd_one this
  obtain ⟨x, hx⟩ := nat_isSquare_of_even_factorization ha (fun p => by
    have h1 := hfac p
    rcases hdisj p with h0 | h0
    · rw [h0]; exact ⟨0, rfl⟩
    · rw [h0, add_zero] at h1; exact ⟨c.factorization p, by omega⟩)
  obtain ⟨y, hy⟩ := nat_isSquare_of_even_factorization hb (fun p => by
    have h1 := hfac p
    rcases hdisj p with h0 | h0
    · rw [h0, zero_add] at h1; exact ⟨c.factorization p, by omega⟩
    · rw [h0]; exact ⟨0, rfl⟩)
  exact ⟨x, y, hx, hy⟩

private lemma nat_mul_eq_sq_factor {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a * b = c ^ 2) :
    ∃ g x y : ℕ, 0 < g ∧ 0 < x ∧ 0 < y ∧ Nat.Coprime x y ∧
      a = g * x ^ 2 ∧ b = g * y ^ 2 ∧ g = Nat.gcd a b := by
  set g := Nat.gcd a b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b ha
  obtain ⟨a', ha'⟩ := Nat.gcd_dvd_left a b
  obtain ⟨b', hb'⟩ := Nat.gcd_dvd_right a b
  change a = g * a' at ha'
  change b = g * b' at hb'
  have hcop : Nat.Coprime a' b' := by
    have h1 := Nat.gcd_mul_left g a' b'
    rw [← ha', ← hb'] at h1
    have h2 : g * 1 = g * Nat.gcd a' b' := by rw [mul_one, ← h1]
    exact (Nat.mul_left_cancel hg_pos h2).symm
  have hgdvd : g ∣ c := by
    have h1 : g ^ 2 ∣ c ^ 2 := ⟨a' * b', by rw [← h, ha', hb']; ring⟩
    exact (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp h1
  obtain ⟨c', hc'⟩ := hgdvd
  have hmul : a' * b' = c' ^ 2 := by
    have h1 : g ^ 2 * (a' * b') = g ^ 2 * c' ^ 2 := by
      calc g ^ 2 * (a' * b') = (g * a') * (g * b') := by ring
        _ = a * b := by rw [← ha', ← hb']
        _ = c ^ 2 := h
        _ = (g * c') ^ 2 := by rw [hc']
        _ = g ^ 2 * c' ^ 2 := by ring
    exact Nat.mul_left_cancel (by positivity) h1
  obtain ⟨x, y, hx, hy⟩ := nat_coprime_mul_eq_sq hcop hmul
  have hx_pos : 0 < x := by
    by_contra hx0
    have : x = 0 := by omega
    subst this; rw [hx] at ha'; simp at ha'; omega
  have hy_pos : 0 < y := by
    by_contra hy0
    have : y = 0 := by omega
    subst this; rw [hy] at hb'; simp at hb'; omega
  have hcop_xy : Nat.Coprime x y := by
    rw [hx, hy] at hcop
    exact (Nat.coprime_pow_left_iff (by norm_num) x (y ^ 2)).mp hcop
      |> (Nat.coprime_pow_right_iff (by norm_num) x y).mp
  exact ⟨g, x, y, hg_pos, hx_pos, hy_pos, hcop_xy, by rw [ha', hx], by rw [hb', hy], rfl⟩

private lemma dvd_gcd_mul_gcd (M A B : ℕ) (h : M ∣ A * B) :
    M ∣ Nat.gcd M A * Nat.gcd M B := by
  have h1 : M ∣ Nat.gcd (M * M) (M * B) := dvd_gcd (dvd_mul_right M M) (dvd_mul_right M B)
  have h2 : M ∣ Nat.gcd (A * M) (A * B) := dvd_gcd (dvd_mul_left M A) h
  have h3 : M ∣ Nat.gcd (Nat.gcd (M * M) (M * B)) (Nat.gcd (A * M) (A * B)) := dvd_gcd h1 h2
  have heq : Nat.gcd M A * Nat.gcd M B =
      Nat.gcd (Nat.gcd (M * M) (M * B)) (Nat.gcd (A * M) (A * B)) := by
    rw [Nat.gcd_mul_left, Nat.gcd_mul_left, ← Nat.gcd_mul_right]
  rw [heq]
  exact h3

private lemma dvd_9_cases : ∀ a : ℕ, a ≤ 9 → 9 % a = 0 → a = 1 ∨ a = 3 ∨ a = 9 := by
  decide

private lemma dvd_25_cases : ∀ b : ℕ, b ≤ 25 → 25 % b = 0 → b = 1 ∨ b = 5 ∨ b = 25 := by
  decide

private lemma nat_sqfree_part_15 {g : ℕ} (_hg : 0 < g) (hdvd : g ∣ 225) :
    ∃ k z : ℕ, (k = 1 ∨ k = 3 ∨ k = 5 ∨ k = 15) ∧ g = k * z ^ 2 ∧ 0 < z := by
  set a := Nat.gcd g 9
  set b := Nat.gcd g 25
  have ha_dvd : a ∣ 9 := Nat.gcd_dvd_right g 9
  have hb_dvd : b ∣ 25 := Nat.gcd_dvd_right g 25
  have hab_eq : g = a * b := by
    have hcop : Nat.Coprime 9 25 := by decide
    have h1 : g ∣ a * b := by
      have := dvd_gcd_mul_gcd g 9 25 (by simpa using hdvd)
      exact this
    have hcop_ab : Nat.Coprime a b := Nat.Coprime.coprime_dvd_left ha_dvd (Nat.Coprime.coprime_dvd_right hb_dvd hcop)
    have h2 : a * b ∣ g := hcop_ab.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left g 9) (Nat.gcd_dvd_left g 25)
    exact Nat.dvd_antisymm h1 h2
  have ha_cases := dvd_9_cases a (Nat.le_of_dvd (by norm_num) ha_dvd) (Nat.mod_eq_zero_of_dvd ha_dvd)
  have hb_cases := dvd_25_cases b (Nat.le_of_dvd (by norm_num) hb_dvd) (Nat.mod_eq_zero_of_dvd hb_dvd)
  rcases ha_cases with ha | ha | ha <;> rcases hb_cases with hb | hb | hb <;>
    rw [ha, hb] at hab_eq
  · exact ⟨1, 1, by omega, by omega, by norm_num⟩
  · exact ⟨5, 1, by omega, by omega, by norm_num⟩
  · exact ⟨1, 5, by omega, by omega, by norm_num⟩
  · exact ⟨3, 1, by omega, by omega, by norm_num⟩
  · exact ⟨15, 1, by omega, by omega, by norm_num⟩
  · exact ⟨3, 5, by omega, by omega, by norm_num⟩
  · exact ⟨1, 3, by omega, by omega, by norm_num⟩
  · exact ⟨5, 3, by omega, by omega, by norm_num⟩
  · exact ⟨1, 15, by omega, by omega, by norm_num⟩

private lemma dvd_16_cases : ∀ g : ℕ, g ≤ 16 → 16 % g = 0 →
    g = 1 ∨ g = 2 ∨ g = 4 ∨ g = 8 ∨ g = 16 := by
  decide

private lemma nat_sqfree_part_16 {g : ℕ} (_hg : 0 < g) (hdvd : g ∣ 16) :
    ∃ k z : ℕ, (k = 1 ∨ k = 2) ∧ g = k * z ^ 2 ∧ 0 < z := by
  have hle : g ≤ 16 := Nat.le_of_dvd (by norm_num) hdvd
  have hmod : 16 % g = 0 := Nat.mod_eq_zero_of_dvd hdvd
  rcases dvd_16_cases g hle hmod with rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, 1, by omega, by norm_num, by norm_num⟩
  · exact ⟨2, 1, by omega, by norm_num, by norm_num⟩
  · exact ⟨1, 2, by omega, by norm_num, by norm_num⟩
  · exact ⟨2, 2, by omega, by norm_num, by norm_num⟩
  · exact ⟨1, 4, by omega, by norm_num, by norm_num⟩

private lemma dvd_15_cases : ∀ g : ℕ, g ≤ 15 → 15 % g = 0 →
    g = 1 ∨ g = 3 ∨ g = 5 ∨ g = 15 := by
  decide

private lemma nat_sqfree_part_15_exact {g : ℕ} (_hg : 0 < g) (hdvd : g ∣ 15) :
    g = 1 ∨ g = 3 ∨ g = 5 ∨ g = 15 :=
  dvd_15_cases g (Nat.le_of_dvd (by norm_num) hdvd) (Nat.mod_eq_zero_of_dvd hdvd)

end ArithmeticHelpers

section LocalObstructions

private lemma zmod3_neg_sq_eq_sq :
    ∀ a b c : ZMod 3, -(a ^ 2 * b ^ 2) = c ^ 2 → c = 0 ∧ (a = 0 ∨ b = 0) := by decide

private lemma zmod9_3_pow4 : ∀ x : ZMod 9, (3 : ZMod 9) * x ^ 4 = 0 → (x.val) % 3 = 0 := by decide

private lemma zmod9_75_pow4 : ∀ x : ZMod 9, (75 : ZMod 9) * x ^ 4 = 0 → (x.val) % 3 = 0 := by decide

private lemma zmod9_15_pow4 : ∀ x : ZMod 9, (15 : ZMod 9) * x ^ 4 = 0 → (x.val) % 3 = 0 := by decide

/-- Rules out `d = 3` and `d = 15` on `E` modulo `9`. -/
private lemma no_d3_d15_E {k u s : ℕ} {v : ℤ} (hk : k = 3 ∨ k = 15) (hcop : Nat.Coprime u s)
    (heq : (k : ℤ) * (u : ℤ) ^ 4 - 34 * (u : ℤ) ^ 2 * (s : ℤ) ^ 2 +
      ((225 / k : ℕ) : ℤ) * (s : ℤ) ^ 4 = v ^ 2) : False := by
  have h3_not_both : ¬ (3 ∣ u ∧ 3 ∣ s) := by
    intro ⟨hu, hs⟩
    have := Nat.dvd_gcd hu hs
    rw [hcop.gcd_eq_one] at this; omega
  have cast_mod3 : ∀ n : ℕ, (n : ZMod 3) = 0 → 3 ∣ n := fun n h => (ZMod.natCast_eq_zero_iff n 3).mp h
  have cast_mod9_3 : ∀ n : ℕ, ((n : ZMod 9).val) % 3 = 0 → 3 ∣ n := by
    intro n h
    rw [ZMod.val_natCast] at h
    omega
  rcases hk with rfl | rfl
  · have heq' : 3 * (u : ℤ) ^ 4 - 34 * (u : ℤ) ^ 2 * (s : ℤ) ^ 2 + 75 * (s : ℤ) ^ 4 = v ^ 2 := by
      simpa using heq
    have hm3 : -((u : ZMod 3) ^ 2 * (s : ZMod 3) ^ 2) = (v : ZMod 3) ^ 2 := by
      have h := congrArg (Int.cast (R := ZMod 3)) heq'
      push_cast at h
      have h34 : (34 : ZMod 3) = 1 := by decide
      have h3 : (3 : ZMod 3) = 0 := by decide
      have h75 : (75 : ZMod 3) = 0 := by decide
      rw [h3, h34, h75] at h
      simpa using h
    obtain ⟨hv0, hus0⟩ := zmod3_neg_sq_eq_sq (u : ZMod 3) (s : ZMod 3) (v : ZMod 3) hm3
    have hv3 : (3 : ℤ) ∣ v := (ZMod.intCast_zmod_eq_zero_iff_dvd v 3).mp hv0
    obtain ⟨v', rfl⟩ := hv3
    have hm9 : (3 : ZMod 9) * (u : ZMod 9) ^ 4 - 34 * (u : ZMod 9) ^ 2 * (s : ZMod 9) ^ 2 +
        75 * (s : ZMod 9) ^ 4 = 0 := by
      have h := congrArg (Int.cast (R := ZMod 9)) heq'
      push_cast at h
      have h9 : (9 : ZMod 9) = 0 := by decide
      have hv9 : ((3 : ZMod 9) * (v' : ZMod 9)) ^ 2 = 0 := by
        calc ((3 : ZMod 9) * (v' : ZMod 9)) ^ 2 = (9 : ZMod 9) * (v' : ZMod 9) ^ 2 := by ring
          _ = 0 := by rw [h9, zero_mul]
      rw [hv9] at h; exact h
    rcases hus0 with hu0 | hs0
    · obtain ⟨u', rfl⟩ := cast_mod3 u hu0
      have h75 : (75 : ZMod 9) * (s : ZMod 9) ^ 4 = 0 := by
        have h9 : (9 : ZMod 9) = 0 := by decide
        have h3u : (3 : ZMod 9) * ((3 * u' : ℕ) : ZMod 9) ^ 4 = 0 := by
          push_cast; calc (3 : ZMod 9) * ((3 : ZMod 9) * (u' : ZMod 9)) ^ 4
              = (9 : ZMod 9) * (27 * (u' : ZMod 9) ^ 4) := by ring
            _ = 0 := by rw [h9, zero_mul]
        have h34u : (34 : ZMod 9) * ((3 * u' : ℕ) : ZMod 9) ^ 2 * (s : ZMod 9) ^ 2 = 0 := by
          push_cast; calc (34 : ZMod 9) * ((3 : ZMod 9) * (u' : ZMod 9)) ^ 2 * (s : ZMod 9) ^ 2
              = (9 : ZMod 9) * (34 * (u' : ZMod 9) ^ 2 * (s : ZMod 9) ^ 2) := by ring
            _ = 0 := by rw [h9, zero_mul]
        rw [h3u, h34u] at hm9; simpa using hm9
      exact h3_not_both ⟨⟨u', rfl⟩, cast_mod9_3 s (zmod9_75_pow4 (s : ZMod 9) h75)⟩
    · obtain ⟨s', rfl⟩ := cast_mod3 s hs0
      have h3u : (3 : ZMod 9) * (u : ZMod 9) ^ 4 = 0 := by
        have h9 : (9 : ZMod 9) = 0 := by decide
        have h75s : (75 : ZMod 9) * ((3 * s' : ℕ) : ZMod 9) ^ 4 = 0 := by
          push_cast; calc (75 : ZMod 9) * ((3 : ZMod 9) * (s' : ZMod 9)) ^ 4
              = (9 : ZMod 9) * (675 * (s' : ZMod 9) ^ 4) := by ring
            _ = 0 := by rw [h9, zero_mul]
        have h34s : (34 : ZMod 9) * (u : ZMod 9) ^ 2 * ((3 * s' : ℕ) : ZMod 9) ^ 2 = 0 := by
          push_cast; calc (34 : ZMod 9) * (u : ZMod 9) ^ 2 * ((3 : ZMod 9) * (s' : ZMod 9)) ^ 2
              = (9 : ZMod 9) * (34 * (u : ZMod 9) ^ 2 * (s' : ZMod 9) ^ 2) := by ring
            _ = 0 := by rw [h9, zero_mul]
        rw [h75s, h34s] at hm9; simpa using hm9
      exact h3_not_both ⟨cast_mod9_3 u (zmod9_3_pow4 (u : ZMod 9) h3u), ⟨s', rfl⟩⟩
  · have heq' : 15 * (u : ℤ) ^ 4 - 34 * (u : ℤ) ^ 2 * (s : ℤ) ^ 2 + 15 * (s : ℤ) ^ 4 = v ^ 2 := by
      simpa using heq
    have hm3 : -((u : ZMod 3) ^ 2 * (s : ZMod 3) ^ 2) = (v : ZMod 3) ^ 2 := by
      have h := congrArg (Int.cast (R := ZMod 3)) heq'
      push_cast at h
      have h34 : (34 : ZMod 3) = 1 := by decide
      have h15 : (15 : ZMod 3) = 0 := by decide
      rw [h15, h34] at h; simpa using h
    obtain ⟨hv0, hus0⟩ := zmod3_neg_sq_eq_sq (u : ZMod 3) (s : ZMod 3) (v : ZMod 3) hm3
    have hv3 : (3 : ℤ) ∣ v := (ZMod.intCast_zmod_eq_zero_iff_dvd v 3).mp hv0
    obtain ⟨v', rfl⟩ := hv3
    have hm9 : (15 : ZMod 9) * (u : ZMod 9) ^ 4 - 34 * (u : ZMod 9) ^ 2 * (s : ZMod 9) ^ 2 +
        15 * (s : ZMod 9) ^ 4 = 0 := by
      have h := congrArg (Int.cast (R := ZMod 9)) heq'
      push_cast at h
      have h9 : (9 : ZMod 9) = 0 := by decide
      have hv9 : ((3 : ZMod 9) * (v' : ZMod 9)) ^ 2 = 0 := by
        calc ((3 : ZMod 9) * (v' : ZMod 9)) ^ 2 = (9 : ZMod 9) * (v' : ZMod 9) ^ 2 := by ring
          _ = 0 := by rw [h9, zero_mul]
      rw [hv9] at h; exact h
    rcases hus0 with hu0 | hs0
    · obtain ⟨u', rfl⟩ := cast_mod3 u hu0
      have h15s : (15 : ZMod 9) * (s : ZMod 9) ^ 4 = 0 := by
        have h9 : (9 : ZMod 9) = 0 := by decide
        have h15u : (15 : ZMod 9) * ((3 * u' : ℕ) : ZMod 9) ^ 4 = 0 := by
          push_cast; calc (15 : ZMod 9) * ((3 : ZMod 9) * (u' : ZMod 9)) ^ 4
              = (9 : ZMod 9) * (135 * (u' : ZMod 9) ^ 4) := by ring
            _ = 0 := by rw [h9, zero_mul]
        have h34u : (34 : ZMod 9) * ((3 * u' : ℕ) : ZMod 9) ^ 2 * (s : ZMod 9) ^ 2 = 0 := by
          push_cast; calc (34 : ZMod 9) * ((3 : ZMod 9) * (u' : ZMod 9)) ^ 2 * (s : ZMod 9) ^ 2
              = (9 : ZMod 9) * (34 * (u' : ZMod 9) ^ 2 * (s : ZMod 9) ^ 2) := by ring
            _ = 0 := by rw [h9, zero_mul]
        rw [h15u, h34u] at hm9; simpa using hm9
      exact h3_not_both ⟨⟨u', rfl⟩, cast_mod9_3 s (zmod9_15_pow4 (s : ZMod 9) h15s)⟩
    · obtain ⟨s', rfl⟩ := cast_mod3 s hs0
      have h15u : (15 : ZMod 9) * (u : ZMod 9) ^ 4 = 0 := by
        have h9 : (9 : ZMod 9) = 0 := by decide
        have h15s : (15 : ZMod 9) * ((3 * s' : ℕ) : ZMod 9) ^ 4 = 0 := by
          push_cast; calc (15 : ZMod 9) * ((3 : ZMod 9) * (s' : ZMod 9)) ^ 4
              = (9 : ZMod 9) * (135 * (s' : ZMod 9) ^ 4) := by ring
            _ = 0 := by rw [h9, zero_mul]
        have h34s : (34 : ZMod 9) * (u : ZMod 9) ^ 2 * ((3 * s' : ℕ) : ZMod 9) ^ 2 = 0 := by
          push_cast; calc (34 : ZMod 9) * (u : ZMod 9) ^ 2 * ((3 : ZMod 9) * (s' : ZMod 9)) ^ 2
              = (9 : ZMod 9) * (34 * (u : ZMod 9) ^ 2 * (s' : ZMod 9) ^ 2) := by ring
            _ = 0 := by rw [h9, zero_mul]
        rw [h15s, h34s] at hm9; simpa using hm9
      exact h3_not_both ⟨cast_mod9_3 u (zmod9_15_pow4 (u : ZMod 9) h15u), ⟨s', rfl⟩⟩

private lemma zmod5_sq_eq_2sq : ∀ x y : ZMod 5, x ^ 2 = 2 * y ^ 2 → x = 0 := by decide
private lemma zmod5_sq_eq_3sq : ∀ x y : ZMod 5, x ^ 2 = 3 * y ^ 2 → x = 0 := by decide

/-- Rules out `k = ±2` in Equation A modulo `5`. -/
private lemma no_k2_EqA {k : ℤ} {u s a b : ℕ} (hk : k = 2 ∨ k = -2) (hcop : Nat.Coprime u s)
    (h1 : (u : ℤ) ^ 2 - 9 * (s : ℤ) ^ 2 = k * (a : ℤ) ^ 2)
    (h2 : (u : ℤ) ^ 2 - 25 * (s : ℤ) ^ 2 = k * (b : ℤ) ^ 2) : False := by
  have hm1 := congrArg (Int.cast (R := ZMod 5)) h1
  have hm2 := congrArg (Int.cast (R := ZMod 5)) h2
  push_cast at hm1 hm2
  have h25 : (25 : ZMod 5) = 0 := by decide
  have h9 : (-9 : ZMod 5) = 1 := by decide
  rw [h25, zero_mul, sub_zero] at hm2
  have hu0 : (u : ZMod 5) = 0 := by
    rcases hk with rfl | rfl
    · exact zmod5_sq_eq_2sq (u : ZMod 5) (b : ZMod 5) (by simpa using hm2)
    · have hm2' : (u : ZMod 5) ^ 2 = 3 * (b : ZMod 5) ^ 2 := by
        have hneg2 : ((-2 : ℤ) : ZMod 5) = 3 := by decide
        rw [hneg2] at hm2; exact hm2
      exact zmod5_sq_eq_3sq (u : ZMod 5) (b : ZMod 5) hm2'
  have hs0 : (s : ZMod 5) = 0 := by
    rw [hu0, zero_pow (by norm_num), zero_sub] at hm1
    have h9' : -(9 : ZMod 5) * (s : ZMod 5) ^ 2 = (s : ZMod 5) ^ 2 := by
      have : -(9 : ZMod 5) = 1 := by decide
      rw [this, one_mul]
    rw [← neg_mul, h9'] at hm1
    rcases hk with rfl | rfl
    · exact zmod5_sq_eq_2sq (s : ZMod 5) (a : ZMod 5) (by simpa using hm1)
    · have hm1' : (s : ZMod 5) ^ 2 = 3 * (a : ZMod 5) ^ 2 := by
        have hneg2 : ((-2 : ℤ) : ZMod 5) = 3 := by decide
        rw [hneg2] at hm1; exact hm1
      exact zmod5_sq_eq_3sq (s : ZMod 5) (a : ZMod 5) hm1'
  have hu5 : 5 ∣ u := (ZMod.natCast_eq_zero_iff u 5).mp hu0
  have hs5 : 5 ∣ s := (ZMod.natCast_eq_zero_iff s 5).mp hs0
  have := Nat.dvd_gcd hu5 hs5
  rw [hcop.gcd_eq_one] at this; omega

private lemma zmod8_A11_1 : ∀ m n p : ZMod 8, m.val % 2 = 1 → m ^ 2 + n ^ 2 = p ^ 2 → n.val % 2 = 0 := by decide
private lemma zmod8_A11_bad : ∀ m q : ZMod 8, m.val % 2 = 1 →
    m ^ 2 ≠ 3 * q ^ 2 ∧ m ^ 2 ≠ 5 * q ^ 2 ∧ m ^ 2 ≠ 7 * q ^ 2 := by decide

/-- Local obstructions on `A1.1`: `m^2 + n^2 = d*p^2`, `m^2 + 16*n^2 = d*q^2`, `m` odd. -/
private lemma A11_d_eq_one {d m n p q : ℕ} (hd : d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 15)
    (hm_odd : m % 2 = 1)
    (h1 : m ^ 2 + n ^ 2 = d * p ^ 2) (h2 : m ^ 2 + 16 * n ^ 2 = d * q ^ 2) :
    d = 1 ∧ n % 2 = 0 := by
  have hm8 : (m : ZMod 8).val % 2 = 1 := by rw [ZMod.val_natCast]; omega
  have he1 := congrArg (Nat.cast (R := ZMod 8)) h1
  have he2 := congrArg (Nat.cast (R := ZMod 8)) h2
  push_cast at he1 he2
  have h16 : (16 : ZMod 8) = 0 := by decide
  rw [h16, zero_mul, add_zero] at he2
  rcases hd with rfl | rfl | rfl | rfl
  · refine ⟨rfl, ?_⟩
    have hn8 := zmod8_A11_1 (m : ZMod 8) (n : ZMod 8) (p : ZMod 8) hm8 (by simpa using he1)
    rw [ZMod.val_natCast] at hn8; omega
  · exfalso; exact (zmod8_A11_bad (m : ZMod 8) (q : ZMod 8) hm8).1 (by simpa using he2)
  · exfalso; exact (zmod8_A11_bad (m : ZMod 8) (q : ZMod 8) hm8).2.1 (by simpa using he2)
  · exfalso
    have h15 : ((15 : ℕ) : ZMod 8) = 7 := by decide
    rw [h15] at he2
    exact (zmod8_A11_bad (m : ZMod 8) (q : ZMod 8) hm8).2.2 he2

private lemma zmod8_A12_bad : ∀ m n p : ZMod 8, m.val % 2 = 1 → n.val % 2 = 1 →
    4 * m ^ 2 + n ^ 2 ≠ p ^ 2 ∧ 4 * m ^ 2 + n ^ 2 ≠ 3 * p ^ 2 ∧ 4 * m ^ 2 + n ^ 2 ≠ 7 * p ^ 2 := by decide

/-- Local obstructions on `A1.2`: `4*m^2 + n^2 = d*p^2`, `m, n` odd. -/
private lemma A12_d_eq_five {d m n p : ℕ} (hd : d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 15)
    (hm_odd : m % 2 = 1) (hn_odd : n % 2 = 1)
    (h1 : 4 * m ^ 2 + n ^ 2 = d * p ^ 2) : d = 5 := by
  have hm8 : (m : ZMod 8).val % 2 = 1 := by rw [ZMod.val_natCast]; omega
  have hn8 : (n : ZMod 8).val % 2 = 1 := by rw [ZMod.val_natCast]; omega
  have he1 := congrArg (Nat.cast (R := ZMod 8)) h1
  push_cast at he1
  rcases hd with rfl | rfl | rfl | rfl
  · exfalso; exact (zmod8_A12_bad (m : ZMod 8) (n : ZMod 8) (p : ZMod 8) hm8 hn8).1 (by simpa using he1)
  · exfalso; exact (zmod8_A12_bad (m : ZMod 8) (n : ZMod 8) (p : ZMod 8) hm8 hn8).2.1 (by simpa using he1)
  · rfl
  · exfalso
    have h15 : ((15 : ℕ) : ZMod 8) = 7 := by decide
    rw [h15] at he1
    exact (zmod8_A12_bad (m : ZMod 8) (n : ZMod 8) (p : ZMod 8) hm8 hn8).2.2 he1

private lemma zmod8_Am11_bad : ∀ m q : ZMod 8, m.val % 2 = 1 →
    -(m ^ 2) ≠ q ^ 2 ∧ -(m ^ 2) ≠ 3 * q ^ 2 ∧ -(m ^ 2) ≠ 5 * q ^ 2 := by decide

/-- Local obstructions on `A-1.1`: `16*n^2 - m^2 = d*q^2`, `m` odd. -/
private lemma Am11_d_eq_fifteen {d m n q : ℕ} (hd : d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 15)
    (hm_odd : m % 2 = 1)
    (h2 : 16 * (n : ℤ) ^ 2 - (m : ℤ) ^ 2 = (d : ℤ) * (q : ℤ) ^ 2) : d = 15 := by
  have hm8 : (m : ZMod 8).val % 2 = 1 := by rw [ZMod.val_natCast]; omega
  have he2 := congrArg (Int.cast (R := ZMod 8)) h2
  push_cast at he2
  have h16 : (16 : ZMod 8) = 0 := by decide
  rw [h16, zero_mul, zero_sub] at he2
  rcases hd with rfl | rfl | rfl | rfl
  · exfalso; exact (zmod8_Am11_bad (m : ZMod 8) (q : ZMod 8) hm8).1 (by simpa using he2)
  · exfalso; exact (zmod8_Am11_bad (m : ZMod 8) (q : ZMod 8) hm8).2.1 (by simpa using he2)
  · exfalso; exact (zmod8_Am11_bad (m : ZMod 8) (q : ZMod 8) hm8).2.2 (by simpa using he2)
  · rfl

private lemma zmod8_Am12_bad : ∀ m n p : ZMod 8, m.val % 2 = 1 → n.val % 2 = 1 →
    4 * m ^ 2 - n ^ 2 ≠ p ^ 2 ∧ 4 * m ^ 2 - n ^ 2 ≠ 5 * p ^ 2 ∧ 4 * m ^ 2 - n ^ 2 ≠ 7 * p ^ 2 := by decide

/-- Local obstructions on `A-1.2`: `4*m^2 - n^2 = d*p^2`, `m, n` odd. -/
private lemma Am12_d_eq_three {d m n p : ℕ} (hd : d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 15)
    (hm_odd : m % 2 = 1) (hn_odd : n % 2 = 1)
    (h1 : 4 * (m : ℤ) ^ 2 - (n : ℤ) ^ 2 = (d : ℤ) * (p : ℤ) ^ 2) : d = 3 := by
  have hm8 : (m : ZMod 8).val % 2 = 1 := by rw [ZMod.val_natCast]; omega
  have hn8 : (n : ZMod 8).val % 2 = 1 := by rw [ZMod.val_natCast]; omega
  have he1 := congrArg (Int.cast (R := ZMod 8)) h1
  push_cast at he1
  rcases hd with rfl | rfl | rfl | rfl
  · exfalso; exact (zmod8_Am12_bad (m : ZMod 8) (n : ZMod 8) (p : ZMod 8) hm8 hn8).1 (by simpa using he1)
  · rfl
  · exfalso; exact (zmod8_Am12_bad (m : ZMod 8) (n : ZMod 8) (p : ZMod 8) hm8 hn8).2.1 (by simpa using he1)
  · exfalso
    have h15 : ((15 : ℕ) : ZMod 8) = 7 := by decide
    rw [h15] at he1
    exact (zmod8_Am12_bad (m : ZMod 8) (n : ZMod 8) (p : ZMod 8) hm8 hn8).2.2 he1

end LocalObstructions

section DescentSteps

private lemma zmod8_a1b1_even :
    ∀ a1 b1 s : ZMod 8, s.val % 2 = 1 → a1 ^ 2 - b1 ^ 2 = 4 * s ^ 2 →
      a1.val % 2 = 0 ∧ b1.val % 2 = 0 := by decide

/-- Helper: factor `a^2 - b^2 = 16 * s^2` with `a > b > 0`, `s > 0`, `gcd(a, b) | 4`,
and `a` even implies `s` odd. -/
private lemma factor_diff_sq_16 {a b s : ℕ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s)
    (heq : a ^ 2 - b ^ 2 = 16 * s ^ 2) (hgcd : Nat.gcd a b ∣ 4)
    (hpar_s : a % 2 = 0 → s % 2 = 1) :
    (∃ m n : ℕ, 0 < m ∧ 0 < n ∧ Nat.Coprime m n ∧ m % 2 = 1 ∧ s = m * n ∧
      (a = m ^ 2 + 4 * n ^ 2 ∧ (b + 4 * n ^ 2 = m ^ 2 ∨ b + m ^ 2 = 4 * n ^ 2))) ∨
    (∃ m n : ℕ, 0 < m ∧ 0 < n ∧ Nat.Coprime m n ∧ m % 2 = 1 ∧ n % 2 = 1 ∧ s = m * n ∧
      m > n ∧ a = 2 * (m ^ 2 + n ^ 2) ∧ b = 2 * (m ^ 2 - n ^ 2)) := by
  have hab : b < a := by
    by_contra hle
    push Not at hle
    have : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hle 2
    have : a ^ 2 - b ^ 2 = 0 := Nat.sub_eq_zero_of_le this
    nlinarith
  have hpar : a % 2 = b % 2 := by
    have h1 : a ^ 2 = b ^ 2 + 16 * s ^ 2 := by
      have : b ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left hab.le 2
      omega
    have h2 := congrArg (Nat.cast (R := ZMod 2)) h1
    push_cast at h2
    have h16 : (16 : ZMod 2) = 0 := by decide
    rw [h16, zero_mul, add_zero] at h2
    have h3 : ∀ x y : ZMod 2, x ^ 2 = y ^ 2 → x.val = y.val := by decide
    have h4 := h3 (a : ZMod 2) (b : ZMod 2) h2
    simpa [ZMod.val_natCast] using h4
  by_cases ha_odd : a % 2 = 1
  · -- Both a, b odd => gcd(a, b) = 1
    left
    have hcop_ab : Nat.Coprime a b := by
      have hg_le : Nat.gcd a b ≤ 4 := Nat.le_of_dvd (by norm_num) hgcd
      have hodd : Nat.gcd a b % 2 = 1 := by
        by_contra hne
        have hev : 2 ∣ Nat.gcd a b := by omega
        have h2a : 2 ∣ a := dvd_trans hev (Nat.gcd_dvd_left a b)
        omega
      interval_cases h : Nat.gcd a b <;> omega
    have hx_even : (a + b) % 2 = 0 := by omega
    have hy_even : (a - b) % 2 = 0 := by omega
    set x := (a + b) / 2
    set y := (a - b) / 2
    have hx_pos : 0 < x := by omega
    have hy_pos : 0 < y := by omega
    have hxy_mul : x * y = 4 * s ^ 2 := by
      have : (2 * x) * (2 * y) = 16 * s ^ 2 := by
        have h1 : 2 * x = a + b := by omega
        have h2 : 2 * y = a - b := by omega
        rw [h1, h2]
        have hsq_le : b ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left hab.le 2
        have : (a + b) * (a - b) = a ^ 2 - b ^ 2 := by
          zify [hab.le, hsq_le]; ring
        rw [this, heq]
      linarith
    have hcop_xy : Nat.Coprime x y := by
      have h1 : Nat.gcd x y ∣ a := by
        have : a = x + y := by omega
        rw [this]; exact dvd_add (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_right x y)
      have h2 : Nat.gcd x y ∣ b := by
        have : b = x - y := by omega
        rw [this]; exact Nat.dvd_sub (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_right x y)
      have h3 : Nat.gcd x y ∣ Nat.gcd a b := Nat.dvd_gcd h1 h2
      rw [hcop_ab.gcd_eq_one] at h3
      exact Nat.eq_one_of_dvd_one h3
    obtain ⟨u, v, hu, hv⟩ := nat_coprime_mul_eq_sq hcop_xy (show x * y = (2 * s) ^ 2 by linarith)
    have huv : u * v = 2 * s :=
      Nat.pow_left_injective (by norm_num : 2 ≠ 0) (by dsimp only; rw [mul_pow, ← hu, ← hv, hxy_mul]; ring)
    have hcop_uv : Nat.Coprime u v := by
      rw [hu, hv] at hcop_xy
      exact (Nat.coprime_pow_left_iff (by norm_num) u (v ^ 2)).mp hcop_xy
        |> (Nat.coprime_pow_right_iff (by norm_num) u v).mp
    by_cases hu_odd : u % 2 = 1
    · have hv_even : v % 2 = 0 := by
        have : (u * v) % 2 = 0 := by omega
        rw [Nat.mul_mod, hu_odd] at this; omega
      set n := v / 2
      have hv_eq : v = 2 * n := by omega
      have hs_eq : s = u * n := by
        have : 2 * s = 2 * (u * n) := by rw [← huv, hv_eq]; ring
        omega
      have hcop_un : Nat.Coprime u n := by
        have : Nat.Coprime u (2 * n) := hv_eq ▸ hcop_uv
        exact this.coprime_mul_left_right
      have hu_pos : 0 < u := Nat.pos_of_mul_pos_right (hs_eq ▸ hs)
      have hn_pos : 0 < n := Nat.pos_of_mul_pos_left (hs_eq ▸ hs)
      refine ⟨u, n, hu_pos, hn_pos, hcop_un, hu_odd, hs_eq, ?_, Or.inl ?_⟩
      · have : a = x + y := by omega
        rw [this, hu, hv, hv_eq]; ring
      · have : b = x - y := by omega
        rw [hu, hv, hv_eq] at this
        have hle : (2 * n) ^ 2 ≤ u ^ 2 := by rw [← hv_eq, ← hu, ← hv]; omega
        have : b + (2 * n) ^ 2 = u ^ 2 := by omega
        linarith
    · have hu_even : u % 2 = 0 := by omega
      have hv_odd : v % 2 = 1 := by
        by_contra hvo
        have hv_even : v % 2 = 0 := by omega
        have h2 : 2 ∣ Nat.gcd u v := Nat.dvd_gcd (by omega) (by omega)
        rw [hcop_uv.gcd_eq_one] at h2; omega
      set n := u / 2
      have hu_eq : u = 2 * n := by omega
      have hs_eq : s = v * n := by
        have : 2 * s = 2 * (v * n) := by rw [← huv, hu_eq]; ring
        omega
      have hcop_vn : Nat.Coprime v n := by
        have : Nat.Coprime (2 * n) v := hu_eq ▸ hcop_uv
        exact this.symm.coprime_mul_left_right
      have hv_pos : 0 < v := Nat.pos_of_mul_pos_right (hs_eq ▸ hs)
      have hn_pos : 0 < n := Nat.pos_of_mul_pos_left (hs_eq ▸ hs)
      refine ⟨v, n, hv_pos, hn_pos, hcop_vn, hv_odd, hs_eq, ?_, Or.inr ?_⟩
      · have : a = x + y := by omega
        rw [this, hu, hv, hu_eq]; ring
      · have : b = x - y := by omega
        rw [hu, hv, hu_eq] at this
        have hle : v ^ 2 ≤ (2 * n) ^ 2 := by rw [← hu_eq, ← hu, ← hv]; omega
        have : b + v ^ 2 = (2 * n) ^ 2 := by omega
        linarith
  · -- Both a, b even => s odd => 4 | a and 4 | b!
    right
    have ha_even : a % 2 = 0 := by omega
    have hb_even : b % 2 = 0 := by omega
    have hs_odd : s % 2 = 1 := hpar_s ha_even
    set a1 := a / 2
    set b1 := b / 2
    have h1 : a1 ^ 2 - b1 ^ 2 = 4 * s ^ 2 := by
      have hle1 : b1 ^ 2 ≤ a1 ^ 2 := Nat.pow_le_pow_left (by omega : b1 ≤ a1) 2
      have hle0 : b ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left hab.le 2
      have ha' : (a : ℤ) = 2 * (a1 : ℤ) := by omega
      have hb' : (b : ℤ) = 2 * (b1 : ℤ) := by omega
      zify [hle0] at heq
      zify [hle1]
      nlinarith
    have ha1_even : a1 % 2 = 0 ∧ b1 % 2 = 0 := by
      have h1z : (a1 : ℤ) ^ 2 - (b1 : ℤ) ^ 2 = 4 * (s : ℤ) ^ 2 := by
        have : b1 ^ 2 ≤ a1 ^ 2 := Nat.pow_le_pow_left (by omega : b1 ≤ a1) 2
        zify [this] at h1; exact h1
      have hm8 := congrArg (Int.cast (R := ZMod 8)) h1z
      push_cast at hm8
      have hs8 : (s : ZMod 8).val % 2 = 1 := by rw [ZMod.val_natCast]; omega
      have hres := zmod8_a1b1_even (a1 : ZMod 8) (b1 : ZMod 8) (s : ZMod 8) hs8 hm8
      rw [ZMod.val_natCast, ZMod.val_natCast] at hres
      omega
    set a2 := a1 / 2
    set b2 := b1 / 2
    have ha_eq4 : a = 4 * a2 := by omega
    have hb_eq4 : b = 4 * b2 := by omega
    have h2 : a2 ^ 2 - b2 ^ 2 = s ^ 2 := by
      have hle2 : b2 ^ 2 ≤ a2 ^ 2 := Nat.pow_le_pow_left (by omega : b2 ≤ a2) 2
      have hle0 : b ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left hab.le 2
      have ha' : (a : ℤ) = 4 * (a2 : ℤ) := by omega
      have hb' : (b : ℤ) = 4 * (b2 : ℤ) := by omega
      zify [hle0] at heq
      zify [hle2]
      nlinarith
    have hb2_lt : b2 < a2 := by omega
    have hcop_2 : Nat.Coprime a2 b2 := by
      have : 4 * Nat.gcd a2 b2 = Nat.gcd a b := by
        rw [ha_eq4, hb_eq4, Nat.gcd_mul_left]
      have hle : 4 * Nat.gcd a2 b2 ≤ 4 := by
        rw [this]; exact Nat.le_of_dvd (by norm_num) hgcd
      have hpos : 0 < Nat.gcd a2 b2 := Nat.gcd_pos_of_pos_left b2 (by omega)
      have : Nat.gcd a2 b2 = 1 := by omega
      exact this
    have hmul_pm : (a2 + b2) * (a2 - b2) = s ^ 2 := by
      have hle2 : b2 ^ 2 ≤ a2 ^ 2 := Nat.pow_le_pow_left hb2_lt.le 2
      zify [hb2_lt.le]
      zify [hle2] at h2
      nlinarith
    have hcop_pm : Nat.Coprime (a2 + b2) (a2 - b2) := by
      have h2_not : ¬ (2 ∣ (a2 + b2) ∧ 2 ∣ (a2 - b2)) := by
        intro ⟨hsum, _⟩
        have : 2 ∣ s ^ 2 := by rw [← hmul_pm]; exact dvd_trans hsum (dvd_mul_right _ _)
        have : 2 ∣ s := Nat.Prime.dvd_of_dvd_pow Nat.prime_two this
        omega
      by_contra hnc
      have hgt : 1 < Nat.gcd (a2 + b2) (a2 - b2) := by
        have hpos : 0 < Nat.gcd (a2 + b2) (a2 - b2) := Nat.gcd_pos_of_pos_left _ (by omega)
        unfold Nat.Coprime at hnc; omega
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd (a2 + b2) (a2 - b2) ≠ 1)
      have hp1 : p ∣ a2 + b2 := dvd_trans hpdvd (Nat.gcd_dvd_left _ _)
      have hp2 : p ∣ a2 - b2 := dvd_trans hpdvd (Nat.gcd_dvd_right _ _)
      have hp_ne2 : p ≠ 2 := by
        intro rfl; exact h2_not ⟨hp1, hp2⟩
      have hp_2a : p ∣ 2 * a2 := by
        have : 2 * a2 = (a2 + b2) + (a2 - b2) := by omega
        rw [this]; exact dvd_add hp1 hp2
      have hp_2b : p ∣ 2 * b2 := by
        have : 2 * b2 = (a2 + b2) - (a2 - b2) := by omega
        rw [this]; exact Nat.dvd_sub hp1 hp2
      have hpa : p ∣ a2 := (hp.dvd_mul.mp hp_2a).resolve_left (fun h => hp_ne2 (by
        have := Nat.le_of_dvd (by norm_num) h; have := hp.two_le; omega))
      have hpb : p ∣ b2 := (hp.dvd_mul.mp hp_2b).resolve_left (fun h => hp_ne2 (by
        have := Nat.le_of_dvd (by norm_num) h; have := hp.two_le; omega))
      have := Nat.dvd_gcd hpa hpb
      rw [hcop_2.gcd_eq_one] at this
      exact hp.not_dvd_one this
    obtain ⟨m, n, hm, hn⟩ := nat_coprime_mul_eq_sq hcop_pm hmul_pm
    have hmn_s : m * n = s :=
      Nat.pow_left_injective (by norm_num : 2 ≠ 0) (by dsimp only; rw [mul_pow, ← hm, ← hn, hmul_pm])
    have hm_pos : 0 < m := Nat.pos_of_mul_pos_right (hmn_s ▸ hs)
    have hn_pos : 0 < n := Nat.pos_of_mul_pos_left (hmn_s ▸ hs)
    have hm_odd : m % 2 = 1 := by
      have h1 : (m * n) % 2 = 1 := hmn_s ▸ hs_odd
      rw [Nat.mul_mod] at h1
      have hm2 : m % 2 = 0 ∨ m % 2 = 1 := by omega
      have hn2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases hm2 with hm2 | hm2 <;> rcases hn2 with hn2 | hn2 <;> simp only [hm2, hn2] at h1 <;> omega
    have hn_odd : n % 2 = 1 := by
      have h1 : (m * n) % 2 = 1 := hmn_s ▸ hs_odd
      rw [Nat.mul_mod] at h1
      have hm2 : m % 2 = 0 ∨ m % 2 = 1 := by omega
      have hn2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases hm2 with hm2 | hm2 <;> rcases hn2 with hn2 | hn2 <;> simp only [hm2, hn2] at h1 <;> omega
    have hcop_mn : Nat.Coprime m n := by
      rw [hm, hn] at hcop_pm
      exact (Nat.coprime_pow_left_iff (by norm_num) m (n ^ 2)).mp hcop_pm
        |> (Nat.coprime_pow_right_iff (by norm_num) m n).mp
    have hmn_gt : n < m := by
      have hsq_lt : n ^ 2 < m ^ 2 := by rw [← hm, ← hn]; omega
      by_contra hle; push Not at hle
      have := Nat.pow_le_pow_left hle 2; omega
    refine ⟨m, n, hm_pos, hn_pos, hcop_mn, hm_odd, hn_odd, hmn_s.symm, hmn_gt, ?_, ?_⟩
    · have : 2 * a2 = m ^ 2 + n ^ 2 := by rw [← hm, ← hn]; omega
      omega
    · have : 2 * b2 = m ^ 2 - n ^ 2 := by rw [← hm, ← hn]; omega
      omega

private lemma from_A11_helper {m n p q B : ℕ} (hm : 0 < m) (hn : 0 < n) (hp : 0 < p) (hq : 0 < q)
    (hcop_mn : Nat.Coprime m n) (hm_odd : m % 2 = 1) (hn_even : n % 2 = 0)
    (h1 : m ^ 2 + n ^ 2 = p ^ 2) (h2 : m ^ 2 + 16 * n ^ 2 = q ^ 2)
    (hlt : 9 * (n / 2) < B) :
    ∃ c d w : ℕ, 0 < c ∧ 0 < d ∧ 0 < w ∧ Nat.Coprime c d ∧ (c, d) ≠ (4, 1) ∧
      (c ^ 2 + 4 * d ^ 2) * (c ^ 2 + 64 * d ^ 2) = w ^ 2 ∧ 9 * d < B := by
  set d := n / 2
  have hn_eq : n = 2 * d := by omega
  have hd_pos : 0 < d := by omega
  have hcop_md : Nat.Coprime m d := (hn_eq ▸ hcop_mn).coprime_mul_left_right
  have hne41 : (m, d) ≠ (4, 1) := by
    intro h; have : m = 4 := congrArg Prod.fst h; omega
  refine ⟨m, d, p * q, hm, hd_pos, by positivity, hcop_md, hne41, ?_, hlt⟩
  calc (m ^ 2 + 4 * d ^ 2) * (m ^ 2 + 64 * d ^ 2)
      = (m ^ 2 + (2 * d) ^ 2) * (m ^ 2 + 16 * (2 * d) ^ 2) := by ring
    _ = (m ^ 2 + n ^ 2) * (m ^ 2 + 16 * n ^ 2) := by rw [← hn_eq]
    _ = p ^ 2 * q ^ 2 := by rw [h1, h2]
    _ = (p * q) ^ 2 := by ring

private lemma from_A12_helper {m n p q B : ℕ} (hm : 0 < m) (hn : 0 < n) (hp : 0 < p) (hq : 0 < q)
    (hcop_mn : Nat.Coprime m n) (hm_odd : m % 2 = 1) (hn_odd : n % 2 = 1) (hne : m ≠ n)
    (h1 : 4 * m ^ 2 + n ^ 2 = 5 * p ^ 2) (h2 : m ^ 2 + 4 * n ^ 2 = 5 * q ^ 2)
    (hlt : 9 * min m n < B) :
    ∃ c d w : ℕ, 0 < c ∧ 0 < d ∧ 0 < w ∧ Nat.Coprime c d ∧ (c, d) ≠ (4, 1) ∧
      (c ^ 2 + 4 * d ^ 2) * (c ^ 2 + 64 * d ^ 2) = w ^ 2 ∧ 9 * d < B := by
  suffices ∀ {M D P Q : ℕ}, 0 < M → 0 < D → 0 < P → 0 < Q →
      Nat.Coprime M D → M % 2 = 1 → D % 2 = 1 → M ≠ D →
      4 * M ^ 2 + D ^ 2 = 5 * P ^ 2 → M ^ 2 + 4 * D ^ 2 = 5 * Q ^ 2 →
      9 * D < B →
      ∃ c d w : ℕ, 0 < c ∧ 0 < d ∧ 0 < w ∧ Nat.Coprime c d ∧ (c, d) ≠ (4, 1) ∧
        (c ^ 2 + 4 * d ^ 2) * (c ^ 2 + 64 * d ^ 2) = w ^ 2 ∧ 9 * d < B by
    by_cases hle : m ≤ n
    · exact this hn hm hq hp hcop_mn.symm hn_odd hm_odd hne.symm (by linarith) (by linarith)
        (by simpa [min_eq_left hle] using hlt)
    · exact this hm hn hp hq hcop_mn hm_odd hn_odd hne h1 h2 (by simpa [min_eq_right (le_of_not_ge hle)] using hlt)
  intro M D P Q hM hD hP hQ hcop_MD hM_odd hD_odd hne' h1' h2' hlt'
  have hcop_4D : Nat.Coprime (4 * M) D := by
    have h4D : Nat.Coprime 4 D := by
      have : Nat.Coprime 2 D := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
      simpa using this.pow_left 2
    exact h4D.mul_left hcop_MD
  have hne41 : (4 * M, D) ≠ (4, 1) := by
    intro h
    have h1_ := congrArg Prod.fst h
    have h2_ := congrArg Prod.snd h
    omega
  refine ⟨4 * M, D, 40 * P * Q, by positivity, hD, by positivity, hcop_4D, hne41, ?_, hlt'⟩
  calc ((4 * M) ^ 2 + 4 * D ^ 2) * ((4 * M) ^ 2 + 64 * D ^ 2)
      = 64 * (4 * M ^ 2 + D ^ 2) * (M ^ 2 + 4 * D ^ 2) := by ring
    _ = 64 * (5 * P ^ 2) * (5 * Q ^ 2) := by rw [h1', h2']
    _ = (40 * P * Q) ^ 2 := by ring

private lemma eqA_neg_to_Eprime {u s a b : ℕ} (hu : 0 < u) (hs : 0 < s) (ha_pos : 0 < a) (hb_pos : 0 < b)
    (hcop : Nat.Coprime u s) (hgcd_ba : Nat.gcd b a ∣ 4)
    (hx1_z : (u : ℤ) ^ 2 - 9 * (s : ℤ) ^ 2 = -(a : ℤ) ^ 2)
    (hx2_z : (u : ℤ) ^ 2 - 25 * (s : ℤ) ^ 2 = -(b : ℤ) ^ 2) :
    ∃ c d w : ℕ, 0 < c ∧ 0 < d ∧ 0 < w ∧ Nat.Coprime c d ∧ (c, d) ≠ (4, 1) ∧
      (c ^ 2 + 4 * d ^ 2) * (c ^ 2 + 64 * d ^ 2) = w ^ 2 ∧ 9 * d < u + s := by
  have hba_eq : b ^ 2 - a ^ 2 = 16 * s ^ 2 := by
    have hz : (b : ℤ) ^ 2 - (a : ℤ) ^ 2 = 16 * (s : ℤ) ^ 2 := by linarith
    have hle : a ^ 2 ≤ b ^ 2 := by
      have hnn : (0 : ℤ) ≤ 16 * (s : ℤ) ^ 2 := by positivity
      zify; linarith
    zify [hle]; linarith
  have hpar_s : b % 2 = 0 → s % 2 = 1 := by
    intro hb_ev
    by_contra hs_ne
    have hs_ev : s % 2 = 0 := by omega
    have hu_ev : u % 2 = 0 := by
      have huz : (u : ℤ) ^ 2 = 25 * (s : ℤ) ^ 2 - (b : ℤ) ^ 2 := by linarith
      have hb2 : 2 ∣ b := by omega
      have hs2 : 2 ∣ s := by omega
      have : 2 ∣ u ^ 2 := by
        obtain ⟨b', hb'⟩ := hb2; obtain ⟨s', hs'⟩ := hs2
        have hu_nat : u ^ 2 + 4 * b' ^ 2 = 100 * s' ^ 2 := by
          zify; rw [huz, hb', hs']; push_cast; ring
        omega
      have : 2 ∣ u := Nat.Prime.dvd_of_dvd_pow Nat.prime_two this
      omega
    have := Nat.dvd_gcd (show 2 ∣ u by omega) (show 2 ∣ s by omega)
    rw [hcop.gcd_eq_one] at this; omega
  rcases factor_diff_sq_16 hb_pos ha_pos hs hba_eq hgcd_ba hpar_s with
    ⟨m, n, hm, hn, hcop_mn, hm_odd, hs_eq, _, ha_cases⟩ |
    ⟨m, n, hm, hn, hcop_mn, hm_odd, hn_odd, hs_eq, hmn_gt, _, ha_eq⟩
  · -- A-1.1: (m^2 - n^2)(16*n^2 - m^2) = u^2
    have ha_sq : (a : ℤ) ^ 2 = ((m : ℤ) ^ 2 - 4 * (n : ℤ) ^ 2) ^ 2 := by
      rcases ha_cases with h | h
      · have hz : (a : ℤ) = (m : ℤ) ^ 2 - 4 * (n : ℤ) ^ 2 := by zify at h; linarith
        rw [hz]
      · have hz : (a : ℤ) = -((m : ℤ) ^ 2 - 4 * (n : ℤ) ^ 2) := by zify at h; linarith
        rw [hz]; ring
    have hu_eq_z : ((m : ℤ) ^ 2 - (n : ℤ) ^ 2) * (16 * (n : ℤ) ^ 2 - (m : ℤ) ^ 2) = (u : ℤ) ^ 2 := by
      have huz : (u : ℤ) ^ 2 = 9 * (s : ℤ) ^ 2 - (a : ℤ) ^ 2 := by linarith
      rw [huz, ha_sq, hs_eq]; push_cast; ring
    have hpos1 : 0 < (m : ℤ) ^ 2 - (n : ℤ) ^ 2 ∧ 0 < 16 * (n : ℤ) ^ 2 - (m : ℤ) ^ 2 := by
      have hsum : ((m : ℤ) ^ 2 - (n : ℤ) ^ 2) + (16 * (n : ℤ) ^ 2 - (m : ℤ) ^ 2) = 15 * (n : ℤ) ^ 2 := by ring
      have hpos_sum : 0 < 15 * (n : ℤ) ^ 2 := by positivity
      have hu2_pos : 0 < (u : ℤ) ^ 2 := by positivity
      have hmul_pos : 0 < ((m : ℤ) ^ 2 - (n : ℤ) ^ 2) * (16 * (n : ℤ) ^ 2 - (m : ℤ) ^ 2) := hu_eq_z ▸ hu2_pos
      rcases mul_pos_iff.mp hmul_pos with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, h2⟩
      · linarith
    have hn_lt_m : n ^ 2 < m ^ 2 := by zify; linarith
    have hm_lt_16n : m ^ 2 < 16 * n ^ 2 := by zify; linarith
    have hu_eq : (m ^ 2 - n ^ 2) * (16 * n ^ 2 - m ^ 2) = u ^ 2 := by
      zify [hn_lt_m.le, hm_lt_16n.le]; exact hu_eq_z
    have hgcd15 : Nat.gcd (m ^ 2 - n ^ 2) (16 * n ^ 2 - m ^ 2) ∣ 15 := by
      have h1 := Nat.gcd_dvd_left (m ^ 2 - n ^ 2) (16 * n ^ 2 - m ^ 2)
      have h2 := Nat.gcd_dvd_right (m ^ 2 - n ^ 2) (16 * n ^ 2 - m ^ 2)
      have h15n : Nat.gcd (m ^ 2 - n ^ 2) (16 * n ^ 2 - m ^ 2) ∣ 15 * n ^ 2 := by
        have : 15 * n ^ 2 = (m ^ 2 - n ^ 2) + (16 * n ^ 2 - m ^ 2) := by omega
        rw [this]; exact dvd_add h1 h2
      have h15m : Nat.gcd (m ^ 2 - n ^ 2) (16 * n ^ 2 - m ^ 2) ∣ 15 * m ^ 2 := by
        have : 15 * m ^ 2 = 16 * (m ^ 2 - n ^ 2) + (16 * n ^ 2 - m ^ 2) := by omega
        rw [this]; exact dvd_add (dvd_mul_of_dvd_right h1 16) h2
      have h15g := Nat.dvd_gcd h15m h15n
      rw [Nat.gcd_mul_left, ((hcop_mn.pow_left 2).pow_right 2).gcd_eq_one, mul_one] at h15g
      exact h15g
    obtain ⟨d0, p, q, hd0_pos, hp, hq, _, h1, h2, hd0_eq⟩ :=
      nat_mul_eq_sq_factor (by omega) (by omega) hu_eq
    have hd0_15 := nat_sqfree_part_15_exact hd0_pos (hd0_eq ▸ hgcd15)
    have h1z : (m : ℤ) ^ 2 - (n : ℤ) ^ 2 = (d0 : ℤ) * (p : ℤ) ^ 2 := by
      zify [hn_lt_m.le] at h1; exact h1
    have h2z : 16 * (n : ℤ) ^ 2 - (m : ℤ) ^ 2 = (d0 : ℤ) * (q : ℤ) ^ 2 := by
      zify [hm_lt_16n.le] at h2; exact h2
    have hd0_eq15 := Am11_d_eq_fifteen hd0_15 hm_odd h2z
    subst hd0_eq15
    have hA11_1 : q ^ 2 + p ^ 2 = n ^ 2 := by push_cast at h1z h2z; zify; linarith
    have hA11_2 : q ^ 2 + 16 * p ^ 2 = m ^ 2 := by push_cast at h1z h2z; zify; linarith
    have hq_odd : q % 2 = 1 := by
      have hm2 := congrArg (Nat.cast (R := ZMod 2)) hA11_2
      push_cast at hm2
      have h16 : (16 : ZMod 2) = 0 := by decide
      rw [h16, zero_mul, add_zero] at hm2
      have h3 : ∀ x y : ZMod 2, x ^ 2 = y ^ 2 → x.val = y.val := by decide
      have h4 := h3 (q : ZMod 2) (m : ZMod 2) hm2
      simp only [ZMod.val_natCast] at h4; omega
    have hp_even : p % 2 = 0 := (A11_d_eq_one (Or.inl rfl) hq_odd (by simpa using hA11_1) (by simpa using hA11_2)).2
    have hcop_qp : Nat.Coprime q p := by
      have h1' : Nat.gcd q p ∣ n := by
        have : (Nat.gcd q p) ^ 2 ∣ n ^ 2 := by
          rw [← hA11_1]
          exact dvd_add (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left q p) 2)
            (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right q p) 2)
        exact (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp this
      have h2' : Nat.gcd q p ∣ m := by
        have : (Nat.gcd q p) ^ 2 ∣ m ^ 2 := by
          rw [← hA11_2]
          exact dvd_add (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left q p) 2)
            (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right q p) 2) 16)
        exact (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp this
      have h3' := Nat.dvd_gcd h2' h1'
      rw [hcop_mn.gcd_eq_one] at h3'
      exact Nat.eq_one_of_dvd_one h3'
    have hlt : 9 * (p / 2) < u + s := by
      have hu_eq' : u = 15 * p * q :=
        Nat.pow_left_injective (by norm_num : 2 ≠ 0) (by
          dsimp only
          calc u ^ 2 = (m ^ 2 - n ^ 2) * (16 * n ^ 2 - m ^ 2) := hu_eq.symm
            _ = (15 * p ^ 2) * (15 * q ^ 2) := by rw [h1, h2]
            _ = (15 * p * q) ^ 2 := by ring)
      have h15p : 15 * p ≤ 15 * p * q := Nat.le_mul_of_pos_right (15 * p) hq
      omega
    exact from_A11_helper hq hp hn hm hcop_qp hq_odd hp_even hA11_1 hA11_2 hlt
  · -- A-1.2: (4*m^2 - n^2)(4*n^2 - m^2) = u^2
    have hu_eq_z : (4 * (m : ℤ) ^ 2 - (n : ℤ) ^ 2) * (4 * (n : ℤ) ^ 2 - (m : ℤ) ^ 2) = (u : ℤ) ^ 2 := by
      have huz : (u : ℤ) ^ 2 = 9 * (s : ℤ) ^ 2 - (a : ℤ) ^ 2 := by linarith
      have ha_z : (a : ℤ) = 2 * ((m : ℤ) ^ 2 - (n : ℤ) ^ 2) := by
        have : n ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hmn_gt.le 2
        zify [this] at ha_eq; exact ha_eq
      rw [huz, ha_z, hs_eq]; push_cast; ring
    have hpos1 : 0 < 4 * (m : ℤ) ^ 2 - (n : ℤ) ^ 2 ∧ 0 < 4 * (n : ℤ) ^ 2 - (m : ℤ) ^ 2 := by
      have hnm : (n : ℤ) ^ 2 < (m : ℤ) ^ 2 := by
        have := Nat.pow_lt_pow_left hmn_gt (by norm_num : 2 ≠ 0); exact_mod_cast this
      have h1 : 0 < 4 * (m : ℤ) ^ 2 - (n : ℤ) ^ 2 := by linarith
      have hu2_pos : 0 < (u : ℤ) ^ 2 := by positivity
      have hmul_pos : 0 < (4 * (m : ℤ) ^ 2 - (n : ℤ) ^ 2) * (4 * (n : ℤ) ^ 2 - (m : ℤ) ^ 2) := hu_eq_z ▸ hu2_pos
      exact ⟨h1, pos_of_mul_pos_right hmul_pos h1.le⟩
    have hn_lt_4m : n ^ 2 < 4 * m ^ 2 := by zify; linarith
    have hm_lt_4n : m ^ 2 < 4 * n ^ 2 := by zify; linarith
    have hu_eq : (4 * m ^ 2 - n ^ 2) * (4 * n ^ 2 - m ^ 2) = u ^ 2 := by
      zify [hn_lt_4m.le, hm_lt_4n.le]; exact hu_eq_z
    have hgcd15 : Nat.gcd (4 * m ^ 2 - n ^ 2) (4 * n ^ 2 - m ^ 2) ∣ 15 := by
      have h1 := Nat.gcd_dvd_left (4 * m ^ 2 - n ^ 2) (4 * n ^ 2 - m ^ 2)
      have h2 := Nat.gcd_dvd_right (4 * m ^ 2 - n ^ 2) (4 * n ^ 2 - m ^ 2)
      have h15m : Nat.gcd (4 * m ^ 2 - n ^ 2) (4 * n ^ 2 - m ^ 2) ∣ 15 * m ^ 2 := by
        have : 15 * m ^ 2 = 4 * (4 * m ^ 2 - n ^ 2) + (4 * n ^ 2 - m ^ 2) := by omega
        rw [this]; exact dvd_add (dvd_mul_of_dvd_right h1 4) h2
      have h15n : Nat.gcd (4 * m ^ 2 - n ^ 2) (4 * n ^ 2 - m ^ 2) ∣ 15 * n ^ 2 := by
        have : 15 * n ^ 2 = (4 * m ^ 2 - n ^ 2) + 4 * (4 * n ^ 2 - m ^ 2) := by omega
        rw [this]; exact dvd_add h1 (dvd_mul_of_dvd_right h2 4)
      have h15g := Nat.dvd_gcd h15m h15n
      rw [Nat.gcd_mul_left, ((hcop_mn.pow_left 2).pow_right 2).gcd_eq_one, mul_one] at h15g
      exact h15g
    obtain ⟨d0, p, q, hd0_pos, hp, hq, _, h1, h2, hd0_eq⟩ :=
      nat_mul_eq_sq_factor (by omega) (by omega) hu_eq
    have hd0_15 := nat_sqfree_part_15_exact hd0_pos (hd0_eq ▸ hgcd15)
    have h1z : 4 * (m : ℤ) ^ 2 - (n : ℤ) ^ 2 = (d0 : ℤ) * (p : ℤ) ^ 2 := by
      zify [hn_lt_4m.le] at h1; exact h1
    have hd0_3 := Am12_d_eq_three hd0_15 hm_odd hn_odd h1z
    subst hd0_3
    have hA12_1 : 4 * p ^ 2 + q ^ 2 = 5 * m ^ 2 := by zify [hn_lt_4m.le, hm_lt_4n.le] at h1 h2; linarith
    have hA12_2 : p ^ 2 + 4 * q ^ 2 = 5 * n ^ 2 := by zify [hn_lt_4m.le, hm_lt_4n.le] at h1 h2; linarith
    have hp_odd : p % 2 = 1 := by
      have hm2' := congrArg (Nat.cast (R := ZMod 2)) hA12_2
      push_cast at hm2'
      have h4 : (4 : ZMod 2) = 0 := by decide
      have h5 : (5 : ZMod 2) = 1 := by decide
      rw [h4, h5, zero_mul, add_zero, one_mul] at hm2'
      have h3 : ∀ x y : ZMod 2, x ^ 2 = y ^ 2 → x.val = y.val := by decide
      have hp_odd' := h3 (p : ZMod 2) (n : ZMod 2) hm2'
      simp only [ZMod.val_natCast] at hp_odd'; omega
    have hq_odd : q % 2 = 1 := by
      have hm2 := congrArg (Nat.cast (R := ZMod 2)) hA12_1
      push_cast at hm2
      have h4 : (4 : ZMod 2) = 0 := by decide
      have h5 : (5 : ZMod 2) = 1 := by decide
      rw [h4, h5, zero_mul, zero_add, one_mul] at hm2
      have h3 : ∀ x y : ZMod 2, x ^ 2 = y ^ 2 → x.val = y.val := by decide
      have hq_odd' := h3 (q : ZMod 2) (m : ZMod 2) hm2
      simp only [ZMod.val_natCast] at hq_odd'; omega
    have hpq_ne : p ≠ q := by
      intro heq_pq; subst heq_pq
      have : m ^ 2 = n ^ 2 := by omega
      have : m = n := Nat.pow_left_injective (by norm_num : 2 ≠ 0) this
      omega
    have hcop_pq : Nat.Coprime p q := by
      by_contra hnc
      have hgt : 1 < Nat.gcd p q := by
        have hpos := Nat.gcd_pos_of_pos_left q hp
        unfold Nat.Coprime at hnc; omega
      obtain ⟨r, hr, hrdvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd p q ≠ 1)
      have hrp : r ∣ p := dvd_trans hrdvd (Nat.gcd_dvd_left p q)
      have hrq : r ∣ q := dvd_trans hrdvd (Nat.gcd_dvd_right p q)
      have hrm : r ∣ 5 * m ^ 2 := by
        rw [← hA12_1]; exact dvd_add (dvd_mul_of_dvd_right (dvd_pow hrp (by norm_num)) 4) (dvd_pow hrq (by norm_num))
      have hrn : r ∣ 5 * n ^ 2 := by
        rw [← hA12_2]; exact dvd_add (dvd_pow hrp (by norm_num)) (dvd_mul_of_dvd_right (dvd_pow hrq (by norm_num)) 4)
      by_cases hr5 : r = 5
      · subst hr5
        have h25m : 25 ∣ 5 * m ^ 2 := by
          rw [← hA12_1]
          exact dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hrp 2) 4) (pow_dvd_pow_of_dvd hrq 2)
        have h25n : 25 ∣ 5 * n ^ 2 := by
          rw [← hA12_2]
          exact dvd_add (pow_dvd_pow_of_dvd hrp 2) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hrq 2) 4)
        have h5m2 : 5 ∣ m ^ 2 := by obtain ⟨k, hk⟩ := h25m; exact ⟨k, by omega⟩
        have h5n2 : 5 ∣ n ^ 2 := by obtain ⟨k, hk⟩ := h25n; exact ⟨k, by omega⟩
        have h5m : 5 ∣ m := Nat.Prime.dvd_of_dvd_pow (by norm_num) h5m2
        have h5n : 5 ∣ n := Nat.Prime.dvd_of_dvd_pow (by norm_num) h5n2
        have := Nat.dvd_gcd h5m h5n; rw [hcop_mn.gcd_eq_one] at this; omega
      · have hrm' : r ∣ m := hr.dvd_of_dvd_pow ((hr.dvd_mul.mp hrm).resolve_left (fun h => hr5 (by
          have := Nat.le_of_dvd (by norm_num) h; have := hr.two_le; interval_cases r <;> omega)))
        have hrn' : r ∣ n := hr.dvd_of_dvd_pow ((hr.dvd_mul.mp hrn).resolve_left (fun h => hr5 (by
          have := Nat.le_of_dvd (by norm_num) h; have := hr.two_le; interval_cases r <;> omega)))
        have := Nat.dvd_gcd hrm' hrn'; rw [hcop_mn.gcd_eq_one] at this; exact hr.not_dvd_one this
    have hlt : 9 * min p q < u + s := by
      have hu_eq' : u = 3 * p * q :=
        Nat.pow_left_injective (by norm_num : 2 ≠ 0) (by
          dsimp only
          calc u ^ 2 = (4 * m ^ 2 - n ^ 2) * (4 * n ^ 2 - m ^ 2) := hu_eq.symm
            _ = (3 * p ^ 2) * (3 * q ^ 2) := by rw [h1, h2]
            _ = (3 * p * q) ^ 2 := by ring)
      have hmax : 3 ≤ max p q := by omega
      have : 9 * min p q ≤ 3 * p * q := by
        rcases le_total p q with hle | hle
        · rw [min_eq_left hle]; rw [max_eq_right hle] at hmax
          have : 3 * p * 3 ≤ 3 * p * q := Nat.mul_le_mul_left (3 * p) hmax; omega
        · rw [min_eq_right hle]; rw [max_eq_left hle] at hmax
          have : 3 * 3 * q ≤ 3 * p * q := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 3 hmax); omega
      omega
    exact from_A12_helper hp hq hm hn hcop_pq hp_odd hq_odd hpq_ne hA12_1 hA12_2 hlt

/-- **Step 1 (`eqA_to_Eprime`)**: From a nontrivial solution `(u, s, v)` of Equation A,
produce a nontrivial solution `(c, d, w)` of `E'` with `9 * d < u + s`. -/
private lemma eqA_to_Eprime {u s v : ℕ} (hu : 0 < u) (hs : 0 < s) (hv : 0 < v)
    (hcop : Nat.Coprime u s)
    (heq : ((u : ℤ) ^ 2 - 9 * (s : ℤ) ^ 2) * ((u : ℤ) ^ 2 - 25 * (s : ℤ) ^ 2) = (v : ℤ) ^ 2) :
    ∃ c d w : ℕ, 0 < c ∧ 0 < d ∧ 0 < w ∧ Nat.Coprime c d ∧ (c, d) ≠ (4, 1) ∧
      (c ^ 2 + 4 * d ^ 2) * (c ^ 2 + 64 * d ^ 2) = w ^ 2 ∧ 9 * d < u + s := by
  set x1 : ℤ := (u : ℤ) ^ 2 - 9 * (s : ℤ) ^ 2
  set x2 : ℤ := (u : ℤ) ^ 2 - 25 * (s : ℤ) ^ 2
  have hx1_ne : x1 ≠ 0 := by intro h; rw [h, zero_mul] at heq; nlinarith
  have hx2_ne : x2 ≠ 0 := by intro h; rw [h, mul_zero] at heq; nlinarith
  -- Same sign since x1 * x2 = v^2 > 0
  have hsame : (0 < x1 ∧ 0 < x2) ∨ (x1 < 0 ∧ x2 < 0) := by
    rcases lt_or_gt_of_ne hx1_ne with h1 | h1
    · right; refine ⟨h1, ?_⟩; nlinarith
    · left; refine ⟨h1, ?_⟩; nlinarith
  -- gcd(|x1|, |x2|) | 16
  have hgcd16 : Nat.gcd x1.natAbs x2.natAbs ∣ 16 := by
    have h1 : (Nat.gcd x1.natAbs x2.natAbs : ℤ) ∣ x1 := Int.gcd_dvd_left x1 x2
    have h2 : (Nat.gcd x1.natAbs x2.natAbs : ℤ) ∣ x2 := Int.gcd_dvd_right x1 x2
    have h16s : (Nat.gcd x1.natAbs x2.natAbs : ℤ) ∣ 16 * (s : ℤ) ^ 2 := by
      have : 16 * (s : ℤ) ^ 2 = x1 - x2 := by ring
      rw [this]; exact dvd_sub h1 h2
    have h16u : (Nat.gcd x1.natAbs x2.natAbs : ℤ) ∣ 16 * (u : ℤ) ^ 2 := by
      have : 16 * (u : ℤ) ^ 2 = 25 * x1 - 9 * x2 := by ring
      rw [this]; exact dvd_sub (dvd_mul_of_dvd_right h1 25) (dvd_mul_of_dvd_right h2 9)
    have h16sn : Nat.gcd x1.natAbs x2.natAbs ∣ 16 * s ^ 2 := by
      exact Int.ofNat_dvd.mp (by simpa using h16s)
    have h16un : Nat.gcd x1.natAbs x2.natAbs ∣ 16 * u ^ 2 := by
      exact Int.ofNat_dvd.mp (by simpa using h16u)
    have h16g : Nat.gcd x1.natAbs x2.natAbs ∣ Nat.gcd (16 * u ^ 2) (16 * s ^ 2) :=
      Nat.dvd_gcd h16un h16sn
    rw [Nat.gcd_mul_left] at h16g
    have hcop2 : Nat.Coprime (u ^ 2) (s ^ 2) := (hcop.pow_left 2).pow_right 2
    rw [hcop2.gcd_eq_one, mul_one] at h16g
    exact h16g
  -- Factor |x1| * |x2| = v^2
  have hmul_abs : x1.natAbs * x2.natAbs = v ^ 2 := by
    rw [← Int.natAbs_mul, heq, Int.natAbs_pow, Int.natAbs_natCast]
  obtain ⟨g, a0, b0, hg_pos, ha0_pos, hb0_pos, hcop_ab0, hx1_eq, hx2_eq, hg_eq⟩ :=
    nat_mul_eq_sq_factor (Int.natAbs_pos.mpr hx1_ne) (Int.natAbs_pos.mpr hx2_ne) hmul_abs
  have hgdvd16 : g ∣ 16 := hg_eq ▸ hgcd16
  obtain ⟨k, z, hk, hgk, hz_pos⟩ := nat_sqfree_part_16 hg_pos hgdvd16
  set a := z * a0
  set b := z * b0
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  have hx1_abs : x1.natAbs = k * a ^ 2 := by rw [hx1_eq, hgk]; ring
  have hx2_abs : x2.natAbs = k * b ^ 2 := by rw [hx2_eq, hgk]; ring
  -- Now split on signs (Case A1 vs Case A-1)
  rcases hsame with ⟨hx1_pos, hx2_pos⟩ | ⟨hx1_neg, hx2_neg⟩
  · -- Case A1: x1 > 0, x2 > 0
    have hx1_z : (u : ℤ) ^ 2 - 9 * (s : ℤ) ^ 2 = (k : ℤ) * (a : ℤ) ^ 2 := by
      have h1 := Int.natAbs_of_nonneg hx1_pos.le
      dsimp only [x1] at h1
      have h2 : (x1.natAbs : ℤ) = (k : ℤ) * (a : ℤ) ^ 2 := by exact_mod_cast hx1_abs
      linarith
    have hx2_z : (u : ℤ) ^ 2 - 25 * (s : ℤ) ^ 2 = (k : ℤ) * (b : ℤ) ^ 2 := by
      have h1 := Int.natAbs_of_nonneg hx2_pos.le
      dsimp only [x2] at h1
      have h2 : (x2.natAbs : ℤ) = (k : ℤ) * (b : ℤ) ^ 2 := by exact_mod_cast hx2_abs
      linarith
    rcases hk with rfl | rfl
    swap
    · exfalso; exact no_k2_EqA (Or.inl rfl) hcop hx1_z hx2_z
    -- k = 1: u^2 - 9s^2 = a^2, u^2 - 25s^2 = b^2 => a^2 - b^2 = 16 s^2
    have hab_eq : a ^ 2 - b ^ 2 = 16 * s ^ 2 := by
      have hz : (a : ℤ) ^ 2 - (b : ℤ) ^ 2 = 16 * (s : ℤ) ^ 2 := by
        simp only [Nat.cast_one, one_mul] at hx1_z hx2_z; linarith
      have hle : b ^ 2 ≤ a ^ 2 := by zify; nlinarith
      zify [hle]; linarith
    have hgcd_ab : Nat.gcd a b ∣ 4 := by
      have hg_eq' : g = z ^ 2 := by simpa using hgk
      have hzd : z ^ 2 ∣ 16 := hg_eq' ▸ hgdvd16
      have hcop_ab : Nat.gcd a b = z := by
        show Nat.gcd (z * a0) (z * b0) = z
        rw [Nat.gcd_mul_left, hcop_ab0.gcd_eq_one, mul_one]
      rw [hcop_ab]
      exact (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp (by simpa using hzd)
    have hpar_s : a % 2 = 0 → s % 2 = 1 := by
      intro ha_ev
      by_contra hs_ne
      have hs_ev : s % 2 = 0 := by omega
      have hu_ev : u % 2 = 0 := by
        have huz : (u : ℤ) ^ 2 = (a : ℤ) ^ 2 + 9 * (s : ℤ) ^ 2 := by
          simp only [Nat.cast_one, one_mul] at hx1_z; linarith
        have ha2 : 2 ∣ a := by omega
        have hs2 : 2 ∣ s := by omega
        have : 2 ∣ u ^ 2 := by
          obtain ⟨a', ha'⟩ := ha2; obtain ⟨s', hs'⟩ := hs2
          have hu_nat : u ^ 2 = 4 * a' ^ 2 + 36 * s' ^ 2 := by
            zify; rw [huz, ha', hs']; push_cast; ring
          omega
        have : 2 ∣ u := Nat.Prime.dvd_of_dvd_pow Nat.prime_two this
        omega
      have := Nat.dvd_gcd (show 2 ∣ u by omega) (show 2 ∣ s by omega)
      rw [hcop.gcd_eq_one] at this; omega
    rcases factor_diff_sq_16 ha_pos hb_pos hs hab_eq hgcd_ab hpar_s with
      ⟨m, n, hm, hn, hcop_mn, hm_odd, hs_eq, ha_eq, _⟩ |
      ⟨m, n, hm, hn, hcop_mn, hm_odd, hn_odd, hs_eq, hmn_gt, ha_eq, _⟩
    · -- A1.1: (m^2 + n^2)(m^2 + 16 n^2) = u^2
      have hu_eq : (m ^ 2 + n ^ 2) * (m ^ 2 + 16 * n ^ 2) = u ^ 2 := by
        have huz : (u : ℤ) ^ 2 = (a : ℤ) ^ 2 + 9 * (s : ℤ) ^ 2 := by
          simp only [Nat.cast_one, one_mul] at hx1_z; linarith
        zify; rw [huz, ha_eq, hs_eq]; push_cast; ring
      have hgcd15 : Nat.gcd (m ^ 2 + n ^ 2) (m ^ 2 + 16 * n ^ 2) ∣ 15 := by
        have h1 := Nat.gcd_dvd_left (m ^ 2 + n ^ 2) (m ^ 2 + 16 * n ^ 2)
        have h2 := Nat.gcd_dvd_right (m ^ 2 + n ^ 2) (m ^ 2 + 16 * n ^ 2)
        have h15n : Nat.gcd (m ^ 2 + n ^ 2) (m ^ 2 + 16 * n ^ 2) ∣ 15 * n ^ 2 := by
          have : 15 * n ^ 2 = (m ^ 2 + 16 * n ^ 2) - (m ^ 2 + n ^ 2) := by omega
          rw [this]; exact Nat.dvd_sub h2 h1
        have h15m : Nat.gcd (m ^ 2 + n ^ 2) (m ^ 2 + 16 * n ^ 2) ∣ 15 * m ^ 2 := by
          have : 15 * m ^ 2 = 16 * (m ^ 2 + n ^ 2) - (m ^ 2 + 16 * n ^ 2) := by omega
          rw [this]; exact Nat.dvd_sub (dvd_mul_of_dvd_right h1 16) h2
        have h15g := Nat.dvd_gcd h15m h15n
        rw [Nat.gcd_mul_left, ((hcop_mn.pow_left 2).pow_right 2).gcd_eq_one, mul_one] at h15g
        exact h15g
      obtain ⟨d0, p, q, hd0_pos, hp, hq, _, h1, h2, hd0_eq⟩ :=
        nat_mul_eq_sq_factor (by positivity) (by positivity) hu_eq
      have hd0_15 := nat_sqfree_part_15_exact hd0_pos (hd0_eq ▸ hgcd15)
      obtain ⟨rfl, hn_even⟩ := A11_d_eq_one hd0_15 hm_odd h1 h2
      simp only [one_mul] at h1 h2
      have hlt : 9 * (n / 2) < u + s := by
        have hm2 : 0 < m ^ 2 := by positivity
        have hp_gt : n < p := by
          by_contra hle; push Not at hle
          have := Nat.pow_le_pow_left hle 2; omega
        have hq_gt : 4 * n < q := by
          by_contra hle; push Not at hle
          have hsq : q ^ 2 ≤ (4 * n) ^ 2 := Nat.pow_le_pow_left hle 2
          have : (4 * n) ^ 2 = 16 * n ^ 2 := by ring
          omega
        have hu_pq : u = p * q :=
          Nat.pow_left_injective (by norm_num : 2 ≠ 0) (by dsimp only; rw [mul_pow, ← h1, ← h2, hu_eq])
        have hmul_gt : n * (4 * n) < p * q := Nat.mul_lt_mul'' hp_gt hq_gt
        have hn2 : 2 ≤ n := by omega
        have h8 : 2 * (4 * n) ≤ n * (4 * n) := Nat.mul_le_mul_right (4 * n) hn2
        omega
      exact from_A11_helper hm hn hp hq hcop_mn hm_odd hn_even h1 h2 hlt
    · -- A1.2: (4*m^2 + n^2)(m^2 + 4*n^2) = u^2
      have hu_eq : (4 * m ^ 2 + n ^ 2) * (m ^ 2 + 4 * n ^ 2) = u ^ 2 := by
        have huz : (u : ℤ) ^ 2 = (a : ℤ) ^ 2 + 9 * (s : ℤ) ^ 2 := by
          simp only [Nat.cast_one, one_mul] at hx1_z; linarith
        zify; rw [huz, ha_eq, hs_eq]; push_cast; ring
      have hgcd15 : Nat.gcd (4 * m ^ 2 + n ^ 2) (m ^ 2 + 4 * n ^ 2) ∣ 15 := by
        have h1 := Nat.gcd_dvd_left (4 * m ^ 2 + n ^ 2) (m ^ 2 + 4 * n ^ 2)
        have h2 := Nat.gcd_dvd_right (4 * m ^ 2 + n ^ 2) (m ^ 2 + 4 * n ^ 2)
        have h15m : Nat.gcd (4 * m ^ 2 + n ^ 2) (m ^ 2 + 4 * n ^ 2) ∣ 15 * m ^ 2 := by
          have : 15 * m ^ 2 = 4 * (4 * m ^ 2 + n ^ 2) - (m ^ 2 + 4 * n ^ 2) := by omega
          rw [this]; exact Nat.dvd_sub (dvd_mul_of_dvd_right h1 4) h2
        have h15n : Nat.gcd (4 * m ^ 2 + n ^ 2) (m ^ 2 + 4 * n ^ 2) ∣ 15 * n ^ 2 := by
          have : 15 * n ^ 2 = 4 * (m ^ 2 + 4 * n ^ 2) - (4 * m ^ 2 + n ^ 2) := by omega
          rw [this]; exact Nat.dvd_sub (dvd_mul_of_dvd_right h2 4) h1
        have h15g := Nat.dvd_gcd h15m h15n
        rw [Nat.gcd_mul_left, ((hcop_mn.pow_left 2).pow_right 2).gcd_eq_one, mul_one] at h15g
        exact h15g
      obtain ⟨d0, p, q, hd0_pos, hp, hq, _, h1, h2, hd0_eq⟩ :=
        nat_mul_eq_sq_factor (by positivity) (by positivity) hu_eq
      have hd0_15 := nat_sqfree_part_15_exact hd0_pos (hd0_eq ▸ hgcd15)
      have hd0_5 := A12_d_eq_five hd0_15 hm_odd hn_odd h1
      subst hd0_5
      have hlt : 9 * min m n < u + s := by
        have hmin : min m n = n := min_eq_right hmn_gt.le
        rw [hmin]
        have hm3 : 3 ≤ m := by omega
        have hm2 : 9 ≤ m ^ 2 := by
          have := Nat.pow_le_pow_left hm3 2; norm_num at this; exact this
        have hu2 : (9 * n) ^ 2 < u ^ 2 := by
          have h1' : u ^ 2 = 4 * m ^ 4 + 17 * m ^ 2 * n ^ 2 + 4 * n ^ 4 := by rw [← hu_eq]; ring
          have h2' : 17 * 9 * n ^ 2 ≤ 17 * m ^ 2 * n ^ 2 :=
            Nat.mul_le_mul_right (n ^ 2) (Nat.mul_le_mul_left 17 hm2)
          have h3' : (9 * n) ^ 2 = 81 * n ^ 2 := by ring
          have h4' : 0 < 4 * n ^ 4 := by positivity
          omega
        by_contra hle; push Not at hle
        have := Nat.pow_le_pow_left (by omega : u ≤ 9 * n) 2; omega
      exact from_A12_helper hm hn hp hq hcop_mn hm_odd hn_odd hmn_gt.ne' h1 h2 hlt
  · -- Case A-1: x1 < 0, x2 < 0
    have hx1_z : (u : ℤ) ^ 2 - 9 * (s : ℤ) ^ 2 = -(k : ℤ) * (a : ℤ) ^ 2 := by
      have h1 := Int.ofNat_natAbs_of_nonpos hx1_neg.le
      dsimp only [x1] at h1
      have h2 : (x1.natAbs : ℤ) = (k : ℤ) * (a : ℤ) ^ 2 := by exact_mod_cast hx1_abs
      linarith
    have hx2_z : (u : ℤ) ^ 2 - 25 * (s : ℤ) ^ 2 = -(k : ℤ) * (b : ℤ) ^ 2 := by
      have h1 := Int.ofNat_natAbs_of_nonpos hx2_neg.le
      dsimp only [x2] at h1
      have h2 : (x2.natAbs : ℤ) = (k : ℤ) * (b : ℤ) ^ 2 := by exact_mod_cast hx2_abs
      linarith
    rcases hk with rfl | rfl
    swap
    · exfalso; exact no_k2_EqA (Or.inr rfl) hcop hx1_z hx2_z
    have hgcd_ba : Nat.gcd b a ∣ 4 := by
      rw [Nat.gcd_comm]
      have hg_eq' : g = z ^ 2 := by simpa using hgk
      have hzd : z ^ 2 ∣ 16 := hg_eq' ▸ hgdvd16
      have hcop_ab : Nat.gcd a b = z := by
        show Nat.gcd (z * a0) (z * b0) = z
        rw [Nat.gcd_mul_left, hcop_ab0.gcd_eq_one, mul_one]
      rw [hcop_ab]
      exact (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp (by simpa using hzd)
    exact eqA_neg_to_Eprime hu hs ha_pos hb_pos hcop hgcd_ba
      (by simpa using hx1_z) (by simpa using hx2_z)

/-- **Helper (`eqB_to_eqA_pair`)**: Given a solution `(u, s, v)` of Equation B with `u ≠ s` and
`u ≠ 3*s`, construct `(U, S, V)` solving Equation A from `(v + σ * 4*u*s, u^2 - s^2)`. -/
private lemma eqB_to_eqA_from_sign {u s v : ℕ} (hu : 0 < u) (hs : 0 < s) (hv : 0 < v)
    (heq : (5 * (u : ℤ) ^ 2 - 9 * (s : ℤ) ^ 2) * ((u : ℤ) ^ 2 - 5 * (s : ℤ) ^ 2) = (v : ℤ) ^ 2)
    (hne1 : u ≠ s) (hne3 : u ≠ 3 * s) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    let U0 : ℕ := ((v : ℤ) + σ * 4 * (u : ℤ) * (s : ℤ)).natAbs
    let S0 : ℕ := ((u : ℤ) ^ 2 - (s : ℤ) ^ 2).natAbs
    let g := Nat.gcd U0 S0
    0 < U0 ∧ 0 < S0 ∧
    ∃ V : ℕ, 0 < V ∧ Nat.Coprime (U0 / g) (S0 / g) ∧
      (((U0 / g : ℕ) : ℤ) ^ 2 - 9 * ((S0 / g : ℕ) : ℤ) ^ 2) *
      (((U0 / g : ℕ) : ℤ) ^ 2 - 25 * ((S0 / g : ℕ) : ℤ) ^ 2) = (V : ℤ) ^ 2 := by
  intro U0 S0 g
  have hS0_ne : (u : ℤ) ^ 2 - (s : ℤ) ^ 2 ≠ 0 := by
    intro h
    have : (u : ℤ) = (s : ℤ) ∨ (u : ℤ) = -(s : ℤ) := sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith)
    omega
  have hU0_ne : (v : ℤ) + σ * 4 * (u : ℤ) * (s : ℤ) ≠ 0 := by
    intro h
    have hvsq : (v : ℤ) ^ 2 = 16 * (u : ℤ) ^ 2 * (s : ℤ) ^ 2 := by
      rcases hσ with rfl | rfl <;> nlinarith
    have hfac : 5 * ((u : ℤ) ^ 2 - (s : ℤ) ^ 2) * ((u : ℤ) ^ 2 - 9 * (s : ℤ) ^ 2) = 0 := by
      nlinarith
    have h1 : (u : ℤ) ^ 2 - 9 * (s : ℤ) ^ 2 = 0 := by
      rcases mul_eq_zero.mp hfac with h' | h'
      · rcases mul_eq_zero.mp h' with h'' | h''
        · norm_num at h''
        · exact absurd h'' hS0_ne
      · exact h'
    have : (u : ℤ) = 3 * (s : ℤ) ∨ (u : ℤ) = -(3 * (s : ℤ)) :=
      sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith)
    omega
  have hU0_pos : 0 < U0 := Int.natAbs_pos.mpr hU0_ne
  have hS0_pos : 0 < S0 := Int.natAbs_pos.mpr hS0_ne
  refine ⟨hU0_pos, hS0_pos, ?_⟩
  set V0z : ℤ := 4 * (2 * (s : ℤ) * (u : ℤ) * (7 * (s : ℤ) ^ 2 - 3 * (u : ℤ) ^ 2) +
    σ * ((s : ℤ) ^ 2 + (u : ℤ) ^ 2) * (v : ℤ))
  have hid : (((U0 : ℤ) ^ 2 - 9 * (S0 : ℤ) ^ 2) * ((U0 : ℤ) ^ 2 - 25 * (S0 : ℤ) ^ 2)) = V0z ^ 2 := by
    have hU2 : (U0 : ℤ) ^ 2 = ((v : ℤ) + σ * 4 * (u : ℤ) * (s : ℤ)) ^ 2 := Int.natAbs_sq _
    have hS2 : (S0 : ℤ) ^ 2 = ((u : ℤ) ^ 2 - (s : ℤ) ^ 2) ^ 2 := Int.natAbs_sq _
    rw [hU2, hS2]
    rcases hσ with rfl | rfl
    · linear_combination (5 * (s : ℤ) ^ 4 - 98 * (s : ℤ) ^ 2 * (u : ℤ) ^ 2 -
        16 * (s : ℤ) * (u : ℤ) * (v : ℤ) + 45 * (u : ℤ) ^ 4 - (v : ℤ) ^ 2) * heq
    · linear_combination (5 * (s : ℤ) ^ 4 - 98 * (s : ℤ) ^ 2 * (u : ℤ) ^ 2 +
        16 * (s : ℤ) * (u : ℤ) * (v : ℤ) + 45 * (u : ℤ) ^ 4 - (v : ℤ) ^ 2) * heq
  have hV0_ne : V0z ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hid
    have hU2 : (U0 : ℤ) ^ 2 = ((v : ℤ) + σ * 4 * (u : ℤ) * (s : ℤ)) ^ 2 := Int.natAbs_sq _
    have hS2 : (S0 : ℤ) ^ 2 = ((u : ℤ) ^ 2 - (s : ℤ) ^ 2) ^ 2 := Int.natAbs_sq _
    rw [hU2, hS2] at hid
    rcases mul_eq_zero.mp hid with h1 | h2
    · have hf : 9 * (s : ℤ) ^ 4 - (u : ℤ) ^ 4 + σ * 2 * (u : ℤ) * (s : ℤ) * (v : ℤ) = 0 := by
        have h4 : 4 * (9 * (s : ℤ) ^ 4 - (u : ℤ) ^ 4 + σ * 2 * (u : ℤ) * (s : ℤ) * (v : ℤ)) = 0 := by
          rcases hσ with rfl | rfl <;> linear_combination h1 + heq
        linarith
      have hsq : (9 * (s : ℤ) ^ 4 - (u : ℤ) ^ 4) ^ 2 - 4 * (u : ℤ) ^ 2 * (s : ℤ) ^ 2 * (v : ℤ) ^ 2 = 0 := by
        rcases hσ with rfl | rfl
        · linear_combination (9 * (s : ℤ) ^ 4 - (u : ℤ) ^ 4 - 2 * (u : ℤ) * (s : ℤ) * (v : ℤ)) * hf
        · linear_combination (9 * (s : ℤ) ^ 4 - (u : ℤ) ^ 4 + 2 * (u : ℤ) * (s : ℤ) * (v : ℤ)) * hf
      have hzero : ((s : ℤ) - (u : ℤ)) ^ 2 * ((s : ℤ) + (u : ℤ)) ^ 2 *
          (3 * (s : ℤ) - (u : ℤ)) ^ 2 * (3 * (s : ℤ) + (u : ℤ)) ^ 2 = 0 := by
        linear_combination hsq - 4 * (u : ℤ) ^ 2 * (s : ℤ) ^ 2 * heq
      have hne_s_u : (s : ℤ) - (u : ℤ) ≠ 0 := by omega
      have hne_spu : (s : ℤ) + (u : ℤ) ≠ 0 := by omega
      have hne_3s_u : 3 * (s : ℤ) - (u : ℤ) ≠ 0 := by omega
      have hne_3spu : 3 * (s : ℤ) + (u : ℤ) ≠ 0 := by omega
      have : ((s : ℤ) - (u : ℤ)) ^ 2 * ((s : ℤ) + (u : ℤ)) ^ 2 *
          (3 * (s : ℤ) - (u : ℤ)) ^ 2 * (3 * (s : ℤ) + (u : ℤ)) ^ 2 ≠ 0 := by positivity
      exact this hzero
    · have hf : 5 * (s : ℤ) ^ 4 + 8 * (s : ℤ) ^ 2 * (u : ℤ) ^ 2 - 5 * (u : ℤ) ^ 4 +
          σ * 2 * (u : ℤ) * (s : ℤ) * (v : ℤ) = 0 := by
        have h4 : 4 * (5 * (s : ℤ) ^ 4 + 8 * (s : ℤ) ^ 2 * (u : ℤ) ^ 2 - 5 * (u : ℤ) ^ 4 +
            σ * 2 * (u : ℤ) * (s : ℤ) * (v : ℤ)) = 0 := by
          rcases hσ with rfl | rfl <;> linear_combination h2 + heq
        linarith
      have hsq : (5 * (s : ℤ) ^ 4 + 8 * (s : ℤ) ^ 2 * (u : ℤ) ^ 2 - 5 * (u : ℤ) ^ 4) ^ 2 -
          4 * (u : ℤ) ^ 2 * (s : ℤ) ^ 2 * (v : ℤ) ^ 2 = 0 := by
        rcases hσ with rfl | rfl
        · linear_combination (5 * (s : ℤ) ^ 4 + 8 * (s : ℤ) ^ 2 * (u : ℤ) ^ 2 - 5 * (u : ℤ) ^ 4 -
            2 * (u : ℤ) * (s : ℤ) * (v : ℤ)) * hf
        · linear_combination (5 * (s : ℤ) ^ 4 + 8 * (s : ℤ) ^ 2 * (u : ℤ) ^ 2 - 5 * (u : ℤ) ^ 4 +
            2 * (u : ℤ) * (s : ℤ) * (v : ℤ)) * hf
      have hzero : 25 * ((s : ℤ) - (u : ℤ)) ^ 4 * ((s : ℤ) + (u : ℤ)) ^ 4 = 0 := by
        linear_combination hsq - 4 * (u : ℤ) ^ 2 * (s : ℤ) ^ 2 * heq
      have hne_s_u : (s : ℤ) - (u : ℤ) ≠ 0 := by omega
      have hne_spu : (s : ℤ) + (u : ℤ) ≠ 0 := by omega
      have : 25 * ((s : ℤ) - (u : ℤ)) ^ 4 * ((s : ℤ) + (u : ℤ)) ^ 4 ≠ 0 := by positivity
      exact this hzero
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left S0 hU0_pos
  have hU_eq : U0 = g * (U0 / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left U0 S0)).symm
  have hS_eq : S0 = g * (S0 / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right U0 S0)).symm
  have hcop' : Nat.Coprime (U0 / g) (S0 / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  have hU_z : (U0 : ℤ) = (g : ℤ) * ((U0 / g : ℕ) : ℤ) := by exact_mod_cast hU_eq
  have hS_z : (S0 : ℤ) = (g : ℤ) * ((S0 / g : ℕ) : ℤ) := by exact_mod_cast hS_eq
  have hg2_dvd : (g : ℤ) ^ 2 ∣ V0z := by
    have h4 : (g : ℤ) ^ 4 ∣ V0z ^ 2 := by
      rw [← hid, hU_z, hS_z]
      refine ⟨(((U0 / g : ℕ) : ℤ) ^ 2 - 9 * ((S0 / g : ℕ) : ℤ) ^ 2) *
        (((U0 / g : ℕ) : ℤ) ^ 2 - 25 * ((S0 / g : ℕ) : ℤ) ^ 2), ?_⟩
      ring
    have h4n : (g ^ 2) ^ 2 ∣ V0z.natAbs ^ 2 := by
      have : ((g ^ 2) ^ 2 : ℕ) = ((g : ℤ) ^ 4).natAbs := by
        rw [Int.natAbs_pow, Int.natAbs_natCast]; ring
      rw [this, ← Int.natAbs_pow]
      exact Int.natAbs_dvd_natAbs.mpr h4
    have h2n : g ^ 2 ∣ V0z.natAbs := (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp h4n
    exact Int.ofNat_dvd_left.mpr (by simpa using h2n)
  obtain ⟨Vz, hVz⟩ := hg2_dvd
  have hVz_ne : Vz ≠ 0 := by intro h; rw [h, mul_zero] at hVz; exact hV0_ne hVz
  refine ⟨Vz.natAbs, Int.natAbs_pos.mpr hVz_ne, hcop', ?_⟩
  have hcancel : (g : ℤ) ^ 4 * ((((U0 / g : ℕ) : ℤ) ^ 2 - 9 * ((S0 / g : ℕ) : ℤ) ^ 2) *
      (((U0 / g : ℕ) : ℤ) ^ 2 - 25 * ((S0 / g : ℕ) : ℤ) ^ 2)) = (g : ℤ) ^ 4 * (Vz.natAbs : ℤ) ^ 2 := by
    calc (g : ℤ) ^ 4 * ((((U0 / g : ℕ) : ℤ) ^ 2 - 9 * ((S0 / g : ℕ) : ℤ) ^ 2) *
          (((U0 / g : ℕ) : ℤ) ^ 2 - 25 * ((S0 / g : ℕ) : ℤ) ^ 2))
        = ((U0 : ℤ) ^ 2 - 9 * (S0 : ℤ) ^ 2) * ((U0 : ℤ) ^ 2 - 25 * (S0 : ℤ) ^ 2) := by
            rw [hU_z, hS_z]; ring
      _ = V0z ^ 2 := hid
      _ = ((g : ℤ) ^ 2 * Vz) ^ 2 := by rw [hVz]
      _ = (g : ℤ) ^ 4 * Vz ^ 2 := by ring
      _ = (g : ℤ) ^ 4 * (Vz.natAbs : ℤ) ^ 2 := by rw [Int.natAbs_sq]
  exact mul_left_cancel₀ (by positivity : (g : ℤ) ^ 4 ≠ 0) hcancel

private lemma int_lt_of_sq_lt_sq {x y : ℤ} (h : x ^ 2 < y ^ 2) (hy : 0 ≤ y) : x < y := by
  nlinarith

private lemma eqB_U10_bounds {u1 s1 v1 : ℕ} (hu1_pos : 0 < u1) (hs1_pos : 0 < s1) (hv1_pos : 0 < v1)
    (heqB : (5 * (u1 : ℤ) ^ 2 - 9 * (s1 : ℤ) ^ 2) * ((u1 : ℤ) ^ 2 - 5 * (s1 : ℤ) ^ 2) = (v1 : ℤ) ^ 2)
    (hu1_sq_lt : 5 * u1 ^ 2 < 9 * s1 ^ 2) (hu1_ne_s1 : u1 ≠ s1) :
    let U10 : ℕ := ((v1 : ℤ) + (-1) * 4 * (u1 : ℤ) * (s1 : ℤ)).natAbs
    let S0 : ℕ := ((u1 : ℤ) ^ 2 - (s1 : ℤ) ^ 2).natAbs
    5 * S0 < U10 ∧ U10 < 7 * S0 := by
  intro U10 S0
  have hprod_vs : ((v1 : ℤ) - 4 * (u1 : ℤ) * (s1 : ℤ)) * ((v1 : ℤ) + 4 * (u1 : ℤ) * (s1 : ℤ)) =
      5 * ((s1 : ℤ) ^ 2 - (u1 : ℤ) ^ 2) * (9 * (s1 : ℤ) ^ 2 - (u1 : ℤ) ^ 2) := by
    linear_combination -heqB
  have h9su : (0 : ℤ) < 9 * (s1 : ℤ) ^ 2 - (u1 : ℤ) ^ 2 := by
    have h1 : (5 : ℤ) * (u1 : ℤ) ^ 2 < 9 * (s1 : ℤ) ^ 2 := by exact_mod_cast hu1_sq_lt
    have h2 : (0 : ℤ) ≤ (u1 : ℤ) ^ 2 := sq_nonneg _
    linarith
  constructor
  · have hdiff : (v1 : ℤ) ^ 2 - (5 * (s1 : ℤ) ^ 2 + 4 * (u1 : ℤ) * (s1 : ℤ) - 5 * (u1 : ℤ) ^ 2) ^ 2 =
        20 * ((s1 : ℤ) - (u1 : ℤ)) ^ 3 * ((s1 : ℤ) + (u1 : ℤ)) := by
      linear_combination -heqB
    by_cases hlt_us : u1 < s1
    · have hsu : (0 : ℤ) < (s1 : ℤ) - (u1 : ℤ) := by omega
      have hsq_su : (0 : ℤ) < (s1 : ℤ) ^ 2 - (u1 : ℤ) ^ 2 := by
        have := Nat.pow_lt_pow_left hlt_us (by norm_num : 2 ≠ 0); zify at this; linarith
      have hv_gt : 4 * (u1 : ℤ) * (s1 : ℤ) < (v1 : ℤ) := by
        have hpos_m : 0 < ((v1 : ℤ) - 4 * (u1 : ℤ) * (s1 : ℤ)) * ((v1 : ℤ) + 4 * (u1 : ℤ) * (s1 : ℤ)) := by
          rw [hprod_vs]; positivity
        have hpos_p : 0 < (v1 : ℤ) + 4 * (u1 : ℤ) * (s1 : ℤ) := by positivity
        linarith [pos_of_mul_pos_left hpos_m hpos_p.le]
      have hv_gt5 : 5 * (s1 : ℤ) ^ 2 + 4 * (u1 : ℤ) * (s1 : ℤ) - 5 * (u1 : ℤ) ^ 2 < (v1 : ℤ) := by
        have hpos_d : 0 < 20 * ((s1 : ℤ) - (u1 : ℤ)) ^ 3 * ((s1 : ℤ) + (u1 : ℤ)) := by positivity
        exact int_lt_of_sq_lt_sq (by linarith) (by positivity)
      have hU10z : (U10 : ℤ) = (v1 : ℤ) - 4 * (u1 : ℤ) * (s1 : ℤ) := by
        have hnn : 0 ≤ (v1 : ℤ) + (-1) * 4 * (u1 : ℤ) * (s1 : ℤ) := by linarith
        have h1 := Int.natAbs_of_nonneg hnn
        dsimp only [U10]; linarith
      have hS0z : (S0 : ℤ) = (s1 : ℤ) ^ 2 - (u1 : ℤ) ^ 2 := by
        have := Int.ofNat_natAbs_of_nonpos (by linarith : (u1 : ℤ) ^ 2 - (s1 : ℤ) ^ 2 ≤ 0)
        linarith
      zify; linarith
    · have hgt_us : s1 < u1 := by omega
      have hus : (0 : ℤ) < (u1 : ℤ) - (s1 : ℤ) := by omega
      have hsq_us : (0 : ℤ) < (u1 : ℤ) ^ 2 - (s1 : ℤ) ^ 2 := by
        have := Nat.pow_lt_pow_left hgt_us (by norm_num : 2 ≠ 0); zify at this; linarith
      have hv_lt : (v1 : ℤ) < 4 * (u1 : ℤ) * (s1 : ℤ) := by
        have hneg_r : 5 * ((s1 : ℤ) ^ 2 - (u1 : ℤ) ^ 2) * (9 * (s1 : ℤ) ^ 2 - (u1 : ℤ) ^ 2) < 0 := by
          have : 0 < 5 * ((u1 : ℤ) ^ 2 - (s1 : ℤ) ^ 2) * (9 * (s1 : ℤ) ^ 2 - (u1 : ℤ) ^ 2) := by positivity
          linarith
        have hneg_m : ((v1 : ℤ) - 4 * (u1 : ℤ) * (s1 : ℤ)) * ((v1 : ℤ) + 4 * (u1 : ℤ) * (s1 : ℤ)) < 0 :=
          hprod_vs ▸ hneg_r
        have hpos_p : 0 < (v1 : ℤ) + 4 * (u1 : ℤ) * (s1 : ℤ) := by positivity
        rcases mul_neg_iff.mp hneg_m with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
      have hpos_lhs : 0 < 5 * (s1 : ℤ) ^ 2 + 4 * (u1 : ℤ) * (s1 : ℤ) - 5 * (u1 : ℤ) ^ 2 := by
        have h1 : (5 : ℤ) * (u1 : ℤ) ^ 2 < 9 * (s1 : ℤ) ^ 2 := by exact_mod_cast hu1_sq_lt
        have h2 : (s1 : ℤ) ^ 2 < (u1 : ℤ) * (s1 : ℤ) := by
          have : s1 * s1 < u1 * s1 := Nat.mul_lt_mul_of_pos_right hgt_us hs1_pos
          zify at this; linarith
        linarith
      have hv_lt5 : (v1 : ℤ) < 5 * (s1 : ℤ) ^ 2 + 4 * (u1 : ℤ) * (s1 : ℤ) - 5 * (u1 : ℤ) ^ 2 := by
        have hneg_d : 20 * ((s1 : ℤ) - (u1 : ℤ)) ^ 3 * ((s1 : ℤ) + (u1 : ℤ)) < 0 := by
          have h1 : 0 < 20 * ((u1 : ℤ) - (s1 : ℤ)) ^ 3 * ((s1 : ℤ) + (u1 : ℤ)) := by positivity
          have h2 : 20 * ((s1 : ℤ) - (u1 : ℤ)) ^ 3 * ((s1 : ℤ) + (u1 : ℤ)) =
              -(20 * ((u1 : ℤ) - (s1 : ℤ)) ^ 3 * ((s1 : ℤ) + (u1 : ℤ))) := by ring
          linarith
        exact int_lt_of_sq_lt_sq (by linarith) hpos_lhs.le
      have hU10z : (U10 : ℤ) = 4 * (u1 : ℤ) * (s1 : ℤ) - (v1 : ℤ) := by
        have : (v1 : ℤ) + (-1) * 4 * (u1 : ℤ) * (s1 : ℤ) ≤ 0 := by linarith
        have := Int.ofNat_natAbs_of_nonpos this
        linarith
      have hS0z : (S0 : ℤ) = (u1 : ℤ) ^ 2 - (s1 : ℤ) ^ 2 :=
        Int.natAbs_of_nonneg hsq_us.le
      zify; linarith
  · have hdiff : (7 * (s1 : ℤ) ^ 2 + 4 * (u1 : ℤ) * (s1 : ℤ) - 7 * (u1 : ℤ) ^ 2) ^ 2 - (v1 : ℤ) ^ 2 =
        4 * ((s1 : ℤ) - (u1 : ℤ)) * ((s1 : ℤ) + (u1 : ℤ)) *
          ((s1 : ℤ) ^ 2 + 14 * (s1 : ℤ) * (u1 : ℤ) - 11 * (u1 : ℤ) ^ 2) := by
      linear_combination heqB
    by_cases hlt_us : u1 < s1
    · have hsu : (0 : ℤ) < (s1 : ℤ) - (u1 : ℤ) := by omega
      have hsq_su : (0 : ℤ) < (s1 : ℤ) ^ 2 - (u1 : ℤ) ^ 2 := by
        have := Nat.pow_lt_pow_left hlt_us (by norm_num : 2 ≠ 0); zify at this; linarith
      have hv_gt : 4 * (u1 : ℤ) * (s1 : ℤ) < (v1 : ℤ) := by
        have hpos_m : 0 < ((v1 : ℤ) - 4 * (u1 : ℤ) * (s1 : ℤ)) * ((v1 : ℤ) + 4 * (u1 : ℤ) * (s1 : ℤ)) := by
          rw [hprod_vs]; positivity
        have hpos_p : 0 < (v1 : ℤ) + 4 * (u1 : ℤ) * (s1 : ℤ) := by positivity
        linarith [pos_of_mul_pos_left hpos_m hpos_p.le]
      have hpos_q : 0 < (s1 : ℤ) ^ 2 + 14 * (s1 : ℤ) * (u1 : ℤ) - 11 * (u1 : ℤ) ^ 2 := by
        have h1 : (u1 : ℤ) ^ 2 < (s1 : ℤ) * (u1 : ℤ) := by
          have : u1 * u1 < s1 * u1 := Nat.mul_lt_mul_of_pos_right hlt_us hu1_pos
          zify at this; linarith
        linarith [sq_nonneg (s1 : ℤ), sq_nonneg (u1 : ℤ)]
      have hpos_lhs : 0 < 7 * (s1 : ℤ) ^ 2 + 4 * (u1 : ℤ) * (s1 : ℤ) - 7 * (u1 : ℤ) ^ 2 := by
        have : (0 : ℤ) < 4 * (u1 : ℤ) * (s1 : ℤ) := by positivity
        linarith
      have hpos_d : 0 < 4 * ((s1 : ℤ) - (u1 : ℤ)) * ((s1 : ℤ) + (u1 : ℤ)) *
          ((s1 : ℤ) ^ 2 + 14 * (s1 : ℤ) * (u1 : ℤ) - 11 * (u1 : ℤ) ^ 2) := by positivity
      have hv_lt7 : (v1 : ℤ) < 7 * (s1 : ℤ) ^ 2 + 4 * (u1 : ℤ) * (s1 : ℤ) - 7 * (u1 : ℤ) ^ 2 :=
        int_lt_of_sq_lt_sq (by linarith) hpos_lhs.le
      have hU10z : (U10 : ℤ) = (v1 : ℤ) - 4 * (u1 : ℤ) * (s1 : ℤ) := by
        have hnn : 0 ≤ (v1 : ℤ) + (-1) * 4 * (u1 : ℤ) * (s1 : ℤ) := by linarith
        have h1 := Int.natAbs_of_nonneg hnn
        dsimp only [U10]; linarith
      have hS0z : (S0 : ℤ) = (s1 : ℤ) ^ 2 - (u1 : ℤ) ^ 2 := by
        have := Int.ofNat_natAbs_of_nonpos (by linarith : (u1 : ℤ) ^ 2 - (s1 : ℤ) ^ 2 ≤ 0); linarith
      zify; linarith
    · have hgt_us : s1 < u1 := by omega
      have hsq_us : (0 : ℤ) < (u1 : ℤ) ^ 2 - (s1 : ℤ) ^ 2 := by
        have := Nat.pow_lt_pow_left hgt_us (by norm_num : 2 ≠ 0); zify at this; linarith
      have hv_lt : (v1 : ℤ) < 4 * (u1 : ℤ) * (s1 : ℤ) := by
        have hneg_r : 5 * ((s1 : ℤ) ^ 2 - (u1 : ℤ) ^ 2) * (9 * (s1 : ℤ) ^ 2 - (u1 : ℤ) ^ 2) < 0 := by
          have : 0 < 5 * ((u1 : ℤ) ^ 2 - (s1 : ℤ) ^ 2) * (9 * (s1 : ℤ) ^ 2 - (u1 : ℤ) ^ 2) := by positivity
          linarith
        have hneg_m : ((v1 : ℤ) - 4 * (u1 : ℤ) * (s1 : ℤ)) * ((v1 : ℤ) + 4 * (u1 : ℤ) * (s1 : ℤ)) < 0 :=
          hprod_vs ▸ hneg_r
        have hpos_p : 0 < (v1 : ℤ) + 4 * (u1 : ℤ) * (s1 : ℤ) := by positivity
        rcases mul_neg_iff.mp hneg_m with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
      have hU10z : (U10 : ℤ) = 4 * (u1 : ℤ) * (s1 : ℤ) - (v1 : ℤ) := by
        have : (v1 : ℤ) + (-1) * 4 * (u1 : ℤ) * (s1 : ℤ) ≤ 0 := by linarith
        have := Int.ofNat_natAbs_of_nonpos this; linarith
      have hS0z : (S0 : ℤ) = (u1 : ℤ) ^ 2 - (s1 : ℤ) ^ 2 :=
        Int.natAbs_of_nonneg hsq_us.le
      have hv_gt7 : 7 * (s1 : ℤ) ^ 2 + 4 * (u1 : ℤ) * (s1 : ℤ) - 7 * (u1 : ℤ) ^ 2 < (v1 : ℤ) := by
        by_cases hsign : 7 * (s1 : ℤ) ^ 2 + 4 * (u1 : ℤ) * (s1 : ℤ) - 7 * (u1 : ℤ) ^ 2 ≤ 0
        · linarith
        · push Not at hsign
          have h3u : 3 * (u1 : ℤ) ≤ 4 * (s1 : ℤ) := by
            by_contra hlt3
            push Not at hlt3
            have h1 : 0 < (3 * (u1 : ℤ) - 4 * (s1 : ℤ)) * (21 * (u1 : ℤ) + 16 * (s1 : ℤ)) := by positivity
            have h2 : 9 * (7 * (s1 : ℤ) ^ 2 + 4 * (u1 : ℤ) * (s1 : ℤ) - 7 * (u1 : ℤ) ^ 2) =
                -(3 * (u1 : ℤ) - 4 * (s1 : ℤ)) * (21 * (u1 : ℤ) + 16 * (s1 : ℤ)) - (s1 : ℤ) ^ 2 := by ring
            have h3 : (0 : ℤ) ≤ (s1 : ℤ) ^ 2 := sq_nonneg _
            linarith
          have hpos_q : 0 < (s1 : ℤ) ^ 2 + 14 * (s1 : ℤ) * (u1 : ℤ) - 11 * (u1 : ℤ) ^ 2 := by
            have h1 : 0 ≤ 4 * (s1 : ℤ) - 3 * (u1 : ℤ) := by linarith
            have h2 : 0 ≤ 11 * (u1 : ℤ) - 3 * (s1 : ℤ) := by omega
            have h3 : 0 ≤ 3 * (4 * (s1 : ℤ) - 3 * (u1 : ℤ)) * (11 * (u1 : ℤ) - 3 * (s1 : ℤ)) := by positivity
            have h4 : 0 ≤ 11 * (s1 : ℤ) * (4 * (s1 : ℤ) - 3 * (u1 : ℤ)) := by positivity
            have h5 : (0 : ℤ) < (s1 : ℤ) ^ 2 := by positivity
            have h6 : 9 * ((s1 : ℤ) ^ 2 + 14 * (s1 : ℤ) * (u1 : ℤ) - 11 * (u1 : ℤ) ^ 2) =
                3 * (4 * (s1 : ℤ) - 3 * (u1 : ℤ)) * (11 * (u1 : ℤ) - 3 * (s1 : ℤ)) +
                11 * (s1 : ℤ) * (4 * (s1 : ℤ) - 3 * (u1 : ℤ)) + (s1 : ℤ) ^ 2 := by ring
            linarith
          have hneg_d : 4 * ((s1 : ℤ) - (u1 : ℤ)) * ((s1 : ℤ) + (u1 : ℤ)) *
              ((s1 : ℤ) ^ 2 + 14 * (s1 : ℤ) * (u1 : ℤ) - 11 * (u1 : ℤ) ^ 2) < 0 := by
            have : (0 : ℤ) < (u1 : ℤ) - (s1 : ℤ) := by omega
            have h1 : 0 < 4 * ((u1 : ℤ) - (s1 : ℤ)) * ((s1 : ℤ) + (u1 : ℤ)) *
                ((s1 : ℤ) ^ 2 + 14 * (s1 : ℤ) * (u1 : ℤ) - 11 * (u1 : ℤ) ^ 2) := by positivity
            linarith
          exact int_lt_of_sq_lt_sq (by linarith) (by positivity)
      zify; linarith

/-- **Helper (`eqB_small_to_eqA_small`)**: Given a solution `(u1, s1, v1)` of Equation B with
`5 * u1^2 < 9 * s1^2` and `u1 ≠ s1`, produce a solution `(U, S, V)` of Equation A with `U + S ≤ 9 * s1`. -/
private lemma eqB_small_to_eqA_small {u1 s1 v1 : ℕ} (hu1_pos : 0 < u1) (hs1_pos : 0 < s1) (hv1_pos : 0 < v1)
    (heqB : (5 * (u1 : ℤ) ^ 2 - 9 * (s1 : ℤ) ^ 2) * ((u1 : ℤ) ^ 2 - 5 * (s1 : ℤ) ^ 2) = (v1 : ℤ) ^ 2)
    (hu1_sq_lt : 5 * u1 ^ 2 < 9 * s1 ^ 2) (hu1_ne_s1 : u1 ≠ s1) :
    ∃ U S V : ℕ, 0 < U ∧ 0 < S ∧ 0 < V ∧ Nat.Coprime U S ∧
      ((U : ℤ) ^ 2 - 9 * (S : ℤ) ^ 2) * ((U : ℤ) ^ 2 - 25 * (S : ℤ) ^ 2) = (V : ℤ) ^ 2 ∧
      U + S ≤ 9 * s1 := by
  have hu1_ne_3s1 : u1 ≠ 3 * s1 := by
    intro h; rw [h] at hu1_sq_lt
    have : 5 * (3 * s1) ^ 2 = 45 * s1 ^ 2 := by ring
    have : 0 < s1 ^ 2 := by positivity
    omega
  obtain ⟨hU10_pos, hS0_pos, V1, hV1_pos, hcop1, heqA1⟩ :=
    eqB_to_eqA_from_sign hu1_pos hs1_pos hv1_pos heqB hu1_ne_s1 hu1_ne_3s1 (-1) (Or.inr rfl)
  obtain ⟨hU20_pos, _, V2, hV2_pos, hcop2, heqA2⟩ :=
    eqB_to_eqA_from_sign hu1_pos hs1_pos hv1_pos heqB hu1_ne_s1 hu1_ne_3s1 1 (Or.inl rfl)
  set U10 : ℕ := ((v1 : ℤ) + (-1) * 4 * (u1 : ℤ) * (s1 : ℤ)).natAbs
  set U20 : ℕ := ((v1 : ℤ) + 1 * 4 * (u1 : ℤ) * (s1 : ℤ)).natAbs
  set S0 : ℕ := ((u1 : ℤ) ^ 2 - (s1 : ℤ) ^ 2).natAbs
  set g1 := Nat.gcd U10 S0
  set g2 := Nat.gcd U20 S0
  set U1 := U10 / g1
  set S1 := S0 / g1
  set U2 := U20 / g2
  set S2 := S0 / g2
  have hg1_pos : 0 < g1 := Nat.gcd_pos_of_pos_left S0 hU10_pos
  have hg2_pos : 0 < g2 := Nat.gcd_pos_of_pos_left S0 hU20_pos
  have hU1_pos : 0 < U1 := Nat.div_pos (Nat.le_of_dvd hU10_pos (Nat.gcd_dvd_left _ _)) hg1_pos
  have hS1_pos : 0 < S1 := Nat.div_pos (Nat.le_of_dvd hS0_pos (Nat.gcd_dvd_right _ _)) hg1_pos
  have hU2_pos : 0 < U2 := Nat.div_pos (Nat.le_of_dvd hU20_pos (Nat.gcd_dvd_left _ _)) hg2_pos
  have hS2_pos : 0 < S2 := Nat.div_pos (Nat.le_of_dvd hS0_pos (Nat.gcd_dvd_right _ _)) hg2_pos
  have hprod_vs : ((v1 : ℤ) - 4 * (u1 : ℤ) * (s1 : ℤ)) * ((v1 : ℤ) + 4 * (u1 : ℤ) * (s1 : ℤ)) =
      5 * ((s1 : ℤ) ^ 2 - (u1 : ℤ) ^ 2) * (9 * (s1 : ℤ) ^ 2 - (u1 : ℤ) ^ 2) := by
    linear_combination -heqB
  have h9su : (0 : ℤ) < 9 * (s1 : ℤ) ^ 2 - (u1 : ℤ) ^ 2 := by
    have h1 : (5 : ℤ) * (u1 : ℤ) ^ 2 < 9 * (s1 : ℤ) ^ 2 := by exact_mod_cast hu1_sq_lt
    have h2 : (0 : ℤ) ≤ (u1 : ℤ) ^ 2 := sq_nonneg _
    linarith
  obtain ⟨h5S0_lt, hU10_lt_7S0⟩ := eqB_U10_bounds hu1_pos hs1_pos hv1_pos heqB hu1_sq_lt hu1_ne_s1
  change 5 * S0 < U10 at h5S0_lt
  change U10 < 7 * S0 at hU10_lt_7S0
  have h5S1_lt : 5 * S1 < U1 := by
    have h1 : g1 * U1 = U10 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have h2 : g1 * S1 = S0 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have : g1 * (5 * S1) < g1 * U1 := by rw [h1]; linarith
    exact Nat.lt_of_mul_lt_mul_left this
  have hU1_lt_7S1 : U1 < 7 * S1 := by
    have h1 : g1 * U1 = U10 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have h2 : g1 * S1 = S0 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have : g1 * U1 < g1 * (7 * S1) := by rw [h1]; linarith
    exact Nat.lt_of_mul_lt_mul_left this
  by_cases hU1_le : U1 ≤ 7 * s1
  · refine ⟨U1, S1, V1, hU1_pos, hS1_pos, hV1_pos, hcop1, heqA1, ?_⟩
    omega
  · have hle9 : u1 ^ 2 ≤ 9 * s1 ^ 2 := by omega
    have hU10_mul : U10 * U20 = 5 * S0 * (9 * s1 ^ 2 - u1 ^ 2) := by
      have h1 := congrArg Int.natAbs hprod_vs
      simp only [Int.natAbs_mul] at h1
      have hU10' : ((v1 : ℤ) - 4 * (u1 : ℤ) * (s1 : ℤ)).natAbs = U10 := by
        dsimp [U10]; congr 1; ring
      have hU20' : ((v1 : ℤ) + 4 * (u1 : ℤ) * (s1 : ℤ)).natAbs = U20 := by
        dsimp [U20]
      have hS0' : ((s1 : ℤ) ^ 2 - (u1 : ℤ) ^ 2).natAbs = S0 := by
        dsimp [S0]; rw [← Int.natAbs_neg]; congr 1; ring
      have h9' : (9 * (s1 : ℤ) ^ 2 - (u1 : ℤ) ^ 2).natAbs = 9 * s1 ^ 2 - u1 ^ 2 := by
        zify [hle9]; exact abs_of_nonneg h9su.le
      rw [hU10', hU20', hS0', h9'] at h1
      simpa using h1
    have hS0_dvd : S0 ∣ U10 * U20 := ⟨5 * (9 * s1 ^ 2 - u1 ^ 2), by linarith⟩
    have hS0_dvd_g : S0 ∣ g1 * g2 := by
      have := dvd_gcd_mul_gcd S0 U10 U20 hS0_dvd
      rwa [Nat.gcd_comm S0 U10, Nat.gcd_comm S0 U20] at this
    have hS0_le_g : S0 ≤ g1 * g2 := Nat.le_of_dvd (by positivity) hS0_dvd_g
    have hS1S2 : S1 * S2 ≤ S0 := by
      have h1 : g1 * S1 = S0 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
      have h2 : g2 * S2 = S0 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
      have h3 : (g1 * g2) * (S1 * S2) = S0 * S0 := by
        calc (g1 * g2) * (S1 * S2) = (g1 * S1) * (g2 * S2) := by ring
          _ = S0 * S0 := by rw [h1, h2]
      have h4 : S0 * (S1 * S2) ≤ S0 * S0 := by
        calc S0 * (S1 * S2) ≤ (g1 * g2) * (S1 * S2) := Nat.mul_le_mul_right _ hS0_le_g
          _ = S0 * S0 := h3
      exact Nat.le_of_mul_le_mul_left h4 hS0_pos
    have hU1U2 : U1 * U2 ≤ 5 * (9 * s1 ^ 2 - u1 ^ 2) := by
      have h1 : g1 * U1 = U10 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      have h2 : g2 * U2 = U20 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      have h3 : (g1 * g2) * (U1 * U2) = S0 * (5 * (9 * s1 ^ 2 - u1 ^ 2)) := by
        calc (g1 * g2) * (U1 * U2) = (g1 * U1) * (g2 * U2) := by ring
          _ = U10 * U20 := by rw [h1, h2]
          _ = 5 * S0 * (9 * s1 ^ 2 - u1 ^ 2) := hU10_mul
          _ = S0 * (5 * (9 * s1 ^ 2 - u1 ^ 2)) := by ring
      have h4 : S0 * (U1 * U2) ≤ S0 * (5 * (9 * s1 ^ 2 - u1 ^ 2)) := by
        calc S0 * (U1 * U2) ≤ (g1 * g2) * (U1 * U2) := Nat.mul_le_mul_right _ hS0_le_g
          _ = S0 * (5 * (9 * s1 ^ 2 - u1 ^ 2)) := h3
      exact Nat.le_of_mul_le_mul_left h4 hS0_pos
    have hS0_lt : S0 < s1 ^ 2 := by
      by_cases hle : u1 ≤ s1
      · have hle2 : u1 ^ 2 ≤ s1 ^ 2 := Nat.pow_le_pow_left hle 2
        have hS0eq : S0 = s1 ^ 2 - u1 ^ 2 := by
          have h1 := Int.ofNat_natAbs_of_nonpos (by zify at hle2; linarith : (u1 : ℤ) ^ 2 - (s1 : ℤ) ^ 2 ≤ 0)
          zify [hle2]; dsimp only [S0]; linarith
        have hu2 : 0 < u1 ^ 2 := by positivity
        omega
      · have hle2 : s1 ^ 2 ≤ u1 ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have hS0eq : S0 = u1 ^ 2 - s1 ^ 2 := by
          have h1 := Int.natAbs_of_nonneg (by zify at hle2; linarith : 0 ≤ (u1 : ℤ) ^ 2 - (s1 : ℤ) ^ 2)
          zify [hle2]; dsimp only [S0]; linarith
        omega
    have hS1_gt : s1 < S1 := by omega
    have hS2_lt : S2 < s1 := by
      have h1 : s1 * S2 < S1 * S2 := Nat.mul_lt_mul_of_pos_right hS1_gt hS2_pos
      have h2 : s1 * S2 < s1 * s1 := by rw [← sq]; omega
      exact Nat.lt_of_mul_lt_mul_left h2
    have hU2_lt : U2 < 7 * s1 := by
      have h1 : 7 * s1 < U1 := by omega
      have h2 : (7 * s1) * U2 < U1 * U2 := Nat.mul_lt_mul_of_pos_right h1 hU2_pos
      have h3 : U1 * U2 < 45 * s1 ^ 2 := by
        have hu2 : 0 < u1 ^ 2 := by positivity
        omega
      have h4 : (7 * s1) * U2 < (7 * s1) * (7 * s1) := by
        have : 45 * s1 ^ 2 ≤ (7 * s1) * (7 * s1) := by
          have : (7 * s1) * (7 * s1) = 49 * s1 ^ 2 := by ring
          omega
        omega
      exact Nat.lt_of_mul_lt_mul_left h4
    refine ⟨U2, S2, V2, hU2_pos, hS2_pos, hV2_pos, hcop2, heqA2, ?_⟩
    omega

/-- **Step 2 (`Eprime_to_eqA`)**: From a nontrivial solution `(c, d, w)` of `E'`,
produce a nontrivial solution `(U, S, V)` of Equation A with `U + S ≤ 9 * d`. -/
private lemma Eprime_to_eqA {c d w : ℕ} (hc : 0 < c) (hd : 0 < d) (hw : 0 < w)
    (hcop : Nat.Coprime c d) (hne41 : (c, d) ≠ (4, 1))
    (heq : (c ^ 2 + 4 * d ^ 2) * (c ^ 2 + 64 * d ^ 2) = w ^ 2) :
    ∃ U S V : ℕ, 0 < U ∧ 0 < S ∧ 0 < V ∧ Nat.Coprime U S ∧
      ((U : ℤ) ^ 2 - 9 * (S : ℤ) ^ 2) * ((U : ℤ) ^ 2 - 25 * (S : ℤ) ^ 2) = (V : ℤ) ^ 2 ∧
      U + S ≤ 9 * d := by
  have hw_lt : w < c ^ 2 + 34 * d ^ 2 := by
    have hsq : w ^ 2 < (c ^ 2 + 34 * d ^ 2) ^ 2 := by
      have : (c ^ 2 + 34 * d ^ 2) ^ 2 = (c ^ 2 + 4 * d ^ 2) * (c ^ 2 + 64 * d ^ 2) + 900 * d ^ 4 := by ring
      have hd4 : 0 < 900 * d ^ 4 := by positivity
      rw [this, heq]; omega
    by_contra hle; push Not at hle
    have := Nat.pow_le_pow_left hle 2; omega
  have hpar_cw : (c ^ 2 + 34 * d ^ 2 + w) % 2 = 0 ∧ (c ^ 2 + 34 * d ^ 2 - w) % 2 = 0 := by
    have hm2 := congrArg (Nat.cast (R := ZMod 2)) heq
    push_cast at hm2
    have h4 : (4 : ZMod 2) = 0 := by decide
    have h64 : (64 : ZMod 2) = 0 := by decide
    rw [h4, h64, zero_mul, add_zero] at hm2
    have hwc : ∀ x y : ZMod 2, x ^ 2 * x ^ 2 = y ^ 2 → x.val = y.val := by decide
    have hpar : c % 2 = w % 2 := by
      have := hwc (c : ZMod 2) (w : ZMod 2) hm2
      simpa [ZMod.val_natCast] using this
    have hc2 : (c ^ 2) % 2 = c % 2 := by
      rw [sq, Nat.mul_mod]
      have : c % 2 = 0 ∨ c % 2 = 1 := by omega
      rcases this with h | h <;> simp [h]
    omega
  set A := (c ^ 2 + 34 * d ^ 2 + w) / 2
  set B := (c ^ 2 + 34 * d ^ 2 - w) / 2
  have hA2 : 2 * A = c ^ 2 + 34 * d ^ 2 + w := by omega
  have hB2 : 2 * B = c ^ 2 + 34 * d ^ 2 - w := by omega
  have hB_pos : 0 < B := by omega
  have hA_gt_B : B < A := by omega
  have hAB : A * B = (15 * d ^ 2) ^ 2 := by
    have : (2 * A) * (2 * B) = 4 * (15 * d ^ 2) ^ 2 := by
      rw [hA2, hB2]
      zify [hw_lt.le]; zify at heq; linarith
    linarith
  have hA_add_B : A + B = c ^ 2 + 34 * d ^ 2 := by omega
  obtain ⟨g, r, t, hg_pos, hr_pos, ht_pos, hcop_rt, hA_eq, hB_eq, _⟩ :=
    nat_mul_eq_sq_factor (by omega) hB_pos hAB
  have hrt_lt : t < r := by
    have hsq : t ^ 2 < r ^ 2 := by
      by_contra hle; push Not at hle
      have : g * r ^ 2 ≤ g * t ^ 2 := Nat.mul_le_mul_left g hle
      omega
    by_contra hle; push Not at hle
    have := Nat.pow_le_pow_left hle 2; omega
  have hgrt : g * r * t = 15 * d ^ 2 :=
    Nat.pow_left_injective (by norm_num : 2 ≠ 0) (by
      dsimp only
      calc (g * r * t) ^ 2 = (g * r ^ 2) * (g * t ^ 2) := by ring
        _ = A * B := by rw [← hA_eq, ← hB_eq]
        _ = (15 * d ^ 2) ^ 2 := hAB)
  -- Now x_new' = 15 * t / r satisfies (15*t - 9*r)(15*t - 25*r) = 15*t * r * (c/d)^2,
  -- i.e. d^2 * (15*t - 9*r) * (15*t - 25*r) = 15 * t * r * c^2!
  have hkey_rt : (d : ℤ) ^ 2 * (15 * (t : ℤ) - 9 * (r : ℤ)) * (15 * (t : ℤ) - 25 * (r : ℤ)) =
      15 * (t : ℤ) * (r : ℤ) * (c : ℤ) ^ 2 := by
    have h1 : (g : ℤ) * (r : ℤ) ^ 2 + (g : ℤ) * (t : ℤ) ^ 2 = (c : ℤ) ^ 2 + 34 * (d : ℤ) ^ 2 := by
      zify at hA_add_B hA_eq hB_eq; linarith
    have h2 : (g : ℤ) * (r : ℤ) * (t : ℤ) = 15 * (d : ℤ) ^ 2 := by zify at hgrt; exact hgrt
    linear_combination 15 * (r : ℤ) * (t : ℤ) * h1 - (15 * (r : ℤ) ^ 2 + 15 * (t : ℤ) ^ 2) * h2
  -- Write x_new' = (g * t^2) / d^2 in lowest terms:
  set h0 := Nat.gcd (g * t ^ 2) (d ^ 2)
  set p_new := (g * t ^ 2) / h0
  set q_new := d ^ 2 / h0
  have hh0_pos : 0 < h0 := Nat.gcd_pos_of_pos_left (d ^ 2) (by positivity)
  have hp_new_pos : 0 < p_new := Nat.div_pos (Nat.le_of_dvd (by positivity) (Nat.gcd_dvd_left _ _)) hh0_pos
  have hq_new_pos : 0 < q_new := Nat.div_pos (Nat.le_of_dvd (by positivity) (Nat.gcd_dvd_right _ _)) hh0_pos
  have hcop_pq : Nat.Coprime p_new q_new := Nat.coprime_div_gcd_div_gcd hh0_pos
  have hpq_rel : p_new * d ^ 2 = q_new * (g * t ^ 2) := by
    have h1 : h0 * p_new = g * t ^ 2 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have h2 : h0 * q_new = d ^ 2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have : h0 * (p_new * d ^ 2) = h0 * (q_new * (g * t ^ 2)) := by
      calc h0 * (p_new * d ^ 2) = (h0 * p_new) * d ^ 2 := by ring
        _ = (g * t ^ 2) * (h0 * q_new) := by rw [h1, h2]
        _ = h0 * (q_new * (g * t ^ 2)) := by ring
    exact Nat.mul_left_cancel hh0_pos this
  -- Also p_new * r = q_new * (15 * t)
  have hpq_rt : p_new * r = q_new * (15 * t) := by
    have : (p_new * r) * (d ^ 2) = (q_new * (15 * t)) * (d ^ 2) := by
      calc (p_new * r) * d ^ 2 = (p_new * d ^ 2) * r := by ring
        _ = q_new * (g * r * t) * t := by rw [hpq_rel]; ring
        _ = q_new * (15 * d ^ 2) * t := by rw [hgrt]
        _ = (q_new * (15 * t)) * d ^ 2 := by ring
    exact Nat.mul_right_cancel (by positivity) this
  have hp_lt_15q : p_new < 15 * q_new := by
    have h1 : p_new * r < (15 * q_new) * r := by
      rw [hpq_rt]
      have : q_new * (15 * t) = (15 * q_new) * t := by ring
      rw [this]
      exact Nat.mul_lt_mul_of_pos_left hrt_lt (by positivity)
    exact Nat.lt_of_mul_lt_mul_right h1
  -- Equation for (p_new, q_new):
  -- p_new * (p_new - 9 * q_new) * (p_new - 25 * q_new) * d^2 = q_new * (p_new * c)^2 ... wait:
  -- From hkey_rt and hpq_rt:
  -- d^2 * (p_new - 9 * q_new) * (p_new - 25 * q_new) = p_new * q_new * c^2!
  have hcurve_pq : (d : ℤ) ^ 2 * ((p_new : ℤ) - 9 * (q_new : ℤ)) * ((p_new : ℤ) - 25 * (q_new : ℤ)) =
      (p_new : ℤ) * (q_new : ℤ) * (c : ℤ) ^ 2 := by
    have hmul : ((r : ℤ) ^ 2) * ((d : ℤ) ^ 2 * ((p_new : ℤ) - 9 * (q_new : ℤ)) * ((p_new : ℤ) - 25 * (q_new : ℤ))) =
        ((r : ℤ) ^ 2) * ((p_new : ℤ) * (q_new : ℤ) * (c : ℤ) ^ 2) := by
      have hrp : (p_new : ℤ) * (r : ℤ) = (q_new : ℤ) * (15 * (t : ℤ)) := by zify at hpq_rt; exact hpq_rt
      calc (r : ℤ) ^ 2 * ((d : ℤ) ^ 2 * ((p_new : ℤ) - 9 * (q_new : ℤ)) * ((p_new : ℤ) - 25 * (q_new : ℤ)))
          = (d : ℤ) ^ 2 * ((p_new : ℤ) * (r : ℤ) - 9 * (q_new : ℤ) * (r : ℤ)) *
            ((p_new : ℤ) * (r : ℤ) - 25 * (q_new : ℤ) * (r : ℤ)) := by ring
        _ = (q_new : ℤ) ^ 2 * ((d : ℤ) ^ 2 * (15 * (t : ℤ) - 9 * (r : ℤ)) * (15 * (t : ℤ) - 25 * (r : ℤ))) := by
            rw [hrp]; ring
        _ = (q_new : ℤ) ^ 2 * (15 * (t : ℤ) * (r : ℤ) * (c : ℤ) ^ 2) := by rw [hkey_rt]
        _ = (r : ℤ) * ((q_new : ℤ) * (15 * (t : ℤ))) * (q_new : ℤ) * (c : ℤ) ^ 2 := by ring
        _ = (r : ℤ) * ((p_new : ℤ) * (r : ℤ)) * (q_new : ℤ) * (c : ℤ) ^ 2 := by rw [← hrp]
        _ = (r : ℤ) ^ 2 * ((p_new : ℤ) * (q_new : ℤ) * (c : ℤ) ^ 2) := by ring
    exact mul_left_cancel₀ (by positivity : (r : ℤ) ^ 2 ≠ 0) hmul
  -- Show q_new is a square: q_new = s1^2, and s1 | d!
  -- From hcurve_pq: q_new | d^2 * p_new^2 (since q_new divides RHS and 9*q_new, 25*q_new),
  -- actually p_new * q_new * (p_new - 9*q_new) * (p_new - 25*q_new) = (p_new * q_new * c / d)^2!
  -- Even simpler: d^2 | p_new * q_new * c^2? No, gcd(c, d) = 1 => d^2 | p_new * q_new? No, d | (p_new - 9*q_new)...
  -- Wait: p_new * (p_new^2 - 34*p_new*q_new + 225*q_new^2) * q_new = (p_new * q_new * c / d)^2?
  -- Check: from hcurve_pq, multiply by p_new * q_new:
  --   (d * ...)^2? No! Multiply hcurve_pq by (q_new * p_new):
  --   d^2 * q_new * p_new * (p_new - 9*q_new) * (p_new - 25*q_new) = (p_new * q_new * c)^2!
  -- Wait: better! We ALREADY know q_new = d^2 / h0, so q_new | d^2!
  -- Let's show q_new is a square directly from hcurve_pq:
  --   (p_new - 9*q_new)*(p_new - 25*q_new) * d^2 = p_new * q_new * c^2.
  --   Note q_new is coprime to p_new, AND q_new is coprime to (p_new - 9*q_new) and (p_new - 25*q_new)!
  --   Therefore q_new | d^2 (already known!), AND d^2 / q_new = h0!
  --   Substitute d^2 = h0 * q_new into hcurve_pq and cancel q_new:
  --     h0 * (p_new - 9*q_new) * (p_new - 25*q_new) = p_new * c^2!
  --   And h0 * p_new = g * t^2, h0 * q_new = d^2!
  --   Wait: is q_new a square?!
  --   YES: from h0 * (p_new - 9*q_new) * (p_new - 25*q_new) = p_new * c^2:
  --   Multiply by q_new: d^2 * (p_new - 9*q_new) * (p_new - 25*q_new) = p_new * q_new * c^2!
  --   Since gcd(q_new, p_new) = 1 and gcd(c, d) = 1:
  --     Let's check v_p(q_new) is EVEN for every prime p!
  --     If p | q_new: then p nmid p_new (coprime!), so p nmid (p_new - 9*q_new) and p nmid (p_new - 25*q_new)!
  --     Also since q_new | d^2, p | d, so p nmid c (since gcd(c, d) = 1)!
  --     Therefore in d^2 * (p_new - 9*q_new) * (p_new - 25*q_new) = p_new * q_new * c^2:
  --       v_p(LHS) = v_p(d^2) = 2 * v_p(d),
  --       v_p(RHS) = v_p(q_new)!!
  --     SO v_p(q_new) = 2 * v_p(d) IS EVEN FOR EVERY PRIME p | q_new!!
  --     AND THEREFORE q_new = s1^2 WITH s1 | d!!
  have hq_sq : ∃ s1 : ℕ, 0 < s1 ∧ q_new = s1 ^ 2 ∧ s1 ∣ d := by
    have hpow2 : ∀ p : ℕ, Even (q_new.factorization p) := by
      intro p
      by_cases hp : p.Prime
      swap
      · rw [Nat.factorization_eq_zero_of_not_prime q_new hp]; exact ⟨0, rfl⟩
      by_cases hpd : p ∣ q_new
      · have hp_nd_p : ¬ p ∣ p_new := fun h => hp.not_dvd_one (hcop_pq.gcd_eq_one ▸ Nat.dvd_gcd h hpd)
        have hp_d : p ∣ d := hp.dvd_of_dvd_pow (dvd_trans hpd ⟨h0, by
          have hmul : h0 * q_new = d ^ 2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right (g * t ^ 2) (d ^ 2))
          rw [← hmul, mul_comm]⟩)
        have hp_nd_c : ¬ p ∣ c := fun h => hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h hp_d)
        have hp_nd_1 : ¬ (p : ℤ) ∣ ((p_new : ℤ) - 9 * (q_new : ℤ)) := by
          intro h
          have : (p : ℤ) ∣ (p_new : ℤ) := by
            have hq_dvd : (p : ℤ) ∣ 9 * (q_new : ℤ) := dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hpd) 9
            simpa using dvd_add h hq_dvd
          exact hp_nd_p (Int.ofNat_dvd.mp this)
        have hp_nd_2 : ¬ (p : ℤ) ∣ ((p_new : ℤ) - 25 * (q_new : ℤ)) := by
          intro h
          have : (p : ℤ) ∣ (p_new : ℤ) := by
            have hq_dvd : (p : ℤ) ∣ 25 * (q_new : ℤ) := dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hpd) 25
            simpa using dvd_add h hq_dvd
          exact hp_nd_p (Int.ofNat_dvd.mp this)
        -- Take natAbs of hcurve_pq
        have habs : d ^ 2 * ((p_new : ℤ) - 9 * (q_new : ℤ)).natAbs * ((p_new : ℤ) - 25 * (q_new : ℤ)).natAbs =
            p_new * q_new * c ^ 2 := by
          have h1 := congrArg Int.natAbs hcurve_pq
          simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h1
          exact h1
        have hne_rhs : p_new * q_new * c ^ 2 ≠ 0 := by positivity
        have hne_lhs : d ^ 2 * ((p_new : ℤ) - 9 * (q_new : ℤ)).natAbs *
            ((p_new : ℤ) - 25 * (q_new : ℤ)).natAbs ≠ 0 := by rw [habs]; exact hne_rhs
        have hne1 : ((p_new : ℤ) - 9 * (q_new : ℤ)).natAbs ≠ 0 := by
          intro h0'; simp [h0'] at hne_lhs
        have hne2 : ((p_new : ℤ) - 25 * (q_new : ℤ)).natAbs ≠ 0 := by
          intro h0'; simp [h0'] at hne_lhs
        have hfac := congrArg (fun n => n.factorization p) habs
        rw [Nat.factorization_mul (by positivity) hne2, Nat.factorization_mul (by positivity) hne1,
            Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_mul (by positivity) (by positivity),
            Nat.factorization_pow, Nat.factorization_pow] at hfac
        simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hfac
        have f_p : p_new.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hp_nd_p
        have f_c : c.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hp_nd_c
        have f_1 : ((p_new : ℤ) - 9 * (q_new : ℤ)).natAbs.factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd (fun h => hp_nd_1 (Int.ofNat_dvd_left.mpr h))
        have f_2 : ((p_new : ℤ) - 25 * (q_new : ℤ)).natAbs.factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd (fun h => hp_nd_2 (Int.ofNat_dvd_left.mpr h))
        rw [f_p, f_c, f_1, f_2] at hfac
        exact ⟨d.factorization p, by omega⟩
      · rw [Nat.factorization_eq_zero_of_not_dvd hpd]; exact ⟨0, rfl⟩
    obtain ⟨s1, hq_eq⟩ := nat_isSquare_of_even_factorization hq_new_pos.ne' hpow2
    have hs1_pos : 0 < s1 := by
      by_contra h0'; have : s1 = 0 := by omega
      subst this; simp at hq_eq; omega
    have hs1_dvd : s1 ∣ d := by
      have : s1 ^ 2 ∣ d ^ 2 := ⟨h0, by
        have hmul : h0 * q_new = d ^ 2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right (g * t ^ 2) (d ^ 2))
        rw [← hmul, hq_eq, mul_comm]⟩
      exact (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp this
    exact ⟨s1, hs1_pos, hq_eq, hs1_dvd⟩
  obtain ⟨s1, hs1_pos, hq_eq, hs1_dvd⟩ := hq_sq
  have hs1_le_d : s1 ≤ d := Nat.le_of_dvd hd hs1_dvd
  -- Substitute q_new = s1^2 into hcurve_pq:
  --   d^2 * (p_new - 9*s1^2) * (p_new - 25*s1^2) = p_new * (s1 * c)^2!
  -- Since s1 | d, write d = s1 * d1, cancel s1^2:
  --   d1^2 * (p_new - 9*s1^2) * (p_new - 25*s1^2) = p_new * c^2!
  -- Multiply by p_new:
  --   p_new * (p_new - 9*s1^2) * (p_new - 25*s1^2) * d1^2 = (p_new * c)^2!
  -- So d1 | p_new * c! Actually gcd(d1, c) = 1 (since d1 | d and gcd(c, d) = 1), so d1 | p_new?
  -- Wait: d1^2 * (p_new - 9*s1^2) * (p_new - 25*s1^2) = p_new * c^2!
  -- So d1^2 | p_new (since gcd(d1, c) = 1) — NO, d1 | p_new * c => d1^2 | p_new * c^2 => d1^2 | p_new!
  -- Wait: p_new * (p_new - 9*s1^2) * (p_new - 25*s1^2) = (p_new * c / d1)^2 is a PERFECT SQUARE!
  obtain ⟨d1, hd1⟩ := hs1_dvd
  have hd1_pos : 0 < d1 := Nat.pos_of_mul_pos_left (hd1 ▸ hd)
  have hcurve_d1 : (d1 : ℤ) ^ 2 * ((p_new : ℤ) - 9 * (s1 : ℤ) ^ 2) * ((p_new : ℤ) - 25 * (s1 : ℤ) ^ 2) =
      (p_new : ℤ) * (c : ℤ) ^ 2 := by
    have hmul : (s1 : ℤ) ^ 2 * ((d1 : ℤ) ^ 2 * ((p_new : ℤ) - 9 * (s1 : ℤ) ^ 2) * ((p_new : ℤ) - 25 * (s1 : ℤ) ^ 2)) =
        (s1 : ℤ) ^ 2 * ((p_new : ℤ) * (c : ℤ) ^ 2) := by
      have hd2 : (d : ℤ) ^ 2 = (s1 : ℤ) ^ 2 * (d1 : ℤ) ^ 2 := by rw [hd1]; push_cast; ring
      rw [hq_eq, hd2] at hcurve_pq
      push_cast at hcurve_pq
      linear_combination hcurve_pq
    exact mul_left_cancel₀ (by positivity : (s1 : ℤ) ^ 2 ≠ 0) hmul
  have hd1_cop_c : Nat.Coprime d1 c := Nat.Coprime.coprime_dvd_left (dvd_mul_left d1 s1) (hd1 ▸ hcop.symm)
  have hd1_dvd_p : d1 ^ 2 ∣ p_new := by
    have h1 : d1 ^ 2 ∣ p_new * c ^ 2 := by
      have habs := congrArg Int.natAbs hcurve_d1
      simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at habs
      exact ⟨((p_new : ℤ) - 9 * (s1 : ℤ) ^ 2).natAbs * ((p_new : ℤ) - 25 * (s1 : ℤ) ^ 2).natAbs, by linarith⟩
    exact ((hd1_cop_c.pow_left 2).pow_right 2).dvd_of_dvd_mul_right h1
  obtain ⟨p1, hp1⟩ := hd1_dvd_p
  have hp1_pos : 0 < p1 := Nat.pos_of_mul_pos_left (hp1 ▸ hp_new_pos)
  have hv_sq : p_new * ((p_new : ℤ) - 9 * (s1 : ℤ) ^ 2) * ((p_new : ℤ) - 25 * (s1 : ℤ) ^ 2) =
      ((p1 * d1 * c : ℕ) : ℤ) ^ 2 := by
    have hmul : (d1 : ℤ) ^ 2 * ((p_new : ℤ) * ((p_new : ℤ) - 9 * (s1 : ℤ) ^ 2) * ((p_new : ℤ) - 25 * (s1 : ℤ) ^ 2)) =
        (d1 : ℤ) ^ 2 * ((p1 * d1 * c : ℕ) : ℤ) ^ 2 := by
      have hp1z : (p_new : ℤ) = (d1 : ℤ) ^ 2 * (p1 : ℤ) := by zify at hp1; exact hp1
      calc (d1 : ℤ) ^ 2 * ((p_new : ℤ) * ((p_new : ℤ) - 9 * (s1 : ℤ) ^ 2) * ((p_new : ℤ) - 25 * (s1 : ℤ) ^ 2))
          = (p_new : ℤ) * ((d1 : ℤ) ^ 2 * ((p_new : ℤ) - 9 * (s1 : ℤ) ^ 2) * ((p_new : ℤ) - 25 * (s1 : ℤ) ^ 2)) := by ring
        _ = (p_new : ℤ) * ((p_new : ℤ) * (c : ℤ) ^ 2) := by rw [hcurve_d1]
        _ = (d1 : ℤ) ^ 2 * ((p1 * d1 * c : ℕ) : ℤ) ^ 2 := by rw [hp1z]; push_cast; ring
    exact mul_left_cancel₀ (by positivity : (d1 : ℤ) ^ 2 ≠ 0) hmul
  have hp_lt_9 : p_new < 9 * s1 ^ 2 := by
    have h25 : (p_new : ℤ) - 25 * (s1 : ℤ) ^ 2 < 0 := by
      have h15 : p_new < 15 * s1 ^ 2 := hq_eq ▸ hp_lt_15q
      have hs2 : 0 < s1 ^ 2 := by positivity
      zify at h15 hs2; omega
    have hpos : 0 < (p_new : ℤ) * ((p_new : ℤ) - 9 * (s1 : ℤ) ^ 2) * ((p_new : ℤ) - 25 * (s1 : ℤ) ^ 2) := by
      rw [hv_sq]; positivity
    have hmul_neg : (p_new : ℤ) * ((p_new : ℤ) - 9 * (s1 : ℤ) ^ 2) < 0 := by
      rcases mul_pos_iff.mp hpos with ⟨_, h⟩ | ⟨h, _⟩
      · linarith
      · exact h
    have h9 : (p_new : ℤ) - 9 * (s1 : ℤ) ^ 2 < 0 := by
      rcases mul_neg_iff.mp hmul_neg with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · have : (0 : ℤ) < (p_new : ℤ) := by positivity
        linarith
    zify; linarith
  have hprod_nat : p_new * ((9 * s1 ^ 2 - p_new) * (25 * s1 ^ 2 - p_new)) = (p1 * d1 * c) ^ 2 := by
    have hle1 : p_new ≤ 9 * s1 ^ 2 := hp_lt_9.le
    have hle2 : p_new ≤ 25 * s1 ^ 2 := by omega
    zify [hle1, hle2]; push_cast at hv_sq ⊢; linear_combination hv_sq
  have hgcd225 : Nat.gcd p_new ((9 * s1 ^ 2 - p_new) * (25 * s1 ^ 2 - p_new)) ∣ 225 := by
    have h1 := Nat.gcd_dvd_left p_new ((9 * s1 ^ 2 - p_new) * (25 * s1 ^ 2 - p_new))
    have h2 := Nat.gcd_dvd_right p_new ((9 * s1 ^ 2 - p_new) * (25 * s1 ^ 2 - p_new))
    have h225s : (Nat.gcd p_new ((9 * s1 ^ 2 - p_new) * (25 * s1 ^ 2 - p_new)) : ℤ) ∣ 225 * (s1 : ℤ) ^ 4 := by
      have hle1 : p_new ≤ 9 * s1 ^ 2 := hp_lt_9.le
      have hle2 : p_new ≤ 25 * s1 ^ 2 := by omega
      have h1z : (Nat.gcd p_new ((9 * s1 ^ 2 - p_new) * (25 * s1 ^ 2 - p_new)) : ℤ) ∣ (p_new : ℤ) :=
        Int.ofNat_dvd.mpr h1
      have h2z : (Nat.gcd p_new ((9 * s1 ^ 2 - p_new) * (25 * s1 ^ 2 - p_new)) : ℤ) ∣
          ((9 * (s1 : ℤ) ^ 2 - (p_new : ℤ)) * (25 * (s1 : ℤ) ^ 2 - (p_new : ℤ))) := by
        have := Int.ofNat_dvd.mpr h2
        push_cast [hle1, hle2] at this; exact this
      have : 225 * (s1 : ℤ) ^ 4 = (9 * (s1 : ℤ) ^ 2 - (p_new : ℤ)) * (25 * (s1 : ℤ) ^ 2 - (p_new : ℤ)) +
          (p_new : ℤ) * (34 * (s1 : ℤ) ^ 2 - (p_new : ℤ)) := by ring
      rw [this]; exact dvd_add h2z (dvd_mul_of_dvd_left h1z _)
    have h225sn : Nat.gcd p_new ((9 * s1 ^ 2 - p_new) * (25 * s1 ^ 2 - p_new)) ∣ 225 * s1 ^ 4 :=
      Int.ofNat_dvd.mp (by simpa using h225s)
    have hcop_ps : Nat.Coprime p_new (s1 ^ 4) := by
      have hps : Nat.Coprime p_new s1 :=
        (Nat.coprime_pow_right_iff (by norm_num) p_new s1).mp (hq_eq ▸ hcop_pq)
      exact hps.pow_right 4
    have hcop_gs : Nat.Coprime (Nat.gcd p_new ((9 * s1 ^ 2 - p_new) * (25 * s1 ^ 2 - p_new))) (s1 ^ 4) :=
      Nat.Coprime.coprime_dvd_left h1 hcop_ps
    exact hcop_gs.dvd_of_dvd_mul_right h225sn
  have hrest_pos : 0 < (9 * s1 ^ 2 - p_new) * (25 * s1 ^ 2 - p_new) := by
    have h1 : 0 < 9 * s1 ^ 2 - p_new := by omega
    have h2 : 0 < 25 * s1 ^ 2 - p_new := by omega
    exact Nat.mul_pos h1 h2
  obtain ⟨g2, u0, v0, hg2_pos, hu0_pos, hv0_pos, _, hp_g2, hrest_g2, hg2_eq⟩ :=
    nat_mul_eq_sq_factor hp_new_pos hrest_pos hprod_nat
  obtain ⟨D, z2, hD, hg2_eq', hz2_pos⟩ := nat_sqfree_part_15 hg2_pos (hg2_eq ▸ hgcd225)
  set u1 := z2 * u0
  have hu1_pos : 0 < u1 := by positivity
  have hp_D : p_new = D * u1 ^ 2 := by rw [hp_g2, hg2_eq']; ring
  have hcop_u1s1 : Nat.Coprime u1 s1 := by
    have hps : Nat.Coprime p_new s1 :=
      (Nat.coprime_pow_right_iff (by norm_num) p_new s1).mp (hq_eq ▸ hcop_pq)
    rw [hp_D] at hps
    exact (Nat.coprime_pow_left_iff (by norm_num) u1 s1).mp
      (Nat.Coprime.coprime_dvd_left (dvd_mul_left (u1 ^ 2) D) hps)
  have hv1_eq : (D : ℤ) * (u1 : ℤ) ^ 4 - 34 * (u1 : ℤ) ^ 2 * (s1 : ℤ) ^ 2 +
      ((225 / D : ℕ) : ℤ) * (s1 : ℤ) ^ 4 = ((z2 * v0 : ℕ) : ℤ) ^ 2 := by
    have hle1 : p_new ≤ 9 * s1 ^ 2 := hp_lt_9.le
    have hle2 : p_new ≤ 25 * s1 ^ 2 := by omega
    have hD_pos : 0 < D := by rcases hD with rfl | rfl | rfl | rfl <;> norm_num
    have hD_dvd : D ∣ 225 := by rcases hD with rfl | rfl | rfl | rfl <;> norm_num
    have h225 : (D : ℤ) * ((225 / D : ℕ) : ℤ) = 225 := by
      have := Nat.mul_div_cancel' hD_dvd; zify at this; exact this
    have hmul : (D : ℤ) * ((D : ℤ) * (u1 : ℤ) ^ 4 - 34 * (u1 : ℤ) ^ 2 * (s1 : ℤ) ^ 2 +
        ((225 / D : ℕ) : ℤ) * (s1 : ℤ) ^ 4) = (D : ℤ) * ((z2 * v0 : ℕ) : ℤ) ^ 2 := by
      have hrest_z : (9 * (s1 : ℤ) ^ 2 - (p_new : ℤ)) * (25 * (s1 : ℤ) ^ 2 - (p_new : ℤ)) =
          (D : ℤ) * ((z2 * v0 : ℕ) : ℤ) ^ 2 := by
        zify [hle1, hle2] at hrest_g2; rw [hrest_g2, hg2_eq']; push_cast; ring
      rw [hp_D] at hrest_z
      calc (D : ℤ) * ((D : ℤ) * (u1 : ℤ) ^ 4 - 34 * (u1 : ℤ) ^ 2 * (s1 : ℤ) ^ 2 +
            ((225 / D : ℕ) : ℤ) * (s1 : ℤ) ^ 4)
          = (D : ℤ) ^ 2 * (u1 : ℤ) ^ 4 - 34 * (D : ℤ) * (u1 : ℤ) ^ 2 * (s1 : ℤ) ^ 2 +
            ((D : ℤ) * ((225 / D : ℕ) : ℤ)) * (s1 : ℤ) ^ 4 := by ring
        _ = (9 * (s1 : ℤ) ^ 2 - ((D * u1 ^ 2 : ℕ) : ℤ)) * (25 * (s1 : ℤ) ^ 2 - ((D * u1 ^ 2 : ℕ) : ℤ)) := by
            rw [h225]; push_cast; ring
        _ = (D : ℤ) * ((z2 * v0 : ℕ) : ℤ) ^ 2 := hrest_z
    exact mul_left_cancel₀ (by positivity : (D : ℤ) ≠ 0) hmul
  rcases hD with rfl | rfl | rfl | rfl
  · -- D = 1: Equation A directly!
    refine ⟨u1, s1, z2 * v0, hu1_pos, hs1_pos, by positivity, hcop_u1s1, ?_, ?_⟩
    · linear_combination hv1_eq
    · have hu1_lt : u1 < 3 * s1 := by
        have hsq : u1 ^ 2 < 9 * s1 ^ 2 := by simpa [hp_D] using hp_lt_9
        by_contra hle; push Not at hle
        have := Nat.pow_le_pow_left hle 2
        have : (3 * s1) ^ 2 = 9 * s1 ^ 2 := by ring
        omega
      omega
  · -- D = 3: impossible mod 9
    exfalso; exact no_d3_d15_E (Or.inl rfl) hcop_u1s1 hv1_eq
  · -- D = 5: Equation B with 5 * u1^2 < 9 * s1^2 and u1 ≠ s1!
    set v1 := z2 * v0
    have hv1_pos : 0 < v1 := by positivity
    have heqB : (5 * (u1 : ℤ) ^ 2 - 9 * (s1 : ℤ) ^ 2) * ((u1 : ℤ) ^ 2 - 5 * (s1 : ℤ) ^ 2) = (v1 : ℤ) ^ 2 := by
      linear_combination hv1_eq
    have hu1_sq_lt : 5 * u1 ^ 2 < 9 * s1 ^ 2 := by simpa [hp_D] using hp_lt_9
    have hu1_ne_s1 : u1 ≠ s1 := by
      intro h
      have hc2 : c ^ 2 = 16 * d ^ 2 := by
        have h1 : (d : ℤ) ^ 2 * ((5 * (s1 : ℤ) ^ 2) - 9 * (s1 : ℤ) ^ 2) * ((5 * (s1 : ℤ) ^ 2) - 25 * (s1 : ℤ) ^ 2) =
            (5 * (s1 : ℤ) ^ 2) * (s1 : ℤ) ^ 2 * (c : ℤ) ^ 2 := by
          rw [hp_D, h, hq_eq] at hcurve_pq; push_cast at hcurve_pq; exact hcurve_pq
        have h2 : (s1 : ℤ) ^ 4 * (80 * (d : ℤ) ^ 2 - 5 * (c : ℤ) ^ 2) = 0 := by linarith
        have h3 : 80 * (d : ℤ) ^ 2 - 5 * (c : ℤ) ^ 2 = 0 :=
          (mul_eq_zero.mp h2).resolve_left (by positivity)
        zify; linarith
      have hc_eq : c = 4 * d :=
        Nat.pow_left_injective (by norm_num : 2 ≠ 0) (by dsimp only; rw [hc2]; ring)
      have hd1_eq : d = 1 := by
        have h1 : d ∣ c := ⟨4, by rw [hc_eq, mul_comm]⟩
        have h2 := Nat.dvd_gcd h1 (dvd_refl d)
        rw [hcop.gcd_eq_one] at h2
        exact Nat.eq_one_of_dvd_one h2
      subst hd1_eq
      exact hne41 (Prod.ext (by omega) rfl)
    obtain ⟨U, S, V, hU, hS, hV, hcop_US, heqA', hle_s1⟩ :=
      eqB_small_to_eqA_small hu1_pos hs1_pos hv1_pos heqB hu1_sq_lt hu1_ne_s1
    exact ⟨U, S, V, hU, hS, hV, hcop_US, heqA', by omega⟩
  · -- D = 15: impossible mod 9
    exfalso; exact no_d3_d15_E (Or.inr rfl) hcop_u1s1 hv1_eq

/-- **Step 3 (`no_eqA`)**: Equation A has NO nontrivial positive coprime solutions. -/
private lemma no_eqA : ∀ N u s v : ℕ, u + s = N → 0 < u → 0 < s → 0 < v → Nat.Coprime u s →
    ((u : ℤ) ^ 2 - 9 * (s : ℤ) ^ 2) * ((u : ℤ) ^ 2 - 25 * (s : ℤ) ^ 2) = (v : ℤ) ^ 2 → False := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro u s v hN hu hs hv hcop heq
    obtain ⟨c, d, w, hc, hd, hw, hcop_cd, hne41, heqE', hlt1⟩ :=
      eqA_to_Eprime hu hs hv hcop heq
    obtain ⟨U, S, V, hU, hS, hV, hcop_US, heqA', hle2⟩ :=
      Eprime_to_eqA hc hd hw hcop_cd hne41 heqE'
    exact ih (U + S) (by omega) U S V rfl hU hS hV hcop_US heqA'

/-- **Step 4 (`no_eqB`)**: Equation B has NO nontrivial positive coprime solutions besides `(1,1)` and `(3,1)`. -/
private lemma no_eqB {u s v : ℕ} (hu : 0 < u) (hs : 0 < s) (hv : 0 < v)
    (heq : (5 * (u : ℤ) ^ 2 - 9 * (s : ℤ) ^ 2) * ((u : ℤ) ^ 2 - 5 * (s : ℤ) ^ 2) = (v : ℤ) ^ 2)
    (hne1 : u ≠ s) (hne3 : u ≠ 3 * s) : False := by
  obtain ⟨hU0_pos, hS0_pos, V, hV_pos, hcop, heqA⟩ :=
    eqB_to_eqA_from_sign hu hs hv heq hne1 hne3 1 (Or.inl rfl)
  set U0 := ((v : ℤ) + 1 * 4 * (u : ℤ) * (s : ℤ)).natAbs
  set S0 := ((u : ℤ) ^ 2 - (s : ℤ) ^ 2).natAbs
  set g := Nat.gcd U0 S0
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left S0 hU0_pos
  have hU_pos : 0 < U0 / g := Nat.div_pos (Nat.le_of_dvd hU0_pos (Nat.gcd_dvd_left _ _)) hg_pos
  have hS_pos : 0 < S0 / g := Nat.div_pos (Nat.le_of_dvd hS0_pos (Nat.gcd_dvd_right _ _)) hg_pos
  exact no_eqA (U0 / g + S0 / g) (U0 / g) (S0 / g) V rfl hU_pos hS_pos hV_pos hcop heqA

end DescentSteps

/-- **Main Theorem (`fifteenA1_abscissas`)**: Every rational solution `(X, Y)` to
`Y^2 + X*Y + Y = X^3 + X^2 - 10*X - 10` has `X ∈ {-2, 3, -1, 8, -13/4}`. -/
theorem fifteenA1_abscissas :
    ∀ X Y : ℚ, Y ^ 2 + X * Y + Y = X ^ 3 + X ^ 2 - 10 * X - 10 →
      X = -2 ∨ X = 3 ∨ X = -1 ∨ X = 8 ∨ X = -13 / 4 := by
  intro X Y hXY
  set t : ℚ := 4 * X + 13
  set z : ℚ := 4 * (2 * Y + X + 1)
  have htz : z ^ 2 = t * (t - 9) * (t - 25) := by
    dsimp [t, z]; linear_combination 64 * hXY
  by_cases ht0 : t = 0
  · right; right; right; right; linarith
  by_cases ht9 : t = 9
  · right; right; left; linarith
  by_cases ht25 : t = 25
  · right; left; linarith
  by_cases ht5 : t = 5
  · left; linarith
  by_cases ht45 : t = 45
  · right; right; right; left; linarith
  -- Otherwise t ∉ {0, 9, 25, 5, 45} => z ≠ 0 and t > 0!
  exfalso
  have hz_ne : z ≠ 0 := by
    intro hz0
    rw [hz0, zero_pow (by norm_num)] at htz
    rcases mul_eq_zero.mp htz.symm with h1 | h2
    · rcases mul_eq_zero.mp h1 with h3 | h4
      · exact ht0 h3
      · exact ht9 (sub_eq_zero.mp h4)
    · exact ht25 (sub_eq_zero.mp h2)
  have ht_pos : 0 < t := by
    by_contra hle
    push Not at hle
    have hlt : t < 0 := lt_of_le_of_ne hle ht0
    have h1 : t - 9 < 0 := by linarith
    have h2 : t - 25 < 0 := by linarith
    have hneg : t * (t - 9) * (t - 25) < 0 := by nlinarith
    have hsq : 0 ≤ z ^ 2 := sq_nonneg z
    linarith
  -- Write t = p / q in lowest terms with p, q : ℕ, p > 0, q > 0, Nat.Coprime p q
  set p := t.num.natAbs
  set q := t.den
  have hq_pos : 0 < q := t.pos
  have hp_z : (p : ℤ) = t.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr ht_pos.le)
  have hp_pos : 0 < p := by
    have : 0 < t.num := Rat.num_pos.mpr ht_pos
    omega
  have hcop_pq : Nat.Coprime p q := t.reduced
  have ht_eq : t = (p : ℚ) / (q : ℚ) := by
    rw [← Rat.num_div_den t, ← hp_z]; push_cast; rfl
  -- Write z = zn / zd in lowest terms; then (zn/zd)^2 = p*(p - 9*q)*(p - 25*q) / q^3
  -- Clear denominators: zn^2 * q^3 = zd^2 * p * (p - 9*q) * (p - 25*q)
  set zn := z.num.natAbs
  set zd := z.den
  have hzd_pos : 0 < zd := z.pos
  have hzn_pos : 0 < zn := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hz_ne)
  have hcop_z : Nat.Coprime zn zd := z.reduced
  have hz_sq_eq : z ^ 2 = ((zn : ℚ) ^ 2) / ((zd : ℚ) ^ 2) := by
    have : z = (z.num : ℚ) / (zd : ℚ) := (Rat.num_div_den z).symm
    rw [this, div_pow]
    congr 1
    have : (z.num : ℚ) ^ 2 = ((zn : ℤ) : ℚ) ^ 2 := by
      exact_mod_cast (Int.natAbs_sq z.num).symm
    simpa using this
  have hclear : (zn : ℤ) ^ 2 * (q : ℤ) ^ 3 =
      (zd : ℤ) ^ 2 * (p : ℤ) * ((p : ℤ) - 9 * (q : ℤ)) * ((p : ℤ) - 25 * (q : ℤ)) := by
    have hq_ne : (q : ℚ) ≠ 0 := by positivity
    have hzd_ne : (zd : ℚ) ≠ 0 := by positivity
    have hrat : (zn : ℚ) ^ 2 * (q : ℚ) ^ 3 =
        (zd : ℚ) ^ 2 * (p : ℚ) * ((p : ℚ) - 9 * (q : ℚ)) * ((p : ℚ) - 25 * (q : ℚ)) := by
      rw [hz_sq_eq, ht_eq] at htz
      field_simp at htz
      linarith
    exact_mod_cast hrat
  -- Deduce q^3 = zd^2 (since gcd(q^3, p*(p-9q)*(p-25q)) = 1 and gcd(zn^2, zd^2) = 1)!
  have hcop_q_rhs : Nat.Coprime (q ^ 3) (p * ((p : ℤ) - 9 * (q : ℤ)).natAbs * ((p : ℤ) - 25 * (q : ℤ)).natAbs) := by
    have h1 : Nat.Coprime q p := hcop_pq.symm
    have h2 : Nat.Coprime q ((p : ℤ) - 9 * (q : ℤ)).natAbs := by
      by_contra hnc
      have hgt : 1 < Nat.gcd q ((p : ℤ) - 9 * (q : ℤ)).natAbs := by
        have := Nat.gcd_pos_of_pos_left ((p : ℤ) - 9 * (q : ℤ)).natAbs hq_pos
        unfold Nat.Coprime at hnc; omega
      obtain ⟨r, hr, hrdvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd q ((p : ℤ) - 9 * (q : ℤ)).natAbs ≠ 1)
      have hrq : (r : ℤ) ∣ (q : ℤ) := Int.ofNat_dvd.mpr (dvd_trans hrdvd (Nat.gcd_dvd_left _ _))
      have hrsub : (r : ℤ) ∣ ((p : ℤ) - 9 * (q : ℤ)) :=
        Int.ofNat_dvd_left.mpr (dvd_trans hrdvd (Nat.gcd_dvd_right _ _))
      have hrp : r ∣ p := Int.ofNat_dvd.mp (by simpa using dvd_add hrsub (dvd_mul_of_dvd_right hrq 9))
      have := Nat.dvd_gcd hrp (Int.ofNat_dvd.mp hrq)
      rw [hcop_pq.gcd_eq_one] at this; exact hr.not_dvd_one this
    have h3 : Nat.Coprime q ((p : ℤ) - 25 * (q : ℤ)).natAbs := by
      by_contra hnc
      have hgt : 1 < Nat.gcd q ((p : ℤ) - 25 * (q : ℤ)).natAbs := by
        have := Nat.gcd_pos_of_pos_left ((p : ℤ) - 25 * (q : ℤ)).natAbs hq_pos
        unfold Nat.Coprime at hnc; omega
      obtain ⟨r, hr, hrdvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd q ((p : ℤ) - 25 * (q : ℤ)).natAbs ≠ 1)
      have hrq : (r : ℤ) ∣ (q : ℤ) := Int.ofNat_dvd.mpr (dvd_trans hrdvd (Nat.gcd_dvd_left _ _))
      have hrsub : (r : ℤ) ∣ ((p : ℤ) - 25 * (q : ℤ)) :=
        Int.ofNat_dvd_left.mpr (dvd_trans hrdvd (Nat.gcd_dvd_right _ _))
      have hrp : r ∣ p := Int.ofNat_dvd.mp (by simpa using dvd_add hrsub (dvd_mul_of_dvd_right hrq 25))
      have := Nat.dvd_gcd hrp (Int.ofNat_dvd.mp hrq)
      rw [hcop_pq.gcd_eq_one] at this; exact hr.not_dvd_one this
    exact ((h1.mul_right h2).mul_right h3).pow_left 3
  have hclear_abs : zn ^ 2 * q ^ 3 =
      zd ^ 2 * (p * ((p : ℤ) - 9 * (q : ℤ)).natAbs * ((p : ℤ) - 25 * (q : ℤ)).natAbs) := by
    have h1 := congrArg Int.natAbs hclear
    simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h1
    linarith
  have hq3_eq_zd2 : q ^ 3 = zd ^ 2 := by
    have h1 : q ^ 3 ∣ zd ^ 2 := hcop_q_rhs.dvd_of_dvd_mul_right ⟨zn ^ 2, by linarith⟩
    have h2 : zd ^ 2 ∣ q ^ 3 := ((hcop_z.symm.pow_left 2).pow_right 2).dvd_of_dvd_mul_left
      ⟨p * ((p : ℤ) - 9 * (q : ℤ)).natAbs * ((p : ℤ) - 25 * (q : ℤ)).natAbs, by linarith⟩
    exact Nat.dvd_antisymm h1 h2
  -- Hence q = s^2 for some s > 0, and p * (p - 9*s^2) * (p - 25*s^2) = zn^2!
  have hq_sq : ∃ s : ℕ, 0 < s ∧ q = s ^ 2 := by
    obtain ⟨s, hs⟩ := nat_isSquare_of_even_factorization hq_pos.ne' (fun r => by
      have hfac := congrArg (fun n => n.factorization r) hq3_eq_zd2
      rw [Nat.factorization_pow, Nat.factorization_pow] at hfac
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hfac
      exact ⟨zd.factorization r - q.factorization r, by omega⟩)
    have hs_pos : 0 < s := by
      by_contra h0; have : s = 0 := by omega
      subst this; simp at hs; omega
    exact ⟨s, hs_pos, hs⟩
  obtain ⟨s, hs_pos, hq_eq⟩ := hq_sq
  have hp_prod : (p : ℤ) * ((p : ℤ) - 9 * (s : ℤ) ^ 2) * ((p : ℤ) - 25 * (s : ℤ) ^ 2) = (zn : ℤ) ^ 2 := by
    have hmul : (zd : ℤ) ^ 2 * ((p : ℤ) * ((p : ℤ) - 9 * (s : ℤ) ^ 2) * ((p : ℤ) - 25 * (s : ℤ) ^ 2)) =
        (zd : ℤ) ^ 2 * (zn : ℤ) ^ 2 := by
      have hq3z : (q : ℤ) ^ 3 = (zd : ℤ) ^ 2 := by exact_mod_cast hq3_eq_zd2
      have hqz : (q : ℤ) = (s : ℤ) ^ 2 := by exact_mod_cast hq_eq
      rw [hq3z, hqz] at hclear
      linear_combination -hclear
    exact mul_left_cancel₀ (by positivity : (zd : ℤ) ^ 2 ≠ 0) hmul
  -- Note ((p - 9*s^2)*(p - 25*s^2)) > 0, so we can factor in ℕ!
  have hprod_pos : 0 < ((p : ℤ) - 9 * (s : ℤ) ^ 2) * ((p : ℤ) - 25 * (s : ℤ) ^ 2) := by
    nlinarith
  set R : ℕ := (((p : ℤ) - 9 * (s : ℤ) ^ 2) * ((p : ℤ) - 25 * (s : ℤ) ^ 2)).natAbs
  have hR_z : (R : ℤ) = ((p : ℤ) - 9 * (s : ℤ) ^ 2) * ((p : ℤ) - 25 * (s : ℤ) ^ 2) :=
    Int.natAbs_of_nonneg hprod_pos.le
  have hR_pos : 0 < R := by zify; linarith
  have hpR_eq : p * R = zn ^ 2 := by zify; rw [hR_z]; linarith
  have hgcd225 : Nat.gcd p R ∣ 225 := by
    have h1 := Nat.gcd_dvd_left p R
    have h2 := Nat.gcd_dvd_right p R
    have h225s : (Nat.gcd p R : ℤ) ∣ 225 * (s : ℤ) ^ 4 := by
      have h1z : (Nat.gcd p R : ℤ) ∣ (p : ℤ) := Int.ofNat_dvd.mpr h1
      have h2z : (Nat.gcd p R : ℤ) ∣ (R : ℤ) := Int.ofNat_dvd.mpr h2
      have : 225 * (s : ℤ) ^ 4 = (R : ℤ) + (p : ℤ) * (34 * (s : ℤ) ^ 2 - (p : ℤ)) := by
        rw [hR_z]; ring
      rw [this]; exact dvd_add h2z (dvd_mul_of_dvd_left h1z _)
    have h225sn : Nat.gcd p R ∣ 225 * s ^ 4 := Int.ofNat_dvd.mp (by simpa using h225s)
    have hps : Nat.Coprime p s := (Nat.coprime_pow_right_iff (by norm_num) p s).mp (hq_eq ▸ hcop_pq)
    exact (Nat.Coprime.coprime_dvd_left h1 (hps.pow_right 4)).dvd_of_dvd_mul_right h225sn
  obtain ⟨g, u0, v0, hg_pos, hu0_pos, hv0_pos, _, hp_g, hR_g, hg_eq⟩ :=
    nat_mul_eq_sq_factor hp_pos hR_pos hpR_eq
  obtain ⟨D, z0, hD, hg_D, hz0_pos⟩ := nat_sqfree_part_15 hg_pos (hg_eq ▸ hgcd225)
  set u := z0 * u0
  set v := z0 * v0
  have hu_pos : 0 < u := by positivity
  have hv_pos : 0 < v := by positivity
  have hp_D : p = D * u ^ 2 := by rw [hp_g, hg_D]; ring
  have hcop_us : Nat.Coprime u s := by
    have hps : Nat.Coprime p s := (Nat.coprime_pow_right_iff (by norm_num) p s).mp (hq_eq ▸ hcop_pq)
    rw [hp_D] at hps
    exact (Nat.coprime_pow_left_iff (by norm_num) u s).mp (Nat.Coprime.coprime_dvd_left (dvd_mul_left (u ^ 2) D) hps)
  have hv_eq : (D : ℤ) * (u : ℤ) ^ 4 - 34 * (u : ℤ) ^ 2 * (s : ℤ) ^ 2 +
      ((225 / D : ℕ) : ℤ) * (s : ℤ) ^ 4 = (v : ℤ) ^ 2 := by
    have hD_pos : 0 < D := by rcases hD with rfl | rfl | rfl | rfl <;> norm_num
    have hD_dvd : D ∣ 225 := by rcases hD with rfl | rfl | rfl | rfl <;> norm_num
    have h225 : (D : ℤ) * ((225 / D : ℕ) : ℤ) = 225 := by
      have := Nat.mul_div_cancel' hD_dvd; zify at this; exact this
    have hmul : (D : ℤ) * ((D : ℤ) * (u : ℤ) ^ 4 - 34 * (u : ℤ) ^ 2 * (s : ℤ) ^ 2 +
        ((225 / D : ℕ) : ℤ) * (s : ℤ) ^ 4) = (D : ℤ) * (v : ℤ) ^ 2 := by
      have hRz : ((p : ℤ) - 9 * (s : ℤ) ^ 2) * ((p : ℤ) - 25 * (s : ℤ) ^ 2) = (D : ℤ) * (v : ℤ) ^ 2 := by
        rw [← hR_z, hR_g, hg_D]; dsimp only [v]; push_cast; ring
      rw [hp_D] at hRz; push_cast at hRz
      linear_combination hRz + (s : ℤ) ^ 4 * h225
    exact mul_left_cancel₀ (by positivity : (D : ℤ) ≠ 0) hmul
  rcases hD with rfl | rfl | rfl | rfl
  · -- D = 1 -> contradict no_eqA!
    exact no_eqA (u + s) u s v rfl hu_pos hs_pos hv_pos hcop_us (by linear_combination hv_eq)
  · -- D = 3 -> impossible mod 9!
    exact no_d3_d15_E (Or.inl rfl) hcop_us hv_eq
  · -- D = 5 -> contradict no_eqB!
    have hne1 : u ≠ s := by
      intro h
      apply ht5
      rw [ht_eq, hp_D, hq_eq, h]; push_cast
      have : (s : ℚ) ≠ 0 := by positivity
      field_simp
    have hne3 : u ≠ 3 * s := by
      intro h
      apply ht45
      rw [ht_eq, hp_D, hq_eq, h]; push_cast
      have : (s : ℚ) ≠ 0 := by positivity
      field_simp; ring
    exact no_eqB hu_pos hs_pos hv_pos (by linear_combination hv_eq) hne1 hne3
  · -- D = 15 -> impossible mod 9!
    exact no_d3_d15_E (Or.inr rfl) hcop_us hv_eq

end FifteenA1Proof


theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H4_R3.H1 :=
  FifteenA1Proof.fifteenA1_abscissas
