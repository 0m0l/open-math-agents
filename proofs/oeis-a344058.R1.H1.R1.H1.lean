import OMAReductions.R_oeis_a344058_R1_H1_R1

private lemma rep3_mul {m n : ℕ}
    (hm : ∃ a b : ℕ, m = a ^ 2 + 3 * b ^ 2)
    (hn : ∃ c d : ℕ, n = c ^ 2 + 3 * d ^ 2) :
    ∃ x y : ℕ, m * n = x ^ 2 + 3 * y ^ 2 := by
  obtain ⟨a, b, rfl⟩ := hm
  obtain ⟨c, d, rfl⟩ := hn
  refine ⟨((a : ℤ) * c - 3 * b * d).natAbs, ((a : ℤ) * d + b * c).natAbs, ?_⟩
  zify
  rw [sq_abs, sq_abs]
  ring

private lemma neg_three_dvd_sq_add_three {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    ∃ x : ℤ, 2 * |x| < p ∧ (p : ℤ) ∣ x ^ 2 + 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
  have h3dvd : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [hcard]
    omega
  obtain ⟨ω, hω⟩ := exists_prime_orderOf_dvd_card 3 h3dvd
  have hω3 : (ω : ZMod p) ^ 3 = 1 := by
    have : ω ^ 3 = 1 := by rw [← hω]; exact pow_orderOf_eq_one ω
    simpa using congrArg Units.val this
  have hωne : (ω : ZMod p) ≠ 1 := by
    intro h1
    have hu : ω = 1 := Units.ext h1
    rw [hu, orderOf_one] at hω
    omega
  have hpoly : (ω : ZMod p) ^ 2 + (ω : ZMod p) + 1 = 0 := by
    have hfac : ((ω : ZMod p) - 1) * ((ω : ZMod p) ^ 2 + (ω : ZMod p) + 1) = 0 := by
      linear_combination hω3
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hωne)
  let r : ZMod p := 2 * (ω : ZMod p) + 1
  have hr2 : r ^ 2 + 3 = 0 := by
    dsimp only [r]
    linear_combination 4 * hpoly
  let x0 : ℕ := r.val
  have hx0_lt : x0 < p := ZMod.val_lt r
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | ho
    · omega
    · exact ho
  let x : ℤ := if 2 * x0 < p then (x0 : ℤ) else (x0 : ℤ) - (p : ℤ)
  have hx_cast : (x : ZMod p) = r := by
    dsimp only [x]
    split_ifs
    · simp [x0]
    · push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_self, sub_zero]
  have hx_abs : 2 * |x| < (p : ℤ) := by
    dsimp only [x]
    split_ifs with hlt
    · rw [abs_of_nonneg (Nat.cast_nonneg x0)]
      omega
    · have hneg : (x0 : ℤ) - (p : ℤ) ≤ 0 := by omega
      rw [abs_of_nonpos hneg]
      omega
  have hdvd : (p : ℤ) ∣ x ^ 2 + 3 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hx_cast]
    exact hr2
  exact ⟨x, hx_abs, hdvd⟩

private lemma balanced_mod (a m : ℤ) (hm : 0 < m) :
    ∃ u : ℤ, m ∣ (a - u) ∧ 2 * |u| ≤ m := by
  let r := a % m
  have hr0 : 0 ≤ r := Int.emod_nonneg a (ne_of_gt hm)
  have hrm : r < m := Int.emod_lt_of_pos a hm
  have hdiv : m ∣ (a - r) := by
    refine ⟨a / m, ?_⟩
    have := Int.mul_ediv_add_emod a m
    linarith
  by_cases hle : 2 * r ≤ m
  · refine ⟨r, hdiv, ?_⟩
    rw [abs_of_nonneg hr0]
    exact hle
  · refine ⟨r - m, ?_, ?_⟩
    · rcases hdiv with ⟨q, hq⟩
      exact ⟨q + 1, by linarith⟩
    · rw [abs_of_nonpos (by linarith)]
      linarith

private lemma descent_rep3 {p : ℕ} (hp : p.Prime) :
    ∀ m : ℕ, 1 ≤ m → m < p →
      (∃ a b : ℤ, a ^ 2 + 3 * b ^ 2 = (m : ℤ) * (p : ℤ)) →
      ∃ a b : ℕ, p = a ^ 2 + 3 * b ^ 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm1 hmp ⟨a, b, hab⟩
    by_cases h1 : m = 1
    · subst h1
      refine ⟨a.natAbs, b.natAbs, ?_⟩
      zify
      rw [sq_abs, sq_abs]
      simp only [Nat.cast_one, one_mul] at hab
      linarith
    · have hm2 : 2 ≤ m := by omega
      have hmZ : (0 : ℤ) < (m : ℤ) := by omega
      obtain ⟨u, ⟨qa, hqa⟩, hu⟩ := balanced_mod a (m : ℤ) hmZ
      obtain ⟨v, ⟨qb, hqb⟩, hv⟩ := balanced_mod b (m : ℤ) hmZ
      have ha_eq : a = u + (m : ℤ) * qa := by linarith
      have hb_eq : b = v + (m : ℤ) * qb := by linarith
      have hmdvd : (m : ℤ) ∣ u ^ 2 + 3 * v ^ 2 := by
        have hdiff : a ^ 2 + 3 * b ^ 2 - (u ^ 2 + 3 * v ^ 2) =
            (m : ℤ) * (qa * (2 * u + m * qa) + 3 * qb * (2 * v + m * qb)) := by
          rw [ha_eq, hb_eq]; ring
        refine ⟨(p : ℤ) - (qa * (2 * u + m * qa) + 3 * qb * (2 * v + m * qb)), ?_⟩
        linarith
      obtain ⟨kZ, hkZ⟩ := hmdvd
      have hkZ_nonneg : 0 ≤ kZ := by
        have hnn : 0 ≤ u ^ 2 + 3 * v ^ 2 := by positivity
        nlinarith only [hmZ, hkZ, hnn]
      have hkZ_le : kZ ≤ (m : ℤ) := by
        have hu2 : 4 * u ^ 2 ≤ (m : ℤ) ^ 2 := by
          have := sq_abs u
          nlinarith only [hu, this, abs_nonneg u]
        have hv2 : 4 * v ^ 2 ≤ (m : ℤ) ^ 2 := by
          have := sq_abs v
          nlinarith only [hv, this, abs_nonneg v]
        nlinarith only [hmZ, hkZ, hu2, hv2]
      have hnot_dvd_p : ¬ ((m : ℤ) ∣ (p : ℤ)) := by
        intro hd
        have hdN : m ∣ p := Int.ofNat_dvd.mp hd
        rcases hp.eq_one_or_self_of_dvd m hdN with h | h <;> omega
      have hkZ_ne0 : kZ ≠ 0 := by
        intro hk0
        rw [hk0, mul_zero] at hkZ
        have hu0 : u = 0 := by nlinarith only [hkZ]
        have hv0 : v = 0 := by nlinarith only [hkZ]
        have hm2dvd : (m : ℤ) * (m : ℤ) ∣ (m : ℤ) * (p : ℤ) := by
          refine ⟨qa ^ 2 + 3 * qb ^ 2, ?_⟩
          rw [← hab, ha_eq, hb_eq, hu0, hv0]; ring
        exact hnot_dvd_p ((mul_dvd_mul_iff_left (ne_of_gt hmZ)).mp hm2dvd)
      have hkZ_ne_m : kZ ≠ (m : ℤ) := by
        intro hkm
        rw [hkm] at hkZ
        have hu_eq : 2 * |u| = (m : ℤ) := by
          have hu2 : 4 * u ^ 2 ≤ (m : ℤ) ^ 2 := by nlinarith only [hu, sq_abs u, abs_nonneg u]
          have hv2 : 4 * v ^ 2 ≤ (m : ℤ) ^ 2 := by nlinarith only [hv, sq_abs v, abs_nonneg v]
          have h4u : 4 * u ^ 2 = (m : ℤ) ^ 2 := by nlinarith only [hkZ, hu2, hv2]
          nlinarith only [h4u, sq_abs u, abs_nonneg u, hmZ]
        have hv_eq : 2 * |v| = (m : ℤ) := by
          have hu2 : 4 * u ^ 2 ≤ (m : ℤ) ^ 2 := by nlinarith only [hu, sq_abs u, abs_nonneg u]
          have hv2 : 4 * v ^ 2 ≤ (m : ℤ) ^ 2 := by nlinarith only [hv, sq_abs v, abs_nonneg v]
          have h4v : 4 * v ^ 2 = (m : ℤ) ^ 2 := by nlinarith only [hkZ, hu2, hv2]
          nlinarith only [h4v, sq_abs v, abs_nonneg v, hmZ]
        have hm2dvd : (m : ℤ) * (m : ℤ) ∣ (m : ℤ) * (p : ℤ) := by
          have h4m : 4 * (a ^ 2 + 3 * b ^ 2) =
              (2 * u + 2 * (m : ℤ) * qa) ^ 2 + 3 * (2 * v + 2 * (m : ℤ) * qb) ^ 2 := by
            rw [ha_eq, hb_eq]; ring
          have h2u_sq : (2 * u) ^ 2 = (m : ℤ) ^ 2 := by nlinarith only [hu_eq, sq_abs u]
          have h2v_sq : (2 * v) ^ 2 = (m : ℤ) ^ 2 := by nlinarith only [hv_eq, sq_abs v]
          have h2u_cases : 2 * u = (m : ℤ) ∨ 2 * u = -(m : ℤ) := by
            have : (2 * u - (m : ℤ)) * (2 * u + (m : ℤ)) = 0 := by linarith
            rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
          have h2v_cases : 2 * v = (m : ℤ) ∨ 2 * v = -(m : ℤ) := by
            have : (2 * v - (m : ℤ)) * (2 * v + (m : ℤ)) = 0 := by linarith
            rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
          have hdiv4 : ∃ w : ℤ, (m : ℤ) * (p : ℤ) = (m : ℤ) * (m : ℤ) * w := by
            rcases h2u_cases with hu' | hu' <;> rcases h2v_cases with hv' | hv'
            · refine ⟨(qa ^ 2 + qa) + 3 * (qb ^ 2 + qb) + 1, ?_⟩
              have h4 : 4 * ((m : ℤ) * (p : ℤ)) =
                  4 * ((m : ℤ) * (m : ℤ) * ((qa ^ 2 + qa) + 3 * (qb ^ 2 + qb) + 1)) := by
                rw [← hab, h4m, hu', hv']; ring
              linarith
            · refine ⟨(qa ^ 2 + qa) + 3 * (qb ^ 2 - qb) + 1, ?_⟩
              have h4 : 4 * ((m : ℤ) * (p : ℤ)) =
                  4 * ((m : ℤ) * (m : ℤ) * ((qa ^ 2 + qa) + 3 * (qb ^ 2 - qb) + 1)) := by
                rw [← hab, h4m, hu', hv']; ring
              linarith
            · refine ⟨(qa ^ 2 - qa) + 3 * (qb ^ 2 + qb) + 1, ?_⟩
              have h4 : 4 * ((m : ℤ) * (p : ℤ)) =
                  4 * ((m : ℤ) * (m : ℤ) * ((qa ^ 2 - qa) + 3 * (qb ^ 2 + qb) + 1)) := by
                rw [← hab, h4m, hu', hv']; ring
              linarith
            · refine ⟨(qa ^ 2 - qa) + 3 * (qb ^ 2 - qb) + 1, ?_⟩
              have h4 : 4 * ((m : ℤ) * (p : ℤ)) =
                  4 * ((m : ℤ) * (m : ℤ) * ((qa ^ 2 - qa) + 3 * (qb ^ 2 - qb) + 1)) := by
                rw [← hab, h4m, hu', hv']; ring
              linarith
          exact hdiv4
        exact hnot_dvd_p ((mul_dvd_mul_iff_left (ne_of_gt hmZ)).mp hm2dvd)
      let k : ℕ := kZ.toNat
      have hk_cast : (k : ℤ) = kZ := Int.toNat_of_nonneg hkZ_nonneg
      have hk_lt : k < m := by omega
      have hk_ge1 : 1 ≤ k := by omega
      have hA : (m : ℤ) ∣ (a * u + 3 * b * v) := by
        refine ⟨kZ + qa * u + 3 * qb * v, ?_⟩
        rw [ha_eq, hb_eq]
        linear_combination hkZ
      have hB : (m : ℤ) ∣ (b * u - a * v) := by
        refine ⟨qb * u - qa * v, ?_⟩
        rw [ha_eq, hb_eq]; ring
      obtain ⟨a', ha'⟩ := hA
      obtain ⟨b', hb'⟩ := hB
      have hnorm : (m : ℤ) ^ 2 * (a' ^ 2 + 3 * b' ^ 2) = (m : ℤ) ^ 2 * ((k : ℤ) * (p : ℤ)) := by
        have hcomp : (a * u + 3 * b * v) ^ 2 + 3 * (b * u - a * v) ^ 2 =
            (a ^ 2 + 3 * b ^ 2) * (u ^ 2 + 3 * v ^ 2) := by ring
        rw [ha', hb', hab, hkZ, ← hk_cast] at hcomp
        linarith
      have hnew : a' ^ 2 + 3 * b' ^ 2 = (k : ℤ) * (p : ℤ) :=
        mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hmZ)) hnorm
      exact ih k hk_lt hk_ge1 (lt_trans hk_lt hmp) ⟨a', b', hnew⟩

private lemma prime_one_mod_three_rep {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    ∃ a b : ℕ, p = a ^ 2 + 3 * b ^ 2 := by
  have hp7 : 7 ≤ p := by
    have := hp.two_le
    by_contra hlt
    interval_cases p <;> (try norm_num at hp) <;> omega
  obtain ⟨x, hxabs, ⟨mZ, hmZ⟩⟩ := neg_three_dvd_sq_add_three hp hp3
  have hmZ_pos : 0 < mZ := by
    have hpos : (0 : ℤ) < x ^ 2 + 3 := by positivity
    have hpZ : (0 : ℤ) < (p : ℤ) := by omega
    nlinarith only [hmZ, hpos, hpZ]
  have hmZ_lt : mZ < (p : ℤ) := by
    have hx2 : 4 * x ^ 2 < (p : ℤ) ^ 2 := by
      have := sq_abs x
      nlinarith only [hxabs, this, abs_nonneg x]
    have hpZ : (7 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp7
    nlinarith only [hmZ, hx2, hpZ]
  let m : ℕ := mZ.toNat
  have hm_cast : (m : ℤ) = mZ := Int.toNat_of_nonneg (le_of_lt hmZ_pos)
  exact descent_rep3 hp m (by omega) (by omega) ⟨x, 1, by rw [hm_cast]; linarith⟩

private lemma rep3_of_even_two_mod_three :
    ∀ N : ℕ, 0 < N →
      (∀ p : ℕ, p.Prime → p % 3 = 2 → Even (padicValNat p N)) →
      ∃ a b : ℕ, N = a ^ 2 + 3 * b ^ 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hNpos heven
    by_cases h1 : N = 1
    · exact ⟨1, 0, by omega⟩
    · let p := N.minFac
      have hp : p.Prime := Nat.minFac_prime h1
      have hpdvd : p ∣ N := Nat.minFac_dvd N
      have : Fact p.Prime := ⟨hp⟩
      have hmod3 : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
      rcases hmod3 with h0 | h1m | h2m
      · have hp3 : p = 3 := by
          have h3dvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
          rcases hp.eq_one_or_self_of_dvd 3 h3dvd with h | h <;> omega
        rw [hp3] at hpdvd
        obtain ⟨M, hM⟩ := hpdvd
        have hMpos : 0 < M := Nat.pos_of_mul_pos_left (hM ▸ hNpos)
        have hMlt : M < N := by omega
        have hMeven : ∀ q : ℕ, q.Prime → q % 3 = 2 → Even (padicValNat q M) := by
          intro q hq hq2
          have : Fact q.Prime := ⟨hq⟩
          have hqne : q ≠ 3 := by omega
          have hval : padicValNat q (3 * M) = padicValNat q 3 + padicValNat q M :=
            padicValNat.mul (by decide) hMpos.ne'
          have hv3 : padicValNat q 3 = 0 := padicValNat.eq_zero_of_not_dvd (by
            intro hd
            rcases Nat.prime_three.eq_one_or_self_of_dvd q hd with h | h <;> omega)
          rw [hv3, zero_add] at hval
          rw [← hval, ← hM]
          exact heven q hq hq2
        rw [hM]
        exact rep3_mul ⟨0, 1, by norm_num⟩ (ih M hMlt hMpos hMeven)
      · obtain ⟨M, hM⟩ := hpdvd
        have hMpos : 0 < M := Nat.pos_of_mul_pos_left (hM ▸ hNpos)
        have hMlt : M < N := hM ▸ lt_mul_of_one_lt_left hMpos hp.one_lt
        have hMeven : ∀ q : ℕ, q.Prime → q % 3 = 2 → Even (padicValNat q M) := by
          intro q hq hq2
          have : Fact q.Prime := ⟨hq⟩
          have hqne : q ≠ p := by omega
          have hval : padicValNat q (p * M) = padicValNat q p + padicValNat q M :=
            padicValNat.mul hp.ne_zero hMpos.ne'
          have hvp : padicValNat q p = 0 := padicValNat.eq_zero_of_not_dvd (by
            intro hd
            rcases hp.eq_one_or_self_of_dvd q hd with h | h
            · exact hq.ne_one h
            · exact hqne h)
          rw [hvp, zero_add] at hval
          rw [← hval, ← hM]
          exact heven q hq hq2
        rw [hM]
        exact rep3_mul (prime_one_mod_three_rep hp h1m) (ih M hMlt hMpos hMeven)
      · have hval_pos : 1 ≤ padicValNat p N := one_le_padicValNat_of_dvd hNpos.ne' hpdvd
        have hval_even : Even (padicValNat p N) := heven p hp h2m
        have hval_ge2 : 2 ≤ padicValNat p N := by
          rcases hval_even with ⟨t, ht⟩
          omega
        have hp2dvd : p ^ 2 ∣ N := (padicValNat_dvd_iff_le hNpos.ne').mpr hval_ge2
        obtain ⟨M, hM⟩ := hp2dvd
        have hMpos : 0 < M := Nat.pos_of_mul_pos_left (hM ▸ hNpos)
        have hp2gt1 : 1 < p ^ 2 := by
          have := hp.two_le
          nlinarith
        have hMlt : M < N := hM ▸ lt_mul_of_one_lt_left hMpos hp2gt1
        have hMeven : ∀ q : ℕ, q.Prime → q % 3 = 2 → Even (padicValNat q M) := by
          intro q hq hq2
          have : Fact q.Prime := ⟨hq⟩
          have hval : padicValNat q (p ^ 2 * M) = padicValNat q (p ^ 2) + padicValNat q M :=
            padicValNat.mul (pow_ne_zero 2 hp.ne_zero) hMpos.ne'
          have he := heven q hq hq2
          rw [hM, hval] at he
          by_cases hqp : q = p
          · subst hqp
            rw [padicValNat.prime_pow] at he
            rcases he with ⟨t, ht⟩
            exact ⟨t - 1, by omega⟩
          · have hvp : padicValNat q (p ^ 2) = 0 := padicValNat.eq_zero_of_not_dvd (by
              intro hd
              have hd' : q ∣ p := hq.dvd_of_dvd_pow hd
              rcases hp.eq_one_or_self_of_dvd q hd' with h | h
              · exact hq.ne_one h
              · exact hqp h)
            rw [hvp, zero_add] at he
            exact he
        obtain ⟨a, b, hMrep⟩ := ih M hMlt hMpos hMeven
        refine ⟨p * a, p * b, ?_⟩
        rw [hM, hMrep]; ring

theorem OMA.solution : OMA.R_oeis_a344058_R1_H1_R1.H1 := by
  intro N hN4 heven
  have hNpos : 0 < N := by omega
  obtain ⟨a, b, hN⟩ := rep3_of_even_two_mod_three N hNpos heven
  have hb_even : b % 2 = 0 := by
    by_contra hodd
    let qa := a / 2
    let qb := b / 2
    have ha_eq : a = 2 * qa + a % 2 := (Nat.div_add_mod a 2).symm
    have hb_eq : b = 2 * qb + 1 := by omega
    have hrem : a % 2 = 0 ∨ a % 2 = 1 := by omega
    rcases hrem with ha0 | ha1
    · have h1 : N = 4 * (qa ^ 2 + 3 * qb ^ 2 + 3 * qb) + 3 := by
        rw [hN, ha_eq, hb_eq, ha0]; ring
      omega
    · have h1 : N = 4 * (qa ^ 2 + qa + 3 * qb ^ 2 + 3 * qb + 1) := by
        rw [hN, ha_eq, hb_eq, ha1]; ring
      omega
  refine ⟨a, b / 2, ?_⟩
  have hb_eq : b = 2 * (b / 2) := by omega
  rw [hN]
  conv_lhs => rw [hb_eq]
  ring
