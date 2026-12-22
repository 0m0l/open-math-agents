import OMAReductions.R_oeis_a111677_R2_H2_R1

-- Step oeis-a111677.R2.H2.R1.H2: hypothesis H2 of reduction oeis-a111677.R2.H2.R1
-- Credit: @yofabrick

namespace A111677H2

lemma four_le_d_of_gt_1000 {d : ℕ} (hd : 1000 < 10 ^ d) : 4 ≤ d := by
  by_contra hlt
  have hle : d ≤ 3 := by omega
  have hpow : 10 ^ d ≤ 10 ^ 3 := Nat.pow_le_pow_right (by decide) hle
  omega

lemma prime_pow_rep {d q m b e : ℕ} (hm : m < q * q) (hq : q = 10 ^ d)
    (hb : 2 ≤ b) (he : 2 ≤ e) (hpow : b ^ e = m) :
    ∃ p c : ℕ, p.Prime ∧ p < 7 * d ∧ 2 ≤ c ∧ c ^ p = m := by
  let p := e.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdvd : p ∣ e := Nat.minFac_dvd e
  let t := e / p
  have ht_pos : 1 ≤ t := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hp.pos
  have heq : p * t = e := Nat.mul_div_cancel' hdvd
  let c := b ^ t
  have hc : 2 ≤ c := by
    calc 2 ≤ b := hb
      _ = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ t := Nat.pow_le_pow_right (by omega) ht_pos
  have hcp : c ^ p = m := by
    dsimp [c]
    rw [← pow_mul, mul_comm, heq, hpow]
  have hlt_pow : 2 ^ p < 2 ^ (7 * d) := by
    calc 2 ^ p ≤ c ^ p := Nat.pow_le_pow_left hc p
      _ = m := hcp
      _ < (10 ^ d) * (10 ^ d) := by rw [← hq]; exact hm
      _ = 100 ^ d := by rw [← Nat.mul_pow]
      _ < 128 ^ d := by
        apply Nat.pow_lt_pow_left (by decide)
        by_contra hd0
        have hd0' : d = 0 := by omega
        subst hd0'
        have hpos : 0 < c ^ p := pow_pos (by omega) p
        simp [hq] at hm
        omega
      _ = 2 ^ (7 * d) := by rw [show (128 : ℕ) = 2 ^ 7 by decide, ← pow_mul]
  have hp_lt : p < 7 * d := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt_pow
  exact ⟨p, c, hp, hp_lt, hc, hcp⟩

lemma coprime_ten_of_pow_mod {q x p r : ℕ} (hq10 : 10 ∣ q) (hp : 1 ≤ p)
    (hcop : r.Coprime 10) (hmod : x ^ p % q = r) : x.Coprime 10 := by
  apply Nat.coprime_of_dvd
  intro t ht htx ht10
  have htq : t ∣ q := dvd_trans ht10 hq10
  have htxp : t ∣ x ^ p := dvd_trans htx (dvd_pow_self x (by omega))
  have htr : t ∣ r := by
    rw [← hmod]
    have hdiv := Nat.div_add_mod (x ^ p) q
    have hq_mul : t ∣ q * (x ^ p / q) := dvd_mul_of_dvd_left htq _
    exact (Nat.dvd_add_right hq_mul).mp (hdiv.symm ▸ htxp)
  have ht1 : t ∣ 1 := by
    have := Nat.dvd_gcd htr ht10
    rwa [hcop.gcd_eq_one] at this
  exact ht.not_isUnit (isUnit_iff_eq_one.mpr (Nat.dvd_one.mp ht1))

lemma coprime_of_pow_mod_eq {N p r x : ℕ} (hp1 : 1 ≤ p)
    (hr : r.Coprime N) (hmod : x ^ p % N = r % N) : x.Coprime N := by
  have hpx : (x ^ p).Coprime N := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hr
  rw [← Nat.succ_pred_eq_of_pos hp1, pow_succ'] at hpx
  exact Nat.Coprime.coprime_dvd_left (dvd_mul_right x (x ^ p.pred)) hpx

lemma pow_inj_of_coprime_totient {N p r : ℕ} (hN1 : 1 < N) (hp1 : 1 ≤ p)
    (hp_cop : p.Coprime N.totient) (hr : r.Coprime N) :
    ∀ x ∈ (Finset.range N).filter (fun x => x ^ p % N = r % N),
    ∀ y ∈ (Finset.range N).filter (fun x => x ^ p % N = r % N), x = y := by
  intro x hx y hy
  simp only [Finset.mem_filter, Finset.mem_range] at hx hy
  rcases hx with ⟨hxN, hxm⟩
  rcases hy with ⟨hyN, hym⟩
  have hN0 : N ≠ 0 := by omega
  have : NeZero N := ⟨hN0⟩
  have hx_cop : x.Coprime N := coprime_of_pow_mod_eq hp1 hr hxm
  have hy_cop : y.Coprime N := coprime_of_pow_mod_eq hp1 hr hym
  let ux : (ZMod N)ˣ := ZMod.unitOfCoprime x hx_cop
  let uy : (ZMod N)ˣ := ZMod.unitOfCoprime y hy_cop
  have hpow_eq : ux ^ p = uy ^ p := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
      ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime,
      ← Nat.cast_pow, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
    exact hxm.trans hym.symm
  have huxy : ux = uy := by
    rcases Nat.eq_or_lt_of_le (Fintype.card_pos (α := (ZMod N)ˣ)) with hcard1 | hcard1
    · have : Subsingleton (ZMod N)ˣ := Fintype.card_le_one_iff_subsingleton.mp hcard1.ge
      exact Subsingleton.elim ux uy
    · let M := Fintype.card (ZMod N)ˣ
      have hM_ne : M ≠ 0 := (Fintype.card_pos (α := (ZMod N)ˣ)).ne'
      have : NeZero M := ⟨hM_ne⟩
      have hφ_eq : M = N.totient := ZMod.card_units_eq_totient N
      have hp_cop' : p.Coprime M := hφ_eq ▸ hp_cop
      let up : (ZMod M)ˣ := ZMod.unitOfCoprime p hp_cop'
      let k : ℕ := ((up⁻¹ : (ZMod M)ˣ) : ZMod M).val
      have hpk_zmod : ((p * k : ℕ) : ZMod M) = (1 : ZMod M) := by
        rw [Nat.cast_mul]
        dsimp [k]
        rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime p hp_cop', ← Units.val_mul,
          mul_inv_cancel, Units.val_one]
      rw [← Nat.cast_one (R := ZMod M), ZMod.natCast_eq_natCast_iff] at hpk_zmod
      change (p * k) % M = 1 % M at hpk_zmod
      rw [Nat.mod_eq_of_lt hcard1] at hpk_zmod
      have hdiv : p * k = M * (p * k / M) + 1 := by
        have h := Nat.div_add_mod (p * k) M
        omega
      have hfix : ∀ u : (ZMod N)ˣ, u ^ (p * k) = u := by
        intro u
        rw [hdiv, pow_add, pow_mul, show u ^ M = 1 from pow_card_eq_one, one_pow, one_mul, pow_one]
      calc ux = ux ^ (p * k) := (hfix ux).symm
        _ = (ux ^ p) ^ k := by rw [pow_mul]
        _ = (uy ^ p) ^ k := by rw [hpow_eq]
        _ = uy ^ (p * k) := by rw [← pow_mul]
        _ = uy := hfix uy
  have hcast : (x : ZMod N) = (y : ZMod N) := by
    have := congrArg Units.val huxy
    simpa [ux, uy] using this
  rw [ZMod.natCast_eq_natCast_iff] at hcast
  change x % N = y % N at hcast
  rwa [Nat.mod_eq_of_lt hxN, Nat.mod_eq_of_lt hyN] at hcast

lemma totient_ten_pow_coprime {d p : ℕ} (hd : 1 ≤ d) (hp : p.Prime)
    (hp2 : p ≠ 2) (hp5 : p ≠ 5) : p.Coprime (10 ^ d).totient := by
  have h10 : 10 ^ d = 2 ^ d * 5 ^ d := by rw [← Nat.mul_pow]
  have hcop25 : (2 ^ d).Coprime (5 ^ d) := (by decide : Nat.Coprime 2 5).pow d d
  rw [h10, Nat.totient_mul hcop25,
    Nat.totient_prime_pow Nat.prime_two hd,
    Nat.totient_prime_pow (by decide : Nat.Prime 5) hd]
  have hp2c : p.Coprime 2 := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hdvd
    exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp.ne_one)
  have hp5c : p.Coprime 5 := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hdvd
    exact hp5 ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hdvd |>.resolve_left hp.ne_one)
  have hp4c : p.Coprime (5 - 1) := by
    change p.Coprime (2 * 2)
    exact hp2c.mul_right hp2c
  exact ((hp2c.pow_right _).mul_right (by norm_num)).mul_right ((hp5c.pow_right _).mul_right hp4c)

lemma crt_card_le {d : ℕ} (S : Finset ℕ) (hS : ∀ x ∈ S, x < 10 ^ d) :
    S.card ≤ (S.image (· % 2 ^ d)).card * (S.image (· % 5 ^ d)).card := by
  let f : ℕ → ℕ × ℕ := fun x => (x % 2 ^ d, x % 5 ^ d)
  have hinj : Set.InjOn f S := by
    intro x hx y hy hxy
    have h2 : x ≡ y [MOD 2 ^ d] := congrArg Prod.fst hxy
    have h5 : x ≡ y [MOD 5 ^ d] := congrArg Prod.snd hxy
    have hcop : (2 ^ d).Coprime (5 ^ d) := (by decide : Nat.Coprime 2 5).pow d d
    have h10 : x ≡ y [MOD 2 ^ d * 5 ^ d] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h2, h5⟩
    have hm : 2 ^ d * 5 ^ d = 10 ^ d := by rw [← Nat.mul_pow]
    rw [hm] at h10
    change x % 10 ^ d = y % 10 ^ d at h10
    rwa [Nat.mod_eq_of_lt (hS x hx), Nat.mod_eq_of_lt (hS y hy)] at h10
  calc S.card ≤ ((S.image (· % 2 ^ d)) ×ˢ (S.image (· % 5 ^ d))).card := by
        apply Finset.card_le_card_of_injOn f
        · intro x hx
          exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hx⟩
        · exact hinj
    _ = (S.image (· % 2 ^ d)).card * (S.image (· % 5 ^ d)).card := Finset.card_product _ _

lemma isCoprime_int_prime_pow {p : ℕ} (hp : p.Prime) (d : ℕ) {z : ℤ}
    (hnd : ¬ (p : ℤ) ∣ z) : IsCoprime ((p : ℤ) ^ d) z := by
  apply IsCoprime.pow_left
  exact (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).coprime_iff_not_dvd.mpr hnd

lemma int_mod_modEq (x m : ℕ) : ((x % m : ℕ) : ℤ) ≡ (x : ℤ) [ZMOD m] := by
  rw [Int.natCast_emod]
  exact Int.mod_modEq (x : ℤ) m

lemma mod_five_pow_sq_le_two {d r : ℕ} (hd : 1 ≤ d) (hcop : r.Coprime 10)
    (S : Finset ℕ) (hS : ∀ x ∈ S, x < 10 ^ d ∧ x ^ 2 % 10 ^ d = r) :
    (S.image (· % 5 ^ d)).card ≤ 2 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  let M := 5 ^ d
  have hM_pos : 0 < M := Nat.pow_pos (by decide)
  let a := x₀ % M
  have ha_lt : a < M := Nat.mod_lt _ hM_pos
  have hsub : S.image (· % M) ⊆ {a, (M - a) % M} := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    have hq10 : 10 ∣ 10 ^ d := dvd_pow_self 10 (by omega)
    have hx_cop10 : x.Coprime 10 := coprime_ten_of_pow_mod hq10 (by omega) hcop (hS x hx).2
    have hx_cop5 : x.Coprime 5 := hx_cop10.coprime_dvd_right (by decide : 5 ∣ 10)
    have hM_dvd_q : M ∣ 10 ^ d := ⟨2 ^ d, by dsimp [M]; rw [mul_comm, ← Nat.mul_pow]⟩
    have hmod_sq : x ^ 2 % M = x₀ ^ 2 % M := by
      have hx2 : x ^ 2 % M = (x ^ 2 % 10 ^ d) % M := (Nat.mod_mod_of_dvd _ hM_dvd_q).symm
      have hx02 : x₀ ^ 2 % M = (x₀ ^ 2 % 10 ^ d) % M := (Nat.mod_mod_of_dvd _ hM_dvd_q).symm
      rw [hx2, (hS x hx).2, hx02, (hS x₀ hx₀).2]
    have hdvd_sq : ((5 : ℤ) ^ d) ∣ ((x : ℤ) - x₀) * ((x : ℤ) + x₀) := by
      have hsq : ((x : ℤ) - x₀) * ((x : ℤ) + x₀) = (x ^ 2 : ℕ) - (x₀ ^ 2 : ℕ) := by push_cast; ring
      rw [hsq]
      exact Int.ModEq.dvd (by
        change ((x₀ ^ 2 : ℕ) : ℤ) % ((5 ^ d : ℕ) : ℤ) = ((x ^ 2 : ℕ) : ℤ) % ((5 ^ d : ℕ) : ℤ)
        norm_cast
        exact hmod_sq.symm)
    have hnot_both : ¬ ((5 : ℤ) ∣ (x : ℤ) - x₀ ∧ (5 : ℤ) ∣ (x : ℤ) + x₀) := by
      rintro ⟨h1, h2⟩
      have h2x : (5 : ℤ) ∣ 2 * (x : ℤ) := by
        rw [show (2 : ℤ) * x = ((x : ℤ) - x₀) + ((x : ℤ) + x₀) by ring]
        exact dvd_add h1 h2
      have h2x_nat : 5 ∣ 2 * x := by exact_mod_cast h2x
      rcases ((by decide : Nat.Prime 5).dvd_mul).mp h2x_nat with h | h
      · exact absurd h (by decide)
      · have := Nat.dvd_gcd h (dvd_refl 5)
        rw [hx_cop5.gcd_eq_one] at this
        omega
    have hor : (M : ℤ) ∣ (x : ℤ) - x₀ ∨ (M : ℤ) ∣ (x : ℤ) + x₀ := by
      by_cases h5 : (5 : ℤ) ∣ (x : ℤ) - x₀
      · left
        have hnd : ¬ (5 : ℤ) ∣ (x : ℤ) + x₀ := fun h => hnot_both ⟨h5, h⟩
        have hcopZ : IsCoprime ((5 : ℤ) ^ d) ((x : ℤ) + x₀) :=
          isCoprime_int_prime_pow (by decide : Nat.Prime 5) d hnd
        have hdvd_sw : ((5 : ℤ) ^ d) ∣ ((x : ℤ) + x₀) * ((x : ℤ) - x₀) := by
          rw [mul_comm]; exact hdvd_sq
        exact hcopZ.dvd_of_dvd_mul_left hdvd_sw
      · right
        have hcopZ : IsCoprime ((5 : ℤ) ^ d) ((x : ℤ) - x₀) :=
          isCoprime_int_prime_pow (by decide : Nat.Prime 5) d h5
        exact hcopZ.dvd_of_dvd_mul_left hdvd_sq
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hor with hsub_dvd | hadd_dvd
    · left
      have h1 : (x : ℤ) % M = (x₀ : ℤ) % M :=
        (Int.emod_eq_emod_iff_emod_sub_eq_zero).mpr (Int.emod_eq_zero_of_dvd hsub_dvd)
      exact_mod_cast h1
    · right
      have hbx : ((x % M : ℕ) : ℤ) ≡ (x : ℤ) [ZMOD M] := int_mod_modEq x M
      have ha0 : (a : ℤ) ≡ (x₀ : ℤ) [ZMOD M] := int_mod_modEq x₀ M
      have hsum : (M : ℤ) ∣ ((x % M : ℕ) : ℤ) + (a : ℤ) := by
        have hd1 : (M : ℤ) ∣ ((x : ℤ) - (x % M : ℕ)) := Int.ModEq.dvd hbx
        have hd2 : (M : ℤ) ∣ ((x₀ : ℤ) - (a : ℕ)) := Int.ModEq.dvd ha0
        have heq : ((x % M : ℕ) : ℤ) + (a : ℤ) =
            ((x : ℤ) + x₀) - ((x : ℤ) - (x % M : ℕ)) - ((x₀ : ℤ) - (a : ℕ)) := by ring
        rw [heq]
        exact dvd_sub (dvd_sub hadd_dvd hd1) hd2
      obtain ⟨k, hk⟩ := hsum
      have hblt : x % M < M := Nat.mod_lt _ hM_pos
      have hMz : (0 : ℤ) < M := by exact_mod_cast hM_pos
      have haz : (a : ℤ) < M := by exact_mod_cast ha_lt
      have hbz : ((x % M : ℕ) : ℤ) < M := by exact_mod_cast hblt
      have hk1 : k = 0 ∨ k = 1 := by
        have hlo : 0 ≤ k := by nlinarith
        have hhi : k ≤ 1 := by nlinarith
        omega
      rcases hk1 with rfl | rfl
      · have hb0 : x % M = 0 := by omega
        have ha_zero : a = 0 := by omega
        simp [hb0, ha_zero]
      · have hsum_nat : x % M + a = M := by omega
        have ha_pos : 0 < a := by omega
        rw [show x % M = M - a by omega]
        exact (Nat.mod_eq_of_lt (by omega)).symm
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _ |>.trans (by simp))

lemma mod_two_pow_sq_le_four {d r : ℕ} (hd : 1 ≤ d) (hcop : r.Coprime 10)
    (S : Finset ℕ) (hS : ∀ x ∈ S, x < 10 ^ d ∧ x ^ 2 % 10 ^ d = r) :
    (S.image (· % 2 ^ d)).card ≤ 4 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  let M := 2 ^ (d - 1)
  have hM_pos : 0 < M := Nat.pow_pos (by decide)
  have h2M : 2 ^ d = 2 * M := by
    rw [show d = (d - 1) + 1 by omega, pow_succ']
  let b₀ := x₀ % 2 ^ d
  have hb₀_lt : b₀ < 2 * M := by rw [← h2M]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
  let T : Finset ℕ := {b₀ % M, b₀ % M + M, (2 * M - b₀) % M, (2 * M - b₀) % M + M}
  have hT : T.card ≤ 4 := by
    refine (Finset.card_insert_le _ _).trans ?_
    refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
    refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
    simp
  refine (Finset.card_le_card (t := T) ?_).trans hT
  intro b hb
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
  have hq10 : 10 ∣ 10 ^ d := dvd_pow_self 10 (by omega)
  have hx_cop10 : x.Coprime 10 := coprime_ten_of_pow_mod hq10 (by omega) hcop (hS x hx).2
  have hx0_cop10 : x₀.Coprime 10 := coprime_ten_of_pow_mod hq10 (by omega) hcop (hS x₀ hx₀).2
  have hx_odd : x % 2 = 1 := by
    have hc : x.Coprime 2 := hx_cop10.coprime_dvd_right (by decide : 2 ∣ 10)
    by_contra h
    have h0 : x % 2 = 0 := by omega
    have h2 : 2 ∣ x := Nat.dvd_of_mod_eq_zero h0
    have := Nat.dvd_gcd h2 (dvd_refl 2)
    rw [hc.gcd_eq_one] at this
    omega
  have hx0_odd : x₀ % 2 = 1 := by
    have hc : x₀.Coprime 2 := hx0_cop10.coprime_dvd_right (by decide : 2 ∣ 10)
    by_contra h
    have h0 : x₀ % 2 = 0 := by omega
    have h2 : 2 ∣ x₀ := Nat.dvd_of_mod_eq_zero h0
    have := Nat.dvd_gcd h2 (dvd_refl 2)
    rw [hc.gcd_eq_one] at this
    omega
  have h2d_dvd_q : 2 ^ d ∣ 10 ^ d := ⟨5 ^ d, by rw [← Nat.mul_pow]⟩
  have hmod_sq : x ^ 2 % 2 ^ d = x₀ ^ 2 % 2 ^ d := by
    have hx2 : x ^ 2 % 2 ^ d = (x ^ 2 % 10 ^ d) % 2 ^ d := (Nat.mod_mod_of_dvd _ h2d_dvd_q).symm
    have hx02 : x₀ ^ 2 % 2 ^ d = (x₀ ^ 2 % 10 ^ d) % 2 ^ d := (Nat.mod_mod_of_dvd _ h2d_dvd_q).symm
    rw [hx2, (hS x hx).2, hx02, (hS x₀ hx₀).2]
  have hdvd_sq : ((2 : ℤ) ^ d) ∣ ((x : ℤ) - x₀) * ((x : ℤ) + x₀) := by
    have hsq : ((x : ℤ) - x₀) * ((x : ℤ) + x₀) = (x ^ 2 : ℕ) - (x₀ ^ 2 : ℕ) := by push_cast; ring
    rw [hsq]
    exact Int.ModEq.dvd (by
      change ((x₀ ^ 2 : ℕ) : ℤ) % ((2 : ℕ) ^ d) = ((x ^ 2 : ℕ) : ℤ) % ((2 : ℕ) ^ d)
      norm_cast
      exact hmod_sq.symm)
  have hnot_both4 : ¬ ((4 : ℤ) ∣ (x : ℤ) - x₀ ∧ (4 : ℤ) ∣ (x : ℤ) + x₀) := by
    rintro ⟨h1, h2⟩
    have h2x0 : (4 : ℤ) ∣ 2 * (x₀ : ℤ) := by
      rw [show 2 * (x₀ : ℤ) = ((x : ℤ) + x₀) - ((x : ℤ) - x₀) by ring]
      exact dvd_sub h2 h1
    omega
  have hor : (M : ℤ) ∣ (x : ℤ) - x₀ ∨ (M : ℤ) ∣ (x : ℤ) + x₀ := by
    by_cases h4 : (4 : ℤ) ∣ (x : ℤ) - x₀
    · left
      have hnot4 : ¬ (4 : ℤ) ∣ (x : ℤ) + x₀ := fun h => hnot_both4 ⟨h4, h⟩
      have heven : (2 : ℤ) ∣ (x : ℤ) + x₀ := by omega
      obtain ⟨k, hk⟩ := heven
      have hk_odd : ¬ (2 : ℤ) ∣ k := fun ⟨m, hm⟩ => hnot4 ⟨m, by rw [hk, hm]; ring⟩
      have h2d_eq : (2 : ℤ) ^ d = 2 * (M : ℤ) := by exact_mod_cast h2M
      rw [h2d_eq, hk] at hdvd_sq
      have hdvd' : ((2 : ℤ) ^ (d - 1)) ∣ ((x : ℤ) - x₀) * k := by
        have hmul : 2 * (M : ℤ) ∣ 2 * (((x : ℤ) - x₀) * k) := by
          convert hdvd_sq using 1
          ring
        have hdvdM := (mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)).mp hmul
        exact_mod_cast hdvdM
      have hcopZ : IsCoprime ((2 : ℤ) ^ (d - 1)) k :=
        isCoprime_int_prime_pow Nat.prime_two (d - 1) hk_odd
      exact hcopZ.dvd_of_dvd_mul_right hdvd'
    · right
      have heven : (2 : ℤ) ∣ (x : ℤ) - x₀ := by omega
      obtain ⟨k, hk⟩ := heven
      have hk_odd : ¬ (2 : ℤ) ∣ k := fun ⟨m, hm⟩ => h4 ⟨m, by rw [hk, hm]; ring⟩
      have h2d_eq : (2 : ℤ) ^ d = 2 * (M : ℤ) := by exact_mod_cast h2M
      rw [h2d_eq, hk] at hdvd_sq
      have hdvd' : ((2 : ℤ) ^ (d - 1)) ∣ k * ((x : ℤ) + x₀) := by
        have hmul : 2 * (M : ℤ) ∣ 2 * (k * ((x : ℤ) + x₀)) := by
          convert hdvd_sq using 1
          ring
        have hdvdM := (mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)).mp hmul
        exact_mod_cast hdvdM
      have hcopZ : IsCoprime ((2 : ℤ) ^ (d - 1)) k :=
        isCoprime_int_prime_pow Nat.prime_two (d - 1) hk_odd
      exact hcopZ.dvd_of_dvd_mul_left hdvd'
  have hb_lt : x % 2 ^ d < 2 * M := by rw [← h2M]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hM_dvd_2d : (M : ℤ) ∣ (2 ^ d : ℕ) := by
    exact_mod_cast (⟨2, by rw [h2M]; ring⟩ : M ∣ 2 ^ d)
  have hbx : ((x % 2 ^ d : ℕ) : ℤ) ≡ (x : ℤ) [ZMOD M] :=
    (int_mod_modEq x (2 ^ d)).of_dvd hM_dvd_2d
  have ha0 : (b₀ : ℤ) ≡ (x₀ : ℤ) [ZMOD M] :=
    (int_mod_modEq x₀ (2 ^ d)).of_dvd hM_dvd_2d
  have hsplit_M : ∀ y : ℕ, y < 2 * M → y = y % M ∨ y = y % M + M := by
    intro y hy
    by_cases hyM : y < M
    · left; exact (Nat.mod_eq_of_lt hyM).symm
    · right
      have hge : M ≤ y := by omega
      have hsub : y % M = (y - M) % M := Nat.mod_eq_sub_mod hge
      have hsub2 : (y - M) % M = y - M := Nat.mod_eq_of_lt (by omega)
      rw [hsub, hsub2]
      omega
  simp only [T, Finset.mem_insert, Finset.mem_singleton]
  rcases hor with hsub_dvd | hadd_dvd
  · have hmodM : (x % 2 ^ d) % M = b₀ % M := by
      have : ((x % 2 ^ d : ℕ) : ℤ) % M = (b₀ : ℤ) % M := by
        have h1 : (x : ℤ) % M = (x₀ : ℤ) % M :=
          (Int.emod_eq_emod_iff_emod_sub_eq_zero).mpr (Int.emod_eq_zero_of_dvd hsub_dvd)
        have h2 : ((x % 2 ^ d : ℕ) : ℤ) % M = (x : ℤ) % M := hbx
        have h3 : (b₀ : ℤ) % M = (x₀ : ℤ) % M := ha0
        linarith
      exact_mod_cast this
    rcases hsplit_M (x % 2 ^ d) hb_lt with h | h
    · left; omega
    · right; left; omega
  · have hmodM : (x % 2 ^ d) % M = (2 * M - b₀) % M := by
      have hd1 : (M : ℤ) ∣ ((x : ℤ) - ((x % 2 ^ d : ℕ) : ℤ)) := Int.ModEq.dvd hbx
      have hd2 : (M : ℤ) ∣ ((x₀ : ℤ) - (b₀ : ℤ)) := Int.ModEq.dvd ha0
      have hd3 : (M : ℤ) ∣ ((x % 2 ^ d : ℕ) : ℤ) + (b₀ : ℤ) := by
        have heq : ((x % 2 ^ d : ℕ) : ℤ) + (b₀ : ℤ) =
            ((x : ℤ) + x₀) - ((x : ℤ) - ((x % 2 ^ d : ℕ) : ℤ)) - ((x₀ : ℤ) - (b₀ : ℤ)) := by ring
        rw [heq]
        exact dvd_sub (dvd_sub hadd_dvd hd1) hd2
      have hd4 : (M : ℤ) ∣ ((x % 2 ^ d : ℕ) : ℤ) - ((2 * M - b₀ : ℕ) : ℤ) := by
        have hb0_le : b₀ ≤ 2 * M := hb₀_lt.le
        have heq : ((x % 2 ^ d : ℕ) : ℤ) - ((2 * M - b₀ : ℕ) : ℤ) =
            (((x % 2 ^ d : ℕ) : ℤ) + (b₀ : ℤ)) - 2 * (M : ℤ) := by
          rw [Nat.cast_sub hb0_le]; push_cast; ring
        rw [heq]
        exact dvd_sub hd3 ⟨2, by ring⟩
      have heqZ : ((x % 2 ^ d : ℕ) : ℤ) % M = ((2 * M - b₀ : ℕ) : ℤ) % M :=
        (Int.emod_eq_emod_iff_emod_sub_eq_zero).mpr (Int.emod_eq_zero_of_dvd hd4)
      exact_mod_cast heqZ
    rcases hsplit_M (x % 2 ^ d) hb_lt with h | h
    · right; right; left; omega
    · right; right; right; omega

lemma mod_five_pow_fifth_le_five {d r : ℕ} (hd : 1 ≤ d) (hcop : r.Coprime 10)
    (S : Finset ℕ) (hS : ∀ x ∈ S, x < 10 ^ d ∧ x ^ 5 % 10 ^ d = r) :
    (S.image (· % 5 ^ d)).card ≤ 5 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  let M := 5 ^ d
  have hM_pos : 0 < M := Nat.pow_pos (by decide)
  have hM_ne : M ≠ 0 := hM_pos.ne'
  have : NeZero M := ⟨hM_ne⟩
  have hq10 : 10 ∣ 10 ^ d := dvd_pow_self 10 (by omega)
  have hM_dvd_q : M ∣ 10 ^ d := ⟨2 ^ d, by dsimp [M]; rw [mul_comm, ← Nat.mul_pow]⟩
  have hx0_cop10 : x₀.Coprime 10 := coprime_ten_of_pow_mod hq10 (by omega) hcop (hS x₀ hx₀).2
  have hx0_copM : x₀.Coprime M := (hx0_cop10.coprime_dvd_right (by decide : 5 ∣ 10)).pow_right d
  let u₀ : (ZMod M)ˣ := ZMod.unitOfCoprime x₀ hx0_copM
  have : IsCyclic (ZMod M)ˣ := ZMod.isCyclic_units_of_prime_pow 5 (by decide) (by decide) d
  let K : Subgroup (ZMod M)ˣ := (powMonoidHom 5 : (ZMod M)ˣ →* (ZMod M)ˣ).ker
  have hK_card : Nat.card K ≤ 5 := by
    change Nat.card (powMonoidHom 5 : (ZMod M)ˣ →* (ZMod M)ˣ).ker ≤ 5
    rw [IsCyclic.card_powMonoidHom_ker]
    exact Nat.gcd_le_right _ (by decide)
  let C := S.image (· % M)
  have hmem_cop : ∀ b ∈ C, b < M ∧ b.Coprime M ∧ (b : ZMod M) ^ 5 = (u₀ : ZMod M) ^ 5 := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    have hlt : x % M < M := Nat.mod_lt _ hM_pos
    have hx_cop10 : x.Coprime 10 := coprime_ten_of_pow_mod hq10 (by omega) hcop (hS x hx).2
    have hx_copM : x.Coprime M := (hx_cop10.coprime_dvd_right (by decide : 5 ∣ 10)).pow_right d
    have hbmod : (x % M).Coprime M := by
      rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]
      exact hx_copM.gcd_eq_one
    have hpow : ((x % M : ℕ) : ZMod M) ^ 5 = (u₀ : ZMod M) ^ 5 := by
      rw [ZMod.natCast_mod]
      change (x : ZMod M) ^ 5 = (ZMod.unitOfCoprime x₀ hx0_copM : ZMod M) ^ 5
      rw [ZMod.coe_unitOfCoprime, ← Nat.cast_pow, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
      have hx5 : x ^ 5 % M = (x ^ 5 % 10 ^ d) % M := (Nat.mod_mod_of_dvd _ hM_dvd_q).symm
      have hx05 : x₀ ^ 5 % M = (x₀ ^ 5 % 10 ^ d) % M := (Nat.mod_mod_of_dvd _ hM_dvd_q).symm
      change x ^ 5 % M = x₀ ^ 5 % M
      rw [hx5, (hS x hx).2, hx05, (hS x₀ hx₀).2]
    exact ⟨hlt, hbmod, hpow⟩
  let g : C → K := fun ⟨b, hb⟩ =>
    let hb_info := hmem_cop b hb
    let u := ZMod.unitOfCoprime b hb_info.2.1
    ⟨u * u₀⁻¹, by
      rw [MonoidHom.mem_ker, powMonoidHom_apply, mul_pow, inv_pow, mul_eq_one_iff_eq_inv,
        inv_inv]
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
      dsimp [u]
      rw [ZMod.coe_unitOfCoprime]
      exact hb_info.2.2⟩
  have hginj : Function.Injective g := by
    rintro ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ heq
    have hu_eq : ZMod.unitOfCoprime b₁ (hmem_cop b₁ hb₁).2.1 * u₀⁻¹ =
        ZMod.unitOfCoprime b₂ (hmem_cop b₂ hb₂).2.1 * u₀⁻¹ :=
      congrArg Subtype.val heq
    have hu_eq' : ZMod.unitOfCoprime b₁ (hmem_cop b₁ hb₁).2.1 =
        ZMod.unitOfCoprime b₂ (hmem_cop b₂ hb₂).2.1 := mul_right_cancel hu_eq
    have hcast : (b₁ : ZMod M) = (b₂ : ZMod M) := by
      have := congrArg Units.val hu_eq'
      simpa using this
    rw [ZMod.natCast_eq_natCast_iff] at hcast
    change b₁ % M = b₂ % M at hcast
    have hb1_lt := (hmem_cop b₁ hb₁).1
    have hb2_lt := (hmem_cop b₂ hb₂).1
    rw [Nat.mod_eq_of_lt hb1_lt, Nat.mod_eq_of_lt hb2_lt] at hcast
    exact Subtype.ext hcast
  have hle : Nat.card C ≤ Nat.card K := Nat.card_le_card_of_injective g hginj
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hle
  exact hle.trans hK_card

theorem main : OMA.R_oeis_a111677_R2_H2_R1.H2 := by
  classical
  intro d r q hq hr hcop
  have hd : 4 ≤ d := four_le_d_of_gt_1000 hq
  have hd1 : 1 ≤ d := by omega
  let Sset : Set ℕ := {m : ℕ | m < q * q ∧ m % q = r ∧ ∃ b e : ℕ, 2 ≤ b ∧ 2 ≤ e ∧ b ^ e = m}
  let S : Finset ℕ := (Finset.range (q * q)).filter
    (fun m => m % q = r ∧ ∃ b e : ℕ, 2 ≤ b ∧ 2 ≤ e ∧ b ^ e = m)
  have hS_coe : (S : Set ℕ) = Sset := by
    ext m
    simp [S, Sset]
  rw [show Set.ncard Sset = S.card by rw [← hS_coe, Set.ncard_coe_finset]]
  let sols (p : ℕ) : Finset ℕ := (Finset.range q).filter (fun x => x ^ p % q = r)
  let P_all : Finset ℕ := (Finset.range (7 * d)).filter Nat.Prime
  let P_other : Finset ℕ := P_all \ {2, 5}
  have hS_cover : S ⊆ (sols 2).image (· ^ 2) ∪ (sols 5).image (· ^ 5) ∪
      P_other.biUnion (fun p => (sols p).image (· ^ p)) := by
    intro m hm
    simp only [S, Finset.mem_filter, Finset.mem_range] at hm
    rcases hm with ⟨hmq, hmr, b, e, hb, he, hpow⟩
    obtain ⟨p, c, hp, hp_lt, hc, hcp⟩ := prime_pow_rep hmq rfl hb he hpow
    have hcp_lt : c < q := by
      by_contra hge
      have hc2 : q * q ≤ c * c := Nat.mul_le_mul (by omega) (by omega)
      have hpow2 : c * c ≤ c ^ p := by
        rw [← sq]
        exact Nat.pow_le_pow_right (by omega) hp.two_le
      omega
    have hc_sol : c ∈ sols p := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hcp_lt, by rw [hcp]; exact hmr⟩
    have hm_img : m ∈ (sols p).image (· ^ p) :=
      Finset.mem_image.mpr ⟨c, hc_sol, hcp⟩
    by_cases hp2 : p = 2
    · subst hp2
      exact Finset.mem_union_left _ (Finset.mem_union_left _ hm_img)
    · by_cases hp5 : p = 5
      · subst hp5
        exact Finset.mem_union_left _ (Finset.mem_union_right _ hm_img)
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, ?_, hm_img⟩)
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp_lt, hp⟩, by simp [hp2, hp5]⟩
  have hcard_le : S.card ≤ ((sols 2).image (· ^ 2)).card + ((sols 5).image (· ^ 5)).card +
      ∑ p ∈ P_other, ((sols p).image (· ^ p)).card := by
    refine (Finset.card_le_card hS_cover).trans ?_
    refine (Finset.card_union_le _ _).trans ?_
    refine Nat.add_le_add (Finset.card_union_le _ _) Finset.card_biUnion_le
  have hsol2_sub : ∀ x ∈ sols 2, x < 10 ^ d ∧ x ^ 2 % 10 ^ d = r := by
    intro x hx
    simp only [sols, Finset.mem_filter, Finset.mem_range] at hx
    exact hx
  have hsol2 : (sols 2).card ≤ 8 := by
    calc (sols 2).card ≤ ((sols 2).image (· % 2 ^ d)).card * ((sols 2).image (· % 5 ^ d)).card :=
          crt_card_le (sols 2) (fun x hx => (hsol2_sub x hx).1)
      _ ≤ 4 * 2 := Nat.mul_le_mul (mod_two_pow_sq_le_four hd1 hcop (sols 2) hsol2_sub)
          (mod_five_pow_sq_le_two hd1 hcop (sols 2) hsol2_sub)
      _ = 8 := by decide
  have hsol5_sub : ∀ x ∈ sols 5, x < 10 ^ d ∧ x ^ 5 % 10 ^ d = r := by
    intro x hx
    simp only [sols, Finset.mem_filter, Finset.mem_range] at hx
    exact hx
  have hsol5_two : ((sols 5).image (· % 2 ^ d)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    have h2d_dvd_q : 2 ^ d ∣ 10 ^ d := ⟨5 ^ d, by rw [← Nat.mul_pow]⟩
    have hcop2 : r.Coprime (2 ^ d) := (hcop.coprime_dvd_right (by decide : 2 ∣ 10)).pow_right d
    have h5cop : (5 : ℕ).Coprime (2 ^ d).totient := by
      rw [Nat.totient_prime_pow Nat.prime_two hd1]
      exact ((by decide : Nat.Coprime 5 2).pow_right (d - 1)).mul_right (by decide)
    have hfx : x % 2 ^ d ∈ (Finset.range (2 ^ d)).filter (fun z => z ^ 5 % 2 ^ d = r % 2 ^ d) := by
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt _ (Nat.pow_pos (by decide)), ?_⟩
      rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod]
      rw [← Nat.mod_mod_of_dvd (x ^ 5) h2d_dvd_q, (hsol5_sub x hx).2]
    have hfy : y % 2 ^ d ∈ (Finset.range (2 ^ d)).filter (fun z => z ^ 5 % 2 ^ d = r % 2 ^ d) := by
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt _ (Nat.pow_pos (by decide)), ?_⟩
      rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod]
      rw [← Nat.mod_mod_of_dvd (y ^ 5) h2d_dvd_q, (hsol5_sub y hy).2]
    have h2d_gt1 : 1 < 2 ^ d := by
      calc 1 < 2 ^ 1 := by decide
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd1
    exact pow_inj_of_coprime_totient h2d_gt1 (by decide) h5cop hcop2 _ hfx _ hfy
  have hsol5 : (sols 5).card ≤ 5 := by
    calc (sols 5).card ≤ ((sols 5).image (· % 2 ^ d)).card * ((sols 5).image (· % 5 ^ d)).card :=
          crt_card_le (sols 5) (fun x hx => (hsol5_sub x hx).1)
      _ ≤ 1 * 5 := Nat.mul_le_mul hsol5_two (mod_five_pow_fifth_le_five hd1 hcop (sols 5) hsol5_sub)
      _ = 5 := by decide
  have hother : ∀ p ∈ P_other, (sols p).card ≤ 1 := by
    intro p hp_mem
    obtain ⟨hp_all, hp_not⟩ := Finset.mem_sdiff.mp hp_mem
    obtain ⟨_, hp_prime⟩ := Finset.mem_filter.mp hp_all
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp_not
    have hp_cop : p.Coprime q.totient := by
      change p.Coprime (10 ^ d).totient
      exact totient_ten_pow_coprime hd1 hp_prime hp_not.1 hp_not.2
    have hq_cop : r.Coprime q := by
      change r.Coprime (10 ^ d)
      exact hcop.pow_right d
    rw [Finset.card_le_one]
    intro x hx y hy
    have hx' : x ∈ (Finset.range q).filter (fun z => z ^ p % q = r % q) := by
      simp only [sols, Finset.mem_filter, Finset.mem_range] at hx ⊢
      exact ⟨hx.1, by rw [hx.2, Nat.mod_eq_of_lt hr]⟩
    have hy' : y ∈ (Finset.range q).filter (fun z => z ^ p % q = r % q) := by
      simp only [sols, Finset.mem_filter, Finset.mem_range] at hy ⊢
      exact ⟨hy.1, by rw [hy.2, Nat.mod_eq_of_lt hr]⟩
    exact pow_inj_of_coprime_totient (by omega) hp_prime.one_lt.le hp_cop hq_cop x hx' y hy'
  have hPother_card : P_other.card ≤ 7 * d - 2 := by
    have hsub : P_other ⊆ Finset.range (7 * d) \ {2, 5} := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_sdiff.mp hp
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hp1).1, hp2⟩
    have h25 : ({2, 5} : Finset ℕ) ⊆ Finset.range (7 * d) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
    have hcard_sdiff : (Finset.range (7 * d) \ {2, 5}).card = 7 * d - 2 := by
      rw [Finset.card_sdiff_of_subset h25, Finset.card_range, Finset.card_pair (by decide : 2 ≠ 5)]
    exact (Finset.card_le_card hsub).trans hcard_sdiff.le
  calc S.card
      ≤ ((sols 2).image (· ^ 2)).card + ((sols 5).image (· ^ 5)).card +
          ∑ p ∈ P_other, ((sols p).image (· ^ p)).card := hcard_le
    _ ≤ (sols 2).card + (sols 5).card + ∑ p ∈ P_other, (sols p).card := by
        refine Nat.add_le_add (Nat.add_le_add Finset.card_image_le Finset.card_image_le) ?_
        exact Finset.sum_le_sum fun p _ => Finset.card_image_le
    _ ≤ 8 + 5 + ∑ _p ∈ P_other, 1 := by
        refine Nat.add_le_add (Nat.add_le_add hsol2 hsol5) ?_
        exact Finset.sum_le_sum fun p hp => hother p hp
    _ = 13 + P_other.card := by simp
    _ ≤ 13 + (7 * d - 2) := Nat.add_le_add_left hPother_card 13
    _ ≤ 7 * d + 13 := by omega

end A111677H2

theorem OMA.solution : OMA.R_oeis_a111677_R2_H2_R1.H2 := A111677H2.main
