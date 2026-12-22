import OMAReductions.R_KummerVandiver_kummer_vandiver_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `KummerVandiver.kummer_vandiver.R1.H2.R1.H1`

We prove both halves of `H1`:
1. **Euler's `n`-th power residue criterion in `ZMod q`**: since `q` is prime, `(ZMod q)ˣ` is a
   cyclic group of order `q - 1`. Choosing a generator `g : (ZMod q)ˣ`, any `u ≠ 0` lifts to a
   unit `u' = g ^ k` (`k : ℕ`). From `u ^ ((q - 1) / n) = 1`, we obtain
   `q - 1 ∣ k * ((q - 1) / n)`, hence `n ∣ k` since `q - 1 = n * ((q - 1) / n)` and
   `(q - 1) / n > 0`. Writing `k = n * t`, `y := (g ^ t : ZMod q)` satisfies `y ^ n = u`.
2. **Non-vanishing of Vandiver's cyclotomic unit**: for odd `n ≥ 5`, any primitive `n`-th root
   of unity `z : ZMod q`, and any `c ∈ [1, (n - 1) / 2]`, setting `d = (c * ((n + 1) / 2)) % n`
   gives `2 * d ≡ c (mod n)` with `1 ≤ c < n`, so `n ∤ 2 * d`, hence `z ^ (2 * d) ≠ 1` and
   `z ^ d - (z ^ d)⁻¹ ≠ 0`. Since `ZMod q` is a field, the finite product is nonzero.
-/

private lemma euler_criterion {q : ℕ} [Fact q.Prime] [NeZero q] {n : ℕ} {u : ZMod q}
    (hdvd : n ∣ q - 1) (hu : u ≠ 0) (hpow : u ^ ((q - 1) / n) = 1) :
    ∃ y : ZMod q, y ^ n = u := by
  have hq : q.Prime := Fact.out
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  let u' : (ZMod q)ˣ := Units.mk0 u hu
  have hu'_val : (u' : ZMod q) = u := Units.val_mk0 hu
  have hu'_pow : u' ^ ((q - 1) / n) = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one, hu'_val, hpow]
  have hord : orderOf g = q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hq]
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg u')
  have hq1_pos : 0 < q - 1 := by
    have h2 : 2 ≤ q := hq.two_le
    omega
  have hgord : g ^ (q - 1) = 1 := by
    rw [← hord]
    exact pow_orderOf_eq_one g
  have hex_k : ∃ k : ℕ, g ^ k = u' := by
    rcases m with k | k
    · exact ⟨k, by simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hm⟩
    · refine ⟨(k + 1) * (q - 1) - (k + 1), ?_⟩
      have hle : k + 1 ≤ (k + 1) * (q - 1) := Nat.le_mul_of_pos_right (k + 1) hq1_pos
      have hpow_one : g ^ ((k + 1) * (q - 1)) = 1 := by
        rw [mul_comm, pow_mul, hgord, one_pow]
      have hmul : g ^ ((k + 1) * (q - 1) - (k + 1)) * g ^ (k + 1) = 1 := by
        rw [← pow_add, Nat.sub_add_cancel hle, hpow_one]
      have hinv : g ^ ((k + 1) * (q - 1) - (k + 1)) = (g ^ (k + 1))⁻¹ :=
        eq_inv_of_mul_eq_one_left hmul
      rw [hinv, ← hm, zpow_negSucc]
  obtain ⟨k, hgk_eq⟩ := hex_k
  have hgk_pow : g ^ (k * ((q - 1) / n)) = 1 := by
    rw [pow_mul, hgk_eq, hu'_pow]
  have hord_dvd : q - 1 ∣ k * ((q - 1) / n) := by
    conv_lhs => rw [← hord]
    exact orderOf_dvd_iff_pow_eq_one.mpr hgk_pow
  have hq_mul : n * ((q - 1) / n) = q - 1 := Nat.mul_div_cancel' hdvd
  have hqdiv_pos : 0 < (q - 1) / n := by
    by_contra h0
    have hzero : (q - 1) / n = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
    rw [hzero, mul_zero] at hq_mul
    omega
  have hnk : n ∣ k := by
    have h' : n * ((q - 1) / n) ∣ k * ((q - 1) / n) := by rwa [hq_mul]
    exact (Nat.mul_dvd_mul_iff_right hqdiv_pos).mp h'
  obtain ⟨t, ht⟩ := hnk
  refine ⟨((g ^ t : (ZMod q)ˣ) : ZMod q), ?_⟩
  rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm t n, ← ht, hgk_eq, hu'_val]

private lemma vandiver_prod_ne_zero {q : ℕ} [Fact q.Prime] {n r : ℕ} {z : ZMod q}
    (hn5 : 5 ≤ n) (hnodd : Odd n) (hz : IsPrimitiveRoot z n) :
    ((Finset.Icc 1 ((n - 1) / 2)).prod fun c =>
      let d := (c * ((n + 1) / 2)) % n
      (z ^ d - (z ^ d)⁻¹) ^ (c ^ (n - 1 - r))) ≠ 0 := by
  have hz0 : z ≠ 0 := by
    intro h0
    have h1 : z ^ n = 1 := hz.pow_eq_one
    rw [h0, zero_pow (by omega : n ≠ 0)] at h1
    exact zero_ne_one h1
  apply Finset.prod_ne_zero_iff.mpr
  intro c hc
  rw [Finset.mem_Icc] at hc
  apply pow_ne_zero
  intro hsub
  have heq : z ^ ((c * ((n + 1) / 2)) % n) = (z ^ ((c * ((n + 1) / 2)) % n))⁻¹ :=
    sub_eq_zero.mp hsub
  have hzd_ne : z ^ ((c * ((n + 1) / 2)) % n) ≠ 0 := pow_ne_zero _ hz0
  have h2d_pow : z ^ (2 * ((c * ((n + 1) / 2)) % n)) = 1 := by
    calc z ^ (2 * ((c * ((n + 1) / 2)) % n))
        = z ^ ((c * ((n + 1) / 2)) % n + (c * ((n + 1) / 2)) % n) := by rw [two_mul]
      _ = z ^ ((c * ((n + 1) / 2)) % n) * z ^ ((c * ((n + 1) / 2)) % n) := pow_add _ _ _
      _ = (z ^ ((c * ((n + 1) / 2)) % n))⁻¹ * z ^ ((c * ((n + 1) / 2)) % n) :=
            congrArg (· * z ^ ((c * ((n + 1) / 2)) % n)) heq
      _ = 1 := inv_mul_cancel₀ hzd_ne
  have hndvd : n ∣ 2 * ((c * ((n + 1) / 2)) % n) := (hz.pow_eq_one_iff_dvd _).mp h2d_pow
  have hmod0 : (2 * ((c * ((n + 1) / 2)) % n)) % n = 0 := Nat.mod_eq_zero_of_dvd hndvd
  have hhalf : 2 * ((n + 1) / 2) = n + 1 := by
    obtain ⟨k, hk⟩ := hnodd
    omega
  have hmodc : (2 * ((c * ((n + 1) / 2)) % n)) % n = c := by
    calc (2 * ((c * ((n + 1) / 2)) % n)) % n
        = (2 % n * (((c * ((n + 1) / 2)) % n) % n)) % n := Nat.mul_mod _ _ _
      _ = (2 % n * ((c * ((n + 1) / 2)) % n)) % n := by rw [Nat.mod_mod]
      _ = (2 * (c * ((n + 1) / 2))) % n := (Nat.mul_mod _ _ _).symm
      _ = (n * c + c) % n := by
            have hmul : 2 * (c * ((n + 1) / 2)) = n * c + c := by
              calc 2 * (c * ((n + 1) / 2)) = c * (2 * ((n + 1) / 2)) := by ring
                _ = c * (n + 1) := by rw [hhalf]
                _ = n * c + c := by ring
            rw [hmul]
      _ = c % n := Nat.mul_add_mod n c c
      _ = c := Nat.mod_eq_of_lt (by omega)
  omega

theorem OMA.solution : OMA.R_KummerVandiver_kummer_vandiver_R1_H2_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro q n u hq _ hdvd hu hpow
    exact @euler_criterion q ⟨hq⟩ ⟨hq.ne_zero⟩ n u hdvd hu hpow
  · intro q n r z hq hn5 hnodd hz
    exact @vandiver_prod_ne_zero q ⟨hq⟩ n r z hn5 hnodd hz
