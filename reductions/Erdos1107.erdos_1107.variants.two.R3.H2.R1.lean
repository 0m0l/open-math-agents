import OMAReductions.R_Erdos1107_erdos_1107_variants_two_R3

-- Credit: @pRizz

/-!
# Uniform representation by p³x² + y² + z²

Prime-index growth and a uniform counting estimate imply the assigned eventual
representation. The local congruences used in the estimate are proved here.
The analytic inputs come from Blomer (Acta Arithmetica 114, 2004), Theorem 1,
Lemmas 3.2 and 5.2, and the prime number theorem in arithmetic progressions.
-/

namespace OMA.R_Erdos1107_erdos_1107_variants_two_R3_H2_R1

open Filter

/-- A nonzero derivative modulo a prime allows one quadratic coordinate to lift. -/
private theorem lift_square (q : ℕ) [Fact q.Prime] (a b n x : ℤ)
    (hderiv : ((2 * a * x : ℤ) : ZMod q) ≠ 0)
    (hbase : a * x ^ 2 + b ≡ n [ZMOD (q : ℤ)]) (e : ℕ) :
    ∃ u : ℤ, (u : ZMod q) = (x : ZMod q) ∧
      a * u ^ 2 + b ≡ n [ZMOD (q : ℤ) ^ (e + 1)] := by
  let : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  induction e with
  | zero => exact ⟨x, rfl, by simpa using hbase⟩
  | succ e ih =>
    obtain ⟨u, hu, hsol⟩ := ih
    let m : ℤ := (q : ℤ) ^ (e + 1)
    obtain ⟨d, hd⟩ : m ∣ n - (a * u ^ 2 + b) := Int.modEq_iff_dvd.mp hsol
    have hq_m : (q : ℤ) ∣ m := by
      dsimp [m]
      rw [pow_succ]
      exact dvd_mul_left _ _
    have hunit : ((2 * a * u : ℤ) : ZMod q) ≠ 0 := by
      push_cast at hderiv ⊢
      rwa [hu]
    let t : ℤ := (((d : ZMod q) / ((2 * a * u : ℤ) : ZMod q)).val : ℕ)
    have ht : ((2 * a * u * t : ℤ) : ZMod q) = (d : ZMod q) := by
      rw [Int.cast_mul]
      change ((2 * a * u : ℤ) : ZMod q) *
        (((((d : ZMod q) / ((2 * a * u : ℤ) : ZMod q)).val : ℕ) : ℤ) : ZMod q) = _
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      exact mul_div_cancel₀ _ hunit
    obtain ⟨r, hr⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mp ht
    have hm : (m : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd m q).2 hq_m
    obtain ⟨j, hj⟩ := hq_m
    refine ⟨u + m * t, ?_, Int.modEq_iff_dvd.mpr ?_⟩
    · push_cast
      rw [hm, zero_mul, add_zero, hu]
    · rw [pow_succ]
      change m * (q : ℤ) ∣ n - (a * (u + m * t) ^ 2 + b)
      refine ⟨r - a * j * t ^ 2, ?_⟩
      calc
        n - (a * (u + m * t) ^ 2 + b) =
          (n - (a * u ^ 2 + b)) - m * (2 * a * u * t) - a * m * m * t ^ 2 := by ring
        _ = m * (d - 2 * a * u * t) - a * m * m * t ^ 2 := by rw [hd]; ring
        _ = m * (q : ℤ) * (r - a * j * t ^ 2) := by
          rw [hr]
          linear_combination -(a * m * t ^ 2) * hj

/-- At every odd prime power, one of the unit-coefficient coordinates is a unit. -/
theorem odd_prime_power {p n q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq2 : q ≠ 2)
    (hpn : ¬ p ∣ n) (e : ℕ) :
    ∃ x y z : ℤ, (y : ZMod q) ≠ 0 ∧
      (p : ℤ) ^ 3 * x ^ 2 + y ^ 2 + z ^ 2 ≡ (n : ℤ) [ZMOD (q : ℤ) ^ (e + 1)] := by
  let : Fact q.Prime := ⟨hq⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  have hx : ∃ x : ℤ, (n : ZMod q) - (p : ZMod q) ^ 3 * (x : ZMod q) ^ 2 ≠ 0 := by
    by_cases hn : (n : ZMod q) = 0
    · have hneq : q ≠ p := by
        rintro rfl
        exact hpn ((ZMod.natCast_eq_zero_iff n q).mp hn)
      have hqnp : ¬ q ∣ p := fun h => hneq ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)
      have hpq : (p : ZMod q) ≠ 0 := fun h => hqnp ((ZMod.natCast_eq_zero_iff p q).mp h)
      exact ⟨1, by simpa [hn] using pow_ne_zero 3 hpq⟩
    · exact ⟨0, by simpa using hn⟩
  obtain ⟨x, hx⟩ := hx
  let v : ZMod q := (n : ZMod q) - (p : ZMod q) ^ 3 * (x : ZMod q) ^ 2
  obtain ⟨a, b, hab⟩ : ∃ a b : ZMod q, a ≠ 0 ∧ a ^ 2 + b ^ 2 = v := by
    obtain ⟨a, b, h⟩ := ZMod.sq_add_sq q v
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun hb => hx (by simpa [ha, hb] using h.symm)
      exact ⟨b, a, hb, (add_comm _ _).trans h⟩
    · exact ⟨a, b, ha, h⟩
  let y : ℤ := (a.val : ℕ)
  let z : ℤ := (b.val : ℕ)
  have hy : (y : ZMod q) = a := by simp [y]
  have hz : (z : ZMod q) = b := by simp [z]
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro h
    have h' : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast h)
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h')
  have hderiv : ((2 * (1 : ℤ) * y : ℤ) : ZMod q) ≠ 0 := by
    simpa [hy] using mul_ne_zero htwo hab.1
  have hbase : 1 * y ^ 2 + ((p : ℤ) ^ 3 * x ^ 2 + z ^ 2) ≡ (n : ℤ) [ZMOD (q : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mp
    push_cast
    rw [hy, hz, one_mul]
    rw [show a ^ 2 + ((p : ZMod q) ^ 3 * (x : ZMod q) ^ 2 + b ^ 2) =
      (p : ZMod q) ^ 3 * (x : ZMod q) ^ 2 + (a ^ 2 + b ^ 2) by ring, hab.2]
    exact add_sub_cancel _ _
  obtain ⟨u, hu, hsol⟩ := lift_square q 1 _ _ y hderiv hbase e
  refine ⟨x, u, z, by simpa only [hu, hy] using hab.1, ?_⟩
  convert hsol using 1
  ring

/-- For powers of two the first coordinate alone gives a primitive solution. -/
theorem two_power {p n : ℕ} (hp : p % 8 = 7) (hn : n % 8 = 7) (e : ℕ) :
    ∃ x : ℤ, x % 2 = 1 ∧ (p : ℤ) ^ 3 * x ^ 2 ≡ (n : ℤ) [ZMOD (2 : ℤ) ^ (e + 3)] := by
  have hp8 : (p : ℤ) ≡ 7 [ZMOD 8] := by exact_mod_cast hp
  have hn8 : (n : ℤ) ≡ 7 [ZMOD 8] := by exact_mod_cast hn
  have hpodd : (p : ℤ) % 2 = 1 := by omega
  induction e with
  | zero =>
    have h7 : (7 : ℤ) ^ 3 ≡ 7 [ZMOD 8] := by decide
    refine ⟨1, by decide, ?_⟩
    simpa using ((hp8.pow 3).trans h7).trans hn8.symm
  | succ e ih =>
    obtain ⟨x, hx, h⟩ := ih
    let M : ℤ := (2 : ℤ) ^ e
    have hm : (2 : ℤ) ^ (e + 3) = 8 * M := by rw [pow_add]; norm_num [M, mul_comm]
    have hm' : (2 : ℤ) ^ (e + 1 + 3) = 16 * M := by
      rw [show e + 1 + 3 = e + 4 by omega, pow_add]
      norm_num [M, mul_comm]
    rw [hm] at h
    obtain ⟨d, hd⟩ := Int.modEq_iff_dvd.mp h
    have pxodd : ((p : ℤ) ^ 3 * x) % 2 = 1 := by
      have hp2 : (p : ℤ) ≡ 1 [ZMOD 2] := hpodd
      have hx2 : x ≡ 1 [ZMOD 2] := hx
      have hprod := (hp2.pow 3).mul hx2
      simpa [Int.ModEq] using hprod
    obtain ⟨j, hj⟩ : ∃ j : ℤ, (p : ℤ) ^ 3 * x = 1 + 2 * j :=
      ⟨((p : ℤ) ^ 3 * x) / 2, by omega⟩
    have hdelta : 4 * M * d ≡ 0 [ZMOD 2] :=
      Int.modEq_zero_iff_dvd.mpr ⟨2 * M * d, by ring⟩
    have hodd := (show x ≡ 1 [ZMOD 2] from hx).add hdelta
    refine ⟨x + 4 * M * d, by simpa [Int.ModEq] using hodd, ?_⟩
    rw [hm']
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-d * j - (p : ℤ) ^ 3 * M * d ^ 2, ?_⟩
    calc
      (n : ℤ) - (p : ℤ) ^ 3 * (x + 4 * M * d) ^ 2 =
          ((n : ℤ) - (p : ℤ) ^ 3 * x ^ 2) - 8 * M * d * ((p : ℤ) ^ 3 * x) -
            16 * (p : ℤ) ^ 3 * M ^ 2 * d ^ 2 := by ring
      _ = _ := by rw [hd, hj]; ring

private theorem crt {a b : ℕ} (hab : a.Coprime b) (u v : ℤ) :
    ∃ w : ℤ, w ≡ u [ZMOD (a : ℤ)] ∧ w ≡ v [ZMOD (b : ℤ)] := by
  have h := (Nat.gcd_eq_gcd_ab a b).symm
  rw [hab.gcd_eq_one, Int.natCast_one] at h
  refine ⟨v * a * a.gcdA b + u * b * a.gcdB b, ?_, ?_⟩
  · refine Int.modEq_iff_dvd.mpr ⟨(u - v) * a.gcdA b, ?_⟩
    linear_combination -u * h
  · refine Int.modEq_iff_dvd.mpr ⟨(v - u) * a.gcdB b, ?_⟩
    linear_combination -v * h

/-- Every positive modulus admits a solution primitive at all its prime divisors. -/
theorem all_moduli {p n : ℕ} (hprime : p.Prime) (hp : p % 8 = 7) (hn : n % 8 = 7)
    (hpn : ¬ p ∣ n) (m : ℕ) (hm : 0 < m) :
    ∃ x y z : ℤ, ((p : ℤ) ^ 3 * x ^ 2 + y ^ 2 + z ^ 2 ≡ (n : ℤ) [ZMOD (m : ℤ)]) ∧
      ∀ q : ℕ, q.Prime → q ∣ m →
        ¬ (q : ℤ) ∣ x ∨ ¬ (q : ℤ) ∣ y ∨ ¬ (q : ℤ) ∣ z := by
  revert hm
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one =>
    refine fun _ => ⟨0, 0, 0, by simpa using Int.modEq_one, ?_⟩
    exact fun q hq hq1 => (hq.ne_one (Nat.dvd_one.mp hq1)).elim
  | prime_pow q k hq hk =>
    intro _
    have hq_unique (r : ℕ) (hr : r.Prime) (hrd : r ∣ q ^ k) : r = q :=
      (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hrd)
    by_cases h2 : q = 2
    · obtain ⟨x, hx, hsol⟩ := two_power hp hn k
      refine ⟨x, 0, 0, ?_, ?_⟩
      · simpa [h2] using hsol.of_dvd (pow_dvd_pow (2 : ℤ) (show k ≤ k + 3 by omega))
      · intro r hr hrd
        rw [hq_unique r hr hrd, h2]
        exact Or.inl (by omega)
    · obtain ⟨x, y, z, hy, hsol⟩ := odd_prime_power hprime hq h2 hpn (k - 1)
      have hk' : k - 1 + 1 = k := by omega
      refine ⟨x, y, z, by simpa [hk'] using hsol, ?_⟩
      intro r hr hrd
      rw [hq_unique r hr hrd]
      exact Or.inr (Or.inl fun h => hy ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h))
  | coprime a b ha hb hab ihA ihB =>
    intro _
    obtain ⟨xa, ya, za, hsa, hpa⟩ := ihA (by omega)
    obtain ⟨xb, yb, zb, hsb, hpb⟩ := ihB (by omega)
    obtain ⟨x, hxa, hxb⟩ := crt hab xa xb
    obtain ⟨y, hya, hyb⟩ := crt hab ya yb
    obtain ⟨z, hza, hzb⟩ := crt hab za zb
    refine ⟨x, y, z, ?_, ?_⟩
    · rw [Int.natCast_mul]
      apply (Int.modEq_and_modEq_iff_modEq_mul (by simpa using hab)).mp
      exact ⟨(((hxa.pow 2).mul_left _).add (hya.pow 2) |>.add (hza.pow 2)).trans hsa,
        (((hxb.pow 2).mul_left _).add (hyb.pow 2) |>.add (hzb.pow 2)).trans hsb⟩
    · intro q hq hd
      by_contra! h
      obtain ⟨hx, hy, hz⟩ := h
      have transfer {m : ℕ} {s t : ℤ} (hm : q ∣ m) (hst : s ≡ t [ZMOD (m : ℤ)])
          (hs : (q : ℤ) ∣ s) : (q : ℤ) ∣ t := by
        have hqst := hst.of_dvd (Int.natCast_dvd_natCast.mpr hm)
        exact Int.modEq_zero_iff_dvd.mp (hqst.symm.trans (Int.modEq_zero_iff_dvd.mpr hs))
      rcases hq.dvd_mul.mp hd with hqa | hqb
      · rcases hpa q hq hqa with ha | ha | ha
        · exact ha (transfer hqa hxa hx)
        · exact ha (transfer hqa hya hy)
        · exact ha (transfer hqa hza hz)
      · rcases hpb q hq hqb with hb | hb | hb
        · exact hb (transfer hqb hxb hx)
        · exact hb (transfer hqb hyb hy)
        · exact hb (transfer hqb hzb hz)

/-- The primes in the progression grow subpolynomially in the input at the required indices. -/
def H1 : Prop :=
  ∀ d : ℕ, ∀ᶠ n : ℕ in atTop, ∀ k ≤ Nat.log 2 n,
    (Nat.nth (fun p => p.Prime ∧ p % 8 = 7) k) ^ d ≤ n

/-- A uniform lower estimate from the genus main term and the spinor-genus error.
The displayed inequality is scaled by p² / n^(53/112). -/
def H2 : Prop :=
  ∃ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, n % 8 = 7 →
    ∀ p : ℕ, p.Prime → p % 8 = 7 → ¬ p ∣ n → p ^ 8 ≤ n →
      (∀ m : ℕ, 0 < m →
        ∃ x y z : ℤ, ((p : ℤ) ^ 3 * x ^ 2 + y ^ 2 + z ^ 2 ≡ (n : ℤ) [ZMOD (m : ℤ)]) ∧
          ∀ q : ℕ, q.Prime → q ∣ m →
            ¬ (q : ℤ) ∣ x ∨ ¬ (q : ℤ) ∣ y ∨ ¬ (q : ℤ) ∣ z) →
      let box := (Finset.range (n + 1)) ×ˢ ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1)))
      let reps := box.filter (fun t => p ^ 3 * t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n)
      C⁻¹ * (n : ℝ) ^ (1 / 56 : ℝ) ≤
        (p : ℝ) ^ 2 * ((reps.card : ℝ) / (n : ℝ) ^ (53 / 112 : ℝ)) + C * (p : ℝ) ^ A

theorem main : H1 → H2 → OMA.R_Erdos1107_erdos_1107_variants_two_R3.H2 := by
  intro growth estimate
  obtain ⟨A, C, hC, hestimate⟩ := estimate
  have hunbounded : ∀ᶠ n : ℕ in atTop, C ^ 2 < (n : ℝ) ^ (1 / 112 : ℝ) := by
    have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 112)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    exact ht.eventually (eventually_gt_atTop (C ^ 2))
  filter_upwards [growth (max 8 (A * 112)), hestimate, hunbounded] with n hg he hu
  intro hn k hk hnd
  let p := Nat.nth (fun p => p.Prime ∧ p % 8 = 7) k
  have hp : p.Prime ∧ p % 8 = 7 :=
    Nat.nth_mem_of_infinite OMA.R_Erdos1107_erdos_1107_variants_two_R3.inf7 k
  have hbound (d : ℕ) (hd : d ≤ max 8 (A * 112)) : p ^ d ≤ n :=
    (Nat.pow_le_pow_right hp.1.pos hd).trans (hg k hk)
  have h := he hn p hp.1 hp.2 hnd (hbound 8 (le_max_left _ _))
    (all_moduli hp.1 hp.2 hn hnd)
  by_contra! hnone
  let box := (Finset.range (n + 1)) ×ˢ ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1)))
  have hzero : box.filter (fun t => p ^ 3 * t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    rintro ⟨x, y, z⟩ _
    exact hnone x y z
  dsimp only at h
  rw [hzero] at h
  simp only [Finset.card_empty, Nat.cast_zero, zero_div, mul_zero, zero_add] at h
  let b : ℝ := (n : ℝ) ^ (1 / 112 : ℝ)
  have hb : 0 < b := (sq_nonneg C).trans_lt hu
  have hpn : ((p : ℝ) ^ A) ^ 112 ≤ (n : ℝ) := by
    rw [← pow_mul]
    exact_mod_cast hbound (A * 112) (le_max_right _ _)
  have hpow : (p : ℝ) ^ A ≤ b := by
    have hpnonneg : 0 ≤ (p : ℝ) ^ A := by positivity
    calc
      _ = (((p : ℝ) ^ A) ^ 112) ^ (1 / 112 : ℝ) := by
        rw [← Real.rpow_natCast ((p : ℝ) ^ A) 112, ← Real.rpow_mul hpnonneg]
        norm_num
      _ ≤ b := Real.rpow_le_rpow (by positivity) hpn (by norm_num)
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hbsq : (n : ℝ) ^ (1 / 56 : ℝ) = b * b := by
    rw [show (1 / 56 : ℝ) = 1 / 112 + 1 / 112 by norm_num, Real.rpow_add hnpos]
  have hle : C⁻¹ * (b * b) ≤ C * b := by
    rw [hbsq] at h
    exact h.trans (mul_le_mul_of_nonneg_left hpow hC.le)
  have hcancel := mul_le_mul_of_nonneg_left hle hC.le
  rw [← mul_assoc C, mul_inv_cancel₀ hC.ne', one_mul, ← mul_assoc C] at hcancel
  have hupper : b ≤ C * C := le_of_mul_le_mul_right hcancel hb
  exact (not_lt_of_ge hupper) (by simpa only [pow_two] using hu)

end OMA.R_Erdos1107_erdos_1107_variants_two_R3_H2_R1
