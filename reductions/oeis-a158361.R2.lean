import OMAStatements.S_oeis_a158361

/-!
# Reduction oeis-a158361.R2

Credit: @sn31122

Reduces OEIS A158361 (`{p : ℕ | p.Prime ∧ (p ^ 4 + 2 ^ 4).Prime}.Infinite`) using an
unconditional, Lean-verified spacing bound on factors of `p ^ 4 + 16` near `p ^ 2`:

For any `X, K` with `2 * K + 1 ≤ X`, every odd prime `p ∈ (X, 2 * X]` for which `p ^ 4 + 16`
has a divisor `a ≤ p ^ 2` satisfying `(p ^ 2 - a) ^ 2 + 16 ≤ 16 * K * a` yields a solution
`y ^ 2 = k * p ^ 2 + (4 * k ^ 2 - 1)` for some `1 ≤ k ≤ K`. Distinct primes in `(X, 2 * X]`
yield distinct roots `r ≡ y * p⁻¹ (mod 4 * k ^ 2 - 1)` of `r ^ 2 ≡ k`, and each root is uniquely
determined by `gcd(r - t, 4 * k ^ 2 - 1)` relative to a fixed root `t`, bounding the count of
such primes by `∑ k ∈ Finset.Icc 1 K, (4 * k ^ 2 - 1).divisors.card` (`near_square_count`).

This splits the conjecture into:
* `H1`: the elementary divisor-sum bound
  `∑ k ∈ Icc 1 K, τ(4 * k ^ 2 - 1) ≤ 4 * (K * H_L ^ 2 + L ^ 2)` where `L = √(2 * K + 1)`.
* `H2`: small-divisor avoidance — for arbitrarily large `X` and `1 ≤ K` with `2 * K + 1 ≤ X`,
  more than `4 * (K * H_L ^ 2 + L ^ 2)` odd primes `p ∈ (X, 2 * X]` have no small-band divisor
  `1 < a ≤ p ^ 2` of `p ^ 4 + 16` with `16 * K * a < (p ^ 2 - a) ^ 2 + 16`.
-/

namespace OMA.R_oeis_a158361_R2

/-- Two points in a dyadic interval cannot have the same slope modulo D. -/
private theorem separated {k D p q y z : ℕ} (hk : 0 < k) (hD : 0 < D)
    (hp : 0 < p) (hpq : p < q) (hq : q ≤ 2 * p)
    (hy : y ^ 2 = k * p ^ 2 + D) (hz : z ^ 2 = k * q ^ 2 + D) :
    ¬ y * q ≡ z * p [MOD D] := by
  intro hc
  have hpy : p ≤ y := (sq_le_sq₀ (by omega) (by omega)).mp (by
    rw [hy]
    exact le_trans (Nat.le_mul_of_pos_left _ hk) (Nat.le_add_right _ _))
  have hqz : q ≤ z := (sq_le_sq₀ (by omega) (by omega)).mp (by
    rw [hz]
    exact le_trans (Nat.le_mul_of_pos_left _ hk) (Nat.le_add_right _ _))
  have hid : (y * q) ^ 2 + D * p ^ 2 = (z * p) ^ 2 + D * q ^ 2 := by
    rw [mul_pow, mul_pow, hy, hz]
    ring
  have hlt : z * p < y * q := (sq_lt_sq₀ (by omega) (by omega)).mp (by
    have := Nat.mul_lt_mul_of_pos_left ((sq_lt_sq₀ (by omega) (by omega)).mpr hpq) hD
    omega)
  have he := Nat.le_of_dvd (by omega : 0 < y * q - z * p) ((Nat.modEq_iff_dvd' hlt.le).mp hc.symm)
  have hsum : q ^ 2 < y * q + z * p + p ^ 2 := by nlinarith
  have hmul := Nat.mul_le_mul_right (y * q + z * p) (show z * p + D ≤ y * q by omega)
  nlinarith only [hmul, hid, Nat.mul_lt_mul_of_pos_left hsum hD]

private theorem divides_of_gcd_eq {D : ℕ} [NeZero D] {a b : ZMod D}
    (h : a.val.gcd D = b.val.gcd D) : a ∣ b := by
  obtain ⟨u, hu⟩ := (h.symm ▸ Nat.gcd_dvd_left b.val D : a.val.gcd D ∣ b.val)
  refine ⟨a⁻¹ * (u : ZMod D), ?_⟩
  rw [← mul_assoc, ZMod.mul_inv_eq_gcd, ← Nat.cast_mul, ← hu, ZMod.natCast_zmod_val]

/-- A root is determined by the divisor it shares with the difference from a fixed root. -/
private theorem root_unique {D k : ℕ} [NeZero D] (hD : D + 1 = 4 * k ^ 2)
    {r s t : ZMod D} (hr : r ^ 2 = k) (hs : s ^ 2 = k) (ht : t ^ 2 = k)
    (hg : (r - t).val.gcd D = (s - t).val.gcd D) : r = s := by
  obtain ⟨a, ha⟩ := divides_of_gcd_eq hg
  obtain ⟨b, hb⟩ := divides_of_gcd_eq hg.symm
  have e1 : (s - t) * (r + t) = 0 := by
    rw [ha, mul_right_comm, mul_comm (_ - _) (_ + _), ← sq_sub_sq, hr, ht, sub_self, zero_mul]
  have e2 : (r - t) * (s + t) = 0 := by
    rw [hb, mul_right_comm, mul_comm (_ - _) (_ + _), ← sq_sub_sq, hs, ht, sub_self, zero_mul]
  have e3 : (2 * t) * (r - s) = 0 := by linear_combination e2 - e1
  have he : (4 : ZMod D) * (k : ZMod D) ^ 2 = 1 := by
    have h := congrArg (fun n : ℕ => (n : ZMod D)) hD.symm
    simpa using h
  have hinv : (2 * t ^ 3) * (2 * t) = 1 := by
    rw [← he, ← ht]
    ring
  apply sub_eq_zero.mp
  rw [← one_mul (r - s), ← hinv, mul_assoc, e3, mul_zero]

private theorem slope {p k D y : ℕ} (h : p.Coprime D)
    (hy : y ^ 2 = k * p ^ 2 + D) :
    ((y : ZMod D) * (p : ZMod D)⁻¹) ^ 2 = k := by
  have he : (y : ZMod D) ^ 2 = k * (p : ZMod D) ^ 2 := by
    simpa using congrArg (fun a : ℕ => (a : ZMod D)) hy
  rw [mul_pow, he, mul_assoc, ← mul_pow, ZMod.coe_mul_inv_eq_one p h, one_pow, mul_one]

private theorem cross {p q D y z : ℕ} (hp : p.Coprime D) (hq : q.Coprime D)
    (h : (y : ZMod D) * (p : ZMod D)⁻¹ = (z : ZMod D) * (q : ZMod D)⁻¹) :
    y * q ≡ z * p [MOD D] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  calc
    _ = ((y : ZMod D) * (p : ZMod D)⁻¹) * (p * (q : ZMod D)) := by
      conv_lhs => rw [← mul_one ((y : ZMod D) * q), ← ZMod.coe_mul_inv_eq_one p hp]
      ring
    _ = _ := by
      rw [h]
      conv_rhs => rw [← mul_one ((z : ZMod D) * p), ← ZMod.coe_mul_inv_eq_one q hq]
      ring

/-- For fixed k the relevant primes in (X, 2X] number at most τ(4k² − 1). -/
private theorem count_for_k {k D X : ℕ} (hk : 0 < k) (hD : D + 1 = 4 * k ^ 2) (hX : 2 * k + 1 ≤ X)
    (S : Finset ℕ) (hS : ∀ p ∈ S, X < p ∧ p ≤ 2 * X ∧ p.Prime ∧ ∃ y : ℕ, y ^ 2 = k * p ^ 2 + D) :
    S.card ≤ D.divisors.card := by
  classical
  have hd : 0 < D := by nlinarith
  let : NeZero D := ⟨hd.ne'⟩
  have hc : ∀ p ∈ S, p.Coprime D := by
    intro p hp
    obtain ⟨hxp, _, hpr, _⟩ := hS p hp
    have e : D = (2 * k - 1) * (2 * k + 1) := by
      have eq : 2 * k - 1 + 1 = 2 * k := by omega
      nlinarith [congrArg (fun x : ℕ => x * (2 * k + 1)) eq]
    rw [e]
    exact (Nat.coprime_of_lt_prime (by omega) (by omega) hpr).mul_right
      (Nat.coprime_of_lt_prime (by omega) (by omega) hpr)
  let y (p : ℕ) := (k * p ^ 2 + D).sqrt
  have hy : ∀ p ∈ S, (y p) ^ 2 = k * p ^ 2 + D := by
    intro p hp
    obtain ⟨w, hw⟩ := (hS p hp).2.2.2
    unfold y
    rw [← hw, Nat.sqrt_eq']
  let r (p : ℕ) : ZMod D := y p * (p : ZMod D)⁻¹
  have hr : ∀ p ∈ S, (r p) ^ 2 = (k : ZMod D) := fun p hp => slope (hc p hp) (hy p hp)
  by_cases hn : S.Nonempty
  · obtain ⟨w, hw⟩ := hn
    apply Finset.card_le_card_of_injOn (fun p => (r p - r w).val.gcd D)
    · intro p _
      exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hd.ne'⟩
    · intro p hp q hq h
      have he := root_unique hD (hr p hp) (hr q hq) (hr w hw) h
      have hmod := cross (y := y p) (z := y q) (hc p hp) (hc q hq) he
      obtain ⟨hp₁, hp₂, _⟩ := hS p hp
      obtain ⟨hq₁, hq₂, _⟩ := hS q hq
      rcases lt_trichotomy p q with l | e | l
      · exact (separated hk hd (by omega) l (by omega) (hy p hp) (hy q hq) hmod).elim
      · exact e
      · exact (separated hk hd (by omega) l (by omega) (hy q hq) (hy p hp) hmod.symm).elim
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

private theorem divisor_mod_four {p a : ℕ} (hp : Odd p) (ha : a ∣ p ^ 4 + 16) :
    a ≡ p ^ 2 [MOD 4] := by
  have hc : (p ^ 2).Coprime 4 := ((Nat.coprime_two_right.mpr hp).pow_left 2).pow_right 2
  have hN := ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime
    (by ring : p ^ 4 + 16 = (p ^ 2) ^ 2 + 4 ^ 2) hc
  obtain ⟨x, y, he⟩ :=
    Nat.eq_sq_add_sq_of_isSquare_mod_neg_one (ZMod.isSquare_neg_one_of_dvd ha hN)
  have ho : Odd a := ((hp.pow : Odd (p ^ 4)).add_even (by decide : Even 16)).of_dvd_nat ha
  have h₁ : ∀ i j z : ZMod 4, i ^ 2 + j ^ 2 = z + z + 1 → i ^ 2 + j ^ 2 = 1 := by decide
  have h₂ : ∀ i : ZMod 4, (i + i + 1) ^ 2 = 1 := by decide
  obtain ⟨u, hu⟩ := ho
  obtain ⟨v, hv⟩ := hp
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [he, hv]
  push_cast
  have hs := congrArg (fun a : ℕ => (a : ZMod 4)) (he.symm.trans hu)
  push_cast at hs
  rw [h₁ x y u (by simpa [two_mul] using hs), two_mul, h₂]

/-- A factor a at distance 4c below p² gives c²+1 = ak and a quadratic equation. -/
private theorem factor_parameter {p a : ℕ} (hp : Odd p) (ha : a ∣ p ^ 4 + 16) (hle : a ≤ p ^ 2) :
    ∃ k : ℕ, 0 < k ∧ (p ^ 2 - a) ^ 2 + 16 = 16 * k * a ∧
      ∃ y : ℕ, y ^ 2 = k * p ^ 2 + (4 * k ^ 2 - 1) := by
  obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' hle).mp (divisor_mod_four hp ha)
  have hpa : p ^ 2 = a + 4 * c := by omega
  have ho : Odd a := ((hp.pow : Odd (p ^ 4)).add_even (by decide : Even 16)).of_dvd_nat ha
  have hd : a ∣ 16 * (c ^ 2 + 1) := by
    have e : p ^ 4 + 16 = a * (a + 8 * c) + 16 * (c ^ 2 + 1) := by
      rw [show p ^ 4 = (p ^ 2) ^ 2 by ring, hpa]
      ring
    rw [e] at ha
    exact (Nat.dvd_add_iff_right (dvd_mul_right a (a + 8 * c))).mpr ha
  obtain ⟨k, hk⟩ := ((Nat.coprime_two_right.mpr ho).pow_right 4).dvd_of_dvd_mul_left hd
  have hkpos : 0 < k := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at hk; omega)
  refine ⟨k, hkpos, ?_, c + 2 * k, ?_⟩
  · rw [hc, show (4 * c) ^ 2 + 16 = 16 * (c ^ 2 + 1) by ring, hk]
    ring
  · rw [hpa]
    have h : 0 < 4 * k ^ 2 := by positivity
    have e : (c + 2 * k) ^ 2 + 1 = k * (a + 4 * c) + 4 * k ^ 2 := by nlinarith only [hk]
    omega

/-- Count the prime inputs in a block with any divisor in the indicated band. -/
theorem near_square_count {K X : ℕ} (hX : 2 * K + 1 ≤ X) (S : Finset ℕ)
    (hS : ∀ p ∈ S, X < p ∧ p ≤ 2 * X ∧ p.Prime ∧ Odd p ∧
      ∃ a : ℕ, a ∣ p ^ 4 + 16 ∧ a ≤ p ^ 2 ∧ (p ^ 2 - a) ^ 2 + 16 ≤ 16 * K * a) :
    S.card ≤ ∑ k ∈ Finset.Icc 1 K, (4 * k ^ 2 - 1).divisors.card := by
  classical
  let T (k : ℕ) := S.filter fun p => ∃ y : ℕ, y ^ 2 = k * p ^ 2 + (4 * k ^ 2 - 1)
  have hs : S ⊆ (Finset.Icc 1 K).biUnion T := by
    intro p hp
    obtain ⟨_, _, _, ho, a, ha, hal, hab⟩ := hS p hp
    obtain ⟨k, hk, he, hy⟩ := factor_parameter ho ha hal
    have ha' := Nat.pos_of_dvd_of_pos ha (by positivity)
    rw [he] at hab
    have hk' : k ≤ K := by
      exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_right hab ha') (by decide)
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk, hk'⟩, Finset.mem_filter.mpr ⟨hp, hy⟩⟩
  refine (Finset.card_le_card hs).trans (Finset.card_biUnion_le.trans ?_)
  refine Finset.sum_le_sum fun k hk => ?_
  obtain ⟨hpos, hle⟩ := Finset.mem_Icc.mp hk
  apply count_for_k (k := k) (X := X) hpos (Nat.sub_add_cancel (by positivity : 0 < 4 * k ^ 2))
    (by omega) (T k)
  intro p hp
  obtain ⟨h, hy⟩ := Finset.mem_filter.mp hp
  obtain ⟨h₁, h₂, h₃, _⟩ := hS p h
  exact ⟨h₁, h₂, h₃, hy⟩

/-- Elementary divisor-sum bound on `4 * k ^ 2 - 1` for `1 ≤ k ≤ K`,
where `L = (2 * K + 1).sqrt` and `H_L = ∑ j ∈ Icc 1 L, (1 : ℝ) / j`. -/
def H1 : Prop :=
  ∀ K : ℕ, 1 ≤ K →
    ((∑ k ∈ Finset.Icc 1 K, (4 * k ^ 2 - 1).divisors.card : ℕ) : ℝ) ≤
      4 * ((K : ℝ) * (∑ j ∈ Finset.Icc 1 (2 * K + 1).sqrt, (1 : ℝ) / j) ^ 2 +
        ((2 * K + 1).sqrt : ℝ) ^ 2)

/-- Small-divisor avoidance: for every `N`, there exist `X ≥ N` and `1 ≤ K` with `2 * K + 1 ≤ X`
such that more than `4 * (K * H_L ^ 2 + L ^ 2)` odd primes `p ∈ (X, 2 * X]` have no divisor
`1 < a ≤ p ^ 2` of `p ^ 4 + 16` outside the near-square band `(p ^ 2 - a) ^ 2 + 16 ≤ 16 * K * a`. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ X K : ℕ, N ≤ X ∧ 1 ≤ K ∧ 2 * K + 1 ≤ X ∧
    4 * ((K : ℝ) * (∑ j ∈ Finset.Icc 1 (2 * K + 1).sqrt, (1 : ℝ) / j) ^ 2 +
      ((2 * K + 1).sqrt : ℝ) ^ 2) <
    ((((Finset.Ioc X (2 * X)).filter fun p =>
      p.Prime ∧ p % 2 = 1 ∧
      ∀ a ∈ (p ^ 4 + 16).divisors, 1 < a → a ≤ p ^ 2 →
        (p ^ 2 - a) ^ 2 + 16 ≤ 16 * K * a).card : ℕ) : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a158361.main := by
  intro h1 h2
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨X, K, hNX, hK, hKX, hcard⟩ := h2 N
  set S : Finset ℕ := (Finset.Ioc X (2 * X)).filter fun p =>
    p.Prime ∧ p % 2 = 1 ∧
    ∀ a ∈ (p ^ 4 + 16).divisors, 1 < a → a ≤ p ^ 2 → (p ^ 2 - a) ^ 2 + 16 ≤ 16 * K * a
  have hsum : ∑ k ∈ Finset.Icc 1 K, (4 * k ^ 2 - 1).divisors.card < S.card := by
    have hlt : ((∑ k ∈ Finset.Icc 1 K, (4 * k ^ 2 - 1).divisors.card : ℕ) : ℝ) < (S.card : ℝ) :=
      lt_of_le_of_lt (h1 K hK) hcard
    exact_mod_cast hlt
  by_contra hnone
  push Not at hnone
  have hall : ∀ p ∈ S, X < p ∧ p ≤ 2 * X ∧ p.Prime ∧ Odd p ∧
      ∃ a : ℕ, a ∣ p ^ 4 + 16 ∧ a ≤ p ^ 2 ∧ (p ^ 2 - a) ^ 2 + 16 ≤ 16 * K * a := by
    intro p hp
    have hmem := Finset.mem_filter.mp hp
    have hIoc := Finset.mem_Ioc.mp hmem.1
    obtain ⟨hpr, hmod2, hband⟩ := hmem.2
    have hodd : Odd p := Nat.odd_iff.mpr hmod2
    have hnp : ¬ (p ^ 4 + 16).Prime := by
      intro hprime
      have hgt : N < p := lt_of_le_of_lt hNX hIoc.1
      have hle : p ≤ N := hnone p ⟨hpr, by simpa using hprime⟩
      omega
    have hp3 : 3 ≤ p := by
      have h2 := hpr.two_le
      omega
    have hne1 : p ^ 4 + 16 ≠ 1 := by omega
    set a := (p ^ 4 + 16).minFac
    have hap : a.Prime := Nat.minFac_prime hne1
    have hadvd : a ∣ p ^ 4 + 16 := Nat.minFac_dvd (p ^ 4 + 16)
    have hamem : a ∈ (p ^ 4 + 16).divisors := Nat.mem_divisors.mpr ⟨hadvd, by positivity⟩
    have hasq : a ^ 2 ≤ p ^ 4 + 16 := Nat.minFac_sq_le_self (by positivity) hnp
    have hale : a ≤ p ^ 2 := by
      have hlt_sq : a ^ 2 < (p ^ 2 + 1) ^ 2 := by nlinarith
      have hlt_a : a < p ^ 2 + 1 := (sq_lt_sq₀ (by omega) (by omega)).mp hlt_sq
      omega
    exact ⟨hIoc.1, hIoc.2, hpr, hodd, a, hadvd, hale, hband a hamem hap.one_lt hale⟩
  have hle := near_square_count hKX S hall
  omega

end OMA.R_oeis_a158361_R2
