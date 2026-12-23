import OMAReductions.R_oeis_a140454_R1_H4_R1_H2_R1
import Mathlib

-- Step oeis-a140454.R1.H4.R1.H2.R1.H2: the number of primes p in [175032832, 250006016) with p^2 - 2 prime is 344993.
-- Credit: @abhitekula

/-!
# Counting primes `p` with `p ^ 2 - 2` prime on `[175032832, 250006016)`, by batched Gaussian certificates

The range is cut into 286 chunks of `2 ^ 18` integers, each into `16` windows of `2 ^ 14`. In a window, a
bitmask sieve keeps the `p` with no small factor and no small factor of `q = p ^ 2 - 2`; a gcd with
`lcm 1..31623` proves each kept `p` prime. Each kept `q` gets a primality certificate in the style of the
`N + 1` test over the Gaussian integers: for a base `β = a + b i` (chosen so that `a ^ 2 + b ^ 2` is not a
square modulo `q`) and every prime `ℓ ∣ q`, `γ = β ^ ℓ / β` has order dividing `ℓ - 1` or `ℓ + 1`; when
`β ^ (q + 1)` is real and the slots `β ^ ((q + 1) / r)` are not, for primes `r` whose product `F` is large
enough (`q < (F - 1) ^ 2`, or a cube bound with a square test), `q` is prime (`prime_of_cert_sq`,
`prime_of_cert_cube`). All elements of a window are handled together: their packed exponent data are
combined by the Chinese remainder theorem into masks modulo the product `Q` of the `q`, so one ladder of
Gaussian products modulo `Q` serves every element (lemmas `crt`, `φ_mpw`). Stage B repeats this for the
elements stage A could not certify, with two more slot primes found by a heuristic search (or a hint
list); every choice is re-checked by the verdicts, so only the checks need proofs. Theorem `cR_count`
shows that the kernel count of a chunk equals the true count; each chunk is checked by `decide +kernel`.
-/

namespace OMA.P_oeis_a140454_R1_H4_R1_H2_R1_H2

-- ===== Core2 =====

namespace GN

open QuadraticAlgebra

/-- The Gaussian integers modulo `ℓ`: `ZMod ℓ [i]` with `i ^ 2 = -1`. -/
abbrev A (ℓ : ℕ) : Type := QuadraticAlgebra (ZMod ℓ) (-1) 0

/-- The base `β = a + b i`. -/
def β (ℓ a b : ℕ) : A ℓ := ⟨a, b⟩

theorem β_eq (ℓ a b : ℕ) : β ℓ a b = algebraMap (ZMod ℓ) (A ℓ) a + algebraMap (ZMod ℓ) (A ℓ) b * ω := by
  ext <;> simp [β]

theorem star_β (ℓ a b : ℕ) :
    star (β ℓ a b) = algebraMap (ZMod ℓ) (A ℓ) a - algebraMap (ZMod ℓ) (A ℓ) b * ω := by
  ext <;> simp [β, star_mk]

theorem ω_sq (ℓ : ℕ) : (ω : A ℓ) ^ 2 = -1 := by
  ext <;> simp [pow_two]

theorem β_mul_star (ℓ a b : ℕ) :
    β ℓ a b * star (β ℓ a b) = algebraMap (ZMod ℓ) (A ℓ) ((a ^ 2 + b ^ 2 : ℕ) : ZMod ℓ) := by
  rw [star_β, β_eq]
  have h : (algebraMap (ZMod ℓ) (A ℓ) a + algebraMap (ZMod ℓ) (A ℓ) b * ω) *
      (algebraMap (ZMod ℓ) (A ℓ) a - algebraMap (ZMod ℓ) (A ℓ) b * ω) =
      algebraMap (ZMod ℓ) (A ℓ) a ^ 2 - algebraMap (ZMod ℓ) (A ℓ) b ^ 2 * ω ^ 2 := by ring
  rw [h, ω_sq, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, map_add, map_pow, map_pow]; ring

instance charP (ℓ : ℕ) : CharP (A ℓ) ℓ := charP_of_injective_algebraMap algebraMap_injective ℓ

theorem ω_pow (ℓ n : ℕ) : (n % 4 = 1 → (ω : A ℓ) ^ n = ω) ∧ (n % 4 = 3 → (ω : A ℓ) ^ n = -ω) := by
  have h4 : (ω : A ℓ) ^ 4 = 1 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, ω_sq]; norm_num
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 4 ∧ n = 4 * k + r :=
    ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 4).symm⟩
  have hm : (4 * k + r) % 4 = r := by omega
  rw [hm, pow_add, pow_mul, h4, one_pow, one_mul]
  constructor
  · rintro rfl; exact pow_one _
  · rintro rfl; rw [show 3 = 2 + 1 from rfl, pow_succ, ω_sq]; ring

/-- Frobenius on `β`. -/
theorem β_pow_ℓ (ℓ a b : ℕ) [hℓ : Fact ℓ.Prime] :
    (ℓ % 4 = 1 → β ℓ a b ^ ℓ = β ℓ a b) ∧ (ℓ % 4 = 3 → β ℓ a b ^ ℓ = star (β ℓ a b)) := by
  have hfrob : β ℓ a b ^ ℓ = algebraMap (ZMod ℓ) (A ℓ) a + algebraMap (ZMod ℓ) (A ℓ) b * (ω : A ℓ) ^ ℓ := by
    rw [β_eq, add_pow_char, mul_pow, ← map_pow, ← map_pow, ZMod.pow_card, ZMod.pow_card]
  constructor
  · intro h
    rw [hfrob, β_eq, (ω_pow ℓ ℓ).1 h]
  · intro h
    rw [hfrob, star_β, (ω_pow ℓ ℓ).2 h]; ring

theorem isUnit_β (ℓ a b : ℕ) [Fact ℓ.Prime] (hn : ((a ^ 2 + b ^ 2 : ℕ) : ZMod ℓ) ≠ 0) :
    IsUnit (β ℓ a b) ∧ IsUnit (star (β ℓ a b)) := by
  have h : IsUnit (β ℓ a b * star (β ℓ a b)) := by
    rw [β_mul_star]; exact (IsUnit.mk0 _ hn).map _
  exact ⟨isUnit_of_mul_isUnit_left h, isUnit_of_mul_isUnit_right h⟩

open Classical in
/-- `γ = β / conj β`, a unit when the norm is not `0`. -/
noncomputable def γ (ℓ a b : ℕ) : (A ℓ)ˣ :=
  if h : IsUnit (β ℓ a b) ∧ IsUnit (star (β ℓ a b)) then h.1.unit * h.2.unit⁻¹ else 1

theorem γ_pow_eq_one (ℓ a b : ℕ) [Fact ℓ.Prime] (h2 : ℓ ≠ 2) (hn : ((a ^ 2 + b ^ 2 : ℕ) : ZMod ℓ) ≠ 0)
    (n : ℕ) : γ ℓ a b ^ n = 1 ↔ (β ℓ a b ^ n).im = 0 := by
  have hu := isUnit_β ℓ a b hn
  rw [γ, dif_pos hu]
  rw [mul_pow, inv_pow, mul_inv_eq_one, Units.ext_iff, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val, IsUnit.unit_spec, IsUnit.unit_spec]
  have h2' : (2 : ZMod ℓ) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 ℓ).1 (by exact_mod_cast h)
    have hp := (Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 this
    exact h2 hp
  constructor
  · intro h
    rw [← star_pow] at h
    have him := congrArg QuadraticAlgebra.im h
    rw [im_star] at him
    have : (2 : ZMod ℓ) * (β ℓ a b ^ n).im = 0 := by rw [two_mul]; nth_rewrite 1 [him]; ring
    exact (mul_eq_zero.1 this).resolve_left h2'
  · intro h
    rw [← star_pow]
    ext
    · rw [re_star, zero_mul, add_zero]
    · rw [im_star, h, neg_zero]

theorem orderOf_γ (ℓ a b : ℕ) [hℓ : Fact ℓ.Prime] (h2 : ℓ ≠ 2) (hn : ((a ^ 2 + b ^ 2 : ℕ) : ZMod ℓ) ≠ 0) :
    (ℓ % 4 = 1 → orderOf (γ ℓ a b) ∣ ℓ - 1) ∧ (ℓ % 4 = 3 → orderOf (γ ℓ a b) ∣ ℓ + 1) := by
  have hu := isUnit_β ℓ a b hn
  have hp := hℓ.out.two_le
  constructor
  · intro h
    apply orderOf_dvd_of_pow_eq_one
    rw [γ_pow_eq_one ℓ a b h2 hn]
    have h1 : β ℓ a b ^ (ℓ - 1) * β ℓ a b = 1 * β ℓ a b := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), one_mul, (β_pow_ℓ ℓ a b).1 h]
    rw [hu.1.mul_left_inj.1 h1]; rfl
  · intro h
    apply orderOf_dvd_of_pow_eq_one
    rw [γ_pow_eq_one ℓ a b h2 hn, pow_succ, (β_pow_ℓ ℓ a b).2 h, mul_comm, β_mul_star]
    simp [algebraMap_eq]

/-- Frobenius: for a prime `ℓ ≡ 3 (mod 4)`, `β ^ (ℓ + 1)` is real. -/
theorem frob_im (ℓ a b : ℕ) [Fact ℓ.Prime] (h : ℓ % 4 = 3) : (β ℓ a b ^ (ℓ + 1)).im = 0 := by
  rw [pow_succ, (β_pow_ℓ ℓ a b).2 h, mul_comm, β_mul_star]
  simp [algebraMap_eq]

/-- One factor of the certificate: `f ∣ E` built from the prime `r`, with `β ^ (E / r)` not real. -/
theorem slot (ℓ a b : ℕ) [Fact ℓ.Prime] (h2 : ℓ ≠ 2) (hn : ((a ^ 2 + b ^ 2 : ℕ) : ZMod ℓ) ≠ 0) {E r f N : ℕ}
    (hE : (β ℓ a b ^ E).im = 0) (hr : r.Prime) (hf : f ∣ E) (hfr : f ∣ r ^ N)
    (hc : (β ℓ a b ^ (E / r)).im ≠ 0) : f ∣ orderOf (γ ℓ a b) := by
  have hγE : γ ℓ a b ^ E = 1 := (γ_pow_eq_one ℓ a b h2 hn E).2 hE
  obtain ⟨k, hk⟩ := orderOf_dvd_of_pow_eq_one hγE
  have hrk : ¬ r ∣ k := by
    rintro ⟨j, rfl⟩
    apply hc
    rw [← γ_pow_eq_one ℓ a b h2 hn]
    have : E / r = orderOf (γ ℓ a b) * j := by
      rw [hk, show orderOf (γ ℓ a b) * (r * j) = r * (orderOf (γ ℓ a b) * j) by ring,
        Nat.mul_div_cancel_left _ hr.pos]
    rw [this, pow_mul, pow_orderOf_eq_one, one_pow]
  have hcop : Nat.Coprime f k :=
    Nat.Coprime.coprime_dvd_left hfr (Nat.Coprime.pow_left N ((Nat.Prime.coprime_iff_not_dvd hr).2 hrk))
  exact hcop.dvd_of_dvd_mul_right (hk ▸ hf)

/-- Every prime factor `ℓ` of `q` is `1 mod F` when `ℓ ≡ 1 (mod 4)`, and `-1 mod F` when `ℓ ≡ 3 (mod 4)`. -/
def Cert (q F : ℕ) : Prop :=
  ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ q → (ℓ % 4 = 1 → F ∣ ℓ - 1) ∧ (ℓ % 4 = 3 → F ∣ ℓ + 1)

theorem cert_of_dvd {q F : ℕ} (hq2 : q % 2 = 1)
    (h : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ q → ∃ a b : ℕ, ((a ^ 2 + b ^ 2 : ℕ) : ZMod ℓ) ≠ 0 ∧
      F ∣ @orderOf _ _ (γ ℓ a b)) : Cert q F := by
  intro ℓ hℓ hd
  have := Fact.mk hℓ
  have h2 : ℓ ≠ 2 := by rintro rfl; omega
  obtain ⟨a, b, hn, hF⟩ := h ℓ hℓ hd
  have ho := orderOf_γ ℓ a b h2 hn
  exact ⟨fun h1 => hF.trans (ho.1 h1), fun h3 => hF.trans (ho.2 h3)⟩

theorem cert_ge {q F ℓ : ℕ} (hq2 : q % 2 = 1) (hc : Cert q F) (hℓ : ℓ.Prime) (hd : ℓ ∣ q) :
    F - 1 ≤ ℓ := by
  have hodd : ℓ % 2 = 1 := by
    rcases hℓ.eq_two_or_odd with h | h
    · subst h; omega
    · exact h
  have h3 := hℓ.two_le
  rcases (show ℓ % 4 = 1 ∨ ℓ % 4 = 3 by omega) with h | h
  · have := Nat.le_of_dvd (by omega) ((hc ℓ hℓ hd).1 h); omega
  · have := Nat.le_of_dvd (by omega) ((hc ℓ hℓ hd).2 h); omega

/-- The square-root bound: every prime factor exceeds `F - 1`, and `(F - 1) ^ 2 > q`. -/
theorem prime_of_cert_sq {q F : ℕ} (hq : 1 < q) (hq2 : q % 2 = 1) (hc : Cert q F)
    (hF : q < (F - 1) ^ 2) : q.Prime := by
  by_contra hnp
  have hℓ : q.minFac.Prime := Nat.minFac_prime (by omega)
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hle := cert_ge hq2 hc hℓ (Nat.minFac_dvd q)
  have := Nat.pow_le_pow_left hle 2
  omega

theorem nonsq {s x : ℕ} (h1 : s * s < x) (h2 : x < (s + 1) * (s + 1)) : ∀ y, y * y ≠ x := by
  intro y hy
  rcases Nat.lt_or_ge s y with h | h
  · have := Nat.mul_self_le_mul_self (show s + 1 ≤ y by omega); omega
  · have := Nat.mul_self_le_mul_self h; omega

theorem cube_core {q F x y : ℕ} (hq : q = x * y) (hx : F ∣ x - 1) (hy : F ∣ y + 1) (hx1 : 2 ≤ x)
    (hxF : F - 1 ≤ x) (hyF : F - 1 ≤ y) (hF2 : 2 ≤ F) (h3 : q < (F - 1) ^ 3) :
    (∃ z, z * z = ((q + 1) / F % F) ^ 2 + 4 * ((q + 1) / F / F)) ∨
    (∃ z, z * z = (F - (q + 1) / F % F) ^ 2 + 4 * ((q + 1) / F / F + 1)) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  have hxa : x = F * a + 1 := by omega
  have hF1 : 1 ≤ F - 1 := by omega
  have ha1 : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; omega
    · exact h
  have hb1 : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · subst h; omega
    · exact h
  -- both factors are below `(F - 1) ^ 2`
  have hxl : x < (F - 1) ^ 2 := by
    by_contra hc; push Not at hc
    have : (F - 1) ^ 3 ≤ x * y := by
      calc (F - 1) ^ 3 = (F - 1) ^ 2 * (F - 1) := by ring
        _ ≤ x * y := Nat.mul_le_mul hc hyF
    omega
  have hyl : y < (F - 1) ^ 2 := by
    by_contra hc; push Not at hc
    have : (F - 1) ^ 3 ≤ x * y := by
      calc (F - 1) ^ 3 = (F - 1) * (F - 1) ^ 2 := by ring
        _ ≤ x * y := Nat.mul_le_mul hxF hc
    omega
  have hsq : (F - 1) ^ 2 + 2 * F = F * F + 1 := by
    obtain ⟨G, rfl⟩ : ∃ G, F = G + 1 := ⟨F - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  have haF : a < F := by
    by_contra hc; push Not at hc
    have : F * F ≤ F * a := Nat.mul_le_mul_left F hc
    omega
  have hbF : b < F := by
    by_contra hc; push Not at hc
    have : F * F ≤ F * b := Nat.mul_le_mul_left F hc
    omega
  have hFpos : 0 < F := by omega
  rcases Nat.lt_or_ge b a with hlt | hab
  swap
  · left
    have ht : q + 1 = F * (F * a * b + (b - a)) := by
      zify [hab, (by omega : 1 ≤ y + 1)] at hq hb hxa ⊢
      have hy' : (y : ℤ) = F * b - 1 := by linarith
      rw [hq, hxa, hy']; ring
    rw [ht, Nat.mul_div_cancel_left _ hFpos]
    have hd : (F * a * b + (b - a)) / F = a * b ∧ (F * a * b + (b - a)) % F = b - a :=
      (Nat.div_mod_unique hFpos).2 ⟨by ring, by omega⟩
    rw [hd.1, hd.2]
    refine ⟨a + b, ?_⟩
    zify [hab]; ring
  · right
    have hab : b ≤ a := hlt.le
    · have hab' : 1 ≤ a * b := Nat.one_le_iff_ne_zero.2 (by positivity)
      have ht : q + 1 = F * (F * (a * b - 1) + (F - (a - b))) := by
        zify [hab, hab', (by omega : a - b ≤ F), (by omega : 1 ≤ y + 1)] at hq hb hxa ⊢
        have hy' : (y : ℤ) = F * b - 1 := by linarith
        rw [hq, hxa, hy']; ring
      rw [ht, Nat.mul_div_cancel_left _ hFpos]
      have hd : (F * (a * b - 1) + (F - (a - b))) / F = a * b - 1 ∧
          (F * (a * b - 1) + (F - (a - b))) % F = F - (a - b) :=
        (Nat.div_mod_unique hFpos).2 ⟨by ring, by omega⟩
      rw [hd.1, hd.2, show F - (F - (a - b)) = a - b by omega, Nat.sub_add_cancel hab']
      refine ⟨a + b, ?_⟩
      zify [hab]; ring


/-- The cube-root bound (Brillhart-Lehmer-Selfridge style): with `(F - 1) ^ 3 > q`, a composite `q ≡ 3 (mod 4)`
would be `(aF + 1)(bF - 1)`, and then one of two numbers read off `(q + 1) / F` would be a square. -/
theorem prime_of_cert_cube {q F : ℕ} (hq4 : q % 4 = 3) (hc : Cert q F) (hF2 : 2 ≤ F)
    (h3 : q < (F - 1) ^ 3)
    (hs1 : ∀ z, z * z ≠ ((q + 1) / F % F) ^ 2 + 4 * ((q + 1) / F / F))
    (hs2 : ∀ z, z * z ≠ (F - (q + 1) / F % F) ^ 2 + 4 * ((q + 1) / F / F + 1)) : q.Prime := by
  have hq2 : q % 2 = 1 := by omega
  by_contra hnp
  have hq1 : 1 < q := by omega
  set x := q.minFac with hxdef
  have hx : x.Prime := Nat.minFac_prime (by omega)
  have hxq : x ∣ q := Nat.minFac_dvd q
  obtain ⟨m, hm⟩ := hxq
  have hge : ∀ ℓ, ℓ.Prime → ℓ ∣ q → F - 1 ≤ ℓ := fun ℓ hℓ hd => cert_ge hq2 hc hℓ hd
  have hm2 : 2 ≤ m := by
    rcases (show m = 0 ∨ m = 1 ∨ 2 ≤ m by omega) with h | h | h
    · subst h; omega
    · subst h; rw [mul_one] at hm; exact absurd (hm ▸ hx) hnp
    · exact h
  -- `m` is prime: otherwise `q` has three prime factors, each at least `F - 1`
  have hmp : m.Prime := by
    by_contra hmnp
    have hy : m.minFac.Prime := Nat.minFac_prime (by omega)
    obtain ⟨k, hk⟩ := Nat.minFac_dvd m
    generalize m.minFac = y at hy hk
    have hk2 : 2 ≤ k := by
      rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with h | h | h
      · subst h; omega
      · subst h; rw [mul_one] at hk; exact absurd (hk ▸ hy) hmnp
      · exact h
    have hz : k.minFac.Prime := Nat.minFac_prime (by omega)
    have hzk : k.minFac ≤ k := Nat.minFac_le (by omega)
    obtain ⟨j, hj⟩ := Nat.minFac_dvd k
    generalize k.minFac = z at hz hzk hj
    subst hj hk
    have h1 := hge x hx ⟨y * (z * j), hm⟩
    have h2 := hge y hy ⟨x * (z * j), by rw [hm]; ring⟩
    have h3' := hge z hz ⟨x * y * j, by rw [hm]; ring⟩
    have : (F - 1) ^ 3 ≤ q := by
      calc (F - 1) ^ 3 = (F - 1) * (F - 1) * (F - 1) := by ring
        _ ≤ x * y * (z * j) := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) (h3'.trans hzk)
        _ = q := by rw [hm]; ring
    omega
  have hxo : x % 2 = 1 := by
    rcases hx.eq_two_or_odd with h | h
    · rw [h] at hm; omega
    · exact h
  have hmo : m % 2 = 1 := by
    rcases hmp.eq_two_or_odd with h | h
    · rw [h] at hm; omega
    · exact h
  have hx2 := hx.two_le
  have hmq : m ∣ q := ⟨x, by rw [hm, mul_comm]⟩
  have hxq' : x ∣ q := ⟨m, hm⟩
  have hmod : (x % 4 = 1 ∧ m % 4 = 3) ∨ (x % 4 = 3 ∧ m % 4 = 1) := by
    have : q % 4 = (x % 4) * (m % 4) % 4 := by rw [hm, Nat.mul_mod]
    rcases (show x % 4 = 1 ∨ x % 4 = 3 by omega) with h | h <;>
    rcases (show m % 4 = 1 ∨ m % 4 = 3 by omega) with h' | h' <;> rw [h, h'] at this <;> omega
  rcases hmod with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases cube_core hm ((hc x hx hxq').1 h1) ((hc m hmp hmq).2 h2) hx2 (hge x hx hxq')
      (hge m hmp hmq) hF2 h3 with ⟨z, hz⟩ | ⟨z, hz⟩
    · exact hs1 z hz
    · exact hs2 z hz
  · rcases cube_core (by rw [hm, mul_comm]) ((hc m hmp hmq).1 h2) ((hc x hx hxq').2 h1) hmp.two_le
      (hge m hmp hmq) (hge x hx hxq') hF2 h3 with ⟨z, hz⟩ | ⟨z, hz⟩
    · exact hs1 z hz
    · exact hs2 z hz

end GN

-- ===== Kern =====

/-! # Kernel-side definitions for counting primes `p` with `p ^ 2 - 2` prime

Stage A works on windows of `2 ^ 14` integers: a sieve mask, a lowest-set-bit loop over the survivors,
a packed CRT build of masks, masked Gaussian ladders, and a verdict per element. Stage B adds two more
order slots for the elements stage A could not certify. Every heuristic choice is re-checked by the
verdicts, so only the checks need proofs. -/

namespace K

/-- `lcm 1..181`. -/
def MS : ℕ := 233398525209048950364126761403658816544333459669051688264166752003070906265328000
/-- Bit `r` set iff `r < 182` is prime. -/
def PS : ℕ := 3843410424057111818797077489405159733260592325839169708


def pw (n : ℕ) : ℕ := Nat.shiftLeft 1 n
def rep (l m : ℕ) : ℕ := (pw (l * m) - 1) / (pw l - 1)
def cls (lo W l r : ℕ) : ℕ := rep l (W / l + 1) <<< ((r + l - lo % l) % l)
def strike (S M : ℕ) : ℕ := S ^^^ (S &&& M)
def sieve (lo W : ℕ) (S : ℕ) (L : List (ℕ × ℕ)) : ℕ :=
  L.foldl (fun S e => strike S (cls lo W e.1 e.2)) S
def surv (lo w W : ℕ) (L : List (ℕ × ℕ)) : ℕ := sieve lo W (pw w - 1) L

def C1 (K W : ℕ) : ℕ := @Nat.rec (fun _ => ℕ) 0 (fun k ih => Nat.add ih (pw (Nat.mul (Nat.sub W 1) k))) K
def C2 (K W : ℕ) : ℕ := @Nat.rec (fun _ => ℕ) 0 (fun k ih => Nat.add ih (pw (Nat.mul W k))) K

/-- Product in `(ℤ/Q)[i]` of reduced pairs (`QQ = Q * Q`). -/
def gm (Q QQ : ℕ) (a b : ℕ × ℕ) : ℕ × ℕ :=
  (Nat.mod (Nat.sub (Nat.add (Nat.mul a.1 b.1) QQ) (Nat.mul a.2 b.2)) Q,
   Nat.mod (Nat.add (Nat.mul a.1 b.2) (Nat.mul a.2 b.1)) Q)

/-- Square in `(ℤ/Q)[i]`: `(a + b)(a - b) + 2 a b i`. -/
def gs (Q : ℕ) (a : ℕ × ℕ) : ℕ × ℕ :=
  (Nat.mod (Nat.mul (Nat.add a.1 a.2) (Nat.sub (Nat.add a.1 Q) a.2)) Q,
   Nat.mod (Nat.shiftLeft (Nat.mul a.1 a.2) 1) Q)

/-- `B ^ e` for `e < 2 ^ nb`, most significant bit first. -/
def upw (Q QQ e nb : ℕ) (B : ℕ × ℕ) : ℕ × ℕ :=
  @Nat.rec (fun _ => ℕ × ℕ) (Nat.mod 1 Q, 0)
    (fun j ih =>
      let s := gs Q ih
      @Bool.rec (fun _ => ℕ × ℕ) s (gm Q QQ s B)
        (Nat.beq (Nat.land (Nat.shiftRight e (Nat.sub (Nat.sub nb 1) j)) 1) 1)) nb

/-- Masked power over a list of masks, least significant first (so the last one is used first). -/
def mpw (Q QQ D : ℕ) (B : ℕ × ℕ) (I : List ℕ) : ℕ × ℕ :=
  let b1 := Nat.sub (Nat.add B.1 Q) 1
  @List.rec ℕ (fun _ => ℕ × ℕ) (Nat.mod 1 Q, 0)
    (fun m _ ih => gm Q QQ (gs Q ih) (Nat.mod (Nat.add D (Nat.mul b1 m)) Q, Nat.mod (Nat.mul B.2 m) Q)) I

/-- Masked scalar factor `(D + (G - 1) m)` for `G = (a, b)`. -/
def mfac (Q D a b m : ℕ) : ℕ × ℕ := (Nat.mod (Nat.add D (Nat.mul (Nat.sub a 1) m)) Q, Nat.mod (Nat.mul b m) Q)

def rgh (L m : ℕ) : ℕ := Nat.div m (Nat.gcd m (Nat.mod L m))
def lowb (m : ℕ) : ℕ := Nat.xor m (Nat.land m (Nat.sub m 1))
/-- Lazy `a && b`. -/
def band (a b : Bool) : Bool := @Bool.rec (fun _ => Bool) false b a
/-- `v` clamped to `b` bits. -/
def fld (v b : ℕ) : ℕ := Nat.land v (Nat.sub (pw b) 1)

/-- One-hot choice of the base `2+i, 3+2i, 4+i, 6+i` (norms 5, 13, 17, 37): the first whose norm
is a non-residue mod `q`, else the first. `NR r` has bit `t` set iff `t` is a non-residue mod `r`. -/
def sel (q : ℕ) : ℕ :=
  @Bool.rec (fun _ => ℕ)
    (@Bool.rec (fun _ => ℕ)
      (@Bool.rec (fun _ => ℕ)
        (@Bool.rec (fun _ => ℕ) 1 8 (Nat.beq (Nat.land (Nat.shiftRight 41370444132 (Nat.mod q 37)) 1) 1))
        4 (Nat.beq (Nat.land (Nat.shiftRight 23784 (Nat.mod q 17)) 1) 1))
      2 (Nat.beq (Nat.land (Nat.shiftRight 2532 (Nat.mod q 13)) 1) 1))
    1 (Nat.beq (Nat.land (Nat.shiftRight 12 (Nat.mod q 5)) 1) 1)

/-- Packed data of `p`: offset (`OB` bits), `(p-1)/R1` or 0 (`EB`), `(p+1)/R2` or 0 (`EB`), base choice (4), top;
every field clamped to its width. -/
def pk (L OB EB base p : ℕ) : ℕ :=
  let a := Nat.sub p 1
  let b := Nat.add p 1
  let r1 := rgh L a
  let r2 := rgh L b
  Nat.add (fld (Nat.sub p base) OB)
   (Nat.add (Nat.shiftLeft (fld (@Bool.rec (fun _ => ℕ) (Nat.div a r1) 0 (Nat.beq r1 1)) EB) OB)
    (Nat.add (Nat.shiftLeft (fld (@Bool.rec (fun _ => ℕ) (Nat.div b r2) 0 (Nat.beq r2 1)) EB) (Nat.add OB EB))
     (Nat.add (Nat.shiftLeft (fld (sel (Nat.sub (Nat.mul p p) 2)) 4) (Nat.add OB (Nat.mul 2 EB))) (pw (Nat.add (Nat.add OB (Nat.mul 2 EB)) 4)))))

/-- Keep `p` unless `LP` shows `p` composite (`LP = lcm 1..R`, `R < p`) or `LQ` shows `q` composite. -/
def tst (LP LQ p : ℕ) : Bool :=
  let q := Nat.sub (Nat.mul p p) 2
  band (Nat.beq (Nat.gcd (Nat.mod LP p) p) 1)
    (let d := Nat.gcd (Nat.mod LQ q) q
     @Bool.rec (fun _ => Bool) (Nat.beq d q) true (Nat.beq d 1))

def nst (x s : ℕ) : ℕ := Nat.shiftRight (Nat.add s (Nat.div x s)) 1
/-- Starting guess `≥ √x` for `x < 2 ^ 68`, within a factor 64. -/
def s0 (x : ℕ) : ℕ :=
  @Bool.rec (fun _ => ℕ)
    (@Bool.rec (fun _ => ℕ)
      (@Bool.rec (fun _ => ℕ) 17179869184 268435456 (Nat.blt x 72057594037927936))
      (@Bool.rec (fun _ => ℕ) 16777216 1048576 (Nat.blt x 1099511627776)) (Nat.blt x 281474976710656))
    (@Bool.rec (fun _ => ℕ)
      (@Bool.rec (fun _ => ℕ) 65536 4096 (Nat.blt x 16777216))
      (@Bool.rec (fun _ => ℕ) 256 16 (Nat.blt x 256)) (Nat.blt x 65536)) (Nat.blt x 4294967296)
/-- Newton iteration from above with early exit (any result is fine for soundness of `nsq`). -/
def isq (x : ℕ) : ℕ :=
  @Nat.rec (fun _ => ℕ → ℕ) (fun s => s)
    (fun _ ih s => @Bool.rec (fun _ => ℕ) s (ih (nst x s)) (Nat.blt (nst x s) s)) 12 (s0 x)
def nsq (x : ℕ) : Bool :=
  let s := isq x
  @Bool.rec (fun _ => Bool) false (Nat.blt x (Nat.mul (Nat.add s 1) (Nat.add s 1))) (Nat.blt (Nat.mul s s) x)
def ftest (q F : ℕ) : Bool :=
  let F1 := Nat.sub F 1
  let d := Nat.div q F1
  @Bool.rec (fun _ => Bool)
    (@Bool.rec (fun _ => Bool) false
      (let t := Nat.div (Nat.add q 1) F
       let u := Nat.mod t F
       let w := Nat.div t F
       @Bool.rec (fun _ => Bool) false
         (nsq (Nat.add (Nat.mul (Nat.sub F u) (Nat.sub F u)) (Nat.mul 4 (Nat.add w 1))))
         (nsq (Nat.add (Nat.mul u u) (Nat.mul 4 w))))
      (Nat.blt (Nat.div d F1) F1))
    true (Nat.blt d F1)

/-- A rough slot `r ∣ m`: `1 < r < RB`, no factor in common with `L`. -/
def vR (L RB r m : ℕ) : Bool :=
  band (Nat.blt 1 r) (band (Nat.blt r RB) (band (Nat.beq (Nat.mod m r) 0) (Nat.beq (Nat.gcd (Nat.mod L r) r) 1)))

/-- Stage A verdict for `p`: `0` if excluded (`q` shares a factor with the rest of the batch, or fails
the Frobenius test), else the certified factor `F ≥ 1` of `q + 1` (lcm of the passing slots). -/
def ckA (L RB EB D Z V1 V2 V3 p : ℕ) : ℕ :=
  let q := Nat.sub (Nat.mul p p) 2
  @Bool.rec (fun _ => ℕ) 0
    (let a := Nat.sub p 1
     let b := Nat.add p 1
     let r1 := rgh L a
     let r2 := rgh L b
     let f1 := @Bool.rec (fun _ => ℕ) 1 r1
       (band (vR L RB r1 a) (band (Nat.blt (Nat.div a r1) (pw EB)) (Nat.beq (Nat.gcd (Nat.mod V1 q) q) 1)))
     let f2 := @Bool.rec (fun _ => ℕ) 1 r2
       (band (vR L RB r2 b) (band (Nat.blt (Nat.div b r2) (pw EB)) (Nat.beq (Nat.gcd (Nat.mod V2 q) q) 1)))
     let t := Nat.mul (lowb a) (lowb b)
     let f3 := @Bool.rec (fun _ => ℕ) 1 t
       (band (Nat.beq (Nat.mod (Nat.mul a b) t) 0) (band (Nat.beq (Nat.mod (pw 64) t) 0)
         (Nat.beq (Nat.gcd (Nat.mod V3 q) q) 1)))
     Nat.lcm f1 (Nat.lcm f2 f3))
    (band (Nat.beq (Nat.gcd (Nat.mod D q) q) 1) (Nat.beq (Nat.mod Z q) 0))

/-- Is `F` enough to certify `q`? -/
def cok (q F : ℕ) : Bool := @Bool.rec (fun _ => Bool) false (ftest q F) (Nat.ble 2 F)

/-- Verdict pass: adds the certified count, and conses `(p, F)` for the rest of the Frobenius passes. -/
def vA (L RB EB D Z V1 V2 V3 : ℕ) (ps : List ℕ) (acc : ℕ × List (ℕ × ℕ)) : ℕ × List (ℕ × ℕ) :=
  @List.rec ℕ (fun _ => ℕ × List (ℕ × ℕ)) acc
    (fun p _ ih =>
      let F := ckA L RB EB D Z V1 V2 V3 p
      @Bool.rec (fun _ => ℕ × List (ℕ × ℕ))
        (@Bool.rec (fun _ => ℕ × List (ℕ × ℕ)) (ih.1, (p, F) :: ih.2) (Nat.add ih.1 1, ih.2)
          (cok (Nat.sub (Nat.mul p p) 2) F))
        ih (Nat.beq F 0)) ps

/-- Add `f * C` into each mask, taking the fields `f` of `N` (width `w`) in order. -/
def lift (w mk C : ℕ) : List ℕ → ℕ → List ℕ :=
  @List.rec ℕ (fun _ => ℕ → List ℕ) (fun _ => [])
    (fun I _ ih N => Nat.add I (Nat.mul (Nat.land N mk) C) :: ih (Nat.shiftRight N w))

/-- Ladders and verdict, from the groups `G` (packed fields, group product) and elements `ps`. -/
def kA (L RB OB EB w nf nb base : ℕ) (G : List (ℕ × ℕ)) (ps : List ℕ) (acc : ℕ × List (ℕ × ℕ)) : ℕ × List (ℕ × ℕ) :=
  let Q := @List.rec (ℕ × ℕ) (fun _ => ℕ) 1 (fun g _ ih => Nat.mul g.2 ih) G
  let mk := Nat.sub (pw w) 1
  let I0 := @Nat.rec (fun _ => List ℕ) [] (fun _ ih => 0 :: ih) nf
  let I := @List.rec (ℕ × ℕ) (fun _ => List ℕ) I0 (fun g _ ih => lift w mk (Nat.div Q g.2) ih g.1) G
  let QQ := Nat.mul Q Q
  let Lo := List.take OB I
  let Le1 := List.take EB (List.drop OB I)
  let Le2 := List.take EB (List.drop (Nat.add OB EB) I)
  let Ls := List.drop (Nat.add OB (Nat.mul 2 EB)) I
  let D := List.getD Ls 4 0
  let B0 := gm Q QQ (gm Q QQ (mfac Q D 2 1 (List.getD Ls 0 0)) (mfac Q D 3 2 (List.getD Ls 1 0)))
                    (gm Q QQ (mfac Q D 4 1 (List.getD Ls 2 0)) (mfac Q D 6 1 (List.getD Ls 3 0)))
  let Ym := gm Q QQ (upw Q QQ (Nat.sub base 1) nb B0) (mpw Q QQ D B0 Lo)
  let Yp := gm Q QQ Ym (gs Q B0)
  let V3 := gm Q QQ (upw Q QQ (Nat.add (Nat.shiftRight base 1) 1) nb Ym) (mpw Q QQ D Ym (List.drop 1 Lo))
  let Z := gs Q V3
  vA L RB EB D Z.2 (mpw Q QQ D Yp Le1).2 (mpw Q QQ D Ym Le2).2 V3.2 ps acc

/-- Inner loop over the set bits of one sub-window `x` (positions `b + j`, `j < 2 ^ 11`), continuation `K`. -/
def il {R : Type} (P T L OB EB LP LQ w c1 c2 g base b : ℕ)
    (K : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → List ℕ → R) (fuel : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → List ℕ → R :=
  @Nat.rec (fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → List ℕ → R)
    (fun _ N Qg Qr c G ps => K N Qg Qr c G ps)
    (fun _ ih x N Qg Qr c G ps =>
      @Bool.rec (fun _ => R)
        (let y := Nat.land x (Nat.sub x 1)
         let p := Nat.add b (Nat.land (Nat.shiftRight T (Nat.mul 11 (Nat.mod (Nat.xor x y) P))) 2047)
         @Bool.rec (fun _ => R) (ih y N Qg Qr c G ps)
           (let q := Nat.sub (Nat.mul p p) 2
            let n := Nat.land (Nat.mul (pk L OB EB base p) c1) c2
            let N' := Nat.add (Nat.mul N q) (Nat.land Qr (Nat.sub (Nat.shiftLeft n w) n))
            let Q' := Nat.mul Qg q
            @Bool.rec (fun _ => R) (ih y N' Q' (Nat.mul Qr q) (Nat.add c 1) G (p :: ps))
              (ih y 0 1 c2 0 ((N', Q') :: G) (p :: ps)) (Nat.beq (Nat.add c 1) g))
           (tst LP LQ p))
        (K N Qg Qr c G ps) (Nat.beq x 0)) fuel

/-- Outer loop over the sub-windows of `X` (window base `base`), then ladders and verdict. -/
def ol (P T L RB OB EB LP LQ w c1 c2 g nf nb base X : ℕ) (acc : ℕ × List (ℕ × ℕ)) (fuel : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → List ℕ → ℕ × List (ℕ × ℕ) :=
  @Nat.rec (fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → List ℕ → ℕ × List (ℕ × ℕ))
    (fun _ N Qg _ c G ps =>
      kA L RB OB EB w nf nb base (@Bool.rec (fun _ => List (ℕ × ℕ)) ((N, Qg) :: G) G (Nat.beq c 0)) ps acc)
    (fun _ ih s N Qg Qr c G ps =>
      il P T L OB EB LP LQ w c1 c2 g base (Nat.add base (Nat.mul 2048 s))
        (fun N Qg Qr c G ps => ih (Nat.add s 1) N Qg Qr c G ps) 2049
        (Nat.land (Nat.shiftRight X (Nat.mul 2048 s)) (Nat.sub (pw 2048) 1)) N Qg Qr c G ps) fuel

/-! ### Stage B: two more slots, from the primes below `2 ^ 15` of `p - 1` and `p + 1` -/

/-- Record a found prime `x` (or `1`): skip it while `sk > 0`, else fill `ra`, then `rb`. -/
def ins {R : Type} (x sk ra rb : ℕ) (K : ℕ → ℕ → ℕ → R) : R :=
  @Bool.rec (fun _ => R)
    (@Bool.rec (fun _ => R)
      (@Bool.rec (fun _ => R)
        (@Bool.rec (fun _ => R) (K sk ra rb) (K sk ra x) (Nat.beq rb 1))
        (K sk x rb) (Nat.beq ra 1))
      (K (Nat.sub sk 1) ra rb) (Nat.blt 0 sk))
    (K sk ra rb) (Nat.beq x 1)

/-- Heuristic search (validated later) for two primes `ra, rb < 2^14` of `m = (p-1)(p+1)`, scanning
the products `Lk` of the primes in `[2^k, 2^(k+1))` from the top, after skipping `sk` of them. -/
def scan (p : ℕ) (DL : List (ℕ × ℕ)) (sk : ℕ) : ℕ × ℕ :=
  let m := Nat.mul (Nat.sub p 1) (Nat.add p 1)
  @List.rec (ℕ × ℕ) (fun _ => ℕ → ℕ → ℕ → ℕ × ℕ) (fun _ ra rb => (ra, rb))
    (fun e _ ih sk ra rb =>
      @Bool.rec (fun _ => ℕ × ℕ)
        (let x := Nat.gcd (Nat.mod e.1 m) m
         @Bool.rec (fun _ => ℕ × ℕ)
           (let bd := pw (Nat.mul 2 e.2)
            @Bool.rec (fun _ => ℕ × ℕ)
              (let x1 := Nat.gcd x (Nat.sub p 1)
               let x2 := Nat.gcd x (Nat.add p 1)
               let y1 := @Bool.rec (fun _ => ℕ) 1 x1 (Nat.blt x1 bd)
               let y2 := @Bool.rec (fun _ => ℕ) 1 x2 (Nat.blt x2 bd)
               let hi := @Bool.rec (fun _ => ℕ) y2 y1 (Nat.blt y2 y1)
               let lo := @Bool.rec (fun _ => ℕ) y1 y2 (Nat.blt y2 y1)
               ins hi sk ra rb (fun sk ra rb => ins lo sk ra rb ih))
              (ins x sk ra rb ih) (Nat.blt x bd))
           (ih sk ra rb) (Nat.beq x 1))
        (ra, rb) (Nat.blt 1 rb)) DL sk 1 1

/-- Exponent for the slot `r`: `(p + 1) / r` if `r ∣ p + 1` (base `Ym`), else `(p - 1) / r` (base `Yp`); `0` if `r = 1`. -/
def sxe (p r : ℕ) : ℕ :=
  @Bool.rec (fun _ => ℕ)
    (@Bool.rec (fun _ => ℕ) (Nat.div (Nat.sub p 1) r) (Nat.div (Nat.add p 1) r) (Nat.beq (Nat.mod (Nat.add p 1) r) 0))
    0 (Nat.beq r 1)
def sid (p r : ℕ) : ℕ := @Bool.rec (fun _ => ℕ) 0 1 (Nat.beq (Nat.mod (Nat.add p 1) r) 0)

/-- Packed data for stage B: `p - 1` (`NB` bits), `ea` (`XB`), `eb` (`XB`), base choice (4), top, side a, side b. -/
def pkB (NB XB p ra rb : ℕ) : ℕ :=
  let o := Nat.add NB (Nat.mul 2 XB)
  Nat.add (fld (Nat.sub p 1) NB)
   (Nat.add (Nat.shiftLeft (fld (sxe p ra) XB) NB)
    (Nat.add (Nat.shiftLeft (fld (sxe p rb) XB) (Nat.add NB XB))
     (Nat.add (Nat.shiftLeft (fld (sel (Nat.sub (Nat.mul p p) 2)) 4) o)
      (Nat.add (pw (Nat.add o 4)) (Nat.add (Nat.shiftLeft (fld (sid p ra) 1) (Nat.add o 5)) (Nat.shiftLeft (fld (sid p rb) 1) (Nat.add o 6)))))))

/-- `r < 2^15` is prime: by the table `PS` below 182, else coprime to `lcm 1..181` (`182 ^ 2 > 2 ^ 15`). -/
def vpr (r : ℕ) : Bool :=
  @Bool.rec (fun _ => Bool)
    (band (Nat.blt r 32768) (Nat.beq (Nat.gcd (Nat.mod MS r) r) 1))
    (Nat.beq (Nat.land (Nat.shiftRight PS r) 1) 1) (Nat.blt r 182)

/-- A stage B slot `r` for `p`: prime, dividing `p + 1` or `p - 1`, exponent within its field. -/
def vsl (XB p r : ℕ) : Bool :=
  band (vpr r) (band (@Bool.rec (fun _ => Bool) (Nat.beq (Nat.mod (Nat.sub p 1) r) 0) true (Nat.beq (Nat.mod (Nat.add p 1) r) 0))
    (Nat.blt (sxe p r) (pw XB)))

/-- Slot primes for `p` from a hint list `(p, ra, rb)` (validated later). -/
def hl (H : List (ℕ × ℕ × ℕ)) (p : ℕ) : ℕ × ℕ :=
  @List.rec (ℕ × ℕ × ℕ) (fun _ => ℕ × ℕ) (1, 1) (fun h _ ih => @Bool.rec (fun _ => ℕ × ℕ) ih h.2 (Nat.beq h.1 p)) H

/-- `c * (s ? X : Y)` from the mask `m ≡ s c` and `D ≡ c`. -/
def msel (Q D m : ℕ) (X Y : ℕ × ℕ) : ℕ × ℕ :=
  (Nat.mod (Nat.add (Nat.mul D Y.1) (Nat.mul m (Nat.sub (Nat.add X.1 Q) Y.1))) Q,
   Nat.mod (Nat.add (Nat.mul D Y.2) (Nat.mul m (Nat.sub (Nat.add X.2 Q) Y.2))) Q)

/-- Group build over the stage B elements `(p, F)`; also records `(p, F, ra, rb)`. -/
def bB (NB XB : ℕ) (ch : ℕ → ℕ × ℕ) (w c1 c2 g : ℕ) :
    List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ × ℕ × ℕ) →
      List (ℕ × ℕ) × List (ℕ × ℕ × ℕ × ℕ) :=
  @List.rec (ℕ × ℕ) (fun _ => ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ × ℕ × ℕ) →
      List (ℕ × ℕ) × List (ℕ × ℕ × ℕ × ℕ))
    (fun N Qg _ c G es => (@Bool.rec (fun _ => List (ℕ × ℕ)) ((N, Qg) :: G) G (Nat.beq c 0), es))
    (fun e _ ih N Qg Qr c G es =>
      let p := e.1
      let r := ch p
      let q := Nat.sub (Nat.mul p p) 2
      let n := Nat.land (Nat.mul (pkB NB XB p r.1 r.2) c1) c2
      let N' := Nat.add (Nat.mul N q) (Nat.land Qr (Nat.sub (Nat.shiftLeft n w) n))
      let Q' := Nat.mul Qg q
      let es' := (p, e.2, r.1, r.2) :: es
      @Bool.rec (fun _ => List (ℕ × ℕ) × List (ℕ × ℕ × ℕ × ℕ)) (ih N' Q' (Nat.mul Qr q) (Nat.add c 1) G es')
        (ih 0 1 c2 0 ((N', Q') :: G) es') (Nat.beq (Nat.add c 1) g))

/-- Stage B verdict pass: adds the certified count, conses `(p, F')` for the rest. -/
def vB (XB Va Vb : ℕ) (es : List (ℕ × ℕ × ℕ × ℕ)) (acc : ℕ × List (ℕ × ℕ)) : ℕ × List (ℕ × ℕ) :=
  @List.rec (ℕ × ℕ × ℕ × ℕ) (fun _ => ℕ × List (ℕ × ℕ)) acc
    (fun e _ ih =>
      let p := e.1
      let q := Nat.sub (Nat.mul p p) 2
      let ra := e.2.2.1
      let rb := e.2.2.2
      let fa := @Bool.rec (fun _ => ℕ) 1 ra (band (vsl XB p ra) (Nat.beq (Nat.gcd (Nat.mod Va q) q) 1))
      let fb := @Bool.rec (fun _ => ℕ) 1 rb (band (vsl XB p rb) (Nat.beq (Nat.gcd (Nat.mod Vb q) q) 1))
      let F := Nat.lcm e.2.1 (Nat.lcm fa fb)
      @Bool.rec (fun _ => ℕ × List (ℕ × ℕ)) (ih.1, (p, F) :: ih.2) (Nat.add ih.1 1, ih.2) (cok q F)) es

/-- Stage B: from `(count, leftovers)` to `(count', leftovers')`, skipping the first `sk` primes found. -/
def sB (NB XB : ℕ) (ch : ℕ → ℕ × ℕ) (w c1 c2 g nf : ℕ) (acc : ℕ × List (ℕ × ℕ)) : ℕ × List (ℕ × ℕ) :=
  let R := bB NB XB ch w c1 c2 g acc.2 0 1 c2 0 [] []
  let G := R.1
  let Q := @List.rec (ℕ × ℕ) (fun _ => ℕ) 1 (fun g _ ih => Nat.mul g.2 ih) G
  let mk := Nat.sub (pw w) 1
  let I0 := @Nat.rec (fun _ => List ℕ) [] (fun _ ih => 0 :: ih) nf
  let I := @List.rec (ℕ × ℕ) (fun _ => List ℕ) I0 (fun g _ ih => lift w mk (Nat.div Q g.2) ih g.1) G
  let QQ := Nat.mul Q Q
  let L1 := List.take NB I
  let La := List.take XB (List.drop NB I)
  let Lb := List.take XB (List.drop (Nat.add NB XB) I)
  let Ls := List.drop (Nat.add NB (Nat.mul 2 XB)) I
  let D := List.getD Ls 4 0
  let B0 := gm Q QQ (gm Q QQ (mfac Q D 2 1 (List.getD Ls 0 0)) (mfac Q D 3 2 (List.getD Ls 1 0)))
                    (gm Q QQ (mfac Q D 4 1 (List.getD Ls 2 0)) (mfac Q D 6 1 (List.getD Ls 3 0)))
  let Ym := mpw Q QQ D B0 L1
  let Yp := gm Q QQ Ym (gs Q B0)
  let Ya := msel Q D (List.getD Ls 5 0) Ym Yp
  let Yb := msel Q D (List.getD Ls 6 0) Ym Yp
  vB XB (mpw Q QQ D Ya La).2 (mpw Q QQ D Yb Lb).2 R.2 (acc.1, [])

end K

-- ===== Ladder =====

/-! # Gaussian arithmetic of the kernel ladders, read in `(ZMod ℓ)[i]` for `ℓ ∣ Q` -/

namespace L
open GN K QuadraticAlgebra

/-- The image of a pair in `(ZMod ℓ)[i]`. -/
def φ (ℓ : ℕ) (a : ℕ × ℕ) : A ℓ := ⟨(a.1 : ZMod ℓ), (a.2 : ZMod ℓ)⟩

/-- Reduced modulo `Q`. -/
def Rd (Q : ℕ) (a : ℕ × ℕ) : Prop := a.1 < Q ∧ a.2 < Q

theorem cmod {ℓ Q : ℕ} (h : ℓ ∣ Q) (n : ℕ) : ((n % Q : ℕ) : ZMod ℓ) = n := by
  have hQ : (Q : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff Q ℓ).2 h
  have := congrArg (fun x : ℕ => (x : ZMod ℓ)) (Nat.mod_add_div n Q)
  simp only [Nat.cast_add, Nat.cast_mul, hQ, zero_mul, add_zero] at this
  exact this

theorem cmod' {ℓ Q : ℕ} (h : ℓ ∣ Q) (n : ℕ) : ((Nat.mod n Q : ℕ) : ZMod ℓ) = n := cmod h n

theorem shl1 (x : ℕ) : Nat.shiftLeft x 1 = 2 * x := rfl

theorem rd_mk {Q x y : ℕ} (hQ : 0 < Q) : Rd Q (x % Q, y % Q) := ⟨Nat.mod_lt _ hQ, Nat.mod_lt _ hQ⟩

theorem rd_mk' {Q x y : ℕ} (hQ : 0 < Q) : Rd Q (Nat.mod x Q, Nat.mod y Q) := ⟨Nat.mod_lt _ hQ, Nat.mod_lt _ hQ⟩

theorem gm_rd {Q QQ : ℕ} (hQ : 0 < Q) (a b : ℕ × ℕ) : Rd Q (gm Q QQ a b) := rd_mk hQ

theorem gs_rd {Q : ℕ} (hQ : 0 < Q) (a : ℕ × ℕ) : Rd Q (gs Q a) := rd_mk hQ

theorem φ_gm {ℓ Q QQ : ℕ} (hℓ : ℓ ∣ Q) (hQQ : QQ = Q * Q) {a b : ℕ × ℕ} (ha : Rd Q a) (hb : Rd Q b) :
    φ ℓ (gm Q QQ a b) = φ ℓ a * φ ℓ b := by
  have hQ : (Q : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff Q ℓ).2 hℓ
  have hle : a.2 * b.2 ≤ a.1 * b.1 + QQ := by
    rw [hQQ]; exact le_add_left (Nat.mul_le_mul ha.2.le hb.2.le)
  ext
  · simp only [φ, gm, re_mul, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
    rw [cmod' hℓ, Nat.cast_sub hle]; push_cast; rw [hQQ]; push_cast; rw [hQ]; ring
  · simp only [φ, gm, im_mul, Nat.add_eq, Nat.mul_eq]
    rw [cmod' hℓ]; push_cast; ring

theorem φ_gs {ℓ Q : ℕ} (hℓ : ℓ ∣ Q) {a : ℕ × ℕ} (ha : Rd Q a) : φ ℓ (gs Q a) = φ ℓ a ^ 2 := by
  have hQ : (Q : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff Q ℓ).2 hℓ
  have hle : a.2 ≤ a.1 + Q := le_add_left ha.2.le
  rw [pow_two]
  ext
  · simp only [φ, gs, re_mul, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
    rw [cmod' hℓ]; push_cast [Nat.cast_sub hle]; rw [hQ]; ring
  · simp only [φ, gs, im_mul, Nat.add_eq, Nat.mul_eq]
    rw [cmod' hℓ, shl1]; push_cast; ring

theorem φ_one {ℓ Q : ℕ} (hℓ : ℓ ∣ Q) : φ ℓ (Nat.mod 1 Q, 0) = 1 := by
  ext
  · simp only [φ]; rw [cmod' hℓ]; simp
  · simp [φ]

/-- A masked factor: `D ≡ c` and `m ≡ s c` give `c * (a + b i) ^ s`. -/
theorem φ_mfac {ℓ Q D a b m : ℕ} (hℓ : ℓ ∣ Q) (ha : 1 ≤ a) {c : ZMod ℓ} (s : Bool)
    (hD : (D : ZMod ℓ) = c) (hm : (m : ZMod ℓ) = if s then c else 0) :
    φ ℓ (mfac Q D a b m) = QuadraticAlgebra.C c * (if s then β ℓ a b else 1) := by
  cases s <;> simp only [Bool.false_eq_true, if_false, if_true] at hm ⊢ <;> ext <;>
    simp only [φ, mfac, β, Nat.add_eq, Nat.mul_eq, Nat.sub_eq, re_mul, im_mul, QuadraticAlgebra.re_C, QuadraticAlgebra.im_C,
      re_one, im_one] <;> rw [cmod' hℓ] <;> push_cast [Nat.cast_sub ha] <;> (try rw [hD]) <;> (try rw [hm]) <;> ring

theorem mfac_rd {Q : ℕ} (hQ : 0 < Q) (D a b m : ℕ) : Rd Q (mfac Q D a b m) := rd_mk hQ

/-- Masked choice: `c * (s ? X : Y)`. -/
theorem φ_msel {ℓ Q D m : ℕ} (hℓ : ℓ ∣ Q) {X Y : ℕ × ℕ} (hX : Rd Q X) (hY : Rd Q Y) {c : ZMod ℓ}
    (s : Bool) (hD : (D : ZMod ℓ) = c) (hm : (m : ZMod ℓ) = if s then c else 0) :
    φ ℓ (msel Q D m X Y) = QuadraticAlgebra.C c * (if s then φ ℓ X else φ ℓ Y) := by
  have hQ : (Q : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff Q ℓ).2 hℓ
  have h1 : Y.1 ≤ X.1 + Q := le_add_left hY.1.le
  have h2 : Y.2 ≤ X.2 + Q := le_add_left hY.2.le
  cases s <;> simp only [Bool.false_eq_true, if_false, if_true] at hm ⊢ <;> ext <;>
    simp only [φ, msel, Nat.add_eq, Nat.mul_eq, Nat.sub_eq, re_mul, im_mul, QuadraticAlgebra.re_C, QuadraticAlgebra.im_C] <;>
    rw [cmod' hℓ] <;> push_cast [Nat.cast_sub h1, Nat.cast_sub h2] <;> rw [hD, hm, hQ] <;> ring

theorem msel_rd {Q : ℕ} (hQ : 0 < Q) (D m : ℕ) (X Y : ℕ × ℕ) : Rd Q (msel Q D m X Y) := rd_mk hQ

/-- Value of a little-endian list of bits. -/
def bv : List Bool → ℕ
  | [] => 0
  | s :: t => s.toNat + 2 * bv t

theorem bv_lt (bs : List Bool) : bv bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [bv]
  | cons s t ih => cases s <;> simp [bv, pow_succ] <;> omega

theorem mpw_nil (Q QQ D : ℕ) (B : ℕ × ℕ) : mpw Q QQ D B [] = (Nat.mod 1 Q, 0) := rfl

theorem mpw_cons (Q QQ D : ℕ) (B : ℕ × ℕ) (m : ℕ) (I : List ℕ) :
    mpw Q QQ D B (m :: I) = gm Q QQ (gs Q (mpw Q QQ D B I))
      (Nat.mod (Nat.add D (Nat.mul (Nat.sub (Nat.add B.1 Q) 1) m)) Q, Nat.mod (Nat.mul B.2 m) Q) := rfl

theorem mpw_rd {Q : ℕ} (hQ : 0 < Q) (QQ D : ℕ) (B : ℕ × ℕ) (I : List ℕ) : Rd Q (mpw Q QQ D B I) := by
  cases I with
  | nil => exact ⟨Nat.mod_lt _ hQ, hQ⟩
  | cons m I => rw [mpw_cons]; exact gm_rd hQ _ _

/-- The factor used in `mpw`. -/
theorem φ_mfacB {ℓ Q D m : ℕ} (hℓ : ℓ ∣ Q) (hQ : 0 < Q) {B : ℕ × ℕ} {c : ZMod ℓ} (s : Bool)
    (hD : (D : ZMod ℓ) = c) (hm : (m : ZMod ℓ) = if s then c else 0) :
    φ ℓ (Nat.mod (Nat.add D (Nat.mul (Nat.sub (Nat.add B.1 Q) 1) m)) Q, Nat.mod (Nat.mul B.2 m) Q) =
      QuadraticAlgebra.C c * (if s then φ ℓ B else 1) := by
  have hQ0 : (Q : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff Q ℓ).2 hℓ
  have h1 : 1 ≤ B.1 + Q := by omega
  cases s <;> simp only [Bool.false_eq_true, if_false, if_true] at hm ⊢ <;> ext <;>
    simp only [φ, Nat.add_eq, Nat.mul_eq, Nat.sub_eq, re_mul, im_mul, QuadraticAlgebra.re_C,
      QuadraticAlgebra.im_C, re_one, im_one] <;>
    rw [cmod' hℓ] <;> push_cast [Nat.cast_sub h1] <;> (try rw [hD]) <;> (try rw [hm]) <;> (try rw [hQ0]) <;> ring

/-- Masked ladder: masks `m ≡ s c` (little-endian bits `s`), `D ≡ c`. -/
theorem φ_mpw {ℓ Q QQ D : ℕ} (hℓ : ℓ ∣ Q) (hQ : 0 < Q) (hQQ : QQ = Q * Q) {B : ℕ × ℕ} (hB : Rd Q B)
    {c : ZMod ℓ} (hD : (D : ZMod ℓ) = c) {I : List ℕ} {bs : List Bool}
    (hI : List.Forall₂ (fun (m : ℕ) (s : Bool) => (m : ZMod ℓ) = if s then c else 0) I bs) :
    φ ℓ (mpw Q QQ D B I) = QuadraticAlgebra.C c ^ (2 ^ I.length - 1) * φ ℓ B ^ bv bs := by
  induction hI with
  | nil => simp [mpw_nil, φ_one hℓ, bv]
  | @cons m s I bs hm _ ih =>
    rw [mpw_cons, φ_gm hℓ hQQ (gs_rd hQ _) (rd_mk' hQ), φ_gs hℓ (mpw_rd hQ _ _ _ _), ih,
      φ_mfacB hℓ hQ s hD hm]
    have h2 : 2 ^ (m :: I).length - 1 = 2 * (2 ^ I.length - 1) + 1 := by
      simp only [List.length_cons, pow_succ]; have := Nat.one_le_two_pow (n := I.length); omega
    rw [h2]
    cases s <;> simp only [bv, Bool.toNat_false, Bool.toNat_true, Bool.false_eq_true, if_false, if_true] <;>
      ring

/-- `upw` after `j` steps. -/
def upwj (Q QQ e nb : ℕ) (B : ℕ × ℕ) (j : ℕ) : ℕ × ℕ :=
  @Nat.rec (fun _ => ℕ × ℕ) (Nat.mod 1 Q, 0)
    (fun j ih =>
      let s := gs Q ih
      @Bool.rec (fun _ => ℕ × ℕ) s (gm Q QQ s B)
        (Nat.beq (Nat.land (Nat.shiftRight e (Nat.sub (Nat.sub nb 1) j)) 1) 1)) j

theorem upw_eq (Q QQ e nb : ℕ) (B : ℕ × ℕ) : upw Q QQ e nb B = upwj Q QQ e nb B nb := rfl

theorem bit_eq (e k : ℕ) : Nat.land (Nat.shiftRight e k) 1 = e / 2 ^ k % 2 := by
  show (e >>> k) &&& 1 = _
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]

theorem upwj_rd {Q : ℕ} (hQ : 0 < Q) (QQ e nb : ℕ) (B : ℕ × ℕ) (j : ℕ) : Rd Q (upwj Q QQ e nb B j) := by
  cases j with
  | zero => exact ⟨Nat.mod_lt _ hQ, hQ⟩
  | succ j =>
    show Rd Q (@Bool.rec (fun _ => ℕ × ℕ) _ _ _)
    generalize Nat.beq _ _ = b
    cases b
    · exact gs_rd hQ _
    · exact gm_rd hQ _ _

theorem φ_upwj {ℓ Q QQ e nb : ℕ} (hℓ : ℓ ∣ Q) (hQ : 0 < Q) (hQQ : QQ = Q * Q) {B : ℕ × ℕ} (hB : Rd Q B)
    (he : e < 2 ^ nb) (j : ℕ) (hj : j ≤ nb) : φ ℓ (upwj Q QQ e nb B j) = φ ℓ B ^ (e / 2 ^ (nb - j)) := by
  induction j with
  | zero =>
    rw [Nat.sub_zero, Nat.div_eq_of_lt he, pow_zero]; exact φ_one hℓ
  | succ j ih =>
    have ih := ih (by omega)
    have hk : nb - j = (nb - 1 - j) + 1 := by omega
    have hk' : nb - (j + 1) = nb - 1 - j := by omega
    have hdiv : e / 2 ^ (nb - 1 - j) = 2 * (e / 2 ^ (nb - j)) + e / 2 ^ (nb - 1 - j) % 2 := by
      rw [hk, pow_succ, ← Nat.div_div_eq_div_mul]; omega
    have hb : Nat.land (Nat.shiftRight e (Nat.sub (Nat.sub nb 1) j)) 1 = e / 2 ^ (nb - 1 - j) % 2 :=
      bit_eq _ _
    show φ ℓ (@Bool.rec (fun _ => ℕ × ℕ) (gs Q (upwj Q QQ e nb B j)) (gm Q QQ (gs Q (upwj Q QQ e nb B j)) B)
      (Nat.beq (Nat.land (Nat.shiftRight e (Nat.sub (Nat.sub nb 1) j)) 1) 1)) = _
    rw [hb, hk']
    rcases Nat.mod_two_eq_zero_or_one (e / 2 ^ (nb - 1 - j)) with h | h
    · rw [h]
      show φ ℓ (gs Q _) = _
      rw [φ_gs hℓ (upwj_rd hQ _ _ _ _ _), ih]
      conv_rhs => rw [hdiv, h]
      ring
    · rw [h]
      show φ ℓ (gm Q QQ _ B) = _
      rw [φ_gm hℓ hQQ (gs_rd hQ _) hB, φ_gs hℓ (upwj_rd hQ _ _ _ _ _), ih]
      conv_rhs => rw [hdiv, h]
      ring

theorem φ_upw {ℓ Q QQ e nb : ℕ} (hℓ : ℓ ∣ Q) (hQ : 0 < Q) (hQQ : QQ = Q * Q) {B : ℕ × ℕ} (hB : Rd Q B)
    (he : e < 2 ^ nb) : φ ℓ (upw Q QQ e nb B) = φ ℓ B ^ e := by
  rw [upw_eq, φ_upwj hℓ hQ hQQ hB he nb le_rfl, Nat.sub_self, pow_zero, Nat.div_one]

theorem upw_rd {Q : ℕ} (hQ : 0 < Q) (QQ e nb : ℕ) (B : ℕ × ℕ) : Rd Q (upw Q QQ e nb B) := upwj_rd hQ _ _ _ _ _

end L

-- ===== Packed =====

/-! # Packed bit-field vectors: the CRT mask build of stage A -/

namespace PK
open K

theorem pw_eq (n : ℕ) : pw n = 2 ^ n := Nat.one_shiftLeft n

/-- A packed vector: field `k < K` (width `w`) holds `F k`. -/
def pv (w K : ℕ) (F : ℕ → ℕ) : ℕ := ∑ k ∈ Finset.range K, F k * 2 ^ (w * k)

theorem pv_zero (w : ℕ) (F : ℕ → ℕ) : pv w 0 F = 0 := by simp [pv]

theorem pv_succ (w K : ℕ) (F : ℕ → ℕ) : pv w (K + 1) F = pv w K F + F K * 2 ^ (w * K) :=
  Finset.sum_range_succ _ _

theorem pv_lt (w K : ℕ) (F : ℕ → ℕ) (hF : ∀ k < K, F k < 2 ^ w) : pv w K F < 2 ^ (w * K) := by
  induction K with
  | zero => simp [pv]
  | succ K ih =>
    rw [pv_succ]
    have h1 := ih (fun k hk => hF k (by omega))
    have h2 := hF K (by omega)
    calc pv w K F + F K * 2 ^ (w * K) < 2 ^ (w * K) + F K * 2 ^ (w * K) := by omega
      _ = (F K + 1) * 2 ^ (w * K) := by ring
      _ ≤ 2 ^ w * 2 ^ (w * K) := Nat.mul_le_mul_right _ h2
      _ = 2 ^ (w * (K + 1)) := by rw [← pow_add]; ring_nf

theorem testBit_pv (w K : ℕ) (F : ℕ → ℕ) (hw : 0 < w) (hF : ∀ k < K, F k < 2 ^ w) (j : ℕ) :
    (pv w K F).testBit j = (decide (j / w < K) && (F (j / w)).testBit (j % w)) := by
  induction K with
  | zero => simp [pv]
  | succ K ih =>
    have hlt := pv_lt w K F (fun k hk => hF k (by omega))
    rw [pv_succ, Nat.add_comm, mul_comm (F K), Nat.testBit_two_pow_mul_add _ hlt]
    by_cases hj : j < w * K
    · rw [if_pos hj, ih (fun k hk => hF k (by omega))]
      have : j / w < K := (Nat.div_lt_iff_lt_mul hw).2 (by rw [mul_comm]; exact hj)
      simp [this, show j / w < K + 1 by omega]
    · rw [if_neg hj]
      obtain ⟨r, rfl⟩ : ∃ r, j = w * K + r := ⟨j - w * K, by omega⟩
      rw [Nat.add_sub_cancel_left]
      have hd : (w * K + r) / w = K + r / w := by
        rw [Nat.add_comm, Nat.add_mul_div_left _ _ hw]; ring
      have hm : (w * K + r) % w = r % w := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_left]
      rw [hd, hm]
      by_cases hr : r < w
      · rw [Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr]; simp
      · have h0 : (F K).testBit r = false :=
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (hF K (by omega)) (Nat.pow_le_pow_right (by norm_num) (by omega)))
        have : ¬ (K + r / w < K + 1) := by
          have : 1 ≤ r / w := (Nat.one_le_div_iff hw).2 (by omega)
          omega
        simp [h0, this]

theorem pv_add (w K : ℕ) (F G : ℕ → ℕ) : pv w K F + pv w K G = pv w K (fun k => F k + G k) := by
  simp only [pv, ← Finset.sum_add_distrib, add_mul]

theorem pv_mul (w K : ℕ) (F : ℕ → ℕ) (q : ℕ) : pv w K F * q = pv w K (fun k => F k * q) := by
  simp only [pv, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro k _; ring

theorem pv_land (w K : ℕ) (F G : ℕ → ℕ) (hw : 0 < w) (hF : ∀ k < K, F k < 2 ^ w) (hG : ∀ k < K, G k < 2 ^ w) :
    pv w K F &&& pv w K G = pv w K (fun k => F k &&& G k) := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_land, testBit_pv w K F hw hF, testBit_pv w K G hw hG,
    testBit_pv w K _ hw (fun k hk => Nat.and_lt_two_pow _ (hG k hk)), Nat.testBit_land]
  cases decide (j / w < K) <;> simp

theorem testBit_one' (i : ℕ) : Nat.testBit 1 i = decide (i = 0) := by
  cases i with
  | zero => rfl
  | succ i => simp [Nat.testBit_succ]

theorem C1_eq (K W : ℕ) : C1 K W = pv (W - 1) K (fun _ => 1) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    show Nat.add (C1 K W) (pw (Nat.mul (Nat.sub W 1) K)) = _
    rw [pv_succ, ← ih, pw_eq]; simp

theorem C2_eq (K W : ℕ) : C2 K W = pv W K (fun _ => 1) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    show Nat.add (C2 K W) (pw (Nat.mul W K)) = _
    rw [pv_succ, ← ih, pw_eq]; simp

/-- The spread: `v * C1` has a copy of `v` every `W - 1` bits, so bit `k` of `v` lands on `W k`. -/
theorem spread (v K W : ℕ) (hv : v < 2 ^ K) (hKW : K + 1 ≤ W) :
    Nat.land (Nat.mul v (C1 K W)) (C2 K W) = pv W K (fun k => (v.testBit k).toNat) := by
  have hW : 0 < W := by omega
  have hv' : v < 2 ^ (W - 1) := lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) (by omega))
  have e1 : Nat.mul v (C1 K W) = pv (W - 1) K (fun _ => v) := by
    show v * C1 K W = _
    rw [C1_eq, mul_comm, pv_mul]; simp
  rw [e1, C2_eq]
  show pv (W - 1) K (fun _ => v) &&& pv W K (fun _ => 1) = _
  apply Nat.eq_of_testBit_eq; intro j
  have hb : ∀ k < K, (v.testBit k).toNat < 2 ^ W := fun k _ => by
    have : (v.testBit k).toNat ≤ 1 := Bool.toNat_le _
    have : 2 ≤ 2 ^ W := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
    omega
  rw [Nat.testBit_land, testBit_pv W K _ hW (fun _ _ => Nat.one_lt_two_pow (by omega)),
    testBit_pv W K _ hW hb, testBit_one']
  by_cases h1 : j / W < K
  · by_cases h2 : j % W = 0
    · set k := j / W with hk
      have hj : j = k + (W - 1) * k := by
        have := Nat.mod_add_div j W
        rw [h2, ← hk] at this
        have hW1 : W = (W - 1) + 1 := by omega
        rw [hW1] at this
        rw [← this]; ring
      have hkK : k < K := h1
      have hKW' : K < W := by omega
      have hk1 : k < W - 1 := lt_of_lt_of_le hkK (Nat.le_sub_one_of_lt hKW')
      have hpos : 0 < W - 1 := Nat.lt_of_le_of_lt (Nat.zero_le k) hk1
      have hd : j / (W - 1) = k := by
        rw [hj, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hk1]; simp
      have hm : j % (W - 1) = k := by
        rw [hj, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk1]
      have hcases := Bool.eq_false_or_eq_true (v.testBit k)
      rw [testBit_pv (W - 1) K _ hpos (fun _ _ => hv'), hd, hm, h2]
      rcases hcases with h | h <;> simp [h, h1]
    · have : (v.testBit (j / W)).toNat.testBit (j % W) = false := by
        cases v.testBit (j / W) <;> simp [testBit_one', h2]
      simp [h1, h2, this]
  · simp [h1]

/-- The build step of `il`: `N' = N q + (Qr ∧ n (2^w - 1))`. -/
theorem build (w K q Qg : ℕ) (F b : ℕ → ℕ) (hw : 0 < w) (hb : ∀ k, b k ≤ 1) (hQ : Qg < 2 ^ w) :
    Nat.add (Nat.mul (pv w K F) q)
        (Nat.land (pv w K (fun _ => Qg)) (Nat.sub (Nat.shiftLeft (pv w K b) w) (pv w K b))) =
      pv w K (fun k => F k * q + b k * Qg) := by
  have h1 : Nat.sub (Nat.shiftLeft (pv w K b) w) (pv w K b) = pv w K (fun k => b k * (2 ^ w - 1)) := by
    show pv w K b <<< w - pv w K b = _
    rw [Nat.shiftLeft_eq, ← pv_mul, Nat.mul_sub_one]
  have hm : 0 < 2 ^ w := Nat.two_pow_pos w
  have h2 : pv w K (fun _ => Qg) &&& pv w K (fun k => b k * (2 ^ w - 1)) = pv w K (fun k => b k * Qg) := by
    rw [pv_land w K _ _ hw (fun _ _ => hQ)]
    · unfold pv
      apply Finset.sum_congr rfl; intro k _
      show (Qg &&& b k * (2 ^ w - 1)) * 2 ^ (w * k) = b k * Qg * 2 ^ (w * k)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hb k) with h | h <;> rw [h]
      · simp
      · rw [one_mul, one_mul, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hQ]
    · intro k _
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hb k) with h | h <;> rw [h] <;> omega
  show pv w K F * q + (pv w K (fun _ => Qg) &&& Nat.sub (Nat.shiftLeft (pv w K b) w) (pv w K b)) = _
  rw [h1, h2, pv_mul, pv_add]

/-- Field `k` of `N`. -/
def fd (w k N : ℕ) : ℕ := (N >>> (w * k)) &&& (2 ^ w - 1)

theorem fd_pv (w K k : ℕ) (F : ℕ → ℕ) (hw : 0 < w) (hF : ∀ k < K, F k < 2 ^ w) (hk : k < K) :
    fd w k (pv w K F) = F k := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [fd, Nat.testBit_land, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, testBit_pv w K F hw hF]
  by_cases hj : j < w
  · have hd : (w * k + j) / w = k := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt hj]; simp
    have hm : (w * k + j) % w = j := by rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
    simp [hd, hm, hk, hj]
  · have h0 : (F k).testBit j = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (hF k hk) (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [hj, h0]

theorem lift_cons (w mk C I : ℕ) (Is : List ℕ) (N : ℕ) :
    lift w mk C (I :: Is) N = Nat.add I (Nat.mul (Nat.land N mk) C) :: lift w mk C Is (Nat.shiftRight N w) := rfl

/-- `lift` adds `C` times field `k` of `N` to mask `k`. -/
theorem lift_map (w C : ℕ) : ∀ (K : ℕ) (G : ℕ → ℕ) (N : ℕ),
    lift w (pw w - 1) C ((List.range K).map G) N = (List.range K).map (fun k => G k + fd w k N * C)
  | 0, G, N => rfl
  | K + 1, G, N => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_cons, lift_cons, List.map_map, lift_map w C K,
      List.map_map]
    congr 1
    · show G 0 + (N &&& (pw w - 1)) * C = _
      rw [pw_eq, fd, Nat.mul_zero, Nat.shiftRight_zero]
    · apply List.map_congr_left; intro k _
      simp only [Function.comp, fd]
      rw [show Nat.shiftRight N w = N >>> w from rfl, ← Nat.shiftRight_add, Nat.mul_succ, Nat.add_comm (w * k)]

/-- Little-endian bits of `v` below `K`. -/
theorem bv_range (K : ℕ) : ∀ v : ℕ, L.bv ((List.range K).map v.testBit) = v % 2 ^ K := by
  induction K with
  | zero => intro v; simp [L.bv, Nat.mod_one]
  | succ K ih =>
    intro v
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, L.bv]
    have : (v.testBit ∘ Nat.succ) = (v / 2).testBit := by
      funext k; simp [Function.comp, Nat.testBit_div_two]
    rw [this, ih, pow_succ', Nat.mod_mul, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h]

end PK

-- ===== Batch =====

/-! # The group build and the CRT masks, for any packed value `vf` and modulus `qf` per element -/

namespace BT
open K PK

def bit (v k : ℕ) : ℕ := (v.testBit k).toNat

theorem bit_le (v k : ℕ) : bit v k ≤ 1 := Bool.toNat_le _

/-- A group `(N, Qg)` built from the elements `E`. -/
def GG (w nf : ℕ) (qf vf : ℕ → ℕ) (g : ℕ × ℕ) (E : List ℕ) : Prop :=
  g.2 = (E.map qf).prod ∧ ∃ F : ℕ → ℕ, g.1 = pv w nf F ∧ ∀ k < nf, F k ≤ E.length * g.2 ∧
    ∀ e ∈ E, F k ≡ bit (vf e) k * (g.2 / qf e) [MOD qf e]

theorem GG_nil (w nf : ℕ) (qf vf : ℕ → ℕ) : GG w nf qf vf (0, 1) [] :=
  ⟨rfl, fun _ => 0, by simp [pv], fun k _ => ⟨by simp, by simp⟩⟩

theorem dvd_prod_map {qf : ℕ → ℕ} {E : List ℕ} {e : ℕ} (he : e ∈ E) : qf e ∣ (E.map qf).prod :=
  List.dvd_prod (List.mem_map_of_mem he)

/-- One element added to a group. -/
theorem GG_step (w nf : ℕ) (qf vf : ℕ → ℕ) {N Qg p : ℕ} {E : List ℕ} (hw : 0 < w)
    (hq : 0 < qf p) (hQ : Qg < 2 ^ w) (hv : vf p < 2 ^ nf) (hnfw : nf + 1 ≤ w)
    (h : GG w nf qf vf (N, Qg) E) :
    GG w nf qf vf
      (Nat.add (Nat.mul N (qf p)) (Nat.land (pv w nf (fun _ => Qg))
        (Nat.sub (Nat.shiftLeft (Nat.land (Nat.mul (vf p) (C1 nf w)) (C2 nf w)) w)
          (Nat.land (Nat.mul (vf p) (C1 nf w)) (C2 nf w)))), Nat.mul Qg (qf p)) (p :: E) := by
  obtain ⟨hQg, F, hN, hF⟩ := h
  simp only at hQg hN hF
  rw [spread (vf p) nf w hv hnfw, hN, build w nf (qf p) Qg F (fun k => ((vf p).testBit k).toNat) hw
    (fun k => Bool.toNat_le _) hQ]
  refine ⟨?_, fun k => F k * qf p + bit (vf p) k * Qg, rfl, fun k hk => ⟨?_, ?_⟩⟩
  · show Qg * qf p = _
    rw [List.map_cons, List.prod_cons, hQg, mul_comm]
  · obtain ⟨h1, _⟩ := hF k hk
    show F k * qf p + bit (vf p) k * Qg ≤ (E.length + 1) * (Qg * qf p)
    have h2 : bit (vf p) k * Qg ≤ Qg * qf p := by
      calc bit (vf p) k * Qg ≤ 1 * Qg := Nat.mul_le_mul_right _ (bit_le _ _)
        _ = Qg * 1 := by ring
        _ ≤ Qg * qf p := Nat.mul_le_mul_left _ hq
    calc F k * qf p + bit (vf p) k * Qg ≤ E.length * Qg * qf p + Qg * qf p :=
          Nat.add_le_add (Nat.mul_le_mul_right _ h1) h2
      _ = (E.length + 1) * (Qg * qf p) := by ring
  · obtain ⟨_, h2⟩ := hF k hk
    intro e he
    show F k * qf p + bit (vf p) k * Qg ≡ bit (vf e) k * (Qg * qf p / qf e) [MOD qf e]
    rcases List.mem_cons.mp he with rfl | he
    · rw [Nat.mul_div_cancel _ hq]
      calc F k * qf e + bit (vf e) k * Qg ≡ 0 + bit (vf e) k * Qg [MOD qf e] :=
            Nat.ModEq.add_right _ (Nat.modEq_zero_iff_dvd.2 (dvd_mul_left _ _))
        _ = bit (vf e) k * Qg := zero_add _
    · have hd : qf e ∣ Qg := hQg ▸ dvd_prod_map he
      have e1 : Qg * qf p / qf e = Qg / qf e * qf p := by
        rw [mul_comm Qg, Nat.mul_div_assoc _ hd, mul_comm]
      rw [e1]
      calc F k * qf p + bit (vf p) k * Qg ≡ bit (vf e) k * (Qg / qf e) * qf p + 0 [MOD qf e] :=
            Nat.ModEq.add (Nat.ModEq.mul_right _ (h2 e he)) (Nat.modEq_zero_iff_dvd.2 (dvd_mul_of_dvd_right hd _))
        _ = bit (vf e) k * (Qg / qf e * qf p) := by ring

theorem prod_le (qf : ℕ → ℕ) (B : ℕ) : ∀ E : List ℕ, (∀ e ∈ E, qf e < 2 ^ B) →
    (E.map qf).prod ≤ 2 ^ (B * E.length)
  | [], _ => by simp
  | e :: E, h => by
    rw [List.map_cons, List.prod_cons, List.length_cons, Nat.mul_succ, Nat.add_comm, pow_add]
    exact Nat.mul_le_mul (h e (List.mem_cons_self ..)).le (prod_le qf B E (fun x hx => h x (List.mem_cons_of_mem _ hx)))

theorem prod_pos (qf : ℕ → ℕ) : ∀ E : List ℕ, (∀ e ∈ E, 0 < qf e) → 0 < (E.map qf).prod
  | [], _ => by simp
  | e :: E, h => by
    rw [List.map_cons, List.prod_cons]
    exact Nat.mul_pos (h e (List.mem_cons_self ..)) (prod_pos qf E (fun x hx => h x (List.mem_cons_of_mem _ hx)))

/-- The loop state: the current group `cur` (`c` elements, newest first) and the finished groups. -/
def Inv (w nf g : ℕ) (qf vf : ℕ → ℕ) (N Qg Qr c : ℕ) (G : List (ℕ × ℕ)) (ps : List ℕ) : Prop :=
  ∃ cur Es, ps = cur ++ Es.flatten ∧ cur.length = c ∧ c < g ∧ Qr = pv w nf (fun _ => Qg) ∧
    GG w nf qf vf (N, Qg) cur ∧ List.Forall₂ (GG w nf qf vf) G Es ∧ ∀ E ∈ Es, E.length ≤ g

theorem Inv_init (w nf g : ℕ) (qf vf : ℕ → ℕ) (hg : 0 < g) : Inv w nf g qf vf 0 1 (C2 nf w) 0 [] [] :=
  ⟨[], [], rfl, rfl, hg, by rw [C2_eq], GG_nil w nf qf vf, List.Forall₂.nil, by simp⟩

/-- Bounds for the elements: `0 < qf e < 2 ^ B`, `vf e < 2 ^ nf`. -/
def Bd (B nf : ℕ) (qf vf : ℕ → ℕ) (e : ℕ) : Prop := 0 < qf e ∧ qf e < 2 ^ B ∧ vf e < 2 ^ nf

theorem Inv_step (w nf g B : ℕ) (qf vf : ℕ → ℕ) {N Qg Qr c p : ℕ} {G : List (ℕ × ℕ)} {ps : List ℕ}
    (hw : 0 < w) (hBw : g * 2 ^ (B * g) < 2 ^ w) (hnfw : nf + 1 ≤ w)
    (hps : ∀ e ∈ ps, Bd B nf qf vf e) (hp : Bd B nf qf vf p) (hI : Inv w nf g qf vf N Qg Qr c G ps) :
    (c + 1 = g → Inv w nf g qf vf 0 1 (C2 nf w) 0
      ((Nat.add (Nat.mul N (qf p)) (Nat.land Qr
        (Nat.sub (Nat.shiftLeft (Nat.land (Nat.mul (vf p) (C1 nf w)) (C2 nf w)) w)
          (Nat.land (Nat.mul (vf p) (C1 nf w)) (C2 nf w)))), Nat.mul Qg (qf p)) :: G) (p :: ps)) ∧
    (c + 1 ≠ g → Inv w nf g qf vf
      (Nat.add (Nat.mul N (qf p)) (Nat.land Qr
        (Nat.sub (Nat.shiftLeft (Nat.land (Nat.mul (vf p) (C1 nf w)) (C2 nf w)) w)
          (Nat.land (Nat.mul (vf p) (C1 nf w)) (C2 nf w))))) (Nat.mul Qg (qf p)) (Nat.mul Qr (qf p))
      (c + 1) G (p :: ps)) := by
  obtain ⟨cur, Es, hps', hlen, hcg, hQr, hGG, hF2, hEs⟩ := hI
  obtain ⟨hq0, hqB, hv⟩ := hp
  have hcur : ∀ e ∈ cur, qf e < 2 ^ B := fun e he => (hps e (by rw [hps']; exact List.mem_append_left _ he)).2.1
  have hQ : Qg < 2 ^ w := by
    have hQg : Qg = (cur.map qf).prod := hGG.1
    have h1 : Qg ≤ 2 ^ (B * c) := by rw [hQg, ← hlen]; exact prod_le qf B cur hcur
    have h2 : 2 ^ (B * c) ≤ 2 ^ (B * g) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hcg.le)
    have h3 : 2 ^ (B * g) ≤ g * 2 ^ (B * g) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hstep := GG_step w nf qf vf hw hq0 hQ hv hnfw hGG
  rw [← hQr] at hstep
  refine ⟨fun hc => ⟨[], (p :: cur) :: Es, ?_, rfl, by omega, by rw [C2_eq], GG_nil w nf qf vf,
    List.Forall₂.cons hstep hF2, ?_⟩, fun hc => ⟨p :: cur, Es, ?_, by simp [hlen], by omega, ?_, hstep,
    hF2, hEs⟩⟩
  · simp [hps']
  · intro E hE
    rcases List.mem_cons.mp hE with rfl | hE
    · simp [hlen, hc]
    · exact hEs E hE
  · simp [hps']
  · show Qr * qf p = _
    rw [hQr, pv_mul]; rfl

/-- The groups at the end of the loop (the current group closed if not empty). -/
theorem Inv_fin (w nf g : ℕ) (qf vf : ℕ → ℕ) {N Qg Qr c : ℕ} {G : List (ℕ × ℕ)} {ps : List ℕ}
    (hI : Inv w nf g qf vf N Qg Qr c G ps) :
    ∃ Es, ps = Es.flatten ∧ List.Forall₂ (GG w nf qf vf)
      (@Bool.rec (fun _ => List (ℕ × ℕ)) ((N, Qg) :: G) G (Nat.beq c 0)) Es ∧ ∀ E ∈ Es, E.length ≤ g := by
  obtain ⟨cur, Es, hps', hlen, hcg, _, hGG, hF2, hEs⟩ := hI
  cases hc : Nat.beq c 0
  · refine ⟨cur :: Es, by simp [hps'], List.Forall₂.cons hGG hF2, ?_⟩
    intro E hE
    rcases List.mem_cons.mp hE with rfl | hE
    · omega
    · exact hEs E hE
  · have : c = 0 := Nat.eq_of_beq_eq_true hc
    subst this
    have : cur = [] := List.eq_nil_of_length_eq_zero hlen
    subst this
    exact ⟨Es, by simp [hps'], hF2, hEs⟩

/-! ### The CRT masks -/

def prodG (G : List (ℕ × ℕ)) : ℕ := (G.map Prod.snd).prod

theorem prodG_cons (g : ℕ × ℕ) (G : List (ℕ × ℕ)) : prodG (g :: G) = g.2 * prodG G := by
  simp [prodG]

theorem prodG_eq : ∀ G : List (ℕ × ℕ), @List.rec (ℕ × ℕ) (fun _ => ℕ) 1 (fun g _ ih => Nat.mul g.2 ih) G = prodG G
  | [] => rfl
  | g :: G => by
    show Nat.mul g.2 (@List.rec (ℕ × ℕ) (fun _ => ℕ) 1 (fun g _ ih => Nat.mul g.2 ih) G) = _
    rw [prodG_eq G, prodG_cons]; rfl

/-- Mask `k`: `∑ fd_k(N_g) * (Q / Q_g)` over the groups. -/
def sG (w k Q : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | g :: G => sG w k Q G + fd w k g.1 * (Q / g.2)

theorem I0_eq (nf : ℕ) : @Nat.rec (fun _ => List ℕ) [] (fun _ ih => 0 :: ih) nf = (List.range nf).map (fun _ => 0) := by
  rw [List.map_const', List.length_range]
  induction nf with
  | zero => rfl
  | succ n ih => show 0 :: @Nat.rec (fun _ => List ℕ) [] (fun _ ih => 0 :: ih) n = _; rw [ih]; rfl

theorem I_eq (w nf Q : ℕ) : ∀ G : List (ℕ × ℕ),
    @List.rec (ℕ × ℕ) (fun _ => List ℕ) (@Nat.rec (fun _ => List ℕ) [] (fun _ ih => 0 :: ih) nf)
      (fun g _ ih => lift w (Nat.sub (pw w) 1) (Nat.div Q g.2) ih g.1) G = (List.range nf).map (fun k => sG w k Q G)
  | [] => by rw [I0_eq]; rfl
  | g :: G => by
    show lift w (pw w - 1) (Q / g.2) (@List.rec (ℕ × ℕ) (fun _ => List ℕ) (@Nat.rec (fun _ => List ℕ) [] (fun _ ih => 0 :: ih) nf)
      (fun g _ ih => lift w (Nat.sub (pw w) 1) (Nat.div Q g.2) ih g.1) G) g.1 = _
    rw [I_eq w nf Q G, lift_map]; rfl

theorem sG_zero (w k : ℕ) {d : ℕ} : ∀ G : List (ℕ × ℕ), (∀ g ∈ G, 0 < g.2) → ∀ M, d ∣ M → d ∣ sG w k (M * prodG G) G
  | [], _, M, _ => by simp [sG]
  | g :: G, hG, M, hd => by
    have hpos := hG g (List.mem_cons_self ..)
    rw [prodG_cons, show M * (g.2 * prodG G) = M * g.2 * prodG G by ring, sG]
    refine dvd_add (sG_zero w k G (fun x hx => hG x (List.mem_cons_of_mem _ hx)) _ (dvd_mul_of_dvd_left hd _)) ?_
    rw [Nat.mul_right_comm, Nat.mul_div_cancel _ hpos]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _

theorem dvd_prodG (w nf : ℕ) (qf vf : ℕ → ℕ) : ∀ (G : List (ℕ × ℕ)) (Es : List (List ℕ)),
    List.Forall₂ (GG w nf qf vf) G Es → ∀ e ∈ Es.flatten, qf e ∣ prodG G
  | [], [], _, e, he => by simp at he
  | g :: G, E :: Es, List.Forall₂.cons h1 h2, e, he => by
    rw [prodG_cons]
    rw [List.flatten_cons, List.mem_append] at he
    rcases he with he | he
    · exact dvd_mul_of_dvd_left (h1.1 ▸ dvd_prod_map he) _
    · exact dvd_mul_of_dvd_right (dvd_prodG w nf qf vf G Es h2 e he) _

theorem GG_pos (w nf B : ℕ) (qf vf : ℕ → ℕ) {g : ℕ × ℕ} {E : List ℕ} (h : GG w nf qf vf g E)
    (hb : ∀ e ∈ E, Bd B nf qf vf e) : 0 < g.2 := by
  rw [h.1]; exact prod_pos qf E (fun e he => (hb e he).1)

theorem pos_of_F2 (w nf B : ℕ) (qf vf : ℕ → ℕ) : ∀ (G : List (ℕ × ℕ)) (Es : List (List ℕ)),
    List.Forall₂ (GG w nf qf vf) G Es → (∀ e ∈ Es.flatten, Bd B nf qf vf e) → ∀ g ∈ G, 0 < g.2
  | [], [], _, _, g, hg => by simp at hg
  | g :: G, E :: Es, List.Forall₂.cons h1 h2, hb, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact GG_pos w nf B qf vf h1 (fun e he => hb e (by simp [he]))
    · exact pos_of_F2 w nf B qf vf G Es h2 (fun e he => hb e (by simp only [List.flatten_cons]; exact List.mem_append_right _ he)) x hx

/-- Each field of a finished group fits in `w` bits. -/
theorem GG_fd (w nf gz B : ℕ) (qf vf : ℕ → ℕ) (hw : 0 < w) (hBw : gz * 2 ^ (B * gz) < 2 ^ w) {g : ℕ × ℕ}
    {E : List ℕ} (h : GG w nf qf vf g E) (hE : E.length ≤ gz) (hb : ∀ e ∈ E, Bd B nf qf vf e) :
    ∃ F : ℕ → ℕ, (∀ k < nf, fd w k g.1 = F k) ∧ ∀ k < nf, ∀ e ∈ E, F k ≡ bit (vf e) k * (g.2 / qf e) [MOD qf e] := by
  obtain ⟨hQ, F, hN, hF⟩ := h
  have hQg : g.2 ≤ 2 ^ (B * gz) := by
    rw [hQ]
    exact le_trans (prod_le qf B E (fun e he => (hb e he).2.1)) (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hE))
  have hfit : ∀ k < nf, F k < 2 ^ w := fun k hk =>
    lt_of_le_of_lt (le_trans (hF k hk).1 (Nat.mul_le_mul hE hQg)) hBw
  exact ⟨F, fun k hk => by rw [hN]; exact fd_pv w nf k F hw hfit hk, fun k hk => (hF k hk).2⟩

/-- The CRT property of the masks: mask `k` is `bit_k (vf e) * (Q / qf e)` modulo `qf e`. -/
theorem crt (w nf gz B : ℕ) (qf vf : ℕ → ℕ) (hw : 0 < w) (hBw : gz * 2 ^ (B * gz) < 2 ^ w) :
    ∀ (G : List (ℕ × ℕ)) (Es : List (List ℕ)), List.Forall₂ (GG w nf qf vf) G Es → (∀ E ∈ Es, E.length ≤ gz) →
      (∀ e ∈ Es.flatten, Bd B nf qf vf e) →
      ∀ M, ∀ e ∈ Es.flatten, ∀ k < nf, sG w k (M * prodG G) G ≡ bit (vf e) k * (M * prodG G / qf e) [MOD qf e]
  | [], [], _, _, _, M, e, he, k, hk => by simp at he
  | g :: G, E :: Es, List.Forall₂.cons h1 h2, hl, hb, M, e, he, k, hk => by
    have hbE : ∀ x ∈ E, Bd B nf qf vf x := fun x hx => hb x (by simp [hx])
    have hbEs : ∀ x ∈ Es.flatten, Bd B nf qf vf x := fun x hx => hb x (by simp only [List.flatten_cons]; exact List.mem_append_right _ hx)
    have hpos : 0 < g.2 := GG_pos w nf B qf vf h1 hbE
    have hposG := pos_of_F2 w nf B qf vf G Es h2 hbEs
    obtain ⟨F, hfd, hF⟩ := GG_fd w nf gz B qf vf hw hBw h1 (hl E (List.mem_cons_self ..)) hbE
    rw [prodG_cons, show M * (g.2 * prodG G) = M * g.2 * prodG G by ring, sG,
      show M * g.2 * prodG G / g.2 = M * prodG G by rw [Nat.mul_right_comm, Nat.mul_div_cancel _ hpos], hfd k hk]
    rw [List.flatten_cons, List.mem_append] at he
    rcases he with he | he
    · have hd : qf e ∣ g.2 := h1.1 ▸ dvd_prod_map he
      obtain ⟨t, ht⟩ := hd
      have hq0 : 0 < qf e := (hbE e he).1
      have e1 : g.2 / qf e = t := by rw [ht, Nat.mul_div_cancel_left _ hq0]
      have e2 : M * g.2 * prodG G / qf e = t * (M * prodG G) := by
        rw [ht, show M * (qf e * t) * prodG G = qf e * (t * (M * prodG G)) by ring, Nat.mul_div_cancel_left _ hq0]
      rw [e2]
      have z := sG_zero w k G hposG (M * g.2) (show qf e ∣ M * g.2 from dvd_mul_of_dvd_right ⟨t, ht⟩ _)
      have hFk := hF k hk e he
      rw [e1] at hFk
      calc sG w k (M * g.2 * prodG G) G + F k * (M * prodG G) ≡ 0 + bit (vf e) k * t * (M * prodG G) [MOD qf e] :=
            Nat.ModEq.add (Nat.modEq_zero_iff_dvd.2 z) (Nat.ModEq.mul_right _ hFk)
        _ = bit (vf e) k * (t * (M * prodG G)) := by ring
    · have ih := crt w nf gz B qf vf hw hBw G Es h2 (fun E' hE' => hl E' (List.mem_cons_of_mem _ hE')) hbEs (M * g.2) e
        he k hk
      have hdv : qf e ∣ prodG G := dvd_prodG w nf qf vf G Es h2 e he
      calc sG w k (M * g.2 * prodG G) G + F k * (M * prodG G) ≡ bit (vf e) k * (M * g.2 * prodG G / qf e) + 0 [MOD qf e] :=
            Nat.ModEq.add ih (Nat.modEq_zero_iff_dvd.2 (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hdv _) _))
        _ = _ := by ring

end BT

-- ===== Loop =====

/-! # The lowest-set-bit loop `il` -/

namespace LP
open K PK

theorem lowbit (x j : ℕ) (hj : x.testBit j = true) (hlow : ∀ i < j, x.testBit i = false) :
    (∀ i, (Nat.land x (Nat.sub x 1)).testBit i = (x.testBit i && decide (i ≠ j))) ∧
      Nat.xor x (Nat.land x (Nat.sub x 1)) = 2 ^ j := by
  have h1 : x % 2 ^ (j + 1) = 2 ^ j := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
    by_cases hi : i < j
    · rw [hlow i hi]; simp [show j ≠ i by omega]
    · by_cases hij : i = j
      · subst hij; simp [hj]
      · have : ¬ i < j + 1 := by omega
        simp [this, Ne.symm hij]
  set h := x / 2 ^ (j + 1) with hh
  have hx : x = 2 ^ (j + 1) * h + 2 ^ j := by
    have := Nat.div_add_mod x (2 ^ (j + 1))
    rw [h1] at this
    exact this.symm
  have hp : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hlt1 : 2 ^ j < 2 ^ (j + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hx1 : x - 1 = 2 ^ (j + 1) * h + (2 ^ j - 1) := by omega
  have hlt2 : 2 ^ j - 1 < 2 ^ (j + 1) := by omega
  have tx : ∀ i, x.testBit i = if i < j + 1 then (2 ^ j).testBit i else h.testBit (i - (j + 1)) := by
    intro i; rw [hx, Nat.testBit_two_pow_mul_add _ hlt1]
  have tx1 : ∀ i, (x - 1).testBit i = if i < j + 1 then (2 ^ j - 1).testBit i else h.testBit (i - (j + 1)) := by
    intro i; rw [hx1, Nat.testBit_two_pow_mul_add _ hlt2]
  have ty : ∀ i, (Nat.land x (Nat.sub x 1)).testBit i = (x.testBit i && decide (i ≠ j)) := by
    intro i
    show (x &&& (x - 1)).testBit i = _
    rw [Nat.testBit_land, tx1 i]
    by_cases hi : i < j + 1
    · rw [if_pos hi, Nat.testBit_two_pow_sub_one]
      by_cases hij : i = j
      · subst hij; simp
      · have : i < j := by omega
        simp [this, hlow i this]
    · rw [if_neg hi, tx i, if_neg hi]
      simp [show i ≠ j by omega]
  refine ⟨ty, ?_⟩
  apply Nat.eq_of_testBit_eq; intro i
  show (x ^^^ Nat.land x (Nat.sub x 1)).testBit i = _
  rw [Nat.testBit_xor, ty i, Nat.testBit_two_pow]
  by_cases hij : i = j
  · subst hij; simp [hj]
  · simp [hij, Ne.symm hij]

def qq (p : ℕ) : ℕ := Nat.sub (Nat.mul p p) 2
def yA (x : ℕ) : ℕ := Nat.land x (Nat.sub x 1)
def nA (L OB EB base c1 c2 p : ℕ) : ℕ := Nat.land (Nat.mul (pk L OB EB base p) c1) c2
def NA (L OB EB base w c1 c2 N Qr p : ℕ) : ℕ :=
  Nat.add (Nat.mul N (qq p)) (Nat.land Qr (Nat.sub (Nat.shiftLeft (nA L OB EB base c1 c2 p) w) (nA L OB EB base c1 c2 p)))
def pA (P T b x : ℕ) : ℕ := Nat.add b (Nat.land (Nat.shiftRight T (Nat.mul 11 (Nat.mod (Nat.xor x (yA x)) P))) 2047)

theorem il_zero {R : Type} (P T L OB EB LP LQ w c1 c2 g base b : ℕ)
    (K : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → List ℕ → R) (x N Qg Qr c : ℕ) (G : List (ℕ × ℕ)) (ps : List ℕ) :
    il P T L OB EB LP LQ w c1 c2 g base b K 0 x N Qg Qr c G ps = K N Qg Qr c G ps := rfl

theorem il_succ {R : Type} (P T L OB EB LP LQ w c1 c2 g base b : ℕ)
    (K : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → List ℕ → R) (fuel x N Qg Qr c : ℕ) (G : List (ℕ × ℕ)) (ps : List ℕ) :
    il P T L OB EB LP LQ w c1 c2 g base b K (fuel + 1) x N Qg Qr c G ps =
      @Bool.rec (fun _ => R)
        (@Bool.rec (fun _ => R) (il P T L OB EB LP LQ w c1 c2 g base b K fuel (yA x) N Qg Qr c G ps)
          (@Bool.rec (fun _ => R)
            (il P T L OB EB LP LQ w c1 c2 g base b K fuel (yA x) (NA L OB EB base w c1 c2 N Qr (pA P T b x))
              (Nat.mul Qg (qq (pA P T b x))) (Nat.mul Qr (qq (pA P T b x))) (Nat.add c 1) G (pA P T b x :: ps))
            (il P T L OB EB LP LQ w c1 c2 g base b K fuel (yA x) 0 1 c2 0
              ((NA L OB EB base w c1 c2 N Qr (pA P T b x), Nat.mul Qg (qq (pA P T b x))) :: G) (pA P T b x :: ps))
            (Nat.beq (Nat.add c 1) g))
          (tst LP LQ (pA P T b x)))
        (K N Qg Qr c G ps) (Nat.beq x 0) := rfl

/-- The loop visits the set bits of `x` from the lowest, as `b + j`. -/
theorem il_inv {R : Type} (P T L OB EB LP LQ w c1 c2 g base b : ℕ)
    (K : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → List ℕ → R) (Φ : R → Prop)
    (Pre : ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → List ℕ → Prop)
    (hT : ∀ j < 2048, Nat.land (Nat.shiftRight T (Nat.mul 11 (Nat.mod (2 ^ j) P))) 2047 = j)
    (hK : ∀ N Qg Qr c G ps, Pre 0 N Qg Qr c G ps → Φ (K N Qg Qr c G ps))
    (hS : ∀ x j N Qg Qr c G ps, Pre x N Qg Qr c G ps → x.testBit j = true → (∀ i < j, x.testBit i = false) →
      j < 2048 →
      (tst LP LQ (b + j) = false → Pre (yA x) N Qg Qr c G ps) ∧
      (tst LP LQ (b + j) = true → c + 1 = g → Pre (yA x) 0 1 c2 0
        ((NA L OB EB base w c1 c2 N Qr (b + j), Nat.mul Qg (qq (b + j))) :: G) ((b + j) :: ps)) ∧
      (tst LP LQ (b + j) = true → c + 1 ≠ g → Pre (yA x) (NA L OB EB base w c1 c2 N Qr (b + j))
        (Nat.mul Qg (qq (b + j))) (Nat.mul Qr (qq (b + j))) (c + 1) G ((b + j) :: ps))) :
    ∀ fuel x t N Qg Qr c G ps, x < 2 ^ 2048 → x % 2 ^ t = 0 → 2049 ≤ fuel + t → Pre x N Qg Qr c G ps →
      Φ (il P T L OB EB LP LQ w c1 c2 g base b K fuel x N Qg Qr c G ps) := by
  intro fuel
  induction fuel with
  | zero =>
    intro x t N Qg Qr c G ps hx ht hf hpre
    have : x = 0 := by
      have h2 : 2 ^ 2048 ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.mod_eq_of_lt (by omega)] at ht; exact ht
    subst this
    rw [il_zero]; exact hK _ _ _ _ _ _ hpre
  | succ fuel ih =>
    intro x t N Qg Qr c G ps hx ht hf hpre
    rw [il_succ]
    rcases Nat.eq_zero_or_pos x with h0 | hpos
    · subst h0; exact hK _ _ _ _ _ _ hpre
    · have hb : Nat.beq x 0 = false := by
        cases h : Nat.beq x 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h) (by omega)
      rw [hb]
      dsimp only
      classical
      have hex : ∃ i, x.testBit i = true := Nat.exists_testBit_of_ne_zero (by omega)
      set j := Nat.find hex with hjdef
      have hj : x.testBit j = true := Nat.find_spec hex
      have hlow : ∀ i < j, x.testBit i = false := fun i hi => by
        have := Nat.find_min hex hi
        simpa using this
      have hj2 : j < 2048 := by
        have := Nat.ge_two_pow_of_testBit hj
        exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 (lt_of_le_of_lt this hx)
      have htj : t ≤ j := by
        by_contra hc
        have : (x % 2 ^ t).testBit j = true := by
          rw [Nat.testBit_mod_two_pow]; simp [hj]; omega
        rw [ht] at this; simp at this
      obtain ⟨ty, hxor⟩ := lowbit x j hj hlow
      have hp : pA P T b x = b + j := by
        show Nat.add b (Nat.land (Nat.shiftRight T (Nat.mul 11 (Nat.mod (Nat.xor x (Nat.land x (Nat.sub x 1))) P))) 2047) = _
        rw [hxor, hT j hj2]; rfl
      have hy : yA x < 2 ^ 2048 := lt_of_le_of_lt (Nat.and_le_left) hx
      have hym : yA x % 2 ^ (j + 1) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_mod_two_pow, yA, ty i, Nat.zero_testBit]
        by_cases hi : i < j + 1
        · by_cases hij : i = j
          · subst hij; simp
          · rw [hlow i (by omega)]; simp
        · simp [hi]
      have hf' : 2049 ≤ fuel + (j + 1) := by omega
      obtain ⟨s1, s2, s3⟩ := hS x j N Qg Qr c G ps hpre hj hlow hj2
      rw [hp]
      cases htst : tst LP LQ (b + j)
      · exact ih (yA x) (j + 1) N Qg Qr c G ps hy hym hf' (s1 htst)
      · dsimp only
        cases hc : Nat.beq (Nat.add c 1) g
        · have hne : c + 1 ≠ g := by
            intro h
            have : Nat.beq (Nat.add c 1) g = true := by rw [← h]; exact Nat.beq_refl _
            rw [this] at hc; exact absurd hc (by decide)
          exact ih _ (j + 1) _ _ _ _ _ _ hy hym hf' (s3 htst hne)
        · have heq : c + 1 = g := Nat.eq_of_beq_eq_true hc
          exact ih _ (j + 1) _ _ _ _ _ _ hy hym hf' (s2 htst heq)

theorem ol_zero (P T L RB OB EB LP LQ w c1 c2 g nf nb base X : ℕ) (acc : ℕ × List (ℕ × ℕ)) (s N Qg Qr c : ℕ)
    (G : List (ℕ × ℕ)) (ps : List ℕ) :
    ol P T L RB OB EB LP LQ w c1 c2 g nf nb base X acc 0 s N Qg Qr c G ps =
      kA L RB OB EB w nf nb base (@Bool.rec (fun _ => List (ℕ × ℕ)) ((N, Qg) :: G) G (Nat.beq c 0)) ps acc := rfl

theorem ol_succ (P T L RB OB EB LP LQ w c1 c2 g nf nb base X : ℕ) (acc : ℕ × List (ℕ × ℕ)) (fuel s N Qg Qr c : ℕ)
    (G : List (ℕ × ℕ)) (ps : List ℕ) :
    ol P T L RB OB EB LP LQ w c1 c2 g nf nb base X acc (fuel + 1) s N Qg Qr c G ps =
      il P T L OB EB LP LQ w c1 c2 g base (Nat.add base (Nat.mul 2048 s))
        (fun N Qg Qr c G ps => ol P T L RB OB EB LP LQ w c1 c2 g nf nb base X acc fuel (Nat.add s 1) N Qg Qr c G ps) 2049
        (Nat.land (Nat.shiftRight X (Nat.mul 2048 s)) (Nat.sub (pw 2048) 1)) N Qg Qr c G ps := rfl

/-- The window state after `s` sub-windows. -/
def St (w nf g LP LQ base X s : ℕ) (qf vf : ℕ → ℕ) (N Qg Qr c : ℕ) (G : List (ℕ × ℕ)) (ps : List ℕ) : Prop :=
  BT.Inv w nf g qf vf N Qg Qr c G ps ∧ ps.Nodup ∧
    ∀ p, p ∈ ps ↔ (base ≤ p ∧ p < base + 2048 * s ∧ X.testBit (p - base) = true ∧ tst LP LQ p = true)

theorem testBit_xs (X s i : ℕ) :
    (Nat.land (Nat.shiftRight X (Nat.mul 2048 s)) (Nat.sub (pw 2048) 1)).testBit i =
      (decide (i < 2048) && X.testBit (2048 * s + i)) := by
  show ((X >>> (2048 * s)) &&& (pw 2048 - 1)).testBit i = _
  rw [Nat.testBit_land, Nat.testBit_shiftRight, pw_eq, Nat.testBit_two_pow_sub_one, Bool.and_comm]

theorem ar1 {p b base s : ℕ} (hb : b = base + 2048 * s) (h : p < b + 2048) : p < base + 2048 * (s + 1) := by
  calc p < b + 2048 := h
    _ = base + 2048 * (s + 1) := by rw [hb]; ring
theorem ar2 {p b base s : ℕ} (hb : b = base + 2048 * s) (h : p < b) : p < base + 2048 * (s + 1) := by
  calc p < b := h
    _ ≤ b + 2048 := Nat.le_add_right _ _
    _ = base + 2048 * (s + 1) := by rw [hb]; ring
theorem ar3 {p b base s : ℕ} (hb : b = base + 2048 * s) (h : p < base + 2048 * (s + 1)) : p < b + 2048 := by
  calc p < base + 2048 * (s + 1) := h
    _ = b + 2048 := by rw [hb]; ring
theorem ar4 {p b base s : ℕ} (hb : b = base + 2048 * s) (h : b ≤ p) : base ≤ p := by
  subst hb; omega

/-- The outer loop: after all sub-windows, `kA` sees the whole window. -/
theorem ol_inv (P T L RB OB EB LP LQ w g nf nb base X B : ℕ) (acc : ℕ × List (ℕ × ℕ)) (S : ℕ)
    (Φ : ℕ × List (ℕ × ℕ) → Prop)
    (hT : ∀ j < 2048, Nat.land (Nat.shiftRight T (Nat.mul 11 (Nat.mod (2 ^ j) P))) 2047 = j)
    (hw : 0 < w) (hBw : g * 2 ^ (B * g) < 2 ^ w) (hnfw : nf + 1 ≤ w)
    (hBd : ∀ p, base ≤ p → p < base + 2048 * S → BT.Bd B nf qq (pk L OB EB base) p)
    (hfin : ∀ N Qg Qr c G ps, St w nf g LP LQ base X S qq (pk L OB EB base) N Qg Qr c G ps →
      Φ (kA L RB OB EB w nf nb base (@Bool.rec (fun _ => List (ℕ × ℕ)) ((N, Qg) :: G) G (Nat.beq c 0)) ps acc)) :
    ∀ fuel s N Qg Qr c G ps, s + fuel = S → St w nf g LP LQ base X s qq (pk L OB EB base) N Qg Qr c G ps →
      Φ (ol P T L RB OB EB LP LQ w (C1 nf w) (C2 nf w) g nf nb base X acc fuel s N Qg Qr c G ps) := by
  intro fuel
  induction fuel with
  | zero =>
    intro s N Qg Qr c G ps hs hst
    rw [ol_zero]; simp only [Nat.add_zero] at hs; subst hs; exact hfin _ _ _ _ _ _ hst
  | succ fuel ih =>
    intro s N Qg Qr c G ps hs hst
    rw [ol_succ]
    set b := base + 2048 * s with hb
    clear_value b
    set xs := Nat.land (Nat.shiftRight X (Nat.mul 2048 s)) (Nat.sub (pw 2048) 1) with hxs
    have hxlt : xs < 2 ^ 2048 := by
      rw [hxs]; show (X >>> (2048 * s)) &&& (pw 2048 - 1) < 2 ^ 2048
      rw [pw_eq]; exact Nat.and_lt_two_pow _ (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)
    have hxsT : ∀ i, xs.testBit i = (decide (i < 2048) && X.testBit (2048 * s + i)) := fun i => by
      rw [hxs, testBit_xs]
    clear_value xs
    clear hxs
    -- the loop invariant inside sub-window `s`
    let Pre : ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → List ℕ → Prop := fun x N Qg Qr c G ps =>
      BT.Inv w nf g qq (pk L OB EB base) N Qg Qr c G ps ∧ ps.Nodup ∧ (∀ i, x.testBit i = true → xs.testBit i = true) ∧
        ∀ p, p ∈ ps ↔ ((base ≤ p ∧ p < b ∧ X.testBit (p - base) = true ∧ tst LP LQ p = true) ∨
          (b ≤ p ∧ p < b + 2048 ∧ X.testBit (p - base) = true ∧ x.testBit (p - b) = false ∧ tst LP LQ p = true))
    have hxsb : ∀ p, b ≤ p → p < b + 2048 → xs.testBit (p - b) = X.testBit (p - base) := by
      intro p h1 h2
      rw [hxsT]
      have : 2048 * s + (p - b) = p - base := by omega
      rw [this]; simp [show p - b < 2048 by omega]
    refine il_inv P T L OB EB LP LQ w (C1 nf w) (C2 nf w) g base (Nat.add base (Nat.mul 2048 s)) _ Φ Pre hT
      ?_ ?_ 2049 xs 0 N Qg Qr c G ps hxlt (Nat.mod_one _) (by omega) ?_
    · -- end of the sub-window
      clear hxlt
      intro N Qg Qr c G ps ⟨hI, hnd, _, hmem⟩
      apply ih (Nat.add s 1) N Qg Qr c G ps (by show s + 1 + fuel = S; omega)
      refine ⟨hI, hnd, fun p => ?_⟩
      rw [hmem p]
      show _ ↔ (base ≤ p ∧ p < base + 2048 * (s + 1) ∧ _ ∧ _)
      constructor
      · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, _, h4⟩)
        · exact ⟨h1, ar2 hb h2, h3, h4⟩
        · exact ⟨ar4 hb h1, ar1 hb h2, h3, h4⟩
      · rintro ⟨h1, h2, h3, h4⟩
        by_cases hp : p < b
        · exact Or.inl ⟨h1, hp, h3, h4⟩
        · exact Or.inr ⟨Nat.le_of_not_lt hp, ar3 hb h2, h3, Nat.zero_testBit _, h4⟩
    · -- one set bit
      clear hxlt
      intro x j N Qg Qr c G ps ⟨hI, hnd, hsub, hmem⟩ hj hlow hj2
      have hb' : Nat.add base (Nat.mul 2048 s) = b := by rw [hb]; rfl
      rw [hb']
      obtain ⟨ty, _⟩ := lowbit x j hj hlow
      have hXj : X.testBit (b + j - base) = true := by
        have := hsub j hj
        rw [← hxsb (b + j) (by omega) (by omega), show b + j - b = j by omega]; exact this
      have hpn : b + j ∉ ps := by
        rw [hmem]
        rintro (⟨_, h, _⟩ | ⟨_, _, _, h, _⟩)
        · omega
        · rw [show b + j - b = j by omega, hj] at h; exact absurd h (by decide)
      have hmem' : ∀ p, p ≠ b + j → ((b ≤ p ∧ p < b + 2048 ∧ X.testBit (p - base) = true ∧
          (yA x).testBit (p - b) = false ∧ tst LP LQ p = true) ↔
          (b ≤ p ∧ p < b + 2048 ∧ X.testBit (p - base) = true ∧ x.testBit (p - b) = false ∧ tst LP LQ p = true)) := by
        intro p hp
        constructor
        · rintro ⟨h1, h2, h3, h4, h5⟩
          refine ⟨h1, h2, h3, ?_, h5⟩
          have hne : p - b ≠ j := by omega
          rw [yA, ty] at h4; simpa [hne] using h4
        · rintro ⟨h1, h2, h3, h4, h5⟩
          refine ⟨h1, h2, h3, ?_, h5⟩
          rw [yA, ty, h4]; rfl
      have hysub : ∀ i, (yA x).testBit i = true → xs.testBit i = true := by
        intro i hi; rw [yA, ty] at hi; simp at hi; exact hsub i hi.1
      have hpsBd : ∀ e ∈ ps, BT.Bd B nf qq (pk L OB EB base) e := by
        intro e he
        rcases (hmem e).1 he with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> exact hBd e (by omega) (by omega)
      have hpBd : BT.Bd B nf qq (pk L OB EB base) (b + j) := hBd _ (by omega) (by omega)
      have hstep := BT.Inv_step w nf g B qq (pk L OB EB base) hw hBw hnfw hpsBd hpBd hI
      refine ⟨fun ht => ⟨hI, hnd, hysub, fun p => ?_⟩, fun ht hc => ⟨hstep.1 hc, List.nodup_cons.2 ⟨hpn, hnd⟩, hysub, fun p => ?_⟩,
        fun ht hc => ⟨hstep.2 hc, List.nodup_cons.2 ⟨hpn, hnd⟩, hysub, fun p => ?_⟩⟩
      · rw [hmem p]
        by_cases hp : p = b + j
        · subst hp; simp [ht]
        · rw [hmem' p hp]
      · rw [List.mem_cons, hmem p]
        by_cases hp : p = b + j
        · subst hp
          simp only [true_or, true_iff]
          refine Or.inr ⟨by omega, by omega, hXj, ?_, ht⟩
          rw [yA, ty, show b + j - b = j by omega]; simp
        · rw [hmem' p hp]; simp [hp]
      · rw [List.mem_cons, hmem p]
        by_cases hp : p = b + j
        · subst hp
          simp only [true_or, true_iff]
          refine Or.inr ⟨by omega, by omega, hXj, ?_, ht⟩
          rw [yA, ty, show b + j - b = j by omega]; simp
        · rw [hmem' p hp]; simp [hp]
    · clear hxlt
      refine ⟨hst.1, hst.2.1, fun i h => h, fun p => ?_⟩
      rw [hst.2.2 p]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩; exact Or.inl ⟨h1, hb ▸ h2, h3, h4⟩
      · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, _⟩)
        · exact ⟨h1, hb ▸ h2, h3, h4⟩
        · rw [hxsb p h1 h2, h3] at h4; exact absurd h4 (by decide)

end LP

-- ===== PkL =====

/-! # Bit layout of the packed data `pk` and `pkB`, and the base choice `sel` -/

namespace PL
open K PK

theorem fld_eq (v b : ℕ) : fld v b = v % 2 ^ b := by
  show v &&& (pw b - 1) = _; rw [pw_eq, Nat.and_two_pow_sub_one_eq_mod]

theorem fld_lt (v b : ℕ) : fld v b < 2 ^ b := by rw [fld_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem testBit_fld (v b k : ℕ) : (fld v b).testBit k = (decide (k < b) && v.testBit k) := by
  rw [fld_eq, Nat.testBit_mod_two_pow]

theorem tb_nest {a n : ℕ} (r : ℕ) (ha : a < 2 ^ n) (k : ℕ) :
    (a + 2 ^ n * r).testBit k = if k < n then a.testBit k else r.testBit (k - n) := by
  rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ ha]

/-- The layout of `pk`: offset, two exponents, base choice, top bit. -/
theorem pk_eq (L OB EB base p : ℕ) :
    pk L OB EB base p = fld (Nat.sub p base) OB + 2 ^ OB * (fld (@Bool.rec (fun _ => ℕ) (Nat.div (Nat.sub p 1) (rgh L (Nat.sub p 1))) 0 (Nat.beq (rgh L (Nat.sub p 1)) 1)) EB +
      2 ^ EB * (fld (@Bool.rec (fun _ => ℕ) (Nat.div (Nat.add p 1) (rgh L (Nat.add p 1))) 0 (Nat.beq (rgh L (Nat.add p 1)) 1)) EB +
      2 ^ EB * (fld (sel (Nat.sub (Nat.mul p p) 2)) 4 + 2 ^ 4 * 1))) := by
  show _ + (_ <<< OB + (_ <<< (OB + EB) + (_ <<< (OB + 2 * EB) + pw (OB + 2 * EB + 4)))) = _
  simp only [Nat.shiftLeft_eq, pw_eq]
  ring

/-- Bit `k` of `pk`, field by field. -/
theorem testBit_pk (L OB EB base p k : ℕ) :
    (pk L OB EB base p).testBit k =
      if k < OB then (Nat.sub p base).testBit k
      else if k < OB + EB then (@Bool.rec (fun _ => ℕ) (Nat.div (Nat.sub p 1) (rgh L (Nat.sub p 1))) 0 (Nat.beq (rgh L (Nat.sub p 1)) 1)).testBit (k - OB)
      else if k < OB + 2 * EB then (@Bool.rec (fun _ => ℕ) (Nat.div (Nat.add p 1) (rgh L (Nat.add p 1))) 0 (Nat.beq (rgh L (Nat.add p 1)) 1)).testBit (k - OB - EB)
      else if k < OB + 2 * EB + 4 then (sel (Nat.sub (Nat.mul p p) 2)).testBit (k - OB - 2 * EB)
      else decide (k = OB + 2 * EB + 4) := by
  rw [pk_eq, tb_nest _ (fld_lt _ _)]
  by_cases h1 : k < OB
  · rw [if_pos h1, if_pos h1, testBit_fld]; simp [h1]
  rw [if_neg h1, if_neg h1, tb_nest _ (fld_lt _ _)]
  by_cases h2 : k < OB + EB
  · rw [if_pos (by omega), if_pos h2, testBit_fld]; simp [show k - OB < EB by omega]
  rw [if_neg (by omega), if_neg h2, tb_nest _ (fld_lt _ _)]
  by_cases h3 : k < OB + 2 * EB
  · rw [if_pos (by omega), if_pos h3, testBit_fld, show k - OB - EB = k - OB - EB from rfl]
    simp [show k - OB - EB < EB by omega]
  rw [if_neg (by omega), if_neg h3, tb_nest _ (fld_lt _ _)]
  by_cases h4 : k < OB + 2 * EB + 4
  · rw [if_pos (by omega), if_pos h4, testBit_fld, show k - OB - EB - EB = k - OB - 2 * EB by omega]
    simp [show k - OB - 2 * EB < 4 by omega]
  rw [if_neg (by omega), if_neg h4, testBit_one']
  congr 1; apply propext; omega

theorem pk_lt (L OB EB base p : ℕ) : pk L OB EB base p < 2 ^ (OB + 2 * EB + 5) := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_pk]
  simp [show ¬ i < OB by omega, show ¬ i < OB + EB by omega, show ¬ i < OB + 2 * EB by omega,
    show ¬ i < OB + 2 * EB + 4 by omega, show i ≠ OB + 2 * EB + 4 by omega]

/-! ### The base choice -/

theorem sel_cases (q : ℕ) : sel q = 1 ∨ sel q = 2 ∨ sel q = 4 ∨ sel q = 8 := by
  unfold sel
  cases Nat.beq (Nat.land (Nat.shiftRight 12 (Nat.mod q 5)) 1) 1 <;>
  cases Nat.beq (Nat.land (Nat.shiftRight 2532 (Nat.mod q 13)) 1) 1 <;>
  cases Nat.beq (Nat.land (Nat.shiftRight 23784 (Nat.mod q 17)) 1) 1 <;>
  cases Nat.beq (Nat.land (Nat.shiftRight 41370444132 (Nat.mod q 37)) 1) 1 <;> simp

/-- The base `(a, b)` picked by `sel`. -/
def ab (s : ℕ) : ℕ × ℕ := if s = 1 then (2, 1) else if s = 2 then (3, 2) else if s = 4 then (4, 1) else (6, 1)

end PL

-- ===== VA1 =====

/-! # Stage A ladders, read modulo a prime `ℓ ∣ q` -/

namespace VA
open K PK GN L QuadraticAlgebra


/-! ### Lists of masks -/

theorem take_rm (f : ℕ → ℕ) {n m : ℕ} (h : n ≤ m) : List.take n ((List.range m).map f) = (List.range n).map f := by
  rw [← List.map_take, List.take_range, Nat.min_eq_left h]

theorem drop_rm (f : ℕ → ℕ) : ∀ n m, n ≤ m → List.drop n ((List.range m).map f) = (List.range (m - n)).map (fun k => f (n + k))
  | 0, m, _ => by simp
  | n + 1, m, h => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [List.range_succ_eq_map, List.map_cons, List.drop_succ_cons, List.map_map, drop_rm (f ∘ Nat.succ) n m' (by omega),
      show m' + 1 - (n + 1) = m' - n by omega]
    apply List.map_congr_left; intro k _
    simp only [Function.comp]; congr 1; omega

theorem getD_rm (f : ℕ → ℕ) {i m : ℕ} (h : i < m) : List.getD ((List.range m).map f) i 0 = f i := by
  simp [List.getD_eq_getElem?_getD, h]

theorem forall2_rm {R : ℕ → Bool → Prop} (f : ℕ → ℕ) (g : ℕ → Bool) : ∀ n, (∀ k < n, R (f k) (g k)) →
    List.Forall₂ R ((List.range n).map f) ((List.range n).map g) := by
  intro n h
  have : ∀ l : List ℕ, (∀ k ∈ l, R (f k) (g k)) → List.Forall₂ R (l.map f) (l.map g) := by
    intro l
    induction l with
    | nil => intro _; exact List.Forall₂.nil
    | cons a l ih => intro h; exact List.Forall₂.cons (h a (by simp)) (ih (fun k hk => h k (by simp [hk])))
  exact this _ (fun k hk => h k (List.mem_range.1 hk))

theorem bv_rm (v n : ℕ) (hv : v < 2 ^ n) : bv ((List.range n).map v.testBit) = v := by
  rw [bv_range, Nat.mod_eq_of_lt hv]

/-! ### Scalar multiples -/

/-- `X = c ^ m * Y` for some `m`. -/
def Sc {ℓ : ℕ} (c : ZMod ℓ) (X Y : A ℓ) : Prop := ∃ m : ℕ, X = QuadraticAlgebra.C c ^ m * Y

theorem Sc_mul {ℓ : ℕ} {c : ZMod ℓ} {X Y X' Y' : A ℓ} (h : Sc c X Y) (h' : Sc c X' Y') : Sc c (X * X') (Y * Y') := by
  obtain ⟨m, rfl⟩ := h; obtain ⟨m', rfl⟩ := h'
  exact ⟨m + m', by rw [pow_add]; ring⟩

theorem Sc_pow {ℓ : ℕ} {c : ZMod ℓ} {X Y : A ℓ} (h : Sc c X Y) (n : ℕ) : Sc c (X ^ n) (Y ^ n) := by
  obtain ⟨m, rfl⟩ := h
  exact ⟨m * n, by rw [mul_pow, ← pow_mul]⟩

theorem Sc_C {ℓ : ℕ} {c : ZMod ℓ} (m : ℕ) (Y : A ℓ) : Sc c (QuadraticAlgebra.C c ^ m * Y) Y := ⟨m, rfl⟩

theorem Sc_im {ℓ : ℕ} {c : ZMod ℓ} {X Y : A ℓ} (h : Sc c X Y) : ∃ m : ℕ, X.im = c ^ m * Y.im := by
  obtain ⟨m, rfl⟩ := h
  refine ⟨m, ?_⟩
  rw [← C_pow, C_mul_eq_smul, im_smul, smul_eq_mul]

end VA

-- ===== VA2 =====

/-! # Stage A: the quantities of `kA` -/

namespace VA
open K PK GN L QuadraticAlgebra


def kQ (G : List (ℕ × ℕ)) : ℕ := @List.rec (ℕ × ℕ) (fun _ => ℕ) 1 (fun g _ ih => Nat.mul g.2 ih) G
def kI (w nf Q : ℕ) (G : List (ℕ × ℕ)) : List ℕ :=
  @List.rec (ℕ × ℕ) (fun _ => List ℕ) (@Nat.rec (fun _ => List ℕ) [] (fun _ ih => 0 :: ih) nf)
    (fun g _ ih => lift w (Nat.sub (pw w) 1) (Nat.div Q g.2) ih g.1) G
def kLs (OB EB : ℕ) (I : List ℕ) : List ℕ := List.drop (Nat.add OB (Nat.mul 2 EB)) I
def kD (OB EB : ℕ) (I : List ℕ) : ℕ := List.getD (kLs OB EB I) 4 0
def kB0 (Q OB EB : ℕ) (I : List ℕ) : ℕ × ℕ :=
  gm Q (Nat.mul Q Q) (gm Q (Nat.mul Q Q) (mfac Q (kD OB EB I) 2 1 (List.getD (kLs OB EB I) 0 0))
      (mfac Q (kD OB EB I) 3 2 (List.getD (kLs OB EB I) 1 0)))
    (gm Q (Nat.mul Q Q) (mfac Q (kD OB EB I) 4 1 (List.getD (kLs OB EB I) 2 0))
      (mfac Q (kD OB EB I) 6 1 (List.getD (kLs OB EB I) 3 0)))
def kYm (Q OB EB nb base : ℕ) (I : List ℕ) : ℕ × ℕ :=
  gm Q (Nat.mul Q Q) (upw Q (Nat.mul Q Q) (Nat.sub base 1) nb (kB0 Q OB EB I))
    (mpw Q (Nat.mul Q Q) (kD OB EB I) (kB0 Q OB EB I) (List.take OB I))
def kYp (Q OB EB nb base : ℕ) (I : List ℕ) : ℕ × ℕ :=
  gm Q (Nat.mul Q Q) (kYm Q OB EB nb base I) (gs Q (kB0 Q OB EB I))
def kV3 (Q OB EB nb base : ℕ) (I : List ℕ) : ℕ × ℕ :=
  gm Q (Nat.mul Q Q) (upw Q (Nat.mul Q Q) (Nat.add (Nat.shiftRight base 1) 1) nb (kYm Q OB EB nb base I))
    (mpw Q (Nat.mul Q Q) (kD OB EB I) (kYm Q OB EB nb base I) (List.drop 1 (List.take OB I)))
def kV1 (Q OB EB nb base : ℕ) (I : List ℕ) : ℕ × ℕ :=
  mpw Q (Nat.mul Q Q) (kD OB EB I) (kYp Q OB EB nb base I) (List.take EB (List.drop OB I))
def kV2 (Q OB EB nb base : ℕ) (I : List ℕ) : ℕ × ℕ :=
  mpw Q (Nat.mul Q Q) (kD OB EB I) (kYm Q OB EB nb base I) (List.take EB (List.drop (Nat.add OB EB) I))

theorem kA_eq (L RB OB EB w nf nb base : ℕ) (G : List (ℕ × ℕ)) (ps : List ℕ) (acc : ℕ × List (ℕ × ℕ)) :
    kA L RB OB EB w nf nb base G ps acc =
      vA L RB EB (kD OB EB (kI w nf (kQ G) G)) (gs (kQ G) (kV3 (kQ G) OB EB nb base (kI w nf (kQ G) G))).2
        (kV1 (kQ G) OB EB nb base (kI w nf (kQ G) G)).2 (kV2 (kQ G) OB EB nb base (kI w nf (kQ G) G)).2
        (kV3 (kQ G) OB EB nb base (kI w nf (kQ G) G)).2 ps acc := rfl

/-- The data of one element `p`, read modulo `ℓ`: the masks are `bit * c`. -/
structure Hyp (ℓ Q OB EB nf base p : ℕ) (L : ℕ) (I : List ℕ) (c : ZMod ℓ) (f : ℕ → ℕ) : Prop where
  hℓ : ℓ ∣ Q
  hQ : 0 < Q
  hI : I = (List.range nf).map f
  hnf : nf = OB + 2 * EB + 5
  hf : ∀ k < nf, ((f k : ℕ) : ZMod ℓ) = if (pk L OB EB base p).testBit k then c else 0

variable {ℓ Q OB EB nf base p L : ℕ} {I : List ℕ} {c : ZMod ℓ} {f : ℕ → ℕ}

theorem Hyp.ls (h : Hyp ℓ Q OB EB nf base p L I c f) (i : ℕ) (hi : i < 5) :
    List.getD (kLs OB EB I) i 0 = f (OB + 2 * EB + i) := by
  rw [kLs, h.hI, show Nat.add OB (Nat.mul 2 EB) = OB + 2 * EB from rfl, drop_rm f _ _ (by rw [h.hnf]; omega),
    getD_rm _ (by rw [h.hnf]; omega)]

theorem Hyp.D (h : Hyp ℓ Q OB EB nf base p L I c f) : ((kD OB EB I : ℕ) : ZMod ℓ) = c := by
  have hb : (pk L OB EB base p).testBit (OB + 2 * EB + 4) = true := by
    rw [PL.testBit_pk, if_neg (show ¬ OB + 2 * EB + 4 < OB by omega), if_neg (show ¬ OB + 2 * EB + 4 < OB + EB by omega),
      if_neg (show ¬ OB + 2 * EB + 4 < OB + 2 * EB by omega), if_neg (show ¬ OB + 2 * EB + 4 < OB + 2 * EB + 4 by omega)]
    simp
  rw [kD, h.ls 4 (by norm_num), h.hf _ (by rw [h.hnf]; omega), hb]; rfl

theorem Hyp.sbit (h : Hyp ℓ Q OB EB nf base p L I c f) (i : ℕ) (hi : i < 4) :
    ((List.getD (kLs OB EB I) i 0 : ℕ) : ZMod ℓ) = if (sel (Nat.sub (Nat.mul p p) 2)).testBit i then c else 0 := by
  have hb : (pk L OB EB base p).testBit (OB + 2 * EB + i) = (sel (Nat.sub (Nat.mul p p) 2)).testBit i := by
    rw [PL.testBit_pk, if_neg (show ¬ OB + 2 * EB + i < OB by omega), if_neg (show ¬ OB + 2 * EB + i < OB + EB by omega),
      if_neg (show ¬ OB + 2 * EB + i < OB + 2 * EB by omega), if_pos (show OB + 2 * EB + i < OB + 2 * EB + 4 by omega),
      show OB + 2 * EB + i - OB - 2 * EB = i by omega]
  rw [h.ls i (by omega), h.hf _ (by rw [h.hnf]; omega), hb]

/-- The base: `B0 = c ^ 4 * β` with `β` chosen by `sel q`. -/
theorem Hyp.B0 (h : Hyp ℓ Q OB EB nf base p L I c f) :
    Sc c (φ ℓ (kB0 Q OB EB I)) (β ℓ (PL.ab (sel (Nat.sub (Nat.mul p p) 2))).1 (PL.ab (sel (Nat.sub (Nat.mul p p) 2))).2) := by
  have hQQ : Nat.mul Q Q = Q * Q := rfl
  have m := fun (i : ℕ) (hi : i < 4) => h.sbit i hi
  unfold kB0
  rw [φ_gm h.hℓ hQQ (gm_rd h.hQ _ _) (gm_rd h.hQ _ _), φ_gm h.hℓ hQQ (mfac_rd h.hQ _ _ _ _) (mfac_rd h.hQ _ _ _ _),
    φ_gm h.hℓ hQQ (mfac_rd h.hQ _ _ _ _) (mfac_rd h.hQ _ _ _ _),
    φ_mfac h.hℓ (by norm_num) _ h.D (m 0 (by norm_num)), φ_mfac h.hℓ (by norm_num) _ h.D (m 1 (by norm_num)),
    φ_mfac h.hℓ (by norm_num) _ h.D (m 2 (by norm_num)), φ_mfac h.hℓ (by norm_num) _ h.D (m 3 (by norm_num))]
  refine ⟨4, ?_⟩
  rcases PL.sel_cases (Nat.sub (Nat.mul p p) 2) with hs | hs | hs | hs <;> rw [hs] <;> simp +decide [PL.ab] <;> ring

end VA

-- ===== VA3 =====

/-! # Stage A ladders: the powers of `β` -/

namespace VA
open K PK GN L QuadraticAlgebra


variable {ℓ Q OB EB nf base p L : ℕ} {I : List ℕ} {c : ZMod ℓ} {f : ℕ → ℕ}

theorem Sc_Cmul {c : ZMod ℓ} {X Y : A ℓ} (m : ℕ) (h : Sc c X Y) : Sc c (QuadraticAlgebra.C c ^ m * X) Y := by
  obtain ⟨k, rfl⟩ := h; exact ⟨m + k, by rw [pow_add]; ring⟩

theorem Sc_congr {c : ZMod ℓ} {X Y Y' : A ℓ} (h : Sc c X Y) (e : Y = Y') : Sc c X Y' := e ▸ h

theorem kB0_rd (hQ : 0 < Q) (I : List ℕ) : Rd Q (kB0 Q OB EB I) := gm_rd hQ _ _
theorem kYm_rd (hQ : 0 < Q) (I : List ℕ) : Rd Q (kYm Q OB EB nb base I) := gm_rd hQ _ _
theorem kV3_rd (hQ : 0 < Q) (I : List ℕ) : Rd Q (kV3 Q OB EB nb base I) := gm_rd hQ _ _
theorem kYp_rd (hQ : 0 < Q) (I : List ℕ) : Rd Q (kYp Q OB EB nb base I) := gm_rd hQ _ _

/-- The `sel` base. -/
abbrev bt (ℓ p : ℕ) : A ℓ := β ℓ (PL.ab (sel (Nat.sub (Nat.mul p p) 2))).1 (PL.ab (sel (Nat.sub (Nat.mul p p) 2))).2

theorem Hyp.fld (h : Hyp ℓ Q OB EB nf base p L I c f) (g : ℕ → Bool) (o n : ℕ) (hon : o + n ≤ nf)
    (hg : ∀ k < n, (pk L OB EB base p).testBit (o + k) = g k) :
    List.Forall₂ (fun (m : ℕ) (s : Bool) => (m : ZMod ℓ) = if s then c else 0)
      ((List.range n).map (fun k => f (o + k))) ((List.range n).map g) :=
  forall2_rm _ _ n (fun k hk => by rw [h.hf _ (by omega), hg k hk])

theorem Hyp.lo_eq (h : Hyp ℓ Q OB EB nf base p L I c f) : List.take OB I = (List.range OB).map (fun k => f (0 + k)) := by
  rw [h.hI, take_rm f (by rw [h.hnf]; omega)]; simp

theorem Hyp.lo (h : Hyp ℓ Q OB EB nf base p L I c f) :
    List.Forall₂ (fun (m : ℕ) (s : Bool) => (m : ZMod ℓ) = if s then c else 0) (List.take OB I)
      ((List.range OB).map (Nat.sub p base).testBit) := by
  rw [h.lo_eq]
  exact h.fld _ 0 OB (by rw [h.hnf]; omega) (fun k hk => by rw [PL.testBit_pk, if_pos (by omega), Nat.zero_add])

theorem Hyp.Ym (h : Hyp ℓ Q OB EB nf base p L I c f) (hbp : base ≤ p) (hb1 : 1 ≤ base)
    (hoff : p - base < 2 ^ OB) (hbn : base - 1 < 2 ^ nb) :
    Sc c (φ ℓ (kYm Q OB EB nb base I)) (bt ℓ p ^ (p - 1)) := by
  have hQQ : Nat.mul Q Q = Q * Q := rfl
  unfold kYm
  rw [show Nat.sub base 1 = base - 1 from rfl, φ_gm h.hℓ hQQ (upw_rd h.hQ _ _ _ _) (mpw_rd h.hQ _ _ _ _), φ_upw h.hℓ h.hQ hQQ (kB0_rd h.hQ _) hbn,
    φ_mpw h.hℓ h.hQ hQQ (kB0_rd h.hQ _) h.D h.lo, show Nat.sub p base = p - base from rfl, bv_rm _ _ hoff]
  have hB := h.B0
  refine Sc_congr (Sc_mul (Sc_pow hB _) (Sc_Cmul _ (Sc_pow hB _))) ?_
  rw [← pow_add]; congr 1; omega

theorem Hyp.Yp (h : Hyp ℓ Q OB EB nf base p L I c f) (hbp : base ≤ p) (hb1 : 1 ≤ base)
    (hoff : p - base < 2 ^ OB) (hbn : base - 1 < 2 ^ nb) :
    Sc c (φ ℓ (kYp Q OB EB nb base I)) (bt ℓ p ^ (p + 1)) := by
  have hQQ : Nat.mul Q Q = Q * Q := rfl
  unfold kYp
  rw [φ_gm h.hℓ hQQ (kYm_rd h.hQ _) (gs_rd h.hQ _), φ_gs h.hℓ (kB0_rd h.hQ _)]
  refine Sc_congr (Sc_mul (h.Ym hbp hb1 hoff hbn) (Sc_pow h.B0 2)) ?_
  rw [← pow_add]; congr 1; omega

theorem Hyp.V3 (h : Hyp ℓ Q OB EB nf base p L I c f) (hbp : base ≤ p) (hb1 : 1 ≤ base)
    (hoff : p - base < 2 ^ OB) (hbn : base - 1 < 2 ^ nb) (hbe : base % 2 = 0) (hpo : p % 2 = 1)
    (hbn2 : base / 2 + 1 < 2 ^ nb) (hOB : 1 ≤ OB) :
    Sc c (φ ℓ (kV3 Q OB EB nb base I)) (bt ℓ p ^ ((p - 1) * ((p + 1) / 2))) := by
  have hQQ : Nat.mul Q Q = Q * Q := rfl
  have hsh : Nat.add (Nat.shiftRight base 1) 1 = base / 2 + 1 := by
    show base >>> 1 + 1 = _; rw [Nat.shiftRight_eq_div_pow, pow_one]
  have hd : List.drop 1 (List.take OB I) = (List.range (OB - 1)).map (fun k => f (1 + k)) := by
    rw [h.lo_eq, drop_rm _ 1 OB hOB]; simp
  have hF : List.Forall₂ (fun (m : ℕ) (s : Bool) => (m : ZMod ℓ) = if s then c else 0) (List.drop 1 (List.take OB I))
      ((List.range (OB - 1)).map ((p - base) / 2).testBit) := by
    rw [hd]
    exact h.fld _ 1 (OB - 1) (by rw [h.hnf]; omega) (fun k hk => by
      rw [PL.testBit_pk, if_pos (by omega), Nat.testBit_div_two, Nat.add_comm k 1]; rfl)
  have hoff2 : (p - base) / 2 < 2 ^ (OB - 1) := by
    have : 2 ^ OB = 2 * 2 ^ (OB - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  unfold kV3
  rw [hsh, φ_gm h.hℓ hQQ (upw_rd h.hQ _ _ _ _) (mpw_rd h.hQ _ _ _ _), φ_upw h.hℓ h.hQ hQQ (kYm_rd h.hQ _) hbn2,
    φ_mpw h.hℓ h.hQ hQQ (kYm_rd h.hQ _) h.D hF, bv_rm _ _ hoff2]
  have hY := h.Ym hbp hb1 hoff hbn
  refine Sc_congr (Sc_mul (Sc_pow hY _) (Sc_Cmul _ (Sc_pow hY _))) ?_
  rw [← pow_add, ← pow_mul]; congr 1
  have : base / 2 + 1 + (p - base) / 2 = (p + 1) / 2 := by omega
  rw [this]

theorem Hyp.Z (h : Hyp ℓ Q OB EB nf base p L I c f) (hbp : base ≤ p) (hb1 : 1 ≤ base)
    (hoff : p - base < 2 ^ OB) (hbn : base - 1 < 2 ^ nb) (hbe : base % 2 = 0) (hpo : p % 2 = 1)
    (hbn2 : base / 2 + 1 < 2 ^ nb) (hOB : 1 ≤ OB) :
    Sc c (φ ℓ (gs Q (kV3 Q OB EB nb base I))) (bt ℓ p ^ ((p - 1) * (p + 1))) := by
  rw [φ_gs h.hℓ (kV3_rd h.hQ _)]
  refine Sc_congr (Sc_pow (h.V3 hbp hb1 hoff hbn hbe hpo hbn2 hOB) 2) ?_
  rw [← pow_mul]; congr 1
  have : (p + 1) / 2 * 2 = p + 1 := by omega
  rw [Nat.mul_assoc, this]

/-- The exponent field of `p - 1`. -/
abbrev e1 (L p : ℕ) : ℕ := @Bool.rec (fun _ => ℕ) (Nat.div (Nat.sub p 1) (rgh L (Nat.sub p 1))) 0 (Nat.beq (rgh L (Nat.sub p 1)) 1)
/-- The exponent field of `p + 1`. -/
abbrev e2 (L p : ℕ) : ℕ := @Bool.rec (fun _ => ℕ) (Nat.div (Nat.add p 1) (rgh L (Nat.add p 1))) 0 (Nat.beq (rgh L (Nat.add p 1)) 1)

theorem Hyp.V1 (h : Hyp ℓ Q OB EB nf base p L I c f) (hbp : base ≤ p) (hb1 : 1 ≤ base)
    (hoff : p - base < 2 ^ OB) (hbn : base - 1 < 2 ^ nb) (he : e1 L p < 2 ^ EB) :
    Sc c (φ ℓ (kV1 Q OB EB nb base I)) (bt ℓ p ^ ((p + 1) * e1 L p)) := by
  have hQQ : Nat.mul Q Q = Q * Q := rfl
  have hd : List.take EB (List.drop OB I) = (List.range EB).map (fun k => f (OB + k)) := by
    rw [h.hI, drop_rm _ OB nf (by rw [h.hnf]; omega), take_rm _ (by rw [h.hnf]; omega)]
  have hF : List.Forall₂ (fun (m : ℕ) (s : Bool) => (m : ZMod ℓ) = if s then c else 0) (List.take EB (List.drop OB I))
      ((List.range EB).map (e1 L p).testBit) := by
    rw [hd]
    exact h.fld _ OB EB (by rw [h.hnf]; omega) (fun k hk => by
      rw [PL.testBit_pk, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left])
  unfold kV1
  rw [φ_mpw h.hℓ h.hQ hQQ (kYp_rd h.hQ _) h.D hF, bv_rm _ _ he]
  refine Sc_congr (Sc_Cmul _ (Sc_pow (h.Yp hbp hb1 hoff hbn) _)) ?_
  rw [← pow_mul]

theorem Hyp.V2 (h : Hyp ℓ Q OB EB nf base p L I c f) (hbp : base ≤ p) (hb1 : 1 ≤ base)
    (hoff : p - base < 2 ^ OB) (hbn : base - 1 < 2 ^ nb) (he : e2 L p < 2 ^ EB) :
    Sc c (φ ℓ (kV2 Q OB EB nb base I)) (bt ℓ p ^ ((p - 1) * e2 L p)) := by
  have hQQ : Nat.mul Q Q = Q * Q := rfl
  have hd : List.take EB (List.drop (Nat.add OB EB) I) = (List.range EB).map (fun k => f (OB + EB + k)) := by
    rw [h.hI, show Nat.add OB EB = OB + EB from rfl, drop_rm _ (OB + EB) nf (by rw [h.hnf]; omega),
      take_rm _ (by rw [h.hnf]; omega)]
  have hF : List.Forall₂ (fun (m : ℕ) (s : Bool) => (m : ZMod ℓ) = if s then c else 0)
      (List.take EB (List.drop (Nat.add OB EB) I)) ((List.range EB).map (e2 L p).testBit) := by
    rw [hd]
    exact h.fld _ (OB + EB) EB (by rw [h.hnf]; omega) (fun k hk => by
      rw [PL.testBit_pk, if_neg (by omega), if_neg (by omega), if_pos (by omega),
        show OB + EB + k - OB - EB = k by omega])
  unfold kV2
  rw [φ_mpw h.hℓ h.hQ hQQ (kYm_rd h.hQ _) h.D hF, bv_rm _ _ he]
  refine Sc_congr (Sc_Cmul _ (Sc_pow (h.Ym hbp hb1 hoff hbn) _)) ?_
  rw [← pow_mul]

end VA

-- ===== VA4 =====

/-! # The stage A verdict `ckA`: soundness -/

namespace VA
open K PK GN L QuadraticAlgebra

theorem band_eq (a b : Bool) : band a b = (a && b) := by cases a <;> cases b <;> rfl

theorem bool_rec_eq {α : Type} (x y : α) (b : Bool) : @Bool.rec (fun _ => α) x y b = if b then y else x := by
  cases b <;> rfl

theorem beq_iff (a b : ℕ) : Nat.beq a b = true ↔ a = b := ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

theorem blt_iff (a b : ℕ) : Nat.blt a b = true ↔ a < b := by rw [Nat.blt_eq]

/-- No prime factor below `S` (all of them divide `L`) and `r < S ^ 2`: `r` is prime. -/
theorem prime_of_gcd {L S r : ℕ} (hL : ∀ m, 1 ≤ m → m < S → m ∣ L) (h1 : 1 < r) (hr : r < S * S)
    (hg : Nat.gcd (L % r) r = 1) : r.Prime := by
  by_contra hnp
  have ht : r.minFac.Prime := Nat.minFac_prime (by omega)
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hS : r.minFac < S := by
    by_contra h
    have : S * S ≤ r.minFac ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
    omega
  have hdL := hL _ ht.one_lt.le hS
  have hd : r.minFac ∣ Nat.gcd (L % r) r := Nat.dvd_gcd ((Nat.dvd_mod_iff (Nat.minFac_dvd r)).2 hdL) (Nat.minFac_dvd r)
  rw [hg] at hd
  exact ht.one_lt.ne' (Nat.dvd_one.1 hd)

/-- `gcd (x mod q, q) = 1` and a prime `ℓ ∣ q`: `x ≠ 0` modulo `ℓ`. -/
theorem ne_zero_of_gcd {x q ℓ : ℕ} (hℓ : ℓ.Prime) (hq : ℓ ∣ q) (hg : Nat.gcd (x % q) q = 1) : ((x : ℕ) : ZMod ℓ) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hx
  have : ℓ ∣ Nat.gcd (x % q) q := Nat.dvd_gcd ((Nat.dvd_mod_iff hq).2 hx) hq
  rw [hg] at this
  exact hℓ.one_lt.ne' (Nat.dvd_one.1 this)

theorem im_ne_of {ℓ : ℕ} {c x : ZMod ℓ} {V : ℕ} (h : ∃ m : ℕ, (V : ZMod ℓ) = c ^ m * x) (hV : (V : ZMod ℓ) ≠ 0) : x ≠ 0 := by
  obtain ⟨m, hm⟩ := h
  intro hx; rw [hx, mul_zero] at hm; exact hV hm

theorem im_zero_of {ℓ : ℕ} [Fact ℓ.Prime] {c x : ZMod ℓ} {V : ℕ} (h : ∃ m : ℕ, (V : ZMod ℓ) = c ^ m * x) (hc : c ≠ 0)
    (hV : (V : ZMod ℓ) = 0) : x = 0 := by
  obtain ⟨m, hm⟩ := h
  rw [hV] at hm
  exact (mul_eq_zero.1 hm.symm).resolve_left (pow_ne_zero _ hc)

/-! ### The three slots -/

/-- Slot of `p - 1` (rough part `r1`). -/
def s1 (L RB EB V1 p : ℕ) : ℕ :=
  @Bool.rec (fun _ => ℕ) 1 (rgh L (Nat.sub p 1))
    (band (vR L RB (rgh L (Nat.sub p 1)) (Nat.sub p 1)) (band (Nat.blt (Nat.div (Nat.sub p 1) (rgh L (Nat.sub p 1))) (pw EB))
      (Nat.beq (Nat.gcd (Nat.mod V1 (Nat.sub (Nat.mul p p) 2)) (Nat.sub (Nat.mul p p) 2)) 1)))
/-- Slot of `p + 1`. -/
def s2 (L RB EB V2 p : ℕ) : ℕ :=
  @Bool.rec (fun _ => ℕ) 1 (rgh L (Nat.add p 1))
    (band (vR L RB (rgh L (Nat.add p 1)) (Nat.add p 1)) (band (Nat.blt (Nat.div (Nat.add p 1) (rgh L (Nat.add p 1))) (pw EB))
      (Nat.beq (Nat.gcd (Nat.mod V2 (Nat.sub (Nat.mul p p) 2)) (Nat.sub (Nat.mul p p) 2)) 1)))
/-- Slot of `2`. -/
def s3 (V3 p : ℕ) : ℕ :=
  @Bool.rec (fun _ => ℕ) 1 (Nat.mul (lowb (Nat.sub p 1)) (lowb (Nat.add p 1)))
    (band (Nat.beq (Nat.mod (Nat.mul (Nat.sub p 1) (Nat.add p 1)) (Nat.mul (lowb (Nat.sub p 1)) (lowb (Nat.add p 1)))) 0)
      (band (Nat.beq (Nat.mod (pw 64) (Nat.mul (lowb (Nat.sub p 1)) (lowb (Nat.add p 1)))) 0)
        (Nat.beq (Nat.gcd (Nat.mod V3 (Nat.sub (Nat.mul p p) 2)) (Nat.sub (Nat.mul p p) 2)) 1)))

theorem ckA_eq (L RB EB D Z V1 V2 V3 p : ℕ) : ckA L RB EB D Z V1 V2 V3 p =
    @Bool.rec (fun _ => ℕ) 0 (Nat.lcm (s1 L RB EB V1 p) (Nat.lcm (s2 L RB EB V2 p) (s3 V3 p)))
      (band (Nat.beq (Nat.gcd (Nat.mod D (Nat.sub (Nat.mul p p) 2)) (Nat.sub (Nat.mul p p) 2)) 1)
        (Nat.beq (Nat.mod Z (Nat.sub (Nat.mul p p) 2)) 0)) := rfl

/-- The facts the ladders give modulo a prime `ℓ ∣ q` (with `c` the CRT scalar). -/
structure LF (ℓ EB L p D Z V1 V2 V3 : ℕ) (c : ZMod ℓ) : Prop where
  hD : (D : ZMod ℓ) = c
  hZ : ∃ m : ℕ, (Z : ZMod ℓ) = c ^ m * (bt ℓ p ^ ((p - 1) * (p + 1))).im
  hV3 : ∃ m : ℕ, (V3 : ZMod ℓ) = c ^ m * (bt ℓ p ^ ((p - 1) * ((p + 1) / 2))).im
  hV1 : e1 L p < 2 ^ EB → ∃ m : ℕ, (V1 : ZMod ℓ) = c ^ m * (bt ℓ p ^ ((p + 1) * e1 L p)).im
  hV2 : e2 L p < 2 ^ EB → ∃ m : ℕ, (V2 : ZMod ℓ) = c ^ m * (bt ℓ p ^ ((p - 1) * e2 L p)).im

/-- The norm of the chosen base. -/
abbrev nrm (p : ℕ) : ℕ := (PL.ab (sel (Nat.sub (Nat.mul p p) 2))).1 ^ 2 + (PL.ab (sel (Nat.sub (Nat.mul p p) 2))).2 ^ 2

section slots
variable {ℓ EB L RB LT p D Z V1 V2 V3 : ℕ} {c : ZMod ℓ} [hℓ : Fact ℓ.Prime]

theorem slot1 (hL : ∀ m, 1 ≤ m → m < LT → m ∣ L) (hRB : RB ≤ LT * LT) (hp : 2 ≤ p)
    (hq : ℓ ∣ Nat.sub (Nat.mul p p) 2) (h2 : ℓ ≠ 2) (hn : ((nrm p : ℕ) : ZMod ℓ) ≠ 0) (h : LF ℓ EB L p D Z V1 V2 V3 c)
    (hE : (bt ℓ p ^ ((p - 1) * (p + 1))).im = 0) :
    s1 L RB EB V1 p ∣ orderOf (γ ℓ (PL.ab (sel (Nat.sub (Nat.mul p p) 2))).1 (PL.ab (sel (Nat.sub (Nat.mul p p) 2))).2) := by
  unfold s1
  rw [bool_rec_eq]
  split_ifs with hc
  swap; · exact one_dvd _
  simp only [band_eq, Bool.and_eq_true] at hc
  obtain ⟨hv, hb, hg⟩ := hc
  unfold vR at hv
  simp only [band_eq, Bool.and_eq_true, blt_iff, beq_iff] at hv hb hg
  obtain ⟨h1, h2', h3, h4⟩ := hv
  set r := rgh L (Nat.sub p 1) with hr
  have hrp : r.Prime := prime_of_gcd hL h1 (by omega) h4
  have he1 : e1 L p = Nat.div (Nat.sub p 1) r := by
    show @Bool.rec (fun _ => ℕ) _ 0 (Nat.beq r 1) = _
    have hb1 : Nat.beq r 1 = false := by
      cases h : Nat.beq r 1
      · rfl
      · exact absurd ((beq_iff _ _).1 h) (by omega)
    rw [hb1]
  have hdv : r ∣ p - 1 := Nat.dvd_of_mod_eq_zero h3
  have hV := h.hV1 (by rw [he1, pw_eq] at *; exact hb)
  have hne := im_ne_of hV (ne_zero_of_gcd hℓ.out hq hg)
  apply slot ℓ _ _ h2 hn hE hrp (dvd_mul_of_dvd_left hdv _) (show r ∣ r ^ 1 by rw [pow_one])
  convert hne using 3
  rw [he1, show Nat.div (Nat.sub p 1) r = (p - 1) / r from rfl, Nat.mul_comm (p + 1), Nat.mul_div_right_comm hdv]

theorem slot2 (hL : ∀ m, 1 ≤ m → m < LT → m ∣ L) (hRB : RB ≤ LT * LT)
    (hq : ℓ ∣ Nat.sub (Nat.mul p p) 2) (h2 : ℓ ≠ 2) (hn : ((nrm p : ℕ) : ZMod ℓ) ≠ 0) (h : LF ℓ EB L p D Z V1 V2 V3 c)
    (hE : (bt ℓ p ^ ((p - 1) * (p + 1))).im = 0) :
    s2 L RB EB V2 p ∣ orderOf (γ ℓ (PL.ab (sel (Nat.sub (Nat.mul p p) 2))).1 (PL.ab (sel (Nat.sub (Nat.mul p p) 2))).2) := by
  unfold s2
  rw [bool_rec_eq]
  split_ifs with hc
  swap; · exact one_dvd _
  simp only [band_eq, Bool.and_eq_true] at hc
  obtain ⟨hv, hb, hg⟩ := hc
  unfold vR at hv
  simp only [band_eq, Bool.and_eq_true, blt_iff, beq_iff] at hv hb hg
  obtain ⟨h1, h2', h3, h4⟩ := hv
  set r := rgh L (Nat.add p 1) with hr
  have hrp : r.Prime := prime_of_gcd hL h1 (by omega) h4
  have he2 : e2 L p = Nat.div (Nat.add p 1) r := by
    show @Bool.rec (fun _ => ℕ) _ 0 (Nat.beq r 1) = _
    have hb1 : Nat.beq r 1 = false := by
      cases h : Nat.beq r 1
      · rfl
      · exact absurd ((beq_iff _ _).1 h) (by omega)
    rw [hb1]
  have hdv : r ∣ p + 1 := Nat.dvd_of_mod_eq_zero h3
  have hV := h.hV2 (by rw [he2, pw_eq] at *; exact hb)
  have hne := im_ne_of hV (ne_zero_of_gcd hℓ.out hq hg)
  apply slot ℓ _ _ h2 hn hE hrp (dvd_mul_of_dvd_right hdv _) (show r ∣ r ^ 1 by rw [pow_one])
  convert hne using 3
  rw [he2, show Nat.div (Nat.add p 1) r = (p + 1) / r from rfl, Nat.mul_div_assoc _ hdv]

theorem slot3 (hpo : p % 2 = 1)
    (hq : ℓ ∣ Nat.sub (Nat.mul p p) 2) (h2 : ℓ ≠ 2) (hn : ((nrm p : ℕ) : ZMod ℓ) ≠ 0) (h : LF ℓ EB L p D Z V1 V2 V3 c)
    (hE : (bt ℓ p ^ ((p - 1) * (p + 1))).im = 0) :
    s3 V3 p ∣ orderOf (γ ℓ (PL.ab (sel (Nat.sub (Nat.mul p p) 2))).1 (PL.ab (sel (Nat.sub (Nat.mul p p) 2))).2) := by
  unfold s3
  rw [bool_rec_eq]
  split_ifs with hc
  swap; · exact one_dvd _
  simp only [band_eq, Bool.and_eq_true, beq_iff] at hc
  obtain ⟨h1, h2', hg⟩ := hc
  have hne := im_ne_of h.hV3 (ne_zero_of_gcd hℓ.out hq hg)
  apply slot ℓ _ _ h2 hn hE Nat.prime_two (Nat.dvd_of_mod_eq_zero h1) (N := 64)
    (by rw [← pw_eq]; exact Nat.dvd_of_mod_eq_zero h2')
  convert hne using 3
  have : (p + 1) % 2 = 0 := by omega
  rw [Nat.mul_div_assoc _ (Nat.dvd_of_mod_eq_zero this)]

end slots

/-- The verdict is sound: a nonzero `F` certifies `q` and the Frobenius test passed. -/
theorem ckA_sound {L RB LT EB D Z V1 V2 V3 p : ℕ} (hL : ∀ m, 1 ≤ m → m < LT → m ∣ L) (hRB : RB ≤ LT * LT)
    (hp : 3 ≤ p) (hpo : p % 2 = 1)
    (hLF : ∀ ℓ, ℓ.Prime → ℓ ∣ Nat.sub (Nat.mul p p) 2 → ((nrm p : ℕ) : ZMod ℓ) ≠ 0 ∧ ∃ c, LF ℓ EB L p D Z V1 V2 V3 c)
    (hF : ckA L RB EB D Z V1 V2 V3 p ≠ 0) :
    Cert (Nat.sub (Nat.mul p p) 2) (ckA L RB EB D Z V1 V2 V3 p) ∧
      ∀ ℓ, ℓ.Prime → ℓ ∣ Nat.sub (Nat.mul p p) 2 → (bt ℓ p ^ ((p - 1) * (p + 1))).im = 0 := by
  rw [ckA_eq, bool_rec_eq] at hF ⊢
  split_ifs at hF ⊢ with hc
  swap; · exact absurd rfl hF
  simp only [band_eq, Bool.and_eq_true, beq_iff] at hc
  obtain ⟨hgD, hZ⟩ := hc
  have hq2 : Nat.sub (Nat.mul p p) 2 % 2 = 1 := by
    show (p * p - 2) % 2 = 1
    have : p * p % 2 = 1 := by rw [Nat.mul_mod, hpo]
    have : 4 ≤ p * p := Nat.mul_le_mul (by omega : 2 ≤ p) (by omega : 2 ≤ p)
    omega
  have hEim : ∀ ℓ, ℓ.Prime → ℓ ∣ Nat.sub (Nat.mul p p) 2 → (bt ℓ p ^ ((p - 1) * (p + 1))).im = 0 := by
    intro ℓ hℓ hd
    have := Fact.mk hℓ
    obtain ⟨_, c, h⟩ := hLF ℓ hℓ hd
    have hc : c ≠ 0 := h.hD ▸ ne_zero_of_gcd hℓ hd hgD
    exact im_zero_of h.hZ hc ((ZMod.natCast_eq_zero_iff _ _).2 ((Nat.dvd_mod_iff hd).1 (by rw [show Z % Nat.sub (Nat.mul p p) 2 = Nat.mod Z (Nat.sub (Nat.mul p p) 2) from rfl, hZ]; exact dvd_zero _)))
  refine ⟨cert_of_dvd hq2 (fun ℓ hℓ hd => ?_), hEim⟩
  have := Fact.mk hℓ
  obtain ⟨hn, c, h⟩ := hLF ℓ hℓ hd
  have h2 : ℓ ≠ 2 := by rintro rfl; omega
  have hE := hEim ℓ hℓ hd
  refine ⟨_, _, hn, Nat.lcm_dvd (slot1 hL hRB (by omega) hd h2 hn h hE) (Nat.lcm_dvd (slot2 hL hRB hd h2 hn h hE)
    (slot3 hpo hd h2 hn h hE))⟩

end VA

-- ===== VA5 =====

/-! # Stage A: the primality test of `cok`, completeness of `ckA`, and the count of `vA` -/

namespace VA
open K PK GN L QuadraticAlgebra

theorem nsq_eq (x : ℕ) : nsq x = (Nat.blt (Nat.mul (isq x) (isq x)) x &&
    Nat.blt x (Nat.mul (Nat.add (isq x) 1) (Nat.add (isq x) 1))) := by
  unfold nsq
  show @Bool.rec (fun _ => Bool) false (Nat.blt x (Nat.mul (Nat.add (isq x) 1) (Nat.add (isq x) 1)))
    (Nat.blt (Nat.mul (isq x) (isq x)) x) = _
  cases Nat.blt (Nat.mul (isq x) (isq x)) x <;> rfl

theorem nsq_sound (x : ℕ) (h : nsq x = true) : ∀ z, z * z ≠ x := by
  rw [nsq_eq, Bool.and_eq_true, blt_iff, blt_iff] at h
  exact nonsq h.1 h.2

theorem cok_eq (q F : ℕ) : cok q F = (Nat.ble 2 F && ftest q F) := by
  unfold cok; cases Nat.ble 2 F <;> rfl

theorem ftest_eq (q F : ℕ) : ftest q F = (Nat.blt (Nat.div q (Nat.sub F 1)) (Nat.sub F 1) ||
    (Nat.blt (Nat.div (Nat.div q (Nat.sub F 1)) (Nat.sub F 1)) (Nat.sub F 1) &&
    (nsq (Nat.add (Nat.mul (Nat.mod (Nat.div (Nat.add q 1) F) F) (Nat.mod (Nat.div (Nat.add q 1) F) F))
        (Nat.mul 4 (Nat.div (Nat.div (Nat.add q 1) F) F))) &&
     nsq (Nat.add (Nat.mul (Nat.sub F (Nat.mod (Nat.div (Nat.add q 1) F) F)) (Nat.sub F (Nat.mod (Nat.div (Nat.add q 1) F) F)))
        (Nat.mul 4 (Nat.add (Nat.div (Nat.div (Nat.add q 1) F) F) 1)))))) := by
  unfold ftest
  show @Bool.rec (fun _ => Bool)
    (@Bool.rec (fun _ => Bool) false
      (@Bool.rec (fun _ => Bool) false
        (nsq (Nat.add (Nat.mul (Nat.sub F (Nat.mod (Nat.div (Nat.add q 1) F) F)) (Nat.sub F (Nat.mod (Nat.div (Nat.add q 1) F) F)))
          (Nat.mul 4 (Nat.add (Nat.div (Nat.div (Nat.add q 1) F) F) 1))))
        (nsq (Nat.add (Nat.mul (Nat.mod (Nat.div (Nat.add q 1) F) F) (Nat.mod (Nat.div (Nat.add q 1) F) F))
          (Nat.mul 4 (Nat.div (Nat.div (Nat.add q 1) F) F)))))
      (Nat.blt (Nat.div (Nat.div q (Nat.sub F 1)) (Nat.sub F 1)) (Nat.sub F 1)))
    true (Nat.blt (Nat.div q (Nat.sub F 1)) (Nat.sub F 1)) = _
  cases Nat.blt (Nat.div q (Nat.sub F 1)) (Nat.sub F 1) <;>
  cases Nat.blt (Nat.div (Nat.div q (Nat.sub F 1)) (Nat.sub F 1)) (Nat.sub F 1) <;>
  cases nsq (Nat.add (Nat.mul (Nat.mod (Nat.div (Nat.add q 1) F) F) (Nat.mod (Nat.div (Nat.add q 1) F) F))
    (Nat.mul 4 (Nat.div (Nat.div (Nat.add q 1) F) F))) <;> rfl

theorem cok_sound {q F : ℕ} (hq4 : q % 4 = 3) (hc : Cert q F) (h : cok q F = true) : q.Prime := by
  rw [cok_eq, Bool.and_eq_true, ftest_eq, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, blt_iff, blt_iff] at h
  obtain ⟨h2, h⟩ := h
  have hF2 : 2 ≤ F := Nat.le_of_ble_eq_true h2
  have hF1 : 0 < F - 1 := by omega
  rcases h with hd | ⟨hd2, hs1, hs2⟩
  · change q / (F - 1) < F - 1 at hd
    exact prime_of_cert_sq (by omega) (by omega) hc (by
      rw [pow_two]; exact (Nat.div_lt_iff_lt_mul hF1).1 hd)
  · have h3 : q < (F - 1) ^ 3 := by
      change q / (F - 1) / (F - 1) < F - 1 at hd2
      rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (Nat.mul_pos hF1 hF1)] at hd2
      calc q < (F - 1) * ((F - 1) * (F - 1)) := hd2
        _ = (F - 1) ^ 3 := by ring
    refine prime_of_cert_cube hq4 hc hF2 h3 (fun z hz => nsq_sound _ hs1 z ?_) (fun z hz => nsq_sound _ hs2 z ?_)
    · rw [hz]; show _ = ((q + 1) / F % F) * ((q + 1) / F % F) + 4 * ((q + 1) / F / F); ring
    · rw [hz]; show _ = (F - (q + 1) / F % F) * (F - (q + 1) / F % F) + 4 * ((q + 1) / F / F + 1); ring

theorem s_ne_zero (L RB EB V1 V2 V3 p : ℕ) : s1 L RB EB V1 p ≠ 0 ∧ s2 L RB EB V2 p ≠ 0 ∧ s3 V3 p ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold s1; rw [bool_rec_eq]; split_ifs with h
    · simp only [band_eq, Bool.and_eq_true] at h; unfold vR at h
      simp only [band_eq, Bool.and_eq_true, blt_iff] at h; omega
    · norm_num
  · unfold s2; rw [bool_rec_eq]; split_ifs with h
    · simp only [band_eq, Bool.and_eq_true] at h; unfold vR at h
      simp only [band_eq, Bool.and_eq_true, blt_iff] at h; omega
    · norm_num
  · unfold s3; rw [bool_rec_eq]; split_ifs with h
    · simp only [band_eq, Bool.and_eq_true, beq_iff] at h
      intro h0
      have := h.2.1
      rw [show Nat.mod (pw 64) (Nat.mul (lowb (Nat.sub p 1)) (lowb (Nat.add p 1))) = pw 64 % (Nat.mul (lowb (Nat.sub p 1)) (lowb (Nat.add p 1))) from rfl, h0, Nat.mod_zero, pw_eq] at this
      exact absurd this (by positivity)
    · norm_num

/-- Completeness: if `q` is prime, the verdict is not `0`. -/
theorem ckA_ne_zero {L RB EB D Z V1 V2 V3 p : ℕ} (hp : 2 ≤ p) (hq : (Nat.sub (Nat.mul p p) 2).Prime)
    (hq4 : Nat.sub (Nat.mul p p) 2 % 4 = 3) {c : ZMod (Nat.sub (Nat.mul p p) 2)} (hc : c ≠ 0)
    (h : LF (Nat.sub (Nat.mul p p) 2) EB L p D Z V1 V2 V3 c) : ckA L RB EB D Z V1 V2 V3 p ≠ 0 := by
  have := Fact.mk hq
  set q := Nat.sub (Nat.mul p p) 2 with hqdef
  rw [ckA_eq, bool_rec_eq]
  have hE : (p - 1) * (p + 1) = q + 1 := by
    rw [hqdef]; show (p - 1) * (p + 1) = p * p - 2 + 1
    have : 4 ≤ p * p := Nat.mul_le_mul hp hp
    cases p with
    | zero => omega
    | succ p => rw [Nat.add_sub_cancel]; ring_nf; omega
  have hZ : (Z : ZMod q) = 0 := by
    obtain ⟨m, hm⟩ := h.hZ
    rw [hm, hE, frob_im q _ _ hq4, mul_zero]
  have hD : ¬ q ∣ D := by
    intro hd; apply hc; rw [← h.hD]; exact (ZMod.natCast_eq_zero_iff _ _).2 hd
  have hc1 : Nat.beq (Nat.gcd (Nat.mod D q) q) 1 = true := by
    rw [beq_iff]
    have : Nat.Coprime q (D % q) := (Nat.Prime.coprime_iff_not_dvd hq).2 (fun hd => hD ((Nat.dvd_mod_iff dvd_rfl).1 hd))
    exact Nat.Coprime.symm this
  have hc2 : Nat.beq (Nat.mod Z q) 0 = true := by
    rw [beq_iff]; exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).1 hZ)
  rw [if_pos (by rw [band_eq, hc1, hc2]; rfl)]
  obtain ⟨h1, h2, h3⟩ := s_ne_zero L RB EB V1 V2 V3 p
  exact Nat.lcm_ne_zero h1 (Nat.lcm_ne_zero h2 h3)

/-! ### The count of `vA` -/

open Classical in
/-- Good elements: `p` prime with `p ^ 2 - 2` prime. -/
def good (p : ℕ) : Prop := p.Prime ∧ (p ^ 2 - 2).Prime

open Classical in
noncomputable def cnt (l : List (ℕ × ℕ)) : ℕ := l.countP (fun x => decide (good x.1))

open Classical in
noncomputable def cntL (l : List ℕ) : ℕ := l.countP (fun x => decide (good x))

theorem vA_cons (L RB EB D Z V1 V2 V3 p : ℕ) (ps : List ℕ) (acc : ℕ × List (ℕ × ℕ)) :
    vA L RB EB D Z V1 V2 V3 (p :: ps) acc =
      @Bool.rec (fun _ => ℕ × List (ℕ × ℕ))
        (@Bool.rec (fun _ => ℕ × List (ℕ × ℕ)) ((vA L RB EB D Z V1 V2 V3 ps acc).1,
            (p, ckA L RB EB D Z V1 V2 V3 p) :: (vA L RB EB D Z V1 V2 V3 ps acc).2)
          (Nat.add (vA L RB EB D Z V1 V2 V3 ps acc).1 1, (vA L RB EB D Z V1 V2 V3 ps acc).2)
          (cok (Nat.sub (Nat.mul p p) 2) (ckA L RB EB D Z V1 V2 V3 p)))
        (vA L RB EB D Z V1 V2 V3 ps acc) (Nat.beq (ckA L RB EB D Z V1 V2 V3 p) 0) := rfl

/-- The count: every element is dropped (not good), counted (good), or kept with its `F`. -/
theorem vA_count (L RB EB D Z V1 V2 V3 : ℕ) (P : ℕ × ℕ → Prop) (acc : ℕ × List (ℕ × ℕ)) :
    ∀ ps : List ℕ, (∀ p ∈ ps, (ckA L RB EB D Z V1 V2 V3 p = 0 → ¬ good p) ∧
      (ckA L RB EB D Z V1 V2 V3 p ≠ 0 → cok (Nat.sub (Nat.mul p p) 2) (ckA L RB EB D Z V1 V2 V3 p) = true → good p) ∧
      (ckA L RB EB D Z V1 V2 V3 p ≠ 0 → P (p, ckA L RB EB D Z V1 V2 V3 p))) →
    (vA L RB EB D Z V1 V2 V3 ps acc).1 + cnt (vA L RB EB D Z V1 V2 V3 ps acc).2 = acc.1 + cnt acc.2 + cntL ps ∧
      ∀ x ∈ (vA L RB EB D Z V1 V2 V3 ps acc).2, x ∈ acc.2 ∨ P x
  | [], _ => ⟨by show acc.1 + cnt acc.2 = acc.1 + cnt acc.2 + cntL []; simp [cntL], fun x hx => Or.inl hx⟩
  | p :: ps, h => by
    classical
    obtain ⟨ih1, ih2⟩ := vA_count L RB EB D Z V1 V2 V3 P acc ps (fun x hx => h x (List.mem_cons_of_mem _ hx))
    obtain ⟨hd, hc, hP⟩ := h p (List.mem_cons_self ..)
    have eL : cntL (p :: ps) = cntL ps + (if good p then 1 else 0) := by
      unfold cntL; rw [List.countP_cons]; simp
    rw [vA_cons]
    simp only [bool_rec_eq]
    by_cases h0 : ckA L RB EB D Z V1 V2 V3 p = 0
    · have hb : Nat.beq (ckA L RB EB D Z V1 V2 V3 p) 0 = true := (beq_iff _ _).2 h0
      rw [if_pos hb]
      refine ⟨?_, ih2⟩
      rw [ih1, eL, if_neg (hd h0)]; rfl
    · have hb : ¬ Nat.beq (ckA L RB EB D Z V1 V2 V3 p) 0 = true := fun hb => h0 ((beq_iff _ _).1 hb)
      rw [if_neg hb]
      by_cases hk : cok (Nat.sub (Nat.mul p p) 2) (ckA L RB EB D Z V1 V2 V3 p) = true
      · rw [if_pos hk]
        refine ⟨?_, ih2⟩
        show (vA L RB EB D Z V1 V2 V3 ps acc).1 + 1 + cnt (vA L RB EB D Z V1 V2 V3 ps acc).2 = _
        rw [eL, if_pos (hc h0 hk)]; omega
      · rw [if_neg hk]
        refine ⟨?_, fun x hx => ?_⟩
        · show (vA L RB EB D Z V1 V2 V3 ps acc).1 + cnt ((p, ckA L RB EB D Z V1 V2 V3 p) :: (vA L RB EB D Z V1 V2 V3 ps acc).2) = _
          have e1 : cnt ((p, ckA L RB EB D Z V1 V2 V3 p) :: (vA L RB EB D Z V1 V2 V3 ps acc).2) =
              cnt (vA L RB EB D Z V1 V2 V3 ps acc).2 + (if good p then 1 else 0) := by
            unfold cnt; rw [List.countP_cons]; simp
          rw [e1, eL]; omega
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact Or.inr (hP h0)
          · exact ih2 x hx

end VA

-- ===== VA6 =====

/-! # Stage A on one window -/

namespace VA
open K PK GN L QuadraticAlgebra

variable {ℓ Q OB EB nf base p L nb : ℕ} {I : List ℕ} {c : ZMod ℓ} {f : ℕ → ℕ}

theorem im_of_Sc {X : ℕ × ℕ} {Y : A ℓ} (h : Sc c (φ ℓ X) Y) : ∃ m : ℕ, (X.2 : ZMod ℓ) = c ^ m * Y.im := Sc_im h

theorem LF_of_Hyp (h : Hyp ℓ Q OB EB nf base p L I c f) (hbp : base ≤ p) (hb1 : 1 ≤ base)
    (hoff : p - base < 2 ^ OB) (hbn : base - 1 < 2 ^ nb) (hbe : base % 2 = 0) (hpo : p % 2 = 1)
    (hbn2 : base / 2 + 1 < 2 ^ nb) (hOB : 1 ≤ OB) :
    LF ℓ EB L p (kD OB EB I) (gs Q (kV3 Q OB EB nb base I)).2 (kV1 Q OB EB nb base I).2 (kV2 Q OB EB nb base I).2
      (kV3 Q OB EB nb base I).2 c :=
  ⟨h.D, im_of_Sc (h.Z hbp hb1 hoff hbn hbe hpo hbn2 hOB), im_of_Sc (h.V3 hbp hb1 hoff hbn hbe hpo hbn2 hOB),
    fun he => im_of_Sc (h.V1 hbp hb1 hoff hbn he), fun he => im_of_Sc (h.V2 hbp hb1 hoff hbn he)⟩

/-- `2` is not a square modulo `m`: `m` does not divide `p ^ 2 - 2`. -/
theorem ndvd_sq_sub_two {m p : ℕ} (hm : 0 < m) (hr : ∀ r < m, r * r % m ≠ 2 % m) (hp : 2 ≤ p * p) : ¬ m ∣ p * p - 2 := by
  intro hd
  have h1 : 2 ≡ p * p [MOD m] := (Nat.modEq_iff_dvd' hp).2 hd
  apply hr (p % m) (Nat.mod_lt _ hm)
  rw [← Nat.mul_mod, ← h1]

theorem nrm_cases (p : ℕ) : nrm p = 5 ∨ nrm p = 13 ∨ nrm p = 17 ∨ nrm p = 37 := by
  unfold nrm PL.ab
  rcases PL.sel_cases (Nat.sub (Nat.mul p p) 2) with h | h | h | h <;> rw [h] <;> simp

/-- The norm of the base is a unit modulo every prime factor of `q`, given `17 ∤ q`. -/
theorem nrm_ne {p ℓ : ℕ} (hp : 2 ≤ p) (hℓ : ℓ.Prime) (hd : ℓ ∣ Nat.sub (Nat.mul p p) 2)
    (h17 : ¬ 17 ∣ Nat.sub (Nat.mul p p) 2) : ((nrm p : ℕ) : ZMod ℓ) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hn
  have hpp : 2 ≤ p * p := le_trans (by norm_num) (Nat.mul_le_mul hp hp)
  have key : ∀ t, t.Prime → ¬ t ∣ p * p - 2 → ℓ ∣ t → False := fun t ht hnd hlt => by
    rw [(Nat.prime_dvd_prime_iff_eq hℓ ht).1 hlt] at hd; exact hnd hd
  rcases nrm_cases p with h | h | h | h <;> rw [h] at hn
  · exact key 5 (by norm_num) (ndvd_sq_sub_two (by norm_num) (by decide) hpp) hn
  · exact key 13 (by norm_num) (ndvd_sq_sub_two (by norm_num) (by decide) hpp) hn
  · exact key 17 (by norm_num) h17 hn
  · exact key 37 (by norm_num) (ndvd_sq_sub_two (by norm_num) (by decide) hpp) hn

/-- Two elements of one window: `p ^ 2 - 2` does not divide `p' ^ 2 - 2`. -/
theorem sep {p p' W : ℕ} (hne : p ≠ p') (h2 : 2 ≤ p') (h1 : p' < p + W) (hW : 4 * W ≤ p) :
    ¬ (p * p - 2) ∣ (p' * p' - 2) := by
  rintro ⟨k, hk⟩
  have hp4 : 4 ≤ p' * p' := Nat.mul_le_mul h2 h2
  have hpp : 4 ≤ p * p := Nat.mul_le_mul (show 2 ≤ p by omega) (show 2 ≤ p by omega)
  rcases k with _ | _ | k
  · omega
  · have : p' * p' = p * p := by omega
    exact hne (Nat.mul_self_inj.1 this).symm
  · have e : p' * p' - 2 = (p * p - 2) * (k + 2) := hk
    have hb : p' * p' < (p + W) * (p + W) := Nat.mul_self_lt_mul_self h1
    have : (p * p - 2) * (k + 2) ≥ (p * p - 2) * 2 := Nat.mul_le_mul_left _ (by omega)
    have h16 : 16 * ((p + W) * (p + W)) ≤ 25 * (p * p) := by nlinarith
    omega

end VA

-- ===== VA7 =====

/-! # Stage A on one window: the count -/

namespace VA
open K PK GN L QuadraticAlgebra BT LP

theorem tst_eq (LP LQ p : ℕ) : tst LP LQ p = (Nat.beq (Nat.gcd (Nat.mod LP p) p) 1 &&
    (Nat.beq (Nat.gcd (Nat.mod LQ (Nat.sub (Nat.mul p p) 2)) (Nat.sub (Nat.mul p p) 2)) 1 ||
     Nat.beq (Nat.gcd (Nat.mod LQ (Nat.sub (Nat.mul p p) 2)) (Nat.sub (Nat.mul p p) 2)) (Nat.sub (Nat.mul p p) 2))) := by
  unfold tst
  show band _ (@Bool.rec (fun _ => Bool) (Nat.beq (Nat.gcd (Nat.mod LQ (Nat.sub (Nat.mul p p) 2)) (Nat.sub (Nat.mul p p) 2))
    (Nat.sub (Nat.mul p p) 2)) true (Nat.beq (Nat.gcd (Nat.mod LQ (Nat.sub (Nat.mul p p) 2)) (Nat.sub (Nat.mul p p) 2)) 1)) = _
  rw [band_eq]
  cases Nat.beq (Nat.gcd (Nat.mod LQ (Nat.sub (Nat.mul p p) 2)) (Nat.sub (Nat.mul p p) 2)) 1 <;> simp

/-- `tst` passes on good elements. -/
theorem tst_good {LP LQ p : ℕ} (hp : p.Prime) (hq : (Nat.sub (Nat.mul p p) 2).Prime) (hLP : ¬ p ∣ LP) :
    tst LP LQ p = true := by
  rw [tst_eq, Bool.and_eq_true, Bool.or_eq_true, beq_iff, beq_iff, beq_iff]
  refine ⟨?_, ?_⟩
  · show Nat.gcd (LP % p) p = 1
    rw [← Nat.gcd_rec, Nat.gcd_comm]
    exact (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hLP))
  · rcases (Nat.dvd_prime hq).1 (Nat.gcd_dvd_right (Nat.mod LQ (Nat.sub (Nat.mul p p) 2)) (Nat.sub (Nat.mul p p) 2)) with h | h
    · exact Or.inl h
    · exact Or.inr h

/-- `tst` passing: `p` is prime. -/
theorem tst_prime {LP LQ p S : ℕ} (hLP : ∀ m, 1 ≤ m → m < S → m ∣ LP) (h1 : 1 < p) (hS : p < S * S)
    (h : tst LP LQ p = true) : p.Prime := by
  rw [tst_eq, Bool.and_eq_true, beq_iff] at h
  exact prime_of_gcd hLP h1 hS h.1

open Classical in
theorem cntL_eq (ps : List ℕ) (s : Finset ℕ) (hnd : ps.Nodup) (hmem : ∀ p, good p → (p ∈ ps ↔ p ∈ s)) :
    cntL ps = (s.filter good).card := by
  unfold cntL
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (List.Nodup.filter _ hnd)]
  have : (ps.filter (fun x => decide (good x))).toFinset = s.filter good := by
    ext x
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨(hmem x h2).1 h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨(hmem x h2).2 h1, h2⟩
  rw [this]

theorem qq_eq (p : ℕ) : Nat.sub (Nat.mul p p) 2 = p ^ 2 - 2 := by rw [pow_two]; rfl

theorem prodG_flat (w nf : ℕ) (qf vf : ℕ → ℕ) : ∀ (G : List (ℕ × ℕ)) (Es : List (List ℕ)),
    List.Forall₂ (GG w nf qf vf) G Es → prodG G = (Es.flatten.map qf).prod
  | [], [], _ => rfl
  | g :: G, E :: Es, List.Forall₂.cons h1 h2 => by
    rw [prodG_cons, prodG_flat w nf qf vf G Es h2, h1.1, List.flatten_cons, List.map_append, List.prod_append]

/-- The leftover invariant of stage A: `p` prime, `F` certifies `q = p^2 - 2`, the Frobenius test passed,
and the base is a unit modulo every prime factor of `q`. -/
def PA (nb : ℕ) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ 3 ≤ x.1 ∧ x.1 % 2 = 1 ∧ x.1 < 2 ^ nb ∧ Cert (Nat.sub (Nat.mul x.1 x.1) 2) x.2 ∧
    ∀ ℓ, ℓ.Prime → ℓ ∣ Nat.sub (Nat.mul x.1 x.1) 2 → ((nrm x.1 : ℕ) : ZMod ℓ) ≠ 0 ∧
      (bt ℓ x.1 ^ ((x.1 - 1) * (x.1 + 1))).im = 0

end VA

-- ===== VA8 =====

/-! # Stage A on one window: the final step -/

namespace VA
open K PK GN L QuadraticAlgebra BT LP

theorem hf_of_crt {ℓ q Q : ℕ} {x v k : ℕ} (hℓ : ℓ ∣ q) (h : x ≡ bit v k * (Q / q) [MOD q]) :
    ((x : ℕ) : ZMod ℓ) = if v.testBit k then ((Q / q : ℕ) : ZMod ℓ) else 0 := by
  rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 (Nat.ModEq.of_dvd hℓ h), bit]
  cases v.testBit k <;> simp

open Classical in
theorem fin_A {P T L RB LT OB EB LP LQ w g nf nb NS base X S : ℕ} {acc : ℕ × List (ℕ × ℕ)}
    (hL : ∀ m, 1 ≤ m → m < LT → m ∣ L) (hRB : RB ≤ LT * LT)
    (hLP : ∀ m, 1 ≤ m → m < S → m ∣ LP) (hLPp : ∀ p, base ≤ p → p < base + 2048 * NS → p.Prime → ¬ p ∣ LP)
    (hS : base + 2048 * NS ≤ S * S)
    (hw : 0 < w) (hBw : g * 2 ^ (2 * nb * g) < 2 ^ w) (hnfw : nf + 1 ≤ w) (hnf : nf = OB + 2 * EB + 5)
    (hOB : 2048 * NS ≤ 2 ^ OB) (hOB1 : 1 ≤ OB)
    (hsep : 4 * (2048 * NS) ≤ base) (hb3 : 3 ≤ base) (hbe : base % 2 = 0) (hnb : base + 2048 * NS ≤ 2 ^ nb)
    (hX : ∀ p, base ≤ p → p < base + 2048 * NS → good p → X.testBit (p - base) = true)
    (hX17 : ∀ p, base ≤ p → p < base + 2048 * NS → X.testBit (p - base) = true → ¬ 17 ∣ Nat.sub (Nat.mul p p) 2)
    {N Qg Qr c : ℕ} {G : List (ℕ × ℕ)} {ps : List ℕ}
    (hst : St w nf g LP LQ base X NS qq (pk L OB EB base) N Qg Qr c G ps) :
    (kA L RB OB EB w nf nb base (@Bool.rec (fun _ => List (ℕ × ℕ)) ((N, Qg) :: G) G (Nat.beq c 0)) ps acc).1 +
        cnt (kA L RB OB EB w nf nb base (@Bool.rec (fun _ => List (ℕ × ℕ)) ((N, Qg) :: G) G (Nat.beq c 0)) ps acc).2 =
      acc.1 + cnt acc.2 + ((Finset.Ico base (base + 2048 * NS)).filter good).card ∧
    ∀ x ∈ (kA L RB OB EB w nf nb base (@Bool.rec (fun _ => List (ℕ × ℕ)) ((N, Qg) :: G) G (Nat.beq c 0)) ps acc).2,
      x ∈ acc.2 ∨ PA nb x := by
  obtain ⟨hI, hnd, hmem⟩ := hst
  obtain ⟨Es, hps, hF2, hlen⟩ := Inv_fin w nf g qq (pk L OB EB base) hI
  set G' := @Bool.rec (fun _ => List (ℕ × ℕ)) ((N, Qg) :: G) G (Nat.beq c 0) with hG'
  have hwin : ∀ p ∈ ps, base ≤ p ∧ p < base + 2048 * NS ∧ X.testBit (p - base) = true ∧ tst LP LQ p = true :=
    fun p hp => (hmem p).1 hp
  have hBd1 : ∀ e, base ≤ e → e < base + 2048 * NS → Bd (2 * nb) nf qq (pk L OB EB base) e := by
    intro e h1 h2
    have he2 : e * e < 2 ^ (2 * nb) := by
      rw [show 2 * nb = nb + nb by ring, pow_add]
      exact Nat.mul_lt_mul'' (by omega) (by omega)
    have he3 : 9 ≤ e * e := Nat.mul_le_mul (show 3 ≤ e by omega) (show 3 ≤ e by omega)
    refine ⟨?_, ?_, ?_⟩
    · show 0 < e * e - 2; omega
    · show e * e - 2 < _; omega
    · rw [hnf]; exact PL.pk_lt _ _ _ _ _
  have hBd : ∀ e ∈ Es.flatten, Bd (2 * nb) nf qq (pk L OB EB base) e := by
    intro e he; rw [← hps] at he; exact hBd1 e (hwin e he).1 (hwin e he).2.1
  have hcrt := crt w nf g (2 * nb) qq (pk L OB EB base) hw hBw G' Es hF2 hlen hBd 1
  rw [one_mul] at hcrt
  have hQ : kQ G' = prodG G' := prodG_eq G'
  have hQps : kQ G' = (ps.map qq).prod := by rw [hQ, prodG_flat w nf qq (pk L OB EB base) G' Es hF2, hps]
  have hQpos : 0 < kQ G' := by
    rw [hQps]; exact prod_pos qq ps (fun e he => (hBd e (hps ▸ he)).1)
  have hIeq : kI w nf (kQ G') G' = (List.range nf).map (fun k => sG w k (kQ G') G') := I_eq w nf (kQ G') G'
  rw [kA_eq]
  set Q := kQ G' with hQdef
  set I := kI w nf Q G' with hIdef
  rw [← hQ] at hcrt
  have hq4 : ∀ p, 3 ≤ p → p % 2 = 1 → Nat.sub (Nat.mul p p) 2 % 4 = 3 := by
    intro p hp3 hpo
    show (p * p - 2) % 4 = 3
    have h9 : 9 ≤ p * p := Nat.mul_le_mul hp3 hp3
    have : p * p % 4 = 1 := by
      have : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases this with h | h <;> rw [Nat.mul_mod, h]
    omega
  have hel : ∀ p ∈ ps, p.Prime ∧ 3 ≤ p ∧ p % 2 = 1 ∧ p < 2 ^ nb ∧
      ∀ ℓ, ℓ.Prime → ℓ ∣ Nat.sub (Nat.mul p p) 2 → ((nrm p : ℕ) : ZMod ℓ) ≠ 0 ∧
        LF ℓ EB L p (kD OB EB I) (gs Q (kV3 Q OB EB nb base I)).2 (kV1 Q OB EB nb base I).2
          (kV2 Q OB EB nb base I).2 (kV3 Q OB EB nb base I).2 ((Q / qq p : ℕ) : ZMod ℓ) := by
    intro p hp
    obtain ⟨h1, h2, h3, h4⟩ := hwin p hp
    have hpr : p.Prime := tst_prime hLP (by omega) (by omega) h4
    have hpo : p % 2 = 1 := by
      rcases hpr.eq_two_or_odd with h | h
      · omega
      · exact h
    refine ⟨hpr, by omega, hpo, by omega, fun ℓ hℓ hd => ⟨nrm_ne (by omega) hℓ hd (hX17 p h1 h2 h3), ?_⟩⟩
    have hH : Hyp ℓ Q OB EB nf base p L I ((Q / qq p : ℕ) : ZMod ℓ) (fun k => sG w k Q G') :=
      ⟨dvd_trans hd (hQps ▸ List.dvd_prod (List.mem_map_of_mem hp)), hQpos, hIeq, hnf,
       fun k hk => hf_of_crt hd (hcrt p (hps ▸ hp) k hk)⟩
    exact LF_of_Hyp hH h1 (by omega) (by omega) (by omega) hbe hpo (by omega) hOB1
  have hcount := vA_count L RB EB (kD OB EB I) (gs Q (kV3 Q OB EB nb base I)).2 (kV1 Q OB EB nb base I).2
    (kV2 Q OB EB nb base I).2 (kV3 Q OB EB nb base I).2 (PA nb) acc ps (fun p hp => by
      obtain ⟨hpr, hp3, hpo, hpn, hℓ⟩ := hel p hp
      have hLF : ∀ ℓ, ℓ.Prime → ℓ ∣ Nat.sub (Nat.mul p p) 2 → ((nrm p : ℕ) : ZMod ℓ) ≠ 0 ∧
          ∃ c, LF ℓ EB L p (kD OB EB I) (gs Q (kV3 Q OB EB nb base I)).2 (kV1 Q OB EB nb base I).2
            (kV2 Q OB EB nb base I).2 (kV3 Q OB EB nb base I).2 c :=
        fun ℓ h1 h2 => ⟨(hℓ ℓ h1 h2).1, _, (hℓ ℓ h1 h2).2⟩
      refine ⟨fun h0 hg => ?_, fun h0 hk => ?_, fun h0 => ?_⟩
      · have hq : (Nat.sub (Nat.mul p p) 2).Prime := by rw [qq_eq]; exact hg.2
        refine ckA_ne_zero (by omega) hq (hq4 p hp3 hpo) ?_ (hℓ _ hq dvd_rfl).2 h0
        -- the CRT scalar is a unit modulo `q`
        classical
        have hqpos : 0 < qq p := (hBd p (hps ▸ hp)).1
        have e := List.prod_map_erase qq hp
        have hQe : Q / qq p = ((ps.erase p).map qq).prod := by
          rw [hQps, ← e, Nat.mul_div_cancel_left _ hqpos]
        rw [hQe, Ne, ZMod.natCast_eq_zero_iff]
        intro hdv
        obtain ⟨a, ha, hda⟩ := (Prime.dvd_prod_iff (Nat.Prime.prime hq)).1 hdv
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
        obtain ⟨hbp, hbm⟩ := (List.Nodup.mem_erase_iff hnd).1 hb
        obtain ⟨hb1, hb2, _, _⟩ := hwin b hbm
        obtain ⟨hp1, hp2, _, _⟩ := hwin p hp
        exact sep (W := 2048 * NS) (Ne.symm hbp) (by omega) (by omega) (by omega) hda
      · obtain ⟨hc, _⟩ := ckA_sound hL hRB hp3 hpo hLF h0
        exact ⟨hpr, by rw [← qq_eq]; exact cok_sound (hq4 p hp3 hpo) hc hk⟩
      · obtain ⟨hc, hE⟩ := ckA_sound hL hRB hp3 hpo hLF h0
        exact ⟨hpr, hp3, hpo, hpn, hc, fun ℓ h1 h2 => ⟨(hℓ ℓ h1 h2).1, hE ℓ h1 h2⟩⟩)
  obtain ⟨hc1, hc2⟩ := hcount
  refine ⟨?_, hc2⟩
  rw [hc1, cntL_eq ps _ hnd (fun p hg => ?_)]
  rw [hmem p, Finset.mem_Ico]
  constructor
  · rintro ⟨h1, h2, _, _⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2, hX p h1 h2 hg, tst_good hg.1 (by rw [qq_eq]; exact hg.2) (hLPp p h1 h2 hg.1)⟩

end VA

-- ===== VA9 =====

/-! # Stage A on one window: the whole window -/

namespace VA
open K PK GN L QuadraticAlgebra BT LP

open Classical in
theorem win_A {P T L RB LT OB EB LP LQ w g nf nb NS base X S : ℕ} (acc : ℕ × List (ℕ × ℕ))
    (hT : ∀ j < 2048, Nat.land (Nat.shiftRight T (Nat.mul 11 (Nat.mod (2 ^ j) P))) 2047 = j)
    (hL : ∀ m, 1 ≤ m → m < LT → m ∣ L) (hRB : RB ≤ LT * LT)
    (hLP : ∀ m, 1 ≤ m → m < S → m ∣ LP) (hLPp : ∀ p, base ≤ p → p < base + 2048 * NS → p.Prime → ¬ p ∣ LP)
    (hS : base + 2048 * NS ≤ S * S) (hg : 0 < g)
    (hw : 0 < w) (hBw : g * 2 ^ (2 * nb * g) < 2 ^ w) (hnfw : nf + 1 ≤ w) (hnf : nf = OB + 2 * EB + 5)
    (hOB : 2048 * NS ≤ 2 ^ OB) (hOB1 : 1 ≤ OB)
    (hsep : 4 * (2048 * NS) ≤ base) (hb3 : 3 ≤ base) (hbe : base % 2 = 0) (hnb : base + 2048 * NS ≤ 2 ^ nb)
    (hX : ∀ p, base ≤ p → p < base + 2048 * NS → good p → X.testBit (p - base) = true)
    (hX17 : ∀ p, base ≤ p → p < base + 2048 * NS → X.testBit (p - base) = true → ¬ 17 ∣ Nat.sub (Nat.mul p p) 2) :
    (ol P T L RB OB EB LP LQ w (C1 nf w) (C2 nf w) g nf nb base X acc NS 0 0 1 (C2 nf w) 0 [] []).1 +
        cnt (ol P T L RB OB EB LP LQ w (C1 nf w) (C2 nf w) g nf nb base X acc NS 0 0 1 (C2 nf w) 0 [] []).2 =
      acc.1 + cnt acc.2 + ((Finset.Ico base (base + 2048 * NS)).filter good).card ∧
    ∀ x ∈ (ol P T L RB OB EB LP LQ w (C1 nf w) (C2 nf w) g nf nb base X acc NS 0 0 1 (C2 nf w) 0 [] []).2,
      x ∈ acc.2 ∨ PA nb x := by
  have hBd1 : ∀ e, base ≤ e → e < base + 2048 * NS → Bd (2 * nb) nf qq (pk L OB EB base) e := by
    intro e h1 h2
    have he2 : e * e < 2 ^ (2 * nb) := by
      rw [show 2 * nb = nb + nb by ring, pow_add]
      exact Nat.mul_lt_mul'' (by omega) (by omega)
    have he3 : 9 ≤ e * e := Nat.mul_le_mul (show 3 ≤ e by omega) (show 3 ≤ e by omega)
    refine ⟨?_, ?_, ?_⟩
    · show 0 < e * e - 2; omega
    · show e * e - 2 < _; omega
    · rw [hnf]; exact PL.pk_lt _ _ _ _ _
  refine ol_inv P T L RB OB EB LP LQ w g nf nb base X (2 * nb) acc NS
    (fun r => r.1 + cnt r.2 = acc.1 + cnt acc.2 + ((Finset.Ico base (base + 2048 * NS)).filter good).card ∧
      ∀ x ∈ r.2, x ∈ acc.2 ∨ PA nb x) hT hw hBw hnfw hBd1
    (fun N Qg Qr c G ps hst => fin_A (P := P) (T := T) hL hRB hLP hLPp hS hw hBw hnfw hnf hOB hOB1 hsep hb3 hbe hnb hX hX17 hst)
    NS 0 0 1 (C2 nf w) 0 [] [] (by omega) ⟨Inv_init w nf g qq (pk L OB EB base) hg, List.nodup_nil, ?_⟩
  intro p
  simp only [List.not_mem_nil, false_iff, Nat.mul_zero, Nat.add_zero]
  omega

end VA

-- ===== VB1 =====

/-! # Stage B: the group build `bB` -/

namespace VB
open K PK GN L QuadraticAlgebra BT LP VA

def vfB (NB XB : ℕ) (ch : ℕ → ℕ × ℕ) (p : ℕ) : ℕ := pkB NB XB p (ch p).1 (ch p).2
def ext (ch : ℕ → ℕ × ℕ) (e : ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ := (e.1, e.2, (ch e.1).1, (ch e.1).2)

theorem bB_nil (NB XB : ℕ) (ch : ℕ → ℕ × ℕ) (w c1 c2 g N Qg Qr c : ℕ) (G : List (ℕ × ℕ))
    (es : List (ℕ × ℕ × ℕ × ℕ)) :
    bB NB XB ch w c1 c2 g [] N Qg Qr c G es = (@Bool.rec (fun _ => List (ℕ × ℕ)) ((N, Qg) :: G) G (Nat.beq c 0), es) := rfl

theorem bB_cons (NB XB : ℕ) (ch : ℕ → ℕ × ℕ) (w c1 c2 g : ℕ) (e : ℕ × ℕ) (l : List (ℕ × ℕ)) (N Qg Qr c : ℕ)
    (G : List (ℕ × ℕ)) (es : List (ℕ × ℕ × ℕ × ℕ)) :
    bB NB XB ch w c1 c2 g (e :: l) N Qg Qr c G es =
      @Bool.rec (fun _ => List (ℕ × ℕ) × List (ℕ × ℕ × ℕ × ℕ))
        (bB NB XB ch w c1 c2 g l
          (Nat.add (Nat.mul N (qq e.1)) (Nat.land Qr (Nat.sub (Nat.shiftLeft (Nat.land (Nat.mul (vfB NB XB ch e.1) c1) c2) w)
            (Nat.land (Nat.mul (vfB NB XB ch e.1) c1) c2))))
          (Nat.mul Qg (qq e.1)) (Nat.mul Qr (qq e.1)) (Nat.add c 1) G (ext ch e :: es))
        (bB NB XB ch w c1 c2 g l 0 1 c2 0
          ((Nat.add (Nat.mul N (qq e.1)) (Nat.land Qr (Nat.sub (Nat.shiftLeft (Nat.land (Nat.mul (vfB NB XB ch e.1) c1) c2) w)
            (Nat.land (Nat.mul (vfB NB XB ch e.1) c1) c2))), Nat.mul Qg (qq e.1)) :: G) (ext ch e :: es))
        (Nat.beq (Nat.add c 1) g) := rfl

theorem bB_inv (NB XB : ℕ) (ch : ℕ → ℕ × ℕ) (w g nf B : ℕ)
    (hw : 0 < w) (hBw : g * 2 ^ (B * g) < 2 ^ w) (hnfw : nf + 1 ≤ w) :
    ∀ (l : List (ℕ × ℕ)) (N Qg Qr c : ℕ) (G : List (ℕ × ℕ)) (es : List (ℕ × ℕ × ℕ × ℕ)),
      Inv w nf g qq (vfB NB XB ch) N Qg Qr c G (es.map Prod.fst) →
      (∀ x ∈ es, Bd B nf qq (vfB NB XB ch) x.1) → (∀ e ∈ l, Bd B nf qq (vfB NB XB ch) e.1) →
      (∃ Es, ((bB NB XB ch w (C1 nf w) (C2 nf w) g l N Qg Qr c G es).2.map Prod.fst) = Es.flatten ∧
        List.Forall₂ (GG w nf qq (vfB NB XB ch)) (bB NB XB ch w (C1 nf w) (C2 nf w) g l N Qg Qr c G es).1 Es ∧
        ∀ E ∈ Es, E.length ≤ g) ∧
      (bB NB XB ch w (C1 nf w) (C2 nf w) g l N Qg Qr c G es).2 = (l.map (ext ch)).reverse ++ es := by
  intro l
  induction l with
  | nil =>
    intro N Qg Qr c G es hI _ _
    rw [bB_nil]
    exact ⟨Inv_fin w nf g qq (vfB NB XB ch) hI, by simp⟩
  | cons e l ih =>
    intro N Qg Qr c G es hI hes hl
    have hps : ∀ x ∈ es.map Prod.fst, Bd B nf qq (vfB NB XB ch) x := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact hes y hy
    have hp := hl e (List.mem_cons_self ..)
    have hst := Inv_step w nf g B qq (vfB NB XB ch) hw hBw hnfw hps hp hI
    have hes' : ∀ x ∈ ext ch e :: es, Bd B nf qq (vfB NB XB ch) x.1 := by
      intro x hx
      rcases List.mem_cons.1 hx with h | h
      · rw [h]; exact hp
      · exact hes x h
    have hl' : ∀ x ∈ l, Bd B nf qq (vfB NB XB ch) x.1 := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hmap : (ext ch e :: es).map Prod.fst = e.1 :: es.map Prod.fst := rfl
    have hrev : (List.map (ext ch) (e :: l)).reverse ++ es = (l.map (ext ch)).reverse ++ (ext ch e :: es) := by
      simp
    rw [bB_cons, hrev]
    cases hb : Nat.beq (Nat.add c 1) g
    · have hne : c + 1 ≠ g := fun h => by
        have : Nat.beq (Nat.add c 1) g = true := by rw [show Nat.add c 1 = c + 1 from rfl, h]; exact Nat.beq_refl g
        rw [hb] at this; exact Bool.false_ne_true this
      exact ih _ _ _ _ _ _ (by rw [hmap]; exact hst.2 hne) hes' hl'
    · have heq : c + 1 = g := (VA.beq_iff _ _).1 hb
      exact ih _ _ _ _ _ _ (by rw [hmap]; exact hst.1 heq) hes' hl'

end VB

-- ===== VB2 =====

/-! # Stage B: layout of `pkB` and the ladders modulo `ℓ` -/

namespace VB
open K PK GN L QuadraticAlgebra BT LP VA PL


theorem pkB_eq (NB XB p ra rb : ℕ) :
    pkB NB XB p ra rb = fld (Nat.sub p 1) NB + 2 ^ NB * (fld (sxe p ra) XB + 2 ^ XB * (fld (sxe p rb) XB +
      2 ^ XB * (fld (sel (Nat.sub (Nat.mul p p) 2)) 4 + 2 ^ 4 * (1 + 2 ^ 1 * (fld (sid p ra) 1 + 2 ^ 1 * fld (sid p rb) 1))))) := by
  show _ + (_ <<< NB + (_ <<< (NB + XB) + (_ <<< (NB + 2 * XB) + (pw (NB + 2 * XB + 4) +
    (_ <<< (NB + 2 * XB + 5) + _ <<< (NB + 2 * XB + 6)))))) = _
  simp only [Nat.shiftLeft_eq, pw_eq]
  ring

theorem testBit_pkB (NB XB p ra rb k : ℕ) :
    (pkB NB XB p ra rb).testBit k =
      if k < NB then (Nat.sub p 1).testBit k
      else if k < NB + XB then (sxe p ra).testBit (k - NB)
      else if k < NB + 2 * XB then (sxe p rb).testBit (k - NB - XB)
      else if k < NB + 2 * XB + 4 then (sel (Nat.sub (Nat.mul p p) 2)).testBit (k - NB - 2 * XB)
      else if k = NB + 2 * XB + 4 then true
      else if k = NB + 2 * XB + 5 then (sid p ra).testBit 0
      else if k = NB + 2 * XB + 6 then (sid p rb).testBit 0
      else false := by
  rw [pkB_eq, tb_nest _ (fld_lt _ _)]
  by_cases h1 : k < NB
  · rw [if_pos h1, if_pos h1, testBit_fld]; simp [h1]
  rw [if_neg h1, if_neg h1, tb_nest _ (fld_lt _ _)]
  by_cases h2 : k < NB + XB
  · rw [if_pos (by omega), if_pos h2, testBit_fld]; simp [show k - NB < XB by omega]
  rw [if_neg (by omega), if_neg h2, tb_nest _ (fld_lt _ _)]
  by_cases h3 : k < NB + 2 * XB
  · rw [if_pos (by omega), if_pos h3, testBit_fld]; simp [show k - NB - XB < XB by omega]
  rw [if_neg (by omega), if_neg h3, tb_nest _ (fld_lt _ _)]
  by_cases h4 : k < NB + 2 * XB + 4
  · rw [if_pos (by omega), if_pos h4, testBit_fld, show k - NB - XB - XB = k - NB - 2 * XB by omega]
    simp [show k - NB - 2 * XB < 4 by omega]
  rw [if_neg (by omega), if_neg h4, tb_nest _ (show 1 < 2 ^ 1 by norm_num)]
  by_cases h5 : k = NB + 2 * XB + 4
  · rw [if_pos (by omega), if_pos h5, testBit_one']; simp; omega
  rw [if_neg (by omega), if_neg h5, tb_nest _ (fld_lt _ _)]
  by_cases h6 : k = NB + 2 * XB + 5
  · rw [if_pos (by omega), if_pos h6, testBit_fld, show k - NB - XB - XB - 4 - 1 = 0 by omega]; simp
  rw [if_neg (by omega), if_neg h6, testBit_fld]
  by_cases h7 : k = NB + 2 * XB + 6
  · rw [if_pos h7, show k - NB - XB - XB - 4 - 1 - 1 = 0 by omega]; simp
  rw [if_neg h7]
  have : ¬ (k - NB - XB - XB - 4 - 1 - 1 < 1) := by omega
  simp [this]

theorem pkB_lt (NB XB p ra rb : ℕ) : pkB NB XB p ra rb < 2 ^ (NB + 2 * XB + 7) := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_pkB]
  simp [show ¬ i < NB by omega, show ¬ i < NB + XB by omega, show ¬ i < NB + 2 * XB by omega,
    show ¬ i < NB + 2 * XB + 4 by omega, show i ≠ NB + 2 * XB + 4 by omega, show i ≠ NB + 2 * XB + 5 by omega,
    show i ≠ NB + 2 * XB + 6 by omega]

/-! ### The quantities of `sB` -/

def kYmB (Q NB XB : ℕ) (I : List ℕ) : ℕ × ℕ := mpw Q (Nat.mul Q Q) (kD NB XB I) (kB0 Q NB XB I) (List.take NB I)
def kYpB (Q NB XB : ℕ) (I : List ℕ) : ℕ × ℕ := gm Q (Nat.mul Q Q) (kYmB Q NB XB I) (gs Q (kB0 Q NB XB I))
def kYaB (Q NB XB : ℕ) (I : List ℕ) : ℕ × ℕ :=
  msel Q (kD NB XB I) (List.getD (kLs NB XB I) 5 0) (kYmB Q NB XB I) (kYpB Q NB XB I)
def kYbB (Q NB XB : ℕ) (I : List ℕ) : ℕ × ℕ :=
  msel Q (kD NB XB I) (List.getD (kLs NB XB I) 6 0) (kYmB Q NB XB I) (kYpB Q NB XB I)
def kVaB (Q NB XB : ℕ) (I : List ℕ) : ℕ × ℕ :=
  mpw Q (Nat.mul Q Q) (kD NB XB I) (kYaB Q NB XB I) (List.take XB (List.drop NB I))
def kVbB (Q NB XB : ℕ) (I : List ℕ) : ℕ × ℕ :=
  mpw Q (Nat.mul Q Q) (kD NB XB I) (kYbB Q NB XB I) (List.take XB (List.drop (Nat.add NB XB) I))

theorem sB_eq (NB XB : ℕ) (ch : ℕ → ℕ × ℕ) (w c1 c2 g nf : ℕ) (acc : ℕ × List (ℕ × ℕ)) :
    sB NB XB ch w c1 c2 g nf acc =
      vB XB (kVaB (kQ (bB NB XB ch w c1 c2 g acc.2 0 1 c2 0 [] []).1) NB XB
          (kI w nf (kQ (bB NB XB ch w c1 c2 g acc.2 0 1 c2 0 [] []).1) (bB NB XB ch w c1 c2 g acc.2 0 1 c2 0 [] []).1)).2
        (kVbB (kQ (bB NB XB ch w c1 c2 g acc.2 0 1 c2 0 [] []).1) NB XB
          (kI w nf (kQ (bB NB XB ch w c1 c2 g acc.2 0 1 c2 0 [] []).1) (bB NB XB ch w c1 c2 g acc.2 0 1 c2 0 [] []).1)).2
        (bB NB XB ch w c1 c2 g acc.2 0 1 c2 0 [] []).2 (acc.1, []) := rfl

/-- The data of one stage B element, read modulo `ℓ`. -/
structure HypB (ℓ Q NB XB nf p ra rb : ℕ) (I : List ℕ) (c : ZMod ℓ) (f : ℕ → ℕ) : Prop where
  hℓ : ℓ ∣ Q
  hQ : 0 < Q
  hI : I = (List.range nf).map f
  hnf : nf = NB + 2 * XB + 7
  hf : ∀ k < nf, ((f k : ℕ) : ZMod ℓ) = if (pkB NB XB p ra rb).testBit k then c else 0

variable {ℓ Q NB XB nf p ra rb : ℕ} {I : List ℕ} {c : ZMod ℓ} {f : ℕ → ℕ}

theorem HypB.ls (h : HypB ℓ Q NB XB nf p ra rb I c f) (i : ℕ) (hi : i < 7) :
    List.getD (kLs NB XB I) i 0 = f (NB + 2 * XB + i) := by
  rw [kLs, h.hI, show Nat.add NB (Nat.mul 2 XB) = NB + 2 * XB from rfl, drop_rm f _ _ (by rw [h.hnf]; omega),
    getD_rm _ (by rw [h.hnf]; omega)]

theorem HypB.D (h : HypB ℓ Q NB XB nf p ra rb I c f) : ((kD NB XB I : ℕ) : ZMod ℓ) = c := by
  have hb : (pkB NB XB p ra rb).testBit (NB + 2 * XB + 4) = true := by
    rw [testBit_pkB, if_neg (show ¬ NB + 2 * XB + 4 < NB by omega), if_neg (show ¬ NB + 2 * XB + 4 < NB + XB by omega),
      if_neg (show ¬ NB + 2 * XB + 4 < NB + 2 * XB by omega), if_neg (show ¬ NB + 2 * XB + 4 < NB + 2 * XB + 4 by omega),
      if_pos rfl]
  rw [kD, h.ls 4 (by norm_num), h.hf _ (by rw [h.hnf]; omega), hb]; rfl

theorem HypB.sbit (h : HypB ℓ Q NB XB nf p ra rb I c f) (i : ℕ) (hi : i < 4) :
    ((List.getD (kLs NB XB I) i 0 : ℕ) : ZMod ℓ) = if (sel (Nat.sub (Nat.mul p p) 2)).testBit i then c else 0 := by
  have hb : (pkB NB XB p ra rb).testBit (NB + 2 * XB + i) = (sel (Nat.sub (Nat.mul p p) 2)).testBit i := by
    rw [testBit_pkB, if_neg (show ¬ NB + 2 * XB + i < NB by omega), if_neg (show ¬ NB + 2 * XB + i < NB + XB by omega),
      if_neg (show ¬ NB + 2 * XB + i < NB + 2 * XB by omega), if_pos (show NB + 2 * XB + i < NB + 2 * XB + 4 by omega),
      show NB + 2 * XB + i - NB - 2 * XB = i by omega]
  rw [h.ls i (by omega), h.hf _ (by rw [h.hnf]; omega), hb]

theorem HypB.sm (h : HypB ℓ Q NB XB nf p ra rb I c f) :
    ((List.getD (kLs NB XB I) 5 0 : ℕ) : ZMod ℓ) = (if (sid p ra).testBit 0 then c else 0) ∧
    ((List.getD (kLs NB XB I) 6 0 : ℕ) : ZMod ℓ) = (if (sid p rb).testBit 0 then c else 0) := by
  have hb5 : (pkB NB XB p ra rb).testBit (NB + 2 * XB + 5) = (sid p ra).testBit 0 := by
    rw [testBit_pkB, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
  have hb6 : (pkB NB XB p ra rb).testBit (NB + 2 * XB + 6) = (sid p rb).testBit 0 := by
    rw [testBit_pkB, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_pos rfl]
  exact ⟨by rw [h.ls 5 (by norm_num), h.hf _ (by rw [h.hnf]; omega), hb5],
    by rw [h.ls 6 (by norm_num), h.hf _ (by rw [h.hnf]; omega), hb6]⟩

theorem HypB.B0 (h : HypB ℓ Q NB XB nf p ra rb I c f) : Sc c (φ ℓ (kB0 Q NB XB I)) (bt ℓ p) := by
  have hQQ : Nat.mul Q Q = Q * Q := rfl
  have m := fun (i : ℕ) (hi : i < 4) => h.sbit i hi
  unfold kB0
  rw [φ_gm h.hℓ hQQ (gm_rd h.hQ _ _) (gm_rd h.hQ _ _), φ_gm h.hℓ hQQ (mfac_rd h.hQ _ _ _ _) (mfac_rd h.hQ _ _ _ _),
    φ_gm h.hℓ hQQ (mfac_rd h.hQ _ _ _ _) (mfac_rd h.hQ _ _ _ _),
    φ_mfac h.hℓ (by norm_num) _ h.D (m 0 (by norm_num)), φ_mfac h.hℓ (by norm_num) _ h.D (m 1 (by norm_num)),
    φ_mfac h.hℓ (by norm_num) _ h.D (m 2 (by norm_num)), φ_mfac h.hℓ (by norm_num) _ h.D (m 3 (by norm_num))]
  refine ⟨4, ?_⟩
  rcases PL.sel_cases (Nat.sub (Nat.mul p p) 2) with hs | hs | hs | hs <;> simp only [bt] <;> rw [hs] <;>
    simp +decide [PL.ab] <;> ring

theorem HypB.fld (h : HypB ℓ Q NB XB nf p ra rb I c f) (g : ℕ → Bool) (o n : ℕ) (hon : o + n ≤ nf)
    (hg : ∀ k < n, (pkB NB XB p ra rb).testBit (o + k) = g k) :
    List.Forall₂ (fun (m : ℕ) (s : Bool) => (m : ZMod ℓ) = if s then c else 0)
      ((List.range n).map (fun k => f (o + k))) ((List.range n).map g) :=
  forall2_rm _ _ n (fun k hk => by rw [h.hf _ (by omega), hg k hk])

theorem kB0_rdB (hQ : 0 < Q) (I : List ℕ) : Rd Q (kB0 Q NB XB I) := gm_rd hQ _ _
theorem kYmB_rd (hQ : 0 < Q) (I : List ℕ) : Rd Q (kYmB Q NB XB I) := mpw_rd hQ _ _ _ _
theorem kYpB_rd (hQ : 0 < Q) (I : List ℕ) : Rd Q (kYpB Q NB XB I) := gm_rd hQ _ _
theorem kYaB_rd (hQ : 0 < Q) (I : List ℕ) : Rd Q (kYaB Q NB XB I) := msel_rd hQ _ _ _ _
theorem kYbB_rd (hQ : 0 < Q) (I : List ℕ) : Rd Q (kYbB Q NB XB I) := msel_rd hQ _ _ _ _

theorem HypB.Ym (h : HypB ℓ Q NB XB nf p ra rb I c f) (hp : p - 1 < 2 ^ NB) :
    Sc c (φ ℓ (kYmB Q NB XB I)) (bt ℓ p ^ (p - 1)) := by
  have hQQ : Nat.mul Q Q = Q * Q := rfl
  have hd : List.take NB I = (List.range NB).map (fun k => f (0 + k)) := by
    rw [h.hI, take_rm f (by rw [h.hnf]; omega)]; simp
  have hF : List.Forall₂ (fun (m : ℕ) (s : Bool) => (m : ZMod ℓ) = if s then c else 0) (List.take NB I)
      ((List.range NB).map (Nat.sub p 1).testBit) := by
    rw [hd]
    exact h.fld _ 0 NB (by rw [h.hnf]; omega) (fun k hk => by rw [testBit_pkB, if_pos (by omega), Nat.zero_add])
  unfold kYmB
  rw [φ_mpw h.hℓ h.hQ hQQ (kB0_rdB h.hQ _) h.D hF, show Nat.sub p 1 = p - 1 from rfl, bv_rm _ _ hp]
  exact Sc_Cmul _ (Sc_pow h.B0 _)

theorem HypB.Yp (h : HypB ℓ Q NB XB nf p ra rb I c f) (hp : p - 1 < 2 ^ NB) (h1 : 1 ≤ p) :
    Sc c (φ ℓ (kYpB Q NB XB I)) (bt ℓ p ^ (p + 1)) := by
  have hQQ : Nat.mul Q Q = Q * Q := rfl
  unfold kYpB
  rw [φ_gm h.hℓ hQQ (kYmB_rd h.hQ _) (gs_rd h.hQ _), φ_gs h.hℓ (kB0_rdB h.hQ _)]
  refine Sc_congr (Sc_mul (h.Ym hp) (Sc_pow h.B0 2)) ?_
  rw [← pow_add]; congr 1; omega

theorem Sc_ite {s : Bool} {X Y X' Y' : A ℓ} (hX : Sc c X X') (hY : Sc c Y Y') :
    Sc c (QuadraticAlgebra.C c * (if s then X else Y)) (if s then X' else Y') := by
  cases s
  · simpa using Sc_Cmul 1 hY
  · simpa using Sc_Cmul 1 hX

theorem HypB.Ya (h : HypB ℓ Q NB XB nf p ra rb I c f) (hp : p - 1 < 2 ^ NB) (h1 : 1 ≤ p) :
    Sc c (φ ℓ (kYaB Q NB XB I)) (if (sid p ra).testBit 0 then bt ℓ p ^ (p - 1) else bt ℓ p ^ (p + 1)) := by
  unfold kYaB
  rw [φ_msel h.hℓ (kYmB_rd h.hQ _) (kYpB_rd h.hQ _) _ h.D h.sm.1]
  exact Sc_ite (h.Ym hp) (h.Yp hp h1)

theorem HypB.Yb (h : HypB ℓ Q NB XB nf p ra rb I c f) (hp : p - 1 < 2 ^ NB) (h1 : 1 ≤ p) :
    Sc c (φ ℓ (kYbB Q NB XB I)) (if (sid p rb).testBit 0 then bt ℓ p ^ (p - 1) else bt ℓ p ^ (p + 1)) := by
  unfold kYbB
  rw [φ_msel h.hℓ (kYmB_rd h.hQ _) (kYpB_rd h.hQ _) _ h.D h.sm.2]
  exact Sc_ite (h.Ym hp) (h.Yp hp h1)

theorem HypB.Va (h : HypB ℓ Q NB XB nf p ra rb I c f) (hp : p - 1 < 2 ^ NB) (h1 : 1 ≤ p) (he : sxe p ra < 2 ^ XB) :
    Sc c (φ ℓ (kVaB Q NB XB I))
      ((if (sid p ra).testBit 0 then bt ℓ p ^ (p - 1) else bt ℓ p ^ (p + 1)) ^ sxe p ra) := by
  have hQQ : Nat.mul Q Q = Q * Q := rfl
  have hd : List.take XB (List.drop NB I) = (List.range XB).map (fun k => f (NB + k)) := by
    rw [h.hI, drop_rm _ NB nf (by rw [h.hnf]; omega), take_rm _ (by rw [h.hnf]; omega)]
  have hF : List.Forall₂ (fun (m : ℕ) (s : Bool) => (m : ZMod ℓ) = if s then c else 0) (List.take XB (List.drop NB I))
      ((List.range XB).map (sxe p ra).testBit) := by
    rw [hd]
    exact h.fld _ NB XB (by rw [h.hnf]; omega) (fun k hk => by
      rw [testBit_pkB, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left])
  unfold kVaB
  rw [φ_mpw h.hℓ h.hQ hQQ (kYaB_rd h.hQ _) h.D hF, bv_rm _ _ he]
  exact Sc_Cmul _ (Sc_pow (h.Ya hp h1) _)

theorem HypB.Vb (h : HypB ℓ Q NB XB nf p ra rb I c f) (hp : p - 1 < 2 ^ NB) (h1 : 1 ≤ p) (he : sxe p rb < 2 ^ XB) :
    Sc c (φ ℓ (kVbB Q NB XB I))
      ((if (sid p rb).testBit 0 then bt ℓ p ^ (p - 1) else bt ℓ p ^ (p + 1)) ^ sxe p rb) := by
  have hQQ : Nat.mul Q Q = Q * Q := rfl
  have hd : List.take XB (List.drop (Nat.add NB XB) I) = (List.range XB).map (fun k => f (NB + XB + k)) := by
    rw [h.hI, show Nat.add NB XB = NB + XB from rfl, drop_rm _ (NB + XB) nf (by rw [h.hnf]; omega),
      take_rm _ (by rw [h.hnf]; omega)]
  have hF : List.Forall₂ (fun (m : ℕ) (s : Bool) => (m : ZMod ℓ) = if s then c else 0)
      (List.take XB (List.drop (Nat.add NB XB) I)) ((List.range XB).map (sxe p rb).testBit) := by
    rw [hd]
    exact h.fld _ (NB + XB) XB (by rw [h.hnf]; omega) (fun k hk => by
      rw [testBit_pkB, if_neg (by omega), if_neg (by omega), if_pos (by omega), show NB + XB + k - NB - XB = k by omega])
  unfold kVbB
  rw [φ_mpw h.hℓ h.hQ hQQ (kYbB_rd h.hQ _) h.D hF, bv_rm _ _ he]
  exact Sc_Cmul _ (Sc_pow (h.Yb hp h1) _)

end VB

-- ===== VB3 =====

/-! # Stage B: slots and the verdict pass `vB` -/

namespace VB
open K PK GN L QuadraticAlgebra BT LP VA PL

theorem cert_lcm {q F G : ℕ} (hF : Cert q F) (hG : Cert q G) : Cert q (Nat.lcm F G) := by
  intro ℓ hℓ hd
  exact ⟨fun h => Nat.lcm_dvd ((hF ℓ hℓ hd).1 h) ((hG ℓ hℓ hd).1 h),
    fun h => Nat.lcm_dvd ((hF ℓ hℓ hd).2 h) ((hG ℓ hℓ hd).2 h)⟩

theorem vpr_sound (hM : ∀ m, 1 ≤ m → m < 182 → m ∣ MS)
    (hPM : ∀ r < 182, Nat.land (Nat.shiftRight PS r) 1 = 1 → r.Prime) {r : ℕ} (h : vpr r = true) : r.Prime := by
  unfold vpr at h
  rw [bool_rec_eq] at h
  split_ifs at h with hr
  · exact hPM r ((blt_iff _ _).1 hr) ((beq_iff _ _).1 h)
  · simp only [band_eq, Bool.and_eq_true, blt_iff, beq_iff] at h
    have hr' : ¬ r < 182 := fun h' => hr ((blt_iff _ _).2 h')
    exact prime_of_gcd hM (by omega) (by omega) h.2

def fB (XB V p r : ℕ) : ℕ :=
  @Bool.rec (fun _ => ℕ) 1 r (band (vsl XB p r) (Nat.beq (Nat.gcd (Nat.mod V (Nat.sub (Nat.mul p p) 2)) (Nat.sub (Nat.mul p p) 2)) 1))

theorem slotB {ℓ XB p r V : ℕ} [hℓ : Fact ℓ.Prime] {c : ZMod ℓ} (hM : ∀ m, 1 ≤ m → m < 182 → m ∣ MS)
    (hPM : ∀ r < 182, Nat.land (Nat.shiftRight PS r) 1 = 1 → r.Prime)
    (hq : ℓ ∣ Nat.sub (Nat.mul p p) 2) (h2 : ℓ ≠ 2) (hn : ((nrm p : ℕ) : ZMod ℓ) ≠ 0)
    (hE : (bt ℓ p ^ ((p - 1) * (p + 1))).im = 0)
    (hV : sxe p r < 2 ^ XB → ∃ m : ℕ, (V : ZMod ℓ) =
      c ^ m * ((if (sid p r).testBit 0 then bt ℓ p ^ (p - 1) else bt ℓ p ^ (p + 1)) ^ sxe p r).im) :
    fB XB V p r ∣ orderOf (γ ℓ (PL.ab (sel (Nat.sub (Nat.mul p p) 2))).1 (PL.ab (sel (Nat.sub (Nat.mul p p) 2))).2) := by
  unfold fB
  rw [bool_rec_eq]
  split_ifs with hc
  swap; · exact one_dvd _
  simp only [band_eq, Bool.and_eq_true, beq_iff] at hc
  obtain ⟨hv, hg⟩ := hc
  unfold vsl at hv
  simp only [band_eq, Bool.and_eq_true, blt_iff] at hv
  obtain ⟨hpr, hside, hxe⟩ := hv
  have hrp := vpr_sound hM hPM hpr
  have hr1 : Nat.beq r 1 = false := by
    cases h : Nat.beq r 1
    · rfl
    · exact absurd ((beq_iff _ _).1 h) hrp.one_lt.ne'
  rw [pw_eq] at hxe
  have hne := im_ne_of (hV hxe) (ne_zero_of_gcd hℓ.out hq hg)
  cases hs : Nat.beq (Nat.mod (Nat.add p 1) r) 0
  · have hsid : (sid p r).testBit 0 = false := by unfold sid; rw [hs]; rfl
    have hsxe : sxe p r = (p - 1) / r := by unfold sxe; rw [hr1, hs]; rfl
    rw [hs] at hside
    have hdv : r ∣ p - 1 := Nat.dvd_of_mod_eq_zero ((beq_iff _ _).1 hside)
    rw [hsid, hsxe] at hne
    simp only [Bool.false_eq_true, if_false, ← pow_mul] at hne
    apply slot ℓ _ _ h2 hn hE hrp (dvd_mul_of_dvd_left hdv _) (show r ∣ r ^ 1 by rw [pow_one])
    convert hne using 3
    rw [Nat.mul_comm (p - 1), Nat.mul_div_assoc _ hdv]
  · have hsid : (sid p r).testBit 0 = true := by unfold sid; rw [hs]; rfl
    have hsxe : sxe p r = (p + 1) / r := by unfold sxe; rw [hr1, hs]; rfl
    have hdv : r ∣ p + 1 := Nat.dvd_of_mod_eq_zero ((beq_iff _ _).1 hs)
    rw [hsid, hsxe] at hne
    simp only [if_true, ← pow_mul] at hne
    apply slot ℓ _ _ h2 hn hE hrp (dvd_mul_of_dvd_right hdv _) (show r ∣ r ^ 1 by rw [pow_one])
    convert hne using 3
    rw [Nat.mul_div_assoc _ hdv]

def FB (XB Va Vb : ℕ) (e : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  Nat.lcm e.2.1 (Nat.lcm (fB XB Va e.1 e.2.2.1) (fB XB Vb e.1 e.2.2.2))

theorem vB_cons (XB Va Vb : ℕ) (e : ℕ × ℕ × ℕ × ℕ) (es : List (ℕ × ℕ × ℕ × ℕ)) (acc : ℕ × List (ℕ × ℕ)) :
    vB XB Va Vb (e :: es) acc =
      @Bool.rec (fun _ => ℕ × List (ℕ × ℕ)) ((vB XB Va Vb es acc).1, (e.1, FB XB Va Vb e) :: (vB XB Va Vb es acc).2)
        (Nat.add (vB XB Va Vb es acc).1 1, (vB XB Va Vb es acc).2) (cok (Nat.sub (Nat.mul e.1 e.1) 2) (FB XB Va Vb e)) := rfl

theorem q4 {p : ℕ} (hp3 : 3 ≤ p) (hpo : p % 2 = 1) : Nat.sub (Nat.mul p p) 2 % 4 = 3 := by
  show (p * p - 2) % 4 = 3
  have h9 : 9 ≤ p * p := Nat.mul_le_mul hp3 hp3
  have : p * p % 4 = 1 := by
    have : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases this with h | h <;> rw [Nat.mul_mod, h]
  omega

open Classical in
theorem cnt_cons (x : ℕ × ℕ) (l : List (ℕ × ℕ)) : cnt (x :: l) = cnt l + (if good x.1 then 1 else 0) := by
  unfold cnt; rw [List.countP_cons]; simp

open Classical in
theorem vB_count (XB Va Vb nb : ℕ) (acc : ℕ × List (ℕ × ℕ)) : ∀ es : List (ℕ × ℕ × ℕ × ℕ),
    (∀ e ∈ es, PA nb (e.1, FB XB Va Vb e)) →
    (vB XB Va Vb es acc).1 + cnt (vB XB Va Vb es acc).2 = acc.1 + cnt acc.2 + cnt (es.map (fun e => (e.1, e.2.1))) ∧
      ∀ x ∈ (vB XB Va Vb es acc).2, x ∈ acc.2 ∨ PA nb x
  | [], _ => ⟨by simp [cnt]; rfl, fun x hx => Or.inl hx⟩
  | e :: es, h => by
    classical
    obtain ⟨ih1, ih2⟩ := vB_count XB Va Vb nb acc es (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hP := h e (List.mem_cons_self ..)
    have eL : cnt ((e :: es).map (fun e => (e.1, e.2.1))) = cnt (es.map (fun e => (e.1, e.2.1))) +
        (if good e.1 then 1 else 0) := by
      rw [List.map_cons, cnt_cons]
    rw [vB_cons, bool_rec_eq]
    by_cases hk : cok (Nat.sub (Nat.mul e.1 e.1) 2) (FB XB Va Vb e) = true
    · rw [if_pos hk]
      refine ⟨?_, ih2⟩
      have hg : good e.1 := by
        obtain ⟨hp, hp3, hpo, _, hc, _⟩ := hP
        refine ⟨hp, ?_⟩
        rw [← qq_eq]
        exact cok_sound (q4 hp3 hpo) hc hk
      show (vB XB Va Vb es acc).1 + 1 + cnt (vB XB Va Vb es acc).2 = _
      rw [eL, if_pos hg]; omega
    · rw [if_neg hk]
      refine ⟨?_, fun x hx => ?_⟩
      · show (vB XB Va Vb es acc).1 + cnt ((e.1, FB XB Va Vb e) :: (vB XB Va Vb es acc).2) = _
        rw [cnt_cons, eL]; simp only; omega
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact Or.inr hP
        · exact ih2 x hx

end VB

-- ===== VB4 =====

/-! # Stage B: one pass `sB` keeps the count and the leftover invariant -/

namespace VB
open K PK GN L QuadraticAlgebra BT LP VA PL

open Classical in
theorem sB_count {NB XB w g nf nb : ℕ} (ch : ℕ → ℕ × ℕ) (acc : ℕ × List (ℕ × ℕ))
    (hM : ∀ m, 1 ≤ m → m < 182 → m ∣ MS) (hPM : ∀ r < 182, Nat.land (Nat.shiftRight PS r) 1 = 1 → r.Prime)
    (hw : 0 < w) (hBw : g * 2 ^ (2 * nb * g) < 2 ^ w) (hnfw : nf + 1 ≤ w) (hnf : nf = NB + 2 * XB + 7)
    (hNB : nb ≤ NB) (hg : 0 < g) (hacc : ∀ x ∈ acc.2, PA nb x) :
    (sB NB XB ch w (C1 nf w) (C2 nf w) g nf acc).1 + cnt (sB NB XB ch w (C1 nf w) (C2 nf w) g nf acc).2 =
      acc.1 + cnt acc.2 ∧ ∀ x ∈ (sB NB XB ch w (C1 nf w) (C2 nf w) g nf acc).2, PA nb x := by
  rw [sB_eq]
  set R := bB NB XB ch w (C1 nf w) (C2 nf w) g acc.2 0 1 (C2 nf w) 0 [] [] with hR
  have hBd1 : ∀ x ∈ acc.2, Bd (2 * nb) nf qq (vfB NB XB ch) x.1 := by
    intro x hx
    obtain ⟨_, hp3, _, hpn, _⟩ := hacc x hx
    have he2 : x.1 * x.1 < 2 ^ (2 * nb) := by
      rw [show 2 * nb = nb + nb by ring, pow_add]
      exact Nat.mul_lt_mul'' hpn hpn
    have he3 : 9 ≤ x.1 * x.1 := Nat.mul_le_mul hp3 hp3
    refine ⟨?_, ?_, ?_⟩
    · show 0 < x.1 * x.1 - 2; omega
    · show x.1 * x.1 - 2 < _; omega
    · rw [hnf]; exact pkB_lt _ _ _ _ _
  obtain ⟨⟨Es, hEs, hF2, hlen⟩, hR2⟩ := bB_inv NB XB ch w g nf (2 * nb) hw hBw hnfw acc.2 0 1 (C2 nf w) 0 [] []
    (Inv_init w nf g qq (vfB NB XB ch) hg) (by simp) hBd1
  rw [← hR] at hEs hF2 hR2
  rw [List.append_nil] at hR2
  have hmemR : ∀ e ∈ R.2, ∃ x ∈ acc.2, e = ext ch x := by
    intro e he
    rw [hR2, List.mem_reverse, List.mem_map] at he
    obtain ⟨x, hx, rfl⟩ := he
    exact ⟨x, hx, rfl⟩
  have hfl : ∀ p, p ∈ Es.flatten ↔ ∃ x ∈ acc.2, x.1 = p := by
    intro p
    rw [← hEs, hR2, List.map_reverse, List.mem_reverse, List.map_map, List.mem_map]
    rfl
  have hBdE : ∀ e ∈ Es.flatten, Bd (2 * nb) nf qq (vfB NB XB ch) e := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := (hfl e).1 he
    exact hBd1 x hx
  have hcrt := crt w nf g (2 * nb) qq (vfB NB XB ch) hw hBw R.1 Es hF2 hlen hBdE 1
  rw [one_mul] at hcrt
  have hQ : kQ R.1 = prodG R.1 := prodG_eq R.1
  have hQps : kQ R.1 = (Es.flatten.map qq).prod := by rw [hQ, prodG_flat w nf qq (vfB NB XB ch) R.1 Es hF2]
  have hQpos : 0 < kQ R.1 := by
    rw [hQps]; exact prod_pos qq _ (fun e he => (hBdE e he).1)
  have hIeq : kI w nf (kQ R.1) R.1 = (List.range nf).map (fun k => sG w k (kQ R.1) R.1) := I_eq w nf (kQ R.1) R.1
  set Q := kQ R.1 with hQdef
  set I := kI w nf Q R.1 with hIdef
  rw [← hQ] at hcrt
  have hel : ∀ e ∈ R.2, PA nb (e.1, FB XB (kVaB Q NB XB I).2 (kVbB Q NB XB I).2 e) := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := hmemR e he
    obtain ⟨hpr, hp3, hpo, hpn, hc, hℓ⟩ := hacc x hx
    have hpE : x.1 ∈ Es.flatten := (hfl x.1).2 ⟨x, hx, rfl⟩
    have hq2 : Nat.sub (Nat.mul x.1 x.1) 2 % 2 = 1 := by have := q4 hp3 hpo; omega
    have hp1 : x.1 - 1 < 2 ^ NB := lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by norm_num) hNB)
    have hslot : ∀ (V r : ℕ), (∀ ℓ, ℓ.Prime → ℓ ∣ Nat.sub (Nat.mul x.1 x.1) 2 → sxe x.1 r < 2 ^ XB →
        ∃ m : ℕ, (V : ZMod ℓ) = ((Q / qq x.1 : ℕ) : ZMod ℓ) ^ m *
          ((if (sid x.1 r).testBit 0 then bt ℓ x.1 ^ (x.1 - 1) else bt ℓ x.1 ^ (x.1 + 1)) ^ sxe x.1 r).im) →
        Cert (Nat.sub (Nat.mul x.1 x.1) 2) (fB XB V x.1 r) := by
      intro V r hV
      refine cert_of_dvd hq2 (fun ℓ hℓ' hd => ?_)
      have := Fact.mk hℓ'
      have h2 : ℓ ≠ 2 := by rintro rfl; omega
      exact ⟨_, _, (hℓ ℓ hℓ' hd).1, slotB hM hPM hd h2 (hℓ ℓ hℓ' hd).1 (hℓ ℓ hℓ' hd).2 (hV ℓ hℓ' hd)⟩
    have hH : ∀ ℓ, ℓ.Prime → ℓ ∣ Nat.sub (Nat.mul x.1 x.1) 2 →
        HypB ℓ Q NB XB nf x.1 (ch x.1).1 (ch x.1).2 I ((Q / qq x.1 : ℕ) : ZMod ℓ) (fun k => sG w k Q R.1) :=
      fun ℓ _ hd => ⟨dvd_trans hd (hQps ▸ List.dvd_prod (List.mem_map_of_mem hpE)), hQpos, hIeq, hnf,
        fun k hk => hf_of_crt hd (hcrt x.1 hpE k hk)⟩
    refine ⟨hpr, hp3, hpo, hpn, cert_lcm hc (cert_lcm (hslot _ _ ?_) (hslot _ _ ?_)), hℓ⟩
    · intro ℓ h1 h2 he
      exact im_of_Sc ((hH ℓ h1 h2).Va hp1 (by omega) he)
    · intro ℓ h1 h2 he
      exact im_of_Sc ((hH ℓ h1 h2).Vb hp1 (by omega) he)
  obtain ⟨h1, h2⟩ := vB_count XB (kVaB Q NB XB I).2 (kVbB Q NB XB I).2 nb (acc.1, []) R.2 hel
  refine ⟨?_, fun x hx => (h2 x hx).resolve_left (by simp)⟩
  rw [h1]
  have hm : R.2.map (fun e => (e.1, e.2.1)) = acc.2.reverse := by
    rw [hR2, List.map_reverse, List.map_map]
    congr 1
    conv_rhs => rw [← List.map_id acc.2]
    rfl
  rw [hm]
  simp only [cnt, List.countP_reverse, List.countP_nil, Nat.add_zero]

end VB

-- ===== VC1 =====

/-! # The sieve, and one chunk of `16` windows -/

namespace VC
open K PK GN L QuadraticAlgebra BT LP VA PL VB

def repS (l m : ℕ) : ℕ := ∑ k ∈ Finset.range m, (2 ^ l) ^ k

theorem rep_eq (l m : ℕ) (hl : 1 ≤ l) : rep l m = repS l m := by
  have h2 : 2 ≤ 2 ^ l := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) hl
  unfold rep repS
  rw [pw_eq, pw_eq, Nat.geomSum_eq h2 m, ← pow_mul]

theorem repS_succ (l m : ℕ) : repS l (m + 1) = 2 ^ l * repS l m + 1 := by
  unfold repS
  rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem testBit_repS (l : ℕ) (hl : 1 ≤ l) :
    ∀ m i, (repS l m).testBit i = true ↔ (i < l * m ∧ i % l = 0)
  | 0, i => by simp [repS]
  | m + 1, i => by
    rw [repS_succ, Nat.testBit_two_pow_mul_add _ (Nat.one_lt_two_pow (by omega))]
    split_ifs with h
    · rw [testBit_one', decide_eq_true_eq, Nat.mod_eq_of_lt h]
      constructor
      · intro h0
        subst h0
        refine ⟨?_, rfl⟩
        rw [mul_add_one]
        omega
      · intro h0
        exact h0.2
    · rw [testBit_repS l hl m (i - l), mul_add_one]
      have e : i % l = (i - l) % l := by
        conv_lhs => rw [show i = (i - l) + l by omega]
        exact Nat.add_mod_right _ _
      rw [← e]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by omega, h2⟩

theorem testBit_rep (l m i : ℕ) (hl : 1 ≤ l) :
    (rep l m).testBit i = true ↔ (i < l * m ∧ i % l = 0) := by
  rw [rep_eq l m hl]
  exact testBit_repS l hl m i

theorem mod_lt_two (x l : ℕ) (h : x < l + l) :
    (x < l ∧ x % l = x) ∨ (l ≤ x ∧ x % l = x - l) := by
  by_cases hx : x < l
  · exact Or.inl ⟨hx, Nat.mod_eq_of_lt hx⟩
  · right
    refine ⟨by omega, ?_⟩
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem testBit_cls (lo W l r i : ℕ) (hl : 1 ≤ l) (hr : r < l) (hi : i < W) :
    (cls lo W l r).testBit i = true ↔ (lo + i) % l = r := by
  unfold cls
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, testBit_rep _ _ _ hl,
    Nat.add_mod lo i l]
  have hW : W < l * (W / l + 1) := Nat.lt_mul_div_succ W (by omega)
  have ha : lo % l < l := Nat.mod_lt _ (by omega)
  have hu : i % l < l := Nat.mod_lt _ (by omega)
  have hui : i % l ≤ i := Nat.mod_le i l
  have hs := mod_lt_two (r + l - lo % l) l (by omega)
  have hv := mod_lt_two (lo % l + i % l) l (by omega)
  generalize (r + l - lo % l) % l = s at hs ⊢
  have hsl : s < l := by omega
  have key : s ≤ i → ((i - s) % l = 0 ↔ i % l = s) := by
    intro hsi
    rw [← Nat.dvd_iff_mod_eq_zero, ← Nat.modEq_iff_dvd' hsi, Nat.ModEq, Nat.mod_eq_of_lt hsl]
    exact eq_comm
  have core : i % l = s ↔ (lo % l + i % l) % l = r := by omega
  rw [← core]
  constructor
  · rintro ⟨h1, _, h3⟩
    exact (key h1).mp h3
  · intro h
    exact ⟨by omega, by omega, (key (by omega)).mpr h⟩

theorem testBit_strike (S M i : ℕ) :
    (strike S M).testBit i = (S.testBit i && !M.testBit i) := by
  unfold strike
  rw [Nat.testBit_xor, Nat.testBit_land]
  cases S.testBit i <;> cases M.testBit i <;> rfl

theorem testBit_sieve (lo W i : ℕ) (hi : i < W) : ∀ (L : List (ℕ × ℕ)) (S : ℕ),
    (∀ e ∈ L, 1 ≤ e.1 ∧ e.2 < e.1) →
    ((sieve lo W S L).testBit i = true ↔ (S.testBit i = true ∧ ∀ e ∈ L, (lo + i) % e.1 ≠ e.2))
  | [], S, _ => by simp [sieve]
  | e :: L, S, hL => by
    have he := hL e (List.mem_cons.mpr (Or.inl rfl))
    have hc := testBit_cls lo W e.1 e.2 i he.1 he.2 hi
    have ih := testBit_sieve lo W i hi L (strike S (cls lo W e.1 e.2))
      (fun e' h' => hL e' (List.mem_cons.mpr (Or.inr h')))
    have hs : sieve lo W S (e :: L) = sieve lo W (strike S (cls lo W e.1 e.2)) L := rfl
    rw [hs, ih, testBit_strike, Bool.and_eq_true]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, ?_⟩
      intro e' he'
      rcases List.mem_cons.mp he' with h | h
      · subst h
        intro heq
        rw [hc.mpr heq] at h2
        exact absurd h2 (by decide)
      · exact h3 e' h
    · rintro ⟨h1, h3⟩
      refine ⟨⟨h1, ?_⟩, fun e' h' => h3 e' (List.mem_cons.mpr (Or.inr h'))⟩
      cases hb : (cls lo W e.1 e.2).testBit i
      · rfl
      · exact absurd (hc.mp hb) (h3 e (List.mem_cons.mpr (Or.inl rfl)))

theorem testBit_surv (lo w W i : ℕ) (L : List (ℕ × ℕ)) (hi : i < W)
    (hL : ∀ e ∈ L, 1 ≤ e.1 ∧ e.2 < e.1) :
    (surv lo w W L).testBit i = true ↔ (i < w ∧ ∀ e ∈ L, (lo + i) % e.1 ≠ e.2) := by
  unfold surv
  rw [testBit_sieve lo W i hi L _ hL, pw_eq, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

/-- Each sieve entry `(l, r)` is either `(l, 0)` with `2 ≤ l < lo`, or has `r * r % l = 2`
with `l + 2 < lo * lo`. -/
def okE (lo : ℕ) (e : ℕ × ℕ) : Bool :=
  decide (1 ≤ e.1) && decide (e.2 < e.1) &&
    ((decide (e.2 = 0) && decide (2 ≤ e.1) && decide (e.1 < lo)) ||
      (decide (e.2 * e.2 % e.1 = 2) && decide (e.1 + 2 < lo * lo)))

theorem okE_spec (lo : ℕ) (e : ℕ × ℕ) (h : okE lo e = true) :
    1 ≤ e.1 ∧ e.2 < e.1 ∧
      ((e.2 = 0 ∧ 2 ≤ e.1 ∧ e.1 < lo) ∨ (e.2 * e.2 % e.1 = 2 ∧ e.1 + 2 < lo * lo)) := by
  unfold okE at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  tauto

theorem good_pass (lo p : ℕ) (e : ℕ × ℕ) (hok : okE lo e = true) (hlo : lo ≤ p)
    (hg : good p) : p % e.1 ≠ e.2 := by
  obtain ⟨hp, hq⟩ := hg
  rw [sq] at hq
  obtain ⟨h1, h2, h3 | h3⟩ := okE_spec lo e hok
  · intro h
    rw [h3.1] at h
    rcases hp.eq_one_or_self_of_dvd e.1 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  · intro h
    have hl2 : 2 < e.1 := by
      have := Nat.mod_lt (e.2 * e.2) (show 0 < e.1 by omega)
      omega
    have hpp : p * p % e.1 = 2 % e.1 := by
      rw [Nat.mul_mod, h, h3.1, Nat.mod_eq_of_lt hl2]
    have hd : e.1 ∣ p * p - 2 := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hpp)
    have hle : lo * lo ≤ p * p := Nat.mul_le_mul hlo hlo
    rcases hq.eq_one_or_self_of_dvd e.1 hd with h' | h' <;> omega

theorem not17 {p : ℕ} (hp : 2 ≤ p) (h6 : p % 17 ≠ 6) (h11 : p % 17 ≠ 11) : ¬ 17 ∣ Nat.sub (Nat.mul p p) 2 := by
  intro h
  have h4 : 4 ≤ p * p := Nat.mul_le_mul hp hp
  have h' : 17 ∣ p * p - 2 := h
  have hm : p * p % 17 = 2 := by omega
  rw [Nat.mul_mod] at hm
  have hr : p % 17 < 17 := Nat.mod_lt _ (by norm_num)
  generalize p % 17 = r at *
  interval_cases r <;> simp_all

theorem testBit_xw (X j i : ℕ) :
    (Nat.land (Nat.shiftRight X (Nat.mul 16384 j)) (Nat.sub (pw 16384) 1)).testBit i =
      (decide (i < 16384) && X.testBit (16384 * j + i)) := by
  show ((X >>> (16384 * j)) &&& (pw 16384 - 1)).testBit i = _
  rw [Nat.testBit_land, Nat.testBit_shiftRight, pw_eq, Nat.testBit_two_pow_sub_one, Bool.and_comm]

open Classical in
theorem card_split (a b c : ℕ) (h1 : a ≤ b) (h2 : b ≤ c) :
    ((Finset.Ico a c).filter good).card = ((Finset.Ico a b).filter good).card + ((Finset.Ico b c).filter good).card := by
  rw [← Finset.Ico_union_Ico_eq_Ico h1 h2, Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive a b c)

/-- Stage A on the first `j` windows of `2 ^ 14` of the chunk at `b`. -/
def cAj (P T L RB OB EB LP LQ w g nf nb : ℕ) (Ls : List (ℕ × ℕ)) (b : ℕ) (j : ℕ) : ℕ × List (ℕ × ℕ) :=
  @Nat.rec (fun _ => ℕ × List (ℕ × ℕ)) (0, [])
    (fun j ih => ol P T L RB OB EB LP LQ w (C1 nf w) (C2 nf w) g nf nb (Nat.add b (Nat.mul 16384 j))
      (Nat.land (Nat.shiftRight (surv b 262144 262144 Ls) (Nat.mul 16384 j)) (Nat.sub (pw 16384) 1)) ih 8 0 0 1 (C2 nf w) 0 [] []) j

/-- Stage A on a chunk of `16` windows of `2 ^ 14` starting at `b`. -/
def cA (P T L RB OB EB LP LQ w g nf nb : ℕ) (Ls : List (ℕ × ℕ)) (b : ℕ) : ℕ × List (ℕ × ℕ) :=
  cAj P T L RB OB EB LP LQ w g nf nb Ls b 16

theorem cAj_zero (P T L RB OB EB LP LQ w g nf nb : ℕ) (Ls : List (ℕ × ℕ)) (b : ℕ) :
    cAj P T L RB OB EB LP LQ w g nf nb Ls b 0 = (0, []) := rfl

theorem cAj_succ (P T L RB OB EB LP LQ w g nf nb : ℕ) (Ls : List (ℕ × ℕ)) (b j : ℕ) :
    cAj P T L RB OB EB LP LQ w g nf nb Ls b (j + 1) =
      ol P T L RB OB EB LP LQ w (C1 nf w) (C2 nf w) g nf nb (Nat.add b (Nat.mul 16384 j))
        (Nat.land (Nat.shiftRight (surv b 262144 262144 Ls) (Nat.mul 16384 j)) (Nat.sub (pw 16384) 1))
        (cAj P T L RB OB EB LP LQ w g nf nb Ls b j) 8 0 0 1 (C2 nf w) 0 [] [] := rfl

open Classical in
theorem cA_count {P T L RB LT OB EB LP LQ w g nf nb S lo b : ℕ} {Ls : List (ℕ × ℕ)}
    (hT : ∀ j < 2048, Nat.land (Nat.shiftRight T (Nat.mul 11 (Nat.mod (2 ^ j) P))) 2047 = j)
    (hL : ∀ m, 1 ≤ m → m < LT → m ∣ L) (hRB : RB ≤ LT * LT)
    (hLP : ∀ m, 1 ≤ m → m < S → m ∣ LP) (hLPq : ∀ p, p.Prime → p ∣ LP → p < lo)
    (hS : b + 262144 ≤ S * S) (hg : 0 < g)
    (hw : 0 < w) (hBw : g * 2 ^ (2 * nb * g) < 2 ^ w) (hnfw : nf + 1 ≤ w) (hnf : nf = OB + 2 * EB + 5)
    (hOB : 2048 * 8 ≤ 2 ^ OB) (hOB1 : 1 ≤ OB)
    (hlo : lo ≤ b) (hsep : 4 * (2048 * 8) ≤ b) (hbe : b % 2 = 0) (hnb : b + 262144 ≤ 2 ^ nb)
    (hok : ∀ e ∈ Ls, okE lo e = true) (h17a : (17, 6) ∈ Ls) (h17b : (17, 11) ∈ Ls) :
    (cA P T L RB OB EB LP LQ w g nf nb Ls b).1 + cnt (cA P T L RB OB EB LP LQ w g nf nb Ls b).2 =
      ((Finset.Ico b (b + 262144)).filter good).card ∧ ∀ x ∈ (cA P T L RB OB EB LP LQ w g nf nb Ls b).2, PA nb x := by
  have hLs : ∀ e ∈ Ls, 1 ≤ e.1 ∧ e.2 < e.1 := fun e he => ⟨(okE_spec lo e (hok e he)).1, (okE_spec lo e (hok e he)).2.1⟩
  have hsv : ∀ p, b ≤ p → p < b + 262144 → (surv b 262144 262144 Ls).testBit (p - b) = true →
      ∀ e ∈ Ls, p % e.1 ≠ e.2 := by
    intro p h1 h2 hs
    have := ((testBit_surv b 262144 262144 (p - b) Ls (by omega) hLs).1 hs).2
    rwa [show b + (p - b) = p by omega] at this
  have key : ∀ j, j ≤ 16 →
      (cAj P T L RB OB EB LP LQ w g nf nb Ls b j).1 + cnt (cAj P T L RB OB EB LP LQ w g nf nb Ls b j).2 =
        ((Finset.Ico b (b + 16384 * j)).filter good).card ∧
      ∀ x ∈ (cAj P T L RB OB EB LP LQ w g nf nb Ls b j).2, PA nb x := by
    intro j
    induction j with
    | zero => intro _; rw [cAj_zero]; simp [cnt]
    | succ j ih =>
      intro hj
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hbase : Nat.add b (Nat.mul 16384 j) = b + 16384 * j := rfl
      have hwin := win_A (P := P) (T := T) (L := L) (RB := RB) (LT := LT) (OB := OB) (EB := EB) (LP := LP) (LQ := LQ)
        (w := w) (g := g) (nf := nf) (nb := nb) (NS := 8) (base := Nat.add b (Nat.mul 16384 j))
        (X := Nat.land (Nat.shiftRight (surv b 262144 262144 Ls) (Nat.mul 16384 j)) (Nat.sub (pw 16384) 1)) (S := S)
        (cAj P T L RB OB EB LP LQ w g nf nb Ls b j)
        hT hL hRB hLP
        (fun p h1 _ hp hd => by have := hLPq p hp hd; rw [hbase] at h1; omega)
        (by rw [hbase]; calc b + 16384 * j + 2048 * 8 ≤ b + 262144 := by omega
                              _ ≤ S * S := hS)
        hg hw hBw hnfw hnf hOB hOB1 (by rw [hbase]; omega) (by rw [hbase]; omega) (by rw [hbase]; omega)
        (by rw [hbase]; calc b + 16384 * j + 2048 * 8 ≤ b + 262144 := by omega
                              _ ≤ 2 ^ nb := hnb)
        (fun p h1 h2 hgp => by
          rw [hbase] at h1 h2
          rw [testBit_xw, hbase]
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨by omega, ?_⟩
          rw [show 16384 * j + (p - (b + 16384 * j)) = p - b by omega]
          refine (testBit_surv b 262144 262144 (p - b) Ls (by omega) hLs).2 ⟨by omega, ?_⟩
          rw [show b + (p - b) = p by omega]
          exact fun e he => good_pass lo p e (hok e he) (by omega) hgp)
        (fun p h1 h2 hx => by
          rw [hbase] at h1 h2
          rw [testBit_xw, hbase] at hx
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
          rw [show 16384 * j + (p - (b + 16384 * j)) = p - b by omega] at hx
          have hall := hsv p (by omega) (by omega) hx.2
          exact not17 (by omega) (hall _ h17a) (hall _ h17b))
      rw [cAj_succ]
      refine ⟨?_, fun x hx => ?_⟩
      · rw [hwin.1, ih1, hbase, card_split b (b + 16384 * j) (b + 16384 * (j + 1)) (by omega) (by omega),
          show b + 16384 * j + 2048 * 8 = b + 16384 * (j + 1) by ring]
      · rcases hwin.2 x hx with h | h
        · exact ih2 x h
        · exact h
  exact key 16 le_rfl

end VC

-- ===== VC2 =====

/-! # Stage B passes on a chunk, constant checks, and the sum over chunks -/

namespace VC
open K PK GN L QuadraticAlgebra BT LP VA PL VB

/-- Stage B passes, one per chooser in `chs`. -/
def runB (NB XB w g nf : ℕ) (chs : List (ℕ → ℕ × ℕ)) : ℕ × List (ℕ × ℕ) → ℕ × List (ℕ × ℕ) :=
  @List.rec (ℕ → ℕ × ℕ) (fun _ => ℕ × List (ℕ × ℕ) → ℕ × List (ℕ × ℕ)) (fun acc => acc)
    (fun ch _ ih acc => ih (sB NB XB ch w (C1 nf w) (C2 nf w) g nf acc)) chs

theorem runB_count {NB XB w g nf nb : ℕ}
    (hM : ∀ m, 1 ≤ m → m < 182 → m ∣ MS) (hPM : ∀ r < 182, Nat.land (Nat.shiftRight PS r) 1 = 1 → r.Prime)
    (hw : 0 < w) (hBw : g * 2 ^ (2 * nb * g) < 2 ^ w) (hnfw : nf + 1 ≤ w) (hnf : nf = NB + 2 * XB + 7)
    (hNB : nb ≤ NB) (hg : 0 < g) : ∀ (chs : List (ℕ → ℕ × ℕ)) (acc : ℕ × List (ℕ × ℕ)), (∀ x ∈ acc.2, PA nb x) →
    (runB NB XB w g nf chs acc).1 + cnt (runB NB XB w g nf chs acc).2 = acc.1 + cnt acc.2 ∧
      ∀ x ∈ (runB NB XB w g nf chs acc).2, PA nb x
  | [], acc, h => ⟨rfl, h⟩
  | ch :: chs, acc, h => by
    obtain ⟨h1, h2⟩ := sB_count ch acc hM hPM hw hBw hnfw hnf hNB hg h
    obtain ⟨h3, h4⟩ := runB_count hM hPM hw hBw hnfw hnf hNB hg chs _ h2
    exact ⟨h3.trans h1, h4⟩

/-- One chunk: stage A, then the stage B passes. -/
def cR (P T L RB OB EB LP LQ w g nf nb NB XB nfB : ℕ) (Ls : List (ℕ × ℕ)) (chs : List (ℕ → ℕ × ℕ)) (b : ℕ) :
    ℕ × List (ℕ × ℕ) :=
  runB NB XB w g nfB chs (cA P T L RB OB EB LP LQ w g nf nb Ls b)

open Classical in
theorem cR_count {P T L RB LT OB EB LP LQ w g nf nb NB XB nfB S lo b : ℕ} {Ls : List (ℕ × ℕ)}
    (chs : List (ℕ → ℕ × ℕ))
    (hT : ∀ j < 2048, Nat.land (Nat.shiftRight T (Nat.mul 11 (Nat.mod (2 ^ j) P))) 2047 = j)
    (hL : ∀ m, 1 ≤ m → m < LT → m ∣ L) (hRB : RB ≤ LT * LT)
    (hLP : ∀ m, 1 ≤ m → m < S → m ∣ LP) (hLPq : ∀ p, p.Prime → p ∣ LP → p < lo)
    (hS : b + 262144 ≤ S * S) (hg : 0 < g)
    (hw : 0 < w) (hBw : g * 2 ^ (2 * nb * g) < 2 ^ w) (hnfw : nf + 1 ≤ w) (hnf : nf = OB + 2 * EB + 5)
    (hOB : 2048 * 8 ≤ 2 ^ OB) (hOB1 : 1 ≤ OB)
    (hlo : lo ≤ b) (hsep : 4 * (2048 * 8) ≤ b) (hbe : b % 2 = 0) (hnb : b + 262144 ≤ 2 ^ nb)
    (hok : ∀ e ∈ Ls, okE lo e = true) (h17a : (17, 6) ∈ Ls) (h17b : (17, 11) ∈ Ls)
    (hM : ∀ m, 1 ≤ m → m < 182 → m ∣ MS) (hPM : ∀ r < 182, Nat.land (Nat.shiftRight PS r) 1 = 1 → r.Prime)
    (hnfBw : nfB + 1 ≤ w) (hnfB : nfB = NB + 2 * XB + 7) (hNB : nb ≤ NB) :
    (cR P T L RB OB EB LP LQ w g nf nb NB XB nfB Ls chs b).1 + cnt (cR P T L RB OB EB LP LQ w g nf nb NB XB nfB Ls chs b).2 =
      ((Finset.Ico b (b + 262144)).filter good).card := by
  obtain ⟨h1, h2⟩ := cA_count (Ls := Ls) hT hL hRB hLP hLPq hS hg hw hBw hnfw hnf hOB hOB1 hlo hsep hbe hnb hok h17a h17b
  obtain ⟨h3, _⟩ := runB_count hM hPM hw hBw hnfBw hnfB hNB hg chs _ h2
  exact h3.trans h1

/-! ### Checkers for the constants -/

/-- `true` iff `(k + 1) ∣ L` for all `k < n`. -/
def chkD (L : ℕ) (n : ℕ) : Bool := @Nat.rec (fun _ => Bool) true (fun k ih => band ih (Nat.beq (Nat.mod L (Nat.add k 1)) 0)) n

theorem chkD_sound (L : ℕ) : ∀ n, chkD L n = true → ∀ m, 1 ≤ m → m ≤ n → m ∣ L
  | 0, _, m, h1, h2 => by omega
  | n + 1, h, m, h1, h2 => by
    have h' : band (chkD L n) (Nat.beq (Nat.mod L (Nat.add n 1)) 0) = true := h
    rw [band_eq, Bool.and_eq_true, beq_iff] at h'
    rcases Nat.lt_or_ge m (n + 1) with hm | hm
    · exact chkD_sound L n h'.1 m h1 (by omega)
    · rw [show m = n + 1 by omega]; exact Nat.dvd_of_mod_eq_zero h'.2

/-- `lcm 1..n`. -/
def LPf (n : ℕ) : ℕ := @Nat.rec (fun _ => ℕ) 1 (fun k ih => Nat.lcm ih (Nat.add k 1)) n

theorem LPf_succ (n : ℕ) : LPf (n + 1) = Nat.lcm (LPf n) (n + 1) := rfl

theorem dvd_LPf : ∀ n m, 1 ≤ m → m ≤ n → m ∣ LPf n
  | 0, m, h1, h2 => by omega
  | n + 1, m, h1, h2 => by
    rw [LPf_succ]
    rcases Nat.lt_or_ge m (n + 1) with hm | hm
    · exact (dvd_LPf n m h1 (by omega)).trans (Nat.dvd_lcm_left _ _)
    · rw [show m = n + 1 by omega]; exact Nat.dvd_lcm_right _ _

theorem prime_dvd_LPf : ∀ n p, p.Prime → p ∣ LPf n → p ≤ n
  | 0, p, hp, hd => by
    have : p ∣ 1 := hd
    exact absurd (Nat.le_of_dvd one_pos this) (by have := hp.two_le; omega)
  | n + 1, p, hp, hd => by
    rw [LPf_succ] at hd
    have := hd.trans (Nat.lcm_dvd_mul _ _)
    rcases (Nat.Prime.dvd_mul hp).1 this with h | h
    · have := prime_dvd_LPf n p hp h; omega
    · exact Nat.le_of_dvd (by omega) h

/-- The table check `T` (`11`-bit fields of discrete logs of `2 ^ j` modulo `P`). -/
def chkT (T P : ℕ) (n : ℕ) : Bool :=
  @Nat.rec (fun _ => Bool) true
    (fun j ih => band ih (Nat.beq (Nat.land (Nat.shiftRight T (Nat.mul 11 (Nat.mod (2 ^ j) P))) 2047) j)) n

theorem chkT_sound (T P : ℕ) : ∀ n, chkT T P n = true → ∀ j < n,
    Nat.land (Nat.shiftRight T (Nat.mul 11 (Nat.mod (2 ^ j) P))) 2047 = j
  | 0, _, j, hj => by omega
  | n + 1, h, j, hj => by
    have h' : band (chkT T P n) (Nat.beq (Nat.land (Nat.shiftRight T (Nat.mul 11 (Nat.mod (2 ^ n) P))) 2047) n) = true := h
    rw [band_eq, Bool.and_eq_true, beq_iff] at h'
    rcases Nat.lt_or_ge j n with hm | hm
    · exact chkT_sound T P n h'.1 j hm
    · rw [show j = n by omega]; exact h'.2

/-! ### The sum over chunks -/

open Classical in
theorem sum_chunks (lo : ℕ) (n : ℕ → ℕ) : ∀ K, (∀ c < K,
    ((Finset.Ico (lo + 262144 * c) (lo + 262144 * c + 262144)).filter good).card = n c) →
    ((Finset.Ico lo (lo + 262144 * K)).filter good).card = ∑ c ∈ Finset.range K, n c
  | 0, _ => by simp
  | K + 1, h => by
    rw [card_split lo (lo + 262144 * K) (lo + 262144 * (K + 1)) (by omega) (by omega),
      sum_chunks lo n K (fun c hc => h c (by omega)),
      Finset.sum_range_succ, ← h K (by omega), show lo + 262144 * K + 262144 = lo + 262144 * (K + 1) by ring]

theorem sum_getD : ∀ NL : List ℕ, ∑ c ∈ Finset.range NL.length, NL.getD c 0 = NL.sum
  | [] => by simp
  | x :: NL => by
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [sum_getD NL, Nat.add_comm]

end VC

namespace K

def Ls : List (ℕ × ℕ) := [(2,0),(3,0),(5,0),(7,0),(11,0),(13,0),(17,0),(19,0),(23,0),(29,0),(31,0),(37,0),(41,0),(43,0),(47,0),(53,0),(59,0),(61,0),(67,0),(71,0),(73,0),(79,0),(83,0),(89,0),(97,0),(101,0),(103,0),(107,0),(109,0),(113,0),(127,0),(131,0),(137,0),(139,0),(149,0),(151,0),(157,0),(163,0),(167,0),(173,0),(179,0),(181,0),(191,0),(193,0),(197,0),(199,0),(211,0),(223,0),(227,0),(229,0),(233,0),(239,0),(241,0),(251,0),(257,0),(263,0),(269,0),(271,0),(277,0),(281,0),(283,0),(293,0),(307,0),(311,0),(313,0),(317,0),(331,0),(337,0),(347,0),(349,0),(353,0),(359,0),(367,0),(373,0),(379,0),(383,0),(389,0),(397,0),(401,0),(409,0),(419,0),(421,0),(431,0),(433,0),(439,0),(443,0),(449,0),(457,0),(461,0),(463,0),(467,0),(479,0),(487,0),(491,0),(499,0),(503,0),(509,0),(521,0),(523,0),(541,0),(547,0),(557,0),(563,0),(569,0),(571,0),(577,0),(587,0),(593,0),(599,0),(601,0),(607,0),(613,0),(617,0),(619,0),(631,0),(641,0),(643,0),(647,0),(653,0),(659,0),(661,0),(673,0),(677,0),(683,0),(691,0),(701,0),(709,0),(719,0),(727,0),(733,0),(739,0),(743,0),(751,0),(757,0),(761,0),(769,0),(773,0),(787,0),(797,0),(809,0),(811,0),(821,0),(823,0),(827,0),(829,0),(839,0),(853,0),(857,0),(859,0),(863,0),(877,0),(881,0),(883,0),(887,0),(907,0),(911,0),(919,0),(929,0),(937,0),(941,0),(947,0),(953,0),(967,0),(971,0),(977,0),(983,0),(991,0),(997,0),(1009,0),(1013,0),(1019,0),(1021,0),(1031,0),(1033,0),(1039,0),(1049,0),(1051,0),(1061,0),(1063,0),(1069,0),(1087,0),(1091,0),(1093,0),(1097,0),(1103,0),(1109,0),(1117,0),(1123,0),(1129,0),(1151,0),(1153,0),(1163,0),(1171,0),(1181,0),(1187,0),(1193,0),(1201,0),(1213,0),(1217,0),(1223,0),(1229,0),(1231,0),(1237,0),(1249,0),(1259,0),(1277,0),(1279,0),(1283,0),(1289,0),(1291,0),(1297,0),(1301,0),(1303,0),(1307,0),(1319,0),(1321,0),(1327,0),(1361,0),(1367,0),(1373,0),(1381,0),(1399,0),(1409,0),(1423,0),(1427,0),(1429,0),(1433,0),(1439,0),(1447,0),(1451,0),(1453,0),(1459,0),(1471,0),(1481,0),(1483,0),(1487,0),(1489,0),(1493,0),(1499,0),(1511,0),(1523,0),(1531,0),(1543,0),(1549,0),(1553,0),(1559,0),(1567,0),(1571,0),(1579,0),(1583,0),(1597,0),(1601,0),(1607,0),(1609,0),(1613,0),(1619,0),(1621,0),(1627,0),(1637,0),(1657,0),(1663,0),(1667,0),(1669,0),(1693,0),(1697,0),(1699,0),(1709,0),(1721,0),(1723,0),(1733,0),(1741,0),(1747,0),(1753,0),(1759,0),(1777,0),(1783,0),(1787,0),(1789,0),(1801,0),(1811,0),(1823,0),(1831,0),(1847,0),(1861,0),(1867,0),(1871,0),(1873,0),(1877,0),(1879,0),(1889,0),(1901,0),(1907,0),(1913,0),(1931,0),(1933,0),(1949,0),(1951,0),(1973,0),(1979,0),(1987,0),(1993,0),(1997,0),(1999,0),(2003,0),(2011,0),(2017,0),(2027,0),(2029,0),(2039,0),(2053,0),(2063,0),(2069,0),(2081,0),(2083,0),(2087,0),(2089,0),(2099,0),(2111,0),(2113,0),(2129,0),(2131,0),(2137,0),(2141,0),(2143,0),(2153,0),(2161,0),(2179,0),(2203,0),(2207,0),(2213,0),(2221,0),(2237,0),(2239,0),(2243,0),(2251,0),(2267,0),(2269,0),(2273,0),(2281,0),(2287,0),(2293,0),(2297,0),(2309,0),(2311,0),(2333,0),(2339,0),(2341,0),(2347,0),(2351,0),(2357,0),(2371,0),(2377,0),(2381,0),(2383,0),(2389,0),(2393,0),(2399,0),(2411,0),(2417,0),(2423,0),(2437,0),(2441,0),(2447,0),(2459,0),(2467,0),(2473,0),(2477,0),(7,3),(7,4),(17,6),(17,11),(23,5),(23,18),(31,8),(31,23),(41,17),(41,24),(47,7),(47,40),(71,12),(71,59),(73,32),(73,41),(79,9),(79,70),(89,25),(89,64),(97,14),(97,83),(103,38),(103,65),(113,51),(113,62),(127,16),(127,111),(137,31),(137,106),(151,46),(151,105),(167,13),(167,154),(191,57),(191,134),(193,52),(193,141),(199,20),(199,179),(223,15),(223,208),(233,85),(233,148),(239,99),(239,140),(241,22),(241,219),(257,60),(257,197),(263,110),(263,153),(271,96),(271,175),(281,132),(281,149),(311,66),(311,245),(313,120),(313,193),(337,26),(337,311),(353,167),(353,186),(359,19),(359,340),(367,79),(367,288),(383,137),(383,246),(401,53),(401,348),(409,97),(409,312),(431,188),(431,243),(433,206),(433,227),(439,21),(439,418),(449,30),(449,419),(457,80),(457,377),(463,203),(463,260),(479,187),(479,292),(487,91),(487,396),(503,157),(503,346),(521,249),(521,272),(569,201),(569,368),(577,34),(577,543),(593,142),(593,451),(599,166),(599,433),(601,222),(601,379),(607,194),(607,413),(617,296),(617,321),(631,94),(631,537),(641,67),(641,574),(647,36),(647,611),(673,283),(673,390),(719,324),(719,395),(727,27),(727,700),(743,102),(743,641),(751,113),(751,638),(761,73),(761,688),(769,133),(769,636),(809,195),(809,614),(823,284),(823,539),(839,29),(839,810),(857,163),(857,694),(863,251),(863,612),(881,42),(881,839),(887,202),(887,685),(911,176),(911,735),(919,125),(919,794),(929,240),(929,689),(937,81),(937,856),(953,461),(953,492),(967,44),(967,923),(977,212),(977,765),(983,450),(983,533),(991,420),(991,571),(1009,439),(1009,570),(1031,473),(1031,558),(1033,404),(1033,629),(1039,409),(1039,630),(1049,365),(1049,684),(1063,122),(1063,941),(1087,33),(1087,1054),(1097,407),(1097,690),(1103,322),(1103,781),(1129,406),(1129,723),(1151,48),(1151,1103),(1153,198),(1153,955),(1193,307),(1193,886),(1201,336),(1201,865),(1217,591),(1217,626),(1223,35),(1223,1188),(1231,331),(1231,900),(1249,50),(1249,1199),(1279,229),(1279,1050),(1289,95),(1289,1194),(1297,210),(1297,1087),(1303,551),(1303,752),(1319,535),(1319,784),(1321,136),(1321,1185),(1327,255),(1327,1072),(1361,662),(1361,699),(1367,37),(1367,1330),(1399,650),(1399,749),(1409,209),(1409,1200),(1423,401),(1423,1022),(1433,584),(1433,849),(1439,527),(1439,912),(1447,258),(1447,1189),(1471,302),(1471,1169),(1481,144),(1481,1337),(1487,159),(1487,1328),(1489,382),(1489,1107),(1511,352),(1511,1159),(1543,606),(1543,937),(1553,189),(1553,1364),(1559,501),(1559,1058),(1567,56),(1567,1511),(1583,232),(1583,1351),(1601,718),(1601,883),(1607,150),(1607,1457),(1609,275),(1609,1334),(1657,343),(1657,1314),(1663,568),(1663,1095),(1697,109),(1697,1588),(1721,640),(1721,1081),(1753,679),(1753,1074),(1759,824),(1759,935),(1777,289),(1777,1488),(1783,158),(1783,1625),(1801,813),(1801,988),(1823,855),(1823,968),(1831,596),(1831,1235),(1847,43),(1847,1804),(1871,716),(1871,1155),(1873,544),(1873,1329),(1879,294),(1879,1585),(1889,115),(1889,1774),(1913,617),(1913,1296),(1951,517),(1951,1434),(1993,487),(1993,1506),(1999,562),(1999,1437),(2017,986),(2017,1031),(2039,701),(2039,1338),(2063,631),(2063,1432),(2081,266),(2081,1815),(2087,552),(2087,1535),(2089,656),(2089,1433),(2111,898),(2111,1213),(2113,172),(2113,1941),(2129,903),(2129,1226),(2137,364),(2137,1773),(2143,819),(2143,1324),(2153,848),(2153,1305),(2161,123),(2161,2038),(2207,47),(2207,2160),(2239,503),(2239,1736),(2273,278),(2273,1995),(2281,521),(2281,1760),(2287,471),(2287,1816),(2297,434),(2297,1863),(2311,68),(2311,2243),(2351,480),(2351,1871),(2377,129),(2377,2248),(2383,778),(2383,1605),(2393,1172),(2393,1221),(2399,49),(2399,2350),(2417,867),(2417,1550),(2423,740),(2423,1683),(2441,837),(2441,1604),(2447,579),(2447,1868),(2473,921),(2473,1552)]
def T : ℕ := 725139929340121427579112308344450704212126804527006297091421380149372318078889038960399924017393899934810265222679460841126934241169729415454329089221211084505528905340434999562864862297359524416255595066500285188641224769228880216438248203245260022308282550623010020508276056462535164432801470906630990257846508950827103382399877350102334154586892305943495712253049037017367462084835857092790486544294668330099150098812139435510188462023267803318543977426050216016218508589163255860860148746839718756022362804369196680894135538552702543151660318199329063782963882784635980726043719008725121582998521030474043872004345546297298153754417204863504997633762525453237031255762727403279078027408779382125530924781310021073610229859531980800322875711525575054565733166238386628668442438648147818113863600688648850489107762809405682404480687207101881351063297456153930847188527931528558007783227767084376405163714177571276294730892278230817868438186406125369806671599162237947718160603301020853568741526208984598458932894168726546323520332769211909919161923991338255152210932443054255642118840773693507853571607725137681081583269129389495247911956653126311325746650339758185685981849561933454082426066242223072319837085981642279885913766677652527444871177458101577293096270510542251541036779128235932653747569651018998514158829335551688792853080565754251129341102921067847016364507606799946376651974643993538799173430506470495628041131652731279525650993319684875969143774202656320388382695354588911084988936217989523861915252846151791928308119497011846671646449617587606385058722186885248077960037840623282349181784761117952675526070388913695183136307174014791789733300925184445921772287584488730275196528826811429635879060463848973478523218707143490162526698968133212430880019501958279710833305281285066398966674417970384399824033438325353425248377505663460370577151450555344216157653784149694489501006690968490005873556332301488675853964696106712983767207613666091760050837074947690806787608787251349506349619310000793512733217118143877113475878033517908873481862537786526017025021297886050362774486716441279343663202073191037434640280360163660681030127893085717169339525744493568583407878534362550570719698543604612347693054220537796919303940555806102405282474969806429503162308764674007453973849778628872235394775253389673717881467328817436009956864524483145623781155740556442664954041735170990415948354083336763534662653325617801727387071640039281491754796827308379480603406044019796963677094855920161401876265358762152515053564639354970993276149196381264311890640376553489109395826577476873210776150442771717950036138625294897977243481750976477686982429181668667297178600331573988227503472208179844115876161411127111569408052636459613128394034853549096637910443735641300864492421573606896920899907454826366415137181674998783277451978880527449923181468964076202934294538016203027770150842642980235225285608106272960651352475958647455649873771926805142480374769749477250060621718102164221337404381254223105071300667293351727323761966179269067624759650920279361212711351094953767614330227338304317506264874230421751204323620976557355158720867878719451113921531125251858497062852783707345052465304437107923886262167830104062236985580192804608317394070101613297528349818001457610954776629811376619838019909764816457844219770089998481342175311307225142844679594944827670711892802436166248749385126001185901092933989610237125209101535942320735827704870181820197108604038549472155827726323903347447853811844498241572792913584285892175054309713219392082441609057077983100562720941135174341199627094123612574714865464997313083176360436063563602503307694426520829538517181128257643131193290607653990212764877077898251968835216309358032370674648425416477284492071171618388171838870190590319675904883428017267181941692248242168965057055522584903725686426926600655067153537154303360633400707559130480632650671381933291191972329074870096730231135457662959155240930665244462170787734432619412463420311195568482435616692130845468587583276886877541553261701561214479187655677331255466745358620706844040374083365754994376902934867492321201160177343438869598766744992786587300044290672463159758293167153701212754647511697690131017651200935895253677764157007936682182442749791969838499092550045706531839285412611218311595386140791844948656650461057091528044976688614317074977314505830379033204895016282108877398512656707817709631227349189414508651642124720527045940811564303685225337895806650938174009187123730727518199782923122620725732906381726101669503280319623449960994883968600083631884570577469643414160788240516193724542966819200356302601279465586012903087081538157467815183503620820076583346718889727210398373281515413536692118196269297777845334384099695194698533024384139267565061036222659231947005052191239986223834657517416188870412759164178832993214206587358185924739865274713418790292868935010424098824487424850555839855045171314111554429924526200511249964786236832162006345868015292251587021397422041136852728116493788797802269413423542900179548447763717642980813610963193294844164290732030594511466944507586940059801031249665796045564955170473507823569954759155333448001177729238996204056149946697835863620010428335291693974381446218757059861046520764734051950856281129914637372727325393600732437380538282744878819849385255035152387561529228289396827740876812320779133940861957942947346618267047809070109044376870162921104614680703890194582375403831041795392082229762345332933910582486434012196135546683271497996919285141047029567014045842681526571802090958560585489915805007815939279150367540411450785050611674030762527742183693494664951351433837902308441917694334349639500190172774251313427605059506120389410905971457092850178214066779016034367076380832945721193027648034711153309685501369922850396559273328617317314491843881798541304987158265667053848132844998318969402926556692312767244768155196421691847523967132157011527380338073423663571940771869882754216142308983099194269681511375699027896973143440321171150231426537034575844225482489132752536365935112199248593942642321891867981514151483138807958474303529246805661464679630407452782657451393211488134100799686191858330076522184643699720804608965680994172552031260994632154924589296521268032970969392959726113801615071001952472491357193975424908861511261290611330681820559463581452497723301470435512787651729051904252134900431461442639153992376105498348050973662259053040490261238415569782716134097573439013066279398167135888327161346103743143795921517758582754617843623064086685775533154557622396262426903281575043746425408368416918545886801226100021966801069478671514263833214471217618366477948306269171883247830906126186770716362929085189280903990824426377669356169460762890695518643125454655525252367408304220861597211691718980709287425212416
def L : ℕ := 3081187100824556094164577294669698248981848301268046672165483642621300211387580813174350408972580477361472800531809114073499087163747268598835943186735758134664410550218580561693451756748926399455547233103901124276187134104330741948420016600807251169040224422923104141514490458284859571956814892689408034800484193515784404840207900284582984947590202314582062385562717983994494297232239169052016072172017268108781156959520841616690674503032678646141439215011742883321344883614181172073182935014480564443822044897178333433181681967219313288626257535244263159117653083710116445846415753471039572126320779195538549585872419236912506007231739283187506558836713919005548585007935965230224528271973158932525755154772887518603507797386306878199236875804293684300132489495577991014946332679925268783618153637093160125627249231919009522092612135317088530454370247232557741000901440651680987777406659596835027306687344890174907402915285576989985963617752257315449250150116912597077347959538619672789142851050651773465438795679153367799965185709779309808841446122710677376855447291892928468282549999874327589212692321110156865757768666712592273738955701461045661281453913426385899859198478465896776780437892630172499331972566505112534422327428444139128841727407396090111599377113674630205179022363554186519522931208860402467210425534720598348266821203413208990953621648741169726636787620237053897800713506593101868862033104294951767708837259252079952396754673661608424159005822662037587110807688767733644828480223640437867015073462470102860235874538273743016904219752219347808054557299477209396166186480539581068589249467982839059634117792708765162095268194089302358335817165076814435784927580259411619239041637349354939902251444772170872318250215212639469543578210877612289720008084950896326042981458572624489666635355397697386328882353839436641114044353737484403870737466666612571800441261898862123736504896261162022157414788069790409675750437518486619528281810651687535158921892071667967262840363935072070221061928464787196645553320244101951956050052913393587468146818091690106601682439506199098007329105185894184318938344985073342266306759005772770559769788157099611712708587229548555765454361666351580450065720470117465685335091223229495733391975672337137672594308753883760213476767020329621491508191908149283664130444313707078597507354383404264580176214491568184236188127890578236449339440706444646760863824885984563451238410850403262388052412672371870305848246521858866725543376036383490307241929551083466618807785412316524493778292914189383951888768831280933062839396903143964419399393305282447346697650656124589428150658237047427991388407523404651995454657364539062219017225901919358139896370037927664112152064069784692935873696173578669841466824766310860307396048289154694533021139347813238282734568473738246535169913519489507233315329161217985568656858541742604183776566762394745553775147573309064784792933724603327523780808425806712247944661602453248519119516416496469824883355327863191282087040103742542698390986648196971532004573830401040797123204363590317806593215668987320362484466272552932367583641626227078531190768398898944747303981659865056340133839244774120814348187368173640216676159515676267073006107620000360730214946824526863178053631961672788557283246891653276065558349297463504441495009898668319709949903824324394716773198221140273988255732622318408294724954303997232556563803099993183708312086217265431777578190978553004112123305855112468213954776341188166612842999715084659845688316208455165093302600054793592486571603406058496666792381494186546957843981337473883694710713054543639432718979673382389141040800140287998919863916698018447672219800697538412757659730909065536294376081790370069784713295345986454331995286506135452916367983690591663439945464032286352783969068260264305479323420440033663763260059394073707310616715785766866811242131347175675685147523966630573629133472541779344898386995608774652044430731439013247420244367883404027769555328046633277273018975587295023944592765510571657400271588628007274596792184105653524341597340052728925132265476427629854925407147528971600827472242306222382564750251054811140354529430163987219214374172491039412135896331130494499830612913083260859730362408492275837087379855194882309432543279551139870159794276984618247353572156785440979577032378622218844755741493911915100645096933012623605948576181454296985497540316860532249903310555967544497785048770036285425797721963886558966477606009014675262097185364384996774336044078475313540053491996488421364429393839957815763461768943495405544715451359251525621485065268448554371782436761315413924010835466158158808865251235094532847960664840852972946563227308913412388108359680636702918002760453687352975737243403162492019165974648137188469992782319738532910461065879071245035969327085527016633205672428414518046243117421664321825808702779558226029859712508944727938356294571662445418053204285177954308015539324580323812777967991828660778687119961803487274095662828421098711942672172864420813453513643994639477947544026066667984161436409175697898051297335917327250073536848055889571005436680450586105004008124381322443810874352190847138055513696956159074934990929876682049429924660010830561871210023161532239714675977691364398415937667312331345536806848338126365206406434980221642427211990811961917082821841980789072886367617413431487848975730409376504722044512105873179642873861011985014985545864507008571212199304680553918464047278819754741612801523737447023310472978337665836968766814071679541676958613298844309481819488953796099196681808036322136923326648251151052296755367942453252708895632968350978187965591008295083392564543332490747423252002629709031947664289787727121909639518199604129237993261292784154341479163038479925433887273343110300708446121695191115402945140663406536407864493125628921549534743724717733680494089534688779721007683542140956787755878761429206057890175983967162342794724402725065238934161995222916381168109769612109337502103373904065091035658014251588021673656724020435853832486900782264364901064501388643711866018566783807049418683636004943624074465480010968469459510330038325043627335456953770542194987707977799131327919041723517481316656555380428059198737751444304729748636064505702297906695605105698737371408251755033461572793876932405779322283947745405038881320935017158917994640155744446344789351292973048830680831736596747351871426832029998813460814844718351691458249544112374661929259443229151067779115945122163809306426123626381070032094788354899186014717769591026487461153592815904168574185179119949703024217077490588874763348502551340596014582950516474742396874550670137406390921841053828950422619207594627425447931831360091629687535177983207840274942952043421036824324979390775629764018635479911517989819128162854158336894004701326982168979759776875560422304706266117658595418696006826705691388082807042743584616207378289564959083344560483435345706643920353842586916112067376740090151190085204998767817190164141951304178834791076853392309680055553262644364064378282858499366076239023862450509877111580397317716316167400592363996998220432593128877352926335550279982702675025014777768559847491381108097683656464426546891011387929556704332606645813088279847480704218527463432033386913087421317911240723949784723358236334605465309168836828303361704313476714720340116919699162124686587375644112811358586865716040909149804799816729401559015435991552119367401425546693271898604971606652569907731607168334902460666367389455380791519723286029645784967708755204175164466111588593343368220563532908057529466918821424168167200658497342068565956056852264723455229433741822247468292203728003449593034145761723903784415740938297343800005103839637503745919377629936676162035686758003863648128846945881873170488065105812753472818893834806513860967384013899412930061161661850956492471677065332597247292151561697470720825719371156823187453441484445715742932776116093901629350931699576568950188545290375823408444497260341040048037031721286710573700831835319217981664336740390781236429035444997635354689691886153566808158165260737415189398301851820364612372960076800618751022641530191078431343491992507172115019795733795547329914027104947073666645811877072644369937459618543940735836316101359309825669118434445046974072985992290512105057657174328704267853974140615255809603534584127556626592895688822400218708877045775325279706791487992075091238720669932193271611096362122154932079547877208922626340167458378320657740459495827570072669835534593716153039869620201511306190569383787902515175387503036024949404707658170816513356685593543097058608125226181497433167394917904900672988164888550544144847936079587301286049184206628079523275260544453578386438632204751370606910214367480121743105678874812400136753245946951346531025802529954540281283352143990079920649975036342268324332883711624182455169379293399538050625088251539652225678868593816270656441218871449382967387652298848594527494131159319213165181862460966657092402045438412036008064030204936417219728301642102555768571913895384192094062601956526574308147835408052253171125691071291616025501384116480292032877859850651164467950912700353722366791586751783971581305980524467281471943693133090281578953306404891416676531480394431990077075765997611835212579624236771234882528971443074720431874801181101442984712419534366729423650387906531042725337440934967006572665836881262169203487025401994297509988337778957739811805368980588981369072436268458921497018251118429019615630810383518347513959283297732862656994135506106320140314666046747225384594959726515524633204814613729036575949924680474376283912472760691657383891002653210572336786609553561146122606417345453803081678952933937398477328745698568208767949997593090432233504785613233632775219803091953602073762891969175401675735058113117570020283506682066949049994500715960206941203068742541758347371377300263675564631314114129795289573979864302753993799673392378627745681939634314420960796750403677584947665426290243746678626427255909145707104416571899339007733656067078669417531790717964120532773246871690009522447138695541721223000523155562455737483174779432801422965456078793433515452007654691886634691030404384784739690293840529405448076747205787279815314728884992156641475126012821677521674466430966459348295599754940084996035480296720733653820590636579503009988218167945346722866978611206100599340267511594669691981493151440378755306754735754785384852364240504626521572501979833965200366145417147012873602566225054650154593733533382383554235807604703240362716443163829560771983553002097434162556637901957637538044872646148991038302312836951965021879941057006107277480829157331280699930396428892605142804866436709156623870876935551979442835220001906439751816920472688820736995991688875869833878954276365645860026583972280603094498405723492122381501312569590447263097992614578598202479633468072629519576645860701212055263313826824914292874465487284932732085658593053223053460248689960428675639001112712278426922490724779886531030328725323306740530484482347420641837367335932383526147158631475539968507437915313638424736385055981690386481118921601512591085951346298600408418868754461325766101179029847973207974586634448006197421741831244886686916162350094899735522121417863132674798761980954956761033509793494260310127402155828636609649452740376661714869478351078371297222235151158603855199634433662608705003614294344043148116199127879654770426399555954958391465821516532445192522128475083804087656696623618797915046341824364329422675014776254243189472556880064742971619300117119929597450883674670871214272137859392288444727358956736981273148870021317128195329568468785457870762738895638419757121160885022480230076632439893185172518843754494227164345115359057817686209545321259751109763223746501138551888291846481205421354908063965135709142601645483307926194053892196359794438895129250483801206852520354691008814795141507828662613279911243464177301490341760656832752021580652797327981239973406293429717440491782522626472762318921605391258732093233286984082974236465387159738680622682992533525121066787635909572101834721089415249483221516204746321825676412558300293737770184502563388145325349902029939564137414329041986773105924981867292159698760538478886909784139519996957918633784151218755323608515521113377227650500362281113782272813396476023109365223597770800885333749080287102140494384397280164315312843694111060908005037396453708325867909091230628387782521862827128439373854042725375528220324875042874400336322876264368417742171309641150965316364974679274122341573335226169761747484708767892382283539597830915823618596643952905282979051440596209963314181049726925298830687461296542257522772343023300301069305572248753475571942503195869293823214311722517772604323890146833304524518292660254415015228594935248588260373813422829411662013428395754340835162080738027216520063862329690935314422380957146860360901680399872954715371821205449588452653202957792521932308463354684799246114791337155397594593533693240087567150398788333599139395458064090295057452669873773283987186041898943090232030836535555179885605762637273282023016999107541639930260521693410298838191200925216248645215153700880151839220614722546752521576430325746550159617261407049630849953922151607079533056310606671790407780023688220838244603970693984533567960549971805344889341395882122364557360410712793289504650008315989131791215298110133934720463394998353295597501412410446562945088848915333908214237217571442209838150319119543791497745191312401956156372973805285580657999872271621669068609487652330548857212124197950930437942716681612581727982442416462988236333382594156012190769752457532929821660573258281082670632541763885717749735943091638382357107104302305342351616267400010862649282133146433371276921929724206454746869861724550242142683037157870301124753522770577955112175929240559266781738778290850573553509001259827572295232907120272799396283366098899035499085163529322655207856610188708205200175009560879510494553882319194037711395609581118750000973783426022571415836385193857335709036487008401006191511008972827339921216765731225960052387053691752006030816208931440165452688527110208561841219546693424159736777824446778139313078534336011592392710114156431085205285676236973013963132373193758562168458426190955336156095301260705502001428027485447806468948077797330777119290769074713235257569699329363314825942744730407132968652255807923612382882664613356528415183230161916298412731336463696085831254657949214562386838056041121190191291344889931676250553173118863337714499535401402165132203535847304047106481046235985384278489107005060707063518374282048549346754244343782016766613321481804629323516210983146379390890968059538312211184450360049397201435217799650125611241931598555357856041420138685157078219476753756991424769389212627847146819172023454391304312220011137426140299763856155100129096035844456012497858459684993775071849297287974752218469890465784726266329175864395908214882056379661627862536268671784061349098834958474522305128546849307083119707372283688430490408090874739854907352138834330092615236856811737645706935252641490570998678949842616023832094790406095273774233217127545652955380740974848543667371016139430339645157348626968373988607545262909971754145710916173618682078456093961529545434628613090708251167284327324116809616587532337831413348699886728219110504826189240672665819964396685446717062606934795853744986179142849914151071210069659953805045983626997089838652020038653040531735695222661172280291015281316340902465846952557054305463041340912334627500430910724108079945055415555400905008008763814300905717970591120300651839555666818304753944090965631800013537901004704594079224683359658818883480940790259428170708831474258201556788581177729681867339236699952027406517774004963613249091942055261998176204308575700819957791757159268357879725367355664668660156640518343572583563025611356296861714570719088520053808922072142552253594170290368670290814899414644206585039558584516155203464024476803112590555289225988668977293563325371408478450437840816183337942866218088185109255594049696346327924220027096308725471480985102396515134371383527974207369931746596710319793797144599359127907480682543844445686872194599066576412169195924483292722439304843947547777310361503496801180710691414366332804247193568204186295391243440582357187051969190359944100769941808691784547452548934866918982283832951489083037238681290655488739108766837019572370504223521258491220366365927600230795110235778404154202375748661882087383896027009258991283184131233680921474521272316684705556389803884910209372619968711670436064484333459635081615044507104474027930681876229611350242401109330857873592656204945585488721476743708032569127567462644922457175999186146860225790519984701758901899155209439165583045937980677388023809336424811362572243648221050693600143414209381279645443016250894452786546353324802179671113718429503597316113827438652070496627224790688863055835762036294633516493817437275297018124191718675558761705658910641899150870286172238347399166957752996451522651828576192787745596903067670315483674068275723120274706711976340794757548546157456984010906303307298901817399956604313377216691174637312470633646651393494265813872623672692795110758483797714727760571103064649334879168508156342394022183564905448835370632310330786525081834180089501831508685814754588913531410223717505211920580509425942854905640667055746015749148419874231679573237086141314782887433805827352899947431700841567930966172376081007526991575716140074864447501026053787338092711300688191575021590317715898761205125813954732130336516370708339179498050609529863956348003438829573483178648411975810042821177990391632843647560789810239520069259274488075368659961549224613659926561984623926197529044460649246565020528319343137775060619404512954470289492681756127245120283193247552406851705666903235708125144962212385265023209906612548346399200843653931772995034019097105823727403149985159205533114357665141196367822674054384682603172970883716846460419851409058365345753649770697993822446400345412706377147362396142582256974899743544605861554141360684172650062337660581735809677862925411876117074952184791526857671863652223057142429096042985458606674138977733860998550314613745348811037013410466538302574069199705939952299864584213964917944336079220957903849417797149032577465335701833560614356877226906839429039313010446380118972641743093006012099937025646856676406109805560125585832125095340159391737955084847092724287128804520452940172615771833384459532692985158287870129179925645782525971594948406825927177894367659911114395936125230435823040940531166457282317994492298264178459154803831823793896280045578507600989516809451120919887045855043653549237700952529484438402230826139437587957103366390268321344114438605872831173389628009777096829334447602208983553494929697016553625004513048900691438802464338989541071564033988554222508768509397187955698068608461173751677558587110117061728555044986966610772376317635565866799335941321507480755687473109090228682267556199647287912757024291340570286964269373373975050792856151426343469268695405775174817376133343575544490708147550413313012854507755642448987591093245774956078710183582897197478458988978788183384435170530186441322973377215919110489250939326692384112195190433429487924552933482102599956639483712192081234218953830202853640252756853627190374685886480070443724718431349102973951965727416803923698950075225204400201843952136936667294699604357894501491260752739207537394881009488588882303609395545863571780470700302004659557588503780156196051605555459352256796818842112176669794348454109262855715891244533866619869606466059227321780941996581642551537319131160325340217645263201386264023882242482016680321270918136009639071161130697370912552296799210339202548493702327702295376592119963170962666937058010746548931004642612884565690571488045577627348202364482256950152050612082203988553592126589762239058326726850275304311982946606417108131385480369737167764416075945802238137776011540905431807923397745695897005703966501995817475071360735153530526976624535441357626202866813653416521671332590158740873064245020507784873853392435369398495222111921622265962508002735261280838975780834882811032685648601594047653727186323617331030247837461780424678496182332624389556112451135301568554887502083200458871163965087327355497182066557528573435005575414159783243639601929943520463976553213499329376781141764214698283591371268810799762142508906404846936761470701247763848121868430102452362733066506411066119826132709004751692201721980225945179206713198760590421330603297489340200374747897882415902562498714023062580349784508679053982908877994504365226970629383506312384077735087081051787866567158737776896073353707505033880767785170258668354807893073536776290681086216052965620866022660332348154192104266352494722761713745782853271234557464696045615300117235814557515896856360039665991317451023407871051598835678299096164676400176076496167224217830077581514529830742630017717737318540621217920814621754285210147252620650170195083120695348127446136258005783434961993709123958677186689427137312247280191154467278286716164204278510613136364950922019537957210794274678412457822068557709455643592672725574944708226155967051321805098599521807270221095973767589316232619913165482391231788054222425922712953331366964033678531935919692190917866395174384726268929874182721793572780879287949007471907091635297709772810953359213367849147925115085692916433611713594711515630318648688625774179427198289865571361736722512286176602666207860948043387256181132455394058822902262411627782424205413288643990650199597451082549935864193600699669743335223162459737528295962132178656693594016223887934354049747802111433809265369539023079991247718378915016523772848202301708011597524135225321608234618114653567173168078769092240838185836939165562724038701753428088423140381436683310798503683971203672306820361453468122324026244131833159697254483128150077821881829202762957118653107523097679780964019932528680940399828944816264989824208521929183315566016749266283178572214016386046825473151923681861146727754581711489613218682542396476691348137451828023788394478361135816211924797668022156245637294227648863089855451235542398468166216936091485667980216397684839084538079745685503388274319272320917227700566860562575055967524692703983061169988843982914286802666887069362820466124487875159780860999817997556585360047482703377249824027443968004436652598162147462576022325344377620247214907958423109515351926931621873640865811099310471586786034711162885865079065341818277633506371030831740255098076122186026490445717505041935259340893654600910153133972133650901730280077290434161369005877008290975712683379597778143340103177357988497791136386529738012669198736406540575774528895047646843874687926611040365097975088730308156197789379898362402990490463850563768308697279267617047850832039909730835929264873626663881329734573761336065565371828057962112021494703091083479669227235350285961110336916892547370569088702413383119397342393484770517929945551752762436510932905182549122072758759172528237341364238907588815307666156852317834136411033885484094302532294061886296777766000248662182691738141031406359885498787631807956315290587321882161910557160290813813287485251162871684020781289528554521354497476161424935940619207616804176598607729951075093405977222774755262412058711057397865992679909100848816163683164561376804972122154197434986871401902713680314686573375463045384097858857889599349377828029935673778697635895403171456019375226492098266306497815687474769998192394423975224463675394816154878224936133037204842670861487532787365244825060870872044258187120929343151244548439936013899749258868710786426218863451900712072035815513840986962627296459545367401855373466631178801665971054618216771017720951129704090942503557254907840527844608892927535160321599105325634941687433602822574336425250269623182385456372249480600030819590729232646238253683778560423870655347707531044071461342838222676063145333655845673634368525492726514173442320952035931156646997690282354228106220801681540522987854027361365183344372336093920268570488238333428896836282075062310738386187926188643847428157238908566197990409145370727716674735477328818431030400974048814761437541095897145735435799771521065033550918108700450113006963278887225231498062125773772195252323315974117258366931382612147050087374920296094050731246227188551949011813349880756738673205473005060284857692903310456222230036356763549951858909130052222636657431350497177337786549736562865072645019519640840718135074034038188246531037310101191315031493496464625089373403118272428705551150584234512970639134997575941242702621065032781557987584868043932829384467311708631406998229224887237703266257109301364695644238610412618088271280973683681623306812100475349298882481992928062809855759472984292263778147990756860092490495927795164412060217863423784153213670326134079133623485949160059867222162907282723487792159648806946376863649388066044232067174172027447541397930185556335245120212700123659413212651301733459569653889705574051915682333627305966752261531448257908358780508504136135409093994244820060493359661862894280742885996236181891640782520602370472676513399093507397336661572987802790890163861364262210635923272048226216815625408168675776995595097413478846873790099168436527604155445037506328538281965706840025021936218978786006202331301473956535854473064686303418730834724300332756221612173634440341287944186787005912245272496866705408188894050181819114942377551875334380525348845821756876187817741493717055658049417870920332161506586883489884163846050810837049655569843973832558780148528308897923970901824901735889798719084125987450480148819711497799471512257329030226796988204364437639864796852533793646383295351500748048612376696527071367416094858002247522843663821118469289789120916482643256831335760646783687923438310798002988694050549549202621901131084351537333697377634645743568709719667405122068816830298095703214076944863191051198468626489699876632319103167716770767052554652589500680170321329718274977603164296041271404174224465732957664081165764340097718639288426217764787614166925326017518146341057790852430214745647044743447752615000232984974969735264787905802078978281728709575550189753264867149876695099595241299598393201969004524191406915687922172321214428642757087137056030184918750716672093644580929989613549844777993936839392733695436729237123614768597045885082186514843454043219501288882326869441118276651914030959468900759002122063345801276092106715131953593478508447290191035658220603531542824492048762800406111577438165483258918844419690459859294411907080144612508079470998644902153216037447231759876527261987827174963516022795414225247484953449853888844149752738363581604255255311417311908633416210060572032692962350874597021298160532679460930723116278951920658550228821672866613936765576463468386482695470569107458999219906945889499407679453104114269562801701986466521092550161607318119577099392744638870114942883450829947728144075477695223255134715753982990596671366645837800095480763409868850096129237670327622595056054141748120753755780512064476833050336128650388430560980858066666563143193297316924396864339634182406948286655723170771531236485764606097188147359866150330662055661868421911010728495080314478011834319143078961322535639871838006518363960135850402733478718568391219057674297335457707985572547602155636478217650994169284566375597770881894174163981241080703132288165419390031030623239051452279268412313564428239618522083233109410158108961678310185798244834820862430392793850164211201886558881923028558517870871637161548530568545217713999465284845234060002314625504248774186539222951985556221501906752764433038732080574842644523254565514455255609532286357993923851168180823740631932941951657618296135294811214449527316350128116105423698872424910416661378474483219565279746217488723758437863841093823295512951827516332942021416318815548279537238296301860037170964290666152336967758805531529092535838723587610416206645039742579573803474374387993230717744311656147724621647423131907462157809034214518110931130324035667191724175873261820615591262995217384010765726365242058986411177600582865952675208146327122233788460605546559456913296326367126692364369884084277929197155076006399613707370016183225376115037003418355767403957270957084358243924762239618447767246103628228232849641489927467579199525821728314100981906713582409079730380488553961903070774549111455946833703845999421685087361696388912972699817527137372787189425354255712184001148951732384721637888755800321855046595567089478549594604765642031006366094090625190677374785031226146583380460912499776667908938647673603751978562461998763084492944362975395964603469143113244960619958391453504563217955149307999205029498769040371281280203836688057743908742408668755152322273587359335914028713888956620728002252852771458367404650886248660992000000000000
def LP : ℕ := 188100769387033021191612482609913518593419762262702114614037612824638206380455652941175759722925485929878764660221890190406609728091126507674585593290719013860956918305632317626261641806398238677109817339834340804928782990009429626644796108145158283217249962145695869258275073852433828329549456436598814623741518630946827019273632674554209622066724463380669877943756005079972416680349631055279608293246192812567505139723818013027065779195501181124970944950726473680486825555544865523165476542957333908510020171423598758586558448430727319405882859693230523215449345367558974422404929618775560428445117331222431133011664006487323909121159787661610216417967483711860383635435654171481147469208304874202845387270179963953199110844591166465510994999665306335078390743137227868805300097866143949234469947066217706434765667776278820493418134441764713454951867825132775273910738393556019744865110657639297048406788396147097133723029474202518008098323707679628088694661834418016412844458842738736955827547711827766081278564041042796795102529606237498424742639367765101771589024142417090461213548332353991275891518323387369960082869136643489304762956439163783339569764111294447355125501927479884779372556522149171750691074758606766552882682139695998338048362196428131303428859290463602500244717221337433484092844321506309413750369425781275846474325310638953275731263220295757754586131327421998065884649183319228267567559753274882413517694528728815950891405591676504174268493384756710371392966576762776549497884013274317505264392736377426828324120160700338909229453813421464509947283269638342396910341583954406142314377966827986636281910659993033280292979536107415387522180130799874533510073370857836139248457287443054949897917295292900019905925086411444912240896101477395235617736223358178537592277834177763610253948006102361019630685563818632870737761685278723118367918253747232943774163331203747047681320350421415730062696135015917217744251847385560008994588783907920927827900368438193158013169539783521412713896696401223597170935820035126709150767529280365556358303983390493470814886119613292521697654231435165482944767182489042624506926506776499664589660515941336613670964780557001135399059945696887406524953611356534270429258196478322358512743350410131832817151171325507406330127668226879653244659380597704176078200133273691418452578507617048560708205992940865978101748957370367499120258794576882119056156311403647405454813382448385281409303335092774195221378758076576600061895561022825566371792079793185343957531310774887210907158555713922047809311789557308148888376232296267953971799320406157631479400437443646259678389748393861915111691992334764532708068843849158385695194365476373486722752124113088217558461925095753306222102460664731792286161172019034110706592900909225596202727960879839448729772265255477775822068879893642460621293631758182754117801038852351722099487438897789655103306924753477300910171590125488711115828065871953939225140574190873453991737355521338168018083757683144269433214989670786302909903285257751584548770143728118171969590266944477459924097508003124103650977409316079734169375114792730473411112531360423976987419357747604988503010458044356535190350089641272359671596863449781730638852221999763477442928625608652730154033603061784942745560426946719573722768634051913412911248522818260267677055689096419154335760483585065485082881933778531292603708860848996798011869936843286325941982153581252612488170377843752477876775576938233070700314439645126236799705031599475636564478722899881912901010507668394041142737591368201970766845535200891792538561004403103652606797573329877371770619583725744142341311236838080388026212004394786402296905445000570809205637984722548751173918809528633263191351138895181450756901893686962189548286505645480826859184005354207970192568115424002443983018793717333324540103210708207723974695047053904616225431199569678578160472130624395784874229038249783656084211545135574067713649078006073037850795839651528786962554467245447561055978942932377129327949663732729202631295097107134663475728598656859229189945727508254094589671553818925188047303964447094020500213075931546430182094454138468170241632462744770035108119851079151663003162127563377640229026068145029400974305220307397741199887770979155521038325952827882606727398209324820847357322889213447335072138937050981019141610300418854700350763631144019339947195602182255823257596142407209695888234013938650180379809054262628991495354993366679707579870437492691059242737915264694508674029527705918540750361802599456412773975274979552552029346967067944866384340832779890781223650142259515664819020206016619897616429999884976476985501258425149775382878921053637664869526951047077696072055747751013872640156626190611180075912654904427529061881186758690230442023417608265353564713594152254311509768519271886603149333123455040410932425959053234763452645244253303939461649515214226128345556461982527532784885697372449791628943671255169013237483533033180464136675760016515268083302418342649662590914935277334368783150427233074201031799452620463363379455643249774934878544801764760942963135532360784206621069307625656044466079057176743613145680423418003636289362265635465760991474426770694808443347652697276449624414971078099624318079961891812168328712389115494603251125376559747450952437897077850276142874799277475275622002123297174612025309187373262198109302205878462731339103523730877807602904221917010259312946150733476545265180005404350799863585100041993547870305666664518378366857470445737238896878146480059097902946056830696549803764124473693676208670104348874947220189191296345584165925517867474129809496972666671103961541353120234726182809488460854541173272690427615921989210757585157690820447280483667371505949952601402796802590766150640421260793831148147597302171118776642898363290876129474035959582071205963110249905199597621707427182467185214566777024500185404379494977398044872531192861377835576242705039796765098330793662182987593679743642332982489339648551003611080293384170859981916133979167466968867994989974292563647083003245563799084520899915631493099742389520149436355123495533761413408321977136412076702711594463599775045049767911599643232073075294771682102994869454835298434370469849068167203569451480739309288818727613951674991196682824535291691882083441077033470834767170226723678668211009603786564683699907329337367085539114800785694434643871782811518849165917656974816780541588936248191144011649427966405460829101291711398747958870794730880752984136566879325581291800230536322714164790867801485224880516514721590558956894369841065107045448616307447392589666937891013023686866525169131419238386420603485709783203709815999996312850372432156614054539816716440624841969245283257947389743139958497645010366003923618282599403360292552887045389867425226514939132934688470298750820158946591968268086981642836915812273282232733682820024882325861176019622584233093636602864155044570792261763262103038905493292737554957867664686638152315820578752976491726770079732064180972290002089248327453375919059007396607250542030813869968788215691249456335913805890467485272405453979924236503065306573459585884955754267548518999281405774660713303351607122365657072403829152848644486211474211040266997955767459273840484342810928162336365896964017293233036676199936324367223509075831082530521632381836337742620727467486683547540240398772761001938818972360404165644403963475653741659012923134844272153723279845931081769727910758335300010166033180528020304694643573063570760208528861501606886988021563795147181512819800901878089574751998172260192774726178369607044522585461189940887369071424807832309718456409614645178211164662427186857680549082512006805103516362715847887406037005780740246857487649974336102183986532025293892642907796673748416941206492279754111892668383616839612460957508526489592494972516578314309074135307258874012228670071327497326317582059966120017655807491295649920433672007835317441144661659143711468276832437355621687841048273328622764716819809412208574440115956520417720579226004190262290194359420980008587235263450041561195625799508640646967847563627739270500260545643685050266703762683007276485177380672732643573489179758154497252384724141672155890020960731275164890388897793875875112854843897918114662235929978555296483852622368982726071264217144439443485925002269384407945689255759162135321430296371409389910987639742133420522911117691069918134296657341354068571816067364446735160853276709617108292828522126782775301684783598059649904014190367928324034526341983075380207970701382867736416646685215138913451694180972050082908430603044558016915331186221271459799220811529047047291145565765074872253624615076704566598633075938183864329572925197705955316470022716523403064635383628883175507543933768389679900388927133675852749751405327187452485904944922502593769876786599941257686517691849733320844377764521991277384313153071585096969392409265006528862877440901430029309053436329955144190466942285892028419025410520690859434348939899895090301253307245446748923940681105266191622759627118570955218697389458177363516549561165632209534321716924161870043398221673516533037109265805582942050434511209468614554136183484374896752254612699753060061477660755104193528314950460217336494003225899293391276022162316366554255905400208349599031715904111849793206823571306967754720112543130327832491524664954314287779839482688451800853241967394207411786591107545126352991488196625215274684840470453250970310695955514369802124570043715428821535427293313280232381717818985004579456094822294529099770515590841950733509928274125366436518539308695682631583087237101755352593254433167664041161490839048022228528972603627082552284305883069926269054733612259024582217341722206789778349903319815049507332623885503254738359565761689864072520312322300160214414342176547408032128501460951537741759111408045587400075036168903824643374003697079865437209758303119942833879630577550676619791691352283863312042279379243189453858551468976133752342832791040054828708290123713496811064372483996865881605181687129530787984547271734348786391254801981918343838459660509441828318269219833703355914037876903787081451352446856831530626620000791087261448868850186275969735474825065524835891568292666474391151402318670998901400319528444317516615835220500840555407385739584038608817677049545517758326164330737689154759536699541516082136586258297134938569688668704339620947150963028928556488315215172087694753025442899708505974605767339204289168833420973217496912691000465911331274362665522430608604542479406263003591319356106210065061414352143239958523680711149204669916256231649123309360621806701144782618621845298488848387640837336919198544729967352139232675204145675285762737647997868949236703268327403197880266643520289725034324111462113124656934468709204689139695531573500628961481197623864883067926569785639104507898475114024603212946515219585809172541045537562173056588910847539646087271922174986984185105546478467716865367322208433405123614575632962476676644976603863497288865479184925383957435637167871919103986543342801266735735691836248024796376456937672869369225873467305619232730236939850624056476920693988601254545500734635561017617334063438828991948621566350153430800520096101685842073407235797877845621514399962122078778447621279936508526185494872324102969272481946193274193845399765467504338430799111851851430692487861800035843577283034457438799718176106738526254697001480003641100050258507695178046991942188465650848045766238868297843882377297652954874809439260908537738352267196738807425716155808008808675036624432037066962896349385549999541751942133014986709804086362540698847859041870151661386119305666036097291243920299917436792152637776468053818348128141910825838228649283233306332304702296185700580844982717909348842639187408138417119017761487260408369183354344026374716403631780202937716861567315860013225021037042189875902615648225267912957473672891880150191585547722103566297581380136400540340542907619448355192859099075338771272466399008474815501965070296804155406275600568806033644555675688984039482372424370218474765560766767552576672342233003765603979625139530604604421855030656616297547813446209367984154607568203950435334045719081531761875990822514183227840861657127829335764740208648430640205016031885295272559151386377518288149740214225037092220903529325169139438118146980413265448181258363487153907560388398895067887035621838047611843959593504041867128584015089298364381752956020492838894909144668551781091529516664494791860644267530204716044577114645783180352844712698060129538497462794658095669456038050167315807437682256610129106082117022475634704335693081761650630969836557279427573691974992274493317777585665953753193201562913530761529691570306748074820505427862344768774252544243475987907147846028018362760984863449216607773701317700224123415444562328979412783798262438767088124746713605085267692760999780836039378293076663115663031799077823191574325273303847744116310883822979499824376177021755231725889343775884329528752075942094764704077368187156247624365775059697855384781202722674108993253192019315081979018780309441718880227312042152075695569079110173489099538899888011982932810392830103152860717496078345266527096687511963376517487126060141570287897094652697188416837028280444843834150917196462934025183724435795633158727454091663504698346932914133539977188622662207994715114272618493499148443797184335697180001757415851066018134203046809642820660723012457055261401610150452541439227721197293779132372119043503738029230952437624528851357196429791618022813422599693659199536849945930710007234785510111960276267558835067101281794100712606829393220536351779062172496606850352050286289868195945291445451255667461761302047191016234085262524476652768261623027946048463942194285891324486912000000
def LQ : ℕ := 21717397362267469908390421967049431389992823031965675940848322382320551033441943443988919036586220256900815316983994588714204641292231194226582634761893431785492250751002359679558242839415430727174737128362384691138987559879481779071666824098021674589425962844617450664088445003936760088930971095682888464319978718526617159950640572396613080073663626205377191415020929146560035100795982664532313927021629681830157224826028120314356706977294119368956547632995452433658073652755045561476481884825274155975260150721892732844737955605839840549476574251973212423275001796411405684392127120981837668933501517298256701683347023378647804229330981214510009149688909341689058270761850044238863082810923047730315939067481695484434477816637363080399104117275599569477913144034349564463550829193832972568688578957030424174836404368336195217340122495379517194658421005655564460506870990303477179879889554996500865100559616220000948557467216381852425292170849886983530457916771008101946301938157755682665144272182327716981627637819782485878522738119767197627857860941448673117897583702731443676866475767632393318893429281601230147722428103188019227136165534016860312791208670730273519310633125377131864114910447698973239562194614300541723784088478507180378680240947440186895568756762117029067112449696348069015173389600007697067395867732484005541841937019759523030030968783369513638119800778002849453697030400912197708714880091505028728837592000130620983966721622851855875760529915466125679719161506671058051754193956484561200002248660183014767161477124910452084095572648274161580877260607539712802160365797644771136594759345818072708341518484729478081208261746573399888997908244289520653930948478021901136866719615081135846353498549988471066372264094826778601454361024632676936584407515972424290708366573039333646525558003841552566773431799717904427350806398096014945817692495551004032410716796091584750700632386801295911967784228547875889081048474326949581359341373769084569985068126615581494101818662253291934552057474550194519633956753389850200953433687968413634306532132717070145201376295793604408927132434713836515146632102560661654432862164902731156023335541970865051173267668331410509151147035459759656283161367934875513859528163856048592127925253837958457621014322930088965190338169560088493342972889033715325762330049946734325960344571969967575887285731517377069650358776681922783361795938814852727085300049880482948870866487091225248268015069563488440774204220106006791713026417491723683620811690706551029873085213402795503724360023874209482580702659301811968322838272504781543842321763543833748933245215665974776993347487417874100577195236396025121892431155353349989905556945585987843264963881351467824105324082404777480862720832638542664315828060809183351481590380916841209586693636260184792714334274906108406298597538022480300238705341132333134100901862383929207830436905890090185185676253129684363925697663967893387899102994966645954739064364908119359782489678396829948960517784482259965082848333037581995195038980208858216013797967904825300560456634751310960346970505368411963251671764708860535593881230630694724426386811469620097874566878062861752144911603418466201938611934071290691640364113356037125237172865357986024642394103646222495714980355979034455292233797779367264634590168625903338295713859438712636594466455319292439258222571625358497919997713480183288836055199289105697745747293621745699575486507080512442185034728878514601081890629662012124670609848889405143919360812438613533680118126138915764776026498888719658517072224582766266269420571397175554967221994365617183409967434654572578473176002320226132874292299951887007432493450198220326314188543972179148547375376666008724621073438832002980041035035402662880825246909512635299450231507369740059723796043465720442668597379899990676567960259113863553871388294012245636041798954779854534368983241068673025361966441848731322084560420903634827482750105311583093561534515299891959099553872584880899952960269305105503958005429632365729942159060404696445065178614952725408184193606364158971713229613276825868201987674697542669652571101166065927777466363131087787158574116799705973088374133343649887062446311249434427955327031923077379274502697891745872105933401930424730087208776193902652791519968768625292003306386422791044550937890340556116758217909227151531833061015567921162066037861698659890298072095490567345800503312461071004888117572729803205708201410009188734780434351593440342427638930094497042085918558285968367798867782513690372461645682219591578920288809258488056027765930489140968340101996448425532315261364797467058649676758536159694198383227370151839406523572546794070013152431937097070954515454157217216624628090891838812844025852495444444678556546967461152112564136355010500822642847478015144920221833992704654458243143124221466723440204334321344077032386838093281864853833637473043111804648873937883161947042802815926245720450731347873320678151191351218691216034456207860374165241683196898680538473553855245128382581835692796675779419005406291369644018287904082089742985250947751016451891802747187307384351202972956980711322193072849178028668778379246390775849563644074619918735892006135430640969684358129376576318022910218317834474409024759771854277708853123684808096584848441292178369276169559710034418765477227635030251658489814217732933884526173696077859291916534924947152261593735154893621867298299512657920257657997301001694849110487564087258318432194551758086554274249327639974699380547245144693837954777620816989713362167487795467383382129064858792504389217624434230705577827876608940932060282557141449749240937965916243126061452298791124796655599445509343443387571403758220772917569658525984388206994969318429878469715894670742267869631063897180783668538961493304699972989921855318448882004386684325578976112913284458803151810454755225487440221689113058024261233867838636900860433586900590056862916637308954108729839725713507669942852234009835821784295738490985081207865547175196274006135199302980816891538286724484867021270847238438928655930410552180445131826464320053200851090347111746384686255621514157208485143934901378749184711319736459602431847583103745528725135586630723896807140924962942615146005372042279485924154678687185190408862858621387805937310253923475123246778745058156192016860495251164021435444147382157573442060017654045851542112354383251548198212059284670512382848152196437474652294535391755385505649604606756475804304309571971941826407433745470290909891114806857717680292731596381787175215350518381921545959873109980757107097842584493933185783295643062878343478685277492729119695113252046036410550780348516749657624631264960672950729732384615205974949727283849459394014470178307284493781370879277086438717285633104649303072345413798934524294888677511420813083213088751430678685304464539239635718281259881799033199908870558409103692983795677104513523615769713579954543156087771479239330031418480778821964975230708053755112852284945404421837805161194717429229225460148785674204445280579182230964003645315141657889106502938299677225367054707668604903756796709881692389824741736412413737384527515941308155009351241995074801614295152911576395376200210879896195911150068370507557155500094835685789358805622712503282076309476712538999947030259090833475291682657764558106728085707940550582559459835977730064091808709993162823583632868176292587198512311369535777740990876452384216075817224370442641529435468547664783338745143379653373127822260383627041036116722730284512533945552207930029694095186383603277729044104465106411733397130193627045197554557973643918562650710436243310434318133906278634977045828210604838734070374844589156283106039828843852932432716948781337939240384009438405302083324859850482124567931232524555344429765805925756060297254244731451633503549112871161543869892654926908941090315282213112625650801005520098636484989129869100567241757373936397639427247065291587734519139136265244853667971595529482484160918064532725137731294709009343910735596961025706563381174633877809415670506235774556340285334612531563531432353188830792545142589175117407238864207781306418482367817202067231775165292926140612077296195247199957540962921755923076232930110347251057790143320911750901057634583335951074959048771874686149853311534290272898833385510656146255845724831961316111492290224654505383905199527533748559929575236831935040668300797206701830455321257026521716227645843903590036241192309499296156211134949010917804046239343686254917743740522173413666468819633820045274940411045282471112851586608835635145344218325627099207044583880631436858436492499340910682044921630559708760953048887685619308721680135355665620790307594824488372919259845668483113846239439451875424193500832713767678186762624115443988316703011866603616971627477376424790954083470504137644677699456911623417703732249755562480180625071059773585767742117914567782241532057238152394361992220239019480863607548693956920331175152163456557609486434004180637772753105968077696417465995563903825178776613180104439355275398962252857072233432671500230658371500738368137452182559031618149322943086385392303525304262200977659442152106470001899556617515355342749593397113689973249072426621454555351105852719070843493625400111494616893549979779020176534456140793168701752062696939985960951100074896372149437300210850198455698158412862201308939990958199588667089252443060987273410162284688687580136948123731398757462900823045212484398305644542879143616203898462739391395931512275953662487997466710656539127879060178155592027189556765559584419723042203179968029200402976698086144289367669389340133404365106276865542411427441932897286924879811584054713773583780860012505955544088109496213014182051588437125429932736745975888075088323853276523941510052374090698343903118571971058772127879402564884669043887918163318909625247438153304916200974861753813574459862736403869284154649034584796678799745104337479233918111076264390410104587845899283831947298036257690862300071809619769240798697937801808150796980025568209809866768890137757658967623520214369364792491590779995510880067999957307331493189386356383024830629669288932069816022367107301188945186576073532112252399606604047086563221529200241484508737257953771408150540360220192584124156706254669665016763420441488170925303957266047986422879868658121227514949227427523140073429730618149544585539874563447475972139089675326664827760931071066948715614038027525220415805603413784295826129353212498584192334795888922715837259175842535726142074293403252592712311823554840634367639609400300814533137821489091690394586506138221475702281176255187949128946553990326912556366413344008729040534169903802934147030725301976233694821898543976137546671993267272325525706264270767945832176836001030306983552920156974152637676996734095002931120700074820426244176318351156067981297729577043384027908974522396935377311266120576041749137685369455265812160421740298701644081409393677894062040272454307413727915329559272836906205927780511139595425122991409678169003579110059998529105070291018578294045786613543026813389968204249036094532154835267200224974059901290071919351868490251701753961276609085057579148265393032350176784700505234584526054282243635361538595826835213549484977148333536918021104376960436711975544972900743516745428119639871012175468366786322891819183156452545397658224571705415863687170314994646017507669050818903515261806774141800021583522787567057536614283470347213756954391520824434784831365609658999197489218089439139017897672566991933458019780159695151380945181214191796947968761300953560036228974426564273116226885141953499341017797625797966814966191967353325055045377924537180924683413811250576719082942756933018927665371361146965421517465720535939445623480395090218378489527128433110726876512517811571840278765677843850081194585563646261315408542552102582109918882691716967671806763135325094070943662933899799978656249196421823906737570663446139579595303147096292335494234830343626507547272831762285581762946887288505613759194413830147132446878311997974068076326807540417223073606262878630181718586219554247005386805155658605417978254615534544776543076117276775852356947773525316228382103171210523115509228860109694465760912524170465514651363647912198625389545676982587494704715111109872308549018763377145510541641067619937118783116120676789677419037927332665759221121709483006957986753973785156864670080427319871420128271852260531280723760489501885138558386108118075375256024528926362804651762493282791966149207950343195534415661132356770128602676501818624634674033426979741146651513317635966629338501202226602108188749911067391463269899046187017931851387699302516032350154707288364357464903073313730786060055060562978991754683794436981366106532964125494133190295575887156126872576080580373513002060439336571991272009647940010393469142808160601573758331325899475743672166097683235781802983038965490807457765229593245703905214466445281199524843617908940368208948540887817439870444871279692353208536152228238416701386393876670661164964185205743854519785942514033408093883800885670891417565155659595984687500765880381961391679616127564534622809476164175979294576484917995029900869014595483252416130524701578976446686635174073240204825684250452117077400833275839483829761703687719888084591690810823842451632076621694319649695637291315815928404220012871287836747831121223851069574158636607366178642976358798584401264558782556265036303580474887195735874748506439557079649078694222597297134209966212257178369254702179849404233991544236209577794888369865296987976857436143654408833286083535304272279976957302497291430306265756148246412722363964702709643926262668532648245210171696316528430212546267915074930304507623
def DL : List (ℕ × ℕ) := [(328477660274769302736028571398506256099124217637148818787916950495795599326571499585758708736757443616006758366145495853729492621835858409037103238546548593681025909042139402267064235840544250773738902566400798490097118448104098946105190593899072454010256219630188011322199979388698477114441457976434242619316714049738739914262279344004659252328826614358879122468024246021151022669170728438930669850201372949320813335732130348486486926878986945457894789026617858046388301850198091136792575188343540658857150516569397003399760947953786991074332750938868653697140099089394355151425738901207079932019737233642304713486507718824895074855881616522613734907174313641685278260859196591526827265619663627599901990880788646446373309483768498598985650565071880929531940129410702875212460572264597278547391391021688482302201259770454344517929638637861726821627765602346027081320587706010770388738387225339635713054407152513195584762057186859567635275860955920308494207338419396848736251848191236745824808520889315941479448729361268308457642632660943562193300687266810402471656507420822359240434487682242435745456978731878294385106149563515272081236278077028596250904111333496146022748980692109683094125241970059030535792746813004370295177637748591807948840895596034232308092167754600483618663232568091325329046168525462962968363564790414024696441786590580048698716345193869467707061934605149637696191853660868716742934270941994681325201131654396592571399839159695747488678880945203372104265935110676006294365131250908627741332866099331572727300663125974409317980786861064735440457029623120684894285969006161352736263360443405741453087805727563139063636307918008227645943923391703363790059280002689718442186215981183933194051552531261019486772999912244041208372298642103342692373618248451703577869196484749532970356643346935731905224426024882178664201230215652716687334752595277754096130952316911730503348542674841648697759039863805221847478544563772626245787271790036092538910646379068991128077417798315549876177486582836102390652247089668103278259840811600910586060648208232482502533576861334398925930036738072525168847675055865997295102125550656331657975823049090123134616910205768959391621028724407764507806401957186084516123740148063920636444551370397073429121969027726747393636963150450195588015515393878036111911706805241378029419212353123019887126089233842038026075724239196488531944721359864797063668926051085930472207917979399803621313977582399220332206560176554022805209122978296388022317441822829412301135512366769796174625427180125024237856058296554997493983927791649464881421389634784441535917579918755407163319545822964052486294873713453600231625389938261466922815658345009564032462704050085950267751685283880012758647053017209132195705662959409945893019195052335649941275511023696387541354824227286956933249182203745618320892038755713618784674418744958694786033107732068330590608193077641980512863200686364663459643060452883385320258554663228310120932174954310957935585712539579910043364899470709748736533879557389653801483004798525841226243382533576301550862213484051322718313771554447943421257532067790882838789160724667941317168860336340862835975062272098344080027073830005469620999016321107950690849269314238915774767460454891493925201063349700727236941977736802941254772674873275393029193232707374652713057344198234948277561057427082125237180949895792728724187916299594016322297976104856267896573097867843654942049719518635816500010526933499717182352722527523995315287178485982610470208426738682371399097386530746679325586291668457727156454825818773362983664878938409521512192113596149161761595317618639374796511044663978492560809997350918583685140422564812714848836056345928058505492823998928641663242239610677754876371822144519146765148315693221363020751698699803463014993831034407849262130842086838524843636948914856522018614162114170399428038280456513223708035361462440963020226707842486233541616418885805443106444627601169643037636518932982654038064132990883955100354438939312330962418995416880737884640742385289754047144647652970763084440580104793668711344210992628580184839935776216658795391402371552556805724518469745127647794690920874273240049441655359903727216840976010350130354030468246708795262805408678459297004945665074264075017541152394445146660909677737710144260283204854402800598648990159837173101508214318273589435984085446314836244801579314706338994382519246256673582191943393658508551786275623328958924029371455814686943756540251486590930370425420389305497480265459280587401810761605790992134833604947707438637025426052686270843693643704424512026942688593587771295357732530921872034723544757747469684445588572007389905330236031635849364712393459414561735079304640980242319069081045155987298764662891926196187435113187797467739303362881605135433148849477706631342310681645443357097179247339547047551437352719296353474692290226795119740010869172080177396428685442671384176247842964324996035982236562926269671467425106611645718992503823738848866467649892379640056928906010497522435416079999869259657191231309012207503888047466650325241103488552098172747648977979418833383082434102536792200658112266658923291974200414961496375770575175013633410320447541972067275142188649882671292412902490557335800916067122870957006189948357750389871992176118047278183703203452646392429785169190155982345503330466303137191248645505080956125671506009381700673670727618795307263884968570840179939712367204874721817687997097729992975022954470929739324798977783890267269287343080716449882041015867364682004413269888941448456566014592710626817767323203902040574180387749909323259395315856118393212789796078623903300319665188749331745186520126934592986238045752971321065643401209192271768794951328341752511627186410768454590583606266639846104194064653408003390526340456940107021029967121638733192221502106877496771337053627010740702662977952304919503286116216598472067731642953438778202413402893118197479319030218602180238971491356989410649448346922825311469218635740536356279972286902717020404051930675130222004570603563397147271149736180486653978322537645492603778366270380268647675839572157150110584554358401912923970745769214132239311317181976683665893403168944017515033080483267667316370275997939011598724997659060014539511230974415056393129278782728908281881188175782452042446356361953432935218436983798161456563089199328569117300059814331418081179220901964344669784172145863952362824131520789401988942547192274326895305487656138298987070199865257166627153466079300186636356770125428047164470451548441568164156208735082426961791070032051503377930145098905197421239014309863912370259214476493914197773141630918221605437469406280636976908200801655342929940394733739682438677212875452536237848156008839763392545702612525628577608021258788857976710073089426289732385914601355581657050410058310496666659215404827056612018882255282264704015580726775668892882495936370563644603998925030258281150547292749368255468345614327316238683093728354027438341152877621635740272935561964419377824706872699327116649428940386602166475618540544300781758464931701622319554163,14),(192324228211351581761539300536820296092783618355796688279691544535637809906264506889801572335101509878089295975267936897180291970128761768306002858486170317354444952554102209877377764004954487542946996476429215261008741123418007675145081045445673456363067841604389752889803314777268215290544184711564920922702006984822879633059828221024855910532020333966506707461215892225411158693944301421928444055273455452680875967804500090165414789629568500740684933704956008989272896050730918879056442697230511476304248501071228695632793205802426280460896261457723742884299809164541938274005923298362183090819884188456138420759657716955514179298731106319641168502256287960759736188487340043941323003825704624894100190991856309044546901022876893625008429534404117524288437533626712660795246665218130516099229917064468460086636244637695478874622715860345505123512554226058868246530797480512885614043099699670519157817129935601557195461585913114300958210301048888566744374937457680474628437236111748820004158217723766484432884556431536436948044874134799062383430978196697259641662304748321189619962109938783358956046269190810177820006766304177016700349048255319686828458779466068732831597011732902791204885690185905231467184641165198010671492443187967649806712108402857823575797658676115989114918474035672334452416530727454825497048614797411681656108823112594709290205796602261714483521244423784892927763077484936977136733024136454172092079222823556823962233279446449074298961194981433327259779094719208534229295445157589600109403598171357407424174067884743423465790644821676105409458648603748827002837589954654816530064277393590261482362774570514104423603239089446549899771765201777335481279006345664507196291823461068578587036054595580439898339544226964432339922961175779311457380550326372576171570214941259813260354165167907132662471879532175957583416002006292239613141045540806576219725517328816833968602307157572237314556411476330458089370195230036988351558034189727324976620864041876297984856217150647251820480544685456217945204111682823091297529792478317901536792489212491230785009674632726706102843488204945687684980919277523952390203636202552952034233252311410787373144339697794433895175855912958221584323309268809596565435461593618338068319489900439071267055208528063018149848047562337092063207254562725120230544241474561089246078041658085322823946799739303288782261437608259783075358333603425785324302821265138734668777520937836044024449802226758229075112681229872759897820388655197481635365083409323019497636534198954613465236192423805274051118543637120081586914609812204226336572587858163232404126868810083860221328090496137196258508860523354471758966005248490424188259214679280680007303445369359540281298715194931359553094525961490971148091720371780416943468688216705134459173919239386591611570305679997960243532047543447519660678427057195890222770444303927584275141960869747446518505071478099373626741142819009684412395011198082224760988379193460279709062027789065002849643946826569032885262650161503012677199380241263006060972006605997952530980194341633217196232764344232578603242914345497501668353278487111883212577300034625933216593033843456034341325242671210987486418413404299962371933458534889360056437893680031099741573483088795532946714341718567418170431578221754087503645131133771614041104920227402837212274200859558713596599852641659532104725207609488397193064234874528789133684328765787688216451920871323178443261435146189417093156284641752325394427097991170321775499717909877653976756698989352295197030723513338623517718364746209066331483788618601,13),(13501936384946620723075516843868918089037908275571266094439467658752577022093248378011117721248554037649611357645343806727703277990345253024277633146636913558297117053831446094806789879397531132659207198650435716482790376705380895103350127508205964773677575587093225149971832827817531791313021492252795825424997076848481068491994365310547623712272603382045724084713365467506805039180247632333667212166972021466981742555086494485509427891005115128085064259258889324885766158667235421095220170391640332975946164217624294522764447031582711506420718635770779736536981763228799268377073322742604096742693724969607277835645494378099485106575654485309685436150029543132867623706534080016176500123752261233951323444377183737672698617210580355069211468090164178783736066428697596391760514234112016938081583642552952672724059223212539289763730990458801617084204545467717422628373966829464342894828379244160668783750970064909794049044974910370776200863236642825792092702128133281747512414281796176060964181736313325523563201026742220855773117441553635311129195120451209203531531479754493603214726049902150570757760530425878492766268935333194090706168250514645890757126878284337256683601992524918647984939964579560873907937881098278854788981643685298672465769805590553543957922868373200106241052303729797256289537008674961510101063335889151498769741531284354834448394516818927061309211456057215718029248125764759086930308407350389927095551306035795588146782959084874752046542122218789586333533623946523909771851116484009289859363838523296233889338175782013493949765654106375259894487466284739879898358590502697052331289488845090168628022951561050453764255930001490477923885631242721328722300205537074842241437381933935662931578328973148442481250401678877977401553699,12),(61063721484764270578470083932816570630627712119114928329474923004350173520013800317805338518835972002180998542725991639294145067414452330826442687367561472328120172874615953909786372884294724768545952834993037609257992099232366335131525307816966394381921499286142358021385695084993820475353895301700460438461874869996201916730790487546476668019611333364866652867816234931867883041491956330952645606577255092390198411959893652926629036448241448054205366055615756294229861398304574082669156479437696265543749929467775506196756214797692375651024461048585640002168577936538926605125192412939339014417961446413138682327344207289327532192035345141153275480256077543277165152578263598791044366203624392780012341086417858022839751292504813800088324580795565821854251990732022018145705056103175857687813009326922929277761464822633711614162750165783228094434450438849889625561433763170945036528741,11),(946389438864774746063874701210836584487405281348967891199697177958094536203887534423763336049737316740830893326361524232964283232051481452378051560579550405380895543930481422901786991497817933641214144689928001592589163838721553068165780395277473406743610425903422373245406580835061342309330956875688441731453955368992458894750850522845996032430802529754526838851784872705270407443560985318399424198224787533486146511440224973756588023,10),(651748888218918768138775386069488757462499934931715933549413895274176824461580401887469698028774214876703244977625212316002243818164721233709648450513565892001697567194108472127368308739741120330277334188850241749751,9),(497369008478585535856296246658391242478488212329477774761792556414828431057586895468763959997722781406315137061,8),(16008643688606125328574585946049488062084747136988251,7),(34227405074603836560875299,6),(584803025179,5),(6678671,4),(143,3),(35,2),(3,1)]
def H0 : List (ℕ × ℕ × ℕ) := [(175134959,1657,1229),(175130047,1733,1579),(175452559,6101,4793),(175363189,4243,4133),(175348403,1973,1201),(175306297,1601,1033),(175812859,3257,2699),(175799857,3203,2111),(176014897,239,229),(175904059,229,199),(175829131,7477,5879),(176325967,953,541),(176423029,4049,3631),(176831927,211,197),(176626613,1171,1093),(177086219,1823,1663),(177070501,3623,3491),(177040169,1439,1367),(177029207,233,199),(176961331,7057,6269),(176902811,1979,1373),(177326497,227,137),(177611141,173,139),(177562729,617,571),(177548071,1597,1069),(177503611,2521,2347),(177400141,239,233),(177698333,2837,2237),(177963403,7591,6581),(178388699,10091,8839),(178360471,5009,4451),(178260781,3907,3259),(178662853,10391,8597),(178640317,103,101),(178634891,4093,3637),(178578713,6361,4679),(178546703,1543,1231),(178953389,6961,6427),(178924727,9721,9203),(178866731,1669,1531),(178706779,773,727),(179206099,401,367),(179062127,509,349),(179026849,241,179),(179016269,2549,2341),(178976233,223,157),(179399359,4073,2447),(179235257,6991,5413),(179670941,631,619),(179576357,7159,6271),(179574107,1801,1699),(179979977,1831,1117),(179978311,1549,1291),(179827831,5003,4493),(180189799,223,137),(180380611,1889,1061),(180370909,1451,1151),(180988009,1619,1597),(180963631,797,617),(180947761,101,79),(180933481,2333,2281),(180910361,2203,2053),(181189181,5701,5297),(181163869,419,263),(181501279,229,167),(181475797,977,673),(181330697,5849,5167),(181657139,701,617),(181999687,1847,1493),(181951897,1321,1129),(181943383,787,727),(181921319,2377,2251),(181906493,8039,5657),(181860901,10429,8719),(181859071,919,773),(182352263,3331,2281),(182316751,3797,3001),(182313091,1973,1777),(182243657,7213,4211),(182217439,227,191),(182141101,461,439),(182132861,6673,4549),(182540357,1733,1549),(182523853,1951,1613),(182511559,157,131),(183082997,2113,2063),(183059449,929,563),(182977181,3209,2851),(182953769,2683,2273),(182923817,661,599),(182922283,7351,6221),(183337811,719,593),(183274523,2389,2131),(183168859,7039,4337),(183168649,907,577),(183539929,1669,1571),(183445501,11087,8273),(183790531,8009,5737),(183780043,7043,4349),(184103207,3697,3557),(184076741,3217,2861),(184392553,2803,2741),(184254929,1453,1409),(184956449,307,281),(185169563,761,751),(185153053,11131,8317),(185077307,10139,9127),(185051147,3947,3907),(186023111,229,181),(185903023,101,97),(186200023,5623,5519),(186115679,421,307),(186524581,1777,1693),(186321029,7309,6373),(186803821,331,269),(186791669,499,461),(186666479,10663,8753),(186644449,1993,1873),(186951473,3643,2851),(187278769,1867,1433),(187193441,5653,5519),(187440839,3461,2083),(187388143,7309,4273),(188104789,709,617),(188053067,419,349),(188313439,6521,4813),(188254081,1619,1237),(188177687,10861,8663),(188651251,401,349),(188504861,3299,2857),(188915861,6761,4657),(188708309,6947,6791),(189069061,1831,1721),(189010901,419,347),(189408563,1427,1229),(189330703,3881,3049),(189315127,1327,1049),(189269501,6679,4723),(189627821,3623,2617),(189840589,193,167),(189768679,2293,2069),(190213687,769,631),(190208621,197,179),(190106429,7883,6029),(190102219,5821,5443),(190098847,2749,2161),(190098089,4933,4817),(190082411,1669,1627),(189995521,10429,9109),(190279151,467,281),(190636133,8179,5827),(190619591,487,433),(190608791,977,739),(190980617,5807,4111),(190938161,5879,5413),(190937249,2551,2339),(190917523,4007,2647),(190904947,6841,4651),(190852807,809,797),(190792597,4057,3919),(191036519,769,757),(191395619,11443,8363),(191803771,7517,6379),(191756647,691,571),(191687131,1733,1229),(191682983,421,311),(191618807,3889,2053),(192020221,113,103),(192017047,5519,4349),(192329773,229,179),(192309913,1877,1423),(192188849,3769,3187),(192449861,89,67),(192612457,10631,9059),(193103461,11197,8623),(192938153,7529,4271),(193334539,241,227),(193318091,937,521),(193311523,2677,2579),(193226251,449,397),(193221251,467,331),(193181777,3517,3433),(193563817,2861,2819),(193416917,409,317),(193868887,5197,4663),(193850333,701,569),(193835753,1951,1129),(193809841,443,397),(194059951,439,421),(193964279,10303,9413),(194399449,3019,2683),(194368439,3853,2293),(194361001,229,223),(194352859,139,137),(194305879,359,293),(194231099,9929,9781),(194214929,3631,3343),(194596991,1973,1409),(194571617,929,521),(194849549,197,163),(194721029,383,269),(194708873,5393,4513),(195165461,367,337),(195065863,6869,4733),(195047813,1721,1453),(195027979,1619,1181),(194992243,6263,5189),(195323633,1433,1217),(195596501,6421,5077),(195574121,227,223),(195912263,3889,2099),(196200551,3559,2297),(196098407,883,547),(196010219,787,593),(196425941,3853,2549),(196383599,11597,8467),(196382713,3917,3491),(196368923,1783,1039),(196316171,727,577),(196277171,109,97),(196773103,3413,3203),(196656809,1019,919),(197051203,631,587),(196825753,2027,1699),(197269357,941,733),(197226763,7207,4561),(197221331,463,461),(197202151,739,593),(197115199,487,419),(197096261,3709,2657),(197816849,3803,3251),(197712299,887,743),(197685017,109,103),(198021683,2027,1163),(197846711,4787,4133),(198202789,4457,4447),(198168251,43,41),(198484459,5821,5683),(198420769,113,67),(198835001,3583,3083),(198738611,2689,2053),(198677299,7321,4523),(199147411,463,367),(199104953,7547,4397),(199006751,109,97),(199362407,10601,9403),(199352299,6073,5471),(199341451,7253,6871),(199155727,487,419),(199571153,331,317),(199559131,223,137),(199424839,2333,2137),(199927499,613,521),(199848853,409,293),(199730959,61,43),(200165971,7283,6871),(200067449,1997,1789),(200416397,7307,6857),(200299807,383,277),(200515747,109,79),(200473519,47,41),(200974871,577,571),(200750107,7867,4253),(201208103,199,151),(201047177,6991,4793),(201353237,3943,2837),(201717391,191,149),(201980351,53,41),(201906109,443,383),(202201589,2663,2531),(202161139,6833,4931),(202066591,199,181),(202343731,7207,7019),(202746067,3527,2053),(202740539,2027,1667),(202729589,7283,6959),(202570009,3581,2357),(202959931,3251,2081),(202900949,8167,6211),(203261059,3697,2749),(203522633,1511,1069),(203497351,5953,4273),(203485157,2729,2663),(203483867,12157,8369),(203755039,6269,5417),(203655377,7643,4441),(203961133,3167,2477),(204546211,41,37),(204454759,7673,4441),(204424151,3623,2351),(205044373,10243,10009),(204964003,3229,2267),(205423721,199,197),(205422001,1721,1613),(205258741,1889,1811),(205965173,6337,5417),(205875577,12497,8237),(205826371,3067,2237),(205819151,239,233),(205777889,1723,1327),(206176819,6763,5081),(206105689,1733,1699),(206475127,167,131),(206416351,109,83),(206359511,1867,1579),(206281249,1667,1289),(206265221,3821,2999),(206675387,12497,8269),(206600039,10529,9811),(206913611,1009,743),(206894353,11933,8669),(206892211,509,331),(206762131,7523,6871),(207190397,3299,2243),(207427919,10771,9629),(207701041,937,809),(207625381,10343,10037),(207982319,613,587),(208245991,5279,4931),(208207777,12517,8317),(208137119,853,601),(208813571,29,19),(208756291,2879,2417),(208640143,3637,3187),(209122549,103,71),(209631739,3581,2927),(209593651,461,433),(209580211,1373,1231),(209555743,1697,307),(209524103,1889,1789),(209773349,7789,6733),(209679583,2711,2417),(209670119,173,149),(209662591,1373,1193),(209658751,1301,1259),(210227711,97,83),(210215647,3793,3079),(210447343,163,137),(210901123,2887,2609),(210892499,12343,8543),(210793021,2011,1747),(210759011,167,149),(211124339,10391,10159),(211053173,443,293),(211035089,239,233),(210969401,887,809),(210947683,1523,1117),(211376401,499,353),(211275367,6353,6043),(211242379,7219,4877),(211713871,349,311),(211679021,347,293),(211608811,7537,7019),(211604401,11489,9209),(211859227,2791,2711),(211807009,983,743),(211758119,929,797),(212238311,307,269),(212082649,3301,2677),(212396791,2971,2383),(212557967,487,433),(212554039,8101,4373),(212988103,6067,5851),(212981929,3391,2617),(212969147,3833,2137),(212947561,11743,9067),(212915543,4027,2203),(212804569,1993,1487),(213563111,229,179),(213524099,10559,10111),(213435097,10853,9833),(213693229,43,41),(213691273,3727,2389),(213668537,6203,5741),(213589741,10531,10141),(214000571,389,271),(214293437,3373,2269),(214374599,12373,8663),(214993693,12539,8573),(215399813,7607,7079),(215345633,109,107),(215277407,967,773),(215565817,3733,2221),(215858369,109,97),(215744759,1823,1259),(215706367,929,907),(215705317,11969,9011),(215691877,11399,9461),(216145693,10459,10333),(216242489,3511,2053),(216656743,7879,6607),(216597841,10711,10111),(216458381,3559,3041),(216862099,1747,1217),(216850157,1433,1201),(216830879,89,73),(216819079,457,409),(216796711,947,587),(217076267,3613,2731),(217385393,7213,5023),(217329943,373,269),(217743079,379,271),(217640639,12611,8629),(217934737,443,397),(217864967,3691,3391),(218270267,12347,8839),(218373751,5869,4651),(218357449,3361,2707),(218770169,379,367),(218729309,3697,2113),(218678969,787,739),(218646049,2039,1117),(218608147,127,71),(219042347,12829,8537),(218871449,977,683),(218822567,11161,9803),(219288991,79,67),(219257369,1979,1847),(219192751,4021,3407),(219127193,6637,4127),(219120001,1783,1429),(219089639,853,769),(219808471,233,193),(219804199,41,37),(219763231,3001,2441),(219721741,967,541),(219676591,3967,3461),(219663739,4007,2741),(220008839,1429,1283),(219988799,12377,8887),(220363109,271,257),(220247851,1237,1187),(220212959,1871,1201),(221414717,7793,7103),(221250539,1759,1031),(221237449,3911,2357),(221678777,6709,5507),(221538931,3389,2179),(221935849,3359,2753),(221779577,1021,883),(222157259,211,179),(222020401,12211,9091),(221994593,2659,2609),(221976109,2963,2081),(222411001,61,59),(222622273,739,523),(223004879,2687,2441),(222821243,743,691),(223178143,449,317),(223053403,2879,2767),(223480069,1531,1327),(223412741,3593,3109),(223769519,4091,3907),(223681837,10889,10271),(223627847,3821,2251),(223953799,461,347),(223924073,6569,4261),(223857619,7853,4751),(224292671,443,353),(224277499,317,283),(224320409,1931,1907),(224762273,107,103),(224712263,1459,1453),(224676503,467,293),(224620271,1487,1049),(224616709,4817,4663),(225042767,823,809),(225025127,11447,9829),(225016801,937,719),(225013361,2357,2273),(224975459,13441,8369),(224954203,7607,7393),(225354361,11087,10163),(225315001,3359,3049),(225516737,2017,1747),(225461879,13037,8647),(225439457,6949,5407),(225822953,5323,5303),(225776251,61,47),(226072463,1381,1063),(226062541,13099,8629),(225894121,13613,8297),(226264499,12101,9349),(226226447,3079,2161),(226205093,2029,2027),(226876523,12041,9421),(226867621,877,743),(226786201,10739,10559),(227024999,12437,9127),(226951199,11243,10093),(227284699,1747,1301),(227931731,1373,1277),(227842907,13033,8741),(227840797,11719,9721),(227779081,1459,1301),(228079199,10831,10529),(228335431,2789,2729),(228768587,13763,8311),(228706547,2003,1831),(228673349,929,547),(228530899,479,367),(228933461,1583,1033),(229147297,2251,2213),(229041961,223,157),(229401311,631,541),(229769003,4547,4211),(229663513,1873,1657),(229986227,1549,1217),(229898807,10831,10613),(230253679,89,73),(230247341,3539,3253),(230606899,1933,1193),(230565677,2459,2131),(230442889,5393,4273),(230702669,3037,2713),(231115163,11939,9679),(230983433,353,311),(230961919,349,173),(231288331,61,37),(231206863,6967,5531),(231738697,10891,10639),(232158061,12671,9161),(232147687,6067,4783),(232684993,14029,8293),(232566461,4049,3191),(232533019,859,557),(232802639,13381,8699),(232745641,14159,8219),(233225309,1913,1051),(233213437,13451,8669),(233188493,7963,7321),(232967951,2239,2081),(233408069,7687,7591),(233380321,809,601),(233326123,8087,7213),(233729329,5647,4139),(234488759,443,401),(234380579,12479,9391),(234366761,659,523),(234337249,373,359),(234734431,2803,2617),(234555791,1873,1789),(234886381,463,431),(234870019,7489,5227),(235312687,211,167),(235290001,1549,1433),(235222499,83,73),(235204681,1579,1049),(235195679,13469,8731),(235425821,7993,4909),(235593433,11489,10253),(236077291,773,631),(236022221,6577,5981),(236219759,14009,8431),(236131429,331,269),(236742127,7717,5113),(236720051,199,191),(237158507,3433,2657),(237091499,359,293),(237365449,3877,2551),(237256711,3449,2293),(237205897,1973,1279),(237889331,1951,1129),(237816487,1381,1063),(238066501,11587,10273),(238058549,863,613),(238054741,10937,10883),(237967693,12071,9857),(238458023,3541,3061),(238447523,11527,10343),(238294351,197,173),(238595173,4783,4157),(238495399,7039,5647),(238481041,12923,9227),(238476331,7823,7621),(239219749,59,7),(239150759,1933,1031),(239328983,1663,1531),(239717729,503,281),(239637679,1871,1601),(240003997,107,97),(239996297,7603,5261),(240274939,7583,5281),(240159961,191,163),(240529337,6761,4447),(240435911,439,383),(240390781,11897,10103),(240369229,5527,4349),(240342551,373,263),(240820301,7789,5153),(240765211,409,401),(240711413,863,677),(240586039,113,101),(241009271,5449,4423),(240865829,1913,1399),(241286761,12097,9973),(241164331,1163,1103),(241612027,3209,2689),(241508051,167,139),(241783397,1259,1171),(241775899,317,263),(241658101,59,41),(241997747,11549,10477),(241970819,12941,9349),(241913699,1021,701),(242196641,821,607),(242588851,499,463),(242577691,3457,2339),(242451301,743,677),(242905459,7817,5179),(242832823,7589,5333),(243058601,1667,1279),(243447517,809,643),(243443251,421,257),(243434869,701,673),(243363433,1427,1201),(243247261,13763,8837),(243672001,599,593),(243620579,14087,8647),(244167593,6793,4493),(244125481,1979,1667),(244123739,12611,9679),(244372591,409,349),(244343549,7879,7753),(244327529,3967,2053),(244324501,12401,9851),(244660439,3371,3299),(244633657,3889,2621),(244523581,14843,8237),(244973681,709,617),(244936651,487,479),(244924441,1699,1471),(245257741,2797,2579),(245257403,2029,1439),(245212501,11239,10909),(245728709,397,271),(245719531,8101,7583),(245692501,3847,2903),(245588639,12979,9461),(245571769,241,173),(245932507,1123,1033),(245840027,2999,2411),(245825777,1783,1231),(245817811,463,401),(245815813,11897,10331),(246332371,211,157),(246307417,3301,3109),(246230269,4703,4363),(246179341,13183,9337),(246074267,11423,10771),(246572881,12841,9601),(246563459,12109,10181),(246539767,5939,5189),(246505001,499,293),(246461497,14281,8629),(246404339,11699,10531),(246347681,2857,2053),(246766711,3581,2297),(247105249,509,419),(247066951,1973,1423),(247050161,1451,1051),(247008299,14423,8563),(246947399,241,227),(246940717,11549,10691),(247159949,3373,2617),(247645327,1543,1433),(247645133,251,151),(247663501,12211,10141),(248016467,13099,9467),(248419907,1747,1451),(248188639,7243,5711),(248599009,1549,1459),(248913491,223,191),(248739749,8179,7603),(249113849,1471,1129),(249040307,11467,10859),(248965001,29,17),(249466933,11813,10559),(249262943,3571,2053),(249684119,11503,10853),(249648019,7121,5843),(249571589,3613,3491),(249515561,947,941),(249482609,193,173),(250005127,1783,1031),(249790241,211,151)]
def H1 : List (ℕ × ℕ × ℕ) := [(192020221,73,59),(213693229,31,29)]
def NL : List ℕ := [1252,1247,1271,1247,1242,1219,1255,1250,1265,1219,1218,1241,1254,1169,1284,1217,1231,1246,1253,1245,1279,1247,1196,1182,1198,1193,1225,1225,1175,1187,1173,1188,1229,1213,1184,1258,1251,1200,1213,1267,1199,1245,1222,1260,1186,1202,1201,1124,1253,1175,1253,1155,1250,1266,1263,1209,1280,1181,1265,1228,1220,1246,1196,1186,1173,1231,1183,1223,1219,1257,1273,1202,1230,1240,1215,1226,1239,1202,1173,1166,1244,1144,1181,1198,1208,1239,1219,1193,1183,1215,1210,1212,1276,1231,1199,1230,1198,1239,1196,1224,1226,1217,1239,1261,1200,1184,1250,1228,1213,1233,1302,1202,1218,1230,1277,1184,1212,1218,1287,1177,1160,1234,1270,1213,1192,1187,1161,1203,1254,1224,1170,1230,1233,1281,1179,1217,1241,1152,1225,1249,1166,1212,1199,1230,1183,1182,1225,1193,1151,1195,1218,1149,1171,1181,1281,1160,1156,1223,1211,1227,1157,1176,1203,1189,1167,1183,1232,1163,1275,1182,1162,1156,1186,1203,1176,1169,1191,1154,1200,1216,1235,1237,1219,1205,1240,1186,1206,1164,1212,1149,1237,1196,1242,1210,1157,1172,1194,1226,1180,1192,1185,1187,1200,1172,1205,1209,1199,1204,1202,1147,1154,1180,1240,1208,1221,1188,1209,1257,1152,1198,1261,1180,1130,1242,1164,1140,1180,1213,1213,1199,1193,1142,1199,1233,1127,1207,1199,1096,1192,1246,1199,1129,1252,1202,1161,1188,1162,1190,1223,1252,1213,1153,1209,1243,1145,1230,1224,1194,1156,1160,1179,1183,1227,1134,1178,1197,1149,1208,1150,1176,1218,1149,1221,1188,1163,1124,1228,1188,1202,1186,1188,1134,1165,1203,1281,1207]
def chs : List (ℕ → ℕ × ℕ) := [fun p => scan p DL 0, fun p => scan p DL 2, hl H0, hl H1]
def run (c : ℕ) : ℕ × List (ℕ × ℕ) :=
  VC.cR 2053 T L 1073741824 14 16 LP LQ 1205 20 51 30 30 29 95 Ls chs (Nat.add 175032832 (Nat.mul 262144 c))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t0 : PLift (run 0 = (1252, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t1 : PLift (run 1 = (1247, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t2 : PLift (run 2 = (1271, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t3 : PLift (run 3 = (1247, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t4 : PLift (run 4 = (1242, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t5 : PLift (run 5 = (1219, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t6 : PLift (run 6 = (1255, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t7 : PLift (run 7 = (1250, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t8 : PLift (run 8 = (1265, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t9 : PLift (run 9 = (1219, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t10 : PLift (run 10 = (1218, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t11 : PLift (run 11 = (1241, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t12 : PLift (run 12 = (1254, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t13 : PLift (run 13 = (1169, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t14 : PLift (run 14 = (1284, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t15 : PLift (run 15 = (1217, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t16 : PLift (run 16 = (1231, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t17 : PLift (run 17 = (1246, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t18 : PLift (run 18 = (1253, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t19 : PLift (run 19 = (1245, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t20 : PLift (run 20 = (1279, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t21 : PLift (run 21 = (1247, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t22 : PLift (run 22 = (1196, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t23 : PLift (run 23 = (1182, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t24 : PLift (run 24 = (1198, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t25 : PLift (run 25 = (1193, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t26 : PLift (run 26 = (1225, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t27 : PLift (run 27 = (1225, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t28 : PLift (run 28 = (1175, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t29 : PLift (run 29 = (1187, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t30 : PLift (run 30 = (1173, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t31 : PLift (run 31 = (1188, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t32 : PLift (run 32 = (1229, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t33 : PLift (run 33 = (1213, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t34 : PLift (run 34 = (1184, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t35 : PLift (run 35 = (1258, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t36 : PLift (run 36 = (1251, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t37 : PLift (run 37 = (1200, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t38 : PLift (run 38 = (1213, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t39 : PLift (run 39 = (1267, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t40 : PLift (run 40 = (1199, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t41 : PLift (run 41 = (1245, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t42 : PLift (run 42 = (1222, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t43 : PLift (run 43 = (1260, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t44 : PLift (run 44 = (1186, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t45 : PLift (run 45 = (1202, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t46 : PLift (run 46 = (1201, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t47 : PLift (run 47 = (1124, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t48 : PLift (run 48 = (1253, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t49 : PLift (run 49 = (1175, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t50 : PLift (run 50 = (1253, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t51 : PLift (run 51 = (1155, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t52 : PLift (run 52 = (1250, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t53 : PLift (run 53 = (1266, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t54 : PLift (run 54 = (1263, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t55 : PLift (run 55 = (1209, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t56 : PLift (run 56 = (1280, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t57 : PLift (run 57 = (1181, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t58 : PLift (run 58 = (1265, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t59 : PLift (run 59 = (1228, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t60 : PLift (run 60 = (1220, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t61 : PLift (run 61 = (1246, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t62 : PLift (run 62 = (1196, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t63 : PLift (run 63 = (1186, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t64 : PLift (run 64 = (1173, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t65 : PLift (run 65 = (1231, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t66 : PLift (run 66 = (1183, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t67 : PLift (run 67 = (1223, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t68 : PLift (run 68 = (1219, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t69 : PLift (run 69 = (1257, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t70 : PLift (run 70 = (1273, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t71 : PLift (run 71 = (1202, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t72 : PLift (run 72 = (1230, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t73 : PLift (run 73 = (1240, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t74 : PLift (run 74 = (1215, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t75 : PLift (run 75 = (1226, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t76 : PLift (run 76 = (1239, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t77 : PLift (run 77 = (1202, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t78 : PLift (run 78 = (1173, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t79 : PLift (run 79 = (1166, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t80 : PLift (run 80 = (1244, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t81 : PLift (run 81 = (1144, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t82 : PLift (run 82 = (1181, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t83 : PLift (run 83 = (1198, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t84 : PLift (run 84 = (1208, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t85 : PLift (run 85 = (1239, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t86 : PLift (run 86 = (1219, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t87 : PLift (run 87 = (1193, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t88 : PLift (run 88 = (1183, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t89 : PLift (run 89 = (1215, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t90 : PLift (run 90 = (1210, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t91 : PLift (run 91 = (1212, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t92 : PLift (run 92 = (1276, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t93 : PLift (run 93 = (1231, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t94 : PLift (run 94 = (1199, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t95 : PLift (run 95 = (1230, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t96 : PLift (run 96 = (1198, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t97 : PLift (run 97 = (1239, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t98 : PLift (run 98 = (1196, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t99 : PLift (run 99 = (1224, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t100 : PLift (run 100 = (1226, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t101 : PLift (run 101 = (1217, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t102 : PLift (run 102 = (1239, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t103 : PLift (run 103 = (1261, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t104 : PLift (run 104 = (1200, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t105 : PLift (run 105 = (1184, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t106 : PLift (run 106 = (1250, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t107 : PLift (run 107 = (1228, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t108 : PLift (run 108 = (1213, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t109 : PLift (run 109 = (1233, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t110 : PLift (run 110 = (1302, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t111 : PLift (run 111 = (1202, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t112 : PLift (run 112 = (1218, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t113 : PLift (run 113 = (1230, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t114 : PLift (run 114 = (1277, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t115 : PLift (run 115 = (1184, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t116 : PLift (run 116 = (1212, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t117 : PLift (run 117 = (1218, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t118 : PLift (run 118 = (1287, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t119 : PLift (run 119 = (1177, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t120 : PLift (run 120 = (1160, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t121 : PLift (run 121 = (1234, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t122 : PLift (run 122 = (1270, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t123 : PLift (run 123 = (1213, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t124 : PLift (run 124 = (1192, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t125 : PLift (run 125 = (1187, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t126 : PLift (run 126 = (1161, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t127 : PLift (run 127 = (1203, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t128 : PLift (run 128 = (1254, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t129 : PLift (run 129 = (1224, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t130 : PLift (run 130 = (1170, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t131 : PLift (run 131 = (1230, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t132 : PLift (run 132 = (1233, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t133 : PLift (run 133 = (1281, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t134 : PLift (run 134 = (1179, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t135 : PLift (run 135 = (1217, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t136 : PLift (run 136 = (1241, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t137 : PLift (run 137 = (1152, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t138 : PLift (run 138 = (1225, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t139 : PLift (run 139 = (1249, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t140 : PLift (run 140 = (1166, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t141 : PLift (run 141 = (1212, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t142 : PLift (run 142 = (1199, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t143 : PLift (run 143 = (1230, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t144 : PLift (run 144 = (1183, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t145 : PLift (run 145 = (1182, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t146 : PLift (run 146 = (1225, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t147 : PLift (run 147 = (1193, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t148 : PLift (run 148 = (1151, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t149 : PLift (run 149 = (1195, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t150 : PLift (run 150 = (1218, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t151 : PLift (run 151 = (1149, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t152 : PLift (run 152 = (1171, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t153 : PLift (run 153 = (1181, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t154 : PLift (run 154 = (1281, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t155 : PLift (run 155 = (1160, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t156 : PLift (run 156 = (1156, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t157 : PLift (run 157 = (1223, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t158 : PLift (run 158 = (1211, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t159 : PLift (run 159 = (1227, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t160 : PLift (run 160 = (1157, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t161 : PLift (run 161 = (1176, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t162 : PLift (run 162 = (1203, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t163 : PLift (run 163 = (1189, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t164 : PLift (run 164 = (1167, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t165 : PLift (run 165 = (1183, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t166 : PLift (run 166 = (1232, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t167 : PLift (run 167 = (1163, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t168 : PLift (run 168 = (1275, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t169 : PLift (run 169 = (1182, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t170 : PLift (run 170 = (1162, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t171 : PLift (run 171 = (1156, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t172 : PLift (run 172 = (1186, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t173 : PLift (run 173 = (1203, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t174 : PLift (run 174 = (1176, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t175 : PLift (run 175 = (1169, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t176 : PLift (run 176 = (1191, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t177 : PLift (run 177 = (1154, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t178 : PLift (run 178 = (1200, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t179 : PLift (run 179 = (1216, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t180 : PLift (run 180 = (1235, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t181 : PLift (run 181 = (1237, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t182 : PLift (run 182 = (1219, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t183 : PLift (run 183 = (1205, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t184 : PLift (run 184 = (1240, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t185 : PLift (run 185 = (1186, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t186 : PLift (run 186 = (1206, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t187 : PLift (run 187 = (1164, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t188 : PLift (run 188 = (1212, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t189 : PLift (run 189 = (1149, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t190 : PLift (run 190 = (1237, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t191 : PLift (run 191 = (1196, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t192 : PLift (run 192 = (1242, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t193 : PLift (run 193 = (1210, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t194 : PLift (run 194 = (1157, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t195 : PLift (run 195 = (1172, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t196 : PLift (run 196 = (1194, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t197 : PLift (run 197 = (1226, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t198 : PLift (run 198 = (1180, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t199 : PLift (run 199 = (1192, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t200 : PLift (run 200 = (1185, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t201 : PLift (run 201 = (1187, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t202 : PLift (run 202 = (1200, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t203 : PLift (run 203 = (1172, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t204 : PLift (run 204 = (1205, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t205 : PLift (run 205 = (1209, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t206 : PLift (run 206 = (1199, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t207 : PLift (run 207 = (1204, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t208 : PLift (run 208 = (1202, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t209 : PLift (run 209 = (1147, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t210 : PLift (run 210 = (1154, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t211 : PLift (run 211 = (1180, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t212 : PLift (run 212 = (1240, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t213 : PLift (run 213 = (1208, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t214 : PLift (run 214 = (1221, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t215 : PLift (run 215 = (1188, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t216 : PLift (run 216 = (1209, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t217 : PLift (run 217 = (1257, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t218 : PLift (run 218 = (1152, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t219 : PLift (run 219 = (1198, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t220 : PLift (run 220 = (1261, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t221 : PLift (run 221 = (1180, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t222 : PLift (run 222 = (1130, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t223 : PLift (run 223 = (1242, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t224 : PLift (run 224 = (1164, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t225 : PLift (run 225 = (1140, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t226 : PLift (run 226 = (1180, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t227 : PLift (run 227 = (1213, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t228 : PLift (run 228 = (1213, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t229 : PLift (run 229 = (1199, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t230 : PLift (run 230 = (1193, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t231 : PLift (run 231 = (1142, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t232 : PLift (run 232 = (1199, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t233 : PLift (run 233 = (1233, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t234 : PLift (run 234 = (1127, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t235 : PLift (run 235 = (1207, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t236 : PLift (run 236 = (1199, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t237 : PLift (run 237 = (1096, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t238 : PLift (run 238 = (1192, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t239 : PLift (run 239 = (1246, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t240 : PLift (run 240 = (1199, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t241 : PLift (run 241 = (1129, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t242 : PLift (run 242 = (1252, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t243 : PLift (run 243 = (1202, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t244 : PLift (run 244 = (1161, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t245 : PLift (run 245 = (1188, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t246 : PLift (run 246 = (1162, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t247 : PLift (run 247 = (1190, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t248 : PLift (run 248 = (1223, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t249 : PLift (run 249 = (1252, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t250 : PLift (run 250 = (1213, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t251 : PLift (run 251 = (1153, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t252 : PLift (run 252 = (1209, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t253 : PLift (run 253 = (1243, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t254 : PLift (run 254 = (1145, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t255 : PLift (run 255 = (1230, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t256 : PLift (run 256 = (1224, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t257 : PLift (run 257 = (1194, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t258 : PLift (run 258 = (1156, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t259 : PLift (run 259 = (1160, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t260 : PLift (run 260 = (1179, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t261 : PLift (run 261 = (1183, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t262 : PLift (run 262 = (1227, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t263 : PLift (run 263 = (1134, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t264 : PLift (run 264 = (1178, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t265 : PLift (run 265 = (1197, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t266 : PLift (run 266 = (1149, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t267 : PLift (run 267 = (1208, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t268 : PLift (run 268 = (1150, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t269 : PLift (run 269 = (1176, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t270 : PLift (run 270 = (1218, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t271 : PLift (run 271 = (1149, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t272 : PLift (run 272 = (1221, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t273 : PLift (run 273 = (1188, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t274 : PLift (run 274 = (1163, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t275 : PLift (run 275 = (1124, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t276 : PLift (run 276 = (1228, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t277 : PLift (run 277 = (1188, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t278 : PLift (run 278 = (1202, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t279 : PLift (run 279 = (1186, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t280 : PLift (run 280 = (1188, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t281 : PLift (run 281 = (1134, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t282 : PLift (run 282 = (1165, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t283 : PLift (run 283 = (1203, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t284 : PLift (run 284 = (1281, [])) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t285 : PLift (run 285 = (1207, [])) :=
  ⟨by decide +kernel⟩

theorem allc : ∀ c < 286, run c = (NL.getD c 0, []) := by
  intro c hc
  interval_cases c
  exacts [t0.down, t1.down, t2.down, t3.down, t4.down, t5.down, t6.down, t7.down, t8.down, t9.down, t10.down, t11.down, t12.down, t13.down, t14.down, t15.down, t16.down, t17.down, t18.down, t19.down, t20.down, t21.down, t22.down, t23.down, t24.down, t25.down, t26.down, t27.down, t28.down, t29.down, t30.down, t31.down, t32.down, t33.down, t34.down, t35.down, t36.down, t37.down, t38.down, t39.down, t40.down, t41.down, t42.down, t43.down, t44.down, t45.down, t46.down, t47.down, t48.down, t49.down, t50.down, t51.down, t52.down, t53.down, t54.down, t55.down, t56.down, t57.down, t58.down, t59.down, t60.down, t61.down, t62.down, t63.down, t64.down, t65.down, t66.down, t67.down, t68.down, t69.down, t70.down, t71.down, t72.down, t73.down, t74.down, t75.down, t76.down, t77.down, t78.down, t79.down, t80.down, t81.down, t82.down, t83.down, t84.down, t85.down, t86.down, t87.down, t88.down, t89.down, t90.down, t91.down, t92.down, t93.down, t94.down, t95.down, t96.down, t97.down, t98.down, t99.down, t100.down, t101.down, t102.down, t103.down, t104.down, t105.down, t106.down, t107.down, t108.down, t109.down, t110.down, t111.down, t112.down, t113.down, t114.down, t115.down, t116.down, t117.down, t118.down, t119.down, t120.down, t121.down, t122.down, t123.down, t124.down, t125.down, t126.down, t127.down, t128.down, t129.down, t130.down, t131.down, t132.down, t133.down, t134.down, t135.down, t136.down, t137.down, t138.down, t139.down, t140.down, t141.down, t142.down, t143.down, t144.down, t145.down, t146.down, t147.down, t148.down, t149.down, t150.down, t151.down, t152.down, t153.down, t154.down, t155.down, t156.down, t157.down, t158.down, t159.down, t160.down, t161.down, t162.down, t163.down, t164.down, t165.down, t166.down, t167.down, t168.down, t169.down, t170.down, t171.down, t172.down, t173.down, t174.down, t175.down, t176.down, t177.down, t178.down, t179.down, t180.down, t181.down, t182.down, t183.down, t184.down, t185.down, t186.down, t187.down, t188.down, t189.down, t190.down, t191.down, t192.down, t193.down, t194.down, t195.down, t196.down, t197.down, t198.down, t199.down, t200.down, t201.down, t202.down, t203.down, t204.down, t205.down, t206.down, t207.down, t208.down, t209.down, t210.down, t211.down, t212.down, t213.down, t214.down, t215.down, t216.down, t217.down, t218.down, t219.down, t220.down, t221.down, t222.down, t223.down, t224.down, t225.down, t226.down, t227.down, t228.down, t229.down, t230.down, t231.down, t232.down, t233.down, t234.down, t235.down, t236.down, t237.down, t238.down, t239.down, t240.down, t241.down, t242.down, t243.down, t244.down, t245.down, t246.down, t247.down, t248.down, t249.down, t250.down, t251.down, t252.down, t253.down, t254.down, t255.down, t256.down, t257.down, t258.down, t259.down, t260.down, t261.down, t262.down, t263.down, t264.down, t265.down, t266.down, t267.down, t268.down, t269.down, t270.down, t271.down, t272.down, t273.down, t274.down, t275.down, t276.down, t277.down, t278.down, t279.down, t280.down, t281.down, t282.down, t283.down, t284.down, t285.down]

set_option maxRecDepth 100000 in
theorem hT' : ∀ j < 2048, Nat.land (Nat.shiftRight T (Nat.mul 11 (Nat.mod (2 ^ j) 2053))) 2047 = j :=
  VC.chkT_sound T 2053 2048 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem hL' : ∀ m, 1 ≤ m → m < 32768 → m ∣ L :=
  fun m h1 h2 => VC.chkD_sound L 32767 (by decide +kernel) m h1 (by omega)
set_option maxRecDepth 100000 in
theorem hLPe : LP = VC.LPf 31623 := by decide +kernel
theorem hLP' : ∀ m, 1 ≤ m → m < 31624 → m ∣ LP := fun m h1 h2 => hLPe ▸ VC.dvd_LPf 31623 m h1 (by omega)
theorem hLPq' : ∀ p, p.Prime → p ∣ LP → p < 175032832 := fun p hp hd => by
  have := VC.prime_dvd_LPf 31623 p hp (hLPe ▸ hd); omega
theorem hM' : ∀ m, 1 ≤ m → m < 182 → m ∣ MS :=
  fun m h1 h2 => VC.chkD_sound MS 181 (by decide +kernel) m h1 (by omega)
set_option maxRecDepth 100000 in
theorem hPM' : ∀ r < 182, Nat.land (Nat.shiftRight PS r) 1 = 1 → r.Prime := by decide +kernel
set_option maxRecDepth 100000 in
theorem hok' : ∀ e ∈ Ls, VC.okE 175032832 e = true := List.all_eq_true.1 (by decide +kernel)
theorem h17a : (17, 6) ∈ Ls := by decide +kernel
theorem h17b : (17, 11) ∈ Ls := by decide +kernel

open Classical in
theorem chunk (c : ℕ) (hc : c < 286) :
    ((Finset.Ico (175032832 + 262144 * c) (175032832 + 262144 * c + 262144)).filter VA.good).card = NL.getD c 0 := by
  have h := VC.cR_count (P := 2053) (T := T) (L := L) (RB := 1073741824) (LT := 32768) (OB := 14) (EB := 16) (LP := LP)
    (LQ := LQ) (w := 1205) (g := 20) (nf := 51) (nb := 30) (NB := 30) (XB := 29) (nfB := 95) (S := 31624)
    (lo := 175032832) (b := 175032832 + 262144 * c) (Ls := Ls) chs hT' hL' (by norm_num) hLP' hLPq' (by omega) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
    (by rw [show 2 ^ 30 = 1073741824 by norm_num]; omega) hok' h17a h17b hM' hPM' (by norm_num) (by norm_num) (by norm_num)
  rw [← h]
  have e := allc c hc
  unfold run at e
  rw [show Nat.add 175032832 (Nat.mul 262144 c) = 175032832 + 262144 * c from rfl] at e
  rw [e]
  simp [VA.cnt]

open Classical in
theorem total : ((Finset.Ico 175032832 (175032832 + 262144 * 286)).filter VA.good).card = 344993 := by
  rw [VC.sum_chunks 175032832 (fun c => NL.getD c 0) 286 chunk]
  have hl : NL.length = 286 := by decide +kernel
  rw [← hl, VC.sum_getD]
  decide +kernel

end K

open Classical in
theorem final : ((Finset.Ico 175032832 250006016).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card = 344993 := by
  have h := K.total
  rw [show (175032832 : ℕ) + 262144 * 286 = 250006016 by norm_num] at h
  unfold VA.good at h
  convert h

end OMA.P_oeis_a140454_R1_H4_R1_H2_R1_H2

theorem OMA.solution : OMA.R_oeis_a140454_R1_H4_R1_H2_R1.H2 := OMA.P_oeis_a140454_R1_H4_R1_H2_R1_H2.final
