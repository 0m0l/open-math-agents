/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @max-otc (upstream commit 1975654362f3c125821593fc9053fec019726eed).
Proof from @xor2k (PR #168530, commit 1b4f9c5c4852695afd94e43df60f7ee0d07f1529).
Source: https://github.com/xor2k/open-math-agents/blob/1b4f9c5c4852695afd94e43df60f7ee0d07f1529/proofs/mo-401230.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_401230

/-!
For a reduced coordinate ratio `a / b`, the tangent intersection has ratio
`a(a³ + 2b³) / (-b(b³ + 2a³))`. Every common divisor of the two entries
divides three, and their squared norm grows by more than a factor of nine
outside the exceptional ratios. A finite fiber therefore cannot
contain a point to which the height-increasing step applies. Fermat's theorem
for exponent three and Euler's three-cubes theorem bound the exceptional fibers.
-/

-- The proof of Euler's three-cubes theorem is reused from
-- Erdos677.erdos_677.R2.H1.R1.H1 and Erdos672.erdos_672.variants.oblath.R1.H2.

/-! Lemma L (Euler): if `gcd(s, 3t) = 1`, `s + t` is odd and `s ^ 2 + 3 t ^ 2` is a cube, then
`s + t √-3 = (u + v √-3) ^ 3` for integers `u, v`. Proved in the Eisenstein integers. -/

namespace OMA.Mo401230Euler

open NumberField IsCyclotomicExtension.Rat.Three

/-- The third cyclotomic field. -/
abbrev K3 := CyclotomicField 3 ℚ

instance oma_ne3 : NeZero ((3 : ℕ) : ℚ) := ⟨by norm_num⟩

instance oma_cyc3 : IsCyclotomicExtension {3} ℚ K3 := CyclotomicField.isCyclotomicExtension 3 ℚ

instance oma_pid : IsPrincipalIdealRing (𝓞 K3) := IsCyclotomicExtension.Rat.three_pid K3

lemma hζ3 : IsPrimitiveRoot (IsCyclotomicExtension.zeta 3 ℚ K3) 3 :=
  IsCyclotomicExtension.zeta_spec 3 ℚ K3

/-- The Eisenstein unit `ω`. -/
noncomputable abbrev ω : 𝓞 K3 := hζ3.toInteger

lemma ω_sq : ω ^ 2 = -ω - 1 := eta_sq hζ3

lemma ω_cube : ω ^ 3 = 1 := hζ3.toInteger_cube_eq_one

/-- Integer coordinates in the basis `1, ω` are unique. -/
lemma coord_zero {a b : ℤ} (h : (a : 𝓞 K3) + b * ω = 0) : a = 0 ∧ b = 0 := by
  have hn : ((a ^ 2 - a * b + b ^ 2 : ℤ) : 𝓞 K3) = 0 := by
    have : ((a ^ 2 - a * b + b ^ 2 : ℤ) : 𝓞 K3) = ((a : 𝓞 K3) + b * ω) * (a + b * ω ^ 2) := by
      push_cast
      linear_combination (-(b : 𝓞 K3) ^ 2 * ω - (a : 𝓞 K3) * b + (b : 𝓞 K3) ^ 2) * ω_sq
    rw [this, h, zero_mul]
  have hz : a ^ 2 - a * b + b ^ 2 = 0 := by exact_mod_cast hn
  constructor <;> nlinarith [sq_nonneg (a - b), sq_nonneg a, sq_nonneg b]

lemma coord_eq {a b c d : ℤ} (h : (a : 𝓞 K3) + b * ω = c + d * ω) : a = c ∧ b = d := by
  have := coord_zero (a := a - c) (b := b - d) (by push_cast; linear_combination h)
  omega

/-- Every element of `𝓞 K3` has integer coordinates. -/
lemma exists_coord (x : 𝓞 K3) : ∃ a b : ℤ, x = a + b * ω := by
  obtain ⟨f, rfl⟩ := hζ3.integralPowerBasis.exists_eq_aeval' x
  rw [IsPrimitiveRoot.integralPowerBasis_gen]
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, b, ha⟩ := hp
    obtain ⟨c, d, hc⟩ := hq
    exact ⟨a + c, b + d, by rw [map_add, ha, hc]; push_cast; ring⟩
  | monomial n c =>
    rw [Polynomial.aeval_monomial]
    induction n with
    | zero => exact ⟨c, 0, by simp⟩
    | succ n ih =>
      obtain ⟨a, b, hab⟩ := ih
      refine ⟨-b, a - b, ?_⟩
      rw [pow_succ, ← mul_assoc, hab]
      push_cast
      linear_combination (b : 𝓞 K3) * ω_sq

/-- `√-3 = 1 + 2 ω`. -/
noncomputable abbrev r3 : 𝓞 K3 := 1 + 2 * ω

lemma r3_sq : r3 ^ 2 = -3 := by
  linear_combination 4 * ω_sq

theorem lemma_L {s t b : ℤ} (hc : IsCoprime s (3 * t)) (hpar : Odd (s + t))
    (hb : s ^ 2 + 3 * t ^ 2 = b ^ 3) :
    ∃ u v : ℤ, s = u ^ 3 - 9 * u * v ^ 2 ∧ t = 3 * u ^ 2 * v - 3 * v ^ 3 := by
  set ρ : 𝓞 K3 := s + t * r3 with hρ
  set ρ' : 𝓞 K3 := s - t * r3 with hρ'
  have hprod : ρ * ρ' = (b : 𝓞 K3) ^ 3 := by
    have : ((s ^ 2 + 3 * t ^ 2 : ℤ) : 𝓞 K3) = ((b ^ 3 : ℤ) : 𝓞 K3) := by rw [hb]
    push_cast at this
    rw [← this, hρ, hρ']
    linear_combination (-(t : 𝓞 K3) ^ 2) * r3_sq
  -- coprimality of ρ and ρ'
  have hcop : IsCoprime ρ ρ' := by
    have h3 : IsCoprime s 3 := hc.of_mul_right_left
    have ht : IsCoprime s t := hc.of_mul_right_right
    have hA : IsCoprime (s ^ 2 + 3 * t ^ 2) s := by
      have : IsCoprime (3 * t ^ 2) s := (h3.mul_right ht.pow_right).symm
      have e : s ^ 2 + 3 * t ^ 2 = 3 * t ^ 2 + s * s := by ring
      rw [e]; exact this.add_mul_left_left s
    have hB : IsCoprime (s ^ 2 + 3 * t ^ 2) 2 := by
      obtain ⟨k, hk⟩ := hpar
      refine ⟨1, -(2 * k ^ 2 + 2 * k - 2 * k * t - t + 2 * t ^ 2), ?_⟩
      have : s = 2 * k + 1 - t := by omega
      rw [this]; ring
    obtain ⟨A, B, hAB⟩ := hA.mul_right hB
    refine ⟨A * ρ' + B, B, ?_⟩
    have : ((A * (s ^ 2 + 3 * t ^ 2) + B * (s * 2) : ℤ) : 𝓞 K3) = 1 := by rw [hAB]; simp
    push_cast at this
    rw [← this, hρ, hρ']
    linear_combination (-(A : 𝓞 K3) * (t : 𝓞 K3) ^ 2) * r3_sq
  obtain ⟨γ0, u0, hu0⟩ := exists_associated_pow_of_mul_eq_pow' hcop hprod
  -- ρ = ± ω ^ k * γ0 ^ 3
  have hunit : ∃ k ∈ ({0, 1, 2} : Finset ℕ), ∃ γ1 : 𝓞 K3, ρ = ω ^ k * γ1 ^ 3 := by
    have hm := Units.mem hζ3 u0
    have e : ((IsPrimitiveRoot.isUnit (hζ3.toInteger_isPrimitiveRoot) (by decide)).unit :
      𝓞 K3) = ω := rfl
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with h | h | h | h | h | h <;> subst h
    · exact ⟨0, by simp, γ0, by rw [← hu0]; simp⟩
    · exact ⟨0, by simp, -γ0, by rw [← hu0]; simp; ring⟩
    · exact ⟨1, by simp, γ0, by rw [← hu0]; simp; ring⟩
    · exact ⟨1, by simp, -γ0, by rw [← hu0]; simp; ring⟩
    · exact ⟨2, by simp, γ0, by rw [← hu0]; simp; ring⟩
    · exact ⟨2, by simp, -γ0, by rw [← hu0]; simp; ring⟩
  obtain ⟨k, hk, γ1, hγ1⟩ := hunit
  -- normalise γ1 to have even ω-coordinate
  obtain ⟨c, d, hcd⟩ := exists_coord γ1
  have hnorm : ∃ u v : ℤ, γ1 ^ 3 = (u + v * r3) ^ 3 := by
    rcases Int.even_or_odd d with ⟨v, hv⟩ | hd
    · exact ⟨c - v, v, by rw [hcd, hv]; push_cast; ring⟩
    · rcases Int.even_or_odd c with ⟨w, hw⟩ | hco
      · -- ω^2 γ1 = (d - c) + (-c) ω, and -c is even
        refine ⟨d - c + w, -w, ?_⟩
        have : γ1 ^ 3 = (ω ^ 2 * γ1) ^ 3 := by
          rw [mul_pow, ← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, ω_cube]; ring
        rw [this, hcd, hw]
        push_cast
        have e2 : ω ^ 2 * ((c : 𝓞 K3) + d * ω) = (d - c) + (-c) * ω := by
          linear_combination (c : 𝓞 K3) * ω_sq + (d : 𝓞 K3) * ω_cube
        rw [hw] at e2; push_cast at e2
        rw [e2]; ring
      · -- ω γ1 = -d + (c - d) ω, and c - d is even
        obtain ⟨w, hw⟩ : Even (c - d) := by
          rcases hco with ⟨i, hi⟩; rcases hd with ⟨j, hj⟩; exact ⟨i - j, by omega⟩
        refine ⟨-d - w, w, ?_⟩
        have : γ1 ^ 3 = (ω * γ1) ^ 3 := by rw [mul_pow, ω_cube, one_mul]
        rw [this, hcd]
        have e1 : ω * ((c : 𝓞 K3) + d * ω) = -d + ((c - d : ℤ) : 𝓞 K3) * ω := by
          push_cast; linear_combination (d : 𝓞 K3) * ω_sq
        rw [e1, hw]; push_cast; ring
  obtain ⟨u, v, huv⟩ := hnorm
  rw [huv] at hγ1
  set P := u ^ 3 - 9 * u * v ^ 2 with hP
  set Q := 3 * u ^ 2 * v - 3 * v ^ 3 with hQ
  have hcube : ((u : 𝓞 K3) + v * r3) ^ 3 = P + Q * r3 := by
    rw [hP, hQ]; push_cast
    linear_combination (3 * (u : 𝓞 K3) * v ^ 2 + (v : 𝓞 K3) ^ 3 * r3) * r3_sq
  rw [hcube] at hγ1
  -- compare coordinates in each case
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · refine ⟨u, v, ?_⟩
    have h0 : ((s + t : ℤ) : 𝓞 K3) + ((2 * t : ℤ) : 𝓞 K3) * ω
        = ((P + Q : ℤ) : 𝓞 K3) + ((2 * Q : ℤ) : 𝓞 K3) * ω := by
      push_cast; linear_combination hγ1
    have := coord_eq h0
    constructor <;> omega
  · exfalso
    have h0 : ((s + t : ℤ) : 𝓞 K3) + ((2 * t : ℤ) : 𝓞 K3) * ω
        = ((-2 * Q : ℤ) : 𝓞 K3) + ((P - Q : ℤ) : 𝓞 K3) * ω := by
      push_cast; linear_combination hγ1 + 2 * (Q : 𝓞 K3) * ω_sq
    have := coord_eq h0
    obtain ⟨k, hk⟩ := hpar
    omega
  · exfalso
    have h0 : ((s + t : ℤ) : 𝓞 K3) + ((2 * t : ℤ) : 𝓞 K3) * ω
        = ((Q - P : ℤ) : 𝓞 K3) + ((-(P + Q) : ℤ) : 𝓞 K3) * ω := by
      push_cast; linear_combination hγ1 + ((P : 𝓞 K3) + Q) * ω_sq + 2 * (Q : 𝓞 K3) * ω_cube
    have := coord_eq h0
    obtain ⟨k, hk⟩ := hpar
    omega

/-- If `u ^ 3 - 9 u v ^ 2 + 3 u ^ 2 v - 3 v ^ 3` is odd then `u + v` is odd. -/
lemma odd_add_of_odd_PQ {u v : ℤ}
    (h : Odd (u ^ 3 - 9 * u * v ^ 2 + (3 * u ^ 2 * v - 3 * v ^ 3))) : Odd (u + v) := by
  rcases Int.even_or_odd (u + v) with ⟨m, hm⟩ | ho
  · exfalso
    have hu : u = 2 * m - v := by omega
    rw [← Int.not_even_iff_odd] at h
    apply h
    exact ⟨4 * m ^ 3 - 12 * m * v ^ 2 + 4 * v ^ 3, by rw [hu]; ring⟩
  · exact ho

lemma isCoprime_two_of_odd {n : ℤ} (h : Odd n) : IsCoprime n 2 := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨1, -k, by ring⟩

lemma cube_left {a b c : ℤ} (h : IsCoprime a b) (habc : a * b = c ^ 3) : ∃ d, a = d ^ 3 :=
  Int.eq_pow_of_mul_eq_pow_odd_left h (by decide) habc

lemma natAbs_le_of_mul {a b : ℤ} (hb : b ≠ 0) : a.natAbs ≤ (a * b).natAbs := by
  rw [Int.natAbs_mul]
  exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hb)

theorem euler_aux (n : ℕ) : ∀ x y z : ℤ, z.natAbs = n → x ^ 3 + y ^ 3 = 2 * z ^ 3 → x ≠ y →
    z ≠ 0 → False := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x y z hn h hxy hz
  have ih' : ∀ a b c : ℤ, a ^ 3 + b ^ 3 = 2 * c ^ 3 → a ≠ b → c ≠ 0 →
      c.natAbs < z.natAbs → False :=
    fun a b c h1 h2 h3 h4 => ih _ (hn ▸ h4) a b c rfl h1 h2 h3
  clear ih hn
  -- Step A: x and y coprime
  have hcop : IsCoprime x y := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hg
    obtain ⟨p, hp, hpx, hpy⟩ := Nat.Prime.not_coprime_iff_dvd.mp hg
    obtain ⟨x1, rfl⟩ := Int.natCast_dvd.mpr hpx
    obtain ⟨y1, rfl⟩ := Int.natCast_dvd.mpr hpy
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hpz : (p : ℤ) ∣ z := by
      have h3 : (p : ℤ) ^ 3 ∣ 2 * z ^ 3 := ⟨x1 ^ 3 + y1 ^ 3, by rw [← h]; ring⟩
      have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      rcases hpp.dvd_or_dvd (dvd_trans (dvd_pow_self _ (by norm_num)) h3) with h2 | h2
      · -- p ∣ 2, so p = 2
        have hp2 : p = 2 := by
          have : p ∣ 2 := by exact_mod_cast h2
          exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this
        subst hp2
        obtain ⟨k, hk⟩ := h3
        push_cast at hk ⊢
        have : (2 : ℤ) ∣ z ^ 3 := ⟨2 * k, by linarith⟩
        exact Int.prime_two.dvd_of_dvd_pow this
      · exact hpp.dvd_of_dvd_pow h2
    obtain ⟨z1, rfl⟩ := hpz
    have h1 : x1 ^ 3 + y1 ^ 3 = 2 * z1 ^ 3 := by
      have hp3 : (p : ℤ) ^ 3 ≠ 0 := pow_ne_zero _ hp0
      apply mul_left_cancel₀ hp3
      linear_combination h
    apply ih' x1 y1 z1 h1 (fun e => hxy (by rw [e])) (fun e => hz (by rw [e, mul_zero]))
    have hz1 : z1.natAbs ≠ 0 := by
      intro h0; apply hz; simp [Int.natAbs_eq_zero.mp h0]
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact lt_mul_left (Nat.pos_of_ne_zero hz1) hp.one_lt
  -- Step B: x, y odd; write x = s + t, y = s - t
  have hxy_even : Even (x + y) := by
    have h2 : Even (x ^ 3 + y ^ 3) := ⟨z ^ 3, by rw [h]; ring⟩
    rw [Int.even_add, Int.even_pow' (by norm_num), Int.even_pow' (by norm_num)] at h2
    rw [Int.even_add]; exact h2
  obtain ⟨s, hs⟩ := hxy_even
  have hxodd : Odd x := by
    rcases Int.even_or_odd x with hx | hx
    · exfalso
      have hy : Even y := by
        obtain ⟨r, hr⟩ := hx
        exact ⟨s - r, by omega⟩
      have h2 := Int.isCoprime_iff_gcd_eq_one.mp hcop
      have : (2 : ℤ) ∣ (Int.gcd x y : ℤ) := Int.dvd_coe_gcd hx.two_dvd hy.two_dvd
      rw [h2] at this; norm_num at this
    · exact hx
  set t := x - s with ht
  have hx' : x = s + t := by omega
  have hy' : y = s - t := by omega
  have hpar : Odd (s + t) := by rw [← hx']; exact hxodd
  have ht0 : t ≠ 0 := by intro h0; apply hxy; omega
  have heq : s * (s ^ 2 + 3 * t ^ 2) = z ^ 3 := by
    have : (s + t) ^ 3 + (s - t) ^ 3 = 2 * z ^ 3 := by rw [← hx', ← hy']; exact h
    linarith [this]
  have hs0 : s ≠ 0 := by
    intro h0; apply hz; rw [h0, zero_mul] at heq; exact pow_eq_zero_iff (by norm_num) |>.mp heq.symm
  have hst : IsCoprime s t := by
    obtain ⟨a, b, hab⟩ := hcop
    exact ⟨a + b, a - b, by rw [← hab, hx', hy']; ring⟩
  have hM3 : 3 ≤ (s ^ 2 + 3 * t ^ 2).natAbs := by
    have : 0 < t ^ 2 := by positivity
    have : 3 ≤ s ^ 2 + 3 * t ^ 2 := by nlinarith [sq_nonneg s]
    omega
  by_cases h3s : (3 : ℤ) ∣ s
  · -- Case 2: 3 ∣ s
    obtain ⟨s', rfl⟩ := h3s
    have h3t : IsCoprime t 3 := by
      rw [isCoprime_comm, Prime.coprime_iff_not_dvd Int.prime_three]
      intro h3; exact Int.prime_three.not_isUnit (hst.isUnit_of_dvd' (dvd_mul_right 3 s') h3)
    have hs't : IsCoprime s' t := hst.of_mul_left_right
    have h3z : (3 : ℤ) ∣ z := by
      apply Int.prime_three.dvd_of_dvd_pow (n := 3)
      exact ⟨s' * (9 * s' ^ 2 + 3 * t ^ 2), by rw [← heq]; ring⟩
    obtain ⟨w, rfl⟩ := h3z
    set M := t ^ 2 + 3 * s' ^ 2 with hM
    have hw : s' * M = 3 * w ^ 3 := by
      have : 27 * (s' * M) = 27 * (3 * w ^ 3) := by rw [hM]; linear_combination 3 * heq
      linarith
    have hM3' : ¬ (3 : ℤ) ∣ M := by
      intro h3
      have : (3 : ℤ) ∣ t ^ 2 := by
        have := dvd_sub h3 (dvd_mul_right 3 (s' ^ 2)); rwa [hM, add_sub_cancel_right] at this
      have := Int.prime_three.dvd_of_dvd_pow this
      exact Int.prime_three.not_isUnit (h3t.isUnit_of_dvd' this (dvd_refl 3))
    have h3s' : (3 : ℤ) ∣ s' := by
      rcases Int.prime_three.dvd_or_dvd (⟨w ^ 3, hw⟩ : (3 : ℤ) ∣ s' * M) with h | h
      · exact h
      · exact absurd h hM3'
    obtain ⟨s'', rfl⟩ := h3s'
    have hw' : s'' * M = w ^ 3 := by linarith [hw]
    have hs''M : IsCoprime s'' M := by
      have : IsCoprime s'' t := hs't.of_mul_left_right
      have h1 : IsCoprime s'' (t ^ 2) := this.pow_right
      have e : M = t ^ 2 + s'' * (27 * s'') := by rw [hM]; ring
      rw [e]; exact h1.add_mul_left_right _
    obtain ⟨c, hc⟩ := cube_left hs''M hw'
    obtain ⟨b, hb⟩ := cube_left hs''M.symm (by rw [mul_comm]; exact hw')
    have hL1 : IsCoprime t (3 * (3 * s'')) := h3t.mul_right hs't.symm
    have hL2 : Odd (t + 3 * s'') := by
      have : t + 3 * s'' = 3 * (3 * s'') + t - 2 * (3 * s'') := by ring
      rw [this]
      obtain ⟨k, hk⟩ := hpar
      exact ⟨k - 3 * s'', by omega⟩
    obtain ⟨u, v, hu, hv⟩ := lemma_L hL1 hL2 (by have := hb; rw [hM] at this; exact this)
    have hvc : v * ((u - v) * (u + v)) = c ^ 3 := by
      rw [← hc]
      have : 3 * (v * ((u - v) * (u + v))) = 3 * s'' := by linear_combination -hv
      omega
    have huv : IsCoprime u v := by
      have h1 : IsCoprime t (3 * s'') := hs't.symm
      rw [hu, hv] at h1
      have e1 : u ^ 3 - 9 * u * v ^ 2 = u * (u ^ 2 - 9 * v ^ 2) := by ring
      have e2 : 3 * u ^ 2 * v - 3 * v ^ 3 = v * (3 * u ^ 2 - 3 * v ^ 2) := by ring
      rw [e1, e2] at h1
      exact h1.of_mul_left_left.of_mul_right_left
    have hodd : Odd (u + v) := by
      have h1 := hL2
      rw [hu, hv] at h1
      exact odd_add_of_odd_PQ h1
    have hvm : IsCoprime v (u - v) := by
      have e : u - v = u + v * (-1) := by ring
      rw [e]; exact huv.symm.add_mul_left_right _
    have hvp : IsCoprime v (u + v) := by
      have e : u + v = u + v * 1 := by ring
      rw [e]; exact huv.symm.add_mul_left_right _
    have hmp : IsCoprime (u - v) (u + v) := by
      have h2 : IsCoprime (u - v) 2 := isCoprime_two_of_odd (by
        obtain ⟨k, hk⟩ := hodd; exact ⟨k - v, by omega⟩)
      have h2v : IsCoprime (u - v) (2 * v) := h2.mul_right hvm.symm
      have e : u + v = 2 * v + (u - v) * 1 := by ring
      rw [e]; exact h2v.add_mul_left_right _
    obtain ⟨γ, hγ⟩ := cube_left (hvm.mul_right hvp) hvc
    obtain ⟨α, hα⟩ := cube_left (hmp.mul_right hvm.symm) (by rw [← hvc]; ring)
    obtain ⟨β, hβ⟩ := cube_left (hmp.symm.mul_right hvp.symm) (by rw [← hvc]; ring)
    have hv0 : v ≠ 0 := by
      intro h0; apply hs0; rw [h0] at hv; linarith [hv]
    have hu0 : u ≠ 0 := by
      intro h0; apply ht0; rw [hu, h0]; ring
    have hγ0 : γ ≠ 0 := by rintro rfl; apply hv0; rw [hγ]; ring
    apply ih' β (-α) γ (by linear_combination -hβ + hα + 2 * hγ) ?_ hγ0 ?_
    · intro e
      apply hu0
      have : β ^ 3 = -(α ^ 3) := by rw [e]; ring
      linarith [hα, hβ, this]
    · -- |γ| ≤ |c| ≤ |w| < 3 |w| = |z|
      have hc0 : c ≠ 0 := by
        rintro rfl; apply hs0; rw [hc]; ring
      have hγc : γ.natAbs ^ 3 ≤ c.natAbs ^ 3 := by
        rw [← Int.natAbs_pow, ← Int.natAbs_pow, ← hγ, ← hvc]
        have hm : (u - v) * (u + v) ≠ 0 := by
          intro h0; apply hc0; have := hvc; rw [h0, mul_zero] at this
          exact pow_eq_zero_iff (by norm_num) |>.mp this.symm
        exact natAbs_le_of_mul hm
      have hγc' : γ.natAbs ≤ c.natAbs :=
        (Nat.pow_le_pow_iff_left (by norm_num)).mp hγc
      have hb0 : b ≠ 0 := by
        rintro rfl; have : M = 0 := by rw [hb]; ring
        rw [hM] at this; nlinarith [sq_pos_of_ne_zero ht0, sq_nonneg s'']
      have hwcb : w ^ 3 = (c * b) ^ 3 := by rw [mul_pow, ← hc, ← hb, hw']
      have hw : w.natAbs = c.natAbs * b.natAbs := by
        rw [← Int.natAbs_mul]
        have := congrArg Int.natAbs hwcb
        rw [Int.natAbs_pow, Int.natAbs_pow] at this
        exact Nat.pow_left_injective (by norm_num) this
      have hb1 : 1 ≤ b.natAbs := Int.natAbs_pos.mpr hb0
      rw [Int.natAbs_mul]
      norm_num
      nlinarith [Int.natAbs_pos.mpr hc0]
  · -- Case 1: 3 ∤ s
    have h3 : IsCoprime s 3 := by
      rw [isCoprime_comm, Prime.coprime_iff_not_dvd Int.prime_three]; exact h3s
    have hL1 : IsCoprime s (3 * t) := h3.mul_right hst
    have hsM : IsCoprime s (s ^ 2 + 3 * t ^ 2) := by
      have : IsCoprime s (3 * t ^ 2) := h3.mul_right hst.pow_right
      have e : s ^ 2 + 3 * t ^ 2 = 3 * t ^ 2 + s * s := by ring
      rw [e]; exact this.add_mul_left_right _
    obtain ⟨a, ha⟩ := cube_left hsM heq
    obtain ⟨b, hb⟩ := cube_left hsM.symm (by rw [mul_comm]; exact heq)
    obtain ⟨u, v, hu, hv⟩ := lemma_L hL1 hpar hb
    have huv : IsCoprime u v := by
      have h1 := hst
      rw [hu, hv] at h1
      have e1 : u ^ 3 - 9 * u * v ^ 2 = u * (u ^ 2 - 9 * v ^ 2) := by ring
      have e2 : 3 * u ^ 2 * v - 3 * v ^ 3 = v * (3 * u ^ 2 - 3 * v ^ 2) := by ring
      rw [e1, e2] at h1
      exact h1.of_mul_left_left.of_mul_right_left
    have hu3 : IsCoprime u 3 := by
      have h1 := h3
      rw [hu, show u ^ 3 - 9 * u * v ^ 2 = u * (u ^ 2 - 9 * v ^ 2) by ring] at h1
      exact h1.of_mul_left_left
    have hodd : Odd (u + v) := by
      apply odd_add_of_odd_PQ; rw [← hu, ← hv]; exact hpar
    have hsfac : s = u * ((u - 3 * v) * (u + 3 * v)) := by rw [hu]; ring
    have hu3v : IsCoprime u (3 * v) := hu3.mul_right huv
    have hum : IsCoprime u (u - 3 * v) := by
      have e : u - 3 * v = -(3 * v) + u * 1 := by ring
      rw [e]; exact hu3v.neg_right.add_mul_left_right _
    have hup : IsCoprime u (u + 3 * v) := by
      have e : u + 3 * v = 3 * v + u * 1 := by ring
      rw [e]; exact hu3v.add_mul_left_right _
    have hmp : IsCoprime (u - 3 * v) (u + 3 * v) := by
      have h2 : IsCoprime (u - 3 * v) 2 := isCoprime_two_of_odd (by
        obtain ⟨k, hk⟩ := hodd; exact ⟨k - 2 * v, by omega⟩)
      have h3' : IsCoprime (u - 3 * v) 3 := by
        have e : u - 3 * v = u + 3 * (-v) := by ring
        rw [e]; exact (hu3.symm.add_mul_left_right _).symm
      have hv' : IsCoprime (u - 3 * v) v := by
        have e : u - 3 * v = u + v * (-3) := by ring
        rw [e]; exact (huv.symm.add_mul_left_right _).symm
      have h6 : IsCoprime (u - 3 * v) (6 * v) := by
        have := (h2.mul_right h3').mul_right hv'
        convert this using 2; ring
      have e : u + 3 * v = 6 * v + (u - 3 * v) * 1 := by ring
      rw [e]; exact h6.add_mul_left_right _
    rw [hsfac] at ha
    obtain ⟨α, hα⟩ := cube_left (hum.mul_right hup) ha
    obtain ⟨β, hβ⟩ := cube_left (hmp.mul_right hum.symm) (by rw [← ha]; ring)
    obtain ⟨γ, hγ⟩ := cube_left (hmp.symm.mul_right hup.symm) (by rw [← ha]; ring)
    have hu0 : u ≠ 0 := by intro h0; apply hs0; rw [hsfac, h0, zero_mul]
    have hv0 : v ≠ 0 := by intro h0; apply ht0; rw [hv, h0]; ring
    have hα0 : α ≠ 0 := by rintro rfl; apply hu0; rw [hα]; ring
    apply ih' β γ α (by linear_combination -hβ - hγ + 2 * hα) ?_ hα0 ?_
    · intro e; apply hv0
      have : β ^ 3 = γ ^ 3 := by rw [e]
      linarith [hβ, hγ, this]
    · -- |α|^3 = |u| ≤ |s| < |z|^3
      have hm : (u - 3 * v) * (u + 3 * v) ≠ 0 := by
        intro h0; apply hs0; rw [hsfac, h0, mul_zero]
      have h1 : α.natAbs ^ 3 ≤ s.natAbs := by
        rw [← Int.natAbs_pow, ← hα, hsfac]; exact natAbs_le_of_mul hm
      have h2 : z.natAbs ^ 3 = s.natAbs * (s ^ 2 + 3 * t ^ 2).natAbs := by
        rw [← Int.natAbs_pow, ← heq, Int.natAbs_mul]
      have hs1 : 1 ≤ s.natAbs := Int.natAbs_pos.mpr hs0
      have h3' : α.natAbs ^ 3 < z.natAbs ^ 3 := by rw [h2]; nlinarith
      exact (Nat.pow_lt_pow_iff_left (by norm_num)).mp h3'

/-- Euler: `x ^ 3 + y ^ 3 = 2 z ^ 3` forces `x = y` or `z = 0`. -/
theorem euler_cubes (x y z : ℤ) (h : x ^ 3 + y ^ 3 = 2 * z ^ 3) : x = y ∨ z = 0 := by
  by_contra hc
  push Not at hc
  exact euler_aux _ x y z rfl h hc.1 hc.2

end OMA.Mo401230Euler


namespace OMA.Mo401230

open OMA.S_mo_401230 (solutions)

private lemma cube_injective : Function.Injective (fun x : ℚ => x ^ 3) :=
  (show Odd (3 : ℕ) by decide).pow_injective

private lemma rat_num_eq_mul_den (q : ℚ) : (q.num : ℚ) = q * q.den :=
  (div_eq_iff (by exact_mod_cast q.den_nz : (q.den : ℚ) ≠ 0)).mp q.num_div_den

private lemma euler_rat {x y a : ℚ} (ha : a ≠ 0) (h : x ^ 3 + y ^ 3 = 2 * a ^ 3) :
    x = y := by
  let d : ℚ := (x.den : ℚ) * y.den * a.den
  let X : ℤ := x.num * y.den * a.den
  let Y : ℤ := y.num * x.den * a.den
  let A : ℤ := a.num * x.den * y.den
  have hd : d ≠ 0 := by
    have := x.pos
    have := y.pos
    have := a.pos
    exact ne_of_gt (by dsimp [d]; positivity)
  have hX : (X : ℚ) = x * d := by
    dsimp [X, d]
    push_cast
    rw [rat_num_eq_mul_den]
    ring
  have hY : (Y : ℚ) = y * d := by
    dsimp [Y, d]
    push_cast
    rw [rat_num_eq_mul_den]
    ring
  have hA : (A : ℚ) = a * d := by
    dsimp [A, d]
    push_cast
    rw [rat_num_eq_mul_den]
    ring
  have hInt : X ^ 3 + Y ^ 3 = 2 * A ^ 3 := by
    have hQ : (X : ℚ) ^ 3 + (Y : ℚ) ^ 3 = 2 * (A : ℚ) ^ 3 := by
      rw [hX, hY, hA]
      linear_combination d ^ 3 * h
    exact_mod_cast hQ
  rcases OMA.Mo401230Euler.euler_cubes X Y A hInt with hxy | hA0
  · apply mul_right_cancel₀ hd
    rw [← hX, ← hY, hxy]
  · have : a * d = 0 := by rw [← hA, hA0, Int.cast_zero]
    exact (mul_ne_zero ha hd this).elim

private lemma finite_cube (a : ℚ) (ha : a ≠ 0) : (solutions (a ^ 3)).Finite := by
  refine (Set.finite_singleton (0, a)).insert (a, 0) |>.subset ?_
  rintro ⟨x, y⟩ h
  change x ^ 3 + y ^ 3 = a ^ 3 at h
  by_cases hx : x = 0
  · subst x
    have hy : y = a := cube_injective (by simpa using h)
    subst y
    simp
  by_cases hy : y = 0
  · subst y
    have hx' : x = a := cube_injective (by simpa using h)
    subst x
    simp
  exact ((fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree) x y a hx hy ha h).elim

private lemma finite_twice_cube (a : ℚ) (ha : a ≠ 0) :
    (solutions (2 * a ^ 3)).Finite := by
  refine (Set.finite_singleton (a, a)).subset ?_
  rintro ⟨x, y⟩ h
  change x ^ 3 + y ^ 3 = 2 * a ^ 3 at h
  have hxy := euler_rat ha h
  subst y
  have hx : x = a := cube_injective (by linarith)
  subst x
  simp

private lemma zero_infinite : (solutions 0).Infinite := by
  apply (Set.infinite_range_of_injective
    (f := fun t : ℚ => (t, -t)) (fun _ _ h => congrArg Prod.fst h)).mono
  rintro _ ⟨t, rfl⟩
  change t ^ 3 + (-t) ^ 3 = 0
  ring

/-- One coordinate of the homogeneous tangent formula for the ratio. -/
private def tangentNumerator (a b : ℤ) : ℤ :=
  a * (a ^ 3 + 2 * b ^ 3)

/-- The squared Euclidean norm of the reduced integer pair representing a rational number. -/
private def height (q : ℚ) : ℤ := q.num ^ 2 + (q.den : ℤ) ^ 2

private lemma tangent_common_divisor {a b d : ℤ} (hab : IsCoprime a b)
    (ha : d ∣ tangentNumerator a b) (hb : d ∣ tangentNumerator b a) : d ∣ 3 := by
  have hcoprime (x y : ℤ) (h : IsCoprime x y) : IsCoprime x (tangentNumerator y x) := by
    unfold tangentNumerator
    rw [show y ^ 3 + 2 * x ^ 3 = y ^ 3 + x * (2 * x ^ 2) by ring]
    exact h.mul_right (h.pow_right.add_mul_left_right _)
  have hda := ((hcoprime a b hab).of_isCoprime_of_dvd_right hb).symm
  have hdb := ((hcoprime b a hab.symm).of_isCoprime_of_dvd_right ha).symm
  have h₁ : d ∣ a ^ 3 + 2 * b ^ 3 := hda.dvd_of_dvd_mul_left ha
  have h₂ : d ∣ b ^ 3 + 2 * a ^ 3 := hdb.dvd_of_dvd_mul_left hb
  apply (hda.pow_right (n := 3)).dvd_of_dvd_mul_right
  rw [show (3 : ℤ) * a ^ 3 = 2 * (b ^ 3 + 2 * a ^ 3) - (a ^ 3 + 2 * b ^ 3) by ring]
  exact dvd_sub (h₂.mul_left 2) h₁

private lemma powers_bound {a b : ℤ} (ha : 2 ≤ |a|) (hba : |b| ≤ |a|) :
    9 * (a ^ 2 + b ^ 2) < a ^ 8 + b ^ 8 := by
  have h₁ : (4 : ℤ) ≤ a ^ 2 := by
    have : (2 : ℤ) ^ 2 ≤ a ^ 2 := sq_le_sq.mpr (by simpa using ha)
    norm_num at this ⊢
    exact this
  have h₂ : b ^ 2 ≤ a ^ 2 := sq_le_sq.mpr hba
  have h₃ : (4 : ℤ) ^ 3 ≤ (a ^ 2) ^ 3 := pow_le_pow_left₀ (by norm_num) h₁ _
  have h₄ : (18 : ℤ) < (a ^ 2) ^ 3 := by linarith
  calc
    9 * (a ^ 2 + b ^ 2) ≤ 18 * a ^ 2 := by linarith
    _ < (a ^ 2) ^ 3 * a ^ 2 := mul_lt_mul_of_pos_right h₄ (by omega)
    _ ≤ a ^ 8 + b ^ 8 := by
      rw [show (a ^ 2) ^ 3 * a ^ 2 = a ^ 8 by ring]
      exact le_add_of_nonneg_right (by positivity)

private lemma tangent_norm_bound (a b : ℤ) :
    a ^ 8 + b ^ 8 ≤ tangentNumerator a b ^ 2 + tangentNumerator b a ^ 2 := by
  have hfactor : 0 ≤ a ^ 2 - a * b + b ^ 2 := by
    nlinarith only [sq_nonneg a, sq_nonneg b, sq_nonneg (a - b)]
  apply sub_nonneg.mp
  rw [show tangentNumerator a b ^ 2 + tangentNumerator b a ^ 2 - (a ^ 8 + b ^ 8) =
      4 * a ^ 2 * b ^ 2 * (a + b) ^ 2 * (a ^ 2 - a * b + b ^ 2) by
        unfold tangentNumerator
        ring]
  positivity

private lemma tangent_height (q : ℚ) (hzero : q ≠ 0) (hone : q ≠ 1) (hneg : q ≠ -1)
    (hB : tangentNumerator (q.den : ℤ) q.num ≠ 0) :
    height q < height (Rat.divInt (tangentNumerator q.num (q.den : ℤ))
      (-(tangentNumerator (q.den : ℤ) q.num))) := by
  let a : ℤ := q.num
  let b : ℤ := q.den
  let A : ℤ := tangentNumerator a b
  let B : ℤ := tangentNumerator b a
  let q' : ℚ := Rat.divInt A (-B)
  change height q < height q'
  have hab : IsCoprime a b := by
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    simpa [a, b, Int.gcd_def] using q.reduced
  have hb : 0 < b := by dsimp [b]; exact_mod_cast q.pos
  have ha : a ≠ 0 := Rat.num_ne_zero.mpr hzero
  have hreduced : Rat.divInt a b = q := q.num_divInt_den
  have hlarge : 2 ≤ |a| ∨ 2 ≤ |b| := by
    by_contra! h
    have ha' := abs_lt.mp h.1
    have hb' := abs_lt.mp h.2
    have hb1 : b = 1 := by omega
    have ha1 : a = 1 ∨ a = -1 := by omega
    rw [hb1, Rat.divInt_one] at hreduced
    rcases ha1 with h | h
    · exact hone (by simpa [h] using hreduced.symm)
    · exact hneg (by simpa [h] using hreduced.symm)
  have hbound : 9 * (a ^ 2 + b ^ 2) < a ^ 8 + b ^ 8 := by
    rcases le_total |a| |b| with h | h
    · simpa only [add_comm] using powers_bound (a := b) (b := a) (by omega) h
    · exact powers_bound (by omega) h
  obtain ⟨d, hAeq, hBeq⟩ :=
    Rat.num_den_mk (q := q') (n := A) (d := -B) (neg_ne_zero.mpr hB) rfl
  have hdA : d ∣ A := ⟨q'.num, hAeq⟩
  have hdB : d ∣ B := dvd_neg.mp ⟨q'.den, hBeq⟩
  have hd3 := tangent_common_divisor hab hdA hdB
  have hdle : |d| ≤ 3 := by
    simpa using Int.le_abs_of_dvd (by norm_num : (3 : ℤ) ≠ 0) ((abs_dvd d 3).mpr hd3)
  have hdsq : d ^ 2 ≤ 9 := by
    have : d ^ 2 ≤ (3 : ℤ) ^ 2 := sq_le_sq.mpr (by simpa using hdle)
    norm_num at this ⊢
    exact this
  have hheight : 0 ≤ height q' := by unfold height; positivity
  apply (mul_lt_mul_iff_of_pos_left (by norm_num : (0 : ℤ) < 9)).mp
  calc
    9 * height q < A ^ 2 + B ^ 2 := hbound.trans_le (tangent_norm_bound a b)
    _ = d ^ 2 * height q' := by
      rw [hAeq, show B = -(d * q'.den) by omega]
      unfold height
      ring
    _ ≤ 9 * height q' := mul_le_mul_of_nonneg_right hdsq hheight

/-- A tangent intersection raises the height of the coordinate ratio on a nonexceptional fiber. -/
private lemma tangent_step {n : ℚ} (hn : n ≠ 0)
    (hforms : ∀ a : ℚ, n ≠ a ^ 3 ∧ n ≠ 2 * a ^ 3) {p : ℚ × ℚ} (hp : p ∈ solutions n) :
    ∃ p' ∈ solutions n, height (p.1 / p.2) < height (p'.1 / p'.2) := by
  rcases p with ⟨x, y⟩
  change x ^ 3 + y ^ 3 = n at hp
  have hx : x ≠ 0 := by
    intro hx
    apply (hforms y).1
    simpa [hx] using hp.symm
  have hy : y ≠ 0 := by
    intro hy
    apply (hforms x).1
    simpa [hy] using hp.symm
  have hxy : x ≠ y := by
    intro h
    apply (hforms y).2
    rw [h] at hp
    linarith
  let q := x / y
  have hq₀ : q ≠ 0 := div_ne_zero hx hy
  have hq₁ : q ≠ 1 := by
    intro h
    exact hxy (by simpa using (div_eq_iff hy).mp h)
  have hq_neg_one : q ≠ -1 := by
    intro h
    have hxy' : x = -y := by simpa using (div_eq_iff hy).mp h
    apply hn
    rw [← hp, hxy']
    ring
  let a : ℤ := q.num
  let b : ℤ := q.den
  let A : ℤ := tangentNumerator a b
  let B : ℤ := tangentNumerator b a
  let D : ℚ := (a : ℚ) ^ 3 - (b : ℚ) ^ 3
  let scale : ℚ := y / (b : ℚ)
  have hb : (b : ℚ) ≠ 0 := by simp [b]
  have hyrepr : scale * (b : ℚ) = y := div_mul_cancel₀ _ hb
  have hxrepr : scale * (a : ℚ) = x := calc
    scale * (a : ℚ) = y * ((a : ℚ) / (b : ℚ)) := by unfold scale; ring
    _ = y * q := by rw [show (a : ℚ) / (b : ℚ) = q by simpa [a, b] using q.num_div_den]
    _ = x := by unfold q; rw [mul_comm, div_mul_cancel₀ _ hy]
  have hD : D ≠ 0 := by
    intro h
    have hab : (a : ℚ) = (b : ℚ) := cube_injective (sub_eq_zero.mp h)
    exact hxy (by rw [← hxrepr, hab, hyrepr])
  let z : ℚ := scale / D
  have hz : z ≠ 0 := div_ne_zero (div_ne_zero hy hb) hD
  have hzD : z * D = scale := div_mul_cancel₀ _ hD
  have hid : (A : ℚ) ^ 3 + (-(B : ℚ)) ^ 3 = ((a : ℚ) ^ 3 + (b : ℚ) ^ 3) * D ^ 3 := by
    dsimp [A, B, D, tangentNumerator]
    push_cast
    ring
  have hnew : (z * (A : ℚ)) ^ 3 + (z * -(B : ℚ)) ^ 3 = n := calc
    (z * (A : ℚ)) ^ 3 + (z * -(B : ℚ)) ^ 3 = (z * D) ^ 3 * ((a : ℚ) ^ 3 + (b : ℚ) ^ 3) := by
      rw [mul_pow, mul_pow, ← mul_add, hid, mul_pow]
      ring
    _ = n := by
      rw [hzD]
      rw [← hxrepr, ← hyrepr] at hp
      linear_combination hp
  have hB : B ≠ 0 := by
    intro e
    apply (hforms (z * (A : ℚ))).1
    simpa [e] using hnew.symm
  refine ⟨(z * (A : ℚ), z * -(B : ℚ)), hnew, ?_⟩
  change height q < height ((z * (A : ℚ)) / (z * -(B : ℚ)))
  rw [mul_div_mul_left _ _ hz, ← Int.cast_neg, Rat.intCast_div_eq_divInt]
  exact tangent_height q hq₀ hq₁ hq_neg_one hB

end OMA.Mo401230

open OMA.Mo401230 in
theorem OMA.solution : type_of% @OMA.S_mo_401230.main := by
  intro n
  constructor
  · rintro ⟨hne, hfinite⟩
    have hn : n ≠ 0 := by
      rintro rfl
      exact zero_infinite hfinite
    by_contra h
    have hforms (a : ℚ) : n ≠ a ^ 3 ∧ n ≠ 2 * a ^ 3 := by
      constructor
      · intro hc
        exact h ⟨a, fun ha => hn (by simpa [ha] using hc), Or.inl hc⟩
      · intro hc
        exact h ⟨a, fun ha => hn (by simpa [ha] using hc), Or.inr hc⟩
    obtain ⟨p, hp, hmax⟩ :=
      Set.exists_max_image (OMA.S_mo_401230.solutions n) (fun p => height (p.1 / p.2)) hfinite hne
    obtain ⟨p', hp', hlt⟩ := tangent_step hn hforms hp
    exact (not_lt_of_ge (hmax p' hp')) hlt
  · rintro ⟨a, ha, rfl | rfl⟩
    · exact ⟨⟨(a, 0), by simp [OMA.S_mo_401230.solutions]⟩, finite_cube a ha⟩
    · exact ⟨⟨(a, a), by change a ^ 3 + a ^ 3 = 2 * a ^ 3; ring⟩, finite_twice_cube a ha⟩
