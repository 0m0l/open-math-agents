import OMAReductions.R_mo_214595_R2
import Mathlib

-- Credit: @gbkr
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-214595.R3.lean
-- The table there supplies candidate prime factors. For this exponential test
-- the cycle must also control half the argument modulo the order of three.

namespace OMA.R_mo_214595_R2_H2_R1

lemma square_run (M r : ℕ) :
    ((fun z : ℕ => z ^ 2 % M)^[r]) (10 % M) = 10 ^ 2 ^ r % M := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ 2 r, pow_mul]
    exact (Nat.mod_modEq _ _).pow 2

lemma at_residue (M s L b r : ℕ)
    (start : ((fun z : ℕ => z ^ 2 % M)^[s]) (10 % M) = b)
    (cycle : ((fun z : ℕ => z ^ 2 % M)^[L]) b = b)
    (large : s ≤ r) (same : r % L = s % L) : 10 ^ 2 ^ r % M = b := by
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' large).mp (show s ≡ r [MOD L] from same.symm)
  rw [← square_run, show r = L * j + s by omega, Function.iterate_add_apply, start,
    Function.iterate_mul]
  exact Function.iterate_fixed cycle j

lemma obstruct (p t s L b r : ℕ)
    (start : ((fun z : ℕ => z ^ 2 % (p * (2 * t)))^[s]) (10 % (p * (2 * t))) = b)
    (cycle : ((fun z : ℕ => z ^ 2 % (p * (2 * t)))^[L]) b = b)
    (per : 3 ^ t ≡ 1 [MOD p])
    (hit : p ∣ (b + 1) * (b + 3) * (b + 7) * (b + 9))
    (miss : ¬ p ∣ 3888 * 3 ^ (b / 2 % t) + 11 * b ^ 3 + 277 * b ^ 2 + 2261 * b + 5883)
    (large : s ≤ r) (same : r % L = s % L) :
    let x : ℕ := 10 ^ 2 ^ r
    ¬ (x + 1) * (x + 3) * (x + 7) * (x + 9) ∣
      3888 * 3 ^ (x / 2) + 11 * x ^ 3 + 277 * x ^ 2 + 2261 * x + 5883 := by
  intro x hd
  have h : x ≡ b [MOD p * (2 * t)] := by
    have e : x % (p * (2 * t)) = b := at_residue _ _ _ _ _ start cycle large same
    rw [← e]; exact (Nat.mod_modEq _ _).symm
  have hx : x ≡ b [MOD p] := h.of_dvd (dvd_mul_right ..)
  have he : x / 2 % t = b / 2 % t := by
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self]
    exact congrArg (· / 2) (show x % (2 * t) = b % (2 * t) from h.of_dvd (dvd_mul_left ..))
  have ha : 3 ^ (x / 2) ≡ 3 ^ (b / 2 % t) [MOD p] := by
    rw [← he]
    conv => lhs; rw [← Nat.mod_add_div (x / 2) t, pow_add, pow_mul]
    simpa using (per.pow (x / 2 / t)).mul_left (3 ^ (x / 2 % t))
  have denom := (((hx.add_right 1).mul (hx.add_right 3)).mul (hx.add_right 7)).mul (hx.add_right 9)
  have num := ((((ha.mul_left 3888).add ((hx.pow 3).mul_left 11)).add
    ((hx.pow 2).mul_left 277)).add (hx.mul_left 2261)).add_right 5883
  exact miss ((num.dvd_iff (dvd_refl p)).mp (((denom.dvd_iff (dvd_refl p)).mpr hit).trans hd))

/- For exponents at least 512, the exponential divisibility test excludes
22 classes. Of the 2520 residues congruent to 3 modulo 6 in a period of
15120, only 430 escape these exclusions (counted separately). -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma sieve (r : ℕ) (large : 512 ≤ r)
    (hd : let x : ℕ := 10 ^ 2 ^ r
          (x + 1) * (x + 3) * (x + 7) * (x + 9) ∣
            3888 * 3 ^ (x / 2) + 11 * x ^ 3 + 277 * x ^ 2 + 2261 * x + 5883) :
    r % 8 ≠ 1 ∧
    r % 10 ≠ 5 ∧
    r % 42 ≠ 39 ∧
    r % 36 ≠ 3 ∧
    r % 36 ≠ 33 ∧
    r % 180 ≠ 129 ∧
    r % 54 ≠ 21 ∧
    r % 54 ≠ 3 ∧
    r % 168 ≠ 117 ∧
    r % 84 ≠ 63 ∧
    r % 420 ≠ 171 ∧
    r % 420 ≠ 381 ∧
    r % 540 ≠ 189 ∧
    r % 540 ≠ 459 ∧
    r % 420 ≠ 321 ∧
    r % 420 ≠ 327 ∧
    r % 180 ≠ 159 ∧
    r % 378 ≠ 141 ∧
    r % 420 ≠ 129 ∧
    r % 420 ≠ 297 ∧
    r % 504 ≠ 405 ∧
    r % 540 ≠ 369 := by
  exact ⟨fun h => obstruct 103 102 17 8 16168 r (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) h hd,
    fun h => obstruct 23 22 25 10 936 r (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) h hd,
    fun h => obstruct 197 196 39 42 43136 r (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) h hd,
    fun h => obstruct 149 148 39 36 16232 r (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) h hd,
    fun h => obstruct 6571 6570 33 36 73417780 r (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) h hd,
    fun h => obstruct 17669 17668 129 180 384813144 r (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) h hd,
    fun h => obstruct 163 162 21 54 25588 r (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) h hd,
    fun h => obstruct 1297 1296 57 54 2514880 r (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) h hd,
    fun h => obstruct 5717 5716 117 168 57564464 r (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) h hd,
    fun h => obstruct 76441 76440 63 84 7103585680 r (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) h hd,
    fun h => obstruct 36457 36456 171 420 43784848 r (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) h hd,
    fun h => obstruct 36457 36456 381 420 2187456448 r (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) h hd,
    fun h => obstruct 4337 4336 189 540 23970592 r (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) h hd,
    fun h => obstruct 4337 4336 459 540 32575200 r (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) h hd,
    fun h => obstruct 4261 4260 321 420 26516200 r (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) h hd,
    fun h => obstruct 799801 799800 327 420 20000623600 r (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) h hd,
    fun h => obstruct 1087 1086 159 180 40216 r (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) h hd,
    fun h => obstruct 245593 245592 141 378 26098431328 r (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) h hd,
    fun h => obstruct 10973 10972 129 420 1174104 r (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) h hd,
    fun h => obstruct 22153 22152 297 420 496603792 r (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) h hd,
    fun h => obstruct 781999 781998 405 504 96020875204 r (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) h hd,
    fun h => obstruct 38953 38952 369 540 3006353584 r (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) h hd⟩


lemma unpack (x : ℕ) (hx : x % 6 = 4) (A : ℤ)
    (hd : ((x : ℤ) + 1) * (x + 3) * (x + 7) * (x + 9) ∣
        3888 * A + 11 * (x : ℤ) ^ 3 + 277 * (x : ℤ) ^ 2 + 2261 * (x : ℤ) + 5883) :
    ((x : ℤ) + 1 ∣ A + 1) ∧ ((x : ℤ) + 3 ∣ 3 * A + 1) ∧
    ((x : ℤ) + 7 ∣ 27 * A - 1) ∧ ((x : ℤ) + 9 ∣ 81 * A - 1) := by
  obtain ⟨u, hu⟩ := hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · have cop : Nat.Coprime (x + 1) 6 := by
      rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, Nat.add_mod, hx]
      decide
    have h : IsCoprime ((x : ℤ) + 1) 3888 := by
      have h6 : IsCoprime ((x : ℤ) + 1) 6 := by simpa using cop.isCoprime
      exact (h6.pow_right (n := 5)).of_isCoprime_of_dvd_right (by norm_num)
    apply h.dvd_of_dvd_mul_left
    refine ⟨((x : ℤ) + 3) * ((x : ℤ) + 7) * ((x : ℤ) + 9) * u -
      (11 * (x : ℤ) ^ 2 + 266 * x + 1995), ?_⟩
    linear_combination hu
  · have cop : Nat.Coprime (x + 3) 6 := by
      rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, Nat.add_mod, hx]
      decide
    have h : IsCoprime ((x : ℤ) + 3) 1296 := by
      have h6 : IsCoprime ((x : ℤ) + 3) 6 := by simpa using cop.isCoprime
      exact (h6.pow_right (n := 5)).of_isCoprime_of_dvd_right (by norm_num)
    apply h.dvd_of_dvd_mul_left
    refine ⟨((x : ℤ) + 1) * ((x : ℤ) + 7) * ((x : ℤ) + 9) * u -
      (11 * (x : ℤ) ^ 2 + 244 * x + 1529), ?_⟩
    linear_combination hu
  · have cop : Nat.Coprime (x + 7) 6 := by
      rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, Nat.add_mod, hx]
      decide
    have h : IsCoprime ((x : ℤ) + 7) 144 := by
      have h6 : IsCoprime ((x : ℤ) + 7) 6 := by simpa using cop.isCoprime
      exact (h6.pow_right (n := 5)).of_isCoprime_of_dvd_right (by norm_num)
    apply h.dvd_of_dvd_mul_left
    refine ⟨((x : ℤ) + 1) * ((x : ℤ) + 3) * ((x : ℤ) + 9) * u -
      (11 * (x : ℤ) ^ 2 + 200 * x + 861), ?_⟩
    linear_combination hu
  · have cop : Nat.Coprime (x + 9) 6 := by
      rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, Nat.add_mod, hx]
      decide
    have h : IsCoprime ((x : ℤ) + 9) 48 := by
      have h6 : IsCoprime ((x : ℤ) + 9) 6 := by simpa using cop.isCoprime
      exact (h6.pow_right (n := 5)).of_isCoprime_of_dvd_right (by norm_num)
    apply h.dvd_of_dvd_mul_left
    refine ⟨((x : ℤ) + 1) * ((x : ℤ) + 3) * ((x : ℤ) + 7) * u -
      (11 * (x : ℤ) ^ 2 + 178 * x + 659), ?_⟩
    linear_combination hu

/-- The remaining simultaneous-prime case. -/
def H1 : Prop := Set.Finite {r : ℕ | r % 6 = 3 ∧
    (r % 8 ≠ 1 ∧
    r % 10 ≠ 5 ∧
    r % 42 ≠ 39 ∧
    r % 36 ≠ 3 ∧
    r % 36 ≠ 33 ∧
    r % 180 ≠ 129 ∧
    r % 54 ≠ 21 ∧
    r % 54 ≠ 3 ∧
    r % 168 ≠ 117 ∧
    r % 84 ≠ 63 ∧
    r % 420 ≠ 171 ∧
    r % 420 ≠ 381 ∧
    r % 540 ≠ 189 ∧
    r % 540 ≠ 459 ∧
    r % 420 ≠ 321 ∧
    r % 420 ≠ 327 ∧
    r % 180 ≠ 159 ∧
    r % 378 ≠ 141 ∧
    r % 420 ≠ 129 ∧
    r % 420 ≠ 297 ∧
    r % 504 ≠ 405 ∧
    r % 540 ≠ 369) ∧
    ∀ k ∈ ({1, 3, 7, 9} : Finset ℕ), (10 ^ 2 ^ r + k).Prime}

/-- The remaining case with a composite shift passing the Euler tests. -/
def H2 : Prop := Set.Finite {r : ℕ | r % 6 = 3 ∧
    (r % 8 ≠ 1 ∧
    r % 10 ≠ 5 ∧
    r % 42 ≠ 39 ∧
    r % 36 ≠ 3 ∧
    r % 36 ≠ 33 ∧
    r % 180 ≠ 129 ∧
    r % 54 ≠ 21 ∧
    r % 54 ≠ 3 ∧
    r % 168 ≠ 117 ∧
    r % 84 ≠ 63 ∧
    r % 420 ≠ 171 ∧
    r % 420 ≠ 381 ∧
    r % 540 ≠ 189 ∧
    r % 540 ≠ 459 ∧
    r % 420 ≠ 321 ∧
    r % 420 ≠ 327 ∧
    r % 180 ≠ 159 ∧
    r % 378 ≠ 141 ∧
    r % 420 ≠ 129 ∧
    r % 420 ≠ 297 ∧
    r % 504 ≠ 405 ∧
    r % 540 ≠ 369) ∧
    let x : ℕ := 10 ^ 2 ^ r
    let A := (3 : ℤ) ^ (x / 2)
    (∃ k ∈ ({1, 3, 7, 9} : Finset ℕ), ¬ (x + k).Prime) ∧
    ((x : ℤ) + 1 ∣ A + 1) ∧ ((x : ℤ) + 3 ∣ 3 * A + 1) ∧
    ((x : ℤ) + 7 ∣ 27 * A - 1) ∧ ((x : ℤ) + 9 ∣ 81 * A - 1)}

lemma residue (r : ℕ) : 10 ^ 2 ^ r % 6 = 4 := by
  induction r with
  | zero => decide
  | succ r ih => rw [pow_succ 2 r, pow_mul, Nat.pow_mod, ih]

theorem main : H1 → H2 → OMA.R_mo_214595_R2.H2 := by
  intro primes composites
  apply ((Set.finite_lt_nat 512).union (primes.union composites)).subset
  rintro r ⟨h6, hd⟩
  by_cases small : r < 512
  · exact Or.inl small
  right
  have passed := sieve r (le_of_not_gt small) (by
    dsimp only at hd ⊢
    exact_mod_cast hd)
  by_cases hp : ∀ k ∈ ({1, 3, 7, 9} : Finset ℕ), (10 ^ 2 ^ r + k).Prime
  · exact Or.inl ⟨h6, passed, hp⟩
  push Not at hp
  exact Or.inr ⟨h6, passed, hp, unpack _ (residue r) _ hd⟩

end OMA.R_mo_214595_R2_H2_R1
