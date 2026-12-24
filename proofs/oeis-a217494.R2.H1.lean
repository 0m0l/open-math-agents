import OMAReductions.R_oeis_a217494_R2
import Mathlib

private theorem iterate_sq_sub_two {R : Type*} [CommRing R] {a b : R} (hab : a * b = 1)
    (n : ℕ) : (fun x : R => x ^ 2 - 2)^[n] (a + b) = a ^ (2 ^ n) + b ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : a ^ (2 ^ n) * b ^ (2 ^ n) = 1 := by
      rw [← mul_pow, hab, one_pow]
    simp only [Function.iterate_succ_apply', ih, pow_succ (2 : ℕ) n, pow_mul]
    linear_combination 2 * h

/-- Lucas–Lehmer necessity for the seed $2/3$, as recorded by Bas Jansen in
*Mersenne primes and class field theory* (2005), pp. 1855–1857. -/
theorem OMA.solution : OMA.R_oeis_a217494_R2.H1 := by
  intro p hp h7 hM
  let q := mersenne p
  let : Fact q.Prime := ⟨hM⟩
  have hp3 : 3 ≤ p := by omega
  have hpOdd := hp.odd_of_ne_two (by omega)
  have hq8 : q % 8 = 7 := mersenne_mod_eight hp3
  have hqOdd : q % 2 = 1 := by omega
  have hqSplit : 2 * (q / 2) + 1 = q := by omega
  have hqSucc : q + 1 = 2 ^ p := succ_mersenne p
  have hLegNegTwo : legendreSym q (-2) = -1 := by
    rw [legendreSym.at_neg_two (show q ≠ 2 by omega), ZMod.χ₈'_nat_eq_if_mod_eight, hq8, hqOdd]
    decide
  have hLegThree : legendreSym q 3 = -1 := legendreSym_mersenne_three hp3 hpOdd
  have hPowNegTwo : (-2 : ZMod q) ^ (q / 2) = -1 := by
    simpa [hLegNegTwo] using (legendreSym.eq_pow q (-2)).symm
  have hPowThree : (3 : ZMod q) ^ (q / 2) = -1 := by
    simpa [hLegThree] using (legendreSym.eq_pow q 3).symm

  -- Frobenius negates the adjoined square root of −2.
  let A := QuadraticAlgebra (ZMod q) (-2) 0
  let ι : ZMod q →+* A := algebraMap (ZMod q) A
  have hι : Function.Injective ι := QuadraticAlgebra.algebraMap_injective
  let : CharP A q := charP_of_injective_ringHom hι q
  let s : A := QuadraticAlgebra.omega
  have hsSq : s ^ 2 = -2 := by
    rw [pow_two]
    simpa [s, A, map_ofNat] using
      (QuadraticAlgebra.omega_mul_omega_eq_algebraMap (R := ZMod q) (a := -2) (b := 0))
  have hsPow : s ^ q = -s := by
    have h : (-2 : A) ^ (q / 2) = -1 := by
      simpa only [map_pow, map_neg, map_ofNat, map_one] using congrArg ι hPowNegTwo
    calc
      s ^ q = s ^ (2 * (q / 2) + 1) := congrArg (s ^ ·) hqSplit.symm
      _ = (s ^ 2) ^ (q / 2) * s := by rw [pow_succ, pow_mul]
      _ = -s := by rw [hsSq, h, neg_one_mul]
  let a : A := 1 + s
  let b : A := 1 - s
  have haPow : a ^ q = b := by
    dsimp [a, b]
    rw [add_pow_char, one_pow, hsPow, sub_eq_add_neg]
  have hab : a * b = 3 := by
    calc
      a * b = 1 - s ^ 2 := by dsimp [a, b]; ring
      _ = 3 := by rw [hsSq]; ring
  have haNorm : a ^ (q + 1) = 3 := by rw [pow_succ, haPow, mul_comm, hab]

  have hThreeNe : (3 : ZMod q) ≠ 0 := by
    intro h
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega : 3 < q)
      ((ZMod.natCast_eq_zero_iff 3 q).mp h)
  have hq3 : q % 3 = 1 := mersenne_mod_three hpOdd hp3
  have hDvd : 3 ∣ 2 ^ p + 1 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have hTwoPow : ((2 ^ p : ℕ) : ZMod q) = 1 := by
    rw [← hqSucc, Nat.cast_add, ZMod.natCast_self, Nat.cast_one, zero_add]
  let seed : ZMod q := ((2 ^ p + 1) / 3 : ℕ)
  have hSeed : seed = 2 * (3 : ZMod q)⁻¹ := by
    change (↑((2 ^ p + 1) / 3 : ℕ) : ZMod q) = _
    rw [Nat.cast_div hDvd hThreeNe, Nat.cast_add, hTwoPow, Nat.cast_one, div_eq_mul_inv]
    norm_num
  -- The normalized conjugate squares have product one and sum 2/3.
  let c : A := -(ι ((3 : ZMod q)⁻¹))
  have hc : c * 3 = -1 := by
    have h := congrArg ι (inv_mul_cancel₀ hThreeNe)
    simp only [map_mul, map_ofNat, map_one] at h
    dsimp [c]
    rw [neg_mul, h]
  let u := c * a ^ 2
  let v := c * b ^ 2
  have huv : u * v = 1 := by
    calc
      u * v = (c * (a * b)) ^ 2 := by dsimp [u, v]; ring
      _ = 1 := by rw [hab, hc]; ring
  have habSq : a ^ 2 + b ^ 2 = -2 := by
    dsimp [a, b]
    linear_combination 2 * hsSq
  have hSum : u + v = ι seed := by
    calc
      u + v = c * (a ^ 2 + b ^ 2) := by dsimp [u, v]; ring
      _ = ι seed := by
        rw [habSq, hSeed, map_mul, map_ofNat]
        dsimp [c]
        ring
  -- The conjugate powers are square roots of 3, so Frobenius sends one to its negative.
  let n : ℕ := 2 ^ (p - 2)
  have hn : q + 1 = 2 * (2 * n) := by
    calc
      q + 1 = 2 ^ ((p - 2) + 2) := by rw [hqSucc, Nat.sub_add_cancel (by omega : 2 ≤ p)]
      _ = 2 * (2 * n) := by dsimp [n]; rw [pow_add]; ring
  have haDouble : (a ^ (2 * n)) ^ 2 = 3 := by
    rw [← pow_mul, Nat.mul_comm (2 * n) 2, ← hn, haNorm]
  have hbPow : b ^ (2 * n) = -(a ^ (2 * n)) := calc
    b ^ (2 * n) = (a ^ (2 * n)) ^ q := by
      rw [← haPow, ← pow_mul, ← pow_mul, Nat.mul_comm q]
    _ = (a ^ (2 * n)) ^ (2 * (q / 2) + 1) := congrArg ((a ^ (2 * n)) ^ ·) hqSplit.symm
    _ = (3 : A) ^ (q / 2) * a ^ (2 * n) := by rw [pow_succ, pow_mul, haDouble]
    _ = -(a ^ (2 * n)) := by
      have h : (3 : A) ^ (q / 2) = -1 := by
        simpa only [map_pow, map_neg, map_ofNat, map_one] using congrArg ι hPowThree
      rw [h, neg_one_mul]

  let f : ZMod q → ZMod q := fun x => x ^ 2 - 2
  let g : A → A := fun x => x ^ 2 - 2
  have hMap : Function.Semiconj ι f g := by
    intro x
    dsimp [f, g]
    rw [map_sub, map_pow, map_ofNat]
  change f^[p - 2] seed = 0
  apply hι
  rw [map_zero, hMap.iterate_right (p - 2) seed, ← hSum, iterate_sq_sub_two huv]
  change (c * a ^ 2) ^ n + (c * b ^ 2) ^ n = 0
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← mul_add, hbPow, add_neg_cancel, mul_zero]
