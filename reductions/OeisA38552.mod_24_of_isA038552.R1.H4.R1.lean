import OMAReductions.R_OeisA38552_mod_24_of_isA038552_R1

/-!
# Reduction of `OeisA38552.mod_24_of_isA038552.R1.H4`

Analyzes the primitive-at-3 norm equation `x ^ 2 + k * y ^ 2 = 4 * 3 ^ n`
with `Squarefree k`, `k % 8 = 3`, and `¬ (3 : Int) ∣ y`:
1. Classifies `n = 0` (`k = 3`) and `n = 1` (`k = 3 ∨ k = 11`) completely.
2. Proves `¬ 3 ∣ k` for all `n ≥ 2` via 3-adic valuation and `Squarefree k`.
3. For even `n = 2 * h` (`h ≥ 1`), factors `(2 * 3^h - x)(2 * 3^h + x) = k * y^2`
   and performs 2-adic parity descent:
   - If `x, y` are even, proves `y / 2` must also be even, yielding coprime `u, v`
     with `u + v = 3 ^ h` and `u * v = k * d ^ 2`.
   - If `x, y` are odd, yields coprime odd `u, v` with `u + v = 4 * 3 ^ h`
     and `u * v = k * d ^ 2`.
4. For odd `n = 2 * h + 1` (`h ≥ 1`), proves that for every divisor `r > 1` of `k`,
   `3` is a quadratic residue modulo `r` (`∃ a b : Int, b.natAbs.Coprime r ∧ (r : Int) ∣ a ^ 2 - 3 * b ^ 2`).
-/

namespace OMA.R_OeisA38552_mod_24_of_isA038552_R1_H4_R1

open OeisA38552

private theorem int_pow_two (a : Int) : a ^ 2 = a * a := by
  rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]

private theorem sq_nonneg_int (a : Int) : 0 ≤ a ^ 2 := by
  rw [int_pow_two, ← Int.natAbs_mul_self]
  exact Int.natCast_nonneg _


private theorem pow3_odd (h : Nat) : ((3 : Int) ^ h) % 2 = 1 := by
  induction h with
  | zero => decide
  | succ h ih => rw [Int.pow_succ, Int.mul_emod, ih]; decide

private theorem pow3_pos (h : Nat) : 0 < (3 : Int) ^ h := by
  induction h with
  | zero => decide
  | succ h ih => rw [Int.pow_succ]; exact Int.mul_pos ih (by decide)

private theorem not_three_dvd_k {n k : Nat} {x y : Int}
    (hsq : Squarefree k) (hn : 2 ≤ n) (hy : ¬ (3 : Int) ∣ y)
    (hnorm : x ^ 2 + (k : Int) * y ^ 2 = 4 * (3 : Int) ^ n) : ¬ 3 ∣ k := by
  intro h3k
  rcases h3k with ⟨k', hk'⟩
  have hpow9 : (9 : Int) ∣ 4 * (3 : Int) ^ n := by
    have hge : n = (n - 2) + 2 := by omega
    rw [hge, Int.pow_add]
    refine ⟨4 * (3 : Int) ^ (n - 2), ?_⟩
    have h32 : (3 : Int) ^ 2 = 9 := by decide
    rw [h32]
    omega
  have h3x2 : (3 : Int) ∣ x ^ 2 := by
    rcases hpow9 with ⟨q, hq⟩
    refine ⟨3 * q - (k' : Int) * y ^ 2, ?_⟩
    have hkZ : (k : Int) = 3 * (k' : Int) := by omega
    rw [hkZ, hq, Int.mul_assoc] at hnorm
    rw [Int.mul_sub]
    omega
  have h3x : (3 : Int) ∣ x := by
    have hxm : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases hxm with h0 | h1 | h2
    · exact Int.dvd_of_emod_eq_zero h0
    · exfalso
      have hsq1 : (x ^ 2) % 3 = 1 := by
        rw [int_pow_two, Int.mul_emod, h1]; decide
      have hsq0 : (x ^ 2) % 3 = 0 := Int.emod_eq_zero_of_dvd h3x2
      omega
    · exfalso
      have hsq1 : (x ^ 2) % 3 = 1 := by
        rw [int_pow_two, Int.mul_emod, h2]; decide
      have hsq0 : (x ^ 2) % 3 = 0 := Int.emod_eq_zero_of_dvd h3x2
      omega
  rcases h3x with ⟨x', hx'⟩
  have h9x2 : (9 : Int) ∣ x ^ 2 := by
    refine ⟨x' ^ 2, ?_⟩
    rw [hx', int_pow_two, int_pow_two]
    have : (3 * x') * (3 * x') = 9 * (x' * x') := by
      rw [Int.mul_assoc, Int.mul_left_comm x' 3 x', ← Int.mul_assoc]
      rfl
    exact this
  have h9ky2 : (9 : Int) ∣ (k : Int) * y ^ 2 := by
    rcases hpow9 with ⟨q, hq⟩
    rcases h9x2 with ⟨r, hr⟩
    refine ⟨q - r, ?_⟩
    omega
  have h3k'y2 : (3 : Int) ∣ (k' : Int) * y ^ 2 := by
    rcases h9ky2 with ⟨q, hq⟩
    have hkZ : (k : Int) = 3 * (k' : Int) := by omega
    rw [hkZ, Int.mul_assoc] at hq
    refine ⟨q, ?_⟩
    omega
  have h3k' : (3 : Int) ∣ (k' : Int) := by
    have hkm : (k' : Int) % 3 = 0 ∨ (k' : Int) % 3 = 1 ∨ (k' : Int) % 3 = 2 := by omega
    have hym : y % 3 = 1 ∨ y % 3 = 2 := by
      have : y % 3 ≠ 0 := fun h0 => hy (Int.dvd_of_emod_eq_zero h0)
      omega
    have hy2m : (y ^ 2) % 3 = 1 := by
      rcases hym with h1 | h2
      · rw [int_pow_two, Int.mul_emod, h1]; decide
      · rw [int_pow_two, Int.mul_emod, h2]; decide
    have hprod0 : ((k' : Int) * y ^ 2) % 3 = 0 := Int.emod_eq_zero_of_dvd h3k'y2
    rw [Int.mul_emod, hy2m] at hprod0
    rcases hkm with h0 | h1 | h2
    · exact Int.dvd_of_emod_eq_zero h0
    · rw [h1] at hprod0; simp at hprod0
    · rw [h2] at hprod0; simp at hprod0
  have h3k'N : 3 ∣ k' := by
    rcases h3k' with ⟨m, hm⟩
    refine ⟨m.toNat, ?_⟩
    omega
  have h9k : 3 * 3 ∣ k := by
    rcases h3k'N with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    omega
  have hu : 3 = 1 := Nat.isUnit_iff.mp (hsq 3 h9k)
  omega

private theorem n0_eq_3 {k : Nat} {x y : Int} (hk8 : k % 8 = 3) (hy : ¬ (3 : Int) ∣ y)
    (hnorm : x ^ 2 + (k : Int) * y ^ 2 = 4 * (3 : Int) ^ 0) : k = 3 := by
  have hy0 : y ≠ 0 := fun h => hy (h ▸ Int.dvd_zero 3)
  have hy2 : 1 ≤ y ^ 2 := by
    rw [int_pow_two]
    have h1 : 1 ≤ y.natAbs := by omega
    have h2 : y * y = (y.natAbs * y.natAbs : Nat) := by
      rw [← Int.natAbs_mul_self]
    have h3 : 1 ≤ y.natAbs * y.natAbs := Nat.mul_le_mul h1 h1
    omega
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg_int x
  have hky : (k : Int) ≤ (k : Int) * y ^ 2 := by
    have hk0 : (0 : Int) ≤ (k : Int) := by omega
    have := Int.mul_le_mul_of_nonneg_left hy2 hk0
    simpa using this
  have h4 : 4 * (3 : Int) ^ 0 = 4 := by decide
  rw [h4] at hnorm
  omega

private theorem n1_eq_3_or_11 {k : Nat} {x y : Int} (hk8 : k % 8 = 3) (hy : ¬ (3 : Int) ∣ y)
    (hnorm : x ^ 2 + (k : Int) * y ^ 2 = 4 * (3 : Int) ^ 1) : k = 3 ∨ k = 11 := by
  have hy0 : y ≠ 0 := fun h => hy (h ▸ Int.dvd_zero 3)
  have hy2 : 1 ≤ y ^ 2 := by
    rw [int_pow_two]
    have h1 : 1 ≤ y.natAbs := by omega
    have h2 : y * y = (y.natAbs * y.natAbs : Nat) := by
      rw [← Int.natAbs_mul_self]
    have h3 : 1 ≤ y.natAbs * y.natAbs := Nat.mul_le_mul h1 h1
    omega
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg_int x
  have hky : (k : Int) ≤ (k : Int) * y ^ 2 := by
    have hk0 : (0 : Int) ≤ (k : Int) := by omega
    have := Int.mul_le_mul_of_nonneg_left hy2 hk0
    simpa using this
  have h12 : 4 * (3 : Int) ^ 1 = 12 := by decide
  rw [h12] at hnorm
  omega

private theorem coprime_of_sum_pow3 {u v h : Nat} (hsum : u + v = 3 ^ h)
    (hnd3 : ¬ 3 ∣ u * v) : u.Coprime v := by
  unfold Nat.Coprime
  let g := Nat.gcd u v
  have hgu : g ∣ u := Nat.gcd_dvd_left u v
  have hgv : g ∣ v := Nat.gcd_dvd_right u v
  have hgsum : g ∣ 3 ^ h := hsum ▸ Nat.dvd_add hgu hgv
  have hcop3 : g.Coprime 3 := by
    by_cases h3g : 3 ∣ g
    · exfalso
      have h3u : 3 ∣ u := Nat.dvd_trans h3g hgu
      exact hnd3 (Nat.dvd_mul_right_of_dvd h3u v)
    · have hg3 : g % 3 = 1 ∨ g % 3 = 2 := by omega
      unfold Nat.Coprime
      rw [Nat.gcd_comm]
      have : Nat.gcd 3 g = Nat.gcd (g % 3) 3 := by
        rw [Nat.gcd_rec]
      rw [this]
      rcases hg3 with hm | hm <;> simp [hm]
  have hcop_pow : g.Coprime (3 ^ h) := Nat.Coprime.pow_right h hcop3
  exact Nat.eq_one_of_dvd_one (hcop_pow.dvd_of_dvd_mul_left (by
    rcases hgsum with ⟨q, hq⟩
    exact ⟨q, by omega⟩))

private theorem coprime_of_sum_four_pow3 {u v h : Nat} (hu : u % 2 = 1)
    (hsum : u + v = 4 * 3 ^ h) (hnd3 : ¬ 3 ∣ u * v) : u.Coprime v := by
  unfold Nat.Coprime
  let g := Nat.gcd u v
  have hgu : g ∣ u := Nat.gcd_dvd_left u v
  have hgv : g ∣ v := Nat.gcd_dvd_right u v
  have hgsum : g ∣ 4 * 3 ^ h := hsum ▸ Nat.dvd_add hgu hgv
  have hcop2 : g.Coprime 2 := by
    have h2g : g % 2 = 1 := by
      rcases hgu with ⟨q, hq⟩
      have h1 : (g * q) % 2 = 1 := hq ▸ hu
      rw [Nat.mul_mod] at h1
      by_cases hg0 : g % 2 = 0
      · simp [hg0] at h1
      · omega
    unfold Nat.Coprime
    rw [Nat.gcd_comm, Nat.gcd_rec, h2g]
    rfl
  have hcop4 : g.Coprime 4 := by
    have : (4 : Nat) = 2 * 2 := rfl
    rw [this]
    exact Nat.Coprime.mul_right hcop2 hcop2
  have hcop3 : g.Coprime 3 := by
    by_cases h3g : 3 ∣ g
    · exfalso
      have h3u : 3 ∣ u := Nat.dvd_trans h3g hgu
      exact hnd3 (Nat.dvd_mul_right_of_dvd h3u v)
    · have hg3 : g % 3 = 1 ∨ g % 3 = 2 := by omega
      unfold Nat.Coprime
      rw [Nat.gcd_comm]
      have : Nat.gcd 3 g = Nat.gcd (g % 3) 3 := by
        rw [Nat.gcd_rec]
      rw [this]
      rcases hg3 with hm | hm <;> simp [hm]
  have hcop_pow : g.Coprime (4 * 3 ^ h) :=
    Nat.Coprime.mul_right hcop4 (Nat.Coprime.pow_right h hcop3)
  exact Nat.eq_one_of_dvd_one (hcop_pow.dvd_of_dvd_mul_left (by
    rcases hgsum with ⟨q, hq⟩
    exact ⟨q, by omega⟩))

private theorem not_three_dvd_mul {a b : Nat} (ha : ¬ 3 ∣ a) (hb : ¬ 3 ∣ b) : ¬ 3 ∣ a * b := by
  intro h
  have ham : a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hbm : b % 3 = 1 ∨ b % 3 = 2 := by omega
  have h0 : (a * b) % 3 = 0 := Nat.mod_eq_zero_of_dvd h
  rw [Nat.mul_mod] at h0
  rcases ham with ha1 | ha1 <;> rcases hbm with hb1 | hb1 <;> simp [ha1, hb1] at h0

private theorem pow3_sq_mod8 (h : Nat) : ((3 : Int) ^ h) ^ 2 % 8 = 1 := by
  have hodd : ((3 : Int) ^ h) % 2 = 1 := by
    induction h with
    | zero => decide
    | succ h ih =>
      rw [Int.pow_succ, Int.mul_emod, ih]; decide
  have hm : ((3 : Int) ^ h) % 8 = 1 ∨ ((3 : Int) ^ h) % 8 = 3 ∨
      ((3 : Int) ^ h) % 8 = 5 ∨ ((3 : Int) ^ h) % 8 = 7 := by omega
  rw [int_pow_two, Int.mul_emod]
  rcases hm with hm | hm | hm | hm <;> simp [hm]

private theorem even_factorization {h k : Nat} {x y : Int}
    (hk8 : k % 8 = 3) (hnd3k : ¬ 3 ∣ k) (hy : ¬ (3 : Int) ∣ y)
    (hnorm : x ^ 2 + (k : Int) * y ^ 2 = 4 * (3 : Int) ^ (2 * h)) :
    (∃ u v d : Nat, u.Coprime v ∧ u + v = 3 ^ h ∧ u * v = k * d ^ 2) ∨
    (∃ u v d : Nat, u % 2 = 1 ∧ v % 2 = 1 ∧ u.Coprime v ∧ u + v = 4 * 3 ^ h ∧ u * v = k * d ^ 2) := by
  have hpow2 : (3 : Int) ^ (2 * h) = ((3 : Int) ^ h) ^ 2 := by
    rw [Nat.mul_comm, Int.pow_mul]
  have hy0 : y ≠ 0 := fun h0 => hy (h0 ▸ Int.dvd_zero 3)
  have hky_pos : 0 < (k : Int) * y ^ 2 := by
    have hkpos : (0 : Int) < (k : Int) := by omega
    have hy2pos : 0 < y ^ 2 := by
      rw [int_pow_two]
      have h1 : 1 ≤ y.natAbs := by omega
      have h2 : y * y = (y.natAbs * y.natAbs : Nat) := by rw [← Int.natAbs_mul_self]
      have h3 : 1 ≤ y.natAbs * y.natAbs := Nat.mul_le_mul h1 h1
      omega
    exact Int.mul_pos hkpos hy2pos
  have hnd3yN : ¬ 3 ∣ y.natAbs := by
    intro h3
    rcases h3 with ⟨q, hq⟩
    have : (3 : Int) ∣ y := by
      have hmod : y % 3 = 0 := by omega
      exact Int.dvd_of_emod_eq_zero hmod
    exact hy this
  by_cases hyeven : y % 2 = 0
  · left
    -- Both x and y are even; write y = 2 * y', x = 2 * x'
    have hxeven : x % 2 = 0 := by
      have hmod4 : (x ^ 2 + (k : Int) * y ^ 2) % 2 = 0 := by
        rw [hnorm]; omega
      rw [Int.add_emod, Int.mul_emod, int_pow_two y, Int.mul_emod y y, hyeven] at hmod4
      have : x % 2 = 0 ∨ x % 2 = 1 := by omega
      rcases this with h0 | h1
      · exact h0
      · rw [int_pow_two, Int.mul_emod, h1] at hmod4; simp at hmod4
    let x' := x / 2
    let y' := y / 2
    have hx_eq : x = 2 * x' := by omega
    have hy_eq : y = 2 * y' := by omega
    have hnorm' : x' ^ 2 + (k : Int) * y' ^ 2 = ((3 : Int) ^ h) ^ 2 := by
      rw [hx_eq, hy_eq, hpow2] at hnorm
      have hx2 : (2 * x') ^ 2 = 4 * x' ^ 2 := by
        rw [int_pow_two, int_pow_two]
        have : (2 * x') * (2 * x') = 4 * (x' * x') := by
          rw [Int.mul_assoc, Int.mul_left_comm x' 2 x', ← Int.mul_assoc]; rfl
        exact this
      have hy2 : (2 * y') ^ 2 = 4 * y' ^ 2 := by
        rw [int_pow_two, int_pow_two]
        have : (2 * y') * (2 * y') = 4 * (y' * y') := by
          rw [Int.mul_assoc, Int.mul_left_comm y' 2 y', ← Int.mul_assoc]; rfl
        exact this
      rw [hx2, hy2, Int.mul_left_comm (k : Int) 4 (y' ^ 2)] at hnorm
      omega
    -- Mod 8 forces y' to be even and x' to be odd!
    have hy'even : y' % 2 = 0 := by
      have hmod8 : (x' ^ 2 + (k : Int) * y' ^ 2) % 8 = 1 := by
        rw [hnorm', pow3_sq_mod8]
      by_cases hy'odd : y' % 2 = 0
      · exact hy'odd
      · exfalso
        have hy'm : y' % 8 = 1 ∨ y' % 8 = 3 ∨ y' % 8 = 5 ∨ y' % 8 = 7 := by omega
        have hy'2 : (y' ^ 2) % 8 = 1 := by
          rw [int_pow_two, Int.mul_emod]
          rcases hy'm with hm | hm | hm | hm <;> simp [hm]
        have hx'm : x' % 8 = 0 ∨ x' % 8 = 1 ∨ x' % 8 = 2 ∨ x' % 8 = 3 ∨
            x' % 8 = 4 ∨ x' % 8 = 5 ∨ x' % 8 = 6 ∨ x' % 8 = 7 := by omega
        have hx'2 : (x' ^ 2) % 8 = 0 ∨ (x' ^ 2) % 8 = 1 ∨ (x' ^ 2) % 8 = 4 := by
          rw [int_pow_two, Int.mul_emod]
          rcases hx'm with hm | hm | hm | hm | hm | hm | hm | hm <;>
            simp [hm]
        have hk8Z : (k : Int) % 8 = 3 := by omega
        rw [Int.add_emod, Int.mul_emod, hk8Z, hy'2] at hmod8
        rcases hx'2 with hm | hm | hm <;> rw [hm] at hmod8 <;> simp at hmod8
    have hx'odd : x' % 2 = 1 := by
      have hmod2 : (x' ^ 2 + (k : Int) * y' ^ 2) % 2 = 1 := by
        have h8 := pow3_sq_mod8 h
        rw [hnorm']; omega
      rw [Int.add_emod, Int.mul_emod, int_pow_two y', Int.mul_emod y' y', hy'even] at hmod2
      have : x' % 2 = 0 ∨ x' % 2 = 1 := by omega
      rcases this with h0 | h1
      · rw [int_pow_two, Int.mul_emod, h0] at hmod2; simp at hmod2
      · exact h1
    let y'' := y' / 2
    have hy'_eq : y' = 2 * y'' := by omega
    let P : Int := (3 : Int) ^ h
    have hPodd : P % 2 = 1 := pow3_odd h
    have hPpos : 0 < P := pow3_pos h
    have hfact : (P - x') * (P + x') = 4 * (k : Int) * y'' ^ 2 := by
      have hsub : P ^ 2 - x' ^ 2 = (k : Int) * y' ^ 2 := by dsimp [P]; omega
      have hdiff : (P - x') * (P + x') = P ^ 2 - x' ^ 2 := by
        rw [int_pow_two, int_pow_two, Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm x' P]
        omega
      have hy'2 : y' ^ 2 = 4 * y'' ^ 2 := by
        rw [hy'_eq, int_pow_two, int_pow_two]
        have : (2 * y'') * (2 * y'') = 4 * (y'' * y'') := by
          rw [Int.mul_assoc, Int.mul_left_comm y'' 2 y'', ← Int.mul_assoc]; rfl
        exact this
      rw [hdiff, hsub, hy'2, Int.mul_left_comm, ← Int.mul_assoc]
    have hky''_pos : 0 < (k : Int) * y'' ^ 2 := by
      have hy''0 : y'' ≠ 0 := by omega
      have hy2pos : 0 < y'' ^ 2 := by
        rw [int_pow_two]
        have h1 : 1 ≤ y''.natAbs := by omega
        have h2 : y'' * y'' = (y''.natAbs * y''.natAbs : Nat) := by rw [← Int.natAbs_mul_self]
        have h3 : 1 ≤ y''.natAbs * y''.natAbs := Nat.mul_le_mul h1 h1
        omega
      exact Int.mul_pos (by omega) hy2pos
    have hboth : 0 < P - x' ∧ 0 < P + x' := by
      have hprod : 0 < (P - x') * (P + x') := by rw [hfact, Int.mul_assoc]; exact Int.mul_pos (by decide) hky''_pos
      by_cases h1 : 0 < P - x'
      · by_cases h2 : 0 < P + x'
        · exact ⟨h1, h2⟩
        · exfalso
          have : (P - x') * (P + x') ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
          omega
      · exfalso
        have : P + x' > 0 := by omega
        have : (P - x') * (P + x') ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
        omega
    let uZ := (P - x') / 2
    let vZ := (P + x') / 2
    have huZ : P - x' = 2 * uZ := by omega
    have hvZ : P + x' = 2 * vZ := by omega
    have huZ_pos : 0 < uZ := by omega
    have hvZ_pos : 0 < vZ := by omega
    let u := uZ.toNat
    let v := vZ.toNat
    let d := y''.natAbs
    have hu_cast : (u : Int) = uZ := by omega
    have hv_cast : (v : Int) = vZ := by omega
    have hsumZ : (u : Int) + (v : Int) = (3 : Int) ^ h := by omega
    have hsum : u + v = 3 ^ h := by
      have : ((u + v : Nat) : Int) = ((3 ^ h : Nat) : Int) := by
        simpa [Int.natCast_add, Int.natCast_pow] using hsumZ
      exact Int.ofNat.inj this
    have hprodZ : (u : Int) * (v : Int) = (k : Int) * (d : Int) ^ 2 := by
      have h4uv : 4 * (uZ * vZ) = 4 * ((k : Int) * y'' ^ 2) := by
        have : (2 * uZ) * (2 * vZ) = 4 * (uZ * vZ) := by
          rw [Int.mul_assoc, Int.mul_left_comm uZ 2 vZ, ← Int.mul_assoc]; rfl
        rw [← this, ← huZ, ← hvZ, hfact, Int.mul_assoc]
      have huv : uZ * vZ = (k : Int) * y'' ^ 2 := by omega
      have hd2 : (d : Int) ^ 2 = y'' ^ 2 := by
        rw [int_pow_two, int_pow_two]
        exact Int.natAbs_mul_self
      rw [hu_cast, hv_cast, hd2]
      exact huv
    have hprod : u * v = k * d ^ 2 := by
      have : ((u * v : Nat) : Int) = ((k * d ^ 2 : Nat) : Int) := by
        simpa [Int.natCast_mul, Int.natCast_pow] using hprodZ
      exact Int.ofNat.inj this
    have hnd3d : ¬ 3 ∣ d := by
      intro h3d
      have : 3 ∣ y.natAbs := by
        have hy_abs : y.natAbs = 4 * d := by omega
        rcases h3d with ⟨q, hq⟩
        exact ⟨4 * q, by omega⟩
      exact hnd3yN this
    have hnd3uv : ¬ 3 ∣ u * v := by
      rw [hprod, Nat.pow_two]
      exact not_three_dvd_mul hnd3k (not_three_dvd_mul hnd3d hnd3d)
    exact ⟨u, v, d, coprime_of_sum_pow3 hsum hnd3uv, hsum, hprod⟩
  · right
    -- y is odd, hence x is odd
    have hyodd : y % 2 = 1 := by omega
    have hxodd : x % 2 = 1 := by
      have hmod2 : (x ^ 2 + (k : Int) * y ^ 2) % 2 = 0 := by
        rw [hnorm]; omega
      have hk2 : (k : Int) % 2 = 1 := by omega
      rw [Int.add_emod, Int.mul_emod, hk2, int_pow_two y, Int.mul_emod y y, hyodd] at hmod2
      have : x % 2 = 0 ∨ x % 2 = 1 := by omega
      rcases this with h0 | h1
      · rw [int_pow_two, Int.mul_emod, h0] at hmod2; simp at hmod2
      · exact h1
    let A : Int := 2 * (3 : Int) ^ h
    have hApos : 0 < A := by
      dsimp [A]
      have hPpos : 0 < (3 : Int) ^ h := pow3_pos h
      omega
    have hfact : (A - x) * (A + x) = (k : Int) * y ^ 2 := by
      have hA2 : A ^ 2 = 4 * (3 : Int) ^ (2 * h) := by
        dsimp [A]
        rw [hpow2, int_pow_two, int_pow_two]
        have : (2 * (3 : Int) ^ h) * (2 * (3 : Int) ^ h) =
            4 * ((3 : Int) ^ h * (3 : Int) ^ h) := by
          rw [Int.mul_assoc, Int.mul_left_comm ((3 : Int) ^ h) 2 ((3 : Int) ^ h), ← Int.mul_assoc]
          rfl
        exact this
      have hdiff : (A - x) * (A + x) = A ^ 2 - x ^ 2 := by
        rw [int_pow_two, int_pow_two, Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm x A]
        omega
      omega
    have hboth : 0 < A - x ∧ 0 < A + x := by
      have hprod : 0 < (A - x) * (A + x) := by rw [hfact]; exact hky_pos
      by_cases h1 : 0 < A - x
      · by_cases h2 : 0 < A + x
        · exact ⟨h1, h2⟩
        · exfalso
          have : (A - x) * (A + x) ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
          omega
      · exfalso
        have : A + x > 0 := by omega
        have : (A - x) * (A + x) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
        omega
    let u := (A - x).toNat
    let v := (A + x).toNat
    let d := y.natAbs
    have hu_cast : (u : Int) = A - x := by omega
    have hv_cast : (v : Int) = A + x := by omega
    have hu_odd : u % 2 = 1 := by omega
    have hv_odd : v % 2 = 1 := by omega
    have hsumZ : (u : Int) + (v : Int) = 4 * (3 : Int) ^ h := by omega
    have hsum : u + v = 4 * 3 ^ h := by
      have : ((u + v : Nat) : Int) = ((4 * 3 ^ h : Nat) : Int) := by
        simpa [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] using hsumZ
      exact Int.ofNat.inj this
    have hprodZ : (u : Int) * (v : Int) = (k : Int) * (d : Int) ^ 2 := by
      have hd2 : (d : Int) ^ 2 = y ^ 2 := by
        rw [int_pow_two, int_pow_two]
        exact Int.natAbs_mul_self
      rw [hu_cast, hv_cast, hd2]
      exact hfact
    have hprod : u * v = k * d ^ 2 := by
      have : ((u * v : Nat) : Int) = ((k * d ^ 2 : Nat) : Int) := by
        simpa [Int.natCast_mul, Int.natCast_pow] using hprodZ
      exact Int.ofNat.inj this
    have hnd3uv : ¬ 3 ∣ u * v := by
      rw [hprod, Nat.pow_two]
      exact not_three_dvd_mul hnd3k (not_three_dvd_mul hnd3yN hnd3yN)
    exact ⟨u, v, d, hu_odd, hv_odd, coprime_of_sum_four_pow3 hu_odd hsum hnd3uv, hsum, hprod⟩

private theorem odd_qr3 {h k r : Nat} {x y : Int}
    (hk8 : k % 8 = 3) (hnd3k : ¬ 3 ∣ k) (hr : r ∣ k)
    (hnorm : x ^ 2 + (k : Int) * y ^ 2 = 4 * (3 : Int) ^ (2 * h + 1)) :
    ∃ a b : Int, b.natAbs.Coprime r ∧ (r : Int) ∣ a ^ 2 - 3 * b ^ 2 := by
  refine ⟨x, 2 * (3 : Int) ^ h, ?_, ?_⟩
  · have hnat : (2 * (3 : Int) ^ h).natAbs = 2 * 3 ^ h := by
      have : (2 * (3 : Int) ^ h) = ((2 * 3 ^ h : Nat) : Int) := by
        simp [Int.natCast_mul, Int.natCast_pow]
      rw [this, Int.natAbs_natCast]
    rw [hnat]
    have hrcop2 : Nat.Coprime 2 r := by
      have hrodd : r % 2 = 1 := by
        rcases hr with ⟨q, hq⟩
        have h1 : (r * q) % 2 = 1 := by omega
        rw [Nat.mul_mod] at h1
        by_cases hr0 : r % 2 = 0
        · simp [hr0] at h1
        · omega
      unfold Nat.Coprime
      rw [Nat.gcd_rec, hrodd]
      rfl
    have hrcop3 : Nat.Coprime 3 r := by
      have hr3 : r % 3 = 1 ∨ r % 3 = 2 := by
        by_cases h3r : 3 ∣ r
        · exact False.elim (hnd3k (Nat.dvd_trans h3r hr))
        · omega
      unfold Nat.Coprime
      rw [Nat.gcd_rec]
      rcases hr3 with hm | hm <;> simp [hm]
    exact Nat.Coprime.mul_left hrcop2 (Nat.Coprime.pow_left h hrcop3)
  · have hrk : (r : Int) ∣ (k : Int) := Int.ofNat_dvd.mpr hr
    have hpow : 4 * (3 : Int) ^ (2 * h + 1) = 3 * (2 * (3 : Int) ^ h) ^ 2 := by
      rw [Int.pow_succ, Nat.mul_comm 2 h, Int.pow_mul, int_pow_two ((3 : Int) ^ h),
          int_pow_two (2 * (3 : Int) ^ h)]
      have h1 : (2 * (3 : Int) ^ h) * (2 * (3 : Int) ^ h) =
          4 * ((3 : Int) ^ h * (3 : Int) ^ h) := by
        rw [Int.mul_assoc, Int.mul_left_comm ((3 : Int) ^ h) 2 ((3 : Int) ^ h), ← Int.mul_assoc]
        rfl
      rw [h1, Int.mul_comm 3 (4 * ((3 : Int) ^ h * (3 : Int) ^ h)), Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
    rcases hrk with ⟨q, hq⟩
    refine ⟨-(q * y ^ 2), ?_⟩
    rw [hpow, hq, Int.mul_assoc] at hnorm
    rw [Int.mul_neg]
    omega

/-- Finite base cases `n ≤ 1`: `(k, n) ∈ {(3, 0), (3, 1), (11, 1)}`. -/
def H1 : Prop :=
  (HasClassNumber 3 0 → ∃ m > 3, Squarefree m ∧ HasClassNumber m 0) ∧
  (HasClassNumber 3 1 → ∃ m > 3, Squarefree m ∧ HasClassNumber m 1) ∧
  (HasClassNumber 11 1 → ∃ m > 11, Squarefree m ∧ HasClassNumber m 1)

/-- Even class number `2 * h` (`h ≥ 1`), even-parity descent (`u + v = 3 ^ h`). -/
def H2 : Prop :=
  ∀ h k u v d : Nat, 1 ≤ h → Squarefree k → HasClassNumber k (2 * h) →
    k % 8 = 3 → ¬ 3 ∣ k → u.Coprime v → u + v = 3 ^ h → u * v = k * d ^ 2 →
    ∃ m > k, Squarefree m ∧ HasClassNumber m (2 * h)

/-- Even class number `2 * h` (`h ≥ 1`), odd-parity factorization (`u + v = 4 * 3 ^ h`). -/
def H3 : Prop :=
  ∀ h k u v d : Nat, 1 ≤ h → Squarefree k → HasClassNumber k (2 * h) →
    k % 8 = 3 → ¬ 3 ∣ k → u % 2 = 1 → v % 2 = 1 → u.Coprime v →
    u + v = 4 * 3 ^ h → u * v = k * d ^ 2 →
    ∃ m > k, Squarefree m ∧ HasClassNumber m (2 * h)

/-- Odd class number `2 * h + 1` (`h ≥ 1`), where `3` is a quadratic residue modulo every divisor `r > 1` of `k`. -/
def H4 : Prop :=
  ∀ h k : Nat, 1 ≤ h → Squarefree k → HasClassNumber k (2 * h + 1) →
    k % 8 = 3 → ¬ 3 ∣ k →
    (∀ r : Nat, 1 < r → r ∣ k → ∃ a b : Int, b.natAbs.Coprime r ∧ (r : Int) ∣ a ^ 2 - 3 * b ^ 2) →
    ∃ m > k, Squarefree m ∧ HasClassNumber m (2 * h + 1)

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA38552_mod_24_of_isA038552_R1.H4 := by
  intro h1 h2 h3 h4 n k x y hsq hcn hk8 hy hnorm
  by_cases hn0 : n = 0
  · subst hn0
    have hk3 := n0_eq_3 hk8 hy hnorm
    subst hk3
    exact h1.1 hcn
  · by_cases hn1 : n = 1
    · subst hn1
      rcases n1_eq_3_or_11 hk8 hy hnorm with hk3 | hk11
      · subst hk3; exact h1.2.1 hcn
      · subst hk11; exact h1.2.2 hcn
    · have hn2 : 2 ≤ n := by omega
      have hnd3k := not_three_dvd_k hsq hn2 hy hnorm
      by_cases hneven : n % 2 = 0
      · let h := n / 2
        have hn_eq : n = 2 * h := by omega
        have hh1 : 1 ≤ h := by omega
        rw [hn_eq] at hcn hnorm ⊢
        rcases even_factorization hk8 hnd3k hy hnorm with
          ⟨u, v, d, hcop, hsum, hprod⟩ | ⟨u, v, d, hu, hv, hcop, hsum, hprod⟩
        · exact h2 h k u v d hh1 hsq hcn hk8 hnd3k hcop hsum hprod
        · exact h3 h k u v d hh1 hsq hcn hk8 hnd3k hu hv hcop hsum hprod
      · let h := n / 2
        have hn_eq : n = 2 * h + 1 := by omega
        have hh1 : 1 ≤ h := by omega
        rw [hn_eq] at hcn hnorm ⊢
        refine h4 h k hh1 hsq hcn hk8 hnd3k ?_
        intro r _ hr
        exact odd_qr3 hk8 hnd3k hr hnorm

end OMA.R_OeisA38552_mod_24_of_isA038552_R1_H4_R1
