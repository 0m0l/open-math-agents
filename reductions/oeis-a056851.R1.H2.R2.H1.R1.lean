import OMAReductions.R_oeis_a056851_R1_H2_R2

-- Credit: @treybeathard-jpg
-- An equality forces r = floor(cuberoot(k!)) = 2qt. Eliminate t and
-- retain a second-order condition at 2 and a third-order condition at 3.
-- The two remaining exclusions are tests on k alone.

namespace OMA.R_oeis_a056851_R1_H2_R2_H1_R1

open scoped Nat

-- Newton iteration only suggests the witness. Both bounding cubes and
-- the nonzero residue are checked independently by kernel computation.
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem small_roots : ∀ j : Fin 384,
    let f := (j.val + 129).factorial
    let r := Nat.repeat (fun x : ℕ => min x ((f / (x*x) + 2*x) / 3)) 16
      (2 ^ (f.log2 / 3 + 1))
    r ^ 3 ≤ f ∧ f < (r + 1) ^ 3 ∧ r % 4096 ≠ 0 := by
  decide +kernel

private theorem three_split (r f : ℕ) (he : f = (r + 1) * (r * (r + 2))) :
    let p := 3 ^ (f.factorization 3)
    p ^ 3 ∣ f + (r + 1) ∨ f ^ 2 ≡ (r * (r + 2)) ^ 2 [MOD p ^ 3] := by
  intro p
  have hd : p ∣ (r + 1) * (r * (r + 2)) := he ▸ Nat.ordProj_dvd f 3
  by_cases hc : 3 ∣ r + 1
  · have hne : ¬ 3 ∣ r * (r + 2) := by
      rw [Nat.prime_three.dvd_mul]
      omega
    have hp : p ∣ r + 1 :=
      ((Nat.prime_three.coprime_iff_not_dvd.mpr hne).pow_left _).dvd_of_dvd_mul_right hd
    left
    rw [show f + (r + 1) = (r + 1) ^ 3 by rw [he]; ring]
    exact pow_dvd_pow_of_dvd hp 3
  · have hp : p ∣ r * (r + 2) :=
      ((Nat.prime_three.coprime_iff_not_dvd.mpr hc).pow_left _).dvd_of_dvd_mul_left hd
    right
    rw [show f ^ 2 = (r * (r + 2)) ^ 2 + (r * (r + 2)) ^ 3 by rw [he]; ring]
    exact Nat.add_modEq_left_iff.mpr (pow_dvd_pow_of_dvd hp 3)

/-- The central factor carries the power of three. -/
def H1 : Prop :=
  ∀ k : ℕ, 513 ≤ k →
    let f := k.factorial
    let r := Nat.nthRoot 3 f
    let q := 2 ^ (f.factorization 2 - 2)
    let p := 3 ^ (f.factorization 3)
    f ≡ 2 * r [MOD (2 * q) ^ 2] → ¬ p ^ 3 ∣ f + (r + 1)

/-- The product of the outer factors carries the power of three. -/
def H2 : Prop :=
  ∀ k : ℕ, 513 ≤ k →
    let f := k.factorial
    let r := Nat.nthRoot 3 f
    let q := 2 ^ (f.factorization 2 - 2)
    let p := 3 ^ (f.factorization 3)
    f ≡ 2 * r [MOD (2 * q) ^ 2] →
      ¬ (f ^ 2 ≡ (r * (r + 2)) ^ 2 [MOD p ^ 3])

theorem main : H1 → H2 → OMA.R_oeis_a056851_R1_H2_R2.H1 := by
  intro h1 h2 k hk t _ht
  let f := k.factorial
  let e := f.factorization 2
  let q : ℕ := 2 ^ (e - 2)
  let r := 2 * q * t
  have hd : 2 ^ 13 ∣ f :=
    dvd_trans (by decide : 2 ^ 13 ∣ Nat.factorial 16)
      (Nat.factorial_dvd_factorial (by omega : 16 ≤ k))
  have he : 13 ≤ e := by
    have a := (Nat.factorization_le_iff_dvd (by decide : (2:ℕ)^13 ≠ 0)
      (Nat.factorial_ne_zero k)).mpr hd 2
    rw [Nat.factorization_pow_self Nat.prime_two] at a
    exact a
  intro _q eq
  change ordCompl[2] f = t * (q * t + 1) * (2 * (q * t) + 1) at eq
  have hf : f = (r + 1) * (r * (r + 2)) := by
    calc
      f = 2 ^ e * ordCompl[2] f := (Nat.ordProj_mul_ordCompl_eq_self f 2).symm
      _ = (2 ^ 2 * q) * (t * (q * t + 1) * (2 * (q * t) + 1)) := by
        rw [eq, show (2:ℕ)^2 * q = 2 ^ e by
          dsimp only [q]
          rw [← pow_add, show 2 + (e - 2) = e by omega]]
      _ = _ := by dsimp only [r]; ring
  have hr : Nat.nthRoot 3 f = r := by
    apply Nat.nthRoot_eq_of_le_of_lt
    · rw [hf]; nlinarith [sq_nonneg r]
    · rw [hf]; nlinarith
  by_cases hs : k ≤ 512
  · let j : Fin 384 := ⟨k - 129, by omega⟩
    have h := small_roots j
    dsimp only [j] at h
    rw [Nat.sub_add_cancel hk] at h
    have hr' := Nat.nthRoot_eq_of_le_of_lt h.1 h.2.1
    change Nat.nthRoot 3 k.factorial = r at hr
    have dr : 4096 ∣ r := by
      have dq : (2:ℕ)^11 ∣ q := pow_dvd_pow 2 (by omega : 11 ≤ e - 2)
      exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left 2 dq) t
    rw [← hr, hr'] at dr
    exact h.2.2 (Nat.mod_eq_zero_of_dvd dr)
  have htwo : f ≡ 2 * r [MOD (2 * q) ^ 2] := by
    have d : 2 * q ∣ r := dvd_mul_right _ _
    rw [show f = 2 * r + r ^ 2 * (r + 3) by rw [hf]; ring]
    exact Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd d 2) _)
  have hbig : 513 ≤ k := by omega
  have cases3 := three_split r f hf
  rw [← hr] at htwo cases3
  exact cases3.elim (h1 k hbig htwo) (h2 k hbig htwo)

end OMA.R_oeis_a056851_R1_H2_R2_H1_R1
