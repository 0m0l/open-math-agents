import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_R1_H1_R2
import Mathlib

-- Credit: @mjkang-estrella
/-!
The even case follows already from the first power of the modulus.
Compare the congruence at a formal p-th root of unity and its inverse.
For even n the left sides agree after multiplication by the n-th power,
while the right sides are negatives. The resulting polynomial of degree
strictly below p has a nonzero constant coefficient modulo n.
-/

open Polynomial

namespace EvenObstruction

private lemma inverse_test {R : Type*} [CommRing R] {n p : ℕ} (hp : 0 < p)
    (he : Even n) (x : R) (hx : x ^ p = 1)
    (h : ∀ z : R, z ^ p = 1 → (z - 1) ^ n = z ^ n - 1) :
    (2 : R) * (x ^ (n % p) - 1) = 0 := by
  let y := x ^ (p-1)
  have hy : y ^ p = 1 := by
    unfold y
    rw [← pow_mul, Nat.mul_comm, pow_mul, hx, one_pow]
  have hxy : x * y = 1 := by
    unfold y
    rw [← pow_succ', Nat.sub_add_cancel hp]
    exact hx
  have hr : x ^ (n % p) = x ^ n := by
    calc
      _ = x ^ (n % p + p * (n / p)) := by
        rw [pow_add, pow_mul, hx, one_pow, mul_one]
      _ = _ := by rw [Nat.mod_add_div]
  have hs : x ^ n - 1 = 1 - x ^ n := by
    calc
      _ = (x - 1) ^ n := (h x hx).symm
      _ = (-(x - 1)) ^ n := (he.neg_pow _).symm
      _ = (x * (y - 1)) ^ n := by rw [mul_sub, mul_one, hxy, neg_sub]
      _ = x ^ n * (y ^ n - 1) := by rw [mul_pow, h y hy]
      _ = _ := by rw [mul_sub, mul_one, ← mul_pow, hxy, one_pow]
  rw [hr]
  linear_combination hs

private lemma impossible {n p : ℕ} (hn : 4 ≤ n) (he : Even n)
    (hp : 5 ≤ p) (cop : n.Coprime p)
    (hd : (X ^ p - 1 : (ZMod n)[X]) ∣ (X - 1) ^ n - (X ^ n - 1)) : False := by
  have : Fact (1 < n) := ⟨by omega⟩
  have hpos : 0 < p := by omega
  have hr : n % p ≠ 0 := by
    intro h
    have h1 : p ∣ 1 := cop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (dvd_refl p)
    have := Nat.le_of_dvd (by decide) h1
    omega
  let g : (ZMod n)[X] := X ^ p - 1
  let f : (ZMod n)[X] := C 2 * (X ^ (n % p) - 1)
  have hm : g.Monic := by simpa [g] using (monic_X_pow_sub_C (1 : ZMod n) hpos.ne')
  have hg : g.natDegree = p := by simpa [g] using (natDegree_X_pow_sub_C (n := p) (r := (1 : ZMod n)))
  have hx : (AdjoinRoot.root g) ^ p = 1 := by
    have hh := AdjoinRoot.mk_self (f := g)
    change (AdjoinRoot.mk g) (X ^ p - 1) = 0 at hh
    simpa only [map_sub,map_pow,AdjoinRoot.mk_X,map_one,sub_eq_zero] using hh
  have hdiv : g ∣ f := by
    apply AdjoinRoot.mk_eq_zero.mp
    simp only [f,map_mul,map_sub,map_one,map_pow,AdjoinRoot.mk_X, map_ofNat]
    apply inverse_test hpos he _ hx
    intro z hz
    have h := map_dvd (aeval z) hd
    simpa only [map_pow, map_sub, aeval_X, map_one, hz, sub_self, zero_dvd_iff, sub_eq_zero] using h
  have hne : f ≠ 0 := by
    have htwo : (2 : ZMod n) ≠ 0 := by
      have ht : ¬ n ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
      simpa using mt (ZMod.natCast_eq_zero_iff 2 n).mp ht
    intro h
    have h0 := congrArg (fun v : (ZMod n)[X] => v.coeff 0) h
    simp [f, coeff_X_pow, Ne.symm hr, htwo] at h0
  have hsmall : f.natDegree < p := by
    have hu := natDegree_mul_le (p := C (2 : ZMod n)) (q := (X ^ (n % p) - 1))
    have hl := natDegree_sub_le (X ^ (n % p) : (ZMod n)[X]) 1
    simp only [natDegree_C, zero_add] at hu
    simp only [natDegree_X_pow,natDegree_one,max_eq_left (Nat.zero_le _)] at hl
    exact lt_of_le_of_lt (hu.trans hl) (Nat.mod_lt n hpos)
  obtain ⟨w,hw⟩ := hdiv
  have hw0 : w ≠ 0 := fun h => hne (by rw [hw,h,mul_zero])
  rw [hw, hm.natDegree_mul' hw0,hg] at hsmall
  omega

end EvenObstruction

theorem OMA.solution : OMA.R_AgrawalConjecture_agrawal_conjecture_R1_H1_R2.H1 := by
  intro n p hn he _ hp _ cop _ h
  exact (EvenObstruction.impossible hn he hp cop ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans h)).elim
