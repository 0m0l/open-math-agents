import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @Cylonyx

/-!
# The quartic branch at reciprocal sum one half

The branch with exponent 3 is separate. For prime exponents p, q at least
five, reciprocal sum greater than one half forces both to be at most 19.
The unit odd-exponent summand is excluded by Lebesgue’s theorem.
In the remaining range, the radical estimate forces
rad(A * B * C)^2 < C^q for any hypothetical solution.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1_H2_R2

open UniqueFactorizationMonoid

private theorem product_lower {p q d e : ℕ} (hp : 4 ≤ p) (hq : 4 ≤ q)
    (hd : d ≤ p - 4) (he : e ≤ q - 4) (hde : 16 ≤ d * e) :
    4 * (p + q) ≤ p * q := by
  have hle : 16 ≤ (p - 4) * (q - 4) := hde.trans (Nat.mul_le_mul hd he)
  calc
    4 * (p + q) = 4 * ((p - 4) + (q - 4)) + 32 := by omega
    _ ≤ (p - 4) * (q - 4) + 4 * ((p - 4) + (q - 4)) + 16 := by omega
    _ = ((p - 4) + 4) * ((q - 4) + 4) := by ring
    _ = p * q := by rw [Nat.sub_add_cancel hp, Nat.sub_add_cancel hq]

private theorem small_pairs {p q : ℕ} (hp : 5 ≤ p) (hq : 5 ≤ q)
    (h : p * q < 4 * (p + q)) : p ≤ 19 ∧ q ≤ 19 ∧ (p ≤ 7 ∨ q ≤ 7) := by
  have hnp : p ≤ 19 := by
    by_contra! hp'
    exact (not_le_of_gt h) (product_lower (d := 16) (e := 1)
      (by omega) (by omega) (by omega) (by omega) (by decide))
  have hnq : q ≤ 19 := by
    by_contra! hq'
    exact (not_le_of_gt h) (product_lower (d := 1) (e := 16)
      (by omega) (by omega) (by omega) (by omega) (by decide))
  refine ⟨hnp, hnq, ?_⟩
  by_contra! hc
  exact (not_le_of_gt h) (product_lower (d := 4) (e := 4)
    (by omega) (by omega) (by omega) (by omega) (by decide))

-- Specialization of the product and radical estimates in BealLean.AbcQuality.
private theorem square_radical_lt {A B C p q : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hp : 0 < p)
    (hlarge : 4 * (p + q) ≤ p * q) (heq : A ^ 4 + B ^ p = C ^ q) :
    radical (A * B * C) ^ 2 < C ^ q := by
  have htopA : A ^ 4 < C ^ q := by
    have := pow_pos hB p
    omega
  have htopB : B ^ p < C ^ q := by
    have := pow_pos hA 4
    omega
  have hpowA : A ^ (4 * p) < C ^ (q * p) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left htopA hp.ne'
  have hpowB : B ^ (4 * p) < C ^ (q * 4) := by
    rw [Nat.mul_comm 4 p, pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left htopB (by decide)
  have hrad_le : radical (A * B * C) ≤ A * B * C :=
    Nat.le_of_dvd (by positivity) (radical_dvd_self)
  have hrad : radical (A * B * C) ^ (4 * p) < C ^ (q * p + q * 4 + 4 * p) := by
    calc
      radical (A * B * C) ^ (4 * p) ≤ (A * B * C) ^ (4 * p) :=
        Nat.pow_le_pow_left hrad_le _
      _ = A ^ (4 * p) * B ^ (4 * p) * C ^ (4 * p) := by rw [mul_pow, mul_pow]
      _ < C ^ (q * p) * C ^ (q * 4) * C ^ (4 * p) := by
        exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hpowA hpowB)
          le_rfl (pow_pos hC _)
      _ = C ^ (q * p + q * 4 + 4 * p) := by rw [← pow_add, ← pow_add]
  have hexp : (q * p + q * 4 + 4 * p) * 2 ≤ q * (4 * p) := by
    nlinarith only [hlarge]
  by_contra! hle
  have hbad : C ^ (q * (4 * p)) < C ^ (q * (4 * p)) := by
    calc
      C ^ (q * (4 * p)) = (C ^ q) ^ (4 * p) := by rw [pow_mul]
      _ ≤ (radical (A * B * C) ^ 2) ^ (4 * p) := Nat.pow_le_pow_left hle _
      _ = (radical (A * B * C) ^ (4 * p)) ^ 2 := pow_right_comm _ _ _
      _ < (C ^ (q * p + q * 4 + 4 * p)) ^ 2 := Nat.pow_lt_pow_left hrad (by decide)
      _ = C ^ ((q * p + q * 4 + 4 * p) * 2) := by rw [pow_mul]
      _ ≤ C ^ (q * (4 * p)) := Nat.pow_le_pow_right hC hexp
  exact (lt_irrefl _) hbad

/- Lebesgue’s square-plus-one proof, using the Gaussian argument adapted
   in PR #221976 from the earlier quartic treatment in PR #33118. -/
namespace SquarePlusOne

open Zsqrtd

private theorem fourth_of_unit (e : GaussianIntˣ) : (e:GaussianInt)^4=1 := by
  have prove (v : GaussianInt) (h : IsUnit v) : v^4=1 := by
    obtain ⟨a,b⟩ := v
    have n := (norm_eq_one_iff' (by decide) (⟨a,b⟩:GaussianInt)).mpr h
    change a*a-(-1)*b*b=1 at n
    have al : -1≤a := by nlinarith [sq_nonneg b]
    have ar : a≤1 := by nlinarith [sq_nonneg b]
    have bl : -1≤b := by nlinarith [sq_nonneg a]
    have br : b≤1 := by nlinarith [sq_nonneg a]
    interval_cases a <;> interval_cases b <;> norm_num at n <;> decide
  exact prove e e.isUnit

private theorem gaussian_square_plus_one_root {x y k : ℕ} (hy : Odd y) (hk : Odd k)
    (he : x ^ 2 + 1 = y ^ k) :
    ∃ w : GaussianInt, w ^ k = ⟨1, (x : ℤ)⟩ := by
  let _ := IsBezout.toGCDDomain GaussianInt
  let z : GaussianInt := ⟨1, (x : ℤ)⟩
  have hcop : IsCoprime ((y : GaussianInt) ^ k) 2 := by
    have hc := (Nat.coprime_two_right.mpr hy).isCoprime
    simpa using (hc.pow_left (m := k)).map (Int.castRingHom GaussianInt)
  have hnorm : z.norm = (y : ℤ) ^ k := by
    have h : (x : ℤ) ^ 2 + 1 = (y : ℤ) ^ k := by exact_mod_cast he
    simp only [norm_def, z]
    linear_combination h
  have hfac : z * star z = (y : GaussianInt) ^ k := by
    rw [← norm_eq_mul_conj, hnorm, Int.cast_pow]
    rfl
  have hsum : z + star z = 2 := by
    apply Zsqrtd.ext <;> simp [z]
  have hrel : IsRelPrime z (star z) := by
    intro d hd hs
    apply hcop.isRelPrime
    · rw [← hfac]
      exact hd.trans (dvd_mul_right _ _)
    · exact hsum ▸ dvd_add hd hs
  obtain ⟨d, e, heq⟩ := exists_associated_pow_of_mul_eq_pow
    (gcd_isUnit_iff_isRelPrime.mpr hrel) hfac
  refine ⟨d * (e : GaussianInt) ^ k, ?_⟩
  have heroot : ((e : GaussianInt) ^ k) ^ k = e := by
    obtain ⟨j, rfl⟩ := hk
    rw [← pow_mul, show (2*j+1)*(2*j+1) = 4*(j*j+j)+1 by ring,
      pow_succ, pow_mul, fourth_of_unit, one_pow, one_mul]
  simpa only [mul_pow, heroot, z] using heq

private theorem re_dvd_odd_pow_re (z : GaussianInt) (k : ℕ) :
    z.re ∣ (z ^ (2 * k + 1)).re := by
  have hi : z.re ∣ (z ^ (2 * k)).im := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, im_mul, pow_two, im_mul]
      exact dvd_add (dvd_mul_of_dvd_right
        (dvd_add (dvd_mul_right _ _) (dvd_mul_left _ _)) _) (dvd_mul_of_dvd_left ih _)
  rw [pow_succ, re_mul]
  exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hi _) _)

private theorem mul_coords (a b c d : ℤ) :
    Zsqrtd.mk (d := -1) a b * Zsqrtd.mk (d := -1) c d =
      Zsqrtd.mk (d := -1) (a*c-b*d) (a*d+b*c) := by
  apply Zsqrtd.ext <;> dsimp
  ring

/-- Squaring doubles the scale of the first nonzero real correction. Its
coefficient stays odd, which prevents cancellation in the last multiplication. -/
private theorem even_power_shape (h : ℤ) (k : ℕ) (hk : 0 < k) :
    ∃ s a b : ℤ, 0 < s ∧ (Zsqrtd.mk (d := -1) 1 (2*h))^(2*k) =
      Zsqrtd.mk (d := -1) (1+4*s*h^2*(2*a+1)) (4*s*h*b) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases one : k=1
    · subst k
      refine ⟨1,-1,1,by decide,?_⟩
      rw [show 2*1=2 by decide,sq (Zsqrtd.mk (d := -1) 1 (2*h)),mul_coords]
      apply Zsqrtd.ext <;> dsimp <;> ring
    · let m := k/2
      have hm : 0 < m := by dsimp [m]; omega
      obtain ⟨s,a,b,hs,old⟩ := ih m (by dsimp [m]; omega) hm
      let A := a+s*(h^2*(2*a+1)^2-b^2)
      let B := b*(1+4*s*h^2*(2*a+1))
      have dbl : (Zsqrtd.mk (d := -1) 1 (2*h))^(2*(2*m)) =
          Zsqrtd.mk (d := -1) (1+4*(2*s)*h^2*(2*A+1)) (4*(2*s)*h*B) := by
        rw [show 2*(2*m)=(2*m)*2 by omega,pow_mul,old,sq,mul_coords]
        dsimp [A,B]
        congr 1 <;> ring
      have halves : k=2*m ∨ k=2*m+1 := by dsimp [m]; omega
      rcases halves with eq | eq
      · exact ⟨2*s,A,B,by omega,eq ▸ dbl⟩
      · refine ⟨1,s*(2*A+1)*(1-4*h^2)-1-4*s*B,
            1+8*s*h^2*(2*A+1)+2*s*B*(1-4*h^2),by decide,?_⟩
        rw [show 2*k=2*(2*m)+2 by omega, pow_add, dbl,
          sq (Zsqrtd.mk (d := -1) 1 (2*h)), mul_coords, mul_coords]
        congr 1 <;> ring

private theorem odd_power_real {h : ℤ} (hh : h ≠ 0) {k : ℕ} (hk : 0 < k) :
    let w := (Zsqrtd.mk (d := -1) 1 (2*h))^(2*k+1)
    w.re ≠ 1 ∧ w.re ≠ -1 := by
  obtain ⟨s,a,b,hs,shape⟩ := even_power_shape h k hk
  rw [pow_succ,shape,mul_coords]
  dsimp
  have hn : 2*a+1-2*b ≠ 0 := by omega
  have realpart : (1+4*s*h^2*(2*a+1))*1-4*s*h*b*(2*h) =
      1+4*(s*h^2*(2*a+1-2*b)) := by ring
  rw [realpart]
  have : s*h^2*(2*a+1-2*b) ≠ 0 := mul_ne_zero (mul_ne_zero (by omega) (pow_ne_zero _ hh)) hn
  omega

/-- A nonzero even square plus one cannot equal an odd power of an odd base. -/
theorem square_plus_one_ne_odd_pow {x y n : ℕ} (hx : 0 < x) (ex : Even x)
    (hy : Odd y) (hn : 2 < n) (odd : Odd n) : x ^ 2 + 1 ≠ y ^ n := by
  intro he
  obtain ⟨z, power⟩ := gaussian_square_plus_one_root hy odd he
  obtain ⟨k,pk⟩ := odd
  have hk : 0<k := by omega
  have hz : z ^ (2*k+1) = Zsqrtd.mk (d := -1) 1 (x : ℤ) := by
    simpa only [pk] using power
  have div : z.re ∣ 1 := by simpa only [hz] using re_dvd_odd_pow_re z k
  have signs := Int.isUnit_iff.mp (isUnit_of_dvd_one div)
  have norm : z.norm^(2*k+1) = 1+(x:ℤ)^2 := by
    change (Zsqrtd.normMonoidHom z)^(2*k+1) = _
    rw [←map_pow,hz]
    change 1*1-(-1:ℤ)*(x:ℤ)*(x:ℤ) = _
    ring
  have normOdd : Odd z.norm := (Int.odd_pow' (by omega : 2*k+1 ≠ 0)).mp (by
    obtain ⟨j,hj⟩ := ex
    rw [norm,hj]
    exact ⟨2*(j:ℤ)^2,by push_cast; ring⟩)
  have eb : Even z.im := by
    obtain ⟨j,even | odd⟩ := Int.even_or_odd' z.im
    · exact ⟨j,by omega⟩
    · obtain ⟨t,ht⟩ := normOdd
      change z.re*z.re-(-1)*z.im*z.im=2*t+1 at ht
      rcases signs with unit | unit <;> rw [unit,odd] at ht <;> ring_nf at ht <;> omega
  obtain ⟨h,hh⟩ := eb
  have him : z.im=2*h := by omega
  have hne : h ≠ 0 := by
    rintro rfl
    have zeq : z=(z.re:GaussianInt) := Zsqrtd.ext (by simp) (by simp [him])
    have bad := congrArg Zsqrtd.im hz
    rw [zeq,←Int.cast_pow,Zsqrtd.im_intCast] at bad
    change 0=(x:ℤ) at bad
    omega
  rcases signs with pos | neg
  · have zeq : z=Zsqrtd.mk (d := -1) 1 (2*h) := Zsqrtd.ext pos him
    exact (odd_power_real hne hk).1 (by rw [←zeq,hz])
  · have zeq : -z=Zsqrtd.mk (d := -1) 1 (2*(-h)) :=
      Zsqrtd.ext (by change -z.re=1; omega) (by change -z.im=2*(-h); omega)
    apply (odd_power_real (neg_ne_zero.mpr hne) hk).2
    rw [←zeq,(show Odd (2*k+1) from ⟨k,rfl⟩).neg_pow,hz]
    rfl

end SquarePlusOne

private theorem even_pow_mod_eight (x k : ℕ) (hx : Even x) (hk : 3 ≤ k) : x ^ k % 8 = 0 := by
  obtain ⟨t, rfl⟩ := hx
  have h2 : t + t = 2 * t := by omega
  rw [h2]
  have hexp : k = 3 + (k - 3) := by omega
  calc (2 * t) ^ k % 8 = (2 * t) ^ (3 + (k - 3)) % 8 := by rw [← hexp]
    _ = ((2 * t) ^ 3 * (2 * t) ^ (k - 3)) % 8 := by rw [pow_add]
    _ = (8 * (t ^ 3 * (2 * t) ^ (k - 3))) % 8 := by congr 1; ring
    _ = 0 := by omega

private theorem odd_sq_mod_eight (x : ℕ) (hx : Odd x) : x ^ 2 % 8 = 1 := by
  have h1 : x % 2 = 1 := Nat.odd_iff.mp hx
  have h8 : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
  rcases h8 with h | h | h | h
  · calc x ^ 2 % 8 = (x % 8) ^ 2 % 8 := Nat.pow_mod x 2 8
      _ = 1 ^ 2 % 8 := by rw [h]
      _ = 1 := by decide
  · calc x ^ 2 % 8 = (x % 8) ^ 2 % 8 := Nat.pow_mod x 2 8
      _ = 3 ^ 2 % 8 := by rw [h]
      _ = 1 := by decide
  · calc x ^ 2 % 8 = (x % 8) ^ 2 % 8 := Nat.pow_mod x 2 8
      _ = 5 ^ 2 % 8 := by rw [h]
      _ = 1 := by decide
  · calc x ^ 2 % 8 = (x % 8) ^ 2 % 8 := Nat.pow_mod x 2 8
      _ = 7 ^ 2 % 8 := by rw [h]
      _ = 1 := by decide

/-- The branch with a cubic summand or cubic output. -/
def H1 : Prop :=
  ∀ {A B C p q : ℕ}, A ≠ 0 → 1 < B → C ≠ 0 → 2 < p → p.Prime →
    2 < q → q.Prime → Nat.gcd A B = 1 → (p = 3 ∨ q = 3) → A ^ 4 + B ^ p ≠ C ^ q

/-- Reciprocal sum above one half with both prime exponents at least five. -/
def H2 : Prop :=
  ∀ {A B C p q : ℕ}, A ≠ 0 → 1 < B → C ≠ 0 → 5 ≤ p → p.Prime →
    5 ≤ q → q.Prime → p ≤ 19 → q ≤ 19 → (p ≤ 7 ∨ q ≤ 7) →
    p * q < 4 * (p + q) → Nat.gcd A B = 1 → A ^ 4 + B ^ p ≠ C ^ q

/-- At reciprocal sum at most one half, only square-radical violations remain. -/
def H3 : Prop :=
  ∀ {A B C p q : ℕ}, A ≠ 0 → 1 < B → C ≠ 0 → 5 ≤ p → p.Prime →
    5 ≤ q → q.Prime → 4 * (p + q) ≤ p * q → Nat.gcd A B = 1 →
    radical (A * B * C) ^ 2 < C ^ q → A ^ 4 + B ^ p ≠ C ^ q

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1.H2 := by
  intro hcubic hsmall hlarge A B C p q hA hB hC hp hpp hq hqp hab heq
  have hBgt : 1 < B := by
    by_contra! hsmallB
    have hunit : B = 1 := by omega
    have hunitEq : A ^ 4 + 1 = C ^ q := by simpa only [hunit, one_pow] using heq
    have hAeven : Even A := by
      rcases Nat.even_or_odd A with he | ho
      · exact he
      have hBoth : Even (A ^ 4 + 1) := by
        obtain ⟨t, ht⟩ := (show Odd (A ^ 4) from ho.pow)
        exact ⟨t + 1, by omega⟩
      have hCeven := (Nat.even_pow.mp (hunitEq ▸ hBoth)).1
      have hResidue := congrArg (· % 8) hunitEq
      have hA4 : A ^ 4 % 8 = 1 := by
        rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
        exact odd_sq_mod_eight (A ^ 2) ho.pow
      rw [Nat.add_mod, hA4, even_pow_mod_eight C q hCeven (by omega)] at hResidue
      omega
    have hCodd : Odd C := by
      have hOdd : Odd (A ^ 4 + 1) := by
        obtain ⟨t, ht⟩ := hAeven.pow_of_ne_zero (show (4 : ℕ) ≠ 0 by decide)
        exact ⟨t, by omega⟩
      rcases Nat.even_or_odd C with he | ho
      · have hEvenMod := Nat.even_iff.mp (he.pow_of_ne_zero (show q ≠ 0 by omega))
        have hOddMod := Nat.odd_iff.mp (hunitEq ▸ hOdd)
        omega
      · exact ho
    apply SquarePlusOne.square_plus_one_ne_odd_pow (x := A ^ 2)
      (pow_pos (Nat.pos_of_ne_zero hA) 2) (hAeven.pow_of_ne_zero (by decide))
      hCodd hq (hqp.odd_of_ne_two (by omega))
    rwa [← pow_mul]
  by_cases h3 : p = 3 ∨ q = 3
  · exact hcubic hA hBgt hC hp hpp hq hqp hab h3 heq
  have at_least_five {n : ℕ} (hn : 2 < n) (hnp : n.Prime) (hne : n ≠ 3) : 5 ≤ n := by
    by_contra! h
    have hn4 : n = 4 := by omega
    subst n
    exact (by decide : ¬ Nat.Prime 4) hnp
  have hp5 := at_least_five hp hpp (fun h => h3 (Or.inl h))
  have hq5 := at_least_five hq hqp (fun h => h3 (Or.inr h))
  by_cases hbound : p * q < 4 * (p + q)
  · obtain ⟨hp19, hq19, hmin⟩ := small_pairs hp5 hq5 hbound
    exact hsmall hA hBgt hC hp5 hpp hq5 hqp hp19 hq19 hmin hbound hab heq
  · have hle := Nat.le_of_not_gt hbound
    have hrad := square_radical_lt (Nat.pos_of_ne_zero hA) (Nat.pos_of_ne_zero hB)
      (Nat.pos_of_ne_zero hC) (by omega : 0 < p) hle heq
    exact hlarge hA hBgt hC hp5 hpp hq5 hqp hle hab hrad heq

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1_H2_R2
