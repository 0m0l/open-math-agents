import OMAReductions.R_mo_490214_R2
-- Credit: @faddat
-- Adapted from merged proofs/mo-490214.R1.H2.lean (Apache-2.0) to prove OMA.R_mo_490214_R2.H2.
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Ring.Commute
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.ZMod
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Coprime.Basic

section
namespace FaulhaberH2

/-- Removing an odd factor preserves divisibility by any power of two. -/
theorem cancelOdd {s i v : Nat} (odd : i % 2 = 1)
    (h : 2 ^ s ∣ i * v) : 2 ^ s ∣ v := by
  have hg : Nat.gcd 2 i = 1 := by rw [Nat.gcd_rec, odd]; decide
  have hpow : Nat.gcd (2 ^ s) i = 1 := Nat.gcd_pow_left_of_gcd_eq_one hg
  simpa [hpow] using Nat.dvd_gcd_mul_iff_dvd_mul.mpr h

/-- Clear any denominator i below 2^(e+1), with no valuation API. -/
theorem clearDyadic {s : Nat} (e : Nat) {i v : Nat} (hi : 0 < i)
    (bound : i < 2 ^ (e+1)) (h : 2 ^ s ∣ i * v) : 2 ^ s ∣ 2 ^ e * v := by
  induction e generalizing i v with
  | zero =>
    have heq : i = 1 := by simp at bound; omega
    simpa [heq] using h
  | succ e ih =>
    by_cases odd : i % 2 = 1
    · exact Nat.dvd_trans (cancelOdd odd h) (Nat.dvd_mul_left v _)
    · have heq : i = i / 2 * 2 := by omega
      have hb : i / 2 < 2 ^ (e+1) := by
        rw [Nat.pow_succ] at bound
        omega
      have hd : 2 ^ s ∣ i / 2 * (2*v) := by
        rw [← Nat.mul_assoc, ← heq]
        exact h
      have hh := ih (i := i/2) (v := 2*v) (by omega) hb hd
      simpa [Nat.pow_succ, Nat.mul_assoc] using hh

private theorem tailBound (t : Nat) : t+4 < 2^(t+3) := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [Nat.pow_succ]
    omega

/-- In a Vandermonde summand, use i*C(Δ,i)=Δ*C(Δ-1,i-1).
Multiplying by 2^(k-1) then gives exactly the required 2^(s+1)
for each tail term. The parameters c,b denote the two binomial values. -/
theorem vandermondeTail {s Δ k i c b : Nat} (hk : 4 ≤ k)
    (hi : 0 < i) (hik : i ≤ k) (hΔ : 2 ^ s ∣ Δ)
    (coef : i * c = Δ * b) : 2^(s+1) ∣ 2^(k-1)*c := by
  have hb : i < 2^((k-2)+1) := by
    have h := tailBound (k-4)
    have h1 : k-4+4 = k := by omega
    have h2 : k-4+3 = k-2+1 := by omega
    rw [h1,h2] at h
    omega
  have hd : 2^s ∣ i*c := by
    rw [coef]
    exact Nat.dvd_trans hΔ (Nat.dvd_mul_right Δ b)
  have h := Nat.mul_dvd_mul_left 2 (clearDyadic (k-2) hi hb hd)
  have he : k-1 = (k-2)+1 := by omega
  simpa [he, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h

end FaulhaberH2

namespace FaulhaberH2
/-- Pascal recursion, matching Mathlib's Nat.choose. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => binom n k + binom n (k+1)

private theorem marked (n k : Nat) :
    (n+1)*binom n k = (k+1)*binom (n+1) (k+1) := by
  induction n generalizing k with
  | zero => cases k <;> simp [binom]
  | succ n ih =>
    cases k with
    | zero =>
      have h := ih 0
      simp [binom] at h ⊢
      omega
    | succ k =>
      change (n+2)*binom (n+1) (k+1) =
        (k+2)*(binom (n+1) (k+1) + binom (n+1) (k+2))
      rw [Nat.mul_add, Nat.succ_mul (k+1), ← ih k, ← ih (k+1),
          Nat.succ_mul (n+1), show binom (n+1) (k+1) = binom n k + binom n (k+1) from rfl,
          Nat.mul_add]
      omega

/-- The entire weighted binomial coefficient congruence for k≥4. -/
theorem highCoefficient {s Δ k : Nat} (hk : 4 ≤ k) (hΔ : 2^s ∣ Δ)
    (j : Nat) : (2^(k-1)*binom (Δ+j) k) % 2^(s+1) =
      (2^(k-1)*binom j k) % 2^(s+1) := by
  suffices h : ∀ i ≤ k, (2^(k-1)*binom (Δ+j) i) % 2^(s+1) =
      (2^(k-1)*binom j i) % 2^(s+1) by exact h k (Nat.le_refl _)
  induction j with
  | zero =>
    intro i hik
    cases i with
    | zero => simp [binom]
    | succ i =>
      cases Δ with
      | zero => rfl
      | succ d =>
        have h := vandermondeTail hk (Nat.zero_lt_succ i) hik hΔ (marked d i).symm
        simpa [binom] using Nat.mod_eq_zero_of_dvd h
  | succ j ih =>
    intro i hik
    cases i with
    | zero => simp [binom]
    | succ i =>
      change (2^(k-1)*(binom (Δ+j) i + binom (Δ+j) (i+1))) % 2^(s+1) =
        (2^(k-1)*(binom j i + binom j (i+1))) % 2^(s+1)
      rw [Nat.mul_add, Nat.mul_add, Nat.add_mod, ih i (by omega), ih (i+1) hik,
          ← Nat.add_mod]

end FaulhaberH2
end

section
namespace FaulhaberH2

theorem binom_eq_natChoose (n k : Nat) : binom n k = Nat.choose n k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      change binom n k + binom n (k+1) = Nat.choose n k + Nat.choose n (k+1)
      rw [ih k, ih (k+1)]

theorem highCoefficient_natChoose {s Δ k : Nat} (hk : 4 ≤ k) (hΔ : 2^s ∣ Δ)
    (j : Nat) : (2^(k-1)*Nat.choose (Δ+j) k) % 2^(s+1) =
      (2^(k-1)*Nat.choose j k) % 2^(s+1) := by
  simpa only [binom_eq_natChoose] using highCoefficient hk hΔ j


end FaulhaberH2
end

section
namespace FaulhaberH2
variable {R : Type*} [CommRing R]

/-- For any commutative ring, even difference gains one factor of 2 per squaring.
No assumption that 2 is a non-zero-divisor, nor that x or y are units. -/
theorem dyadic_pow_lift {x y : R} (h : (2:R) ∣ x-y) (s : ℕ) :
    (2:R)^(s+1) ∣ x^(2^s) - y^(2^s) := by
  induction s with
  | zero => simpa using h
  | succ s ih =>
    let a := x^(2^s)
    let b := y^(2^s)
    change (2:R)^(s+1) ∣ a-b at ih
    have hab : (2:R) ∣ a-b := (dvd_pow_self (2:R) (Nat.succ_ne_zero s)).trans ih
    obtain ⟨t, ht⟩ := hab
    have hs : (2:R) ∣ a+b := by
      refine ⟨t+b, ?_⟩
      rw [mul_add, ← ht, two_mul, ← add_assoc, sub_add_cancel]
    rw [Nat.pow_succ 2 s, pow_mul, pow_mul, sq_sub_sq]
    change (2:R)^((s+1)+1) ∣ (a+b)*(a-b)
    rw [pow_succ, mul_comm (a+b)]
    exact mul_dvd_mul ih hs

/-- Congruence x ≡ 1 (mod 2) lifts to x^(2^s) ≡ 1 (mod 2^(s+1)). -/
theorem dyadic_pow_lift_one {x : R} (h : (2:R) ∣ x-1) (s : ℕ) :
    (2:R)^(s+1) ∣ x^(2^s)-1 := by
  simpa using dyadic_pow_lift h s

/-- If an odd period divides 2^s*u, it already divides u. -/
theorem remove_dyadic_from_period {d s u : ℕ} (ho : d.Coprime 2)
    (hd : d ∣ 2^s * u) : d ∣ u :=
  (ho.pow_right s).dvd_of_dvd_mul_left hd


end FaulhaberH2
end

section
namespace FaulhaberH2
variable {M : Type*} [Monoid M]

private theorem pow_remainder_eq (w : M) {m n : ℕ} (h : w^m = 1) :
    w^(n%m) = w^n := by
  calc
    w^(n%m) = w^(n%m + m*(n/m)) := by rw [pow_add, pow_mul, h, one_pow, mul_one]
    _ = w^n := by rw [Nat.mod_add_div]

/-- Euclid on exponents, no invertibility or finite order assumption. -/
theorem pow_gcd_of_two_periods (w : M) (a b : ℕ) (ha : w^a = 1) (hb : w^b = 1) :
    w^(a.gcd b) = 1 := by
  revert ha hb
  induction a, b using Nat.gcd.induction with
  | H0 n => intro _ hn; simpa using hn
  | H1 m n _ ih =>
    intro hm hn
    rw [Nat.gcd_rec]
    exact ih ((pow_remainder_eq w hm).trans hn) hm

/-- The exact odd-part result used for w=(y+1)/y in the residue algebra.
Even w need not be assumed a unit; any element of a monoid suffices. -/
theorem oddPart_period (w : M) {a s u : ℕ} (odd : a.Coprime 2)
    (ha : w^a = 1) (hb : w^(a + 2^s*u) = 1) : w^u = 1 := by
  rw [pow_add, ha, one_mul] at hb
  let d := a.gcd (2^s*u)
  have hd : w^d = 1 := pow_gcd_of_two_periods w _ _ ha hb
  have ho : d.Coprime 2 := odd.coprime_dvd_left (Nat.gcd_dvd_left _ _)
  obtain ⟨k,hk⟩ := remove_dyadic_from_period ho (Nat.gcd_dvd_right _ _)
  rw [hk, pow_mul, hd, one_pow]

end FaulhaberH2

namespace FaulhaberH2

/-- Use in the group of units of the algebra reduced modulo 2. -/
theorem oddPart_equal {G : Type*} [CommGroup G] (x y : G) {a s u : ℕ}
    (odd : a.Coprime 2) (ha : x^a = y^a)
    (hb : x^(a + 2^s*u) = y^(a + 2^s*u)) : x^u = y^u := by
  have h := oddPart_period (x/y) odd (by rw [div_pow, ha, div_self'])
    (by rw [div_pow, hb, div_self'])
  rwa [div_pow, div_eq_one] at h

end FaulhaberH2
end

section
namespace FaulhaberH2

theorem lowChooseOne (j Δ : ℕ) : (j+Δ).choose 1 = j.choose 1 + Δ := by
  simp

/-- Exact, division-free formula for the change in twice the second coefficient. -/
theorem lowChooseTwo {j : ℕ} (hj : 0 < j) (Δ : ℕ) :
    2*(j+Δ).choose 2 = 2*j.choose 2 + Δ*(2*j+Δ-1) := by
  induction Δ with
  | zero => simp
  | succ d ih =>
    change 2*((j+d)+1).choose (1+1) = 2*j.choose 2 + (d+1)*(2*j+(d+1)-1)
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.mul_add, ih]
    have ht : 2*j+(d+1)-1 = (2*j+d-1)+1 := by omega
    rw [ht, Nat.succ_mul d, Nat.mul_succ d]
    omega

/-- Multiplying a multiple of 2^s by any odd coefficient changes nothing mod 2^(s+1). -/
theorem mulOddModDyadic {s Δ q : ℕ} (hΔ : 2^s ∣ Δ) (hq : q%2 = 1) :
    (Δ*q)%2^(s+1) = Δ%2^(s+1) := by
  obtain ⟨b, hb⟩ := hΔ
  obtain ⟨t, ht⟩ : ∃ t : ℕ, q = 2*t+1 := ⟨q/2, by omega⟩
  have h : Δ*q = Δ + 2^(s+1)*(b*t) := by
    rw [ht,hb,Nat.mul_add,Nat.mul_one,Nat.pow_succ]
    ac_rfl
  rw [h,Nat.add_mul_mod_self_left]

/-- With even Δ, the exact low coefficient shift reduces to just Δ. -/
theorem lowChooseTwo_mod {s j Δ : ℕ} (hj : 0 < j)
    (evenΔ : Δ%2 = 0) (hΔ : 2^s ∣ Δ) :
    (2*(j+Δ).choose 2)%2^(s+1) = (2*j.choose 2 + Δ)%2^(s+1) := by
  rw [lowChooseTwo hj, Nat.add_mod, mulOddModDyadic hΔ (by omega), ← Nat.add_mod]

end FaulhaberH2
end

section
open scoped BigOperators

namespace FaulhaberH2
variable {R : Type*} [CommRing R]

/-- An equality of natural-number residues implies divisibility of the difference
after casting into any commutative ring. The ring need not contain ℤ injectively. -/
theorem dvd_sub_natCast_of_mod_eq {a b m : ℕ} (h : a%m = b%m) :
    (m:R) ∣ (a:R)-(b:R) := by
  have ha := congrArg (fun n : ℕ => (n:R)) (Nat.mod_add_div a m)
  have hb := congrArg (fun n : ℕ => (n:R)) (Nat.mod_add_div b m)
  simp only [Nat.cast_add, Nat.cast_mul] at ha hb
  refine ⟨((a/m : ℕ):R)-((b/m : ℕ):R), ?_⟩
  calc
    (a:R)-(b:R) = (((a%m : ℕ):R) + (m:R)*((a/m : ℕ):R)) -
        (((b%m : ℕ):R) + (m:R)*((b/m : ℕ):R)) := by rw [ha,hb]
    _ = (m:R)*(((a/m : ℕ):R)-((b/m : ℕ):R)) := by
      rw [h, add_sub_add_left_eq_sub, mul_sub]

/-- The only nonzero residue coefficients after taking the difference. -/
def lowDelta (Δ : ℕ) (t : R) : ℕ → R
  | 1 => -(Δ:R)
  | 2 => (Δ:R)*t
  | _ => 0

/-- Coefficientwise reduction, with t=1/3 for Bernoulli coefficients. No
localization is needed for the implication: the coefficient hypotheses suffice. -/
theorem coefficientShift {s j Δ : ℕ} (hj : 0 < j)
    (hΔ : 2^s ∣ Δ) (heven : Δ%2=0)
    (c : ℕ → R) (t : R) (hc1 : c 1 = -1) (hc2 : c 2 = 2*t)
    (hc3 : c 3 = 0) (hhigh : ∀ k, 4 ≤ k → (2:R)^(k-1) ∣ c k) (k : ℕ) :
    (2:R)^(s+1) ∣ c k * (((j+Δ).choose k:R)-(j.choose k:R)) - lowDelta Δ t k := by
  rcases k with _ | _ | _ | _ | k
  · simp [lowDelta]
  · simp [Nat.cast_add, lowDelta, hc1]
  · have h := dvd_sub_natCast_of_mod_eq (R := R) (lowChooseTwo_mod hj heven hΔ)
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at h
    rw [hc2, show lowDelta Δ t 2 = (Δ:R)*t from rfl]
    convert dvd_mul_of_dvd_left h t using 1
    rw [sub_mul, add_mul, ← sub_sub, ← sub_mul, ← mul_sub]
    simp only [mul_assoc]; rw [mul_comm t]
  · simp [hc3, lowDelta]
  · have hk : 4 ≤ k+1+1+1+1 := by omega
    have h := dvd_sub_natCast_of_mod_eq (R := R) (highCoefficient_natChoose hk hΔ j)
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.add_comm Δ j, ← mul_sub] at h
    obtain ⟨a,ha⟩ := hhigh (k+1+1+1+1) hk
    rw [ha, show lowDelta Δ t (k+1+1+1+1) = 0 from rfl, sub_zero, mul_assoc,
      mul_comm a, ← mul_assoc]
    exact dvd_mul_of_dvd_left h a

/-- Finite-sum version. The weights can be arbitrary (including evaluations at powers of a unit). -/
theorem coefficientSumShift {s j Δ : ℕ} (hj : 0 < j)
    (hΔ : 2^s ∣ Δ) (heven : Δ%2=0)
    (c w : ℕ → R) (t : R) (hc1 : c 1 = -1) (hc2 : c 2 = 2*t)
    (hc3 : c 3 = 0) (hhigh : ∀ k, 4 ≤ k → (2:R)^(k-1) ∣ c k) (S : Finset ℕ) :
    (2:R)^(s+1) ∣
      ((∑ k ∈ S, w k * c k * ((j+Δ).choose k:R)) -
       (∑ k ∈ S, w k * c k * (j.choose k:R))) -
       (∑ k ∈ S, w k * lowDelta Δ t k) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro k _
  rw [← mul_sub, mul_assoc, ← mul_sub]
  exact dvd_mul_of_dvd_right (coefficientShift hj hΔ heven c t hc1 hc2 hc3 hhigh k) (w k)

end FaulhaberH2

namespace FaulhaberH2
variable {R : Type*} [CommRing R]

/-- For a range containing both 1 and 2, the residual has exactly two summands. -/
theorem lowDelta_range (N Δ : ℕ) (hN : 3 ≤ N) (t : R) (w : ℕ → R) :
    (∑ k ∈ Finset.range N, w k * lowDelta Δ t k) =
      w 1 * (-(Δ:R)) + w 2 * ((Δ:R)*t) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, N = n+1+1+1 := ⟨N-3, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
  simp [lowDelta, add_comm (w 2 * ((Δ:R)*t))]

/-- Allow the shifted sum to have a different scalar factor congruent to A. -/
theorem coefficientSumScaleShift {s j Δ N : ℕ} (hj : 0 < j) (hN : 3 ≤ N)
    (hΔ : 2^s ∣ Δ) (heven : Δ%2=0)
    (c w : ℕ → R) (t a A : R) (hc1 : c 1 = -1) (hc2 : c 2 = 2*t)
    (hc3 : c 3 = 0) (hhigh : ∀ k, 4 ≤ k → (2:R)^(k-1) ∣ c k)
    (ha : (2:R)^(s+1) ∣ a-A) :
    (2:R)^(s+1) ∣
      (a * (∑ k ∈ Finset.range N, w k * c k * ((j+Δ).choose k:R)) -
       A * (∑ k ∈ Finset.range N, w k * c k * (j.choose k:R))) -
       A * (w 1 * (-(Δ:R)) + w 2 * ((Δ:R)*t)) := by
  let D : R := ∑ k ∈ Finset.range N, w k * c k * ((j+Δ).choose k:R)
  let B : R := ∑ k ∈ Finset.range N, w k * c k * (j.choose k:R)
  let C := w 1 * (-(Δ:R)) + w 2 * ((Δ:R)*t)
  change (2:R)^(s+1) ∣ a*D - A*B - A*C
  have h : (2:R)^(s+1) ∣ D-B-C := by
    simpa only [D,B,C,lowDelta_range N Δ hN] using
      coefficientSumShift hj hΔ heven c w t hc1 hc2 hc3 hhigh (Finset.range N)
  have hh := dvd_add (dvd_mul_of_dvd_left ha D) (dvd_mul_of_dvd_right h A)
  convert hh using 1
  symm
  calc
    (a-A)*D + A*(D-B-C) = (a*D - A*D) + (A*D - (A*B + A*C)) := by
      simp only [sub_mul, mul_sub, mul_add, ← sub_add_eq_sub_sub]
    _ = a*D - A*B - A*C := by
      rw [← add_sub_assoc, sub_add_cancel, sub_add_eq_sub_sub]

/-- A single unit's shifted expansion. Integer powers make the uniform weight
usable even beyond the smaller binomial row, where its binomial coefficients are zero. -/
theorem unitCoeffSumShift {s j Δ N : ℕ} (hj : 0 < j) (hN : 3 ≤ N)
    (hΔ : 2^s ∣ Δ) (heven : Δ%2=0)
    (c : ℕ → R) (t A : R) (z : Rˣ) (hc1 : c 1 = -1) (hc2 : c 2 = 2*t)
    (hc3 : c 3 = 0) (hhigh : ∀ k, 4 ≤ k → (2:R)^(k-1) ∣ c k)
    (ha : (2:R)^(s+1) ∣ (z:R)^Δ-A) :
    (2:R)^(s+1) ∣
      ((∑ k ∈ Finset.range N, ((z^((↑(j+Δ):ℤ)-(k:ℤ)):Rˣ):R) * c k * ((j+Δ).choose k:R)) -
       A * (∑ k ∈ Finset.range N, ((z^((j:ℤ)-(k:ℤ)):Rˣ):R) * c k * (j.choose k:R))) -
       A * (((z^((j:ℤ)-1):Rˣ):R) * (-(Δ:R)) + ((z^((j:ℤ)-2):Rˣ):R) * ((Δ:R)*t)) := by
  let w := fun k : ℕ => ((z^((j:ℤ)-(k:ℤ)):Rˣ):R)
  have h := coefficientSumScaleShift hj hN hΔ heven c w t ((z:R)^Δ) A hc1 hc2 hc3 hhigh ha
  have hpow (k : ℕ) : ((z^((↑(j+Δ):ℤ)-(k:ℤ)):Rˣ):R) = (z:R)^Δ * w k := by
    rw [show (↑(j+Δ):ℤ) - (k:ℤ) = (Δ:ℤ) + ((j:ℤ)-(k:ℤ)) by omega,
      zpow_add, Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val]
  simp only [hpow, mul_assoc, ← Finset.mul_sum]
  simpa only [w,mul_assoc, show ((1:ℕ):ℤ)=1 from rfl, show ((2:ℕ):ℤ)=2 from rfl] using h

end FaulhaberH2

namespace FaulhaberH2
variable {R : Type*} [CommRing R]

/-- Zero extension and the conversion of the contributing exponents are exact. -/
theorem coeffSum_zpow_eq_natPow (z : Rˣ) (c : ℕ → R) {n N : ℕ} (hN : n+1 ≤ N) :
    (∑ k ∈ Finset.range N, ((z^((n:ℤ)-(k:ℤ)):Rˣ):R) * c k * (n.choose k:R)) =
    (∑ k ∈ Finset.range (n+1), (z:R)^(n-k) * c k * (n.choose k:R)) := by
  calc
    _ = ∑ k ∈ Finset.range (n+1), ((z^((n:ℤ)-(k:ℤ)):Rˣ):R) * c k * (n.choose k:R) := by
      symm
      apply Finset.sum_subset (Finset.range_mono hN)
      intro k _ h
      have hk : n < k := by simp only [Finset.mem_range] at h; omega
      simp [Nat.choose_eq_zero_of_lt hk]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      simp only [Finset.mem_range] at hk
      rw [← show (↑(n-k):ℤ) = (n:ℤ)-(k:ℤ) by omega, zpow_natCast, Units.val_pow_eq_pow_val]

/-- The complete finite-sum congruence in the original (nonnegative exponents) form. -/
theorem naturalCoeffSumShift {s j Δ : ℕ} (hj : 2 ≤ j)
    (hΔ : 2^s ∣ Δ) (heven : Δ%2=0)
    (c : ℕ → R) (t A : R) (z : Rˣ) (hc1 : c 1 = -1) (hc2 : c 2 = 2*t)
    (hc3 : c 3 = 0) (hhigh : ∀ k, 4 ≤ k → (2:R)^(k-1) ∣ c k)
    (ha : (2:R)^(s+1) ∣ (z:R)^Δ-A) :
    (2:R)^(s+1) ∣
      ((∑ k ∈ Finset.range (j+Δ+1), (z:R)^(j+Δ-k) * c k * ((j+Δ).choose k:R)) -
       A * (∑ k ∈ Finset.range (j+1), (z:R)^(j-k) * c k * (j.choose k:R))) -
       A * ((z:R)^(j-1) * (-(Δ:R)) + (z:R)^(j-2) * ((Δ:R)*t)) := by
  have h := unitCoeffSumShift (j := j) (N := j+Δ+1) (by omega) (by omega)
      hΔ heven c t A z hc1 hc2 hc3 hhigh ha
  rw [coeffSum_zpow_eq_natPow z c (n:=j+Δ) (Nat.le_refl _),
      coeffSum_zpow_eq_natPow z c (n:=j) (by omega)] at h
  rw [← show (↑(j-1):ℤ) = (j:ℤ)-1 by omega,
      ← show (↑(j-2):ℤ) = (j:ℤ)-2 by omega,
      zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val] at h
  exact h

end FaulhaberH2
end

section
noncomputable section

open Polynomial Finset

namespace H2Bernoulli

private def halfDiff (n : ℕ) : ℚ[X] :=
  C ((2 : ℚ)^n) *
    ((Polynomial.bernoulli n).comp (C (1/2) * X) +
      (Polynomial.bernoulli n).comp (C (1/2) * (1+X))) -
    C 2 * Polynomial.bernoulli n

private lemma halfDiff_eval_shift (n : ℕ) (x : ℚ) :
    (halfDiff n).eval (1+x) = (halfDiff n).eval x := by
  cases n with
  | zero => simp [halfDiff]
  | succ n =>
    simp only [halfDiff, eval_sub, eval_mul, eval_C, eval_add, eval_comp, eval_X, eval_one]
    rw [show (1/2:ℚ)*(1+(1+x)) = 1+(1/2)*x by ring,
      bernoulli_eval_one_add (n+1) ((1/2)*x), bernoulli_eval_one_add (n+1) x,
      Nat.add_sub_cancel]
    have hpow : (2:ℚ)^(n+1) * ((1/2:ℚ)*x)^n = 2*x^n := by
      rw [pow_succ, mul_pow, show (1/2:ℚ) = (2:ℚ)⁻¹ by norm_num, inv_pow]
      field_simp
    linear_combination ((n+1:ℕ):ℚ) * hpow

private lemma halfDiff_constant (n : ℕ) : halfDiff n = C ((halfDiff n).eval 0) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono
  intro x hx
  obtain ⟨k, rfl⟩ := hx
  simp only [Set.mem_ofPred_eq, eval_C]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, add_comm (k:ℚ) 1, halfDiff_eval_shift, ih]

private lemma halfDiff_derivative (n : ℕ) :
    (halfDiff (n+1)).derivative = (n+1:ℚ[X]) * halfDiff n := by
  simp only [halfDiff, derivative_sub, derivative_C_mul, derivative_add, derivative_comp,
    derivative_bernoulli_add_one, derivative_X, derivative_one, zero_add,
    mul_comp, one_comp, natCast_comp, add_comp, mul_one, pow_succ]
  have hc : C ((2:ℚ)^n * 2) * C (1/2) = C ((2:ℚ)^n) := by
    rw [← map_mul]
    congr 1
    ring
  linear_combination ((n+1:ℚ[X]) *
    ((Polynomial.bernoulli n).comp (C (1/2) * X) +
      (Polynomial.bernoulli n).comp (C (1/2) * (1+X)))) * hc

theorem bernoulli_duplication (n : ℕ) :
    C (2 : ℚ) * Polynomial.bernoulli n =
    C ((2 : ℚ)^n) *
      ((Polynomial.bernoulli n).comp (C (1/2) * X) +
        (Polynomial.bernoulli n).comp (C (1/2) * (1+X))) := by
  have h := halfDiff_derivative n
  rw [halfDiff_constant (n+1), derivative_C] at h
  have hn : (n+1 : ℚ[X]) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rcases mul_eq_zero.mp h.symm with hn' | hz
  · exact False.elim (hn hn')
  · exact (sub_eq_zero.mp hz).symm


end H2Bernoulli
end

section
noncomputable section

open Polynomial Finset

namespace H2Bernoulli

/-- Each half of the duplication identity, expanded without a denominator. -/
theorem bernoulli_scaled_half (n : ℕ) (p : ℚ[X]) :
    C ((2 : ℚ)^n) * (Polynomial.bernoulli n).comp (C (1/2) * p) =
      ∑ k ∈ range (n+1),
        C ((2 : ℚ)^k * _root_.bernoulli k * (n.choose k : ℚ)) * p^(n-k) := by
  rw [Polynomial.bernoulli, Polynomial.sum_comp, mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← map_pow]
  simp only [← mul_assoc, ← map_mul]
  suffices h : (2:ℚ)^n * _root_.bernoulli k * (n.choose k : ℚ) * (1/2)^(n-k) =
      (2:ℚ)^k * _root_.bernoulli k * (n.choose k : ℚ) by rw [h]
  have kn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hpow : (2:ℚ)^n * (1/2)^(n-k) = 2^k := by
    nth_rw 1 [← Nat.sub_add_cancel kn]
    rw [pow_add, show (1/2:ℚ) = (2:ℚ)⁻¹ by norm_num, inv_pow]
    field_simp
  linear_combination (_root_.bernoulli k * (n.choose k : ℚ)) * hpow

/-- Denominator-free finite polynomial duplication, in the form used by H2. -/
theorem bernoulli_duplication_sum (n : ℕ) :
    C (2 : ℚ) * Polynomial.bernoulli n =
      (∑ k ∈ range (n+1),
        C ((2 : ℚ)^k * _root_.bernoulli k * (n.choose k : ℚ)) * X^(n-k)) +
      ∑ k ∈ range (n+1),
        C ((2 : ℚ)^k * _root_.bernoulli k * (n.choose k : ℚ)) * (1+X)^(n-k) := by
  rw [bernoulli_duplication, mul_add, bernoulli_scaled_half, bernoulli_scaled_half]

/-- Evaluating the finite duplication in any commutative rational algebra. -/
theorem bernoulli_duplication_aeval (n : ℕ) {A : Type*} [CommRing A] [Algebra ℚ A] (y : A) :
    algebraMap ℚ A 2 * aeval y (Polynomial.bernoulli n) =
      (∑ k ∈ range (n+1),
        algebraMap ℚ A ((2 : ℚ)^k * _root_.bernoulli k * (n.choose k : ℚ)) * y^(n-k)) +
      ∑ k ∈ range (n+1),
        algebraMap ℚ A ((2 : ℚ)^k * _root_.bernoulli k * (n.choose k : ℚ)) * (1+y)^(n-k) := by
  simpa only [map_mul, map_add, map_pow, map_sum, aeval_C, aeval_X, map_one]
    using congrArg (fun p : ℚ[X] => aeval y p) (bernoulli_duplication_sum n)


end H2Bernoulli
end

section
noncomputable section

open Polynomial Finset

namespace H2Bernoulli

/-- Duplication at zero gives a denominator-free rational Bernoulli recurrence. -/
theorem scaledBernoulli_recurrence (n : ℕ) :
    (1-(2:ℚ)^n) * (2*_root_.bernoulli n) =
      ∑ k ∈ range n, (2:ℚ)^k * _root_.bernoulli k * (n.choose k : ℚ) := by
  have h := congrArg (Polynomial.eval 0) (bernoulli_duplication_sum n)
  simp only [eval_mul, eval_C, bernoulli_eval_zero, eval_add, eval_finsetSum, eval_pow, eval_X,
    eval_one, add_zero, one_pow, mul_one] at h
  rw [sum_range_succ _ n, sum_range_succ _ n] at h
  have hz : (∑ k ∈ range n,
      (2:ℚ)^k * _root_.bernoulli k * (n.choose k : ℚ) * 0^(n-k)) = 0 := by
    refine sum_eq_zero fun k hk => ?_
    rw [zero_pow (Nat.sub_ne_zero_of_lt (mem_range.mp hk)), mul_zero]
  rw [hz] at h
  simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, zero_add] at h
  linear_combination h


end H2Bernoulli
end

section
noncomputable section

open Finset

namespace H2Bernoulli

/-- The prime (2) of the integers. -/
def twoPrime : Ideal ℤ := Ideal.span ({(2:ℤ)} : Set ℤ)

instance : twoPrime.IsPrime := by
  unfold twoPrime
  exact (Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).mpr
    (Nat.prime_iff_prime_int.mp Nat.prime_two)

/-- Rationals with odd denominator, represented by localization. -/
abbrev TwoLocal := Localization.AtPrime twoPrime

theorem twoPrime_compl (z : ℤ) : z ∈ twoPrime.primeCompl ↔ ¬ (2 : ℤ) ∣ z := by
  rw [Ideal.mem_primeCompl_iff, twoPrime, Ideal.mem_span_singleton]

private theorem rat_units (s : twoPrime.primeCompl) :
    IsUnit (Int.castRingHom ℚ s) := by
  apply isUnit_iff_ne_zero.mpr
  intro h
  apply (twoPrime_compl s).mp s.property
  change ((s : ℤ) : ℚ) = 0 at h
  have hz : (s : ℤ) = 0 := by exact_mod_cast h
  rw [hz]
  exact dvd_zero _

private theorem res_units (s : twoPrime.primeCompl) :
    IsUnit (Int.castRingHom (ZMod 2) s) := by
  apply isUnit_iff_ne_zero.mpr
  intro h
  exact (twoPrime_compl s).mp s.property ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)

/-- The canonical embedding in the rationals. -/
def twoToRat : TwoLocal →+* ℚ := IsLocalization.lift (M := twoPrime.primeCompl) rat_units

/-- The residue modulo 2. -/
def twoResidue : TwoLocal →+* ZMod 2 := IsLocalization.lift (M := twoPrime.primeCompl) res_units

instance : Algebra TwoLocal ℚ := twoToRat.toAlgebra

instance twoScalarTower :
    @IsScalarTower ℤ TwoLocal ℚ
      (Algebra.toSMul (R := ℤ) (A := TwoLocal))
      (Algebra.toSMul (R := TwoLocal) (A := ℚ))
      (Algebra.toSMul (R := ℤ) (A := ℚ)) :=
  IsScalarTower.of_algebraMap_eq fun x => (IsLocalization.lift_eq rat_units x).symm

instance : IsFractionRing TwoLocal ℚ :=
  IsFractionRing.isFractionRing_of_isDomain_of_isLocalization twoPrime.primeCompl TwoLocal ℚ

theorem twoToRat_injective : Function.Injective twoToRat :=
  IsFractionRing.injective TwoLocal ℚ

instance : IsDiscreteValuationRing TwoLocal :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ (P := twoPrime)
    (by exact Ideal.span_singleton_eq_bot.not.mpr (by norm_num : (2:ℤ) ≠ 0)) TwoLocal

@[simp] theorem twoToRat_intCast (z : ℤ) : twoToRat (z : TwoLocal) = (z : ℚ) :=
  map_intCast _ _

@[simp] theorem twoResidue_intCast (z : ℤ) : twoResidue (z : TwoLocal) = (z : ZMod 2) :=
  map_intCast _ _

@[simp] theorem twoToRat_two : twoToRat (2 : TwoLocal) = 2 := by
  rw [map_ofNat]

@[simp] theorem twoResidue_two : twoResidue (2 : TwoLocal) = 0 := by
  rw [map_ofNat]
  decide +kernel

theorem twoResidue_ker : RingHom.ker twoResidue = Ideal.span ({(2:TwoLocal)} : Set TwoLocal) := by
  ext z
  obtain ⟨⟨a,b⟩, rfl⟩ := IsLocalization.mk'_surjective twoPrime.primeCompl (S := TwoLocal) z
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  constructor
  · intro hz
    have hn : (a : ZMod 2) = 0 := by
      simpa using (IsLocalization.lift_mk'_spec res_units a 0 b).mp hz
    obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hn
    refine ⟨IsLocalization.mk' TwoLocal c b, ?_⟩
    rw [hc]
    simpa using (IsLocalization.mul_mk'_eq_mk'_of_mul (S:=TwoLocal) 2 c b).symm
  · rintro ⟨c,hc⟩
    rw [hc, map_mul, twoResidue_two, zero_mul]

theorem twoResidue_surjective : Function.Surjective twoResidue :=
  ZMod.ringHom_surjective twoResidue

theorem twoLocal_unit_of_red_ne_zero {z : TwoLocal} (h : twoResidue z ≠ 0) : IsUnit z := by
  obtain ⟨⟨a,b⟩, rfl⟩ := IsLocalization.mk'_surjective twoPrime.primeCompl (S := TwoLocal) z
  apply (IsLocalization.AtPrime.isUnit_mk'_iff TwoLocal twoPrime a b).mpr
  apply (twoPrime_compl a).mpr
  intro ha
  apply h
  exact (IsLocalization.lift_mk'_spec res_units a 0 b).mpr (by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ha)


end H2Bernoulli
end

section
noncomputable section

open Finset

namespace H2Bernoulli

/-- Every (2 B_n) has odd denominator, proved by the rational duplication recurrence. -/
theorem bernoulli_scaled_integral (n : ℕ) :
    ∃ b : TwoLocal, twoToRat b = 2 * _root_.bernoulli n := by
  induction n using Nat.strong_induction_on with
  | h n hi =>
    by_cases hn : n = 0
    · subst n
      exact ⟨2, by simp⟩
    have hterm : ∀ k ∈ range n, (2:ℚ)^k * _root_.bernoulli k * (n.choose k : ℚ) ∈
        twoToRat.range := by
      intro k hk
      cases k with
      | zero => exact ⟨1, by simp⟩
      | succ k =>
        obtain ⟨b,hb⟩ := hi (k+1) (mem_range.mp hk)
        refine ⟨(2:TwoLocal)^k * b * ((n.choose (k+1) : ℕ) : TwoLocal), ?_⟩
        rw [map_mul, map_mul, map_pow, map_ofNat, map_natCast, hb, pow_succ]
        ring
    obtain ⟨t,ht⟩ := twoToRat.range.sum_mem hterm
    have hu : IsUnit (1 - (2 : TwoLocal)^n) := by
      apply twoLocal_unit_of_red_ne_zero
      simp [twoResidue_two, zero_pow hn]
    obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp hu
    have hvr : (1-(2:ℚ)^n) * twoToRat v = 1 := by
      simpa only [map_mul, map_sub, map_one, map_pow, map_ofNat] using congrArg twoToRat hv
    refine ⟨v*t, ?_⟩
    rw [map_mul,ht,← scaledBernoulli_recurrence n, ← mul_assoc,
      mul_comm (twoToRat v) (1-(2:ℚ)^n), hvr, one_mul]

/-- The canonical local lift of (2B_n) through the rational embedding. -/
def bernoulliScaledLocal (n : ℕ) : TwoLocal := (bernoulli_scaled_integral n).choose

@[simp] theorem twoToRat_bernoulliScaledLocal (n : ℕ) :
    twoToRat (bernoulliScaledLocal n) = 2 * _root_.bernoulli n :=
  (bernoulli_scaled_integral n).choose_spec

@[simp] theorem bernoulliScaledLocal_zero : bernoulliScaledLocal 0 = 2 := by
  apply twoToRat_injective
  simp

@[simp] theorem bernoulliScaledLocal_one : bernoulliScaledLocal 1 = -1 := by
  apply twoToRat_injective
  norm_num [_root_.bernoulli_one]

/-- The lift of (2^k B_k) used in every term of duplication. -/
def bernoulliWeightedLocal : ℕ → TwoLocal
  | 0 => 1
  | k+1 => 2^k * bernoulliScaledLocal (k+1)

@[simp] theorem twoToRat_bernoulliWeightedLocal (k : ℕ) :
    twoToRat (bernoulliWeightedLocal k) = (2:ℚ)^k * _root_.bernoulli k := by
  cases k with
  | zero => simp [bernoulliWeightedLocal]
  | succ k =>
    simp only [bernoulliWeightedLocal, map_mul, map_pow, map_ofNat, twoToRat_bernoulliScaledLocal,
      pow_succ]
    ring

@[simp] theorem twoResidue_bernoulliWeightedLocal_zero :
    twoResidue (bernoulliWeightedLocal 0) = 1 := by simp [bernoulliWeightedLocal]

@[simp] theorem twoResidue_bernoulliWeightedLocal_one :
    twoResidue (bernoulliWeightedLocal 1) = 1 := by
  simp [bernoulliWeightedLocal]

theorem twoResidue_bernoulliWeightedLocal_ge_two {k : ℕ} (hk : 2 ≤ k) :
    twoResidue (bernoulliWeightedLocal k) = 0 := by
  obtain ⟨l,rfl⟩ : ∃ l, k = l+2 := ⟨k-2, by omega⟩
  change twoResidue ((2:TwoLocal)^(l+1)*bernoulliScaledLocal (l+2)) = 0
  rw [map_mul,map_pow,twoResidue_two,zero_pow (by omega),zero_mul]

theorem bernoulliScaledLocal_recurrence (n : ℕ) :
    (1 - (2 : TwoLocal)^n) * bernoulliScaledLocal n =
      ∑ k ∈ range n, bernoulliWeightedLocal k * (n.choose k : TwoLocal) := by
  apply twoToRat_injective
  simp only [map_mul,map_sub,map_one,map_pow,map_ofNat,twoToRat_bernoulliScaledLocal,map_sum,
    twoToRat_bernoulliWeightedLocal,map_natCast]
  exact scaledBernoulli_recurrence n

/-- (2B_nmod 2 = 1-n mod 2) for (nge 2). -/
theorem twoResidue_bernoulliScaledLocal (n : ℕ) (hn : 2 ≤ n) :
    twoResidue (bernoulliScaledLocal n) = 1 - (n : ZMod 2) := by
  have h := congrArg twoResidue (bernoulliScaledLocal_recurrence n)
  simp only [map_mul,map_sub,map_one,map_pow,twoResidue_two,map_sum,map_natCast,
    zero_pow (by omega : n ≠ 0),sub_zero,one_mul] at h
  rw [h, show range n = range (2+(n-2)) by congr 1; omega, sum_range_add]
  have hz : (∑ k ∈ range (n-2),
      twoResidue (bernoulliWeightedLocal (2+k)) * (n.choose (2+k) : ZMod 2)) = 0 := by
    refine sum_eq_zero fun k _ => ?_
    rw [twoResidue_bernoulliWeightedLocal_ge_two (by omega), zero_mul]
  rw [hz,add_zero]
  simp [sum_range_succ, ZModModule.sub_eq_add, add_comm]


end H2Bernoulli
end

section
noncomputable section

open Finset Polynomial

namespace H2Bernoulli

/-- The integral polynomial lifting (2B_n(X)), defined by denominator-free duplication. -/
def bernoulliNumeratorLocal (n : ℕ) : TwoLocal[X] :=
  ∑ k ∈ range (n+1),
    C (bernoulliWeightedLocal k * (n.choose k : TwoLocal)) * (X^(n-k)+(1+X)^(n-k))

@[simp] theorem map_twoToRat_bernoulliNumeratorLocal (n : ℕ) :
    (bernoulliNumeratorLocal n).map twoToRat = C 2 * Polynomial.bernoulli n := by
  simp only [bernoulliNumeratorLocal, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_add,
    Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, Polynomial.map_one,
    map_mul twoToRat, twoToRat_bernoulliWeightedLocal, map_natCast twoToRat, mul_add,
    sum_add_distrib]
  exact (bernoulli_duplication_sum n).symm

theorem coeff_bernoulliNumeratorLocal (n i : ℕ) :
    (bernoulliNumeratorLocal n).coeff i =
      if i ≤ n then bernoulliScaledLocal (n-i) * (n.choose i : TwoLocal) else 0 := by
  apply twoToRat_injective
  rw [← Polynomial.coeff_map, map_twoToRat_bernoulliNumeratorLocal, Polynomial.coeff_C_mul,
    Polynomial.coeff_bernoulli]
  split_ifs <;> simp [mul_assoc]

/-- General mod-2 reduction of the lifted numerator; all terms with k≥2 vanish. -/
theorem map_twoResidue_bernoulliNumeratorLocal (n : ℕ) (hn : 1 ≤ n) :
    (bernoulliNumeratorLocal n).map twoResidue =
      X^n+(1+X)^n + (n : (ZMod 2)[X]) * (X^(n-1)+(1+X)^(n-1)) := by
  simp only [bernoulliNumeratorLocal, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_add,
    Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, Polynomial.map_one,
    map_mul twoResidue, map_natCast twoResidue]
  rw [show range (n+1) = range (2+(n-1)) by congr 1; omega, sum_range_add]
  have hx : (∑ k ∈ range (n-1),
      C (twoResidue (bernoulliWeightedLocal (2+k)) * (n.choose (2+k) : ZMod 2)) *
        (X^(n-(2+k))+(1+X)^(n-(2+k)))) = 0 := by
    refine sum_eq_zero fun k _ => ?_
    rw [twoResidue_bernoulliWeightedLocal_ge_two (by omega), zero_mul, map_zero, zero_mul]
  rw [hx,add_zero]
  simp [sum_range_succ, Nat.choose_one_right]

/-- At odd degrees, the mod-2 numerator is the product used in the H2 proof. -/
theorem map_twoResidue_bernoulliNumeratorLocal_odd (n : ℕ) (hn : 3 ≤ n) (ho : Odd n) :
    (bernoulliNumeratorLocal n).map twoResidue =
      X*(X+1)*((X+1)^(n-2)+X^(n-2)) := by
  have hOdd : (n : (ZMod 2)[X]) = 1 := by
    rw [← map_natCast C, ho.natCast_zmod_two, map_one]
  rw [map_twoResidue_bernoulliNumeratorLocal n (by omega),hOdd,one_mul]
  have hbig (p : (ZMod 2)[X]) : p^n=p^(n-2)*p^2 := by
    nth_rw 1 [show n = (n-2)+2 by omega]
    exact pow_add _ _ _
  have hsmall (p : (ZMod 2)[X]) : p^(n-1)=p^(n-2)*p := by
    nth_rw 1 [show n-1 = (n-2)+1 by omega]
    rw [pow_succ]
  rw [hbig X, hbig (1+X), hsmall X, hsmall (1+X)]
  have htwo : (1+X : (ZMod 2)[X]) + 1 = X := by
    rw [add_comm 1 X, add_assoc, ← two_mul (1 : (ZMod 2)[X]), ← map_ofNat C]
    have h : (2 : ZMod 2) = 0 := by decide +kernel
    simp [h]
  calc
    _ = X*(X+1)*X^(n-2) + (1+X)*((1+X)+1)*(1+X)^(n-2) := by ring
    _ = _ := by rw [htwo]; ring


end H2Bernoulli
end

section
noncomputable section

open Polynomial

namespace H2Bernoulli

abbrev RootLocal (h : TwoLocal[X]) := AdjoinRoot h
abbrev RootResidue (h : TwoLocal[X]) := AdjoinRoot (h.map twoResidue)

/-- Reduction of the monogenic quotient, induced by coefficientwise reduction. -/
def rootReduction (h : TwoLocal[X]) : RootLocal h →+* RootResidue h :=
  AdjoinRoot.map twoResidue h (h.map twoResidue) dvd_rfl

@[simp] theorem rootReduction_root (h : TwoLocal[X]) :
    rootReduction h (AdjoinRoot.root h) = AdjoinRoot.root (h.map twoResidue) := by
  simp [rootReduction]

@[simp] theorem rootReduction_of (h : TwoLocal[X]) (a : TwoLocal) :
    rootReduction h (AdjoinRoot.of h a) = AdjoinRoot.of (h.map twoResidue) (twoResidue a) := by
  simp [rootReduction]

@[simp] theorem rootReduction_mk (h p : TwoLocal[X]) :
    rootReduction h (AdjoinRoot.mk h p) = AdjoinRoot.mk (h.map twoResidue) (p.map twoResidue) := by
  rw [rootReduction, AdjoinRoot.map, AdjoinRoot.lift_mk, ← Polynomial.eval₂_map,
    ← AdjoinRoot.algebraMap_eq, ← Polynomial.aeval_def, AdjoinRoot.aeval_eq]

@[simp] theorem rootReduction_two (h : TwoLocal[X]) :
    rootReduction h (2 : RootLocal h) = 0 := by
  rw [← map_ofNat (AdjoinRoot.of h), rootReduction_of, twoResidue_two, map_zero]

theorem rootReduction_surjective (h : TwoLocal[X]) : Function.Surjective (rootReduction h) := by
  intro z
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective z
  obtain ⟨q,rfl⟩ := Polynomial.map_surjective twoResidue twoResidue_surjective p
  exact ⟨AdjoinRoot.mk h q, rootReduction_mk h q⟩

/-- The kernel of reduction is exactly the principal ideal generated by 2. -/
theorem rootReduction_ker {h : TwoLocal[X]} (hh : h.Monic) :
    RingHom.ker (rootReduction h) = Ideal.span ({(2 : RootLocal h)} : Set (RootLocal h)) := by
  ext z
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective z
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  constructor
  · intro hz
    rw [rootReduction_mk, AdjoinRoot.mk_eq_zero] at hz
    have hz' : (p %ₘ h).map twoResidue = 0 := by
      rw [Polynomial.map_modByMonic twoResidue hh, modByMonic_eq_zero_iff_dvd (hh.map _)]
      exact hz
    have hd : C (2 : TwoLocal) ∣ p %ₘ h := by
      rw [C_dvd_iff_dvd_coeff]
      intro i
      rw [← Ideal.mem_span_singleton, ← twoResidue_ker, RingHom.mem_ker, ← coeff_map, hz',
        coeff_zero]
    obtain ⟨q,hq⟩ := hd
    refine ⟨AdjoinRoot.mk h q, ?_⟩
    have hrep : AdjoinRoot.mk h (p %ₘ h) = AdjoinRoot.mk h p := by
      simpa only [AdjoinRoot.modByMonicHom_mk] using
        AdjoinRoot.mk_leftInverse hh (AdjoinRoot.mk h p)
    rw [← hrep, hq, map_mul, AdjoinRoot.mk_C, map_ofNat]
  · rintro ⟨q,hq⟩
    rw [hq,map_mul,rootReduction_two,zero_mul]

theorem rootReduction_zero_iff {h : TwoLocal[X]} (hh : h.Monic) (z : RootLocal h) :
    rootReduction h z = 0 ↔ (2 : RootLocal h) ∣ z := by
  rw [← RingHom.mem_ker, rootReduction_ker hh, Ideal.mem_span_singleton]

/-- A unit value of h at a yields a unit root-a in the monogenic quotient. -/
theorem root_sub_isUnit_of_eval_isUnit (h : TwoLocal[X]) (a : TwoLocal)
    (ha : IsUnit (h.eval a)) : IsUnit (AdjoinRoot.root h - AdjoinRoot.of h a) := by
  obtain ⟨q,hq⟩ : X - C a ∣ h - C (h.eval a) := by
    rw [dvd_iff_isRoot]
    simp [Polynomial.IsRoot]
  have he := congrArg (AdjoinRoot.mk h) hq
  simp only [map_sub, map_mul, AdjoinRoot.mk_self, AdjoinRoot.mk_C, AdjoinRoot.mk_X, zero_sub] at he
  apply isUnit_of_mul_isUnit_left (y := AdjoinRoot.mk h q)
  rw [← he]
  exact (ha.map (AdjoinRoot.of h)).neg

/-- In the residue quotient, a unit root-a forces the corresponding evaluation to be nonzero. -/
theorem eval_ne_zero_of_root_sub_isUnit (h : (ZMod 2)[X]) (a : ZMod 2)
    (ha : IsUnit (AdjoinRoot.root h - AdjoinRoot.of h a)) : h.eval a ≠ 0 := by
  intro hz
  let e : AdjoinRoot h →+* ZMod 2 := AdjoinRoot.lift (RingHom.id _) a (by simpa using hz)
  have he := (ha.map e).ne_zero
  apply he
  simp [e]

/-- Unit lifting for root minus a constant, by evaluation instead of general integral-ring theory. -/
theorem root_sub_isUnit_of_reduction_isUnit (h : TwoLocal[X]) (a : TwoLocal)
    (ha : IsUnit (AdjoinRoot.root (h.map twoResidue) -
      AdjoinRoot.of (h.map twoResidue) (twoResidue a))) :
    IsUnit (AdjoinRoot.root h - AdjoinRoot.of h a) := by
  apply root_sub_isUnit_of_eval_isUnit
  apply twoLocal_unit_of_red_ne_zero
  rw [← Polynomial.eval_map_apply]
  exact eval_ne_zero_of_root_sub_isUnit _ _ ha

theorem root_isUnit_of_reduction_isUnit (h : TwoLocal[X])
    (ha : IsUnit (AdjoinRoot.root (h.map twoResidue))) : IsUnit (AdjoinRoot.root h) := by
  simpa using root_sub_isUnit_of_reduction_isUnit h 0 (by simpa using ha)

theorem root_add_one_isUnit_of_reduction_isUnit (h : TwoLocal[X])
    (ha : IsUnit (AdjoinRoot.root (h.map twoResidue) + 1)) :
    IsUnit (AdjoinRoot.root h + 1) := by
  simpa only [map_neg, map_one, sub_neg_eq_add] using
    root_sub_isUnit_of_reduction_isUnit h (-1) (by
      simpa only [map_neg, map_one, sub_neg_eq_add] using ha)

/-- A positive-degree monic relation remains a nontrivial relation after reduction. -/
theorem rootResidue_nontrivial {h : TwoLocal[X]} (hh : h.Monic) (hd : 0 < h.natDegree) :
    Nontrivial (RootResidue h) := by
  apply AdjoinRoot.nontrivial
  rw [hh.degree_map, degree_eq_natDegree hh.ne_zero]
  exact_mod_cast hd.ne'

theorem root_sub_isUnit_of_residue_eval_ne_zero (h : TwoLocal[X]) (a : TwoLocal)
    (ha : (h.map twoResidue).eval (twoResidue a) ≠ 0) :
    IsUnit (AdjoinRoot.root h - AdjoinRoot.of h a) := by
  apply root_sub_isUnit_of_eval_isUnit
  apply twoLocal_unit_of_red_ne_zero
  rwa [← Polynomial.eval_map_apply]

/-- In a monic quotient over the 2-local ring, multiplication by any power of 2 cancels. -/
theorem root_mul_two_pow_injective {h : TwoLocal[X]} (hh : h.Monic) (s : ℕ) :
    Function.Injective (fun z : RootLocal h => (2 : RootLocal h)^s * z) := by
  let : Module.Free TwoLocal (RootLocal h) := hh.free_adjoinRoot
  have hn : (2:TwoLocal) ≠ 0 := by
    intro hz
    have he := congrArg twoToRat hz
    norm_num at he
  simpa only [Algebra.smul_def, map_pow, map_ofNat] using
    (smul_right_injective (RootLocal h) (pow_ne_zero s hn))

theorem rootReduction_eq_iff_dvd_sub {h : TwoLocal[X]} (hh : h.Monic) (z w : RootLocal h) :
    rootReduction h z = rootReduction h w ↔ (2 : RootLocal h) ∣ z - w := by
  rw [← sub_eq_zero, ← map_sub, rootReduction_zero_iff hh]

/-- An element nonzero mod 2, multiplied by (2^s), is not divisible by (2^{s+1}). -/
theorem root_not_dvd_two_pow_mul {h : TwoLocal[X]} (hh : h.Monic) (s : ℕ)
    {x : RootLocal h} (hx : rootReduction h x ≠ 0) :
    ¬ (2 : RootLocal h)^(s+1) ∣ (2 : RootLocal h)^s*x := by
  rintro ⟨y,hy⟩
  have he : (2 : RootLocal h)^s*x = (2 : RootLocal h)^s*(2*y) := by
    rw [hy,pow_succ,mul_assoc]
  apply hx
  exact (rootReduction_zero_iff hh x).mpr ⟨y,root_mul_two_pow_injective hh s he⟩


end H2Bernoulli
end

section
open Polynomial

namespace FaulhaberH2

variable {A R : Type*} [CommRing A] [CommRing R]

/-- Dividing by a linear factor with constant term -1 preserves coefficient
integrality via ascending recursion, even if leading coefficient is not a unit. -/
theorem coeff_lift_of_linear_mul {f : A →+* R} (p : R[X]) (a : A)
    (h : ∀ n, (p * (C (f a) * X - 1)).coeff n ∈ Set.range f) :
    ∀ n, p.coeff n ∈ Set.range f := by
  have heq : p * (C (f a) * X - 1) = (p * C (f a)) * X - p := by
    rw [mul_sub, mul_one, mul_assoc]
  rw [heq] at h
  intro n
  induction n with
  | zero =>
    obtain ⟨w, hw⟩ := h 0
    rw [coeff_sub, coeff_mul_X_zero, zero_sub] at hw
    exact ⟨-w, by rw [map_neg, hw, neg_neg]⟩
  | succ n ih =>
    obtain ⟨v, hv⟩ := ih
    obtain ⟨w, hw⟩ := h (n+1)
    rw [coeff_sub, coeff_mul_X, coeff_mul_C] at hw
    exact ⟨v*a-w, by rw [map_sub, map_mul, hv, hw, sub_sub_cancel]⟩

/-- If a polynomial product by a lifted monic polynomial is lifted,
remove that factor with monic division. -/
theorem exists_lift_of_monic_mul {f : A →+* R} {q : A[X]}
    (hq : q.Monic) {p : R[X]} {z : A[X]} (hz : z.map f = q.map f * p) :
    ∃ p' : A[X], p'.map f = p := by
  use z /ₘ q
  rw [map_divByMonic f hq, hz, mul_divByMonic_cancel_left p (hq.map f)]

/-- Peel both a monic and a constant-unit linear factor. -/
theorem standard_factor_coeff_lift {f : A →+* R} {q : A[X]}
    (hq : q.Monic) {p : R[X]} {a : A} {z : A[X]}
    (hz : z.map f = q.map f * (p * (C (f a) * X - 1))) :
    ∃ p' : A[X], p'.map f = p := by
  obtain ⟨w, hw⟩ := exists_lift_of_monic_mul hq hz
  apply (Polynomial.mem_lifts p).mp
  apply (Polynomial.lifts_iff_coeff_lifts p).mpr
  apply coeff_lift_of_linear_mul p a
  intro n
  use w.coeff n
  rw [← Polynomial.coeff_map, hw]

end FaulhaberH2
end

section
open Polynomial

namespace FaulhaberH2

noncomputable section

/-- The obvious factors of an odd Bernoulli polynomial. The linear factor
with root 1/2 is deliberately given the integral, constant-unit form. -/
theorem standard_factor_dvd (j : ℕ) (hj : Odd j) (hmin : 1 < j) :
    (X * (X-1) * (C (2:ℚ) * X-1)) ∣ C (2:ℚ) * Polynomial.bernoulli j := by
  let p := C (2:ℚ) * Polynomial.bernoulli j
  have h0 : p.eval 0 = 0 := by simp [p, bernoulli_eq_zero_of_odd hj hmin]
  have h1 : p.eval 1 = 0 := by simp [p, bernoulli'_eq_zero_of_odd hj hmin]
  have hhalf : p.eval (1/2) = 0 := by
    have hs := Polynomial.bernoulli_eval_one_sub j (1/2:ℚ)
    rw [show (1:ℚ)-1/2=1/2 by norm_num, hj.neg_one_pow] at hs
    have hv : (Polynomial.bernoulli j).eval (1/2) = 0 := by
      have hz : (2:ℚ) * (Polynomial.bernoulli j).eval (1/2) = 0 := by
        rw [two_mul]
        exact add_eq_zero_iff_eq_neg.mpr (by simpa using hs)
      exact (mul_eq_zero.mp hz).resolve_left (by norm_num)
    rw [show p.eval (1/2) = 2*(Polynomial.bernoulli j).eval (1/2) by simp [p], hv, mul_zero]
  have hX : X ∣ p := by simpa using Polynomial.dvd_iff_isRoot.mpr h0
  have hX1 : X-1 ∣ p := by simpa using Polynomial.dvd_iff_isRoot.mpr h1
  have h2X1 : C (2:ℚ)*X-1 ∣ p := by
    obtain ⟨q,hq⟩ := Polynomial.dvd_iff_isRoot.mpr hhalf
    refine ⟨C (1/2:ℚ)*q, ?_⟩
    rw [hq]
    have hlin : (C (2:ℚ)*X-1)*C (1/2:ℚ) = X-C (1/2:ℚ) := by
      rw [sub_mul, one_mul, mul_right_comm (C (2:ℚ)), ← map_mul]
      norm_num
    rw [← mul_assoc, hlin]
  have hcop0 : IsCoprime (X:ℚ[X]) (X-1) := ⟨1,-1,by ring⟩
  have hcop1 : IsCoprime (X*(X-1):ℚ[X]) (C (2:ℚ)*X-1) := by
    refine ⟨-4, C (2:ℚ)*X-1, ?_⟩
    norm_num only [map_ofNat]
    ring
  exact hcop1.mul_dvd (hcop0.mul_dvd hX hX1) h2X1

theorem bernoulli_monic (j : ℕ) : (Polynomial.bernoulli j).Monic := by
  have hdeg : (Polynomial.bernoulli j).natDegree ≤ j :=
    natDegree_le_iff_coeff_eq_zero.mpr fun a ha => by
      rw [coeff_bernoulli, if_neg (not_le_of_gt ha)]
  have hcoeff : (Polynomial.bernoulli j).coeff j = 1 := by
    simp [coeff_bernoulli]
  have he := natDegree_eq_of_le_of_coeff_ne_zero hdeg (by rw [hcoeff]; exact one_ne_zero)
  rw [Monic, leadingCoeff, he, hcoeff]

theorem standard_factor_monic_quotient (j : ℕ) (hj : Odd j) (hmin : 1 < j) :
    ∃ p : ℚ[X], p.Monic ∧
      C (2:ℚ) * Polynomial.bernoulli j = (X * (X-1)) * (p * (C (2:ℚ)*X-1)) := by
  obtain ⟨p, hp⟩ := standard_factor_dvd j hj hmin
  have hlin : (C (2:ℚ)*X-1 : ℚ[X]).leadingCoeff = 2 := by
    have he : (C (2:ℚ)*X-1 : ℚ[X]) = C (2:ℚ)*(X-C (1/2:ℚ)) := by
      rw [mul_sub, ← map_mul]
      norm_num
    rw [he, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_sub_C, mul_one]
  have hmonic : (X*(X-1):ℚ[X]).Monic := by
    exact monic_X.mul (by simpa using (monic_X_sub_C (1:ℚ)))
  have hc := congrArg Polynomial.leadingCoeff hp
  simp only [leadingCoeff_mul, leadingCoeff_C, (bernoulli_monic j).leadingCoeff,
    hmonic.leadingCoeff, hlin, mul_one, one_mul] at hc
  refine ⟨p, ?_, hp.trans (by ac_rfl)⟩
  exact (mul_right_cancel₀ (by norm_num : (2:ℚ) ≠ 0) (by simpa [mul_comm] using hc.symm) : p.leadingCoeff = 1)

end
end FaulhaberH2
end

section
open Polynomial H2Bernoulli

namespace FaulhaberH2

noncomputable section

theorem exists_local_monic_residual (j : ℕ) (hj : Odd j) (hmin : 3 ≤ j) :
    ∃ p : TwoLocal[X], p.Monic ∧
      bernoulliNumeratorLocal j =
        (X * (X-1)) * (p * (C (2:TwoLocal)*X-1)) ∧
      p.map twoResidue = (X+1)^(j-2)+X^(j-2) := by
  obtain ⟨q,hqm,hq⟩ := standard_factor_monic_quotient j hj (by omega)
  have hm : (X*(X-1):TwoLocal[X]).Monic :=
    monic_X.mul (by simpa using (monic_X_sub_C (1:TwoLocal)))
  have he : (bernoulliNumeratorLocal j).map twoToRat =
      (X*(X-1):TwoLocal[X]).map twoToRat * (q * (C (twoToRat 2)*X-1)) := by
    rw [map_twoToRat_bernoulliNumeratorLocal, hq]
    simp
  obtain ⟨p,hp⟩ := standard_factor_coeff_lift hm he
  have hl : p.Monic := by
    have h := congrArg Polynomial.leadingCoeff hp
    rw [Polynomial.leadingCoeff_map_of_injective twoToRat_injective, hqm.leadingCoeff] at h
    exact twoToRat_injective (h.trans (map_one _).symm)
  have hfactor : bernoulliNumeratorLocal j =
      (X*(X-1))*(p*(C (2:TwoLocal)*X-1)) := by
    apply Polynomial.map_injective twoToRat twoToRat_injective
    rw [he]; simp only [Polynomial.map_mul, hp]
    simp
  refine ⟨p, hl, hfactor, ?_⟩
  have hred := congrArg (Polynomial.map twoResidue) hfactor
  rw [map_twoResidue_bernoulliNumeratorLocal_odd j hmin hj] at hred
  have hone : (-1 : (ZMod 2)[X])=1 := by
    rw [← Polynomial.C_1, ← map_neg]
    congr 1
  have hnorm : (Polynomial.map twoResidue : TwoLocal[X] → (ZMod 2)[X])
      ((X*(X-1))*(p*(C (2:TwoLocal)*X-1))) =
      (X*(X+1))*(p.map twoResidue) := by
    simp [sub_eq_add_neg, hone]
  rw [hnorm] at hred
  have nx : (X*(X+1):(ZMod 2)[X]) ≠ 0 := by
    apply mul_ne_zero X_ne_zero
    intro h
    have hv := congrArg (Polynomial.eval (0 : ZMod 2)) h
    simp at hv
  exact (mul_left_cancel₀ nx hred).symm

end
end FaulhaberH2
end

section
open Polynomial H2Bernoulli

namespace FaulhaberH2
noncomputable section

theorem local_dvd_of_monic_map_dvd {a b : TwoLocal[X]} (ha : a.Monic)
    (h : a.map twoToRat ∣ b.map twoToRat) : a ∣ b := by
  have hr : (b.map twoToRat) %ₘ (a.map twoToRat) = 0 :=
    (modByMonic_eq_zero_iff_dvd (ha.map _)).mpr h
  rw [← map_modByMonic twoToRat ha, ← Polynomial.map_zero twoToRat] at hr
  exact (modByMonic_eq_zero_iff_dvd ha).mp
    (Polynomial.map_injective twoToRat twoToRat_injective hr)

theorem local_monic_common_factor {p q : TwoLocal[X]} (hp : p.Monic)
    (hnc : ¬ IsCoprime (p.map twoToRat) (q.map twoToRat)) :
    ∃ h : TwoLocal[X], h.Monic ∧ 0 < h.natDegree ∧ h ∣ p ∧ h ∣ q := by
  classical
  let g : ℚ[X] := EuclideanDomain.gcd (p.map twoToRat) (q.map twoToRat)
  have gp : g ∣ p.map twoToRat := EuclideanDomain.gcd_dvd_left _ _
  have gq : g ∣ q.map twoToRat := EuclideanDomain.gcd_dvd_right _ _
  have gn : ¬ IsUnit g := fun hu => hnc (EuclideanDomain.gcd_isUnit_iff.mp hu)
  have g0 : g ≠ 0 := ne_zero_of_dvd_ne_zero (hp.map twoToRat).ne_zero gp
  obtain ⟨h, hh⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd
      (R := TwoLocal) (K := ℚ) hp (show g ∣ p.map (algebraMap TwoLocal ℚ) from gp)
  change h.map twoToRat * C g.leadingCoeff = g at hh
  have gc : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr g0
  have hm : h.Monic := by
    apply twoToRat_injective
    have hc := congrArg Polynomial.leadingCoeff hh
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_map_of_injective twoToRat_injective] at hc
    rw [map_one]
    exact mul_right_cancel₀ gc (hc.trans (one_mul _).symm)
  have ug : IsUnit (C g.leadingCoeff) := (gc.isUnit).map C
  have da : h.map twoToRat ∣ g := ⟨_, hh.symm⟩
  have nhu : ¬IsUnit h := fun hu =>
    gn (hh ▸ (hu.map (mapRingHom twoToRat)).mul ug)
  exact ⟨h,hm,hm.natDegree_pos_of_not_isUnit nhu,
    local_dvd_of_monic_map_dvd hm (da.trans gp),
    local_dvd_of_monic_map_dvd hm (da.trans gq)⟩


end
end FaulhaberH2
end

section
open Polynomial
namespace FaulhaberH2
noncomputable section

/-- Literal local copy of the public definition, used to check source alignment. -/
def pinnedFaulhaber (k : ℕ) : ℚ[X] :=
  C (((k+1 : ℕ) : ℚ)⁻¹) *
    ((Polynomial.bernoulli (k+1)).comp (X+1) -
      C ((Polynomial.bernoulli (k+1)).eval 1))

def factorTwo : ℚ[X] := C (1/6 : ℚ) * (X*(X+1)*(2*X+1))

theorem factorTwo_ne_zero : factorTwo ≠ 0 := by
  unfold factorTwo
  have hn : (2*X+1 : ℚ[X]) ≠ 0 := by
    intro h
    have hv := congrArg (Polynomial.eval (0 : ℚ)) h
    simp at hv
  have hp : (X+1 : ℚ[X]) ≠ 0 := by
    intro h
    have hv := congrArg (Polynomial.eval (0 : ℚ)) h
    simp at hv
  exact mul_ne_zero (by simp) (mul_ne_zero (mul_ne_zero X_ne_zero hp) hn)

theorem polynomial_scaled_shift {j : ℕ} {p : ℚ[X]} (hj : Odd (j+1))
    (hmin : 1 < j+1)
    (h : C (2:ℚ)*Polynomial.bernoulli (j+1) = (X*(X-1))*(p*(C (2:ℚ)*X-1))) :
    pinnedFaulhaber j / factorTwo = C (3 / (((j+1 : ℕ) : ℚ))) * p.comp (X+1) := by
  have hv : (Polynomial.bernoulli (j+1)).eval 1 = 0 := by
    simp [bernoulli'_eq_zero_of_odd hj hmin]
  have hc : C (1/2:ℚ) * C (2:ℚ) = (1:ℚ[X]) := by rw [← map_mul]; norm_num
  have hh : Polynomial.bernoulli (j+1) =
      C (1/2:ℚ) * ((X*(X-1)) * (p*(C (2:ℚ)*X-1))) := by
    rw [← h, ← mul_assoc, hc, one_mul]
  have hs : pinnedFaulhaber j = factorTwo * (C (3 / (((j+1 : ℕ) : ℚ))) * p.comp (X+1)) := by
    unfold pinnedFaulhaber factorTwo
    rw [hv, map_zero, sub_zero]
    conv_lhs => rw [hh]
    simp only [mul_comp, C_comp, sub_comp, X_comp, one_comp, map_ofNat, ofNat_comp]
    have hsc : C ((((j+1 : ℕ) : ℚ))⁻¹) * C (1/2:ℚ) =
        C (1/6:ℚ) * C (3 / (((j+1 : ℕ) : ℚ))) := by
      rw [← map_mul, ← map_mul]
      congr 1
      rw [div_eq_mul_inv]
      ring
    rw [← mul_assoc, hsc]
    ring
  rw [hs, mul_div_cancel_left₀ _ factorTwo_ne_zero]

theorem isCoprime_scaled_shift {p q : ℚ[X]} {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : IsCoprime p q) :
    IsCoprime (C a*p.comp (X+1)) (C b*q.comp (X+1)) := by
  apply (isCoprime_mul_unit_left_left ((ha.isUnit).map C) _ _).mpr
  apply (isCoprime_mul_unit_left_right ((hb.isUnit).map C) _ _).mpr
  exact h.map (Polynomial.compRingHom (X+1))

theorem pinnedFaulhaber_two : pinnedFaulhaber 2 = factorTwo := by
  unfold pinnedFaulhaber factorTwo
  rw [Polynomial.bernoulli_eval_one, Polynomial.bernoulli_def]
  have h3 : _root_.bernoulli 3 = 0 := bernoulli_eq_zero_of_odd ⟨1, by omega⟩ (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, ← C_mul_X_pow_eq_monomial]
  norm_num [Nat.choose, bernoulli'_three, _root_.bernoulli_zero, _root_.bernoulli_one,
    _root_.bernoulli_two, h3]
  have hu : (C (6:ℚ) : ℚ[X]) ≠ 0 := by simp
  apply mul_left_cancel₀ hu
  have hc (a b : ℚ) : C a * C b = C (a*b) := (map_mul C a b).symm
  simp only [mul_add, mul_neg, ← mul_assoc, hc]
  norm_num
  simp only [map_ofNat]
  ring

end
end FaulhaberH2
end

section
open Polynomial H2Bernoulli
namespace FaulhaberH2
noncomputable section

def LocalContradiction : Prop :=
    ∀ j l : ℕ, 3 ≤ j → j < l → Odd j → Odd l →
    ∀ p q h : TwoLocal[X], h.Monic → 0 < h.natDegree →
    bernoulliNumeratorLocal j = (X*(X-1))*(p*(C (2:TwoLocal)*X-1)) →
    bernoulliNumeratorLocal l = (X*(X-1))*(q*(C (2:TwoLocal)*X-1)) →
    p.map twoResidue = (X+1)^(j-2)+X^(j-2) →
    q.map twoResidue = (X+1)^(l-2)+X^(l-2) →
    h ∣ p → h ∣ q → False

theorem pinnedH2_of_localContradiction (H : LocalContradiction) :
    ∀ m n : ℕ, 2 < m → m < n → m % 2 = 0 → n % 2 = 0 →
    IsCoprime (pinnedFaulhaber m / pinnedFaulhaber 2)
      (pinnedFaulhaber n / pinnedFaulhaber 2) := by
  intro m n hm hmn hme hne
  have hmo : Odd (m+1) := ⟨m/2, by omega⟩
  have hno : Odd (n+1) := ⟨n/2, by omega⟩
  obtain ⟨p,hp,hpf,hpr⟩ := exists_local_monic_residual (m+1) hmo (by omega)
  obtain ⟨q,hq,hqf,hqr⟩ := exists_local_monic_residual (n+1) hno (by omega)
  have hcop : IsCoprime (p.map twoToRat) (q.map twoToRat) := by
    by_contra hc
    obtain ⟨h,hh,hd,hdp,hdq⟩ := local_monic_common_factor hp hc
    exact H (m+1) (n+1) (by omega) (by omega) hmo hno
      p q h hh hd hpf hqf hpr hqr hdp hdq
  have cast_factor (j : ℕ) (f : TwoLocal[X])
      (hj : bernoulliNumeratorLocal j = (X*(X-1))*(f*(C (2:TwoLocal)*X-1))) :
      C (2:ℚ)*Polynomial.bernoulli j =
        (X*(X-1))*((f.map twoToRat)*(C (2:ℚ)*X-1)) := by
    simpa [Polynomial.map_mul, Polynomial.map_sub] using
      congrArg (Polynomial.map twoToRat) hj
  rw [pinnedFaulhaber_two,
    polynomial_scaled_shift hmo (by omega) (cast_factor (m+1) p hpf),
    polynomial_scaled_shift hno (by omega) (cast_factor (n+1) q hqf)]
  apply isCoprime_scaled_shift _ _ hcop
  · exact div_ne_zero (by norm_num) (by positivity)
  · exact div_ne_zero (by norm_num) (by positivity)

end
end FaulhaberH2
end

section
open Polynomial H2Bernoulli
open scoped BigOperators

namespace FaulhaberH2

noncomputable section

/-- Integrality and residue identities of the monic nonstandard factors. -/
def IsLocalResidual (n : ℕ) (p : TwoLocal[X]) : Prop :=
  bernoulliNumeratorLocal n = (X*(X-1))*(p*(C (2:TwoLocal)*X-1)) ∧
    p.map twoResidue = (X+1)^(n-2)+X^(n-2)

private theorem charTwo_neg {S : Type*} [CommRing S] (h : (2:S)=0) (a : S) :
    -a = a := by
  rw [← add_right_inj a, add_neg_cancel, ← two_mul, h, zero_mul]

private theorem residue_two_zero (h : TwoLocal[X]) : (2:RootResidue h) = 0 := by
  simpa only [map_ofNat] using rootReduction_two h

private theorem residual_ne_zero_at_ends {h p : TwoLocal[X]} {n : ℕ}
    (hn : 3 ≤ n) (hp : IsLocalResidual n p) (hd : h ∣ p) :
    (h.map twoResidue).eval 0 ≠ 0 ∧ (h.map twoResidue).eval 1 ≠ 0 := by
  obtain ⟨q,hq⟩ := map_dvd (Polynomial.mapRingHom twoResidue) hd
  change p.map twoResidue = (h.map twoResidue)*q at hq
  rw [hp.2] at hq
  have htwo : (1:ZMod 2)+1=0 := by decide +kernel
  have nz : n-2 ≠ 0 := by omega
  have he (a : ZMod 2) := congrArg (Polynomial.eval a) hq
  constructor <;> intro hz
  · have hv := he 0
    simp [hz, zero_pow nz] at hv
  · have hv := he 1
    simp [hz, htwo, zero_pow nz] at hv

private theorem root_pow_agree {h p : TwoLocal[X]} {n : ℕ}
    (hp : IsLocalResidual n p) (hd : h ∣ p) :
    (AdjoinRoot.root (h.map twoResidue))^(n-2) =
      (AdjoinRoot.root (h.map twoResidue)+1)^(n-2) := by
  have hz : AdjoinRoot.mk (h.map twoResidue) (p.map twoResidue) = 0 :=
    AdjoinRoot.mk_eq_zero.mpr (map_dvd (Polynomial.mapRingHom twoResidue) hd)
  rw [hp.2] at hz
  simp only [map_add,map_pow,map_one,AdjoinRoot.mk_X] at hz
  calc
    _ = -((AdjoinRoot.root (h.map twoResidue)+1)^(n-2)) := by
      apply eq_neg_of_add_eq_zero_left
      rwa [add_comm]
    _ = _ := charTwo_neg (residue_two_zero h) _

private def coeffLocal (h : TwoLocal[X]) (k : ℕ) : RootLocal h :=
  AdjoinRoot.of h (bernoulliWeightedLocal k)

private theorem coeffLocal_one (h : TwoLocal[X]) : coeffLocal h 1 = -1 := by
  simp [coeffLocal,bernoulliWeightedLocal]

private theorem coeffLocal_two (h : TwoLocal[X]) :
    coeffLocal h 2 = 2 * AdjoinRoot.of h (bernoulliScaledLocal 2) := by
  simp [coeffLocal,bernoulliWeightedLocal,map_ofNat]

private theorem coeffLocal_three (h : TwoLocal[X]) : coeffLocal h 3 = 0 := by
  have hz : bernoulliWeightedLocal 3 = 0 := by
    apply twoToRat_injective
    rw [twoToRat_bernoulliWeightedLocal, bernoulli_eq_zero_of_odd (by decide) (by omega), mul_zero, map_zero]
  rw [coeffLocal,hz,map_zero]

private theorem coeffLocal_high (h : TwoLocal[X]) (k : ℕ) (hk : 4 ≤ k) :
    (2:RootLocal h)^(k-1) ∣ coeffLocal h k := by
  obtain ⟨v,rfl⟩ : ∃ v, k = v+1 := ⟨k-1, by omega⟩
  refine ⟨AdjoinRoot.of h (bernoulliScaledLocal (v+1)), ?_⟩
  simp [coeffLocal,bernoulliWeightedLocal,map_ofNat]

private def dupSum (h : TwoLocal[X]) (x : RootLocal h) (n : ℕ) : RootLocal h :=
  ∑ k ∈ Finset.range (n+1), x^(n-k)*coeffLocal h k*(n.choose k:RootLocal h)

private theorem evaluate_duplication (h : TwoLocal[X]) (n : ℕ) :
    AdjoinRoot.mk h (bernoulliNumeratorLocal n) =
      dupSum h (AdjoinRoot.root h) n + dupSum h (AdjoinRoot.root h+1) n := by
  simp only [bernoulliNumeratorLocal,dupSum,coeffLocal,map_sum,map_mul,map_add,map_pow,map_one,
    AdjoinRoot.mk_C,AdjoinRoot.mk_X,map_natCast,mul_add,Finset.sum_add_distrib,
    add_comm 1 (AdjoinRoot.root h)]
  congr 1 <;> (apply Finset.sum_congr rfl; intro k _; ac_rfl)

private theorem eval_dupSum_zero {h p : TwoLocal[X]} {n : ℕ}
    (hp : IsLocalResidual n p) (hd : h ∣ p) :
    dupSum h (AdjoinRoot.root h) n + dupSum h (AdjoinRoot.root h+1) n = 0 := by
  rw [← evaluate_duplication, hp.1]
  exact AdjoinRoot.mk_eq_zero.mpr (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _)

private theorem low_factor_residue {S : Type*} [CommRing S] (x z t : S) (k : ℕ)
    (hz : z=x+1) (htwo : (2:S)=0) (hp : x^k=z^k) :
    -(x^(k+1)+z^(k+1)) + (x^k+z^k)*t = x^k := by
  have hzsum : x+z=1 := by rw [hz,← add_assoc, ← two_mul,htwo,zero_mul,zero_add]
  have hsum : x^k+z^k=0 := by rw [← hp,← two_mul,htwo,zero_mul]
  rw [hsum,zero_mul,add_zero,pow_succ,pow_succ,← hp,← mul_add,hzsum,mul_one,charTwo_neg htwo]

end
end FaulhaberH2

namespace FaulhaberH2
noncomputable section

/-- No positive-degree monic common divisor of the integral residuals can exist.
No rational common-factor descent is used by this theorem. -/
theorem no_local_residual_common_monic {j l : ℕ} (jmin : 3 ≤ j) (jlt : j < l)
    (jo : Odd j) (lo : Odd l) {p q h : TwoLocal[X]}
    (hp : IsLocalResidual j p) (hq : IsLocalResidual l q)
    (hm : h.Monic) (hpos : 0 < h.natDegree) (hjp : h ∣ p) (hlq : h ∣ q) : False := by
  let R := RootLocal h
  let S := RootResidue h
  let f : R →+* S := rootReduction h
  let : Nontrivial S := rootResidue_nontrivial hm hpos
  obtain ⟨hzero,hone⟩ := residual_ne_zero_at_ends jmin hp hjp
  have hx : IsUnit (AdjoinRoot.root h) := by
    simpa using root_sub_isUnit_of_residue_eval_ne_zero h 0 (by simpa using hzero)
  have hv : IsUnit (AdjoinRoot.root h + 1) := by
    have he : twoResidue (-1 : TwoLocal) = 1 := by
      rw [map_neg,map_one]
      decide +kernel
    simpa only [map_neg,map_one,sub_neg_eq_add] using
      root_sub_isUnit_of_residue_eval_ne_zero h (-1) (by simpa only [he] using hone)
  let x : Rˣ := hx.unit
  let z : Rˣ := hv.unit
  have hxe : (x:R) = AdjoinRoot.root h := hx.unit_spec
  have hze : (z:R) = AdjoinRoot.root h+1 := hv.unit_spec
  have hzadd : (z:R) = (x:R)+1 := by rw [hxe,hze]
  have hSpow {n : ℕ} {g : TwoLocal[X]} (hg : IsLocalResidual n g) (hdiv : h ∣ g) :
      (f (x:R))^(n-2) = (f (z:R))^(n-2) := by
    rw [hxe,hze,map_add,map_one]
    change (rootReduction h (AdjoinRoot.root h))^(n-2) = (rootReduction h (AdjoinRoot.root h)+1)^(n-2)
    rw [rootReduction_root]
    exact root_pow_agree hg hdiv
  have hSxj := hSpow hp hjp
  have hSxl := hSpow hq hlq
  let Δ := l-j
  have hne : Δ ≠ 0 := by dsimp [Δ]; omega
  have heven : Δ % 2 = 0 := by
    have hjm := Nat.odd_iff.mp jo
    have hlm := Nat.odd_iff.mp lo
    dsimp [Δ]; omega
  obtain ⟨s,u,hu,hδ⟩ := Nat.exists_eq_two_pow_mul_odd hne
  have h0 : 2^s ∣ Δ := ⟨u,hδ⟩
  have hodd : (j-2).Coprime 2 := by
    apply Odd.coprime_two_right
    have hjm := Nat.odd_iff.mp jo
    rw [Nat.odd_iff]
    omega
  have hjl : (j-2)+2^s*u = l-2 := by rw [← hδ]; dsimp [Δ]; omega
  let xu : Sˣ := Units.map f.toMonoidHom x
  let zu : Sˣ := Units.map f.toMonoidHom z
  have heqU (n : ℕ) (hE : (f (x:R))^n = (f (z:R))^n) : xu^n = zu^n := by
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val,xu,zu,Units.coe_map]
    exact hE
  have heqPow := oddPart_equal xu zu hodd (heqU _ hSxj) (by rw [hjl]; exact heqU _ hSxl)
  have heqR : (f (z:R))^u = (f (x:R))^u := by
    have he := congrArg (fun a : Sˣ => (a:S)) heqPow
    simp only [Units.val_pow_eq_pow_val,xu,zu,Units.coe_map] at he
    exact he.symm
  have hmod : (2:R) ∣ (z:R)^u-(x:R)^u := by
    apply (rootReduction_eq_iff_dvd_sub hm _ _).mp
    simpa only [f,map_pow] using heqR
  let A : R := (x:R)^Δ
  have hlift : (2:R)^(s+1) ∣ (z:R)^Δ-A := by
    have h := dyadic_pow_lift hmod s
    change (2:R)^(s+1) ∣ (z:R)^Δ-(x:R)^Δ
    rw [hδ, Nat.mul_comm (2^s) u, pow_mul, pow_mul]
    exact h
  let t : R := AdjoinRoot.of h (bernoulliScaledLocal 2)
  let L (w : R) := A*(w^(j-1)*(-(Δ:R)) + w^(j-2)*((Δ:R)*t))
  have hstep (w : Rˣ) (hw : (2:R)^(s+1) ∣ (w:R)^Δ-A) :
      (2:R)^(s+1) ∣ dupSum h (w:R) (j+Δ) - A*dupSum h (w:R) j - L (w:R) := by
    exact naturalCoeffSumShift (by omega) h0 heven (coeffLocal h) t A w
      (coeffLocal_one h) (coeffLocal_two h) (coeffLocal_three h) (coeffLocal_high h) hw
  have hdx : (2:R)^(s+1) ∣ (x:R)^Δ-A := by simp [A]
  have h_sum := dvd_add (hstep x hdx) (hstep z hlift)
  have hvanj : dupSum h (x:R) j + dupSum h (z:R) j = 0 := by
    simpa only [hxe,hze] using eval_dupSum_zero hp hjp
  have hvanl : dupSum h (x:R) (j+Δ) + dupSum h (z:R) (j+Δ) = 0 := by
    have he : j+Δ=l := by dsimp [Δ]; omega
    simpa only [hxe,hze,he] using eval_dupSum_zero hq hlq
  have hsums :
      (dupSum h (x:R) (j+Δ) - A*dupSum h (x:R) j - L (x:R)) +
      (dupSum h (z:R) (j+Δ) - A*dupSum h (z:R) j - L (z:R)) =
      -(L (x:R)+L (z:R)) := by
    calc
      _ = (dupSum h (x:R) (j+Δ) + dupSum h (z:R) (j+Δ)) -
          A*(dupSum h (x:R) j+dupSum h (z:R) j) -
          (L (x:R)+L (z:R)) := by ring
      _ = _ := by rw [hvanj,hvanl,mul_zero,sub_zero,zero_sub]
  rw [hsums,dvd_neg] at h_sum
  let v : R := -((x:R)^(j-1) + (z:R)^(j-1)) + ((x:R)^(j-2) + (z:R)^(j-2))*t
  have hfac : L (x:R) + L (z:R) = (2:R)^s*((u:R)*A*v) := by
    calc
      _ = (Δ:R)*A*v := by dsimp [L,v]; ring
      _ = _ := by rw [hδ,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]; ring
  rw [hfac] at h_sum
  apply (root_not_dvd_two_pow_mul hm s (x := (u:R)*A*v) ?_) h_sum
  have h2 : (2:S) = 0 := residue_two_zero h
  have hu1 : f (u:R)=1 := by
    obtain ⟨k,hk⟩ := hu
    rw [map_natCast,hk,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,h2,zero_mul,zero_add]
  have hvred : f v = (f (x:R))^(j-2) := by
    dsimp only [v]
    simp only [map_add,map_mul,map_neg,map_pow]
    rw [show j-1 = (j-2)+1 by omega]
    exact low_factor_residue _ _ _ _ (by rw [hzadd,map_add,map_one]) h2 hSxj
  have hfu : IsUnit (f (x:R)) := (x.isUnit).map f
  rw [map_mul,map_mul,hu1,one_mul,hvred]
  simpa only [A,map_pow] using ((hfu.pow Δ).mul (hfu.pow (j-2))).ne_zero

end
end FaulhaberH2
end

section
open Polynomial H2Bernoulli

namespace FaulhaberH2

theorem localContradiction_checked : LocalContradiction := by
  intro j l jmin jlt jo lo p q h hm hpos pf qf pr qr dhp dhq
  exact no_local_residual_common_monic jmin jlt jo lo
    ⟨pf,pr⟩ ⟨qf,qr⟩ hm hpos dhp dhq

theorem even_even_checked :
    ∀ m n : ℕ, 2 < m → m < n → m % 2 = 0 → n % 2 = 0 →
    IsCoprime (pinnedFaulhaber m / pinnedFaulhaber 2)
      (pinnedFaulhaber n / pinnedFaulhaber 2) :=
  pinnedH2_of_localContradiction localContradiction_checked

end FaulhaberH2
end

section
open Polynomial

private lemma exists_shift_sq_eq (z : ℂ) : ∃ y : ℂ, (y + (1 / 2 : ℂ)) ^ 2 = z := by
  have hdeg : (X ^ 2 - C z : ℂ[X]).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C (by norm_num : 0 < 2) z]
    decide
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_root (X ^ 2 - C z : ℂ[X]) hdeg
  refine ⟨w - (1 / 2 : ℂ), ?_⟩
  rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at hw
  calc (w - (1 / 2 : ℂ) + (1 / 2 : ℂ)) ^ 2 = w ^ 2 := by ring
    _ = z := hw

private lemma factorTwo_eq_scaled :
    FaulhaberH2.factorTwo =
      C (1 / 3 : ℚ) * (X * (X + 1) * (X + C (1 / 2))) := by
  unfold FaulhaberH2.factorTwo
  apply Polynomial.funext
  intro x
  simp
  ring

private lemma pinnedFaulhaber_eq (k : ℕ) :
    FaulhaberH2.pinnedFaulhaber k = OMA.S_mo_490214.faulhaber k := rfl

private lemma comp_div_factorTwo {k : ℕ} {p : ℚ[X]}
    (hk : OMA.S_mo_490214.faulhaber k =
      X * (X + 1) * (X + C (1 / 2)) * p.comp ((X + C (1 / 2)) ^ 2)) :
    FaulhaberH2.pinnedFaulhaber k / FaulhaberH2.pinnedFaulhaber 2 =
      C (3 : ℚ) * p.comp ((X + C (1 / 2)) ^ 2) := by
  rw [FaulhaberH2.pinnedFaulhaber_two, pinnedFaulhaber_eq, hk, factorTwo_eq_scaled]
  have hfac : X * (X + 1) * (X + C (1 / 2)) * p.comp ((X + C (1 / 2)) ^ 2) =
      (C (1 / 3 : ℚ) * (X * (X + 1) * (X + C (1 / 2)))) *
        (C (3 : ℚ) * p.comp ((X + C (1 / 2)) ^ 2)) := by
    have hc : C (1 / 3 : ℚ) * C (3 : ℚ) = (1 : ℚ[X]) := by rw [← map_mul]; norm_num
    calc X * (X + 1) * (X + C (1 / 2)) * p.comp ((X + C (1 / 2)) ^ 2)
        = (1 : ℚ[X]) * (X * (X + 1) * (X + C (1 / 2)) * p.comp ((X + C (1 / 2)) ^ 2)) :=
          (one_mul _).symm
      _ = (C (1 / 3 : ℚ) * C (3 : ℚ)) * (X * (X + 1) * (X + C (1 / 2)) * p.comp ((X + C (1 / 2)) ^ 2)) := by
          rw [hc]
      _ = _ := by ring
  rw [hfac, ← factorTwo_eq_scaled, mul_div_cancel_left₀ _ FaulhaberH2.factorTwo_ne_zero]

theorem OMA.solution : OMA.R_mo_490214_R2.H2 := by
  intro m n hm hmn hme hne p q hp hq z
  have hcop := FaulhaberH2.even_even_checked m n hm hmn hme hne
  rw [comp_div_factorTwo hp, comp_div_factorTwo hq] at hcop
  have hunit : IsUnit (C (3 : ℚ)) := (by norm_num : (3 : ℚ) ≠ 0).isUnit.map C
  have hcop' : IsCoprime (p.comp ((X + C (1 / 2)) ^ 2)) (q.comp ((X + C (1 / 2)) ^ 2)) :=
    (isCoprime_mul_unit_left_right hunit _ _).mp ((isCoprime_mul_unit_left_left hunit _ _).mp hcop)
  obtain ⟨u, v, huv⟩ := hcop'
  obtain ⟨y, hy⟩ := exists_shift_sq_eq z
  have heval := congrArg (Polynomial.aeval y) huv
  have hshift : Polynomial.aeval y ((X + C (1 / 2 : ℚ)) ^ 2) = z := by
    simp only [map_pow, map_add, aeval_X, aeval_C, eq_ratCast]
    simpa [one_div] using hy
  by_contra hboth
  push Not at hboth
  have hpz : Polynomial.aeval y (p.comp ((X + C (1 / 2)) ^ 2)) = 0 := by
    rw [aeval_comp, hshift]; exact hboth.1
  have hqz : Polynomial.aeval y (q.comp ((X + C (1 / 2)) ^ 2)) = 0 := by
    rw [aeval_comp, hshift]; exact hboth.2
  simp only [map_add, map_mul, map_one, one_div] at heval
  rw [one_div] at hpz hqz
  rw [hpz, hqz] at heval
  norm_num at heval

end
