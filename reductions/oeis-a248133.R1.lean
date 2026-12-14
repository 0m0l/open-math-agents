import OMAStatements.S_oeis_a248133
import Mathlib

-- Reduction oeis-a248133.R1 of Zhi-Wei Sun's central trinomial divisibility question
-- Credit: @dasante78
/-!
We write q = n + m. If q is prime, reflection of the central trinomial
recurrence turns the witness test into divisibility of one of two explicit
integers depending only on n. For a squarefree q the base-p digit test at
each prime factor is necessary and sufficient. For a general q, test each
first and second prime power before attempting any lifts at larger powers.
The exceptional index 274 is handled unconditionally by the known OEIS
witness 188847. The proof certifies the two congruences modulo 379 and 499.

Attribution (Apache-2.0, lefttosolve2/open-math-agents):
* The coefficient and digit lemmas adapt @pRizz's reduction
  OeisA2426.conjecture.R1.H2.R3, which credits @marcusbuffett.
* The polynomial differentiation proof of the three-term recurrence adapts
  @wtho704's proof of oeis-a290277, published in project PR #28462.
* The computation of T(p-1) modulo p adapts @Volkopat's oeis-a179089,
  project PR #29980.
The reverse recurrence, the two candidate tests as applied to A248133,
the exceptional certificate, and their assembly below are supplied here.
-/

namespace SunTrinomial
open OMA.S_oeis_a248133 Polynomial Finset
theorem central_coeff (R : Type*) [CommSemiring R] (n : ℕ) :
    ((1 + X + X^2 : R[X])^n).coeff n = (T n : R) := by
  have expandTwo (j : ℕ) : (1 + X^2 : R[X])^j = expand R 2 ((1 + X)^j) := by simp
  rw [show (1 + X + X^2 : R[X]) = (1 + X^2) + X by ring, add_pow, finsetSum_coeff]
  simp only [coeff_mul_natCast, coeff_mul_X_pow', Nat.sub_le, if_true]
  calc
    _ = ∑ j ∈ (range (n+1)).filter (fun j => 2 ∣ j),
          (j.choose (j/2) : R) * n.choose j := by
      rw [sum_filter]
      apply sum_congr rfl
      intro j hj
      have hjn := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [Nat.sub_sub_self hjn, expandTwo, coeff_expand (by decide), coeff_one_add_X_pow]
      split_ifs <;> simp
    _ = _ := by
      unfold T
      push_cast
      refine sum_bij' (fun j _ => j/2) (fun k _ => 2*k) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        have h := mem_range.mp (mem_filter.mp hj).1
        exact mem_range.mpr (by omega)
      · intro k hk
        have h := mem_range.mp hk
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), dvd_mul_right _ _⟩
      · intro j hj
        exact Nat.mul_div_cancel' (mem_filter.mp hj).2
      · intro k _
        omega
      · intro j hj
        rw [Nat.mul_div_cancel' (mem_filter.mp hj).2, mul_comm]

/-- A Lucas congruence for one base-p digit of a central trinomial coefficient. -/
theorem central_digit_mod {p m r : ℕ} (hp : p.Prime) (hr : r < p) :
    T (p*m+r) ≡ T m * T r [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  let F : (ZMod p)[X] := 1 + X + X^2
  have hdF : F.natDegree ≤ 2 := by
    dsimp [F]
    compute_degree
  have hd : (F ^ r).natDegree ≤ 2*r := by
    exact (natDegree_pow_le_of_le r hdF).trans_eq (mul_comm r 2)
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_mul, ← central_coeff (ZMod p), ← central_coeff (ZMod p),
    ← central_coeff (ZMod p)]
  change (F^(p*m+r)).coeff (p*m+r) = (F^m).coeff m * (F^r).coeff r
  rw [pow_add, pow_mul, ← ZMod.expand_card F, ← map_pow, Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (p*m, r)]
  · rw [coeff_expand_mul' hp.pos]
  · rintro ⟨j,k⟩ hs hne
    have hsum := HasAntidiagonal.mem_antidiagonal.mp hs
    by_cases hj : p ∣ j
    · by_cases hk : k ≤ 2*r
      · have hj0 := Nat.modEq_zero_iff_dvd.mpr hj
        have hright : j+k ≡ r [MOD p] := by
          rw [hsum]
          exact Nat.ModEq.modulus_mul_add
        have hkr : k % p = r := by
          have h := (hj0.add_right k).symm.trans hright
          simpa only [Nat.zero_add, Nat.ModEq, Nat.mod_eq_of_lt hr] using h
        have hkeq : k = r := by
          by_cases hl : k < p
          · simpa only [Nat.mod_eq_of_lt hl] using hkr
          · have hh : k-p < p := by omega
            rw [Nat.mod_eq_sub_mod (by omega : p ≤ k), Nat.mod_eq_of_lt hh] at hkr
            omega
        exact (hne (Prod.ext (by omega) hkeq)).elim
      · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (lt_of_not_ge hk)), mul_zero]
    · rw [coeff_expand hp.pos, if_neg hj, zero_mul]
  · exact fun h => (h (HasAntidiagonal.mem_antidiagonal.mpr rfl)).elim

/-- The residues multiply over all base-p digits. -/
theorem digit_product_mod {p n : ℕ} (hp : p.Prime) :
    T n ≡ ((Nat.digits p n).map T).prod [MOD p] := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      simp [T]
      exact Nat.ModEq.refl _
    have hq : n/p < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.one_lt
    have hre : p*(n/p)+n%p = n := by
      simpa only [add_comm] using Nat.mod_add_div n p
    have hnmod := central_digit_mod (m := n/p) hp (Nat.mod_lt n hp.pos)
    rw [hre] at hnmod
    rw [Nat.digits_eq_cons_digits_div hp.one_lt hn, List.map_cons, List.prod_cons, mul_comm]
    exact hnmod.trans ((ih _ hq).mul_right _)

/-- The coefficient of degree n+2 in XQ' − (n+2)Q vanishes. Applying this to
Q = (X²−1)(1+X+X²)^(n+1) gives the central trinomial recurrence. -/
theorem rec_rat (n : ℕ) :
    (n+2:ℚ) * T (n+2) =
      (2*(n:ℚ)+3)*T (n+1)+3*(n+1:ℚ)*T n := by
  let P : ℚ[X] := 1 + X + X^2
  let Q : ℚ[X] := (X^2-1)*P^(n+1)
  have hp : derivative P = 1+2*X := by
    dsimp [P]
    simp [Polynomial.derivative_pow_succ]
    ring
  have hq : X * derivative Q - C (n+2 : ℚ) * Q =
      C (n+2 : ℚ)*P^(n+2) - C (2*(n:ℚ)+3)*(X*P^(n+1)) - C (3*(n+1:ℚ))*(X^2*P^n) := by
    dsimp only [Q]
    rw [Polynomial.derivative_mul, Polynomial.derivative_pow_succ, hp, Polynomial.derivative_sub,
      Polynomial.derivative_X_pow, Polynomial.derivative_one]
    simp only [map_add, map_mul, map_natCast, map_ofNat, map_one,
      Nat.reduceSub, pow_one, sub_zero, pow_succ P (n+1), pow_succ P n]
    dsimp only [P]
    ring
  have eq := congrArg (fun S : ℚ[X] => S.coeff (n+2)) hq
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_derivative,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul] at eq
  push_cast at eq
  rw [← central_coeff ℚ, ← central_coeff ℚ, ← central_coeff ℚ]
  change (n+2:ℚ)*(P^(n+2)).coeff (n+2) = _
  linear_combination -eq
theorem character_value {p : ℕ} (hp : p.Prime) : (T (p - 1) : ZMod p) =
    if (p - 1) % 3 = 0 then 1 else if (p - 1) % 3 = 1 then -1 else 0 := by
  have := Fact.mk hp
  rw [← central_coeff (ZMod p)]
  set G : (ZMod p)[X] := (1 + X + X ^ 2) ^ (p - 1) with hGdef
  have h1 : (1 + X + X ^ 2 : (ZMod p)[X]) ^ p = 1 + X ^ p + (X ^ p) ^ 2 := by
    rw [← ZMod.expand_card]; simp
  have h2 : G * (1 + X + X ^ 2) = 1 + X ^ p + (X ^ p) ^ 2 := by
    rw [hGdef, ← pow_succ, Nat.sub_add_cancel hp.one_lt.le, h1]
  have hG : G - X ^ 3 * G = 1 - X + X ^ p - X ^ p * X + X ^ (2 * p) - X ^ (2 * p) * X := by
    rw [pow_mul']
    linear_combination (1 - X) * h2
  have hc : ∀ m, m < p → G.coeff m = if m % 3 = 0 then 1 else if m % 3 = 1 then -1 else 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      have e := congrArg (fun q => Polynomial.coeff q m) hG
      simp only [coeff_sub, coeff_add, coeff_X_pow_mul', coeff_one, coeff_X,
        coeff_X_pow] at e
      have a1 : m ≠ p := by omega
      have a2 : m ≠ 2 * p := by omega
      have a3 : ¬ p ≤ m := by omega
      have a4 : ¬ 2 * p ≤ m := by omega
      simp only [a1, a2, a3, a4, if_false] at e
      rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ 3 ≤ m) with h | h | h | h
      · subst h; simp at e; simp [e]
      · subst h; simp at e; simp [e]
      · subst h; simp at e; simp [e]
      · have b1 : m ≠ 0 := by omega
        have b2 : ¬ (1 = m) := by omega
        simp only [b1, b2, h, if_false, if_true] at e
        have e2 : G.coeff m = G.coeff (m - 3) := by linear_combination e
        rw [e2, ih (m - 3) (by omega) (by omega), show (m - 3) % 3 = m % 3 by omega]
  exact hc (p - 1) (by have := hp.pos; omega)


theorem rec_nat (n : ℕ) : (n+2) * T (n+2) = (2*n+3) * T (n+1) + 3*(n+1) * T n := by
  exact_mod_cast rec_rat n

theorem rec_mod {p : ℕ} (n : ℕ) : ((n:ZMod p)+2) * (T (n+2):ZMod p) =
    (2*(n:ZMod p)+3) * (T (n+1):ZMod p) + 3*((n:ZMod p)+1) * (T n:ZMod p) := by
  exact_mod_cast congrArg (Nat.cast : ℕ → ZMod p) (rec_nat n)
end SunTrinomial

namespace SunTrinomial
open OMA.S_oeis_a248133
theorem reflection {p : ℕ} (hp : p.Prime) (h3 : 3 < p) (j : ℕ) (hj : j < p) :
    (-3 : ZMod p)^j * T (p-1-j) = (T (p-1) : ZMod p) * T j := by
  let : Fact p.Prime := ⟨hp⟩
  revert hj
  induction j using Nat.twoStepInduction with
  | zero => intro _; simp [T]
  | one =>
    intro _
    have hr := rec_mod (p := p) (p-2)
    have hk : ((p-2 : ℕ) : ZMod p) = -2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ p)]; simp
    rw [hk, show p-2+1=p-1 by omega] at hr
    rw [show p-1-1=p-2 by omega]
    have h1 : T 1 = 1 := by decide
    rw [h1, Nat.cast_one, mul_one, pow_one]
    linear_combination -hr
  | more j ih0 ih1 =>
    intro hj
    specialize ih0 (by omega)
    specialize ih1 (by omega)
    let k := p-(j+3)
    have k0 : k = p-1-(j+2) := by dsimp [k]; omega
    have k1 : k+1 = p-1-(j+1) := by dsimp [k]; omega
    have k2 : k+2 = p-1-j := by dsimp [k]; omega
    have hk : (k : ZMod p) = -(j : ZMod p)-3 := by
      dsimp [k]
      rw [Nat.cast_sub (by omega : j+3 ≤ p)]
      push_cast
      simp only [ZMod.natCast_self]
      ring
    have hr := rec_mod (p := p) k
    rw [hk,k2,k1,k0] at hr
    have hn : ((j:ZMod p)+2) ≠ 0 := by
      rw [← Nat.cast_ofNat, ← Nat.cast_add]
      exact fun h => (Nat.not_dvd_of_pos_of_lt (by omega) hj) ((ZMod.natCast_eq_zero_iff _ _).mp h)
    apply mul_left_cancel₀ hn
    rw [pow_succ, pow_succ]
    rw [pow_succ] at ih1
    linear_combination
      3 * (-3 : ZMod p)^j * hr + 3*((j:ZMod p)+1)*ih0 + (2*(j:ZMod p)+3)*ih1 -
      (T (p-1) : ZMod p) * rec_mod (p := p) j
end SunTrinomial

namespace SunTrinomial
open OMA.S_oeis_a248133
private def pair : ℕ → ℕ × ℕ
| 0 => (1,1)
| n+1 =>
  let v := pair n
  (v.2, ((2*n+3)*v.2+3*(n+1)*v.1)/(n+2))

private lemma pair_correct (n : ℕ) : pair n = (T n, T (n+1)) := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [pair,ih,← rec_nat, Nat.mul_div_cancel_left _ (by omega : 0<n+2)]

private lemma computed (i : ℕ) : T i = (pair i).1 :=
  (congrArg Prod.fst (pair_correct i)).symm

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem exceptional : 188847+274 ∣ T 188847 + T 274 := by
  have ha := central_digit_mod (m := 498) (r := 105) (by decide : Nat.Prime 379) (by decide)
  have hb := central_digit_mod (m := 1) (r := 119) (by decide : Nat.Prime 379) (by decide)
  have hc := central_digit_mod (m := 378) (r := 225) (by decide : Nat.Prime 499) (by decide)
  have h₁ : 379 ∣ T 188847 + T 274 := by
    have h : T 188847 ≡ (T 1*T 119)*T 105 [MOD 379] := ha.trans (hb.mul_right _)
    apply Nat.modEq_zero_iff_dvd.mp
    refine (h.add_right _).trans ?_
    rw [computed 1, computed 119, computed 105, computed 274]
    decide +kernel
  have h₂ : 499 ∣ T 188847 + T 274 := by
    apply Nat.modEq_zero_iff_dvd.mp
    have h : T 188847 ≡ T 378*T 225 [MOD 499] := hc
    refine (h.add_right _).trans ?_
    rw [computed 378, computed 225, computed 274]
    decide +kernel
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 379 499) h₁ h₂
end SunTrinomial

namespace SunTrinomial
open OMA.S_oeis_a248133

/-- The sign selected by the low ternary residue of the prime. -/
private def sign (p : ℕ) : ℤ :=
  if (p-1)%3 = 0 then 1 else if (p-1)%3 = 1 then -1 else 0

private def candidateNumber (n : ℕ) (s : ℤ) : ℤ :=
  (-3 : ℤ)^(n-1) * T n + s * T (n-1)

theorem prime_test {n p : ℕ} (hp : p.Prime) (h3 : 3 < p) (hn : 0 < n) (hlt : n < p) :
    p ∣ T (p-n) + T n ↔ (p : ℤ) ∣ candidateNumber n (sign p) := by
  let : Fact p.Prime := ⟨hp⟩
  have hreflect := reflection hp h3 (n-1) (by omega)
  rw [show p-1-(n-1) = p-n by omega] at hreflect
  have hs : ((sign p : ℤ) : ZMod p) = T (p-1) := by
    rw [character_value hp]
    simp only [sign]
    split_ifs <;> simp
  have ha : (-3 : ZMod p) ≠ 0 := by
    apply neg_ne_zero.mpr
    exact fun h => (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) h3)
      ((ZMod.natCast_eq_zero_iff 3 p).mp h)
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_add]
  have e : ((candidateNumber n (sign p) : ℤ) : ZMod p) =
      (-3 : ZMod p)^(n-1) * ((T (p-n) : ZMod p) + T n) := by
    unfold candidateNumber
    push_cast
    rw [hs, mul_add, hreflect, add_comm]
  rw [e, mul_eq_zero, or_iff_right (pow_ne_zero _ ha)]

private def digitValue (p k : ℕ) := ((Nat.digits p k).map T).prod

private def digitTest (n q : ℕ) : Prop :=
  ∀ p ∈ q.primeFactors, p ∣ digitValue p (q-n) + digitValue p n

private lemma digit_test_iff {n q : ℕ} :
    digitTest n q ↔ ∀ p ∈ q.primeFactors, p ∣ T (q-n) + T n := by
  apply forall_congr'; intro p
  apply forall_congr'; intro h
  have hp := (Nat.mem_primeFactors.mp h).1
  have e := (digit_product_mod (n := q-n) hp).add (digit_product_mod (n := n) hp)
  exact ⟨fun hd => Nat.modEq_zero_iff_dvd.mp (e.trans (Nat.modEq_zero_iff_dvd.mpr hd)),
    fun hd => Nat.modEq_zero_iff_dvd.mp (e.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))⟩

theorem squarefree_test {n q : ℕ} (hq : Squarefree q) :
    digitTest n q ↔ q ∣ T (q-n) + T n := by
  rw [digit_test_iff]
  let k := T (q-n) + T n
  change (∀ p ∈ q.primeFactors, p ∣ k) ↔ q ∣ k
  by_cases hk : k = 0
  · simp [hk]
  rw [← Nat.prod_primeFactors_of_squarefree hq, Nat.prod_primeFactors_dvd_iff hk, Nat.primeFactors_prod_primeFactors]
  constructor
  · exact fun h p hp => Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1, h _ hp, hk⟩
  · exact fun h p hp => (Nat.mem_primeFactors.mp (h hp)).2.1
end SunTrinomial

namespace OMA.R_oeis_a248133_R1
open OMA.S_oeis_a248133 SunTrinomial

/-- Writing q=m+n turns the conjectured upper bound on m into q ≤ n²+1. -/
private def InWindow (n q : ℕ) : Prop := n < q ∧ q ≤ n^2+1

private def PrimeWitness (n : ℕ) : Prop := ∃ p, InWindow n p ∧ p.Prime ∧
  (p : ℤ) ∣ candidateNumber n (sign p)

/-- Divisibility at the first two powers of every prime divisor of q. At the first
power only the base-p digits of the indices need to be evaluated. -/
private def FirstTwo (n q : ℕ) : Prop := digitTest n q ∧
  ∀ p : ℕ, p.Prime → p^2 ∣ q → p^2 ∣ T (q-n) + T n

private def CubeFree (q : ℕ) : Prop := ∀ p : ℕ, p.Prime → ¬p^3 ∣ q

private def Preliminary (n q : ℕ) : Prop := InWindow n q ∧ ¬q.Prime ∧ FirstTwo n q

private lemma firstTwo_sound {n q : ℕ} (hq : q ≠ 0) (h : FirstTwo n q)
    (higher : ∀ p k : ℕ, p.Prime → 3 ≤ k → p^k ∣ q → p^k ∣ T (q-n) + T n) :
    q ∣ T (q-n) + T n := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hk
  rcases k with _|k
  · simp
  rcases k with _|k
  · change p^1 ∣ q at hk
    change p^1 ∣ _
    rw [pow_one] at hk ⊢
    have hd := h.1 p (Nat.mem_primeFactors.mpr ⟨hp,hk,hq⟩)
    have e := (digit_product_mod (n := q-n) hp).add (digit_product_mod (n := n) hp)
    exact Nat.modEq_zero_iff_dvd.mp (e.trans (Nat.modEq_zero_iff_dvd.mpr hd))
  rcases k with _|k
  · exact h.2 p hp hk
  · exact higher p _ hp (by omega) hk

private lemma bounded_witness {n q : ℕ} (_hn : 0 < n) (h : InWindow n q)
    (hd : q ∣ T (q-n) + T n) :
    ∃ m : ℕ, 0 < m ∧ m ≤ n^2-n+1 ∧ m+n ∣ T m + T n := by
  obtain ⟨hl,hu⟩ := h
  have hn2 : n ≤ n^2 := by nlinarith
  refine ⟨q-n, by omega, by omega, ?_⟩
  rwa [Nat.sub_add_cancel hl.le]

/-- When the explicit prime-divisor test misses every prime in the interval,
find a composite passing the digit and prime-square tests. -/
def H1 : Prop := ∀ n : ℕ, 3 ≤ n → n ≠ 274 → ¬(∃ p : ℕ, (n < p ∧ p ≤ n^2+1) ∧ p.Prime ∧ (p : ℤ) ∣
      (-3 : ℤ)^(n-1) * T n +
        (if (p-1)%3 = 0 then (1:ℤ) else if (p-1)%3 = 1 then -1 else 0) * T (n-1)) →
  ∃ q : ℕ, (n < q ∧ q ≤ n^2+1) ∧ ¬q.Prime ∧
      (∀ p ∈ q.primeFactors, p ∣ ((Nat.digits p (q-n)).map T).prod + ((Nat.digits p n).map T).prod) ∧
      (∀ p : ℕ, p.Prime → p^2 ∣ q → p^2 ∣ T (q-n) + T n)

/-- Only indices for which every preliminary candidate has a prime cube remain.
For one candidate, lift at its higher prime powers. -/
def H2 : Prop := ∀ n : ℕ, 3 ≤ n → n ≠ 274 → ¬(∃ p : ℕ, (n < p ∧ p ≤ n^2+1) ∧ p.Prime ∧ (p : ℤ) ∣
      (-3 : ℤ)^(n-1) * T n +
        (if (p-1)%3 = 0 then (1:ℤ) else if (p-1)%3 = 1 then -1 else 0) * T (n-1)) →
  let pre : ℕ → Prop := fun q => (n < q ∧ q ≤ n^2+1) ∧ ¬q.Prime ∧
      (∀ p ∈ q.primeFactors, p ∣ ((Nat.digits p (q-n)).map T).prod + ((Nat.digits p n).map T).prod) ∧
      (∀ p : ℕ, p.Prime → p^2 ∣ q → p^2 ∣ T (q-n) + T n)
  (∃ q, pre q) → (∀ q, pre q → ¬(∀ p : ℕ, p.Prime → ¬p^3 ∣ q)) →
  ∃ q, pre q ∧ ∀ p k : ℕ, p.Prime → 3 ≤ k → p^k ∣ q →
    p^k ∣ T (q-n) + T n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a248133.main := by
  intro h₁ h₂ n hn
  by_cases he : n = 274
  · subst n
    exact ⟨⟨188847, by decide, exceptional⟩, fun h => (h rfl).elim⟩
  suffices hb : ∃ m : ℕ, 0 < m ∧ m ≤ n^2-n+1 ∧ m+n ∣ T m + T n by
    exact ⟨⟨hb.choose, hb.choose_spec.1, hb.choose_spec.2.2⟩, fun _ => hb⟩
  by_cases hn3 : 3 ≤ n
  · by_cases hpw : PrimeWitness n
    · obtain ⟨p,hw,hp,hd⟩ := hpw
      exact bounded_witness hn hw ((prime_test hp (by have := hw.1; omega) hn hw.1).mpr hd)
    have hex := h₁ n hn3 he hpw
    by_cases hc : ∃ q, Preliminary n q ∧ CubeFree q
    · obtain ⟨q,hq,cf⟩ := hc
      exact bounded_witness hn hq.1 (firstTwo_sound (by have := hq.1.1; omega) hq.2.2
        (fun p k hp hk hd => (cf p hp (dvd_trans (pow_dvd_pow p hk) hd)).elim))
    · obtain ⟨q,hq,hh⟩ := h₂ n hn3 he hpw hex (fun q hq cf => hc ⟨q,hq,cf⟩)
      exact bounded_witness hn hq.1 (firstTwo_sound (by have := hq.1.1; omega) hq.2.2 hh)
  · rcases (by omega : n=1 ∨ n=2) with rfl|rfl
    · exact ⟨1, by decide, by decide, by decide⟩
    · exact ⟨3, by decide, by decide, by decide⟩
end OMA.R_oeis_a248133_R1
