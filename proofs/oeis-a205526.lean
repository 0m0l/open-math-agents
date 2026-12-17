import OMAStatements.S_oeis_a205526

/-!
# A counterexample to the two-sign Selfridge conjecture

The search used simultaneous local order conditions at primes with
nonsquare discriminant (desk note 2444379). The certificate below checks
the composite directly. The two quotient ring powers use binary powering
on coefficient pairs, and the symbol uses quadratic reciprocity.
-/

open OMA.S_oeis_a205526 Polynomial
namespace Inert

def mul (n t : ℕ) (p q : ℕ × ℕ) : ℕ × ℕ :=
  ((p.1*q.1+(n-1)*p.2*q.2)%n, (p.1*q.2+p.2*q.1+t*p.2*q.2)%n)

def power (n t : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (1,0)
  | k+1, e =>
    let h := power n t k (e/2)
    let z := mul n t h h
    if e%2=0 then z else mul n t z (2,1)

variable {R : Type} [CommRing R] {n t : ℕ} {x : R}

def val (x : R) (p : ℕ × ℕ) : R := p.1 + p.2 * x

theorem castmod (hn : (n:R) = 0) (k : ℕ) : ((k%n : ℕ) : R) = k := by
  have h := congrArg (Nat.cast : ℕ → R) (Nat.mod_add_div k n)
  simpa [hn] using h

theorem mapmul (hn : (n:R) = 0) (pos : 1 ≤ n) (hx : x^2 = (t:R)*x-1)
    (p q : ℕ × ℕ) : val x (mul n t p q) = val x p * val x q := by
  simp only [mul,val,castmod hn]
  push_cast [Nat.cast_sub pos]
  rw [hn]
  linear_combination -((p.2:R)*q.2) * hx

theorem mappower (hn : (n:R) = 0) (pos : 1 ≤ n) (hx : x^2 = (t:R)*x-1)
    (k e : ℕ) (lt : e < 2^k) : val x (power n t k e) = (x+2)^e := by
  induction k generalizing e with
  | zero =>
    have : e = 0 := by simpa using lt
    simp [this, val, power]
  | succ k ih =>
    rw [pow_succ] at lt
    have hv := ih (e/2) (by omega)
    simp only [power]
    split
    · rw [mapmul hn pos hx, hv, ← pow_add]
      congr 1
      omega
    · rw [mapmul hn pos hx, mapmul hn pos hx, hv, ← pow_add,
        show val x (2,1) = x+2 by simp [val, add_comm], ← pow_succ]
      congr 1
      omega

theorem zeroCast (f : (ZMod n)[X]) : (n : AdjoinRoot f) = 0 := by
  simpa only [map_natCast,map_zero] using congrArg (AdjoinRoot.of f) (ZMod.natCast_self n)

theorem castC (f : (ZMod n)[X]) (y : ℕ) :
    AdjoinRoot.mk f (C (y : ZMod n)) = (y : AdjoinRoot f) :=
  map_natCast (AdjoinRoot.of f) y

theorem both (n y k : ℕ) (pos : 1 ≤ n) (le : y ≤ n) (bits : n+1 < 2^k)
    (m : power n y k (n+1) = ((5+2*y)%n,0))
    (p : power n (n-y) k (n+1) = ((5+2*(n-y))%n,0)) :
    selfridgeCongruences n y := by
  constructor
  · have h := AdjoinRoot.mk_self (f := minusModulus n y)
    unfold minusModulus at h
    rw [map_add, map_sub, map_pow, map_mul, map_one, AdjoinRoot.mk_X, castC] at h
    have hx : (AdjoinRoot.root (minusModulus n y))^2 =
        (y : AdjoinRoot (minusModulus n y)) * AdjoinRoot.root (minusModulus n y) - 1 := by
      unfold minusModulus
      linear_combination h
    rw [← mappower (zeroCast _) pos hx k (n+1) bits, m]
    simp [val,castmod (zeroCast (minusModulus n y))]
  · have h := AdjoinRoot.mk_self (f := plusModulus n y)
    unfold plusModulus at h
    rw [map_add, map_add, map_pow, map_mul, map_one, AdjoinRoot.mk_X, castC] at h
    have hx : (AdjoinRoot.root (plusModulus n y))^2 =
        ((n-y : ℕ) : AdjoinRoot (plusModulus n y)) * AdjoinRoot.root (plusModulus n y) - 1 := by
      rw [Nat.cast_sub le,zeroCast]
      unfold plusModulus
      linear_combination h
    rw [← mappower (zeroCast _) pos hx k (n+1) bits,p]
    simp only [val,castmod (zeroCast (plusModulus n y)),Nat.cast_zero,zero_mul,add_zero]
    push_cast [Nat.cast_sub le]
    rw [zeroCast]
    ring
end Inert

open OMA.S_oeis_a205526
namespace Inert

def cert : ℕ → ℕ → ℕ → Bool → Bool
  | 0, _, _, _ => false
  | k+1, a, b, s =>
    if a=1 then !s else
    if a%2=0 then cert k (a/2) b (if b%8=3 ∨ b%8=5 then !s else s)
    else cert k (b%a) a (if a%4=3 ∧ b%4=3 then !s else s)

theorem sound (k a b : ℕ) (s : Bool) (hb : b%2=1) (h : cert k a b s = true) :
    jacobiSym (a:ℤ) b = if s then -1 else 1 := by
  induction k generalizing a b s with
  | zero => simp [cert] at h
  | succ k ih =>
    rw [cert] at h
    split at h
    · subst a
      simp at h
      simp [h,jacobiSym.one_left]
    split at h
    · rename_i ha
      rw [← jacobiSym.even_odd (by omega : (a:ℤ)%2=0) hb,
        show (a:ℤ)/2 = ↑(a/2) by omega, ih _ _ _ hb h]
      cases s <;> split <;> simp_all only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
        if_false, if_true, neg_neg]
    · have ha : a%2=1 := by omega
      rw [← jacobiSym.quadratic_reciprocity_if ha hb,
        jacobiSym.mod_left (b:ℤ) a, ← Int.natCast_emod, ih _ _ _ ha h]
      cases s <;> split <;> simp_all only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
        if_false, if_true, neg_neg]

theorem symbol (n y k : ℕ) (odd : n%2=1) (hy : 4 ≤ y^2)
    (ok : cert k ((y^2-4)%n) n true = true) :
    kroneckerSym ((y:ℤ)^2-4) n = -1 := by
  have h2 : ¬ 2 ∣ n := by omega
  rw [kroneckerSym, if_neg (by omega), Nat.factorization_eq_zero_of_not_dvd h2,
      pow_zero, one_mul, pow_zero, Nat.div_one,jacobiSym.mod_left]
  have h := sound _ _ _ _ odd ok
  push_cast [Nat.cast_sub hy] at h
  exact h
end Inert

open OMA.S_oeis_a205526
namespace Inert

theorem contradiction (n y d k j : ℕ)
    (hd : 1 < d) (hlt : d < n) (dvd : n % d = 0)
    (odd : n%2=1) (py : 0 < y) (le : y ≤ n) (hy : 4 ≤ y^2)
    (bits : n+1 < 2^k)
    (ok : cert j ((y^2-4)%n) n true = true)
    (minus : power n y k (n+1) = ((5+2*y)%n,0))
    (plus : power n (n-y) k (n+1) = ((5+2*(n-y))%n,0)) :
    ¬ (type_of% @OMA.S_oeis_a205526.main) := by
  intro e
  have hp : n.Prime := (e n).mpr ⟨y,py,symbol n y j odd hy ok,
    both n y k (by omega) le bits minus plus⟩
  have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero dvd)
  omega

end Inert

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a205526.main) := by
  apply Inert.contradiction
    27439661647549095738346809691536190711230382171936219213897879520136442262669101848428341650839003208434046380831371209685562243579237792797544792783800656861635405103964997757199193823540800449077667476253824364827398322541655968586553616031769832774848097842151063828499239380332957466840001
    13722348310538003793797285372931186118775253776225430731390668006560695928431507007643041550062589220484713457681667178046719025775396651062717742770393271058095723024173722286423796010459007050907473207841641155394889685391637504345701988710390451480358681532440054927212378062320930256431088
    73 972 765 <;> decide +kernel
