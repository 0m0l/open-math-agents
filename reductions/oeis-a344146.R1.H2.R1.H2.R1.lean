import OMAReductions.R_oeis_a344146_R1_H2_R1

/-!
## From a liftable degree to a single prime-order test

We use the cyclotomic criterion of the first reduction and the lift parameters
of the second. Move all but one prime factor of the multiplier into the degree.
Frobenius lets us remove that prime from the degree again, as often as needed.
The remaining question at degree d involves just one prime q. We ask that
an irreducible pentanomial not divide X^((2^d-1)/q) - 1. The other prime
factors of 2^d-1 impose no primitivity requirement on the pentanomial.

For every degree from 5 to 64 we prove the stronger primitive seed property.
The search produced three exponents and inverses of the relevant differences.
The verifier evaluates binary words in the quotient ring without assuming
it is a field. It also checks the prime factorizations by Lucas certificates.
-/

namespace OMA.R_oeis_a344146_R1_H2_R1_H2_R1

open Polynomial OMA.R_oeis_a344146_R1.InfFam

/-- A prime that first divides a Mersenne number at this degree. -/
def H1 : Prop := ∀ d q : ℕ, 64 < d → q.Prime → q ∣ 2^d-1 → ¬ q ∣ d →
    orderOf (2 : ZMod q) = d →
    ∃ a b c : ℕ, 0 < c ∧ c < b ∧ b < a ∧ a < d ∧
      let f := (X^d + X^a + X^b + X^c + 1 : (ZMod 2)[X])
      Irreducible f ∧ ¬ f ∣ X^((2^d-1)/q) - 1

/-- A prime already dividing a Mersenne number of smaller index. -/
def H2 : Prop := ∀ d q : ℕ, 64 < d → q.Prime → q ∣ 2^d-1 → ¬ q ∣ d →
    orderOf (2 : ZMod q) < d →
    ∃ a b c : ℕ, 0 < c ∧ c < b ∧ b < a ∧ a < d ∧
      let f := (X^d + X^a + X^b + X^c + 1 : (ZMod 2)[X])
      Irreducible f ∧ ¬ f ∣ X^((2^d-1)/q) - 1

lemma scan {A : Type*} (E : ℕ → A) (F : A → Bool → A) (fn : ℕ → Bool → ℕ)
    (step : ∀ w b, E (fn w b) = F (E w) b) (start : ℕ) (g : ℕ → A)
    (zero : E start = g 0) (succ : ∀ u : ℕ, F (g (u/2)) (u.testBit 0) = g u)
    (k u : ℕ) (hu : u < 2^k) :
    E ((List.range k).foldr (fun i acc => fn acc (u.testBit i)) start) = g u := by
  induction k generalizing u with
  | zero =>
    have : u = 0 := by simpa using hu
    subst u
    exact zero
  | succ k ih =>
    rw [pow_succ] at hu
    rw [List.range_succ_eq_map, List.foldr_cons, List.foldr_map, step]
    simp only [Nat.testBit_succ]
    rw [ih _ (by omega), succ]

lemma exp_step {A : Type*} [Monoid A] (x : A) (u : ℕ) :
    (if u.testBit 0 then x^(u/2)*x^(u/2)*x else x^(u/2)*x^(u/2)) = x^u := by
  simp only [Nat.testBit_zero, decide_eq_true_eq, ← pow_add]
  split
  · rw [← pow_succ]; congr 1; omega
  · congr 1; omega

lemma primes_nil : ∀ p : ℕ, p ∈ ([] : List ℕ) → p.Prime := by simp

lemma primes_cons {p : ℕ} {l : List ℕ} (hp : p.Prime) (hl : ∀ q ∈ l, Nat.Prime q) :
    ∀ q ∈ p :: l, Nat.Prime q := by
  intro q h
  rcases List.mem_cons.mp h with rfl | h
  · exact hp
  · exact hl q h

lemma prime_cert {p : ℕ} (a : ℕ) {l : List ℕ} (hl : ∀ q ∈ l, Nat.Prime q) :
    let modexp := fun n : ℕ => (List.range (n.log2+1)).foldr (fun i (v : ℕ) =>
      if n.testBit i then v*v*a%p else v*v%p) 1
    (1 < p ∧ l.prod = p-1 ∧ modexp (p-1) = 1 ∧
      l.all (fun q => modexp ((p-1)/q) % p != 1) = true) → p.Prime := by
  intro modexp ok
  obtain ⟨hp,hprod,ha,hb⟩ := ok
  have h (n : ℕ) : (modexp n : ZMod p) = (a : ZMod p)^n := by
    exact scan (fun u => (u : ZMod p)) (fun v b => if b then v*v*a else v*v)
      (fun v b => if b then v*v*a%p else v*v%p)
      (by intro v b; cases b <;> simp [ZMod.natCast_mod]) 1 (fun u => (a : ZMod p)^u)
      (by simp) (exp_step _) _ n Nat.lt_log2_self
  apply lucas_primality p (a : ZMod p)
  · rw [← h, ha, Nat.cast_one]
  intro q hq hdiv he
  have mem := (Nat.mem_primeFactorsList (by omega : p-1 ≠ 0)).mpr ⟨hq,hdiv⟩
  have hm := (Nat.primeFactorsList_unique hprod hl).mem_iff.mpr mem
  have ne := List.all_eq_true.mp hb q hm
  rw [← h] at he
  apply bne_iff_ne.mp ne
  simpa only [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp]
    using congrArg ZMod.val he

/-- The ith bit denotes the coefficient of X^i. -/
lemma binary {A : Type*} [CommRing A] (x : A) (h2 : (2 : A) = 0) :
    ∃ E : ℕ → A, E 0 = 0 ∧ E 1 = 1 ∧ (∀ i : ℕ, E (2^i) = x^i) ∧
      (∀ a b, E (a ^^^ b) = E a + E b) ∧
      (∀ u : ℕ, E u = x * E (u/2) + if u.testBit 0 then 1 else 0) := by
  let E := fun u : ℕ => ∑ i ∈ Finset.range u.size, if u.testBit i then x^i else 0
  have extend (u k : ℕ) (hu : u < 2^k) :
      E u = ∑ i ∈ Finset.range k, if u.testBit i then x^i else 0 := by
    apply Finset.sum_subset (Finset.range_mono (Nat.size_le.mpr hu))
    intro i _ hi
    have e := Nat.testBit_eq_false_of_lt (Nat.size_le.mp (not_lt.mp (mt Finset.mem_range.mpr hi)))
    rw [e]; simp
  have pow (i : ℕ) : E (2^i) = x^i := by
    rw [extend _ (i+1) (Nat.pow_lt_pow_right (by decide) (by omega))]
    simp [Nat.testBit_two_pow]
  refine ⟨E, ?_, by simpa using pow 0, pow, ?_, ?_⟩
  · rw [extend 0 0 (by decide)]; simp
  · intro a b
    let k := a+b
    have ha : a < 2^k := (Nat.le_add_right a b).trans_lt Nat.lt_two_pow_self
    have hb : b < 2^k := (Nat.le_add_left b a).trans_lt Nat.lt_two_pow_self
    rw [extend _ k (Nat.xor_lt_two_pow ha hb), extend _ k ha, extend _ k hb, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.testBit_xor]
    cases a.testBit i <;> cases b.testBit i <;> simp [← two_mul, h2]
  · intro u
    rw [extend u (u+1) (by exact (Nat.lt_succ_self u).trans Nat.lt_two_pow_self),
      extend (u/2) u (by have := Nat.lt_two_pow_self (n := u); omega),
      Finset.sum_range_succ', Finset.mul_sum]
    simp [Nat.testBit_succ, pow_succ', mul_ite]

/-- Shift and conditionally subtract the modulus. Only evaluation at x matters. -/
lemma arithmetic {A : Type*} [CommRing A] (x : A) (h2 : (2 : A) = 0)
    (d a b c : ℕ) (root : x^d + x^a + x^b + x^c + 1 = 0) :
    let f := (2^d ^^^ 2^a ^^^ 2^b ^^^ 2^c ^^^ 1 : ℕ)
    let sh := fun v : ℕ => if (2*v).testBit d then 2*v ^^^ f else 2*v
    let mul := fun w u : ℕ => (List.range (u.log2+1)).foldr
      (fun i v => if u.testBit i then sh v ^^^ w else sh v) 0
    let xp := fun n : ℕ => (List.range (n.log2+1)).foldr
      (fun i v => if n.testBit i then sh (mul v v) else mul v v) 1
    ∃ E : ℕ → A, E 1 = 1 ∧ (∀ u, E (u ^^^ 1) = E u + 1) ∧
      (∀ u v, E (mul u v) = E u * E v) ∧ ∀ n, E (xp n) = x^n := by
  intro f sh mul xp
  obtain ⟨E,z,o,pow,add,half⟩ := binary x h2
  have ef : E f = 0 := by unfold f; simp only [add,pow,o,root]
  have hs (v : ℕ) : E (sh v) = x * E v := by
    have h : E (2*v) = x * E v := by rw [half (2*v)]; simp [Nat.testBit_zero]
    unfold sh
    split
    · rw [add,ef,h,add_zero]
    · exact h
  have hm (w u : ℕ) : E (mul w u) = E w * E u := by
    refine scan E (fun v b => if b then x*v + E w else x*v)
      (fun v b => if b then sh v ^^^ w else sh v) ?_ 0 (fun v => E w * E v)
      (by simp [z]) ?_ _ u Nat.lt_log2_self
    · intro v b
      cases b <;> simp [add,hs]
    · intro v
      rw [half v]
      cases v.testBit 0 <;> simp <;> ring
  refine ⟨E,o,fun u => by rw [add,o],hm,?_⟩
  intro n
  refine scan E (fun v b => if b then v*v*x else v*v)
    (fun v b => if b then sh (mul v v) else mul v v) ?_ 1 (fun u => x^u)
    (by simp [o]) (exp_step _) _ n Nat.lt_log2_self
  intro v b
  cases b <;> simp [hs,hm]
  ring

lemma primitive (d a b c : ℕ) (l : List (ℕ × ℕ)) (hd : 0 < d)
    (hl : ∀ q ∈ l.map Prod.fst, Nat.Prime q) :
    let f := (2^d ^^^ 2^a ^^^ 2^b ^^^ 2^c ^^^ 1 : ℕ)
    let sh := fun v : ℕ => if (2*v).testBit d then 2*v ^^^ f else 2*v
    let mul := fun w u : ℕ => (List.range (u.log2+1)).foldr
      (fun i v => if u.testBit i then sh v ^^^ w else sh v) 0
    let xp := fun n : ℕ => (List.range (n.log2+1)).foldr
      (fun i v => if n.testBit i then sh (mul v v) else mul v v) 1
    let e := 2^d-1
    ((l.map Prod.fst).prod = e ∧ xp e = 1 ∧
      l.all (fun w => mul (xp (e/w.1) ^^^ 1) w.2 == 1) = true) →
    (X^d + X^a + X^b + X^c + 1 : (ZMod 2)[X]) ∣ cyclotomic e (ZMod 2) := by
  intro f sh mul xp e ok
  obtain ⟨prod,pw,inv⟩ := ok
  let P := (X^d + X^a + X^b + X^c + 1 : (ZMod 2)[X])
  let x := AdjoinRoot.root P
  have hx : x^d + x^a + x^b + x^c + 1 = 0 := by
    have eq : AdjoinRoot.mk P P = 0 := AdjoinRoot.mk_self
    simpa only [P,map_add,map_pow,map_one,AdjoinRoot.mk_X,x] using eq
  have h2 := two_eq_zero_adjoin P
  obtain ⟨E,o,add,hm,hp⟩ := arithmetic x h2 d a b c hx
  have pe : 0 < e := Nat.sub_pos_of_lt (Nat.one_lt_two_pow hd.ne')
  have hpow : x^e = 1 := by
    have hv : E (xp e) = x^e := hp e
    rw [← hv, pw, o]
  refine dvd_cyc_of_primitive pe P (by change x^(e+1) = x; rw [pow_succ,hpow,one_mul])
    (IsUnit.of_pow_eq_one hpow pe.ne') ?_
  intro q hq he
  have mem := (Nat.primeFactorsList_unique prod hl).mem_iff.mpr
    ((Nat.mem_primeFactorsList pe.ne').mpr ⟨hq,he⟩)
  obtain ⟨⟨q',v⟩,hv,heq⟩ := List.mem_map.mp mem
  change q' = q at heq
  subst q'
  have equal : mul (xp (e/q) ^^^ 1) v = 1 := beq_iff_eq.mp (List.all_eq_true.mp inv _ hv)
  have h := congrArg E equal
  change E (mul (xp (e/q) ^^^ 1) v) = E 1 at h
  have nm : (-1 : AdjoinRoot P) = 1 := neg_eq_iff_add_eq_zero.mpr (by rw [one_add_one_eq_two,h2])
  change IsUnit (x^(e/q) - 1)
  rw [sub_eq_add_neg,nm]
  apply IsUnit.of_mul_eq_one (E v)
  have hmv : E (mul (xp (e/q) ^^^ 1) v) = E (xp (e/q) ^^^ 1) * E v := hm _ _
  have hpv : E (xp (e/q)) = x^(e/q) := hp _
  rw [hmv, add, hpv, o] at h
  exact h

private theorem pr31 : Nat.Prime 31 := by decide
private theorem pr3 : Nat.Prime 3 := by decide
private theorem pr7 : Nat.Prime 7 := by decide
private theorem pr127 : Nat.Prime 127 := by decide
private theorem pr5 : Nat.Prime 5 := by decide
private theorem pr17 : Nat.Prime 17 := by decide
private theorem pr73 : Nat.Prime 73 := by decide
private theorem pr11 : Nat.Prime 11 := by decide
private theorem pr23 : Nat.Prime 23 := by decide
private theorem pr89 : Nat.Prime 89 := by decide
private theorem pr13 : Nat.Prime 13 := by decide
private theorem pr2 : Nat.Prime 2 := by decide
private theorem pr8191 : Nat.Prime 8191 := prime_cert 17 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr7 (primes_cons pr13 primes_nil)))))) (by decide +kernel)
private theorem pr43 : Nat.Prime 43 := by decide
private theorem pr151 : Nat.Prime 151 := prime_cert 6 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr5 primes_nil)))) (by decide +kernel)
private theorem pr257 : Nat.Prime 257 := prime_cert 3 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 primes_nil)))))))) (by decide +kernel)
private theorem pr131071 : Nat.Prime 131071 := prime_cert 3 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr17 (primes_cons pr257 primes_nil))))) (by decide +kernel)
private theorem pr19 : Nat.Prime 19 := by decide
private theorem pr524287 : Nat.Prime 524287 := prime_cert 3 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr7 (primes_cons pr19 (primes_cons pr73 primes_nil))))))) (by decide +kernel)
private theorem pr41 : Nat.Prime 41 := by decide
private theorem pr337 : Nat.Prime 337 := prime_cert 10 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr7 primes_nil)))))) (by decide +kernel)
private theorem pr683 : Nat.Prime 683 := prime_cert 5 (primes_cons pr2 (primes_cons pr11 (primes_cons pr31 primes_nil))) (by decide +kernel)
private theorem pr47 : Nat.Prime 47 := by decide
private theorem pr97 : Nat.Prime 97 := by decide
private theorem pr178481 : Nat.Prime 178481 := prime_cert 3 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr23 (primes_cons pr97 primes_nil))))))) (by decide +kernel)
private theorem pr241 : Nat.Prime 241 := prime_cert 7 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 primes_nil)))))) (by decide +kernel)
private theorem pr601 : Nat.Prime 601 := prime_cert 7 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr5 primes_nil)))))) (by decide +kernel)
private theorem pr1801 : Nat.Prime 1801 := prime_cert 11 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr5 primes_nil))))))) (by decide +kernel)
private theorem pr2731 : Nat.Prime 2731 := prime_cert 3 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr7 (primes_cons pr13 primes_nil))))) (by decide +kernel)
private theorem pr262657 : Nat.Prime 262657 := prime_cert 5 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr19 primes_nil))))))))))))) (by decide +kernel)
private theorem pr29 : Nat.Prime 29 := by decide
private theorem pr113 : Nat.Prime 113 := by decide
private theorem pr233 : Nat.Prime 233 := prime_cert 3 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr29 primes_nil)))) (by decide +kernel)
private theorem pr1103 : Nat.Prime 1103 := prime_cert 5 (primes_cons pr2 (primes_cons pr19 (primes_cons pr29 primes_nil))) (by decide +kernel)
private theorem pr2089 : Nat.Prime 2089 := prime_cert 7 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr29 primes_nil)))))) (by decide +kernel)
private theorem pr331 : Nat.Prime 331 := prime_cert 3 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr11 primes_nil)))) (by decide +kernel)
private theorem pr2147483647 : Nat.Prime 2147483647 := prime_cert 7 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr7 (primes_cons pr11 (primes_cons pr31 (primes_cons pr151 (primes_cons pr331 primes_nil)))))))) (by decide +kernel)
private theorem pr65537 : Nat.Prime 65537 := prime_cert 3 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 primes_nil)))))))))))))))) (by decide +kernel)
private theorem pr293 : Nat.Prime 293 := prime_cert 2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr73 primes_nil))) (by decide +kernel)
private theorem pr599479 : Nat.Prime 599479 := prime_cert 6 (primes_cons pr2 (primes_cons pr3 (primes_cons pr11 (primes_cons pr31 (primes_cons pr293 primes_nil))))) (by decide +kernel)
private theorem pr43691 : Nat.Prime 43691 := prime_cert 6 (primes_cons pr2 (primes_cons pr5 (primes_cons pr17 (primes_cons pr257 primes_nil)))) (by decide +kernel)
private theorem pr71 : Nat.Prime 71 := by decide
private theorem pr439 : Nat.Prime 439 := prime_cert 15 (primes_cons pr2 (primes_cons pr3 (primes_cons pr73 primes_nil))) (by decide +kernel)
private theorem pr122921 : Nat.Prime 122921 := prime_cert 3 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr7 (primes_cons pr439 primes_nil)))))) (by decide +kernel)
private theorem pr37 : Nat.Prime 37 := by decide
private theorem pr109 : Nat.Prime 109 := by decide
private theorem pr223 : Nat.Prime 223 := prime_cert 3 (primes_cons pr2 (primes_cons pr3 (primes_cons pr37 primes_nil))) (by decide +kernel)
private theorem pr83 : Nat.Prime 83 := by decide
private theorem pr167 : Nat.Prime 167 := prime_cert 5 (primes_cons pr2 (primes_cons pr83 primes_nil)) (by decide +kernel)
private theorem pr173 : Nat.Prime 173 := prime_cert 2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr43 primes_nil))) (by decide +kernel)
private theorem pr1039 : Nat.Prime 1039 := prime_cert 3 (primes_cons pr2 (primes_cons pr3 (primes_cons pr173 primes_nil))) (by decide +kernel)
private theorem pr616318177 : Nat.Prime 616318177 := prime_cert 5 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr37 (primes_cons pr167 (primes_cons pr1039 primes_nil))))))))) (by decide +kernel)
private theorem pr174763 : Nat.Prime 174763 := prime_cert 17 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr7 (primes_cons pr19 (primes_cons pr73 primes_nil)))))) (by decide +kernel)
private theorem pr79 : Nat.Prime 79 := by decide
private theorem pr389 : Nat.Prime 389 := prime_cert 2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr97 primes_nil))) (by decide +kernel)
private theorem pr121369 : Nat.Prime 121369 := prime_cert 7 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr13 (primes_cons pr389 primes_nil)))))) (by decide +kernel)
private theorem pr61681 : Nat.Prime 61681 := prime_cert 29 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr257 primes_nil))))))) (by decide +kernel)
private theorem pr163 : Nat.Prime 163 := prime_cert 2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 primes_nil))))) (by decide +kernel)
private theorem pr13367 : Nat.Prime 13367 := prime_cert 5 (primes_cons pr2 (primes_cons pr41 (primes_cons pr163 primes_nil))) (by decide +kernel)
private theorem pr59 : Nat.Prime 59 := by decide
private theorem pr8501 : Nat.Prime 8501 := prime_cert 7 (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr5 (primes_cons pr5 (primes_cons pr17 primes_nil)))))) (by decide +kernel)
private theorem pr164511353 : Nat.Prime 164511353 := prime_cert 3 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr41 (primes_cons pr59 (primes_cons pr8501 primes_nil)))))) (by decide +kernel)
private theorem pr5419 : Nat.Prime 5419 := prime_cert 3 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr7 (primes_cons pr43 primes_nil))))) (by decide +kernel)
private theorem pr431 : Nat.Prime 431 := prime_cert 7 (primes_cons pr2 (primes_cons pr5 (primes_cons pr43 primes_nil))) (by decide +kernel)
private theorem pr9719 : Nat.Prime 9719 := prime_cert 17 (primes_cons pr2 (primes_cons pr43 (primes_cons pr113 primes_nil))) (by decide +kernel)
private theorem pr2713 : Nat.Prime 2713 := prime_cert 5 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr113 primes_nil))))) (by decide +kernel)
private theorem pr2099863 : Nat.Prime 2099863 := prime_cert 3 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr43 (primes_cons pr2713 primes_nil))))) (by decide +kernel)
private theorem pr397 : Nat.Prime 397 := prime_cert 5 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr11 primes_nil))))) (by decide +kernel)
private theorem pr2113 : Nat.Prime 2113 := prime_cert 5 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr11 primes_nil)))))))) (by decide +kernel)
private theorem pr631 : Nat.Prime 631 := prime_cert 3 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr7 primes_nil))))) (by decide +kernel)
private theorem pr23311 : Nat.Prime 23311 := prime_cert 3 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr7 (primes_cons pr37 primes_nil)))))) (by decide +kernel)
private theorem pr2796203 : Nat.Prime 2796203 := prime_cert 5 (primes_cons pr2 (primes_cons pr23 (primes_cons pr89 (primes_cons pr683 primes_nil)))) (by decide +kernel)
private theorem pr2351 : Nat.Prime 2351 := prime_cert 13 (primes_cons pr2 (primes_cons pr5 (primes_cons pr5 (primes_cons pr47 primes_nil)))) (by decide +kernel)
private theorem pr4513 : Nat.Prime 4513 := prime_cert 7 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr47 primes_nil))))))) (by decide +kernel)
private theorem pr569 : Nat.Prime 569 := prime_cert 3 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr71 primes_nil)))) (by decide +kernel)
private theorem pr13264529 : Nat.Prime 13264529 := prime_cert 3 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr31 (primes_cons pr47 (primes_cons pr569 primes_nil))))))) (by decide +kernel)
private theorem pr673 : Nat.Prime 673 := prime_cert 5 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr7 primes_nil))))))) (by decide +kernel)
private theorem pr4432676798593 : Nat.Prime 4432676798593 := prime_cert 5 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr7 (primes_cons pr7 (primes_cons pr43 (primes_cons pr337 (primes_cons pr5419 primes_nil)))))))))))))) (by decide +kernel)
private theorem pr251 : Nat.Prime 251 := prime_cert 6 (primes_cons pr2 (primes_cons pr5 (primes_cons pr5 (primes_cons pr5 primes_nil)))) (by decide +kernel)
private theorem pr4051 : Nat.Prime 4051 := prime_cert 10 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr5 primes_nil))))))) (by decide +kernel)
private theorem pr103 : Nat.Prime 103 := by decide
private theorem pr2143 : Nat.Prime 2143 := prime_cert 3 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr7 (primes_cons pr17 primes_nil))))) (by decide +kernel)
private theorem pr11119 : Nat.Prime 11119 := prime_cert 3 (primes_cons pr2 (primes_cons pr3 (primes_cons pr17 (primes_cons pr109 primes_nil)))) (by decide +kernel)
private theorem pr53 : Nat.Prime 53 := by decide
private theorem pr157 : Nat.Prime 157 := prime_cert 5 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr13 primes_nil)))) (by decide +kernel)
private theorem pr1613 : Nat.Prime 1613 := prime_cert 3 (primes_cons pr2 (primes_cons pr2 (primes_cons pr13 (primes_cons pr31 primes_nil)))) (by decide +kernel)
private theorem pr6361 : Nat.Prime 6361 := prime_cert 19 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr53 primes_nil)))))) (by decide +kernel)
private theorem pr131 : Nat.Prime 131 := prime_cert 2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr13 primes_nil))) (by decide +kernel)
private theorem pr69431 : Nat.Prime 69431 := prime_cert 13 (primes_cons pr2 (primes_cons pr5 (primes_cons pr53 (primes_cons pr131 primes_nil)))) (by decide +kernel)
private theorem pr20394401 : Nat.Prime 20394401 := prime_cert 3 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr5 (primes_cons pr13 (primes_cons pr37 (primes_cons pr53 primes_nil)))))))))) (by decide +kernel)
private theorem pr87211 : Nat.Prime 87211 := prime_cert 13 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr17 (primes_cons pr19 primes_nil))))))) (by decide +kernel)
private theorem pr881 : Nat.Prime 881 := prime_cert 3 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 (primes_cons pr11 primes_nil)))))) (by decide +kernel)
private theorem pr3191 : Nat.Prime 3191 := prime_cert 11 (primes_cons pr2 (primes_cons pr5 (primes_cons pr11 (primes_cons pr29 primes_nil)))) (by decide +kernel)
private theorem pr201961 : Nat.Prime 201961 := prime_cert 13 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr11 (primes_cons pr17 primes_nil))))))))) (by decide +kernel)
private theorem pr15790321 : Nat.Prime 15790321 := prime_cert 19 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr7 (primes_cons pr13 (primes_cons pr241 primes_nil)))))))))) (by decide +kernel)
private theorem pr32377 : Nat.Prime 32377 := prime_cert 5 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr19 (primes_cons pr71 primes_nil)))))) (by decide +kernel)
private theorem pr197 : Nat.Prime 197 := prime_cert 2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr7 (primes_cons pr7 primes_nil)))) (by decide +kernel)
private theorem pr10639 : Nat.Prime 10639 := prime_cert 6 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr197 primes_nil))))) (by decide +kernel)
private theorem pr1212847 : Nat.Prime 1212847 := prime_cert 5 (primes_cons pr2 (primes_cons pr3 (primes_cons pr19 (primes_cons pr10639 primes_nil)))) (by decide +kernel)
private theorem pr2179 : Nat.Prime 2179 := prime_cert 7 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr11 (primes_cons pr11 primes_nil))))) (by decide +kernel)
private theorem pr3033169 : Nat.Prime 3033169 := prime_cert 7 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr29 (primes_cons pr2179 primes_nil))))))) (by decide +kernel)
private theorem pr61 : Nat.Prime 61 := by decide
private theorem pr179951 : Nat.Prime 179951 := prime_cert 7 (primes_cons pr2 (primes_cons pr5 (primes_cons pr5 (primes_cons pr59 (primes_cons pr61 primes_nil))))) (by decide +kernel)
private theorem pr421 : Nat.Prime 421 := prime_cert 2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr7 primes_nil))))) (by decide +kernel)
private theorem pr617 : Nat.Prime 617 := prime_cert 3 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr7 (primes_cons pr11 primes_nil))))) (by decide +kernel)
private theorem pr8060489 : Nat.Prime 8060489 := prime_cert 3 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr23 (primes_cons pr71 (primes_cons pr617 primes_nil)))))) (by decide +kernel)
private theorem pr3203431780337 : Nat.Prime 3203431780337 := prime_cert 3 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr59 (primes_cons pr421 (primes_cons pr8060489 primes_nil))))))) (by decide +kernel)
private theorem pr1321 : Nat.Prime 1321 := prime_cert 13 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr5 (primes_cons pr11 primes_nil)))))) (by decide +kernel)
private theorem pr2305843009213693951 : Nat.Prime 2305843009213693951 := prime_cert 37 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr5 (primes_cons pr7 (primes_cons pr11 (primes_cons pr13 (primes_cons pr31 (primes_cons pr41 (primes_cons pr61 (primes_cons pr151 (primes_cons pr331 (primes_cons pr1321 primes_nil)))))))))))))) (by decide +kernel)
private theorem pr715827883 : Nat.Prime 715827883 := prime_cert 5 (primes_cons pr2 (primes_cons pr3 (primes_cons pr7 (primes_cons pr11 (primes_cons pr31 (primes_cons pr151 (primes_cons pr331 primes_nil))))))) (by decide +kernel)
private theorem pr1289 : Nat.Prime 1289 := prime_cert 6 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr7 (primes_cons pr23 primes_nil))))) (by decide +kernel)
private theorem pr649657 : Nat.Prime 649657 := prime_cert 5 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr7 (primes_cons pr1289 primes_nil))))))) (by decide +kernel)
private theorem pr92737 : Nat.Prime 92737 := prime_cert 5 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr3 (primes_cons pr7 (primes_cons pr23 primes_nil)))))))))) (by decide +kernel)
private theorem pr641 : Nat.Prime 641 := prime_cert 3 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr5 primes_nil)))))))) (by decide +kernel)
private theorem pr727 : Nat.Prime 727 := prime_cert 5 (primes_cons pr2 (primes_cons pr3 (primes_cons pr11 (primes_cons pr11 primes_nil)))) (by decide +kernel)
private theorem pr17449 : Nat.Prime 17449 := prime_cert 14 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr727 primes_nil))))) (by decide +kernel)
private theorem pr6700417 : Nat.Prime 6700417 := prime_cert 5 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr2 (primes_cons pr3 (primes_cons pr17449 primes_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
lemma seeds (d : ℕ) (lo : 5 ≤ d) (hi : d ≤ 64) :
    ∃ a b c : ℕ, 0 < c ∧ c < b ∧ b < a ∧ a < d ∧
      (X^d + X^a + X^b + X^c + 1 : (ZMod 2)[X]) ∣ cyclotomic (2^d-1) (ZMod 2) := by
  interval_cases d
  · exact ⟨3,2,1,by decide,by decide,by decide,by decide,
      primitive 5 3 2 1 [(31,26)] (by decide)
        (primes_cons pr31 primes_nil) (by decide +kernel)⟩
  · exact ⟨4,3,1,by decide,by decide,by decide,by decide,
      primitive 6 4 3 1 [(3,14),(3,14),(7,34)] (by decide)
        (primes_cons pr3 (primes_cons pr3 (primes_cons pr7 primes_nil))) (by decide +kernel)⟩
  · exact ⟨3,2,1,by decide,by decide,by decide,by decide,
      primitive 7 3 2 1 [(127,122)] (by decide)
        (primes_cons pr127 primes_nil) (by decide +kernel)⟩
  · exact ⟨4,3,2,by decide,by decide,by decide,by decide,
      primitive 8 4 3 2 [(3,214),(5,152),(17,138)] (by decide)
        (primes_cons pr3 (primes_cons pr5 (primes_cons pr17 primes_nil))) (by decide +kernel)⟩
  · exact ⟨4,3,1,by decide,by decide,by decide,by decide,
      primitive 9 4 3 1 [(7,451),(73,162)] (by decide)
        (primes_cons pr7 (primes_cons pr73 primes_nil)) (by decide +kernel)⟩
  · exact ⟨4,3,1,by decide,by decide,by decide,by decide,
      primitive 10 4 3 1 [(3,636),(11,545),(31,913)] (by decide)
        (primes_cons pr3 (primes_cons pr11 (primes_cons pr31 primes_nil))) (by decide +kernel)⟩
  · exact ⟨4,2,1,by decide,by decide,by decide,by decide,
      primitive 11 4 2 1 [(23,1240),(89,1082)] (by decide)
        (primes_cons pr23 (primes_cons pr89 primes_nil)) (by decide +kernel)⟩
  · exact ⟨6,4,1,by decide,by decide,by decide,by decide,
      primitive 12 6 4 1 [(3,70),(3,70),(5,1971),(7,1799),(13,1177)] (by decide)
        (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr7 (primes_cons pr13 primes_nil))))) (by decide +kernel)⟩
  · exact ⟨4,3,1,by decide,by decide,by decide,by decide,
      primitive 13 4 3 1 [(8191,8182)] (by decide)
        (primes_cons pr8191 primes_nil) (by decide +kernel)⟩
  · exact ⟨5,3,1,by decide,by decide,by decide,by decide,
      primitive 14 5 3 1 [(3,8648),(43,11854),(127,4380)] (by decide)
        (primes_cons pr3 (primes_cons pr43 (primes_cons pr127 primes_nil))) (by decide +kernel)⟩
  · exact ⟨4,2,1,by decide,by decide,by decide,by decide,
      primitive 15 4 2 1 [(7,3536),(31,7840),(151,5691)] (by decide)
        (primes_cons pr7 (primes_cons pr31 (primes_cons pr151 primes_nil))) (by decide +kernel)⟩
  · exact ⟨5,3,2,by decide,by decide,by decide,by decide,
      primitive 16 5 3 2 [(3,44234),(5,15375),(17,32631),(257,43632)] (by decide)
        (primes_cons pr3 (primes_cons pr5 (primes_cons pr17 (primes_cons pr257 primes_nil)))) (by decide +kernel)⟩
  · exact ⟨3,2,1,by decide,by decide,by decide,by decide,
      primitive 17 3 2 1 [(131071,131066)] (by decide)
        (primes_cons pr131071 primes_nil) (by decide +kernel)⟩
  · exact ⟨5,2,1,by decide,by decide,by decide,by decide,
      primitive 18 5 2 1 [(3,95781),(3,95781),(3,95781),(7,2978),(19,247120),(73,226777)] (by decide)
        (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr7 (primes_cons pr19 (primes_cons pr73 primes_nil)))))) (by decide +kernel)⟩
  · exact ⟨5,2,1,by decide,by decide,by decide,by decide,
      primitive 19 5 2 1 [(524287,524258)] (by decide)
        (primes_cons pr524287 primes_nil) (by decide +kernel)⟩
  · exact ⟨6,4,1,by decide,by decide,by decide,by decide,
      primitive 20 6 4 1 [(3,433271),(5,224943),(5,224943),(11,204402),(31,101301),(41,165225)] (by decide)
        (primes_cons pr3 (primes_cons pr5 (primes_cons pr5 (primes_cons pr11 (primes_cons pr31 (primes_cons pr41 primes_nil)))))) (by decide +kernel)⟩
  · exact ⟨5,2,1,by decide,by decide,by decide,by decide,
      primitive 21 5 2 1 [(7,1177429),(7,1177429),(127,559362),(337,1453438)] (by decide)
        (primes_cons pr7 (primes_cons pr7 (primes_cons pr127 (primes_cons pr337 primes_nil)))) (by decide +kernel)⟩
  · exact ⟨5,4,3,by decide,by decide,by decide,by decide,
      primitive 22 5 4 3 [(3,1688158),(23,2031589),(89,3062277),(683,397640)] (by decide)
        (primes_cons pr3 (primes_cons pr23 (primes_cons pr89 (primes_cons pr683 primes_nil)))) (by decide +kernel)⟩
  · exact ⟨5,3,1,by decide,by decide,by decide,by decide,
      primitive 23 5 3 1 [(47,8120710),(178481,817532)] (by decide)
        (primes_cons pr47 (primes_cons pr178481 primes_nil)) (by decide +kernel)⟩
  · exact ⟨4,3,1,by decide,by decide,by decide,by decide,
      primitive 24 4 3 1 [(3,4174),(3,4174),(5,12030347),(7,279373),(13,11011515),(17,6156466),(241,6028929)] (by decide)
        (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr7 (primes_cons pr13 (primes_cons pr17 (primes_cons pr241 primes_nil))))))) (by decide +kernel)⟩
  · exact ⟨3,2,1,by decide,by decide,by decide,by decide,
      primitive 25 3 2 1 [(31,15190972),(601,31930708),(1801,5628410)] (by decide)
        (primes_cons pr31 (primes_cons pr601 (primes_cons pr1801 primes_nil))) (by decide +kernel)⟩
  · exact ⟨6,2,1,by decide,by decide,by decide,by decide,
      primitive 26 6 2 1 [(3,33640894),(2731,59522022),(8191,30989026)] (by decide)
        (primes_cons pr3 (primes_cons pr2731 (primes_cons pr8191 primes_nil))) (by decide +kernel)⟩
  · exact ⟨5,2,1,by decide,by decide,by decide,by decide,
      primitive 27 5 2 1 [(7,70826839),(73,61080406),(262657,132284682)] (by decide)
        (primes_cons pr7 (primes_cons pr73 (primes_cons pr262657 primes_nil))) (by decide +kernel)⟩
  · exact ⟨6,4,1,by decide,by decide,by decide,by decide,
      primitive 28 6 4 1 [(3,344951),(5,19965550),(29,50328856),(43,51106134),(113,92202755),(127,66821375)] (by decide)
        (primes_cons pr3 (primes_cons pr5 (primes_cons pr29 (primes_cons pr43 (primes_cons pr113 (primes_cons pr127 primes_nil)))))) (by decide +kernel)⟩
  · exact ⟨4,2,1,by decide,by decide,by decide,by decide,
      primitive 29 4 2 1 [(233,408924805),(1103,254172043),(2089,314724348)] (by decide)
        (primes_cons pr233 (primes_cons pr1103 (primes_cons pr2089 primes_nil))) (by decide +kernel)⟩
  · exact ⟨6,4,1,by decide,by decide,by decide,by decide,
      primitive 30 6 4 1 [(3,558745527),(3,558745527),(7,5603396),(11,537710646),(31,22315278),(151,420747051),(331,1067532644)] (by decide)
        (primes_cons pr3 (primes_cons pr3 (primes_cons pr7 (primes_cons pr11 (primes_cons pr31 (primes_cons pr151 (primes_cons pr331 primes_nil))))))) (by decide +kernel)⟩
  · exact ⟨3,2,1,by decide,by decide,by decide,by decide,
      primitive 31 3 2 1 [(2147483647,2147483642)] (by decide)
        (primes_cons pr2147483647 primes_nil) (by decide +kernel)⟩
  · exact ⟨7,6,2,by decide,by decide,by decide,by decide,
      primitive 32 7 6 2 [(3,1816951926),(5,139525234),(17,1970313134),(257,2223601700),(65537,1748558244)] (by decide)
        (primes_cons pr3 (primes_cons pr5 (primes_cons pr17 (primes_cons pr257 (primes_cons pr65537 primes_nil))))) (by decide +kernel)⟩
  · exact ⟨6,4,1,by decide,by decide,by decide,by decide,
      primitive 33 6 4 1 [(7,1027641206),(23,6765881044),(89,1316957134),(599479,4132226582)] (by decide)
        (primes_cons pr7 (primes_cons pr23 (primes_cons pr89 (primes_cons pr599479 primes_nil)))) (by decide +kernel)⟩
  · exact ⟨8,4,3,by decide,by decide,by decide,by decide,
      primitive 34 8 4 3 [(3,15408381246),(43691,3435876866),(131071,6332700360)] (by decide)
        (primes_cons pr3 (primes_cons pr43691 (primes_cons pr131071 primes_nil))) (by decide +kernel)⟩
  · exact ⟨8,7,1,by decide,by decide,by decide,by decide,
      primitive 35 8 7 1 [(31,12459675639),(71,4371331715),(127,31045937231),(122921,22483081429)] (by decide)
        (primes_cons pr31 (primes_cons pr71 (primes_cons pr127 (primes_cons pr122921 primes_nil)))) (by decide +kernel)⟩
  · exact ⟨8,7,1,by decide,by decide,by decide,by decide,
      primitive 36 8 7 1 [(3,55672441454),(3,55672441454),(3,55672441454),(5,24017282440),(7,68299751508),(13,46087868608),(19,41437733468),(37,20513741702),(73,73850199),(109,57719861761)] (by decide)
        (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr7 (primes_cons pr13 (primes_cons pr19 (primes_cons pr37 (primes_cons pr73 (primes_cons pr109 primes_nil)))))))))) (by decide +kernel)⟩
  · exact ⟨6,4,1,by decide,by decide,by decide,by decide,
      primitive 37 6 4 1 [(223,361733583),(616318177,2041075611)] (by decide)
        (primes_cons pr223 (primes_cons pr616318177 primes_nil)) (by decide +kernel)⟩
  · exact ⟨6,5,1,by decide,by decide,by decide,by decide,
      primitive 38 6 5 1 [(3,226302387248),(524287,128123647268),(174763,96309434642)] (by decide)
        (primes_cons pr3 (primes_cons pr524287 (primes_cons pr174763 primes_nil))) (by decide +kernel)⟩
  · exact ⟨7,4,1,by decide,by decide,by decide,by decide,
      primitive 39 7 4 1 [(7,109668461541),(79,202217065022),(8191,314864183991),(121369,50791618802)] (by decide)
        (primes_cons pr7 (primes_cons pr79 (primes_cons pr8191 (primes_cons pr121369 primes_nil)))) (by decide +kernel)⟩
  · exact ⟨5,4,3,by decide,by decide,by decide,by decide,
      primitive 40 5 4 3 [(3,26385567436),(5,12281077661),(5,12281077661),(11,354476964180),(17,531104708897),(31,265554244692),(41,302941218003),(61681,261906919630)] (by decide)
        (primes_cons pr3 (primes_cons pr5 (primes_cons pr5 (primes_cons pr11 (primes_cons pr17 (primes_cons pr31 (primes_cons pr41 (primes_cons pr61681 primes_nil)))))))) (by decide +kernel)⟩
  · exact ⟨3,2,1,by decide,by decide,by decide,by decide,
      primitive 41 3 2 1 [(13367,1515473622124),(164511353,107434306492)] (by decide)
        (primes_cons pr13367 (primes_cons pr164511353 primes_nil)) (by decide +kernel)⟩
  · exact ⟨7,5,2,by decide,by decide,by decide,by decide,
      primitive 42 7 5 2 [(3,2912807624118),(3,2912807624118),(7,2020761704961),(7,2020761704961),(43,2094468117571),(127,1957224174255),(337,823334838389),(5419,713440074116)] (by decide)
        (primes_cons pr3 (primes_cons pr3 (primes_cons pr7 (primes_cons pr7 (primes_cons pr43 (primes_cons pr127 (primes_cons pr337 (primes_cons pr5419 primes_nil)))))))) (by decide +kernel)⟩
  · exact ⟨6,5,1,by decide,by decide,by decide,by decide,
      primitive 43 6 5 1 [(431,4582028578701),(9719,3996506949266),(2099863,8696126531178)] (by decide)
        (primes_cons pr431 (primes_cons pr9719 (primes_cons pr2099863 primes_nil))) (by decide +kernel)⟩
  · exact ⟨6,5,2,by decide,by decide,by decide,by decide,
      primitive 44 6 5 2 [(3,77716705653),(5,461818226849),(23,14461215064391),(89,11099072830588),(397,6956820646481),(683,8899201338551),(2113,9239435635649)] (by decide)
        (primes_cons pr3 (primes_cons pr5 (primes_cons pr23 (primes_cons pr89 (primes_cons pr397 (primes_cons pr683 (primes_cons pr2113 primes_nil))))))) (by decide +kernel)⟩
  · exact ⟨4,3,1,by decide,by decide,by decide,by decide,
      primitive 45 4 3 1 [(7,19925763682451),(31,14379717506182),(73,29987399959357),(151,3111155157297),(631,24284017381360),(23311,10643042721596)] (by decide)
        (primes_cons pr7 (primes_cons pr31 (primes_cons pr73 (primes_cons pr151 (primes_cons pr631 (primes_cons pr23311 primes_nil)))))) (by decide +kernel)⟩
  · exact ⟨8,7,6,by decide,by decide,by decide,by decide,
      primitive 46 8 7 6 [(3,12739817422914),(47,9091043776787),(178481,44067294661001),(2796203,65714336734961)] (by decide)
        (primes_cons pr3 (primes_cons pr47 (primes_cons pr178481 (primes_cons pr2796203 primes_nil)))) (by decide +kernel)⟩
  · exact ⟨5,4,1,by decide,by decide,by decide,by decide,
      primitive 47 5 4 1 [(2351,9434821365523),(4513,13002510297525),(13264529,116430672409469)] (by decide)
        (primes_cons pr2351 (primes_cons pr4513 (primes_cons pr13264529 primes_nil))) (by decide +kernel)⟩
  · exact ⟨9,7,4,by decide,by decide,by decide,by decide,
      primitive 48 9 7 4 [(3,101580418639119),(3,101580418639119),(5,198091322740323),(7,225441618163726),(13,57636015188211),(17,184715070885533),(97,43776766344148),(241,62903107068888),(257,115814515426451),(673,181849829599515)] (by decide)
        (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr7 (primes_cons pr13 (primes_cons pr17 (primes_cons pr97 (primes_cons pr241 (primes_cons pr257 (primes_cons pr673 primes_nil)))))))))) (by decide +kernel)⟩
  · exact ⟨6,5,4,by decide,by decide,by decide,by decide,
      primitive 49 6 5 4 [(127,432775666468092),(4432676798593,338172582070313)] (by decide)
        (primes_cons pr127 (primes_cons pr4432676798593 primes_nil)) (by decide +kernel)⟩
  · exact ⟨4,3,2,by decide,by decide,by decide,by decide,
      primitive 50 4 3 2 [(3,276937942408524),(11,155357651886712),(31,51957597880485),(251,423416868028157),(601,91813131657556),(1801,357707950551612),(4051,234334654801904)] (by decide)
        (primes_cons pr3 (primes_cons pr11 (primes_cons pr31 (primes_cons pr251 (primes_cons pr601 (primes_cons pr1801 (primes_cons pr4051 primes_nil))))))) (by decide +kernel)⟩
  · exact ⟨6,3,1,by decide,by decide,by decide,by decide,
      primitive 51 6 3 1 [(7,666398760064441),(103,474855495611175),(2143,489149324052251),(11119,1444965567492431),(131071,460119406939485)] (by decide)
        (primes_cons pr7 (primes_cons pr103 (primes_cons pr2143 (primes_cons pr11119 (primes_cons pr131071 primes_nil))))) (by decide +kernel)⟩
  · exact ⟨6,3,1,by decide,by decide,by decide,by decide,
      primitive 52 6 3 1 [(3,81894759401683),(5,506176974996679),(53,1145290710860012),(157,4451505412567559),(1613,1128984095120278),(2731,3239635895256529),(8191,2979869006493271)] (by decide)
        (primes_cons pr3 (primes_cons pr5 (primes_cons pr53 (primes_cons pr157 (primes_cons pr1613 (primes_cons pr2731 (primes_cons pr8191 primes_nil))))))) (by decide +kernel)⟩
  · exact ⟨6,2,1,by decide,by decide,by decide,by decide,
      primitive 53 6 2 1 [(6361,1131769996990405),(69431,4604709405361458),(20394401,6397582312363535)] (by decide)
        (primes_cons pr6361 (primes_cons pr69431 (primes_cons pr20394401 primes_nil))) (by decide +kernel)⟩
  · exact ⟨8,6,3,by decide,by decide,by decide,by decide,
      primitive 54 8 6 3 [(3,4412181687678216),(3,4412181687678216),(3,4412181687678216),(3,4412181687678216),(7,9135519207320026),(19,12453372167688349),(73,5566668496973101),(87211,7120185674197453),(262657,9417913524519716)] (by decide)
        (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr3 (primes_cons pr7 (primes_cons pr19 (primes_cons pr73 (primes_cons pr87211 (primes_cons pr262657 primes_nil))))))))) (by decide +kernel)⟩
  · exact ⟨6,2,1,by decide,by decide,by decide,by decide,
      primitive 55 6 2 1 [(23,22459523809250275),(31,19515384115634541),(89,20005792717433638),(881,5258793516607013),(3191,4419113609525668),(201961,18075959899573247)] (by decide)
        (primes_cons pr23 (primes_cons pr31 (primes_cons pr89 (primes_cons pr881 (primes_cons pr3191 (primes_cons pr201961 primes_nil)))))) (by decide +kernel)⟩
  · exact ⟨7,4,2,by decide,by decide,by decide,by decide,
      primitive 56 7 4 2 [(3,268451972),(5,1101928625232),(17,12607243388382290),(29,29429302956012437),(43,41781319679095338),(113,20763384886841424),(127,14776006954259954),(15790321,12701053829934467)] (by decide)
        (primes_cons pr3 (primes_cons pr5 (primes_cons pr17 (primes_cons pr29 (primes_cons pr43 (primes_cons pr113 (primes_cons pr127 (primes_cons pr15790321 primes_nil)))))))) (by decide +kernel)⟩
  · exact ⟨5,3,2,by decide,by decide,by decide,by decide,
      primitive 57 5 3 2 [(7,80440053957487150),(32377,1746671294440203),(524287,28388943207776058),(1212847,71546313215463499)] (by decide)
        (primes_cons pr7 (primes_cons pr32377 (primes_cons pr524287 (primes_cons pr1212847 primes_nil)))) (by decide +kernel)⟩
  · exact ⟨6,5,1,by decide,by decide,by decide,by decide,
      primitive 58 6 5 1 [(3,151888728628218818),(59,67259948691530880),(233,91324267922132639),(1103,90896956851894921),(2089,214399431763558592),(3033169,271227272719880029)] (by decide)
        (primes_cons pr3 (primes_cons pr59 (primes_cons pr233 (primes_cons pr1103 (primes_cons pr2089 (primes_cons pr3033169 primes_nil)))))) (by decide +kernel)⟩
  · exact ⟨7,4,2,by decide,by decide,by decide,by decide,
      primitive 59 7 4 2 [(179951,422900146718470417),(3203431780337,340976275390835827)] (by decide)
        (primes_cons pr179951 (primes_cons pr3203431780337 primes_nil)) (by decide +kernel)⟩
  · exact ⟨5,4,2,by decide,by decide,by decide,by decide,
      primitive 60 5 4 2 [(3,828587425573367773),(3,828587425573367773),(5,447226888038473623),(5,447226888038473623),(7,22422715006036986),(11,892992958359907900),(13,319621331780065362),(31,87146196054038672),(41,166711078146186170),(61,1096294272816529634),(151,244392852590865303),(331,12715858799126644),(1321,171391045957575739)] (by decide)
        (primes_cons pr3 (primes_cons pr3 (primes_cons pr5 (primes_cons pr5 (primes_cons pr7 (primes_cons pr11 (primes_cons pr13 (primes_cons pr31 (primes_cons pr41 (primes_cons pr61 (primes_cons pr151 (primes_cons pr331 (primes_cons pr1321 primes_nil))))))))))))) (by decide +kernel)⟩
  · exact ⟨5,2,1,by decide,by decide,by decide,by decide,
      primitive 61 5 2 1 [(2305843009213693951,2305843009213693922)] (by decide)
        (primes_cons pr2305843009213693951 primes_nil) (by decide +kernel)⟩
  · exact ⟨6,5,3,by decide,by decide,by decide,by decide,
      primitive 62 6 5 3 [(3,1841188173273678718),(715827883,278001912557194016),(2147483647,4266490251126015124)] (by decide)
        (primes_cons pr3 (primes_cons pr715827883 (primes_cons pr2147483647 primes_nil))) (by decide +kernel)⟩
  · exact ⟨5,4,1,by decide,by decide,by decide,by decide,
      primitive 63 5 4 1 [(7,5268438880950617613),(7,5268438880950617613),(73,8864549994896338206),(127,6620895565497105080),(337,879644549933984298),(649657,2952289719135593538),(92737,4763717380536546516)] (by decide)
        (primes_cons pr7 (primes_cons pr7 (primes_cons pr73 (primes_cons pr127 (primes_cons pr337 (primes_cons pr649657 (primes_cons pr92737 primes_nil))))))) (by decide +kernel)⟩
  · exact ⟨4,3,1,by decide,by decide,by decide,by decide,
      primitive 64 4 3 1 [(3,1858076378458151938),(5,13279093613986655127),(17,88670320258251612),(257,17062698742014672638),(641,6878206139421252571),(65537,169927546495942853),(6700417,13712154023323248779)] (by decide)
        (primes_cons pr3 (primes_cons pr5 (primes_cons pr17 (primes_cons pr257 (primes_cons pr641 (primes_cons pr65537 (primes_cons pr6700417 primes_nil))))))) (by decide +kernel)⟩

/-- All multiplicative lifts of these sixty seeds, with no restriction on the
number of primes or their exponents. -/
theorem small_lifts (d t : ℕ) (hd : 5 ≤ d) (hu : d ≤ 64) (ht : 0 < t)
    (hs : ∀ q : ℕ, q.Prime → q ∣ t → q ∣ 2^d-1) :
    ∃ a b c : ℕ, 0 < c ∧ c < b ∧ b < a ∧ a < d*t ∧
      Irreducible (X^(d*t) + X^a + X^b + X^c + 1 : (ZMod 2)[X]) := by
  obtain ⟨a,b,c,hc,hcb,hba,had,hf⟩ := seeds d hd hu
  have h : 1 ≤ 2^d := Nat.one_le_two_pow
  exact penta_lift (m := 1) hc hcb hba had (by omega) hf
    (orderOf_two_pow_sub_one (by omega)) ht (fun q hq hqt => ⟨hs q hq hqt,hq.not_dvd_one⟩)

lemma zmod_pow {e n : ℕ} : (2 : ZMod e)^n = 1 ↔ e ∣ 2^n-1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow,
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero]

/-- Read the actual order of the root. We need only its full q-part. -/
lemma one_prime {P : (ZMod 2)[X]} {d q : ℕ} (hd : 0 < d) (hq : q.Prime)
    (hdeg : P.natDegree = d) (hP : Irreducible P) (hz : P.eval 0 = 1)
    (hdiv : q ∣ 2^d-1) (hn : ¬ P ∣ X^((2^d-1)/q)-1) :
    ∃ e m : ℕ, 2^d = 1+e*m ∧ orderOf (2 : ZMod e) = d ∧ q ∣ e ∧ ¬ q ∣ m ∧
      P ∣ cyclotomic e (ZMod 2) := by
  let _ : Fact (Irreducible P) := ⟨hP⟩
  let x := AdjoinRoot.root P
  have hx : IsUnit x := by
    obtain ⟨u,hu⟩ := X_sub_C_dvd_sub_C_eval (p := P) (a := 0)
    have h := congrArg (AdjoinRoot.mk P) hu
    simp only [hz,map_sub,map_mul,map_one,map_zero,AdjoinRoot.mk_self,
      AdjoinRoot.mk_X,zero_sub,sub_zero] at h
    exact IsUnit.of_mul_eq_one (-(AdjoinRoot.mk P u)) (by rw [mul_neg,← h,neg_neg])
  let e := orderOf x
  have eq (n : ℕ) : d ∣ n ↔ (2 : ZMod e)^n = 1 := by
    rw [zmod_pow, ← hdeg, hP.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X,
      Nat.card_zmod, ← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X, sub_eq_zero]
    change x^(2^n) = x ↔ orderOf x ∣ 2^n-1
    rw [orderOf_dvd_iff_pow_eq_one]
    have he : x^(2^n-1)*x = x^(2^n) := by rw [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow]
    constructor
    · intro h
      exact hx.mul_right_cancel (he.trans (h.trans (one_mul x).symm))
    · intro h
      rw [← he,h,one_mul]
  have oe : orderOf (2 : ZMod e) = d :=
    Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ((eq d).mp dvd_rfl))
      ((eq _).mpr (pow_orderOf_eq_one _))
  have ed : e ∣ 2^d-1 := zmod_pow.mp ((eq d).mp dvd_rfl)
  have pe : 0 < e := Nat.pos_of_dvd_of_pos ed (Nat.sub_pos_of_lt (Nat.one_lt_two_pow hd.ne'))
  have notdiv : ¬ e ∣ (2^d-1)/q := by
    intro he
    apply hn
    rw [← AdjoinRoot.mk_eq_zero,map_sub,map_pow,map_one,AdjoinRoot.mk_X,sub_eq_zero]
    exact orderOf_dvd_iff_pow_eq_one.mp he
  obtain ⟨m,em⟩ := ed
  have nq : ¬ q ∣ m := by
    intro qm
    apply notdiv
    rw [Nat.dvd_div_iff_mul_dvd hdiv,em,mul_comm q e]
    exact mul_dvd_mul_left e qm
  have qe : q ∣ e := (hq.dvd_mul.mp (em ▸ hdiv : q ∣ e*m)).resolve_right nq
  refine ⟨e,m,by have := Nat.one_le_two_pow (n := d); omega,oe,qe,nq,?_⟩
  refine dvd_cyc_of_primitive pe P (by change x^(orderOf x+1) = x; rw [pow_succ,pow_orderOf_eq_one,one_mul]) hx ?_
  intro p hp hdv
  rw [isUnit_iff_ne_zero, sub_ne_zero]
  intro h
  have hle := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd pe hdv) hp.pos)
    (show e ∣ e/p from orderOf_dvd_of_pow_eq_one h)
  exact (Nat.div_lt_self pe hp.one_lt).not_ge hle

lemma descend {d q : ℕ} (h1 : H1) (h2 : H2) (hd : 5 ≤ d) (hq : q.Prime)
    (hm : q ∣ 2^d-1) (k : ℕ) (hk : 0 < k) :
    ∃ D t e m a b c : ℕ, (4 ≤ D ∧ 1 < t ∧ d*q^k = D*t ∧ 2^D = 1+e*m ∧
      orderOf (2 : ZMod e) = D ∧ (∀ r : ℕ, r.Prime → r ∣ t → r ∣ e ∧ ¬ r ∣ m)) ∧
      0 < c ∧ c < b ∧ b < a ∧ a < D ∧
      (X^D + X^a + X^b + X^c + 1 : (ZMod 2)[X]) ∣ cyclotomic e (ZMod 2) := by
  induction d using Nat.strong_induction_on generalizing k with
  | h d ih =>
    have pack (e m a b c : ℕ) (eq : 2^d = 1 + e*m) (ord : orderOf (2 : ZMod e) = d)
        (qe : q ∣ e) (qm : ¬ q ∣ m) (hc : 0 < c) (hcb : c < b) (hba : b < a) (had : a < d)
        (hf : (X^d + X^a + X^b + X^c + 1 : (ZMod 2)[X]) ∣ cyclotomic e (ZMod 2)) :
    ∃ D t e m a b c : ℕ, (4 ≤ D ∧ 1 < t ∧ d*q^k = D*t ∧ 2^D = 1+e*m ∧
      orderOf (2 : ZMod e) = D ∧ (∀ r : ℕ, r.Prime → r ∣ t → r ∣ e ∧ ¬ r ∣ m)) ∧
      0 < c ∧ c < b ∧ b < a ∧ a < D ∧
      (X^D + X^a + X^b + X^c + 1 : (ZMod 2)[X]) ∣ cyclotomic e (ZMod 2) := by
      refine ⟨d,q^k,e,m,a,b,c,⟨by omega,Nat.one_lt_pow hk.ne' hq.one_lt,rfl,eq,ord,?_⟩,hc,hcb,hba,had,hf⟩
      intro r hr hrq
      have h := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hrq)
      exact h.symm ▸ (show q ∣ e ∧ ¬ q ∣ m from ⟨qe,qm⟩)
    by_cases small : d ≤ 64
    · obtain ⟨a,b,c,hc,hcb,hba,had,hf⟩ := seeds d hd small
      exact pack (2^d-1) 1 a b c (by have := Nat.one_le_two_pow (n := d); omega)
        (orderOf_two_pow_sub_one (by omega)) hm hq.not_dvd_one hc hcb hba had hf
    by_cases hdq : q ∣ d
    · obtain ⟨s,hs⟩ := hdq
      have sp : 0 < s := Nat.pos_of_ne_zero (by intro z; rw [z,mul_zero] at hs; omega)
      have sl : s < d := by rw [hs]; exact lt_mul_of_one_lt_left sp hq.one_lt
      have hsm : q ∣ 2^s-1 := by
        let _ : Fact (q.Prime) := ⟨hq⟩
        have h := zmod_pow.mpr hm
        rw [hs,mul_comm,pow_mul,ZMod.pow_card] at h
        exact zmod_pow.mp h
      have hs5 : 5 ≤ s := by
        by_contra! h
        have le := Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.one_lt_two_pow sp.ne')) hsm
        have hq15 : q ≤ 15 := by have := Nat.pow_le_pow_right (by decide : 0 < 2) (show s ≤ 4 by omega); omega
        have := Nat.mul_le_mul hq15 (show s ≤ 4 by omega)
        omega
      have prev := ih s sl hs5 hsm (k+1) (by omega)
      rw [show d*q^k = s*q^(k+1) by rw [hs,pow_succ]; ring]
      exact prev
    have ordle : orderOf (2 : ZMod q) ≤ d := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one (zmod_pow.mpr hm))
    have remain : ∃ a b c : ℕ, 0 < c ∧ c < b ∧ b < a ∧ a < d ∧
        let f := (X^d + X^a + X^b + X^c + 1 : (ZMod 2)[X])
        Irreducible f ∧ ¬ f ∣ X^((2^d-1)/q) - 1 := by
      rcases ordle.eq_or_lt with h | h
      · exact h1 d q (by omega) hq hm hdq h
      · exact h2 d q (by omega) hq hm hdq h
    obtain ⟨a,b,c,hc,hcb,hba,had,irr,avoid⟩ := remain
    have deg : (X^d + X^a + X^b + X^c + 1 : (ZMod 2)[X]).natDegree = d := by
      compute_degree!
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        simp
      all_goals omega
    obtain ⟨e,m,eq,ord,qe,qm,hf⟩ := one_prime (by omega) hq deg irr
      (by simp [show d ≠ 0 by omega, show a ≠ 0 by omega, show b ≠ 0 by omega,hc.ne']) hm avoid
    exact pack e m a b c eq ord qe qm hc hcb hba had hf

theorem main : H1 → H2 → OMA.R_oeis_a344146_R1_H2_R1.H2 := by
  intro h1 h2 n hn lift
  obtain ⟨d,t,e,m,hd,ht,rfl,hm,_,support⟩ := lift
  obtain ⟨q,hq,hqt⟩ := Nat.exists_prime_and_dvd ht.ne'
  have hqe := (support q hq hqt).1
  have hqd : q ∣ 2^d-1 := by rw [hm, Nat.add_sub_cancel_left]; exact hqe.trans (dvd_mul_right e m)
  obtain ⟨v,hv⟩ := hqt
  have vp : 0 < v := Nat.pos_of_ne_zero (by intro z; rw [z,mul_zero] at hv; omega)
  have hqv : q ∣ 2^(d*v)-1 := hqd.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_right d v))
  have he : d*t = d*v*q^1 := by rw [hv,pow_one]; ring
  have h5 : 5 ≤ d*v := by
    by_contra! h
    have pos : 0 < d*v := Nat.mul_pos (by omega) vp
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.one_lt_two_pow pos.ne')) hqv
    have bound := Nat.pow_le_pow_right (by decide : 0 < 2) (show d*v ≤ 4 by omega)
    have := Nat.mul_le_mul (show d*v ≤ 4 by omega) (show q ≤ 15 by omega)
    rw [pow_one] at he
    have := hn.1
    omega
  rw [he]
  exact descend h1 h2 h5 hq hqv 1 (by decide)

end OMA.R_oeis_a344146_R1_H2_R1_H2_R1
