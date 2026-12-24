import OMAReductions.R_mo_498971_R3
import Mathlib

/-
# Wagstaff tests at shorter indices

Credit: @William7743 with OpenAI Codex. Reduction of H2 in @bigdegenenergy's
third reduction of the problem stated by @JeremyDevs from MathOverflow 498971.
The remaining range starts at p = 3539.

Put N = (2^p+1)/3 and M = (N+1)/4. If composite N passes at M, take the
least positive divisor D of M that passes modulo the full N. Each prime
power R in D must be detected by a local order. The odd Chebyshev
polynomial has linear coefficient plus or minus its index. This lets us
transfer a shortening at every prime factor to the full modulus without
assuming squarefreeness. The two complementary factors of N then give
the progressions in H1 and H2.

Multiply (q-1)/2 for split primes and (q+1)/2 for inert primes q, with
multiplicity. The product B is a multiple of 2D and is smaller than 2M.
If a split prime occurs we get 7pD < M. With only inert primes, the
linear terms in N+1-2B cancel modulo p^2 and we get p^2 D < M.
These two shorter-index exclusion problems remain open. The necessity
direction is unconditional. The bounded range uses a two-bit recurrence,
period witnesses and Pocklington certificates, all checked by the kernel.

Local order background and credit for the Single-Pass approach by
A. Dolotov, https://github.com/dolonet/wagstaff-chebyshev .
The lifting and global product arguments here do not assume the
Single-Pass Conjecture. Factor data for some larger n-1 certificates
come from the Cunningham Project, https://homes.cerias.purdue.edu/~ssw/cun/ .
The certificate proof checks the relevant factorizations and primality.
-/

namespace OMA.R_mo_498971_R3_H2_R1

/-- A split prime is present. Rule out passes at the shorter indices
with all the required complementary factors. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → 3539 ≤ p →
    let N : ℕ := (2^p+1)/3
    let M : ℕ := (2^(p-2)+1)/3
    (∃ q : ℕ, q.Prime ∧ q ∣ N ∧ q%8=1) →
    ∀ D : ℕ, 1 < D → D ∣ M → 7*p*D < M → N ≤ 3*6^(D-1) →
      (∀ r e : ℕ, r.Prime → 0 < e → r^e ∣ D →
        let R := r^e
        ∃ u v : ℕ, 0 < u ∧ 0 < v ∧
          N=(4*R*u-1)*(8*p*R*v+1) ∧
          M/R=u+2*p*v*(4*R*u-1) ∧ u%(2*p)=(M/R)%(2*p)) →
      ¬ (N:ℤ) ∣ (Polynomial.Chebyshev.T ℤ (D:ℤ)).eval 3

/-- In the all-inert case first-order cancellation saves a second
factor of the exponent in the range of indices. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → 3539 ≤ p →
    let N : ℕ := (2^p+1)/3
    let M : ℕ := (2^(p-2)+1)/3
    (∀ q : ℕ, q.Prime → q ∣ N → q%8=3) →
    ∀ D : ℕ, 1 < D → D ∣ M → p^2*D < M → N ≤ 3*6^(D-1) →
      (∀ r e : ℕ, r.Prime → 0 < e → r^e ∣ D →
        let R := r^e
        ∃ u v : ℕ, 0 < u ∧ 0 < v ∧
          N=(4*R*u-1)*(8*p*R*v+1) ∧
          M/R=u+2*p*v*(4*R*u-1) ∧ u%(2*p)=(M/R)%(2*p)) →
      ¬ (N:ℤ) ∣ (Polynomial.Chebyshev.T ℤ (D:ℤ)).eval 3

open Polynomial Polynomial.Chebyshev
open scoped QuadraticAlgebra

/- Local identities adapted from @UlteriorAI's reduction R2 of the same
parent problem, reusing the trace, Frobenius and elementary order lemmas.
The local approach is due to Alexey Dolotov. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8a2b6ad3f0f496ae105a618a475c4b06bf425811/reductions/mo-498971.R2.lean (via LTS Wiki)

/-- Twice the Chebyshev value times the unit power is its squared power plus one. -/
lemma trace_product {A : Type*} [CommRing A] (a b : A)
    (hab : a * b = 1) (hs : a + b = 2 * 3) (m : ℕ) :
    2 * (((Chebyshev.T ℤ (m : ℤ)).eval 3 : ℤ) : A) * a ^ m = a ^ (2 * m) + 1 := by
  have tr : a ^ m + b ^ m = 2 * (((Chebyshev.T ℤ (m : ℤ)).eval 3 : ℤ) : A) := by
    calc
      a ^ m + b ^ m = (dickson 1 (1 : A) m).eval (a + b) :=
        (dickson_one_one_eval_add_inv a b hab m).symm
      _ = (Chebyshev.C A (m : ℤ)).eval (2 * 3) := by
        rw [dickson_one_one_eq_chebyshev_C, hs]
      _ = ((Chebyshev.C A (m : ℤ)).comp (2 * X)).eval 3 := by simp
      _ = 2 * (((Chebyshev.T ℤ (m : ℤ)).eval 3 : ℤ) : A) := by
        rw [Chebyshev.C_comp_two_mul_X]
        have h := Chebyshev.algebraMap_eval_T (R' := A) (3 : ℤ) (m : ℤ)
        simpa using congrArg (fun x : A => 2 * x) h.symm
  rw [← tr, add_mul, ← pow_add, ← mul_pow, mul_comm b a, hab, one_pow, two_mul]

lemma local_trace (q m : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) :
    (q : ℤ) ∣ (Chebyshev.T ℤ (m : ℤ)).eval 3 ↔
      (⟨3, 2⟩ : QuadraticAlgebra (ZMod q) 2 0) ^ (2 * m) = -1 := by
  have : Fact q.Prime := ⟨hq⟩
  let A := QuadraticAlgebra (ZMod q) 2 0
  let a : A := ⟨3, 2⟩
  let b : A := ⟨3, -2⟩
  let z : ℤ := (Chebyshev.T ℤ (m : ℤ)).eval 3
  have hab : a * b = 1 := by ext <;> norm_num [a, b, A]
  have hs : a + b = 2 * 3 := by ext <;> norm_num [a, b, A]
  have h := trace_product a b hab hs m
  change 2 * (z : A) * a ^ m = a ^ (2 * m) + 1 at h
  change (q : ℤ) ∣ z ↔ a ^ (2 * m) = -1
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro hz
    have hza : (z : A) = 0 := by
      apply QuadraticAlgebra.ext
      · exact hz
      · rfl
    rw [hza, mul_zero, zero_mul] at h
    linear_combination -h
  · intro ha
    have hzero : 2 * (z : A) = 0 := calc
      2 * (z : A) = (2 * (z : A) * a ^ m) * b ^ m := by
        rw [mul_assoc, ← mul_pow, hab, one_pow, mul_one]
      _ = 0 := by rw [h, ha, neg_add_cancel, zero_mul]
    have hz : (2 : ZMod q) * (z : ZMod q) = 0 := by
      simpa [A] using congrArg QuadraticAlgebra.re hzero
    have h2 : (2 : ZMod q) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
    exact (mul_eq_zero.mp hz).resolve_left h2

/-- At a prime 3 modulo 8, Frobenius conjugates 1 + √2 to 1 - √2. -/
lemma prime_passes (q m : ℕ) (hq : q.Prime) (h8 : q % 8 = 3) (hm : q + 1 = 4 * m) :
    (q : ℤ) ∣ (Chebyshev.T ℤ (m : ℤ)).eval 3 := by
  have : Fact q.Prime := ⟨hq⟩
  let A := QuadraticAlgebra (ZMod q) 2 0
  let t : A := QuadraticAlgebra.omega
  have : CharP A q := charP_of_injective_algebraMap
    (QuadraticAlgebra.algebraMap_injective (R := ZMod q) (a := 2) (b := 0)) q
  have ht : t ^ 2 = 2 := by
    rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    simp only [map_ofNat, map_zero, zero_mul, add_zero]
  have h2 : (2 : ZMod q) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; omega)
  have hns : ¬ IsSquare (2 : ZMod q) := by
    rw [ZMod.exists_sq_eq_two_iff (by omega)]
    omega
  have hp : (2 : ZMod q) ^ (q / 2) = -1 := by
    rcases ZMod.pow_div_two_eq_neg_one_or_one q h2 with h | h
    · exact False.elim (hns ((ZMod.euler_criterion q h2).mpr h))
    · exact h
  have hpA : (2 : A) ^ (q / 2) = -1 := by
    simpa only [map_pow, map_ofNat, map_neg, map_one] using congrArg (algebraMap (ZMod q) A) hp
  have htq : t ^ q = -t := calc
    t ^ q = t ^ (2 * (q / 2) + 1) := by congr 1; omega
    _ = -t := by rw [pow_succ, pow_mul, ht, hpA, neg_one_mul]
  have hf : (1 + t) ^ q = 1 - t := by
    rw [add_pow_char, one_pow, htq, sub_eq_add_neg]
  have hnorm : (1 + t) ^ (q + 1) = -1 := by
    rw [pow_succ, hf]
    linear_combination -ht
  have hunit : (1 + t) ^ 2 = (⟨3, 2⟩ : A) := by
    ext <;> norm_num [pow_two, t, A]
  apply (local_trace q m hq (by omega)).mpr
  rw [← hunit, ← pow_mul, ← hnorm]
  congr 1
  omega

lemma neg_two_power (t k : ℕ) (hk : Odd k) :
    (-2 : ZMod t) ^ k = 1 ↔ t ∣ 2 ^ k + 1 := by
  rw [hk.neg_pow, ← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor <;> intro h <;> linear_combination -h

lemma times_three (k : ℕ) (hk : Odd k) : 3 * ((2 ^ k + 1) / 3) = 2 ^ k + 1 := by
  apply Nat.mul_div_cancel'
  apply (neg_two_power 3 k hk).mp
  rw [show (-2 : ZMod 3) = 1 by decide, one_pow]

/-- For p > 3, cancelling the factor 3 removes it altogether. -/
lemma three_not_dvd {p N : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (ho : Odd p)
    (hN : 3 * N = 2 ^ p + 1) : ¬ 3 ∣ N := by
  rintro ⟨k, hk⟩
  have h9 : 9 ∣ 2 ^ p + 1 := ⟨k, by omega⟩
  have h := orderOf_dvd_of_pow_eq_one ((neg_two_power 9 p ho).mpr h9)
  have h3 : orderOf (-2 : ZMod 9) = 3 :=
    orderOf_eq_prime (by decide) (by decide)
  rw [h3] at h
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
  omega

lemma order_quarter {M : Type*} [Monoid M] {a : M} {m : ℕ}
    (hfull : a ^ (4 * m) = 1) (hhalf : a ^ (2 * m) ≠ 1) :
    ∃ d : ℕ, orderOf a = 4 * d ∧ d ∣ m := by
  obtain ⟨c, hc⟩ := orderOf_dvd_of_pow_eq_one hfull
  have hnot : ¬ orderOf a ∣ 2 * m := fun h => hhalf (orderOf_dvd_iff_pow_eq_one.mp h)
  have hcOdd : Odd c := by
    rcases Nat.even_or_odd c with ⟨k, hk⟩ | ho
    · exfalso
      apply hnot
      refine ⟨k, ?_⟩
      rw [hk, Nat.mul_add] at hc
      omega
    · exact ho
  have hcop : Nat.Coprime 4 c := by
    simpa using hcOdd.coprime_two_left.pow_left 2
  have h4 : 4 ∣ orderOf a := hcop.dvd_of_dvd_mul_right (by rw [← hc]; exact dvd_mul_right _ _)
  obtain ⟨d, hd⟩ := h4
  refine ⟨d, hd, c, ?_⟩
  rw [hd, Nat.mul_assoc] at hc
  omega

lemma base_order {p N q : ℕ} (hp : p.Prime) (hpo : Odd p) (hq : q.Prime)
    (hq3 : q ≠ 3) (hN : 3 * N = 2 ^ p + 1) :
    q ∣ N ↔ orderOf (-2 : ZMod q) = p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [orderOf_eq_prime_iff, neg_two_power _ _ hpo, ← hN]
  have hnot : ¬ q ∣ 3 := fun h => hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h)
  constructor
  · intro hd
    refine ⟨dvd_mul_of_dvd_right hd 3, ?_⟩
    intro h
    have hz : (3 : ZMod q) = 0 := by linear_combination -h
    exact hnot ((ZMod.natCast_eq_zero_iff 3 q).mp (by exact_mod_cast hz))
  · exact fun h => (hq.dvd_mul.mp h.1).resolve_left hnot

lemma factor_residue {p q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hpo : Odd p)
    (horder : orderOf (-2 : ZMod q) = p) : q % 8 = 1 ∨ q % 8 = 3 := by
  have : Fact q.Prime := ⟨hq⟩
  have hbase : (-2 : ZMod q) ^ p = 1 := horder ▸ pow_orderOf_eq_one _
  apply (ZMod.exists_sq_eq_neg_two_iff hq2).mp
  obtain ⟨k, hk⟩ := hpo
  refine ⟨(-2 : ZMod q) ^ (k + 1), ?_⟩
  rw [← pow_add, show k + 1 + (k + 1) = p + 1 by omega, pow_succ, hbase, one_mul]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8a2b6ad3f0f496ae105a618a475c4b06bf425811/reductions/mo-498971.R1.lean (via LTS Wiki)
-- Arithmetic identity from @ellisjr.
lemma arith (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    ((2 ^ p + 1) / 3) % 8 = 3 ∧ (2 ^ p + 1) / 3 + 1 = 4 * ((2 ^ (p - 2) + 1) / 3) := by
  obtain ⟨k, hk⟩ := hodd
  have h2 := hp.two_le
  obtain ⟨j, rfl⟩ : ∃ j, p = 2 * j + 3 := ⟨k - 1, by omega⟩
  have e1 : 2 * j + 3 - 2 = 2 * j + 1 := by omega
  rw [e1]
  have hy : 2 ^ (2 * j) = 4 ^ j := by rw [pow_mul]; norm_num
  have a1 : 2 ^ (2 * j + 1) = 2 ^ (2 * j) * 2 := pow_succ _ _
  have a3 : 2 ^ (2 * j + 3) = 2 ^ (2 * j) * 8 := by rw [pow_add]; norm_num
  have h3 : 4 ^ j % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  rw [a1, a3, hy]
  generalize 4 ^ j = x at h3
  omega

/-- The extra exponent factor in the progression is available on both
sides of a factorization, including the possibly composite cofactor. -/
lemma exponent_congruence {p N : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hN : 3*N=2^p+1) (hn : 1 < N) : p ∣ N-1 := by
  have : Fact p.Prime := ⟨hp⟩
  have nz : (3 : ZMod p) ≠ 0 := by
    intro bad
    have d := (ZMod.natCast_eq_zero_iff 3 p).mp (by norm_num;exact bad)
    have := Nat.le_of_dvd (by norm_num : 0 < 3) d
    omega
  have modp := congrArg (fun z : ℕ => (z:ZMod p)) hN
  push_cast at modp
  rw [ZMod.pow_card] at modp
  have eq : (N:ZMod p)=1 := by
    apply mul_left_cancel₀ nz
    rw [modp]
    ring
  apply (ZMod.natCast_eq_zero_iff (N-1) p).mp
  rw [Nat.cast_sub (by omega),eq,Nat.cast_one,sub_self]

lemma prime_data {p q N : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hpo : Odd p)
    (hN : 3*N=2^p+1) (h8 : N%8=3) (hq : q.Prime) (hd : q ∣ N) :
    (q%8=1 ∨ q%8=3) ∧ p ∣ q-1 := by
  have q3 : q≠3 := by rintro rfl; exact three_not_dvd hp h5 hpo hN hd
  have q2 : q≠2 := by rintro rfl;omega
  have h := (base_order hp hpo hq q3 hN).mp hd
  have : Fact q.Prime := ⟨hq⟩
  have nz : (-2:ZMod q)≠0 := neg_ne_zero.mpr
    (Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n]))
  exact ⟨factor_residue hq q2 hpo h,h ▸ ZMod.orderOf_dvd_card_sub_one nz⟩

lemma complementary {p q c N : ℕ} (hq : 1 < q) (hc : 1 < c) (eq : N=q*c)
    (pn : p ∣ N-1) (pq : p ∣ q-1) : p ∣ c-1 := by
  have qp : 1 ≡ q [MOD p] := (Nat.modEq_iff_dvd' (by omega)).mpr pq
  have nn : 1 ≡ N [MOD p] := (Nat.modEq_iff_dvd' (by nlinarith)).mpr pn
  have h : c ≡ N [MOD p] := by simpa [eq] using qp.mul_right c
  exact (Nat.modEq_iff_dvd' (by omega : 1 ≤ c)).mp (nn.trans h.symm)

/-- If 4R divides a local order, both factors of the modulus gain a
congruence. The factor 1 modulo 8 is actually 1 modulo 8pR. -/
lemma amplify_modulus {p R N y : ℕ}
    (hp : p.Prime) (h5 : 5 ≤ p) (po : Odd p) (pn : p ∣ N-1)
    (hn : 1 < N) (mult : 4*R ∣ N+1) (odd : Odd R)
    (py : p ∣ y-1) (hy : y%8=1) (dy : 4*R ∣ y-1) :
    8*p*R ∣ y-1 := by
  have cop : p.Coprime R := by
    apply hp.coprime_iff_not_dvd.mpr
    intro d
    have ep : p ∣ N+1 := (dvd_mul_of_dvd_right d 4).trans mult
    have sub := Nat.dvd_sub ep pn
    rw [show N+1-(N-1)=2 by omega] at sub
    have := Nat.le_of_dvd (by decide : 0 < 2) sub
    omega
  have eight : 8 ∣ y-1 := by omega
  have cr : Nat.Coprime 8 (p*R) := by
    have h := (po.mul odd).coprime_two_left.pow_left 3
    exact h
  rw [mul_assoc]
  exact cr.mul_dvd_of_dvd_of_dvd eight
    (cop.mul_dvd_of_dvd_of_dvd py ((dvd_mul_left R 4).trans dy))

lemma factor_pair {p q c R N : ℕ}
    (hp : p.Prime) (h5 : 5 ≤ p) (po : Odd p) (pn : p ∣ N-1) (hn8 : N%8=3)
    (mult : 4*R ∣ N+1) (ro : Odd R) (hq : 1 < q) (hc : 1 < c)
    (eq : N=q*c) (pq : p ∣ q-1)
    (branch : (q%8=1 ∧ 4*R ∣ q-1) ∨ (q%8=3 ∧ 4*R ∣ q+1)) :
    ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ N=x*y ∧ 4*R ∣ x+1 ∧ 8*p*R ∣ y-1 := by
  have res : (q%8)*(c%8)%8=3 := by rw [← Nat.mul_mod,← eq];exact hn8
  rcases branch with ⟨h,d⟩|⟨h,d⟩
  · refine ⟨c,q,hc,hq,eq.trans (mul_comm _ _),?_,
      amplify_modulus hp h5 po pn (by omega) mult ro pq h d⟩
    have sub := Nat.dvd_sub mult (dvd_mul_of_dvd_left d c)
    have lc : c ≤ q*c := Nat.le_mul_of_pos_left c (by omega)
    rwa [show N+1-(q-1)*c=c+1 by rw [eq,Nat.sub_mul,one_mul];omega] at sub
  · rw [h] at res
    have py := complementary hq hc eq pn pq
    have sub := Nat.dvd_sub (dvd_mul_of_dvd_left d c) mult
    rw [show (q+1)*c-(N+1)=c-1 by rw [eq,add_mul,one_mul];omega] at sub
    exact ⟨q,c,hq,hc,eq,d,amplify_modulus hp h5 po pn (by omega) mult ro py
      (by omega) sub⟩

/-- The two Frobenius branches, using the norm-one unit in both cases. -/
lemma frob_group {q : ℕ} (hq : q.Prime) (rest : q%8=1 ∨ q%8=3) :
    (q%8=1 ∧ orderOf (⟨3,2⟩ : QuadraticAlgebra (ZMod q) 2 0) ∣ q-1) ∨
    (q%8=3 ∧ orderOf (⟨3,2⟩ : QuadraticAlgebra (ZMod q) 2 0) ∣ q+1) := by
  have : Fact q.Prime := ⟨hq⟩
  let A := QuadraticAlgebra (ZMod q) 2 0
  let t : A := QuadraticAlgebra.omega
  let a : A := ⟨3,2⟩
  have : CharP A q := charP_of_injective_algebraMap
    (QuadraticAlgebra.algebraMap_injective (R := ZMod q) (a := 2) (b := 0)) q
  have ht : t ^ 2 = 2 := by
    rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    simp only [map_ofNat, map_zero, zero_mul, add_zero]
  have u : (1+t)^2=a := by ext <;> norm_num [pow_two,t,a,A]
  have hp := hq.two_le
  have h2 : (2 : ZMod q) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n];omega)
  have child : t^q=(2:A)^(q/2)*t := calc
    t^q = t^(2*(q/2)+1) := by congr 1;omega
    _ = (2:A)^(q/2)*t := by rw [pow_succ,pow_mul,ht]
  rcases rest with h|h
  · have sq : IsSquare (2 : ZMod q) := (ZMod.exists_sq_eq_two_iff (by omega)).mpr (by omega)
    have p2 := (ZMod.euler_criterion q h2).mp sq
    have lift : (2:A)^(q/2)=1 := by
      simpa only [map_pow,map_ofNat,map_one] using congrArg (algebraMap (ZMod q) A) p2
    have hf : (1+t)^q=1+t := by rw [add_pow_char,one_pow,child,lift,one_mul]
    have unit : (1+t)*(t-1)=1 := by linear_combination ht
    have sub : (1+t)^(q-1)=1 := by
      have v := congrArg (fun z : A => z*(t-1)) hf
      have hq' : (1+t)^q=(1+t)^(q-1)*(1+t) := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
      change (1+t)^q*(t-1)=(1+t)*(t-1) at v
      rwa [hq',mul_assoc,unit,mul_one] at v
    left
    refine ⟨h,orderOf_dvd_of_pow_eq_one ?_⟩
    change a^(q-1)=1
    rw [← u,pow_right_comm,sub,one_pow]
  · have p2 : (2 : ZMod q) ^ (q / 2) = -1 := by
      rcases ZMod.pow_div_two_eq_neg_one_or_one q h2 with g|g
      · have a' := (ZMod.exists_sq_eq_two_iff (p:=q) (by omega)).mp
          ((ZMod.euler_criterion q h2).mpr g)
        omega
      · exact g
    have lift : (2:A)^(q/2)= -1 := by
      simpa only [map_pow,map_ofNat,map_neg,map_one] using congrArg (algebraMap (ZMod q) A) p2
    have hf : (1+t)^q=1-t := by rw [add_pow_char,one_pow,child,lift,neg_one_mul,sub_eq_add_neg]
    have next : (1+t)^(q+1)= -1 := by rw [pow_succ,hf];linear_combination -ht
    right
    refine ⟨h,orderOf_dvd_of_pow_eq_one ?_⟩
    change a^(q+1)=1
    rw [← u,pow_right_comm,next]
    norm_num

lemma local_rank {q n : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hn : 0 < n)
    (pass : (q : ℤ) ∣ (T ℤ (n:ℤ)).eval 3) :
    ∃ d : ℕ, 0 < d ∧ d ∣ n ∧
      orderOf (⟨3,2⟩ : QuadraticAlgebra (ZMod q) 2 0) = 4*d := by
  have : Fact q.Prime := ⟨hq⟩
  let A := QuadraticAlgebra (ZMod q) 2 0
  let a : A := ⟨3,2⟩
  have hhalf : a ^ (2*n)= -1 := (local_trace q n hq hq2).mp pass
  have hfull : a ^ (4*n)=1 := by
    rw [show 4*n=2*n*2 by omega,pow_mul,hhalf];ring
  have hnot : a^(2*n)≠1 := by
    intro h
    have he : (-1 : A) = 1 := hhalf.symm.trans h
    have hqeq : (-1 : ZMod q) = 1 := by simpa [A] using congrArg QuadraticAlgebra.re he
    exact (Ring.neg_one_ne_one_of_char_ne_two (by rwa [ZMod.ringChar_zmod_n])) hqeq
  obtain ⟨d,hd,e⟩ := order_quarter hfull hnot
  exact ⟨d,Nat.pos_of_dvd_of_pos e hn,e,hd⟩

/-- At a locally passing index the condition persists upon removing an
odd multiplier that is absent from the local quarter order. -/
lemma local_shorten {q d a r : ℕ} (hq : q.Prime) (hq2 : q≠2) (hr : Odd r)
    (ord : orderOf (⟨3,2⟩ : QuadraticAlgebra (ZMod q) 2 0) = 4*d)
    (da : d ∣ a) (pass : (q : ℤ) ∣ (T ℤ ((a*r : ℕ):ℤ)).eval 3) :
    (q : ℤ) ∣ (T ℤ (a:ℤ)).eval 3 := by
  let u : QuadraticAlgebra (ZMod q) 2 0 := ⟨3,2⟩
  have base : u^(4*a) = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (ord.symm ▸ Nat.mul_dvd_mul_left 4 da)
  have sq : (u^(2*a))^2=1 := by rw [← pow_mul,show 2*a*2=4*a by omega,base]
  have full : u^(2*(a*r))= -1 := (local_trace _ _ hq hq2).mp pass
  apply (local_trace _ _ hq hq2).mpr
  obtain ⟨k,hk⟩ := hr
  rw [← mul_assoc,pow_mul,hk,pow_succ,pow_mul,sq,one_pow,one_mul] at full
  exact full

/-- The linear coefficient of the odd Chebyshev polynomial controls
divisibility through powers of every prime divisor of the modulus. -/
lemma parity_terms (x : ℤ) (n : ℕ) :
    ∃ a b : ℤ,
      (T ℤ (2*(n:ℤ))).eval x = (-1)^n + x^2*a ∧
      (T ℤ (2*(n:ℤ)+1)).eval x = x*((-1)^n*(2*(n:ℤ)+1)+x*b) := by
  induction n with
  | zero => exact ⟨0,0,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨a,b,ev,od⟩ := ih
    let d := 2*((-1)^n*(2*(n:ℤ)+1)+x*b)-a
    have step : (T ℤ (2*((n+1:ℕ):ℤ))).eval x = (-1)^(n+1)+x^2*d := by
      rw [show 2*((n+1:ℕ):ℤ)=2*(n:ℤ)+2 by push_cast;ring,T_add_two,
        eval_sub,eval_mul,eval_mul,eval_X,eval_ofNat,ev,od,pow_succ]
      unfold d
      ring
    refine ⟨d,2*x*d-b,step,?_⟩
    have h := T_add_one ℤ (2*((n+1:ℕ):ℤ))
    rw [show 2*((n+1:ℕ):ℤ)-1=2*(n:ℤ)+1 by push_cast;ring] at h
    rw [h,eval_sub,eval_mul,eval_mul,eval_X,eval_ofNat,step,od,pow_succ]
    push_cast
    ring

lemma odd_expansion (x : ℤ) {r : ℕ} (hr : Odd r) :
    ∃ y : ℤ, (T ℤ (r:ℤ)).eval x = x*y ∧
      ∀ q : ℕ, q.Prime → (q : ℤ) ∣ x → (q : ℤ) ∣ y → q ∣ r := by
  obtain ⟨n,hn⟩ := hr
  obtain ⟨_,b,_,v⟩ := parity_terms x n
  have c : (r:ℤ)=2*(n:ℤ)+1 := by omega
  refine ⟨(-1)^n*(2*(n:ℤ)+1)+x*b,by rw [c];exact v,?_⟩
  intro q _ hq he
  have d := (dvd_add_left (dvd_mul_of_dvd_left hq b)).mp he
  rw [← c] at d
  have hh := Int.natAbs_dvd_natAbs.mpr d
  rw [Int.natAbs_mul,Int.natAbs_pow] at hh
  simpa using hh

lemma retain_powers {N a r : ℕ} (hr : Odd r) (cop : N.Coprime r)
    (pass : (N : ℤ) ∣ (T ℤ ((a*r:ℕ):ℤ)).eval 3)
    (loc : ∀ q : ℕ, q.Prime → q ∣ N → (q:ℤ) ∣ (T ℤ (a:ℤ)).eval 3) :
    (N : ℤ) ∣ (T ℤ (a:ℤ)).eval 3 := by
  let x := (T ℤ (a:ℤ)).eval 3
  obtain ⟨y,e,h⟩ := odd_expansion x hr
  rw [Nat.cast_mul,mul_comm (a:ℤ),T_mul,eval_comp,e,Int.natCast_dvd,Int.natAbs_mul] at pass
  have co : N.Coprime y.natAbs := by
    apply Nat.coprime_of_dvd
    intro q hq hn hy
    have qr := h q hq (loc q hq hn) (Int.natCast_dvd.mpr hy)
    have one := (Nat.dvd_gcd hn qr).trans (dvd_of_eq cop.gcd_eq_one)
    exact hq.not_dvd_one one
  exact Int.natCast_dvd.mpr (co.dvd_of_dvd_mul_right pass)

lemma size_bounds (n : ℕ) :
    0 < (T ℤ (n:ℤ)).eval 3 ∧
    (T ℤ (n:ℤ)).eval 3 < (T ℤ ((n+1:ℕ):ℤ)).eval 3 ∧
    (T ℤ ((n+1:ℕ):ℤ)).eval 3 ≤ 3*6^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have step : (T ℤ ((n+1+1:ℕ):ℤ)).eval 3 =
        6*(T ℤ ((n+1:ℕ):ℤ)).eval 3-(T ℤ (n:ℤ)).eval 3 := by
      rw [show ((n+1+1:ℕ):ℤ)=(n:ℤ)+2 by omega,T_add_two,
        eval_sub,eval_mul,eval_mul,eval_X,eval_ofNat,Nat.cast_add,Nat.cast_one]
      ring
    rw [step,pow_succ]
    omega

lemma small_index {N a : ℕ} (ha : 0 < a) (pass : (N:ℤ) ∣ (T ℤ (a:ℤ)).eval 3) :
    N ≤ 3*6^(a-1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have h := size_bounds k
  have le := Int.le_of_dvd (lt_trans h.1 h.2.1) pass
  rw [Nat.succ_sub_one]
  exact_mod_cast le.trans h.2.2

lemma odd_dvd {m d : ℕ} (hm : Odd m) (hd : d ∣ m) : Odd d := by
  obtain ⟨e,he⟩ := hd
  rw [he,Nat.odd_mul] at hm
  exact hm.1

lemma preceding_odd {N M : ℕ} (hn8 : N%8=3) (hm : N+1=4*M) : Odd M := by
  exact ⟨M/2,by omega⟩

lemma modulus_coprime {N M : ℕ} (h : N+1=4*M) : N.Coprime M := by
  apply Nat.coprime_of_dvd
  intro q hq d v
  have t : q ∣ N+1 := by rw [h];exact dvd_mul_of_dvd_right v 4
  exact hq.not_dvd_one ((Nat.dvd_add_iff_right d).mpr t)

/-- Removing one occurrence of a prime from a minimally passing index
fails somewhere already modulo a prime divisor of the modulus. -/
lemma witness_prime {N M a r : ℕ}
    (h8 : N%8=3) (hm : N+1=4*M) (dvd : a*r ∣ M)
    (pass : (N:ℤ) ∣ (T ℤ ((a*r:ℕ):ℤ)).eval 3)
    (fail : ¬ (N:ℤ) ∣ (T ℤ (a:ℤ)).eval 3) :
    ∃ q : ℕ, q.Prime ∧ q ∣ N ∧ ¬ (q:ℤ) ∣ (T ℤ (a:ℤ)).eval 3 := by
  by_contra! none
  have rd : r ∣ M := (dvd_mul_left _ _).trans dvd
  exact fail (retain_powers (odd_dvd (preceding_odd h8 hm) rd)
    ((modulus_coprime hm).of_dvd_right rd) pass none)

lemma power_capture {d a r e : ℕ} (prime : r.Prime) (hd : d ∣ a*r)
    (fail : ¬ d ∣ a) (hr : r^e ∣ a*r) : r^e ∣ d := by
  obtain ⟨c,eq⟩ := hd
  have cop : r.Coprime c := by
    apply prime.coprime_iff_not_dvd.mpr
    rintro ⟨k,he⟩
    apply fail
    refine ⟨k,Nat.eq_of_mul_eq_mul_right prime.pos ?_⟩
    rw [eq,he]
    ring
  exact (cop.pow_left e).dvd_of_dvd_mul_right (eq ▸ hr)

/-- A factor on each side of the complementary progressions pins the
smaller parameter modulo 2p. -/
lemma exact_shape {p R N a : ℕ} (hR : 0 < R) (hn : N+1=4*(a*R))
    (data : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ N=x*y ∧ 4*R ∣ x+1 ∧ 8*p*R ∣ y-1) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧
      N=(4*R*u-1)*(8*p*R*v+1) ∧ a=u+2*p*v*(4*R*u-1) ∧ u% (2*p)=a% (2*p) := by
  obtain ⟨x,y,hx,hy,e,⟨u,hu⟩,⟨v,hv⟩⟩ := data
  have xu : 4*R*u-1=x := by omega
  have yv : 8*p*R*v+1=y := by omega
  have pu : 0 < u := by by_contra! h;rw [show u=0 by omega,mul_zero] at hu;omega
  have pv : 0 < v := by by_contra! h;rw [show v=0 by omega,mul_zero] at hv;omega
  have div : a=u+2*p*v*x := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 4*R)
    calc
      4*R*a = N+1 := by rw [hn];ring
      _ = x*(8*p*R*v+1)+1 := by rw [yv,e]
      _ = (x+1)+8*p*R*v*x := by ring
      _ = 4*R*(u+2*p*v*x) := by rw [hu]; ring
  refine ⟨u,v,pu,pv,by rw [xu,yv,e],by rw [xu];exact div,?_⟩
  rw [div,Nat.mul_assoc (2*p),Nat.add_mul_mod_self_left]

lemma cutoff {p R a u v : ℕ}
    (pu : 0 < u) (pv : 0 < v) (e : a=u+2*p*v*(4*R*u-1)) :
    let b := a%(2*p)
    b+2*p*(4*R*b-1) ≤ a ∧ 1+2*p*(4*R-1) ≤ a := by
  let b := a%(2*p)
  have le : b ≤ u := by
    unfold b
    rw [e,Nat.mul_assoc (2*p),Nat.add_mul_mod_self_left]
    exact Nat.mod_le _ _
  have fac : 2*p ≤ 2*p*v := Nat.le_mul_of_pos_right _ pv
  constructor
  · change b+2*p*(4*R*b-1) ≤ a
    conv_rhs => rw [e]
    exact Nat.add_le_add le (Nat.mul_le_mul fac (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ le) _))
  · rw [e]
    exact Nat.add_le_add pu (Nat.mul_le_mul fac
      (Nat.sub_le_sub_right (Nat.le_mul_of_pos_right _ pu) _))

/-- Choose a least positive passing divisor of the given index. -/
lemma least_index {N M : ℕ} (hm : 0 < M)
    (pass : (N:ℤ) ∣ (T ℤ (M:ℤ)).eval 3) :
    ∃ D : ℕ, 0 < D ∧ D ∣ M ∧ (N:ℤ) ∣ (T ℤ (D:ℤ)).eval 3 ∧
      ∀ k : ℕ, 0 < k → k ∣ M → (N:ℤ) ∣ (T ℤ (k:ℤ)).eval 3 → D ≤ k := by
  classical
  have h : ∃ k : ℕ, 0 < k ∧ k ∣ M ∧ (N:ℤ) ∣ (T ℤ (k:ℤ)).eval 3 :=
    ⟨M,hm,dvd_refl _,pass⟩
  obtain ⟨pos,hdiv,hpass⟩ := Nat.find_spec h
  exact ⟨Nat.find h,pos,hdiv,hpass,fun k hk hkm hkp => Nat.find_min' h ⟨hk,hkm,hkp⟩⟩

/-- Each prime power in this least index is detected in the order at
one of the prime divisors of the modulus. No squarefreeness is assumed. -/
lemma capture_prime {N M p D r e : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (po : Odd p)
    (hN : 3*N=2^p+1) (h8 : N%8=3) (hm : N+1=4*M)
    (pd : 0 < D) (dm : D ∣ M) (pass : (N:ℤ) ∣ (T ℤ (D:ℤ)).eval 3)
    (least : ∀ k : ℕ, 0 < k → k ∣ M → (N:ℤ) ∣ (T ℤ (k:ℤ)).eval 3 → D ≤ k)
    (hr : r.Prime) (ep : 0 < e) (de : r^e ∣ D) :
    ∃ q : ℕ, q.Prime ∧ q ∣ N ∧
      ((q%8=1 ∧ 4*r^e ∣ q-1) ∨ (q%8=3 ∧ 4*r^e ∣ q+1)) := by
  have rd : r ∣ D := dvd_trans (dvd_pow_self r ep.ne') de
  have split : D/r*r=D := Nat.div_mul_cancel rd
  have short : ¬ (N:ℤ) ∣ (T ℤ ((D/r:ℕ):ℤ)).eval 3 := by
    intro y
    exact (Nat.div_lt_self pd hr.one_lt).not_ge
      (least _ (Nat.div_pos (Nat.le_of_dvd pd rd) hr.pos)
        ((show D/r ∣ D from ⟨r,split.symm⟩).trans dm) y)
  have full : (N:ℤ) ∣ (T ℤ ((D/r*r:ℕ):ℤ)).eval 3 := by rwa [split]
  have dvd : D/r*r ∣ M := by rwa [split]
  obtain ⟨q,hq,qd,bad⟩ := witness_prime h8 hm dvd full short
  obtain ⟨res,_⟩ := prime_data hp h5 po hN h8 hq qd
  have q2 : q≠2 := by omega
  have q' : (q:ℤ) ∣ (N:ℤ) := by exact_mod_cast qd
  obtain ⟨d,_,hd,order⟩ := local_rank hq q2 pd (q'.trans pass)
  have nd : ¬d ∣ D/r := by
    intro da
    exact bad (local_shorten hq q2 (odd_dvd (preceding_odd h8 hm) (rd.trans dm))
      order da (q'.trans full))
  have c := power_capture hr (a:=D/r) (e:=e) (by rwa [split]) nd (by rwa [split])
  have groups := frob_group hq res
  rw [order] at groups
  have d' := Nat.mul_dvd_mul_left 4 c
  refine ⟨q,hq,qd,?_⟩
  rcases groups with ⟨h,z⟩|⟨h,z⟩
  · exact Or.inl ⟨h,d'.trans z⟩
  · exact Or.inr ⟨h,d'.trans z⟩

lemma progressions {N M p q R : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (po : Odd p)
    (hN : 3*N=2^p+1) (h8 : N%8=3) (hm : N+1=4*M)
    (composite : ¬ N.Prime) (hq : q.Prime) (qd : q ∣ N) (rd : R ∣ M)
    (branch : (q%8=1 ∧ 4*R ∣ q-1) ∨ (q%8=3 ∧ 4*R ∣ q+1)) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧
      N=(4*R*u-1)*(8*p*R*v+1) ∧
      M/R=u+2*p*v*(4*R*u-1) ∧ u%(2*p)=(M/R)%(2*p) := by
  have pn := exponent_congruence hp h5 hN (by omega)
  have mult : 4*R ∣ N+1 := by rw [hm];exact Nat.mul_dvd_mul_left _ rd
  have pq := (prime_data hp h5 po hN h8 hq qd).2
  obtain ⟨c,eq⟩ := qd
  have hc : 1 < c := by
    rcases (show c=0 ∨ c=1 ∨ 1<c by omega) with h|h|h
    · rw [h,mul_zero] at eq
      omega
    · rw [h,mul_one] at eq
      exact (composite (eq.symm ▸ hq)).elim
    · exact h
  have pair := factor_pair hp h5 po pn h8 mult (odd_dvd (preceding_odd h8 hm) rd)
    hq.one_lt hc eq pq branch
  apply exact_shape (Nat.pos_of_dvd_of_pos rd (by omega)) _ pair
  rwa [Nat.div_mul_cancel rd]

/-- Use the order of the norm-one group divided by two. At a split
prime this quantity is zero modulo p, and at an inert prime it is one. -/
lemma group_half {p q : ℕ} (po : Odd p) (hq : q.Prime) (pq : p ∣ q-1)
    (res : q%8=1 ∨ q%8=3) :
    let a := if q%8=1 then (q-1)/4 else (q+1)/4
    0 < 2*a ∧ 2*(2*a) ≤ q+1 ∧ (0 ≡ 2*a [MOD p] ∨ 1 ≡ 2*a [MOD p]) := by
  have two : p.Coprime 2 := po.coprime_two_right
  have hp := hq.two_le
  have t : (0:ℕ) ≡ q-1 [MOD p] :=
    (Nat.modEq_iff_dvd' (Nat.zero_le _)).mpr (by simpa using pq)
  have u : (1:ℕ) ≡ q [MOD p] := (Nat.modEq_iff_dvd' (by omega)).mpr pq
  intro a
  rcases res with r|r
  · have e : 2*(2*a)=q-1 := by unfold a;rw [if_pos r];omega
    refine ⟨by omega,by omega,Or.inl ?_⟩
    apply Nat.ModEq.cancel_left_of_coprime two.gcd_eq_one
    rwa [e,mul_zero]
  · have e : 2*(2*a)=q+1 := by unfold a;rw [if_neg (by omega)];omega
    refine ⟨by omega,by omega,Or.inr ?_⟩
    apply Nat.ModEq.cancel_left_of_coprime two.gcd_eq_one
    rw [e,mul_one]
    exact u.add_right 1

/-- Strictness is available as soon as the modulus is composite. -/
lemma half_product (L : List ℕ) (b : ℕ → ℕ)
    (each : ∀ q ∈ L, 1 < q ∧ 0 < b q ∧ 2*b q ≤ q+1) :
    0 < (L.map b).prod ∧ 2*(L.map b).prod ≤ L.prod+1 ∧
      (L≠[] → 1 < L.prod) ∧ (2 ≤ L.length → 2*(L.map b).prod < L.prod+1) := by
  induction L with
  | nil => simp
  | cons q xs ih =>
    obtain ⟨lt,pos,bd⟩ := each q (by simp)
    obtain ⟨ph,hi,pn,_⟩ := ih (fun x hx => each _ (List.mem_cons_of_mem _ hx))
    have one : 1 ≤ xs.prod := by by_cases e : xs=[];simp [e];exact (pn e).le
    have step := Nat.mul_le_mul bd hi
    rw [List.map_cons,List.prod_cons,List.prod_cons,List.length_cons]
    refine ⟨Nat.mul_pos pos ph,?_,?_,?_⟩
    · nlinarith [Nat.mul_le_mul lt.le one]
    · intro _
      exact lt.trans_le (Nat.le_mul_of_pos_right _ one)
    · intro len
      have h := pn (by intro e; simp [e] at len)
      nlinarith

/-- The linear terms at p cancel when all relevant factors are inert.
No hypothesis on distinctness of the factors is needed. -/
lemma double_cancellation {p : ℕ} (po : Odd p) (L : List ℕ) (b : ℕ → ℕ)
    (law : ∀ q ∈ L, 1 < q ∧ 2*b q=q+1 ∧ p ∣ q-1) :
    1 ≤ L.prod ∧ 2*(L.map b).prod ≤ L.prod+1 ∧ p ∣ L.prod-1 ∧
      p^2 ∣ L.prod+1-2*(L.map b).prod := by
  induction L with
  | nil => simp
  | cons q l ih =>
    obtain ⟨hq,eq,pq⟩ := law q (by simp)
    obtain ⟨lh,le,pl,pc⟩ := ih (fun a ha => law _ (List.mem_cons_of_mem _ ha))
    rw [List.prod_cons,List.map_cons,List.prod_cons]
    have hp : 1 ≤ q*l.prod := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have pol : (q+1)*(l.prod+1-2*(l.map b).prod) + (q-1)*(l.prod-1) +
        2*(2*(b q*(l.map b).prod)) = 2*(q*l.prod+1) := by
      have gap := Nat.sub_add_cancel le
      have aq := Nat.sub_add_cancel (by omega : 1 ≤ q)
      have al := Nat.sub_add_cancel lh
      nlinarith [congrArg₂ Nat.mul aq al,congrArg (fun z => (q+1)*z) gap,
        congrArg (fun z => z*(l.map b).prod) eq]
    refine ⟨hp,by omega,?_,?_⟩
    · have g : 1 ≡ q [MOD p] := (Nat.modEq_iff_dvd' (by omega)).mpr pq
      have t : 1 ≡ l.prod [MOD p] := (Nat.modEq_iff_dvd' lh).mpr pl
      exact (Nat.modEq_iff_dvd' hp).mp (by simpa using g.mul t)
    · have d := dvd_add (dvd_mul_of_dvd_right pc (q+1))
        (show p^2 ∣ (q-1)*(l.prod-1) by rw [pow_two];exact Nat.mul_dvd_mul pq pl)
      apply (po.coprime_two_right.pow_left 2).dvd_of_dvd_mul_left
      rw [show 2*(q*l.prod+1-2*(b q*(l.map b).prod))=
        (q+1)*(l.prod+1-2*(l.map b).prod)+(q-1)*(l.prod-1) by omega]
      exact d

lemma square_gain {p N M D B : ℕ} (po : Odd p) (pn : p ∣ N-1)
    (hn : 1 < N) (hm : N+1=4*M) (dm : D ∣ M) (bd : 2*D ∣ B)
    (lo : 0 < B) (hi : 2*B < N+1) (sq : p^2 ∣ N+1-2*B) :
    p^2*D < M := by
  have cop : p.Coprime (N+1) := by
    apply Nat.coprime_of_dvd
    intro q hq qp qn
    have a := Nat.dvd_sub qn (qp.trans pn)
    rw [show N+1-(N-1)=2 by omega] at a
    exact hq.not_dvd_one ((Nat.dvd_gcd qp a).trans (dvd_of_eq po.coprime_two_right.gcd_eq_one))
  have full : 4*D ∣ N+1 := by rw [hm];exact Nat.mul_dvd_mul_left _ dm
  have e : 4*D ∣ 2*B := by
    rw [show 4*D=2*(2*D) by ring]
    exact Nat.mul_dvd_mul_left 2 bd
  have dv := ((cop.of_dvd_right full).pow_left 2).mul_dvd_of_dvd_of_dvd sq (Nat.dvd_sub full e)
  have bound := Nat.le_of_dvd (by omega : 0 < N+1-2*B) dv
  rw [← mul_assoc,mul_comm (p^2) 4,mul_assoc] at bound
  omega

lemma twice_bounded (L : List ℕ) (g : ℕ → ℕ) (count : 2 ≤ L.length)
    (small : ∀ q ∈ L, 15*g q ≤ 4*q) :
    225*(L.map g).prod ≤ 16*L.prod := by
  cases L with
  | nil => simp at count
  | cons a t =>
    cases t with
    | nil => simp at count
    | cons b xs =>
      have aux (l : List ℕ) (h : ∀ q ∈ l, 15*g q ≤ 4*q) :
          (l.map g).prod ≤ l.prod := by
        induction l with
        | nil => simp
        | cons q l ih =>
          have e := h q (by simp)
          have u := ih (fun r hr => h r (by simp [hr]))
          simp only [List.map_cons,List.prod_cons]
          exact Nat.mul_le_mul (by omega) u
      have localB := Nat.mul_le_mul (small a (by simp)) (small b (by simp))
      have tail := aux xs (fun q h => small _ (by simp [h]))
      have key := Nat.mul_le_mul localB tail
      simp only [List.map_cons,List.prod_cons]
      convert key using 1 <;> ring

lemma split_strict {N M p D : ℕ} (po : Odd p) (pn : p ∣ N-1)
    (hn : 1 < N) (h8 : N%8=3) (hm : N+1=4*M) (dm : D ∣ M)
    (g : ℕ → ℕ) (L : List ℕ)
    (dv : D ∣ (L.map g).prod)
    (one : 0 < (L.map g).prod)
    (bound : 225*(L.map g).prod ≤ 16*N)
    (hit : ∃ q ∈ L, q%8=1 ∧ p ∣ q-1 ∧ g q=(q-1)/4) :
    7*p*D < M := by
  obtain ⟨q,hq,a,h,b⟩ := hit
  have pg : p ∣ g q := by
    have e : 4*g q=q-1 := by rw [b];omega
    exact (po.coprime_two_right.pow_right 2).dvd_of_dvd_mul_left (by
      change p ∣ 4*g q
      rwa [e])
  have gp : 2*p ∣ g q :=
    po.coprime_two_left.mul_dvd_of_dvd_of_dvd (by rw [b];omega) pg
  have co : p.Coprime D := by
    have pc : p.Coprime (N+1) := by
      apply Nat.coprime_of_dvd
      intro r hr rp rn
      have z := Nat.dvd_sub rn (rp.trans pn)
      rw [show N+1-(N-1)=2 by omega] at z
      exact hr.not_dvd_one ((Nat.dvd_gcd rp z).trans (dvd_of_eq po.coprime_two_right.gcd_eq_one))
    exact pc.of_dvd_right (dm.trans (by rw [hm];exact dvd_mul_left _ _))
  have two := (odd_dvd (preceding_odd h8 hm) dm).coprime_two_left
  have ds : 2*p*D ∣ (L.map g).prod :=
    (two.mul_left co).mul_dvd_of_dvd_of_dvd
      (gp.trans (List.dvd_prod (List.mem_map.mpr ⟨q,hq,rfl⟩))) dv
  have le := Nat.le_of_dvd one ds
  rw [mul_assoc] at le ⊢
  omega

/-- On a composite input, the least passing divisor of M is strictly
less than M/p. The product includes repeated primes, if there are any. -/
lemma rank_gap {N M p D : ℕ} (hp : p.Prime) (h29 : 29 < p) (po : Odd p)
    (hN : 3*N=2^p+1) (h8 : N%8=3) (hm : N+1=4*M)
    (composite : ¬ N.Prime) (dm : D ∣ M)
    (detected : ∀ r e : ℕ, r.Prime → 0 < e → r^e ∣ D →
      ∃ q : ℕ, q.Prime ∧ q ∣ N ∧
        ((q%8=1 ∧ 4*r^e ∣ q-1) ∨ (q%8=3 ∧ 4*r^e ∣ q+1))) :
    ((∃ q : ℕ, q.Prime ∧ q ∣ N ∧ q%8=1) ∧ 7*p*D < M) ∨
    ((∀ q : ℕ, q.Prime → q ∣ N → q%8=3) ∧ p^2*D < M) := by
  have h5 : 5 ≤ p := by omega
  let L := N.primeFactorsList
  let g := fun q : ℕ => if q%8=1 then (q-1)/4 else (q+1)/4
  let b := fun q : ℕ => 2*g q
  have h1 : 1 < N := by omega
  have pn := exponent_congruence hp h5 hN h1
  have prodN : L.prod=N := Nat.prod_primeFactorsList (by omega)
  have ne : L≠[] := (Nat.primeFactorsList_ne_nil _).mpr h1
  have count : 2 ≤ L.length := by
    have no (q : ℕ) (e : L=[q]) : False := by
      have hq := Nat.prime_of_mem_primeFactorsList (show q ∈ L by rw [e];simp)
      simp [e] at prodN
      exact composite (prodN ▸ hq)
    cases e : L with
    | nil => exact (ne e).elim
    | cons q t =>
      cases t with
      | nil => exact (no q e).elim
      | cons => simp
  have fact (q : ℕ) (h : q ∈ L) :
      1 < q ∧ 0 < b q ∧ 2*b q ≤ q+1 ∧ (0 ≡ b q [MOD p] ∨ 1 ≡ b q [MOD p]) := by
    obtain ⟨hq,qd⟩ := (Nat.mem_primeFactorsList (by omega : N ≠ 0)).mp h
    obtain ⟨res,pq⟩ := prime_data hp h5 po hN h8 hq qd
    exact ⟨hq.one_lt,group_half po hq pq res⟩
  have dv : D ∣ (L.map g).prod := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro r e hr hd
    by_cases zero : e=0
    · simp [zero]
    obtain ⟨q,hq,qd,br⟩ := detected r e hr (by omega) hd
    have inL : q ∈ L := (Nat.mem_primeFactorsList (by omega : N ≠ 0)).mpr ⟨hq,qd⟩
    apply dvd_trans _ (List.dvd_prod (List.mem_map.mpr ⟨q,inL,rfl⟩))
    change r^e ∣ g q
    unfold g
    rcases br with ⟨h,d⟩|⟨h,d⟩
    · rw [if_pos h]
      obtain ⟨k,equal⟩ := d
      rw [equal,mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
      exact dvd_mul_right _ _
    · rw [if_neg (by omega)]
      obtain ⟨k,equal⟩ := d
      rw [equal,mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
      exact dvd_mul_right _ _
  have contains : 2*D ∣ (L.map b).prod := by
    have constant : 2 ∣ (L.map (fun _ => (2 : ℕ))).prod := by
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ne
      exact List.dvd_prod (List.mem_map.mpr ⟨x,hx,rfl⟩)
    unfold b
    rw [List.prod_map_mul]
    exact Nat.mul_dvd_mul constant dv
  have h := half_product L b (fun q h => ⟨(fact q h).1,(fact q h).2.1,(fact q h).2.2.1⟩)
  have hi := h.2.2.2 count
  rw [prodN] at hi
  by_cases split : ∃ q : ℕ, q.Prime ∧ q ∣ N ∧ q%8=1
  · refine Or.inl ⟨split,?_⟩
    have slight (q) (hq : q ∈ L) : 15*g q ≤ 4*q := by
      obtain ⟨pr,dq⟩ := (Nat.mem_primeFactorsList (by omega : N≠0)).mp hq
      have pq := (prime_data hp h5 po hN h8 pr dq).2
      have lt := pr.one_lt
      have bound := Nat.le_of_dvd (by omega : 0 < q-1) pq
      have sz := (fact q hq).2.2.1
      unfold b at sz
      omega
    have bd := twice_bounded L g count slight
    rw [prodN] at bd
    have nz : 0 < (L.map g).prod := by
      have t := h.1
      unfold b at t
      rw [List.prod_map_mul] at t
      exact Nat.pos_of_ne_zero (by intro a;rw [a,mul_zero] at t;omega)
    apply split_strict po pn h1 h8 hm dm g L dv nz bd
    obtain ⟨q,pr,dq,res⟩ := split
    exact ⟨q,(Nat.mem_primeFactorsList (by omega : N≠0)).mpr ⟨pr,dq⟩,res,
      (prime_data hp h5 po hN h8 pr dq).2,by simp [g,res]⟩
  · have inert (q) (pr : Nat.Prime q) (dq : q ∣ N) : q%8=3 :=
      (prime_data hp h5 po hN h8 pr dq).1.resolve_left (fun h => split ⟨q,pr,dq,h⟩)
    refine Or.inr ⟨inert,?_⟩
    have law (q) (hq : q ∈ L) : 1 < q ∧ 2*b q=q+1 ∧ p ∣ q-1 := by
      obtain ⟨pr,dq⟩ := (Nat.mem_primeFactorsList (by omega : N≠0)).mp hq
      have i := inert q pr dq
      refine ⟨pr.one_lt,?_,(prime_data hp h5 po hN h8 pr dq).2⟩
      unfold b g
      rw [if_neg (by omega)]
      omega
    have sq := (double_cancellation po L b law).2.2.2
    rw [prodN] at sq
    exact square_gain po pn h1 hm dm contains h.1 hi sq

/-- Global rank obstruction. Every composite that passes the given
Wagstaff congruence also passes at a divisor smaller by a factor
strictly exceeding the exponent p. Each prime power in that divisor
requires a pair of factors lying in complementary progressions. -/
theorem smaller_pass {p N M : ℕ} (hp : p.Prime) (h29 : 29 < p) (po : Odd p)
    (hN : 3*N=2^p+1) (h8 : N%8=3) (hm : N+1=4*M)
    (composite : ¬ N.Prime) (pass : (N:ℤ) ∣ (T ℤ (M:ℤ)).eval 3) :
    ∃ D : ℕ, 1 < D ∧ D ∣ M ∧ N ≤ 3*6^(D-1) ∧
      (((∃ q : ℕ, q.Prime ∧ q ∣ N ∧ q%8=1) ∧ 7*p*D < M) ∨
       ((∀ q : ℕ, q.Prime → q ∣ N → q%8=3) ∧ p^2*D < M)) ∧
      (N:ℤ) ∣ (T ℤ (D:ℤ)).eval 3 ∧
      (∀ r e : ℕ, r.Prime → 0 < e → r^e ∣ D →
        let R := r^e
        ∃ u v : ℕ, 0 < u ∧ 0 < v ∧
          N=(4*R*u-1)*(8*p*R*v+1) ∧
          M/R=u+2*p*v*(4*R*u-1) ∧ u%(2*p)=(M/R)%(2*p)) := by
  have h5 : 5 ≤ p := by omega
  obtain ⟨D,pos,dm,pd,least⟩ := least_index (by omega : 0 < M) pass
  have cap (r e : ℕ) (hr : r.Prime) (ep : 0 < e) (de : r^e ∣ D) :=
    capture_prime hp h5 po hN h8 hm pos dm pd least hr ep de
  have small := rank_gap hp h29 po hN h8 hm composite dm cap
  have bound := small_index pos pd
  have notOne : 1 < D := by
    by_contra! h
    have e : D=1 := by omega
    rw [e] at bound
    norm_num at bound
    have h3 := three_not_dvd hp h5 po hN
    omega
  refine ⟨D,notOne,dm,bound,small,pd,?_⟩
  intro r e hr he hd
  obtain ⟨q,hq,dq,br⟩ := cap r e hr he hd
  exact progressions hp h5 po hN h8 hm composite hq dq (hd.trans dm) br

theorem wagstaff_descent (p : ℕ) (hp : p.Prime) (h29 : 29 < p) (po : Odd p) :
    let N : ℕ := (2^p+1)/3
    let M : ℕ := (2^(p-2)+1)/3
    ¬ N.Prime → (N:ℤ) ∣ (T ℤ (M:ℤ)).eval 3 →
    ∃ D : ℕ, 1 < D ∧ D ∣ M ∧ N ≤ 3*6^(D-1) ∧
      (((∃ q : ℕ, q.Prime ∧ q ∣ N ∧ q%8=1) ∧ 7*p*D < M) ∨
       ((∀ q : ℕ, q.Prime → q ∣ N → q%8=3) ∧ p^2*D < M)) ∧
      (N:ℤ) ∣ (T ℤ (D:ℤ)).eval 3 ∧
      (∀ r e : ℕ, r.Prime → 0 < e → r^e ∣ D →
        let R := r^e
        ∃ u v : ℕ, 0 < u ∧ 0 < v ∧
          N=(4*R*u-1)*(8*p*R*v+1) ∧
          M/R=u+2*p*v*(4*R*u-1) ∧ u%(2*p)=(M/R)%(2*p)) := by
  intro N M comp pass
  exact smaller_pass hp h29 po (times_three p po) (arith p hp po).1 (arith p hp po).2 comp pass

/-- Binary modular powering, expressed without an auxiliary definition. -/
lemma modular_power (a n k : ℕ) {q : ℕ} (qd : q ∣ n) :
    ((Nat.binaryRec (motive:=fun _ => ℕ) 1
      (fun b _ t => if b then (t*t*a)%n else (t*t)%n) k : ℕ) : ZMod q) =
       (a:ZMod q)^k := by
  have cast (x : ℕ) : ((x%n : ℕ):ZMod q)=x := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    exact (Nat.mod_modEq x n).of_dvd qd
  induction k using Nat.binaryRec' with
  | zero => simp
  | bit b k hb ih =>
    rw [Nat.binaryRec_eq b k (Or.inr hb)]
    cases b
    · simp only [Nat.bit_false_apply,Bool.false_eq_true,if_false,cast,Nat.cast_mul,ih,
        pow_mul',pow_two]
    · simp only [Nat.bit_true_apply,if_true,cast,Nat.cast_mul,ih,pow_succ,pow_mul',pow_zero,one_mul]

lemma order_component {N r q a : ℕ} (qpr : q.Prime)
    (hn : 1 < N) (rpr : r.Prime) (rd : r ∣ N-1)
    (full : (a : ZMod q)^(N-1)=1)
    (part : (a : ZMod q)^((N-1)/r)≠1) :
    ∀ e : ℕ, r^e ∣ N-1 → r^e ∣ q-1 := by
  have : Fact q.Prime := ⟨qpr⟩
  have nz : (a:ZMod q)≠0 := by
    intro z
    rw [z,zero_pow (by omega : N-1≠0)] at full
    exact zero_ne_one full
  have a1 := orderOf_dvd_of_pow_eq_one full
  have a2 : ¬ orderOf (a:ZMod q) ∣ (N-1)/r :=
    fun d => part (orderOf_dvd_iff_pow_eq_one.mp d)
  intro e h
  have key := power_capture rpr (a:=(N-1)/r) (e:=e)
      (by rwa [Nat.div_mul_cancel rd]) a2 (by rwa [Nat.div_mul_cancel rd])
  exact key.trans (ZMod.orderOf_dvd_card_sub_one nz)

/-- A Pocklington certificate with one common base for the listed
prime factors. The list may contain repeated prime factors. -/
lemma certify (n a : ℕ) (L : List ℕ) (plist : ∀ x ∈ L, Nat.Prime x)
    (data :
      let f := Nat.binaryRec (motive:=fun _ => ℕ) 1
        (fun b _ t => if b then (t*t*a)%n else (t*t)%n)
      1 < n ∧ L.prod ∣ n-1 ∧ n < L.prod^2 ∧ f (n-1)=1 ∧
        L.all (fun r => decide (Nat.gcd n (f ((n-1)/r)+(n-1))=1)) = true) :
    n.Prime := by
  let f := Nat.binaryRec (motive:=fun _ => ℕ) 1
    (fun b _ t => if b then (t*t*a)%n else (t*t)%n)
  obtain ⟨hn,d,large,power,others⟩ := data
  change f (n-1)=1 at power
  by_contra hcomp
  let q := n.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hd : q ∣ n := Nat.minFac_dvd _
  have full : (a:ZMod q)^(n-1)=1 := by
    have t : ((f (n-1)):ZMod q) = (a:ZMod q)^(n-1) := modular_power a n _ hd
    rw [power,Nat.cast_one] at t
    exact t.symm
  have incl : L.prod ∣ q-1 := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro r e hr he
    by_cases z : e=0
    · simp [z]
    have rd : r ∣ L.prod := (dvd_pow_self r z).trans he
    obtain ⟨x,hx,h⟩ := hr.prime.dvd_prod_iff.mp rd
    have re := (Nat.prime_dvd_prime_iff_eq hr (plist _ hx)).mp h
    have inL : r ∈ L := re.symm ▸ hx
    have cop : Nat.Coprime n (f ((n-1)/r)+(n-1)) :=
      of_decide_eq_true (List.all_eq_true.mp others r inL)
    have fail : (a:ZMod q)^((n-1)/r) ≠ 1 := by
      intro ha
      have t : (f ((n-1)/r):ZMod q)=1 := (modular_power a n _ hd).trans ha
      have nn : (n:ZMod q)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
      have bad : q ∣ f ((n-1)/r)+(n-1) := by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        rw [Nat.cast_add,t,Nat.cast_sub (by omega),nn,Nat.cast_one]
        ring
      exact hq.not_dvd_one ((Nat.dvd_gcd hd bad).trans (dvd_of_eq cop.gcd_eq_one))
    exact order_component hq hn hr (rd.trans d) full fail e (he.trans d)
  have qs : q^2 ≤ n := Nat.minFac_sq_le_self (by omega) hcomp
  have hq1 := hq.one_lt
  have le := Nat.le_of_dvd (by omega : 0 < q-1) incl
  exact (Nat.not_lt_of_le ((Nat.pow_le_pow_left (by omega : L.prod ≤ q) 2).trans qs)) large

lemma add_prime {q : ℕ} {L : List ℕ} (hq : q.Prime) (h : ∀ r ∈ L, Nat.Prime r) :
    ∀ r ∈ q::L, Nat.Prime r := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl|t
  · exact hq
  · exact h r t

lemma prime_nil : ∀ r ∈ ([] : List ℕ), Nat.Prime r := by simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8a2b6ad3f0f496ae105a618a475c4b06bf425811/reductions/mo-498971.R3.lean (via LTS Wiki)
-- Doubling identities and binary evaluation from the parent reduction by @bigdegenenergy.
lemma product_formula {R : Type*} [CommRing R] (x : R) (m n : ℤ) :
    2 * (T R m).eval x * (T R n).eval x =
      (T R (m + n)).eval x + (T R (m - n)).eval x := by
  simpa only [eval_mul, eval_add, eval_ofNat] using
    congrArg (Polynomial.eval x) (T_mul_T R m n)

lemma twice_index {R : Type*} [CommRing R] (x : R) (n : ℤ) :
    (T R (2 * n)).eval x = 2 * (T R n).eval x * (T R n).eval x - 1 := by
  have h := product_formula x n n
  rw [← two_mul, sub_self, T_zero, eval_one] at h
  linear_combination -h

lemma successor_index {R : Type*} [CommRing R] (x : R) (n : ℤ) :
    (T R (2 * n + 1)).eval x = 2 * (T R n).eval x * (T R (n + 1)).eval x - x := by
  have h := product_formula x (n + 1) n
  rw [show n + 1 + n = 2 * n + 1 by ring, show n + 1 - n = 1 by ring,
    T_one, eval_X] at h
  linear_combination -h

lemma dvd_iff_eval_zmod (m n : ℕ) :
    (m : ℤ) ∣ (T ℤ (n : ℤ)).eval 3 ↔ (T (ZMod m) (n : ℤ)).eval 3 = 0 := by
  let f : ℤ →+* ZMod m := Int.castRingHom (ZMod m)
  have h := Polynomial.eval_map_apply (p := T ℤ (n : ℤ)) f (3 : ℤ)
  rw [map_T, map_ofNat] at h
  change (T (ZMod m) (n : ℤ)).eval 3 =
    (↑((T ℤ (n : ℤ)).eval 3) : ZMod m) at h
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← h]

lemma cast_gap {N : ℕ} (a b : ℕ) (h : b ≤ N) :
    (((a+N-b)%N:ℕ):ZMod N)=(a:ZMod N)-b := by
  rw [ZMod.natCast_mod,Nat.cast_sub (by omega),Nat.cast_add,ZMod.natCast_self,add_zero]

lemma residue_pair (N : ℕ) (hN : 3 ≤ N) (m : ℕ) :
    let t := (Nat.binaryRec (motive:=fun _ => ℕ × ℕ) (1,3)
      (fun b _ t => if b then
        ((2*t.1*t.2+N-3)%N,(2*t.2*t.2+N-1)%N)
        else ((2*t.1*t.1+N-1)%N,(2*t.1*t.2+N-3)%N)) m)
    ((t.1:ZMod N),(t.2:ZMod N)) =
      ((T (ZMod N) (m:ℤ)).eval 3,(T (ZMod N) ((m:ℤ)+1)).eval 3) := by
  have mul1 (u v : ℕ) : (((2*u*v+N-1)%N:ℕ):ZMod N)=2*u*v-1 := by
    rw [cast_gap _ _ (by omega)]
    push_cast
    rfl
  have mul3 (u v : ℕ) : (((2*u*v+N-3)%N:ℕ):ZMod N)=2*u*v-3 := by
    rw [cast_gap _ _ (by omega)]
    push_cast
    rfl
  induction m using Nat.binaryRec' with
  | zero => simp
  | bit b m hb ih =>
    dsimp only at ih ⊢
    have x := congrArg Prod.fst ih
    have y := congrArg Prod.snd ih
    dsimp only at x y
    rw [Nat.binaryRec_eq b m (Or.inr hb)]
    cases b
    · simp only [Nat.bit_false_apply, Bool.false_eq_true,if_false,mul1,mul3,x,y,
        Nat.cast_mul,Nat.cast_ofNat,twice_index,successor_index]
    · simp only [Nat.bit_true_apply,if_true,mul1,mul3,x,y,
        Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,successor_index]
      rw [show 2*(m:ℤ)+1+1=2*((m:ℤ)+1) by ring,twice_index]

lemma residue_zero (N m : ℕ) (hN : 3 ≤ N)
    (pass : (N:ℤ) ∣ (T ℤ (m:ℤ)).eval 3) :
    (Nat.binaryRec (motive:=fun _ => ℕ × ℕ) (1,3)
      (fun b _ t => if b then
        ((2*t.1*t.2+N-3)%N,(2*t.2*t.2+N-1)%N)
        else ((2*t.1*t.1+N-1)%N,(2*t.1*t.2+N-3)%N)) m).1%N=0 := by
  have h := (dvd_iff_eval_zmod _ _).mp pass
  have t := congrArg Prod.fst (residue_pair N hN m)
  dsimp only at t
  rw [h] at t
  exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp t)

lemma advance_four {R : Type*} [CommRing R] (x : R) (a : ℤ) :
    let u := 2*(T R (a-1)).eval x*(T R a).eval x-x
    let v := 2*(T R a).eval x*(T R a).eval x-1
    (2*u*u-1,2*u*v-x) =
    ((T R (4*a-1-1)).eval x,(T R (4*a-1)).eval x) := by
  have eu : 2*(T R (a-1)).eval x*(T R a).eval x-x=(T R (2*a-1)).eval x := by
    simpa only [show 2*(a-1)+1=2*a-1 by ring,sub_add_cancel] using
      (successor_index x (a-1)).symm
  dsimp only
  rw [eu,← twice_index,← twice_index]
  have t := successor_index x (2*a-1)
  rw [show 2*(2*a-1)+1=4*a-1 by ring,sub_add_cancel] at t
  rw [← t,show 4*a-1-1=2*(2*a-1) by ring]

lemma index_transition (n : ℕ) :
    (((2^(2*(n+1)+1)+1)/3:ℕ):ℤ)=4*(((2^(2*n+1)+1)/3:ℕ):ℤ)-1 := by
  have h := times_three (2*n+1) ⟨n,rfl⟩
  rw [show 2*(n+1)+1=2*n+1+2 by omega,pow_add,show (2:ℕ)^2=4 by decide]
  generalize (2:ℕ)^(2*n+1)=x at h ⊢
  omega

lemma even_pair (N : ℕ) (hN : 3 ≤ N) (n : ℕ) :
    let t := (Nat.rec (motive:=fun _=> ℕ × ℕ) (1,3)
        (fun _ t =>
          let u := (2*t.1*t.2+N-3)%N
          let v := (2*t.2*t.2+N-1)%N
          ((2*u*u+N-1)%N,(2*u*v+N-3)%N)) n)
    let a : ℤ := (((2^(2*n+1)+1)/3:ℕ):ℤ)
    ((t.1:ZMod N),(t.2:ZMod N)) = ((T (ZMod N) (a-1)).eval 3,(T (ZMod N) a).eval 3) := by
  have mul1 (u v : ℕ) : (((2*u*v+N-1)%N:ℕ):ZMod N)=2*u*v-1 := by
    rw [cast_gap _ _ (by omega)]
    push_cast
    rfl
  have mul3 (u v : ℕ) : (((2*u*v+N-3)%N:ℕ):ZMod N)=2*u*v-3 := by
    rw [cast_gap _ _ (by omega)]
    push_cast
    rfl
  induction n with
  | zero => norm_num
  | succ n ih =>
    dsimp only at ih ⊢
    have x := congrArg Prod.fst ih
    have y := congrArg Prod.snd ih
    dsimp only at x y
    rw [index_transition]
    simp only [mul1,mul3,x,y]
    exact advance_four 3 _

lemma loop_zero (N p : ℕ) (hN : 3 ≤ N) (hp : 2 < p) (ho : Odd p)
    (pass : (N:ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) :
    let n := (p-3)/2
    (Nat.rec (motive:=fun _=> ℕ × ℕ) (1,3)
        (fun _ t =>
          let u := (2*t.1*t.2+N-3)%N
          let v := (2*t.2*t.2+N-1)%N
          ((2*u*u+N-1)%N,(2*u*v+N-3)%N)) n).2%N=0 := by
  intro n
  obtain ⟨k,hk⟩ := ho
  rw [show p-2=2*n+1 by unfold n;omega] at pass
  have h := (dvd_iff_eval_zmod _ _).mp pass
  have t := congrArg Prod.snd (even_pair N hN n)
  dsimp only at t
  rw [h] at t
  exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp t)

/-- A period can be certified by the return of just two consecutive
values. The witness modulus is allowed to be composite. -/
lemma cheb_period {q r : ℕ} (a : (T (ZMod q) (r:ℤ)).eval 3=1)
    (b : (T (ZMod q) ((r:ℤ)+1)).eval 3=3) (k : ℕ) :
    (T (ZMod q) ((k:ℤ)+r)).eval 3=(T (ZMod q) (k:ℤ)).eval 3 ∧
    (T (ZMod q) ((k:ℤ)+r+1)).eval 3=(T (ZMod q) ((k:ℤ)+1)).eval 3 := by
  induction k with
  | zero => simp [a,b]
  | succ k ih =>
    rw [Nat.cast_succ,add_right_comm (k:ℤ) 1 (r:ℤ)]
    refine ⟨ih.2,?_⟩
    rw [show (k:ℤ)+r+1+1=(k:ℤ)+r+2 by ring,show (k:ℤ)+1+1=(k:ℤ)+2 by ring]
    simp only [T_add_two,eval_sub,eval_mul,ih.1,ih.2]

lemma periodic_zero {q r m : ℕ} (hq : 3 ≤ q)
    (cert :
      let t := Nat.binaryRec (motive:=fun _ => ℕ × ℕ) (1,3)
        (fun b _ t => if b then
          ((2*t.1*t.2+q-3)%q,(2*t.2*t.2+q-1)%q)
          else ((2*t.1*t.1+q-1)%q,(2*t.1*t.2+q-3)%q)) r
      t.1=1 ∧ t.2=3)
    (pass : (q:ℤ) ∣ (T ℤ (m:ℤ)).eval 3) :
    (q:ℤ) ∣ (T ℤ ((m%r:ℕ):ℤ)).eval 3 := by
  have c := residue_pair q hq r
  dsimp only at c cert
  rw [cert.1,cert.2,Nat.cast_one,Nat.cast_ofNat] at c
  have z := Prod.mk.inj c.symm
  have rep (a b : ℕ) :
      (T (ZMod q) ((↑(a+r*b):ℤ))).eval 3 = (T (ZMod q) (a:ℤ)).eval 3 := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,Nat.cast_add,(cheb_period z.1 z.2 (a+r*b)).1]
      exact ih
  rw [dvd_iff_eval_zmod] at pass ⊢
  have key := rep (m%r) (m/r)
  rwa [Nat.mod_add_div,pass,eq_comm] at key

lemma one_factor (N m q r : ℕ)
    (hit : (N:ℤ) ∣ (T ℤ (m:ℤ)).eval 3)
    (cert :
      let run := Nat.binaryRec (motive:=fun _ => ℕ × ℕ) (1,3)
        (fun b _ t => if b then
          ((2*t.1*t.2+q-3)%q,(2*t.2*t.2+q-1)%q)
          else ((2*t.1*t.1+q-1)%q,(2*t.1*t.2+q-3)%q))
      3 ≤ q ∧ q ∣ N ∧ (run r).1=1 ∧ (run r).2=3 ∧ (run (m%r)).1%q≠0) : False := by
  obtain ⟨hq,dq,h1,h2,he⟩ := cert
  have d : (q:ℤ) ∣ (N:ℤ) := by exact_mod_cast dq
  have t := periodic_zero (q:=q) (r:=r) hq ⟨h1,h2⟩ (d.trans hit)
  exact he (residue_zero _ _ hq t)

lemma pre_sieve {start length : ℕ} (ys : List ℕ) (lb : 29 < start)
    (test : ∀ z : Fin length,
      let p := start+z.val
      (p % 2 ≠ 0 ∧ p % 3 ≠ 0 ∧ p % 5 ≠ 0 ∧ p % 7 ≠ 0 ∧
       p % 11 ≠ 0 ∧ p % 13 ≠ 0 ∧ p % 17 ≠ 0 ∧ p % 19 ≠ 0 ∧ p % 23 ≠ 0 ∧ p % 29 ≠ 0) →
      p ∈ ys) {p : ℕ} (lo : start ≤ p) (hi : p < start+length) (hp : p.Prime) :
    p ∈ ys := by
  have aux := test ⟨p-start,by omega⟩
  dsimp only at aux
  rw [show start+(p-start)=p by omega] at aux
  have nd (q : ℕ) (h : 2 ≤ q) (u : q ≤ 29) : p%q≠0 := by
    intro e
    have := (Nat.prime_def_lt.mp hp).2 q (by omega) (Nat.dvd_of_mod_eq_zero e)
    omega
  exact aux (by refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply nd <;> omega)

lemma direct_exclusion (p : ℕ) (hp : p.Prime) (lo : 29 < p)
    (hit : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3)
    (test :
      let N : ℕ := (2^p+1)/3
      let n : ℕ := (p-3)/2
      (Nat.rec (motive:=fun _=> ℕ × ℕ) (1,3)
        (fun _ t =>
          let u := (2*t.1*t.2+N-3)%N
          let v := (2*t.2*t.2+N-1)%N
          ((2*u*u+N-1)%N,(2*u*v+N-3)%N)) n).2%N ≠ 0) : False := by
  have N3 : 3 ≤ (2^p+1)/3 := by
    have low : (2:ℕ)^3 ≤ 2^p := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at low
    omega
  exact test (loop_zero _ p N3 (by omega) (hp.odd_of_ne_two (by omega)) hit)

lemma computed_prime (p a : ℕ) (h : (2^p+1)/3=a) (pr : Nat.Prime a) :
    Nat.Prime ((2^p+1)/3) := h.symm ▸ pr

lemma pr331 : Nat.Prime 331 :=
  certify 331 3 [11,5]
    (add_prime (by decide +kernel : Nat.Prime 11) (add_prime (by decide +kernel : Nat.Prime 5) prime_nil)) (by decide +kernel)

lemma pr151 : Nat.Prime 151 :=
  certify 151 3 [5,5]
    (add_prime (by decide +kernel : Nat.Prime 5) (add_prime (by decide +kernel : Nat.Prime 5) prime_nil)) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma known31 : Nat.Prime 715827883 :=
  certify 715827883 3 [331,151]
    (add_prime pr331 (add_prime pr151 prime_nil)) (by decide +kernel)

lemma pr5419 : Nat.Prime 5419 :=
  certify 5419 3 [43,3]
    (add_prime (by decide +kernel : Nat.Prime 43) (add_prime (by decide +kernel : Nat.Prime 3) prime_nil)) (by decide +kernel)

lemma pr337 : Nat.Prime 337 :=
  certify 337 5 [2,2,2,2,7]
    (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 7) prime_nil))))) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma known43 : Nat.Prime 2932031007403 :=
  certify 2932031007403 3 [5419,337]
    (add_prime pr5419 (add_prime pr337 prime_nil)) (by decide +kernel)

lemma pr1321 : Nat.Prime 1321 :=
  certify 1321 7 [11,2,2]
    (add_prime (by decide +kernel : Nat.Prime 11) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) prime_nil))) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma known61 : Nat.Prime 768614336404564651 :=
  certify 768614336404564651 3 [1321,331,151,61]
    (add_prime pr1321 (add_prime pr331 (add_prime pr151 (add_prime (by decide +kernel : Nat.Prime 61) prime_nil)))) (by decide +kernel)

lemma pr2731 : Nat.Prime 2731 :=
  certify 2731 3 [13,7]
    (add_prime (by decide +kernel : Nat.Prime 13) (add_prime (by decide +kernel : Nat.Prime 7) prime_nil)) (by decide +kernel)

lemma pr22366891 : Nat.Prime 22366891 :=
  certify 22366891 3 [2731,13]
    (add_prime pr2731 (add_prime (by decide +kernel : Nat.Prime 13) prime_nil)) (by decide +kernel)

lemma pr389 : Nat.Prime 389 :=
  certify 389 2 [97]
    (add_prime (by decide +kernel : Nat.Prime 97) prime_nil) (by decide +kernel)

lemma pr121369 : Nat.Prime 121369 :=
  certify 121369 3 [389]
    (add_prime pr389 prime_nil) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma known79 : Nat.Prime 201487636602438195784363 :=
  certify 201487636602438195784363 3 [22366891,121369]
    (add_prime pr22366891 (add_prime pr121369 prime_nil)) (by decide +kernel)

lemma pr179 : Nat.Prime 179 :=
  certify 179 2 [89]
    (add_prime (by decide +kernel : Nat.Prime 89) prime_nil) (by decide +kernel)

lemma pr268501 : Nat.Prime 268501 :=
  certify 268501 3 [179,5]
    (add_prime pr179 (add_prime (by decide +kernel : Nat.Prime 5) prime_nil)) (by decide +kernel)

lemma pr8101 : Nat.Prime 8101 :=
  certify 8101 5 [3,3,3,3,5]
    (add_prime (by decide +kernel : Nat.Prime 3) (add_prime (by decide +kernel : Nat.Prime 3) (add_prime (by decide +kernel : Nat.Prime 3) (add_prime (by decide +kernel : Nat.Prime 3) (add_prime (by decide +kernel : Nat.Prime 5) prime_nil))))) (by decide +kernel)

lemma pr4051 : Nat.Prime 4051 :=
  certify 4051 3 [3,3,3,3]
    (add_prime (by decide +kernel : Nat.Prime 3) (add_prime (by decide +kernel : Nat.Prime 3) (add_prime (by decide +kernel : Nat.Prime 3) (add_prime (by decide +kernel : Nat.Prime 3) prime_nil)))) (by decide +kernel)

lemma pr1801 : Nat.Prime 1801 :=
  certify 1801 3 [5,5,3]
    (add_prime (by decide +kernel : Nat.Prime 5) (add_prime (by decide +kernel : Nat.Prime 5) (add_prime (by decide +kernel : Nat.Prime 3) prime_nil))) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma known101 : Nat.Prime 845100400152152934331135470251 :=
  certify 845100400152152934331135470251 3 [268501,8101,4051,1801]
    (add_prime pr268501 (add_prime pr8101 (add_prime pr4051 (add_prime pr1801 prime_nil)))) (by decide +kernel)

lemma pr174763 : Nat.Prime 174763 :=
  certify 174763 3 [73,19]
    (add_prime (by decide +kernel : Nat.Prime 73) (add_prime (by decide +kernel : Nat.Prime 19) prime_nil)) (by decide +kernel)

lemma pr699053 : Nat.Prime 699053 :=
  certify 699053 2 [174763]
    (add_prime pr174763 prime_nil) (by decide +kernel)

lemma pr77158673929 : Nat.Prime 77158673929 :=
  certify 77158673929 3 [699053]
    (add_prime pr699053 prime_nil) (by decide +kernel)

lemma pr1289 : Nat.Prime 1289 :=
  certify 1289 3 [23,2]
    (add_prime (by decide +kernel : Nat.Prime 23) (add_prime (by decide +kernel : Nat.Prime 2) prime_nil)) (by decide +kernel)

lemma pr649657 : Nat.Prime 649657 :=
  certify 649657 3 [1289]
    (add_prime pr1289 prime_nil) (by decide +kernel)

lemma pr92737 : Nat.Prime 92737 :=
  certify 92737 5 [2,2,2,2,2,2,23]
    (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 23) prime_nil))))))) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma known127 : Nat.Prime 56713727820156410577229101238628035243 :=
  certify 56713727820156410577229101238628035243 3 [77158673929,649657,92737]
    (add_prime pr77158673929 (add_prime pr649657 (add_prime pr92737 prime_nil))) (by decide +kernel)

lemma pr4481 : Nat.Prime 4481 :=
  certify 4481 3 [2,2,2,2,2,2,2]
    (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) prime_nil))))))) (by decide +kernel)

lemma pr8963 : Nat.Prime 8963 :=
  certify 8963 2 [4481]
    (add_prime pr4481 prime_nil) (by decide +kernel)

lemma pr19628971 : Nat.Prime 19628971 :=
  certify 19628971 2 [8963]
    (add_prime pr8963 prime_nil) (by decide +kernel)

lemma pr2812085643403 : Nat.Prime 2812085643403 :=
  certify 2812085643403 2 [19628971]
    (add_prime pr19628971 prime_nil) (by decide +kernel)

lemma pr11248342573613 : Nat.Prime 11248342573613 :=
  certify 11248342573613 2 [2812085643403]
    (add_prime pr2812085643403 prime_nil) (by decide +kernel)

lemma pr57912614113275649087721 : Nat.Prime 57912614113275649087721 :=
  certify 57912614113275649087721 3 [11248342573613]
    (add_prime pr11248342573613 prime_nil) (by decide +kernel)

lemma pr271 : Nat.Prime 271 :=
  certify 271 2 [3,3,3]
    (add_prime (by decide +kernel : Nat.Prime 3) (add_prime (by decide +kernel : Nat.Prime 3) (add_prime (by decide +kernel : Nat.Prime 3) prime_nil))) (by decide +kernel)

lemma pr2711 : Nat.Prime 2711 :=
  certify 2711 2 [271]
    (add_prime pr271 prime_nil) (by decide +kernel)

lemma pr623531 : Nat.Prime 623531 :=
  certify 623531 2 [2711]
    (add_prime pr2711 prime_nil) (by decide +kernel)

lemma pr1247063 : Nat.Prime 1247063 :=
  certify 1247063 2 [623531]
    (add_prime pr623531 prime_nil) (by decide +kernel)

lemma pr13455809771 : Nat.Prime 13455809771 :=
  certify 13455809771 3 [1247063]
    (add_prime pr1247063 prime_nil) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma known167 : Nat.Prime 62357403192785191176690552862561408838653121833643 :=
  certify 62357403192785191176690552862561408838653121833643 3 [57912614113275649087721,13455809771]
    (add_prime pr57912614113275649087721 (add_prime pr13455809771 prime_nil)) (by decide +kernel)

lemma pr414991 : Nat.Prime 414991 :=
  certify 414991 2 [53,29]
    (add_prime (by decide +kernel : Nat.Prime 53) (add_prime (by decide +kernel : Nat.Prime 29) prime_nil)) (by decide +kernel)

lemma pr2489947 : Nat.Prime 2489947 :=
  certify 2489947 2 [414991]
    (add_prime pr414991 prime_nil) (by decide +kernel)

lemma pr88114244437 : Nat.Prime 88114244437 :=
  certify 88114244437 2 [2489947]
    (add_prime pr2489947 prime_nil) (by decide +kernel)

lemma pr3011347479614249131 : Nat.Prime 3011347479614249131 :=
  certify 3011347479614249131 3 [88114244437]
    (add_prime pr88114244437 prime_nil) (by decide +kernel)

lemma pr2216897 : Nat.Prime 2216897 :=
  certify 2216897 3 [67,2,2,2,2,2]
    (add_prime (by decide +kernel : Nat.Prime 67) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) prime_nil)))))) (by decide +kernel)

lemma pr17735177 : Nat.Prime 17735177 :=
  certify 17735177 2 [2216897]
    (add_prime pr2216897 prime_nil) (by decide +kernel)

lemma pr30327152671 : Nat.Prime 30327152671 :=
  certify 30327152671 3 [17735177]
    (add_prime pr17735177 prime_nil) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma known191 : Nat.Prime 1046183622564446793972631570534611069350392574077339085483 :=
  certify 1046183622564446793972631570534611069350392574077339085483 3 [3011347479614249131,30327152671]
    (add_prime pr3011347479614249131 (add_prime pr30327152671 prime_nil)) (by decide +kernel)

lemma pr29527 : Nat.Prime 29527 :=
  certify 29527 2 [37,19]
    (add_prime (by decide +kernel : Nat.Prime 37) (add_prime (by decide +kernel : Nat.Prime 19) prime_nil)) (by decide +kernel)

lemma pr191 : Nat.Prime 191 :=
  certify 191 2 [19]
    (add_prime (by decide +kernel : Nat.Prime 19) prime_nil) (by decide +kernel)

lemma pr383 : Nat.Prime 383 :=
  certify 383 2 [191]
    (add_prime pr191 prime_nil) (by decide +kernel)

lemma pr81197 : Nat.Prime 81197 :=
  certify 81197 2 [383]
    (add_prime pr383 prime_nil) (by decide +kernel)

lemma pr71925114571 : Nat.Prime 71925114571 :=
  certify 71925114571 2 [29527,81197]
    (add_prime pr29527 (add_prime pr81197 prime_nil)) (by decide +kernel)

lemma pr242099935645987 : Nat.Prime 242099935645987 :=
  certify 242099935645987 3 [71925114571]
    (add_prime pr71925114571 prime_nil) (by decide +kernel)

lemma pr1451 : Nat.Prime 1451 :=
  certify 1451 2 [29,5]
    (add_prime (by decide +kernel : Nat.Prime 29) (add_prime (by decide +kernel : Nat.Prime 5) prime_nil)) (by decide +kernel)

lemma pr220553 : Nat.Prime 220553 :=
  certify 220553 2 [1451]
    (add_prime pr1451 prime_nil) (by decide +kernel)

lemma pr33057806959 : Nat.Prime 33057806959 :=
  certify 33057806959 3 [220553]
    (add_prime pr220553 prime_nil) (by decide +kernel)

lemma pr293 : Nat.Prime 293 :=
  certify 293 2 [73]
    (add_prime (by decide +kernel : Nat.Prime 73) prime_nil) (by decide +kernel)

lemma pr599479 : Nat.Prime 599479 :=
  certify 599479 3 [293,31]
    (add_prime pr293 (add_prime (by decide +kernel : Nat.Prime 31) prime_nil)) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma known199 : Nat.Prime 267823007376498379256993682056860433753700498963798805883563 :=
  certify 267823007376498379256993682056860433753700498963798805883563 3 [242099935645987,33057806959,599479]
    (add_prime pr242099935645987 (add_prime pr33057806959 (add_prime pr599479 prime_nil))) (by decide +kernel)

lemma pr137089 : Nat.Prime 137089 :=
  certify 137089 11 [2,2,2,2,2,2,2,17]
    (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 17) prime_nil)))))))) (by decide +kernel)

lemma pr757 : Nat.Prime 757 :=
  certify 757 2 [3,3,3,7]
    (add_prime (by decide +kernel : Nat.Prime 3) (add_prime (by decide +kernel : Nat.Prime 3) (add_prime (by decide +kernel : Nat.Prime 3) (add_prime (by decide +kernel : Nat.Prime 7) prime_nil)))) (by decide +kernel)

lemma pr90841 : Nat.Prime 90841 :=
  certify 90841 2 [757]
    (add_prime pr757 prime_nil) (by decide +kernel)

lemma pr859 : Nat.Prime 859 :=
  certify 859 2 [13,11]
    (add_prime (by decide +kernel : Nat.Prime 13) (add_prime (by decide +kernel : Nat.Prime 11) prime_nil)) (by decide +kernel)

lemma pr673 : Nat.Prime 673 :=
  certify 673 5 [2,2,2,2,2]
    (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) prime_nil))))) (by decide +kernel)

lemma pr84159375948762099254554456081 : Nat.Prime 84159375948762099254554456081 :=
  certify 84159375948762099254554456081 3 [137089,90841,859,673]
    (add_prime pr137089 (add_prime pr90841 (add_prime pr859 (add_prime pr673 prime_nil)))) (by decide +kernel)

lemma pr1237 : Nat.Prime 1237 :=
  certify 1237 2 [103]
    (add_prime (by decide +kernel : Nat.Prime 103) prime_nil) (by decide +kernel)

lemma pr49481 : Nat.Prime 49481 :=
  certify 49481 2 [1237]
    (add_prime pr1237 prime_nil) (by decide +kernel)

lemma pr308761441 : Nat.Prime 308761441 :=
  certify 308761441 3 [49481]
    (add_prime pr49481 prime_nil) (by decide +kernel)

lemma pr858001 : Nat.Prime 858001 :=
  certify 858001 17 [5,5,5,2,2,2]
    (add_prime (by decide +kernel : Nat.Prime 5) (add_prime (by decide +kernel : Nat.Prime 5) (add_prime (by decide +kernel : Nat.Prime 5) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) prime_nil)))))) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma known313 : Nat.Prime 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 :=
  certify 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 3 [84159375948762099254554456081,308761441,22366891,858001]
    (add_prime pr84159375948762099254554456081 (add_prime pr308761441 (add_prime pr22366891 (add_prime pr858001 prime_nil)))) (by decide +kernel)

lemma pr397 : Nat.Prime 397 :=
  certify 397 3 [11,3]
    (add_prime (by decide +kernel : Nat.Prime 11) (add_prime (by decide +kernel : Nat.Prime 3) prime_nil)) (by decide +kernel)

lemma pr379 : Nat.Prime 379 :=
  certify 379 2 [3,3,3]
    (add_prime (by decide +kernel : Nat.Prime 3) (add_prime (by decide +kernel : Nat.Prime 3) (add_prime (by decide +kernel : Nat.Prime 3) prime_nil))) (by decide +kernel)

lemma pr179299534877 : Nat.Prime 179299534877 :=
  certify 179299534877 2 [397,379,73]
    (add_prime pr397 (add_prime pr379 (add_prime (by decide +kernel : Nat.Prime 73) prime_nil))) (by decide +kernel)

lemma pr155285743288572277679887 : Nat.Prime 155285743288572277679887 :=
  certify 155285743288572277679887 3 [179299534877,37]
    (add_prime pr179299534877 (add_prime (by decide +kernel : Nat.Prime 37) prime_nil)) (by decide +kernel)

lemma pr487 : Nat.Prime 487 :=
  certify 487 2 [3,3,3]
    (add_prime (by decide +kernel : Nat.Prime 3) (add_prime (by decide +kernel : Nat.Prime 3) (add_prime (by decide +kernel : Nat.Prime 3) prime_nil))) (by decide +kernel)

lemma pr37987 : Nat.Prime 37987 :=
  certify 37987 2 [487]
    (add_prime pr487 prime_nil) (by decide +kernel)

lemma pr229 : Nat.Prime 229 :=
  certify 229 2 [19]
    (add_prime (by decide +kernel : Nat.Prime 19) prime_nil) (by decide +kernel)

lemma pr1676281 : Nat.Prime 1676281 :=
  certify 1676281 2 [229,61]
    (add_prime pr229 (add_prime (by decide +kernel : Nat.Prime 61) prime_nil)) (by decide +kernel)

lemma pr70084436712553223 : Nat.Prime 70084436712553223 :=
  certify 70084436712553223 3 [37987,1676281]
    (add_prime pr37987 (add_prime pr1676281 prime_nil)) (by decide +kernel)

lemma pr173 : Nat.Prime 173 :=
  certify 173 2 [43]
    (add_prime (by decide +kernel : Nat.Prime 43) prime_nil) (by decide +kernel)

lemma pr1505447 : Nat.Prime 1505447 :=
  certify 1505447 3 [229,173]
    (add_prime pr229 (add_prime pr173 prime_nil)) (by decide +kernel)

lemma pr730753 : Nat.Prime 730753 :=
  certify 730753 5 [173,2,2,2]
    (add_prime pr173 (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) prime_nil)))) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma known347 : Nat.Prime 95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443 :=
  certify 95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443 3 [155285743288572277679887,70084436712553223,1505447,730753]
    (add_prime pr155285743288572277679887 (add_prime pr70084436712553223 (add_prime pr1505447 (add_prime pr730753 prime_nil)))) (by decide +kernel)

lemma pr2543 : Nat.Prime 2543 :=
  certify 2543 2 [41,31]
    (add_prime (by decide +kernel : Nat.Prime 41) (add_prime (by decide +kernel : Nat.Prime 31) prime_nil)) (by decide +kernel)

lemma pr640837 : Nat.Prime 640837 :=
  certify 640837 2 [2543]
    (add_prime pr2543 prime_nil) (by decide +kernel)

lemma pr317 : Nat.Prime 317 :=
  certify 317 2 [79]
    (add_prime (by decide +kernel : Nat.Prime 79) prime_nil) (by decide +kernel)

lemma pr34010032331525251 : Nat.Prime 34010032331525251 :=
  certify 34010032331525251 3 [640837,317]
    (add_prime pr640837 (add_prime pr317 prime_nil)) (by decide +kernel)

lemma pr14537 : Nat.Prime 14537 :=
  certify 14537 2 [79,23]
    (add_prime (by decide +kernel : Nat.Prime 79) (add_prime (by decide +kernel : Nat.Prime 23) prime_nil)) (by decide +kernel)

lemma pr523333 : Nat.Prime 523333 :=
  certify 523333 2 [14537]
    (add_prime pr14537 prime_nil) (by decide +kernel)

lemma pr211 : Nat.Prime 211 :=
  certify 211 2 [7,5]
    (add_prime (by decide +kernel : Nat.Prime 7) (add_prime (by decide +kernel : Nat.Prime 5) prime_nil)) (by decide +kernel)

lemma pr347833278451 : Nat.Prime 347833278451 :=
  certify 347833278451 3 [523333,211]
    (add_prime pr523333 (add_prime pr211 prime_nil)) (by decide +kernel)

lemma pr1297 : Nat.Prime 1297 :=
  certify 1297 2 [3,3,3,3]
    (add_prime (by decide +kernel : Nat.Prime 3) (add_prime (by decide +kernel : Nat.Prime 3) (add_prime (by decide +kernel : Nat.Prime 3) (add_prime (by decide +kernel : Nat.Prime 3) prime_nil)))) (by decide +kernel)

lemma pr47392381 : Nat.Prime 47392381 :=
  certify 47392381 3 [1297,29]
    (add_prime pr1297 (add_prime (by decide +kernel : Nat.Prime 29) prime_nil)) (by decide +kernel)

lemma pr7416361 : Nat.Prime 7416361 :=
  certify 7416361 3 [3,3,3,3,3,109]
    (add_prime (by decide +kernel : Nat.Prime 3) (add_prime (by decide +kernel : Nat.Prime 3) (add_prime (by decide +kernel : Nat.Prime 3) (add_prime (by decide +kernel : Nat.Prime 3) (add_prime (by decide +kernel : Nat.Prime 3) (add_prime (by decide +kernel : Nat.Prime 109) prime_nil)))))) (by decide +kernel)

lemma pr439 : Nat.Prime 439 :=
  certify 439 2 [73]
    (add_prime (by decide +kernel : Nat.Prime 73) prime_nil) (by decide +kernel)

lemma pr122921 : Nat.Prime 122921 :=
  certify 122921 3 [439]
    (add_prime pr439 prime_nil) (by decide +kernel)

lemma pr110251 : Nat.Prime 110251 :=
  certify 110251 5 [5,5,5,7]
    (add_prime (by decide +kernel : Nat.Prime 5) (add_prime (by decide +kernel : Nat.Prime 5) (add_prime (by decide +kernel : Nat.Prime 5) (add_prime (by decide +kernel : Nat.Prime 7) prime_nil)))) (by decide +kernel)

lemma pr1231 : Nat.Prime 1231 :=
  certify 1231 2 [41]
    (add_prime (by decide +kernel : Nat.Prime 41) prime_nil) (by decide +kernel)

lemma pr86171 : Nat.Prime 86171 :=
  certify 86171 3 [1231]
    (add_prime pr1231 prime_nil) (by decide +kernel)

lemma pr39551 : Nat.Prime 39551 :=
  certify 39551 3 [113,5]
    (add_prime (by decide +kernel : Nat.Prime 113) (add_prime (by decide +kernel : Nat.Prime 5) prime_nil)) (by decide +kernel)

lemma pr1051 : Nat.Prime 1051 :=
  certify 1051 2 [5,5,7]
    (add_prime (by decide +kernel : Nat.Prime 5) (add_prime (by decide +kernel : Nat.Prime 5) (add_prime (by decide +kernel : Nat.Prime 7) prime_nil))) (by decide +kernel)

lemma pr701 : Nat.Prime 701 :=
  certify 701 2 [5,5,7]
    (add_prime (by decide +kernel : Nat.Prime 5) (add_prime (by decide +kernel : Nat.Prime 5) (add_prime (by decide +kernel : Nat.Prime 7) prime_nil))) (by decide +kernel)

lemma pr601 : Nat.Prime 601 :=
  certify 601 2 [5,5]
    (add_prime (by decide +kernel : Nat.Prime 5) (add_prime (by decide +kernel : Nat.Prime 5) prime_nil)) (by decide +kernel)

lemma pr281 : Nat.Prime 281 :=
  certify 281 3 [2,2,2,7]
    (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 7) prime_nil)))) (by decide +kernel)

lemma pr251 : Nat.Prime 251 :=
  certify 251 3 [5,5]
    (add_prime (by decide +kernel : Nat.Prime 5) (add_prime (by decide +kernel : Nat.Prime 5) prime_nil)) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma known701 : Nat.Prime 3506757267698915671493993255253419110366893201882115906332187268712488102864720548075777690851725634151321979237452145142012954833455869242085209847101253899970149114085629732127775838589548478180862167823854251 :=
  certify 3506757267698915671493993255253419110366893201882115906332187268712488102864720548075777690851725634151321979237452145142012954833455869242085209847101253899970149114085629732127775838589548478180862167823854251 5 [34010032331525251,347833278451,47392381,7416361,268501,122921,110251,86171,39551,8101,4051,1801,1051,701,601,281,251,127,5,5,5,113,101,71,43,41]
    (add_prime pr34010032331525251 (add_prime pr347833278451 (add_prime pr47392381 (add_prime pr7416361 (add_prime pr268501 (add_prime pr122921 (add_prime pr110251 (add_prime pr86171 (add_prime pr39551 (add_prime pr8101 (add_prime pr4051 (add_prime pr1801 (add_prime pr1051 (add_prime pr701 (add_prime pr601 (add_prime pr281 (add_prime pr251 (add_prime (by decide +kernel : Nat.Prime 127) (add_prime (by decide +kernel : Nat.Prime 5) (add_prime (by decide +kernel : Nat.Prime 5) (add_prime (by decide +kernel : Nat.Prime 5) (add_prime (by decide +kernel : Nat.Prime 113) (add_prime (by decide +kernel : Nat.Prime 101) (add_prime (by decide +kernel : Nat.Prime 71) (add_prime (by decide +kernel : Nat.Prime 43) (add_prime (by decide +kernel : Nat.Prime 41) prime_nil)))))))))))))))))))))))))) (by decide +kernel)

lemma pr307 : Nat.Prime 307 :=
  certify 307 5 [17,3]
    (add_prime (by decide +kernel : Nat.Prime 17) (add_prime (by decide +kernel : Nat.Prime 3) prime_nil)) (by decide +kernel)

lemma pr10169069 : Nat.Prime 10169069 :=
  certify 10169069 2 [307,13]
    (add_prime pr307 (add_prime (by decide +kernel : Nat.Prime 13) prime_nil)) (by decide +kernel)

lemma pr881 : Nat.Prime 881 :=
  certify 881 3 [2,2,2,2,11]
    (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 11) prime_nil))))) (by decide +kernel)

lemma pr1506511 : Nat.Prime 1506511 :=
  certify 1506511 2 [881,19]
    (add_prime pr881 (add_prime (by decide +kernel : Nat.Prime 19) prime_nil)) (by decide +kernel)

lemma pr1251199874184129049 : Nat.Prime 1251199874184129049 :=
  certify 1251199874184129049 2 [10169069,1506511]
    (add_prime pr10169069 (add_prime pr1506511 prime_nil)) (by decide +kernel)

lemma pr18443062416309825827020647673 : Nat.Prime 18443062416309825827020647673 :=
  certify 18443062416309825827020647673 2 [1251199874184129049]
    (add_prime pr1251199874184129049 prime_nil) (by decide +kernel)

lemma pr373 : Nat.Prime 373 :=
  certify 373 2 [31]
    (add_prime (by decide +kernel : Nat.Prime 31) prime_nil) (by decide +kernel)

lemma pr1493 : Nat.Prime 1493 :=
  certify 1493 2 [373]
    (add_prime pr373 prime_nil) (by decide +kernel)

lemma pr192725399 : Nat.Prime 192725399 :=
  certify 192725399 2 [1493,79]
    (add_prime pr1493 (add_prime (by decide +kernel : Nat.Prime 79) prime_nil)) (by decide +kernel)

lemma pr197 : Nat.Prime 197 :=
  certify 197 2 [7,7]
    (add_prime (by decide +kernel : Nat.Prime 7) (add_prime (by decide +kernel : Nat.Prime 7) prime_nil)) (by decide +kernel)

lemma pr40583 : Nat.Prime 40583 :=
  certify 40583 2 [197,103]
    (add_prime pr197 (add_prime (by decide +kernel : Nat.Prime 103) prime_nil)) (by decide +kernel)

lemma pr150952534945008101 : Nat.Prime 150952534945008101 :=
  certify 150952534945008101 2 [192725399,40583]
    (add_prime pr192725399 (add_prime pr40583 prime_nil)) (by decide +kernel)

lemma prx1d64b3d05e43ea686e : Nat.Prime 45388918821243922076531264049185505868800192485507712713181818563 :=
  certify 45388918821243922076531264049185505868800192485507712713181818563 3 [18443062416309825827020647673,150952534945008101]
    (add_prime pr18443062416309825827020647673 (add_prime pr150952534945008101 prime_nil)) (by decide +kernel)

lemma pr14449 : Nat.Prime 14449 :=
  certify 14449 11 [43,2,2]
    (add_prime (by decide +kernel : Nat.Prime 43) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) prime_nil))) (by decide +kernel)

lemma pr2311 : Nat.Prime 2311 :=
  certify 2311 2 [11,7]
    (add_prime (by decide +kernel : Nat.Prime 11) (add_prime (by decide +kernel : Nat.Prime 7) prime_nil)) (by decide +kernel)

lemma pr400699669 : Nat.Prime 400699669 :=
  certify 400699669 2 [14449,2311]
    (add_prime pr14449 (add_prime pr2311 prime_nil)) (by decide +kernel)

lemma pr1553 : Nat.Prime 1553 :=
  certify 1553 2 [97]
    (add_prime (by decide +kernel : Nat.Prime 97) prime_nil) (by decide +kernel)

lemma pr319919 : Nat.Prime 319919 :=
  certify 319919 2 [1553]
    (add_prime pr1553 prime_nil) (by decide +kernel)

lemma pr105857925181796387581 : Nat.Prime 105857925181796387581 :=
  certify 105857925181796387581 2 [400699669,319919]
    (add_prime pr400699669 (add_prime pr319919 prime_nil)) (by decide +kernel)

lemma pr979820955482707363449737 : Nat.Prime 979820955482707363449737 :=
  certify 979820955482707363449737 2 [105857925181796387581]
    (add_prime pr105857925181796387581 prime_nil) (by decide +kernel)

lemma pr7008531058606134366351354208075730417605687061 : Nat.Prime 7008531058606134366351354208075730417605687061 :=
  certify 7008531058606134366351354208075730417605687061 3 [979820955482707363449737]
    (add_prime pr979820955482707363449737 prime_nil) (by decide +kernel)

lemma pr569 : Nat.Prime 569 :=
  certify 569 2 [71]
    (add_prime (by decide +kernel : Nat.Prime 71) prime_nil) (by decide +kernel)

lemma pr793187 : Nat.Prime 793187 :=
  certify 793187 2 [569,41]
    (add_prime pr569 (add_prime (by decide +kernel : Nat.Prime 41) prime_nil)) (by decide +kernel)

lemma pr257 : Nat.Prime 257 :=
  certify 257 3 [2,2,2,2,2]
    (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) prime_nil))))) (by decide +kernel)

lemma pr46261 : Nat.Prime 46261 :=
  certify 46261 2 [257]
    (add_prime pr257 prime_nil) (by decide +kernel)

lemma pr68881 : Nat.Prime 68881 :=
  certify 68881 13 [41,2,2,2]
    (add_prime (by decide +kernel : Nat.Prime 41) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) prime_nil)))) (by decide +kernel)

lemma pr27610708023890651203183 : Nat.Prime 27610708023890651203183 :=
  certify 27610708023890651203183 2 [793187,46261,68881]
    (add_prime pr793187 (add_prime pr46261 (add_prime pr68881 prime_nil))) (by decide +kernel)

lemma pr58173423339751902869230813472914416283229 : Nat.Prime 58173423339751902869230813472914416283229 :=
  certify 58173423339751902869230813472914416283229 3 [27610708023890651203183]
    (add_prime pr27610708023890651203183 prime_nil) (by decide +kernel)

lemma pr8138743 : Nat.Prime 8138743 :=
  certify 8138743 2 [601,61]
    (add_prime pr601 (add_prime (by decide +kernel : Nat.Prime 61) prime_nil)) (by decide +kernel)

lemma pr269311005871 : Nat.Prime 269311005871 :=
  certify 269311005871 2 [8138743]
    (add_prime pr8138743 prime_nil) (by decide +kernel)

lemma pr2333 : Nat.Prime 2333 :=
  certify 2333 2 [53]
    (add_prime (by decide +kernel : Nat.Prime 53) prime_nil) (by decide +kernel)

lemma pr209971 : Nat.Prime 209971 :=
  certify 209971 2 [2333]
    (add_prime pr2333 prime_nil) (by decide +kernel)

lemma pr537945703 : Nat.Prime 537945703 :=
  certify 537945703 2 [209971]
    (add_prime pr209971 prime_nil) (by decide +kernel)

lemma pr1340235308854811506044205739394787 : Nat.Prime 1340235308854811506044205739394787 :=
  certify 1340235308854811506044205739394787 3 [269311005871,537945703]
    (add_prime pr269311005871 (add_prime pr537945703 prime_nil)) (by decide +kernel)

lemma pr2305843009213693951 : Nat.Prime 2305843009213693951 :=
  certify 2305843009213693951 3 [1321,331,151,61]
    (add_prime pr1321 (add_prime pr331 (add_prime pr151 (add_prime (by decide +kernel : Nat.Prime 61) prime_nil)))) (by decide +kernel)

lemma pr768614336404564651 : Nat.Prime 768614336404564651 :=
  certify 768614336404564651 3 [1321,331,151,61]
    (add_prime pr1321 (add_prime pr331 (add_prime pr151 (add_prime (by decide +kernel : Nat.Prime 61) prime_nil)))) (by decide +kernel)

lemma pr19141 : Nat.Prime 19141 :=
  certify 19141 2 [29,11]
    (add_prime (by decide +kernel : Nat.Prime 29) (add_prime (by decide +kernel : Nat.Prime 11) prime_nil)) (by decide +kernel)

lemma pr1684409 : Nat.Prime 1684409 :=
  certify 1684409 2 [19141]
    (add_prime pr19141 prime_nil) (by decide +kernel)

lemma pr117955793453 : Nat.Prime 117955793453 :=
  certify 117955793453 3 [1684409]
    (add_prime pr1684409 prime_nil) (by decide +kernel)

lemma pr12853 : Nat.Prime 12853 :=
  certify 12853 5 [3,3,3,17]
    (add_prime (by decide +kernel : Nat.Prime 3) (add_prime (by decide +kernel : Nat.Prime 3) (add_prime (by decide +kernel : Nat.Prime 3) (add_prime (by decide +kernel : Nat.Prime 17) prime_nil)))) (by decide +kernel)

lemma pr349 : Nat.Prime 349 :=
  certify 349 2 [29]
    (add_prime (by decide +kernel : Nat.Prime 29) prime_nil) (by decide +kernel)

lemma pr57461778571 : Nat.Prime 57461778571 :=
  certify 57461778571 3 [12853,349]
    (add_prime pr12853 (add_prime pr349 prime_nil)) (by decide +kernel)

lemma pr4871 : Nat.Prime 4871 :=
  certify 4871 2 [487]
    (add_prime pr487 prime_nil) (by decide +kernel)

lemma pr9743 : Nat.Prime 9743 :=
  certify 9743 2 [4871]
    (add_prime pr4871 prime_nil) (by decide +kernel)

lemma pr33282089 : Nat.Prime 33282089 :=
  certify 33282089 3 [9743]
    (add_prime pr9743 prime_nil) (by decide +kernel)

lemma pr5124001 : Nat.Prime 5124001 :=
  certify 5124001 5 [5,5,5,61]
    (add_prime (by decide +kernel : Nat.Prime 5) (add_prime (by decide +kernel : Nat.Prime 5) (add_prime (by decide +kernel : Nat.Prime 5) (add_prime (by decide +kernel : Nat.Prime 61) prime_nil)))) (by decide +kernel)

lemma pr457 : Nat.Prime 457 :=
  certify 457 5 [19,2]
    (add_prime (by decide +kernel : Nat.Prime 19) (add_prime (by decide +kernel : Nat.Prime 2) prime_nil)) (by decide +kernel)

lemma pr3456749 : Nat.Prime 3456749 :=
  certify 3456749 3 [457,61]
    (add_prime pr457 (add_prime (by decide +kernel : Nat.Prime 61) prime_nil)) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma known1709 : Nat.Prime 9619252724870106900591857521914969755994617926162485749828680263442652106934332647419115450350548509594113720023679578428867652599441500099408187466188831829627322561298620142064115434370067980896141705699219480691615366345077753886654052361984948213632109502554264973588138936426510951217614006613784979416372970841528398839021290713797778493018446941241754769857894878843499740605322478881600054025752566680081461168156277505142145985544055010083285836939763680507287209419644373726922686975212036857299070528171 :=
  certify 9619252724870106900591857521914969755994617926162485749828680263442652106934332647419115450350548509594113720023679578428867652599441500099408187466188831829627322561298620142064115434370067980896141705699219480691615366345077753886654052361984948213632109502554264973588138936426510951217614006613784979416372970841528398839021290713797778493018446941241754769857894878843499740605322478881600054025752566680081461168156277505142145985544055010083285836939763680507287209419644373726922686975212036857299070528171 3 [45388918821243922076531264049185505868800192485507712713181818563,7008531058606134366351354208075730417605687061,58173423339751902869230813472914416283229,1340235308854811506044205739394787,2305843009213693951,768614336404564651,117955793453,57461778571,33282089,5124001,3456749]
    (add_prime prx1d64b3d05e43ea686e (add_prime pr7008531058606134366351354208075730417605687061 (add_prime pr58173423339751902869230813472914416283229 (add_prime pr1340235308854811506044205739394787 (add_prime pr2305843009213693951 (add_prime pr768614336404564651 (add_prime pr117955793453 (add_prime pr57461778571 (add_prime pr33282089 (add_prime pr5124001 (add_prime pr3456749 prime_nil))))))))))) (by decide +kernel)

lemma pr523 : Nat.Prime 523 :=
  certify 523 2 [29]
    (add_prime (by decide +kernel : Nat.Prime 29) prime_nil) (by decide +kernel)

lemma pr1754143 : Nat.Prime 1754143 :=
  certify 1754143 2 [523,43]
    (add_prime pr523 (add_prime (by decide +kernel : Nat.Prime 43) prime_nil)) (by decide +kernel)

lemma pr7969485626749 : Nat.Prime 7969485626749 :=
  certify 7969485626749 2 [1754143,59]
    (add_prime pr1754143 (add_prime (by decide +kernel : Nat.Prime 59) prime_nil)) (by decide +kernel)

lemma pr45043713855828442529396147 : Nat.Prime 45043713855828442529396147 :=
  certify 45043713855828442529396147 2 [7969485626749]
    (add_prime pr7969485626749 prime_nil) (by decide +kernel)

lemma pr3333234825331304747175314879 : Nat.Prime 3333234825331304747175314879 :=
  certify 3333234825331304747175314879 2 [45043713855828442529396147]
    (add_prime pr45043713855828442529396147 prime_nil) (by decide +kernel)

lemma pr1058845473316292572241703041514628906301 : Nat.Prime 1058845473316292572241703041514628906301 :=
  certify 1058845473316292572241703041514628906301 2 [3333234825331304747175314879]
    (add_prime pr3333234825331304747175314879 prime_nil) (by decide +kernel)

lemma prx30a5c2343924c0a73b : Nat.Prime 847676809695323228372386223737948820266344360100553839813537 :=
  certify 847676809695323228372386223737948820266344360100553839813537 3 [1058845473316292572241703041514628906301]
    (add_prime pr1058845473316292572241703041514628906301 prime_nil) (by decide +kernel)

lemma pr4463 : Nat.Prime 4463 :=
  certify 4463 2 [97]
    (add_prime (by decide +kernel : Nat.Prime 97) prime_nil) (by decide +kernel)

lemma pr163 : Nat.Prime 163 :=
  certify 163 2 [3,3,3]
    (add_prime (by decide +kernel : Nat.Prime 3) (add_prime (by decide +kernel : Nat.Prime 3) (add_prime (by decide +kernel : Nat.Prime 3) prime_nil))) (by decide +kernel)

lemma pr653 : Nat.Prime 653 :=
  certify 653 2 [163]
    (add_prime pr163 prime_nil) (by decide +kernel)

lemma pr5326712250641 : Nat.Prime 5326712250641 :=
  certify 5326712250641 2 [4463,653]
    (add_prime pr4463 (add_prime pr653 prime_nil)) (by decide +kernel)

lemma pr4133528706497417 : Nat.Prime 4133528706497417 :=
  certify 4133528706497417 2 [5326712250641]
    (add_prime pr5326712250641 prime_nil) (by decide +kernel)

lemma pr96203747115020883259 : Nat.Prime 96203747115020883259 :=
  certify 96203747115020883259 2 [4133528706497417]
    (add_prime pr4133528706497417 prime_nil) (by decide +kernel)

lemma pr8971 : Nat.Prime 8971 :=
  certify 8971 2 [23,13]
    (add_prime (by decide +kernel : Nat.Prime 23) (add_prime (by decide +kernel : Nat.Prime 13) prime_nil)) (by decide +kernel)

lemma pr1184173 : Nat.Prime 1184173 :=
  certify 1184173 2 [8971]
    (add_prime pr8971 prime_nil) (by decide +kernel)

lemma pr10913338369 : Nat.Prime 10913338369 :=
  certify 10913338369 2 [1184173]
    (add_prime pr1184173 prime_nil) (by decide +kernel)

lemma pr9336828807668702293 : Nat.Prime 9336828807668702293 :=
  certify 9336828807668702293 2 [10913338369]
    (add_prime pr10913338369 prime_nil) (by decide +kernel)

lemma prxfd25eddaa5d08684e8 : Nat.Prime 30414028470765822165976581508161866432602988327347 :=
  certify 30414028470765822165976581508161866432602988327347 3 [96203747115020883259,9336828807668702293]
    (add_prime pr96203747115020883259 (add_prime pr9336828807668702293 prime_nil)) (by decide +kernel)

lemma pr193 : Nat.Prime 193 :=
  certify 193 5 [2,2,2,2]
    (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) prime_nil)))) (by decide +kernel)

lemma pr27407 : Nat.Prime 27407 :=
  certify 27407 2 [193]
    (add_prime pr193 prime_nil) (by decide +kernel)

lemma pr85180957 : Nat.Prime 85180957 :=
  certify 85180957 2 [27407]
    (add_prime pr27407 prime_nil) (by decide +kernel)

lemma pr112268501327 : Nat.Prime 112268501327 :=
  certify 112268501327 2 [85180957]
    (add_prime pr85180957 prime_nil) (by decide +kernel)

lemma pr1104241798721498452291 : Nat.Prime 1104241798721498452291 :=
  certify 1104241798721498452291 2 [112268501327]
    (add_prime pr112268501327 prime_nil) (by decide +kernel)

lemma pr50795122741188928805387 : Nat.Prime 50795122741188928805387 :=
  certify 50795122741188928805387 2 [1104241798721498452291]
    (add_prime pr1104241798721498452291 prime_nil) (by decide +kernel)

lemma pr576694829762330794568961139476826913 : Nat.Prime 576694829762330794568961139476826913 :=
  certify 576694829762330794568961139476826913 3 [50795122741188928805387]
    (add_prime pr50795122741188928805387 prime_nil) (by decide +kernel)

lemma pr313 : Nat.Prime 313 :=
  certify 313 7 [13,2]
    (add_prime (by decide +kernel : Nat.Prime 13) (add_prime (by decide +kernel : Nat.Prime 2) prime_nil)) (by decide +kernel)

lemma pr9391 : Nat.Prime 9391 :=
  certify 9391 2 [313]
    (add_prime pr313 prime_nil) (by decide +kernel)

lemma pr1784291 : Nat.Prime 1784291 :=
  certify 1784291 2 [9391]
    (add_prime pr9391 prime_nil) (by decide +kernel)

lemma pr3001 : Nat.Prime 3001 :=
  certify 3001 2 [5,5,5]
    (add_prime (by decide +kernel : Nat.Prime 5) (add_prime (by decide +kernel : Nat.Prime 5) (add_prime (by decide +kernel : Nat.Prime 5) prime_nil))) (by decide +kernel)

lemma pr210071 : Nat.Prime 210071 :=
  certify 210071 2 [3001]
    (add_prime pr3001 prime_nil) (by decide +kernel)

lemma pr26237945626271 : Nat.Prime 26237945626271 :=
  certify 26237945626271 2 [1784291,210071]
    (add_prime pr1784291 (add_prime pr210071 prime_nil)) (by decide +kernel)

lemma pr683 : Nat.Prime 683 :=
  certify 683 3 [31]
    (add_prime (by decide +kernel : Nat.Prime 31) prime_nil) (by decide +kernel)

lemma pr4099 : Nat.Prime 4099 :=
  certify 4099 2 [683]
    (add_prime pr683 prime_nil) (by decide +kernel)

lemma pr139 : Nat.Prime 139 :=
  certify 139 2 [23]
    (add_prime (by decide +kernel : Nat.Prime 23) prime_nil) (by decide +kernel)

lemma pr2503 : Nat.Prime 2503 :=
  certify 2503 2 [139]
    (add_prime pr139 prime_nil) (by decide +kernel)

lemma pr41039189 : Nat.Prime 41039189 :=
  certify 41039189 2 [4099,2503]
    (add_prime pr4099 (add_prime pr2503 prime_nil)) (by decide +kernel)

lemma pr10834345897 : Nat.Prime 10834345897 :=
  certify 10834345897 2 [41039189]
    (add_prime pr41039189 prime_nil) (by decide +kernel)

lemma pr35695338233523972669330604417 : Nat.Prime 35695338233523972669330604417 :=
  certify 35695338233523972669330604417 3 [26237945626271,10834345897]
    (add_prime pr26237945626271 (add_prime pr10834345897 prime_nil)) (by decide +kernel)

lemma pr419 : Nat.Prime 419 :=
  certify 419 2 [19,11]
    (add_prime (by decide +kernel : Nat.Prime 19) (add_prime (by decide +kernel : Nat.Prime 11) prime_nil)) (by decide +kernel)

lemma pr1246416698557 : Nat.Prime 1246416698557 :=
  certify 1246416698557 7 [419,163,3,3,3]
    (add_prime pr419 (add_prime pr163 (add_prime (by decide +kernel : Nat.Prime 3) (add_prime (by decide +kernel : Nat.Prime 3) (add_prime (by decide +kernel : Nat.Prime 3) prime_nil))))) (by decide +kernel)

lemma pr22585070577852841 : Nat.Prime 22585070577852841 :=
  certify 22585070577852841 2 [1246416698557]
    (add_prime pr1246416698557 prime_nil) (by decide +kernel)

lemma pr19874862108510500081 : Nat.Prime 19874862108510500081 :=
  certify 19874862108510500081 2 [22585070577852841]
    (add_prime pr22585070577852841 prime_nil) (by decide +kernel)

lemma pr5823175598896708439732353 : Nat.Prime 5823175598896708439732353 :=
  certify 5823175598896708439732353 3 [19874862108510500081]
    (add_prime pr19874862108510500081 prime_nil) (by decide +kernel)

lemma pr4603 : Nat.Prime 4603 :=
  certify 4603 2 [59,13]
    (add_prime (by decide +kernel : Nat.Prime 59) (add_prime (by decide +kernel : Nat.Prime 13) prime_nil)) (by decide +kernel)

lemma pr4451 : Nat.Prime 4451 :=
  certify 4451 2 [89]
    (add_prime (by decide +kernel : Nat.Prime 89) prime_nil) (by decide +kernel)

lemma pr7621518517 : Nat.Prime 7621518517 :=
  certify 7621518517 2 [4603,4451]
    (add_prime pr4603 (add_prime pr4451 prime_nil)) (by decide +kernel)

lemma pr807880962803 : Nat.Prime 807880962803 :=
  certify 807880962803 2 [7621518517]
    (add_prime pr7621518517 prime_nil) (by decide +kernel)

lemma pr677 : Nat.Prime 677 :=
  certify 677 2 [13,13]
    (add_prime (by decide +kernel : Nat.Prime 13) (add_prime (by decide +kernel : Nat.Prime 13) prime_nil)) (by decide +kernel)

lemma pr36559 : Nat.Prime 36559 :=
  certify 36559 2 [677]
    (add_prime pr677 prime_nil) (by decide +kernel)

lemma pr2331066870511508315059441 : Nat.Prime 2331066870511508315059441 :=
  certify 2331066870511508315059441 3 [807880962803,36559]
    (add_prime pr807880962803 (add_prime pr36559 prime_nil)) (by decide +kernel)

lemma pr223 : Nat.Prime 223 :=
  certify 223 2 [37]
    (add_prime (by decide +kernel : Nat.Prime 37) prime_nil) (by decide +kernel)

lemma pr33268033 : Nat.Prime 33268033 :=
  certify 33268033 5 [223,2,2,2,2,2]
    (add_prime pr223 (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) prime_nil)))))) (by decide +kernel)

lemma pr5112697847507 : Nat.Prime 5112697847507 :=
  certify 5112697847507 2 [33268033]
    (add_prime pr33268033 prime_nil) (by decide +kernel)

lemma pr2077756847362348863128179 : Nat.Prime 2077756847362348863128179 :=
  certify 2077756847362348863128179 3 [5112697847507]
    (add_prime pr5112697847507 prime_nil) (by decide +kernel)

lemma pr233 : Nat.Prime 233 :=
  certify 233 2 [29]
    (add_prime (by decide +kernel : Nat.Prime 29) prime_nil) (by decide +kernel)

lemma pr13049 : Nat.Prime 13049 :=
  certify 13049 2 [233]
    (add_prime pr233 prime_nil) (by decide +kernel)

lemma pr26099 : Nat.Prime 26099 :=
  certify 26099 2 [13049]
    (add_prime pr13049 prime_nil) (by decide +kernel)

lemma pr521981 : Nat.Prime 521981 :=
  certify 521981 2 [26099]
    (add_prime pr26099 prime_nil) (by decide +kernel)

lemma pr88736771 : Nat.Prime 88736771 :=
  certify 88736771 2 [521981]
    (add_prime pr521981 prime_nil) (by decide +kernel)

lemma pr5895671065241 : Nat.Prime 5895671065241 :=
  certify 5895671065241 2 [88736771]
    (add_prime pr88736771 prime_nil) (by decide +kernel)

lemma pr11791342130483 : Nat.Prime 11791342130483 :=
  certify 11791342130483 2 [5895671065241]
    (add_prime pr5895671065241 prime_nil) (by decide +kernel)

lemma pr16910977804748891839 : Nat.Prime 16910977804748891839 :=
  certify 16910977804748891839 2 [11791342130483]
    (add_prime pr11791342130483 prime_nil) (by decide +kernel)

lemma pr870035986098720987332873 : Nat.Prime 870035986098720987332873 :=
  certify 870035986098720987332873 3 [16910977804748891839]
    (add_prime pr16910977804748891839 prime_nil) (by decide +kernel)

lemma pr4657 : Nat.Prime 4657 :=
  certify 4657 2 [97]
    (add_prime (by decide +kernel : Nat.Prime 97) prime_nil) (by decide +kernel)

lemma pr27943 : Nat.Prime 27943 :=
  certify 27943 2 [4657]
    (add_prime pr4657 prime_nil) (by decide +kernel)

lemma pr111773 : Nat.Prime 111773 :=
  certify 111773 2 [27943]
    (add_prime pr27943 prime_nil) (by decide +kernel)

lemma pr5009665861 : Nat.Prime 5009665861 :=
  certify 5009665861 2 [111773]
    (add_prime pr111773 prime_nil) (by decide +kernel)

lemma pr1223 : Nat.Prime 1223 :=
  certify 1223 2 [47]
    (add_prime (by decide +kernel : Nat.Prime 47) prime_nil) (by decide +kernel)

lemma pr2447 : Nat.Prime 2447 :=
  certify 2447 2 [1223]
    (add_prime pr1223 prime_nil) (by decide +kernel)

lemma pr88116165754061081804047 : Nat.Prime 88116165754061081804047 :=
  certify 88116165754061081804047 3 [5009665861,2447]
    (add_prime pr5009665861 (add_prime pr2447 prime_nil)) (by decide +kernel)

lemma pr3313 : Nat.Prime 3313 :=
  certify 3313 5 [23,2,2]
    (add_prime (by decide +kernel : Nat.Prime 23) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) prime_nil))) (by decide +kernel)

lemma pr773 : Nat.Prime 773 :=
  certify 773 2 [193]
    (add_prime pr193 prime_nil) (by decide +kernel)

lemma pr259316573843 : Nat.Prime 259316573843 :=
  certify 259316573843 2 [3313,773]
    (add_prime pr3313 (add_prime pr773 prime_nil)) (by decide +kernel)

lemma pr33157029794959983067039 : Nat.Prime 33157029794959983067039 :=
  certify 33157029794959983067039 3 [259316573843]
    (add_prime pr259316573843 prime_nil) (by decide +kernel)

lemma pr2753 : Nat.Prime 2753 :=
  certify 2753 3 [2,2,2,2,2,2]
    (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) prime_nil)))))) (by decide +kernel)

lemma pr16519 : Nat.Prime 16519 :=
  certify 16519 2 [2753]
    (add_prime pr2753 prime_nil) (by decide +kernel)

lemma pr32575469 : Nat.Prime 32575469 :=
  certify 32575469 2 [16519]
    (add_prime pr16519 prime_nil) (by decide +kernel)

lemma pr82324334351173 : Nat.Prime 82324334351173 :=
  certify 82324334351173 2 [32575469]
    (add_prime pr32575469 prime_nil) (by decide +kernel)

lemma pr3457622042749267 : Nat.Prime 3457622042749267 :=
  certify 3457622042749267 2 [82324334351173]
    (add_prime pr82324334351173 prime_nil) (by decide +kernel)

lemma pr171857646012809566969 : Nat.Prime 171857646012809566969 :=
  certify 171857646012809566969 3 [3457622042749267]
    (add_prime pr3457622042749267 prime_nil) (by decide +kernel)

lemma pr1613 : Nat.Prime 1613 :=
  certify 1613 3 [31,13]
    (add_prime (by decide +kernel : Nat.Prime 31) (add_prime (by decide +kernel : Nat.Prime 13) prime_nil)) (by decide +kernel)

lemma pr9679 : Nat.Prime 9679 :=
  certify 9679 2 [1613]
    (add_prime pr1613 prime_nil) (by decide +kernel)

lemma pr4878217 : Nat.Prime 4878217 :=
  certify 4878217 2 [9679]
    (add_prime pr9679 prime_nil) (by decide +kernel)

lemma pr907 : Nat.Prime 907 :=
  certify 907 2 [151]
    (add_prime pr151 prime_nil) (by decide +kernel)

lemma pr137514790814521 : Nat.Prime 137514790814521 :=
  certify 137514790814521 2 [4878217,907]
    (add_prime pr4878217 (add_prime pr907 prime_nil)) (by decide +kernel)

lemma pr40290733590328136833 : Nat.Prime 40290733590328136833 :=
  certify 40290733590328136833 3 [137514790814521]
    (add_prime pr137514790814521 prime_nil) (by decide +kernel)

lemma pr4003 : Nat.Prime 4003 :=
  certify 4003 2 [29,23]
    (add_prime (by decide +kernel : Nat.Prime 29) (add_prime (by decide +kernel : Nat.Prime 23) prime_nil)) (by decide +kernel)

lemma pr120091 : Nat.Prime 120091 :=
  certify 120091 2 [4003]
    (add_prime pr4003 prime_nil) (by decide +kernel)

lemma pr67491143 : Nat.Prime 67491143 :=
  certify 67491143 2 [120091]
    (add_prime pr120091 prime_nil) (by decide +kernel)

lemma pr467 : Nat.Prime 467 :=
  certify 467 2 [233]
    (add_prime pr233 prime_nil) (by decide +kernel)

lemma pr9341 : Nat.Prime 9341 :=
  certify 9341 2 [467]
    (add_prime pr467 prime_nil) (by decide +kernel)

lemma pr34655111 : Nat.Prime 34655111 :=
  certify 34655111 2 [9341]
    (add_prime pr9341 prime_nil) (by decide +kernel)

lemma pr24474386178031119073 : Nat.Prime 24474386178031119073 :=
  certify 24474386178031119073 3 [67491143,34655111]
    (add_prime pr67491143 (add_prime pr34655111 prime_nil)) (by decide +kernel)

lemma pr359 : Nat.Prime 359 :=
  certify 359 2 [179]
    (add_prime pr179 prime_nil) (by decide +kernel)

lemma pr25849 : Nat.Prime 25849 :=
  certify 25849 2 [359]
    (add_prime pr359 prime_nil) (by decide +kernel)

lemma pr568679 : Nat.Prime 568679 :=
  certify 568679 2 [25849]
    (add_prime pr25849 prime_nil) (by decide +kernel)

lemma pr7789 : Nat.Prime 7789 :=
  certify 7789 2 [59,11]
    (add_prime (by decide +kernel : Nat.Prime 59) (add_prime (by decide +kernel : Nat.Prime 11) prime_nil)) (by decide +kernel)

lemma pr11808888988847 : Nat.Prime 11808888988847 :=
  certify 11808888988847 2 [568679,7789]
    (add_prime pr568679 (add_prime pr7789 prime_nil)) (by decide +kernel)

lemma pr20597276734348736647 : Nat.Prime 20597276734348736647 :=
  certify 20597276734348736647 3 [11808888988847]
    (add_prime pr11808888988847 prime_nil) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma known2617 : Nat.Prime 20815047099026323257806675143935315245000606320386981580413335663090242082815432995265098589392031228667730473843062779195713776017918917013121073130839039077907880629653588944202322774462326914006584257849232002558050878023575918651686915831015715166128163750577661757268447302500316523850227465632729819785840933960476441995094447131053119719237234706945743000184938183584415225694074338513980952813759887400071071078397968831132690191141545644878174595251413988926012846145007091998393975114834622586096614105658373816787662498366560890295299138528254067663483963612747930019524852659168022079446368475164502311988764660026941548192256786223297786584104610756947392835265037107071204166614305707510898432511257347889222531434492328170692410272342633590329039652079499645847933435947691 :=
  certify 20815047099026323257806675143935315245000606320386981580413335663090242082815432995265098589392031228667730473843062779195713776017918917013121073130839039077907880629653588944202322774462326914006584257849232002558050878023575918651686915831015715166128163750577661757268447302500316523850227465632729819785840933960476441995094447131053119719237234706945743000184938183584415225694074338513980952813759887400071071078397968831132690191141545644878174595251413988926012846145007091998393975114834622586096614105658373816787662498366560890295299138528254067663483963612747930019524852659168022079446368475164502311988764660026941548192256786223297786584104610756947392835265037107071204166614305707510898432511257347889222531434492328170692410272342633590329039652079499645847933435947691 3 [847676809695323228372386223737948820266344360100553839813537,30414028470765822165976581508161866432602988327347,576694829762330794568961139476826913,35695338233523972669330604417,5823175598896708439732353,2331066870511508315059441,2077756847362348863128179,870035986098720987332873,88116165754061081804047,33157029794959983067039,171857646012809566969,40290733590328136833,24474386178031119073,20597276734348736647]
    (add_prime prx30a5c2343924c0a73b (add_prime prxfd25eddaa5d08684e8 (add_prime pr576694829762330794568961139476826913 (add_prime pr35695338233523972669330604417 (add_prime pr5823175598896708439732353 (add_prime pr2331066870511508315059441 (add_prime pr2077756847362348863128179 (add_prime pr870035986098720987332873 (add_prime pr88116165754061081804047 (add_prime pr33157029794959983067039 (add_prime pr171857646012809566969 (add_prime pr40290733590328136833 (add_prime pr24474386178031119073 (add_prime pr20597276734348736647 prime_nil)))))))))))))) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block30 (p : ℕ) (lo : 30 ≤ p) (hi : p < 90) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=30) (length:=60) [31,37,41,43,47,53,59,61,67,71,73,79,83,89] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact computed_prime 31 _ (by decide +kernel) known31
  · exact (one_factor _ _ 1777 1776 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 83 84 pass (by decide +kernel)).elim
  · exact computed_prime 43 _ (by decide +kernel) known43
  · exact (one_factor _ _ 283 284 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 107 108 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 2833 2832 pass (by decide +kernel)).elim
  · exact computed_prime 61 _ (by decide +kernel) known61
  · exact (one_factor _ _ 7327657 7327656 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 56409643 56409644 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 1753 1752 pass (by decide +kernel)).elim
  · exact computed_prime 79 _ (by decide +kernel) known79
  · exact (one_factor _ _ 499 500 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 179 180 pass (by decide +kernel)).elim

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block90 (p : ℕ) (lo : 90 ≤ p) (hi : p < 150) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=90) (length:=60) [97,101,103,107,109,113,127,131,137,139,149] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (one_factor _ _ 971 972 pass (by decide +kernel)).elim
  · exact computed_prime 101 _ (by decide +kernel) known101
  · exact (direct_exclusion 103 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 643 644 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 104124649 104124648 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 227 228 pass (by decide +kernel)).elim
  · exact computed_prime 127 _ (by decide +kernel) known127
  · exact (one_factor _ _ 1049 1048 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 1097 1096 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 4506937 4506936 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 1193 1192 pass (by decide +kernel)).elim

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block150 (p : ℕ) (lo : 150 ≤ p) (hi : p < 210) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=150) (length:=60) [151,157,163,167,173,179,181,191,193,197,199] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (one_factor _ _ 18717738334417 18717738334416 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 15073 15072 pass (by decide +kernel)).elim
  · exact (direct_exclusion 163 hp (by decide) pass (by decide +kernel)).elim
  · exact computed_prime 167 _ (by decide +kernel) known167
  · exact (one_factor _ _ 347 348 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 58745093521 58745093520 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 1811 1812 pass (by decide +kernel)).elim
  · exact computed_prime 191 _ (by decide +kernel) known191
  · exact (one_factor _ _ 6563 6564 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 197002597249 197002597248 pass (by decide +kernel)).elim
  · exact computed_prime 199 _ (by decide +kernel) known199

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block210 (p : ℕ) (lo : 210 ≤ p) (hi : p < 270) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=210) (length:=60) [211,223,227,229,233,239,241,251,257,263,269] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (one_factor _ _ 4643 4644 pass (by decide +kernel)).elim
  · exact (direct_exclusion 223 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 297371 297372 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 18754643 18754644 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 467 468 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 340337 340336 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 2411 2412 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 238451 238452 pass (by decide +kernel)).elim
  · exact (direct_exclusion 257 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 1579 1580 pass (by decide +kernel)).elim
  · exact (direct_exclusion 269 hp (by decide) pass (by decide +kernel)).elim

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block270 (p : ℕ) (lo : 270 ≤ p) (hi : p < 330) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=270) (length:=60) [271,277,281,283,293,307,311,313,317] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (one_factor _ _ 1627 1628 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 25792643401363 25792643401364 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 563 564 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 1699 1700 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 587 588 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 1249678499 1249678500 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 64067 64068 pass (by decide +kernel)).elim
  · exact computed_prime 313 _ (by decide +kernel) known313
  · exact (one_factor _ _ 326330579 326330580 pass (by decide +kernel)).elim

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block330 (p : ℕ) (lo : 330 ≤ p) (hi : p < 390) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=330) (length:=60) [331,337,347,349,353,359,367,373,379,383,389] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (one_factor _ _ 5297 5296 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 21569 21568 pass (by decide +kernel)).elim
  · exact computed_prime 347 _ (by decide +kernel) known347
  · exact (one_factor _ _ 131282633 131282632 pass (by decide +kernel)).elim
  · exact (direct_exclusion 353 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 3536450843 3536450844 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 2203 2204 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 60427 60428 pass (by decide +kernel)).elim
  · exact (direct_exclusion 379 hp (by decide) pass (by decide +kernel)).elim
  · exact (direct_exclusion 383 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 1074456464321 1074456464320 pass (by decide +kernel)).elim

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block390 (p : ℕ) (lo : 390 ≤ p) (hi : p < 450) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=390) (length:=60) [397,401,409,419,421,431,433,439,443,449] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (one_factor _ _ 13499 13500 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 18885983617 18885983616 pass (by decide +kernel)).elim
  · exact (direct_exclusion 409 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 5867 5868 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 4211 4212 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 1807447391779 1807447391780 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 2837017 2837016 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 3740281 3740280 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 48731 48732 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 194867 194868 pass (by decide +kernel)).elim

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block450 (p : ℕ) (lo : 450 ≤ p) (hi : p < 510) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=450) (length:=60) [457,461,463,467,479,487,491,499,503,509] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (direct_exclusion 457 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 99577 99576 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 2356759188941953 2356759188941952 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 33702457 33702456 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 3833 3832 pass (by decide +kernel)).elim
  · exact (direct_exclusion 487 hp (by decide) pass (by decide +kernel)).elim
  · exact (direct_exclusion 491 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 163673 163672 pass (by decide +kernel)).elim
  · exact (direct_exclusion 503 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 1019 1020 pass (by decide +kernel)).elim

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block510 (p : ℕ) (lo : 510 ≤ p) (hi : p < 570) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=510) (length:=60) [521,523,541,547,557,563,569] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (one_factor _ _ 501203 501204 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 36667531 36667532 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 86561 86560 pass (by decide +kernel)).elim
  · exact (direct_exclusion 547 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 4457 4456 pass (by decide +kernel)).elim
  · exact (direct_exclusion 563 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 10243 10244 pass (by decide +kernel)).elim

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block570 (p : ℕ) (lo : 570 ≤ p) (hi : p < 630) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=570) (length:=60) [571,577,587,593,599,601,607,613,617,619] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (one_factor _ _ 9137 9136 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 75011 75012 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 2769467 2769468 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 1187 1188 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 366994123 366994124 pass (by decide +kernel)).elim
  · exact (direct_exclusion 601 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 115331 115332 pass (by decide +kernel)).elim
  · exact (direct_exclusion 613 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 4937 4936 pass (by decide +kernel)).elim
  · exact (direct_exclusion 619 hp (by decide) pass (by decide +kernel)).elim

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block630 (p : ℕ) (lo : 630 ≤ p) (hi : p < 690) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=630) (length:=60) [631,641,643,647,653,659,661,673,677,683] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (one_factor _ _ 8309009 8309008 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 1283 1284 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 1081756861144651 1081756861144652 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 4570409 4570408 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 1307 1308 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 67219 67220 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 206233 206232 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 1330725593 1330725592 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 2920579 2920580 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 1676083 1676084 pass (by decide +kernel)).elim

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block690 (p : ℕ) (lo : 690 ≤ p) (hi : p < 750) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=690) (length:=60) [691,701,709,719,727,733,739,743] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (one_factor _ _ 4668478921 4668478920 pass (by decide +kernel)).elim
  · exact computed_prime 701 _ (by decide +kernel) known701
  · exact (one_factor _ _ 340321 340320 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 34513 34512 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 11633 11632 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 396485324677401403 396485324677401404 pass (by decide +kernel)).elim
  · exact (direct_exclusion 739 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 22291 22292 pass (by decide +kernel)).elim

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block750 (p : ℕ) (lo : 750 ≤ p) (hi : p < 810) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=750) (length:=60) [751,757,761,769,773,787,797,809] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (one_factor _ _ 274867 274868 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 417817067 417817068 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 1523 1524 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 36913 36912 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 533371 533372 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 942827 942828 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 875107 875108 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 1619 1620 pass (by decide +kernel)).elim

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block810 (p : ℕ) (lo : 810 ≤ p) (hi : p < 870) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=810) (length:=60) [811,821,823,827,829,839,853,857,859,863] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (direct_exclusion 811 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 6569 6568 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 316033 316032 pass (by decide +kernel)).elim
  · exact (direct_exclusion 827 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 131147801 131147800 pass (by decide +kernel)).elim
  · exact (direct_exclusion 839 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 2465171 2465172 pass (by decide +kernel)).elim
  · exact (direct_exclusion 857 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 4045891 4045892 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 535070645969 535070645968 pass (by decide +kernel)).elim

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block870 (p : ℕ) (lo : 870 ≤ p) (hi : p < 930) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=870) (length:=60) [877,881,883,887,907,911,919,929] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (one_factor _ _ 29819 29820 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 22907 22908 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 21193 21192 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 5323 5324 pass (by decide +kernel)).elim
  · exact (direct_exclusion 907 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 830833 830832 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 14968673 14968672 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 8243947 8243948 pass (by decide +kernel)).elim

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block930 (p : ℕ) (lo : 930 ≤ p) (hi : p < 990) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=930) (length:=60) [937,941,947,953,961,967,971,977,983] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (one_factor _ _ 1431737 1431736 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 1738969 1738968 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 7577 7576 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 1907 1908 pass (by decide +kernel)).elim
  · norm_num at hp
  · exact (one_factor _ _ 440953 440952 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 495211 495212 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 7817 7816 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 880060241 880060240 pass (by decide +kernel)).elim

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block990 (p : ℕ) (lo : 990 ≤ p) (hi : p < 1050) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=990) (length:=60) [991,997,1009,1013,1019,1021,1031,1033,1039,1049] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (one_factor _ _ 3060209 3060208 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 614153 614152 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 962587 962588 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 2027 2028 pass (by decide +kernel)).elim
  · exact (direct_exclusion 1019 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 10211 10212 pass (by decide +kernel)).elim
  · exact (direct_exclusion 1031 hp (by decide) pass (by decide +kernel)).elim
  · exact (direct_exclusion 1033 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 155851 155852 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 2099 2100 pass (by decide +kernel)).elim

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block1050 (p : ℕ) (lo : 1050 ≤ p) (hi : p < 1110) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=1050) (length:=60) [1051,1061,1063,1069,1087,1091,1093,1097,1103,1109] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (one_factor _ _ 26015176530521 26015176530520 pass (by decide +kernel)).elim
  · exact (direct_exclusion 1061 hp (by decide) pass (by decide +kernel)).elim
  · exact (direct_exclusion 1063 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 7681945177 7681945176 pass (by decide +kernel)).elim
  · exact (direct_exclusion 1087 hp (by decide) pass (by decide +kernel)).elim
  · exact (direct_exclusion 1091 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 306041 306040 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 1237417 1237416 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 227219 227220 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 314468041 314468040 pass (by decide +kernel)).elim

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block1110 (p : ℕ) (lo : 1110 ≤ p) (hi : p < 1170) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=1110) (length:=60) [1117,1123,1129,1147,1151,1153,1163] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (direct_exclusion 1117 hp (by decide) pass (by decide +kernel)).elim
  · exact (direct_exclusion 1123 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 5297035427 5297035428 pass (by decide +kernel)).elim
  · norm_num at hp
  · exact (one_factor _ _ 9209 9208 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 27673 27672 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 59301371 59301372 pass (by decide +kernel)).elim

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block1170 (p : ℕ) (lo : 1170 ≤ p) (hi : p < 1230) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=1170) (length:=60) [1171,1181,1187,1193,1201,1213,1217,1223,1229] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (one_factor _ _ 25763 25764 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 49603 49604 pass (by decide +kernel)).elim
  · exact (direct_exclusion 1187 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 324497 324496 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 1924003 1924004 pass (by decide +kernel)).elim
  · exact (direct_exclusion 1213 hp (by decide) pass (by decide +kernel)).elim
  · exact (direct_exclusion 1217 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 594379 594380 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 2459 2460 pass (by decide +kernel)).elim

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block1230 (p : ℕ) (lo : 1230 ≤ p) (hi : p < 1290) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=1230) (length:=60) [1231,1237,1249,1259,1271,1277,1279,1283,1289] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (direct_exclusion 1231 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 19793 19792 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 42467 42468 pass (by decide +kernel)).elim
  · exact (direct_exclusion 1259 hp (by decide) pass (by decide +kernel)).elim
  · norm_num at hp
  · exact (one_factor _ _ 888793 888792 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 706009 706008 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 7699 7700 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 2579 2580 pass (by decide +kernel)).elim

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block1290 (p : ℕ) (lo : 1290 ≤ p) (hi : p < 1350) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=1290) (length:=60) [1291,1297,1301,1303,1307,1319,1321,1327,1333] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (one_factor _ _ 28403 28404 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 155752053019 155752053020 pass (by decide +kernel)).elim
  · exact (direct_exclusion 1301 hp (by decide) pass (by decide +kernel)).elim
  · exact (direct_exclusion 1303 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 10457 10456 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 11142913 11142912 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 102725010187 102725010188 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 7963 7964 pass (by decide +kernel)).elim
  · norm_num at hp

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block1350 (p : ℕ) (lo : 1350 ≤ p) (hi : p < 1410) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=1350) (length:=60) [1361,1367,1369,1373,1381,1399,1409] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (one_factor _ _ 10889 10888 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 688969 688968 pass (by decide +kernel)).elim
  · norm_num at hp
  · exact (direct_exclusion 1373 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 14147533469161 14147533469160 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 33577 33576 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 2819 2820 pass (by decide +kernel)).elim

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block1410 (p : ℕ) (lo : 1410 ≤ p) (hi : p < 1470) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=1410) (length:=60) [1423,1427,1429,1433,1439,1447,1451,1453,1457,1459] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (one_factor _ _ 112804057 112804056 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 693523 693524 pass (by decide +kernel)).elim
  · exact (direct_exclusion 1429 hp (by decide) pass (by decide +kernel)).elim
  · exact (direct_exclusion 1433 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 20147 20148 pass (by decide +kernel)).elim
  · exact (direct_exclusion 1447 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 8707 8708 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 52447489 52447488 pass (by decide +kernel)).elim
  · norm_num at hp
  · exact (direct_exclusion 1459 hp (by decide) pass (by decide +kernel)).elim

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block1470 (p : ℕ) (lo : 1470 ≤ p) (hi : p < 1530) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=1470) (length:=60) [1471,1481,1483,1487,1489,1493,1499,1511,1517,1523] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (direct_exclusion 1471 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 2963 2964 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 31994243 31994244 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 321193 321192 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 12344417513 12344417512 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 14084963 14084964 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 44971 44972 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 9067 9068 pass (by decide +kernel)).elim
  · norm_num at hp
  · exact (one_factor _ _ 21323 21324 pass (by decide +kernel)).elim

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block1530 (p : ℕ) (lo : 1530 ≤ p) (hi : p < 1590) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=1530) (length:=60) [1531,1543,1549,1553,1559,1567,1571,1579,1583] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (one_factor _ _ 9187 9188 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 45512329 45512328 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 1592062201 1592062200 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 19846184569 19846184568 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 12473 12472 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 9403 9404 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 12569 12568 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 34739 34740 pass (by decide +kernel)).elim
  · exact (direct_exclusion 1583 hp (by decide) pass (by decide +kernel)).elim

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block1590 (p : ℕ) (lo : 1590 ≤ p) (hi : p < 1650) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=1590) (length:=60) [1591,1597,1601,1607,1609,1613,1619,1621,1627,1637,1643] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at hp
  · exact (direct_exclusion 1597 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 3203 3204 pass (by decide +kernel)).elim
  · exact (direct_exclusion 1607 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 16091 16092 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 38713 38712 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 7124654857429489 7124654857429488 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 29179 29180 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 1978433 1978432 pass (by decide +kernel)).elim
  · exact (direct_exclusion 1637 hp (by decide) pass (by decide +kernel)).elim
  · norm_num at hp

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block1650 (p : ℕ) (lo : 1650 ≤ p) (hi : p < 1710) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=1650) (length:=60) [1657,1663,1667,1669,1681,1693,1697,1699,1709] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (one_factor _ _ 10645257313 10645257312 pass (by decide +kernel)).elim
  · exact (direct_exclusion 1663 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 6064547 6064548 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 16691 16692 pass (by decide +kernel)).elim
  · norm_num at hp
  · exact (direct_exclusion 1693 hp (by decide) pass (by decide +kernel)).elim
  · exact (direct_exclusion 1697 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 118931 118932 pass (by decide +kernel)).elim
  · exact computed_prime 1709 _ (by decide +kernel) known1709

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block1710 (p : ℕ) (lo : 1710 ≤ p) (hi : p < 1770) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=1710) (length:=60) [1721,1723,1733,1739,1741,1747,1753,1759,1763] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (one_factor _ _ 2533313 2533312 pass (by decide +kernel)).elim
  · exact (direct_exclusion 1723 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 3467 3468 pass (by decide +kernel)).elim
  · norm_num at hp
  · exact (direct_exclusion 1741 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 1016572313 1016572312 pass (by decide +kernel)).elim
  · exact (direct_exclusion 1753 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 15099257 15099256 pass (by decide +kernel)).elim
  · norm_num at hp

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block1770 (p : ℕ) (lo : 1770 ≤ p) (hi : p < 1830) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=1770) (length:=60) [1777,1783,1787,1789,1801,1811,1823,1829] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (direct_exclusion 1777 hp (by decide) pass (by decide +kernel)).elim
  · exact (direct_exclusion 1783 hp (by decide) pass (by decide +kernel)).elim
  · exact (direct_exclusion 1787 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 42937 42936 pass (by decide +kernel)).elim
  · exact (direct_exclusion 1801 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 55137707 55137708 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 10939 10940 pass (by decide +kernel)).elim
  · norm_num at hp

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block1830 (p : ℕ) (lo : 1830 ≤ p) (hi : p < 1890) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=1830) (length:=60) [1831,1847,1849,1861,1867,1871,1873,1877,1879,1889] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (one_factor _ _ 71321113 71321112 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 767775737 767775736 pass (by decide +kernel)).elim
  · norm_num at hp
  · exact (direct_exclusion 1861 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 239827826219 239827826220 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 1313443 1313444 pass (by decide +kernel)).elim
  · exact (direct_exclusion 1873 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 254325010329001 254325010329000 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 1522229335747 1522229335748 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 3779 3780 pass (by decide +kernel)).elim

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block1890 (p : ℕ) (lo : 1890 ≤ p) (hi : p < 1950) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=1890) (length:=60) [1891,1901,1907,1913,1927,1931,1933,1949] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at hp
  · exact (one_factor _ _ 3803 3804 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 977101033 977101032 pass (by decide +kernel)).elim
  · exact (direct_exclusion 1913 hp (by decide) pass (by decide +kernel)).elim
  · norm_num at hp
  · exact (direct_exclusion 1931 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 278353 278352 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 1251259 1251260 pass (by decide +kernel)).elim

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block1950 (p : ℕ) (lo : 1950 ≤ p) (hi : p < 2010) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=1950) (length:=60) [1951,1961,1973,1979,1987,1993,1997,1999,2003] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (one_factor _ _ 4084579398971 4084579398972 pass (by decide +kernel)).elim
  · norm_num at hp
  · exact (one_factor _ _ 3947 3948 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 8802593 8802592 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 11923 11924 pass (by decide +kernel)).elim
  · exact (direct_exclusion 1993 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 232930081 232930080 pass (by decide +kernel)).elim
  · exact (direct_exclusion 1999 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 222717577 222717576 pass (by decide +kernel)).elim

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block2010 (p : ℕ) (lo : 2010 ≤ p) (hi : p < 2070) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=2010) (length:=60) [2011,2017,2021,2027,2029,2039,2053,2063,2069] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (direct_exclusion 2011 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 2936753 2936752 pass (by decide +kernel)).elim
  · norm_num at hp
  · exact (one_factor _ _ 12163 12164 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 961747 961748 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 9541130609089 9541130609088 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 13466353763 13466353764 pass (by decide +kernel)).elim
  · exact (direct_exclusion 2063 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 4139 4140 pass (by decide +kernel)).elim

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block2070 (p : ℕ) (lo : 2070 ≤ p) (hi : p < 2130) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=2070) (length:=60) [2077,2081,2083,2087,2089,2099,2111,2113,2129] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at hp
  · exact (one_factor _ _ 16649 16648 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 104616593 104616592 pass (by decide +kernel)).elim
  · exact (direct_exclusion 2087 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 76106449 76106448 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 34675481 34675480 pass (by decide +kernel)).elim
  · exact (direct_exclusion 2111 hp (by decide) pass (by decide +kernel)).elim
  · exact (direct_exclusion 2113 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 4259 4260 pass (by decide +kernel)).elim

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block2130 (p : ℕ) (lo : 2130 ≤ p) (hi : p < 2190) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=2130) (length:=60) [2131,2137,2141,2143,2153,2161,2173,2179,2183] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (one_factor _ _ 18717206486633 18717206486632 pass (by decide +kernel)).elim
  · exact (direct_exclusion 2137 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 4283 4284 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 115734859 115734860 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 710491 710492 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 1240799816297 1240799816296 pass (by decide +kernel)).elim
  · norm_num at hp
  · exact (one_factor _ _ 402313129 402313128 pass (by decide +kernel)).elim
  · norm_num at hp

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block2190 (p : ℕ) (lo : 2190 ≤ p) (hi : p < 2250) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=2190) (length:=60) [2201,2203,2207,2209,2213,2221,2237,2239,2243] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at hp
  · exact (one_factor _ _ 13219 13220 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 44969833 44969832 pass (by decide +kernel)).elim
  · norm_num at hp
  · exact (direct_exclusion 2213 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 39979 39980 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 4670857 4670856 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 107473 107472 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 6890497 6890496 pass (by decide +kernel)).elim

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block2250 (p : ℕ) (lo : 2250 ≤ p) (hi : p < 2310) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=2250) (length:=60) [2251,2257,2263,2267,2269,2273,2279,2281,2287,2293,2297,2309] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (one_factor _ _ 36017 36016 pass (by decide +kernel)).elim
  · norm_num at hp
  · norm_num at hp
  · exact (direct_exclusion 2267 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 10659763 10659764 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 4547 4548 pass (by decide +kernel)).elim
  · norm_num at hp
  · exact (one_factor _ _ 22811 22812 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 140623057 140623056 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 12625259 12625260 pass (by decide +kernel)).elim
  · exact (direct_exclusion 2297 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 80408617 80408616 pass (by decide +kernel)).elim

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block2310 (p : ℕ) (lo : 2310 ≤ p) (hi : p < 2370) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=2310) (length:=60) [2311,2333,2339,2341,2347,2351,2357] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (direct_exclusion 2311 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 1287817 1287816 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 18713 18712 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 98323 98324 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 14083 14084 pass (by decide +kernel)).elim
  · exact (direct_exclusion 2351 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 23249449 23249448 pass (by decide +kernel)).elim

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block2370 (p : ℕ) (lo : 2370 ≤ p) (hi : p < 2430) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=2370) (length:=60) [2371,2377,2381,2383,2389,2393,2399,2411,2417,2419,2423] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (one_factor _ _ 2083597243361 2083597243360 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 137867 137868 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 228577 228576 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 57193 57192 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 1222886099 1222886100 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 4787 4788 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 33587 33588 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 22303346083 22303346084 pass (by decide +kernel)).elim
  · exact (direct_exclusion 2417 hp (by decide) pass (by decide +kernel)).elim
  · norm_num at hp
  · exact (one_factor _ _ 909473051 909473052 pass (by decide +kernel)).elim

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block2430 (p : ℕ) (lo : 2430 ≤ p) (hi : p < 2490) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=2430) (length:=60) [2437,2441,2447,2449,2459,2467,2473,2477,2479] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (direct_exclusion 2437 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 1191209 1191208 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 14683 14684 pass (by decide +kernel)).elim
  · norm_num at hp
  · exact (direct_exclusion 2459 hp (by decide) pass (by decide +kernel)).elim
  · exact (direct_exclusion 2467 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 242452921 242452920 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 44587 44588 pass (by decide +kernel)).elim
  · norm_num at hp

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block2490 (p : ℕ) (lo : 2490 ≤ p) (hi : p < 2550) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=2490) (length:=60) [2491,2501,2503,2521,2531,2537,2539,2543,2549] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at hp
  · norm_num at hp
  · exact (one_factor _ _ 33920657 33920656 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 5573809993 5573809992 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 491560697 491560696 pass (by decide +kernel)).elim
  · norm_num at hp
  · exact (direct_exclusion 2539 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 1464769 1464768 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 5099 5100 pass (by decide +kernel)).elim

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block2550 (p : ℕ) (lo : 2550 ≤ p) (hi : p < 2610) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=2550) (length:=60) [2551,2557,2573,2579,2591,2593,2609] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (one_factor _ _ 15307 15308 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 155612167241 155612167240 pass (by decide +kernel)).elim
  · norm_num at hp
  · exact (one_factor _ _ 14891147 14891148 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 20946695947 20946695948 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 8821387 8821388 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 20873 20872 pass (by decide +kernel)).elim

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block2610 (p : ℕ) (lo : 2610 ≤ p) (hi : p < 2670) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=2610) (length:=60) [2617,2621,2623,2627,2633,2647,2657,2659,2663] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact computed_prime 2617 _ (by decide +kernel) known2617
  · exact (one_factor _ _ 43604081609419 43604081609420 pass (by decide +kernel)).elim
  · norm_num at hp
  · norm_num at hp
  · exact (one_factor _ _ 215884937 215884936 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 8110409 8110408 pass (by decide +kernel)).elim
  · exact (direct_exclusion 2657 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 56912491481 56912491480 pass (by decide +kernel)).elim
  · exact (direct_exclusion 2663 hp (by decide) pass (by decide +kernel)).elim

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block2670 (p : ℕ) (lo : 2670 ≤ p) (hi : p < 2730) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=2670) (length:=60) [2671,2677,2683,2687,2689,2693,2699,2701,2707,2711,2713,2719,2729] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (direct_exclusion 2671 hp (by decide) pass (by decide +kernel)).elim
  · exact (direct_exclusion 2677 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 250398288859 250398288860 pass (by decide +kernel)).elim
  · exact (direct_exclusion 2687 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 26891 26892 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 5387 5388 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 469627 469628 pass (by decide +kernel)).elim
  · norm_num at hp
  · exact (one_factor _ _ 43313 43312 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 16267 16268 pass (by decide +kernel)).elim
  · exact (direct_exclusion 2713 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 174017 174016 pass (by decide +kernel)).elim
  · exact (direct_exclusion 2729 hp (by decide) pass (by decide +kernel)).elim

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block2730 (p : ℕ) (lo : 2730 ≤ p) (hi : p < 2790) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=2730) (length:=60) [2731,2741,2747,2749,2753,2759,2767,2773,2777,2789] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (direct_exclusion 2731 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 5483 5484 pass (by decide +kernel)).elim
  · norm_num at hp
  · exact (direct_exclusion 2749 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 5507 5508 pass (by decide +kernel)).elim
  · norm_num at hp
  · exact (one_factor _ _ 44273 44272 pass (by decide +kernel)).elim
  · norm_num at hp
  · exact (direct_exclusion 2777 hp (by decide) pass (by decide +kernel)).elim
  · exact (direct_exclusion 2789 hp (by decide) pass (by decide +kernel)).elim

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block2790 (p : ℕ) (lo : 2790 ≤ p) (hi : p < 2850) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=2790) (length:=60) [2791,2797,2801,2803,2809,2819,2833,2837,2843] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (direct_exclusion 2791 hp (by decide) pass (by decide +kernel)).elim
  · exact (direct_exclusion 2797 hp (by decide) pass (by decide +kernel)).elim
  · exact (direct_exclusion 2801 hp (by decide) pass (by decide +kernel)).elim
  · exact (direct_exclusion 2803 hp (by decide) pass (by decide +kernel)).elim
  · norm_num at hp
  · exact (one_factor _ _ 2542739 2542740 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 11455360153 11455360152 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 2269601 2269600 pass (by decide +kernel)).elim
  · exact (direct_exclusion 2843 hp (by decide) pass (by decide +kernel)).elim

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block2850 (p : ℕ) (lo : 2850 ≤ p) (hi : p < 2910) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=2850) (length:=60) [2851,2857,2861,2867,2879,2881,2887,2897,2903,2909] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (one_factor _ _ 17107 17108 pass (by decide +kernel)).elim
  · exact (direct_exclusion 2857 hp (by decide) pass (by decide +kernel)).elim
  · exact (direct_exclusion 2861 hp (by decide) pass (by decide +kernel)).elim
  · norm_num at hp
  · exact (one_factor _ _ 130384153 130384152 pass (by decide +kernel)).elim
  · norm_num at hp
  · exact (direct_exclusion 2887 hp (by decide) pass (by decide +kernel)).elim
  · exact (direct_exclusion 2897 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 17419 17420 pass (by decide +kernel)).elim
  · exact (direct_exclusion 2909 hp (by decide) pass (by decide +kernel)).elim

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block2910 (p : ℕ) (lo : 2910 ≤ p) (hi : p < 2970) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=2910) (length:=60) [2911,2917,2923,2927,2939,2953,2957,2963,2969] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at hp
  · exact (direct_exclusion 2917 hp (by decide) pass (by decide +kernel)).elim
  · norm_num at hp
  · exact (one_factor _ _ 23417 23416 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 94049 94048 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 13820041 13820040 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 70969 70968 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 23074658801 23074658800 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 5939 5940 pass (by decide +kernel)).elim

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block2970 (p : ℕ) (lo : 2970 ≤ p) (hi : p < 3030) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=2970) (length:=60) [2971,2993,2999,3001,3007,3011,3019,3023] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (one_factor _ _ 2632632811 2632632812 pass (by decide +kernel)).elim
  · norm_num at hp
  · exact (one_factor _ _ 23993 23992 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 46935641 46935640 pass (by decide +kernel)).elim
  · norm_num at hp
  · exact (one_factor _ _ 12214655702731529 12214655702731528 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 44999834993257 44999834993256 pass (by decide +kernel)).elim
  · exact (direct_exclusion 3023 hp (by decide) pass (by decide +kernel)).elim

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block3030 (p : ℕ) (lo : 3030 ≤ p) (hi : p < 3090) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=3030) (length:=60) [3037,3041,3049,3053,3061,3067,3071,3079,3083,3089] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (one_factor _ _ 48593 48592 pass (by decide +kernel)).elim
  · exact (direct_exclusion 3041 hp (by decide) pass (by decide +kernel)).elim
  · exact (direct_exclusion 3049 hp (by decide) pass (by decide +kernel)).elim
  · norm_num at hp
  · exact (one_factor _ _ 275491 275492 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 21395393 21395392 pass (by decide +kernel)).elim
  · norm_num at hp
  · exact (direct_exclusion 3079 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 2605202827 2605202828 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 2001673 2001672 pass (by decide +kernel)).elim

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block3090 (p : ℕ) (lo : 3090 ≤ p) (hi : p < 3150) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=3090) (length:=60) [3109,3119,3121,3127,3131,3137,3139,3149] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (direct_exclusion 3109 hp (by decide) pass (by decide +kernel)).elim
  · exact (direct_exclusion 3119 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 56179 56180 pass (by decide +kernel)).elim
  · norm_num at hp
  · norm_num at hp
  · exact (one_factor _ _ 26582939 26582940 pass (by decide +kernel)).elim
  · norm_num at hp
  · norm_num at hp

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block3150 (p : ℕ) (lo : 3150 ≤ p) (hi : p < 3210) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=3150) (length:=60) [3163,3167,3169,3181,3187,3191,3193,3203,3209] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (one_factor _ _ 1800986897 1800986896 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 1596169 1596168 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 5171809 5171808 pass (by decide +kernel)).elim
  · exact (direct_exclusion 3181 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 605531 605532 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 3624977 3624976 pass (by decide +kernel)).elim
  · norm_num at hp
  · exact (one_factor _ _ 44843 44844 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 25673 25672 pass (by decide +kernel)).elim

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block3210 (p : ℕ) (lo : 3210 ≤ p) (hi : p < 3270) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=3210) (length:=60) [3217,3221,3229,3233,3239,3251,3253,3257,3259] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (one_factor _ _ 7489177 7489176 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 135283 135284 pass (by decide +kernel)).elim
  · exact (direct_exclusion 3229 hp (by decide) pass (by decide +kernel)).elim
  · norm_num at hp
  · norm_num at hp
  · exact (one_factor _ _ 303636899 303636900 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 130121 130120 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 5967000268841 5967000268840 pass (by decide +kernel)).elim
  · exact (direct_exclusion 3259 hp (by decide) pass (by decide +kernel)).elim

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block3270 (p : ℕ) (lo : 3270 ≤ p) (hi : p < 3330) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=3270) (length:=60) [3271,3293,3299,3301,3307,3313,3317,3319,3323,3329] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (direct_exclusion 3271 hp (by decide) pass (by decide +kernel)).elim
  · norm_num at hp
  · exact (direct_exclusion 3299 hp (by decide) pass (by decide +kernel)).elim
  · exact (direct_exclusion 3301 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 19843 19844 pass (by decide +kernel)).elim
  · exact (direct_exclusion 3313 hp (by decide) pass (by decide +kernel)).elim
  · norm_num at hp
  · exact (one_factor _ _ 430753097 430753096 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 46523 46524 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 6659 6660 pass (by decide +kernel)).elim

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block3330 (p : ℕ) (lo : 3330 ≤ p) (hi : p < 3390) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=3330) (length:=60) [3331,3337,3343,3347,3359,3361,3371,3373,3379,3389] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (one_factor _ _ 15609067 15609068 pass (by decide +kernel)).elim
  · norm_num at hp
  · exact (one_factor _ _ 93105856708393 93105856708392 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 4197139 4197140 pass (by decide +kernel)).elim
  · exact (direct_exclusion 3359 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 53777 53776 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 1618081 1618080 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 647617 647616 pass (by decide +kernel)).elim
  · norm_num at hp
  · exact (one_factor _ _ 6779 6780 pass (by decide +kernel)).elim

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block3390 (p : ℕ) (lo : 3390 ≤ p) (hi : p < 3450) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=3390) (length:=60) [3391,3397,3403,3407,3413,3431,3433,3449] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (one_factor _ _ 20347 20348 pass (by decide +kernel)).elim
  · norm_num at hp
  · norm_num at hp
  · exact (one_factor _ _ 7815659 7815660 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 6827 6828 pass (by decide +kernel)).elim
  · norm_num at hp
  · exact (direct_exclusion 3433 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 6899 6900 pass (by decide +kernel)).elim

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block3450 (p : ℕ) (lo : 3450 ≤ p) (hi : p < 3510) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=3450) (length:=60) [3457,3461,3463,3467,3469,3481,3491,3499,3503] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (one_factor _ _ 55313 55312 pass (by decide +kernel)).elim
  · exact (direct_exclusion 3461 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 25639297067 25639297068 pass (by decide +kernel)).elim
  · exact (direct_exclusion 3467 hp (by decide) pass (by decide +kernel)).elim
  · exact (direct_exclusion 3469 hp (by decide) pass (by decide +kernel)).elim
  · norm_num at hp
  · exact (one_factor _ _ 20947 20948 pass (by decide +kernel)).elim
  · exact (one_factor _ _ 6349672641329 6349672641328 pass (by decide +kernel)).elim
  · norm_num at hp

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
lemma block3510 (p : ℕ) (lo : 3510 ≤ p) (hi : p < 3539) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  have t := pre_sieve (start:=3510) (length:=29) [3511,3517,3527,3529,3533] (by decide) (by decide +kernel) lo hi hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl
  · exact (one_factor _ _ 1537819 1537820 pass (by decide +kernel)).elim
  · exact (direct_exclusion 3517 hp (by decide) pass (by decide +kernel)).elim
  · exact (direct_exclusion 3527 hp (by decide) pass (by decide +kernel)).elim
  · exact (direct_exclusion 3529 hp (by decide) pass (by decide +kernel)).elim
  · exact (one_factor _ _ 84793 84792 pass (by decide +kernel)).elim

lemma range30to150 (p : ℕ) (lo : 30 ≤ p) (hi : p < 150) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 90 with t|t
  · exact block30 p lo t hp pass
  · exact block90 p t hi hp pass

lemma range150to270 (p : ℕ) (lo : 150 ≤ p) (hi : p < 270) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 210 with t|t
  · exact block150 p lo t hp pass
  · exact block210 p t hi hp pass

lemma range270to390 (p : ℕ) (lo : 270 ≤ p) (hi : p < 390) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 330 with t|t
  · exact block270 p lo t hp pass
  · exact block330 p t hi hp pass

lemma range390to510 (p : ℕ) (lo : 390 ≤ p) (hi : p < 510) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 450 with t|t
  · exact block390 p lo t hp pass
  · exact block450 p t hi hp pass

lemma range510to630 (p : ℕ) (lo : 510 ≤ p) (hi : p < 630) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 570 with t|t
  · exact block510 p lo t hp pass
  · exact block570 p t hi hp pass

lemma range630to750 (p : ℕ) (lo : 630 ≤ p) (hi : p < 750) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 690 with t|t
  · exact block630 p lo t hp pass
  · exact block690 p t hi hp pass

lemma range750to870 (p : ℕ) (lo : 750 ≤ p) (hi : p < 870) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 810 with t|t
  · exact block750 p lo t hp pass
  · exact block810 p t hi hp pass

lemma range870to990 (p : ℕ) (lo : 870 ≤ p) (hi : p < 990) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 930 with t|t
  · exact block870 p lo t hp pass
  · exact block930 p t hi hp pass

lemma range990to1110 (p : ℕ) (lo : 990 ≤ p) (hi : p < 1110) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 1050 with t|t
  · exact block990 p lo t hp pass
  · exact block1050 p t hi hp pass

lemma range1110to1230 (p : ℕ) (lo : 1110 ≤ p) (hi : p < 1230) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 1170 with t|t
  · exact block1110 p lo t hp pass
  · exact block1170 p t hi hp pass

lemma range1230to1350 (p : ℕ) (lo : 1230 ≤ p) (hi : p < 1350) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 1290 with t|t
  · exact block1230 p lo t hp pass
  · exact block1290 p t hi hp pass

lemma range1350to1470 (p : ℕ) (lo : 1350 ≤ p) (hi : p < 1470) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 1410 with t|t
  · exact block1350 p lo t hp pass
  · exact block1410 p t hi hp pass

lemma range1470to1590 (p : ℕ) (lo : 1470 ≤ p) (hi : p < 1590) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 1530 with t|t
  · exact block1470 p lo t hp pass
  · exact block1530 p t hi hp pass

lemma range1590to1710 (p : ℕ) (lo : 1590 ≤ p) (hi : p < 1710) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 1650 with t|t
  · exact block1590 p lo t hp pass
  · exact block1650 p t hi hp pass

lemma range1710to1830 (p : ℕ) (lo : 1710 ≤ p) (hi : p < 1830) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 1770 with t|t
  · exact block1710 p lo t hp pass
  · exact block1770 p t hi hp pass

lemma range1830to1950 (p : ℕ) (lo : 1830 ≤ p) (hi : p < 1950) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 1890 with t|t
  · exact block1830 p lo t hp pass
  · exact block1890 p t hi hp pass

lemma range1950to2070 (p : ℕ) (lo : 1950 ≤ p) (hi : p < 2070) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 2010 with t|t
  · exact block1950 p lo t hp pass
  · exact block2010 p t hi hp pass

lemma range2070to2190 (p : ℕ) (lo : 2070 ≤ p) (hi : p < 2190) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 2130 with t|t
  · exact block2070 p lo t hp pass
  · exact block2130 p t hi hp pass

lemma range2190to2310 (p : ℕ) (lo : 2190 ≤ p) (hi : p < 2310) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 2250 with t|t
  · exact block2190 p lo t hp pass
  · exact block2250 p t hi hp pass

lemma range2310to2430 (p : ℕ) (lo : 2310 ≤ p) (hi : p < 2430) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 2370 with t|t
  · exact block2310 p lo t hp pass
  · exact block2370 p t hi hp pass

lemma range2430to2550 (p : ℕ) (lo : 2430 ≤ p) (hi : p < 2550) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 2490 with t|t
  · exact block2430 p lo t hp pass
  · exact block2490 p t hi hp pass

lemma range2550to2670 (p : ℕ) (lo : 2550 ≤ p) (hi : p < 2670) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 2610 with t|t
  · exact block2550 p lo t hp pass
  · exact block2610 p t hi hp pass

lemma range2670to2790 (p : ℕ) (lo : 2670 ≤ p) (hi : p < 2790) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 2730 with t|t
  · exact block2670 p lo t hp pass
  · exact block2730 p t hi hp pass

lemma range2790to2910 (p : ℕ) (lo : 2790 ≤ p) (hi : p < 2910) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 2850 with t|t
  · exact block2790 p lo t hp pass
  · exact block2850 p t hi hp pass

lemma range2910to3030 (p : ℕ) (lo : 2910 ≤ p) (hi : p < 3030) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 2970 with t|t
  · exact block2910 p lo t hp pass
  · exact block2970 p t hi hp pass

lemma range3030to3150 (p : ℕ) (lo : 3030 ≤ p) (hi : p < 3150) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 3090 with t|t
  · exact block3030 p lo t hp pass
  · exact block3090 p t hi hp pass

lemma range3150to3270 (p : ℕ) (lo : 3150 ≤ p) (hi : p < 3270) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 3210 with t|t
  · exact block3150 p lo t hp pass
  · exact block3210 p t hi hp pass

lemma range3270to3390 (p : ℕ) (lo : 3270 ≤ p) (hi : p < 3390) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 3330 with t|t
  · exact block3270 p lo t hp pass
  · exact block3330 p t hi hp pass

lemma range3390to3510 (p : ℕ) (lo : 3390 ≤ p) (hi : p < 3510) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 3450 with t|t
  · exact block3390 p lo t hp pass
  · exact block3450 p t hi hp pass

lemma range30to270 (p : ℕ) (lo : 30 ≤ p) (hi : p < 270) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 150 with t|t
  · exact range30to150 p lo t hp pass
  · exact range150to270 p t hi hp pass

lemma range270to510 (p : ℕ) (lo : 270 ≤ p) (hi : p < 510) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 390 with t|t
  · exact range270to390 p lo t hp pass
  · exact range390to510 p t hi hp pass

lemma range510to750 (p : ℕ) (lo : 510 ≤ p) (hi : p < 750) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 630 with t|t
  · exact range510to630 p lo t hp pass
  · exact range630to750 p t hi hp pass

lemma range750to990 (p : ℕ) (lo : 750 ≤ p) (hi : p < 990) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 870 with t|t
  · exact range750to870 p lo t hp pass
  · exact range870to990 p t hi hp pass

lemma range990to1230 (p : ℕ) (lo : 990 ≤ p) (hi : p < 1230) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 1110 with t|t
  · exact range990to1110 p lo t hp pass
  · exact range1110to1230 p t hi hp pass

lemma range1230to1470 (p : ℕ) (lo : 1230 ≤ p) (hi : p < 1470) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 1350 with t|t
  · exact range1230to1350 p lo t hp pass
  · exact range1350to1470 p t hi hp pass

lemma range1470to1710 (p : ℕ) (lo : 1470 ≤ p) (hi : p < 1710) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 1590 with t|t
  · exact range1470to1590 p lo t hp pass
  · exact range1590to1710 p t hi hp pass

lemma range1710to1950 (p : ℕ) (lo : 1710 ≤ p) (hi : p < 1950) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 1830 with t|t
  · exact range1710to1830 p lo t hp pass
  · exact range1830to1950 p t hi hp pass

lemma range1950to2190 (p : ℕ) (lo : 1950 ≤ p) (hi : p < 2190) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 2070 with t|t
  · exact range1950to2070 p lo t hp pass
  · exact range2070to2190 p t hi hp pass

lemma range2190to2430 (p : ℕ) (lo : 2190 ≤ p) (hi : p < 2430) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 2310 with t|t
  · exact range2190to2310 p lo t hp pass
  · exact range2310to2430 p t hi hp pass

lemma range2430to2670 (p : ℕ) (lo : 2430 ≤ p) (hi : p < 2670) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 2550 with t|t
  · exact range2430to2550 p lo t hp pass
  · exact range2550to2670 p t hi hp pass

lemma range2670to2910 (p : ℕ) (lo : 2670 ≤ p) (hi : p < 2910) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 2790 with t|t
  · exact range2670to2790 p lo t hp pass
  · exact range2790to2910 p t hi hp pass

lemma range2910to3150 (p : ℕ) (lo : 2910 ≤ p) (hi : p < 3150) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 3030 with t|t
  · exact range2910to3030 p lo t hp pass
  · exact range3030to3150 p t hi hp pass

lemma range3150to3390 (p : ℕ) (lo : 3150 ≤ p) (hi : p < 3390) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 3270 with t|t
  · exact range3150to3270 p lo t hp pass
  · exact range3270to3390 p t hi hp pass

lemma range3390to3539 (p : ℕ) (lo : 3390 ≤ p) (hi : p < 3539) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 3510 with t|t
  · exact range3390to3510 p lo t hp pass
  · exact block3510 p t hi hp pass

lemma range30to510 (p : ℕ) (lo : 30 ≤ p) (hi : p < 510) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 270 with t|t
  · exact range30to270 p lo t hp pass
  · exact range270to510 p t hi hp pass

lemma range510to990 (p : ℕ) (lo : 510 ≤ p) (hi : p < 990) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 750 with t|t
  · exact range510to750 p lo t hp pass
  · exact range750to990 p t hi hp pass

lemma range990to1470 (p : ℕ) (lo : 990 ≤ p) (hi : p < 1470) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 1230 with t|t
  · exact range990to1230 p lo t hp pass
  · exact range1230to1470 p t hi hp pass

lemma range1470to1950 (p : ℕ) (lo : 1470 ≤ p) (hi : p < 1950) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 1710 with t|t
  · exact range1470to1710 p lo t hp pass
  · exact range1710to1950 p t hi hp pass

lemma range1950to2430 (p : ℕ) (lo : 1950 ≤ p) (hi : p < 2430) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 2190 with t|t
  · exact range1950to2190 p lo t hp pass
  · exact range2190to2430 p t hi hp pass

lemma range2430to2910 (p : ℕ) (lo : 2430 ≤ p) (hi : p < 2910) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 2670 with t|t
  · exact range2430to2670 p lo t hp pass
  · exact range2670to2910 p t hi hp pass

lemma range2910to3390 (p : ℕ) (lo : 2910 ≤ p) (hi : p < 3390) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 3150 with t|t
  · exact range2910to3150 p lo t hp pass
  · exact range3150to3390 p t hi hp pass

lemma range30to990 (p : ℕ) (lo : 30 ≤ p) (hi : p < 990) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 510 with t|t
  · exact range30to510 p lo t hp pass
  · exact range510to990 p t hi hp pass

lemma range990to1950 (p : ℕ) (lo : 990 ≤ p) (hi : p < 1950) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 1470 with t|t
  · exact range990to1470 p lo t hp pass
  · exact range1470to1950 p t hi hp pass

lemma range1950to2910 (p : ℕ) (lo : 1950 ≤ p) (hi : p < 2910) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 2430 with t|t
  · exact range1950to2430 p lo t hp pass
  · exact range2430to2910 p t hi hp pass

lemma range2910to3539 (p : ℕ) (lo : 2910 ≤ p) (hi : p < 3539) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 3390 with t|t
  · exact range2910to3390 p lo t hp pass
  · exact range3390to3539 p t hi hp pass

lemma range30to1950 (p : ℕ) (lo : 30 ≤ p) (hi : p < 1950) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 990 with t|t
  · exact range30to990 p lo t hp pass
  · exact range990to1950 p t hi hp pass

lemma range1950to3539 (p : ℕ) (lo : 1950 ≤ p) (hi : p < 3539) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 2910 with t|t
  · exact range1950to2910 p lo t hp pass
  · exact range2910to3539 p t hi hp pass

lemma range30to3539 (p : ℕ) (lo : 30 ≤ p) (hi : p < 3539) (hp : p.Prime)
    (pass : (((2^p+1)/3:ℕ):ℤ) ∣ (T ℤ (((2^(p-2)+1)/3:ℕ):ℤ)).eval 3) : Nat.Prime ((2^p+1)/3) := by
  rcases Nat.lt_or_ge p 1950 with t|t
  · exact range30to1950 p lo t hp pass
  · exact range1950to3539 p t hi hp pass

theorem main : H1 → H2 → OMA.R_mo_498971_R3.H2 := by
  intro split inert p hp po h29
  constructor
  · intro prime
    have ar := arith p hp po
    exact prime_passes _ _ prime ar.1 ar.2
  intro pass
  by_cases small : p < 3539
  · exact range30to3539 p (by omega) small hp pass
  by_contra comp
  obtain ⟨D,lt,dv,sz,branches,test,forced⟩ := wagstaff_descent p hp h29 po comp pass
  rcases branches with ⟨h,d⟩|⟨h,d⟩
  · exact split p hp po (by omega) h D lt dv d sz forced test
  · exact inert p hp po (by omega) h D lt dv d sz forced test

end OMA.R_mo_498971_R3_H2_R1
