import OMAStatements.S_mo_418927

/-!
# When Euler's totient divides the sum of divisors

MathOverflow 418927 asks if infinitely many n satisfy φ(n) ∣ σ(n).
The Mersenne construction is recorded in OEIS A020492. Broughan and Zhou,
"On the Ratio of the Sum of Divisors and Euler's Totient Function II"
(Journal of Integer Sequences 17 (2014), Article 14.9.2), classify the
two-prime case and many three-prime cases. Their Lemma 13 identifies the
even two-prime solutions of quotient four. The present formalization
gives a direct interval proof of the large-prime classification.

There are infinitely many solutions with at most two distinct prime factors
if and only if there are infinitely many Mersenne primes. A solution with
at most two distinct prime factors and largest prime q ≥ 11 has the form
2^(a+1) q with q = 2^(a+3)-1. Ratio bounds force the smaller prime to be
two and the quotient to be four. They then confine q to the interval
[2T-1,2T) where T=2^(a+2). Strict monotonicity forces the exponent of q
to be one. The converse follows from the prime-power divisor sums.

For an arbitrary fixed finite set of allowed primes, only finitely many
solutions exist. On each exact support the prime-power ratios are positive,
strictly increasing and bounded. Each integer level set of their product
is an antichain of exponent vectors, hence finite by Dickson's lemma.
Consequently unrestricted infinitude also amounts to the existence of
solutions with arbitrarily large prime divisors. Its truth remains open.

Sources: https://mathoverflow.net/q/418927 , https://oeis.org/A020492 ,
https://cs.uwaterloo.ca/journals/JIS/VOL17/Broughan/bro32.html .
Catalog statement by @AlfredMelson.
-/

namespace TotientQuotients
open ArithmeticFunction Finset
open scoped ArithmeticFunction

/-- Ratio contributed by one prime power. Here the exponent is a+1. -/
theorem prime_ratio {p : ℕ} (prime : p.Prime) (a : ℕ) :
    ((∑ d ∈ (p^(a+1)).divisors, d : ℕ) : ℚ) / ((p^(a+1)).totient : ℚ) =
    ((p : ℚ)^2 - 1/(p : ℚ)^a) / ((p : ℚ)-1)^2 := by
  rw [← sigma_one_apply,sigma_one_apply_prime_pow prime,Nat.totient_prime_pow_succ prime]
  have diff : (p : ℚ)-1 ≠ 0 := by
    have h : (2 : ℚ) ≤ p := by exact_mod_cast prime.two_le
    linarith
  have nz : (p : ℚ) ≠ 0 := by exact_mod_cast prime.ne_zero
  push_cast [Nat.cast_sub prime.one_le]
  have geom := geom_sum_mul (p : ℚ) (a+1+1)
  field_simp
  rw [pow_succ,pow_succ] at geom
  linear_combination geom

/-- Multiplicativity gives an integer quotient precisely when the rational
product equals a natural number. -/
theorem product_ratio {p q : ℕ} (pp : p.Prime) (pq : q.Prime) (ne : p ≠ q) (a b : ℕ)
    (div : (p^(a+1)*q^(b+1)).totient ∣ ∑ d ∈ (p^(a+1)*q^(b+1)).divisors, d) :
    ∃ k : ℕ, (((p : ℚ)^2-1/(p : ℚ)^a)/((p : ℚ)-1)^2) *
      (((q : ℚ)^2-1/(q : ℚ)^b)/((q : ℚ)-1)^2) = k := by
  obtain ⟨k,eq⟩ := div
  have cop := ((Nat.coprime_primes pp pq).mpr ne).pow_left (a+1) |>.pow_right (b+1)
  rw [← sigma_one_apply,isMultiplicative_sigma.map_mul_of_coprime cop,Nat.totient_mul cop] at eq
  refine ⟨k,?_⟩
  rw [← prime_ratio pp,← prime_ratio pq,← sigma_one_apply,← sigma_one_apply,div_mul_div_comm]
  have lp : 0 < (p^(a+1)).totient := Nat.totient_pos.mpr (pow_pos pp.pos _)
  have lq : 0 < (q^(b+1)).totient := Nat.totient_pos.mpr (pow_pos pq.pos _)
  apply (div_eq_iff (by positivity)).mpr
  exact_mod_cast (by simpa [mul_comm,mul_assoc,mul_left_comm] using eq :
    (ArithmeticFunction.sigma 1 (p^(a+1))) * (ArithmeticFunction.sigma 1 (q^(b+1))) =
      k*((p^(a+1)).totient*(q^(b+1)).totient))

/-- The prime-power ratio lies between two simple bounds uniformly in the exponent. -/
theorem ratio_bounds (p : ℚ) (one : 1<p) (a : ℕ) :
    (p+1)/(p-1) ≤ (p^2-1/p^a)/(p-1)^2 ∧
    (p^2-1/p^a)/(p-1)^2 < (p/(p-1))^2 := by
  have diff : 0 < p-1 := by linarith
  have low := one_le_pow₀ one.le (n:=a)
  have gt : 0 < 1/p^a := by positivity
  have hi : 1/p^a ≤ 1 := (div_le_one (by positivity)).2 low
  constructor
  · apply (le_div_iff₀ (sq_pos_of_pos diff)).2
    have eq : (p+1)/(p-1)*(p-1)^2 = p^2-1 := by field_simp; ring
    linarith
  · rw [div_pow]
    exact (div_lt_div_iff_of_pos_right (sq_pos_of_pos diff)).2 (by linarith)

end TotientQuotients

namespace TotientQuotients

theorem ratio_strict (p : ℚ) (hp : 1 < p) : StrictMono (fun a : ℕ =>
    (p^2-1/p^a)/(p-1)^2) := by
  intro a b lt
  apply (div_lt_div_iff_of_pos_right (sq_pos_of_pos (sub_pos.mpr hp))).2
  have powlt := (one_div_lt_one_div (by positivity) (by positivity)).2 (pow_lt_pow_right₀ hp lt)
  linarith

private theorem cap {x y : ℚ} (lo : 1 < y) (le : y ≤ x) :
    (x/(x-1))^2 ≤ (y/(y-1))^2 := by
  have pos : 0 < x-1 := by linarith
  have by0 : 0 < y-1 := by linarith
  have rat : x/(x-1) ≤ y/(y-1) := (div_le_div_iff₀ pos by0).2 (by nlinarith)
  exact pow_le_pow_left₀ (div_nonneg (by linarith) pos.le) rat 2

/-- Above the small-prime range, the ratio can only be four and the
smaller prime must be two. -/
theorem large_quotient {p q : ℕ} (pp : p.Prime) (pq : q.Prime) (big : 11 ≤ q)
    (a b k : ℕ) (eq : (((p : ℚ)^2-1/(p : ℚ)^a)/((p : ℚ)-1)^2) *
      (((q : ℚ)^2-1/(q : ℚ)^b)/((q : ℚ)-1)^2) = k) : p = 2 ∧ k = 4 := by
  let P := ((p : ℚ)^2-1/(p : ℚ)^a)/((p : ℚ)-1)^2
  let Q := ((q : ℚ)^2-1/(q : ℚ)^b)/((q : ℚ)-1)^2
  change P*Q=k at eq
  have p1 : (1 : ℚ) < p := by exact_mod_cast pp.one_lt
  have q1 : (1 : ℚ) < q := by exact_mod_cast pq.one_lt
  obtain ⟨pl,pu⟩ := ratio_bounds (p : ℚ) p1 a
  obtain ⟨ql,qu⟩ := ratio_bounds (q : ℚ) q1 b
  change _ ≤ P at pl; change P < _ at pu
  change _ ≤ Q at ql; change Q < _ at qu
  have above (x : ℚ) (hx : 1<x) : 1 < (x+1)/(x-1) :=
    (lt_div_iff₀ (by linarith)).2 (by linarith)
  have Q1 := (above q q1).trans_le ql
  have P1 := (above p p1).trans_le pl
  have Qpos : 0 < Q := by linarith
  have capQ := qu.trans_le (cap (y:=11) (by norm_num) (by exact_mod_cast big))
  norm_num at capQ
  by_cases p2 : p=2
  · subst p
    norm_num at pl pu
    have l : (3 : ℚ) < k := by nlinarith [mul_pos (by linarith : 0<P) (sub_pos.mpr Q1)]
    have u : (k : ℚ) < 5 := by nlinarith [mul_pos (by linarith : 0<4-P) Qpos]
    have ll : 3<k := by exact_mod_cast l
    have uu : k<5 := by exact_mod_cast u
    exact ⟨rfl,by omega⟩
  by_cases p3 : p=3
  · subst p
    norm_num at pl pu
    have l : (2 : ℚ) < k := by nlinarith [mul_pos (by linarith : 0<P) (sub_pos.mpr Q1)]
    have u : (k : ℚ) < 3 := by nlinarith [mul_pos (by linarith : 0<9/4-P) Qpos]
    have ll : 2<k := by exact_mod_cast l
    have uu : k<3 := by exact_mod_cast u
    omega
  have p5 : 5 ≤ p := by
    have p4 : p ≠ 4 := by intro h; subst p; norm_num at pp
    have := pp.two_le
    omega
  have capP := pu.trans_le (cap (y:=5) (by norm_num) (by exact_mod_cast p5))
  norm_num at capP
  have l : (1 : ℚ) < k := by nlinarith [mul_pos (by linarith : 0<P) (sub_pos.mpr Q1)]
  have u : (k : ℚ) < 2 := by nlinarith [mul_pos (by linarith : 0<25/16-P) Qpos]
  have ll : 1<k := by exact_mod_cast l
  have uu : k<2 := by exact_mod_cast u
  omega

/-- When the smaller prime is 2 and the ratio is 4, the larger prime
lies between two consecutive integers. Strict monotonicity then forces
its exponent to be one. -/
theorem mersenne_forced {q : ℕ} (prime : q.Prime) (a b : ℕ)
    (eq : ((4-1/(2:ℚ)^a) * (((q:ℚ)^2-1/(q:ℚ)^b)/((q:ℚ)-1)^2)) = 4) :
    q+1=2^(a+3) ∧ b=0 := by
  let T : ℕ := 2^(a+2)
  have tform : (T : ℚ) = 4*(2:ℚ)^a := by dsimp [T]; push_cast; ring
  have tp : 1 < (T : ℚ) := by rw [tform]; have := one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2) (n:=a); linarith
  have q1 : (1:ℚ)<q := by exact_mod_cast prime.one_lt
  have den : 0 < (q:ℚ)-1 := by linarith
  have t0 : (T:ℚ)≠0 := by linarith
  have pform : 4-1/(2:ℚ)^a = 4*((T:ℚ)-1)/T := by rw [tform]; field_simp
  rw [pform] at eq
  let R := (((q:ℚ)^2-1/(q:ℚ)^b)/((q:ℚ)-1)^2)
  change 4*((T:ℚ)-1)/T * R = 4 at eq
  have ident : ((T:ℚ)-1)*R = T := by field_simp at eq; linarith
  obtain ⟨lo,hi⟩ := ratio_bounds (q:ℚ) q1 b
  have fac : 0 < (T:ℚ)-1 := by linarith
  change _ ≤ R at lo; change R < _ at hi
  have lower := mul_le_mul_of_nonneg_left lo fac.le
  have upper := mul_lt_mul_of_pos_left hi fac
  rw [ident,← mul_div_assoc] at lower
  rw [ident,div_pow,← mul_div_assoc] at upper
  have lower' := (div_le_iff₀ den).mp lower
  have upper' := (lt_div_iff₀ (sq_pos_of_pos den)).mp upper
  have l : (2:ℚ)*T-1 ≤ q := by nlinarith
  have h : (q:ℚ) < 2*T := by
    by_contra! bad
    nlinarith [mul_nonneg (sub_nonneg.mpr bad) (show (0:ℚ) ≤ q by positivity)]
  have hn : q < 2*T := by exact_mod_cast h
  have ln : 2*T ≤ q+1 := by exact_mod_cast (show (2:ℚ)*T ≤ q+1 by linarith)
  have z : q+1=2*T := by omega
  have rat0 : ((T:ℚ)-1)*(((q:ℚ)^2-1/(q:ℚ)^0)/((q:ℚ)-1)^2) = T := by
    have realz : (q:ℚ)+1 = 2*T := by exact_mod_cast z
    norm_num
    field_simp
    linear_combination (1-(q:ℚ)) * realz
  have beq : b=0 := (ratio_strict (q:ℚ) q1).injective (by
    apply mul_left_cancel₀ fac.ne'
    exact ident.trans rat0.symm)
  refine ⟨?_,beq⟩
  rw [z]
  dsimp [T]
  ring

end TotientQuotients

namespace TotientQuotients
open ArithmeticFunction Finset
open scoped ArithmeticFunction

/-- A finite product of uniformly bounded, positive, strictly increasing
functions can take integer values on only finitely many exponent vectors. -/
theorem finite_integer_products {ι : Type*} [Fintype ι] (f : ι → ℕ → ℚ)
    (pos : ∀ i a, 0 < f i a) (strict : ∀ i, StrictMono (f i))
    (cap : ∀ i a, f i a ≤ 4) :
    {v : ι → ℕ | ∃ k : ℕ, (∏ i, f i (v i)) = k}.Finite := by
  classical
  let R (v : ι → ℕ) := ∏ i, f i (v i)
  have inc : StrictMono R := by
    intro v w lt
    obtain ⟨i,hi⟩ : ∃ i, v i < w i := by
      by_contra! no
      exact lt.not_ge (fun i => no i)
    exact Finset.prod_lt_prod (fun i _ => pos i _) (fun i _ => (strict i).monotone (lt.le i))
      ⟨i,mem_univ _,strict i hi⟩
  have fibre (k : ℕ) : {v : ι → ℕ | R v = k}.Finite := by
    apply IsAntichain.finite_of_wellQuasiOrdered (r:=(· ≤ ·)) _ wellQuasiOrdered_le
    intro x hx y hy ne le
    exact (inc (lt_of_le_of_ne le ne)).ne (hx.trans hy.symm)
  have upper (v : ι → ℕ) : R v ≤ (4 : ℚ) ^ Fintype.card ι := by
    simpa [R] using Finset.prod_le_prod (s:=univ) (fun i _ => (pos i (v i)).le) (fun i _ => cap i (v i))
  let M := 4 ^ Fintype.card ι
  have union : (⋃ k : Fin (M+1), {v : ι → ℕ | R v = (k.val : ℚ)}).Finite :=
    Set.finite_iUnion (fun k => fibre k.val)
  apply union.subset
  rintro v ⟨k,eq⟩
  have le : k ≤ M := by
    have h := upper v
    change R v=k at eq
    rw [eq] at h
    exact_mod_cast h
  exact Set.mem_iUnion.mpr ⟨⟨k,by omega⟩,eq⟩

/-- For each prescribed finite set of primes, there are only finitely many
solutions having exactly that prime support. -/
theorem fixed_support (S : Finset ℕ) :
    {n : ℕ | 0<n ∧ n.primeFactors=S ∧ n.totient ∣ ∑ d ∈ n.divisors, d}.Finite := by
  classical
  by_cases primes : ∀ p ∈ S, p.Prime
  swap
  · apply Set.finite_empty.subset
    rintro n ⟨_,hs,_⟩
    exact (primes (fun p hp => Nat.prime_of_mem_primeFactors (hs ▸ hp))).elim
  let f (p : S) (a : ℕ) := ((p.val : ℚ)^2-1/(p.val : ℚ)^a)/((p.val : ℚ)-1)^2
  have p1 (p : S) : (1:ℚ) < p.val := by exact_mod_cast (primes p p.prop).one_lt
  have pos (p : S) (a) : 0 < f p a := by
    have h := (ratio_bounds (p:ℕ) (p1 p) a).1
    apply lt_of_lt_of_le _ h
    exact div_pos (by have := p1 p; linarith) (by have := p1 p; linarith)
  have cap (p : S) (a) : f p a ≤ 4 := by
    have h := (ratio_bounds (p:ℕ) (p1 p) a).2
    have p2 : (2:ℚ) ≤ p.val := by exact_mod_cast (primes p p.prop).two_le
    have le : (p.val : ℚ)/((p.val : ℚ)-1) ≤ 2 := (div_le_iff₀ (by linarith)).2 (by linarith)
    have nonneg : 0 ≤ (p.val : ℚ)/((p.val : ℚ)-1) := div_nonneg (by positivity) (by linarith)
    exact h.le.trans (by nlinarith [pow_le_pow_left₀ nonneg le 2])
  have finite := finite_integer_products f pos (fun p => ratio_strict _ (p1 p)) cap
  let build (a : S → ℕ) := ∏ p : S, p.val^(a p+1)
  apply (finite.image build).subset
  rintro n ⟨npos,hs,div⟩
  let e (p : S) := n.factorization p.val - 1
  have exp (p : S) : e p+1=n.factorization p.val := by
    have hm : p.val ∈ n.factorization.support := by rw [Nat.support_factorization,hs]; exact p.prop
    have nz := Finsupp.mem_support_iff.mp hm
    dsimp [e]
    omega
  refine ⟨e,?_,?_⟩
  · obtain ⟨k,eq⟩ := div
    use k
    have id (p : S) : f p (e p) =
        (ArithmeticFunction.sigma 1 (p.val^n.factorization p.val) : ℚ) /
        ((p.val^n.factorization p.val).totient : ℚ) := by
      dsimp [f]
      rw [← prime_ratio (primes p p.prop),exp,sigma_one_apply]
    simp_rw [id]
    rw [Finset.prod_div_distrib,
      Finset.prod_coe_sort S (fun p : ℕ => (ArithmeticFunction.sigma 1 (p^n.factorization p) : ℚ)),
      Finset.prod_coe_sort S (fun p : ℕ => ((p^n.factorization p).totient : ℚ)),← hs,
      ← Nat.cast_prod,← Nat.cast_prod]
    have sigma := (isMultiplicative_sigma (k:=1)).multiplicative_factorization _ npos.ne'
    have phi := Nat.multiplicative_factorization Nat.totient (@Nat.totient_mul) Nat.totient_one npos.ne'
    simp only [Finsupp.prod,Nat.support_factorization] at sigma phi
    rw [← sigma,← phi,sigma_one_apply]
    apply (div_eq_iff (by exact_mod_cast (Nat.totient_pos.mpr npos).ne')).mpr
    exact_mod_cast (eq.trans (Nat.mul_comm ..))
  · dsimp [build]
    simp_rw [exp]
    rw [Finset.prod_attach S (fun p : ℕ => p^n.factorization p),← hs]
    exact (Nat.prod_primeFactors_pow_factorization npos.ne').symm

/-- Bounding the set of allowed prime divisors gives a finite union of the
preceding exact-support sets. -/
theorem restricted_support (S : Finset ℕ) :
    {n : ℕ | 0<n ∧ n.primeFactors ⊆ S ∧ n.totient ∣ ∑ d ∈ n.divisors, d}.Finite := by
  have many := Set.finite_iUnion (fun T : S.powerset =>
    fixed_support T.val)
  apply many.subset
  rintro n ⟨pos,sub,div⟩
  exact Set.mem_iUnion.mpr ⟨⟨n.primeFactors,Finset.mem_powerset.mpr sub⟩,pos,rfl,div⟩

end TotientQuotients

namespace TotientQuotients
open Finset ArithmeticFunction
open scoped ArithmeticFunction

/-- The familiar Mersenne construction gives the integer quotient four. -/
theorem mersenne_solution {a q : ℕ} (pr : q.Prime) (form : q+1=2^(a+3)) :
    ∑ d ∈ (2^(a+1)*q).divisors, d = (2^(a+1)*q).totient*4 := by
  have P : 0 < 2^a := by positivity
  have qF : q+1=8*2^a := by rw [form,pow_add]; ring
  have qbig : 2<q := by omega
  have cop : (2^(a+1)).Coprime q := ((Nat.coprime_primes Nat.prime_two pr).mpr (by omega)).pow_left _
  rw [← sigma_one_apply,isMultiplicative_sigma.map_mul_of_coprime cop,
      sigma_one_apply_prime_pow Nat.prime_two,Nat.totient_mul cop,
      Nat.totient_prime_pow_succ Nat.prime_two,Nat.totient_prime pr]
  have sq : sigma 1 q = q+1 := by
    have H := sigma_one_apply_prime_pow (i:=1) pr
    simpa [Finset.sum_range_succ,add_comm] using H
  have geom : (∑ i ∈ range (a+1+1), 2^i) + 1 = 4*2^a := by
    have h := geom_sum_mul_add (1:ℕ) (a+1+1)
    simp only [one_add_one_eq_two,mul_one,pow_succ] at h
    omega
  have qe : q-1+2 = 8*2^a := by omega
  rw [sq]
  norm_num
  nlinarith [congrArg (fun x : ℕ => x*(q+1)) geom,congrArg (fun x : ℕ => x* (2^a)) qe]

theorem one_prime_large {q : ℕ} (prime : q.Prime) (big : 11 ≤ q) (a : ℕ) :
    ¬ (q^(a+1)).totient ∣ ∑ d ∈ (q^(a+1)).divisors, d := by
  rintro ⟨k,h⟩
  have pos := Nat.totient_pos.mpr (pow_pos prime.pos (a+1))
  have eq := prime_ratio prime a
  rw [h,Nat.cast_mul,mul_div_cancel_left₀ _ (by exact_mod_cast pos.ne')] at eq
  have q11 : (11:ℚ) ≤ q := by exact_mod_cast big
  have q1 : (1:ℚ)<q := by linarith
  obtain ⟨lo,hi⟩ := ratio_bounds (q:ℚ) q1 a
  rw [← eq] at lo hi
  have low := (show (1:ℚ) < (q+1)/(q-1) from (lt_div_iff₀ (by linarith)).2 (by linarith)).trans_le lo
  have small : (q:ℚ)/((q:ℚ)-1) ≤ 11/10 := (div_le_iff₀ (by linarith)).2 (by linarith)
  have cap := pow_le_pow_left₀ (div_nonneg (by positivity) (by linarith : 0≤(q:ℚ)-1)) small 2
  have up : (k:ℚ)<2 := by linarith
  have L : 1<k := by exact_mod_cast low
  have U : k<2 := by exact_mod_cast up
  omega

/-- Every admissible integer with a large prime factor and at most two
distinct prime factors comes from a Mersenne prime. -/
theorem classify_large {n : ℕ} (pos : 0<n) (few : n.primeFactors.card ≤ 2)
    (big : ¬ n.primeFactors ⊆ range 11) (div : n.totient ∣ ∑ d ∈ n.divisors, d) :
    ∃ a : ℕ, (2^(a+3)-1).Prime ∧ n=2^(a+1)*(2^(a+3)-1) := by
  classical
  obtain ⟨q,hq,out⟩ := Finset.not_subset.mp big
  have high : 11 ≤ q := by simpa using out
  have prime := Nat.prime_of_mem_primeFactors hq
  have reconstruct := Nat.prod_primeFactors_pow_factorization pos.ne'
  have exponent (p : ℕ) (hp : p ∈ n.primeFactors) : ∃ a : ℕ, n.factorization p = a+1 :=
    Nat.exists_eq_succ_of_ne_zero ((Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd pos.ne' (Nat.dvd_of_mem_primeFactors hp)).ne'
  obtain ⟨b,eb⟩ := exponent q hq
  by_cases two : n.primeFactors.card=2
  swap
  · have nonzero : 0 < n.primeFactors.card := Finset.card_pos.mpr ⟨q,hq⟩
    have isone : n.primeFactors.card=1 := by omega
    obtain ⟨r,hr⟩ := Finset.card_eq_one.mp isone
    have qe : q=r := by simpa [hr] using hq
    subst r
    rw [hr,Finset.prod_singleton,eb] at reconstruct
    exact (one_prime_large prime high b (reconstruct ▸ div)).elim
  obtain ⟨r,s,neq,hs⟩ := Finset.card_eq_two.mp two
  have qs : q=r ∨ q=s := by simpa [hs] using hq
  obtain ⟨p,ne,support⟩ : ∃ p : ℕ, p≠q ∧ n.primeFactors={p,q} := by
    rcases qs with rfl|rfl
    · exact ⟨s,neq.symm,by simpa [Finset.pair_comm] using hs⟩
    · exact ⟨r,neq,hs⟩
  have hp : p ∈ n.primeFactors := by simp [support]
  have primeP := Nat.prime_of_mem_primeFactors hp
  obtain ⟨a,ea⟩ := exponent p hp
  rw [support,prod_insert (by simpa using ne),prod_singleton,ea,eb] at reconstruct
  obtain ⟨k,ratio⟩ := product_ratio primeP prime ne a b (reconstruct ▸ div)
  obtain ⟨p2,k4⟩ := large_quotient primeP prime high a b k ratio
  subst p; subst k
  norm_num at ratio
  obtain ⟨m,b0⟩ := mersenne_forced prime a b (by simpa [one_div] using ratio)
  have qeq : q=2^(a+3)-1 := by omega
  exact ⟨a,qeq ▸ prime,by simpa [b0,← qeq] using reconstruct⟩

end TotientQuotients

namespace TotientQuotients
open Finset

theorem mersenne_support (a : ℕ) (prime : (2^(a+3)-1).Prime) :
    (2^(a+1)*(2^(a+3)-1)).primeFactors.card ≤ 2 := by
  rw [Nat.primeFactors_mul (by positivity) prime.ne_zero,
    Nat.primeFactors_prime_pow (by omega) Nat.prime_two,prime.primeFactors]
  exact (Finset.card_union_le ..).trans (by simp)

/-- There are infinitely many admissible integers with at most two prime
factors precisely if there are infinitely many Mersenne primes. Omitting
the first Mersenne prime does not change this infinitude assertion. -/
theorem two_prime_equivalence :
    {n : ℕ | 0<n ∧ n.primeFactors.card ≤ 2 ∧ n.totient ∣ ∑ d ∈ n.divisors, d}.Infinite ↔
    {a : ℕ | (2^(a+3)-1).Prime}.Infinite := by
  classical
  constructor
  · intro inf finite
    let build (a : ℕ) := 2^(a+1)*(2^(a+3)-1)
    have bounded := restricted_support (range 11)
    apply inf
    apply (bounded.union (finite.image build)).subset
    rintro n ⟨pos,few,div⟩
    by_cases small : n.primeFactors ⊆ range 11
    · exact Or.inl ⟨pos,small,div⟩
    · obtain ⟨a,pr,eq⟩ := classify_large pos few small div
      exact Or.inr ⟨a,pr,eq.symm⟩
  · intro inf
    apply Set.infinite_of_forall_exists_gt
    intro B
    obtain ⟨a,pr,big⟩ := inf.exists_gt B
    change (2^(a+3)-1).Prime at pr
    have pos : 0<2^(a+3) := by positivity
    have eq := mersenne_solution pr (show 2^(a+3)-1+1=2^(a+3) by omega)
    have lo : a+1 ≤ 2^(a+1) := Nat.le_of_lt Nat.lt_two_pow_self
    have mul : 2^(a+1) ≤ 2^(a+1)*(2^(a+3)-1) :=
      Nat.le_mul_of_pos_right _ pr.pos
    exact ⟨_,⟨Nat.mul_pos (by positivity) pr.pos,mersenne_support a pr,⟨4,eq⟩⟩,by omega⟩

/-- Infinitude of the complete solution set requires arbitrarily large
prime factors, with no fixed bound on the number of allowed primes. -/
theorem unbounded_prime_iff :
    {n : ℕ | 0<n ∧ n.totient ∣ ∑ d ∈ n.divisors, d}.Infinite ↔
    ∀ B : ℕ, ∃ n p : ℕ, B < p ∧ p.Prime ∧ p ∣ n ∧ 0<n ∧ n.totient ∣ ∑ d ∈ n.divisors, d := by
  constructor
  · intro inf B
    by_contra! missing
    apply inf
    apply (restricted_support (range (B+1))).subset
    rintro n ⟨pos,div⟩
    refine ⟨pos,?_,div⟩
    intro p hp
    apply mem_range.mpr
    by_contra! large
    exact missing n p (by omega) (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp) pos div
  · intro far
    apply Set.infinite_of_forall_exists_gt
    intro B
    obtain ⟨n,p,big,_,d,pos,div⟩ := far B
    exact ⟨n,⟨pos,div⟩,big.trans_le (Nat.le_of_dvd pos d)⟩

end TotientQuotients

namespace OMA.R_mo_418927_R1
open TotientQuotients

/-- The remaining infinitude alternative after the two-prime classification. -/
def H1 : Prop := {a : ℕ | (2^(a+3)-1).Prime}.Infinite ∨
    {n : ℕ | 0<n ∧ 3 ≤ n.primeFactors.card ∧ n.totient ∣ ∑ d ∈ n.divisors, d}.Infinite

/-- Every Mersenne prime in the construction gives the specified quotient. -/
def H2 : Prop := ∀ a q : ℕ, q.Prime → q+1=2^(a+3) →
    ∑ d ∈ (2^(a+1)*q).divisors, d = (2^(a+1)*q).totient*4

theorem construction : H2 := fun _ _ => mersenne_solution

theorem necessary (h : type_of% @OMA.S_mo_418927.main) : H1 ∧ H2 := by
  refine ⟨?_,construction⟩
  by_cases big : {n : ℕ | 0<n ∧ 3 ≤ n.primeFactors.card ∧ n.totient ∣ ∑ d ∈ n.divisors, d}.Infinite
  · exact Or.inr big
  · apply Or.inl
    apply two_prime_equivalence.mp
    by_contra! small
    apply h
    have largeFinite := Set.not_infinite.mp big
    apply (small.union largeFinite).subset
    rintro n ⟨pos,div⟩
    rcases le_or_gt n.primeFactors.card 2 with lo|hi
    · exact Or.inl ⟨pos,lo,div⟩
    · exact Or.inr ⟨pos,hi,div⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_418927.main := by
  intro either build
  rcases either with mersenne|large
  · apply Set.infinite_of_forall_exists_gt
    intro B
    obtain ⟨a,pr,above⟩ := mersenne.exists_gt B
    change (2^(a+3)-1).Prime at pr
    have pos : 0<2^(a+3) := by positivity
    have eq := build a _ pr (by omega)
    have lo : a+1 < 2^(a+1) := Nat.lt_two_pow_self
    have mul := Nat.le_mul_of_pos_right (2^(a+1)) pr.pos
    exact ⟨_,⟨Nat.mul_pos (by positivity) pr.pos,⟨4,eq⟩⟩,by omega⟩
  · exact large.mono (fun n hn => ⟨hn.1,hn.2.2⟩)

end OMA.R_mo_418927_R1
