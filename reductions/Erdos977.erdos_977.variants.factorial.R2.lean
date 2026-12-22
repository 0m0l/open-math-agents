import FormalConjectures.ErdosProblems.«977»
import Mathlib

/-! A high prime-power obstruction for the largest prime factor of n!+1.

If all prime factors of n!+1 are at most A*n then, for every fixed B and all
large n, at least one of them occurs to exponent exceeding B. The proof uses
unique factorization, the elementary primorial bound, and factorial growth.
Wilson reflection separates that prime into p=n+1 and the complementary
p=n+1+d with d>0 and p≤d!+1. The two hypotheses are bounds for these two
multiplicity families on smooth values. Together they are equivalent to the
requested limit. The proof also supplies the inverse-factorial and logarithmic
additive gaps via Liouville and the Wilson argument of Erdős–Stewart (1976),
https://doi.org/10.1112/jlms/s2-13.3.513 . -/
namespace OMA.R_Erdos977_erdos_977_variants_factorial_R2
open Filter Finset Nat

/-- Bounded multiplicity of the exceptional Wilson prime on the A-smooth factorial values. -/
def H1 : Prop := ∀ A : ℕ, ∃ B : ℕ, ∀ᶠ n : ℕ in atTop,
  (∀ q : ℕ, q.Prime → q∣n.factorial+1 → q≤A*n) →
  (n+1).Prime → ¬(n+1)^(B+1)∣n.factorial+1

/-- Bounded multiplicity of the remaining primes in the window allowed by Wilson reflection. -/
def H2 : Prop := ∀ A : ℕ, ∃ B : ℕ, ∀ᶠ n : ℕ in atTop,
  (∀ q : ℕ, q.Prime → q∣n.factorial+1 → q≤A*n) →
  ∀ p d : ℕ, p.Prime → 0<d → p=n+1+d → p≤A*n → p≤d.factorial+1 →
    ¬p^(B+1)∣n.factorial+1

theorem prime_above {n p : ℕ} (hp : p.Prime) (dv : p∣n.factorial+1) : n<p := by
  by_contra! small
  have fd := Nat.dvd_factorial hp.pos small
  have one := (Nat.dvd_add_right fd).mp dv
  exact hp.not_dvd_one one

private theorem fac_step {n : ℕ} (h : 0<n) : n.factorial=n*(n-1).factorial := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  simp [Nat.factorial_succ]

private theorem square_dvd_factorial {n : ℕ} (size : 6≤n) (even : Even n) : n*n ∣ n.factorial := by
  obtain ⟨m,hm⟩ := even
  have mlarge : 3 ≤ m := by omega
  have two : 2 ∣ (m-1).factorial := Nat.dvd_factorial (by decide) (by omega)
  obtain ⟨v,hv⟩ := two
  have ndiv : n∣m.factorial := by
    refine ⟨v,?_⟩
    rw [fac_step (by omega : 0 < m),hv,hm]
    ring
  have pred := ndiv.trans (Nat.factorial_dvd_factorial (by omega : m ≤ n-1))
  rw [fac_step (by omega : 0<n)]
  exact Nat.mul_dvd_mul_left n pred

private theorem linear_power (n k : ℕ) : (n+1)^k ≡ 1+n*k [MOD n*n] := by
  induction k with
  | zero => simp only [pow_zero,Nat.mul_zero,Nat.add_zero]; rfl
  | succ k ih =>
    calc (n+1)^(k+1) ≡ (1+n*k)*(n+1) [MOD n*n] := by rw [pow_succ]; exact ih.mul_right _
         _ = 1+n*(k+1)+n*n*k := by ring
         _ ≡ 1+n*(k+1) [MOD n*n] := by
           simpa only [Nat.add_zero] using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (n*n) k)).add_left (1+n*(k+1))

private theorem power_bound {n : ℕ} (size : 6≤n) : n.factorial+1<(n+1)^n := by
  have low := Nat.factorial_le (by omega : 2≤n-1)
  change 2≤(n-1).factorial at low
  have hs : (n-1).factorial≤(n+1)^(n-1) :=
    (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _)
  have nn : n-1+1=n := by omega
  calc n.factorial+1 = n*(n-1).factorial+1 := by rw [fac_step (by omega : 0<n)]
       _ < (n+1)*(n-1).factorial := by rw [Nat.add_mul]; omega
       _ ≤ (n+1)*(n+1)^(n-1) := Nat.mul_le_mul_left _ hs
       _ = (n+1)^n := by
         rw [←pow_succ']
         exact congrArg (fun e : ℕ => (n+1)^e) nn

/-- The exceptional prime n+1 cannot be the sole prime factor when n≥6. -/
theorem larger_prime_factor (n : ℕ) (hn : 6≤n) : n+1<Nat.maxPrimeFac (n.factorial+1) := by
  let c := n.factorial+1
  have cp : 1<c := by dsimp only [c]; have := Nat.factorial_pos n; omega
  let p := Nat.maxPrimeFac c
  have hp : p.Prime := Nat.prime_maxPrimeFac_of_one_lt _ cp
  have np := prime_above (n:=n) hp (Nat.maxPrimeFac_dvd (n:=c))
  by_contra! bound
  change p≤n+1 at bound
  have pe : p=n+1 := by omega
  have pr : (n+1).Prime := pe ▸ hp
  have odd := pr.odd_of_ne_two (by omega)
  have ev : Even n := by
    rw [Nat.even_iff]
    have oo := Nat.odd_iff.mp odd
    omega
  have all {q : ℕ} (hq : q.Prime) (qd : q∣c) : q=n+1 := by
    have ub : q≤p := Nat.le_maxPrimeFac (by omega : c≠0) hq qd
    have lb := prime_above (n:=n) hq qd
    omega
  let k := c.primeFactorsList.length
  have power : c=(n+1)^k := Nat.eq_prime_pow_of_unique_prime_dvd (by omega) all
  have kp : 0<k := by
    by_contra! zero
    rw [show k=0 by omega,pow_zero] at power
    omega
  have klt : k<n := by
    by_contra! high
    have le : (n+1)^n≤(n+1)^k := Nat.pow_le_pow_right (by omega) high
    have bound := power_bound hn
    change c<(n+1)^n at bound
    omega
  have eq0 : n.factorial ≡ 0 [MOD n*n] := Nat.modEq_zero_iff_dvd.mpr (square_dvd_factorial hn ev)
  have oneC : c ≡ 1 [MOD n*n] := by simpa only [c,zero_add] using eq0.add_right 1
  rw [power] at oneC
  have cg := oneC.symm.trans (linear_power n k)
  have muldvd : n*n ∣ n*k := by
    simpa using (Nat.modEq_iff_dvd' (show 1≤1+n*k by omega)).mp cg
  have dk := Nat.dvd_of_mul_dvd_mul_left (by omega : 0<n) muldvd
  exact (Nat.not_le_of_gt klt) (Nat.le_of_dvd kp dk)

private theorem complement {p : ℕ} (hp : p.Prime) (n d : ℕ) (eq : p=n+1+d) :
    (n.factorial : ZMod p)*((-1:ZMod p)^d*(d.factorial : ZMod p)) = -1 := by
  let : Fact p.Prime := ⟨hp⟩
  induction d generalizing n with
  | zero =>
    have e : p-1=n := by omega
    simpa only [pow_zero,Nat.factorial_zero,Nat.cast_one,one_mul,mul_one,e] using ZMod.wilsons_lemma p
  | succ d ih =>
    have old := ih (n+1) (by omega)
    have step : ((n+1 : ℕ) : ZMod p) = -((d+1 : ℕ) : ZMod p) := by
      apply eq_neg_of_add_eq_zero_left
      rw [←Nat.cast_add,show n+1+(d+1)=p by omega,ZMod.natCast_self]
    rw [Nat.factorial_succ,Nat.cast_mul,step] at old
    rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
    linear_combination old

/-- Every nonexceptional factor p=n+1+d is at most d!+1. -/
theorem reflected_factorial_bound {n p d : ℕ} (hp : p.Prime) (dv : p∣n.factorial+1)
    (eq : p=n+1+d) (hd : 0<d) : p≤d.factorial+1 := by
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  rw [Nat.cast_add,Nat.cast_one] at z
  have sign := eq_neg_of_add_eq_zero_left z
  have rel := complement hp n d eq
  rw [sign] at rel
  rcases Nat.even_or_odd d with he|ho
  · rw [he.neg_one_pow] at rel
    have cp : ((1 : ℕ) : ZMod p)=(d.factorial : ZMod p) := by push_cast; linear_combination rel
    have cg := (ZMod.natCast_eq_natCast_iff 1 d.factorial p).mp cp
    have ev := Nat.even_iff.mp he
    have lo := Nat.factorial_le (by omega : 2≤d)
    change 2≤d.factorial at lo
    have small := Nat.le_of_dvd (by omega : 0<d.factorial-1) ((Nat.modEq_iff_dvd' (by omega)).mp cg)
    omega
  · rw [ho.neg_one_pow] at rel
    have zp : ((d.factorial+1 : ℕ) : ZMod p)=0 := by push_cast; linear_combination rel
    exact Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp zp)

/-- A uniform inverse-factorial lower bound on the maximal prime gap for every n≥6. -/
theorem factorial_gap {n : ℕ} (hn : 6≤n) :
    n≤(Nat.maxPrimeFac (n.factorial+1)-(n+1)).factorial := by
  let p := Nat.maxPrimeFac (n.factorial+1)
  have lp : n+1<p := larger_prime_factor n hn
  have hp : p.Prime := Nat.prime_maxPrimeFac_of_one_lt _ (by have := Nat.factorial_pos n; omega)
  let d := p-(n+1)
  have eq : p=n+1+d := by dsimp only [d]; omega
  have lb := reflected_factorial_bound hp Nat.maxPrimeFac_dvd eq (by dsimp only [d]; omega)
  change n≤d.factorial
  omega

theorem additive_divergence :
    Tendsto (fun n : ℕ => Nat.maxPrimeFac (n.factorial+1)-n) atTop atTop := by
  rw [tendsto_atTop]
  intro K
  filter_upwards [eventually_ge_atTop (max 6 (K.factorial+1))] with n nbig
  have six := (le_max_left 6 (K.factorial+1)).trans nbig
  have high := (le_max_right 6 (K.factorial+1)).trans nbig
  have gap := factorial_gap six
  by_contra! small
  have low : Nat.maxPrimeFac (n.factorial+1)-(n+1)≤K := by omega
  have contra := Nat.factorial_le low
  omega

/-- For log(log n)≥1 the classical proof gives a completely explicit real lower bound. -/
theorem logarithmic_gap {n : ℕ} (hn : 6≤n) (hlog : 1≤Real.log (Real.log n)) :
    n + Real.log n / Real.log (Real.log n) < (Nat.maxPrimeFac (n.factorial+1) : ℝ) := by
  let p := Nat.maxPrimeFac (n.factorial+1)
  let d := p-(n+1)
  have gap : n≤d.factorial := factorial_gap hn
  have big : n+1<p := larger_prime_factor n hn
  have eq : n+1+d=p := by dsimp only [d]; omega
  have pos : 0<d := by dsimp only [d]; omega
  have logN : 0<Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1<n))
  have h : Real.log n ≤ (d : ℝ)*Real.log d := by
    have pw := gap.trans (Nat.factorial_le_pow d)
    have cast : (n : ℝ) ≤ (d : ℝ)^d := by exact_mod_cast pw
    have l := Real.log_le_log (by exact_mod_cast (by omega : 0<n)) cast
    rwa [Real.log_pow] at l
  have ratio : Real.log n / Real.log (Real.log n) ≤ (d:ℝ) := by
    by_cases near : (d : ℝ)≤Real.log n
    · have ld := Real.log_le_log (by exact_mod_cast pos) near
      exact (div_le_iff₀ (by linarith)).mpr (h.trans (mul_le_mul_of_nonneg_left ld (by positivity)))
    · have inf : Real.log n / Real.log (Real.log n) ≤ Real.log n :=
        (div_le_iff₀ (by linarith)).mpr (by nlinarith [mul_nonneg logN.le (sub_nonneg.mpr hlog)])
      exact inf.trans (le_of_lt (lt_of_not_ge near))
  have er : (n : ℝ)+1+(d : ℝ)=(p : ℝ) := by exact_mod_cast eq
  change (n:ℝ)+_<(p:ℝ)
  linarith


/-- For every possible exponent at the exceptional prime, the complementary factor
has a specified least residue modulo n². This also gives a lower bound that grows
with the deficit n−k. -/
theorem exceptional_cofactor {n k q : ℕ} (hn : 6≤n) (he : Even n)
    (positive : 0<k) (fac : n.factorial+1=(n+1)^k*q) :
    k<n ∧ q ≡ 1+n*(n-k) [MOD n*n] ∧ 1+n*(n-k)≤q := by
  have divides : (n+1)^k∣n.factorial+1 := ⟨q,fac⟩
  have ub := Nat.le_of_dvd (by omega : 0<n.factorial+1) divides
  have bound := power_bound hn
  have kl : k<n := by
    by_contra! large
    have bad := Nat.pow_le_pow_right (by omega : 1≤n+1) large
    omega
  let d := n-k
  have kd : k+d=n := by dsimp only [d]; omega
  let c := 1+n*d
  have product : (1+n*k)*c=1+(n*n)*(1+k*d) := by
    calc _ = 1+n*(k+d)+(n*n)*(k*d) := by dsimp only [c]; ring
         _ = _ := by rw [kd]; ring
  have inverse : (n+1)^k*c ≡ 1 [MOD n*n] := by
    have step := (linear_power n k).mul_right c
    rw [product] at step
    have rhs := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (n*n) (1+k*d))).add_left 1
    exact step.trans (by simpa only [Nat.add_zero] using rhs)
  have div := Nat.modEq_zero_iff_dvd.mpr (square_dvd_factorial hn he)
  have whole : (n+1)^k*q ≡ 1 [MOD n*n] := by
    rw [←fac]
    simpa only [Nat.zero_add] using div.add_right 1
  have cg : q ≡ c [MOD n*n] := by
    calc q = q*1 := (Nat.mul_one q).symm
         _ ≡ q*((n+1)^k*c) [MOD n*n] := inverse.symm.mul_left _
         _ = ((n+1)^k*q)*c := by ring
         _ ≡ 1*c [MOD n*n] := whole.mul_right _
         _ = c := Nat.one_mul _
  have prod : n*k+n*d=n*n := by rw [←Nat.mul_add,kd]
  have nk : n≤n*k := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left n positive
  have sm : c<n*n := by dsimp only [c]; omega
  have qr : q%(n*n)=c := (show q%(n*n)=c%(n*n) from cg).trans (Nat.mod_eq_of_lt sm)
  refine ⟨kl,cg,?_⟩
  change c≤q
  rw [←qr]
  exact Nat.mod_le _ _


/-- If all prime factors lie below X and all multiplicities are ≤B, then c≤4^(X B). -/
theorem smooth_power_bound {c X B : ℕ} (hc : c≠0)
    (smooth : ∀ p : ℕ, p.Prime → p∣c → p≤X)
    (limited : ∀ p∈c.primeFactors, c.factorization p≤B) : c≤4^(X*B) := by
  have prod : (∏ p∈c.primeFactors, p^c.factorization p)=c := Nat.prod_factorization_pow_eq_self hc
  have support : c.primeFactors ⊆ (Finset.range (X+1)).filter Nat.Prime := by
    intro p hp
    have pr := Nat.prime_of_mem_primeFactors hp
    exact mem_filter.mpr ⟨mem_range.mpr (by have := smooth p pr (Nat.dvd_of_mem_primeFactors hp); omega),pr⟩
  have rad : (∏ p∈c.primeFactors, p)≤primorial X := by
    unfold primorial
    exact Finset.prod_le_prod_of_subset_of_one_le' support fun p h _ => (mem_filter.mp h).2.one_le
  calc c = ∏ p∈c.primeFactors, p^c.factorization p := prod.symm
       _ ≤ ∏ p∈c.primeFactors, p^B := by
         apply Finset.prod_le_prod'
         intro p hp
         exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).one_le (limited p hp)
       _ = (∏ p∈c.primeFactors, p)^B := Finset.prod_pow _ _ _
       _ ≤ (4^X)^B := Nat.pow_le_pow_left (rad.trans (primorial_le_four_pow _)) _
       _ = _ := by rw [pow_mul]

/-- This is uniform in all factorials satisfying an A n upper bound on their prime factors. -/
theorem high_power_obstruction (A B : ℕ) : ∀ᶠ n : ℕ in atTop,
    (∀ q : ℕ, q.Prime → q∣n.factorial+1 → q≤A*n) →
    ∃ p : ℕ, p.Prime ∧ p∣n.factorial+1 ∧ p^(B+1)∣n.factorial+1 := by
  have growth : ∀ᶠ n : ℕ in atTop, (4^(A*B))^n<n.factorial := by
    simpa only [Nat.sub_zero,one_mul] using Nat.eventually_mul_pow_lt_factorial_sub 1 (4^(A*B)) 0
  filter_upwards [growth] with n big
  intro smooth
  by_contra none
  let c := n.factorial+1
  have hc : c≠0 := by dsimp only [c]; omega
  have bound : c≤4^(A*n*B) := by
    apply smooth_power_bound hc smooth
    intro p hp
    have pr := Nat.prime_of_mem_primeFactors hp
    by_contra! large
    exact none ⟨p,pr,Nat.dvd_of_mem_primeFactors hp,(pr.pow_dvd_iff_le_factorization hc).mpr large⟩
  rw [show A*n*B=A*B*n by ring,pow_mul] at bound
  change n.factorial+1≤_ at bound
  omega

theorem main : H1 → H2 → type_of% @Erdos977.erdos_977.variants.factorial := by
  intro special others
  rw [tendsto_atTop]
  intro T
  obtain ⟨A,ht⟩ := exists_nat_ge T
  obtain ⟨B,hB⟩ := special A
  obtain ⟨C,hC⟩ := others A
  filter_upwards [hB,hC,high_power_obstruction A (max B C),eventually_gt_atTop 0] with n sp ns spike pos
  have cp : n.factorial+1≠0 := by omega
  have key : A*n<Nat.maxPrimeFac (n.factorial+1) := by
    by_contra! small
    have smooth (q : ℕ) (pr : q.Prime) (qd : q∣n.factorial+1) : q≤A*n :=
      (Nat.le_maxPrimeFac cp pr qd).trans small
    obtain ⟨p,pr,dv,high⟩ := spike smooth
    have low := prime_above pr dv
    by_cases exc : p=n+1
    · subst p
      exact sp smooth pr ((pow_dvd_pow (n+1) (Nat.succ_le_succ (le_max_left B C))).trans high)
    · let d := p-(n+1)
      have dp : 0<d := by dsimp only [d]; omega
      have eq : p=n+1+d := by dsimp only [d]; omega
      exact ns smooth p d pr dp eq (smooth p pr dv) (reflected_factorial_bound pr dv eq dp)
        ((pow_dvd_pow p (Nat.succ_le_succ (le_max_right B C))).trans high)
  have nr : (0:ℝ)<n := by exact_mod_cast pos
  have kr : (A:ℝ)*n ≤ (Nat.maxPrimeFac (n.factorial+1) : ℝ) := by exact_mod_cast key.le
  exact ht.trans ((le_div_iff₀ nr).mpr kr)

/-- Each multiplicity bound is necessary as well: under the limit the A-smooth values stop. -/
theorem smooth_valuation_criterion :
    (H1 ∧ H2) ↔ Tendsto (fun n : ℕ => (Nat.maxPrimeFac (n.factorial+1) : ℝ)/n) atTop atTop := by
  refine ⟨fun hs => main hs.1 hs.2,?_⟩
  intro lim
  have empty (A : ℕ) : ∀ᶠ n : ℕ in atTop, ¬(∀ q : ℕ, q.Prime → q∣n.factorial+1 → q≤A*n) := by
    filter_upwards [lim.eventually (eventually_gt_atTop (A:ℝ)),eventually_gt_atTop 0] with n lb pos
    intro sm
    have gt : 1<n.factorial+1 := by have := Nat.factorial_pos n; omega
    have ub := sm _ (Nat.prime_maxPrimeFac_of_one_lt _ gt) Nat.maxPrimeFac_dvd
    have nr : (0:ℝ)<n := by exact_mod_cast pos
    have lt := (lt_div_iff₀ nr).mp lb
    have cast : (Nat.maxPrimeFac (n.factorial+1):ℝ)≤(A:ℝ)*n := by exact_mod_cast ub
    exact (not_lt_of_ge cast) lt
  constructor
  · intro A
    exact ⟨0,(empty A).mono fun n h sm => (h sm).elim⟩
  · intro A
    exact ⟨0,(empty A).mono fun n h sm => (h sm).elim⟩
end OMA.R_Erdos977_erdos_977_variants_factorial_R2
