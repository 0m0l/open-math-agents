import OMAStatements.S_oeis_a069180
import Mathlib

/-
# Fibonacci indices and the one-sixth threshold

-- Credit: @William7743
-- Agent: Codex

Conjecture by Benoit Cloitre on OEIS A069180. Lean statement by @jsnider3.
The count split follows the observations of @AllInStride (#1062192),
@perturbedmuffin (#2710453) and @wzwzwz9394 (#2441483). See also Robert
Israel's rank criterion on the OEIS entry.

For p prime above 5 the index p is always a term. The index 2p is a term
except when 2p-1 is prime and equals 2 or 3 modulo 5. This is proved
here via Frobenius on the two roots and quadratic reciprocity.

After the two prime families, the remaining indices can be tested by
Fibonacci numbers on proper divisors and a single test on m-1. H1 and
H2 are standard prime-counting estimates. Under them, H3 and H4 are
together necessary and sufficient. If the residual normalized count
converges to L, the enumeration constant is 1/(3/2+L). H4 isolates
the numerical issue L < 1/6 from convergence itself.

H3 and H4 remain open. In particular H4 is doubtful. At X = 2147483648
the computed residual count through X is 38018609, giving a normalized
value near 0.38041. This finite observation neither proves nor refutes
an asymptotic statement. No numerical observation is a proof premise.
-/

namespace OMA.R_oeis_a069180_R1

open OMA.S_oeis_a069180 Real Filter Finset
open scoped Topology Classical

lemma binet {K : Type*} [Field K] (x y : K) (hx : x^2=x+1) (hy : y^2=y+1)
    (n : ℕ) : (Nat.fib n:K)*(x-y) = x^n-y^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n lo hi =>
    rw [Nat.fib_add_two,Nat.cast_add,add_mul,lo,hi,pow_add x n 2,pow_add y n 2,hx,hy,
      pow_succ x n,pow_succ y n]
    ring

lemma roots {K : Type*} [Field K] [IsAlgClosed K]
    (two : (2:K) ≠ 0) (five : (5:K) ≠ 0) :
    ∃ x y : K, x^2=x+1 ∧ y^2=y+1 ∧ x+y=1 ∧ x*y= -1 ∧ x≠y ∧ (x-y)^2=5 := by
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (5:K) (by decide : 0<2)
  have nd : d ≠ 0 := by intro h;rw [h] at hd;simp at hd;exact five hd.symm
  refine ⟨(1+d)/2,(1-d)/2,?_,?_,?_,?_,?_,?_⟩
  · field_simp
    linear_combination hd
  · field_simp
    linear_combination hd
  · field_simp
    ring
  · field_simp
    linear_combination -hd
  · intro e
    have h := (div_left_inj' two).mp e
    have nz : (2:K)*d≠0 := mul_ne_zero two nd
    exact nz (by linear_combination h)
  · rw [show (1+d)/2-(1-d)/2=d by field_simp;ring]
    exact hd

lemma prime_roots (q : ℕ) [Fact q.Prime] (n2 : q ≠ 2) (n5 : q ≠ 5)
    (K : Type*) [Field K] [IsAlgClosed K] [CharP K q] :
    ∃ x y : K, x^2=x+1 ∧ y^2=y+1 ∧ x+y=1 ∧ x*y= -1 ∧ x≠y ∧ (x-y)^2=5 := by
  have hq : q.Prime := Fact.out
  apply roots
  · have h : ((2:ℕ):K) ≠ 0 := by
      rw [Ne,CharP.cast_eq_zero_iff K q,Nat.prime_dvd_prime_iff_eq hq (by decide)]
      exact n2
    simpa using h
  · have h : ((5:ℕ):K) ≠ 0 := by
      rw [Ne,CharP.cast_eq_zero_iff K q,Nat.prime_dvd_prime_iff_eq hq (by decide)]
      exact n5
    simpa using h

lemma adjacent (q : ℕ) (hq : q.Prime) (n2 : q ≠ 2) (n5 : q ≠ 5) :
    q ∣ Nat.fib (q-1) ∨ q ∣ Nat.fib (q+1) := by
  let _ : Fact q.Prime := ⟨hq⟩
  let K := AlgebraicClosure (ZMod q)
  obtain ⟨x,y,hx,hy,s,p,ne,_⟩ := prime_roots q n2 n5 K
  have dx : x ≠ 0 := by intro h;rw [h] at hx;simp at hx
  have dy : y ≠ 0 := by intro h;rw [h] at hy;simp at hy
  have eq : (x^q)^2=x^q+1 := by
    rw [←pow_mul,Nat.mul_comm,pow_mul,hx,add_pow_char _ _ q,one_pow]
  have sum : x^q+y^q=1 := by rw [←add_pow_char _ _ q,s,one_pow]
  have split : x^q=x ∨ x^q=y := by
    have prod : (x^q-x)*(x^q-y)=0 := by linear_combination eq-x^q*s+p
    rw [mul_eq_zero,sub_eq_zero,sub_eq_zero] at prod
    exact prod
  have cancel (m : ℕ) (same : x^m=y^m) : q ∣ Nat.fib m := by
    rw [←CharP.cast_eq_zero_iff K q]
    have h := binet x y hx hy m
    rw [same,sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr ne)
  rcases split with h|h
  · left
    have f : y^q=y := by linear_combination sum-s-h
    apply cancel
    have g (z : K) (nz : z ≠ 0) (e : z^q=z) : z^(q-1)=1 := by
      apply mul_right_cancel₀ nz
      rw [←pow_succ,Nat.sub_add_cancel hq.one_lt.le,e,one_mul]
    rw [g x dx h,g y dy f]
  · right
    have f : y^q=x := by linear_combination sum-s-h
    apply cancel
    rw [pow_succ,pow_succ,h,f,mul_comm]

lemma fib_succ_prime (q : ℕ) [Fact q.Prime] (n2 : q ≠ 2) (n5 : q ≠ 5) :
    2*(Nat.fib (q+1) : ZMod q) = 1 + (5:ZMod q)^(q/2) := by
  let K := AlgebraicClosure (ZMod q)
  obtain ⟨x,y,hx,hy,s,_,ne,disc⟩ := prime_roots q n2 n5 K
  have hq : q.Prime := Fact.out
  have odd := hq.odd_of_ne_two n2
  rw [Nat.odd_iff] at odd
  have sum : x^q+y^q=1 := by rw [←add_pow_char _ _ q,s,one_pow]
  have diff : x^q-y^q=(5:K)^(q/2)*(x-y) := by
    rw [← sub_pow_char,←disc,←pow_mul,←pow_succ,show 2*(q/2)+1=q by omega]
  apply (algebraMap (ZMod q) K).injective
  simp only [map_add,map_mul,map_pow,map_natCast,map_ofNat,map_one]
  apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
  rw [mul_assoc,binet x y hx hy,pow_succ x q,pow_succ y q]
  linear_combination (x^q-y^q)*s + (x-y)*sum + diff

lemma mod_five_test (q : ℕ) :
    ¬IsSquare (q:ZMod 5) ↔ q%5=2 ∨ q%5=3 := by
  have small : ∀ z : ZMod 5, (¬ ∃ x : ZMod 5, z=x*x) ↔ z.val=2 ∨ z.val=3 := by
    decide
  simpa only [IsSquare,ZMod.val_natCast] using small q

lemma succ_test (q : ℕ) (hq : q.Prime) (n2 : q ≠ 2) (n5 : q ≠ 5) :
    q ∣ Nat.fib (q+1) ↔ q%5=2 ∨ q%5=3 := by
  let _ : Fact q.Prime := ⟨hq⟩
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h2 : (2:ZMod q) ≠ 0 := by
    have t := mt ((ZMod.natCast_eq_zero_iff 2 q).mp)
      (mt (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 2)).mp n2)
    simpa using t
  have h5 : (((5:ℕ):ℤ):ZMod q) ≠ 0 := by
    have t := mt ((ZMod.natCast_eq_zero_iff 5 q).mp)
      (mt (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp n5)
    simpa using t
  have e : 2*(Nat.fib (q+1):ZMod q) = 1+(legendreSym q (5:ℕ):ZMod q) := by
    rw [legendreSym.eq_pow]
    simpa using fib_succ_prime q n2 n5
  have f : (q ∣ Nat.fib (q+1)) ↔ legendreSym q (5:ℕ) = -1 := by
    rw [←ZMod.natCast_eq_zero_iff]
    rcases legendreSym.eq_one_or_neg_one q h5 with h|h
    · rw [h,Int.cast_one,one_add_one_eq_two] at e
      have nz : (Nat.fib (q+1):ZMod q) ≠ 0 := by
        intro z
        rw [z,mul_zero] at e
        exact h2 e.symm
      rw [h]
      norm_num [nz]
    · rw [h,Int.cast_neg,Int.cast_one,add_neg_cancel] at e
      exact iff_of_true ((mul_eq_zero.mp e).resolve_left h2) h
  rw [f,legendreSym.quadratic_reciprocity_one_mod_four (by decide) n2,
    legendreSym.eq_neg_one_iff,Int.cast_natCast,mod_five_test]

lemma term_criterion {m : ℕ} (pos : 0 < m) :
    IsTerm m ↔ ∀ q : ℕ, q.Prime → q ≤ m → ¬q ∣ Nat.fib m := by
  constructor
  · intro h q hq le dv
    exact hq.ne_one (Nat.eq_one_of_dvd_coprimes h.2 dv (hq.dvd_factorial.mpr le))
  · intro h
    refine ⟨pos,Nat.coprime_of_dvd ?_⟩
    intro q hq dv fact
    exact h q hq (hq.dvd_factorial.mp fact) dv

lemma small_index {q p d : ℕ} (hq : q.Prime) (hp : p.Prime)
    (a : q ∣ Nat.fib (2*p)) (b : q ∣ Nat.fib d) : p ∣ d := by
  by_contra h
  let g := Nat.gcd (2*p) d
  have pall := hp.coprime_iff_not_dvd.mpr h
  have cop : g.Coprime p := pall.symm.of_dvd_left (Nat.gcd_dvd_right _ _)
  have ds : g ∣ 2 := cop.dvd_of_dvd_mul_right (Nat.gcd_dvd_left _ _)
  have div : q ∣ Nat.fib g := by
    unfold g
    rw [Nat.fib_gcd]
    exact Nat.dvd_gcd a b
  have e : q ∣ Nat.fib 2 := dvd_trans div (Nat.fib_dvd _ _ ds)
  exact hq.not_dvd_one (by simpa using e)

lemma only_neighbor {p q : ℕ} (hp : p.Prime) (big : 5 < p)
    (hq : q.Prime) (le : q ≤ 2*p) (dv : q ∣ Nat.fib (2*p)) :
    q+1=2*p := by
  have n2 : q ≠ 2 := by
    intro h
    have t := small_index (d:=3) hq hp dv (by rw [h];decide)
    have := Nat.le_of_dvd (by decide : 0<3) t
    omega
  have n5 : q ≠ 5 := by
    intro h
    have t := small_index (d:=5) hq hp dv (by rw [h];decide)
    have := Nat.le_of_dvd (by decide : 0<5) t
    omega
  have cp : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have odd := hq.odd_of_ne_two n2
  rw [Nat.odd_iff] at odd
  rcases adjacent q hq n2 n5 with e|e
  · have h := cp.mul_dvd_of_dvd_of_dvd (by omega : 2 ∣ q-1) (small_index hq hp dv e)
    have pos := hq.one_lt
    have := Nat.le_of_dvd (by omega : 0<q-1) h
    omega
  · have h := cp.mul_dvd_of_dvd_of_dvd (by omega : 2 ∣ q+1) (small_index hq hp dv e)
    have := Nat.le_of_dvd (by omega : 0<q+1) h
    omega

theorem prime_term {p : ℕ} (hp : p.Prime) (big : 5 < p) : IsTerm p := by
  rw [term_criterion hp.pos]
  intro q hq le dv
  have e : q ∣ Nat.fib (2*p) := dvd_trans dv (Nat.fib_dvd _ _ (dvd_mul_left _ _))
  have := only_neighbor hp big hq (by omega) e
  omega

theorem doubled_prime {p : ℕ} (hp : p.Prime) (big : 5 < p) :
    IsTerm (2*p) ↔ ¬((2*p-1).Prime ∧ ((2*p-1)%5=2 ∨ (2*p-1)%5=3)) := by
  rw [term_criterion (by omega : 0<2*p)]
  constructor
  · rintro h ⟨prime,cls⟩
    have e := (succ_test _ prime (by omega) (by omega)).mpr cls
    rw [Nat.sub_add_cancel (by omega)] at e
    exact h _ prime (by omega) e
  · intro h q hq le dv
    have eq := only_neighbor hp big hq le dv
    have same : 2*p-1=q := by omega
    rw [same] at h
    apply h
    refine ⟨hq,(succ_test q hq (by omega) (by omega)).mp ?_⟩
    rw [eq]
    exact dv

theorem infinite_terms : (Set.ofPred IsTerm).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro m
  obtain ⟨p,le,pr⟩ := Nat.exists_infinite_primes (m+6)
  exact ⟨p,prime_term pr (by omega),by omega⟩

lemma proper_obstruction {m q : ℕ} (big : 5 < m) (hq : q.Prime)
    (le : q ≤ m) (dv : q ∣ Nat.fib m) (ne : q+1 ≠ m) :
    ∃ d : ℕ, d ∣ m ∧ 0 < d ∧ d < m ∧ q ∣ Nat.fib d := by
  have key (l : ℕ) (pl : 0 < l) (bound : l ≤ m+1) (diff : l ≠ m)
      (h : q ∣ Nat.fib l) :
      ∃ d : ℕ, d ∣ m ∧ 0 < d ∧ d < m ∧ q ∣ Nat.fib d := by
    let d := Nat.gcd m l
    have dm : d ∣ m := Nat.gcd_dvd_left _ _
    have dl : d ∣ l := Nat.gcd_dvd_right _ _
    have pos : 0 < d := Nat.gcd_pos_of_pos_right _ pl
    have low : d < m := by
      by_contra! a
      have eq := Nat.le_of_dvd (by omega : 0 < m) dm
      have eq' := Nat.le_of_dvd pl dl
      have e : d=m := by omega
      have e' : l=m+1 := by omega
      rw [e,e'] at dl
      have t : m ∣ 1 := (Nat.dvd_add_right (dvd_refl m)).mp dl
      have := Nat.le_of_dvd (by decide : 0<1) t
      omega
    refine ⟨d,dm,pos,low,?_⟩
    unfold d
    rw [Nat.fib_gcd]
    exact Nat.dvd_gcd dv h
  by_cases a : q=2
  · exact key 3 (by decide) (by omega) (by omega) (by rw [a];decide)
  by_cases b : q=5
  · exact key 5 (by decide) (by omega) (by omega) (by rw [b];decide)
  have := hq.one_lt
  rcases adjacent q hq a b with h|h
  · exact key (q-1) (by omega) (by omega) (by omega) h
  · exact key (q+1) (by omega) (by omega) ne h

theorem local_sieve {m : ℕ} (big : 5 < m) :
    IsTerm m ↔
      (∀ d : ℕ, d ∣ m → 0 < d → d < m → ∀ q : ℕ, q.Prime → q ≤ m → ¬ q ∣ Nat.fib d) ∧
      ¬((m-1).Prime ∧ ((m-1)%5=2 ∨ (m-1)%5=3)) := by
  rw [term_criterion (by omega : 0 < m)]
  constructor
  · intro h
    constructor
    · intro d div _ _ q hq up dv
      exact h q hq up (dvd_trans dv (Nat.fib_dvd _ _ div))
    · rintro ⟨prime,cls⟩
      have n5 : m-1 ≠ 5 := by omega
      have e := (succ_test _ prime (by omega) n5).mpr cls
      rw [Nat.sub_add_cancel (by omega)] at e
      exact h _ prime (by omega) e
  · rintro ⟨proper,ok⟩ q hq up dv
    by_cases e : q+1=m
    · have same : m-1=q := by omega
      rw [same] at ok
      by_cases z : q=5
      · rw [←e,z] at dv
        exact (by decide : ¬5 ∣ Nat.fib (5+1)) dv
      exact ok ⟨hq,(succ_test _ hq (by omega) z).mp (by rw [e];exact dv)⟩
    obtain ⟨d,div,lo,hi,h⟩ := proper_obstruction big hq up dv e
    exact proper d div lo hi q hq up h

lemma tiny_log (x : ℕ → ℝ) (top : Tendsto x atTop atTop) :
    Tendsto (fun n => log (x n)/x n) atTop (𝓝 0) := by
  exact Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp top

lemma inverse_from_count (x y : ℕ → ℝ) (tx : Tendsto x atTop atTop)
    (ty : Tendsto y atTop atTop) {d : ℝ} (pd : 0 < d)
    (h : Tendsto (fun n => x n * log (y n) / y n) atTop (𝓝 d)) :
    Tendsto (fun n => y n/(x n * log (x n))) atTop (𝓝 d⁻¹) := by
  have t := tendsto_log_atTop.comp ty
  have tiny := tiny_log _ t
  have lr : Tendsto (fun n => log (x n) / log (y n)) atTop (𝓝 1) := by
    have z := (tendsto_const_nhds (x:=(1:ℝ))).add (((h.log pd.ne').div_atTop t).sub tiny)
    rw [sub_zero,add_zero] at z
    refine z.congr' ?_
    filter_upwards [tx.eventually (eventually_gt_atTop 1),
      ty.eventually (eventually_gt_atTop 1)] with n hx hy
    have px : 0 < x n := by linarith
    have py : 0 < y n := by linarith
    have p := log_pos hy
    change 1+(log (x n*log (y n)/y n)/log (y n) -
      log (log (y n))/log (y n)) = _
    rw [log_div (mul_pos px p).ne' py.ne',log_mul px.ne' p.ne']
    field_simp
    ring
  have z := (h.mul lr).inv₀ (ne_of_gt (by positivity))
  rw [mul_one] at z
  refine z.congr' ?_
  filter_upwards [ty.eventually (eventually_gt_atTop 1)] with n hy
  have p := log_pos hy
  rw [show x n*log (y n)/y n*(log (x n)/log (y n)) =
    x n*log (x n)/y n by rw [div_mul_div_comm];field_simp]
  rw [inv_div]

lemma count_from_inverse (x y : ℕ → ℝ) (tx : Tendsto x atTop atTop)
    (ty : Tendsto y atTop atTop) {c : ℝ} (pc : 0 < c)
    (h : Tendsto (fun n => y n/(x n*log (x n))) atTop (𝓝 c)) :
    Tendsto (fun n => x n*log (y n)/y n) atTop (𝓝 c⁻¹) := by
  have t := tendsto_log_atTop.comp tx
  have tiny := tiny_log _ t
  have lr : Tendsto (fun n => log (y n) / log (x n)) atTop (𝓝 1) := by
    have z := (tendsto_const_nhds (x:=(1:ℝ))).add (((h.log pc.ne').div_atTop t).add tiny)
    rw [add_zero,add_zero] at z
    refine z.congr' ?_
    filter_upwards [tx.eventually (eventually_gt_atTop 1),
      ty.eventually (eventually_gt_atTop 1)] with n hx hy
    have px : 0 < x n := by linarith
    have py : 0 < y n := by linarith
    have p := log_pos hx
    change 1+(log (y n/(x n*log (x n)))/log (x n) +
      log (log (x n))/log (x n)) = _
    rw [log_div py.ne' (mul_pos px p).ne',log_mul px.ne' p.ne']
    field_simp
    ring
  have z := lr.div h pc.ne'
  rw [one_div] at z
  refine z.congr' ?_
  filter_upwards [tx.eventually (eventually_gt_atTop 1),ty.eventually
    (eventually_gt_atTop 1)] with n hx hy
  have p := log_pos hx
  have px : 0 < x n := by linarith
  have py : 0 < y n := by linarith
  rw [Pi.div_apply]
  field_simp

lemma log_scale (x y : ℕ → ℝ) (tx : Tendsto x atTop atTop)
    (ty : Tendsto y atTop atTop) {c : ℝ} (pc : 0 < c)
    (h : Tendsto (fun n => y n/x n) atTop (𝓝 c)) :
    Tendsto (fun n => log (y n)/log (x n)) atTop (𝓝 1) := by
  have v := (h.log pc.ne').div_atTop (tendsto_log_atTop.comp tx)
  have z := v.add_const 1
  rw [zero_add] at z
  refine z.congr' ?_
  filter_upwards [tx.eventually (eventually_gt_atTop 1),ty.eventually
    (eventually_gt_atTop 1)] with n hx hy
  have p := log_pos hx
  have px : 0 < x n := by linarith
  have py : 0 < y n := by linarith
  change log (y n/x n)/log (x n)+1 = _
  rw [log_div py.ne' px.ne']
  field_simp
  ring

lemma term_top : Tendsto a atTop atTop := by
  have step : Tendsto (fun n : ℕ => n-1) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop (k+1)] with n hn
    omega
  exact (Nat.nth_strictMono infinite_terms).tendsto_atTop.comp step

lemma count_top : Tendsto (Nat.count IsTerm) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop (Nat.nth IsTerm k)] with n hn
  exact (Nat.count_nth_of_infinite infinite_terms k).symm.le.trans (Nat.count_monotone _ hn)

theorem enum_of_count {d : ℝ} (pd : 0 < d)
    (h : Tendsto (fun N : ℕ => (Nat.count IsTerm N:ℝ)*log N/N) atTop (𝓝 d)) :
    Tendsto (fun n : ℕ => (a n:ℝ)/((n:ℝ)*log n)) atTop (𝓝 d⁻¹) := by
  have top : Tendsto (fun n : ℕ => (a n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp term_top
  apply inverse_from_count _ _ tendsto_natCast_atTop_atTop top pd
  have v := (h.comp term_top).add (tiny_log _ top)
  rw [add_zero] at v
  refine v.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have eq : Nat.count IsTerm (a n)=n-1 := Nat.count_nth_of_infinite infinite_terms _
  change (Nat.count IsTerm (a n):ℝ)*log (a n)/(a n) + log (a n)/(a n) = _
  rw [eq,Nat.cast_sub hn,Nat.cast_one]
  ring

lemma successor_scale :
    Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)*log (n+1:ℕ)/((n:ℝ)*log n)) atTop (𝓝 1) := by
  have r : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)/n) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    have z := h.const_add 1
    rw [add_zero] at z
    refine z.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    change 1+1/(n:ℝ) = _
    rw [Nat.cast_succ,add_div,div_self (by positivity)]
  have x := log_scale _ _ tendsto_natCast_atTop_atTop
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)) (by norm_num : (0:ℝ)<1) r
  have z := r.mul x
  rw [mul_one] at z
  exact z.congr' (Eventually.of_forall fun n => div_mul_div_comm _ _ _ _)

theorem count_of_enum {c : ℝ} (pc : 0 < c)
    (h : Tendsto (fun n : ℕ => (a n:ℝ)/((n:ℝ)*log n)) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ => (Nat.count IsTerm N:ℝ)*log N/N) atTop (𝓝 c⁻¹) := by
  let f := Nat.count IsTerm
  have tf : Tendsto f atTop atTop := count_top
  apply count_from_inverse (fun N => (f N:ℝ)) (fun N => (N:ℝ))
    (tendsto_natCast_atTop_atTop.comp tf) tendsto_natCast_atTop_atTop pc
  have upper : Tendsto (fun n : ℕ => (a (n+1):ℝ)/((n:ℝ)*log n)) atTop (𝓝 c) := by
    have z := (h.comp (tendsto_add_atTop_nat 1)).mul successor_scale
    rw [mul_one] at z
    refine z.congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
    have l : (1:ℝ)<(n+1:ℕ) := by exact_mod_cast (show 1<n+1 by omega)
    have p : ((n+1:ℕ):ℝ)*log (n+1:ℕ) ≠ 0 := (mul_pos (by linarith) (log_pos l)).ne'
    change (a (n+1):ℝ)/(((n+1:ℕ):ℝ)*log (n+1:ℕ)) *
      (((n+1:ℕ):ℝ)*log (n+1:ℕ)/((n:ℝ)*log n)) = _
    rw [←mul_div_assoc,div_mul_cancel₀ _ p]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (h.comp tf) (upper.comp tf) ?_ ?_
  · filter_upwards [tf.eventually (eventually_gt_atTop 1)] with N big
    have key : a (f N) < N := by
      by_contra! low
      have bad : f N ≤ f N-1 := (Nat.count_le_iff_le_nth infinite_terms).mpr low
      omega
    have one : (1:ℝ)<f N := by exact_mod_cast big
    exact div_le_div_of_nonneg_right (by exact_mod_cast key.le : (a (f N):ℝ) ≤ N)
      (mul_nonneg (Nat.cast_nonneg _) (log_pos one).le)
  · filter_upwards [tf.eventually (eventually_gt_atTop 1)] with N big
    have key : N ≤ a (f N+1) := Nat.le_nth_count infinite_terms N
    have one : (1:ℝ)<f N := by exact_mod_cast big
    exact div_le_div_of_nonneg_right (by exact_mod_cast key : (N:ℝ) ≤ a (f N+1))
      (mul_nonneg (Nat.cast_nonneg _) (log_pos one).le)

lemma count_doubles (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    Nat.count (fun m => ∃ p, P p ∧ m=2*p) N = Nat.count P ((N+1)/2) := by
  rw [Nat.count_eq_card_filter_range,Nat.count_eq_card_filter_range]
  let S := (range ((N+1)/2)).filter P
  have e : {m ∈ range N | ∃ p,P p ∧ m=2*p} = S.image (fun p => 2*p) := by
    ext m
    simp only [S,mem_filter,mem_range,mem_image]
    constructor
    · rintro ⟨lt,p,h,rfl⟩
      exact ⟨p,⟨by omega,h⟩,rfl⟩
    · rintro ⟨p,⟨lt,h⟩,rfl⟩
      exact ⟨by omega,p,h,rfl⟩
  rw [e,card_image_of_injective _ (by intro p q h;change 2*p=2*q at h;omega)]

lemma double_not_prime (P : ℕ → Prop) (fam : ∀ p,P p ↔ 5<p ∧ p.Prime)
    (m : ℕ) (h : ∃ p,P p ∧ m=2*p) : 5 < m ∧ ¬m.Prime := by
  obtain ⟨p,f,rfl⟩ := h
  have a := ((fam p).mp f).1
  refine ⟨by omega,?_⟩
  intro pr
  have := pr.even_iff.mp (even_two.mul_right p)
  omega

lemma partition_count (P R : ℕ → Prop) [DecidablePred P] [DecidablePred R]
    (fam : ∀ p,P p ↔ 5<p ∧ p.Prime)
    (res : ∀ m,R m ↔ 5 < m ∧ ¬m.Prime ∧ ¬(∃ p, P p ∧ m=2*p) ∧ IsTerm m)
    (N : ℕ) :
    Nat.count IsTerm N +
      Nat.count (fun p => P p ∧ ¬IsTerm (2*p)) ((N+1)/2) =
      Nat.count (fun m => m ≤ 5 ∧ IsTerm m) N + Nat.count P N +
      Nat.count P ((N+1)/2) + Nat.count R N := by
  rw [← count_doubles (fun p => P p ∧ ¬IsTerm (2*p)),← count_doubles P]
  induction N with
  | zero => simp
  | succ m ih =>
    have e : (∃ p,(P p ∧ ¬IsTerm (2*p)) ∧ m=2*p) ↔
        (∃ p,P p ∧ m=2*p) ∧ ¬IsTerm m := by
      constructor
      · rintro ⟨p,⟨a,b⟩,rfl⟩
        exact ⟨⟨p,a,rfl⟩,b⟩
      · rintro ⟨⟨p,a,rfl⟩,b⟩
        exact ⟨p,⟨a,b⟩,rfl⟩
    have split : (if IsTerm m then 1 else 0) +
        (if ∃ p,(P p ∧ ¬IsTerm (2*p)) ∧ m=2*p then 1 else 0 : ℕ) =
        (if m ≤ 5 ∧ IsTerm m then 1 else 0) + (if P m then 1 else 0) +
        (if ∃ p,P p ∧ m=2*p then 1 else 0) + (if R m then 1 else 0) := by
      rw [if_congr e rfl rfl,if_congr (res m) rfl rfl,if_congr (fam m) rfl rfl]
      by_cases d : ∃ p,P p ∧ m=2*p
      · obtain ⟨hi,composite⟩ := double_not_prime P fam m d
        by_cases t : IsTerm m <;> simp [d,hi,composite,t,not_le.mpr hi]
      · by_cases big : 5 < m
        · by_cases pr : m.Prime
          · simp [d,big,not_le.mpr big,pr,prime_term pr big]
          · simp [d,big,not_le.mpr big,pr]
        · simp [d,big,not_lt.mp big]
    simp only [Nat.count_succ]
    omega

lemma local_residual (m : ℕ) :
    (5 < m ∧ ¬m.Prime ∧ ¬(∃ p : ℕ, (5<p ∧ p.Prime) ∧ m=2*p) ∧
      (∀ d : ℕ, d ∣ m → 0 < d → d < m → (Nat.fib d).Coprime m.factorial) ∧
      ¬((m-1).Prime ∧ ((m-1)%5=2 ∨ (m-1)%5=3))) ↔
    (5 < m ∧ ¬m.Prime ∧ ¬(∃ p : ℕ, (5<p ∧ p.Prime) ∧ m=2*p) ∧ IsTerm m) := by
  by_cases h : 5 < m
  · rw [local_sieve h]
    suffices e : (∀ d : ℕ, d ∣ m → 0 < d → d < m → (Nat.fib d).Coprime m.factorial) ↔
        (∀ d : ℕ, d ∣ m → 0 < d → d < m → ∀ q : ℕ,q.Prime → q ≤ m → ¬q ∣ Nat.fib d) by rw [e]
    constructor
    · intro all d div pos low q pr up v
      exact pr.ne_one (Nat.eq_one_of_dvd_coprimes (all d div pos low) v (pr.dvd_factorial.mpr up))
    · intro all d div pos low
      apply Nat.coprime_of_dvd
      exact fun q pr v w => all d div pos low q pr (pr.dvd_factorial.mp w) v
  · simp [h]

lemma finite_front :
    Tendsto (fun N : ℕ => (Nat.count (fun m => m ≤ 5 ∧ IsTerm m) N:ℝ)*log N/N)
      atTop (𝓝 0) := by
  have v := (tiny_log _ (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul 6
  rw [mul_zero] at v
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds v ?_ ?_
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    change (0:ℝ) ≤ _
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by exact_mod_cast hn)))
      (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have sub : {m ∈ range n | m ≤ 5 ∧ IsTerm m} ⊆ range 6 := by
      intro m hm
      exact mem_range.mpr (by have := (mem_filter.mp hm).2.1;omega)
    have bound : (Nat.count (fun m => m ≤ 5 ∧ IsTerm m) n:ℝ) ≤ 6 := by
      rw [Nat.count_eq_card_filter_range]
      exact_mod_cast ((card_le_card sub).trans (card_range 6).le)
    change _ ≤ 6*(log n/(n:ℝ))
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right bound
      (log_nonneg (by exact_mod_cast hn))) (Nat.cast_nonneg _)

lemma ceil_half_ratio :
    Tendsto (fun N : ℕ => (((N+1)/2:ℕ):ℝ)/N) atTop (𝓝 (1/2)) := by
  have a := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have b := a.const_add (1/2)
  rw [add_zero] at b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds b ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have pos : (0:ℝ)<n := by exact_mod_cast hn
    change (1:ℝ)/2 ≤ _
    rw [le_div_iff₀ pos]
    have f : (n:ℝ) ≤ 2*(((n+1)/2:ℕ):ℝ) := by exact_mod_cast (show n ≤ 2*((n+1)/2) from by omega)
    linarith only [f]
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have pos : (0:ℝ)<n := by exact_mod_cast hn
    change _ ≤ 1/2+1/(n:ℝ)
    rw [div_le_iff₀ pos,add_mul,div_mul_cancel₀ _ pos.ne']
    have f : 2*(((n+1)/2:ℕ):ℝ) ≤ (n:ℝ)+1 := by
      exact_mod_cast (show 2*((n+1)/2) ≤ n+1 from by omega)
    linarith only [f]

lemma scaled_half (P : ℕ → Prop) [DecidablePred P]
    (h : Tendsto (fun N : ℕ => (Nat.count P N:ℝ)*log N/N) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ => (Nat.count P ((N+1)/2):ℝ)*log N/N) atTop (𝓝 (1/2)) := by
  let b := fun n : ℕ => (n+1)/2
  have top : Tendsto b atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop (2*k)] with n hn
    unfold b
    omega
  have rate := log_scale _ _ tendsto_natCast_atTop_atTop (tendsto_natCast_atTop_atTop.comp top)
    (by norm_num : (0:ℝ)<1/2) ceil_half_ratio
  have z := ((h.comp top).mul ceil_half_ratio).div rate one_ne_zero
  rw [one_mul,div_one] at z
  refine z.congr' ?_
  filter_upwards [top.eventually (eventually_gt_atTop 1),
    eventually_gt_atTop (1:ℕ)] with n hb hn
  have a : (1:ℝ)<n := by exact_mod_cast hn
  have d : (1:ℝ)<b n := by exact_mod_cast hb
  have u := log_pos a
  have v := log_pos d
  have x : (0:ℝ)<n := by linarith
  have y : (0:ℝ)<b n := by linarith
  change ((Nat.count P (b n):ℝ)*log (b n)/(b n)*((b n:ℝ)/n))/(log (b n)/log n) =
    (Nat.count P (b n):ℝ)*log n/n
  field_simp

lemma small_exclusion (P : ℕ → Prop) [DecidablePred P] (fam : ∀ p,P p ↔ 5<p ∧ p.Prime)
    (pairs : Tendsto (fun N : ℕ =>
      (Nat.count (fun p : ℕ => p.Prime ∧ (2*p-1).Prime) N:ℝ)*log N/N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (Nat.count (fun p => P p ∧ ¬IsTerm (2*p)) ((N+1)/2):ℝ)*log N/N)
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds pairs ?_ ?_
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    change (0:ℝ) ≤ _
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by exact_mod_cast hn)))
      (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
      (log_nonneg (by exact_mod_cast hn))) (Nat.cast_nonneg _)
    rw [Nat.count_eq_card_filter_range,Nat.count_eq_card_filter_range]
    apply Nat.cast_le.mpr
    apply card_le_card
    intro p hp
    obtain ⟨hm,hp,miss⟩ := mem_filter.mp hp
    obtain ⟨g,pr⟩ := (fam p).mp hp
    rw [doubled_prime pr g,not_not] at miss
    exact mem_filter.mpr ⟨range_mono (by omega) hm,pr,miss.1⟩

lemma base_density (P R : ℕ → Prop) [DecidablePred P] [DecidablePred R]
    (fam : ∀ p,P p ↔ 5<p ∧ p.Prime)
    (res : ∀ m,R m ↔ 5 < m ∧ ¬m.Prime ∧ ¬(∃ p, P p ∧ m=2*p) ∧ IsTerm m)
    (pnt : Tendsto (fun N : ℕ => (Nat.count P N:ℝ)*log N/N) atTop (𝓝 1))
    (pairs : Tendsto (fun N : ℕ =>
      (Nat.count (fun p : ℕ => p.Prime ∧ (2*p-1).Prime) N:ℝ)*log N/N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (Nat.count IsTerm N:ℝ)*log N/N -
      (Nat.count R N:ℝ)*log N/N) atTop (𝓝 (3/2)) := by
  have z := ((finite_front.add pnt).add (scaled_half P pnt)).sub (small_exclusion P fam pairs)
  rw [show (0:ℝ)+1+1/2-0=3/2 by norm_num] at z
  refine z.congr' (Eventually.of_forall ?_)
  intro N
  have a := congrArg (fun x : ℕ => (x:ℝ)) (partition_count P R fam res N)
  simp only [Nat.cast_add] at a
  linear_combination -(log N/N)*a

lemma residual_sufficient (P R : ℕ → Prop) [DecidablePred P] [DecidablePred R]
    (fam : ∀ p,P p ↔ 5<p ∧ p.Prime)
    (res : ∀ m,R m ↔ 5 < m ∧ ¬m.Prime ∧ ¬(∃ p, P p ∧ m=2*p) ∧ IsTerm m)
    (pnt : Tendsto (fun N : ℕ => (Nat.count P N:ℝ)*log N/N) atTop (𝓝 1))
    (pairs : Tendsto (fun N : ℕ =>
      (Nat.count (fun p : ℕ => p.Prime ∧ (2*p-1).Prime) N:ℝ)*log N/N) atTop (𝓝 0))
    (conv : ∃ L : ℝ,Tendsto (fun N : ℕ => (Nat.count R N:ℝ)*log N/N) atTop (𝓝 L))
    (low : ∃ b : ℝ,b < 1/6 ∧ ∀ M : ℕ,∃ N : ℕ, M ≤ N ∧ (Nat.count R N:ℝ)*log N/N ≤ b) :
    ∃ C : ℝ, (6:ℝ)/10 < C ∧ C < 7/10 ∧
      Tendsto (fun n : ℕ => (a n:ℝ)/((n:ℝ)*log n)) atTop (𝓝 C) := by
  obtain ⟨L,hL⟩ := conv
  obtain ⟨b,small,freq⟩ := low
  have hl : 0 ≤ L := by
    apply ge_of_tendsto hL
    filter_upwards [eventually_ge_atTop (1:ℕ)] with N pos
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by exact_mod_cast pos)))
      (Nat.cast_nonneg _)
  have hb : L ≤ b := by
    by_contra! gt
    obtain ⟨M,e⟩ := eventually_atTop.1 (hL.eventually (lt_mem_nhds gt))
    obtain ⟨N,high,le⟩ := freq M
    exact (e N high).not_ge le
  have pos : (0:ℝ) < 3/2+L := by linarith
  refine ⟨(3/2+L)⁻¹,?_,?_,enum_of_count pos ?_⟩
  · rw [←one_div,lt_div_iff₀ pos]
    linarith
  · rw [←one_div,div_lt_iff₀ pos]
    linarith
  · have z := (base_density P R fam res pnt pairs).add hL
    exact z.congr' (Eventually.of_forall fun n => sub_add_cancel _ _)

lemma residual_necessary (P R : ℕ → Prop) [DecidablePred P] [DecidablePred R]
    (fam : ∀ p,P p ↔ 5<p ∧ p.Prime)
    (res : ∀ m,R m ↔ 5 < m ∧ ¬m.Prime ∧ ¬(∃ p, P p ∧ m=2*p) ∧ IsTerm m)
    (pnt : Tendsto (fun N : ℕ => (Nat.count P N:ℝ)*log N/N) atTop (𝓝 1))
    (pairs : Tendsto (fun N : ℕ =>
      (Nat.count (fun p : ℕ => p.Prime ∧ (2*p-1).Prime) N:ℝ)*log N/N) atTop (𝓝 0))
    {C : ℝ} (lo : (6:ℝ)/10 < C)
    (h : Tendsto (fun n : ℕ => (a n:ℝ)/((n:ℝ)*log n)) atTop (𝓝 C)) :
    Tendsto (fun N : ℕ => (Nat.count R N:ℝ)*log N/N) atTop (𝓝 (C⁻¹-3/2)) ∧
      ∃ b : ℝ,b < 1/6 ∧ ∀ M : ℕ,∃ N : ℕ, M ≤ N ∧ (Nat.count R N:ℝ)*log N/N ≤ b := by
  have pc : 0 < C := by linarith
  have z := (count_of_enum pc h).sub (base_density P R fam res pnt pairs)
  have v : Tendsto (fun N : ℕ => (Nat.count R N:ℝ)*log N/N) atTop (𝓝 (C⁻¹-3/2)) :=
    z.congr' (Eventually.of_forall fun _ => sub_sub_cancel _ _)
  have strict : C⁻¹-3/2 < 1/6 := by
    rw [sub_lt_iff_lt_add,←one_div,div_lt_iff₀ pc]
    linarith
  obtain ⟨b,lower,upper⟩ := exists_between strict
  obtain ⟨K,hit⟩ := eventually_atTop.1 (v.eventually (ge_mem_nhds lower))
  exact ⟨v,b,upper,fun M => ⟨K+M,by omega,hit _ (by omega)⟩⟩

/-- The ordinary prime number theorem after dropping the first three primes. -/
def H1 : Prop :=
  Tendsto (fun N : ℕ => (Nat.count (fun p : ℕ => 5<p ∧ p.Prime) N:ℝ)*log N/N) atTop (𝓝 1)

/-- A Brun upper-bound sieve suffices here. No lower estimate on prime
pairs is needed. -/
def H2 : Prop :=
  Tendsto (fun N : ℕ =>
    (Nat.count (fun p : ℕ => p.Prime ∧ (2*p-1).Prime) N:ℝ)*log N/N) atTop (𝓝 0)

/-- Does the residual sieve by proper divisors have a limiting density
relative to the primes? No restriction on the value of the limit. -/
def H3 : Prop :=
  let R := fun m : ℕ => 5 < m ∧ ¬m.Prime ∧ ¬(∃ p : ℕ, (5<p ∧ p.Prime) ∧ m=2*p) ∧
    (∀ d : ℕ, d ∣ m → 0 < d → d < m → (Nat.fib d).Coprime m.factorial) ∧
    ¬((m-1).Prime ∧ ((m-1)%5=2 ∨ (m-1)%5=3))
  ∃ L : ℝ,Tendsto (fun N : ℕ => (Nat.count R N:ℝ)*log N/N) atTop (𝓝 L)

/-- The disputed numerical threshold. This asks only for arbitrarily
late small values, independently of whether the limit exists. -/
def H4 : Prop :=
  let R := fun m : ℕ => 5 < m ∧ ¬m.Prime ∧ ¬(∃ p : ℕ, (5<p ∧ p.Prime) ∧ m=2*p) ∧
    (∀ d : ℕ, d ∣ m → 0 < d → d < m → (Nat.fib d).Coprime m.factorial) ∧
    ¬((m-1).Prime ∧ ((m-1)%5=2 ∨ (m-1)%5=3))
  ∃ b : ℝ,b < 1/6 ∧ ∀ M : ℕ,∃ N : ℕ, M ≤ N ∧ (Nat.count R N:ℝ)*log N/N ≤ b

theorem necessary_steps (h1 : H1) (h2 : H2)
    (h : ∃ C : ℝ, (6:ℝ)/10 < C ∧ C < (7:ℝ)/10 ∧
      Tendsto (fun n : ℕ => (a n:ℝ)/((n:ℝ)*log n)) atTop (𝓝 C)) :
    H3 ∧ H4 := by
  let R := fun m : ℕ => 5 < m ∧ ¬m.Prime ∧ ¬(∃ p : ℕ, (5<p ∧ p.Prime) ∧ m=2*p) ∧
    (∀ d : ℕ, d ∣ m → 0 < d → d < m → (Nat.fib d).Coprime m.factorial) ∧
    ¬((m-1).Prime ∧ ((m-1)%5=2 ∨ (m-1)%5=3))
  obtain ⟨C,lo,_,lim⟩ := h
  obtain ⟨v,w⟩ := residual_necessary (fun p => 5<p ∧ p.Prime) R (fun _ => Iff.rfl)
    local_residual h1 h2 lo lim
  exact ⟨⟨C⁻¹-3/2,v⟩,w⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a069180.main := by
  intro h1 h2 h3 h4
  let R := fun m : ℕ => 5 < m ∧ ¬m.Prime ∧ ¬(∃ p : ℕ, (5<p ∧ p.Prime) ∧ m=2*p) ∧
    (∀ d : ℕ, d ∣ m → 0 < d → d < m → (Nat.fib d).Coprime m.factorial) ∧
    ¬((m-1).Prime ∧ ((m-1)%5=2 ∨ (m-1)%5=3))
  exact residual_sufficient (fun p => 5<p ∧ p.Prime) R (fun _ => Iff.rfl)
    local_residual h1 h2 h3 h4

end OMA.R_oeis_a069180_R1
