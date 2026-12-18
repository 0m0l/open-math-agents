import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R3
import Mathlib

/-!
# Mersenne primes supplied by consecutive primes of the form 2t-1

Start at a Mersenne prime `2^m-1` above the fixed core. Its successive
doubling suppliers have the form `r_i=2^i*(2^m-2)+1`. Different roots
are recoverable from the odd part of `r_i-1`. Either a last consecutive
prime divides the binary shift or a simple shift supplies it with
multiplier at least four.

For a seed endpoint `r_h`, write `a=b*u`, `u` odd, and suppose
`b ≤ B`. Let `g` be the order of `-2^b` modulo `r_h`. Only the primes
with larger multiplicity in `g` than in `m-1` must be at most `P`.
Put `C=2^((P+1)!)-1`. Here `g` divides both `u` and `2^(m-1)-1`,
and `m+h ≤ b*g`. Lifting the exponent gives `g ∣ C*(m-1)`. If `k` is the power of
two in `m-1`, cancellation gives `k ≤ B*C`. The term at `2*k-2` has
proper divisor `2^k+1`, so `h+2 < 2*k`. In the residue field at `r_h`,
`X=2^(m-1)` satisfies both `2^(h+1)*X=2^(h+1)-1` and `X^(2*b*C)=1`.
Eliminating `X` bounds `r_h` by `2^((2*B*C)^2)`, with no bound on `u`.

For `2^16 ∣ a` the last prime requires at least eighteen consecutive
terms; reduction at the small primes forces `180 ∣ m-1`. This separates
the high-valuation count, the remaining order-prime bound, and the
non-doubling suppliers.

The residue sieve also appears as `residue_block` in the merged reduction
ending `H2.R1.H3.R1.H1.R2.H1.R1`. The factor-at-an-index argument is
related to `CunninghamGap.proper_factor` in the reduction ending
`H2.R1.H1.R1.H4.R1.H3.R1`. The binary square-root argument refines
the congruence from PR 52948.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R3_H3_R1

/-- If every nonzero residue `x` makes one of the indicated shifts vanish
modulo `q`, a chain of primes larger than `q` must start at `1` modulo `q`. -/
lemma forced_divisor {q b h : ℕ} (prime : q.Prime) (big : q < b)
    (long : q-2 ≤ h) (chain : ∀ i ≤ h, (2^i*(b-1)+1).Prime)
    (table : ∀ x : Fin q, x.val≠0 → ∃ i : Fin (q-1), (2^i.val*x.val+1)%q=0) :
    q ∣ b-1 := by
  by_contra avoid
  let x : Fin q := ⟨(b-1)%q,Nat.mod_lt _ prime.pos⟩
  obtain ⟨i,zero⟩ := table x (fun z => avoid (Nat.dvd_of_mod_eq_zero z))
  have limit := i.isLt
  have candidate := chain i.val (by omega)
  have congr : x.val ≡ b-1 [MOD q] := by simp [x,Nat.ModEq]
  have moved := (congr.mul_left (2^i.val)).add_right 1
  have div := (moved.dvd_iff dvd_rfl).mp (Nat.dvd_of_mod_eq_zero zero)
  have equal := (Nat.prime_dvd_prime_iff_eq prime candidate).mp div
  have bound := Nat.mul_le_mul_right (b-1) (Nat.one_le_two_pow (n := i.val))
  omega

set_option maxHeartbeats 1600000 in
/-- Eighteen consecutive primes on a doubling-minus-one chain with base
greater than 19 force `81510 | b-1`. -/
theorem eighteen {b : ℕ} (big : 19 < b) (odd : Odd b)
    (chain : ∀ i ≤ 17, (2^i*(b-1)+1).Prime) : 81510 ∣ b-1 := by
  have h2 : 2 ∣ b-1 := by obtain ⟨k,hk⟩ := odd; exact ⟨k,by omega⟩
  have h3 := forced_divisor (q := 3) (by decide) ((by decide : 3<19).trans big) (by decide) chain (by decide +kernel)
  have h5 := forced_divisor (q := 5) (by decide) ((by decide : 5<19).trans big) (by decide) chain (by decide +kernel)
  have h11 := forced_divisor (q := 11) (by decide) ((by decide : 11<19).trans big) (by decide) chain (by decide +kernel)
  have h13 := forced_divisor (q := 13) (by decide) ((by decide : 13<19).trans big) (by decide) chain (by decide +kernel)
  have h19 := forced_divisor (q := 19) (by decide) big (by decide) chain (by decide +kernel)
  have h6 := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2 h3
  have h30 := (by decide : Nat.Coprime 6 5).mul_dvd_of_dvd_of_dvd h6 h5
  have h330 := (by decide : Nat.Coprime 30 11).mul_dvd_of_dvd_of_dvd h30 h11
  have h4290 := (by decide : Nat.Coprime 330 13).mul_dvd_of_dvd_of_dvd h330 h13
  exact (by decide : Nat.Coprime 4290 19).mul_dvd_of_dvd_of_dvd h4290 h19

private theorem two_order {r t : ℕ} (pr : r.Prime) (h2 : r≠2) (y : ZMod r)
    (hy : y^(2^t) = -1) : 2^(t+1) ∣ r-1 := by
  let : Fact r.Prime := ⟨pr⟩
  let : Fact (2<r) := ⟨by have := pr.two_le; omega⟩
  have nonzero : y≠0 := by
    intro h
    rw [h,zero_pow (pow_ne_zero _ (by decide : (2:ℕ)≠0))] at hy
    exact neg_ne_zero.mpr one_ne_zero hy.symm
  have notOne : y^(2^t)≠1 := hy ▸ ZMod.neg_one_ne_one
  have full : y^(2^(t+1))=1 := by rw [pow_succ,pow_mul,hy]; norm_num
  have ord := orderOf_eq_prime_pow notOne full
  exact ord ▸ ZMod.orderOf_dvd_card_sub_one nonzero

/-- The extra factor of two comes from the fact that two is a square modulo
every possible prime `r`, since the order already forces `r ≡ 1 mod 8`. -/
theorem dyadic_divisor {r a t : ℕ} (pr : r.Prime) (h2 : r≠2) (large : 2≤t)
    (dyadic : 2^t ∣ a) (div : r ∣ 2^a+1) : 2^(t+2) ∣ r-1 := by
  let : Fact r.Prime := ⟨pr⟩
  obtain ⟨w,hw⟩ := dyadic
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr div
  push_cast at z
  have eq := eq_neg_of_add_eq_zero_left z
  have hpow : ((2 : ZMod r)^w)^(2^t)=-1 := by
    rwa [←pow_mul,Nat.mul_comm w,←hw]
  have first := two_order pr h2 _ hpow
  have eight : 8 ∣ r-1 := (pow_dvd_pow 2 (by omega : 3≤t+1)).trans first
  have r8 : r%8=1 := by have := pr.one_lt; omega
  obtain ⟨u,hu⟩ := (ZMod.exists_sq_eq_two_iff h2).mpr (Or.inl r8)
  have higher : (u^w)^(2^(t+1))=-1 := by
    rw [hu,←sq] at hpow
    rw [←pow_mul,←pow_mul] at hpow
    rw [←pow_mul,pow_succ]
    convert hpow using 2
    ring
  exact two_order pr h2 _ higher

private lemma difference {m : ℕ} (hm : 0 < m) : 2^m-2=2*(2^(m-1)-1) := by
  have step : (2 : ℕ)^m=2*2^(m-1) := by
    conv_lhs => rw [show m=(m-1)+1 by omega,pow_succ']
  have := Nat.one_le_two_pow (n := m-1)
  omega

private lemma order_from_difference {m q d : ℕ} (hm : 0 < m) (div : 2*q ∣ 2^m-2)
    (order : orderOf (2 : ZMod q)=d) : d∣m-1 := by
  rw [difference hm] at div
  have qdiv := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) div
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr qdiv
  push_cast [Nat.cast_sub (Nat.one_le_two_pow (n := m-1))] at z
  simpa only [order] using orderOf_dvd_of_pow_eq_one (sub_eq_zero.mp z)

private theorem small_order {q d : ℕ} (dpos : 0<d) (returns : (2 : ZMod q)^d=1)
    (first : ∀ i : Fin d, 0 < i.val → (2 : ZMod q)^i.val≠1) : orderOf (2 : ZMod q)=d :=
  (orderOf_eq_iff dpos).mpr ⟨returns,fun i hi => first ⟨i,hi⟩⟩

/-- Four consecutive prime terms already force `m = 1 mod 4`. -/
theorem short_sieve {m : ℕ} (hm : 3 ≤ m) (chain : ∀ i ≤ 3, (2^i*(2^m-2)+1).Prime) : 4 ∣ m-1 := by
  have pow : 8≤2^m := Nat.pow_le_pow_right (by decide : 0<2) hm
  have two : 2∣2^m := dvd_pow_self _ (by omega)
  have five := forced_divisor (q := 5) (b := 2^m-1) (h := 3)
    (by decide) (by omega) (by decide) (by simpa only [Nat.sub_sub] using chain) (by decide +kernel)
  change 5 ∣ 2^m-1-1 at five
  rw [Nat.sub_sub] at five
  have ten := (by decide : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd (by omega : 2∣2^m-2) five
  apply order_from_difference (q := 5) (by omega : 0 < m) ten
  exact small_order (by decide) (by decide +kernel) (by decide +kernel)

/-- Eighteen consecutive terms force `m = 1 mod 180`. -/
theorem chain_sieve {m : ℕ} (hm : 5 ≤ m) (chain : ∀ i ≤ 17, (2^i*(2^m-2)+1).Prime) : 180 ∣ m-1 := by
  have pow : 32≤2^m := Nat.pow_le_pow_right (by decide : 0<2) hm
  have big : 19<2^m-1 := by omega
  have two : 2∣2^m := dvd_pow_self _ (by omega)
  have odd : Odd (2^m-1) := Nat.odd_iff.mpr (by omega)
  have whole := eighteen big odd (by simpa only [Nat.sub_sub] using chain)
  change 2*40755 ∣ 2^m-1-1 at whole
  rw [Nat.sub_sub] at whole
  apply order_from_difference (by omega : 0 < m) whole
  exact small_order (by decide) (by decide +kernel) (by decide +kernel)

/-- The endpoint can be a factor of `2^a+1` only after at least `v₂(a)+1`
steps, since the preceding odd part has exactly one factor of two. -/
theorem seed_depth {m h a : ℕ} (hm : 2 ≤ m) (apos : 0<a) (four : 4∣a)
    (pr : (2^h*(2^m-2)+1).Prime) (hit : 2^h*(2^m-2)+1 ∣ 2^a+1) :
    a.factorization 2+1 ≤ h := by
  let r := 2^h*(2^m-2)+1
  have large : 4≤2^m := Nat.pow_le_pow_right (by decide : 0<2) hm
  have factor : r-1=2^(h+1)*(2^(m-1)-1) := by
    simp only [r,Nat.add_sub_cancel,pow_succ,difference (by omega : 0 < m)]
    ring
  have old : 2∣2^(m-1) := dvd_pow_self _ (by omega)
  have one : 1≤2^(m-1) := Nat.one_le_two_pow
  have tailOdd : ¬2∣2^(m-1)-1 := by omega
  have tailPos : 2^(m-1)-1 ≠ 0 := by omega
  have positive : 0<r-1 := by rw [factor]; positivity
  have r2 : r≠2 := by
    dsimp [r]
    have lower := Nat.mul_le_mul_right (2^m-2) (Nat.one_le_two_pow (n := h))
    omega
  have tLarge : 2≤a.factorization 2 := (Nat.prime_two.pow_dvd_iff_le_factorization apos.ne').mp four
  have order := dyadic_divisor pr r2 tLarge (Nat.ordProj_dvd a 2) hit
  have size := (Nat.prime_two.pow_dvd_iff_le_factorization positive.ne').mp order
  have valuation : (r-1).factorization 2 = h+1 := by
    rw [factor,Nat.factorization_mul (by positivity) tailPos,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd tailOdd,add_zero,Nat.factorization_pow_self Nat.prime_two]
  rw [valuation] at size
  omega

/-- If `2^16 | a`, any unsubdivided chain of these suppliers reaching the
binary component must start at a Mersenne exponent congruent to one modulo 180. -/
theorem seed_chain_restriction {m h a : ℕ} (hm : 5 ≤ m) (apos : 0<a) (dyadic : 2^16∣a)
    (chain : ∀ i≤h, (2^i*(2^m-2)+1).Prime) (hit : 2^h*(2^m-2)+1 ∣ 2^a+1) :
    180 ∣ m-1 := by
  have val := (Nat.prime_two.pow_dvd_iff_le_factorization apos.ne').mp dyadic
  have depth := seed_depth (by omega : 2 ≤ m) apos ((by decide : 4∣2^16).trans dyadic) (chain h le_rfl) hit
  exact chain_sieve hm (fun i hi => chain i (by omega))

/-- For every odd quotient `(m-1)/k`, the term of index `2*k-2` is divisible
by `2^k+1`. This need not itself be a prime. -/
theorem forced_factor {m k d : ℕ} (hk : 0 < k) (eq : m-1=k*d) (odd : Odd d) :
    2^k+1 ∣ 2^(2*k-2)*(2^m-2)+1 := by
  have dp := odd.pos
  have kp := Nat.mul_pos hk dp
  let f := 2^k+1
  have neg : (2 : ZMod f)^k=-1 := by
    have z := (ZMod.natCast_eq_zero_iff f f).mpr (dvd_refl f)
    change ((2^k+1 : ℕ) : ZMod f)=0 at z
    push_cast at z
    linear_combination z
  have mstep : m=(m-1)+1 := by omega
  have lower : 2 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ m)
  have base : (2 : ZMod f)^m=-2 := by
    conv_lhs => rw [mstep,eq,pow_succ,pow_mul,neg,odd.neg_one_pow]
    ring
  have full : (2 : ZMod f)^(2*k-2)*4=1 := by
    calc
      (2 : ZMod f)^(2*k-2)*4 = 2^(2*k-2+2) := by rw [pow_add]; norm_num
      _ = (2^k)^2 := by rw [←pow_mul,show 2*k-2+2=k*2 by omega]
      _ = 1 := by rw [neg]; norm_num
  apply (ZMod.natCast_eq_zero_iff _ f).mp
  push_cast [Nat.cast_sub lower]
  rw [base]
  linear_combination -full

/-- In a chain of primes, every odd quotient `(m-1)/k` imposes `h+2<2*k`.
In particular `k` can be taken to be just the power of two in `m-1`. -/
theorem depth {m k d h : ℕ} (hm : 3 ≤ m) (hk : 0 < k) (eq : m-1=k*d) (odd : Odd d)
    (chain : ∀ i ≤ h, (2^i*(2^m-2)+1).Prime) : h+2 < 2*k := by
  by_contra! long
  have p := chain (2*k-2) (by omega)
  have div := forced_factor hk eq odd
  have kd : k ≤ m-1 := by rw [eq]; exact Nat.le_mul_of_pos_right k odd.pos
  have small := Nat.pow_le_pow_right (by decide : 0 < 2) kd
  have big : 4 ≤ 2^(m-1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ m-1)
  have mstep : (2 : ℕ)^m=2*2^(m-1) := by
    conv_lhs => rw [show m=(m-1)+1 by omega,pow_succ']
  have ge := Nat.le_mul_of_pos_left (2^m-2) (pow_pos (by decide : 0 < 2) (2*k-2))
  have nonzero := Nat.one_le_two_pow (n := k)
  rcases (Nat.dvd_prime p).mp div with one | same <;> omega

/-- The order of `-2^b` divides the odd multiplier of the shift exponent
and the odd part of the predecessor of its prime divisor. -/
theorem signed_divisors {r b u j v : ℕ} (hr : r.Prime) (hu : Odd u) (shape : r-1 = 2^j*v)
    (hit : r ∣ 2^(b*u)+1) :
    let d := orderOf (-((2 : ZMod r)^b)); d ∣ u ∧ d ∣ v := by
  let : Fact r.Prime := ⟨hr⟩
  let x := -((2 : ZMod r)^b)
  have z : (2 : ZMod r)^(b*u)+1=0 := by simpa using (ZMod.natCast_eq_zero_iff _ r).mpr hit
  have ret : x^u=1 := by
    dsimp only [x]
    rw [hu.neg_pow,←pow_mul]
    linear_combination -z
  have du := orderOf_dvd_of_pow_eq_one ret
  have doOdd := Odd.of_dvd_nat hu du
  have u0 : u≠0 := by rintro rfl; exact (by decide : ¬Odd 0) hu
  have x0 : x≠0 := by intro eq; rw [eq,zero_pow u0] at ret; exact zero_ne_one ret
  have dr := ZMod.orderOf_dvd_card_sub_one x0
  rw [shape] at dr
  exact ⟨du,(doOdd.coprime_two_right.pow_right j).dvd_of_dvd_mul_left dr⟩

/-- Any odd multiple of this order gives another exponent hitting the same prime. -/
theorem signed_hit {r b g : ℕ} (odd : Odd g) (div : orderOf (-((2 : ZMod r)^b)) ∣ g) :
    r ∣ 2^(b*g)+1 := by
  have back := orderOf_dvd_iff_pow_eq_one.mp div
  rw [odd.neg_pow,←pow_mul] at back
  apply (ZMod.natCast_eq_zero_iff _ r).mp
  push_cast
  linear_combination -back

/-- The height actually attained by such a seed exponent. -/
theorem binary_height {m h v : ℕ} (hm : 3 ≤ m) (hit : 2^h*(2^m-2)+1 ∣ 2^v+1) : m+h ≤ v := by
  have pos : 4 ≤ 2^(m-1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ m-1)
  have step : (2 : ℕ)^m=2*2^(m-1) := by
    conv_lhs => rw [show m=(m-1)+1 by omega,pow_succ']
  have upper := Nat.le_of_dvd (Nat.succ_pos _) hit
  have lower : 2^(h+(m-1)) < 2^h*(2^m-2) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  have exponent : h+(m-1) < v := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  omega

/-- For any odd divisor of `2^e-1`, only primes occurring more often
than in `e` need to be bounded to give a fixed multiplier times `e`. -/
theorem smooth_dvd {P g e : ℕ} (odd : Odd g) (ep : 0 < e) (gd : g ∣ 2^e-1)
    (bounded : ∀ p ∈ g.primeFactors, e.factorization p < g.factorization p → p ≤ P) :
    g ∣ (2^(Nat.factorial (P+1))-1)*e := by
  let L := Nat.factorial (P+1)
  let C := 2^L-1
  have lp : 0 < L := Nat.factorial_pos _
  have lbig : 1 < (2 : ℕ)^L := one_lt_pow₀ (by decide) lp.ne'
  have ebig : 1 < (2 : ℕ)^e := one_lt_pow₀ (by decide) ep.ne'
  have cp : 0 < C := by dsimp [C]; omega
  have gp : 0 < g := odd.pos
  change g ∣ C*e
  apply (Nat.factorization_le_iff_dvd gp.ne' (Nat.mul_pos cp ep).ne').mp
  intro p
  by_cases excess : e.factorization p < g.factorization p
  · have nz : g.factorization p≠0 := by omega
    have mem : p ∈ g.primeFactors := by simpa only [←Nat.support_factorization,Finsupp.mem_support_iff] using nz
    have pr := Nat.prime_of_mem_primeFactors mem
    let : Fact p.Prime := ⟨pr⟩
    have pg := Nat.dvd_of_mem_primeFactors mem
    have po := Odd.of_dvd_nat odd pg
    have p2 : p≠2 := by rintro rfl; exact (by decide : ¬Odd 2) po
    have notTwo : ¬p ∣ 2 := fun d => p2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp d)
    have pC : p ∣ C := by
      have range := bounded p mem excess
      have pd : p-1 ∣ L := Nat.dvd_factorial (by have := pr.two_le; omega) (by omega)
      have ret := ZMod.pow_card_sub_one_eq_one (p := p) (a := (2 : ZMod p))
        (by intro z; exact notTwo ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using z)))
      apply (ZMod.natCast_eq_zero_iff _ p).mp
      dsimp only [C]
      push_cast [Nat.cast_sub lbig.le]
      obtain ⟨w,hw⟩ := pd
      rw [hw,pow_mul,ret,one_pow,sub_self]
    have lift := padicValNat.pow_sub_pow po lbig pC
      (fun d => notTwo (pr.dvd_of_dvd_pow d)) ep.ne'
    rw [one_pow] at lift
    have huge : 0 < (2^L)^e-1 := by have := one_lt_pow₀ lbig ep.ne'; omega
    have gdiv : g ∣ (2^L)^e-1 := by
      rw [←pow_mul,Nat.mul_comm]
      exact gd.trans (Nat.pow_sub_one_dvd_pow_sub_one _ (dvd_mul_right e L))
    have bound := (Nat.factorization_le_iff_dvd gp.ne' huge.ne').mpr gdiv p
    rw [Nat.factorization_mul cp.ne' ep.ne',Finsupp.add_apply]
    simpa only [C,Nat.factorization_def _ pr,lift] using bound
  · rw [Nat.factorization_mul cp.ne' ep.ne',Finsupp.add_apply]
    omega

/-- Eliminating `X` between `A*X=A-1` and `X^E=1` gives a nonzero
integer divisible by the modulus. -/
private theorem eliminate {r A E : ℕ} (ha : 0 < A) (he : 0 < E) (X : ZMod r)
    (lin : (A : ZMod r)*X=(A-1 : ℕ)) (period : X^E=1) : r ≤ A^E := by
  have strict : (A-1)^E < A^E := Nat.pow_lt_pow_left (by omega) he.ne'
  have div : r ∣ A^E-(A-1)^E := by
    apply (ZMod.natCast_eq_zero_iff _ r).mp
    push_cast [Nat.cast_sub strict.le]
    apply sub_eq_zero.mpr
    have eq := congrArg (fun t : ZMod r => t^E) lin
    simpa only [mul_pow,period,mul_one,Nat.cast_sub (by omega : 1 ≤ A),Nat.cast_one] using eq
  exact (Nat.le_of_dvd (Nat.sub_pos_of_lt strict) div).trans (Nat.sub_le ..)

/-- Bound `b` and just those primes occurring more often in the order of
`-2^b` than in `m-1`. There are then only finitely many endpoints, independently
of `u`, the chain length, and every other prime factor of the order. -/
theorem uniform {B P m h b u : ℕ} (hm : 3 ≤ m) (bp : 0 < b) (bb : b ≤ B) (uo : Odd u)
    (chain : ∀ i ≤ h, (2^i*(2^m-2)+1).Prime) (hit : 2^h*(2^m-2)+1 ∣ 2^(b*u)+1)
    (bounded : let g := orderOf (-((2 : ZMod (2^h*(2^m-2)+1))^b))
               ∀ p ∈ g.primeFactors, (m-1).factorization p < g.factorization p → p ≤ P) :
    let C := 2^(Nat.factorial (P+1))-1
    2^h*(2^m-2)+1 ≤ 2^((2*(B*C))^2) := by
  let C := 2^(Nat.factorial (P+1))-1
  let e := m-1
  let k := ordProj[2] e
  let d := ordCompl[2] e
  let r := 2^h*(2^m-2)+1
  let g := orderOf (-((2 : ZMod r)^b))
  let A := 2^(h+1)
  let E := 2*b*C
  have ep : 0 < e := by dsimp [e]; omega
  have cp : 0 < C := by
    have big : 1 < (2 : ℕ)^(Nat.factorial (P+1)) := one_lt_pow₀ (by decide) (Nat.factorial_pos _).ne'
    dsimp [C]; omega
  have kp : 0 < k := Nat.ordProj_pos e 2
  have eq : k*d=e := Nat.ordProj_mul_ordCompl_eq_self e 2
  have odd : Odd d := (Nat.coprime_ordCompl Nat.prime_two ep.ne').odd_of_left
  have shape : r-1=2^(h+1)*(2^e-1) := by
    have step : (2 : ℕ)^m=2*2^e := by
      dsimp [e]; conv_lhs => rw [show m=(m-1)+1 by omega,pow_succ']
    have pos := Nat.one_le_two_pow (n := e)
    have diff : 2^m-2=2*(2^e-1) := by omega
    simp only [r,Nat.add_sub_cancel,diff,pow_succ,mul_assoc]
  obtain ⟨gu,gv⟩ := signed_divisors (chain h le_rfl) uo shape hit
  have go : Odd g := Odd.of_dvd_nat uo gu
  have div : g ∣ C*e := smooth_dvd go ep gv bounded
  have gd : g ∣ C*d := by
    have cop : g.Coprime k := go.coprime_two_right.pow_right _
    apply cop.dvd_of_dvd_mul_left
    convert div using 1
    rw [←eq]
    ring
  have hitSmall : r ∣ 2^(b*g)+1 := signed_hit go (dvd_refl g)
  have height := binary_height hm hitSmall
  have small := Nat.le_of_dvd (Nat.mul_pos cp odd.pos) gd
  have kd : k*d ≤ (B*C)*d := calc
    k*d = e := eq
    _ ≤ m+h := by dsimp [e]; omega
    _ ≤ b*g := height
    _ ≤ B*(C*d) := Nat.mul_le_mul bb small
    _ = (B*C)*d := (Nat.mul_assoc ..).symm
  have kbound := Nat.le_of_mul_le_mul_right kd odd.pos
  have limit := depth hm kp eq.symm odd chain
  have hb : h+1 ≤ 2*(B*C) := by omega
  have epos : 0 < E := Nat.mul_pos (Nat.mul_pos (by decide) bp) cp
  have eb : E ≤ 2*(B*C) := by dsimp [E]; rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right C bb)
  let X := (2 : ZMod r)^e
  have lin : (A : ZMod r)*X=(A-1 : ℕ) := by
    have mstep : (2 : ℕ)^m=2*2^e := by
      dsimp [e]; conv_lhs => rw [show m=(m-1)+1 by omega,pow_succ']
    have power := Nat.one_le_two_pow (n := e)
    have two : 2 ≤ 2^m := by omega
    have z : (2 : ZMod r)^h*(2^m-2)+1=0 := by
      have z0 := (ZMod.natCast_eq_zero_iff r r).mpr (dvd_refl r)
      change ((2^h*(2^m-2)+1 : ℕ) : ZMod r)=0 at z0
      push_cast [Nat.cast_sub two] at z0
      exact z0
    have step := congrArg (Nat.cast : ℕ → ZMod r) mstep
    push_cast at step
    rw [step] at z
    dsimp only [A,X]
    push_cast [Nat.cast_sub (Nat.one_le_two_pow (n := h+1))]
    rw [pow_succ]
    linear_combination z
  have period : X^E=1 := by
    have z : (2 : ZMod r)^(b*g)=-1 := by
      have hz : (2 : ZMod r)^(b*g)+1=0 := by simpa using (ZMod.natCast_eq_zero_iff _ r).mpr hitSmall
      linear_combination hz
    obtain ⟨w,hw⟩ := div
    have exp : e*E=((b*g)*2)*w := by
      calc e*E = (2*b)*(C*e) := by dsimp only [E]; ring
           _ = ((b*g)*2)*w := by rw [hw]; ring
    dsimp only [X]
    rw [←pow_mul,exp,pow_mul,pow_mul,z]
    norm_num
  have bound := eliminate (by dsimp [A]; positivity) epos X lin period
  change r ≤ 2^((2*(B*C))^2)
  refine bound.trans ?_
  dsimp only [A]
  rw [←pow_mul,pow_two (2*(B*C))]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul hb eb)

/-- The first absent term occurs no later than `m`, when the term is exactly
`(2^m-1)^2`. At the last present term `u`, either the binary shift supplies
`u` or some other prime supplies it with multiplier at least four. -/
theorem endpoint {S : Finset ℕ} {a c m : ℕ} (large : 3 ≤ m)
    (mem : 2^m-1 ∈ S) (away : c+1 < 2^m-1) (primes : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (sources : ∀ p ∈ S, c+1 < p → p ∣ 2^a+1 ∨ ∃ y ∈ S, p ∣ 1+y) :
    ∃ h < m, (∀ i ≤ h, 2^i*(2^m-2)+1 ∈ S) ∧
      2^(h+1)*(2^m-2)+1 ∉ S ∧
      (let u := 2^h*(2^m-2)+1; u ∣ 2^a+1 ∨
        (¬u ∣ 2^a+1) ∧ ∃ y ∈ S, u ∣ 1+y ∧ 4*u ≤ 1+y) := by
  classical
  let C (i : ℕ) := 2^i*(2^m-2)+1
  have pow : 8≤2^m := Nat.pow_le_pow_right (by decide : 0<2) large
  have C0 : C 0=2^m-1 := by simp only [C,pow_zero,one_mul]; omega
  have square : C m=(2^m-1)^2 := by
    dsimp only [C]
    zify [show 1≤2^m by omega,show 2≤2^m by omega]
    ring
  obtain ⟨basePrime,_⟩ := primes _ mem
  have miss : C m∉S := by
    intro hm
    have h := (primes _ hm).1
    rw [square] at h
    have eq := (Nat.prime_dvd_prime_iff_eq basePrime h).mp (dvd_pow_self (2^m-1) (by decide : 2≠0))
    have grow : 2^m-1 < (2^m-1)^2 := by
      simpa only [pow_two,mul_one] using Nat.mul_lt_mul_of_pos_left
        (by omega : 1<2^m-1) (by omega : 0<2^m-1)
    exact grow.ne eq
  have absent : ∃ i, C i∉S := ⟨m,miss⟩
  let j := Nat.find absent
  have first : C j∉S := Nat.find_spec absent
  have le : j ≤ m := Nat.find_min' absent miss
  have positive : 0<j := by
    by_contra! zero
    have : j=0 := by omega
    exact first (by rwa [this,C0])
  let h := j-1
  have hj : h+1=j := by dsimp [h]; omega
  have chain (i : ℕ) (hi : i≤h) : C i∈S := by
    by_contra bad
    have before : j ≤ i := Nat.find_min' absent bad
    omega
  have hm := chain h le_rfl
  have missing : C (h+1)∉S := by rwa [hj]
  have lower := Nat.mul_le_mul_right (2^m-2) (Nat.one_le_two_pow (n := h))
  have high : c+1<C h := by dsimp [C]; omega
  refine ⟨h,by omega,chain,missing,?_⟩
  change C h ∣ 2^a+1 ∨ (¬C h ∣ 2^a+1) ∧ ∃ y ∈ S, C h ∣ 1+y ∧ 4*C h ≤ 1+y
  by_cases hit : C h ∣ 2^a+1
  · exact Or.inl hit
  · obtain ⟨y,ym,qdiv⟩ := (sources _ hm high).resolve_left hit
    refine Or.inr ⟨hit,y,ym,qdiv,?_⟩
    obtain ⟨k,hk⟩ := qdiv
    have yo := (primes y ym).1.odd_of_ne_two (primes y ym).2
    have ho := (primes _ hm).1.odd_of_ne_two (primes _ hm).2
    have even : Even k := ((Nat.even_mul.mp (hk ▸ (by decide : Odd 1).add_odd yo))).resolve_left
      (Nat.not_even_iff_odd.mpr ho)
    have k2 : k≠2 := by
      intro eq
      rw [eq] at hk
      have double : C (h+1)+1=C h*2 := by simp only [C,pow_succ]; ring
      exact missing (show C (h+1)∈S by rwa [show C (h+1)=y by omega])
    have kpos : k≠0 := by intro eq; rw [eq,mul_zero] at hk; omega
    rw [Nat.even_iff] at even
    rw [hk,mul_comm 4]
    exact Nat.mul_le_mul_left _ (by omega : 4≤k)

/-- In the high binary valuation case, count only seed primes with a
single block of ones in their predecessor, after the depth and residue sieves. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card →
    (¬ (¬7 ∣ c ∧ ¬13 ∣ c ∧ 91 ∣ ∏ p ∈ c.primeFactors, (1+p^c.factorization p))) →
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
      ∀ T ⊆ S, (∀ r ∈ T, 2^16 ∣ a ∧ r ∣ 2^a+1 ∧ ∃ m h : ℕ,
        5 ≤ m ∧ (2^m-1).Prime ∧ c+1 < 2^m-1 ∧ 180 ∣ m-1 ∧ a.factorization 2 < h ∧
        h < m ∧ h+2 < 2*ordProj[2] (m-1) ∧ r=2^h*(2^m-2)+1 ∧
        (∀ i ≤ h, 2^i*(2^m-2)+1 ∈ S) ∧ 2^(h+1)*(2^m-2)+1 ∉ S) → T.card ≤ K

/-- For the other seed endings, bound only those primes whose multiplicity
in the order of `-2^b` exceeds their multiplicity in `m-1`, where `b` is
the power of two in the binary exponent. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card →
    (¬ (¬7 ∣ c ∧ ¬13 ∣ c ∧ 91 ∣ ∏ p ∈ c.primeFactors, (1+p^c.factorization p))) →
    ∃ P : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
      ¬2^16 ∣ a → ∀ m h : ℕ, 5 ≤ m → c+1 < 2^m-1 →
        (∀ i ≤ h, 2^i*(2^m-2)+1 ∈ S) → 2^(h+1)*(2^m-2)+1 ∉ S →
        2^h*(2^m-2)+1 ∣ 2^a+1 →
        let r := 2^h*(2^m-2)+1
        let g := orderOf (-((2 : ZMod r)^(ordProj[2] a)))
        ∀ p ∈ g.primeFactors, (m-1).factorization p < g.factorization p → p ≤ P

/-- Count distinct primes at a break in the doubling rule that are supplied
by a larger shift with multiplier at least four. The primes are recognized
by their binary shape and by the explicit Fermat-factor gap. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card →
    (¬ (¬7 ∣ c ∧ ¬13 ∣ c ∧ 91 ∣ ∏ p ∈ c.primeFactors, (1+p^c.factorization p))) →
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
      ∀ T ⊆ S, (∀ r ∈ T, (¬r ∣ 2^a+1) ∧ (∃ y ∈ S, r ∣ 1+y ∧ 4*r ≤ 1+y) ∧
        ∃ m h : ℕ, 5 ≤ m ∧ (2^m-1).Prime ∧ c+1 < 2^m-1 ∧
          h < m ∧ h+2 < 2*ordProj[2] (m-1) ∧ (3 ≤ h → 4 ∣ m-1) ∧ r=2^h*(2^m-2)+1 ∧
          (∀ i ≤ h, 2^i*(2^m-2)+1 ∈ S) ∧ 2^(h+1)*(2^m-2)+1 ∉ S) → T.card ≤ K

/-- The odd part of a chain prime minus one recovers its starting
Mersenne prime, regardless of its depth. -/
private theorem read_root {m : ℕ} (hm : 2 ≤ m) (h : ℕ) :
    2*ordCompl[2] ((2^h*(2^m-2)+1)-1)+1=2^m-1 := by
  have step : (2 : ℕ)^m=2*2^(m-1) := by
    conv_lhs => rw [show m=(m-1)+1 by omega,pow_succ']
  have pos := Nat.one_le_two_pow (n := m-1)
  have even : 2 ∣ 2^(m-1) := dvd_pow_self _ (by omega)
  have diff : 2^m-2=2*(2^(m-1)-1) := by omega
  rw [Nat.add_sub_cancel,diff,←mul_assoc,←pow_succ,
    Nat.ordCompl_pow_mul_of_not_dvd h.succ Nat.prime_two (by omega)]
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R3.H3 := by
  classical
  intro highHits commonPrimes breaks c odd repeated core survive
  obtain ⟨K,highBound⟩ := highHits c odd repeated core survive
  obtain ⟨P,primeBound⟩ := commonPrimes c odd repeated core survive
  obtain ⟨J,breakBound⟩ := breaks c odd repeated core survive
  let C := 2^(Nat.factorial (P+1))-1
  let seedLimit := 2^((2*((2^15)*C))^2)
  let small := c+17+seedLimit
  have csmall : c+1 ≤ small := (Nat.add_le_add_left (by decide : 1 ≤ 17) c).trans (Nat.le_add_right ..)
  have ssmall : 16 ≤ small := (by decide : 16 ≤ 17).trans ((Nat.le_add_left 17 c).trans (Nat.le_add_right ..))
  have seedSmall : seedLimit ≤ small := Nat.le_add_left ..
  refine ⟨(small+1)+K+J,?_⟩
  intro a S b u MF ha hcard hsub primes balance _tri sources
  let decode (r : ℕ) := 2*ordCompl[2] (r-1)+1
  let High (r : ℕ) := 2^16 ∣ a ∧ r ∣ 2^a+1 ∧ ∃ m h : ℕ,
    5 ≤ m ∧ (2^m-1).Prime ∧ c+1 < 2^m-1 ∧ 180 ∣ m-1 ∧ a.factorization 2 < h ∧
    h < m ∧ h+2 < 2*ordProj[2] (m-1) ∧ r=2^h*(2^m-2)+1 ∧
    (∀ i ≤ h, 2^i*(2^m-2)+1 ∈ S) ∧ 2^(h+1)*(2^m-2)+1 ∉ S
  let Broken (r : ℕ) := (¬r ∣ 2^a+1) ∧ (∃ y ∈ S, r ∣ 1+y ∧ 4*r ≤ 1+y) ∧
    ∃ m h : ℕ, 5 ≤ m ∧ (2^m-1).Prime ∧ c+1 < 2^m-1 ∧
      h < m ∧ h+2 < 2*ordProj[2] (m-1) ∧ (3 ≤ h → 4 ∣ m-1) ∧ r=2^h*(2^m-2)+1 ∧
      (∀ i ≤ h, 2^i*(2^m-2)+1 ∈ S) ∧ 2^(h+1)*(2^m-2)+1 ∉ S
  let A := S.filter High
  let D := S.filter Broken
  have sizeA : A.card ≤ K := highBound a S ha hcard hsub primes balance A
    (Finset.filter_subset ..) (fun _ hr => (Finset.mem_filter.mp hr).2)
  have sizeD : D.card ≤ J := breakBound a S ha hcard hsub primes balance D
    (Finset.filter_subset ..) (fun _ hr => (Finset.mem_filter.mp hr).2)
  have primeOdd (p : ℕ) (hp : p ∈ S) : p.Prime ∧ p≠2 :=
    ⟨(primes p hp).1,by have := (Finset.mem_Icc.mp (hsub hp)).1; omega⟩
  have cover : MF ⊆ (Finset.range (small+1) ∪ A.image decode) ∪ D.image decode := by
    intro t ht
    obtain ⟨tm,mersenne⟩ := Finset.mem_filter.mp ht
    by_cases short : t ≤ small
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_range.mpr (by omega)))
    let m := (1+t).factorization 2
    have form := Nat.ordProj_mul_ordCompl_eq_self (1+t) 2
    rw [mersenne,mul_one] at form
    change 2^m=1+t at form
    have root : 2^m-1=t := by rw [form]; omega
    have large := Nat.lt_of_not_ge short
    have away : c+1 < 2^m-1 := by rw [root]; exact csmall.trans_lt large
    have hm : 5 ≤ m := by
      by_contra! low
      have pow := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : m ≤ 4)
      have tLarge := ssmall.trans_lt large
      omega
    have basePrime : (2^m-1).Prime := root ▸ (primes _ tm).1
    obtain ⟨h,length,path,absent,exit⟩ := endpoint (a := a) (by omega : 3 ≤ m)
      (root ▸ tm) away primeOdd sources
    let r := 2^h*(2^m-2)+1
    have rm : r ∈ S := path h le_rfl
    have pathPrime (i : ℕ) (hi : i ≤ h) := (primes _ (path i hi)).1
    have ep : m-1≠0 := by omega
    have gap := depth (by omega : 3 ≤ m) (Nat.ordProj_pos (m-1) 2)
      (Nat.ordProj_mul_ordCompl_eq_self (m-1) 2).symm
      (Nat.coprime_ordCompl Nat.prime_two ep).odd_of_left pathPrime
    have readout : decode r=t := (read_root (by omega : 2 ≤ m) h).trans root
    rcases exit with hit | supplier
    · by_cases high : 2^16 ∣ a
      · have depth := seed_depth (by omega : 2 ≤ m) (by omega : 0 < a)
          ((by decide : 4 ∣ 2^16).trans high) (pathPrime h le_rfl) hit
        have res := seed_chain_restriction hm (by omega) high pathPrime hit
        have good : High r := ⟨high,hit,m,h,hm,basePrime,away,res,by omega,length,gap,rfl,path,absent⟩
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr ⟨rm,good⟩,readout⟩))
      · have bound := primeBound a S ha hcard hsub primes balance high m h hm away path absent hit
        have val : a.factorization 2 ≤ 15 := by
          by_contra! tooLarge
          exact high ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega : a≠0)).mpr tooLarge)
        let w := ordCompl[2] a
        have split : 2^(a.factorization 2)*w=a := Nat.ordProj_mul_ordCompl_eq_self a 2
        have reducedHit : r ∣ 2^(2^(a.factorization 2)*w)+1 := by rwa [split]
        have cap : r ≤ seedLimit := uniform (by omega : 3 ≤ m)
          (pow_pos (by decide : 0 < 2) _) (Nat.pow_le_pow_right (by decide) val)
          (Nat.coprime_ordCompl Nat.prime_two (by omega : a≠0)).odd_of_left pathPrime
          reducedHit bound
        have ge := Nat.le_mul_of_pos_left (2^m-2) (pow_pos (by decide : 0 < 2) h)
        have tr : t ≤ r := by dsimp only [r]; omega
        exact (short (tr.trans (cap.trans seedSmall))).elim
    · obtain ⟨notSeed,other⟩ := supplier
      have sieve (enough : 3 ≤ h) := short_sieve (by omega : 3 ≤ m)
        (fun i hi => pathPrime i (hi.trans enough))
      have good : Broken r := ⟨notSeed,other,m,h,hm,basePrime,away,length,gap,sieve,rfl,path,absent⟩
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr ⟨rm,good⟩,readout⟩)
  have total := (Finset.card_le_card cover).trans (Finset.card_union_le ..)
  have left := Finset.card_union_le (Finset.range (small+1)) (A.image decode)
  have imA : (A.image decode).card ≤ A.card := Finset.card_image_le
  have imD : (D.image decode).card ≤ D.card := Finset.card_image_le
  rw [Finset.card_range] at left
  change MF.card ≤ (small+1)+K+J
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R3_H3_R1
