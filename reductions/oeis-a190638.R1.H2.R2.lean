import OMAReductions.R_oeis_a190638_R1

-- Reduction oeis-a190638.R1.H2.R2 of step oeis-a190638.R1.H2
-- Credit: @winsid96

namespace OMA.R_oeis_a190638_R1_H2_R2

/-!
Let m = 2n-1, b = nm and p be the least prime factor of n.
In the exceptional case n ≡ 1 mod 3, each prime q of m forces a
prime common to b and q-1. For the least q this comes from n.
The complementary factor s=m/q is then −1 modulo that prime.
If s is prime, its own dependency either comes from q or from
a second prime r of n. The two cases give the cubic gap n > 4p³.

Taking P to be the largest prime factor of m and c=m/P, the
order of −2 modulo P divides gcd(b,c(c+1)). Thus for each c
there are only finitely many possible P. The remaining tasks are
exclusions among these candidates, split according to primality of c.
A candidate must be eliminated at some prime power p^k dividing n.
Putting a=n/p reduces its exponent to gcd(p−1,(a−1)(2a+1)).
For composite c we can sieve at each successive prime factor of m.
-/

open OMA.S_oeis_a190638

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/526e1ee46e72af7d5d079a5d09002dd2937d9028/reductions/oeis-a190638.R2.lean (via LTS Wiki)
-- Refinement of the gcd argument of R2, now applied at *each* prime
-- of m. If no prime divides both b and q-1 then 4 = 1 modulo q.
lemma dependency {n m q : ℕ} (hm : m % 2 = 1) (h3 : m % 3 = 1)
    (hpow : (2 : ZMod m)^(n*m) = -1) (hq : q.Prime) (hqm : q ∣ m) :
    ∃ l : ℕ, l.Prime ∧ l ∣ n*m ∧ l ∣ q-1 := by
  have hfact : Fact q.Prime := ⟨hq⟩
  -- q is odd
  have hq2 : q ≠ 2 := by
    rintro rfl
    omega
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  -- 2^b = -1 in ZMod q
  have hpowq : (2 : ZMod q) ^ (n * m) = -1 := by
    have h := congrArg (ZMod.castHom hqm (ZMod q)) hpow
    rw [map_pow, map_neg, map_one] at h
    have h2 : (ZMod.castHom hqm (ZMod q)) (2 : ZMod m) = 2 := map_ofNat _ 2
    rwa [h2] at h
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h0
    have h0' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at h0'
    have := Nat.le_of_dvd (by norm_num) h0'
    omega
  have hf : (2 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  have hsq : (2 : ZMod q) ^ (2 * (n * m)) = 1 := by
    rw [mul_comm, pow_mul, hpowq]; norm_num
  by_cases hg : Nat.gcd (n*m) (q-1) = 1
  · exfalso
    have hcop : Nat.Coprime (n*m) (q-1) := hg
    have hg2 : Nat.gcd (2 * (n * m)) (q - 1) ∣ 2 := by
      rw [Nat.Coprime.gcd_mul_right_cancel 2 hcop]
      exact Nat.gcd_dvd_left _ _
    have hgpow : (2 : ZMod q) ^ Nat.gcd (2 * (n * m)) (q - 1) = 1 :=
      pow_gcd_eq_one.mpr ⟨hsq, hf⟩
    have h4one : (2 : ZMod q) ^ 2 = 1 := by
      obtain ⟨c, hc⟩ := hg2
      rw [hc, pow_mul, hgpow, one_pow]
    have h3zero : ((3 : ℕ) : ZMod q) = 0 := by
      have : (2 : ZMod q) ^ 2 - 1 = 0 := by rw [h4one]; ring
      push_cast
      linear_combination this
    rw [ZMod.natCast_eq_zero_iff] at h3zero
    have hq3' : q = 3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3zero
    rw [hq3'] at hqm
    omega
  · obtain ⟨l,hl,ht⟩ := Nat.exists_prime_and_dvd hg
    exact ⟨l,hl,ht.trans (Nat.gcd_dvd_left _ _),ht.trans (Nat.gcd_dvd_right _ _)⟩

-- The divisor l of q-1 also divides the complementary factor plus one.
lemma cross {n q s l : ℕ} (hm : q*s+1=2*n) (hln : l ∣ n) (hlq : l ∣ q-1) (hq : 0 < q) :
    l ∣ s+1 := by
  have h := Nat.dvd_sub (dvd_mul_of_dvd_right hln 2) (dvd_mul_of_dvd_left hlq s)
  rw [Nat.sub_mul,one_mul] at h
  have : s ≤ q*s := by nlinarith
  rwa [show 2*n - (q*s-s) = s+1 by omega] at h

lemma odd_divisor {n p : ℕ} (hn : n%2=1) (hp : p ∣ n) : p%2=1 := by
  by_contra h
  have hd : 2 ∣ p := by omega
  have := hd.trans hp
  omega

lemma doubled {l t : ℕ} (ho : l%2=1) (hd : l ∣ t) (he : 2 ∣ t) : 2*l ∣ t := by
  exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).mul_dvd_of_dvd_of_dvd he hd

lemma next_size {l q : ℕ} (hl : l%2=1) (hq : q%2=1) (hg : 1 < q)
    (hd : l ∣ q-1) : 2*l+1 ≤ q := by
  have := Nat.le_of_dvd (by omega : 0 < q-1) (doubled hl hd (by omega))
  omega

-- If l and r are different primes, they contribute a product to q+s.
lemma sum_bound {p q s l r : ℕ} (hl : l.Prime) (hr : r.Prime)
    (lop : l%2=1) (rop : r%2=1) (hp : p ≤ l) (hp' : p ≤ r)
    (hoq : q%2=1) (hos : s%2=1)
    (hlq : l ∣ q-1) (hls : l ∣ s+1) (hrq : r ∣ q+1) (hrs : r ∣ s-1)
    (hne : l ≠ r) : 2*l*r ≤ q+s ∧ p*(p+2) ≤ l*r := by
  have hld : l ∣ q+s := by
    have h := dvd_add hlq hls
    rwa [show q-1+(s+1)=q+s by omega] at h
  have hrd : r ∣ q+s := by
    have h := dvd_add hrq hrs
    rwa [show q+1+(s-1)=q+s by omega] at h
  have hcop : Nat.Coprime (2*l) r :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).mul_left
      ((Nat.coprime_primes hl hr).mpr hne)
  have hm := hcop.mul_dvd_of_dvd_of_dvd (doubled lop hld (by omega)) hrd
  refine ⟨Nat.le_of_dvd (by omega) hm,?_⟩
  rcases lt_or_gt_of_ne hne with h|h
  · exact Nat.mul_le_mul hp (by omega)
  · rw [mul_comm l r]
    exact Nat.mul_le_mul hp' (by omega)

lemma twice_or_more {a t : ℕ} (ht : 0 < t) (hd : a ∣ t)
    (h : t < 2*a) : t = a := by
  obtain ⟨k,hk⟩ := hd
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk; omega
  have hk1 : k < 2 := by
    by_contra! hn
    have := Nat.mul_le_mul_left a hn
    nlinarith
  rw [hk,show k = 1 by omega,mul_one]

lemma product_bound {x q s : ℕ} (a : x ≤ q) (b : x ≤ s) :
    x*(q+s) ≤ q*s+x*x := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le a
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le b
  nlinarith [Nat.zero_le (u*v)]

-- Two different prime divisors of n arising from q and s.
lemma two_sources {n p q s l r : ℕ} (hp : 5 ≤ p) (hqs : q ≤ s)
    (hm : q*s+1 = 2*n) (hq : 1 < q)
    (hl : l.Prime) (hr : r.Prime) (lop : l%2=1) (rop : r%2=1)
    (hpl : p ≤ l) (hpr : p ≤ r) (hoq : q%2=1) (hos : s%2=1)
    (hlq : l ∣ q-1) (hls : l ∣ s+1) (hrq : r ∣ q+1) (hrs : r ∣ s-1) :
    4*p^3 < n := by
  have hne : l ≠ r := by
    rintro rfl
    have h : l ∣ 2 := by
      have hx := Nat.dvd_sub hrq hlq
      rwa [show q+1-(q-1)=2 by omega] at hx
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega
  obtain ⟨hprod,hord⟩ := sum_bound hl hr lop rop hpl hpr hoq hos hlq hls hrq hrs hne
  by_cases big : 4*p ≤ q
  · rw [mul_assoc 2 l r] at hprod
    have h1 := Nat.mul_le_mul_left (4*p) (show 2*(p*(p+2)) ≤ q+s by omega)
    have h2 := product_bound big (show 4*p ≤ s by omega)
    nlinarith
  have eq := twice_or_more (a:=2*l) (by omega : 0 < q-1)
    (doubled lop hlq (by omega)) (by omega)
  have hdiv : r ∣ l+1 := by
    have h := doubled rop hrq (by omega)
    rw [show q+1 = 2*(l+1) by omega] at h
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h
  have low := Nat.le_of_dvd (by omega : 0 < l+1) (doubled rop hdiv (by omega))
  have hsum : 2*((2*p-1)*p) ≤ q+s :=
    le_trans (by rw [← mul_assoc]; exact Nat.mul_le_mul (by omega) hpr) hprod
  have hs : 2*(2*p*p) ≤ q+s+2*p := by
    rw [Nat.sub_mul,one_mul] at hsum
    have : p ≤ 2*p*p := by nlinarith
    omega
  have h1 := Nat.mul_le_mul_left (3*p) hs
  have h2 := Nat.mul_le_mul_left (p*p) hp
  have h3 := product_bound (by omega : 3*p ≤ q) (by omega : 3*p ≤ s)
  nlinarith

-- Here the prime supplied for s by the order argument is q itself.
-- Write s = 2qu+1. Since q ≡ 1 and s ≡ -1 modulo l, l divides u+1.
lemma chained {n p q s l : ℕ} (hp : 5 ≤ p) (hn : n%2=1)
    (hm : q*s+1 = 2*n) (hq : 1 < q)
    (lop : l%2=1) (hpl : p ≤ l) (hoq : q%2=1) (hos : s%2=1)
    (hlq : l ∣ q-1) (hls : l ∣ s+1) (hqs : q ∣ s-1) :
    4*p^3 < n := by
  obtain ⟨u,hu⟩ := doubled hoq hqs (by omega)
  have su : s = 2*q*u+1 := by omega
  have s' : s = 2*(q*u)+1 := by rw [su,mul_assoc]
  have hlu : l ∣ u+1 := by
    have h1 := doubled lop hls (by omega)
    have h2 := mul_dvd_mul_left 2 (dvd_mul_of_dvd_left hlq u)
    have h3 := Nat.dvd_sub h1 h2
    rw [Nat.sub_mul,one_mul] at h3
    have h4 : u ≤ q*u := by nlinarith
    rw [show s+1-2*(q*u-u) = 2*(u+1) by omega] at h3
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h3
  have hlow := Nat.le_of_dvd (Nat.succ_pos u) hlu
  by_cases big : 4*p ≤ q
  · have h := Nat.mul_le_mul (show p ≤ 2*u by omega) (Nat.mul_le_mul big big)
    rw [su] at hm
    nlinarith
  have eq := twice_or_more (a:=2*l) (by omega : 0 < q-1)
    (doubled lop hlq (by omega)) (by omega)
  have hq4 : q%4=3 := by omega
  have hs4 : s%4=3 := by
    have h : q*s%4=1 := by omega
    rw [Nat.mul_mod,hq4] at h
    omega
  have hu2 : 2 ∣ u+1 := by
    by_contra h
    obtain ⟨k,hk⟩ : 2 ∣ u := by omega
    rw [hk] at s'
    have : s = 4*(q*k)+1 := by rw [s']; ring
    omega
  have hupp := Nat.le_of_dvd (Nat.succ_pos u) (doubled lop hlu hu2)
  have h := Nat.mul_le_mul (show p ≤ u by omega)
    (Nat.mul_le_mul (show 2*p ≤ q by omega) (show 2*p ≤ q by omega))
  rw [su] at hm
  nlinarith

-- If m has three or more prime factors, each exceeds 2p.
lemma many {m q s : ℕ} (hm : m=q*s) (hq : m.minFac=q)
    (hs : 2 ≤ s) (h : ¬ s.Prime) : q*q*q ≤ m := by
  obtain ⟨a,ha,ha2,has⟩ := Nat.exists_dvd_of_not_prime2 hs h
  obtain ⟨b,hb⟩ := ha
  have hb2 : 2 ≤ b := by
    by_contra! hlt
    interval_cases b
    · simp at hb
      omega
    · simp at hb
      omega
  have hqa := Nat.minFac_le_of_dvd ha2 (show a ∣ m by rw [hm,hb]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  have hqb := Nat.minFac_le_of_dvd hb2 (show b ∣ m by rw [hm,hb]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
  rw [hq] at hqa hqb
  calc
    q*q*q = q*(q*q) := by ring
    _ ≤ q*(a*b) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hqa hqb)
    _ = m := by rw [← hb,← hm]

/-- The cubic gap only needs the congruence at m, plus n odd and 3 ∤ nm.
It does not assume that 2 passes the other test modulo n. -/
theorem cubic_gap (n m : ℕ) (hn : 2 ≤ n) (no : n%2=1) (n3 : n%3=1)
    (eq : m+1=2*n) (hpow : (2 : ZMod m)^(n*m) = -1) :
    4*n.minFac^3 < n ∧ 2*n.minFac < m.minFac ∧ 11 ≤ m.minFac ∧ ¬m.Prime := by
  have m3 : m%3=1 := by omega
  have mo : m%2=1 := by omega
  have hp : 5 ≤ n.minFac := by
    have hn' := Nat.minFac_prime (by omega : n ≠ 1)
    have hp' := Nat.minFac_dvd n
    have ho := odd_divisor no hp'
    have := hn'.two_le
    by_contra! h
    have he : n.minFac=3 := by omega
    rw [he] at hp'
    omega
  have hq := Nat.minFac_prime (by omega : m ≠ 1)
  have hqm := Nat.minFac_dvd m
  generalize hqdef : m.minFac=q at hq hqm
  have hq2 := hq.two_le
  have hoq := odd_divisor mo hqm
  obtain ⟨l,hl,hlb,hlq⟩ := dependency mo m3 hpow hq hqm
  have hln : l ∣ n := by
    rcases hl.dvd_mul.mp hlb with h|h
    · exact h
    · have htl := Nat.minFac_le_of_dvd hl.two_le h
      have hu := Nat.le_of_dvd (by omega : 0 < q-1) hlq
      omega
  have hpl := Nat.minFac_le_of_dvd hl.two_le hln
  have lop := odd_divisor no hln
  have hqsize := next_size lop hoq hq.one_lt hlq
  obtain ⟨s,he⟩ := hqm
  have hm : q*s+1=2*n := by rw [← he,eq]
  have hls := cross hm hln hlq hq.pos
  have hlower := Nat.le_of_dvd (Nat.succ_pos s) hls
  have hs2 : 2 ≤ s := by omega
  have hsm : s ∣ m := by rw [he]; exact dvd_mul_left _ _
  have hos := odd_divisor mo hsm
  have hqs := Nat.minFac_le_of_dvd hs2 hsm
  rw [hqdef] at hqs
  refine ⟨?_,by omega,by omega,
    Nat.not_prime_of_mul_eq he.symm (by omega) (by omega)⟩
  by_cases hs : s.Prime
  · obtain ⟨r,hr,hrb,hrs⟩ := dependency mo m3 hpow hs hsm
    rcases hr.dvd_mul.mp hrb with hrn|hrm
    · have hrq := cross (show s*q+1=2*n by rw [mul_comm,hm]) hrn hrs hs.pos
      exact two_sources hp hqs hm hq.one_lt hl hr lop (odd_divisor no hrn) hpl
        (Nat.minFac_le_of_dvd hr.two_le hrn) hoq hos hlq hls hrq hrs
    · rw [he] at hrm
      rcases hr.dvd_mul.mp hrm with h|h
      · have h' := (Nat.prime_dvd_prime_iff_eq hr hq).mp h
        subst r
        exact chained hp no hm hq.one_lt lop hpl hoq hos hlq hls hrs
      · have h' := (Nat.prime_dvd_prime_iff_eq hr hs).mp h
        have := Nat.le_of_dvd (by omega : 0 < s-1) hrs
        omega
  · have hqq := many he hqdef hs2 hs
    have h : 2*n.minFac ≤ q := by omega
    have hhh := Nat.mul_le_mul (Nat.mul_le_mul h h) h
    nlinarith

/-- Put m=cP. For fixed c, the odd divisor g of c(c+1) takes only finitely
many values. In fact P must be a prime divisor of 2^g+1. -/
lemma cofactor_test {n m c P : ℕ} (hm : m+1=2*n) (hn : n%2=1)
    (hp : P.Prime) (he : m=c*P) (hpow : (2 : ZMod m)^(n*m) = -1) :
    P ∣ 2^((n*m).gcd (c*(c+1))) + 1 := by
  have pf : Fact P.Prime := ⟨hp⟩
  have hpm : P ∣ m := by rw [he]; exact dvd_mul_left _ _
  have h2 : (2 : ZMod P) ^ (n*m) = -1 := by
    have h := congrArg (ZMod.castHom hpm (ZMod P)) hpow
    rw [map_pow,map_neg,map_one] at h
    have eq : (ZMod.castHom hpm (ZMod P)) (2 : ZMod m) = 2 := map_ofNat _ 2
    rwa [eq] at h
  have bo : Odd (n*m) := Nat.odd_mul.mpr
    ⟨Nat.odd_iff.mpr hn,Nat.odd_iff.mpr (by omega)⟩
  have hb : (-2 : ZMod P) ^ (n*m) = 1 := by rw [bo.neg_pow,h2,neg_neg]
  have nz : (-2 : ZMod P) ≠ 0 := by
    intro h
    rw [h,zero_pow (by have := Nat.odd_iff.mp bo; omega)] at hb
    exact zero_ne_one hb
  have hf := ZMod.pow_card_sub_one_eq_one nz
  have exp : m*(m+1) = c*(c+1) + (P-1)*(c^2*(P+1)+c) := by
    rw [he]
    have aux := hp.two_le
    have hw : P-1+1=P := by omega
    generalize P-1=w at hw ⊢
    rw [← hw]
    ring
  have hs : (-2 : ZMod P)^(c*(c+1)) = 1 := by
    have h : (-2 : ZMod P)^(m*(m+1)) = 1 := by
      rw [show m*(m+1) = n*m*2 by rw [hm]; ring,pow_mul,hb,one_pow]
    rwa [exp,pow_add,pow_mul _ (P-1),hf,one_pow,mul_one] at h
  have hg : (-2 : ZMod P)^((n*m).gcd (c*(c+1))) = 1 :=
    pow_gcd_eq_one.mpr ⟨hb,hs⟩
  have ho := Nat.odd_iff.mpr (odd_divisor (Nat.odd_iff.mp bo) (Nat.gcd_dvd_left (n*m) (c*(c+1))))
  rw [ho.neg_pow] at hg
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  linear_combination -hg

/-- For a product m=qP with q ≤ P prime, the order test at q removes
the entire factor m before computing the gcd. -/
lemma pair_test {n m q P : ℕ} (hm : m+1=2*n) (hn : n%2=1)
    (hq : q.Prime) (hp : P.Prime) (hqp : q ≤ P) (he : m=q*P)
    (hpow : (2 : ZMod m)^(n*m) = -1) :
    q ∣ 2^(n.gcd (q-1)) + 1 := by
  have pf : Fact q.Prime := ⟨hq⟩
  have hqm : q ∣ m := by rw [he]; exact dvd_mul_right _ _
  have h2 : (2 : ZMod q) ^ (n*m) = -1 := by
    have h := congrArg (ZMod.castHom hqm (ZMod q)) hpow
    rw [map_pow,map_neg,map_one] at h
    have eq : (ZMod.castHom hqm (ZMod q)) (2 : ZMod m) = 2 := map_ofNat _ 2
    rwa [eq] at h
  have bo : Odd (n*m) := Nat.odd_mul.mpr
    ⟨Nat.odd_iff.mpr hn,Nat.odd_iff.mpr (by omega)⟩
  have hb : (-2 : ZMod q) ^ (n*m) = 1 := by rw [bo.neg_pow,h2,neg_neg]
  have nz : (-2 : ZMod q) ≠ 0 := by
    intro h
    rw [h,zero_pow (by have := Nat.odd_iff.mp bo; omega)] at hb
    exact zero_ne_one hb
  have hf := ZMod.pow_card_sub_one_eq_one nz
  have cop : m.Coprime (q-1) := by
    have hq2 := hq.two_le
    rw [he]
    exact (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).mul_left
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
  have hg : (-2 : ZMod q)^((n*m).gcd (q-1)) = 1 :=
    pow_gcd_eq_one.mpr ⟨hb,hf⟩
  rw [Nat.Coprime.gcd_mul_right_cancel n cop] at hg
  have ho := Nat.odd_iff.mpr (odd_divisor hn (Nat.gcd_dvd_left n (q-1)))
  rw [ho.neg_pow] at hg
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  linear_combination -hg

-- If c is not prime, the minimum bound on every prime divisor applies twice.
lemma composite_bound {m c : ℕ} (hmin : 11 ≤ m.minFac) (hcm : c ∣ m)
    (hc : 2 ≤ c) (hn : ¬ c.Prime) : 121 ≤ c := by
  obtain ⟨a,ha,ha2,hac⟩ := Nat.exists_dvd_of_not_prime2 hc hn
  have hla := Nat.minFac_le_of_dvd ha2 (ha.trans hcm)
  obtain ⟨b,hb⟩ := ha
  have hb2 : 2 ≤ b := by
    by_contra! hlt
    interval_cases b
    · simp at hb
      omega
    · simp at hb
      omega
  have hbc : b ∣ c := by rw [hb]; exact dvd_mul_left _ _
  have hlb := Nat.minFac_le_of_dvd hb2 (hbc.trans hcm)
  rw [hb]
  exact Nat.mul_le_mul (hmin.trans hla) (hmin.trans hlb)

-- The tests have no semiprime candidate with smaller factor below 43.
-- The only q below 43 passing the first test is 11. Then P divides
-- 2^11+1=3·683, and P=683 fails the first test after substituting n.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
lemma small_orders :
    ∀ q d : Fin 43, 11 ≤ q.val → d.val ∣ q.val-1 →
      d.val%2=1 → ¬3 ∣ d.val → q.val ∣ 2^d.val+1 → q.val=11 ∧ d.val=5 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
lemma pair_size {n q P : ℕ} (h3 : n%3=1) (ho : n%2=1)
    (hp : P.Prime) (h11 : 11 ≤ q) (hle : q ≤ P)
    (hm : q*P+1=2*n) (ha : q ∣ 2^(n.gcd (q-1))+1)
    (hb : P ∣ 2^((n*(q*P)).gcd (q*(q+1)))+1) : 43 ≤ q := by
  by_contra! hq'
  have hg := Nat.gcd_dvd_left n (q-1)
  have hd := Nat.gcd_dvd_right n (q-1)
  have hlt := Nat.le_of_dvd (by omega : 0 < q-1) hd
  have h3d : ¬3 ∣ n.gcd (q-1) := by intro h; have := h.trans hg; omega
  obtain ⟨eq,eqd⟩ := small_orders ⟨q,hq'⟩ ⟨n.gcd (q-1),by omega⟩
    h11 hd (odd_divisor ho hg) h3d ha
  change q=11 at eq
  change n.gcd (q-1) = 5 at eqd
  subst q
  rw [eqd] at hg
  let b := n*(11*P)
  have bh : b%2=1 := by
    dsimp [b]
    rw [Nat.mul_mod,ho]
    have : 11*P%2 = 1 := by omega
    rw [this]
  have b3 : b%3=1 := by
    dsimp [b]
    rw [Nat.mul_mod,h3]
    have : 11*P%3=1 := by omega
    rw [this]
  have key : ∀ g : Fin 133, g.val ∣ 132 → g.val%2=1 → ¬3 ∣ g.val →
      g.val=1 ∨ g.val=11 := by decide +kernel
  have hx := Nat.gcd_dvd_left b 132
  have hy := Nat.gcd_dvd_right b 132
  have lt := Nat.le_of_dvd (by decide : 0 < 132) hy
  have hz : ¬3 ∣ b.gcd 132 := by intro h; have := h.trans hx; omega
  change P ∣ 2^(b.gcd 132)+1 at hb
  have hcases : b.gcd 132 = 1 ∨ b.gcd 132 = 11 :=
    key ⟨_,by omega⟩ hy (odd_divisor bh hx) hz
  rcases hcases with hc|hc
  · rw [hc] at hb
    have : P ≤ 3 := Nat.le_of_dvd (by decide : 0 < 2^1+1) hb
    omega
  · rw [hc,show (2:ℕ)^11+1 = 3*683 by decide] at hb
    rcases hp.dvd_mul.mp hb with hp3|hp683
    · have := Nat.le_of_dvd (by decide : 0 < 3) hp3
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp (by decide +kernel : Nat.Prime 683)).mp hp683
      omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/526e1ee46e72af7d5d079a5d09002dd2937d9028/reductions/oeis-a190638.R1.lean (via LTS Wiki)
-- The two congruences extracted from the defining remainders.
lemma term_tests (n : ℕ) (h : isTerm n) :
    2 ≤ n ∧ (2 : ZMod (2*n-1))^(n*(2*n-1)) = -1 ∧ n ∣ 2^(n*(2*n-1)-1)-1 := by
  obtain ⟨hn1, h2⟩ := h
  simp only at h2
  obtain ⟨hx, _, hyx⟩ := h2
  rcases Nat.eq_or_lt_of_le hn1 with h1 | hn2
  · subst h1; norm_num at hyx
  set m := 2 * n - 1 with hm
  set b := n * m with hb
  have hm3 : 3 ≤ m := by omega
  have hb2 : 2 ≤ b := by rw [hb]; nlinarith
  have hyx' : ((m) ^ (b - 1) - 1) % b = (2 ^ (b - 1) - 1) % b + n := by omega
  have hc := congrArg (Nat.cast : ℕ → ZMod m) hyx'
  have hmb : m ∣ b := Dvd.intro_left n rfl
  push_cast [OMA.R_oeis_a190638_R1.cast_mod_dvd hmb] at hc
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_sub Nat.one_le_two_pow] at hc
  push_cast at hc
  rw [ZMod.natCast_self, zero_pow (by omega)] at hc
  have hn2' : (2 * n : ZMod m) = 1 := by
    have : 2 * n = m + 1 := by omega
    have h' := congrArg (Nat.cast : ℕ → ZMod m) this
    push_cast at h'
    rw [h', ZMod.natCast_self, zero_add]
  have hpow : (2 : ZMod m) ^ b = -1 := by
    have : b = (b - 1) + 1 := by omega
    rw [this, pow_succ]
    linear_combination (-2) * hc - hn2'
  rw [Nat.mod_mod_of_dvd _ (Dvd.intro _ rfl)] at hx
  exact ⟨hn2,hpow,Nat.dvd_of_mod_eq_zero hx⟩

/-- Cancellation even when d and c are not coprime. -/
lemma strip {d c n : ℕ} (hc : 0 < c) (h : d ∣ n*c) : d / d.gcd c ∣ n := by
  have hh := Nat.dvd_gcd (dvd_mul_left d n) h
  rw [Nat.gcd_mul_left, mul_comm n] at hh
  apply Nat.dvd_of_mul_dvd_mul_left (Nat.gcd_pos_of_pos_right d hc)
  rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]

/-- If m=c*t, take the least prime q of t. All prime divisors of the
order are smaller than q, so the entire t drops out of the exponent.
After cancelling the factors supplied by c, the rest divides n. -/
theorem next_order {n c t q : ℕ} (hn : Odd n) (hc : 0 < c) (ht : 1 < t)
    (hm : c*t+1=2*n) (hq : t.minFac=q)
    (hpow : (2 : ZMod (c*t))^(n*(c*t)) = -1) :
    let d := orderOf (-2 : ZMod q)
    d ∣ q-1 ∧ d ∣ n*c ∧ d/d.gcd c ∣ n := by
  have hp : q.Prime := by rw [← hq]; exact Nat.minFac_prime (by omega)
  have pf : Fact q.Prime := ⟨hp⟩
  have hqt : q ∣ t := by rw [← hq]; exact Nat.minFac_dvd t
  have hqm := dvd_mul_of_dvd_right hqt c
  have h2 : (2 : ZMod q) ^ (n*(c*t)) = -1 := by
    have h := congrArg (ZMod.castHom hqm (ZMod q)) hpow
    rw [map_pow,map_neg,map_one] at h
    have eq : (ZMod.castHom hqm (ZMod q)) (2 : ZMod (c*t)) = 2 := map_ofNat _ 2
    rwa [eq] at h
  have bo := Nat.odd_mul.mpr (show Odd n ∧ Odd (c*t) from ⟨hn,Nat.odd_iff.mpr (by omega)⟩)
  have hb : (-2 : ZMod q) ^ (n*(c*t)) = 1 := by rw [bo.neg_pow,h2,neg_neg]
  have nz : (-2 : ZMod q) ≠ 0 := by
    intro h
    rw [h,zero_pow (by have := Nat.odd_iff.mp bo; omega)] at hb
    exact zero_ne_one hb
  let d := orderOf (-2 : ZMod q)
  have hd : d ∣ q-1 := orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one nz)
  have hdt : d.Coprime t := by
    refine Nat.coprime_of_dvd fun k hk hk1 hk2 => ?_
    have h₁ := Nat.minFac_le_of_dvd hk.two_le hk2
    have h₂ := Nat.le_of_dvd (show 0 < q-1 by have := hp.two_le; omega) (hk1.trans hd)
    have hq2 := hp.two_le
    omega
  have hdb : d ∣ n*c*t := by rw [mul_assoc]; exact orderOf_dvd_iff_pow_eq_one.mpr hb
  have hdc := hdt.dvd_of_dvd_mul_right hdb
  exact ⟨hd,hdc,strip hc hdc⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/oeis-a307512.R1.H2.R1.lean#L80-L104 (via LTS Wiki)
/-- The same order cancellation as for a Fermat pseudoprime applies
to every power of a prime dividing n, even with exponent n*m-1. -/
theorem prime_power {n m p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hodd : n%2=1) (hb : 1 < n*m) (hs : p^k ∣ n) (ht : n ∣ 2^(n*m-1)-1) :
    p^k ∣ 2^(p-1)-1 := by
  have hpn := (dvd_pow_self p (by omega : k ≠ 0)).trans hs
  have hn2 : p ≠ 2 := by rintro rfl; omega
  have cop := ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hn2)).pow_right k
  let d := orderOf (2 : ZMod (p^k))
  have hd (a : ℕ) : d ∣ a ↔ 2 ^ a ≡ 1 [MOD p^k] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
    exact orderOf_dvd_iff_pow_eq_one
  have hdv := (hd _).mpr ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).mpr (hs.trans ht)).symm
  have small : ¬ p ∣ d := by
    intro h
    have both := Nat.dvd_sub (dvd_mul_of_dvd_left hpn m) (h.trans hdv)
    rw [show n*m-(n*m-1)=1 by omega] at both
    exact hp.not_dvd_one both
  have euler := (hd _).mpr (Nat.ModEq.pow_totient cop)
  rw [Nat.totient_prime_pow hp hk] at euler
  have can := (hp.coprime_iff_not_dvd.mpr small).symm.pow_right (k-1)
  have fin := (hd _).mp (can.dvd_of_dvd_mul_left euler)
  exact (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp fin.symm

/-- Splitting n as p*a reduces the exponent at p. -/
lemma shift {n m p a : ℕ} (hp : p.Prime) (hn : n=p*a) (hm : m+1=2*n)
    (_npos : 2 ≤ n) :
    n*m-1 = (a-1)*(2*a+1) + (p-1)*(a*(2*(p+1)*a-1)) := by
  have ha : 1 ≤ a := by
    by_contra! h
    rw [show a=0 by omega,mul_zero] at hn
    omega
  have hpos := hp.two_le
  have hm' : n*m + n = 2*n*n := by nlinarith
  have h : n*m = (a-1)*(2*a+1)+(p-1)*(a*(2*(p+1)*a-1))+1 := by
    rw [hn] at hm' ⊢
    generalize ha' : a-1=x at *
    generalize hp' : p-1=y at *
    generalize hz' : 2*(p+1)*a-1=z at *
    have h1 : a=x+1 := by omega
    have h2 : p=y+1 := by omega
    have h3 : 2*(p+1)*a=z+1 := by
      have hpos : 0 < 2*(p+1)*a := by positivity
      omega
    rw [h1,h2] at hm' h3 ⊢
    linear_combination hm' + (y*(x+1))*h3
  omega

lemma test_order (p k e : ℕ) : p^k ∣ 2^e-1 ↔ orderOf (2 : ZMod (p^k)) ∣ e := by
  rw [← Nat.modEq_iff_dvd' Nat.one_le_two_pow, Nat.ModEq.comm,
    ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
  exact orderOf_dvd_iff_pow_eq_one.symm

/-- All the exponents in the local test are strictly smaller than p.
This is an exact equivalence for every odd n greater than one. -/
theorem local_iff {n m : ℕ} (npos : 2 ≤ n) (hm : m+1=2*n) (ho : n%2=1) :
    n ∣ 2^(n*m-1)-1 ↔
      ∀ p k a : ℕ, p.Prime → 0 < k → n=p*a → p^k ∣ n →
        p^k ∣ 2^((p-1).gcd ((a-1)*(2*a+1)))-1 := by
  constructor
  · intro ht p k a hp hk hn hs
    have hm3 : 3 ≤ m := by omega
    have hw := prime_power hp hk ho (by nlinarith : 1 < n*m) hs ht
    have hf := (test_order _ _ _).mp hw
    have hd := (test_order _ _ _).mp (hs.trans ht)
    rw [shift hp hn hm npos] at hd
    exact (test_order _ _ _).mpr (Nat.dvd_gcd hf
      ((Nat.dvd_add_left (dvd_mul_of_dvd_left hf _)).mp hd))
  · intro ht
    refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr ?_
    intro p k hp hs
    by_cases hk : k=0
    · simp [hk]
    obtain ⟨a,ha⟩ := (dvd_pow_self p hk).trans hs
    have hd := (test_order _ _ _).mp (ht p k a hp (by omega) ha hs)
    rw [shift hp ha hm npos]
    exact (test_order _ _ _).mpr (dvd_add (hd.trans (Nat.gcd_dvd_right _ _))
      (dvd_mul_of_dvd_left (hd.trans (Nat.gcd_dvd_left _ _)) _))

/-- When 2n-1 has two prime factors, both are tested with smaller exponents. -/
def H1 : Prop := ∀ q P : ℕ, q.Prime → P.Prime → 43 ≤ q → q ≤ P →
  (q*P)%24 = 1 →
  let n := (q*P+1)/2
  let b := n*(q*P)
  4*n.minFac^3 < n → 2*n.minFac < q →
  q ∣ 2^(n.gcd (q-1))+1 → P ∣ 2^(b.gcd (q*(q+1)))+1 →
  ∃ p k a : ℕ, p.Prime ∧ 0 < k ∧ n=p*a ∧ p^k ∣ n ∧
    ¬ p^k ∣ 2^((p-1).gcd ((a-1)*(2*a+1)))-1

/-- For composite c, the prime P can be sought among the prime divisors
of 2^g+1 as g runs over the odd divisors of c(c+1) coprime to three. -/
def H2 : Prop := ∀ c P : ℕ, 121 ≤ c → ¬c.Prime → P.Prime →
  (∀ q ∈ c.primeFactors, q ≤ P) → (c*P)%24 = 1 →
  let n := (c*P+1)/2
  let b := n*(c*P)
  4*n.minFac^3 < n → 2*n.minFac < c.minFac →
  P ∣ 2^(b.gcd (c*(c+1)))+1 → (2 : ZMod (c*P))^b = -1 →
  (∀ u t : ℕ, 0 < u → 1 < t → c*P=u*t →
    let d := orderOf (-2 : ZMod t.minFac)
    d / d.gcd u ∣ n) →
  ∃ p k a : ℕ, p.Prime ∧ 0 < k ∧ n=p*a ∧ p^k ∣ n ∧
    ¬ p^k ∣ 2^((p-1).gcd ((a-1)*(2*a+1)))-1

theorem main : H1 → H2 → OMA.R_oeis_a190638_R1.H2 := by
  intro pair mixed n ht h3
  have h4 := OMA.R_oeis_a190638_R1.key n ht
  obtain ⟨hn,hpow,hd⟩ := term_tests n ht
  set m := 2*n-1 with hm
  have eq : m+1=2*n := by omega
  have hno : n%2=1 := by omega
  obtain ⟨gap,low,m11,hcomp⟩ := cubic_gap n m hn hno h3 eq hpow
  have hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  let P := m.primeFactors.max' hne
  have hmem : P ∈ m.primeFactors := Finset.max'_mem _ _
  obtain ⟨hp,hpm,_⟩ := Nat.mem_primeFactors.mp hmem
  obtain ⟨c,he⟩ := hpm
  rw [mul_comm] at he
  have hc : 2 ≤ c := by
    by_contra! hlt
    interval_cases c
    · simp at he; omega
    · rw [one_mul] at he; exact hcomp (he ▸ hp)
  have hcm : c ∣ m := by rw [he]; exact dvd_mul_right _ _
  have hmax (q : ℕ) (hq : q ∈ c.primeFactors) : q ≤ P := by
    obtain ⟨hq',hqc,_⟩ := Nat.mem_primeFactors.mp hq
    exact Finset.le_max' _ _ (Nat.mem_primeFactors.mpr ⟨hq',hqc.trans hcm,by omega⟩)
  have h24 : (c*P)%24 = 1 := by omega
  have div : (c*P+1)/2=n := by omega
  have good := (local_iff hn eq hno).mp hd
  have htP := cofactor_test eq hno hp he hpow
  by_cases cq : c.Prime
  · have hle := Nat.minFac_le_of_dvd hc hcm
    have cP := hmax c (Nat.mem_primeFactors.mpr ⟨cq,dvd_refl _,by omega⟩)
    have htc := pair_test eq hno cq hp cP he hpow
    have hsize := pair_size h3 hno hp (by omega : 11 ≤ c) cP
      (show c*P+1=2*n by omega) htc (by rw [← he]; exact htP)
    have h := pair c P cq hp hsize cP h24
    dsimp only at h
    rw [div,← he] at h
    obtain ⟨p,k,a,pp,hk,ha,hs,hfail⟩ := h gap (by omega) htc htP
    exact hfail (good p k a pp hk ha hs)
  · have c11 := composite_bound m11 hcm hc cq
    have h := mixed c P c11 cq hp hmax h24
    dsimp only at h
    rw [div,← he] at h
    have cl := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : c ≠ 1)).two_le
      ((Nat.minFac_dvd c).trans hcm)
    have sieve (u t : ℕ) (hu : 0 < u) (ht : 1 < t) (heq : m=u*t) :
        let d := orderOf (-2 : ZMod t.minFac)
        d / d.gcd u ∣ n := by
      rw [heq] at eq hpow
      exact (next_order (Nat.odd_iff.mpr hno) hu ht eq rfl hpow).2.2
    obtain ⟨p,k,a,pp,hk,ha,hs,hfail⟩ := h gap (by omega) htP hpow sieve
    exact hfail (good p k a pp hk ha hs)

end OMA.R_oeis_a190638_R1_H2_R2
