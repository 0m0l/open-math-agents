import OMAStatements.S_oeis_a248568

/-!
# Totient divisibility via a product of distinct primes

Credit: @JohnnyHBomb
For Sun's conjecture (also MathOverflow 331984), use m for the input
and n for the positive offset, as in the MathOverflow formulation.

Let S be the prime divisors of x = m+n. Write R for their product and T
for the product of their predecessors. Then x = R*s and φ(x) = T*s.
Thus n = k*T*s and m = d*s, with R = d + k*T. The quadratic bound on x
is exactly R ≤ d*m. Conversely these identities construct the witness
provided every prime dividing s belongs to S. Both directions are proved.

In particular k need not be one. A finite list of small products, with
two using k = 2, yields the result on every 7-smooth input and even
gives 7*n ≤ 64*m there. We also remove all prime powers and the
two-prime families with arbitrary exponents. No binary Goldbach
hypothesis is used. The two remaining product problems distinguish
squarefree inputs (where s divides R) from inputs with repeated factors.
-/

namespace OMA.R_oeis_a248568_R2

/-- Squarefree inputs. The scale divides the product of distinct primes. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 < m → Odd m → Squarefree m →
    (¬ ∃ a b c : ℕ, m = 3^a * 5^b * 7^c) →
    (¬ ∃ p a : ℕ, p.Prime ∧ m = p^(a+1)) →
    (¬ ∃ p q s : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
      m = (p+q-1)*s ∧ s.primeFactors ⊆ {p,q}) →
    ∃ (S : Finset ℕ) (d s k : ℕ), (∀ p ∈ S, Nat.Prime p) ∧ m = d*s ∧
      s ∣ (∏ p ∈ S, p) ∧ 0 < k ∧ (∏ p ∈ S, p) = d + k*(∏ p ∈ S, (p-1)) ∧
      (∏ p ∈ S, p) ≤ d*m

/-- Repeated prime factors. All powers in the scale are allowed. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 < m → Odd m → ¬ Squarefree m →
    (¬ ∃ a b c : ℕ, m = 3^a * 5^b * 7^c) →
    (¬ ∃ p a : ℕ, p.Prime ∧ m = p^(a+1)) →
    (¬ ∃ p q s : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
      m = (p+q-1)*s ∧ s.primeFactors ⊆ {p,q}) →
    ∃ (S : Finset ℕ) (d s k : ℕ), (∀ p ∈ S, Nat.Prime p) ∧ m = d*s ∧
      s.primeFactors ⊆ S ∧ 0 < k ∧ (∏ p ∈ S, p) = d + k*(∏ p ∈ S, (p-1)) ∧
      (∏ p ∈ S, p) ≤ d*m

/-- Removing repeated prime factors gives an exact criterion. The scale s
divides the input, the witness and its totient. The size bound becomes
a bound on the product of the DISTINCT primes. -/
theorem core_iff (m : ℕ) (hm : 1 < m) :
    (∃ n, 1 ≤ n ∧ n ≤ m^2-m ∧ (m+n).totient ∣ n) ↔
    ∃ (S : Finset ℕ) (d s k : ℕ), (∀ p ∈ S, Nat.Prime p) ∧ m = d*s ∧
      s.primeFactors ⊆ S ∧ 0 < k ∧ (∏ p ∈ S, p) = d + k*(∏ p ∈ S, (p-1)) ∧
      (∏ p ∈ S, p) ≤ d*m := by
  constructor
  · rintro ⟨n,hn,hb,hd⟩
    let x := m+n
    let S := x.primeFactors
    let r := ∏ p ∈ S, p
    let t := ∏ p ∈ S, (p-1)
    have hx : 0 < x := by unfold x; omega
    have hr : 0 < r := Finset.prod_pos fun _ h => Nat.pos_of_mem_primeFactors h
    obtain ⟨s,hs⟩ := Nat.prod_primeFactors_dvd x
    change x = r*s at hs
    have sp : 0 < s := Nat.pos_of_mul_pos_left (hs ▸ hx : 0 < r*s)
    have hphi : x.totient = s*t := by
      rw [Nat.totient_eq_div_primeFactors_mul]
      change x/r*t = _
      rw [hs,Nat.mul_div_cancel_left _ hr]
    obtain ⟨k,hk⟩ := hd
    change n = x.totient * k at hk
    have kp : 0 < k := by by_contra! h; simp [show k = 0 by omega] at hk; omega
    have hn' : n = k*t*s := by rw [hk,hphi]; ring
    have sm : s ∣ m := by
      have ds : s ∣ x := ⟨r,by rw [hs,mul_comm]⟩
      have dn : s ∣ n := ⟨k*t,by rw [hn',mul_comm]⟩
      simpa [x] using Nat.dvd_sub ds dn
    obtain ⟨d,hmd⟩ := sm
    rw [mul_comm] at hmd
    have sub : s.primeFactors ⊆ S :=
      Nat.primeFactors_mono ⟨r,by rw [hs,mul_comm]⟩ hx.ne'
    refine ⟨S,d,s,k,fun _ h => Nat.prime_of_mem_primeFactors h,hmd,sub,kp,?_,?_⟩
    · change r = d + k*t
      apply mul_right_cancel₀ sp.ne'
      rw [add_mul,← hn',← hmd,← hs]
    · change r ≤ d*m
      apply le_of_mul_le_mul_right _ sp
      have hm2 : m ≤ m^2 := Nat.le_self_pow (by decide) m
      rw [← hs,show d*m*s = m^2 by rw [hmd]; ring]
      unfold x
      omega
  · rintro ⟨S,d,s,k,hp,hmd,sub,hk,he,hl⟩
    let r := ∏ p ∈ S, p
    let t := ∏ p ∈ S, (p-1)
    have hr : 0 < r := Finset.prod_pos fun p h => (hp p h).pos
    have ht : 0 < t := Finset.prod_pos fun p h => Nat.sub_pos_of_lt (hp p h).one_lt
    have hs : 0 < s := Nat.pos_of_mul_pos_left (hmd ▸ (by omega : 0 < m) : 0 < d*s)
    have hf : (r*s).primeFactors = S := by
      rw [Nat.primeFactors_mul hr.ne' hs.ne',Nat.primeFactors_prod hp,
        Finset.union_eq_left.mpr sub]
    have hx : m + k*t*s = r*s := by
      change r = d + k*t at he
      rw [he,add_mul,hmd]
    refine ⟨k*t*s,show 0 < k*t*s by positivity,?_,?_⟩
    · have le : r*s ≤ m^2 := calc
        r*s ≤ d*m*s := Nat.mul_le_mul_right _ hl
        _ = m^2 := by rw [hmd]; ring
      omega
    · rw [hx,Nat.totient_eq_div_primeFactors_mul,hf]
      change r*s/r*t ∣ k*t*s
      rw [Nat.mul_div_cancel_left _ hr]
      exact ⟨k,by ring⟩

/-- The two remaining prime product statements are also necessary.
Squarefreeness of the input lets us replace support containment by divisibility. -/
theorem necessary (boundedOffsets : ∀ m : ℕ, 1 < m →
    ∃ n, 1 ≤ n ∧ n ≤ m^2-m ∧ (m+n).totient ∣ n) : H1 ∧ H2 := by
  constructor
  · intro m hm _ hsq _ _ _
    obtain ⟨S,d,s,k,hp,he,hs,hk,eq,hl⟩ := (core_iff m hm).mp (boundedOffsets m hm)
    have ds : s ∣ m := ⟨d,by rw [he,mul_comm]⟩
    have sd := Finset.prod_dvd_prod_of_subset s.primeFactors S (fun p => p) hs
    rw [Nat.prod_primeFactors_of_squarefree (Squarefree.squarefree_of_dvd ds hsq)] at sd
    exact ⟨S,d,s,k,hp,he,sd,hk,eq,hl⟩
  · intro m hm _ _ _ _ _
    exact (core_iff m hm).mp (boundedOffsets m hm)

/-- Prime powers use a single prime in the product. -/
lemma one_prime {m p a : ℕ} (hm : 1 < m) (hp : p.Prime) (he : m = p^(a+1)) :
    ∃ n, 1 ≤ n ∧ n ≤ m^2-m ∧ (m+n).totient ∣ n := by
  apply (core_iff m hm).mpr
  refine ⟨{p},1,m,1,by simpa using hp,by simp,?_,by decide,?_,?_⟩
  · rw [he,Nat.primeFactors_prime_pow (by omega) hp]
  · simp only [Finset.prod_singleton,one_mul]
    have := hp.two_le
    omega
  · rw [Finset.prod_singleton,one_mul,he]
    exact Nat.le_self_pow (by omega) p

/-- The scale may carry arbitrary powers of either prime. This also
covers ordinary distinct prime partitions of m+1 by taking s = 1. -/
lemma two_primes {m p q s : ℕ} (hm : 1 < m) (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (he : m = (p+q-1)*s) (sub : s.primeFactors ⊆ {p,q}) :
    ∃ n, 1 ≤ n ∧ n ≤ m^2-m ∧ (m+n).totient ∣ n := by
  have hpp := hp.two_le
  have hqq := hq.two_le
  apply (core_iff m hm).mpr
  refine ⟨{p,q},p+q-1,s,1,?_,he,sub,by decide,?_,?_⟩
  · simp [hp,hq]
  · simp only [Finset.prod_pair hne,one_mul]
    have hp' : p-1+1=p := by omega
    have hq' : q-1+1=q := by omega
    have hsum : p+q-1 = (p-1)+(q-1)+1 := by omega
    rw [hsum]
    calc p*q = (p-1+1)*(q-1+1) := by rw [hp',hq']
         _ = _ := by ring
  · rw [Finset.prod_pair hne]
    have le := Nat.le_of_dvd (show 0 < m by omega) (show p+q-1 ∣ m from ⟨s,he⟩)
    exact Nat.mul_le_mul (by omega) (by omega)

/-- Multiplying m and x by a common prime preserves the inequalities and
divisibility if the prime divides x or equals two. -/
lemma scale_once {m x p : ℕ} (h : m < x ∧ x ≤ m^2 ∧ 7*x ≤ 71*m ∧ x.totient ∣ x - m) (hp : Nat.Prime p)
    (hpx : p = 2 ∨ p ∣ x) :
    (m*p) < (x*p) ∧ (x*p) ≤ (m*p)^2 ∧ 7*(x*p) ≤ 71*(m*p) ∧ (x*p).totient ∣ (x*p) - (m*p) := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  have hd : (x*p).totient ∣ x.totient*p := by
    rw [mul_comm x, mul_comm x.totient]
    by_cases hx : p ∣ x
    · rw [Nat.totient_mul_of_prime_of_dvd hp hx]
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp hx, hpx.resolve_right hx]
      simp
  refine ⟨Nat.mul_lt_mul_of_pos_right h1 hp.pos,?_,?_,?_⟩
  · rw [mul_pow]
    exact Nat.mul_le_mul h2 (Nat.le_self_pow (by decide) p)
  · simpa only [mul_assoc] using Nat.mul_le_mul_right p h3
  · rw [← Nat.sub_mul]
    exact hd.trans (mul_dvd_mul_right h4 _)

lemma scale {m x p : ℕ} (h : m < x ∧ x ≤ m^2 ∧ 7*x ≤ 71*m ∧ x.totient ∣ x - m) (k : ℕ) (hp : Nat.Prime p)
    (hpx : p = 2 ∨ p ∣ x) :
    (m*p^k) < (x*p^k) ∧ (x*p^k) ≤ (m*p^k)^2 ∧ 7*(x*p^k) ≤ 71*(m*p^k) ∧ (x*p^k).totient ∣ (x*p^k) - (m*p^k) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [pow_succ,← mul_assoc,← mul_assoc]
    exact scale_once ih hp (hpx.imp_right fun h => dvd_mul_of_dvd_left h _)

lemma finish {m x : ℕ} (h : m < x ∧ x ≤ m^2 ∧ 7*x ≤ 71*m ∧ x.totient ∣ x - m) :
    ∃ n, 1 ≤ n ∧ n ≤ m^2 - m ∧ 7*n ≤ 64*m ∧ (m+n).totient ∣ n := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  refine ⟨x-m,by omega,by omega,by omega,?_⟩
  rwa [Nat.add_sub_of_le h1.le]

lemma transport {m x u : ℕ} (h : m < x ∧ x ≤ m^2 ∧ 7*x ≤ 71*m ∧ x.totient ∣ x - m)
    (he : u = m) : ∃ x : ℕ, u < x ∧ x ≤ u^2 ∧ 7*x ≤ 71*u ∧ x.totient ∣ x - u := by
  subst u
  exact ⟨x,h⟩

/- Each row certifies an initial pair (m,x). The products spelling out x
show exactly which primes can subsequently be used for scaling. -/
lemma seed3 : 3 < (3*3) ∧ (3*3) ≤ 3^2 ∧
    7*(3*3) ≤ 71*3 ∧ (3*3).totient ∣ (3*3) - 3 := by
  rw [Nat.totient_mul_of_prime_of_dvd, Nat.totient_prime] <;> norm_num

lemma seed5 : 5 < (5*5) ∧ (5*5) ≤ 5^2 ∧
    7*(5*5) ≤ 71*5 ∧ (5*5).totient ∣ (5*5) - 5 := by
  rw [Nat.totient_mul_of_prime_of_dvd, Nat.totient_prime] <;> norm_num

lemma seed7 : 7 < (3*5) ∧ (3*5) ≤ 7^2 ∧
    7*(3*5) ≤ 71*7 ∧ (3*5).totient ∣ (3*5) - 7 := by
  rw [Nat.totient_mul_of_prime_of_not_dvd, Nat.totient_prime] <;> norm_num

lemma seed9 : 9 < (3*7) ∧ (3*7) ≤ 9^2 ∧
    7*(3*7) ≤ 71*9 ∧ (3*7).totient ∣ (3*7) - 9 := by
  rw [Nat.totient_mul_of_prime_of_not_dvd, Nat.totient_prime] <;> norm_num

lemma seed15 : 15 < (3*13) ∧ (3*13) ≤ 15^2 ∧
    7*(3*13) ≤ 71*15 ∧ (3*13).totient ∣ (3*13) - 15 := by
  rw [Nat.totient_mul_of_prime_of_not_dvd, Nat.totient_prime] <;> norm_num

lemma seed49 : 49 < (3*47) ∧ (3*47) ≤ 49^2 ∧
    7*(3*47) ≤ 71*49 ∧ (3*47).totient ∣ (3*47) - 49 := by
  rw [Nat.totient_mul_of_prime_of_not_dvd, Nat.totient_prime] <;> norm_num

lemma seed75 : 75 < (3*73) ∧ (3*73) ≤ 75^2 ∧
    7*(3*73) ≤ 71*75 ∧ (3*73).totient ∣ (3*73) - 75 := by
  rw [Nat.totient_mul_of_prime_of_not_dvd, Nat.totient_prime] <;> norm_num

lemma seed245 : 245 < (5*241) ∧ (5*241) ≤ 245^2 ∧
    7*(5*241) ≤ 71*245 ∧ (5*241).totient ∣ (5*241) - 245 := by
  rw [Nat.totient_mul_of_prime_of_not_dvd, Nat.totient_prime] <;> norm_num

lemma seed343 : 343 < (5*(7*29)) ∧ (5*(7*29)) ≤ 343^2 ∧
    7*(5*(7*29)) ≤ 71*343 ∧ (5*(7*29)).totient ∣ (5*(7*29)) - 343 := by
  rw [Nat.totient_mul_of_prime_of_not_dvd,
    Nat.totient_mul_of_prime_of_not_dvd, Nat.totient_prime] <;> norm_num

lemma seed375 : 375 < (3*(5*(7*31))) ∧ (3*(5*(7*31))) ≤ 375^2 ∧
    7*(3*(5*(7*31))) ≤ 71*375 ∧ (3*(5*(7*31))).totient ∣ (3*(5*(7*31))) - 375 := by
  rw [Nat.totient_mul_of_prime_of_not_dvd,
    Nat.totient_mul_of_prime_of_not_dvd,
    Nat.totient_mul_of_prime_of_not_dvd, Nat.totient_prime] <;> norm_num

lemma seed735 : 735 < (3*(5*(7*71))) ∧ (3*(5*(7*71))) ≤ 735^2 ∧
    7*(3*(5*(7*71))) ≤ 71*735 ∧ (3*(5*(7*71))).totient ∣ (3*(5*(7*71))) - 735 := by
  rw [Nat.totient_mul_of_prime_of_not_dvd,
    Nat.totient_mul_of_prime_of_not_dvd,
    Nat.totient_mul_of_prime_of_not_dvd, Nat.totient_prime] <;> norm_num

lemma seed1029 : 1029 < (3*(7*113)) ∧ (3*(7*113)) ≤ 1029^2 ∧
    7*(3*(7*113)) ≤ 71*1029 ∧ (3*(7*113)).totient ∣ (3*(7*113)) - 1029 := by
  rw [Nat.totient_mul_of_prime_of_not_dvd,
    Nat.totient_mul_of_prime_of_not_dvd, Nat.totient_prime] <;> norm_num

/-- The three odd exponents are independent and unbounded. -/
theorem odd_family (a b c : ℕ) (h : 1 < 3^a * 5^b * 7^c) :
    ∃ x : ℕ, (3^a * 5^b * 7^c) < x ∧ x ≤ (3^a * 5^b * 7^c)^2 ∧
      7*x ≤ 71*(3^a * 5^b * 7^c) ∧ x.totient ∣ x - (3^a * 5^b * 7^c) := by
  rcases c with _ | _ | c
  · rcases b with _ | _ | _ | b
    · rcases a with _ | a
      · simp at h
      · exact transport (scale seed3 a Nat.prime_three (by norm_num)) (by ring)
    · rcases a with _ | a
      · exact transport (seed5) (by ring)
      · exact transport (scale seed15 a Nat.prime_three (by norm_num)) (by ring)
    · rcases a with _ | a
      · exact transport (scale seed5 1 (show Nat.Prime 5 by norm_num) (by norm_num)) (by ring)
      · exact transport (scale seed75 a Nat.prime_three (by norm_num)) (by ring)
    · rcases a with _ | a
      · have g := scale seed5 (b+2) (show Nat.Prime 5 by norm_num) (by norm_num)
        exact transport g (by ring)
      · have g := (scale (scale seed375 a Nat.prime_three (by norm_num)) b
          (show Nat.Prime 5 by norm_num) (by norm_num; apply dvd_mul_of_dvd_left; norm_num))
        exact transport g (by ring)
  · have g := scale (scale seed7 a Nat.prime_three (by norm_num)) b
      (show Nat.Prime 5 by norm_num) (by norm_num; apply dvd_mul_of_dvd_left; norm_num)
    exact transport g (by ring)
  · rcases a with _ | a
    · rcases c with _ | c
      · rcases b with _ | b
        · exact transport (seed49) (by ring)
        · have g := scale seed245 b (show Nat.Prime 5 by norm_num) (by norm_num)
          exact transport g (by ring)
      · have g := scale (scale seed343 b (show Nat.Prime 5 by norm_num) (by norm_num)) c
          (show Nat.Prime 7 by norm_num) (by norm_num; apply dvd_mul_of_dvd_left; norm_num)
        exact transport g (by ring)
    · rcases b with _ | b
      · rcases a with _ | a
        · rcases c with _ | c
          · exact transport (scale seed49 1 Nat.prime_three (by norm_num)) (by ring)
          · have g := scale seed1029 c (show Nat.Prime 7 by norm_num) (by norm_num)
            exact transport g (by ring)
        · have g := scale (scale seed9 a Nat.prime_three (by norm_num)) (c+2)
            (show Nat.Prime 7 by norm_num) (by norm_num; apply dvd_mul_of_dvd_left; norm_num)
          exact transport g (by ring)
      · have g := scale (scale (scale seed735 a Nat.prime_three (by norm_num)) b
          (show Nat.Prime 5 by norm_num) (by norm_num; apply dvd_mul_of_dvd_left; norm_num)) c
          (show Nat.Prime 7 by norm_num) (by norm_num; apply dvd_mul_of_dvd_left; apply dvd_mul_of_dvd_left; norm_num)
        exact transport g (by ring)

theorem smooth (m e a b c : ℕ) (eq : m = 2^e * 3^a * 5^b * 7^c) (h : 1 < m) :
    ∃ n, 1 ≤ n ∧ n ≤ m^2 - m ∧ 7*n ≤ 64*m ∧ (m+n).totient ∣ n := by
  have hm : m = 3^a * 5^b * 7^c * 2^e := by rw [eq]; ring
  rw [hm] at h ⊢
  have pos : 1 ≤ 3^a * 5^b * 7^c := show 0 < 3^a * 5^b * 7^c by positivity
  rcases eq_or_lt_of_le pos with ho | ho
  · rw [← ho,one_mul] at h ⊢
    rcases e with _ | e
    · simp at h
    have h2 : 2 < (2*2) ∧ (2*2) ≤ 2^2 ∧ 7*(2*2) ≤ 71*2 ∧ (2*2).totient ∣ (2*2) - 2 := by
      rw [Nat.totient_mul_of_prime_of_dvd, Nat.totient_prime] <;> norm_num
    rw [pow_succ' 2 e]
    exact finish (scale h2 e Nat.prime_two (Or.inl rfl))
  · obtain ⟨x,hx⟩ := odd_family a b c ho
    exact finish (scale hx e Nat.prime_two (Or.inl rfl))

lemma odd_remainder (h1 : H1) (h2 : H2) (m : ℕ) (hm : 1 < m) (ho : Odd m) :
    ∃ n, 1 ≤ n ∧ n ≤ m^2-m ∧ (m+n).totient ∣ n := by
  by_cases hs : ∃ a b c : ℕ, m = 3^a * 5^b * 7^c
  · obtain ⟨a,b,c,he⟩ := hs
    obtain ⟨n,hn,hb,_,hd⟩ := smooth m 0 a b c (by simpa using he) hm
    exact ⟨n,hn,hb,hd⟩
  by_cases hp : ∃ p a : ℕ, p.Prime ∧ m = p^(a+1)
  · obtain ⟨p,a,hp,he⟩ := hp
    exact one_prime hm hp he
  by_cases hq : ∃ p q s : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
      m = (p+q-1)*s ∧ s.primeFactors ⊆ {p,q}
  · obtain ⟨p,q,s,hp,hq,hn,he,hsub⟩ := hq
    exact two_primes hm hp hq hn he hsub
  apply (core_iff m hm).mpr
  by_cases h : Squarefree m
  · obtain ⟨S,d,s,k,pr,he,hd,hk,eq,le⟩ := h1 m hm ho h hs hp hq
    have pos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hx => (pr p hx).pos
    have sub := Nat.primeFactors_mono hd pos.ne'
    rw [Nat.primeFactors_prod pr] at sub
    exact ⟨S,d,s,k,pr,he,sub,hk,eq,le⟩
  · exact h2 m hm ho h hs hp hq

/-- Lifting by two does not require the original witness to be even. -/
lemma bounded (h1 : H1) (h2 : H2) (m : ℕ) (hm : 1 < m) :
    ∃ n, 1 ≤ n ∧ n ≤ m^2-m ∧ (m+n).totient ∣ n := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases Nat.even_or_odd m with he | ho
    · obtain ⟨u,hu⟩ := he.two_dvd
      by_cases h : u = 1
      · exact one_prime (a := 0) hm Nat.prime_two (by omega)
      obtain ⟨n,hn,hb,hd⟩ := ih u (by omega) (by omega)
      subst m
      refine ⟨2*n,by omega,?_,?_⟩
      · have hu2 : u ≤ u^2 := Nat.le_self_pow (by decide) _
        have le : 2*n + 2*u ≤ (2*u)^2 := by nlinarith [show n + u ≤ u^2 by omega]
        omega
      · rw [← mul_add]
        rcases Nat.even_or_odd (u+n) with he | ho
        · rw [Nat.totient_two_mul_of_even he]
          exact Nat.mul_dvd_mul_left 2 hd
        · rw [Nat.totient_two_mul_of_odd ho]
          exact hd.trans (dvd_mul_left _ _)
    · exact odd_remainder h1 h2 m hm ho

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a248568.main := by
  intro h1 h2
  have aux (m : ℕ) (hm : 1 < m) :
      ∃ n, 0 < n ∧ n ≤ m*(m-1) ∧ (n+m).totient ∣ n := by
    obtain ⟨n,hn,hb,hd⟩ := bounded h1 h2 m hm
    rw [Nat.mul_sub,mul_one,← sq]
    exact ⟨n,hn,hb,by rwa [add_comm]⟩
  refine ⟨?_,aux⟩
  intro m hm
  by_cases h : m = 1
  · subst m
    exact ⟨1,by decide,by norm_num [Nat.totient_prime Nat.prime_two]⟩
  obtain ⟨n,hn,_,hd⟩ := aux m (by omega)
  exact ⟨n,hn,hd⟩

end OMA.R_oeis_a248568_R2
