import OMAReductions.R_oeis_a236025_R1

-- Credit: @ksepehr

/-!
# The bounded classification of equal divisor means

Write y = k u² and τ = 2e. Odd τ is impossible, because it would force
n and n+1 both to be squares. In the even case σ(n) = y^e, and the
trivial bound on σ leaves e ≤ 32. We separate e = 2 by parametrizing
a product of two primes and checking the prime cubes separately.

For all larger e we invert the geometric sums contributed by each
prime power. A certificate checks a superset of all possible ordered
factorizations of σ(n). Every pruning test is justified below. Search
bounds and guesses need no correctness assumptions. An insufficient
bound or a wrong bracket can only cause verification to fail.
-/

namespace Deviation

/-- Universal test over [lo,lo+size). -/
def block (lo : ℕ) (p : ℕ → Bool) : ℕ → Bool :=
  Nat.rec true (fun i ok => p (lo+i) && ok)

def bad (p : ℕ) : Bool :=
  (p < 2) || ((p%2 == 0) && (p != 2)) || ((p%7 == 0) && (p != 7))

def testBit (m mask n : ℕ) : Bool := ((mask >>> (n % m)) % 2 == 1)

def trial (n : ℕ) : ℕ :=
  Nat.rec (1 <<< (n.log2 / 2 + 1)) (fun _ v => (v + n/v)/2) 6

def outside (n : ℕ) : Bool :=
  let a := trial n
  a*a < n && n < (a+1)*(a+1)

def excluded (n : ℕ) : Bool :=
  !testBit 64 144680414395695635 n ||
  !testBit 105 1904012832374999573601999487507 n ||
  !testBit 143 12337925766874303876000583143494390993435 n ||
  outside n

def pair (d x z : ℕ) : Bool :=
  let p := d*x*x-1
  let q := d*z*z-1
  bad q || 100000000 < p*q || excluded ((p*q+1)*(d*x*z))

def pairD (x d : ℕ) : Bool :=
  bad (d*x*x-1) || block (x+1) (pair d x) (20000 / (d*x) - x)

def pairX (x : ℕ) : Bool :=
  block 1 (pairD x) (20000 / (x*(x+1)))

end Deviation

namespace Deviation

lemma block_next (p : ℕ → Bool) (a n : ℕ) :
    block a p (n+1) = (p (a+n) && block a p n) := rfl

lemma each {p : ℕ → Bool} {a n j : ℕ}
    (h : block a p n = true) (l : a ≤ j) (u : j < a+n) : p j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [block_next, Bool.and_eq_true] at h
    by_cases e : j = a+n
    · exact e.symm ▸ h.1
    · exact ih h.2 (by omega)

lemma merge {p : ℕ → Bool} {a n m : ℕ}
    (h : block a p n = true) (h' : block (a+n) p m = true) :
    block a p (n+m) = true := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [block_next, Bool.and_eq_true] at h'
    rw [← Nat.add_assoc,block_next,Bool.and_eq_true,← Nat.add_assoc a n m]
    exact ⟨h'.1, ih h'.2⟩

lemma prime_ok {p : ℕ} (hp : p.Prime) : bad p = false := by
  have large := hp.two_le
  have a (e : p%2 = 0) : p = 2 := (hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero e)).resolve_left (by decide) |>.symm
  have b (e : p%7 = 0) : p = 7 := (hp.eq_one_or_self_of_dvd 7 (Nat.dvd_of_mod_eq_zero e)).resolve_left (by decide) |>.symm
  simp [bad,not_lt.mpr large]
  all_goals omega

lemma outside_sound {n : ℕ} (h : outside n = true) (r : ℕ) : n ≠ r^2 := by
  simp only [outside,Bool.and_eq_true,decide_eq_true_eq] at h
  intro e
  rcases le_or_gt r (trial n) with hr|hr
  · exact (not_lt.mpr (Nat.mul_le_mul hr hr)) (by rw [←sq r,←e];exact h.1)
  · have hi : trial n+1 ≤ r := hr
    exact (not_lt.mpr (Nat.mul_le_mul hi hi)) (by rw [←sq r,←e];exact h.2)

lemma sieve {m mask : ℕ} (hm : 0 < m)
    (h : block 0 (fun s => testBit m mask (s*s)) m = true) (r : ℕ) :
    testBit m mask (r^2) = true := by
  have t := each (j:=r%m) h (by omega) (by simpa using Nat.mod_lt r hm)
  simpa only [testBit, sq, ← Nat.mul_mod] using t

lemma excluded_sound {n : ℕ} (h : excluded n = true) (r : ℕ) : n ≠ r^2 := by
  intro eq
  subst n
  have h1 := sieve (m:=64) (mask:=144680414395695635) (by decide) (by decide +kernel) r
  have h2 := sieve (m:=105) (mask:=1904012832374999573601999487507) (by decide) (by decide +kernel) r
  have h3 := sieve (m:=143) (mask:=12337925766874303876000583143494390993435) (by decide) (by decide +kernel) r
  simp [excluded,h1,h2,h3] at h
  exact outside_sound h r rfl

lemma decompose {a b y : ℕ} (ha : 0 < a) (hb : 0 < b) (e : a*b = y^2) :
    ∃ d x z : ℕ, 0 < d ∧ 0 < x ∧ 0 < z ∧ a = d*x*x ∧ b = d*z*z ∧ y = d*x*z := by
  obtain ⟨d,x,hd,hx,fa,sf⟩ := Nat.sq_mul_squarefree_of_pos ha
  subst a
  rw [mul_assoc] at e
  obtain ⟨v,hv⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp (show x^2 ∣ y^2 from ⟨_,e.symm⟩)
  rw [hv,mul_pow] at e
  have db := Nat.eq_of_mul_eq_mul_left (pow_pos hx 2) e
  obtain ⟨z,hz⟩ := sf.isRadical 2 v ⟨b,db.symm⟩
  rw [hz,mul_pow,sq d,mul_assoc] at db
  have fb := Nat.eq_of_mul_eq_mul_left hd db
  refine ⟨d,x,z,hd,hx,?_,by ring,by rw [fb];ring,by rw [hv,hz];ring⟩
  by_contra! f
  rw [show z=0 by omega] at fb
  simp [fb] at hb

end Deviation

namespace Deviation

open Finset ArithmeticFunction
open OMA.R_oeis_a236025_R1

/-- Contribution of the factor p^(b-1) to the divisor sum. -/
def geo (p b : ℕ) : ℕ := (p^b - 1) / (p-1)

lemma geo_eq {p : ℕ} (hp : 2 ≤ p) (b : ℕ) :
    geo p b = ∑ i ∈ range b, p^i := by
  rw [geo,← geom_sum_mul_of_one_le (show 1 ≤ p by omega) b]
  exact Nat.mul_div_cancel _ (by omega : 0 < p-1)

lemma geo_two {p : ℕ} (hp : 2 ≤ p) : geo p 2 = p+1 := by
  rw [geo_eq hp,Finset.sum_range_succ,Finset.sum_range_succ]
  simp [Nat.add_comm]

lemma geo_base {p b : ℕ} (hp : 2 ≤ p) (hb : 2 ≤ b) : 3 ≤ geo p b := by
  rw [geo_eq hp]
  have h : (∑ i ∈ range 2, p^i) ≤ ∑ i ∈ range b, p^i :=
    sum_le_sum_of_subset (range_mono hb)
  rw [← geo_eq hp,geo_two hp] at h
  omega

lemma geo_lt {p q b : ℕ} (hp : 2 ≤ p) (hb : 2 ≤ b) (lt : p < q) :
    geo p b < geo q b := by
  rw [geo_eq hp,geo_eq (by omega : 2 ≤ q)]
  apply Finset.sum_lt_sum (fun i _ => Nat.pow_le_pow_left lt.le i)
  exact ⟨1,mem_range.mpr (by omega),by simpa using lt⟩

/-- The prime-power factors ordered by increasing contribution to sigma.
Only the order and the two multiplicative identities are needed. -/
inductive Profile : ℕ → ℕ → ℕ → ℕ → Prop
  | unit (l : ℕ) : Profile l 1 1 1
  | step {l p b n t s : ℕ} (hp : p.Prime) (hb : 2 ≤ b) (hl : l ≤ geo p b)
      (tail : Profile (geo p b) n t s) :
      Profile l (p^(b-1)*n) (b*t) (geo p b*s)

lemma fromFactors (f : ℕ → ℕ) (S : Finset ℕ) (l : ℕ)
    (h : ∀ p ∈ S, p.Prime ∧ 0 < f p ∧ l ≤ geo p (f p + 1)) :
    Profile l (∏ p ∈ S, p^f p) (∏ p ∈ S, (f p+1)) (∏ p ∈ S, geo p (f p+1)) := by
  induction S using Finset.strongInductionOn generalizing l with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e|ne
    · subst S
      simp only [prod_empty]
      exact .unit _
    obtain ⟨p, hp, small⟩ := exists_min_image S (fun q => geo q (f q+1)) ne
    obtain ⟨pr,pos,hl⟩ := h p hp
    rw [← mul_prod_erase S (fun i => i^f i) hp,
      ← mul_prod_erase S (fun i => f i+1) hp,
      ← mul_prod_erase S (fun i => geo i (f i+1)) hp]
    apply Profile.step (b:=f p+1) pr (by omega) hl
    apply ih _ (erase_ssubset hp)
    intro q hq
    have hs := mem_of_mem_erase hq
    exact ⟨(h q hs).1,(h q hs).2.1,small q hs⟩

lemma fromNat {n : ℕ} (hn : 0 < n) : Profile 3 n n.divisors.card (sigma 1 n) := by
  have pf := fromFactors n.factorization n.primeFactors 3 (by
    intro p hp
    obtain ⟨pp,dv,ne⟩ := Nat.mem_primeFactors.mp hp
    have pos := pp.factorization_pos_of_dvd ne dv
    exact ⟨pp,pos,geo_base pp.two_le (by omega)⟩)
  have h : (∏ p ∈ n.primeFactors, geo p (n.factorization p+1)) = sigma 1 n := by
    rw [sigma_one_apply,Nat.sum_divisors hn.ne']
    exact prod_congr rfl fun p hp => geo_eq (Nat.prime_of_mem_primeFactors hp).two_le _
  rwa [← Nat.prod_primeFactors_pow_factorization hn.ne',← Nat.card_divisors hn.ne',h] at pf

lemma Profile.bounds {l n t s : ℕ} (h : Profile l n t s) : 0 < n ∧ 0 < t ∧ 0 < s := by
  induction h with
  | unit => decide
  | step hp hb _ _ ih =>
    obtain ⟨n,t,s⟩ := ih
    exact ⟨Nat.mul_pos (pow_pos hp.pos _) n,Nat.mul_pos (by omega) t,
      Nat.mul_pos (lt_of_lt_of_le (by decide) (geo_base hp.two_le hb)) s⟩

lemma Profile.odd {l n t s : ℕ} (h : Profile l n t s) (odd : Odd t) :
    ∃ x : ℕ, n = x^2 := by
  induction h with
  | unit => exact ⟨1,rfl⟩
  | @step l p b n t s hp hb hl tail ih =>
    obtain ⟨⟨k,hk⟩,ht⟩ := Nat.odd_mul.mp odd
    obtain ⟨x,hx⟩ := ih ht
    exact ⟨p^k*x,by rw [show b-1=k*2 by omega,hx,pow_mul,mul_pow]⟩

end Deviation

namespace Deviation
open OMA.R_oeis_a236025_R1 ArithmeticFunction

lemma nonsquare_succ {n : ℕ} (hn : 0 < n) (a b : ℕ)
    (h : n = a^2) (h' : n+1 = b^2) : False := by
  rcases le_or_gt b a with l|l
  · have := Nat.pow_le_pow_left l 2
    omega
  have hi := Nat.pow_le_pow_left (show a+1 ≤ b from l) 2
  have pos : a ≠ 0 := fun e => by simp [e] at h;omega
  nlinarith [show 0 < a by omega]

lemma even {n t s y w : ℕ} (pr : Profile 3 n t s) (e : s^2 = y^t)
    (hw : (n+1)*y = w^2) : Even t := by
  by_contra h
  have odd := Nat.not_even_iff_odd.mp h
  obtain ⟨a,ha⟩ := pr.odd odd
  obtain ⟨k,hk⟩ := odd
  have eq : (y^k*w)^2 = s^2*(n+1) := by
    rw [mul_pow,← hw,e,hk,pow_succ y (2*k),mul_comm 2 k,pow_mul]
    ring
  have dv : s ∣ y^k*w :=
    (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp (show s^2 ∣ (y^k*w)^2 from ⟨_,eq⟩)
  obtain ⟨b,hb⟩ := dv
  rw [hb,mul_pow] at eq
  exact nonsquare_succ pr.bounds.1 a b ha
    (Nat.eq_of_mul_eq_mul_left (pow_pos pr.bounds.2.2 2) eq.symm)

lemma exponent {e y : ℕ} (hy : 2 ≤ y) (bound : y^e ≤ 2*e*100000000) : e ≤ 32 := by
  by_contra! h
  have big (j : ℕ) (hj : 33 ≤ j) : 2*j*100000000 < 2^j := by
    induction j,hj using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      rw [pow_succ]
      refine lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_right ih (by decide : 0 < 2))
      calc
        2*(j+1)*100000000 ≤ 2*(j*2)*100000000 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
        _ = _ := by ring
  exact (big e h).not_ge ((Nat.pow_le_pow_left hy _).trans bound)

lemma classification {n k r u : ℕ} (hn : 1 < n) (hp : ¬ n.Prime) (lim : n ≤ 100000000)
    (en : n+1 = k*(u+r)^2) (es : (sigma 1 n)^2 = (k*u^2)^n.divisors.card) :
    ∃ e y w : ℕ, 2 ≤ e ∧ e ≤ 32 ∧ 2 ≤ y ∧ y^e ≤ 2*e*100000000 ∧
      n.divisors.card = 2*e ∧ Profile 3 n (2*e) (y^e) ∧
      (n+1)*y = w^2 ∧ k*r^2+2*w = n+1+y := by
  let y := k*u^2
  let w := k*(u+r)*u
  change (sigma 1 n)^2 = y^n.divisors.card at es
  have sq : (n+1)*y = w^2 := by rw [en];dsimp [y,w]; ring
  have prof := fromNat (by omega : 0 < n)
  obtain ⟨tlow,sbound⟩ := divisor_bounds n hn hp
  obtain ⟨e,he⟩ := even prof es sq
  rw [←two_mul] at he
  rw [he] at tlow sbound prof es
  have equal : sigma 1 n = y^e := by
    apply (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp
    rwa [mul_comm 2 e,pow_mul] at es
  have minSigma : n ≤ sigma 1 n := by
    rw [sigma_one_apply]
    exact Finset.single_le_sum (f:=fun i : ℕ => i) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors_self n (by omega))
  have ylo : 2 ≤ y := by
    by_contra! h
    have h1 : y^e ≤ 1^e := Nat.pow_le_pow_left (by omega) _
    rw [one_pow] at h1
    omega
  rw [equal] at prof sbound
  have upper := sbound.trans (Nat.mul_le_mul_right _ lim)
  rw [mul_comm 100000000] at upper
  exact ⟨e,y,w,by omega,exponent ylo upper,ylo,upper,he,prof,sq,
    by rw [en];dsimp [y,w];ring⟩

end Deviation

namespace Deviation

lemma checkPair {d x z : ℕ}
    (valid : block 1 pairX 141 = true)
    (hd : 0 < d) (hx : 0 < x) (hxz : x < z) (upper : d*x*z ≤ 20000)
    (hp : (d*x*x-1).Prime) (hq : (d*z*z-1).Prime)
    (lim : (d*x*x-1)*(d*z*z-1) ≤ 100000000)
    (w : ℕ) (hw : ((d*x*x-1)*(d*z*z-1)+1)*(d*x*z) = w^2) : False := by
  have db : d * (x*(x+1)) ≤ 20000 := by
    rw [←mul_assoc]
    exact (Nat.mul_le_mul_left _ hxz).trans upper
  have xd : x*(x+1) ≤ 20000 :=
    (Nat.le_mul_of_pos_left _ hd).trans db
  have xu : x < 1+141 := by
    by_contra! e
    have : 142*143 ≤ 20000 := (Nat.mul_le_mul e (Nat.succ_le_succ e)).trans xd
    omega
  have px := each valid hx xu
  have du := (Nat.le_div_iff_mul_le (show 0 < x*(x+1) by positivity)).mpr db
  have pd := each (show block 1 (pairD x) (20000 / (x*(x+1))) = true from px) hd (by omega)
  rw [pairD,prime_ok hp,Bool.false_or] at pd
  have zu : z ≤ 20000 / (d*x) :=
    (Nat.le_div_iff_mul_le (by positivity : 0 < d*x)).mpr (by rw [mul_comm];exact upper)
  have pz := each pd hxz (by omega)
  simp only [pair,prime_ok hq,Bool.false_or,decide_eq_false (not_lt.mpr lim)] at pz
  exact excluded_sound pz w hw

lemma twoPrimes {p q y w : ℕ} (valid : block 1 pairX 141 = true)
    (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (lim : p*q ≤ 100000000) (hy : y ≤ 20000)
    (e : (p+1)*(q+1) = y^2) (hw : (p*q+1)*y = w^2) : False := by
  obtain ⟨d,x,z,hd,hx,hz,a,b,c⟩ := decompose (Nat.succ_pos _) (Nat.succ_pos _) e
  have ep : d*x*x-1 = p := by omega
  have eq : d*z*z-1 = q := by omega
  rcases lt_trichotomy x z with l|l|l
  · apply checkPair valid hd hx l (by omega) (ep.symm ▸ hp) (eq.symm ▸ hq)
      (by rw [ep,eq];exact lim) w
    rwa [ep,eq,←c]
  · subst z
    omega
  · have c' : d*z*x = y := by rw [c];ring
    apply checkPair valid hd hz l (by omega) (eq.symm ▸ hq) (ep.symm ▸ hp)
      (by rw [ep,eq,mul_comm];exact lim) w
    rwa [eq,ep,c',mul_comm q p]

end Deviation

namespace Deviation


set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem p0 : block 1 pairX 1 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem p1 : block 2 pairX 1 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem p2 : block 3 pairX 2 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem p3 : block 5 pairX 4 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem p4 : block 9 pairX 11 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem p5 : block 20 pairX 28 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem p6 : block 48 pairX 94 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem valid : block 1 pairX 141 = true :=
  (merge (a:=1) (n:=47) (m:=94) (merge (a:=1) (n:=19) (m:=28) (merge (a:=1) (n:=8) (m:=11) (merge (a:=1) (n:=4) (m:=4) (merge (a:=1) (n:=2) (m:=2) (merge (a:=1) (n:=1) (m:=1) p0 p1) p2) p3) p4) p5) p6)

end Deviation

namespace Deviation
open ArithmeticFunction

lemma Profile.split {l n t s : ℕ} (h : Profile l n t s) (ht : 2 ≤ t) :
    ∃ p b a u v, p.Prime ∧ 2 ≤ b ∧ l ≤ geo p b ∧ Profile (geo p b) a u v ∧
      n = p^(b-1)*a ∧ t = b*u ∧ s = geo p b*v := by
  cases h with
  | unit => omega
  | step hp hb hl tail => exact ⟨_,_,_,_,_,hp,hb,hl,tail,rfl,rfl,rfl⟩

lemma Profile.finish {l n t s : ℕ} (h : Profile l n t s) (ht : t = 1) :
    n = 1 ∧ s = 1 := by
  cases h with
  | unit => exact ⟨rfl,rfl⟩
  | @step _ _ b _ u _ _ hb _ tail =>
    have : b ≤ b*u := Nat.le_mul_of_pos_right _ tail.bounds.2.1
    omega

lemma Profile.prime {l n s : ℕ} (h : Profile l n 2 s) :
    n.Prime ∧ s = n+1 := by
  obtain ⟨p,b,a,t,u,hp,hb,_,tail,en,et,es⟩ := h.split (by decide)
  have : b ≤ b*t := Nat.le_mul_of_pos_right _ tail.bounds.2.1
  obtain rfl : 2=b := by omega
  obtain ⟨rfl,rfl⟩ := tail.finish (by omega)
  rw [geo_two hp.two_le] at es
  simpa [en,es] using hp

-- uses note #2503966
set_option maxHeartbeats 2000000 in
lemma smallCubeSieve : ∀ q : Fin 465, 2 ≤ q.val →
    let s := (q.val+1)*(q.val^2+1)
    (Nat.sqrt s)^2 = s → q.val = 7 := by decide +kernel

lemma reject_cube {p y w : ℕ} (hp : p.Prime) (lim : p^3 ≤ 100000000)
    (e : geo p 4 = y^2) (hw : (p^3+1)*y = w^2) : False := by
  have hi : p < 2 + 463 := by
    by_contra! h
    exact (by decide : ¬465^3 ≤ 100000000) ((Nat.pow_le_pow_left h 3).trans lim)
  have sum : geo p 4 = (p+1)*(p^2+1) := by
    rw [geo_eq hp.two_le]
    simp [Finset.sum_range_succ]
    ring
  rw [sum] at e
  have seven : p = 7 := by
    apply smallCubeSieve ⟨p,hi⟩ hp.two_le
    change (Nat.sqrt ((p+1)*(p^2+1)))^2 = (p+1)*(p^2+1)
    rw [e,Nat.sqrt_eq']
  subst p
  have twenty : y = 20 :=
    (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp (e.symm.trans (by decide))
  subst y
  exact excluded_sound (by decide +kernel) w hw

lemma reject_four {n y w : ℕ} (lim : n ≤ 100000000)
    (card : n.divisors.card = 4) (prof : Profile 3 n 4 (y^2))
    (upper : y^2 ≤ 4*100000000) (hw : (n+1)*y = w^2) : False := by
  obtain ⟨p,b,a,t,s,hp,hb,_,tail,en,et,es⟩ := prof.split (by decide)
  have hy : y ≤ 20000 := by
    by_contra! h
    exact (by decide : ¬20001^2 ≤ 4*100000000) ((Nat.pow_le_pow_left h 2).trans upper)
  have htb : 2*t ≤ b*t := Nat.mul_le_mul_right _ hb
  have tle : t ≤ 2 := by omega
  rcases eq_or_lt_of_le tle with rfl|l
  · have bb : b = 2 := by omega
    subst b
    obtain ⟨hq,rfl⟩ := tail.prime
    simp only [geo_two hp.two_le, Nat.reduceSub, pow_one] at es en
    have ne : p ≠ a := by
      rintro rfl
      rw [en,← sq,← sigma_zero_apply,sigma_zero_apply_prime_pow hp] at card
      omega
    rw [en] at lim hw
    exact twoPrimes valid hp hq ne lim hy es.symm hw
  have tt : t = 1 := by have := tail.bounds.2.1;omega
  obtain ⟨rfl,rfl⟩ := tail.finish tt
  subst t
  have bb : b = 4 := by omega
  subst b
  simp only [Nat.reduceSub,mul_one] at en es
  rw [en] at lim hw
  exact reject_cube hp lim es.symm hw

end Deviation

namespace Deviation

/-- Find a factor by ascending trial. The prime factors cannot exceed 843
on the remaining branch, but insufficient fuel simply fails the check. -/
def find (s : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun _ => 0) (fun _ f d => if s % d == 0 then d else f (d+1))

def times (p : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun _ => 0) (fun _ f s => if s % p == 0 then f (s/p) + 1 else 0)

def divisors : ℕ → ℕ → (ℕ → Bool) → Bool :=
  Nat.rec (fun s test => s == 1 && test 1) (fun _ f s test =>
    if s == 1 then test 1 else
    let p := find s 843 2
    let k := times p 32 s
    let q := p^k
    p != 0 && s % q == 0 &&
      f (s/q) (fun a => block 0 (fun i => test (a*p^i)) (k+1)))

/-- Invert a single geometric sum. The checker verifies the bracket
explicitly so it need not rely on the search being accurate. -/
def guess (b g : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun a => a) (fun k f a =>
    let m := a+(1 <<< k)
    f (if geo m b ≤ g then m else a))

def invert (b g : ℕ) (test : ℕ → Bool) : Bool :=
  if b == 2 then test (g-1)
  else if g < 2^b-1 then true else
    let p := guess b g (g.log2 / (b-1) + 1) 1
    2 ≤ p && geo p b ≤ g && g < geo (p+1) b && (geo p b != g || test p)

def last (y n : ℕ) : Bool :=
  100000000 < n || (n == 311903 && y == 24) || excluded ((n+1)*y)

def search (y : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ _ _ => false) (fun _ rec l a t s =>
    invert t s (fun p => bad p || last y (a*p^(t-1))) &&
    (t < 4 || s < l*l ||
      divisors 4 s (fun g => g < l || s < g*g ||
        block 2 (fun b => t%b != 0 || invert b g (fun p =>
          bad p || rec g (a*p^(b-1)) (t/b) (s/g))) (t/2-1))))

def caseY (e y : ℕ) : Bool := search y 6 3 1 (2*e) (y^e)

end Deviation

namespace Deviation

lemma findNext (s f i : ℕ) :
    find s (f+1) i = if s % i == 0 then i else find s f (i+1) := rfl

lemma findSpec {s f i : ℕ} (h : find s f i ≠ 0) :
    i ≤ find s f i ∧ find s f i ∣ s ∧ ∀ q, i ≤ q → q < find s f i → ¬q ∣ s := by
  induction f generalizing i with
  | zero => exact (h rfl).elim
  | succ f ih =>
    rw [findNext] at h ⊢
    split at h
    · rename_i he
      rw [if_pos he]
      exact ⟨le_rfl,Nat.dvd_of_mod_eq_zero (eq_of_beq he),fun q lo hi => by omega⟩
    · rename_i he
      rw [if_neg he]
      obtain ⟨l,d,small⟩ := ih h
      refine ⟨by omega,d,?_⟩
      intro q lo hi
      by_cases e : q = i
      · subst q
        exact fun hd => he (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd))
      exact small q (by omega) hi

lemma findPrime {s f : ℕ} (h : find s f 2 ≠ 0) : (find s f 2).Prime := by
  obtain ⟨l,d,small⟩ := findSpec h
  by_contra np
  obtain ⟨q,dv,lo,hi⟩ := Nat.exists_dvd_of_not_prime2 l np
  exact small q lo hi (dvd_trans dv d)

lemma divisorsNext (s k : ℕ) (test : ℕ → Bool) :
    divisors (k+1) s test = (if s == 1 then test 1 else
      let p := find s 843 2
      let j := times p 32 s
      let q := p^j
      p != 0 && s % q == 0 &&
        divisors k (s/q) (fun a => block 0 (fun i => test (a*p^i)) (j+1))) := rfl

lemma covers {s k d : ℕ} {test : ℕ → Bool}
    (h : divisors k s test = true) (hd : d ∣ s) : test d = true := by
  induction k generalizing s d test with
  | zero =>
    change (s == 1 && test 1) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1] at hd
    exact (Nat.dvd_one.mp hd).symm ▸ h.2
  | succ k ih =>
    rw [divisorsNext] at h
    split at h
    · rename_i eq
      rw [eq_of_beq eq] at hd
      rwa [Nat.dvd_one.mp hd]
    simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at h
    let p := find s 843 2
    let j := times p 32 s
    have hp : p.Prime := findPrime h.1.1
    have dv : p^j ∣ s := Nat.dvd_of_mod_eq_zero h.1.2
    have ha : d ∣ (s/p^j)*p^j := by rwa [Nat.div_mul_cancel dv]
    obtain ⟨a,b,da,db,rfl⟩ := Nat.dvd_mul.mp ha
    obtain ⟨i,li,rfl⟩ := (Nat.dvd_prime_pow hp).mp db
    have blockOk : block 0 (fun r => test (a*p^r)) (j+1) = true :=
      ih (s:=s/p^j) (d:=a) (test:=fun c => block 0 (fun r => test (c*p^r)) (j+1)) h.2 da
    exact each (p:=fun r => test (a*p^r)) (j:=i) blockOk (Nat.zero_le i) (by omega)

lemma invertSound {b p : ℕ} {test : ℕ → Bool} (hp : 2 ≤ p) (hb : 2 ≤ b)
    (h : invert b (geo p b) test = true) : test p = true := by
  by_cases eq : b = 2
  · subst b
    simpa [invert,geo_two hp] using h
  have base : 2^b-1 ≤ geo p b := by
    have lo : geo 2 b ≤ geo p b := by
      rcases hp.eq_or_lt with rfl|lt
      · exact le_rfl
      exact (geo_lt (by decide) hb lt).le
    simpa [geo] using lo
  let j := guess b (geo p b) ((geo p b).log2 / (b-1) + 1) 1
  simp only [invert,beq_iff_eq,if_neg eq,if_neg (Nat.not_lt.mpr base),
    Bool.and_eq_true,decide_eq_true_eq] at h
  have hj : 2 ≤ j := h.1.1.1
  have same : j = p := by
    rcases lt_trichotomy j p with lt|he|gt
    · have le : geo (j+1) b ≤ geo p b := by
        rcases Nat.eq_or_lt_of_le (show j+1 ≤ p by omega) with he|la
        · exact le_of_eq (congrArg (fun z => geo z b) he)
        exact (geo_lt (by omega) hb la).le
      exact (not_lt_of_ge le h.1.2).elim
    · exact he
    · exact (not_lt_of_ge h.1.1.2 (geo_lt hp hb gt)).elim
  have fin : (geo j b != geo p b || test j) = true := h.2
  simpa [same] using fin

lemma lastSound {n y w : ℕ} (lim : n ≤ 100000000)
    (hw : (n+1)*y = w^2) (h : last y n = true) : n = 311903 ∧ y = 24 := by
  simp only [last,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with (l|answer)|no
  · omega
  · exact answer
  · exact (excluded_sound no w hw).elim

end Deviation

namespace Deviation

lemma inRange {m e y : ℕ} (lo : 2 ≤ y) (bound : y^e ≤ 2*e*100000000)
    (cert : block 2 (caseY e) m = true)
    (cut : 2*e*100000000 < (2+m)^e) : caseY e y = true := by
  apply each cert lo
  exact lt_of_not_ge fun h => (Nat.not_lt_of_le ((Nat.pow_le_pow_left h e).trans bound)) cut



set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y3_0 : block 2 (caseY 3) 100 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y3_1 : block 102 (caseY 3) 100 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y3_2 : block 202 (caseY 3) 100 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y3_3 : block 302 (caseY 3) 100 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y3_4 : block 402 (caseY 3) 100 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y3_5 : block 502 (caseY 3) 100 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y3_6 : block 602 (caseY 3) 100 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y3_7 : block 702 (caseY 3) 100 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y3_8 : block 802 (caseY 3) 42 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem check3 : block 2 (caseY 3) 842 = true :=
  (merge (a:=2) (n:=800) (m:=42) (merge (a:=2) (n:=700) (m:=100) (merge (a:=2) (n:=600) (m:=100) (merge (a:=2) (n:=500) (m:=100) (merge (a:=2) (n:=400) (m:=100) (merge (a:=2) (n:=300) (m:=100) (merge (a:=2) (n:=200) (m:=100) (merge (a:=2) (n:=100) (m:=100) y3_0 y3_1) y3_2) y3_3) y3_4) y3_5) y3_6) y3_7) y3_8)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y4_0 : block 2 (caseY 4) 30 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y4_1 : block 32 (caseY 4) 30 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y4_2 : block 62 (caseY 4) 30 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y4_3 : block 92 (caseY 4) 30 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y4_4 : block 122 (caseY 4) 30 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y4_5 : block 152 (caseY 4) 17 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem check4 : block 2 (caseY 4) 167 = true :=
  (merge (a:=2) (n:=150) (m:=17) (merge (a:=2) (n:=120) (m:=30) (merge (a:=2) (n:=90) (m:=30) (merge (a:=2) (n:=60) (m:=30) (merge (a:=2) (n:=30) (m:=30) y4_0 y4_1) y4_2) y4_3) y4_4) y4_5)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y5_0 : block 2 (caseY 5) 20 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y5_1 : block 22 (caseY 5) 20 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y5_2 : block 42 (caseY 5) 20 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y5_3 : block 62 (caseY 5) 2 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem check5 : block 2 (caseY 5) 62 = true :=
  (merge (a:=2) (n:=60) (m:=2) (merge (a:=2) (n:=40) (m:=20) (merge (a:=2) (n:=20) (m:=20) y5_0 y5_1) y5_2) y5_3)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y6_0 : block 2 (caseY 6) 12 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y6_1 : block 14 (caseY 6) 12 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y6_2 : block 26 (caseY 6) 7 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem check6 : block 2 (caseY 6) 31 = true :=
  (merge (a:=2) (n:=24) (m:=7) (merge (a:=2) (n:=12) (m:=12) y6_0 y6_1) y6_2)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y7_0 : block 2 (caseY 7) 12 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y7_1 : block 14 (caseY 7) 7 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem check7 : block 2 (caseY 7) 19 = true :=
  (merge (a:=2) (n:=12) (m:=7) y7_0 y7_1)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y8_0 : block 2 (caseY 8) 8 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y8_1 : block 10 (caseY 8) 5 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem check8 : block 2 (caseY 8) 13 = true :=
  (merge (a:=2) (n:=8) (m:=5) y8_0 y8_1)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y9_0 : block 2 (caseY 9) 6 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y9_1 : block 8 (caseY 9) 3 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem check9 : block 2 (caseY 9) 9 = true :=
  (merge (a:=2) (n:=6) (m:=3) y9_0 y9_1)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y10_0 : block 2 (caseY 10) 6 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y10_1 : block 8 (caseY 10) 1 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem check10 : block 2 (caseY 10) 7 = true :=
  (merge (a:=2) (n:=6) (m:=1) y10_0 y10_1)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y11_0 : block 2 (caseY 11) 6 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem check11 : block 2 (caseY 11) 6 = true :=
  y11_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y12_0 : block 2 (caseY 12) 5 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem check12 : block 2 (caseY 12) 5 = true :=
  y12_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y13_0 : block 2 (caseY 13) 4 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem check13 : block 2 (caseY 13) 4 = true :=
  y13_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y14_0 : block 2 (caseY 14) 3 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem check14 : block 2 (caseY 14) 3 = true :=
  y14_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y15_0 : block 2 (caseY 15) 3 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem check15 : block 2 (caseY 15) 3 = true :=
  y15_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y16_0 : block 2 (caseY 16) 2 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem check16 : block 2 (caseY 16) 2 = true :=
  y16_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y17_0 : block 2 (caseY 17) 2 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem check17 : block 2 (caseY 17) 2 = true :=
  y17_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y18_0 : block 2 (caseY 18) 2 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem check18 : block 2 (caseY 18) 2 = true :=
  y18_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y19_0 : block 2 (caseY 19) 2 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem check19 : block 2 (caseY 19) 2 = true :=
  y19_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y20_0 : block 2 (caseY 20) 2 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem check20 : block 2 (caseY 20) 2 = true :=
  y20_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y21_0 : block 2 (caseY 21) 1 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem check21 : block 2 (caseY 21) 1 = true :=
  y21_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y22_0 : block 2 (caseY 22) 1 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem check22 : block 2 (caseY 22) 1 = true :=
  y22_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y23_0 : block 2 (caseY 23) 1 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem check23 : block 2 (caseY 23) 1 = true :=
  y23_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y24_0 : block 2 (caseY 24) 1 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem check24 : block 2 (caseY 24) 1 = true :=
  y24_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y25_0 : block 2 (caseY 25) 1 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem check25 : block 2 (caseY 25) 1 = true :=
  y25_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y26_0 : block 2 (caseY 26) 1 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem check26 : block 2 (caseY 26) 1 = true :=
  y26_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y27_0 : block 2 (caseY 27) 1 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem check27 : block 2 (caseY 27) 1 = true :=
  y27_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y28_0 : block 2 (caseY 28) 1 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem check28 : block 2 (caseY 28) 1 = true :=
  y28_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y29_0 : block 2 (caseY 29) 1 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem check29 : block 2 (caseY 29) 1 = true :=
  y29_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y30_0 : block 2 (caseY 30) 1 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem check30 : block 2 (caseY 30) 1 = true :=
  y30_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y31_0 : block 2 (caseY 31) 1 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem check31 : block 2 (caseY 31) 1 = true :=
  y31_0

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem y32_0 : block 2 (caseY 32) 1 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem check32 : block 2 (caseY 32) 1 = true :=
  y32_0
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem checked {e y : ℕ} (lo : 3 ≤ e) (hi : e ≤ 32) (hy : 2 ≤ y)
    (bound : y^e ≤ 2*e*100000000) : caseY e y = true := by
  interval_cases e
  · exact inRange hy bound check3 (by decide +kernel)
  · exact inRange hy bound check4 (by decide +kernel)
  · exact inRange hy bound check5 (by decide +kernel)
  · exact inRange hy bound check6 (by decide +kernel)
  · exact inRange hy bound check7 (by decide +kernel)
  · exact inRange hy bound check8 (by decide +kernel)
  · exact inRange hy bound check9 (by decide +kernel)
  · exact inRange hy bound check10 (by decide +kernel)
  · exact inRange hy bound check11 (by decide +kernel)
  · exact inRange hy bound check12 (by decide +kernel)
  · exact inRange hy bound check13 (by decide +kernel)
  · exact inRange hy bound check14 (by decide +kernel)
  · exact inRange hy bound check15 (by decide +kernel)
  · exact inRange hy bound check16 (by decide +kernel)
  · exact inRange hy bound check17 (by decide +kernel)
  · exact inRange hy bound check18 (by decide +kernel)
  · exact inRange hy bound check19 (by decide +kernel)
  · exact inRange hy bound check20 (by decide +kernel)
  · exact inRange hy bound check21 (by decide +kernel)
  · exact inRange hy bound check22 (by decide +kernel)
  · exact inRange hy bound check23 (by decide +kernel)
  · exact inRange hy bound check24 (by decide +kernel)
  · exact inRange hy bound check25 (by decide +kernel)
  · exact inRange hy bound check26 (by decide +kernel)
  · exact inRange hy bound check27 (by decide +kernel)
  · exact inRange hy bound check28 (by decide +kernel)
  · exact inRange hy bound check29 (by decide +kernel)
  · exact inRange hy bound check30 (by decide +kernel)
  · exact inRange hy bound check31 (by decide +kernel)
  · exact inRange hy bound check32 (by decide +kernel)

end Deviation

namespace Deviation

lemma searchNext (y fuel l a t s : ℕ) :
    search y (fuel+1) l a t s =
    (invert t s (fun p => bad p || last y (a*p^(t-1))) &&
    (t < 4 || s < l*l ||
      divisors 4 s (fun g => g < l || s < g*g ||
        block 2 (fun b => t%b != 0 || invert b g (fun p =>
          bad p || search y fuel g (a*p^(b-1)) (t/b) (s/g))) (t/2-1)))) := rfl

lemma Profile.low {l n t s : ℕ} (prof : Profile l n t s) (ht : 2 ≤ t) : l ≤ s := by
  obtain ⟨p,b,i,u,v,_,_,hl,tail,_,_,rfl⟩ := prof.split ht
  exact hl.trans (Nat.le_mul_of_pos_right _ tail.bounds.2.2)

lemma searchSound {fuel y l a n t s w : ℕ} (prof : Profile l n t s) (ht : 2 ≤ t)
    (h : search y fuel l a t s = true) (lim : a*n ≤ 100000000)
    (hw : (a*n+1)*y = w^2) : a*n = 311903 ∧ y = 24 := by
  induction fuel generalizing l a n t s with
  | zero => exact Bool.false_ne_true h |>.elim
  | succ fuel ih =>
    rw [searchNext,Bool.and_eq_true] at h
    obtain ⟨p,b,m,u,v,hp,hb,hl,tail,rfl,rfl,rfl⟩ := prof.split ht
    by_cases hu : u = 1
    · obtain ⟨rfl,rfl⟩ := tail.finish hu
      have single := h.1
      simp only [hu,mul_one] at single lim hw ⊢
      have ok := invertSound hp.two_le hb single
      simp only [prime_ok hp,Bool.false_or] at ok
      exact lastSound lim hw ok
    have pos := tail.bounds.2.1
    have lower := tail.low (by omega)
    have bg : 0 < geo p b := lt_of_lt_of_le (by decide) (geo_base hp.two_le hb)
    have bt : 4 ≤ b*u := Nat.mul_le_mul hb (by omega : 2 ≤ u)
    have bs : geo p b * geo p b ≤ geo p b * v := Nat.mul_le_mul_left _ lower
    have bl : l*l ≤ geo p b * v := (Nat.mul_le_mul hl hl).trans bs
    have cont := h.2
    simp only [Bool.or_eq_true,decide_eq_true_eq,Nat.not_lt.mpr bt,Nat.not_lt.mpr bl,
      false_or] at cont
    have chunk := covers cont (dvd_mul_right (geo p b) v)
    simp only [Bool.or_eq_true,decide_eq_true_eq,Nat.not_lt.mpr hl,Nat.not_lt.mpr bs,
      false_or] at chunk
    have half : b ≤ b*u/2 :=
      (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (Nat.mul_le_mul_left _ (by omega))
    have it := each chunk hb (by omega)
    simp only [Nat.mul_mod_right,bne_self_eq_false,Bool.false_or] at it
    have sub := invertSound hp.two_le hb it
    simp only [prime_ok hp,Bool.false_or,Nat.mul_div_cancel_left _ (by omega : 0 < b),
      Nat.mul_div_cancel_left _ bg] at sub
    rw [← Nat.mul_assoc] at lim hw ⊢
    exact ih tail (by omega) sub lim hw

end Deviation

open Deviation in
theorem OMA.solution : OMA.R_oeis_a236025_R1.H2 := by
  intro k r u n _ _ hn hp lim en es
  obtain ⟨e,y,w,lo,hi,hy,upper,card,prof,hw,score⟩ := classification hn hp lim en es
  rcases lo.eq_or_lt with rfl|gt
  · exact (reject_four lim card prof upper hw).elim
  have ans := searchSound (a:=1) (fuel:=6) (y:=y) prof (by omega) (checked gt hi hy upper)
    (by simpa only [one_mul] using lim) (w:=w) (by simpa only [one_mul] using hw)
  rw [one_mul] at ans
  obtain ⟨rfl,rfl⟩ := ans
  have ww : w = 2736 := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp hw.symm
  omega
