import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R2_H2_R2

/-!
# Complementary odd divisors in the Gaussian factors of a fixed-core balance

For a binary exponent a = 2m with m odd, all fixed forced ordinary primes
can be removed at once, independently of a. The remaining numerator is a
power of two and the remaining odd charge d divides the original core c.
Every sufficiently large balance allocates a proper divisor e of d to the
first Gaussian factor and d/e to the other. In particular the admissible
exponents are bounded for every core whose resulting charge is one or prime.

Counting the separated Gaussian layer divisors also gives Ω(m) ≤ Ω(c)+1
for every original balance, counting prime factors with multiplicity.
The analogous inequality is imposed on the normalized charge.

The second hypothesis asks only about the two explicit Gaussian component
equations with their exact binary-index relation and divisor inequality.
For reduced charge at most 301 a binary exponent is at most 198. For
larger charges the first component avoids 77 explicit divisors; any
remaining prime square with prime at least 100000 requires ordinary 3,
which forces 5 to divide the core and 3 to divide neither the core nor U.
The two prime-square forests are separated by the complete list of their
42 ordinary prefixes up to 655. If d=pq with p and q prime, p at least
10^17, and p≤q≤(1+10^(-18))p, then a≤4 max(80,clog₂(32d²))−2.
In particular this handles every prime square above the indicated prime cutoff.
For d≤301 the verified factor table through a=198 rules out every eligible direct seed.
The proof separates two disjoint ordinary forests at ratios 5/4 and 5/8
to absolute tolerance 10^(-15). Other composite charges remain open.

The Gaussian factorization, dyadic weight, component and Mersenne-leaf proofs
reuse work of dogaozden, TexanJimBo (PR 59230), futurum-dev (PR 65946),
VestigeClub (PR 46557), adammcarter, and the earlier fixed-core reductions.
The odd-core factorization follows Denyven (PR 45259).
-/


namespace Erdos1052.AurifeuilleTower




lemma cast_F (n : ℕ) : ((((⟨1,1⟩ : GaussianInt)^n-1).norm.natAbs) : ℤ) = ((⟨1,1⟩ : GaussianInt) ^ n - 1).norm :=
  Int.natAbs_of_nonneg (GaussianInt.norm_nonneg _)

lemma cast_G (n : ℕ) : ((((⟨1,1⟩ : GaussianInt)^n+1).norm.natAbs) : ℤ) = ((⟨1,1⟩ : GaussianInt) ^ n + 1).norm :=
  Int.natAbs_of_nonneg (GaussianInt.norm_nonneg _)

/-- Norms preserve divisibility in the Gaussian integers. -/
lemma norm_dvd {u v : GaussianInt} (h : u ∣ v) : u.norm.natAbs ∣ v.norm.natAbs := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨k.norm.natAbs, by rw [Zsqrtd.norm_mul, Int.natAbs_mul]⟩

theorem factor_dvd {n m : ℕ} (h : n ∣ m) : (((⟨1,1⟩ : GaussianInt)^n-1).norm.natAbs) ∣ (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs) :=
  norm_dvd (dvd_pow_sub_one_of_dvd h)

theorem other_factor_dvd (n k : ℕ) (hk : Odd k) : (((⟨1,1⟩ : GaussianInt)^n+1).norm.natAbs) ∣ (((⟨1,1⟩ : GaussianInt)^(n * k)+1).norm.natAbs) := by
  apply norm_dvd
  simpa [pow_mul] using hk.add_dvd_pow_add_pow ((⟨1,1⟩ : GaussianInt) ^ n) (1 : GaussianInt)

theorem factor_pair {n : ℕ} (hn : Odd n) : (((⟨1,1⟩ : GaussianInt)^n-1).norm.natAbs) * (((⟨1,1⟩ : GaussianInt)^n+1).norm.natAbs) = 4 ^ n + 1 := by
  obtain ⟨k, hk⟩ := hn
  have hshape : n = 2 * k + 1 := by omega
  have h4 : (⟨1,1⟩ : GaussianInt) ^ 4 = ((-4 : ℤ) : GaussianInt) := by decide
  have h2 : (⟨1,1⟩ : GaussianInt) ^ 2 = (⟨0, 2⟩ : GaussianInt) := by decide
  have hprod : ((⟨1,1⟩ : GaussianInt) ^ n - 1) * ((⟨1,1⟩ : GaussianInt) ^ n + 1) = (⟨1,1⟩ : GaussianInt) ^ (4 * k) * (⟨1,1⟩ : GaussianInt) ^ 2 - 1 := by
    rw [← pow_add, show 4*k+2 = n*2 by omega, pow_mul]
    ring
  apply Int.ofNat_injective
  change (((((⟨1,1⟩ : GaussianInt)^n-1).norm.natAbs) * (((⟨1,1⟩ : GaussianInt)^n+1).norm.natAbs) : ℕ) : ℤ) = ((4 ^ n + 1 : ℕ) : ℤ)
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]
  rw [cast_F, cast_G, ← Zsqrtd.norm_mul, hprod, pow_mul, h4, ← Int.cast_pow, h2]
  rw [hshape, pow_add, pow_mul]
  simp [Zsqrtd.norm, Zsqrtd.re_mul, Zsqrtd.im_mul, sq]
  ring_nf
  rw [show (16 : ℤ) ^ k = (-4 : ℤ)^k * (-4 : ℤ)^k by rw [← mul_pow]; norm_num]
  have hreal : ((-4 : GaussianInt) ^ k).re = (-4 : ℤ)^k := by
    change (((-4 : ℤ) : GaussianInt)^k).re = _
    rw [← Int.cast_pow, Zsqrtd.re_intCast]
  have himag : ((-4 : GaussianInt) ^ k).im = 0 := by
    change (((-4 : ℤ) : GaussianInt)^k).im = _
    rw [← Int.cast_pow, Zsqrtd.im_intCast]
  rw [hreal, himag]
  ring

private lemma coordinates_of_odd_power (j : ℕ) :
    ((((⟨1,1⟩ : GaussianInt) ^ (2*j+1)).re = (2 : ℤ)^j) ∨ ((⟨1,1⟩ : GaussianInt) ^ (2*j+1)).re = -(2 : ℤ)^j) ∧
    ((((⟨1,1⟩ : GaussianInt) ^ (2*j+1)).im = (2 : ℤ)^j) ∨ ((⟨1,1⟩ : GaussianInt) ^ (2*j+1)).im = -(2 : ℤ)^j) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 2*(j+1)+1=(2*j+1)+2 by omega, pow_add,
      show (⟨1,1⟩ : GaussianInt)^2=(⟨0,2⟩ : GaussianInt) by decide, Zsqrtd.re_mul, Zsqrtd.im_mul, pow_succ (2:ℤ)]
    simp only [mul_zero, neg_one_mul, zero_add, add_zero]
    rcases ih with ⟨hr | hr, hi | hi⟩ <;> rw [hr, hi] <;> simp

/-- The two coherent Gaussian factors have the two opposite deviations from 2^m+1. -/
theorem opposite_deviations {m j : ℕ} (e : m=2*j+1) :
    ((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs) + 2^(j+1) = 2^m+1 ∧ (((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs) = 2^m+1+2^(j+1)) ∨
    ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs) + 2^(j+1) = 2^m+1 ∧ (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs) = 2^m+1+2^(j+1)) := by
  let x := (⟨1,1⟩ : GaussianInt)^m
  have hn : x.norm = (2:ℤ)^m := by
    change (Zsqrtd.normMonoidHom ((⟨1,1⟩ : GaussianInt)^m)) = _
    rw [map_pow, show Zsqrtd.normMonoidHom (⟨1,1⟩ : GaussianInt) = 2 by decide]
  have hf : ((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs) : ℤ) = x.norm + 1 - 2*x.re := by
    rw [cast_F]; change (x-1).norm = _
    simp [Zsqrtd.norm]
    ring
  have hg : ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs) : ℤ) = x.norm + 1 + 2*x.re := by
    rw [cast_G]; change (x+1).norm = _
    simp [Zsqrtd.norm]
    ring
  have signs : x.re = (2 : ℤ)^j ∨ x.re = -(2 : ℤ)^j := by
    dsimp [x]; rw [e]; exact (coordinates_of_odd_power j).1
  rw [hn] at hf hg
  push_cast at hf hg
  rcases signs with h | h
  · left; rw [h] at hf hg
    constructor <;> zify <;> rw [pow_succ] <;> linarith
  · right; rw [h] at hf hg
    constructor <;> zify <;> rw [pow_succ] <;> linarith

end Erdos1052.AurifeuilleTower

namespace OMA.GaussianWeight
open Finset
theorem rounding_majorant (l : List ℕ) : l.prod ≤ 2^(l.map (Nat.clog 2)).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons, pow_add]
    exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) p) ih

section

variable {w : ℕ → ℕ}

theorem weight_mul (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (x*y) = w x + w y := by
  rw [shape, shape, shape]
  simpa using ((Nat.perm_primeFactorsList_mul hx hy).map (Nat.clog 2)).sum_eq

theorem weight_prime (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    {p : ℕ} (hp : p.Prime) : w p = Nat.clog 2 p := by
  simp [shape, Nat.primeFactorsList_prime hp]

theorem le_weight_power (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    {n : ℕ} (hn : n ≠ 0) : n ≤ 2^(w n) := by
  rw [shape]
  simpa [Nat.prod_primeFactorsList hn] using rounding_majorant n.primeFactorsList

theorem shift_bound (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    (p : ℕ) : Nat.clog 2 p ≤ w (1+p) :=
  (Nat.clog_le_iff_le_pow (by decide)).mpr
    ((by omega : p ≤ 1+p).trans (le_weight_power shape (by omega)))

theorem weight_prod (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    (S : Finset ℕ) (f : ℕ → ℕ) (hn : ∀ p ∈ S, f p ≠ 0) :
    w (∏ p ∈ S, f p) = ∑ p ∈ S, w (f p) := by
  induction S using Finset.induction_on with
  | empty => simp [shape]
  | @insert p S h ih =>
    have hS : ∀ q ∈ S, f q ≠ 0 := fun q hq => hn q (mem_insert_of_mem hq)
    rw [prod_insert h, sum_insert h, weight_mul shape (hn p (mem_insert_self _ _))
      (prod_ne_zero_iff.mpr hS), ih hS]

theorem weight_two_pow (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    (a : ℕ) : w (2^a) = a := by
  induction a with
  | zero => simp [shape]
  | succ a ih =>
    rw [pow_succ, weight_mul shape (by positivity) (by decide), ih, weight_prime shape Nat.prime_two]
    rfl

theorem weight_balance (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    {c a V : ℕ} {S : Finset ℕ} (hc : c ≠ 0) (hV : V ≠ 0)
    (hp : ∀ p ∈ S, p.Prime)
    (bal : (2^a+1)*V*(∏ p ∈ S, (1+p)) = 2^(a+1)*c*(∏ p ∈ S,p)) :
    w (2^a+1) + w V + (∑ p ∈ S, w (1+p)) = a+1+w c+(∑ p ∈ S, Nat.clog 2 p) := by
  have h := congrArg w bal
  have hP : (∏ p ∈ S, p) ≠ 0 := prod_ne_zero_iff.mpr (fun p h => (hp p h).ne_zero)
  have hQ : (∏ p ∈ S, (1+p)) ≠ 0 := prod_ne_zero_iff.mpr (fun p _ => by omega)
  rw [weight_mul shape (x := (2^a+1)*V) (mul_ne_zero (by positivity) hV) hQ,
      weight_mul shape (x := 2^a+1) (by positivity) hV, weight_mul shape (x := 2^(a+1)*c) (mul_ne_zero (by positivity) hc) hP,
      weight_mul shape (x := 2^(a+1)) (by positivity) hc, weight_two_pow shape,
      weight_prod shape S (fun p => 1+p) (fun _ _ => by omega),
      weight_prod shape S (fun p => p) (fun p h => (hp p h).ne_zero)] at h
  have primes : (∑ p ∈ S, w p) = ∑ p ∈ S, Nat.clog 2 p :=
    sum_congr rfl (fun p hs => weight_prime shape (hp p hs))
  omega

end
end OMA.GaussianWeight

namespace OMA.GaussianWeight
open Finset
open Erdos1052.AurifeuilleTower


private theorem major (n : ℕ) (hn : n≠0) : n ≤ 2^((n.primeFactorsList.map (Nat.clog 2)).sum) := le_weight_power (fun _ => rfl) hn
/-- A dyadic majorant of a lower Aurifeuillean conjugate is sharp only
at a prime. The deficit `delta` satisfies `delta² = 2*D−1`. Every prime
divisor of `D` is 1 modulo 4 and therefore misses its next dyadic power
by at least three. -/
theorem prime_of_square_deficit {D delta M : ℕ} (nontriv : 1<D) (oddD : Odd D)
    (near : 2^M=D+delta) (sq : delta^2+1=2*D) (weight : (D.primeFactorsList.map (Nat.clog 2)).sum≤M) : D.Prime := by
  by_contra npr
  let t := D.minFac
  have pt : t.Prime := Nat.minFac_prime (by omega)
  have div : t ∣ D := Nat.minFac_dvd _
  have t2 : t≠2 := by
    intro h
    exact (Nat.not_even_iff_odd.mpr oddD) (even_iff_two_dvd.mpr (h ▸ div))
  have ot := Nat.odd_iff.mp (pt.odd_of_ne_two t2)
  have hdiv : t∣delta^2+1 := sq ▸ div.mul_left 2
  let : Fact t.Prime := ⟨pt⟩
  have modr : t%4≠3 := ZMod.mod_four_ne_three_of_sq_eq_neg_one (p:=t) (y:=(delta:ZMod t)) (by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
    push_cast at h
    linear_combination h)
  let e := Nat.clog 2 t
  have major_t : t ≤ 2^e := Nat.le_pow_clog (by decide) _
  have etwo : 2≤e := by
    by_contra! h
    have small := Nat.pow_le_pow_right (by decide : 0<2) (show e≤1 by omega)
    norm_num at small
    have lower := pt.two_le
    omega
  have fits : t+3 ≤ 2^e := by
    have binary : 4∣2^e := by
      change (2:ℕ)^2 ∣ 2^e
      exact pow_dvd_pow 2 etwo
    omega
  obtain ⟨k,hk⟩ := div
  have kpos : 0<k := Nat.pos_of_ne_zero (fun z => by have h := hk; rw [z,mul_zero] at h; omega)
  have wt : (t.primeFactorsList.map (Nat.clog 2)).sum=e := weight_prime (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) pt
  have wD : (D.primeFactorsList.map (Nat.clog 2)).sum = e+(k.primeFactorsList.map (Nat.clog 2)).sum := by rw [hk,weight_mul (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) pt.ne_zero kpos.ne',wt]
  have prod_cap : 2^e * 2^((k.primeFactorsList.map (Nat.clog 2)).sum) ≤ D+delta := by
    rw [←pow_add,←wD,←near]
    exact Nat.pow_le_pow_right (by decide) weight
  have gap := Nat.mul_le_mul fits (major k kpos.ne')
  have small : 3*k ≤ delta := by nlinarith only [gap,prod_cap,hk]
  have mfac : t^2≤D := Nat.minFac_sq_le_self (by omega) npr
  have tk : t≤k := Nat.le_of_mul_le_mul_left (show t*t≤t*k by simpa [pow_two,hk] using mfac) pt.pos
  have mulhi := Nat.mul_le_mul_right k tk
  have squares := Nat.mul_le_mul small small
  nlinarith only [sq,hk,squares,mulhi,kpos]

theorem lower_conjugate_prime {j m D : ℕ} (hj : 0<j) (idx : m=2*j+1)
    (low : D+2^(j+1)=2^m+1) (wd : (D.primeFactorsList.map (Nat.clog 2)).sum ≤ m) : D.Prime := by
  let x : ℕ := 2^j
  have big : 2≤x := Nat.le_self_pow hj.ne' 2
  have power : 2^m=2*x^2 := by
    rw [idx,pow_succ,Nat.mul_comm 2 j,pow_mul]; ring
  have shape : D+2*x=2*x^2+1 := by simpa [power,pow_succ,x,Nat.mul_comm] using low
  let delta := 2*x-1
  have dl : delta+1=2*x := by dsimp [delta]; omega
  have nontriv : 1<D := by nlinarith only [shape,big,Nat.mul_le_mul_left x big]
  have parity : Odd D := Nat.odd_iff.mpr (by omega)
  apply prime_of_square_deficit nontriv parity (M:=m) (delta:=delta) (by omega) _ wd
  have h := congrArg (fun z : ℕ => z^2) dl
  nlinarith only [h,shape,dl]

/-- A nontrivial odd integer within a square-root gap below a dyadic
power can have additive ceiling weight at most that exponent only if prime. -/
theorem prime_near_dyadic {D delta M : ℕ} (nontriv : 1<D) (oddD : Odd D)
    (near : 2^M=D+delta) (gap : delta^2<D) (weight : (D.primeFactorsList.map (Nat.clog 2)).sum≤M) : D.Prime := by
  by_contra npr
  let t := D.minFac
  have pt : t.Prime := Nat.minFac_prime (by omega)
  have div : t∣D := Nat.minFac_dvd _
  have oddt := Nat.odd_iff.mp (oddD.of_dvd_nat div)
  let e := Nat.clog 2 t
  have major_t : t ≤ 2^e := Nat.le_pow_clog (by decide) _
  have posE : 0<e := by
    by_contra! h
    rw [show e=0 by omega,pow_zero] at major_t
    have low := pt.two_le
    omega
  have evenpow : 2∣2^e := dvd_pow_self _ posE.ne'
  have fits : t+1 ≤ 2^e := by omega
  obtain ⟨k,hk⟩ := div
  have kpos : 0<k := Nat.pos_of_ne_zero (fun z => by have h := hk; rw [z,mul_zero] at h; omega)
  have wt : (t.primeFactorsList.map (Nat.clog 2)).sum=e := weight_prime (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) pt
  have wD : (D.primeFactorsList.map (Nat.clog 2)).sum=e+(k.primeFactorsList.map (Nat.clog 2)).sum := by rw [hk,weight_mul (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) pt.ne_zero kpos.ne',wt]
  have prod_cap : 2^e * 2^((k.primeFactorsList.map (Nat.clog 2)).sum) ≤ D+delta := by
    rw [←pow_add,←wD,←near]
    exact Nat.pow_le_pow_right (by decide) weight
  have lower := Nat.mul_le_mul fits (major k kpos.ne')
  have kd : k≤delta := by nlinarith only [lower,prod_cap,hk]
  have mfac : t^2≤D := Nat.minFac_sq_le_self (by omega) npr
  have tk : t≤k := Nat.le_of_mul_le_mul_left (show t*t≤t*k by simpa [pow_two,hk] using mfac) pt.pos
  nlinarith only [Nat.mul_le_mul kd kd,Nat.mul_le_mul_right k tk,hk,gap]


end OMA.GaussianWeight

namespace Erdos1052.GaussianChainObstruction

/-- The Φ₆ factor in Φ₆(y⁵) is proper when y is a nontrivial power of two.
We use the polynomial expressions after translating y by one so that all
coefficients are natural numbers. -/
theorem multiple_of_five {l : ℕ} (hl : 5≤l) (hd : 5∣l) :
    ¬(2^l*(2^l-1)+1).Prime := by
  obtain ⟨k,hk⟩ := hd
  have kpos : 1≤k := by omega
  let t := 2^k-1
  have tk : 2^k=t+1 := by dsimp [t]; have := Nat.two_pow_pos k; omega
  have tpos : 1≤t := by have := Nat.pow_le_pow_right (by decide : 0<2) kpos; omega
  have powl : 2^l=(t+1)^5 := by rw [hk,Nat.mul_comm 5 k,pow_mul,tk]
  have subl : 2^l-1=t^5+5*t^4+10*t^3+10*t^2+5*t := by
    have h : 2^l=(t^5+5*t^4+10*t^3+10*t^2+5*t)+1 := by rw [powl]; ring
    omega
  let f := t^2+t+1
  let g := t^8+9*t^7+35*t^6+76*t^5+99*t^4+76*t^3+30*t^2+4*t+1
  have fac : 2^l*(2^l-1)+1=f*g := by rw [subl,powl]; dsimp [f,g]; ring
  have hf : 2≤f := by dsimp [f]; omega
  have hg : 1<g := by dsimp [g]; omega
  apply Nat.not_prime_of_dvd_of_lt (m:=f)
  · exact ⟨g,fac⟩
  · exact hf
  · rw [fac]; simpa using Nat.mul_lt_mul_of_pos_left hg (by omega : 0<f)

/-- The ten possible powers of 2 modulo 11 reach every nonzero residue.
Outside exponent 0 modulo 10 this supplies a composite term by u=10. -/
theorem eleven_witness {l : ℕ} (hl : 10≤l) (hn : ¬10∣l) :
    ∃ u : ℕ, 1≤u ∧ u≤10 ∧ 11∣2^u*(2^l-1)+1 ∧ 11<2^u*(2^l-1)+1 := by
  have table : ∀ r : Fin 10, r.val≠0 → ∃ u : Fin 11, 1≤u.val ∧
      (2:ZMod 11)^u.val*((2:ZMod 11)^r.val-1)+1=0 := by decide
  have eqmod : (2:ZMod 11)^l=(2:ZMod 11)^(l%10) := by
    calc
      _ = (2:ZMod 11)^(l%10+10*(l/10)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,show (2:ZMod 11)^10=1 by decide,one_pow,mul_one]
  obtain ⟨u,up,uz⟩ := table ⟨l%10,Nat.mod_lt _ (by decide)⟩
    (fun h => hn (Nat.dvd_of_mod_eq_zero h))
  have divisor : 11∣2^u.val*(2^l-1)+1 := by
    apply (ZMod.natCast_eq_zero_iff _ 11).mp
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub (Nat.one_le_pow _ _ (by decide : 0<2)),
      Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat,eqmod]
    exact uz
  have sl : 2^10 ≤ 2^l := Nat.pow_le_pow_right (by decide : 0<2) hl
  have growth := Nat.le_mul_of_pos_left (2^l-1) (Nat.two_pow_pos u.val)
  exact ⟨u.val,up,by have := u.isLt; omega,divisor,by norm_num at sl; omega⟩

theorem chain_obstruction {l : ℕ} (hl : 10≤l) :
    ∃ u : ℕ, 1≤u ∧ u≤l+1 ∧ ¬(2^u*(2^l-1)+1).Prime := by
  by_cases h : 10∣l
  · exact ⟨l,by omega,by omega,multiple_of_five (by omega) ((by decide : 5∣10).trans h)⟩
  obtain ⟨u,up,ub,div,big⟩ := eleven_witness hl h
  exact ⟨u,up,by omega,Nat.not_prime_of_dvd_of_lt div (by decide) big⟩

set_option maxRecDepth 8192 in
/-- The full chain consists of primes exactly when l=1, when it is 3,5. -/
theorem all_prime_iff {l : ℕ} :
    (∀ u : ℕ, 1≤u → u≤l+1 → (2^u*(2^l-1)+1).Prime) ↔ l=1 := by
  constructor
  · intro all
    by_contra ne
    by_cases hl : 10≤l
    · obtain ⟨u,lo,hi,comp⟩ := chain_obstruction hl
      exact comp (all u lo hi)
    let pick (j : Fin 10) : ℕ := if j.val=2 ∨ j.val=4 then 3 else if j.val=6 then 2 else 1
    have table : ∀ j : Fin 10, j.val≠1 → 1≤pick j ∧ pick j≤j.val+1 ∧
        ¬(2^(pick j)*(2^j.val-1)+1).Prime := by decide
    obtain ⟨lo,hi,comp⟩ := table ⟨l,by omega⟩ ne
    exact comp (all _ lo hi)
  · rintro rfl u lo hi
    interval_cases u <;> decide

end Erdos1052.GaussianChainObstruction

namespace Erdos1052.GaussianChainObstruction

set_option maxRecDepth 8192 in
/-- Among the final six terms of the lower-conjugate chain, one is composite.
For odd l its penultimate term already has divisor 3. -/
theorem composite_near_top {l : ℕ} (hl : 2 ≤ l) :
    ∃ v : ℕ, 1 ≤ v ∧ v ≤ l+1 ∧ l ≤ v+4 ∧ (Odd l → l ≤ v) ∧
      ¬(2^v*(2^l-1)+1).Prime := by
  by_cases small : l < 6
  · have tab : ∀ i : Fin 6, 2 ≤ i.val → ∃ v : Fin 7, 1 ≤ v.val ∧ v.val ≤ i.val+1 ∧
        i.val ≤ v.val+4 ∧ (Odd i.val → i.val ≤ v.val) ∧
        ¬(2^v.val*(2^i.val-1)+1).Prime := by decide
    obtain ⟨v,h⟩ := tab ⟨l,small⟩ hl
    exact ⟨v.val,h⟩
  by_cases twenty : 20 ∣ l
  · exact ⟨l,by omega,by omega,by omega,fun _ => le_rfl,
      multiple_of_five (by omega) ((by decide : 5∣20).trans twenty)⟩
  let k (r : ℕ) := if r%2=1 then 1 else if r=4 then 2 else if r=8 ∨ r=16 then 5 else 0
  let q (r : ℕ) := if r%2=1 then 3 else if r%4=2 then 5 else if r=12 then 41 else 11
  have tab : ∀ r : Fin 20, r.val≠0 → k r.val ≤ 5 ∧ 2 ≤ q r.val ∧ q r.val ≤ 41 ∧
      (r.val%2=1 → k r.val=1) ∧ (2 : ZMod (q r.val))^20=1 ∧
      (2 : ZMod (q r.val))^((r.val+21-k r.val)%20)*((2 : ZMod (q r.val))^r.val-1)+1=0 := by
    decide
  let r := l%20
  obtain ⟨kl,ql,qh,ko,period,zero⟩ := tab ⟨r,Nat.mod_lt _ (by decide)⟩
    (fun h => twenty (Nat.dvd_of_mod_eq_zero h))
  change k r ≤ 5 at kl
  change 2 ≤ q r at ql
  change q r ≤ 41 at qh
  change r%2=1 → k r=1 at ko
  let v := l+1-k r
  have vm : v%20=(r+21-k r)%20 := by dsimp [v,r] at *; omega
  have reduce (i : ℕ) : (2:ZMod (q r))^i=(2:ZMod (q r))^(i%20) := by
    calc
      _ = (2:ZMod (q r))^(i%20+20*(i/20)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,period,one_pow,mul_one]
  have dv : q r ∣ 2^v*(2^l-1)+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub (Nat.one_le_pow _ _ (by decide : 0<2)),
      Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat,reduce v,reduce l,vm]
    exact zero
  have pos : 2^6 ≤ 2^l := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  have lo := Nat.le_mul_of_pos_left (2^l-1) (Nat.two_pow_pos v)
  refine ⟨v,by simp only [v]; omega,by simp only [v]; omega,by simp only [v]; omega,?_,
    Nat.not_prime_of_dvd_of_lt dv ql (by norm_num at pos; omega)⟩
  intro odd
  have parity := Nat.odd_iff.mp odd
  have kr := ko (by dsimp [r]; omega)
  simp only [v]; omega

end Erdos1052.GaussianChainObstruction

namespace OMA.LocalChainDescent
open Finset
open OMA.GaussianWeight (prime_near_dyadic lower_conjugate_prime weight_mul weight_prime)

/-- A prime in the core occurs strictly above each known composite, provided the
lower conjugate and the shifted simple primes in this descending chain are tight. -/
theorem above_composite {l c : ℕ} (hl : 2≤l) {S : Finset ℕ} (hc : 0<c)
    (entry : ∀ {z : ℕ}, z.Prime → Odd z → z∣(2^(l+1)*(2^l-1)+1)*(∏p∈S,(1+p)) → z∣c ∨ z∈S)
    (cap : ((2^(l+1)*(2^l-1)+1).primeFactorsList.map (Nat.clog 2)).sum ≤ 2*l+1)
    (shift : ∀u, 2≤u → u≤l+1 → 2^u*(2^l-1)+1∈S →
      ((1+(2^u*(2^l-1)+1)).primeFactorsList.map (Nat.clog 2)).sum=Nat.clog 2 (2^u*(2^l-1)+1))
    {v : ℕ} (vpos : 1≤v) (vle : v≤l+1) (comp : ¬(2^v*(2^l-1)+1).Prime) :
    ∃ p∈c.primeFactors, ∃ u, v<u ∧ u≤l+1 ∧ p=2^u*(2^l-1)+1 := by
  classical
  let R := fun u : ℕ => 2^u*(2^l-1)+1
  change ((R (l+1)).primeFactorsList.map (Nat.clog 2)).sum ≤ 2*l+1 at cap
  have xl : 4 ≤ (2:ℕ)^l := Nat.pow_le_pow_right (by decide : 0<2) hl
  have start (u : ℕ) : 1 < R u := by
    dsimp [R]; nlinarith only [xl,Nat.one_le_pow u 2 (by decide),Nat.sub_add_cancel (by omega : 1≤2^l)]
  have delta (u : ℕ) : R u + (2^u-1) = 2^(l+u) := by
    have xu := Nat.sub_add_cancel (by omega : 1≤2^l)
    have yu := Nat.sub_add_cancel (Nat.one_le_pow u 2 (by decide))
    have h := congrArg (fun z : ℕ => 2^u*z) xu
    dsimp [R]
    rw [pow_add,Nat.mul_comm (2^l)]
    simp only [Nat.mul_add,Nat.mul_one] at h
    omega
  have root_pr : (R (l+1)).Prime := by
    apply lower_conjugate_prime (j:=l) (m:=2*l+1) (by omega) rfl _ cap
    have d := delta (l+1)
    rw [show l+(l+1)=2*l+1 by omega] at d
    have := Nat.one_le_pow (l+1) 2 (by decide)
    omega
  have odd (u : ℕ) (hu : 1≤u) : Odd (R u) := by
    apply Nat.odd_iff.mpr
    have h : 2∣2^u*(2^l-1) := (dvd_pow_self 2 (by omega : u≠0)).mul_right _
    dsimp [R]; omega
  have next (u : ℕ) : 1+R (u+1)=2*R u := by dsimp [R]; rw [pow_succ]; ring
  have vlt : v<l+1 := lt_of_le_of_ne vle (fun eq => comp (eq ▸ root_pr))
  by_contra missing
  have off (u : ℕ) (hu : v<u) (hv : u≤l+1) (pr : (R u).Prime) : ¬R u∣c := by
    intro hd
    exact missing ⟨R u,Nat.mem_primeFactors.mpr ⟨pr,hd,hc.ne'⟩,u,hu,hv,rfl⟩
  have rootS : R (l+1)∈S := by
    apply (entry root_pr (odd _ (by omega)) _).resolve_left (off _ (by omega) (by omega) root_pr)
    exact dvd_mul_right ..
  have chain (u : ℕ) (hu : v≤u) (hv : u≤l+1) :
      (R u).Prime ∧ (v<u → R u∈S) := by
    revert hu
    induction hv using Nat.decreasingInduction with
    | of_succ u h ih =>
      intro hu
      have prior := ih (by omega)
      have prS := prior.2 (by omega)
      have wshift := shift (u+1) (by omega) (by omega) prS
      rw [next,weight_mul (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) (by decide) (by have := start u; omega),
          weight_prime (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) Nat.prime_two] at wshift
      have up : R (u+1) ≤ 2^(l+(u+1)) := by have := delta (u+1); omega
      have cp := Nat.clog_le_of_le_pow up
      have wc : ((R u).primeFactorsList.map (Nat.clog 2)).sum ≤ l+u := by
        change 1+((R u).primeFactorsList.map (Nat.clog 2)).sum=Nat.clog 2 (R (u+1)) at wshift
        omega
      have lo := Nat.pow_le_pow_right (by decide : 0<2) (show u≤l by omega)
      have pos := Nat.one_le_pow u 2 (by decide)
      have gap : (2^u-1)^2<R u := by
        unfold R
        have hmul := Nat.mul_le_mul_left (2^u) (Nat.sub_le_sub_right lo 1)
        have hpred := Nat.sub_add_cancel pos
        nlinarith only [hmul,hpred]
      have pcur := prime_near_dyadic (start u) (odd _ (by omega)) (delta u).symm gap wc
      refine ⟨pcur,fun two => (entry pcur (odd _ (by omega)) ?_).resolve_left (off _ two (by omega) pcur)⟩
      apply dvd_mul_of_dvd_right _ _
      apply Dvd.dvd.trans _ (Finset.dvd_prod_of_mem (fun p : ℕ => 1+p) prS)
      rw [next]; exact dvd_mul_left ..
    | self => exact fun _ => ⟨root_pr,fun _ => rootS⟩
  exact comp (chain v le_rfl vle).1

/-- The near-top obstruction in its local form. -/
theorem local_witness {l c : ℕ} (hl : 2≤l) {S : Finset ℕ} (hc : 0<c)
    (entry : ∀ {z : ℕ}, z.Prime → Odd z → z∣(2^(l+1)*(2^l-1)+1)*(∏p∈S,(1+p)) → z∣c ∨ z∈S)
    (cap : ((2^(l+1)*(2^l-1)+1).primeFactorsList.map (Nat.clog 2)).sum ≤ 2*l+1)
    (shift : ∀u, 2≤u → u≤l+1 → 2^u*(2^l-1)+1∈S →
      ((1+(2^u*(2^l-1)+1)).primeFactorsList.map (Nat.clog 2)).sum=Nat.clog 2 (2^u*(2^l-1)+1)) :
    ∃ p∈c.primeFactors, ∃ u, 2≤u ∧ u≤l+1 ∧ l≤u+3 ∧ (Odd l → u=l+1) ∧ p=2^u*(2^l-1)+1 := by
  obtain ⟨v,lo,hi,gap,odd,comp⟩ := Erdos1052.GaussianChainObstruction.composite_near_top hl
  obtain ⟨p,hp,u,uv,ul,repr⟩ := above_composite hl hc entry cap shift lo hi comp
  exact ⟨p,hp,u,by omega,ul,by omega,fun o => by have := odd o; omega,repr⟩

theorem entry_of_product {k c z : ℕ} {S : Finset ℕ} (prime : ∀p∈S,p.Prime)
    (pz : z.Prime) (oz : Odd z) (src : z∣2^k*c*(∏p∈S,p)) : z∣c ∨ z∈S := by
  rcases pz.dvd_mul.mp src with hd | hd
  · rcases pz.dvd_mul.mp hd with ht | ht
    · have hz := pz.dvd_of_dvd_pow ht
      have := (Nat.prime_dvd_prime_iff_eq pz Nat.prime_two).mp hz
      exact False.elim ((Nat.not_even_iff_odd.mpr oz) (by rw [this]; decide))
    · exact Or.inl ht
  · obtain ⟨s,hs,dv⟩ := (pz.prime.dvd_finsetProd_iff _).mp hd
    exact Or.inr (((Nat.prime_dvd_prime_iff_eq pz (prime s hs)).mp dv).symm ▸ hs)

/-- Local descent inside a full flat balance. -/
theorem flat_witness {l c U : ℕ} (hl : 2≤l) {S : Finset ℕ} (hc : 0<c) (prime : ∀p∈S,p.Prime)
    (flat : (2^(4*l+2)+1)*U*(∏p∈S,(1+p))=2^(4*l+2+1)*c*(∏p∈S,p))
    (cap : ((2^(l+1)*(2^l-1)+1).primeFactorsList.map (Nat.clog 2)).sum ≤ 2*l+1) (shift : ∀p∈S,((1+p).primeFactorsList.map (Nat.clog 2)).sum=Nat.clog 2 p) :
    ∃ p∈c.primeFactors, ∃ u, 2≤u ∧ u≤l+1 ∧ p=2^u*(2^l-1)+1 := by
  let R := fun u : ℕ => 2^u*(2^l-1)+1
  have pair : R (l+1)*(2^(2*l+1)+2^(l+1)+1)=2^(4*l+2)+1 := by
    have A : 2^(2*l+1) = 2*(2^l)^2 := by rw [pow_succ,pow_mul']; ring
    have B : 2^(4*l+2) = 4*(2^l)^4 := by rw [pow_add,pow_mul']; ring
    dsimp [R]
    rw [A,B,pow_succ 2 l]
    obtain ⟨y,hy⟩ : ∃ y : ℕ, 2^l=y+1 := ⟨2^l-1,by have := Nat.two_pow_pos l; omega⟩
    rw [hy]
    simp only [Nat.add_sub_cancel]
    ring
  have inc : R (l+1)∣(2^(4*l+2)+1)*U := dvd_mul_of_dvd_left (Dvd.intro _ pair) _
  have entry {z : ℕ} (pz : z.Prime) (oz : Odd z) (dv : z∣R (l+1)*(∏p∈S,(1+p))) : z∣c ∨ z∈S := by
    apply entry_of_product prime pz oz
    rw [←flat]; exact dv.trans (Nat.mul_dvd_mul inc (dvd_refl _))
  obtain ⟨p,hp,u,lo,hi,_,_,repr⟩ := local_witness hl hc entry cap (fun _ _ _ h => shift _ h)
  exact ⟨p,hp,u,lo,hi,repr⟩

/-- A closed simple-prime component with a single tight lower root cannot
balance a power of two after l=1. -/
theorem pure_impossible {l : ℕ} (hl : 2≤l) {S : Finset ℕ} (prime : ∀p∈S,p.Prime)
    (flat : (2^(l+1)*(2^l-1)+1)*(∏p∈S,(1+p))=2^(2*l+1)*(∏p∈S,p))
    (cap : ((2^(l+1)*(2^l-1)+1).primeFactorsList.map (Nat.clog 2)).sum ≤ 2*l+1) (shift : ∀p∈S,((1+p).primeFactorsList.map (Nat.clog 2)).sum=Nat.clog 2 p) : False := by
  have entry {z : ℕ} (pz : z.Prime) (oz : Odd z)
      (dv : z∣(2^(l+1)*(2^l-1)+1)*(∏p∈S,(1+p))) : z∣1 ∨ z∈S := by
    apply entry_of_product prime pz oz
    rwa [mul_one,←flat]
  obtain ⟨p,hp,_⟩ := local_witness hl (by decide : 0<1) entry cap (fun _ _ _ h => shift _ h)
  simp at hp

end OMA.LocalChainDescent

namespace OMA.LayerBudget
open Finset
theorem B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ p + 1 := by exact_mod_cast hp
  have h1 : (0 : ℚ) < c - 1 := by linarith
  have h2 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h3 : (0 : ℚ) < c := by linarith
  have e : (1 + 1 / (c : ℚ)) = ((c : ℚ) + 1) / c := by field_simp
  rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos h3 h2) h1]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1) (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

theorem B_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ((b : ℚ) + 1) / ((b : ℚ) - 1) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 1) := by
  have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem one_add_le_B {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have e : (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / p := by field_simp
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem path_bound (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p) →
    (∀ p ∈ P, g p ∈ P → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p)) →
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
      have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith [hβ p hp]
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    have key : (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, (1 + 1 / (p : ℚ))
        = (1 + 1 / (q : ℚ)) * ∏ p ∈ P.erase q, (1 + 1 / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p : ℕ => (1 + 1 / (p : ℚ))) hqP).symm
      _ ≤ (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q := Finset.mul_prod_erase _ β hqL

theorem mersenne_small {q k : ℕ} (hq : q.Prime) (hk : q + 1 = 2 ^ k) (hlt : q < 8191) :
    q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 := by
  have hk13 : k < 13 := by
    by_contra h
    have : 2 ^ 13 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> simp at hk <;> subst hk <;> first | omega | (norm_num at hq)

theorem two_mul_le {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)

theorem exists_child (N : Finset ℕ) : ∃ g : ℕ → ℕ, ∀ p : ℕ, g p ∣ p + 1 ∧
    (g p = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ N) ∧
    (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ∉ N) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ p + 1 → g p ≤ c) := by
  have key : ∀ p : ℕ, ∃ x : ℕ, x ∣ p + 1 ∧
      (x = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ N) ∧
      (x ≠ 1 → x.Prime ∧ x ≠ 2 ∧ x ∉ N) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ p + 1 → x ≤ c) := by
    intro p
    by_cases h : ∃ c : ℕ, c.Prime ∧ c ≠ 2 ∧ c ∉ N ∧ c ∣ p + 1
    · classical
      refine ⟨Nat.find h, (Nat.find_spec h).2.2.2, fun h1 => ?_,
        fun _ => ⟨(Nat.find_spec h).1, (Nat.find_spec h).2.1, (Nat.find_spec h).2.2.1⟩,
        fun c hc hc2 hcN hcd => Nat.find_min' h ⟨hc, hc2, hcN, hcd⟩⟩
      exact absurd (h1 ▸ (Nat.find_spec h).1) Nat.not_prime_one
    · refine ⟨1, one_dvd _, fun _ c hc hc2 hcd => ?_, fun h1 => absurd rfl h1,
        fun c hc hc2 hcN hcd => absurd ⟨c, hc, hc2, hcN, hcd⟩ h⟩
      by_contra hcN
      exact h ⟨c, hc, hc2, hcN, hcd⟩
  exact ⟨fun p => (key p).choose, fun p => (key p).choose_spec⟩

theorem geom_bound {z c v : ℕ} (hz : c + 1 ≤ z) : ∀ (n : ℕ) (T : Finset ℕ) (i : ℕ), T.card = n →
    c + 2 ≤ v * z ^ i → (∀ j ∈ T, i ≤ j) →
    ∏ j ∈ T, (((v : ℚ) * (z : ℚ) ^ j) / ((v : ℚ) * (z : ℚ) ^ j - (c : ℚ))) ≤
      ((v : ℚ) * (z : ℚ) ^ i) / ((v : ℚ) * (z : ℚ) ^ i - ((c : ℚ) + 1)) := by
  have hc0 : (0 : ℚ) ≤ c := Nat.cast_nonneg c
  have hzq : (c : ℚ) + 1 ≤ z := by exact_mod_cast hz
  have hz1 : (1 : ℚ) ≤ z := by linarith
  have hv0 : (0 : ℚ) ≤ v := Nat.cast_nonneg v
  intro n
  induction n with
  | zero =>
    intro T i hT hi _
    have hY : (c : ℚ) + 2 ≤ (v : ℚ) * (z : ℚ) ^ i := by exact_mod_cast hi
    rw [Finset.card_eq_zero.mp hT, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro T i hcard hi hge
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j0, hj0T, hj0min⟩ : ∃ q ∈ T, ∀ p ∈ T, q ≤ p :=
      ⟨T.min' hne, Finset.min'_mem T hne, fun p hp => Finset.min'_le T p hp⟩
    have hij0 : i ≤ j0 := hge j0 hj0T
    have hzpos : 0 < z := by omega
    have hi' : c + 2 ≤ v * z ^ (j0 + 1) :=
      hi.trans (Nat.mul_le_mul_left v (Nat.pow_le_pow_right hzpos (by omega)))
    have ih' := ih (T.erase j0) (j0 + 1) (by rw [Finset.card_erase_of_mem hj0T, hcard]; rfl)
      hi'
      (fun x hx => by
        have h1 := hj0min x (Finset.mem_of_mem_erase hx)
        have h2 := Finset.ne_of_mem_erase hx
        omega)
    have hY : (c : ℚ) + 2 ≤ (v : ℚ) * (z : ℚ) ^ i := by exact_mod_cast hi
    have hYX : (v : ℚ) * (z : ℚ) ^ i ≤ (v : ℚ) * (z : ℚ) ^ j0 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hij0) hv0
    have e : (v : ℚ) * (z : ℚ) ^ (j0 + 1) = (v : ℚ) * (z : ℚ) ^ j0 * z := by ring
    rw [← Finset.mul_prod_erase T _ hj0T]
    rw [e] at ih'
    generalize (v : ℚ) * (z : ℚ) ^ j0 = X at ih' hYX ⊢
    generalize (v : ℚ) * (z : ℚ) ^ i = Y at hY hYX ⊢
    have hX0 : (0 : ℚ) ≤ X := by linarith
    have hB0 : (0 : ℚ) ≤ X / (X - c) := div_nonneg hX0 (by linarith)
    have hXz : X ≤ X * z := by nlinarith
    calc X / (X - c) * ∏ x ∈ T.erase j0, ((v : ℚ) * (z : ℚ) ^ x / ((v : ℚ) * (z : ℚ) ^ x - c))
        ≤ X / (X - c) * (X * z / (X * z - (c + 1))) := mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ X / (X - (c + 1)) := by
          rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
          nlinarith [mul_nonneg (mul_nonneg hX0 hX0) (by linarith : (0 : ℚ) ≤ (z : ℚ) - c - 1),
            mul_nonneg hX0 (mul_nonneg hc0 (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1))]
      _ ≤ Y / (Y - (c + 1)) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith [mul_le_mul_of_nonneg_left hYX (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1)]

theorem two_pow_of_no_odd_prime {M : ℕ} (h : ∀ c : ℕ, c.Prime → c ≠ 2 → ¬ c ∣ M) :
    ∃ k, M = 2 ^ k := by
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd M with hk | ⟨p, hp, hpd, hodd⟩
  · exact hk
  · refine absurd hpd (h p hp ?_)
    rintro rfl
    exact absurd hodd (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- Group the simple primes descending from one divisor C of the binary source. -/
theorem component_set {P : Finset ℕ} {C S D : ℕ} (hCS : C ∣ S)
    (unique : ∀ q ∈ P, ∀ r ∈ P, ∀ s ∈ P, q ∣ r+1 → q ∣ s+1 → r=s)
    (separate : ∀ q ∈ P, q ∣ S → ∀ r ∈ P, ¬q ∣ r+1)
    (seeds : ∀ q ∈ P, q ∣ D → ¬q ∣ S)
    (reserved : ∀ q ∈ P, q ∣ D → ∀ r ∈ P, ¬q ∣ r+1) :
    ∃ T : Finset ℕ, T ⊆ P ∧
      (∀ q ∈ P, q ∣ S → (q ∈ T ↔ q ∣ C)) ∧
      (∀ q ∈ P, ∀ r ∈ P, q ∣ r+1 → (q ∈ T ↔ r ∈ T)) ∧
      (∀ q ∈ P, q ∣ D → q ∉ T) ∧
      (∀ q ∈ T, q ∣ C ∨ ∃ r ∈ T, q ∣ r+1) := by
  classical
  let edge : ℕ → ℕ → Prop := fun r q => r ∈ P ∧ q ∈ P ∧ q ∣ r+1
  let reachable : ℕ → Prop := fun q =>
    ∃ r ∈ P, r ∣ C ∧ Relation.ReflTransGen edge r q
  let T := P.filter reachable
  have hTP : T ⊆ P := Finset.filter_subset _ _
  have inc {q} (hq : q ∈ T) : q ∣ C ∨ ∃ r ∈ T, q ∣ r+1 := by
    obtain ⟨_,x,hx,hxc,path⟩ := Finset.mem_filter.mp hq
    cases path with
    | refl => exact Or.inl hxc
    | tail prev step =>
      exact Or.inr ⟨_, Finset.mem_filter.mpr ⟨step.1,x,hx,hxc,prev⟩,step.2.2⟩
  refine ⟨T,hTP,?_,?_,?_,fun _ h => inc h⟩
  · intro q hq hroot
    constructor
    · intro h
      rcases inc h with h | ⟨r,hr,hd⟩
      · exact h
      · exact False.elim (separate q hq hroot r (hTP hr) hd)
    · intro h
      exact Finset.mem_filter.mpr ⟨hq,q,hq,h,Relation.ReflTransGen.refl⟩
  · intro q hq r hr hqr
    constructor
    · intro ht
      rcases inc ht with root | ⟨s,hs,hqs⟩
      · exact False.elim (separate q hq (root.trans hCS) r hr hqr)
      · exact (unique q hq s (hTP hs) r hr hqs hqr) ▸ hs
    · intro ht
      obtain ⟨_,x,hx,hxc,path⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨hq,x,hx,hxc,path.tail ⟨hr,hq,hqr⟩⟩
  · intro q hq hD ht
    rcases inc ht with root | ⟨r,hr,hqr⟩
    · exact seeds q hq hD (root.trans hCS)
    · exact reserved q hq hD r (hTP hr) hqr

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem progression {q b : ℕ} (hq : q.Prime) (hb : Odd b) (hb3 : 3 ≤ b)
    (hsize : 2^b < q) (hm : ∃ e, q+1 = 2^e) :
    ∃ j : ℕ, q+1 = (4*2^b)*4^j := by
  obtain ⟨e,he⟩ := hm
  have h8 : 8 ≤ 2^b := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hb3
  have hbe : b < e := by
    by_contra! h
    have h' := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have heodd : Odd e := by
    rcases Nat.even_or_odd e with ev | od
    · obtain ⟨k,hk⟩ := ev
      have hz : (2:ZMod 3)^e = 1 := by
        rw [show e=2*k by omega,pow_mul,show (2:ZMod 3)^2=1 by decide,one_pow]
      have hqz : (q:ZMod 3)+1 = (2:ZMod 3)^e := by
        simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using
          congrArg (fun n : ℕ => (n : ZMod 3)) he
      have hd : 3 ∣ q := (ZMod.natCast_eq_zero_iff _ _).mp (by linear_combination hqz + hz)
      have hq3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd
      omega
    · exact od
  have bb := Nat.odd_iff.mp hb
  have ee := Nat.odd_iff.mp heodd
  let j := (e-b-2)/2
  have hade : e=b+2+2*j := by dsimp [j]; omega
  refine ⟨j,?_⟩
  rw [he,hade,pow_add,pow_add,pow_mul]
  norm_num
  ring

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- The Graham bound on a set of Mersenne leaves strictly above a binary threshold.
The exponents are odd, so the admissible powers form a progression of ratio four. -/
theorem leaf_bound {b : ℕ} (hb : Odd b) (hb3 : 3 ≤ b) (L : Finset ℕ)
    (leaves : ∀ q ∈ L, q.Prime ∧ 2^b < q ∧ ∃ e, q+1=2^e) :
    (∏ q ∈ L, (((q:ℚ)+1)/(q-1:ℚ))) ≤
      (4*(2:ℚ)^b)/(4*(2:ℚ)^b-3) := by
  classical
  have witnesses : ∀ q ∈ L, ∃ j : ℕ, q+1=(4*2^b)*4^j := fun q hq =>
    progression (leaves q hq).1 hb hb3 (leaves q hq).2.1 (leaves q hq).2.2
  choose! J hJ using witnesses
  let f (j : ℕ) : ℚ := (4*(2:ℚ)^b*4^j)/(4*(2:ℚ)^b*4^j-2)
  have hinj : Set.InjOn J L := by
    intro q hq q' hq' he
    have h := hJ q hq
    rw [he, ←hJ q' hq'] at h
    omega
  calc
    _ = ∏ q ∈ L, f (J q) := by
      apply Finset.prod_congr rfl
      intro q hq
      have he : (q:ℚ)+1=4*2^b*4^(J q) := by exact_mod_cast hJ q hq
      have he' : (q:ℚ)-1=4*2^b*4^(J q)-2 := by linarith
      simp only [f,he,he']
    _ = ∏ j ∈ L.image J, f j := (Finset.prod_image hinj).symm
    _ ≤ _ := by
      have h := geom_bound (v := 4*2^b) (z := 4) (c := 2) (by decide)
        (L.image J).card (L.image J) 0 rfl (by
          have h := Nat.one_le_pow b 2 (by decide)
          simpa using (show 4 ≤ 4*2^b by omega)) (fun _ _ => Nat.zero_le _)
      simpa [f, show (2:ℚ)+1=3 by norm_num] using h


theorem abundance {T : Finset ℕ} (hT : ∀ q∈T, q.Prime) :
    (∏ q∈T,(1+1/(q:ℚ))) =
      ((∏ q∈T,(q+1) : ℕ):ℚ)/((∏ q∈T,q : ℕ):ℚ) := by
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have h : (0:ℚ)<q := by exact_mod_cast (hT q hq).pos
  field_simp


namespace Generic
open Finset
theorem S_mem {V k K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : V * K' * ∏ p ∈ P, (p + 1) = 2 ^ k * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N)
    (hd : c ∣ V * K' * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]

theorem S_sq {V k K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : V * K' * ∏ p ∈ P, (p + 1) = 2 ^ k * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N) :
    ¬ c * c ∣ V * K' * ∏ p ∈ P, (p + 1) := by
  intro hd
  have hcP : c ∈ P := S_mem hP hK E hc hc2 hcz ((dvd_mul_right c c).trans hd)
  rw [E, ← Finset.mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ k * K * ∏ p ∈ P.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p (Finset.mem_of_mem_erase hp)).1).mp hcp
    exact (Finset.ne_of_mem_erase hp) this.symm

theorem facts {V k K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : V * K' * ∏ p ∈ P, (p + 1) = 2 ^ k * K * ∏ p ∈ P, p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ V → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ V → ∀ p ∈ P, ¬ c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ¬ c * c ∣ V) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → ∀ p ∈ P, ¬ c ∣ p + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hcz p hp hd
    exact S_mem hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp p' hp' hd hd'
    by_contra hne
    apply S_sq hP hK E hc hc2 hcz
    have hsub : ({p, p'} : Finset ℕ) ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rw [Finset.mem_singleton.mp hx]; exact hp'
    have h1 : (p + 1) * (p' + 1) ∣ ∏ x ∈ P, (x + 1) := by
      have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
      rwa [Finset.prod_pair hne] at this
    exact ((mul_dvd_mul hd hd').trans h1).mul_left _
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left K'
    have e : K' * (V * ∏ p ∈ P, (p + 1)) = V * K' * ∏ p ∈ P, (p + 1) := by ring
    rwa [e] at h
  · intro c hc hc2 hcz hd
    exact S_sq hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp hd
    exact S_sq hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_left _).mul_right _)
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left
      V
    rwa [← mul_assoc] at h

end Generic
theorem forest_leaves (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (closed : ∀ p ∈ Q, ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ Q)
    (unique : ∀ q ∈ Q, ∀ p ∈ Q, ∀ r ∈ Q, q ∣ p+1 → q ∣ r+1 → p=r) :
    ∃ L : Finset ℕ, L ⊆ Q ∧ (∀ q ∈ L, q.Prime ∧ ∃ e, q+1=2^e) ∧
      (∏ p∈Q,(1+1/(p:ℚ))) ≤ ∏ q∈L,(((q:ℚ)+1)/(q-1:ℚ)) := by
  classical
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  let β (p : ℕ) : ℚ := ((p:ℚ)+1)/(p-1:ℚ)
  let L := Q.filter (fun q => g q ∉ Q)
  have positive (p : ℕ) (hp : p ∈ Q) : 0 < p := (hQ p hp).1.pos
  have path := path_bound g β Q.card Q rfl positive
    (fun p hp hc => by
      have h := two_mul_le (hQ _ hc).1 (hQ _ hc).2 (hQ p hp).1 (hQ p hp).2 (hg p).1
      have := (hQ _ hc).1.two_le
      omega)
    (fun p hp r hr hc he => unique (g p) hc p hp r hr (hg p).1 (he ▸ (hg r).1))
    (fun p hp => one_add_le_B (hQ p hp).1.two_le)
    (fun p hp hc => B_step (hQ _ hc).1.two_le
      (two_mul_le (hQ _ hc).1 (hQ _ hc).2 (hQ p hp).1 (hQ p hp).2 (hg p).1))
  have hleaves : ∀ q ∈ L, q.Prime ∧ ∃ e, q+1=2^e := by
    intro q hq
    obtain ⟨hQq,hgq⟩ := Finset.mem_filter.mp hq
    have hg1 : g q=1 := by
      by_contra hn
      obtain ⟨hprime,hodd,_⟩ := (hg q).2.2.1 hn
      exact hgq (closed q hQq (g q) hprime hodd (hg q).1)
    refine ⟨(hQ _ hQq).1, two_pow_of_no_odd_prime ?_⟩
    intro c hc hc2 hcd
    exact Finset.notMem_empty c ((hg q).2.1 hg1 c hc hc2 hcd)
  exact ⟨L,Finset.filter_subset ..,hleaves,path⟩


end OMA.LayerBudget



namespace OMA.ElevenComponent
open Finset Erdos1052.AurifeuilleTower

theorem gaussian_margins {m l : ℕ} (idx : m=2*l+1) (large : 6≤l) :
    31*2^m ≤ 32*(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs) ∧ 32*(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs) ≤ 33*2^m := by
  have split : (2:ℕ)^m=2^(l+1)*2^l := by rw [←pow_add]; congr 1; omega
  have hp : 64≤(2:ℕ)^l := Nat.pow_le_pow_right (by decide : 0<2) large
  have mul := Nat.mul_le_mul_left (2^(l+1)) hp
  rw [←split] at mul
  have pos : 1≤(2:ℕ)^(l+1) := Nat.one_le_pow _ _ (by decide)
  rcases opposite_deviations idx with ⟨h,_⟩|⟨_,h⟩ <;> omega

end OMA.ElevenComponent

namespace OMA.ElevenComponent
open Finset Erdos1052.AurifeuilleTower OMA.GaussianWeight

/-- The pure balance exhausts the rounding allowance of every shift. -/
theorem tight_pure_component {C m : ℕ} {T : Finset ℕ}
    (prime : ∀ q∈T,q.Prime) (close : 2^m<2*C)
    (eq : C*(∏q∈T,(q+1))=2^m*(∏q∈T,q)) :
    (C.primeFactorsList.map (Nat.clog 2)).sum=m ∧ (∀q∈T, ((1+q).primeFactorsList.map (Nat.clog 2)).sum=Nat.clog 2 q) ∧
    (∀r, r.Prime → Odd r → r∣C*(∏q∈T,(q+1)) → r∈T) := by
  classical
  have cnz : C≠0 := by rintro rfl; simp at close
  have round := le_weight_power (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) cnz
  have amin : m≤(C.primeFactorsList.map (Nat.clog 2)).sum := by
    by_contra! h
    have b := Nat.pow_le_pow_right (by decide : 0<2) (by omega : (C.primeFactorsList.map (Nat.clog 2)).sum+1 ≤ m)
    rw [pow_succ] at b
    omega
  have Qnz : (∏q∈T,(1+q))≠0 := Finset.prod_ne_zero_iff.mpr (fun q _ => by omega)
  have Pnz : (∏q∈T,q)≠0 := Finset.prod_ne_zero_iff.mpr (fun q h => (prime q h).ne_zero)
  have h := congrArg (fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum) eq
  simp only [Nat.add_comm _ 1] at h
  rw [weight_mul (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) cnz Qnz,
      weight_mul (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) (by positivity : 2^m≠0) Pnz,
      weight_two_pow (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl),
      weight_prod (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) T (fun q=>1+q) (fun q _=>by omega),
      weight_prod (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) T (fun q=>q) (fun q h=>(prime q h).ne_zero)] at h
  have primes : (∑q∈T,(q.primeFactorsList.map (Nat.clog 2)).sum)=∑q∈T,Nat.clog 2 q :=
    Finset.sum_congr rfl (fun q h => weight_prime (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) (prime q h))
  rw [primes] at h
  have each (q : ℕ) := shift_bound (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) q
  have all := Finset.sum_le_sum (s:=T) (fun q _ => each q)
  refine ⟨by omega,?_,?_⟩
  · intro q hq
    rw [←Finset.add_sum_erase T (fun q=>((1+q).primeFactorsList.map (Nat.clog 2)).sum) hq,
        ←Finset.add_sum_erase T (fun q=>Nat.clog 2 q) hq] at h
    have e := each q
    have rest := Finset.sum_le_sum (s:=T.erase q) (fun q _=>each q)
    omega
  · intro r pr odd dvd
    rw [eq] at dvd
    rcases pr.dvd_mul.mp dvd with pow|p
    · have d := pr.dvd_of_dvd_pow pow
      have two := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp d
      exact False.elim ((Nat.not_even_iff_odd.mpr odd) (two ▸ (by decide)))
    · obtain ⟨q,hq,d⟩ := (pr.prime.dvd_finsetProd_iff _).mp p
      exact ((Nat.prime_dvd_prime_iff_eq pr (prime q hq)).mp d).symm ▸ hq

end OMA.ElevenComponent

namespace OMA.GeneralComponent
open Finset OMA.LayerBudget OMA.GaussianWeight Erdos1052.AurifeuilleTower
theorem component_divisor {C D k c : ℕ} {P : Finset ℕ}
    (hc : 0<c) (ordinary : ∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (balance : C*D*(∏q∈P,(q+1))=2^k*c*(∏q∈P,q)) :
    ∃ T ⊆ P, ∃ t d : ℕ, d ∣ c ∧
      C*(∏q∈T,(q+1))=2^t*d*(∏q∈T,q) ∧
      C≤2^t*d ∧ 2^t*d*(∏q∈P,q)≤C*(∏q∈P,(q+1)) := by
  classical
  have pair q (h : q∈P) := And.intro (ordinary q h).1 (ordinary q h).2.1
  have kernel (q : ℕ) (pr : q.Prime) (dvd : q∣c) : q∈c.primeFactors := Nat.mem_primeFactors.mpr ⟨pr,dvd,hc.ne'⟩
  obtain ⟨_,_,uni,sep,_,_,_,_⟩ := Generic.facts pair kernel balance
  have off (q : ℕ) (h : q∈P) : q∉c.primeFactors := fun pm => (ordinary q h).2.2 (Nat.dvd_of_mem_primeFactors pm)
  obtain ⟨T,sub,roots,edge,_,inc⟩ := component_set (P:=P) (C:=C) (S:=C) (D:=1) dvd_rfl
    (fun q h => uni q (pair q h).1 (pair q h).2 (off q h))
    (fun q h => sep q (pair q h).1 (pair q h).2 (off q h))
    (fun q h d => False.elim ((pair q h).1.not_dvd_one d))
    (fun q h d => False.elim ((pair q h).1.not_dvd_one d))
  let X := C*(∏q∈T,(q+1))
  have occurs (q : ℕ) (hq : q∈P) : q∣X ↔ q∈T := by
    constructor
    · intro hd
      rcases (pair q hq).1.dvd_mul.mp hd with root|above
      · exact (roots q hq root).mpr root
      · obtain ⟨r,hr,d⟩ := ((pair q hq).1.prime.dvd_finsetProd_iff _).mp above
        exact (edge q hq r (sub hr) d).mpr hr
    · intro hq
      rcases inc q hq with root|⟨r,hr,d⟩
      · exact root.mul_right _
      · exact (d.trans (dvd_prod_of_mem (fun r : ℕ => r+1) hr)).mul_left _
  obtain ⟨H,output⟩ := Finset.prod_primes_dvd X (fun q h => (pair q (sub h)).1.prime)
    (fun q h => (occurs q (sub h)).mpr h)
  have posT : 0<∏q∈T,q := Finset.prod_pos (fun q h => (pair q (sub h)).1.pos)
  have right : (∏q∈T,q)*(H*(D*(∏q∈P\T,(q+1)))) =
      (∏q∈T,q)*(2^k*c*(∏q∈P\T,q)) := by
    rw [←Finset.prod_sdiff sub (f:=fun q : ℕ => q+1),←Finset.prod_sdiff sub (f:=fun q : ℕ => q)] at balance
    change C*D*((∏q∈P\T,(q+1))*(∏q∈T,(q+1)))=
      2^k*c*((∏q∈P\T,q)*(∏q∈T,q)) at balance
    change C*(∏q∈T,(q+1))=(∏q∈T,q)*H at output
    calc _ = (C*(∏q∈T,(q+1)))*(D*(∏q∈P\T,(q+1))) := by rw [output]; ring
         _ = _ := by linear_combination balance
  have hdiv : H∣2^k*c*(∏q∈P\T,q) := ⟨_,(Nat.eq_of_mul_eq_mul_left posT right).symm⟩
  have cop : H.Coprime (∏q∈P\T,q) := Nat.Coprime.prod_right (fun q h => by
    obtain ⟨hp,nt⟩ := Finset.mem_sdiff.mp h
    exact ((pair q hp).1.coprime_iff_not_dvd.mpr fun d =>
      nt ((occurs q hp).mp (output ▸ d.mul_left _))).symm)
  obtain ⟨u,d,du,dd,eq⟩ := exists_dvd_and_dvd_of_dvd_mul (cop.dvd_of_dvd_mul_right hdiv)
  obtain ⟨t,_,rt⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp du
  rw [rt] at eq
  subst H
  have lower (A : Finset ℕ) : (∏q∈A,q) ≤ ∏q∈A,(q+1) :=
    Finset.prod_le_prod' (fun _ _ => Nat.le_succ _)
  have coeq : C*(∏q∈T,(q+1))=2^t*d*(∏q∈T,q) := by simpa only [Nat.mul_comm (∏q∈T,q)] using output
  refine ⟨T,sub,t,d,dd,coeq,?_,?_⟩
  · exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left C (lower T)).trans coeq.le) posT
  · rw [←Finset.prod_sdiff sub (f:=fun q : ℕ => q+1),←Finset.prod_sdiff sub (f:=fun q : ℕ => q)]
    change 2^t*d*((∏q∈P\T,q)*(∏q∈T,q))≤C*((∏q∈P\T,(q+1))*(∏q∈T,(q+1)))
    calc _ = (∏q∈P\T,q)*(C*(∏q∈T,(q+1))) := by rw [coeq]; ring
         _ ≤ (∏q∈P\T,(q+1))*(C*(∏q∈T,(q+1))) := Nat.mul_le_mul_right _ (lower _)
         _ = _ := by ring

theorem no_lower {m l H t N d : ℕ} (idx : m=2*l+1) (dl : d≤l)
    (gap : 2^m+1≤H+2^(l+1)) (lo : H≤2^t*N) (small : N<2^d) : m<t+d := by
  by_contra! h
  let A := 2^(m-d)
  have prod : A*2^d=2^m := by dsimp [A]; rw [←pow_add]; congr 1; omega
  have shift : 2^(l+1)≤A := Nat.pow_le_pow_right (by decide) (by omega)
  have raised := Nat.mul_le_mul_left A (show N+1≤2^d by omega)
  rw [Nat.mul_add,Nat.mul_one,prod] at raised
  have lower := Nat.mul_le_mul_right N (Nat.pow_le_pow_right (by decide : 0<2) (by omega : t ≤ m-d))
  change 2^t*N ≤ A*N at lower
  omega

theorem F_pure_impossible {m l : ℕ} (idx : m=2*l+1) (lg : 6≤l) {T : Finset ℕ}
    (tp : ∀q∈T,q.Prime) (eq : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈T,(q+1))=2^m*(∏q∈T,q)) : False := by
  have lower := (OMA.ElevenComponent.gaussian_margins idx lg).1
  have pos_l := Nat.two_pow_pos l
  have zpos : 0<(2:ℕ)^m := by positivity
  obtain ⟨w,shift,_⟩ := OMA.ElevenComponent.tight_pure_component tp (by omega : 2^m<2*(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)) eq
  have major := le_weight_power (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) (by omega : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)≠0)
  rw [w] at major
  have sel : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)+2^(l+1)=2^m+1 := by rcases opposite_deviations idx with ⟨h,_⟩|⟨_,h⟩ <;> omega
  have split : (2:ℕ)^m=2^(l+1)*2^l := by rw [←pow_add]; congr 1; omega
  have hmul := congrArg (fun x : ℕ => 2^(l+1)*x) (Nat.sub_add_cancel (Nat.one_le_pow l 2 (by decide)))
  simp only [Nat.mul_add,Nat.mul_one] at hmul
  have shape : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)=2^(l+1)*(2^l-1)+1 := by omega
  rw [shape,idx] at eq w
  exact OMA.LocalChainDescent.pure_impossible (by omega) tp (by simpa only [Nat.add_comm 1] using eq) w.le shift
end OMA.GeneralComponent

namespace OMA.GeneralDirectCap
open Finset
theorem unitary_ge {c : ℕ} (hc : 0<c) : c≤∏p∈c.primeFactors,(1+p^c.factorization p) := by
  calc c = ∏p∈c.primeFactors,p^c.factorization p := (Nat.prod_factorization_pow_eq_self hc.ne').symm
       _ ≤ _ := Finset.prod_le_prod' fun p _ => by omega


end OMA.GeneralDirectCap

/- Strip a fixed, checkable set of ordinary primes before estimating the
remaining core. The same certificate applies to every admissible exponent. -/
namespace OMA.ResidualClosure
open Finset

/-- Trace a missing prime upwards inside the finite certificate. Its largest
missing member is forced either by the fixed source or by a larger member. -/
theorem support {V U c k : ℕ} (hc : 0<c) {S T : Finset ℕ}
    (ord : ∀q∈S,q.Prime ∧ q≠2)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q))
    (cert : ∀q∈T,q.Prime ∧ q≠2 ∧ ¬q∣c ∧
      (q∣V*U ∨ ∃r∈T,q<r ∧ q∣r+1)) : T⊆S := by
  classical
  have eq : (V*U)*1*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q) := by simpa using flat
  obtain ⟨step,seed,_⟩ := OMA.LayerBudget.Generic.facts (N:=c.primeFactors) ord
    (fun p pp d=>Nat.mem_primeFactors.mpr ⟨pp,d,hc.ne'⟩) eq
  by_contra ns
  obtain ⟨r,rt,rs⟩ := Finset.not_subset.mp ns
  let B := T\S
  have bn : B.Nonempty := ⟨r,Finset.mem_sdiff.mpr ⟨rt,rs⟩⟩
  let q := B.max' bn
  have qm : q∈B := B.max'_mem bn
  obtain ⟨qt,qs⟩ := Finset.mem_sdiff.mp qm
  obtain ⟨qp,q2,off,source⟩ := cert q qt
  have qc : q∉c.primeFactors := fun h=>off (Nat.dvd_of_mem_primeFactors h)
  apply qs
  rcases source with d | ⟨y,yt,lt,d⟩
  · exact seed q qp q2 qc d
  · apply step q qp q2 qc y _ d
    by_contra ys
    exact lt.not_ge (B.le_max' y (Finset.mem_sdiff.mpr ⟨yt,ys⟩))

/-- Reduce the exact balance by the common divisor of the two fixed products.
The remaining ordinary primes avoid every prime of the reduced core. -/
theorem normalize {V k U c : ℕ} (hc : 0<c) (cu : c≤U) {S T : Finset ℕ}
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q)) (sub : T⊆S) :
    let N := U*(∏q∈T,(q+1))
    let D := c*(∏q∈T,q)
    let g := N.gcd D
    let X := N/g
    let h := D/g
    0<h ∧ h≤X ∧ (∀q∈S\T,q.Prime ∧ q≠2 ∧ ¬q∣h) ∧
      V*X*(∏q∈S\T,(q+1))=2^k*h*(∏q∈S\T,q) := by
  classical
  intro N D g X h
  have dp : 0<D := Nat.mul_pos hc (Finset.prod_pos (fun q t=>(ord q (sub t)).1.pos))
  have nd : D≤N := Nat.mul_le_mul cu (Finset.prod_le_prod' (fun q _=>Nat.le_succ q))
  have gp : 0<g := Nat.gcd_pos_of_pos_right _ dp
  have gd : g∣D := Nat.gcd_dvd_right ..
  have gn : g∣N := Nat.gcd_dvd_left ..
  have dh : h*g=D := Nat.div_mul_cancel gd
  have nx : X*g=N := Nat.div_mul_cancel gn
  refine ⟨Nat.div_pos (Nat.le_of_dvd dp gd) gp,Nat.div_le_div_right nd,?_,?_⟩
  · intro q mem
    obtain ⟨qs,qt⟩ := Finset.mem_sdiff.mp mem
    obtain ⟨pp,q2,qc⟩ := ord q qs
    refine ⟨pp,q2,fun div=>?_⟩
    have dd : q∣D := div.trans (dh ▸ dvd_mul_right h g)
    rcases pp.dvd_mul.mp dd with bad | d
    · exact qc bad
    · obtain ⟨r,rt,qr⟩ := (pp.prime.dvd_finsetProd_iff _).mp d
      have eq := (Nat.prime_dvd_prime_iff_eq pp (ord r (sub rt)).1).mp qr
      exact qt (eq ▸ rt)
  · apply Nat.eq_of_mul_eq_mul_right gp
    rw [←Finset.prod_sdiff sub (f:=fun q : ℕ=>q+1),←Finset.prod_sdiff sub (f:=fun q : ℕ=>q)] at flat
    calc _ = V*(X*g)*(∏q∈S\T,(q+1)) := by ring
         _ = 2^k*(h*g)*(∏q∈S\T,q) := by rw [nx,dh]; dsimp [N,D]; linear_combination flat
         _ = _ := by ring


end OMA.ResidualClosure

/- Remove a known prefix and cancel its spent core and ordinary factors. -/
namespace OMA.MultiPrimePrefix
open Finset
theorem peel {d C t : ℕ} {Q P : Finset ℕ} (dp : 0<d)
    (ord : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣d)
    (flat : C*(∏q∈Q,(q+1))=2^t*d*(∏q∈Q,q)) (sub : P⊆Q) :
    let W := ∏q∈P,(q+1)
    let A := P.filter (fun r=>∀q∈P,¬r∣q+1)
    let X := Q\P
    ∃C', C'*(∏q∈X,(q+1))=2^t*((d/d.gcd W)*(∏r∈A,r))*(∏q∈X,q) := by
  classical
  intro W A X
  let G := d.gcd W
  let Y := P\A
  let B := ∏r∈Y,r
  have ap : A⊆P := filter_subset ..
  have wp : W≠0 := Finset.prod_ne_zero_iff.mpr (fun _ _=>by omega)
  have gp : 0<G := Nat.gcd_pos_of_pos_left W dp
  have bp : 0<B := prod_pos (fun r h=>(ord r (sub (mem_sdiff.mp h).1)).1.pos)
  have ys : Y⊆W.primeFactors := by
    intro r hr
    obtain ⟨rp,no⟩ := mem_sdiff.mp hr
    by_contra out
    apply no
    refine mem_filter.mpr ⟨rp,?_⟩
    intro q hq dv
    exact out (Nat.mem_primeFactors.mpr ⟨(ord r (sub rp)).1,dv.trans (dvd_prod_of_mem (fun n:ℕ=>n+1) hq),wp⟩)
  have bw : B∣W := (prod_dvd_prod_of_subset Y W.primeFactors id ys).trans W.prod_primeFactors_dvd
  have cop : Nat.Coprime G B := Nat.Coprime.prod_right (fun r h=>
    ((ord r (sub (mem_sdiff.mp h).1)).1.coprime_iff_not_dvd.mpr (fun dv=>(ord r (sub (mem_sdiff.mp h).1)).2.2
      (dv.trans (Nat.gcd_dvd_left d W)))).symm)
  obtain ⟨V,hV⟩ := cop.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right d W) bw
  refine ⟨C*V,?_⟩
  have splitw : (∏q∈X,(q+1))*W=(∏q∈Q,(q+1)) := prod_sdiff sub
  have splito : (∏q∈X,q)*(∏q∈P,q)=(∏q∈Q,q) := prod_sdiff sub
  have prodp : B*(∏r∈A,r)=(∏r∈P,r) := prod_sdiff ap
  have fd : d/G*G=d := Nat.div_mul_cancel (Nat.gcd_dvd_left d W)
  apply Nat.eq_of_mul_eq_mul_left (mul_pos gp bp)
  rw [←splitw,←splito,←prodp,hV] at flat
  calc
    _ = C*((∏q∈X,(q+1))*(G*B*V)) := by ring
    _ = _ := flat
    _ = _ := by nth_rw 1 [←fd]; ring
end OMA.MultiPrimePrefix


/- Enumerate the first remaining prime after a prefix. -/
namespace OMA.MultiPrimePrefix
open Finset
theorem next_form {d C t b q : ℕ} {Q P : Finset ℕ} (dp : 0<d)
    (ord : ∀r∈Q,r.Prime ∧ r≠2 ∧ ¬r∣d)
    (flat : C*(∏r∈Q,(r+1))=2^t*d*(∏r∈Q,r)) (pref : Q.filter (fun r=>r≤b)=P)
    (qm : q∈Q) (qb : b<q) (first : ∀y∈Q,b<y → q≤y) :
    let W := ∏r∈P,(r+1)
    let A := P.filter (fun r=>∀s∈P,¬r∣s+1)
    ∃I∈A.powerset,∃δ,δ∣d/d.gcd W ∧ ∃j≤Nat.log 2 (q+1), q+1=2^j*δ*(∏r∈I,r) := by
  classical
  intro W A
  let X := Q\P
  let n := q+1
  let z := ordCompl[2] n
  let j := n.factorization 2
  let k := (d/d.gcd W)*(∏r∈A,r)
  have psub : P⊆Q := pref ▸ filter_subset ..
  have ap : A⊆P := filter_subset ..
  have xp : ∀r∈X,b<r := by
    intro r h; by_contra! le
    exact (mem_sdiff.mp h).2 (pref ▸ mem_filter.mpr ⟨(mem_sdiff.mp h).1,le⟩)
  have qx : q∈X := mem_sdiff.mpr ⟨qm,fun h=>by have := (mem_filter.mp (pref.symm ▸ h : q∈Q.filter (fun r=>r≤b))).2; omega⟩
  obtain ⟨V,bal⟩ := peel dp ord flat psub
  change V*(∏r∈X,(r+1))=2^t*k*(∏r∈X,r) at bal
  have np : n≠0 := by dsimp [n]; omega
  have zp : 0<z := Nat.ordCompl_pos 2 np
  have eq : 2^j*z=n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have oo := Nat.odd_iff.mp ((ord q qm).1.odd_of_ne_two (ord q qm).2.1)
  have two : 2∣n := by dsimp [n]; omega
  have jp : 0<j := Nat.prime_two.factorization_pos_of_dvd np two
  have top : 2≤2^j := Nat.pow_le_pow_right (by decide : 0<2) jp
  have zz : z<q := by
    have := (Nat.mul_le_mul_right z top).trans_eq eq
    have := (ord q qm).1.one_lt; dsimp [n] at *; omega
  have cop : Nat.Coprime z ((2^t)*(∏r∈X,r)) :=
    ((Nat.coprime_ordCompl Nat.prime_two np).symm.pow_right t).mul_right (Nat.Coprime.prod_right (fun r h=>
      ((ord r (mem_sdiff.mp h).1).1.coprime_iff_not_dvd.mpr (fun dv=>by
        have := Nat.le_of_dvd zp dv; have := first r (mem_sdiff.mp h).1 (xp r h); omega)).symm))
  have divides := ((Nat.ordCompl_dvd n 2).trans (dvd_prod_of_mem (fun r:ℕ=>r+1) qx)).mul_left V
  rw [bal] at divides
  change z∣2^t*k*(∏r∈X,r) at divides
  have zk : z∣k := cop.dvd_of_dvd_mul_right (by simpa only [mul_comm,mul_left_comm,mul_assoc] using divides)
  obtain ⟨δ,v,hd,hv,split⟩ := exists_dvd_and_dvd_of_dvd_mul zk
  have pr (r : ℕ) (h : r∈A) : r.Prime := (ord r (psub (ap h))).1
  have square : Squarefree (∏r∈A,r) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun r hr s hs ne=>?_) (fun r h=>(pr r h).squarefree)
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (pr r hr) (pr s hs)).mpr ne)
  have vin : v.primeFactors⊆A := by
    rw [←Nat.primeFactors_prod pr]
    exact Nat.primeFactors_mono hv (prod_ne_zero_iff.mpr (fun r h=>(pr r h).ne_zero))
  refine ⟨v.primeFactors,mem_powerset.mpr vin,δ,hd,j,Nat.le_log_of_pow_le (by decide)
    (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n 2)),?_⟩
  rw [Nat.prod_primeFactors_of_squarefree (square.squarefree_of_dvd hv),mul_assoc,←split]
  exact eq.symm
end OMA.MultiPrimePrefix


/- Bound all large paths in a charged forest by the total remaining multiplicity. -/
namespace OMA.MultiPrimePrefix
open Finset OMA.LayerBudget

private theorem length_mul {a b : ℕ} (a0 : a≠0) (b0 : b≠0) :
    (a*b).primeFactorsList.length=a.primeFactorsList.length+b.primeFactorsList.length :=
  ArithmeticFunction.cardFactors_mul a0 b0

private theorem prime_product_length {α : Type*} {N : Finset α} {g : α→ℕ} (pr : ∀q∈N,(g q).Prime) :
    (∏q∈N,g q).primeFactorsList.length=N.card := by
  classical
  induction N using Finset.induction_on with
  | empty => simp
  | @insert x N h ih =>
    rw [prod_insert h,card_insert_of_notMem h]
    have xp := pr x (mem_insert_self ..)
    have np (q : α) (h : q∈N) := pr q (mem_insert_of_mem h)
    rw [length_mul xp.ne_zero (Finset.prod_ne_zero_iff.mpr (fun q h=>(np q h).ne_zero))]
    rw [Nat.primeFactorsList_prime xp,ih np]; simp [add_comm]

theorem large_tail {C t k B b : ℕ} {X : Finset ℕ} (kp : 0<k) (odd : Odd b) (b3 : 3≤b) (size : 2^b≤B)
    (pr : ∀q∈X,q.Prime ∧ q≠2) (above : ∀q∈X,B<q)
    (unique : ∀r∈X,∀q∈X,∀s∈X,r∣q+1 → r∣s+1 → q=s)
    (flat : C*(∏q∈X,(q+1))=2^t*k*(∏q∈X,q)) :
    (∏q∈X,(1+1/(q:ℚ)))≤(((B:ℚ)+1)/((B:ℚ)-1))^k.primeFactorsList.length*(4*(2:ℚ)^b/(4*(2:ℚ)^b-3)) := by
  classical
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  let L := X.filter (fun q=>g q∉X)
  let N := L.filter (fun q=>g q≠1)
  have lx : L⊆X := filter_subset ..
  have nl : N⊆L := filter_subset ..
  have path : (∏q∈X,(1+1/(q:ℚ)))≤∏q∈L,(fun x : ℕ=>((x:ℚ)+1)/((x:ℚ)-1)) q := path_bound g (fun x : ℕ=>((x:ℚ)+1)/((x:ℚ)-1)) _ X rfl
    (fun p hp=>(pr p hp).1.pos)
    (fun p hp hc=>by
      have le := two_mul_le (pr _ hc).1 (pr _ hc).2 (pr p hp).1 (pr p hp).2 (hg p).1
      have := (pr _ hc).1.two_le; omega)
    (fun p hp q hq hc he=>unique _ hc p hp q hq (hg p).1 (he ▸ (hg q).1))
    (fun p hp=>one_add_le_B (pr p hp).1.two_le)
    (fun p hp hc=>B_step (pr _ hc).1.two_le
      (two_mul_le (pr _ hc).1 (pr _ hc).2 (pr p hp).1 (pr p hp).2 (hg p).1))
  have leaf := leaf_bound odd b3 (L\N) (by
    intro q hq
    obtain ⟨ql,nq⟩ := mem_sdiff.mp hq
    have one : g q=1 := by by_contra ne; exact nq (mem_filter.mpr ⟨ql,ne⟩)
    exact ⟨(pr q (lx ql)).1,size.trans_lt (above q (lx ql)),
      two_pow_of_no_odd_prime (fun r rp n2 dv=>Finset.notMem_empty r ((hg q).2.1 one r rp n2 dv))⟩)
  have gp (q : ℕ) (hq : q∈N) : (g q).Prime ∧ g q≠2 ∧ g q∉X := by
    obtain ⟨ql,one⟩ := mem_filter.mp hq
    exact ⟨((hg q).2.2.1 one).1,((hg q).2.2.1 one).2.1,(mem_filter.mp ql).2⟩
  let V := ∏q∈N,g q
  have cop : Nat.Coprime V ((2^t)*(∏q∈X,q)) := Nat.Coprime.prod_left (fun q h=>
    (((Nat.coprime_primes (gp q h).1 Nat.prime_two).mpr (gp q h).2.1).pow_right t).mul_right
    (Nat.Coprime.prod_right (fun r hr=>(Nat.coprime_primes (gp q h).1 (pr r hr).1).mpr (fun e=>(gp q h).2.2 (e ▸ hr)))))
  have vcost : V∣∏q∈X,(q+1) := (Finset.prod_dvd_prod_of_dvd (s:=N) g (fun q:ℕ=>q+1) (fun q _=>(hg q).1)).trans
    (prod_dvd_prod_of_subset N X (fun q:ℕ=>q+1) (nl.trans lx))
  have rhs := vcost.mul_left C
  rw [flat] at rhs
  have vk : V∣k := cop.dvd_of_dvd_mul_right (by simpa only [mul_comm,mul_left_comm,mul_assoc] using rhs)
  have vlen : V.primeFactorsList.length=N.card := prime_product_length (fun q h=>(gp q h).1)
  have count : N.card≤k.primeFactorsList.length := by
    obtain ⟨w,hw⟩ := vk
    have wp : w≠0 := by intro e; rw [hw,e,mul_zero] at kp; omega
    rw [hw,length_mul (prod_ne_zero_iff.mpr (fun q h=>(gp q h).1.ne_zero)) wp,
      vlen]
    omega
  have b2 : 2≤B := (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤b)).trans size
  have base : 1≤(fun x : ℕ=>((x:ℚ)+1)/((x:ℚ)-1)) B := by
    have k : (2:ℚ)≤B := by exact_mod_cast b2
    apply (le_div_iff₀ (by linarith : (0:ℚ)<B-1)).mpr; linarith
  have pos (q : ℕ) (hq : q∈X) : 0≤(fun x : ℕ=>((x:ℚ)+1)/((x:ℚ)-1)) q := by
    have k : (1:ℚ)<q := by exact_mod_cast (pr q hq).1.one_lt
    exact div_nonneg (by positivity) (by linarith)
  have top : (∏q∈N,(fun x : ℕ=>((x:ℚ)+1)/((x:ℚ)-1)) q)≤(fun x : ℕ=>((x:ℚ)+1)/((x:ℚ)-1)) B^(k.primeFactorsList.length) := calc
    _ ≤ ∏_q∈N,(fun x : ℕ=>((x:ℚ)+1)/((x:ℚ)-1)) B := prod_le_prod (fun q h=>pos q (lx (nl h)))
      (fun q h=>B_anti b2 (above q (lx (nl h))).le)
    _ = (fun x : ℕ=>((x:ℚ)+1)/((x:ℚ)-1)) B^N.card := prod_const _
    _ ≤ _ := pow_le_pow_right₀ base count
  have all : (∏q∈X,(1+1/(q:ℚ)))≤(fun k : ℕ=>(((B:ℚ)+1)/((B:ℚ)-1))^k*(4*(2:ℚ)^b/(4*(2:ℚ)^b-3))) (k.primeFactorsList.length) := by
    apply path.trans
    rw [←prod_sdiff nl (f:=(fun x : ℕ=>((x:ℚ)+1)/((x:ℚ)-1))),mul_comm (∏_∈L\N,_)]
    exact mul_le_mul top leaf (prod_nonneg (fun q h=>pos q (lx (mem_sdiff.mp h).1)))
      (pow_nonneg (zero_le_one.trans base) _)
  exact all

/-- Finite-prefix tail with one slot for every unused ordinary child and
one slot for every residual prime factor counted with multiplicity. -/
theorem tail {d C t b B : ℕ} {Q : Finset ℕ} (dp : 0<d)
    (ord : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣d)
    (flat : C*(∏q∈Q,(q+1))=2^t*d*(∏q∈Q,q)) (odd : Odd b) (b3 : 3≤b) (size : 2^b≤B) :
    let P := Q.filter (fun r=>r≤B)
    let W := ∏r∈P,(r+1)
    let A := P.filter (fun r=>∀s∈P,¬r∣s+1)
    (∏q∈Q,(1+1/(q:ℚ)))≤(∏q∈P,(1+1/(q:ℚ)))*
      ((((B:ℚ)+1)/((B:ℚ)-1))^((d/d.gcd W).primeFactorsList.length+A.card)*(4*(2:ℚ)^b/(4*(2:ℚ)^b-3))) := by
  classical
  intro P W A
  let X := Q\P
  let v := d/d.gcd W
  let a := ∏r∈A,r
  let k := v*a
  have ps : P⊆Q := filter_subset ..
  have xs : X⊆Q := sdiff_subset
  have asub : A⊆P := filter_subset ..
  have gd : d.gcd W∣d := Nat.gcd_dvd_left ..
  have vp : v≠0 := by apply Nat.ne_of_gt; exact Nat.div_pos (Nat.le_of_dvd dp gd) (Nat.gcd_pos_of_pos_left W dp)
  have ap : a≠0 := prod_ne_zero_iff.mpr (fun r h=>(ord r (ps (asub h))).1.ne_zero)
  have kp : 0<k := Nat.pos_of_ne_zero (mul_ne_zero vp ap)
  have kl : k.primeFactorsList.length=v.primeFactorsList.length+A.card := by
    rw [length_mul vp ap,prime_product_length (fun r h=>(ord r (ps (asub h))).1)]
  have above (q : ℕ) (h : q∈X) : B<q := by
    obtain ⟨qs,no⟩ := mem_sdiff.mp h
    by_contra! le; exact no (mem_filter.mpr ⟨qs,le⟩)
  obtain ⟨V,bal⟩ := peel dp ord flat ps
  change V*(∏q∈X,(q+1))=2^t*k*(∏q∈X,q) at bal
  have pr q (h : q∈Q) := And.intro (ord q h).1 (ord q h).2.1
  have ker (r : ℕ) (rp : r.Prime) (rd : r∣d) : r∈d.primeFactors := Nat.mem_primeFactors.mpr ⟨rp,rd,dp.ne'⟩
  obtain ⟨_,_,uni,_,_,_,_,_⟩ := Generic.facts (V:=C) (K':=1) pr ker (by simpa using flat)
  have unique (r : ℕ) (hr : r∈X) := uni r (ord r (xs hr)).1 (ord r (xs hr)).2.1 (fun h=>(ord r (xs hr)).2.2 (Nat.dvd_of_mem_primeFactors h))
  have result := large_tail kp odd b3 size (fun q h=>pr q (xs h)) above (fun r hr q hq s hs=>unique r hr q (xs hq) s (xs hs)) bal
  rw [kl] at result
  rw [←prod_sdiff ps (f:=fun q : ℕ=>1+1/(q:ℚ)),mul_comm]
  exact mul_le_mul_of_nonneg_left result (prod_nonneg fun _ _=>by positivity)

end OMA.MultiPrimePrefix


/- Finite candidate checks for arbitrary charged forest components. -/
namespace OMA.MultiPrimePrefix
open Finset

/-- A computed bound forces a next prime. Enumerate divisors of the
remaining core and subsets of the ordinary roots still available. -/
theorem branch {d C t b B n J : ℕ} {Q P A F R : Finset ℕ} {rem : ℕ} {lo : ℚ}
    (dp : 0<d) (ord : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣d)
    (flat : C*(∏q∈Q,(q+1))=2^t*d*(∏q∈Q,q)) (off : ∀q∈Q,q∉F)
    (lower : lo≤∏q∈Q,(1+1/(q:ℚ))) (pref : Q.filter (fun r=>r≤b)=P)
    (aEq : P.filter (fun r=>∀s∈P,¬r∣s+1)=A)
    (left : d/d.gcd (∏r∈P,(r+1))=rem) (rise : b≤B) (on : Odd n) (nmin : 3≤n) (cut : 2^n≤B)
    (jcap : Nat.log 2 (B+1)≤J)
    (small : (∏q∈P,(1+1/(q:ℚ)))*
      ((((B:ℚ)+1)/((B:ℚ)-1))^(rem.primeFactorsList.length+A.card)*(4*(2:ℚ)^n/(4*(2:ℚ)^n-3)))<lo)
    (checked : ∀I∈A.powerset,∀δ∈rem.divisors,∀j∈range (J+1), let q := 2^j*δ*(∏r∈I,r)-1
      b<q → q≤B → q∉F → q∉R → ¬q.Prime) :
    ∃q∈R,Q.filter (fun r=>r≤q)=insert q P := by
  classical
  have non : (Q.filter (fun q=>b<q ∧ q≤B)).Nonempty := by
    by_contra! none
    have same : Q.filter (fun r=>r≤B)=P := by
      rw [←pref]; ext q
      simp only [Finset.mem_filter]
      constructor
      · intro h; refine ⟨h.1,?_⟩; by_contra! bq
        have hh : q∈Q.filter (fun q=>b<q ∧ q≤B) := mem_filter.mpr ⟨h.1,bq,h.2⟩
        rw [none] at hh; simp at hh
      · exact fun h=>⟨h.1,h.2.trans rise⟩
    have ub := tail dp ord flat on nmin cut
    dsimp only at ub
    rw [same,aEq,left] at ub
    exact (not_lt_of_ge (lower.trans ub)) small
  let q := (Q.filter (fun q=>b<q ∧ q≤B)).min' non
  obtain ⟨inQ,bq,qB⟩ := mem_filter.mp (Finset.min'_mem _ non)
  change q∈Q at inQ; change b<q at bq; change q≤B at qB
  have first (y : ℕ) (hy : y∈Q) (byy : b<y) : q≤y := by
    by_cases yB : y≤B
    · exact Finset.min'_le _ _ (mem_filter.mpr ⟨hy,byy,yB⟩)
    · omega
  obtain ⟨I,im,δ,dl,j,jl,shape⟩ := next_form dp ord flat pref inQ bq first
  have remp : 0<rem := left ▸ Nat.div_pos (Nat.le_of_dvd dp (Nat.gcd_dvd_left ..)) (Nat.gcd_pos_of_pos_left _ dp)
  have mem : q∈R := by
    by_contra nmem
    rw [aEq] at im
    rw [left] at dl
    have jj := jl.trans ((Nat.log_mono_right (b:=2) (Nat.succ_le_succ qB)).trans jcap)
    have s : 2^j*δ*(∏r∈I,r)-1=q := by omega
    have ck := checked I im δ (Nat.mem_divisors.mpr ⟨dl,remp.ne'⟩) j (mem_range.mpr (by omega))
    dsimp only at ck; rw [s] at ck
    exact ck bq qB (off q inQ) nmem (ord q inQ).1
  refine ⟨q,mem,?_⟩
  rw [←pref]; ext y
  simp only [mem_filter,mem_insert]
  constructor
  · intro h
    by_cases yl : y≤b
    · exact Or.inr ⟨h.1,yl⟩
    · exact Or.inl (le_antisymm h.2 (first _ h.1 (by omega)))
  · rintro (rfl|h)
    · exact ⟨inQ,le_rfl⟩
    · exact ⟨h.1,by omega⟩
end OMA.MultiPrimePrefix


/- Stream checked prefix rows in preorder. Each row contains its cutoff
and its surviving children; the pending stack reconstructs the prefix. -/
namespace OMA.MultiPrimePrefix
open Finset

private theorem grow {P Q : Finset ℕ} (sub : P⊆Q) :
    (∏q∈P,(1+1/(q:ℚ)))≤(∏q∈Q,(1+1/(q:ℚ))) := by
  apply Finset.prod_le_prod_of_subset_of_one_le sub
  · intro q _; positivity
  · intro q _ _; exact le_add_of_nonneg_right (by positivity)

/-- A valid stream consumes every possible prefix. Finite composite
witnesses provide small kernel computations for large rejected candidates. -/
theorem table {d C t start : ℕ} {Q P₀ F Wits : Finset ℕ} {lo hi : ℚ}
    (dp : 0<d) (ord : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣d)
    (flat : C*(∏q∈Q,(q+1))=2^t*d*(∏q∈Q,q)) (off : ∀q∈Q,q∉F)
    (lower : lo≤∏q∈Q,(1+1/(q:ℚ))) (upper : (∏q∈Q,(1+1/(q:ℚ)))≤hi)
    (initial : Q.filter (fun r=>r ≤ start)=P₀) (rows : List (ℕ×List ℕ)) :
    let ab (P : Finset ℕ) : ℚ := ∏r∈P,(1+1/(r:ℚ))
    let check (b : ℕ) (P : Finset ℕ) (row : ℕ×List ℕ) : Bool :=
      let B := row.1
      let n := 2*((Nat.log 2 B-1)/2)+1
      let A := P.filter (fun r=>∀s∈P,¬r∣s+1)
      let rem := d/d.gcd (∏r∈P,(r+1))
      let test (I : Finset ℕ) (δ j : ℕ) : Bool :=
        let q := 2^j*δ*(∏r∈I,r)-1
        let reject := decide (∃v∈Wits,1<v ∧ v<q ∧ q%v=0)
        decide (b<q → q≤B → q∉F → ¬q∣d → ab P*(1+1/(q:ℚ))≤hi → q∉row.2 →
          reject=true ∨ ¬q.Prime)
      let exps (I : Finset ℕ) (δ : ℕ) : Bool := (List.range (Nat.log 2 (B+1)+1)).all (test I δ)
      let factors (I : Finset ℕ) : Bool := decide (∀δ∈rem.divisors,exps I δ=true)
      decide (b≤B ∧ 3≤n ∧ 2^n≤B ∧
        ab P*((((B:ℚ)+1)/((B:ℚ)-1))^(rem.primeFactorsList.length+A.card)*(4*(2:ℚ)^n/(4*(2:ℚ)^n-3)))<lo) &&
        decide (∀I∈A.powerset,factors I=true)
    let step (stack : List (ℕ×Finset ℕ)) (row : ℕ×List ℕ) : Option (List (ℕ×Finset ℕ)) :=
      match stack with
      | [] => none
      | (b,P)::rest =>
        if hi<ab P then some rest else
        if check b P row then some (row.2.map (fun q=>(q,insert q P)) ++ rest) else none
    rows.foldlM step [(start,P₀)]=some [] → False := by
  intro ab check step
  let possible (z : ℕ×Finset ℕ) := Q.filter (fun r=>r≤z.1)=z.2
  have go (todo : List (ℕ×Finset ℕ)) (todoProof : ∃z∈todo,possible z)
      (cert : rows.foldlM step todo=some []) : False := by
    induction rows generalizing todo with
    | nil =>
      change some todo=some [] at cert
      have eq := Option.some.inj cert
      simp [eq] at todoProof
    | cons row rows ih =>
      cases todo with
      | nil => simp at todoProof
      | cons hd rest =>
        obtain ⟨b,P⟩ := hd
        by_cases high : hi<ab P
        · simp only [List.foldlM_cons,step,if_pos high] at cert
          apply ih rest ?_ cert
          obtain ⟨z,hz,hp⟩:=todoProof
          rcases List.mem_cons.mp hz with eq|hr
          · subst z
            change Q.filter (fun r=>r≤b)=P at hp
            have sub : P⊆Q := hp ▸ filter_subset ..
            exact (not_lt_of_ge ((grow sub).trans upper) high).elim
          · exact ⟨z,hr,hp⟩
        by_cases good : check b P row=true
        · simp only [List.foldlM_cons,step,if_neg high,if_pos good] at cert
          apply ih (row.2.map (fun q=>(q,insert q P)) ++ rest) ?_ cert
          obtain ⟨z,hz,hp⟩:=todoProof
          rcases List.mem_cons.mp hz with eq|hr
          · subst z
            change Q.filter (fun r=>r≤b)=P at hp
            let B := row.1
            let n := 2*((Nat.log 2 B-1)/2)+1
            let A := P.filter (fun r=>∀s∈P,¬r∣s+1)
            let rem := d/d.gcd (∏r∈P,(r+1))
            simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at good
            obtain ⟨⟨rise,n3,cut,small⟩,ck⟩ := good
            let F' := F∪(Icc (b+1) B).filter (fun q=>q∣d ∨ hi<ab P*(1+1/(q:ℚ)))
            have ps : P⊆Q := hp ▸ filter_subset ..
            have off' (q : ℕ) (hq : q∈Q) : q∉F' := by
              intro hz
              rcases mem_union.mp hz with hf|hs
              · exact off _ hq hf
              obtain ⟨interval,hd|gt⟩:=mem_filter.mp hs
              · exact (ord q hq).2.2 hd
              · have fresh : q∉P := by
                  intro hm
                  have a := (mem_Icc.mp interval).1
                  have k := (mem_filter.mp (hp.symm ▸ hm : q∈Q.filter (fun r=>r≤b))).2
                  omega
                have u := (grow (insert_subset hq ps)).trans upper
                rw [prod_insert fresh,mul_comm] at u
                exact (not_lt_of_ge u) gt
            obtain ⟨q,mem,pref⟩ := branch (A:=A) (F:=F') (R:=row.2.toFinset) (n:=n) (rem:=rem)
              dp ord flat off' lower hp rfl rfl rise ⟨_,rfl⟩ n3 cut le_rfl small (by
                intro I hiI δ hδ j hj q bq qB no nmem
                have outside : q∉F := fun h=>no (mem_union_left _ h)
                have rest : ¬(q∣d ∨ hi<ab P*(1+1/(q:ℚ))) := fun h=>
                  no (mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,qB⟩,h⟩))
                rcases ck I hiI δ hδ j (mem_range.mp hj) bq qB outside (fun h=>rest (Or.inl h))
                  (le_of_not_gt (fun h=>rest (Or.inr h))) (fun h=>nmem (List.mem_toFinset.mpr h)) with fact|np
                · obtain ⟨v,_,v1,vq,vd⟩:=fact
                  exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero vd) v1 vq
                · exact np)
            exact ⟨(q,insert q P),List.mem_append_left _ (List.mem_map.mpr ⟨q,List.mem_toFinset.mp mem,rfl⟩),pref⟩
          · exact ⟨z,List.mem_append_right _ hr,hp⟩
        · simp [List.foldlM_cons,step,high,good] at cert
  exact fun proof=>go _ ⟨_,List.mem_singleton_self _,initial⟩ proof
end OMA.MultiPrimePrefix


/- Uniform isolation of 5/4 for a forest with no remaining odd exceptional factors. -/
namespace OMA.ResidualGaussian
open Finset

theorem pure_quarter {C t : ℕ} {Q : Finset ℕ} (ord : ∀q∈Q,q.Prime ∧ q≠2)
    (flat : C*(∏q∈Q,(q+1))=2^t*(∏q∈Q,q)) :
    ¬ |(∏q∈Q,(1+1/(q:ℚ)))-5/4|≤1/10000 := by
  intro close
  obtain ⟨lower,upper⟩:=abs_le.mp close
  have init : Q.filter (fun q=>q≤2)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q mem
    obtain ⟨h,le⟩:=mem_filter.mp mem
    have low:=(ord q h).1.two_le
    have neq:=(ord q h).2
    omega
  apply OMA.MultiPrimePrefix.table (d:=1) (Wits:=({3,5,7,11,13,17,19,23,29,31}:Finset ℕ)) (F:=∅)
    (lo:=(12499/10000:ℚ)) (hi:=(12501/10000:ℚ)) (by decide)
    (fun q h=>⟨(ord q h).1,(ord q h).2,(ord q h).1.not_dvd_one⟩)
    (by simpa using flat) (by simp) (by linarith) (by linarith) init
    [(8,[7]),(32,[13,31]),(210,[103,127]),(512,[]),(655,[]),(118,[61]),(128,[127]),(216,[])] (by decide +kernel)
end OMA.ResidualGaussian


/- The forced closure and its reduced dyadic numerator depend only on the fixed odd core. -/
namespace OMA.ResidualClosure
open Finset

/-- Saturate the finite set of ordinary primes forced by a positive fixed source.
Every forcing chain starts at a divisor of the source and decreases strictly. -/
theorem saturate {M c : ℕ} (mp : 0<M) :
    ∃T : Finset ℕ, (∀q∈T,q.Prime ∧ q≠2 ∧ ¬q∣c ∧ (q∣M ∨ ∃r∈T,q<r ∧ q∣r+1)) ∧
      (∀q, q.Prime → q≠2 → ¬q∣c → (q∣M ∨ ∃r∈T,q∣r+1) → q∈T) ∧
      (∀q∈T,q≤M) := by
  classical
  let cert (T : Finset ℕ) := ∀q∈T,q.Prime ∧ q≠2 ∧ ¬q∣c ∧ (q∣M ∨ ∃r∈T,q<r ∧ q∣r+1)
  let fam:=((range (M+1)).powerset).filter cert
  let T:=fam.biUnion id
  have small {P : Finset ℕ} (h : cert P) : P⊆range (M+1) := by
    intro q hq
    have ne : P.Nonempty:=⟨q,hq⟩
    let t:=P.max' ne
    have tm : t∈P:=P.max'_mem ne
    have le : q≤t:=P.le_max' _ hq
    rcases (h t tm).2.2.2 with div|⟨r,hr,lt,_⟩
    · exact mem_range.mpr (by have:=Nat.le_of_dvd mp div; omega)
    · exact (lt.not_ge (P.le_max' r hr)).elim
  have all {P : Finset ℕ} (h : cert P) : P⊆T :=
    subset_biUnion_of_mem id (mem_filter.mpr ⟨mem_powerset.mpr (small h),h⟩)
  have ct : cert T := by
    intro q hq
    obtain ⟨P,mem,h⟩:=mem_biUnion.mp hq
    have hp:= (mem_filter.mp mem).2
    obtain ⟨rp,p2,off,source⟩:=hp q h
    exact ⟨rp,p2,off,source.imp id (fun ⟨r,hr,lt,d⟩=>⟨r,all hp hr,lt,d⟩)⟩
  refine ⟨T,ct,?_,fun q h=>by have:=mem_range.mp (small ct h); omega⟩
  intro q qp q2 off src
  apply all (P:=insert q T) _ (mem_insert_self ..)
  intro y mem
  rcases mem_insert.mp mem with eq|hy
  · subst y
    refine ⟨qp,q2,off,?_⟩
    rcases src with dvd|⟨r,hr,dv⟩
    · exact Or.inl dvd
    · obtain ⟨rr,r2,_,_⟩:=ct r hr
      have qle:=Nat.le_of_dvd (Nat.succ_pos r) dv
      have oq:=Nat.odd_iff.mp (qp.odd_of_ne_two q2)
      have orr:=Nat.odd_iff.mp (rr.odd_of_ne_two r2)
      exact Or.inr ⟨r,mem_insert_of_mem hr,by
        by_contra! le
        have : q=r ∨ q=r+1 := by omega
        rcases this with rfl|h
        · have d1 : q∣1 := by simpa using (Nat.dvd_add_iff_right (dvd_refl q)).mpr dv
          exact qp.not_dvd_one d1
        · omega,dv⟩
  · obtain ⟨pr,n2,oc,dd⟩:=ct y hy
    exact ⟨pr,n2,oc,dd.imp id (fun ⟨r,hr,lt,d⟩=>⟨r,mem_insert_of_mem hr,lt,d⟩)⟩

end OMA.ResidualClosure


/- For all balanced supports at one fixed core, the same forced set leaves a dyadic numerator and an odd divisor of five times the core. -/
namespace OMA.ResidualClosure
open Finset

theorem canonical_saturated {c U : ℕ} (oc : Odd c) (cu : c≤U) :
    ∃ T : Finset ℕ, (∀q∈T,q.Prime ∧ q≠2 ∧ ¬q∣c ∧ (q∣5*U ∨ ∃r∈T,q<r ∧ q∣r+1)) ∧
    (∀q, q.Prime → q≠2 → ¬q∣c → (q∣5*U ∨ ∃r∈T,q∣r+1) → q∈T) ∧
    (∀q∈T,q≤5*U) ∧
    (let N:=U*(∏q∈T,(q+1)); let D:=c*(∏q∈T,q)
     let X:=N/N.gcd D; let h:=D/N.gcd D
     h∣5*c ∧ Odd h ∧ h≤X ∧ ∀ V k (S : Finset ℕ), 5∣V →
       (∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c) →
       V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q) →
       X=2^(X.factorization 2) ∧ 5∣h ∧ h/5∣c ∧
       (∀q∈S\T,q≠5 ∧ ¬q∣(h/5)) ∧
       (V/5)*X*(∏q∈S\T,(q+1))=2^k*(h/5)*(∏q∈S\T,q)) := by
  classical
  have hc:=oc.pos
  obtain ⟨T,ct,closed,small⟩:=saturate (c:=c) (Nat.mul_pos (by decide : 0<5) (hc.trans_le cu))
  refine ⟨T,ct,closed,small,?_⟩
  intro N D X h
  let g:=N.gcd D
  have dp : 0<D := Nat.mul_pos hc (prod_pos (fun q m=>(ct q m).1.pos))
  have gp : 0<g := Nat.gcd_pos_of_pos_right N dp
  have H : h*g=D := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have Z : X*g=N := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have co : h.Coprime X := (Nat.coprime_div_gcd_div_gcd gp).symm
  have divs : (∏q∈T,q)∣5*N := by
    apply Finset.prod_primes_dvd _ (fun q h=>(ct q h).1.prime)
    intro q h
    rcases (ct q h).2.2.2 with dv|⟨r,rt,_,dv⟩
    · exact dv.trans (show 5*U∣5*N by dsimp [N]; rw [←mul_assoc]; exact dvd_mul_right ..)
    · exact (dv.trans (dvd_prod_of_mem (fun r : ℕ=>r+1) rt)).trans
        (show (∏r∈T,(r+1))∣5*N by dsimp [N]; rw [←mul_assoc]; exact dvd_mul_left ..)
  have d5c : h∣5*c := by
    apply co.dvd_of_dvd_mul_left
    have dvd : h*g∣(X*(5*c))*g := by
      rw [H,show X*(5*c)*g=c*(5*(X*g)) by ring,Z]
      exact Nat.mul_dvd_mul_left c divs
    exact Nat.dvd_of_mul_dvd_mul_right gp dvd
  have oh : Odd h := (oc.mul (prod_induction _ Odd (fun _ _=>Odd.mul) odd_one
      (fun q m=>(ct q m).1.odd_of_ne_two (ct q m).2.1))).of_dvd_nat (show h∣D from H ▸ dvd_mul_right ..)
  have dn : D≤N := Nat.mul_le_mul cu (prod_le_prod' (fun q _=>Nat.le_succ q))
  refine ⟨d5c,oh,Nat.div_le_div_right dn,?_⟩
  intro V k S seed ord flat
  have sub:=support hc (fun q h=>⟨(ord q h).1,(ord q h).2.1⟩) flat (T:=T) (by
    intro q qt
    obtain ⟨p,n2,off,src⟩:=ct q qt
    exact ⟨p,n2,off,src.imp (fun d=>d.trans (Nat.mul_dvd_mul_right seed U)) id⟩)
  obtain ⟨hp,hx,ord',eq⟩:=normalize hc cu ord flat sub
  change 0<h at hp
  change h≤X at hx
  change V*X*(∏q∈S\T,(q+1))=2^k*h*(∏q∈S\T,q) at eq
  have ex (r : ℕ) (pr : r.Prime) (r2 : r≠2) (dn : r∣5*N) : r∉S\T := by
    intro rm
    obtain ⟨rs,rt⟩:=mem_sdiff.mp rm
    apply rt (closed r pr r2 (ord r rs).2.2 ?_)
    change r∣5*(U*(∏q∈T,(q+1))) at dn
    rw [←mul_assoc] at dn
    rcases pr.dvd_mul.mp dn with du|ds
    · exact Or.inl du
    · exact Or.inr ((pr.prime.dvd_finsetProd_iff _).mp ds)
  have no (r : ℕ) (pr : r.Prime) (r2 : r≠2) (dn : r∣5*N) :
      ¬r∣2^k*(∏q∈S\T,q) := by
    intro dvd
    rcases pr.dvd_mul.mp dvd with dv|ds
    · exact r2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow dv))
    · obtain ⟨q,qm,dv⟩:=(pr.prime.dvd_finsetProd_iff _).mp ds
      exact ex r pr r2 dn ((Nat.prime_dvd_prime_iff_eq pr (ord' q qm).1).mp dv ▸ qm)
  have pow : X=2^(X.factorization 2) := by
    apply Nat.eq_of_factorization_eq (hp.trans_le hx).ne' (by positivity)
    intro r
    by_cases r2 : r=2
    · subst r; rw [Nat.factorization_pow_self Nat.prime_two]
    by_cases pr : r.Prime
    · have nd : ¬r∣X := by
        intro dx
        have dn : r∣5*N := dx.trans ((show X∣N from Z ▸ dvd_mul_right ..).trans (dvd_mul_left ..))
        have dv : r∣h*(2^k*(∏q∈S\T,q)) := by
          rw [show h*(2^k*(∏q∈S\T,q))=2^k*h*(∏q∈S\T,q) by ring,←eq]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dx V) _
        exact (Nat.not_coprime_of_dvd_of_dvd pr.one_lt ((pr.dvd_mul.mp dv).resolve_right (no r pr r2 dn)) dx) co
      rw [Nat.factorization_eq_zero_of_not_dvd nd,Nat.factorization_eq_zero_of_not_dvd (fun d=>r2
        ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow d)))]
    · simp [Nat.factorization_eq_zero_of_not_prime _ pr]
  have five : 5∣h := by
    have d : 5∣h*(2^k*(∏q∈S\T,q)) := by
      rw [show h*(2^k*(∏q∈S\T,q))=2^k*h*(∏q∈S\T,q) by ring,←eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left seed _) _
    exact (Nat.prime_five.dvd_mul.mp d).resolve_right (no _ Nat.prime_five (by decide) (dvd_mul_right ..))
  have hz:=Nat.mul_div_cancel' five
  have vz:=Nat.mul_div_cancel' seed
  refine ⟨pow,five,Nat.dvd_of_mul_dvd_mul_left (by decide : 0<5) (hz.symm ▸ d5c),?_,?_⟩
  · intro q qm
    exact ⟨fun e=>ex 5 Nat.prime_five (by decide) (dvd_mul_right ..) (e ▸ qm),
      fun d=>(ord' q qm).2.2 (d.trans (show h/5∣h from ⟨5,(Nat.div_mul_cancel five).symm⟩))⟩
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0<5)
    calc _ = (5*(V/5))*X*(∏q∈S\T,(q+1)) := by ring
         _ = 2^k*(5*(h/5))*(∏q∈S\T,q) := by rw [hz,vz,eq]
         _ = _ := by ring

end OMA.ResidualClosure

namespace OMA.ResidualClosure
open Finset

theorem canonical {c U : ℕ} (oc : Odd c) (cu : c≤U) :
    ∃ T : Finset ℕ, (∀q∈T,q.Prime ∧ q≠2 ∧ ¬q∣c ∧ (q∣5*U ∨ ∃r∈T,q<r ∧ q∣r+1)) ∧
    (∀q∈T,q≤5*U) ∧
    (let N:=U*(∏q∈T,(q+1)); let D:=c*(∏q∈T,q)
     let X:=N/N.gcd D; let h:=D/N.gcd D
     h∣5*c ∧ Odd h ∧ h≤X ∧ ∀ V k (S : Finset ℕ), 5∣V →
       (∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c) →
       V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q) →
       X=2^(X.factorization 2) ∧ 5∣h ∧ h/5∣c ∧
       (∀q∈S\T,q≠5 ∧ ¬q∣(h/5)) ∧
       (V/5)*X*(∏q∈S\T,(q+1))=2^k*(h/5)*(∏q∈S\T,q)) := by
  obtain ⟨T,cert,_,small,rest⟩:=canonical_saturated oc cu
  exact ⟨T,cert,small,rest⟩
end OMA.ResidualClosure


/- Track both odd and binary allocations between the two coprime Gaussian seed factors. -/
namespace OMA.ResidualGaussian
open Finset

theorem split {F G k d : ℕ} (od : Odd d) {P : Finset ℕ}
    (ord : ∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣d)
    (bal : F*G*(∏q∈P,(q+1))=2^k*d*(∏q∈P,q)) :
    ∃ T⊆P, ∃ i≤k, ∃ e, e∣d ∧ F*(∏q∈T,(q+1))=2^i*e*(∏q∈T,q) ∧
      G*(∏q∈P\T,(q+1))=2^(k-i)*(d/e)*(∏q∈P\T,q) := by
  classical
  obtain ⟨T,sub,i,e,ed,eq,_,_⟩:=OMA.GeneralComponent.component_divisor od.pos ord bal
  let R:=P\T
  have ep:=Nat.pos_of_dvd_of_pos ed od.pos
  have tp : 0<∏q∈T,q := prod_pos (fun q h=>(ord q (sub h)).1.pos)
  have rem : 2^i*e*(G*(∏q∈R,(q+1)))=2^k*d*(∏q∈R,q) := by
    apply Nat.eq_of_mul_eq_mul_right tp
    rw [←prod_sdiff sub (f:=fun q : ℕ=>q+1),←prod_sdiff sub (f:=fun q : ℕ=>q)] at bal
    calc _ = (2^i*e*(∏q∈T,q))*(G*(∏q∈R,(q+1))) := by ring
         _ = _ := by rw [←eq]; dsimp [R]; linear_combination bal
  have oddR : Odd (∏q∈R,q) := prod_induction _ Odd (fun _ _=>Odd.mul) odd_one
    (fun q h=>(ord q (sdiff_subset h)).1.odd_of_ne_two (ord q (sdiff_subset h)).2.1)
  have oddTotal := od.mul oddR
  have dvd : 2^i∣2^k*(d*(∏q∈R,q)) := by
    rw [←mul_assoc,←rem,mul_assoc]
    exact dvd_mul_right ..
  have cp : (2^i).Coprime (d*(∏q∈R,q)) := (Nat.coprime_two_left.mpr oddTotal).pow_left i
  have le := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp (cp.dvd_of_dvd_mul_right dvd)
  refine ⟨T,sub,i,le,e,ed,eq,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0<2^i*e from Nat.mul_pos (by positivity) ep)
  calc _ = 2^k*d*(∏q∈R,q) := rem
       _ = (2^i*2^(k-i))*(e*(d/e))*(∏q∈R,q) := by
         rw [←pow_add,show i+(k-i)=k by omega,Nat.mul_div_cancel' ed]
       _ = _ := by dsimp only [R]; ring

end OMA.ResidualGaussian


/- Count prime factors of an odd binary index by allocating Gaussian layers. -/
/- The split is due to futurum-dev and the Gaussian quotient estimate is from the bounded-index reduction. -/
namespace OMA.ResidualGaussian
open Finset
open scoped Classical

theorem abundance_of_eq {F k d : ℕ} {P : Finset ℕ} (pr : ∀q∈P,q.Prime)
    (eq : F*(∏q∈P,(q+1))=2^k*d*(∏q∈P,q)) :
    (F:ℚ)*(∏q∈P,(1+1/(q:ℚ)))=2^k*d := by
  rw [OMA.LayerBudget.abundance pr, ←mul_div_assoc]
  apply (div_eq_iff (by exact_mod_cast (Finset.prod_pos (fun q h=>(pr q h).pos)).ne' : ((∏q∈P,q : ℕ):ℚ)≠0)).mpr
  exact_mod_cast eq

/-- The statement keeps the whole abundance penalty, so it also applies
after arbitrary earlier component extractions. -/
theorem component_list_cost (L : List ℕ) {d k X : ℕ} {P : Finset ℕ}
    (od : Odd d) (pr : ∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣d)
    (gap : ∀C∈L,∃t : ℕ,2^t < C ∧ 3*C < 4*2^t)
    (bal : (L.prod*X)*(∏q∈P,(q+1))=2^k*d*(∏q∈P,q)) :
    (3/2:ℚ)^(L.length-d.primeFactorsList.length) ≤ ∏q∈P,(1+1/(q:ℚ)) := by
  induction L generalizing d k P with
  | nil =>
    simp only [List.length_nil,Nat.zero_sub,pow_zero]
    exact one_le_prod (fun q h=>le_add_of_nonneg_right (by positivity))
  | cons C L ih =>
    obtain ⟨t,lo,hi⟩ := gap C List.mem_cons_self
    have eq : C*(L.prod*X)*(∏q∈P,(q+1))=2^k*d*(∏q∈P,q) := by simpa only [List.prod_cons,mul_assoc] using bal
    obtain ⟨T,sub,i,_,e,ed,first,rest⟩ := split od pr eq
    let R:=P\T
    let d':=d/e
    have dd : d'∣d := Nat.div_dvd_of_dvd ed
    have ro := od.of_dvd_nat dd
    have rp (q : ℕ) (h : q∈R) : q.Prime ∧ q≠2 ∧ ¬q∣d' :=
      ⟨(pr q (sdiff_subset h)).1,(pr q (sdiff_subset h)).2.1,fun hq=>(pr q (sdiff_subset h)).2.2 (hq.trans dd)⟩
    have lower := ih ro rp (fun v h=>gap v (List.mem_cons_of_mem _ h)) rest
    let A:=fun Q : Finset ℕ=>∏q∈Q,(1+1/(q:ℚ))
    change (3/2:ℚ)^(L.length-d'.primeFactorsList.length) ≤ A R at lower
    have fix : A R * A T=A P := Finset.prod_sdiff sub
    have one : 1 ≤ A T := one_le_prod (fun q h=>le_add_of_nonneg_right (by positivity))
    change (3/2:ℚ)^((C::L).length-d.primeFactorsList.length) ≤ A P
    rw [←fix,List.length_cons]
    by_cases pure : e=1
    · have de : d'=d := by simp [d',pure]
      rw [de] at lower
      rw [pure,mul_one] at first
      have acc := abundance_of_eq (d:=1) (fun q h=>(pr q (sub h)).1) (by simpa using first)
      change (C:ℚ)*A T=2^i*1 at acc
      rw [mul_one] at acc
      have ci : C ≤ 2^i := by
        exact_mod_cast (show (C:ℚ) ≤ 2^i from by rw [←acc]; exact le_mul_of_one_le_right (by positivity) one)
      have it : t < i := by
        by_contra! no
        have := Nat.pow_le_pow_right (by decide : 0 < 2) no
        omega
      have lim := Nat.pow_le_pow_right (by decide : 0 < 2) (show t+1 ≤ i by omega)
      rw [pow_succ] at lim
      have pureCost : (3/2:ℚ) ≤ A T := by
        have prev : 3*(C:ℚ) < 4*(2:ℚ)^t := by exact_mod_cast hi
        have gr : (2:ℚ)^t*2 ≤ 2^i := by exact_mod_cast lim
        have cp : (0:ℚ) < C := by exact_mod_cast (show 0 < C by omega)
        apply le_of_not_gt
        intro small
        nlinarith only [mul_lt_mul_of_pos_left small cp,acc,prev,gr]
      have er : L.length+1-d.primeFactorsList.length ≤ (L.length-d.primeFactorsList.length)+1 := by omega
      exact (pow_le_pow_right₀ (by norm_num : 1 ≤ (3/2:ℚ)) er).trans (by
        rw [pow_succ]; exact mul_le_mul lower pureCost (by norm_num) (by exact le_trans (by positivity) lower))
    · have ep := Nat.pos_of_dvd_of_pos ed od.pos
      have em : 1 ≤ e.primeFactorsList.length := by
        obtain ⟨p,pp,pd⟩ := Nat.exists_prime_and_dvd pure
        exact List.length_pos_of_mem ((Nat.mem_primeFactorsList ep.ne').mpr ⟨pp,pd⟩)
      have prod : e*d'=d := Nat.mul_div_cancel' ed
      have size := (Nat.perm_primeFactorsList_mul ep.ne' ro.pos.ne').length_eq
      rw [prod,List.length_append] at size
      have diff : L.length+1-d.primeFactorsList.length ≤ L.length-d'.primeFactorsList.length := by omega
      exact ((pow_le_pow_right₀ (by norm_num : 1 ≤ (3/2:ℚ)) diff).trans lower).trans
        (le_mul_of_one_le_right (le_trans (by positivity) lower) one)

theorem component_list_count (L : List ℕ) {d k X : ℕ} {P : Finset ℕ}
    (od : Odd d) (pr : ∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣d)
    (gap : ∀C∈L,∃t : ℕ,2^t < C ∧ 3*C < 4*2^t)
    (bal : (L.prod*X)*(∏q∈P,(q+1))=2^k*d*(∏q∈P,q))
    (ab : (∏q∈P,(1+1/(q:ℚ))) ≤ 2) :
    L.length ≤ d.primeFactorsList.length+1 := by
  have lim := (component_list_cost L od pr gap bal).trans ab
  by_contra! no
  have exp : 2 ≤ L.length-d.primeFactorsList.length := by omega
  have gr := pow_le_pow_right₀ (by norm_num : 1 ≤ (3/2:ℚ)) exp
  norm_num at gr
  linarith

end OMA.ResidualGaussian

namespace Erdos1052.AurifeuilleTower

/-- The smaller of the two Aurifeuillean denominators gives a quotient
strictly inside a dyadic interval. Its product with the old seed divides
the new seed. -/
theorem factor_step (m k : ℕ) (hm : Odd m) (hm7 : 7 ≤ m) (hk : Odd k) (hk3 : 3 ≤ k) :
    ∃ C t : ℕ, 2^t < C ∧ 3*C < 4*2^t ∧ (4^m+1)*C ∣ 4^(m*k)+1 := by
  let z : GaussianInt := ⟨1, 1⟩

  let F (n : ℕ) : ℕ := (z ^ n - 1).norm.natAbs

  let G (n : ℕ) : ℕ := (z ^ n + 1).norm.natAbs

  have cast_F (n : ℕ) : (F n : ℤ) = (z ^ n - 1).norm :=
    Int.natAbs_of_nonneg (GaussianInt.norm_nonneg _)

  have cast_G (n : ℕ) : (G n : ℤ) = (z ^ n + 1).norm :=
    Int.natAbs_of_nonneg (GaussianInt.norm_nonneg _)


  have norm_dvd {u v : GaussianInt} (h : u ∣ v) : u.norm.natAbs ∣ v.norm.natAbs := by
    obtain ⟨k, rfl⟩ := h
    exact ⟨k.norm.natAbs, by rw [Zsqrtd.norm_mul, Int.natAbs_mul]⟩

  have factor_dvd {n m : ℕ} (h : n ∣ m) : F n ∣ F m :=
    norm_dvd (dvd_pow_sub_one_of_dvd h)

  have other_factor_dvd (n k : ℕ) (hk : Odd k) : G n ∣ G (n * k) := by
    apply norm_dvd
    simpa [pow_mul] using hk.add_dvd_pow_add_pow (z ^ n) (1 : GaussianInt)

  have factor_pair {n : ℕ} (hn : Odd n) : F n * G n = 4 ^ n + 1 := by
    obtain ⟨k, hk⟩ := hn
    have hshape : n = 2 * k + 1 := by omega
    have h4 : z ^ 4 = ((-4 : ℤ) : GaussianInt) := by decide
    have h2 : z ^ 2 = (⟨0, 2⟩ : GaussianInt) := by decide
    have hprod : (z ^ n - 1) * (z ^ n + 1) = z ^ (4 * k) * z ^ 2 - 1 := by
      rw [← pow_add, show 4*k+2 = n*2 by omega, pow_mul]
      ring
    apply Int.ofNat_injective
    change ((F n * G n : ℕ) : ℤ) = ((4 ^ n + 1 : ℕ) : ℤ)
    push_cast
    rw [cast_F, cast_G, ← Zsqrtd.norm_mul, hprod, pow_mul, h4, ← Int.cast_pow, h2]
    rw [hshape, pow_add, pow_mul]
    simp [Zsqrtd.norm, Zsqrtd.re_mul, Zsqrtd.im_mul, sq]
    ring_nf
    rw [show (16 : ℤ) ^ k = (-4 : ℤ)^k * (-4 : ℤ)^k by rw [← mul_pow]; norm_num]
    have hreal : ((-4 : GaussianInt) ^ k).re = (-4 : ℤ)^k := by
      change (((-4 : ℤ) : GaussianInt)^k).re = _
      rw [← Int.cast_pow, Zsqrtd.re_intCast]
    have himag : ((-4 : GaussianInt) ^ k).im = 0 := by
      change (((-4 : ℤ) : GaussianInt)^k).im = _
      rw [← Int.cast_pow, Zsqrtd.im_intCast]
    rw [hreal, himag]
    ring

  have coordinates_of_odd_power (j : ℕ) :
      (((z ^ (2*j+1)).re = (2 : ℤ)^j) ∨ (z ^ (2*j+1)).re = -(2 : ℤ)^j) ∧
      (((z ^ (2*j+1)).im = (2 : ℤ)^j) ∨ (z ^ (2*j+1)).im = -(2 : ℤ)^j) := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [show 2*(j+1)+1=(2*j+1)+2 by omega, pow_add,
        show z^2=(⟨0,2⟩ : GaussianInt) by decide, Zsqrtd.re_mul, Zsqrtd.im_mul, pow_succ (2:ℤ)]
      simp only [mul_zero, neg_one_mul, zero_add, add_zero]
      rcases ih with ⟨hr | hr, hi | hi⟩ <;> rw [hr, hi] <;> simp


  have opposite_deviations {m j : ℕ} (e : m=2*j+1) :
      (F m + 2^(j+1) = 2^m+1 ∧ G m = 2^m+1+2^(j+1)) ∨
      (G m + 2^(j+1) = 2^m+1 ∧ F m = 2^m+1+2^(j+1)) := by
    let x := z^m
    have hn : x.norm = (2:ℤ)^m := by
      change (Zsqrtd.normMonoidHom (z^m)) = _
      rw [map_pow, show Zsqrtd.normMonoidHom z = 2 by decide]
    have hf : (F m : ℤ) = x.norm + 1 - 2*x.re := by
      rw [cast_F]; change (x-1).norm = _
      simp [Zsqrtd.norm]
      ring
    have hg : (G m : ℤ) = x.norm + 1 + 2*x.re := by
      rw [cast_G]; change (x+1).norm = _
      simp [Zsqrtd.norm]
      ring
    have signs : x.re = (2 : ℤ)^j ∨ x.re = -(2 : ℤ)^j := by
      dsimp [x]; rw [e]; exact (coordinates_of_odd_power j).1
    rw [hn] at hf hg
    rcases signs with h | h
    · left; rw [h] at hf hg
      constructor <;> zify <;> rw [pow_succ] <;> linarith
    · right; rw [h] at hf hg
      constructor <;> zify <;> rw [pow_succ] <;> linarith

  have interval_by_deviation {A T u d y : ℕ}
      (hT : 2 ≤ T) (hu : 2 ≤ u) (hA : 8*T ≤ A)
      (hd : d+T = A+1) (hlo : A*u^2+1 ≤ y+T*u)
      (hhi : y ≤ A*u^2+1+T*u) : d*u^2 < y ∧ 3*y < 4*d*u^2 := by
    obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le hu
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hT
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hA
    have hs := congrArg (fun a : ℕ => a*u^2) hd
    have low : u^2+T*u < T*u^2+1 := by rw [hv, ht]; ring_nf; omega
    have high : 3*(A*u^2+1+T*u)+4*T*u^2 < 4*((A+1)*u^2) := by
      rw [hb, hv, ht]; ring_nf; omega
    constructor <;> nlinarith only [hs, hlo, hhi, low, high]


  have layer_gap {m k : ℕ} (hm : Odd m) (hk : Odd k) (hm7 : 7 ≤ m) (hk3 : 3 ≤ k) :
      ∃ D : ℕ, (D = F (m*k) / F m ∨ D = G (m*k) / G m) ∧
        D ∣ (4^(m*k)+1)/(4^m+1) ∧ 2^(m*k-m) < D ∧ 3*D < 4*2^(m*k-m) := by
    obtain ⟨j, hj⟩ := hm
    have hmj : m = 2*j+1 := by omega
    have hmOdd : Odd m := ⟨j, hj⟩
    obtain ⟨b, hb⟩ := hk
    have hkb : k = 2*b+1 := by omega
    have hkOdd : Odd k := ⟨b, hb⟩
    let l := m*b
    let u := 2^l
    have hidx : m*k = m+l*2 := by rw [hkb]; dsimp [l]; ring
    have hl : 1 ≤ l := Nat.mul_pos (by omega) (by omega)
    have hu : 2 ≤ u := Nat.pow_le_pow_right (by decide : 0 < 2) hl
    have hbase : 2 ≤ 2^(j+1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ j+1)
    have h8 : 8*2^(j+1) ≤ 2^m := by
      rw [show 8*2^(j+1) = 2^(3+(j+1)) by rw [pow_add 2 3 (j+1)]; norm_num]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hscale : 2^(m*k-m) = u^2 := by
      rw [show m*k-m=l*2 by omega, pow_mul]
    have hcenter : 2^(m*k) = 2^m*u^2 := by rw [hidx, pow_add, pow_mul]
    have hdelta : 2^(j+l+1) = 2^(j+1)*u := by rw [show j+l+1=j+1+l by omega, pow_add]
    have hn := opposite_deviations (m:=m*k) (j:=j+l) (by omega)
    rw [hcenter, hdelta] at hn
    have hF : 2^m*u^2+1 ≤ F (m*k)+2^(j+1)*u ∧ F (m*k) ≤ 2^m*u^2+1+2^(j+1)*u := by omega
    have hG : 2^m*u^2+1 ≤ G (m*k)+2^(j+1)*u ∧ G (m*k) ≤ 2^m*u^2+1+2^(j+1)*u := by omega
    obtain ⟨f, hf⟩ := factor_dvd (dvd_mul_right m k)
    obtain ⟨g, hg⟩ := other_factor_dvd m k hkOdd
    have hprod : 4^(m*k)+1 = (4^m+1)*(f*g) := by
      rw [← factor_pair (hmOdd.mul hkOdd), ← factor_pair hmOdd, hf, hg]; ring
    have hquot : (4^(m*k)+1)/(4^m+1) = f*g := by
      rw [hprod, Nat.mul_div_cancel_left _ (by positivity)]
    have fpos : 0 < F m := by
      have h := factor_pair hmOdd
      by_contra! h0; rw [Nat.eq_zero_of_le_zero h0, zero_mul] at h; exact Nat.noConfusion h
    have gpos : 0 < G m := by
      have h := factor_pair hmOdd
      by_contra! h0; rw [Nat.eq_zero_of_le_zero h0, mul_zero] at h; exact Nat.noConfusion h
    have finish (d y x : ℕ) (he : y = d*x) (hd : d+2^(j+1)=2^m+1)
        (hy : 2^m*u^2+1 ≤ y+2^(j+1)*u ∧ y ≤ 2^m*u^2+1+2^(j+1)*u) :
        2^(m*k-m) < x ∧ 3*x < 4*2^(m*k-m) := by
      obtain ⟨low, high⟩ := interval_by_deviation hbase hu h8 hd hy.1 hy.2
      rw [he] at low high
      rw [hscale]
      exact ⟨Nat.lt_of_mul_lt_mul_left low, Nat.lt_of_mul_lt_mul_left
        (show d*(3*x) < d*(4*u^2) by simpa only [mul_assoc, mul_left_comm, mul_comm] using high)⟩
    rw [hquot]
    rcases opposite_deviations hmj with ⟨hsmall,_⟩ | ⟨hsmall,_⟩
    · exact ⟨f, Or.inl (by rw [hf, Nat.mul_div_cancel_left _ fpos]), dvd_mul_right f g,
        finish _ _ _ hf hsmall hF⟩
    · exact ⟨g, Or.inr (by rw [hg, Nat.mul_div_cancel_left _ gpos]), dvd_mul_left g f,
        finish _ _ _ hg hsmall hG⟩
  obtain ⟨D, _, hd, hlo, hhi⟩ := layer_gap hm hk hm7 hk3
  have hmdiv : 4^m+1 ∣ 4^(m*k)+1 := by
    simpa only [pow_mul, one_pow] using hk.nat_add_dvd_pow_add_pow (4^m) 1
  refine ⟨D,m*k-m,hlo,hhi,?_⟩
  obtain ⟨y,hy⟩ := hd
  refine ⟨y,?_⟩
  calc 4^(m*k)+1 = (4^m+1)*((4^(m*k)+1)/(4^m+1)) := (Nat.mul_div_cancel' hmdiv).symm
       _ = _ := by rw [hy, Nat.mul_assoc]

end Erdos1052.AurifeuilleTower

namespace OMA.ResidualGaussian
open Finset

private theorem initial_gap {p : ℕ} (p0 : 0 < p) :
    ∃t : ℕ,2^t < 4^p+1 ∧ 3*(4^p+1) < 4*2^t := by
  refine ⟨2*p,?_⟩
  rw [pow_mul,show (2:ℕ)^2=4 by decide]
  have : 4 ≤ 4^p := by simpa using Nat.pow_le_pow_right (by decide : 0 < 4) p0
  omega

private theorem two_initial_gaps {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (po : Odd p) (qo : Odd q) :
    ∃A B : ℕ, A*B∣4^(p*q)+1 ∧ (∃t : ℕ,2^t < A ∧ 3*A < 4*2^t) ∧ (∃t : ℕ,2^t < B ∧ 3*B < 4*2^t) := by
  have p3 : 3 ≤ p := by have := pp.two_le;have := Nat.odd_iff.mp po;omega
  have q3 : 3 ≤ q := by have := qp.two_le;have := Nat.odd_iff.mp qo;omega
  by_cases p7 : 7 ≤ p
  · obtain ⟨D,t,lo,hi,dv⟩ := Erdos1052.AurifeuilleTower.factor_step p q po p7 qo q3
    exact ⟨4^p+1,D,dv,initial_gap pp.pos,t,lo,hi⟩
  by_cases q7 : 7 ≤ q
  · obtain ⟨D,t,lo,hi,dv⟩ := Erdos1052.AurifeuilleTower.factor_step q p qo q7 po p3
    exact ⟨4^q+1,D,by simpa [Nat.mul_comm p q] using dv,initial_gap qp.pos,t,lo,hi⟩
  have small (r : ℕ) (r3 : 3 ≤ r) (r7 : ¬7 ≤ r) (odd : Odd r) : r=3 ∨ r=5 := by
    have := Nat.odd_iff.mp odd
    omega
  rcases small p p3 p7 po with rfl|rfl <;> rcases small q q3 q7 qo with rfl|rfl
  · exact ⟨65,37,by decide,⟨6,by decide,by decide⟩,5,by decide,by decide⟩
  · exact ⟨65,5,by decide,⟨6,by decide,by decide⟩,2,by decide,by decide⟩
  · exact ⟨1025,1321,by decide,⟨10,by decide,by decide⟩,10,by decide,by decide⟩
  · exact ⟨1025,5,by decide,⟨10,by decide,by decide⟩,2,by decide,by decide⟩

private theorem extend (m : ℕ) (mo : Odd m) (m7 : 7 ≤ m) (L : List ℕ)
    (good : ∀p∈L,Odd p ∧ 3 ≤ p) :
    Odd L.prod ∧ ∃F : List ℕ,F.length=L.length ∧ (4^m+1)*F.prod∣4^(m*L.prod)+1 ∧
      ∀C∈F,∃t : ℕ,2^t < C ∧ 3*C < 4*2^t := by
  induction L with
  | nil => exact ⟨odd_one,[],by simp,by simp,by simp⟩
  | cons p L ih =>
    obtain ⟨po,p3⟩ := good p List.mem_cons_self
    obtain ⟨lo,F,len,dv,all⟩ := ih (fun q h=>good q (List.mem_cons_of_mem _ h))
    have v7 := m7.trans (Nat.le_mul_of_pos_right m lo.pos)
    obtain ⟨D,t,low,hi,part⟩ := Erdos1052.AurifeuilleTower.factor_step (m*L.prod) p (mo.mul lo) v7 po p3
    refine ⟨by simpa using po.mul lo,D::F,by simpa using len,?_,?_⟩
    · simpa only [List.prod_cons,Nat.mul_assoc,Nat.mul_comm p L.prod,Nat.mul_comm F.prod D] using
        (Nat.mul_dvd_mul_right dv D).trans part
    · intro C h
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨t,low,hi⟩
      · exact all C h

theorem all_index_layers {m : ℕ} (mo : Odd m) :
    ∃F : List ℕ,F.length=m.primeFactorsList.length ∧ F.prod∣4^m+1 ∧
      ∀C∈F,∃t : ℕ,2^t < C ∧ 3*C < 4*2^t := by
  have prod := Nat.prod_primeFactorsList mo.pos.ne'
  have pair (p : ℕ) (h : p∈m.primeFactorsList) : p.Prime ∧ Odd p := ⟨Nat.prime_of_mem_primeFactorsList h,mo.of_dvd_nat (Nat.dvd_of_mem_primeFactorsList h)⟩
  cases eq : m.primeFactorsList with
  | nil => exact ⟨[],by simp,by simp,by simp⟩
  | cons p L =>
    rw [eq] at pair prod
    obtain ⟨pp,po⟩ := pair p List.mem_cons_self
    cases L with
    | nil =>
      simp only [List.prod_cons,List.prod_nil,mul_one] at prod
      subst m
      exact ⟨[4^p+1],by simp,by simp,by simpa using initial_gap pp.pos⟩
    | cons q L =>
      obtain ⟨qp,qo⟩ := pair q (by simp)
      obtain ⟨A,B,part,first,second⟩ := two_initial_gaps pp qp po qo
      have start : 7 ≤ p*q := by
        have oddP := Nat.odd_iff.mp po;have oddQ := Nat.odd_iff.mp qo
        have p3 : 3 ≤ p := by have := pp.two_le;omega
        have q3 : 3 ≤ q := by have := qp.two_le;omega
        exact (by decide : 7 ≤ 3*3).trans (Nat.mul_le_mul p3 q3)
      obtain ⟨_,K,lk,dk,gaps⟩ := extend (p*q) (po.mul qo) start L (by
        intro u h
        obtain ⟨up,uo⟩ := pair u (by simp [h])
        exact ⟨uo,by have := up.two_le;have := Nat.odd_iff.mp uo;omega⟩)
      have idx : p*q*L.prod=m := by simpa [List.prod_cons,Nat.mul_assoc] using prod
      refine ⟨A::B::K,by simp [lk],?_,?_⟩
      · simpa [idx,List.prod_cons,Nat.mul_assoc] using (Nat.mul_dvd_mul_right part K.prod).trans dk
      · intro C h
        rcases List.mem_cons.mp h with rfl|h
        · exact first
        · rcases List.mem_cons.mp h with rfl|h
          · exact second
          · exact gaps C h

end OMA.ResidualGaussian

namespace OMA.ResidualGaussian
open Finset
theorem index_component_bound {m d k X : ℕ} {P : Finset ℕ}
    (mo : Odd m) (od : Odd d) (pr : ∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣d)
    (bal : (4^m+1)*X*(∏q∈P,(q+1))=2^k*d*(∏q∈P,q))
    (ab : (∏q∈P,(1+1/(q:ℚ))) ≤ 2) :
    m.primeFactorsList.length ≤ d.primeFactorsList.length+1 := by
  obtain ⟨L,len,dv,gap⟩ := all_index_layers mo
  obtain ⟨b,hb⟩ := dv
  rw [hb] at bal
  rw [←len]
  exact component_list_count L od pr gap (X:=b*X) (by simpa [mul_assoc] using bal) ab

/-- This uniform bound takes the original, unnormalized balance. -/
theorem fixed_odd_index_bound {m c U : ℕ} {S : Finset ℕ} (mo : Odd m) (hc : Odd c) (cu : c ≤ U)
    (pr : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (bal : (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*c*(∏q∈S,q)) :
    m.primeFactorsList.length ≤ c.primeFactorsList.length+1 := by
  apply index_component_bound mo hc pr bal
  have bound := abundance_of_eq (F:=(4^m+1)*U) (fun q h=>(pr q h).1) bal
  push_cast at bound
  rw [pow_succ,pow_mul,show (2:ℚ)^2=4 by norm_num] at bound
  have cpos : (0:ℚ) < c := by exact_mod_cast hc.pos
  have cu' : (c:ℚ) ≤ U := by exact_mod_cast cu
  have up : (0:ℚ) < U := cpos.trans_le cu'
  have scale : (0:ℚ) < (4^m+1)*U := by positivity
  apply le_of_not_gt
  intro large
  have grow := mul_lt_mul_of_pos_left large scale
  have pay := mul_le_mul_of_nonneg_left cu' (by positivity : (0:ℚ) ≤ 4^m*2)
  nlinarith only [bound,grow,pay,up]

end OMA.ResidualGaussian


/- Pure Gaussian components cannot occur in a sufficiently large normalized balance. -/
namespace OMA.ResidualGaussian
open Finset Erdos1052.AurifeuilleTower

theorem margins {m l : ℕ} (idx : m=2*l+1) (big : 30≤l) :
    (9999999*2^m≤10000000*(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs) ∧ 10000000*(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)≤10000001*2^m) ∧
    (9999999*2^m≤10000000*(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs) ∧ 10000000*(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)≤10000001*2^m) := by
  have size := Nat.pow_le_pow_right (by decide : 0<2) big
  have split : (2:ℕ)^m=2^(l+1)*2^l := by rw [←pow_add]; congr 1; omega
  have grow := Nat.mul_le_mul_left (2^(l+1)) size
  rw [←split] at grow
  norm_num at grow
  have pos := Nat.one_le_pow (l+1) 2 (by decide)
  rcases opposite_deviations idx with ⟨f,g⟩|⟨g,f⟩ <;> omega

theorem window {C X k b : ℕ} {S : Finset ℕ} (pr : ∀p∈S,p.Prime)
    (hc : 0<C) (hk : 0<k) (small : b≤2*k)
    (lower : 9999999*X≤10000000*C) (upper : 10000000*C≤10000001*X)
    (eq : k*C*(∏q∈S,(q+1))=b*X*(∏q∈S,q)) :
    |(∏q∈S,(1+1/(q:ℚ)))-(b:ℚ)/k|≤1/1000000 := by
  have c : (0:ℚ)<C := by exact_mod_cast hc
  have k0 : (0:ℚ)<k := by exact_mod_cast hk
  have Z : (0:ℚ)<(∏q∈S,q : ℕ) := by exact_mod_cast Finset.prod_pos (fun q h=>(pr q h).pos)
  have l : 9999999*(X:ℚ)≤10000000*C := by exact_mod_cast lower
  have u : 10000000*(C:ℚ)≤10000001*X := by exact_mod_cast upper
  have s : (b:ℚ)≤2*k := by exact_mod_cast small
  have h : (k:ℚ)*C*(∏q∈S,(q+1) : ℕ)=b*X*((∏q∈S,q : ℕ):ℚ) := by exact_mod_cast eq
  rw [OMA.LayerBudget.abundance pr]
  have ratio : ((∏q∈S,(q+1) : ℕ):ℚ)/(∏q∈S,q : ℕ)=((b:ℚ)*X)/(k*C) := by
    rw [div_eq_div_iff Z.ne' (mul_pos k0 c).ne']; linear_combination h
  rw [ratio,abs_le]
  have ll := mul_nonneg (show 0≤(b:ℚ) by positivity) (sub_nonneg.mpr l)
  have uu := mul_nonneg (show 0≤(b:ℚ) by positivity) (sub_nonneg.mpr u)
  have ss := mul_nonneg (sub_nonneg.mpr s) c.le
  constructor <;> field_simp <;> nlinarith only [ll,uu,ss,c,k0,mul_pos k0 c]


/-- The exact output of a pure component lies between its initial seed and
that seed multiplied by the abundance bound of the full ordinary support. -/
theorem output_bounds {C Y M N : ℕ} (_np : 0<N) {P T : Finset ℕ} (sub : T⊆P)
    (pr : ∀q∈P,q.Prime) (bound : (∏q∈P,(1+1/(q:ℚ)))*N≤M)
    (eq : C*(∏q∈T,(q+1))=Y*(∏q∈T,q)) : C≤Y ∧ N*Y≤M*C := by
  have tp : 0<∏q∈T,q := prod_pos (fun q h=>(pr q (sub h)).pos)
  have tpr (q : ℕ) (h : q∈T) := pr q (sub h)
  have lo : ∏q∈T,q≤∏q∈T,(q+1) := prod_le_prod' (fun _ _=>by omega)
  refine ⟨Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left C lo).trans_eq eq) tp,?_⟩
  have mono : (∏q∈T,(1+1/(q:ℚ)))≤∏q∈P,(1+1/(q:ℚ))  := by
    apply Finset.prod_le_prod_of_subset_of_one_le sub
    · intro q _; positivity
    · intro q _ _; exact le_add_of_nonneg_right (by positivity)
  have upper := (mul_le_mul_of_nonneg_right mono (Nat.cast_nonneg N)).trans bound
  rw [OMA.LayerBudget.abundance tpr,div_mul_eq_mul_div,div_le_iff₀ (by exact_mod_cast tp)] at upper
  have ni : (∏q∈T,(q+1))*N≤M*(∏q∈T,q) := by exact_mod_cast upper
  apply Nat.le_of_mul_le_mul_right _ tp
  calc N*Y*(∏q∈T,q) = C*((∏q∈T,(q+1))*N) := by linear_combination N*eq.symm
       _ ≤ _ := by simpa only [mul_comm,mul_assoc,mul_left_comm] using Nat.mul_le_mul_left C ni

theorem left_impossible {m l X d t : ℕ} (idx : m=2*l+1) (large : 30≤l)
    (span : 20*d≤2^l) (gap : 5*d<X) {Q : Finset ℕ} (pr : ∀q∈Q,q.Prime)
    (eq : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈Q,(q+1))=2^t*(∏q∈Q,q))
    (lo : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)≤2^t)
    (hi : X*2^t≤10*d*(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)) : False := by
  let F:=(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)
  change F≤2^t at lo
  change X*2^t≤10*d*F at hi
  have close := (margins idx large).1.1
  change 9999999*2^m≤10000000*F at close
  have top : F≤2^m+2^(l+1)+1 := by
    rcases opposite_deviations idx with ⟨h,_⟩|⟨_,h⟩ <;> dsimp only [F] <;> omega
  have et : t=m := by
    apply le_antisymm
    · by_contra! gt
      have pow:=Nat.pow_le_pow_right (by decide : 0<2) (show m+1≤t by omega)
      rw [pow_succ] at pow
      have low:=Nat.mul_le_mul_left X pow
      have up:=Nat.mul_le_mul_left (10*d) top
      have delta:=Nat.mul_le_mul_right (2^m) (show 10*d+2≤2*X by omega)
      have diff:=Nat.mul_le_mul_right (2^(l+1)) span
      rw [show 2^l*2^(l+1)=2^m by rw [←pow_add]; congr 1; omega] at diff
      have one:=Nat.mul_le_mul_left (10*d) (Nat.one_le_pow (l+1) 2 (by decide))
      have mp:=Nat.two_pow_pos m
      nlinarith only [up,hi,low,delta,diff,one,mp]
    · by_contra! lt
      have h:=Nat.pow_le_pow_right (by decide : 0<2) (show t+1≤ m by omega)
      rw [pow_succ] at h
      have z:=Nat.two_pow_pos t
      omega
  subst t
  exact OMA.GeneralComponent.F_pure_impossible idx (by omega) pr eq

theorem right_impossible {m l t : ℕ} (idx : m=2*l+1) (large : 30≤l)
    {Q : Finset ℕ} (ord : ∀q∈Q,q.Prime ∧ q≠2)
    (eq : ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*(∏q∈Q,(q+1))=2^t*(∏q∈Q,q))
    (lo : ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)≤2^t)
    (hi : 2^t≤2*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)) : False := by
  let G:=(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)
  have om : Odd m:=⟨l,idx⟩
  have five:=other_factor_dvd (n:=1) (k:=m) om
  change 5∣(((⟨1,1⟩ : GaussianInt)^(1*m)+1).norm.natAbs) at five
  rw [one_mul] at five
  have gw : 5*(G/5)=G := Nat.mul_div_cancel' five
  change G/5≤2^t at lo
  change 2^t≤2*(G/5) at hi
  obtain ⟨low,up⟩:=(margins idx large).2
  change 9999999*2^m≤10000000*G at low
  change 10000000*G≤10000001*2^m at up
  have mtpos:=Nat.two_pow_pos m
  have ttpos:=Nat.two_pow_pos t
  have pm : m=t+2 := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · have h:=Nat.pow_le_pow_right (by decide : 0<2) (show m≤t+1 by omega)
      rw [pow_succ] at h
      omega
    · have h:=Nat.pow_le_pow_right (by decide : 0<2) (show t+3≤ m by omega)
      rw [pow_add] at h
      omega
  have gs : 0<G := by have := Nat.two_pow_pos m; omega
  have step : (2:ℕ)^m=4*2^t := by rw [pm,pow_add]; ring
  have norm : 4*G*(∏q∈Q,(q+1))=5*2^m*(∏q∈Q,q) := by
    change (G/5)*(∏q∈Q,(q+1))=_ at eq
    rw [←gw,step]; linear_combination 20*eq
  have gap:=window (k:=4) (b:=5) (fun q h=>(ord q h).1) gs (by decide) (by decide) low up norm
  have small : |(∏q∈Q,(1+1/(q:ℚ)))-5/4|≤1/10000 := gap.trans (by norm_num)
  exact pure_quarter ord eq small

end OMA.ResidualGaussian


/- Quantize the Gaussian component's binary output using its fixed odd divisor. -/
namespace OMA.ResidualGaussian
open Finset Erdos1052.AurifeuilleTower

theorem allocation_index {m l H i e d X : ℕ} (idx : m=2*l+1) (_big : 30≤l)
    (dp : 0<d) (ed : e∣d) (span : 32*d^2≤2^l) (gap : 5*d<X)
    (low : 2^m+1≤H+2^(l+1)) (high : H≤2^m+2^(l+1)+1)
    (lo : H≤2^i*e) (hi : X*(2^i*e)≤10*d*H) :
    m=i+Nat.log 2 e ∧ X*e≤10*d*2^(Nat.log 2 e) := by
  have ep:=Nat.pos_of_dvd_of_pos ed dp
  have ec:=Nat.le_of_dvd dp ed
  let k:=Nat.log 2 e
  have ph : 2^k≤e := Nat.pow_log_le_self _ ep.ne'
  have up : e<2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  have size : 2^(k+1)≤2^l := by
    rw [pow_succ]; nlinarith only [span,ph,ec,dp,Nat.le_mul_self d]
  have kl : k+1≤l := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp size
  have lower := OMA.GeneralComponent.no_lower idx kl low lo up
  have eq : m=i+k := by
    apply le_antisymm (by omega)
    by_contra! gt
    have rise:=Nat.pow_le_pow_right (by decide : 0<2) (show m+1≤ i+k by omega)
    rw [pow_succ,pow_add] at rise
    have shifted:=Nat.mul_le_mul_left (2^i) ph
    have bot:=Nat.mul_le_mul_left X (rise.trans shifted)
    have top:=Nat.mul_le_mul_left (10*d) high
    have delta:=Nat.mul_le_mul_right (2^m) (show 10*d+2≤2*X by omega)
    have coarse : 20*d≤2^l := by nlinarith only [span,Nat.le_mul_self d]
    have diff:=Nat.mul_le_mul_right (2^(l+1)) coarse
    rw [show (2:ℕ)^l*2^(l+1)=2^m by rw [←pow_add]; congr 1; omega] at diff
    have unit:=Nat.mul_le_mul_left (10*d) (Nat.one_le_pow (l+1) 2 (by decide))
    have mp:=Nat.two_pow_pos m
    nlinarith only [top,hi,bot,delta,diff,unit,mp]
  refine ⟨eq,?_⟩
  have split : (2:ℕ)^l*2^(l+1)=2^m := by rw [←pow_add]; congr 1; omega
  have pows : (2:ℕ)^i*2^k=2^m := by rw [←pow_add,←eq]
  have width : 10*d*(2^(l+1)+1)<2^i := by
    by_contra! neg
    have scale := Nat.mul_le_mul_right (2^k) neg
    have expc := Nat.mul_le_mul_left (10*d*(2^(l+1)+1)) (ph.trans ec)
    have strong := Nat.mul_le_mul_right (2^(l+1)) span
    rw [split] at strong
    have ge:=Nat.mul_le_mul_left (d^2) (Nat.one_le_pow (l+1) 2 (by decide))
    have pos := Nat.mul_pos (Nat.pow_pos dp (n:=2)) (Nat.two_pow_pos (l+1))
    nlinarith only [scale,expc,strong,pows,ge,pos]
  change X*e≤10*d*2^k
  by_contra! small
  have discr:=Nat.mul_le_mul_left (2^i) (show 10*d*2^k+1≤X*e by omega)
  have top:=Nat.mul_le_mul_left (10*d) high
  rw [←pows] at top
  nlinarith only [discr,hi,top,width]

end OMA.ResidualGaussian


/- Unless the binary exponent is already bounded, the normalized fixed charge splits into two proper factors. -/
namespace OMA.ResidualGaussian
open Finset Erdos1052.AurifeuilleTower

theorem abundance_bound {b X d : ℕ} (dp : 0<d) {Q : Finset ℕ} (pr : ∀q∈Q,q.Prime)
    (flat : (b+1)*X*(∏q∈Q,(q+1))=b*(10*d)*(∏q∈Q,q)) :
    (∏q∈Q,(1+1/(q:ℚ)))*X<10*d ∧ X<10*d := by
  have pz : (0:ℚ)<(∏q∈Q,q : ℕ) := by exact_mod_cast prod_pos (fun q h=>(pr q h).pos)
  have h : ((b:ℚ)+1)*X*(∏q∈Q,(q+1):ℕ)=b*(10*d)*(∏q∈Q,q:ℕ) := by exact_mod_cast flat
  have lower : 1≤(∏q∈Q,(1+1/(q:ℚ))) := one_le_prod (fun q _=>le_add_of_nonneg_right (by positivity))
  have a : (∏q∈Q,(1+1/(q:ℚ)))*X<10*d := by
    rw [OMA.LayerBudget.abundance pr,div_mul_eq_mul_div,div_lt_iff₀ pz]
    have dp' : (0:ℚ)<d := by exact_mod_cast dp
    by_contra! neg
    have mul:=mul_le_mul_of_nonneg_left neg (show (0:ℚ)≤b+1 by positivity)
    nlinarith only [h,mul,mul_pos dp' pz]
  refine ⟨a,?_⟩
  have := (mul_le_mul_of_nonneg_right lower (Nat.cast_nonneg X)).trans_lt a
  exact_mod_cast (show (X:ℚ)<10*d by simpa using this)

theorem proper {m l s d : ℕ} (idx : m=2*l+1) (lg : 30≤l) (od : Odd d) (span : 32*d^2≤2^l)
    (sk : s≤2*m+1) (gap : 5*d<2^s) {P : Finset ℕ} (ord : ∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣d)
    (flat : ((4^m+1)/5)*2^s*(∏q∈P,(q+1))=2^(2*m+1)*d*(∏q∈P,q)) :
    ∃ T ⊆ P, ∃ e i : ℕ, e∣d ∧ 1<e ∧ e<d ∧ m=i+Nat.log 2 e ∧ 2^s*e≤10*d*2^(Nat.log 2 e) ∧
      (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈T,(q+1))=2^i*e*(∏q∈T,q) ∧
      ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*(∏q∈P\T,(q+1))=2^(2*m+1-s-i)*(d/e)*(∏q∈P\T,q) := by
  classical
  let F:=(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)
  let G:=(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)
  have om : Odd m:=⟨l,idx⟩
  have gs:=other_factor_dvd (n:=1) (k:=m) om
  change 5∣(((⟨1,1⟩ : GaussianInt)^(1*m)+1).norm.natAbs) at gs
  rw [one_mul] at gs
  have five : 5∣4^m+1 := by simpa using om.nat_add_dvd_pow_add_pow 4 1
  have fact : F*(G/5)=(4^m+1)/5 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<5)
    rw [show 5*(F*(G/5))=F*(5*(G/5)) by ring,Nat.mul_div_cancel' gs,Nat.mul_div_cancel' five]
    exact factor_pair om
  have pm : (2:ℕ)^(2*m+1)=2*4^m := by rw [pow_succ,pow_mul]; ring
  have bal : F*(G/5)*(∏q∈P,(q+1))=2^(2*m+1-s)*d*(∏q∈P,q) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<(2:ℕ)^s by positivity)
    calc _ = ((4^m+1)/5)*2^s*(∏q∈P,(q+1)) := by rw [fact]; ring
         _ = 2^(2*m+1)*d*(∏q∈P,q) := flat
         _ = (2^s*2^(2*m+1-s))*d*(∏q∈P,q) := by rw [←pow_add,show s+(2*m+1-s)=2*m+1 by omega]
         _ = _ := by ring
  have num : (4^m+1)*2^s*(∏q∈P,(q+1))=4^m*(10*d)*(∏q∈P,q) := by
    calc _ = 5*(((4^m+1)/5)*2^s*(∏q∈P,(q+1))) := by
              conv_lhs => rw [←Nat.mul_div_cancel' five]
              ring
         _ = _ := by rw [flat,pm]; ring
  have pr q (h : q∈P) := (ord q h).1
  obtain ⟨cap,_⟩:=abundance_bound od.pos pr num
  obtain ⟨T,sub,i,_,e,ed,eq,comp⟩:=split od ord bal
  have heft := output_bounds (N:=2^s) (M:=10*d) (by positivity) sub pr (by exact_mod_cast cap.le) eq
  have low : 2^m+1≤F+2^(l+1) := by rcases opposite_deviations idx with ⟨f,_⟩|⟨_,f⟩ <;> dsimp only [F] <;> omega
  have high : F≤2^m+2^(l+1)+1 := by rcases opposite_deviations idx with ⟨f,_⟩|⟨_,f⟩ <;> dsimp only [F] <;> omega
  obtain ⟨index,disc⟩:=allocation_index idx lg od.pos ed span gap low high heft.1 heft.2
  have ep:=Nat.pos_of_dvd_of_pos ed od.pos
  have et : e≠1 := by
    rintro rfl
    rw [show Nat.log 2 1=0 by decide,Nat.add_zero] at index
    rw [←index,mul_one] at eq
    exact OMA.GeneralComponent.F_pure_impossible idx (by omega) (fun q h=>pr q (sub h)) eq
  have lt : e<d := by
    apply lt_of_le_of_ne (Nat.le_of_dvd od.pos ed)
    intro same
    subst e
    rw [Nat.div_self ep,mul_one] at comp
    have ub : (∏q∈P,(1+1/(q:ℚ)))*1≤(2:ℕ) := by
      have g : (10*d:ℕ)<2*2^s := by omega
      have gg : (10:ℚ)*d<2*((2^s:ℕ):ℚ) := by exact_mod_cast g
      have z : (0:ℚ)<((2^s:ℕ):ℚ) := by positivity
      rw [mul_one]
      exact (lt_of_mul_lt_mul_right (cap.trans gg) z.le).le
    obtain ⟨lo,hi⟩:=output_bounds (M:=2) (N:=1) (by decide) (T:=P\T) sdiff_subset pr (by simpa using ub) comp
    exact right_impossible idx lg (fun q h=>⟨pr q (sdiff_subset h),(ord q (sdiff_subset h)).2.1⟩) comp lo (by simpa using hi)
  exact ⟨T,sub,e,i,ed,by omega,lt,index,disc,eq,comp⟩

end OMA.ResidualGaussian


/- Pick the normalized charge and the binary cutoff before any support or index. -/
namespace OMA.ResidualGaussian
open Finset

theorem fixed_model_three {c U : ℕ} (oc : Odd c) (cu : c≤U) :
    ∃T : Finset ℕ, (∀q∈T,q.Prime ∧ q≠2 ∧ ¬q∣c ∧ (q∣5*U ∨ ∃r∈T,q<r ∧ q∣r+1)) ∧
    (let N:=U*(∏q∈T,(q+1)); let D:=c*(∏q∈T,q); let s:=(N/N.gcd D).factorization 2
     let d:=(D/N.gcd D)/5
     ∀ m l (P : Finset ℕ), m=2*l+1 → (30≤l ∧ 32*d^2≤2^l) →
       (∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣c) →
       (4^m+1)*U*(∏q∈P,(q+1))=2^(2*m+1)*c*(∏q∈P,q) →
       Odd d ∧ d∣c ∧ 5*d<2^s ∧ 2^s<10*d ∧ m.primeFactorsList.length≤(5*d).primeFactorsList.length+1 ∧
       ∃ L R : Finset ℕ, ∃ e i : ℕ, Disjoint L R ∧ (∀q∈L∪R,(q=3 → 5∣c ∧ ¬3∣c ∧ ¬3∣U) ∧ q∈P\T ∧ q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) ∧
         e∣d ∧ 1<e ∧ e<d ∧ m=i+Nat.log 2 e ∧ 2^s*e≤10*d*2^(Nat.log 2 e) ∧
         (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) ∧
         ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*(∏q∈R,(q+1))=2^(2*m+1-s-i)*(d/e)*(∏q∈R,q)) := by
  classical
  obtain ⟨T,cert,closed,_,data⟩:=OMA.ResidualClosure.canonical_saturated oc cu
  refine ⟨T,cert,?_⟩
  intro N D s d m l P idx lg ord flat
  let X:=N/N.gcd D
  let h:=D/N.gcd D
  obtain ⟨_,oh,le,all⟩:=data
  change h≤X at le
  have om : Odd m:=⟨l,idx⟩
  have five : 5∣4^m+1 := by simpa using om.nat_add_dvd_pow_add_pow 4 1
  obtain ⟨dy,hd,dc,avoid,eq⟩:=all (4^m+1) (2*m+1) P five ord flat
  change X=2^s at dy
  change 5∣h at hd
  change d∣c at dc
  have dz : 5*d=h := Nat.mul_div_cancel' hd
  have od : Odd d := oh.of_dvd_nat (show d∣h from ⟨5,(Nat.div_mul_cancel hd).symm⟩)
  have gx : 5*d<2^s := by
    have not5 : ¬5∣(2:ℕ)^s := fun dv=>(by decide : ¬5∣2) (Nat.prime_five.dvd_of_dvd_pow dv)
    apply lt_of_le_of_ne (dz ▸ dy ▸ le)
    intro same
    exact not5 (same ▸ dvd_mul_right ..)
  let Q:=P\T
  have qs (q : ℕ) (hq : q∈Q) : q.Prime ∧ q≠2 ∧ ¬q∣d :=
    ⟨(ord q (sdiff_subset hq)).1,(ord q (sdiff_subset hq)).2.1,(avoid q hq).2⟩
  change ((4^m+1)/5)*X*(∏q∈Q,(q+1))=2^(2*m+1)*d*(∏q∈Q,q) at eq
  rw [dy] at eq
  have ux : 2^s<10*d := by
    have b : (4^m+1)*2^s*(∏q∈Q,(q+1))=4^m*(10*d)*(∏q∈Q,q) := by
      calc _ = 5*(((4^m+1)/5)*2^s*(∏q∈Q,(q+1))) := by
                conv_lhs => rw [←Nat.mul_div_cancel' five]
                ring
           _ = _ := by rw [eq,pow_succ,pow_mul]; ring
    exact (abundance_bound od.pos (fun q h=>(qs q h).1) b).2
  have cap : 10*d ≤ 32*d^2 := by have := od.pos; nlinarith only [Nat.mul_self_le_mul_self (show 1≤d by omega),Nat.le_mul_self d]
  have sl : s≤l := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (ux.le.trans (cap.trans lg.2))
  obtain ⟨L,sub,iE,i,ed,one,proper,ix,lt,left,right⟩:=OMA.ResidualGaussian.proper idx lg.1 od
    lg.2 (by omega : s≤2*m+1) gx qs eq
  have raw : (4^m+1)*2^s*(∏q∈Q,(q+1))=2^(2*m+1)*(5*d)*(∏q∈Q,q) := by
    calc _ = 5*(((4^m+1)/5)*2^s*(∏q∈Q,(q+1))) := by
              conv_lhs => rw [←Nat.mul_div_cancel' five]
              ring
         _ = _ := by rw [eq]; ring
  have charge:=fixed_odd_index_bound om ((by decide : Odd 5).mul od) gx.le
    (fun q (hq : q∈Q)=>⟨(qs q hq).1,(qs q hq).2.1,fun dv=>((qs q hq).1.dvd_mul.mp dv).elim
      (fun h=>(avoid q hq).1 ((Nat.prime_dvd_prime_iff_eq (qs q hq).1 Nat.prime_five).mp h)) (qs q hq).2.2⟩) raw
  refine ⟨od,dc,gx,ux,charge,L,Q\L,iE,i,(Finset.disjoint_left.mpr (fun q hl hr=>(mem_sdiff.mp hr).2 hl)),?_,ed,one,proper,ix,lt,left,right⟩
  intro q mem
  have mq : q∈Q := (mem_union.mp mem).elim (fun h=>sub h) (fun hh=>sdiff_subset hh)
  have th (ee : q=3) : 5∣c ∧ ¬3∣c ∧ ¬3∣U := by
    subst q
    have three : ¬3∣c := (ord 3 (sdiff_subset mq)).2.2
    have noT : 3∉T := (mem_sdiff.mp mq).2
    have avoid := fun (root : 3∣5*U ∨ ∃r∈T,3∣r+1) => noT (closed 3 Nat.prime_three (by decide) three root)
    refine ⟨?_,three,fun du=>avoid (Or.inl (dvd_mul_of_dvd_right du 5))⟩
    by_contra no5
    have present:=closed 5 Nat.prime_five (by decide) no5 (Or.inl (dvd_mul_right 5 U))
    exact avoid (Or.inr ⟨5,present,by decide⟩)
  exact ⟨th,mq,(qs q mq).1,(qs q mq).2.1,(avoid q mq).1,(qs q mq).2.2⟩

end OMA.ResidualGaussian

namespace OMA.ResidualGaussian
open Finset

theorem fixed_model {c U : ℕ} (oc : Odd c) (cu : c≤U) :
    ∃T : Finset ℕ, (∀q∈T,q.Prime ∧ q≠2 ∧ ¬q∣c ∧ (q∣5*U ∨ ∃r∈T,q<r ∧ q∣r+1)) ∧
    (let N:=U*(∏q∈T,(q+1)); let D:=c*(∏q∈T,q); let s:=(N/N.gcd D).factorization 2
     let d:=(D/N.gcd D)/5
     ∀ m l (P : Finset ℕ), m=2*l+1 → 30+s+32*d^2≤l →
       (∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣c) →
       (4^m+1)*U*(∏q∈P,(q+1))=2^(2*m+1)*c*(∏q∈P,q) →
       Odd d ∧ d∣c ∧ 5*d<2^s ∧ 2^s<10*d ∧ m.primeFactorsList.length≤(5*d).primeFactorsList.length+1 ∧
       ∃ L R : Finset ℕ, ∃ e i : ℕ, Disjoint L R ∧ (∀q∈L∪R,q∈P\T ∧ q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) ∧
         e∣d ∧ 1<e ∧ e<d ∧ m=i+Nat.log 2 e ∧ 2^s*e≤10*d*2^(Nat.log 2 e) ∧
         (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) ∧
         ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*(∏q∈R,(q+1))=2^(2*m+1-s-i)*(d/e)*(∏q∈R,q)) := by
  obtain ⟨T,cert,model⟩:=fixed_model_three oc cu
  refine ⟨T,cert,?_⟩
  intro N D s d m l P idx big ord flat
  have span : 32*d^2≤2^l := (show 32*d^2≤l by omega).trans (Nat.lt_two_pow_self (n:=l)).le
  obtain ⟨od,dc,gx,ux,idxcost,L,R,e,i,dis,pr,rest⟩:=model m l P idx ⟨by omega,span⟩ ord flat
  exact ⟨od,dc,gx,ux,idxcost,L,R,e,i,dis,(fun q h=>(pr q h).2),rest⟩
end OMA.ResidualGaussian




/- Stream checked prefix rows in preorder. Each row contains its cutoff
and its surviving children; the pending stack reconstructs the prefix. -/
namespace OMA.MultiPrimePrefix
open Finset

private theorem gcd_grow {P Q : Finset ℕ} (sub : P⊆Q) :
    (∏q∈P,(1+1/(q:ℚ)))≤(∏q∈Q,(1+1/(q:ℚ))) := by
  apply Finset.prod_le_prod_of_subset_of_one_le sub
  · intro q _; positivity
  · intro q _ _; exact le_add_of_nonneg_right (by positivity)

private theorem gcd_factor_divisors {ds : List ℕ} (pr : ∀p∈ds,p.Prime) {v : ℕ} (dv : v∣ds.prod) :
    v∈ds.foldr (fun p (S : Finset ℕ)=>S∪S.image (p*·)) {1} := by
  induction ds generalizing v with
  | nil => simpa using Nat.eq_one_of_dvd_one dv
  | cons p ps ih =>
    obtain ⟨a,b,ap,bp,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (show v∣p*ps.prod from dv)
    have bm := ih (fun r h=>pr r (List.mem_cons_of_mem _ h)) bp
    rcases (pr p (List.mem_cons_self ..)).eq_one_or_self_of_dvd a ap with rfl|rfl
    · simpa only [one_mul,List.foldr_cons] using mem_union_left _ bm
    · exact mem_union_right _ (mem_image.mpr ⟨_,bm,rfl⟩)

/-- A valid stream consumes every possible prefix. Finite composite
witnesses provide small kernel computations for large rejected candidates. -/
theorem gcd_blocks {d C t start : ℕ} {Q P₀ F Wits : Finset ℕ} {lo hi : ℚ}
    (dp : 0<d) (ord : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣d)
    (flat : C*(∏q∈Q,(q+1))=2^t*d*(∏q∈Q,q)) (off : ∀q∈Q,q∉F)
    (lower : lo≤∏q∈Q,(1+1/(q:ℚ))) (upper : (∏q∈Q,(1+1/(q:ℚ)))≤hi)
    (initial : Q.filter (fun r=>r ≤ start)=P₀) (chunks : List (List (ℕ×List ℕ))) :
    let ab (P : Finset ℕ) : ℚ := ∏r∈P,(1+1/(r:ℚ))
    let check (b : ℕ) (P : Finset ℕ) (row : ℕ×List ℕ) : Bool :=
      let B := row.1
      let n := 2*((Nat.log 2 B-1)/2)+1
      let A := P.filter (fun r=>∀s∈P,¬r∣s+1)
      let rem := d/d.gcd (∏r∈P,(r+1))
      let test (I : Finset ℕ) (δ j : ℕ) : Bool :=
        let q := 2^j*δ*(∏r∈I,r)-1
        let reject := decide (∃v∈Wits,1<q.gcd v ∧ q.gcd v<q)
        decide (b<q → q≤B → q∉F → ¬q∣d → q∉row.2 → reject=false →
          hi<ab P*(1+1/(q:ℚ)))
      let exps (I : Finset ℕ) (δ : ℕ) : Bool :=
        let base := δ*(∏r∈I,r)
        let lo := Nat.log 2 ((b+1)/base)
        let high := Nat.log 2 ((B+1)/base)
        if B+1<base then true else (List.range (high+1-lo)).all (fun k=>test I δ (lo+k))
      let ds := rem.primeFactorsList.foldr (fun p (S : Finset ℕ)=>S∪S.image (p*·)) {1}
      let factors (I : Finset ℕ) : Bool := decide (∀δ∈ds,exps I δ=true)
      decide (b≤B ∧ 3≤n ∧ 2^n≤B ∧
        ab P*((((B:ℚ)+1)/((B:ℚ)-1))^(rem.primeFactorsList.length+A.card)*(4*(2:ℚ)^n/(4*(2:ℚ)^n-3)))<lo) &&
        decide (∀I∈A.powerset,factors I=true)
    let step (stack : List (ℕ×Finset ℕ)) (row : ℕ×List ℕ) : Option (List (ℕ×Finset ℕ)) :=
      match stack with
      | [] => none
      | (b,P)::rest =>
        if hi<ab P then some rest else
        if check b P row then some (row.2.map (fun q=>(q,insert q P)) ++ rest) else none
    let raw (s : List (ℕ×Finset ℕ)) (row : ℕ×List ℕ) :=
      match s with
      | []=>[]
      | (_,P)::rest=>row.2.map (fun q=>(q,insert q P)) ++ rest
    let jump (s : List (ℕ×Finset ℕ)) (chunk : List (ℕ×List ℕ)) := chunk.foldl raw s
    let init := [(start,P₀)]
    chunks.foldl jump init=[] →
    (∀i : ℕ, i<chunks.length →
      (chunks[i]!).foldlM step ((chunks.take i).foldl jump init)=some ((chunks.take (i+1)).foldl jump init)) →
    False := by
  intro ab check step raw jump init ending tests
  let possible (z : ℕ×Finset ℕ) := Q.filter (fun r=>r≤z.1)=z.2
  have reach (rows : List (ℕ×List ℕ)) (finish : List (ℕ×Finset ℕ)) (todo : List (ℕ×Finset ℕ)) (todoProof : ∃z∈todo,possible z)
      (cert : rows.foldlM step todo=some finish) : ∃z∈finish,possible z := by
    induction rows generalizing todo with
    | nil =>
      change some todo=some finish at cert
      have eq := Option.some.inj cert
      exact eq ▸ todoProof
    | cons row rows ih =>
      cases todo with
      | nil => simp at todoProof
      | cons hd rest =>
        obtain ⟨b,P⟩ := hd
        by_cases high : hi<ab P
        · simp only [List.foldlM_cons,step,if_pos high] at cert
          apply ih rest ?_ cert
          obtain ⟨z,hz,hp⟩:=todoProof
          rcases List.mem_cons.mp hz with eq|hr
          · subst z
            change Q.filter (fun r=>r≤b)=P at hp
            have sub : P⊆Q := hp ▸ filter_subset ..
            exact (not_lt_of_ge ((gcd_grow sub).trans upper) high).elim
          · exact ⟨z,hr,hp⟩
        by_cases good : check b P row=true
        · simp only [List.foldlM_cons,step,if_neg high,if_pos good] at cert
          apply ih (row.2.map (fun q=>(q,insert q P)) ++ rest) ?_ cert
          obtain ⟨z,hz,hp⟩:=todoProof
          rcases List.mem_cons.mp hz with eq|hr
          · subst z
            change Q.filter (fun r=>r≤b)=P at hp
            let B := row.1
            let n := 2*((Nat.log 2 B-1)/2)+1
            let A := P.filter (fun r=>∀s∈P,¬r∣s+1)
            let rem := d/d.gcd (∏r∈P,(r+1))
            simp only [check,Bool.and_eq_true,decide_eq_true_eq] at good
            obtain ⟨⟨rise,n3,cut,small⟩,ck⟩ := good
            let F' := F∪(Icc (b+1) B).filter (fun q=>q∣d ∨ hi<ab P*(1+1/(q:ℚ)))
            have ps : P⊆Q := hp ▸ filter_subset ..
            have off' (q : ℕ) (hq : q∈Q) : q∉F' := by
              intro hz
              rcases mem_union.mp hz with hf|hs
              · exact off _ hq hf
              obtain ⟨interval,hd|gt⟩:=mem_filter.mp hs
              · exact (ord q hq).2.2 hd
              · have fresh : q∉P := by
                  intro hm
                  have a := (mem_Icc.mp interval).1
                  have k := (mem_filter.mp (hp.symm ▸ hm : q∈Q.filter (fun r=>r≤b))).2
                  omega
                have u := (gcd_grow (insert_subset hq ps)).trans upper
                rw [prod_insert fresh,mul_comm] at u
                exact (not_lt_of_ge u) gt
            obtain ⟨q,mem,pref⟩ := branch (A:=A) (F:=F') (R:=row.2.toFinset) (n:=n) (rem:=rem)
              dp ord flat off' lower hp rfl rfl rise ⟨_,rfl⟩ n3 cut le_rfl small (by
                intro I hiI δ hδ j hj q bq qB no nmem
                have outside : q∉F := fun h=>no (mem_union_left _ h)
                have rest : ¬(q∣d ∨ hi<ab P*(1+1/(q:ℚ))) := fun h=>
                  no (mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,qB⟩,h⟩))
                have dvd := Nat.mem_divisors.mp hδ
                have dd := gcd_factor_divisors (ds:=rem.primeFactorsList) (fun p hm=>Nat.prime_of_mem_primeFactorsList hm)
                  (v:=δ) (by rw [Nat.prod_primeFactorsList dvd.2]; exact dvd.1)
                have basele : δ*(∏r∈I,r)≤B+1 := by
                  have m := Nat.mul_le_mul_right (δ*(∏r∈I,r)) (Nat.one_le_two_pow (n:=j))
                  dsimp only [q] at qB
                  rw [mul_assoc] at qB
                  omega
                let base := δ*(∏r∈I,r)
                have pos : 0<base := by
                  by_contra! nz
                  have z : base=0 := by omega
                  change b<2^j*δ*(∏r∈I,r)-1 at bq
                  rw [mul_assoc,show δ*(∏r∈I,r)=0 from z,mul_zero] at bq
                  omega
                have top : 2^j*base≤row.1+1 := by
                  change 2^j*δ*(∏r∈I,r)-1≤row.1 at qB
                  rw [mul_assoc] at qB
                  change 2^j*(δ*(∏r∈I,r))≤row.1+1; omega
                have bot : b+1≤2^j*base := by
                  change b<2^j*δ*(∏r∈I,r)-1 at bq
                  rw [mul_assoc] at bq
                  change b+1≤2^j*(δ*(∏r∈I,r)); omega
                have st : Nat.log 2 ((b+1)/base)≤j := by
                  rw [←Nat.log_pow (b:=2) (by decide) j]
                  apply Nat.log_mono_right
                  exact (Nat.div_le_iff_le_mul pos).mpr (by omega)
                have en : j≤Nat.log 2 ((row.1+1)/base) := Nat.le_log_of_pow_le (by decide)
                  ((Nat.le_div_iff_mul_le pos).mpr top)
                have tested := ck I hiI δ dd
                change δ*(∏r∈I,r)≤row.1+1 at basele
                rw [if_neg (not_lt_of_ge basele)] at tested
                simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq,decide_eq_false_iff_not] at tested
                by_cases witness : ∃v∈Wits,1<q.gcd v ∧ q.gcd v<q
                · obtain ⟨v,_,v1,vq⟩:=witness
                  exact Nat.not_prime_of_dvd_of_lt (Nat.gcd_dvd_left q v) v1 vq
                · let lo := Nat.log 2 ((b+1)/base)
                  have add : Nat.log 2 ((b+1)/(δ*(∏r∈I,r)))+(j-lo)=j := by change lo+(j-lo)=j; omega
                  have ran : j-lo<Nat.log 2 ((row.1+1)/(δ*(∏r∈I,r)))+1-Nat.log 2 ((b+1)/(δ*(∏r∈I,r))) := by
                    change j-lo<Nat.log 2 ((row.1+1)/base)+1-lo; dsimp only [lo]; omega
                  have t := tested (j-lo) ran
                  rw [add] at t
                  exact (rest (Or.inr (t bq qB outside (fun h=>rest (Or.inl h)) (fun h=>nmem (List.mem_toFinset.mpr h)) witness))).elim)
            exact ⟨(q,insert q P),List.mem_append_left _ (List.mem_map.mpr ⟨q,List.mem_toFinset.mp mem,rfl⟩),pref⟩
          · exact ⟨z,List.mem_append_right _ hr,hp⟩
        · simp [List.foldlM_cons,step,high,good] at cert
  have finish (bs : List (List (ℕ×List ℕ))) (st : List (ℕ×Finset ℕ)) (has : ∃z∈st,possible z)
      (last : bs.foldl jump st=[]) (ok : ∀i : ℕ, i<bs.length →
        (bs[i]!).foldlM step ((bs.take i).foldl jump st)=some ((bs.take (i+1)).foldl jump st)) : False := by
    induction bs generalizing st with
    | nil => change st=[] at last; subst st; simp at has
    | cons chunk bs ih =>
      have first := ok 0 (by simp)
      change chunk.foldlM step st=some (jump st chunk) at first
      apply ih (jump st chunk) (reach chunk _ st has first) last
      intro i hi
      have next := ok (i+1) (by simp [hi])
      simpa only [List.getElem!_cons_succ,List.take_succ_cons,List.foldl_cons] using next
  exact finish chunks init ⟨_,List.mem_singleton_self _,initial⟩ ending tests
end OMA.MultiPrimePrefix

/- Remove the ancestors of all odd core primes. The unaffected forest is
pure and the cost of removing the ancestors is bounded separately at each
core prime, with its exact multiplicity in the flat equation. The path
potential is from futurum-dev's forest bound (PR 65946). -/
namespace OMA.CoreTailSplit
open Finset OMA.LayerBudget

private theorem used_bound {C c t r : ℕ} {P : Finset ℕ} (hc : 0<c)
    (pr : ∀q∈P,q.Prime ∧ ¬q∣c) (rp : r.Prime) (r2 : r≠2) (rc : r∣c)
    (flat : C*(∏q∈P,(q+1))=2^t*c*(∏q∈P,q)) :
    (∑q∈P,(q+1).factorization r)≤c.factorization r := by
  have qp : (∏q∈P,q)≠0 := prod_ne_zero_iff.mpr (fun q h=>(pr q h).1.ne_zero)
  have qsp : (∏q∈P,(q+1))≠0 := prod_ne_zero_iff.mpr (fun q _=>by omega)
  have cp : C≠0 := by
    intro he; rw [he,zero_mul] at flat
    exact (Nat.mul_ne_zero (Nat.mul_ne_zero (by positivity) hc.ne') qp) flat.symm
  have right : ¬r∣(∏q∈P,q) := by
    intro d
    obtain ⟨q,qs,dv⟩ := (rp.prime.dvd_finsetProd_iff _).mp d
    exact (pr q qs).2 (((Nat.prime_dvd_prime_iff_eq rp (pr q qs).1).mp dv) ▸ rc)
  have n2 : ¬r∣2^t := fun d=>r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow d))
  have v := congrArg (fun n : ℕ=>n.factorization r) flat
  simp only [Nat.factorization_mul cp qsp,Nat.factorization_mul (by positivity : 2^t*c≠0) qp,
    Nat.factorization_mul (by positivity : 2^t≠0) hc.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd right,Nat.factorization_eq_zero_of_not_dvd n2,zero_add,add_zero,
    Nat.factorization_prod (fun q (_ : q∈P)=>show q+1≠0 by omega),Finsupp.finsetSum_apply] at v
  omega

private theorem terminal_bound {c : ℕ} {P L : Finset ℕ} {g : ℕ→ℕ}
    (sub : L⊆P) (pr : ∀q∈P,q.Prime ∧ q≠2)
    (endpt : ∀q∈L,g q∈c.primeFactors ∧ g q≠2 ∧ g q∣q+1)
    (budget : ∀r∈c.primeFactors,r≠2 → (∑q∈P,(q+1).factorization r)≤c.factorization r) :
    (∏q∈L,(((q:ℚ)+1)/(q-1:ℚ)))≤∏r∈c.primeFactors,((r:ℚ)/(r-1:ℚ))^(c.factorization r) := by
  classical
  let R (r : ℕ) : ℚ := (r:ℚ)/(r-1:ℚ)
  have r1 (r : ℕ) (hr : r∈c.primeFactors) : 1≤R r := by
    have gt : (1:ℚ)<r := by exact_mod_cast (Nat.prime_of_mem_primeFactors hr).one_lt
    exact (le_div_iff₀ (by linarith : (0:ℚ)<r-1)).mpr (by linarith)
  have each (q : ℕ) (hq : q∈L) : ((q:ℚ)+1)/(q-1:ℚ)≤R (g q) := by
    obtain ⟨core,n2,dv⟩ := endpt q hq
    have prime := Nat.prime_of_mem_primeFactors core
    have ge : (2:ℚ)*(g q)≤q+1 := by exact_mod_cast two_mul_le prime n2 (pr q (sub hq)).1 (pr q (sub hq)).2 dv
    have p1 : (1:ℚ)<g q := by exact_mod_cast prime.one_lt
    have q1 : (1:ℚ)<q := by exact_mod_cast (pr q (sub hq)).1.one_lt
    dsimp [R]; rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  have count (r : ℕ) (hr : r∈c.primeFactors) : (L.filter (g · = r)).card≤c.factorization r := by
    let D := L.filter (g · = r)
    by_cases n2 : r=2
    · have empty : D=∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
        intro q h; obtain ⟨hL,eq⟩ := mem_filter.mp h; exact (endpt q hL).2.1 (eq.trans n2))
      change D.card≤_; simp [empty]
    calc
      D.card = ∑_q∈D,1 := by simp
      _ ≤ ∑q∈D,(q+1).factorization r := sum_le_sum (fun q h=>by
        obtain ⟨ql,eq⟩ := mem_filter.mp h
        exact (Nat.prime_of_mem_primeFactors hr).factorization_pos_of_dvd (by omega) (eq ▸ (endpt q ql).2.2))
      _ ≤ ∑q∈P,(q+1).factorization r := sum_le_sum_of_subset_of_nonneg
        (show D⊆P from (filter_subset ..).trans sub) (by intros; omega)
      _ ≤ _ := budget r hr n2
  calc
    _ ≤ ∏q∈L,R (g q) := prod_le_prod (fun q h=>by
      have q1 : (1:ℚ)<q := by exact_mod_cast (pr q (sub h)).1.one_lt
      exact div_nonneg (by positivity) (by linarith)) each
    _ = ∏r∈c.primeFactors,∏_q∈L.filter (g · = r),R r :=
      (prod_fiberwise_of_maps_to' (fun q h=>(endpt q h).1) R).symm
    _ ≤ _ := prod_le_prod (fun r hr=>prod_nonneg (by intros; exact zero_le_one.trans (r1 r hr)))
      (fun r hr=>by rw [prod_const]; exact pow_le_pow_right₀ (r1 r hr) (count r hr))

/-- Deleting exactly the ordinary primes reached above a core prime leaves
a closed forest with simple, uniquely supplied odd children. -/
theorem split {C c t : ℕ} {P : Finset ℕ} (hc : 0<c)
    (pr : ∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (flat : C*(∏q∈P,(q+1))=2^t*c*(∏q∈P,q)) :
    ∃Q⊆P, (∀p∈Q,∀r,r.Prime → r≠2 → r∣p+1 → r∈Q) ∧
      (∀r∈Q,∀p∈Q,∀s∈Q,r∣p+1 → r∣s+1 → p=s) ∧
      (∀p∈Q,∀r,r.Prime → r≠2 → ¬r*r∣p+1) ∧
      (∏q∈P,(1+1/(q:ℚ))) ≤ (∏q∈Q,(1+1/(q:ℚ)))*
        ∏r∈c.primeFactors,((r:ℚ)/(r-1:ℚ))^(c.factorization r) := by
  classical
  have pair q (h : q∈P) := And.intro (pr q h).1 (pr q h).2.1
  have eq : C*1*(∏q∈P,(q+1))=2^t*c*(∏q∈P,q) := by simpa using flat
  have ker (r : ℕ) (rr : r.Prime) (dv : r∣c) : r∈c.primeFactors := Nat.mem_primeFactors.mpr ⟨rr,dv,hc.ne'⟩
  obtain ⟨cl,_,un,_,_,sq,_,_⟩ := Generic.facts pair ker eq
  let E (r p : ℕ) := r.Prime ∧ r≠2 ∧ r∣p+1 ∧ p∈P
  let Bad (p : ℕ) := ∃r∈c.primeFactors,r≠2 ∧ Relation.ReflTransGen E r p
  let Q := P.filter (fun q=>¬Bad q)
  let X := P\Q
  have sub : Q⊆P := filter_subset ..
  have xs : X⊆P := sdiff_subset
  have off (p : ℕ) (h : p∈P) : p∉c.primeFactors := fun hm=>(pr p h).2.2 (Nat.dvd_of_mem_primeFactors hm)
  have closed (p : ℕ) (hp : p∈Q) (r : ℕ) (rp : r.Prime) (r2 : r≠2) (d : r∣p+1) : r∈Q := by
    have edge : E r p := ⟨rp,r2,d,sub hp⟩
    have good : ¬Bad r := fun ⟨u,um,u2,pat⟩=>(mem_filter.mp hp).2 ⟨u,um,u2,pat.tail edge⟩
    have outside : r∉c.primeFactors := fun rm=>good ⟨r,rm,r2,Relation.ReflTransGen.refl⟩
    exact mem_filter.mpr ⟨cl r rp r2 outside p (sub hp) d,good⟩
  refine ⟨Q,sub,closed,(fun r hr p hp s hs=>un r (pr r (sub hr)).1 (pr r (sub hr)).2.1
    (off r (sub hr)) p (sub hp) s (sub hs)),?_,?_⟩
  · intro p hp r rp r2 dv
    have rm := closed p hp r rp r2 ((dvd_mul_right r r).trans dv)
    exact sq r rp r2 (off r (sub rm)) p (sub hp) dv
  have child (q : ℕ) (hq : q∈X) : ∃u,u.Prime ∧ u≠2 ∧ u∣q+1 ∧ (u∈c.primeFactors ∨ u∈X) := by
    have bad : Bad q := by by_contra no; exact (mem_sdiff.mp hq).2 (mem_filter.mpr ⟨xs hq,no⟩)
    obtain ⟨r,rc,n2,path⟩ := bad
    rcases path.cases_tail with eq|⟨u,ru,edge⟩
    · exact (off q (xs hq) (eq.symm ▸ rc)).elim
    refine ⟨u,edge.1,edge.2.1,edge.2.2.1,?_⟩
    by_cases uc : u∈c.primeFactors
    · exact Or.inl uc
    refine Or.inr (mem_sdiff.mpr ⟨cl u edge.1 edge.2.1 uc q (xs hq) edge.2.2.1,?_⟩)
    exact fun h=>(mem_filter.mp h).2 ⟨r,rc,n2,ru⟩
  let g (q : ℕ) := if h : q∈X then (child q h).choose else 1
  have dg (q : ℕ) (h : q∈X) : (g q).Prime ∧ g q≠2 ∧ g q∣q+1 ∧ (g q∈c.primeFactors ∨ g q∈X) := by
    simpa only [g,dif_pos h] using (child q h).choose_spec
  let L := X.filter (fun q=>g q∉X)
  let β (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
  have lx : L⊆X := filter_subset ..
  have path : (∏q∈X,(1+1/(q:ℚ)))≤∏q∈L,β q := path_bound g β X.card X rfl
    (fun q h=>(pr q (xs h)).1.pos)
    (fun q h hch=>by
      have two := two_mul_le (dg q h).1 (dg q h).2.1 (pr q (xs h)).1 (pr q (xs h)).2.1 (dg q h).2.2.1
      have := (dg q h).1.two_le; omega)
    (fun q h s hs hch eq=>un _ (dg q h).1 (dg q h).2.1 (off _ (xs hch))
      q (xs h) s (xs hs) (dg q h).2.2.1 (eq ▸ (dg s hs).2.2.1))
    (fun q h=>one_add_le_B (pr q (xs h)).1.two_le)
    (fun q h _=>B_step (dg q h).1.two_le
      (two_mul_le (dg q h).1 (dg q h).2.1 (pr q (xs h)).1 (pr q (xs h)).2.1 (dg q h).2.2.1))
  have bound := terminal_bound (g:=g) (c:=c) (lx.trans xs) pair (fun q h=>by
    have spec := dg q (lx h)
    exact ⟨spec.2.2.2.resolve_right (mem_filter.mp h).2,spec.2.1,spec.2.2.1⟩)
    (fun r h n2=>used_bound hc (fun q h=>⟨(pr q h).1,(pr q h).2.2⟩)
      (Nat.prime_of_mem_primeFactors h) n2 (Nat.dvd_of_mem_primeFactors h) flat)
  rw [←prod_sdiff sub (f:=fun q : ℕ=>1+1/(q:ℚ)),mul_comm (∏_∈P\Q,_)]
  exact mul_le_mul_of_nonneg_left (path.trans bound) (prod_nonneg (fun _ _=>by positivity))

end OMA.CoreTailSplit

/- Removing all paths to a single exceptional prime leaves an exact pure balance. -/
namespace OMA.ResidualGaussian
open Finset

theorem closed_pure {p C t : ℕ} {P Q : Finset ℕ} (pp : p.Prime) (p2 : p≠2)
    (ordinary : ∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣p) (sub : Q⊆P)
    (closed : ∀q∈Q,∀r,r.Prime → r≠2 → r∣q+1 → r∈Q)
    (flat : C*(∏q∈P,(q+1))=2^t*p*(∏q∈P,q)) :
    ∃K, K*(∏q∈Q,(q+1))=2^t*(∏q∈Q,q) := by
  let W:=∏q∈Q,(q+1)
  have avoid {r : ℕ} (rp : r.Prime) (r2 : r≠2) (outside : r∉Q) : ¬r∣W := by
    intro dvd
    obtain ⟨q,m,h⟩:=(rp.prime.dvd_finsetProd_iff _).mp dvd
    exact outside (closed q m r rp r2 h)
  have np : p∉Q := fun h=>(ordinary p (sub h)).2.2 dvd_rfl
  have cop : W.Coprime (p*(∏q∈P\Q,q)) := by
    apply Nat.Coprime.mul_right ((pp.coprime_iff_not_dvd.mpr (avoid pp p2 np)).symm)
    refine Nat.Coprime.prod_right (fun r h=>?_)
    obtain ⟨mem,no⟩:=mem_sdiff.mp h
    obtain ⟨rp,r2,_⟩:=ordinary r mem
    exact (rp.coprime_iff_not_dvd.mpr (avoid rp r2 no)).symm
  have dvd : W∣(2^t*(∏q∈Q,q))*(p*(∏q∈P\Q,q)) := by
    have eq:(2^t*(∏q∈Q,q))*(p*(∏q∈P\Q,q))=2^t*p*(∏q∈P,q) := by
      rw [←prod_sdiff sub (f:=fun q : ℕ=>q)]
      ring
    rw [eq,←flat]
    exact dvd_mul_of_dvd_right (prod_dvd_prod_of_subset Q P (fun q:ℕ=>q+1) sub) _
  obtain ⟨K,hK⟩:=cop.dvd_of_dvd_mul_right dvd
  exact ⟨K,by simpa only [W,mul_comm] using hK.symm⟩

theorem prime_tail {p C t : ℕ} {P : Finset ℕ} (pp : p.Prime) (p2 : p≠2)
    (ordinary : ∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣p)
    (flat : C*(∏q∈P,(q+1))=2^t*p*(∏q∈P,q)) :
    ∃Q⊆P, (∃K,K*(∏q∈Q,(q+1))=2^t*(∏q∈Q,q)) ∧
      (∏q∈P,(1+1/(q:ℚ)))≤(∏q∈Q,(1+1/(q:ℚ)))*((p:ℚ)/(p-1:ℚ)) := by
  obtain ⟨Q,sub,cl,_,_,lim⟩:=OMA.CoreTailSplit.split pp.pos ordinary flat
  refine ⟨Q,sub,closed_pure pp p2 ordinary sub cl flat,?_⟩
  simpa [pp.primeFactors,pp.factorization_self] using lim

end OMA.ResidualGaussian

/- Two explicit windows for the abundances of complementary Gaussian subforests. -/
namespace OMA.ResidualGaussian
open Finset Erdos1052.AurifeuilleTower

theorem margins12 {m l : ℕ} (idx : m=2*l+1) (big : 50≤l) :
    (9999999999999*2^m≤10000000000000*(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs) ∧ 10000000000000*(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)≤10000000000001*2^m) ∧
    (9999999999999*2^m≤10000000000000*(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs) ∧ 10000000000000*(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)≤10000000000001*2^m) := by
  have size := Nat.pow_le_pow_right (by decide : 0<2) big
  have split : (2:ℕ)^m=2^(l+1)*2^l := by rw [←pow_add]; congr 1; omega
  have grow := Nat.mul_le_mul_left (2^(l+1)) size
  rw [←split] at grow
  norm_num at grow
  have pos := Nat.one_le_pow (l+1) 2 (by decide)
  rcases opposite_deviations idx with ⟨f,g⟩|⟨g,f⟩ <;> omega

theorem window12 {C X k b : ℕ} {S : Finset ℕ} (pr : ∀p∈S,p.Prime)
    (hc : 0<C) (hk : 0<k) (small : b≤2*k)
    (lower : 9999999999999*X≤10000000000000*C) (upper : 10000000000000*C≤10000000000001*X)
    (eq : k*C*(∏q∈S,(q+1))=b*X*(∏q∈S,q)) :
    |(∏q∈S,(1+1/(q:ℚ)))-(b:ℚ)/k|≤1/1000000000000 := by
  have c : (0:ℚ)<C := by exact_mod_cast hc
  have k0 : (0:ℚ)<k := by exact_mod_cast hk
  have Z : (0:ℚ)<(∏q∈S,q : ℕ) := by exact_mod_cast Finset.prod_pos (fun q h=>(pr q h).pos)
  have l : 9999999999999*(X:ℚ)≤10000000000000*C := by exact_mod_cast lower
  have u : 10000000000000*(C:ℚ)≤10000000000001*X := by exact_mod_cast upper
  have s : (b:ℚ)≤2*k := by exact_mod_cast small
  have h : (k:ℚ)*C*(∏q∈S,(q+1) : ℕ)=b*X*((∏q∈S,q : ℕ):ℚ) := by exact_mod_cast eq
  rw [OMA.LayerBudget.abundance pr]
  have ratio : ((∏q∈S,(q+1) : ℕ):ℚ)/(∏q∈S,q : ℕ)=((b:ℚ)*X)/(k*C) := by
    rw [div_eq_div_iff Z.ne' (mul_pos k0 c).ne']; linear_combination h
  rw [ratio,abs_le]
  have ll := mul_nonneg (show 0≤(b:ℚ) by positivity) (sub_nonneg.mpr l)
  have uu := mul_nonneg (show 0≤(b:ℚ) by positivity) (sub_nonneg.mpr u)
  have ss := mul_nonneg (sub_nonneg.mpr s) c.le
  constructor <;> field_simp <;> nlinarith only [ll,uu,ss,c,k0,mul_pos k0 c]


theorem left_window {m l i e : ℕ} (idx : m=2*l+1) (large : 50≤l)
    (_ep : 0<e) (ix : m=i+Nat.log 2 e) {L : Finset ℕ} (pr : ∀q∈L,q.Prime)
    (eq : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q)) :
    |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 := by
  let F:=(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)
  obtain ⟨lo,hi⟩:=(margins12 idx large).1
  change 9999999999999*2^m≤10000000000000*F at lo
  have fp : 0<F := by have:=Nat.two_pow_pos m; omega
  have limit : e≤2*(2:ℕ)^(Nat.log 2 e) := by
    have z:=Nat.lt_pow_succ_log_self (by decide : 1<2) e
    rw [pow_succ] at z
    omega
  apply window12 (k:=2^Nat.log 2 e) (b:=e) pr fp (by positivity) limit lo hi
  change F*(∏q∈L,(q+1))=_ at eq
  rw [show (2:ℕ)^m=2^i*2^Nat.log 2 e by rw [←pow_add,←ix]]
  linear_combination (2^Nat.log 2 e)*eq

theorem right_window {m l i d e s : ℕ} (idx : m=2*l+1) (large : 50≤l)
    (ix : m=i+Nat.log 2 e) (sk : s+i≤2*m+1)
    (limit : 5*2^(Nat.log 2 e+1)*(d/e)≤2*2^s)
    {R : Finset ℕ} (pr : ∀q∈R,q.Prime)
    (eq : ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*(∏q∈R,(q+1))=2^(2*m+1-s-i)*(d/e)*(∏q∈R,q)) :
    |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 := by
  let G:=(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)
  have om : Odd m:=⟨l,idx⟩
  have gs:=other_factor_dvd (n:=1) (k:=m) om
  change 5∣(((⟨1,1⟩ : GaussianInt)^(1*m)+1).norm.natAbs) at gs
  rw [one_mul] at gs
  have g : G=5*(G/5) := (Nat.mul_div_cancel' gs).symm
  obtain ⟨lo,hi⟩:=(margins12 idx large).2
  change 9999999999999*2^m≤10000000000000*G at lo
  have gp : 0<G := by have:=Nat.two_pow_pos m; omega
  apply window12 (k:=2^s) (b:=5*2^(Nat.log 2 e+1)*(d/e)) pr gp (by positivity) limit lo hi
  change (G/5)*(∏q∈R,(q+1))=_ at eq
  have shift : (2:ℕ)^s*2^(2*m+1-s-i)=2^m*2^(Nat.log 2 e+1) := by
    rw [←pow_add,←pow_add]; congr 1; omega
  calc _ = 5*2^s*((G/5)*(∏q∈R,(q+1))) := by
              conv_lhs => rw [g]
              ring
       _ = (2^s*2^(2*m+1-s-i))*(5*(d/e)*(∏q∈R,q)) := by rw [eq]; ring
       _ = _ := by rw [shift]; ring

end OMA.ResidualGaussian

/- Every pure ordinary forest avoiding 3 and 5 has one of 42 possible prefixes at 655. -/
namespace OMA.GaussianPair
open Finset


private theorem pool_closed : ∀q∈Finset.range 656,q.Prime → q≠2 → q≠3 → q≠5 →
    (∀r∈(q+1).primeFactors,r≠2 → r∈({7,13,31,61,103,127,181,223,433,487} : Finset ℕ) ∧ ¬r*r∣q+1) → q∈({7,13,31,61,103,127,181,223,433,487} : Finset ℕ) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem all_prefixes : ∀P∈({7,13,31,61,103,127,181,223,433,487} : Finset ℕ).powerset,
    (∀q∈P,∀r∈(q+1).primeFactors,r≠2 → r∈P) →
    (∀r∈P,∀q∈P,∀s∈P,r∣q+1 → r∣s+1 → q=s) → P∈([ ∅, {7}, {31}, {127}, {7,13}, {7,31}, {7,127}, {7,223}, {31,61}, {31,127}, {7,13,31}, {7,13,103}, {7,13,127}, {7,31,61}, {7,31,127}, {7,31,223}, {7,31,433}, {7,127,223}, {31,61,127}, {31,61,487}, {7,13,31,61}, {7,13,31,103}, {7,13,31,127}, {7,13,103,127}, {7,31,61,127}, {7,31,61,223}, {7,31,61,487}, {7,31,127,223}, {7,31,127,433}, {31,61,127,487}, {7,13,31,61,103}, {7,13,31,61,127}, {7,13,31,61,487}, {7,13,31,103,127}, {7,31,61,127,223}, {7,31,61,127,487}, {7,31,61,223,487}, {7,13,31,61,103,127}, {7,13,31,61,103,487}, {7,13,31,61,127,487}, {7,31,61,127,223,487}, {7,13,31,61,103,127,487}] : List (Finset ℕ)) := by decide +kernel

theorem profile {Q : Finset ℕ} {C t : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3 ∧ q≠5)
    (flat : C*(∏q∈Q,(q+1))=2^t*(∏q∈Q,q)) :
    let P:=Q.filter (·≤655)
    P∈([ ∅, {7}, {31}, {127}, {7,13}, {7,31}, {7,127}, {7,223}, {31,61}, {31,127}, {7,13,31}, {7,13,103}, {7,13,127}, {7,31,61}, {7,31,127}, {7,31,223}, {7,31,433}, {7,127,223}, {31,61,127}, {31,61,487}, {7,13,31,61}, {7,13,31,103}, {7,13,31,127}, {7,13,103,127}, {7,31,61,127}, {7,31,61,223}, {7,31,61,487}, {7,31,127,223}, {7,31,127,433}, {31,61,127,487}, {7,13,31,61,103}, {7,13,31,61,127}, {7,13,31,61,487}, {7,13,31,103,127}, {7,31,61,127,223}, {7,31,61,127,487}, {7,31,61,223,487}, {7,13,31,61,103,127}, {7,13,31,61,103,487}, {7,13,31,61,127,487}, {7,31,61,127,223,487}, {7,13,31,61,103,127,487}] : List (Finset ℕ)) ∧ (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) P ≤ (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) Q ∧ (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) Q ≤ (fun (P : Finset ℕ) => (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) P*((656/654:ℚ)^(P.filter (fun r=>∀q∈P,¬r∣q+1)).card*(2048/2045:ℚ))) P := by
  intro P
  have orig (q : ℕ) (h : q∈Q) := And.intro (pr q h).1 (pr q h).2.1
  have raw : C*1*(∏q∈Q,(q+1))=2^t*1*(∏q∈Q,q) := by simpa using flat
  obtain ⟨cl,_,un,_,_,sq,_,_⟩:=OMA.LayerBudget.Generic.facts (N:=∅) orig
    (fun r rr dvd=>(rr.not_dvd_one dvd).elim) raw
  have low (q : ℕ) (h : q∈Q) {r : ℕ} (rm : r∈(q+1).primeFactors) (n2 : r≠2) : r<q := by
    have hr:=Nat.prime_of_mem_primeFactors rm
    have two:=OMA.LayerBudget.two_mul_le hr n2 (pr q h).1 (pr q h).2.1 (Nat.dvd_of_mem_primeFactors rm)
    have:=hr.two_le
    omega
  have every (q : ℕ) : q∈P → q∈({7,13,31,61,103,127,181,223,433,487} : Finset ℕ) := by
    induction q using Nat.strong_induction_on with
    | h q ih =>
      intro qm
      obtain ⟨hq,le⟩:=mem_filter.mp qm
      obtain ⟨qp,n2,n3,n5⟩:=pr q hq
      apply pool_closed q (mem_range.mpr (by omega)) qp n2 n3 n5
      intro r rm r2
      have rr:=Nat.prime_of_mem_primeFactors rm
      have lt:=low q hq rm r2
      have inQ:=cl r rr r2 (by simp) q hq (Nat.dvd_of_mem_primeFactors rm)
      exact ⟨ih r lt (mem_filter.mpr ⟨inQ,by omega⟩),sq r rr r2 (by simp) q hq⟩
  have pm : P∈([ ∅, {7}, {31}, {127}, {7,13}, {7,31}, {7,127}, {7,223}, {31,61}, {31,127}, {7,13,31}, {7,13,103}, {7,13,127}, {7,31,61}, {7,31,127}, {7,31,223}, {7,31,433}, {7,127,223}, {31,61,127}, {31,61,487}, {7,13,31,61}, {7,13,31,103}, {7,13,31,127}, {7,13,103,127}, {7,31,61,127}, {7,31,61,223}, {7,31,61,487}, {7,31,127,223}, {7,31,127,433}, {31,61,127,487}, {7,13,31,61,103}, {7,13,31,61,127}, {7,13,31,61,487}, {7,13,31,103,127}, {7,31,61,127,223}, {7,31,61,127,487}, {7,31,61,223,487}, {7,13,31,61,103,127}, {7,13,31,61,103,487}, {7,13,31,61,127,487}, {7,31,61,127,223,487}, {7,13,31,61,103,127,487}] : List (Finset ℕ)) := by
    apply all_prefixes P (mem_powerset.mpr every)
    · intro q h r rm n2
      obtain ⟨qm,le⟩:=mem_filter.mp h
      have lt:=low q qm rm n2
      exact mem_filter.mpr ⟨cl r (Nat.prime_of_mem_primeFactors rm) n2 (by simp) q qm (Nat.dvd_of_mem_primeFactors rm),by omega⟩
    · intro r hr q hq s hs
      have rQ: r∈Q:=filter_subset _ _ hr
      exact un r (pr r rQ).1 (pr r rQ).2.1 (by simp) q (filter_subset _ _ hq) s (filter_subset _ _ hs)
  have mono : (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) P ≤ (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) Q := by
    apply Finset.prod_le_prod_of_subset_of_one_le (filter_subset ..)
    · intro q _; positivity
    · intro q _ _; exact le_add_of_nonneg_right (by positivity)
  have top:=OMA.MultiPrimePrefix.tail (d:=1) (B:=655) (b:=9) (by decide)
    (fun q h=>⟨(pr q h).1,(pr q h).2.1,(pr q h).1.not_dvd_one⟩)
    (by simpa using flat) (by decide) (by decide) (by decide)
  refine ⟨pm,mono,?_⟩
  norm_num [P] at top ⊢
  exact top

end OMA.GaussianPair

/- Uniform separation of the abundance ratio of two disjoint pure forests. -/
namespace OMA.GaussianPair
open Finset

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
private theorem separated : ∀P∈([ ∅, {7}, {31}, {127}, {7,13}, {7,31}, {7,127}, {7,223}, {31,61}, {31,127}, {7,13,31}, {7,13,103}, {7,13,127}, {7,31,61}, {7,31,127}, {7,31,223}, {7,31,433}, {7,127,223}, {31,61,127}, {31,61,487}, {7,13,31,61}, {7,13,31,103}, {7,13,31,127}, {7,13,103,127}, {7,31,61,127}, {7,31,61,223}, {7,31,61,487}, {7,31,127,223}, {7,31,127,433}, {31,61,127,487}, {7,13,31,61,103}, {7,13,31,61,127}, {7,13,31,61,487}, {7,13,31,103,127}, {7,31,61,127,223}, {7,31,61,127,487}, {7,31,61,223,487}, {7,13,31,61,103,127}, {7,13,31,61,103,487}, {7,13,31,61,127,487}, {7,31,61,127,223,487}, {7,13,31,61,103,127,487}] : List (Finset ℕ)),∀Q∈([ ∅, {7}, {31}, {127}, {7,13}, {7,31}, {7,127}, {7,223}, {31,61}, {31,127}, {7,13,31}, {7,13,103}, {7,13,127}, {7,31,61}, {7,31,127}, {7,31,223}, {7,31,433}, {7,127,223}, {31,61,127}, {31,61,487}, {7,13,31,61}, {7,13,31,103}, {7,13,31,127}, {7,13,103,127}, {7,31,61,127}, {7,31,61,223}, {7,31,61,487}, {7,31,127,223}, {7,31,127,433}, {31,61,127,487}, {7,13,31,61,103}, {7,13,31,61,127}, {7,13,31,61,487}, {7,13,31,103,127}, {7,31,61,127,223}, {7,31,61,127,487}, {7,31,61,223,487}, {7,13,31,61,103,127}, {7,13,31,61,103,487}, {7,13,31,61,127,487}, {7,31,61,127,223,487}, {7,13,31,61,103,127,487}] : List (Finset ℕ)),Disjoint P Q →
    ∀t∈([(5/8:ℚ),5/4]:List ℚ),
    (t+1/10000)*(fun (P : Finset ℕ) => (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) P*((656/654:ℚ)^(P.filter (fun r=>∀q∈P,¬r∣q+1)).card*(2048/2045:ℚ))) P < (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) Q ∨ (fun (P : Finset ℕ) => (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) P*((656/654:ℚ)^(P.filter (fun r=>∀q∈P,¬r∣q+1)).card*(2048/2045:ℚ))) Q < (t-1/10000)*(fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) P := by decide +kernel

theorem separated_pure {L R : Finset ℕ} {C D i j : ℕ} {t : ℚ}
    (dis : Disjoint L R)
    (lp : ∀q∈L,q.Prime ∧ q≠2 ∧ q≠3 ∧ q≠5)
    (rp : ∀q∈R,q.Prime ∧ q≠2 ∧ q≠3 ∧ q≠5)
    (leq : C*(∏q∈L,(q+1))=2^i*(∏q∈L,q))
    (req : D*(∏q∈R,(q+1))=2^j*(∏q∈R,q))
    (choice : t=5/8 ∨ t=5/4) :
    (t+1/10000)*(fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) L < (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) R ∨ (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) R < (t-1/10000)*(fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) L := by
  obtain ⟨a,al,au⟩:=profile lp leq
  obtain ⟨b,bl,bu⟩:=profile rp req
  have s:=separated _ a _ b (dis.mono (filter_subset ..) (filter_subset ..)) t
    (by rcases choice with rfl|rfl <;> simp)
  have tp : 0≤t-1/10000 := by rcases choice with rfl|rfl <;> norm_num
  rcases s with lo|hi
  · exact Or.inl ((mul_le_mul_of_nonneg_left au (by linarith)).trans_lt (lo.trans_le bl))
  · exact Or.inr (bu.trans_lt (hi.trans_le (mul_le_mul_of_nonneg_left al tp)))

end OMA.GaussianPair

/- There are only two possible abundance ratios if the two Gaussian charges are equal. -/
namespace OMA.ResidualGaussian

theorem square_scale {p s : ℕ} (pos : 0<p) (gap : 5*p^2 < 2^s)
    (disc : 2^s*p ≤ 10*p^2*2^(Nat.log 2 p)) :
    let k:=Nat.log 2 p
    let u:ℕ:=2^k
    (s=k+k+3 ∨ s=k+k+4) ∧
    ∃ t : ℚ, (t=5/4 ∨ t=5/8) ∧
      ((5*2^(k+1)*p:ℕ):ℚ)/((2^s:ℕ):ℚ)=t*((p:ℚ)/(u:ℚ)) := by
  intro k u
  have lo : u≤p := Nat.pow_log_le_self _ pos.ne'
  have hi : p<2*u := by
    have h:=Nat.lt_pow_succ_log_self (by decide : 1<2) p
    simpa only [k,u,pow_succ,mul_comm] using h
  have pow (n : ℕ) : (2:ℕ)^(k+k+n)=u*u*2^n := by simp only [u,pow_add]
  have ux : 2^s ≤ 10*p*u := by
    apply Nat.le_of_mul_le_mul_right _ pos
    change 2^s*p ≤ 10*p^2*u at disc
    nlinarith only [disc]
  have bottom : k+k+2<s := by
    by_contra! ne
    have h:=Nat.pow_le_pow_right (by decide : 0<2) ne
    rw [pow] at h
    nlinarith only [h,gap,Nat.mul_self_le_mul_self lo]
  have top : s<k+k+5 := by
    by_contra! ne
    have h:=Nat.pow_le_pow_right (by decide : 0<2) ne
    rw [pow] at h
    have uz : 0<u := by dsimp [u]; positivity
    nlinarith only [h,ux,Nat.mul_lt_mul_of_pos_right hi uz,sq_nonneg (u:ℤ)]
  have cases : s=k+k+3 ∨ s=k+k+4 := by omega
  refine ⟨cases,?_⟩
  have z : (u:ℚ)≠0 := by dsimp [u]; positivity
  rcases cases with rfl|rfl
  · refine ⟨5/4,Or.inl rfl,?_⟩
    rw [pow,pow_succ]
    change ((5*(u*2)*p:ℕ):ℚ)/((u*u*2^3:ℕ):ℚ)=_
    push_cast
    field_simp
    ring
  · refine ⟨5/8,Or.inr rfl,?_⟩
    rw [pow,pow_succ]
    change ((5*(u*2)*p:ℕ):ℚ)/((u*u*2^4:ℕ):ℚ)=_
    push_cast
    field_simp
    ring

end OMA.ResidualGaussian

/- For a large prime-square charge a high Gaussian balance must use the ordinary prime 3. -/
namespace OMA.ResidualGaussian
open Finset OMA.GaussianPair

private theorem mass_mono {S P : Finset ℕ} (sub : S⊆P) : (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) S ≤ (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) P := by
  apply Finset.prod_le_prod_of_subset_of_one_le sub
  · intro q _; positivity
  · intro q _ _; exact le_add_of_nonneg_right (by positivity)

private theorem mass_one (P : Finset ℕ) : 1 ≤ (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) P :=
  Finset.one_le_prod (fun q _=>le_add_of_nonneg_right (by positivity))

private theorem transfer {x a b aa bb t : ℚ}
    (lt : |a-x|≤1/1000000000000) (rt : |b-t*x|≤1/1000000000000)
    (one : 1≤aa) (la : aa≤a) (lb : bb≤b)
    (lu : a≤aa*(50001/50000)) (ru : b≤bb*(50001/50000))
    (scale : t=5/4 ∨ t=5/8)
    (sep : (t+1/10000)*aa<bb ∨ bb<(t-1/10000)*aa) : False := by
  obtain ⟨l1,l2⟩:=abs_le.mp lt
  obtain ⟨r1,r2⟩:=abs_le.mp rt
  rcases scale with rfl|rfl <;> rcases sep with h|h <;> linarith

theorem prime_square_three {p m l s i e : ℕ} {L R : Finset ℕ}
    (pp : p.Prime) (largep : 100000≤p) (idx : m=2*l+1) (large : 50≤l) (sk : s+i≤2*m+1)
    (gap : 5*p^2 < 2^s) (ed : e∣p^2) (one : 1<e) (proper : e<p^2)
    (ix : m=i+Nat.log 2 e) (disc : 2^s*e≤10*p^2*2^(Nat.log 2 e))
    (dis : Disjoint L R) (ordinary : ∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣p^2)
    (left : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q))
    (right : ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*(∏q∈R,(q+1))=
      2^(2*m+1-s-i)*(p^2/e)*(∏q∈R,q)) : 3∈L∪R := by
  classical
  by_contra no
  have ep : e=p := by
    obtain ⟨v,v2,hv⟩:=(Nat.dvd_prime_pow pp).mp ed
    interval_cases v <;> simp_all
  subst e
  have red : p^2/p=p := by rw [pow_two,Nat.mul_div_cancel _ pp.pos]
  rw [red] at right
  have qs (q : ℕ) (h : q∈L∪R) : q.Prime ∧ q≠2 ∧ ¬q∣p := by
    obtain ⟨pr,n2,_,nd⟩:=ordinary q h
    exact ⟨pr,n2,fun dv=>nd (dv.trans (dvd_pow_self _ (by decide : 2≠0)))⟩
  have ls (q : ℕ) (h : q∈L) := qs q (mem_union_left R h)
  have rs (q : ℕ) (h : q∈R) := qs q (mem_union_right L h)
  obtain ⟨A,as,⟨K,ak⟩,au⟩:=prime_tail pp (by omega) ls left
  obtain ⟨B,bs,⟨J,bj⟩,bu⟩:=prime_tail pp (by omega) rs right
  have pref (q : ℕ) (h : q∈L∪R) : q.Prime ∧ q≠2 ∧ q≠3 ∧ q≠5 := by
    obtain ⟨pr,n2,n5,_⟩:=ordinary q h
    exact ⟨pr,n2,fun eq=>no (eq ▸ h),n5⟩
  obtain ⟨_,t,sc,targ⟩:=square_scale pp.pos gap disc
  have lwin:=left_window idx (by omega) pp.pos ix (fun q h=>(ls q h).1) left
  have le : 5*2^(Nat.log 2 p+1)*p≤2*2^s := by
    have po:=Nat.pow_log_le_self 2 pp.ne_zero
    have less:=Nat.mul_le_mul_right p po
    rw [pow_succ]
    nlinarith only [less,gap]
  have rwin:=right_window (d:=p^2) (e:=p) (s:=s) idx (by omega) ix (by omega) (by rw [red]; exact le)
    (fun q h=>(rs q h).1) (by rw [red]; exact right)
  rw [red,targ] at rwin
  have sep := separated_pure (dis.mono as bs) (fun q h=>pref q (mem_union_left R (as h)))
    (fun q h=>pref q (mem_union_right L (bs h))) ak bj (Or.symm sc)
  have pq : (100000:ℚ)≤p := by exact_mod_cast largep
  have shrink : (p:ℚ)/(p-1)≤50001/50000 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  apply transfer lwin rwin (mass_one A) (mass_mono as) (mass_mono bs) _ _ sc sep
  · exact au.trans (mul_le_mul_of_nonneg_left shrink ((by linarith [mass_one A] : (0:ℚ)≤ (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) A)))
  · exact bu.trans (mul_le_mul_of_nonneg_left shrink ((by linarith [mass_one B] : (0:ℚ)≤ (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) B)))

end OMA.ResidualGaussian

/- For all balanced supports at one fixed core, the same forced set leaves a dyadic numerator and an odd divisor of five times the core. -/


/- Pick the normalized charge and the binary cutoff before any support or index. -/


/- A finite interval for a charged ordinary forest can exclude a proposed Gaussian allocation. -/
namespace OMA.ResidualAtlas
open Finset


theorem init {Q : Finset ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2) : Q.filter (·≤2)=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro q h
  obtain ⟨mem,le⟩:=mem_filter.mp h
  have p:=(pr q mem).1.two_le
  have n2:=(pr q mem).2
  omega


theorem from_side {d ch : ℕ} {Q : Finset ℕ} {F : Finset ℕ} {C t : ℕ} {x : ℚ}
    (gap : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) ch x F) (cd : ch∣d) (set : ∀r∈F,r=5 ∨ r∣d)
    (ord : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d)
    (flat : C*(∏q∈Q,(q+1))=2^t*ch*(∏q∈Q,q))
    (close : |(∏q∈Q,(1+1/(q:ℚ)))-x|≤1/1000000000000) : False := by
  apply gap (fun q h=>⟨(ord q h).1,(ord q h).2.1,fun dv=>(ord q h).2.2.2 (dv.trans cd)⟩) flat _ close
  intro q qm h
  exact (set q h).elim (ord q qm).2.2.1 (ord q qm).2.2.2

theorem windows {d s e m l i : ℕ} (idx : m=2*l+1) (big : 50 ≤ l) (sk : s+i ≤ 2*m+1)
    (ed : e∣d) (one : 0<e) (gap : 5*d < 2^s) (ix : m=i+Nat.log 2 e)
    {L R : Finset ℕ} (ord : ∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d)
    (left : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q))
    (right : ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*(∏q∈R,(q+1))=
      2^(2*m+1-s-i)*(d/e)*(∏q∈R,q)) : ¬(fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) d s e := by
  intro block
  apply block ord left right (OMA.ResidualGaussian.left_window idx big one ix (fun q h=>(ord q (mem_union_left R h)).1) left)
  apply OMA.ResidualGaussian.right_window idx big ix sk _ (fun q h=>(ord q (mem_union_right L h)).1) right
  have lo:=Nat.mul_le_mul_right (d/e) (Nat.pow_log_le_self 2 one.ne')
  have cost : e*(d/e)=d := Nat.mul_div_cancel' ed
  rw [cost] at lo
  rw [pow_succ]
  nlinarith only [lo,gap]

end OMA.ResidualAtlas
namespace OMA.AtlasCompact
open Finset OMA.ResidualAtlas
section
variable {Gap : ℕ → ℚ → Finset ℕ → Prop}
variable (gi : ∀ charge target F,Gap charge target F ↔ ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000)
include gi

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate0 : Gap 3 (3/2:ℚ) ({3,5}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(8,[7]),(24,[11,13,23]),(32,[13,31]),(46,[31,43]),(109,[43,61,103]),(128,[61,103,127]),(177,[103,127]),(248,[127]),(487,[487]),(512,[]),(307,[]),(149,[127]),(245,[]),(189,[])],
    [(128,[103,127]),(128,[127]),(203,[]),(163,[]),(128,[127]),(144,[]),(63,[]),(47,[43]),(57,[]),(32,[23,31]),(32,[31]),(61,[61]),(72,[]),(43,[])],
    [(31,[31]),(35,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,21}:Finset ℕ)) (lo:=(1499999/1000000:ℚ)) (hi:=(1500001/1000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<3 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate1 : Gap 5 (5/4:ℚ) ({5}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(17,[7]),(61,[13,19,31]),(416,[79,103,127]),(2048,[631,1663]),(4101,[1663]),(8192,[8191]),(11384,[]),(2048,[]),(915,[823]),(1266,[]),(969,[]),(128,[31,37,127]),(1176,[223,433,607,991,1063]),(3469,[607,991,1783])],
    [(16749,[3967,8191]),(34314,[7933,8191,19423]),(122925,[19423,63463]),(413995,[63463,131071,155383]),(1981903,[524287]),(3648091,[1048573]),(6455509,[]),(717164,[155383,524287]),(1695142,[524287,1015423]),(2574067,[1015423,1048573]),(3448166,[1048573]),(5137648,[4194271]),(5854816,[]),(3411541,[])],
    [(2097152,[]),(1081349,[1015423,1048573]),(1210230,[1048573]),(1368135,[]),(1205687,[]),(524288,[524287]),(766178,[]),(131072,[131071]),(187836,[]),(131072,[16381,19423,126943,131071]),(606335,[126943,131071,524287]),(1504742,[524287]),(2231117,[1048573]),(2834158,[])],
    [(1797067,[524287,1769281]),(2536914,[1048573,1769281,2031103]),(3177561,[1769281,2031103]),(3114023,[]),(3653927,[]),(2400986,[]),(2831648,[]),(1769281,[]),(885999,[]),(433301,[126943,131071,155383,262111]),(537744,[131071,155383,262111,524287]),(1379778,[155383,262111,524287,1048447]),(5305766,[524287,1048447,4194271]),(38379362,[4194271,16248703,16777183])],
    [(134217728,[16248703,16777183,33554167,116916223]),(407220590,[33554167,116916223,233803903]),(2446887112,[233803903,1073733343,1108813087,2079833983,2147483647]),(11248135859,[1073733343,2079833983,2147483647,5091590143]),(252775498115,[]),(24496079106,[2147483647,5091590143]),(491363618461,[478830393343]),(537311579281,[]),(36060736897,[]),(28343672580,[5091590143]),(41031780006,[]),(14437641455,[]),(3020493783,[1108813087,2079833983,2147483647]),(3256273515,[2079833983,2147483647])],
    [(3860724382,[2147483647]),(5648318189,[]),(4605935697,[]),(3436374209,[2147483647]),(4625971287,[]),(3991789383,[]),(2498547702,[2079833983,2147483647]),(2839684944,[2147483647]),(3926886435,[]),(3393028255,[]),(2712855946,[2147483647]),(3537388972,[]),(3154198161,[]),(536870912,[])],
    [(396967651,[]),(382084448,[33554167,116916223,233803903,259979263]),(2070727814,[233803903,259979263,1073733343,1108813087]),(3897551695,[1073733343,2147483647]),(6118515725,[2147483647,4159668223,5091590143]),(8589934592,[4159668223,5091590143]),(10081892600,[5091590143]),(12074251649,[]),(9722470441,[]),(7173706519,[5091590143]),(8350192182,[]),(6954194729,[]),(5714144342,[4159668223,5091590143]),(6452833505,[5091590143])],
    [(7214808235,[]),(6303680904,[]),(4004884390,[1073733343,1108813087,2147483647]),(5811106370,[1108813087,2147483647,5091590143]),(8589934592,[2147483647]),(12507567403,[]),(8589934592,[5091590143]),(8589934592,[]),(6421889402,[]),(4774464061,[2147483647]),(7367320854,[]),(5532110192,[5091590143]),(5997572891,[]),(2147483648,[1108813087,2147483647])],
    [(2147483648,[2147483647]),(2640876847,[]),(2570783503,[]),(2043652982,[]),(525082843,[259979263]),(536870912,[]),(368601343,[259979263]),(429495696,[]),(435410342,[]),(196050009,[116916223]),(227895384,[]),(145528109,[]),(47785029,[16777183]),(62656669,[])],
    [(47418968,[]),(8388608,[2096893,4194271]),(13845121,[4194271]),(20667319,[16248703]),(23679157,[]),(10408518,[]),(6074147,[]),(2219627,[524221,524287]),(3849602,[524287]),(12519017,[1048573,4194271,8662657]),(135311625,[16248703,67108351,116916223]),(442138691,[67108351,116916223]),(730349863,[116916223,536866807,554410111,636452863]),(1523355183,[536866807,636452863])],
    [(1995115515,[636452863]),(2185307140,[2079833983,2147477503,2147483647]),(2395012934,[2147477503,2147483647]),(2640409998,[2147483647]),(3432140198,[]),(3080477428,[]),(2387795337,[2147483647]),(3070246098,[]),(2785760488,[]),(1902907189,[]),(823733280,[554410111,636452863]),(783447120,[]),(923317413,[]),(683678281,[])],
    [(807576502,[]),(536870912,[]),(162639307,[116916223]),(183965086,[]),(149754695,[]),(16663860,[8662657,16248703]),(16537583,[16248703]),(18411463,[16777183,17325313]),(20681020,[17325313]),(23484314,[]),(20600679,[]),(18221079,[16777183]),(20034287,[]),(11860937,[])],
    [(4619096,[1048573,4194271]),(7298228,[4194271]),(8388608,[]),(5085843,[]),(2097152,[1048447,1048573]),(2198088,[1048573,2096893]),(2663345,[2096893]),(2978616,[]),(2408481,[]),(2198042,[]),(1588877,[]),(947724,[262111,524287]),(1729315,[524221,524287]),(2110036,[524287])],
    [(5307702,[1048573]),(8388608,[]),(2637378,[1048573]),(3523648,[]),(1530473,[1048447,1048573]),(1792070,[1048573]),(2097152,[2096893]),(2097152,[]),(1792034,[]),(723210,[524221,524287]),(873915,[524287]),(1379909,[1048573]),(1589021,[]),(1092365,[1048573])],
    [(1219398,[]),(771033,[]),(661155,[155383,262111,524287]),(1150831,[262111,524287,1048447]),(2051616,[524221,524287,1769281,2031103]),(2475553,[524287,1769281,2031103]),(5628119,[1048573,1769281,2031103,4194271]),(8388608,[1769281,2031103,4194271,7077127]),(11344371,[4194271]),(15550308,[14154247]),(17469571,[]),(12573971,[4194271]),(16761367,[16248823]),(18337713,[])],
    [(9931512,[7077127]),(9372291,[]),(8388608,[]),(6381825,[4194271]),(7527119,[]),(7317930,[4194271]),(8388608,[]),(6336698,[]),(2302622,[]),(2819158,[]),(2970487,[1048573,1769281,2031103]),(3888447,[1769281,2031103]),(3966894,[]),(4626556,[4194271])],
    [(5094889,[]),(2878079,[]),(3382761,[]),(1856577,[]),(2097152,[]),(1769383,[1048447,1048573,1769281]),(2058942,[1048573,1769281,2031103]),(2097152,[1769281,2031103,2096893]),(2097152,[2096893]),(2097152,[]),(2199776,[2096893]),(2410508,[]),(2193565,[]),(1900045,[])],
    [(2097152,[2096893]),(2097152,[]),(2058902,[1769281,2031103]),(1900003,[]),(2097152,[]),(1769281,[]),(1292727,[]),(884182,[524221,524287]),(1063569,[524287]),(1601077,[1048573]),(1834504,[1769281]),(1769281,[]),(1276250,[1048573]),(1420309,[])],
    [(907873,[]),(524288,[262111,524287]),(639815,[524221,524287]),(754999,[524287]),(1150922,[1048573]),(1292823,[]),(943728,[]),(693893,[]),(524288,[524221,524287]),(524288,[524287]),(661185,[]),(587132,[]),(131072,[131071]),(183689,[])],
    [(160469,[]),(48633,[]),(32768,[16381,19423]),(32816,[19423]),(41602,[]),(32768,[]),(8192,[1783,7927,8191]),(13792,[7927,8191]),(19423,[8191]),(32768,[16381]),(41139,[]),(25561,[16381]),(31754,[]),(8192,[8191])],
    [(10702,[]),(9157,[]),(5133,[3967]),(6545,[]),(1430,[607]),(2048,[1213]),(2804,[]),(1736,[991,1213]),(2048,[1213]),(2202,[]),(2048,[]),(1465,[1063]),(1268,[]),(1063,[])],
    [(512,[127,223]),(2048,[1777]),(2048,[]),(701,[]),(244,[151,223]),(334,[223]),(444,[]),(299,[]),(128,[61,79,127]),(168,[79,127,139]),(260,[127,157,223]),(512,[157,223,487]),(599,[223,313,487]),(900,[313,487])],
    [(1404,[487]),(2048,[1783]),(2048,[]),(1170,[]),(787,[487]),(985,[]),(708,[]),(525,[487]),(607,[]),(512,[]),(358,[223,313]),(487,[313,487]),(512,[487]),(523,[])],
    [(512,[]),(441,[]),(322,[]),(287,[139,223]),(290,[277]),(351,[]),(342,[]),(141,[]),(153,[127]),(254,[157,223]),(318,[223,313]),(386,[313]),(456,[]),(364,[])],
    [(296,[]),(182,[139]),(163,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,13,17,31,71,89,4233723448168536515,310258318949799677149,982295677400247293330542,81982361475662457803123481}:Finset ℕ)) (lo:=(1249999999999/1000000000000:ℚ)) (hi:=(1250000000001/1000000000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<25 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate2 : Gap 7 (7/4:ℚ) ({5,7}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(8,[3]),(24,[11,13,23]),(32,[13,31]),(46,[31,43]),(109,[43,61,103]),(128,[61,103,127]),(177,[103,127]),(248,[127]),(487,[487]),(512,[]),(307,[]),(149,[127]),(245,[]),(189,[])],
    [(128,[103,127]),(128,[127]),(203,[]),(163,[]),(128,[127]),(144,[]),(63,[]),(47,[43]),(57,[]),(32,[23,31]),(32,[31]),(61,[61]),(72,[]),(43,[])],
    [(31,[31]),(35,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,21}:Finset ℕ)) (lo:=(1749999/1000000:ℚ)) (hi:=(1750001/1000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<3 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate3 : Gap 9 (9/8:ℚ) ({3,5}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(43,[11,17,23,31]),(161,[43,47,127,131]),(634,[191,257,383]),(2048,[]),(823,[]),(1079,[]),(512,[127]),(3977,[751,1033]),(13250,[6007,8191]),(20951,[8191]),(34339,[16381]),(46531,[]),(24187,[16381]),(29661,[])],
    [(7391,[]),(352,[131,191,263]),(424,[]),(508,[]),(302,[]),(131,[]),(55,[31]),(174,[61,67,127]),(512,[127,271,487]),(1815,[271,487,1087]),(8192,[1951,8191]),(12372,[8191]),(22044,[15607,16381]),(26770,[16381])],
    [(32768,[]),(26502,[]),(9140,[]),(2549,[1087]),(4181,[]),(2048,[1951]),(2048,[]),(536,[487]),(739,[541]),(1122,[]),(512,[]),(489,[127]),(1263,[991]),(1603,[])],
    [(396,[271]),(512,[]),(78,[31,47]),(160,[47,61,127,137]),(363,[61,127]),(1278,[367,487,751]),(2048,[487,733,751,1951]),(5871,[733,751]),(309739,[131071,137803]),(524288,[137803,524287]),(683637,[524287]),(1164612,[1048573]),(1352365,[]),(707917,[])],
    [(330184,[]),(131072,[131071]),(180196,[]),(3509,[751,1951]),(9173,[1951,6007,8191]),(32768,[6007,8191,15607]),(131072,[15607,131071]),(2510994,[499423,524287]),(9154648,[8806261]),(8806261,[]),(10661507,[8806261]),(9422001,[]),(149624,[]),(90589,[15607,16381])],
    [(193210,[131071]),(296065,[262111]),(333764,[]),(180046,[131071]),(271712,[249727]),(304884,[]),(41007,[]),(12303,[8191]),(21882,[16381]),(26267,[]),(15036,[]),(5010,[]),(3443,[1951]),(4877,[])],
    [(2343,[]),(2048,[751,1471]),(2487,[1471]),(3463,[]),(2048,[]),(1784,[1471]),(2048,[1951]),(2048,[]),(611,[367]),(770,[733,751]),(887,[751]),(1040,[991]),(1197,[]),(883,[])],
    [(282,[127,137,191]),(512,[137,191,367,383,487]),(565,[487,547]),(700,[547]),(889,[]),(682,[]),(631,[367,487]),(804,[487,733]),(1012,[733]),(1222,[]),(931,[]),(753,[]),(527,[383,487]),(637,[487])],
    [(761,[733]),(874,[]),(610,[]),(523,[487]),(604,[]),(512,[]),(285,[]),(373,[367]),(448,[]),(269,[137,191]),(267,[]),(327,[]),(137,[]),(128,[127])],
    [(149,[]),(97,[47,61,71]),(128,[61,127]),(141,[127]),(229,[191]),(269,[]),(157,[]),(128,[71,127]),(125,[]),(143,[]),(83,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,13,17,19,23,296335,863753,4652454,70492079}:Finset ℕ)) (lo:=(1124999999999/1000000000000:ℚ)) (hi:=(1125000000001/1000000000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<10 at lim
    interval_cases i <;> decide +kernel


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate4 : Gap 11 (11/8:ℚ) ({5,11}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(10,[3,7]),(161,[43,47,127,131]),(634,[191,257,383]),(2048,[]),(823,[]),(1079,[]),(512,[127]),(3979,[751,1033]),(13271,[6007,8191]),(21005,[8191]),(34446,[16381]),(46729,[]),(24240,[16381]),(29741,[])],
    [(7401,[]),(352,[131,191,263]),(424,[]),(508,[]),(302,[]),(131,[]),(32,[13,31]),(46,[31,43]),(109,[43,61,103]),(128,[61,103,127]),(177,[103,127]),(248,[127]),(487,[487]),(512,[])],
    [(307,[]),(149,[127]),(245,[]),(189,[]),(128,[103,127]),(128,[127]),(203,[]),(163,[]),(128,[127]),(144,[]),(63,[]),(47,[43]),(57,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,17,19,23,41,114,3565,4403,81631}:Finset ℕ)) (lo:=(1374999/1000000:ℚ)) (hi:=(1375001/1000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<3 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate5 : Gap 15 (15/8:ℚ) ({3,5}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(8,[7]),(16,[11,13]),(20,[13,19]),(26,[19]),(32,[31]),(36,[]),(24,[]),(19,[19]),(23,[23]),(27,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,2,3,5}:Finset ℕ)) (lo:=(1874999/1000000:ℚ)) (hi:=(1875001/1000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate6 : Gap 17 (17/16:ℚ) ({5,17}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(55,[31]),(174,[61,67,127]),(512,[127,271,487]),(1816,[271,487,1087]),(8192,[1951,8191]),(12396,[8191]),(22101,[15607,16381]),(26855,[16381]),(32768,[]),(26584,[]),(9150,[]),(2550,[1087]),(4184,[]),(2048,[1951])],
    [(2048,[]),(536,[487]),(739,[541]),(1122,[]),(512,[]),(489,[127]),(1263,[991]),(1604,[]),(396,[271]),(512,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,13,17,23,37,1221,1810,4277,16031}:Finset ℕ)) (lo:=(1062499/1000000:ℚ)) (hi:=(1062501/1000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<2 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate7 : Gap 19 (19/16:ℚ) ({5,19}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(28,[7]),(128,[31,37,127]),(1176,[223,433,607,991,1063]),(3469,[607,991,1783]),(16749,[3967,8191]),(34314,[7933,8191,19423]),(122925,[19423,63463]),(413995,[63463,131071,155383]),(1981903,[524287]),(3648091,[1048573]),(6455509,[]),(717164,[155383,524287]),(1695142,[524287,1015423]),(2574067,[1015423,1048573])],
    [(3448166,[1048573]),(5137648,[4194271]),(5854816,[]),(3411541,[]),(2097152,[]),(1081349,[1015423,1048573]),(1210230,[1048573]),(1368135,[]),(1205687,[]),(524288,[524287]),(766178,[]),(131072,[131071]),(187836,[]),(131072,[16381,19423,126943,131071])],
    [(606335,[126943,131071,524287]),(1504742,[524287]),(2231117,[1048573]),(2834158,[]),(1797067,[524287,1769281]),(2536914,[1048573,1769281,2031103]),(3177561,[1769281,2031103]),(3114023,[]),(3653927,[]),(2400986,[]),(2831649,[]),(1769281,[]),(885999,[]),(433301,[126943,131071,155383,262111])],
    [(537744,[131071,155383,262111,524287]),(1379778,[155383,262111,524287,1048447]),(5305766,[524287,1048447,4194271]),(38379367,[4194271,16248703,16777183]),(134217728,[16248703,16777183,33554167,116916223]),(407221172,[33554167,116916223,233803903]),(2446908120,[233803903,1073733343,1108813087,2079833983,2147483647]),(11248668602,[1073733343,2079833983,2147483647,5091590143]),(253044818241,[]),(24498605927,[2147483647,5091590143]),(492212233141,[478830393343]),(538326488248,[]),(36066212999,[]),(28346491680,[5091590143])],
    [(41037688250,[]),(14438519173,[]),(3020525795,[1108813087,2079833983,2147483647]),(3256318161,[2079833983,2147483647]),(3860787142,[2147483647]),(5648430133,[]),(4606010136,[]),(3436415644,[2147483647]),(4626035648,[]),(3991837306,[]),(2498573987,[2079833983,2147483647]),(2839718897,[2147483647]),(3926940543,[]),(3393068651,[])],
    [(2712881770,[2147483647]),(3537426606,[]),(3154228083,[]),(536870912,[]),(396968315,[]),(382084960,[33554167,116916223,233803903,259979263]),(2070742859,[233803903,259979263,1073733343,1108813087]),(3897615658,[1073733343,2147483647]),(6118673355,[2147483647,4159668223,5091590143]),(8589934592,[4159668223,5091590143]),(10082249260,[5091590143]),(12074763206,[]),(9722802124,[]),(7173923208,[5091590143])],
    [(8350485774,[]),(6954398360,[]),(5714258911,[4159668223,5091590143]),(6452979610,[5091590143]),(7214990883,[]),(6303820333,[]),(4004940668,[1073733343,1108813087,2147483647]),(5811224860,[1108813087,2147483647,5091590143]),(8589934592,[2147483647]),(12508116336,[]),(8589934592,[5091590143]),(8589934592,[]),(6422034109,[]),(4774560044,[2147483647])],
    [(7367511306,[]),(5532202236,[5091590143]),(5997681076,[]),(2147483648,[1108813087,2147483647]),(2147483648,[2147483647]),(2640901318,[]),(2570803380,[]),(2043670568,[]),(525083810,[259979263]),(536870912,[]),(368601915,[259979263]),(429496473,[]),(435411007,[]),(196050144,[116916223])],
    [(227895567,[]),(145528184,[]),(47785037,[16777183]),(62656683,[]),(47418976,[]),(8388608,[2096893,4194271]),(13845122,[4194271]),(20667321,[16248703]),(23679160,[]),(10408518,[]),(6074147,[]),(2219627,[524221,524287]),(3849602,[524287]),(12519018,[1048573,4194271,8662657])],
    [(135311689,[16248703,67108351,116916223]),(442139377,[67108351,116916223]),(730351734,[116916223,536866807,554410111,636452863]),(1523363326,[536866807,636452863]),(1995129482,[636452863]),(2185323896,[2079833983,2147477503,2147483647]),(2395033061,[2147477503,2147483647]),(2640434461,[2147483647]),(3432175626,[]),(3080505968,[]),(2387815343,[2147483647]),(3070274449,[]),(2785783828,[]),(1902919894,[])],
    [(823735661,[554410111,636452863]),(783449705,[]),(923320405,[]),(683680249,[]),(807578790,[]),(536870912,[]),(162639400,[116916223]),(183965205,[]),(149754774,[]),(16663861,[8662657,16248703]),(16537585,[16248703]),(18411464,[16777183,17325313]),(20681022,[17325313]),(23484317,[])],
    [(20600681,[]),(18221080,[16777183]),(20034288,[]),(11860938,[]),(4619096,[1048573,4194271]),(7298229,[4194271]),(8388608,[]),(5085843,[]),(2097152,[1048447,1048573]),(2198088,[1048573,2096893]),(2663345,[2096893]),(2978616,[]),(2408481,[]),(2198042,[])],
    [(1588877,[]),(947724,[262111,524287]),(1729315,[524221,524287]),(2110036,[524287]),(5307702,[1048573]),(8388608,[]),(2637378,[1048573]),(3523648,[]),(1530473,[1048447,1048573]),(1792070,[1048573]),(2097152,[2096893]),(2097152,[]),(1792034,[]),(723210,[524221,524287])],
    [(873915,[524287]),(1379909,[1048573]),(1589021,[]),(1092365,[1048573]),(1219398,[]),(771033,[]),(661155,[155383,262111,524287]),(1150831,[262111,524287,1048447]),(2051616,[524221,524287,1769281,2031103]),(2475553,[524287,1769281,2031103]),(5628119,[1048573,1769281,2031103,4194271]),(8388608,[1769281,2031103,4194271,7077127]),(11344371,[4194271]),(15550309,[14154247])],
    [(17469572,[]),(12573971,[4194271]),(16761368,[16248823]),(18337714,[]),(9931513,[7077127]),(9372292,[]),(8388608,[]),(6381825,[4194271]),(7527119,[]),(7317930,[4194271]),(8388608,[]),(6336698,[]),(2302622,[]),(2819158,[])],
    [(2970487,[1048573,1769281,2031103]),(3888447,[1769281,2031103]),(3966894,[]),(4626556,[4194271]),(5094889,[]),(2878079,[]),(3382761,[]),(1856577,[]),(2097152,[]),(1769383,[1048447,1048573,1769281]),(2058942,[1048573,1769281,2031103]),(2097152,[1769281,2031103,2096893]),(2097152,[2096893]),(2097152,[])],
    [(2199776,[2096893]),(2410508,[]),(2193565,[]),(1900045,[]),(2097152,[2096893]),(2097152,[]),(2058902,[1769281,2031103]),(1900003,[]),(2097152,[]),(1769281,[]),(1292727,[]),(884182,[524221,524287]),(1063569,[524287]),(1601077,[1048573])],
    [(1834504,[1769281]),(1769281,[]),(1276250,[1048573]),(1420309,[]),(907873,[]),(524288,[262111,524287]),(639815,[524221,524287]),(754999,[524287]),(1150922,[1048573]),(1292823,[]),(943728,[]),(693893,[]),(524288,[524221,524287]),(524288,[524287])],
    [(661185,[]),(587132,[]),(131072,[131071]),(183689,[]),(160469,[]),(48633,[]),(32768,[16381,19423]),(32816,[19423]),(41602,[]),(32768,[]),(8192,[1783,7927,8191]),(13792,[7927,8191]),(19423,[8191]),(32768,[16381])],
    [(41139,[]),(25561,[16381]),(31754,[]),(8192,[8191]),(10702,[]),(9157,[]),(5133,[3967]),(6545,[]),(1430,[607]),(2048,[1213]),(2804,[]),(1736,[991,1213]),(2048,[1213]),(2202,[])],
    [(2048,[]),(1465,[1063]),(1268,[]),(1063,[]),(512,[127,223]),(2048,[1777]),(2048,[]),(701,[]),(244,[151,223]),(334,[223]),(444,[]),(299,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,13,17,31,37,71,89,5377973028754627465,1538089113091560101611,2211700601239162186449558,5782053740576992115033641}:Finset ℕ)) (lo:=(1187499999999/1000000000000:ℚ)) (hi:=(1187500000001/1000000000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<21 at lim
    interval_cases i <;> decide +kernel


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate8 : Gap 21 (21/16:ℚ) ({3,5,7}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(24,[11,13,23]),(32,[13,31]),(46,[31,43]),(109,[43,61,103]),(128,[61,103,127]),(177,[103,127]),(248,[127]),(487,[487]),(512,[]),(307,[]),(149,[127]),(245,[]),(189,[]),(128,[103,127])],
    [(128,[127]),(203,[]),(163,[]),(128,[127]),(144,[]),(63,[]),(47,[43]),(57,[]),(32,[23,31]),(32,[31]),(61,[61]),(72,[]),(43,[]),(31,[31])],
    [(35,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,21}:Finset ℕ)) (lo:=(1312499/1000000:ℚ)) (hi:=(1312501/1000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<3 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate9 : Gap 23 (23/16:ℚ) ({5,23}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(8,[3,7]),(78,[31,47]),(160,[47,61,127,137]),(363,[61,127]),(1278,[367,487,751]),(2048,[487,733,751,1951]),(5871,[733,751]),(309739,[131071,137803]),(524288,[137803,524287]),(683637,[524287]),(1164612,[1048573]),(1352365,[]),(707917,[]),(330184,[])],
    [(131072,[131071]),(180196,[]),(3509,[751,1951]),(9173,[1951,6007,8191]),(32768,[6007,8191,15607]),(131072,[15607,131071]),(2510994,[499423,524287]),(9154645,[8806261]),(8806261,[]),(10661504,[8806261]),(9421998,[]),(149624,[]),(90589,[15607,16381]),(193210,[131071])],
    [(296065,[262111]),(333764,[]),(180046,[131071]),(271712,[249727]),(304884,[]),(41007,[]),(12303,[8191]),(21882,[16381]),(26267,[]),(15036,[]),(5010,[]),(3443,[1951]),(4877,[]),(2343,[])],
    [(2048,[751,1471]),(2487,[1471]),(3463,[]),(2048,[]),(1784,[1471]),(2048,[1951]),(2048,[]),(611,[367]),(770,[733,751]),(887,[751]),(1040,[991]),(1197,[]),(883,[]),(282,[127,137,191])],
    [(512,[137,191,367,383,487]),(565,[487,547]),(700,[547]),(889,[]),(682,[]),(631,[367,487]),(804,[487,733]),(1012,[733]),(1222,[]),(931,[]),(753,[]),(527,[383,487]),(637,[487]),(761,[733])],
    [(874,[]),(610,[]),(523,[487]),(604,[]),(512,[]),(285,[]),(373,[367]),(448,[]),(269,[137,191]),(267,[]),(327,[]),(137,[]),(128,[127]),(149,[])],
    [(31,[13,31]),(32,[31]),(61,[61]),(72,[]),(35,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,13,17,19,23,74555,743699,1002174,1510698581}:Finset ℕ)) (lo:=(1437499999999/1000000000000:ℚ)) (hi:=(1437500000001/1000000000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<7 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate10 : Gap 27 (27/16:ℚ) ({3,5}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(15,[7,11]),(28,[11,13,17,23]),(32,[13,17,23,31]),(40,[17,23,31]),(41,[31]),(69,[43,61,67]),(87,[61,67]),(105,[67,103]),(128,[103,127]),(128,[127]),(161,[]),(140,[]),(120,[]),(103,[103])],
    [(117,[]),(81,[67]),(95,[]),(80,[]),(50,[31,43,47]),(77,[43,47,61]),(93,[47,61]),(116,[61,103]),(128,[103,127]),(128,[127]),(170,[]),(150,[]),(128,[127]),(139,[])],
    [(110,[103]),(123,[]),(92,[61]),(108,[103]),(120,[]),(88,[]),(58,[47]),(68,[]),(57,[]),(58,[43,47]),(67,[47,61]),(78,[61]),(89,[]),(75,[71])],
    [(71,[]),(66,[61]),(74,[]),(32,[31]),(43,[43]),(48,[]),(34,[31]),(49,[41,43,47]),(45,[43]),(51,[]),(56,[47]),(63,[61]),(70,[]),(55,[])],
    [(41,[41]),(41,[]),(32,[17,23,31]),(32,[23,31]),(32,[31]),(50,[]),(40,[]),(33,[31]),(46,[]),(39,[]),(26,[23]),(32,[31]),(35,[]),(32,[31])],
    [(35,[]),(18,[17]),(17,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,33}:Finset ℕ)) (lo:=(1687499/1000000:ℚ)) (hi:=(1687501/1000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<6 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate11 : Gap 31 (31/16:ℚ) ({5,31}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(8,[3,7]),(15,[7,11]),(32,[11,13,23]),(47,[13,43]),(109,[43,61,103]),(128,[61,103,127]),(177,[103,127]),(248,[127]),(487,[487]),(512,[]),(307,[]),(149,[127]),(245,[]),(189,[])],
    [(128,[103,127]),(128,[127]),(203,[]),(163,[]),(128,[127]),(144,[]),(57,[]),(43,[23]),(61,[61]),(72,[]),(35,[]),(22,[]),(10,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,21}:Finset ℕ)) (lo:=(1937499/1000000:ℚ)) (hi:=(1937501/1000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<2 at lim
    interval_cases i <;> decide +kernel


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate12 : Gap 33 (33/32:ℚ) ({3,5,11}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(161,[43,47,127,131]),(634,[191,257,383]),(2048,[]),(823,[]),(1079,[]),(512,[127]),(3980,[751,1033]),(13279,[6007,8191]),(21023,[8191]),(34482,[16381]),(46795,[]),(24258,[16381]),(29768,[]),(7405,[])],
    [(352,[131,191,263]),(424,[]),(508,[]),(302,[]),(131,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,17,19,23,41,1311,2387,3145,14842}:Finset ℕ)) (lo:=(1031249/1000000:ℚ)) (hi:=(1031251/1000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<2 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate13 : Gap 35 (35/32:ℚ) ({5,7}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(61,[13,19,31]),(416,[79,103,127]),(2048,[631,1663]),(4101,[1663]),(8192,[8191]),(11384,[]),(2048,[]),(915,[823]),(1266,[]),(969,[]),(128,[31,37,127]),(1176,[223,433,607,991,1063]),(3469,[607,991,1783]),(16749,[3967,8191])],
    [(34314,[7933,8191,19423]),(122925,[19423,63463]),(413995,[63463,131071,155383]),(1981903,[524287]),(3648091,[1048573]),(6455510,[]),(717164,[155383,524287]),(1695142,[524287,1015423]),(2574067,[1015423,1048573]),(3448166,[1048573]),(5137648,[4194271]),(5854816,[]),(3411541,[]),(2097152,[])],
    [(1081349,[1015423,1048573]),(1210230,[1048573]),(1368135,[]),(1205687,[]),(524288,[524287]),(766178,[]),(131072,[131071]),(187836,[]),(131072,[16381,19423,126943,131071]),(606335,[126943,131071,524287]),(1504742,[524287]),(2231117,[1048573]),(2834159,[]),(1797067,[524287,1769281])],
    [(2536914,[1048573,1769281,2031103]),(3177561,[1769281,2031103]),(3114023,[]),(3653927,[]),(2400986,[]),(2831649,[]),(1769281,[]),(885999,[]),(433301,[126943,131071,155383,262111]),(537744,[131071,155383,262111,524287]),(1379778,[155383,262111,524287,1048447]),(5305766,[524287,1048447,4194271]),(38379376,[4194271,16248703,16777183]),(134217728,[16248703,16777183,33554167,116916223])],
    [(407222170,[33554167,116916223,233803903]),(2446944135,[233803903,1073733343,1108813087,2079833983,2147483647]),(11249581994,[1073733343,2079833983,2147483647,5091590143]),(253507847514,[]),(24502938831,[2147483647,5091590143]),(493673840983,[478830393343]),(540075281208,[]),(36075604473,[]),(28351325729,[5091590143]),(41047820627,[]),(14440024082,[]),(3020580675,[1108813087,2079833983,2147483647]),(3256394700,[2079833983,2147483647]),(3860894734,[2147483647])],
    [(5648622048,[]),(4606137750,[]),(3436486677,[2147483647]),(4626145984,[]),(3991919464,[]),(2498619050,[2079833983,2147483647]),(2839777105,[2147483647]),(3927033302,[]),(3393137903,[]),(2712926039,[2147483647]),(3537491123,[]),(3154279379,[]),(536870912,[]),(396969452,[])],
    [(382085838,[33554167,116916223,233803903,259979263]),(2070768652,[233803903,259979263,1073733343,1108813087]),(3897725314,[1073733343,2147483647]),(6118943598,[2147483647,4159668223,5091590143]),(8589934592,[4159668223,5091590143]),(10082860737,[5091590143]),(12075640262,[]),(9723370776,[]),(7174294705,[5091590143]),(8350989123,[]),(6954747468,[]),(5714455325,[4159668223,5091590143]),(6453230092,[5091590143]),(7215304016,[])],
    [(6304059368,[]),(4005037149,[1073733343,1108813087,2147483647]),(5811427997,[1108813087,2147483647,5091590143]),(8589934592,[2147483647]),(12509057478,[]),(8589934592,[5091590143]),(8589934592,[]),(6422282194,[]),(4774724595,[2147483647]),(7367837818,[]),(5532360033,[5091590143]),(5997866545,[]),(2147483648,[1108813087,2147483647]),(2147483648,[2147483647])],
    [(2640943270,[]),(2570837454,[]),(2043700715,[]),(525085468,[259979263]),(536870912,[]),(368602896,[259979263]),(429497804,[]),(435412147,[]),(196050375,[116916223]),(227895879,[]),(145528311,[]),(47785051,[16777183]),(62656706,[]),(47418990,[])],
    [(8388608,[2096893,4194271]),(13845123,[4194271]),(20667324,[16248703]),(23679164,[]),(10408519,[]),(6074147,[]),(2219627,[524221,524287]),(3849603,[524287]),(12519019,[1048573,4194271,8662657]),(135311799,[16248703,67108351,116916223]),(442140553,[67108351,116916223]),(730354943,[116916223,536866807,554410111,636452863]),(1523377285,[536866807,636452863]),(1995153425,[636452863])],
    [(2185352622,[2079833983,2147477503,2147483647]),(2395067565,[2147477503,2147483647]),(2640476398,[2147483647]),(3432236360,[]),(3080554894,[]),(2387849639,[2147483647]),(3070323051,[]),(2785823841,[]),(1902941675,[]),(823739743,[554410111,636452863]),(783454135,[]),(923325533,[]),(683683623,[]),(807582713,[])],
    [(536870912,[]),(162639559,[116916223]),(183965408,[]),(149754909,[]),(16663862,[8662657,16248703]),(16537587,[16248703]),(18411467,[16777183,17325313]),(20681025,[17325313]),(23484321,[]),(20600684,[]),(18221082,[16777183]),(20034291,[]),(11860939,[]),(4619096,[1048573,4194271])],
    [(7298229,[4194271]),(8388608,[]),(5085844,[]),(2097152,[1048447,1048573]),(2198088,[1048573,2096893]),(2663345,[2096893]),(2978616,[]),(2408481,[]),(2198042,[]),(1588877,[]),(947724,[262111,524287]),(1729315,[524221,524287]),(2110036,[524287]),(5307703,[1048573])],
    [(8388608,[]),(2637378,[1048573]),(3523648,[]),(1530473,[1048447,1048573]),(1792070,[1048573]),(2097152,[2096893]),(2097152,[]),(1792034,[]),(723210,[524221,524287]),(873915,[524287]),(1379909,[1048573]),(1589021,[]),(1092365,[1048573]),(1219398,[])],
    [(771033,[]),(661155,[155383,262111,524287]),(1150831,[262111,524287,1048447]),(2051616,[524221,524287,1769281,2031103]),(2475553,[524287,1769281,2031103]),(5628119,[1048573,1769281,2031103,4194271]),(8388608,[1769281,2031103,4194271,7077127]),(11344372,[4194271]),(15550311,[14154247]),(17469575,[]),(12573972,[4194271]),(16761370,[16248823]),(18337716,[]),(9931513,[7077127])],
    [(9372292,[]),(8388608,[]),(6381825,[4194271]),(7527119,[]),(7317930,[4194271]),(8388608,[]),(6336698,[]),(2302622,[]),(2819158,[]),(2970487,[1048573,1769281,2031103]),(3888447,[1769281,2031103]),(3966894,[]),(4626556,[4194271]),(5094889,[])],
    [(2878079,[]),(3382761,[]),(1856577,[]),(2097152,[]),(1769383,[1048447,1048573,1769281]),(2058942,[1048573,1769281,2031103]),(2097152,[1769281,2031103,2096893]),(2097152,[2096893]),(2097152,[]),(2199776,[2096893]),(2410508,[]),(2193565,[]),(1900045,[]),(2097152,[2096893])],
    [(2097152,[]),(2058902,[1769281,2031103]),(1900003,[]),(2097152,[]),(1769281,[]),(1292727,[]),(884182,[524221,524287]),(1063569,[524287]),(1601077,[1048573]),(1834504,[1769281]),(1769281,[]),(1276250,[1048573]),(1420309,[]),(907873,[])],
    [(524288,[262111,524287]),(639815,[524221,524287]),(754999,[524287]),(1150922,[1048573]),(1292823,[]),(943728,[]),(693893,[]),(524288,[524221,524287]),(524288,[524287]),(661185,[]),(587132,[]),(131072,[131071]),(183689,[]),(160469,[])],
    [(48633,[]),(32768,[16381,19423]),(32816,[19423]),(41602,[]),(32768,[]),(8192,[1783,7927,8191]),(13792,[7927,8191]),(19423,[8191]),(32768,[16381]),(41139,[]),(25561,[16381]),(31754,[]),(8192,[8191]),(10702,[])],
    [(9157,[]),(5133,[3967]),(6545,[]),(1430,[607]),(2048,[1213]),(2804,[]),(1736,[991,1213]),(2048,[1213]),(2202,[]),(2048,[]),(1465,[1063]),(1268,[]),(1063,[]),(512,[127,223])],
    [(2048,[1777]),(2048,[]),(701,[]),(244,[151,223]),(334,[223]),(444,[]),(299,[]),(128,[61,79,127]),(168,[79,127,139]),(260,[127,157,223]),(512,[157,223,487]),(599,[223,313,487]),(900,[313,487]),(1404,[487])],
    [(2048,[1783]),(2048,[]),(1170,[]),(787,[487]),(985,[]),(708,[]),(525,[487]),(607,[]),(512,[]),(358,[223,313]),(487,[313,487]),(512,[487]),(523,[]),(512,[])],
    [(441,[]),(322,[]),(287,[139,223]),(290,[277]),(351,[]),(342,[]),(141,[]),(153,[127]),(254,[157,223]),(318,[223,313]),(386,[313]),(456,[]),(364,[]),(296,[])],
    [(182,[139]),(163,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,13,17,31,71,89,4233723448168536515,310258318949799677149,982295677400247293330542,81982361475662457803123481}:Finset ℕ)) (lo:=(1093749999999/1000000000000:ℚ)) (hi:=(1093750000001/1000000000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<25 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate14 : Gap 37 (37/32:ℚ) ({5,37}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(32,[7,31]),(512,[127,223]),(2048,[1777]),(2048,[]),(701,[]),(45,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,23,55,69}:Finset ℕ)) (lo:=(1156249/1000000:ℚ)) (hi:=(1156251/1000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate15 : Gap 43 (43/32:ℚ) ({5,43}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(11,[3,7]),(634,[191,257,383]),(2048,[]),(823,[]),(1079,[]),(32,[13,31]),(63,[31]),(128,[61,103,127]),(177,[103,127]),(248,[127]),(487,[487]),(512,[]),(307,[]),(149,[127])],
    [(245,[]),(189,[]),(57,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,23,33,115}:Finset ℕ)) (lo:=(1343749/1000000:ℚ)) (hi:=(1343751/1000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<2 at lim
    interval_cases i <;> decide +kernel


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate16 : Gap 47 (47/32:ℚ) ({5,47}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(8,[3,7]),(55,[11,23,31]),(512,[127]),(3977,[751,1033]),(13250,[6007,8191]),(20951,[8191]),(34339,[16381]),(46531,[]),(24187,[16381]),(29661,[]),(7391,[]),(128,[31,127]),(363,[61,127]),(1278,[367,487,751])],
    [(2048,[487,733,751,1951]),(5871,[733,751]),(309739,[131071,137803]),(524288,[137803,524287]),(683637,[524287]),(1164612,[1048573]),(1352365,[]),(707917,[]),(330184,[]),(131072,[131071]),(180196,[]),(3509,[751,1951]),(9173,[1951,6007,8191]),(32768,[6007,8191,15607])],
    [(131072,[15607,131071]),(2510994,[499423,524287]),(9154645,[8806261]),(8806261,[]),(10661504,[8806261]),(9421998,[]),(149624,[]),(90589,[15607,16381]),(193210,[131071]),(296065,[262111]),(333764,[]),(180046,[131071]),(271712,[249727]),(304884,[])],
    [(41007,[]),(12303,[8191]),(21882,[16381]),(26267,[]),(15036,[]),(5010,[]),(3443,[1951]),(4877,[]),(2343,[]),(2048,[751,1471]),(2487,[1471]),(3463,[]),(2048,[]),(1784,[1471])],
    [(2048,[1951]),(2048,[]),(611,[367]),(770,[733,751]),(887,[751]),(1040,[991]),(1197,[]),(883,[]),(149,[]),(128,[61,127]),(141,[127]),(229,[191]),(269,[]),(157,[])],
    [(27,[13]),(32,[31]),(50,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,17,19,23,31,595255,1550818,5033067,18067511}:Finset ℕ)) (lo:=(1468749999999/1000000000000:ℚ)) (hi:=(1468750000001/1000000000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<6 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate17 : Gap 51 (51/32:ℚ) ({3,5,17}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(11,[7,11]),(26,[11,13,23]),(32,[13,31]),(41,[31]),(69,[43,61,67]),(87,[61,67]),(105,[67,103]),(128,[103,127]),(128,[127]),(161,[]),(140,[]),(120,[]),(103,[103]),(117,[])],
    [(81,[67]),(95,[]),(80,[]),(43,[43]),(48,[]),(32,[23,31]),(32,[31]),(50,[]),(40,[]),(32,[31]),(35,[]),(15,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,21}:Finset ℕ)) (lo:=(1593749/1000000:ℚ)) (hi:=(1593751/1000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<2 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate18 : Gap 57 (57/32:ℚ) ({3,5,19}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(9,[7]),(18,[11,13]),(24,[13]),(32,[31]),(36,[]),(23,[23]),(27,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,2,3,5}:Finset ℕ)) (lo:=(1781249/1000000:ℚ)) (hi:=(1781251/1000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate19 : Gap 59 (59/32:ℚ) ({5,59}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(8,[3,7]),(18,[7,11]),(36,[11,13,23,31]),(76,[13,31,43]),(255,[43,103,127]),(1197,[1117]),(1117,[]),(431,[127]),(763,[]),(508,[]),(128,[43,61,127]),(187,[61,127]),(300,[127,223]),(512,[223,487])],
    [(533,[487]),(598,[]),(512,[]),(360,[]),(285,[223]),(327,[]),(161,[127]),(239,[223]),(268,[]),(173,[]),(106,[]),(65,[23,31,47]),(120,[31,103]),(221,[61,103,127])],
    [(400,[103,127,367]),(542,[127,367,487]),(1441,[367,487,823]),(2048,[487,733,823,1951]),(3061,[733,823]),(5254,[823]),(10373,[8191]),(14253,[]),(4872,[]),(2529,[823,1951]),(3649,[1951]),(4488,[]),(2905,[]),(2437,[1951])],
    [(2785,[]),(2081,[]),(2046,[823,1471]),(2095,[1471]),(2443,[]),(2048,[]),(1747,[1471]),(1982,[1951]),(2048,[]),(664,[487]),(800,[733]),(926,[823]),(1077,[]),(629,[])],
    [(603,[367,487]),(721,[487]),(846,[733]),(956,[]),(688,[]),(463,[]),(301,[127]),(512,[367]),(512,[]),(352,[]),(128,[127]),(159,[]),(128,[47,61,103,127]),(139,[61,103,127])],
    [(193,[103,127]),(251,[127]),(417,[]),(297,[]),(167,[127]),(249,[]),(201,[]),(128,[103,127]),(152,[127]),(222,[191]),(251,[]),(183,[]),(128,[127]),(164,[])],
    [(141,[]),(84,[]),(49,[31]),(87,[61]),(105,[]),(60,[41,47]),(55,[]),(71,[61]),(82,[]),(29,[]),(11,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,13,17,19,23,119,1222,1311,1595}:Finset ℕ)) (lo:=(1843749/1000000:ℚ)) (hi:=(1843751/1000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<7 at lim
    interval_cases i <;> decide +kernel


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate20 : Gap 63 (63/32:ℚ) ({3,5,7}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(11,[11]),(13,[13]),(15,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,2,3}:Finset ℕ)) (lo:=(1968749/1000000:ℚ)) (hi:=(1968751/1000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate21 : Gap 65 (65/64:ℚ) ({5,13}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(416,[79,103,127]),(2048,[631,1663]),(4105,[1663]),(8192,[8191]),(11405,[]),(2048,[]),(915,[823]),(1266,[]),(969,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,6,7,11,13,23,65,161}:Finset ℕ)) (lo:=(126953/125000:ℚ)) (hi:=(507813/500000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate22 : Gap 67 (67/64:ℚ) ({5,67}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(91,[31]),(489,[127]),(1263,[991]),(1604,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,6,7,11,13,55}:Finset ℕ)) (lo:=(523437/500000:ℚ)) (hi:=(261719/250000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate23 : Gap 69 (69/64:ℚ) ({3,5,23}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(78,[31,47]),(160,[47,61,127,137]),(363,[61,127]),(1278,[367,487,751]),(2048,[487,733,751,1951]),(5871,[733,751]),(309739,[131071,137803]),(524288,[137803,524287]),(683637,[524287]),(1164612,[1048573]),(1352365,[]),(707917,[]),(330184,[]),(131072,[131071])],
    [(180196,[]),(3509,[751,1951]),(9173,[1951,6007,8191]),(32768,[6007,8191,15607]),(131072,[15607,131071]),(2510994,[499423,524287]),(9154648,[8806261]),(8806261,[]),(10661507,[8806261]),(9422001,[]),(149624,[]),(90589,[15607,16381]),(193210,[131071]),(296065,[262111])],
    [(333764,[]),(180046,[131071]),(271712,[249727]),(304884,[]),(41007,[]),(12303,[8191]),(21882,[16381]),(26267,[]),(15036,[]),(5010,[]),(3443,[1951]),(4877,[]),(2343,[]),(2048,[751,1471])],
    [(2487,[1471]),(3463,[]),(2048,[]),(1784,[1471]),(2048,[1951]),(2048,[]),(611,[367]),(770,[733,751]),(887,[751]),(1040,[991]),(1197,[]),(883,[]),(282,[127,137,191]),(512,[137,191,367,383,487])],
    [(565,[487,547]),(700,[547]),(889,[]),(682,[]),(631,[367,487]),(804,[487,733]),(1012,[733]),(1222,[]),(931,[]),(753,[]),(527,[383,487]),(637,[487]),(761,[733]),(874,[])],
    [(610,[]),(523,[487]),(604,[]),(512,[]),(285,[]),(373,[367]),(448,[]),(269,[137,191]),(267,[]),(327,[]),(137,[]),(128,[127]),(149,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,13,17,19,23,74555,743699,11525001,131365094}:Finset ℕ)) (lo:=(1078124999999/1000000000000:ℚ)) (hi:=(1078125000001/1000000000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<6 at lim
    interval_cases i <;> decide +kernel


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate24 : Gap 71 (71/64:ℚ) ({5,71}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(32,[31]),(83,[61]),(125,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,2,3,11}:Finset ℕ)) (lo:=(554687/500000:ℚ)) (hi:=(17334/15625:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate25 : Gap 73 (73/64:ℚ) ({5,73}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(32,[31]),(53,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,3}:Finset ℕ)) (lo:=(71289/62500:ℚ)) (hi:=(570313/500000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate26 : Gap 77 (77/64:ℚ) ({5,7,11}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(32,[13,31]),(46,[31,43]),(109,[43,61,103]),(128,[61,103,127]),(177,[103,127]),(248,[127]),(487,[487]),(512,[]),(307,[]),(149,[127]),(245,[]),(189,[]),(128,[103,127]),(128,[127])],
    [(203,[]),(163,[]),(128,[127]),(144,[]),(63,[]),(47,[43]),(57,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,21}:Finset ℕ)) (lo:=(300781/250000:ℚ)) (hi:=(601563/500000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<2 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate27 : Gap 79 (79/64:ℚ) ({5,79}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(18,[7]),(76,[13,31]),(2048,[631,1663]),(4104,[1663]),(8192,[8191]),(11401,[]),(2048,[]),(153,[61,127]),(260,[127,157,223]),(512,[157,223,487]),(599,[223,313,487]),(900,[313,487]),(1404,[487]),(2048,[1783])],
    [(2048,[]),(1170,[]),(787,[487]),(985,[]),(708,[]),(525,[487]),(607,[]),(512,[]),(358,[223,313]),(487,[313,487]),(512,[487]),(523,[]),(512,[]),(441,[])],
    [(322,[]),(254,[157,223]),(318,[223,313]),(386,[313]),(456,[]),(364,[]),(296,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,13,23,33,65,161}:Finset ℕ)) (lo:=(617187/500000:ℚ)) (hi:=(154297/125000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<3 at lim
    interval_cases i <;> decide +kernel


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate28 : Gap 93 (93/64:ℚ) ({3,5,31}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(15,[7,11]),(32,[11,13,23]),(47,[13,43]),(109,[43,61,103]),(128,[61,103,127]),(177,[103,127]),(248,[127]),(487,[487]),(512,[]),(307,[]),(149,[127]),(245,[]),(189,[]),(128,[103,127])],
    [(128,[127]),(203,[]),(163,[]),(128,[127]),(144,[]),(57,[]),(43,[23]),(61,[61]),(72,[]),(35,[]),(22,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,21}:Finset ℕ)) (lo:=(363281/250000:ℚ)) (hi:=(726563/500000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<2 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate29 : Gap 97 (97/64:ℚ) ({5,97}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(8,[3,7]),(39,[11,23,31]),(128,[31,43,127]),(758,[127,193]),(6805,[991,3967]),(18109,[7927,8191]),(25346,[8191]),(38135,[16381]),(49706,[49663]),(55235,[]),(31280,[16381]),(32768,[]),(8192,[7933,8191]),(8192,[8191])],
    [(10525,[]),(9292,[]),(2048,[991,1543]),(2111,[1543]),(2735,[]),(2048,[]),(327,[127,193]),(680,[193]),(1637,[1543]),(1988,[]),(512,[]),(219,[193]),(270,[]),(65,[31])],
    [(128,[61,127]),(190,[127]),(336,[193]),(429,[367]),(502,[487]),(512,[]),(200,[193]),(229,[]),(83,[47,61]),(117,[61]),(128,[127]),(177,[]),(107,[]),(22,[13])],
    [(32,[31]),(40,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,17,23,43,71,3182,30459,253897,446165}:Finset ℕ)) (lo:=(189453/125000:ℚ)) (hi:=(757813/500000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<4 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate30 : Gap 99 (99/64:ℚ) ({3,5,11}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(18,[7,17]),(32,[13,17,23,31]),(40,[17,23,31]),(41,[31]),(69,[43,61,67]),(87,[61,67]),(105,[67,103]),(128,[103,127]),(128,[127]),(161,[]),(140,[]),(120,[]),(103,[103]),(117,[])],
    [(81,[67]),(95,[]),(80,[]),(50,[31,43,47]),(77,[43,47,61]),(93,[47,61]),(116,[61,103]),(128,[103,127]),(128,[127]),(170,[]),(150,[]),(128,[127]),(139,[]),(110,[103])],
    [(123,[]),(92,[61]),(108,[103]),(120,[]),(88,[]),(58,[47]),(68,[]),(57,[]),(58,[43,47]),(67,[47,61]),(78,[61]),(89,[]),(75,[71]),(71,[])],
    [(66,[61]),(74,[]),(32,[31]),(43,[43]),(48,[]),(34,[31]),(49,[41,43,47]),(45,[43]),(51,[]),(56,[47]),(63,[61]),(70,[]),(55,[]),(41,[41])],
    [(41,[]),(17,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,33}:Finset ℕ)) (lo:=(773437/500000:ℚ)) (hi:=(386719/250000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<5 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate31 : Gap 105 (105/64:ℚ) ({3,5,7}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(16,[11,13]),(20,[13,19]),(26,[19]),(32,[31]),(36,[]),(24,[]),(19,[19]),(23,[23]),(27,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,2,3,5}:Finset ℕ)) (lo:=(102539/62500:ℚ)) (hi:=(820313/500000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate32 : Gap 111 (111/64:ℚ) ({3,5,37}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(9,[7]),(19,[11,13]),(26,[13]),(32,[31]),(40,[]),(25,[23]),(30,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,2,3,5}:Finset ℕ)) (lo:=(867187/500000:ℚ)) (hi:=(216797/125000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate33 : Gap 117 (117/64:ℚ) ({3,5,13}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(12,[7,11]),(22,[11,17]),(29,[23]),(32,[31]),(36,[]),(20,[]),(15,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,2,3,5}:Finset ℕ)) (lo:=(457031/250000:ℚ)) (hi:=(914063/500000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate34 : Gap 119 (119/64:ℚ) ({5,7,17}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(8,[3]),(26,[11,13,23]),(32,[13,31]),(41,[31]),(69,[43,61,67]),(87,[61,67]),(105,[67,103]),(128,[103,127]),(128,[127]),(161,[]),(140,[]),(120,[]),(103,[103]),(117,[])],
    [(81,[67]),(95,[]),(80,[]),(43,[43]),(48,[]),(32,[23,31]),(32,[31]),(50,[]),(40,[]),(32,[31]),(35,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,21}:Finset ℕ)) (lo:=(929687/500000:ℚ)) (hi:=(116211/62500:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<2 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate35 : Gap 123 (123/64:ℚ) ({3,5,41}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(8,[7]),(15,[11,13]),(18,[13]),(24,[]),(18,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,3}:Finset ℕ)) (lo:=(960937/500000:ℚ)) (hi:=(480469/250000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate36 : Gap 127 (127/64:ℚ) ({5,127}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(8,[3,7]),(14,[7,11]),(32,[11,13,23,31]),(40,[13,31]),(76,[31,43]),(128,[43,61,103]),(189,[61,103]),(307,[103]),(487,[487]),(512,[]),(245,[]),(163,[103]),(203,[]),(144,[])],
    [(107,[103]),(128,[]),(66,[43,61]),(82,[61]),(98,[]),(76,[]),(37,[23,31]),(49,[31]),(88,[61]),(106,[103]),(122,[]),(60,[47]),(71,[61]),(83,[])],
    [(32,[31]),(49,[]),(39,[]),(19,[]),(9,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,21}:Finset ℕ)) (lo:=(992187/500000:ℚ)) (hi:=(248047/125000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<3 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate37 : Gap 129 (129/128:ℚ) ({3,5,43}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(634,[191,257,383]),(2048,[]),(823,[]),(1079,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,23,69}:Finset ℕ)) (lo:=(2015623/2000000:ℚ)) (hi:=(2015627/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate38 : Gap 131 (131/128:ℚ) ({5,131}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(128,[127]),(424,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,2,3,11}:Finset ℕ)) (lo:=(2046873/2000000:ℚ)) (hi:=(2046877/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate39 : Gap 137 (137/128:ℚ) ({5,137}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(46,[31]),(132,[61,127]),(285,[127]),(565,[487,547]),(700,[547]),(889,[]),(682,[]),(267,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,7,11,13,39}:Finset ℕ)) (lo:=(2140623/2000000:ℚ)) (hi:=(2140627/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate40 : Gap 139 (139/128:ℚ) ({5,139}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(35,[31]),(128,[61,127]),(141,[127]),(290,[277]),(351,[]),(163,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,2,3,11}:Finset ℕ)) (lo:=(2171873/2000000:ℚ)) (hi:=(2171877/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate41 : Gap 141 (141/128:ℚ) ({3,5,47}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(55,[11,23,31]),(512,[127]),(3977,[751,1033]),(13250,[6007,8191]),(20951,[8191]),(34339,[16381]),(46531,[]),(24187,[16381]),(29661,[]),(7391,[]),(128,[31,127]),(363,[61,127]),(1278,[367,487,751]),(2048,[487,733,751,1951])],
    [(5871,[733,751]),(309739,[131071,137803]),(524288,[137803,524287]),(683637,[524287]),(1164612,[1048573]),(1352365,[]),(707917,[]),(330184,[]),(131072,[131071]),(180196,[]),(3509,[751,1951]),(9173,[1951,6007,8191]),(32768,[6007,8191,15607]),(131072,[15607,131071])],
    [(2510994,[499423,524287]),(9154648,[8806261]),(8806261,[]),(10661507,[8806261]),(9422001,[]),(149624,[]),(90589,[15607,16381]),(193210,[131071]),(296065,[262111]),(333764,[]),(180046,[131071]),(271712,[249727]),(304884,[]),(41007,[])],
    [(12303,[8191]),(21882,[16381]),(26267,[]),(15036,[]),(5010,[]),(3443,[1951]),(4877,[]),(2343,[]),(2048,[751,1471]),(2487,[1471]),(3463,[]),(2048,[]),(1784,[1471]),(2048,[1951])],
    [(2048,[]),(611,[367]),(770,[733,751]),(887,[751]),(1040,[991]),(1197,[]),(883,[]),(149,[]),(128,[61,127]),(141,[127]),(229,[191]),(269,[]),(157,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,17,19,23,31,437658,595255,17834407,18067511}:Finset ℕ)) (lo:=(1101562499999/1000000000000:ℚ)) (hi:=(1101562500001/1000000000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<5 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate42 : Gap 143 (143/128:ℚ) ({5,11,13}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(46,[31,43]),(109,[43,61,103]),(128,[61,103,127]),(177,[103,127]),(248,[127]),(487,[487]),(512,[]),(307,[]),(149,[127]),(245,[]),(189,[]),(128,[103,127]),(128,[127]),(203,[])],
    [(163,[]),(128,[127]),(144,[]),(63,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,21}:Finset ℕ)) (lo:=(2234373/2000000:ℚ)) (hi:=(2234377/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<2 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate43 : Gap 149 (149/128:ℚ) ({5,149}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(32,[7,31]),(320,[127,223]),(662,[223]),(1305,[]),(498,[]),(42,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,33}:Finset ℕ)) (lo:=(2328123/2000000:ℚ)) (hi:=(2328127/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate44 : Gap 151 (151/128:ℚ) ({5,151}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(30,[7]),(155,[127]),(334,[223]),(444,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,15}:Finset ℕ)) (lo:=(2359373/2000000:ℚ)) (hi:=(2359377/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate45 : Gap 157 (157/128:ℚ) ({5,157}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(19,[7]),(86,[31]),(182,[61,127]),(358,[127,223,313]),(599,[223,313,487]),(900,[313,487]),(1404,[487]),(2048,[1783]),(2048,[]),(1170,[]),(787,[487]),(985,[]),(708,[]),(487,[313,487])],
    [(512,[487]),(523,[]),(512,[]),(441,[]),(318,[223,313]),(386,[313]),(456,[]),(364,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,13,23,33,91,115}:Finset ℕ)) (lo:=(2453123/2000000:ℚ)) (hi:=(2453127/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<2 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate46 : Gap 161 (161/128:ℚ) ({5,7,23}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(31,[13,31]),(32,[31]),(61,[61]),(72,[]),(35,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,2,3,5}:Finset ℕ)) (lo:=(2515623/2000000:ℚ)) (hi:=(2515627/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate47 : Gap 163 (163/128:ℚ) ({5,163}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(14,[7]),(48,[13,31]),(142,[31,103,127]),(3054,[991,1303,1663]),(6275,[1303,1663]),(12937,[7927,8191]),(17770,[8191]),(32768,[16381]),(35843,[]),(23412,[16381]),(28504,[]),(9527,[7927,8191]),(11913,[8191]),(20965,[16381])],
    [(24958,[]),(15757,[]),(5010,[1663,3967]),(8192,[3967,8191]),(9691,[7933,8191]),(12168,[8191]),(21561,[16381]),(25806,[]),(16094,[]),(10679,[]),(6346,[]),(4400,[3967]),(5398,[]),(216,[127])],
    [(512,[]),(295,[]),(114,[61]),(128,[127]),(173,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,23,53,79,83,2387,5035,5451,30046}:Finset ℕ)) (lo:=(2546873/2000000:ℚ)) (hi:=(2546877/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<3 at lim
    interval_cases i <;> decide +kernel


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate48 : Gap 169 (169/128:ℚ) ({5,13}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(23,[7]),(50,[31]),(91,[61]),(111,[103]),(128,[127]),(138,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,11}:Finset ℕ)) (lo:=(2640623/2000000:ℚ)) (hi:=(2640627/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate49 : Gap 177 (177/128:ℚ) ({3,5,59}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(18,[7,11]),(36,[11,13,23,31]),(76,[13,31,43]),(255,[43,103,127]),(1197,[1117]),(1117,[]),(431,[127]),(763,[]),(508,[]),(128,[43,61,127]),(187,[61,127]),(300,[127,223]),(512,[223,487]),(533,[487])],
    [(598,[]),(512,[]),(360,[]),(285,[223]),(327,[]),(161,[127]),(239,[223]),(268,[]),(173,[]),(106,[]),(65,[23,31,47]),(120,[31,103]),(221,[61,103,127]),(400,[103,127,367])],
    [(542,[127,367,487]),(1442,[367,487,823]),(2048,[487,733,823,1951]),(3062,[733,823]),(5254,[823]),(10375,[8191]),(14256,[]),(4873,[]),(2529,[823,1951]),(3650,[1951]),(4489,[]),(2906,[]),(2437,[1951]),(2785,[])],
    [(2081,[]),(2046,[823,1471]),(2095,[1471]),(2443,[]),(2048,[]),(1747,[1471]),(1982,[1951]),(2048,[]),(664,[487]),(800,[733]),(926,[823]),(1077,[]),(629,[]),(603,[367,487])],
    [(721,[487]),(846,[733]),(956,[]),(688,[]),(463,[]),(301,[127]),(512,[367]),(512,[]),(352,[]),(128,[127]),(159,[]),(128,[47,61,103,127]),(139,[61,103,127]),(193,[103,127])],
    [(251,[127]),(417,[]),(297,[]),(167,[127]),(249,[]),(201,[]),(128,[103,127]),(152,[127]),(222,[191]),(251,[]),(183,[]),(128,[127]),(164,[]),(141,[])],
    [(84,[]),(49,[31]),(87,[61]),(105,[]),(60,[41,47]),(55,[]),(71,[61]),(82,[]),(29,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,13,17,19,23,119,1222,1311,1595}:Finset ℕ)) (lo:=(2765623/2000000:ℚ)) (hi:=(2765627/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<7 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate50 : Gap 179 (179/128:ℚ) ({5,179}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(9,[3,7]),(128,[23,31,47,127]),(1097,[367]),(2048,[733]),(6039,[]),(512,[127,191,383]),(1210,[191,383,743,761,991]),(3210,[991]),(5391,[]),(1997,[991,1531]),(2048,[1531]),(2322,[]),(2048,[]),(1139,[])],
    [(1132,[991]),(1398,[]),(1427,[]),(650,[]),(512,[]),(193,[127]),(466,[]),(177,[]),(32,[13,31]),(39,[31]),(84,[61]),(108,[103]),(128,[127]),(143,[])],
    [(42,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,13,17,23,29,55,91,102,667}:Finset ℕ)) (lo:=(2796873/2000000:ℚ)) (hi:=(2796877/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<3 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate51 : Gap 189 (189/128:ℚ) ({3,5,7}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(28,[11,13,17,23]),(32,[13,17,23,31]),(40,[17,23,31]),(41,[31]),(69,[43,61,67]),(87,[61,67]),(105,[67,103]),(128,[103,127]),(128,[127]),(161,[]),(140,[]),(120,[]),(103,[103]),(117,[])],
    [(81,[67]),(95,[]),(80,[]),(50,[31,43,47]),(77,[43,47,61]),(93,[47,61]),(116,[61,103]),(128,[103,127]),(128,[127]),(170,[]),(150,[]),(128,[127]),(139,[]),(110,[103])],
    [(123,[]),(92,[61]),(108,[103]),(120,[]),(88,[]),(58,[47]),(68,[]),(57,[]),(58,[43,47]),(67,[47,61]),(78,[61]),(89,[]),(75,[71]),(71,[])],
    [(66,[61]),(74,[]),(32,[31]),(43,[43]),(48,[]),(34,[31]),(49,[41,43,47]),(45,[43]),(51,[]),(56,[47]),(63,[61]),(70,[]),(55,[]),(41,[41])],
    [(41,[]),(32,[17,23,31]),(32,[23,31]),(32,[31]),(50,[]),(40,[]),(33,[31]),(46,[]),(39,[]),(26,[23]),(32,[31]),(35,[]),(32,[31]),(35,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,33}:Finset ℕ)) (lo:=(2953123/2000000:ℚ)) (hi:=(2953127/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<5 at lim
    interval_cases i <;> decide +kernel


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate52 : Gap 191 (191/128:ℚ) ({5,191}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(8,[3,7]),(46,[11,23,31]),(204,[43,127]),(2048,[]),(508,[]),(87,[31]),(186,[61,127]),(373,[127,367]),(631,[367,487]),(804,[487,733]),(1012,[733]),(1222,[]),(931,[]),(753,[])],
    [(448,[]),(327,[]),(106,[47,61]),(128,[61,127]),(160,[127]),(269,[]),(174,[]),(128,[127]),(158,[]),(24,[13]),(32,[31]),(44,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,13,15,23,143,161}:Finset ℕ)) (lo:=(2984373/2000000:ℚ)) (hi:=(2984377/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<2 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate53 : Gap 193 (193/128:ℚ) ({5,193}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(8,[3,7]),(41,[11,23,31]),(133,[31,43,127]),(2048,[991,1543]),(2111,[1543]),(2735,[]),(2048,[]),(512,[127]),(1637,[1543]),(1988,[]),(270,[]),(71,[31]),(141,[61,127]),(227,[127])],
    [(429,[367]),(502,[487]),(512,[]),(229,[]),(89,[47,61]),(128,[61,127]),(128,[127]),(200,[]),(142,[]),(118,[]),(23,[13]),(32,[31]),(41,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,13,19,23,26,29,115,133,957}:Finset ℕ)) (lo:=(3015623/2000000:ℚ)) (hi:=(3015627/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<2 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate54 : Gap 201 (201/128:ℚ) ({3,5,67}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(12,[7,11]),(28,[11,13,23]),(32,[13,31]),(46,[31,43]),(80,[43,61]),(103,[61,103]),(128,[103,127]),(128,[127]),(161,[]),(140,[]),(117,[]),(95,[]),(55,[]),(46,[43])],
    [(53,[]),(32,[23,31]),(34,[31]),(55,[]),(43,[]),(32,[31]),(37,[]),(16,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,21}:Finset ℕ)) (lo:=(3140623/2000000:ℚ)) (hi:=(3140627/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<2 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate55 : Gap 207 (207/128:ℚ) ({3,5,23}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(16,[7,11]),(32,[11,13,17,31]),(34,[13,31]),(50,[31,43,47]),(77,[43,47,61]),(93,[47,61]),(116,[61,103]),(128,[103,127]),(128,[127]),(170,[]),(150,[]),(128,[127]),(139,[]),(110,[103])],
    [(123,[]),(92,[61]),(108,[103]),(120,[]),(88,[]),(58,[47]),(68,[]),(57,[]),(49,[41,43,47]),(45,[43]),(51,[]),(56,[47]),(63,[61]),(70,[])],
    [(55,[]),(33,[17,31]),(32,[31]),(50,[]),(46,[]),(32,[31]),(35,[]),(35,[]),(21,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,33}:Finset ℕ)) (lo:=(3234373/2000000:ℚ)) (hi:=(3234377/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<3 at lim
    interval_cases i <;> decide +kernel


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate56 : Gap 213 (213/128:ℚ) ({3,5,71}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(10,[7]),(22,[11,13]),(32,[13,31]),(32,[31]),(51,[43]),(59,[]),(35,[]),(30,[23]),(32,[31]),(40,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,2,3,5}:Finset ℕ)) (lo:=(3328123/2000000:ℚ)) (hi:=(3328127/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate57 : Gap 217 (217/128:ℚ) ({5,7,31}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(10,[3]),(32,[11,13,23]),(47,[13,43]),(109,[43,61,103]),(128,[61,103,127]),(177,[103,127]),(248,[127]),(487,[487]),(512,[]),(307,[]),(149,[127]),(245,[]),(189,[]),(128,[103,127])],
    [(128,[127]),(203,[]),(163,[]),(128,[127]),(144,[]),(57,[]),(43,[23]),(61,[61]),(72,[]),(35,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,21}:Finset ℕ)) (lo:=(3390623/2000000:ℚ)) (hi:=(3390627/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<2 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate58 : Gap 219 (219/128:ℚ) ({3,5,73}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(10,[7]),(20,[11,13]),(28,[13]),(32,[31]),(43,[43]),(49,[]),(26,[23]),(32,[31]),(35,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,2,3,5}:Finset ℕ)) (lo:=(3421873/2000000:ℚ)) (hi:=(3421877/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate59 : Gap 231 (231/128:ℚ) ({3,5,7,11}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(13,[13]),(15,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,2,3}:Finset ℕ)) (lo:=(3609373/2000000:ℚ)) (hi:=(3609377/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate60 : Gap 237 (237/128:ℚ) ({3,5,79}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(8,[7]),(16,[11,13]),(21,[13]),(27,[]),(20,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,3,5}:Finset ℕ)) (lo:=(3703123/2000000:ℚ)) (hi:=(3703127/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate61 : Gap 243 (243/128:ℚ) ({3,5}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(19,[7,11,17]),(30,[11,13,17,23]),(32,[13,17,23,31]),(38,[17,23,31]),(38,[23,31]),(45,[31,43]),(63,[43,47,61]),(72,[47,61,67]),(82,[61,67]),(92,[67]),(104,[103]),(113,[]),(91,[]),(79,[67])],
    [(88,[]),(79,[]),(71,[61,67]),(78,[67]),(87,[]),(78,[]),(69,[67]),(75,[]),(51,[47]),(56,[]),(52,[43,47]),(57,[47]),(64,[61]),(70,[67])],
    [(76,[]),(57,[]),(43,[31,43]),(57,[43,47,53]),(63,[47,53,61]),(69,[61]),(75,[71]),(71,[]),(53,[]),(67,[]),(62,[61]),(67,[]),(53,[]),(47,[47])],
    [(51,[]),(49,[43,47]),(53,[47,53]),(57,[53]),(53,[]),(53,[]),(52,[]),(32,[23,31]),(34,[31]),(46,[41,43]),(42,[]),(50,[47]),(55,[]),(39,[])],
    [(34,[31]),(44,[41,43]),(41,[]),(47,[47]),(51,[]),(39,[]),(32,[17,23,31]),(32,[23,31]),(33,[31]),(44,[]),(38,[]),(33,[31]),(42,[]),(38,[])],
    [(29,[23]),(32,[31]),(35,[]),(32,[31]),(35,[]),(22,[17]),(21,[]),(17,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7}:Finset ℕ)) (lo:=(3796873/2000000:ℚ)) (hi:=(3796877/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<6 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate62 : Gap 249 (249/128:ℚ) ({3,5,83}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(8,[7]),(14,[11,13]),(18,[13]),(23,[]),(17,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,3}:Finset ℕ)) (lo:=(3890623/2000000:ℚ)) (hi:=(3890627/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate63 : Gap 253 (253/128:ℚ) ({5,11,23}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(8,[3,7]),(21,[7]),(34,[13,31]),(50,[31,43,47]),(77,[43,47,61]),(93,[47,61]),(116,[61,103]),(128,[103,127]),(128,[127]),(170,[]),(150,[]),(128,[127]),(139,[]),(110,[103])],
    [(123,[]),(92,[61]),(108,[103]),(120,[]),(88,[]),(58,[47]),(68,[]),(57,[]),(49,[41,43,47]),(45,[43]),(51,[]),(56,[47]),(63,[61]),(70,[])],
    [(55,[]),(14,[13]),(17,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,33}:Finset ℕ)) (lo:=(3953123/2000000:ℚ)) (hi:=(3953127/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<3 at lim
    interval_cases i <;> decide +kernel


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate64 : Gap 255 (255/128:ℚ) ({3,5,17}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(11,[7,11]),(18,[11,13]),(22,[13,19]),(28,[19]),(32,[31]),(35,[]),(26,[]),(21,[19]),(25,[23]),(28,[]),(12,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,2,3,5}:Finset ℕ)) (lo:=(3984373/2000000:ℚ)) (hi:=(3984377/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate65 : Gap 257 (257/256:ℚ) ({5,257}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(823,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,2,3,7}:Finset ℕ)) (lo:=(4015621/4000000:ℚ)) (hi:=(4015629/4000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate66 : Gap 259 (259/256:ℚ) ({5,7,37}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(512,[127,223]),(2048,[1777]),(2048,[]),(701,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,23,55,69}:Finset ℕ)) (lo:=(4046871/4000000:ℚ)) (hi:=(4046879/4000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate67 : Gap 263 (263/256:ℚ) ({5,263}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(128,[127]),(302,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,2,3,11}:Finset ℕ)) (lo:=(4109371/4000000:ℚ)) (hi:=(4109379/4000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate68 : Gap 269 (269/256:ℚ) ({5,269}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(78,[31]),(336,[61,127]),(3456,[1951]),(6201,[]),(708,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,13,14,15,23,47,253,611}:Finset ℕ)) (lo:=(4203121/4000000:ℚ)) (hi:=(4203129/4000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate69 : Gap 271 (271/256:ℚ) ({5,271}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(61,[31]),(208,[61,127]),(536,[127,487]),(8192,[1951,8191]),(12396,[8191]),(22102,[15607,16381]),(26855,[16381]),(32768,[]),(26585,[]),(9150,[]),(739,[541]),(1122,[]),(512,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,13,17,23,37,221,222,7567,9955}:Finset ℕ)) (lo:=(4234371/4000000:ℚ)) (hi:=(4234379/4000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate70 : Gap 277 (277/256:ℚ) ({5,277}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(37,[31]),(128,[61,127]),(161,[127]),(351,[]),(180,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,2,3,11}:Finset ℕ)) (lo:=(4328121/4000000:ℚ)) (hi:=(4328129/4000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate71 : Gap 281 (281/256:ℚ) ({5,281}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(32,[31]),(107,[61]),(128,[127]),(191,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,3,11}:Finset ℕ)) (lo:=(4390621/4000000:ℚ)) (hi:=(4390629/4000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate72 : Gap 283 (283/256:ℚ) ({5,283}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(32,[31]),(90,[61]),(128,[127]),(156,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,3,11}:Finset ℕ)) (lo:=(4421871/4000000:ℚ)) (hi:=(4421879/4000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate73 : Gap 289 (289/256:ℚ) ({5,17}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(42,[31]),(92,[61,67]),(122,[67]),(128,[127]),(179,[]),(118,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,7,11}:Finset ℕ)) (lo:=(4515621/4000000:ℚ)) (hi:=(4515629/4000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate74 : Gap 291 (291/256:ℚ) ({3,5,97}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(39,[11,23,31]),(128,[31,43,127]),(758,[127,193]),(6807,[991,3967]),(18118,[7927,8191]),(25364,[8191]),(38167,[16381]),(49761,[49663]),(55302,[]),(31301,[16381]),(32768,[]),(8192,[7933,8191]),(8192,[8191]),(10527,[])],
    [(9294,[]),(2048,[991,1543]),(2112,[1543]),(2735,[]),(2048,[]),(327,[127,193]),(680,[193]),(1637,[1543]),(1988,[]),(512,[]),(219,[193]),(270,[]),(65,[31]),(128,[61,127])],
    [(190,[127]),(336,[193]),(429,[367]),(502,[487]),(512,[]),(200,[193]),(229,[]),(83,[47,61]),(117,[61]),(128,[127]),(177,[]),(107,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,17,23,43,71,3182,30459,253897,446165}:Finset ℕ)) (lo:=(4546871/4000000:ℚ)) (hi:=(4546879/4000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<3 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate75 : Gap 293 (293/256:ℚ) ({5,293}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(32,[7,31]),(3645,[1171,3583]),(8192,[2341,3583,8191]),(32768,[8191]),(131072,[131071]),(167858,[]),(16698,[8191]),(32768,[16381,28663]),(47963,[28663]),(66512,[]),(39669,[]),(15132,[]),(4888,[]),(51,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,13,17,23,26,61,181,1309,12489,13115}:Finset ℕ)) (lo:=(1144531249999/1000000000000:ℚ)) (hi:=(1144531250001/1000000000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate76 : Gap 301 (301/256:ℚ) ({5,7,43}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(32,[13,31]),(63,[31]),(128,[61,103,127]),(177,[103,127]),(248,[127]),(487,[487]),(512,[]),(307,[]),(149,[127]),(245,[]),(189,[]),(57,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,21}:Finset ℕ)) (lo:=(4703121/4000000:ℚ)) (hi:=(4703129/4000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate77 : Gap 13 (13/8:ℚ) ({5,7,13}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(8,[3]),(32,[11,23,31]),(46,[31,43]),(109,[43,61,103]),(128,[61,103,127]),(177,[103,127]),(248,[127]),(487,[487]),(512,[]),(307,[]),(149,[127]),(245,[]),(189,[]),(128,[103,127])],
    [(128,[127]),(203,[]),(163,[]),(128,[127]),(144,[]),(63,[]),(32,[31]),(61,[61]),(72,[]),(43,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,21}:Finset ℕ)) (lo:=(1624999999999/1000000000000:ℚ)) (hi:=(1625000000001/1000000000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<2 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate78 : Gap 13 (65/64:ℚ) ({5,13}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(208,[103,127]),(512,[]),(646,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({3,5,7,11}:Finset ℕ)) (lo:=(1015624999999/1000000000000:ℚ)) (hi:=(1015625000001/1000000000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate79 : Gap 7 (35/32:ℚ) ({5,7}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(32,[13,31]),(208,[103,127]),(512,[]),(646,[]),(118,[61]),(128,[127]),(216,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({3,5,7,11}:Finset ℕ)) (lo:=(1093749999999/1000000000000:ℚ)) (hi:=(1093750000001/1000000000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate80 : Gap 13 (13/8:ℚ) ({3,5,13}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(8,[7]),(16,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,2,3}:Finset ℕ)) (lo:=(1624999999999/1000000000000:ℚ)) (hi:=(1625000000001/1000000000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate81 : Gap 5 (25/16:ℚ) ({3,5,13}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(8,[7]),(19,[19]),(25,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,2,3}:Finset ℕ)) (lo:=(1562499999999/1000000000000:ℚ)) (hi:=(1562500000001/1000000000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate82 : Gap 29 (29/16:ℚ) ({5,7,29}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(8,[3]),(20,[11]),(32,[31]),(37,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,2,3}:Finset ℕ)) (lo:=(1812499999999/1000000000000:ℚ)) (hi:=(1812500000001/1000000000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate83 : Gap 39 (39/32:ℚ) ({3,5,7,13}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(32,[11,23,31]),(46,[31,43]),(109,[43,61,103]),(128,[61,103,127]),(177,[103,127]),(248,[127]),(487,[487]),(512,[]),(307,[]),(149,[127]),(245,[]),(189,[]),(128,[103,127]),(128,[127])],
    [(203,[]),(163,[]),(128,[127]),(144,[]),(63,[]),(32,[31]),(61,[61]),(72,[]),(43,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,21}:Finset ℕ)) (lo:=(1218749999999/1000000000000:ℚ)) (hi:=(1218750000001/1000000000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<2 at lim
    interval_cases i <;> decide +kernel


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate84 : Gap 41 (41/32:ℚ) ({5,7,41}:Finset ℕ) := by
  apply (gi _ _ _).2
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(14,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1}:Finset ℕ)) (lo:=(1281249999999/1000000000000:ℚ)) (hi:=(1281250000001/1000000000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel



private theorem use_first {e C i : ℕ} {Q F : Finset ℕ} {x : ℚ}
    (gap : Gap e x F) (eq : (e:ℚ)/(2^(Nat.log 2 e):ℕ)=x)
    (avoids : ∀r∈F,r=5 ∨ r∣e) (ord : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣e)
    (flat : C*(∏q∈Q,(q+1))=2^i*e*(∏q∈Q,q))
    (close : |(∏q∈Q,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000) : False := by
  exact from_side (d:=e) ((gi _ _ _).1 gap) dvd_rfl avoids ord flat (by rwa [eq] at close)

theorem first_window {e C i : ℕ} {Q : Finset ℕ}
    (ord : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣e)
    (flat : C*(∏q∈Q,(q+1))=2^i*e*(∏q∈Q,q))
    (close : |(∏q∈Q,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000) :
    e∉([3,5,7,9,11,15,17,19,21,23,27,31,33,35,37,43,47,51,57,59,63,65,67,69,71,73,77,79,93,97,99,105,111,117,119,123,127,129,131,137,139,141,143,149,151,157,161,163,169,177,179,189,191,193,201,207,213,217,219,231,237,243,249,253,255,257,259,263,269,271,277,281,283,289,291,293,301]:List ℕ) := by
  intro mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact use_first gi (isolate0 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate1 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate2 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate3 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate4 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate5 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate6 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate7 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate8 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate9 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate10 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate11 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate12 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate13 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate14 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate15 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate16 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate17 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate18 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate19 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate20 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate21 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate22 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate23 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate24 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate25 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate26 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate27 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate28 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate29 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate30 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate31 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate32 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate33 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate34 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate35 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate36 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate37 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate38 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate39 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate40 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate41 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate42 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate43 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate44 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate45 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate46 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate47 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate48 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate49 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate50 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate51 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate52 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate53 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate54 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate55 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate56 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate57 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate58 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate59 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate60 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate61 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate62 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate63 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate64 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate65 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate66 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate67 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate68 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate69 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate70 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate71 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate72 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate73 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate74 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate75 gi) (by decide +kernel) (by decide +kernel) ord flat close
  · exact use_first gi (isolate76 gi) (by decide +kernel) (by decide +kernel) ord flat close
variable {Case : ℕ → ℕ → ℕ → Prop}
variable (ci : ∀d s e,Case d s e ↔ ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False)
include ci

theorem rule91x13 : Case 91 9 13 := by
  apply (ci _ _ _).2
  intro L R C D i j ord left right wl wr
  rw [show ((13:ℕ):ℚ)/((2^Nat.log 2 13:ℕ):ℚ)=(13/8:ℚ) by decide +kernel] at wl
  exact from_side (d:=91) ((gi _ _ _).1 (isolate77 gi)) (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule169x13 : Case 169 10 13 := by
  apply (ci _ _ _).2
  intro L R C D i j ord left right wl wr
  rw [show ((5*2^(Nat.log 2 13+1)*(169/13):ℕ):ℚ)/((2^10:ℕ):ℚ)=(65/64:ℚ) by decide +kernel] at wr
  exact from_side (d:=169) ((gi _ _ _).1 (isolate78 gi)) (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_right L h)) right wr

theorem rule175x25 : Case 175 10 25 := by
  apply (ci _ _ _).2
  intro L R C D i j ord left right wl wr
  rw [show ((5*2^(Nat.log 2 25+1)*(175/25):ℕ):ℚ)/((2^10:ℕ):ℚ)=(35/32:ℚ) by decide +kernel] at wr
  exact from_side (d:=175) ((gi _ _ _).1 (isolate79 gi)) (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_right L h)) right wr

theorem rule195x13 : Case 195 10 13 := by
  apply (ci _ _ _).2
  intro L R C D i j ord left right wl wr
  rw [show ((13:ℕ):ℚ)/((2^Nat.log 2 13:ℕ):ℚ)=(13/8:ℚ) by decide +kernel] at wl
  exact from_side (d:=195) ((gi _ _ _).1 (isolate80 gi)) (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule195x39 : Case 195 10 39 := by
  apply (ci _ _ _).2
  intro L R C D i j ord left right wl wr
  rw [show ((5*2^(Nat.log 2 39+1)*(195/39):ℕ):ℚ)/((2^10:ℕ):ℚ)=(25/16:ℚ) by decide +kernel] at wr
  exact from_side (d:=195) ((gi _ _ _).1 (isolate81 gi)) (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_right L h)) right wr

theorem rule203x29 : Case 203 10 29 := by
  apply (ci _ _ _).2
  intro L R C D i j ord left right wl wr
  rw [show ((29:ℕ):ℚ)/((2^Nat.log 2 29:ℕ):ℚ)=(29/16:ℚ) by decide +kernel] at wl
  exact from_side (d:=203) ((gi _ _ _).1 (isolate82 gi)) (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule273x39 : Case 273 11 39 := by
  apply (ci _ _ _).2
  intro L R C D i j ord left right wl wr
  rw [show ((39:ℕ):ℚ)/((2^Nat.log 2 39:ℕ):ℚ)=(39/32:ℚ) by decide +kernel] at wl
  exact from_side (d:=273) ((gi _ _ _).1 (isolate83 gi)) (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule287x41 : Case 287 11 41 := by
  apply (ci _ _ _).2
  intro L R C D i j ord left right wl wr
  rw [show ((41:ℕ):ℚ)/((2^Nat.log 2 41:ℕ):ℚ)=(41/32:ℚ) by decide +kernel] at wl
  exact from_side (d:=287) ((gi _ _ _).1 (isolate84 gi)) (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl


set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
omit gi ci in
private theorem covers : ∀d∈Finset.Icc 1 301,Odd d → ∀e∈d.divisors,1<e → e<d →
    ∀s∈Finset.range 12,5*d<2^s → 2^s<10*d → 2^s*e≤10*d*2^Nat.log 2 e →
      e∈([3,5,7,9,11,15,17,19,21,23,27,31,33,35,37,43,47,51,57,59,63,65,67,69,71,73,77,79,93,97,99,105,111,117,119,123,127,129,131,137,139,141,143,149,151,157,161,163,169,177,179,189,191,193,201,207,213,217,219,231,237,243,249,253,255,257,259,263,269,271,277,281,283,289,291,293,301]:List ℕ) ∨ (d,s,e)∈([(91,9,13),(169,10,13),(175,10,25),(195,10,13),(195,10,39),(203,10,29),(273,11,39),(287,11,41)]:List (ℕ×ℕ×ℕ)) := by decide +kernel

theorem small_param {d s e : ℕ} (small : d≤301) (odd : Odd d)
    (lower : 5*d<2^s) (upper : 2^s<10*d) (ed : e∣d) (one : 1<e) (lt : e<d)
    (disc : 2^s*e≤10*d*2^Nat.log 2 e) : Case d s e := by
  have sl : s<12 := by
    by_contra! h
    have z:=Nat.pow_le_pow_right (by decide : 0<2) h
    omega
  obtain gen|rest:=covers d (mem_Icc.mpr ⟨odd.pos,small⟩) odd e (Nat.mem_divisors.mpr ⟨ed,odd.pos.ne'⟩)
    one lt s (mem_range.mpr sl) lower upper disc
  · apply (ci _ _ _).2
    intro L R C D i j ord left _ wl _
    apply first_window gi (Q:=L) _ left wl gen
    intro q hq
    obtain ⟨pr,n2,n5,nd⟩:=ord q (mem_union_left R hq)
    exact ⟨pr,n2,n5,fun v=>nd (v.trans ed)⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at rest
    rcases rest with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact @rule91x13 _ gi _ ci
    · exact @rule169x13 _ gi _ ci
    · exact @rule175x25 _ gi _ ci
    · exact @rule195x13 _ gi _ ci
    · exact @rule195x39 _ gi _ ci
    · exact @rule203x29 _ gi _ ci
    · exact @rule273x39 _ gi _ ci
    · exact @rule287x41 _ gi _ ci
end
end OMA.AtlasCompact
namespace OMA.ResidualAtlas
open Finset
theorem first_charge {e m l i : ℕ} {Q : Finset ℕ} (idx : m=2*l+1) (big : 50≤l)
    (one : 0<e) (ix : m=i+Nat.log 2 e) (ord : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣e)
    (flat : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈Q,(q+1))=2^i*e*(∏q∈Q,q)) :
    e∉([3, 5, 7, 9, 11, 15, 17, 19, 21, 23, 27, 31, 33, 35, 37, 43, 47, 51, 57, 59, 63, 65, 67, 69, 71, 73, 77, 79, 93, 97, 99, 105, 111, 117, 119, 123, 127, 129, 131, 137, 139, 141, 143, 149, 151, 157, 161, 163, 169, 177, 179, 189, 191, 193, 201, 207, 213, 217, 219, 231, 237, 243, 249, 253, 255, 257, 259, 263, 269, 271, 277, 281, 283, 289, 291, 293, 301]:List ℕ) := by
  exact OMA.AtlasCompact.first_window (Gap:=(fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000)) (fun _ _ _=>Iff.rfl) ord flat
    (OMA.ResidualGaussian.left_window idx big one ix (fun q h=>(ord q h).1) flat)
theorem small_forbidden {d s e : ℕ} (small : d≤301) (odd : Odd d)
    (lower : 5*d<2^s) (upper : 2^s<10*d) (ed : e∣d) (one : 1<e) (lt : e<d)
    (disc : 2^s*e≤10*d*2^Nat.log 2 e) : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) d s e := by
  exact OMA.AtlasCompact.small_param (Gap:=(fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000)) (Case:=(fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False))
    (fun _ _ _=>Iff.rfl) (fun _ _ _=>Iff.rfl) small odd lower upper ed one lt disc
end OMA.ResidualAtlas

/- An odd, nontrivial mod-three source cancels a prime charge on a three-free
shifted-prime component. The prime-divisor-in-a-residue-class lemma used below
is due to @vidinsky in the public Erdős 1052 project. -/
namespace OMA.PairedModThree
open Finset

private theorem exists_prime_mod_three_two : ∀ N : ℕ, N % 3 = 2 → ∃ q : ℕ, q.Prime ∧ q ∣ N ∧ q % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    let q := N.minFac
    have hq : q.Prime := Nat.minFac_prime hN1
    have hqd : q ∣ N := Nat.minFac_dvd N
    by_cases hq3 : q % 3 = 2
    · exact ⟨q, hq, hqd, hq3⟩
    · have hq0 : q % 3 ≠ 0 := by
        intro h0
        have h3q : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
        have h3N : 3 ∣ N := h3q.trans hqd
        omega
      have hq1 : q % 3 = 1 := by omega
      obtain ⟨M, hM⟩ := hqd
      have hMlt : M < N := by
        have hq2 := hq.two_le
        have hNpos : 0 < N := by omega
        nlinarith
      have hM3 : M % 3 = 2 := by
        have hmul : (q * M) % 3 = ((q % 3) * (M % 3)) % 3 := Nat.mul_mod q M 3
        rw [← hM, hN, hq1, one_mul] at hmul
        omega
      obtain ⟨r, hr, hrM, hr3⟩ := ih M hMlt hM3
      exact ⟨r, hr, hrM.trans ⟨q, by rw [hM, mul_comm]⟩, hr3⟩


private theorem supply {C t p q : ℕ} {T : Finset ℕ} (pp : p.Prime)
    (pr : ∀r∈T,r.Prime) (eqn : C*(∏r∈T,(r+1))=2^t*p*(∏r∈T,r))
    (qp : q.Prime) (q2 : q≠2) (dvd : q∣C*(∏r∈T,(r+1))) : q=p ∨ q∈T := by
  rw [eqn] at dvd
  rcases qp.dvd_mul.mp dvd with dp|dt
  · rcases qp.dvd_mul.mp dp with d2|dp
    · exact (q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp (qp.dvd_of_dvd_pow d2))).elim
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq qp pp).mp dp)
  · obtain ⟨r,mem,qr⟩ := (Prime.dvd_finsetProd_iff qp.prime _).mp dt
    exact Or.inr ((Nat.prime_dvd_prime_iff_eq qp (pr r mem)).mp qr ▸ mem)

/-- A three-free component with an odd source equal to two modulo three must
absorb its prime charge in the source itself. The remaining balance is pure. -/
theorem cancel_charge {C t p : ℕ} {T : Finset ℕ} (pp : p.Prime) (p3 : p≠3)
    (pr : ∀r∈T,r.Prime) (eqn : C*(∏r∈T,(r+1))=2^t*p*(∏r∈T,r))
    (oc : Odd C) (res : C%3=2) (no : 3∉T) :
    p%3=2 ∧ ∃D,C=p*D ∧ D*(∏r∈T,(r+1))=2^t*(∏r∈T,r) := by
  obtain ⟨q,qp,qc,qm⟩ := exists_prime_mod_three_two C res
  have q2 : q≠2 := by
    intro h
    subst q
    obtain ⟨u,hu⟩ := oc
    omega
  have qp' : q=p := by
    rcases supply pp pr eqn qp q2 (qc.mul_right _) with same|member
    · exact same
    · have three : 3∣q+1 := by omega
      have d := (three.trans (Finset.dvd_prod_of_mem (fun r=>r+1) member)).mul_left C
      exact (no ((supply pp pr eqn (by decide) (by decide) d).resolve_left p3.symm)).elim
  subst q
  obtain ⟨D,hd⟩ := qc
  refine ⟨qm,D,hd,Nat.eq_of_mul_eq_mul_left pp.pos ?_⟩
  calc
    p*(D*∏r∈T,(r+1))=C*(∏r∈T,(r+1)) := by rw [hd]; ac_rfl
    _=2^t*p*(∏r∈T,r) := eqn
    _=p*(2^t*(∏r∈T,r)) := by ac_rfl

/-- Disjoint sources both equal to two modulo three force the common prime
charge into one of them, with the same residue. -/
theorem disjoint_sources {C D i j p : ℕ} {T S : Finset ℕ} (pp : p.Prime) (p3 : p≠3)
    (prT : ∀r∈T,r.Prime) (prS : ∀r∈S,r.Prime) (dis : Disjoint T S)
    (left : C*(∏r∈T,(r+1))=2^i*p*(∏r∈T,r))
    (right : D*(∏r∈S,(r+1))=2^j*p*(∏r∈S,r))
    (oc : Odd C) (od : Odd D) (cm : C%3=2) (dm : D%3=2) :
    p%3=2 ∧ (p∣C ∨ p∣D) := by
  by_cases ht : 3∈T
  · obtain ⟨h,d,e,_⟩ := cancel_charge pp p3 prS right od dm (Finset.disjoint_left.mp dis ht)
    exact ⟨h,Or.inr ⟨d,e⟩⟩
  · obtain ⟨h,d,e,_⟩ := cancel_charge pp p3 prT left oc cm ht
    exact ⟨h,Or.inl ⟨d,e⟩⟩

end OMA.PairedModThree

/- Congruence restrictions on a squared-prime allocation between the two
twisted Gaussian factors, when the odd index is five or seven modulo eight. -/
namespace OMA.GaussianModThree
open Finset Erdos1052.AurifeuilleTower

private theorem pow15 {n r : ℕ} (hr : n%4=r) : (2:ℕ)^n%15=2^r%15 := by
  have a : n=4*(n/4)+r := by omega
  calc
    (2:ℕ)^n%15=2^(4*(n/4)+r)%15 := by rw [←a]
    _=2^r%15 := by
      rw [pow_add,pow_mul]
      have h := ((show (2:ℕ)^4 ≡ 1 [MOD 15] by decide).pow (n/4)).mul_right (2^r)
      simpa [Nat.ModEq] using h

/-- The factor divisible by five is ten modulo fifteen. The other conjugate
is two modulo three. These signs are fixed by the index modulo eight. -/
theorem residues {m l : ℕ} (idx : m=2*l+1) (res : m%8=5 ∨ m%8=7) :
    (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)%3=2 ∧
    ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)%3=2 := by
  let F:=(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)
  let G:=(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)
  change F%3=2 ∧ (G/5)%3=2
  have gs:=other_factor_dvd (n:=1) (k:=m) (show Odd m from ⟨l,idx⟩)
  change 5∣(((⟨1,1⟩ : GaussianInt)^(1*m)+1).norm.natAbs) at gs
  rw [one_mul] at gs
  change 5∣G at gs
  have dev : (F+2^(l+1)=2^m+1 ∧ G=2^m+1+2^(l+1)) ∨
      (G+2^(l+1)=2^m+1 ∧ F=2^m+1+2^(l+1)) := opposite_deviations idx
  rcases res with hm|hm
  · have x:=pow15 (n:=m) (r:=1) (by omega)
    have y:=pow15 (n:=l+1) (r:=3) (by omega)
    norm_num at x y
    rcases dev with ⟨h,k⟩|⟨h,k⟩ <;> omega
  · have x:=pow15 (n:=m) (r:=3) (by omega)
    have y:=pow15 (n:=l+1) (r:=0) (by omega)
    norm_num at x y
    rcases dev with ⟨h,k⟩|⟨h,k⟩ <;> omega

/-- When both Gaussian components have prime charge p other than three,
a five- or seven-mod-eight odd index forces p to divide the binary source
and forces p to be five modulo twelve. -/
theorem square_charge {m l i j p : ℕ} {T S : Finset ℕ} (idx : m=2*l+1) (res : m%8=5 ∨ m%8=7)
    (pp : p.Prime) (p3 : p≠3) (prT : ∀q∈T,q.Prime) (prS : ∀q∈S,q.Prime) (dis : Disjoint T S)
    (left : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈T,(q+1))=2^i*p*(∏q∈T,q))
    (right : ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*(∏q∈S,(q+1))=2^j*p*(∏q∈S,q)) :
    p%12=5 ∧ p∣4^m+1 := by
  let F:=(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)
  let G:=(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)
  have oddm : Odd m:=⟨l,idx⟩
  have g5:=other_factor_dvd (n:=1) (k:=m) oddm
  change 5∣(((⟨1,1⟩ : GaussianInt)^(1*m)+1).norm.natAbs) at g5
  rw [one_mul] at g5
  change 5∣G at g5
  have product : F*G=4^m+1 := factor_pair oddm
  have fd : F∣4^m+1 := product ▸ dvd_mul_right F G
  have gd : G/5∣4^m+1 := by
    rw [←product]
    exact (Nat.div_dvd_of_dvd g5).trans (dvd_mul_left ..)
  have ev : 2∣(4:ℕ)^m := (by decide : 2∣4).trans (dvd_pow_self _ (by omega))
  have ob : Odd (4^m+1) := Nat.odd_iff.mpr (by omega)
  obtain ⟨fm,gm⟩:=residues idx res
  obtain ⟨res3,hit⟩:=OMA.PairedModThree.disjoint_sources pp p3 prT prS dis left right (ob.of_dvd_nat fd) (ob.of_dvd_nat gd) fm gm
  have dv : p∣4^m+1 := hit.elim (fun h=>h.trans fd) (fun h=>h.trans gd)
  have p2 : p≠2 := by rintro rfl; omega
  have po:=Nat.odd_iff.mp (pp.odd_of_ne_two p2)
  have hdiv : p∣(2^m)^2+1 := by
    rwa [←pow_mul,mul_comm m 2,pow_mul]
  let : Fact p.Prime := ⟨pp⟩
  have modr : p%4≠3 := ZMod.mod_four_ne_three_of_sq_eq_neg_one (p:=p) (y:=((2^m:ℕ):ZMod p)) (by
    have h:=(ZMod.natCast_eq_zero_iff _ _).mpr hdiv
    push_cast at h ⊢
    linear_combination h)
  exact ⟨by omega,dv⟩

/-- In a large normalized Gaussian balance of odd prime-square charge, the
residue restriction on the index forces one explicit congruence and binary
divisibility. The exceptional prime three is (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) by dyadic spacing. -/
theorem canonical_square {m l s p : ℕ} {P : Finset ℕ} (idx : m=2*l+1) (lg : 30≤l)
    (pp : p.Prime) (p2 : p≠2) (span : 32*(p^2)^2≤2^l) (sk : s≤2*m+1) (gx : 5*p^2<2^s)
    (ord : ∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣p^2)
    (flat : ((4^m+1)/5)*2^s*(∏q∈P,(q+1))=2^(2*m+1)*p^2*(∏q∈P,q))
    (res : m%8=5 ∨ m%8=7) : p%12=5 ∧ p∣4^m+1 := by
  obtain ⟨T,sub,e,i,ed,one,lt,ix,disc,left,right⟩:=OMA.ResidualGaussian.proper idx lg
    ((pp.odd_of_ne_two p2).pow : Odd (p^2)) span sk gx ord flat
  have ep : e=p := by
    obtain ⟨z,le,ez⟩:=(Nat.dvd_prime_pow pp).mp ed
    interval_cases z
    · simp [ez] at one
    · simpa using ez
    · omega
  subst e
  have div : p^2/p=p := by simp [pow_two,pp.ne_zero]
  rw [div] at right
  have p3 : p≠3 := by
    rintro rfl
    have ds : 2^s*3≤180 := disc.trans (by decide +kernel)
    by_cases h : s≤5
    · have small:=Nat.pow_le_pow_right (by decide : 0<2) h
      omega
    · have large:=Nat.pow_le_pow_right (by decide : 0<2) (show 6 ≤ s by omega)
      omega
  exact square_charge idx res pp p3 (fun q m=>(ord q (sub m)).1)
    (fun q m=>(ord q (sdiff_subset m)).1) (Finset.disjoint_left.mpr (fun _ h k=>(mem_sdiff.mp k).2 h)) left right

end OMA.GaussianModThree

/- Consequences of a fixed charge, before the original binary exponent is chosen. -/
namespace OMA.ResidualGaussian
open Finset

theorem restrictions {m l s d e i : ℕ} {L R : Finset ℕ}
    (idx : m=2*l+1) (big : 50≤l) (span : 32*d^2≤2^l) (od : Odd d)
    (gx : 5*d<2^s) (ux : 2^s<10*d) (ed : e∣d) (one : 1<e) (lt : e<d)
    (ix : m=i+Nat.log 2 e) (disc : 2^s*e≤10*d*2^Nat.log 2 e) (dis : Disjoint L R)
    (ord : ∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d)
    (left : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q))
    (right : ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*(∏q∈R,(q+1))=
      2^(2*m+1-s-i)*(d/e)*(∏q∈R,q)) :
    301<d ∧ e∉([3, 5, 7, 9, 11, 15, 17, 19, 21, 23, 27, 31, 33, 35, 37, 43, 47, 51, 57, 59, 63, 65, 67, 69, 71, 73, 77, 79, 93, 97, 99, 105, 111, 117, 119, 123, 127, 129, 131, 137, 139, 141, 143, 149, 151, 157, 161, 163, 169, 177, 179, 189, 191, 193, 201, 207, 213, 217, 219, 231, 237, 243, 249, 253, 255, 257, 259, 263, 269, 271, 277, 281, 283, 289, 291, 293, 301] : List ℕ) ∧
      (∀p,p.Prime → 100000≤p → d=p^2 → 3∈L∪R) ∧
      (∀p,p.Prime → d=p^2 → (m%8=5 ∨ m%8=7) → p%12=5 ∧ p∣4^m+1) := by
  have cap : 10*d≤32*d^2 := by nlinarith only [Nat.le_mul_self d]
  have sl : s≤l := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (ux.le.trans (cap.trans span))
  have sk : s+i≤2*m+1 := by omega
  have aboveCut : 301<d := by
    by_contra! sm
    exact OMA.ResidualAtlas.windows idx big sk ed (by omega) gx ix ord left right
      (OMA.ResidualAtlas.small_forbidden sm od gx ux ed one lt disc)
  refine ⟨aboveCut,?_,?_,?_⟩
  · apply OMA.ResidualAtlas.first_charge idx big (by omega) ix _ left
    intro q h
    obtain ⟨qp,n2,n5,nd⟩:=ord q (mem_union_left R h)
    exact ⟨qp,n2,n5,fun dv=>nd (dv.trans ed)⟩
  · intro p pp sz dp
    subst d
    exact prime_square_three pp sz idx big sk gx ed one lt ix disc dis ord left right
  · intro p pp dp res
    subst d
    have p3 : p≠3 := by rintro rfl; omega
    have ep : e=p := by
      obtain ⟨v,v2,ev⟩:=(Nat.dvd_prime_pow pp).mp ed
      interval_cases v <;> simp_all
    subst e
    rw [show p^2/p=p by rw [pow_two,Nat.mul_div_cancel _ pp.pos]] at right
    exact OMA.GaussianModThree.square_charge idx res pp p3 (fun q h=>(ord q (mem_union_left R h)).1)
      (fun q h=>(ord q (mem_union_right L h)).1) dis left right

theorem fixed_cutoffs {c U : ℕ} (oc : Odd c) (cu : c≤U) :
    ∃T : Finset ℕ, (∀q∈T,q.Prime ∧ q≠2 ∧ ¬q∣c ∧ (q∣5*U ∨ ∃r∈T,q<r ∧ q∣r+1)) ∧
    (let N:=U*(∏q∈T,(q+1)); let D:=c*(∏q∈T,q); let s:=(N/N.gcd D).factorization 2
     let d:=(D/N.gcd D)/5; let cut:=max 50 (Nat.clog 2 (32*d^2))
     ∀m l (P : Finset ℕ), m=2*l+1 → (∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣c) →
       (4^m+1)*U*(∏q∈P,(q+1))=2^(2*m+1)*c*(∏q∈P,q) →
       (d≤301 → 2*m≤198) ∧
       ((∀e,e∣d → 1<e → e<d → 2^s*e≤10*d*2^Nat.log 2 e → e∈([3, 5, 7, 9, 11, 15, 17, 19, 21, 23, 27, 31, 33, 35, 37, 43, 47, 51, 57, 59, 63, 65, 67, 69, 71, 73, 77, 79, 93, 97, 99, 105, 111, 117, 119, 123, 127, 129, 131, 137, 139, 141, 143, 149, 151, 157, 161, 163, 169, 177, 179, 189, 191, 193, 201, 207, 213, 217, 219, 231, 237, 243, 249, 253, 255, 257, 259, 263, 269, 271, 277, 281, 283, 289, 291, 293, 301] : List ℕ)) →
          2*m≤4*cut-2) ∧
       (∀p,p.Prime → 100000≤p → d=p^2 → (3∣c ∨ ¬5∣c ∨ 3∣U) → 2*m≤4*cut-2)) := by
  obtain ⟨T,ct,model⟩:=fixed_model_three oc cu
  refine ⟨T,ct,?_⟩
  intro N D s d cut m l P idx pr flat
  have test (big : 50≤l) (span : 32*d^2≤2^l) :
      301<d ∧ (∃e,e∣d ∧ 1<e ∧ e<d ∧ 2^s*e≤10*d*2^Nat.log 2 e ∧ e∉([3, 5, 7, 9, 11, 15, 17, 19, 21, 23, 27, 31, 33, 35, 37, 43, 47, 51, 57, 59, 63, 65, 67, 69, 71, 73, 77, 79, 93, 97, 99, 105, 111, 117, 119, 123, 127, 129, 131, 137, 139, 141, 143, 149, 151, 157, 161, 163, 169, 177, 179, 189, 191, 193, 201, 207, 213, 217, 219, 231, 237, 243, 249, 253, 255, 257, 259, 263, 269, 271, 277, 281, 283, 289, 291, 293, 301] : List ℕ)) ∧
      (∀p,p.Prime → 100000≤p → d=p^2 → 5∣c ∧ ¬3∣c ∧ ¬3∣U) := by
    obtain ⟨od,_,gx,ux,_,L,R,e,i,dis,ord,ed,one,lt,ix,disc,left,right⟩:=
      model m l P idx ⟨by omega,span⟩ pr flat
    obtain ⟨aboveCut,nmem,three,_⟩:=restrictions idx big span od gx ux ed one lt ix disc dis
      (fun q h=>(ord q h).2.2) left right
    exact ⟨aboveCut,⟨e,ed,one,lt,disc,nmem⟩,fun p pp sz eq=>(ord 3 (three p pp sz eq)).1 rfl⟩
  have late (h : 4*cut-2<2*m) : 50≤l ∧ 32*d^2≤2^l := by
    have lim : cut≤l := by omega
    refine ⟨(le_max_left ..).trans lim,(Nat.le_pow_clog (by decide : 1<2) _).trans ?_⟩
    apply Nat.pow_le_pow_right (by decide)
    exact (le_max_right ..).trans lim
  refine ⟨?_,?_,?_⟩
  · intro sm
    by_contra! high
    have big : 50≤l := by omega
    have span : 32*d^2≤2^l := calc
      32*d^2 ≤ 32*301^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left sm 2)
      _ ≤ 2^50 := by decide
      _ ≤ 2^l := Nat.pow_le_pow_right (by decide) big
    exact (not_lt_of_ge sm) (test big span).1
  · intro empty
    by_contra! high
    obtain ⟨big,span⟩:=late high
    obtain ⟨e,ed,one,lt,ineq,no⟩:=(test big span).2.1
    exact no (empty e ed one lt ineq)
  · intro p pp sz eq special
    by_contra! high
    obtain ⟨big,span⟩:=late high
    obtain ⟨five,n3,nU⟩:=(test big span).2.2 p pp sz eq
    exact special.elim n3 (fun h=>h.elim (fun n=>n five) nU)

end OMA.ResidualGaussian



/- Two explicit windows for the abundances of complementary Gaussian subforests. -/
namespace OMA.ResidualGaussian
open Finset Erdos1052.AurifeuilleTower

theorem margins20 {m l : ℕ} (idx : m=2*l+1) (big : 80≤l) :
    (999999999999999999999*2^m≤1000000000000000000000*(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs) ∧ 1000000000000000000000*(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)≤1000000000000000000001*2^m) ∧
    (999999999999999999999*2^m≤1000000000000000000000*(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs) ∧ 1000000000000000000000*(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)≤1000000000000000000001*2^m) := by
  have size := Nat.pow_le_pow_right (by decide : 0<2) big
  have split : (2:ℕ)^m=2^(l+1)*2^l := by rw [←pow_add]; congr 1; omega
  have grow := Nat.mul_le_mul_left (2^(l+1)) size
  rw [←split] at grow
  norm_num at grow
  have pos := Nat.one_le_pow (l+1) 2 (by decide)
  rcases opposite_deviations idx with ⟨f,g⟩|⟨g,f⟩ <;> omega

theorem window20 {C X k b : ℕ} {S : Finset ℕ} (pr : ∀p∈S,p.Prime)
    (hc : 0<C) (hk : 0<k) (small : b≤2*k)
    (lower : 999999999999999999999*X≤1000000000000000000000*C) (upper : 1000000000000000000000*C≤1000000000000000000001*X)
    (eq : k*C*(∏q∈S,(q+1))=b*X*(∏q∈S,q)) :
    |(∏q∈S,(1+1/(q:ℚ)))-(b:ℚ)/k|≤1/100000000000000000000 := by
  have c : (0:ℚ)<C := by exact_mod_cast hc
  have k0 : (0:ℚ)<k := by exact_mod_cast hk
  have Z : (0:ℚ)<(∏q∈S,q : ℕ) := by exact_mod_cast Finset.prod_pos (fun q h=>(pr q h).pos)
  have l : 999999999999999999999*(X:ℚ)≤1000000000000000000000*C := by exact_mod_cast lower
  have u : 1000000000000000000000*(C:ℚ)≤1000000000000000000001*X := by exact_mod_cast upper
  have s : (b:ℚ)≤2*k := by exact_mod_cast small
  have h : (k:ℚ)*C*(∏q∈S,(q+1) : ℕ)=b*X*((∏q∈S,q : ℕ):ℚ) := by exact_mod_cast eq
  rw [OMA.LayerBudget.abundance pr]
  have ratio : ((∏q∈S,(q+1) : ℕ):ℚ)/(∏q∈S,q : ℕ)=((b:ℚ)*X)/(k*C) := by
    rw [div_eq_div_iff Z.ne' (mul_pos k0 c).ne']; linear_combination h
  rw [ratio,abs_le]
  have ll := mul_nonneg (show 0≤(b:ℚ) by positivity) (sub_nonneg.mpr l)
  have uu := mul_nonneg (show 0≤(b:ℚ) by positivity) (sub_nonneg.mpr u)
  have ss := mul_nonneg (sub_nonneg.mpr s) c.le
  constructor <;> field_simp <;> nlinarith only [ll,uu,ss,c,k0,mul_pos k0 c]


theorem left_window20 {m l i e : ℕ} (idx : m=2*l+1) (large : 80≤l)
    (_ep : 0<e) (ix : m=i+Nat.log 2 e) {L : Finset ℕ} (pr : ∀q∈L,q.Prime)
    (eq : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q)) :
    |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/100000000000000000000 := by
  let F:=(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)
  obtain ⟨lo,hi⟩:=(margins20 idx large).1
  change 999999999999999999999*2^m≤1000000000000000000000*F at lo
  have fp : 0<F := by have:=Nat.two_pow_pos m; omega
  have limit : e≤2*(2:ℕ)^(Nat.log 2 e) := by
    have z:=Nat.lt_pow_succ_log_self (by decide : 1<2) e
    rw [pow_succ] at z
    omega
  apply window20 (k:=2^Nat.log 2 e) (b:=e) pr fp (by positivity) limit lo hi
  change F*(∏q∈L,(q+1))=_ at eq
  rw [show (2:ℕ)^m=2^i*2^Nat.log 2 e by rw [←pow_add,←ix]]
  linear_combination (2^Nat.log 2 e)*eq

theorem right_window20 {m l i d e s : ℕ} (idx : m=2*l+1) (large : 80≤l)
    (ix : m=i+Nat.log 2 e) (sk : s+i≤2*m+1)
    (limit : 5*2^(Nat.log 2 e+1)*(d/e)≤2*2^s)
    {R : Finset ℕ} (pr : ∀q∈R,q.Prime)
    (eq : ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*(∏q∈R,(q+1))=2^(2*m+1-s-i)*(d/e)*(∏q∈R,q)) :
    |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/100000000000000000000 := by
  let G:=(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)
  have om : Odd m:=⟨l,idx⟩
  have gs:=other_factor_dvd (n:=1) (k:=m) om
  change 5∣(((⟨1,1⟩ : GaussianInt)^(1*m)+1).norm.natAbs) at gs
  rw [one_mul] at gs
  have g : G=5*(G/5) := (Nat.mul_div_cancel' gs).symm
  obtain ⟨lo,hi⟩:=(margins20 idx large).2
  change 999999999999999999999*2^m≤1000000000000000000000*G at lo
  have gp : 0<G := by have:=Nat.two_pow_pos m; omega
  apply window20 (k:=2^s) (b:=5*2^(Nat.log 2 e+1)*(d/e)) pr gp (by positivity) limit lo hi
  change (G/5)*(∏q∈R,(q+1))=_ at eq
  have shift : (2:ℕ)^s*2^(2*m+1-s-i)=2^m*2^(Nat.log 2 e+1) := by
    rw [←pow_add,←pow_add]; congr 1; omega
  calc _ = 5*2^s*((G/5)*(∏q∈R,(q+1))) := by
              conv_lhs => rw [g]
              ring
       _ = (2^s*2^(2*m+1-s-i))*(5*(d/e)*(∏q∈R,q)) := by rw [eq]; ring
       _ = _ := by rw [shift]; ring

end OMA.ResidualGaussian

/- Every charged ordinary forest contains a pure subforest with an explicit cost for each core prime. -/
namespace OMA.ResidualGaussian
open Finset

theorem general_tail {c C t : ℕ} {P : Finset ℕ} (oc : Odd c)
    (ord : ∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (flat : C*(∏q∈P,(q+1))=2^t*c*(∏q∈P,q)) :
    ∃Q⊆P, (∃K,K*(∏q∈Q,(q+1))=2^t*(∏q∈Q,q)) ∧
    (∏q∈P,(1+1/(q:ℚ)))≤(∏q∈Q,(1+1/(q:ℚ)))*
        ∏r∈c.primeFactors,((r:ℚ)/(r-1:ℚ))^(c.factorization r) := by
  obtain ⟨Q,sub,closed,_,_,cost⟩:=OMA.CoreTailSplit.split oc.pos ord flat
  refine ⟨Q,sub,?_,cost⟩
  let W:=∏q∈Q,(q+1)
  have avoid {r : ℕ} (rp : r.Prime) (r2 : r≠2) (outside : r∉Q) : ¬r∣W := by
    intro dv
    obtain ⟨q,qm,h⟩:=(rp.prime.dvd_finsetProd_iff _).mp dv
    exact outside (closed q qm r rp r2 h)
  have cW : c.Coprime W := Nat.coprime_of_dvd (fun r rp rc=>avoid rp
    (fun eq=>Nat.not_even_iff_odd.mpr oc ((even_iff_two_dvd).2 (eq ▸ rc)))
    (fun mem=>(ord r (sub mem)).2.2 rc))
  have cop : W.Coprime (c*(∏q∈P\Q,q)) := cW.symm.mul_right (Nat.Coprime.prod_right (fun r h=>
    ((ord r (mem_sdiff.mp h).1).1.coprime_iff_not_dvd.mpr (avoid (ord r (mem_sdiff.mp h).1).1
      (ord r (mem_sdiff.mp h).1).2.1 (mem_sdiff.mp h).2)).symm))
  have dvd : W∣(2^t*(∏q∈Q,q))*(c*(∏q∈P\Q,q)) := by
    have eq : (2^t*(∏q∈Q,q))*(c*(∏q∈P\Q,q))=2^t*c*(∏q∈P,q) := by
      rw [←prod_sdiff sub (f:=fun q:ℕ=>q)]
      ring
    rw [eq,←flat]
    exact dvd_mul_of_dvd_right (prod_dvd_prod_of_subset Q P (fun q:ℕ=>q+1) sub) _
  obtain ⟨K,dK⟩:=cop.dvd_of_dvd_mul_right dvd
  exact ⟨K,by simpa only [W,mul_comm] using dK.symm⟩

end OMA.ResidualGaussian

/- A pair of comparable odd charges has nearly the same two Gaussian scales as an equal split. -/
namespace OMA.ResidualGaussian

theorem neighboring_scale {e f s : ℕ} (ep : 0<e)
    (near1 : 999999999999999999*e≤1000000000000000000*f)
    (near2 : 1000000000000000000*f≤1000000000000000001*e)
    (gap : 5*(e*f)<2^s) (disc : 2^s*e≤10*(e*f)*2^Nat.log 2 e) :
    ∃t:ℚ,(t=5/4 ∨ t=5/8) ∧
      |((5*2^(Nat.log 2 e+1)*f:ℕ):ℚ)/(2^s:ℕ)-t*((e:ℚ)/(2^(Nat.log 2 e):ℕ))|≤1/100000000000000000 := by
  let k:=Nat.log 2 e
  let u:ℕ:=2^k
  have pos : 0<u := by dsimp [u]; positivity
  have lo : u≤e := Nat.pow_log_le_self _ ep.ne'
  have hi : e<2*u := by simpa only [k,u,pow_succ,mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1<2) e
  have pow (n : ℕ) : (2:ℕ)^(k+k+n)=u*u*2^n := by simp only [u,pow_add]
  have ux : 2^s≤10*f*u := Nat.le_of_mul_le_mul_right (show 2^s*e≤10*f*u*e by
    simpa only [mul_assoc,mul_left_comm,mul_comm,k,u] using disc) ep
  have lower : k+k+2<s := by
    by_contra! ne
    have z:=Nat.pow_le_pow_right (by decide : 0<2) ne
    rw [pow] at z
    have near:=Nat.mul_le_mul_right e near1
    nlinarith only [z,gap,near,Nat.mul_self_le_mul_self lo]
  have upper : s<k+k+5 := by
    by_contra! ne
    have z:=Nat.pow_le_pow_right (by decide : 0<2) ne
    rw [pow] at z
    have a:=Nat.mul_le_mul_right u near2
    have b:=Nat.mul_lt_mul_of_pos_right hi pos
    nlinarith only [z,ux,a,b]
  have cases : s=k+k+3 ∨ s=k+k+4 := by omega
  have h1 : (999999999999999999:ℚ)*e≤1000000000000000000*f := by exact_mod_cast near1
  have h2 : (1000000000000000000:ℚ)*f≤1000000000000000001*e := by exact_mod_cast near2
  have hu : (0:ℚ)<u := by exact_mod_cast pos
  have he : (e:ℚ)<2*u := by exact_mod_cast hi
  have close : |(f:ℚ)/(u:ℚ)-(e:ℚ)/(u:ℚ)| ≤ 1/500000000000000000 := by
    rw [←sub_div,abs_div,abs_of_pos hu,div_le_iff₀ hu,abs_le]
    constructor <;> linarith
  have ratio (n : ℕ) (t : ℚ) (eq : t*(2:ℚ)^n=10) :
      ((5*2^(k+1)*f:ℕ):ℚ)/((2^(k+k+n):ℕ):ℚ)=t*((f:ℚ)/(u:ℚ)) := by
    rw [pow,pow_succ]
    change ((5*(u*2)*f:ℕ):ℚ)/((u*u*2^n:ℕ):ℚ)=_
    push_cast
    field_simp
    nlinarith only [congrArg (fun x:ℚ=>x*(u:ℚ)*(u:ℚ)*(f:ℚ)) eq,
      congrArg (fun x:ℚ=>x*(u:ℚ)*(f:ℚ)) eq,congrArg (fun x:ℚ=>x*(f:ℚ)) eq]
  obtain ⟨a,b⟩:=abs_le.mp close
  rcases cases with rfl|rfl
  · refine ⟨5/4,Or.inl rfl,?_⟩
    rw [ratio 3 (5/4) (by norm_num),abs_le]
    constructor <;> linarith
  · refine ⟨5/8,Or.inr rfl,?_⟩
    rw [ratio 4 (5/8) (by norm_num),abs_le]
    constructor <;> linarith

end OMA.ResidualGaussian

/- A gap for two disjoint pure-forest ratios excludes equal charges with small total forest cost. -/
namespace OMA.ResidualGaussian
open Finset OMA.GaussianPair

private theorem rough_floor {S P : Finset ℕ} (incl : S⊆P) : (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) S ≤ (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) P := by
  apply Finset.prod_le_prod_of_subset_of_one_le incl
  · intro q _; positivity
  · intro q _ _; exact le_add_of_nonneg_right (by positivity)

private theorem rough_window {x a b aa bb t : ℚ}
    (left : |a-x|≤1/100000000000000000000) (right : |b-t*x|≤2/100000000000000000)
    (one : 1≤aa) (a0 : aa≤a) (b0 : bb≤b)
    (ua : a≤aa*(50000000000000001/50000000000000000))
    (ub : b≤bb*(50000000000000001/50000000000000000)) (scale : t=5/4 ∨ t=5/8) :
    (t-1/1000000000000000)*aa≤bb ∧ bb≤(t+1/1000000000000000)*aa := by
  obtain ⟨l1,l2⟩:=abs_le.mp left
  obtain ⟨r1,r2⟩:=abs_le.mp right
  rcases scale with rfl|rfl <;> constructor <;> linarith

theorem near_charge_obstruction
    (gap_pair : ∀{L R : Finset ℕ} {U V b h : ℕ},Disjoint L R →
      (∀q∈L,q.Prime ∧ q≠2 ∧ q≠5) → (∀q∈R,q.Prime ∧ q≠2 ∧ q≠5) →
      U*(∏q∈L,(q+1))=2^b*(∏q∈L,q) → V*(∏q∈R,(q+1))=2^h*(∏q∈R,q) →
      ∀t:ℚ,(t=5/4 ∨ t=5/8) → (t-1/1000000000000000)*(fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) L ≤ (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) R →
        (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) R ≤ (t+1/1000000000000000)*(fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) L → False)
    {d e m l s i : ℕ} {L R : Finset ℕ} (oe : Odd e) (ofr : Odd (d/e)) (ed : e∣d)
    (cost : (∏r∈e.primeFactors,((r:ℚ)/(r-1:ℚ))^(e.factorization r))≤50000000000000001/50000000000000000)
    (costR : (∏r∈(d/e).primeFactors,((r:ℚ)/(r-1:ℚ))^((d/e).factorization r))≤50000000000000001/50000000000000000)
    (idx : m=2*l+1) (big : 80≤l) (room : s+i≤2*m+1) (gap : 5*d<2^s)
    (ix : m=i+Nat.log 2 e) (target : ∃t:ℚ,(t=5/4 ∨ t=5/8) ∧
      |((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)-t*((e:ℚ)/(2^(Nat.log 2 e):ℕ))|≤1/100000000000000000) (dis : Disjoint L R)
    (ord : ∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d)
    (left : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q))
    (right : ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*(∏q∈R,(q+1))=
      2^(2*m+1-s-i)*(d/e)*(∏q∈R,q)) : False := by
  have ep:=oe.pos
  have qr : d/e∣d := ⟨e,(Nat.div_mul_cancel ed).symm⟩
  have pr {z : ℕ} (zd : z∣d) (q : ℕ) (h : q∈L∪R) : q.Prime ∧ q≠2 ∧ ¬q∣z :=
    ⟨(ord q h).1,(ord q h).2.1,fun v=>(ord q h).2.2.2 (v.trans zd)⟩
  obtain ⟨A,as,⟨K,ak⟩,au⟩:=general_tail oe (fun q h=>pr ed q (mem_union_left R h)) left
  obtain ⟨B,bs,⟨J,bj⟩,bu⟩:=general_tail ofr (fun q h=>pr qr q (mem_union_right L h)) right
  obtain ⟨t,sc,delta⟩:=target
  have wl:=left_window20 idx big ep ix (fun q h=>(ord q (mem_union_left R h)).1) left
  have rlim : 5*2^(Nat.log 2 e+1)*(d/e)≤2*2^s := by
    have il:=Nat.mul_le_mul_right (d/e) (Nat.pow_log_le_self 2 ep.ne')
    rw [Nat.mul_div_cancel' ed] at il
    rw [pow_succ]
    nlinarith only [il,gap]
  have rr:=right_window20 (d:=d) (e:=e) idx big ix room rlim
    (fun q h=>(ord q (mem_union_right L h)).1) right
  have wr : |(fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) R-t*((e:ℚ)/(2^(Nat.log 2 e):ℕ))| ≤ 2/100000000000000000 := by
    obtain ⟨a,b⟩:=abs_le.mp rr
    obtain ⟨c,h⟩:=abs_le.mp delta
    dsimp only
    rw [abs_le]
    constructor <;> linarith
  have one (X : Finset ℕ) : 1 ≤ (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) X := one_le_prod (fun q _=>le_add_of_nonneg_right (by positivity))
  obtain ⟨low,high⟩:=rough_window wl wr (one A) (rough_floor as) (rough_floor bs)
    (au.trans (mul_le_mul_of_nonneg_left cost (zero_le_one.trans (one A))))
    (bu.trans (mul_le_mul_of_nonneg_left costR (zero_le_one.trans (one B)))) sc
  have good (q : ℕ) (h : q∈L∪R) := And.intro (ord q h).1 (And.intro (ord q h).2.1 (ord q h).2.2.1)
  exact gap_pair (dis.mono as bs) (fun q h=>good q (mem_union_left R (as h)))
    (fun q h=>good q (mem_union_right L (bs h))) ak bj t sc low high

end OMA.ResidualGaussian

/- An adjacent pair of large prime charges forces an explicit exponent cutoff.
The hypothesis on pure forests is certified separately for each of its two ratios. -/
namespace OMA.ResidualGaussian
open Finset OMA.GaussianPair

section
variable (gaps : ∀{L R : Finset ℕ} {U V b h : ℕ},Disjoint L R →
      (∀q∈L,q.Prime ∧ q≠2 ∧ q≠5) → (∀q∈R,q.Prime ∧ q≠2 ∧ q≠5) →
      U*(∏q∈L,(q+1))=2^b*(∏q∈L,q) → V*(∏q∈R,(q+1))=2^h*(∏q∈R,q) →
      ∀t:ℚ,(t=5/4 ∨ t=5/8) → (t-1/1000000000000000)*(fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) L ≤ (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) R →
        (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) R ≤ (t+1/1000000000000000)*(fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) L → False)

private theorem adjacent_parts {p q d e : ℕ} (pp : p.Prime) (qp : q.Prime)
    (pbig : 100000000000000000≤p) (order : p≤q)
    (adj : 1000000000000000000*q≤1000000000000000001*p)
    (dp : d=p*q) (ed : e∣d) (one : 1<e) (proper : e<d) :
    e.Prime ∧ (d/e).Prime ∧ 100000000000000000≤e ∧ 100000000000000000≤d/e ∧
    999999999999999999*e≤1000000000000000000*(d/e) ∧
    1000000000000000000*(d/e)≤1000000000000000001*e := by
  subst d
  obtain ⟨v,w,hv,hw,eq⟩:=exists_dvd_and_dvd_of_dvd_mul ed
  have side : e=p ∨ e=q := by
    rcases (Nat.dvd_prime pp).mp hv with v1|vp <;> rcases (Nat.dvd_prime qp).mp hw with w1|wq <;> simp_all
  rcases side with rfl|rfl
  · rw [Nat.mul_div_cancel_left _ pp.pos]
    exact ⟨pp,qp,pbig,pbig.trans order,by omega,adj⟩
  · rw [Nat.mul_div_cancel _ qp.pos]
    exact ⟨qp,pp,pbig.trans order,pbig,by omega,by omega⟩

private theorem prime_cost {p : ℕ} (pp : p.Prime) (big : 100000000000000000≤p) :
    (∏r∈p.primeFactors,((r:ℚ)/(r-1:ℚ))^(p.factorization r)) ≤
      50000000000000001/50000000000000000 := by
  have h : (100000000000000000:ℚ)≤p := by exact_mod_cast big
  simpa only [pp.primeFactors,Finset.prod_singleton,pp.factorization_self,pow_one] using
    (show (p:ℚ)/(p-1)≤50000000000000001/50000000000000000 from
      (div_le_iff₀ (by linarith)).mpr (by linarith))

include gaps in
theorem no_adjacent_late {m l s d e i : ℕ} {L R : Finset ℕ}
    (idx : m=2*l+1) (big : 80≤l) (span : 32*d^2≤2^l)
    (gx : 5*d<2^s) (ux : 2^s<10*d) (ed : e∣d) (one : 1<e) (lt : e<d)
    (ix : m=i+Nat.log 2 e) (disc : 2^s*e≤10*d*2^Nat.log 2 e) (dis : Disjoint L R)
    (ord : ∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d)
    (left : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q))
    (right : ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*(∏q∈R,(q+1))=
      2^(2*m+1-s-i)*(d/e)*(∏q∈R,q)) {p q : ℕ} (pp : p.Prime) (qp : q.Prime)
    (dp : d=p*q) (pbig : 100000000000000000≤p) (order : p≤q)
    (adj : 1000000000000000000*q≤1000000000000000001*p) : False := by
  obtain ⟨ep,fp,eb,fb,ne1,ne2⟩:=adjacent_parts pp qp pbig order adj dp ed one lt
  have cap : 10*d≤32*d^2 := by nlinarith only [Nat.le_mul_self d]
  have sl : s≤l := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (ux.le.trans (cap.trans span))
  have eq : e*(d/e)=d := Nat.mul_div_cancel' ed
  have targ:=neighboring_scale ep.pos ne1 ne2 (by simpa only [eq] using gx) (by simpa only [eq] using disc)
  have room : s+i≤2*m+1 := by omega
  exact near_charge_obstruction (d:=d) (s:=s) @gaps (ep.odd_of_ne_two (by omega)) (fp.odd_of_ne_two (by omega)) ed
    (prime_cost ep eb) (prime_cost fp fb) idx big room gx ix targ dis ord left right


include gaps in
theorem adjacent_cutoff {c U : ℕ} (oc : Odd c) (cu : c≤U) :
    ∃T : Finset ℕ, (∀q∈T,q.Prime ∧ q≠2 ∧ ¬q∣c ∧ (q∣5*U ∨ ∃r∈T,q<r ∧ q∣r+1)) ∧
    (let N:=U*(∏q∈T,(q+1)); let D:=c*(∏q∈T,q); let _s:=(N/N.gcd D).factorization 2
     let d:=(D/N.gcd D)/5; let cut:=max 80 (Nat.clog 2 (32*d^2))
     ∀m l (P : Finset ℕ), m=2*l+1 → (∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣c) →
       (4^m+1)*U*(∏q∈P,(q+1))=2^(2*m+1)*c*(∏q∈P,q) →
       ∀p q,p.Prime → q.Prime → d=p*q → 100000000000000000≤p → p≤q →
         1000000000000000000*q≤1000000000000000001*p → 2*m≤4*cut-2) := by
  obtain ⟨T,ct,model⟩:=fixed_model_three oc cu
  refine ⟨T,ct,?_⟩
  intro N D s d cut m l P idx pr flat p q pp qp dp pbig order adj
  by_contra! high
  have lim : cut≤l := by omega
  have big : 80≤l := (le_max_left ..).trans lim
  have span : 32*d^2≤2^l := (Nat.le_pow_clog (by decide : 1<2) _).trans
    (Nat.pow_le_pow_right (by decide) ((le_max_right ..).trans lim))
  obtain ⟨od,_,gx,ux,_,L,R,e,i,dis,ord,ed,one,lt,ix,disc,left,right⟩:=
    model m l P idx ⟨by omega,span⟩ pr flat
  exact no_adjacent_late @gaps (d:=d) (s:=s) idx big span gx ux ed one lt ix disc dis
    (fun r h=>(ord r h).2.2) left right pp qp dp pbig order adj

end
end OMA.ResidualGaussian

/- Every split has one of two scales after independently normalizing both odd factors. -/
namespace OMA.ResidualGaussian
open Finset OMA.GaussianPair

theorem two_scales {e f s : ℕ} (ep : 0<e) (fp : 0<f)
    (gap : 5*(e*f)<2^s) (disc : 2^s*e≤10*(e*f)*2^Nat.log 2 e) :
    let k:=Nat.log 2 e; let j:=Nat.log 2 f
    (s=k+j+3 ∨ s=k+j+4) ∧ ∃t:ℚ,(t=5/4 ∨ t=5/8) ∧
      ((5*2^(k+1)*f:ℕ):ℚ)/(2^s:ℕ)=t*((f:ℚ)/(2^j:ℕ)) := by
  intro k j
  let u:ℕ:=2^k
  let v:ℕ:=2^j
  have ul : u≤e := Nat.pow_log_le_self _ ep.ne'
  have vl : v≤f := Nat.pow_log_le_self _ fp.ne'
  have vh : f<2*v := by simpa only [j,v,pow_succ,mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1<2) f
  have up : 0<u := by dsimp [u]; positivity
  have pow (n : ℕ) : (2:ℕ)^(k+j+n)=u*v*2^n := by simp only [u,v,pow_add]
  have high : 2^s≤10*f*u := Nat.le_of_mul_le_mul_right (show 2^s*e≤10*f*u*e by
    simpa only [u,k,mul_assoc,mul_left_comm,mul_comm] using disc) ep
  have a : k+j+2<s := by
    by_contra! h
    have z:=Nat.pow_le_pow_right (by decide : 0<2) h
    rw [pow] at z
    nlinarith only [gap,z,Nat.mul_le_mul ul vl]
  have b : s<k+j+5 := by
    by_contra! h
    have z:=Nat.pow_le_pow_right (by decide : 0<2) h
    rw [pow] at z
    nlinarith only [high,z,Nat.mul_lt_mul_of_pos_right vh up]
  have cases : s=k+j+3 ∨ s=k+j+4 := by omega
  refine ⟨cases,?_⟩
  have pu : (u:ℚ)≠0 := by dsimp [u];positivity
  have pv : (v:ℚ)≠0 := by dsimp [v];positivity
  rcases cases with rfl|rfl
  · refine ⟨5/4,Or.inl rfl,?_⟩
    rw [pow,pow_succ]
    change ((5*(u*2)*f:ℕ):ℚ)/((u*v*2^3:ℕ):ℚ)=(5/4)*((f:ℚ)/(v:ℚ))
    push_cast
    field_simp
    ring
  · refine ⟨5/8,Or.inr rfl,?_⟩
    rw [pow,pow_succ]
    change ((5*(u*2)*f:ℕ):ℚ)/((u*v*2^4:ℕ):ℚ)=(5/8)*((f:ℚ)/(v:ℚ))
    push_cast
    field_simp
    ring

theorem normalized_target {e f s : ℕ} (ep : 0<e) (fp : 0<f)
    (ne : |(f:ℚ)/(2^(Nat.log 2 f):ℕ)-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000000000)
    (gap : 5*(e*f)<2^s) (disc : 2^s*e≤10*(e*f)*2^Nat.log 2 e) :
    ∃t:ℚ,(t=5/4 ∨ t=5/8) ∧
      |((5*2^(Nat.log 2 e+1)*f:ℕ):ℚ)/(2^s:ℕ)-t*((e:ℚ)/(2^(Nat.log 2 e):ℕ))|≤1/100000000000000000 := by
  obtain ⟨_,t,sc,val⟩:=two_scales ep fp gap disc
  refine ⟨t,sc,?_⟩
  obtain ⟨a,b⟩:=abs_le.mp ne
  rw [val,abs_le]
  rcases sc with rfl|rfl <;> constructor <;> linarith

end OMA.ResidualGaussian

/- A fixed-core cutoff from two near-equal binary significands and two small exceptional factors. -/
namespace OMA.ResidualGaussian
open Finset OMA.GaussianPair
section
variable (gaps : ∀{L R : Finset ℕ} {U V b h : ℕ},Disjoint L R →
      (∀q∈L,q.Prime ∧ q≠2 ∧ q≠5) → (∀q∈R,q.Prime ∧ q≠2 ∧ q≠5) →
      U*(∏q∈L,(q+1))=2^b*(∏q∈L,q) → V*(∏q∈R,(q+1))=2^h*(∏q∈R,q) →
      ∀t:ℚ,(t=5/4 ∨ t=5/8) → (t-1/1000000000000000)*(fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) L ≤ (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) R →
        (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) R ≤ (t+1/1000000000000000)*(fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) L → False)

include gaps in
theorem no_normalized_split {m l s d e i : ℕ} {L R : Finset ℕ}
    (idx : m=2*l+1) (big : 80≤l) (span : 32*d^2≤2^l)
    (od : Odd d) (gx : 5*d<2^s) (ux : 2^s<10*d) (ed : e∣d) (_one : 1<e) (_lt : e<d)
    (ix : m=i+Nat.log 2 e) (disc : 2^s*e≤10*d*2^Nat.log 2 e) (dis : Disjoint L R)
    (ord : ∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d)
    (left : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q))
    (right : ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*(∏q∈R,(q+1))=
      2^(2*m+1-s-i)*(d/e)*(∏q∈R,q))
    (ca : (∏r∈e.primeFactors,((r:ℚ)/(r-1:ℚ))^(e.factorization r))≤50000000000000001/50000000000000000)
    (cb : (∏r∈(d/e).primeFactors,((r:ℚ)/(r-1:ℚ))^((d/e).factorization r))≤50000000000000001/50000000000000000)
    (near : |((d/e:ℕ):ℚ)/(2^(Nat.log 2 (d/e)):ℕ)-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000000000) : False := by
  have ep := od.of_dvd_nat ed
  have fp := od.of_dvd_nat (Nat.div_dvd_of_dvd ed)
  have eq : e*(d/e)=d := Nat.mul_div_cancel' ed
  have cap : 10*d≤32*d^2 := by nlinarith only [Nat.le_mul_self d]
  have sl : s≤l := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (ux.le.trans (cap.trans span))
  obtain ⟨t,sc,rr⟩:=normalized_target ep.pos fp.pos near (by simpa only [eq] using gx)
    (by simpa only [eq] using disc)
  exact near_charge_obstruction (d:=d) (s:=s) @gaps ep fp ed ca cb idx big (by omega)
    gx ix ⟨t,sc,rr⟩ dis ord left right

end
end OMA.ResidualGaussian

namespace OMA.GaussianPair
open Finset
set_option maxHeartbeats 1200000 in
/-- At each node, extend the forest whose partial abundance still has to
increase. Block certificates cover all possible next ordinary primes. -/
theorem checked_segments {L R : Finset ℕ} {C D i j : ℕ} {lo hi : ℚ}
    (pos : 0<lo ∧ 0<hi) (dis : Disjoint L R)
    (lp : ∀q∈L,q.Prime ∧ q≠2 ∧ q≠5) (rp : ∀q∈R,q.Prime ∧ q≠2 ∧ q≠5)
    (leq : C*(∏q∈L,(q+1))=2^i*(∏q∈L,q)) (req : D*(∏q∈R,(q+1))=2^j*(∏q∈R,q))
    (low : lo*(∏q∈L,(1+1/(q:ℚ))) ≤ ∏q∈R,(1+1/(q:ℚ)))
    (high : (∏q∈R,(1+1/(q:ℚ))) ≤ hi*(∏q∈L,(1+1/(q:ℚ))))
    {start stop : List ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))} (initial : ∃s∈start,L.filter (fun q => q ≤ s.1.1) = s.1.2 ∧ R.filter (fun q => q ≤ s.2.1) = s.2.2) (ending : ¬∃s∈stop,L.filter (fun q => q ≤ s.1.1) = s.1.2 ∧ R.filter (fun q => q ≤ s.2.1) = s.2.2)
    (W : List ℕ) (chunks : List (List (ℕ×List ℕ))) :
    let mass (P : Finset ℕ) : ℚ := ∏q∈P,(1+1/(q:ℚ))
    let available (P : Finset ℕ) := P.filter (fun q=>∀r∈P,¬q∣r+1)
    let oddIndex (B : ℕ) := 2*((Nat.log 2 B-1)/2)+1
    let upperBound (P : Finset ℕ) (B : ℕ) : ℚ :=
      mass P*((((B:ℚ)+1)/((B:ℚ)-1))^(available P).card*(4*(2:ℚ)^oddIndex B/(4*(2:ℚ)^oddIndex B-3)))

    let testCandidates (W : List ℕ) (b B : ℕ) (P F : Finset ℕ) (kids : List ℕ) : Bool :=
      let test (base j : ℕ) :=
        let q:=2^j*base-1
        decide (b<q → q≤B → q∉F → q∉kids → W.any (fun v=>decide (1<q.gcd v ∧ q.gcd v<q))=true)
      decide (∀I∈(available P).powerset,
        (List.range (Nat.log 2 (B+1)+1)).all (test (∏r∈I,r))=true)

    let advance (s : ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))) (r : (ℕ×List ℕ)) : List ((ℕ×Finset ℕ)×(ℕ×Finset ℕ)) :=
      if r.1%2=0 then r.2.map (fun q=>((q,insert q s.1.2),s.2))
      else r.2.map (fun q=>(s.1,(q,insert q s.2.2)))

    let check (W : List ℕ) (lo hi : ℚ) (s : ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))) (r : (ℕ×List ℕ)) : Bool :=
      let B:=r.1/2
      let left:=r.1%2=0
      let side:=if left then s.1 else s.2
      let other:=if left then s.2 else s.1
      decide (side.1≤B ∧ 3≤oddIndex B ∧ 2^oddIndex B≤B ∧
          (if left then hi*upperBound side.2 B < mass other.2 else upperBound side.2 B < lo*mass other.2)) &&
        testCandidates W side.1 B side.2 (insert 5 other.2) r.2

    let raw (stack : List ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))) (r : (ℕ×List ℕ)) :=
      match stack with
      | []=>[]
      | s::more=>advance s r++more
    let replay (stack : List ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))) (rows : List (ℕ×List ℕ)) := rows.foldl raw stack
    let valid (stack : List ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))) (rows : List (ℕ×List ℕ)) :=
      rows.foldr (fun r rest (todo : List ((ℕ×Finset ℕ)×(ℕ×Finset ℕ)))=>
        match todo with
        | []=>false
        | s::more=>check W lo hi s r && rest (advance s r++more)) (fun _=>true) stack
    chunks.foldl replay start=stop →
    (∀k,k<chunks.length → valid ((chunks.take k).foldl replay start) chunks[k]! =true) → False := by
  intro mass available oddIndex upperBound testCandidates advance check raw replay valid result tests
  let consistent (L R : Finset ℕ) (s : ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))) : Prop :=
    L.filter (fun q=>q ≤ s.1.1)=s.1.2 ∧ R.filter (fun q=>q ≤ s.2.1)=s.2.2
  change lo*mass L ≤ mass R at low
  change mass R ≤ hi*mass L at high
  have classify {P F : Finset ℕ} {kids W : List ℕ} {b B : ℕ}
      (cert : testCandidates W b B P F kids=true) :
      ∀I∈(available P).powerset,∀j∈range (Nat.log 2 (B+1)+1),let q:=2^j*(∏r∈I,r)-1
        b<q → q≤B → q∉F → q∉kids.toFinset → ¬q.Prime := by
    simp only [testCandidates,decide_eq_true_eq,List.all_eq_true,List.mem_range,List.any_eq_true] at cert
    intro I iA j jB q bq qB no nk qp
    have jj := mem_range.mp jB
    obtain ⟨v,_,w⟩:=cert I iA j jj bq qB no (fun h=>nk (List.mem_toFinset.mpr h))
    exact Nat.not_prime_of_dvd_of_lt (Nat.gcd_dvd_left q v) w.1 w.2 qp

  have one_step {Q P F : Finset ℕ} {b B C t : ℕ} {W kids : List ℕ} {low : ℚ}
      (pr : ∀q∈Q,q.Prime ∧ q≠2) (flat : C*(∏q∈Q,(q+1))=2^t*(∏q∈Q,q))
      (off : ∀q∈Q,q∉F) (lower : low ≤ mass Q) (pref : Q.filter (·≤b)=P)
      (rise : b≤B) (n3 : 3≤oddIndex B) (cut : 2^oddIndex B≤B) (small : upperBound P B<low)
      (cert : testCandidates W b B P F kids=true) :
      ∃q∈kids,Q.filter (·≤q)=insert q P := by
    let n:=oddIndex B
    have go:=OMA.MultiPrimePrefix.branch (d:=1) (J:=Nat.log 2 (B+1)) (R:=kids.toFinset) (B:=B)
      (b:=b) (by decide) (fun q h=>⟨(pr q h).1,(pr q h).2,(pr q h).1.not_dvd_one⟩)
      (by simpa using flat) off lower pref (A:=available P) rfl (rem:=1) (by simp)
      rise (show Odd (oddIndex B) from ⟨_,rfl⟩) n3 cut le_rfl (by simpa [upperBound,mass] using small) (by
        intro I h δ hd j hj q bq qB nf nk
        have d1 : δ=1 := Nat.eq_one_of_dvd_one (Nat.mem_divisors.mp hd).1
        subst δ
        have qq : q=2^j*(∏r∈I,r)-1 := by simp [q]
        rw [qq] at bq qB nf nk ⊢
        exact classify cert I h j hj bq qB nf nk)
    simpa using go

  have sub_mass {a : ℕ} {P Q : Finset ℕ} (pref : Q.filter (·≤a)=P) : mass P ≤ mass Q := by
    subst P
    apply Finset.prod_le_prod_of_subset_of_one_le (filter_subset ..)
    · intro q _; positivity
    · intro q _ _; exact le_add_of_nonneg_right (by positivity)

  have step_sound {W : List ℕ}
      {s : ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))} {r : (ℕ×List ℕ)}
      (valid : check W lo hi s r=true) (m : consistent L R s) : ∃z∈advance s r,consistent L R z := by
    obtain ⟨ml,mr⟩:=m
    have cutL : s.1.2⊆L := ml ▸ filter_subset ..
    have cutR : s.2.2⊆R := mr ▸ filter_subset ..
    by_cases go : r.1%2=0
    · simp only [check,if_pos go,Bool.and_eq_true,decide_eq_true_eq] at valid
      obtain ⟨⟨rise,n3,cut,small⟩,good⟩:=valid
      have limit : mass s.2.2/hi ≤ mass L := (div_le_iff₀ pos.2).mpr (by simpa [mul_comm] using (sub_mass mr).trans high)
      have fail : upperBound s.1.2 (r.1/2) < mass s.2.2/hi := (lt_div_iff₀ pos.2).mpr (by simpa [mul_comm] using small)
      have off (q : ℕ) (h : q∈L) : q∉insert 5 s.2.2 := by
        simpa only [mem_insert,not_or] using And.intro (lp q h).2.2 (fun y=>Finset.disjoint_left.mp dis h (cutR y))
      obtain ⟨q,qm,p⟩:=one_step (fun q h=>⟨(lp q h).1,(lp q h).2.1⟩) leq off limit ml rise n3 cut fail good
      exact ⟨((q,insert q s.1.2),s.2),by simp only [advance,if_pos go]; exact List.mem_map_of_mem qm,⟨p,mr⟩⟩
    · simp only [check,if_neg go,Bool.and_eq_true,decide_eq_true_eq] at valid
      obtain ⟨⟨rise,n3,cut,small⟩,good⟩:=valid
      have limit : lo*mass s.1.2 ≤ mass R := (mul_le_mul_of_nonneg_left (sub_mass ml) pos.1.le).trans low
      have off (q : ℕ) (h : q∈R) : q∉insert 5 s.1.2 := by
        simpa only [mem_insert,not_or] using And.intro (rp q h).2.2 (fun y=>Finset.disjoint_left.mp dis (cutL y) h)
      obtain ⟨q,qm,p⟩:=one_step (fun q h=>⟨(rp q h).1,(rp q h).2.1⟩) req off limit mr rise n3 cut small good
      exact ⟨(s.1,(q,insert q s.2.2)),by simp only [advance,if_neg go]; exact List.mem_map_of_mem qm,⟨ml,p⟩⟩

  let viable (stack : List ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))) := ∃s∈stack,consistent L R s
  have block (rows : List (ℕ×List ℕ)) (stack : List ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))) (good : valid stack rows=true) :
      viable stack → viable (replay stack rows) := by
    induction rows generalizing stack with
    | nil=>exact id
    | cons r rows ih=>
      cases stack with
      | nil=>simp [valid] at good
      | cons s more=>
        simp only [valid,List.foldr_cons,Bool.and_eq_true] at good
        intro ⟨z,hz,hcons⟩
        apply ih (advance s r++more) good.2
        rcases List.mem_cons.mp hz with e|tail
        · subst z
          obtain ⟨a,ha,hc⟩:=step_sound good.1 hcons
          exact ⟨a,List.mem_append_left _ ha,hc⟩
        · exact ⟨z,List.mem_append_right _ tail,hcons⟩
  have cover (cs : List (List (ℕ×List ℕ))) (st : List ((ℕ×Finset ℕ)×(ℕ×Finset ℕ)))
      (done : cs.foldl replay st=stop)
      (ok : ∀k,k<cs.length → valid ((cs.take k).foldl replay st) cs[k]! =true) :
      viable st → viable stop := by
    induction cs generalizing st with
    | nil=>change st=stop at done; rw [done]; exact id
    | cons c cs ih=>
      have first:=ok 0 (by simp)
      simp only [List.take_zero,List.foldl_nil,List.getElem!_cons_zero] at first
      intro h
      apply ih (replay st c) done _ (block c st first h)
      intro k hk
      have next:=ok (k+1) (by simpa using hk)
      simpa only [List.take_succ_cons,List.foldl_cons,List.getElem!_cons_succ] using next
  exact ending (cover chunks start result tests initial)
end OMA.GaussianPair

namespace OMA.GaussianPair
open Finset
/- A row records twice its cutoff, plus one for a right-hand step, followed by the surviving primes. Each finite interval of rows propagates all viable states to the next checkpoint. -/
section
variable {L R : Finset ℕ} {C D i j : ℕ} (dis : Disjoint L R)
    (lp : ∀q∈L,q.Prime ∧ q≠2 ∧ q≠5) (rp : ∀q∈R,q.Prime ∧ q≠2 ∧ q≠5)
    (leq : C*(∏q∈L,(q+1))=2^i*(∏q∈L,q)) (req : D*(∏q∈R,(q+1))=2^j*(∏q∈R,q))
    (low : (5/4-1/1000000000000:ℚ)*(∏q∈L,(1+1/(q:ℚ))) ≤ ∏q∈R,(1+1/(q:ℚ)))
    (high : (∏q∈R,(1+1/(q:ℚ))) ≤ (5/4+1/1000000000000:ℚ)*(∏q∈L,(1+1/(q:ℚ))))
include dis lp rp leq req low high
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9000000 in
theorem close4p5 : ¬∃s∈([([7,127],[3,23,31,991]),([7,127],[3,23,31,1471]),([7,223],[3,23,31]),([7],[3,23,127]),([7],[3,31]),([31],[3]),([],[7])]: List (List ℕ×List ℕ)).map (fun v=>((v.1.getLastD 2,v.1.toFinset),(v.2.getLastD 2,v.2.toFinset))), L.filter (fun q => q ≤ s.1.1) = s.1.2 ∧ R.filter (fun q => q ≤ s.2.1) = s.2.2 := by
  intro live
  let primes : Array ℕ := #[127,131071,524287,1048573,487,28663,8191,751,16381,7337983,61,31231,770047,1951,11467,262111,16777183,4194271,67108351,3079627,33548287,191,31,13,1048447,2096893,183487,33554167,3,1471,7927,1783,47,223,3583,6007,187852393,524221,197096191,2147483647,499711,366973,991,383,103]
  let blocks : List (List (ℕ×List ℕ)) := ([[[6941,29],[16385,30,6],[16385,6],[24011],[19173],[5401],[8424,31],[21176,6],[65536,8]],
    [[107448],[631],[257,32,10,0],[777,10,0],[85346,23,0,33,34,6],[161],[1271,4],[1881,7],[2737]],
    [[2725,0,4,7],[2028],[4097,7],[12191,35],[16335],[4097,13],[4097],[65537,0,4,7,13,6,14,11],[7166]],
    [[7166],[7166],[18908,6],[65536,8,5],[82376,5],[128560],[65536],[186529,14,8,11],[589307869,8,1,15,2,24,36]],
    [[104886,5],[262144,1],[625674],[1048576,5,2],[556711,15],[676437],[1872486],[1690980,5,1,2],[524223]],
    [[3329307,37,2],[5101399,2],[931129037,3,16],[13851098,17],[16777216,9],[16981720],[268435456,17,9,18],[68595169],[164843693]],
    [[387626306],[7650925,3],[16777217],[5225252,3],[13856402],[4194304,5,1],[1048575],[2783757,24,3],[3574693,3]],
    [[4194305,25],[4194305],[3574571],[6932428,5,1,2],[2096895],[2096895],[13006133,25],[19684095],[484735749]],
    [[586639,11,1,26],[1048576,5,1,2],[514489,1],[1019449],[8388691,2,12,19],[82583650,17,9],[165214389,12,3,19,16,20],[9734776],[16776714,9]],
    [[16777216],[67108864,9,27],[170617804,27],[268435456],[67108864],[296280317,20],[661290049],[238677423],[1073741825,12,3,19,16,20,38]],
    [[14675966],[14675966],[36654604],[268435456,18],[362621902],[1073741824,18],[8905456321,39],[15026408357],[1134027447]],
    [[29992693],[7234693],[3195612,3],[4194304],[1048577,26,40,2],[1048577,41,2],[1341869,2],[2274211,3],[2630829]],
    [[1639277],[1058443,2],[1514097],[1314895],[533135],[262145,1],[382305],[65537],[65537]],
    [[262145,0,4,7,13,14,11,1],[16382],[16382],[16382],[21708],[274350,8,1],[262145,1],[624471],[557346,15]],
    [[677376],[548705,1],[1067431,2],[1714051,12],[1991041],[307937],[1745,7],[2163,42],[2643]],
    [[531,0,21],[1029,21,43,4],[1861,4],[2729],[1325,4],[1713],[1249],[811],[513,21]],
    [[657],[256,10,0],[376,0],[1110,4],[1548],[420],[65,23,22],[417,22,44,0],[256,28,0]],
    [[63],[1024],[1025,0],[1024,28,22],[255],[337],[1293],[237,10],[257,0]],
    [[433]]] : List (List (List ℕ))).map (fun c=>c.map (fun r=>(r.headD 0,r.tail.map (fun i=>primes[i]!))))
  apply checked_segments (lo:=(5/4-1/1000000000000:ℚ)) (hi:=(5/4+1/1000000000000:ℚ)) (by norm_num) dis lp rp leq req low high live (by simp : ¬∃s∈([]:List ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))), L.filter (fun q => q ≤ s.1.1) = s.1.2 ∧ R.filter (fun q => q ≤ s.2.1) = s.2.2) [3,5,7,11,17,13,19,31,37,29,2,23,20788679087,495706694977,3315677710474,9410084664879,3636675617391085,3816888287774821] blocks
  · decide +kernel
  · intro k h
    change k<19 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9000000 in
theorem close4p4 : ¬∃s∈([([7,127,3583],[3,23,31,367,8191]),([7,127,3583],[3,23,31,367,11743]),([7,127,3583],[3,23,31,367,63487]),([7,127,8191],[3,23,31,367]),([7,127,28447],[3,23,31,367]),([7,127],[3,23,31,991]),([7,127],[3,23,31,1471]),([7,223],[3,23,31]),([7],[3,23,127]),([7],[3,31]),([31],[3]),([],[7])]: List (List ℕ×List ℕ)).map (fun v=>((v.1.getLastD 2,v.1.toFinset),(v.2.getLastD 2,v.2.toFinset))), L.filter (fun q => q ≤ s.1.1) = s.1.2 ∧ R.filter (fun q => q ≤ s.2.1) = s.2.2 := by
  intro live
  let primes : Array ℕ := #[524287,1048573,4194271,131071,16777183,253951,67108351,63487,11743,33554167,33548287,1048447,262111,733,991,3967,28663,2096893,507901,8191,3640327,58261471,16381,524221,8126431,7337983,56893,917503,1820671,1834993,16252861,32505727,96195103,28447,455167,14680063,2147483647,65011447,58701823,3669343,14565367,260046847,536866807,66572383,29125417]
  let blocks : List (List (ℕ×List ℕ)) := ([[[262144,16,3],[7081714,3,0],[2546901,8,22,7,5,12,0,11],[262142],[262144],[1467264,0],[2551370,1],[3008952],[6497951,12,18,0,11]],
    [[9575668,0,2],[57932535,18,23,24],[12169970,1,2],[25426852,2],[40937926],[14865866],[12765110,1,2],[28170952,2],[48552450]],
    [[15763608],[79397909,30],[133913839],[11825504],[67108865,0,11],[9130738,2],[11154264],[19080814,0,2],[14433315,17]],
    [[19269839],[30731124],[67108865,11,1,24,4,31],[21150266,2],[36479890],[21154538,2],[36492604],[105536135,30,4],[177621439,4]],
    [[338708473,32],[325708817],[173909107,37],[208822279,32],[192390207],[74398769,31],[86818031],[67108865],[13438677,17]],
    [[17536935,24],[21382185],[6093457,23,0],[36368463,0],[10616110,2],[13453862],[48456017,1,4],[26986628,2],[58183440]],
    [[59129701],[4194305,11,1],[5473167,1,17],[8123157,17],[10718245],[6540067],[5472951],[3193343],[36292823,8,22,7,3,5,12,11]],
    [[1048574],[1048574],[1048576],[2076536],[4194304,1],[5438718],[4194304,1],[5758674],[27006848,1]],
    [[36305409,17],[268435456,38],[349498570],[521210],[17391567,7,3,5,0],[843912,19,16,3],[126975],[572913,3],[1129317,0]],
    [[1835169],[1953828,0],[3778538,1],[4194304],[1416054,19,16,0],[262143],[543345,5],[661241],[3206706,1]],
    [[4194304],[4086126,19,16,3,0],[507903],[507903],[2846419,18,0],[4194305,0],[43569691,1,4],[24026900,20,2,25],[35596746,2]],
    [[149884434,9],[268435456],[45973528,25],[67108864,9],[74076254],[33043016],[55602903],[6072613,1],[11736989]],
    [[10682052,1,20],[27402012,20,25],[49012550],[39781620],[9426414],[7997436,19,16,3,20],[1048575],[1048575],[2478849,1]],
    [[3086991],[7280654],[169985],[247998,22,33],[1363458,33,3,34,0],[416695,13,14,15,8,7,3],[56894],[56894],[59012]],
    [[214224,26],[262144,3],[409494],[1048577,3,0],[10146927,0,2],[28809134,26],[1048577],[12709123],[2057681]],
    [[1037227,5],[1048577,18,0],[1205521,0],[1988351],[1597485],[7128180,34,0,27,28,29],[37993882,0,2],[6990115,13,14,15,8,7,5],[1048574]],
    [[1048574],[1048574],[1048574],[1248196],[7699606,1],[14230418,2],[16777216],[83059274,10,9],[104650534,9]],
    [[141401382],[104645766],[33031466,27,1,28,29,39,2,35],[26176705,13,14,15,8,7,5],[1835006],[1835006],[1835006],[1835006],[1835006]],
    [[6279222,1],[8962858,2],[10035068],[47231707,13,14,15,8,7,5],[2097146],[2097146],[2097146],[2097146],[2097146]],
    [[6021656,28,29],[5771804],[5762892],[129774668,2,40,4,10,21],[113596485,13,14,15,8,7,5],[8388542],[8388542],[8388542],[8388542]],
    [[8388542],[8388542],[268435456,4,10,6],[1073741824,10,6],[1073741825,13,14,15,8,7,5,41],[67096574],[67096574],[67096574],[67096574]],
    [[67096574],[67096574],[1113874657],[7507936042,42,36],[30168560734,36],[153638420166],[12009003852],[384701914,6],[599489648]],
    [[283200132],[251233140,10,21,6],[315943964,21,6],[477927372,6],[861297922],[447669946],[268435456,6],[330685126],[268435456]],
    [[171154398,21,6],[209646782,6],[260511778],[203610082],[150763300,6],[175389846],[125413996,4,10],[235388590,10,43],[291286522]],
    [[226622626],[163649904],[48054546,2,4],[99016160,4,9],[156885778,9],[221660472],[121407820],[58532970],[54486580,35,4]],
    [[66902326,4],[67108864,10,9],[72310250,9],[81042728],[72308884],[65049512,44],[58250834],[37218742,4],[41862116]],
    [[13856430,2],[16777216],[7078124],[7060270],[1211358,0],[2554928,1],[3205872],[2320926,27,1],[2756774,1]],
    [[3298826],[2693548],[263146,26,3],[623788,3,12],[1264886,12,0],[2115712,23,0],[3187876,0],[5461128,1],[8096668]],
    [[4194304,1],[4194304],[2110910,11,1],[2414774,1],[2820772],[2414732],[887930],[526960,12],[633012]],
    [[60020]]] : List (List (List ℕ))).map (fun c=>c.map (fun r=>(r.headD 0,r.tail.map (fun i=>primes[i]!))))
  apply checked_segments (lo:=(5/4-1/1000000000000:ℚ)) (hi:=(5/4+1/1000000000000:ℚ)) (by norm_num) dis lp rp leq req low high live (close4p5 dis lp rp leq req low high) [3,5,7,11,13,19,17,37,29,23,61,113,9208807959421,31015784608745,300481392489141,1172652021669791,3519993265456159,870341669609539523] blocks
  · decide +kernel
  · intro k h
    change k<30 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9000000 in
theorem close4p3 : ¬∃s∈([([7,31,127,991,7927],[3,11,43]),([7,31,127,991,8191],[3,11,43]),([7,31,127,991,13873],[3,11,43]),([7,31,127,1777],[3,11,43]),([7,31,127,3583],[3,11,43]),([7,31,127,3967],[3,11,43]),([7,31,223],[3,11,43]),([7,31,433],[3,11,43]),([7,31],[3,11,127]),([7,127],[3,11]),([7],[3,23]),([7],[3,31]),([31],[3]),([],[7])]: List (List ℕ×List ℕ)).map (fun v=>((v.1.getLastD 2,v.1.toFinset),(v.2.getLastD 2,v.2.toFinset))), L.filter (fun q => q ≤ s.1.1) = s.1.2 ∧ R.filter (fun q => q ≤ s.2.1) = s.2.2 := by
  intro live
  let primes : Array ℕ := #[524287,1048573,4194271,131071,8191,2031103,11743,16381,16777183,58701823,28447,7933,991,33554167,1048447,126943,524221,2096893,28663,3967,223,127,733,262111,16248823,33292033,56893,61,63463,8123383,63487,13873,31,13,367,1471,1777,3583,1015423,5822821,3640327,7337983,1073733343]
  let blocks : List (List (ℕ×List ℕ)) := ([[[63200,4,10],[117246,7,10],[212144,10],[262144,26,3],[301068,3],[496450],[321250],[118446,26],[143308]],
    [[56894],[65536,31,7,10],[65536,7],[92676],[79380,10],[72112],[65536],[32796],[16384,19,4]],
    [[16384,11,4],[20840,4],[45832,7],[59766],[30938],[18754],[15568,19],[16384,11,4],[17980,4]],
    [[29340],[23832],[15042],[2412,12],[3464],[1024],[1811],[1024,20],[1890]],
    [[257,32,21],[1040,33,21,20],[179,27],[257,21],[311],[4097,27,34,12,35],[1020,20],[1028],[65536,20,36,37,4,10]],
    [[2843,22,12],[4097,12],[5187],[4097],[28813,22,12,19,4,6],[6372],[14650],[84839,11,4,6],[1048576,4,3,0]],
    [[88569,6],[358095,28,3],[1048577,3,0],[3697309,0],[6635869,1],[10977981,2],[13125055],[1338141],[815711]],
    [[9147134,0,2],[16777217,4,6,28,38,39],[1048574],[1048574],[1048576],[54478056,1,2,8],[16777217,29],[18540517],[245363740,8,13]],
    [[1169934990,13],[636990461,29],[145276554],[334557896],[67108864],[16777217],[12575246],[1448284],[1155696,3,0]],
    [[5041679,6,7,15,23,0,14,5],[262142],[262142],[2156790,0],[4194304,1],[6246502],[11114932,0,2],[16777217,16,5],[16666836,1,2]],
    [[118119174,2],[130260589,5],[41600244],[16777216],[48344569,24],[64282759],[16620540],[21591549,14,1,5],[79207798,2]],
    [[172571517,1,5,17,8],[16632704],[27790544],[29366372],[320806945],[79297782,2],[172358453,5],[27801614],[64337767,24,8]],
    [[67108865,8],[82222019],[67108865],[8412973,5,17],[12847613,17],[16777217],[12638591],[6356551],[4194304,1]],
    [[4781890],[304063,15,3],[434005,3],[1048577,0],[1213241],[642361],[65537,6,7],[86261,7],[153711,30]],
    [[192561],[73521],[41555],[127361,22,12,19,4,6,30],[8780],[14374],[65536,4,18],[311324,7,18,3],[723645,11,6,15,3]],
    [[138918,18],[233036],[262144,18,3],[432174,3],[794550],[290780],[1071067,3,0],[13148359,0,2],[21911712,18,40,41]],
    [[1048575],[29309206],[29170456],[16777217],[2157557,1],[2604071],[1554951,0],[2753899,1],[3294711]],
    [[1509596,3,23,0],[11489224,23,0,14,2],[4685755,11,6,15,0,5],[524222],[524222],[3651240,16,0],[4510386,0],[12194986,1,2],[20952000,2]],
    [[27927406],[14269428],[5637600,1],[7710302],[88738327,1,5,8],[22640852,16,2],[15917931,5],[22652427],[34168556]],
    [[65211944,16,2],[9874917],[216249436,13,9],[268435456,9],[364343222],[268435456],[158679161],[6584581],[67108865,11,6,15,5]],
    [[1048574],[1048574],[3179704,14,1],[3748054,1],[4194304,17],[4194304],[3747974],[67108864,14,1,2,8,25],[16777217]],
    [[16777217],[268435456,8,13,9],[632570344,13,9],[3330318608,9,42],[1073741825,24],[431758880],[3941584544],[1073741824],[325630862,9]],
    [[450612894],[269590642],[78965970,25],[71672888],[67108864],[22629580,17,2],[67108864,2,25],[268435456,13,9],[349808224,9]],
    [[557411622],[273473144],[66584066],[34142890],[13862548],[2902774,16,0],[4194304,0],[11494900,1],[22647936]],
    [[4849202,1],[6820598],[2648220,14,1],[3144650,1],[3870036],[3144580],[517536],[73686]]] : List (List (List ℕ))).map (fun c=>c.map (fun r=>(r.headD 0,r.tail.map (fun i=>primes[i]!))))
  apply checked_segments (lo:=(5/4-1/1000000000000:ℚ)) (hi:=(5/4+1/1000000000000:ℚ)) (by norm_num) dis lp rp leq req low high live (close4p4 dis lp rp leq req low high) [3,5,7,11,19,17,13,29,71,41,23,61,78081928097,91346375587,93091566145,124130959797,2222066827267,10725953258911] blocks
  · decide +kernel
  · intro k h
    change k<25 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9000000 in
theorem close4p2 : ¬∃s∈([([7,31,127],[3,11,43]),([7,31,223],[3,11,43]),([7,31,433],[3,11,43]),([7,31],[3,11,127]),([7,127],[3,11]),([7],[3,23]),([7],[3,31]),([31],[3]),([],[7])]: List (List ℕ×List ℕ)).map (fun v=>((v.1.getLastD 2,v.1.toFinset),(v.2.getLastD 2,v.2.toFinset))), L.filter (fun q => q ≤ s.1.1) = s.1.2 ∧ R.filter (fun q => q ≤ s.2.1) = s.2.2 := by
  intro live
  let primes : Array ℕ := #[3640327,131071,7337983,2147483647,5503,524287,1048573,64946143,8191,16777183,2029567,4261412863,4194271,28663,2096893,33292033,67108351,33554167,262111,232980991,7927,2013457,1878523903,234786823,16381,1048447,2147477503,17043546271,92341796863,8522758417,1777,3583,524221,33252180487,137437872127,223,433,991,3967,13873,532610821,901891261,1073733343,2128155213823]
  let blocks : List (List (ℕ×List ℕ)) := ([[[11430,35,36,37,30,31,38],[2515],[7631],[37974,30,31,20,8,39],[63037,4,8],[381542,20,8,1],[65537,8],[473314,1],[1048576,5]],
    [[1372574],[65537],[899676],[293979,24,1],[357348,20,1],[106463],[813128],[612757,18],[761013]],
    [[113606,20,8,13],[5948234,8,13,1,5,21],[65537,4],[284306,24,13,1],[18476916,13,1,5,21,0,2],[262145,1],[388715],[1048577,5],[2397935,6]],
    [[3357777],[6729833,1],[3811766,6],[4194304,21],[4194304],[32495028,2],[51499922],[20296162],[21927776]],
    [[748008,1,18],[1107892,18,5],[1404778,32,5],[1622120,5],[2302778,6],[2534714],[1946506],[1486532],[910384]],
    [[411114],[262145,4,8,1],[95012],[179974],[417515],[1048577,4,8,5],[262142],[262142],[4174223,6]],
    [[4194305],[42297146,6,21,0,2,9],[16777217,4,8,1],[2097146],[2097146],[2800672],[268435457,4,8,1],[4026914],[4026914]],
    [[4026914],[70327282,9],[108082756],[66116002,9],[67108864],[50208466],[5260572],[3193658,24,13,1,18,5,25],[126123,4]],
    [[153538,13],[230806],[262145,4,1],[122732],[529957],[4811445,4,5],[262142],[31798406,18,25,10,0,12,2],[4194305,6]],
    [[4480553],[54789539,6,9],[31804200,10,14,0,12,2],[98431406,14,0,12,2,15],[49398439],[268435457],[1073741825],[268435456,15,7,16],[298304034,7]],
    [[418419020],[292927006,16],[374706416],[290813944],[92405448],[91321260,0,12,2,15],[288265151],[7724621314,2,17,19,40,41,22,3],[72081483]],
    [[376034351],[7976230505,26,3],[14888778357,3],[35972235707],[17179869185],[17179869184,22,3],[36266230722,3,27],[348583819802,27,33,34],[5238780993354,33,34]],
    [[424234275477,26,28],[66504360974],[996490757465],[6801496037395,26,28],[274875744254],[3150689003950],[586042079744],[399209607152],[41829131606]],
    [[39381447786,27],[44525569040],[8106231800,3],[15768498248],[9723886236,3,11],[15083624192,11],[17179869184],[10976184112],[11302295736,11]],
    [[12706490790],[241750760,15,16],[268435456],[268435456],[84669598],[45178954,12],[87535968,17],[104589210],[51225922,2]],
    [[67108864,17],[68633524],[40603322],[67108865],[98375916,0,12,2,15],[268435457,6,9],[19626542,12],[27739148],[1746581328,12,7,16]],
    [[57780877],[2324870143],[2716510705],[1073741825,6,9],[23487888,2],[27963210],[484849262,2,17,7,19,23],[119249903],[1278909076,7,19,23]],
    [[15519598348,19,23,42,22,3,11],[4294967297,3],[6529726357],[4294967297,3],[6649170355],[32294646612,22,3,11],[131191889662,3,11],[39511348347],[216451610777,3,28]],
    [[62900566280],[274877906945],[109529015352,11],[4398046511104,43],[4398046511104],[51997519454],[19640678500,3,11,29],[43428422616,11,29],[68719476736]],
    [[45945265106],[25522222830],[17758798448],[22120502088,11,29],[28225253378],[20668984188],[17179869184],[1410172128],[1406080976]],
    [[773617750,19,23],[742102456],[740967898],[465961982],[469573646],[268435456,15,7,16],[297667978,7],[417168680],[292436114,16]],
    [[373903544],[290330104],[92344324],[45164338,12],[87481114,17],[104510912],[51210888,2],[67108864,17],[68606540]],
    [[40593876],[7055782,32,5,10],[25466568,5,10,0,2],[4807467,4,1],[1048574],[3992620,6],[4194304,10],[4314312],[78967842,0,2]],
    [[146084845,4,1,5],[7280654],[7280654],[8000066],[241193042,7],[268435456],[33939134],[32520492],[31821048,6,10,0,2]],
    [[27332451,4,1],[2097146],[3353930],[98592950,0,2,9],[147377359,4,1],[7280654],[7280654],[268435456,9,7],[842598794,7]],
    [[1596211540],[294362332],[139616540,7],[156430714],[45221464,9],[54383012],[40630784,9],[46228574],[9014448,0]],
    [[7998786],[4789888,25,6,10],[6207956,6,10,14],[8818358,10,14,0],[11265826,14,0],[15403758,0,2],[15629824],[16777216],[10662544]],
    [[11166320,0],[10551308],[8026908],[7328808,14,0],[8880754,0],[8091596],[7280654],[7286568,0],[7280654]],
    [[6207734,10],[7328500,0],[7280654],[5430728],[3944640],[169632]]] : List (List (List ℕ))).map (fun c=>c.map (fun r=>(r.headD 0,r.tail.map (fun i=>primes[i]!))))
  apply checked_segments (lo:=(5/4-1/1000000000000:ℚ)) (hi:=(5/4+1/1000000000000:ℚ)) (by norm_num) dis lp rp leq req low high live (close4p3 dis lp rp leq req low high) [3,5,7,11,13,17,19,29,41,31,23,43,135847516720266848299,781357805374640678611,8387278673607829883849,69431745119210061292361,621645633514365598556435,42040355848910919414878619] blocks
  · decide +kernel
  · intro k h
    change k<29 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9000000 in
theorem close4p1 : ¬∃s∈([([7,31,61,1951],[3,11,43,127]),([7,31,61,3583],[3,11,43,127]),([7,31,61,8191],[3,11,43,127]),([7,31,127],[3,11,43]),([7,31,223],[3,11,43]),([7,31,433],[3,11,43]),([7,31],[3,11,127]),([7,127],[3,11]),([7],[3,23]),([7],[3,31]),([31],[3]),([],[7])]: List (List ℕ×List ℕ)).map (fun v=>((v.1.getLastD 2,v.1.toFinset),(v.2.getLastD 2,v.2.toFinset))), L.filter (fun q => q ≤ s.1.1) = s.1.2 ∧ R.filter (fun q => q ≤ s.2.1) = s.2.2 := by
  intro live
  let primes : Array ℕ := #[4194271,524287,1048573,58701823,63926143,33554167,1397761,16777183,131071,2795521,28663,524221,67108351,16381,499423,1048447,8191,15607,2096893,249727,5591041,44728351,8182546303,5503,262111,2147483647,7513833343,33548287,699007,3583,1073733343,127860223]
  let blocks : List (List (ℕ×List ℕ)) := ([[[33614,29,16,17],[262144,16,17,10,8],[164305,23],[137560,17,13,10],[297548,13,10,8],[862953,8],[2022709,1],[3974869,2,6],[4194305,6]],
    [[4194305],[3625531],[1232818,8,24,14,1],[5035780,24,14,1,15],[41913493,1,6],[12603938,14,11,0],[41983361,2,6,7],[32717596,11,0],[12351773,6]],
    [[16777217,9],[48020105,20],[145999867],[63843436],[63799276,11,0],[6612843,9],[9389095],[201457154,5,3,4],[268435456,3,4]],
    [[324232150,4],[474716794],[315335856],[256467350,4],[268435456],[250869016],[53045057],[62791239,2,6,7],[27408920,0]],
    [[46332340],[46309078,0],[91880400,5],[110851788],[67108865],[15518550],[46276914,14,11,1,0],[4194305],[4194305]],
    [[4194305],[91753872,5],[110667668],[13617534,1,15,0],[28034943,6],[67108864,15,2,0,7],[15655653,9],[24095699,20],[73797451]],
    [[15662679,9],[24112347,20],[73953827],[250341992,7,5,3,4],[539814578,5,3,4],[1748534010,3,4],[1427793831,9,21],[117403646],[1193310894,4]],
    [[9238825258,30,25],[16214715826,25,26],[23307292270,26,22],[26766810710,22],[30990877628],[26446010050],[17179869184,22],[17179869184],[14124991224]],
    [[2838225683,9,21],[127852286],[1101789640],[999274874,4],[2335790306],[934286634],[299168484,3,4],[401471668,4],[585246000]],
    [[390557038],[268435456,4],[312616152],[268435456],[77307720],[32694062,18,0],[201144480,0,3,4,12],[70070625,1,6],[11321834]],
    [[32686496],[255960818,4,12],[268435456,12],[328346254],[268435456],[250384336,12],[268435456],[247511204],[63753886]],
    [[16777216],[15749100,15,2,0],[34226432,2,18,0,7],[41990937,6],[57787306,18,0],[210096755,9,21],[68033904,0],[276569866,5,3],[470456500,3]],
    [[785032418],[361799658],[297497979],[114461276,5],[137998582,3],[156379772],[114611196,0,7],[268435457,6],[34219798,7]],
    [[38105964],[174067036,3,12],[204367294,12],[241074976],[200006024],[57816284,7],[67108864,5],[67108864],[38114190]],
    [[34219720,0],[57797134],[16777216],[7195950,18],[9160776,0],[10608978],[2027496,14,11,1],[3064098,11,1],[4194304,1]],
    [[13625510,2],[32732390],[5191674,2],[7518154],[2991742,1],[5036870,2],[7197806],[3988750,2],[4194304]],
    [[1552094,1],[2747186,15,2],[3285184,2],[4085098],[3285106],[2044350],[489292],[276772,10,8],[1048576,8,19,1]],
    [[3117894,19,1],[7272104,1],[35646834,2,0,7],[37417907,6],[61955432,0],[132058962,27,5,3],[164419974,5,3],[217776756,3],[267372816,31]],
    [[268435456],[191196406],[164412914,3],[191186858],[148795954],[61988744,7],[67108864,27,5],[67108864,5],[73942796]],
    [[67108864],[39883946],[4654190,2],[5981708],[1370376,1],[2335980,2],[2713842],[1474146],[447832]],
    [[229238],[1019001,23,16,8],[65536,10],[72496],[93442,10],[157702],[2659011,1,28],[4349607,28,2],[5338329,2]],
    [[9272003,0],[11365807],[5871953],[2595415],[808962,8,19],[1831684,19,1],[4194304,1],[9342958,2,0],[16777216,0]],
    [[20287994],[10854086],[3445306,2],[4194304],[1048576,1],[1451194],[323038],[65536,17,13],[99572,13]],
    [[201772],[97132],[45998],[16972,16],[34356,13],[41632],[19098]]] : List (List (List ℕ))).map (fun c=>c.map (fun r=>(r.headD 0,r.tail.map (fun i=>primes[i]!))))
  apply checked_segments (lo:=(5/4-1/1000000000000:ℚ)) (hi:=(5/4+1/1000000000000:ℚ)) (by norm_num) dis lp rp leq req low high live (close4p2 dis lp rp leq req low high) [3,5,7,11,17,19,29,13,31,47,41,233,127036505553,404613903647,823506183757,1575975438635,1781188491137,34124396519717] blocks
  · decide +kernel
  · intro k h
    change k<24 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9000000 in
theorem close4p0 : ¬∃s∈([((2,∅),(2,∅))]:List ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))), L.filter (fun q => q ≤ s.1.1) = s.1.2 ∧ R.filter (fun q => q ≤ s.2.1) = s.2.2 := by
  intro live
  let primes : Array ℕ := #[16381,131071,8191,127,524287,4194271,1048573,103,1663,262111,13631383,31,487,343423,681481,2725927,43,61,1951,5503,31231,524221,16777183,720763,7,991,15583,7927,15493,15607,851863,1048447,43614847,33554167,67108351,109051903,2096893,42943,223,3,11,23,13,3967,2683,5451847,1983103,33548287,343543,433,853,3583,6823]
  let blocks : List (List (ℕ×List ℕ)) := ([[[17,39,24],[64,24,11],[91,40,41,11],[330,42,11,3],[125,11,16],[435,16,17,3],[8125,17,3,25,43],[444,7,3],[1058,3]],
    [[4097,12,18],[17663,19,2],[29493,2],[65537,26,0],[78079,0],[129521],[76523],[36267,26,0],[44991,0]],
    [[58343],[44471],[4661],[1430],[1024,7],[4283,25],[6687],[31859,19,27,2],[65537,27,2]],
    [[274827,2,1],[65536,7,3,8],[16383],[16383],[28415],[558663],[361723,0,1],[262144,7,3,8,1],[32763]],
    [[32763],[32763],[909490],[626339,9],[736305],[64013,2],[167675,0],[433377,1],[797599]],
    [[65537,0],[87807],[10917],[1211,3,12],[65537,12,18,44,2,28,20],[4096,7,8],[1883],[4724],[21764,7,8,2]],
    [[3903],[51233,2,29],[88487,29,0],[137049,0],[262145,1],[306561],[133585],[65537],[65536,0]],
    [[115366],[65536,7,8,2],[5367],[21391,2],[47635,0],[62867],[1028564,0,1,9],[262145,1],[350951]],
    [[2702728,9,4,30,31],[7068488,21,4],[95723112,4,5,10],[5706105,13,14,15],[16777216,6,5],[90810450,5,10],[268435457],[116696268],[19408242]],
    [[19720241,45],[67108865],[5451855],[117038177,13,4,14,15,32],[8388542],[8388542],[11775602],[64262694],[88055699]],
    [[153841862],[127386798,6,5,10,22],[16777217,13,14,15],[9150672,5],[10595430],[27959264,5,10],[47927046],[27262766],[16777217]],
    [[117450799,13,14,15,32],[8388542],[15697104],[67108864,22,33],[82294308,33],[97192602],[71356470],[88523669],[229702052,22]],
    [[1073741824],[242435434,34,35],[268435456,35],[272620984],[268435456],[4437670,30,31,6],[4935026,6],[8119508],[6033856,6,36]],
    [[9422696,36,5],[13102598,5],[16281482],[10961852],[7356970],[6033594],[2449432],[3442174],[1048576,21,4]],
    [[1260514,4],[2703146,6],[3442740],[1890698],[173719,28,0,20,37],[268297,0,1],[820790,7,8,1],[32763],[32763]],
    [[4194304,4],[16777216,6,5],[145237512,5,10,34],[108018523,23,46,47],[13387714],[42642750],[147630025],[307373538],[177194984]],
    [[16777216],[431297],[331775,20,37,1],[987245,1],[1554139,4,23],[2189479,23,6],[2088969],[2398119],[1441527]],
    [[481171,1],[924331,48],[1048577,4],[1191667],[492657],[262145,1],[287269],[174377],[65537]],
    [[65877],[1755],[1025],[257,3],[415],[511,16,3],[1028,17,3,38,49],[1025,3],[16384,38,12,50,18,51,2]],
    [[3695],[9491],[33601,19,2],[65537,2],[595183,0,1,9],[262144,52,1],[135589],[366822],[1048577,9,4]],
    [[1229931,21,4],[1441277,4],[2175351,6],[2427111],[1801557],[1340781],[734093],[65537,0],[97047]]] : List (List (List ℕ))).map (fun c=>c.map (fun r=>(r.headD 0,r.tail.map (fun i=>primes[i]!))))
  apply checked_segments (lo:=(5/4-1/1000000000000:ℚ)) (hi:=(5/4+1/1000000000000:ℚ)) (by norm_num) dis lp rp leq req low high live (close4p1 dis lp rp leq req low high) [3,5,7,13,11,41,23,19,29,79,17,137,41080967279,54920459785,629581964838,876618728479,1151984089207,65248045386781] blocks
  · decide +kernel
  · intro k h
    change k<21 at h
    interval_cases k <;> decide +kernel
end
theorem no_ratio4_wide {L R : Finset ℕ} {C D i j : ℕ} (dis : Disjoint L R)
    (lp : ∀q∈L,q.Prime ∧ q≠2 ∧ q≠5) (rp : ∀q∈R,q.Prime ∧ q≠2 ∧ q≠5)
    (leq : C*(∏q∈L,(q+1))=2^i*(∏q∈L,q)) (req : D*(∏q∈R,(q+1))=2^j*(∏q∈R,q))
    (low : (5/4-1/1000000000000:ℚ)*(∏q∈L,(1+1/(q:ℚ))) ≤ ∏q∈R,(1+1/(q:ℚ)))
    (high : (∏q∈R,(1+1/(q:ℚ))) ≤ (5/4+1/1000000000000:ℚ)*(∏q∈L,(1+1/(q:ℚ)))) : False := by
  have empty (S : Finset ℕ) (pr : ∀q∈S,q.Prime ∧ q≠2 ∧ q≠5) : S.filter (·≤2)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q h
    obtain ⟨hq,lt⟩:=mem_filter.mp h
    have t:=(pr q hq).1.two_le
    have n:=(pr q hq).2.1
    omega
  exact close4p0 dis lp rp leq req low high ⟨((2,∅),(2,∅)),by decide,empty L lp,empty R rp⟩
theorem no_ratio4 {L R : Finset ℕ} {C D i j : ℕ} (dis : Disjoint L R)
    (lp : ∀q∈L,q.Prime ∧ q≠2 ∧ q≠5) (rp : ∀q∈R,q.Prime ∧ q≠2 ∧ q≠5)
    (leq : C*(∏q∈L,(q+1))=2^i*(∏q∈L,q)) (req : D*(∏q∈R,(q+1))=2^j*(∏q∈R,q))
    (low : (5/4-1/1000000000000000:ℚ)*(∏q∈L,(1+1/(q:ℚ))) ≤ ∏q∈R,(1+1/(q:ℚ)))
    (high : (∏q∈R,(1+1/(q:ℚ))) ≤ (5/4+1/1000000000000000:ℚ)*(∏q∈L,(1+1/(q:ℚ)))) : False := by
  have nonneg : 0≤∏q∈L,(1+1/(q:ℚ)) := Finset.prod_nonneg (fun q _=>by positivity)
  apply no_ratio4_wide dis lp rp leq req
  · exact (mul_le_mul_of_nonneg_right (by norm_num : (5/4-1/1000000000000:ℚ)≤5/4-1/1000000000000000) nonneg).trans low
  · exact high.trans (mul_le_mul_of_nonneg_right (by norm_num : (5/4+1/1000000000000000:ℚ)≤5/4+1/1000000000000) nonneg)
section
variable {L R : Finset ℕ} {C D i j : ℕ} (dis : Disjoint L R)
    (lp : ∀q∈L,q.Prime ∧ q≠2 ∧ q≠5) (rp : ∀q∈R,q.Prime ∧ q≠2 ∧ q≠5)
    (leq : C*(∏q∈L,(q+1))=2^i*(∏q∈L,q)) (req : D*(∏q∈R,(q+1))=2^j*(∏q∈R,q))
    (low : (5/8-1/1000000000000000:ℚ)*(∏q∈L,(1+1/(q:ℚ))) ≤ ∏q∈R,(1+1/(q:ℚ)))
    (high : (∏q∈R,(1+1/(q:ℚ))) ≤ (5/8+1/1000000000000000:ℚ)*(∏q∈L,(1+1/(q:ℚ))))
include dis lp rp leq req low high
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9000000 in
theorem close8p22 : ¬∃s∈([([3,7,31,127,223,383,1531,1783,3061,6121,7873,8191,12241,16381,97927],[]),([3,7,31,127,223,383,1531,1783,3061,6121,7873,8191,12241,16381,131071],[]),([3,7,31,127,223,383,1531,1783,3061,6121,7873,8191,12241,16381,228223],[]),([3,7,31,127,223,383,1531,1783,3061,6121,7873,8191,12241,16381,391711],[]),([3,7,31,127,223,383,1531,1783,3061,6121,7873,8191,12241,16381,524287],[]),([3,7,31,127,223,383,1531,1783,3061,6121,7873,8191,12241,24481],[]),([3,7,31,127,223,383,1531,1783,3061,6121,7873,8191,12241,62983],[]),([3,7,31,127,223,383,1531,1783,3061,6121,7873,8191,12241,97927],[]),([3,7,31,127,223,383,1531,1783,3061,6121,7873,8191,12241,131071],[]),([3,7,31,127,223,383,1531,1783,3061,6121,7873,8191,16381],[]),([3,7,31,127,223,383,1531,1783,3061,6121,7873,12241],[]),([3,7,31,127,223,383,1531,1783,3061,6121,8191],[]),([3,7,31,127,223,383,1531,1783,3061,6121,12241],[]),([3,7,31,127,223,383,1531,1783,3061,7873],[]),([3,7,31,127,223,383,1531,1783,3061,8191],[]),([3,7,31,127,223,383,1531,1783,3967],[]),([3,7,31,127,223,383,1531,1783,7873],[]),([3,7,31,127,223,383,1531,1783,8191],[]),([3,7,31,127,223,383,1531,3061],[]),([3,7,31,127,223,383,1531,3967],[]),([3,7,31,127,223,383,1783],[]),([3,7,31,127,223,383,3967],[]),([3,7,31,127,223,743],[]),([3,7,31,127,223,761],[]),([3,7,31,127,223,991],[]),([3,7,31,127,223,1487],[]),([3,7,31,127,223,1523],[]),([3,7,31,127,223,1783],[]),([3,7,31,127,383],[]),([3,7,31,127,433],[]),([3,7,31,127,743],[]),([3,7,31,127,761],[]),([3,7,31,127,991],[]),([3,7,31,167],[]),([3,7,31,191],[]),([3,7,31,223],[]),([3,7,31,383],[]),([3,7,31,433],[]),([3,7,41],[]),([3,7,47],[]),([3,7,83],[]),([3,7,127],[]),([3,11],[]),([3,23],[]),([7],[])]: List (List ℕ×List ℕ)).map (fun v=>((v.1.getLastD 2,v.1.toFinset),(v.2.getLastD 2,v.2.toFinset))), L.filter (fun q => q ≤ s.1.1) = s.1.2 ∧ R.filter (fun q => q ≤ s.2.1) = s.2.2 := by
  intro live
  let primes : Array ℕ := #[524287,1048573,8191,16381,2147483647,131071,228223,24481,12241,1783,33554167,50138623,262111,127,33548287,2147477503,783421,7933,4194271,16123903,112300471,349207681,1541958541,1073733343,67108351,391711,524221,63487,991,433,1531,1777,29212543,1566847,62983,3967,6121,7873,223,31,61,6267367,1048447,97927,1523,761,383,163,167,43,487]
  let blocks : List (List (ℕ×List ℕ)) := ([[[1713668,5,6,0],[7193810,6,0],[4194305,0],[34838940,18,19],[59585902,19,32],[67108864,32,14,10],[67108864,14,10],[72294630,10],[81023108]],
    [[72293266],[67108864,10],[71155378],[67108864],[66353040],[39058644],[21033460,1,18],[94333042,18,19,14],[732575450,19,14,10,11,20,21]],
    [[67108865],[3359320750,10,11,20,21,22],[268435457],[268435457],[4294967297,4],[248643085432,15],[17179869185],[4294967296,15,4],[4294967296,4]],
    [[5458155316],[4935476268],[3083917082],[3356866410,11,20,21,23,22],[268435457],[4294967297,4],[233481016464,23,15],[8428277479],[17179869185]],
    [[4294967296,23,15,4],[4543072082,15,4],[5080468506,4],[6914466696],[6096560144],[4294967296,4],[5451679040],[4930180350],[3859640956,22]],
    [[3590877594],[3083917082],[1411152240,20],[2468314190],[838347754],[698415362],[124741404,14,11],[147610330,11,24],[168249210,24]],
    [[187875356],[162503670],[139168092,24],[152330612],[106851892,11],[117264648],[26589302],[3229038,0],[4853696,1]],
    [[6315334],[2692024,1],[3088480],[1678006,6,25,0],[2653488,25,0],[4012560,0,16],[5783294,16,1],[8352378,1],[12501586,18]],
    [[14274362,41],[15771010],[7508898],[4194304],[4194304,1,33],[4194304,33],[4695862],[4194304],[2135380,0,16]],
    [[3217732,16,1],[3882102,1],[4194304],[3689474],[2472320],[2397228,1],[2649624],[1054946,25,0],[1268456,0]],
    [[1868038,16],[2120898,1],[2359522],[1508374],[1048576,0],[1325550],[1133724],[451288,34,5],[817290,5,6,12]],
    [[1231600,6,12,0],[1686714,12,0],[2486880,26,0],[3260188,0],[4528174,1],[5521718],[3912074,1],[4194304],[2412054,42,1]],
    [[2667784,1],[2984126],[2667750],[1609804,26,0],[1901814,0],[2787802,1],[3135100],[2282124,1],[2509714]],
    [[1674610],[1048576,12,0],[1048576,26,0],[1162450,0],[1686812],[1453038],[1137694],[1015116],[718788,6,12]],
    [[853134,12],[1018962],[833004],[264796,43,5],[318648,5],[469672,6],[523542],[378828],[262144,5]],
    [[342114],[291242],[200554,34],[250382],[66222,7],[85492],[74674,8,3],[107446,3,7],[159874,7,27]],
    [[237386,27],[262144,5],[307546],[182904],[137652,27],[154388],[96718],[65536,7],[65536]],
    [[33558,2],[65536,3],[65808],[55170,3],[65536],[28614,17,2],[36940,2],[64296,3],[65536]],
    [[45756,3],[53182],[17538,2],[28464],[29022],[16384,35,36,37,2],[20172,36,17,2],[25402,17,2,8],[31758,2,8]],
    [[52390,8,3],[65536,3,7],[65536,7],[74950],[65536],[62360],[37902],[39386,8,3],[46936,3]],
    [[54784,7],[61686],[44768],[29188],[23982,2],[36690,3],[41316],[29800],[18142,37,2]],
    [[16384,2],[25284,8],[29030],[26322,8],[29492],[16384,2],[20096],[21664],[16384,17,2]],
    [[16384,2],[22944],[20044],[13452,35],[16384,17,2],[16384,2],[20748],[18348],[10682]],
    [[4096,9],[4894],[4096,28,9],[5896,9],[8136],[4832],[4778,44,9],[4458,9],[5630]],
    [[5738],[4096,9],[4096],[4096,9],[4096],[4214],[3124,29,28,30],[4096,30],[4096]],
    [[3888,30,31],[4096,31],[4096],[3554],[3578,31],[3554],[2212,45],[1946],[1880]],
    [[1870],[2380],[1024],[1160,38,29],[2042,28],[2464],[1024],[1082,46],[1414]],
    [[1024,29],[1024],[904],[256,13],[730,47],[1024],[366,13],[858,38],[1024]],
    [[256,13],[348],[344,48],[334],[64,39],[202,49,40],[256,40,13],[434,13],[1024,50]],
    [[1024],[448],[256,13],[358],[64,39],[96],[18]]] : List (List (List ℕ))).map (fun c=>c.map (fun r=>(r.headD 0,r.tail.map (fun i=>primes[i]!))))
  apply checked_segments (lo:=(5/8-1/1000000000000000:ℚ)) (hi:=(5/8+1/1000000000000000:ℚ)) (by norm_num) dis lp rp leq req low high live (by simp : ¬∃s∈([]:List ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))), L.filter (fun q => q ≤ s.1.1) = s.1.2 ∧ R.filter (fun q => q ≤ s.2.1) = s.2.2) [3,5,7,17,11,13,23,31,19,29,41,233,13230185573,38266822909,115934650897,826794744371,851616654771,2665408154665] blocks
  · decide +kernel
  · intro k h
    change k<30 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9000000 in
theorem close8p21 : ¬∃s∈([([3,7,31,127,223,383,1531,1783,3061,3967,7933,8191],[]),([3,7,31,127,223,383,1531,1783,3061,3967,8191],[]),([3,7,31,127,223,383,1531,1783,3061,6121],[]),([3,7,31,127,223,383,1531,1783,3061,7873],[]),([3,7,31,127,223,383,1531,1783,3061,8191],[]),([3,7,31,127,223,383,1531,1783,3967],[]),([3,7,31,127,223,383,1531,1783,7873],[]),([3,7,31,127,223,383,1531,1783,8191],[]),([3,7,31,127,223,383,1531,3061],[]),([3,7,31,127,223,383,1531,3967],[]),([3,7,31,127,223,383,1783],[]),([3,7,31,127,223,383,3967],[]),([3,7,31,127,223,743],[]),([3,7,31,127,223,761],[]),([3,7,31,127,223,991],[]),([3,7,31,127,223,1487],[]),([3,7,31,127,223,1523],[]),([3,7,31,127,223,1783],[]),([3,7,31,127,383],[]),([3,7,31,127,433],[]),([3,7,31,127,743],[]),([3,7,31,127,761],[]),([3,7,31,127,991],[]),([3,7,31,167],[]),([3,7,31,191],[]),([3,7,31,223],[]),([3,7,31,383],[]),([3,7,31,433],[]),([3,7,41],[]),([3,7,47],[]),([3,7,83],[]),([3,7,127],[]),([3,11],[]),([3,23],[]),([7],[])]: List (List ℕ×List ℕ)).map (fun v=>((v.1.getLastD 2,v.1.toFinset),(v.2.getLastD 2,v.2.toFinset))), L.filter (fun q => q ≤ s.1.1) = s.1.2 ∧ R.filter (fun q => q ≤ s.2.1) = s.2.2 := by
  intro live
  let primes : Array ℕ := #[1048573,524287,2147483647,33548287,131071,4194271,67108351,1811527,228223,536866807,16777183,1015423,128958847,1566847,29212543,4261412863,4294148101,7419985921,2147477503,783421,16381,33292033,66572383,257917441,391711,50138623,100278271,12241,97927,33554167,63463,8123383,4126679071,8191,24481,62983,6267367,8522760703,12838666591,1039603783,262111,7873,802224127]
  let blocks : List (List (ℕ×List ℕ)) := ([[[284650,20,30,4],[1480496,30,4,8,1],[4194305,4,1],[3716558,8,1,7],[9649996,1],[55374768,0,10],[16777217,5],[38822959],[64204490,14]],
    [[67108864,3],[67108864],[5278370,0,7],[6679316,7],[6576434],[5006460],[3623054],[19992856,4,8,7],[1048577]],
    [[2148931,0],[4194305],[35687436],[4081934,8,1,11,7],[9335684,1,11,5],[30054146,11,0,5],[913238634,0,5,31,10,14,21,3,22,6,23],[4194305],[16777217]],
    [[67108865],[67108865],[16797320532,21,3,22,6,23,2,32,15,16,17],[67108865],[67108865],[268435457],[268435457],[1073741825],[21869788812,32,15,16,17,37]],
    [[22934274816,16],[24291373790],[26047140630,16,38],[28121860472],[25677333182],[22758109682,17],[21906614636],[21077440028],[20804342806]],
    [[16846752308,16],[16782298602],[17179869184,16],[17179869184],[16735730978,17],[15393065902],[15664146250],[4294967296,3,2],[67108865]],
    [[5189100484],[4596929694,6,23,2],[268435457],[10841027268,2],[16016922494],[5688524082],[1210298360,6],[4294967296,9,2],[5834270712,2]],
    [[7675515614],[5081095386],[1403523552,23,9],[1493226330,9],[1688960850],[1548062030],[896094028],[453116270,5,14,21,3,22,6,12],[16777217]],
    [[1015875820,21,3,22,6,12],[8683390054,3,39,18,2],[67108865],[11098824914,18,2],[14966363686,2],[21190123240],[17179869184],[10442796896,2],[15279059034]],
    [[12183255984],[9354122392,6,12,18,2,15],[268435457],[1073741825],[11077395240,2,15],[15518847848,15,17],[17179869184],[14839971842],[12211044824]],
    [[12659873600,15],[13955471690],[10149823364],[1434365944,6],[8337401568,9,18,2],[18781256284,18,2],[29549111252,2],[68719476736],[34473906580]],
    [[9946405104,2],[14379099220],[11604132880],[1661513940,12,9],[2638032632,9],[3317194518],[1867981580],[1073741824],[755737030,3]],
    [[3908636224],[875368930,6,12],[1316025094,12,9],[1774914470,9],[2058474586],[1442293032],[990421726],[513115988,6],[753017354]],
    [[597103802,12],[613205260],[444116436],[40390554,10],[44190060],[15132690,5],[16777216,31],[16777216],[10290004]],
    [[5549940,11,0,7],[6896060,0,7],[9013032,7,5],[9394844,5],[10361924],[9762246],[6840980],[6843584,7],[6780804]],
    [[5341548],[4194304,7],[4194304],[3754074],[2191224,1,11],[3324114,11,0],[3849140,0],[4194304],[3830016]],
    [[2456246],[2068674,11],[2260564,0],[2483662],[366942,4],[511996,8],[564790,40],[620500],[383188]],
    [[111644,20],[169350],[49808,41,33,27],[61782,33,27],[113618,27,20],[262144,20,34,35,28,4],[1048576,34,35,28,4,8,24,1],[262145,4],[613797]],
    [[4194304,28,4,8,24,1,13],[1048577,4,1],[7401098,8,1],[4194305,1],[404424224,14,3,25],[1680407692,3,25],[601442289,0,5,10,6],[67096574],[81144386]],
    [[455483250,25],[1053822480],[3087568093,9],[4504214161,2],[9157137429],[1073741825,0,5,10,6],[100277246],[100277246],[355629814]],
    [[3572967826],[1147316238,25],[2495987249,0,5,10,6],[100277246],[100277246],[323790336],[1797316712],[815589434],[38261974,0,10]],
    [[16777217,5],[67108865,29],[78458007],[43186524],[2257223,0],[4194305],[1048577,1],[15222839,0],[67108864,8,24,13,5,3]],
    [[2097147],[4194305],[18558759],[268435456,3,29,26],[336307344,29,26],[674153024,26],[1015506534],[404063570],[336277806,26]],
    [[404020932],[268435456],[71142470],[25372442,24,1,13],[1048577,4,1],[3664662,1,19],[5663224,19,0],[8868762,0],[15367714,36]],
    [[16777216],[7758308],[4194304],[268435456,19,14,3],[4737315,0],[25172291],[461842998,3],[1772464620,42],[2056437894]],
    [[409543416],[4194305,4],[3990764,0,13],[4194304,13],[4451808],[4194304],[268435456,14,3],[381239084,3],[1073741824]],
    [[344883302],[7302086,1,19],[36230214,19,0,10],[4194305,4],[3594608,0],[4194304],[16777217,4],[3397510],[40615678]],
    [[16777216,36],[16777216],[7050438,0,13],[10621196,13],[16066800],[9097198],[4194304]]] : List (List (List ℕ))).map (fun c=>c.map (fun r=>(r.headD 0,r.tail.map (fun i=>primes[i]!))))
  apply checked_segments (lo:=(5/8-1/1000000000000000:ℚ)) (hi:=(5/8+1/1000000000000000:ℚ)) (by norm_num) dis lp rp leq req low high live (close8p22 dis lp rp leq req low high) [3,5,7,13,11,17,23,29,31,47,113,19,5961834307863643,240586340824111055,3487862090482100401,4862255151626364181,95182805934175274193,104870864133759838361] blocks
  · decide +kernel
  · intro k h
    change k<28 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9000000 in
theorem close8p20 : ¬∃s∈([([3,7,31,127,223,383,991,1531,3061,8191,262111],[]),([3,7,31,127,223,383,991,1531,3061,8191,524287],[]),([3,7,31,127,223,383,991,1531,3061,8191,1048447],[]),([3,7,31,127,223,383,991,1531,3061,8191,1767943],[]),([3,7,31,127,223,383,991,1531,3061,8191,2029567],[]),([3,7,31,127,223,383,991,1531,7927],[]),([3,7,31,127,223,383,991,1531,8191],[]),([3,7,31,127,223,383,991,1783],[]),([3,7,31,127,223,383,991,7927],[]),([3,7,31,127,223,383,991,8191],[]),([3,7,31,127,223,383,1531],[]),([3,7,31,127,223,383,1783],[]),([3,7,31,127,223,383,3967],[]),([3,7,31,127,223,743],[]),([3,7,31,127,223,761],[]),([3,7,31,127,223,991],[]),([3,7,31,127,223,1487],[]),([3,7,31,127,223,1523],[]),([3,7,31,127,223,1783],[]),([3,7,31,127,383],[]),([3,7,31,127,433],[]),([3,7,31,127,743],[]),([3,7,31,127,761],[]),([3,7,31,127,991],[]),([3,7,31,167],[]),([3,7,31,191],[]),([3,7,31,223],[]),([3,7,31,383],[]),([3,7,31,433],[]),([3,7,41],[]),([3,7,47],[]),([3,7,83],[]),([3,7,127],[]),([3,11],[]),([3,23],[]),([7],[])]: List (List ℕ×List ℕ)).map (fun v=>((v.1.getLastD 2,v.1.toFinset),(v.2.getLastD 2,v.2.toFinset))), L.filter (fun q => q ≤ s.1.1) = s.1.2 ∧ R.filter (fun q => q ≤ s.2.1) = s.2.2 := by
  intro live
  let primes : Array ℕ := #[524287,131071,228223,1048573,783487,1767943,2029567,8191,2096893,262111,524221,16381,1554733,126943,3967,12241,63463,97927,48991,3061,7873,6121,7933,24481,1811527,16777183,1048447,7927,1783,4194271]
  let blocks : List (List (ℕ×List ℕ)) := ([[[9856296,10,0,5,6],[51309634,0,5,6],[4194305,1],[4194304,3,5,6],[4908010,5,6],[4624988],[5457958],[4194304],[4485206]],
    [[67108865,1,0],[3535886],[10934258],[268435457,1,0],[4059134],[13019104],[61533650,3,5,6,25],[4194305,1],[4192380,5,6]],
    [[3876688],[4194304],[67108865,1],[3535886],[268435457,1],[4059134],[67108864],[10932464],[13017070]],
    [[6096044,26,3,5,6],[8045084,3,5,6,8],[11825504,5,6,8],[13662294,8],[16777216],[15616906,8],[18070640],[15457782],[8272806,8]],
    [[10305754],[9636726,8],[11919090],[9575898],[8044774,5,6],[8272414],[9636282],[5932342],[6968108]],
    [[4194304,5,6,8],[4194304,8],[4194304],[4547706,8],[5100836],[4531404],[3804256],[4194304],[65536,7]],
    [[108810,11,18],[162916,18],[195406],[122404],[65536,11],[80352],[35118,27,7],[48562,7],[72448,11]],
    [[93014],[59964,11],[65536],[17976,7],[26040],[22366],[14584,28,19,14],[19724,19,14,20,7],[33018,14,21,20,7]],
    [[65536,21,22,7],[116058,22,7,15],[552086,7,15,16,1,2],[65537],[65537,7],[262144,23,16,17,1],[560966,16,1,2],[1048576,1,2,0],[2121496,2,0]],
    [[3963814,0],[5699116,3],[7367606],[3191506,3],[3655034,24],[3623054],[1262322,0],[1857404],[1320186]],
    [[957266,2],[1048576,0],[1270152],[662784],[298440,17,1],[368658,1],[559108,2],[637154],[434944]],
    [[270464,1],[388136],[323940],[1048576,1,2,0],[2023052,2,0,4],[3633466,0,4,12],[5139272,4,3,12],[7072182,3],[9836464,29]],
    [[10901754],[6458132,12],[6508196],[4966816],[4194304],[3291376],[3008006,4,3],[3580828,3],[4174868,24]],
    [[3848622],[3416356,12],[3133896],[2322958],[1218230,0],[1781506,4],[2010028],[1281384],[936700,2]],
    [[1048576,0],[1240046],[650424],[606962,15,11,13,1,2,9],[65537],[262145,1],[443467],[797656,1,2,9],[1104178,2,9,0]],
    [[1382970,9,0],[1772684,10,0,4],[2063416,0,4],[2879518,4,3],[3314588,3],[3736406],[3192638,12],[3109466],[2317754]],
    [[2407268,4,3],[2703982,3],[2978274],[2622272],[1957196],[1812696,4],[1975968],[1339252,10,0],[1498796,0]],
    [[1985038,4],[2182526,3],[2357796],[1748568,4],[1900010],[1412126],[966566,9],[1048576,10,0],[1048576,0]],
    [[1383026],[1246050],[940808],[947808,2,9],[1048576,9,0],[1120642,10,0],[1230220,0],[1590786,4],[1715158]],
    [[1435238],[1200474],[1048576,10,0],[1048576,0],[1273710],[1172008],[700052,9],[807946],[686440]],
    [[262144,23,17,13,1],[492426,13,1,2],[650018,1,2],[1048576,2,0],[1183768,0],[1601296],[1239060],[790784],[804414,2]],
    [[976506],[569180],[262144,13,1],[289592,1],[419984],[360372],[262144,1],[345828],[304368]],
    [[91340,7]]] : List (List (List ℕ))).map (fun c=>c.map (fun r=>(r.headD 0,r.tail.map (fun i=>primes[i]!))))
  apply checked_segments (lo:=(5/8-1/1000000000000000:ℚ)) (hi:=(5/8+1/1000000000000000:ℚ)) (by norm_num) dis lp rp leq req low high live (close8p21 dis lp rp leq req low high) [3,5,7,13,17,11,37,47,23,83,71,313,484415971,6426854601,6614312927,7184800973,10470730265,32587399361] blocks
  · decide +kernel
  · intro k h
    change k<23 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9000000 in
theorem close8p19 : ¬∃s∈([([3,7,31,127,223,383,991,1531,3061,6121,12241,391711],[8191]),([3,7,31,127,223,383,991,1531,3061,6121,12241,524287],[8191]),([3,7,31,127,223,383,991,1531,3061,6121,12241,1566847],[8191]),([3,7,31,127,223,383,991,1531,3061,6121,12241,1767943],[8191]),([3,7,31,127,223,383,991,1531,3061,6121,12241,2029567],[8191]),([3,7,31,127,223,383,991,1531,3061,7927],[]),([3,7,31,127,223,383,991,1531,3061,8191],[]),([3,7,31,127,223,383,991,1531,7927],[]),([3,7,31,127,223,383,991,1531,8191],[]),([3,7,31,127,223,383,991,1783],[]),([3,7,31,127,223,383,991,7927],[]),([3,7,31,127,223,383,991,8191],[]),([3,7,31,127,223,383,1531],[]),([3,7,31,127,223,383,1783],[]),([3,7,31,127,223,383,3967],[]),([3,7,31,127,223,743],[]),([3,7,31,127,223,761],[]),([3,7,31,127,223,991],[]),([3,7,31,127,223,1487],[]),([3,7,31,127,223,1523],[]),([3,7,31,127,223,1783],[]),([3,7,31,127,383],[]),([3,7,31,127,433],[]),([3,7,31,127,743],[]),([3,7,31,127,761],[]),([3,7,31,127,991],[]),([3,7,31,167],[]),([3,7,31,191],[]),([3,7,31,223],[]),([3,7,31,383],[]),([3,7,31,433],[]),([3,7,41],[]),([3,7,47],[]),([3,7,83],[]),([3,7,127],[]),([3,11],[]),([3,23],[]),([7],[])]: List (List ℕ×List ℕ)).map (fun v=>((v.1.getLastD 2,v.1.toFinset),(v.2.getLastD 2,v.2.toFinset))), L.filter (fun q => q ≤ s.1.1) = s.1.2 ∧ R.filter (fun q => q ≤ s.2.1) = s.2.2 := by
  intro live
  let primes : Array ℕ := #[2147483647,1767943,2029567,4261412863,116916223,536866807,16777183,200581207,1048573,6267367,131071,3109213,4194271,233803903,401162407,524287,2096893,67108351,173381161,12838666591,802324813,262111,1048447,64946143,8191,50145301,16381,8522760703,346762321,783421,1566847,2013457,33292033,532610821,2147477503,17043546271,33554167,693524641,14141767,452593663,68718952447]
  let blocks : List (List (ℕ×List ℕ)) := ([[[6669534,15,29,1,2],[26321364,29,8,1,2],[16777217,26,10,21,22],[1566842],[3465182,8],[4151076,1,2],[3762582],[4194304],[6599928,8,1,2]],
    [[9630852,1,2],[10588800],[12626710,9],[14041126],[6491644],[7881400],[45747936,8,1,2,9,6],[16777217,16],[452318920,1,2,9,4]],
    [[16777217],[16777217],[67108865],[560798138],[239635515,16],[45918268,9,6],[67108864,6],[81491684],[55393904]],
    [[707177934,9,6,23,4],[67108865,16],[67108864,6],[74279810],[268435457,16],[55286256],[1171302800,4],[2346902430],[1013772476]],
    [[67108864,6],[70157704],[52969828],[67108865,26,10,21,22],[2097146],[3281658],[5964610,1,2],[5739946],[6992040]],
    [[26317394,1,2],[67108864],[67108864],[67108864,6],[79341226],[67108864,6],[72840180],[14253690,1,2,9],[16777216,9]],
    [[18030150],[17816944,9],[21666566],[16615440],[6545434],[8393432],[6569186,8,30,1,2,11],[9565530,30,1,2,11],[13768260,1,2]],
    [[16777216],[16777216],[10490346,11],[9970198],[12514666,11],[12534272],[9043554],[8311540,1,2],[8692516]],
    [[10451630],[6454506,11],[6218426],[7837602,11],[7174320],[6218426],[4194304,1,2],[4194304],[4194304]],
    [[3621708],[4194304],[8994216,24,10,15,31],[16385],[1048577,24,15],[262142],[1856141],[96689822,8,31,38,6],[4194305,24,10]],
    [[2097146],[3653348],[16777217,24,10],[4026914],[4026914],[117530836,6],[209069086],[135830584],[9358454]],
    [[4191602,26,10,21,15,22,1,2],[65537],[4194305,15],[61463126,21,22,1,2,12],[2099991,8],[4194305],[16777217,8],[61481172,1,2,16,12],[67108865]],
    [[543663895],[9504199700,12,32,17,4,18,39,33,0,3],[27371203],[268435457],[621225003],[1073741825],[2673427231],[34623249466,33,0,3,27,19],[4633188517,34,0]],
    [[10058497275,0],[41248402717],[17179869185],[135234989954,3,27,19],[274877906945,34],[68719476736,19],[68719476736],[274877906944],[200845247028]],
    [[58311999956,19],[60356206916],[34758907694],[32015570840],[21987918640,0],[54062683898,19,35],[54638924288,35],[65068967172],[62296257086]],
    [[13595280874,3],[15343523220],[10477899120],[109589934,36],[126852804],[67108865,8,6],[25689584,12],[37029820],[268435457]],
    [[552266785,8,6],[28187582,12],[39150540],[582722146,12,32,25,23,17,4,18,7,13],[39123821],[1303802602,25,23,4,7,13],[2211983873],[17179869184,4,7,13,0],[1073741825]],
    [[1778434923],[2596146251],[30519461674],[2946978328,7],[5616323990,0],[8392158128],[1545261654],[1446307174],[941443976,23,17,4,14]],
    [[1992519976,17,4,14],[1932587917],[7898440252,14,0],[66373742110,20,0,3,27],[7866375925,0],[26249599347],[72470666875],[151350454026,40],[170080155056]],
    [[68719476736],[11613928508,3],[13101722076],[2650837800,20],[3175406342],[1898679154,4,14,5],[6604488554,14,5,0],[25080821662,5,20,0,3],[6362570863,0]],
    [[18825749591],[17179869185,0],[243341736624,3],[73518554503],[68719476736,3],[147619255402],[35539249504],[17158777820,0,3],[24951724438,3]],
    [[33003599306],[17179869184],[9365552924,3],[10309640040],[2487289148,5,20],[3237176670,20],[4055277328],[2943555304],[2306544572]],
    [[1184709150,14],[1389948276],[1066598066],[930642448,17,4,18,7,13],[1591689964,4,18,7,13,5],[3678059216,7,5],[7729748182,5,0],[20269965632,0,3],[46063472464,3]],
    [[68719476736],[26595124382],[11311443460,3],[12718053900],[4294967296,0],[5338827090],[1718457752,28,5],[2489553836,5,37],[3505546978,37]],
    [[4294967296,0],[5399040694],[3209664584],[2148223484],[1981610372,5],[2430091716],[1851641864,5],[2237495516],[1816028180]],
    [[1120110608,7],[1216475198],[799160984,28],[933642646],[961394030],[929733176],[913077504,4,18,7,13],[1094762982,7,5],[1180843770,5]],
    [[1326754210],[1196417086],[779837478,28],[907375360],[939001396],[908775060],[735454620,7],[723396246],[451742974]],
    [[552478590],[541874414],[109532610,36,25],[126776006,25],[118085906],[100416336]]] : List (List (List ℕ))).map (fun c=>c.map (fun r=>(r.headD 0,r.tail.map (fun i=>primes[i]!))))
  apply checked_segments (lo:=(5/8-1/1000000000000000:ℚ)) (hi:=(5/8+1/1000000000000000:ℚ)) (by norm_num) dis lp rp leq req low high live (close8p20 dis lp rp leq req low high) [3,5,7,13,11,17,29,19,23,43,71,31,4786616502221743507943,16088609759424661487401451,26423251651947646075434321,2067753551909308492103240365,304887203541891133782477322933,875996459788365074284163041568849801] blocks
  · decide +kernel
  · intro k h
    change k<28 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9000000 in
theorem close8p18 : ¬∃s∈([([3,7,31,127,223,383,991,1531,3061,6121,12241,131071],[8191,524287]),([3,7,31,127,223,383,991,1531,3061,6121,12241,131071],[8191,1048447]),([3,7,31,127,223,383,991,1531,3061,6121,12241,391711],[8191]),([3,7,31,127,223,383,991,1531,3061,6121,12241,524287],[8191]),([3,7,31,127,223,383,991,1531,3061,6121,12241,1566847],[8191]),([3,7,31,127,223,383,991,1531,3061,6121,12241,1767943],[8191]),([3,7,31,127,223,383,991,1531,3061,6121,12241,2029567],[8191]),([3,7,31,127,223,383,991,1531,3061,7927],[]),([3,7,31,127,223,383,991,1531,3061,8191],[]),([3,7,31,127,223,383,991,1531,7927],[]),([3,7,31,127,223,383,991,1531,8191],[]),([3,7,31,127,223,383,991,1783],[]),([3,7,31,127,223,383,991,7927],[]),([3,7,31,127,223,383,991,8191],[]),([3,7,31,127,223,383,1531],[]),([3,7,31,127,223,383,1783],[]),([3,7,31,127,223,383,3967],[]),([3,7,31,127,223,743],[]),([3,7,31,127,223,761],[]),([3,7,31,127,223,991],[]),([3,7,31,127,223,1487],[]),([3,7,31,127,223,1523],[]),([3,7,31,127,223,1783],[]),([3,7,31,127,383],[]),([3,7,31,127,433],[]),([3,7,31,127,743],[]),([3,7,31,127,761],[]),([3,7,31,127,991],[]),([3,7,31,167],[]),([3,7,31,191],[]),([3,7,31,223],[]),([3,7,31,383],[]),([3,7,31,433],[]),([3,7,41],[]),([3,7,47],[]),([3,7,83],[]),([3,7,127],[]),([3,11],[]),([3,23],[]),([7],[])]: List (List ℕ×List ℕ)).map (fun v=>((v.1.getLastD 2,v.1.toFinset),(v.2.getLastD 2,v.2.toFinset))), L.filter (fun q => q ≤ s.1.1) = s.1.2 ∧ R.filter (fun q => q ≤ s.2.1) = s.2.2 := by
  intro live
  let primes : Array ℕ := #[116916223,2147483647,4194271,536866807,100278271,16777183,2096893,2199006445567,1048573,33554167,3109213,64946143,33292033,226296703,8588877823,2128155213823,67108351,51342474751,1767943,2029567,3285918384061,1604452351,1810373623,6417809407,4261412863,1642959192031,391711,1566847,2147477503,1048447,26287347072487,452593663,1073733343]
  let blocks : List (List (ℕ×List ℕ)) := ([[[24754741,29,8],[44266708,26,27,18,19,10,2],[4836593,8,6],[11422357,6],[16777217],[6796011],[107154323,8,6,5],[26066812,18,19,2],[67108864,2,12]],
    [[340216558,9],[928811690,13],[1073741824],[67108864],[67108864,2,12],[193839424,9,11],[268435456,11,0],[268435456,0],[302165338]],
    [[268435456],[227840224],[66584066],[37818710],[67108864,18,19,2,12],[67108865,5],[77081013],[88418749,5],[259119479]],
    [[167907294,9],[223937102],[66584066],[268435457],[424916801,8,6,5],[19050920,10,2],[23155756,2],[42886354],[26603084]],
    [[44068174,10,2],[110594696,2],[93882789,5],[268435457],[83459994,9],[98822736],[540510028,10,2,12,16,4,13],[40603335],[67108865]],
    [[3195393006,4,13],[2337218205],[18572928592,21,22,1,23],[135870100000,22,1],[22540929073,1,14],[667420174882],[33545747227],[29828589547,14],[52711539111]],
    [[75370676440,1,23],[40546236769,14],[68719476737],[607053637880],[68719476736,23],[177565518232],[24475547468],[1073741824,4,13,3],[1793903476,13,3]],
    [[3555460596,3],[4341692628,22,1],[5107209052,1],[7498598024],[6212072568],[2267432910],[1105554912,3],[1268863354],[1073741824]],
    [[815103008,13],[1051908838],[635356974],[466091456,10,2,12,11,16,4,0],[43544573,8,6,5],[27066218,2],[45361450],[88194396,2],[275261029,5]],
    [[826208848,9,11,0],[2317449333],[1960990466,0],[17473322174,1],[44442436118],[1073741824],[64456331],[67108865,8,6,5],[29658316]],
    [[75579580,9],[85171918],[74097437],[1073741824,11,4,0],[5895066032,4,0,21,1],[1451409647,8,6,5],[200556542],[200556542],[339645398,0]],
    [[414993488],[1954668433,8,6,5],[233832446],[233832446],[329712868],[7652322402,1],[12306122950],[8894926144],[2256216120,0]],
    [[186921344995,8,6,5,1,14],[233832446],[233832446],[296558834],[51000896948],[345252798070,1,17],[24498787435],[595552644880],[1880000424]],
    [[726938056,16,4,0],[1190310596,4,0,3],[2928220326,0,3],[33508243597,8,6,5,1,14],[233832446],[233832446],[372503556],[169820367658,3,24,17],[8734826939]],
    [[163859420721,14],[1099511627776,17],[12928630057974,25,15,7],[17592186044416,15,7,20],[27616630420540,7,20],[70368744177664,20],[443876074839746,30],[1815984685772382],[47633520216572]],
    [[27051116257204,20],[45975732406828],[22477897586842],[17592186044416,7],[22776233095086],[17592186044416],[203470282636],[65403520645],[4026228662]],
    [[2424476264,3],[3131583712],[1338716956],[1073741824,0],[1517654586],[1054878600],[714062350,4,0],[1073741824,0,3],[1462594802,3]],
    [[1693240972],[1073741824],[1027980302],[607205400,0],[820188088],[582124686],[81120562,2],[604072139,8,6,5],[18925098]],
    [[43400710],[454733618,9,0],[1671222668,0,31],[7735320714,32,1],[14070832294,1],[21427564120],[12478376024],[1629473578],[600774208]],
    [[71316094,9],[79796024],[44277940,26,27,18,19,10,2],[4836257],[106990081],[422345771],[467339698,10,2,12,11,16,4,0],[43517425],[67108865]],
    [[1073741824,11,4,0],[6154974186,4,0,21,1],[1421844697],[1901422467],[8096109454,1],[13239802252],[9372676428],[2293279296,0],[68719476737,28,1]],
    [[68719476736,1],[68719476737],[68719476736],[1905663526],[729978960,16,4,0],[1198485602,4,0,3],[2978195222,0,3],[22639937197,28,1],[1023903570922,3,1,24,17]],
    [[5374826399,1],[11732970739],[22640022557],[65381267229,1],[85411860732],[4398046511104,25,15,7],[4398046511104,15,7],[4885916642554,7],[5496548755406]],
    [[4867912335570],[4398046511104,7],[4708868631062],[4398046511104],[1023973411924,3,24,17],[8062232381],[68719476737],[4398046511104,25,15,7],[4398046511104,15,7]],
    [[4887507371566,7],[5498562025008],[4869491360806],[4398046511104,7],[4710346146818],[4398046511104],[4121317490],[2458635414,3],[3188808938]],
    [[1349066400],[1073741824,0],[1530969380],[1061294140],[716996268,4,0],[1073741824,0,3],[1474957078,3],[1709831764],[1073741824]],
    [[1034071888],[609325614,0],[824061270],[584073086],[81167728,2],[598889269],[71345250,9],[79832530],[4194305,6]],
    [[7524275]]] : List (List (List ℕ))).map (fun c=>c.map (fun r=>(r.headD 0,r.tail.map (fun i=>primes[i]!))))
  apply checked_segments (lo:=(5/8-1/1000000000000000:ℚ)) (hi:=(5/8+1/1000000000000000:ℚ)) (by norm_num) dis lp rp leq req low high live (close8p19 dis lp rp leq req low high) [3,5,7,17,13,11,19,29,31,47,23,43,198707829352291585667,37189023531324589048427733,29344617068821604536014226219,48312021904398429424044554887,231700800982204485474722069909,760801887134071251314197765745] blocks
  · decide +kernel
  · intro k h
    change k<28 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9000000 in
theorem close8p17 : ¬∃s∈([([3,7,31,127,223,383,991,1531,3061],[]),([3,7,31,127,223,383,991,1531,7927],[]),([3,7,31,127,223,383,991,1531,8191],[]),([3,7,31,127,223,383,991,1783],[]),([3,7,31,127,223,383,991,7927],[]),([3,7,31,127,223,383,991,8191],[]),([3,7,31,127,223,383,1531],[]),([3,7,31,127,223,383,1783],[]),([3,7,31,127,223,383,3967],[]),([3,7,31,127,223,743],[]),([3,7,31,127,223,761],[]),([3,7,31,127,223,991],[]),([3,7,31,127,223,1487],[]),([3,7,31,127,223,1523],[]),([3,7,31,127,223,1783],[]),([3,7,31,127,383],[]),([3,7,31,127,433],[]),([3,7,31,127,743],[]),([3,7,31,127,761],[]),([3,7,31,127,991],[]),([3,7,31,167],[]),([3,7,31,191],[]),([3,7,31,223],[]),([3,7,31,383],[]),([3,7,31,433],[]),([3,7,41],[]),([3,7,47],[]),([3,7,83],[]),([3,7,127],[]),([3,11],[]),([3,23],[]),([7],[])]: List (List ℕ×List ℕ)).map (fun v=>((v.1.getLastD 2,v.1.toFinset),(v.2.getLastD 2,v.2.toFinset))), L.filter (fun q => q ≤ s.1.1) = s.1.2 ∧ R.filter (fun q => q ≤ s.2.1) = s.2.2 := by
  intro live
  let primes : Array ℕ := #[116916223,4194271,1767943,2029567,33554167,64946143,2147483647,524287,33292033,16777183,536866807,6267367,131071,1048573,3109213,100278271,2147477503,16381,1566847,226296703,67108351,4261412863,51342474751,262111,1048447,524221,7927,8191,12241,391711,2096893,783421,1604452351,6121,783487,24481,97927,43675441,50138623]
  let blocks : List (List (ℕ×List ℕ)) := ([[[151816,33,26,27],[65537,27],[249570,26,28],[246067,17],[988994,28,12],[108401],[1557610,7],[2195222,34,13],[2485374,13]],
    [[2757728],[2405012],[4124794,35,36,12,29,7,18,2,3],[262145,17,12],[808706,12],[1216038,7],[1650676],[360587],[1152199,17,12,23,7]],
    [[317334,12],[467390],[6752038,7,2,3],[27377542,13,2,3],[71818409,23,24,1],[6017212,2,3],[5800950],[7064436],[27373246,2,3]],
    [[68945690],[67108864],[242939916,2,3,37,38,0],[21531695],[26788807],[268435456],[268435456,0],[283322830],[268435456]],
    [[68979756,9],[92835776],[67108864,9],[81545958],[6651788],[8524516],[5484397,25,7],[21881436,12,7,2,3],[1048577,7]],
    [[2304853,13],[3178057],[5486203],[67108864],[67086610],[21888624,12,2,3],[1487397],[67108864],[67108864]],
    [[4194305,24,13],[4752371,13,30],[10963499,30],[16777217],[6630891],[4752047],[4194305,17,23,7,24],[377342],[16777216,29,7,18,2,3,14,1]],
    [[5714051,25,7],[26297564,7,31,2,3,1],[5716013],[16777217,7],[16777216,2,3,1,11],[19375242,1,11],[27239804,11],[37398982],[24015386]],
    [[22254138,1,11],[30289774,11],[39941506],[27058010],[17345984,11],[20131904],[16777216],[67108864,1,8],[397057622,4]],
    [[1089561060,19],[1558567768],[67108864],[67108864,1,8],[207370498,4,5],[268435456,5,0],[294076084,0],[336380504],[268435456]],
    [[246766248,0],[268435456],[67108864],[38306376],[26305870,31,2,3,1],[23714139,13],[45713124,2,3,1,11],[268435457],[698950132,1,11,8,5,20,0]],
    [[67108865],[77667945],[4294967296,5,0,6],[1073741825],[2674617751],[5969869510],[1148902124,20,0],[5626850602,0,10,6],[2459636059]],
    [[11822239938,6,21],[17179869184,21],[19148895132],[13726244026],[7770196716],[2258664430],[1117067482,0,10],[2138834206,10],[2670858482]],
    [[1246776930],[996948750],[75146746,11,4],[187636096,4],[260461628,0],[268435456],[84622642],[67108864,8],[66584066]],
    [[67108864,1,8],[399437982,4],[1107674604,19],[1595898858],[67108864],[67108864,1,8],[207888112,4,5],[268435456,5,0],[295118126,0]],
    [[337744612],[268435456],[247499562,0],[268435456],[67108864],[38324002],[16777217,25],[17068786,13,18,2,3,14,1],[53050520,18,2,3,14,1]],
    [[67108865],[268435457],[551696368,14,1,8,5,20,15,0],[21842689],[40030695],[1132764192,5,15,0],[6049075796,15,0,32,16,6],[1073741825],[1142658095]],
    [[7454273890,16,6],[9019727246,6],[13700971006],[10823666192],[7040697684,6],[10105406592],[8448833258],[2602921032,0],[45432372632,16,6]],
    [[354568178310,6,22],[17179869185],[541571133682],[425471764732,22],[649861916008],[2197127986],[853946152,20,15,0],[1379747006,15,0,10],[3233523798,0,10]],
    [[98253435348,10,16,6,21],[4294967297,6],[10234697013],[35633541649,6],[98253971242,21],[924076175420,22],[2266811245250],[35633964567],[924028775814,22]],
    [[2266526039980],[4294967296,16,6],[4294967296,6],[4933053360],[4559027706],[2714514404,10],[3439035452,32],[3776295210],[1545213540]],
    [[1075099356,0],[1742870628],[1073741824],[839134002,15,0],[1073741824,0,10],[1682264610,10],[1934887186],[1145204438],[1073741824,10]],
    [[1073741824],[715778206,0],[960891450],[686713812],[101097184,1],[316173159],[85398990,4],[95529532],[31256050,2,3,1]],
    [[74272784,1,9,8],[419982558,9,4],[1073741825],[1073741824,19],[1136981070],[95386680,8],[89069172],[67108864],[70136318,1,9,8]],
    [[231279956,9,4,5],[393898590,4,5,0],[771038984,5,0],[1204794520,0],[2111323688],[1063184248],[527101646,0],[649019080],[458222910]],
    [[268435456,5,0],[318580330,0],[359383200],[292047340],[268435456,0],[268435456],[84929896,8],[79192618],[67108864]],
    [[45331694,9],[51082724],[23796872,14,1],[30839102,1],[57061046,9],[67108864,4],[67108864],[33221146],[26276614,14,1]],
    [[33798914,1,9],[56606780,9],[67108864,4],[67108864],[37584784],[35558754,9],[39003174],[18442516,1],[23639814]],
    [[20554016],[26054858,2,3,1],[67108864,1,8],[337688902,4],[910211566,19],[1073741824],[67108864],[67108864,1,8],[193180340,4,5]],
    [[268435456,5,0],[268435456,0],[300566804],[268435456],[226930188],[66584066],[37793554],[19042940,14,1],[23140036,1]],
    [[42832468],[26587522],[21902936,14,1],[27050110,1],[45316224],[29642842],[16777216,1],[18917220],[17131870]]] : List (List (List ℕ))).map (fun c=>c.map (fun r=>(r.headD 0,r.tail.map (fun i=>primes[i]!))))
  apply checked_segments (lo:=(5/8-1/1000000000000000:ℚ)) (hi:=(5/8+1/1000000000000000:ℚ)) (by norm_num) dis lp rp leq req low high live (close8p18 dis lp rp leq req low high) [3,5,7,13,17,11,29,19,43,23,47,31,258274248061884506604879,403266415179426797359115,855756152573620824270493,12964407434767963894861297,19501542560114017754230231,25774759536771651102095723417] blocks
  · decide +kernel
  · intro k h
    change k<31 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9000000 in
theorem close8p16 : ¬∃s∈([([3,7,31,127],[]),([3,7,31,167],[]),([3,7,31,191],[]),([3,7,31,223],[]),([3,7,31,383],[]),([3,7,31,433],[]),([3,7,41],[]),([3,7,47],[]),([3,7,83],[]),([3,7,127],[]),([3,11],[]),([3,23],[]),([7],[])]: List (List ℕ×List ℕ)).map (fun v=>((v.1.getLastD 2,v.1.toFinset),(v.2.getLastD 2,v.2.toFinset))), L.filter (fun q => q ≤ s.1.1) = s.1.2 ∧ R.filter (fun q => q ≤ s.2.1) = s.2.2 := by
  intro live
  let primes : Array ℕ := #[2029567,4194271,524287,29212543,33554167,64946143,1048573,67108351,1811527,228223,262111,1048447,25083391,2096893,33292033,131071,16381,16777183,28984447,991,1783,524221,2147483647,57968893,3135487,7927,8191,57968863,223,383,433,743,761,1777,1531,3061,195967,4261412863,7419985921,3034441,167,191,2671,3463,1487,1523,3967,48991,536866807,802668511]
  let blocks : List (List (ℕ×List ℕ)) := ([[[2070,40,41,28,29,30,31,32,19],[4194,19],[6476,42],[8114],[4434,28,30,19,33],[4097],[9208,43],[11830],[6152,33]],
    [[5886],[4096],[4096,29,31,32,19,44,45,20],[9142,19,34,20,46],[16384,34,20,25,26],[44034,20,35,25,26],[16385,26],[1076068,35,25,47,15,36,9,2],[18285]],
    [[65537,16],[154377],[1491587,16,15,10,2],[312438,15],[458920,9],[510216],[5063978,9,2,8,0],[15784037,10,2,11,1],[6170286,2,0]],
    [[20965600,6,0],[268435456,0,12,3],[25507373,21,1],[16777216],[67108865,4],[71131937],[452293602,3],[1410621668],[401169718]],
    [[43362520,17],[49797938],[7617752],[16780736,0],[34725354],[238912032,2,0,12,3],[5477951,13],[8134179],[25478777,13,1]],
    [[268435456,12,3,5],[570467438,3,5],[17179869185,1,7,22],[74255614],[1239586390,5],[10758344601,48,22],[23443570154,49,22,37,38],[20579930957,22],[1331235100507]],
    [[70843546050,37,38],[312406344830],[108444364530],[35728166220],[21909054154],[22227078713],[109822156439],[1073741824],[475026636,5]],
    [[875036636],[304664302],[67108865,4],[70909991],[364738488,3],[1157229332],[323218006],[16777217],[15971608,6,8,0]],
    [[35287902,8,0],[195595648,0,12,27],[26741931,10,11,1],[5213460],[33626052],[67108865,4],[81642711],[272580758,27],[386029956]],
    [[247866908],[141737494,12,18,5],[197552510,18,5],[239744748,23,5],[268435456,5],[314629602],[268435456],[232987450],[150087244,23,5]],
    [[179062990,5],[216342928],[175424576],[159098168],[16777216,0],[33634152,17],[38452092],[19460416],[4602018,0]],
    [[5674198],[5999574],[19263567,21,2],[12770274,15,9,2,8,0],[1048577,2],[2983937,6],[4194305],[2983697,2],[15805481,6]],
    [[236885034,0,12,3],[25525363],[360035174,3],[1111174094],[319519128],[19285871],[16777216,0],[25189202],[16777216]],
    [[12772722,15,9,8,0],[1743449],[4194305,6],[5479201],[16777216,0],[25201906],[16777216],[4330777,11,6],[8954021,6,13]],
    [[38461929,13],[101820470,15,9,8,0,12,18],[4193787],[4193787],[28256343],[35743367],[136434594,18],[144978228,23],[183149016]],
    [[97848902],[16777217],[8952873],[2762606,36,9,2],[6231418,9,2,8,0],[8755201,16,10,2,11],[456446],[7567036,2,0],[23906444,6,0,1]],
    [[204617330,0,1,3,14,7],[16777217,21],[16777216,1],[19564826],[67108865,21],[16538198],[268435456,14,7],[286586990],[282609686]],
    [[229213482],[234395960],[46948572,1,17],[70623034,17,3,4],[85644636,3,4],[97562626,4],[111011776],[95837020],[78533878,4]],
    [[87020198],[77411886],[53145212],[31352344],[9300912,1],[10460762],[19931354,0,1],[39159764,1],[67108864,3,4]],
    [[67108864,4],[72640452],[67108864],[26142982],[171027732,2,0,1,3,14,7],[4194305,13],[4284791],[16777217,13],[197784364,1,3,14,5,7]],
    [[67108865],[268435456,14,5,7],[298424234,5],[418655544],[293019722,7],[374858140],[290905326],[225088942,5],[268435456]],
    [[233310008,7],[268435456],[231967558],[67108865,13],[67108864,3,4],[67108864,4],[68638612],[67108864],[241813908,14,7]],
    [[268435456],[268435456],[184113570],[196003826],[16777216,6,8,0,1],[38914522,8,0,1],[151778172,0,1,27,7],[16777217,16,10,11],[4059134]],
    [[6412416],[38037898,1],[67108864,4],[67108864],[67108865,16,10,11],[8388542],[8388542],[25638174],[174641048,7]],
    [[200764232],[171130346],[125604626,1,18,14],[268435457,16,10,11],[8388542],[8388542],[28592148],[127734716,23],[143550416,5,7]],
    [[161385982,7],[183443784],[160742504],[124193866],[63439044,18],[58170876],[19638792,0,1],[38046192,1,17],[67108864,17,4]],
    [[67864050,4],[75498968],[67108864],[42911822],[25641940],[22269708,1],[28596052],[18018120],[6020648,0]],
    [[7390962],[7361530],[5088076,2,0],[11861170,6,0,39,24,1],[17937842,0,39,24,1],[28394378,24,1],[45600668,1],[67616510,3,4],[74833722,4]],
    [[82500176],[73814280],[39550618],[19833328,1],[25974592],[23551950,1],[30745444],[21827446],[15679170,24,1]],
    [[16777216,1],[19330454],[16777216],[11807358,1],[13741560],[14080546,1],[16370418],[13445464],[5817262]],
    [[4194304,6,8,0],[4402538,8,0],[4194304,0],[4538580],[4839992],[4183950,0],[4194304],[4194304],[1638324,9,2]],
    [[2971542,2],[4395658,6,0],[5561320,0],[6444226],[4929472],[2544942,6],[2896430],[1525656,2],[2331018,6]],
    [[2622514],[1543018]]] : List (List (List ℕ))).map (fun c=>c.map (fun r=>(r.headD 0,r.tail.map (fun i=>primes[i]!))))
  apply checked_segments (lo:=(5/8-1/1000000000000000:ℚ)) (hi:=(5/8+1/1000000000000000:ℚ)) (by norm_num) dis lp rp leq req low high live (close8p17 dis lp rp leq req low high) [3,5,7,13,11,17,23,29,19,31,59,2,25682172255605,166252324528526,2560486964648987,49112935334537053,74077397555795349,1047787087179434069] blocks
  · decide +kernel
  · intro k h
    change k<33 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9000000 in
theorem close8p15 : ¬∃s∈([([3,7,31,61,1951,8191,16381,21503],[]),([3,7,31,61,1951,8191,21503],[]),([3,7,31,61,1951,15607],[]),([3,7,31,61,1951,21503],[]),([3,7,31,61,2687],[]),([3,7,31,61,2927],[]),([3,7,31,61,3583],[]),([3,7,31,61,6143],[]),([3,7,31,61,8191],[]),([3,7,31,83],[]),([3,7,31,127],[]),([3,7,31,167],[]),([3,7,31,191],[]),([3,7,31,223],[]),([3,7,31,383],[]),([3,7,31,433],[]),([3,7,41],[]),([3,7,47],[]),([3,7,83],[]),([3,7,127],[]),([3,11],[]),([3,23],[]),([7],[])]: List (List ℕ×List ℕ)).map (fun v=>((v.1.getLastD 2,v.1.toFinset),(v.2.getLastD 2,v.2.toFinset))), L.filter (fun q => q ≤ s.1.1) = s.1.2 ∧ R.filter (fun q => q ≤ s.2.1) = s.2.2 := by
  intro live
  let primes : Array ℕ := #[524287,1048573,131071,8191,16381,31231,127,676861,28663,262111,524221,4194271,1048447,338431,249727,2096893,5414887,7337983,991,172021,46831,33554167,24571,86011,688087,21503,3583,16777183,6143,10247,331,661,1321,3967,7933,63463,2647,7927,1327]
  let blocks : List (List (ℕ×List ℕ)) := ([[[361770,23,2],[557002,2,19,14],[1048576,19,14,0],[1291070,14,0],[1907384,0],[3085892,1],[3618316],[1907402],[1126628,0]],
    [[1626766,24],[1844844],[1227092],[762840,14],[1023338],[684168],[626448,14],[742926],[155748]],
    [[66096,25],[65536],[61324],[25214,3],[61470,4],[65536,5],[70250],[23002,26,3],[65536,3,8]],
    [[369232,4,8,20,2],[262145,6,2],[32762],[422347],[4194304,20,2,9,0,12],[262145,6,2],[93662],[857047],[1048577,6,0]],
    [[262142],[4179315,1],[4194305],[4194305,6,2,0],[524222],[2098562,10,0],[3149098,0],[5376074,1],[7911108]],
    [[4194304,1],[4194304],[11225260,10],[16777217,1],[31305060],[14960444,12,1],[41675700,1,15,27],[4194305,6,2],[2097146]],
    [[2797908],[1073741825,6,2],[4193786],[4193786],[49335206],[41663262],[5931650,15],[7761212],[1048576,2,9,0]],
    [[2048930,9,0],[4006226,10,0],[5064768,0],[15977910,1,11,17],[35318676,11,17],[61003096,17],[77330484,21],[87402020],[46512124]],
    [[16777216,17],[17463412],[16777216],[6330480,1],[9067654,11],[10166622],[3388910,12,1],[4042190,1],[4194304,15]],
    [[4357180],[4042098],[1048576,10,0],[1235126,0],[2049112],[1646794],[1182468],[643332,9],[759902]],
    [[78032],[53164,4],[65536],[29246,28,3],[48474,3],[82412,4,22,8,5],[120208,22,8,5],[173150,8,5],[262144,5,2]],
    [[375006,2],[570830],[298260],[262144,2],[286024],[162906,5],[241702],[158284],[104268,8,5]],
    [[134950,5],[184878],[131762],[100466,5],[125746],[98688],[55508,4],[65536,8,5],[65536,5]],
    [[69878],[65536],[22788,3],[39552,4],[46582],[28204,29],[20494],[2224,6,30,18],[1025]],
    [[4756,31,18],[17962,18,32,33,3],[4097,6],[1982],[16385,6,3],[2642],[65537,4],[262145,2],[343689]],
    [[41374,34,3],[65536,3],[386230,4,35,2],[65537,6],[32762],[783670,2,9,13],[1336148,9,13,0],[1960890,13,10,0],[3074114,10,0,7]],
    [[4194304,0,7],[8121176,7,1],[16777216,1,11,16],[66703364,11,16],[155678658,16,21],[67108865,6],[10829774],[202701598],[109760964]],
    [[19702666,16],[24084342],[18711954],[13253626,11],[15740588],[5531278],[4576358,7,1],[6913524,1],[10313508,11]],
    [[11759282,16],[13191672],[5853754],[4194304],[2559194,0],[4194304,1],[4480460],[3198870,1],[3774630]],
    [[1773852,0,7],[2811922,7,12,1],[3549142,12,1],[4194304,1,15],[4194304,15],[4625682],[4194304],[4194304],[3247396,1]],
    [[3842382],[3247336],[2121308,12],[2428392],[1986614],[1043712,13],[1048576,10,0],[1098240,0],[1773988,7]],
    [[2121502,1],[2428602],[1464286,7],[1693226],[971048],[682586,9,13],[815284,13],[959792],[781042]],
    [[85746,4],[152080],[37114,4],[45752],[11874,36],[16384,37,3],[17990,3],[37196,4],[45878]],
    [[26742],[3088,38],[4096]]] : List (List (List ℕ))).map (fun c=>c.map (fun r=>(r.headD 0,r.tail.map (fun i=>primes[i]!))))
  apply checked_segments (lo:=(5/8-1/1000000000000000:ℚ)) (hi:=(5/8+1/1000000000000000:ℚ)) (by norm_num) dis lp rp leq req low high live (close8p16 dis lp rp leq req low high) [3,5,7,13,11,17,19,41,23,31,59,29,3628734,4391783,123029629,123819385,463923271,3387466069] blocks
  · decide +kernel
  · intro k h
    change k<24 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9000000 in
theorem close8p14 : ¬∃s∈([([3,7,31,61,1951,3583],[131071]),([3,7,31,61,1951,6143],[]),([3,7,31,61,1951,8191],[]),([3,7,31,61,1951,15607],[]),([3,7,31,61,1951,21503],[]),([3,7,31,61,2687],[]),([3,7,31,61,2927],[]),([3,7,31,61,3583],[]),([3,7,31,61,6143],[]),([3,7,31,61,8191],[]),([3,7,31,83],[]),([3,7,31,127],[]),([3,7,31,167],[]),([3,7,31,191],[]),([3,7,31,223],[]),([3,7,31,383],[]),([3,7,31,433],[]),([3,7,41],[]),([3,7,47],[]),([3,7,83],[]),([3,7,127],[]),([3,11],[]),([3,23],[]),([7],[])]: List (List ℕ×List ℕ)).map (fun v=>((v.1.getLastD 2,v.1.toFinset),(v.2.getLastD 2,v.2.toFinset))), L.filter (fun q => q ≤ s.1.1) = s.1.2 ∧ R.filter (fun q => q ≤ s.2.1) = s.2.2 := by
  intro live
  let primes : Array ℕ := #[1048573,524287,917503,131071,499423,127,688087,873991,8191,67108351,1376173,4194271,524221,5504671,786431,786271,262111,21503,15607,63926143,1048447,24571,16381,172031,393143,1834993,1376003,172021,2096893,6143,28663,85991,249727,749183,3995647,7337983,33554167,44027897,95895551,11007793,86011,22018687,536866807,44037373]
  let blocks : List (List (ℕ×List ℕ)) := ([[[2705959,1],[12427095,0,11],[268435457,11,9],[71274722,29,8,18,30,31,32,33,14,34,35],[8388543],[8388543],[8388543],[8388543],[8388543]],
    [[8388543],[10172371],[11061579],[215017913,36],[331023729],[268435456,37,38],[306087104],[268435456],[293935741]],
    [[16777217],[144830,8,18,21],[262145,5,3],[16382],[1048577,1],[1491007],[333788,21,3],[16777216,3,4,1,15,7,2],[262145,5,8]],
    [[262142],[262142],[4194305,5,8,3,1],[998846],[998846],[2320072,1,15,2],[4194304,15,2,0],[5218588,2,0],[8096962,0]],
    [[15649856],[7574726],[4926298,0],[6974112],[4727976],[3076584,2],[4194304],[2939490],[16777216,15,2]],
    [[16777217,0],[25362518,2,39],[16777217],[22015586],[33385561,0],[18319204],[4194305,5,8,3],[1048574],[1048574]],
    [[3037660,15,7,2,0],[4004618,7,2,0],[4194304,0],[4194304],[4194304,0],[5289812],[4194304],[2910476,0],[3786252]],
    [[3830226,0],[4194304],[3709254],[16777217,5,8,3,1],[1572542],[1572542],[2032956,7,2],[1747982],[2493340]],
    [[9572812,7,2],[21186704],[27786970],[16777217,5,8,3,1],[1747982],[1747982],[1747982],[5792068],[16777217,5,8,3,1]],
    [[1835006],[1835006],[1972176],[8359682],[564938],[262144,3],[309504],[129500,18,22,17],[262144,22,17,3]],
    [[1025472,17,3,23,24,4],[65537,5],[43006],[1630696,23,24,4,1,14],[2479924,4,1],[3595908,1],[5532446,0],[7514950],[4194304,0]],
    [[4288468],[1645906,4,1],[2072864,1,2],[3441488,2,0],[4194304,0],[4194304],[4117120,25],[3709884],[2413682]],
    [[2559592,7,2,0],[2398954,0],[2799210],[2974494,0],[3466110],[2915422],[1948864,1,14,2],[2872518,14,2,0,26],[3388168,2,0]],
    [[4004298,0],[4194304],[3915300,25],[3669986],[3303452,0],[3802612],[3242646,26],[2752006],[2752006]],
    [[2224490,2],[2531354],[2180436],[2317196,14,7,2,0],[2641490,7,2,0],[2518382,0],[2862078],[3001550,0],[3408030]],
    [[2951266],[2170806,0],[2421456],[2589714,0],[2886782],[2552194],[1819318,7],[1747982],[1048576,4,1]],
    [[1048576,1],[1573012],[1314290],[918910],[1048576,1],[1251216],[398104,40,3],[648066,3,27,16],[1054106,27,16,4,1]],
    [[1708392,16,4,1],[2882694,4,12,1],[4194304,12,1],[5896768,1],[18618128,0,11,13],[106609514,11,13,41],[67108865,5],[8388542],[881040124,19,9]],
    [[1778039954,9],[1073741825,5],[134216702],[1668040246,42],[1974829030],[140662260,43,19,9],[167396844,19,9],[192616038,9],[224890324]],
    [[191249768],[158050920,9],[179146902],[157129836],[23929130,13],[30574610],[22407508],[7370308,0],[11364186,11,13]],
    [[13144972,13],[14927262],[12672256],[4194304,1],[7121722,0],[10783806,11],[12374610,13],[13941668],[4240972,0]],
    [[5316006],[2172962,1,20],[3665772,20,0],[4194304,0,28],[4327794,28],[4825792],[4194304],[4194304],[2496320]],
    [[2681618,20,0],[3074846,0],[3603138],[3074790],[1408006,4,12,1,6],[1709168,12,1,6],[2146588,1,6],[3605980,6,0],[4194304,0,10]],
    [[4748060,10],[5737902],[4505244],[4194304],[2666494],[2683148,6,0],[3332984,0,10],[3962788,10],[4194304]],
    [[3792206],[3076802],[2023274],[1692048,1,6],[2649480,6,0],[3281192,0,10],[3889786,10],[4194304],[3725300]],
    [[3032612],[1999326],[2115006,6,0],[2499082,0],[2837178,10],[3163252],[2352232],[1614484],[1214288,1]],
    [[1774764,6],[2037532],[1507000,6],[1692320],[944630,16],[1048576,4,12,1],[1073588,12,1],[1294514,1],[2173164,0]],
    [[2496544],[1725974],[1064568,1],[1708518],[1419392],[816246],[710684,16],[855690],[289782]],
    [[255968,17]]] : List (List (List ℕ))).map (fun c=>c.map (fun r=>(r.headD 0,r.tail.map (fun i=>primes[i]!))))
  apply checked_segments (lo:=(5/8-1/1000000000000000:ℚ)) (hi:=(5/8+1/1000000000000000:ℚ)) (by norm_num) dis lp rp leq req low high live (close8p15 dis lp rp leq req low high) [3,5,7,11,13,19,2,17,37,23,29,31,89520749999,177532832147,411137977895,1014944872907,2689981312218,34041714692011] blocks
  · decide +kernel
  · intro k h
    change k<29 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9000000 in
theorem close8p13 : ¬∃s∈([([3,7,31,61,1951,3583],[]),([3,7,31,61,1951,6143],[]),([3,7,31,61,1951,8191],[]),([3,7,31,61,1951,15607],[]),([3,7,31,61,1951,21503],[]),([3,7,31,61,2687],[]),([3,7,31,61,2927],[]),([3,7,31,61,3583],[]),([3,7,31,61,6143],[]),([3,7,31,61,8191],[]),([3,7,31,83],[]),([3,7,31,127],[]),([3,7,31,167],[]),([3,7,31,191],[]),([3,7,31,223],[]),([3,7,31,383],[]),([3,7,31,433],[]),([3,7,41],[]),([3,7,47],[]),([3,7,83],[]),([3,7,127],[]),([3,11],[]),([3,23],[]),([7],[])]: List (List ℕ×List ℕ)).map (fun v=>((v.1.getLastD 2,v.1.toFinset),(v.2.getLastD 2,v.2.toFinset))), L.filter (fun q => q ≤ s.1.1) = s.1.2 ∧ R.filter (fun q => q ≤ s.2.1) = s.2.2 := by
  intro live
  let primes : Array ℕ := #[2147483647,4194271,33548287,67108351,1048573,127860223,16777183,100646911,16381,7337983,33554167,25161727,1878523903,262111,1048447,524287,255721471,63926143,131071,536866807,511442941,786431,1375823,1572607,2751647,1073733343,11986147,28663,3995647,2996537,6291437,11006591,15607,249727,894775423,499423,3145721,58701823,352210687,8182546303,127,8191,6143,24571,2147477503,137437872127,85991,2096893]
  let blocks : List (List (ℕ×List ℕ)) := ([[[262145,40,41,18],[7166],[135364,42,32,27],[141117,8],[1431998,32,43,27,18,33,15],[127501],[262145,18],[456215],[262145,18]],
    [[682265],[8774996,33,15,23,28,1],[4194305,15],[259636510,23,1,9,11,3,7,5],[17297177,4],[51223048,1,9],[113479844,9,10],[744851656,10,5],[4294967297,2,44,0]],
    [[744670574,5],[1073741824],[4294967297,0],[8257289263],[6253504407],[1073741824],[143895706],[67108864],[67108865,4,6,2]],
    [[22540750,9],[27896516],[110363761,2],[187442379],[78213187],[267119715,4,6,2],[19705192],[2708690890,11,3,7,5],[297939775,2]],
    [[4294967297,0],[6606795813],[1290241091,2],[962552690,7,5],[1470900042,5,19],[4294967296,19,0],[7137339952,0],[11260815894],[5496423760]],
    [[1774813006],[1231491296,19],[1437592542],[4294967297,2,0],[741151908,5],[1073741824],[6604591351],[18612027721,2,0],[675028554]],
    [[274877906945],[473228731],[414019504,3,5],[673847422,5],[1004822714],[519067930],[268435456,7,5],[298778248,5],[349876812]],
    [[287428044],[268435456,5],[268435456],[268435456],[79589804,4,23,28,1,9,6,11],[12406625],[16777217],[1073741824,1,9,6,11,3,7],[31835585]],
    [[67108865,2],[67108865],[268435457,2],[1073741825],[370814081,2],[1661711810,3],[4294967297,0],[12239914717],[2829004460,7,19]],
    [[4294967297,2,0],[879092698],[12228572153],[3841008830,12],[4278411172],[1661795514],[674949440,9,6,11,10,7,16],[67108865,2],[81803089]],
    [[268435457,2],[4294967296,11,10,7,16,34,12,0],[268435457],[268435457],[1283724917],[17179869184,20,12,0],[17179869185,0],[1099511627776,12,45],[18943492749]],
    [[1421534289904],[22405041168,0],[56206752250],[25017516950],[4294967296,0],[5730167916],[4404096646,0],[5888753896],[5208448646]],
    [[1279538355,2],[1015396932,10,16],[1281679931],[1073741824,20],[1109759336],[4294967296,7,16,34,25,12,0],[1281431011,2],[1015158962,16],[1073741824,20]],
    [[1109475088],[17179869184,20,25,12,0],[17179869185,2,0],[1022885882],[1268436185178,25,12],[14160568343],[18696547797],[40976779580,12,0],[531872908964,0]],
    [[17179869185,2],[4294967294],[273026252410],[22545922164,0],[56950704410],[25163828406],[4294967296,25,0],[5299675802,0],[7832720318]],
    [[5739339998],[4834828404,12,0],[5548899024,0],[7646581820],[6537745632],[4409512738,0],[5896824370],[5214761128],[1015428186,16]],
    [[1073741824,20],[1109796670],[777564328],[173896036,6,11,3],[277122330,11,3,7],[616762460,3,16],[1073741824,16,19],[1123181120,20,19],[1261724990,19]],
    [[1429729978],[1254397624],[1073741824],[701338738],[349228960,7],[422535556],[321364800],[265715940,3],[268435456]],
    [[199780296],[104338550,11],[131630206],[94542278],[13473956,28,1],[16777216,1,9],[16777216,9],[19260236],[16777216]],
    [[16777216,9],[16777216],[10171062,1],[11987984],[10095006],[2742522,15],[4518408,4,23],[6183828,23],[8198788]],
    [[5507396],[2471978,4],[2899142],[287456,27,46,18],[1076258,18,35,15],[4194304,35,15,21,22],[6175434,15,21,22,24,29],[21013214,21,4,22,24,29,36,1],[28374721,8,13,14]],
    [[1572862],[6197392,4],[8797056,1],[9827684],[31545410,4,1],[28397809,47],[89173742,1],[2934442428,10,37,17],[268435457]],
    [[1073741825],[1073741825],[50557874,6],[59527088],[268435456,22,24,29,1,30,31,37,17,3],[14199653,8,13,14],[2751646],[5677348],[67108864,1]],
    [[268435456,10,17],[393552622,17],[639686604],[291891944],[21447811,8,13,14],[5503294],[5503294],[27188782,1],[45706766]],
    [[25510355,8,13,14],[5993074],[5993074],[25882506,1,26],[42132124,26],[53994206],[29920608],[65039579,8,13,14],[8388542]],
    [[8388542],[28031768,30,31],[28853262],[25697792],[81496265,8,13,14],[12582874],[12582874],[20177806],[2056317681,8,13,14]],
    [[22013182],[22013182],[22013182],[308217440,17,3],[406122682,3],[582327616],[400096182],[301743556,3],[389255204]],
    [[298404020],[67108864,1,6],[268435456,6,10,17],[1073741824,10,17,38],[507086763,8,13,14],[67108334],[67108334],[67108334],[26843003516,38,0,39]],
    [[4294967297,8,13,14,0],[704421374],[704421374],[704421374],[5966011917],[102102903330,39],[271482883448],[33766163610],[1323382752]],
    [[394665216,17],[642631256],[292503530],[68848266],[27194078,1],[45721734,6],[55108142],[25887306,1,26],[42144844,26,6]],
    [[54015098,6],[67108864,10],[67108864],[49994006],[29927022],[25240976,1],[40458238],[28036272,31],[25702524]],
    [[12127230,1],[14802144],[6437514],[5503294],[5993074],[7446378,21,4,22,24,36],[14141240,4,1],[27440582,1],[40780778]],
    [[16777216],[11546058,22,24,1],[15914766,1],[16777216],[11689290,1],[14154858],[13388918,30],[12582874],[8167298]],
    [[6889274],[6756822],[4816878],[4194304],[1311842,15],[2209916,21,4],[2680726,4],[3190520],[2545168]],
    [[1731152,21],[2007318],[265634,18],[533636],[468984],[223200]]] : List (List (List ℕ))).map (fun c=>c.map (fun r=>(r.headD 0,r.tail.map (fun i=>primes[i]!))))
  apply checked_segments (lo:=(5/8-1/1000000000000000:ℚ)) (hi:=(5/8+1/1000000000000000:ℚ)) (by norm_num) dis lp rp leq req low high live (close8p14 dis lp rp leq req low high) [3,5,7,11,19,17,13,2,23,41,47,31,8973053449944221426371867401,59406146522457996393705543710,181904894657082709475886755969,2714157162675899734906952182217,451092785396802855551942027617529,18014943762915118530295409225497991] blocks
  · decide +kernel
  · intro k h
    change k<35 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9000000 in
theorem close8p12 : ¬∃s∈([([3,7,31,61,223,383,1531,1951,3061,6121,131071],[127,8191]),([3,7,31,61,223,383,1531,1951,3061,6121,249727],[127,8191]),([3,7,31,61,223,383,1531,1951,3061,6121,524287],[127,8191]),([3,7,31,61,223,383,1531,1951,3061,6121,783487],[127,8191]),([3,7,31,61,223,383,1531,1951,3061,8191],[127]),([3,7,31,61,223,383,1531,1951,3061,15607],[127]),([3,7,31,61,223,383,1531,1951,3061,131071],[127]),([3,7,31,61,223,383,1531,1951,8191],[127]),([3,7,31,61,223,383,1531,1951,15607],[127]),([3,7,31,61,223,383,1531,3061],[127]),([3,7,31,61,223,383,1531,8191],[127]),([3,7,31,61,223,383,1783],[127]),([3,7,31,61,223,383,1951],[127]),([3,7,31,61,223,487],[127]),([3,7,31,61,223,1783],[127]),([3,7,31,61,223,1951],[127]),([3,7,31,61,383],[]),([3,7,31,61,487],[]),([3,7,31,61,853],[]),([3,7,31,61,1951],[]),([3,7,31,61,2687],[]),([3,7,31,61,2927],[]),([3,7,31,61,3583],[]),([3,7,31,61,6143],[]),([3,7,31,61,8191],[]),([3,7,31,83],[]),([3,7,31,127],[]),([3,7,31,167],[]),([3,7,31,191],[]),([3,7,31,223],[]),([3,7,31,383],[]),([3,7,31,433],[]),([3,7,41],[]),([3,7,47],[]),([3,7,83],[]),([3,7,127],[]),([3,11],[]),([3,23],[]),([7],[])]: List (List ℕ×List ℕ)).map (fun v=>((v.1.getLastD 2,v.1.toFinset),(v.2.getLastD 2,v.2.toFinset))), L.filter (fun q => q ≤ s.1.1) = s.1.2 ∧ R.filter (fun q => q ≤ s.2.1) = s.2.2 := by
  intro live
  let primes : Array ℕ := #[4194271,1048573,116916223,524287,16381,783487,2096893,33554167,12535807,16777183,67108351,8191,31231,3995647,1048447,15607,262111,131071,127,249727,2147483647,255721471,24481,524221,127860223,4260888607,4261412863,8588877823,511442941,12241,1951,48991,6121,97927,1783,487,853,1531,2687,3583,6143,21503,499423]
  let blocks : List (List (ℕ×List ℕ)) := ([[[16121964,19,3,5,13,0],[4194305,4,16,3,14],[499454],[16777216,3,5,0],[16777217,23],[18661914,5,1,0],[86128657],[108061280,0,8],[314953499]],
    [[189917862,10],[221220808],[24001506],[85906561,23,3],[11153818,0],[13377188],[11155686,0],[13379876],[19206740]],
    [[18249719,14,1],[86726502,5,0,8],[16777217,1,6],[128374571,6],[58896986,0],[159528482,7],[226972850],[23847289],[461667529,1,6,9]],
    [[19214860],[44955400,8],[57942294],[713134678,8,7,2,24],[268435457],[8396200387,20],[16605147595,25,26],[16463981385],[17179869185,27]],
    [[18298313995],[1073741824,24],[1560529094],[1073741824],[152793456,10],[178143462],[86780414,5,0,8],[16777217],[459640819]],
    [[152960868,10],[178371076],[5957335,6],[9238017],[17098381,4,16,14],[1048574],[6895946,5,1],[12315954,1,13,0],[21311634,13,0]],
    [[29062070,0],[44467984],[28570036],[14559880,0],[16777216],[14435330],[10274440,13,0],[11790328,0],[13718500]],
    [[11708522],[65126080,5,1,13,0,8,9],[15319421,6],[25515249],[17102571,6],[138108929],[161447160,0,8,9,10],[114551807,6],[67108864,8,9,7]],
    [[70775524,9,7],[89694624,7],[103532396],[79119868],[67108864,7],[73274102],[67108864],[328559038,9,10,2],[3664310852,10,2]],
    [[1203142881,6],[134216702],[5930988513,6,20],[233832446],[13587166101,25,26],[12336283103],[17179869185,27],[17179869185],[435060804,2]],
    [[534509926],[382272292],[268435456,10,2],[302401162,2],[347317620],[275917428],[183522834],[147349794,8,9,7],[275013276,9,7,2]],
    [[1155404622,7,2,21],[1073741825,6],[67108334],[2283934030,21],[4126846280,28],[5077686970,20],[6910173492],[1492598730,28],[1747610706]],
    [[465970148,2],[581935472,21],[656651268],[311669066],[262719978,7,2],[317017848,2],[366738318],[268435456],[188805916]],
    [[67939310,9],[85187722],[67108864],[268435456,13,0,10,2],[67108865,4,16,3,14],[7991294],[7991294],[11651884,0],[14100046]],
    [[23261556,0],[35602252],[67108865,4,16,3,14],[8388542],[8388542],[11552178],[22867528],[300587452,2],[358134372]],
    [[268558916],[16777216,0],[20726380],[16777216],[3385424,3,5],[5903748,5,1],[11159168,1],[21380566],[9109196]],
    [[4194304],[2836064,5,1],[3665288,1],[4194304],[3413008],[1913074],[81753],[494481,11,17],[140552]],
    [[1683699,3],[4194305,1],[4194305],[433500],[68986,15,4],[95318,4],[149792,31],[185178],[93630]],
    [[54234],[25472,32,11],[38992,11,29],[65536,29,4,12],[92662,4,22,12],[143334,22,12],[226050,12],[286082,17],[414090]],
    [[200984,33],[230556],[121374,12],[160312],[113756],[82766,12],[99196],[71962],[53080,22]],
    [[64784,12],[65536],[45840,4],[55556],[23680],[16384,30,11],[31780,11,15],[62618,15,4],[65536,4]],
    [[80372],[65536],[38276],[20836],[16384,11],[19604],[6928,34],[10244],[4096,30]],
    [[4428],[4096],[1025,18],[2638,35,36],[4096,37],[4096],[2368],[4097,18],[2350]],
    [[4097,18],[1706],[65536,38,39,40,11,15,41],[16385,18,11],[5374],[625916,15,17,19],[176369,4],[820176,17],[1870284,42,3]],
    [[2718726,3],[4470062,1],[6093632],[3548622,1],[4194304],[1270726,19,3],[2206262,3],[4194304,1],[4382450]],
    [[2123120,1],[2430724],[911480]]] : List (List (List ℕ))).map (fun c=>c.map (fun r=>(r.headD 0,r.tail.map (fun i=>primes[i]!))))
  apply checked_segments (lo:=(5/8-1/1000000000000000:ℚ)) (hi:=(5/8+1/1000000000000000:ℚ)) (by norm_num) dis lp rp leq req low high live (close8p13 dis lp rp leq req low high) [3,5,7,11,13,17,23,19,41,37,31,29,6422345030697,12425105441047,1248046029037786,17336703499826599,41399631508861685,70819984441155242539] blocks
  · decide +kernel
  · intro k h
    change k<26 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9000000 in
theorem close8p11 : ¬∃s∈([([3,7,31,61,223,383,1531,1783,1951,249727,524287],[127,8191,16381,131071]),([3,7,31,61,223,383,1531,1783,1951,524287],[127,8191,16381,131071]),([3,7,31,61,223,383,1531,1783,1951],[127,8191,16381,524287]),([3,7,31,61,223,383,1531,1783,3061],[127]),([3,7,31,61,223,383,1531,1783,8191],[127]),([3,7,31,61,223,383,1531,1951],[127]),([3,7,31,61,223,383,1531,3061],[127]),([3,7,31,61,223,383,1531,8191],[127]),([3,7,31,61,223,383,1783],[127]),([3,7,31,61,223,383,1951],[127]),([3,7,31,61,223,487],[127]),([3,7,31,61,223,1783],[127]),([3,7,31,61,223,1951],[127]),([3,7,31,61,383],[]),([3,7,31,61,487],[]),([3,7,31,61,853],[]),([3,7,31,61,1951],[]),([3,7,31,61,2687],[]),([3,7,31,61,2927],[]),([3,7,31,61,3583],[]),([3,7,31,61,6143],[]),([3,7,31,61,8191],[]),([3,7,31,83],[]),([3,7,31,127],[]),([3,7,31,167],[]),([3,7,31,191],[]),([3,7,31,223],[]),([3,7,31,383],[]),([3,7,31,433],[]),([3,7,41],[]),([3,7,47],[]),([3,7,83],[]),([3,7,127],[]),([3,11],[]),([3,23],[]),([7],[])]: List (List ℕ×List ℕ)).map (fun v=>((v.1.getLastD 2,v.1.toFinset),(v.2.getLastD 2,v.2.toFinset))), L.filter (fun q => q ≤ s.1.1) = s.1.2 ∧ R.filter (fun q => q ≤ s.2.1) = s.2.2 := by
  intro live
  let primes : Array ℕ := #[1048573,524287,131071,8191,783487,33548287,2147483647,33554167,4194271,66572383,16366108543,499711,191060893,228223,12535807,116916223,127860223,15607,48991,31231,16381,6418333183,3135487,4261412863,16777183,14956845271,17042530303,3061,249727,3995647,6121,12241,5975071,7995391,31981567,499423,5590969921,33292033,100335583,2147477503,478619048671,137437872127,195967,15990781,29212543,1781944831]
  let blocks : List (List (ℕ×List ℕ)) := ([[[16790700,0,22],[241373914,22],[67108865,8,37,5],[2376457862,38,16],[8066622035,5,7,9,6],[714828710,16],[1073741824],[714995568,16],[1073741824]],
    [[1357381706,16],[4033926752],[15656339449,23],[17179869185],[68719476736,39,6,25,10],[88771206965,5,7,9,6,23,26],[4294955006],[4294955006],[4294955006]],
    [[68719476736,10],[70883811810],[274877906944,6,10],[39907855503],[1099511627776],[104572110471],[88772081867,5,7,9,23,26],[4294967294],[4294967294]],
    [[4294967294],[277014906848,25,10],[1696355000524,10,40],[274877906945,41],[319408312173],[2179051680894],[1316731381324],[104573931605],[68719476736,10]],
    [[75536398696],[70883393436],[67108865,5],[67108865],[67366075],[25237434],[4194304,0],[4283372],[13724802,27,17,18,2,42,13,28,22,29]],
    [[1048575],[1048575],[1048575],[2415969,0],[2990077],[4194305,0],[4688189],[4297867,0],[6527391]],
    [[4969401,0],[8212977],[16777216,29],[20929676],[16777216],[7344742,30,3,19,2,13,11,1],[57301,3],[262145,20,2],[748458,31,19,2,13]],
    [[215951],[1048577,2,1],[5270387,1],[25088453,0,8],[67108864,13,4,14],[4213283],[16777217,8],[22160937],[96460892]],
    [[40067795,24],[47097827],[1732589],[1260330,13,11,1],[1924598,11,1,4],[2534746,1,4],[4194304,4,0],[4760252,0],[6158048]],
    [[4420742],[3177172],[3122038,4,0],[3898842,0],[4194304],[3668112],[2273672],[1496176,1],[2276198,4,0]],
    [[2663030,0],[3050378],[2553330],[1853956,4],[2102742,0],[2337072],[1029930,11],[1048576,1],[1329530]],
    [[462645],[65537],[262145,3,2],[173508],[479733],[1048577,3,1],[262142],[3478095,0],[4194305]],
    [[4167941,3,2,1],[456446],[3150690,11,1],[4194304,1],[16442788,0],[55629838],[5379552,0],[7918640],[20332329,0]],
    [[31462986,11,32,33],[6821755],[37376446],[46814926,43],[61921910,44],[67108864],[971695119,3,2,1],[999422],[1938860,1]],
    [[3736698,0],[4194304],[7792118],[259117638,0,32,33,24,34],[7813281,3,2],[2097146],[3002252],[67108865,3,2],[11950142]],
    [[11950142],[214816475,3,2],[15990782],[15990782],[846244624,34],[1073741825,3,2],[63963134],[63963134],[338668694]],
    [[87118,20,19],[130488,19,18],[176604,18],[227962],[156548],[105512,18],[121922],[42056,27,3,17],[269432,30,3,17,2]],
    [[65537,3],[1589620,31,17,2,28,1,4],[160575,20],[1048577,2,1],[4194305,1],[9034567,0,8],[16777217,8],[18887973],[10440079]],
    [[1441009],[248419,20],[2653880,2,35,1,4],[6062451,1],[77007456,35,4,8,14],[8483223,0],[16777217],[16777217,0],[170958735,5,9]],
    [[268435457],[145003365],[1739230333,0,24,5,9],[18692178],[349954466,14,7,15],[524581487,5,9],[16076884012,7,15,45,6,36,21],[524701301],[2064806657]],
    [[17242181914,6,21],[68719476736,21],[114296946272],[22215478960],[25268767582,36,21],[26116860038],[31462013412],[14699435378],[17179869184]],
    [[1018571789],[1005171816,15,12],[1384622594,12],[1898265032],[1073741824],[430488242,12],[382121786],[1004819708,14,7,15,12],[268435457]],
    [[1740548051],[1383954554,12],[1896591560],[1073741824],[3003189492,14,7,15,12],[157806217],[457405131],[5408216433,6],[11839346537]],
    [[10512726666,6],[17179869184],[124999408],[4194304,1,4],[9496058,4,0],[23641138,0],[67108865,2,5],[2661598],[67108865]],
    [[16777216],[5181536],[4339316,4,0],[6636598,0],[10979982],[5853212],[3697610]]] : List (List (List ℕ))).map (fun c=>c.map (fun r=>(r.headD 0,r.tail.map (fun i=>primes[i]!))))
  apply checked_segments (lo:=(5/8-1/1000000000000000:ℚ)) (hi:=(5/8+1/1000000000000000:ℚ)) (by norm_num) dis lp rp leq req low high live (close8p12 dis lp rp leq req low high) [3,5,7,13,17,11,23,31,19,29,47,37,1206051754150082879,9844724445293962285,1358682076244034577639,1841919785594683292399,5954088975325257316119,10919752662682286170489] blocks
  · decide +kernel
  · intro k h
    change k<25 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9000000 in
theorem close8p10 : ¬∃s∈([([3,7,13,127],[31]),([3,7,13,191],[31]),([3,7,13,311],[31]),([3,7,13,383],[31]),([3,7,23],[]),([3,7,31],[]),([3,7,41],[]),([3,7,47],[]),([3,7,83],[]),([3,7,127],[]),([3,11],[]),([3,23],[]),([7],[])]: List (List ℕ×List ℕ)).map (fun v=>((v.1.getLastD 2,v.1.toFinset),(v.2.getLastD 2,v.2.toFinset))), L.filter (fun q => q ≤ s.1.1) = s.1.2 ∧ R.filter (fun q => q ≤ s.2.1) = s.2.2 := by
  intro live
  let primes : Array ℕ := #[8191,16381,524287,33548287,127,4194271,16777183,131071,67108351,29212543,1048573,1951,3995647,33554167,66572383,2147483647,223,1783,487,61,991,383,249727,33292033,127860223,100335583,191,1663,31,6007,2601463,6152191,3583,15583,3061,3135487,7927,1531,367,733,83,167,433,751,41623423,853,228223,255721471,511442941,3210739711,311,643,1471,41,47,163,3967,7933,3463,2687,2927,6143,2671,262111,10687,5347,15607,48991,195967,16366108543,764663233,536866807,23895847,2147477503]
  let blocks : List (List (ℕ×List ℕ)) := ([[[4097,19,20],[1024,26,50,21],[1472],[1024],[1114],[16385,36,0],[21505,0],[65537,1],[111795]],
    [[42089,1],[62001],[9494,27],[16384,0],[30444],[2280],[3394,37,27],[4096,27],[4096]],
    [[4096],[1680,28,4,16,38,51],[65],[1025,28],[496,16],[608],[5756,38,52,17],[4097,28,4],[734]],
    [[1480,39],[1976],[11262,17],[18850,0],[39688,1],[49728],[9648],[3916,39],[4496]],
    [[1286],[1024,53,54,19,40,4,41,26,16,21,42],[257,4],[16384,19,55,20,56,0],[419],[1037],[30789,0],[104557,1],[262145,7]],
    [[479859],[18040,57,0],[25202,0],[61426,1],[65536],[37336,1],[46090],[20926],[1025,4]],
    [[4096,19,16,42,43,20],[613],[14455],[6908,43],[65536,58,29,0],[65537,0],[374074,29,7],[68695,1],[144361]],
    [[872294],[370798,0,7],[65537],[860478],[245954,1],[1303912,7,2],[6045612,2,30],[19852718,10,30,5,31],[165566476,30,5,31,3,44,8]],
    [[26343019],[67108865],[289716033],[219805292,44,8],[238931904,8],[268435456],[262852346],[165336284,8],[195428936]],
    [[188864322],[25681370,5],[41601738,6],[49231594],[26007860,31],[32978560],[23672140],[5304690],[2193062,10]],
    [[2522840],[5624,20],[10660,32],[14174,29],[16384,36,0],[16384,0],[22642],[19212],[4886]],
    [[17408,40,4,41,26,16,21,18,45,11,59,60,32,61,0],[257,4],[2123],[257],[1025,4],[4096,18,11],[16384,62,0],[58484,0,33],[143912,33,1]],
    [[329844,1,7],[302587,7],[1048577,2],[1504847],[556494,63],[641636],[303746,7],[501924],[65536]],
    [[30846,64],[40614,33,1],[51882,1],[65536],[51190],[4508],[1025,4],[4096,16,18,45,11],[5669]],
    [[12188,32,65],[16384,0],[18644],[10694],[4292],[4756],[1025,4],[4096,21,18,17,11],[10206,18,37,17,11]],
    [[16385,0],[27087],[16384,17,11,34,0],[50618,11,34,0],[43367,0],[206021,1],[16777217,7,2],[2172530,34,66,67,68,46,22,2],[262143]],
    [[262145],[1048577,2],[1581059],[8034734,46,22,2,12],[5522581,2],[29975543,10,5],[49773092,22,12],[4824749],[207336144,9]],
    [[296963802],[54173367,6],[67108865,3,13],[67108865,13],[67108865],[67108865],[6683031,2],[71582353,10,5,6,23,3],[19404946]],
    [[2643268335,6,3,13,14],[268435456,24],[309711910],[715574346,24],[1073741824],[715797304,24],[1073741824],[1943584056,24],[68719476737,15]],
    [[68719476736,69],[90337404740],[97612153,23,3],[89634649,3],[115308089],[119308395],[67108865,3],[73316569],[82597273]],
    [[268435457,5,23,3,14,8],[100086318,10,12,6],[17593869],[262542835,3,13,14],[367389827,13],[1701826459],[367331083,14],[453339131],[260708745]],
    [[159589454],[388698265,3],[4864583810,10,12,6,47,70,15],[67096575],[67096575],[237991189],[43274805221,15],[93210950808,48],[8495445101]],
    [[6056587718,15],[10556510354],[7083613796],[576619455,8],[1188044821,71],[1456669609],[268435457,8],[386544121],[335970157]],
    [[9652172],[5418262,22,2],[11169279,2,5],[31092938,35],[89508624,9],[120200224],[14354835],[27796908,10,35,12],[60223113,5]],
    [[268710893,3,13,14],[808087305,13],[2008094086,35,12,72,9,47],[67108335],[67108865],[446169661],[622432675],[3943558292,48],[5079792272,73,15]],
    [[5961090894,15],[9015461198,49],[10487916318],[7451359918,49],[8429503072],[807803159,14],[1987670503],[269938161],[62335902,12,6,9]],
    [[217815032,6,9,25],[522604810,9,25],[9860186022,25,15],[1818834003,5,23,3,14,8],[200671166],[972368922],[986118846],[2842100328],[2903984836]],
    [[17179869184],[774844130],[285771654,25],[347658272],[252007128],[67108864,9],[69597742],[67108864],[49180642,6]],
    [[60212286,9],[67108864],[4629562,2]]] : List (List (List ℕ))).map (fun c=>c.map (fun r=>(r.headD 0,r.tail.map (fun i=>primes[i]!))))
  apply checked_segments (lo:=(5/8-1/1000000000000000:ℚ)) (hi:=(5/8+1/1000000000000000:ℚ)) (by norm_num) dis lp rp leq req low high live (close8p11 dis lp rp leq req low high) [3,5,7,17,11,13,23,19,31,47,113,29,1523471099624765,16300314649946977,37856890372007773,112472743863379426,276074976476310809,827456275070405640879] blocks
  · decide +kernel
  · intro k h
    change k<29 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9000000 in
theorem close8p9 : ¬∃s∈([([3,7,13,103,383,823,1531,8191,131071],[31,127]),([3,7,13,103,383,823,1531,8191,195967],[31,127]),([3,7,13,103,383,823,1531,8191,262111],[31,127]),([3,7,13,103,383,823,1531,8191,524287],[31,127]),([3,7,13,103,383,823,8191],[31,127]),([3,7,13,103,383,1531],[31,127]),([3,7,13,103,617],[31,127]),([3,7,13,103,823],[31,127]),([3,7,13,103],[31,991]),([3,7,13,127],[31]),([3,7,13,191],[31]),([3,7,13,311],[31]),([3,7,13,383],[31]),([3,7,23],[]),([3,7,31],[]),([3,7,41],[]),([3,7,47],[]),([3,7,83],[]),([3,7,127],[]),([3,11],[]),([3,23],[]),([7],[])]: List (List ℕ×List ℕ)).map (fun v=>((v.1.getLastD 2,v.1.toFinset),(v.2.getLastD 2,v.2.toFinset))), L.filter (fun q => q ≤ s.1.1) = s.1.2 ∧ R.filter (fun q => q ≤ s.2.1) = s.2.2 := by
  intro live
  let primes : Array ℕ := #[4194271,1685503,1048573,524287,2147483647,3135487,67108351,16777183,2096893,33554167,991,3967,7873,63487,253951,524221,4261412863,1048447,32251903,536866807,507901,16252861,262111,8126431,65011447,260046847,100335583,2147477503,32505727,3210331393,3210739711,195967,32505793,2147205121,3061]
  let blocks : List (List (ℕ×List ℕ)) := ([[[2592396,31,22,3,17],[7470022,22,3,17,1],[8350563,10,11,12,13,14,3],[524222],[524222],[524222],[1230300,15,3],[1441782,3],[2176272,2]],
    [[2428260],[1802188],[7065626,15,3,1],[25595296,3,1,0],[9578539,20],[29126914,2,1,0],[67108865],[124679838,0,7],[240196389]],
    [[198400694,6],[232815796],[44619978,7],[51463498],[161819480,0,6],[84351415,20,3,23,28],[10709042],[11169056],[3583276988,9]],
    [[435909145,21,24],[500010868],[1117085425],[124848783],[190534402],[41376334],[31981832,2,1,0],[53508989,20,23],[14573616,1,0]],
    [[19097280,0],[24726488],[16777216],[85554559,21],[250156679],[201784280,0,7,6],[84565535,20,23,28],[13384150],[4250504522,7,9]],
    [[256816001,21,24],[3017414766,9],[494149145],[268435457],[441688531,21,24],[620358136],[1155842839],[125318427],[355398892,6]],
    [[483400968],[237488866],[51688320,7],[61100446],[9574018,0],[11167184],[31853718,15,1,0],[12522705,2],[43987647]],
    [[9660865101,2,7,18,32,25,4,16],[18546892,0],[25630436],[305195278,0,6],[75922799,18],[67108865],[426391778],[671518038,0,6],[66890247]],
    [[1219857228,19],[1421763510],[678413472,0,6],[66755075],[1242803974,19],[1453032376],[8399651016,0,6,4],[520093695],[1073741825]],
    [[13896804706],[17179869185,16],[19907083255],[11911133055],[60634598],[39779974,17,2,1,0,7],[29388891,10,11,12,13,14],[2096894],[2096894]],
    [[2096894],[2096894],[6214050,2,1,8],[8830660,1,8,0],[11965000,8,0],[16741360,0],[16777216],[13955550],[11186054,0]],
    [[12907222],[9869642],[7618414,8],[9309590,0],[10471742],[7294966],[29401271,10,11,12,13,14],[2097146],[2097146]],
    [[2097146],[2097146],[6213830,1],[7618082],[10352410557,10,11,12,13,14,18,25,4,16],[3371006],[3371006],[3371006],[3371006]],
    [[5588138],[823181776,0,7,6],[64503807],[268435457],[1472141890,19],[1706049748],[8423893878,0,7,6,33,4,29],[520093695],[520093695]],
    [[1073741825],[8383647186,4],[13861781678],[12575072776,29],[12523141664],[7756806178],[21088146007,16],[35887731289],[14867044293]],
    [[67108864,7,9],[73584714,9],[82647012],[67108864],[45130348],[13466838,1,8,0],[18539328,8,0],[41436358,0],[74498606,9]],
    [[86502120],[25615992],[16777216,0],[21592198],[16777216],[10331910,0],[12212062],[4665252,15,3,1],[10512338,3,1,5,0]],
    [[361770881,10,11,12,13,14,18],[1048574],[1048574],[1048574],[1399296],[5629950,2,1],[7695998,1,5],[9972778,5,0],[11858672,0]],
    [[13811114],[11318370],[8772608,0],[9797180],[6758730,5],[7575166],[6767517352,2,1,5,0,7,6,4,30],[64503807],[64503807]],
    [[64503807],[64503807],[117825617],[665690669],[9639978120,30],[11018385790],[7564757770],[16777216,5,0],[18222864,0]],
    [[25015734],[16777216],[13299072,0],[16585966],[12464936],[13138350,2,1,5,0],[23900414,1,5,0],[67108864,5,0],[1588381346,0,6,26]],
    [[59248275,10,11,12,13,14],[8388542],[8388542],[8388542],[8388542],[8388542],[14194281593,10,11,12,13,14,18,25,4,16],[134216702],[134216702]],
    [[134216702],[134216702],[134216702],[816155638,26],[1073741824,19],[1185756576],[7741859822,26,19,27,4],[1419204105],[20353465094,27,4]],
    [[38686886204,4],[205491105186],[46424143806],[9444226354,4],[14527540122],[11333064494],[33344407773,16],[68719476737],[17179869185]],
    [[5445705506,27,4],[6236443332,4],[8754986828],[7483728888],[268435456,9],[338368418],[38619286,0],[67108864,9],[67108864]],
    [[33423286],[16777216,5,0],[22772352,0],[31257932],[20860120],[16620524,0],[16777216],[15578256],[5641118]],
    [[4194304,17,2,1],[4562420,2,1,8],[5830966,1,8],[7050524,8,5],[8475392,5,0],[9799870,0],[11096174],[9427946],[7943634]],
    [[6772618,5],[7592618],[5276564,8],[6036006],[5119354],[4562300,1],[5276404],[4215730],[3066248]],
    [[1379560,22,3],[2457374,15,3],[4032702,3,1],[7472420,2,1],[13473336,1],[18551646],[10336500],[4194304],[4194304,2,1]],
    [[5169426,1],[6395328],[4630296],[2356032,17,2],[2740998,2],[3276262],[2740944],[1201666,15,3],[1485414,3]],
    [[2592686,2],[3066584],[1980494],[1345220],[20812],[8120,34],[12146],[2620],[4096]],
    [[4097]]] : List (List (List ℕ))).map (fun c=>c.map (fun r=>(r.headD 0,r.tail.map (fun i=>primes[i]!))))
  apply checked_segments (lo:=(5/8-1/1000000000000000:ℚ)) (hi:=(5/8+1/1000000000000000:ℚ)) (by norm_num) dis lp rp leq req low high live (close8p10 dis lp rp leq req low high) [3,5,7,11,13,17,23,19,31,29,59,37,7879473386555135,20356003208150953,116642772100959549,366932237019699929,147720197767660462153,1219080138355971998899] blocks
  · decide +kernel
  · intro k h
    change k<32 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9000000 in
theorem close8p8 : ¬∃s∈(let p : Array (List ℕ) := #[[],[31,127],[31],[3,7,13,103,383,823,1531,8191,48991],[31,127,131071],[31,127,253951],[31,127,524287],[3,7,13,103,383,823,1531,8191,131071],[3,7,13,103,383,823,1531,8191,195967],[3,7,13,103,383,823,1531,8191,262111],[3,7,13,103,383,823,1531,8191,524287],[3,7,13,103,383,823,8191],[3,7,13,103,383,1531],[3,7,13,103,617],[3,7,13,103,823],[3,7,13,103],[31,991],[3,7,13,127],[3,7,13,191],[3,7,13,311],[3,7,13,383],[3,7,23],[3,7,31],[3,7,41],[3,7,47],[3,7,83],[3,7,127],[3,11],[3,23],[7]]; ([(3,4),(3,5),(3,6),(7,1),(8,1),(9,1),(10,1),(11,1),(12,1),(13,1),(14,1),(15,16),(17,2),(18,2),(19,2),(20,2),(21,0),(22,0),(23,0),(24,0),(25,0),(26,0),(27,0),(28,0),(29,0)]:List (ℕ×ℕ)).map (fun v=>((p[v.1]!.getLastD 2,p[v.1]!.toFinset),(p[v.2]!.getLastD 2,p[v.2]!.toFinset)))), L.filter (fun q => q ≤ s.1.1) = s.1.2 ∧ R.filter (fun q => q ≤ s.2.1) = s.2.2 := by
  intro live
  let primes : Array ℕ := #[25083391,1685503,2147483647,1048573,4194271,2096893,524287,33554167,16777183,67108351,33292033,25685392351,8126431,536866807,32251903,4261412863,8126401,1048447,253951,507901,802668511,2147477503,16252801,260046847,262111,129006853,8522758417,266286399487,528412073983,32505727,16252861,524221,1073733343,4160741383,131071,32505793,65011447]
  let blocks : List (List (ℕ×List ℕ)) := ([[[5736344,24,6,17,1],[11904891,18,6,4],[5418796,31,6,1],[20864302,6,1],[13556713,19,4],[25130352,3,1],[67108865,4,10],[1695968564,1,0],[24337987]],
    [[511771655,7,25],[23551937452,20,21,2],[30622517535,25,32,2,15,26],[2723237798],[43855411694,21,2],[1099511627777,2,15,27,28],[43855571842],[80272846342,2,11],[68719476737]],
    [[99758355428],[1429748733237],[1099511627777],[1099511627777,15,27,28],[100340387246,11],[124696908482],[1429975719647],[1099511627777],[1316389045211,15,26,27,28]],
    [[80275272170,21,11],[71848921433],[99762101918],[195162106676,21,11],[43709966879],[274877906944],[1904964561269],[1169362801147],[68719476737]],
    [[29140119331],[68719476736,2],[84014955657,25,32,15,26],[4294967294],[29439660798],[309865167172],[274877906945],[71640432298],[509669991]],
    [[67108865],[144873712,8,0],[268435456,0],[576929060],[226712390],[16777217,12],[16777217],[245369826,0],[465070160]],
    [[27807460,3,1],[60157181,19,4,12],[12099458,1],[16777216],[268435457,12,29,7],[268435456,1,0],[27823101],[589616108],[850325599,7]],
    [[1837941046,1,0],[67108335],[496345633],[796099473],[83636851,30,10],[146431109,10,9],[154105215],[178974855],[70521733]],
    [[268435456,8,0],[1524404134,0],[536044763,19,4,12,29,10,9],[50166782],[85063600],[219993652],[6556210030,20,2],[13393716528,2],[20184421024]],
    [[10127746134],[9335754932,20,2],[21919873852,2],[68719476736,11],[68770847282],[16023333062],[1073741825,13],[1222841769],[614375722]],
    [[7401834],[26529520,31,1],[15869407,3,4],[49570333,4,16],[105674373,14,7],[99665627,7],[132450277],[131572499],[60084715,22]],
    [[67108865],[16777217],[348028261,3,4,16,8,14,35,10,9],[16777216],[72945018,0],[96276932],[244186640,0],[460837860],[1805445396,0]],
    [[609859867,14,10,9,23],[17179869185,9,2],[1073741824],[60474091753],[8350679371,23,2,33],[7017720336,20,2],[17179869184,2],[61447266122,11],[68719476736]],
    [[12858679702],[16471962177,33],[16415739293],[8321482767],[1073741825,23,13],[1369892227,13],[1629810615],[1171084247],[714602363]],
    [[801744787,9],[2818864633,13],[4294967297,2],[5375530699],[788978935,10,9],[1530073234,0],[319497333],[2667135979,13],[4294967297,2]],
    [[4971066223],[753009103,23],[992506461],[514933005],[15593151],[35336026,17,3,1,8],[37246081,18,4,16],[5049640,3,1,5],[7223912,1,5]],
    [[9866968,5],[13977752],[9206140],[6212992,5],[7625030],[5944316],[79566965,14,7],[67108865,7],[88881105]],
    [[99162243],[40175597,22],[58140379],[37259335,18,4,16],[5049458,1],[6212716],[79627477,14,7],[67108865,7],[88994427]],
    [[99256247],[40198735,22],[58188847],[268435457,18,4,16,14,10,9],[4533812],[96983320,8,0],[151842902,0],[244255986],[127887656]],
    [[268435456,8,0],[1459575190,0],[364963489,22],[562746616],[603571216],[551800305,9],[2112113533,13],[4155810067],[517240117]],
    [[392122965],[40692700],[10543576,1,5],[16777216,5],[35696812],[16777216],[8007310],[9044835,19,6],[18827430,34,24,6,17,1]],
    [[1461953,6],[3366263,3],[4194305],[4194305,6],[14573421,3],[67108865],[9721155],[58135619,6],[9072310,1,5]],
    [[16451614,5],[23044274],[14187578],[107982924,0],[168393480],[20839386,34,24,17,1],[2168545,3],[2620093],[4297531,3]],
    [[6526615],[60257747,3,12,8],[20843534,1,5],[242527988,5,0],[38015781,12],[62304277,30],[67108865],[454965694],[72342582,0]],
    [[95230242],[83831371,30,8],[147028407,8],[309470353],[143644199,36],[176061915],[67108865,29],[68247283],[241967504,0]],
    [[452997274],[4194305,3],[6118657]]] : List (List (List ℕ))).map (fun c=>c.map (fun r=>(r.headD 0,r.tail.map (fun i=>primes[i]!))))
  apply checked_segments (lo:=(5/8-1/1000000000000000:ℚ)) (hi:=(5/8+1/1000000000000000:ℚ)) (by norm_num) dis lp rp leq req low high live (close8p9 dis lp rp leq req low high) [3,5,7,17,13,29,23,11,37,19,31,41,17224628302723289,1435655416206769505,3520331716607547514424603,3985135526510726049738677,55921550761621405427381187,919958557940669331389472271] blocks
  · decide +kernel
  · intro k h
    change k<26 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9000000 in
theorem close8p7 : ¬∃s∈([([3,7,13,103,383,823,1531,3061,8191],[31,127,3967,7933]),([3,7,13,103,383,823,1531,3061],[31,127,7873]),([3,7,13,103,383,823,1531,3061],[31,127,8191]),([3,7,13,103,383,823,1531,8191],[31,127]),([3,7,13,103,383,823,8191],[31,127]),([3,7,13,103,383,1531],[31,127]),([3,7,13,103,617],[31,127]),([3,7,13,103,823],[31,127]),([3,7,13,103],[31,991]),([3,7,13,127],[31]),([3,7,13,191],[31]),([3,7,13,311],[31]),([3,7,13,383],[31]),([3,7,23],[]),([3,7,31],[]),([3,7,41],[]),([3,7,47],[]),([3,7,83],[]),([3,7,127],[]),([3,11],[]),([3,23],[]),([7],[])]: List (List ℕ×List ℕ)).map (fun v=>((v.1.getLastD 2,v.1.toFinset),(v.2.getLastD 2,v.2.toFinset))), L.filter (fun q => q ≤ s.1.1) = s.1.2 ∧ R.filter (fun q => q ≤ s.2.1) = s.2.2 := by
  intro live
  let primes : Array ℕ := #[1685503,4194271,131071,524287,33548287,33554167,1048573,25083391,16777183,67108351,6121,536866807,16381,63487,322457983,64502791,66572383,253951,2147483647,262111,1048447,2096893,1015423,128958847,16249951,8126431,32505727,48991,991,3967,7873,524221,63463,8191,62983,8126401,32251903,16252801,507901,2147477503,4261412863,17042530303,33285865471,16252861,195967]
  let blocks : List (List (ℕ×List ℕ)) := ([[[262144,12,2],[2846814,2,3],[4919923,32,3,22],[1296292,3],[1916526],[222352713,22,6,8],[19534024,0,1],[67108864,1,4],[268435456,4,5]],
    [[386659780,5],[1073741824],[386610978],[67108864],[27554694],[20305870,0,1],[67108864,1,4],[399464246,4,5],[1108277458,5]],
    [[1073741825,23],[1660661785],[1107876610],[68994518],[29115836],[1073741825,23],[1073741825],[12475989],[4732644,6,0]],
    [[6592236,0],[8725036],[5739952],[299970],[101445,33],[216980,10],[99121,12],[262145,34,2],[381745,2]],
    [[900421],[410901],[262145,12,13,2],[2513129,13,2,17,3],[1048576,10,2,3],[126975],[7699020,3,0],[2127469830,6,0,1,8,9,14],[16777217]],
    [[24243901],[67108865,4],[67665393],[268435457,4,15,16],[784755539,15],[2010488311],[270307147],[268435457],[2616298065,4,15,16]],
    [[877374572,14],[792861830],[1969812450,14,11],[2389761554,11],[3798956570],[2555934504],[2094065568,14,11],[2643486096,11],[4294967296,18]],
    [[4909666054],[2769133816],[2715244522],[12430782,1],[16507888],[1933044],[7502190,10,3,0],[262143],[40613241,17,1,35,24]],
    [[4194304,6,0],[5599398,0],[7742968],[4793348],[71879419,24,36,4,5],[74508075,5],[91425917],[67108865,4,5],[74174205,5]],
    [[90923725],[74171811],[82993049,5],[98168739],[82990799],[44296051,37],[57312979],[36098743],[16777216]],
    [[6282551,38,3],[57309897,3],[6395256,10,2,0],[1048575],[3485571,6],[4194305],[12164838],[59057335,6,25,8],[16777216,10,2,0]],
    [[2097147],[2854309],[265905454090,18],[49014676099,25,26,4,16,39,40,41],[4294967294],[4294967294],[4294967294],[4294967294],[274877906944]],
    [[101747187231,42],[125776549995],[44816904687],[74445213,43,8,4],[104305515,8,4],[170592471,4,16],[250066447],[152343171],[129462667]],
    [[103014195,4],[127479253],[86432581],[67108865,26,4],[67108865,4],[73461201],[67108865],[4194305,6],[5356931]],
    [[262145,2],[419429],[296857],[1048576,12,27,2,44,19,3],[262145,28,29,30,13,2],[32762],[65536],[205808,27],[262144,2]],
    [[337322],[328687,2],[718135],[369675],[2133701,28,29,30,13,2,17,3],[97982],[97982],[121286],[1312804,2,19,3]],
    [[6191448,19,3,20,0],[15512765,3],[16938188,31,0,1],[16777217,6],[268435456,0,1,7,9],[28316355],[88258315],[461771126,9],[810211714]],
    [[268435456],[45542960,1],[88912868,7,5],[114216826,5],[145082762],[106560888],[22656768],[21162218,20,6,0,1],[268435456,6,0,21,1,8,7,9]],
    [[15523363],[18903985],[26076245],[67108865],[1073741824,7,9],[606633683,15],[2133018409],[4172499970,11],[5027187106,18]],
    [[6832338248],[567515056,9],[983280260],[332186748],[268435456,0,1,7,9],[18909105],[67108865],[565675386,9],[977770796]],
    [[331555596],[56852744,1,8,7],[110851956,8,7,5],[165540914,7,5],[247069030,5],[294506194],[219747628],[142294270,5],[180584886]],
    [[132786028],[67108864,7],[67108864],[64119212],[28302150],[9813430,0,21,1],[15427274,21,1],[19313192,1],[27117318]],
    [[16777216],[13870554,1],[16777216],[11494268],[8036504],[2253278,31,3],[3510838,3,0],[6193096,6,0],[9816880,0]],
    [[15435804],[8039282],[4194304],[4194304,6,0],[4523050,0],[5434522],[4194304],[2211962,20,6],[2547930,6]],
    [[3004170],[2547884]]] : List (List (List ℕ))).map (fun c=>c.map (fun r=>(r.headD 0,r.tail.map (fun i=>primes[i]!))))
  apply checked_segments (lo:=(5/8-1/1000000000000000:ℚ)) (hi:=(5/8+1/1000000000000000:ℚ)) (by norm_num) dis lp rp leq req low high live (close8p8 dis lp rp leq req low high) [3,5,7,11,13,17,19,29,23,53,37,31,15437615637942300607,27757206927172372397,111867466070762132183,351672368098391749331,1877015094213756624515,27331045295966947085147943] blocks
  · decide +kernel
  · intro k h
    change k<25 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9000000 in
theorem close8p6 : ¬∃s∈([([3,7,13,103],[31,127]),([3,7,13,103],[31,991]),([3,7,13,127],[31]),([3,7,13,191],[31]),([3,7,13,311],[31]),([3,7,13,383],[31]),([3,7,23],[]),([3,7,31],[]),([3,7,41],[]),([3,7,47],[]),([3,7,83],[]),([3,7,127],[]),([3,11],[]),([3,23],[]),([7],[])]: List (List ℕ×List ℕ)).map (fun v=>((v.1.getLastD 2,v.1.toFinset),(v.2.getLastD 2,v.2.toFinset))), L.filter (fun q => q ≤ s.1.1) = s.1.2 ∧ R.filter (fun q => q ≤ s.2.1) = s.2.2 := by
  intro live
  let primes : Array ℕ := #[33548287,1685503,131071,8191,1048573,33554167,524287,16777183,4194271,2031103,66572383,126943,16381,16248703,783421,16121887,4294148101,823,7933,63463,12241,67108351,2147483647,4261412863,32243773,6267367,991,3967,7873,1531,6121,24481,391711,1566847,16248823,8522760703,191,383,617,7927,13183,3061,97927,50138623,33292033,200555743,1604445943,2079833983,2147477503,4127170561]
  let blocks : List (List (ℕ×List ℕ)) := ([[[2544,36,37,38,17],[16385,26,27,28,3],[26040,17,3],[16385,39,3],[16385,3],[25225],[19939],[64812,40,12],[67430,12]],
    [[102632],[65536],[30057,18,3],[57091,3],[138371,12,19],[280067,19,2],[442969,2],[822175],[454319]],
    [[169091],[65537,12],[79091],[16385,3],[29725],[30293],[4884,17,29],[16384,29,3],[69918,41,3]],
    [[65537,26,27,28,3],[16384,30,3],[16384,3],[27134,20],[33282,12],[40066],[19816],[200846,30,3],[102895,18,3]],
    [[406354,3,20,2],[108433],[239583,3,19],[186440,31],[416050,2],[1034564],[262145,2],[441643],[995204]],
    [[508996,20,2],[262145,12,11,2],[16777216,31,42,2,32,6,33,1],[349543,11,2],[453635,2],[849995],[599225],[1502507,11,2,6],[10152049,2,6]],
    [[1717014,6],[4194304,4,1],[4194304,1],[5268200],[4194304],[28747208,2,1],[2743855,4],[3280345],[78721601,4,13,7,0]],
    [[16777216],[112910999,7,0],[194884833,0,10],[268435457],[178894807],[142988963],[111387151,0],[140553867],[92250859]],
    [[11187841,6,9,8],[82265210,1],[52044119,4,9,8,15,7],[20482712],[612607196,43],[17179869185,8,34,7,44,0,10,21,22,23,16,35],[100277246],[211118862],[222499180]],
    [[345550696],[349009444],[983347156],[998064990],[32221103311,23,16,35],[47041344875,16],[68719476737],[39064148753],[31871464779]],
    [[20494936681,16],[21535023997],[17179869185],[17179869185],[93930163,15,7,0,5],[106032819,7,24,0,5],[175261955,24,0,5],[265436025,0,5],[338737579,5]],
    [[917870803],[338700123],[260229723,5],[330268805],[260207617],[133463531,0,5],[177629443,5],[265460589],[177619143]],
    [[132134329,5],[175272665],[132128629],[130446643,0,5],[161928093,5],[213426545],[161921245,10],[147471429],[109220163,5]],
    [[130451389],[109217049],[49649065,7],[60915923],[61598243],[16777217,8],[16777217],[13426157],[2631879,4]],
    [[3121565],[2220395,11,6],[16777216,32,6,33,1,8],[10410213,6],[39011556,14,1,8],[20252219,4],[231298950,1,8,25,21],[37239191,13],[43465091]],
    [[112806319,13,0],[199271025,0,10],[268435457],[183847713],[142821123],[254080267,13,0,10],[879475511,0,10],[2591682374,21,45],[2139865045]],
    [[17179869184,46,22],[36313417958,22],[377062660371,47,48,49,23],[46295937078],[48417695410],[92713076640],[97003413462],[32782640258],[1629910135]],
    [[320459847],[250255561],[268435456],[91988577,4,13,7,0],[17964524,8],[27935380],[142359813,7,0,10],[268435457,0,10],[402591317]],
    [[268435457],[193743327],[133144767],[139945917,0,10],[189299601],[133144767],[111013313],[88082466,5],[112746550]],
    [[16777217],[38104218,1,8],[72024475,6,13,0],[8818598,8],[10691946],[114213203,0],[159449619],[87717855],[83588408,5]],
    [[105487070],[33346724,8],[67108864,5],[75620230],[16789568],[4194305,4,9],[4424403,9],[5121699],[4194305]],
    [[8566467,11,2,6,9],[1706278,6,14],[4194304,14,4,1],[4655402,4,1],[7389280,1],[11642802],[6047302],[4194304,1],[5201264]],
    [[4194304],[2344586],[1801612,6,14],[4194304,14,4,1],[5151202,4,1],[8721708,1],[15333836,25],[16777216],[6911410]],
    [[4524326,1],[5827974],[4194304],[2528430],[67108864,14,1],[16777217,4,9],[105602003,9,15,0],[34923488,1,25],[67108865,34,0]],
    [[83804435,0],[99309239],[71859789],[67108864],[134100981,24,0],[205229717,0],[268435457],[201082415],[131465971]],
    [[29315283],[45073461,4,9,15,7],[19052766],[268435456],[40962817,7],[51426255],[54169105],[13209055],[15888523,11,2,9]],
    [[2249670,4],[2739452],[2359410,4],[2903922],[22592915],[67108864,1],[34517329,11,2,6,9,15],[3371006],[3371006]],
    [[7189952],[242917440],[32243775],[67108864],[262145,2],[410037],[341165],[1048576,6],[1527880]],
    [[219365,18]]] : List (List (List ℕ))).map (fun c=>c.map (fun r=>(r.headD 0,r.tail.map (fun i=>primes[i]!))))
  apply checked_segments (lo:=(5/8-1/1000000000000000:ℚ)) (hi:=(5/8+1/1000000000000000:ℚ)) (by norm_num) dis lp rp leq req low high live (close8p7 dis lp rp leq req low high) [3,5,7,11,13,17,29,19,113,61,23,31,422999617120610,1282792525348375483,3772380794992993257,102542736242123088461,421714690385831491783,8977934024881006724399] blocks
  · decide +kernel
  · intro k h
    change k<29 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9000000 in
theorem close8p5 : ¬∃s∈(let p : Array (List ℕ) := #[[31,61],[],[31],[3,7,13,103],[3,7,13,103,127,383,823,1531,3061,6121,8191,12241,131071,262111,391711,524287],[3,7,13,103,127,383,823,1531,3061,6121,8191,12241,131071,262111,391711,783421],[3,7,13,103,127,383,823,1531,3061,6121,8191,12241,131071,262111,391711,1685503],[3,7,13,103,127,383,823,1531,3061,6121,8191,12241,131071,262111,524221],[3,7,13,103,127,383,823,1531,3061,6121,8191,12241,131071,262111,524287],[3,7,13,103,127,383,823,1531,3061,6121,8191,12241,131071,262111,1566847],[3,7,13,103,127,383,823,1531,3061,6121,8191,12241,131071,262111,1685503],[3,7,13,103,127,383,823,1531,3061,6121,8191,12241,131071,391711],[3,7,13,103,127,383,823,1531,3061,6121,8191,12241,131071,524287],[3,7,13,103,127,383,823,1531,3061,6121,8191,12241,131071,1048447],[3,7,13,103,127,383,823,1531,3061,6121,8191,12241,262111],[3,7,13,103,127,383,823,1531,3061,6121,8191,12241,391711],[3,7,13,103,127,383,823,1531,3061,6121,8191,12241,524287],[3,7,13,103,127,383,823,1531,3061,6121,8191,16381],[3,7,13,103,127,383,823,1531,3061,6121,12241],[3,7,13,103,127,383,823,1531,3061,8191],[3,7,13,103,127,383,823,1531,8191],[3,7,13,103,127,383,1531],[3,7,13,103,127,617],[3,7,13,103,127,761],[3,7,13,103,127,823],[3,7,13,103,127,1523],[3,7,13,103,191],[3,7,13,103,383],[31,127],[31,991],[3,7,13,127],[3,7,13,191],[3,7,13,311],[3,7,13,383],[3,7,23],[3,7,31],[3,7,41],[3,7,47],[3,7,83],[3,7,127],[3,11],[3,23],[7]]; ([(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(13,0),(14,0),(15,0),(16,0),(17,0),(18,0),(19,0),(20,0),(21,0),(22,0),(23,0),(24,0),(25,0),(26,0),(27,0),(3,28),(3,29),(30,2),(31,2),(32,2),(33,2),(34,1),(35,1),(36,1),(37,1),(38,1),(39,1),(40,1),(41,1),(42,1)]:List (ℕ×ℕ)).map (fun v=>((p[v.1]!.getLastD 2,p[v.1]!.toFinset),(p[v.2]!.getLastD 2,p[v.2]!.toFinset)))), L.filter (fun q => q ≤ s.1.1) = s.1.2 ∧ R.filter (fun q => q ≤ s.2.1) = s.2.2 := by
  intro live
  let primes : Array ℕ := #[1685503,4194271,6267367,2096893,1048573,1566847,783421,2147483647,33554167,524287,3109213,274842779647,33292033,16777183,1048447,487,1951,31231,499711,7995391,15990781,4261412863,31981567,2147477503,8522758417,25470664831,27399536767,101882659327,67108351,214059007,1073733343,2130434143,524221,255852511,511705021,200555743,2046820351,272729643007,391711,131071,24481,16381,3061,823,1523]
  let blocks : List (List (ℕ×List ℕ)) := ([[[16551158,6,4,0,1],[54320936,4,0,1,2,13],[16777217,15,16,17,18,19],[2097146],[2097146],[2097146],[16777216,0,1,2],[26785650,1,2],[36497364,2]],
    [[48190342],[32588968],[19186550,2],[21991724],[18048642],[19233363],[100712055,15,16,17,18,19,22],[3371006],[3371006]],
    [[3371006],[15175872,1,2],[16777216,2],[16777216],[16777216],[418007950,1,2,13,12,28],[46506039,20],[67108865],[67108865,20]],
    [[268435457],[7871161250,12,28,7],[268435457,20],[659864990],[676248547,20,33],[528108912],[1073741825,34],[1073741825],[10838245052,21]],
    [[11921081812],[730514616],[564521236],[268435457],[88739866,2,13,8],[216417436,13,8],[352651578,8],[627397106,35,29],[721432628,29]],
    [[699409998],[595562900],[268435456],[113825718,8],[132562922],[99729542],[68705460,13,12],[82840760,12],[77019280]],
    [[67108864],[62792072],[31389204,0,1],[100690230,1,12],[1148922490,8],[1073741825,15,16,17,18,19,22],[67108334],[67108334],[67108334]],
    [[67108334],[252090590],[1073741824],[96007256],[45612318],[21333786,1],[27071056],[16777216],[9611004,0,1]],
    [[13443992,1,2],[16009822,2],[16777216],[15059142],[10854654],[7235614],[4996618,9,5,0],[11453888,4,5,0,10,1],[17022452,5,0,10,1]],
    [[31101034,0,1],[97783862,1,12],[1009138768,8],[17179869185,15,16,17,18,19,22,36,7],[67108334],[67108334],[67108334],[67108334],[234630846]],
    [[950566224],[469302781392,30,31,23,7,21,24,25,26,27],[7612028549,7],[24863461473],[17179869185,7],[421824489118,23],[24579243603],[17179869185,7],[469315007806,21,24,25,26,27]],
    [[68719476737],[205621152161],[1252329753956,11],[1621824456576],[1099511627776,11],[1324882756774],[483990239322],[17179869185],[44075870459,7]],
    [[90304964518],[102814096735,7],[62969605210],[1252225290620,11],[1621649260854],[1099511627776,11],[1324765839336],[483974635824],[849908982712,30,31,23,21,24,25,26,27,37,11]],
    [[14588278339],[22963567943],[23211776205],[68719476737],[129436128737],[1905613172285],[4398046511105],[1085593342432,11],[1099511627776]],
    [[813945058492,11],[955418305388],[975614749950],[92849624],[45006346],[29389858,10,1],[40405388,1],[67108864,8],[68069870]],
    [[41509004],[18377658,1],[23533356],[20486866],[16470688,0,1],[21200278,1],[26856446],[16777216],[15978016,10,1]],
    [[16777216,1],[16777216],[16777216],[11275652,1],[13026658],[12924504],[5944448,0],[7217116],[5866112]],
    [[5995580,4,5,0],[7870732,5,0,10],[9954178,0,1],[13203110,1],[15196288],[11046532],[9772076,10,1],[9370522,1],[10548898]],
    [[10822720],[7332326],[7132828,0],[8659790,1],[9474896],[7038838,10],[6476622],[4194304,0],[4274618]],
    [[4194304],[3278858,9,6,14],[4558216,6,14,4,0],[6016896,14,4,0],[7907804,4,0,3],[11531254,0,3,1],[16128972,3,1,2],[18759812,1,2],[23056746,2]],
    [[27230844],[21432898],[16777216,2],[17669804],[16777216],[14958826,1,2],[16777216,2],[16777216],[16610750]],
    [[13023098,2],[14257514],[9829290,3,1],[12215070,1],[13902038,2],[15317756],[10892942],[9382034,1],[10346344]],
    [[7907506,0],[9828828,1],[10892376],[7068234],[5566602,4,0,3],[7147640,0,3],[8681632,3,1],[10491522,1],[11712224]],
    [[9501048],[8330858],[6454852,3],[7404578],[6258912],[5566454,0],[6454652],[5137070],[4146596,14,0]],
    [[4194304,0,3],[4598724,3],[5165108],[4478852],[4194304],[3886594,0],[4194304,3],[4194304],[3558068,14,4,5,0]],
    [[4144046,4,5,0],[4194304,5,0,3],[4551984,0,3],[5129156,3],[5711246],[5004660],[4513522,3],[4958206],[4416836]],
    [[4194304,0,3],[4260752,3],[4654850],[4194304],[4194304,3],[4194304],[4143964,5,0],[4194304,0],[4260666]],
    [[4194304],[3929910,0],[4194304],[3901210],[2597810],[1283406,38,32,9],[1613890,32,9,6],[1998416,9,6],[3279228,6,4]],
    [[4147188,4,0],[4194304,0],[4599330],[4194304],[3887028,0],[4194304],[2377452],[2497944,6,4],[2971708,4]],
    [[3462330,0],[3858646],[2835710],[1852392],[1515260,9],[2311632,4],[2598004],[1894032],[1165408,9]],
    [[1691796,6],[1896580],[1391338],[490268,39],[799812],[102652,40],[157782],[66704,41],[89472]],
    [[32140],[7696,42],[9734],[3808],[3324,43],[4096],[4096,44],[4096],[3046]],
    [[1262],[1024]]] : List (List (List ℕ))).map (fun c=>c.map (fun r=>(r.headD 0,r.tail.map (fun i=>primes[i]!))))
  apply checked_segments (lo:=(5/8-1/1000000000000000:ℚ)) (hi:=(5/8+1/1000000000000000:ℚ)) (by norm_num) dis lp rp leq req low high live (close8p6 dis lp rp leq req low high) [3,5,7,11,17,13,71,29,31,37,47,43,692319601402293613,46932803771277065365,800431868829147275807,2409966096396264273939,172123701901876576048747,1048963276000950164186579] blocks
  · decide +kernel
  · intro k h
    change k<33 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9000000 in
theorem close8p4 : ¬∃s∈(let p : Array (List ℕ) := #[[31,61],[],[31],[3,7,13,103,127,383,823,1531,3061,6121,8191,12241,97927,131071],[3,7,13,103],[31,61,7995391],[31,61,31981567],[3,7,13,103,127,383,823,1531,3061,6121,8191,12241,97927,262111],[3,7,13,103,127,383,823,1531,3061,6121,8191,12241,97927,524287],[3,7,13,103,127,383,823,1531,3061,6121,8191,12241,97927,1048447],[3,7,13,103,127,383,823,1531,3061,6121,8191,12241,131071],[3,7,13,103,127,383,823,1531,3061,6121,8191,12241,262111],[3,7,13,103,127,383,823,1531,3061,6121,8191,12241,391711],[3,7,13,103,127,383,823,1531,3061,6121,8191,12241,524287],[3,7,13,103,127,383,823,1531,3061,6121,8191,16381],[3,7,13,103,127,383,823,1531,3061,6121,12241],[3,7,13,103,127,383,823,1531,3061,8191],[3,7,13,103,127,383,823,1531,8191],[3,7,13,103,127,383,1531],[3,7,13,103,127,617],[3,7,13,103,127,761],[3,7,13,103,127,823],[3,7,13,103,127,1523],[3,7,13,103,191],[3,7,13,103,383],[31,127],[31,991],[3,7,13,127],[3,7,13,191],[3,7,13,311],[3,7,13,383],[3,7,23],[3,7,31],[3,7,41],[3,7,47],[3,7,83],[3,7,127],[3,11],[3,23],[7]]; ([(3,5),(3,6),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(13,0),(14,0),(15,0),(16,0),(17,0),(18,0),(19,0),(20,0),(21,0),(22,0),(23,0),(24,0),(4,25),(4,26),(27,2),(28,2),(29,2),(30,2),(31,1),(32,1),(33,1),(34,1),(35,1),(36,1),(37,1),(38,1),(39,1)]:List (ℕ×ℕ)).map (fun v=>((p[v.1]!.getLastD 2,p[v.1]!.toFinset),(p[v.2]!.getLastD 2,p[v.2]!.toFinset)))), L.filter (fun q => q ≤ s.1.1) = s.1.2 ∧ R.filter (fun q => q ≤ s.2.1) = s.2.2 := by
  intro live
  let primes : Array ℕ := #[1685503,2147483647,4194271,214059007,1048573,6267367,524287,33292033,16777183,802224127,4261412863,15990781,67108351,33554167,50138623,536866807,511705021,1048447,2096893,783421,255852511,262111,13805963263,1023410041,41264087551,524221,487,1951,31231,499711,7995391,31981567,2130434143,391711,2579025223,2147205121,8522760703,27396208351,68718952447,131071,1566847,63963007,127926013]
  let blocks : List (List (ℕ×List ℕ)) := ([[[1932851017,11,20],[373960208,21,6,17,0,2,7,14,12],[31981563],[31981563],[31981563],[31981563],[44472173],[682465452,14],[2080446192]],
    [[596357646,12,3],[1073211984,3],[1073741824,15],[1073741824],[554298508],[518398600,3],[471854720],[56382270442,21,6,17,0,2,7,14,12,3,35,1,10,36,22,37],[511705023]],
    [[511705023],[511705023],[511705023],[511705023],[511705023],[511705023],[511705023],[1412135647,16],[4294967297,23,1]],
    [[4294967297,1],[16553231199],[5477895803],[274877906945,16,1],[10118153638,1,10],[17179869184,10],[17498954796],[11881315592],[45113498480,10]],
    [[86262345998,24],[82528175102],[274877906945,16],[15176650734,10],[17179869184],[107792828750,22,24],[141456932332,38],[162343254382],[99189773330]],
    [[67400045426,22],[68719476736],[56679508522],[54792416702],[67108865],[4807568,25,6,0],[11263670,6,0],[67108865,26,27,28,39,29,30,31],[1048574]],
    [[1048574],[1048574],[3295064,4],[3909298,0],[4194304],[13207418,4,0],[24129968,0],[67108864],[16817648]],
    [[1450773979,11,20],[378831222,4,0,8,14],[31981563],[31981563],[4578667591,1],[17179869185],[608841812,3],[567826000],[25265355001,16,1]],
    [[14712690424,4,0,8,14,3,32,1,10],[1023410043],[1023410043],[1023410043],[1023410043],[2554269683,23],[4294967297,1],[6832021437],[17179869184,1]],
    [[29143644388],[20767643624,10],[26059200306],[17179869184],[100908601882,4,0,8,14,3,32,10,24],[4294967295],[4294967295],[4294967295],[4294967295]],
    [[4294967295],[49368645079],[871767751175],[91972517484],[67108865],[16777216],[14077208,4,0],[27200492,0],[95674762]],
    [[18253790],[5850536],[4194304,17,4,0],[4670590,4,0,18],[6008824,0,18],[7312230,18],[8856422],[7013748],[5421788,18]],
    [[6226796],[5255940],[4670464,0],[5421620],[4307920],[3127088],[2311448,21,33,6,17],[4134440,33,25,6,40,0],[5956992,25,6,19,0]],
    [[13794916,6,19,0,2],[67108865,26,27,28,29,30,31],[1048574],[1048574],[1048574],[15547932,19,4,0,2],[44827748,4,0,2,5,8],[16777217],[926383260,2,5,8,7,12]],
    [[34037251],[67108865],[268435457,41],[580749977,42],[1226399933],[17179869184,1],[26520782798],[1579271478,15],[1799880152]],
    [[67108864,5,8,13],[117381874,8,13],[165681652,13],[208598510],[137411152],[78840330,13],[87396616],[71810076],[63859328,8]],
    [[67108864,7],[67108864],[50443702],[27966874,0,2],[72306824,2,7],[256688730,13],[298285954],[67108864],[38726058]],
    [[19695698,2],[24486804],[16777216],[1073741824,19,4,0,2,8,7,12,3],[15990783],[15990783],[16777217],[32296007,11],[65233385]],
    [[268435457,11],[1066550098,7,12,3],[4294967297,1],[7067694239],[2035254722,3,15,9],[2808780984,15,9],[3803823642,9],[4294967296,1],[5224877088]],
    [[3404839346],[2417045882,9],[2764040132],[2275830390],[1073741824],[1149060577,11,20],[384098304],[6448070005,16,1],[22287857842,9,1,34]],
    [[22914932075,23,1],[31850146198,1],[105372720640],[109914233002],[55595669594,34],[182767709460],[31396792938],[19202434267],[2708539030,3,15,9]],
    [[4294967296,15,9,1],[5927093910,9,1],[9399377464,1],[14439223816],[8251183516],[5011953658,1],[6808899674],[5030040840],[3429450302,9]],
    [[4172699942],[3151951216],[1073741824],[86405839],[45292064,0,2,5],[100106791,26,27,28,29,6,30,31],[3371006],[3371006],[3371006]],
    [[12648482,2,5],[14894282,5],[16777216],[14068052],[13446162,2,5],[16012900,5],[16777216],[15061866],[349803000,2,5,7,12]],
    [[46376557,11],[67108865],[67108865,11],[268435457],[589583038],[473106680],[268435457],[74015608,5,13],[180739238,13]],
    [[247359130],[83190966],[67108864,7],[66584066],[17781952,2],[22565326],[16509972]]] : List (List (List ℕ))).map (fun c=>c.map (fun r=>(r.headD 0,r.tail.map (fun i=>primes[i]!))))
  apply checked_segments (lo:=(5/8-1/1000000000000000:ℚ)) (hi:=(5/8+1/1000000000000000:ℚ)) (by norm_num) dis lp rp leq req low high live (close8p5 dis lp rp leq req low high) [3,5,7,11,13,17,19,29,31,23,61,71,19604908601320466753695,35262971556471773938361,1245002612377225398029263,7879182882333931446494493,523793616395104279679436179,1124616738105366237538600027] blocks
  · decide +kernel
  · intro k h
    change k<26 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9000000 in
theorem close8p3 : ¬∃s∈([([3,7,13,103,127,191],[31,61,31231]),([3,7,13,103,127,191],[31,61,131071]),([3,7,13,103,127,383],[31,61]),([3,7,13,103,127,617],[31,61]),([3,7,13,103,127,761],[31,61]),([3,7,13,103,127,823],[31,61]),([3,7,13,103,127,1523],[31,61]),([3,7,13,103,191],[31,61]),([3,7,13,103,383],[31,61]),([3,7,13,103],[31,127]),([3,7,13,103],[31,991]),([3,7,13,127],[31]),([3,7,13,191],[31]),([3,7,13,311],[31]),([3,7,13,383],[31]),([3,7,23],[]),([3,7,31],[]),([3,7,41],[]),([3,7,47],[]),([3,7,83],[]),([3,7,127],[]),([3,11],[]),([3,23],[]),([7],[])]: List (List ℕ×List ℕ)).map (fun v=>((v.1.getLastD 2,v.1.toFinset),(v.2.getLastD 2,v.2.toFinset))), L.filter (fun q => q ≤ s.1.1) = s.1.2 ∧ R.filter (fun q => q ≤ s.2.1) = s.2.2 := by
  intro live
  let primes : Array ℕ := #[4194271,524287,1685503,50138623,2147483647,1048573,33554167,33292033,2096893,12534271,214059007,131071,262111,16777183,1048447,4261412863,63963007,8191,524221,127926013,536866807,487,1951,31231,7995391,31981567,67108351,4260888607,823,388111,1531,12241,16381,200548351,13183,26161,78691,210943,776221,3104887,3061,6121,24481,97927,391711,499711,2046816223,15990781,532610821,17043546271,68718952447,8522760703,1073733343,8588877823]
  let blocks : List (List (ℕ×List ℕ)) := ([[[1841891,11,1],[4194304,28,17,34,35,36,37,29,1],[262143],[262143],[262143],[280951],[1103433,1],[2246031,5],[2734057]],
    [[16777217,1,0],[14348170,29],[11707551,5,0],[35343599,0],[71361111,6],[86732613],[15256323],[20749501],[7319172,1,38,39]],
    [[21780823,0],[62075565],[67108864],[10376848],[9079310,5],[16777216],[5982571,5],[16777217],[359235]],
    [[5424,28,30],[12024,30],[19358,40,17],[40918,41,17],[65536,17,31],[209114,31,32],[1048576,32,42,43,11,12,44,1],[195663,21,22,23],[32762]],
    [[42380],[715447,11],[3550731,1],[8459091,5,0],[16777217,0],[24256327],[10168011],[262145,21,22,23,11],[48962]],
    [[48962],[2146558,11,12,1,14],[17160378,12,1,14,2,0],[3540529,1],[16777217,5],[71842284,18,2,0,9,7],[6403981],[39380115],[352541150,9,6]],
    [[673717007],[742710060,33,10],[911490616,10],[926436810],[718881432],[100701728,7],[94916562],[67108864],[13566683]],
    [[71751556,2,8,0,9,7],[19724237,1],[15904328,8,0],[19068608,0],[24678442],[16777216],[46297573,1],[14556912,0],[16777216]],
    [[350367104,9,6],[347149805,1],[25068542],[733126342,33,10],[897098386,10],[907930734],[707688466],[100523556,7],[94718764]],
    [[67108864],[34953972,0,9],[59923188,9],[67108864,6],[68673766],[40617402],[21573690],[4194304,18,1,2],[5706304,1,2]],
    [[17170508,5,2],[71899372,2,9],[19668657,11],[3386310],[100813930],[34996032,9,13],[40674206,13],[46284794],[39071000]],
    [[7237780],[7132268,5,2],[10808002,2],[15908540],[9046242],[4194304],[3605916,14,5,2],[4194304,5,2,8],[4244610,2,8]],
    [[4856060,8],[5491988],[4722592],[4194304,8],[4352230],[4194304],[4194304,2],[4194304],[4037836]],
    [[2461538],[817733],[2635754,11,12,1,14],[67108865,21,22,23,45,1,24,25],[262142],[262142],[764282,12],[894728],[13201424,12,1,14,2,0]],
    [[4194305,1],[270126785,5,13,16],[24123534,18,2,0],[12668459],[67108864,0,7],[268435456,6,3],[389351372,3],[636480936],[326662150]],
    [[67108864],[33861258],[1063085452,18,2,0,7,3,26,10],[33554367],[33554367],[64199095],[1887179545,16],[1860262790,3],[1073741825,19]],
    [[4493076689,4],[9126475791],[4869558272,26,10,4],[1073741825,16],[4294967296,10,20,4],[37188915230,20,4],[8033233447,19,46,4],[3152757596],[15769781451,4]],
    [[39529266465],[17179869185],[430765595060],[6717606436,4],[9555701140,15],[10540528464],[5486656070],[62549016723,16,4],[1141077198]],
    [[69985424862],[6590713402],[2468270466,10,20],[4294967296,20,4],[6115485186,4],[9299523234],[4983421060],[3205035576],[1073741824]],
    [[572177047,19],[1073741825],[268435457,16],[296025961,19],[702332261],[24113296,2,8,0],[67108864,8,0,7],[64559297,1],[14302500,0]],
    [[16777216],[268435456,6,3],[386701326,3],[629429650],[324794722],[67108864],[56734044,0],[110401576,6,3],[132140302,3]],
    [[152195912],[124060142],[33841088],[16807930,0],[21019572],[15667010],[14072774,12,14,2,0],[4765509,5],[11033665]],
    [[27188182,2,8,0],[95522634,8,0,7],[51360161,5,24,13],[32304966,0],[52537640],[81844833,47,13],[227208765,13],[11807355052,0,7,3,26,48,4,15],[54432751]],
    [[357044483],[649684995],[1073741825],[111316720728,4,49],[37596687921],[188100775798,50],[226922156338],[17179869184,15,51],[19116366864]],
    [[17179869184],[13706182620],[209747053],[67108865,25],[67108865],[1510222535,5,24,13,25],[23321566],[208276736,6,3],[268435456,3]],
    [[317245634],[262876398],[422631002,6,3],[1073741824,3],[7107236156,52,4],[10623021738,4,27,15],[16936686934,27,15],[16915474054],[17179869184,53]],
    [[18073880608],[9708675112],[12135631276],[10219845382,27,15],[9462173400],[11354452978],[730516188],[1053415778,6,3],[2087803067]],
    [[4673070420,4],[6292309126],[89217384],[67108864,0,7],[228957064,6,3],[269128758,3],[367855546],[268435456],[67108864]],
    [[40225802],[18246338,0],[23318450],[16777216]]] : List (List (List ℕ))).map (fun c=>c.map (fun r=>(r.headD 0,r.tail.map (fun i=>primes[i]!))))
  apply checked_segments (lo:=(5/8-1/1000000000000000:ℚ)) (hi:=(5/8+1/1000000000000000:ℚ)) (by norm_num) dis lp rp leq req low high live (close8p4 dis lp rp leq req low high) [3,5,7,11,13,17,23,41,19,31,71,29,142437850719897208459,411923257684015512965,483005500291979435267,986411666246606369374,252707876311609361254971,4024146677287405557373381] blocks
  · decide +kernel
  · intro k h
    change k<29 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9000000 in
theorem close8p2 : ¬∃s∈([([3,7,13,103],[31]),([3,7,13,127],[31]),([3,7,13,191],[31]),([3,7,13,311],[31]),([3,7,13,383],[31]),([3,7,23],[]),([3,7,31],[]),([3,7,41],[]),([3,7,47],[]),([3,7,83],[]),([3,7,127],[]),([3,11],[]),([3,23],[]),([7],[])]: List (List ℕ×List ℕ)).map (fun v=>((v.1.getLastD 2,v.1.toFinset),(v.2.getLastD 2,v.2.toFinset))), L.filter (fun q => q ≤ s.1.1) = s.1.2 ∧ R.filter (fun q => q ≤ s.2.1) = s.2.2 := by
  intro live
  let primes : Array ℕ := #[4194271,2147483647,67108351,1048447,15990781,16381,7995391,31231,499711,31981567,262111,1048573,33554167,6209773,99356287,16777183,4261412863,524287,3204439087,3104887,2147477503,2096893,63963007,776221,255852511,10071811,4093140991,823,131071,536866807,13393927,99356671,8191,13183,26161,127926013,33292033,16374560767,2558239993,127,191,383,388111,397425151,198712831,511705021,3348481,137437872127,877784465407,272729643007,40287241,1289191807,61,991,617,761,1523,487,1951,78691,524221,1714422271,1023410041,820332299263,20143621,2046820351,428605663,52321]
  let blocks : List (List (ℕ×List ℕ)) := ([[[2269,52,39,53],[1024,39,40,41],[3226,40,41,54,55,27,56],[262145,57,58,32,7,28],[7276,27],[16908,32],[27226],[31150,27,32,33],[10777]],
    [[60798,33,5,34],[65536,5],[82076],[65536,34],[65536],[53348],[38786],[188774,27,33,34,59],[16383]],
    [[1308088,28,42,17],[6113478,42,17],[38858746,17,23,19,0],[6947433,5,7,10,8,3],[1048574],[1048574],[8211826,23,11,19],[17235092,11,0],[273593188,0,2,14]],
    [[67108865,8,60,6,9],[10890466],[11631194],[268435457,4],[1349118792,12,14,43],[730057459],[5628763174,20,1],[6731513188,1],[10464526332]],
    [[8414386768],[1712439444],[67108865],[367143308,14],[477399250],[330467902],[23191158],[16084718,19,0],[17005336,0,13]],
    [[22777074,13],[29551688],[20516906],[16777216],[9838062,0],[11528074],[39740198,23,11,19,0,15],[16777217,3],[118370006,11,0,15]],
    [[16777217,21],[34804923],[136641047,21,22],[52187018,15],[64781288],[186421415],[211739312,2,14],[263750718,14],[268435456]],
    [[244275448],[21491073,3],[39728888,19,0],[108318898,0,13],[173894345,21,22],[50135952,13],[71063408,12],[81904912],[263409953,35]],
    [[268435457],[2096908306,2],[1786901751,21,22],[134216702],[1913179258,29],[2461393276],[69154972,12],[79380094],[108403008,0,13,15]],
    [[173462203,3,22],[20102702,13],[25201754],[262419661,35],[268435457],[2128885230,15,2],[268435457,3,22],[33554366],[271461303,35]],
    [[369461903],[1742299329,3,22],[134216702],[1939762578,29],[2505569900],[181833428,2],[218904164],[69189246,15,12],[93215620,12]],
    [[112801172],[79425256],[46645836],[17169797,21,6],[142618275,6,9],[389877090,23,11,19,0,15,2],[15990783],[15990783],[43001651,4]],
    [[64775575],[67108865,4],[74831999],[1073741825,4,24],[363885750,2],[550422674,44],[665663116],[1073741825,45],[1398965729]],
    [[612151990,44],[758117352],[268435457],[23469879],[15024989,5,7,10,8,17,3],[1552442],[1552442],[4673866],[15926686,0]],
    [[16777216],[16777216,0],[17405210],[268435456,0,2,14],[67108865,21,6,9],[56394834],[268435457,4],[1073741824,12,14,43],[707334863]],
    [[4818263154,1],[7901770296],[1334611992],[67108865],[277599816,14],[361850074],[268435456],[223076660,0,13,2],[67108865,5,7,10,8,17,3,6,9]],
    [[8388542],[8388542],[8388542],[8388542],[8648980],[17091372,13],[22178186],[268435457,4],[607760274,13,12]],
    [[70576513],[2603312793],[73627023],[127918513,5,7,10,8,17,3,6,9],[12419546],[12419546],[12419546],[12419546],[12419546]],
    [[16777216],[346895464,2],[609406840],[255821509],[268435456],[87307270,12],[111479568],[20449072,11,46,0,25],[218774964,46,0,25,30,36,2,31]],
    [[67108865,5,7,10,8,3,6,9],[6696962],[6696962],[6696962],[10969020,0],[13112248],[23546336,0],[36273708],[213622971,4]],
    [[6706113238,0,2,61,20,1,18],[54690265],[1073741825],[8876088108,20,1,18],[11967687748,1],[17649034522],[14959594778,18],[15611774000],[8050834036]],
    [[8332377946,1],[13749873284],[10415465206,18],[9949293532],[6408878174],[67108865],[78202287,5,7,10,8,3,6,9],[8388542],[8388542]],
    [[8388542],[13167632],[27036758,25,30],[24982564],[26787854],[59845699536,25,30,12,31,20,1,18,16],[104556365,4],[268435457],[154179865,4]],
    [[1073741825],[336231731,4],[725504028,31],[914165954],[1073741825,4,24],[338231706],[1844271435,45],[3356401065,62],[4294967297,1]],
    [[6034831417],[274877906945,4,24,1,37],[4294955006],[5689742656,1],[7870307356],[59845938114,16],[121203968412],[1286360725746,1,16,47],[32749121535]],
    [[61332157125],[2417875791204,48],[2243255335578],[274877906945,4,24,37],[4294967294],[6827688600,18],[6408878174],[1543500609744,18,16,47,49],[38491315227]],
    [[61332783571],[2900983707310,49,48],[4341765576188],[2803545497832],[1683156575308,63],[1640664598526],[182629031970,16],[77372642341,4,24,1,37],[8522825726]],
    [[8522825726],[63210374982],[189011893799],[121202989840],[112627217],[1222690774,64,36,2],[270519851,5,7,10,8,3,6,9],[40287242],[40287242]],
    [[40287242],[40287242],[40287242],[236827656,36,50,2],[268435456,50],[407269574],[268899746,2],[358740736],[268435456]],
    [[3205600845],[802696987,5,7,10,8,3,6,9],[66584066],[66584066],[66584066],[66584066],[66584066],[137668410],[1073741824]],
    [[24163055557,5,7,10,8,3,6,9,65,1,26],[134216702],[134216702],[134216702],[134216702],[134216702],[156399820],[633370468],[274877906944,29,51,20,1,38,16]],
    [[5543059775,1],[12275148423],[17179869185,1],[68719476737],[25958525655,1],[274877906944,38,16],[51410276955],[84110066725],[25958637873]],
    [[34273713595,1],[97478800276],[68719476737,1],[68719476736],[382723179610,29,51,20,38,16],[8184714923],[18717757671,26],[20161733405],[36244437487,26]],
    [[68719476737],[46817135467,26],[103240629915],[72476792043,26],[310964182354],[46097394117],[477309224,2],[859292414,66],[982389184]],
    [[260667308],[261380288,31],[240774880],[198713342],[23550308,0],[36283134,15],[41953846],[27040948,25,30],[24987036]],
    [[26787854],[20143622],[1212650,17],[2558758,23,11],[3527870,11],[4194304],[3211904],[2201930,11],[2534582]],
    [[262144,67,28],[341912,28],[761016],[344028],[157382]]] : List (List (List ℕ))).map (fun c=>c.map (fun r=>(r.headD 0,r.tail.map (fun i=>primes[i]!))))
  apply checked_segments (lo:=(5/8-1/1000000000000000:ℚ)) (hi:=(5/8+1/1000000000000000:ℚ)) (by norm_num) dis lp rp leq req low high live (close8p3 dis lp rp leq req low high) [3,5,7,11,13,17,31,29,19,23,53,41,957251682949576297102694,5715047052527194399799441,629611002522750772375652995,504262214554488984226247523549,581333751550130826524676303931,3262508777615601356617093862743] blocks
  · decide +kernel
  · intro k h
    change k<37 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9000000 in
theorem close8p1 : ¬∃s∈([([3,7,13,47,103],[31,61,127,8191,16381]),([3,7,13,47,103],[31,61,127,8191,31231]),([3,7,13,47,103],[31,61,127,8191,131071]),([3,7,13,47,103],[31,61,127,15493]),([3,7,13,47,103],[31,61,127,31231]),([3,7,13,47,103],[31,61,487]),([3,7,13,47,127],[31,61]),([3,7,13,47,751],[31,61]),([3,7,13,47,1663],[31,61]),([3,7,13,47],[31,127]),([3,7,13,103],[31]),([3,7,13,127],[31]),([3,7,13,191],[31]),([3,7,13,311],[31]),([3,7,13,383],[31]),([3,7,23],[]),([3,7,31],[]),([3,7,41],[]),([3,7,47],[]),([3,7,83],[]),([3,7,127],[]),([3,11],[]),([3,23],[]),([7],[])]: List (List ℕ×List ℕ)).map (fun v=>((v.1.getLastD 2,v.1.toFinset),(v.2.getLastD 2,v.2.toFinset))), L.filter (fun q => q ≤ s.1.1) = s.1.2 ∧ R.filter (fun q => q ≤ s.2.1) = s.2.2 := by
  intro live
  let primes : Array ℕ := #[1048573,524287,3405823,131071,4194271,16777183,63926143,2147483647,49209343,31231,624727,67108351,54493183,524221,33554167,770047,33548287,499711,7995391,262111,8191,16381,1048447,487,499423,536866807,2096893,108973063,210943,15990781,6007,127,1951,1073733343,751,823,13183,309823,1663,15607,8182546303,9995647,27257983,851863]
  let blocks : List (List (ℕ×List ℕ)) := ([[[4194304,34,35,36,3,28,37,1,15],[32763],[32763],[237283,9],[335943,3],[569577],[3151161,9,17,1],[569848,28],[735400]],
    [[4194305,1],[16452403,0],[55740037],[5380581,0],[7920871],[6023525,9,3,17,1],[421886],[2078412,1,15],[4194304,15,0]],
    [[6992982,0],[15741222],[5822556],[3136676],[46286275,1],[6660788,15],[46877054],[45318035,0,18,5],[18966232,15]],
    [[22922475,18],[27926483],[67108865,29,5,16],[68814989,5,16],[92537581,16],[111813871],[78934501],[67958225,16],[77809289]],
    [[67108865],[54522733],[16777217,9,3,17,1,18],[619646],[1048576,1],[2315684,0],[3198686],[4958654,1],[18358597]],
    [[5611150],[19280921],[30454480,15,0],[16777217,9,3,17,18],[1540094],[2228940,0],[2708774],[14486750,0],[67108864]],
    [[19976547],[31509965,9,3,17,18],[2097146],[2097146],[10227670],[46919009,29],[62104133],[10891186],[573817,3,19]],
    [[1048577,19,1],[1162825,13,1],[1349981,1],[2011127],[1687443],[1276535],[701859],[353185],[65537]],
    [[65537],[1025],[1025,23],[1491],[37078,38,30,20],[19779,31,23,32,20],[3326],[5752],[62964,30,20]],
    [[262144,20,3],[85047,39],[1048577,3,24,1],[8443696,21,19,1,22,2],[262143],[4765493,24,1],[281028179,1,4,6,11],[7917304,13,2],[418016023,0,4,5,6,11]],
    [[16777216,2],[22373038],[67108864,2],[178737545,5,14,6],[493896423,14,6],[199525759609,6,33,7],[1073741824,8],[3567947201,33],[4294967297,7]],
    [[5308515757],[17179869184,8,7],[2147466687],[53984117554],[40489093004,8],[4294967295],[1073741825],[268435457,6],[312047021]],
    [[233034627],[608462112,2,8,12],[67077337],[3341259536,12],[1073741825,6,11],[6213331488,7],[10916510974],[10087815834,7],[17179869184]],
    [[2157541914],[918556113,11],[4294967297,25,7],[7798605895,7],[14910417209],[5450083829],[869202507],[9819542],[67108864,13,1,2]],
    [[8388543],[8388543],[119586099,14],[215663355,6],[268435457],[623837901,11],[3785153259,25],[6160483981,7],[14406834897]],
    [[589726029],[112505663,0,4,5],[16777216,13,2],[16544901,4],[16777217],[27171340],[137842880,13,2,8,12],[8388543],[74140153,5,14]],
    [[117358429,14],[165635355],[90872563],[179817588,12],[248019072],[174660490],[255012379,11],[268435457],[75335285,24,4]],
    [[10553136,22,0,2],[19263954,0,26,2],[284546857,4,6,11],[87735716,26,2],[43770537],[120218697,14],[217729541,6],[268435457],[641445801,11]],
    [[4294967297,25,7],[8451473427,7],[17179869185,40],[19334806993],[5120374437],[605436705],[45239804,2,5],[125873896,5,8],[237013918,8]],
    [[268435456],[149826762],[54409536],[29797820],[19261296,2],[29791460],[13087696],[182804920,22,0,2,5,8,12],[16451209]],
    [[16455087],[67108865,14],[67108865],[358069654,8,12,27],[656741670,12,27],[1568207402],[790195264],[607599754],[337957114]],
    [[238082296,12,27],[268435456],[217946126],[231300518],[16777216,26,2],[46383508,2],[268435456,8],[419645022],[27149700]],
    [[10642412],[1654401,1],[5052645,0],[12705409],[3183759,0],[4194305],[309248],[162938,21],[403096,3]],
    [[722666],[65537,21,9],[91117,9],[143415],[68479],[67808,20],[918036,21,3,19],[206587,31,23,32,9],[32762]],
    [[32762],[32762],[886921,3],[4194305,1],[19806113,0,4],[67108864,10,41,42,16],[12186777,4],[16080329],[67108864,16]],
    [[75334566],[60467468],[67108864],[32657225],[1643804,19,1,10],[2703456,13,1,10],[3989266,1,10],[6296640,10,0],[10154860,0,4]],
    [[17974608,4],[24550262],[11965482],[8998384,4],[10079624],[4194304],[4194304,10,0],[4593490,0],[6325326]],
    [[4842368],[2779286],[2555528,10,43,22,0],[2570086,22,0],[3035084,0],[3705412],[3035018],[2405192,0],[2807708]],
    [[2910200,0],[3379118],[2910152],[1475502],[1048576,13,1],[1048576,1],[1643920,10],[1475628],[1374520,10]],
    [[1249454],[73910,21],[118438],[11930],[1507]]] : List (List (List ℕ))).map (fun c=>c.map (fun r=>(r.headD 0,r.tail.map (fun i=>primes[i]!))))
  apply checked_segments (lo:=(5/8-1/1000000000000000:ℚ)) (hi:=(5/8+1/1000000000000000:ℚ)) (by norm_num) dis lp rp leq req low high live (close8p2 dis lp rp leq req low high) [3,5,7,11,17,31,29,19,13,37,53,23,355878052295,535737589847,6255794189099,6684557041347,6819063889301,106549942148771] blocks
  · decide +kernel
  · intro k h
    change k<30 at h
    interval_cases k <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 9000000 in
theorem close8p0 : ¬∃s∈([((2,∅),(2,∅))]:List ((ℕ×Finset ℕ)×(ℕ×Finset ℕ))), L.filter (fun q => q ≤ s.1.1) = s.1.2 ∧ R.filter (fun q => q ≤ s.2.1) = s.2.2 := by
  intro live
  let primes : Array ℕ := #[1983103,4194271,1048573,2096893,524287,770047,16381,127,16777183,54001663,8191,1048447,487,13183,131071,524221,33554167,751,823,210943,309823,67108351,262111,23,13,31,61,223,307,7,11,47,43,1231,3583,1951,991,103,15493,31231,33548287,79314943,3,41,83,1777,613,191,311,383,1663,6007,2478403]
  let blocks : List (List (ℕ×List ℕ)) := ([[[16,42,29],[48,29,30,23],[256,30,24,23,25,43,31,44,7],[65,25],[1025,26,7],[1024,24,32,7,27,28],[123],[549,7],[2057,12]],
    [[4097],[7602,27,28,33,45,34],[3763,12],[16385,10],[30243],[4253,12,35],[16384,46,10],[7699],[22624]],
    [[9337],[10438],[7876],[9236],[2080],[1024],[7966,24,32,27,28,33,34],[255],[511]],
    [[4097,36],[4629],[5283,36],[15795],[16384,10],[23188],[11030],[65,25],[1612,23,31,37,7,47,48,49]],
    [[257,26,7],[287,7],[1025,12],[1025],[359],[459,26,7],[6292,37,7,17,50],[1025,7,12],[65537,12,35,10,38,39]],
    [[5320,17,18],[17846,18,51,10],[16385,10],[26043],[28384,10,13],[65536,13,6],[78636,6],[131066],[71682]],
    [[38834],[36784,13,6],[47926,6],[63376],[45250],[16384,10],[27114],[33316,17,18,10,13],[12647]],
    [[15495],[65536,13,6],[108230,6],[240810],[95478],[48696],[262145,38,6,39,14],[1794126,17,18,13,14,19,20,4,5],[30987]],
    [[30987],[169945,6],[1068393,14,4],[12884441,4,0,1],[16777216,5,52],[27079737,2,0,1],[43474736],[104137625,1,8,40],[199630186]],
    [[170143843,40,21],[249103625,21],[268435457],[202181531],[129204123],[45399437,8],[54640605],[31879124],[17258321,1]],
    [[26264159],[16777217],[2150329,2],[2593549],[5787529,6,22,4,11,0],[262144],[6986366,19,20,4,5],[4194305,15,4,0],[16777217,4,0]],
    [[15152156,5,1],[94730683,2,0,8],[16777516,1],[25166596],[45142228,1],[127036156,16],[185589760],[178917165],[16777216]],
    [[48754085],[17948247,2,0],[69232582,5,1],[16100627,0],[23562977],[322997873,0],[32248248],[67108865,8],[69857027]],
    [[4435923],[10065975,15,4,0],[16777216,4,1],[10069017,0],[16777217],[18718774],[16777216,1],[18729296],[16777217]],
    [[109922422,5,2,1,8,9],[10348161,15,0],[23273698,2,1],[67108865,0],[67108864,1],[239917108,16,9],[298223986,9],[455412274],[268435456]],
    [[35630702,8],[41083982],[16777217],[16777217,15,0],[16777216,1],[20151248],[41644857],[166113863,15,0],[10814822]],
    [[46465480,8],[56192226],[186149456,9,21,41],[237267300,21],[268435456],[225189832,41],[205327562],[163611504],[125945326]],
    [[17461372,1],[26737326],[82708516,19,20,5,1],[3818431,11,2],[4194305,2,0,3],[5199149,0,3],[6652585,3],[9043539],[6553173]],
    [[4351791,3],[5261795],[4309029],[4194305,0],[4351609],[4440209,11,2,0],[6861907,2,0,3],[15092275,0,3],[21464233,3]],
    [[80413355],[20462669],[9642233,3],[15632547],[9434785],[6861457,0],[9641345],[5458725],[15512823,11,2,0]],
    [[77400053,2,0,3,8],[17470322,1],[26758312],[50534244,1],[181549862,16,9],[268435456,9],[347414776],[252208952],[57116050,1]],
    [[268435456,16,9],[467023848,9],[1073741824],[324506498],[125741487],[77342879,0],[50558646,1],[181865210,16,9],[268435456,9]],
    [[348571376],[252817944],[22324981],[246765849,11,2,0,8],[16777216],[16777216],[34896676],[1202513995],[16777217,0,3]],
    [[41568685,3],[69490834,19,20,4,5,1],[4193787],[4194305],[5905429],[10724483],[268435457],[36393953],[9111383]],
    [[10110216,4,5],[16777217,6,14,22,11,0],[1048574],[2205694,5,2],[2897260,2],[3763916],[2674518],[4445930,5,2],[8568506,2]],
    [[16782704],[6875128],[69365816,5,2,8],[10728959,0,3],[16777217,3],[80187829],[16777217],[16777217,0,3],[48584411,3]],
    [[67108864],[41661015],[105828396],[48550617],[67108865,6,14,22,4,11,0],[1540094],[1540094],[3579510],[5714254]],
    [[16777216],[30172874],[3248452,4],[16777216,2],[67108865,6,14,22,11,0],[2097146],[2097146],[3660492],[16777216]],
    [[37089454],[4194304,5,2],[5159264,2],[8744848],[4492940],[2531342]]] : List (List (List ℕ))).map (fun c=>c.map (fun r=>(r.headD 0,r.tail.map (fun i=>primes[i]!))))
  apply checked_segments (lo:=(5/8-1/1000000000000000:ℚ)) (hi:=(5/8+1/1000000000000000:ℚ)) (by norm_num) dis lp rp leq req low high live (close8p1 dis lp rp leq req low high) [3,5,7,11,19,17,13,29,31,41,23,47,3055524269,5903568606,11610215563,33503636839,60863828707,90548766395] blocks
  · decide +kernel
  · intro k h
    change k<29 at h
    interval_cases k <;> decide +kernel
end
theorem no_ratio8 {L R : Finset ℕ} {C D i j : ℕ} (dis : Disjoint L R)
    (lp : ∀q∈L,q.Prime ∧ q≠2 ∧ q≠5) (rp : ∀q∈R,q.Prime ∧ q≠2 ∧ q≠5)
    (leq : C*(∏q∈L,(q+1))=2^i*(∏q∈L,q)) (req : D*(∏q∈R,(q+1))=2^j*(∏q∈R,q))
    (low : (5/8-1/1000000000000000:ℚ)*(∏q∈L,(1+1/(q:ℚ))) ≤ ∏q∈R,(1+1/(q:ℚ)))
    (high : (∏q∈R,(1+1/(q:ℚ))) ≤ (5/8+1/1000000000000000:ℚ)*(∏q∈L,(1+1/(q:ℚ)))) : False := by
  have empty (S : Finset ℕ) (pr : ∀q∈S,q.Prime ∧ q≠2 ∧ q≠5) : S.filter (·≤2)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q h
    obtain ⟨hq,lt⟩:=mem_filter.mp h
    have t:=(pr q hq).1.two_le
    have n:=(pr q hq).2.1
    omega
  exact close8p0 dis lp rp leq req low high ⟨((2,∅),(2,∅)),by decide,empty L lp,empty R rp⟩
end OMA.GaussianPair

/- Two finite exact ratio exclusions give the adjacent-prime exponent cutoff. -/
namespace OMA.GaussianPair
open Finset

theorem disjoint_gaps {L R : Finset ℕ} {C D i j : ℕ} (dis : Disjoint L R)
    (lp : ∀q∈L,q.Prime ∧ q≠2 ∧ q≠5) (rp : ∀q∈R,q.Prime ∧ q≠2 ∧ q≠5)
    (leq : C*(∏q∈L,(q+1))=2^i*(∏q∈L,q)) (req : D*(∏q∈R,(q+1))=2^j*(∏q∈R,q))
    (t : ℚ) (choice : t=5/4 ∨ t=5/8) (low : (t-1/1000000000000000)*(fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) L≤(fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) R)
    (high : (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) R≤(t+1/1000000000000000)*(fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) L) : False := by
  rcases choice with rfl|rfl
  · exact no_ratio4 dis lp rp leq req low high
  · exact no_ratio8 dis lp rp leq req low high

end OMA.GaussianPair

namespace OMA.Direct198

private theorem word_power {M : Type*} [CommMonoid M] (g : M) (k : ℕ) :
    (let bs:=(List.range (k.log2+1)).map (fun i=>(k>>>i)%2)
     if Nat.ofDigits 2 bs=k then bs.foldr (fun b z=>g^b*(z*z)) 1 else g^k)=g^k := by
  have eval (bs : List ℕ) : bs.foldr (fun b z=>g^b*(z*z)) 1=g^(Nat.ofDigits 2 bs) := by
    induction bs with
    | nil=>simp
    | cons b bs ih=>simp only [List.foldr_cons,ih,Nat.ofDigits_cons]; rw [Nat.mul_comm 2 _,pow_add,pow_mul,pow_two]
  dsimp only
  split
  · rename_i hit; rw [eval,hit]
  · rfl

/-- Lucas's criterion checks each row against prime divisors certified earlier. -/
theorem prime_table (rows : List (ℕ×ℕ)) (known out : List ℕ) (kp : ∀p∈known,p.Prime) :
    let power (n g k : ℕ) :=
      let bs:=(List.range (k.log2+1)).map (fun i=>(k>>>i)%2)
      if Nat.ofDigits 2 bs=k then bs.foldr (fun b (z : ZMod n)=>(g:ZMod n)^b*(z*z)) 1 else (g:ZMod n)^k
    let ok (P : List ℕ) (r : ℕ×ℕ) :=
      let n:=r.1
      let f:=P.filter (fun q=>q∣n-1)
      decide (n-1∣f.prod^(n.log2+1) ∧ power n r.2 (n-1)=1 ∧
        ∀q∈f,power n r.2 ((n-1)/q)≠1)
    let step (P : List ℕ) (r : ℕ×ℕ) := if ok P r then some (r.1::P) else none
    rows.foldlM step known=some out → ∀p∈out,p.Prime := by
  intro power ok step tests
  induction rows generalizing known with
  | nil=>change some known=some out at tests; exact Option.some.inj tests ▸ kp
  | cons r rs ih=>
    by_cases h : ok known r=true
    · have info:=of_decide_eq_true h
      dsimp only [power] at info
      simp only [word_power] at info
      have pr : r.1.Prime := by
        refine lucas_primality _ (r.2:ZMod r.1) info.2.1 ?_
        intro p pp dv
        have div:=pp.dvd_of_dvd_pow (dv.trans info.1)
        obtain ⟨q,hq,pq⟩:=(Prime.dvd_prod_iff pp.prime).mp div
        have eq: p=q := (Nat.prime_dvd_prime_iff_eq pp (kp q (List.mem_filter.mp hq).1)).mp pq
        subst p; exact info.2.2 q hq
      apply ih (r.1::known) (fun p hp=>by
        rcases List.mem_cons.mp hp with rfl|hm
        · exact pr
        · exact kp p hm)
      simpa [List.foldlM_cons,step,h] using tests
    · simp [List.foldlM_cons,step,h] at tests

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
/-- No direct seed with the required ordinary child and dyadic shift divides
a binary source of exponent two modulo four through 198. -/
theorem impossible {a p q : ℕ} (lim : a≤198) (ar : a%4=2) (pp : p.Prime)
    (dvd : p∣1+2^a) (res : p%3=1) (qp : q.Prime)
    (child : (ordCompl[2] (1+q)).Prime) (shift : 32∣1+q) (link : 1+p=2*q) : False := by
  let rows : List (ℕ×ℕ) := [(409,21),(421,2),(431,7),(457,13),(463,3),(499,7),(503,5),(521,3),(523,2),(569,3),(593,3),(601,7),(659,2),(661,2),(683,5),(709,2),(727,5),(733,6),(761,6),(823,3),(829,2),(953,3),(997,7),(1013,3),(1021,10),(1033,5),(1049,3),(1069,6),(1093,5),(1181,7),(1201,11),(1249,7),(1297,10),(1319,13),(1321,13),(1327,3),(1381,2),(1429,6),(1433,3),(1483,2),(1543,5),(1613,3),(1657,11),(1709,3),(1801,11),(1951,3),(2113,5),(2341,7),(2371,2),(2503,3),(2539,2),(2621,2),(2663,5),(2953,13),(3041,3),(3061,6),(3121,7),(3461,2),(3517,2),(3539,2),(3541,7),(3739,7),(3761,3),(3821,3),(3881,13),(4027,3),(4211,6),(4421,3),(4637,2),(4657,15),(4733,5),(5231,7),(5233,10),(5303,5),(5309,2),(5419,3),(5503,3),(5581,6),(5821,6),(5861,3),(6037,5),(6199,3),(6829,2),(7079,7),(8101,6),(8191,17),(8317,6),(8681,15),(8999,7),(9463,3),(9929,3),(9949,2),(10169,3),(10607,5),(11177,3),(12503,5),(12973,14),(13669,6),(14159,13),(14449,22),(14831,11),(15727,3),(19603,2),(21841,11),(23609,6),(25391,7),(26317,6),(29581,10),(30269,3),(34283,2),(37853,2),(38767,5),(42373,5),(44449,13),(46889,3),(49477,11),(51481,17),(51503,5),(54001,11),(54721,11),(63901,7),(63913,13),(66037,2),(68567,5),(75707,2),(76511,7),(78697,5),(83761,11),(100297,13),(101653,5),(109097,3),(109717,5),(121369,7),(131101,17),(148471,3),(157649,3),(160969,11),(174763,17),(174877,5),(178481,3),(181549,6),(185243,2),(192817,5),(235621,10),(246241,11),(265261,6),(268501,6),(279073,10),(281651,6),(312709,7),(384773,3),(408209,3),(451177,5),(500177,3),(519787,2),(525313,5),(550801,19),(567863,5),(577043,2),(593627,2),(612671,11),(658303,6),(855739,2),(1054267,2),(1084219,2),(2796203,5),(2852249,3),(3265673,3),(3456749,3),(3618757,11),(4327489,7),(5521693,5),(5704499,2),(7416361,11),(11540861,2),(12112549,6),(12968821,2),(13063537,5),(13334701,6),(15152453,11),(15358129,7),(16412467,3),(16452031,13),(23650061,3),(25173179,2),(29247661,14),(29491321,17),(34110701,15),(36558773,2),(42875177,3),(43249589,3),(45008489,6),(47392381,6),(69394447,3),(69581623,5),(106979941,6),(107367629,3),(148587949,6),(168410989,7),(178978823,5),(184481113,15),(231769777,5),(369307553,3),(536903681,7),(568210697,3),(586477649,3),(715827883,5),(869467061,3),(916978591,11),(1182468601,14),(1326700741,13),(2559066073,15),(3019242689,6),(3555339061,6),(4959325597,6),(4977454861,13),(4999465853,3),(5585522857,5),(7484047069,10),(10686744839,7),(19707683773,5),(27920807689,7),(40388473189,10),(46202197673,3),(53567812937,3),(104399276341,6),(112756658491,2),(118750098349,6),(209957719973,14),(275415303169,7),(368140581013,6),(394563864677,3),(415878438361,17),(472287102421,10),(667055378149,6),(1100639243449,13),(1759217765581,6),(2932031007403,3),(3630105520141,6),(4981857697937,5),(5415624023749,6),(8463901912489,17),(9739278030221,3),(15975607282273,5),(17637260034881,3),(70334392823809,19),(76096559910757,5),(108140989558681,17),(140737471578113,3),(159008132938211,2),(649301712182209,13),(951088215727633,5),(1801439824104653,3),(8861085190774909,6),(22170214192500421,6),(148067197374074653,5),(276696631250953741,6),(556338525912325157,3),(2416923620660807201,3),(4611545283086450689,11),(7226904352843746841,11),(381364611866507317969,11),(9444732965601851473921,23),(579017791994999956106149,6),(604462909806215075725313,3),(123794003928545064364330189,6)]
  let base : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397]
  let P:=rows.reverse.map Prod.fst ++ base
  have primes : ∀r∈P,r.Prime := prime_table rows base P (by decide +kernel) (by decide +kernel)
  let blocked (r : ℕ) :=
    let q:=(r+1)/2
    decide ((∃d∈([5,7,37,41]:List ℕ), 1<d ∧ d<q ∧ d∣q) ∨
      ∃z∈([(5,1),(6,65),(6,370253)]:List (ℕ×ℕ)),1+q=2^z.1*z.2)
  let ok (i : ℕ) :=
    let V:=2^(4*i+2)+1
    let F:=P.filter (fun r=>r∣V)
    decide (V∣F.prod^198 ∧ ∀r∈F,r%3=1 → r%64=61 →
      blocked r=true)
  have all : (List.range 50).all ok=true := by decide +kernel
  let i:=a/4
  have hi : i∈List.range 50 := List.mem_range.mpr (by dsimp [i]; omega)
  have idx : a=4*i+2 := by dsimp [i]; omega
  have v : p∣2^(4*i+2)+1 := by rwa [←idx,Nat.add_comm]
  have row:=of_decide_eq_true (List.all_eq_true.mp all i hi)
  obtain ⟨r,hr,div⟩:=(Prime.dvd_prod_iff pp.prime).mp (pp.dvd_of_dvd_pow (v.trans row.1))
  have eq: p=r := (Nat.prime_dvd_prime_iff_eq pp (primes r (List.mem_filter.mp hr).1)).mp div
  subst r
  obtain ⟨k,hk⟩:=shift
  have residue : p%64=61 := by omega
  have bad:=of_decide_eq_true (row.2 p hr res residue)
  rw [show (p+1)/2=q by omega] at bad
  rcases bad with ⟨d,_,one,lt,dv⟩|⟨z,mem,eq⟩
  · exact Nat.not_prime_of_dvd_of_lt dv one lt qp
  · have prop : ¬2∣z.2 ∧ ¬z.2.Prime := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl
      · exact ⟨by decide,Nat.not_prime_one⟩
      · exact ⟨by decide,Nat.not_prime_of_dvd_of_lt (by decide : 5∣65) (by decide) (by decide)⟩
      · exact ⟨by decide,Nat.not_prime_of_dvd_of_lt (by decide : 13∣370253) (by decide) (by decide)⟩
    rw [eq,Nat.ordCompl_pow_mul_of_not_dvd z.1 Nat.prime_two prop.1] at child
    exact prop.2 child
end OMA.Direct198

/- The 301-charge cutoff rules out every eligible direct seed. -/
namespace OMA.ResidualGaussian
open Finset

theorem small_direct_zero {c U : ℕ} (oc : Odd c) (cu : c≤U) :
    ∃T : Finset ℕ, (∀q∈T,q.Prime ∧ q≠2 ∧ ¬q∣c ∧ (q∣5*U ∨ ∃r∈T,q<r ∧ q∣r+1)) ∧
    (let N:=U*(∏q∈T,(q+1)); let D:=c*(∏q∈T,q); let d:=(D/N.gcd D)/5
     ∀m l (P : Finset ℕ), m=2*l+1 → (∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣c) →
       (4^m+1)*U*(∏q∈P,(q+1))=2^(2*m+1)*c*(∏q∈P,q) → d≤301 →
       (P.filter (fun p=>p∣1+2^(2*m) ∧ p%3=1 ∧ ∃q∈P, ordCompl[2] (1+q)∈P ∧
         32∣1+q ∧ 1+p=2*q))=∅) := by
  obtain ⟨T,cert,bound⟩:=fixed_cutoffs oc cu
  refine ⟨T,cert,?_⟩
  intro N D d m l P idx pr flat sm
  have lim:=(bound m l P idx pr flat).1 sm
  apply filter_eq_empty_iff.mpr
  intro p hp
  rintro ⟨dv,pm,q,hq,child,shift,link⟩
  exact OMA.Direct198.impossible lim (by omega) (pr p hp).1 dv pm (pr q hq).1
    (pr _ child).1 shift link

end OMA.ResidualGaussian

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R2_H2_R2_H2_R2
open Finset
-- The odd core factorization below is from Denyven’s reduction in PR 45259.
/-- Factor the prime-power contributions from 2 and from the odd core. -/
private lemma split_core {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) =
      (2 ^ a + 1) * (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) := by
  have hpow : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have hodd : ¬ 2 ∣ c := by obtain ⟨n, hn⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => hodd (Nat.dvd_of_mem_primeFactors h)
  have hf (p : ℕ) : (2 ^ a * c).factorization p =
      (if 2 = p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hpow hc.pos.ne', Nat.prime_two.factorization_pow]
    simp [Finsupp.single_apply, eq_comm]
  rw [Nat.primeFactors_mul hpow hc.pos.ne', Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert h2, hf]
  simp only [if_true, Nat.factorization_eq_zero_of_not_dvd hodd, add_zero, Nat.add_comm 1 (2^a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have hne : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hf, if_neg hne, zero_add]

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ A : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      a % 4 ≠ 2 → 5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      a ≤ A

def H2 : Prop :=
  ∀ d s : ℕ, ∃ A : ℕ, ∀ m i e : ℕ, ∀ L R : Finset ℕ,
    Odd d → Odd m → 5*d<2^s → 2^s<10*d → m.primeFactorsList.length≤(5*d).primeFactorsList.length+1 →
    301<d → e∉([3, 5, 7, 9, 11, 15, 17, 19, 21, 23, 27, 31, 33, 35, 37, 43, 47, 51, 57, 59, 63, 65, 67, 69, 71, 73, 77, 79, 93, 97, 99, 105, 111, 117, 119, 123, 127, 129, 131, 137, 139, 141, 143, 149, 151, 157, 161, 163, 169, 177, 179, 189, 191, 193, 201, 207, 213, 217, 219, 231, 237, 243, 249, 253, 255, 257, 259, 263, 269, 271, 277, 281, 283, 289, 291, 293, 301]:List ℕ) → (∀p:ℕ, p.Prime → 100000≤p → d=p^2 → 3∈L∪R) →
    (∀p:ℕ,p.Prime → d=p^2 → (m%8=5 ∨ m%8=7) → p%12=5 ∧ p∣4^m+1) →
    (∀p q : ℕ,p.Prime → q.Prime → d=p*q → 100000000000000000≤p → p≤q →
        1000000000000000001*p<1000000000000000000*q) →
    ¬((∏r∈e.primeFactors,((r:ℚ)/(r-1:ℚ))^(e.factorization r))≤50000000000000001/50000000000000000 ∧
      (∏r∈(d/e).primeFactors,((r:ℚ)/(r-1:ℚ))^((d/e).factorization r))≤50000000000000001/50000000000000000 ∧
      |((d/e:ℕ):ℚ)/(2^(Nat.log 2 (d/e)):ℕ)-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000000000) →
    e∣d → 1<e → e<d → m=i+Nat.log 2 e → 2^s*e≤10*d*2^(Nat.log 2 e) →
    Disjoint L R → (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) →
    (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) →
    ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*(∏q∈R,(q+1))=
      2^(2*m+1-s-i)*(d/e)*(∏q∈R,q) → 2*m≤A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R2_H2_R2.H2 := by
  intro other gaussian c oc sf
  obtain ⟨A,non⟩:=other c oc sf
  let U:=∏p∈c.primeFactors,(1+p^c.factorization p)
  have cu : c≤U := OMA.GeneralDirectCap.unitary_ge oc.pos
  obtain ⟨T,_,applyModel⟩:=OMA.ResidualGaussian.fixed_model_three oc cu
  let N:=U*(∏q∈T,(q+1))
  let D:=c*(∏q∈T,q)
  let s:=(N/N.gcd D).factorization 2
  let d:=(D/N.gcd D)/5
  obtain ⟨J,bound⟩:=gaussian d s
  refine ⟨A+J+4*(max 80 (Nat.clog 2 (32*d^2)))+2,?_⟩
  intro a S b u ha hsz hsub hp hbal
  by_cases ar : a%4=2
  swap
  · have lim:=non a S ar ha hsz hsub hp hbal
    omega
  let l:=a/4
  let m:=2*l+1
  have idx : m=2*l+1 := rfl
  have ax : a=2*m := by dsimp [m,l]; omega
  let cut:=max 80 (Nat.clog 2 (32*d^2))
  have big : cut≤l ∨ a≤4*cut+2 := by omega
  rcases big with large|short
  swap
  · omega
  have pp (q : ℕ) (h : q∈S) : q.Prime ∧ q≠2 ∧ ¬q∣c :=
    ⟨(hp q h).1,by have:= (mem_Icc.mp (hsub h)).1; omega,fun div=>(hp q h).2 (dvd_mul_of_dvd_right div _)⟩
  have flat : (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*c*(∏q∈S,q) := by
    have pow : (2:ℕ)^a=4^m := by rw [ax,pow_mul]; rfl
    change (∏p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*(∏q∈S,(1+q))=
      2*(2^a*c)*(∏q∈S,q) at hbal
    rw [split_core (a:=a) (by omega) oc] at hbal
    rw [←pow,←ax,pow_succ]
    simpa only [U,Nat.add_comm 1,mul_assoc,mul_comm,mul_left_comm] using hbal
  have lg80 : 80≤l := (le_max_left ..).trans large
  have lg : 50≤l := by omega
  have span : 32*d^2≤2^l := (Nat.le_pow_clog (by decide : 1<2) _).trans
    (Nat.pow_le_pow_right (by decide) ((le_max_right ..).trans large))
  obtain ⟨od,_,gx,ux,charge,L,R,e,i,dis,ord,ed,one,lt,ti,disc,left,right⟩:=applyModel m l S idx ⟨by omega,span⟩ pp flat
  obtain ⟨aboveCut,ex,three,modular⟩:=OMA.ResidualGaussian.restrictions idx lg span od gx ux ed one lt ti disc dis
    (fun q h=>(ord q h).2.2) left right
  have far (p q : ℕ) (pp : p.Prime) (qp : q.Prime) (dp : d=p*q)
      (sz : 100000000000000000≤p) (order : p≤q) :
      1000000000000000001*p<1000000000000000000*q := by
    by_contra! near
    exact OMA.ResidualGaussian.no_adjacent_late @OMA.GaussianPair.disjoint_gaps (d:=d) (s:=s) idx lg80 span
      gx ux ed one lt ti disc dis (fun r h=>(ord r h).2.2) left right pp qp dp sz order near
  have separate : ¬((∏r∈e.primeFactors,((r:ℚ)/(r-1:ℚ))^(e.factorization r))≤50000000000000001/50000000000000000 ∧
      (∏r∈(d/e).primeFactors,((r:ℚ)/(r-1:ℚ))^((d/e).factorization r))≤50000000000000001/50000000000000000 ∧
      |((d/e:ℕ):ℚ)/(2^(Nat.log 2 (d/e)):ℕ)-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000000000) := by
    rintro ⟨ca,cb,small⟩
    exact OMA.ResidualGaussian.no_normalized_split @OMA.GaussianPair.disjoint_gaps (d:=d) (s:=s) idx lg80 span
      od gx ux ed one lt ti disc dis (fun r h=>(ord r h).2.2) left right ca cb small
  have lim:=bound m i e L R od ⟨l,idx⟩ gx ux charge aboveCut ex three modular far separate ed one lt ti disc dis (fun q h=>(ord q h).2.2) left right
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R2_H2_R2_H2_R2
