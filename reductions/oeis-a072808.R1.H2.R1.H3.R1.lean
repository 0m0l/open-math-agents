import OMAReductions.R_oeis_a072808_R1_H2_R1
import Mathlib

/-!
# A072808, even numbers with two odd prime divisors

Credit: @para1lel. We use the support and quotient windows of @parton69
(oeis-a072808.R1.H2.R1), following @ptc-prover-bot (#102409).
Giovanni Resta's bounded search is reported in OEIS A072808.

Write the odd factors as pP and qQ, with P,Q odd powers of the primes.
Clearing the two geometric sums yields an integral coefficient times P Q
whose value is the sum of two missing tails and a small error. For quotient
four this forces both exponents to be two or four. For quotient nine we get
Q = q. In both cases a single division recovers the larger prime from the
preceding factors. The two remaining searches are finite for fixed a.
-/

namespace OMA.R_oeis_a072808_R1_H2_R1_H3_R1
open ArithmeticFunction

-- Adapted from @parton69's odd_square_two_support, two_odd_prime_support and
-- sigma_prime_pow_int in the A072808.R1.H2.R1 reduction.
open ArithmeticFunction in
private lemma sigma_shape (a t : ℕ) (ha : 10 < a) (ht : 0 < t) (ho : ¬ 2 ∣ t)
    (hc : t.primeFactors.card = 2) :
    ∃ p q e f U V : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ p+2 ≤ q ∧ t.minFac = p ∧
      t.primeFactors.sup id = q ∧ (p-1)*U+1 = p^2*p^(2*e+1) ∧
      (q-1)*V+1 = q^2*q^(2*f+1) ∧
      ArithmeticFunction.sigma 1 (2^a*t^2) = (4*2^(a-1)-1)*U*V ∧
      Nat.totient (2^a*t^2) = 2^(a-1)*(p-1)*(q-1)*p^(2*e+1)*q^(2*f+1) := by
  obtain ⟨p,q,hpq,hset⟩ : ∃ p q : ℕ, p < q ∧ t.primeFactors = {p,q} := by
    obtain ⟨x,y,hne,hxy⟩ := Finset.card_eq_two.mp hc
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨x,y,h,hxy⟩
    · exact ⟨y,x,h,hxy.trans (Finset.pair_comm x y)⟩
  have data (r : ℕ) (hr : r ∈ t.primeFactors) :
      r.Prime ∧ 3 ≤ r ∧ r % 2 = 1 ∧ 0 < t.factorization r := by
    have hp := Nat.prime_of_mem_primeFactors hr
    have hd := Nat.dvd_of_mem_primeFactors hr
    have hne : r ≠ 2 := fun h => ho (h ▸ hd)
    have h2 := hp.two_le
    exact ⟨hp, by omega, Nat.odd_iff.mp (hp.odd_of_ne_two hne),
      hp.factorization_pos_of_dvd ht.ne' hd⟩
  have hpm : p ∈ t.primeFactors := by simp [hset]
  obtain ⟨hp,hp3,hpo,he⟩ := data p hpm
  obtain ⟨hq,_,hqo,hf⟩ := data q (by simp [hset])
  have hmin : t.minFac = p := by
    have h1 : t ≠ 1 := by intro h; subst t; simp at hc
    have hm : t.minFac ∈ t.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime h1, Nat.minFac_dvd t, ht.ne'⟩
    simp only [hset, Finset.mem_insert, Finset.mem_singleton] at hm
    have hl := Nat.minFac_le_of_dvd hp.two_le (Nat.dvd_of_mem_primeFactors hpm)
    omega
  let e := t.factorization p - 1
  let f := t.factorization q - 1
  have hpow : t^2 = p^(2*e+1+1)*q^(2*f+1+1) := by
    have hprod := Nat.prod_primeFactors_pow_factorization ht.ne'
    rw [hset, Finset.prod_pair hpq.ne] at hprod
    rw [hprod, mul_pow, ← pow_mul, ← pow_mul,
      show t.factorization p * 2 = 2*e+1+1 by omega,
      show t.factorization q * 2 = 2*f+1+1 by omega]
  have hgeom (r n : ℕ) (hr : r.Prime) : (r-1)*sigma 1 (r^n)+1 = r^(n+1) := by
    have h : (sigma 1 (r^n) : ℤ)*((r : ℤ)-1) = (r : ℤ)^(n+1)-1 := by
      rw [sigma_one_apply_prime_pow hr]
      push_cast
      rw [geom_sum_mul]
    have h1 := hr.one_lt.le
    rw [mul_comm]
    exact_mod_cast (eq_sub_iff_add_eq.mp h)
  have h2s : sigma 1 (2^a) = 4*2^(a-1)-1 := by
    have h := hgeom 2 a Nat.prime_two
    rw [show a+1 = 2+(a-1) by omega, pow_add] at h
    change 1 * sigma 1 (2^a) + 1 = 4 * 2^(a-1) at h
    omega
  have h2t : Nat.totient (2^a) = 2^(a-1) := by
    rw [Nat.totient_prime_pow Nat.prime_two (by omega)]
    simp
  have h2 : (2^a).Coprime (t^2) := (Nat.prime_two.coprime_iff_not_dvd.mpr ho).pow _ _
  have hcop : (p^(2*e+1+1)).Coprime (q^(2*f+1+1)) :=
    ((Nat.coprime_primes hp hq).mpr hpq.ne).pow _ _
  refine ⟨p,q,e,f,sigma 1 (p^(2*e+1+1)),sigma 1 (q^(2*f+1+1)),hp,hq,hp3,
    by omega,hmin,by simp [hset,sup_eq_right.mpr hpq.le],?_,?_,?_,?_⟩
  · rw [hgeom p _ hp, ← pow_add, show 2*e+1+1+1 = 2+(2*e+1) by omega]
  · rw [hgeom q _ hq, ← pow_add, show 2*f+1+1+1 = 2+(2*f+1) by omega]
  · rw [isMultiplicative_sigma.map_mul_of_coprime h2, h2s, hpow,
      isMultiplicative_sigma.map_mul_of_coprime hcop, mul_assoc]
  · rw [Nat.totient_mul h2, h2t, hpow, Nat.totient_mul hcop,
      Nat.totient_prime_pow_succ hp, Nat.totient_prime_pow_succ hq]
    ac_rfl


/-- A nonzero small remainder fixes the last prime by one division.
Here B and C are the sigma and scaled totient of the preceding factors. -/
private lemma recover_last (B C V Q q r : ℤ) (hb : 1000 ≤ B)
    (hq : 5 ≤ q) (hQ : q ≤ Q) (hr : 5 ≤ r) (hr' : r ≤ 61)
    (hv : (q-1)*V+1 = q^2*Q) (he : B*V = C*(q-1)*Q + r) :
    0 < C-B ∧ Q ≤ B+r*(q-1) ∧ 2*C/(C-B) = q := by
  let F := B*q^2-C*(q-1)^2
  have ep : F*Q = B+r*(q-1) := by
    dsimp [F]
    linear_combination (q-1)*he - B*hv
  have hf : 1 ≤ F := by
    have : 0 < F := pos_of_mul_pos_left (by rw [ep]; nlinarith) (by omega : 0 ≤ Q)
    omega
  have hQ' : Q ≤ B+r*(q-1) := by nlinarith [mul_le_mul_of_nonneg_right hf (show 0 ≤ Q by omega)]
  have small : 2*F < B := by
    apply lt_of_mul_lt_mul_right _ (by omega : 0 ≤ Q)
    linarith only [mul_nonneg (show 0 ≤ B-1000 by omega) (show 0 ≤ q-5 by omega),
      mul_nonneg (show 0 ≤ 61-r by omega) (show 0 ≤ q-1 by omega),
      mul_le_mul_of_nonneg_left hQ (show 0 ≤ B by omega), hb,hq,ep]
  have hd : 0 < C-B := by
    by_contra! bad
    dsimp [F] at small
    nlinarith only [small, mul_nonpos_of_nonpos_of_nonneg bad (sq_nonneg (q-1)),
      mul_pos (show 0 < B by omega) (show 0 < 4*q-3 by omega)]
  refine ⟨hd, hQ', le_antisymm ?_ ?_⟩
  · apply Int.lt_add_one_iff.mp
    apply (Int.ediv_lt_iff_lt_mul hd).2
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ q-1 by omega)
    dsimp [F] at small
    nlinarith only [small,hd,hb]
  · apply (Int.le_ediv_iff_mul_le hd).2
    apply le_of_mul_le_mul_right _ (show 0 < q by omega)
    dsimp [F] at hf
    nlinarith only [hf,hd,hb]

private lemma four_range (A p q P Q U V r : ℤ) (ha : 1024 ≤ A)
    (hp : 8*A-2 < p) (ho : p%2 = 1) (hq : p+2 ≤ q)
    (hP : p ≤ P) (hQ : q ≤ Q) (hr : 5 ≤ r) (hr' : r ≤ 61)
    (hu : (p-1)*U+1 = p^2*P) (hv : (q-1)*V+1 = q^2*Q)
    (he : (4*A-1)*U*V = 4*A*(p-1)*(q-1)*P*Q+r) :
    8*A < p ∧ q < p^2 ∧
    2*(4*A*(p-1)*P)/(4*A*(p-1)*P-(4*A-1)*U) = q := by
  have hp1 : 1000 < p := by omega
  have hP1 : 1 < P := by omega
  have hu1 : 1 ≤ U := by
    have hn : 0 < (p-1)*U := by nlinarith only [hu, mul_le_mul_of_nonneg_left hP1.le (sq_nonneg p), hp1]
    have := pos_of_mul_pos_right hn (by omega : 0 ≤ p-1)
    omega
  let D := 4*A*(p-1)*P-(4*A-1)*U
  have ⟨hd,_,eq⟩ := recover_last ((4*A-1)*U) (4*A*(p-1)*P) V Q q r
    (by nlinarith) (by omega) hQ hr hr' hv (by linarith only [he])
  change 0 < D at hd
  have defD : D*(p-1) = ((p-8*A)*p+4*A)*P+(4*A-1) := by
    dsimp [D]
    linear_combination -(4*A-1)*hu
  have pa : 8*A < p := by
    by_contra! bad
    rw [show p-8*A = -1 by omega] at defD
    nlinarith only [defD, mul_pos hd (show 0 < p-1 by omega),
      mul_nonneg (show 0 ≤ p-4*A by omega) (show 0 ≤ P-1 by omega), hp]
  refine ⟨pa,?_,eq⟩
  rw [← eq]
  apply (Int.ediv_lt_iff_lt_mul hd).2
  have lb : P ≤ D := by
    apply le_of_mul_le_mul_right _ (show 0 < p-1 by omega)
    have t : p-1 ≤ (p-8*A)*p+4*A := by
      nlinarith [mul_nonneg (show 0 ≤ p-8*A-1 by omega) (show 0 ≤ p by omega)]
    linarith only [defD,mul_le_mul_of_nonneg_right t (show 0 ≤ P by omega),ha]
  have aux : 8*A*(p-1) < p^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left lb (sq_nonneg p),
    mul_lt_mul_of_pos_right aux (show 0 < P by omega)]


/-- On clearing both geometric sums the coefficient is a positive integer.
The two missing tails cannot both be smaller than one half. -/
private lemma tail_alternative (S p q P Q U V K r : ℤ)
    (hs : 0 < S) (hp : 8000 ≤ p) (sp : 2*S < p) (pq : p+2 ≤ q) (qp : q < p^2)
    (hP : p ≤ P) (hQ : q ≤ Q) (hr : 5 ≤ r) (hr' : r ≤ 61)
    (hu : (p-1)*U+1 = p^2*P) (hv : (q-1)*V+1 = q^2*Q)
    (he : S*U*V = K*(p-1)*(q-1)*P*Q+r) : P < p^5 ∨ Q < q^3 := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hP0 : 0 < P := by omega
  have hQ0 : 0 < Q := by omega
  let L := S*p^2*q^2-K*(p-1)^2*(q-1)^2
  have eq : L*P*Q = S*(p^2*P+q^2*Q-1)+r*(p-1)*(q-1) := by
    dsimp [L]
    linear_combination (p-1)*(q-1)*he - S*(q-1)*V*hu - S*(p^2*P-1)*hv
  have hl : 1 ≤ L := by
    have h1 : 1 ≤ p^2*P := by nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ P by omega) (sq_nonneg p)]
    have h2 : 0 < p^2*P+q^2*Q-1 := by linarith [show 0 < q^2*Q by positivity]
    have h3 : 0 < L*P*Q := by
      rw [eq]
      exact add_pos (mul_pos hs h2) (mul_pos (mul_pos (by omega) (by omega)) (by omega))
    have := pos_of_mul_pos_left (pos_of_mul_pos_left h3 hQ0.le) hP0.le
    omega
  by_contra! big
  have low : P*Q ≤ L*P*Q := by
    simpa using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl hP0.le) hQ0.le
  have small : 2*S*q^2 ≤ P := by
    calc
      _ ≤ p*(p^2)^2 := by gcongr
      _ = p^5 := by ring
      _ ≤ _ := big.1
  have large : (2*S+1)*p^2 ≤ Q := by
    calc
      _ ≤ q*q^2 := by gcongr <;> omega
      _ = q^3 := by ring
      _ ≤ _ := big.2
  have rp : 2*r*(p-1)*(q-1) ≤ p^2*P := by
    have lp : p^2 ≤ P := (pow_le_pow_right₀ (show 1 ≤ p by omega) (show 2 ≤ 5 by decide)).trans big.1
    calc
      _ ≤ p*p*P := by gcongr <;> omega
      _ = _ := by ring
  linarith only [eq,low,rp,hs,mul_le_mul_of_nonneg_right small hQ0.le,
    mul_le_mul_of_nonneg_right large hP0.le]

private lemma one_tail (S p q P Q U V K r : ℤ) (hs : 0 < S) (hp : 8000 ≤ p)
    (hq : 8000 ≤ q) (hP : p ≤ P) (hQ : q ≤ Q) (hr : 5 ≤ r) (hr' : r ≤ 61)
    (hu : (p-1)*U+1 = p^2*P) (hv : (q-1)*V+1 = q^2*Q)
    (he : S*U*V = K*(p-1)*(q-1)*P*Q+r) : P ≤ 2*S*q*Q + r*p := by
  have hV : 0 < V := by
    have h1 : 1 < q^2*Q := by nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ Q by omega) (sq_nonneg q)]
    exact pos_of_mul_pos_right (show 0 < (q-1)*V by linarith) (by omega : 0 ≤ q-1)
  have v : V ≤ 2*q*Q := by
    apply le_of_mul_le_mul_left _ (by omega : 0 < q-1)
    linarith only [hv, mul_nonneg (show 0 ≤ q-2 by omega) (show 0 ≤ q*Q by exact mul_nonneg (by omega) (by omega))]
  let L := S*p^2*V-K*(p-1)^2*(q-1)*Q
  have eq : L*P = S*V+r*(p-1) := by
    dsimp [L]
    linear_combination (p-1)*he - S*V*hu
  have hl : 1 ≤ L := by
    have h1 : 0 < L*P := by
      rw [eq]
      exact add_pos (mul_pos hs hV) (mul_pos (by omega) (by omega))
    have := pos_of_mul_pos_left h1 (by omega : 0 ≤ P)
    omega
  linarith only [eq,hr,mul_le_mul_of_nonneg_right hl (show 0 ≤ P by omega),
    mul_le_mul_of_nonneg_left v hs.le]


private lemma small_odd_power (p : ℤ) (e : ℕ) (hp : 5 ≤ p) (h : p^(2*e+1) < p^3) :
    p^(2*e+1) = p := by
  have he : e = 0 := by
    by_contra bad
    exact h.not_ge (pow_le_pow_right₀ (by omega) (by omega))
  rw [he]; norm_num

private lemma four_exponents (S p q U V K r : ℤ) (e f : ℕ)
    (hs : 0 < S) (hp : 8000 ≤ p) (sp : 2*S < p) (pq : p+2 ≤ q) (qp : q < p^2)
    (hr : 5 ≤ r) (hr' : r ≤ 61)
    (hu : (p-1)*U+1 = p^2*p^(2*e+1)) (hv : (q-1)*V+1 = q^2*q^(2*f+1))
    (he : S*U*V = K*(p-1)*(q-1)*p^(2*e+1)*q^(2*f+1)+r) : e ≤ 1 ∧ f ≤ 1 := by
  let P := p^(2*e+1)
  let Q := q^(2*f+1)
  have hq : 8000 ≤ q := by omega
  have hP : p ≤ P := by simpa [P] using pow_le_pow_right₀ (show 1 ≤ p by omega) (show 1 ≤ 2*e+1 by omega)
  have hQ : q ≤ Q := by simpa [Q] using pow_le_pow_right₀ (show 1 ≤ q by omega) (show 1 ≤ 2*f+1 by omega)
  have bound (x y : ℤ) (hx : 8000 ≤ x) (hxs : 2*S < x) (hy : y ≤ x^4) :
      2*S*y+r*x < x^5 := by
    have hrx : r*x < x^4 := by
      have h3 : 61 < x^3 := by nlinarith [show x ≤ x^3 by simpa using pow_le_pow_right₀ (show 1 ≤ x by omega) (show 1 ≤ 3 by decide)]
      linarith only [mul_lt_mul_of_pos_right (hr'.trans_lt h3) (show 0 < x by omega)]
    linarith only [hrx,mul_le_mul_of_nonneg_left hy (show 0 ≤ 2*S by omega),
      mul_le_mul_of_nonneg_right (show 2*S+1 ≤ x by omega) (show 0 ≤ x^4 by positivity)]
  have small : P < p^5 := by
    rcases tail_alternative S p q P Q U V K r hs hp sp pq qp hP hQ hr hr' hu hv he with a|b
    · exact a
    have hqeq : Q = q := small_odd_power q f (by omega) b
    have t : q*Q ≤ p^4 := by rw [hqeq]; nlinarith [sq_nonneg (p^2-q)]
    have h := one_tail S p q P Q U V K r hs hp hq hP hQ hr hr' hu hv he
    linarith only [h,bound p _ hp sp t]
  have he' : e ≤ 1 := by
    by_contra bad
    exact small.not_ge (pow_le_pow_right₀ (show 1 ≤ p by omega) (show 5 ≤ 2*e+1 by omega))
  have hP' : P ≤ p^3 := pow_le_pow_right₀ (by omega) (by omega)
  have t : p*P ≤ q^4 := by
    calc
      _ ≤ p*p^3 := by gcongr
      _ = p^4 := by ring
      _ ≤ _ := by gcongr; omega
  have h := one_tail S q p Q P V U K r hs hq hp hQ hP hr hr' hv hu (by linarith only [he])
  have small' : Q < q^5 := by linarith only [h,bound q _ hq (by omega) t]
  refine ⟨he', ?_⟩
  by_contra bad
  exact small'.not_ge (pow_le_pow_right₀ (show 1 ≤ q by omega) (show 5 ≤ 2*f+1 by omega))


/-- Adapt @parton69's positive-coefficient argument to quotient nine. Here
`B = 4*A-1`, `x = 9*P`, and `2*C = B*(x*(2*q-1)-q^2)-x*(q-1)^2`.
Replacing `Q` by its lower bound `q` lets us cancel `q-1`. -/
private lemma nine_size (B x q Q r C : ℤ) (hb : 4095 ≤ B) (hx : 27 ≤ x)
    (hq : 5 ≤ q) (hl : q ≤ 2*B+1) (hQ : q ≤ Q) (hr : r ≤ 61)
    (hc : 1 ≤ C) (hc' : 2*C = B*(x*(2*q-1)-q^2)-x*(q-1)^2)
    (he : 2*C*Q = B*(x-1)+2*r*(q-1)) : 12 ≤ q ∧ x ≤ q^2+q+1 := by
  have bound : x*(B+q*(2*B+1-q)) ≤ B*(q^2+q+1)+2*r := by
    apply le_of_mul_le_mul_left _ (show 0 < q-1 by omega)
    linarith only [he, mul_le_mul_of_nonneg_left hQ (show 0 ≤ 2*C by omega),
      congrArg (fun z : ℤ => q*z) hc']
  constructor
  · by_contra! h
    have low : B*(q+1) ≤ B+q*(2*B+1-q) := by
      linarith only [mul_le_mul_of_nonneg_left (show B ≤ 2*B+1-q by omega) (show 0 ≤ q by omega)]
    have small : q^2+q+1 ≤ 12*(q+1) := by
      linarith only [mul_nonneg (show 0 ≤ 11-q by omega) (show 0 ≤ q by omega)]
    linarith only [bound, mul_le_mul hx low (by positivity) (by omega),
      mul_le_mul_of_nonneg_left small (show 0 ≤ B by omega),
      mul_nonneg (show 0 ≤ B by omega) (show 0 ≤ q by omega), hb, hr]
  · by_contra! h
    have low : B ≤ B+q*(2*B+1-q) := by
      linarith only [mul_nonneg (show 0 ≤ q by omega) (show 0 ≤ 2*B+1-q by omega)]
    linarith only [bound, mul_le_mul (show q^2+q+1+1 ≤ x by omega) low (by omega) (by omega), hb, hr]

/-- Eliminate `B` with the positive integer coefficient `C`. The quadratic
`q*L-x^2` is positive throughout the allowed interval for `x`, which
excludes every larger odd power of `q` at once. -/
private lemma nine_cube (B x q Q r C L : ℤ) (hb : 4095 ≤ B) (hx : 27 ≤ x)
    (hq : 12 ≤ q) (hu : x ≤ q^2+q+1) (hr : 5 ≤ r) (hr' : r ≤ 61)
    (hc : 1 ≤ C) (hc' : 2*C = B*L-x*(q-1)^2) (hl : L = x*(2*q-1)-q^2)
    (he : 2*C*Q = B*(x-1)+2*r*(q-1)) : Q < q^3 := by
  have hL : 0 < L := by
    apply pos_of_mul_pos_right _ (show 0 ≤ B by omega)
    linarith only [hc, hc', mul_nonneg (show 0 ≤ x by omega) (sq_nonneg (q-1))]
  have hmin : q+1 ≤ 2*x := by
    by_contra! h
    linarith only [hl, hL, hx, mul_le_mul_of_nonneg_left (show 2*x ≤ q by omega) (show 0 ≤ q by omega)]
  have hquad : x^2 < q*L := by
    have hsum : 0 ≤ 4*q^2-3*q-2*x-1 := by nlinarith only [hu,hq]
    linarith only [mul_nonneg (show 0 ≤ 2*x-q-1 by omega) hsum,
      congrArg (fun z : ℤ => q*z) hl,
      mul_nonneg (show 0 ≤ q-5 by omega) (show 0 ≤ q by omega),hq]
  have elim : 2*C*(Q*L-(x-1)) = x*(q-1)^2*(x-1)+2*r*(q-1)*L := by
    linear_combination L*he - (x-1)*hc'
  have hd : 0 < Q*L-(x-1) := by
    apply pos_of_mul_pos_right _ (show 0 ≤ 2*C by omega)
    rw [elim]
    have : 0 < q-1 := by omega
    have : 0 < x-1 := by omega
    positivity
  have high : (x-1)*(x*(q-1)^2+2) < q^3*L := by
    calc
      _ ≤ x*(x*q^2) := by
        apply mul_le_mul (by omega) _ (by positivity) (by omega)
        linarith only [mul_le_mul (show 1 ≤ x by omega) (show 2 ≤ 2*q-1 by omega)
          (by norm_num) (by omega)]
      _ < q^3*L := by linarith only [mul_lt_mul_of_pos_right hquad (show 0 < q^2 by positivity)]
  have rem : 2*r*(q-1) ≤ q^3 := by
    linarith only [mul_le_mul_of_nonneg_right hr' (show 0 ≤ q-1 by omega),
      mul_le_mul_of_nonneg_right (show 122 ≤ q^2 by nlinarith only [hq]) (show 0 ≤ q by omega)]
  apply lt_of_mul_lt_mul_right _ hL.le
  linarith only [elim, mul_le_mul_of_nonneg_right hc hd.le, high, mul_le_mul_of_nonneg_right rem hL.le]

private lemma nine_sharp (A q P Q U V r : ℤ) (ha : 1024 ≤ A) (hq : 5 ≤ q)
    (hl : q < 8*A) (hp : 3 ≤ P) (hQ : q ≤ Q) (hu : 2*U+1 = 9*P)
    (hv : (q-1)*V+1 = q^2*Q) (hr : 5 ≤ r) (hr' : r ≤ 61)
    (he : (4*A-1)*U*V = 9*A*2*(q-1)*P*Q+r) : 9*P ≤ q^2+q+1 ∧ Q < q^3 := by
  let C := (4*A-1)*U*q^2-18*A*P*(q-1)^2
  have ep : C*Q = (4*A-1)*U+r*(q-1) := by
    dsimp [C]
    linear_combination (q-1)*he - (4*A-1)*U*hv
  have hc : 1 ≤ C := by
    have h : 0 < C := by
      apply pos_of_mul_pos_left _ (show 0 ≤ Q by omega)
      rw [ep]
      exact add_pos (mul_pos (by omega) (by omega)) (mul_pos (by omega) (by omega))
    omega
  have ec : 2*C = (4*A-1)*(9*P*(2*q-1)-q^2)-9*P*(q-1)^2 := by
    dsimp [C]
    linear_combination (4*A-1)*q^2*hu
  have eq : 2*C*Q = (4*A-1)*(9*P-1)+2*r*(q-1) := by
    linear_combination 2*ep + (4*A-1)*hu
  obtain ⟨h12,hx⟩ := nine_size (4*A-1) (9*P) q Q r C (by omega) (by omega)
    hq (by omega) hQ hr' hc ec eq
  exact ⟨hx, nine_cube (4*A-1) (9*P) q Q r C _ (by omega) (by omega) h12 hx hr hr' hc ec rfl eq⟩



set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
private lemma nine_trial (a e : ℕ) (ha : 10 < a) (he : e ≤ a) (ha' : a ≤ 128) :
    let A := (2:ℤ)^(a-1)
    let P := (3:ℤ)^(2*e+1)
    let B := (4*A-1)*((9*P-1)/2)
    let C := 18*A*P
    let q := 2*C/(C-B)
    let r := B*(q^2+q+1)-C*q*(q-1)
    r < 5 ∨ 61 < r := by
  let test (i j : ℕ) : Bool :=
    let A := (2:ℤ)^(i+10)
    let P := (3:ℤ)^(2*j+1)
    let B := (4*A-1)*((9*P-1)/2)
    let C := 18*A*P
    let q := 2*C/(C-B)
    let r := B*(q^2+q+1)-C*q*(q-1)
    decide (r < 5 ∨ 61 < r)
  have good : (List.range 118).all (fun i => (List.range (i+12)).all (test i)) = true := by
    unfold test
    decide +kernel
  have h := List.all_eq_true.mp (List.all_eq_true.mp good (a-11)
      (List.mem_range.mpr (by omega))) e (List.mem_range.mpr (by omega))
  dsimp only [test] at h
  rw [show a-11+10 = a-1 by omega] at h
  exact of_decide_eq_true h

private lemma nine_exp (a e : ℕ) (q : ℤ) (ha : 10 < a) (hq : 5 ≤ q)
    (hl : q < 8*(2:ℤ)^(a-1)) (hb : 9*(3:ℤ)^(2*e+1) ≤ q^2+q+1) : e ≤ a := by
  by_contra! bad
  have eq : (2:ℤ)^(2*e+1) = 2^(a-1)*2^(a-1)*2^5*2^(2*(e-a-1)) := by
    rw [← pow_add, ← pow_add, ← pow_add]
    congr 1
    omega
  have lo : 32*((2:ℤ)^(a-1))^2 ≤ (3:ℤ)^(2*e+1) := by
    have lt : (2:ℤ)^(2*e+1) ≤ (3:ℤ)^(2*e+1) := by gcongr; norm_num
    refine le_trans ?_ lt
    rw [eq]
    linarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ (show (1:ℤ) ≤ 2 by decide) (n := 2*(e-a-1)))
      (sq_nonneg ((2:ℤ)^(a-1)))]
  nlinarith [mul_self_le_mul_self (by omega : 0 ≤ q+1) (show q+1 ≤ 8*(2:ℤ)^(a-1) by omega)]


/-- Four choices of odd exponents per initial prime, with no search over q. -/
def H1 : Prop := ∀ a e f r : ℕ, 10 < a → e ≤ 1 → f ≤ 1 →
    r ∈ ({5,21,25,29,37,41,45,49,53,55,57,61} : Finset ℕ) →
    let A := (2:ℤ)^(a-1)
    ∀ p : ℤ, p.toNat.Prime → 8*A < p → p < 16*A →
    let P := p^(2*e+1)
    let U := (p^2*P-1)/(p-1)
    let B := (4*A-1)*U
    let C := 4*A*(p-1)*P
    let q := 2*C/(C-B)
    let Q := q^(2*f+1)
    let V := (q^2*Q-1)/(q-1)
    q.toNat.Prime → p+2 ≤ q → q < p^2 → B*V ≠ C*(q-1)*Q+r

/-- One candidate per pair of exponents at 2 and 3. -/
def H2 : Prop := ∀ a e r : ℕ, 128 < a → e ≤ a →
    r ∈ ({5,21,25,29,37,41,45,49,53,55,57,61} : Finset ℕ) →
    let A := (2:ℤ)^(a-1)
    let P := (3:ℤ)^(2*e+1)
    let B := (4*A-1)*((9*P-1)/2)
    let C := 18*A*P
    let q := 2*C/(C-B)
    q.toNat.Prime → 5 ≤ q → q < 8*A → 9*P ≤ q^2+q+1 →
    B*(q^2+q+1) ≠ C*q*(q-1)+r


lemma use_four (h : H1) (a e f r : ℕ) (ha : 10 < a)
    (bad : r ∈ ({5,21,25,29,37,41,45,49,53,55,57,61} : Finset ℕ))
    (A p q U V : ℤ) (ea : A = 2^(a-1)) (ha' : 1024 ≤ A)
    (hp : 8*A-2 < p) (hl : p < 16*A) (ho : p%2 = 1) (hq : p+2 ≤ q)
    (pp : p.toNat.Prime) (pq : q.toNat.Prime) (hr : 5 ≤ (r:ℤ)) (hr' : (r:ℤ) ≤ 61)
    (hu : (p-1)*U+1 = p^2*p^(2*e+1)) (hv : (q-1)*V+1 = q^2*q^(2*f+1))
    (he : (4*A-1)*U*V = 4*A*(p-1)*(q-1)*p^(2*e+1)*q^(2*f+1)+r) : False := by
  have hP : p ≤ p^(2*e+1) := by simpa using pow_le_pow_right₀ (show 1 ≤ p by omega) (show 1 ≤ 2*e+1 by omega)
  have hQ : q ≤ q^(2*f+1) := by simpa using pow_le_pow_right₀ (show 1 ≤ q by omega) (show 1 ≤ 2*f+1 by omega)
  obtain ⟨lb,ub,fixq⟩ := four_range A p q _ _ U V r ha' hp ho hq hP hQ hr hr' hu hv he
  obtain ⟨le,lf⟩ := four_exponents (4*A-1) p q U V (4*A) r e f (by omega) (by omega)
    (by omega) hq ub hr hr' hu hv he
  have eu : (p^2*p^(2*e+1)-1)/(p-1) = U := by
    rw [← hu,add_sub_cancel_right,Int.mul_ediv_cancel_left _ (by omega)]
  have ev : (q^2*q^(2*f+1)-1)/(q-1) = V := by
    rw [← hv,add_sub_cancel_right,Int.mul_ediv_cancel_left _ (by omega)]
  have use := h a e f r ha le lf bad
  dsimp only at use
  rw [← ea] at use
  have claim := use p pp lb hl
  rw [eu,fixq,ev] at claim
  exact claim pq hq ub (by linarith only [he])

lemma use_nine (h : H2) (a e f r : ℕ) (ha : 10 < a)
    (bad : r ∈ ({5,21,25,29,37,41,45,49,53,55,57,61} : Finset ℕ))
    (A q U V : ℤ) (ea : A = 2^(a-1)) (ha' : 1024 ≤ A)
    (hq : 5 ≤ q) (hl : q < 8*A) (pq : q.toNat.Prime)
    (hr : 5 ≤ (r:ℤ)) (hr' : (r:ℤ) ≤ 61)
    (hu : 2*U+1 = 9*(3:ℤ)^(2*e+1)) (hv : (q-1)*V+1 = q^2*q^(2*f+1))
    (he : (4*A-1)*U*V = 9*A*2*(q-1)*(3:ℤ)^(2*e+1)*q^(2*f+1)+r) : False := by
  let P := (3:ℤ)^(2*e+1)
  have hP : 3 ≤ P := by simpa [P] using pow_le_pow_right₀ (show (1:ℤ) ≤ 3 by decide) (show 1 ≤ 2*e+1 by omega)
  have hQ : q ≤ q^(2*f+1) := by simpa using pow_le_pow_right₀ (show 1 ≤ q by omega) (show 1 ≤ 2*f+1 by omega)
  obtain ⟨bound,small⟩ := nine_sharp A q P _ U V r ha' hq hl hP hQ hu hv hr hr' he
  have fixQ := small_odd_power q f hq small
  have eu : (9*P-1)/2 = U := by unfold P; omega
  have ev : V = q^2+q+1 := by
    rw [fixQ] at hv
    apply mul_left_cancel₀ (show q-1 ≠ 0 by omega)
    linarith only [hv]
  have hb : 1000 ≤ (4*A-1)*U := by
    have : 1 ≤ U := by unfold P at hP; omega
    nlinarith
  have fixq := (recover_last ((4*A-1)*U) (18*A*P) V _ q r hb hq hQ hr hr' hv
    (by unfold P; linarith only [he])).2.2
  have expo := nine_exp a e q ha hq (by rw [← ea]; exact hl) bound
  rw [fixQ,ev] at he
  by_cases smallA : a ≤ 128
  · have trial := nine_trial a e ha expo smallA
    dsimp only at trial
    change (4*A-1)*U*(q^2+q+1) = 9*A*2*(q-1)*P*q+r at he
    rw [← ea,eu,fixq] at trial
    rcases trial with t|t <;> linarith only [t,he,hr,hr']
  have claim := h a e r (by omega) expo bad
  dsimp only at claim
  rw [← ea,eu,fixq] at claim
  exact claim pq hq hl bound (by linarith only [he])


set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → OMA.R_oeis_a072808_R1_H2_R1.H3 := by
  intro four nine a t ha ht ho hc m k cases bad
  let r := sigma 1 m % m.totient
  change r ∈ ({5,21,25,29,37,41,45,49,53,55,57,61} : Finset ℕ) at bad
  change (k = 4 ∧ 8*2^(a-1)-2 < t.minFac ∧ t.minFac < 16*2^(a-1)) ∨
      (k = 9 ∧ t.minFac = 3 ∧ t.primeFactors.sup id < 8*2^(a-1)) at cases
  obtain ⟨p,q,e,f,U,V,pp,pq,hp,hq,mp,mq,hu,hv,hs,hφ⟩ := sigma_shape a t ha ht ho hc
  have hr : 5 ≤ (r:ℤ) ∧ (r:ℤ) ≤ 61 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at bad
    omega
  have eq : (4*2^(a-1)-1)*U*V = k*(2^(a-1)*(p-1)*(q-1)*p^(2*e+1)*q^(2*f+1))+r := by
    rw [← hs, ← hφ]
    rw [mul_comm k, add_comm]
    exact (Nat.mod_add_div (sigma 1 m) m.totient).symm
  have hx : 1024 ≤ (2:ℕ)^(a-1) := by
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 10 ≤ a-1 by omega)
  have hx' : 1024 ≤ (2:ℤ)^(a-1) := by exact_mod_cast hx
  have one : 1 ≤ 4*(2:ℕ)^(a-1) := by omega
  have hp1 : 1 ≤ p := by omega
  have hq1 : 1 ≤ q := by omega
  zify [one,hp1,hq1] at eq hu hv
  have hq' : (p:ℤ)+2 ≤ q := by omega
  have primeq : (q:ℤ).toNat.Prime := by simpa using pq
  rcases cases with ⟨hk,pl,pu⟩ | ⟨hk,p3,ql⟩
  · rw [hk] at eq
    have podd := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
    have pl' : 8*(2:ℤ)^(a-1)-2 < p := by
      have : 8*(2:ℕ)^(a-1) < p+2 := by omega
      have : 8*(2:ℤ)^(a-1) < (p:ℤ)+2 := by exact_mod_cast this
      omega
    rw [mp] at pu
    refine use_four four a e f r ha bad _ p q U V rfl hx' pl' (by exact_mod_cast pu)
      (by omega) hq' (by simpa using pp) primeq hr.1 hr.2 hu hv ?_
    push_cast at eq
    linarith only [eq]
  · have p3' : p = 3 := by omega
    rw [p3'] at eq hu hq'
    rw [hk] at eq
    rw [mq] at ql
    norm_num at eq hu hq'
    refine use_nine nine a e f r ha bad _ q U V rfl hx' (by omega) (by exact_mod_cast ql)
      primeq hr.1 hr.2 ?_ hv ?_
    · linarith only [hu]
    · linarith only [eq]

end OMA.R_oeis_a072808_R1_H2_R1_H3_R1

