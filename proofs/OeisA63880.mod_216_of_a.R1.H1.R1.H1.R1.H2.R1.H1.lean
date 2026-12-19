import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H1_R1_H1_R1_H2_R1

-- Step OeisA63880.mod_216_of_a.R1.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction OeisA63880.mod_216_of_a.R1.H1.R1.H1.R1.H2.R1
-- Credit: @para1lel

/-!
# Excluding the odd cubic case with at most four other repeated primes

The unrestricted exponents admit a finite verification. Cancel all the
single factors and visit the remaining primes in increasing order. At a
prefix, let [a/b,c/d] contain its ratio divided by 2. The next local ratio
is strictly larger than (p+1)/p, so b/(b-a) gives a lower bound for p.
If n factors remain, the upper bound (p/(p-1))^n terminates the sweep.
We test exact powers until one interval covers every larger exponent.
Both counters in the checker fail closed when exhausted.

The argument does not require any specified exponent at 3.
-/

namespace UnitarySearch

open OeisA63880
open scoped ArithmeticFunction.sigma

-- The unitary divisor decomposition, rational ratio bounds, and exact
-- integer numerator and denominator formulas below are adapted from
-- @galkatz373 in #114592, following @desenyon and @PanPapag.
private theorem splitUnitary {m q : ℕ} (hm : 0 < m) (hq : IsPrimePow q)
    (hc : q.Coprime m) :
    unitaryDivisors (m * q) = unitaryDivisors m ∪ (unitaryDivisors m).image (· * q) := by
  have hq0 := hq.pos
  ext d
  simp only [unitaryDivisors, Finset.mem_filter, Nat.mem_divisors, Finset.mem_union,
    Finset.mem_image]
  constructor
  · rintro ⟨⟨hd, -⟩, hcd⟩
    obtain ⟨t, ht⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_mul_pos_right (ht ▸ Nat.mul_pos hm hq0)
    rw [ht, Nat.mul_div_cancel_left _ hd0] at hcd
    have hqt : q ∣ d * t := ht ▸ dvd_mul_left q m
    rcases (hcd.isPrimePow_dvd_mul hq).1 hqt with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · have he : m = b * t := Nat.eq_of_mul_eq_mul_right hq0 (by linear_combination ht)
      subst m
      have hb : 0 < b := Nat.pos_of_mul_pos_left hd0
      exact Or.inr ⟨b, ⟨⟨dvd_mul_right _ _, hm.ne'⟩, by
        simpa [Nat.mul_div_cancel_left _ hb] using (Nat.coprime_mul_iff_left.1 hcd).2⟩, mul_comm ..⟩
    · have he : m = d * b := Nat.eq_of_mul_eq_mul_right hq0 (by linear_combination ht)
      subst m
      exact Or.inl ⟨⟨dvd_mul_right _ _, hm.ne'⟩, by
        simpa [Nat.mul_div_cancel_left _ hd0] using (Nat.coprime_mul_iff_right.1 hcd).2⟩
  · rintro (⟨⟨⟨t, rfl⟩, -⟩, hcd⟩ | ⟨b, ⟨⟨⟨t, rfl⟩, -⟩, hcd⟩, rfl⟩)
    · have hd := Nat.pos_of_mul_pos_right hm
      rw [Nat.mul_div_cancel_left _ hd] at hcd
      refine ⟨⟨dvd_mul_of_dvd_left (dvd_mul_right d t) q, (Nat.mul_pos hm hq0).ne'⟩, ?_⟩
      rw [mul_assoc, Nat.mul_div_cancel_left _ hd]
      exact hcd.mul_right (Nat.coprime_mul_iff_right.1 hc).1.symm
    · have hb := Nat.pos_of_mul_pos_right hm
      rw [Nat.mul_div_cancel_left _ hb] at hcd
      refine ⟨⟨mul_dvd_mul (dvd_mul_right b t) dvd_rfl, (Nat.mul_pos hm hq0).ne'⟩, ?_⟩
      rw [mul_right_comm b t q, Nat.mul_div_cancel_left _ (Nat.mul_pos hb hq0)]
      exact hcd.mul_left (Nat.coprime_mul_iff_right.1 hc).2

private theorem unitarySum {m q : ℕ} (hm : 0 < m) (hq : IsPrimePow q)
    (hc : q.Coprime m) : usigma (m * q) = usigma m * (q + 1) := by
  have dis : Disjoint (unitaryDivisors m) ((unitaryDivisors m).image (· * q)) := by
    rw [Finset.disjoint_left]
    intro d hd hd'
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hd'
    have dvd : b * q ∣ m := (Nat.mem_divisors.1 (Finset.mem_filter.1 hd).1).1
    exact hq.ne_one (hc.eq_one_of_dvd ((dvd_mul_left q b).trans dvd))
  unfold usigma
  rw [splitUnitary hm hq hc, Finset.sum_union dis,
    Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hq.pos h),
    ← Finset.sum_mul, mul_add, mul_one, add_comm]

private theorem sigma_usigma_prod (m : ℕ) (hm : 0 < m) :
    σ 1 m = ∏ p ∈ m.primeFactors, σ 1 (p ^ m.factorization p) ∧
    usigma m = ∏ p ∈ m.primeFactors, (p ^ m.factorization p + 1) := by
  induction m using Nat.recOnPrimePow with
  | zero => omega
  | one => exact ⟨by simp, by simp [usigma, unitaryDivisors]; decide⟩
  | prime_pow_mul a p n hp hpa hn ih =>
    have ha0 : 0 < a := Nat.pos_of_mul_pos_left hm
    have hcop : (p ^ n).Coprime a := (hp.coprime_iff_not_dvd.2 hpa).pow_left n
    have hp_not_mem : p ∉ a.primeFactors := fun h => hpa (Nat.dvd_of_mem_primeFactors h)
    have hpf : (p ^ n * a).primeFactors = insert p a.primeFactors := by
      rw [Nat.primeFactors_mul (pow_ne_zero n hp.ne_zero) ha0.ne',
        Nat.primeFactors_pow p hn.ne', hp.primeFactors]
      simp
    have hfac_p : (p ^ n * a).factorization p = n := by
      rw [Nat.factorization_mul (pow_ne_zero n hp.ne_zero) ha0.ne', Finsupp.add_apply,
        Nat.factorization_pow_self hp, Nat.factorization_eq_zero_of_not_dvd hpa, add_zero]
    have hfac_ne : ∀ r ∈ a.primeFactors, (p ^ n * a).factorization r = a.factorization r := by
      intro r hr
      have hrp : r ≠ p := fun h => hp_not_mem (h ▸ hr)
      rw [Nat.factorization_mul (pow_ne_zero n hp.ne_zero) ha0.ne', Finsupp.add_apply,
        hp.factorization_pow, Finsupp.single_eq_of_ne hrp, zero_add]
    obtain ⟨ihσ, ihu⟩ := ih ha0
    constructor
    · rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, ihσ,
        hpf, Finset.prod_insert hp_not_mem, hfac_p]
      congr 1
      exact Finset.prod_congr rfl fun r hr => by rw [hfac_ne r hr]
    · rw [mul_comm (p ^ n) a,
        unitarySum ha0 ((isPrimePow_nat_iff _).2 ⟨p, n, hp, hn, rfl⟩) hcop, ihu,
        mul_comm (p ^ n) a |>.symm, hpf, Finset.prod_insert hp_not_mem, hfac_p, mul_comm]
      congr 1
      exact Finset.prod_congr rfl fun r hr => by rw [hfac_ne r hr]

private def feq (p e : ℕ) : ℚ := ((σ 1 (p ^ e) : ℕ) : ℚ) / ((p ^ e + 1 : ℕ) : ℚ)

private def finfq (p : ℕ) : ℚ := (p : ℚ) / ((p - 1 : ℕ) : ℚ)

private theorem sigma_prime_pow_formula {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ((p - 1 : ℕ) : ℚ) * (σ 1 (p ^ e) : ℚ) = (p : ℚ) ^ (e + 1) - 1 := by
  have hp1 : 1 ≤ p := hp.one_le
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  push_cast [Nat.cast_sub hp1]
  have h := geom_sum_mul (p : ℚ) (e + 1)
  linarith

private theorem feq_eq_formula {p : ℕ} (hp : p.Prime) (e : ℕ) :
    feq p e = ((p : ℚ) ^ (e + 1) - 1) / (((p - 1 : ℕ) : ℚ) * ((p ^ e + 1 : ℕ) : ℚ)) := by
  have hp1 : (0 : ℚ) < ((p - 1 : ℕ) : ℚ) := by
    have := hp.two_le; exact_mod_cast (by omega : 0 < p - 1)
  have hden : (0 : ℚ) < ((p ^ e + 1 : ℕ) : ℚ) := by positivity
  rw [feq, div_eq_div_iff hden.ne' (mul_pos hp1 hden).ne']
  have hf := sigma_prime_pow_formula hp e
  linear_combination ((p ^ e + 1 : ℕ) : ℚ) * hf

private theorem feq_pos {p : ℕ} (hp : p.Prime) (e : ℕ) : 0 < feq p e := by
  rw [feq]
  apply div_pos
  · exact_mod_cast ArithmeticFunction.sigma_pos 1 (p ^ e) (pow_ne_zero e hp.ne_zero)
  · positivity

private theorem finfq_pos {p : ℕ} (hp : 2 ≤ p) : 0 < finfq p := by
  rw [finfq]
  apply div_pos
  · positivity
  · exact_mod_cast (by omega : 0 < p - 1)

private theorem feq_ge_one {p : ℕ} (hp : p.Prime) {e : ℕ} (he : 1 ≤ e) : 1 ≤ feq p e := by
  rw [feq_eq_formula hp e]
  have hp2 : 2 ≤ p := hp.two_le
  have hp1 : (0 : ℚ) < ((p - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < p - 1)
  have hden : (0 : ℚ) < ((p ^ e + 1 : ℕ) : ℚ) := by positivity
  rw [le_div_iff₀ (mul_pos hp1 hden)]
  have hcast : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hcast2 : ((p ^ e + 1 : ℕ) : ℚ) = (p : ℚ) ^ e + 1 := by push_cast; rfl
  rw [hcast, hcast2, pow_succ]
  have hpe : (p : ℚ) ≤ (p : ℚ) ^ e := by
    exact_mod_cast Nat.le_self_pow (by omega : e ≠ 0) p
  nlinarith

private theorem feq_lt_finfq {p : ℕ} (hp : p.Prime) (e : ℕ) : feq p e < finfq p := by
  rw [feq_eq_formula hp e, finfq]
  have hp2 : 2 ≤ p := hp.two_le
  have hp1 : (0 : ℚ) < ((p - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < p - 1)
  have hden : (0 : ℚ) < ((p ^ e + 1 : ℕ) : ℚ) := by positivity
  rw [div_lt_div_iff₀ (mul_pos hp1 hden) hp1]
  have hcast2 : ((p ^ e + 1 : ℕ) : ℚ) = (p : ℚ) ^ e + 1 := by push_cast; rfl
  rw [hcast2]
  have hlt : (p : ℚ) ^ (e + 1) - 1 < (p : ℚ) * ((p : ℚ) ^ e + 1) := by
    rw [pow_succ]; nlinarith
  nlinarith

private theorem feq_mono {p : ℕ} (hp : p.Prime) {e₁ e₂ : ℕ} (h : e₁ ≤ e₂) :
    feq p e₁ ≤ feq p e₂ := by
  rw [feq_eq_formula hp e₁, feq_eq_formula hp e₂]
  have hp2 : 2 ≤ p := hp.two_le
  have hp1 : (0 : ℚ) < ((p - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < p - 1)
  have hd1 : (0 : ℚ) < ((p ^ e₁ + 1 : ℕ) : ℚ) := by positivity
  have hd2 : (0 : ℚ) < ((p ^ e₂ + 1 : ℕ) : ℚ) := by positivity
  rw [div_le_div_iff₀ (mul_pos hp1 hd1) (mul_pos hp1 hd2)]
  have hpow : (p : ℚ) ^ e₁ ≤ (p : ℚ) ^ e₂ := by
    exact_mod_cast Nat.pow_le_pow_right hp.pos h
  have hc1 : ((p ^ e₁ + 1 : ℕ) : ℚ) = (p : ℚ) ^ e₁ + 1 := by push_cast; rfl
  have hc2 : ((p ^ e₂ + 1 : ℕ) : ℚ) = (p : ℚ) ^ e₂ + 1 := by push_cast; rfl
  rw [hc1, hc2]
  have hdiff : ((p : ℚ) ^ (e₂ + 1) - 1) * ((p : ℚ) ^ e₁ + 1) -
      ((p : ℚ) ^ (e₁ + 1) - 1) * ((p : ℚ) ^ e₂ + 1) =
      ((p : ℚ) + 1) * ((p : ℚ) ^ e₂ - (p : ℚ) ^ e₁) := by
    rw [pow_succ, pow_succ]; ring
  have hnn : 0 ≤ ((p : ℚ) ^ (e₂ + 1) - 1) * ((p : ℚ) ^ e₁ + 1) -
      ((p : ℚ) ^ (e₁ + 1) - 1) * ((p : ℚ) ^ e₂ + 1) := by
    rw [hdiff]; positivity
  nlinarith

private theorem finfq_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) : finfq b ≤ finfq a := by
  rw [finfq, finfq]
  have ha1 : (0 : ℚ) < ((a - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < a - 1)
  have hb1 : (0 : ℚ) < ((b - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < b - 1)
  rw [div_le_div_iff₀ hb1 ha1]
  have hca : ((a - 1 : ℕ) : ℚ) = (a : ℚ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hcb : ((b - 1 : ℕ) : ℚ) = (b : ℚ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hca, hcb]
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  linarith

private def loNum (p e : ℕ) : ℕ := p ^ (e + 1) - 1
private def loDen (p e : ℕ) : ℕ := (p - 1) * (p ^ e + 1)
private def hiNum (p e : ℕ) (exact : Bool) : ℕ := if exact then loNum p e else p
private def hiDen (p e : ℕ) (exact : Bool) : ℕ := if exact then loDen p e else p - 1

private theorem lo_cast {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ((loNum p e : ℕ) : ℚ) / ((loDen p e : ℕ) : ℚ) = feq p e := by
  rw [feq_eq_formula hp e, loNum, loDen]
  have h1 : 1 ≤ p ^ (e + 1) := Nat.one_le_pow _ _ hp.pos
  push_cast [Nat.cast_sub h1]; rfl

private theorem hi_ge_feq {p : ℕ} (hp : p.Prime) {e e0 : ℕ} {x : Bool}
    (h : if x then e = e0 else e0 ≤ e) :
    feq p e ≤ ((hiNum p e0 x : ℕ) : ℚ) / ((hiDen p e0 x : ℕ) : ℚ) := by
  cases x with
  | true =>
    simp only [ite_true] at h
    subst h
    simp only [hiNum, hiDen, ite_true, lo_cast hp]
    exact le_rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false, hiNum, hiDen]
    exact le_of_lt (feq_lt_finfq hp e)

private theorem lo_le_feq {p : ℕ} (hp : p.Prime) {e e0 : ℕ} (h : e0 ≤ e) :
    ((loNum p e0 : ℕ) : ℚ) / ((loDen p e0 : ℕ) : ℚ) ≤ feq p e := by
  rw [lo_cast hp]
  exact feq_mono hp h
private abbrev Cursor := ℕ → Bool → ℕ → ℕ → ℕ → ℕ → Bool

-- The interval for the running product divided by 2 is [a/b,c/d].
-- Exact e advances both endpoints by the same factor. The last step
-- for this p keeps the lower endpoint and uses the limit at infinity.
private def advance (next : Cursor) (p e : ℕ) (t exact : Bool) (a b c d : ℕ) : Bool :=
  next (p+2) t (a * loNum p e) (b * loDen p e)
    (c * hiNum p e exact) (d * hiDen p e exact)

private def powers (next : Cursor) (p : ℕ) (t : Bool) (a b c d : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k+1, e =>
    if 1000000000000 ≤ p ^ e then advance next p e t false a b c d
    else advance next p e t true a b c d && powers next p t a b c d k (e+4)

private def checkPrime (next : Cursor) (t : Bool) (a b c d p : ℕ) : Bool :=
  if (3 < p ∧ p % 3 = 0) ∨ (5 < p ∧ p % 5 = 0) then true
  else (!t || advance next p 3 false true a b c d) && powers next p t a b c d 8 5

private def sweep (next : Cursor) (n : ℕ) (t : Bool) (a b c d : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k+1, p =>
    if c * p ^ n < d * (p-1) ^ n then true
    else checkPrime next t a b c d p && sweep next n t a b c d k (p+2)

private def firstOdd (m : ℕ) : ℕ := m + (m+1)%2

private def walk : ℕ → Cursor
  | 0 => fun _ _ a b c d => decide (b < a ∨ c < d)
  | n+1 => fun m t a b c d =>
    if b ≤ a then true else
    sweep (walk n) (n+1) t a b c d 320 (firstOdd (max m (b / (b-a))))

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem traversed :
    (List.range 6).all (fun n => walk n 3 true 1 2 1 2) = true := by
  decide +kernel

-- A product of n local factors, in increasing order of the primes.
-- The flag t permits one further exponent 3. Every other exponent
-- is in the progression 5,9,13,... .
private inductive Pack : ℕ → ℕ → Bool → ℚ → Prop where
  | nil {m t} : Pack 0 m t 1
  | cons {n m p e : ℕ} {t : Bool} {r : ℚ} (hm : m ≤ p) (ho : Odd p)
      (hp : p.Prime) (he : e = 3 ∧ t = true ∨ 5 ≤ e ∧ e % 4 = 1)
      (rest : Pack n (p+2) (if e = 3 then false else t) r) :
      Pack (n+1) m t (feq p e * r)

private theorem Pack.ge_one {n m t r} (h : Pack n m t r) : 1 ≤ r := by
  induction h with
  | nil => exact le_rfl
  | cons _ _ hp he _ ih =>
    exact one_le_mul_of_one_le_of_one_le (feq_ge_one hp (by omega)) ih

private theorem Pack.upper {n m t r} (h : Pack n m t r) (hm : 2 ≤ m) :
    r ≤ finfq m ^ n := by
  induction h with
  | nil => simp
  | @cons n m p e t r hmp ho hp he rest ih =>
    rw [pow_succ']
    have hf := (feq_lt_finfq hp e).le.trans (finfq_anti hm hmp)
    have hu := (ih (by omega)).trans (pow_le_pow_left₀ (finfq_pos (by omega : 2 ≤ p+2)).le
      (finfq_anti hm (by omega)) n)
    exact mul_le_mul hf hu (by linarith [rest.ge_one]) (finfq_pos hm).le

private theorem lower {p e : ℕ} {r : ℚ} (hp : p.Prime) (he : 3 ≤ e) (hr : 1 ≤ r) :
    ((p : ℚ) + 1) / p < feq p e * r := by
  refine lt_of_lt_of_le ?_ ((feq_mono hp he).trans (le_mul_of_one_le_right (feq_pos hp e).le hr))
  rw [feq_eq_formula hp]
  have h : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  push_cast [Nat.cast_sub hp.one_le]
  rw [div_lt_div_iff₀ (by linarith) (by positivity)]
  have hx : 0 < ((p:ℚ)-1)^2 * (p+1) := by positivity
  linarith only [hx]

private theorem jump {p a b : ℕ} {x : ℚ} (hp : p.Prime) (ha : 0 < a)
    (hx : ((p:ℚ)+1) / p < x) (hab : a*x ≤ b) :
    a < b ∧ b / (b - a) ≤ p := by
  have hq : (a:ℚ) * ((p:ℚ)+1) < (b:ℚ) * p := by
    rw [← div_lt_iff₀ (by exact_mod_cast hp.pos : (0:ℚ) < p), mul_div_assoc]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hx (by positivity)) hab
  have hn : a * (p+1) < b * p := by exact_mod_cast hq
  have hl : a < b := by
    by_contra! h
    exact hn.not_ge (Nat.mul_le_mul h (by omega))
  refine ⟨hl, Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega : 0 < b-a)).mpr ?_)⟩
  rw [Nat.mul_sub, Nat.succ_mul, Nat.succ_mul, Nat.lt_sub_iff_add_lt]
  nlinarith

private theorem limit {p n c d : ℕ} {x : ℚ} (hp : 2 ≤ p) (hx : x ≤ finfq p ^ n)
    (hcd : (d:ℚ) ≤ c*x) : d * (p-1)^n ≤ c * p^n := by
  have hc := hcd.trans (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg c))
  rw [finfq, div_pow, ← mul_div_assoc] at hc
  have hpos : (0:ℚ) < ((p-1 : ℕ):ℚ) := by exact_mod_cast (by omega : 0 < p-1)
  exact_mod_cast (le_div_iff₀ (pow_pos hpos n)).mp hc

private def Sound (n : ℕ) (next : Cursor) : Prop :=
  ∀ {m t} {a b c d : ℕ} {x}, 2 ≤ m → Pack n m t x → 0 < a → (a:ℚ)*x ≤ b → (d:ℚ) ≤ c*x →
    next m t a b c d = true → False

private theorem advance_sound {next n p e s t} {a b c d : ℕ} {r exact}
    (hs : Sound n next) (hp : Nat.Prime p) (he : s ≤ e) (hx : exact = true → e = s)
    (hr : Pack n (p+2) t r) (ha : 0 < a)
    (hl : (a:ℚ)*(feq p e*r) ≤ (b:ℕ)) (hu : ((d:ℕ):ℚ) ≤ ((c:ℕ):ℚ)*(feq p e*r))
    (h : advance next p s t exact a b c d = true) : False := by
  have h2 := hp.two_le
  have hl0 : 0 < loDen p s := Nat.mul_pos (by omega : 0 < p-1) (by positivity)
  have hu0 : 0 < hiDen p s exact := by unfold hiDen; split <;> omega
  have hr0 : 0 ≤ r := le_trans zero_le_one hr.ge_one
  have hLo := (div_le_iff₀ (by exact_mod_cast hl0 : (0:ℚ) < loDen p s)).mp (lo_le_feq hp he)
  have hHi := (le_div_iff₀ (by exact_mod_cast hu0 : (0:ℚ) < hiDen p s exact)).mp
    (hi_ge_feq hp (e := e) (by split; exact hx ‹_›; exact he))
  refine hs (by omega : 2 ≤ p+2) hr ?_ ?_ ?_ h
  · refine Nat.mul_pos ha ?_
    unfold loNum
    exact Nat.sub_pos_of_lt (one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero s))
  · push_cast
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLo (Nat.cast_nonneg a)) hr0
      _ = (a*(feq p e*r)) * loDen p s := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)
  · push_cast
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)
      _ = c * (feq p e * (hiDen p s exact:ℚ)) * r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHi (Nat.cast_nonneg c)) hr0

private theorem powers_sound {next n p e t} {a b c d : ℕ} {r k s}
    (hs : Sound n next) (hp : Nat.Prime p) (he : s ≤ e) (hc : s%4 = e%4)
    (hr : Pack n (p+2) t r) (ha : 0 < a)
    (hl : (a:ℚ)*(feq p e*r) ≤ (b:ℕ)) (hu : ((d:ℕ):ℚ) ≤ ((c:ℕ):ℚ)*(feq p e*r))
    (h : powers next p t a b c d k s = true) : False := by
  induction k generalizing s with
  | zero => simp [powers] at h
  | succ k ih =>
    rw [powers] at h
    split at h
    · exact advance_sound hs hp he (by simp) hr ha hl hu h
    · obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp h
      by_cases hse : e = s
      · exact advance_sound hs hp he (fun _ => hse) hr ha hl hu x
      · exact ih (by omega) (by omega) y

private theorem sweep_sound {next n m t} {a b c d : ℕ} {k x}
    (hs : Sound n next) (hm : 2 ≤ m) (ho : Odd m)
    (hx : Pack (n+1) m t x) (ha : 0 < a) (hl : (a:ℚ)*x ≤ (b:ℕ))
    (hu : ((d:ℕ):ℚ) ≤ ((c:ℕ):ℚ)*x)
    (h : sweep next (n+1) t a b c d k m = true) : False := by
  induction k generalizing m with
  | zero => simp [sweep] at h
  | succ k ih =>
    rw [sweep, if_neg (not_lt.mpr (limit hm (hx.upper hm) hu))] at h
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    cases hx with
    | @cons n m p e t r hmp hop hp he rest =>
      by_cases eq : m = p
      · subst m
        have guard : ¬ ((3 < p ∧ p % 3 = 0) ∨ (5 < p ∧ p % 5 = 0)) := by
          rintro (⟨h3,hz⟩|⟨h5,hz⟩)
          · rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hz) with h1|h1 <;> omega
          · rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hz) with h1|h1 <;> omega
        rw [checkPrime, if_neg guard, Bool.and_eq_true] at h₁
        rcases he with ⟨rfl,rfl⟩ | ⟨he,hc⟩
        · simp only [if_true] at rest
          exact advance_sound hs hp le_rfl (fun _ => rfl) rest ha hl hu h₁.1
        · rw [if_neg (by omega : e ≠ 3)] at rest
          exact powers_sound hs hp he (by omega) rest ha hl hu h₁.2
      · have hm' : m+2 ≤ p := by rw [Nat.odd_iff] at ho hop; omega
        exact ih (by omega) (by rw [Nat.odd_iff] at ho ⊢; omega) (.cons hm' hop hp he rest) h₂

private theorem walk_sound (n : ℕ) : Sound n (walk n) := by
  induction n with
  | zero =>
    intro m t a b c d x hm hx ha hl hu h
    cases hx
    simp only [mul_one, Nat.cast_le] at hl hu
    simp [walk, not_lt.mpr hl, not_lt.mpr hu] at h
  | succ n ih =>
    intro m t a b c d x hm hx ha hl hu h
    cases hx with
    | @cons n m p e t r hmp hop hp he rest =>
      have hj := jump hp ha (lower hp (by omega : 3 ≤ e) rest.ge_one) hl
      simp only [walk, if_neg (not_le.mpr hj.1)] at h
      let s := firstOdd (max m (b / (b-a)))
      have hsp : s ≤ p := by
        have := hj.2
        unfold s firstOdd
        rw [Nat.odd_iff] at hop
        omega
      have hso : Odd s := by unfold s firstOdd; rw [Nat.odd_iff]; omega
      have hs : 2 ≤ s := by
        unfold s firstOdd; omega
      exact sweep_sound ih hs hso (.cons hsp hop hp he rest) ha hl hu h

private theorem toPack (T : Finset ℕ) (e : ℕ → ℕ) (q m : ℕ) (t : Bool)
    (ok : ∀ p ∈ T, m ≤ p ∧ Odd p ∧ p.Prime ∧
      (if p = q then e p = 3 ∧ t = true else 5 ≤ e p ∧ e p % 4 = 1)) :
    Pack T.card m t (∏ p ∈ T, feq p (e p)) := by
  induction T using Finset.strongInductionOn generalizing m t
  · rename_i T ih
    rcases T.eq_empty_or_nonempty with rfl|hne
    · simp only [Finset.card_empty, Finset.prod_empty]; exact .nil
    let p := T.min' hne
    have hp : p ∈ T := T.min'_mem hne
    obtain ⟨hmp,ho,pr,h⟩ := ok p hp
    rw [← Finset.mul_prod_erase T _ hp, ← Finset.card_erase_add_one hp]
    refine .cons hmp ho pr (by split at h; exact .inl h; exact .inr h) ?_
    apply ih _ (Finset.erase_ssubset hp)
    intro x hx
    obtain ⟨hne',hxt⟩ := Finset.mem_erase.mp hx
    obtain ⟨_,hox,prx,hx'⟩ := ok x hxt
    have hpx : p+2 ≤ x := by
      have hle : p ≤ x := T.min'_le x hxt
      rw [Nat.odd_iff] at ho hox
      omega
    refine ⟨hpx,hox,prx,?_⟩
    by_cases hxq : x = q
    · have hpq : p ≠ q := by omega
      rw [if_neg hpq] at h
      rw [if_pos hxq, if_neg (by omega : e p ≠ 3)]
      rwa [if_pos hxq] at hx'
    · rw [if_neg hxq]
      rwa [if_neg hxq] at hx'

private theorem ratio_identity {m q : ℕ} (hq3 : m.factorization q = 3)
    (h1 : ∀ p : ℕ, p.Prime → p ∣ m → p ≠ q → m.factorization p % 4 = 1) (hA : A m) :
    ∏ p ∈ insert q ((m.primeFactors.erase q).filter (fun p => 5 ≤ m.factorization p)),
      feq p (m.factorization p) = 2 := by
  have hm0 : 0 < m := hA.1
  have hqm : q ∈ m.primeFactors := by
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.mpr (by omega)
  obtain ⟨hσ, hu⟩ := sigma_usigma_prod m hm0
  have hprod_eq : (∏ p ∈ m.primeFactors, feq p (m.factorization p)) = 2 := by
    simp only [feq, Finset.prod_div_distrib]
    have hden_pos : (0 : ℚ) < ∏ p ∈ m.primeFactors, ((p ^ m.factorization p + 1 : ℕ) : ℚ) :=
      Finset.prod_pos fun p _ => by positivity
    rw [div_eq_iff hden_pos.ne']
    have hσq : (∏ p ∈ m.primeFactors, ((σ 1 (p ^ m.factorization p) : ℕ) : ℚ)) = (σ 1 m : ℚ) := by
      exact_mod_cast hσ.symm
    have huq : (∏ p ∈ m.primeFactors, ((p ^ m.factorization p + 1 : ℕ) : ℚ)) = (usigma m : ℚ) := by
      exact_mod_cast hu.symm
    rw [hσq, huq]
    exact_mod_cast hA.2
  rw [← Finset.mul_prod_erase m.primeFactors _ hqm] at hprod_eq
  have hsplit := Finset.prod_filter_mul_prod_filter_not (m.primeFactors.erase q)
    (fun p => 5 ≤ m.factorization p) (fun p => feq p (m.factorization p))
  have hone : ∏ p ∈ (m.primeFactors.erase q).filter (fun p => ¬ 5 ≤ m.factorization p),
      feq p (m.factorization p) = 1 := by
    apply Finset.prod_eq_one
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_erase] at hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp.1.2
    have hpd : p ∣ m := Nat.dvd_of_mem_primeFactors hp.1.2
    have hpos : 0 < m.factorization p := hpp.factorization_pos_of_dvd hm0.ne' hpd
    have hmod : m.factorization p % 4 = 1 := h1 p hpp hpd hp.1.1
    have he1 : m.factorization p = 1 := by omega
    rw [he1, feq, ArithmeticFunction.sigma_one_apply_prime_pow hpp]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add, add_comm 1 p]
    have hd : ((p + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    exact div_self hd
  rw [hone, mul_one] at hsplit
  rw [← hsplit] at hprod_eq
  rw [Finset.prod_insert (by simp)]
  exact hprod_eq

private theorem exclude (checked : (List.range 6).all (fun n => walk n 3 true 1 2 1 2) = true)
    (m q : ℕ) (ho : Odd m) (hc : m.factorization q = 3)
    (h1 : ∀ p : ℕ, p.Prime → p ∣ m → p ≠ q → m.factorization p % 4 = 1)
    (hsize : ((m.primeFactors.erase q).filter (fun p => 5 ≤ m.factorization p)).card ≤ 4) :
    ¬ A m := by
  intro ha
  let S := (m.primeFactors.erase q).filter (fun p => 5 ≤ m.factorization p)
  have notin : q ∉ S := by simp [S]
  have hq : q ∈ m.primeFactors := by
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.mpr (by omega)
  have hk : (insert q S).card < 6 := by
    rw [Finset.card_insert_of_notMem notin]
    change S.card ≤ 4 at hsize
    omega
  have hpk := toPack (insert q S) (fun p => m.factorization p) q 3 true (by
    intro p hp
    have hpm : p ∈ m.primeFactors := by
      rcases Finset.mem_insert.mp hp with rfl|hs
      · exact hq
      · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp hs).1
    have hpp := Nat.prime_of_mem_primeFactors hpm
    have hd := Nat.dvd_of_mem_primeFactors hpm
    have hop := ho.of_dvd_nat hd
    refine ⟨?_,hop,hpp,?_⟩
    · have h2 := hpp.two_le
      rw [Nat.odd_iff] at hop
      omega
    · split
      · subst p; exact ⟨hc,rfl⟩
      · have hs : p ∈ S := (Finset.mem_insert.mp hp).resolve_left ‹p ≠ q›
        exact ⟨(Finset.mem_filter.mp hs).2,h1 p hpp hd ‹_›⟩)
  rw [show (∏ p ∈ insert q S, feq p (m.factorization p)) = 2 from ratio_identity hc h1 ha] at hpk
  exact walk_sound _ (by decide : 2 ≤ 3) hpk (by decide : 0 < 1) (by norm_num) (by norm_num)
    (List.all_eq_true.mp checked _ (List.mem_range.mpr hk))

end UnitarySearch

theorem OMA.solution : OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro m q ho hc h1 hsize _
  exact UnitarySearch.exclude UnitarySearch.traversed m q ho hc h1 hsize.le
