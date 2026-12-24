import OMAStatements.S_oeis_a355476

-- Reduction oeis-a355476.R2
-- Credit: @Valdemar1703
/-!
# The first prime powers in Sycamore's divisor-count walk

Write Z = m * 2^m with m = 16777216. For every b ≥ 1000 Z the first prime
power with exponent ≥ b is exactly 2^b. It occurs by index
2^(1104 * (b / 1000)) + 1, with integer division. In particular every prime
p > 1000 Z is first reached from 2^(p-1) and occurs before every larger prime.
We also obtain recurrence independently of the proof of R1.H1.

The only remaining tests concern a single explicit finite prefix. It is
enormous, so the reduction leaves a genuine small-exponent problem.

The main ingredients are a factorial envelope for the set of visited values,
a bound on the number of squares in that set, and a way to turn many visits
to an arbitrary value into many visits to one power of two. See the comments
at the individual lemmas for sources. The final recurrence argument uses the
prime-power propagation observation of @jh005479-sudo.
-/

namespace OMA.R_oeis_a355476_R2

open Finset
open OMA.S_oeis_a355476

-- Arithmetic estimates used on a backward chain of arrival multipliers.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/46c38f25d81d4d79681c6325f86b4e134884851c/proofs/Erdos1057.erdos_1057.variants.pomerance.R1.H1.lean#L304-L553 (via LTS Wiki)
-- Rankin estimates by @chris01-dev, building on Erdos1057.erdos_1057.variants.upper_bound.
section Rankin
open Filter Real ArithmeticFunction
open scoped Topology ArithmeticFunction.zeta

private theorem prod_one_add_rpow_le_sum {P : Finset ℕ} {s : ℝ}
    (hp : ∀ p ∈ P, p.Prime) :
    ∏ p ∈ P, (1 + (p : ℝ) ^ s) ≤ ∑ n ∈ Icc 1 (∏ p ∈ P, p), (n : ℝ) ^ s := by
  classical
  let f := fun A : Finset ℕ => ∏ p ∈ A, p
  let S := P.powerset.image f
  have hf (A : Finset ℕ) (hA : A ⊆ P) : (f A).primeFactors = A :=
    Nat.primeFactors_prod fun p hp' => hp p (hA hp')
  have hinj : Set.InjOn f (P.powerset : Set (Finset ℕ)) := by
    intro A hA B hB heq
    rw [← hf A (mem_powerset.mp hA), heq, hf B (mem_powerset.mp hB)]
  have hsub : S ⊆ Icc 1 (∏ p ∈ P, p) := by
    intro n hn
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hn
    have hA' := mem_powerset.mp hA
    refine mem_Icc.mpr ⟨?_, Nat.le_of_dvd ?_ (Finset.prod_dvd_prod_of_subset _ _ _ hA')⟩
    · exact Finset.prod_pos fun p hp' => (hp p (hA' hp')).pos
    · exact Finset.prod_pos fun p hp' => (hp p hp').pos
  rw [Finset.prod_one_add]
  calc
    _ = ∑ n ∈ S, (n : ℝ) ^ s := by
      rw [Finset.sum_image hinj]
      refine sum_congr rfl fun A hA => ?_
      rw [Real.finsetProd_rpow _ _ (fun p _ => Nat.cast_nonneg p), ← Nat.cast_prod]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity

private theorem sum_Icc_rpow_le {N : ℕ} {s : ℝ} (hN : 1 ≤ N) (hs : 1 < s) :
    ∑ n ∈ Icc 1 N, (n : ℝ) ^ (-s) ≤ 1 + 1 / (s - 1) := by
  let f : ℝ → ℝ := fun x => x ^ (-s)
  have hanti : AntitoneOn f (Set.Icc (1 : ℝ) (N : ℝ)) := by
    intro a ha b hb hab
    exact Real.rpow_le_rpow_of_nonpos (by linarith [ha.1]) hab (by linarith)
  have h := AntitoneOn.sum_le_integral_Ico hN (by simpa only [Nat.cast_one] using hanti)
  have hsum : (∑ n ∈ Icc 1 N, f n) = 1 + ∑ n ∈ Ico 1 N, f (n + 1) := by
    have hset : Icc 1 N = insert 1 ((Ico 1 N).image fun n => n + 1) := by
      ext n
      simp only [mem_Icc, mem_insert, mem_image, mem_Ico]
      constructor
      · intro hn
        by_cases he : n = 1
        · exact Or.inl he
        · exact Or.inr ⟨n - 1, by omega, by omega⟩
      · rintro (rfl | ⟨a, ha, rfl⟩) <;> omega
    rw [hset, sum_insert, sum_image (by intro a _ b _ he; simp only at he; omega)]
    · simp [f]
    · simp
  have hint : (∫ x in (1 : ℝ)..(N : ℝ), f x) ≤ 1 / (s - 1) := by
    have hi : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) (N : ℝ) := by
      rw [Set.uIcc_of_le (by exact_mod_cast hN)]
      simp
    change (∫ x in (1 : ℝ)..(N : ℝ), x ^ (-s)) ≤ _
    rw [integral_rpow (r := -s) (Or.inr ⟨by linarith, hi⟩), Real.one_rpow]
    rw [show -s + 1 = -(s - 1) by ring, div_neg, ← neg_div, neg_sub]
    exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity))
      (by linarith)
  rw [show (∑ n ∈ Icc 1 N, (n : ℝ) ^ (-s)) = ∑ n ∈ Icc 1 N, f n from rfl, hsum]
  push_cast at h
  exact add_le_add_right (h.trans hint) 1

private theorem half_le_log_one_add {x : ℝ} (hx : 0 ≤ x) (h₁ : x ≤ 1) :
    x / 2 ≤ Real.log (1 + x) := by
  have h₀ : 0 < 1 + x := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h₀)
  rw [Real.log_inv] at h
  have h' : x / (1 + x) ≤ Real.log (1 + x) := by
    have he : (1 + x)⁻¹ - 1 = -(x / (1 + x)) := by field_simp; ring
    rw [he] at h
    linarith
  exact (div_le_div_of_nonneg_left hx h₀ (by linarith)).trans h'

private theorem sum_prime_rpow_le {P : Finset ℕ} {s : ℝ}
    (hp : ∀ p ∈ P, p.Prime) (hs : 1 < s) :
    ∑ p ∈ P, (p : ℝ) ^ (-s) ≤ 2 * Real.log (1 + 1 / (s - 1)) := by
  have h1 : 1 ≤ ∏ p ∈ P, p := Finset.prod_pos fun p h => (hp p h).pos
  have hprod := (prod_one_add_rpow_le_sum (s := -s) hp).trans (sum_Icc_rpow_le h1 hs)
  have hpos (p : ℕ) : 0 < 1 + (p : ℝ) ^ (-s) := by positivity
  have hp0 : 0 < ∏ p ∈ P, (1 + (p : ℝ) ^ (-s)) := Finset.prod_pos fun p _ => hpos p
  have hlog := Real.log_le_log hp0 hprod
  rw [Real.log_prod (fun p _ => (hpos p).ne')] at hlog
  have hcomp := Finset.sum_le_sum (s := P) fun p h =>
    half_le_log_one_add (x := (p : ℝ) ^ (-s)) (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (hp p h).one_lt.le) (by linarith))
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul] at hcomp
  linarith


/-- A finite Euler product gives the prime reciprocal bound needed for the split. -/
private theorem prime_reciprocal_bound {T : ℝ} (hT : 1 < T) :
    ∑ p ∈ Nat.primesLE ⌊T⌋₊, (p : ℝ)⁻¹ ≤
      (2 * Real.exp 1) * Real.log (1 + Real.log T) := by
  let u := Real.log T
  have hu : 0 < u := Real.log_pos hT
  let σ := 1 + 1 / u
  have hσ : 1 < σ := lt_add_of_pos_right _ (one_div_pos.mpr hu)
  have hp (p : ℕ) (h : p ∈ Nat.primesLE ⌊T⌋₊) : p.Prime := (Nat.mem_primesLE.mp h).2
  have hb := sum_prime_rpow_le (s := σ) hp hσ
  have heq : 1 / (σ - 1) = u := by simp [σ]
  rw [heq] at hb
  have hcomp : ∀ p ∈ Nat.primesLE ⌊T⌋₊, (p : ℝ)⁻¹ ≤ Real.exp 1 * (p : ℝ) ^ (-σ) := by
    intro p h
    have hpp : 0 < (p : ℝ) := by exact_mod_cast (hp p h).pos
    have hle : (p : ℝ) ≤ T := (Nat.le_floor_iff (by linarith : 0 ≤ T)).mp (Nat.mem_primesLE.mp h).1
    have hlog := Real.log_le_log hpp hle
    have hdiv : Real.log p / u ≤ 1 := (div_le_iff₀ hu).2 (by simpa [u] using hlog)
    rw [← Real.rpow_neg_one, Real.rpow_def_of_pos hpp, Real.rpow_def_of_pos hpp,
      ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp [σ]
    linarith [show Real.log p * (1 / u) ≤ 1 by simpa [div_eq_mul_inv, one_mul] using hdiv]
  calc
    _ ≤ ∑ p ∈ Nat.primesLE ⌊T⌋₊, Real.exp 1 * (p : ℝ) ^ (-σ) := sum_le_sum hcomp
    _ ≤ _ := by rw [← Finset.mul_sum]; nlinarith [Real.exp_pos 1]

/-- Bound the divisor sum by geometric series over the prime powers in the factorization. -/
private theorem divisor_rpow_sum_le {m : ℕ} (hm : m ≠ 0) {s : ℝ} (hs : 1 / 2 ≤ s) :
    ∑ d ∈ m.divisors, (d : ℝ) ^ (-s) ≤
      Real.exp (4 * ∑ p ∈ m.primeFactors, (p : ℝ) ^ (-s)) := by
  let w : ArithmeticFunction ℝ := ⟨fun n => (n : ℝ) ^ (-s), by simp [Real.zero_rpow,
    show -s ≠ 0 by linarith]⟩
  have hw : w.IsMultiplicative := by
    constructor
    · simp [w]
    · intro a b _
      change ((↑(a * b) : ℝ) ^ (-s)) = _
      rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
      rfl
  let g := (↑ζ : ArithmeticFunction ℝ) * w
  have hg : g.IsMultiplicative := (ArithmeticFunction.isMultiplicative_zeta.natCast).mul hw
  have hprod := ArithmeticFunction.IsMultiplicative.multiplicative_factorization g hg hm
  rw [Nat.prod_factorization_eq_prod_primeFactors] at hprod
  change ((↑ζ : ArithmeticFunction ℝ) * w) m = _ at hprod
  rw [ArithmeticFunction.coe_zeta_mul_apply] at hprod
  change (∑ d ∈ m.divisors, (d : ℝ) ^ (-s)) = _ at hprod
  rw [hprod, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
  · change 0 ≤ ((↑ζ : ArithmeticFunction ℝ) * w) (p ^ m.factorization p)
    rw [ArithmeticFunction.coe_zeta_mul_apply]
    exact sum_nonneg (fun d _ => Real.rpow_nonneg (Nat.cast_nonneg d) _)
  · have hpp := Nat.prime_of_mem_primeFactors hp
    let v : ℝ := (p : ℝ) ^ (-s)
    have hv : 0 ≤ v := Real.rpow_nonneg (Nat.cast_nonneg p) _
    have hv34 : v ≤ 3 / 4 := by
      have hTwoP : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
      have h₁ : v ≤ (2 : ℝ) ^ (-(1 / 2) : ℝ) :=
        (Real.rpow_le_rpow_of_nonpos zero_lt_two hTwoP (by linarith)).trans
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
      refine h₁.trans ?_
      rw [Real.rpow_neg zero_le_two, ← Real.sqrt_eq_rpow]
      have hpos : 0 < Real.sqrt 2 := by positivity
      rw [← one_div, div_le_iff₀ hpos]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hv1 : v < 1 := by linarith
    have hvsum : (∑ j ∈ range (m.factorization p + 1), v ^ j) ≤ (1 - v)⁻¹ := by
      have hsumm := summable_geometric_of_lt_one hv hv1
      rw [← tsum_geometric_of_lt_one hv hv1]
      exact hsumm.sum_le_tsum _ (fun _ _ => by positivity)
    have hgeom : (1 - v)⁻¹ ≤ 1 + 4 * v := by
      rw [← one_div, div_le_iff₀ (by linarith : 0 < 1 - v)]
      nlinarith [mul_nonneg hv (show 0 ≤ 3 - 4 * v by linarith)]
    change ((↑ζ : ArithmeticFunction ℝ) * w) (p ^ m.factorization p) ≤ _
    rw [ArithmeticFunction.coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hpp]
    have he : (∑ i ∈ range (m.factorization p + 1), w (p ^ i)) =
        ∑ i ∈ range (m.factorization p + 1), v ^ i := by
      refine sum_congr rfl fun i _ => ?_
      change ((↑(p ^ i) : ℝ) ^ (-s)) = _
      rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) i,
        ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm, Real.rpow_mul_natCast (Nat.cast_nonneg p)]
    rw [he]
    exact hvsum.trans (hgeom.trans (by simpa only [add_comm] using Real.add_one_le_exp (4 * v)))

/-- Split the prime divisors at the cutoff and bound the large-prime part by their number. -/
private theorem sum_primeFactors_rpow_le {m : ℕ} {T s : ℝ}
    (hT : 1 < T) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hc : (m.primeFactors.card : ℝ) ≤ T) :
    ∑ p ∈ m.primeFactors, (p : ℝ) ^ (-s) ≤
      ((2 * Real.exp 1) * Real.log (1 + Real.log T) + 1) * Real.exp ((1 - s) * Real.log T) := by
  classical
  let P := m.primeFactors
  let E := Real.exp ((1 - s) * Real.log T)
  have hE : 0 ≤ E := Real.exp_nonneg _
  let small := P.filter (fun p : ℕ => (p : ℝ) ≤ T)
  let large := P.filter (fun p : ℕ => ¬(p : ℝ) ≤ T)
  have hT0 : 0 < T := by linarith
  have hsmall : ∑ p ∈ small, (p : ℝ) ^ (-s) ≤
      ((2 * Real.exp 1) * Real.log (1 + Real.log T)) * E := by
    have hsub : small ⊆ Nat.primesLE ⌊T⌋₊ := by
      intro p hp
      obtain ⟨hp, hpT⟩ := mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hT0.le).mpr hpT, Nat.prime_of_mem_primeFactors hp⟩
    have hterm (p : ℕ) (hp : p ∈ small) : (p : ℝ) ^ (-s) ≤ (p : ℝ)⁻¹ * E := by
      obtain ⟨hp, hpT⟩ := mem_filter.mp hp
      have hpp : (0 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
      have he : (p : ℝ) ^ (-s) = ((p : ℝ) ^ (-1 : ℝ)) * ((p : ℝ) ^ (1 - s)) := by
        rw [← Real.rpow_add hpp]
        congr 1
        ring
      rw [he, Real.rpow_neg_one]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have he' : T ^ (1 - s) = E := by
        rw [Real.rpow_def_of_pos hT0]
        simp only [E, mul_comm (Real.log T)]
      rw [← he']
      exact Real.rpow_le_rpow hpp.le hpT (by linarith)
    calc
      _ ≤ ∑ p ∈ small, (p : ℝ)⁻¹ * E := sum_le_sum hterm
      _ = (∑ p ∈ small, (p : ℝ)⁻¹) * E := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)).trans
          (prime_reciprocal_bound hT)) hE
  have hlarge : ∑ p ∈ large, (p : ℝ) ^ (-s) ≤ E := by
    have hcard : (large.card : ℝ) ≤ (P.card : ℝ) := by
      exact_mod_cast Finset.card_filter_le (s := P) ..
    have hc' : (large.card : ℝ) ≤ T := hcard.trans hc
    calc
      _ ≤ ∑ _p ∈ large, T ^ (-s) := sum_le_sum fun p hp =>
        Real.rpow_le_rpow_of_nonpos hT0 (le_of_not_ge (mem_filter.mp hp).2) (by linarith)
      _ = (large.card : ℝ) * T ^ (-s) := by simp [nsmul_eq_mul]
      _ ≤ T * T ^ (-s) := mul_le_mul_of_nonneg_right hc' (by positivity)
      _ = E := by
        calc
          T * T ^ (-s) = T ^ (1 : ℝ) * T ^ (-s) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hT0, Real.rpow_def_of_pos hT0]; dsimp [E]; congr 1; ring
  have hsplit : ∑ p ∈ small, (p : ℝ) ^ (-s) + ∑ p ∈ large, (p : ℝ) ^ (-s) =
      ∑ p ∈ P, (p : ℝ) ^ (-s) := Finset.sum_filter_add_sum_filter_not P _ _
  rw [← hsplit, add_mul, one_mul]
  exact add_le_add hsmall hlarge

end Rankin

-- Our previous Chebyshev and prime factor bounds from PR #279920.
open Nat in
private theorem cheb_power {n c : ℕ} (hn : 0 < n)
    (budget : c*n+(n+1) ≤ 2^n) :
    c ≤ (2^n:ℕ).primesLE.card := by
  rw [primesLE_card_eq_primeCounting]
  have z : ((2^n:ℕ):ℝ) = 2^n := by norm_cast
  have lg : Real.log ((2^n:ℕ):ℝ) = (n:ℝ) * Real.log 2 := by rw [z,Real.log_pow]
  have pos : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have bd : Real.log (((2^n:ℕ):ℝ)+1) ≤ ((n:ℝ)+1) * Real.log 2 := by
    have H : ((2^n:ℕ):ℝ)+1 ≤ 2^(n+1) := by
      exact_mod_cast (show 2^n+1 ≤ (2:ℕ)^(n+1) by rw [pow_succ];have := Nat.one_le_two_pow (n:=n);omega)
    simpa only [Real.log_pow,Nat.cast_add,Nat.cast_one] using Real.log_le_log (by positivity) H
  have C : (c:ℝ) ≤ (((2^n:ℕ):ℝ)*Real.log 2 - Real.log (((2^n:ℕ):ℝ)+1)) /
      Real.log ((2^n:ℕ):ℝ) := by
    rw [lg]
    apply (le_div_iff₀ (by positivity)).mpr
    have B : (c:ℝ)*n+(n+1) ≤ ((2^n:ℕ):ℝ) := by exact_mod_cast budget
    linarith only [bd,mul_le_mul_of_nonneg_right B pos.le]
  exact_mod_cast C.trans (Chebyshev.pi_ge _)

private theorem epow {m n : ℕ} (h : m ≤ n) : 2^m ≤ (2:ℕ)^n :=
  Nat.pow_le_pow_right (by decide) h

private theorem eless {m n : ℕ} (h : m < n) : 2^m < (2:ℕ)^n :=
  Nat.pow_lt_pow_right (by decide) h

private theorem mass {x : ℕ} (X : 0 < x) :
    (∑ p ∈ x.primeFactors, x.factorization p) ≤ x.log2 := by
  rw [Nat.le_log2 X.ne', ← Finset.prod_pow_eq_pow_sum]
  have F : (∏ p ∈ x.primeFactors, p ^ x.factorization p) = x :=
    Nat.prod_factorization_pow_eq_self X.ne'
  exact le_trans (Finset.prod_le_prod' fun p hp =>
    Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _) F.le

private theorem card_pf {x : ℕ} (X : 0 < x) : x.primeFactors.card ≤ x.log2 := by
  rw [Nat.le_log2 X.ne', ← prod_const]
  exact le_trans (Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    (Nat.le_of_dvd X (Nat.prod_primeFactors_dvd _))



private theorem mult_size {x : ℕ} (X : 0 < x) (m : ℕ) :
    m * x.primeFactors.card ≤ x.log2 + m * 2^m := by
  let S := x.primeFactors.filter (fun p => 2^m ≤ p)
  have incl : x.primeFactors ⊆ S ∪ range (2^m) := by
    intro p hp
    by_cases h : 2^m ≤ p
    · exact mem_union_left _ (mem_filter.mpr ⟨hp, h⟩)
    · exact mem_union_right _ (mem_range.mpr (by omega))
  have card : x.primeFactors.card ≤ S.card + 2^m :=
    (card_le_card incl).trans (by simpa using card_union_le S (range (2^m)))
  have big : m * S.card ≤ x.log2 := by
    rw [Nat.le_log2 X.ne', pow_mul, ← prod_const]
    apply (prod_le_prod' (s := S) (g := fun p => p) (fun p hp => (mem_filter.mp hp).2)).trans
    apply Nat.le_of_dvd X
    exact dvd_trans (prod_dvd_prod_of_subset S x.primeFactors (fun p => p) (filter_subset _ _)) (Nat.prod_primeFactors_dvd _)
  exact (Nat.mul_le_mul_left m card).trans (by rw [mul_add]; omega)

private theorem few_pf {z x m : ℕ} (hm : 16777216 ≤ m) (hu : m * 2^m ≤ z)
    (X : 0 < x) (h : x ≤ 2^(1200*z)) :
    8192*x.primeFactors.card ≤ z := by
  have lg : x.log2 ≤ 1200*z := by
    exact Nat.le_of_lt_succ ((Nat.log2_lt X.ne').mpr (lt_of_le_of_lt h (eless (by omega))))
  have := mult_size X m
  have := Nat.mul_le_mul_right x.primeFactors.card hm
  omega


private theorem exponent_budget (e : ℕ) : e+1 ≤ 2^(16 + e/65536) := by
  calc
    _ ≤ 65536 * (e/65536 + 1) := by omega
    _ ≤ 65536 * 2^(e/65536) :=
      Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n := e/65536))
    _ = _ := by rw [pow_add]; norm_num

private theorem tau_small {z x m : ℕ} (hm : 16777216 ≤ m) (hu : m * 2^m ≤ z)
    (X : 0 < x) (h : x ≤ 2^(1200*z)) :
    x.divisors.card ≤ 2^z := by
  rw [Nat.card_divisors X.ne']
  refine (prod_le_prod' fun p _ => exponent_budget _).trans ?_
  rw [prod_pow_eq_pow_sum, sum_add_distrib, sum_const, smul_eq_mul]
  apply epow
  have B := few_pf hm hu X h
  have A := mass X
  have lg : x.log2 ≤ 1200*z := by
    exact Nat.le_of_lt_succ ((Nat.log2_lt X.ne').mpr (lt_of_le_of_lt h (eless (by omega))))
  have E : (∑ p ∈ x.primeFactors, x.factorization p/65536) * 65536 ≤
      ∑ p ∈ x.primeFactors, x.factorization p := by
    rw [Finset.sum_mul]
    exact sum_le_sum fun _ _ => Nat.div_mul_le_self _ _
  omega

private theorem few_fact_pf {z m : ℕ} (hm : 16777216 ≤ m) (hu : m * 2^m ≤ z) :
    64 * (65536*z).factorial.primeFactors.card ≤ z := by
  let n := 65536*z
  have pn : 0 < primorial n := by
    rw [primorial_eq_prod_primesLE]
    exact prod_pos fun p hp => (Nat.mem_primesLE.mp hp).2.pos
  have sub : n.factorial.primeFactors ⊆ (primorial n).primeFactors := by
    intro p hp
    obtain ⟨P, dv, _⟩ := Nat.mem_primeFactors.mp hp
    refine Nat.mem_primeFactors.mpr ⟨P, ?_, pn.ne'⟩
    rw [primorial_eq_prod_primesLE]
    exact dvd_prod_of_mem _ (Nat.mem_primesLE.mpr ⟨P.dvd_factorial.mp dv, P⟩)
  have pl : primorial n ≤ 2^(2*n) := (primorial_le_four_pow n).trans (by rw [pow_mul (2:ℕ) 2 n]; norm_num)
  have lg : (primorial n).log2 ≤ 2*n :=
    Nat.le_of_lt_succ ((Nat.log2_lt pn.ne').mpr (lt_of_le_of_lt pl (eless (by omega))))
  have A := mult_size pn m
  have B := Nat.mul_le_mul_right (primorial n).primeFactors.card hm
  have D := card_le_card sub
  dsimp [n] at *
  omega

private theorem central_ratio (r : ℕ) :
    (∏ i ∈ Ico 1 (r+1), ((r:ℝ) + i) / i) ≤ (2:ℝ)^(r+r) := by
  rw [prod_Ico_eq_prod_range, Nat.add_sub_cancel, prod_div_distrib]
  have E : (r+1).ascFactorial r = ∏ i ∈ range r, (r+(1+i)) := by
    simp only [Nat.ascFactorial_eq_prod_range, add_assoc]
  have F : r.factorial = ∏ i ∈ range r, (1+i) := by
    simp only [Nat.factorial_eq_prod_range_add_one, add_comm]
  have G : (r+1).ascFactorial r = (r+r).choose r * r.factorial := by
    apply mul_left_cancel₀ (Nat.factorial_pos r).ne'
    rw [Nat.factorial_mul_ascFactorial, mul_comm r.factorial]
    simpa using (Nat.choose_mul_factorial_mul_factorial (n := r+r) (k := r) (by omega)).symm
  push_cast
  have E' := congrArg (Nat.cast : ℕ → ℝ) E
  have F' := congrArg (Nat.cast : ℕ → ℝ) F
  push_cast at E' F'
  rw [← E', ← F', G, Nat.cast_mul, mul_div_cancel_right₀ _ (by exact_mod_cast (Nat.factorial_pos r).ne')]
  exact_mod_cast Nat.choose_le_two_pow (r+r) r

private theorem tau_fact {z m : ℕ} (hm : 16777216 ≤ m) (hu : m * 2^m ≤ z) :
    (65536*z).factorial.divisors.card ≤ 2^z := by
  let n := 65536*z
  let s := n.factorial.primeFactors
  let r := z/8
  let f (p : ℕ) := ((r:ℝ)+p)/p
  have P (p : ℕ) (hp : p ∈ s) :
      ((n.factorial.factorization p : ℝ)+1) ≤
        (2:ℝ)^22 * (if p ∈ Ico 1 (r+1) then f p else 1) := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have pp := pr.two_le
    have lp : (0:ℝ) < p := by exact_mod_cast pr.pos
    have A : (p-1) * n.factorial.factorization p ≤ n := by
      rw [Nat.sub_one_mul_factorization_factorial pr]
      exact Nat.sub_le _ _
    have B : p * n.factorial.factorization p ≤ 2*n := by
      have := Nat.mul_le_mul_right (n.factorial.factorization p)
        (show p ≤ 2*(p-1) by omega)
      rw [mul_assoc] at this
      omega
    have E : z ≤ 8*(r+p) := by dsimp [r]; omega
    by_cases h : p ∈ Ico 1 (r+1)
    · rw [if_pos h]
      unfold f
      rw [← mul_div_assoc, le_div_iff₀ lp, mul_comm]
      dsimp [n] at B ⊢
      exact_mod_cast (show p*(n.factorial.factorization p+1) ≤ 2^22*(r+p) from by
        rw [mul_add, mul_one]
        dsimp [n]
        omega)
    · rw [if_neg h, mul_one]
      have hpr : r < p := by simp only [mem_Ico, not_and] at h; specialize h (by omega); omega
      exact_mod_cast (show n.factorial.factorization p+1 ≤ 2^22 from by
        apply Nat.le_of_mul_le_mul_left _ pr.pos
        rw [mul_add, mul_one, mul_comm p (2^22)]
        dsimp [n] at B ⊢
        omega)
  have F : (∏ p ∈ s, if p ∈ Ico 1 (r+1) then f p else 1) ≤ (2:ℝ)^(r+r) := by
    rw [← prod_filter]
    have prop (i : ℕ) (hi : i ∈ Ico 1 (r+1)) : 1 ≤ f i := by
      have li : (0:ℝ) < i := by exact_mod_cast (mem_Ico.mp hi).1
      unfold f
      rw [le_div_iff₀ li]
      linarith [(show 0 ≤ (r:ℝ) by positivity)]
    refine le_trans ?_ (central_ratio r)
    exact prod_le_prod_of_subset_of_one_le (fun _ hi => (mem_filter.mp hi).2)
      (fun i hi => zero_le_one.trans (prop i (mem_filter.mp hi).2)) (fun i hi _ => prop i hi)
  have L := few_fact_pf hm hu
  have E : 22*s.card + (r+r) ≤ z := by dsimp [s,n,r];omega
  rw [Nat.card_divisors (Nat.factorial_pos _).ne']
  have T := prod_le_prod (s:=s) (fun p _ => show (0:ℝ) ≤ n.factorial.factorization p + 1 by positivity) P
  rw [prod_mul_distrib, prod_const, ← pow_mul] at T
  have G := T.trans (mul_le_mul_of_nonneg_left F (by positivity))
  rw [← pow_add] at G
  exact_mod_cast G.trans (show (2:ℝ)^(22*s.card+(r+r)) ≤ 2^z by exact_mod_cast epow E)

private theorem emag {u : ℕ} (hu : 20 ≤ u) : 1024 * u < 2^u := by
  induction u, hu using Nat.le_induction with
  | base => decide
  | succ u hu ih => rw [pow_succ]; omega


private theorem logbound {x l : ℕ} (X : 0 < x) (h : x ≤ 2^l) : x.log2 ≤ l :=
  Nat.le_of_lt_succ ((Nat.log2_lt X.ne').mpr (lt_of_le_of_lt h (eless (by omega))))

private theorem huge_z {z m : ℕ} (hm : 16777216 ≤ m) (hu : m * 2^m ≤ z) :
    2^80 ≤ z :=
  (epow (show 80 ≤ m by omega)).trans
    ((Nat.le_mul_of_pos_left _ (show 0 < m by omega)).trans hu)

private theorem div_gap {z x j k : ℕ} (hz : 2^80 ≤ z)
    (X : 0 < x) (xl : x ≤ 2^(1200*z)) (hj : 65536*z < j)
    (h : k ≤ (x.divisors.filter (fun d => d ≤ j)).card) :
    k ≤ 16 * j.log2 * (j-k) := by
  let t := j.log2
  have jp : 0 < j := by omega
  have ltj : j < 2 * 2^t := by rw [mul_comm, ← pow_succ]; exact Nat.lt_log2_self
  have tj : 2^t ≤ j := Nat.log2_self_le jp.ne'
  have tl : 80 ≤ t := (Nat.le_log2 jp.ne').mpr (by omega)
  let P := (2^t).primesLE
  let D := x.divisors.filter (fun d => d ≤ j)
  have size : D.card + P.card ≤ j + x.primeFactors.card := by
    have incl : D ∪ P ⊆ Icc 1 j := by
      intro p hp
      rcases mem_union.mp hp with hd|hP
      · exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp hd).1, (mem_filter.mp hd).2⟩
      · obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hP
        exact mem_Icc.mpr ⟨pr.pos, le.trans tj⟩
    have intr : D ∩ P ⊆ x.primeFactors := by
      intro p hp
      obtain ⟨hd,hP⟩ := mem_inter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE hP,
        Nat.dvd_of_mem_divisors (mem_filter.mp hd).1, X.ne'⟩
    rw [← card_union_add_card_inter]
    exact Nat.add_le_add (by simpa [Nat.card_Icc] using card_le_card incl) (card_le_card intr)
  have pbd : 2^t < P.card * t + 2*t+1 := by
    by_contra! hle
    exact (Nat.not_succ_le_self P.card) (cheb_power (n:=t) (by omega)
      (by rw [Nat.succ_mul];omega))
  have small : t * x.primeFactors.card ≤ 3600*z + 3*(t/2 * 2^(t/2)) := by
    have F := mult_size X (t/2)
    have G := logbound X xl
    have A := Nat.mul_le_mul_right x.primeFactors.card (show t ≤ 3*(t/2) by omega)
    rw [mul_assoc] at A
    omega
  have short : 1024 * (t/2 * 2^(t/2)) ≤ 2^t := by
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ (emag (show 20 ≤ t/2 by omega)).le).trans
      (by rw [← pow_add];exact epow (by omega))
  change k ≤ D.card at h
  have gm := emag (show 20 ≤ t by omega)
  have A := Nat.mul_le_mul_left t (show P.card ≤ (j-k) + x.primeFactors.card by omega)
  rw [mul_add,mul_comm t P.card] at A
  have kj : k ≤ j := by
    have subs : D ⊆ Icc 1 j := fun d hd =>
      mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp hd).1, (mem_filter.mp hd).2⟩
    exact h.trans (by simpa [Nat.card_Icc] using card_le_card subs)
  change k ≤ 16*t*(j-k)
  rw [mul_assoc]
  omega

private theorem bernoulli_step {k j e : ℕ} (kp : 0 < k) (h : k ≤ e*(j-k)) :
    2 * k^e ≤ j^e := by
  have kj : k ≤ j := by
    by_contra! hkj
    rw [Nat.sub_eq_zero_of_le hkj.le, mul_zero] at h
    omega
  have kp' : (0:ℝ) < k := by exact_mod_cast kp
  have h' : (k:ℝ) ≤ e*((j:ℝ)-k) := by
    have H : (k:ℝ) ≤ e * (((j-k:ℕ):ℝ)) := by exact_mod_cast h
    rwa [Nat.cast_sub kj] at H
  have g : (0:ℝ) ≤ ((j:ℝ)-k)/k := div_nonneg (sub_nonneg.mpr (by exact_mod_cast kj)) kp'.le
  have B : (2:ℝ) ≤ (1+((j:ℝ)-k)/k)^e := by
    refine le_trans ?_ (one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ ((j:ℝ)-k)/k) e)
    rw [← mul_div_assoc]
    have gg := (le_div_iff₀ kp').mpr (show (1:ℝ)*k ≤ e*((j:ℝ)-k) by simpa using h')
    linarith
  rw [show (1:ℝ)+((j:ℝ)-k)/k = j/k by field_simp;ring, div_pow, le_div_iff₀ (by positivity)] at B
  exact_mod_cast B

private theorem speed {v : ℕ} (h : 30 ≤ v) : 8192*v ≤ 2^v := by
  induction v, h using Nat.le_induction with
  | base => decide
  | succ v h ih => rw [pow_succ]; omega

private theorem scale_time {z : ℕ} (hz : 2^300 ≤ z) :
    ∃ v : ℕ, 30 ≤ v ∧ 1200*z ≤ 2^(8*v) ∧ 16*(2^(2*v))^3 ≤ z := by
  let L := (1200*z).log2
  let v := L/8+1
  have P : 0 < 1200*z := by omega
  have ll : 300 ≤ L := (Nat.le_log2 P.ne').mpr (by omega)
  refine ⟨v, by dsimp [v];omega, (Nat.lt_log2_self (n:=1200*z)).le.trans (epow ?_), ?_⟩
  · dsimp [v,L]; omega
  · have A : 2^11 * (16 * ((2:ℕ)^(2*v))^3) ≤ 1200*z := by
      change 2^11 * (2^4 * ((2:ℕ)^(2*v))^3) ≤ 1200*z
      rw [← pow_mul, ← pow_add, ← pow_add]
      exact (epow (show 11+(4+2*v*3) ≤ L by dsimp [v];omega)).trans (Nat.log2_self_le P.ne')
    omega


private theorem rankin_uniform {x v : ℕ}
    (hc : x.primeFactors.card ≤ 2^(8*v)) (hv : 30 ≤ v) :
    16 * (4 * ∑ p ∈ x.primeFactors, (p:ℝ) ^ (-(7:ℝ)/8)) ≤
      ((2:ℝ)^(2*v)) * Real.log 2 := by
  let T : ℝ := 2^(8*v)
  have T1 : 1 < T := by
    exact one_lt_pow₀ (by norm_num) (by omega)
  have N : (x.primeFactors.card:ℝ) ≤ T := by unfold T; exact_mod_cast hc
  have B := sum_primeFactors_rpow_le (s:=(7:ℝ)/8) T1 (by norm_num) (by norm_num) N
  have lg : Real.log T = 8*(v:ℝ)*Real.log 2 := by
    unfold T
    rw [Real.log_pow]
    push_cast; rfl
  have Ex : Real.exp ((1 - (7:ℝ)/8) * Real.log T) = 2^v := by
    rw [lg, show (1 - 7/8:ℝ)*(8*v*Real.log 2) = v * Real.log 2 by ring,
      Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [Ex] at B
  have logpos : 0 < Real.log T := Real.log_pos T1
  have rel : Real.log (1+Real.log T) ≤ 8*(v:ℝ) := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1+Real.log T by linarith)
    nlinarith [Real.log_two_lt_d9, (show (0:ℝ) ≤ v by positivity)]
  have g : (2 * Real.exp 1)*Real.log (1+Real.log T) + 1 ≤ 49*(v:ℝ) := by
    have A := mul_le_mul_of_nonneg_left rel (show 0 ≤ 2 * Real.exp 1 by positivity)
    have V : (30:ℝ) ≤ v := by exact_mod_cast hv
    nlinarith [Real.exp_one_lt_d9]
  have sp : 8192*(v:ℝ) ≤ 2^v := by exact_mod_cast speed hv
  rw [mul_comm 2 v, pow_mul, sq, mul_assoc]
  have p := mul_le_mul_of_nonneg_right (show (1:ℝ)/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
    (show (0:ℝ) ≤ 2^v by positivity)
  have u : 16 * (4 * ((2 * Real.exp 1) * Real.log (1+Real.log T)+1)) ≤ 2^v * Real.log 2 := by
    nlinarith
  have B' : (∑ p ∈ x.primeFactors, (p:ℝ)^(-(7:ℝ)/8)) ≤
        (2 * Real.exp 1 * Real.log (1+Real.log T)+1) * 2^v := by
    simpa only [neg_div] using B
  nlinarith only [B',mul_le_mul_of_nonneg_right u (show (0:ℝ) ≤ 2^v by positivity)]

private theorem fast_gap {k x j v : ℕ} (X : 0 < x)
    (hc : x.primeFactors.card ≤ 2^(8*v)) (hv : 30 ≤ v) (hj : 2^(2^(2*v)) ≤ j)
    (kp : 0 < k) (h : k ≤ (x.divisors.filter (fun d => d ≤ j)).card) :
    k^16 ≤ j^15 := by
  let D := x.divisors.filter (fun d => d ≤ j)
  let s : ℝ := 7/8
  let B : ℝ := 4 * ∑ p ∈ x.primeFactors, (p:ℝ) ^ (-s)
  have jp : 0 < j := lt_of_lt_of_le (by positivity) hj
  have K : (0:ℝ) < k := by exact_mod_cast kp
  have J : (0:ℝ) < j := by exact_mod_cast jp
  have D1 : (k:ℝ) * (j:ℝ)^(-s) ≤ Real.exp B := by
    calc
      _ ≤ (D.card:ℝ)*(j:ℝ)^(-s) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
      _ = ∑ _d ∈ D, (j:ℝ)^(-s) := by simp [nsmul_eq_mul]
      _ ≤ ∑ d ∈ D, (d:ℝ)^(-s) := by
        apply sum_le_sum
        intro d hd
        obtain ⟨hd,hj'⟩ := mem_filter.mp hd
        exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast Nat.pos_of_mem_divisors hd)
          (by exact_mod_cast hj') (by unfold s;norm_num)
      _ ≤ ∑ d ∈ x.divisors, (d:ℝ)^(-s) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ ≤ _ := divisor_rpow_sum_le X.ne' (by unfold s;norm_num)
  have hB : 16*B ≤ Real.log j := by
    have Q := Real.log_le_log (show (0:ℝ) < 2^(2^(2*v):ℕ) by positivity)
      (show (2:ℝ)^(2^(2*v):ℕ) ≤ j by exact_mod_cast hj)
    rw [Real.log_pow] at Q
    push_cast at Q
    unfold B s
    rw [← neg_div]
    exact (rankin_uniform hc hv).trans Q
  have L := Real.log_le_log (by positivity) D1
  rw [Real.log_mul K.ne' (by positivity), Real.log_rpow J, Real.log_exp] at L
  have E : (k:ℝ)^16 ≤ (j:ℝ)^15 := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow, Real.log_pow]
    unfold s at L
    norm_num
    linarith
  exact_mod_cast E


/-- The factor w(k) reserves room for every subsequent step with a large multiplier.
The lower part of the range uses missing primes, the upper part the Rankin estimate. -/
theorem multiplier_budget {z : ℕ} (hz : 2^300 ≤ z) :
    ∃ w : ℕ → ℕ, (∀ k, 0 < k → k ≤ w k) ∧ (∀ k, k ≤ 2^(2*z) → w k ≤ 2^(33*z)) ∧
      ∀ (x j k : ℕ), 0 < x → x ≤ 2^(1200*z) → 65536*z < j → 0 < k →
        k ≤ (x.divisors.filter (fun d => d ≤ j)).card → w k * j ≤ w j := by
  obtain ⟨v,hv,lv,tv⟩ := scale_time hz
  let T := 2^(2*v)
  let w (k : ℕ) := k^16 * (min k (2^T))^(16*T*T)
  refine ⟨w, ?_, ?_, ?_⟩
  · intro k kp
    exact (Nat.le_self_pow (by decide : 16 ≠ 0) k).trans
      (Nat.le_mul_of_pos_right _ (pow_pos (lt_min kp (Nat.two_pow_pos T)) _))
  · intro k hk
    have H := Nat.mul_le_mul (Nat.pow_le_pow_left hk 16)
      (Nat.pow_le_pow_left (min_le_right k (2^T)) (16*T*T))
    rw [← pow_mul, ← pow_mul, ← pow_add] at H
    exact H.trans (epow (by
      have E : T*(16*T*T) = 16*(2^(2*v))^3 := by unfold T;ring
      omega))
  · intro x j k X xl hj kp h
    have hc := (card_pf X).trans ((logbound X xl).trans lv)
    unfold w
    by_cases J : 2^T ≤ j
    · have E : k^16*j ≤ j^16 := by
        exact (Nat.mul_le_mul_right j (fast_gap X hc hv J kp h)).trans (by rw [← pow_succ])
      rw [mul_right_comm _ _ j]
      exact Nat.mul_le_mul E (Nat.pow_le_pow_left
        (le_trans (min_le_right _ _) (min_eq_right J).ge) _)
    · have jb : j.log2 ≤ T := logbound (by omega) (by omega)
      have D := div_gap ((epow (show 80 ≤ 300 by omega)).trans hz) X xl hj h
      have G := D.trans (Nat.mul_le_mul_right (j-k) (Nat.mul_le_mul_left 16 jb))
      have K : k ≤ j := by
        by_contra! hkj
        rw [Nat.sub_eq_zero_of_le hkj.le,mul_zero] at G
        omega
      have A := Nat.pow_le_pow_left (bernoulli_step kp G) T
      rw [mul_pow,← pow_mul,← pow_mul,mul_comm (2^T)] at A
      rw [min_eq_left (show k ≤ 2^T by omega),min_eq_left (show j ≤ 2^T by omega),mul_assoc]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left K 16)
        ((Nat.mul_le_mul_left _ (show j ≤ 2^T by omega)).trans A)


private theorem step_dvd {j k : ℕ} (h : k < j) : k.factorial * j ∣ j.factorial := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  rw [Nat.factorial_succ,mul_comm k.factorial]
  exact mul_dvd_mul_left _ (Nat.factorial_dvd_factorial (by omega))

/-- A structural estimate for any finite walk with distinct incoming multipliers,
assuming just a bound on the sources of the large terms. -/
theorem factorial_envelope {z : ℕ} (hz : 2^300 ≤ z) (c : ℕ → ℕ)
    (arrive : ∀ x : ℕ, 0 < c x → 2^(1050*z) < x →
        ∃ j t : ℕ, 0 < t ∧ t*j = x ∧ c x < j ∧ j ≤ c t ∧
          (t ≤ 2^(1050*z) → j ≤ 2^(2*z)) ∧
          c x ≤ (x.divisors.filter (fun d => d ≤ j)).card) :
    ∀ x, 0 < c x → ∃ u d : ℕ, u ≤ 2^(1100*z) ∧ d ∣ (65536*z).factorial ∧ x = u*d := by
  obtain ⟨w,W,B,L⟩ := multiplier_budget hz
  let K := 65536*z
  have aux (x : ℕ) (H : 2^(1050*z) < x) (k : ℕ) (kp : 0 < k) (kc : k ≤ c x) :
      (K < k → x*w k ≤ 2^(1100*z)) ∧ (k ≤ K →
      ∃ u d : ℕ, u ≤ 2^(1100*z) ∧ k.factorial*d ∣ K.factorial ∧ x = u*d) := by
    induction x using Nat.strong_induction_on generalizing k with
    | h x ih =>
      obtain ⟨j,t,tp,E,cj,jt,Q,D⟩ := arrive x (by omega) H
      have kj : k < j := kc.trans_lt cj
      have jp : 0 < j := by omega
      have tx : t < x := by rw [← E];exact lt_mul_of_one_lt_right tp (by omega)
      by_cases mk : K < j
      · have parent : t*w j ≤ 2^(1100*z) := by
          by_cases C : t ≤ 2^(1050*z)
          · exact (Nat.mul_le_mul C (B j (Q C))).trans
              (by rw [← pow_add];exact epow (by omega))
          exact (ih t tx (by omega) j jp jt).1 mk
        have xl : x ≤ 2^(1100*z) := by rw [← E]; exact (Nat.mul_le_mul_left _ (W j jp)).trans parent
        constructor
        · intro _
          have G := L x j k (by omega) (xl.trans (epow (by omega))) mk kp (kc.trans D)
          rw [← E,mul_assoc,mul_comm j (w k)]
          exact (Nat.mul_le_mul_left t G).trans parent
        · intro kle
          exact ⟨x,1,xl,by rw [mul_one]; exact Nat.factorial_dvd_factorial kle, (mul_one x).symm⟩
      · have jk : j ≤ K := by omega
        obtain ⟨u,d,ul,dv,eq⟩ : ∃ u d : ℕ, u ≤ 2^(1100*z) ∧
            j.factorial*d ∣ K.factorial ∧ t = u*d := by
          by_cases C : t ≤ 2^(1050*z)
          · exact ⟨t,1,C.trans (epow (by omega)),
              by rw [mul_one]; exact Nat.factorial_dvd_factorial jk, (mul_one t).symm⟩
          exact (ih t tx (by omega) j jp jt).2 jk
        refine ⟨fun h => by omega, fun _ => ⟨u,j*d,ul,?_,?_⟩⟩
        · rw [← mul_assoc]
          exact dvd_trans (mul_dvd_mul_right (step_dvd kj) d) dv
        · rw [← E,eq,mul_assoc,mul_comm d j]
  intro x cx
  by_cases C : x ≤ 2^(1050*z)
  · exact ⟨x,1,C.trans (epow (by omega)),one_dvd _,(mul_one x).symm⟩
  obtain ⟨u,d,ul,dv,E⟩ := (aux x (by omega) 1 (by decide) cx).2
    (by unfold K;omega)
  exact ⟨u,d,ul,by simpa using dv,E⟩


private theorem square_start (d : ℕ) (dp : 0 < d) :
    ∃ a : ℕ, d ≤ a^2 ∧ ∀ v : ℕ, d ∣ v^2 → a ∣ v := by
  have E : ∃ a : ℕ, 0 < a ∧ d ∣ a^2 := ⟨d,dp,by rw [sq];exact dvd_mul_right _ _⟩
  let a := Nat.find E
  obtain ⟨ap,h⟩ : 0 < a ∧ d ∣ a^2 := Nat.find_spec E
  refine ⟨a,Nat.le_of_dvd (by positivity) h,?_⟩
  intro v hv
  have G := Nat.dvd_gcd h hv
  rw [Nat.pow_gcd_pow] at G
  exact Nat.gcd_eq_left_iff_dvd.mp (le_antisymm (Nat.gcd_le_left _ ap)
    (Nat.find_min' E ⟨Nat.gcd_pos_of_pos_left _ ap,G⟩))

private theorem square_fiber {d z : ℕ} (dp : 0 < d) (s : Finset ℕ)
    (S : ∀ x ∈ s, (∃ v : ℕ, x = v^2) ∧ ∃ u : ℕ, u ≤ 2^(1100*z) ∧ x = u*d) :
    s.card ≤ 2^(550*z) + 1 := by
  obtain ⟨a,da,V⟩ := square_start d dp
  let F (i : ℕ) := (a*i)^2
  have sub : s ⊆ (range (2^(550*z)+1)).image F := by
    intro x hx
    obtain ⟨⟨v,rfl⟩,u,lu,hv⟩ := S x hx
    obtain ⟨i,rfl⟩ := V v (hv.symm ▸ dvd_mul_left d u)
    refine mem_image.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_le ?_),rfl⟩
    rw [mul_pow] at hv
    have low : i^2 ≤ u := by
      apply Nat.le_of_mul_le_mul_left _ dp
      exact (Nat.mul_le_mul_right _ da).trans (hv.trans (mul_comm u d)).le
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [← pow_mul, show 550*z*2 = 1100*z by omega]
    exact low.trans lu
  exact (card_le_card sub).trans (card_image_le.trans (card_range _).le)

private theorem all_squares {z m : ℕ} (hm : 16777216 ≤ m) (hu : m * 2^m ≤ z)
    (s : Finset ℕ) (S : ∀ x ∈ s, (∃ v : ℕ, x = v^2) ∧
        ∃ u d : ℕ, u ≤ 2^(1100*z) ∧ d ∣ (65536*z).factorial ∧ x = u*d) :
    s.card ≤ 2^(552*z) := by
  classical
  let D := (65536*z).factorial.divisors
  let f (d : ℕ) := s.filter (fun x => ∃ u : ℕ, u ≤ 2^(1100*z) ∧ x = u*d)
  have incl : s ⊆ D.biUnion f := by
    intro x hx
    obtain ⟨u,d,lu,dv,eq⟩ := (S x hx).2
    exact mem_biUnion.mpr ⟨d,Nat.mem_divisors.mpr ⟨dv,(Nat.factorial_pos _).ne'⟩,
      mem_filter.mpr ⟨hx,u,lu,eq⟩⟩
  have bound : ∀ d ∈ D, (f d).card ≤ 2^(550*z)+1 := by
    intro d dh
    apply square_fiber (Nat.pos_of_mem_divisors dh)
    intro x hx
    obtain ⟨xs,E⟩ := mem_filter.mp hx
    exact ⟨(S x xs).1,E⟩
  have hz := huge_z hm hu
  refine ((card_le_card incl).trans card_biUnion_le).trans ((sum_le_sum bound).trans ?_)
  rw [sum_const, smul_eq_mul]
  have atwo : 2^(550*z)+1 ≤ (2:ℕ)^(550*z+1) := by
    rw [pow_succ]; have := Nat.one_le_two_pow (n:=550*z);omega
  exact (Nat.mul_le_mul (tau_fact hm hu) atwo).trans (by rw [← pow_add]; exact epow (by omega))


-- Ranks in the reversed list, prime arrivals and intermediate multipliers.
-- Source: https://github.com/HoganV/open-math-agents/blob/6cba3110e0253f7efac3c0e8dff7282ca0c3836f/reductions/oeis-a355476.R1.H2.R1.lean
-- Adapted from @HoganV's PR #302135. See also @Interne52105110, PR #222265.
lemma tau_lower {x : ℕ} (hx : 1 < x) : 1 < x.divisors.card := by
  have hs : ({1,x} : Finset ℕ) ⊆ x.divisors := by
    intro z hz
    rcases mem_insert.mp hz with rfl | h
    · exact Nat.one_mem_divisors.mpr (by omega)
    · rw [mem_singleton.mp h]
      exact Nat.mem_divisors_self _ (by omega)
  have hc := card_le_card hs
  rw [card_pair hx.ne] at hc
  omega

lemma tau_prime_pow {l : ℕ} (hl : l.Prime) (d : ℕ) :
    (l^d).divisors.card = d + 1 := by simp [Nat.divisors_prime_pow hl]

lemma prime_tau {x q : ℕ} (hx : 1 < x) (hq : q.Prime) (h : x.divisors.card = q) :
    ∃ r : ℕ, r.Prime ∧ x = r^(q-1) := by
  induction x using Nat.recOnPosPrimePosCoprime with
  | zero | one => omega
  | prime_pow l k hl _ =>
    rw [tau_prime_pow hl] at h
    exact ⟨l, hl, by rw [← h, Nat.add_sub_cancel]⟩
  | coprime u v hu hv huv _ _ =>
    rw [← h, huv.card_divisors_mul, Nat.prime_mul_iff] at hq
    have := tau_lower hu
    have := tau_lower hv
    rcases hq with ⟨_, he⟩ | ⟨_, he⟩ <;> omega

/-! ## Ranks and crossings of an exponent

Use zero-based indices internally: the current value of `terms n` is
`a (n+1)`. The intermediate-multiplier observation is from the A355476
desk note of 2026-12-15 by @PythonProgrammer77. The prime predecessor
characterization is also used in PR #222265.
-/

lemma rule (n : ℕ) :
    a (n+2) = if (terms n).count (a (n+1)) = 1 then (a (n+1)).divisors.card
      else (terms n).count (a (n+1)) * a (n+1) := by
  cases n <;> rfl

lemma current_count (n : ℕ) : 0 < (terms n).count (a (n+1)) := by
  apply List.count_pos_iff.mpr
  cases n with
  | zero => exact List.mem_cons_self
  | succ n => exact List.mem_cons_self

lemma large (n : ℕ) : 2 ≤ a (n+3) := by
  induction n with
  | zero => decide
  | succ n ih =>
    change 2 ≤ a ((n+2)+2)
    rw [rule]
    split
    · exact tau_lower ih
    · exact ih.trans (Nat.le_mul_of_pos_left _ (current_count _))

lemma positive (n : ℕ) : 0 < a (n+1) := by
  match n with
  | 0 | 1 => decide
  | m+2 => exact lt_of_lt_of_le (by decide : 0 < 2) (large m)

-- Rank interpolation, adapted from prefix counts to the reversed lists.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c877318352d1c449234ba7ce3b982978bbf6b44/reductions/oeis-a353960.R2.lean#L99-L112 (via LTS Wiki)
lemma rank_hit {x k n : ℕ} (hk : 0 < k) (hc : k ≤ (terms n).count x) :
    ∃ i ≤ n, a (i+1) = x ∧ (terms i).count x = k := by
  induction n with
  | zero =>
    by_cases h : 1 = x
    · subst x
      have h1 : (terms 0).count 1 = 1 := by decide
      exact ⟨0, le_rfl, rfl, by omega⟩
    · rw [terms, List.count_cons_of_ne h, List.count_nil] at hc
      omega
  | succ n ih =>
    by_cases ho : k ≤ (terms n).count x
    · obtain ⟨i, hi, hx, he⟩ := ih ho
      exact ⟨i, by omega, hx, he⟩
    have hs : terms (n+1) = a (n+2) :: terms n := rfl
    by_cases he : a (n+2) = x
    · refine ⟨n+1, le_rfl, he, ?_⟩
      rw [hs, he, List.count_cons_self] at hc ⊢
      omega
    · rw [hs, List.count_cons_of_ne he] at hc
      omega

/-- Whatever happens on a later visit, the first visit already produced
the divisor count of this label. -/
lemma first_output (n : ℕ) :
    ∃ i ≤ n, a (i+2) = (a (n+1)).divisors.card := by
  obtain ⟨i, hi, he, hc⟩ := rank_hit (by decide : 0 < 1) (current_count n)
  exact ⟨i, hi, by rw [rule, he, if_pos hc]⟩

lemma intermediate {n k : ℕ} (hk : 1 < k) (hlt : k < (terms n).count (a (n+1))) :
    ∃ i < n, a (i+2) = k * a (n+1) := by
  obtain ⟨i, hi, he, hc⟩ := rank_hit (by omega : 0 < k) hlt.le
  have hi' : i < n := hi.lt_of_ne (by rintro rfl; omega)
  refine ⟨i, hi', ?_⟩
  rw [rule, he, hc, if_neg hk.ne']

/-- To get past exponent `d` without hitting it in this base, some
earlier first departure must have produced a power with exponent `> d`.
We only need the divisor count conclusion here. -/
lemma tower {r d n e : ℕ} (hr : r.Prime) (hd : 0 < d) (he : d ≤ e)
    (hit : a (n+1) = r^e) :
    (∃ i ≤ n, a (i+1) = r^d) ∨
    ∃ i < n, r^(d+1) ∣ (a (i+1)).divisors.card := by
  induction n generalizing e with
  | zero =>
    have h1 : a 1 = 1 := rfl
    have hbig := Nat.one_lt_pow (by omega : e ≠ 0) hr.one_lt
    exact (hbig.ne (h1.symm.trans hit)).elim
  | succ n ih =>
    by_cases hde : d = e
    · exact Or.inl ⟨n+1, le_rfl, hde.symm ▸ hit⟩
    rw [rule n] at hit
    split at hit
    · have dvd : r^(d+1) ∣ (a (n+1)).divisors.card := by
        rw [hit]
        exact Nat.pow_dvd_pow _ (by omega)
      exact Or.inr ⟨n, by omega, dvd⟩
    · have hdiv : a (n+1) ∣ r^e := hit ▸ dvd_mul_left _ _
      obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow hr).mp hdiv
      by_cases hdb : d ≤ b
      · rcases ih hdb hb with ⟨i, hi, hi'⟩ | ⟨i, hi, hi'⟩
        · exact Or.inl ⟨i, by omega, hi'⟩
        · exact Or.inr ⟨i, by omega, hi'⟩
      have hmul : r^(d-b) * a (n+1) = r^d := by
        rw [hb, ← pow_add, Nat.sub_add_cancel (by omega)]
      have hlt : r^(d-b) < (terms n).count (a (n+1)) := by
        apply (Nat.mul_lt_mul_right (positive n)).mp
        rw [hmul, hit]
        exact Nat.pow_lt_pow_right hr.one_lt (by omega)
      obtain ⟨i, hi, hi'⟩ := intermediate (Nat.one_lt_pow (by omega) hr.one_lt) hlt
      exact Or.inl ⟨i+1, by omega, hi'.trans hmul⟩

private theorem count_succ (n x : ℕ) :
    (terms (n+1)).count x = (terms n).count x + if a (n+2) = x then 1 else 0 := by
  change (a (n+2) :: terms n).count x = _
  by_cases h : a (n+2) = x
  · rw [if_pos h,h,List.count_cons_self]
  · rw [if_neg h,List.count_cons_of_ne h,Nat.add_zero]

private theorem count_mono {i n : ℕ} (h : i ≤ n) (x : ℕ) :
    (terms i).count x ≤ (terms n).count x := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n h ih => rw [count_succ];omega

private theorem count_hit {i n x : ℕ} (h : i ≤ n) (e : a (i+1) = x) :
    0 < (terms n).count x := by
  exact lt_of_lt_of_le (e ▸ current_count i) (count_mono h x)

private theorem strict_counts {i n : ℕ} (h : i < n) :
    (terms i).count (a (n+1)) < (terms n).count (a (n+1)) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [count_succ, if_pos rfl]
  exact Nat.lt_succ_of_le (count_mono (by omega) _)

private theorem same_rank {i n : ℕ} (e : a (i+1) = a (n+1))
    (eq : (terms i).count (a (i+1)) = (terms n).count (a (n+1))) : i = n := by
  rcases lt_trichotomy i n with h|h|h
  · rw [e] at eq
    exact ((strict_counts h).ne eq).elim
  · exact h
  · rw [← e] at eq
    exact ((strict_counts h).ne eq.symm).elim

private theorem hit_card (n x : ℕ) :
    ((range (n+1)).filter (fun i => a (i+1) = x)).card = (terms n).count x := by
  induction n with
  | zero =>
    change ((range 1).filter (fun i => a (i+1) = x)).card = ([1] : List ℕ).count x
    by_cases h : 1 = x
    · subst x; decide
    simp [show a 1 = 1 from rfl, h]
  | succ n ih =>
    rw [count_succ, range_add_one, filter_insert, ← ih]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp)]
    · simp

private theorem arrive_card {x : ℕ} (n : ℕ) (hx : 1 < x) :
    ((range n).filter (fun i => a (i+2) = x)).card = (terms n).count x := by
  induction n with
  | zero =>
    have e : (terms 0).count x = 0 := by rw [terms,List.count_cons_of_ne hx.ne,List.count_nil]
    simp [e]
  | succ n ih =>
    rw [count_succ, range_add_one, filter_insert, ← ih]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp)]
    · simp


/-- Each divisor-count arrival is charged to a different first visit.
Each repeat arrival is charged to a different multiplier. -/
private theorem arrival_bound {x n : ℕ} (hx : 1 < x) (S : Finset ℕ)
    (step : ∀ i < n, (a (i+1)).divisors.card = x → a (i+1) ∈ S) :
    (terms n).count x ≤ S.card +
      (x.divisors.filter fun j => 1 < j ∧ j ≤ (terms n).count (x/j)).card := by
  let V := (range n).filter (fun i => a (i+2) = x)
  let r (i : ℕ) := (terms i).count (a (i+1))
  let C := V.filter (fun i => r i = 1)
  let M := V.filter (fun i => ¬r i = 1)
  have f : C.card ≤ S.card := by
    refine card_le_card_of_injOn (fun i => a (i+1)) ?_ ?_
    · intro i hi
      obtain ⟨hi,hr⟩ := mem_filter.mp hi
      obtain ⟨it,h⟩ := mem_filter.mp hi
      rw [rule,if_pos hr] at h
      exact step i (mem_range.mp it) h
    · intro i hi j hj eq
      exact same_rank eq ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have rep (i : ℕ) (hi : i ∈ M) : i < n ∧ 1 < r i ∧ r i * a (i+1) = x := by
    obtain ⟨hi,hr⟩ := mem_filter.mp hi
    obtain ⟨it,e⟩ := mem_filter.mp hi
    rw [rule,if_neg hr] at e
    exact ⟨mem_range.mp it,lt_of_le_of_ne (current_count i) (Ne.symm hr),e⟩
  have g : M.card ≤ (x.divisors.filter fun j => 1 < j ∧ j ≤ (terms n).count (x/j)).card := by
    refine card_le_card_of_injOn r ?_ ?_
    · intro i hi
      obtain ⟨it,p,e⟩ := rep i hi
      refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨_,e.symm⟩,by omega⟩,p,?_⟩
      rw [← e,Nat.mul_div_cancel_left _ (by omega)]
      exact count_mono it.le _
    · intro i hi j hj eq
      obtain ⟨_,p,e⟩ := rep i hi
      obtain ⟨_,_,e'⟩ := rep j hj
      rw [← eq] at e'
      exact same_rank (Nat.eq_of_mul_eq_mul_left (by omega : 0 < r i) (e.trans e'.symm)) eq
  have E : C.card + M.card = (terms n).count x :=
    (card_filter_add_card_filter_not (s:=V) (fun i => r i = 1)).trans (arrive_card n hx)
  exact E ▸ Nat.add_le_add f g

private theorem only_multipliers {n x D : ℕ} (hx : D < x) (d : 1 ≤ D)
    (step : ∀ i < n, (a (i+1)).divisors.card ≤ D) :
    (terms n).count x ≤
      (x.divisors.filter fun j => 1 < j ∧ j ≤ (terms n).count (x/j)).card := by
  simpa only [card_empty,zero_add] using
    (arrival_bound (show 1 < x by omega) (n:=n) ∅ (fun i h e => by have := step i h;omega))


private theorem largest_multiplier {n x D : ℕ} (hx : D < x) (d : 1 ≤ D)
    (step : ∀ i < n, (a (i+1)).divisors.card ≤ D) (pos : 0 < (terms n).count x) :
    ∃ j t : ℕ, 0 < t ∧ t*j = x ∧ (terms n).count x < j ∧ j ≤ (terms n).count t ∧
      (terms n).count x ≤ (x.divisors.filter (fun i => 1 < i ∧ i ≤ j)).card := by
  let S := x.divisors.filter (fun j => 1 < j ∧ j ≤ (terms n).count (x/j))
  have A : (terms n).count x ≤ S.card := only_multipliers hx d step
  have P := card_pos.mp (pos.trans_le A)
  let j := S.max' P
  obtain ⟨jd,jp,E⟩ := mem_filter.mp (max'_mem S P)
  have ex : x/j*j = x := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors jd)
  have B : (terms n).count x ≤ (x.divisors.filter (fun i => 1 < i ∧ i ≤ j)).card := by
    refine A.trans (card_le_card ?_)
    intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.1, le_max' S i hi⟩
  have C : S ⊆ Icc 2 j := fun i hi => mem_Icc.mpr ⟨(mem_filter.mp hi).2.1, le_max' S i hi⟩
  have sz := card_le_card C
  rw [Nat.card_Icc] at sz
  refine ⟨j,x/j,?_,ex,by omega,E,B⟩
  exact Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors jd)) (by omega)

private theorem walk_envelope {z m n : ℕ} (hm : 16777216 ≤ m) (hu : m*2^m ≤ z)
    (step : ∀ i < n, (a (i+1)).divisors.card ≤ 2^(2*z))
    (cap : ∀ t : ℕ, 0 < t → t ≤ 2^(2*z) → (terms n).count t ≤ 2^(1040*z)) :
    ∀ x, 0 < (terms n).count x →
      ∃ u d : ℕ, u ≤ 2^(1100*z) ∧ d ∣ (65536*z).factorial ∧ x = u*d := by
  have hz : 2^300 ≤ z := (epow (show 300 ≤ m by omega)).trans
    ((Nat.le_mul_of_pos_left _ (show 0 < m by omega)).trans hu)
  apply factorial_envelope hz
  intro x pos xl
  have dl := epow (show 2*z ≤ 1050*z by omega)
  obtain ⟨j,t,tp,E,cj,jt,Q⟩ := largest_multiplier (dl.trans_lt xl) Nat.one_le_two_pow step pos
  refine ⟨j,t,tp,E,cj,jt,?_,Q.trans (card_le_card ?_)⟩
  · intro tl
    have dt : 2^(2*z) < t := by
      by_contra! h
      have g := Nat.mul_le_mul h (jt.trans (cap t tp h))
      rw [E,← pow_add] at g
      exact xl.not_ge (g.trans (epow (by omega)))
    exact (jt.trans (only_multipliers dt Nat.one_le_two_pow step)).trans
      ((card_filter_le _ _).trans ((tau_small hm hu tp (tl.trans (epow (by omega)))).trans
        (epow (by omega))))
  · intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.2⟩


/-- Round each exponent e in the prime factorization to the next value
of the form 2^i−1. The extra multiplier divides the original integer. -/
theorem round_exponents {t : ℕ} (ht : 0 < t) :
    ∃ u b : ℕ, u ∣ t ∧ (u*t).divisors.card = 2^b := by
  induction t using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact ⟨1,0,by decide,by decide⟩
  | prime_pow p e P E =>
    let i := e.log2+1
    have low : e < 2^i := Nat.lt_log2_self
    have hi : 2^i ≤ 2*e := by
      unfold i;rw [pow_succ];have := Nat.log2_self_le E.ne';omega
    refine ⟨p^(2^i-1-e),i,Nat.pow_dvd_pow _ (by omega),?_⟩
    rw [← pow_add,tau_prime_pow P]
    omega
  | coprime a b A B co ih jh =>
    obtain ⟨u,i,ua,U⟩ := ih (by omega)
    obtain ⟨v,j,vb,V⟩ := jh (by omega)
    have C : (u*a).Coprime (v*b) := by
      have c := Nat.Coprime.of_dvd_left ua co
      exact (Nat.Coprime.of_dvd_right vb (c.mul_left co)).mul_right (c.mul_left co)
    refine ⟨u*v,i+j,mul_dvd_mul ua vb,?_⟩
    rw [mul_mul_mul_comm u v a b, C.card_divisors_mul,U,V,pow_add]

private theorem odd_square {x : ℕ} (X : 0 < x) (h : Odd x.divisors.card) :
    ∃ v : ℕ, x = v^2 := by
  induction x using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact ⟨1,by decide⟩
  | prime_pow p e P E =>
    rw [tau_prime_pow P] at h
    obtain ⟨k,hk⟩ := h
    exact ⟨p^k, by rw [← pow_mul,show k*2 = e by omega]⟩
  | coprime a b A B co ih jh =>
    rw [co.card_divisors_mul,← Nat.not_even_iff_odd,Nat.even_mul,not_or,
      Nat.not_even_iff_odd,Nat.not_even_iff_odd] at h
    obtain ⟨u,rfl⟩ := ih (by omega) h.1
    obtain ⟨v,rfl⟩ := jh (by omega) h.2
    exact ⟨u*v,(mul_pow u v 2).symm⟩


private theorem fired {n x k : ℕ} (hk : 1 < k) (hc : k < (terms n).count x) :
    ∃ i < n, a (i+2) = k*x := by
  obtain ⟨i,hi,e,E⟩ := rank_hit (show 0 < k by omega) hc.le
  exact ⟨i,hi.lt_of_ne (by rintro rfl;omega),by rw [rule,e,E,if_neg hk.ne']⟩

private theorem fired_early {n x k : ℕ} (hk : 1 < k) (hc : k+2 ≤ (terms n).count x) :
    ∃ i < n, a (i+1) = k*x := by
  obtain ⟨i,hi,e,E⟩ := rank_hit (show 0 < k+1 by omega)
    (show k+1 ≤ (terms n).count x by omega)
  have it : i < n := hi.lt_of_ne (by rintro rfl;omega)
  obtain ⟨j,hj,H⟩ := fired hk (show k < (terms i).count x by omega)
  exact ⟨j+1,by omega,H⟩

-- Finite version of the argument of @sunidhiashtekar used in PR #279920.
private theorem many_outputs {n t u w : ℕ} (tp : 0 < t) (up : 0 < u) (S : Finset ℕ)
    (h : ∀ q ∈ S, 1 < q*u ∧ q*u < (terms n).count t ∧ (q*u*t).divisors.card = w) :
    S.card ≤ (terms n).count w + 1 := by
  have B : ∀ q ∈ S, ∃ i ≤ n, a (i+1) = q*u*t ∧ a (i+2) = w := by
    intro q hq
    obtain ⟨big,lt,hw⟩ := h q hq
    obtain ⟨j,hj,E⟩ := fired big lt
    have H := count_hit (show j+1 ≤ n by omega) E
    obtain ⟨i,hi,ei,fi⟩ := rank_hit (by decide : 0 < 1) H
    exact ⟨i,hi,ei,by rw [rule,ei,if_pos fi,hw]⟩
  choose! f hf e g using B
  have G : S.card ≤ (terms (n+1)).count w := by
    rw [← hit_card]
    refine card_le_card_of_injOn (fun q => f q + 1) ?_ ?_
    · intro q hq
      exact mem_filter.mpr ⟨mem_range.mpr (by change f q + 1 < n + 1 + 1; have := hf q hq; omega),g q hq⟩
    · intro q hq r hr E
      have fr : f q = f r := Nat.succ.inj E
      apply Nat.eq_of_mul_eq_mul_right up
      apply Nat.eq_of_mul_eq_mul_right tp
      rw [← e q hq,← e r hr,fr]
  rw [count_succ] at G
  split at G <;> omega

/-- We need at least 2^m primes through 2^(m+v), used twice. -/
private theorem plentiful {v m : ℕ} (hv : 20 ≤ v) (hm : m ≤ 100*v) :
    2^m ≤ (2^(m+v):ℕ).primesLE.card := by
  apply cheb_power (by omega)
  rw [pow_add]
  have h : m+v+1 ≤ (2:ℕ)^m * (m+v+1) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  have inc : (m+v)+(m+v+1) ≤ 2^v := by have := emag hv; omega
  calc
    _ ≤ 2^m * ((m+v)+(m+v+1)) := by rw [mul_add _ (m+v) (m+v+1)]; omega
    _ ≤ _ := Nat.mul_le_mul_left _ inc


private theorem plentiful_fresh {t z : ℕ} (tp : 0 < t) (tz : t ≤ 2^(2*z)) (zp : 2 ≤ z) :
    2^(1001*z)+3 ≤ ((2^(1030*z):ℕ).primesLE \ t.primeFactors).card := by
  have P := plentiful (m:=1010*z) (v:=20*z) (by omega) (by omega)
  rw [show 1010*z + 20*z = 1030*z by omega] at P
  have pf := (card_pf tp).trans (logbound tp tz)
  have sm : 2*z+3 ≤ (2:ℕ)^(1001*z) := by
    have := Nat.lt_two_pow_self (n:=1001*z)
    omega
  have la := epow (show 1001*z+1 ≤ 1010*z by omega)
  rw [pow_succ] at la
  have G := card_sdiff_add_card (2^(1030*z):ℕ).primesLE t.primeFactors
  have F := card_le_card (subset_union_left (s₁ := (2^(1030*z):ℕ).primesLE) (s₂:=t.primeFactors))
  omega

/-- If t has many visits then the walk contains many copies of one power of two,
forcing a still higher power of two inside the same time interval. -/
theorem source_cap {n z t : ℕ} (zp : 2 ≤ z)
    (low : ∀ i < n, ∀ b : ℕ, 1001*z ≤ b → a (i+1) ≠ 2^b)
    (tp : 0 < t) (tz : t ≤ 2^(2*z)) : (terms n).count t ≤ 2^(1040*z) := by
  by_contra! h
  obtain ⟨u,b,dv,E⟩ := round_exponents tp
  have up := Nat.pos_of_dvd_of_pos dv tp
  have uz := (Nat.le_of_dvd tp dv).trans tz
  let S := (2^(1030*z):ℕ).primesLE \ t.primeFactors
  have H : S.card ≤ (terms n).count (2^(b+1))+1 := by
    apply many_outputs tp up
    intro q hq
    obtain ⟨qmem,qt⟩ := mem_sdiff.mp hq
    obtain ⟨ql,pr⟩ := Nat.mem_primesLE.mp qmem
    have nd : ¬ q ∣ t := fun ht => qt (Nat.mem_primeFactors.mpr ⟨pr,ht,tp.ne'⟩)
    have co := pr.coprime_iff_not_dvd.mpr nd
    have C := (Nat.Coprime.of_dvd_right dv co).mul_right co
    refine ⟨pr.one_lt.trans_le (Nat.le_mul_of_pos_right _ up),?_,?_⟩
    · exact lt_of_le_of_lt ((Nat.mul_le_mul ql uz).trans (by rw [← pow_add];exact epow (by omega))) h
    · rw [mul_assoc, C.card_divisors_mul,E,pow_succ,mul_comm]
      rw [show q.divisors.card = 2 by simpa using tau_prime_pow pr 1]
  have F : 2^(1001*z)+3 ≤ S.card := plentiful_fresh tp tz zp
  have G : 1 < (2:ℕ)^(1001*z) := Nat.one_lt_pow (by omega) (by decide)
  obtain ⟨i,hi,eq⟩ := fired_early G
    (show 2^(1001*z)+2 ≤ (terms n).count (2^(b+1)) by omega)
  rw [← pow_add] at eq
  exact low i hi _ (by omega) eq


private theorem tau_envelope {z m x : ℕ} (hm : 16777216 ≤ m) (hu : m*2^m ≤ z)
    (X : 0 < x)
    (H : ∃ u d : ℕ, u ≤ 2^(1100*z) ∧ d ∣ (65536*z).factorial ∧ x = u*d) :
    x.divisors.card ≤ 2^(2*z) := by
  obtain ⟨u,d,ul,dv,rfl⟩ := H
  have up : 0 < u := Nat.pos_of_mul_pos_right X
  have DD := card_le_card (Nat.divisors_subset_of_dvd (Nat.factorial_pos _).ne' dv)
  rw [Nat.divisors_mul]
  exact card_mul_le.trans ((Nat.mul_le_mul (tau_small hm hu up (ul.trans (epow (by omega))))
    (DD.trans (tau_fact hm hu))).trans (by rw [← pow_add]; exact epow (by omega)))

/-- The arithmetic and dynamic bounds close simultaneously by induction
on time, up to and including the first large power of two. -/
theorem prefix_envelope {n z m : ℕ} (hm : 16777216 ≤ m) (hu : m*2^m ≤ z)
    (low : ∀ i < n, ∀ b : ℕ, 1001*z ≤ b → a (i+1) ≠ 2^b) :
    ∀ x, 0 < (terms n).count x →
      ∃ u d : ℕ, u ≤ 2^(1100*z) ∧ d ∣ (65536*z).factorial ∧ x = u*d := by
  have hz := huge_z hm hu
  induction n using Nat.strong_induction_on with
  | h n ih =>
    refine walk_envelope hm hu ?_ (fun _ => source_cap (by omega) low)
    intro i hi
    exact tau_envelope hm hu (positive i)
      (ih i hi (fun j hj => low j (by omega)) _ (current_count i))

private theorem prefix_tau {n z m : ℕ} (hm : 16777216 ≤ m) (hu : m*2^m ≤ z)
    (low : ∀ i < n, ∀ b : ℕ, 1001*z ≤ b → a (i+1) ≠ 2^b) :
    ∀ i ≤ n, (a (i+1)).divisors.card ≤ 2^(2*z) := by
  exact fun _ hi => tau_envelope hm hu (positive _)
    (prefix_envelope hm hu low _ (count_hit hi rfl))


private theorem odd_cap {n z m x : ℕ} (hm : 16777216 ≤ m) (hu : m*2^m ≤ z)
    (low : ∀ i < n, ∀ b : ℕ, 1001*z ≤ b → a (i+1) ≠ 2^b)
    (hx : 1 < x) (od : Odd x) (xl : x ≤ 2^(2*z)) :
    (terms n).count x ≤ 2^(553*z) := by
  let S := ((range (n+1)).image (fun i => a (i+1))).filter
    (fun y => Odd y.divisors.card)
  have small : S.card ≤ 2^(552*z) := by
    apply all_squares hm hu
    intro y hy
    obtain ⟨hit,ho⟩ := mem_filter.mp hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hit
    exact ⟨odd_square (positive i) ho, prefix_envelope hm hu low _
      (count_hit (Nat.le_of_lt_succ (mem_range.mp hi)) rfl)⟩
  have st : ∀ i < n, (a (i+1)).divisors.card = x → a (i+1) ∈ S := by
    intro i hi e
    exact mem_filter.mpr ⟨mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩, e.symm ▸ od⟩
  have hz := huge_z hm hu
  have tl := tau_small hm hu (show 0 < x by omega) (xl.trans (epow (by omega)))
  refine (arrival_bound hx S st).trans ((Nat.add_le_add small
    ((card_filter_le _ _).trans tl)).trans ?_)
  have := epow (show z ≤ 552*z by omega)
  have B := epow (show 552*z+1 ≤ 553*z by omega)
  rw [pow_succ] at B
  omega

private theorem pk_sq (e : ℕ) {p : ℕ} (hp : 3 ≤ p) : e^2 ≤ p^e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ p]
    rcases e with _|_|e
    · simp;omega
    · norm_num;nlinarith
    · exact le_trans (show (e+1+1+1)^2 ≤ (e+1+1)^2 * 3 by nlinarith [Nat.zero_le e, Nat.zero_le (e*e)]) (Nat.mul_le_mul ih hp)

private theorem pure_arrivals {x j k p e : ℕ} (P : p.Prime) (hp : 3 ≤ p)
    (eq : x = p^e) (jP : 0 < j) (dj : j ∣ x)
    (H : k ≤ (x.divisors.filter (fun i => 1 < i ∧ i ≤ j)).card) : k^2 ≤ j := by
  rw [eq] at dj H
  obtain ⟨r,rE,rfl⟩ := (Nat.dvd_prime_pow P).mp dj
  have sub : ((p^e).divisors.filter (fun i => 1 < i ∧ i ≤ p^r)) ⊆
      (p^r).divisors.erase 1 := by
    intro i hi
    obtain ⟨hd,h1,le⟩ := mem_filter.mp hi
    obtain ⟨b,be,rfl⟩ := (Nat.dvd_prime_pow P).mp (Nat.dvd_of_mem_divisors hd)
    have br : b ≤ r := by
      by_contra! h
      exact le.not_gt (Nat.pow_lt_pow_right P.one_lt h)
    exact mem_erase.mpr ⟨h1.ne', Nat.mem_divisors.mpr ⟨Nat.pow_dvd_pow _ br,jP.ne'⟩⟩
  have R := H.trans (card_le_card sub)
  rw [card_erase_of_mem (Nat.one_mem_divisors.mpr jP.ne'), tau_prime_pow P] at R
  exact (Nat.pow_le_pow_left (by omega : k ≤ r) 2).trans (pk_sq r hp)

/-- Odd prime powers lag behind, since multiplying out of a pure power
with k visits needs k different powers among the incoming multipliers. -/
theorem odd_power_lag {n z m : ℕ} (hm : 16777216 ≤ m) (hu : m*2^m ≤ z)
    (low : ∀ i < n, ∀ b : ℕ, 1001*z ≤ b → a (i+1) ≠ 2^b)
    {p : ℕ} (P : p.Prime) (hp : 3 ≤ p) {x : ℕ} (xhit : 0 < (terms n).count x)
    (pure : ∃ e : ℕ, x = p^e) : x ≤ 2^(600*z) := by
  have zp := huge_z hm hu
  have isodd : Odd p := Nat.not_even_iff_odd.mp (by rw [P.even_iff];omega)
  have st : ∀ i < n, (a (i+1)).divisors.card ≤ 2^(2*z) :=
    fun i hi => prefix_tau hm hu low i hi.le
  have aux (y : ℕ) (hit : 0 < (terms n).count y) (py : ∃ e : ℕ, y = p^e)
      (yd : 2^(2*z) < y) : y*((terms n).count y)^2 ≤ 2^(600*z) := by
    induction y using Nat.strong_induction_on with
    | h y ih =>
      obtain ⟨j,t,tp,E,cj,jt,Q⟩ := largest_multiplier yd Nat.one_le_two_pow st hit
      obtain ⟨e,ye⟩ := py
      have td : t ∣ y := ⟨j,E.symm⟩
      rw [ye] at td
      obtain ⟨b,be,tb⟩ := (Nat.dvd_prime_pow P).mp td
      have ht : 0 < (terms n).count t := by omega
      by_cases d : t ≤ 2^(2*z)
      · have cap : (terms n).count t ≤ 2^(553*z) := by
          by_cases tt : 1 < t
          · exact odd_cap hm hu low tt (by rw [tb];exact isodd.pow) d
          have t1 : t = 1 := by omega
          rw [t1]
          have two : (terms n).count 1 ≤ 2 := by
            rw [← hit_card]
            refine le_trans (card_le_card (t:=(range 2)) ?_) (card_range _).le
            intro i hi
            have hi' := (mem_filter.mp hi).2
            rw [mem_range]
            by_contra! L
            obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le L
            have := large i
            rw [show 2+i+1=i+3 by omega] at hi'
            omega
          exact two.trans (by have := epow (show 1 ≤ 553*z by omega);omega)
        have yl : y ≤ 2^(555*z) := by
          rw [← E]
          exact (Nat.mul_le_mul d (jt.trans cap)).trans (by rw [← pow_add]; exact epow (by omega))
        have bound : (terms n).count y ≤ 2^z := by
          refine (only_multipliers yd Nat.one_le_two_pow st).trans ((card_filter_le _ _).trans ?_)
          exact tau_small hm hu (by omega) (yl.trans (epow (by omega)))
        exact (Nat.mul_le_mul yl (Nat.pow_le_pow_left bound 2)).trans
          (by rw [← pow_mul,← pow_add];exact epow (by omega))
      · have ty : t < y := by rw [← E];exact lt_mul_of_one_lt_right tp (by omega)
        have iq := ih t ty ht ⟨b,tb⟩ (by omega)
        have sqc := pure_arrivals P hp ye (show 0 < j by omega)
          (by rw [← E]; exact dvd_mul_left _ _) Q
        calc
          _ ≤ y*j := Nat.mul_le_mul_left _ sqc
          _ = t*j^2 := by rw [← E,sq,mul_assoc]
          _ ≤ _ := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left jt 2)).trans iq
  by_cases d : x ≤ 2^(2*z)
  · exact d.trans (epow (by omega))
  exact (Nat.le_mul_of_pos_right _ (pow_pos xhit 2)).trans (aux x xhit pure (by omega))

/-- Once b is at the indicated scale, hitting *any* exponent ≥ b
in a prime power forces an earlier or simultaneous hit of exactly 2^b. -/
theorem first_power {b z m : ℕ} (hm : 16777216 ≤ m) (hu : m*2^m ≤ z)
    (bl : 1000*z ≤ b) (bh : b ≤ 1001*z) {p n e : ℕ}
    (P : p.Prime) (be : b ≤ e) (hit : a (n+1) = p^e) :
    ∃ i ≤ n, a (i+1) = 2^b := by
  have zp := huge_z hm hu
  by_cases low : ∀ i < n, ∀ c : ℕ, 1001*z ≤ c → a (i+1) ≠ 2^c
  · by_cases eq : p = 2
    · subst p
      rcases tower Nat.prime_two (show 0 < b by omega) be hit with H|⟨i,hi,dv⟩
      · exact H
      have L := prefix_tau hm hu low i hi.le
      have I := positive i
      have po : 0 < (a (i+1)).divisors.card := card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr I.ne'⟩
      exact ((eless (show 2*z < b+1 by omega)).not_ge ((Nat.le_of_dvd po dv).trans L)).elim
    · have h3 := P.two_le
      have cap := odd_power_lag hm hu low P (by omega) (current_count n) ⟨e,hit⟩
      rw [hit] at cap
      exact ((eless (show 600*z < e by omega)).not_ge
        ((Nat.pow_le_pow_left h3 e).trans cap)).elim
  · push Not at low
    obtain ⟨i,hi,c,ce,E⟩ := low
    obtain ⟨j,hj,h⟩ := first_power hm hu bl bh Nat.prime_two (bh.trans ce) E
    exact ⟨j,by omega,h⟩
termination_by n


/-- Before the first large power of two, there are few distinct values.
The factorial in the envelope contributes only its number of divisors. -/
private theorem image_size {n z m : ℕ} (hm : 16777216 ≤ m) (hu : m*2^m ≤ z)
    (low : ∀ i < n, ∀ b : ℕ, 1001*z ≤ b → a (i+1) ≠ 2^b) :
    ((range (n+1)).image (fun i => a (i+1))).card ≤ 2^(1102*z) := by
  let D := (65536*z).factorial.divisors
  let R := range (2^(1100*z)+1)
  have incl : (range (n+1)).image (fun i => a (i+1)) ⊆
      (R ×ˢ D).image (fun p => p.1 * p.2) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨u,d,ul,dv,E⟩ := prefix_envelope hm hu low _
      (count_hit (Nat.le_of_lt_succ (mem_range.mp hi)) rfl)
    exact mem_image.mpr ⟨(u,d),mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ul),
      Nat.mem_divisors.mpr ⟨dv,(Nat.factorial_pos _).ne'⟩⟩,E.symm⟩
  refine ((card_le_card incl).trans card_image_le).trans ?_
  rw [card_product, show R.card = 2^(1100*z)+1 from card_range _]
  have atwo : 2^(1100*z)+1 ≤ (2:ℕ)^(1100*z+1) := by
    rw [pow_succ]; have := Nat.one_le_two_pow (n:=1100*z);omega
  have := huge_z hm hu
  exact (Nat.mul_le_mul atwo (tau_fact hm hu)).trans (by rw [← pow_add]; exact epow (by omega))

/-- Charge a first departure to (source,1) and a repeat departure to
(destination,rank). Both are pairs of a visited value with a divisor. -/
theorem late_bound {n z m : ℕ} (hm : 16777216 ≤ m) (hu : m*2^m ≤ z)
    (low : ∀ i < n, ∀ b : ℕ, 1001*z ≤ b → a (i+1) ≠ 2^b) : n ≤ 2^(1104*z) := by
  let V := (range (n+1)).image (fun i => a (i+1))
  let r (i : ℕ) := (terms i).count (a (i+1))
  let dest (i : ℕ) := if r i = 1 then a (i+1) else a (i+2)
  let pairs (x : ℕ) := ({x} : Finset ℕ) ×ˢ x.divisors
  have A : n ≤ (V.biUnion pairs).card := by
    rw [← card_range n]
    refine card_le_card_of_injOn (fun i => (dest i,r i)) ?_ ?_
    · intro i hi
      have il := mem_range.mp hi
      refine mem_biUnion.mpr ⟨dest i,?_,mem_product.mpr ⟨mem_singleton_self _,?_⟩⟩
      · unfold dest V
        split
        · exact mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩
        · exact mem_image.mpr ⟨i+1,mem_range.mpr (by omega),rfl⟩
      · change r i ∈ (dest i).divisors
        unfold dest
        split_ifs with h
        · rw [h];exact Nat.one_mem_divisors.mpr (positive i).ne'
        exact Nat.mem_divisors.mpr ⟨by rw [rule,if_neg h];exact dvd_mul_right _ _,
          (positive (i+1)).ne'⟩
    · intro i _ j _ eq
      obtain ⟨de,re⟩ := Prod.mk.inj eq
      refine same_rank ?_ re
      change dest i = dest j at de
      change r i = r j at re
      unfold dest at de
      rw [re] at de
      split_ifs at de with h
      · exact de
      rw [rule,if_neg (show (terms i).count (a (i+1)) ≠ 1 from ne_of_eq_of_ne re h),
        rule,if_neg h] at de
      change r i * a (i+1) = r j * a (j+1) at de
      rw [← re] at de
      exact Nat.eq_of_mul_eq_mul_left (current_count i) de
  have B : ∀ x ∈ V, (pairs x).card ≤ 2^(2*z) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    unfold pairs
    rw [card_product, card_singleton,one_mul]
    exact prefix_tau hm hu low _ (Nat.le_of_lt_succ (mem_range.mp hi))
  refine (A.trans card_biUnion_le).trans ((sum_le_sum B).trans ?_)
  rw [sum_const,smul_eq_mul]
  exact (Nat.mul_le_mul_right _ (image_size hm hu low)).trans
    (by rw [← pow_add]; exact epow (by omega))


theorem first_at_scale {m b p n e : ℕ} (hm : 16777216 ≤ m)
    (bl : 1000*(m*2^m) ≤ b)
    (P : p.Prime) (be : b ≤ e) (hit : a (n+1) = p^e) :
    ∃ i ≤ n, a (i+1) = 2^b := by
  have H := Nat.le_mul_of_pos_right m (Nat.two_pow_pos m)
  exact first_power (z:=b/1000) hm (by omega) (by omega) (by omega) P be hit

/-- An explicit deadline for each sufficiently large power of two. -/
theorem power_deadline {m b : ℕ} (hm : 16777216 ≤ m) (bl : 1000*(m*2^m) ≤ b) :
    ∃ i ≤ 2^(1104*(b/1000)), a (i+1) = 2^b := by
  let z := b/1000
  let N := 2^(1104*z)
  have hz : m*2^m ≤ z := by dsimp [z];omega
  have hp := Nat.le_mul_of_pos_right m (Nat.two_pow_pos m)
  have ub : b ≤ 1001*z := by dsimp [z];omega
  have E : ¬(∀ i < N+1, ∀ e : ℕ, 1001*z ≤ e → a (i+1) ≠ 2^e) :=
    fun h => (Nat.not_succ_le_self N) (late_bound hm hz h)
  push Not at E
  obtain ⟨i,hi,e,be,hit⟩ := E
  obtain ⟨j,hj,H⟩ := first_at_scale hm bl Nat.prime_two (ub.trans be) hit
  exact ⟨j,hj.trans (Nat.le_of_lt_succ hi),H⟩

/-- A second proof of recurrence, using only the deadline and the fact
that every m ≥ 2 is the divisor count of arbitrarily large prime powers. -/
theorem recurrence {m : ℕ} (hm : 16777216 ≤ m) :
    ∀ x : ℕ, 2 ≤ x → Set.Infinite {n : ℕ | 1 ≤ n ∧ a n = x} := by
  intro x hx
  apply Set.infinite_of_forall_exists_gt
  intro B
  let M := (range (B+1)).sup (fun i => a (i+1))
  obtain ⟨p,L,P⟩ := Nat.exists_infinite_primes (M+1000*(m*2^m)+2)
  let y := p^(x-1)
  have Y : p ≤ y := Nat.le_self_pow (by omega) p
  obtain ⟨i,_,I⟩ := power_deadline hm (show 1000*(m*2^m) ≤ y-1 by omega)
  obtain ⟨j,_,J⟩ := first_output i
  rw [I,tau_prime_pow Nat.prime_two,Nat.sub_add_cancel (by omega : 1 ≤ y)] at J
  have h : ∃ t, a (t+1) = y ∧ a (t+2) = x := by
    obtain ⟨u,_,hu,cu⟩ := rank_hit (show 0 < 1 by decide) (count_hit (le_refl (j+1)) J)
    refine ⟨u,hu,?_⟩
    rw [rule,hu,if_pos cu,show y = p^(x-1) from rfl,tau_prime_pow P]
    omega
  obtain ⟨u,hu,eu⟩ := h
  refine ⟨u+2,⟨by omega,eu⟩,?_⟩
  by_contra! h
  have le : a (u+1) ≤ M :=
    le_sup (f:=fun i => a (i+1)) (mem_range.mpr (by omega : u < B+1))
  omega


private theorem prime_input {q j : ℕ} (hq : q.Prime) (q2 : q ≠ 2)
    (hj : 1 ≤ j) (hval : a j = q) :
    ∃ n r : ℕ, j = n+2 ∧ r.Prime ∧ a (n+1) = r^(q-1) := by
  have hp2 := hq.two_le
  have hj4 : 4 ≤ j := by
    by_contra! h
    have h1 : a 1 = 1 := by decide
    have h2 : a 2 = 1 := by decide
    have h3 : a 3 = 2 := by decide
    interval_cases j <;> omega
  obtain ⟨n, rfl⟩ : ∃ n, j = n+4 := ⟨j-4, by omega⟩
  rw [rule (n+2)] at hval
  split at hval
  · obtain ⟨r, hr, hpow⟩ := prime_tau (large n) hq hval
    exact ⟨n+2,r,rfl,hr,hpow⟩
  · rename_i hne
    rw [← hval, Nat.prime_mul_iff] at hq
    have hgt : 1 < a (n+3) := large n
    exact (hq.elim (fun h => hgt.ne' h.2) (fun h => hne h.2)).elim

private theorem next_of_power {p i : ℕ} (hp : 0 < p) (e : a (i+1) = 2^(p-1)) :
    ∃ k ≤ i, a (k+2) = p := by
  obtain ⟨k,hk,H⟩ := first_output i
  rw [e,tau_prime_pow Nat.prime_two,Nat.sub_add_cancel hp] at H
  exact ⟨k,hk,H⟩

theorem first_odd_prime {m p j : ℕ} (hm : 16777216 ≤ m)
    (big : 1000*(m*2^m) < p)
    (hp : p.Prime) (hj : 1 ≤ j) (hit : a j = p)
    (first : ∀ i : ℕ, 1 ≤ i → i < j → a i ≠ p) :
    a (j-1) = 2^(p-1) := by
  have H := Nat.le_mul_of_pos_right m (Nat.two_pow_pos m)
  obtain ⟨n,r,rfl,hr,e⟩ := prime_input hp (by omega) hj hit
  obtain ⟨i,hi,eq⟩ := first_at_scale hm (show 1000*(m*2^m) ≤ p-1 by omega) hr le_rfl e
  obtain ⟨k,hk,E⟩ := next_of_power hp.pos eq
  have I : i = n := by
    by_contra h
    exact first (k+2) (by omega) (by omega) E
  rwa [show n+2-1 = i+1 by omega]

theorem large_before {m p q j : ℕ} (hm : 16777216 ≤ m)
    (big : 1000*(m*2^m) < p)
    (hp : p.Prime) (hq : q.Prime) (lt : p < q) (hj : 1 ≤ j) (hit : a j = q) :
    ∃ i : ℕ, 1 ≤ i ∧ i < j ∧ a i = p := by
  have p2 := hp.two_le
  obtain ⟨n,r,rfl,hr,e⟩ := prime_input hq (by omega) hj hit
  obtain ⟨i,hi,eq⟩ := first_at_scale hm (show 1000*(m*2^m) ≤ p-1 by omega) hr (by omega) e
  obtain ⟨k,hk,E⟩ := next_of_power hp.pos eq
  have kn : k ≠ n := by rintro rfl;omega
  exact ⟨k+2,by omega,by omega,E⟩

theorem bridge_prime {m : ℕ} (hm : 16777216 ≤ m) :
    ∃ q j : ℕ, q.Prime ∧ 1000*(m*2^m) < q ∧ 1 ≤ j ∧
      j ≤ 2^(2208*(m*2^m))+2 ∧ a j = q := by
  have H := Nat.le_mul_of_pos_right m (Nat.two_pow_pos m)
  obtain ⟨q,hq,l,g⟩ := Nat.exists_prime_lt_and_le_two_mul (1000*(m*2^m)) (by omega)
  obtain ⟨i,hi,ei⟩ := power_deadline hm (show 1000*(m*2^m) ≤ q-1 by omega)
  obtain ⟨k,hk,ek⟩ := next_of_power hq.pos ei
  have e := epow (show 1104*((q-1)/1000) ≤ 2208*(m*2^m) by omega)
  exact ⟨q,k+2,hq,l,by omega,by omega,ek⟩

theorem close_prefix {m : ℕ} (hm : 16777216 ≤ m)
    (ord : ∀ j ∈ Finset.Icc 1 (2^(2208*(m*2^m))+2), (a j).Prime →
      ∀ p ∈ (a j - 1).primesLE, ∃ i ∈ Finset.Ico 1 j, a i = p)
    (pre : ∀ j ∈ Finset.Icc 1 (2^(2208*(m*2^m))+2), (a j).Prime → a j ≠ 2 →
      (∀ i ∈ Finset.Ico 1 j, a i ≠ a j) → a (j-1) = 2^(a j-1)) :
    (∀ m : ℕ, 2 ≤ m → Set.Infinite {n : ℕ | 1 ≤ n ∧ a n = m}) ∧
    (∀ p q j : ℕ, p.Prime → q.Prime → p < q → 1 ≤ j → a j = q →
      ∃ i, 1 ≤ i ∧ i < j ∧ a i = p) ∧
    (∀ p n : ℕ, p.Prime → p ≠ 2 → 1 ≤ n → a n = p → (∀ i, 1 ≤ i → i < n → a i ≠ p) →
      a (n - 1) = 2 ^ (p - 1)) := by
  let T := 2^(2208*(m*2^m))+2
  have early {p : ℕ} (hp : p.Prime) (small : p ≤ 1000*(m*2^m)) :
      ∃ i, 1 ≤ i ∧ i ≤ T ∧ a i = p := by
    obtain ⟨q,j,hq,big,jp,jt,hj⟩ := bridge_prime hm
    obtain ⟨i,hi,e⟩ := ord j (mem_Icc.mpr ⟨jp,jt⟩) (hj.symm ▸ hq)
      p (Nat.mem_primesLE.mpr ⟨by omega,hp⟩)
    obtain ⟨ip,ij⟩ := mem_Ico.mp hi
    exact ⟨i,ip,ij.le.trans jt,e⟩
  refine ⟨recurrence hm,?_,?_⟩
  · intro p q j hp hq lt jp hit
    by_cases jt : j ≤ T
    · obtain ⟨i,hi,e⟩ := ord j (mem_Icc.mpr ⟨jp,jt⟩) (hit.symm ▸ hq)
        p (Nat.mem_primesLE.mpr ⟨by omega,hp⟩)
      exact ⟨i,(mem_Ico.mp hi).1,(mem_Ico.mp hi).2,e⟩
    by_cases small : p ≤ 1000*(m*2^m)
    · obtain ⟨i,ip,it,e⟩ := early hp small
      exact ⟨i,ip,by omega,e⟩
    exact large_before hm (by omega) hp hq lt jp hit
  · intro p j hp p2 jp hit first
    by_cases jt : j ≤ T
    · subst p
      exact pre j (mem_Icc.mpr ⟨jp,jt⟩) hp p2
        (fun i hi => first i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2)
    by_cases small : p ≤ 1000*(m*2^m)
    · obtain ⟨i,ip,it,e⟩ := early hp small
      exact (first i ip (by omega) e).elim
    exact first_odd_prime hm (by omega) hp jp hit first

def H1 : Prop :=
  let m : ℕ := 16777216
  let T : ℕ := 2^(2208*(m*2^m))+2
  ∀ j ∈ Finset.Icc 1 T, (a j).Prime →
    ∀ p ∈ (a j - 1).primesLE, ∃ i ∈ Finset.Ico 1 j, a i = p

def H2 : Prop :=
  let m : ℕ := 16777216
  let T : ℕ := 2^(2208*(m*2^m))+2
  ∀ j ∈ Finset.Icc 1 T, (a j).Prime → a j ≠ 2 →
    (∀ i ∈ Finset.Ico 1 j, a i ≠ a j) → a (j-1) = 2^(a j-1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a355476.main := by
  intro h1 h2
  exact close_prefix (m:=16777216) le_rfl h1 h2

end OMA.R_oeis_a355476_R2
