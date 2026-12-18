import OMAStatements.S_oeis_a178772

/-!
# The upper bound for Fibonacci integers

Source: https://oeis.org/A178772
Credit: @Cameron-Lyons

Luca, Pomerance and Wagner, "Fibonacci integers", J. Number Theory 131
(2011), https://math.dartmouth.edu/~carlp/fibint6.pdf, formulate this
sharpening of their estimate for the counting function.

Group prime factors by their rank of apparition i. Write w(i) for the
logarithm of the part of F_i in group i. The key is to encode the integer
itself by rounding down each group's log mass in units of w(i), keeping
finitely many low prime valuations separately. These are nonnegative
integers of total weighted cost at most log x. The coding is injective:
the largest differing index in two signed presentations changes its own
normalized log mass by a nonzero integer. Thus no independent counting of
denominators is needed.

For the analysis, finite prime corrections to the totient Laplace sum
act by small differences of translates in the log variable. Cauchy's
estimates for the geometric series remainder initiate an induction on
all derivative bounds. Each large prime p decreases the available radius
by just (p-1)^(-1-a), summable for every a > 0. The Euler product gives
the leading constant. Elementary lifting and Möbius inversion bound the
cost of changing from the totient to the primitive weights.
-/

open Finset Filter
namespace FibCount
noncomputable section
open Nat

/-! ## A lift at odd primes and at even Fibonacci numbers divisible by four -/

lemma fib_block (n k : ℕ) (hn : 0 < n) :
    fib (n * (k+1)) = fib (n-1) * fib (n*k) + fib n * fib (n*k+1) ∧
    fib (n * (k+1)+1) = fib n * fib (n*k) + (fib (n-1)+fib n) * fib (n*k+1) := by
  rw [mul_add, mul_one, add_comm (n*k) n]
  constructor
  · have h := fib_add (n-1) (n*k)
    rwa [show n-1+n*k+1 = n+n*k by omega, Nat.sub_add_cancel hn] at h
  · rw [fib_add, fib_add_one hn.ne']


lemma fib_expansion (n k : ℕ) (hn : 0 < n) :
    let x := fib n
    let y := fib (n-1)
    ∃ u v : ℕ,
      y^2 * fib (n*k) = (k*y*x + k.choose 2*x^2)*y^k + u*x^3 ∧
      y * fib (n*k+1) = (y + k*x)*y^k + v*x^2 := by
  dsimp
  induction k with
  | zero => exact ⟨0, 0, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨u,v,hu,hv⟩ := ih
    obtain ⟨w,hw⟩ := isDvdSequence_fib _ _ (dvd_mul_right n k)
    let x := fib n
    let y := fib (n-1)
    obtain ⟨ha,hb⟩ := fib_block n k hn
    refine ⟨y*u + y*v, y*w + (y+x)*v + k*y^k, ?_, ?_⟩
    · rw [ha, Nat.choose_succ_succ, Nat.choose_one_right]
      dsimp [x,y]
      linear_combination (fib (n-1)) * hu + (fib (n-1)*fib n) * hv
    · rw [hb, hw]
      dsimp [x,y]
      linear_combination (fib (n-1)+fib n) * hv

end
end FibCount

open Finset Filter
namespace FibCount
noncomputable section
open Nat

lemma lift_step {p n k s : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hx : p ∣ fib n) (hk : 0 < k) (hs : s ≤ 2) (hks : ¬p^s ∣ k)
    (hC : p^s ∣ k.choose 2 * fib n) :
    (fib (n*k)).factorization p < (fib n).factorization p + s := by
  have hx0 := fib_pos.mpr hn
  have hy : ¬ p ∣ fib (n-1) := by
    have h := fib_coprime_fib_succ (n-1)
    rw [Nat.sub_add_cancel hn] at h
    exact hp.coprime_iff_not_dvd.mp (h.symm.of_dvd_left hx)
  obtain ⟨q,hq⟩ := isDvdSequence_fib _ _ (dvd_mul_right n k)
  have hq0 : q ≠ 0 := right_ne_zero_of_mul (hq ▸ (fib_pos.mpr (Nat.mul_pos hn hk)).ne' :
      fib n * q ≠ 0)
  rw [hq, Nat.factorization_mul hx0.ne' hq0, Finsupp.add_apply, add_lt_add_iff_left]
  rw [← not_le, ← hp.pow_dvd_iff_le_factorization hq0]
  intro hd
  obtain ⟨u, v, hu, _⟩ := fib_expansion n k hn
  rw [hq] at hu
  let y := fib (n-1)
  have he : y^2 * q = k*(y*y^k) + (k.choose 2*fib n*y^k + u*(fib n)^2) := by
    apply Nat.eq_of_mul_eq_mul_left hx0
    dsimp [y]
    linear_combination hu
  have hh : p^s ∣ y^2*q := dvd_mul_of_dvd_right hd _
  rw [he, ← Nat.dvd_add_iff_left (dvd_add (dvd_mul_of_dvd_left hC _)
    (dvd_mul_of_dvd_right (Nat.pow_dvd_of_le_of_pow_dvd hs (pow_dvd_pow_of_dvd hx 2)) _))] at hh
  have hc := hp.coprime_iff_not_dvd.mpr hy
  exact hks ((hc.pow_left s).mul_right ((hc.pow_left s).pow_right k) |>.dvd_of_dvd_mul_right hh)

lemma lift_fib {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (hx : p ∣ fib n)
    (h2 : p = 2 → p^2 ∣ fib n) (k : ℕ) (hk : 0 < k) :
    (fib (n*k)).factorization p ≤ (fib n).factorization p + k.factorization p := by
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    by_cases hd : p ∣ k
    · obtain ⟨l, rfl⟩ := hd
      have hl : 0 < l := Nat.pos_of_ne_zero (right_ne_zero_of_mul hk.ne')
      have hC : p^2 ∣ p.choose 2 * fib n := by
        by_cases e : p = 2
        · exact dvd_mul_of_dvd_right (h2 e) _
        rw [sq]
        exact Nat.mul_dvd_mul (hp.dvd_choose_self (by decide) (lt_of_le_of_ne hp.two_le (Ne.symm e))) hx
      have hstep := lift_step hp hn hx hp.pos le_rfl
        (show ¬ p^2 ∣ p from by rw [hp.pow_dvd_iff_le_factorization hp.ne_zero,
          hp.factorization_self]; decide) hC
      have hD := isDvdSequence_fib _ _ (dvd_mul_right n p)
      have hrec := ih l (by nlinarith [hp.two_le]) (Nat.mul_pos hn hp.pos)
        (hx.trans hD) (fun e => (h2 e).trans hD) hl
      rw [← mul_assoc, Nat.factorization_mul hp.ne_zero hl.ne', Finsupp.add_apply,
        hp.factorization_self]
      omega
    · have hstep := lift_step hp hn hx hk (show 1 ≤ 2 by decide)
        (by simpa using hd) (by rw [pow_one]; exact dvd_mul_of_dvd_right hx _)
      omega

end
end FibCount

open Finset Filter
namespace FibCount
noncomputable section
open Nat

/-- First strictly positive index with p dividing the Fibonacci number (zero
if the defining set is empty). We only use the first-hit property after
exhibiting a positive index. -/
def first (p : ℕ) := sInf {n : ℕ | 0 < n ∧ p ∣ fib n}

lemma first_spec {p n : ℕ} (hn : 0 < n) (hd : p ∣ fib n) :
    0 < first p ∧ p ∣ fib (first p) ∧ first p ∣ n := by
  have hm : first p ∈ {i : ℕ | 0 < i ∧ p ∣ fib i} :=
    Nat.sInf_mem (show {i : ℕ | 0 < i ∧ p ∣ fib i}.Nonempty from ⟨n,hn,hd⟩)
  refine ⟨hm.1,hm.2,gcd_eq_left_iff_dvd.mp (le_antisymm (Nat.le_of_dvd hm.1
    (Nat.gcd_dvd_left _ _)) (Nat.sInf_le (s := {i : ℕ | 0 < i ∧ p ∣ fib i}) ?_))⟩
  exact ⟨gcd_pos_of_pos_right _ hn, by rw [fib_gcd]; exact Nat.dvd_gcd hm.2 hd⟩

lemma first_le {n p : ℕ} (hn : 0 < n) (hd : p ∣ fib n) : first p ≤ n :=
  Nat.le_of_dvd hn (first_spec hn hd).2.2

lemma first_two : first 2 = 3 := by
  have hl := first_le (show 0 < 3 by decide) (show 2 ∣ fib 3 from by decide)
  obtain ⟨hh,hd,_⟩ := first_spec (show 0 < 3 by decide) (show 2 ∣ fib 3 from by decide)
  have hn : first 2 ≠ 1 := fun h => (show ¬ 2 ∣ fib 1 from by decide) (by rwa [h] at hd)
  have ht : first 2 ≠ 2 := fun h => (show ¬ 2 ∣ fib 2 from by decide) (by rwa [h] at hd)
  omega

lemma first_bound {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (hd : p ∣ fib n) :
    (fib n).factorization p ≤ (fib (first p)).factorization p + (8*n).factorization p := by
  obtain ⟨hr, hpr, k, hk⟩ := first_spec hn hd
  have hk0 := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hk ▸ hn.ne' : first p * k ≠ 0))
  have hfac : ∀ t : ℕ, t ∣ n → 0 < t → t.factorization p ≤ n.factorization p :=
    fun t h he => (factorization_le_iff_dvd he.ne' hn.ne').mpr h p
  rw [Nat.factorization_mul (by decide) hn.ne', Finsupp.add_apply]
  by_cases e : p = 2
  · subst p
    rw [first_two] at hk ⊢
    by_cases he : 2 ∣ k
    · obtain ⟨l, rfl⟩ := he
      rw [← mul_assoc, show 3 * 2 = 6 by rfl] at hk
      have hl := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hk ▸ hn.ne' : 6*l ≠ 0))
      have h := lift_fib prime_two (show 0 < 6 by decide) (by decide) (by intro; decide) l hl
      rw [← hk, show fib 6 = 8 by decide] at h
      have h' := hfac l (hk.symm ▸ dvd_mul_left l 6) hl
      omega
    · have t := lift_step prime_two (show 0 < 3 by decide) (by decide) hk0
        (show 1 ≤ 2 by decide) (by simpa using he)
        (dvd_mul_of_dvd_right (by decide : 2^1 ∣ fib 3) _)
      rw [← hk] at t
      omega
  · have h := lift_fib hp hr hpr (fun he => False.elim (e he)) k hk0
    rw [← hk] at h
    have h' := hfac k (hk.symm ▸ dvd_mul_left k (first p)) hk0
    omega

end
end FibCount

open Finset Filter
namespace FibCount
noncomputable section
open Real

def g : ℝ := log goldenRatio

lemma g_pos : 0 < g := log_pos one_lt_goldenRatio

lemma fib_cmp (n : ℕ) : (Nat.fib n : ℝ) ≤ goldenRatio^n ∧
    goldenRatio^(n+1) ≤ (Nat.fib (n+1) : ℝ) * goldenRatio^2 := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [Nat.fib_zero, Nat.fib_one, Nat.cast_zero, Nat.cast_one, zero_add, pow_zero, pow_one,
      one_mul, goldenRatio_sq]
    constructor <;> linarith
  | one =>
    rw [Nat.fib_one, Nat.fib_two, Nat.cast_one, pow_one, one_mul]
    exact ⟨one_lt_goldenRatio.le, le_rfl⟩
  | more n h₀ h₁ =>
    constructor
    · rw [Nat.fib_add_two, Nat.cast_add]
      linarith only [h₀.1,h₁.1,goldenRatio_pow_sub_goldenRatio_pow n]
    · rw [show n+2+1 = n+1+2 by omega, Nat.fib_add_two (n:=n+1), Nat.cast_add, add_mul]
      linarith only [h₀.2,h₁.2,goldenRatio_pow_sub_goldenRatio_pow (n+1)]

end
end FibCount

open Finset Filter
namespace FibCount
noncomputable section
open Real
open _root_.Nat hiding log

/-! ## Group primes by rank of apparition -/

def fresh (n : ℕ) := (fib n).primeFactors.filter fun p => first p = n
def mass (m p : ℕ) : ℝ := (m.factorization p : ℝ) * log p
def piece (n m : ℕ) : ℝ := ∑ p ∈ fresh n, mass m p
def weight (n : ℕ) : ℝ := piece n (fib n)

lemma mass_nonneg (m p : ℕ) : 0 ≤ mass m p := by
  by_cases h : p = 0
  · simp [mass, h]
  exact mul_nonneg (by positivity) (log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h))

lemma mass_add (p : ℕ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    mass (m*n) p = mass m p + mass n p := by
  simp [mass, Nat.factorization_mul hm hn, add_mul]

lemma piece_nonneg (n m : ℕ) : 0 ≤ piece n m :=
  sum_nonneg fun p _ => mass_nonneg m p

lemma piece_mul (k : ℕ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    piece k (m*n) = piece k m + piece k n := by
  simp [piece, mass_add _ hm hn, sum_add_distrib]

lemma piece_lt {i j : ℕ} (hi : 0 < i) (hij : i < j) : piece j (fib i) = 0 := by
  apply sum_eq_zero
  intro p hp
  have hd : ¬p ∣ fib i := fun hd => hij.not_ge ((mem_filter.mp hp).2 ▸ first_le hi hd)
  simp [mass, factorization_eq_zero_of_not_dvd hd]

lemma sum_mass {m : ℕ} (hm : m ≠ 0) : ∑ p ∈ m.primeFactors, mass m p = log m := by
  conv_rhs => rw [prod_primeFactors_pow_factorization hm]
  rw [Nat.cast_prod, Real.log_prod]
  · simp [mass, Real.log_pow]
  · exact fun p hp => by
      have hh := (prime_of_mem_primeFactors hp).pos
      positivity

lemma sum_mass_le {m : ℕ} (hm : m ≠ 0) (s : Finset ℕ) : ∑ p ∈ s, mass m p ≤ log m := by
  rw [← sum_mass hm]
  have hu : ∑ p ∈ s, mass m p = ∑ p ∈ s ∩ m.primeFactors, mass m p := by
    symm
    apply sum_subset inter_subset_left
    intro p hp h
    have hn : p ∉ m.primeFactors := fun e => h (mem_inter.mpr ⟨hp,e⟩)
    have hz : m.factorization p = 0 := by
      rw [factorization_eq_zero_iff]
      simp only [mem_primeFactors] at hn
      tauto
    simp [mass, hz]
  rw [hu]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun p _ _ => mass_nonneg m p

lemma disjoint_fresh (s : Finset ℕ) : Set.PairwiseDisjoint (s : Set ℕ) fresh := by
  intro i _ j _ hij
  exact Finset.disjoint_left.mpr fun _ h h' =>
    hij ((mem_filter.mp h).2.symm.trans (mem_filter.mp h').2)

lemma sum_piece_le {m : ℕ} (hm : m ≠ 0) (s : Finset ℕ) :
    ∑ i ∈ s, piece i m ≤ log m := by
  simpa only [piece, sum_biUnion (disjoint_fresh s)] using sum_mass_le hm (s.biUnion fresh)

lemma fresh_cover {n : ℕ} (hn : 0 < n) :
    n.divisors.biUnion fresh = (fib n).primeFactors := by
  ext p
  rw [mem_biUnion]
  constructor
  · rintro ⟨i,hi,hp⟩
    exact primeFactors_mono (isDvdSequence_fib _ _ (dvd_of_mem_divisors hi))
      (fib_pos.mpr hn).ne' (mem_filter.mp hp).1
  · intro hp
    obtain ⟨h₁,h₂,h₃⟩ := first_spec hn (dvd_of_mem_primeFactors hp)
    exact ⟨first p, mem_divisors.mpr ⟨h₃,hn.ne'⟩, mem_filter.mpr
      ⟨mem_primeFactors.mpr ⟨prime_of_mem_primeFactors hp,h₂,(fib_pos.mpr h₁).ne'⟩, rfl⟩⟩


lemma fib_log_bounds {n : ℕ} (hn : 0 < n) :
    n*g - 2*g ≤ log (fib n) ∧ log (fib n) ≤ n*g := by
  have h := fib_cmp n
  have hn' : (0:ℝ) < fib n := by exact_mod_cast fib_pos.mpr hn
  have hu := log_le_log hn' h.1
  rw [Real.log_pow] at hu
  refine ⟨?_,hu⟩
  have hc := (fib_cmp (n-1)).2
  rw [Nat.sub_add_cancel hn] at hc
  have hl := log_le_log (pow_pos goldenRatio_pos n) hc
  rw [Real.log_mul hn'.ne' (pow_pos goldenRatio_pos _).ne', Real.log_pow, Real.log_pow, Nat.cast_ofNat] at hl
  unfold g
  linarith

lemma weight_sum_bounds {n : ℕ} (hn : 0 < n) :
    log (fib n) - log (8*n : ℕ) ≤ ∑ d ∈ n.divisors, weight d ∧
    ∑ d ∈ n.divisors, weight d ≤ log (fib n) := by
  have hsum : ∑ d ∈ n.divisors, weight d =
      ∑ p ∈ (fib n).primeFactors, mass (fib (first p)) p := by
    conv_rhs => rw [← fresh_cover hn, sum_biUnion (disjoint_fresh n.divisors)]
    unfold weight piece
    exact sum_congr rfl fun i _ => sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
  rw [hsum, ← sum_mass (fib_pos.mpr hn).ne']
  constructor
  · apply sub_le_iff_le_add.mpr
    refine le_trans ?_ (add_le_add_right
      (sum_mass_le (by positivity : 8*n ≠ 0) (fib n).primeFactors) _)
    rw [← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    have h := prime_of_mem_primeFactors hp
    unfold mass
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast first_bound h hn (dvd_of_mem_primeFactors hp))
      (log_nonneg (by exact_mod_cast h.one_le))
  · apply sum_le_sum
    intro p hp
    have h := prime_of_mem_primeFactors hp
    obtain ⟨hr,_,hd⟩ := first_spec hn (dvd_of_mem_primeFactors hp)
    have hv := (factorization_le_iff_dvd (fib_pos.mpr hr).ne' (fib_pos.mpr hn).ne').mpr
      (isDvdSequence_fib _ _ hd) p
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hv) (log_nonneg (by exact_mod_cast h.one_le))

def error (n : ℕ) : ℝ := ∑ d ∈ n.divisors, weight d - n*g

lemma err_bound {n : ℕ} (hn : 0 < n) : |error n| ≤ 2*g + log (8*n : ℕ) := by
  obtain ⟨hf,hf'⟩ := fib_log_bounds hn
  obtain ⟨hw,hw'⟩ := weight_sum_bounds hn
  unfold error
  rw [abs_of_nonpos (by linarith)]
  linarith

end
end FibCount

open Finset Filter
namespace FibCount
noncomputable section
open Real

lemma weight_error {n : ℕ} (hn : 0 < n) :
    |weight n - (n.totient : ℝ)*g| ≤ (n.divisors.card : ℝ) * (2*g + log (8*n : ℕ)) := by
  have h : ∀ i > 0, ∑ k ∈ i.divisors, (weight k - (k.totient : ℝ)*g) = error i := by
    intro i hi
    rw [sum_sub_distrib, ← sum_mul, ← Nat.cast_sum, Nat.sum_totient]
    rfl
  rw [← ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp h n hn,
    Nat.sum_divisorsAntidiagonal' (fun a b => (ArithmeticFunction.moebius a : ℝ) * error b)]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i hi => ?_
  rw [abs_mul]
  have hm : |(ArithmeticFunction.moebius (n/i) : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n/i)
  refine le_trans (mul_le_of_le_one_left (abs_nonneg _) hm) ?_
  have : 0 < i := Nat.pos_of_mem_divisors hi
  have : i ≤ n := Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hi)
  refine (err_bound (Nat.pos_of_mem_divisors hi)).trans ?_
  gcongr

lemma tot_div {n : ℕ} (hn : 0 < n) : n ≤ n.totient * n.divisors.card := by
  rw [Nat.card_divisors hn.ne']
  let a := ∏ p ∈ n.primeFactors, (p - 1)
  have ha : 0 < a := prod_pos fun p hp => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
  apply Nat.le_of_mul_le_mul_right _ ha
  unfold a
  rw [← Nat.totient_mul_prod_primeFactors, mul_assoc, ← prod_mul_distrib]
  apply Nat.mul_le_mul_left
  apply Finset.prod_le_prod (fun p _ => Nat.zero_le p)
  intro p hp
  have h := Nat.prime_of_mem_primeFactors hp
  have hc := h.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hp)
  have ht := h.two_le
  exact (show p ≤ 2 * (p-1) by omega).trans (Nat.mul_le_mul_right _ (by omega))

lemma rpow_product (s : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ p ∈ s, 0 ≤ f p) (x : ℝ) :
    (∏ p ∈ s, f p)^x = ∏ p ∈ s, (f p)^x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have h : ∀ p ∈ t, 0 ≤ f p := fun p hp => hf p (mem_insert_of_mem hp)
    rw [prod_insert ha, prod_insert ha, Real.mul_rpow (hf a (mem_insert_self _ _))
      (prod_nonneg h), ih h]

lemma divisor_growth {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ C * (n:ℝ)^a := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((tendsto_rpow_atTop ha |>.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2))
  have hh := one_lt_rpow (by norm_num : (1:ℝ) < 2) ha
  let C := max 1 (((2:ℝ)^a - 1)⁻¹)
  have hc : 1 ≤ C := le_max_left _ _
  have hc0 : 0 < C := by linarith
  refine ⟨C^N, pow_pos hc0 _, fun n hn => ?_⟩
  let cost := fun p : ℕ => if p < N then C else 1
  have hb : ∏ p ∈ n.primeFactors, cost p ≤ C^N := by
    unfold cost
    rw [← prod_filter, prod_const]
    have hs : n.primeFactors.filter (· < N) ⊆ range N :=
      fun p hp => mem_range.mpr (mem_filter.mp hp).2
    exact pow_le_pow_right₀ hc ((card_le_card hs).trans_eq (card_range N))
  have hw : (n:ℝ)^a = ∏ p ∈ n.primeFactors, ((p:ℝ)^a)^(n.factorization p) := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn.ne', Nat.cast_prod]
    rw [rpow_product _ _ (fun _ _ => by positivity)]
    refine prod_congr rfl fun p _ => ?_
    rw [Nat.cast_pow, ← rpow_natCast_mul (by positivity), mul_comm,
      rpow_mul_natCast (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (rpow_nonneg (by positivity) a : 0 ≤ (n:ℝ)^a))
  rw [hw, ← prod_mul_distrib, Nat.card_divisors hn.ne', Nat.cast_prod]
  refine prod_le_prod (fun p _ => by positivity) fun p hp => ?_
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hp' := rpow_le_rpow (by norm_num : (0:ℝ) ≤ 2) hp2 ha.le
  have hcost : 1 ≤ cost p := by unfold cost; split <;> linarith
  have hcp : 1 ≤ cost p * ((p:ℝ)^a-1) := by
    unfold cost
    split
    · have hi : ((2:ℝ)^a - 1)⁻¹ ≤ C := le_max_right _ _
      have hcc := mul_le_mul_of_nonneg_right hi (show 0 ≤ (2:ℝ)^a - 1 by linarith)
      rw [inv_mul_cancel₀ (by linarith)] at hcc
      exact hcc.trans (mul_le_mul_of_nonneg_left (show (2:ℝ)^a - 1 ≤ (p:ℝ)^a - 1 by linarith) hc0.le)
    · rename_i he
      have h := hN p (not_lt.mp he)
      change (2:ℝ) ≤ (p:ℝ)^a at h
      linarith
  have hpow := one_add_mul_le_pow (by linarith : -2 ≤ (p:ℝ)^a - 1) (n.factorization p)
  rw [show (1:ℝ)+((p:ℝ)^a-1) = (p:ℝ)^a by ring] at hpow
  push_cast
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hpow (by linarith))
  nlinarith [mul_le_mul_of_nonneg_left hcp (Nat.cast_nonneg (α:=ℝ) (n.factorization p))]

end
end FibCount

open Finset Filter
namespace FibCount
noncomputable section
open Real

/-! ## Coding integer points of the multiplicative group

The exponents of the Fibonacci generators themselves can be negative. To
avoid counting their possible denominators, round *after* collecting the
prime factors of the integer. Equality of the rounded coordinates at the
last differing generator is impossible by triangularity. -/

def Member (m : ℕ) : Prop :=
  0 < m ∧ ∃ s t : Multiset ℕ, (∀ i ∈ s, 0 < i) ∧ (∀ i ∈ t, 0 < i) ∧
    m * (t.map Nat.fib).prod = (s.map Nat.fib).prod

def LogMap (f : ℕ → ℝ) : Prop :=
  ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → f (a*b) = f a + f b

lemma mult_ne {s : Multiset ℕ} (hs : ∀ i ∈ s, 0 < i) : (s.map Nat.fib).prod ≠ 0 := by
  refine Multiset.prod_ne_zero ?_
  intro h
  obtain ⟨i,hi,he⟩ := Multiset.mem_map.mp h
  exact (Nat.fib_pos.mpr (hs i hi)).ne' he

lemma log_eval {f : ℕ → ℝ} (hf : LogMap f) {s : Multiset ℕ} (hs : ∀ i ∈ s, 0 < i)
    {S : Finset ℕ} (hS : s.toFinset ⊆ S) :
    f (s.map Nat.fib).prod = ∑ i ∈ S, (s.count i : ℝ) * f (Nat.fib i) := by
  have he : f (s.map Nat.fib).prod = (s.map (fun i => f (Nat.fib i))).sum := by
    clear hS
    induction s using Multiset.induction_on with
    | empty =>
      have h := hf 1 1 one_ne_zero one_ne_zero
      simp only [one_mul] at h
      simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.sum_zero]
      linarith
    | @cons i s ih =>
      have h := fun j hj => hs j (Multiset.mem_cons_of_mem hj)
      rw [Multiset.map_cons, Multiset.prod_cons, hf _ _ (Nat.fib_pos.mpr
        (hs i (Multiset.mem_cons_self _ _))).ne' (mult_ne h), ih h,
        Multiset.map_cons, Multiset.sum_cons]
  rw [he, sum_multiset_map_count]
  simp only [nsmul_eq_mul]
  apply sum_subset hS
  intro i _ hi
  rw [Multiset.count_eq_zero_of_notMem (fun h => hi (Multiset.mem_toFinset.mpr h))]
  simp

lemma expansion {m : ℕ} (hm : Member m) :
    ∃ (S : Finset ℕ) (a : ℕ → ℤ), (∀ i ∈ S, 0 < i) ∧
      ∀ f : ℕ → ℝ, LogMap f → f m = ∑ i ∈ S, (a i : ℝ) * f (Nat.fib i) := by
  obtain ⟨h,s,t,hs,ht,he⟩ := hm
  refine ⟨s.toFinset ∪ t.toFinset, fun i => (s.count i : ℤ) - t.count i, ?_, ?_⟩
  · intro i hi
    rcases mem_union.mp hi with hi|hi
    · exact hs i (Multiset.mem_toFinset.mp hi)
    · exact ht i (Multiset.mem_toFinset.mp hi)
  · intro f hf
    have H := congrArg f he
    rw [hf _ _ h.ne' (mult_ne ht), log_eval hf ht (subset_union_right (s₁:=s.toFinset)),
      log_eval hf hs (subset_union_left (s₂:=t.toFinset))] at H
    simp only [Int.cast_sub, Int.cast_natCast, sub_mul, sum_sub_distrib]
    exact eq_sub_of_add_eq H

lemma difference {m l : ℕ} (hm : Member m) (hl : Member l) :
    ∃ (S : Finset ℕ) (a : ℕ → ℤ), (∀ i ∈ S, 0 < i) ∧
      ∀ f : ℕ → ℝ, LogMap f → f m - f l = ∑ i ∈ S, (a i : ℝ) * f (Nat.fib i) := by
  classical
  obtain ⟨A,a,ha,hma⟩ := expansion hm
  obtain ⟨B,b,hb,hlb⟩ := expansion hl
  refine ⟨A ∪ B, fun i => (if i ∈ A then a i else 0) - (if i ∈ B then b i else 0), ?_, ?_⟩
  · exact fun i hi => (mem_union.mp hi).elim (ha i) (hb i)
  · intro f hf
    rw [hma f hf, hlb f hf]
    simp only [Int.cast_sub, apply_ite Int.cast, Int.cast_zero, sub_mul,
      ite_mul, zero_mul, sum_sub_distrib, ← sum_filter]
    rw [filter_mem_eq_inter, filter_mem_eq_inter]
    simp

def digit (m i : ℕ) := ⌊piece i m / weight i⌋₊

lemma digit_bound {i : ℕ} (hw : 0 < weight i) (m : ℕ) :
    digit m i * weight i ≤ piece i m ∧ piece i m < (digit m i + 1 : ℝ)*weight i :=
  ⟨(le_div_iff₀ hw).mp (Nat.floor_le (div_nonneg (piece_nonneg _ _) hw.le)),
   (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one _)⟩


def low (N : ℕ) := ((range N).biUnion fresh)

lemma low_spec {p N : ℕ} (hp : p ∈ low N) : p.Prime ∧ first p < N := by
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp hp
  exact ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp h).1, (mem_filter.mp h).2.symm ▸ mem_range.mp hi⟩

lemma low_mem {p i N : ℕ} (hp : p.Prime) (hi : 0 < i) (hiN : i < N) (hd : p ∣ Nat.fib i) :
    p ∈ low N := by
  obtain ⟨hr,hd',_⟩ := first_spec hi hd
  exact mem_biUnion.mpr ⟨first p, mem_range.mpr ((first_le hi hd).trans_lt hiN),
    mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd',(Nat.fib_pos.mpr hr).ne'⟩,rfl⟩⟩

lemma digit_injective {m l N : ℕ} (hw : ∀ i, N ≤ i → 0 < weight i)
    (hm : Member m) (hl : Member l)
    (hsmall : ∀ p ∈ low N, m.factorization p = l.factorization p)
    (heq : ∀ i, N ≤ i → digit m i = digit l i) : m = l := by
  obtain ⟨S,a,hpos,hdiff⟩ := difference hm hl
  have vanish : ∀ i ∈ S, N ≤ i → a i = 0 := by
    by_contra! h
    let T := S.filter fun i => N ≤ i ∧ a i ≠ 0
    have hn : T.Nonempty := by
      obtain ⟨i,hi,h₁,h₂⟩ := h
      exact ⟨i, mem_filter.mpr ⟨hi,h₁,h₂⟩⟩
    let j := T.max' hn
    have hj : j ∈ T := T.max'_mem hn
    obtain ⟨hjs,hNj,hne⟩ := mem_filter.mp hj
    have hwj := hw j hNj
    have h := hdiff (piece j) (fun _ _ h₁ h₂ => piece_mul _ h₁ h₂)
    rw [sum_eq_single_of_mem j hjs] at h
    · change piece j m - piece j l = (a j : ℝ)*weight j at h
      obtain ⟨hm₁,hm₂⟩ := digit_bound hwj m
      obtain ⟨hl₁,hl₂⟩ := digit_bound hwj l
      rw [heq j hNj] at hm₁ hm₂
      rcases lt_or_gt_of_ne hne with ha|ha
      · have hc : (a j : ℝ) ≤ -1 := by exact_mod_cast (show a j ≤ -1 by omega)
        nlinarith
      · have hc : (1:ℝ) ≤ a j := by exact_mod_cast (show 1 ≤ a j by omega)
        nlinarith
    · intro i hi hij
      rcases lt_or_gt_of_ne hij with hi'|hi'
      · rw [piece_lt (hpos i hi) hi', mul_zero]
      have hh : a i = 0 := by
        by_contra hc
        exact hi'.not_ge (le_max' T i (mem_filter.mpr ⟨hi,hNj.trans hi'.le,hc⟩))
      simp [hh]
  apply Nat.eq_of_factorization_eq hm.1.ne' hl.1.ne'
  intro p
  by_cases hsm : p ∈ low N
  · exact hsmall p hsm
  by_cases hp : p.Prime
  · have h := hdiff (fun x => (x.factorization p : ℝ)) (by
      intro a b ha hb; simp [Nat.factorization_mul ha hb])
    rw [sum_eq_zero] at h
    · exact_mod_cast sub_eq_zero.mp h
    · intro i hi
      rcases lt_or_ge i N with he|he
      · have H : ¬ p ∣ Nat.fib i := fun h => hsm (low_mem hp (hpos _ hi) he h)
        simp [Nat.factorization_eq_zero_of_not_dvd H]
      · simp [vanish i hi he]
  simp [Nat.factorization_eq_zero_of_not_prime _ hp]

end
end FibCount

open Finset Filter
namespace FibCount
noncomputable section
open Real

/-! ## Exponential bound for the number of codes -/

def cell (x : ℝ) : ℝ := -log (1 - exp (-x))

lemma geom_budget (t : Finset ℕ) {x : ℝ} (hx : 0 < x) :
    ∑ i ∈ t, exp (-(i:ℝ) * x) ≤ exp (cell x) := by
  have he := exp_lt_one_iff.mpr (neg_neg_of_pos hx)
  have h := hasSum_geometric_of_lt_one (exp_pos _).le he
  simp only [cell, Real.exp_neg (log _), Real.exp_log (sub_pos.mpr he), neg_mul, ← mul_neg,
    exp_nat_mul]
  exact le_trans (h.summable.sum_le_tsum t (fun i _ => pow_nonneg (exp_pos _).le _)) h.tsum_eq.le

lemma count_codes {ι : Type} [Fintype ι] (s : Finset ℕ) (d : ℕ → ι → ℕ)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hinj : Set.InjOn d (↑s)) (L : ℝ)
    (hL : ∀ m ∈ s, ∑ i, (d m i : ℝ) * w i ≤ L) :
    (s.card : ℝ) ≤ exp (L + ∑ i, cell (w i)) := by
  classical
  let t := fun i => s.image (fun m => d m i)
  let f := fun i (j : ℕ) => exp (-(j:ℝ) * w i)
  have hs : s.image d ⊆ Fintype.piFinset t := by
    intro v hv
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hv
    exact Fintype.mem_piFinset.mpr fun i => mem_image_of_mem _ hm
  rw [Real.exp_add, Real.exp_sum, mul_comm, ← div_le_iff₀ (exp_pos L), div_eq_mul_inv,
    ← Real.exp_neg, ← nsmul_eq_mul, ← sum_const]
  calc
    _ ≤ ∑ m ∈ s, ∏ i, f i (d m i) := by
      refine sum_le_sum fun m hm => ?_
      unfold f
      simp only [neg_mul, ← Real.exp_sum, sum_neg_distrib]
      exact Real.exp_le_exp.mpr (neg_le_neg (hL m hm))
    _ = ∑ v ∈ s.image d, ∏ i, f i (v i) := by rw [sum_image hinj]
    _ ≤ ∑ v ∈ Fintype.piFinset t, ∏ i, f i (v i) :=
      sum_le_sum_of_subset_of_nonneg hs (fun v _ _ => prod_nonneg (fun i _ => (exp_pos _).le))
    _ = ∏ i, ∑ k ∈ t i, f i k := (prod_univ_sum t f).symm
    _ ≤ _ := prod_le_prod (fun i _ => sum_nonneg fun k _ => (exp_pos _).le)
      fun i _ => geom_budget (t i) (hw i)

def high (N : ℕ) (x : ℝ) : Finset ℕ :=
  ((range (⌊x⌋₊+1)).image first).filter fun n => N ≤ n

lemma digit_zero {N i m : ℕ} {x : ℝ} (hm : (m:ℝ) ≤ x) (hi : N ≤ i) (h : i ∉ high N x) :
    digit m i = 0 := by
  have h0 : piece i m = 0 := by
    apply sum_eq_zero
    intro p hp
    by_cases he : m = 0
    · simp [mass, he]
    have hnd : ¬p ∣ m := fun hd => h (mem_filter.mpr ⟨mem_image.mpr
      ⟨p,mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_dvd (Nat.pos_of_ne_zero he) hd).trans
        (Nat.le_floor hm))), (mem_filter.mp hp).2⟩,hi⟩)
    simp [mass, Nat.factorization_eq_zero_of_not_dvd hnd]
  simp [digit,h0]

lemma code_cost {N m : ℕ} (hm : m ≠ 0) (hw : ∀ i, N ≤ i → 0 < weight i)
    (s : Finset ℕ) (hs : ∀ i ∈ s, N ≤ i) :
    (∑ p ∈ low N, (m.factorization p : ℝ) * log p) +
      (∑ i ∈ s, (digit m i : ℝ) * weight i) ≤ log m := by
  have hd : Disjoint (low N) (s.biUnion fresh) := by
    refine disjoint_left.mpr fun p hp hp' => ?_
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp hp'
    have hl := (low_spec hp).2
    rw [(mem_filter.mp he).2] at hl
    exact hl.not_ge (hs i hi)
  have ht := sum_mass_le hm (low N ∪ s.biUnion fresh)
  rw [sum_union hd, sum_biUnion (disjoint_fresh s)] at ht
  exact le_trans (add_le_add (le_refl _) (sum_le_sum fun i hi =>
    (digit_bound (hw i (hs i hi)) m).1)) ht


def total (x : ℝ) : ℝ := ({m : ℕ | (m : ℝ) ≤ x ∧ Member m}.ncard : ℝ)

lemma high_ge {N i : ℕ} {x : ℝ} (h : i ∈ high N x) : N ≤ i := (mem_filter.mp h).2

lemma total_bound {N : ℕ} (hw : ∀ i, N ≤ i → 0 < weight i) {t : ℝ}
    (ht : 0 < t) (x : ℝ) :
    total x ≤ exp (t * log x +
      ((∑ p ∈ low N, cell (t * log p)) + ∑ i ∈ high N x, cell (t * weight i))) := by
  classical
  let s : Set ℕ := {m : ℕ | (m : ℝ) ≤ x ∧ Member m}
  have hs : s.Finite := (Set.finite_Iic ⌊x⌋₊).subset (fun _ hm => Nat.le_floor hm.1)
  let d : ℕ → (↥(low N) ⊕ ↥(high N x)) → ℕ :=
    fun m => Sum.elim (fun p => m.factorization p.1) (fun i => digit m i.1)
  let w : (↥(low N) ⊕ ↥(high N x)) → ℝ :=
    Sum.elim (fun p => t * log p.1) (fun i => t * weight i.1)
  have hp : ∀ i, 0 < w i := by
    rintro (p|i)
    · have hv := (low_spec p.2).1.one_lt
      exact mul_pos ht (log_pos (by exact_mod_cast hv))
    · exact mul_pos ht (hw _ (high_ge i.2))
  have hj : Set.InjOn d ↑hs.toFinset := by
    intro m hm l hl hd
    rw [Set.Finite.coe_toFinset] at hm hl
    refine digit_injective hw hm.2 hl.2 (fun p ph => congrFun hd (.inl ⟨p,ph⟩)) ?_
    intro i hi
    by_cases he : i ∈ high N x
    · exact congrFun hd (.inr ⟨i,he⟩)
    rw [digit_zero hm.1 hi he, digit_zero hl.1 hi he]
  have hL : ∀ m ∈ hs.toFinset, ∑ i, (d m i : ℝ)*w i ≤ t * log x := by
    intro m hm
    have hh : m ∈ s := hs.mem_toFinset.mp hm
    have hc := (code_cost hh.2.1.ne' hw (high N x) (fun _ h => high_ge h)).trans
      (log_le_log (by exact_mod_cast hh.2.1) hh.1)
    rw [Fintype.sum_sum_type]
    simpa only [d, w, Sum.elim_inl, Sum.elim_inr, mul_add, mul_sum, mul_left_comm t,
      sum_coe_sort (low N) (fun p => (m.factorization p : ℝ)*(t*log p)),
      sum_coe_sort (high N x) (fun i => (digit m i : ℝ)*(t*weight i))] using mul_le_mul_of_nonneg_left hc ht.le
  have H := count_codes hs.toFinset d w hp hj _ hL
  rw [Fintype.sum_sum_type] at H
  simpa only [w, Sum.elim_inl, Sum.elim_inr, sum_coe_sort (low N) (fun p => cell (t*log p)),
    sum_coe_sort (high N x) (fun i => cell (t*weight i)), Set.ncard_eq_toFinset_card s hs,
    total, s] using H

end
end FibCount

open Finset Filter
namespace FibCount
noncomputable section
open Real

/-! ## The Laplace sum for the totient

Start with the geometric series in the variable x = log t. Subtract its
principal term 1/t and estimate all derivatives of the remainder on the
real axis by Cauchy's inequalities. -/

def remG (z : ℂ) : ℂ := (Complex.exp (Complex.exp z) - 1)⁻¹ - (Complex.exp z)⁻¹

lemma rem_denom {z : ℂ} (hz : |z.im| ≤ 1) :
    ‖Complex.exp z‖ / 2 ≤ ‖Complex.exp (Complex.exp z) - 1‖ := by
  have h := norm_sub_norm_le (Complex.exp (Complex.exp z)) 1
  rw [norm_one, Complex.norm_exp] at h
  have hl := (Real.add_one_le_exp (Complex.exp z).re)
  have hc : 1 / 2 ≤ cos z.im := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hz
    nlinarith [one_sub_sq_div_two_le_cos (x:=z.im)]
  rw [Complex.norm_exp]
  refine le_trans ?_ h
  have hr : exp z.re / 2 ≤ (Complex.exp z).re := by
    rw [Complex.exp_re]
    nlinarith [mul_le_mul_of_nonneg_left hc (exp_pos z.re).le]
  linarith

lemma rem_nonzero {z : ℂ} (hz : |z.im| ≤ 1) : Complex.exp (Complex.exp z) - 1 ≠ 0 :=
  norm_pos_iff.mp ((half_pos (norm_pos_iff.mpr (Complex.exp_ne_zero z))).trans_le (rem_denom hz))

lemma rem_bound {z : ℂ} (hz : |z.im| ≤ 1) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    ‖remG z‖ ≤ 3 * exp (-a * z.re) := by
  have hd := rem_denom hz
  have hx := norm_pos_iff.mpr (Complex.exp_ne_zero z)
  have hy := norm_pos_iff.mpr (rem_nonzero hz)
  unfold remG
  rcases le_total z.re 0 with he|he
  · have hx' : ‖Complex.exp z‖ ≤ 1 := by rw [Complex.norm_exp, Real.exp_le_one_iff]; exact he
    rw [inv_sub_inv (rem_nonzero hz) (Complex.exp_ne_zero z), norm_div, norm_mul,
      norm_sub_rev (Complex.exp z)]
    refine le_trans ?_ (show (2:ℝ) ≤ 3 * exp (-a * z.re) by
      nlinarith [Real.one_le_exp (x := -a*z.re) (by nlinarith)])
    rw [div_le_iff₀ (mul_pos hy hx)]
    exact (Complex.norm_exp_sub_one_sub_id_le hx').trans (by nlinarith)
  · refine le_trans (norm_sub_le _ _) ?_
    rw [norm_inv, norm_inv]
    have hle : ‖Complex.exp (Complex.exp z) - 1‖⁻¹ ≤ 2 * ‖Complex.exp z‖⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ hy]
      field_simp
      linarith
    refine (add_le_add hle (le_refl _)).trans ?_
    rw [Complex.norm_exp, ← exp_neg]
    have h : exp (-z.re) ≤ exp (-a * z.re) := exp_le_exp.mpr (by nlinarith)
    linarith

structure Estimates (a C r : ℝ) (J : ℕ → ℝ → ℝ) : Prop where
  smooth : ∀ k x, HasDerivAt (J k) (J (k+1) x) x
  bound : ∀ k x, |J k x| ≤ C * k.factorial / r^(k+1) * exp (-a*x)

def initial (k : ℕ) (x : ℝ) := (iteratedDeriv k remG (x:ℂ)).re

lemma rem_diff (x : ℝ) : DiffContOnCl ℂ remG (Metric.ball (x:ℂ) 1) := by
  apply DifferentiableOn.diffContOnCl
  rw [closure_ball _ one_ne_zero]
  intro z hz
  have hi := (Complex.abs_im_le_norm _).trans (mem_closedBall_iff_norm.mp hz)
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at hi
  have hn := rem_nonzero hi
  apply DifferentiableAt.differentiableWithinAt
  unfold remG
  fun_prop (disch := first | exact hn | exact Complex.exp_ne_zero _)

lemma initial_est {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    Estimates a (3 * exp 1) 1 initial := by
  constructor
  · intro k x
    have H : AnalyticAt ℂ (iteratedDeriv k remG) (x:ℂ) := by
      induction k with
      | zero =>
        rw [iteratedDeriv_zero]
        exact (rem_diff x).differentiableOn.analyticOnNhd Metric.isOpen_ball _ (Metric.mem_ball_self
          zero_lt_one)
      | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv
    unfold initial
    rw [iteratedDeriv_succ]
    exact H.differentiableAt.hasDerivAt.real_of_complex
  · intro k x
    refine le_trans (Complex.abs_re_le_norm _) ?_
    have hc : ∀ z ∈ Metric.sphere (x:ℂ) 1, ‖remG z‖ ≤ 3 * exp 1 * exp (-a*x) := by
      intro z hz
      have hz' := (mem_sphere_iff_norm.mp hz).le
      have hi := (Complex.abs_im_le_norm _).trans hz'
      have hr := (Complex.abs_re_le_norm _).trans hz'
      simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.sub_re,
        Complex.ofReal_re] at hi hr
      refine (rem_bound hi ha ha').trans ?_
      rw [mul_assoc, ← exp_add]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (by nlinarith [(abs_le.mp hr).1])) (by norm_num)
    refine (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k zero_lt_one
      (rem_diff x) hc).trans ?_
    simp only [one_pow, div_one]
    exact le_of_eq (by ring)

lemma initial_val (x : ℝ) : initial 0 x = (exp (exp x)-1)⁻¹ - (exp x)⁻¹ := by
  simp only [initial, iteratedDeriv_zero, remG, ← Complex.ofReal_exp, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.ofReal_re]

end
end FibCount

open Finset Filter
namespace FibCount
noncomputable section
open Real

/-! A prime replaces a fraction of the arguments by a slightly smaller
argument. On the error we take a difference of two translates. This costs
only (p-1)^(-1-a) of the radius in the derivative estimates. -/

def addPrime (p : ℕ) (J : ℕ → ℝ → ℝ) (k : ℕ) (x : ℝ) :=
  J k x + (J k (x + log ((p:ℝ)-1)) - J k (x + log p))

def loss (a : ℝ) (p : ℕ) := 1 / ((p:ℝ)-1)^(1+a)

lemma loss_pos {a : ℝ} {p : ℕ} (hp : p.Prime) : 0 < loss a p := by
  have h : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  exact one_div_pos.mpr (rpow_pos_of_pos (by linarith) _)

lemma power_step {r d : ℝ} (hr : d < r) (hd : 0 ≤ d) (n : ℕ) :
    1/r^n + (n:ℝ) * d / r^(n+1) ≤ 1/(r-d)^n := by
  have hr0 : 0 < r := by linarith
  have hs : 0 < r-d := by linarith
  have h : 1+(n:ℝ)*(d/r) ≤ (r/(r-d))^n := by
    refine (one_add_mul_le_pow (show -2 ≤ d/r by
      exact le_trans (by norm_num) (div_nonneg hd hr0.le)) n).trans ?_
    apply pow_le_pow_left₀ (by positivity)
    field_simp
    nlinarith [sq_nonneg d]
  rw [div_pow] at h
  rw [pow_succ]
  field_simp at h ⊢
  linarith

lemma shrink_scalar {C r d x : ℝ} (hr : d < r) (hd : 0 ≤ d) (hc : 0 ≤ C)
    (hx : 0 ≤ x) (k : ℕ) :
    C * k.factorial / r^(k+1) * x +
      C * (k+1).factorial / r^(k+1+1) * x * d ≤ C * k.factorial / (r-d)^(k+1) * x := by
  rw [Nat.factorial_succ, Nat.cast_mul]
  have h := mul_le_mul_of_nonneg_right (power_step hr hd (k+1)) (show 0 ≤ C * k.factorial * x
    by positivity)
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

variable {a C r : ℝ} {J : ℕ → ℝ → ℝ}

lemma Estimates.shift (H : Estimates a C r J) (p : ℕ) (k : ℕ) (x : ℝ) :
    HasDerivAt (addPrime p J k) (addPrime p J (k+1) x) x :=
  (H.smooth k x).add ((HasDerivAt.comp_add_const _ _ (H.smooth k _)).sub
    (HasDerivAt.comp_add_const _ _ (H.smooth k _)))

lemma Estimates.coarse (H : Estimates a C r J) (ha : 0 < a) (hC : 0 < C)
    (hr : 0 < r) {p : ℕ} (hp : p.Prime) : Estimates a (C*3) r (addPrime p J) := by
  refine ⟨H.shift p, fun k x => ?_⟩
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h : ∀ y : ℝ, 1 ≤ y → |J k (x + log y)| ≤ C * k.factorial / r^(k+1) * exp (-a*x) := by
    intro y hy
    refine (H.bound k _).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity))
    nlinarith [log_nonneg hy]
  unfold addPrime
  refine (abs_add_le _ _).trans ((add_le_add (H.bound k x) ((abs_sub _ _).trans
    (add_le_add (h _ (by linarith)) (h _ (by linarith))))).trans ?_)
  exact le_of_eq (by ring)

lemma Estimates.fine (H : Estimates a C r J) (ha : 0 < a) (hC : 0 < C)
    {p : ℕ} (hp : p.Prime) (hr : loss a p < r) :
    Estimates a C (r-loss a p) (addPrime p J) := by
  refine ⟨H.shift p, fun k x => ?_⟩
  have hr0 := (loss_pos hp).trans hr
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hpos : 0 < (p:ℝ)-1 := by linarith
  let u := x + log ((p:ℝ)-1)
  let v := x + log p
  have huv : u < v := add_lt_add_right (log_lt_log hpos (by linarith)) _
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope (J k) (J (k+1)) huv
    (fun z _ => (H.smooth k z).continuousAt.continuousWithinAt) (fun z _ => H.smooth k z)
  have huv' : v-u ≤ 1/((p:ℝ)-1) := by
    have h := log_le_sub_one_of_pos (div_pos (by linarith : 0 < (p:ℝ)) hpos)
    rw [log_div (by linarith) hpos.ne'] at h
    unfold v u
    have hrw : (p:ℝ)/((p:ℝ)-1) - 1 = 1/((p:ℝ)-1) := by field_simp; ring
    linarith
  have hfac : exp (-a*y) * (v-u) ≤ exp (-a*x) * loss a p := by
    have hh := exp_le_exp.mpr (show -a*y ≤ -a*u by nlinarith [hy.1])
    refine (mul_le_mul hh huv' (sub_nonneg.mpr huv.le) (exp_pos _).le).trans_eq ?_
    unfold u loss
    rw [mul_add, exp_add, rpow_add hpos, rpow_one, rpow_def_of_pos hpos a,
      show -a*log ((p:ℝ)-1) = -(log ((p:ℝ)-1)*a) by ring, exp_neg, one_div, one_div, mul_inv_rev]
    ring
  unfold addPrime
  refine le_trans (abs_add_le _ _) (le_trans (add_le_add (H.bound k x) ?_)
    (shrink_scalar hr (loss_pos hp).le hC.le (exp_pos _).le _))
  change |J k u - J k v| ≤ _
  rw [abs_sub_comm, ← (eq_div_iff (sub_pos.mpr huv).ne').mp he, abs_mul,
    abs_of_pos (sub_pos.mpr huv)]
  refine (mul_le_mul_of_nonneg_right (H.bound _ _) (sub_nonneg.mpr huv.le)).trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left hfac (by positivity)

end
end FibCount

open Finset Filter
namespace FibCount
noncomputable section
open Real

/-! ## Finite prime approximation to the totient -/

def approxPhi (P : Finset ℕ) (n : ℕ) : ℝ :=
  n * ∏ p ∈ P, if p ∣ n then 1 - (p:ℝ)⁻¹ else 1

def localFactor (p : ℕ) : ℝ := 1 + 1/((p:ℝ)*((p:ℝ)-1))

def mainFactor (P : Finset ℕ) : ℝ := ∏ p ∈ P, localFactor p

def PrimesOnly (P : Finset ℕ) : Prop := ∀ p ∈ P, Nat.Prime p

lemma approx_exact {P : Finset ℕ} (hP : PrimesOnly P) {n : ℕ}
    (hn : 0 < n) (hc : n.primeFactors ⊆ P) : approxPhi P n = n.totient := by
  have he : P.filter (· ∣ n) = n.primeFactors := by
    ext p
    exact ⟨fun h => Nat.mem_primeFactors.mpr ⟨hP _ (mem_filter.mp h).1,
      (mem_filter.mp h).2, hn.ne'⟩, fun h => mem_filter.mpr ⟨hc h,Nat.dvd_of_mem_primeFactors h⟩⟩
  unfold approxPhi
  rw [← prod_filter,he]
  have h := congrArg (fun r : ℚ => (r:ℝ)) (Nat.totient_eq_mul_prod_factors n).symm
  simpa only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
    Rat.cast_inv] using h

lemma approx_mul {P : Finset ℕ} (hP : PrimesOnly P) {p : ℕ} (hp : p.Prime)
    (h : p ∉ P) (n : ℕ) : approxPhi P (p*n) = p * approxPhi P n := by
  unfold approxPhi
  rw [Nat.cast_mul, mul_assoc]
  apply congrArg ((p:ℝ) * ·)
  apply congrArg ((n:ℝ) * ·)
  refine prod_congr rfl ?_
  intro q hq
  have hnd : ¬q ∣ p := fun hd =>
    h (((Nat.prime_dvd_prime_iff_eq (hP q hq) hp).mp hd) ▸ hq)
  simp [(hP q hq).dvd_mul,hnd]

def term (P : Finset ℕ) (x : ℝ) (n : ℕ) : ℝ := exp (-exp x * approxPhi P n)

lemma step_term {P : Finset ℕ} (hP : PrimesOnly P) {p : ℕ} (hp : p.Prime)
    (h : p ∉ P) (x : ℝ) (n : ℕ) :
    term (insert p P) x (p*n) - term P x (p*n) =
      term P (x+log ((p:ℝ)-1)) n - term P (x+log p) n := by
  have h1 : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have he : approxPhi (insert p P) (p*n) = ((p:ℝ)-1) * approxPhi P n := by
    have he' : approxPhi (insert p P) (p*n) = (1-(p:ℝ)⁻¹) * approxPhi P (p*n) := by
      unfold approxPhi
      rw [prod_insert h, if_pos (dvd_mul_right p n)]
      ring
    rw [he', approx_mul hP hp h]
    field_simp
  unfold term
  rw [he, approx_mul hP hp h, exp_add, exp_add, exp_log (by linarith : 0 < (p:ℝ)-1),
    exp_log (by linarith : 0 < (p:ℝ))]
  ring_nf

def Laplace (P : Finset ℕ) (J : ℕ → ℝ → ℝ) : Prop :=
  ∀ x : ℝ, HasSum (term P x) (1 + mainFactor P / exp x + J 0 x)

lemma laplace_start : Laplace ∅ initial := by
  intro x
  have hx := exp_pos x
  have h := hasSum_geometric_of_lt_one (exp_pos _).le (exp_lt_one_iff.mpr (neg_neg_of_pos hx))
  have he : (1 - exp (-exp x))⁻¹ = 1 + mainFactor ∅ / exp x + initial 0 x := by
    rw [initial_val, exp_neg (exp x)]
    simp only [mainFactor,prod_empty,one_div]
    have hp : 0 < exp (exp x) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr hx)
    have he' : 1 - (exp (exp x))⁻¹ = (exp (exp x) - 1) / exp (exp x) := by field_simp
    rw [he', inv_div]
    field_simp
    ring
  rw [← he]
  refine h.congr_fun fun n => ?_
  simp only [term,approxPhi,prod_empty,mul_one,mul_comm (-exp x),exp_nat_mul]

lemma laplace_step {P : Finset ℕ} (hP : PrimesOnly P) {p : ℕ} (hp : p.Prime)
    (h : p ∉ P) {J : ℕ → ℝ → ℝ} (H : Laplace P J) : Laplace (insert p P) (addPrime p J) := by
  intro x
  let D := fun n => term (insert p P) x n - term P x n
  have hg : Function.Injective (fun n : ℕ => p*n) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h
  have hZ : ∀ n ∉ Set.range (fun n : ℕ => p*n), D n = 0 := by
    intro n hn
    have hn' : ¬p ∣ n := fun ⟨k,hk⟩ => hn ⟨k,hk.symm⟩
    simp [D,term,approxPhi,prod_insert h,hn']
  have hD := (hg.hasSum_iff hZ).mp (((H (x+log ((p:ℝ)-1))).sub (H (x+log p))).congr_fun
    (fun n => step_term hP hp h x n))
  have h1 : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have he : mainFactor (insert p P) / exp x =
      mainFactor P / exp x + (mainFactor P / exp (x+log ((p:ℝ)-1)) - mainFactor P / exp (x+log p)) := by
    unfold mainFactor
    rw [prod_insert h, exp_add, exp_add, exp_log (by linarith : 0 < (p:ℝ)-1),
      exp_log (by linarith : 0 < (p:ℝ))]
    unfold localFactor
    have h₁ := exp_pos x
    have h₂ : 0 < (p:ℝ)-1 := by linarith
    field_simp
    ring
  rw [he]
  convert (H x).add hD using 1
  · ext n
    simp [D]
  · unfold addPrime
    ring

end
end FibCount

open Finset Filter
namespace FibCount
noncomputable section
open Real

lemma small_tail {a : ℝ} (ha : 0 < a) :
    ∃ B : Finset ℕ, ∀ P : Finset ℕ, 1 / 2 < 1 - ∑ p ∈ P \ B, loss a p := by
  have hs : Summable (loss a) := by
    rw [← summable_nat_add_iff 1]
    simpa [loss] using (Real.summable_one_div_nat_rpow.mpr (show 1 < 1+a by linarith))
  obtain ⟨B,hB⟩ := summable_iff_vanishing_norm.mp hs (1/2) (by norm_num)
  refine ⟨B, fun P => ?_⟩
  have h := hB (P \ B) sdiff_disjoint
  rw [Real.norm_eq_abs] at h
  linarith [(abs_lt.mp h).2]

lemma approx_est {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (B : Finset ℕ)
    (hB : ∀ P : Finset ℕ, 1 / 2 < 1 - ∑ p ∈ P \ B, loss a p)
    (P : Finset ℕ) (hP : PrimesOnly P) :
    ∃ J, Laplace P J ∧
      Estimates a (3 * exp 1 * 3^(P ∩ B).card) (1 - ∑ p ∈ P \ B, loss a p) J := by
  induction P using Finset.induction_on with
  | empty => exact ⟨initial,laplace_start,by simpa using initial_est ha ha'⟩
  | @insert p P hp ih =>
    have hq := hP p (mem_insert_self _ _)
    have hP' : PrimesOnly P := fun i hi => hP i (mem_insert_of_mem hi)
    obtain ⟨J,hJ,H⟩ := ih hP'
    refine ⟨addPrime p J, laplace_step hP' hq hp hJ, ?_⟩
    have hc : 0 < 3 * exp 1 * 3^(P ∩ B).card := by positivity
    by_cases he : p ∈ B
    · have hi : insert p P ∩ B = insert p (P ∩ B) := by ext; simp; grind
      have hs : insert p P \ B = P \ B := by ext; simp; grind
      rw [hi,hs,card_insert_of_notMem (by simp [hp]),pow_succ,← mul_assoc]
      exact H.coarse ha hc (by linarith [hB P]) hq
    · have hi : insert p P ∩ B = P ∩ B := by ext; simp; grind
      have hs : insert p P \ B = insert p (P \ B) := by ext; simp; grind
      have hr := hB (insert p P)
      rw [hs,sum_insert (by simp [hp])] at hr
      rw [hi,hs,sum_insert (by simp [hp]), add_comm, ← sub_sub]
      exact H.fine ha hc hq (by linarith)

lemma finite_approx {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ s : Finset ℕ, (∀ n ∈ s, 0 < n) → ∀ t : ℝ, 0 < t →
      ∃ P : Finset ℕ, PrimesOnly P ∧
        (∑ n ∈ s, exp (-t * (n.totient : ℝ))) ≤ mainFactor P / t + D / t^a := by
  obtain ⟨B,hB⟩ := small_tail ha
  refine ⟨3 * exp 1 * 3^B.card * 2, by positivity, fun s hs t ht => ?_⟩
  let P := s.biUnion Nat.primeFactors
  have hP : PrimesOnly P := by
    intro p hp
    obtain ⟨n,_,h⟩ := mem_biUnion.mp hp
    exact Nat.prime_of_mem_primeFactors h
  refine ⟨P,hP,?_⟩
  obtain ⟨J,hJ,H⟩ := approx_est ha ha' B hB P hP
  have h0 : 0 ∉ s := fun h => (hs 0 h).false
  have hh := ((hJ (log t)).summable.sum_le_tsum (insert 0 s)
    (fun n _ => (exp_pos _).le)).trans_eq (hJ (log t)).tsum_eq
  have hterm : ∑ n ∈ s, term P (log t) n = ∑ n ∈ s, exp (-t * (n.totient : ℝ)) := by
    refine sum_congr rfl fun n hn => ?_
    have hc : n.primeFactors ⊆ P := fun p hp => mem_biUnion.mpr ⟨n,hn,hp⟩
    rw [term,exp_log ht,approx_exact hP (hs n hn) hc]
  rw [sum_insert h0] at hh
  change term P (log t) 0 + ∑ n ∈ s, term P (log t) n ≤ _ at hh
  rw [hterm, show term P (log t) 0 = 1 by simp [term,approxPhi], exp_log ht] at hh
  have hb := (le_abs_self _).trans (H.bound 0 (log t))
  rw [Nat.factorial_zero, Nat.cast_one, mul_one, pow_one, neg_mul, exp_neg,
    mul_comm a, ← rpow_def_of_pos ht] at hb
  have hkk : (3:ℝ)^(P ∩ B).card ≤ 3^B.card :=
    pow_le_pow_right₀ (by norm_num) (card_le_card inter_subset_right)
  have hr := hB P
  have hb' : J 0 (log t) ≤ 3 * exp 1 * 3^B.card * 2 / t^a := by
    refine hb.trans ?_
    rw [← div_eq_mul_inv]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hkk (show 0 ≤ 3*exp 1 by positivity),
      mul_le_mul_of_nonneg_left hr.le (show 0 ≤ 3 * exp 1 * 3^B.card * 2 by positivity)]
  linarith

end
end FibCount

open Finset Filter
namespace FibCount
noncomputable section
open Real

/-! ## Leading constant from the Euler product -/

def Z (k : ℕ) : ℝ := ∑' n : ℕ, 1 / (n:ℝ)^k
def leading : ℝ := Z 2 * Z 3 / Z 6
def zfac (k : ℕ) (p : ℕ) := (1 - 1 / (p:ℝ)^k)⁻¹

lemma Z_pos {k : ℕ} (hk : 1 < k) : 0 < Z k := by
  have h := (Real.summable_one_div_nat_pow.mpr hk).sum_le_tsum {1} (by
    intro i hi; positivity)
  simp only [sum_singleton, Nat.cast_one, one_pow, div_one] at h
  exact lt_of_lt_of_le zero_lt_one h

lemma leading_pos : 0 < leading :=
  div_pos (mul_pos (Z_pos (by decide)) (Z_pos (by decide))) (Z_pos (by decide))

lemma Z_prod {k : ℕ} (hk : 1 < k) :
    Tendsto (fun P : Finset Nat.Primes => ∏ p ∈ P, zfac k p.val) atTop (nhds (Z k)) := by
  let f : ℕ →*₀ ℝ :=
    { toFun := fun n => 1 / (n:ℝ)^k
      map_one' := by simp
      map_zero' := by simp [zero_pow (by omega : k ≠ 0)]
      map_mul' := by intro n m; simp [mul_pow, mul_inv_rev, mul_comm] }
  have h : Summable fun n => ‖f n‖ := by
    change Summable fun n : ℕ => ‖1/(n:ℝ)^k‖
    refine (Real.summable_one_div_nat_pow.mpr hk).congr ?_
    intro i
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact (EulerProduct.eulerProduct_completely_multiplicative_hasProd h)

lemma zpos {p k : ℕ} (hp : p.Prime) (hk : 0 < k) : 0 < zfac k p := by
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have he := one_lt_pow₀ h hk.ne'
  exact inv_pos.mpr (sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < (p:ℝ)^k)).mpr
    (by rwa [one_mul])))

lemma factor_id {p : ℕ} (hp : p.Prime) :
    localFactor p * zfac 6 p = zfac 2 p * zfac 3 p := by
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have h₀ : 0 < (p:ℝ) := by linarith
  have h₁ : 0 < (p:ℝ)-1 := by linarith
  have h₂ : 0 < 1 - 1 / (p:ℝ)^2 := inv_pos.mp (zpos hp (show 0 < 2 by decide))
  have h₃ : 0 < 1 - 1 / (p:ℝ)^3 := inv_pos.mp (zpos hp (show 0 < 3 by decide))
  have h₆ : 0 < 1 - 1 / (p:ℝ)^6 := inv_pos.mp (zpos hp (show 0 < 6 by decide))
  unfold localFactor zfac
  rw [← mul_inv, ← div_eq_mul_inv, ← one_div, div_eq_div_iff h₆.ne' (mul_pos h₂ h₃).ne']
  field_simp
  ring

lemma mainFactor_bound {P : Finset ℕ} (hp : PrimesOnly P) : mainFactor P ≤ leading := by
  rw [leading, le_div_iff₀ (Z_pos (by decide))]
  refine le_of_tendsto_of_tendsto ((Z_prod (k:=6) (by decide)).const_mul (mainFactor P))
    ((Z_prod (k:=2) (by decide)).mul (Z_prod (k:=3) (by decide))) ?_
  filter_upwards [eventually_ge_atTop (P.subtype Nat.Prime)] with Q hQ
  change mainFactor P * (∏ q ∈ Q, zfac 6 q.val) ≤
    (∏ q ∈ Q, zfac 2 q.val) * (∏ q ∈ Q, zfac 3 q.val)
  rw [mainFactor, ← prod_subtype_of_mem localFactor hp, ← prod_mul_distrib]
  have hL : ∀ q : Nat.Primes, 1 ≤ localFactor q.val := by
    intro q
    have h : (1:ℝ) < q.val := by exact_mod_cast q.prop.one_lt
    unfold localFactor
    have : 0 < (q.val:ℝ)-1 := by linarith
    exact le_add_of_nonneg_right (by positivity)
  have h' := prod_le_prod_of_subset_of_one_le (f:=fun q : Nat.Primes => localFactor q.val)
    hQ (fun i _ => zero_le_one.trans (hL i)) (fun i _ _ => hL i)
  refine (mul_le_mul_of_nonneg_right h' (prod_nonneg fun q _ => (zpos q.prop (by decide)).le)).trans_eq ?_
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun q _ => factor_id q.prop

end
end FibCount

open Finset Filter
namespace FibCount
noncomputable section
open Real

def K := Z 2 * leading / g
lemma K_pos : 0 < K := div_pos (mul_pos (Z_pos (by decide)) leading_pos) g_pos

lemma cell_series {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ => exp (-(n:ℝ) * x) / n) (cell x) := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (x:=exp (-x)) (by
    rw [abs_of_pos (exp_pos _),exp_lt_one_iff]; linarith)
  rw [← hasSum_nat_add_iff' 1]
  simp only [range_one,sum_singleton,Nat.cast_zero,div_zero,sub_zero]
  refine h.congr_fun ?_
  intro n
  rw [neg_mul, ← mul_neg, exp_nat_mul, Nat.cast_add, Nat.cast_one]

lemma series_coeff {a D A t : ℝ} (_ha : 0 < a) (ht : 0 < t) (n : ℕ) (hn : 0 < n) :
    (A / (n*t) + D / (n*t)^a) / n =
      A / t * (1/(n:ℝ)^2) + D / t^a * (1/(n:ℝ)^(1+a)) := by
  have hn' : 0 < (n:ℝ) := by positivity
  rw [rpow_add hn', rpow_one, mul_rpow hn'.le ht.le]
  field_simp

lemma cell_sum_totient {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ s : Finset ℕ, (∀ i ∈ s, 0 < i) → ∀ t : ℝ, 0 < t →
      ∑ i ∈ s, cell (t * ((i.totient:ℝ) * g)) ≤ K / t + D / t^a := by
  obtain ⟨E,hE,H⟩ := finite_approx ha ha'
  let V := ∑' n : ℕ, 1 / (n:ℝ)^(1+a)
  have hV : 0 ≤ V := tsum_nonneg (fun _ => by positivity)
  have hg := g_pos
  refine ⟨E/g^a * V + 1, by positivity, fun s hs t ht => ?_⟩
  let q := t*g
  have hq : 0 < q := mul_pos ht hg
  have hser := ((Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)).hasSum.mul_left
    (leading/q)).add ((Real.summable_one_div_nat_rpow.mpr (show 1 < 1+a by linarith)).hasSum.mul_left
      (E/q^a))
  have hleft : HasSum (fun n : ℕ => ∑ i ∈ s, exp (-(n:ℝ) * (t * ((i.totient:ℝ) * g))) / n)
      (∑ i ∈ s, cell (t * ((i.totient:ℝ) * g))) := by
    exact hasSum_sum (s:=s) (f:=fun (i n : ℕ) => exp (-(n:ℝ) * (t * ((i.totient:ℝ) * g))) / n)
      (fun i hi => cell_series (mul_pos ht (mul_pos (by exact_mod_cast Nat.totient_pos.mpr (hs i hi)) hg)))
  refine le_trans (hasSum_le ?_ hleft hser) ?_
  · intro n
    by_cases hn : n = 0
    · simp [hn, Real.zero_rpow (by linarith : 1+a ≠ 0)]
    have hn' : 0 < (n:ℝ) := by positivity
    obtain ⟨P,hP,h⟩ := H s hs (n*q) (mul_pos hn' hq)
    rw [← sum_div, ← series_coeff ha hq n (Nat.pos_of_ne_zero hn)]
    apply div_le_div_of_nonneg_right _ hn'.le
    refine le_trans ?_ (h.trans (add_le_add
      (div_le_div_of_nonneg_right (mainFactor_bound hP) (by positivity)) (le_refl _)))
    exact le_of_eq (sum_congr rfl fun i _ => by unfold q; ring_nf)
  · change leading/q * Z 2 + E/q^a * V ≤ _
    unfold K q
    rw [mul_rpow ht.le hg.le]
    have h : 0 ≤ 1/t^a := by positivity
    linarith only [show leading/(t*g) * Z 2 = Z 2 * leading / g / t by ring,
      show E/(t^a*g^a) * V = E/g^a*V/t^a by ring,
      show (E/g^a*V+1)/t^a = E/g^a*V/t^a + 1/t^a by ring,h]

end
end FibCount

open Finset Filter
namespace FibCount
noncomputable section
open Real

/-! ## Comparing actual primitive weights with the totient -/

lemma discrepancy {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      |weight n - n.totient * g| ≤ C * (n:ℝ)^a := by
  obtain ⟨B,hB,H⟩ := divisor_growth (half_pos ha)
  have hg := g_pos
  let D := 2*g + 8^(a/2)/(a/2)
  have hd : 0 < D := by unfold D; positivity
  refine ⟨B*D,mul_pos hB hd, fun n hn => ?_⟩
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hh : 2*g + log (8*n : ℕ) ≤ D * (n:ℝ)^(a/2) := by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    refine le_trans (add_le_add (le_refl _) (log_le_rpow_div (by positivity) (half_pos ha))) ?_
    unfold D
    rw [Real.mul_rpow (by norm_num) (by positivity), add_mul, div_mul_eq_mul_div]
    exact add_le_add (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow hn1 (by positivity))) le_rfl
  refine (weight_error hn).trans ?_
  refine (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans
    ((mul_le_mul_of_nonneg_right (H n hn) (by positivity)).trans_eq ?_)
  rw [mul_mul_mul_comm, ← rpow_add (by positivity), add_halves]

lemma tot_lower {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ ∀ n : ℕ, 0 < n →
      b * (n:ℝ)^(1-a) ≤ n.totient * g := by
  obtain ⟨B,hB,H⟩ := divisor_growth ha
  refine ⟨g/B, div_pos g_pos hB, fun n hn => ?_⟩
  have h : (n:ℝ) ≤ n.totient * (B * (n:ℝ)^a) :=
    le_trans (by exact_mod_cast tot_div hn : (n:ℝ) ≤ (n.totient:ℝ)*n.divisors.card)
      (mul_le_mul_of_nonneg_left (H n hn) (Nat.cast_nonneg _))
  have hg := g_pos
  rw [rpow_sub (by positivity),rpow_one]
  field_simp
  linarith

lemma large_weights {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/8) :
    ∃ (N : ℕ) (b : ℝ), 0 < N ∧ 0 < b ∧ ∀ n : ℕ, N ≤ n →
      b * (n:ℝ)^(1-a) ≤ weight n := by
  obtain ⟨b,hb,H⟩ := tot_lower ha
  obtain ⟨C,hc,hC⟩ := discrepancy ha
  have hlim : Tendsto (fun n : ℕ => (n:ℝ)^((1-a)-a)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < (1-a)-a)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_gt_atTop (0:ℕ)).and
    (hlim.eventually (eventually_ge_atTop (C/(b/2)))))
  refine ⟨N,b/2,(hN N le_rfl).1,half_pos hb,fun n hn => ?_⟩
  obtain ⟨hn', ht⟩ := hN n hn
  have hh : C * (n:ℝ)^a ≤ b/2 * (n:ℝ)^(1-a) := by
    rw [rpow_sub (by positivity), div_le_div_iff₀ (by positivity) (by positivity)] at ht
    exact ht.trans_eq (mul_comm _ _)
  linarith [H n hn', (abs_le.mp (hC n hn')).1]

end
end FibCount

open Finset Filter
namespace FibCount
noncomputable section
open Real

lemma cell_change {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    cell x - cell y ≤ (y-x)/(exp x-1) := by
  have hx' := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hx))
  have hy' := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hy))
  have hx'' := sub_pos.mpr (one_lt_exp_iff.mpr hx)
  unfold cell
  rw [neg_sub_neg, ← Real.log_div hy'.ne' hx'.ne']
  refine (log_le_sub_one_of_pos (div_pos hy' hx')).trans ?_
  have he : (1-exp (-y))/(1-exp (-x))-1 = (1-exp (x-y))/(exp x-1) := by
    rw [div_sub_one hx'.ne', exp_sub]
    have he : 1 - exp (-x) = (exp x - 1) / exp x := by rw [exp_neg]; field_simp
    rw [he,exp_neg]
    have h := exp_pos y
    have h' := exp_pos x
    field_simp
    ring
  rw [he]
  exact div_le_div_of_nonneg_right (by linarith [add_one_le_exp (x-y)]) hx''.le

lemma cell_small {x t a : ℝ} (hx : 0 < x) (ht : 0 < t) (ht' : t ≤ 1)
    (ha : 0 < a) : cell (t*x) ≤ ((1 + 1/x)^a/a) / t^a := by
  have h := sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos ht hx))
  have hh := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos ht hx)))
  have he : (1-exp (-(t*x)))⁻¹ = 1 + 1/(exp (t*x) - 1) := by
    rw [exp_neg, show 1 - (exp (t*x))⁻¹ = (exp (t*x)-1) / exp (t*x) by field_simp,inv_div]
    field_simp
    ring
  rw [cell, ← Real.log_inv]
  have hle : (1-exp (-(t*x)))⁻¹ ≤ (1+1/x)/t := by
    rw [he]
    refine le_trans (add_le_add (le_refl (1:ℝ)) (one_div_le_one_div_of_le (mul_pos ht hx)
      (show t*x ≤ exp (t*x)-1 by linarith [add_one_le_exp (t*x)]))) ?_
    field_simp
    nlinarith
  refine (log_le_log (inv_pos.mpr hh) hle).trans
    ((log_le_rpow_div (by positivity) ha).trans_eq ?_)
  rw [div_rpow (by positivity) ht.le]
  ring

lemma exp_rpow {z a : ℝ} (hz : 0 < z) (ha : 0 < a) (ha' : a ≤ 1) :
    z^(1+a) ≤ 2*(exp z-1) := by
  rcases le_total z 1 with h|h
  · have he := rpow_le_rpow_of_exponent_ge hz h (show 1 ≤ 1+a by linarith)
    rw [rpow_one] at he
    linarith [add_one_le_exp z]
  · have he := rpow_le_rpow_of_exponent_le h (show 1+a ≤ (2:ℝ) by linarith)
    rw [rpow_two] at he
    linarith [quadratic_le_exp_of_nonneg hz.le]

lemma comparison_scalar {a x C b t w y : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1) (hx : 1 ≤ x) (hC : 0 < C) (hb : 0 < b)
    (ht : 0 < t) (hy : 0 < y) (hw : b * x^(1-a/8) ≤ w) (he : y-w ≤ C*x^(a/8)) :
    cell (t*w) - cell (t*y) ≤ (2*C/b^(1+a))/t^a * (1/x^(1+a/2)) := by
  have hx' : 0 < x := by linarith
  have hwp : 0 < w := lt_of_lt_of_le (by positivity) hw
  have hwp' := mul_pos ht hwp
  have hd := sub_pos.mpr (one_lt_exp_iff.mpr hwp')
  have H : (t*(b*x^(1-a/8)))^(1+a) ≤ 2 * (exp (t*w) - 1) :=
    (rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hw ht.le)
      (by positivity)).trans (exp_rpow hwp' ha ha')
  refine (cell_change hwp' (mul_pos ht hy)).trans ?_
  have hy' : t*y - t*w ≤ t*(C*x^(a/8)) := by rw [← mul_sub]; gcongr
  refine (div_le_div_of_nonneg_right hy' hd.le).trans ?_
  have hh : t*(C*x^(a/8))/(exp (t*w)-1) ≤ 2*(t*(C*x^(a/8)))/(t*(b*x^(1-a/8)))^(1+a) := by
    rw [div_le_div_iff₀ hd (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ t*(C*x^(a/8)))]
  refine hh.trans ?_
  rw [mul_rpow ht.le (by positivity), mul_rpow hb.le (by positivity), ← rpow_mul hx'.le,
    rpow_add ht, rpow_one, div_mul_div_comm]
  have hx'' : x^(a/8) * x^(1+a/2) ≤ x^((1-a/8)*(1+a)) := by
    rw [← rpow_add hx']
    exact rpow_le_rpow_of_exponent_le hx (by nlinarith)
  field_simp
  ring_nf at hx'' ⊢
  exact hx''

end
end FibCount

open Finset Filter
namespace FibCount
noncomputable section
open Real

lemma low_cells (N : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ E : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 → ∑ p ∈ low N, cell (t * log p) ≤ E / t^a := by
  refine ⟨∑ p ∈ low N, (1 + 1 / log p)^a / a, fun t ht ht' => ?_⟩
  rw [sum_div]
  exact sum_le_sum fun p hp => cell_small (log_pos (by
    exact_mod_cast (low_spec hp).1.one_lt)) ht ht' ha

lemma high_cells {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ (N : ℕ) (D : ℝ), (∀ n, N ≤ n → 0 < weight n) ∧
      ∀ x t : ℝ, 0 < t → (∑ i ∈ high N x, cell (t * weight i)) ≤ K / t + D/t^a := by
  obtain ⟨C,hC,hc⟩ := discrepancy (show 0 < a/8 by positivity)
  obtain ⟨N,b,hN,hb,hw⟩ := large_weights (show 0 < a/8 by positivity) (by linarith)
  obtain ⟨E,_,H⟩ := cell_sum_totient ha ha'
  let f := fun n : ℕ => 1 / (n:ℝ)^(1+a/2)
  have hsum : Summable f := Real.summable_one_div_nat_rpow.mpr (by linarith)
  let D := 2*C/b^(1+a)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨N,E + D * ∑' n, f n,fun n hn => lt_of_lt_of_le
    (mul_pos hb (rpow_pos_of_pos (by exact_mod_cast hN.trans_le hn) _)) (hw n hn),?_⟩
  intro x t ht
  let S := high N x
  have hs : ∀ n ∈ S, 0 < n := fun _ hn => hN.trans_le (high_ge hn)
  have hcomp : (∑ i ∈ S, cell (t * weight i)) - (∑ i ∈ S, cell (t * ((i.totient:ℝ) * g))) ≤
      D/t^a * ∑' n, f n := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hsum.sum_le_tsum S
      (fun i _ => by unfold f; positivity)) (by positivity))
    rw [← sum_sub_distrib, mul_sum]
    apply sum_le_sum
    intro i hi
    exact comparison_scalar ha ha' (by exact_mod_cast hs i hi) hC hb ht
      (mul_pos (by exact_mod_cast Nat.totient_pos.mpr (hs i hi)) g_pos)
      (hw _ (high_ge hi)) (by linarith [(abs_le.mp (hc i (hs i hi))).1])
  have he := H S hs t ht
  change (∑ i ∈ S, cell (t * weight i)) ≤ _
  rw [add_div, ← div_mul_eq_mul_div]
  linarith

lemma rankin {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ D : ℝ, ∀ x t : ℝ, 0 < t → t ≤ 1 →
      total x ≤ exp (t * log x + K/t + D/t^a) := by
  obtain ⟨N,D,hw,H⟩ := high_cells ha ha'
  obtain ⟨E,HL⟩ := low_cells N ha
  refine ⟨D + E, fun x t ht ht' => (total_bound hw ht x).trans (exp_le_exp.mpr ?_)⟩
  rw [add_div]
  linarith [H x t ht, HL t ht ht']

lemma optimized {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, total x < exp (2 * √K * √(log x) + log x ^ ε) := by
  let a := min ε 1
  have ha : 0 < a := lt_min he zero_lt_one
  obtain ⟨D,H⟩ := rankin ha (min_le_right _ _)
  have hg := K_pos
  have hpos : 0 < √K := sqrt_pos_of_pos hg
  have hδ : 0 < ε-1/2*a := by have h := min_le_left ε 1; unfold a; linarith
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop K),
    ((tendsto_rpow_atTop hδ).comp tendsto_log_atTop).eventually
      (eventually_gt_atTop (D/(√K)^a))] with x hx he'
  have hl := hg.trans_le hx
  have hsl := sqrt_pos_of_pos hl
  let t := √K/√(log x)
  have ht : 0 < t := div_pos hpos hsl
  refine lt_of_le_of_lt (H x t ht ((div_le_one hsl).mpr (sqrt_le_sqrt hx)))
    (exp_lt_exp.mpr ?_)
  have hm : t * log x + K/t = 2 * √K * √(log x) := by
    unfold t
    field_simp
    nlinarith [sq_sqrt hg.le, sq_sqrt hl.le, congrArg (fun z => z * log x) (sq_sqrt hg.le)]
  rw [hm,add_lt_add_iff_left]
  change D/(√K)^a < (log x)^(ε-1/2*a) at he'
  have h := mul_lt_mul_of_pos_right he' (rpow_pos_of_pos hl (1/2*a))
  rw [← rpow_add hl, sub_add_cancel] at h
  refine lt_of_eq_of_lt ?_ h
  unfold t
  rw [div_rpow hpos.le hsl.le, rpow_mul hl.le, ← sqrt_eq_rpow, div_div_eq_mul_div]
  ring

end
end FibCount

namespace FibCount

lemma zeta_nat {k : ℕ} (hk : 1 < k) : (riemannZeta (k:ℂ)).re = Z k := by
  have h : 1 < (k:ℂ).re := by simpa using (show (1:ℝ) < k by exact_mod_cast hk)
  have hc : riemannZeta (k:ℂ) = (Z k : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_cpow h, Z, Complex.ofReal_tsum]
    simp only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_pow,Complex.ofReal_natCast,
      Complex.cpow_natCast]
  rw [hc, Complex.ofReal_re]

lemma constant_eq : OMA.S_oeis_a178772.c = 2 * Real.sqrt K := by
  have hz : 0 < Z 2 := Z_pos (by decide)
  unfold OMA.S_oeis_a178772.c
  have h₂ := zeta_nat (k:=2) (by decide)
  have h₃ := zeta_nat (k:=3) (by decide)
  have h₆ := zeta_nat (k:=6) (by decide)
  norm_num at h₂ h₃ h₆
  rw [h₂,h₃,h₆]
  have he : K = (Z 2)^2 * (Z 3 / (Z 6 * Real.log Real.goldenRatio)) := by
    unfold K leading g
    ring
  rw [he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hz.le, mul_assoc]

end FibCount

theorem OMA.solution : type_of% @OMA.S_oeis_a178772.main := by
  intro ε he
  rw [FibCount.constant_eq]
  exact FibCount.optimized he
