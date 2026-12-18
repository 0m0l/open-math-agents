import OMAReductions.R_wp_selberg_s_orthogonality_conjecture_R1_H2_R2
import Mathlib


/-!
# Sharp prime sums of shifted Dirichlet characters

The Euler product of a Dirichlet L-function has a finite nonzero boundary
value at 1+iu unless the character is principal and u=0. Its continuous
logarithm stays bounded there. The prime powers of exponent at least two
contribute a uniformly summable error. To remove the Dirichlet weights,
we compare sharp sums to sparse Abel samples; a factorial valuation bound
controls the reciprocal primes in every shell (x,x²].
-/

/-! A quantitative comparison of Dirichlet-Abel means and sharp partial sums
when the total variation in each multiplicative interval (x,x²] is bounded. -/

namespace SelbergAbel

open Finset

def X (j : ℕ) : ℕ := 2^(2^j)

lemma X_zero : X 0=2 := by decide

lemma X_succ (j : ℕ) : X (j+1) = X j ^ 2 := by
  simp only [X,pow_succ (2:ℕ) j,pow_mul]

lemma X_two (j : ℕ) : 2 ≤ X j := by
  induction j with
  | zero => rw [X_zero]
  | succ j ih => rw [X_succ]; nlinarith

lemma X_lt (j : ℕ) : X j < X (j+1) := by
  rw [X_succ]
  have h := X_two j
  nlinarith

lemma X_mono : Monotone X := (strictMono_nat_of_lt_succ X_lt).monotone

lemma le_X (j : ℕ) : j≤X j := by
  induction j with
  | zero => omega
  | succ j ih => have := X_lt j; omega

def pre {E : Type*} [AddCommMonoid E] (f : ℕ → E) (n : ℕ) : E :=
  ∑ r ∈ range (n+1), f r

lemma pre_split {E : Type*} [AddCommMonoid E] (f : ℕ → E) {a b : ℕ} (h : a≤b) :
    pre f b = pre f a + ∑ r ∈ Ioc a b, f r := by
  have eqs : range (b+1) = range (a+1) ∪ Ioc a b := by
    ext i
    simp only [mem_range,mem_union,mem_Ioc]
    omega
  have dj : Disjoint (range (a+1)) (Ioc a b) := by
    rw [disjoint_left]
    intro i hi hin
    have := mem_range.mp hi
    have := (mem_Ioc.mp hin).1
    omega
  simp only [pre,eqs,sum_union dj]

/-- Sum an error with geometrically decaying shell bounds to either side of j. -/
theorem sum_error_blocks (f : ℕ → ℝ) (j : ℕ) (B K : ℝ) (hK : 0≤K)
    (hf : ∀ n, 0≤f n) (base : pre f 2≤B)
    (before : ∀ k, k<j → (∑ n ∈ Ioc (X k) (X (k+1)),f n) ≤
      K*(2:ℝ)^(k+1)/(2:ℝ)^j)
    (after : ∀ t : ℕ, (∑ n ∈ Ioc (X (j+t)) (X (j+t+1)),f n) ≤ K*(1/2:ℝ)^t) :
    Summable f ∧ (∑' n, f n)≤B+4*K := by
  have near (k : ℕ) (hk : k≤j) :
      pre f (X k) ≤ B+2*K*((2:ℝ)^k-1)/(2:ℝ)^j := by
    induction k with
    | zero => simpa [X_zero] using base
    | succ k ih =>
      rw [pre_split f (X_lt k).le]
      calc
        _ ≤ (B+2*K*((2:ℝ)^k-1)/(2:ℝ)^j)+K*(2:ℝ)^(k+1)/(2:ℝ)^j :=
          add_le_add (ih (by omega)) (before k (by omega))
        _ = _ := by rw [pow_succ]; ring
  have center : pre f (X j) ≤ B+2*K := by
    apply (near j le_rfl).trans
    gcongr
    apply (div_le_iff₀ (by positivity : (0:ℝ)<2^j)).mpr
    nlinarith
  have far (t : ℕ) : pre f (X (j+t)) ≤ B+2*K+2*K*(1-(1/2:ℝ)^t) := by
    induction t with
    | zero => simpa using center
    | succ t ih =>
      rw [Nat.add_succ,pre_split f (X_lt (j+t)).le]
      calc
        _ ≤ (B+2*K+2*K*(1-(1/2:ℝ)^t))+K*(1/2:ℝ)^t := add_le_add ih (after t)
        _ = _ := by rw [pow_succ]; ring
  have cap (s : Finset ℕ) : (∑ n∈s,f n) ≤ B+4*K := by
    let t := s.sup id
    have sub : s ⊆ range (X (j+t)+1) := by
      intro n hn
      have h₁ : n≤t := le_sup (f:=id) hn
      have h₂ := le_X (j+t)
      exact mem_range.mpr (by omega)
    apply (sum_le_sum_of_subset_of_nonneg sub (fun n _ _ => hf n)).trans
    apply (far t).trans
    have hpos : 0≤K*(1/2:ℝ)^t := by positivity
    nlinarith
  exact ⟨summable_of_sum_le hf cap,Real.tsum_le_of_sum_le hf cap⟩

end SelbergAbel

noncomputable section

namespace SelbergAbel

open Finset

def ratio (j n : ℕ) : ℝ := Real.log n / Real.log (X j)

def weight (j n : ℕ) : ℝ := Real.exp (-ratio j n)

def delta (j n : ℕ) : ℝ := weight j n - (if n≤X j then 1 else 0)

def mass (b : ℕ → ℂ) (K : ℝ) : Prop :=
  ∀ x : ℕ, 2≤x → (∑ n ∈ Ioc x (x^2), ‖b n‖)≤K

lemma log_X (j : ℕ) : Real.log (X j) = (2:ℝ)^j * Real.log 2 := by
  simp [X,Real.log_pow]

lemma log_X_pos (j : ℕ) : 0 < Real.log (X j) := by
  rw [log_X]
  exact mul_pos (by positivity) (Real.log_pos (by norm_num))

lemma ratio_nonneg (j n : ℕ) : 0 ≤ ratio j n :=
  div_nonneg (Real.log_natCast_nonneg _) (log_X_pos _).le

lemma weight_le_one (j n : ℕ) : weight j n ≤ 1 := by
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (ratio_nonneg _ _))

lemma ratio_X (j k : ℕ) : ratio j (X k) = (2:ℝ)^k / 2^j := by
  have h : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [ratio,log_X,log_X]
  field_simp

lemma ratio_mono {j m n : ℕ} (hm : 0 < m) (hmn : m≤n) : ratio j m ≤ ratio j n := by
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast hmn)) (log_X_pos _).le

lemma delta_before {j k n : ℕ} (hk : k<j) (hn : n ∈ Ioc (X k) (X (k+1))) :
    |delta j n| ≤ (2:ℝ)^(k+1)/2^j := by
  obtain ⟨hn₁,hn₂⟩ := mem_Ioc.mp hn
  have hpos : 0<n := by have := X_two k; omega
  have hcut := hn₂.trans (X_mono (show k+1≤j by omega))
  rw [delta,if_pos hcut,abs_of_nonpos (sub_nonpos.mpr (weight_le_one ..))]
  calc
    _ ≤ ratio j n := by
      have := Real.add_one_le_exp (-ratio j n)
      unfold weight
      linarith
    _ ≤ ratio j (X (k+1)) := ratio_mono hpos hn₂
    _ = _ := ratio_X _ _

lemma delta_after {j t n : ℕ} (hn : n ∈ Ioc (X (j+t)) (X (j+t+1))) :
    |delta j n| ≤ (1/2:ℝ)^t := by
  obtain ⟨hn₁,_⟩ := mem_Ioc.mp hn
  have hcut : ¬ n≤X j := by have := X_mono (show j≤j+t by omega); omega
  have hratio : (2:ℝ)^t ≤ ratio j n := by
    calc
      _ = ratio j (X (j+t)) := by rw [ratio_X,pow_add]; field_simp
      _ ≤ ratio j n := ratio_mono (by have := X_two (j+t); omega) hn₁.le
  rw [delta,if_neg hcut,sub_zero,weight,abs_of_pos (Real.exp_pos _),Real.exp_neg,
    one_div,inv_pow]
  apply (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr
  linarith [Real.add_one_le_exp (ratio j n)]

lemma block_bound (b : ℕ → ℂ) {K q : ℝ} (hm : mass b K) (j k : ℕ) (hq : 0≤q)
    (he : ∀ n ∈ Ioc (X k) (X (k+1)), |delta j n|≤q) :
    (∑ n ∈ Ioc (X k) (X (k+1)), ‖b n‖ * |delta j n|) ≤ K*q := by
  calc
    _ ≤ ∑ n ∈ Ioc (X k) (X (k+1)), ‖b n‖ * q :=
      sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (he n hn) (norm_nonneg _)
    _ = (∑ n ∈ Ioc (X k) (X (k+1)), ‖b n‖) * q := (sum_mul ..).symm
    _ ≤ K*q := by
      apply mul_le_mul_of_nonneg_right _ hq
      simpa only [X_succ] using hm (X k) (X_two k)

/-- The discrepancy of the Abel weights from the cutoff is absolutely summable
against every sequence with uniformly bounded shell mass. -/
theorem absolute_error (b : ℕ → ℂ) (h0 : b 0=0) {K : ℝ} (hm : mass b K) (j : ℕ) :
    Summable (fun n => ‖b n‖ * |delta j n|) ∧
    (∑' n, ‖b n‖ * |delta j n|) ≤ ‖b 2‖+4*K := by
  have hK : 0≤K := (sum_nonneg (fun n _ => norm_nonneg _)).trans (hm 2 le_rfl)
  apply sum_error_blocks _ j _ _ hK (fun n => mul_nonneg (norm_nonneg _) (abs_nonneg _))
  · have d1 : delta j 1 = 0 := by
      simp [delta,weight,ratio,show 1≤X j by have := X_two j; omega]
    have d2 : |delta j 2| ≤ 1 := by
      rw [delta,if_pos (X_two j),abs_of_nonpos (sub_nonpos.mpr (weight_le_one ..))]
      have h : 0 < weight j 2 := Real.exp_pos _
      linarith
    simpa [pre,sum_range_succ,h0,d1] using
      (mul_le_mul_of_nonneg_left d2 (norm_nonneg (b 2)))
  · intro k hk
    calc
      _ ≤ K * ((2:ℝ)^(k+1)/2^j) := block_bound b hm j k (by positivity)
        (fun _ hn => delta_before hk hn)
      _ = _ := by ring
  · intro t
    exact block_bound b hm j (j+t) (by positivity) (fun _ hn => delta_after hn)

end SelbergAbel
end

noncomputable section

namespace SelbergAbel

open Finset

def weighted (b : ℕ → ℂ) (j n : ℕ) : ℂ := (weight j n : ℂ) * b n

def cut (b : ℕ → ℂ) (N n : ℕ) : ℂ := if n≤N then b n else 0

def diff (b : ℕ → ℂ) (j n : ℕ) : ℂ := (delta j n : ℂ) * b n

lemma cut_zero (b : ℕ → ℂ) {N n : ℕ} (hn : n ∉ range (N+1)) : cut b N n = 0 := by
  rw [cut,if_neg]
  have := mem_range.not.mp hn
  omega

lemma cut_sum (b : ℕ → ℂ) (N : ℕ) : HasSum (cut b N) (pre b N) := by
  have hs : HasSum (cut b N) (∑ n ∈ range (N+1), cut b N n) :=
    hasSum_sum_of_ne_finset_zero (f:=cut b N) (s:=range (N+1)) (fun _ => cut_zero b)
  convert hs using 1
  exact sum_congr rfl (fun n h => by rw [cut,if_pos (by have := mem_range.mp h; omega)])

lemma weighted_eq (b : ℕ → ℂ) (j n : ℕ) :
    weighted b j n = diff b j n + cut b (X j) n := by
  by_cases h : n≤X j
  · simp [weighted,diff,delta,cut,h]
    ring
  · simp [weighted,diff,delta,cut,h]

lemma norm_diff (b : ℕ → ℂ) (j n : ℕ) : ‖diff b j n‖ = ‖b n‖*|delta j n| := by
  rw [diff,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm]

/-- At each double-exponential cutoff, the Abel sum converges absolutely and
differs from the sharp sum by a uniform constant. -/
theorem abel_difference (b : ℕ → ℂ) (h0 : b 0 = 0) {K : ℝ} (hm : mass b K) (j : ℕ) :
    Summable (fun n => ‖weighted b j n‖) ∧
    ‖(∑' n, weighted b j n) - pre b (X j)‖ ≤ ‖b 2‖ + 4*K := by
  obtain ⟨hs, bound⟩ := absolute_error b h0 hm j
  have H : Summable (fun n => ‖diff b j n‖) := by simpa only [norm_diff] using hs
  have C := cut_sum b (X j)
  have Cn : Summable (fun n => ‖cut b (X j) n‖) :=
    summable_of_ne_finset_zero (s:=range (X j+1)) (fun _ hn => by rw [cut_zero b hn,norm_zero])
  constructor
  · exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
      rw [weighted_eq]; exact norm_add_le _ _) (H.add Cn)
  · simp_rw [weighted_eq]
    rw [H.of_norm.tsum_add C.summable,C.tsum_eq,add_sub_cancel_right]
    exact (norm_tsum_le_tsum_norm H).trans (by simpa only [norm_diff] using bound)

lemma exists_shell {N : ℕ} (hN : 2≤N) : ∃ j, X j≤N ∧ N<X (j+1) := by
  have hex : ∃ j, N < X (j+1) := ⟨N, (Nat.lt_succ_self _).trans_le (le_X _)⟩
  let k := Nat.find hex
  refine ⟨k,?_,Nat.find_spec hex⟩
  cases hk : k with
  | zero => simpa only [X_zero] using hN
  | succ t =>
    have u : t<k := by omega
    exact le_of_not_gt (Nat.find_min hex u)

/-- Bounded Abel means along the sparse sequence control the sharp sums
at every integer N≥2. -/
theorem bounded_sharp (b : ℕ → ℂ) (h0 : b 0=0) {K M : ℝ} (hm : mass b K)
    (hM : ∀ j, ‖∑' n, weighted b j n‖ ≤ M) {N : ℕ} (hN : 2≤N) :
    ‖pre b N‖ ≤ M + ‖b 2‖ + 5*K := by
  obtain ⟨j,h₁,h₂⟩ := exists_shell hN
  have bd := (abel_difference b h0 hm j).2
  have center : ‖pre b (X j)‖ ≤ M + (‖b 2‖+4*K) := by
    let A := ∑' n, weighted b j n
    calc
      _ = ‖A - (A-pre b (X j))‖ := by rw [sub_sub_cancel]
      _ ≤ ‖A‖ + ‖A-pre b (X j)‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add (hM j) bd
  have tail : ‖∑ n ∈ Ioc (X j) N, b n‖ ≤ K := by
    calc
      _ ≤ ∑ n ∈ Ioc (X j) N, ‖b n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Ioc (X j) (X (j+1)), ‖b n‖ := sum_le_sum_of_subset_of_nonneg
        (Ioc_subset_Ioc_right h₂.le) (fun _ _ _ => norm_nonneg _)
      _ ≤ K := by simpa only [X_succ] using hm (X j) (X_two _)
  rw [pre_split b h₁]
  exact (norm_add_le _ _).trans ((add_le_add center tail).trans (by linarith))


end SelbergAbel
end

namespace SelbergAbel
open Filter Set
open scoped Topology
lemma weight_cpow {n : ℕ} (hn : 0 < n) (j : ℕ) :
    (weight j n : ℂ) = ((n:ℂ) ^ ((1 / Real.log (X j) : ℝ) : ℂ))⁻¹ := by
  have pos : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow pos.le, ← Complex.ofReal_inv]
  congr 1
  rw [weight,ratio,Real.rpow_def_of_pos pos,Real.exp_neg]
  rw [mul_one_div]


theorem sample_tends : Tendsto (fun j : ℕ => 1 / Real.log (X j)) atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hh := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)).atTop_mul_const
        (Real.log_pos (show (1:ℝ)<2 by norm_num))
    simpa only [one_div,log_X,Function.comp_def] using tendsto_inv_atTop_zero.comp hh
  · exact Filter.Eventually.of_forall fun j => one_div_pos.mpr (log_X_pos j)


end SelbergAbel

section
open Filter Set
open scoped Topology

namespace SelbergBoundary

/-- A nonzero finite radial limit of exp(A) gives an actual finite radial limit of A
provided A is continuous on the positive ray. This controls the winding ambiguity. -/
theorem log_lift {A : ℝ → ℂ} {z : ℂ} (hz : z ≠ 0)
    (hA : ContinuousOn A (Ioi 0)) (he : Tendsto (fun t => Complex.exp (A t)) (𝓝[>] 0) (𝓝 z)) :
    ∃ l : ℂ, Tendsto A (𝓝[>] 0) (𝓝 l) := by
  let w (t : ℝ) := Complex.exp (A t) / z
  have hw : Tendsto w (𝓝[>] 0) (𝓝 1) := by
    simpa [w,hz] using he.div_const z
  have hevent : ∀ᶠ t in 𝓝[>] 0, w t ∈ Complex.slitPlane :=
    hw (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)
  obtain ⟨d,hd,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hevent
  change 0 < d at hd
  let D (t : ℝ) := A t - Complex.log (w t)
  have hcont : ContinuousOn D (Ioo 0 d) := by
    apply (hA.mono Ioo_subset_Ioi_self).sub
    have hwcont : ContinuousOn w (Ioo 0 d) :=
      (Complex.continuous_exp.comp_continuousOn (hA.mono Ioo_subset_Ioi_self)).div_const _
    exact fun t ht => (continuousAt_clog (hsub ht)).comp_continuousWithinAt (hwcont t ht)
  have hmap : MapsTo D (Ioo 0 d) (Complex.exp ⁻¹' {z}) := by
    intro t _
    change Complex.exp (A t-Complex.log (w t)) = z
    rw [Complex.exp_sub, Complex.exp_log (div_ne_zero (Complex.exp_ne_zero _) hz)]
    field_simp
  have hf := Complex.isCoveringMapOn_exp z (Set.mem_compl_singleton_iff.mpr hz)
  have hdisc : IsDiscrete (Complex.exp ⁻¹' {z}) :=
    isDiscrete_iff_discreteTopology.mpr hf.discreteTopology_fiber
  have mid : d/2 ∈ Ioo (0:ℝ) d := ⟨by linarith,by linarith⟩
  have eq : ∀ t ∈ Ioo (0:ℝ) d, D t = D (d/2) :=
    fun t ht => isPreconnected_Ioo.constant_of_mapsTo hdisc hcont hmap ht mid
  have hlt : Tendsto (fun t => Complex.log (w t)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def] using (continuousAt_clog Complex.one_mem_slitPlane).tendsto.comp hw
  refine ⟨D (d/2), ?_⟩
  have hh := tendsto_const_nhds (x:=D (d/2)) |>.add hlt
  rw [add_zero] at hh
  apply hh.congr'
  filter_upwards [Ioo_mem_nhdsGT hd] with t ht
  have heq := eq t ht
  dsimp [D] at heq ⊢
  linear_combination -heq

end SelbergBoundary
end

namespace SelbergPrimeShell
open Finset

private theorem log_factorization {m : ℕ} (hm : m ≠ 0) :
    (∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log p) = Real.log m := by
  have h : (m:ℝ) = ∏ p ∈ m.primeFactors, (p:ℝ) ^ m.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hm
  calc
    _ = ∑ p ∈ m.primeFactors, Real.log ((p:ℝ)^m.factorization p) := by simp [Real.log_pow]
    _ = _ := by
      rw [← Real.log_prod, ← h]
      intro p hp
      exact pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)

private theorem twice_prime_times_valuation {p y : ℕ} (hp : p.Prime) (hpy : p ≤ y) :
    y ≤ 2 * (p * y.factorial.factorization p) := by
  have one : 1 ∈ Ico 1 (Nat.log p y + 2) := by simp
  have ord : y/p ≤ y.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (show Nat.log p y < Nat.log p y+2 by omega)]
    simpa using (Finset.single_le_sum (f:=fun i => y/p^i) (fun _ _ => Nat.zero_le _) one)
  have pos := Nat.div_pos hpy hp.pos
  have mul : p ≤ p*(y/p) := by simpa using Nat.mul_le_mul_left p pos
  have mult := Nat.mul_le_mul_left p ord
  have rem := Nat.mod_lt y hp.pos
  have split := Nat.mod_add_div y p
  omega

/-- A uniform bound for reciprocal prime mass on (x, x²]. -/
theorem prime_shell_le_four (x : ℕ) (hx : 2 ≤ x) :
    (∑ p ∈ Finset.Ioc x (x^2), if p.Prime then 1/(p:ℝ) else 0) ≤ 4 := by
  let y := x^2
  let s := (Ioc x y).filter Nat.Prime
  let f := y.factorial
  have y_pos : 0 < y := by dsimp [y]; positivity
  have xpos : 0 < (x:ℝ) := by exact_mod_cast (by omega : 0<x)
  have lpos : 0 < Real.log x := Real.log_pos (by exact_mod_cast (by omega : 1<x))
  have facts (p : ℕ) (h : p ∈ s) : x < p ∧ p ≤ y ∧ p.Prime := by
    obtain ⟨a,b⟩:=Finset.mem_filter.mp h
    exact ⟨(Finset.mem_Ioc.mp a).1,(Finset.mem_Ioc.mp a).2,b⟩
  have subset : s ⊆ f.primeFactors := by
    intro p hp
    obtain ⟨_,le,prime⟩:=facts p hp
    exact (Nat.mem_primeFactors_of_ne_zero y.factorial_ne_zero).mpr ⟨prime,Nat.dvd_factorial prime.pos le⟩
  have single (p : ℕ) (h : p ∈ s) :
      ((y:ℝ)*Real.log x)*(1/(p:ℝ)) ≤ 2*((f.factorization p : ℝ)*Real.log p) := by
    obtain ⟨lt,le,prime⟩:=facts p h
    have pp : 0 < (p:ℝ) := by exact_mod_cast prime.pos
    have comp : Real.log x ≤ Real.log p := Real.log_le_log xpos (by exact_mod_cast lt.le)
    have w : (y:ℝ) ≤ 2*((p:ℝ)*(f.factorization p : ℝ)) := by
      exact_mod_cast twice_prime_times_valuation prime le
    have wlog := mul_le_mul_of_nonneg_right w (Real.log_natCast_nonneg p)
    have first := mul_le_mul_of_nonneg_left comp (show 0 ≤ (y:ℝ) by positivity)
    rw [←mul_div_assoc, mul_one]
    apply (div_le_iff₀ pp).mpr
    nlinarith
  have sum_le :
      ((y:ℝ)*Real.log x)*(∑ p ∈ s, 1/(p:ℝ)) ≤ 2*Real.log f := by
    calc
      _ = ∑ p ∈ s, ((y:ℝ)*Real.log x)*(1/(p:ℝ)) := Finset.mul_sum ..
      _ ≤ ∑ p ∈ s, 2*((f.factorization p : ℝ)*Real.log p) := Finset.sum_le_sum single
      _ = 2*(∑ p ∈ s, (f.factorization p : ℝ)*Real.log p) := (Finset.mul_sum ..).symm
      _ ≤ 2*(∑ p ∈ f.primeFactors, (f.factorization p : ℝ)*Real.log p) := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg subset
          (fun p _ _ => mul_nonneg (by positivity) (Real.log_natCast_nonneg p))) (by norm_num)
      _ = _ := by rw [log_factorization y.factorial_ne_zero]
  have factlog : Real.log f ≤ (y:ℝ)*Real.log y := by
    have b : (f:ℝ) ≤ (y:ℝ)^y := by exact_mod_cast y.factorial_le_pow
    have lf := Real.log_le_log (by exact_mod_cast y.factorial_pos : (0:ℝ)<f) b
    simpa [Real.log_pow] using lf
  have logy : Real.log (y:ℝ) = 2*Real.log x := by simp [y, Nat.cast_pow, Real.log_pow]
  rw [logy] at factlog
  have denom : 0 < (y:ℝ)*Real.log x := mul_pos (by exact_mod_cast y_pos) lpos
  have result : (∑ p ∈ s, 1/(p:ℝ)) ≤ 4 := by
    apply (le_of_mul_le_mul_left _ denom)
    nlinarith
  simpa only [s,y,Finset.sum_filter] using result

theorem bounded : ∃ K : ℝ, ∀ x : ℕ, 2 ≤ x →
    (∑ n ∈ Finset.Ioc x (x^2), if n.Prime then 1/(n:ℝ) else 0) ≤ K :=
  ⟨4,prime_shell_le_four⟩

/-- The same prime shell bound controls any uniformly bounded complex coefficients. -/
theorem bounded_coefficients (z : ℕ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hz : ∀ p : ℕ, p.Prime → ‖z p‖ ≤ B) (x : ℕ) (hx : 2 ≤ x) :
    (∑ n ∈ Finset.Ioc x (x^2), ‖if n.Prime then z n/(n:ℂ) else 0‖) ≤ 4*B := by
  calc
    _ ≤ ∑ n ∈ Finset.Ioc x (x^2), B*(if n.Prime then 1/(n:ℝ) else 0) := by
      apply Finset.sum_le_sum
      intro n _
      by_cases prime : n.Prime
      · simp only [if_pos prime, norm_div, Complex.norm_natCast]
        rw [←mul_div_assoc, mul_one]
        exact div_le_div_of_nonneg_right (hz n prime) (Nat.cast_nonneg n)
      · simp [prime]
    _ = B*(∑ n ∈ Finset.Ioc x (x^2), if n.Prime then 1/(n:ℝ) else 0) := (Finset.mul_sum ..).symm
    _ ≤ B*4 := mul_le_mul_of_nonneg_left (prime_shell_le_four x hx) hB
    _ = 4*B := mul_comm _ _

end SelbergPrimeShell

noncomputable section
open Filter Set Complex
open scoped Topology ArithmeticFunction

namespace SelbergCharacters
variable {q : ℕ} [NeZero q]

/-- Boundary point of a vertical translate of a Dirichlet L-function. -/
def point (u : ℝ) : ℂ := 1 + (u : ℂ) * I

@[simp] lemma re_point (u : ℝ) : (point u).re = 1 := by simp [point]

def logCoeffs (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ n * (ArithmeticFunction.vonMangoldt n : ℝ) / (Real.log n : ℝ)

omit [NeZero q] in
lemma logCoeffs_norm (χ : DirichletCharacter ℂ q) (n : ℕ) : ‖logCoeffs χ n‖ ≤ 1 := by
  rw [logCoeffs, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
    abs_of_nonneg (Real.log_natCast_nonneg n)]
  by_cases h : 0 < Real.log n
  · apply (div_le_iff₀ h).mpr
    simpa using (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg
      (χ.norm_le_one (n : ZMod q))).trans (ArithmeticFunction.vonMangoldt_le_log (n:=n))
  · have : Real.log n = 0 := le_antisymm (le_of_not_gt h) (Real.log_natCast_nonneg n)
    simp [this]

lemma exponent_limit (χ : DirichletCharacter ℂ q) (u : ℝ) (h : χ ≠ 1 ∨ u ≠ 0) :
    ∃ z : ℂ, Tendsto (fun t : ℝ => LSeries (logCoeffs χ) (point u + (t : ℂ)))
      (𝓝[>] 0) (𝓝 z) := by
  have hab := LSeries.abscissaOfAbsConv_le_of_le_const
    (f := logCoeffs χ) ⟨1, fun n _ => logCoeffs_norm χ n⟩
  have hpt : χ ≠ 1 ∨ point u ≠ 1 := h.imp_right fun hu e => hu (by
    have := congrArg Complex.im e
    simpa [point] using this)
  have hs : Continuous (fun t : ℝ => point u + (t : ℂ)) := by fun_prop
  apply SelbergBoundary.log_lift (χ.LFunction_ne_zero_of_re_eq_one (re_point u) hpt)
  · intro t ht
    have ha : LSeries.abscissaOfAbsConv (logCoeffs χ) < (point u + (t : ℂ)).re := by
      apply lt_of_le_of_lt hab
      simp only [add_re,re_point,ofReal_re]
      exact_mod_cast (lt_add_of_pos_right (1:ℝ) ht)
    exact (LSeries_hasDerivAt ha).continuousAt.comp_continuousWithinAt (f:=fun t : ℝ => point u + (t:ℂ)) hs.continuousWithinAt
  · have hc := (χ.differentiableAt_LFunction (point u) hpt.symm).continuousAt
    have ht : Tendsto (fun t : ℝ => point u + (t : ℂ)) (𝓝[>] 0) (𝓝 (point u)) := by
      simpa using (hs.continuousAt (x:=0)).continuousWithinAt (s:=Ioi 0) |>.tendsto
    apply (hc.tendsto.comp ht).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hr : 1 < (point u + (t : ℂ)).re := by simpa using ht
    exact (χ.LFunction_eq_LSeries hr).trans (χ.LSeries_eq_exp_LSeries hr).symm

def localTerm (χ : DirichletCharacter ℂ q) (s : ℂ) (p : Nat.Primes) : ℂ :=
  χ p * (p : ℂ) ^ (-s)

omit [NeZero q] in
lemma localTerm_norm_le (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 ≤ s.re) (p : Nat.Primes) :
    ‖localTerm χ s p‖ ≤ (p : ℝ)⁻¹ := by
  rw [localTerm,norm_mul,Complex.norm_natCast_cpow_of_pos (n:=p.val) (by exact_mod_cast p.prop.pos),
    neg_re, ← Real.rpow_neg_one]
  exact (mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (χ.norm_le_one _)).trans
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.prop.one_le) (by linarith))

omit [NeZero q] in
lemma localError (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 ≤ s.re) (p : Nat.Primes) :
    ‖-Complex.log (1-localTerm χ s p) - localTerm χ s p‖ ≤ ((p : ℝ)⁻¹)^2 := by
  let w := localTerm χ s p
  have hp : (2:ℝ) ≤ p := by exact_mod_cast p.prop.two_le
  have h : ‖w‖ ≤ (p : ℝ)⁻¹ := localTerm_norm_le χ hs p
  have hh : ‖w‖ ≤ 1/2 := h.trans (by rw [one_div]; exact inv_anti₀ (by norm_num) hp)
  have hl := Complex.norm_log_one_add_sub_self_le (z := -w)
    (by rw [norm_neg]; linarith : ‖-w‖ < 1)
  rw [norm_neg] at hl
  have hnorm : ‖-Complex.log (1-w)-w‖ = ‖Complex.log (1 + -w) - -w‖ := by
    rw [←norm_neg (-Complex.log (1-w)-w)]
    simp [sub_eq_add_neg,add_comm]
  change ‖-Complex.log (1-w)-w‖ ≤ _
  rw [hnorm]
  apply hl.trans
  have hi : (1-‖w‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  calc
    _ ≤ ‖w‖^2 * 2 / 2 := by gcongr
    _ = ‖w‖^2 := by ring
    _ ≤ _ := by gcongr

end SelbergCharacters
end

noncomputable section
open Filter Set Complex

namespace SelbergCharacters
variable {q : ℕ} [NeZero q]

def sample (u : ℝ) (j : ℕ) : ℂ := point u + ((1 / Real.log (SelbergAbel.X j) : ℝ) : ℂ)

lemma sample_re (u : ℝ) (j : ℕ) : 1 < (sample u j).re := by
  simp only [sample, add_re, re_point, ofReal_re, lt_add_iff_pos_right]
  exact one_div_pos.mpr (SelbergAbel.log_X_pos j)

omit [NeZero q] in
lemma local_summable (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : Nat.Primes => localTerm χ s p) := by
  apply Summable.of_norm
  apply (Nat.Primes.summable_rpow.mpr (show -s.re < -1 by linarith)).of_nonneg_of_le
    (fun _ => norm_nonneg _)
  intro p
  rw [localTerm,norm_mul,Complex.norm_natCast_cpow_of_pos (n:=p.val) p.prop.pos,neg_re]
  exact mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)

/-- A uniform bound along the real samples, including nonzero shifts of the principal character. -/
theorem sampled_bound (χ : DirichletCharacter ℂ q) (u : ℝ) (h : χ ≠ 1 ∨ u ≠ 0) :
    ∃ C : ℝ, ∀ j : ℕ, ‖∑' p : Nat.Primes, localTerm χ (sample u j) p‖ ≤ C := by
  obtain ⟨w, hw⟩ := exponent_limit χ u h
  have lim := hw.comp SelbergAbel.sample_tends
  obtain ⟨C,hC⟩ := (Metric.isBounded_range_of_tendsto _ lim).exists_norm_le
  let g (p : Nat.Primes) : ℝ := ((p : ℝ)⁻¹)^2
  have hg : Summable g := by
    convert (Nat.Primes.summable_rpow.mpr (show (-2 : ℝ) < -1 by norm_num)) using 2 with p
    rw [show (-2:ℝ) = -(2:ℝ) by norm_num, Real.rpow_neg (Nat.cast_nonneg _)]
    simp [g, inv_pow]
  refine ⟨C + ∑' p, g p, fun j => ?_⟩
  let s := sample u j
  let a := localTerm χ s
  let b (p : Nat.Primes) := -Complex.log (1 - a p)
  have hs : 1 < s.re := sample_re ..
  have ha : Summable a := local_summable χ hs
  have hb : Summable b := χ.summable_neg_log_one_sub_mul_prime_cpow hs
  have hB : ‖∑' p, b p‖ ≤ C := by
    rw [show (∑' p, b p) = LSeries (logCoeffs χ) s from χ.eulerProduct_log_eq_LSeries hs]
    exact hC _ (mem_range_self j)
  have he (p : Nat.Primes) : ‖b p - a p‖ ≤ g p := localError χ hs.le p
  have hE := (norm_tsum_le_tsum_norm (hb.sub ha).norm).trans
    (Summable.tsum_le_tsum he (hb.sub ha).norm hg)
  rw [hb.tsum_sub ha] at hE
  calc
    ‖∑' p, a p‖ = ‖(∑' p, b p) - ((∑' p, b p) - ∑' p, a p)‖ := by rw [sub_sub_cancel]
    _ ≤ _ := norm_sub_le _ _
    _ ≤ _ := add_le_add hB hE

end SelbergCharacters
end

noncomputable section
open Complex Finset

namespace SelbergCharacters
variable {q : ℕ} [NeZero q]

def twist (χ : DirichletCharacter ℂ q) (u : ℝ) (n : ℕ) : ℂ :=
  χ n * (n : ℂ) ^ (-(u:ℂ) * I)

def primeWeight (χ : DirichletCharacter ℂ q) (u : ℝ) (n : ℕ) : ℂ :=
  if n.Prime then twist χ u n / (n : ℂ) else 0

omit [NeZero q] in
lemma twist_norm (χ : DirichletCharacter ℂ q) (u : ℝ) {n : ℕ} (hn : n.Prime) :
    ‖twist χ u n‖ ≤ 1 := by
  simpa [twist,norm_mul, Complex.norm_natCast_cpow_of_pos hn.pos] using χ.norm_le_one (n : ZMod q)

omit [NeZero q] in
lemma weighted_prime (χ : DirichletCharacter ℂ q) (u : ℝ) (j n : ℕ) :
    SelbergAbel.weighted (primeWeight χ u) j n =
    if n.Prime then χ n * (n : ℂ)^(-(sample u j)) else 0 := by
  by_cases h : n.Prime
  · have hn : (n : ℂ) ≠ 0 := by exact_mod_cast h.ne_zero
    rw [SelbergAbel.weighted, primeWeight, if_pos h, if_pos h, twist, SelbergAbel.weight_cpow h.pos]
    let t : ℂ := ((1/Real.log (SelbergAbel.X j) : ℝ) : ℂ)
    have e : -(sample u j) = -(u:ℂ)*I + (-1) + (-t) := by unfold sample point; dsimp [t]; ring
    rw [e,Complex.cpow_add _ _ hn,Complex.cpow_add _ _ hn,Complex.cpow_neg_one,
      Complex.cpow_neg]
    dsimp [t]
    ring
  · simp [SelbergAbel.weighted, primeWeight, h]

/-- The sharp reciprocal-prime sums of every nonresonant shifted Dirichlet character are bounded. -/
theorem character_orthogonality (χ : DirichletCharacter ℂ q) (u : ℝ) (h : χ ≠ 1 ∨ u ≠ 0) :
    ∃ M : ℝ, ∀ x : ℕ, 2 ≤ x →
      ‖∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime,
        χ p * (p : ℂ) ^ (-(u : ℂ) * I) / (p : ℂ)‖ ≤ M := by
  have mass : SelbergAbel.mass (primeWeight χ u) 4 := fun x hx => by
    simpa only [primeWeight, mul_one] using SelbergPrimeShell.bounded_coefficients
      (twist χ u) 1 zero_le_one (fun _ hp => twist_norm χ u hp) x hx
  obtain ⟨C,hC⟩ := sampled_bound χ u h
  have hh (j : ℕ) : ‖∑' n, SelbergAbel.weighted (primeWeight χ u) j n‖ ≤ C := by
    simp only [weighted_prime]
    rw [← Nat.Primes.tsum_eq_tsum_ite (fun n : ℕ => χ n * (n:ℂ) ^ (-(sample u j)))]
    exact hC j
  refine ⟨C + ‖primeWeight χ u 2‖ + 5*4, fun x hx => ?_⟩
  simpa only [SelbergAbel.pre, primeWeight, twist, Finset.sum_filter] using
    (SelbergAbel.bounded_sharp (primeWeight χ u) (by simp [primeWeight]) mass hh hx)

end SelbergCharacters
end

theorem OMA.solution : OMA.R_wp_selberg_s_orthogonality_conjecture_R1_H2_R2.H2 := by
  intro q inst χ u h
  exact SelbergCharacters.character_orthogonality χ u h
