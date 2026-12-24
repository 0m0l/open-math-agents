import OMAReductions.R_Erdos1052_erdos_1052_R48_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
# A fixed-count upper bound for the odd radical

The size estimate is the checked fixed-count argument from the private R48.H1 proof.
Its proof uses the ordered list of prime-power components and a prefix product estimate.
The odd radical divides the product of the components, which is the number itself.

## References

- M. V. Subbarao and L. J. Warren, Unitary perfect numbers,
  https://doi.org/10.4153/CMB-1966-018-4
- Tom Maciejewski, Bounded-box reductions in the Subbarao–Warren problem for unitary perfect
  numbers, https://arxiv.org/html/2605.20475v2
- Mathlib, https://github.com/leanprover-community/mathlib4
- Formal Conjectures, https://github.com/google-deepmind/formal-conjectures
- Left to Solve, https://lefttosolve.com/p/Erdos1052.erdos_1052
- Takeshi Goto, Upper bounds for unitary perfect numbers and unitary harmonic numbers,
  https://doi.org/10.1216/rmjm/1194275935
-/

open Finset

namespace Erdos1052OddRadicalCount

private theorem component_product_pos {n : ℕ} {s : Finset ℕ} (hs : s ⊆ n.primeFactors) :
    0 < ∏ p ∈ s, p ^ n.factorization p :=
  Finset.prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors (hs hp)).pos _

private theorem primeFactors_component_product {n : ℕ} {s : Finset ℕ}
    (hs : s ⊆ n.primeFactors) :
    (∏ p ∈ s, p ^ n.factorization p).primeFactors = s := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hp' := hs (mem_insert_self p s)
    have hprime := Nat.prime_of_mem_primeFactors hp'
    have hfac : n.factorization p ≠ 0 := by
      apply Finsupp.mem_support_iff.mp
      simpa only [Nat.support_factorization] using hp'
    have hs' : s ⊆ n.primeFactors := fun _ h => hs (mem_insert_of_mem h)
    rw [prod_insert hp, Nat.primeFactors_mul (pow_ne_zero _ hprime.ne_zero)
      (component_product_pos hs').ne', Nat.primeFactors_pow _ hfac, hprime.primeFactors, ih hs']
    simp

private theorem component_product_mem {n : ℕ} (hn : n ≠ 0) {s : Finset ℕ}
    (hs : s ⊆ n.primeFactors) :
    (∏ p ∈ s, p ^ n.factorization p) ∈ n.divisors.filter (fun d => d.Coprime (n / d)) := by
  let a := ∏ p ∈ s, p ^ n.factorization p
  let b := ∏ p ∈ n.primeFactors \ s, p ^ n.factorization p
  have hab : a * b = n := by
    rw [mul_comm]
    exact (Finset.prod_sdiff hs).trans (Nat.prod_primeFactors_pow_factorization hn).symm
  refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨b, hab.symm⟩, hn⟩, ?_⟩
  change a.Coprime (n / a)
  rw [← hab, Nat.mul_div_cancel_left _ (component_product_pos hs)]
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  obtain ⟨hqn, hqs⟩ := mem_sdiff.mp hq
  have hprime := Nat.prime_of_mem_primeFactors (hs hp)
  have hqprime := Nat.prime_of_mem_primeFactors hqn
  apply Nat.Coprime.pow _ _ (hprime.coprime_iff_not_dvd.mpr ?_)
  intro hdvd
  rcases (Nat.dvd_prime hqprime).mp hdvd with h | rfl
  · exact hprime.ne_one h
  · exact hqs hp

private theorem eq_component_product {n d : ℕ}
    (hd : d ∈ n.divisors.filter (fun e => e.Coprime (n / e))) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hdvd, hn⟩ := Nat.mem_divisors.mp (mem_filter.mp hd).1
  have hcop := (mem_filter.mp hd).2
  have hdpos := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn)
  have hqpos := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) hdpos
  have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hdpos.ne']
  apply Finset.prod_congr rfl
  intro p hp
  have hnd : ¬ p ∣ n / d := by
    intro hpd
    have hgcd := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hpd
    rw [hcop.gcd_eq_one] at hgcd
    exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one hgcd
  congr 1
  conv_rhs => rw [← hmul]
  rw [Nat.factorization_mul hdpos.ne' hqpos.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]

private theorem perfect_component_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  let s := n.divisors.filter (fun d => d.Coprime (n / d))
  have hs : s = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [s, mem_filter, Nat.mem_divisors, mem_insert, Erdos1052.properUnitaryDivisors, mem_Ico]
    constructor
    · rintro ⟨⟨hd, _⟩, hc⟩
      rcases eq_or_ne d n with rfl | hne
      · exact Or.inl rfl
      exact Or.inr ⟨⟨Nat.pos_of_dvd_of_pos hd hn.2, (Nat.le_of_dvd hn.2 hd).lt_of_ne hne⟩, hd, hc⟩
    · rintro (rfl | ⟨_, hd, hc⟩)
      · exact ⟨⟨dvd_rfl, hn.2.ne'⟩, by simp [Nat.div_self hn.2]⟩
      · exact ⟨⟨hd, hn.2.ne'⟩, hc⟩
  have hnot : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  have hsum : (∑ d ∈ s, d) = 2 * n := by
    rw [hs, sum_insert hnot, hn.1, two_mul]
  rw [Finset.prod_one_add, ← hsum]
  refine (Finset.sum_nbij' (fun d => d.primeFactors) (fun t => ∏ p ∈ t, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono
      (Nat.mem_divisors.mp (mem_filter.mp hd).1).1 hn.2.ne'))
    (fun t ht => component_product_mem hn.2.ne' (Finset.mem_powerset.mp ht))
    (fun d hd => (eq_component_product hd).symm)
    (fun t ht => primeFactors_component_product (Finset.mem_powerset.mp ht))
    (fun d hd => eq_component_product hd)).symm

private noncomputable def logFactor (x : ℕ) : ℝ := Real.log (1 + (x : ℝ)⁻¹)
private noncomputable def logWeight (x : ℕ) : ℝ := ((x : ℝ) + 1)⁻¹
private noncomputable def logSum (xs : List ℕ) : ℝ := (xs.map fun x => Real.log (x : ℝ)).sum
private noncomputable def logFactorSum (xs : List ℕ) : ℝ := (xs.map logFactor).sum
private def succProduct (xs : List ℕ) : ℕ := (xs.map Nat.succ).prod

/-- The tangent inequality for `t ↦ log (1 + exp (-t))` at `t = log x`. -/
private theorem log_factor_tangent {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    (Real.log (x : ℝ) - Real.log (y : ℝ)) * logWeight x ≤ logFactor y - logFactor x := by
  have hx' : 0 < (x : ℝ) := by exact_mod_cast hx
  have hy' : 0 < (y : ℝ) := by exact_mod_cast hy
  have hsum : (x : ℝ) / ((x : ℝ) + 1) + ((x : ℝ) + 1)⁻¹ = 1 := by
    field_simp
  have hconv : (x : ℝ) / ((x : ℝ) + 1) * 1 + ((x : ℝ) + 1)⁻¹ * ((x : ℝ) / y) =
      (1 + (y : ℝ)⁻¹) / (1 + (x : ℝ)⁻¹) := by
    field_simp
  have hconcave : ConcaveOn ℝ (Set.Ioi 0) Real.log := strictConcaveOn_log_Ioi.concaveOn
  have hlog := hconcave.2 (show (1 : ℝ) ∈ Set.Ioi 0 by simp)
    (show (x : ℝ) / y ∈ Set.Ioi 0 from div_pos hx' hy')
    (show 0 ≤ (x : ℝ) / ((x : ℝ) + 1) by positivity)
    (show 0 ≤ ((x : ℝ) + 1)⁻¹ by positivity) hsum
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hlog
  rw [hconv, Real.log_div hx'.ne' hy'.ne',
    Real.log_div (by positivity) (by positivity)] at hlog
  simpa only [logFactor, logWeight, mul_comm] using hlog

/-- Summation by parts for the decreasing weights `1 / (x + 1)`.
A prefix surplus `d` in the logarithms costs at most `d * w`. -/
private theorem compare_log_factors (xs ys : List ℕ) (d w : ℝ)
    (hlen : xs.length = ys.length) (hx : ∀ x ∈ xs, 0 < x) (hy : ∀ y ∈ ys, 0 < y)
    (hsort : xs.Pairwise (· ≤ ·)) (hw : ∀ x ∈ xs, logWeight x ≤ w) (hw0 : 0 ≤ w)
    (hprefix : ∀ j ≤ xs.length, logSum (ys.take j) ≤ d + logSum (xs.take j)) :
    logFactorSum xs ≤ d * w + logFactorSum ys := by
  induction xs generalizing ys d w with
  | nil =>
    have hd : 0 ≤ d := by simpa [logSum] using hprefix 0 (Nat.zero_le _)
    cases ys with
    | nil => simpa [logFactorSum] using mul_nonneg hd hw0
    | cons y ys => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hd : 0 ≤ d := by simpa [logSum] using hprefix 0 (Nat.zero_le _)
      obtain ⟨hfirst, htail⟩ := List.pairwise_cons.mp hsort
      have hw' : ∀ z ∈ xs, logWeight z ≤ logWeight x := by
        intro z hz
        have hxz : (x : ℝ) + 1 ≤ (z : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ (hfirst z hz)
        exact inv_anti₀ (by positivity) hxz
      have hprefix' : ∀ j ≤ xs.length,
          logSum (ys.take j) ≤ (d + Real.log (x : ℝ) - Real.log (y : ℝ)) + logSum (xs.take j) := by
        intro j hj
        have hdiff := hprefix (j + 1) (by simpa using Nat.succ_le_succ hj)
        change Real.log (y : ℝ) + logSum (ys.take j) ≤
          d + (Real.log (x : ℝ) + logSum (xs.take j)) at hdiff
        linarith
      have hrec := ih ys (d + Real.log (x : ℝ) - Real.log (y : ℝ)) (logWeight x)
        (by simpa using hlen) (fun z hz => hx z (List.mem_cons_of_mem _ hz))
        (fun z hz => hy z (List.mem_cons_of_mem _ hz)) htail hw' (by unfold logWeight; positivity)
        hprefix'
      have htangent := log_factor_tangent (hx x (by simp)) (hy y (by simp))
      have hcredit := mul_le_mul_of_nonneg_left (hw x (by simp)) hd
      change logFactor x + logFactorSum xs ≤ d * w + (logFactor y + logFactorSum ys)
      rw [sub_mul, add_mul] at hrec
      rw [sub_mul] at htangent
      linarith

private theorem succ_product_pos (xs : List ℕ) : 0 < succProduct xs :=
  List.prod_pos (by simp)

private theorem log_sum_eq (xs : List ℕ) (hx : ∀ x ∈ xs, 0 < x) :
    logSum xs = Real.log (xs.prod : ℝ) := by
  induction xs with
  | nil => simp [logSum]
  | cons x xs ih =>
    have hhead := hx x (by simp)
    have htail : ∀ y ∈ xs, 0 < y := fun y hy => hx y (List.mem_cons_of_mem _ hy)
    have hx' : 0 < (x : ℝ) := by exact_mod_cast hhead
    have hp' : 0 < (xs.prod : ℝ) := by exact_mod_cast List.prod_pos htail
    change Real.log (x : ℝ) + logSum xs = Real.log (((x * xs.prod : ℕ) : ℝ))
    rw [Nat.cast_mul, Real.log_mul hx'.ne' hp'.ne', ih htail]

private theorem log_factor_sum_eq (xs : List ℕ) (hx : ∀ x ∈ xs, 0 < x) :
    logFactorSum xs = Real.log ((succProduct xs : ℝ) / (xs.prod : ℝ)) := by
  have hdiff : logFactorSum xs = logSum (xs.map Nat.succ) - logSum xs := by
    induction xs with
    | nil => simp [logFactorSum, logSum]
    | cons x xs ih =>
      have hhead : 0 < (x : ℝ) := by exact_mod_cast hx x (by simp)
      have htail : ∀ y ∈ xs, 0 < y := fun y hy => hx y (List.mem_cons_of_mem _ hy)
      change logFactor x + logFactorSum xs =
        (Real.log (x.succ : ℝ) + logSum (xs.map Nat.succ)) - (Real.log (x : ℝ) + logSum xs)
      have hxlog : logFactor x = Real.log (x.succ : ℝ) - Real.log (x : ℝ) := by
        rw [logFactor, ← Real.log_div (by positivity) hhead.ne']
        congr 1
        push_cast
        field_simp
      rw [hxlog, ih htail]
      ring
  have hnum : 0 < (succProduct xs : ℝ) := by exact_mod_cast succ_product_pos xs
  have hden : 0 < (xs.prod : ℝ) := by exact_mod_cast List.prod_pos hx
  rw [hdiff, Real.log_div hnum.ne' hden.ne', log_sum_eq xs hx, log_sum_eq _ (by simp)]
  rfl
/-- The length-`r` prefix of `b, b², b⁴, b⁸, …`. -/
private def geometricComponents (b r : ℕ) : List ℕ :=
  match r with
  | 0 => []
  | r + 1 => b :: geometricComponents (b * b) r

private theorem geometric_length (b r : ℕ) : (geometricComponents b r).length = r := by
  induction r generalizing b with
  | zero => rfl
  | succ r ih => simp [geometricComponents, ih]

private theorem geometric_pos {b : ℕ} (hb : 0 < b) (r : ℕ) :
    ∀ x ∈ geometricComponents b r, 0 < x := by
  induction r generalizing b with
  | zero => simp [geometricComponents]
  | succ r ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hb
    · exact ih (Nat.mul_pos hb hb) _ hx

private theorem geometric_take (b r j : ℕ) (hj : j ≤ r) :
    (geometricComponents b r).take j = geometricComponents b j := by
  induction r generalizing b j with
  | zero => simp [Nat.eq_zero_of_le_zero hj, geometricComponents]
  | succ r ih =>
    cases j with
    | zero => rfl
    | succ j => simp [geometricComponents, ih _ _ (Nat.le_of_succ_le_succ hj)]

private theorem geometric_product (b r : ℕ) :
    b * (geometricComponents b r).prod = b ^ (2 ^ r) := by
  induction r generalizing b with
  | zero => simp [geometricComponents]
  | succ r ih =>
    change b * (b * (geometricComponents (b * b) r).prod) = b ^ (2 ^ (r + 1))
    rw [← mul_assoc, ih, ← pow_two, ← pow_mul, pow_succ (2 : ℕ) r, Nat.mul_comm 2]

private theorem geometric_gap {b : ℕ} (hb : 0 < b) (r : ℕ) :
    (b - 1) * succProduct (geometricComponents b r) + 1 =
      b * (geometricComponents b r).prod := by
  induction r generalizing b with
  | zero => simpa [geometricComponents, succProduct] using Nat.sub_add_cancel hb
  | succ r ih =>
    have hdiff : (b - 1) * (b + 1) = b * b - 1 := by
      rw [Nat.sub_mul, one_mul, Nat.mul_add, mul_one]
      have hbb : 1 ≤ b * b := Nat.mul_pos hb hb
      omega
    change (b - 1) * ((b + 1) * succProduct (geometricComponents (b * b) r)) + 1 =
      b * (b * (geometricComponents (b * b) r).prod)
    rw [← mul_assoc, hdiff, ← mul_assoc, ih (Nat.mul_pos hb hb)]

/-- At least one nonempty prefix has product small enough to absorb into `b`.
If every prefix product exceeded the geometric comparison, the ordered
components would have strictly too small an abundancy ratio. -/
private theorem exists_bounded_prefix (xs : List ℕ) {b : ℕ} (hb : 1 < b)
    (hx : ∀ x ∈ xs, 0 < x) (hsort : xs.Pairwise (· ≤ ·))
    (hlarge : b * xs.prod ≤ (b - 1) * succProduct xs) :
    ∃ j, 0 < j ∧ j ≤ xs.length ∧ b * (xs.take j).prod ≤ b ^ (2 ^ j) := by
  let ys := geometricComponents b xs.length
  have hb0 : 0 < b := by omega
  have hy := geometric_pos hb0 xs.length
  by_contra h
  have hprefix : ∀ j ≤ xs.length, logSum (ys.take j) ≤ logSum (xs.take j) := by
    intro j hj
    cases j with
    | zero => rfl
    | succ j =>
      have hgt : b ^ (2 ^ (j + 1)) < b * (xs.take (j + 1)).prod :=
        lt_of_not_ge fun hle => h ⟨j + 1, j.succ_pos, hj, hle⟩
      rw [log_sum_eq _ (fun _ hy' => hy _ (List.mem_of_mem_take hy')),
        log_sum_eq _ (fun _ hx' => hx _ (List.mem_of_mem_take hx'))]
      have hproduct : (ys.take (j + 1)).prod ≤ (xs.take (j + 1)).prod := by
        apply Nat.le_of_mul_le_mul_left _ hb0
        rw [geometric_take b xs.length (j + 1) hj, geometric_product]
        exact hgt.le
      apply Real.log_le_log
      · exact_mod_cast List.prod_pos (fun _ hy' => hy _ (List.mem_of_mem_take hy'))
      · exact_mod_cast hproduct
  have hlog : logFactorSum xs ≤ logFactorSum ys := by
    simpa using compare_log_factors xs ys 0 1 (geometric_length _ _).symm hx hy hsort
      (fun x _ => by
        unfold logWeight
        simpa using inv_anti₀ (show (0 : ℝ) < 1 by norm_num)
          (le_add_of_nonneg_left (Nat.cast_nonneg x)))
      (by norm_num) (fun j hj => by simpa using hprefix j hj)
  rw [log_factor_sum_eq xs hx, log_factor_sum_eq ys hy] at hlog
  have hxprod : 0 < (xs.prod : ℝ) := by exact_mod_cast List.prod_pos hx
  have hyprod : 0 < (ys.prod : ℝ) := by exact_mod_cast List.prod_pos hy
  have hbpred : 0 < ((b - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hb
  have hratio := (Real.strictMonoOn_log.le_iff_le
    (show (succProduct xs : ℝ) / (xs.prod : ℝ) ∈ Set.Ioi 0 from
      div_pos (by exact_mod_cast succ_product_pos xs) hxprod)
    (show (succProduct ys : ℝ) / (ys.prod : ℝ) ∈ Set.Ioi 0 from
      div_pos (by exact_mod_cast succ_product_pos ys) hyprod)).mp hlog
  have hx_ratio : (b : ℝ) / ((b - 1 : ℕ) : ℝ) ≤ (succProduct xs : ℝ) / (xs.prod : ℝ) := by
    apply (div_le_div_iff₀ hbpred hxprod).mpr
    exact_mod_cast hlarge.trans_eq (Nat.mul_comm _ _)
  have hy_ratio : (succProduct ys : ℝ) / (ys.prod : ℝ) < (b : ℝ) / ((b - 1 : ℕ) : ℝ) := by
    apply (div_lt_div_iff₀ hyprod hbpred).mpr
    have hgap : (b - 1) * succProduct ys < b * ys.prod := by
      have hgap' := geometric_gap hb0 xs.length
      exact (Nat.lt_succ_self _).trans_eq hgap'
    exact_mod_cast (Nat.mul_comm _ _).trans_lt hgap
  exact hy_ratio.not_ge (hx_ratio.trans hratio)

private theorem prod_le_succProduct (xs : List ℕ) : xs.prod ≤ succProduct xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact Nat.mul_le_mul (Nat.le_succ x) ih

/-- Each absorbed prefix of length `j` raises the denominator bound to the
power `2 ^ j`. The final denominator is `b * xs.prod`. -/
private theorem ordered_component_product_bound (xs : List ℕ) (a b : ℕ)
    (ha : 0 < a) (hb : 1 < b) (hx : ∀ x ∈ xs, 0 < x) (hsort : xs.Pairwise (· ≤ ·))
    (heq : a * succProduct xs = b * xs.prod) :
    b * xs.prod ≤ b ^ (2 ^ xs.length) := by
  cases hxs : xs with
  | nil => simp
  | cons x rest =>
    rw [← hxs]
    have hstrict : xs.prod < succProduct xs := by
      rw [hxs]
      have hrest : 0 < rest.prod := List.prod_pos (fun y hy => hx y (hxs ▸ List.mem_cons_of_mem x hy))
      exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self x) hrest).trans_le
        (Nat.mul_le_mul_left _ (prod_le_succProduct rest))
    have hab : a < b := by
      have hlt := Nat.mul_lt_mul_of_pos_left hstrict ha
      rw [heq] at hlt
      exact Nat.lt_of_mul_lt_mul_right hlt
    have hlarge : b * xs.prod ≤ (b - 1) * succProduct xs := by
      rw [← heq]
      exact Nat.mul_le_mul_right _ (by omega)
    obtain ⟨j, hjpos, hjlen, hjprod⟩ := exists_bounded_prefix xs hb hx hsort hlarge
    let initial := xs.take j
    let tail := xs.drop j
    have hlen : j + tail.length = xs.length := by
      simp only [tail, List.length_drop]
      omega
    have hsplit : initial ++ tail = xs := List.take_append_drop j xs
    have hprod : initial.prod * tail.prod = xs.prod := by rw [← List.prod_append, hsplit]
    have hsucc : succProduct initial * succProduct tail = succProduct xs := by
      simp only [succProduct, ← List.prod_append, ← List.map_append, hsplit]
    have hprefixpos : 0 < initial.prod := List.prod_pos (fun _ hm => hx _ (List.mem_of_mem_take hm))
    have hbnext : 1 < b * initial.prod := by
      have hlt : initial.prod < b * initial.prod := by
        simpa using Nat.mul_lt_mul_of_pos_right hb hprefixpos
      exact (show 1 ≤ initial.prod from hprefixpos).trans_lt hlt
    have hnext : (a * succProduct initial) * succProduct tail = (b * initial.prod) * tail.prod := by
      rw [mul_assoc, hsucc, heq, mul_assoc, hprod]
    calc
      b * xs.prod = (b * initial.prod) * tail.prod := by rw [mul_assoc, hprod]
      _ ≤ (b * initial.prod) ^ (2 ^ tail.length) :=
        ordered_component_product_bound tail (a * succProduct initial) (b * initial.prod)
          (Nat.mul_pos ha (succ_product_pos initial)) hbnext
          (fun y hy => hx y (List.mem_of_mem_drop hy)) hsort.drop hnext
      _ ≤ (b ^ (2 ^ j)) ^ (2 ^ tail.length) := Nat.pow_le_pow_left hjprod _
      _ = b ^ (2 ^ xs.length) := by rw [← pow_mul, ← pow_add, hlen]
termination_by xs.length
decreasing_by
  simp only [List.length_drop]
  omega

private theorem prod_map_toList (s : Finset ℕ) (f : ℕ → ℕ) :
    (s.toList.map f).prod = ∏ p ∈ s, f p := by
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

private theorem size_bound (k n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (hk : (n.primeFactors.erase 2).card ≤ k) : n < 2 ^ (2 ^ (k + 1)) := by
  have hcard : n.primeFactors.card ≤ k + 1 := by
    by_cases htwo : 2 ∈ n.primeFactors
    · rw [card_erase_of_mem htwo] at hk
      omega
    · simpa [erase_eq_of_notMem htwo] using hk.trans (Nat.le_succ k)
  let component (p : ℕ) := p ^ n.factorization p
  let raw := n.primeFactors.toList.map component
  let cmp (x y : ℕ) := decide (x ≤ y)
  let xs := raw.mergeSort cmp
  have hperm : xs.Perm raw := List.mergeSort_perm raw cmp
  have hlen : xs.length = n.primeFactors.card := by simpa [raw] using hperm.length_eq
  have hsort : xs.Pairwise (· ≤ ·) := by
    have htrans : ∀ x y z, cmp x y = true → cmp y z = true → cmp x z = true := by
      intro x y z hxy hyz
      simp only [cmp, decide_eq_true_eq] at hxy hyz ⊢
      exact hxy.trans hyz
    have htotal : ∀ x y, (cmp x y || cmp y x) = true := by
      intro x y
      simpa [cmp] using le_total x y
    exact (List.pairwise_mergeSort htrans htotal raw).imp (fun h => of_decide_eq_true h)
  have hpos : ∀ x ∈ xs, 0 < x := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hperm.mem_iff.mp hx)
    exact pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_toList.mp hp)).pos _
  have hprod : xs.prod = n := hperm.prod_eq.trans
    ((prod_map_toList _ _).trans (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm)
  have hsucc : succProduct xs = 2 * n := by
    calc
      _ = succProduct raw := (hperm.map Nat.succ).prod_eq
      _ = _ := by
        change ((n.primeFactors.toList.map component).map Nat.succ).prod = 2 * n
        rw [List.map_map, prod_map_toList]
        simpa only [Function.comp_apply, ← Nat.one_add, component] using perfect_component_product hn
  have hbound := ordered_component_product_bound xs 1 2 (by decide) (by decide) hpos hsort
    (by rw [one_mul, hprod, hsucc])
  rw [hprod, hlen] at hbound
  have hdouble : n < 2 * n := by have := hn.2; omega
  exact hdouble.trans_le (hbound.trans
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hcard)))

end Erdos1052OddRadicalCount

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R48_H2_R1_H2_R1_H3_R1.H2 := by
  intro k n hn hcard
  have hrad : (∏ p ∈ n.primeFactors.erase 2, p) ∣ n := by
    have hprod : (∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p) ∣ n := by
      calc
        _ ∣ ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
          Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)
        _ = n := (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm
    refine (Finset.prod_dvd_prod_of_dvd _ _ ?_).trans hprod
    intro p hp
    have hmem := Finset.mem_of_mem_erase hp
    have hexp : n.factorization p ≠ 0 := by
      apply Finsupp.mem_support_iff.mp
      rwa [Nat.support_factorization]
    exact dvd_pow_self _ hexp
  exact (Nat.le_of_dvd hn.2 hrad).trans_lt (Erdos1052OddRadicalCount.size_bound k n hn hcard)
