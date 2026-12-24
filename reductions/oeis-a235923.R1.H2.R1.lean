import OMAReductions.R_oeis_a235923_R1
import Mathlib

-- Reduction oeis-a235923.R1.H2.R1 of step oeis-a235923.R1.H2
-- Credit: @kumagi

namespace OMA.R_oeis_a235923_R1_H2_R1


/-!
The proposed limit is 10. Test the decimal image for small prime divisors
before testing the input for primality. H3 converts a bound on digit products to counts on multiples of d.
The bound itself is proved unconditionally for the decimal map. Finite inclusion-exclusion gives the sifted density,
which can be made arbitrarily small by divergence of the prime harmonic
series. H2 is an upper-bound sieve on the input, independent of digits.
H1 transfers the resulting estimate to Ramanujan indices.
-/

open Finset Filter OMA.S_oeis_a235923
open scoped Nat.Prime Classical

/-- A weak prime-counting estimate on dyadic intervals. -/
def H1 : Prop :=
  ∀ᶠ x : ℕ in atTop, π x ≤ 4 * (π x - π (x / 2))

/-- A uniform upper-bound sieve on squarefree divisors up to X^(1/4). The threshold in X
can depend on the fixed density, but the final constant cannot. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ, 0 < ρ → ∀ᶠ X : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Icc 1 X →
    (∀ d : ℕ, 1 ≤ d → Squarefree d → d^4 ≤ X →
      |((A.filter (fun x => d ∣ x)).card : ℝ) - ρ * (X : ℝ) / d| ≤
        (X : ℝ) / d / (Real.log (X : ℝ)) ^ 6) →
    ((A.filter Nat.Prime).card : ℝ) ≤ C * ρ * π X

/-- Transfer a uniform bound for twisted digit products in base b to
counts on multiples of d, for each
fixed squarefree output modulus supported on primes above 10.
Only one output congruence is required at a time. The squarefree
condition on the input divisor bounds gcd(d,k^u) by k for all u. -/
def H3 : Prop :=
  ∀ k b : ℕ, 2 ≤ k → k ≤ 9 → 2 ≤ b → b ≤ 10 → ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ 10 < p) →
  (∃ c : ℝ, 0 ≤ c ∧ c < (k : ℝ)^2 ∧
    ∀ z t : ℂ, z^(∏ p ∈ T, p) = 1 → z ≠ 1 → ‖z‖ = 1 → ‖t‖ = 1 →
    ∀ j : ℕ, (∏ i ∈ range (2*j), ‖∑ a ∈ range k, (z^(b^i) * t^(k^i))^a‖) ≤ c^j) →
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ d : ℕ, 1 ≤ d → Squarefree d → d^4 ≤ X →
    |(((Icc 1 X).filter (fun x => d ∣ x ∧
        ∀ p ∈ T, p ∣ Nat.ofDigits b (Nat.digits k x))).card : ℝ) -
      (∏ p ∈ T, (1 / (p : ℝ))) * (X : ℝ) / d| ≤
        ε * (X : ℝ) / d / (Real.log (X : ℝ)) ^ 6

lemma tail_exists (h : H1) (n : ℕ) :
    {m : ℕ | ∀ x : ℕ, m ≤ x → n ≤ π x - π (x / 2)}.Nonempty := by
  obtain ⟨m, hm⟩ := eventually_atTop.1
    (h.and (Nat.tendsto_primeCounting.eventually (eventually_ge_atTop (4*n))))
  exact ⟨m, fun x hx => by have := hm x hx; omega⟩

lemma rank_info (h : H1) {n : ℕ} (hn : 1 ≤ n) :
    (R n).Prime ∧ π (R n) - π (R n / 2) = n := by
  have hs : ∀ x : ℕ, R n ≤ x → n ≤ π x - π (x / 2) := Nat.sInf_mem (tail_exists h n)
  have hr := hs (R n) le_rfl
  have hp : 0 < R n := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, Nat.primeCounting_zero] at hr
    omega
  have prev : π (R n - 1) - π ((R n - 1) / 2) < n := by
    by_contra! ha
    have hle : R n ≤ R n - 1 := by
      apply Nat.sInf_le
      intro x hx
      rcases hx.eq_or_lt with he | hl
      · rwa [← he]
      · exact hs _ (by omega)
    omega
  have step : π (R n) = π (R n - 1) + if (R n).Prime then 1 else 0 := by
    rw [Nat.primeCounting_sub_one]
    exact Nat.count_succ Nat.Prime (R n)
  have := Nat.monotone_primeCounting (show (R n - 1)/2 ≤ R n/2 by omega)
  split at step
  · exact ⟨by assumption, by omega⟩
  · omega

lemma rank_mono (h : H1) : Monotone R := by
  intro i j hij
  apply Nat.sInf_le
  intro x hx
  exact hij.trans (Nat.sInf_mem (tail_exists h j) x hx)

lemma rank_ge (h : H1) {i : ℕ} (hi : 1 ≤ i) : i ≤ R i := by
  have hle : π (R i) ≤ R i := by
    rw [Nat.primeCounting_eq_primeCounting'_succ]
    have hc : ∀ n : ℕ, Nat.count Nat.Prime (n+1) ≤ n := by
      intro n
      induction n with
      | zero => simp [Nat.count_succ, Nat.not_prime_zero]
      | succ n ih => rw [Nat.count_succ]; split <;> omega
    exact hc _
  have := (rank_info h hi).2
  omega

lemma image_ge {k : ℕ} (hk : k ≤ 10) (x : ℕ) :
    x ≤ Nat.ofDigits 10 (Nat.digits k x) := by
  simpa only [Nat.ofDigits_digits] using Nat.ofDigits_monotone (Nat.digits k x) hk

lemma min_info {i : ℕ} (hi : 1 ≤ i) :
    1 < a i ∧ IsRamanujanPrime (Nat.ofDigits 10 (Nat.digits (a i) (R i))) ∧ a i ≤ 10 := by
  have h10 : 10 ∈ {k : ℕ | 1 < k ∧ IsRamanujanPrime (Nat.ofDigits 10 (Nat.digits k (R i)))} :=
    ⟨by decide, by rw [Nat.ofDigits_digits]; exact ⟨i, hi, rfl⟩⟩
  have hmin := Nat.sInf_mem (Set.nonempty_of_mem h10)
  exact ⟨hmin.1, hmin.2, Nat.sInf_le h10⟩


/-- Accumulate disjoint blocks of primes, each of reciprocal mass at least 1/2. -/
lemma large_sum (n : ℕ) : ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 10 < p) ∧
    (n : ℝ) / 2 ≤ ∑ p ∈ S, (1 / (p : ℝ)) := by
  induction n with
  | zero => exact ⟨∅, by simp⟩
  | succ n ih =>
    obtain ⟨S, hs, hn⟩ := ih
    let m := S.sup id + 11
    let T := (4 ^ (m.primesBelow.card + 1)).succ.primesBelow \ m.primesBelow
    have ht (p : ℕ) (hp : p ∈ T) : p.Prime ∧ m ≤ p := by
      obtain ⟨h₁, h₂⟩ := mem_sdiff.mp hp
      have pp := (Nat.mem_primesBelow.mp h₁).2
      exact ⟨pp, le_of_not_gt fun he => h₂ (Nat.mem_primesBelow.mpr ⟨he, pp⟩)⟩
    have hdis : Disjoint S T := by
      apply disjoint_left.mpr
      intro p hp hp'
      have hle : p ≤ S.sup id := le_sup (f := id) hp
      have hge := (ht p hp').2
      unfold m at hge
      omega
    refine ⟨S ∪ T, ?_, ?_⟩
    · intro p hp
      rcases mem_union.mp hp with h | h
      · exact hs p h
      · exact ⟨(ht p h).1, lt_of_lt_of_le (by unfold m; omega) (ht p h).2⟩
    · rw [sum_union hdis, Nat.cast_succ]
      have hhalf : 1 / 2 ≤ ∑ p ∈ T, (1 / (p : ℝ)) := one_half_le_sum_primes_ge_one_div m
      linarith

lemma tiny_product (ε : ℝ) (hε : 0 < ε) : ∃ S : Finset ℕ,
    (∀ p ∈ S, p.Prime ∧ 10 < p) ∧
    0 < (∏ p ∈ S, (1 - 1 / (p : ℝ))) ∧ (∏ p ∈ S, (1 - 1 / (p : ℝ))) < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-2 * Real.log ε)
  obtain ⟨S, hs, hsum⟩ := large_sum n
  have pos (p : ℕ) (hp : p ∈ S) : 0 < 1 - 1 / (p : ℝ) := by
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (hs p hp).1.one_lt
    exact sub_pos.mpr ((div_lt_one (by linarith : (0 : ℝ) < p)).2 hp1)
  refine ⟨S, hs, prod_pos pos, ?_⟩
  calc
    _ ≤ ∏ p ∈ S, Real.exp (-(1 / (p : ℝ))) :=
      prod_le_prod (fun p hp => (pos p hp).le) (fun p _ => by
        linarith [Real.add_one_le_exp (-(1 / (p : ℝ)))])
    _ = Real.exp (-(∑ p ∈ S, 1 / (p : ℝ))) := by rw [← Real.exp_sum, sum_neg_distrib]
    _ < Real.exp (Real.log ε) := Real.exp_lt_exp.mpr (by linarith)
    _ = ε := Real.exp_log hε



lemma digit_le (k : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖∑ a ∈ range k, z^a‖ ≤ k := by
  refine (norm_sum_le _ _).trans ?_
  simp [norm_pow, hz]

lemma digit_lt {k : ℕ} (hk : 2 ≤ k) {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1) :
    ‖∑ a ∈ range k, z^a‖ < k := by
  have hr : ¬ SameRay ℝ (1 : ℂ) z :=
    fun h => hne (h.eq_of_norm_eq (norm_one.trans hz.symm)).symm
  have hs : ‖(1 : ℂ) + z‖ < 2 := by
    simpa [hz, one_add_one_eq_two] using norm_add_lt_of_not_sameRay hr
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [sum_range_add]
  apply lt_of_le_of_lt (norm_add_le _ _)
  have h₂ : ‖∑ a ∈ range 2, z^a‖ < 2 := by simpa [sum_range_succ] using hs
  have ht : ‖∑ a ∈ range n, z^(2+a)‖ ≤ n := by
    refine (norm_sum_le _ _).trans ?_
    simp [norm_pow, hz]
  push_cast
  exact add_lt_add_of_lt_of_le h₂ ht

/-- The two consecutive phases cannot both be trivial. Taking the maximum
over the input twist makes the strict inequality uniform. -/
lemma two_digits {k : ℕ} (hk : 2 ≤ k) (hk' : k ≤ 9) {z : ℂ}
    (hz : ‖z‖ = 1) (hne : z^(10-k) ≠ 1) :
    ∃ c : ℝ, 0 ≤ c ∧ c < (k : ℝ)^2 ∧ ∀ t : ℂ, ‖t‖ = 1 →
      ‖∑ a ∈ range k, (z*t)^a‖ * ‖∑ a ∈ range k, (z^10*t^k)^a‖ ≤ c := by
  let f := fun t : ℂ => ‖∑ a ∈ range k, (z*t)^a‖ * ‖∑ a ∈ range k, (z^10*t^k)^a‖
  obtain ⟨t, ht, hmax⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn
    ⟨1, mem_sphere_zero_iff_norm.mpr norm_one⟩ (f := f) (by unfold f; fun_prop)
  refine ⟨f t, by unfold f; positivity, ?_,
    fun w hw => hmax (mem_sphere_zero_iff_norm.mpr hw)⟩
  have ht' := mem_sphere_zero_iff_norm.mp ht
  have hu : ‖z*t‖ = 1 := by simp [hz, ht']
  have hv : ‖z^10*t^k‖ = 1 := by simp [norm_pow, hz, ht']
  have hk0 : (0 : ℝ) < k := by positivity
  unfold f
  rw [sq]
  by_cases he : z*t = 1
  · have he' : z^10*t^k ≠ 1 := by
      intro hh
      apply hne
      calc
        _ = z^(10-k) * (z*t)^k := by rw [he, one_pow, mul_one]
        _ = z^10*t^k := by rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
        _ = 1 := hh
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (digit_le k hu) (norm_nonneg _))
      (mul_lt_mul_of_pos_left (digit_lt hk hv he') hk0)
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (digit_le k hv) (norm_nonneg _))
      (mul_lt_mul_of_pos_right (digit_lt hk hu he) hk0)

lemma uniform_pairs {k : ℕ} (hk : 2 ≤ k) (hk' : k ≤ 9)
    (U : Finset ℂ) (hu : ∀ z ∈ U, ‖z‖ = 1 ∧ z^(10-k) ≠ 1) :
    ∃ c : ℝ, 0 ≤ c ∧ c < (k : ℝ)^2 ∧ ∀ z ∈ U, ∀ t : ℂ, ‖t‖ = 1 →
      ‖∑ a ∈ range k, (z*t)^a‖ * ‖∑ a ∈ range k, (z^10*t^k)^a‖ ≤ c := by
  induction U using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, by positivity, by simp⟩
  | @insert z U _ ih =>
    obtain ⟨a, ha, ha', hab⟩ := ih (fun w hw => hu w (mem_insert_of_mem hw))
    obtain ⟨hz, hne⟩ := hu z (mem_insert_self _ _)
    obtain ⟨b, _, hb', hbb⟩ := two_digits hk hk' hz hne
    refine ⟨max a b, ha.trans (le_max_left _ _), max_lt ha' hb', ?_⟩
    intro w hw t ht
    rcases mem_insert.mp hw with rfl | hw'
    · exact (hbb t ht).trans (le_max_right _ _)
    · exact (hab w hw' t ht).trans (le_max_left _ _)


lemma root_ne {D a : ℕ} {z : ℂ} (hz : z^D = 1) (hne : z ≠ 1)
    (hc : D.Coprime a) : z^a ≠ 1 := by
  intro he
  have h := pow_gcd_eq_one.mpr ⟨hz, he⟩
  rw [hc.gcd_eq_one, pow_one] at h
  exact hne h

/-- Exponential decay relative to the trivial k^(2j) bound, simultaneously
for all nontrivial output characters and all linear twists of the input. -/
lemma twist_gap {k : ℕ} (hk : 2 ≤ k) (hk' : k ≤ 9) (T : Finset ℕ)
    (ht : ∀ p ∈ T, p.Prime ∧ 10 < p) :
    ∃ c : ℝ, 0 ≤ c ∧ c < (k : ℝ)^2 ∧
    ∀ z t : ℂ, z^(∏ p ∈ T, p) = 1 → z ≠ 1 → ‖z‖ = 1 → ‖t‖ = 1 →
    ∀ j : ℕ, (∏ i ∈ range (2*j), ‖∑ a ∈ range k, (z^(10^i) * t^(k^i))^a‖) ≤ c^j := by
  let D := ∏ p ∈ T, p
  have hD : 0 < D := prod_pos (fun p hp => (ht p hp).1.pos)
  have cop (a : ℕ) (ha : 0 < a) (hb : a ≤ 10) : D.Coprime a := by
    apply Nat.Coprime.prod_left
    intro p hp
    exact (ht p hp).1.coprime_iff_not_dvd.mpr fun hd =>
      (ht p hp).2.not_ge ((Nat.le_of_dvd ha hd).trans hb)
  let U := (Polynomial.nthRootsFinset D (1 : ℂ)).filter (fun z => ‖z‖ = 1 ∧ z ≠ 1)
  have hu : ∀ z ∈ U, ‖z‖ = 1 ∧ z^(10-k) ≠ 1 := by
    intro z hz
    obtain ⟨hm, hn, he⟩ := mem_filter.mp hz
    exact ⟨hn, root_ne ((Polynomial.mem_nthRootsFinset hD 1).mp hm) he
      (cop _ (by omega) (by omega))⟩
  obtain ⟨c, hc, hc', hpair⟩ := uniform_pairs hk hk' U hu
  refine ⟨c, hc, hc', ?_⟩
  intro z t hz hne hzn htn j
  induction j with
  | zero => simp
  | succ j ih =>
    let w := z^(10^(2*j))
    have hw : w ∈ U := by
      refine mem_filter.mpr ⟨(Polynomial.mem_nthRootsFinset hD 1).mpr ?_, ?_, ?_⟩
      · unfold w
        rw [← pow_mul, mul_comm, pow_mul, show z^D = 1 from hz, one_pow]
      · simp [w, norm_pow, hzn]
      · exact root_ne hz hne ((cop 10 (by decide) le_rfl).pow_right _)
    have hb := hpair w hw (t^(k^(2*j))) (by simp [norm_pow, htn])
    unfold w at hb
    rw [Nat.mul_succ, prod_range_succ, prod_range_succ, pow_succ c, mul_assoc]
    apply mul_le_mul ih _ (by positivity) (by positivity)
    rw [pow_succ 10 (2*j), pow_succ k (2*j), pow_mul z, pow_mul t]
    exact hb

/-- Add forbidden primes one at a time, allowing an auxiliary set T
of required prime divisors. Halving the tolerance at each branch
keeps the final error independent of the size of the sieve. -/
lemma avoid (h : H3) {k : ℕ} (hk : 2 ≤ k) (hk' : k ≤ 9) (S : Finset ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ 10 < p) (T : Finset ℕ)
    (ht : ∀ p ∈ T, p.Prime ∧ 10 < p) (hdis : Disjoint S T) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ d : ℕ, 1 ≤ d → Squarefree d → d^4 ≤ X →
    |(((Icc 1 X).filter (fun x => d ∣ x ∧
        (∀ p ∈ T, p ∣ Nat.ofDigits 10 (Nat.digits k x)) ∧
        ∀ p ∈ S, ¬p ∣ Nat.ofDigits 10 (Nat.digits k x))).card : ℝ) -
      (∏ p ∈ S, (1 - 1 / (p : ℝ))) * (∏ p ∈ T, (1 / (p : ℝ))) * (X : ℝ) / d| ≤
        ε * (X : ℝ) / d / (Real.log (X : ℝ)) ^ 6 := by
  induction S using Finset.induction_on generalizing T ε with
  | empty => simpa using h k 10 hk hk' (by decide) le_rfl T ht (twist_gap hk hk' T ht) ε hε
  | @insert p S hp ih =>
    have hs' : ∀ q ∈ S, q.Prime ∧ 10 < q := fun q hq => hs q (mem_insert_of_mem hq)
    have ht' : ∀ q ∈ insert p T, q.Prime ∧ 10 < q := by
      intro q hq
      rcases mem_insert.mp hq with rfl | hm
      · exact hs q (mem_insert_self _ _)
      · exact ht q hm
    obtain ⟨hpT, hd⟩ := disjoint_insert_left.mp hdis
    have hd' := disjoint_insert_right.mpr (And.intro hp hd)
    filter_upwards [ih hs' T ht hd (ε/2) (half_pos hε),
      ih hs' (insert p T) ht' hd' (ε/2) (half_pos hε)] with X h₁ h₂
    intro d hd1 hsq hdx
    specialize h₁ d hd1 hsq hdx
    specialize h₂ d hd1 hsq hdx
    let F := fun x => Nat.ofDigits 10 (Nat.digits k x)
    let A := (Icc 1 X).filter (fun x => d ∣ x ∧ (∀ q ∈ T, q ∣ F x) ∧ ∀ q ∈ S, ¬ q ∣ F x)
    have plus : (Icc 1 X).filter (fun x => d ∣ x ∧
        (∀ q ∈ insert p T, q ∣ F x) ∧ ∀ q ∈ S, ¬ q ∣ F x) = A.filter (fun x => p ∣ F x) := by
      ext x
      simp only [A, mem_filter, forall_mem_insert]
      tauto
    have minus : (Icc 1 X).filter (fun x => d ∣ x ∧
        (∀ q ∈ T, q ∣ F x) ∧ ∀ q ∈ insert p S, ¬ q ∣ F x) = A.filter (fun x => ¬p ∣ F x) := by
      ext x
      simp only [A, mem_filter, forall_mem_insert]
      tauto
    dsimp only [F] at plus minus
    rw [plus, prod_insert hpT] at h₂
    rw [minus, prod_insert hp]
    have he : ((A.filter (fun x => p ∣ F x)).card : ℝ) +
        ((A.filter (fun x => ¬p ∣ F x)).card : ℝ) = A.card := by
      exact_mod_cast card_filter_add_card_filter_not (s := A) (fun x => p ∣ F x)
    rw [abs_le] at h₁ h₂ ⊢
    dsimp only [A, F] at he h₂ ⊢
    constructor
    · linear_combination h₁.1 + h₂.2 - he
    · linear_combination h₁.2 + h₂.1 + he


/-- Uniformly for the eight candidate bases, count prime inputs whose
recoded digits have no prime factor in S. -/
lemma prime_avoid (sieve : H2) (digits : H3) (η : ℝ) (hη : 0 < η) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 10 < p) ∧
      ∀ᶠ X : ℕ in atTop, ∀ k ∈ Icc 2 9,
      ((((Icc 1 X).filter (fun x => ∀ p ∈ S, ¬p ∣ Nat.ofDigits 10 (Nat.digits k x))).filter Nat.Prime).card : ℝ) ≤
        η * π X := by
  obtain ⟨C, hc, hsieve⟩ := sieve
  obtain ⟨S, hs, hpos, hsmall⟩ := tiny_product (η / C) (div_pos hη hc)
  refine ⟨S, hs, (eventually_all_finset (Icc 2 9)).2 ?_⟩
  intro k hk
  obtain ⟨hk₁, hk₂⟩ := mem_Icc.mp hk
  filter_upwards [hsieve _ hpos, avoid digits hk₁ hk₂ S hs ∅ (by simp)
    (by simp) 1 one_pos] with X hX hv
  refine le_trans (hX _ (filter_subset _ _) ?_) ?_
  · intro d hd hsq hdX
    simpa only [filter_filter, and_comm, forall_mem_empty_iff, true_and, prod_empty,
      mul_one, one_mul] using hv d hd hsq hdX
  · exact mul_le_mul_of_nonneg_right
      (by rw [mul_comm]; exact ((lt_div_iff₀ hc).mp hsmall).le) (by positivity)


/-- A prime decimal image either escapes the fixed sieve or is itself
a sieving prime. In the latter case its input is small. -/
lemma exception_bound (h : H1) (n : ℕ) (S : Finset ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ 10 < p) (η : ℝ)
    (hb : ∀ k ∈ Icc 2 9,
      ((((Icc 1 (R n)).filter (fun x => ∀ p ∈ S, ¬p ∣ Nat.ofDigits 10 (Nat.digits k x))).filter Nat.Prime).card : ℝ) ≤
        η * π (R n)) :
    (((Icc 1 n).filter (fun i => a i ≠ 10)).card : ℝ) ≤ S.sup id + (8 : ℝ) * (η * π (R n)) := by
  let A := fun k => ((Icc 1 (R n)).filter (fun x => ∀ p ∈ S, ¬p ∣ Nat.ofDigits 10 (Nat.digits k x))).filter Nat.Prime
  have hcount : ((Icc 1 n).filter (fun i => a i ≠ 10)).card ≤
      ((Icc 1 (S.sup id)) ∪ (Icc 2 9).biUnion A).card := by
    apply card_le_card_of_injOn R
    · intro i hi
      obtain ⟨hi', hne⟩ := mem_filter.mp hi
      obtain ⟨hi₁, hi₂⟩ := mem_Icc.mp hi'
      obtain ⟨ha, ha', ha10⟩ := min_info hi₁
      have hr := (rank_info h hi₁).1
      by_cases hsmall : R i ≤ S.sup id
      · exact mem_union_left _ (mem_Icc.mpr ⟨hr.pos, hsmall⟩)
      apply mem_union_right
      apply mem_biUnion.mpr
      refine ⟨a i, mem_Icc.mpr ⟨ha, by omega⟩, mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_Icc.mpr ⟨hr.pos, rank_mono h hi₂⟩, ?_⟩, hr⟩⟩
      intro p hp hd
      have hprime : (Nat.ofDigits 10 (Nat.digits (a i) (R i))).Prime := by
        obtain ⟨j, hj, he⟩ := ha'
        rw [← he]
        exact (rank_info h hj).1
      have he := (Nat.prime_dvd_prime_iff_eq (hs p hp).1 hprime).mp hd
      have hle : p ≤ S.sup id := le_sup (f := id) hp
      exact hsmall ((image_ge ha10 (R i)).trans (he ▸ hle))
    · intro i hi j hj he
      have hri := (rank_info h (mem_Icc.mp (mem_filter.mp hi).1).1).2
      have hrj := (rank_info h (mem_Icc.mp (mem_filter.mp hj).1).1).2
      rwa [he, hrj, eq_comm] at hri
  have hnat := hcount.trans ((card_union_le _ _).trans (Nat.add_le_add_left
    (card_biUnion_le (s := Icc 2 9) (t := A)) _))
  apply le_trans (Nat.cast_le (α := ℝ) |>.mpr hnat)
  rw [Nat.cast_add, Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_sum]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ _k ∈ Icc (2 : ℕ) 9, η * π (R n) := sum_le_sum hb
    _ = _ := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; norm_num

lemma exceptions (h : H1) (sieve : H2) (digits : H3) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (((Icc 1 n).filter (fun i => a i ≠ 10)).card : ℝ) < δ * n := by
  obtain ⟨S, hs, hv⟩ := prime_avoid sieve digits (δ / 64) (by positivity)
  have ht : Tendsto R atTop atTop :=
    tendsto_atTop_mono' atTop (show (fun i : ℕ => i) ≤ᶠ[atTop] R from
      (eventually_ge_atTop 1).mono fun _ hi => rank_ge h hi) tendsto_id
  obtain ⟨N, hN⟩ := exists_nat_gt ((S.sup id : ℕ) / (δ / 2) : ℝ)
  filter_upwards [ht.eventually hv, ht.eventually h, eventually_ge_atTop 1,
    eventually_ge_atTop N] with n hn hπ hn1 hn2
  have hcount := exception_bound h n S hs _ hn
  rw [(rank_info h hn1).2] at hπ
  have hπ' : (π (R n) : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast hπ
  have hsmall := (div_lt_iff₀ (half_pos hδ)).mp (hN.trans_le (Nat.cast_le.mpr hn2))
  linarith only [hcount, hsmall, mul_le_mul_of_nonneg_left hπ' hδ.le]


lemma deficit (n : ℕ) :
    0 ≤ 10 * (n : ℝ) - ∑ i ∈ Icc 1 n, (a i : ℝ) ∧
    10 * (n : ℝ) - ∑ i ∈ Icc 1 n, (a i : ℝ) ≤
      10 * (((Icc 1 n).filter (fun i => a i ≠ 10)).card : ℝ) := by
  have hc : 10 * (n : ℝ) = ∑ _i ∈ Icc 1 n, (10 : ℝ) := by
    rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
  rw [hc, ← sum_sub_distrib]
  constructor
  · refine sum_nonneg fun i hi => sub_nonneg.mpr ?_
    exact_mod_cast (min_info (mem_Icc.mp hi).1).2.2
  calc
    _ ≤ ∑ i ∈ Icc 1 n, (if a i ≠ 10 then (10 : ℝ) else 0) := by
      refine sum_le_sum fun i _ => ?_
      split
      · exact sub_le_self _ (by positivity)
      · rename_i hi
        simp [not_ne_iff.mp hi]
    _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

theorem limit_ten (h : H1) (sieve : H2) (digits : H3) :
    Tendsto (fun n : ℕ => (∑ i ∈ Icc 1 n, (a i : ℝ)) / n) atTop (nhds 10) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [exceptions h sieve digits (ε / 10) (by positivity),
    eventually_ge_atTop 1] with n hn hn1
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn1
  rw [Real.dist_eq, abs_sub_comm, sub_div' hn0.ne', abs_div,
    abs_of_pos hn0, abs_of_nonneg (deficit n).1, div_lt_iff₀ hn0]
  linarith only [hn, (deficit n).2]

theorem main : H1 → H2 → H3 → OMA.R_oeis_a235923_R1.H2 := by
  intro h sieve digits
  exact ⟨10, limit_ten h sieve digits⟩

end OMA.R_oeis_a235923_R1_H2_R1
