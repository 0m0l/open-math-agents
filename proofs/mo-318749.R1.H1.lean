import OMAReductions.R_mo_318749_R1
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries

/-!
The AP divergence, finite totient sieve and square-divisor estimates
below are reused from the OMA proof UntouchableNumber.chen_zhao_untouchable_lower_density
through largeSquareDivisors, itself partly adapted from Erdos 418.
The remaining argument propagates exact prime divisors at any fixed
iteration using simultaneous divisibility tests at p and p^2.
-/

open Filter Finset OMA.S_mo_318749
open scoped Topology BigOperators ArithmeticFunction.sigma

namespace OrbitSieve

open ArithmeticFunction.vonMangoldt in
private theorem primeReciprocalDiverges {q : ℕ} [NeZero q] {a : ZMod q}
    (ha : IsUnit a) :
    ¬ Summable (fun n : ℕ => if n.Prime ∧ (n : ZMod q) = a then (n : ℝ)⁻¹ else 0) := by
  intro hs
  let g (x : ℝ) (n : ℕ) := (x - 1) * (residueClass a n / (n : ℝ) ^ x)
  let b (n : ℕ) := (if n.Prime ∧ (n : ZMod q) = a then (n : ℝ)⁻¹ else 0) +
    (if n.Prime then 0 else residueClass a n) / (n : ℝ)
  have hb : Summable b := hs.add (summable_residueClass_non_primes_div a)
  have he : ∀ᶠ x : ℝ in 𝓝[>] (1 : ℝ), x ∈ Set.Ioc 1 2 := by
    exact Ioc_mem_nhdsGT (by norm_num)
  have hbound {x : ℝ} (hx : x ∈ Set.Ioc 1 2) (n : ℕ) : ‖g x n‖ ≤ b n := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [g, b]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hnp : (0 : ℝ) < n := by positivity
    have hx0 : 0 ≤ x - 1 := sub_nonneg.mpr hx.1.le
    have hg : 0 ≤ g x n := by
      exact mul_nonneg hx0 (div_nonneg (residueClass_nonneg a n) (by positivity))
    rw [Real.norm_of_nonneg hg]
    by_cases hpr : n.Prime
    · by_cases hna : (n : ZMod q) = a
      · have hlog : 0 ≤ (x - 1) * Real.log n := mul_nonneg hx0 (Real.log_nonneg hn1)
        have hExp := Real.add_one_le_exp ((x - 1) * Real.log n)
        have hd : 0 < (n : ℝ) ^ x := by positivity
        have hrpow : (n : ℝ) ^ x = (n : ℝ) * Real.exp ((x - 1) * Real.log n) := by
          calc
            _ = (n : ℝ) ^ (1 + (x - 1)) := by ring_nf
            _ = _ := by rw [Real.rpow_add hnp, Real.rpow_one,
              Real.rpow_def_of_pos hnp, mul_comm (Real.log n)]
        simp only [b, hpr, hna, and_self, if_true, zero_div, add_zero]
        dsimp only [g]
        have hres : residueClass a n = Real.log n := by
          simp [residueClass, hna, ArithmeticFunction.vonMangoldt_apply_prime hpr]
        rw [hres, ← mul_div_assoc, inv_eq_one_div, div_le_div_iff₀ hd hnp, hrpow]
        nlinarith
      · simp [g, b, hpr, hna]
    · simp only [b, hpr, false_and, if_false, zero_add]
      calc
        g x n ≤ residueClass a n / (n : ℝ) ^ x :=
          mul_le_of_le_one_left (div_nonneg (residueClass_nonneg a n) (by positivity))
            (by linarith [hx.2])
        _ ≤ residueClass a n / (n : ℝ) := by
          apply div_le_div_of_nonneg_left (residueClass_nonneg a n) hnp
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 hx.1.le
  have hpoint (n : ℕ) : Tendsto (g · n) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [g]
    have hc : Continuous (g · n) := by
      have hpow : Continuous (fun x : ℝ => (n : ℝ) ^ x) :=
        Real.continuous_const_rpow (by exact_mod_cast hn.ne')
      exact (continuous_id.sub continuous_const).mul
        (continuous_const.div hpow (fun _ => by positivity))
    simpa [g] using hc.continuousAt.tendsto.mono_left
      (show 𝓝[>] (1 : ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds)
  have ht : Tendsto (fun x => ∑' n, g x n) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence hb hpoint
      (he.mono fun x hx n => hbound hx n)
  obtain ⟨C, hC⟩ := LSeries_residueClass_lower_bound ha
  have hL : ∀ᶠ x : ℝ in 𝓝[>] (1 : ℝ),
      (q.totient : ℝ)⁻¹ - C * (x - 1) ≤ ∑' n, g x n := by
    filter_upwards [he] with x hx
    have hx' : 0 < x - 1 := sub_pos.mpr hx.1
    have hh := mul_le_mul_of_nonneg_left (hC hx) hx'.le
    rw [mul_sub, mul_div_cancel₀ _ hx'.ne', ← tsum_mul_left] at hh
    simpa only [g, mul_comm (x - 1) C] using hh
  have hlt : Tendsto (fun x : ℝ => (q.totient : ℝ)⁻¹ - C * (x - 1))
      (𝓝[>] (1 : ℝ)) (𝓝 ((q.totient : ℝ)⁻¹)) := by
    have hc : Continuous (fun x : ℝ => (q.totient : ℝ)⁻¹ - C * (x - 1)) := by fun_prop
    simpa using hc.continuousAt.tendsto.mono_left
      (show 𝓝[>] (1 : ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds)
  have hbad := le_of_tendsto_of_tendsto hlt ht hL
  have hpos : (0 : ℝ) < q.totient := by exact_mod_cast q.totient.pos_of_neZero
  exact (not_lt_of_ge hbad) (inv_pos.mpr hpos)

private theorem totientReal (n : ℕ) :
    (n.totient : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
  have h := congrArg (fun r : ℚ => (r : ℝ)) (Nat.totient_eq_mul_prod_factors n)
  push_cast at h
  exact h

-- A finite set of primes outside any prescribed set can have arbitrarily small
-- product of the factors 1 - 1/p, by divergence of the prime reciprocal sum.
private theorem smallTotient {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a)
    (excluded : Finset ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ v : ℕ, 0 < v ∧ (∀ p ∈ v.primeFactors, (p : ZMod q) = a ∧ p ∉ excluded) ∧
      (v.totient : ℝ) < c * v := by
  classical
  let primeRecip (p : ℕ) : ℝ := if p.Prime ∧ (p : ZMod q) = a then (p : ℝ)⁻¹ else 0
  let remaining (p : ℕ) : ℝ := if p.Prime ∧ (p : ZMod q) = a ∧ p ∉ excluded then (p : ℝ)⁻¹ else 0
  let discarded (p : ℕ) : ℝ := if p ∈ excluded then primeRecip p else 0
  have hdiscard : Summable discarded :=
    summable_of_ne_finset_zero (s := excluded) fun p hp => by simp [discarded, hp]
  have hnot : ¬ Summable remaining := by
    intro h
    apply primeReciprocalDiverges ha
    convert h.add hdiscard using 1
    funext p
    by_cases hpr : p.Prime <;> by_cases hp : p ∈ excluded <;>
      by_cases hpa : (p : ZMod q) = a <;> simp [remaining, discarded, primeRecip, hpr, hp, hpa]
  obtain ⟨s, hs⟩ : ∃ s : Finset ℕ, -Real.log c < ∑ p ∈ s, remaining p := by
    by_contra! h
    exact hnot (summable_of_sum_le (fun p => by
      dsimp [remaining]
      split <;> positivity) h)
  let primes := s.filter fun (p : ℕ) => p.Prime ∧ (p : ZMod q) = a ∧ p ∉ excluded
  have hprime (p : ℕ) (hp : p ∈ primes) : p.Prime := (mem_filter.mp hp).2.1
  have hsum : -Real.log c < ∑ p ∈ primes, (p : ℝ)⁻¹ := by
    simpa only [primes, sum_filter, remaining] using hs
  let q := ∏ p ∈ primes, p
  have hq : 0 < q := prod_pos (fun p hp => (hprime p hp).pos)
  have hqf : q.primeFactors = primes := Nat.primeFactors_prod hprime
  refine ⟨q, hq, ?_, ?_⟩
  · rw [hqf]
    exact fun p hp => (mem_filter.mp hp).2.2
  · have bound : ∏ p ∈ primes, (1 - (p : ℝ)⁻¹) < c := by
      calc
        _ ≤ ∏ p ∈ primes, Real.exp (-(p : ℝ)⁻¹) := by
          apply Finset.prod_le_prod
          · intro p hp
            have hp' : (1 : ℝ) ≤ p := by exact_mod_cast (hprime p hp).one_lt.le
            exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hp')
          · intro p hp
            simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(p : ℝ)⁻¹)
        _ = Real.exp (-(∑ p ∈ primes, (p : ℝ)⁻¹)) := by
          rw [← Real.exp_sum, Finset.sum_neg_distrib]
        _ < c := by
          rw [← Real.exp_log hc]
          exact Real.exp_lt_exp.mpr (by linarith)
    rw [totientReal, hqf, mul_comm c]
    exact mul_lt_mul_of_pos_left bound (by exact_mod_cast hq)

private def coprimeUpTo (q x : ℕ) : Finset ℕ :=
  (Icc 1 x).filter fun n => q.Coprime n

private theorem cardCoprimeUpTo {q : ℕ} (hq : 0 < q) (x : ℕ) :
    (coprimeUpTo q x).card ≤ (x / q + 1) * q.totient := by
  let residues := (range q).filter fun r => q.Coprime r
  have hres : residues.card = q.totient := (Nat.totient_eq_card_coprime q).symm
  rw [← hres, ← card_range (x / q + 1), ← card_product]
  apply card_le_card_of_injOn (fun n => (n / q, n % q))
  · intro n hn
    have hn' := mem_filter.mp (show n ∈ coprimeUpTo q x from hn)
    have hx : n ≤ x := (mem_Icc.mp hn'.1).2
    have hr : q.Coprime (n % q) := by
      change q.gcd (n % q) = 1
      rw [Nat.gcd_comm q (n % q), ← Nat.gcd_rec q n]
      exact hn'.2
    exact mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hx)),
       mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq), hr⟩⟩
  · intro a ha b hb e
    have e₁ := congrArg Prod.fst e
    have e₂ := congrArg Prod.snd e
    change a / q = b / q at e₁
    change a % q = b % q at e₂
    simpa only [Nat.mod_add_div] using congrArg₂ (fun d r => r + q * d) e₁ e₂

private theorem eventuallyCoprime {q : ℕ} (hq : 0 < q) {c : ℝ} (hc : 0 < c)
    (ht : (q.totient : ℝ) ≤ (c / 2) * q) :
    ∀ᶠ x : ℕ in atTop, ((coprimeUpTo q x).card : ℝ) ≤ c * x := by
  filter_upwards [eventually_ge_atTop q] with x hx
  have hbound : (x / q + 1) * q ≤ 2 * x := by
    rw [add_mul, one_mul, two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self x q) hx
  calc
    _ ≤ ((x / q + 1 : ℕ) : ℝ) * (q.totient : ℝ) := by
      exact_mod_cast cardCoprimeUpTo hq x
    _ ≤ ((x / q + 1 : ℕ) : ℝ) * ((c / 2) * q) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ = (c / 2) * (((x / q + 1 : ℕ) : ℝ) * q) := by ring
    _ ≤ (c / 2) * (2 * x) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hbound) (by positivity)
    _ = c * x := by ring

private theorem commonPrime {q n : ℕ} (hq : q ≠ 0) (hn : n ≠ 0) (h : ¬ q.Coprime n) :
    ∃ p ∈ q.primeFactors, p ∈ n.primeFactors := by
  obtain ⟨p, hp, hpq, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpq, hq⟩, Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩⟩

private theorem cardMultiples {d : ℕ} (hd : 0 < d) (x : ℕ) :
    ((Icc 1 x).filter fun n => d ∣ n).card ≤ x / d := by
  have hquot : (Icc 1 (x / d)).card = x / d := by simp [Nat.card_Icc]
  rw [← hquot]
  apply card_le_card_of_injOn (fun n => n / d)
  · intro n hn
    obtain ⟨hnI, hnD⟩ := mem_filter.mp (show n ∈ (Icc 1 x).filter (fun j => d ∣ j) from hn)
    have hnP : 0 < n := (mem_Icc.mp hnI).1
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hnP hnD) hd,
      Nat.div_le_div_right (mem_Icc.mp hnI).2⟩
  · intro a ha b hb h
    have haD := (mem_filter.mp (show a ∈ (Icc 1 x).filter (fun j => d ∣ j) from ha)).2
    have hbD := (mem_filter.mp (show b ∈ (Icc 1 x).filter (fun j => d ∣ j) from hb)).2
    simpa only [Nat.div_mul_cancel haD, Nat.div_mul_cancel hbD] using congrArg (· * d) h

open scoped ArithmeticFunction.sigma

private def squareMultiple (P x : ℕ) : Finset ℕ :=
  (Icc 1 x).filter fun n => ∃ p ∈ Icc P x, p ^ 2 ∣ n

-- A tail of the convergent p-series bounds the frequency of large square divisors.
private theorem largeSquareDivisors {c : ℝ} (hc : 0 < c) :
    ∃ P : ℕ, 3 ≤ P ∧ ∀ x : ℕ, ((squareMultiple P x).card : ℝ) ≤ c * x := by
  classical
  let f : ℕ → ℝ := fun p => 1 / (p : ℝ) ^ 2
  have hf : Summable f := Real.summable_one_div_nat_pow.mpr (by decide)
  have htail : Tendsto (fun P : ℕ => ∑' i : ℕ, f (i + P)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := ∑' i, f i)).sub hf.hasSum.tendsto_sum_nat
    rw [sub_self] at h
    refine h.congr fun P => ?_
    linarith [hf.sum_add_tsum_nat_add P]
  obtain ⟨P, hP, hsmall⟩ := ((eventually_ge_atTop 3).and (htail.eventually_lt_const hc)).exists
  refine ⟨P, hP, fun x => ?_⟩
  let T := fun i : ℕ => (Icc 1 x).filter fun n => (i + P) ^ 2 ∣ n
  have hincl : squareMultiple P x ⊆ (range (x + 1)).biUnion T := by
    intro n hn
    obtain ⟨hn, p, hp, hd⟩ := mem_filter.mp hn
    obtain ⟨hp₁, hp₂⟩ := mem_Icc.mp hp
    refine mem_biUnion.mpr ⟨p - P, mem_range.mpr (by omega), mem_filter.mpr ⟨hn, ?_⟩⟩
    simpa only [Nat.sub_add_cancel hp₁] using hd
  have hcard : (squareMultiple P x).card ≤ ∑ i ∈ range (x + 1), (T i).card :=
    (card_le_card hincl).trans card_biUnion_le
  have hterm (i : ℕ) : ((T i).card : ℝ) ≤ (x : ℝ) * f (i + P) := by
    have hm : 0 < (i + P) ^ 2 := by positivity
    have hd : ((T i).card : ℝ) ≤ ((x / ((i + P) ^ 2) : ℕ) : ℝ) := by
      exact_mod_cast cardMultiples hm x
    refine hd.trans ?_
    dsimp [f]
    rw [mul_one_div]
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast Nat.div_mul_le_self x ((i + P) ^ 2)
  calc
    _ ≤ ∑ i ∈ range (x + 1), ((T i).card : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ i ∈ range (x + 1), (x : ℝ) * f (i + P) := sum_le_sum fun i _ => hterm i
    _ = (x : ℝ) * (∑ i ∈ range (x + 1), f (i + P)) := by rw [mul_sum]
    _ ≤ (x : ℝ) * (∑' i : ℕ, f (i + P)) := by
      apply mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (summable_nat_add_iff P).2 hf |>.sum_le_tsum _ (fun _ _ => by positivity)
    _ ≤ c * x := by rw [mul_comm c]; gcongr


private def Typical (P : ℕ → Prop) : Prop := by
  classical
  exact ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    (((Icc 1 X).filter (fun n => ¬ P n)).card : ℝ) ≤ ε * X

private theorem typ_iff (P : ℕ → Prop) [DecidablePred P] :
    Typical P ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    (((Icc 1 X).filter (fun n => ¬ P n)).card : ℝ) ≤ ε * X := by
  unfold Typical
  have eq : ∀ X : ℕ, @Finset.filter ℕ (fun n => ¬ P n)
      (fun n => @instDecidableNot (P n) (Classical.propDecidable _)) (Icc 1 X) =
      (Icc 1 X).filter (fun n => ¬ P n) := by
    intro X
    ext
    simp
  simp only [eq]

private theorem typ_mono {P Q : ℕ → Prop} (h : Typical P)
    (g : ∀ n, P n → Q n) : Typical Q := by
  classical
  intro c hc
  filter_upwards [h c hc] with X hx
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hx
  intro n hn
  obtain ⟨hi,hq⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hi,mt (g n) hq⟩

private theorem typ_and {P Q : ℕ → Prop} (h : Typical P)
    (k : Typical Q) : Typical (fun n => P n ∧ Q n) := by
  classical
  rw [typ_iff]
  intro c hc
  filter_upwards [h _ (half_pos hc),k _ (half_pos hc)] with X hx hy
  have sub : (Icc 1 X).filter (fun n => ¬ (P n ∧ Q n)) ⊆
      (Icc 1 X).filter (fun n => ¬ P n) ∪ (Icc 1 X).filter (fun n => ¬ Q n) := by
    intro n hn
    simp only [mem_union,mem_filter] at *
    tauto
  have l := (card_le_card sub).trans (card_union_le _ _)
  have f := Nat.cast_le (α := ℝ) |>.mpr l
  rw [Nat.cast_add] at f
  exact f.trans ((add_le_add hx hy).trans (show _ ≤ c * X by linarith only))

private theorem typ_all (s : Finset ℕ) (P : ℕ → ℕ → Prop)
    (h : ∀ r ∈ s, Typical (P r)) : Typical (fun n => ∀ r ∈ s, P r n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro c hc
    filter_upwards with X
    simp
    positivity
  | @insert a s _ ih =>
    refine typ_mono (typ_and (h a (mem_insert_self _ _))
      (ih fun r hr => h r (mem_insert_of_mem hr))) ?_
    intro n hn
    simpa using hn

private theorem witness {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a)
    (F : ℕ → ℕ) (stable : ∀ d : ℕ, 0 < d → Typical fun n => d ∣ F n ↔ d ∣ n) :
    Typical (fun n => ∃ p : ℕ, p.Prime ∧ (p : ZMod q) = a ∧ p ∣ F n ∧ ¬ p^2 ∣ F n) := by
  classical
  intro c hc
  obtain ⟨P, _, hsq⟩ := largeSquareDivisors (half_pos hc)
  obtain ⟨v,hv,hprimes,htot⟩ := smallTotient ha (range P) (half_pos (half_pos (half_pos hc)))
  let R (p n : ℕ) := (p ∣ F n ↔ p ∣ n) ∧ (p^2 ∣ F n ↔ p^2 ∣ n)
  have good := typ_all v.primeFactors R (fun p hp => by
    have pos := (Nat.prime_of_mem_primeFactors hp).pos
    exact typ_and (stable p pos) (stable (p^2) (by positivity)))
  rw [typ_iff] at good
  filter_upwards [eventuallyCoprime hv (half_pos (half_pos hc)) htot.le,
    good _ (half_pos (half_pos hc))] with x hcop hg
  have sub : (Icc 1 x).filter (fun n => ¬ ∃ p : ℕ,
      p.Prime ∧ (p : ZMod q) = a ∧ p ∣ F n ∧ ¬ p^2 ∣ F n) ⊆
      coprimeUpTo v x ∪ squareMultiple P x ∪
      (Icc 1 x).filter (fun n => ¬ ∀ p ∈ v.primeFactors, R p n) := by
    intro n hn
    obtain ⟨hi,hno⟩ := mem_filter.mp hn
    by_cases h : ∀ p ∈ v.primeFactors, R p n
    · apply mem_union_left
      by_cases hcv : v.Coprime n
      · exact mem_union_left _ (mem_filter.mpr ⟨hi,hcv⟩)
      have hn0 : 0 < n := (mem_Icc.mp hi).1
      obtain ⟨p,hpv,hpn⟩ := commonPrime hv.ne' hn0.ne' hcv
      have hp := Nat.prime_of_mem_primeFactors hpn
      have hpd := Nat.dvd_of_mem_primeFactors hpn
      have hpP : P ≤ p := Nat.le_of_not_gt fun lt => (hprimes p hpv).2 (mem_range.mpr lt)
      by_cases hps : p^2 ∣ n
      · exact mem_union_right _ (mem_filter.mpr
          ⟨hi,p,mem_Icc.mpr ⟨hpP,(Nat.le_of_dvd hn0 hpd).trans (mem_Icc.mp hi).2⟩,hps⟩)
      exact False.elim (hno ⟨p,hp,(hprimes p hpv).1,(h p hpv).1.mpr hpd,
        mt (h p hpv).2.mp hps⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hi,h⟩)
  have l := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have f := Nat.cast_le (α := ℝ) |>.mpr l
  simp only [Nat.cast_add] at f
  exact f.trans ((add_le_add (add_le_add hcop (hsq x)) hg).trans (show _ ≤ c * x by linarith only))

private theorem shifted (F : ℕ → ℕ)
    (stable : ∀ d : ℕ, 0 < d → Typical fun n => d ∣ F n ↔ d ∣ n)
    (q : ℕ) (hq : 0 < q) :
    Typical (fun n => q ∣ (F n).totient ∧ q ∣ σ 1 (F n)) := by
  let _ : NeZero q := ⟨hq.ne'⟩
  apply typ_mono (typ_and (witness (show IsUnit (1 : ZMod q) from isUnit_one) F stable)
    (witness (show IsUnit (-1 : ZMod q) from isUnit_one.neg) F stable))
  rintro n ⟨⟨p,hp,e,pd,_⟩,⟨r,hr,er,rd,rs⟩⟩
  constructor
  · have eq := (ZMod.natCast_eq_natCast_iff p 1 q).mp (by simpa using e)
    refine dvd_trans ?_ (Nat.totient_dvd_of_dvd pd)
    rw [Nat.totient_prime hp]
    exact (Nat.modEq_iff_dvd' hp.one_lt.le).mp eq.symm
  have hn : F n ≠ 0 := by
    intro eq
    exact rs (eq.symm ▸ dvd_zero _)
  have he : (F n).factorization r = 1 := by
    have hlo := (hr.dvd_iff_one_le_factorization hn).mp rd
    have hhi := mt (hr.pow_dvd_iff_le_factorization hn).mpr rs
    omega
  have hqr : q ∣ r + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [er, neg_add_cancel]
  have hrf := Nat.mem_primeFactors.mpr ⟨hr,rd,hn⟩
  rw [ArithmeticFunction.isMultiplicative_sigma.multiplicative_factorization _ hn]
  apply dvd_trans _ (dvd_prod_of_mem (fun s => σ 1 (s ^ (F n).factorization s)) hrf)
  rw [he, ArithmeticFunction.sigma_one_apply_prime_pow hr]
  simpa [sum_range_succ, add_comm] using hqr

private theorem stableAt (j : ℕ) :
    ∀ d : ℕ, 0 < d → Typical fun n => d ∣ step^[j] n ↔ d ∣ n := by
  classical
  induction j with
  | zero =>
    intro d hd c hc
    filter_upwards with X
    simp
    positivity
  | succ j ih =>
    intro d hd
    apply typ_mono (typ_and (ih d hd) (shifted _ ih d hd))
    rintro n ⟨he,ht,hs⟩
    rw [Function.iterate_succ_apply',step]
    have le : ∀ m : ℕ, m ≤ m.totient + σ 1 m := by
      intro m
      apply le_trans _ (Nat.le_add_left _ _)
      rw [ArithmeticFunction.sigma_one_apply]
      exact (Nat.sum_totient m).symm.le.trans (sum_le_sum fun d _ => Nat.totient_le d)
    exact (Nat.dvd_sub_iff_right (le _) (dvd_add ht hs)).trans he

end OrbitSieve

open OrbitSieve

theorem OMA.solution : OMA.R_mo_318749_R1.H1 := by
  intro j q hq c hc
  have hh := shifted _ (stableAt j) q hq
  rw [typ_iff] at hh
  filter_upwards [hh c hc] with X hx
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hx
  intro n hn
  obtain ⟨hi,h⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hi,fun hh => h hh.2⟩
