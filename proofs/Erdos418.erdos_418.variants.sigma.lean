import FormalConjectures.ErdosProblems.«418»
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.PSeries

open Filter Finset
open scoped BigOperators Topology ArithmeticFunction.sigma

private lemma smallTot (ex : Finset ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ q : ℕ, 0 < q ∧ (∀ p ∈ q.primeFactors, p ∉ ex) ∧ (q.totient : ℝ) < c * q := by
  classical
  let rem (p : ℕ) : ℝ := if p.Prime ∧ p ∉ ex then (p : ℝ)⁻¹ else 0
  have hnot : ¬Summable rem := fun h => not_summable_one_div_on_primes <| by
    convert h.add (summable_of_ne_finset_zero (s := ex) (f := fun p => if p ∈ ex ∧ p.Prime then (p : ℝ)⁻¹ else 0)
      fun p hp => by simp [hp]) using 1
    funext p; by_cases hpr : p.Prime <;> by_cases hp : p ∈ ex <;> simp [rem, Set.indicator, hpr, hp, one_div]
  obtain ⟨s, hs⟩ : ∃ s : Finset ℕ, -Real.log c < ∑ p ∈ s, rem p := by
    by_contra! h; exact hnot (summable_of_sum_le (fun p => by dsimp [rem]; split <;> positivity) h)
  let P := s.filter fun p => p.Prime ∧ p ∉ ex
  have hpr : ∀ p ∈ P, p.Prime := fun p hp => (mem_filter.mp hp).2.1
  have hsum : -Real.log c < ∑ p ∈ P, (p : ℝ)⁻¹ := by simpa only [P, sum_filter, rem] using hs
  let q := ∏ p ∈ P, p
  have hq : 0 < q := prod_pos fun p hp => (hpr p hp).pos
  have hqf : q.primeFactors = P := Nat.primeFactors_prod hpr
  refine ⟨q, hq, fun p hp => (mem_filter.mp (hqf ▸ hp)).2.2, ?_⟩
  have hbd : ∏ p ∈ P, (1 - (p : ℝ)⁻¹) < c :=
    calc _ ≤ ∏ p ∈ P, Real.exp (-(p : ℝ)⁻¹) := prod_le_prod
          (fun p hp => sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast (hpr p hp).one_lt.le)))
          (fun p _ => by simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(p : ℝ)⁻¹))
      _ = Real.exp (-(∑ p ∈ P, (p : ℝ)⁻¹)) := by rw [← Real.exp_sum, sum_neg_distrib]
      _ < c := by rw [← Real.exp_log hc]; exact Real.exp_lt_exp.mpr (by linarith)
  have htr : (q.totient : ℝ) = q * ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := congrArg (fun r : ℚ => (r : ℝ)) (Nat.totient_eq_mul_prod_factors q); push_cast at h; exact h
  rw [htr, hqf, mul_comm c]; exact mul_lt_mul_of_pos_left hbd (by exact_mod_cast hq)

private def copUp (q x : ℕ) := (Icc 1 x).filter q.Coprime

private lemma evCop {q : ℕ} (hq : 0 < q) {c : ℝ} (hc : 0 < c) (ht : (q.totient : ℝ) ≤ (c / 2) * q) :
    ∀ᶠ x : ℕ in atTop, ((copUp q x).card : ℝ) ≤ c * x := by
  filter_upwards [eventually_ge_atTop q] with x hx
  have hcard : (copUp q x).card ≤ (x / q + 1) * q.totient := by
    rw [Nat.totient_eq_card_coprime, ← card_range (x / q + 1), ← card_product]
    refine card_le_card_of_injOn (fun n => (n / q, n % q)) (fun n hn => ?_) (fun a _ b _ e => ?_)
    · obtain ⟨hI, hC⟩ := mem_filter.mp (show n ∈ copUp q x from hn)
      refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp hI).2)),
        mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq), ?_⟩⟩
      change q.gcd (n % q) = 1; rwa [Nat.gcd_comm, ← Nat.gcd_rec]
    · simpa only [Nat.mod_add_div] using congrArg (fun z : ℕ × ℕ => z.2 + q * z.1) e
  have hbd : (x / q + 1) * q ≤ 2 * x := by
    rw [add_mul, one_mul, two_mul]; exact Nat.add_le_add (Nat.div_mul_le_self x q) hx
  calc ((copUp q x).card : ℝ) ≤ ((x / q + 1 : ℕ) : ℝ) * q.totient := by exact_mod_cast hcard
    _ ≤ ((x / q + 1 : ℕ) : ℝ) * ((c / 2) * q) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = (c / 2) * (((x / q + 1 : ℕ) : ℝ) * q) := by ring
    _ ≤ (c / 2) * (2 * x) := mul_le_mul_of_nonneg_left (by exact_mod_cast hbd) (by positivity)
    _ = c * x := by ring

private def fewPF (k : ℕ) (ex : Finset ℕ) (x : ℕ) := (Icc 1 x).filter fun n => (n.primeFactors \ ex).card ≤ k

private lemma evFewPF (k : ℕ) (ex : Finset ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℕ in atTop, ((fewPF k ex x).card : ℝ) ≤ c * x := by
  induction k generalizing ex c with
  | zero =>
    obtain ⟨q, hq, hdis, ht⟩ := smallTot ex (half_pos hc)
    filter_upwards [evCop hq hc ht.le] with x hx
    refine le_trans (Nat.cast_le.mpr (card_le_card fun n hn => ?_)) hx
    obtain ⟨hI, h0⟩ := mem_filter.mp (show n ∈ fewPF 0 ex x from hn)
    have hn0 : n ≠ 0 := by have := (mem_Icc.mp hI).1; omega
    refine mem_filter.mpr ⟨hI, ?_⟩
    by_contra hcop
    obtain ⟨p, hp, hpq, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
    have : 0 < (n.primeFactors \ ex).card := card_pos.mpr ⟨p, mem_sdiff.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩, hdis p (Nat.mem_primeFactors.mpr ⟨hp, hpq, hq.ne'⟩)⟩⟩
    omega
  | succ k ih =>
    obtain ⟨q, hq, hdis, ht⟩ := smallTot ex (half_pos (half_pos hc))
    filter_upwards [evCop hq (half_pos hc) ht.le, ih (ex ∪ q.primeFactors) (half_pos hc)] with x hcop hfew
    have hsub : fewPF (k + 1) ex x ⊆ copUp q x ∪ fewPF k (ex ∪ q.primeFactors) x := fun n hn => by
      obtain ⟨hI, hk⟩ := mem_filter.mp (show n ∈ fewPF (k + 1) ex x from hn)
      by_cases h : q.Coprime n
      · exact mem_union_left _ (mem_filter.mpr ⟨hI, h⟩)
      · have hn0 : n ≠ 0 := by have := (mem_Icc.mp hI).1; omega
        obtain ⟨p, hp, hpq, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
        have hpq' := Nat.mem_primeFactors.mpr ⟨hp, hpq, hq.ne'⟩
        have hlt : (n.primeFactors \ (ex ∪ q.primeFactors)).card < (n.primeFactors \ ex).card :=
          card_lt_card <| Finset.ssubset_iff_subset_ne.mpr
            ⟨fun a ha => by rcases mem_sdiff.mp ha with ⟨h1, h2⟩; exact mem_sdiff.mpr ⟨h1, fun h3 => h2 (mem_union_left _ h3)⟩,
             fun heq => (mem_sdiff.mp (heq.symm ▸ mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩, hdis p hpq'⟩)).2
               (mem_union_right _ hpq')⟩
        exact mem_union_right _ (mem_filter.mpr ⟨hI, by omega⟩)
    have hcard : ((fewPF (k + 1) ex x).card : ℝ) ≤ (copUp q x).card + (fewPF k (ex ∪ q.primeFactors) x).card := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    linarith

private def sqMult (P x : ℕ) := (Icc 1 x).filter fun n => ∃ p ∈ Icc P x, p ^ 2 ∣ n

private lemma largeSqDiv {c : ℝ} (hc : 0 < c) :
    ∃ P ≥ 3, ∀ x : ℕ, ((sqMult P x).card : ℝ) ≤ c * x := by
  classical
  let f : ℕ → ℝ := fun p => 1 / (p : ℝ) ^ 2
  have hf : Summable f := Real.summable_one_div_nat_pow.mpr (by decide)
  have htail : Tendsto (fun P => ∑' i, f (i + P)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := ∑' i, f i)).sub hf.hasSum.tendsto_sum_nat
    rw [sub_self] at h; exact h.congr fun P => by linarith [hf.sum_add_tsum_nat_add P]
  obtain ⟨P, hP, hsmall⟩ := ((eventually_ge_atTop 3).and (htail.eventually_lt_const hc)).exists
  refine ⟨P, hP, fun x => ?_⟩
  let T (i : ℕ) := (Icc 1 x).filter fun n => (i + P) ^ 2 ∣ n
  have hincl : sqMult P x ⊆ (range (x + 1)).biUnion T := fun n hn => by
    obtain ⟨hn, p, hp, hd⟩ := mem_filter.mp hn
    obtain ⟨hp1, hp2⟩ := mem_Icc.mp hp
    exact mem_biUnion.mpr ⟨p - P, mem_range.mpr (by omega), mem_filter.mpr ⟨hn, by simpa only [Nat.sub_add_cancel hp1] using hd⟩⟩
  have hterm (i : ℕ) : ((T i).card : ℝ) ≤ (x : ℝ) * f (i + P) := by
    let d := (i + P) ^ 2
    have hd0 : 0 < d := by positivity
    have hcm : (T i).card ≤ x / d := by
      have hq : (Icc 1 (x / d)).card = x / d := by simp [Nat.card_Icc]
      rw [← hq]
      refine card_le_card_of_injOn (· / d) (fun n hn => ?_) (fun a ha b hb h => ?_)
      · obtain ⟨hI, hD⟩ := mem_filter.mp (show n ∈ T i from hn)
        exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hI).1 hD) hd0, Nat.div_le_div_right (mem_Icc.mp hI).2⟩
      · have haD : d ∣ a := (mem_filter.mp (show a ∈ T i from ha)).2
        have hbD : d ∣ b := (mem_filter.mp (show b ∈ T i from hb)).2
        simpa only [Nat.div_mul_cancel haD, Nat.div_mul_cancel hbD] using congrArg (· * d) h
    refine (show ((T i).card : ℝ) ≤ ((x / d : ℕ) : ℝ) by exact_mod_cast hcm).trans ?_
    dsimp [f, d]; rw [mul_one_div, le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self x ((i + P) ^ 2)
  calc ((sqMult P x).card : ℝ) ≤ ∑ i ∈ range (x + 1), ((T i).card : ℝ) := by
        exact_mod_cast (card_le_card hincl).trans card_biUnion_le
    _ ≤ ∑ i ∈ range (x + 1), (x : ℝ) * f (i + P) := sum_le_sum fun i _ => hterm i
    _ = (x : ℝ) * ∑ i ∈ range (x + 1), f (i + P) := by rw [mul_sum]
    _ ≤ (x : ℝ) * ∑' i, f (i + P) := mul_le_mul_of_nonneg_left
        ((summable_nat_add_iff P).2 hf |>.sum_le_tsum _ fun _ _ => by positivity) (by positivity)
    _ ≤ c * x := by rw [mul_comm c]; gcongr

private def badSig (x : ℕ) := (Icc 1 x).filter fun n => ¬16 ∣ σ 1 n

private lemma evBadSig {c : ℝ} (hc : 0 < c) : ∀ᶠ x : ℕ in atTop, ((badSig x).card : ℝ) ≤ c * x := by
  obtain ⟨P, hP, hsq⟩ := largeSqDiv (half_pos hc)
  filter_upwards [evFewPF 3 (range P) (half_pos hc)] with x hfew
  have hsub : badSig x ⊆ fewPF 3 (range P) x ∪ sqMult P x := fun n hn => by
    obtain ⟨hI, hS⟩ := mem_filter.mp hn
    have hn0 : 0 < n := (mem_Icc.mp hI).1
    by_cases hm : (n.primeFactors \ range P).card ≤ 3
    · exact mem_union_left _ (mem_filter.mpr ⟨hI, hm⟩)
    by_cases hs : n ∈ sqMult P x
    · exact mem_union_right _ hs
    exfalso; apply hS
    let s := n.primeFactors \ range P
    rw [ArithmeticFunction.isMultiplicative_sigma.multiplicative_factorization _ hn0.ne']
    have hfac (p : ℕ) (hp : p ∈ s) : 2 ∣ σ 1 (p ^ n.factorization p) := by
      have hp' := (mem_sdiff.mp hp).1
      have hpr := Nat.prime_of_mem_primeFactors hp'
      have h1 := (hpr.dvd_iff_one_le_factorization hn0.ne').mp (Nat.dvd_of_mem_primeFactors hp')
      have hge := Nat.le_of_not_gt fun hlt => (mem_sdiff.mp hp).2 (mem_range.mpr hlt)
      have h2 : ¬2 ≤ n.factorization p := fun hh => hs <| mem_filter.mpr ⟨hI, p,
        mem_Icc.mpr ⟨hge, (Nat.le_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp')).trans (mem_Icc.mp hI).2⟩,
        (hpr.pow_dvd_iff_le_factorization hn0.ne').mpr hh⟩
      rw [show n.factorization p = 1 by omega, ArithmeticFunction.sigma_one_apply_prime_pow hpr]
      norm_num [sum_range_succ]
      exact even_iff_two_dvd.mp ((show Odd 1 by decide).add_odd (hpr.odd_of_ne_two (by omega)))
    have hd : 2 ^ s.card ∣ ∏ p ∈ s, σ 1 (p ^ n.factorization p) := by
      rw [← prod_const]; exact prod_dvd_prod_of_dvd _ _ hfac
    exact (Nat.pow_dvd_pow 2 (by dsimp [s]; omega : 4 ≤ s.card)).trans (hd.trans (prod_dvd_prod_of_subset _ _ _ sdiff_subset))
  have hcard : ((badSig x).card : ℝ) ≤ (fewPF 3 (range P) x).card + (sqMult P x).card := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  linarith [hsq x]

private def aliq (n : ℕ) := ∑ d ∈ n.properDivisors, d

private lemma scaleAliq (k t : ℕ) (ht : 0 < t) : t * aliq k ≤ aliq (k * t) := by
  have hs : k.properDivisors.image (· * t) ⊆ (k * t).properDivisors := fun d hd => by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hd
    obtain ⟨had, hal⟩ := Nat.mem_properDivisors.mp ha
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_right had t, Nat.mul_lt_mul_of_pos_right hal ht⟩
  calc t * aliq k = ∑ d ∈ k.properDivisors.image (· * t), d := by
        rw [sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right ht h), aliq, mul_sum]
        exact sum_congr rfl fun i _ => Nat.mul_comm t i
    _ ≤ aliq (k * t) := sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => Nat.zero_le _

private lemma oddPreSq {n : ℕ} (hn : Odd n) (hs : 2 ∣ aliq n) : ∃ r, n = r ^ 2 := by
  have hsig : Odd (σ 1 n) := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    exact (even_iff_two_dvd.mpr hs).add_odd hn
  have hn0 : n ≠ 0 := by rintro rfl; norm_num at hn
  refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
  rw [← prod_pow]
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn0]
  refine prod_congr rfl fun p hp => ?_
  rw [← pow_mul]; congr 1
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hodd := hpr.odd_of_ne_two fun e => hn.not_two_dvd_nat (e ▸ Nat.dvd_of_mem_primeFactors hp)
  have hf : σ 1 (p ^ n.factorization p) ∣ σ 1 n := by
    rw [ArithmeticFunction.isMultiplicative_sigma.multiplicative_factorization _ hn0]
    exact dvd_prod_of_mem (fun q => σ 1 (q ^ n.factorization q)) hp
  have hos : Odd (σ 1 (p ^ n.factorization p)) :=
    Nat.not_even_iff_odd.mp fun he => hsig.not_two_dvd_nat (he.two_dvd.trans hf)
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hpr, odd_sum_iff_odd_card_odd,
    filter_true_of_mem fun _ _ => hodd.pow, card_range] at hos
  have := Nat.odd_iff.mp hos; omega

private lemma compSqAliq {k r : ℕ} (hk : 2 ≤ k) (hr : k * k ≤ r) (hnp : ¬r.Prime) :
    k * r ≤ aliq (r ^ 2) := by
  have hr2 : 2 ≤ r := (hk.trans (Nat.le_mul_of_pos_right _ (by omega))).trans hr
  obtain ⟨a, ⟨b, hb⟩, ha2, hal⟩ := Nat.exists_dvd_of_not_prime2 hr2 hnp
  have hb2 : 2 ≤ b := by by_contra! hh; interval_cases b <;> simp_all
  let d := max a b
  have hd : d ∣ r := by
    rcases le_total a b with h | h
    · rw [show d = b from max_eq_right h, hb, mul_comm]; exact dvd_mul_right _ _
    · rw [show d = a from max_eq_left h, hb]; exact dvd_mul_right _ _
  have hdr : d < r := max_lt hal (by rw [hb, mul_comm]; exact lt_mul_of_one_lt_right (by omega) (by omega))
  have hkd : k ≤ d := by
    by_contra! hh
    have := Nat.mul_lt_mul_of_lt_of_lt (lt_of_le_of_lt (le_max_left ..) hh) (lt_of_le_of_lt (le_max_right ..) hh)
    omega
  have hmem : d * r ∈ (r ^ 2).properDivisors := by
    rw [pow_two]; exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_right hd r, Nat.mul_lt_mul_of_pos_right hdr (by omega)⟩
  exact (Nat.mul_le_mul_right r hkd).trans (single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hmem)

private lemma cardNot3 (x : ℕ) : ((Icc 1 x).filter fun n => ¬3 ∣ n).card ≤ 2 * (x / 3 + 1) := by
  have hcard : ((range (x / 3 + 1)) ×ˢ ({1, 2} : Finset ℕ)).card = 2 * (x / 3 + 1) := by simp [mul_comm]
  rw [← hcard]
  refine card_le_card_of_injOn (fun n => (n / 3, n % 3)) (fun n hn => ?_) (fun a _ b _ h => ?_)
  · obtain ⟨hi, hd⟩ := mem_filter.mp hn
    have := Nat.mod_lt n (by decide : 0 < 3)
    have := Nat.dvd_iff_mod_eq_zero.not.mp hd
    refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp hi).2)), ?_⟩
    simp only [mem_insert, mem_singleton]; omega
  · simpa only [Nat.mod_add_div] using congrArg (fun z : ℕ × ℕ => z.2 + 3 * z.1) h

open scoped Classical in
private noncomputable def untouch (x : ℕ) := ((Icc 1 (x / 16)).image (16 * ·)).filter Nat.IsUntouchable

set_option maxHeartbeats 1200000 in
private lemma manyUntouch : ∀ᶠ x : ℕ in atTop, (x : ℝ) / 500 ≤ ((untouch x).card : ℝ) := by
  classical
  have hscale : Tendsto (fun x : ℕ => 2 * x) atTop atTop :=
    tendsto_atTop_mono (fun x => by dsimp [id]; omega) tendsto_id
  filter_upwards [hscale.eventually (evBadSig (c := 1 / 4000) (by norm_num)),
    evFewPF 1 ∅ (c := 1 / 4000) (by norm_num), eventually_ge_atTop (1000000000 : ℕ)] with x hb hd hx
  let M := (Icc 1 (x / 16)).image (16 * ·)
  let A := ((Icc 1 (x / 15)).filter fun t => ¬3 ∣ t).image fun t => aliq (16 * t)
  let C := (Icc 1 (x / 76)).image fun t => aliq (48 * t)
  let B := (badSig (2 * x)).image aliq
  let D := (fewPF 1 ∅ x).image (· + 1)
  let E := (Icc 1 (x / 1000)).image fun r => aliq (r ^ 2)
  have hsub : M ⊆ untouch x ∪ (A ∪ (C ∪ (B ∪ (D ∪ E)))) := fun m hm => by
    by_cases hU : m.IsUntouchable
    · exact mem_union_left _ (mem_filter.mpr ⟨hm, hU⟩)
    apply mem_union_right
    obtain ⟨t, ht, hmt⟩ := mem_image.mp hm
    have hm0 : 0 < m := by have := (mem_Icc.mp ht).1; omega
    have hmX : m ≤ x := by have := Nat.mul_le_mul_left 16 (mem_Icc.mp ht).2; have := Nat.div_mul_le_self x 16; omega
    have hmD : 16 ∣ m := ⟨t, hmt.symm⟩
    obtain ⟨n, hn⟩ : ∃ n, aliq n = m := by simpa only [Nat.IsUntouchable, not_not, aliq] using hU
    have hn0 : 0 < n := by
      by_contra! h0
      have hnz : n = 0 := by omega
      subst n; simp [aliq] at hn; omega
    by_cases hne : Even n
    · have hnX : n ≤ 2 * x := by
        obtain ⟨u, hu⟩ := hne.two_dvd
        have h := scaleAliq 2 u (by omega)
        rw [← hu, show aliq 2 = 1 by decide, mul_one, hn] at h; omega
      by_cases hs : 16 ∣ σ 1 n
      · rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hs
        change 16 ∣ aliq n + n at hs; rw [hn] at hs
        obtain ⟨u, hu⟩ : 16 ∣ n := by simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub hs hmD
        have hu0 : 0 < u := by omega
        by_cases h3 : 3 ∣ u
        · obtain ⟨v, hv⟩ := h3
          have hn48 : n = 48 * v := by omega
          have hh := scaleAliq 48 v (by omega)
          rw [← hn48, show aliq 48 = 76 by decide, hn] at hh
          exact mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨v, mem_Icc.mpr ⟨by omega, by omega⟩, by simpa only [← hn48] using hn⟩))
        · have hh := scaleAliq 16 u hu0
          rw [← hu, show aliq 16 = 15 by decide, hn] at hh
          exact mem_union_left _ (mem_image.mpr ⟨u, mem_filter.mpr ⟨mem_Icc.mpr ⟨hu0, by omega⟩, h3⟩, by simpa only [← hu] using hn⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨n, mem_filter.mpr ⟨mem_Icc.mpr ⟨hn0, hnX⟩, hs⟩, hn⟩)))
    · obtain ⟨r, hr⟩ := oddPreSq (Nat.not_even_iff_odd.mp hne) (hn ▸ (show 2 ∣ 16 by decide).trans hmD)
      have hr0 : 0 < r := by by_contra! h; simp [show r = 0 by omega] at hr; omega
      rw [hr] at hn
      by_cases hpr : r.Prime
      · have hval : aliq (r ^ 2) = r + 1 := by
          have hs : σ 1 (r ^ 2) = aliq (r ^ 2) + r ^ 2 := by
            rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]; rfl
          rw [ArithmeticFunction.sigma_one_apply_prime_pow hpr] at hs; simp [sum_range_succ] at hs; omega
        have hcard : r.primeFactors.card ≤ 1 := by simp [hpr.primeFactors]
        exact mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_union_left _ (mem_image.mpr
          ⟨r, mem_filter.mpr ⟨mem_Icc.mpr ⟨hr0, by omega⟩, by simpa using hcard⟩, hval.symm.trans hn⟩))))
      · have hrX : r ≤ x / 1000 := by
          by_cases he : 1000 * 1000 ≤ r
          · have := compSqAliq (by decide : 2 ≤ 1000) he hpr; omega
          · omega
        exact mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨r, mem_Icc.mpr ⟨hr0, hrX⟩, hn⟩))))
  have hM : M.card = x / 16 := by rw [card_image_of_injective _ fun a b h => by omega]; simp [Nat.card_Icc]
  have hc : x / 16 ≤ (untouch x).card + (A.card + (C.card + (B.card + (D.card + E.card)))) := by
    rw [← hM]
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left
      ((card_union_le _ _).trans (Nat.add_le_add_left
        ((card_union_le _ _).trans (Nat.add_le_add_left
          ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)) _)) _)) _))
  have cdiv (y k : ℕ) (hk : 0 < k) : ((y / k : ℕ) : ℝ) ≤ (y : ℝ) / k := by
    rw [le_div_iff₀ (by exact_mod_cast hk)]; exact_mod_cast Nat.div_mul_le_self y k
  have hfl : (x : ℝ) / 16 - 1 ≤ ((x / 16 : ℕ) : ℝ) := by
    have : (x : ℝ) ≤ 16 * ((x / 16 : ℕ) + (1 : ℝ)) := by exact_mod_cast (by omega : x ≤ 16 * (x / 16 + 1))
    linarith
  have hA : (A.card : ℝ) ≤ (2 / 45 : ℝ) * x + 2 := by
    have hdiv := (cdiv (x / 15) 3 (by decide)).trans (div_le_div_of_nonneg_right (cdiv x 15 (by decide)) (by norm_num))
    have : (A.card : ℝ) ≤ 2 * (((x / 15 / 3 : ℕ) : ℝ) + 1) := by exact_mod_cast card_image_le.trans (cardNot3 _)
    linarith
  have hC : (C.card : ℝ) ≤ (1 / 76 : ℝ) * x := by
    have : (C.card : ℝ) ≤ ((x / 76 : ℕ) : ℝ) := by exact_mod_cast card_image_le.trans (by simp [Nat.card_Icc])
    linarith [cdiv x 76 (by decide)]
  have hB : (B.card : ℝ) ≤ (1 / 2000 : ℝ) * x := by
    have : (B.card : ℝ) ≤ (badSig (2 * x)).card := by exact_mod_cast (card_image_le : B.card ≤ _)
    push_cast at hb; linarith
  have hD : (D.card : ℝ) ≤ (1 / 4000 : ℝ) * x :=
    le_trans (by exact_mod_cast (card_image_le : D.card ≤ (fewPF 1 ∅ x).card)) hd
  have hE : (E.card : ℝ) ≤ (1 / 1000 : ℝ) * x := by
    have : (E.card : ℝ) ≤ ((x / 1000 : ℕ) : ℝ) := by exact_mod_cast card_image_le.trans (by simp [Nat.card_Icc])
    linarith [cdiv x 1000 (by decide)]
  have hcnt : ((x / 16 : ℕ) : ℝ) ≤ (untouch x).card + ((A.card : ℝ) + ((C.card : ℝ) + ((B.card : ℝ) + ((D.card : ℝ) + E.card)))) := by
    exact_mod_cast hc
  have hx' : (1000000000 : ℝ) ≤ x := by exact_mod_cast hx
  linarith

theorem OMA.solution : type_of% @Erdos418.erdos_418.variants.sigma := by
  classical
  let S : Set ℕ := {n | n.IsUntouchable}
  change 0 < S.lowerDensity
  unfold Set.lowerDensity; rw [Filter.liminf_eq]
  have hb : BddAbove {r : ℝ | ∀ᶠ n : ℕ in atTop, r ≤ S.partialDensity Set.univ n} :=
    ⟨1, fun r hr => by obtain ⟨n, hn⟩ := (show ∀ᶠ n : ℕ in atTop, r ≤ S.partialDensity Set.univ n from hr).exists; exact hn.trans (Set.partialDensity_le_one _ _ _)⟩
  refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 1000) (le_csSup hb ?_)
  obtain ⟨K, hK⟩ := eventually_atTop.mp manyUntouch
  refine eventually_atTop.mpr ⟨max K 1 + 1, fun n hn => ?_⟩
  let x := n - 1
  have hnx : n = x + 1 := by dsimp [x]; omega
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (by dsimp [x]; omega : 1 ≤ x)
  have hci : (untouch x).card ≤ (S ∩ Set.Iio (x + 1)).ncard := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun m hm => ?_) ((Set.finite_Iio _).subset Set.inter_subset_right)
    obtain ⟨hm, hU⟩ := mem_filter.mp hm
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hm
    have := Nat.mul_le_mul_left 16 (mem_Icc.mp ht).2; have := Nat.div_mul_le_self x 16
    exact ⟨hU, by change 16 * t < x + 1; omega⟩
  have hcard : (x : ℝ) / 500 ≤ ((S ∩ Set.Iio (x + 1)).ncard : ℝ) :=
    (hK x (by dsimp [x]; omega)).trans (by exact_mod_cast hci)
  have hden : (Set.Iio (x + 1)).ncard = x + 1 := by simp
  rw [hnx]
  change (1 : ℝ) / 1000 ≤ ((S ∩ Set.univ ∩ Set.Iio (x + 1)).ncard : ℝ) / ((Set.univ ∩ Set.Iio (x + 1)).ncard : ℝ)
  simp only [Set.inter_univ, Set.univ_inter, hden, Nat.cast_add, Nat.cast_one]
  rw [le_div_iff₀ (by positivity)]; linarith
