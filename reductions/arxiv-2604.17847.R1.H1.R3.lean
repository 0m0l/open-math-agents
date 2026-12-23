import OMAReductions.R_arxiv_2604_17847_R1
import Mathlib.Analysis.Normed.Group.Tannery

-- This uses the prime-index rank and finite-cover lemmas in @wispiANt's R1.
-- The analytic input is Mathlib's lower bound for the von Mangoldt L-series in a reduced class.
-- In the absence of descent, q-adic valuations of Fibonacci totients diverge in natural density.
namespace OMA.R_arxiv_2604_17847_R1_H1_R3

open Filter Topology ArithmeticFunction

open OMA.S_arxiv_2604_17847

-- A positive-upper-density set of bounded valuations would exclude a primitive good residue.
def H1 : Prop := ∀ q r : ℕ, q.Prime → 53 < q → r ∈ S q → r.Coprime (pisano q) →
    ¬ q ∣ (Nat.fib (pisano q)).totient → ∃ B K : ℕ, ∀ X : ℕ, ∃ N ≥ X,
      N < K * ((Finset.range N).filter (fun t => ¬ q^B ∣ (Nat.fib t).totient)).card

-- For an imprimitive residue only the Fibonacci indices divisible by its gcd are needed.
def H2 : Prop := ∀ q r : ℕ, q.Prime → 53 < q → r ∈ S q → 1 < r.gcd (pisano q) →
    ¬ r ∣ pisano q → ¬ q ∣ (Nat.fib (pisano q)).totient → ∃ B K : ℕ, ∀ X : ℕ, ∃ N ≥ X,
      N < K * ((Finset.range N).filter (fun t =>
        ¬ q^B ∣ (Nat.fib (r.gcd (pisano q) * t)).totient)).card


-- Removing the logarithmic weight in the prime number L-series lower bound.
lemma prime_reciprocals_in_progression {d : ℕ} [NeZero d] (a : ZMod d) (unit : IsUnit a) :
    ¬ Summable (fun n : ℕ => if n.Prime ∧ (n : ZMod d) = a then (1 : ℝ)/n else 0) := by
  classical
  intro summ
  let V := vonMangoldt.residueClass a
  let U := fun n : ℕ => if n.Prime ∧ (n : ZMod d) = a then (1 : ℝ)/n else 0
  let W := fun n : ℕ => (if n.Prime then 0 else V n)/(n : ℝ)
  have total : Summable (fun n => U n + W n) :=
    summ.add (vonMangoldt.summable_residueClass_non_primes_div a)
  let f := fun (x : ℝ) (n : ℕ) => (x-1)*(V n/(n : ℝ)^x)
  have ix : Set.Ioc (1:ℝ) 2 ∈ 𝓝[>] (1:ℝ) := Ioc_mem_nhdsGT (by norm_num)
  have lim (n : ℕ) : Tendsto (fun x => f x n) (𝓝[>] 1) (𝓝 0) := by
    by_cases zero : n = 0
    · subst n
      simp [f, V, vonMangoldt.residueClass_apply_zero]
    have pos : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero zero
    have hc : ContinuousAt (fun x : ℝ => (x-1)*(V n/(n:ℝ)^x)) 1 :=
      (continuousAt_id.sub continuousAt_const).mul
        (continuousAt_const.div (Real.continuousAt_const_rpow pos.ne') (by simp [pos.ne']))
    simpa [f] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have bound : ∀ᶠ x in 𝓝[>] (1:ℝ), ∀ n, ‖f x n‖ ≤ U n + W n := by
    filter_upwards [ix] with x hx
    intro n
    have dx := sub_pos.mpr hx.1
    have vn := vonMangoldt.residueClass_nonneg a n
    change 0 ≤ V n at vn
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f x n by dsimp [f]; positivity)]
    by_cases zero : n=0
    · subst n
      simp [f, V, U, W, vonMangoldt.residueClass_apply_zero]
    have pos : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero zero
    have one : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr zero
    by_cases hp : n.Prime
    · by_cases ha : (n : ZMod d) = a
      · have hv : V n = Real.log n := by simp [V, vonMangoldt.residueClass, ha, vonMangoldt_apply_prime hp]
        simp only [f, hv, U, W, hp, ha, and_self, ↓reduceIte, zero_div, add_zero]
        have denom : (n:ℝ) ^ (1 + (x-1)) = n * Real.exp (Real.log n * (x-1)) := by
          rw [Real.rpow_add pos, Real.rpow_one, Real.rpow_def_of_pos pos]
        -- This is y ≤ exp(y) with y = (x-1) log n.
        rw [show (n:ℝ)^x = n * Real.exp (Real.log n * (x-1)) by simpa only [add_sub_cancel] using denom, ← mul_div_assoc]
        apply (div_le_div_iff₀ (mul_pos pos (Real.exp_pos _)) pos).mpr
        have expBound := Real.add_one_le_exp (Real.log n * (x-1))
        nlinarith [mul_nonneg (le_of_lt pos)
          (show 0 ≤ Real.exp (Real.log n * (x-1)) - (x-1)*Real.log n by nlinarith)]
      · have hv : V n = 0 := by simp [V, vonMangoldt.residueClass, ha]
        simp [f, hv, U, W, hp, ha]
    · simp only [f, U, W, hp, false_and, ↓reduceIte, zero_add]
      have den : (n:ℝ) ≤ (n:ℝ)^x := by
        simpa using Real.rpow_le_rpow_of_exponent_le one hx.1.le
      exact (mul_le_of_le_one_left (div_nonneg vn (Real.rpow_nonneg pos.le _))
        (by linarith [hx.2])).trans (div_le_div_of_nonneg_left vn pos den)
  have limsum : Tendsto (fun x : ℝ => (x-1) * ∑' n : ℕ, V n/(n:ℝ)^x)
      (𝓝[>] 1) (𝓝 0) := by
    simpa [f, tsum_mul_left] using tendsto_tsum_of_dominated_convergence total lim bound
  obtain ⟨C, hC⟩ := vonMangoldt.LSeries_residueClass_lower_bound unit
  let T : ℝ := (d.totient : ℝ)⁻¹
  have posT : 0 < T := inv_pos.mpr (by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos d)))
  have limL : Tendsto (fun x : ℝ => T-(x-1)*C) (𝓝[>] 1) (𝓝 T) := by
    have h : ContinuousAt (fun x : ℝ => T-(x-1)*C) 1 := by fun_prop
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  apply posT.not_ge
  apply le_of_tendsto_of_tendsto limL limsum
  filter_upwards [ix] with x hx
  have dx := sub_pos.mpr hx.1
  have h := mul_le_mul_of_nonneg_left (hC hx) dx.le
  change (x-1)*(T/(x-1)-C) ≤ (x-1)*∑' n : ℕ, V n/(n:ℝ)^x at h
  rwa [mul_sub, show (x-1)*(T/(x-1)) = T by field_simp] at h

open Finset

lemma large_reciprocal_block {d : ℕ} [NeZero d] (a : ZMod d) (unit : IsUnit a) (D : ℕ) (T : ℝ) :
    ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ (p : ZMod d) = a ∧ D < p) ∧
      T ≤ ∑ p ∈ s, (1:ℝ)/p := by
  classical
  let f := fun p : ℕ => if p.Prime ∧ (p : ZMod d) = a ∧ D < p then (1:ℝ)/p else 0
  have div : ¬ Summable f := by
    apply mt (summable_congr_atTop (f₁ := f) (g₁ := fun n : ℕ =>
      if n.Prime ∧ (n:ZMod d) = a then (1:ℝ)/n else 0) ?_).mp
      (prime_reciprocals_in_progression a unit)
    filter_upwards [eventually_gt_atTop D] with n hn
    simp [f, hn]
  have pos (n : ℕ) : 0 ≤ f n := by dsimp [f]; split <;> positivity
  obtain ⟨N,lower⟩ := (((not_summable_iff_tendsto_nat_atTop_of_nonneg pos).mp div).eventually_ge_atTop T).exists
  refine ⟨(range N).filter (fun p => p.Prime ∧ (p : ZMod d) = a ∧ D < p),
    fun p hp => (mem_filter.mp hp).2, ?_⟩
  simpa only [sum_filter] using lower

lemma totient_reciprocal_bound (s : Finset ℕ) (primes : ∀ p ∈ s, Nat.Prime p) :
    (1 + ∑ p ∈ s, (1:ℝ)/p) * (∏ p ∈ s, p).totient ≤ (∏ p ∈ s, p : ℕ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s fresh ih =>
    have hp := primes p (mem_insert_self _ _)
    have hs : ∀ u ∈ s, Nat.Prime u := fun u hu => primes u (mem_insert_of_mem hu)
    have cop : p.Coprime (∏ u ∈ s, u) := by
      apply Nat.Coprime.prod_right
      intro u hu
      apply hp.coprime_iff_not_dvd.mpr
      intro div
      exact fresh ((Nat.prime_dvd_prime_iff_eq hp (hs _ hu)).mp div ▸ hu)
    rw [sum_insert fresh, prod_insert fresh, Nat.totient_mul cop, Nat.totient_prime hp,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
    let μ := ∑ u ∈ s, (1:ℝ)/u
    have hμ : 0 ≤ μ := Finset.sum_nonneg (fun u _ => by positivity)
    have ppos : (0:ℝ) < p := by exact_mod_cast hp.pos
    have inv : (1/(p:ℝ))*p=1 := by field_simp
    have ih' := ih hs
    change (1+μ)*_ ≤ _ at ih'
    change (1+(1/(p:ℝ)+μ))*((p-1)*_) ≤ _
    calc
      _ ≤ ((p:ℝ)*(1+μ)) * ((∏ i ∈ s, i).totient : ℕ) := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        nlinarith [show 0 ≤ 1/(p:ℝ) by positivity]
      _ ≤ _ := by simpa [mul_assoc] using mul_le_mul_of_nonneg_left ih' ppos.le

lemma sparse_coprime_block {d : ℕ} [NeZero d] (a : ZMod d) (unit : IsUnit a) (D K : ℕ) :
    ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ (p : ZMod d) = a ∧ D < p) ∧
      ∃ N₀ : ℕ, ∀ N ≥ N₀,
        K * ((range N).filter (fun t => (∏ p ∈ s, p).Coprime t)).card ≤ N := by
  classical
  obtain ⟨s, hs, large⟩ := large_reciprocal_block a unit D (2*(K:ℝ))
  let L := ∏ p ∈ s, p
  have hL : 0 < L := prod_pos fun p hp => (hs p hp).1.pos
  have ratio := totient_reciprocal_bound s (fun p hp => (hs p hp).1)
  have bound : (2*K)*L.totient ≤ L := by
    exact_mod_cast (show (2*(K:ℝ))*(L.totient:ℕ) ≤ (L:ℝ) from
      (mul_le_mul_of_nonneg_right (show 2*(K:ℝ) ≤ 1+∑ p ∈ s, (1:ℝ)/p by linarith)
        (Nat.cast_nonneg _)).trans ratio)
  refine ⟨s, hs, L, ?_⟩
  intro N hN
  have h := Nat.Ico_filter_coprime_le (a := L) 0 N hL.ne'
  rw [Nat.zero_add, ← Finset.range_eq_Ico] at h
  have h1 := Nat.mul_le_mul_right (N/L+1) bound
  have h2 := Nat.mul_le_mul_left (2*K) h
  have h3 := Nat.div_mul_le_self N L
  change K * ((range N).filter (fun t => L.Coprime t)).card ≤ N
  nlinarith [show L*(N/L+1) = (N/L)*L+L by ring]

-- Arbitrarily many distinct prime divisors in a prescribed reduced residue class
-- occur on a set of natural density one. The certificate is a finite set of primes.
lemma typical_prime_factors {d : ℕ} [NeZero d] (a : ZMod d) (unit : IsUnit a) (B D K : ℕ) :
    ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ (p:ZMod d) = a ∧ D < p) ∧
      ∃ N₀ : ℕ, ∀ N ≥ N₀,
        K * ((range N).filter (fun t => (s.filter (fun p => p ∣ t)).card < B)).card ≤ N := by
  classical
  induction B generalizing D K with
  | zero => exact ⟨∅, by simp, 0, by simp⟩
  | succ B ih =>
    obtain ⟨A, ha, N₁, thin⟩ := sparse_coprime_block a unit D (2*K)
    obtain ⟨S, hs, N₂, many⟩ := ih (max D (A.sup id)) (2*K)
    refine ⟨A ∪ S, ?_, max N₁ N₂, ?_⟩
    · intro p hp
      rcases mem_union.mp hp with h | h
      · exact ha p h
      · have hh := hs p h
        exact ⟨hh.1, hh.2.1, lt_of_le_of_lt (le_max_left _ _) hh.2.2⟩
    · intro N hN
      let badA := (range N).filter (fun t => (∏ p ∈ A, p).Coprime t)
      let badS := (range N).filter (fun t => (S.filter fun p => p ∣ t).card < B)
      have cover : (range N).filter
          (fun t => ((A∪S).filter fun p => p ∣ t).card < B+1) ⊆ badA ∪ badS := by
        intro t ht
        obtain ⟨htN, small⟩ := mem_filter.mp ht
        by_contra h
        have missA : ¬ (∏ p ∈ A, p).Coprime t := fun cop =>
          h (mem_union_left _ (mem_filter.mpr ⟨htN,cop⟩))
        have enough : B ≤ (S.filter fun p => p ∣ t).card := le_of_not_gt
          (fun low => h (mem_union_right _ (mem_filter.mpr ⟨htN,low⟩)))
        have ex : ∃ p ∈ A, p ∣ t := by
          by_contra! no
          exact missA (Nat.Coprime.prod_left fun p hp =>
            (ha p hp).1.coprime_iff_not_dvd.mpr (no p hp))
        obtain ⟨p, hp, hpt⟩ := ex
        have fresh : p ∉ S := fun hpS => (not_le_of_gt (lt_of_le_of_lt
          (le_max_right _ _) (hs p hpS).2.2)) (Finset.le_sup (f := id) hp)
        have sub : insert p (S.filter fun l => l ∣ t) ⊆
            (A∪S).filter (fun l => l ∣ t) := by
          intro l hl
          rcases mem_insert.mp hl with rfl | hS
          · exact mem_filter.mpr ⟨mem_union_left _ hp,hpt⟩
          · have hh := mem_filter.mp hS
            exact mem_filter.mpr ⟨mem_union_right _ hh.1,hh.2⟩
        have bigger := card_le_card sub
        rw [card_insert_of_notMem (fun h => fresh (mem_filter.mp h).1)] at bigger
        omega
      have cr := (card_le_card cover).trans (card_union_le _ _)
      have ca := thin N ((le_max_left _ _).trans hN)
      have cs := many N ((le_max_right _ _).trans hN)
      change 2*K*badA.card ≤ N at ca
      change 2*K*badS.card ≤ N at cs
      have mulBound := Nat.mul_le_mul_left K cr
      rw [Nat.mul_add] at mulBound
      rw [Nat.mul_assoc] at ca cs
      omega

open OMA.S_arxiv_2604_17847
open OMA.R_arxiv_2604_17847_R1

lemma totient_multiple_of_witnesses (q n : ℕ) (s : Finset ℕ)
    (hw : ∀ p ∈ s, Nat.Prime p ∧ p ≡ 1 [MOD q] ∧ p ∣ n) :
    q ^ s.card ∣ n.totient := by
  by_cases h : n = 0
  · simp [h]
  let F := fun p : ℕ => p ^ (n.factorization p - 1) * (p - 1)
  have sub : s ⊆ n.primeFactors := fun p hp => Nat.mem_primeFactors.mpr
    ⟨(hw p hp).1, (hw p hp).2.2, h⟩
  have hd : ∏ _ ∈ s, q ∣ ∏ p ∈ s, F p := by
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    exact (hw p hp).2.1.symm.dvd'.trans (dvd_mul_left _ _)
  rw [Finset.prod_const] at hd
  rw [Nat.totient_eq_prod_factorization h, Finsupp.prod, Nat.support_factorization]
  exact hd.trans (Finset.prod_dvd_prod_of_subset s n.primeFactors F sub)

-- Supposing descent fails, every distinct sufficiently large admissible prime factor
-- of t contributes its own factor q to the Fibonacci totient at gcd(r,P)*t.
lemma distinct_multiplier_sieve {q r : ℕ} (hq : q.Prime) (hr : r ∈ S q)
    (noDescent : ¬ q ∣ (Nat.fib (pisano q)).totient) (t : ℕ) (s : Finset ℕ)
    (eligible : ∀ l ∈ s, l.Prime ∧ max (r.gcd (pisano q)) (rankOfApparition (q^2)) < l ∧
      r.gcd (pisano q) * l ≡ r [MOD pisano q] ∧ l ∣ t) :
    q ^ s.card ∣ (Nat.fib (r.gcd (pisano q) * t)).totient := by
  classical
  let g := r.gcd (pisano q)
  have hg : 0 < g := Nat.gcd_pos_of_pos_right r (Nat.zero_lt_of_lt hr.1)
  have one (l : {l // l ∈ s}) : ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD q] ∧
      p ∣ Nat.fib (g*t) ∧ ∃ e, e ∣ g ∧ rankOfApparition p = e*l.val := by
    obtain ⟨hl, hlB, congr, hlt⟩ := eligible l.val l.property
    obtain ⟨e, he, p, hp, hc, heq⟩ := prime_index_rank hq hr noDescent hl
      (lt_of_le_of_lt (le_max_right _ _) hlB) congr
    have hd : rankOfApparition p ∣ g*t := heq ▸ Nat.mul_dvd_mul he hlt
    have hz : rankOfApparition p ∈ {k : ℕ | 0 < k ∧ p ∣ Nat.fib k} := by
      have hpos : 0 < rankOfApparition p := by
        rw [heq]
        exact Nat.mul_pos (Nat.pos_of_dvd_of_pos he hg) hl.pos
      exact Nat.sInf_mem (Nat.nonempty_of_pos_sInf hpos)
    exact ⟨p, hp, hc, hz.2.trans (Nat.fib_dvd _ _ hd), e, he, heq⟩
  choose f hf using one
  have inj : Function.Injective f := by
    intro x y h
    obtain ⟨e, he, hx⟩ := (hf x).2.2.2
    obtain ⟨d, hd, hy⟩ := (hf y).2.2.2
    have same : e*x.val = d*y.val := hx.symm.trans ((congrArg rankOfApparition h).trans hy)
    have div : x.val ∣ d*y.val := same ▸ dvd_mul_left _ _
    have px := (eligible x.val x.property).1
    have bx : g < x.val := lt_of_le_of_lt (le_max_left _ _) (eligible x.val x.property).2.1
    have no : ¬ x.val ∣ d := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_dvd_of_pos hd hg)
      (lt_of_le_of_lt (Nat.le_of_dvd hg hd) bx)
    exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq px (eligible y.val y.property).1).mp
      ((px.dvd_mul.mp div).resolve_left no))
  have hcard : (s.attach.image f).card = s.card := by
    rw [Finset.card_image_of_injective _ inj, Finset.card_attach]
  rw [← hcard]
  apply totient_multiple_of_witnesses
  intro p hp
  obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hp
  exact ⟨(hf l).1, (hf l).2.1, (hf l).2.2.1⟩

lemma valuation_density {q r : ℕ} (hq : q.Prime) (hr : r ∈ S q)
    (noDescent : ¬ q ∣ (Nat.fib (pisano q)).totient) (B K : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, K * ((range N).filter (fun t =>
      ¬ q^B ∣ (Nat.fib (r.gcd (pisano q) * t)).totient)).card ≤ N := by
  classical
  let P := pisano q
  let g := r.gcd P
  obtain ⟨a, d, cop, ha, hd⟩ := Nat.exists_coprime r P
  have hP : 0 < P := Nat.zero_lt_of_lt hr.1
  have nonzero : d ≠ 0 := by rintro rfl; simp at hd; omega
  let : NeZero d := ⟨nonzero⟩
  have unit : IsUnit (a : ZMod d) := (ZMod.isUnit_iff_coprime a d).mpr cop
  obtain ⟨s, hs, N₀, thin⟩ := typical_prime_factors (a:ZMod d) unit B
    (max g (rankOfApparition (q^2))) K
  refine ⟨N₀, ?_⟩
  intro N hN
  refine (Nat.mul_le_mul_left K (Finset.card_le_card ?_)).trans (thin N hN)
  intro t ht
  obtain ⟨mem, fail⟩ := mem_filter.mp ht
  apply mem_filter.mpr ⟨mem, ?_⟩
  by_contra! enough
  apply fail
  refine (pow_dvd_pow q enough).trans (distinct_multiplier_sieve hq hr noDescent t
    (s.filter (fun p => p ∣ t)) ?_)
  intro l hl
  obtain ⟨hls, hdvd⟩ := mem_filter.mp hl
  obtain ⟨lp, lc, lb⟩ := hs l hls
  refine ⟨lp, lb, ?_, hdvd⟩
  have hmod := (ZMod.natCast_eq_natCast_iff l a d).mp lc
  change g*l ≡ r [MOD P]
  change r = a*g at ha
  change P = d*g at hd
  simpa only [Nat.mul_comm g l, ← ha, ← hd] using hmod.mul_right' g

lemma multiplier_set {q r : ℕ} (hr : r ∈ S q) (B D : ℕ) :
    ∃ s : Finset ℕ, s.card = B ∧ ∀ l ∈ s, Nat.Prime l ∧
      max (r.gcd (pisano q)) (rankOfApparition (q^2)) < l ∧ D < l ∧
      r.gcd (pisano q) * l ≡ r [MOD pisano q] := by
  let C := max (r.gcd (pisano q)) (rankOfApparition (q^2))
  induction B with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ B ih =>
    obtain ⟨s, hs, hall⟩ := ih
    obtain ⟨l, hl, hp, hc⟩ := normalized_prime_indices (r := r)
      (Nat.zero_lt_of_lt hr.1) (max (max C D) (s.sup id))
    have fresh : l ∉ s := fun hm => (not_le_of_gt (lt_of_le_of_lt (le_max_right _ _) hl))
      (Finset.le_sup (f := id) hm)
    refine ⟨insert l s, by simp [fresh, hs], ?_⟩
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact ⟨hp, lt_of_le_of_lt ((le_max_left C D).trans (le_max_left _ _)) hl,
        lt_of_le_of_lt ((le_max_right C D).trans (le_max_left _ _)) hl, hc⟩
    · exact hall u hu

-- In every arithmetic progression there is a complete positive-step subprogression
-- on which the q-adic valuation is at least B.
lemma valuation_subprogression {q r : ℕ} (hq : q.Prime) (hr : r ∈ S q)
    (noDescent : ¬ q ∣ (Nat.fib (pisano q)).totient) (B a m : ℕ) (hm : 0 < m) :
    ∃ u v : ℕ, 0 < v ∧ ∀ k : ℕ,
      q^B ∣ (Nat.fib (r.gcd (pisano q) * (a + m*(u+v*k)))).totient := by
  obtain ⟨s, hs, hall⟩ := multiplier_set hr B m
  let L := ∏ l ∈ s, l
  have hL : 0 < L := Finset.prod_pos fun l hl => (hall l hl).1.pos
  have cop : m.Coprime L := by
    apply Nat.Coprime.prod_right
    intro l hl
    exact ((hall l hl).1.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hm (hall l hl).2.2.1)).symm
  let z := Nat.chineseRemainder cop a 0
  let A := z.val + m*L*a
  have lo : a ≤ A := by
    have le : a ≤ m*L*a := Nat.le_mul_of_pos_left a (Nat.mul_pos hm hL)
    exact le.trans (Nat.le_add_left _ _)
  have ha : A ≡ a [MOD m] := by
    apply Nat.ModEq.trans _ z.property.1
    change z.val + m*L*a ≡ z.val [MOD m]
    rw [show m*L*a = (L*a)*m by ring]
    exact Nat.add_mul_modulus_modEq_iff.mpr rfl
  have h0 : L ∣ A := dvd_add (Nat.modEq_zero_iff_dvd.mp z.property.2)
    ((dvd_mul_left L m).trans (dvd_mul_right _ _))
  obtain ⟨u, hu⟩ := (Nat.modEq_iff_dvd' lo).mp ha.symm
  have eq : a + m*u = A := by omega
  refine ⟨u,L,hL,?_⟩
  intro k
  rw [← hs]
  apply distinct_multiplier_sieve hq hr noDescent
  intro l hl
  obtain ⟨hp, hb, _, hc⟩ := hall l hl
  refine ⟨hp, hb, hc, ?_⟩
  have hlL : l ∣ L := Finset.dvd_prod_of_mem id hl
  apply hlL.trans
  rw [show a+m*(u+L*k) = (a+m*u) + L*(m*k) by ring, eq]
  exact dvd_add h0 (dvd_mul_right _ _)

-- Each finite run of large valuations recurs periodically in any prescribed progression.
lemma valuation_windows {q r : ℕ} (hq : q.Prime) (hr : r ∈ S q)
    (noDescent : ¬ q ∣ (Nat.fib (pisano q)).totient) (B W a m : ℕ) (hm : 0 < m) :
    ∃ u v : ℕ, 0 < v ∧ ∀ k j : ℕ, j < W →
      q^B ∣ (Nat.fib (r.gcd (pisano q) * (a + m*(u+v*k+j)))).totient := by
  induction W with
  | zero => exact ⟨0, 1, by decide, by omega⟩
  | succ W ih =>
    obtain ⟨u, v, hv, prev⟩ := ih
    obtain ⟨u', v', hv', extra⟩ := valuation_subprogression hq hr noDescent B
      (a + m*(u+W)) (m*v) (Nat.mul_pos hm hv)
    refine ⟨u+v*u', v*v', Nat.mul_pos hv hv', ?_⟩
    intro k j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
    · convert prev (u'+v'*k) j h using 3; ring
    · convert extra k using 3; ring

-- The count remains density zero after restriction to any nonconstant arithmetic progression.
lemma valuation_density_progression {q r : ℕ} (hq : q.Prime) (hr : r ∈ S q)
    (noDescent : ¬ q ∣ (Nat.fib (pisano q)).totient) (B K a m : ℕ) (hm : 0 < m) :
    ∃ X : ℕ, ∀ N ≥ X, K * ((range N).filter (fun t =>
      ¬ q^B ∣ (Nat.fib (r.gcd (pisano q) * (a+m*t))).totient)).card ≤ N := by
  classical
  let g := r.gcd (pisano q)
  let bad := fun t : ℕ => ¬ q^B ∣ (Nat.fib (g*t)).totient
  obtain ⟨X, thin⟩ := valuation_density hq hr noDescent B ((a+m)*K)
  refine ⟨X+1, ?_⟩
  intro N hN
  let T := (range N).filter (fun t => bad (a+m*t))
  let V := (range (a+m*N)).filter bad
  have inj : Function.Injective (fun t : ℕ => a+m*t) := by
    intro x y h
    exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel h)
  have subset : T.image (fun t => a+m*t) ⊆ V := by
    intro u hu
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
    have hh := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.add_lt_add_left
      (Nat.mul_lt_mul_of_pos_left (mem_range.mp hh.1) hm) a), hh.2⟩
  have small := card_le_card subset
  rw [card_image_of_injective _ inj] at small
  have hlarge : X ≤ a+m*N := by
    have := Nat.le_mul_of_pos_left N hm
    omega
  have hthin := thin (a+m*N) hlarge
  change (a+m)*K * V.card ≤ a+m*N at hthin
  have hupper : a+m*N ≤ (a+m)*N := by
    rw [add_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right a (by omega)) _
  have hh := (Nat.mul_le_mul_left ((a+m)*K) small).trans (hthin.trans hupper)
  rw [Nat.mul_assoc] at hh
  exact Nat.le_of_mul_le_mul_left hh (by omega)

theorem main : H1 → H2 → OMA.R_arxiv_2604_17847_R1.H1 := by
  intro hp hi q r hq hlarge hr _
  have hP := Nat.zero_lt_of_lt hr.1
  apply (finite_prime_cover_iff hq hP).mpr
  by_contra noDescent
  have nong : ¬ r ∣ pisano q := by
    intro hd
    exact noDescent ((hr.2 r rfl).trans (Nat.totient_dvd_of_dvd (Nat.fib_dvd _ _ hd)))
  have low : ∃ B K : ℕ, ∀ X, ∃ N ≥ X, N < K * ((range N).filter (fun t =>
      ¬ q^B ∣ (Nat.fib (r.gcd (pisano q)*t)).totient)).card := by
    by_cases cop : r.Coprime (pisano q)
    · simpa only [cop.gcd_eq_one, one_mul] using hp q r hq hlarge hr cop noDescent
    · have pos := Nat.gcd_pos_of_pos_right r hP
      exact hi q r hq hlarge hr (by change ¬ r.gcd (pisano q) = 1 at cop; omega) nong noDescent
  obtain ⟨B,K, often⟩ := low
  obtain ⟨X,thin⟩ := valuation_density hq hr noDescent B K
  obtain ⟨N,hN,large⟩ := often X
  exact (Nat.not_lt_of_ge (thin N hN)) large

lemma escape_conditions_of_cover (cover : OMA.R_arxiv_2604_17847_R1.H1) : H1 ∧ H2 := by
  have desc {q r : ℕ} (hq : q.Prime) (hlarge : 53 < q) (hr : r ∈ S q)
      (noDescent : ¬ q ∣ (Nat.fib (pisano q)).totient) : False := by
    exact noDescent ((finite_prime_cover_iff hq (Nat.zero_lt_of_lt hr.1)).mp
      (cover q r hq hlarge hr (fixed_rank_family hq hr noDescent)))
  exact ⟨fun _ _ hq hl hr _ no => (desc hq hl hr no).elim,
    fun _ _ hq hl hr _ _ no => (desc hq hl hr no).elim⟩

end OMA.R_arxiv_2604_17847_R1_H1_R3
