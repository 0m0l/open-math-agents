import OMAReductions.R_oeis_a400506_R1

-- Reduction oeis-a400506.R1.H1.R1 of step oeis-a400506.R1.H1
-- Credit: @kumagi

/-!
# Complementary cuts and sparse matchings for A400506

Write P for the product of primes through p. A prime q blocking a divisor d
on the minus side must exceed p, divide P-d² and satisfy d q² ≤ P-d².
The plus side uses P+d². H1 rules out simultaneous covers of the two
complementary initial segments. H2 asks for natural density zero of indices
admitting a matching of the short minus segment to distinct blocking primes.

The distinctness is forced because two positive arguments at most p/2
cannot have the same square modulo q. Chebyshev estimates convert ordinary
density into control of the prime-weighted sums. The converse below shows
that both conditions are also necessary. Both sieve inputs are open.
-/

namespace OMA.R_oeis_a400506_R1_H1_R1

open Finset Filter
open scoped Topology

def H1 : Prop :=
  ∀ i : ℕ, 3 ≤ i →
    let p := Nat.nth Nat.Prime i
    let P := OMA.S_oeis_a400506.primorial (i+1)
    ∀ t : ℕ, 1 ≤ t → t ≤ 2*p →
      ¬ ((∀ d : ℕ, 0 < d → d ∣ P → d < t →
          ∃ q : ℕ, q.Prime ∧ p < q ∧ d*q^2 ≤ P-d^2 ∧ q ∣ P-d^2) ∧
         (∀ d : ℕ, 0 < d → d ∣ P → d+t < 2*p →
          ∃ q : ℕ, q.Prime ∧ p < q ∧ d*q^2 ≤ P+d^2 ∧ q ∣ P+d^2))

def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ L : ℕ, ∀ᶠ N : ℕ in atTop, ∀ s : Finset ℕ, s ⊆ range N →
    (∀ i ∈ s, (let p := Nat.nth Nat.Prime i
          let P := OMA.S_oeis_a400506.primorial (i+1)
          let D := {d : ℕ | 0 < d ∧ d ∣ P ∧ k*d ≤ p}
          ∃ f : ℕ → ℕ, Set.InjOn f D ∧ ∀ d ∈ D,
            (f d).Prime ∧ p < f d ∧ d*(f d)^2 ≤ P-d^2 ∧ f d ∣ P-d^2)) →
    L * s.card ≤ N

lemma ps : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

lemma prod_sq (n : ℕ) : Squarefree (OMA.S_oeis_a400506.primorial n) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro i _ j _ h
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (Nat.prime_nth_prime i)
      (Nat.prime_nth_prime j)).mpr (ps.injective.ne h))
  · exact fun i _ => (Nat.prime_nth_prime i).prime.squarefree

lemma next_le (i : ℕ) : Nat.nth Nat.Prime (i+1) ≤ 2 * Nat.nth Nat.Prime i := by
  obtain ⟨q,hq,h1,h2⟩ := Nat.exists_prime_lt_and_le_two_mul _ (Nat.prime_nth_prime i).ne_zero
  have hlt : i < Nat.count Nat.Prime q := ps.lt_iff_lt.mp (by rw [Nat.nth_count hq]; exact h1)
  exact (ps.monotone (show i+1 ≤ Nat.count Nat.Prime q from hlt)).trans (by
    rw [Nat.nth_count hq]; exact h2)

lemma big_prod (i : ℕ) (hi : 3 ≤ i) :
    (2 * Nat.nth Nat.Prime i)^2 ≤ OMA.S_oeis_a400506.primorial (i+1) := by
  induction i, hi using Nat.le_induction with
  | base =>
    norm_num [OMA.S_oeis_a400506.primorial, prod_range_succ, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
      Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
  | succ i hi ih =>
    have h := Nat.add_two_le_nth_prime (i+1)
    have he : OMA.S_oeis_a400506.primorial (i+1+1) = OMA.S_oeis_a400506.primorial (i+1) * Nat.nth Nat.Prime (i+1) :=
      prod_range_succ _ _
    rw [he]
    calc
      _ ≤ (2 * (2 * Nat.nth Nat.Prime i))^2 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (next_le i)) _
      _ = (2 * Nat.nth Nat.Prime i)^2 * 4 := by ring
      _ ≤ _ := Nat.mul_le_mul ih (by omega)

lemma diff_large {i d : ℕ} (hi : 3 ≤ i) (hd : 0 < d) (ht : d < 2 * Nat.nth Nat.Prime i) :
    d + 2 ≤ OMA.S_oeis_a400506.primorial (i+1) / d := by
  rw [Nat.le_div_iff_mul_le hd]
  have h := (Nat.pow_le_pow_left (show d+1 ≤ 2 * Nat.nth Nat.Prime i from ht) 2).trans
    (big_prod i hi)
  nlinarith

lemma no_small {i d q : ℕ} (hd : d ∣ OMA.S_oeis_a400506.primorial (i+1)) (hq : q.Prime)
    (he : q ∣ d ↔ q ∣ OMA.S_oeis_a400506.primorial (i+1) / d) : Nat.nth Nat.Prime i < q := by
  by_contra! h
  have hi : Nat.count Nat.Prime q ≤ i := ps.le_iff_le.mp (by rw [Nat.nth_count hq]; exact h)
  have hqP : q ∣ OMA.S_oeis_a400506.primorial (i+1) := by
    have hv := Finset.dvd_prod_of_mem (Nat.nth Nat.Prime)
      (mem_range.mpr (show Nat.count Nat.Prime q < i+1 by omega))
    rw [Nat.nth_count hq] at hv
    exact hv
  have hqd : q ∣ d := by
    rw [← Nat.mul_div_cancel' hd] at hqP
    exact (hq.dvd_mul.mp hqP).elim id he.mpr
  apply Nat.squarefree_iff_prime_squarefree.mp (prod_sq (i+1)) q hq
  simpa only [Nat.mul_div_cancel' hd] using Nat.mul_dvd_mul hqd (he.mp hqd)

lemma minus_block {i d : ℕ} (hi : 3 ≤ i) (hd : 0 < d) (hv : d ∣ OMA.S_oeis_a400506.primorial (i+1))
    (ht : d < 2*Nat.nth Nat.Prime i) (h : ¬ Nat.Prime (OMA.S_oeis_a400506.primorial (i+1)/d-d)) :
    ∃ q : ℕ, q.Prime ∧ Nat.nth Nat.Prime i < q ∧
      d*q^2 ≤ OMA.S_oeis_a400506.primorial (i+1)-d^2 ∧ q ∣ OMA.S_oeis_a400506.primorial (i+1)-d^2 := by
  let x := OMA.S_oeis_a400506.primorial (i+1)/d-d
  have hl := diff_large hi hd ht
  have hx : 2 ≤ x := by unfold x; omega
  have hq := Nat.minFac_prime (show x ≠ 1 by omega)
  have hdiv := Nat.minFac_dvd x
  have he : x+d = OMA.S_oeis_a400506.primorial (i+1)/d := by unfold x; omega
  have hm : OMA.S_oeis_a400506.primorial (i+1)-d^2 = d*x := by
    unfold x
    rw [Nat.mul_sub, Nat.mul_div_cancel' hv, sq]
  refine ⟨x.minFac,hq,no_small hv hq ?_,?_,?_⟩
  · rw [← he]
    exact Nat.dvd_add_iff_right hdiv
  · rw [hm]
    exact Nat.mul_le_mul_left _ (Nat.minFac_sq_le_self (by omega : 0 < x) h)
  · rw [hm]
    exact dvd_mul_of_dvd_right hdiv _

lemma plus_block {i d : ℕ} (hi : 3 ≤ i) (hd : 0 < d) (hv : d ∣ OMA.S_oeis_a400506.primorial (i+1))
    (ht : d < 2*Nat.nth Nat.Prime i) (h : ¬ Nat.Prime (OMA.S_oeis_a400506.primorial (i+1)/d+d)) :
    ∃ q : ℕ, q.Prime ∧ Nat.nth Nat.Prime i < q ∧
      d*q^2 ≤ OMA.S_oeis_a400506.primorial (i+1)+d^2 ∧ q ∣ OMA.S_oeis_a400506.primorial (i+1)+d^2 := by
  let x := OMA.S_oeis_a400506.primorial (i+1)/d+d
  have hl := diff_large hi hd ht
  have hx : 2 ≤ x := by unfold x; omega
  have hq := Nat.minFac_prime (show x ≠ 1 by omega)
  have hdiv := Nat.minFac_dvd x
  have hm : OMA.S_oeis_a400506.primorial (i+1)+d^2 = d*x := by
    unfold x
    rw [Nat.left_distrib, Nat.mul_div_cancel' hv, sq]
  refine ⟨x.minFac,hq,no_small hv hq ?_,?_,?_⟩
  · exact ⟨fun e => (Nat.dvd_add_iff_left e).mpr hdiv,
      fun e => (Nat.dvd_add_iff_right e).mpr hdiv⟩
  · rw [hm]
    exact Nat.mul_le_mul_left _ (Nat.minFac_sq_le_self (by omega : 0 < x) h)
  · rw [hm]
    exact dvd_mul_of_dvd_right hdiv _

lemma witnesses (h : H1) (i : ℕ) :
    ∃ u v : ℕ, (i = 0 → u = 1) ∧
      (0 < i → 0 < u ∧ u ∣ OMA.S_oeis_a400506.primorial (i+1) ∧ Nat.Prime (OMA.S_oeis_a400506.primorial (i+1)/u-u)) ∧
      (0 < v ∧ v ∣ OMA.S_oeis_a400506.primorial (i+1) ∧ Nat.Prime (OMA.S_oeis_a400506.primorial (i+1)/v+v)) ∧
      u+v < 2*Nat.nth Nat.Prime i ∧
      (∀ d : ℕ, 0 < d → d ∣ OMA.S_oeis_a400506.primorial (i+1) → d < u →
      ∃ q : ℕ, q.Prime ∧ Nat.nth Nat.Prime i < q ∧
        d*q^2 ≤ OMA.S_oeis_a400506.primorial (i+1)-d^2 ∧ q ∣ OMA.S_oeis_a400506.primorial (i+1)-d^2) := by
  classical
  by_cases hi : 3 ≤ i
  · let p := Nat.nth Nat.Prime i
    let P := OMA.S_oeis_a400506.primorial (i+1)
    have hp : 2 ≤ p := (Nat.prime_nth_prime i).two_le
    have hex : ∃ d : ℕ, 0 < d ∧ d ∣ P ∧ d < 2*p ∧ Nat.Prime (P/d-d) := by
      by_contra hne
      apply h i hi (2*p) (by omega) le_rfl
      constructor
      · intro d hd hv ht
        exact minus_block hi hd hv ht (fun e => hne ⟨d,hd,hv,ht,e⟩)
      · intro d hd _ ht
        change d+2*p < 2*p at ht
        omega
    let u := Nat.find hex
    obtain ⟨hu, hv, ht, hprime⟩ := Nat.find_spec hex
    have hb : ∀ d : ℕ, 0 < d → d ∣ P → d < u →
        ∃ q : ℕ, q.Prime ∧ p < q ∧ d*q^2 ≤ P-d^2 ∧ q ∣ P-d^2 := by
      intro d hd hdv hdu
      exact minus_block hi hd hdv (hdu.trans ht)
        (fun e => Nat.find_min hex hdu ⟨hd,hdv,hdu.trans ht,e⟩)
    have hex' : ∃ v : ℕ, 0 < v ∧ v ∣ P ∧ Nat.Prime (P/v+v) ∧ v+u < 2*p := by
      by_contra hne
      apply h i hi u hu ht.le
      refine ⟨hb, ?_⟩
      intro d hd hdv hdu
      exact plus_block hi hd hdv ((Nat.le_add_right d u).trans_lt hdu)
        (fun e => hne ⟨d,hd,hdv,e,hdu⟩)
    obtain ⟨v,hv',hvP,hvp,hs⟩ := hex'
    exact ⟨u,v,fun he => by omega,fun _ => ⟨hu,hv,hprime⟩,⟨hv',hvP,hvp⟩,
      (Nat.add_comm u v).trans_lt hs,hb⟩
  · refine ⟨1,1,fun _ => rfl,?_,?_,?_,fun d hd _ he => by omega⟩ <;>
      interval_cases i <;>
      norm_num [OMA.S_oeis_a400506.primorial, prod_range_succ, Nat.nth_prime_zero_eq_two,
        Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five]

lemma distinct_roots {a b P q : ℕ}
    (hs : a+b < q) (hq : q.Prime) (ha' : a^2 ≤ P) (hb' : b^2 ≤ P)
    (hqa : q ∣ P-a^2) (hqb : q ∣ P-b^2) : a = b := by
  have h : a^2 ≡ b^2 [MOD q] :=
    ((Nat.modEq_iff_dvd' ha').mpr hqa).trans ((Nat.modEq_iff_dvd' hb').mpr hqb).symm
  have aux {x y : ℕ} (hxy : x < y) (he : x^2 ≡ y^2 [MOD q]) (hlt : x+y < q) : False := by
    have hd := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left hxy.le 2)).mp he
    rw [Nat.sq_sub_sq] at hd
    rcases hq.dvd_mul.mp hd with hv | hv
    · have := Nat.le_of_dvd (by omega : 0 < y+x) hv
      omega
    · have := Nat.le_of_dvd (by omega : 0 < y-x) hv
      omega
  exact le_antisymm (le_of_not_gt fun h' => aux h' h.symm (by omega))
    (le_of_not_gt fun h' => aux h' h hs)

lemma matching {i k u : ℕ} (hk : 2 ≤ k) (hku : Nat.nth Nat.Prime i < k*u)
    (hb : (∀ d : ℕ, 0 < d → d ∣ OMA.S_oeis_a400506.primorial (i+1) → d < u →
      ∃ q : ℕ, q.Prime ∧ Nat.nth Nat.Prime i < q ∧
        d*q^2 ≤ OMA.S_oeis_a400506.primorial (i+1)-d^2 ∧ q ∣ OMA.S_oeis_a400506.primorial (i+1)-d^2)) : (let p := Nat.nth Nat.Prime i
          let P := OMA.S_oeis_a400506.primorial (i+1)
          let D := {d : ℕ | 0 < d ∧ d ∣ P ∧ k*d ≤ p}
          ∃ f : ℕ → ℕ, Set.InjOn f D ∧ ∀ d ∈ D,
            (f d).Prime ∧ p < f d ∧ d*(f d)^2 ≤ P-d^2 ∧ f d ∣ P-d^2) := by
  let p := Nat.nth Nat.Prime i
  let P := OMA.S_oeis_a400506.primorial (i+1)
  let D := {d : ℕ | 0 < d ∧ d ∣ P ∧ k*d ≤ p}
  have h (d : ℕ) (hd : d ∈ D) := hb d hd.1 hd.2.1
    (lt_of_not_ge fun hle => hku.not_ge ((Nat.mul_le_mul_left k hle).trans hd.2.2))
  choose! f hf using h
  refine ⟨f,?_,hf⟩
  intro a ha b hb' he
  obtain ⟨hq,hpq,haq,hda⟩ := hf a ha
  obtain ⟨_,_,hbq,hdb⟩ := hf b hb'
  rw [← he] at hbq hdb
  have h1 := (Nat.mul_le_mul_right a hk).trans ha.2.2
  have h2 := (Nat.mul_le_mul_right b hk).trans hb'.2.2
  have h3 := Nat.mul_pos ha.1 (Nat.pow_pos (n := 2) hq.pos)
  have h4 := Nat.mul_pos hb'.1 (Nat.pow_pos (n := 2) hq.pos)
  exact distinct_roots (by omega) hq (by omega) (by omega) hda hdb

open Real in
lemma count_growth : ∀ᶠ x : ℕ in atTop,
    2 * Nat.primeCounting x < Nat.primeCounting (64*x) := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ) < 1))
  obtain ⟨m,hm⟩ := exists_nat_gt b
  filter_upwards [eventually_ge_atTop (max 64 m)] with x hx
  have hx' : (64:ℝ) ≤ x := by exact_mod_cast (le_max_left 64 m).trans hx
  have hx0 : (0:ℝ) < x := by linarith
  have hl : 0 < log (x:ℝ) := log_pos (by linarith)
  have hl' : 0 < log (64*(x:ℝ)) := log_pos (by linarith)
  have hu := hb (x:ℝ) (hm.le.trans (by exact_mod_cast (le_max_right 64 m).trans hx))
  rw [Nat.floor_natCast, le_div_iff₀ hl] at hu
  have hlow := Chebyshev.pi_ge (64*x)
  push_cast at hlow
  rw [div_le_iff₀ hl'] at hlow
  have hlog : log (64*(x:ℝ)) ≤ 2*log (x:ℝ) := by
    rw [log_mul (by norm_num) hx0.ne']
    linarith [log_le_log (by norm_num : (0:ℝ) < 64) hx']
  have hrem : log (64*(x:ℝ)+1) ≤ 2*(x:ℝ) := by
    calc
      _ ≤ log (65*(x:ℝ)) := log_le_log (by positivity) (by linarith)
      _ = log 65 + log (x:ℝ) := log_mul (by norm_num) hx0.ne'
      _ ≤ _ := by linarith [log_le_sub_one_of_pos hx0,
        log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 65)]
  have hsmall : (Nat.primeCounting x:ℝ) * log (x:ℝ) ≤ 4*(x:ℝ) := by
    apply hu.trans
    exact mul_le_mul_of_nonneg_right
      (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]) hx0.le
  have hbig := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) (Nat.primeCounting (64*x)))
  have hr : 2 * (Nat.primeCounting x:ℝ) < Nat.primeCounting (64*x) := by
    apply lt_of_mul_lt_mul_right _ hl.le
    linarith [mul_lt_mul_of_pos_right log_two_gt_d9 hx0]
  exact_mod_cast hr

lemma prime_half : ∀ᶠ N : ℕ in atTop,
    Nat.nth Nat.Prime N ≤ 64 * Nat.nth Nat.Prime (N/2) := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp count_growth
  filter_upwards [eventually_ge_atTop (2*b)] with N hN
  let m := N/2
  let p := Nat.nth Nat.Prime m
  have hp : Nat.primeCounting p = m+1 := by
    unfold Nat.primeCounting Nat.primeCounting' p
    rw [Nat.count_succ, if_pos (Nat.prime_nth_prime m), Nat.count_nth_of_infinite
      Nat.infinite_setOfPred_prime]
  have hn : Nat.nth Nat.Prime N ≤ 64*p := by
    have h := hb p ((show b ≤ m+2 by unfold m; omega).trans (Nat.add_two_le_nth_prime m))
    rw [hp] at h
    by_contra! hlt
    have h' : Nat.primeCounting (64*p) ≤ N := by
      exact (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mpr hlt
    unfold m at h
    omega
  exact hn

lemma prime_mass : ∀ᶠ N : ℕ in atTop,
    N * Nat.nth Nat.Prime N ≤ 128 * ∑ i ∈ range N, Nat.nth Nat.Prime i := by
  filter_upwards [prime_half] with N hn
  let m := N/2
  let p := Nat.nth Nat.Prime m
  have hsum : (N-m)*p ≤ ∑ i ∈ range N, Nat.nth Nat.Prime i := by
    calc
      _ = ∑ _i ∈ Ico m N, p := by rw [sum_const, smul_eq_mul, Nat.card_Ico]
      _ ≤ ∑ i ∈ Ico m N, Nat.nth Nat.Prime i :=
        sum_le_sum (fun i hi => ps.monotone (mem_Ico.mp hi).1)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (fun i hi => mem_range.mpr (mem_Ico.mp hi).2) (by intros; omega)
  calc
    _ ≤ (2*(N-m))*(64*p) := Nat.mul_le_mul (by unfold m; omega) hn
    _ = 128*((N-m)*p) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hsum

lemma mean_estimate (h : H2) (u : ℕ → ℕ)
    (hu : ∀ i, u i ≤ 2 * Nat.nth Nat.Prime i)
    (hb : ∀ i, (∀ d : ℕ, 0 < d → d ∣ OMA.S_oeis_a400506.primorial (i+1) → d < u i →
      ∃ q : ℕ, q.Prime ∧ Nat.nth Nat.Prime i < q ∧
        d*q^2 ≤ OMA.S_oeis_a400506.primorial (i+1)-d^2 ∧ q ∣ OMA.S_oeis_a400506.primorial (i+1)-d^2)) (k : ℕ) (hk : 2 ≤ k) :
    ∀ᶠ N : ℕ in atTop, k * (∑ i ∈ range N, u i) ≤
      2 * ∑ i ∈ range N, Nat.nth Nat.Prime i := by
  filter_upwards [prime_mass, h k hk (256*k)] with N hmass hbad
  let s := (range N).filter (fun i => Nat.nth Nat.Prime i < k*u i)
  have hs : 256*k*s.card ≤ N := hbad s (filter_subset _ _)
    (fun i hi => matching hk (mem_filter.mp hi).2 (hb i))
  have herr : s.card * (k*(2*Nat.nth Nat.Prime N)) ≤
      ∑ i ∈ range N, Nat.nth Nat.Prime i := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 128)
    calc
      _ = 256*k*s.card * Nat.nth Nat.Prime N := by ring
      _ ≤ _ := (Nat.mul_le_mul_right _ hs).trans hmass
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ range N, (Nat.nth Nat.Prime i +
        if Nat.nth Nat.Prime i < k*u i then k*(2*Nat.nth Nat.Prime N) else 0) := by
      apply sum_le_sum
      intro i hi
      split
      · exact le_add_left (Nat.mul_le_mul_left k ((hu i).trans
          (Nat.mul_le_mul_left 2 (ps.monotone (mem_range.mp hi).le))))
      · omega
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul]
      exact (Nat.add_le_add_left herr _).trans_eq (two_mul _).symm

lemma ratio_limit (u : ℕ → ℕ)
    (h : ∀ k : ℕ, 2 ≤ k → ∀ᶠ N : ℕ in atTop, k * (∑ i ∈ range N, u i) ≤
      2 * ∑ i ∈ range N, Nat.nth Nat.Prime i) :
    Tendsto (fun N : ℕ => (∑ i ∈ range N, (u i : ℝ)) /
      (∑ i ∈ range N, (Nat.nth Nat.Prime i : ℝ))) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨k,hk⟩ := exists_nat_gt (2/ε + 2)
  have hk' : 2 ≤ k := by
    have h' : (2:ℝ) ≤ k := by linarith [show (0:ℝ) < 2/ε by positivity]
    exact_mod_cast h'
  have hk0 : (0:ℝ) < k := by positivity
  filter_upwards [h k hk'] with N hN
  have hr : (k:ℝ) * (∑ i ∈ range N, (u i : ℝ)) ≤
      2 * ∑ i ∈ range N, (Nat.nth Nat.Prime i : ℝ) := by exact_mod_cast hN
  let P := ∑ i ∈ range N, (Nat.nth Nat.Prime i : ℝ)
  have hP : 0 ≤ P := by unfold P; positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  by_cases hz : P = 0
  · change (∑ i ∈ range N, (u i : ℝ)) / P < ε
    rwa [hz, div_zero]
  have hlt : (2:ℝ)/ε < k := by linarith
  rw [div_lt_iff₀ (lt_of_le_of_ne hP (Ne.symm hz))]
  apply lt_of_mul_lt_mul_left _ hk0.le
  exact hr.trans_lt (by rw [← mul_assoc]; exact
    mul_lt_mul_of_pos_right ((div_lt_iff₀ he).mp hlt) (lt_of_le_of_ne hP (Ne.symm hz)))

theorem main : H1 → H2 → OMA.R_oeis_a400506_R1.H1 := by
  intro h1 h2
  choose u v h0 hu hv hs hb using witnesses h1
  refine ⟨fun n => u (n-1),fun n => v (n-1),⟨h0 0 rfl,?_⟩,?_,?_,?_⟩
  · rintro (_ | n) hn
    · omega
    · exact hu n (by omega)
  · rintro (_ | n) hn
    · omega
    · exact hv n
  · rintro (_ | n) hn
    · omega
    · exact hs n
  · exact ratio_limit u (mean_estimate h2 u
      (fun i => (Nat.le_add_right _ _).trans (hs i).le) hb)

/-- The sieve conditions are necessary as well. First, a prime value
cannot support an obstruction on its own side. -/
lemma exclude {i q d x : ℕ} (hq : q.Prime) (h : Nat.nth Nat.Prime i < q)
    (hd : 0 < d) (hv : d ∣ OMA.S_oeis_a400506.primorial (i+1)) (hx : x.Prime)
    (hsize : d*q^2 ≤ d*x) (hdiv : q ∣ d*x) : False := by
  have hn : ¬ q ∣ d := by
    intro he
    obtain ⟨j,hj,hqj⟩ := (hq.prime.dvd_finsetProd_iff (S := range (i+1))
      (Nat.nth Nat.Prime)).mp (he.trans hv)
    exact h.not_ge ((Nat.le_of_dvd (Nat.prime_nth_prime j).pos hqj).trans
      (ps.monotone (Nat.le_of_lt_succ (mem_range.mp hj))))
  have e : q = x := ((Nat.dvd_prime hx).mp ((hq.dvd_mul.mp hdiv).resolve_left hn)).resolve_left hq.ne_one
  have hl := (Nat.mul_le_mul_left_iff hd).mp hsize
  rw [← e, sq] at hl
  nlinarith [hq.two_le]

lemma prime_scale (r : ℕ) :
    ∀ᶠ N : ℕ in atTop, Nat.nth Nat.Prime N ≤ 64^r * Nat.nth Nat.Prime (N/2^r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨b,hb⟩ := eventually_atTop.mp ih
    filter_upwards [prime_half, eventually_ge_atTop (b*2)] with N hn hN
    have h := hb (N/2) ((Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr hN)
    rw [Nat.div_div_eq_div_mul, ← pow_succ'] at h
    rw [pow_succ' 64, mul_assoc]
    exact hn.trans (Nat.mul_le_mul_left _ h)

lemma small_sum {a : ℕ → ℕ}
    (ha : Tendsto (fun N : ℕ => (∑ i ∈ range N, (a i : ℝ)) /
      (∑ i ∈ range N, (Nat.nth Nat.Prime i : ℝ))) atTop (𝓝 0)) (K : ℕ) :
    ∀ᶠ N : ℕ in atTop, K * (∑ i ∈ range N, a i) ≤ N * Nat.nth Nat.Prime N := by
  filter_upwards [ha.eventually_lt_const (show (0:ℝ) < 1 / (K+1:ℝ) by positivity),
      eventually_ge_atTop 1] with N h hN
  have hp : (0:ℝ) < ∑ i ∈ range N, (Nat.nth Nat.Prime i : ℝ) :=
    sum_pos (fun i _ => by exact_mod_cast (Nat.prime_nth_prime i).pos)
      ⟨0,mem_range.mpr hN⟩
  rw [div_lt_div_iff₀ hp (by positivity), one_mul, mul_comm] at h
  have h' : (K+1) * (∑ i ∈ range N, a i) < ∑ i ∈ range N, Nat.nth Nat.Prime i := by
    exact_mod_cast h
  apply (Nat.mul_le_mul_right _ (Nat.le_succ K)).trans
  apply h'.le.trans
  simpa using (sum_le_sum (s := range N) (f := Nat.nth Nat.Prime)
    (g := fun _ => Nat.nth Nat.Prime N) (fun i hi => ps.monotone (mem_range.mp hi).le))

lemma sparse {a : ℕ → ℕ}
    (ha : Tendsto (fun N : ℕ => (∑ i ∈ range N, (a i : ℝ)) /
      (∑ i ∈ range N, (Nat.nth Nat.Prime i : ℝ))) atTop (𝓝 0)) (k L : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ s : Finset ℕ, s ⊆ range N →
      (∀ i ∈ s, 0 < i → Nat.nth Nat.Prime i ≤ k*a i) → L*s.card ≤ N := by
  let r := 2*L
  filter_upwards [small_sum ha (2*L*k*64^r), prime_scale r, eventually_ge_atTop (2^r)]
    with N hsum hp hN
  intro s hs he
  let m := N/2^r
  have hm : 0 < m := Nat.div_pos hN (by positivity)
  have hshort : 2*L*m ≤ N :=
    (Nat.mul_le_mul_right m (Nat.lt_two_pow_self (n := r)).le).trans (Nat.mul_div_le _ _)
  let t := s.filter (fun i => m ≤ i)
  have ht : t ⊆ range N := (filter_subset _ _).trans hs
  have hmass : t.card * Nat.nth Nat.Prime m ≤ k*(∑ i ∈ range N, a i) := by
    rw [mul_sum]
    calc
      _ = ∑ _i ∈ t, Nat.nth Nat.Prime m := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ t, k*a i := by
        apply sum_le_sum
        intro i hi
        obtain ⟨hi,hm'⟩ := mem_filter.mp hi
        exact (ps.monotone hm').trans (he i hi (hm.trans_le hm'))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg ht (by intros; omega)
  have hb : 2*L*t.card ≤ N := by
    apply (Nat.mul_le_mul_right_iff (show 0 < 64^r * Nat.nth Nat.Prime m from
      Nat.mul_pos (by positivity) (Nat.prime_nth_prime m).pos)).mp
    calc
      _ = (2*L*64^r)*(t.card * Nat.nth Nat.Prime m) := by ring
      _ ≤ (2*L*64^r)*(k*(∑ i ∈ range N, a i)) := Nat.mul_le_mul_left _ hmass
      _ = (2*L*k*64^r)*(∑ i ∈ range N, a i) := by ring
      _ ≤ _ := hsum.trans (Nat.mul_le_mul_left _ hp)
  have hc : s.card ≤ t.card+m := by
    rw [← card_filter_add_card_filter_not (s := s) (fun i => m ≤ i)]
    apply Nat.add_le_add_left
    apply le_trans _ (card_range m).le
    exact card_le_card (fun i hi => mem_range.mpr (lt_of_not_ge (mem_filter.mp hi).2))
  have hh := Nat.mul_le_mul_left L hc
  rw [mul_add] at hh
  rw [mul_assoc] at hshort hb
  omega

lemma necessary (h : OMA.R_oeis_a400506_R1.H1) : H1 ∧ H2 := by
  obtain ⟨u,v,⟨_,hu⟩,hv,hs,hr⟩ := h
  have minus (i : ℕ) (hi : 0 < i) (q : ℕ) (hq : q.Prime) (hp : Nat.nth Nat.Prime i < q)
      (hsize : u (i+1)*q^2 ≤ OMA.S_oeis_a400506.primorial (i+1) - u (i+1)^2)
      (hdiv : q ∣ OMA.S_oeis_a400506.primorial (i+1) - u (i+1)^2) : False := by
    obtain ⟨hd,hv',hx⟩ := hu (i+1) (by omega)
    apply exclude hq hp hd hv' hx
    · rwa [Nat.mul_sub, Nat.mul_div_cancel' hv', ← sq]
    · rwa [Nat.mul_sub, Nat.mul_div_cancel' hv', ← sq]
  constructor
  · intro i hi _ _ t _ _ hbad
    obtain ⟨hd,hdv,_⟩ := hu (i+1) (by omega)
    by_cases he : u (i+1) < t
    · obtain ⟨q,hq,hp,hsize,hdiv⟩ := hbad.1 _ hd hdv he
      exact minus i (by omega) q hq hp hsize hdiv
    · have hl : v (i+1)+t < 2*Nat.nth Nat.Prime i := by
        have := hs (i+1) (by omega)
        rw [Nat.add_sub_cancel] at this
        omega
      obtain ⟨hpos,hv',hx⟩ := hv (i+1) (by omega)
      obtain ⟨q,hq,hp,hsize,hdiv⟩ := hbad.2 _ hpos hv' hl
      apply exclude hq hp hpos hv' hx
      · rw [Nat.left_distrib, Nat.mul_div_cancel' hv', ← sq]
        exact hsize
      · rw [Nat.left_distrib, Nat.mul_div_cancel' hv', ← sq]
        exact hdiv
  · intro k _ L
    filter_upwards [sparse (a := fun i => u (i+1)) hr k L] with N hN
    intro s hsub he
    apply hN s hsub
    intro i hi hip
    obtain ⟨hd,hdv,_⟩ := hu (i+1) (by omega)
    obtain ⟨f,_,hf⟩ := he i hi
    by_contra! hlt
    obtain ⟨hq,hp,hsize,hdiv⟩ := hf _ ⟨hd,hdv,hlt.le⟩
    exact minus i hip _ hq hp hsize hdiv

end OMA.R_oeis_a400506_R1_H1_R1
