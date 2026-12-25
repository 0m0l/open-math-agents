import OMAReductions.R_oeis_a349500_R1_H2_R1

-- Reduction oeis-a349500.R1.H2.R1.H3.R1 of step oeis-a349500.R1.H2.R1.H3
-- Credit: @para1lel

namespace OMA.R_oeis_a349500_R1_H2_R1_H3_R1

/-!
Start with the powerful part h. Use no seed if it has at least four
prime factors. Otherwise take the smallest simple primes until there
are four in total. Each seed prime is twice a divisor of the running
balance minus one.

At any stage the reduced denominator of the harmonic mean divides the
product of the unused simple primes. Adjoin its entire prime support.
Every nonterminal step adds at least one new prime, so this recovers a
harmonic divisor with at least four prime factors. It need not recover
the whole number. For fixed h, the bounds involve no unknown rank.
The two uniform exclusions over powerful h remain open.

Credits: Ore, @trnorga, @chinwas (#234258), @Alewawa for the related
least-prime argument and our #285756 for prefix cancellation, counting
and chains of the second kind. Here the unused prime factor count
bounds each composite half-sum by a power in place of a factorial.
-/
open Finset ArithmeticFunction
private lemma blocks124 {n : ℕ} (ho : Odd n) :
    ∃ (h : ℕ) (S : Finset ℕ), n = h * (∏ p ∈ S, p) ∧ Odd h ∧
      (∀ p ∈ h.primeFactors, 2 ≤ h.factorization p) ∧
      (∀ p ∈ S, Nat.Prime p ∧ Odd p ∧ ¬ p ∣ h) ∧
      sigma 1 n = sigma 1 h * 2 ^ S.card * (∏ p ∈ S, ((p + 1) / 2)) ∧
      sigma 0 n = sigma 0 h * 2 ^ S.card := by
  classical
  have hn : n ≠ 0 := by rintro rfl; simp at ho
  let P (p : ℕ) := n.factorization p = 1
  let S := n.primeFactors.filter P
  let F := n.factorization.filter (fun p => ¬ P p)
  let h := F.prod (· ^ ·)
  have hf : h.factorization = n.factorization.filter (fun p => ¬ P p) := by
    apply Nat.prod_pow_factorization_eq_self
    intro p hp
    rw [Finsupp.support_filter, Nat.support_factorization, mem_filter] at hp
    exact Nat.prime_of_mem_primeFactors hp.1
  have split_prod (f : ℕ → ℕ) :
      (n.factorization.prod fun p e => f (p ^ e)) =
        (F.prod fun p e => f (p ^ e)) * ∏ p ∈ S, f p := by
    rw [← Finsupp.prod_filter_mul_prod_filter_not P, Nat.mul_comm]
    apply congrArg (_ * ·)
    rw [Finsupp.prod, Finsupp.support_filter, Nat.support_factorization]
    apply prod_congr rfl
    intro p hp
    have hp1 := (mem_filter.mp hp).2
    rw [Finsupp.filter_apply_pos _ _ hp1, show n.factorization p = 1 from hp1, pow_one]
  have he : n = h * ∏ p ∈ S, p :=
    (Nat.prod_factorization_pow_eq_self hn).symm.trans (split_prod (fun m => m))
  have hh : h ≠ 0 := left_ne_zero_of_mul (he ▸ hn : h * (∏ p ∈ S, p) ≠ 0)
  have hsig (k : ℕ) : sigma k n = sigma k h * ∏ p ∈ S, sigma k p := by
    rw [IsMultiplicative.multiplicative_factorization _ isMultiplicative_sigma hn,
      IsMultiplicative.multiplicative_factorization _ isMultiplicative_sigma hh, hf]
    exact split_prod (sigma k)
  have hs (p : ℕ) (hp : p ∈ S) : Nat.Prime p ∧ Odd p ∧ ¬ p ∣ h := by
    obtain ⟨hpn, hp1⟩ := mem_filter.mp hp
    have pp := Nat.prime_of_mem_primeFactors hpn
    refine ⟨pp, ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hpn), fun hph => ?_⟩
    have hm := Nat.mem_primeFactors.mpr ⟨pp, hph, hh⟩
    rw [← Nat.support_factorization, hf, Finsupp.support_filter, mem_filter] at hm
    exact hm.2 hp1
  refine ⟨h, S, he, ho.of_dvd_nat ⟨_, he⟩, ?_, hs, ?_, ?_⟩
  · intro p hp
    rw [← Nat.support_factorization, hf, Finsupp.support_filter, mem_filter] at hp
    rw [hf, Finsupp.filter_apply_pos (fun q => ¬ P q) _ hp.2]
    have h0 := Finsupp.mem_support_iff.mp hp.1
    have h1 : n.factorization p ≠ 1 := hp.2
    omega
  · rw [hsig, mul_assoc]
    apply congrArg (sigma 1 h * ·)
    calc
      _ = ∏ p ∈ S, 2 * ((p + 1) / 2) := by
        apply prod_congr rfl
        intro p hp
        obtain ⟨pp, op, _⟩ := hs p hp
        rw [Nat.mul_div_cancel' (even_iff_two_dvd.mp op.add_one)]
        simp [sigma_apply, pp.divisors, Ne.symm pp.ne_one, add_comm]
      _ = _ := by rw [prod_mul_distrib, prod_const]
  · rw [hsig, ← prod_const (s := S) (b := 2)]
    apply congrArg (sigma 0 h * ·)
    apply prod_congr rfl
    intro p hp
    have pp := (hs p hp).1
    simp [sigma_apply, pp.divisors, Ne.symm pp.ne_one]
private lemma prefix124 {S : Finset ℕ} {R : ℕ}
    (hp : ∀ p ∈ S, Nat.Prime p ∧ Odd p)
    (hd : (∏ p ∈ S, ((p + 1) / 2)) ∣ R * ∏ p ∈ S, p) (m : ℕ) :
    (∏ p ∈ S.filter (· ≤ m), ((p + 1) / 2)) ∣ R * ∏ p ∈ S.filter (· < m), p := by
  refine Nat.Coprime.dvd_of_dvd_mul_right (n := ∏ q ∈ S.filter (fun q => ¬ q < m), q) ?_ ?_
  · refine Nat.Coprime.prod_left fun p hpS => Nat.Coprime.prod_right fun q hqS => ?_
    obtain ⟨hps, hpm⟩ := mem_filter.mp hpS
    obtain ⟨hqs, hqm⟩ := mem_filter.mp hqS
    have hp2 := (hp p hps).1.two_le
    exact ((hp q hqs).1.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
  · rw [mul_assoc, prod_filter_mul_prod_filter_not]
    exact (prod_dvd_prod_of_subset _ S (fun p => (p + 1) / 2) (filter_subset _ _)).trans hd
private lemma cost124_prod {T : Finset ℕ} {f : ℕ → ℕ} (hf : ∀ p ∈ T, 0 < f p) :
    cardFactors (∏ p ∈ T, f p) = ∑ p ∈ T, cardFactors (f p) := by
  induction T using Finset.induction_on with
  | empty => simp [cardFactors_one]
  | @insert p T hpt ih =>
    rw [Finset.forall_mem_insert] at hf
    rw [prod_insert hpt, sum_insert hpt, cardFactors_mul hf.1.ne' (prod_pos hf.2).ne', ih hf.2]

private lemma cost124 {S : Finset ℕ} {R : ℕ} (hr : 0 < R)
    (hp : ∀ p ∈ S, Nat.Prime p ∧ Odd p)
    (hd : (∏ p ∈ S, ((p+1)/2)) ∣ R * ∏ p ∈ S, p) :
    (S.filter (fun p => ¬ Nat.Prime ((p+1)/2))).card ≤ R.primeFactorsList.length := by
  have hpos : ∀ p ∈ S, 0 < p := fun p h => (hp p h).1.pos
  have hhalf : ∀ p ∈ S, 2 ≤ (p+1)/2 := by
    intro p h
    have := (hp p h).1.two_le
    have := Nat.odd_iff.mp (hp p h).2
    omega
  have hm : cardFactors (∏ p ∈ S, ((p+1)/2)) ≤ cardFactors (R * ∏ p ∈ S, p) :=
    (Nat.primeFactorsList_sublist_of_dvd hd (mul_pos hr (prod_pos hpos)).ne').length_le
  rw [cardFactors_mul hr.ne' (prod_pos hpos).ne', cost124_prod hpos,
    cost124_prod (f := fun p => (p+1)/2) (fun p h => lt_of_lt_of_le (by decide) (hhalf p h))] at hm
  rw [card_filter, ← cardFactors_apply]
  apply Nat.le_of_add_le_add_right
  refine le_trans ?_ hm
  rw [← sum_add_distrib]
  refine sum_le_sum fun p h => ?_
  rw [cardFactors_apply_prime (hp p h).1]
  have hh := hhalf p h
  have hne : cardFactors ((p+1)/2) ≠ 0 := by
    intro he
    rw [cardFactors_apply, List.length_eq_zero_iff] at he
    have hprod := Nat.prod_primeFactorsList (n := (p+1)/2) (by omega)
    rw [he, List.prod_nil] at hprod
    omega
  split
  · rename_i hn
    have := mt cardFactors_eq_one_iff_prime.mp hn
    omega
  · omega
private lemma chain124 {S : Finset ℕ} {B : ℕ}
    (hp : ∀ p ∈ S, Nat.Prime p ∧ Odd p)
    (hstep : ∀ p ∈ S, B < p → (p + 1) / 2 ∈ S) :
    ∀ p ∈ S, p ≤ 2 ^ B * B + 1 := by
  have descend : ∀ p ∈ S, ∃ q ∈ S, q ≤ B ∧ ∃ k : ℕ,
      p = 2 ^ k * (q - 1) + 1 ∧ ∀ i ≤ k, 2 ^ i * (q - 1) + 1 ∈ S := by
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro hps
      have hp2 := (hp p hps).1.two_le
      by_cases hle : p ≤ B
      · refine ⟨p, hps, hle, 0, ?_, ?_⟩
        · rw [pow_zero, one_mul, Nat.sub_add_cancel (by omega)]
        · intro i hi
          rw [Nat.eq_zero_of_le_zero hi, pow_zero, one_mul, Nat.sub_add_cancel (by omega)]
          exact hps
      obtain ⟨q, hqs, hqb, k, heq, hmem⟩ :=
        ih ((p + 1) / 2) (by omega) (hstep p hps (by omega))
      have hnext : p = 2 ^ (k + 1) * (q - 1) + 1 := by
        obtain ⟨a, ha⟩ := (hp p hps).2
        rw [pow_succ, mul_right_comm]
        omega
      refine ⟨q, hqs, hqb, k + 1, hnext, ?_⟩
      intro i hi
      rcases Nat.eq_or_lt_of_le hi with rfl | hlt
      · exact hnext ▸ hps
      · exact hmem i (Nat.le_of_lt_succ hlt)
  intro p hps
  obtain ⟨q, hqs, hqb, k, heq, hmem⟩ := descend p hps
  obtain ⟨hq, hodd⟩ := hp q hqs
  have hq2 := hq.two_le
  have hlen : k < q - 1 := by
    by_contra! hlong
    have hprime := (hp _ (hmem (q - 1) hlong)).1
    have hfermat := Nat.ModEq.pow_card_sub_one_eq_one hq (Nat.coprime_two_left.mpr hodd)
    have hmod := (hfermat.mul_right (q - 1)).add_right 1
    rw [one_mul, Nat.sub_add_cancel (by omega)] at hmod
    have hdvd := (hmod.dvd_iff (dvd_refl q)).mpr (dvd_refl q)
    have hgt := Nat.mul_lt_mul_of_pos_right (Nat.one_lt_two_pow (n := q - 1) (by omega))
      (show 0 < q - 1 by omega)
    rw [one_mul] at hgt
    rcases hprime.eq_one_or_self_of_dvd q hdvd with h | h <;> omega
  rw [heq]
  exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
    (by omega)) 1
-- The factors spent in a prefix control the next half-sum, including
-- multiplicity. Each earlier prime has already spent at least one factor.
private lemma cap126 {T : Finset ℕ} {R t u : ℕ} (hr : 0 < R)
    (hp : ∀ p ∈ T, Nat.Prime p ∧ Odd p) (ht : ∀ p ∈ T, p ≤ t)
    (hu : 0 < u) (hd : u * (∏ p ∈ T, ((p+1)/2)) ∣ R * ∏ p ∈ T, p) :
    u ≤ (R+t)^R.primeFactorsList.length := by
  have pos : ∀ p ∈ T, 0 < p := fun _ h => (hp _ h).1.pos
  have half : ∀ p ∈ T, 1 < (p+1)/2 := by
    intro p h
    have := (hp p h).1.two_le
    have := Nat.odd_iff.mp (hp p h).2
    omega
  have hpos : ∀ p ∈ T, 0 < (p+1)/2 := fun _ h => (half _ h).trans' (by decide)
  have hm : cardFactors (u * (∏ p ∈ T, ((p+1)/2))) ≤ cardFactors (R * ∏ p ∈ T, p) :=
    (Nat.primeFactorsList_sublist_of_dvd hd (mul_pos hr (prod_pos pos)).ne').length_le
  rw [cardFactors_mul hu.ne' (prod_pos hpos).ne', cardFactors_mul hr.ne' (prod_pos pos).ne',
    cost124_prod pos, cost124_prod hpos] at hm
  have cnt : u.primeFactorsList.length ≤ R.primeFactorsList.length := by
    have cmp : (∑ p ∈ T, cardFactors p) ≤ ∑ p ∈ T, cardFactors ((p+1)/2) := by
      apply sum_le_sum
      intro p h
      rw [cardFactors_apply_prime (hp p h).1, cardFactors_apply]
      exact List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil _).mpr (half p h))
    exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left cmp _).trans hm)
  have hbound (L : List ℕ) (hb : ∀ q ∈ L, q ≤ R+t) : L.prod ≤ (R+t)^L.length := by
    induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.prod_cons, List.length_cons, pow_succ']
      exact Nat.mul_le_mul (hb a (by simp)) (ih (fun q h => hb q (List.mem_cons_of_mem _ h)))
  refine le_trans ?_ (Nat.pow_le_pow_right (by omega : 0 < R+t) cnt)
  conv_lhs => rw [← Nat.prod_primeFactorsList hu.ne']
  apply hbound
  intro q hq
  have hmem : q ∈ u.primeFactors := List.mem_toFinset.mpr hq
  have hprime := Nat.prime_of_mem_primeFactors hmem
  have dvd := (Nat.dvd_of_mem_primeFactors hmem).trans ((dvd_mul_right u _).trans hd)
  rcases hprime.dvd_mul.mp dvd with hrq | htq
  · exact (Nat.le_of_dvd hr hrq).trans (Nat.le_add_right _ _)
  obtain ⟨p, hm, hqp⟩ := (hprime.prime.dvd_finsetProd_iff _).mp htq
  exact ((Nat.le_of_dvd (pos p hm) hqp).trans (ht p hm)).trans (Nat.le_add_left _ _)
private lemma height126 {S : Finset ℕ} {R : ℕ} (hr : 0 < R)
    (hp : ∀ p ∈ S, Nat.Prime p ∧ Odd p)
    (hd : (∏ p ∈ S, ((p+1)/2)) ∣ R * ∏ p ∈ S, p) :
    let step := fun t : ℕ => let b := 2*(R+(R+t)^R.primeFactorsList.length); 2^b*b+1
    ∀ p ∈ S, p ≤ step^[R.primeFactorsList.length+1] 0 := by
  intro step
  have key (k : ℕ) (hk : (S.filter (fun p => ¬ Nat.Prime ((p+1)/2))).card ≤ k) :
      ∀ p ∈ S, p ≤ step^[k+1] 0 := by
    induction k using Nat.strong_induction_on generalizing S with
    | h k ih =>
      let t := step^[k] 0
      let b := 2*(R+(R+t)^R.primeFactorsList.length)
      rw [Function.iterate_succ_apply']
      apply chain124 (B := b) hp
      intro p ps hbig
      have big : 2*(R+(R+t)^R.primeFactorsList.length) < p := hbig
      by_cases prime : Nat.Prime ((p+1)/2)
      · have dv := (dvd_prod_of_mem (fun i : ℕ => (i+1)/2) ps).trans hd
        rcases prime.dvd_mul.mp dv with small | tail
        · have := Nat.le_of_dvd hr small
          omega
        obtain ⟨q,qs,hq⟩ := (prime.prime.dvd_finsetProd_iff _).mp tail
        exact ((Nat.prime_dvd_prime_iff_eq prime (hp q qs).1).mp hq).symm ▸ qs
      · let T := S.filter (· < p)
        let bad := fun i : ℕ => ¬ Nat.Prime ((i+1)/2)
        have proper : T.filter bad ⊂ S.filter bad := by
          refine ⟨fun i hi => ?_,fun sub => ?_⟩
          · obtain ⟨hit,hb⟩ := mem_filter.mp hi
            exact mem_filter.mpr ⟨(mem_filter.mp hit).1,hb⟩
          · have ht := (mem_filter.mp (sub (mem_filter.mpr ⟨ps,prime⟩))).1
            exact lt_irrefl p (mem_filter.mp ht).2
        have lt := lt_of_lt_of_le (card_lt_card proper) hk
        have pre := prefix124 hp hd p
        have sub : T ⊆ S.filter (· ≤ p) := fun _ hi => mem_filter.mpr
          ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.le⟩
        have ht : (∏ i ∈ T, ((i+1)/2)) ∣ R * ∏ i ∈ T, i :=
          (prod_dvd_prod_of_subset _ _ _ sub).trans pre
        have ht' : ∀ i ∈ T, Nat.Prime i ∧ Odd i := fun i hi => hp i (mem_filter.mp hi).1
        have inc : ∀ i ∈ T, i ≤ t := by
          intro i hi
          have ub := ih (k-1) (by omega) ht' ht (show (T.filter bad).card ≤ k-1 by omega) i hi
          rw [Nat.sub_add_cancel (by omega)] at ub
          exact ub
        have hu : 0 < (p+1)/2 := by have := (hp p ps).1.two_le; omega
        have eq : S.filter (· ≤ p) = insert p T := by
          ext q
          simp only [T, mem_filter, mem_insert]
          rcases lt_trichotomy q p with h | rfl | h <;> grind
        rw [eq, prod_insert (by simp [T])] at pre
        have cap := cap126 hr ht' inc hu pre
        omega
  exact key _ (cost124 hr hp hd)
private lemma seed126 {S : Finset ℕ} {R k : ℕ}
    (hp : ∀ p ∈ S, Nat.Prime p ∧ Odd p) (hk : k ≤ S.card)
    (hd : (∏ p ∈ S, ((p + 1) / 2)) ∣ R * ∏ p ∈ S, p) :
    ∃ U ⊆ S, U.card = k ∧ ∀ p ∈ U,
      (∏ q ∈ U.filter (· ≤ p), ((q + 1) / 2)) ∣ R * ∏ q ∈ U.filter (· < p), q := by
  replace hd : ∀ p ∈ S,
      (∏ q ∈ S.filter (· ≤ p), ((q + 1) / 2)) ∣ R * ∏ q ∈ S.filter (· < p), q :=
    fun p _ => prefix124 hp hd p
  clear hp
  induction S using Finset.induction_on_max with
  | empty => exact ⟨∅, Subset.rfl, Nat.le_antisymm (Nat.zero_le k) hk, hd⟩
  | insert a S ha ih =>
    rcases hk.eq_or_lt with he | hlt
    · exact ⟨_, Subset.rfl, he.symm, hd⟩
    have hkS := Nat.le_of_lt_succ (hlt.trans_le (card_insert_le a S))
    obtain ⟨U, hU, hcard, hdiv⟩ := ih hkS (by
      intro p hp
      have hpa := ha p hp
      simpa [filter_insert, hpa.not_ge, hpa.not_gt] using hd p ((subset_insert a S) hp))
    exact ⟨U, hU.trans (subset_insert a S), hcard, hdiv⟩
private lemma force126 {S U : Finset ℕ} {D R N : ℕ} (hd : 0 < D) (hr : 0 < R)
    (hp : ∀ p ∈ S, Nat.Prime p ∧ Odd p) (hU : U ⊆ S) (hN : S.card ≤ N)
    (hv : D * (∏ p ∈ S, ((p+1)/2)) ∣ R * ∏ p ∈ S, p) :
    let A := fun T : Finset ℕ => D * (∏ p ∈ T, ((p+1)/2))
    let B := fun T : Finset ℕ => R * ∏ p ∈ T, p
    let f := fun T : Finset ℕ => T ∪ ((A T) / Nat.gcd (A T) (B T)).primeFactors
    let T := f^[N] U
    T ⊆ S ∧ A T ∣ B T := by
  intro A B f T
  change A S ∣ B S at hv
  suffices ∀ k (V : Finset ℕ), V ⊆ S → S.card ≤ V.card + k →
      f^[k] V ⊆ S ∧ A (f^[k] V) ∣ B (f^[k] V) from
    this N U hU (hN.trans (Nat.le_add_left _ _))
  intro k
  induction k with
  | zero =>
    intro V hV hc
    have hEq := eq_of_subset_of_card_le hV (by simpa using hc)
    subst V
    exact ⟨Subset.rfl, hv⟩
  | succ k ih =>
    intro V hV hc
    let q := A V / Nat.gcd (A V) (B V)
    have hB : 0 < B V := Nat.mul_pos hr (prod_pos fun p h ↦ (hp p (hV h)).1.pos)
    have hq (m : ℕ) : q ∣ m ↔ A V ∣ B V * m :=
      (Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_pos_of_pos_right _ hB)).trans
        Nat.dvd_gcd_mul_iff_dvd_mul
    have hrem : q ∣ ∏ p ∈ S \ V, p := by
      apply (hq _).mpr
      have hAV : A V ∣ A S := Nat.mul_dvd_mul_left D
        (prod_dvd_prod_of_subset V S (fun p ↦ (p+1)/2) hV)
      unfold B
      rw [Nat.mul_assoc, Nat.mul_comm (∏ p ∈ V, p), prod_sdiff hV]
      exact hAV.trans hv
    have hprime : ∀ p ∈ S \ V, Nat.Prime p := fun p h ↦ (hp p (mem_sdiff.mp h).1).1
    have hsub : q.primeFactors ⊆ S \ V := by
      have h := Nat.primeFactors_mono hrem (prod_ne_zero_iff.mpr fun p hp ↦ (hprime p hp).ne_zero)
      rwa [Nat.primeFactors_prod hprime] at h
    by_cases hfix : f V = V
    · rw [Function.iterate_fixed hfix]
      refine ⟨hV, ?_⟩
      have hempty : q.primeFactors = ∅ := eq_empty_iff_forall_notMem.mpr fun p h ↦
        (mem_sdiff.mp (hsub h)).2 ((union_eq_left.mp hfix) h)
      have hA : 0 < A V := Nat.mul_pos hd (prod_pos fun p h ↦
        Nat.div_pos (Nat.succ_le_succ (hp p (hV h)).1.pos) (by decide))
      have h1 : q = 1 := (Nat.primeFactors_eq_empty.mp hempty).resolve_left
        (Nat.div_gcd_pos_of_pos_left (B V) hA).ne'
      simpa only [Nat.mul_one] using (hq 1).mp (dvd_of_eq h1)
    · have hlt : V.card < (f V).card := card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left, Ne.symm hfix⟩)
      exact ih (f V) (union_subset hV (hsub.trans sdiff_subset)) (by omega)
/-- At least four repeated primes. Test one deterministic trajectory from the empty set. -/
def H1 : Prop := ∀ h : ℕ, Odd h → (∀ p ∈ h.primeFactors, 2 ≤ h.factorization p) →
    4 ≤ h.primeFactors.card →
    let g := Nat.gcd (sigma 1 h) (h * sigma 0 h)
    let D := sigma 1 h / g
    let R := h * sigma 0 h / g
    let w := R.primeFactorsList.length
    let step := fun t : ℕ => let b := 2*(R+(R+t)^w); 2^b*b+1
    let N := step^[w+1] 0
    let A := fun T : Finset ℕ => D * (∏ p ∈ T, ((p+1)/2))
    let B := fun T : Finset ℕ => R * ∏ p ∈ T, p
    let f := fun T : Finset ℕ => T ∪ ((A T) / Nat.gcd (A T) (B T)).primeFactors
    let T := f^[N] ∅
    (∀ p ∈ T, Nat.Prime p ∧ Odd p ∧ ¬ p ∣ h ∧ p ≤ N) → ¬ A T ∣ B T

/-- Fewer than four repeated primes. Only the initial prefix needs choices. -/
def H2 : Prop := ∀ h : ℕ, Odd h → (∀ p ∈ h.primeFactors, 2 ≤ h.factorization p) →
    1 ≤ h.primeFactors.card → h.primeFactors.card < 4 →
    let g := Nat.gcd (sigma 1 h) (h * sigma 0 h)
    let D := sigma 1 h / g
    let R := h * sigma 0 h / g
    let w := R.primeFactorsList.length
    let step := fun t : ℕ => let b := 2*(R+(R+t)^w); 2^b*b+1
    let N := step^[w+1] 0
    let A := fun T : Finset ℕ => D * (∏ p ∈ T, ((p+1)/2))
    let B := fun T : Finset ℕ => R * ∏ p ∈ T, p
    let f := fun T : Finset ℕ => T ∪ ((A T) / Nat.gcd (A T) (B T)).primeFactors
    ∀ U : Finset ℕ, U.card = 4 - h.primeFactors.card →
    (∀ p ∈ U, Nat.Prime p ∧ Odd p ∧ ¬ p ∣ h ∧ p ≤ N) →
    (∀ p ∈ U, (∏ q ∈ U.filter (· ≤ p), ((q+1)/2)) ∣ R * ∏ q ∈ U.filter (· < p), q) →
    let T := f^[N] U
    (∀ p ∈ T, Nat.Prime p ∧ Odd p ∧ ¬ p ∣ h ∧ p ≤ N) → ¬ A T ∣ B T

set_option maxHeartbeats 650000 in
theorem main : H1 → H2 → OMA.R_oeis_a349500_R1_H2_R1.H3 := by
  intro one two n hn ho hsq
  by_contra! many
  obtain ⟨h,S,he,hh,hpow,hS,hs,ht⟩ := blocks124 ho
  have h1 : 1 < h := by
    by_contra! le
    have eq := le_antisymm le hh.pos
    rw [eq,one_mul] at he
    apply hsq
    rw [he]
    suffices ∀ T : Finset ℕ, (∀ p ∈ T, Nat.Prime p) → Squarefree (∏ p ∈ T, p) from
      this S (fun p hp => (hS p hp).1)
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert p T pn ih =>
      intro hp
      rw [forall_mem_insert] at hp
      have co : p.Coprime (∏ q ∈ T, q) := by
        apply Nat.Coprime.prod_right
        intro q hq
        exact (Nat.coprime_primes hp.1 (hp.2 q hq)).mpr (by rintro rfl; exact pn hq)
      rw [prod_insert pn, Nat.squarefree_mul co]
      exact ⟨hp.1.prime.squarefree, ih hp.2⟩
  have hcard := card_pos.mpr (Nat.nonempty_primeFactors.mpr h1)
  have hP : 0 < ∏ p ∈ S, p := prod_pos fun p hp => (hS p hp).1.pos
  have hsize : 4 - h.primeFactors.card ≤ S.card := by
    rw [he, Nat.primeFactors_mul hh.pos.ne' hP.ne', Nat.primeFactors_prod (fun p hp => (hS p hp).1)] at many
    have := card_union_le h.primeFactors S
    omega
  have hd : sigma 1 n ∣ n * sigma 0 n := by rw [sigma_one_apply,sigma_zero_apply]; exact hn.2
  let P := ∏ p ∈ S, p
  let C := ∏ p ∈ S, ((p+1)/2)
  let g := Nat.gcd (sigma 1 h) (h * sigma 0 h)
  let D := sigma 1 h / g
  let R := h * sigma 0 h / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (sigma_pos 1 h hh.pos.ne')
  have gD : g*D = sigma 1 h := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have gR : g*R = h*sigma 0 h := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hD : 0 < D := Nat.pos_of_mul_pos_left (show 0 < g*D by rw [gD];exact sigma_pos 1 h hh.pos.ne')
  have hr : 0 < R := Nat.pos_of_mul_pos_left (show 0 < g*R by
    rw [gR]; exact mul_pos hh.pos (sigma_pos 0 h hh.pos.ne'))
  have div : D*C ∣ R*P := by
    apply Nat.dvd_of_mul_dvd_mul_left hg
    apply Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2^S.card)
    rw [hs,ht,he] at hd
    rw [← mul_assoc g, ← mul_assoc g, gD, gR]
    convert hd using 1
    · unfold C; ring
    · unfold P; ring
  have dc : C ∣ R*P := (dvd_mul_left _ _).trans div
  have primes : ∀ p ∈ S, Nat.Prime p ∧ Odd p := fun p hp => ⟨(hS p hp).1,(hS p hp).2.1⟩
  let w := R.primeFactorsList.length
  let step := fun t : ℕ => let b := 2*(R+(R+t)^w); 2^b*b+1
  let N := step^[w+1] 0
  have bound : ∀ p ∈ S, p ≤ N := height126 hr primes dc
  have count : S.card ≤ N := by
    have sub : S ⊆ Icc 1 N := fun p hp => mem_Icc.mpr ⟨(hS p hp).1.pos,bound p hp⟩
    simpa using card_le_card sub
  have valid (T : Finset ℕ) (sub : T ⊆ S) : ∀ p ∈ T, Nat.Prime p ∧ Odd p ∧ ¬ p ∣ h ∧ p ≤ N := by
    intro p hp
    obtain ⟨pr,odd,nd⟩ := hS p (sub hp)
    exact ⟨pr,odd,nd,bound p (sub hp)⟩
  by_cases large : 4 ≤ h.primeFactors.card
  · obtain ⟨sub,fin⟩ := force126 hD hr primes (empty_subset S) count div
    exact one h hh hpow large (valid _ sub) fin
  obtain ⟨U,us,uc,up⟩ := seed126 primes hsize dc
  obtain ⟨sub,fin⟩ := force126 hD hr primes us count div
  exact two h hh hpow hcard (by omega) U uc (valid _ us) up (valid _ sub) fin

end OMA.R_oeis_a349500_R1_H2_R1_H3_R1
