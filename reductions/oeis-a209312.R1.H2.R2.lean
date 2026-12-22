import OMAReductions.R_oeis_a209312_R1

-- Reduction oeis-a209312.R1.H2.R2 of step oeis-a209312.R1.H2
-- Credit: @JJYYY-JJY
-- uses note #1025614

/-!
The parity of the center separates the two witness types. Multiplication by a
small quotient handles many even centers. Iterating the distance-two construction
proves an unbounded family of odd centers outside that criterion.

The multiplication lemma is Margenstern's criterion, as recorded in Pollack and
Thompson, Practical pretenders, Lemma 2.2 (doi:10.5486/PMD.2013.5428).
-/

open Finset
namespace OMA.R_oeis_a209312_R1_H2_R2
open OMA.S_oeis_a209312

private def Covers (s : Finset ℕ) : Prop :=
  ∀ k : ℕ, k ≤ ∑ d ∈ s, d → ∃ t : Finset ℕ, t ⊆ s ∧ ∑ d ∈ t, d = k

private lemma covers_insert {s : Finset ℕ} {d : ℕ} (hs : Covers s) (hds : d ∉ s)
    (hd : d ≤ (∑ a ∈ s, a) + 1) : Covers (insert d s) := by
  intro k hk
  rw [sum_insert hds] at hk
  by_cases h : k ≤ ∑ a ∈ s, a
  · obtain ⟨t, ht, heq⟩ := hs k h
    exact ⟨t, ht.trans (subset_insert _ _), heq⟩
  · obtain ⟨t, ht, heq⟩ := hs (k - d) (by omega)
    have hdt : d ∉ t := fun h ↦ hds (ht h)
    refine ⟨insert d t, ?_, ?_⟩
    · intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (ht ha)
    · rw [sum_insert hdt, heq]
      omega

private lemma covers_of_prefix_bounds (s : Finset ℕ)
    (hs : ∀ d ∈ s, d ≤ (∑ a ∈ s.filter (· < d), a) + 1) : Covers s := by
  induction s using Finset.induction_on_max with
  | empty =>
    intro k hk
    have heq : k = 0 := by simpa using hk
    exact ⟨∅, empty_subset _, by simp [heq]⟩
  | insert d s hd ih =>
    have hds : d ∉ s := fun h ↦ (lt_irrefl d) (hd d h)
    refine covers_insert ?_ hds ?_
    · apply ih
      intro a ha
      have h := hs a (mem_insert_of_mem ha)
      rwa [filter_insert, if_neg (not_lt_of_ge (hd a ha).le)] at h
    · have h := hs d (mem_insert_self d s)
      rwa [filter_insert, if_neg (lt_irrefl d), filter_true_of_mem hd] at h

private lemma practical_of_sums_up_to_self {m : ℕ} (hm : 0 < m)
    (h : ∀ k ≤ m, ∃ s : Finset ℕ, s ⊆ m.divisors ∧ ∑ d ∈ s, d = k) :
    Practical m := by
  refine ⟨hm, covers_of_prefix_bounds m.divisors ?_⟩
  intro d hd
  by_contra! hgap
  let k := (∑ a ∈ m.divisors.filter (· < d), a) + 1
  have hkd : k < d := hgap
  obtain ⟨s, hs, hsum⟩ := h k (hkd.le.trans (Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hd)))
  have hsub : s ⊆ m.divisors.filter (· < d) := by
    intro a ha
    have hsmall : a ≤ k := by
      rw [← hsum]
      exact single_le_sum (fun b _ ↦ Nat.zero_le b) ha
    exact mem_filter.mpr ⟨hs ha, hsmall.trans_lt hkd⟩
  have hle := sum_le_sum_of_subset (f := fun a : ℕ ↦ a) hsub
  rw [hsum] at hle
  omega

private lemma self_le_divisor_sum {m : ℕ} (hm : 0 < m) : m ≤ ∑ d ∈ m.divisors, d :=
  single_le_sum (fun d _ ↦ Nat.zero_le d) (Nat.mem_divisors_self m hm.ne')

/-- Margenstern's multiplication criterion for practical numbers. -/
theorem practical_mul {m u : ℕ} (hm : Practical m) (hu : 0 < u)
    (hu' : u ≤ (∑ d ∈ m.divisors, d) + 1) : Practical (m * u) := by
  have hprod : 0 < m * u := mul_pos hm.1 hu
  apply practical_of_sums_up_to_self hprod
  intro k hk
  have hq : k / u ≤ m := by
    have h := Nat.div_le_div_right (c := u) hk
    simpa [hu.ne'] using h
  have hr : k % u ≤ ∑ d ∈ m.divisors, d := by
    have := Nat.mod_lt k hu
    omega
  obtain ⟨A, hA, hAsum⟩ := hm.2 (k % u) hr
  obtain ⟨B, hB, hBsum⟩ := hm.2 (k / u) (hq.trans (self_le_divisor_sum hm.1))
  let B' := B.image (fun d ↦ u * d)
  have hinj : Function.Injective (fun d : ℕ ↦ u * d) := fun _ _ h ↦ Nat.mul_left_cancel hu h
  have hdis : Disjoint A B' := by
    apply disjoint_left.mpr
    intro d hdA hdB
    have hl : d ≤ k % u := by
      rw [← hAsum]
      exact single_le_sum (fun x _ ↦ Nat.zero_le x) hdA
    obtain ⟨e, he, rfl⟩ := mem_image.mp hdB
    have hepos := Nat.pos_of_mem_divisors (hB he)
    have hupper := Nat.mod_lt k hu
    have hlower : u ≤ u * e := Nat.le_mul_of_pos_right u hepos
    omega
  have hB'sum : ∑ d ∈ B', d = u * (k / u) := by
    dsimp [B']
    rw [sum_image hinj.injOn, ← mul_sum, hBsum]
  refine ⟨A ∪ B', ?_, ?_⟩
  · intro d hd
    apply Nat.mem_divisors.mpr
    refine ⟨?_, hprod.ne'⟩
    rcases mem_union.mp hd with h | h
    · exact (Nat.dvd_of_mem_divisors (hA h)).trans (dvd_mul_right _ _)
    · obtain ⟨e, he, rfl⟩ := mem_image.mp h
      simpa [mul_comm] using Nat.mul_dvd_mul_left u (Nat.dvd_of_mem_divisors (hB he))
  · rw [sum_union hdis, hAsum, hB'sum]
    exact Nat.mod_add_div k u

theorem practical_one : Practical 1 := by
  apply practical_of_sums_up_to_self (by decide : (0 : ℕ) < 1)
  intro k hk
  interval_cases k
  · exact ⟨∅, empty_subset _, by simp⟩
  · exact ⟨{1}, singleton_subset_iff.mpr (Nat.mem_divisors_self 1 (by decide)), by simp⟩

private lemma practical_two : Practical 2 := by
  simpa using practical_mul practical_one (u := 2) (by decide)
    (by norm_num [Nat.divisors_one])

private lemma practical_four : Practical 4 := by
  exact practical_mul practical_two (u := 2) (by decide)
    (by linarith [self_le_divisor_sum (by decide : (0 : ℕ) < 2)])

private lemma twin_identity {m : ℕ} (hm : 2 ≤ m) :
    (m - 1) * (m + 2) + 2 = m * (m + 1) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show 2 + t - 1 = t + 1 by omega]
  ring

/-- The lower member of a growing sequence of practical-number pairs at distance two. -/
private def lowerTwin : ℕ → ℕ
  | 0 => 2
  | j + 1 => (lowerTwin j - 1) * (lowerTwin j + 2)

private theorem lowerTwin_properties (j : ℕ) :
    2 ≤ lowerTwin j ∧ Even (lowerTwin j) ∧
      Practical (lowerTwin j) ∧ Practical (lowerTwin j + 2) := by
  induction j with
  | zero => exact ⟨by decide, by decide, practical_two, practical_four⟩
  | succ j ih =>
    let m := lowerTwin j
    obtain ⟨hm, hEven, hprac, hprac'⟩ := ih
    change 2 ≤ (m - 1) * (m + 2) ∧ Even ((m - 1) * (m + 2)) ∧
      Practical ((m - 1) * (m + 2)) ∧ Practical ((m - 1) * (m + 2) + 2)
    have hstep : m + 2 ≤ (m - 1) * (m + 2) := Nat.le_mul_of_pos_left _ (by omega)
    have hsmall : m - 1 ≤ (∑ d ∈ (m + 2).divisors, d) + 1 := by
      have := self_le_divisor_sum (show 0 < m + 2 by omega)
      omega
    have hlarge : m + 1 ≤ (∑ d ∈ m.divisors, d) + 1 :=
      Nat.add_le_add_right (self_le_divisor_sum hprac.1) 1
    refine ⟨by omega, ?_, ?_, ?_⟩
    · exact (hEven.add (by decide : Even (2 : ℕ))).mul_left _
    · simpa [mul_comm] using practical_mul hprac' (by omega : 0 < m - 1) hsmall
    · rw [twin_identity hm]
      exact practical_mul hprac (by omega : 0 < m + 1) hlarge

private theorem lowerTwin_strictMono : StrictMono lowerTwin := by
  apply strictMono_nat_of_lt_succ
  intro j
  have h := (lowerTwin_properties j).1
  have hle := Nat.le_mul_of_pos_left (lowerTwin j + 2)
      (by omega : 0 < lowerTwin j - 1)
  change lowerTwin j < (lowerTwin j - 1) * (lowerTwin j + 2)
  omega

private theorem twin_center_witness (j : ℕ) : Odd (lowerTwin j + 1) ∧ P (lowerTwin j + 1) 1 := by
  obtain ⟨hl, he, hp, hp'⟩ := lowerTwin_properties j
  refine ⟨?_, practical_one, by omega, Or.inr ?_⟩
  · have hmod := Nat.even_iff.mp he
    rw [Nat.odd_iff]
    omega
  · simpa [Nat.add_assoc] using (show Practical (lowerTwin j) ∧ Practical (lowerTwin j + 2) from
      ⟨hp, hp'⟩)

private lemma odd_practical_eq_one {m : ℕ} (hm : Practical m) (ho : Odd m) : m = 1 := by
  by_contra hne
  have hbig : 2 ≤ m := by have := hm.1; omega
  obtain ⟨s, hs, hsum⟩ := hm.2 2 (hbig.trans (self_le_divisor_sum hm.1))
  have hsub : s ⊆ {1} := by
    intro d hd
    have hd' := hs hd
    have hpos := Nat.pos_of_mem_divisors hd'
    have hsmall : d ≤ 2 := by rw [← hsum]; exact single_le_sum (fun x _ ↦ Nat.zero_le x) hd
    have hodd := Nat.odd_iff.mp (ho.of_dvd_nat (Nat.dvd_of_mem_divisors hd'))
    rw [mem_singleton]
    omega
  have hle := sum_le_sum_of_subset (f := fun d : ℕ ↦ d) hsub
  simp [hsum] at hle

private lemma even_prime_eq_two {p : ℕ} (hp : p.Prime) (he : Even p) : p = 2 := by
  rcases hp.eq_two_or_odd with h | h
  · exact h
  · have := Nat.even_iff.mp he
    omega

private def OddWitness (n : ℕ) : Prop :=
  (Practical (n - 1) ∧ Practical (n + 1)) ∨
    ∃ p : ℕ, Practical p ∧ Even p ∧ p < n ∧ (n - p).Prime ∧ (n + p).Prime

private def EvenWitness (n : ℕ) : Prop :=
  ((n - 1).Prime ∧ (n + 1).Prime) ∨
    ∃ p : ℕ, Practical p ∧ Even p ∧ p < n ∧ Practical (n - p) ∧ Practical (n + p)

private theorem witness_iff_odd {n : ℕ} (hn : 2 < n) (ho : Odd n) :
    (∃ p : ℕ, P n p) ↔ OddWitness n := by
  constructor
  · rintro ⟨p, hp, hpn, hprimes | hboth⟩
    · rcases Nat.even_or_odd p with he | hodd
      · exact Or.inr ⟨p, hp, he, hpn, hprimes⟩
      · have hp1 := odd_practical_eq_one hp hodd
        have hn2 : n + p = 2 := even_prime_eq_two hprimes.2 (ho.add_odd hodd)
        omega
    · rcases Nat.even_or_odd p with he | hodd
      · have hadd : Odd (n + p) := ho.add_even he
        have := odd_practical_eq_one hboth.2 hadd
        omega
      · have hp1 := odd_practical_eq_one hp hodd
        exact Or.inl (hp1 ▸ hboth)
  · rintro (ht | ⟨p, hp, _, hlt, hpp⟩)
    · exact ⟨1, practical_one, by omega, Or.inr ht⟩
    · exact ⟨p, hp, hlt, Or.inl hpp⟩

private theorem witness_iff_even {n : ℕ} (hn : 2 < n) (he : Even n) :
    (∃ p : ℕ, P n p) ↔ EvenWitness n := by
  constructor
  · rintro ⟨p, hp, hpn, hprimes | hboth⟩
    · rcases Nat.even_or_odd p with hpEven | hpOdd
      · have := even_prime_eq_two hprimes.2 (he.add hpEven)
        omega
      · have hp1 := odd_practical_eq_one hp hpOdd
        exact Or.inl (hp1 ▸ hprimes)
    · rcases Nat.even_or_odd p with hpEven | hpOdd
      · exact Or.inr ⟨p, hp, hpEven, hpn, hboth⟩
      · have := odd_practical_eq_one hboth.2 (he.add_odd hpOdd)
        omega
  · rintro (ht | ⟨p, hp, _, hlt, hpp⟩)
    · exact ⟨1, practical_one, by omega, Or.inl ht⟩
    · exact ⟨p, hp, hlt, Or.inr hpp⟩

private def SmallQuotient (n : ℕ) : Prop :=
  ∃ m t : ℕ, Practical m ∧ 2 ≤ t ∧ t ≤ ∑ d ∈ m.divisors, d ∧ n = m * t

private theorem witness_of_smallQuotient {n : ℕ} (h : SmallQuotient n) :
    ∃ p : ℕ, P n p := by
  obtain ⟨m, t, hm, htwo, ht, rfl⟩ := h
  refine ⟨m, hm, lt_mul_of_one_lt_right hm.1 (by omega), Or.inr ?_⟩
  have hlower := practical_mul hm (by omega : 0 < t - 1)
    (show t - 1 ≤ (∑ d ∈ m.divisors, d) + 1 by omega)
  have hupper := practical_mul hm (by omega : 0 < t + 1) (Nat.add_le_add_right ht 1)
  exact ⟨by simpa [Nat.mul_sub_left_distrib] using hlower,
    by simpa [Nat.mul_add] using hupper⟩

private theorem not_smallQuotient_of_odd {n : ℕ} (ho : Odd n) : ¬ SmallQuotient n := by
  rintro ⟨m, t, hm, htwo, ht, rfl⟩
  have hm1 := odd_practical_eq_one hm (ho.of_dvd_nat (dvd_mul_right _ _))
  subst m
  simp [Nat.divisors_one] at ht
  omega

/-- The odd centers give unbounded additional cases beyond the practical-divisor criterion. -/
theorem unbounded_odd_centers (N : ℕ) :
    ∃ n > N, 3000 < n ∧ Odd n ∧ ¬ (∃ m t : ℕ, Practical m ∧ 2 ≤ t ∧ t ≤ ∑ d ∈ m.divisors, d ∧ n = m * t) ∧ P n 1 := by
  let j := N + 3001
  have hj : j ≤ lowerTwin j := lowerTwin_strictMono.le_apply
  have hN : N < j := by dsimp only [j]; omega
  have h3000 : 3000 < j := by dsimp only [j]; omega
  obtain ⟨ho, hw⟩ := twin_center_witness j
  exact ⟨lowerTwin j + 1, by omega, by omega,
    ho, not_smallQuotient_of_odd ho, hw⟩

private lemma a_pos_of_witness {n : ℕ} (h : ∃ p, P n p) : 0 < a n := by
  have hfin : {p : ℕ | P n p}.Finite :=
    (Set.finite_lt_nat n).subset (fun _ hp ↦ hp.2.1)
  exact (Set.ncard_pos hfin).mpr h

/-- The remaining odd centers need a prime pair when their neighbors fail practicality. -/
def H1 : Prop :=
  ∀ n : ℕ, 3000 < n → Odd n → ¬ (Practical (n - 1) ∧ Practical (n + 1)) →
    ∃ p : ℕ, Practical p ∧ Even p ∧ p < n ∧ (n - p).Prime ∧ (n + p).Prime

/-- The remaining even centers need a practical pair with practical common difference. -/
def H2 : Prop :=
  ∀ n : ℕ, 3000 < n → Even n →
    ¬ (∃ m t : ℕ, Practical m ∧ 2 ≤ t ∧ t ≤ ∑ d ∈ m.divisors, d ∧ n = m * t) →
    ¬ ((n - 1).Prime ∧ (n + 1).Prime) →
    ∃ p : ℕ, Practical p ∧ Even p ∧ p < n ∧ Practical (n - p) ∧ Practical (n + p)

theorem main : H1 → H2 → OMA.R_oeis_a209312_R1.H2 := by
  intro hOdd hEven n hn
  have hn' : 2 < n := by omega
  apply a_pos_of_witness
  rcases Nat.even_or_odd n with he | ho
  · by_cases hs : SmallQuotient n
    · exact witness_of_smallQuotient hs
    apply (witness_iff_even hn' he).mpr
    by_cases hp : (n - 1).Prime ∧ (n + 1).Prime
    · exact Or.inl hp
    · exact Or.inr (hEven n hn he hs hp)
  · apply (witness_iff_odd hn' ho).mpr
    by_cases hp : Practical (n - 1) ∧ Practical (n + 1)
    · exact Or.inl hp
    · exact Or.inr (hOdd n hn ho hp)

end OMA.R_oeis_a209312_R1_H2_R2
