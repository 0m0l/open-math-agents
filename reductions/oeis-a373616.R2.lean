import OMAStatements.S_oeis_a373616

-- Reduction oeis-a373616.R2 of A373616: Positive integers that cannot be written as a sum of a practical number and a 13-gonal number.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a373616_R2

open OMA.S_oeis_a373616

/-- Certify the finite interval above the proposed last exception that was
checked computationally by Somu and Tran. -/
def H1 : Prop :=
  ∀ n : ℕ, 1612172 < n → n ≤ 10 ^ 8 →
    ∃ p k : ℕ, IsPractical p ∧ n = p + k * (11 * k - 9) / 2

/-- Beyond the finite check, a 13-gonal shift has a positive remainder with
 two stages of bounded prime factors, starting from its dyadic divisor. -/
def H2 : Prop :=
  ∀ n : ℕ, 10 ^ 8 < n → ∃ k a u v : ℕ, 0 < u ∧ 0 < v ∧
    (∀ q : ℕ, q.Prime → q ∣ u → q ≤ (∑ j ∈ (2 ^ a : ℕ).divisors, j) + 1) ∧
    (∀ q : ℕ, q.Prime → q ∣ v → q ≤ (∑ j ∈ ((2 ^ a : ℕ) * u).divisors, j) + 1) ∧
    n = 2 ^ a * u * v + k * (11 * k - 9) / 2

lemma obstruction {p m : ℕ} (hm : m < p)
    (h : ((Finset.range (m+1)).filter (fun d => d ∣ p)).sum id < m) : ¬ IsPractical p := by
  intro hpr
  rcases hpr.2 m hm with ⟨s, hs, hsum⟩
  have ht : s ⊆ (Finset.range (m+1)).filter (fun d => d ∣ p) := by
    intro d hd
    have hle : d ≤ ∑ j ∈ s, j := Finset.single_le_sum (fun i _ => Nat.zero_le i) hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), (Nat.mem_divisors.mp (hs hd)).1⟩
  have hle := Finset.sum_le_sum_of_subset (f := id) ht
  change (∑ j ∈ s, j) ≤ _ at hle
  rw [hsum] at hle
  exact (not_lt_of_ge hle) h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma table : ∀ k : Fin 542, let p := 1612172 - k.val * (11 * k.val - 9) / 2
    ∃ m ∈ ([2,4,8,16,32,64,128,181,256,373,512,745,1513,1525] : List ℕ),
      m < p ∧ ((Finset.range (m+1)).filter (fun d => d ∣ p)).sum id < m := by
  decide

lemma exception_1612172 : 1612172 ∈ S := by
  refine ⟨by decide, ?_⟩
  rintro ⟨p, k, hp, hn⟩
  have hk : k < 542 := by
    by_contra! h
    have h1 : 5953 ≤ 11*k-9 := by omega
    have h2 := Nat.mul_le_mul h h1
    omega
  obtain ⟨m, _, hmp, hsum⟩ := table ⟨k,hk⟩
  have he : 1612172 - k * (11*k-9) / 2 = p := by omega
  change m < 1612172 - k * (11*k-9) / 2 at hmp
  change ((Finset.range (m+1)).filter (fun d => d ∣ 1612172 - k*(11*k-9)/2)).sum id < m at hsum
  rw [he] at hmp hsum
  exact obstruction hmp hsum hp

-- Subset-sum and product lemmas adapted from @timzbinden08-afk's proof of oeis-a373421.R1.H2.R1.H1.
/-- Every number up to the total of a complete finset is a sum of some of its elements. -/
lemma complete_subsetSum (S : Finset ℕ) (hS : ∀ x ∈ S, x ≤ 1 + ∑ y ∈ S.filter (· < x), y) :
    ∀ N ≤ ∑ y ∈ S, y, ∃ T ⊆ S, ∑ y ∈ T, y = N := by
  induction S using Finset.induction_on_max with
  | empty =>
    intro N hN
    exact ⟨∅, Finset.empty_subset _, by simp at hN ⊢; omega⟩
  | insert M S hlt ih =>
    have hMS : M ∉ S := fun h => lt_irrefl _ (hlt M h)
    have hS' : ∀ x ∈ S, x ≤ 1 + ∑ y ∈ S.filter (· < x), y := by
      intro x hx
      have h1 := hS x (Finset.mem_insert_of_mem hx)
      have hxM := hlt x hx
      rwa [Finset.filter_insert, if_neg (by omega)] at h1
    have hM := hS M (Finset.mem_insert_self M S)
    rw [Finset.filter_insert, if_neg (lt_irrefl M), Finset.filter_true_of_mem hlt] at hM
    intro N hN
    rw [Finset.sum_insert hMS] at hN
    by_cases h : N ≤ ∑ y ∈ S, y
    · obtain ⟨T, hT, hsum⟩ := ih hS' N h
      exact ⟨T, hT.trans (Finset.subset_insert M S), hsum⟩
    · obtain ⟨T, hT, hsum⟩ := ih hS' (N - M) (by omega)
      refine ⟨insert M T, Finset.insert_subset_insert M hT, ?_⟩
      have hMT : M ∉ T := fun h => hMS (hT h)
      rw [Finset.sum_insert hMT, hsum]
      omega

/-- The divisors of a practical number form a complete finset. -/
lemma complete_divisors {m : ℕ} (hm : IsPractical m) :
    ∀ x ∈ m.divisors, x ≤ 1 + ∑ y ∈ m.divisors.filter (· < x), y := by
  intro x hx
  have hxm : x ≤ m := Nat.divisor_le hx
  have hx0 : 0 < x := Nat.pos_of_mem_divisors hx
  obtain ⟨T, hT, hsum⟩ := hm.2 (x - 1) (by omega)
  have hsub : T ⊆ m.divisors.filter (· < x) := by
    intro d hd
    rw [Finset.mem_filter]
    refine ⟨hT hd, ?_⟩
    have hdle : d ≤ ∑ i ∈ T, i := Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) hd
    omega
  have h2 : ∑ i ∈ T, i ≤ ∑ y ∈ m.divisors.filter (· < x), y :=
    Finset.sum_le_sum_of_subset (f := fun i : ℕ => i) hsub
  omega

/-- A practical number represents every number up to the sum of its divisors. -/
lemma practical_subsetSum_sigma {m : ℕ} (hm : IsPractical m) {N : ℕ}
    (hN : N ≤ ∑ d ∈ m.divisors, d) : ∃ T ⊆ m.divisors, ∑ d ∈ T, d = N :=
  complete_subsetSum _ (complete_divisors hm) N hN

/-- Margenstern's lemma: if `m` is practical and `0 < n ≤ σ(m) + 1` then `m * n` is practical. -/
lemma practical_mul {m n : ℕ} (hm : IsPractical m) (hn0 : 0 < n)
    (hn : n ≤ (∑ d ∈ m.divisors, d) + 1) : IsPractical (m * n) := by
  have hmn : 0 < m * n := Nat.mul_pos hm.1 hn0
  refine ⟨hmn, ?_⟩
  intro N hN
  have hr : N % n < n := Nat.mod_lt _ hn0
  have hq : N / n < m := (Nat.div_lt_iff_lt_mul hn0).mpr hN
  obtain ⟨R, hR, hRs⟩ := practical_subsetSum_sigma hm (N := N % n) (by omega)
  obtain ⟨Q, hQ, hQs⟩ := hm.2 (N / n) hq
  refine ⟨R ∪ Q.image (n * ·), ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Nat.mem_divisors.mpr
        ⟨Dvd.dvd.mul_right (Nat.dvd_of_mem_divisors (hR hx)) n, hmn.ne'⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
      refine Nat.mem_divisors.mpr ⟨?_, hmn.ne'⟩
      rw [Nat.mul_comm m n]
      exact Nat.mul_dvd_mul_left n (Nat.dvd_of_mem_divisors (hQ hd))
  · have hdisj : Disjoint R (Q.image (n * ·)) := by
      rw [Finset.disjoint_left]
      intro x hxR hxQ
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hxQ
      have hd0 : 0 < d := Nat.pos_of_mem_divisors (hQ hd)
      have h1 : n * d ≤ N % n := by
        rw [← hRs]; exact Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) hxR
      have h2 : n ≤ n * d := Nat.le_mul_of_pos_right n hd0
      omega
    rw [Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hn0 h),
      ← Finset.mul_sum, hRs, hQs]
    have := Nat.div_add_mod N n
    omega

lemma practical_one : IsPractical 1 := by
  refine ⟨Nat.one_pos, ?_⟩
  intro m hm
  exact ⟨∅, Finset.empty_subset _, by simp; omega⟩

lemma one_le_sigma {m : ℕ} (hm : 0 < m) : 1 ≤ ∑ d ∈ m.divisors, d :=
  Finset.single_le_sum (f := fun d => d) (fun i _ => Nat.zero_le i)
    (Nat.one_mem_divisors.mpr hm.ne')

lemma practical_two_pow (a : ℕ) : IsPractical (2 ^ a) := by
  induction a with
  | zero => simpa using practical_one
  | succ a ih =>
    rw [pow_succ]
    exact practical_mul ih (by norm_num) (by have := one_le_sigma ih.1; omega)


lemma practical_mul_smooth {d t : ℕ} (hd : IsPractical d) (ht : 0 < t)
    (hs : ∀ q, q.Prime → q ∣ t → q ≤ (∑ j ∈ d.divisors, j) + 1) : IsPractical (d * t) := by
  induction t using induction_on_primes with
  | zero => omega
  | one => simpa using hd
  | prime_mul q a hq ih =>
    have ha : 0 < a := Nat.pos_of_mul_pos_left ht
    have hda := ih ha (fun p hp hpa => hs p hp (dvd_mul_of_dvd_right hpa q))
    have hsub : d.divisors ⊆ (d * a).divisors :=
      Nat.divisors_subset_of_dvd hda.1.ne' (dvd_mul_right _ _)
    have hsum := Finset.sum_le_sum_of_subset (f := fun j : ℕ => j) hsub
    have hbound := hs q hq (dvd_mul_right _ _)
    have hprod := practical_mul hda hq.pos (le_trans hbound (Nat.add_le_add_right hsum 1))
    simpa only [mul_assoc, mul_comm a q] using hprod

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a373616.main := by
  intro hsmall hlarge
  have bound (n : ℕ) (hn : n ∈ S) : n ≤ 1612172 := by
    by_contra! h
    apply hn.2
    by_cases checkRange : n ≤ 10 ^ 8
    · exact hsmall n h checkRange
    obtain ⟨k, a, u, v, hu, hv, hfirst, hsecond, heq⟩ := hlarge n (by omega)
    have hbase : IsPractical (2 ^ a) := practical_two_pow a
    exact ⟨_, k, practical_mul_smooth (practical_mul_smooth hbase hu hfirst) hv hsecond, heq⟩
  exact ⟨(Set.finite_Iic 1612172).subset (fun n hn => bound n hn),
    exception_1612172, fun n hn => bound n hn⟩

end OMA.R_oeis_a373616_R2
