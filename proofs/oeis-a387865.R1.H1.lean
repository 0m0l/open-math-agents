import OMAReductions.R_oeis_a387865_R1

-- The practical-number lemmas through practical_two_pow are adapted from
-- proofs/oeis-a373421.R1.H2.R1.H1.lean by @timzbinden08-afk (Apache-2.0).
namespace A387865Prefix
open OMA.S_oeis_a387865

/-- A finset of naturals is complete when each element is at most one more than the sum of the
smaller elements. -/
def Complete (S : Finset ℕ) : Prop := ∀ x ∈ S, x ≤ 1 + ∑ y ∈ S.filter (· < x), y

/-- Every number up to the total of a complete finset is a sum of some of its elements. -/
lemma complete_subsetSum (S : Finset ℕ) (hS : Complete S) :
    ∀ N ≤ ∑ y ∈ S, y, ∃ T ⊆ S, ∑ y ∈ T, y = N := by
  induction S using Finset.induction_on_max with
  | empty =>
    intro N hN
    exact ⟨∅, Finset.empty_subset _, by simp at hN ⊢; omega⟩
  | insert M S hlt ih =>
    have hMS : M ∉ S := fun h => lt_irrefl _ (hlt M h)
    have hS' : Complete S := by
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
lemma complete_divisors {m : ℕ} (hm : IsPractical m) : Complete m.divisors := by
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
    (hn : n ≤ ∑ d ∈ m.divisors, d + 1) : IsPractical (m * n) := by
  have hmn : 0 < m * n := Nat.mul_pos hm.1 hn0
  refine ⟨hmn, ?_⟩
  intro N hN
  have hr : N % n < n := Nat.mod_lt _ hn0
  have hq : N / n ≤ m := Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact hN)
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
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
  · exact ⟨∅, Finset.empty_subset _, by simp⟩
  · exact ⟨{1}, by simp, by simp⟩

lemma one_le_sigma {m : ℕ} (hm : 0 < m) : 1 ≤ ∑ d ∈ m.divisors, d :=
  Finset.single_le_sum (f := fun d => d) (fun i _ => Nat.zero_le i)
    (Nat.one_mem_divisors.mpr hm.ne')

lemma practical_two_pow (a : ℕ) : IsPractical (2 ^ a) := by
  induction a with
  | zero => simpa using practical_one
  | succ a ih =>
    rw [pow_succ]
    exact practical_mul ih (by norm_num) (by have := one_le_sigma ih.1; omega)

private lemma sigma_pow (a : ℕ) : (∑ d ∈ (2^a : ℕ).divisors, d) + 1 = 2 * 2^a := by
  simp only [Nat.sum_divisors_prime_pow Nat.prime_two]
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private abbrev Represents (n : ℕ) :=
  ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * n

/-- One segment in a progression of common difference 64. The practical summand
is a positive multiple of a fixed power of two throughout the segment. -/
private structure Row where
  p : ℕ
  next : ℕ
  exponent : ℕ
  count : ℕ

private def valid (s : ℕ) (r : Row) : Bool :=
  let b := 2 ^ r.exponent
  let k := (2 * s - (r.p + r.next)) / b
  let h := 128 / b
  letI (p : ℕ) : Decidable p.Prime := Nat.decidablePrime' p
  decide (r.p.Prime ∧ r.next.Prime ∧ r.p < r.next ∧
    (∀ i : Fin (r.next - r.p - 1), ¬ (r.p + 1 + i.val).Prime) ∧
    0 < k ∧ r.p + r.next + b * k = 2 * s ∧ b * h = 128 ∧
    k + h * (r.count - 1) ≤ 2 * b)

private lemma valid_sound {s : ℕ} {r : Row} (ok : valid s r = true)
    {j : ℕ} (hj : j < r.count) : Represents (s + 64 * j) := by
  let b := 2 ^ r.exponent
  let k := (2 * s - (r.p + r.next)) / b
  let h := 128 / b
  let inst (p : ℕ) : Decidable p.Prime := Nat.decidablePrime' p
  obtain ⟨hp, hp', hlt, hgap, hk, hstart, hstep, hend⟩ := of_decide_eq_true ok
  change 0 < k at hk
  change r.p + r.next + b * k = 2 * s at hstart
  change b * h = 128 at hstep
  change k + h * (r.count - 1) ≤ 2 * b at hend
  have hpair : IsNextPrime r.p r.next := by
    refine ⟨hp, hp', hlt, ?_⟩
    intro t h₁ h₂
    have h₃ := hgap ⟨t - (r.p + 1), by omega⟩
    simpa only [Nat.add_sub_of_le (show r.p + 1 ≤ t by omega)] using h₃
  refine ⟨r.p, r.next, b * (k + h * j), hpair, practical_mul (practical_two_pow _) (by omega) ?_, ?_⟩
  · rw [sigma_pow]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left h (show j ≤ r.count - 1 by omega)) k).trans hend
  · rw [Nat.mul_add, ← Nat.mul_assoc, hstep]
    omega

private def covers (s : ℕ) : List Row → Bool
  | [] => decide (10000 < s)
  | r :: rs => valid s r && covers (s + 64 * r.count) rs

private lemma covers_sound {rs : List Row} {s j : ℕ} (ok : covers s rs = true)
    (bound : s + 64 * j ≤ 10000) : Represents (s + 64 * j) := by
  induction rs generalizing s j with
  | nil =>
    have := of_decide_eq_true ok
    omega
  | cons r rs ih =>
    obtain ⟨hr, hrs⟩ := Bool.and_eq_true_iff.mp ok
    by_cases hj : j < r.count
    · exact valid_sound hr hj
    · have eqn : s + 64 * j = (s + 64 * r.count) + 64 * (j - r.count) := by omega
      rw [eqn] at bound ⊢
      exact ih hrs bound

private def table : List (List Row) := [
  [⟨3, 5, 1, 1⟩, ⟨19, 23, 5, 16⟩, ⟨67, 71, 7, 140⟩],
  [⟨3, 5, 1, 1⟩, ⟨5, 7, 7, 156⟩],
  [⟨3, 5, 1, 1⟩, ⟨37, 41, 6, 64⟩, ⟨1093, 1097, 7, 92⟩],
  [⟨3, 5, 1, 1⟩, ⟨53, 59, 5, 16⟩, ⟨71, 73, 7, 140⟩],
  [⟨5, 7, 1, 1⟩, ⟨7, 11, 7, 156⟩],
  [⟨3, 5, 2, 1⟩, ⟨41, 43, 6, 64⟩, ⟨137, 139, 7, 92⟩],
  [⟨7, 11, 1, 1⟩, ⟨13, 17, 3, 1⟩, ⟨97, 101, 4, 4⟩, ⟨359, 367, 6, 64⟩, ⟨457, 461, 7, 87⟩],
  [⟨3, 5, 4, 4⟩, ⟨11, 13, 7, 153⟩],
  [⟨7, 11, 1, 1⟩, ⟨43, 47, 6, 64⟩, ⟨199, 211, 7, 92⟩],
  [⟨5, 7, 4, 4⟩, ⟨251, 257, 5, 16⟩, ⟨269, 271, 7, 137⟩],
  [⟨7, 11, 2, 1⟩, ⟨13, 17, 7, 156⟩],
  [⟨3, 5, 2, 1⟩, ⟨61, 67, 5, 16⟩, ⟨139, 149, 7, 140⟩],
  [⟨7, 11, 4, 4⟩, ⟨79, 83, 7, 152⟩],
  [⟨3, 5, 2, 1⟩, ⟨17, 19, 7, 155⟩],
  [⟨7, 11, 2, 1⟩, ⟨37, 41, 3, 1⟩, ⟨97, 101, 5, 16⟩, ⟨719, 727, 7, 138⟩],
  [⟨3, 5, 5, 16⟩, ⟨523, 541, 7, 140⟩],
  [⟨7, 11, 2, 1⟩, ⟨19, 23, 7, 155⟩],
  [⟨5, 7, 5, 16⟩, ⟨83, 89, 7, 140⟩],
  [⟨13, 17, 4, 4⟩, ⟨229, 233, 5, 16⟩, ⟨277, 281, 7, 136⟩],
  [⟨3, 5, 3, 1⟩, ⟨53, 59, 6, 64⟩, ⟨599, 601, 7, 91⟩],
  [⟨7, 11, 5, 16⟩, ⟨211, 223, 7, 140⟩],
  [⟨17, 19, 4, 4⟩, ⟨23, 29, 7, 152⟩],
  [⟨13, 17, 2, 1⟩, ⟨37, 41, 3, 1⟩, ⟨97, 101, 4, 4⟩, ⟨313, 317, 6, 63⟩, ⟨661, 673, 7, 87⟩],
  [⟨11, 13, 5, 16⟩, ⟨347, 349, 7, 140⟩],
  [⟨19, 23, 4, 4⟩, ⟨89, 97, 7, 152⟩],
  [⟨5, 7, 4, 4⟩, ⟨29, 31, 7, 152⟩],
  [⟨13, 17, 5, 16⟩, ⟨349, 353, 7, 140⟩],
  [⟨3, 5, 3, 1⟩, ⟨61, 67, 6, 64⟩, ⟨157, 163, 7, 91⟩],
  [⟨7, 11, 4, 4⟩, ⟨223, 227, 7, 152⟩],
  [⟨17, 19, 5, 16⟩, ⟨31, 37, 7, 140⟩],
  [⟨13, 17, 3, 1⟩, ⟨37, 41, 3, 1⟩, ⟨97, 101, 7, 154⟩],
  [⟨3, 5, 6, 64⟩, ⟨227, 229, 7, 92⟩],
  [⟨19, 23, 5, 16⟩, ⟨163, 167, 7, 140⟩],
  [⟨5, 7, 6, 64⟩, ⟨101, 103, 7, 92⟩],
  [⟨13, 17, 4, 4⟩, ⟨37, 41, 7, 152⟩],
  [⟨3, 5, 3, 1⟩, ⟨71, 73, 6, 64⟩, ⟨547, 557, 7, 91⟩],
  [⟨7, 11, 6, 64⟩, ⟨103, 107, 7, 92⟩],
  [⟨23, 29, 5, 16⟩, ⟨41, 43, 7, 140⟩],
  [⟨13, 17, 3, 1⟩, ⟨97, 101, 4, 4⟩, ⟨313, 317, 5, 16⟩, ⟨359, 367, 7, 135⟩],
  [⟨11, 13, 6, 64⟩, ⟨107, 109, 7, 92⟩],
  [⟨19, 23, 4, 4⟩, ⟨43, 47, 7, 152⟩],
  [⟨29, 31, 5, 16⟩, ⟨971, 977, 6, 63⟩, ⟨1381, 1399, 7, 77⟩],
  [⟨13, 17, 6, 64⟩, ⟨109, 113, 7, 92⟩],
  [⟨3, 5, 3, 1⟩, ⟨61, 67, 5, 16⟩, ⟨173, 179, 7, 139⟩],
  [⟨7, 11, 4, 4⟩, ⟨79, 83, 6, 61⟩, ⟨619, 631, 7, 91⟩],
  [⟨17, 19, 6, 64⟩, ⟨47, 53, 7, 92⟩],
  [⟨13, 17, 3, 1⟩, ⟨97, 101, 5, 16⟩, ⟨1009, 1013, 7, 139⟩],
  [⟨3, 5, 5, 16⟩, ⟨179, 181, 7, 140⟩],
  [⟨19, 23, 6, 64⟩, ⟨307, 311, 7, 92⟩],
  [⟨5, 7, 5, 16⟩, ⟨241, 251, 7, 140⟩],
  [⟨37, 41, 5, 16⟩, ⟨757, 761, 7, 140⟩],
  [⟨3, 5, 3, 1⟩, ⟨53, 59, 7, 155⟩],
  [⟨7, 11, 5, 16⟩, ⟨439, 443, 7, 140⟩],
  [⟨23, 29, 6, 64⟩, ⟨181, 191, 7, 92⟩],
  [⟨13, 17, 3, 1⟩, ⟨97, 101, 4, 4⟩, ⟨313, 317, 7, 151⟩],
  [⟨11, 13, 5, 16⟩, ⟨59, 61, 7, 140⟩],
  [⟨43, 47, 5, 16⟩, ⟨379, 383, 7, 140⟩],
  [⟨29, 31, 6, 64⟩, ⟨251, 257, 7, 92⟩],
  [⟨13, 17, 5, 16⟩, ⟨349, 353, 6, 53⟩, ⟨1213, 1217, 7, 87⟩],
  [⟨53, 59, 4, 4⟩, ⟨61, 67, 7, 152⟩],
  [⟨7, 11, 4, 4⟩, ⟨127, 131, 7, 152⟩],
  [⟨31, 37, 6, 64⟩, ⟨383, 389, 7, 92⟩],
  [⟨13, 17, 3, 1⟩, ⟨97, 101, 6, 64⟩, ⟨193, 197, 7, 91⟩],
  [⟨3, 5, 7, 156⟩] ]

set_option maxRecDepth 4096 in
private theorem certificate : ∀ r : Fin 64, covers (5 + r.val) (table[r.val]!) = true := by
  decide +kernel

end A387865Prefix

open A387865Prefix in
theorem OMA.solution : OMA.R_oeis_a387865_R1.H1 := by
  intro n hn hbound
  let r : Fin 64 := ⟨(n - 5) % 64, Nat.mod_lt _ (by decide)⟩
  have eqn : n = 5 + r.val + 64 * ((n - 5) / 64) := by dsimp [r]; omega
  exact eqn ▸ covers_sound (certificate r) (eqn ▸ hbound)
