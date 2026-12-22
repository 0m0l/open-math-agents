import OMAStatements.S_oeis_a084162

namespace OMA.R_oeis_a084162_R2

open OMA.S_oeis_a084162

/-- Every prime in the progression has an eligible predecessor in this open window.
The predecessor need not be the immediate one. The exceptional prime 2 is eligible. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 →
    ∃ r : ℕ, r.Prime ∧ (r = 2 ∨ r % 4 = 1) ∧ r < p ∧
      (p : ℝ) - r < 2 * Real.log p ^ 2

/-- T d is the first position of a gap of length at least d. Count the widths
below the cutoff at which this first position changes. No record indices occur
in this hypothesis, and nothing after the first gap reaching the cutoff matters. -/
def H2 : Prop :=
  let T := fun d : ℕ => sInf {i : ℕ | d ≤ g i}
  ∀ n : ℕ, 2 < n → n < Nat.count (fun d => T d < T (d + 1)) (2 * n ^ 2)

theorem eligible_infinite :
    (Set.ofPred (fun p : ℕ => p.Prime ∧ (p = 2 ∨ p % 4 = 1))).Infinite := by
  apply (Nat.infinite_setOfPred_prime_modEq_one (k := 4) (by decide)).mono
  intro p hp
  exact ⟨hp.1, Or.inr hp.2⟩

theorem q_strict : StrictMono q := Nat.nth_strictMono eligible_infinite

theorem q_spec (i : ℕ) : (q i).Prime ∧ (q i = 2 ∨ q i % 4 = 1) :=
  Nat.nth_mem_of_infinite eligible_infinite i

theorem q_initial : q 0 = 2 ∧ q 1 = 5 := by
  let P := fun p : ℕ => p.Prime ∧ (p = 2 ∨ p % 4 = 1)
  let : DecidablePred P := fun p =>
    inferInstanceAs (Decidable (p.Prime ∧ (p = 2 ∨ p % 4 = 1)))
  have c0 : Nat.count P 2 = 0 := by decide
  have c1 : Nat.count P 5 = 1 := by decide
  change Nat.nth P 0 = 2 ∧ Nat.nth P 1 = 5
  rw [← c0, ← c1]
  exact ⟨Nat.nth_count (by decide), Nat.nth_count (by decide)⟩

/-- The base-three strengthening in R1 already fails at its zeroth record. -/
theorem base_three_obstruction : ¬ (a 0 < 2 * Nat.log 3 (endPrime 0) ^ 2) := by
  have hi : idx 0 = 0 := Nat.nth_zero_of_zero (p := IsRec) (fun j hj => by omega)
  change ¬ (q (idx 0 + 1) - q (idx 0) < 2 * Nat.log 3 (q (idx 0 + 1)) ^ 2)
  rw [hi]
  change ¬ (q 1 - q 0 < 2 * Nat.log 3 (q 1) ^ 2)
  rw [q_initial.1, q_initial.2]
  decide

/-- Straddle the composite block F+2 through F+d+2, where F is (d+2) factorial. -/
theorem gaps_unbounded (d : ℕ) : ∃ i : ℕ, d ≤ g i := by
  classical
  let F := (d + 2).factorial
  have hF : 0 < F := Nat.factorial_pos _
  have ex : ∃ j : ℕ, F + 1 < q j :=
    ⟨F + 2, lt_of_lt_of_le (by omega) q_strict.le_apply⟩
  have hhit := Nat.find_spec ex
  have hn : Nat.find ex ≠ 0 := by
    intro hz
    rw [hz, q_initial.1] at hhit
    omega
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hil : i < Nat.find ex := by omega
  have hleft : q i ≤ F + 1 := le_of_not_gt (Nat.find_min ex hil)
  rw [hi] at hhit
  change F + 1 < q (i + 1) at hhit
  have hright : F + (d + 2) < q (i + 1) := by
    by_contra! h
    let k := q (i + 1) - F
    have hk : 2 ≤ k := by dsimp [k]; omega
    have hk' : k ≤ d + 2 := by dsimp [k]; omega
    have he : F + k = q (i + 1) := by dsimp [k]; omega
    have hd : k ∣ q (i + 1) := he ▸ dvd_add (Nat.dvd_factorial (by omega) hk') (dvd_refl k)
    exact (Nat.not_prime_of_dvd_of_lt hd hk (by omega)) (q_spec (i + 1)).1
  exact ⟨i, by unfold g; omega⟩

theorem first_isLeast (d : ℕ) :
    IsLeast {i : ℕ | d ≤ g i} (sInf {i : ℕ | d ≤ g i}) :=
  ⟨Nat.sInf_mem (gaps_unbounded d), fun _ hi => Nat.sInf_le hi⟩

theorem record_of_first {d i : ℕ} (h : IsLeast {j : ℕ | d ≤ g j} i) : IsRec i := by
  intro j hj
  have below : g j < d := lt_of_not_ge (fun hge => hj.not_ge (h.2 hge))
  exact below.trans_le h.1

theorem records_infinite : (Set.ofPred IsRec).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro m
  let D := (Finset.range (m + 1)).sup g + 1
  let t := sInf {i : ℕ | D ≤ g i}
  have ht := first_isLeast D
  refine ⟨t, record_of_first ht, ?_⟩
  by_contra! h
  have hm : t ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
  have hsup : g t ≤ (Finset.range (m + 1)).sup g := Finset.le_sup hm
  have hhit : D ≤ g t := ht.1
  dsimp only [D] at hhit
  omega

theorem a_strict : StrictMono a := by
  intro m n h
  have hr : IsRec (idx n) := Nat.nth_mem_of_infinite records_infinite n
  exact hr (idx m) (Nat.nth_strictMono records_infinite h)

/-- The two log bounds are equivalent: any gap is dominated by the first
earlier or equal gap to reach its width, with a no-larger endpoint. -/
theorem log_records_iff_gaps :
    (∀ n : ℕ, (a n : ℝ) < 2 * Real.log (endPrime n) ^ 2) ↔
      ∀ i : ℕ, (g i : ℝ) < 2 * Real.log (q (i + 1)) ^ 2 := by
  constructor
  · intro h i
    let t := sInf {j : ℕ | g i ≤ g j}
    have ht := first_isLeast (g i)
    have hti : t ≤ i := ht.2 (show g i ≤ g i from le_rfl)
    obtain ⟨n, hn⟩ := Nat.subset_range_nth (p := IsRec) (record_of_first ht)
    change idx n = t at hn
    have hr := h n
    change (g (idx n) : ℝ) < 2 * Real.log (q (idx n + 1)) ^ 2 at hr
    rw [hn] at hr
    have hp : (1 : ℝ) ≤ q (t + 1) := by exact_mod_cast (q_spec (t + 1)).1.one_le
    have hq : (q (t + 1) : ℝ) ≤ q (i + 1) := by
      exact_mod_cast q_strict.monotone (Nat.add_le_add_right hti 1)
    have hs := pow_le_pow_left₀ (Real.log_nonneg hp)
      (Real.log_le_log (lt_of_lt_of_le zero_lt_one hp) hq) 2
    have hg : g i ≤ g t := ht.1
    exact (show (g i : ℝ) ≤ g t by exact_mod_cast hg).trans_lt
      (hr.trans_le (mul_le_mul_of_nonneg_left hs (by norm_num)))
  · intro h n
    exact h (idx n)

theorem window_iff_gaps : H1 ↔ ∀ i : ℕ, (g i : ℝ) < 2 * Real.log (q (i + 1)) ^ 2 := by
  constructor
  · intro h i
    have hlt : q i < q (i + 1) := q_strict (Nat.lt_succ_self i)
    have htwo := (q_spec i).1.two_le
    have hp := q_spec (i + 1)
    obtain ⟨r, hr, hm, hb, hw⟩ := h _ hp.1 (hp.2.resolve_left (by omega))
    have hle : r ≤ q i := Nat.le_nth_of_lt_nth_succ
      (p := fun p : ℕ => p.Prime ∧ (p = 2 ∨ p % 4 = 1)) hb ⟨hr, hm⟩
    change (↑(q (i + 1) - q i) : ℝ) < _
    rw [Nat.cast_sub hlt.le]
    exact (sub_le_sub_left (Nat.cast_le.mpr hle) _).trans_lt hw
  · intro h p hp hm
    obtain ⟨i, hi⟩ := Nat.subset_range_nth
      (p := fun p : ℕ => p.Prime ∧ (p = 2 ∨ p % 4 = 1))
      (show p.Prime ∧ (p = 2 ∨ p % 4 = 1) from ⟨hp, Or.inr hm⟩)
    change q i = p at hi
    subst p
    cases i with
    | zero => rw [q_initial.1] at hm; contradiction
    | succ i =>
      have hlt := q_strict (Nat.lt_succ_self i)
      refine ⟨q i, (q_spec i).1, (q_spec i).2, hlt, ?_⟩
      simpa only [g, Nat.cast_sub hlt.le] using h i

/-- The first-crossing time jumps exactly at the attained strict record widths. -/
theorem jump_iff_value (T : ℕ → ℕ) (hT : ∀ d, IsLeast {i : ℕ | d ≤ g i} (T d)) (d : ℕ) :
    T d < T (d + 1) ↔ d ∈ Set.range a := by
  constructor
  · intro h
    have ht : d ≤ g (T d) := (hT d).1
    have he : g (T d) = d := by
      by_contra hne
      exact h.not_ge ((hT (d + 1)).2 (show d + 1 ≤ g (T d) by omega))
    obtain ⟨k, hk⟩ := Nat.subset_range_nth (p := IsRec) (record_of_first (hT d))
    change idx k = T d at hk
    exact ⟨k, (congrArg g hk).trans he⟩
  · rintro ⟨k, rfl⟩
    have hs : T (a k) ≤ idx k := (hT _).2 (show a k ≤ g (idx k) from le_rfl)
    have hh : a k + 1 ≤ g (T (a k + 1)) := (hT _).1
    have hr : IsRec (idx k) := Nat.nth_mem_of_infinite records_infinite k
    apply lt_of_le_of_lt hs
    rcases lt_trichotomy (T (a k + 1)) (idx k) with h | h | h
    · have hb : g (T (a k + 1)) < a k := hr _ h
      omega
    · rw [h] at hh
      change g (idx k) + 1 ≤ g (idx k) at hh
      omega
    · exact h

theorem threshold_count {f : ℕ → ℕ} {J : ℕ → Prop} [DecidablePred J]
    (hf : StrictMono f) (hj : ∀ d, J d ↔ d ∈ Set.range f) (n D : ℕ) :
    f n < D ↔ n < Nat.count J D := by
  have hs : (Finset.range (f n)).filter J = (Finset.range n).image f := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, hj]
    constructor
    · rintro ⟨hx, k, rfl⟩
      exact ⟨k, hf.lt_iff_lt.mp hx, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨hf hk, k, rfl⟩
  have hc : Nat.count J (f n) = n := by
    rw [Nat.count_eq_card_filter_range, hs, Finset.card_image_of_injective _ hf.injective,
      Finset.card_range]
  constructor
  · intro h
    rw [← hc]
    exact Nat.count_strict_mono ((hj _).2 ⟨n, rfl⟩) h
  · intro h
    by_contra! hle
    have hh := Nat.count_monotone J hle
    omega

theorem rank_iff_first_crossings (n D : ℕ) :
    a n < D ↔ n < Nat.count (fun d : ℕ =>
      sInf {i : ℕ | d ≤ g i} < sInf {i : ℕ | d + 1 ≤ g i}) D :=
  threshold_count a_strict (jump_iff_value _ first_isLeast) n D

/-- Both directions hold; neither open subproblem strengthens the target. -/
theorem hypotheses_iff : (H1 ∧ H2) ↔ (type_of% @OMA.S_oeis_a084162.main) := by
  refine and_congr (window_iff_gaps.trans log_records_iff_gaps.symm) ?_
  exact ⟨fun h n hn => (rank_iff_first_crossings n _).2 (h n hn),
    fun h n hn => (rank_iff_first_crossings n _).1 (h n hn)⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a084162.main :=
  fun h1 h2 => hypotheses_iff.mp ⟨h1, h2⟩

end OMA.R_oeis_a084162_R2
