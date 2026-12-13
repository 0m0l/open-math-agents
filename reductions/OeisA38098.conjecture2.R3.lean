import FormalConjectures.OEIS.«38098»

/- Reduction of Sun's square prime-density conjecture.
The two bounded hypotheses and their coprime and separation arguments below
are taken from OeisA38098.conjecture2.R2 so its finite certificates apply
unchanged. The new part is the infinite tail: only isolated crests of the
sequence of interval prime counts can require a quota check.

The signed cross-product score has first difference
  (n+1)² (gap (n+1) - gap n) - 2 π((n+1)²).
A sieve modulo six controls its sign on rises and forces every rising run to
end before 3n+8. This proves the implication from crest checks without assuming
any unproved prime-distribution estimate or running a sieve over the tail.
Credit: @zianyan233. -/

namespace CrestCoprime

/-- Equality of the prime-count ratios imposes divisibility by the square of
an index after removing the indices' common factor. -/
theorem denominator_dvd (m n : ℕ) (hm : 0 < m)
    (equal : (m^2).primeCounting*n^2 = (n^2).primeCounting*m^2) :
    (n/m.gcd n)^2 ∣ (n^2).primeCounting := by
  let g := m.gcd n
  have hg : 0 < g := Nat.gcd_pos_of_pos_left n hm
  have divided_m : (m/g)*g = m := Nat.div_mul_cancel (Nat.gcd_dvd_left m n)
  have divided_n : (n/g)*g = n := Nat.div_mul_cancel (Nat.gcd_dvd_right m n)
  have equal' : (m^2).primeCounting*(n/g)^2 = (n^2).primeCounting*(m/g)^2 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hg 2)
    calc
      _ = (m^2).primeCounting*((n/g)*g)^2 := by ring
      _ = (m^2).primeCounting*n^2 := by rw [divided_n]
      _ = (n^2).primeCounting*m^2 := equal
      _ = (n^2).primeCounting*((m/g)*g)^2 := by rw [divided_m]
      _ = _ := by ring
  have cop : (n/g).Coprime (m/g) := (Nat.coprime_div_gcd_div_gcd hg).symm
  have cP : ((n/g)^2).Coprime ((m/g)^2) := cop.pow 2 2
  apply cP.dvd_of_dvd_mul_right
  simpa only [← equal'] using dvd_mul_left ((n/g)^2) (m^2).primeCounting

private theorem pi_lt (x : ℕ) (hx : 0 < x) : x.primeCounting < x := by
  rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Ioc_one]
  exact (Finset.card_filter_le _ _).trans_lt (by simp; omega)

/-- Two distinct coprime indices have unequal ratios. -/
theorem coprime_ne (m n : ℕ) (hm : 0 < m) (hn : 2 ≤ n) (hc : m.Coprime n) :
    (m^2).primeCounting*n^2 ≠ (n^2).primeCounting*m^2 := by
  intro equal
  have hdiv := denominator_dvd m n hm equal
  rw [hc.gcd_eq_one, Nat.div_one] at hdiv
  have hpos : 0 < (n^2).primeCounting := by
    apply Nat.pos_of_ne_zero
    rw [ne_eq, Nat.primeCounting_eq_zero_iff]
    nlinarith
  exact (pi_lt _ (by positivity)).not_ge (Nat.le_of_dvd hpos hdiv)

end CrestCoprime

namespace CrestFinite

/-- Extend strict one-step decrease to every pair of indices after the cutoff. -/
theorem tail_compare {R : ℕ → ℚ} {T : ℕ} (tail : ∀ n, T < n → R (n+1) < R n)
    {m n : ℕ} (hm : T < m) (hmn : m < n) : R n < R m := by
  have step : StrictAnti (fun i : ℕ => R (T+1+i)) := strictAnti_nat_of_succ_lt
    (fun i => by simpa only [← Nat.add_assoc] using tail (T+1+i) (by omega))
  have h := step (show m-(T+1) < n-(T+1) by omega)
  simpa only [show T+1+(n-(T+1)) = n by omega, show T+1+(m-(T+1)) = m by omega] using h

/-- It suffices to separate the finitely many early pairs and place the anchor K
below every positive early ratio.  Index 1 has ratio zero and separates itself. -/
theorem injective_of_prefix (T K : ℕ) (hK : T < K)
    (finitePairs : ∀ m n : ℕ, 2 ≤ m → m ≤ T → m < n → n < K →
      (m^2).primeCounting * n^2 ≠ (n^2).primeCounting * m^2)
    (anchor : ∀ m : ℕ, 2 ≤ m → m ≤ T →
      (K^2).primeCounting * m^2 < (m^2).primeCounting * K^2)
    (tail : ∀ n : ℕ, T < n →
      ((n+1)^2).primeCounting / ((n+1 : ℚ)^2) < (n^2).primeCounting / (n : ℚ)^2) :
    ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      (m^2).primeCounting / (m : ℚ)^2 = (n^2).primeCounting / (n : ℚ)^2 → m = n := by
  let R (a : ℕ) : ℚ := (a^2).primeCounting / (a : ℚ)^2
  have drop (a : ℕ) (ha : T < a) : R (a+1) < R a := by
    simpa only [R,Nat.cast_add,Nat.cast_one] using tail a ha
  have denom {a : ℕ} (ha : 0 < a) : (0 : ℚ) < (a:ℚ)^2 := by positivity
  have zero : R 1 = 0 := by norm_num [R]
  have positive (n : ℕ) (hn : 2 ≤ n) : 0 < R n := by
    have hp : 0 < (n^2).primeCounting := by
      apply Nat.pos_of_ne_zero
      intro hz
      have := Nat.primeCounting_eq_zero_iff.mp hz
      nlinarith
    exact div_pos (by exact_mod_cast hp) (denom (by omega))
  have sep {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) : R m ≠ R n := by
    by_cases h1 : m = 1
    · subst m
      rw [zero]
      exact (positive n (by omega)).ne
    by_cases hmt : T < m
    · exact (tail_compare drop hmt hmn).ne'
    have hm2 : 2 ≤ m := by omega
    by_cases hnK : n < K
    · intro eq
      have h := (div_eq_div_iff (denom (by omega : 0 < m)).ne' (denom (by omega : 0 < n)).ne').mp eq
      exact finitePairs m n hm2 (by omega) hmn hnK (by exact_mod_cast h)
    have ha : R K < R m := by
      apply (div_lt_div_iff₀ (denom (by omega : 0 < K)) (denom (by omega : 0 < m))).mpr
      exact_mod_cast anchor m hm2 (by omega)
    have hle : R n ≤ R K := by
      rcases eq_or_lt_of_le (le_of_not_gt hnK) with rfl | h
      · exact le_rfl
      · exact (tail_compare drop hK h).le
    exact (hle.trans_lt ha).ne'
  intro m n hm hn eq
  rcases lt_trichotomy m n with h | h | h
  · exact (sep hm h eq).elim
  · exact h
  · exact (sep hn h eq.symm).elim

end CrestFinite

namespace SquarePrimeCrest

/-- An integer count cannot rise at every step out to index 3n+8.
Otherwise it grows with slope at least one, contradicting the six-wheel bound. -/
theorem run_ends (gap : ℕ → ℕ)
    (gap_bound : ∀ n : ℕ, 3 ≤ n → 3 * gap n ≤ 2 * n + 7)
    (n : ℕ) (hn : 3 ≤ n) :
    ∃ t : ℕ, t < 2 * n + 8 ∧ gap (n + t + 1) ≤ gap (n + t) := by
  by_contra! h
  have grow (i : ℕ) : i ≤ 2 * n + 8 → gap n + i ≤ gap (n + i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have ha := ih (by omega)
      have hb := h i (by omega)
      calc
        gap n + (i + 1) ≤ gap (n + i) + 1 := by omega
        _ ≤ gap (n + i + 1) := hb
        _ = gap (n + (i + 1)) := by rw [Nat.add_assoc]
  have ha := grow (2 * n + 8) le_rfl
  have hb := gap_bound (n + (2 * n + 8)) (by omega)
  omega

/-- Follow a rising run to its first crest. In particular its score is at
least the starting score, and its index has an explicit upper bound. -/
theorem crest_after (gap : ℕ → ℕ) (score : ℕ → ℤ)
    (gap_bound : ∀ n : ℕ, 3 ≤ n → 3 * gap n ≤ 2 * n + 7)
    (score_up : ∀ n : ℕ, 6 ≤ n → gap n < gap (n + 1) → score n ≤ score (n + 1))
    (n : ℕ) (hn : 6 ≤ n) :
    ∃ k : ℕ, n ≤ k ∧ k < 3 * n + 8 ∧ (k = n ∨ gap (k - 1) < gap k) ∧
      gap (k + 1) ≤ gap k ∧ score n ≤ score k := by
  have ex := run_ends gap gap_bound n (by omega)
  let t := Nat.find ex
  have ht : t < 2 * n + 8 ∧ gap (n + t + 1) ≤ gap (n + t) := Nat.find_spec ex
  have rising (i : ℕ) (hi : i < t) : gap (n + i) < gap (n + i + 1) := by
    have hmin := Nat.find_min ex hi
    by_contra! h
    exact hmin ⟨by omega, h⟩
  have climb (i : ℕ) : i ≤ t → score n ≤ score (n + i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      exact (ih (by omega)).trans (score_up (n + i) (by omega) (rising i (by omega)))
  refine ⟨n + t, by omega, by omega, ?_, ht.2, climb t le_rfl⟩
  by_cases h0 : t = 0
  · left; omega
  · right
    have h := rising (t - 1) (by omega)
    rwa [show n + (t - 1) + 1 = n + t by omega,
      show n + (t - 1) = n + t - 1 by omega] at h

/-- At most one index in any adjacent pair on the tail can be a crest. -/
theorem crests_not_successive (gap : ℕ → ℕ) {n : ℕ} (hn : 15647 ≤ n)
    (rightEdge : gap (n + 1) ≤ gap n) :
    ¬ (n + 1 = 15647 ∨ gap ((n + 1) - 1) < gap (n + 1)) := by
  rintro (h | h)
  · omega
  · simp only [Nat.add_sub_cancel] at h
    exact (not_lt_of_ge rightEdge) h

/-- Every tail score is dominated by the score at a crest of explicitly
bounded index. This also maps any positive score to a positive crest score.
On a rise use the crest to the right; on a non-rise step back one index. -/
theorem dominating_crest (gap : ℕ → ℕ) (score : ℕ → ℤ)
    (gap_bound : ∀ n : ℕ, 3 ≤ n → 3 * gap n ≤ 2 * n + 7)
    (score_up : ∀ n : ℕ, 6 ≤ n → gap n < gap (n + 1) → score n ≤ score (n + 1))
    (score_down : ∀ n : ℕ, gap (n + 1) ≤ gap n → score (n + 1) ≤ score n) : ∀ n : ℕ, 15647 ≤ n →
    ∃ k : ℕ, 15647 ≤ k ∧ k < 3 * n + 8 ∧ ((k = 15647 ∨ gap (k - 1) < gap k) ∧ gap (k + 1) ≤ gap k) ∧
       score n ≤ score k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hleft : n = 15647 ∨ gap (n - 1) < gap n
    · obtain ⟨k, hk, hb, htop, hright, hscore⟩ := crest_after gap score gap_bound score_up n (by omega)
      refine ⟨k, by omega, hb, ⟨?_, hright⟩, hscore⟩
      rcases htop with rfl | htop
      · exact hleft
      · exact Or.inr htop
    · obtain ⟨k, hk, hb, hc, hs⟩ := ih (n - 1) (by omega) (by omega)
      have hflat : gap n ≤ gap (n - 1) :=
        le_of_not_gt (fun h => hleft (Or.inr h))
      have he : n - 1 + 1 = n := by omega
      have h := score_down (n - 1) (by rwa [he])
      rw [he] at h
      exact ⟨k, hk, by omega, hc, h.trans hs⟩

end SquarePrimeCrest

namespace OMA.R_OeisA38098_conjecture2_R3

/-- Check the remaining potentially equal ratios in the finite prefix. -/
def H1 : Prop :=
  ∀ m n : ℕ, 2 ≤ m → m ≤ 15646 → m < n → n < 15648 → ¬ m.Coprime n →
    (m^2).primeCounting*n^2 ≠ (n^2).primeCounting*m^2

/-- Separate all positive early ratios from the decreasing tail. -/
def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → m ≤ 15646 →
    (15648^2 : ℕ).primeCounting*m^2 < (m^2).primeCounting*15648^2

/-- The quota is needed only at a rise followed by a non-rise. At the very
first index only the test on the right is needed. No two tested indices
can be consecutive. -/
def H3 : Prop :=
  let A (n : ℕ) := (n ^ 2).primeCounting
  let gap (n : ℕ) := A (n + 1) - A n
  ∀ n : ℕ, 15646 < n → (n = 15647 ∨ gap (n - 1) < gap n) →
    gap (n + 1) ≤ gap n → gap n * n ^ 2 ≤ (2 * n + 1) * A n

theorem tail_from_peaks (peaks : H3) : ∀ n : ℕ, 15646 < n →
    ((n + 1) ^ 2).primeCounting / ((n + 1 : ℚ) ^ 2) <
      (n ^ 2).primeCounting / (n : ℚ) ^ 2 := by
  let A (n : ℕ) : ℕ := (n ^ 2).primeCounting
  let gap (n : ℕ) : ℕ := A (n + 1) - A n
  let score (n : ℕ) : ℤ :=
    (gap n : ℤ) * (n : ℤ) ^ 2 - (2 * (n : ℤ) + 1) * (A n : ℤ)
  have A_next (n : ℕ) : A (n + 1) = A n + gap n := by
    have h : A n ≤ A (n + 1) :=
      Nat.monotone_primeCounting (Nat.pow_le_pow_left (Nat.le_succ n) 2)
    unfold gap
    omega

  /- A difference identity: the score rises with an increase in the integer
  gap count, but falls on a flat or decreasing count. -/
  have score_step (n : ℕ) :
      score (n + 1) - score n =
        ((n : ℤ) + 1) ^ 2 * ((gap (n + 1) : ℤ) - gap n) - 2 * (A (n + 1) : ℤ) := by
    have h : (A (n + 1) : ℤ) = (A n : ℤ) + gap n := by exact_mod_cast A_next n
    simp only [score, Nat.cast_add, Nat.cast_one, h]
    ring

  /- A six-wheel bound on a single interval; no distribution estimate is assumed. -/
  have gap_bound (n : ℕ) (hn : 3 ≤ n) : 3 * gap n ≤ 2 * n + 7 := by
    have hs : 6 ≤ n ^ 2 := by nlinarith
    have h := Nat.primeCounting_add_le (a := 6) (k := n ^ 2) (by decide) hs (2 * n + 1)
    rw [show n ^ 2 + (2 * n + 1) = (n + 1) ^ 2 by ring,
      show Nat.totient 6 = 2 by decide] at h
    change A (n + 1) ≤ A n + 2 * ((2 * n + 1) / 6 + 1) at h
    rw [A_next n] at h
    omega

  have twice_pi_le (x : ℕ) (hx : 30 ≤ x) : 2 * x.primeCounting ≤ x := by
    have h := Nat.primeCounting_add_le (a := 6) (k := 6) (by decide) le_rfl (x - 6)
    rw [show 6 + (x - 6) = x by omega, show Nat.totient 6 = 2 by decide,
      show Nat.primeCounting 6 = 3 by decide] at h
    omega

  have score_up (n : ℕ) (hn : 6 ≤ n) (hg : gap n < gap (n + 1)) :
      score n ≤ score (n + 1) := by
    have hp := twice_pi_le ((n + 1) ^ 2) (by nlinarith)
    change 2 * A (n + 1) ≤ (n + 1) ^ 2 at hp
    have hp' : 2 * (A (n + 1) : ℤ) ≤ ((n : ℤ) + 1) ^ 2 := by exact_mod_cast hp
    have hg' : (1 : ℤ) ≤ (gap (n + 1) : ℤ) - gap n := by omega
    have h := mul_le_mul_of_nonneg_left hg' (sq_nonneg ((n : ℤ) + 1))
    rw [mul_one] at h
    linarith only [score_step n, h, hp']

  have score_down (n : ℕ) (hg : gap (n + 1) ≤ gap n) :
      score (n + 1) ≤ score n := by
    have hg' : (gap (n + 1) : ℤ) - gap n ≤ 0 := by omega
    have h := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ((n : ℤ) + 1)) hg'
    have hp : (0 : ℤ) ≤ (A (n + 1) : ℤ) := by positivity
    linarith only [score_step n, h, hp]

  have score_le_iff (n : ℕ) :
      score n ≤ 0 ↔ gap n * n ^ 2 ≤ (2 * n + 1) * A n := by
    simp only [score, sub_nonpos]
    norm_cast

  /- Turn the closed integer quota into a strict rational comparison.
  Equality would give equal densities at the coprime indices n and n+1. -/
  have drop_of_score (n : ℕ) (hn : 2 ≤ n) (he : score n ≤ 0) :
      ((n + 1) ^ 2).primeCounting / ((n + 1 : ℚ) ^ 2) <
        (n ^ 2).primeCounting / (n : ℚ) ^ 2 := by
    have hd := (score_le_iff n).mp he
    have nonstrict : A (n + 1) * n ^ 2 ≤ A n * (n + 1) ^ 2 := by
      calc
        A (n + 1) * n ^ 2 = A n * n ^ 2 + gap n * n ^ 2 := by rw [A_next n, add_mul]
        _ ≤ A n * n ^ 2 + (2 * n + 1) * A n := Nat.add_le_add_left hd _
        _ = A n * (n + 1) ^ 2 := by ring
    have unequal := CrestCoprime.coprime_ne n (n + 1) (by omega) (by omega) (by simp)
    have strict : ((n + 1) ^ 2).primeCounting * n ^ 2 <
        (n ^ 2).primeCounting * (n + 1) ^ 2 := lt_of_le_of_ne nonstrict (Ne.symm unequal)
    have dn : (0 : ℚ) < (n : ℚ) ^ 2 := by positivity
    have ds : (0 : ℚ) < (n + 1 : ℚ) ^ 2 := by positivity
    apply (div_lt_div_iff₀ ds dn).mpr
    exact_mod_cast strict
  intro n hn
  obtain ⟨k, hk, -, ⟨hl, hr⟩, hs⟩ :=
    SquarePrimeCrest.dominating_crest gap score gap_bound score_up score_down n (by omega)
  exact drop_of_score n (by omega)
    (hs.trans ((score_le_iff k).mpr (peaks k (by omega) hl hr)))

theorem main : H1 → H2 → H3 → type_of% @OeisA38098.conjecture2 := by
  intro finite anchor peaks
  have drop := tail_from_peaks peaks
  refine ⟨CrestFinite.injective_of_prefix 15646 15648 (by decide) ?_ anchor drop, drop⟩
  intro m n hm ht hmn hn
  by_cases hc : m.Coprime n
  · exact CrestCoprime.coprime_ne m n (by omega) (by omega) hc
  · exact finite m n hm ht hmn hn hc

end OMA.R_OeisA38098_conjecture2_R3
