import OMAStatements.S_oeis_a045917

-- Reduction oeis-a045917.R1
-- Credit: @UlteriorAI

/-!
# A045917 and the change in Goldbach counts under doubling

If both parts of every partition of `2 * n` stay prime upon adding `2 * n`,
each off-diagonal pair produces two partitions of `4 * n`. The diagonal itself
would have translate `3 * n`. This gives `doubling_bound`.

`classification_through_cutoff` proves Ianakiev's classification for
`2 ≤ n ≤ 22564`. Above this range, `H1` supplies the opposite strict count
inequality. `tail_of_last_terms` derives it from Craig J. Beisel's proposed
last terms for the strict and equality cases in A335226 and A335250.

`H2` uses the odd-prime count of the published A352298 statement. The proof
converts it to the counting convention of Ahmad J. Masad's A045917 conjecture.

The source entries are OEIS A045917 (Ivan N. Ianakiev and Ahmad J. Masad), A335226 and
A335250 (Craig J. Beisel), and A352298 (Chai Wah Wu). The corresponding
published Lean statements are credited to @Dugongue, @darealpandaboi and
@bear20252026 in the upstream repository.
-/

namespace OMA.R_oeis_a045917_R1

open OMA.S_oeis_a045917

private def smallerParts (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun p => p.Prime ∧ (2 * n - p).Prime

private theorem mem_smallerParts {n p : ℕ} :
    p ∈ smallerParts n ↔ p ≤ n ∧ p.Prime ∧ (2 * n - p).Prime := by
  simp [smallerParts]

/-- The diagonal partition of a prime midpoint has composite translate 3n. -/
private theorem midpoint_not_prime {n : ℕ} (hn : 2 ≤ n)
    (extend : ∀ p, InDecomp n p → (2 * n + p).Prime) : ¬n.Prime := by
  intro hp
  have self : InDecomp n n := ⟨by omega, hp, (show 2 * n - n = n by omega).symm ▸ hp⟩
  have hd : 3 ∣ 2 * n + n := ⟨n, by omega⟩
  rcases (Nat.dvd_prime (extend n self)).mp hd with h | h <;> omega

/-- A partition `p+q=2n` gives the two smaller parts `p,q` in partitions of
`4n`. The images lie on opposite sides of `n` once the diagonal is excluded. -/
theorem doubling_bound {n : ℕ} (hn : 2 ≤ n)
    (extend : ∀ p, InDecomp n p → (2 * n + p).Prime) : 2 * a n ≤ a (2 * n) := by
  have hnp := midpoint_not_prime hn extend
  have smaller {p} (hp : p ∈ smallerParts n) : p < n := by
    obtain ⟨hle, hpr, _⟩ := mem_smallerParts.mp hp
    exact lt_of_le_of_ne hle (fun e => hnp (e ▸ hpr))
  have splitPair {p} (hp : p ∈ smallerParts n) :
      p ∈ smallerParts (2 * n) ∧ 2 * n - p ∈ smallerParts (2 * n) := by
    obtain ⟨hle, hpr, hqr⟩ := mem_smallerParts.mp hp
    have hback : 2 * n - (2 * n - p) = p := by omega
    have he₁ := extend p ⟨by omega, hpr, hqr⟩
    have he₂ := extend (2 * n - p) ⟨by omega, hqr, hback.symm ▸ hpr⟩
    constructor
    · apply mem_smallerParts.mpr
      exact ⟨by omega, hpr, (show 2 * (2 * n) - p = 2 * n + (2 * n - p) by omega).symm ▸ he₂⟩
    · apply mem_smallerParts.mpr
      exact ⟨by omega, hqr, (show 2 * (2 * n) - (2 * n - p) = 2 * n + p by omega).symm ▸ he₁⟩
  let reflect := fun p : ℕ => 2 * n - p
  have inj : Set.InjOn reflect (smallerParts n : Set ℕ) := by
    intro p hp q hq he
    have hp' := smaller hp
    have hq' := smaller hq
    change 2 * n - p = 2 * n - q at he
    omega
  have disj : Disjoint (smallerParts n) ((smallerParts n).image reflect) := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp hi
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hi
    have hp' := smaller hp
    have hq' := smaller hq
    change 2 * n - q < n at hp'
    omega
  have sub : smallerParts n ∪ (smallerParts n).image reflect ⊆ smallerParts (2 * n) := by
    intro p hp
    rcases Finset.mem_union.mp hp with hl | hr
    · exact (splitPair hl).1
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
      exact (splitPair hq).2
  have hcard := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint disj, Finset.card_image_of_injOn inj, ← two_mul] at hcard
  exact hcard

/-- Primality on the certificate range. Every composite below 301² has a
prime divisor at most 300. The kernel computes the gcd with 300! directly. -/
private def primeFlag (k : ℕ) : Bool :=
  if k ≤ 300 then decide k.Prime else decide (k.gcd (Nat.factorial 300) = 1)

private theorem primeFlag_iff {k : ℕ} (hk : k < 301 ^ 2) :
    primeFlag k = true ↔ k.Prime := by
  unfold primeFlag
  split_ifs with hsmall
  · exact decide_eq_true_iff
  rw [decide_eq_true_eq]
  change k.Coprime (Nat.factorial 300) ↔ k.Prime
  refine ⟨fun h => ?_, fun hp => hp.coprime_factorial_of_lt (by omega)⟩
  have hmin := (Nat.coprime_factorial_iff (by omega : k ≠ 1)).mp h
  by_contra hcomp
  have hsquare := Nat.minFac_sq_le_self (by omega : 0 < k) hcomp
  have hbound : 301 ^ 2 ≤ k.minFac ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

/-- Trial smaller primes. Both possible translates are tested for each pair. -/
private def trialParts : List ℕ := (List.range 212).filter fun p => decide p.Prime

private def badPair (n p : ℕ) : Bool :=
  decide (p ≤ n) && primeFlag (2 * n - p) &&
    (!primeFlag (2 * n + p) || !primeFlag (4 * n - p))

private theorem has_bad_part {n : ℕ} (hn : n ≤ 22564)
    (h : trialParts.any (badPair n) = true) :
    ∃ p, InDecomp n p ∧ ¬(2 * n + p).Prime := by
  obtain ⟨p, hp, hb⟩ := List.any_eq_true.mp h
  have hprime : p.Prime := of_decide_eq_true (List.mem_filter.mp hp).2
  simp only [badPair, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at hb
  obtain ⟨⟨hpn, hq⟩, hc⟩ := hb
  have hqprime := (primeFlag_iff (k := 2 * n - p) (by omega)).mp hq
  rcases hc with hpbad | hqbad
  · refine ⟨p, ⟨by omega, hprime, hqprime⟩, fun hgood => ?_⟩
    have := (primeFlag_iff (k := 2 * n + p) (by omega)).mpr hgood
    simp_all
  · have hback : 2 * n - (2 * n - p) = p := by omega
    refine ⟨2 * n - p, ⟨by omega, hqprime, hback.symm ▸ hprime⟩, fun hgood => ?_⟩
    rw [show 2 * n + (2 * n - p) = 4 * n - p by omega] at hgood
    have := (primeFlag_iff (k := 4 * n - p) (by omega)).mpr hgood
    simp_all

/-- Test consecutive indices in a block, stopping at the first failure. -/
private def checkBlock : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, n => trialParts.any (badPair n) && checkBlock k (n + 1)

private theorem checkBlock_spec {k n : ℕ} (h : checkBlock k n = true)
    {m : ℕ} (hm : n ≤ m) (hm' : m < n + k) : trialParts.any (badPair m) = true := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [checkBlock, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hm with rfl | hlt
    · exact h.1
    · exact ih h.2 (by omega) (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
private theorem blocks_ok (g : ℕ) (hg : g < 11) :
    ((List.range 8).all fun i => checkBlock 256 (7 + 256 * (8 * g + i))) = true := by
  interval_cases g <;> decide +kernel

set_option maxRecDepth 8192 in
private theorem last_block_ok : checkBlock 30 22535 = true := by decide +kernel

private theorem finite_obstruction {n : ℕ} (hn : 7 ≤ n) (hbound : n ≤ 22564) :
    ∃ p, InDecomp n p ∧ ¬(2 * n + p).Prime := by
  apply has_bad_part hbound
  by_cases hearly : n < 22535
  · let j := (n - 7) / 256
    have hj : j < 88 := by dsimp [j]; omega
    have hi : j % 8 ∈ List.range 8 := List.mem_range.mpr (by omega)
    have hb := List.all_eq_true.mp (blocks_ok (j / 8) (by omega)) (j % 8) hi
    rw [show 8 * (j / 8) + j % 8 = j by omega] at hb
    exact checkBlock_spec hb (by dsimp [j]; omega) (by dsimp [j]; omega)
  · exact checkBlock_spec last_block_ok (by omega) (by omega)

/-- The partition count used in the published A352298 statement. -/
private def oddPrimeWays (m : ℕ) : ℕ :=
  ((Finset.Icc 3 (m / 2)).filter fun p => p.Prime ∧ (m - p).Prime).card

private theorem even_of_pos_oddPrimeWays {m : ℕ} (h : 0 < oddPrimeWays m) : Even m ∧ 6 ≤ m := by
  obtain ⟨p, hp⟩ := Finset.card_pos.mp h
  obtain ⟨hi, hpr, hqr⟩ := Finset.mem_filter.mp hp
  obtain ⟨hp3, hle⟩ := Finset.mem_Icc.mp hi
  have hpodd := hpr.eq_two_or_odd.resolve_left (by omega)
  have hqodd := hqr.eq_two_or_odd.resolve_left (by omega)
  exact ⟨⟨m / 2, by omega⟩, by omega⟩

private theorem even_count {n : ℕ} (hn : 2 < n) : oddPrimeWays (2 * n) = a n := by
  unfold oddPrimeWays a
  apply congrArg Finset.card
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  constructor
  · rintro ⟨⟨_, hle⟩, hp, hq⟩
    exact ⟨by omega, hp, hq⟩
  · rintro ⟨hle, hp, hq⟩
    have p_ne_two : p ≠ 2 := by
      rintro rfl
      have hd : 2 ∣ 2 * n - 2 := ⟨n - 1, by omega⟩
      rcases (Nat.dvd_prime hq).mp hd with he | he <;> omega
    exact ⟨⟨by have := hp.two_le; omega, by omega⟩, hp, hq⟩

private theorem all_multiplicities
    (h : ∀ k : ℕ, 2 ≤ k → ∃ m : ℕ, oddPrimeWays m = k) :
    ∀ k : ℕ, ∃ n : ℕ, a n = k := by
  intro k
  by_cases hk : 2 ≤ k
  · obtain ⟨m, hm⟩ := h k hk
    have hpos : 0 < oddPrimeWays m := by omega
    obtain ⟨⟨n, hn⟩, hm6⟩ := even_of_pos_oddPrimeWays hpos
    rw [show m = 2 * n by omega] at hm
    have hn' : 2 < n := by omega
    exact ⟨n, (even_count hn').symm.trans hm⟩
  · interval_cases k <;> first | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩

/-- Beisel's two-odd-prime convention agrees with the half-interval count. -/
private theorem beiselCount_eq (m : ℕ) :
    ((Finset.range (m + 1)).filter fun p =>
      p.Prime ∧ p ≠ 2 ∧ (m - p).Prime ∧ m - p ≠ 2 ∧ p ≤ m - p).card = oddPrimeWays m := by
  unfold oddPrimeWays
  apply congrArg Finset.card
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨hle, hp, hne, hq, _, hpq⟩
    have := hp.two_le
    exact ⟨⟨by omega, by omega⟩, hp, hq⟩
  · rintro ⟨⟨hp3, hle⟩, hp, hq⟩
    exact ⟨by omega, hp, by omega, hq, by omega, by omega⟩

private theorem small_examples {n : ℕ} (hn : n = 4 ∨ n = 6) :
    ∀ p, InDecomp n p → (2 * n + p).Prime := by
  intro p ⟨hle, hp, hq⟩
  rcases hn with rfl | rfl <;> norm_num at hle <;> interval_cases p <;> norm_num at *

/-- Unconditional classification over the full range of the two proposed last terms. -/
theorem classification_through_cutoff {n : ℕ} (hn : 2 ≤ n) (hbound : n ≤ 22564) :
    (∀ p, InDecomp n p → (2 * n + p).Prime) ↔ n = 4 ∨ n = 6 := by
  refine ⟨fun extend => ?_, small_examples⟩
  by_cases hsmall : n < 7
  · have hnp := midpoint_not_prime hn extend
    interval_cases n <;> norm_num at *
  · obtain ⟨p, hp, hbad⟩ := finite_obstruction (by omega) hbound
    exact (hbad (extend p hp)).elim

/-- Eventual strict inequality on the composite, decomposable midpoints. -/
def H1 : Prop := ∀ n : ℕ, 22564 < n → ¬n.Prime → (∃ p, OMA.S_oeis_a045917.InDecomp n p) →
  OMA.S_oeis_a045917.a (2 * n) < 2 * OMA.S_oeis_a045917.a n

/-- The existing A352298 multiplicity conjecture, in its odd-prime convention. -/
def H2 : Prop := ∀ k : ℕ, 2 ≤ k → ∃ m : ℕ,
  ((Finset.Icc 3 (m / 2)).filter fun p => p.Prime ∧ (m - p).Prime).card = k

/-- Beisel's proposed last terms for A335226 and A335250 imply the strict
inequality past the larger of their two thresholds. -/
theorem tail_of_last_terms :
    let G := fun m : ℕ => ((Finset.range (m + 1)).filter fun p =>
      p.Prime ∧ p ≠ 2 ∧ (m - p).Prime ∧ m - p ≠ 2 ∧ p ≤ m - p).card
    IsGreatest {n : ℕ | 1 ≤ n ∧ 2 * G (2 * n) < G (4 * n)} 22564 →
    IsGreatest {n : ℕ | 1 ≤ n ∧ 2 * G (2 * n) = G (4 * n)} 11749 → H1 := by
  intro G larger equal n hn _ _
  have hc : G (2 * n) = a n := (beiselCount_eq _).trans (even_count (by omega))
  have hd : G (4 * n) = a (2 * n) := by
    rw [show 4 * n = 2 * (2 * n) by omega]
    exact (beiselCount_eq _).trans (even_count (by omega))
  by_contra! hbad
  rcases lt_or_eq_of_le hbad with hlt | heq
  · have : n ≤ 22564 := larger.2 ⟨by omega, by simpa only [hc, hd] using hlt⟩
    omega
  · have : n ≤ 11749 := equal.2 ⟨by omega, by simpa only [hc, hd] using heq⟩
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a045917.main := by
  intro htail hcounts
  refine ⟨?_, all_multiplicities hcounts⟩
  intro n hn hdecomp
  by_cases hbound : n ≤ 22564
  · exact classification_through_cutoff hn hbound
  refine ⟨fun extend => ?_, small_examples⟩
  have hstrict := htail n (by omega) (midpoint_not_prime hn extend) hdecomp
  exact (Nat.not_lt_of_ge (doubling_bound hn extend) hstrict).elim

end OMA.R_oeis_a045917_R1
