import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R1_H2_R1_H2_R1

/-!
# A centered sieve for fixed shifts

Keep a translate when each entry y exceeds one and has least prime
factor greater than its cube root. This retains primes and products
of two primes, including squares. The proposed relative mass of the
second class is log 2, suggested by integrating 1/(t(1-t)) from
1/3 to 1/2, where t is the logarithmic size of the smaller factor.

The two estimates below are conjectural. The finite identity is exact.
On this sifted set, giving weight log 2 to the prime class and -1 to
the other class lets a product of one plus the weight isolate precisely
the desired translates. Only nonempty mixed moments require cancellation.
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R1_H2_R1_H2_R1_H2_R1

open HardyLittlewood Filter Real Finset
open scoped Topology

private theorem admissible_iff {k : ℕ} {m : Fin k.succ → ℕ}
    (hm : m 0 = 0) (hs : StrictMono m) (he : ∀ i ≠ 0, Even (m i))
    (hr : ∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, Nat.numResidues q m < q)
    (p : ℕ) : IsAdmissiblePrimeConstellation m p ↔ ∀ i, (p + m i).Prime := by
  refine ⟨fun h => h.1.2.2, fun hp => ⟨⟨hm, ?_, hp⟩, ?_⟩⟩
  · intro i hi
    exact ⟨hm ▸ hs (Fin.pos_of_ne_zero hi), he i hi⟩
  intro q hq hsurj
  have surj : Function.Surjective (fun i => (m i : ZMod q)) := by
    intro a
    obtain ⟨i, hi⟩ := hsurj ((p : ZMod q) + a)
    exact ⟨i, add_left_cancel hi⟩
  rcases hq.eq_two_or_odd with rfl | hodd
  · obtain ⟨i, hi⟩ := surj 1
    have hi2 : 2 ∣ m i := by
      by_cases h : i = 0
      · simp [h, hm]
      · exact even_iff_two_dvd.mp (he i h)
    exact zero_ne_one (((ZMod.natCast_eq_zero_iff _ 2).mpr hi2).symm.trans hi)
  · have h3 : 3 ≤ q := by
      have := hq.two_le
      omega
    have : NeZero q := ⟨hq.ne_zero⟩
    have hlt : Nat.numResidues q m < q := hr ⟨q, hq, h3⟩
    rw [Nat.numResidues, Set.range_eq_univ.mpr surj, Set.ncard_univ,
      Nat.card_eq_fintype_card, ZMod.card] at hlt
    exact lt_irrefl _ hlt

private theorem sieve_identity {k : ℕ} (m : Fin k.succ → ℕ)
    (hm : m 0 = 0) (hs : StrictMono m) (he : ∀ i ≠ 0, Even (m i))
    (hr : ∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, Nat.numResidues q m < q)
    (n : ℕ) :
    let A := (range (n+1)).filter fun p =>
      ∀ i, 1 < p + m i ∧ p + m i < (p + m i).minFac ^ 3
    let w := fun (p : ℕ) (i : Fin k.succ) =>
      if p + m i < (p + m i).minFac ^ 2 then log 2 else (-1 : ℝ)
    (∑ S ∈ (univ : Finset (Fin k.succ)).powerset, ∑ p ∈ A, ∏ i ∈ S, w p i) =
      (1 + log 2) ^ k.succ * (Nat.primeTupleCounting m n : ℝ) := by
  classical
  intro A w
  have hfilter : A.filter (IsAdmissiblePrimeConstellation m) =
      (range (n+1)).filter (IsAdmissiblePrimeConstellation m) := by
    ext p
    simp only [A, mem_filter]
    refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
    intro i
    have hp := (admissible_iff hm hs he hr p).mp h.2 i
    rw [hp.minFac_eq]
    exact ⟨hp.one_lt, lt_self_pow₀ hp.one_lt (by decide)⟩
  rw [Nat.primeTupleCounting, Nat.count_eq_card_filter_range, ← hfilter,
    ← sum_boole, mul_sum, sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [← prod_one_add]
  by_cases h : IsAdmissiblePrimeConstellation m p
  · rw [if_pos h, mul_one]
    have hw (i : Fin k.succ) : w p i = log 2 := by
      have hi := (admissible_iff hm hs he hr p).mp h i
      dsimp [w]
      rw [hi.minFac_eq, if_pos (lt_self_pow₀ hi.one_lt (by decide))]
    simp [hw]
  · rw [if_neg h, mul_zero]
    rw [admissible_iff hm hs he hr] at h
    push Not at h
    obtain ⟨i, hi⟩ := h
    have hpos := ((mem_filter.mp hp).2 i).1
    have hle := Nat.minFac_sq_le_self (by omega : 0 < p + m i) hi
    exact prod_eq_zero (mem_univ i) (by simp [w, not_lt.mpr hle])

/-- The unsigned count after removing factors up to the individual cube roots. -/
def H1 : Prop :=
  ∀ {k : ℕ} (m : Fin k.succ → ℕ), m 0 = 0 → StrictMono m → (∀ i ≠ 0, Even (m i)) →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, Nat.numResidues q m < q) →
    ∀ C : ℝ, 0 < C →
      Tendsto (fun s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} =>
        2 ^ k * ∏ q ∈ s,
          (1 - (Nat.numResidues q m : ℝ) / q) / (1 - 1 / q) ^ k.succ)
        atTop (𝓝 C) →
      Tendsto (fun n : ℕ =>
        let A := (range (n+1)).filter fun p =>
          ∀ i, 1 < p + m i ∧ p + m i < (p + m i).minFac ^ 3
        (A.card : ℝ) / (∫ t in (2 : ℝ)..n, 1 / t.log ^ k.succ))
        atTop (𝓝 ((1 + log 2) ^ k.succ * C))

/-- Cancellation for every nonempty set of marked coordinates.
The square threshold distinguishes the two possible factor counts. -/
def H2 : Prop :=
  ∀ {k : ℕ} (m : Fin k.succ → ℕ), m 0 = 0 → StrictMono m → (∀ i ≠ 0, Even (m i)) →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, Nat.numResidues q m < q) →
    ∀ S : Finset (Fin k.succ), S.Nonempty →
      Tendsto (fun n : ℕ =>
        let A := (range (n+1)).filter fun p =>
          ∀ i, 1 < p + m i ∧ p + m i < (p + m i).minFac ^ 3
        (∑ p ∈ A, ∏ i ∈ S,
          if p + m i < (p + m i).minFac ^ 2 then log 2 else (-1 : ℝ)) /
          (∫ t in (2 : ℝ)..n, 1 / t.log ^ k.succ))
        atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro mass cancel k m hm hs he hr C hC hlim j
  let A := fun n : ℕ => (range (n+1)).filter fun p =>
    ∀ i, 1 < p + m i ∧ p + m i < (p + m i).minFac ^ 3
  let w := fun (p : ℕ) (i : Fin k.succ) =>
    if p + m i < (p + m i).minFac ^ 2 then log 2 else (-1 : ℝ)
  let I := fun n : ℕ => ∫ t in (2 : ℝ)..n, 1 / t.log ^ k.succ
  let M := fun (S : Finset (Fin k.succ)) (n : ℕ) =>
    (∑ p ∈ A n, ∏ i ∈ S, w p i) / I n
  let B := (1 + log 2) ^ k.succ
  let T := (univ : Finset (Fin k.succ)).powerset
  have hB : 0 < B := pow_pos (by linarith [log_pos (by norm_num : (1 : ℝ) < 2)]) _
  have hzero : Tendsto (fun n => ∑ S ∈ T.erase ∅, M S n) atTop (𝓝 0) := by
    have h := tendsto_finsetSum (f := M) (a := fun _ => (0 : ℝ)) (T.erase ∅)
      (fun S hS => cancel m hm hs he hr S (nonempty_iff_ne_empty.mpr (mem_erase.mp hS).1))
    simpa only [sum_const_zero] using h
  have hempty : Tendsto (M ∅) atTop (𝓝 (B * C)) := by
    have h : Tendsto (fun n => ((A n).card : ℝ) / I n) atTop (𝓝 (B * C)) :=
      mass m hm hs he hr C hC hlim
    simpa [M] using h
  have hcount : Tendsto (fun n => (Nat.primeTupleCounting m n : ℝ) / I n) atTop (𝓝 C) := by
    have h := (hzero.add hempty).div_const B
    rw [zero_add, mul_div_cancel_left₀ _ hB.ne'] at h
    apply h.congr'
    filter_upwards with n
    rw [sum_erase_add T (fun S => M S n) (show ∅ ∈ T by simp [T])]
    simp only [M, ← Finset.sum_div]
    have hid : (∑ S ∈ T, ∑ p ∈ A n, ∏ i ∈ S, w p i) =
        B * (Nat.primeTupleCounting m n : ℝ) := sieve_identity m hm hs he hr n
    rw [hid, mul_div_assoc, mul_div_cancel_left₀ _ hB.ne']
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hcount (1 / ((j : ℝ) + 1)) (by positivity)
  exact ⟨N, fun n hn => by simpa only [Real.dist_eq] using (hN n hn).le⟩

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R1_H2_R1_H2_R1_H2_R1
