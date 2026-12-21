import OMAReductions.R_Erdos269_erdos_269_variants_irrational_R1_H2_R1
import Mathlib

/-! Erdős problem 269, denominator step of reduction receipt #21291.
PR #202523 first proved the step with constant 30. The present bound 6
is optimal already at the prefix of length one. The prime-power argument for enumerating smooth numbers follows the merged
proof of Erdos269.erdos_269.variants.infinite (PR #1542). The complementary-divisor
argument below applies to every strictly increasing sequence of positives,
as in checker DONE note #1519143. -/
open Erdos269 Finset

private theorem middle_bound {f : ℕ → ℕ} (inc : StrictMono f) (pos : ∀ i, 0 < f i)
    {L n : ℕ} (hL : 0 < L) (dvdL : ∀ i < n, f i ∣ L) {i : ℕ} (hi : i < n) :
    (i + 1) * (n - i) ≤ L := by
  have grow (j : ℕ) : j + 1 ≤ f j := by
    induction j with
    | zero => exact pos 0
    | succ j ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (inc (Nat.lt_succ_self j)))
  let g (j : ℕ) := L / f j
  have eqn (j) (hj : j < n) : f j * g j = L := Nat.mul_div_cancel' (dvdL j hj)
  have gpos (j) (hj : j < n) : 0 < g j :=
    Nat.div_pos (Nat.le_of_dvd hL (dvdL j hj)) (pos j)
  have drop (j) (hj : j+1 < n) : g (j+1) < g j := by
    by_contra! h
    have hlt := Nat.mul_lt_mul_of_pos_right (inc (show j < j+1 by omega)) (gpos j (by omega))
    have hle := Nat.mul_le_mul_left (f (j+1)) h
    have bad := hlt.trans_le hle
    rw [eqn j (by omega), eqn (j+1) hj] at bad
    exact (Nat.lt_irrefl L) bad
  have count (t j) (hj : j+t < n) : t+1 ≤ g j := by
    induction t generalizing j with
    | zero => exact gpos j (by omega)
    | succ t ih =>
      have := ih (j+1) (by omega)
      have := drop j (by omega)
      omega
  have h := count (n-i-1) i (by omega)
  exact (Nat.mul_le_mul (grow i) (show n-i ≤ g i by omega)).trans (eqn i hi).le

private theorem optimal_bound (P : Finset ℕ) (primes : ∀ p ∈ P, Nat.Prime p) (card : 3 ≤ P.card) :
    IsLeast {C : ℕ | ∀ n : ℕ, (n+1)*(n+2) ≤ C * partialLcm P n} 6 := by
  constructor
  swap
  · intro C hC
    have one : IsLeast (Set.ofPred (HasPrimeFactorsIn (P : Set ℕ))) 1 := by
      refine ⟨⟨by decide, fun p hp hd ↦ ?_⟩, fun k hk ↦ hk.1⟩
      exact (hp.not_dvd_one hd).elim
    have first : a P 0 = 1 := by rw [a, Nat.nth_zero, one.csInf_eq]
    simpa [partialLcm, first] using hC 1
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
  have prime := primes p hp
  have inf : (Set.ofPred (HasPrimeFactorsIn (P : Set ℕ))).Infinite := by
    apply (Set.infinite_range_of_injective (pow_right_strictMono₀ prime.one_lt).injective).mono
    rintro x ⟨k, rfl⟩
    refine ⟨pow_pos prime.pos _, fun q hq hd ↦ ?_⟩
    exact (Nat.prime_dvd_prime_iff_eq hq prime).mp (hq.dvd_of_dvd_pow hd) ▸ hp
  let f := a (P : Set ℕ)
  have inc : StrictMono f := Nat.nth_strictMono inf
  have pos (j : ℕ) : 0 < f j := (Nat.nth_mem_of_infinite inf j).1
  intro n
  change (n+1)*(n+2) ≤ 6 * (range n).lcm f
  cases n with
  | zero => simp
  | succ m =>
    let L := (range (m+1)).lcm f
    have hL : 0 < L := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun j _ ↦ (pos j).ne')
    have dvdL (j) (hj : j < m+1) : f j ∣ L := Finset.dvd_lcm (mem_range.mpr hj)
    change (m+1+1)*(m+1+2) ≤ 6*L
    obtain ⟨k, hk | hk⟩ : ∃ k, m = 2*k ∨ m = 2*k+1 := ⟨m/2, by omega⟩
    · have h := middle_bound inc pos hL dvdL (i := k) (by omega)
      rw [show m+1-k = k+1 by omega] at h
      rw [hk]
      nlinarith
    · have h := middle_bound inc pos hL dvdL (i := k) (by omega)
      rw [show m+1-k = k+2 by omega] at h
      rw [hk]
      nlinarith

theorem OMA.solution : OMA.R_Erdos269_erdos_269_variants_irrational_R1_H2_R1.H1 := by
  intro P primes card
  exact ⟨6, (optimal_bound P primes card).1⟩
