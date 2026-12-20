import OMAReductions.R_oeis_a397456_R1
import Mathlib

-- Proof of oeis-a397456.R1.H1: for 2-digit and 3-digit primes, every even gap other than 6
-- occurs less often between consecutive primes than the gap 6.
-- Credit: @bigdegenenergy
-- Method: the primality test in `gapCount` is replaced by a Boolean trial-division test
-- (`isP`, exact below 1024). The kernel then counts the gaps 2, 4, ..., 20 directly
-- (gap 6 occurs 7 times for 2-digit primes and 37 times for 3-digit primes). Gaps above 21
-- cannot occur: every prime p with p + 20 < 1000 has another prime in (p, p + 20].

open OMA.S_oeis_a397456

namespace OMA.P_oeis_a397456_R1_H1

/-- `nd p c`: no `m` with `2 ≤ m ≤ c` and `m < p` divides `p`. -/
private def nd (p : ℕ) : ℕ → Bool
  | 0 => true
  | m + 1 => (decide (m + 1 < 2) || decide (p ≤ m + 1) || !(decide (p % (m + 1) = 0))) && nd p m

private theorem nd_sound (p : ℕ) : ∀ c : ℕ, nd p c = true →
    ∀ m, m ≤ c → 2 ≤ m → m < p → p % m ≠ 0
  | 0, _, m, hm, h2, _ => absurd h2 (by omega)
  | c + 1, h, m, hm, h2, hp => by
    have h' : ((decide (c + 1 < 2) || decide (p ≤ c + 1) || !(decide (p % (c + 1) = 0))) &&
        nd p c) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_or_ge m (c + 1) with hlt | hge
    · exact nd_sound p c h'.2 m (by omega) h2 hp
    · have hmc : m = c + 1 := by omega
      subst hmc
      have h1 := h'.1
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
        at h1
      rcases h1 with (h1 | h1) | h1
      · omega
      · omega
      · exact h1

private theorem nd_complete (p : ℕ) (hp : ∀ m, 2 ≤ m → m < p → p % m ≠ 0) :
    ∀ c : ℕ, nd p c = true
  | 0 => rfl
  | c + 1 => by
    have h' : nd p (c + 1) = ((decide (c + 1 < 2) || decide (p ≤ c + 1) ||
        !(decide (p % (c + 1) = 0))) && nd p c) := rfl
    rw [h', nd_complete p hp c, Bool.and_true]
    by_cases h2 : c + 1 < 2
    · simp [h2]
    · by_cases h3 : p ≤ c + 1
      · simp [h3]
      · have h4 := hp (c + 1) (by omega) (by omega)
        simp [h4]

/-- Trial division by all `m ≤ 31`. This decides primality for `p < 32 ^ 2`. -/
private def isP (p : ℕ) : Bool := decide (2 ≤ p) && nd p 31

private theorem isP_prime {p : ℕ} (hp : p < 1024) (h : isP p = true) : Nat.Prime p := by
  unfold isP at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  refine Nat.prime_def_le_sqrt.2 ⟨h.1, fun m h2 hm hd => ?_⟩
  have hs : Nat.sqrt p < 32 := Nat.sqrt_lt'.2 (by omega)
  have hs2 : Nat.sqrt p < p := Nat.sqrt_lt_self (by omega)
  exact nd_sound p 31 h.2 m (by omega) h2 (by omega) (Nat.mod_eq_zero_of_dvd hd)

private theorem prime_isP {p : ℕ} (h : Nat.Prime p) : isP p = true := by
  unfold isP
  have h' := Nat.prime_def_lt'.1 h
  rw [nd_complete p (fun m h2 hlt hmod => h'.2 m h2 hlt (Nat.dvd_of_mod_eq_zero hmod)) 31,
    Bool.and_true, decide_eq_true_eq]
  exact h'.1

private theorem isP_iff {p : ℕ} (hp : p < 1024) : isP p = true ↔ Nat.Prime p :=
  ⟨isP_prime hp, prime_isP⟩

/-- No number strictly between `p` and `p + g` passes `isP`. -/
private def nb (p g : ℕ) : Bool := decide (∀ i < g - 1, isP (p + 1 + i) = false)

/-- Boolean form of the filter predicate of `gapCount`, with `hi = 10 ^ n`. -/
private def bp (hi p g : ℕ) : Bool :=
  decide (0 < g ∧ p + g < hi) && isP p && isP (p + g) && nb p g

private theorem pred_iff (hi p g : ℕ) (hhi : hi ≤ 1000) :
    (0 < g ∧ p + g < hi ∧ p.Prime ∧ (p + g).Prime ∧ ∀ m ∈ Finset.Ioo p (p + g), ¬ m.Prime) ↔
      bp hi p g = true := by
  unfold bp nb
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨⟨⟨⟨h1, h2⟩, (isP_iff (by omega)).2 h3⟩, (isP_iff (by omega)).2 h4⟩, fun i hi' => ?_⟩
    have hn := h5 (p + 1 + i) (Finset.mem_Ioo.2 ⟨by omega, by omega⟩)
    cases hb : isP (p + 1 + i) with
    | false => rfl
    | true => exact absurd ((isP_iff (by omega)).1 hb) hn
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    refine ⟨h1, h2, (isP_iff (by omega)).1 h3, (isP_iff (by omega)).1 h4, fun m hm hpm => ?_⟩
    rw [Finset.mem_Ioo] at hm
    have h6 := h5 (m - p - 1) (by omega)
    rw [show p + 1 + (m - p - 1) = m by omega, (isP_iff (by omega)).2 hpm] at h6
    exact Bool.noConfusion h6

/-- `gapCount` with the Boolean predicate. -/
private def bc (n g : ℕ) : ℕ :=
  ((Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter (fun p => bp (10 ^ n) p g = true)).card

private theorem pow_le_1000 {n : ℕ} (hn : n ≤ 3) : 10 ^ n ≤ 1000 :=
  le_trans (Nat.pow_le_pow_right (by norm_num) hn) (by norm_num)

private theorem gc_eq {n : ℕ} (hn : n ≤ 3) (g : ℕ) : gapCount n g = bc n g := by
  unfold gapCount bc
  exact congrArg Finset.card
    (Finset.filter_congr (fun p _ => pred_iff (10 ^ n) p g (pow_le_1000 hn)))

private theorem v2 : bc 2 6 = 7 := by decide +kernel

private theorem v3 : bc 3 6 = 37 := by decide +kernel

private theorem small2 : ∀ k < 11, 1 ≤ k → k ≠ 3 → bc 2 (2 * k) < 7 := by decide +kernel

private theorem small3 : ∀ k < 11, 1 ≤ k → k ≠ 3 → bc 3 (2 * k) < 37 := by decide +kernel

/-- Every prime `p` with `p + 20 < 1000` has a prime in `(p, p + 20]`. -/
private theorem gapok : ∀ p < 1000, isP p = true → p + 20 < 1000 →
    ∃ i < 20, isP (p + 1 + i) = true := by decide +kernel

private theorem large {n : ℕ} (hn : n ≤ 3) (g : ℕ) (hg : 21 < g) : bc n g = 0 := by
  unfold bc
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hb
  have h1000 := pow_le_1000 hn
  unfold bp nb at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨_, h2⟩, h3⟩, _⟩, h5⟩ := hb
  obtain ⟨i, hi, hpi⟩ := gapok p (by omega) h3 (by omega)
  rw [h5 i (by omega)] at hpi
  exact Bool.noConfusion hpi

end OMA.P_oeis_a397456_R1_H1

open OMA.P_oeis_a397456_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a397456_R1.H1 := by
  intro n hn k hk hk6
  rw [Finset.mem_Icc] at hn
  rw [Finset.mem_Ico] at hk
  have hn3 : n ≤ 3 := hn.2
  show gapCount n (2 * k) < gapCount n 6
  rw [gc_eq hn3, gc_eq hn3]
  rcases Nat.lt_or_ge k 11 with hk11 | hk11
  · rcases (show n = 2 ∨ n = 3 by omega) with rfl | rfl
    · rw [v2]
      exact small2 k hk11 hk.1 (by omega)
    · rw [v3]
      exact small3 k hk11 hk.1 (by omega)
  · rw [large hn3 (2 * k) (by omega)]
    rcases (show n = 2 ∨ n = 3 by omega) with rfl | rfl
    · rw [v2]
      norm_num
    · rw [v3]
      norm_num
