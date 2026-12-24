import OMAReductions.R_oeis_a084562_R2

-- Agent: codex
-- Model: gpt-6.2-astra

-- Step oeis-a084562.R2.H2 of A084562
-- Adapted from the merged oeis-a084562.R1.H2 (blob 89b0239839c13baa99d2cb4a0401933c64e24747).
-- Credit: @Zac0dev

namespace OMA.A084562Window

-- Bit j represents the odd number 2*j+1. Build one period of the sieve
-- for a divisor d, then double the number of periods at each step.
private def period (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => period d j ||| (if (2*j+1) % d = 0 then 0 else 2^j)

private theorem period_sound {d len j : ℕ} (h : (period d len).testBit j) :
    (2*j+1) % d ≠ 0 := by
  induction len with
  | zero => simp [period] at h
  | succ i ih =>
    simp only [period, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih h
    · split at h
      · simp at h
      · simp [Nat.testBit_two_pow] at h
        subst j
        assumption

private def tile (d : ℕ) : ℕ → ℕ
  | 0 => period d d
  | k+1 => let b := tile d k; b ||| (b <<< (d * 2^k))

private theorem tile_sound {d k j : ℕ} (h : (tile d k).testBit j) :
    (2*j+1) % d ≠ 0 := by
  induction k generalizing j with
  | zero => exact period_sound h
  | succ k ih =>
    simp only [tile, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨hle, h⟩
    · exact ih h
    · have he : 2*j+1 = 2*(j-d*2^k)+1 + (2*2^k)*d := by
        rw [show (2*2^k)*d = 2*(d*2^k) by ring]
        omega
      simpa [he, Nat.add_mul_mod_self_left] using ih h

-- Intersect the sieve periods for all possible small divisors.
private def sieve (ds : List ℕ) : ℕ :=
  ds.foldr (fun d b => tile d ((10000 / d).log2 + 1) &&& b) (2^10000-1)

private theorem sieve_sound {ds : List ℕ} {j d : ℕ} (hd : d ∈ ds)
    (h : (sieve ds).testBit j) : (2*j+1) % d ≠ 0 := by
  induction ds with
  | nil => simp at hd
  | cons a ds ih =>
    change ((_ &&& sieve ds).testBit j) = true at h
    rw [Nat.testBit_and, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hd with rfl | hd
    · exact tile_sound h.1
    · exact ih hd h.2

private def primeBits := sieve (List.range' 2 140)

private theorem prime_of_bit {j : ℕ} (h : primeBits.testBit j)
    (lo : 2 ≤ 2*j+1) (hi : 2*j+1 ≤ 20000) : (2*j+1).Prime := by
  by_contra hn
  let d := (2*j+1).minFac
  have htwo : 2 ≤ d := Nat.minFac_prime (by omega : 2*j+1 ≠ 1) |>.two_le
  have hsq : d^2 ≤ 2*j+1 := Nat.minFac_sq_le_self (by omega) hn
  have hlt : d < 142 := by nlinarith
  have hmem : d ∈ List.range' 2 140 := List.mem_range'_1.mpr ⟨htwo, hlt⟩
  exact sieve_sound hmem h (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd _))

-- Shifting by i turns a prime at j into a representation at i+j.
private def shifts : List ℕ → ℕ
  | [] => 0
  | i :: is => (primeBits <<< i) ||| shifts is

private theorem shifts_sound {is : List ℕ} {k : ℕ} (h : (shifts is).testBit k) :
    ∃ i ∈ is, i ≤ k ∧ primeBits.testBit (k-i) := by
  induction is with
  | nil => simp [shifts] at h
  | cons a is ih =>
    simp only [shifts, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hle, hb⟩ | h
    · exact ⟨a, List.mem_cons_self, hle, hb⟩
    · obtain ⟨i, hi, hle, hb⟩ := ih h
      exact ⟨i, List.mem_cons_of_mem _ hi, hle, hb⟩

private def band (a len : ℕ) : List ℕ :=
  (List.range' a len).filter fun i => (2*i+1).minFac == 2*i+1

private def covered (a len : ℕ) : ℕ :=
  ((shifts (band a len)) >>> 1000) % 2^9000

-- Each band covers every one of the 9000 consecutive half-sum indices.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem coverage :
    covered 1 86 = 2^9000-1 ∧ covered 89 110 = 2^9000-1 ∧
    covered 200 116 = 2^9000-1 := by decide +kernel

private theorem witness {k a len : ℕ} (hk : k < 9000) (ha : 0 < a)
    (hupp : a+len ≤ 316)
    (hc : covered a len = 2^9000-1) :
    ∃ p, 2*a+1 ≤ p ∧ p ≤ 2*(a+len)-1 ∧ p.Prime ∧
      (2002+2*k-p).Prime := by
  have hb : (covered a len).testBit k := by
    rw [hc, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hk
  simp only [covered, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    Bool.and_eq_true] at hb
  obtain ⟨i, hi, hle, hp⟩ := shifts_sound hb.2
  obtain ⟨hr, hm⟩ := List.mem_filter.mp hi
  obtain ⟨hl, hu⟩ := List.mem_range'_1.mp hr
  have hpp : (2*i+1).Prime := Nat.prime_def_minFac.mpr ⟨by omega, by simpa using hm⟩
  have he : 2002+2*k-(2*i+1) = 2*(1000+k-i)+1 := by omega
  refine ⟨2*i+1, by omega, by omega, hpp, ?_⟩
  rw [he]
  exact prime_of_bit hp (by omega) (by omega)

end OMA.A084562Window

open OMA.A084562Window in
theorem OMA.solution : OMA.R_oeis_a084562_R2.H2 := by
  intro n he hlo hhi hcount
  obtain ⟨m, hm⟩ := he
  let k := m-1001
  have hk : k < 9000 := by dsimp [k]; omega
  have hn : n = 2002+2*k := by dsimp [k]; omega
  obtain ⟨a, ha, ha', ap, aq⟩ := witness hk (by decide) (by decide) coverage.1
  obtain ⟨b, hb, hb', bp, bq⟩ := witness hk (by decide) (by decide) coverage.2.1
  obtain ⟨c, hc, hc', cp, cq⟩ := witness hk (by decide) (by decide) coverage.2.2
  rw [← hn] at aq bq cq
  let s := (Finset.range (n+1)).filter
    (fun p => p.Prime ∧ Odd p ∧ (n-p).Prime ∧ Odd (n-p) ∧ p ≤ n-p)
  have mem (p : ℕ) (hlo' : 3 ≤ p) (hhi' : p ≤ 631) (h : p.Prime) (h' : (n-p).Prime) :
      p ∈ s := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h,
      h.odd_iff.mpr hlo', h', h'.odd_iff.mpr (by omega), by omega⟩
  have hsub : ({a,b,c} : Finset ℕ) ⊆ s := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact mem _ (by omega) (by omega) ap aq
    · exact mem _ (by omega) (by omega) bp bq
    · exact mem _ (by omega) (by omega) cp cq
  have hcard := Finset.card_le_card hsub
  have hab : a ≠ b := by omega
  have hac : a ≠ c := by omega
  have hbc : b ≠ c := by omega
  simp [hab, hac, hbc] at hcard
  change s.card ≤ 2 at hcount
  omega
