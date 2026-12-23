import OMAReductions.R_oeis_a154752_R1_H2_R1
import Mathlib

-- Step oeis-a154752.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a154752.R1.H2.R1
-- 5 π(m) ≤ 2m for m ≥ 20. For m ≥ 45 use Mathlib's bound π'(k + n) ≤ π'(k) + φ(a)(n / a + 1) with
-- a = 6, k = 7 (φ 6 = 2, π' 7 = 3); for 20 ≤ m < 45 count the primes directly (trial division, kernel).

namespace A154752Aux

/-- Trial division by `2 ≤ d ≤ 46`, exact for `n < 2209`. -/
def isPrimeS (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range 47).all (fun d => decide (d < 2) || decide (d = n) || decide (n % d ≠ 0))

lemma isPrimeS_iff (n : ℕ) (hn : n < 2209) : isPrimeS n = true ↔ n.Prime := by
  unfold isPrimeS
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true]
  constructor
  · rintro ⟨h2, h⟩
    by_contra hnp
    have hn0 : 0 < n := by omega
    have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self hn0 hnp
    have hmin2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
    have hlt : n.minFac < 47 := by
      by_contra hge
      push_neg at hge
      have h47 : 47 ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left hge 2
      have h47' : (2209 : ℕ) = 47 ^ 2 := by norm_num
      linarith
    have hne : n.minFac ≠ n := by
      intro he
      exact hnp (he ▸ Nat.minFac_prime (by omega))
    rcases h n.minFac hlt with (h1 | h1) | h1
    · omega
    · exact hne h1
    · exact h1 (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · intro hp
    refine ⟨hp.two_le, fun d hd => ?_⟩
    by_cases hd2 : d < 2
    · exact Or.inl (Or.inl hd2)
    by_cases hdn : d = n
    · exact Or.inl (Or.inr hdn)
    refine Or.inr (fun hmod => ?_)
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with h1 | h1
    · omega
    · exact hdn h1

lemma count_eq (n : ℕ) (hn : n ≤ 2209) :
    Nat.count Nat.Prime n = Nat.count (fun k => isPrimeS k = true) n := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  refine Finset.filter_congr (fun x hx => ?_)
  rw [Finset.mem_range] at hx
  exact (isPrimeS_iff x (by omega)).symm

lemma hrel (m : ℕ) : ((Finset.Icc 1 m).filter Nat.Prime).card = Nat.primeCounting' (m + 1) := by
  show _ = Nat.count Nat.Prime (m + 1)
  rw [Nat.count_eq_card_filter_range]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, h⟩, hp⟩
    exact ⟨by omega, hp⟩
  · rintro ⟨h, hp⟩
    exact ⟨⟨hp.one_lt.le, by omega⟩, hp⟩

lemma small : ∀ m, m < 45 → 20 ≤ m → 5 * Nat.count (fun k => isPrimeS k = true) (m + 1) ≤ 2 * m := by
  decide +kernel

lemma pc7 : Nat.primeCounting' 7 = 3 := by
  show Nat.count Nat.Prime 7 = 3
  rw [count_eq 7 (by norm_num)]
  decide +kernel

lemma tot6 : Nat.totient 6 = 2 := by
  have h := Nat.totient_mul (show Nat.Coprime 2 3 by norm_num)
  rw [Nat.totient_prime Nat.prime_two, Nat.totient_prime Nat.prime_three] at h
  simpa using h

end A154752Aux

theorem OMA.solution : OMA.R_oeis_a154752_R1_H2_R1.H2 := by
  intro m hm
  rw [A154752Aux.hrel m]
  by_cases hsmall : m < 45
  · have hc := A154752Aux.small m hsmall hm
    rw [show Nat.primeCounting' (m + 1) = Nat.count Nat.Prime (m + 1) from rfl,
      A154752Aux.count_eq (m + 1) (by omega)]
    exact hc
  · have hb := Nat.primeCounting'_add_le (a := 6) (k := 7) (by norm_num) (by norm_num) (m - 6)
    rw [show 7 + (m - 6) = m + 1 by omega, A154752Aux.pc7, A154752Aux.tot6] at hb
    omega
