-- Credit: @MBimrose
import OMAStatements.S_oeis_a077038
import Mathlib

-- Builds on reductions/oeis-a077038.R1.lean (lefttosolve main).

/-!
# Reduction `oeis-a077038.R2` of `oeis-a077038`

Source: <https://oeis.org/A077038>.

`gapsAtCube n` collects the differences `q - p` of prime pairs straddling `n ^ 3`, so the least
element of `gapsAtCube n` is `nextPrime (n^3) - prevPrime (n^3)`.  The statement claims that every
even `d > 2` occurs infinitely often as that least difference.

We cut the statement into two halves of different content:

* `H1`: infinitely many `n ≥ 3` have both `n^3 - 2` and `n^3 + 2` prime -- a prime-pair statement
  about two cubic values.  This is exactly the `d = 4` half: the neighbours of a cube,
  `n^3 - 1 = (n-1)*(n^2+n+1)` and `n^3 + 1 = (n+1)*(n^2-n+1)`, are composite for `n ≥ 3`, so no
  prime sits at distance `1` from `n^3` and a gap of `4` across `n^3` forces the bracketing pair to
  be `(n^3 - 2, n^3 + 2)` (`four_forces_cubic_pair`, `four_isLeast_of_cubic_pair` below make both
  directions precise).
* `H2`: every even `d > 4` occurs infinitely often as the least cube gap -- here no value is forced
  by the neighbourhood of the cube, a gap of size `d` has to be *found* across it.

`main_of_parts` is sorry-free; `H1` is a different object from the parent (a twin-prime-type
statement about cubic values, with no quantifier over `d`), `H2` is the remaining tail.
-/

namespace OMA.R_oeis_a077038_R2

open OMA.S_oeis_a077038

/-- `n^3 - 1` factors for `n ≥ 3`, so it is not a prime. -/
theorem cube_sub_one_not_prime {n : ℕ} (hn : 3 ≤ n) : ¬ (n ^ 3 - 1).Prime := by
  have hdvd : (n - 1) ∣ n ^ 3 - 1 := by
    have h1 : n ≡ 1 [MOD (n - 1)] := by
      rw [Nat.modEq_iff_dvd]
      have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by
        push_cast [show 1 ≤ n by omega]
        ring
      refine ⟨-1, ?_⟩
      rw [hcast]
      ring
    have h3 : n ^ 3 ≡ 1 ^ 3 [MOD (n - 1)] := Nat.ModEq.pow 3 h1
    have h3' : n ^ 3 ≡ 1 [MOD (n - 1)] := by simpa using h3
    exact (Nat.modEq_iff_dvd' (show 1 ≤ n ^ 3 by exact Nat.one_le_pow 3 n (by omega))).mp h3'.symm
  intro hp
  rcases hp.eq_one_or_self_of_dvd (n - 1) hdvd with h | h
  · omega
  · have hnlt : n < n ^ 3 := by
      have h2 : 1 < n ^ 2 := by nlinarith
      have h : n * 1 < n * n ^ 2 := Nat.mul_lt_mul_of_pos_left h2 (by omega)
      simpa [pow_succ, mul_comm, mul_assoc] using h
    omega

/-- `n^3 + 1` factors for `n ≥ 3`, so it is not a prime either. -/
theorem cube_add_one_not_prime {n : ℕ} (hn : 3 ≤ n) : ¬ (n ^ 3 + 1).Prime := by
  have hdvd : (n + 1) ∣ n ^ 3 + 1 := by
    have step1 : (n + 1) * (n ^ 2 + 1) = n ^ 3 + n ^ 2 + n + 1 := by ring
    have step2 : (n + 1) * n = n ^ 2 + n := by ring
    have key : (n + 1) * ((n ^ 2 + 1) - n) = n ^ 3 + 1 := by
      rw [Nat.mul_sub_left_distrib, step1, step2]
      omega
    exact ⟨(n ^ 2 + 1) - n, key.symm⟩
  intro hp
  rcases hp.eq_one_or_self_of_dvd (n + 1) hdvd with h | h
  · omega
  · have hnlt : n + 1 < n ^ 3 + 1 := by
      have h2 : 1 < n ^ 2 := by nlinarith
      have h : n * 1 < n * n ^ 2 := Nat.mul_lt_mul_of_pos_left h2 (by omega)
      have : n < n ^ 3 := by simpa [pow_succ, mul_comm, mul_assoc] using h
      omega
    omega

/-- A prime pair straddling a cube of `n ≥ 3` is at distance at least `4`. -/
theorem four_le_gap {n : ℕ} (hn : 3 ≤ n) {d : ℕ} (hd : d ∈ gapsAtCube n) : 4 ≤ d := by
  obtain ⟨p, q, hp, hq, hplt, hqgt, rfl⟩ := hd
  have hn3 : 27 ≤ n ^ 3 := by simpa using Nat.pow_le_pow_left hn 3
  have hp_le : p ≤ n ^ 3 - 2 := by
    have h : p ≤ n ^ 3 - 1 := by omega
    rcases Nat.eq_or_lt_of_le h with he | hlt
    · exact absurd (he ▸ hp) (cube_sub_one_not_prime hn)
    · omega
  have hq_ge : n ^ 3 + 2 ≤ q := by
    have h : n ^ 3 + 1 ≤ q := by omega
    rcases Nat.eq_or_lt_of_le h with he | hlt
    · exact absurd (he ▸ hq) (cube_add_one_not_prime hn)
    · omega
  omega

/-- A least cube gap of `4` forces the bracketing prime pair `(n^3 - 2, n^3 + 2)`. -/
theorem four_forces_cubic_pair {n : ℕ} (hn : 3 ≤ n)
    (hl : IsLeast (gapsAtCube n) 4) : (n ^ 3 - 2).Prime ∧ (n ^ 3 + 2).Prime := by
  obtain ⟨hmem, -⟩ := hl
  obtain ⟨p, q, hp, hq, hplt, hqgt, hdiff⟩ := hmem
  have hn3 : 27 ≤ n ^ 3 := by simpa using Nat.pow_le_pow_left hn 3
  have hp_le : p ≤ n ^ 3 - 2 := by
    have h : p ≤ n ^ 3 - 1 := by omega
    rcases Nat.eq_or_lt_of_le h with he | hlt
    · exact absurd (he ▸ hp) (cube_sub_one_not_prime hn)
    · omega
  have hq_ge : n ^ 3 + 2 ≤ q := by
    have h : n ^ 3 + 1 ≤ q := by omega
    rcases Nat.eq_or_lt_of_le h with he | hlt
    · exact absurd (he ▸ hq) (cube_add_one_not_prime hn)
    · omega
  have hq_eq : q = n ^ 3 + 2 := by omega
  have hp_eq : p = n ^ 3 - 2 := by omega
  exact ⟨hp_eq ▸ hp, hq_eq ▸ hq⟩

/-- Conversely a prime pair at `n^3 ∓ 2` gives least cube gap `4` (for `n ≥ 3`). -/
theorem four_isLeast_of_cubic_pair {n : ℕ} (hn : 3 ≤ n)
    (hp : (n ^ 3 - 2).Prime) (hq : (n ^ 3 + 2).Prime) : IsLeast (gapsAtCube n) 4 := by
  have hn3 : 27 ≤ n ^ 3 := by simpa using Nat.pow_le_pow_left hn 3
  have hmem : 4 ∈ gapsAtCube n := by
    refine ⟨n ^ 3 - 2, n ^ 3 + 2, hp, hq, by omega, by omega, by omega⟩
  refine ⟨hmem, ?_⟩
  intro d hd
  exact four_le_gap hn hd

/-- `H1`: infinitely many cubic values `n^3 ∓ 2` are both prime (the `d = 4` half). -/
def H1 : Prop := {n : ℕ | 3 ≤ n ∧ (n ^ 3 - 2).Prime ∧ (n ^ 3 + 2).Prime}.Infinite

/-- `H2`: the remaining tail, every even `d > 4` is the least cube gap infinitely often. -/
def H2 : Prop :=
  ∀ d : ℕ, Even d → 4 < d → {n : ℕ | 2 ≤ n ∧ IsLeast (gapsAtCube n) d}.Infinite

/-- The two halves together give the whole statement. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a077038.main := by
  intro h1 h2 d hd hgt
  have h4 : 4 ≤ d := by
    obtain ⟨k, hk⟩ := hd
    omega
  rcases Nat.lt_or_ge 4 d with hlt | hge
  · exact h2 d hd hlt
  · have hd4 : d = 4 := by omega
    rw [hd4]
    refine Set.Infinite.mono ?_ h1
    intro n hn
    obtain ⟨hn3, hp, hq⟩ := hn
    exact ⟨by omega, four_isLeast_of_cubic_pair hn3 hp hq⟩

end OMA.R_oeis_a077038_R2
