import OMAStatements.S_oeis_a090975

/-!
# Reduction oeis-a090975.R1: all that is needed is a bound on the size of `d(n)`

`a(n)` is the least `k` with `n! + 1 - k` prime, and the entry conjectures that `d(n) = |a(n) - 1|`
is `1` or a prime. Suppose `a(n) >= 2`, so that `d = d(n) = a(n) - 1`, `n! - d` is prime and
`n! - j` is composite for every `j < d`. If a prime `u <= n` divides `d`, then `u` divides `n! - d`,
so `n! - d = u` and `a(n) > n! / 2`; but Bertrand's postulate gives a prime `q` with
`n! / 2 < q <= n!`, for which `n! + 1 - q < a(n)` is admissible again, a contradiction. So every
prime factor of `d` exceeds `n`. If moreover `d <= n^2`, then `d` has a single prime factor counted
with multiplicity: `d = 1` or `d` is prime.

* `H1`: `d(n) <= n^2` on the finite range `1 <= n <= 4` (there `d(n) = 1`).
* `H2`: `d(n) <= n^2` for all `n > 4`, that is, a prime within `n^2` below `n! + 1`.

`main` proves the conjecture from these two hypotheses by the argument above; the index `0` is
settled directly because `0! + 1 = 2` is prime.
-/

namespace OMA.R_oeis_a090975_R1

open OMA.S_oeis_a090975

/-- The claim for one `n`, under the bound `d(n) ≤ n^2`. -/
private theorem core (n : ℕ) (hbound : Int.natAbs ((a n : ℤ) - 1) ≤ n ^ 2) :
    Int.natAbs ((a n : ℤ) - 1) = 1 ∨ Nat.Prime (Int.natAbs ((a n : ℤ) - 1)) := by
  have hNpos : 1 ≤ n.factorial := Nat.factorial_pos n
  have hmem0 : (0 : ℕ) ∈ {k : ℕ | Nat.Prime (n.factorial + 1 - k)} ↔ Nat.Prime (n.factorial + 1) := by
    simp
  have hmem1 : 2 ≤ n.factorial → (n.factorial - 1) ∈ {k : ℕ | Nat.Prime (n.factorial + 1 - k)} := by
    intro h
    show Nat.Prime (n.factorial + 1 - (n.factorial - 1))
    have h2 : n.factorial + 1 - (n.factorial - 1) = 2 := by omega
    rw [h2]
    exact Nat.prime_two
  by_cases hN : 2 ≤ n.factorial
  · -- the main case
    have haN : a n ≤ n.factorial - 1 := Nat.sInf_le (hmem1 hN)
    have hnonempty : {k : ℕ | Nat.Prime (n.factorial + 1 - k)}.Nonempty := ⟨_, hmem1 hN⟩
    have haK : Nat.Prime (n.factorial + 1 - a n) := Nat.sInf_mem hnonempty
    by_cases h0 : a n = 0
    · left
      simp [h0]
    have hS : a n = sInf {k : ℕ | Nat.Prime (n.factorial + 1 - k)} := rfl
    -- `n ≥ 3`: for `n ≤ 2` the value `0` is admissible
    have hn3 : 3 ≤ n := by
      by_contra hc
      have hN2 : n.factorial ≤ 2 := by
        have := Nat.factorial_le (show n ≤ 2 by omega)
        norm_num at this
        exact this
      have hNeq : n.factorial = 2 := by omega
      have h0mem : (0 : ℕ) ∈ {k : ℕ | Nat.Prime (n.factorial + 1 - k)} :=
        (hmem0).2 (by rw [hNeq]; exact (by decide : Nat.Prime 3))
      have := Nat.sInf_le h0mem
      omega
    -- `n!` is composite
    have hNcomp : ¬ Nat.Prime n.factorial := by
      intro hp
      have hdvd : 2 ∣ n.factorial := Nat.dvd_factorial (by omega) (by omega)
      have h6 : 6 ≤ n.factorial := by
        have := Nat.factorial_le (show 3 ≤ n by omega)
        have h3 : (3 : ℕ).factorial = 6 := by decide
        omega
      have := (Nat.prime_def_lt).1 hp
      have := this.2 2 (by omega) hdvd
      omega
    -- `a(n) ≠ 1`
    have ha1 : a n ≠ 1 := by
      intro h1
      rw [h1] at haK
      exact hNcomp (by simpa using haK)
    -- the number `d`
    obtain ⟨D, hD⟩ : ∃ D : ℕ, a n = D + 1 := ⟨a n - 1, by omega⟩
    have hdD : Int.natAbs ((a n : ℤ) - 1) = D := by
      rw [hD]
      simp
    rw [hdD] at hbound ⊢
    -- the prime value and the minimality
    have hval : n.factorial - D = n.factorial + 1 - a n := by omega
    have hprimeD : Nat.Prime (n.factorial - D) := by rw [hval]; exact haK
    have hmin : ∀ k < a n, ¬ Nat.Prime (n.factorial + 1 - k) := by
      intro k hk hp
      have := Nat.sInf_le (show k ∈ {k : ℕ | Nat.Prime (n.factorial + 1 - k)} from hp)
      rw [hS] at hk
      omega
    -- every prime divisor of `d` exceeds `n`
    have hkey : ∀ p, Nat.Prime p → p ∣ D → n < p := by
      intro p hp hpD
      by_contra hpn
      have hple : p ≤ n := by omega
      have hpdN : p ∣ n.factorial := Nat.dvd_factorial hp.pos hple
      obtain ⟨x, hx⟩ := hpdN
      obtain ⟨y, hy⟩ := hpD
      have hxy : y ≤ x := by
        refine Nat.le_of_mul_le_mul_left (c := p) ?_ hp.pos
        rw [← hy, ← hx]
        have := hprimeD.pos
        omega
      have hdiv : p ∣ n.factorial - D :=
        ⟨x - y, by rw [Nat.mul_sub, ← hx, ← hy]⟩
      have heq : n.factorial - D = p := ((Nat.prime_dvd_prime_iff_eq hp hprimeD).1 hdiv).symm
      have h2n : 2 * n ≤ n.factorial := by
        have h1 : 2 ≤ (n - 1).factorial := by
          have := Nat.factorial_le (show 2 ≤ n - 1 by omega)
          norm_num at this
          exact this
        have := Nat.mul_le_mul_left n h1
        rw [Nat.mul_factorial_pred (by omega)] at this
        omega
      have heven : 2 ∣ n.factorial := Nat.dvd_factorial (by omega) (by omega)
      obtain ⟨q, hq, hq1, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul (n.factorial / 2) (by omega)
      have hdiv2 : n.factorial / 2 * 2 = n.factorial := Nat.div_mul_cancel heven
      have hkmem : (n.factorial + 1 - q) ∈ {k : ℕ | Nat.Prime (n.factorial + 1 - k)} := by
        have hk : n.factorial + 1 - (n.factorial + 1 - q) = q := by omega
        show Nat.Prime (n.factorial + 1 - (n.factorial + 1 - q))
        rw [hk]
        exact hq
      have hklt : n.factorial + 1 - q < a n := by
        have hk' : n.factorial + 1 - q < sInf {k : ℕ | Nat.Prime (n.factorial + 1 - k)} := by omega
        rw [hS]
        omega
      exact hmin _ hklt hkmem
    -- conclusion
    by_cases hD1 : D = 1
    · left
      exact hD1
    right
    by_contra hDp
    have hD2 : 2 ≤ D := by omega
    have hu : Nat.Prime D.minFac := Nat.minFac_prime (by omega)
    have huD : D.minFac ∣ D := Nat.minFac_dvd D
    have hun : n < D.minFac := hkey _ hu huD
    obtain ⟨v, hvD⟩ : ∃ v, D = D.minFac * v :=
      ⟨D / D.minFac, (Nat.mul_div_cancel' huD).symm⟩
    have hv1 : v ≠ 1 := by
      intro hv
      rw [hv, mul_one] at hvD
      exact hDp (hvD ▸ hu)
    have hv2 : 2 ≤ v := by
      by_contra hv
      rcases (by omega : v = 0 ∨ v = 1) with hv0 | hv0
      · rw [hv0] at hvD
        simp at hvD
        omega
      · exact hv1 hv0
    obtain ⟨p, hp, hpv⟩ := Nat.exists_prime_and_dvd (show v ≠ 1 from hv1)
    have hpD : p ∣ D := by
      rw [hvD]
      exact dvd_mul_of_dvd_right hpv _
    have hpn : n < p := hkey _ hp hpD
    have hpvle : p ≤ v := Nat.le_of_dvd (by omega) hpv
    have hle : (n + 1) * (n + 1) ≤ D := by
      rw [hvD]
      exact Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  · -- `n! = 1`: the value `0` is admissible
    have hN1 : n.factorial = 1 := by omega
    left
    have h0mem : (0 : ℕ) ∈ {k : ℕ | Nat.Prime (n.factorial + 1 - k)} :=
      (hmem0).2 (by rw [hN1]; exact Nat.prime_two)
    have hle : a n ≤ 0 := Nat.sInf_le h0mem
    have h0 : a n = 0 := by omega
    simp [h0]

/-- The bound on a finite range of indices. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 4 → Int.natAbs ((a n : ℤ) - 1) ≤ n ^ 2

/-- The bound for all larger indices: a prime within `n^2` below `n! + 1`. -/
def H2 : Prop := ∀ n : ℕ, 4 < n → Int.natAbs ((a n : ℤ) - 1) ≤ n ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a090975.main := by
  intro h1 h2 n
  by_cases hn : 1 ≤ n
  · by_cases hn4 : n ≤ 4
    · exact core n (h1 n hn hn4)
    · exact core n (h2 n (by omega))
  · have hneq : n = 0 := by omega
    subst hneq
    show Int.natAbs ((a 0 : ℤ) - 1) = 1 ∨ Nat.Prime (Int.natAbs ((a 0 : ℤ) - 1))
    have h0mem : (0 : ℕ) ∈ {k : ℕ | Nat.Prime (Nat.factorial 0 + 1 - k)} := by
      show Nat.Prime (Nat.factorial 0 + 1 - 0)
      norm_num
    have h0 : a 0 = 0 := Nat.le_antisymm (Nat.sInf_le h0mem) (Nat.zero_le _)
    left
    simp [h0]

end OMA.R_oeis_a090975_R1
