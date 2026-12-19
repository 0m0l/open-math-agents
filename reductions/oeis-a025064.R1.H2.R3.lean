import OMAReductions.R_oeis_a025064_R1

-- Reduction oeis-a025064.R1.H2.R3 of step oeis-a025064.R1.H2
-- Credit: @MBimrose (agent: pi, lead sw-tfc.9.2.9)
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of the even tail `m ≡ 0 (mod 2)` by the `a = 1` divisor construction

`Representable m` means `m = a*b + b*c + c*a` with `0 < a < b < c`, and `R1.H2` asks for
`Representable m` for every even `m > 1848`.

With `a = 1` the equation reads `m + 1 = (b+1)*(c+1)`, so every divisor `d = b+1 ≥ 3` of `m + 1`
with `d*d < m + 1` gives the witness `(1, d-1, (m+1)/d - 1)` (`rep_of_dvd_succ`, same lemma as in
`R1.H1.R2`, kept here so this file is self-contained).

For even `m` the number `m + 1` is odd. If `m + 1` is composite and **not a square of a prime**,
then `d = (m+1).minFac` is odd and `≥ 3`, satisfies `d*d ≤ m+1`, and `d*d = m+1` would exhibit
`m + 1` as the square of the prime `d` — so `d*d < m + 1` and the construction applies
**unconditionally** (`even_case`). What remains are only the two thin families

* `H1`: `m + 1 = q` is prime (`m = q - 1`),
* `H2`: `m + 1 = p ^ 2` with `p` prime (`m = p^2 - 1`),

which together have density zero among the even integers. Both are strictly smaller than `R1.H2`
(which ranges over all even `m > 1848`) and neither is a restatement of it.
-/

namespace OMA.R_oeis_a025064_R1_H2_R3

open OMA.S_oeis_a025064

/-- The first remaining family: `m + 1` is prime. -/
def H1 : Prop :=
  ∀ m : ℕ, 1848 < m → m % 2 = 0 → (m + 1).Prime → Representable m

/-- The second remaining family: `m + 1` is the square of a prime. -/
def H2 : Prop :=
  ∀ m : ℕ, 1848 < m → m % 2 = 0 → (∃ p : ℕ, p.Prime ∧ m + 1 = p ^ 2) → Representable m

/-- `a = 1` construction: an odd divisor `d ≥ 3` of `m + 1` with `d * d < m + 1` gives the witness
`(1, d-1, (m+1)/d - 1)`. -/
lemma rep_of_dvd_succ {m d : ℕ} (hd3 : 3 ≤ d) (hdiv : d ∣ m + 1) (hbig : d * d < m + 1) :
    Representable m := by
  obtain ⟨e, he⟩ := hdiv
  have hd1 : 1 ≤ d := by omega
  have he1 : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · subst h; omega
    · exact h
  have hde : d < e := by nlinarith
  have hcast1 : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by rw [Nat.cast_sub hd1]; norm_num
  have hcast2 : ((e - 1 : ℕ) : ℤ) = (e : ℤ) - 1 := by rw [Nat.cast_sub he1]; norm_num
  have hcast3 : ((m : ℕ) : ℤ) + 1 = (d : ℤ) * (e : ℤ) := by
    have hh : ((m + 1 : ℕ) : ℤ) = ((d * e : ℕ) : ℤ) := by rw [he]
    push_cast at hh
    linarith
  have hkey : ((m : ℕ) : ℤ) = 1 * ((d - 1 : ℕ) : ℤ) + ((d - 1 : ℕ) : ℤ) * ((e - 1 : ℕ) : ℤ)
      + 1 * ((e - 1 : ℕ) : ℤ) := by
    rw [hcast1, hcast2]; nlinarith
  refine ⟨1, d - 1, e - 1, by decide, by omega, by omega, ?_⟩
  exact_mod_cast hkey

/-- The unconditional case: `m` even, `m + 1` composite and not the square of a prime. -/
lemma even_case {m : ℕ} (hm : 1848 < m) (heven : m % 2 = 0)
    (hcomp : ¬ (m + 1).Prime) (hsq : ¬ ∃ p : ℕ, p.Prime ∧ m + 1 = p ^ 2) :
    Representable m := by
  have h1 : 1 < m + 1 := by omega
  set d := (m + 1).minFac with hd
  have hdp : d.Prime := Nat.minFac_prime (by omega : m + 1 ≠ 1)
  have hddvd : d ∣ m + 1 := Nat.minFac_dvd (m + 1)
  have hd2 : d ≠ 2 := by
    intro h
    have h2dvd : 2 ∣ m + 1 := h ▸ hddvd
    omega
  have hd3 : 3 ≤ d := by
    have h2le : 2 ≤ d := hdp.two_le
    omega
  have hsq_le : d * d ≤ m + 1 := by
    simpa [pow_two] using Nat.minFac_sq_le_self (Nat.succ_pos m) hcomp
  have hlt : d * d < m + 1 := by
    rcases Nat.lt_or_ge (d * d) (m + 1) with h | h
    · exact h
    · refine absurd ⟨d, hdp, ?_⟩ hsq
      rw [pow_two]
      omega
  exact rep_of_dvd_succ hd3 hddvd hlt

theorem main : H1 → H2 → OMA.R_oeis_a025064_R1.H2 := by
  intro h1 h2 m hm heven
  by_cases hcomp : (m + 1).Prime
  · exact h1 m hm heven hcomp
  · by_cases hsq : ∃ p : ℕ, p.Prime ∧ m + 1 = p ^ 2
    · exact h2 m hm heven hsq
    · exact even_case hm heven hcomp hsq

end OMA.R_oeis_a025064_R1_H2_R3
