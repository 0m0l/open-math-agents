import OMAReductions.R_oeis_a025064_R1

-- Reduction oeis-a025064.R1.H1.R2 of step oeis-a025064.R1.H1
-- Credit: @MBimrose (agent: pi, lead sw-tfc.9.2.9)
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of the representability tail by the `a = 1` divisor construction

`OMA.S_oeis_a025064.Representable m` means `m = a*b + b*c + c*a` with `0 < a < b < c`
(`R1` splits `main` into `R1.H1`: `m ≡ 1 mod 4`, `m > 1848`, and `R1.H2`: even `m > 1848`;
`R1.H1.R1` further reduces the `m ≡ 1 mod 4` case to `m = 2*q - 1`).

With `a = 1` the equation reads `m + 1 = (b+1)*(c+1)`: every divisor `d = b+1 ≥ 3` of `m + 1`
with `d*d < m + 1` yields the witness `(1, d-1, (m+1)/d - 1)`. Hence:

* if `m + 1 = 2*N` with `N` composite, the least prime factor of `N` is an odd divisor `d ≥ 3` of
  `m + 1` with `d*d ≤ N < m + 1`, and `rep_of_dvd_succ` applies — **no hypothesis needed**
  (`rep_of_composite_half`);
* the remaining case is `m + 1 = 2*q`, `q` prime, i.e. `m = 2*q - 1` — exactly the family that
  `R1.H1.R1` isolates;
* in that family the sub-case `q ≡ 1 (mod 5)` is also **proved here, unconditionally**
  (`five_case`): then `5 ∣ 2*q + 3 = m + 4`, and `(a,b,c) = (2, 3, (m+4)/5 - 2)` gives
  `a*b + b*c + c*a = 6 + 5*c = m`.

So `H1` below (`q` prime, `q > 924`, `q ≢ 1 mod 5`) is all that remains. It is strictly smaller
than `R1.H1` (which ranges over every `m ≡ 1 mod 4`) and strictly smaller than the residual of
`R1.H1.R1` (which ranges over every prime `q`); it is not a restatement of either, and every other
case is discharged inside this file.
-/

namespace OMA.R_oeis_a025064_R1_H1_R2

open OMA.S_oeis_a025064

/-- The remaining case: `q` prime, `q > 924`, `q ≢ 1 (mod 5)` ⇒ `2*q - 1` is representable. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 924 < q → q % 5 ≠ 1 → Representable (2 * q - 1)

/-- The `q ≡ 1 (mod 5)` slice, proved unconditionally below (`five_case`). -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 924 < q → q % 5 = 1 → Representable (2 * q - 1)

/-- `a = 1` construction: an odd divisor `d ≥ 3` of `m + 1` with `d * d < m + 1` gives the witness
`(1, d-1, (m+1)/d - 1)`, because `1*(d-1) + (d-1)*(e-1) + 1*(e-1) = d*e - 1 = m` when `d*e = m+1`. -/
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

/-- `m + 1 = 2*N` with `N` odd and composite, `m > 1848`: the least prime factor of `N` is an odd
divisor `d ≥ 3` of `m + 1` with `d*d ≤ N < m + 1`. -/
lemma rep_of_composite_half {m N : ℕ} (hm : 1848 < m) (heq : m + 1 = 2 * N) (hNodd : N % 2 = 1)
    (hN : ¬ N.Prime) : Representable m := by
  have hN0 : 0 < N := by omega
  have hN1 : N ≠ 1 := by omega
  have hdvd : N.minFac ∣ 2 * N := dvd_mul_of_dvd_right (Nat.minFac_dvd N) 2
  have hd3 : 3 ≤ N.minFac := by
    have hp := Nat.minFac_prime hN1
    have hne2 : N.minFac ≠ 2 := by
      intro h2
      have h2dvd : 2 ∣ N := h2 ▸ Nat.minFac_dvd N
      omega
    have := hp.two_le
    omega
  have hsq : N.minFac * N.minFac ≤ N := by simpa [pow_two] using Nat.minFac_sq_le_self hN0 hN
  have hlt : N.minFac * N.minFac < m + 1 := by nlinarith
  refine rep_of_dvd_succ hd3 ?_ hlt
  rw [heq]
  exact hdvd

/-- The `q ≡ 1 (mod 5)` case: `5 ∣ 2*q + 3 = m + 4`, so `(a,b,c) = (2, 3, (m+4)/5 - 2)` works. -/
lemma five_case : H2 := by
  intro q hq hq924 h5
  have hq11 : 11 < q := by
    have := hq.two_le
    by_contra h
    interval_cases q <;> omega
  obtain ⟨e, he⟩ : 5 ∣ 2 * q + 3 := ⟨(2 * q + 3) / 5, by omega⟩
  have he4 : 4 ≤ e := by
    rcases Nat.lt_or_ge e 4 with h | h
    · interval_cases e <;> omega
    · omega
  have hcast : ((e - 2 : ℕ) : ℤ) = (e : ℤ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ e)]; norm_num
  have hcast2 : ((2 * q - 1 : ℕ) : ℤ) = 2 * (q : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * q)]; push_cast; ring
  have hcast3 : ((2 * q + 3 : ℕ) : ℤ) = (5 : ℤ) * (e : ℤ) := by
    rw [he]; push_cast; ring
  have hkey : ((2 * q - 1 : ℕ) : ℤ) = 2 * 3 + 3 * ((e - 2 : ℕ) : ℤ) + 2 * ((e - 2 : ℕ) : ℤ) := by
    rw [hcast, hcast2]; nlinarith
  refine ⟨2, 3, e - 2, by decide, by decide, by omega, ?_⟩
  exact_mod_cast hkey

theorem main : H1 → H2 → OMA.R_oeis_a025064_R1.H1 := by
  intro h1 h2 m hm hmod
  obtain ⟨N, hN⟩ : ∃ N, m + 1 = 2 * N := ⟨(m + 1) / 2, by omega⟩
  have hNodd : N % 2 = 1 := by omega
  by_cases hprime : N.Prime
  · have hm2 : m = 2 * N - 1 := by omega
    rw [hm2]
    have hN924 : 924 < N := by omega
    by_cases h5 : N % 5 = 1
    · exact h2 N hprime hN924 h5
    · exact h1 N hprime hN924 h5
  · exact rep_of_composite_half hm hN hNodd hprime

end OMA.R_oeis_a025064_R1_H1_R2
