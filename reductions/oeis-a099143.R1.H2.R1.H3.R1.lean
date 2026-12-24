import OMAReductions.R_oeis_a099143_R1_H2_R1

-- Reduction oeis-a099143.R1.H2.R1.H3.R1 of step oeis-a099143.R1.H2.R1.H3
-- Credit: @tijs

/-!
# Reduction of the two-non-square-free odd case of A099143

Let `m = kempner k = kempner (k + 6)`.  For an odd composite `k` one has `m < k` and `m < k + 6`,
so `m > 1`, and both `k` and `k + 6` first divide `m!` at index `m`.

Two shapes of `m` are then impossible outright.

* `m` prime.  Since `k` (and `k + 6`) divides `m!` but not `(m - 1)!`, and
  `m! = m * (m - 1)!`, coprimality forces `m` to divide both `k` and `k + 6`, hence `m ∣ 6`.
  A prime divisor of `6` is `2` or `3`, but `k + 6 ≥ 7 > 6 ≥ m!`, contradicting `k + 6 ∣ m!`.

* `m = p ^ e` with `e ≥ 2`.  If a number first divides `m!` at the composite prime power
  `m = p ^ e`, then `p ^ 2` divides it (the `p`-part of `m!` is the `p`-part of `(m - 1)!` plus one
  copy of `p`).  Applied to both `k` and `k + 6` this gives `p ^ 2 ∣ 6`, impossible.

What remains is the mixed case: `m` has at least two distinct prime factors, is not prime and is
not a proper prime power.  The split `3 ∤ k` / `3 ∣ k` separates `gcd (k, k + 6) = 1` from
`gcd (k, k + 6) = 3`, the only two possibilities for odd `k`.  These are `H1` and `H2`.
-/

namespace OMA.R_oeis_a099143_R1_H2_R1_H3_R1

open OMA.S_oeis_a099143 (kempner)

/-- If `k` first divides `m!` at the composite prime power `m = p ^ e`, then `p ^ 2 ∣ k`. -/
theorem factorialJumpPrimeSquare {k m p e : ℕ} (hp : p.Prime)
    (hm : m = p ^ e) (hlt : p < m) (hd : k ∣ Nat.factorial m)
    (hn : ¬ k ∣ Nat.factorial (m - 1)) : p ^ 2 ∣ k := by
  have hpos : 0 < m := by omega
  have step : Nat.factorial m = m * Nat.factorial (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, Nat.factorial_succ]
    congr 1
    omega
  rw [step] at hd
  have pp : p ∣ k := by
    by_contra h
    have cp : k.Coprime m := by
      rw [hm]
      exact (hp.coprime_iff_not_dvd.mpr h).symm.pow_right e
    exact hn (cp.dvd_of_dvd_mul_left hd)
  obtain ⟨q, rfl⟩ := pp
  by_contra h
  have hq : ¬ p ∣ q := fun hq => h (by simpa [pow_two] using mul_dvd_mul_left p hq)
  have cq : q.Coprime m := by
    rw [hm]
    exact (hp.coprime_iff_not_dvd.mpr hq).symm.pow_right e
  have dq : q ∣ Nat.factorial (m - 1) :=
    cq.dvd_of_dvd_mul_left ((dvd_mul_left q p).trans hd)
  exact hn ((hp.coprime_iff_not_dvd.mpr hq).mul_dvd_of_dvd_of_dvd
    (Nat.dvd_factorial hp.pos (by omega)) dq)

/-- The first index at which `k` divides a factorial. -/
theorem firstIndex (k : ℕ) (hk : 1 ≤ k) :
    1 ≤ kempner k ∧ k ∣ Nat.factorial (kempner k) ∧
      (1 < kempner k → ¬ k ∣ Nat.factorial (kempner k - 1)) := by
  let S : Set ℕ := {m | 1 ≤ m ∧ k ∣ Nat.factorial m}
  have mem : sInf S ∈ S := csInf_mem ⟨k, hk, Nat.dvd_factorial (by omega) le_rfl⟩
  refine ⟨mem.1, mem.2, ?_⟩
  intro hm hd
  have b : kempner k ≤ kempner k - 1 :=
    csInf_le (OrderBot.bddBelow S) (show kempner k - 1 ∈ S from ⟨by omega, hd⟩)
  omega

/-- A prime `m` cannot be the common first index. -/
theorem primeCase {k m : ℕ} (hk : 1 ≤ k) (hm : m.Prime)
    (hd : k ∣ Nat.factorial m) (hl : ¬ k ∣ Nat.factorial (m - 1))
    (hd6 : k + 6 ∣ Nat.factorial m) (hl6 : ¬ k + 6 ∣ Nat.factorial (m - 1)) : False := by
  have m2 := hm.two_le
  have step : Nat.factorial m = m * Nat.factorial (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, Nat.factorial_succ]
    congr 1
    omega
  have key : ∀ j : ℕ, j ∣ Nat.factorial m → ¬ j ∣ Nat.factorial (m - 1) → m ∣ j := by
    intro j hj hn
    by_contra hmj
    have cp : j.Coprime m := (hm.coprime_iff_not_dvd.mpr hmj).symm
    rw [step] at hj
    exact hn (cp.dvd_of_dvd_mul_left hj)
  have a := key k hd hl
  have b := key (k + 6) hd6 hl6
  have d : m ∣ 6 := by simpa using Nat.dvd_sub b a
  have m6 : m ≤ 6 := Nat.le_of_dvd (by decide) d
  interval_cases m
  · have hle := Nat.le_of_dvd (Nat.factorial_pos 2) hd6
    norm_num [Nat.factorial] at hle
    omega
  · have hle := Nat.le_of_dvd (Nat.factorial_pos 3) hd6
    norm_num [Nat.factorial] at hle
    omega
  · exact absurd hm (by decide)
  · norm_num at d
  · exact absurd hm (by decide)

/-- A composite prime power `m = p ^ e` cannot be the common first index. -/
theorem primePowerCase {k m p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) (hm : m = p ^ e)
    (hd : k ∣ Nat.factorial m) (hl : ¬ k ∣ Nat.factorial (m - 1))
    (hd6 : k + 6 ∣ Nat.factorial m) (hl6 : ¬ k + 6 ∣ Nat.factorial (m - 1)) : False := by
  have hlt : p < m := by
    rw [hm]
    calc p = p ^ 1 := (pow_one p).symm
      _ < p ^ e := Nat.pow_lt_pow_right hp.one_lt he
  have a := factorialJumpPrimeSquare hp hm hlt hd hl
  have b := factorialJumpPrimeSquare hp hm hlt hd6 hl6
  have d : p ^ 2 ∣ 6 := by simpa using Nat.dvd_sub b a
  have hle : p ^ 2 ≤ 6 := Nat.le_of_dvd (by decide) d
  have hp2 : 2 ≤ p := hp.two_le
  have hp_eq : p = 2 := by
    by_contra h
    have h3 : 3 ≤ p := by omega
    have h9 : 9 ≤ p ^ 2 := by nlinarith
    omega
  subst hp_eq
  norm_num at d

/-- The remaining mixed case with `3 ∤ k` (so `gcd (k, k + 6) = 1`). -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → Odd k → ¬ k.Prime → ¬ (k + 6).Prime →
    ¬ Squarefree k → ¬ Squarefree (k + 6) → ¬ 3 ∣ k →
    kempner k = kempner (k + 6) →
    ¬ (kempner k).Prime →
    (∀ p e : ℕ, p.Prime → 2 ≤ e → kempner k ≠ p ^ e) →
    False

/-- The remaining mixed case with `3 ∣ k` (so `gcd (k, k + 6) = 3`). -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → Odd k → ¬ k.Prime → ¬ (k + 6).Prime →
    ¬ Squarefree k → ¬ Squarefree (k + 6) → 3 ∣ k →
    kempner k = kempner (k + 6) →
    ¬ (kempner k).Prime →
    (∀ p e : ℕ, p.Prime → 2 ≤ e → kempner k ≠ p ^ e) →
    False

theorem main : H1 → H2 → OMA.R_oeis_a099143_R1_H2_R1.H3 := by
  intro h1 h2 k hk ho hkp hk6 hsk hsk6 heq
  let m := kempner k
  have hk6' : 1 ≤ k + 6 := by omega
  have hfirst := firstIndex k hk
  have hfirst6 := firstIndex (k + 6) hk6'
  rw [← heq] at hfirst6
  have hm1 : 1 < m := by
    by_contra h
    have hmle : m ≤ 1 := by omega
    have hm1' : m = 1 := by omega
    have hd : k + 6 ∣ Nat.factorial 1 := by simpa [m, hm1'] using hfirst6.2.1
    have hle : k + 6 ≤ 1 := Nat.le_of_dvd (by decide : 0 < 1) hd
    omega
  have hlow : ¬ k ∣ Nat.factorial (m - 1) := hfirst.2.2 hm1
  have hlow6 : ¬ k + 6 ∣ Nat.factorial (m - 1) := hfirst6.2.2 hm1
  by_cases hp : m.Prime
  · exact primeCase hk hp hfirst.2.1 hlow hfirst6.2.1 hlow6
  · by_cases hpp : ∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧ m = p ^ e
    · obtain ⟨p, e, hp', he', hme⟩ := hpp
      exact primePowerCase hp' he' hme hfirst.2.1 hlow hfirst6.2.1 hlow6
    · by_cases h3 : 3 ∣ k
      · exact h2 k hk ho hkp hk6 hsk hsk6 h3 heq hp
          (fun p e hp' he' hme => hpp ⟨p, e, hp', he', hme⟩)
      · exact h1 k hk ho hkp hk6 hsk hsk6 h3 heq hp
          (fun p e hp' he' hme => hpp ⟨p, e, hp', he', hme⟩)

end OMA.R_oeis_a099143_R1_H2_R1_H3_R1
