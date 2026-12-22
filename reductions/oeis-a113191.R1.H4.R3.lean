import OMAReductions.R_oeis_a113191_R1
import Mathlib

/-!
# Refinement of `oeis-a113191.R1.H4`: mod-8 family, bounded range AND the gap-3 family are proved

`H4` states: for `n k a p : ℕ`, `p` prime, `2 < p`, `a` not a square, `27 < a ^ p`,
`lucas (n + (2*k+3)) ≠ lucas n + a ^ p`.

This file proves two infinite/finite families outright and reduces the rest to two residual
statements:

* **mod-8 family (proved here, `mod_eight_family`).** If `D = lucas (n+(2k+3)) - lucas n` is
  `2`, `4` or `6` mod `8`, then `D ≠ a^p`: for `p` an odd prime, `a` even gives `8 | a^p` and
  `a` odd gives `a^p ≡ a (mod 8)`, so `a^p mod 8 ∈ {0,1,3,5,7}`.  This removes 32 of the 72
  classes `(n mod 12, gap mod 12)`, an infinite family of `H4` instances.
* **bounded range (proved here, `bounded`).** For upper index `n + (2*k+3) ≤ 23` there is no
  solution at all: the finite table below checks every pair `(n,k)`; each difference `D` is either
  not a perfect power (certified by a prime `q` with `q | D`, `q^2 ∤ D`, or by a kernel `decide`
  over the finite `Fin 42 × Fin 16` search) or is `8 = 2^3` / `27 = 3^3`, both excluded by
  `27 < a^p`.

The two residuals `H1` (exponent `3`) and `H2` (exponent `> 3`) keep the complement: upper index
`> 23` **and** `D` in `{0,1,3,5,7} (mod 8)`.  Both are strict weakenings of `H4` (they drop the
proved infinite mod-8 family and the proved finite range), so this is a reduction, not a
restatement.  `theorem main` derives `H4` from the two residuals plus the proved families.

Credit: @MBimrose.  The mod-8 period/power-residue idea follows
`reductions/oeis-a113191.R1.H1.R1.lean` (earlier team, credited there).

-- Builds on reductions/oeis-a113191.R1.H4.R2.lean (lefttosolve main): same mod-8 family and
-- bounded range, plus the gap-3 family proved outright (Lucas tripling + FLT3) so the residuals
-- additionally require gap >= 5 (0 < k).
-/

namespace OMA.R_oeis_a113191_R1_H4_R3

open OMA.S_oeis_a113191 (lucas IsPerfectPower)

/-! ## The gap-3 family (k = 0), proved by a teammate; integrated with credit. -/

namespace Gap3

open OMA.S_oeis_a113191 (lucas)

/-- `L (n+3) = L n + 2 * L (n+1)`: the gap-3 identity. -/
theorem lucas_gap3 (n : ℕ) : lucas (n + 3) = lucas n + 2 * lucas (n + 1) := by
  have h1 : lucas (n + 3) = lucas (n + 1) + lucas (n + 2) := rfl
  have h2 : lucas (n + 2) = lucas n + lucas (n + 1) := rfl
  rw [h1, h2]; ring

/-- The Lucas sequence is periodic with period 6 modulo 4 (`L 0 = 2, L 1 = 1`). -/
theorem period6_mod4 (N : ℕ) : lucas (N + 6) % 4 = lucas N % 4 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    match N with
    | 0 => decide
    | 1 => decide
    | (n + 2) =>
      have e : lucas (n + 2 + 6) = lucas (n + 2 + 4) + lucas (n + 2 + 5) := by
        rw [show n + 2 + 6 = (n + 2 + 4) + 2 by omega]; rfl
      have h4 : lucas (n + 2 + 4) % 4 = lucas (n + 2 - 2) % 4 := by
        have := ih (n + 2 - 2) (by omega)
        rwa [show n + 2 - 2 + 6 = n + 2 + 4 by omega] at this
      have h5 : lucas (n + 2 + 5) % 4 = lucas (n + 2 - 1) % 4 := by
        have := ih (n + 2 - 1) (by omega)
        rwa [show n + 2 - 1 + 6 = n + 2 + 5 by omega] at this
      have eN : lucas (n + 2) = lucas (n + 2 - 2) + lucas (n + 2 - 1) := by
        rw [show n + 2 - 2 = n by omega, show n + 2 - 1 = n + 1 by omega]; rfl
      rw [e, Nat.add_mod, h4, h5, eN, Nat.add_mod]
      simp

/-- `L m` modulo 4 is `L (m % 6)` modulo 4. -/
theorem mod4_reduce (m : ℕ) : lucas m % 4 = lucas (m % 6) % 4 := by
  have key : ∀ q r : ℕ, lucas (6 * q + r) % 4 = lucas r % 4 := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      have hidx : 6 * (q + 1) + r = (6 * q + r) + 6 := by ring
      rw [hidx, period6_mod4]
      exact ih r
  have hm : m = 6 * (m / 6) + m % 6 := (Nat.div_add_mod m 6).symm
  conv => lhs; rw [hm]
  exact key (m / 6) (m % 6)

/-- `4 ∣ L m` exactly when `m ≡ 3 (mod 6)`. -/
theorem four_dvd_iff (m : ℕ) : 4 ∣ lucas m ↔ m % 6 = 3 := by
  have hred := mod4_reduce m
  have hlt : m % 6 < 6 := Nat.mod_lt _ (by norm_num)
  rw [Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro h
    rw [h] at hred
    have hz : lucas (m % 6) % 4 = 0 := hred.symm
    interval_cases m % 6 <;> (first | rfl | (norm_num [lucas] at hz))
  · intro h
    rw [h] at hred
    rw [hred]
    simp [lucas]

/-- The Lucas sequence is periodic with period 12 modulo 8. -/
theorem period12_mod8 (N : ℕ) : lucas (N + 12) % 8 = lucas N % 8 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    match N with
    | 0 => decide
    | 1 => decide
    | (n + 2) =>
      have e : lucas (n + 2 + 12) = lucas (n + 2 + 10) + lucas (n + 2 + 11) := by
        rw [show n + 2 + 12 = (n + 2 + 10) + 2 by omega]; rfl
      have h10 : lucas (n + 2 + 10) % 8 = lucas (n + 2 - 2) % 8 := by
        have := ih (n + 2 - 2) (by omega)
        rwa [show n + 2 - 2 + 12 = n + 2 + 10 by omega] at this
      have h11 : lucas (n + 2 + 11) % 8 = lucas (n + 2 - 1) % 8 := by
        have := ih (n + 2 - 1) (by omega)
        rwa [show n + 2 - 1 + 12 = n + 2 + 11 by omega] at this
      have eN : lucas (n + 2) = lucas (n + 2 - 2) + lucas (n + 2 - 1) := by
        rw [show n + 2 - 2 = n by omega, show n + 2 - 1 = n + 1 by omega]; rfl
      rw [e, Nat.add_mod, h10, h11, eN, Nat.add_mod]
      simp

/-- `L m` modulo 8 is `L (m % 12)` modulo 8. -/
theorem mod8_reduce (m : ℕ) : lucas m % 8 = lucas (m % 12) % 8 := by
  have key : ∀ q r : ℕ, lucas (12 * q + r) % 8 = lucas r % 8 := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      have hidx : 12 * (q + 1) + r = (12 * q + r) + 12 := by ring
      rw [hidx, period12_mod8]
      exact ih r
  have hm : m = 12 * (m / 12) + m % 12 := (Nat.div_add_mod m 12).symm
  conv => lhs; rw [hm]
  exact key (m / 12) (m % 12)

/-- `8` never divides a Lucas number. -/
theorem not_eight_dvd (m : ℕ) : ¬ 8 ∣ lucas m := by
  have hred := mod8_reduce m
  have hlt : m % 12 < 12 := Nat.mod_lt _ (by norm_num)
  intro h
  rw [Nat.dvd_iff_mod_eq_zero] at h
  rw [h] at hred
  have hz : lucas (m % 12) % 8 = 0 := hred.symm
  interval_cases m % 12 <;> (norm_num [lucas] at hz)

/-- **Main lemma.** If `L (n+3) = L n + a^p` with `p` an odd prime and `27 < a^p`, then `p = 3`,
`a = 2b`, `n+1 ≡ 3 (mod 6)` and `L (n+1) = 4 b^3`. -/
theorem reduction_to_p3 (n a p : ℕ) (hp : p.Prime) (hp2 : 2 < p) (ha : 27 < a ^ p)
    (h : lucas (n + 3) = lucas n + a ^ p) :
    ∃ b : ℕ, a = 2 * b ∧ p = 3 ∧ (n + 1) % 6 = 3 ∧ lucas (n + 1) = 4 * b ^ 3 := by
  -- the gap-3 identity turns the equation into `a^p = 2 * L (n+1)`
  have hgap := lucas_gap3 n
  have h2 : a ^ p = 2 * lucas (n + 1) := by omega
  -- hence `a` is even
  have hdvd : 2 ∣ a := by
    have h_even : 2 ∣ a ^ p := ⟨lucas (n + 1), by rw [h2]⟩
    have hmod : a ^ p % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h_even
    have h1 : (a % 2) ^ p % 2 = 0 := by rw [← Nat.pow_mod]; exact hmod
    have hlt : a % 2 < 2 := Nat.mod_lt _ (by norm_num)
    interval_cases h0 : a % 2
    · exact Nat.dvd_iff_mod_eq_zero.mpr h0
    · simp at h1
  obtain ⟨b, rfl⟩ := hdvd
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  -- `2^(p-1) * b^p = L (n+1)`
  have hb : 2 ^ (p - 1) * b ^ p = lucas (n + 1) := by
    have key : 2 * (2 ^ (p - 1) * b ^ p) = 2 * lucas (n + 1) := by
      rw [← h2, mul_pow]
      have hpow : 2 * 2 ^ (p - 1) = 2 ^ p := by
        conv_rhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
        ring
      calc 2 * (2 ^ (p - 1) * b ^ p) = (2 * 2 ^ (p - 1)) * b ^ p := by ring
        _ = 2 ^ p * b ^ p := by rw [hpow]
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) key
  -- `p = 3`, otherwise `8 ∣ L (n+1)`
  have hp_eq : p = 3 := by
    rcases lt_or_ge p 4 with h4 | h4
    · have := hp.two_le; omega
    · exfalso
      have h8d : 8 ∣ 2 ^ (p - 1) := by
        have h3 : 3 ≤ p - 1 := by omega
        simpa using Nat.pow_dvd_pow 2 h3
      have h8 : 8 ∣ 2 ^ (p - 1) * b ^ p := dvd_mul_of_dvd_left h8d _
      rw [hb] at h8
      exact not_eight_dvd (n + 1) h8
  subst hp_eq
  have hL : lucas (n + 1) = 4 * b ^ 3 := by
    have hb3 : 2 ^ (3 - 1) * b ^ 3 = lucas (n + 1) := hb
    norm_num at hb3
    exact hb3.symm
  have hmod : (n + 1) % 6 = 3 := by
    refine (four_dvd_iff (n + 1)).mp ?_
    exact ⟨b ^ 3, by rw [hL]⟩
  exact ⟨b, rfl, rfl, hmod, hL⟩

/-- `L (m+6) = 4 * L (m+3) + L m` (three-step recurrence). -/
theorem lucas_six (m : ℕ) : lucas (m + 6) = 4 * lucas (m + 3) + lucas m := by
  have h1 : lucas (m + 6) = lucas (m + 4) + lucas (m + 5) := rfl
  have h2 : lucas (m + 5) = lucas (m + 3) + lucas (m + 4) := rfl
  have h3 : lucas (m + 4) = lucas (m + 2) + lucas (m + 3) := rfl
  have h4 : lucas (m + 3) = lucas (m + 1) + lucas (m + 2) := rfl
  have h5 : lucas (m + 2) = lucas m + lucas (m + 1) := rfl
  linarith only [h1, h2, h3, h4, h5]

/-- Cassini-type invariant: `L t ^ 2 + L t * L (t+1) - L (t+1)^2 = 5 * (-1)^t`. -/
theorem cassini (t : ℕ) :
    (lucas t : ℤ) ^ 2 + (lucas t : ℤ) * (lucas (t + 1) : ℤ) - (lucas (t + 1) : ℤ) ^ 2
      = 5 * (-1) ^ t := by
  have hstep : ∀ s : ℕ,
      (lucas (s + 1) : ℤ) ^ 2 + (lucas (s + 1) : ℤ) * (lucas (s + 2) : ℤ)
        - (lucas (s + 2) : ℤ) ^ 2
      = -((lucas s : ℤ) ^ 2 + (lucas s : ℤ) * (lucas (s + 1) : ℤ)
        - (lucas (s + 1) : ℤ) ^ 2) := by
    intro s
    have h : (lucas (s + 2) : ℤ) = (lucas s : ℤ) + (lucas (s + 1) : ℤ) := by
      exact_mod_cast (show lucas (s + 2) = lucas s + lucas (s + 1) from rfl)
    rw [h]; ring
  induction t with
  | zero => decide
  | succ t ih =>
    rw [hstep t, ih]
    have hs : (-1 : ℤ) ^ (t + 1) = -((-1) ^ t) := by rw [pow_succ]; ring
    rw [hs]; ring

/-- Tripling: `L (3t) = L t ^ 3 - 3 * (-1)^t * L t`. -/
theorem lucas_tripling (t : ℕ) :
    (lucas (3 * t) : ℤ) = (lucas t : ℤ) ^ 3 - 3 * (-1) ^ t * (lucas t : ℤ) := by
  induction t using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more t h0 h1 =>
    -- both sides satisfy `X (t+2) = 4 X (t+1) + X t`
    have hA : (lucas (3 * (t + 2)) : ℤ) = 4 * (lucas (3 * (t + 1)) : ℤ) + (lucas (3 * t) : ℤ) := by
      have h := lucas_six (3 * t)
      have e1 : 3 * t + 6 = 3 * (t + 2) := by ring
      have e2 : 3 * t + 3 = 3 * (t + 1) := by ring
      rw [e1, e2] at h
      have h' : (lucas (3 * (t + 2)) : ℤ) = (4 * lucas (3 * (t + 1)) + lucas (3 * t) : ℕ) := by
        exact_mod_cast h
      push_cast at h' ⊢
      linarith only [h']
    have hB : (lucas (t + 2) : ℤ) ^ 3 - 3 * (-1) ^ (t + 2) * (lucas (t + 2) : ℤ)
        = 4 * ((lucas (t + 1) : ℤ) ^ 3 - 3 * (-1) ^ (t + 1) * (lucas (t + 1) : ℤ))
          + ((lucas t : ℤ) ^ 3 - 3 * (-1) ^ t * (lucas t : ℤ)) := by
      have hL : (lucas (t + 2) : ℤ) = (lucas t : ℤ) + (lucas (t + 1) : ℤ) := by
        exact_mod_cast (show lucas (t + 2) = lucas t + lucas (t + 1) from rfl)
      have hs2 : (-1 : ℤ) ^ (t + 2) = (-1) ^ t := by
        rw [show t + 2 = t + 1 + 1 by ring, pow_succ, pow_succ]; ring
      have hs1 : (-1 : ℤ) ^ (t + 1) = -((-1) ^ t) := by rw [pow_succ]; ring
      rw [hL, hs2, hs1]
      nlinarith only [cassini t]
    calc (lucas (3 * (t + 2)) : ℤ)
        = 4 * (lucas (3 * (t + 1)) : ℤ) + (lucas (3 * t) : ℤ) := hA
      _ = 4 * ((lucas (t + 1) : ℤ) ^ 3 - 3 * (-1) ^ (t + 1) * (lucas (t + 1) : ℤ))
            + ((lucas t : ℤ) ^ 3 - 3 * (-1) ^ t * (lucas t : ℤ)) := by rw [h1, h0]
      _ = (lucas (t + 2) : ℤ) ^ 3 - 3 * (-1) ^ (t + 2) * (lucas (t + 2) : ℤ) := hB.symm

/-- `L (t+3) ≥ 4`. -/
theorem lucas_ge_four_shift : ∀ t : ℕ, 4 ≤ lucas (t + 3) := by
  intro t
  induction t with
  | zero => decide
  | succ t ih =>
    have hrec : lucas (t + 1 + 3) = lucas (t + 2) + lucas (t + 3) := rfl
    omega

/-- `L t ≥ 4` for `t ≥ 3`. -/
theorem lucas_ge_four {t : ℕ} (ht : 3 ≤ t) : 4 ≤ lucas t := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 3 := ⟨t - 3, by omega⟩
  exact lucas_ge_four_shift s

/-- **Gap-3 family (`k = 0`) of `oeis-a113191.R1.H4`.** -/
theorem gap3_H4 : ∀ n a p : ℕ, p.Prime → 2 < p → 27 < a ^ p →
    lucas (n + 3) ≠ lucas n + a ^ p := by
  intro n a p hp hp2 ha h
  obtain ⟨b, hba, hp3, hmod, hL⟩ := reduction_to_p3 n a p hp hp2 ha h
  obtain ⟨q, hq⟩ : ∃ q, n + 1 = 6 * q + 3 := by
    refine ⟨(n + 1) / 6, ?_⟩
    have := Nat.div_add_mod (n + 1) 6
    omega
  set t : ℕ := 2 * q + 1 with ht
  have hnt : n + 1 = 3 * t := by omega
  have hodd : (-1 : ℤ) ^ t = -1 := by
    have he : t = 2 * q + 1 := ht
    rw [he, pow_succ, pow_mul]
    norm_num
  have htri := lucas_tripling t
  rw [hodd] at htri
  have hLt : (lucas (n + 1) : ℤ) = (lucas t : ℤ) ^ 3 + 3 * (lucas t : ℤ) := by
    rw [hnt, htri]; ring
  have h4 : (lucas (n + 1) : ℤ) = 4 * (b : ℤ) ^ 3 := by
    rw [hL]; push_cast; ring
  rcases Nat.eq_zero_or_pos q with hq0 | hqpos
  · subst hq0
    have h3 : n + 1 = 3 := by omega
    rw [h3] at hL
    have h43 : lucas 3 = 4 := by decide
    rw [h43] at hL
    have hb3 : b ^ 3 = 1 := by nlinarith
    have hb1 : b = 1 := Nat.dvd_one.mp (hb3 ▸ dvd_pow_self b (by norm_num))
    rw [hba, hp3, hb1] at ha
    norm_num at ha
  · have ht3 : 3 ≤ t := by omega
    have hLt4 : 4 ≤ lucas t := lucas_ge_four ht3
    have hcube : ((lucas t : ℤ) + 1) ^ 3 + ((lucas t : ℤ) - 1) ^ 3 = (2 * (b : ℤ)) ^ 3 := by
      have key : (lucas t : ℤ) ^ 3 + 3 * (lucas t : ℤ) = 4 * (b : ℤ) ^ 3 := by rw [← hLt, h4]
      nlinarith only [key]
    have hx : lucas t + 1 ≠ 0 := by omega
    have hy : lucas t - 1 ≠ 0 := by omega
    have hbpos : b ≠ 0 := by
      rintro rfl
      have h0 : (0 : ℕ) ^ p = 0 := Nat.zero_pow (by omega)
      rw [hba, mul_zero, h0] at ha
      omega
    have hz : 2 * b ≠ 0 := by omega
    have hcubeNat : ((lucas t + 1 : ℕ) : ℤ) ^ 3 + ((lucas t - 1 : ℕ) : ℤ) ^ 3
        = ((2 * b : ℕ) : ℤ) ^ 3 := by
      have h1 : ((lucas t + 1 : ℕ) : ℤ) = (lucas t : ℤ) + 1 := by push_cast; ring
      have h1le : 1 ≤ lucas t := by omega
      have h2 : ((lucas t - 1 : ℕ) : ℤ) = (lucas t : ℤ) - 1 := by
        rw [Nat.cast_sub h1le]; norm_num
      have h3 : ((2 * b : ℕ) : ℤ) = 2 * (b : ℤ) := by push_cast; ring
      rw [h1, h2, h3]
      exact hcube
    exact fermatLastTheoremThree (lucas t + 1) (lucas t - 1) (2 * b) hx hy hz
      (by exact_mod_cast hcubeNat)

end Gap3


/-! ## The two residual statements (strict weakenings of H4) -/

/-- `H4` on the complement of the two proved families, in the exponent-`3` case. -/
def H1 : Prop :=
  ∀ n k a p : ℕ, p.Prime → p = 3 → ¬ IsSquare a → 27 < a ^ p → 0 < k →
    23 < n + (2 * k + 3) →
    (lucas (n + (2 * k + 3)) - lucas n) % 8 ≠ 2 →
    (lucas (n + (2 * k + 3)) - lucas n) % 8 ≠ 4 →
    (lucas (n + (2 * k + 3)) - lucas n) % 8 ≠ 6 →
      lucas (n + (2 * k + 3)) ≠ lucas n + a ^ p

/-- `H4` on the complement of the two proved families, in the exponent-`> 3` case. -/
def H2 : Prop :=
  ∀ n k a p : ℕ, p.Prime → 3 < p → ¬ IsSquare a → 27 < a ^ p → 0 < k →
    23 < n + (2 * k + 3) →
    (lucas (n + (2 * k + 3)) - lucas n) % 8 ≠ 2 →
    (lucas (n + (2 * k + 3)) - lucas n) % 8 ≠ 4 →
    (lucas (n + (2 * k + 3)) - lucas n) % 8 ≠ 6 →
      lucas (n + (2 * k + 3)) ≠ lucas n + a ^ p

/-! ## The mod-8 obstruction -/

theorem odd_sq_mod8 (k : ℕ) : (2 * k + 1) ^ 2 % 8 = 1 := by
  have h1 : 2 ∣ k * (k + 1) := Nat.dvd_of_mod_eq_zero (Nat.even_iff.mp (Nat.even_mul_succ_self k))
  obtain ⟨m, hm⟩ := h1
  have h : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
  rw [h, hm]
  omega

theorem odd_pow_mod8 (a p : ℕ) (ha : a % 2 = 1) (hp : p % 2 = 1) : a ^ p % 8 = a % 8 := by
  obtain ⟨k, hk⟩ : ∃ k, a = 2 * k + 1 := ⟨a / 2, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t, p = 2 * t + 1 := ⟨p / 2, by omega⟩
  subst hk; subst ht
  have hpow : ((2 * k + 1) ^ 2) ^ t % 8 = 1 := by
    have hsq : (2 * k + 1) ^ 2 % 8 = 1 := odd_sq_mod8 k
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ, Nat.mul_mod, ih, hsq]; norm_num
  have hmul : (2 * k + 1) ^ (2 * t + 1) = (2 * k + 1) * (((2 * k + 1) ^ 2) ^ t) := by
    rw [pow_succ, pow_mul, mul_comm]
  rw [hmul, Nat.mul_mod, hpow]
  have hlt : (2 * k + 1) % 8 < 8 := Nat.mod_lt _ (by norm_num)
  omega

/-- For an odd prime `p`, `a^p mod 8` is never `2`, `4` or `6`. -/
theorem pow_mod8_ne {a p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    a ^ p % 8 ≠ 2 ∧ a ^ p % 8 ≠ 4 ∧ a ^ p % 8 ≠ 6 := by
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  by_cases ha : a % 2 = 0
  · have hae : 2 ∣ a := Nat.dvd_of_mod_eq_zero ha
    obtain ⟨b, hb⟩ := hae
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have h8 : (2 * b) ^ p % 8 = 0 := by
      apply Nat.mod_eq_zero_of_dvd
      have h : 2 ^ 3 ∣ (2 * b) ^ p := by
        rw [mul_pow]
        exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hp3) _
      norm_num at h ⊢
      exact h
    rw [hb, h8]
    omega
  · have ha1 : a % 2 = 1 := by have := Nat.mod_lt a (by norm_num : 0 < 2); omega
    rw [odd_pow_mod8 a p ha1 hpodd]
    have hlt : a % 8 < 8 := Nat.mod_lt _ (by norm_num)
    have hpar : (a % 8) % 2 = 1 := by
      rw [Nat.mod_mod_of_dvd a (by norm_num : 2 ∣ 8), ha1]
    omega

/-- The mod-8 infinite family: `D ≡ 2, 4, 6 (mod 8)` is impossible for `D = a^p`. -/
theorem mod_eight_family {n k a p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (h2 : (lucas (n + (2 * k + 3)) - lucas n) % 8 = 2 ∨
          (lucas (n + (2 * k + 3)) - lucas n) % 8 = 4 ∨
          (lucas (n + (2 * k + 3)) - lucas n) % 8 = 6) :
    lucas (n + (2 * k + 3)) ≠ lucas n + a ^ p := by
  intro he
  have hD : lucas (n + (2 * k + 3)) - lucas n = a ^ p := by omega
  obtain ⟨h2', h4', h6'⟩ := pow_mod8_ne hp hp2
  rcases h2 with h | h | h
  · rw [hD] at h; exact h2' h
  · rw [hD] at h; exact h4' h
  · rw [hD] at h; exact h6' h



/-- No `a^p` with `p` an odd prime and `a` not a square equals `36` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `36 < 42^3`). -/
theorem notpp_36 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 36 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 36))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `43` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `43 < 42^3`). -/
theorem notpp_43 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 43 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 43))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `46` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `46 < 42^3`). -/
theorem notpp_46 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 46 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 46))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `58` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `58 < 42^3`). -/
theorem notpp_58 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 58 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 58))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `69` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `69 < 42^3`). -/
theorem notpp_69 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 69 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 69))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `73` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `73 < 42^3`). -/
theorem notpp_73 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 73 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 73))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `74` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `74 < 42^3`). -/
theorem notpp_74 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 74 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 74))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `94` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `94 < 42^3`). -/
theorem notpp_94 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 94 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 94))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `112` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `112 < 42^3`). -/
theorem notpp_112 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 112 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 112))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `119` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `119 < 42^3`). -/
theorem notpp_119 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 119 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 119))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `122` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `122 < 42^3`). -/
theorem notpp_122 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 122 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 122))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `152` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `152 < 42^3`). -/
theorem notpp_152 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 152 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 152))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `181` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `181 < 42^3`). -/
theorem notpp_181 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 181 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 181))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `192` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `192 < 42^3`). -/
theorem notpp_192 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 192 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 192))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `196` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `196 < 42^3`). -/
theorem notpp_196 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 196 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 196))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `197` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `197 < 42^3`). -/
theorem notpp_197 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 197 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 197))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `246` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `246 < 42^3`). -/
theorem notpp_246 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 246 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 246))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `293` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `293 < 42^3`). -/
theorem notpp_293 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 293 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 293))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `311` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `311 < 42^3`). -/
theorem notpp_311 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 311 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 311))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `318` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `318 < 42^3`). -/
theorem notpp_318 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 318 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 318))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `321` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `321 < 42^3`). -/
theorem notpp_321 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 321 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 321))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `398` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `398 < 42^3`). -/
theorem notpp_398 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 398 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 398))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `474` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `474 < 42^3`). -/
theorem notpp_474 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 474 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 474))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `503` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `503 < 42^3`). -/
theorem notpp_503 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 503 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 503))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `514` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `514 < 42^3`). -/
theorem notpp_514 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 514 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 514))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `518` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `518 < 42^3`). -/
theorem notpp_518 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 518 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 518))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `519` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `519 < 42^3`). -/
theorem notpp_519 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 519 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 519))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `644` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `644 < 42^3`). -/
theorem notpp_644 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 644 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 644))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `767` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `767 < 42^3`). -/
theorem notpp_767 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 767 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 767))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `814` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `814 < 42^3`). -/
theorem notpp_814 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 814 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 814))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `832` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `832 < 42^3`). -/
theorem notpp_832 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 832 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 832))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `839` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `839 < 42^3`). -/
theorem notpp_839 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 839 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 839))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `842` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `842 < 42^3`). -/
theorem notpp_842 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 842 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 842))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `1042` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `1042 < 42^3`). -/
theorem notpp_1042 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 1042 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 1042))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `1241` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `1241 < 42^3`). -/
theorem notpp_1241 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 1241 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 1241))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `1317` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `1317 < 42^3`). -/
theorem notpp_1317 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 1317 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 1317))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `1346` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `1346 < 42^3`). -/
theorem notpp_1346 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 1346 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 1346))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `1357` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `1357 < 42^3`). -/
theorem notpp_1357 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 1357 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 1357))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `1361` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `1361 < 42^3`). -/
theorem notpp_1361 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 1361 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 1361))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `1362` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `1362 < 42^3`). -/
theorem notpp_1362 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 1362 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 1362))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `1686` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `1686 < 42^3`). -/
theorem notpp_1686 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 1686 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 1686))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `2008` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `2008 < 42^3`). -/
theorem notpp_2008 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 2008 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 2008))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `2131` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `2131 < 42^3`). -/
theorem notpp_2131 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 2131 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 2131))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `2178` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `2178 < 42^3`). -/
theorem notpp_2178 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 2178 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 2178))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `2196` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `2196 < 42^3`). -/
theorem notpp_2196 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 2196 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 2196))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `2203` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `2203 < 42^3`). -/
theorem notpp_2203 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 2203 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 2203))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `2206` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `2206 < 42^3`). -/
theorem notpp_2206 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 2206 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 2206))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `2728` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `2728 < 42^3`). -/
theorem notpp_2728 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 2728 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 2728))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `3249` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `3249 < 42^3`). -/
theorem notpp_3249 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 3249 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 3249))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `3448` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `3448 < 42^3`). -/
theorem notpp_3448 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 3448 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 3448))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `3524` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `3524 < 42^3`). -/
theorem notpp_3524 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 3524 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 3524))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `3553` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `3553 < 42^3`). -/
theorem notpp_3553 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 3553 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 3553))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `3564` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `3564 < 42^3`). -/
theorem notpp_3564 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 3564 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 3564))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `3568` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `3568 < 42^3`). -/
theorem notpp_3568 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 3568 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 3568))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `3569` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `3569 < 42^3`). -/
theorem notpp_3569 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 3569 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 3569))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `4414` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `4414 < 42^3`). -/
theorem notpp_4414 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 4414 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 4414))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `5257` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `5257 < 42^3`). -/
theorem notpp_5257 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 5257 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 5257))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `5579` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `5579 < 42^3`). -/
theorem notpp_5579 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 5579 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 5579))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `5702` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `5702 < 42^3`). -/
theorem notpp_5702 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 5702 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 5702))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `5749` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `5749 < 42^3`). -/
theorem notpp_5749 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 5749 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 5749))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `5767` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `5767 < 42^3`). -/
theorem notpp_5767 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 5767 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 5767))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `5774` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `5774 < 42^3`). -/
theorem notpp_5774 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 5774 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 5774))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `5777` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `5777 < 42^3`). -/
theorem notpp_5777 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 5777 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 5777))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `7142` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `7142 < 42^3`). -/
theorem notpp_7142 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 7142 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 7142))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `8506` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `8506 < 42^3`). -/
theorem notpp_8506 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 8506 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 8506))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `9027` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `9027 < 42^3`). -/
theorem notpp_9027 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 9027 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 9027))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `9226` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `9226 < 42^3`). -/
theorem notpp_9226 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 9226 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 9226))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `9302` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `9302 < 42^3`). -/
theorem notpp_9302 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 9302 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 9302))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `9331` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `9331 < 42^3`). -/
theorem notpp_9331 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 9331 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 9331))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `9342` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `9342 < 42^3`). -/
theorem notpp_9342 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 9342 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 9342))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `9346` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `9346 < 42^3`). -/
theorem notpp_9346 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 9346 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 9346))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `9347` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `9347 < 42^3`). -/
theorem notpp_9347 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 9347 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 9347))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `11556` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `11556 < 42^3`). -/
theorem notpp_11556 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 11556 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 11556))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `13763` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `13763 < 42^3`). -/
theorem notpp_13763 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 13763 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 13763))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `14606` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `14606 < 42^3`). -/
theorem notpp_14606 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 14606 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 14606))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `14928` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `14928 < 42^3`). -/
theorem notpp_14928 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 14928 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 14928))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `15051` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `15051 < 42^3`). -/
theorem notpp_15051 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 15051 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 15051))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `15098` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `15098 < 42^3`). -/
theorem notpp_15098 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 15098 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 15098))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `15116` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `15116 < 42^3`). -/
theorem notpp_15116 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 15116 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 15116))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `15123` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `15123 < 42^3`). -/
theorem notpp_15123 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 15123 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 15123))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `15126` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `15126 < 42^3`). -/
theorem notpp_15126 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 15126 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 15126))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `18698` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `18698 < 42^3`). -/
theorem notpp_18698 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 18698 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 18698))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `22269` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `22269 < 42^3`). -/
theorem notpp_22269 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 22269 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 22269))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `23633` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `23633 < 42^3`). -/
theorem notpp_23633 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 23633 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 23633))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `24154` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `24154 < 42^3`). -/
theorem notpp_24154 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 24154 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 24154))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `24353` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `24353 < 42^3`). -/
theorem notpp_24353 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 24353 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 24353))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `24429` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `24429 < 42^3`). -/
theorem notpp_24429 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 24429 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 24429))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `24458` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `24458 < 42^3`). -/
theorem notpp_24458 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 24458 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 24458))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `24469` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `24469 < 42^3`). -/
theorem notpp_24469 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 24469 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 24469))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `24473` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `24473 < 42^3`). -/
theorem notpp_24473 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 24473 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 24473))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `24474` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `24474 < 42^3`). -/
theorem notpp_24474 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 24474 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 24474))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `30254` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `30254 < 42^3`). -/
theorem notpp_30254 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 30254 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 30254))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `36032` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `36032 < 42^3`). -/
theorem notpp_36032 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 36032 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 36032))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `38239` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `38239 < 42^3`). -/
theorem notpp_38239 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 38239 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 38239))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `39082` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `39082 < 42^3`). -/
theorem notpp_39082 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 39082 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 39082))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `39404` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `39404 < 42^3`). -/
theorem notpp_39404 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 39404 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 39404))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `39527` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `39527 < 42^3`). -/
theorem notpp_39527 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 39527 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 39527))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `39574` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `39574 < 42^3`). -/
theorem notpp_39574 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 39574 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 39574))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `39592` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `39592 < 42^3`). -/
theorem notpp_39592 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 39592 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 39592))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `39599` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `39599 < 42^3`). -/
theorem notpp_39599 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 39599 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 39599))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `39602` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `39602 < 42^3`). -/
theorem notpp_39602 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 39602 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 39602))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `48952` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `48952 < 42^3`). -/
theorem notpp_48952 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 48952 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 48952))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `58301` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `58301 < 42^3`). -/
theorem notpp_58301 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 58301 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 58301))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `61872` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `61872 < 42^3`). -/
theorem notpp_61872 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 61872 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 61872))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `63236` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `63236 < 42^3`). -/
theorem notpp_63236 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 63236 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 63236))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `63757` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `63757 < 42^3`). -/
theorem notpp_63757 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 63757 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 63757))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `63956` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `63956 < 42^3`). -/
theorem notpp_63956 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 63956 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 63956))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `64032` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `64032 < 42^3`). -/
theorem notpp_64032 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 64032 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 64032))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `64061` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `64061 < 42^3`). -/
theorem notpp_64061 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 64061 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 64061))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `64072` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `64072 < 42^3`). -/
theorem notpp_64072 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 64072 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 64072))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `64076` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `64076 < 42^3`). -/
theorem notpp_64076 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 64076 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 64076))


/-- No `a^p` with `p` an odd prime and `a` not a square equals `64077` (kernel `decide` over
`Fin 42 × Fin 16`; every solution has `a < 42` and `p < 16` for `64077 < 42^3`). -/
theorem notpp_64077 : ∀ a p : ℕ, 2 ≤ a → p.Prime → 2 < p → ¬ IsSquare a → a ^ p ≠ 64077 := by
  intro a p ha hp hp2 hns he
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ha42 : a < 42 := by
    have h3 : a ^ 3 ≤ a ^ p := Nat.pow_le_pow_right (by omega : 0 < a) hp3
    rw [he] at h3
    by_contra h42
    have hle : 42 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hle h3 ⊢
    omega
  have hp16 : p < 16 := by
    by_contra h16
    have h2 : 2 ^ 16 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ p ≤ a ^ p := Nat.pow_le_pow_left ha p
    rw [he] at h3
    norm_num at h2 h3 ⊢
    omega
  have hns' : ¬ (∃ r : Fin 7, a = r.val * r.val) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.val, hr⟩
  exact absurd ⟨⟨a, ha42⟩, ⟨p, hp16⟩, ha, hp, hp2, hns', he⟩
    (by decide : ¬ (∃ a : Fin 42, ∃ p : Fin 16,
      2 ≤ a.val ∧ p.val.Prime ∧ 2 < p.val ∧ ¬ (∃ r : Fin 7, a.val = r.val * r.val) ∧
        a.val ^ p.val = 64077))

/-- The bounded range: no solution with upper index at most 23. -/
theorem bounded : ∀ n k a p : ℕ, p.Prime → 2 < p → ¬ IsSquare a → 27 < a ^ p →
    n + (2 * k + 3) ≤ 23 → lucas (n + (2 * k + 3)) ≠ lucas n + a ^ p := by
  intro n k a p hp hp2 hns h27 hu heq
  have ha : 2 ≤ a := by
    by_contra h
    have h1 : a ≤ 1 := by omega
    have : a ^ p ≤ 1 := by
      calc a ^ p ≤ 1 ^ p := Nat.pow_le_pow_left h1 p
        _ = 1 := one_pow p
    omega
  have hk : k ≤ 10 := by omega
  have hn : n ≤ 20 := by omega
  interval_cases k <;> interval_cases n
  · have hL : lucas 3 = 4 := by decide
    have hN : lucas 0 = 2 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 2 := by omega
    omega
  · have hL : lucas 4 = 7 := by decide
    have hN : lucas 1 = 1 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 6 := by omega
    omega
  · have hL : lucas 5 = 11 := by decide
    have hN : lucas 2 = 3 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 8 := by omega
    omega
  · have hL : lucas 6 = 18 := by decide
    have hN : lucas 3 = 4 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 14 := by omega
    omega
  · have hL : lucas 7 = 29 := by decide
    have hN : lucas 4 = 7 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 22 := by omega
    omega
  · have hL : lucas 8 = 47 := by decide
    have hN : lucas 5 = 11 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 36 := by omega
    exact notpp_36 a p ha hp hp2 hns hD
  · have hL : lucas 9 = 76 := by decide
    have hN : lucas 6 = 18 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 58 := by omega
    exact notpp_58 a p ha hp hp2 hns hD
  · have hL : lucas 10 = 123 := by decide
    have hN : lucas 7 = 29 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 94 := by omega
    exact notpp_94 a p ha hp hp2 hns hD
  · have hL : lucas 11 = 199 := by decide
    have hN : lucas 8 = 47 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 152 := by omega
    exact notpp_152 a p ha hp hp2 hns hD
  · have hL : lucas 12 = 322 := by decide
    have hN : lucas 9 = 76 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 246 := by omega
    exact notpp_246 a p ha hp hp2 hns hD
  · have hL : lucas 13 = 521 := by decide
    have hN : lucas 10 = 123 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 398 := by omega
    exact notpp_398 a p ha hp hp2 hns hD
  · have hL : lucas 14 = 843 := by decide
    have hN : lucas 11 = 199 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 644 := by omega
    exact notpp_644 a p ha hp hp2 hns hD
  · have hL : lucas 15 = 1364 := by decide
    have hN : lucas 12 = 322 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 1042 := by omega
    exact notpp_1042 a p ha hp hp2 hns hD
  · have hL : lucas 16 = 2207 := by decide
    have hN : lucas 13 = 521 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 1686 := by omega
    exact notpp_1686 a p ha hp hp2 hns hD
  · have hL : lucas 17 = 3571 := by decide
    have hN : lucas 14 = 843 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 2728 := by omega
    exact notpp_2728 a p ha hp hp2 hns hD
  · have hL : lucas 18 = 5778 := by decide
    have hN : lucas 15 = 1364 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 4414 := by omega
    exact notpp_4414 a p ha hp hp2 hns hD
  · have hL : lucas 19 = 9349 := by decide
    have hN : lucas 16 = 2207 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 7142 := by omega
    exact notpp_7142 a p ha hp hp2 hns hD
  · have hL : lucas 20 = 15127 := by decide
    have hN : lucas 17 = 3571 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 11556 := by omega
    exact notpp_11556 a p ha hp hp2 hns hD
  · have hL : lucas 21 = 24476 := by decide
    have hN : lucas 18 = 5778 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 18698 := by omega
    exact notpp_18698 a p ha hp hp2 hns hD
  · have hL : lucas 22 = 39603 := by decide
    have hN : lucas 19 = 9349 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 30254 := by omega
    exact notpp_30254 a p ha hp hp2 hns hD
  · have hL : lucas 23 = 64079 := by decide
    have hN : lucas 20 = 15127 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 48952 := by omega
    exact notpp_48952 a p ha hp hp2 hns hD
  · have hL : lucas 5 = 11 := by decide
    have hN : lucas 0 = 2 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 9 := by omega
    omega
  · have hL : lucas 6 = 18 := by decide
    have hN : lucas 1 = 1 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 17 := by omega
    omega
  · have hL : lucas 7 = 29 := by decide
    have hN : lucas 2 = 3 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 26 := by omega
    omega
  · have hL : lucas 8 = 47 := by decide
    have hN : lucas 3 = 4 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 43 := by omega
    exact notpp_43 a p ha hp hp2 hns hD
  · have hL : lucas 9 = 76 := by decide
    have hN : lucas 4 = 7 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 69 := by omega
    exact notpp_69 a p ha hp hp2 hns hD
  · have hL : lucas 10 = 123 := by decide
    have hN : lucas 5 = 11 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 112 := by omega
    exact notpp_112 a p ha hp hp2 hns hD
  · have hL : lucas 11 = 199 := by decide
    have hN : lucas 6 = 18 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 181 := by omega
    exact notpp_181 a p ha hp hp2 hns hD
  · have hL : lucas 12 = 322 := by decide
    have hN : lucas 7 = 29 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 293 := by omega
    exact notpp_293 a p ha hp hp2 hns hD
  · have hL : lucas 13 = 521 := by decide
    have hN : lucas 8 = 47 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 474 := by omega
    exact notpp_474 a p ha hp hp2 hns hD
  · have hL : lucas 14 = 843 := by decide
    have hN : lucas 9 = 76 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 767 := by omega
    exact notpp_767 a p ha hp hp2 hns hD
  · have hL : lucas 15 = 1364 := by decide
    have hN : lucas 10 = 123 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 1241 := by omega
    exact notpp_1241 a p ha hp hp2 hns hD
  · have hL : lucas 16 = 2207 := by decide
    have hN : lucas 11 = 199 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 2008 := by omega
    exact notpp_2008 a p ha hp hp2 hns hD
  · have hL : lucas 17 = 3571 := by decide
    have hN : lucas 12 = 322 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 3249 := by omega
    exact notpp_3249 a p ha hp hp2 hns hD
  · have hL : lucas 18 = 5778 := by decide
    have hN : lucas 13 = 521 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 5257 := by omega
    exact notpp_5257 a p ha hp hp2 hns hD
  · have hL : lucas 19 = 9349 := by decide
    have hN : lucas 14 = 843 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 8506 := by omega
    exact notpp_8506 a p ha hp hp2 hns hD
  · have hL : lucas 20 = 15127 := by decide
    have hN : lucas 15 = 1364 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 13763 := by omega
    exact notpp_13763 a p ha hp hp2 hns hD
  · have hL : lucas 21 = 24476 := by decide
    have hN : lucas 16 = 2207 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 22269 := by omega
    exact notpp_22269 a p ha hp hp2 hns hD
  · have hL : lucas 22 = 39603 := by decide
    have hN : lucas 17 = 3571 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 36032 := by omega
    exact notpp_36032 a p ha hp hp2 hns hD
  · have hL : lucas 23 = 64079 := by decide
    have hN : lucas 18 = 5778 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 58301 := by omega
    exact notpp_58301 a p ha hp hp2 hns hD
  · omega
  · omega
  · have hL : lucas 7 = 29 := by decide
    have hN : lucas 0 = 2 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 27 := by omega
    omega
  · have hL : lucas 8 = 47 := by decide
    have hN : lucas 1 = 1 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 46 := by omega
    exact notpp_46 a p ha hp hp2 hns hD
  · have hL : lucas 9 = 76 := by decide
    have hN : lucas 2 = 3 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 73 := by omega
    exact notpp_73 a p ha hp hp2 hns hD
  · have hL : lucas 10 = 123 := by decide
    have hN : lucas 3 = 4 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 119 := by omega
    exact notpp_119 a p ha hp hp2 hns hD
  · have hL : lucas 11 = 199 := by decide
    have hN : lucas 4 = 7 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 192 := by omega
    exact notpp_192 a p ha hp hp2 hns hD
  · have hL : lucas 12 = 322 := by decide
    have hN : lucas 5 = 11 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 311 := by omega
    exact notpp_311 a p ha hp hp2 hns hD
  · have hL : lucas 13 = 521 := by decide
    have hN : lucas 6 = 18 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 503 := by omega
    exact notpp_503 a p ha hp hp2 hns hD
  · have hL : lucas 14 = 843 := by decide
    have hN : lucas 7 = 29 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 814 := by omega
    exact notpp_814 a p ha hp hp2 hns hD
  · have hL : lucas 15 = 1364 := by decide
    have hN : lucas 8 = 47 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 1317 := by omega
    exact notpp_1317 a p ha hp hp2 hns hD
  · have hL : lucas 16 = 2207 := by decide
    have hN : lucas 9 = 76 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 2131 := by omega
    exact notpp_2131 a p ha hp hp2 hns hD
  · have hL : lucas 17 = 3571 := by decide
    have hN : lucas 10 = 123 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 3448 := by omega
    exact notpp_3448 a p ha hp hp2 hns hD
  · have hL : lucas 18 = 5778 := by decide
    have hN : lucas 11 = 199 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 5579 := by omega
    exact notpp_5579 a p ha hp hp2 hns hD
  · have hL : lucas 19 = 9349 := by decide
    have hN : lucas 12 = 322 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 9027 := by omega
    exact notpp_9027 a p ha hp hp2 hns hD
  · have hL : lucas 20 = 15127 := by decide
    have hN : lucas 13 = 521 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 14606 := by omega
    exact notpp_14606 a p ha hp hp2 hns hD
  · have hL : lucas 21 = 24476 := by decide
    have hN : lucas 14 = 843 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 23633 := by omega
    exact notpp_23633 a p ha hp hp2 hns hD
  · have hL : lucas 22 = 39603 := by decide
    have hN : lucas 15 = 1364 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 38239 := by omega
    exact notpp_38239 a p ha hp hp2 hns hD
  · have hL : lucas 23 = 64079 := by decide
    have hN : lucas 16 = 2207 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 61872 := by omega
    exact notpp_61872 a p ha hp hp2 hns hD
  · omega
  · omega
  · omega
  · omega
  · have hL : lucas 9 = 76 := by decide
    have hN : lucas 0 = 2 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 74 := by omega
    exact notpp_74 a p ha hp hp2 hns hD
  · have hL : lucas 10 = 123 := by decide
    have hN : lucas 1 = 1 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 122 := by omega
    exact notpp_122 a p ha hp hp2 hns hD
  · have hL : lucas 11 = 199 := by decide
    have hN : lucas 2 = 3 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 196 := by omega
    exact notpp_196 a p ha hp hp2 hns hD
  · have hL : lucas 12 = 322 := by decide
    have hN : lucas 3 = 4 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 318 := by omega
    exact notpp_318 a p ha hp hp2 hns hD
  · have hL : lucas 13 = 521 := by decide
    have hN : lucas 4 = 7 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 514 := by omega
    exact notpp_514 a p ha hp hp2 hns hD
  · have hL : lucas 14 = 843 := by decide
    have hN : lucas 5 = 11 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 832 := by omega
    exact notpp_832 a p ha hp hp2 hns hD
  · have hL : lucas 15 = 1364 := by decide
    have hN : lucas 6 = 18 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 1346 := by omega
    exact notpp_1346 a p ha hp hp2 hns hD
  · have hL : lucas 16 = 2207 := by decide
    have hN : lucas 7 = 29 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 2178 := by omega
    exact notpp_2178 a p ha hp hp2 hns hD
  · have hL : lucas 17 = 3571 := by decide
    have hN : lucas 8 = 47 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 3524 := by omega
    exact notpp_3524 a p ha hp hp2 hns hD
  · have hL : lucas 18 = 5778 := by decide
    have hN : lucas 9 = 76 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 5702 := by omega
    exact notpp_5702 a p ha hp hp2 hns hD
  · have hL : lucas 19 = 9349 := by decide
    have hN : lucas 10 = 123 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 9226 := by omega
    exact notpp_9226 a p ha hp hp2 hns hD
  · have hL : lucas 20 = 15127 := by decide
    have hN : lucas 11 = 199 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 14928 := by omega
    exact notpp_14928 a p ha hp hp2 hns hD
  · have hL : lucas 21 = 24476 := by decide
    have hN : lucas 12 = 322 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 24154 := by omega
    exact notpp_24154 a p ha hp hp2 hns hD
  · have hL : lucas 22 = 39603 := by decide
    have hN : lucas 13 = 521 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 39082 := by omega
    exact notpp_39082 a p ha hp hp2 hns hD
  · have hL : lucas 23 = 64079 := by decide
    have hN : lucas 14 = 843 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 63236 := by omega
    exact notpp_63236 a p ha hp hp2 hns hD
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · have hL : lucas 11 = 199 := by decide
    have hN : lucas 0 = 2 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 197 := by omega
    exact notpp_197 a p ha hp hp2 hns hD
  · have hL : lucas 12 = 322 := by decide
    have hN : lucas 1 = 1 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 321 := by omega
    exact notpp_321 a p ha hp hp2 hns hD
  · have hL : lucas 13 = 521 := by decide
    have hN : lucas 2 = 3 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 518 := by omega
    exact notpp_518 a p ha hp hp2 hns hD
  · have hL : lucas 14 = 843 := by decide
    have hN : lucas 3 = 4 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 839 := by omega
    exact notpp_839 a p ha hp hp2 hns hD
  · have hL : lucas 15 = 1364 := by decide
    have hN : lucas 4 = 7 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 1357 := by omega
    exact notpp_1357 a p ha hp hp2 hns hD
  · have hL : lucas 16 = 2207 := by decide
    have hN : lucas 5 = 11 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 2196 := by omega
    exact notpp_2196 a p ha hp hp2 hns hD
  · have hL : lucas 17 = 3571 := by decide
    have hN : lucas 6 = 18 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 3553 := by omega
    exact notpp_3553 a p ha hp hp2 hns hD
  · have hL : lucas 18 = 5778 := by decide
    have hN : lucas 7 = 29 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 5749 := by omega
    exact notpp_5749 a p ha hp hp2 hns hD
  · have hL : lucas 19 = 9349 := by decide
    have hN : lucas 8 = 47 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 9302 := by omega
    exact notpp_9302 a p ha hp hp2 hns hD
  · have hL : lucas 20 = 15127 := by decide
    have hN : lucas 9 = 76 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 15051 := by omega
    exact notpp_15051 a p ha hp hp2 hns hD
  · have hL : lucas 21 = 24476 := by decide
    have hN : lucas 10 = 123 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 24353 := by omega
    exact notpp_24353 a p ha hp hp2 hns hD
  · have hL : lucas 22 = 39603 := by decide
    have hN : lucas 11 = 199 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 39404 := by omega
    exact notpp_39404 a p ha hp hp2 hns hD
  · have hL : lucas 23 = 64079 := by decide
    have hN : lucas 12 = 322 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 63757 := by omega
    exact notpp_63757 a p ha hp hp2 hns hD
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · have hL : lucas 13 = 521 := by decide
    have hN : lucas 0 = 2 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 519 := by omega
    exact notpp_519 a p ha hp hp2 hns hD
  · have hL : lucas 14 = 843 := by decide
    have hN : lucas 1 = 1 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 842 := by omega
    exact notpp_842 a p ha hp hp2 hns hD
  · have hL : lucas 15 = 1364 := by decide
    have hN : lucas 2 = 3 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 1361 := by omega
    exact notpp_1361 a p ha hp hp2 hns hD
  · have hL : lucas 16 = 2207 := by decide
    have hN : lucas 3 = 4 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 2203 := by omega
    exact notpp_2203 a p ha hp hp2 hns hD
  · have hL : lucas 17 = 3571 := by decide
    have hN : lucas 4 = 7 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 3564 := by omega
    exact notpp_3564 a p ha hp hp2 hns hD
  · have hL : lucas 18 = 5778 := by decide
    have hN : lucas 5 = 11 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 5767 := by omega
    exact notpp_5767 a p ha hp hp2 hns hD
  · have hL : lucas 19 = 9349 := by decide
    have hN : lucas 6 = 18 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 9331 := by omega
    exact notpp_9331 a p ha hp hp2 hns hD
  · have hL : lucas 20 = 15127 := by decide
    have hN : lucas 7 = 29 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 15098 := by omega
    exact notpp_15098 a p ha hp hp2 hns hD
  · have hL : lucas 21 = 24476 := by decide
    have hN : lucas 8 = 47 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 24429 := by omega
    exact notpp_24429 a p ha hp hp2 hns hD
  · have hL : lucas 22 = 39603 := by decide
    have hN : lucas 9 = 76 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 39527 := by omega
    exact notpp_39527 a p ha hp hp2 hns hD
  · have hL : lucas 23 = 64079 := by decide
    have hN : lucas 10 = 123 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 63956 := by omega
    exact notpp_63956 a p ha hp hp2 hns hD
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · have hL : lucas 15 = 1364 := by decide
    have hN : lucas 0 = 2 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 1362 := by omega
    exact notpp_1362 a p ha hp hp2 hns hD
  · have hL : lucas 16 = 2207 := by decide
    have hN : lucas 1 = 1 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 2206 := by omega
    exact notpp_2206 a p ha hp hp2 hns hD
  · have hL : lucas 17 = 3571 := by decide
    have hN : lucas 2 = 3 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 3568 := by omega
    exact notpp_3568 a p ha hp hp2 hns hD
  · have hL : lucas 18 = 5778 := by decide
    have hN : lucas 3 = 4 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 5774 := by omega
    exact notpp_5774 a p ha hp hp2 hns hD
  · have hL : lucas 19 = 9349 := by decide
    have hN : lucas 4 = 7 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 9342 := by omega
    exact notpp_9342 a p ha hp hp2 hns hD
  · have hL : lucas 20 = 15127 := by decide
    have hN : lucas 5 = 11 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 15116 := by omega
    exact notpp_15116 a p ha hp hp2 hns hD
  · have hL : lucas 21 = 24476 := by decide
    have hN : lucas 6 = 18 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 24458 := by omega
    exact notpp_24458 a p ha hp hp2 hns hD
  · have hL : lucas 22 = 39603 := by decide
    have hN : lucas 7 = 29 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 39574 := by omega
    exact notpp_39574 a p ha hp hp2 hns hD
  · have hL : lucas 23 = 64079 := by decide
    have hN : lucas 8 = 47 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 64032 := by omega
    exact notpp_64032 a p ha hp hp2 hns hD
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · have hL : lucas 17 = 3571 := by decide
    have hN : lucas 0 = 2 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 3569 := by omega
    exact notpp_3569 a p ha hp hp2 hns hD
  · have hL : lucas 18 = 5778 := by decide
    have hN : lucas 1 = 1 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 5777 := by omega
    exact notpp_5777 a p ha hp hp2 hns hD
  · have hL : lucas 19 = 9349 := by decide
    have hN : lucas 2 = 3 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 9346 := by omega
    exact notpp_9346 a p ha hp hp2 hns hD
  · have hL : lucas 20 = 15127 := by decide
    have hN : lucas 3 = 4 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 15123 := by omega
    exact notpp_15123 a p ha hp hp2 hns hD
  · have hL : lucas 21 = 24476 := by decide
    have hN : lucas 4 = 7 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 24469 := by omega
    exact notpp_24469 a p ha hp hp2 hns hD
  · have hL : lucas 22 = 39603 := by decide
    have hN : lucas 5 = 11 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 39592 := by omega
    exact notpp_39592 a p ha hp hp2 hns hD
  · have hL : lucas 23 = 64079 := by decide
    have hN : lucas 6 = 18 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 64061 := by omega
    exact notpp_64061 a p ha hp hp2 hns hD
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · have hL : lucas 19 = 9349 := by decide
    have hN : lucas 0 = 2 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 9347 := by omega
    exact notpp_9347 a p ha hp hp2 hns hD
  · have hL : lucas 20 = 15127 := by decide
    have hN : lucas 1 = 1 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 15126 := by omega
    exact notpp_15126 a p ha hp hp2 hns hD
  · have hL : lucas 21 = 24476 := by decide
    have hN : lucas 2 = 3 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 24473 := by omega
    exact notpp_24473 a p ha hp hp2 hns hD
  · have hL : lucas 22 = 39603 := by decide
    have hN : lucas 3 = 4 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 39599 := by omega
    exact notpp_39599 a p ha hp hp2 hns hD
  · have hL : lucas 23 = 64079 := by decide
    have hN : lucas 4 = 7 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 64072 := by omega
    exact notpp_64072 a p ha hp hp2 hns hD
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · have hL : lucas 21 = 24476 := by decide
    have hN : lucas 0 = 2 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 24474 := by omega
    exact notpp_24474 a p ha hp hp2 hns hD
  · have hL : lucas 22 = 39603 := by decide
    have hN : lucas 1 = 1 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 39602 := by omega
    exact notpp_39602 a p ha hp hp2 hns hD
  · have hL : lucas 23 = 64079 := by decide
    have hN : lucas 2 = 3 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 64076 := by omega
    exact notpp_64076 a p ha hp hp2 hns hD
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · have hL : lucas 23 = 64079 := by decide
    have hN : lucas 0 = 2 := by decide
    rw [hL, hN] at heq
    have hD : a ^ p = 64077 := by omega
    exact notpp_64077 a p ha hp hp2 hns hD
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega


/-- The exact statement of the merged open step `oeis-a113191.R1.H4`. -/
theorem main : H1 → H2 → OMA.R_oeis_a113191_R1.H4 := by
  intro h1 h2 n k a p hp hp2 hns h27 heq
  by_cases hk0 : k = 0
  · subst hk0
    exact Gap3.gap3_H4 n a p hp hp2 h27 (by simpa using heq)
  · have hkpos : 0 < k := by omega
    by_cases hu : n + (2 * k + 3) ≤ 23
    · exact bounded n k a p hp hp2 hns h27 hu heq
    · by_cases h8 : (lucas (n + (2 * k + 3)) - lucas n) % 8 = 2 ∨
                    (lucas (n + (2 * k + 3)) - lucas n) % 8 = 4 ∨
                    (lucas (n + (2 * k + 3)) - lucas n) % 8 = 6
      · exact mod_eight_family hp hp2 h8 heq
      · have h2' : (lucas (n + (2 * k + 3)) - lucas n) % 8 ≠ 2 := by
          intro h; exact h8 (Or.inl h)
        have h4' : (lucas (n + (2 * k + 3)) - lucas n) % 8 ≠ 4 := by
          intro h; exact h8 (Or.inr (Or.inl h))
        have h6' : (lucas (n + (2 * k + 3)) - lucas n) % 8 ≠ 6 := by
          intro h; exact h8 (Or.inr (Or.inr h))
        rcases hp.eq_two_or_odd with h | h
        · omega
        · by_cases h3 : p = 3
          · exact h1 n k a p hp h3 hns h27 hkpos (by omega) h2' h4' h6' heq
          · exact h2 n k a p hp (by omega) hns h27 hkpos (by omega) h2' h4' h6' heq

end OMA.R_oeis_a113191_R1_H4_R3