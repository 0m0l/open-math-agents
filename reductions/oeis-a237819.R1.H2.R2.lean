import OMAReductions.R_oeis_a237819_R1

-- Credit: @pRizz

/-!
# A short-interval criterion for the Sophie Germain floor-square-root problem

For U = n - q², the ordinary prime gap bound of exponent 21/40 fits
inside the floor-square-root interval whenever U^10 ≤ q^19.
The ordinary prime theorem and the Sophie Germain supply are separate.
-/

namespace OMA.R_oeis_a237819_R1_H2_R2

open Filter

/-- The exponents satisfy (19/10)(21/40) = 399/400 < 1. -/
theorem gap_fits {U q t : ℕ} (hq : 0 < q)
    (hnear : U ^ 10 ≤ q ^ 19) (hgap : t ^ 40 ≤ U ^ 21) : t ≤ q := by
  have h₁ := Nat.pow_le_pow_left hgap 10
  have h₂ := Nat.pow_le_pow_left hnear 21
  have hswap : (U ^ 21) ^ 10 = (U ^ 10) ^ 21 := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm 21 10]
  have mono (a b c d : ℕ) (h : a * b ≤ c * d) : (q ^ a) ^ b ≤ (q ^ c) ^ d := by
    rw [← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right hq h
  have h₃ := mono 19 21 40 10 (by decide)
  have hbound := h₁.trans (hswap.le.trans (h₂.trans h₃))
  by_contra! h
  have hstrict := Nat.pow_lt_pow_left (Nat.pow_lt_pow_left h (by decide : 40 ≠ 0))
    (by decide : 10 ≠ 0)
  exact (not_le_of_gt hstrict) hbound

/-- A bounded gap fits inside the exact interval for the floor square root. -/
theorem witness_of_gap {n q p : ℕ} (hq : q.Prime)
    (hq' : (2 * q + 1).Prime) (hsq : q ^ 2 ≤ n) (hle : p ≤ n - q ^ 2)
    (hdist : n - q ^ 2 - p ≤ 2 * q) :
    p < n ∧ (Nat.sqrt (n - p)).Prime ∧ (2 * Nat.sqrt (n - p) + 1).Prime := by
  have hq2 : 0 < q ^ 2 := pow_pos hq.pos 2
  have hpn : p < n := by omega
  have hlower : q ^ 2 ≤ n - p := by omega
  have hupper : n - p < (q + 1) ^ 2 := by
    have heq : n - p = q ^ 2 + (n - q ^ 2 - p) := by omega
    rw [heq]
    nlinarith
  have hr : Nat.sqrt (n - p) = q :=
    le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr hupper)) (Nat.le_sqrt'.mpr hlower)
  exact ⟨hpn, by simpa only [hr] using hq, by simpa only [hr] using hq'⟩

/-- One Sophie Germain prime covers a translated copy of a bounded-gap interval. -/
theorem fixed_root_interval {n q B G : ℕ} (hq : q.Prime) (hq' : (2 * q + 1).Prime)
    (hwidth : G ≤ 2 * q) (hn₁ : q ^ 2 + 2 ≤ n) (hn₂ : n ≤ q ^ 2 + B)
    (gaps : ∀ U : ℕ, 2 ≤ U → U ≤ B → ∃ p : ℕ, p.Prime ∧ p ≤ U ∧ U - p ≤ G) :
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (Nat.sqrt (n - p)).Prime ∧
      (2 * Nat.sqrt (n - p) + 1).Prime := by
  obtain ⟨p, hp, hle, hd⟩ := gaps (n - q ^ 2) (by omega) (by omega)
  exact ⟨p, hp, witness_of_gap hq hq' (by omega) hle (hd.trans hwidth)⟩

/-- The analytic short-interval criterion is one way to supply a bounded gap. -/
theorem witness_of_short_gap {n q p : ℕ} (hq : q.Prime)
    (hq' : (2 * q + 1).Prime) (hsq : q ^ 2 ≤ n) (hle : p ≤ n - q ^ 2)
    (hnear : (n - q ^ 2) ^ 10 ≤ q ^ 19)
    (hgap : (n - q ^ 2 - p) ^ 40 ≤ (n - q ^ 2) ^ 21) :
    p < n ∧ (Nat.sqrt (n - p)).Prime ∧ (2 * Nat.sqrt (n - p) + 1).Prime := by
  exact witness_of_gap hq hq' hsq hle ((gap_fits hq.pos hnear hgap).trans (by omega))

/-- The published eventual ordinary-prime bound suffices for eventual coverage
if the required Sophie Germain primes exist eventually. -/
theorem eventual_from_short_intervals
    (primeGaps : ∀ᶠ U : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ p ≤ U ∧ (U - p) ^ 40 ≤ U ^ 21)
    (germain : ∀ᶠ n : ℕ in atTop, ∃ q : ℕ, q.Prime ∧ (2 * q + 1).Prime ∧
      q ^ 2 ≤ n ∧ q ≤ n - q ^ 2 ∧ (n - q ^ 2) ^ 10 ≤ q ^ 19) :
    ∀ᶠ n : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ p < n ∧ (Nat.sqrt (n - p)).Prime ∧
      (2 * Nat.sqrt (n - p) + 1).Prime := by
  obtain ⟨Y, hY⟩ := eventually_atTop.mp primeGaps
  filter_upwards [germain, eventually_ge_atTop (Y ^ 2 + Y)] with n hn hbound
  obtain ⟨q, hq, hq', hfit, hqU, hnear⟩ := hn
  have hU : Y ≤ n - q ^ 2 := by
    by_contra! hlt
    have hqY : q < Y := hqU.trans_lt hlt
    have hqSq : q ^ 2 ≤ Y ^ 2 := Nat.pow_le_pow_left hqY.le 2
    omega
  obtain ⟨p, hp, hle, hgap⟩ := hY _ hU
  exact ⟨p, hp, witness_of_short_gap hq hq' hfit hle hnear hgap⟩

/-- The finite prefix from overlapping intervals obtained from the
published computation of gaps below four quintillion. -/
def H1 : Prop :=
  ∀ n : ℕ, 1005 < n → n ≤ 10 ^ 21 →
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (Nat.sqrt (n - p)).Prime ∧
      (2 * Nat.sqrt (n - p) + 1).Prime

/-- An explicit starting threshold for ordinary prime gaps of exponent 21/40. -/
def H2 : Prop :=
  ∀ U : ℕ, 65536 ≤ U →
    ∃ p : ℕ, p.Prime ∧ p ≤ U ∧ (U - p) ^ 40 ≤ U ^ 21

/-- The Sophie Germain supply in a short window below the square root. -/
def H3 : Prop :=
  ∀ n : ℕ, 10 ^ 21 < n →
    ∃ q : ℕ, q.Prime ∧ (2 * q + 1).Prime ∧ q ^ 2 ≤ n ∧
      max 65536 q ≤ n - q ^ 2 ∧ (n - q ^ 2) ^ 10 ≤ q ^ 19

theorem main : H1 → H2 → H3 → OMA.R_oeis_a237819_R1.H2 := by
  intro finite primeGaps germain n _ hn
  rcases le_or_gt n (10 ^ 21) with hsmall | hlarge
  · exact finite n hn hsmall
  · obtain ⟨q, hq, hq', hfit, hU, hnear⟩ := germain n hlarge
    obtain ⟨p, hp, hle, hgap⟩ := primeGaps _ ((le_max_left _ _).trans hU)
    exact ⟨p, hp, witness_of_short_gap hq hq' hfit hle hnear hgap⟩

end OMA.R_oeis_a237819_R1_H2_R2
