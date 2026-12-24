import OMAReductions.R_Erdos242_erdos_242_variants_schinzel_generalization_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# Reduction for `a = 5`: class `121 (mod 420)` eliminated (R5)

For primes `p ≡ 1, 121 (mod 420)` with no divisor `≡ 4 (mod 5)` of `p + 1`,
the positive branch `HasF p` (existence of the general three-factor parameters
`p1 < p2`, `p3`, `A`, `c`) is solved directly by the explicit three-term unit
fraction identity.

The class `121 (mod 420)` residual is discharged unconditionally: for all
`p ≥ 541` with `p % 420 = 121`, the polynomial certificate
`(p1, p2, p3, A, c) = (42, 59 t + 17, 2, 59, t + 1)` (where `p = 420 t + 121`)
gives `HasF p`, and hence an explicit three-term unit-fraction representation.
The remaining `1 (mod 420)` residual is split into `H1` and `H2` modulo 840.

`three_factor_a5` is the auxiliary identity proved in
`artifacts/three_factor_a5.lean` (theorem `OMA.E242.three_factor_a5`), and the
class `121 (mod 420)` polynomial certificate is adapted from
`artifacts/class121_polynomial.lean`.

Credit: @MBimrose
-/

namespace OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R1_H1_R1_H2_R1_H1_R1_H1_R5

/-- General three-factor identity for `a = 5`.

If `p > 2`, `0 < p1 < p2`, `0 < p3`, `0 < A`, `1 <= c`,
`p1 + p2 = A * c`, and `5 * p1 * p2 * p3 = A * p + 1`, then with
`s = p3 * c`, `x = p1 * s`, `y = p2 * s`, `z = p * p1 * p2 * p3`,
we have `1 <= x < y < z` and `5 / p = 1 / x + 1 / y + 1 / z`.

Auxiliary identity from `artifacts/three_factor_a5.lean`
(`OMA.E242.three_factor_a5`). -/
lemma three_factor_a5 (p p1 p2 p3 A c : ℕ)
    (hp : 2 < p) (hp1 : 0 < p1) (hp2 : p1 < p2) (hp3 : 0 < p3)
    (hcpos : 1 ≤ c) (hA : 0 < A)
    (hc : p1 + p2 = A * c)
    (hmod : 5 * p1 * p2 * p3 = A * p + 1) :
    1 ≤ p1 * (p3 * c) ∧
      p1 * (p3 * c) < p2 * (p3 * c) ∧
      p2 * (p3 * c) < p * p1 * p2 * p3 ∧
      (5 / p : ℚ) =
        1 / (p1 * (p3 * c)) + 1 / (p2 * (p3 * c)) + 1 / (p * p1 * p2 * p3) := by
  have hp2pos : 0 < p2 := lt_trans hp1 hp2
  have hc0 : 0 < c := by omega
  have hppos : 0 < p := by omega
  have hs : 0 < p3 * c := Nat.mul_pos hp3 hc0

  have hAp : A * p + 1 = 5 * p1 * p2 * p3 := hmod.symm

  have hxy : p1 * (p3 * c) < p2 * (p3 * c) :=
    Nat.mul_lt_mul_of_pos_right hp2 hs

  have hc_lt : c < p * p1 := by
    have hApc : A * c < A * (p * p1) := by
      have hbig : p1 + p2 < A * (p * p1) := by
        have hmul : A * (p * p1) + p1 = 5 * p1 * p1 * p2 * p3 := by
          calc A * (p * p1) + p1 = (A * p + 1) * p1 := by ring
            _ = (5 * p1 * p2 * p3) * p1 := by rw [hAp]
            _ = 5 * p1 * p1 * p2 * p3 := by ring
        have hp3ge1 : 1 ≤ p3 := hp3
        have hterm : 5 * p1 * p1 * p2 ≤ 5 * p1 * p1 * p2 * p3 := by
          calc 5 * p1 * p1 * p2 = 5 * p1 * p1 * p2 * 1 := by ring
            _ ≤ 5 * p1 * p1 * p2 * p3 :=
                Nat.mul_le_mul_left _ hp3ge1
        have hp1le : p1 ≤ p1 * p1 := by
          have h := Nat.mul_le_mul_left p1 hp1
          simpa using h
        have h5 : 5 * p1 * p2 ≤ 5 * p1 * p1 * p2 := by
          have h := Nat.mul_le_mul_right (5 * p2) hp1le
          calc 5 * p1 * p2 = p1 * (5 * p2) := by ring
            _ ≤ (p1 * p1) * (5 * p2) := h
            _ = 5 * p1 * p1 * p2 := by ring
        have h3 : 2 * p1 + p2 < 3 * p2 := by omega
        have h4 : 3 * p2 < 5 * p1 * p2 := by
          have hp2pos' : 0 < p2 := hp2pos
          have hcoef : 3 < 5 * p1 := by omega
          have h := Nat.mul_lt_mul_of_pos_right hcoef hp2pos'
          calc 3 * p2 = 3 * p2 := rfl
            _ < (5 * p1) * p2 := h
            _ = 5 * p1 * p2 := by ring
        have hquad : p1 + p2 + p1 < 5 * p1 * p1 * p2 := by
          calc p1 + p2 + p1 = 2 * p1 + p2 := by ring
            _ < 3 * p2 := h3
            _ < 5 * p1 * p2 := h4
            _ ≤ 5 * p1 * p1 * p2 := h5
        omega
      have hAc : A * c = p1 + p2 := hc.symm
      rw [hAc]
      exact hbig
    by_contra hnot
    have hle : p * p1 ≤ c := Nat.le_of_not_gt hnot
    have : A * (p * p1) ≤ A * c := Nat.mul_le_mul_left A hle
    omega

  have hyz : p2 * (p3 * c) < p * p1 * p2 * p3 := by
    have hdpos : 0 < p2 * p3 := Nat.mul_pos hp2pos hp3
    have hrec : c * (p2 * p3) < (p * p1) * (p2 * p3) :=
      Nat.mul_lt_mul_of_pos_right hc_lt hdpos
    calc p2 * (p3 * c) = c * (p2 * p3) := by ring
      _ < (p * p1) * (p2 * p3) := hrec
      _ = p * p1 * p2 * p3 := by ring

  have hx1 : 1 ≤ p1 * (p3 * c) :=
    Nat.mul_pos hp1 hs

  have hcQ : (c : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hc0
  have hAQ : (A : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hA
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hppos
  have hp1Q : (p1 : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hp1
  have hp2Q : (p2 : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hp2pos
  have hp3Q : (p3 : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hp3
  have hden1 : (p1 : ℚ) * ((p3 : ℚ) * (c : ℚ)) ≠ 0 :=
    mul_ne_zero hp1Q (mul_ne_zero hp3Q hcQ)
  have hden2 : (p2 : ℚ) * ((p3 : ℚ) * (c : ℚ)) ≠ 0 :=
    mul_ne_zero hp2Q (mul_ne_zero hp3Q hcQ)
  have hden3 : (p : ℚ) * (p1 : ℚ) * (p2 : ℚ) * (p3 : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hpQ hp1Q) hp2Q) hp3Q
  have hhcQ : ((p1 : ℚ) + (p2 : ℚ)) = (A : ℚ) * (c : ℚ) := by
    exact_mod_cast hc
  have hmodQ : (5 : ℚ) * (p1 : ℚ) * (p2 : ℚ) * (p3 : ℚ) =
      (A : ℚ) * (p : ℚ) + 1 := by
    exact_mod_cast hmod
  have hfrac : (5 / (p : ℚ)) =
      1 / ((p1 : ℚ) * ((p3 : ℚ) * (c : ℚ))) +
        1 / ((p2 : ℚ) * ((p3 : ℚ) * (c : ℚ))) +
        1 / ((p : ℚ) * (p1 : ℚ) * (p2 : ℚ) * (p3 : ℚ)) := by
    field_simp [hden1, hden2, hden3]
    nlinarith [hmodQ, hhcQ]
  exact ⟨hx1, hxy, hyz, hfrac⟩

/-- Existence of a full three-factor `a = 5` certificate for `p`. -/
private def HasF (p : ℕ) : Prop :=
  ∃ p1 p2 p3 A c : ℕ, 0 < p1 ∧ p1 < p2 ∧ 0 < p3 ∧ 0 < A ∧ 1 ≤ c ∧
    p1 + p2 = A * c ∧ 5 * p1 * p2 * p3 = A * p + 1

/-- Polynomial `HasF` family for the class `121 (mod 420)`.

For `p = 420 * t + 121` with `t ≥ 1`, the witnesses are
`p1 = 42`, `p2 = 59 * t + 17`, `p3 = 2`, `A = 59`, `c = t + 1`.

Adapted from `artifacts/class121_polynomial.lean`. -/
theorem hasF_class121 (p : ℕ) (hp : p % 420 = 121) (hge : 541 ≤ p) : HasF p := by
  have hp_eq : p = 420 * (p / 420) + 121 := by
    have h := Nat.div_add_mod p 420
    rw [hp] at h
    omega
  have hq : 1 ≤ p / 420 := by omega
  refine ⟨42, 59 * (p / 420) + 17, 2, 59, p / 420 + 1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · omega
  · norm_num
  · norm_num
  · omega
  · ring
  · calc
      5 * 42 * (59 * (p / 420) + 17) * 2 = 59 * (420 * (p / 420) + 121) + 1 := by ring
      _ = 59 * p + 1 := by conv_rhs => rw [hp_eq]

/-- Explicit three-term unit-fraction representation for class
`121 (mod 420)`. -/
theorem repr_class121 (p : ℕ) (hp : p % 420 = 121) (hge : 541 ≤ p) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (5 / p : ℚ) = 1 / x + 1 / y + 1 / z := by
  obtain ⟨p1, p2, p3, A, c, hp1, hp12, hp3, hA, hc, hsum, hprod⟩ :=
    hasF_class121 p hp hge
  have hp2 : 2 < p := by omega
  obtain ⟨hx, hxy, hyz, hfrac⟩ :=
    three_factor_a5 p p1 p2 p3 A c hp2 hp1 hp12 hp3 hc hA hsum hprod
  refine ⟨p1 * (p3 * c), p2 * (p3 * c), p * p1 * p2 * p3,
    hx, hxy, hyz, ?_⟩
  simpa only [Nat.cast_mul] using hfrac

/-- The class `121 (mod 420)` residual statement is eventually automatic:
for all sufficiently large `p`, if `p % 420 = 121` then `HasF p`. -/
theorem class121_residual_vacuous :
    ∀ᶠ p : ℕ in Filter.atTop, p % 420 = 121 → HasF p := by
  rw [Filter.eventually_atTop]
  refine ⟨541, ?_⟩
  intro p hp hmod
  exact hasF_class121 p hmod hp

/-- Residual class half `p ≡ 1 (mod 840)` with no full three-factor certificate. -/
def H1 : Prop :=
  ∀ᶠ p : ℕ in Filter.atTop, p.Prime → p % 840 = 1 →
    (∀ q : ℕ, 2 ≤ q → q ≤ p → q ∣ p + 1 → ¬ (5 ∣ q + 1)) →
    ¬ HasF p →
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (5 / p : ℚ) = 1 / x + 1 / y + 1 / z

/-- Residual class half `p ≡ 421 (mod 840)` with no full three-factor certificate. -/
def H2 : Prop :=
  ∀ᶠ p : ℕ in Filter.atTop, p.Prime → p % 840 = 421 →
    (∀ q : ℕ, 2 ≤ q → q ≤ p → q ∣ p + 1 → ¬ (5 ∣ q + 1)) →
    ¬ HasF p →
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (5 / p : ℚ) = 1 / x + 1 / y + 1 / z

theorem main : H1 → H2 →
    OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2
  filter_upwards [h1, h2, Filter.eventually_ge_atTop (541 : ℕ)]
    with p hp1 hp2 hpge hprime hres hq
  rcases hres with h1res | h121res
  · by_cases hF : HasF p
    · rcases hF with ⟨p1, p2, p3, A, c, hp1pos, hp1lt, hp3pos, hApos, hc1, hc, hmod⟩
      obtain ⟨hx, hxy, hyz, hfrac⟩ :=
        three_factor_a5 p p1 p2 p3 A c (by omega) hp1pos hp1lt hp3pos hc1 hApos hc hmod
      refine ⟨p1 * (p3 * c), p2 * (p3 * c), p * p1 * p2 * p3,
        hx, hxy, hyz, ?_⟩
      simpa only [Nat.cast_mul] using hfrac
    · have hsplit : p % 840 = 1 ∨ p % 840 = 421 := by omega
      rcases hsplit with h840 | h840
      · exact hp1 hprime h840 hq hF
      · exact hp2 hprime h840 hq hF
  · exact repr_class121 p h121res hpge

end OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R1_H1_R1_H2_R1_H1_R1_H1_R5
