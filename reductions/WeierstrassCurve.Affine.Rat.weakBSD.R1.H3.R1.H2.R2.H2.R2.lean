import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2
-- Credit: @paulogeyer

/-!
Reduces prime-power multiplicative modularity for arbitrary short integral models
`y² = x³ + A x + B` (`4 A³ + 27 B² ≠ 0`) to two independent statements:

1. `H1` (Local Euler recurrence): for every `(p⁴, p⁶)`-free short integral elliptic curve
   and every prime `p`, `E.LFunction (p ^ (k + 2)) = E.LFunction p * E.LFunction (p ^ (k + 1)) - c_p * E.LFunction (p ^ k)`,
   where `c_p = p` at good reduction and `0` at bad reduction.
2. `H2` (Prime-only Hecke-eigenform modularity for `(p⁴, p⁶)`-free short integral models):
   existence of `N > 0` and `f ∈ S₂(Γ₀(N))` with normalized multiplicative `q`-expansion
   matching `E.LFunction p` at every prime `p` and satisfying the same local degree-2 recurrence.

In `main` we prove unconditionally:
- strong descent on `|4 A³ + 27 B²|` removes every prime `p` with `p⁴ ∣ A ∧ p⁶ ∣ B` while
  preserving `E.LFunction` (via Silverman Prop VII.1.3(b) + `LFunction_variableChange`);
- two-step induction on `k` lifts prime-only matching (`k = 1`) and the shared local
  recurrence to all prime powers `p ^ k` (`k ≥ 1`).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R2

open scoped Classical

/-- Local degree-2 Euler recurrence of `E.LFunction` at every prime `p` for `(p⁴, p⁶)`-free models. -/
def H1 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    (∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B)) →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    ∀ p : ℕ, p.Prime →
      let c : ℤ :=
        if ∃ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
            Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = p ∧
            ((E.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
              (v.adicCompletionIntegers ℚ)
        then (p : ℤ) else 0
      ∀ k : ℕ, E.LFunction (p ^ (k + 2)) =
        E.LFunction p * E.LFunction (p ^ (k + 1)) - c * E.LFunction (p ^ k)

/-- Prime-only Hecke-eigenform modularity for `(p⁴, p⁶)`-free short integral models. -/
def H2 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    (∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B)) →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1 ∧
        (∀ m n : ℕ, m.Coprime n →
          (UpperHalfPlane.qExpansion 1 f).coeff (m * n) =
            (UpperHalfPlane.qExpansion 1 f).coeff m * (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
        (∀ p : ℕ, p.Prime →
          let c : ℤ :=
            if ∃ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
                Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = p ∧
                ((E.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
                  (v.adicCompletionIntegers ℚ)
            then (p : ℤ) else 0
          (UpperHalfPlane.qExpansion 1 f).coeff p = (E.LFunction p : ℂ) ∧
          ∀ k : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff (p ^ (k + 2)) =
            (UpperHalfPlane.qExpansion 1 f).coeff p * (UpperHalfPlane.qExpansion 1 f).coeff (p ^ (k + 1)) -
              (c : ℂ) * (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k))

section Helpers


namespace LFunctionInvariance

open WeierstrassCurve ValuationRing Polynomial

private lemma pow_lt_pow_succ_of_one_lt {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    {x : Γ} (hx : 1 < x) (n : ℕ) : x ^ n < x ^ (n + 1) := by
  rw [pow_succ]
  simpa using mul_lt_mul_of_pos_left hx (pow_pos (zero_lt_one.trans hx) n)

private lemma mul_le_of_le_one {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    {a b : Γ} (hb : b ≤ 1) : a * b ≤ a := by
  simpa using mul_le_mul' (le_refl a) hb

private lemma val_sub_lt {K Γ : Type*} [Ring K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) {a b : K} {γ : Γ} (ha : v a < γ) (hb : v b < γ) :
    v (a - b) < γ :=
  (v.map_sub a b).trans_lt (max_lt ha hb)

private lemma val_add_lt {K Γ : Type*} [Ring K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) {a b : K} {γ : Γ} (ha : v a < γ) (hb : v b < γ) :
    v (a + b) < γ :=
  (v.map_add a b).trans_lt (max_lt ha hb)

/-- Silverman Proposition VII.1.3(b): If `W` and `C • W` are both integral over a valuation ring
`R` and `C.u` has valuation `1`, then `C.r`, `C.s`, `C.t` all lie in `R`. -/
lemma variableChange_integral_of_val_u_eq_one
    (R : Type*) [CommRing R] [IsDomain R] [ValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [IsIntegral R W]
    (C : VariableChange K) [IsIntegral R (C • W)]
    (hu : valuation R K (C.u : K) = 1) :
    valuation R K C.r ≤ 1 ∧ valuation R K C.s ≤ 1 ∧ valuation R K C.t ≤ 1 := by
  let v := valuation R K
  have hmem : ∀ x : K, (∃ y : R, algebraMap R K y = x) → v x ≤ 1 := by
    rintro x ⟨y, rfl⟩
    exact (Valuation.mem_integer_iff v _).mp ((mem_integer_iff R K _).mpr ⟨y, rfl⟩)
  have ha1 : v W.a₁ ≤ 1 := hmem _ ⟨_, integralModel_a₁_eq R W⟩
  have ha2 : v W.a₂ ≤ 1 := hmem _ ⟨_, integralModel_a₂_eq R W⟩
  have ha3 : v W.a₃ ≤ 1 := hmem _ ⟨_, integralModel_a₃_eq R W⟩
  have ha4 : v W.a₄ ≤ 1 := hmem _ ⟨_, integralModel_a₄_eq R W⟩
  have ha6 : v W.a₆ ≤ 1 := hmem _ ⟨_, integralModel_a₆_eq R W⟩
  have hb1 : v (C • W).a₁ ≤ 1 := hmem _ ⟨_, integralModel_a₁_eq R (C • W)⟩
  have hb2 : v (C • W).a₂ ≤ 1 := hmem _ ⟨_, integralModel_a₂_eq R (C • W)⟩
  have hb3 : v (C • W).a₃ ≤ 1 := hmem _ ⟨_, integralModel_a₃_eq R (C • W)⟩
  have hb4 : v (C • W).a₄ ≤ 1 := hmem _ ⟨_, integralModel_a₄_eq R (C • W)⟩
  have hb6 : v (C • W).a₆ ≤ 1 := hmem _ ⟨_, integralModel_a₆_eq R (C • W)⟩
  have huinv : v (↑C.u⁻¹ : K) = 1 := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hu, inv_one]
  have eq1 : v (W.a₁ + 2 * C.s) ≤ 1 := by
    have h := hb1; rw [variableChange_a₁, map_mul, huinv, one_mul] at h; exact h
  have eq2 : v (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) ≤ 1 := by
    have h := hb2; rw [variableChange_a₂, map_mul, map_pow, huinv, one_pow, one_mul] at h; exact h
  have eq3 : v (W.a₃ + C.r * W.a₁ + 2 * C.t) ≤ 1 := by
    have h := hb3; rw [variableChange_a₃, map_mul, map_pow, huinv, one_pow, one_mul] at h; exact h
  have eq4 : v (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ +
      3 * C.r ^ 2 - 2 * C.s * C.t) ≤ 1 := by
    have h := hb4; rw [variableChange_a₄, map_mul, map_pow, huinv, one_pow, one_mul] at h; exact h
  have eq6 : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
      C.r * C.t * W.a₁) ≤ 1 := by
    have h := hb6; rw [variableChange_a₆, map_mul, map_pow, huinv, one_pow, one_mul] at h; exact h
  have h2le : v (2 : K) ≤ 1 := hmem (2 : K) ⟨2, map_ofNat (algebraMap R K) 2⟩
  have h3le : v (3 : K) ≤ 1 := hmem (3 : K) ⟨3, map_ofNat (algebraMap R K) 3⟩
  have h2s : v (2 * C.s) ≤ 1 := by
    have : 2 * C.s = (W.a₁ + 2 * C.s) - W.a₁ := by ring
    rw [this]; exact (v.map_sub _ _).trans (max_le eq1 ha1)
  have hr_le_t : 1 < v C.r → v C.r ^ 3 ≤ v C.t ^ 2 := by
    intro hr; by_contra hlt; push Not at hlt
    have hr2 : v C.r < v C.r ^ 2 := by simpa using pow_lt_pow_succ_of_one_lt hr 1
    have hr3 : v C.r ^ 2 < v C.r ^ 3 := pow_lt_pow_succ_of_one_lt hr 2
    have h1r3 : 1 < v C.r ^ 3 := hr.trans (hr2.trans hr3)
    have ht_lt_r2 : v C.t < v C.r ^ 2 := by
      by_contra hge; push Not at hge
      have hsq : v C.r ^ 4 ≤ v C.t ^ 2 := by
        calc v C.r ^ 4 = v C.r ^ 2 * v C.r ^ 2 := by rw [← pow_add]
          _ ≤ v C.t * v C.t := mul_le_mul' hge hge
          _ = v C.t ^ 2 := (sq _).symm
      exact not_lt.mpr hsq (hlt.trans (pow_lt_pow_succ_of_one_lt hr 3))
    have hrt : v (C.r * C.t * W.a₁) < v C.r ^ 3 := by
      rw [map_mul, map_mul]
      calc v C.r * v C.t * v W.a₁ ≤ v C.r * v C.t := mul_le_of_le_one ha1
        _ < v C.r * v C.r ^ 2 := mul_lt_mul_of_pos_left ht_lt_r2 (zero_lt_one.trans hr)
        _ = v C.r ^ 3 := (pow_succ' _ 2).symm
    have h_other : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ - C.t * W.a₃ - C.t ^ 2 -
        C.r * C.t * W.a₁) < v C.r ^ 3 := by
      have h1 : v W.a₆ < v C.r ^ 3 := ha6.trans_lt h1r3
      have h2 : v (C.r * W.a₄) < v C.r ^ 3 := by
        rw [map_mul]; exact (mul_le_of_le_one ha4).trans_lt (hr2.trans hr3)
      have h3 : v (C.r ^ 2 * W.a₂) < v C.r ^ 3 := by
        rw [map_mul, map_pow]; exact (mul_le_of_le_one ha2).trans_lt hr3
      have h4 : v (C.t * W.a₃) < v C.r ^ 3 := by
        rw [map_mul]; exact (mul_le_of_le_one ha3).trans_lt (ht_lt_r2.trans hr3)
      have h5 : v (C.t ^ 2) < v C.r ^ 3 := by rwa [map_pow]
      exact val_sub_lt v (val_sub_lt v (val_sub_lt v (val_add_lt v (val_add_lt v h1 h2) h3) h4) h5) hrt
    have heq6' : C.r ^ 3 = (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
        C.r * C.t * W.a₁) - (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ - C.t * W.a₃ - C.t ^ 2 -
        C.r * C.t * W.a₁) := by ring
    have hle : v C.r ^ 3 ≤ max 1 (v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ - C.t * W.a₃ - C.t ^ 2 -
        C.r * C.t * W.a₁)) := by
      rw [← map_pow, heq6']; exact (v.map_sub _ _).trans (max_le_max eq6 le_rfl)
    exact not_lt.mpr hle (max_lt h1r3 h_other)
  have hr_le : v C.r ≤ 1 := by
    by_contra hr_gt; push Not at hr_gt
    have hr3_le_t2 := hr_le_t hr_gt
    by_cases hv2 : v (2 : K) = 1
    · have h2t : v (2 * C.t) ≤ v C.r := by
        have h : 2 * C.t = (W.a₃ + C.r * W.a₁ + 2 * C.t) - W.a₃ - C.r * W.a₁ := by ring
        rw [h]
        have h1 : v (W.a₃ + C.r * W.a₁ + 2 * C.t) ≤ v C.r := eq3.trans hr_gt.le
        have h2 : v W.a₃ ≤ v C.r := ha3.trans hr_gt.le
        have h3 : v (C.r * W.a₁) ≤ v C.r := by rw [map_mul]; exact mul_le_of_le_one ha1
        exact (v.map_sub _ _).trans (max_le ((v.map_sub _ _).trans (max_le h1 h2)) h3)
      rw [map_mul, hv2, one_mul] at h2t
      have ht2_le_r2 : v C.t ^ 2 ≤ v C.r ^ 2 := by rw [sq, sq]; exact mul_le_mul' h2t h2t
      exact not_lt.mpr (hr3_le_t2.trans ht2_le_r2) (pow_lt_pow_succ_of_one_lt hr_gt 2)
    · have hv2_lt : v (2 : K) < 1 := lt_of_le_of_ne h2le hv2
      have hv3 : v (3 : K) = 1 := by
        have h3 : (3 : K) = 2 + 1 := by norm_num
        rw [h3, Valuation.map_add_eq_of_lt_right v (by simpa using hv2_lt), map_one]
      have ht2_le_r3 : v C.t ^ 2 ≤ v C.r ^ 3 := by
        by_contra hlt; push Not at hlt
        have ht_gt_1 : 1 < v C.t := by
          by_contra hle; push Not at hle
          have ht2 : v C.t ^ 2 ≤ 1 := by rw [sq]; exact (mul_le_mul' hle hle).trans (by simp)
          have hr2 : v C.r < v C.r ^ 2 := by simpa using pow_lt_pow_succ_of_one_lt hr_gt 1
          have h1r3 : 1 < v C.r ^ 3 := hr_gt.trans (hr2.trans (pow_lt_pow_succ_of_one_lt hr_gt 2))
          exact not_lt.mpr ht2 (h1r3.trans hlt)
        have ht2_gt_t : v C.t < v C.t ^ 2 := by simpa using pow_lt_pow_succ_of_one_lt ht_gt_1 1
        have ht2_gt_1 : 1 < v C.t ^ 2 := ht_gt_1.trans ht2_gt_t
        have hr_lt_t : v C.r < v C.t := by
          by_contra hge; push Not at hge
          have h1 : v C.t ^ 2 ≤ v C.r ^ 2 := by rw [sq, sq]; exact mul_le_mul' hge hge
          exact not_lt.mpr h1 ((pow_lt_pow_succ_of_one_lt hr_gt 2).trans hlt)
        have hr2_lt_t2 : v C.r ^ 2 < v C.t ^ 2 := by
          rw [sq, sq]
          exact mul_lt_mul_of_lt_of_le_of_pos_of_nonneg hr_lt_t hr_lt_t.le
            (zero_lt_one.trans hr_gt) zero_le
        have hrt_lt_t2 : v C.r * v C.t < v C.t ^ 2 := by
          rw [sq]; exact mul_lt_mul_of_pos_right hr_lt_t (zero_lt_one.trans ht_gt_1)
        have h_other : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
            C.r * C.t * W.a₁) < v C.t ^ 2 := by
          have h1 : v W.a₆ < v C.t ^ 2 := ha6.trans_lt ht2_gt_1
          have h2 : v (C.r * W.a₄) < v C.t ^ 2 := by
            rw [map_mul]; exact (mul_le_of_le_one ha4).trans_lt (hr_lt_t.trans ht2_gt_t)
          have h3 : v (C.r ^ 2 * W.a₂) < v C.t ^ 2 := by
            rw [map_mul, map_pow]; exact (mul_le_of_le_one ha2).trans_lt hr2_lt_t2
          have h4 : v (C.r ^ 3) < v C.t ^ 2 := by rwa [map_pow]
          have h5 : v (C.t * W.a₃) < v C.t ^ 2 := by
            rw [map_mul]; exact (mul_le_of_le_one ha3).trans_lt ht2_gt_t
          have h6 : v (C.r * C.t * W.a₁) < v C.t ^ 2 := by
            rw [map_mul, map_mul]; exact (mul_le_of_le_one ha1).trans_lt hrt_lt_t2
          exact val_sub_lt v (val_sub_lt v (val_add_lt v (val_add_lt v (val_add_lt v h1 h2) h3) h4) h5) h6
        have heq6' : C.t ^ 2 = (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
            C.r * C.t * W.a₁) - (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
            C.t ^ 2 - C.r * C.t * W.a₁) := by ring
        have hle : v C.t ^ 2 ≤ max (v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
            C.r * C.t * W.a₁)) 1 := by
          rw [← map_pow, heq6']; exact (v.map_sub _ _).trans (max_le_max le_rfl eq6)
        exact not_lt.mpr hle (max_lt h_other ht2_gt_1)
      have ht_lt_r2 : v C.t < v C.r ^ 2 := by
        by_contra hge; push Not at hge
        have hsq : v C.r ^ 4 ≤ v C.t ^ 2 := by
          calc v C.r ^ 4 = v C.r ^ 2 * v C.r ^ 2 := by rw [← pow_add]
            _ ≤ v C.t * v C.t := mul_le_mul' hge hge
            _ = v C.t ^ 2 := (sq _).symm
        exact not_lt.mpr (hsq.trans ht2_le_r3) (pow_lt_pow_succ_of_one_lt hr_gt 3)
      have hs_lt_r : v C.s < v C.r := by
        by_contra hge; push Not at hge
        have hs1 : 1 < v C.s := hr_gt.trans_le hge
        have hs2_gt_s : v C.s < v C.s ^ 2 := by simpa using pow_lt_pow_succ_of_one_lt hs1 1
        have hs2 : v C.r < v C.s ^ 2 := hge.trans_lt hs2_gt_s
        have h1s2 : 1 < v C.s ^ 2 := hr_gt.trans hs2
        have h_other : v (W.a₂ - C.s * W.a₁ + 3 * C.r) < v C.s ^ 2 := by
          have h1 : v W.a₂ < v C.s ^ 2 := ha2.trans_lt h1s2
          have h2 : v (C.s * W.a₁) < v C.s ^ 2 := by
            rw [map_mul]; exact (mul_le_of_le_one ha1).trans_lt hs2_gt_s
          have h3 : v (3 * C.r) < v C.s ^ 2 := by rw [map_mul, hv3, one_mul]; exact hs2
          exact val_add_lt v (val_sub_lt v h1 h2) h3
        have heq2' : C.s ^ 2 = (W.a₂ - C.s * W.a₁ + 3 * C.r) -
            (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) := by ring
        have hle : v C.s ^ 2 ≤ max (v (W.a₂ - C.s * W.a₁ + 3 * C.r)) 1 := by
          rw [← map_pow, heq2']; exact (v.map_sub _ _).trans (max_le_max le_rfl eq2)
        exact not_lt.mpr hle (max_lt h_other h1s2)
      have hr2_gt_r : v C.r < v C.r ^ 2 := by simpa using pow_lt_pow_succ_of_one_lt hr_gt 1
      have hr2_gt_1 : 1 < v C.r ^ 2 := hr_gt.trans hr2_gt_r
      have h_other4 : v (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ -
          2 * C.s * C.t) < v C.r ^ 2 := by
        have h1 : v W.a₄ < v C.r ^ 2 := ha4.trans_lt hr2_gt_1
        have h2 : v (C.s * W.a₃) < v C.r ^ 2 := by
          rw [map_mul]; exact (mul_le_of_le_one ha3).trans_lt (hs_lt_r.trans hr2_gt_r)
        have h3 : v (2 * C.r * W.a₂) < v C.r ^ 2 := by
          rw [map_mul, map_mul]
          calc v (2 : K) * v C.r * v W.a₂ ≤ v (2 : K) * v C.r := mul_le_of_le_one ha2
            _ ≤ 1 * v C.r := mul_le_mul' h2le le_rfl
            _ = v C.r := one_mul _
            _ < v C.r ^ 2 := hr2_gt_r
        have h4 : v ((C.t + C.r * C.s) * W.a₁) < v C.r ^ 2 := by
          rw [map_mul]
          have htrs : v (C.t + C.r * C.s) < v C.r ^ 2 := by
            refine (v.map_add _ _).trans_lt (max_lt ht_lt_r2 ?_)
            rw [map_mul, sq]
            exact mul_lt_mul_of_pos_left hs_lt_r (zero_lt_one.trans hr_gt)
          exact (mul_le_of_le_one ha1).trans_lt htrs
        have h5 : v (2 * C.s * C.t) < v C.r ^ 2 := by
          rw [map_mul]
          calc v (2 * C.s) * v C.t ≤ 1 * v C.t := mul_le_mul' h2s le_rfl
            _ = v C.t := one_mul _
            _ < v C.r ^ 2 := ht_lt_r2
        exact val_sub_lt v (val_sub_lt v (val_add_lt v (val_sub_lt v h1 h2) h3) h4) h5
      have heq4' : 3 * C.r ^ 2 = (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ +
          3 * C.r ^ 2 - 2 * C.s * C.t) - (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ -
          (C.t + C.r * C.s) * W.a₁ - 2 * C.s * C.t) := by ring
      have hle : v C.r ^ 2 ≤ max 1 (v (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ -
          (C.t + C.r * C.s) * W.a₁ - 2 * C.s * C.t)) := by
        have h3r2 : v (3 * C.r ^ 2) = v C.r ^ 2 := by rw [map_mul, hv3, one_mul, map_pow]
        rw [← h3r2, heq4']; exact (v.map_sub _ _).trans (max_le_max eq4 le_rfl)
      exact not_lt.mpr hle (max_lt hr2_gt_1 h_other4)
  have hs_le : v C.s ≤ 1 := by
    by_contra hs_gt; push Not at hs_gt
    have hs2 : v C.s < v C.s ^ 2 := by simpa using pow_lt_pow_succ_of_one_lt hs_gt 1
    have h1s2 : 1 < v C.s ^ 2 := hs_gt.trans hs2
    have h_other : v (W.a₂ - C.s * W.a₁ + 3 * C.r) < v C.s ^ 2 := by
      have h1 : v W.a₂ < v C.s ^ 2 := ha2.trans_lt h1s2
      have h2 : v (C.s * W.a₁) < v C.s ^ 2 := by
        rw [map_mul]; exact (mul_le_of_le_one ha1).trans_lt hs2
      have h3 : v (3 * C.r) < v C.s ^ 2 := by
        rw [map_mul]; exact ((mul_le_mul' h3le hr_le).trans (by simp)).trans_lt h1s2
      exact val_add_lt v (val_sub_lt v h1 h2) h3
    have heq2' : C.s ^ 2 = (W.a₂ - C.s * W.a₁ + 3 * C.r) -
        (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) := by ring
    have hle : v C.s ^ 2 ≤ max (v (W.a₂ - C.s * W.a₁ + 3 * C.r)) 1 := by
      rw [← map_pow, heq2']; exact (v.map_sub _ _).trans (max_le_max le_rfl eq2)
    exact not_lt.mpr hle (max_lt h_other h1s2)
  have ht_le : v C.t ≤ 1 := by
    by_contra ht_gt; push Not at ht_gt
    have ht2 : v C.t < v C.t ^ 2 := by simpa using pow_lt_pow_succ_of_one_lt ht_gt 1
    have h1t2 : 1 < v C.t ^ 2 := ht_gt.trans ht2
    have h_other : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
        C.r * C.t * W.a₁) < v C.t ^ 2 := by
      have h1 : v W.a₆ < v C.t ^ 2 := ha6.trans_lt h1t2
      have h2 : v (C.r * W.a₄) < v C.t ^ 2 := by
        rw [map_mul]; exact ((mul_le_mul' hr_le ha4).trans (by simp)).trans_lt h1t2
      have h3 : v (C.r ^ 2 * W.a₂) < v C.t ^ 2 := by
        rw [map_mul, map_pow]
        have hr2 : v C.r ^ 2 ≤ 1 := by rw [sq]; exact (mul_le_mul' hr_le hr_le).trans (by simp)
        exact ((mul_le_mul' hr2 ha2).trans (by simp)).trans_lt h1t2
      have h4 : v (C.r ^ 3) < v C.t ^ 2 := by
        rw [map_pow]
        have hr3 : v C.r ^ 3 ≤ 1 := by
          calc v C.r ^ 3 ≤ 1 ^ 3 := pow_le_pow_left' hr_le 3
            _ = 1 := one_pow 3
        exact hr3.trans_lt h1t2
      have h5 : v (C.t * W.a₃) < v C.t ^ 2 := by
        rw [map_mul]; exact (mul_le_of_le_one ha3).trans_lt ht2
      have h6 : v (C.r * C.t * W.a₁) < v C.t ^ 2 := by
        rw [map_mul, map_mul]
        calc v C.r * v C.t * v W.a₁ ≤ v C.r * v C.t := mul_le_of_le_one ha1
          _ ≤ 1 * v C.t := mul_le_mul' hr_le le_rfl
          _ = v C.t := one_mul _
          _ < v C.t ^ 2 := ht2
      exact val_sub_lt v (val_sub_lt v (val_add_lt v (val_add_lt v (val_add_lt v h1 h2) h3) h4) h5) h6
    have heq6' : C.t ^ 2 = (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
        C.r * C.t * W.a₁) - (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
        C.t ^ 2 - C.r * C.t * W.a₁) := by ring
    have hle : v C.t ^ 2 ≤ max (v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
        C.r * C.t * W.a₁)) 1 := by
      rw [← map_pow, heq6']; exact (v.map_sub _ _).trans (max_le_max le_rfl eq6)
    exact not_lt.mpr hle (max_lt h_other h1t2)
  exact ⟨hr_le, hs_le, ht_le⟩

/-- Over any field, `VariableChange` induces a bijection on nonsingular affine points. -/
lemma card_point_variableChange {F : Type*} [Field F] (W : WeierstrassCurve F)
    (C : VariableChange F) :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point := by
  have hns : ∀ (W : WeierstrassCurve F) (C : VariableChange F) (x y : F),
      W.toAffine.Nonsingular x y →
      (C • W).toAffine.Nonsingular
        ((↑C.u⁻¹ : F) ^ 2 * (x - C.r))
        ((↑C.u⁻¹ : F) ^ 3 * (y - C.s * (x - C.r) - C.t)) := by
    intro W C x y h
    rw [Affine.nonsingular_iff'] at h ⊢
    rcases h with ⟨heq, hder⟩
    have hu : (↑C.u⁻¹ : F) ≠ 0 := C.u⁻¹.ne_zero
    have heq' : (C • W).toAffine.Equation
        ((↑C.u⁻¹ : F) ^ 2 * (x - C.r))
        ((↑C.u⁻¹ : F) ^ 3 * (y - C.s * (x - C.r) - C.t)) := by
      rw [Affine.equation_iff] at heq ⊢
      change _ = _ at heq
      simp only [toAffine, variableChange_a₁, variableChange_a₂,
        variableChange_a₃, variableChange_a₄, variableChange_a₆]
      linear_combination (↑C.u⁻¹ : F) ^ 6 * heq
    refine ⟨heq', ?_⟩
    set x' := (↑C.u⁻¹ : F) ^ 2 * (x - C.r)
    set y' := (↑C.u⁻¹ : F) ^ 3 * (y - C.s * (x - C.r) - C.t)
    have hpx : ((C • W).toAffine.a₁ * y' - (3 * x' ^ 2 + 2 * (C • W).toAffine.a₂ * x' + (C • W).toAffine.a₄)) =
        (↑C.u⁻¹ : F) ^ 4 * ((W.toAffine.a₁ * y - (3 * x ^ 2 + 2 * W.toAffine.a₂ * x + W.toAffine.a₄)) +
          C.s * (2 * y + W.toAffine.a₁ * x + W.toAffine.a₃)) := by
      simp only [x', y', toAffine, variableChange_a₁, variableChange_a₂, variableChange_a₄]
      ring
    have hpy : (2 * y' + (C • W).toAffine.a₁ * x' + (C • W).toAffine.a₃) =
        (↑C.u⁻¹ : F) ^ 3 * (2 * y + W.toAffine.a₁ * x + W.toAffine.a₃) := by
      simp only [x', y', toAffine, variableChange_a₁, variableChange_a₃]
      ring
    rcases hder with hx | hy
    · by_cases hy0 : 2 * y + W.toAffine.a₁ * x + W.toAffine.a₃ = 0
      · left; rw [hpx, hy0, mul_zero, add_zero]; exact mul_ne_zero (pow_ne_zero 4 hu) hx
      · right; rw [hpy]; exact mul_ne_zero (pow_ne_zero 3 hu) hy0
    · right; rw [hpy]; exact mul_ne_zero (pow_ne_zero 3 hu) hy
  have hxy : ∀ (C : VariableChange F) (x y : F),
      (↑(C⁻¹).u⁻¹ : F) ^ 2 * ((↑C.u⁻¹ : F) ^ 2 * (x - C.r) - C⁻¹.r) = x ∧
      (↑(C⁻¹).u⁻¹ : F) ^ 3 * ((↑C.u⁻¹ : F) ^ 3 * (y - C.s * (x - C.r) - C.t) -
        C⁻¹.s * ((↑C.u⁻¹ : F) ^ 2 * (x - C.r) - C⁻¹.r) - C⁻¹.t) = y := by
    intro C x y
    have hu : (C.u : F) * (↑C.u⁻¹ : F) = 1 := by exact_mod_cast C.u.mul_inv
    have hu2 : ((C.u : F) * (↑C.u⁻¹ : F)) ^ 2 = 1 := by rw [hu, one_pow]
    have hu3 : ((C.u : F) * (↑C.u⁻¹ : F)) ^ 3 = 1 := by rw [hu, one_pow]
    have hci : (C⁻¹ : VariableChange F) = ⟨C.u⁻¹, -C.r * (↑C.u⁻¹ : F) ^ 2, -C.s * (↑C.u⁻¹ : F),
        (C.r * C.s - C.t) * (↑C.u⁻¹ : F) ^ 3⟩ := rfl
    rw [hci]
    simp only [inv_inv]
    constructor
    · linear_combination x * hu2
    · linear_combination y * hu3
  let fwd : W.toAffine.Point → (C • W).toAffine.Point
    | .zero => .zero
    | .some x y h => .some _ _ (hns W C x y h)
  let bwd : (C • W).toAffine.Point → W.toAffine.Point
    | .zero => .zero
    | .some x y h =>
      let h' := hns (C • W) C⁻¹ x y h
      .some _ _ (by rwa [inv_smul_smul] at h')
  refine (Nat.card_congr ⟨fwd, bwd, ?_, ?_⟩).symm
  · intro P; cases P with
    | zero => rfl
    | some x y h =>
      simp only [fwd, bwd, Affine.Point.some.injEq]
      exact hxy C x y
  · intro P; cases P with
    | zero => rfl
    | some x y h =>
      simp only [fwd, bwd, Affine.Point.some.injEq]
      have h' := hxy C⁻¹ x y
      simpa only [inv_inv] using h'

/-- Exact polynomial substitution identity for the split-multiplicative quadratic under `VariableChange`. -/
lemma splitPoly_variableChange {F : Type*} [Field F] (W : WeierstrassCurve F) (σ : VariableChange F) :
    (C (σ • W).c₄ * X ^ 2 + C ((σ • W).a₁ * (σ • W).c₄) * X -
      C (54 * (σ • W).b₆ - 3 * (σ • W).b₂ * (σ • W).b₄ + (σ • W).a₂ * (σ • W).c₄)) =
    C ((↑σ.u⁻¹ : F) ^ 6) *
      (C W.c₄ * X ^ 2 + C (W.a₁ * W.c₄) * X -
        C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)).comp (C (σ.u : F) * X + C σ.s) := by
  have hu : (σ.u : F) * (↑σ.u⁻¹ : F) = 1 := by exact_mod_cast σ.u.mul_inv
  have hcomp :
      (C W.c₄ * X ^ 2 + C (W.a₁ * W.c₄) * X -
        C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)).comp (C (σ.u : F) * X + C σ.s) =
      C (W.c₄ * (σ.u : F) ^ 2) * X ^ 2 +
      C ((W.a₁ + 2 * σ.s) * W.c₄ * (σ.u : F)) * X +
      C (W.c₄ * σ.s ^ 2 + W.a₁ * W.c₄ * σ.s - (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)) := by
    simp only [Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp,
      Polynomial.pow_comp, Polynomial.C_comp, Polynomial.X_comp]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    ring
  rw [hcomp]
  have hc0 : -(54 * (σ • W).b₆ - 3 * (σ • W).b₂ * (σ • W).b₄ + (σ • W).a₂ * (σ • W).c₄) =
      (↑σ.u⁻¹ : F) ^ 6 * (W.c₄ * σ.s ^ 2 + W.a₁ * W.c₄ * σ.s -
        (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)) := by
    have hc4 : W.c₄ = W.b₂ ^ 2 - 24 * W.b₄ := rfl
    rw [variableChange_b₆, variableChange_b₂, variableChange_b₄, variableChange_a₂, variableChange_c₄]
    linear_combination -3 * σ.r * (↑σ.u⁻¹ : F) ^ 6 * hc4
  have hc1 : (σ • W).a₁ * (σ • W).c₄ =
      (↑σ.u⁻¹ : F) ^ 6 * ((W.a₁ + 2 * σ.s) * W.c₄ * (σ.u : F)) := by
    rw [variableChange_a₁, variableChange_c₄]
    linear_combination -(↑σ.u⁻¹ : F) ^ 5 * (W.a₁ + 2 * σ.s) * W.c₄ * hu
  have hc2 : (σ • W).c₄ = (↑σ.u⁻¹ : F) ^ 6 * (W.c₄ * (σ.u : F) ^ 2) := by
    rw [variableChange_c₄]
    have hu2 : ((σ.u : F) * (↑σ.u⁻¹ : F)) ^ 2 = 1 := by rw [hu, one_pow]
    linear_combination -(↑σ.u⁻¹ : F) ^ 4 * W.c₄ * hu2
  rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← map_mul,
    ← hc2, ← hc1, ← hc0, map_neg]
  ring

/-- Over any DVR `R` with fraction field `K`, two isomorphic minimal models of an elliptic curve
have the same `localPolynomial`. -/
lemma localPolynomial_variableChange
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [W.IsElliptic] (σ : VariableChange K) :
    (σ • W).localPolynomial R = W.localPolynomial R := by
  let W₁ := W.minimal R
  let W₂ := (σ • W).minimal R
  let C₁ := (W.exists_isMinimal R).choose
  let C₂ := ((σ • W).exists_isMinimal R).choose
  let D : VariableChange K := C₂ * σ * C₁⁻¹
  have hDW : D • W₁ = W₂ := by
    show (C₂ * σ * C₁⁻¹) • (C₁ • W) = C₂ • (σ • W)
    rw [mul_smul, mul_smul, inv_smul_smul]
  have hW₁_min : IsMinimal R W₁ := inferInstance
  have hW₂_min : IsMinimal R W₂ := inferInstance
  have hW₁_ell : W₁.IsElliptic := by
    show (C₁ • W).IsElliptic; infer_instance
  have hvΔ : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) W₂.Δ =
      IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) W₁.Δ := by
    have hle1 : valuation_Δ_aux R W₂ ≤ valuation_Δ_aux R W₁ := by
      rcases le_total (valuation_Δ_aux R W₂) (valuation_Δ_aux R W₁) with h | h
      · exact h
      · have hm := @hW₁_min.val_Δ_maximal.2 D (by show IsIntegral R (D • W₁); rw [hDW]; exact inferInstance)
          (by simpa [hDW, one_smul] using h)
        simpa [hDW, one_smul] using hm
    have hle2 : valuation_Δ_aux R W₁ ≤ valuation_Δ_aux R W₂ := by
      rcases le_total (valuation_Δ_aux R W₁) (valuation_Δ_aux R W₂) with h | h
      · exact h
      · have hm := @hW₂_min.val_Δ_maximal.2 D⁻¹
          (by show IsIntegral R (D⁻¹ • W₂); rw [← hDW, inv_smul_smul]; exact inferInstance)
          (by simpa [← hDW, inv_smul_smul, one_smul] using h)
        simpa [← hDW, inv_smul_smul, one_smul] using hm
    have heq := le_antisymm hle1 hle2
    have heq' := congrArg Subtype.val heq
    simpa [valuation_Δ_aux_eq_of_isIntegral] using heq'
  have hΔ_ne : W₁.Δ ≠ 0 := W₁.isUnit_Δ.ne_zero
  have hDΔ : W₂.Δ = (↑D.u⁻¹ : K) ^ 12 * W₁.Δ := by rw [← hDW, variableChange_Δ]
  have h1 : IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (↑D.u⁻¹ : K) = 1 := by
    have hvΔ' := hvΔ
    rw [hDΔ, map_mul, map_pow] at hvΔ'
    have hvW₁_ne : IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) W₁.Δ ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr hΔ_ne
    have hpow1 : (IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (↑D.u⁻¹ : K)) ^ 12 = 1 :=
      mul_right_cancel₀ hvW₁_ne (by simpa using hvΔ')
    rcases lt_trichotomy (IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (↑D.u⁻¹ : K)) 1 with hlt | heq | hgt
    · exfalso
      have : (IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (↑D.u⁻¹ : K)) ^ 12 < 1 := by
        calc _ < 1 ^ 12 := pow_lt_pow_left₀ hlt zero_le (by decide)
          _ = 1 := one_pow 12
      exact this.ne hpow1
    · exact heq
    · exfalso
      have : 1 < (IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (↑D.u⁻¹ : K)) ^ 12 := by
        calc 1 = 1 ^ 12 := (one_pow 12).symm
          _ < _ := pow_lt_pow_left₀ hgt zero_le_one (by decide)
      exact this.ne' hpow1
  have h1u : IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (D.u : K) = 1 := by
    have h := h1; rw [Units.val_inv_eq_inv_val, map_inv₀, inv_eq_one] at h; exact h
  have hDu_val : valuation R K (D.u : K) = 1 := by
    have hall : ∀ v : IsDedekindDomain.HeightOneSpectrum R,
        v = IsDiscreteValuationRing.maximalIdeal R := fun v ↦ by
      ext1
      exact IsLocalRing.eq_maximalIdeal (v.isPrime.isMaximal v.ne_bot)
    have hmem_u : ∃ y : R, algebraMap R K y = (D.u : K) :=
      IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K (D.u : K)
        fun v ↦ by rw [hall v]; exact h1u.le
    have hmem_uinv : ∃ y : R, algebraMap R K y = (↑D.u⁻¹ : K) :=
      IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K (↑D.u⁻¹ : K)
        fun v ↦ by rw [hall v]; exact h1.le
    have hle1 : valuation R K (D.u : K) ≤ 1 :=
      (Valuation.mem_integer_iff _ _).mp ((mem_integer_iff R K _).mpr hmem_u)
    have hle2 : valuation R K (↑D.u⁻¹ : K) ≤ 1 :=
      (Valuation.mem_integer_iff _ _).mp ((mem_integer_iff R K _).mpr hmem_uinv)
    rw [Units.val_inv_eq_inv_val, map_inv₀] at hle2
    have hpos : 0 < valuation R K (D.u : K) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr D.u.ne_zero)
    have hge1 : 1 ≤ valuation R K (D.u : K) := (inv_le_one₀ hpos).mp hle2
    exact le_antisymm hle1 hge1
  have hDW_int : IsIntegral R (D • W₁) := by rw [hDW]; exact inferInstance
  have ⟨hr_le, hs_le, ht_le⟩ :=
    variableChange_integral_of_val_u_eq_one R W₁ D hDu_val
  have hlift : ∀ x : K, valuation R K x ≤ 1 → ∃ y : R, algebraMap R K y = x := fun x hx ↦
    (mem_integer_iff R K x).mp ((Valuation.mem_integer_iff _ _).mpr hx)
  obtain ⟨u₀, hu₀⟩ := hlift (D.u : K) hDu_val.le
  obtain ⟨u₀', hu₀'⟩ := hlift (↑D.u⁻¹ : K) (by rw [Units.val_inv_eq_inv_val, map_inv₀, hDu_val, inv_one])
  obtain ⟨r₀, hr₀⟩ := hlift D.r hr_le
  obtain ⟨s₀, hs₀⟩ := hlift D.s hs_le
  obtain ⟨t₀, ht₀⟩ := hlift D.t ht_le
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have hu_mul : u₀ * u₀' = 1 := hinj (by rw [map_mul, map_one, hu₀, hu₀']; exact_mod_cast D.u.mul_inv)
  have hu_mul' : u₀' * u₀ = 1 := by rw [mul_comm]; exact hu_mul
  let U₀ : Rˣ := ⟨u₀, u₀', hu_mul, hu_mul'⟩
  let D₀ : VariableChange R := ⟨U₀, r₀, s₀, t₀⟩
  have hD₀_map : D₀.map (algebraMap R K) = D := by
    ext <;> first | exact hu₀ | exact hr₀ | exact hs₀ | exact ht₀
  have hint_eq : W₂.integralModel R = D₀ • (W₁.integralModel R) := by
    have hK : (W₂.integralModel R)⁄K = (D₀ • (W₁.integralModel R))⁄K := by
      rw [baseChange_integralModel_eq, baseChange, ← map_variableChange, ← baseChange,
        baseChange_integralModel_eq, hD₀_map, hDW]
    ext
    · exact hinj (by simpa [baseChange] using congrArg WeierstrassCurve.a₁ hK)
    · exact hinj (by simpa [baseChange] using congrArg WeierstrassCurve.a₂ hK)
    · exact hinj (by simpa [baseChange] using congrArg WeierstrassCurve.a₃ hK)
    · exact hinj (by simpa [baseChange] using congrArg WeierstrassCurve.a₄ hK)
    · exact hinj (by simpa [baseChange] using congrArg WeierstrassCurve.a₆ hK)
  let Dbar : VariableChange (IsLocalRing.ResidueField R) := D₀.map (IsLocalRing.residue R)
  have hred_eq : W₂.reduction R = Dbar • (W₁.reduction R) := by
    simp only [WeierstrassCurve.reduction, hint_eq, ← map_variableChange, Dbar]
  have hgood : W₂.HasGoodReduction R ↔ W₁.HasGoodReduction R := by
    simp only [hasGoodReduction_iff, hW₁_min, hW₂_min, true_and, hvΔ]
  have hmult : W₂.HasMultiplicativeReduction R ↔ W₁.HasMultiplicativeReduction R := by
    have hvc4 : IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) W₂.c₄ =
        IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) W₁.c₄ := by
      have h2 : W₂.c₄ = (↑D.u⁻¹ : K) ^ 4 * W₁.c₄ := by rw [← hDW, variableChange_c₄]
      rw [h2, map_mul, map_pow, h1, one_pow, one_mul]
    simp only [hasMultiplicativeReduction_iff, hW₁_min, hW₂_min, true_and, hvΔ, hvc4]
  have hsplit : W₂.HasSplitMultiplicativeReduction R ↔ W₁.HasSplitMultiplicativeReduction R := by
    have hsp_iff :
        (Polynomial.map (algebraMap R (IsLocalRing.ResidueField R))
          (C (W₂.integralModel R).c₄ * X ^ 2 +
            C ((W₂.integralModel R).a₁ * (W₂.integralModel R).c₄) * X -
            C (54 * (W₂.integralModel R).b₆ - 3 * (W₂.integralModel R).b₂ * (W₂.integralModel R).b₄ +
              (W₂.integralModel R).a₂ * (W₂.integralModel R).c₄))).Splits ↔
        (Polynomial.map (algebraMap R (IsLocalRing.ResidueField R))
          (C (W₁.integralModel R).c₄ * X ^ 2 +
            C ((W₁.integralModel R).a₁ * (W₁.integralModel R).c₄) * X -
            C (54 * (W₁.integralModel R).b₆ - 3 * (W₁.integralModel R).b₂ * (W₁.integralModel R).b₄ +
              (W₁.integralModel R).a₂ * (W₁.integralModel R).c₄))).Splits := by
      have hmap : ∀ (W' : WeierstrassCurve K) [IsMinimal R W'],
          Polynomial.map (algebraMap R (IsLocalRing.ResidueField R))
            (C (W'.integralModel R).c₄ * X ^ 2 + C ((W'.integralModel R).a₁ * (W'.integralModel R).c₄) * X -
              C (54 * (W'.integralModel R).b₆ - 3 * (W'.integralModel R).b₂ * (W'.integralModel R).b₄ +
                (W'.integralModel R).a₂ * (W'.integralModel R).c₄)) =
          C (W'.reduction R).c₄ * X ^ 2 +
          C ((W'.reduction R).a₁ * (W'.reduction R).c₄) * X -
          C (54 * (W'.reduction R).b₆ -
            3 * (W'.reduction R).b₂ * (W'.reduction R).b₄ +
            (W'.reduction R).a₂ * (W'.reduction R).c₄) := by
        intro W' _
        change Polynomial.map (IsLocalRing.residue R) _ = _
        simp [WeierstrassCurve.reduction, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
          Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, map_ofNat]
      rw [hmap W₂, hmap W₁, hred_eq, splitPoly_variableChange (W₁.reduction R) Dbar]
      have hcu : ((↑Dbar.u⁻¹ : IsLocalRing.ResidueField R) ^ 6) ≠ 0 := pow_ne_zero 6 Dbar.u⁻¹.ne_zero
      have hdu : (Dbar.u : IsLocalRing.ResidueField R) ≠ 0 := Dbar.u.ne_zero
      have hdeg : ∀ (a b : IsLocalRing.ResidueField R), (C a * X + C b).degree ≤ 1 := fun a b ↦ by
        refine (degree_add_le _ _).trans (max_le ?_ (degree_C_le.trans (by decide)))
        refine (degree_mul_le _ _).trans ?_
        have h1 : (C a).degree ≤ 0 := degree_C_le
        have h2 : (X : (IsLocalRing.ResidueField R)[X]).degree ≤ 1 := by simp
        exact (add_le_add h1 h2).trans (by simp)
      have hlin : ∀ (p : (IsLocalRing.ResidueField R)[X]) (a b : IsLocalRing.ResidueField R),
          a ≠ 0 → (Splits (p.comp (C a * X + C b)) ↔ Splits p) := by
        intro p a b ha
        constructor
        · intro hsp
          have hcomp : (p.comp (C a * X + C b)).comp (C a⁻¹ * X + C (-a⁻¹ * b)) = p := by
            rw [Polynomial.comp_assoc]
            have : (C a * X + C b).comp (C a⁻¹ * X + C (-a⁻¹ * b)) = X := by
              simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
              rw [mul_add, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul,
                ← map_mul, show a * (-a⁻¹ * b) = -b by field_simp [ha], map_neg, add_assoc,
                neg_add_cancel, add_zero]
            rw [this, Polynomial.comp_X]
          rw [← hcomp]
          exact hsp.comp_of_degree_le_one (hdeg _ _)
        · intro hsp
          exact hsp.comp_of_degree_le_one (hdeg _ _)
      have hcmul : ∀ (p : (IsLocalRing.ResidueField R)[X]) (c : IsLocalRing.ResidueField R),
          c ≠ 0 → (Splits (C c * p) ↔ Splits p) := fun p c hc ↦ by
        constructor
        · intro h
          have h1 : p = C c⁻¹ * (C c * p) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
          rw [h1]
          exact Splits.mul (Splits.C _) h
        · intro h
          exact Splits.mul (Splits.C _) h
      rw [hcmul _ _ hcu, hlin _ _ _ hdu]
    constructor
    · intro h
      have := hmult.mp h.toHasMultiplicativeReduction
      exact ⟨hsp_iff.mp h.splitMultiplicativeReduction⟩
    · intro h
      have := hmult.mpr h.toHasMultiplicativeReduction
      exact ⟨hsp_iff.mpr h.splitMultiplicativeReduction⟩
  have hcard : Nat.card (W₂.reduction R).toAffine.Point = Nat.card (W₁.reduction R).toAffine.Point := by
    rw [hred_eq]; exact card_point_variableChange (W₁.reduction R) Dbar
  classical
  unfold WeierstrassCurve.localPolynomial
  by_cases hg1 : W₁.HasGoodReduction R
  · rw [if_pos (hgood.mpr hg1), if_pos hg1, hcard]
  · rw [if_neg (mt hgood.mp hg1), if_neg hg1]
    by_cases hs1 : W₁.HasSplitMultiplicativeReduction R
    · rw [if_pos (hsplit.mpr hs1), if_pos hs1]
    · rw [if_neg (mt hsplit.mp hs1), if_neg hs1]
      by_cases hm1 : W₁.HasMultiplicativeReduction R
      · rw [if_pos (hmult.mpr hm1), if_pos hm1]
      · rw [if_neg (mt hmult.mp hm1), if_neg hm1]

/-- Over any number field `K`, `WeierstrassCurve.LFunction` is invariant under `VariableChange K`. -/
theorem LFunction_variableChange {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] (C : VariableChange K) :
    (C • W).LFunction = W.LFunction := by
  unfold WeierstrassCurve.LFunction
  congr 1
  funext p
  unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
  have hbc : (C • W).baseChange (p.adicCompletion K) =
      C.map (algebraMap K (p.adicCompletion K)) • W.baseChange (p.adicCompletion K) := by
    simp only [baseChange, ← map_variableChange]
  have : (W.baseChange (p.adicCompletion K)).IsElliptic := by
    rw [isElliptic_iff, baseChange, map_Δ]
    exact W.isUnit_Δ.map _
  rw [hbc, localPolynomial_variableChange]

end LFunctionInvariance


end Helpers

lemma short_isElliptic {A B : ℤ} (hAB : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    (⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : WeierstrassCurve.Affine ℚ).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  have hΔ : (⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : WeierstrassCurve ℚ).Δ =
      -16 * (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) := by
    simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [hΔ]
  have hq : 4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2 ≠ 0 := by exact_mod_cast hAB
  exact mul_ne_zero (by norm_num) hq

lemma exists_reduced_short_model (A B : ℤ) (hAB : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    ∃ A' B' : ℤ, 4 * A' ^ 3 + 27 * B' ^ 2 ≠ 0 ∧
      (∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 4 ∣ A' ∧ (p : ℤ) ^ 6 ∣ B')) ∧
      (⟨0, 0, 0, (A' : ℚ), (B' : ℚ)⟩ : WeierstrassCurve.Affine ℚ).LFunction =
        (⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : WeierstrassCurve.Affine ℚ).LFunction := by
  classical
  suffices ∀ D : ℕ, ∀ A B : ℤ, (4 * A ^ 3 + 27 * B ^ 2).natAbs = D →
      4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
      ∃ A' B' : ℤ, 4 * A' ^ 3 + 27 * B' ^ 2 ≠ 0 ∧
        (∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 4 ∣ A' ∧ (p : ℤ) ^ 6 ∣ B')) ∧
        (⟨0, 0, 0, (A' : ℚ), (B' : ℚ)⟩ : WeierstrassCurve.Affine ℚ).LFunction =
          (⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : WeierstrassCurve.Affine ℚ).LFunction by
    exact this _ A B rfl hAB
  intro D
  induction D using Nat.strongRecOn with
  | ind D ih =>
    intro A B hD hne
    by_cases hred : ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B)
    · exact ⟨A, B, hne, hred, rfl⟩
    push Not at hred
    obtain ⟨p, hp, ⟨A₁, hA₁⟩, ⟨B₁, hB₁⟩⟩ := hred
    have hΔ_fac : 4 * A ^ 3 + 27 * B ^ 2 = (p : ℤ) ^ 12 * (4 * A₁ ^ 3 + 27 * B₁ ^ 2) := by
      rw [hA₁, hB₁]; ring
    have hne₁ : 4 * A₁ ^ 3 + 27 * B₁ ^ 2 ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hΔ_fac; exact hne hΔ_fac
    have hD_pos : 0 < (4 * A₁ ^ 3 + 27 * B₁ ^ 2).natAbs := Int.natAbs_pos.mpr hne₁
    have hlt : (4 * A₁ ^ 3 + 27 * B₁ ^ 2).natAbs < D := by
      rw [← hD, hΔ_fac, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      have hp12 : 1 < p ^ 12 := one_lt_pow₀ hp.one_lt (by decide)
      nlinarith
    obtain ⟨A', B', hne', hred', hL'⟩ := ih _ hlt A₁ B₁ rfl hne₁
    have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    let C : WeierstrassCurve.VariableChange ℚ := ⟨Units.mk0 (p : ℚ) hpq, 0, 0, 0⟩
    have hscale : C • (⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : WeierstrassCurve ℚ) =
        ⟨0, 0, 0, (A₁ : ℚ), (B₁ : ℚ)⟩ := by
      have hAq : (A : ℚ) = (p : ℚ) ^ 4 * (A₁ : ℚ) := by exact_mod_cast hA₁
      have hBq : (B : ℚ) = (p : ℚ) ^ 6 * (B₁ : ℚ) := by exact_mod_cast hB₁
      ext
      · simp [WeierstrassCurve.variableChange_a₁, C]
      · simp [WeierstrassCurve.variableChange_a₂, C]
      · simp [WeierstrassCurve.variableChange_a₃, C]
      · simp only [WeierstrassCurve.variableChange_a₄, C, hAq, Units.val_inv_eq_inv_val,
          Units.val_mk0, mul_zero, sub_zero, add_zero, zero_pow (by decide : 2 ≠ 0)]
        field_simp [hpq]
      · simp only [WeierstrassCurve.variableChange_a₆, C, hBq, Units.val_inv_eq_inv_val,
          Units.val_mk0, mul_zero, sub_zero, add_zero, zero_pow (by decide : 2 ≠ 0),
          zero_pow (by decide : 3 ≠ 0)]
        field_simp [hpq]
        ring
    have hEll : (⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : WeierstrassCurve.Affine ℚ).IsElliptic :=
      short_isElliptic hne
    have hLstep : (⟨0, 0, 0, (A₁ : ℚ), (B₁ : ℚ)⟩ : WeierstrassCurve.Affine ℚ).LFunction =
        (⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : WeierstrassCurve.Affine ℚ).LFunction := by
      rw [← hscale]
      exact LFunctionInvariance.LFunction_variableChange _ C
    exact ⟨A', B', hne', hred', hL'.trans hLstep⟩

lemma seq_eq_of_recurrence {u v : ℕ → ℂ} {a c : ℂ}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1)
    (hu : ∀ k : ℕ, u (k + 2) = a * u (k + 1) - c * u k)
    (hv : ∀ k : ℕ, v (k + 2) = a * v (k + 1) - c * v k) :
    ∀ k : ℕ, u k = v k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => exact h0
    | 1 => exact h1
    | k + 2 =>
      rw [hu k, hv k, ih (k + 1) (by omega), ih k (by omega)]

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2.H2 := by
  intro hrec hmod A B hAB
  obtain ⟨A', B', hAB', hred', hLeq⟩ := exists_reduced_short_model A B hAB
  obtain ⟨N, hN, f, hf1, hfmul, hfp⟩ := hmod A' B' hAB' hred'
  refine ⟨N, hN, f, hf1, hfmul, ?_⟩
  intro p hp k hk
  let E' : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A' : ℚ), (B' : ℚ)⟩
  have hL1 : E'.LFunction 1 = 1 :=
    (OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2.isMultiplicative_LFunction E').map_one
  obtain ⟨hp1, hpfrec⟩ := hfp p hp
  have hErec := hrec A' B' hAB' hred' p hp
  let c : ℤ :=
    if ∃ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
        Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = p ∧
        ((E'.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
          (v.adicCompletionIntegers ℚ)
    then (p : ℤ) else 0
  have heq : ∀ j : ℕ,
      (UpperHalfPlane.qExpansion 1 f).coeff (p ^ j) = (E'.LFunction (p ^ j) : ℂ) := by
    refine seq_eq_of_recurrence (a := (E'.LFunction p : ℂ)) (c := (c : ℂ)) ?_ ?_ ?_ ?_
    · simp [hf1, hL1]
    · simpa using hp1
    · intro j; rw [← hp1]; exact hpfrec j
    · intro j
      have hEj : E'.LFunction (p ^ (j + 2)) =
          E'.LFunction p * E'.LFunction (p ^ (j + 1)) - c * E'.LFunction (p ^ j) := hErec j
      exact_mod_cast hEj
  rw [heq k]
  exact congrArg (fun g : ArithmeticFunction ℤ ↦ (g (p ^ k) : ℂ)) hLeq

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R2
