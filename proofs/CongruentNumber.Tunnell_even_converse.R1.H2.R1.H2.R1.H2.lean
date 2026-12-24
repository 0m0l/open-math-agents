import OMAReductions.R_CongruentNumber_Tunnell_even_converse_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L13-L2065 (via LTS Wiki)

namespace MordellWeilTwoTorsion

open WeierstrassCurve WeierstrassCurve.Affine

/- ### Section 1: Elementary rational and `p`-adic arithmetic helpers -/

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L19 (via LTS Wiki)
private lemma rat_eq_div_natAbs {q : ℚ} {N M : ℤ} (hM : M ≠ 0) (hq : q = (N : ℚ) / (M : ℚ)) :
    N.natAbs = Nat.gcd N.natAbs M.natAbs * q.num.natAbs ∧
    M.natAbs = Nat.gcd N.natAbs M.natAbs * q.den := by
  have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hMQ : (M : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hM
  have hcrossQ : (q.num : ℚ) * (M : ℚ) = (N : ℚ) * (q.den : ℚ) := by
    have h1 : (q.num : ℚ) / (q.den : ℚ) = (N : ℚ) / (M : ℚ) := by
      rw [q.num_div_den, hq]
    exact (div_eq_div_iff hden hMQ).mp h1
  have hcrossZ : q.num * M = N * (q.den : ℤ) := by
    exact_mod_cast hcrossQ
  have hcrossN : q.num.natAbs * M.natAbs = N.natAbs * q.den := by
    have h := congrArg Int.natAbs hcrossZ
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h
  have hdvd : q.den ∣ M.natAbs := by
    have h1 : q.den ∣ q.num.natAbs * M.natAbs := ⟨N.natAbs, by rw [hcrossN, mul_comm]⟩
    exact q.reduced.symm.dvd_of_dvd_mul_left h1
  obtain ⟨g, hg⟩ := hdvd
  have hN : N.natAbs = q.num.natAbs * g := by
    have h1 : q.num.natAbs * (q.den * g) = N.natAbs * q.den := by rw [← hg, hcrossN]
    have h2 : (q.num.natAbs * g) * q.den = N.natAbs * q.den := by rw [← h1]; ring
    exact (Nat.mul_right_cancel q.pos h2).symm
  have hgcd : Nat.gcd N.natAbs M.natAbs = g := by
    rw [hN, hg, mul_comm q.num.natAbs g, mul_comm q.den g, Nat.gcd_mul_left, q.reduced.gcd_eq_one, mul_one]
  rw [hgcd]
  exact ⟨by rw [hN, mul_comm], by rw [hg, mul_comm]⟩

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L46 (via LTS Wiki)
private lemma rat_num_den_le_of_eq_div {q : ℚ} {N M : ℤ} (hM : M ≠ 0)
    (hq : q = (N : ℚ) / (M : ℚ)) :
    q.num.natAbs ≤ N.natAbs ∧ q.den ≤ M.natAbs := by
  obtain ⟨hN, hM_eq⟩ := rat_eq_div_natAbs hM hq
  have hg_pos : 0 < Nat.gcd N.natAbs M.natAbs :=
    Nat.gcd_pos_of_pos_right N.natAbs (Int.natAbs_pos.mpr hM)
  exact ⟨by rw [hN]; exact Nat.le_mul_of_pos_left _ hg_pos,
    by rw [hM_eq]; exact Nat.le_mul_of_pos_left _ hg_pos⟩

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L55 (via LTS Wiki)
private lemma rat_sq_eq_int_exists {r : ℚ} {k : ℤ} (hr : r ^ 2 = (k : ℚ)) :
    ∃ s : ℤ, (s : ℚ) = r ∧ s ^ 2 = k := by
  have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have h1 : (r.num : ℚ) ^ 2 = (k : ℚ) * (r.den : ℚ) ^ 2 := by
    have h2 : ((r.num : ℚ) / (r.den : ℚ)) ^ 2 = (k : ℚ) := by rw [r.num_div_den, hr]
    rw [div_pow] at h2
    exact (div_eq_iff (pow_ne_zero 2 hden)).mp h2
  have hZ : r.num ^ 2 = k * (r.den : ℤ) ^ 2 := by exact_mod_cast h1
  have hN : r.num.natAbs ^ 2 = k.natAbs * r.den ^ 2 := by
    have h := congrArg Int.natAbs hZ
    simpa only [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast] using h
  have hdvd : r.den ∣ r.num.natAbs ^ 2 :=
    ⟨k.natAbs * r.den, by rw [hN]; ring⟩
  have hcop : Nat.Coprime r.den (r.num.natAbs ^ 2) := r.reduced.symm.pow_right 2
  have hden1 : r.den = 1 := Nat.dvd_one.mp (hcop.dvd_of_dvd_mul_left (by rwa [mul_one]))
  refine ⟨r.num, ?_, ?_⟩
  · have h := r.num_div_den
    rw [hden1, Nat.cast_one, div_one] at h
    exact h
  · rw [hden1] at hZ
    simpa using hZ

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L77 (via LTS Wiki)
private lemma exists_sq_of_even_padicValNat {n : ℕ} (hn : n ≠ 0)
    (heven : ∀ p : ℕ, p.Prime → 2 ∣ padicValNat p n) :
    ∃ k : ℕ, n = k ^ 2 := by
  refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
  calc n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
          simpa only [Finsupp.prod, Nat.support_factorization] using
            (Nat.prod_factorization_pow_eq_self hn).symm
    _ = ∏ p ∈ n.primeFactors, (p ^ (n.factorization p / 2)) ^ 2 := by
          refine Finset.prod_congr rfl fun p hp => ?_
          have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
          rw [← pow_mul, Nat.factorization_def n hpp]
          obtain ⟨m, hm⟩ := heven p hpp
          rw [hm]
          congr 1
          omega
    _ = (∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)) ^ 2 :=
          Finset.prod_pow _ _ _

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L95 (via LTS Wiki)
private lemma rat_padicVal_even_imp {p : ℕ} (hp : p.Prime) {q : ℚ}
    (heven : (2 : ℤ) ∣ padicValRat p q) :
    2 ∣ padicValNat p q.num.natAbs := by
  have hval : padicValRat p q = (padicValNat p q.num.natAbs : ℤ) - (padicValNat p q.den : ℤ) := rfl
  by_cases hpd : p ∣ q.num.natAbs
  · have hnd : ¬ p ∣ q.den := fun h =>
      hp.not_dvd_one (q.reduced.gcd_eq_one ▸ Nat.dvd_gcd hpd h)
    rw [padicValNat.eq_zero_of_not_dvd hnd, Nat.cast_zero, sub_zero] at hval
    rw [hval] at heven
    exact Int.ofNat_dvd.mp heven
  · rw [padicValNat.eq_zero_of_not_dvd hpd]
    exact dvd_zero 2

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L108 (via LTS Wiki)
private lemma natAbs_ofNat_int (n : ℕ) : (OfNat.ofNat n : ℤ).natAbs = n := rfl

/- ### Section 2: Curves `y² = x³ + A x² + B x` and Vieta relations -/

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L112 (via LTS Wiki)
private abbrev Ecurve (A B : ℤ) : WeierstrassCurve.Affine ℚ :=
  ⟨0, (A : ℚ), 0, (B : ℚ), 0⟩

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L115 (via LTS Wiki)
private lemma Ecurve_equation_iff (A B : ℤ) (x y : ℚ) :
    (Ecurve A B).Equation x y ↔ y ^ 2 = x ^ 3 + (A : ℚ) * x ^ 2 + (B : ℚ) * x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L120 (via LTS Wiki)
private lemma Ecurve_negY (A B : ℤ) (x y : ℚ) : (Ecurve A B).negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY]

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L123 (via LTS Wiki)
private lemma Ecurve_addX (A B : ℤ) (x₁ x₂ ℓ : ℚ) :
    (Ecurve A B).addX x₁ x₂ ℓ = ℓ ^ 2 - (A : ℚ) - x₁ - x₂ := by
  simp [WeierstrassCurve.Affine.addX]

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L127 (via LTS Wiki)
private lemma Ecurve_addY (A B : ℤ) (x₁ x₂ y₁ ℓ : ℚ) :
    (Ecurve A B).addY x₁ x₂ y₁ ℓ = -(ℓ * ((Ecurve A B).addX x₁ x₂ ℓ - x₁) + y₁) := by
  rw [WeierstrassCurve.Affine.addY, Ecurve_negY, WeierstrassCurve.Affine.negAddY]

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L131 (via LTS Wiki)
private lemma Ecurve_nonsingular_of_eq {A B : ℤ} (hB : B ≠ 0) (hD : A ^ 2 - 4 * B ≠ 0)
    {x y : ℚ} (heq : y ^ 2 = x ^ 3 + (A : ℚ) * x ^ 2 + (B : ℚ) * x) :
    (Ecurve A B).Nonsingular x y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', Ecurve_equation_iff]
  refine ⟨heq, ?_⟩
  by_cases hy : y = 0
  · left
    simp only [zero_mul, zero_sub, neg_ne_zero]
    intro hder
    have hBQ : (B : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hB
    have hDQ : (A : ℚ) ^ 2 - 4 * (B : ℚ) ≠ 0 := by exact_mod_cast hD
    rw [hy, zero_pow (by norm_num)] at heq
    have hx0 : x * (x ^ 2 + (A : ℚ) * x + (B : ℚ)) = 0 := by linear_combination -heq
    rcases mul_eq_zero.mp hx0 with rfl | hq
    · exact hBQ (by linear_combination hder)
    · have h4 : (A : ℚ) * x + 2 * (B : ℚ) = 0 := by linear_combination 3 * hq - hder
      have h5 : x ^ 2 - (B : ℚ) = 0 := by linear_combination hder - 2 * hq
      have h6 : (B : ℚ) * ((A : ℚ) ^ 2 - 4 * (B : ℚ)) = 0 := by
        linear_combination ((A : ℚ) * x - 2 * (B : ℚ)) * h4 - (A : ℚ) ^ 2 * h5
      exact mul_ne_zero hBQ hDQ h6
  · right
    simp only [zero_mul, add_zero]
    exact mul_ne_zero two_ne_zero hy

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L155 (via LTS Wiki)
private lemma Ecurve_point_eq {A B : ℤ} {x y : ℚ} (h : (Ecurve A B).Nonsingular x y) :
    y ^ 2 = x ^ 3 + (A : ℚ) * x ^ 2 + (B : ℚ) * x :=
  (Ecurve_equation_iff A B x y).mp h.1

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L159 (via LTS Wiki)
private def pointT (A B : ℤ) (hB : B ≠ 0) (hD : A ^ 2 - 4 * B ≠ 0) : (Ecurve A B).Point :=
  Point.some 0 0 (Ecurve_nonsingular_of_eq hB hD (by ring))

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L162 (via LTS Wiki)
private lemma neg_pointT (A B : ℤ) (hB : B ≠ 0) (hD : A ^ 2 - 4 * B ≠ 0) :
    -(pointT A B hB hD) = pointT A B hB hD := by
  simp [pointT]

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L166 (via LTS Wiki)
private lemma add_pointT_some {A B : ℤ} (hB : B ≠ 0) (hD : A ^ 2 - 4 * B ≠ 0)
    {x y : ℚ} (h : (Ecurve A B).Nonsingular x y) (hx : x ≠ 0) :
    Point.some x y h + pointT A B hB hD =
      Point.some ((B : ℚ) / x) (-(B : ℚ) * y / x ^ 2)
        (Ecurve_nonsingular_of_eq hB hD (by
          have heq := Ecurve_point_eq h
          apply mul_left_cancel₀ (pow_ne_zero 4 hx)
          have hL : x ^ 4 * ((-(B : ℚ) * y / x ^ 2) ^ 2) = (B : ℚ) ^ 2 * y ^ 2 := by
            field_simp [hx]; try ring
          have hR : x ^ 4 * (((B : ℚ) / x) ^ 3 + (A : ℚ) * ((B : ℚ) / x) ^ 2 +
              (B : ℚ) * ((B : ℚ) / x)) =
              (B : ℚ) ^ 2 * (x ^ 3 + (A : ℚ) * x ^ 2 + (B : ℚ) * x) := by
            field_simp [hx]; try ring
          rw [hL, hR]
          linear_combination (B : ℚ) ^ 2 * heq)) := by
  have heq := Ecurve_point_eq h
  unfold pointT
  rw [Point.add_of_X_ne hx]
  simp only [Point.some.injEq]
  have hsl : (Ecurve A B).slope x 0 y 0 = y / x := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx, sub_zero, sub_zero]
  rw [hsl, Ecurve_addY, Ecurve_addX]
  constructor
  · apply mul_left_cancel₀ (pow_ne_zero 2 hx)
    have hL : x ^ 2 * ((y / x) ^ 2 - (A : ℚ) - x - 0) = y ^ 2 - (A : ℚ) * x ^ 2 - x ^ 3 := by
      field_simp [hx]; try ring
    have hR : x ^ 2 * ((B : ℚ) / x) = (B : ℚ) * x := by
      rw [pow_two, mul_assoc, mul_div_cancel₀ _ hx, mul_comm]
    rw [hL, hR]
    linear_combination heq
  · apply mul_left_cancel₀ (pow_ne_zero 3 hx)
    have hL : x ^ 3 * -(y / x * ((y / x) ^ 2 - (A : ℚ) - x - 0 - x) + y) =
        -(y * (y ^ 2 - (A : ℚ) * x ^ 2 - 2 * x ^ 3) + y * x ^ 3) := by
      field_simp [hx]; try ring
    have hR : x ^ 3 * (-(B : ℚ) * y / x ^ 2) = -(B : ℚ) * y * x := by
      field_simp [hx]; try ring
    rw [hL, hR]
    linear_combination -y * heq

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L205 (via LTS Wiki)
private lemma vieta_relations {A B : ℤ} {x₁ y₁ x₂ y₂ : ℚ}
    (h₁ : y₁ ^ 2 = x₁ ^ 3 + (A : ℚ) * x₁ ^ 2 + (B : ℚ) * x₁)
    (h₂ : y₂ ^ 2 = x₂ ^ 3 + (A : ℚ) * x₂ ^ 2 + (B : ℚ) * x₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (Ecurve A B).negY x₂ y₂)) :
    let ℓ := (Ecurve A B).slope x₁ x₂ y₁ y₂
    let c := y₁ - ℓ * x₁
    let x₃ := (Ecurve A B).addX x₁ x₂ ℓ
    x₁ + x₂ + x₃ = ℓ ^ 2 - (A : ℚ) ∧
    x₁ * x₂ + x₂ * x₃ + x₃ * x₁ = (B : ℚ) - 2 * ℓ * c ∧
    x₁ * x₂ * x₃ = c ^ 2 ∧
    y₂ = ℓ * x₂ + c := by
  intro ℓ c x₃
  have hx₃ : x₃ = ℓ ^ 2 - (A : ℚ) - x₁ - x₂ := Ecurve_addX A B x₁ x₂ ℓ
  refine ⟨by rw [hx₃]; ring, ?_⟩
  by_cases hx : x₁ = x₂
  · subst hx
    have hny : y₁ ≠ -y₂ := by
      rw [Ecurve_negY] at hxy
      exact fun h => hxy ⟨rfl, h⟩
    have hy12 : y₁ = y₂ := by
      have hsq : (y₁ - y₂) * (y₁ + y₂) = 0 := by linear_combination h₁ - h₂
      rcases mul_eq_zero.mp hsq with h | h
      · linarith
      · exfalso; exact hny (by linarith)
    subst hy12
    have h2y : 2 * y₁ ≠ 0 := fun h => hny (by linarith)
    have hy1 : y₁ ≠ 0 := fun h => h2y (by rw [h, mul_zero])
    have hℓ : ℓ = (3 * x₁ ^ 2 + 2 * (A : ℚ) * x₁ + (B : ℚ)) / (2 * y₁) := by
      dsimp only [ℓ]
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl (by rw [Ecurve_negY]; exact hny)]
      simp only [Ecurve, Ecurve_negY, zero_mul, sub_zero, sub_neg_eq_add]
      rw [← two_mul]
    refine ⟨?_, ?_, by dsimp only [c]; ring⟩
    · rw [hx₃]; dsimp only [c]; rw [hℓ]; field_simp [h2y, hy1]; try ring
    · apply mul_left_cancel₀ (pow_ne_zero 2 h2y)
      have hL : (2 * y₁) ^ 2 * (x₁ * x₁ * x₃) =
          x₁ * x₁ * ((3 * x₁ ^ 2 + 2 * (A : ℚ) * x₁ + (B : ℚ)) ^ 2 -
            4 * y₁ ^ 2 * ((A : ℚ) + 2 * x₁)) := by
        rw [hx₃, hℓ]; field_simp [h2y, hy1]; try ring
      have hR : (2 * y₁) ^ 2 * (c ^ 2) =
          (2 * y₁ ^ 2 - x₁ * (3 * x₁ ^ 2 + 2 * (A : ℚ) * x₁ + (B : ℚ))) ^ 2 := by
        dsimp only [c]; rw [hℓ]; field_simp [h2y, hy1]; try ring
      rw [hL, hR]
      linear_combination -4 * y₁ ^ 2 * h₁
  · have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    have hℓ : ℓ = (y₁ - y₂) / (x₁ - x₂) := WeierstrassCurve.Affine.slope_of_X_ne hx
    refine ⟨?_, ?_, ?_⟩
    · apply mul_left_cancel₀ (pow_ne_zero 2 hsub)
      have hL : (x₁ - x₂) ^ 2 * (x₁ * x₂ + x₂ * x₃ + x₃ * x₁) =
          x₁ * x₂ * (x₁ - x₂) ^ 2 +
          (x₁ + x₂) * ((y₁ - y₂) ^ 2 - ((A : ℚ) + x₁ + x₂) * (x₁ - x₂) ^ 2) := by
        rw [hx₃, hℓ]; field_simp [hsub]; try ring
      have hR : (x₁ - x₂) ^ 2 * ((B : ℚ) - 2 * ℓ * c) =
          (B : ℚ) * (x₁ - x₂) ^ 2 - 2 * (y₁ - y₂) * (y₁ * (x₁ - x₂) - (y₁ - y₂) * x₁) := by
        dsimp only [c]; rw [hℓ]; field_simp [hsub]; try ring
      rw [hL, hR]
      linear_combination (x₁ - x₂) * h₁ - (x₁ - x₂) * h₂
    · apply mul_left_cancel₀ (pow_ne_zero 2 hsub)
      have hL : (x₁ - x₂) ^ 2 * (x₁ * x₂ * x₃) =
          x₁ * x₂ * ((y₁ - y₂) ^ 2 - ((A : ℚ) + x₁ + x₂) * (x₁ - x₂) ^ 2) := by
        rw [hx₃, hℓ]; field_simp [hsub]; try ring
      have hR : (x₁ - x₂) ^ 2 * (c ^ 2) = (y₁ * (x₁ - x₂) - (y₁ - y₂) * x₁) ^ 2 := by
        dsimp only [c]; rw [hℓ]; field_simp [hsub]; try ring
      rw [hL, hR]
      linear_combination x₂ * (x₁ - x₂) * h₁ - x₁ * (x₁ - x₂) * h₂
    · dsimp only [c]; rw [hℓ]; field_simp [hsub]; try ring

/- ### Section 3: Explicit 2-isogeny, scaling isomorphism, and dual isogeny -/

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L274 (via LTS Wiki)
private lemma iso_point_eq {A B : ℤ} {x y : ℚ} (hx : x ≠ 0)
    (heq : y ^ 2 = x ^ 3 + (A : ℚ) * x ^ 2 + (B : ℚ) * x) :
    (y * (x ^ 2 - (B : ℚ)) / x ^ 2) ^ 2 =
      (y ^ 2 / x ^ 2) ^ 3 + ((-2 * A : ℤ) : ℚ) * (y ^ 2 / x ^ 2) ^ 2 +
        ((A ^ 2 - 4 * B : ℤ) : ℚ) * (y ^ 2 / x ^ 2) := by
  push_cast
  have hX : y ^ 2 / x ^ 2 = x + (A : ℚ) + (B : ℚ) / x := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hx)
    have hL : x ^ 2 * (y ^ 2 / x ^ 2) = y ^ 2 := mul_div_cancel₀ _ (pow_ne_zero 2 hx)
    have hR : x ^ 2 * (x + (A : ℚ) + (B : ℚ) / x) =
        x ^ 3 + (A : ℚ) * x ^ 2 + (B : ℚ) * x := by field_simp [hx]; try ring
    rw [hL, hR]; exact heq
  rw [hX]
  apply mul_left_cancel₀ (pow_ne_zero 4 hx)
  have hL : x ^ 4 * (y * (x ^ 2 - (B : ℚ)) / x ^ 2) ^ 2 = y ^ 2 * (x ^ 2 - (B : ℚ)) ^ 2 := by
    field_simp [hx]; try ring
  have hR : x ^ 4 * ((x + (A : ℚ) + (B : ℚ) / x) ^ 3 +
      (-2 * (A : ℚ)) * (x + (A : ℚ) + (B : ℚ) / x) ^ 2 +
      ((A : ℚ) ^ 2 - 4 * (B : ℚ)) * (x + (A : ℚ) + (B : ℚ) / x)) =
      (x ^ 3 + (A : ℚ) * x ^ 2 + (B : ℚ) * x) * (x ^ 2 - (B : ℚ)) ^ 2 := by
    field_simp [hx]; try ring
  rw [hL, hR]
  linear_combination (x ^ 2 - (B : ℚ)) ^ 2 * heq

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L298 (via LTS Wiki)
private def isoFun (A B : ℤ) (hB : B ≠ 0) (hD : A ^ 2 - 4 * B ≠ 0) :
    (Ecurve A B).Point → (Ecurve (-2 * A) (A ^ 2 - 4 * B)).Point
  | 0 => 0
  | Point.some x y h =>
    if hx : x = 0 then 0
    else Point.some (y ^ 2 / x ^ 2) (y * (x ^ 2 - (B : ℚ)) / x ^ 2)
      (Ecurve_nonsingular_of_eq hD
        (by rw [show (-2 * A) ^ 2 - 4 * (A ^ 2 - 4 * B) = 16 * B by ring]
            exact mul_ne_zero (by norm_num) hB)
        (iso_point_eq hx (Ecurve_point_eq h)))

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L309 (via LTS Wiki)
private lemma isoFun_neg {A B : ℤ} (hB : B ≠ 0) (hD : A ^ 2 - 4 * B ≠ 0)
    (P : (Ecurve A B).Point) :
    isoFun A B hB hD (-P) = -isoFun A B hB hD P := by
  cases P with
  | zero => rfl
  | some x y h =>
    by_cases hx : x = 0
    · simp [isoFun, hx]
    · simp only [Point.neg_some, isoFun, dif_neg hx, Ecurve_negY, Point.some.injEq]
      constructor <;> ring

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L320 (via LTS Wiki)
private lemma isoFun_add_pointT {A B : ℤ} (hB : B ≠ 0) (hD : A ^ 2 - 4 * B ≠ 0)
    (P : (Ecurve A B).Point) :
    isoFun A B hB hD (P + pointT A B hB hD) = isoFun A B hB hD P := by
  cases P with
  | zero => change isoFun A B hB hD (0 + pointT A B hB hD) = isoFun A B hB hD 0; rw [zero_add]; simp [pointT, isoFun]
  | some x y h =>
    by_cases hx : x = 0
    · subst hx
      have hy : y = 0 := eq_zero_of_pow_eq_zero (n := 2) (by linear_combination Ecurve_point_eq h)
      subst hy
      have h0 : Point.some 0 0 h + pointT A B hB hD = 0 := by
        unfold pointT
        exact Point.add_of_Y_eq rfl (by simp)
      rw [h0]; simp [isoFun]
    · rw [add_pointT_some hB hD h hx]
      have hBx : (B : ℚ) / x ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr hB) hx
      simp only [isoFun, dif_neg hx, dif_neg hBx, Point.some.injEq]
      have hBQ : (B : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hB
      constructor <;> (field_simp [hx, hBQ]; try ring)

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L340 (via LTS Wiki)
private lemma iso_line_eq {A B : ℤ} {x y ℓ c : ℚ} (hx : x ≠ 0) (hc : c ≠ 0)
    (heq : y ^ 2 = x ^ 3 + (A : ℚ) * x ^ 2 + (B : ℚ) * x) (hline : y = ℓ * x + c) :
    y * (x ^ 2 - (B : ℚ)) / x ^ 2 =
      (ℓ - (B : ℚ) / c) * (y ^ 2 / x ^ 2) + (c + (B : ℚ) * ℓ ^ 2 / c - ℓ * (A : ℚ)) := by
  have hX : y ^ 2 / x ^ 2 = x + (A : ℚ) + (B : ℚ) / x := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hx)
    have hL : x ^ 2 * (y ^ 2 / x ^ 2) = y ^ 2 := mul_div_cancel₀ _ (pow_ne_zero 2 hx)
    have hR : x ^ 2 * (x + (A : ℚ) + (B : ℚ) / x) =
        x ^ 3 + (A : ℚ) * x ^ 2 + (B : ℚ) * x := by field_simp [hx]; try ring
    rw [hL, hR]; exact heq
  rw [hX, hline]
  have hcub : (ℓ * x + c) ^ 2 = x ^ 3 + (A : ℚ) * x ^ 2 + (B : ℚ) * x := by
    rw [← hline]; exact heq
  apply mul_left_cancel₀ (mul_ne_zero hc (pow_ne_zero 2 hx))
  have hL : (c * x ^ 2) * ((ℓ * x + c) * (x ^ 2 - (B : ℚ)) / x ^ 2) =
      c * (ℓ * x + c) * (x ^ 2 - (B : ℚ)) := by field_simp [hx, hc]; try ring
  have hR : (c * x ^ 2) * ((ℓ - (B : ℚ) / c) * (x + (A : ℚ) + (B : ℚ) / x) +
      (c + (B : ℚ) * ℓ ^ 2 / c - ℓ * (A : ℚ))) =
      (ℓ * c - (B : ℚ)) * (x ^ 3 + (A : ℚ) * x ^ 2 + (B : ℚ) * x) +
      (c ^ 2 + (B : ℚ) * ℓ ^ 2 - ℓ * (A : ℚ) * c) * x ^ 2 := by
    field_simp [hx, hc]; try ring
  rw [hL, hR]
  linear_combination -(B : ℚ) * hcub

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L364 (via LTS Wiki)
private lemma iso_X_sum_eq {A B : ℤ} {x₁ x₂ x₃ ℓ c : ℚ}
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hx₃ : x₃ ≠ 0) (hc : c ≠ 0)
    (hv1 : x₁ + x₂ + x₃ = ℓ ^ 2 - (A : ℚ))
    (hv2 : x₁ * x₂ + x₂ * x₃ + x₃ * x₁ = (B : ℚ) - 2 * ℓ * c)
    (hv3 : x₁ * x₂ * x₃ = c ^ 2) :
    (x₁ + (A : ℚ) + (B : ℚ) / x₁) + (x₂ + (A : ℚ) + (B : ℚ) / x₂) +
      (x₃ + (A : ℚ) + (B : ℚ) / x₃) =
      (ℓ - (B : ℚ) / c) ^ 2 + 2 * (A : ℚ) := by
  have hinv : (B : ℚ) / x₁ + (B : ℚ) / x₂ + (B : ℚ) / x₃ =
      (B : ℚ) * (x₁ * x₂ + x₂ * x₃ + x₃ * x₁) / (x₁ * x₂ * x₃) := by
    field_simp [hx₁, hx₂, hx₃]; try ring
  have hre : (x₁ + (A : ℚ) + (B : ℚ) / x₁) + (x₂ + (A : ℚ) + (B : ℚ) / x₂) +
      (x₃ + (A : ℚ) + (B : ℚ) / x₃) =
      (x₁ + x₂ + x₃) + 3 * (A : ℚ) + ((B : ℚ) / x₁ + (B : ℚ) / x₂ + (B : ℚ) / x₃) := by ring
  rw [hre, hinv, hv1, hv2, hv3]
  field_simp [hc]
  try ring

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L382 (via LTS Wiki)
private lemma isoFun_self {A B : ℤ} (hB : B ≠ 0) (hD : A ^ 2 - 4 * B ≠ 0)
    (P : (Ecurve A B).Point) :
    isoFun A B hB hD (P + P) = isoFun A B hB hD P + isoFun A B hB hD P := by
  cases P with
  | zero => change isoFun A B hB hD (0 + 0) = isoFun A B hB hD 0 + isoFun A B hB hD 0; simp [isoFun]
  | some x y h =>
    by_cases hx : x = 0
    · subst hx
      have hy : y = 0 := eq_zero_of_pow_eq_zero (n := 2) (by linear_combination Ecurve_point_eq h)
      subst hy
      rw [Point.add_self_of_Y_eq (by simp)]
      simp [isoFun]
    · by_cases hy : y = 0
      · subst hy
        rw [Point.add_self_of_Y_eq (by simp)]
        simp only [isoFun, dif_neg hx]
        symm
        exact Point.add_self_of_Y_eq (by simp)
      · have hny : y ≠ (Ecurve A B).negY x y := by rw [Ecurve_negY]; intro he; exact hy (by linarith)
        have heq := Ecurve_point_eq h
        have h2y : 2 * y ≠ 0 := mul_ne_zero two_ne_zero hy
        have hℓ : (Ecurve A B).slope x x y y =
            (3 * x ^ 2 + 2 * (A : ℚ) * x + (B : ℚ)) / (2 * y) := by
          rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hny]
          simp only [Ecurve, Ecurve_negY, zero_mul, sub_zero, sub_neg_eq_add]
          rw [← two_mul]
        set ℓ := (Ecurve A B).slope x x y y
        set c := y - ℓ * x
        set x₃ := (Ecurve A B).addX x x ℓ
        set y₃ := (Ecurve A B).addY x x y ℓ
        have ⟨hv1, hv2, hv3, _⟩ := vieta_relations heq heq (fun h' => hny h'.2)
        have hx₃_eq : x₃ = (x ^ 2 - (B : ℚ)) ^ 2 / (4 * y ^ 2) := by
          apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℚ) ≠ 0) (pow_ne_zero 2 hy))
          have hL : (4 * y ^ 2) * x₃ =
              (3 * x ^ 2 + 2 * (A : ℚ) * x + (B : ℚ)) ^ 2 - 4 * y ^ 2 * ((A : ℚ) + 2 * x) := by
            dsimp only [x₃]; rw [Ecurve_addX, hℓ]; field_simp [h2y, hy]; try ring
          have hR : (4 * y ^ 2) * ((x ^ 2 - (B : ℚ)) ^ 2 / (4 * y ^ 2)) =
              (x ^ 2 - (B : ℚ)) ^ 2 :=
            mul_div_cancel₀ _ (mul_ne_zero (by norm_num) (pow_ne_zero 2 hy))
          rw [hL, hR]
          linear_combination -4 * (2 * x + (A : ℚ)) * heq
        by_cases hxB : x ^ 2 = (B : ℚ)
        · have hx₃0 : x₃ = 0 := by rw [hx₃_eq, hxB, sub_self, zero_pow (by norm_num), zero_div]
          rw [Point.add_self_of_Y_ne hny]
          change isoFun A B hB hD (Point.some x₃ y₃ _) = _
          simp only [isoFun, dif_pos hx₃0, dif_neg hx]
          symm
          have hY0 : y * (x ^ 2 - (B : ℚ)) / x ^ 2 =
              (Ecurve (-2 * A) (A ^ 2 - 4 * B)).negY (y ^ 2 / x ^ 2)
                (y * (x ^ 2 - (B : ℚ)) / x ^ 2) := by
            rw [Ecurve_negY, hxB]; ring
          exact Point.add_self_of_Y_eq hY0
        · have hxB_ne : x ^ 2 - (B : ℚ) ≠ 0 := sub_ne_zero.mpr hxB
          have hx₃_ne : x₃ ≠ 0 := by
            rw [hx₃_eq]
            exact div_ne_zero (pow_ne_zero 2 hxB_ne) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hy))
          have hc_eq : c = -x * (x ^ 2 - (B : ℚ)) / (2 * y) := by
            apply mul_left_cancel₀ h2y
            have hL : (2 * y) * c = 2 * y ^ 2 - x * (3 * x ^ 2 + 2 * (A : ℚ) * x + (B : ℚ)) := by
              dsimp only [c]; rw [hℓ]; field_simp [h2y, hy]; try ring
            have hR : (2 * y) * (-x * (x ^ 2 - (B : ℚ)) / (2 * y)) = -x * (x ^ 2 - (B : ℚ)) :=
              mul_div_cancel₀ _ h2y
            rw [hL, hR]
            linear_combination 2 * heq
          have hc_ne : c ≠ 0 := by
            rw [hc_eq]
            exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hx) hxB_ne) h2y
          set X₁ := y ^ 2 / x ^ 2
          set Y₁ := y * (x ^ 2 - (B : ℚ)) / x ^ 2
          have hY₁_ne : Y₁ ≠ 0 := div_ne_zero (mul_ne_zero hy hxB_ne) (pow_ne_zero 2 hx)
          have hY₁_ny : Y₁ ≠ (Ecurve (-2 * A) (A ^ 2 - 4 * B)).negY X₁ Y₁ := by
            rw [Ecurve_negY]; intro he; exact hY₁_ne (by linarith)
          set L := ℓ - (B : ℚ) / c
          set M := c + (B : ℚ) * ℓ ^ 2 / c - ℓ * (A : ℚ)
          have hX₁_alt : X₁ = x + (A : ℚ) + (B : ℚ) / x := by
            apply mul_left_cancel₀ (pow_ne_zero 2 hx)
            have hL : x ^ 2 * X₁ = y ^ 2 := mul_div_cancel₀ _ (pow_ne_zero 2 hx)
            have hR : x ^ 2 * (x + (A : ℚ) + (B : ℚ) / x) =
                x ^ 3 + (A : ℚ) * x ^ 2 + (B : ℚ) * x := by field_simp [hx]; try ring
            rw [hL, hR]; exact heq
          have hL_eq : (Ecurve (-2 * A) (A ^ 2 - 4 * B)).slope X₁ X₁ Y₁ Y₁ = L := by
            rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hY₁_ny]
            simp only [Ecurve, Ecurve_negY, zero_mul, sub_zero, sub_neg_eq_add]
            have hden : 2 * y * x * (x ^ 2 - (B : ℚ)) ≠ 0 :=
              mul_ne_zero (mul_ne_zero h2y hx) hxB_ne
            apply mul_left_cancel₀ hden
            have hL : (2 * y * x * (x ^ 2 - (B : ℚ))) *
                ((3 * X₁ ^ 2 + 2 * ((-2 * A : ℤ) : ℚ) * X₁ + ((A ^ 2 - 4 * B : ℤ) : ℚ)) /
                  (Y₁ + Y₁)) =
                x * (3 * (x ^ 2 + (A : ℚ) * x + (B : ℚ)) ^ 2 -
                  4 * (A : ℚ) * x * (x ^ 2 + (A : ℚ) * x + (B : ℚ)) +
                  ((A : ℚ) ^ 2 - 4 * (B : ℚ)) * x ^ 2) := by
              have h2Y₁ : Y₁ + Y₁ = 2 * y * (x ^ 2 - (B : ℚ)) / x ^ 2 := by dsimp only [Y₁]; ring
              rw [hX₁_alt, h2Y₁]; push_cast; field_simp [hx, hy, hxB_ne]; try ring
            have hR : (2 * y * x * (x ^ 2 - (B : ℚ))) * L =
                x * (x ^ 2 - (B : ℚ)) * (3 * x ^ 2 + 2 * (A : ℚ) * x + (B : ℚ)) +
                  4 * (B : ℚ) * y ^ 2 := by
              dsimp only [L]; rw [hℓ, hc_eq]; field_simp [hx, hy, h2y, hxB_ne]; try ring
            rw [hL, hR]
            linear_combination -4 * (B : ℚ) * heq
          have hns₃ : (Ecurve A B).Nonsingular x₃ y₃ :=
            WeierstrassCurve.Affine.nonsingular_add h h (fun h' => hny h'.2)
          have heq₃ : y₃ ^ 2 = x₃ ^ 3 + (A : ℚ) * x₃ ^ 2 + (B : ℚ) * x₃ := Ecurve_point_eq hns₃
          have hy₃_line : -y₃ = ℓ * x₃ + c := by
            dsimp only [y₃, c]; rw [Ecurve_addY]; ring
          have hline₁ : Y₁ = L * X₁ + M := iso_line_eq hx hc_ne heq (by dsimp only [c]; ring)
          have hline₃ : (-y₃) * (x₃ ^ 2 - (B : ℚ)) / x₃ ^ 2 =
              L * ((-y₃) ^ 2 / x₃ ^ 2) + M :=
            iso_line_eq hx₃_ne hc_ne (by rw [neg_sq]; exact heq₃) hy₃_line
          have hX₃_alt : y₃ ^ 2 / x₃ ^ 2 = x₃ + (A : ℚ) + (B : ℚ) / x₃ := by
            apply mul_left_cancel₀ (pow_ne_zero 2 hx₃_ne)
            have hL : x₃ ^ 2 * (y₃ ^ 2 / x₃ ^ 2) = y₃ ^ 2 :=
              mul_div_cancel₀ _ (pow_ne_zero 2 hx₃_ne)
            have hR : x₃ ^ 2 * (x₃ + (A : ℚ) + (B : ℚ) / x₃) =
                x₃ ^ 3 + (A : ℚ) * x₃ ^ 2 + (B : ℚ) * x₃ := by field_simp [hx₃_ne]; try ring
            rw [hL, hR]; exact heq₃
          have hXsum : X₁ + X₁ + y₃ ^ 2 / x₃ ^ 2 = L ^ 2 + 2 * (A : ℚ) := by
            rw [hX₁_alt, hX₃_alt]
            exact iso_X_sum_eq hx hx hx₃_ne hc_ne hv1 hv2 hv3
          rw [Point.add_self_of_Y_ne hny]
          change isoFun A B hB hD (Point.some x₃ y₃ _) = _
          simp only [isoFun, dif_neg hx₃_ne, dif_neg hx]
          change _ = Point.some X₁ Y₁ _ + Point.some X₁ Y₁ _
          rw [Point.add_self_of_Y_ne hY₁_ny]
          simp only [Point.some.injEq]
          rw [hL_eq, Ecurve_addY, Ecurve_addX]
          have hX₃_goal : y₃ ^ 2 / x₃ ^ 2 = L ^ 2 - ((-2 * A : ℤ) : ℚ) - X₁ - X₁ := by
            push_cast; linarith
          refine ⟨hX₃_goal, ?_⟩
          rw [← hX₃_goal]
          have hline₃' : -(y₃ * (x₃ ^ 2 - (B : ℚ)) / x₃ ^ 2) = L * (y₃ ^ 2 / x₃ ^ 2) + M := by
            simpa only [neg_mul, neg_div, neg_sq] using hline₃
          linear_combination -hline₃' + hline₁

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L516 (via LTS Wiki)
private lemma isoFun_add {A B : ℤ} (hB : B ≠ 0) (hD : A ^ 2 - 4 * B ≠ 0)
    (P Q : (Ecurve A B).Point) :
    isoFun A B hB hD (P + Q) = isoFun A B hB hD P + isoFun A B hB hD Q := by
  cases P with
  | zero =>
    change isoFun A B hB hD (0 + Q) = isoFun A B hB hD 0 + isoFun A B hB hD Q
    rw [zero_add, show isoFun A B hB hD 0 = 0 from rfl, zero_add]
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      change isoFun A B hB hD (Point.some x₁ y₁ h₁ + 0) = isoFun A B hB hD (Point.some x₁ y₁ h₁) + isoFun A B hB hD 0
      rw [add_zero, show isoFun A B hB hD 0 = 0 from rfl, add_zero]
    | some x₂ y₂ h₂ =>
      by_cases hx₁ : x₁ = 0
      · subst hx₁
        have hy₁ : y₁ = 0 := eq_zero_of_pow_eq_zero (n := 2) (by linear_combination Ecurve_point_eq h₁)
        subst hy₁
        have hPT : Point.some 0 0 h₁ = pointT A B hB hD := rfl
        rw [hPT, add_comm, isoFun_add_pointT]
        simp [pointT, isoFun]
      · by_cases hx₂ : x₂ = 0
        · subst hx₂
          have hy₂ : y₂ = 0 := eq_zero_of_pow_eq_zero (n := 2) (by linear_combination Ecurve_point_eq h₂)
          subst hy₂
          have hQT : Point.some 0 0 h₂ = pointT A B hB hD := rfl
          rw [hQT, isoFun_add_pointT]
          simp [pointT, isoFun]
        · by_cases hxy : x₁ = x₂ ∧ y₁ = (Ecurve A B).negY x₂ y₂
          · have hQneg : Point.some x₂ y₂ h₂ = -Point.some x₁ y₁ h₁ := by
              rw [Point.neg_some, Point.some.injEq]
              exact ⟨hxy.1.symm, by rw [hxy.2, Ecurve_negY, Ecurve_negY, neg_neg]⟩
            rw [hQneg, add_neg_cancel, isoFun_neg, add_neg_cancel]
            rfl
          · by_cases hx12 : x₁ = x₂
            · have hy12 : y₁ = y₂ := by
                have heq₁ := Ecurve_point_eq h₁
                have heq₂ := Ecurve_point_eq h₂
                rw [← hx12] at heq₂
                have hsq : (y₁ - y₂) * (y₁ + y₂) = 0 := by linear_combination heq₁ - heq₂
                rcases mul_eq_zero.mp hsq with h | h
                · linarith
                · exfalso; exact hxy ⟨hx12, by rw [Ecurve_negY]; linarith⟩
              have hPQ : Point.some x₂ y₂ h₂ = Point.some x₁ y₁ h₁ := by
                simp only [Point.some.injEq]; exact ⟨hx12.symm, hy12.symm⟩
              rw [hPQ]
              exact isoFun_self hB hD _
            · by_cases hxB : x₁ * x₂ = (B : ℚ)
              · have hx₂_eq : x₂ = (B : ℚ) / x₁ :=
                  (eq_div_iff hx₁).mpr (by rw [mul_comm]; exact hxB)
                have hPT := add_pointT_some hB hD h₁ hx₁
                have hQ_or : Point.some x₂ y₂ h₂ = Point.some x₁ y₁ h₁ + pointT A B hB hD ∨
                    Point.some x₂ y₂ h₂ = -(Point.some x₁ y₁ h₁ + pointT A B hB hD) := by
                  rw [hPT]
                  exact Point.X_eq_iff.mp hx₂_eq
                rcases hQ_or with hQeq | hQeq
                · rw [hQeq, ← add_assoc, isoFun_add_pointT, isoFun_add_pointT]
                  exact isoFun_self hB hD _
                · rw [hQeq, isoFun_neg, isoFun_add_pointT, add_neg_cancel]
                  have hsum : Point.some x₁ y₁ h₁ + -(Point.some x₁ y₁ h₁ + pointT A B hB hD) =
                      pointT A B hB hD := by
                    conv_rhs => rw [← neg_pointT A B hB hD]
                    abel
                  rw [hsum]
                  simp [pointT, isoFun]
              · have heq₁ := Ecurve_point_eq h₁
                have heq₂ := Ecurve_point_eq h₂
                set ℓ := (Ecurve A B).slope x₁ x₂ y₁ y₂
                set c := y₁ - ℓ * x₁
                set x₃ := (Ecurve A B).addX x₁ x₂ ℓ
                set y₃ := (Ecurve A B).addY x₁ x₂ y₁ ℓ
                have ⟨hv1, hv2, hv3, hy₂_line⟩ :
                    x₁ + x₂ + x₃ = ℓ ^ 2 - (A : ℚ) ∧
                    x₁ * x₂ + x₂ * x₃ + x₃ * x₁ = (B : ℚ) - 2 * ℓ * c ∧
                    x₁ * x₂ * x₃ = c ^ 2 ∧
                    y₂ = ℓ * x₂ + c := vieta_relations heq₁ heq₂ hxy
                have hv2' : x₁ * x₂ + x₂ * x₃ + x₃ * x₁ = (B : ℚ) - 2 * ℓ * c := hv2
                have hv3' : x₁ * x₂ * x₃ = c ^ 2 := hv3
                have hc_ne : c ≠ 0 := by
                  intro hc0
                  have hx₃0 : x₃ = 0 := by
                    have h0 : x₁ * x₂ * x₃ = 0 := by rw [hv3', hc0, zero_pow (by norm_num)]
                    exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hx₁ hx₂)
                  rw [hx₃0, hc0] at hv2'
                  exact hxB (by linarith)
                have hx₃_ne : x₃ ≠ 0 := by
                  intro hx₃0
                  rw [hx₃0, mul_zero] at hv3'
                  exact pow_ne_zero 2 hc_ne hv3'.symm
                set X₁ := y₁ ^ 2 / x₁ ^ 2
                set Y₁ := y₁ * (x₁ ^ 2 - (B : ℚ)) / x₁ ^ 2
                set X₂ := y₂ ^ 2 / x₂ ^ 2
                set Y₂ := y₂ * (x₂ ^ 2 - (B : ℚ)) / x₂ ^ 2
                have hX₁_alt : X₁ = x₁ + (A : ℚ) + (B : ℚ) / x₁ := by
                  apply mul_left_cancel₀ (pow_ne_zero 2 hx₁)
                  have hL : x₁ ^ 2 * X₁ = y₁ ^ 2 := mul_div_cancel₀ _ (pow_ne_zero 2 hx₁)
                  have hR : x₁ ^ 2 * (x₁ + (A : ℚ) + (B : ℚ) / x₁) =
                      x₁ ^ 3 + (A : ℚ) * x₁ ^ 2 + (B : ℚ) * x₁ := by field_simp [hx₁]; try ring
                  rw [hL, hR]; exact heq₁
                have hX₂_alt : X₂ = x₂ + (A : ℚ) + (B : ℚ) / x₂ := by
                  apply mul_left_cancel₀ (pow_ne_zero 2 hx₂)
                  have hL : x₂ ^ 2 * X₂ = y₂ ^ 2 := mul_div_cancel₀ _ (pow_ne_zero 2 hx₂)
                  have hR : x₂ ^ 2 * (x₂ + (A : ℚ) + (B : ℚ) / x₂) =
                      x₂ ^ 3 + (A : ℚ) * x₂ ^ 2 + (B : ℚ) * x₂ := by field_simp [hx₂]; try ring
                  rw [hL, hR]; exact heq₂
                have hX12 : X₁ ≠ X₂ := by
                  intro hXeq
                  have h0 : (x₁ - x₂) * (x₁ * x₂ - (B : ℚ)) = 0 := by
                    rw [hX₁_alt, hX₂_alt] at hXeq
                    have hdiff : x₁ + (A : ℚ) + (B : ℚ) / x₁ -
                        (x₂ + (A : ℚ) + (B : ℚ) / x₂) = 0 := sub_eq_zero.mpr hXeq
                    have hmul := congrArg (fun t => (x₁ * x₂) * t) hdiff
                    have hL : x₁ * x₂ * (x₁ + (A : ℚ) + (B : ℚ) / x₁ -
                        (x₂ + (A : ℚ) + (B : ℚ) / x₂)) = (x₁ - x₂) * (x₁ * x₂ - (B : ℚ)) := by
                      field_simp [hx₁, hx₂]; try ring
                    rw [hL, mul_zero] at hmul
                    exact hmul
                  rcases mul_eq_zero.mp h0 with h | h
                  · exact hx12 (sub_eq_zero.mp h)
                  · exact hxB (sub_eq_zero.mp h)
                set L := ℓ - (B : ℚ) / c
                set M := c + (B : ℚ) * ℓ ^ 2 / c - ℓ * (A : ℚ)
                have hline₁ : Y₁ = L * X₁ + M :=
                  iso_line_eq hx₁ hc_ne heq₁ (by dsimp only [c]; ring)
                have hline₂ : Y₂ = L * X₂ + M :=
                  iso_line_eq hx₂ hc_ne heq₂ hy₂_line
                have hL_eq : (Ecurve (-2 * A) (A ^ 2 - 4 * B)).slope X₁ X₂ Y₁ Y₂ = L := by
                  rw [WeierstrassCurve.Affine.slope_of_X_ne hX12, hline₁, hline₂]
                  have hsub : X₁ - X₂ ≠ 0 := sub_ne_zero.mpr hX12
                  field_simp [hsub]; try ring
                have hns₃ : (Ecurve A B).Nonsingular x₃ y₃ :=
                  WeierstrassCurve.Affine.nonsingular_add h₁ h₂ hxy
                have heq₃ := Ecurve_point_eq hns₃
                have hy₃_line : -y₃ = ℓ * x₃ + c := by
                  dsimp only [y₃, c]; rw [Ecurve_addY]; ring
                have hline₃ : (-y₃) * (x₃ ^ 2 - (B : ℚ)) / x₃ ^ 2 =
                    L * ((-y₃) ^ 2 / x₃ ^ 2) + M :=
                  iso_line_eq hx₃_ne hc_ne (by rw [neg_sq]; exact heq₃) hy₃_line
                have hX₃_alt : y₃ ^ 2 / x₃ ^ 2 = x₃ + (A : ℚ) + (B : ℚ) / x₃ := by
                  apply mul_left_cancel₀ (pow_ne_zero 2 hx₃_ne)
                  have hL : x₃ ^ 2 * (y₃ ^ 2 / x₃ ^ 2) = y₃ ^ 2 :=
              mul_div_cancel₀ _ (pow_ne_zero 2 hx₃_ne)
                  have hR : x₃ ^ 2 * (x₃ + (A : ℚ) + (B : ℚ) / x₃) =
                      x₃ ^ 3 + (A : ℚ) * x₃ ^ 2 + (B : ℚ) * x₃ := by field_simp [hx₃_ne]; try ring
                  rw [hL, hR]; exact heq₃
                have hXsum : X₁ + X₂ + y₃ ^ 2 / x₃ ^ 2 = L ^ 2 + 2 * (A : ℚ) := by
                  rw [hX₁_alt, hX₂_alt, hX₃_alt]
                  exact iso_X_sum_eq hx₁ hx₂ hx₃_ne hc_ne hv1 hv2 hv3
                rw [Point.add_of_X_ne hx12]
                change isoFun A B hB hD (Point.some x₃ y₃ _) = _
                simp only [isoFun, dif_neg hx₃_ne, dif_neg hx₁, dif_neg hx₂]
                change _ = Point.some X₁ Y₁ _ + Point.some X₂ Y₂ _
                rw [Point.add_of_X_ne hX12]
                simp only [Point.some.injEq]
                rw [hL_eq, Ecurve_addY, Ecurve_addX]
                have hX₃_goal : y₃ ^ 2 / x₃ ^ 2 = L ^ 2 - ((-2 * A : ℤ) : ℚ) - X₁ - X₂ := by
                  push_cast; linarith
                refine ⟨hX₃_goal, ?_⟩
                rw [← hX₃_goal]
                have hline₃' : -(y₃ * (x₃ ^ 2 - (B : ℚ)) / x₃ ^ 2) =
                    L * (y₃ ^ 2 / x₃ ^ 2) + M := by
                  simpa only [neg_mul, neg_div, neg_sq] using hline₃
                linear_combination -hline₃' + hline₁

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L679 (via LTS Wiki)
private def isoMap (A B : ℤ) (hB : B ≠ 0) (hD : A ^ 2 - 4 * B ≠ 0) :
    (Ecurve A B).Point →+ (Ecurve (-2 * A) (A ^ 2 - 4 * B)).Point where
  toFun := isoFun A B hB hD
  map_zero' := rfl
  map_add' := isoFun_add hB hD

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L685 (via LTS Wiki)
private lemma scale_nonsingular_to {A₁ B₁ A₂ B₂ : ℤ} (hA : A₂ = 4 * A₁) (hB : B₂ = 16 * B₁)
    {u v : ℚ} (h : (Ecurve A₂ B₂).Nonsingular u v) :
    (Ecurve A₁ B₁).Nonsingular (u / 4) (v / 8) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', Ecurve_equation_iff] at h ⊢
  have hAQ : (A₂ : ℚ) = 4 * (A₁ : ℚ) := by exact_mod_cast hA
  have hBQ : (B₂ : ℚ) = 16 * (B₁ : ℚ) := by exact_mod_cast hB
  refine ⟨by rw [hAQ, hBQ] at h; linear_combination h.1 / 64, ?_⟩
  simp only [zero_mul, zero_sub, add_zero, neg_ne_zero] at h ⊢
  rw [hAQ, hBQ] at h
  rcases h.2 with h1 | h2
  · left; intro h0; exact h1 (by linear_combination 16 * h0)
  · right; intro h0; exact h2 (by linear_combination 8 * h0)

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L698 (via LTS Wiki)
private lemma scale_nonsingular_from {A₁ B₁ A₂ B₂ : ℤ} (hA : A₂ = 4 * A₁) (hB : B₂ = 16 * B₁)
    {x y : ℚ} (h : (Ecurve A₁ B₁).Nonsingular x y) :
    (Ecurve A₂ B₂).Nonsingular (4 * x) (8 * y) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', Ecurve_equation_iff] at h ⊢
  have hAQ : (A₂ : ℚ) = 4 * (A₁ : ℚ) := by exact_mod_cast hA
  have hBQ : (B₂ : ℚ) = 16 * (B₁ : ℚ) := by exact_mod_cast hB
  refine ⟨by rw [hAQ, hBQ]; linear_combination 64 * h.1, ?_⟩
  simp only [zero_mul, zero_sub, add_zero, neg_ne_zero] at h ⊢
  rw [hAQ, hBQ]
  rcases h.2 with h1 | h2
  · left; intro h0; exact h1 (by linear_combination h0 / 16)
  · right; intro h0; exact h2 (by linear_combination h0 / 8)

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L711 (via LTS Wiki)
private def scaleIso {A₁ B₁ A₂ B₂ : ℤ} (hA : A₂ = 4 * A₁) (hB : B₂ = 16 * B₁) :
    (Ecurve A₂ B₂).Point ≃+ (Ecurve A₁ B₁).Point where
  toFun
    | 0 => 0
    | Point.some u v h => Point.some (u / 4) (v / 8) (scale_nonsingular_to hA hB h)
  invFun
    | 0 => 0
    | Point.some x y h => Point.some (4 * x) (8 * y) (scale_nonsingular_from hA hB h)
  left_inv P := by
    cases P with
    | zero => rfl
    | some u v _ => simp only [Point.some.injEq]; constructor <;> ring
  right_inv P := by
    cases P with
    | zero => rfl
    | some x y _ => simp only [Point.some.injEq]; constructor <;> ring
  map_add' P Q := by
    have hAQ : (A₂ : ℚ) = 4 * (A₁ : ℚ) := by exact_mod_cast hA
    have hBQ : (B₂ : ℚ) = 16 * (B₁ : ℚ) := by exact_mod_cast hB
    cases P with
    | zero =>
      rw [show (Point.zero : (Ecurve A₂ B₂).Point) = 0 from rfl, zero_add]
      exact (zero_add _).symm
    | some u₁ v₁ h₁ =>
      cases Q with
      | zero =>
        rw [show (Point.zero : (Ecurve A₂ B₂).Point) = 0 from rfl, add_zero]
        exact (add_zero _).symm
      | some u₂ v₂ h₂ =>
        by_cases huv : u₁ = u₂ ∧ v₁ = (Ecurve A₂ B₂).negY u₂ v₂
        · rw [Point.add_of_Y_eq huv.1 huv.2]
          symm
          exact Point.add_of_Y_eq (by rw [huv.1])
            (by rw [Ecurve_negY] at huv ⊢; rw [huv.2]; ring)
        · have huv' : ¬(u₁ / 4 = u₂ / 4 ∧ v₁ / 8 = (Ecurve A₁ B₁).negY (u₂ / 4) (v₂ / 8)) := by
            intro h
            rw [Ecurve_negY] at h
            exact huv ⟨by linarith, by rw [Ecurve_negY]; linarith⟩
          rw [Point.add_some huv, Point.add_some huv']
          simp only [Point.some.injEq]
          have hsl : (Ecurve A₁ B₁).slope (u₁ / 4) (u₂ / 4) (v₁ / 8) (v₂ / 8) =
              (Ecurve A₂ B₂).slope u₁ u₂ v₁ v₂ / 2 := by
            by_cases hu : u₁ = u₂
            · subst hu
              have hv : v₁ ≠ (Ecurve A₂ B₂).negY u₁ v₂ := fun h => huv ⟨rfl, h⟩
              have hv' : v₁ / 8 ≠ (Ecurve A₁ B₁).negY (u₁ / 4) (v₂ / 8) := fun h =>
                huv' ⟨rfl, h⟩
              have hv12 : v₁ = v₂ := by
                have hsq : (v₁ - v₂) * (v₁ + v₂) = 0 := by
                  linear_combination Ecurve_point_eq h₁ - Ecurve_point_eq h₂
                rcases mul_eq_zero.mp hsq with h | h
                · linarith
                · exfalso; rw [Ecurve_negY] at hv; exact hv (by linarith)
              have hv1 : v₁ ≠ 0 := by
                rw [Ecurve_negY, ← hv12] at hv
                intro h0
                exact hv (by rw [h0, neg_zero])
              rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hv,
                WeierstrassCurve.Affine.slope_of_Y_ne rfl hv']
              simp only [Ecurve, Ecurve_negY, zero_mul, sub_zero, sub_neg_eq_add]
              have hd1 : v₁ / 8 + v₁ / 8 = v₁ / 4 := by ring
              have hd2 : v₁ + v₁ = 2 * v₁ := by ring
              rw [hd1, hd2, hAQ, hBQ]
              field_simp [hv1]; try ring
            · have hu' : u₁ / 4 ≠ u₂ / 4 := fun h => hu (by linarith)
              have hsub : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hu
              have hsub4 : u₁ / 4 - u₂ / 4 = (u₁ - u₂) / 4 := by ring
              rw [WeierstrassCurve.Affine.slope_of_X_ne hu,
                WeierstrassCurve.Affine.slope_of_X_ne hu', hsub4]
              field_simp [hsub]; try ring
          rw [Ecurve_addY, Ecurve_addY, Ecurve_addX, Ecurve_addX, hsl, hAQ]
          constructor <;> ring

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L784 (via LTS Wiki)
private def dualIsoMap (A B : ℤ) (hB : B ≠ 0) (hD : A ^ 2 - 4 * B ≠ 0) :
    (Ecurve (-2 * A) (A ^ 2 - 4 * B)).Point →+ (Ecurve A B).Point :=
  (scaleIso (show -2 * (-2 * A) = 4 * A by ring)
    (show (-2 * A) ^ 2 - 4 * (A ^ 2 - 4 * B) = 16 * B by ring)).toAddMonoidHom.comp
    (isoMap (-2 * A) (A ^ 2 - 4 * B) hD
      (by rw [show (-2 * A) ^ 2 - 4 * (A ^ 2 - 4 * B) = 16 * B by ring]
          exact mul_ne_zero (by norm_num) hB))

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L792 (via LTS Wiki)
private lemma isoFun_zero {A B : ℤ} (hB : B ≠ 0) (hD : A ^ 2 - 4 * B ≠ 0) :
    isoFun A B hB hD 0 = 0 := rfl

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L795 (via LTS Wiki)
private lemma isoMap_apply {A B : ℤ} (hB : B ≠ 0) (hD : A ^ 2 - 4 * B ≠ 0) (P : (Ecurve A B).Point) :
    isoMap A B hB hD P = isoFun A B hB hD P := rfl

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L798 (via LTS Wiki)
private lemma dualIsoMap_apply {A B : ℤ} (hB : B ≠ 0) (hD : A ^ 2 - 4 * B ≠ 0)
    (P : (Ecurve (-2 * A) (A ^ 2 - 4 * B)).Point) :
    dualIsoMap A B hB hD P = scaleIso (show -2 * (-2 * A) = 4 * A by ring)
      (show (-2 * A) ^ 2 - 4 * (A ^ 2 - 4 * B) = 16 * B by ring)
      (isoFun (-2 * A) (A ^ 2 - 4 * B) hD
        (by rw [show (-2 * A) ^ 2 - 4 * (A ^ 2 - 4 * B) = 16 * B by ring]
            exact mul_ne_zero (by norm_num) hB) P) := rfl

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L806 (via LTS Wiki)
private lemma scaleIso_zero {A₁ B₁ A₂ B₂ : ℤ} (hA : A₂ = 4 * A₁) (hB : B₂ = 16 * B₁) :
    scaleIso hA hB 0 = 0 := rfl

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L809 (via LTS Wiki)
private lemma scaleIso_some {A₁ B₁ A₂ B₂ : ℤ} (hA : A₂ = 4 * A₁) (hB : B₂ = 16 * B₁)
    (u v : ℚ) (h : (Ecurve A₂ B₂).Nonsingular u v) :
    scaleIso hA hB (Point.some u v h) = Point.some (u / 4) (v / 8) (scale_nonsingular_to hA hB h) := rfl

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L813 (via LTS Wiki)
private lemma dualIsoMap_comp_isoMap {A B : ℤ} (hB : B ≠ 0) (hD : A ^ 2 - 4 * B ≠ 0)
    (P : (Ecurve A B).Point) :
    dualIsoMap A B hB hD (isoMap A B hB hD P) = (2 : ℕ) • P := by
  rw [two_nsmul]
  cases P with
  | zero => rfl
  | some x y h =>
    by_cases hx : x = 0
    · subst hx
      have hy : y = 0 := eq_zero_of_pow_eq_zero (n := 2) (by linear_combination Ecurve_point_eq h)
      subst hy
      rw [Point.add_self_of_Y_eq (by simp)]
      simp only [dualIsoMap_apply, isoMap_apply, isoFun]
      rfl
    · by_cases hy : y = 0
      · subst hy
        rw [Point.add_self_of_Y_eq (by simp)]
        have h0 : (0 : ℚ) ^ 2 / x ^ 2 = 0 := by ring
        simp only [dualIsoMap_apply, isoMap_apply, isoFun, dif_neg hx, dif_pos h0, scaleIso_zero]
      · have hny : y ≠ (Ecurve A B).negY x y := by rw [Ecurve_negY]; intro he; exact hy (by linarith)
        have heq := Ecurve_point_eq h
        have hX_ne : y ^ 2 / x ^ 2 ≠ 0 := div_ne_zero (pow_ne_zero 2 hy) (pow_ne_zero 2 hx)
        have h2y : 2 * y ≠ 0 := mul_ne_zero two_ne_zero hy
        rw [Point.add_self_of_Y_ne hny]
        simp only [dualIsoMap_apply, isoMap_apply, isoFun, dif_neg hx, dif_neg hX_ne,
          scaleIso_some, Point.some.injEq]
        have hℓ : (Ecurve A B).slope x x y y =
            (3 * x ^ 2 + 2 * (A : ℚ) * x + (B : ℚ)) / (2 * y) := by
          rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hny]
          simp only [Ecurve, Ecurve_negY, zero_mul, sub_zero, sub_neg_eq_add]
          rw [← two_mul]
        rw [Ecurve_addY, Ecurve_addX, hℓ]
        push_cast
        have hx2_eq : (y * (x ^ 2 - (B : ℚ)) / x ^ 2) ^ 2 / (y ^ 2 / x ^ 2) ^ 2 / 4 =
            ((3 * x ^ 2 + 2 * (A : ℚ) * x + (B : ℚ)) / (2 * y)) ^ 2 - (A : ℚ) - x - x := by
          apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℚ) ≠ 0) (pow_ne_zero 2 hy))
          have hL : (4 * y ^ 2) *
              ((y * (x ^ 2 - (B : ℚ)) / x ^ 2) ^ 2 / (y ^ 2 / x ^ 2) ^ 2 / 4) =
              (x ^ 2 - (B : ℚ)) ^ 2 := by field_simp [hx, hy]; try ring
          have hR : (4 * y ^ 2) *
              (((3 * x ^ 2 + 2 * (A : ℚ) * x + (B : ℚ)) / (2 * y)) ^ 2 - (A : ℚ) - x - x) =
              (3 * x ^ 2 + 2 * (A : ℚ) * x + (B : ℚ)) ^ 2 -
                4 * y ^ 2 * ((A : ℚ) + 2 * x) := by field_simp [h2y, hy]; try ring
          rw [hL, hR]
          linear_combination 4 * (2 * x + (A : ℚ)) * heq
        refine ⟨hx2_eq, ?_⟩
        rw [← hx2_eq]
        have hX_alt : y ^ 2 / x ^ 2 = (x ^ 2 + (A : ℚ) * x + (B : ℚ)) / x := by
          apply mul_left_cancel₀ (pow_ne_zero 2 hx)
          have hL : x ^ 2 * (y ^ 2 / x ^ 2) = y ^ 2 := mul_div_cancel₀ _ (pow_ne_zero 2 hx)
          have hR : x ^ 2 * ((x ^ 2 + (A : ℚ) * x + (B : ℚ)) / x) =
              x ^ 3 + (A : ℚ) * x ^ 2 + (B : ℚ) * x := by field_simp [hx]; try ring
          rw [hL, hR]; exact heq
        apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (8 : ℚ) ≠ 0) (pow_ne_zero 3 hy))
        have hL : (8 * y ^ 3) *
            (y * (x ^ 2 - (B : ℚ)) / x ^ 2 *
              ((y ^ 2 / x ^ 2) ^ 2 - ((A : ℚ) ^ 2 - 4 * (B : ℚ))) / (y ^ 2 / x ^ 2) ^ 2 / 8) =
            (x ^ 2 - (B : ℚ)) *
              ((x ^ 2 + (A : ℚ) * x + (B : ℚ)) ^ 2 - ((A : ℚ) ^ 2 - 4 * (B : ℚ)) * x ^ 2) := by
          have h1 : (8 * y ^ 3) *
              (y * (x ^ 2 - (B : ℚ)) / x ^ 2 *
                ((y ^ 2 / x ^ 2) ^ 2 - ((A : ℚ) ^ 2 - 4 * (B : ℚ))) /
                  (y ^ 2 / x ^ 2) ^ 2 / 8) =
              (x ^ 2 - (B : ℚ)) * x ^ 2 *
                ((y ^ 2 / x ^ 2) ^ 2 - ((A : ℚ) ^ 2 - 4 * (B : ℚ))) := by
            field_simp [hx, hy]; try ring
          rw [h1, hX_alt]
          field_simp [hx]; try ring
        have hR : (8 * y ^ 3) *
            -((3 * x ^ 2 + 2 * (A : ℚ) * x + (B : ℚ)) / (2 * y) *
              ((y * (x ^ 2 - (B : ℚ)) / x ^ 2) ^ 2 / (y ^ 2 / x ^ 2) ^ 2 / 4 - x) + y) =
            -(3 * x ^ 2 + 2 * (A : ℚ) * x + (B : ℚ)) *
                ((x ^ 2 - (B : ℚ)) ^ 2 - 4 * x * y ^ 2) - 8 * (y ^ 2) ^ 2 := by
          field_simp [hx, hy, h2y]; try ring
        rw [hL, hR, heq]
        ring

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L890 (via LTS Wiki)
private lemma isoMap_scaleIso {A B : ℤ} (hB : B ≠ 0) (hD : A ^ 2 - 4 * B ≠ 0)
    (R : (Ecurve (-2 * (-2 * A)) ((-2 * A) ^ 2 - 4 * (A ^ 2 - 4 * B))).Point) :
    isoMap A B hB hD
        (scaleIso (show -2 * (-2 * A) = 4 * A by ring)
          (show (-2 * A) ^ 2 - 4 * (A ^ 2 - 4 * B) = 16 * B by ring) R) =
      dualIsoMap (-2 * A) (A ^ 2 - 4 * B) hD
        (by rw [show (-2 * A) ^ 2 - 4 * (A ^ 2 - 4 * B) = 16 * B by ring]
            exact mul_ne_zero (by norm_num) hB) R := by
  cases R with
  | zero => rfl
  | some u v _ =>
    by_cases hu : u = 0
    · subst hu
      have h04 : (0 : ℚ) / 4 = 0 := zero_div 4
      simp only [isoMap_apply, dualIsoMap_apply, scaleIso_some, isoFun, dif_pos h04]
      rfl
    · have hu4 : u / 4 ≠ 0 := div_ne_zero hu (by norm_num)
      simp only [isoMap_apply, dualIsoMap_apply, scaleIso_some, isoFun, dif_neg hu, dif_neg hu4, Point.some.injEq]
      push_cast
      constructor <;> (field_simp [hu]; try ring)

/- ### Section 4: Descent homomorphism and Weak Mordell–Weil coset representatives -/

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L913 (via LTS Wiki)
private abbrev DescentGroup (B : ℤ) := ZMod 2 × (B.natAbs.primeFactors → ZMod 2)

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L915 (via LTS Wiki)
private lemma zmod2_add_self (z : ZMod 2) : z + z = 0 := by
  fin_cases z <;> decide

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L918 (via LTS Wiki)
private lemma descentGroup_add_self {B : ℤ} (g : DescentGroup B) : g + g = 0 := by
  apply Prod.ext
  · exact zmod2_add_self g.1
  · ext p; exact zmod2_add_self (g.2 p)

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L923 (via LTS Wiki)
private noncomputable def ratToG (B : ℤ) (q : ℚ) : DescentGroup B :=
  (if q < 0 then 1 else 0, fun p => ((padicValRat p.1 q : ℤ) : ZMod 2))

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L926 (via LTS Wiki)
private lemma ratToG_mul (B : ℤ) {q₁ q₂ : ℚ} (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) :
    ratToG B (q₁ * q₂) = ratToG B q₁ + ratToG B q₂ := by
  apply Prod.ext
  · dsimp only [ratToG, Prod.fst_add]
    rcases lt_or_gt_of_ne hq₁ with h1 | h1 <;> rcases lt_or_gt_of_ne hq₂ with h2 | h2
    · have hm : ¬ q₁ * q₂ < 0 := not_lt.mpr (mul_pos_of_neg_of_neg h1 h2).le
      simp [h1, h2, hm]; decide
    · have hm : q₁ * q₂ < 0 := mul_neg_of_neg_of_pos h1 h2
      have hn2 : ¬ q₂ < 0 := not_lt.mpr h2.le
      simp [h1, hn2, hm]
    · have hm : q₁ * q₂ < 0 := mul_neg_of_pos_of_neg h1 h2
      have hn1 : ¬ q₁ < 0 := not_lt.mpr h1.le
      simp [hn1, h2, hm]
    · have hm : ¬ q₁ * q₂ < 0 := not_lt.mpr (mul_pos h1 h2).le
      have hn1 : ¬ q₁ < 0 := not_lt.mpr h1.le
      have hn2 : ¬ q₂ < 0 := not_lt.mpr h2.le
      simp [hn1, hn2, hm]
  · ext p
    dsimp only [ratToG, Prod.snd_add, Pi.add_apply]
    have : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    rw [padicValRat.mul hq₁ hq₂, Int.cast_add]

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L948 (via LTS Wiki)
private lemma ratToG_sq (B : ℤ) {u : ℚ} (hu : u ≠ 0) : ratToG B (u ^ 2) = 0 := by
  rw [pow_two, ratToG_mul B hu hu, descentGroup_add_self]

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L951 (via LTS Wiki)
private lemma ratToG_one (B : ℤ) : ratToG B 1 = 0 := by
  have h := ratToG_sq B one_ne_zero
  simpa only [one_pow] using h

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L955 (via LTS Wiki)
private lemma ratToG_inv (B : ℤ) {q : ℚ} (hq : q ≠ 0) : ratToG B q⁻¹ = ratToG B q := by
  have h1 : ratToG B q + ratToG B q⁻¹ = 0 := by
    rw [← ratToG_mul B hq (inv_ne_zero hq), mul_inv_cancel₀ hq, ratToG_one]
  have h2 : ratToG B q + ratToG B q = 0 := descentGroup_add_self _
  exact add_left_cancel (h1.trans h2.symm)

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L961 (via LTS Wiki)
private lemma ratToG_div (B : ℤ) {q₁ q₂ : ℚ} (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) :
    ratToG B (q₁ / q₂) = ratToG B q₁ + ratToG B q₂ := by
  rw [div_eq_mul_inv, ratToG_mul B hq₁ (inv_ne_zero hq₂), ratToG_inv B hq₂]

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L965 (via LTS Wiki)
private noncomputable def descentFun (A B : ℤ) : (Ecurve A B).Point → DescentGroup B
  | 0 => 0
  | Point.some x _ _ => if x = 0 then ratToG B (B : ℚ) else ratToG B x

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L969 (via LTS Wiki)
private lemma descentFun_zero (A B : ℤ) : descentFun A B 0 = 0 := rfl

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L971 (via LTS Wiki)
private lemma descentFun_some {A B : ℤ} {x y : ℚ} (h : (Ecurve A B).Nonsingular x y) :
    descentFun A B (Point.some x y h) = if x = 0 then ratToG B (B : ℚ) else ratToG B x := rfl

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L974 (via LTS Wiki)
private lemma descentFun_add_pointT {A B : ℤ} (hB : B ≠ 0) (hD : A ^ 2 - 4 * B ≠ 0)
    (P : (Ecurve A B).Point) :
    descentFun A B (P + pointT A B hB hD) = descentFun A B P + descentFun A B (pointT A B hB hD) := by
  have hBQ : (B : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hB
  cases P with
  | zero =>
    rw [show (Point.zero : (Ecurve A B).Point) = 0 from rfl, zero_add]
    change descentFun A B (pointT A B hB hD) = 0 + descentFun A B (pointT A B hB hD)
    exact (zero_add _).symm
  | some x y h =>
    by_cases hx : x = 0
    · subst hx
      have hy : y = 0 := eq_zero_of_pow_eq_zero (n := 2) (by linear_combination Ecurve_point_eq h)
      subst hy
      have h0 : Point.some 0 0 h + pointT A B hB hD = 0 := by
        unfold pointT; exact Point.add_of_Y_eq rfl (by simp)
      rw [h0]
      change 0 = descentFun A B (Point.some 0 0 h) + descentFun A B (pointT A B hB hD)
      rw [show descentFun A B (Point.some 0 0 h) = ratToG B B from by rw [descentFun_some, if_pos rfl],
          show descentFun A B (pointT A B hB hD) = ratToG B B from by unfold pointT; rw [descentFun_some, if_pos rfl]]
      exact (descentGroup_add_self _).symm
    · rw [add_pointT_some hB hD h hx]
      have hBx : (B : ℚ) / x ≠ 0 := div_ne_zero hBQ hx
      rw [descentFun_some, if_neg hBx, descentFun_some, if_neg hx]
      unfold pointT
      rw [descentFun_some, if_pos rfl, ratToG_div B hBQ hx, add_comm]

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L1001 (via LTS Wiki)
private noncomputable def descentHom (A B : ℤ) (hB : B ≠ 0) (hD : A ^ 2 - 4 * B ≠ 0) :
    (Ecurve A B).Point →+ DescentGroup B where
  toFun := descentFun A B
  map_zero' := rfl
  map_add' P Q := by
    cases P with
    | zero =>
      rw [show (Point.zero : (Ecurve A B).Point) = 0 from rfl, zero_add]
      change descentFun A B Q = 0 + descentFun A B Q
      exact (zero_add _).symm
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero =>
        rw [show (Point.zero : (Ecurve A B).Point) = 0 from rfl, add_zero]
        change descentFun A B (Point.some x₁ y₁ h₁) = descentFun A B (Point.some x₁ y₁ h₁) + 0
        exact (add_zero _).symm
      | some x₂ y₂ h₂ =>
        by_cases hx₁ : x₁ = 0
        · subst hx₁
          have hy₁ : y₁ = 0 := eq_zero_of_pow_eq_zero (n := 2) (by linear_combination Ecurve_point_eq h₁)
          subst hy₁
          have hPT : Point.some 0 0 h₁ = pointT A B hB hD := rfl
          rw [hPT, add_comm, descentFun_add_pointT, add_comm]
        · by_cases hx₂ : x₂ = 0
          · subst hx₂
            have hy₂ : y₂ = 0 := eq_zero_of_pow_eq_zero (n := 2) (by linear_combination Ecurve_point_eq h₂)
            subst hy₂
            have hQT : Point.some 0 0 h₂ = pointT A B hB hD := rfl
            rw [hQT, descentFun_add_pointT]
          · by_cases hxy : x₁ = x₂ ∧ y₁ = (Ecurve A B).negY x₂ y₂
            · rw [Point.add_of_Y_eq hxy.1 hxy.2, descentFun_zero, descentFun_some, descentFun_some]
              simp only [if_neg hx₂, hxy.1, descentGroup_add_self]
            · rw [Point.add_some hxy, descentFun_some, descentFun_some, descentFun_some]
              have heq₁ := Ecurve_point_eq h₁
              have heq₂ := Ecurve_point_eq h₂
              set ℓ := (Ecurve A B).slope x₁ x₂ y₁ y₂
              set c := y₁ - ℓ * x₁
              set x₃ := (Ecurve A B).addX x₁ x₂ ℓ
              have ⟨_, hv2, hv3, _⟩ := vieta_relations heq₁ heq₂ hxy
              by_cases hx₃ : x₃ = 0
              · have hc0 : c = 0 := by
                  have hsq : c ^ 2 = 0 := by
                    dsimp only [c, x₃, ℓ] at hx₃ ⊢
                    rw [← hv3, hx₃, mul_zero]
                  exact eq_zero_of_pow_eq_zero hsq
                have hxB : x₁ * x₂ = (B : ℚ) := by
                  dsimp only [c, x₃, ℓ] at hx₃ hc0
                  rw [hx₃, hc0] at hv2; linarith
                simp only [if_pos hx₃, if_neg hx₁, if_neg hx₂]
                rw [← hxB, ratToG_mul B hx₁ hx₂]
              · have hc_ne : c ≠ 0 := by
                  intro hc0
                  have h0 : x₁ * x₂ * x₃ = 0 := by
                    dsimp only [c, x₃, ℓ] at hc0 ⊢
                    rw [hv3, hc0, zero_pow (by norm_num)]
                  exact mul_ne_zero (mul_ne_zero hx₁ hx₂) hx₃ h0
                simp only [if_neg hx₃, if_neg hx₁, if_neg hx₂]
                have hsum0 : ratToG B x₁ + ratToG B x₂ + ratToG B x₃ = 0 := by
                  rw [← ratToG_mul B hx₁ hx₂, ← ratToG_mul B (mul_ne_zero hx₁ hx₂) hx₃]
                  dsimp only [x₃, ℓ]
                  rw [hv3]
                  exact ratToG_sq B hc_ne
                have hdup : ratToG B x₃ + ratToG B x₃ = 0 := descentGroup_add_self _
                have hadd := congrArg (fun t => t + ratToG B x₃) hsum0
                simpa only [add_assoc, hdup, add_zero, zero_add] using hadd.symm

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L1067 (via LTS Wiki)
private lemma descentHom_apply (A B : ℤ) (hB : B ≠ 0) (hD : A ^ 2 - 4 * B ≠ 0)
    (P : (Ecurve A B).Point) :
    descentHom A B hB hD P = descentFun A B P := rfl

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L1071 (via LTS Wiki)
private lemma mem_dualIsoMap_range_of_descentHom_eq_zero {A B : ℤ}
    (hB : B ≠ 0) (hD : A ^ 2 - 4 * B ≠ 0)
    (P : (Ecurve A B).Point) (hP : descentHom A B hB hD P = 0) :
    ∃ Q : (Ecurve (-2 * A) (A ^ 2 - 4 * B)).Point, dualIsoMap A B hB hD Q = P := by
  have hDQ : (A : ℚ) ^ 2 - 4 * (B : ℚ) ≠ 0 := by exact_mod_cast hD
  have hD' : (-2 * A) ^ 2 - 4 * (A ^ 2 - 4 * B) ≠ 0 := by
    rw [show (-2 * A) ^ 2 - 4 * (A ^ 2 - 4 * B) = 16 * B by ring]
    exact mul_ne_zero (by norm_num) hB
  cases P with
  | zero => exact ⟨0, map_zero _⟩
  | some x y h =>
    by_cases hx : x = 0
    · subst hx
      have hy : y = 0 := eq_zero_of_pow_eq_zero (n := 2) (by linear_combination Ecurve_point_eq h)
      subst hy
      have hB0 : ratToG B (B : ℚ) = 0 := by
        rw [descentHom_apply, descentFun_some, if_pos rfl] at hP; exact hP
      have hB_pos : (0 : ℤ) < B := by
        have h1 : (if (B : ℚ) < 0 then (1 : ZMod 2) else 0) = 0 := congrArg Prod.fst hB0
        have hnot : ¬ (B : ℚ) < 0 := by
          intro hlt
          rw [if_pos hlt] at h1
          exact (by decide : (1 : ZMod 2) ≠ 0) h1
        have hge : (0 : ℚ) ≤ (B : ℚ) := not_lt.mp hnot
        have hgeZ : (0 : ℤ) ≤ B := by exact_mod_cast hge
        omega
      have hB_even : ∀ p : ℕ, p.Prime → 2 ∣ padicValNat p B.natAbs := by
        intro p hp
        by_cases hpd : p ∣ B.natAbs
        · have hmem : p ∈ B.natAbs.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hp, hpd, Int.natAbs_ne_zero.mpr hB⟩
          have hz : ((padicValRat p (B : ℚ) : ℤ) : ZMod 2) = 0 :=
            congrArg (fun f => f ⟨p, hmem⟩) (congrArg Prod.snd hB0)
          have hdvd : (2 : ℤ) ∣ padicValRat p (B : ℚ) :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hz
          rw [padicValRat.of_int] at hdvd
          exact Int.ofNat_dvd.mp hdvd
        · rw [padicValNat.eq_zero_of_not_dvd hpd]; exact dvd_zero 2
      obtain ⟨b, hb⟩ := exists_sq_of_even_padicValNat (Int.natAbs_ne_zero.mpr hB) hB_even
      have hB_eq : (B : ℚ) = (b : ℚ) ^ 2 := by
        have hBZ : B = (b : ℤ) ^ 2 := by
          have : (B.natAbs : ℤ) = B := Int.natAbs_of_nonneg hB_pos.le
          rw [← this, hb]; push_cast; rfl
        exact_mod_cast hBZ
      let X : ℚ := (A : ℚ) + 2 * (b : ℚ)
      have hX_ne : X ≠ 0 := by
        intro hX0
        have hA_eq : (A : ℚ) = -2 * (b : ℚ) := by dsimp only [X] at hX0; linarith
        apply hDQ
        rw [hA_eq, hB_eq]; ring
      have hQ_eq : (0 : ℚ) ^ 2 =
          X ^ 3 + ((-2 * A : ℤ) : ℚ) * X ^ 2 + ((A ^ 2 - 4 * B : ℤ) : ℚ) * X := by
        dsimp only [X]; push_cast; rw [hB_eq]; ring
      refine ⟨Point.some X 0 (Ecurve_nonsingular_of_eq hD hD' hQ_eq), ?_⟩
      simp only [dualIsoMap_apply, isoFun, dif_neg hX_ne, scaleIso_some, Point.some.injEq]
      constructor <;> ring
    · have hx0 : ratToG B x = 0 := by
        rw [descentHom_apply, descentFun_some, if_neg hx] at hP; exact hP
      have hx_pos : 0 < x := by
        have h1 : (if x < 0 then (1 : ZMod 2) else 0) = 0 := congrArg Prod.fst hx0
        have hnot : ¬ x < 0 := by
          intro hlt
          rw [if_pos hlt] at h1
          exact (by decide : (1 : ZMod 2) ≠ 0) h1
        exact lt_of_le_of_ne (not_lt.mp hnot) (Ne.symm hx)
      have heq := Ecurve_point_eq h
      set a : ℤ := x.num
      set b : ℕ := x.den
      have ha_pos : 0 < a := Rat.num_pos.mpr hx_pos
      have ha_ne : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha_pos.ne'
      have hb_ne : b ≠ 0 := x.den_nz
      have hcop : Nat.Coprime a.natAbs b := x.reduced
      have hsqQ : (y * (b : ℚ) ^ 2) ^ 2 =
          (((b : ℤ) * a * (a ^ 2 + A * a * (b : ℤ) + B * (b : ℤ) ^ 2) : ℤ) : ℚ) := by
        have hx_div : x = (a : ℚ) / (b : ℚ) := x.num_div_den.symm
        have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_ne
        push_cast
        have h1 : (y * (b : ℚ) ^ 2) ^ 2 = y ^ 2 * (b : ℚ) ^ 4 := by ring
        rw [h1, heq, hx_div]
        field_simp [hbQ]; try ring
      obtain ⟨s, _, hsZ⟩ := rat_sq_eq_int_exists hsqQ
      have hsN : s.natAbs ^ 2 =
          b * a.natAbs * (a ^ 2 + A * a * (b : ℤ) + B * (b : ℤ) ^ 2).natAbs := by
        have h1 := congrArg Int.natAbs hsZ
        simpa only [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast] using h1
      have hb_even : ∀ p : ℕ, p.Prime → 2 ∣ padicValNat p b := by
        intro p hp
        have : Fact p.Prime := ⟨hp⟩
        by_cases hpb : p ∣ b
        · have hpna : ¬ p ∣ a.natAbs := fun hpa =>
            hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
          have hpnq : ¬ p ∣ (a ^ 2 + A * a * (b : ℤ) + B * (b : ℤ) ^ 2).natAbs := by
            intro hpq
            have hZ1 : (p : ℤ) ∣ a ^ 2 + A * a * (b : ℤ) + B * (b : ℤ) ^ 2 :=
              Int.ofNat_dvd_left.mpr hpq
            have hZb : (p : ℤ) ∣ (b : ℤ) := Int.ofNat_dvd.mpr hpb
            have hZ2 : (p : ℤ) ∣ A * a * (b : ℤ) + B * (b : ℤ) ^ 2 :=
              dvd_add (dvd_mul_of_dvd_right hZb _)
                (dvd_mul_of_dvd_right (dvd_pow hZb (by norm_num)) _)
            have hZa2 : (p : ℤ) ∣ a ^ 2 := by
              have hsub := dvd_sub hZ1 hZ2
              have heq : a ^ 2 + A * a * (b : ℤ) + B * (b : ℤ) ^ 2 - (A * a * (b : ℤ) + B * (b : ℤ) ^ 2) = a ^ 2 := by ring
              rwa [heq] at hsub
            have hNa2 : p ∣ a.natAbs ^ 2 := by
              simpa only [Int.natAbs_pow] using Int.ofNat_dvd_left.mp hZa2
            exact hpna (hp.dvd_of_dvd_pow hNa2)
          have hq_ne : (a ^ 2 + A * a * (b : ℤ) + B * (b : ℤ) ^ 2).natAbs ≠ 0 := fun h0 =>
            hpnq (by rw [h0]; exact dvd_zero p)
          have hv := congrArg (padicValNat p) hsN
          rw [padicValNat.pow s.natAbs 2,
            padicValNat.mul (mul_ne_zero hb_ne ha_ne) hq_ne,
            padicValNat.mul hb_ne ha_ne,
            padicValNat.eq_zero_of_not_dvd hpna,
            padicValNat.eq_zero_of_not_dvd hpnq, add_zero, add_zero] at hv
          exact ⟨padicValNat p s.natAbs, hv.symm⟩
        · rw [padicValNat.eq_zero_of_not_dvd hpb]; exact dvd_zero 2
      have ha_even : ∀ p : ℕ, p.Prime → 2 ∣ padicValNat p a.natAbs := by
        intro p hp
        have : Fact p.Prime := ⟨hp⟩
        by_cases hpB : p ∣ B.natAbs
        · have hmem : p ∈ B.natAbs.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hp, hpB, Int.natAbs_ne_zero.mpr hB⟩
          have hz : ((padicValRat p x : ℤ) : ZMod 2) = 0 :=
            congrArg (fun f => f ⟨p, hmem⟩) (congrArg Prod.snd hx0)
          exact rat_padicVal_even_imp hp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hz)
        · by_cases hpa : p ∣ a.natAbs
          · have hpnb : ¬ p ∣ b := fun hpb =>
              hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
            have hpnq : ¬ p ∣ (a ^ 2 + A * a * (b : ℤ) + B * (b : ℤ) ^ 2).natAbs := by
              intro hpq
              have hZ1 : (p : ℤ) ∣ a ^ 2 + A * a * (b : ℤ) + B * (b : ℤ) ^ 2 :=
                Int.ofNat_dvd_left.mpr hpq
              have hZa : (p : ℤ) ∣ a := Int.ofNat_dvd_left.mpr hpa
              have hZ2 : (p : ℤ) ∣ a ^ 2 + A * a * (b : ℤ) :=
                dvd_add (dvd_pow hZa (by norm_num))
                  (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hZa A) _)
              have hZBb2 : (p : ℤ) ∣ B * (b : ℤ) ^ 2 := by
                have := dvd_sub hZ1 hZ2
                simpa only [add_sub_cancel_left] using this
              have hNBb2 : p ∣ B.natAbs * b ^ 2 := by
                simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using
                  Int.ofNat_dvd_left.mp hZBb2
              rcases hp.dvd_mul.mp hNBb2 with h1 | h2
              · exact hpB h1
              · exact hpnb (hp.dvd_of_dvd_pow h2)
            have hq_ne : (a ^ 2 + A * a * (b : ℤ) + B * (b : ℤ) ^ 2).natAbs ≠ 0 := fun h0 =>
              hpnq (by rw [h0]; exact dvd_zero p)
            have hv := congrArg (padicValNat p) hsN
            rw [padicValNat.pow s.natAbs 2,
              padicValNat.mul (mul_ne_zero hb_ne ha_ne) hq_ne,
              padicValNat.mul hb_ne ha_ne,
              padicValNat.eq_zero_of_not_dvd hpnb,
              padicValNat.eq_zero_of_not_dvd hpnq, zero_add, add_zero] at hv
            exact ⟨padicValNat p s.natAbs, hv.symm⟩
          · rw [padicValNat.eq_zero_of_not_dvd hpa]; exact dvd_zero 2
      obtain ⟨m, hm⟩ := exists_sq_of_even_padicValNat ha_ne ha_even
      obtain ⟨n, hn⟩ := exists_sq_of_even_padicValNat hb_ne hb_even
      let u : ℚ := (m : ℚ) / (n : ℚ)
      have hx_sq : x = u ^ 2 := by
        have haZ : a = (m : ℤ) ^ 2 := by
          have : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg ha_pos.le
          rw [← this, hm]; push_cast; rfl
        have haQ : (a : ℚ) = (m : ℚ) ^ 2 := by exact_mod_cast haZ
        have hbQ : (b : ℚ) = (n : ℚ) ^ 2 := by exact_mod_cast hn
        have hx_div : x = (a : ℚ) / (b : ℚ) := x.num_div_den.symm
        rw [hx_div, haQ, hbQ]
        dsimp only [u]; rw [div_pow]
      have hu_ne : u ≠ 0 := fun h0 => hx (by rw [hx_sq, h0, zero_pow (by norm_num)])
      let w : ℚ := y / u
      have hw : w ^ 2 = u ^ 4 + (A : ℚ) * u ^ 2 + (B : ℚ) := by
        have h1 : (y / u) ^ 2 = y ^ 2 / u ^ 2 := div_pow y u 2
        dsimp only [w]
        rw [h1, heq, hx_sq]
        field_simp [hu_ne]; try ring
      let X : ℚ := (A : ℚ) + 2 * u ^ 2 + 2 * w
      let Y : ℚ := 2 * u * X
      have hX_ne : X ≠ 0 := by
        intro hX0
        have h2w : 2 * w = -((A : ℚ) + 2 * u ^ 2) := by dsimp only [X] at hX0; linarith
        apply hDQ
        have hsq : (2 * w) ^ 2 = (-((A : ℚ) + 2 * u ^ 2)) ^ 2 := congrArg (· ^ 2) h2w
        linear_combination 4 * hw - hsq
      have hQ_eq : Y ^ 2 =
          X ^ 3 + ((-2 * A : ℤ) : ℚ) * X ^ 2 + ((A ^ 2 - 4 * B : ℤ) : ℚ) * X := by
        dsimp only [Y, X]; push_cast
        linear_combination -4 * ((A : ℚ) + 2 * u ^ 2 + 2 * w) * hw
      refine ⟨Point.some X Y (Ecurve_nonsingular_of_eq hD hD' hQ_eq), ?_⟩
      simp only [dualIsoMap_apply, isoFun, dif_neg hX_ne, scaleIso_some, Point.some.injEq]
      push_cast
      constructor
      · dsimp only [Y]; rw [hx_sq]; field_simp [hX_ne]; try ring
      · apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (8 : ℚ) ≠ 0) (pow_ne_zero 2 hX_ne))
        have hL : (8 * X ^ 2) * (Y * (X ^ 2 - ((A : ℚ) ^ 2 - 4 * (B : ℚ))) / X ^ 2 / 8) =
            2 * u * X * (X ^ 2 - ((A : ℚ) ^ 2 - 4 * (B : ℚ))) := by
          dsimp only [Y]; field_simp [hX_ne]; try ring
        have hR : (8 * X ^ 2) * y = 8 * X ^ 2 * (u * w) := by
          dsimp only [w]; rw [mul_div_cancel₀ _ hu_ne]
        rw [hL, hR]
        dsimp only [X]
        linear_combination -8 * u * ((A : ℚ) + 2 * u ^ 2 + 2 * w) * hw

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L1272 (via LTS Wiki)
private lemma exists_coset_reps_two {A B : ℤ} (hB : B ≠ 0) (hD : A ^ 2 - 4 * B ≠ 0) :
    ∃ Qset : Finset (Ecurve A B).Point,
      ∀ P : (Ecurve A B).Point, ∃ Q ∈ Qset, ∃ R : (Ecurve A B).Point, P = Q + (2 : ℕ) • R := by
  classical
  let α := descentHom A B hB hD
  let A' : ℤ := -2 * A
  let B' : ℤ := A ^ 2 - 4 * B
  have hD' : A' ^ 2 - 4 * B' ≠ 0 := by
    dsimp only [A', B']
    rw [show (-2 * A) ^ 2 - 4 * (A ^ 2 - 4 * B) = 16 * B by ring]
    exact mul_ne_zero (by norm_num) hB
  let α' := descentHom A' B' hD hD'
  let pickA : DescentGroup B → (Ecurve A B).Point := fun g =>
    if h : ∃ P : (Ecurve A B).Point, α P = g then h.choose else 0
  let pickB : DescentGroup B' → (Ecurve A' B').Point := fun g =>
    if h : ∃ Q : (Ecurve A' B').Point, α' Q = g then h.choose else 0
  let SA : Finset (Ecurve A B).Point := Finset.univ.image pickA
  let SB : Finset (Ecurve A' B').Point := Finset.univ.image pickB
  let Qset : Finset (Ecurve A B).Point :=
    (SA ×ˢ SB).image (fun p => p.1 + dualIsoMap A B hB hD p.2)
  refine ⟨Qset, fun P => ?_⟩
  have hhexA : ∃ P' : (Ecurve A B).Point, α P' = α P := ⟨P, rfl⟩
  let s : (Ecurve A B).Point := pickA (α P)
  have hs_mem : s ∈ SA := Finset.mem_image.mpr ⟨α P, Finset.mem_univ _, rfl⟩
  have hs_eq : α s = α P := by
    dsimp only [s, pickA]
    rw [dif_pos hhexA]
    exact hhexA.choose_spec
  have hkerA : α (P - s) = 0 := by rw [map_sub, hs_eq, sub_self]
  obtain ⟨Q₀, hQ₀⟩ := mem_dualIsoMap_range_of_descentHom_eq_zero hB hD (P - s) hkerA
  have hhexB : ∃ Q' : (Ecurve A' B').Point, α' Q' = α' Q₀ := ⟨Q₀, rfl⟩
  let t : (Ecurve A' B').Point := pickB (α' Q₀)
  have ht_mem : t ∈ SB := Finset.mem_image.mpr ⟨α' Q₀, Finset.mem_univ _, rfl⟩
  have ht_eq : α' t = α' Q₀ := by
    dsimp only [t, pickB]
    rw [dif_pos hhexB]
    exact hhexB.choose_spec
  have hkerB : α' (Q₀ - t) = 0 := by rw [map_sub, ht_eq, sub_self]
  obtain ⟨R₀, hR₀⟩ := mem_dualIsoMap_range_of_descentHom_eq_zero hD hD' (Q₀ - t) hkerB
  let R : (Ecurve A B).Point :=
    scaleIso (show -2 * (-2 * A) = 4 * A by ring)
      (show (-2 * A) ^ 2 - 4 * (A ^ 2 - 4 * B) = 16 * B by ring) R₀
  have hR_iso : isoMap A B hB hD R = Q₀ - t := by
    dsimp only [R]
    rw [isoMap_scaleIso hB hD R₀]
    exact hR₀
  refine ⟨s + dualIsoMap A B hB hD t,
    Finset.mem_image.mpr ⟨(s, t), Finset.mem_product.mpr ⟨hs_mem, ht_mem⟩, rfl⟩, R, ?_⟩
  have hQ0_eq : Q₀ = t + isoMap A B hB hD R := by
    rw [hR_iso]; abel
  have hP_eq : P = s + dualIsoMap A B hB hD Q₀ := by
    rw [hQ₀]; abel
  rw [hP_eq, hQ0_eq, map_add, dualIsoMap_comp_isoMap hB hD R, add_assoc]

/- ### Section 5: Multiplicative naive height, Northcott, translation, and duplication bounds -/

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L1328 (via LTS Wiki)
private def height {A B : ℤ} : (Ecurve A B).Point → ℕ
  | 0 => 1
  | Point.some x _ _ => max x.num.natAbs x.den

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L1332 (via LTS Wiki)
private lemma one_le_height {A B : ℤ} (P : (Ecurve A B).Point) : 1 ≤ height P := by
  cases P with
  | zero => exact le_rfl
  | some x _ _ => exact le_trans x.pos (le_max_right _ _)

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L1337 (via LTS Wiki)
private lemma height_finite {A B : ℤ} (M : ℕ) :
    {P : (Ecurve A B).Point | height P ≤ M}.Finite := by
  classical
  let ratSet : Set ℚ := {x : ℚ | max x.num.natAbs x.den ≤ M}
  have hrat_fin : ratSet.Finite := by
    let box : Set (ℤ × ℕ) := Set.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Set.Icc 0 M
    have hbox_fin : box.Finite := (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
    have hpre : ((fun x : ℚ => (x.num, x.den)) ⁻¹' box).Finite :=
      Set.Finite.preimage
        (fun x₁ _ x₂ _ h => Rat.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
        hbox_fin
    refine hpre.subset fun x hx => ?_
    have h1 : x.num.natAbs ≤ M := le_trans (le_max_left _ _) hx
    have h2 : x.den ≤ M := le_trans (le_max_right _ _) hx
    have h1z : (x.num.natAbs : ℤ) ≤ (M : ℤ) := Int.ofNat_le.mpr h1
    exact ⟨⟨by rcases Int.natAbs_eq x.num with h | h <;> linarith,
            by rcases Int.natAbs_eq x.num with h | h <;> linarith⟩,
           ⟨Nat.zero_le _, h2⟩⟩
  let xCoord : (Ecurve A B).Point → Option ℚ
    | 0 => none
    | Point.some x _ _ => some x
  have himg_fin : (xCoord '' {P : (Ecurve A B).Point | height P ≤ M}).Finite := by
    refine (hrat_fin.image some |>.union (Set.finite_singleton none)).subset ?_
    rintro _ ⟨P, hP, rfl⟩
    cases P with
    | zero => exact Or.inr rfl
    | some x _ _ => exact Or.inl ⟨x, hP, rfl⟩
  have hfiber_fin : ∀ o : Option ℚ, (xCoord ⁻¹' {o}).Finite := by
    intro o
    cases o with
    | none =>
      refine (Set.finite_singleton (0 : (Ecurve A B).Point)).subset ?_
      intro P hP
      cases P with
      | zero => rfl
      | some _ _ _ => simp [xCoord] at hP
    | some x =>
      by_cases hne : (xCoord ⁻¹' {some x}).Nonempty
      · obtain ⟨P₀, hP₀⟩ := hne
        refine ((Set.finite_singleton (-P₀)).insert P₀).subset ?_
        intro P hP
        cases P₀ with
        | zero => simp [xCoord] at hP₀
        | some x₀ y₀ _ =>
          cases P with
          | zero => simp [xCoord] at hP
          | some x₁ y₁ _ =>
            simp only [Set.mem_preimage, Set.mem_singleton_iff, xCoord, Option.some.injEq] at hP₀ hP
            have hx_eq : x₁ = x₀ := hP.trans hP₀.symm
            exact Point.X_eq_iff.mp hx_eq
      · rw [Set.not_nonempty_iff_eq_empty.mp hne]
        exact Set.finite_empty
  have hsub : {P : (Ecurve A B).Point | height P ≤ M} ⊆
      ⋃ o ∈ xCoord '' {P : (Ecurve A B).Point | height P ≤ M}, xCoord ⁻¹' {o} := fun P hP =>
    Set.mem_biUnion ⟨P, hP, rfl⟩ rfl
  exact (himg_fin.biUnion fun o _ => hfiber_fin o).subset hsub

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L1394 (via LTS Wiki)
private lemma height_add_le {A B : ℤ} (Q : (Ecurve A B).Point) :
    ∃ C : ℕ, ∀ P : (Ecurve A B).Point, height (P + Q) ≤ C * height P ^ 2 := by
  cases Q with
  | zero =>
    refine ⟨1, fun P => ?_⟩
    rw [show (Point.zero : (Ecurve A B).Point) = 0 from rfl, add_zero, one_mul, pow_two]
    exact Nat.le_mul_of_pos_right _ (one_le_height P)
  | some x₀ y₀ h₀ =>
    have heq₀ := Ecurve_point_eq h₀
    let D : ℕ := x₀.den * y₀.den
    have hD_pos : 0 < D := Nat.mul_pos x₀.pos y₀.pos
    have hDQ : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    let a₀ : ℤ := x₀.num * (y₀.den : ℤ)
    let c₀ : ℤ := y₀.num * (x₀.den : ℤ)
    have hx₀_eq : x₀ = (a₀ : ℚ) / (D : ℚ) := by
      have hdy : (y₀.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y₀.den_nz
      have hdx : (x₀.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x₀.den_nz
      calc x₀ = (x₀.num : ℚ) / (x₀.den : ℚ) := x₀.num_div_den.symm
        _ = (a₀ : ℚ) / (D : ℚ) := by
            dsimp only [a₀, D]; push_cast
            rw [div_eq_div_iff hdx (mul_ne_zero hdx hdy)]; ring
    have hy₀_eq : y₀ = (c₀ : ℚ) / (D : ℚ) := by
      have hdy : (y₀.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y₀.den_nz
      have hdx : (x₀.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x₀.den_nz
      calc y₀ = (y₀.num : ℚ) / (y₀.den : ℚ) := y₀.num_div_den.symm
        _ = (c₀ : ℚ) / (D : ℚ) := by
            dsimp only [c₀, D]; push_cast
            rw [div_eq_div_iff hdy (mul_ne_zero hdx hdy)]; ring
    let K_s : ℕ := 1 + A.natAbs + B.natAbs
    let C_num : ℕ :=
      (a₀.natAbs + B.natAbs * D) * (D + a₀.natAbs) +
        2 * A.natAbs * a₀.natAbs * D + 2 * K_s * c₀.natAbs * D
    let C_den : ℕ := (D + a₀.natAbs) ^ 2
    let C₀ : ℕ := max (max C_num C_den) (max (height (Point.some x₀ y₀ h₀))
      (height (Point.some x₀ y₀ h₀ + Point.some x₀ y₀ h₀))) + 1
    refine ⟨C₀, fun P => ?_⟩
    cases P with
    | zero =>
      rw [show (Point.zero : (Ecurve A B).Point) = 0 from rfl, zero_add]
      have h1 : height (Point.some x₀ y₀ h₀) ≤ C₀ := by
        dsimp only [C₀]; omega
      simpa [height] using h1
    | some x y h =>
      by_cases hx : x = x₀
      · have hPor : Point.some x y h = Point.some x₀ y₀ h₀ ∨
            Point.some x y h = -Point.some x₀ y₀ h₀ := Point.X_eq_iff.mp hx
        rcases hPor with hPeq | hPeq
        · rw [hPeq]
          have hle1 : height (Point.some x₀ y₀ h₀ + Point.some x₀ y₀ h₀) ≤ C₀ := by
            dsimp only [C₀]; omega
          have hpos : 1 ≤ height (Point.some x₀ y₀ h₀) ^ 2 :=
            one_le_pow₀ (one_le_height _)
          calc height (Point.some x₀ y₀ h₀ + Point.some x₀ y₀ h₀)
              ≤ C₀ := hle1
            _ = C₀ * 1 := (mul_one C₀).symm
            _ ≤ C₀ * height (Point.some x₀ y₀ h₀) ^ 2 := Nat.mul_le_mul_left C₀ hpos
        · rw [hPeq, neg_add_cancel]
          have hpos : 1 ≤ height (-Point.some x₀ y₀ h₀) ^ 2 :=
            one_le_pow₀ (one_le_height _)
          have hC1 : 1 ≤ C₀ := by dsimp only [C₀]; omega
          simpa [height] using Nat.mul_le_mul hC1 hpos
      · have heq := Ecurve_point_eq h
        set a : ℤ := x.num
        set b : ℕ := x.den
        set H : ℕ := max a.natAbs b
        have ha_le : a.natAbs ≤ H := le_max_left _ _
        have hb_le : b ≤ H := le_max_right _ _
        have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
        have hsqQ : (y * (b : ℚ) ^ 2) ^ 2 =
            (((b : ℤ) * a * (a ^ 2 + A * a * (b : ℤ) + B * (b : ℤ) ^ 2) : ℤ) : ℚ) := by
          have hx_div : x = (a : ℚ) / (b : ℚ) := x.num_div_den.symm
          push_cast
          have h1 : (y * (b : ℚ) ^ 2) ^ 2 = y ^ 2 * (b : ℚ) ^ 4 := by ring
          rw [h1, heq, hx_div]
          field_simp [hbQ]; try ring
        obtain ⟨s, hsQ, hsZ⟩ := rat_sq_eq_int_exists hsqQ
        have hy_eq : y = (s : ℚ) / (b : ℚ) ^ 2 := by
          rw [hsQ, mul_div_cancel_right₀ _ (pow_ne_zero 2 hbQ)]
        have hs_le : s.natAbs ≤ K_s * H ^ 2 := by
          have hs_sq_le : s.natAbs ^ 2 ≤ (K_s * H ^ 2) ^ 2 := by
            have hpoly_le : (a ^ 2 + A * a * (b : ℤ) + B * (b : ℤ) ^ 2).natAbs ≤ K_s * H ^ 2 := by
              have htri : (a ^ 2 + A * a * (b : ℤ) + B * (b : ℤ) ^ 2).natAbs ≤
                  (a ^ 2).natAbs + (A * a * (b : ℤ)).natAbs + (B * (b : ℤ) ^ 2).natAbs :=
                (Int.natAbs_add_le _ _).trans (Nat.add_le_add_right (Int.natAbs_add_le _ _) _)
              have ht1 : (a ^ 2).natAbs ≤ H ^ 2 := by
                rw [Int.natAbs_pow]; exact Nat.pow_le_pow_left ha_le 2
              have ht2 : (A * a * (b : ℤ)).natAbs ≤ A.natAbs * H ^ 2 := by
                rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, pow_two, mul_assoc]
                exact Nat.mul_le_mul_left A.natAbs (Nat.mul_le_mul ha_le hb_le)
              have ht3 : (B * (b : ℤ) ^ 2).natAbs ≤ B.natAbs * H ^ 2 := by
                rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
                exact Nat.mul_le_mul_left B.natAbs (Nat.pow_le_pow_left hb_le 2)
              have hexp : K_s * H ^ 2 = H ^ 2 + A.natAbs * H ^ 2 + B.natAbs * H ^ 2 := by
                dsimp only [K_s]; ring
              omega
            have hsN : s.natAbs ^ 2 =
                b * a.natAbs * (a ^ 2 + A * a * (b : ℤ) + B * (b : ℤ) ^ 2).natAbs := by
              have h1 := congrArg Int.natAbs hsZ
              simpa only [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast] using h1
            have hba_le : b * a.natAbs ≤ H ^ 2 := by
              rw [pow_two]; exact Nat.mul_le_mul hb_le ha_le
            have hK1 : 1 ≤ K_s := by dsimp only [K_s]; omega
            calc s.natAbs ^ 2
                = (b * a.natAbs) * (a ^ 2 + A * a * (b : ℤ) + B * (b : ℤ) ^ 2).natAbs := hsN
              _ ≤ H ^ 2 * (K_s * H ^ 2) := Nat.mul_le_mul hba_le hpoly_le
              _ ≤ K_s * (K_s * H ^ 4) := by
                  have : H ^ 2 * (K_s * H ^ 2) = 1 * (K_s * H ^ 4) := by ring
                  rw [this]
                  exact Nat.mul_le_mul_right _ hK1
              _ = (K_s * H ^ 2) ^ 2 := by ring
          by_contra hlt
          have hstep : K_s * H ^ 2 + 1 ≤ s.natAbs := by omega
          have hsq : (K_s * H ^ 2 + 1) ^ 2 ≤ s.natAbs ^ 2 := Nat.pow_le_pow_left hstep 2
          have hexp : (K_s * H ^ 2 + 1) ^ 2 = (K_s * H ^ 2) ^ 2 + 2 * (K_s * H ^ 2) + 1 := by ring
          omega
        have hsub : x - x₀ ≠ 0 := sub_ne_zero.mpr hx
        have hxadd_alt : (Ecurve A B).addX x x₀ ((Ecurve A B).slope x x₀ y y₀) =
            ((x * x₀ + (B : ℚ)) * (x + x₀) + 2 * (A : ℚ) * x * x₀ - 2 * y * y₀) /
              (x - x₀) ^ 2 := by
          rw [WeierstrassCurve.Affine.slope_of_X_ne hx, Ecurve_addX]
          apply mul_left_cancel₀ (pow_ne_zero 2 hsub)
          have hL : (x - x₀) ^ 2 * (((y - y₀) / (x - x₀)) ^ 2 - (A : ℚ) - x - x₀) =
              (y - y₀) ^ 2 - ((A : ℚ) + x + x₀) * (x - x₀) ^ 2 := by
            field_simp [hsub]; try ring
          have hR : (x - x₀) ^ 2 *
              (((x * x₀ + (B : ℚ)) * (x + x₀) + 2 * (A : ℚ) * x * x₀ - 2 * y * y₀) /
                (x - x₀) ^ 2) =
              (x * x₀ + (B : ℚ)) * (x + x₀) + 2 * (A : ℚ) * x * x₀ - 2 * y * y₀ :=
            mul_div_cancel₀ _ (pow_ne_zero 2 hsub)
          rw [hL, hR]
          linear_combination heq + heq₀
        let N : ℤ := (a * a₀ + B * (b : ℤ) * (D : ℤ)) * (a * (D : ℤ) + a₀ * (b : ℤ)) +
          2 * A * a * a₀ * (b : ℤ) * (D : ℤ) - 2 * s * c₀ * (D : ℤ)
        let M : ℤ := (a * (D : ℤ) - a₀ * (b : ℤ)) ^ 2
        have hM_ne : M ≠ 0 := by
          intro hM0
          have hlin : a * (D : ℤ) = a₀ * (b : ℤ) := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hM0)
          apply hx
          rw [← x.num_div_den, hx₀_eq]
          have hlinQ : (a : ℚ) * (D : ℚ) = (a₀ : ℚ) * (b : ℚ) := by exact_mod_cast hlin
          exact (div_eq_div_iff hbQ hDQ).mpr hlinQ
        have hxadd_NM : (Ecurve A B).addX x x₀ ((Ecurve A B).slope x x₀ y y₀) =
            (N : ℚ) / (M : ℚ) := by
          rw [hxadd_alt]
          have hx_div : x = (a : ℚ) / (b : ℚ) := x.num_div_den.symm
          have hMQ : (M : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hM_ne
          rw [div_eq_div_iff (pow_ne_zero 2 hsub) hMQ, hx_div, hx₀_eq, hy_eq, hy₀_eq]
          dsimp only [N, M]
          push_cast
          field_simp [hbQ, hDQ]
        have hN_le : N.natAbs ≤ C_num * H ^ 2 := by
          have h1 : N.natAbs ≤
              ((a * a₀ + B * (b : ℤ) * (D : ℤ)) * (a * (D : ℤ) + a₀ * (b : ℤ))).natAbs +
              (2 * A * a * a₀ * (b : ℤ) * (D : ℤ)).natAbs +
              (2 * s * c₀ * (D : ℤ)).natAbs := by
            dsimp only [N]
            exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add_right (Int.natAbs_add_le _ _) _)
          have h2 : (a * a₀ + B * (b : ℤ) * (D : ℤ)).natAbs ≤ (a₀.natAbs + B.natAbs * D) * H := by
            have ht : (a * a₀ + B * (b : ℤ) * (D : ℤ)).natAbs ≤
                (a * a₀).natAbs + (B * (b : ℤ) * (D : ℤ)).natAbs := Int.natAbs_add_le _ _
            have ha1 : (a * a₀).natAbs ≤ a₀.natAbs * H := by
              rw [Int.natAbs_mul, mul_comm]; exact Nat.mul_le_mul_left _ ha_le
            have hb1 : (B * (b : ℤ) * (D : ℤ)).natAbs ≤ B.natAbs * D * H := by
              rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
              have : B.natAbs * b * D = B.natAbs * D * b := by ring
              rw [this]; exact Nat.mul_le_mul_left _ hb_le
            have hexp : (a₀.natAbs + B.natAbs * D) * H = a₀.natAbs * H + B.natAbs * D * H := by
              ring
            omega
          have h3 : (a * (D : ℤ) + a₀ * (b : ℤ)).natAbs ≤ (D + a₀.natAbs) * H := by
            have ht : (a * (D : ℤ) + a₀ * (b : ℤ)).natAbs ≤
                (a * (D : ℤ)).natAbs + (a₀ * (b : ℤ)).natAbs := Int.natAbs_add_le _ _
            have ha1 : (a * (D : ℤ)).natAbs ≤ D * H := by
              rw [Int.natAbs_mul, Int.natAbs_natCast, mul_comm]; exact Nat.mul_le_mul_left _ ha_le
            have hb1 : (a₀ * (b : ℤ)).natAbs ≤ a₀.natAbs * H := by
              rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_le_mul_left _ hb_le
            have hexp : (D + a₀.natAbs) * H = D * H + a₀.natAbs * H := by ring
            omega
          have h4 : ((a * a₀ + B * (b : ℤ) * (D : ℤ)) * (a * (D : ℤ) + a₀ * (b : ℤ))).natAbs ≤
              (a₀.natAbs + B.natAbs * D) * (D + a₀.natAbs) * H ^ 2 := by
            rw [Int.natAbs_mul]
            calc (a * a₀ + B * (b : ℤ) * (D : ℤ)).natAbs * (a * (D : ℤ) + a₀ * (b : ℤ)).natAbs
                ≤ ((a₀.natAbs + B.natAbs * D) * H) * ((D + a₀.natAbs) * H) :=
                  Nat.mul_le_mul h2 h3
              _ = (a₀.natAbs + B.natAbs * D) * (D + a₀.natAbs) * H ^ 2 := by ring
          have h5 : (2 * A * a * a₀ * (b : ℤ) * (D : ℤ)).natAbs ≤
              2 * A.natAbs * a₀.natAbs * D * H ^ 2 := by
            simp only [Int.natAbs_mul, Int.natAbs_natCast]
            norm_num
            have hre : 2 * A.natAbs * a.natAbs * a₀.natAbs * b * D =
                (2 * A.natAbs * a₀.natAbs * D) * (a.natAbs * b) := by ring
            rw [hre, pow_two]
            exact Nat.mul_le_mul_left _ (Nat.mul_le_mul ha_le hb_le)
          have h6 : (2 * s * c₀ * (D : ℤ)).natAbs ≤ 2 * K_s * c₀.natAbs * D * H ^ 2 := by
            simp only [Int.natAbs_mul, Int.natAbs_natCast]
            norm_num
            have hre : 2 * s.natAbs * c₀.natAbs * D = (2 * c₀.natAbs * D) * s.natAbs := by ring
            have hre2 : 2 * K_s * c₀.natAbs * D * H ^ 2 =
                (2 * c₀.natAbs * D) * (K_s * H ^ 2) := by ring
            rw [hre, hre2]
            exact Nat.mul_le_mul_left _ hs_le
          have hexp : C_num * H ^ 2 =
              (a₀.natAbs + B.natAbs * D) * (D + a₀.natAbs) * H ^ 2 +
              2 * A.natAbs * a₀.natAbs * D * H ^ 2 +
              2 * K_s * c₀.natAbs * D * H ^ 2 := by dsimp only [C_num]; ring
          omega
        have hM_le : M.natAbs ≤ C_den * H ^ 2 := by
          have hlin : (a * (D : ℤ) - a₀ * (b : ℤ)).natAbs ≤ (D + a₀.natAbs) * H := by
            have ht : (a * (D : ℤ) - a₀ * (b : ℤ)).natAbs ≤
                (a * (D : ℤ)).natAbs + (a₀ * (b : ℤ)).natAbs := Int.natAbs_sub_le _ _
            have ha1 : (a * (D : ℤ)).natAbs ≤ D * H := by
              rw [Int.natAbs_mul, Int.natAbs_natCast, mul_comm]; exact Nat.mul_le_mul_left _ ha_le
            have hb1 : (a₀ * (b : ℤ)).natAbs ≤ a₀.natAbs * H := by
              rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_le_mul_left _ hb_le
            have hexp : (D + a₀.natAbs) * H = D * H + a₀.natAbs * H := by ring
            omega
          dsimp only [M, C_den]
          rw [Int.natAbs_pow, ← mul_pow]
          exact Nat.pow_le_pow_left hlin 2
        rw [Point.add_of_X_ne hx]
        dsimp only [height]
        obtain ⟨hnum_le, hden_le⟩ := rat_num_den_le_of_eq_div hM_ne hxadd_NM
        have hCnum : C_num ≤ C₀ := by dsimp only [C₀]; omega
        have hCden : C_den ≤ C₀ := by dsimp only [C₀]; omega
        exact max_le
          (hnum_le.trans (hN_le.trans (Nat.mul_le_mul_right _ hCnum)))
          (hden_le.trans (hM_le.trans (Nat.mul_le_mul_right _ hCden)))

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L1622 (via LTS Wiki)
private lemma resultant_identity_a (A B a b : ℤ) :
    (4 * (A ^ 2 - 4 * B) * a ^ 3 - 8 * A * B * a ^ 2 * b - 12 * B ^ 2 * a * b ^ 2) *
        (a ^ 2 - B * b ^ 2) ^ 2 +
      (2 * A * B * a ^ 3 - 5 * B ^ 2 * a ^ 2 * b - A * B ^ 2 * a * b ^ 2 + 3 * B ^ 3 * b ^ 3) *
        (4 * a * b * (a ^ 2 + A * a * b + B * b ^ 2)) =
      4 * (A ^ 2 - 4 * B) * a ^ 7 := by
  ring

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L1630 (via LTS Wiki)
private lemma resultant_identity_b (A B a b : ℤ) :
    (-12 * a ^ 2 * b - 8 * A * a * b ^ 2 + 4 * (A ^ 2 - 4 * B) * b ^ 3) *
        (a ^ 2 - B * b ^ 2) ^ 2 +
      (3 * a ^ 3 - A * a ^ 2 * b - 5 * B * a * b ^ 2 + 2 * A * B * b ^ 3) *
        (4 * a * b * (a ^ 2 + A * a * b + B * b ^ 2)) =
      4 * (A ^ 2 - 4 * B) * B ^ 2 * b ^ 7 := by
  ring

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L1638 (via LTS Wiki)
private lemma height_two_nsmul_ge {A B : ℤ} (hB : B ≠ 0) (hD : A ^ 2 - 4 * B ≠ 0) :
    ∃ C₂ : ℕ, 0 < C₂ ∧ ∀ P : (Ecurve A B).Point, height P ^ 4 ≤ C₂ * height ((2 : ℕ) • P) := by
  let Dabs : ℕ := (4 * (A ^ 2 - 4 * B)).natAbs
  let R : ℕ := (4 * (A ^ 2 - 4 * B) * B ^ 2).natAbs
  have hDabs_pos : 0 < Dabs := Int.natAbs_pos.mpr (mul_ne_zero (by norm_num) hD)
  have hR_pos : 0 < R :=
    Int.natAbs_pos.mpr (mul_ne_zero (mul_ne_zero (by norm_num) hD) (pow_ne_zero 2 hB))
  let K₁ : ℕ := Dabs + 8 * A.natAbs * B.natAbs + 12 * B.natAbs ^ 2 +
    2 * A.natAbs * B.natAbs + 5 * B.natAbs ^ 2 + A.natAbs * B.natAbs ^ 2 + 3 * B.natAbs ^ 3
  let K₂ : ℕ := 12 + 8 * A.natAbs + Dabs +
    3 + A.natAbs + 5 * B.natAbs + 2 * A.natAbs * B.natAbs
  let C₂ : ℕ := max (max K₁ K₂ * R) ((max 1 B.natAbs) ^ 4) + 1
  refine ⟨C₂, by dsimp only [C₂]; omega, fun P => ?_⟩
  rw [two_nsmul]
  cases P with
  | zero =>
    have h1 : 1 ≤ C₂ := by dsimp only [C₂]; omega
    rw [show (Point.zero : (Ecurve A B).Point) = 0 from rfl, add_zero]
    simpa [height] using h1
  | some x y h =>
    have heq := Ecurve_point_eq h
    set a : ℤ := x.num
    set b : ℕ := x.den
    set H : ℕ := max a.natAbs b
    have ha_le : a.natAbs ≤ H := le_max_left _ _
    have hb_le : b ≤ H := le_max_right _ _
    have hH_pos : 1 ≤ H := le_trans x.pos hb_le
    have hcop : Nat.Coprime a.natAbs b := x.reduced
    by_cases hy : y = 0
    · subst hy
      rw [Point.add_self_of_Y_eq (by simp)]
      have hH_le : H ≤ max 1 B.natAbs := by
        by_cases hx0 : x = 0
        · have ha0 : a = 0 := by dsimp only [a]; rw [hx0]; rfl
          have hb1 : b = 1 := by dsimp only [b]; rw [hx0]; rfl
          dsimp only [H]; rw [ha0, Int.natAbs_zero, hb1]; omega
        · have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
          have hx_div : x = (a : ℚ) / (b : ℚ) := x.num_div_den.symm
          have hqQ : x ^ 2 + (A : ℚ) * x + (B : ℚ) = 0 := by
            have h0 : x * (x ^ 2 + (A : ℚ) * x + (B : ℚ)) = 0 := by linear_combination -heq
            exact (mul_eq_zero.mp h0).resolve_left hx0
          have hqZ : a ^ 2 + A * a * (b : ℤ) + B * (b : ℤ) ^ 2 = 0 := by
            have h1 : ((a ^ 2 + A * a * (b : ℤ) + B * (b : ℤ) ^ 2 : ℤ) : ℚ) = 0 := by
              push_cast
              have hmul := congrArg (fun t => (b : ℚ) ^ 2 * t) hqQ
              rw [hx_div] at hmul
              have hL : (b : ℚ) ^ 2 * (((a : ℚ) / (b : ℚ)) ^ 2 +
                  (A : ℚ) * ((a : ℚ) / (b : ℚ)) + (B : ℚ)) =
                  (a : ℚ) ^ 2 + (A : ℚ) * (a : ℚ) * (b : ℚ) + (B : ℚ) * (b : ℚ) ^ 2 := by
                field_simp [hbQ]; try ring
              rw [hL, mul_zero] at hmul
              exact hmul
            exact_mod_cast h1
          have hb_dvd : (b : ℤ) ∣ a ^ 2 :=
            ⟨-(A * a + B * (b : ℤ)), by linear_combination hqZ⟩
          have hb_dvdN : b ∣ a.natAbs ^ 2 := by
            simpa only [Int.natAbs_pow] using Int.ofNat_dvd_left.mp hb_dvd
          have hb1 : b = 1 :=
            Nat.dvd_one.mp ((hcop.symm.pow_right 2).dvd_of_dvd_mul_left (by rwa [mul_one]))
          have ha_dvd : a ∣ B := by
            rw [hb1, Nat.cast_one] at hqZ
            exact ⟨-(a + A), by linear_combination hqZ⟩
          have ha_leB : a.natAbs ≤ B.natAbs :=
            Nat.le_of_dvd (Int.natAbs_pos.mpr hB) (Int.natAbs_dvd_natAbs.mpr ha_dvd)
          dsimp only [H]; rw [hb1]; omega
      have hpow : H ^ 4 ≤ (max 1 B.natAbs) ^ 4 := Nat.pow_le_pow_left hH_le 4
      have hC_ge : (max 1 B.natAbs) ^ 4 ≤ C₂ := by dsimp only [C₂]; omega
      simpa only [height, mul_one] using hpow.trans hC_ge
    · have hny : y ≠ (Ecurve A B).negY x y := by rw [Ecurve_negY]; intro he; exact hy (by linarith)
      have h2y : 2 * y ≠ 0 := mul_ne_zero two_ne_zero hy
      have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
      have hx_div : x = (a : ℚ) / (b : ℚ) := x.num_div_den.symm
      let F : ℤ := (a ^ 2 - B * (b : ℤ) ^ 2) ^ 2
      let G : ℤ := 4 * a * (b : ℤ) * (a ^ 2 + A * a * (b : ℤ) + B * (b : ℤ) ^ 2)
      have hG_ne : G ≠ 0 := by
        have hGQ : (G : ℚ) ≠ 0 := by
          dsimp only [G]; push_cast
          have h1 : (4 * (a : ℚ) * (b : ℚ) *
              ((a : ℚ) ^ 2 + (A : ℚ) * (a : ℚ) * (b : ℚ) + (B : ℚ) * (b : ℚ) ^ 2)) =
              4 * (b : ℚ) ^ 4 * y ^ 2 := by
            rw [heq, hx_div]; field_simp [hbQ]; try ring
          rw [h1]
          exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hbQ)) (pow_ne_zero 2 hy)
        exact fun h0 => hGQ (by rw [h0]; simp)
      have hx2_FG : (Ecurve A B).addX x x ((Ecurve A B).slope x x y y) = (F : ℚ) / (G : ℚ) := by
        have hℓ : (Ecurve A B).slope x x y y =
            (3 * x ^ 2 + 2 * (A : ℚ) * x + (B : ℚ)) / (2 * y) := by
          rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hny]
          simp only [Ecurve, Ecurve_negY, zero_mul, sub_zero, sub_neg_eq_add]
          rw [← two_mul]
        have h1 : (Ecurve A B).addX x x ((Ecurve A B).slope x x y y) =
            (x ^ 2 - (B : ℚ)) ^ 2 / (4 * y ^ 2) := by
          apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℚ) ≠ 0) (pow_ne_zero 2 hy))
          have hL : (4 * y ^ 2) * (Ecurve A B).addX x x ((Ecurve A B).slope x x y y) =
              (3 * x ^ 2 + 2 * (A : ℚ) * x + (B : ℚ)) ^ 2 -
                4 * y ^ 2 * ((A : ℚ) + 2 * x) := by
            rw [Ecurve_addX, hℓ]; field_simp [h2y, hy]; try ring
          have hR : (4 * y ^ 2) * ((x ^ 2 - (B : ℚ)) ^ 2 / (4 * y ^ 2)) =
              (x ^ 2 - (B : ℚ)) ^ 2 :=
            mul_div_cancel₀ _ (mul_ne_zero (by norm_num) (pow_ne_zero 2 hy))
          rw [hL, hR]
          linear_combination -4 * (2 * x + (A : ℚ)) * heq
        rw [h1]
        have h4y2 : 4 * y ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hy)
        have hGQ : (G : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hG_ne
        rw [div_eq_div_iff h4y2 hGQ, heq, hx_div]
        dsimp only [F, G]; push_cast
        field_simp [hbQ]; try ring
      let r₁ : ℤ := 4 * (A ^ 2 - 4 * B) * a ^ 3 - 8 * A * B * a ^ 2 * (b : ℤ) -
        12 * B ^ 2 * a * (b : ℤ) ^ 2
      let s₁ : ℤ := 2 * A * B * a ^ 3 - 5 * B ^ 2 * a ^ 2 * (b : ℤ) -
        A * B ^ 2 * a * (b : ℤ) ^ 2 + 3 * B ^ 3 * (b : ℤ) ^ 3
      let r₂ : ℤ := -12 * a ^ 2 * (b : ℤ) - 8 * A * a * (b : ℤ) ^ 2 +
        4 * (A ^ 2 - 4 * B) * (b : ℤ) ^ 3
      let s₂ : ℤ := 3 * a ^ 3 - A * a ^ 2 * (b : ℤ) - 5 * B * a * (b : ℤ) ^ 2 +
        2 * A * B * (b : ℤ) ^ 3
      have hid1 : r₁ * F + s₁ * G = 4 * (A ^ 2 - 4 * B) * a ^ 7 :=
        resultant_identity_a A B a (b : ℤ)
      have hid2 : r₂ * F + s₂ * G = 4 * (A ^ 2 - 4 * B) * B ^ 2 * (b : ℤ) ^ 7 :=
        resultant_identity_b A B a (b : ℤ)
      let g : ℕ := Nat.gcd F.natAbs G.natAbs
      have hg_le_R : g ≤ R := by
        have hgF : (g : ℤ) ∣ F := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
        have hgG : (g : ℤ) ∣ G := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
        have hg1 : (g : ℤ) ∣ 4 * (A ^ 2 - 4 * B) * a ^ 7 := by
          rw [← hid1]; exact dvd_add (dvd_mul_of_dvd_right hgF _) (dvd_mul_of_dvd_right hgG _)
        have hg1' : g ∣ R * a.natAbs ^ 7 := by
          have h1 := Int.ofNat_dvd_left.mp (dvd_mul_of_dvd_left hg1 (B ^ 2))
          have h2 : (4 * (A ^ 2 - 4 * B) * a ^ 7 * B ^ 2).natAbs = R * a.natAbs ^ 7 := by
            have : 4 * (A ^ 2 - 4 * B) * a ^ 7 * B ^ 2 =
                (4 * (A ^ 2 - 4 * B) * B ^ 2) * a ^ 7 := by ring
            rw [this, Int.natAbs_mul, Int.natAbs_pow]
          rwa [h2] at h1
        have hg2 : g ∣ R * b ^ 7 := by
          have h1 : (g : ℤ) ∣ 4 * (A ^ 2 - 4 * B) * B ^ 2 * (b : ℤ) ^ 7 := by
            rw [← hid2]; exact dvd_add (dvd_mul_of_dvd_right hgF _) (dvd_mul_of_dvd_right hgG _)
          have h2 := Int.ofNat_dvd_left.mp h1
          have h3 : (4 * (A ^ 2 - 4 * B) * B ^ 2 * (b : ℤ) ^ 7).natAbs = R * b ^ 7 := by
            rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
          rwa [h3] at h2
        have hg_gcd : g ∣ R := by
          have h := Nat.dvd_gcd hg1' hg2
          rw [Nat.gcd_mul_left, (hcop.pow 7 7).gcd_eq_one, mul_one] at h
          exact h
        exact Nat.le_of_dvd hR_pos hg_gcd
      let M : ℕ := max F.natAbs G.natAbs
      have hr₁s₁_le : r₁.natAbs + s₁.natAbs ≤ K₁ * H ^ 3 := by
        have htr : r₁.natAbs ≤
            (4 * (A ^ 2 - 4 * B) * a ^ 3).natAbs +
            (8 * A * B * a ^ 2 * (b : ℤ)).natAbs +
            (12 * B ^ 2 * a * (b : ℤ) ^ 2).natAbs := by
          dsimp only [r₁]
          exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add_right (Int.natAbs_sub_le _ _) _)
        have hts : s₁.natAbs ≤
            (2 * A * B * a ^ 3).natAbs +
            (5 * B ^ 2 * a ^ 2 * (b : ℤ)).natAbs +
            (A * B ^ 2 * a * (b : ℤ) ^ 2).natAbs +
            (3 * B ^ 3 * (b : ℤ) ^ 3).natAbs := by
          dsimp only [s₁]
          exact (Int.natAbs_add_le _ _).trans
            (Nat.add_le_add_right
              ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add_right (Int.natAbs_sub_le _ _) _)) _)
        have ha3 : a.natAbs ^ 3 ≤ H ^ 3 := Nat.pow_le_pow_left ha_le 3
        have ha2b : a.natAbs ^ 2 * b ≤ H ^ 3 := by
          rw [show H ^ 3 = H ^ 2 * H by ring]
          exact Nat.mul_le_mul (Nat.pow_le_pow_left ha_le 2) hb_le
        have hab2 : a.natAbs * b ^ 2 ≤ H ^ 3 := by
          rw [show H ^ 3 = H * H ^ 2 by ring]
          exact Nat.mul_le_mul ha_le (Nat.pow_le_pow_left hb_le 2)
        have hb3 : b ^ 3 ≤ H ^ 3 := Nat.pow_le_pow_left hb_le 3
        have ht1 : (4 * (A ^ 2 - 4 * B) * a ^ 3).natAbs ≤ Dabs * H ^ 3 := by
          rw [Int.natAbs_mul, Int.natAbs_pow]; exact Nat.mul_le_mul_left _ ha3
        have ht2 : (8 * A * B * a ^ 2 * (b : ℤ)).natAbs ≤ 8 * A.natAbs * B.natAbs * H ^ 3 := by
          simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
          norm_num
          have : 8 * A.natAbs * B.natAbs * a.natAbs ^ 2 * b =
              (8 * A.natAbs * B.natAbs) * (a.natAbs ^ 2 * b) := by ring
          rw [this]; exact Nat.mul_le_mul_left _ ha2b
        have ht3 : (12 * B ^ 2 * a * (b : ℤ) ^ 2).natAbs ≤ 12 * B.natAbs ^ 2 * H ^ 3 := by
          simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
          norm_num
          have : 12 * B.natAbs ^ 2 * a.natAbs * b ^ 2 =
              (12 * B.natAbs ^ 2) * (a.natAbs * b ^ 2) := by ring
          rw [this]; exact Nat.mul_le_mul_left _ hab2
        have ht4 : (2 * A * B * a ^ 3).natAbs ≤ 2 * A.natAbs * B.natAbs * H ^ 3 := by
          simp only [Int.natAbs_mul, Int.natAbs_pow]
          norm_num
          exact Nat.mul_le_mul_left _ ha3
        have ht5 : (5 * B ^ 2 * a ^ 2 * (b : ℤ)).natAbs ≤ 5 * B.natAbs ^ 2 * H ^ 3 := by
          simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
          norm_num
          have : 5 * B.natAbs ^ 2 * a.natAbs ^ 2 * b =
              (5 * B.natAbs ^ 2) * (a.natAbs ^ 2 * b) := by ring
          rw [this]; exact Nat.mul_le_mul_left _ ha2b
        have ht6 : (A * B ^ 2 * a * (b : ℤ) ^ 2).natAbs ≤ A.natAbs * B.natAbs ^ 2 * H ^ 3 := by
          simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
          have : A.natAbs * B.natAbs ^ 2 * a.natAbs * b ^ 2 =
              (A.natAbs * B.natAbs ^ 2) * (a.natAbs * b ^ 2) := by ring
          rw [this]; exact Nat.mul_le_mul_left _ hab2
        have ht7 : (3 * B ^ 3 * (b : ℤ) ^ 3).natAbs ≤ 3 * B.natAbs ^ 3 * H ^ 3 := by
          simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
          norm_num
          exact Nat.mul_le_mul_left _ hb3
        have hexp : K₁ * H ^ 3 = Dabs * H ^ 3 + 8 * A.natAbs * B.natAbs * H ^ 3 +
            12 * B.natAbs ^ 2 * H ^ 3 + 2 * A.natAbs * B.natAbs * H ^ 3 +
            5 * B.natAbs ^ 2 * H ^ 3 + A.natAbs * B.natAbs ^ 2 * H ^ 3 +
            3 * B.natAbs ^ 3 * H ^ 3 := by dsimp only [K₁]; ring
        omega
      have hr₂s₂_le : r₂.natAbs + s₂.natAbs ≤ K₂ * H ^ 3 := by
        have htr : r₂.natAbs ≤
            (12 * a ^ 2 * (b : ℤ)).natAbs +
            (8 * A * a * (b : ℤ) ^ 2).natAbs +
            (4 * (A ^ 2 - 4 * B) * (b : ℤ) ^ 3).natAbs := by
          dsimp only [r₂]
          have hneg : (-12 * a ^ 2 * (b : ℤ)).natAbs = (12 * a ^ 2 * (b : ℤ)).natAbs := by
            rw [show -12 * a ^ 2 * (b : ℤ) = -(12 * a ^ 2 * (b : ℤ)) by ring, Int.natAbs_neg]
          rw [← hneg]
          exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_right (Int.natAbs_sub_le _ _) _)
        have hts : s₂.natAbs ≤
            (3 * a ^ 3).natAbs +
            (A * a ^ 2 * (b : ℤ)).natAbs +
            (5 * B * a * (b : ℤ) ^ 2).natAbs +
            (2 * A * B * (b : ℤ) ^ 3).natAbs := by
          dsimp only [s₂]
          exact (Int.natAbs_add_le _ _).trans
            (Nat.add_le_add_right
              ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add_right (Int.natAbs_sub_le _ _) _)) _)
        have ha3 : a.natAbs ^ 3 ≤ H ^ 3 := Nat.pow_le_pow_left ha_le 3
        have ha2b : a.natAbs ^ 2 * b ≤ H ^ 3 := by
          rw [show H ^ 3 = H ^ 2 * H by ring]
          exact Nat.mul_le_mul (Nat.pow_le_pow_left ha_le 2) hb_le
        have hab2 : a.natAbs * b ^ 2 ≤ H ^ 3 := by
          rw [show H ^ 3 = H * H ^ 2 by ring]
          exact Nat.mul_le_mul ha_le (Nat.pow_le_pow_left hb_le 2)
        have hb3 : b ^ 3 ≤ H ^ 3 := Nat.pow_le_pow_left hb_le 3
        have ht1 : (12 * a ^ 2 * (b : ℤ)).natAbs ≤ 12 * H ^ 3 := by
          simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
          norm_num
          have : 12 * a.natAbs ^ 2 * b = 12 * (a.natAbs ^ 2 * b) := by ring
          rw [this]; exact Nat.mul_le_mul_left _ ha2b
        have ht2 : (8 * A * a * (b : ℤ) ^ 2).natAbs ≤ 8 * A.natAbs * H ^ 3 := by
          simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
          norm_num
          have : 8 * A.natAbs * a.natAbs * b ^ 2 = (8 * A.natAbs) * (a.natAbs * b ^ 2) := by ring
          rw [this]; exact Nat.mul_le_mul_left _ hab2
        have ht3 : (4 * (A ^ 2 - 4 * B) * (b : ℤ) ^ 3).natAbs ≤ Dabs * H ^ 3 := by
          rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
          exact Nat.mul_le_mul_left _ hb3
        have ht4 : (3 * a ^ 3).natAbs ≤ 3 * H ^ 3 := by
          simp only [Int.natAbs_mul, Int.natAbs_pow]
          norm_num
          exact ha3
        have ht5 : (A * a ^ 2 * (b : ℤ)).natAbs ≤ A.natAbs * H ^ 3 := by
          simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
          have : A.natAbs * a.natAbs ^ 2 * b = A.natAbs * (a.natAbs ^ 2 * b) := by ring
          rw [this]; exact Nat.mul_le_mul_left _ ha2b
        have ht6 : (5 * B * a * (b : ℤ) ^ 2).natAbs ≤ 5 * B.natAbs * H ^ 3 := by
          simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
          norm_num
          have : 5 * B.natAbs * a.natAbs * b ^ 2 = (5 * B.natAbs) * (a.natAbs * b ^ 2) := by ring
          rw [this]; exact Nat.mul_le_mul_left _ hab2
        have ht7 : (2 * A * B * (b : ℤ) ^ 3).natAbs ≤ 2 * A.natAbs * B.natAbs * H ^ 3 := by
          simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
          norm_num
          exact Nat.mul_le_mul_left _ hb3
        have hexp : K₂ * H ^ 3 = 12 * H ^ 3 + 8 * A.natAbs * H ^ 3 + Dabs * H ^ 3 +
            3 * H ^ 3 + A.natAbs * H ^ 3 + 5 * B.natAbs * H ^ 3 +
            2 * A.natAbs * B.natAbs * H ^ 3 := by dsimp only [K₂]; ring
        omega
      have ha7_le : a.natAbs ^ 7 ≤ max K₁ K₂ * H ^ 3 * M := by
        have h1 : Dabs * a.natAbs ^ 7 ≤ (r₁.natAbs + s₁.natAbs) * M := by
          have heqN : Dabs * a.natAbs ^ 7 = (r₁ * F + s₁ * G).natAbs := by
            rw [hid1, Int.natAbs_mul, Int.natAbs_pow]
          rw [heqN]
          have htri : (r₁ * F + s₁ * G).natAbs ≤ (r₁ * F).natAbs + (s₁ * G).natAbs :=
            Int.natAbs_add_le _ _
          rw [Int.natAbs_mul, Int.natAbs_mul] at htri
          have hF : r₁.natAbs * F.natAbs ≤ r₁.natAbs * M :=
            Nat.mul_le_mul_left _ (le_max_left _ _)
          have hG : s₁.natAbs * G.natAbs ≤ s₁.natAbs * M :=
            Nat.mul_le_mul_left _ (le_max_right _ _)
          have hexp : (r₁.natAbs + s₁.natAbs) * M = r₁.natAbs * M + s₁.natAbs * M := by ring
          omega
        have h2 : a.natAbs ^ 7 ≤ Dabs * a.natAbs ^ 7 := Nat.le_mul_of_pos_left _ hDabs_pos
        have h3 : (r₁.natAbs + s₁.natAbs) * M ≤ (max K₁ K₂ * H ^ 3) * M :=
          Nat.mul_le_mul_right M (hr₁s₁_le.trans (Nat.mul_le_mul_right _ (le_max_left _ _)))
        exact h2.trans (h1.trans h3)
      have hb7_le : b ^ 7 ≤ max K₁ K₂ * H ^ 3 * M := by
        have h1 : R * b ^ 7 ≤ (r₂.natAbs + s₂.natAbs) * M := by
          have heqN : R * b ^ 7 = (r₂ * F + s₂ * G).natAbs := by
            rw [hid2, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
          rw [heqN]
          have htri : (r₂ * F + s₂ * G).natAbs ≤ (r₂ * F).natAbs + (s₂ * G).natAbs :=
            Int.natAbs_add_le _ _
          rw [Int.natAbs_mul, Int.natAbs_mul] at htri
          have hF : r₂.natAbs * F.natAbs ≤ r₂.natAbs * M :=
            Nat.mul_le_mul_left _ (le_max_left _ _)
          have hG : s₂.natAbs * G.natAbs ≤ s₂.natAbs * M :=
            Nat.mul_le_mul_left _ (le_max_right _ _)
          have hexp : (r₂.natAbs + s₂.natAbs) * M = r₂.natAbs * M + s₂.natAbs * M := by ring
          omega
        have h2 : b ^ 7 ≤ R * b ^ 7 := Nat.le_mul_of_pos_left _ hR_pos
        have h3 : (r₂.natAbs + s₂.natAbs) * M ≤ (max K₁ K₂ * H ^ 3) * M :=
          Nat.mul_le_mul_right M (hr₂s₂_le.trans (Nat.mul_le_mul_right _ (le_max_right _ _)))
        exact h2.trans (h1.trans h3)
      have hH7_le : H ^ 7 ≤ max K₁ K₂ * H ^ 3 * M := by
        rcases le_total a.natAbs b with hab | hba
        · have hHb : H = b := max_eq_right hab
          calc H ^ 7 = b ^ 7 := by rw [hHb]
            _ ≤ max K₁ K₂ * H ^ 3 * M := hb7_le
        · have hHa : H = a.natAbs := max_eq_left hba
          calc H ^ 7 = a.natAbs ^ 7 := by rw [hHa]
            _ ≤ max K₁ K₂ * H ^ 3 * M := ha7_le
      have hH4_le : H ^ 4 ≤ max K₁ K₂ * M := by
        have hmul : H ^ 3 * H ^ 4 ≤ H ^ 3 * (max K₁ K₂ * M) := by
          have h1 : H ^ 3 * H ^ 4 = H ^ 7 := by ring
          have h2 : H ^ 3 * (max K₁ K₂ * M) = max K₁ K₂ * H ^ 3 * M := by ring
          rw [h1, h2]; exact hH7_le
        exact Nat.le_of_mul_le_mul_left hmul (pow_pos hH_pos 3)
      rw [Point.add_self_of_Y_ne hny]
      dsimp only [height]
      obtain ⟨hF_eq, hG_eq⟩ := rat_eq_div_natAbs hG_ne hx2_FG
      have hM_le : M ≤ R * max
          ((Ecurve A B).addX x x ((Ecurve A B).slope x x y y)).num.natAbs
          ((Ecurve A B).addX x x ((Ecurve A B).slope x x y y)).den := by
        dsimp only [M]
        refine max_le ?_ ?_
        · rw [hF_eq]; exact Nat.mul_le_mul hg_le_R (le_max_left _ _)
        · rw [hG_eq]; exact Nat.mul_le_mul hg_le_R (le_max_right _ _)
      have hC_ge : max K₁ K₂ * R ≤ C₂ := by dsimp only [C₂]; omega
      calc H ^ 4
          ≤ max K₁ K₂ * M := hH4_le
        _ ≤ max K₁ K₂ * (R * max
              ((Ecurve A B).addX x x ((Ecurve A B).slope x x y y)).num.natAbs
              ((Ecurve A B).addX x x ((Ecurve A B).slope x x y y)).den) :=
            Nat.mul_le_mul_left _ hM_le
        _ = (max K₁ K₂ * R) * max
              ((Ecurve A B).addX x x ((Ecurve A B).slope x x y y)).num.natAbs
              ((Ecurve A B).addX x x ((Ecurve A B).slope x x y y)).den := by ring
        _ ≤ C₂ * max
              ((Ecurve A B).addX x x ((Ecurve A B).slope x x y y)).num.natAbs
              ((Ecurve A B).addX x x ((Ecurve A B).slope x x y y)).den :=
            Nat.mul_le_mul_right _ hC_ge

/- ### Section 6: Strong-induction height descent to `Module.Finite ℤ` -/

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L1984 (via LTS Wiki)
private theorem mordellWeil_twoTorsion (A B : ℤ) (hB : B ≠ 0) (hD : A ^ 2 - 4 * B ≠ 0) :
    Module.Finite ℤ (Ecurve A B).Point := by
  classical
  obtain ⟨Qset, hQset⟩ := exists_coset_reps_two hB hD
  obtain ⟨C₂, _, hdup⟩ := height_two_nsmul_ge (A := A) (B := B) hB hD
  choose C_tr hC_tr using fun Q : (Ecurve A B).Point => height_add_le (-Q)
  let C_max : ℕ := Qset.sup C_tr + 1
  have hC_max : ∀ Q ∈ Qset, ∀ P : (Ecurve A B).Point, height (P - Q) ≤ C_max * height P ^ 2 := by
    intro Q hQ P
    have hle : C_tr Q ≤ C_max := (Finset.le_sup hQ).trans (Nat.le_succ _)
    rw [sub_eq_add_neg]
    exact (hC_tr Q P).trans (Nat.mul_le_mul_right _ hle)
  let B₀ : ℕ := C₂ * C_max + 1
  let S_fin : Finset (Ecurve A B).Point := (height_finite B₀).toFinset ∪ Qset
  let M : Submodule ℤ (Ecurve A B).Point := Submodule.span ℤ (S_fin : Set (Ecurve A B).Point)
  have hgen : ∀ n : ℕ, ∀ P : (Ecurve A B).Point, height P = n → P ∈ M := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro P hPn
      by_cases hle : height P ≤ B₀
      · apply Submodule.subset_span
        rw [Finset.mem_coe]
        exact Finset.mem_union_left Qset ((Set.Finite.mem_toFinset _).mpr hle)
      · have hgt : B₀ < height P := lt_of_not_ge hle
        obtain ⟨Q, hQ, R, hPeq⟩ := hQset P
        have h2R : (2 : ℕ) • R = P - Q := by rw [hPeq]; abel
        have hR4 : height R ^ 4 < height P ^ 4 := by
          have h1 : height R ^ 4 ≤ C₂ * (C_max * height P ^ 2) := by
            calc height R ^ 4
                ≤ C₂ * height ((2 : ℕ) • R) := hdup R
              _ = C₂ * height (P - Q) := by rw [h2R]
              _ ≤ C₂ * (C_max * height P ^ 2) := Nat.mul_le_mul_left C₂ (hC_max Q hQ P)
          have h2 : C₂ * (C_max * height P ^ 2) < height P ^ 3 := by
            have hP_pos : 0 < height P := one_le_height P
            have hP2_pos : 0 < height P ^ 2 := pow_pos hP_pos 2
            have hlt : C₂ * C_max < height P := by dsimp only [B₀] at hgt; omega
            calc C₂ * (C_max * height P ^ 2)
                = (C₂ * C_max) * height P ^ 2 := by ring
              _ < height P * height P ^ 2 := Nat.mul_lt_mul_of_pos_right hlt hP2_pos
              _ = height P ^ 3 := by ring
          have h3 : height P ^ 3 ≤ height P ^ 4 := by
            rw [show height P ^ 4 = height P ^ 3 * height P by ring]
            exact Nat.le_mul_of_pos_right _ (one_le_height P)
          exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
        have hR_lt : height R < n := by
          rw [← hPn]
          by_contra hge
          have hpow : height P ^ 4 ≤ height R ^ 4 := Nat.pow_le_pow_left (not_lt.mp hge) 4
          omega
        have hRM : R ∈ M := ih (height R) hR_lt R rfl
        have hQM : Q ∈ M := by
          apply Submodule.subset_span
          rw [Finset.mem_coe]
          exact Finset.mem_union_right _ hQ
        rw [hPeq, two_nsmul]
        exact M.add_mem hQM (M.add_mem hRM hRM)
  refine ⟨⟨S_fin, ?_⟩⟩
  rw [eq_top_iff]
  intro P _
  exact hgen (height P) P rfl

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/CongruentNumber.Tunnell_odd.R2.H1.R2.H1.lean#L2046 (via LTS Wiki)
private theorem mordellWeil_congruent (n : ℕ) (hn : n ≠ 0) :
    Module.Finite ℤ (⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ).toAffine.Point := by
  have hnZ : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn
  have hB : (-(n : ℤ) ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hnZ)
  have hD : (0 : ℤ) ^ 2 - 4 * (-(n : ℤ) ^ 2) ≠ 0 := by
    rw [show (0 : ℤ) ^ 2 - 4 * (-(n : ℤ) ^ 2) = 4 * (n : ℤ) ^ 2 by ring]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hnZ)
  have h0 : ((0 : ℤ) : ℚ) = 0 := Int.cast_zero
  have hBcast : ((-(n : ℤ) ^ 2 : ℤ) : ℚ) = -(n : ℚ) ^ 2 := by push_cast; rfl
  have hW : Ecurve 0 (-(n : ℤ) ^ 2) =
      (⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ).toAffine := by
    change (⟨0, ((0 : ℤ) : ℚ), 0, ((-(n : ℤ) ^ 2 : ℤ) : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ) =
      ⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩
    rw [h0, hBcast]
  suffices ∀ W : WeierstrassCurve.Affine ℚ, Ecurve 0 (-(n : ℤ) ^ 2) = W → Module.Finite ℤ W.Point from
    this _ hW
  rintro _ rfl
  exact mordellWeil_twoTorsion 0 (-(n : ℤ) ^ 2) hB hD

end MordellWeilTwoTorsion

theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_converse_R1_H2_R1_H2_R1.H2 := by
  intro m hm _ _ E
  let : Module.Finite ℤ E.Point :=
    MordellWeilTwoTorsion.mordellWeil_congruent (2 * m) (by omega)
  exact Module.rank_lt_aleph0 ℤ E.Point
