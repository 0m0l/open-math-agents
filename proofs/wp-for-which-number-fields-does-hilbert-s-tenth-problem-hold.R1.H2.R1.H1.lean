import OMAReductions.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R1_H2_R1
import Mathlib

/-!
Effective computable many-one Diophantine reduction from `ℤ` to `𝓞 K` for every
quadratic number field `K` (`basis : Module.Basis (Fin 2) ℤ (𝓞 K)`), proving
`OMA.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R1_H2_R1.H1`.

Structure of the proof:
1. From any `ℤ`-basis `basis : Module.Basis (Fin 2) ℤ (𝓞 K)`, construct an integral
   basis `{1, ω}` of `𝓞 K` with `ω^2 + B ω + C = 0`, discriminant `D = B^2 - 4 C`
   (non-square, `D ≤ -3 ∨ 5 ≤ D`), conjugation `conj : 𝓞 K →+* 𝓞 K`, and integer
   norm `normZ : 𝓞 K → ℤ`.
2. Construct `A, E ∈ ℤ` (`A ≥ 2`, `E = A^2 - 1`) such that every solution of
   `X^2 - E Y^2 = 1` in `𝓞 K` lies in `ℤ × ℤ` (`(2, 3)` when `D < 0`; via
   `Pell.exists_of_not_isSquare` when `D > 0`).
3. Give a unified 3-equation Diophantine definition of `ℤ ⊆ 𝓞 K` valid for both
   real and imaginary quadratic fields using purely integral norm inequalities,
   Lucas/Pell congruences, and CRT non-vanishing.
4. Combine `P(z_0, ..., z_{m-1}) = 0` and the `m` integrality witnesses via a
   non-square `α ∈ {2, 3}` (`a^2 - α b^2 = 0 ↔ a = 0 ∧ b = 0`) into a single
   `PolynomialInput 2`, and prove `Primrec` (hence `Computable`).
-/

namespace QuadraticH10

open scoped BigOperators NumberField
open OMA.S_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold

/-! ### Section 1: Explicit `{1, ω}` structure on `𝓞 K` for quadratic `K` -/

section QuadRing

variable {K : Type} [Field K] [NumberField K]

private structure QuadData (K : Type) [Field K] [NumberField K] where
  ω : 𝓞 K
  coord0 : 𝓞 K → ℤ
  coord1 : 𝓞 K → ℤ
  B : ℤ
  C : ℤ
  decomp : ∀ z : 𝓞 K, z = (coord0 z : 𝓞 K) + (coord1 z : 𝓞 K) * ω
  unique : ∀ p q : ℤ, (p : 𝓞 K) + (q : 𝓞 K) * ω = 0 → p = 0 ∧ q = 0
  ω_sq : ω * ω = (-C : 𝓞 K) + (-B : 𝓞 K) * ω

private lemma intCast_injective_ok : Function.Injective ((↑) : ℤ → 𝓞 K) := by
  intro a b hab
  have hK : (a : K) = (b : K) := by
    simpa [map_intCast] using congrArg (algebraMap (𝓞 K) K) hab
  exact Int.cast_injective hK

private lemma gcd_one_coords (basis : Module.Basis (Fin 2) ℤ (𝓞 K)) :
    Int.gcd (basis.equivFun 1 0) (basis.equivFun 1 1) = 1 := by
  set a : ℤ := basis.equivFun 1 0
  set b : ℤ := basis.equivFun 1 1
  set g : ℕ := Int.gcd a b
  have h1 : (1 : 𝓞 K) = (a : 𝓞 K) * basis 0 + (b : 𝓞 K) * basis 1 := by
    have h := (basis.equivFun.symm_apply_apply (1 : 𝓞 K)).symm
    simpa [a, b, Fin.sum_univ_two, zsmul_eq_mul] using h
  have hga : (g : ℤ) ∣ a := Int.gcd_dvd_left a b
  have hgb : (g : ℤ) ∣ b := Int.gcd_dvd_right a b
  rcases hga with ⟨a', ha'⟩
  rcases hgb with ⟨b', hb'⟩
  set w : 𝓞 K := (a' : 𝓞 K) * basis 0 + (b' : 𝓞 K) * basis 1
  have hgw : (g : 𝓞 K) * w = 1 := by
    calc (g : 𝓞 K) * w
        = ((g : ℤ) * a' : ℤ) * basis 0 + ((g : ℤ) * b' : ℤ) * basis 1 := by
          push_cast [w]; ring
      _ = (a : 𝓞 K) * basis 0 + (b : 𝓞 K) * basis 1 := by rw [← ha', ← hb']
      _ = 1 := h1.symm
  have hg_ne : g ≠ 0 := by
    intro hg0
    rw [hg0, Nat.cast_zero, zero_mul] at hgw
    exact zero_ne_one hgw
  have hgwK : (g : K) * (algebraMap (𝓞 K) K w) = 1 := by
    have := congrArg (algebraMap (𝓞 K) K) hgw
    simpa using this
  have hgK_ne : (g : K) ≠ 0 := Nat.cast_ne_zero.mpr hg_ne
  have hwK : algebraMap (𝓞 K) K w = (algebraMap ℚ K) ((g : ℚ)⁻¹) := by
    apply mul_left_cancel₀ hgK_ne
    rw [hgwK, map_inv₀, map_natCast, mul_inv_cancel₀ hgK_ne]
  have hint_w : IsIntegral ℤ (algebraMap (𝓞 K) K w) := NumberField.RingOfIntegers.isIntegral_coe w
  rw [hwK] at hint_w
  have hint_q : IsIntegral ℤ ((g : ℚ)⁻¹) :=
    (isIntegral_algebraMap_iff (algebraMap ℚ K).injective).mp hint_w
  obtain ⟨k, hk⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp hint_q
  have hkg_q : (k : ℚ) * (g : ℚ) = 1 := by
    have h1q : (k : ℚ) = (g : ℚ)⁻¹ := by simpa using hk
    rw [h1q, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hg_ne)]
  have hkg_z : k * (g : ℤ) = 1 := by exact_mod_cast hkg_q
  have hg_le : g ≤ 1 := by
    have h1g : (g : ℤ) ∣ 1 := ⟨k, by linarith⟩
    have := Int.le_of_dvd (by decide) h1g
    omega
  omega

private noncomputable def mkQuadData (basis : Module.Basis (Fin 2) ℤ (𝓞 K)) : QuadData K := by
  let a : ℤ := basis.equivFun 1 0
  let b : ℤ := basis.equivFun 1 1
  have hgcd : Int.gcd a b = 1 := gcd_one_coords basis
  let c : ℤ := -Int.gcdB a b
  let d : ℤ := Int.gcdA a b
  have hdet : a * d - b * c = 1 := by
    have h := Int.gcd_eq_gcd_ab a b
    rw [hgcd, Nat.cast_one] at h
    dsimp only [c, d]
    linarith
  let ω : 𝓞 K := (c : 𝓞 K) * basis 0 + (d : 𝓞 K) * basis 1
  let coord0 : 𝓞 K → ℤ := fun z => d * basis.equivFun z 0 - c * basis.equivFun z 1
  let coord1 : 𝓞 K → ℤ := fun z => -b * basis.equivFun z 0 + a * basis.equivFun z 1
  have h1 : (1 : 𝓞 K) = (a : 𝓞 K) * basis 0 + (b : 𝓞 K) * basis 1 := by
    have h := (basis.equivFun.symm_apply_apply (1 : 𝓞 K)).symm
    simpa [a, b, Fin.sum_univ_two, zsmul_eq_mul] using h
  have hdecomp : ∀ z : 𝓞 K, z = (coord0 z : 𝓞 K) + (coord1 z : 𝓞 K) * ω := by
    intro z
    have hz := (basis.equivFun.symm_apply_apply z).symm
    have hz' : z = (basis.equivFun z 0 : 𝓞 K) * basis 0 + (basis.equivFun z 1 : 𝓞 K) * basis 1 := by
      simpa [Fin.sum_univ_two, zsmul_eq_mul] using hz
    have hdet' : ((a * d - b * c : ℤ) : 𝓞 K) = 1 := by rw [hdet]; simp
    have hdet_eq : (a : 𝓞 K) * (d : 𝓞 K) - (b : 𝓞 K) * (c : 𝓞 K) = 1 := by
      simpa [Int.cast_sub, Int.cast_mul] using hdet'
    calc z = (basis.equivFun z 0 : 𝓞 K) * basis 0 + (basis.equivFun z 1 : 𝓞 K) * basis 1 := hz'
      _ = ((a : 𝓞 K) * (d : 𝓞 K) - (b : 𝓞 K) * (c : 𝓞 K)) *
            ((basis.equivFun z 0 : 𝓞 K) * basis 0 + (basis.equivFun z 1 : 𝓞 K) * basis 1) := by
          rw [hdet_eq, one_mul]
      _ = ((d : 𝓞 K) * (basis.equivFun z 0 : 𝓞 K) - (c : 𝓞 K) * (basis.equivFun z 1 : 𝓞 K)) *
            ((a : 𝓞 K) * basis 0 + (b : 𝓞 K) * basis 1) +
          (-(b : 𝓞 K) * (basis.equivFun z 0 : 𝓞 K) + (a : 𝓞 K) * (basis.equivFun z 1 : 𝓞 K)) *
            ((c : 𝓞 K) * basis 0 + (d : 𝓞 K) * basis 1) := by ring
      _ = (coord0 z : 𝓞 K) * 1 + (coord1 z : 𝓞 K) * ω := by
          rw [← h1]
          simp [coord0, coord1, ω]
      _ = (coord0 z : 𝓞 K) + (coord1 z : 𝓞 K) * ω := by rw [mul_one]
  have hunique : ∀ p q : ℤ, (p : 𝓞 K) + (q : 𝓞 K) * ω = 0 → p = 0 ∧ q = 0 := by
    intro p q hpq
    have hexp :
        (p * a + q * c) • basis 0 + (p * b + q * d) • basis 1 = 0 := by
      calc (p * a + q * c) • basis 0 + (p * b + q * d) • basis 1
          = (p : 𝓞 K) * ((a : 𝓞 K) * basis 0 + (b : 𝓞 K) * basis 1) +
            (q : 𝓞 K) * ((c : 𝓞 K) * basis 0 + (d : 𝓞 K) * basis 1) := by
            simp only [zsmul_eq_mul]; push_cast; ring
        _ = (p : 𝓞 K) * 1 + (q : 𝓞 K) * ω := by rw [← h1]
        _ = 0 := by rw [mul_one]; exact hpq
    have hfun : basis.equivFun ((p * a + q * c) • basis 0 + (p * b + q * d) • basis 1) = 0 := by
      rw [hexp, map_zero]
    have h0 : p * a + q * c = 0 := by
      have := congrFun hfun 0
      simp only [map_add, map_zsmul, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
        basis.equivFun_self, smul_eq_mul] at this
      simpa using this
    have h1' : p * b + q * d = 0 := by
      have := congrFun hfun 1
      simp only [map_add, map_zsmul, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
        basis.equivFun_self, smul_eq_mul] at this
      simpa using this
    exact ⟨by linear_combination d * h0 - c * h1' - p * hdet,
           by linear_combination -b * h0 + a * h1' - q * hdet⟩
  let B : ℤ := -coord1 (ω * ω)
  let C : ℤ := -coord0 (ω * ω)
  have hω_sq : ω * ω = (-C : 𝓞 K) + (-B : 𝓞 K) * ω := by
    simpa [B, C] using hdecomp (ω * ω)
  exact ⟨ω, coord0, coord1, B, C, hdecomp, hunique, hω_sq⟩

namespace QuadData

variable (Q : QuadData K)

private def θ : 𝓞 K := 2 * Q.ω + (Q.B : 𝓞 K)

private def D : ℤ := Q.B ^ 2 - 4 * Q.C

private lemma eq_iff (p₁ q₁ p₂ q₂ : ℤ) :
    (p₁ : 𝓞 K) + (q₁ : 𝓞 K) * Q.ω = (p₂ : 𝓞 K) + (q₂ : 𝓞 K) * Q.ω ↔ p₁ = p₂ ∧ q₁ = q₂ := by
  constructor
  · intro h
    have h0 : ((p₁ - p₂ : ℤ) : 𝓞 K) + ((q₁ - q₂ : ℤ) : 𝓞 K) * Q.ω = 0 := by
      push_cast; linear_combination h
    obtain ⟨hp, hq⟩ := Q.unique (p₁ - p₂) (q₁ - q₂) h0
    omega
  · rintro ⟨rfl, rfl⟩; rfl

private lemma coord_of_pair (p q : ℤ) :
    Q.coord0 ((p : 𝓞 K) + (q : 𝓞 K) * Q.ω) = p ∧
    Q.coord1 ((p : 𝓞 K) + (q : 𝓞 K) * Q.ω) = q := by
  have h := Q.decomp ((p : 𝓞 K) + (q : 𝓞 K) * Q.ω)
  exact (Q.eq_iff _ _ _ _).mp h.symm

private lemma coord0_intCast (n : ℤ) : Q.coord0 (n : 𝓞 K) = n := by
  have h := (Q.coord_of_pair n 0).1
  simpa using h

private lemma coord1_intCast (n : ℤ) : Q.coord1 (n : 𝓞 K) = 0 := by
  have h := (Q.coord_of_pair n 0).2
  simpa using h

private lemma coord1_eq_zero_iff (z : 𝓞 K) : Q.coord1 z = 0 ↔ ∃ n : ℤ, z = (n : 𝓞 K) := by
  constructor
  · intro h
    refine ⟨Q.coord0 z, ?_⟩
    have hz := Q.decomp z
    rw [h, Int.cast_zero, zero_mul, add_zero] at hz
    exact hz
  · rintro ⟨n, rfl⟩
    exact Q.coord1_intCast n

private lemma coord0_add (x y : 𝓞 K) : Q.coord0 (x + y) = Q.coord0 x + Q.coord0 y := by
  have h : x + y = ((Q.coord0 x + Q.coord0 y : ℤ) : 𝓞 K) + ((Q.coord1 x + Q.coord1 y : ℤ) : 𝓞 K) * Q.ω := by
    conv_lhs => rw [Q.decomp x, Q.decomp y]
    push_cast; ring
  rw [h]; exact (Q.coord_of_pair _ _).1

private lemma coord1_add (x y : 𝓞 K) : Q.coord1 (x + y) = Q.coord1 x + Q.coord1 y := by
  have h : x + y = ((Q.coord0 x + Q.coord0 y : ℤ) : 𝓞 K) + ((Q.coord1 x + Q.coord1 y : ℤ) : 𝓞 K) * Q.ω := by
    conv_lhs => rw [Q.decomp x, Q.decomp y]
    push_cast; ring
  rw [h]; exact (Q.coord_of_pair _ _).2

private lemma coord0_sub (x y : 𝓞 K) : Q.coord0 (x - y) = Q.coord0 x - Q.coord0 y := by
  have h : x - y = ((Q.coord0 x - Q.coord0 y : ℤ) : 𝓞 K) + ((Q.coord1 x - Q.coord1 y : ℤ) : 𝓞 K) * Q.ω := by
    conv_lhs => rw [Q.decomp x, Q.decomp y]
    push_cast; ring
  rw [h]; exact (Q.coord_of_pair _ _).1

private lemma coord1_sub (x y : 𝓞 K) : Q.coord1 (x - y) = Q.coord1 x - Q.coord1 y := by
  have h : x - y = ((Q.coord0 x - Q.coord0 y : ℤ) : 𝓞 K) + ((Q.coord1 x - Q.coord1 y : ℤ) : 𝓞 K) * Q.ω := by
    conv_lhs => rw [Q.decomp x, Q.decomp y]
    push_cast; ring
  rw [h]; exact (Q.coord_of_pair _ _).2

private lemma coord0_intMul (n : ℤ) (x : 𝓞 K) : Q.coord0 ((n : 𝓞 K) * x) = n * Q.coord0 x := by
  have h : (n : 𝓞 K) * x = ((n * Q.coord0 x : ℤ) : 𝓞 K) + ((n * Q.coord1 x : ℤ) : 𝓞 K) * Q.ω := by
    conv_lhs => rw [Q.decomp x]
    push_cast; ring
  rw [h]; exact (Q.coord_of_pair _ _).1

private lemma coord1_intMul (n : ℤ) (x : 𝓞 K) : Q.coord1 ((n : 𝓞 K) * x) = n * Q.coord1 x := by
  have h : (n : 𝓞 K) * x = ((n * Q.coord0 x : ℤ) : 𝓞 K) + ((n * Q.coord1 x : ℤ) : 𝓞 K) * Q.ω := by
    conv_lhs => rw [Q.decomp x]
    push_cast; ring
  rw [h]; exact (Q.coord_of_pair _ _).2

private lemma intCast_inj (_Q : QuadData K) : Function.Injective ((↑) : ℤ → 𝓞 K) :=
  fun _ _ h => intCast_injective_ok h

private lemma two_mul_add_one_ne_zero (Q : QuadData K) (z : 𝓞 K) : 2 * z + 1 ≠ 0 := by
  intro h
  have hc := congrArg Q.coord0 h
  have h2 : (2 : 𝓞 K) * z = ((2 : ℤ) : 𝓞 K) * z := by norm_num
  have h1 : (1 : 𝓞 K) = ((1 : ℤ) : 𝓞 K) := by norm_num
  have h0 : (0 : 𝓞 K) = ((0 : ℤ) : 𝓞 K) := by norm_num
  rw [h2, h1, h0, Q.coord0_add, Q.coord0_intMul, Q.coord0_intCast, Q.coord0_intCast] at hc
  omega

private lemma three_mul_add_one_ne_zero (Q : QuadData K) (z : 𝓞 K) : 3 * z + 1 ≠ 0 := by
  intro h
  have hc := congrArg Q.coord0 h
  have h3 : (3 : 𝓞 K) * z = ((3 : ℤ) : 𝓞 K) * z := by norm_num
  have h1 : (1 : 𝓞 K) = ((1 : ℤ) : 𝓞 K) := by norm_num
  have h0 : (0 : 𝓞 K) = ((0 : ℤ) : 𝓞 K) := by norm_num
  rw [h3, h1, h0, Q.coord0_add, Q.coord0_intMul, Q.coord0_intCast, Q.coord0_intCast] at hc
  omega

private lemma θ_sq : Q.θ ^ 2 = (Q.D : 𝓞 K) := by
  have hω := Q.ω_sq
  have : Q.θ ^ 2 = 4 * (Q.ω * Q.ω) + 4 * (Q.B : 𝓞 K) * Q.ω + (Q.B : 𝓞 K) ^ 2 := by
    dsimp only [θ]; ring
  rw [this, hω]
  dsimp only [D]
  push_cast; ring

private lemma two_mul_eq (z : 𝓞 K) :
    2 * z = ((2 * Q.coord0 z - Q.B * Q.coord1 z : ℤ) : 𝓞 K) + (Q.coord1 z : 𝓞 K) * Q.θ := by
  conv_lhs => rw [Q.decomp z]
  dsimp only [θ]
  push_cast; ring

private lemma D_not_isSquare : ¬ IsSquare Q.D := by
  rintro ⟨s, hs⟩
  have hfac : (Q.θ - (s : 𝓞 K)) * (Q.θ + (s : 𝓞 K)) = 0 := by
    calc (Q.θ - (s : 𝓞 K)) * (Q.θ + (s : 𝓞 K))
        = Q.θ ^ 2 - ((s * s : ℤ) : 𝓞 K) := by push_cast; ring
      _ = (Q.D : 𝓞 K) - (Q.D : 𝓞 K) := by rw [Q.θ_sq, ← hs]
      _ = 0 := sub_self _
  rcases mul_eq_zero.mp hfac with h1 | h2
  · have hθ : Q.θ = (s : 𝓞 K) := sub_eq_zero.mp h1
    have hEq : ((Q.B : ℤ) : 𝓞 K) + ((2 : ℤ) : 𝓞 K) * Q.ω = (s : 𝓞 K) + ((0 : ℤ) : 𝓞 K) * Q.ω := by
      have : Q.θ = (Q.B : 𝓞 K) + 2 * Q.ω := by dsimp only [θ]; ring
      rw [← hθ, this]; push_cast; ring
    have := ((Q.eq_iff _ _ _ _).mp hEq).2
    omega
  · have hθ : Q.θ = (-s : 𝓞 K) := by linear_combination h2
    have hEq : ((Q.B : ℤ) : 𝓞 K) + ((2 : ℤ) : 𝓞 K) * Q.ω = ((-s : ℤ) : 𝓞 K) + ((0 : ℤ) : 𝓞 K) * Q.ω := by
      have : Q.θ = (Q.B : 𝓞 K) + 2 * Q.ω := by dsimp only [θ]; ring
      rw [Int.cast_neg, ← hθ, this]; push_cast; ring
    have := ((Q.eq_iff _ _ _ _).mp hEq).2
    omega

private lemma D_cases : Q.D ≤ -3 ∨ 5 ≤ Q.D := by
  have hns := Q.D_not_isSquare
  have hmod : Q.D % 4 = 0 ∨ Q.D % 4 = 1 := by
    dsimp only [D]
    have hB : Q.B % 2 = 0 ∨ Q.B % 2 = 1 := by omega
    rcases hB with h0 | h1
    · left
      obtain ⟨k, hk⟩ : ∃ k, Q.B = 2 * k := ⟨Q.B / 2, by omega⟩
      rw [hk]; ring_nf; omega
    · right
      obtain ⟨k, hk⟩ : ∃ k, Q.B = 2 * k + 1 := ⟨Q.B / 2, by omega⟩
      rw [hk]; ring_nf; omega
  have h0 : Q.D ≠ 0 := fun h => hns ⟨0, by omega⟩
  have h1 : Q.D ≠ 1 := fun h => hns ⟨1, by omega⟩
  have h4 : Q.D ≠ 4 := fun h => hns ⟨2, by omega⟩
  omega

private lemma θ_ne_zero : Q.θ ≠ 0 := by
  intro h
  have hsq := Q.θ_sq
  rw [h] at hsq
  have hD0 : Q.D = 0 := Q.intCast_inj (by rw [← hsq]; simp)
  rcases Q.D_cases with hle | hge <;> omega

private def conjFun (z : 𝓞 K) : 𝓞 K :=
  ((Q.coord0 z - Q.B * Q.coord1 z : ℤ) : 𝓞 K) + ((-Q.coord1 z : ℤ) : 𝓞 K) * Q.ω

private def conj : 𝓞 K →+* 𝓞 K where
  toFun := Q.conjFun
  map_one' := by
    dsimp only [conjFun]
    have h1 : (1 : 𝓞 K) = ((1 : ℤ) : 𝓞 K) := by norm_num
    rw [h1, Q.coord0_intCast, Q.coord1_intCast]
    simp
  map_zero' := by
    dsimp only [conjFun]
    have h0 : (0 : 𝓞 K) = ((0 : ℤ) : 𝓞 K) := by norm_num
    rw [h0, Q.coord0_intCast, Q.coord1_intCast]
    simp
  map_add' x y := by
    dsimp only [conjFun]
    rw [Q.coord0_add, Q.coord1_add]
    push_cast; ring
  map_mul' x y := by
    set x0 := Q.coord0 x
    set x1 := Q.coord1 x
    set y0 := Q.coord0 y
    set y1 := Q.coord1 y
    have hxy : x * y = ((x0 * y0 - Q.C * x1 * y1 : ℤ) : 𝓞 K) +
        ((x0 * y1 + x1 * y0 - Q.B * x1 * y1 : ℤ) : 𝓞 K) * Q.ω := by
      have hx := Q.decomp x
      have hy := Q.decomp y
      have hω := Q.ω_sq
      calc x * y
          = ((x0 : 𝓞 K) + (x1 : 𝓞 K) * Q.ω) * ((y0 : 𝓞 K) + (y1 : 𝓞 K) * Q.ω) := by
            rw [← hx, ← hy]
        _ = (x0 : 𝓞 K) * (y0 : 𝓞 K) + ((x0 : 𝓞 K) * (y1 : 𝓞 K) + (x1 : 𝓞 K) * (y0 : 𝓞 K)) * Q.ω +
            (x1 : 𝓞 K) * (y1 : 𝓞 K) * (Q.ω * Q.ω) := by ring
        _ = (x0 : 𝓞 K) * (y0 : 𝓞 K) + ((x0 : 𝓞 K) * (y1 : 𝓞 K) + (x1 : 𝓞 K) * (y0 : 𝓞 K)) * Q.ω +
            (x1 : 𝓞 K) * (y1 : 𝓞 K) * ((-Q.C : 𝓞 K) + (-Q.B : 𝓞 K) * Q.ω) := by rw [hω]
        _ = ((x0 * y0 - Q.C * x1 * y1 : ℤ) : 𝓞 K) +
            ((x0 * y1 + x1 * y0 - Q.B * x1 * y1 : ℤ) : 𝓞 K) * Q.ω := by push_cast; ring
    have hc := Q.coord_of_pair (x0 * y0 - Q.C * x1 * y1) (x0 * y1 + x1 * y0 - Q.B * x1 * y1)
    rw [← hxy] at hc
    dsimp only [conjFun]
    rw [hc.1, hc.2]
    have hω := Q.ω_sq
    calc (((x0 * y0 - Q.C * x1 * y1 - Q.B * (x0 * y1 + x1 * y0 - Q.B * x1 * y1) : ℤ) : 𝓞 K) +
          ((-(x0 * y1 + x1 * y0 - Q.B * x1 * y1) : ℤ) : 𝓞 K) * Q.ω)
        = ((x0 - Q.B * x1 : ℤ) : 𝓞 K) * ((y0 - Q.B * y1 : ℤ) : 𝓞 K) +
          (((x0 - Q.B * x1 : ℤ) : 𝓞 K) * ((-y1 : ℤ) : 𝓞 K) +
           ((-x1 : ℤ) : 𝓞 K) * ((y0 - Q.B * y1 : ℤ) : 𝓞 K)) * Q.ω +
          ((-x1 : ℤ) : 𝓞 K) * ((-y1 : ℤ) : 𝓞 K) * ((-Q.C : 𝓞 K) + (-Q.B : 𝓞 K) * Q.ω) := by
          push_cast; ring
      _ = ((x0 - Q.B * x1 : ℤ) : 𝓞 K) * ((y0 - Q.B * y1 : ℤ) : 𝓞 K) +
          (((x0 - Q.B * x1 : ℤ) : 𝓞 K) * ((-y1 : ℤ) : 𝓞 K) +
           ((-x1 : ℤ) : 𝓞 K) * ((y0 - Q.B * y1 : ℤ) : 𝓞 K)) * Q.ω +
          ((-x1 : ℤ) : 𝓞 K) * ((-y1 : ℤ) : 𝓞 K) * (Q.ω * Q.ω) := by rw [← hω]
      _ = (((x0 - Q.B * x1 : ℤ) : 𝓞 K) + ((-x1 : ℤ) : 𝓞 K) * Q.ω) *
          (((y0 - Q.B * y1 : ℤ) : 𝓞 K) + ((-y1 : ℤ) : 𝓞 K) * Q.ω) := by ring

private lemma conj_intCast (n : ℤ) : Q.conj (n : 𝓞 K) = (n : 𝓞 K) := by
  exact map_intCast Q.conj n

private lemma conj_conj (z : 𝓞 K) : Q.conj (Q.conj z) = z := by
  have hc := Q.coord_of_pair (Q.coord0 z - Q.B * Q.coord1 z) (-Q.coord1 z)
  have hdef : Q.conj z = ((Q.coord0 z - Q.B * Q.coord1 z : ℤ) : 𝓞 K) + ((-Q.coord1 z : ℤ) : 𝓞 K) * Q.ω := rfl
  rw [← hdef] at hc
  change ((Q.coord0 (Q.conj z) - Q.B * Q.coord1 (Q.conj z) : ℤ) : 𝓞 K) +
    ((-Q.coord1 (Q.conj z) : ℤ) : 𝓞 K) * Q.ω = z
  rw [hc.1, hc.2]
  conv_rhs => rw [Q.decomp z]
  push_cast; ring

private lemma conj_θ : Q.conj Q.θ = -Q.θ := by
  have hθ : Q.θ = ((Q.B : ℤ) : 𝓞 K) + ((2 : ℤ) : 𝓞 K) * Q.ω := by dsimp only [θ]; push_cast; ring
  have hc := Q.coord_of_pair Q.B 2
  rw [← hθ] at hc
  change ((Q.coord0 Q.θ - Q.B * Q.coord1 Q.θ : ℤ) : 𝓞 K) + ((-Q.coord1 Q.θ : ℤ) : 𝓞 K) * Q.ω = -Q.θ
  rw [hc.1, hc.2, hθ]
  push_cast; ring

private lemma conj_eq_self_iff (z : 𝓞 K) : Q.conj z = z ↔ Q.coord1 z = 0 := by
  set x0 := Q.coord0 z
  set x1 := Q.coord1 z
  have hdef : Q.conj z = ((x0 - Q.B * x1 : ℤ) : 𝓞 K) + ((-x1 : ℤ) : 𝓞 K) * Q.ω := rfl
  have hz : z = (x0 : 𝓞 K) + (x1 : 𝓞 K) * Q.ω := Q.decomp z
  rw [hdef, hz, Q.eq_iff]
  constructor
  · rintro ⟨_, h⟩; omega
  · intro h; simp [h]

private lemma conj_eq_neg_self_iff (z : 𝓞 K) : Q.conj z = -z ↔ 2 * Q.coord0 z - Q.B * Q.coord1 z = 0 := by
  set x0 := Q.coord0 z
  set x1 := Q.coord1 z
  have hdef : Q.conj z = ((x0 - Q.B * x1 : ℤ) : 𝓞 K) + ((-x1 : ℤ) : 𝓞 K) * Q.ω := rfl
  have hz : z = (x0 : 𝓞 K) + (x1 : 𝓞 K) * Q.ω := Q.decomp z
  have hneg : -z = ((-x0 : ℤ) : 𝓞 K) + ((-x1 : ℤ) : 𝓞 K) * Q.ω := by
    rw [hz]; push_cast; ring
  rw [hdef, hneg, Q.eq_iff]
  omega

private def normZ (z : 𝓞 K) : ℤ :=
  (Q.coord0 z) ^ 2 - Q.B * Q.coord0 z * Q.coord1 z + Q.C * (Q.coord1 z) ^ 2

private lemma normZ_cast (z : 𝓞 K) : (Q.normZ z : 𝓞 K) = z * Q.conj z := by
  set x0 := Q.coord0 z
  set x1 := Q.coord1 z
  have hz : z = (x0 : 𝓞 K) + (x1 : 𝓞 K) * Q.ω := Q.decomp z
  have hcz : Q.conj z = ((x0 - Q.B * x1 : ℤ) : 𝓞 K) + ((-x1 : ℤ) : 𝓞 K) * Q.ω := rfl
  have hω := Q.ω_sq
  change ((x0 ^ 2 - Q.B * x0 * x1 + Q.C * x1 ^ 2 : ℤ) : 𝓞 K) = z * Q.conj z
  rw [hcz, hz]
  calc ((x0 ^ 2 - Q.B * x0 * x1 + Q.C * x1 ^ 2 : ℤ) : 𝓞 K)
      = (x0 : 𝓞 K) * ((x0 : 𝓞 K) - (Q.B : 𝓞 K) * (x1 : 𝓞 K)) +
        ((x0 : 𝓞 K) * (-(x1 : 𝓞 K)) +
         (x1 : 𝓞 K) * ((x0 : 𝓞 K) - (Q.B : 𝓞 K) * (x1 : 𝓞 K))) * Q.ω +
        (x1 : 𝓞 K) * (-(x1 : 𝓞 K)) * ((-Q.C : 𝓞 K) + (-Q.B : 𝓞 K) * Q.ω) := by
        push_cast; ring
    _ = (x0 : 𝓞 K) * ((x0 : 𝓞 K) - (Q.B : 𝓞 K) * (x1 : 𝓞 K)) +
        ((x0 : 𝓞 K) * (-(x1 : 𝓞 K)) +
         (x1 : 𝓞 K) * ((x0 : 𝓞 K) - (Q.B : 𝓞 K) * (x1 : 𝓞 K))) * Q.ω +
        (x1 : 𝓞 K) * (-(x1 : 𝓞 K)) * (Q.ω * Q.ω) := by rw [← hω]
    _ = ((x0 : 𝓞 K) + (x1 : 𝓞 K) * Q.ω) *
        (((x0 - Q.B * x1 : ℤ) : 𝓞 K) + ((-x1 : ℤ) : 𝓞 K) * Q.ω) := by
        push_cast; ring

private lemma four_mul_normZ (z : 𝓞 K) :
    4 * Q.normZ z = (2 * Q.coord0 z - Q.B * Q.coord1 z) ^ 2 - Q.D * (Q.coord1 z) ^ 2 := by
  dsimp only [normZ, D]; ring

private lemma normZ_mul (x y : 𝓞 K) : Q.normZ (x * y) = Q.normZ x * Q.normZ y := by
  apply Q.intCast_inj
  rw [Int.cast_mul, Q.normZ_cast, Q.normZ_cast, Q.normZ_cast, map_mul]
  ring

private lemma normZ_intCast (n : ℤ) : Q.normZ (n : 𝓞 K) = n ^ 2 := by
  apply Q.intCast_inj
  rw [Q.normZ_cast, Q.conj_intCast]
  push_cast; ring

private lemma normZ_eq_zero_iff (z : 𝓞 K) : Q.normZ z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h0 : z * Q.conj z = 0 := by rw [← Q.normZ_cast, h, Int.cast_zero]
    rcases mul_eq_zero.mp h0 with hz | hcz
    · exact hz
    · have := congrArg Q.conj hcz
      rw [Q.conj_conj, map_zero] at this
      exact this
  · rintro rfl
    have h0 : (0 : 𝓞 K) = ((0 : ℤ) : 𝓞 K) := by norm_num
    rw [h0, Q.normZ_intCast]; norm_num

private lemma normZ_nonneg_of_D_neg (hD : Q.D < 0) (z : 𝓞 K) : 0 ≤ Q.normZ z := by
  have h := Q.four_mul_normZ z
  have h1 : 0 ≤ (2 * Q.coord0 z - Q.B * Q.coord1 z) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (-Q.D) * (Q.coord1 z) ^ 2 := mul_nonneg (by omega) (sq_nonneg _)
  nlinarith

private lemma normZ_pos_of_D_neg (hD : Q.D < 0) {z : 𝓞 K} (hz : z ≠ 0) : 1 ≤ Q.normZ z := by
  have hge := Q.normZ_nonneg_of_D_neg hD z
  have hne : Q.normZ z ≠ 0 := fun h => hz ((Q.normZ_eq_zero_iff z).mp h)
  omega

private lemma trace_cast (z : 𝓞 K) :
    ((2 * Q.coord0 z - Q.B * Q.coord1 z : ℤ) : 𝓞 K) = z + Q.conj z := by
  set x0 := Q.coord0 z
  set x1 := Q.coord1 z
  have hz : z = (x0 : 𝓞 K) + (x1 : 𝓞 K) * Q.ω := Q.decomp z
  have hcz : Q.conj z = ((x0 - Q.B * x1 : ℤ) : 𝓞 K) + ((-x1 : ℤ) : 𝓞 K) * Q.ω := rfl
  change ((2 * x0 - Q.B * x1 : ℤ) : 𝓞 K) = z + Q.conj z
  rw [hcz, hz]
  push_cast; ring

private lemma two_mul_conj_eq (z : 𝓞 K) :
    2 * Q.conj z = ((2 * Q.coord0 z - Q.B * Q.coord1 z : ℤ) : 𝓞 K) - (Q.coord1 z : 𝓞 K) * Q.θ := by
  have h := congrArg Q.conj (Q.two_mul_eq z)
  rw [map_mul, map_add, map_mul, Q.conj_θ] at h
  have h2 : Q.conj 2 = 2 := by exact map_ofNat Q.conj 2
  rw [h2, Q.conj_intCast, Q.conj_intCast] at h
  linear_combination h

private lemma exists_nonsquare_alpha (Q : QuadData K) :
    ∃ α : ℤ, (α = 2 ∨ α = 3) ∧ ∀ a b : 𝓞 K, a ^ 2 - (α : 𝓞 K) * b ^ 2 = 0 ↔ a = 0 ∧ b = 0 := by
  have hcheck : ∀ α : ℤ, (∀ x y : ℤ, x ^ 2 - α * y ^ 2 = 0 → x = 0 ∧ y = 0) →
      (∀ x y : ℤ, Q.D * x ^ 2 - α * y ^ 2 = 0 → x = 0 ∧ y = 0) →
      ∀ a b : 𝓞 K, a ^ 2 - (α : 𝓞 K) * b ^ 2 = 0 ↔ a = 0 ∧ b = 0 := by
    intro α h1 h2 a b
    constructor
    · intro hab
      by_contra hne
      have hb_ne : b ≠ 0 := by
        intro hb0
        rw [hb0, zero_pow (by decide), mul_zero, sub_zero] at hab
        exact hne ⟨eq_zero_of_pow_eq_zero hab, hb0⟩
      -- Multiply by conj b: (a * conj b)^2 = α * (normZ b)^2
      set u : 𝓞 K := a * Q.conj b
      set m : ℤ := Q.normZ b
      have hm_ne : m ≠ 0 := fun h => hb_ne ((Q.normZ_eq_zero_iff b).mp h)
      have hu_sq : u ^ 2 = (α : 𝓞 K) * (m : 𝓞 K) ^ 2 := by
        have hmb : (m : 𝓞 K) = b * Q.conj b := Q.normZ_cast b
        rw [hmb]
        calc u ^ 2 = a ^ 2 * (Q.conj b) ^ 2 := by dsimp only [u]; ring
          _ = ((α : 𝓞 K) * b ^ 2) * (Q.conj b) ^ 2 := by
              have : a ^ 2 = (α : 𝓞 K) * b ^ 2 := sub_eq_zero.mp hab
              rw [this]
          _ = (α : 𝓞 K) * (b * Q.conj b) ^ 2 := by ring
      set p : ℤ := 2 * Q.coord0 u - Q.B * Q.coord1 u
      set q : ℤ := Q.coord1 u
      have h2u : 2 * u = (p : 𝓞 K) + (q : 𝓞 K) * Q.θ := Q.two_mul_eq u
      have h4u : (p ^ 2 + Q.D * q ^ 2 : ℤ) + ((2 * p * q : ℤ) : 𝓞 K) * Q.θ =
          ((4 * α * m ^ 2 : ℤ) : 𝓞 K) := by
        have h1' : (2 * u) ^ 2 = (4 * α * m ^ 2 : ℤ) := by
          calc (2 * u) ^ 2 = 4 * u ^ 2 := by ring
            _ = 4 * ((α : 𝓞 K) * (m : 𝓞 K) ^ 2) := by rw [hu_sq]
            _ = ((4 * α * m ^ 2 : ℤ) : 𝓞 K) := by push_cast; ring
        rw [h2u] at h1'
        have h2' : ((p : 𝓞 K) + (q : 𝓞 K) * Q.θ) ^ 2 =
            ((p ^ 2 + Q.D * q ^ 2 : ℤ) : 𝓞 K) + ((2 * p * q : ℤ) : 𝓞 K) * Q.θ := by
          calc ((p : 𝓞 K) + (q : 𝓞 K) * Q.θ) ^ 2
              = (p : 𝓞 K) ^ 2 + (q : 𝓞 K) ^ 2 * Q.θ ^ 2 + 2 * (p : 𝓞 K) * (q : 𝓞 K) * Q.θ := by ring
            _ = (p : 𝓞 K) ^ 2 + (q : 𝓞 K) ^ 2 * (Q.D : 𝓞 K) + 2 * (p : 𝓞 K) * (q : 𝓞 K) * Q.θ := by
                rw [Q.θ_sq]
            _ = ((p ^ 2 + Q.D * q ^ 2 : ℤ) : 𝓞 K) + ((2 * p * q : ℤ) : 𝓞 K) * Q.θ := by
                push_cast; ring
        rw [← h2', h1']
      have hθ_coord : ((2 * p * q : ℤ) : 𝓞 K) * Q.θ =
          ((2 * p * q * Q.B : ℤ) : 𝓞 K) + ((4 * p * q : ℤ) : 𝓞 K) * Q.ω := by
        dsimp only [θ]; push_cast; ring
      have hEq : ((p ^ 2 + Q.D * q ^ 2 + 2 * p * q * Q.B : ℤ) : 𝓞 K) + ((4 * p * q : ℤ) : 𝓞 K) * Q.ω =
          ((4 * α * m ^ 2 : ℤ) : 𝓞 K) + ((0 : ℤ) : 𝓞 K) * Q.ω := by
        rw [← h4u, hθ_coord]; push_cast; ring
      obtain ⟨he1, he2⟩ := (Q.eq_iff _ _ _ _).mp hEq
      have hpq : p * q = 0 := by linarith
      rcases mul_eq_zero.mp hpq with hp0 | hq0
      · have hDq : Q.D * q ^ 2 - α * (2 * m) ^ 2 = 0 := by
          rw [hp0] at he1; linarith
        have h2m0 := (h2 q (2 * m) hDq).2
        exact hm_ne (by omega)
      · have hp2 : p ^ 2 - α * (2 * m) ^ 2 = 0 := by
          rw [hq0] at he1; linarith
        have h2m0 := (h1 p (2 * m) hp2).2
        exact hm_ne (by omega)
    · rintro ⟨rfl, rfl⟩; ring
  have hnot_sq_int : ∀ c : ℤ, ¬ IsSquare c → ∀ x y : ℤ, x ^ 2 - c * y ^ 2 = 0 → x = 0 ∧ y = 0 := by
    intro c hnc x y hxy
    by_cases hy : y = 0
    · subst hy; exact ⟨by nlinarith, rfl⟩
    · exfalso
      have hxc : (x : ℚ) ^ 2 = (c : ℚ) * (y : ℚ) ^ 2 := by exact_mod_cast (sub_eq_zero.mp hxy)
      have hyq : (y : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hy
      have hc_sq : ((x : ℚ) / (y : ℚ)) ^ 2 = (c : ℚ) := by field_simp [hyq]; linarith
      have hint : IsIntegral ℤ ((x : ℚ) / (y : ℚ)) := by
        refine ⟨Polynomial.X ^ 2 - Polynomial.C c, ?_, ?_⟩
        · exact Polynomial.monic_X_pow_sub_C c (by decide)
        · rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
          simp [hc_sq]
      obtain ⟨k, hk⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp hint
      have hk2 : (k : ℚ) ^ 2 = (c : ℚ) := by
        have hk' : (k : ℚ) = (x : ℚ) / (y : ℚ) := by simpa using hk
        rw [hk', hc_sq]
      have hkz : k * k = c := by
        have : (k : ℤ) ^ 2 = c := by exact_mod_cast hk2
        linarith
      exact hnc ⟨k, hkz.symm⟩
  have hns2 : ¬ IsSquare (2 : ℤ) := by
    rintro ⟨k, hk⟩
    have : k ≤ -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ 2 ≤ k := by omega
    rcases this with h | rfl | rfl | rfl | h <;> nlinarith
  have hns3 : ¬ IsSquare (3 : ℤ) := by
    rintro ⟨k, hk⟩
    have : k ≤ -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ 2 ≤ k := by omega
    rcases this with h | rfl | rfl | rfl | h <;> nlinarith
  have hns6 : ¬ IsSquare (6 : ℤ) := by
    rintro ⟨k, hk⟩
    have : k ≤ -3 ∨ k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k := by omega
    rcases this with h | rfl | rfl | rfl | rfl | rfl | h <;> nlinarith
  by_cases h2 : ∀ x y : ℤ, Q.D * x ^ 2 - 2 * y ^ 2 = 0 → x = 0 ∧ y = 0
  · exact ⟨2, Or.inl rfl, hcheck 2 (hnot_sq_int 2 hns2) h2⟩
  · push Not at h2
    obtain ⟨x₂, y₂, heq₂, hne₂⟩ := h2
    have hx₂_ne : x₂ ≠ 0 := by
      intro hx0; subst hx0; exact hne₂ rfl (by nlinarith)
    have hy₂_ne : y₂ ≠ 0 := by
      intro hy0; subst hy0
      have hDne : Q.D ≠ 0 := by rcases Q.D_cases with h | h <;> omega
      have hx0 : x₂ = 0 := by
        rcases mul_eq_zero.mp (show Q.D * x₂ ^ 2 = 0 by linarith) with hD0 | hx2
        · exact (hDne hD0).elim
        · exact eq_zero_of_pow_eq_zero hx2
      exact hx₂_ne hx0
    refine ⟨3, Or.inr rfl, hcheck 3 (hnot_sq_int 3 hns3) ?_⟩
    intro x₃ y₃ heq₃
    by_cases hy₃ : y₃ = 0
    · subst hy₃
      have hDne : Q.D ≠ 0 := by rcases Q.D_cases with h | h <;> omega
      rcases mul_eq_zero.mp (show Q.D * x₃ ^ 2 = 0 by linarith) with hD0 | hx3
      · exact (hDne hD0).elim
      · exact ⟨eq_zero_of_pow_eq_zero hx3, rfl⟩
    · exfalso
      have h6 : (2 * y₂ * x₃) ^ 2 - 6 * (x₂ * y₃) ^ 2 = 0 := by
        have hmul : Q.D * ((2 * y₂ * x₃) ^ 2 - 6 * (x₂ * y₃) ^ 2) = 0 := by
          have hA : Q.D * x₂ ^ 2 = 2 * y₂ ^ 2 := by linarith
          have hB : Q.D * x₃ ^ 2 = 3 * y₃ ^ 2 := by linarith
          calc Q.D * ((2 * y₂ * x₃) ^ 2 - 6 * (x₂ * y₃) ^ 2)
              = 4 * y₂ ^ 2 * (Q.D * x₃ ^ 2) - 6 * y₃ ^ 2 * (Q.D * x₂ ^ 2) := by ring
            _ = 4 * y₂ ^ 2 * (3 * y₃ ^ 2) - 6 * y₃ ^ 2 * (2 * y₂ ^ 2) := by rw [hA, hB]
            _ = 0 := by ring
        have hDne : Q.D ≠ 0 := by rcases Q.D_cases with h | h <;> omega
        exact (mul_eq_zero.mp hmul).resolve_left hDne
      have hxy := (hnot_sq_int 6 hns6 _ _ h6).2
      rcases mul_eq_zero.mp hxy with hx0 | hy0
      · exact hx₂_ne hx0
      · exact hy₃ hy0

/-! ### Section 2: Pell Parameter `(A, E)` over `𝓞 K` and Pell Sequences over `ℤ` -/

private lemma exists_pell_param :
    ∃ A E : ℤ, 2 ≤ A ∧ E = A ^ 2 - 1 ∧
      ∀ X Y : 𝓞 K, X ^ 2 - (E : 𝓞 K) * Y ^ 2 = 1 → Q.coord1 X = 0 ∧ Q.coord1 Y = 0 := by
  rcases Q.D_cases with hD_neg | hD_pos
  · -- Imaginary quadratic case: (A, E) = (2, 3)
    refine ⟨2, 3, by omega, by omega, ?_⟩
    intro X Y hXY
    set p : ℤ := Q.normZ X - 3 * Q.normZ Y
    set q : 𝓞 K := Y * Q.conj X - X * Q.conj Y
    have hp_cast : (p : 𝓞 K) = X * Q.conj X - 3 * Y * Q.conj Y := by
      dsimp only [p]; rw [Int.cast_sub, Int.cast_mul, Q.normZ_cast, Q.normZ_cast]; push_cast; ring
    have hcq : Q.conj q = -q := by
      dsimp only [q]; rw [map_sub, map_mul, map_mul, Q.conj_conj, Q.conj_conj]; ring
    have hXYc : (Q.conj X) ^ 2 - 3 * (Q.conj Y) ^ 2 = 1 := by
      have h := congrArg Q.conj hXY
      have h3c : Q.conj 3 = 3 := map_ofNat Q.conj 3
      simpa [map_sub, map_pow, map_mul, h3c] using h
    have hpq_id : (p : 𝓞 K) ^ 2 - 3 * q ^ 2 = 1 := by
      rw [hp_cast]
      calc (X * Q.conj X - 3 * Y * Q.conj Y) ^ 2 - 3 * q ^ 2
          = (X ^ 2 - 3 * Y ^ 2) * ((Q.conj X) ^ 2 - 3 * (Q.conj Y) ^ 2) := by
            dsimp only [q]; ring
        _ = 1 * 1 := by
            have hXY' : X ^ 2 - 3 * Y ^ 2 = 1 := by simpa using hXY
            rw [hXY', hXYc]
        _ = 1 := one_mul 1
    have hnq_cast : -q ^ 2 = (Q.normZ q : 𝓞 K) := by
      rw [Q.normZ_cast, hcq]; ring
    have hpq_int : p ^ 2 + 3 * Q.normZ q = 1 := by
      apply Q.intCast_inj
      push_cast
      linear_combination hpq_id - 3 * hnq_cast
    have hnq_nn : 0 ≤ Q.normZ q := Q.normZ_nonneg_of_D_neg (by omega) q
    have hnq0 : Q.normZ q = 0 := by nlinarith
    have hq0 : q = 0 := (Q.normZ_eq_zero_iff q).mp hnq0
    have hp_sq : p ^ 2 = 1 := by nlinarith
    have hXY' : X ^ 2 - 3 * Y ^ 2 = 1 := by simpa using hXY
    have hcX : Q.conj X = (p : 𝓞 K) * X := by
      calc Q.conj X = (X ^ 2 - 3 * Y ^ 2) * Q.conj X := by rw [hXY', one_mul]
        _ = X * (X * Q.conj X - 3 * Y * Q.conj Y) - 3 * Y * q := by dsimp only [q]; ring
        _ = X * (p : 𝓞 K) - 3 * Y * 0 := by rw [← hp_cast, hq0]
        _ = (p : 𝓞 K) * X := by ring
    have hcY : Q.conj Y = (p : 𝓞 K) * Y := by
      calc Q.conj Y = (X ^ 2 - 3 * Y ^ 2) * Q.conj Y := by rw [hXY', one_mul]
        _ = Y * (X * Q.conj X - 3 * Y * Q.conj Y) - X * q := by dsimp only [q]; ring
        _ = Y * (p : 𝓞 K) - X * 0 := by rw [← hp_cast, hq0]
        _ = (p : 𝓞 K) * Y := by ring
    have hp_cases : p = 1 ∨ p = -1 := by
      have hfac : (p - 1) * (p + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h | h
      · left; omega
      · right; omega
    rcases hp_cases with hp1 | hpm1
    · rw [hp1, Int.cast_one, one_mul] at hcX hcY
      exact ⟨(Q.conj_eq_self_iff X).mp hcX, (Q.conj_eq_self_iff Y).mp hcY⟩
    · exfalso
      rw [hpm1, Int.cast_neg, Int.cast_one, neg_one_mul] at hcX hcY
      have hux := (Q.conj_eq_neg_self_iff X).mp hcX
      have huy := (Q.conj_eq_neg_self_iff Y).mp hcY
      have h2X : 2 * X = (Q.coord1 X : 𝓞 K) * Q.θ := by
        have := Q.two_mul_eq X; rw [hux, Int.cast_zero, zero_add] at this; exact this
      have h2Y : 2 * Y = (Q.coord1 Y : 𝓞 K) * Q.θ := by
        have := Q.two_mul_eq Y; rw [huy, Int.cast_zero, zero_add] at this; exact this
      have h4 : (Q.D * ((Q.coord1 X) ^ 2 - 3 * (Q.coord1 Y) ^ 2) : ℤ) = 4 := by
        apply Q.intCast_inj
        calc ((Q.D * ((Q.coord1 X) ^ 2 - 3 * (Q.coord1 Y) ^ 2) : ℤ) : 𝓞 K)
            = Q.θ ^ 2 * ((Q.coord1 X : 𝓞 K) ^ 2 - 3 * (Q.coord1 Y : 𝓞 K) ^ 2) := by
              rw [Q.θ_sq]; push_cast; ring
          _ = (2 * X) ^ 2 - 3 * (2 * Y) ^ 2 := by rw [h2X, h2Y]; ring
          _ = 4 * (X ^ 2 - 3 * Y ^ 2) := by ring
          _ = 4 * 1 := by rw [hXY']
          _ = ((4 : ℤ) : 𝓞 K) := by norm_num
      have hdiv : (-Q.D) * (3 * (Q.coord1 Y) ^ 2 - (Q.coord1 X) ^ 2) = 4 := by linarith
      have hpos : 0 < 3 * (Q.coord1 Y) ^ 2 - (Q.coord1 X) ^ 2 := by nlinarith
      have hle4 : -Q.D ≤ 4 := by nlinarith
      have hne3 : Q.D ≠ -3 := by intro h3; rw [h3] at hdiv; omega
      have hD4 : Q.D = -4 := by omega
      have hmod3 : 3 * (Q.coord1 Y) ^ 2 - (Q.coord1 X) ^ 2 = 1 := by nlinarith
      have hrem : (Q.coord1 X) % 3 = 0 ∨ (Q.coord1 X) % 3 = 1 ∨ (Q.coord1 X) % 3 = 2 := by omega
      rcases hrem with hr | hr | hr
      · obtain ⟨k, hk⟩ : ∃ k, Q.coord1 X = 3 * k := ⟨Q.coord1 X / 3, by omega⟩
        rw [hk] at hmod3; ring_nf at hmod3; omega
      · obtain ⟨k, hk⟩ : ∃ k, Q.coord1 X = 3 * k + 1 := ⟨Q.coord1 X / 3, by omega⟩
        rw [hk] at hmod3; ring_nf at hmod3; omega
      · obtain ⟨k, hk⟩ : ∃ k, Q.coord1 X = 3 * k + 2 := ⟨Q.coord1 X / 3, by omega⟩
        rw [hk] at hmod3; ring_nf at hmod3; omega
  · -- Real quadratic case: Pell solution a0^2 - D b0^2 = 1, A = 2 a0^2 - 1, E = D (2 a0 b0)^2
    obtain ⟨a0, b0, hab0, hb0_ne⟩ := Pell.exists_of_not_isSquare (by omega : 0 < Q.D) Q.D_not_isSquare
    set A : ℤ := 2 * a0 ^ 2 - 1
    set B0 : ℤ := 2 * a0 * b0
    set E : ℤ := A ^ 2 - 1
    have ha0_sq : 6 ≤ a0 ^ 2 := by
      have hb1 : 1 ≤ b0 ^ 2 := by
        rcases (by omega : b0 ≤ -1 ∨ 1 ≤ b0) with h | h <;> nlinarith
      nlinarith
    have hA_ge : 2 ≤ A := by omega
    have hE_eq : E = Q.D * B0 ^ 2 := by
      dsimp only [E, A, B0]
      have h1 : a0 ^ 2 - 1 = Q.D * b0 ^ 2 := by linarith
      calc (2 * a0 ^ 2 - 1) ^ 2 - 1 = 4 * a0 ^ 2 * (a0 ^ 2 - 1) := by ring
        _ = 4 * a0 ^ 2 * (Q.D * b0 ^ 2) := by rw [h1]
        _ = Q.D * (2 * a0 * b0) ^ 2 := by ring
    have hB0_ne : B0 ≠ 0 := by
      dsimp only [B0]
      have ha0_ne : a0 ≠ 0 := by intro h; rw [h] at ha0_sq; omega
      exact mul_ne_zero (mul_ne_zero (by decide) ha0_ne) hb0_ne
    refine ⟨A, E, hA_ge, rfl, ?_⟩
    intro X Y hXY
    set u : 𝓞 K := X + (B0 : 𝓞 K) * Q.θ * Y
    set v : 𝓞 K := X - (B0 : 𝓞 K) * Q.θ * Y
    have huv : u * v = 1 := by
      calc u * v = X ^ 2 - (B0 : 𝓞 K) ^ 2 * Q.θ ^ 2 * Y ^ 2 := by dsimp only [u, v]; ring
        _ = X ^ 2 - (B0 : 𝓞 K) ^ 2 * (Q.D : 𝓞 K) * Y ^ 2 := by rw [Q.θ_sq]
        _ = X ^ 2 - (E : 𝓞 K) * Y ^ 2 := by rw [hE_eq]; push_cast; ring
        _ = 1 := hXY
    have hnuv : Q.normZ u * Q.normZ v = 1 := by
      rw [← Q.normZ_mul, huv]
      have h1 : (1 : 𝓞 K) = ((1 : ℤ) : 𝓞 K) := by norm_num
      rw [h1, Q.normZ_intCast]; norm_num
    set ε : ℤ := Q.normZ u
    have hε : ε = 1 ∨ ε = -1 := by
      have := Int.eq_one_or_neg_one_of_mul_eq_one hnuv
      exact this
    have hcu : Q.conj u = (ε : 𝓞 K) * v := by
      calc Q.conj u = (u * Q.conj u) * v := by linear_combination -(Q.conj u) * huv
        _ = (ε : 𝓞 K) * v := by rw [← Q.normZ_cast]
    have hcv : Q.conj v = (ε : 𝓞 K) * u := by
      have h := congrArg Q.conj hcu
      rw [Q.conj_conj, map_mul, Q.conj_intCast] at h
      have hε2 : (ε : 𝓞 K) * (ε : 𝓞 K) = 1 := by
        rcases hε with h1 | h1 <;> simp [h1]
      calc Q.conj v = (ε : 𝓞 K) * ((ε : 𝓞 K) * Q.conj v) := by
            rw [← mul_assoc, hε2, one_mul]
        _ = (ε : 𝓞 K) * u := by rw [← h]
    rcases hε with hε1 | hεm1
    · rw [hε1, Int.cast_one, one_mul] at hcu hcv
      have h2c : Q.conj 2 = 2 := map_ofNat Q.conj 2
      have h2ne : (2 : 𝓞 K) ≠ 0 := by
        intro h0; exact (by decide : (2 : ℤ) ≠ 0) (Q.intCast_inj (by rw [Int.cast_zero]; exact_mod_cast h0))
      have hB0ne : (B0 : 𝓞 K) ≠ 0 := fun h0 => hB0_ne (Q.intCast_inj (by rw [Int.cast_zero]; exact h0))
      have hcX : Q.conj X = X := by
        have h2 : 2 * Q.conj X = 2 * X := by
          calc 2 * Q.conj X = Q.conj (u + v) := by
                have : u + v = 2 * X := by dsimp only [u, v]; ring
                rw [this, map_mul, h2c]
            _ = Q.conj u + Q.conj v := map_add _ _ _
            _ = v + u := by rw [hcu, hcv]
            _ = 2 * X := by dsimp only [u, v]; ring
        exact mul_left_cancel₀ h2ne h2
      have hcY : Q.conj Y = Y := by
        have hdiff : Q.conj (u - v) = -(u - v) := by rw [map_sub, hcu, hcv]; ring
        have huv_diff : u - v = 2 * (B0 : 𝓞 K) * Q.θ * Y := by dsimp only [u, v]; ring
        rw [huv_diff] at hdiff
        have hleft : Q.conj (2 * (B0 : 𝓞 K) * Q.θ * Y) = -(2 * (B0 : 𝓞 K) * Q.θ) * Q.conj Y := by
          rw [map_mul, map_mul, map_mul, Q.conj_intCast, Q.conj_θ, h2c]; ring
        rw [hleft] at hdiff
        have hfac : (2 * (B0 : 𝓞 K) * Q.θ) * (Q.conj Y - Y) = 0 := by linear_combination -hdiff
        have hcoef_ne : 2 * (B0 : 𝓞 K) * Q.θ ≠ 0 :=
          mul_ne_zero (mul_ne_zero h2ne hB0ne) Q.θ_ne_zero
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hcoef_ne)
      exact ⟨(Q.conj_eq_self_iff X).mp hcX, (Q.conj_eq_self_iff Y).mp hcY⟩
    · exfalso
      rw [hεm1, Int.cast_neg, Int.cast_one, neg_one_mul] at hcu hcv
      have h2c : Q.conj 2 = 2 := map_ofNat Q.conj 2
      have h2ne : (2 : 𝓞 K) ≠ 0 := by
        intro h0; exact (by decide : (2 : ℤ) ≠ 0) (Q.intCast_inj (by rw [Int.cast_zero]; exact_mod_cast h0))
      have hB0ne : (B0 : 𝓞 K) ≠ 0 := fun h0 => hB0_ne (Q.intCast_inj (by rw [Int.cast_zero]; exact h0))
      have hcX : Q.conj X = -X := by
        have h2 : 2 * Q.conj X = 2 * (-X) := by
          calc 2 * Q.conj X = Q.conj (u + v) := by
                have : u + v = 2 * X := by dsimp only [u, v]; ring
                rw [this, map_mul, h2c]
            _ = Q.conj u + Q.conj v := map_add _ _ _
            _ = -v + -u := by rw [hcu, hcv]
            _ = 2 * (-X) := by dsimp only [u, v]; ring
        exact mul_left_cancel₀ h2ne h2
      have hcY : Q.conj Y = -Y := by
        have hdiff : Q.conj (u - v) = u - v := by rw [map_sub, hcu, hcv]; ring
        have huv_diff : u - v = 2 * (B0 : 𝓞 K) * Q.θ * Y := by dsimp only [u, v]; ring
        rw [huv_diff] at hdiff
        have hleft : Q.conj (2 * (B0 : 𝓞 K) * Q.θ * Y) = -(2 * (B0 : 𝓞 K) * Q.θ) * Q.conj Y := by
          rw [map_mul, map_mul, map_mul, Q.conj_intCast, Q.conj_θ, h2c]; ring
        rw [hleft] at hdiff
        have hfac : (2 * (B0 : 𝓞 K) * Q.θ) * (Q.conj Y + Y) = 0 := by linear_combination -hdiff
        have hcoef_ne : 2 * (B0 : 𝓞 K) * Q.θ ≠ 0 :=
          mul_ne_zero (mul_ne_zero h2ne hB0ne) Q.θ_ne_zero
        have hadd0 := (mul_eq_zero.mp hfac).resolve_left hcoef_ne
        linear_combination hadd0
      have hux := (Q.conj_eq_neg_self_iff X).mp hcX
      have huy := (Q.conj_eq_neg_self_iff Y).mp hcY
      have h2X : 2 * X = (Q.coord1 X : 𝓞 K) * Q.θ := by
        have := Q.two_mul_eq X; rw [hux, Int.cast_zero, zero_add] at this; exact this
      have h2Y : 2 * Y = (Q.coord1 Y : 𝓞 K) * Q.θ := by
        have := Q.two_mul_eq Y; rw [huy, Int.cast_zero, zero_add] at this; exact this
      have h4 : (Q.D * ((Q.coord1 X) ^ 2 - E * (Q.coord1 Y) ^ 2) : ℤ) = 4 := by
        apply Q.intCast_inj
        calc ((Q.D * ((Q.coord1 X) ^ 2 - E * (Q.coord1 Y) ^ 2) : ℤ) : 𝓞 K)
            = Q.θ ^ 2 * ((Q.coord1 X : 𝓞 K) ^ 2 - (E : 𝓞 K) * (Q.coord1 Y : 𝓞 K) ^ 2) := by
              rw [Q.θ_sq]; push_cast; ring
          _ = (2 * X) ^ 2 - (E : 𝓞 K) * (2 * Y) ^ 2 := by rw [h2X, h2Y]; ring
          _ = 4 * (X ^ 2 - (E : 𝓞 K) * Y ^ 2) := by ring
          _ = 4 * 1 := by rw [hXY]
          _ = ((4 : ℤ) : 𝓞 K) := by norm_num
      have hpos : 0 < (Q.coord1 X) ^ 2 - E * (Q.coord1 Y) ^ 2 := by nlinarith
      nlinarith

end QuadData

/-! ### Section 3: Elementary Pell Sequences and CRT Non-Vanishing over `ℤ` -/

private def pellPair (A E : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 =>
      let p := pellPair A E n
      (A * p.1 + E * p.2, p.1 + A * p.2)

private abbrev pellX (A E : ℤ) (n : ℕ) : ℤ := (pellPair A E n).1
private abbrev pellY (A E : ℤ) (n : ℕ) : ℤ := (pellPair A E n).2

private lemma pell_sq (A E : ℤ) (hE : E = A ^ 2 - 1) (n : ℕ) :
    (pellX A E n) ^ 2 - E * (pellY A E n) ^ 2 = 1 := by
  induction n with
  | zero => simp [pellX, pellY, pellPair]
  | succ n ih =>
    simp only [pellX, pellY, pellPair] at ih ⊢
    calc (A * (pellPair A E n).1 + E * (pellPair A E n).2) ^ 2 -
          E * ((pellPair A E n).1 + A * (pellPair A E n).2) ^ 2
        = (A ^ 2 - E) * ((pellPair A E n).1 ^ 2 - E * (pellPair A E n).2 ^ 2) := by ring
      _ = (A ^ 2 - E) * 1 := by rw [ih]
      _ = 1 := by rw [hE]; ring

private lemma pell_pos (A E : ℤ) (hA : 2 ≤ A) (hE : E = A ^ 2 - 1) (n : ℕ) :
    1 ≤ pellX A E n ∧ (1 ≤ n → 1 ≤ pellY A E n) := by
  have hE_pos : 3 ≤ E := by nlinarith
  induction n with
  | zero => simp [pellX, pellY, pellPair]
  | succ n ih =>
    simp only [pellX, pellY, pellPair] at ih ⊢
    rcases n with _ | m
    · simp only [pellPair]
      constructor
      · omega
      · intro _; omega
    · have hy : 1 ≤ (pellPair A E (m + 1)).2 := ih.2 (by omega)
      have hx : 1 ≤ (pellPair A E (m + 1)).1 := ih.1
      constructor
      · nlinarith
      · intro _; nlinarith

private lemma pell_add (A E : ℤ) (m n : ℕ) :
    pellX A E (m + n) = pellX A E m * pellX A E n + E * pellY A E m * pellY A E n ∧
    pellY A E (m + n) = pellX A E m * pellY A E n + pellY A E m * pellX A E n := by
  induction n with
  | zero => simp [pellX, pellY, pellPair]
  | succ n ih =>
    rw [← Nat.add_assoc]
    simp only [pellX, pellY, pellPair] at ih ⊢
    rw [ih.1, ih.2]
    constructor <;> ring

private lemma pell_mul_odd (A E : ℤ) (hE : E = A ^ 2 - 1) (n m : ℕ) :
    (∃ a : ℤ, pellX A E ((2 * m + 1) * n) = pellX A E n + a * (pellY A E n) ^ 2) ∧
    (∃ q b : ℤ, pellY A E ((2 * m + 1) * n) = pellY A E n * q ∧
      q = (2 * (m : ℤ) + 1) + b * (pellY A E n) ^ 2) := by
  set x := pellX A E n
  set y := pellY A E n
  have hxy : x ^ 2 = 1 + E * y ^ 2 := by
    have := pell_sq A E hE n; linarith
  have h2n := pell_add A E n n
  have hX2n : pellX A E (2 * n) = 1 + 2 * E * y ^ 2 := by
    have : 2 * n = n + n := by omega
    rw [this, h2n.1]; dsimp only [x, y] at hxy ⊢; linarith
  have hY2n : pellY A E (2 * n) = 2 * x * y := by
    have : 2 * n = n + n := by omega
    rw [this, h2n.2]; dsimp only [x, y]; ring
  induction m with
  | zero =>
    refine ⟨⟨0, by simp [x]⟩, ⟨1, 0, by simp [y], by ring⟩⟩
  | succ m ih =>
    obtain ⟨⟨a, ha⟩, ⟨q, b, hq, hqb⟩⟩ := ih
    have hidx : (2 * (m + 1) + 1) * n = (2 * m + 1) * n + 2 * n := by ring
    have hstep := pell_add A E ((2 * m + 1) * n) (2 * n)
    rw [← hidx] at hstep
    constructor
    · refine ⟨a + 2 * E * pellX A E ((2 * m + 1) * n) + 2 * E * x * q, ?_⟩
      rw [hstep.1, hX2n, hY2n, hq]
      linear_combination ha
    · refine ⟨2 * x * pellX A E ((2 * m + 1) * n) + q * (1 + 2 * E * y ^ 2),
        2 * E + 2 * a * x + b + 2 * E * q, ?_, ?_⟩
      · rw [hstep.2, hX2n, hY2n, hq]; ring
      · rw [ha, hqb]
        push_cast
        linear_combination 2 * hxy

private lemma int_dvd_sub_of_emod_eq {a b w : ℤ} (h : a % w = b % w) : w ∣ a - b :=
  ⟨a / w - b / w, by linarith [Int.emod_add_mul_ediv a w, Int.emod_add_mul_ediv b w]⟩

private lemma pell_dvd (A E : ℤ) (hE : E = A ^ 2 - 1) (w : ℤ) (hw : 1 ≤ w) :
    ∃ n : ℕ, 1 ≤ n ∧ w ∣ pellY A E n := by
  set m : ℕ := w.toNat
  have hm_pos : 0 < m := by omega
  have hm_cast : (m : ℤ) = w := Int.toNat_of_nonneg (by omega)
  let f : Fin (m * m + 1) → Fin m × Fin m := fun k =>
    (⟨(pellX A E k.val % w).toNat, by
        have h1 : 0 ≤ pellX A E k.val % w := Int.emod_nonneg _ (by omega)
        have h2 : pellX A E k.val % w < w := Int.emod_lt_of_pos _ (by omega)
        omega⟩,
     ⟨(pellY A E k.val % w).toNat, by
        have h1 : 0 ≤ pellY A E k.val % w := Int.emod_nonneg _ (by omega)
        have h2 : pellY A E k.val % w < w := Int.emod_lt_of_pos _ (by omega)
        omega⟩)
  have hcard : Fintype.card (Fin m × Fin m) < Fintype.card (Fin (m * m + 1)) := by
    simp
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hmod_pair : ∀ a b : Fin (m * m + 1), a.val < b.val → f a = f b →
      ∃ n : ℕ, 1 ≤ n ∧ w ∣ pellY A E n := by
    intro a b hab hfab
    have hXeq : pellX A E a.val % w = pellX A E b.val % w := by
      have h1 : (pellX A E a.val % w).toNat = (pellX A E b.val % w).toNat :=
        congrArg (fun p => p.1.val) hfab
      have ha0 : 0 ≤ pellX A E a.val % w := Int.emod_nonneg _ (by omega)
      have hb0 : 0 ≤ pellX A E b.val % w := Int.emod_nonneg _ (by omega)
      omega
    have hYeq : pellY A E a.val % w = pellY A E b.val % w := by
      have h1 : (pellY A E a.val % w).toNat = (pellY A E b.val % w).toNat :=
        congrArg (fun p => p.2.val) hfab
      have ha0 : 0 ≤ pellY A E a.val % w := Int.emod_nonneg _ (by omega)
      have hb0 : 0 ≤ pellY A E b.val % w := Int.emod_nonneg _ (by omega)
      omega
    have hdX : w ∣ pellX A E b.val - pellX A E a.val := int_dvd_sub_of_emod_eq hXeq.symm
    have hdY : w ∣ pellY A E b.val - pellY A E a.val := int_dvd_sub_of_emod_eq hYeq.symm
    set n : ℕ := b.val - a.val
    have hn : 1 ≤ n := by omega
    have hbn : a.val + n = b.val := by omega
    have hadd := pell_add A E a.val n
    rw [hbn] at hadd
    have hsq := pell_sq A E hE a.val
    have hYn : pellY A E n =
        pellX A E a.val * (pellY A E b.val - pellY A E a.val) -
        pellY A E a.val * (pellX A E b.val - pellX A E a.val) := by
      rw [hadd.1, hadd.2]
      linear_combination -pellY A E n * hsq
    refine ⟨n, hn, ?_⟩
    rw [hYn]
    exact dvd_sub (dvd_mul_of_dvd_right hdY _) (dvd_mul_of_dvd_right hdX _)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · exact hmod_pair i j hlt hfeq
  · exact hmod_pair j i hgt hfeq.symm

private lemma crt_nonzero (v : ℤ) (hv : v ≠ 0) :
    ∃ s t : ℤ, v * s = (2 * t + 1) * (3 * t + 1) := by
  set m : ℕ := v.natAbs
  have hm_ne : m ≠ 0 := Int.natAbs_ne_zero.mpr hv
  set k : ℕ := m.factorization 2
  set a : ℕ := 2 ^ k
  set b : ℕ := m / a
  have ha_dvd : a ∣ m := Nat.ordProj_dvd m 2
  have hab : a * b = m := Nat.mul_div_cancel' ha_dvd
  have ha_pos : 0 < a := Nat.pow_pos (by decide)
  have hb_pos : 0 < b := by
    by_contra h
    have hb0 : b = 0 := Nat.eq_zero_of_not_pos h
    rw [hb0, mul_zero] at hab
    exact hm_ne hab.symm
  have hb_odd : ¬ 2 ∣ b := Nat.not_dvd_ordCompl Nat.prime_two hm_ne
  have hcop_2b : Nat.Coprime 2 b := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hb_odd
  have hcop_a3 : Nat.Coprime 3 a := Nat.Coprime.pow_right k (by decide)
  have hcop_ab : Nat.Coprime a b := Nat.Coprime.pow_left k hcop_2b
  -- Solve 3 * x1 + 1 ≡ 0 (mod a)
  have hg1 : Int.gcd (3 : ℤ) (a : ℤ) = 1 := by
    show Int.gcd ((3 : ℕ) : ℤ) (a : ℤ) = 1
    rw [Int.gcd_natCast_natCast]
    exact hcop_a3
  have hbez1 := Int.gcd_eq_gcd_ab (3 : ℤ) (a : ℤ)
  rw [hg1, Nat.cast_one] at hbez1
  set r1 : ℤ := -Int.gcdA (3 : ℤ) (a : ℤ)
  have hr1 : (a : ℤ) ∣ 3 * r1 + 1 := ⟨Int.gcdB (3 : ℤ) (a : ℤ), by dsimp only [r1]; linarith⟩
  set x1 : ℕ := (r1 % (a : ℤ)).toNat
  have hx1 : (a : ℤ) ∣ 3 * (x1 : ℤ) + 1 := by
    have hrem : (x1 : ℤ) = r1 % (a : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    have hsub : (a : ℤ) ∣ r1 - (x1 : ℤ) := by
      rw [hrem]; exact ⟨r1 / (a : ℤ), by linarith [Int.emod_add_mul_ediv r1 (a : ℤ)]⟩
    have : 3 * (x1 : ℤ) + 1 = (3 * r1 + 1) - 3 * (r1 - (x1 : ℤ)) := by ring
    rw [this]; exact dvd_sub hr1 (dvd_mul_of_dvd_right hsub 3)
  -- Solve 2 * x2 + 1 ≡ 0 (mod b)
  have hg2 : Int.gcd (2 : ℤ) (b : ℤ) = 1 := by
    show Int.gcd ((2 : ℕ) : ℤ) (b : ℤ) = 1
    rw [Int.gcd_natCast_natCast]
    exact hcop_2b
  have hbez2 := Int.gcd_eq_gcd_ab (2 : ℤ) (b : ℤ)
  rw [hg2, Nat.cast_one] at hbez2
  set r2 : ℤ := -Int.gcdA (2 : ℤ) (b : ℤ)
  have hr2 : (b : ℤ) ∣ 2 * r2 + 1 := ⟨Int.gcdB (2 : ℤ) (b : ℤ), by dsimp only [r2]; linarith⟩
  set x2 : ℕ := (r2 % (b : ℤ)).toNat
  have hx2 : (b : ℤ) ∣ 2 * (x2 : ℤ) + 1 := by
    have hrem : (x2 : ℤ) = r2 % (b : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    have hsub : (b : ℤ) ∣ r2 - (x2 : ℤ) := by
      rw [hrem]; exact ⟨r2 / (b : ℤ), by linarith [Int.emod_add_mul_ediv r2 (b : ℤ)]⟩
    have : 2 * (x2 : ℤ) + 1 = (2 * r2 + 1) - 2 * (r2 - (x2 : ℤ)) := by ring
    rw [this]; exact dvd_sub hr2 (dvd_mul_of_dvd_right hsub 2)
  -- Combine via Nat.chineseRemainder
  obtain ⟨t, ht1, ht2⟩ := Nat.chineseRemainder hcop_ab x1 x2
  have ha_t : (a : ℤ) ∣ (t : ℤ) - (x1 : ℤ) := by
    have hmod : (t : ℤ) % (a : ℤ) = (x1 : ℤ) % (a : ℤ) := by exact_mod_cast ht1
    exact int_dvd_sub_of_emod_eq hmod
  have hb_t : (b : ℤ) ∣ (t : ℤ) - (x2 : ℤ) := by
    have hmod : (t : ℤ) % (b : ℤ) = (x2 : ℤ) % (b : ℤ) := by exact_mod_cast ht2
    exact int_dvd_sub_of_emod_eq hmod
  have hd_a : (a : ℤ) ∣ 3 * (t : ℤ) + 1 := by
    have : 3 * (t : ℤ) + 1 = (3 * (x1 : ℤ) + 1) + 3 * ((t : ℤ) - (x1 : ℤ)) := by ring
    rw [this]; exact dvd_add hx1 (dvd_mul_of_dvd_right ha_t 3)
  have hd_b : (b : ℤ) ∣ 2 * (t : ℤ) + 1 := by
    have : 2 * (t : ℤ) + 1 = (2 * (x2 : ℤ) + 1) + 2 * ((t : ℤ) - (x2 : ℤ)) := by ring
    rw [this]; exact dvd_add hx2 (dvd_mul_of_dvd_right hb_t 2)
  have hd_m : (m : ℤ) ∣ (2 * (t : ℤ) + 1) * (3 * (t : ℤ) + 1) := by
    have hm_eq : (m : ℤ) = (b : ℤ) * (a : ℤ) := by exact_mod_cast (by linarith : m = b * a)
    rw [hm_eq]
    exact mul_dvd_mul hd_b hd_a
  have hd_v : v ∣ (2 * (t : ℤ) + 1) * (3 * (t : ℤ) + 1) :=
    dvd_trans (Int.dvd_natAbs.mpr dvd_rfl) hd_m
  rcases hd_v with ⟨s, hs⟩
  exact ⟨s, (t : ℤ), hs.symm⟩

/-! ### Section 4: Unified 3-Equation Diophantine Definition of `ℤ` in `𝓞 K` -/

private lemma soundness_D_neg (Q : QuadData K) (hD_neg : Q.D ≤ -3)
    (u v x : 𝓞 K) (yZ : ℤ)
    (hu_ne : u ≠ 0) (hv_ne : v ≠ 0)
    (hnormY : Q.normZ v * Q.normZ (4 * u ^ 4 + 1) = yZ ^ 2)
    (hcoord1_u_of_yZ : yZ ≠ 0 → Q.coord1 u = yZ * Q.coord1 x) :
    Q.coord1 x = 0 ∧ yZ ≠ 0 := by
  have hnu_ge : 1 ≤ Q.normZ u := Q.normZ_pos_of_D_neg (by omega) hu_ne
  have hnv_ge : 1 ≤ Q.normZ v := Q.normZ_pos_of_D_neg (by omega) hv_ne
  set a : 𝓞 K := 4 * u ^ 4
  have hna : Q.normZ a = 16 * (Q.normZ u) ^ 4 := by
    have h4 : Q.normZ (4 : 𝓞 K) = 16 := by
      have : (4 : 𝓞 K) = ((4 : ℤ) : 𝓞 K) := by norm_num
      rw [this, Q.normZ_intCast]; norm_num
    have hpow : ∀ n : ℕ, Q.normZ (u ^ n) = (Q.normZ u) ^ n := by
      intro n; induction n with
      | zero =>
        have : (1 : 𝓞 K) = ((1 : ℤ) : 𝓞 K) := by norm_num
        rw [pow_zero, pow_zero, this, Q.normZ_intCast]; norm_num
      | succ n ih => rw [pow_succ, pow_succ, Q.normZ_mul, ih]
    dsimp only [a]
    rw [Q.normZ_mul, h4, hpow 4]
  set Tr_a : ℤ := 2 * Q.coord0 a - Q.B * Q.coord1 a
  have hTr_sq : Tr_a ^ 2 ≤ 4 * Q.normZ a := by
    have h := Q.four_mul_normZ a
    have hnn : 0 ≤ (-Q.D) * (Q.coord1 a) ^ 2 := mul_nonneg (by omega) (sq_nonneg _)
    nlinarith
  have hTr_lb : -(8 * (Q.normZ u) ^ 2) ≤ Tr_a := by
    have hsq : Tr_a ^ 2 ≤ (8 * (Q.normZ u) ^ 2) ^ 2 := by rw [hna] at hTr_sq; nlinarith
    nlinarith
  have hnw_eq : Q.normZ (4 * u ^ 4 + 1) = Q.normZ a + Tr_a + 1 := by
    apply Q.intCast_inj
    change (Q.normZ (a + 1) : 𝓞 K) = _
    rw [Q.normZ_cast, map_add, map_one]
    have hTr_c : (Tr_a : 𝓞 K) = a + Q.conj a := Q.trace_cast a
    push_cast
    rw [Q.normZ_cast, hTr_c]
    ring
  have hnw_lb : (4 * (Q.normZ u) ^ 2 - 1) ^ 2 ≤ Q.normZ (4 * u ^ 4 + 1) := by
    rw [hnw_eq, hna]
    have h1 : (4 * (Q.normZ u) ^ 2 - 1) ^ 2 = 16 * (Q.normZ u) ^ 4 - 8 * (Q.normZ u) ^ 2 + 1 := by ring
    linarith
  have hpos_lhs : 3 ≤ 4 * (Q.normZ u) ^ 2 - 1 := by
    have hsq1 : 1 ≤ (Q.normZ u) ^ 2 := by nlinarith
    omega
  have hnw_pos : 9 ≤ Q.normZ (4 * u ^ 4 + 1) := by nlinarith
  have hyZ_sq_lb : (4 * (Q.normZ u) ^ 2 - 1) ^ 2 ≤ yZ ^ 2 := by
    have hle : Q.normZ (4 * u ^ 4 + 1) ≤ Q.normZ v * Q.normZ (4 * u ^ 4 + 1) :=
      le_mul_of_one_le_left (by omega) hnv_ge
    linarith
  have hyZ_ne : yZ ≠ 0 := by
    intro h0; rw [h0] at hyZ_sq_lb; nlinarith
  refine ⟨?_, hyZ_ne⟩
  by_contra hx_ne
  have hcu : Q.coord1 u = yZ * Q.coord1 x := hcoord1_u_of_yZ hyZ_ne
  have hx_sq : 1 ≤ (Q.coord1 x) ^ 2 := by
    rcases (by omega : Q.coord1 x ≤ -1 ∨ 1 ≤ Q.coord1 x) with h | h <;> nlinarith
  have hy_sq : 1 ≤ yZ ^ 2 := by
    rcases (by omega : yZ ≤ -1 ∨ 1 ≤ yZ) with h | h <;> nlinarith
  have h4nu : 3 * yZ ^ 2 ≤ 4 * Q.normZ u := by
    have h := Q.four_mul_normZ u
    have h1 : 0 ≤ (2 * Q.coord0 u - Q.B * Q.coord1 u) ^ 2 := sq_nonneg _
    have h2 : (Q.coord1 u) ^ 2 = yZ ^ 2 * (Q.coord1 x) ^ 2 := by rw [hcu]; ring
    have h3 : yZ ^ 2 ≤ (Q.coord1 u) ^ 2 := by
      rw [h2]; exact le_mul_of_one_le_right (sq_nonneg yZ) hx_sq
    have h4 : 3 * (Q.coord1 u) ^ 2 ≤ (-Q.D) * (Q.coord1 u) ^ 2 :=
      mul_le_mul_of_nonneg_right (by omega) (sq_nonneg _)
    linarith
  have h16nu : 9 * (yZ ^ 2) ^ 2 ≤ 16 * (Q.normZ u) ^ 2 := by
    have hmul := mul_le_mul h4nu h4nu (by positivity) (by positivity)
    linarith
  have hy4_ge : yZ ^ 2 ≤ (yZ ^ 2) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hy_sq (sq_nonneg yZ)
    linarith
  have hstrict : yZ ^ 2 < 4 * (Q.normZ u) ^ 2 - 1 := by
    have h1 : 9 * yZ ^ 2 ≤ 16 * (Q.normZ u) ^ 2 := by linarith
    omega
  have hsq_lt : (yZ ^ 2) ^ 2 < (4 * (Q.normZ u) ^ 2 - 1) ^ 2 := by
    have h1 : 0 ≤ yZ ^ 2 := sq_nonneg yZ
    nlinarith
  linarith

private lemma soundness_D_pos (Q : QuadData K) (hD_pos : 5 ≤ Q.D)
    (u v x : 𝓞 K) (yZ : ℤ)
    (hnv_ne : Q.normZ v ≠ 0)
    (hnormY : Q.normZ v * Q.normZ (4 * u ^ 4 + 1) = yZ ^ 2)
    (hcoord1_u_of_yZ : yZ ≠ 0 → Q.coord1 u = yZ * Q.coord1 x) :
    Q.coord1 x = 0 ∧ yZ ≠ 0 := by
  set p : ℤ := 2 * Q.coord0 u - Q.B * Q.coord1 u
  set q : ℤ := Q.coord1 u
  have h2u : 2 * u = (p : 𝓞 K) + (q : 𝓞 K) * Q.θ := Q.two_mul_eq u
  have h2cu : 2 * Q.conj u = (p : 𝓞 K) - (q : 𝓞 K) * Q.θ := Q.two_mul_conj_eq u
  have h8tr : 8 * (u ^ 4 + (Q.conj u) ^ 4) =
      ((p ^ 4 + 6 * Q.D * p ^ 2 * q ^ 2 + Q.D ^ 2 * q ^ 4 : ℤ) : 𝓞 K) := by
    have h16 : (2 * u) ^ 4 + (2 * Q.conj u) ^ 4 =
        2 * ((p ^ 4 + 6 * Q.D * p ^ 2 * q ^ 2 + Q.D ^ 2 * q ^ 4 : ℤ) : 𝓞 K) := by
      rw [h2u, h2cu]
      have hθ2 : Q.θ ^ 2 = (Q.D : 𝓞 K) := Q.θ_sq
      have hθ4 : Q.θ ^ 4 = (Q.D : 𝓞 K) ^ 2 := by
        calc Q.θ ^ 4 = (Q.θ ^ 2) ^ 2 := by ring
          _ = (Q.D : 𝓞 K) ^ 2 := by rw [hθ2]
      calc ((p : 𝓞 K) + (q : 𝓞 K) * Q.θ) ^ 4 + ((p : 𝓞 K) - (q : 𝓞 K) * Q.θ) ^ 4
          = 2 * (p : 𝓞 K) ^ 4 + 12 * (p : 𝓞 K) ^ 2 * (q : 𝓞 K) ^ 2 * Q.θ ^ 2 +
            2 * (q : 𝓞 K) ^ 4 * Q.θ ^ 4 := by ring
        _ = 2 * (p : 𝓞 K) ^ 4 + 12 * (p : 𝓞 K) ^ 2 * (q : 𝓞 K) ^ 2 * (Q.D : 𝓞 K) +
            2 * (q : 𝓞 K) ^ 4 * (Q.D : 𝓞 K) ^ 2 := by rw [hθ2, hθ4]
        _ = 2 * ((p ^ 4 + 6 * Q.D * p ^ 2 * q ^ 2 + Q.D ^ 2 * q ^ 4 : ℤ) : 𝓞 K) := by
            push_cast; ring
    have h2ne : (2 : 𝓞 K) ≠ 0 := by
      intro h0; exact (by decide : (2 : ℤ) ≠ 0) (Q.intCast_inj (by rw [Int.cast_zero]; exact_mod_cast h0))
    apply mul_left_cancel₀ h2ne
    calc 2 * (8 * (u ^ 4 + (Q.conj u) ^ 4)) = (2 * u) ^ 4 + (2 * Q.conj u) ^ 4 := by ring
      _ = 2 * ((p ^ 4 + 6 * Q.D * p ^ 2 * q ^ 2 + Q.D ^ 2 * q ^ 4 : ℤ) : 𝓞 K) := h16
  have h2nw : 2 * Q.normZ (4 * u ^ 4 + 1) =
      32 * (Q.normZ u) ^ 4 + p ^ 4 + 6 * Q.D * p ^ 2 * q ^ 2 + Q.D ^ 2 * q ^ 4 + 2 := by
    apply Q.intCast_inj
    push_cast
    push_cast at h8tr
    rw [Q.normZ_cast, Q.normZ_cast]
    have hcw : Q.conj (4 * u ^ 4 + 1) = 4 * (Q.conj u) ^ 4 + 1 := by
      rw [map_add, map_mul, map_pow, map_one]
      have h4c : Q.conj 4 = 4 := map_ofNat Q.conj 4
      rw [h4c]
    rw [hcw]
    linear_combination h8tr
  have hnw_lb : Q.D ^ 2 * q ^ 4 + 2 ≤ 2 * Q.normZ (4 * u ^ 4 + 1) := by
    have h1 : 0 ≤ (Q.normZ u) ^ 4 := by positivity
    have h2 : 0 ≤ p ^ 4 := by positivity
    have h3 : 0 ≤ Q.D * p ^ 2 * q ^ 2 :=
      mul_nonneg (mul_nonneg (by omega) (sq_nonneg _)) (sq_nonneg _)
    linarith
  have hnw_pos : 1 ≤ Q.normZ (4 * u ^ 4 + 1) := by
    have hnn : 0 ≤ Q.D ^ 2 * q ^ 4 := mul_nonneg (sq_nonneg _) (by positivity)
    linarith
  have hnv_abs : 1 ≤ |Q.normZ v| := by
    rcases lt_or_gt_of_ne hnv_ne with hneg | hpos
    · rw [abs_of_neg hneg]; omega
    · rw [abs_of_pos hpos]; omega
  have hyZ_sq_lb : Q.normZ (4 * u ^ 4 + 1) ≤ yZ ^ 2 := by
    have habs : |Q.normZ v| * Q.normZ (4 * u ^ 4 + 1) = yZ ^ 2 := by
      have h1 : |Q.normZ v * Q.normZ (4 * u ^ 4 + 1)| = |yZ ^ 2| := congrArg abs hnormY
      rw [abs_mul, abs_of_pos (by omega : 0 < Q.normZ (4 * u ^ 4 + 1)), abs_of_nonneg (sq_nonneg yZ)] at h1
      exact h1
    have hle : Q.normZ (4 * u ^ 4 + 1) ≤ |Q.normZ v| * Q.normZ (4 * u ^ 4 + 1) :=
      le_mul_of_one_le_left (by omega) hnv_abs
    linarith
  have hyZ_ne : yZ ≠ 0 := by
    intro h0; rw [h0] at hyZ_sq_lb; omega
  refine ⟨?_, hyZ_ne⟩
  by_contra hx_ne
  have hq_eq : q = yZ * Q.coord1 x := hcoord1_u_of_yZ hyZ_ne
  have hx_sq : 1 ≤ (Q.coord1 x) ^ 2 := by
    rcases (by omega : Q.coord1 x ≤ -1 ∨ 1 ≤ Q.coord1 x) with h | h <;> nlinarith
  have hy_sq : 1 ≤ yZ ^ 2 := by
    rcases (by omega : yZ ≤ -1 ∨ 1 ≤ yZ) with h | h <;> nlinarith
  have hq2 : yZ ^ 2 ≤ q ^ 2 := by
    have : q ^ 2 = yZ ^ 2 * (Q.coord1 x) ^ 2 := by rw [hq_eq]; ring
    rw [this]; exact le_mul_of_one_le_right (sq_nonneg yZ) hx_sq
  have hq4 : (yZ ^ 2) ^ 2 ≤ q ^ 4 := by
    have hmul := mul_le_mul hq2 hq2 (sq_nonneg yZ) (sq_nonneg q)
    have h4 : q ^ 4 = q ^ 2 * q ^ 2 := by ring
    linarith
  have hD2 : 25 ≤ Q.D ^ 2 := by
    have := mul_le_mul hD_pos hD_pos (by decide) (by omega)
    linarith
  have hDq4 : 25 * (yZ ^ 2) ^ 2 ≤ Q.D ^ 2 * q ^ 4 :=
    mul_le_mul hD2 hq4 (by positivity) (by positivity)
  have hy4_ge : yZ ^ 2 ≤ (yZ ^ 2) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hy_sq (sq_nonneg yZ)
    linarith
  linarith

private lemma quad_int_diophantine_iff (Q : QuadData K) (A E : ℤ) (hA : 2 ≤ A) (hE : E = A ^ 2 - 1)
    (hpell : ∀ X Y : 𝓞 K, X ^ 2 - (E : 𝓞 K) * Y ^ 2 = 1 → Q.coord1 X = 0 ∧ Q.coord1 Y = 0)
    (z : 𝓞 K) :
    (∃ n : ℤ, z = (n : 𝓞 K)) ↔
      ∃ X U v x s t : 𝓞 K,
        let w : 𝓞 K := 4 * (2 * z + 1) ^ 4 + 1
        X ^ 2 - (E : 𝓞 K) * (v * w) ^ 2 - 1 = 0 ∧
        U ^ 2 - (E : 𝓞 K) * (v * w * (2 * z + 1 - x * (v * w))) ^ 2 - 1 = 0 ∧
        v * s - (2 * t + 1) * (3 * t + 1) = 0 := by
  constructor
  · -- Completeness: z ∈ ℤ → construct witnesses in ℤ ⊆ 𝓞 K
    rintro ⟨n, rfl⟩
    set wZ : ℤ := 4 * (2 * n + 1) ^ 4 + 1
    have hwZ_pos : 1 ≤ wZ := by
      dsimp only [wZ]
      have : 0 ≤ (2 * n + 1) ^ 4 := by positivity
      linarith
    obtain ⟨m, hm_ge, hm_dvd⟩ := pell_dvd A E hE wZ hwZ_pos
    rcases hm_dvd with ⟨vZ, hvZ⟩
    have hYm_pos : 1 ≤ pellY A E m := (pell_pos A E hA hE m).2 hm_ge
    have hvZ_ne : vZ ≠ 0 := by
      intro hv0; rw [hv0, mul_zero] at hvZ; omega
    obtain ⟨sZ, tZ, hstZ⟩ := crt_nonzero vZ hvZ_ne
    set k : ℕ := (2 * n + 1).natAbs
    have hk_odd : k % 2 = 1 := by
      dsimp only [k]
      have : (2 * n + 1) % 2 = 1 := by omega
      omega
    set r : ℕ := k / 2
    have hk_eq : k = 2 * r + 1 := by omega
    obtain ⟨_, qZ, bZ, hqZ, hqbZ⟩ := pell_mul_odd A E hE m r
    rw [← hk_eq] at hqZ
    have hkr_cast : (2 * (r : ℤ) + 1) = (k : ℤ) := by exact_mod_cast hk_eq.symm
    rw [hkr_cast] at hqbZ
    have hsign : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ 2 * n + 1 = ε * (k : ℤ) := by
      rcases le_or_gt 0 (2 * n + 1) with hnn | hneg
      · refine ⟨1, Or.inl rfl, ?_⟩
        have : (k : ℤ) = 2 * n + 1 := Int.natAbs_of_nonneg hnn
        linarith
      · refine ⟨-1, Or.inr rfl, ?_⟩
        have : (k : ℤ) = -(2 * n + 1) := Int.ofNat_natAbs_of_nonpos (by omega)
        linarith
    rcases hsign with ⟨ε, hε, h2n1⟩
    set xZ : ℤ := -ε * bZ * pellY A E m
    refine ⟨(pellX A E m : 𝓞 K), (pellX A E (k * m) : 𝓞 K),
      (vZ : 𝓞 K), (xZ : 𝓞 K), (sZ : 𝓞 K), (tZ : 𝓞 K), ?_, ?_, ?_⟩
    · have hvw : (vZ : 𝓞 K) * (4 * (2 * (n : 𝓞 K) + 1) ^ 4 + 1) = (pellY A E m : 𝓞 K) := by
        have : vZ * wZ = pellY A E m := by linarith
        rw [← this]; dsimp only [wZ]; push_cast; ring
      rw [hvw]
      have hsq := pell_sq A E hE m
      have : ((pellX A E m ^ 2 - E * pellY A E m ^ 2 - 1 : ℤ) : 𝓞 K) = 0 := by
        rw [show pellX A E m ^ 2 - E * pellY A E m ^ 2 - 1 = 0 by linarith]; simp
      simpa using this
    · have hvw : (vZ : 𝓞 K) * (4 * (2 * (n : 𝓞 K) + 1) ^ 4 + 1) = (pellY A E m : 𝓞 K) := by
        have : vZ * wZ = pellY A E m := by linarith
        rw [← this]; dsimp only [wZ]; push_cast; ring
      rw [hvw]
      have hinner : (2 * (n : 𝓞 K) + 1 - (xZ : 𝓞 K) * (pellY A E m : 𝓞 K)) = ((ε * qZ : ℤ) : 𝓞 K) := by
        have hz_eq : 2 * n + 1 - xZ * pellY A E m = ε * qZ := by
          dsimp only [xZ]; rw [h2n1, hqbZ]; ring
        rw [← hz_eq]; push_cast; ring
      rw [hinner]
      have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
      have hsq := pell_sq A E hE (k * m)
      have hprod : (pellY A E m * (ε * qZ)) ^ 2 = pellY A E (k * m) ^ 2 := by
        rw [hqZ]
        calc (pellY A E m * (ε * qZ)) ^ 2 = ε ^ 2 * (pellY A E m * qZ) ^ 2 := by ring
          _ = 1 * (pellY A E m * qZ) ^ 2 := by rw [hε2]
          _ = (pellY A E m * qZ) ^ 2 := one_mul _
      have h0 : pellX A E (k * m) ^ 2 - E * (pellY A E m * (ε * qZ)) ^ 2 - 1 = 0 := by
        rw [hprod]; linarith
      have : ((pellX A E (k * m) ^ 2 - E * (pellY A E m * (ε * qZ)) ^ 2 - 1 : ℤ) : 𝓞 K) = 0 := by
        rw [h0]; simp
      simpa using this
    · have h0 : vZ * sZ - (2 * tZ + 1) * (3 * tZ + 1) = 0 := by linarith
      have : ((vZ * sZ - (2 * tZ + 1) * (3 * tZ + 1) : ℤ) : 𝓞 K) = 0 := by rw [h0]; simp
      simpa using this
  · -- Soundness: witnesses in 𝓞 K → z ∈ ℤ (100% pure ℤ norm arithmetic!)
    rintro ⟨X, U, v, x, s, t, h1, h2, h3⟩
    set u : 𝓞 K := 2 * z + 1
    set w : 𝓞 K := 4 * u ^ 4 + 1
    set Y : 𝓞 K := v * w
    have hv_ne : v ≠ 0 := by
      intro hv0
      rw [hv0, zero_mul, zero_sub, neg_eq_zero] at h3
      rcases mul_eq_zero.mp h3 with h2t | h3t
      · exact Q.two_mul_add_one_ne_zero t h2t
      · exact Q.three_mul_add_one_ne_zero t h3t
    have hnv_ne : Q.normZ v ≠ 0 := fun h => hv_ne ((Q.normZ_eq_zero_iff v).mp h)
    have h1' : X ^ 2 - (E : 𝓞 K) * Y ^ 2 = 1 := by linear_combination h1
    have hY_c1 : Q.coord1 Y = 0 := (hpell X Y h1').2
    obtain ⟨yZ, hyZ⟩ := (Q.coord1_eq_zero_iff Y).mp hY_c1
    have h2' : U ^ 2 - (E : 𝓞 K) * (Y * (u - x * Y)) ^ 2 = 1 := by linear_combination h2
    have hYu_c1 : Q.coord1 (Y * (u - x * Y)) = 0 := (hpell U (Y * (u - x * Y)) h2').2
    have hnormY : Q.normZ v * Q.normZ w = yZ ^ 2 := by
      rw [← Q.normZ_mul, show v * w = Y from rfl, hyZ, Q.normZ_intCast]
    have hu_ne : u ≠ 0 := Q.two_mul_add_one_ne_zero z
    have hcoord1_u_of_yZ : yZ ≠ 0 → Q.coord1 u = yZ * Q.coord1 x := by
      intro hyZ_ne
      have hmul : Q.coord1 ((yZ : 𝓞 K) * (u - x * (yZ : 𝓞 K))) = 0 := by
        simpa [hyZ] using hYu_c1
      rw [Q.coord1_intMul] at hmul
      have hsub0 : Q.coord1 (u - x * (yZ : 𝓞 K)) = 0 :=
        (mul_eq_zero.mp hmul).resolve_left hyZ_ne
      rw [Q.coord1_sub, mul_comm x (yZ : 𝓞 K), Q.coord1_intMul] at hsub0
      omega
    have hx_c1_zero : Q.coord1 x = 0 ∧ yZ ≠ 0 := by
      rcases Q.D_cases with hD_neg | hD_pos
      · exact soundness_D_neg Q hD_neg u v x yZ hu_ne hv_ne hnormY hcoord1_u_of_yZ
      · exact soundness_D_pos Q hD_pos u v x yZ hnv_ne hnormY hcoord1_u_of_yZ
    -- From coord1 x = 0 and yZ ≠ 0, deduce coord1 u = 0, hence coord1 z = 0
    have hcu0 : Q.coord1 u = 0 := by
      rw [hcoord1_u_of_yZ hx_c1_zero.2, hx_c1_zero.1, mul_zero]
    have hcz0 : Q.coord1 z = 0 := by
      have h2 : (2 : 𝓞 K) * z = ((2 : ℤ) : 𝓞 K) * z := by norm_num
      have h1 : (1 : 𝓞 K) = ((1 : ℤ) : 𝓞 K) := by norm_num
      dsimp only [u] at hcu0
      rw [h2, h1, Q.coord1_add, Q.coord1_intMul, Q.coord1_intCast] at hcu0
      omega
    exact (Q.coord1_eq_zero_iff z).mp hcz0

end QuadRing

/-! ### Section 5: Polynomial List Algebra, Combination, and `Primrec` -/

private abbrev PolyList := List (List ℕ × ℤ)

private def zipAdd (N : ℕ) (l₁ l₂ : List ℕ) : List ℕ :=
  (List.range N).map fun k => l₁.getD k 0 + l₂.getD k 0

private def polyConst (N : ℕ) (c : ℤ) : PolyList :=
  [(List.replicate N 0, c)]

private def polyVar (N i : ℕ) : PolyList :=
  [((List.range N).map (fun j => if j = i then 1 else 0), 1)]

private def polyAdd (p q : PolyList) : PolyList :=
  p ++ q

private def polyScale (c : ℤ) (p : PolyList) : PolyList :=
  p.map fun m => (m.1, c * m.2)

private def polySub (p q : PolyList) : PolyList :=
  polyAdd p (polyScale (-1) q)

private def polyMul (N : ℕ) (p q : PolyList) : PolyList :=
  p.flatMap fun m₁ => q.map fun m₂ => (zipAdd N m₁.1 m₂.1, m₁.2 * m₂.2)

private def polySq (N : ℕ) (p : PolyList) : PolyList :=
  polyMul N p p

private def polyCombine (N : ℕ) (α : ℤ) (p q : PolyList) : PolyList :=
  polyAdd (polySq N p) (polyScale (-α) (polySq N q))

private def evalPoly {R : Type*} [CommRing R] {N : ℕ} (p : PolyList) (x : Fin N → R) : R :=
  (p.map fun m => (m.2 : R) * ∏ i : Fin N, x i ^ m.1.getD i.val 0).sum

private lemma length_zipAdd (N : ℕ) (l₁ l₂ : List ℕ) : (zipAdd N l₁ l₂).length = N := by
  simp [zipAdd]

private lemma getD_zipAdd (N : ℕ) (l₁ l₂ : List ℕ) {i : ℕ} (hi : i < N) :
    (zipAdd N l₁ l₂).getD i 0 = l₁.getD i 0 + l₂.getD i 0 := by
  simp [zipAdd, hi]

private lemma valid_polyConst (N : ℕ) (c : ℤ) :
    ∀ m ∈ polyConst N c, m.1.length = N := by
  intro m hm; simp [polyConst] at hm; rw [hm]; simp

private lemma valid_polyVar (N i : ℕ) :
    ∀ m ∈ polyVar N i, m.1.length = N := by
  intro m hm; simp [polyVar] at hm; rw [hm]; simp

private lemma valid_polyAdd {N : ℕ} {p q : PolyList}
    (hp : ∀ m ∈ p, m.1.length = N) (hq : ∀ m ∈ q, m.1.length = N) :
    ∀ m ∈ polyAdd p q, m.1.length = N := by
  intro m hm
  rcases List.mem_append.mp hm with h1 | h2
  · exact hp m h1
  · exact hq m h2

private lemma valid_polyScale {N : ℕ} (c : ℤ) {p : PolyList}
    (hp : ∀ m ∈ p, m.1.length = N) :
    ∀ m ∈ polyScale c p, m.1.length = N := by
  intro m hm
  rcases List.mem_map.mp hm with ⟨m', hm', rfl⟩
  exact hp m' hm'

private lemma valid_polySub {N : ℕ} {p q : PolyList}
    (hp : ∀ m ∈ p, m.1.length = N) (hq : ∀ m ∈ q, m.1.length = N) :
    ∀ m ∈ polySub p q, m.1.length = N :=
  valid_polyAdd hp (valid_polyScale (-1) hq)

private lemma valid_polyMul (N : ℕ) (p q : PolyList) :
    ∀ m ∈ polyMul N p q, m.1.length = N := by
  intro m hm
  rcases List.mem_flatMap.mp hm with ⟨m₁, _, hm₁⟩
  rcases List.mem_map.mp hm₁ with ⟨m₂, _, rfl⟩
  exact length_zipAdd N m₁.1 m₂.1

private lemma valid_polyCombine (N : ℕ) (α : ℤ) (p q : PolyList) :
    ∀ m ∈ polyCombine N α p q, m.1.length = N :=
  valid_polyAdd (valid_polyMul N p p) (valid_polyScale (-α) (valid_polyMul N q q))

private lemma eval_polyConst {R : Type*} [CommRing R] (N : ℕ) (c : ℤ) (x : Fin N → R) :
    evalPoly (polyConst N c) x = (c : R) := by
  simp only [evalPoly, polyConst, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hprod : (∏ i : Fin N, x i ^ (List.replicate N 0).getD i.val 0) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    have : (List.replicate N 0).getD i.val 0 = 0 := by
      simp [i.isLt]
    rw [this, pow_zero]
  rw [hprod, mul_one]

private lemma eval_polyVar_nat {R : Type*} [CommRing R] (N i : ℕ) (hi : i < N) (x : Fin N → R) :
    evalPoly (polyVar N i) x = x ⟨i, hi⟩ := by
  simp only [evalPoly, polyVar, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, Int.cast_one, one_mul]
  let fi : Fin N := ⟨i, hi⟩
  have hprod : (∏ j : Fin N, x j ^ ((List.range N).map (fun k => if k = i then 1 else 0)).getD j.val 0) =
      ∏ j : Fin N, if j = fi then x j else 1 := by
    apply Finset.prod_congr rfl
    intro j _
    have hget : ((List.range N).map (fun k => if k = i then 1 else 0)).getD j.val 0 =
        if j.val = i then 1 else 0 := by
      simp [j.isLt]
    rw [hget]
    by_cases hji : j = fi
    · subst hji; simp [fi]
    · have : j.val ≠ i := fun h => hji (Fin.ext h)
      simp [hji, this]
  rw [hprod, Finset.prod_ite_eq']
  simp [fi]

private lemma eval_polyAdd {R : Type*} [CommRing R] {N : ℕ} (p q : PolyList) (x : Fin N → R) :
    evalPoly (polyAdd p q) x = evalPoly p x + evalPoly q x := by
  simp [evalPoly, polyAdd, List.map_append, List.sum_append]

private lemma eval_polyScale {R : Type*} [CommRing R] {N : ℕ} (c : ℤ) (p : PolyList) (x : Fin N → R) :
    evalPoly (polyScale c p) x = (c : R) * evalPoly p x := by
  induction p with
  | nil => simp [evalPoly, polyScale]
  | cons hd tl ih =>
    simp only [evalPoly, polyScale, List.map_cons, List.sum_cons, Int.cast_mul] at ih ⊢
    rw [ih]; ring

private lemma eval_polySub {R : Type*} [CommRing R] {N : ℕ} (p q : PolyList) (x : Fin N → R) :
    evalPoly (polySub p q) x = evalPoly p x - evalPoly q x := by
  rw [polySub, eval_polyAdd, eval_polyScale]
  push_cast; ring

private lemma eval_polyMul_single {R : Type*} [CommRing R] {N : ℕ}
    (m₁ : List ℕ × ℤ) (q : PolyList) (x : Fin N → R) :
    evalPoly (q.map fun m₂ => (zipAdd N m₁.1 m₂.1, m₁.2 * m₂.2)) x =
      ((m₁.2 : R) * ∏ i : Fin N, x i ^ m₁.1.getD i.val 0) * evalPoly q x := by
  induction q with
  | nil => simp [evalPoly]
  | cons m₂ qtl ihq =>
    simp only [evalPoly, List.map_cons, List.sum_cons] at ihq ⊢
    rw [ihq]
    have hprod : (∏ i : Fin N, x i ^ (zipAdd N m₁.1 m₂.1).getD i.val 0) =
        (∏ i : Fin N, x i ^ m₁.1.getD i.val 0) * (∏ i : Fin N, x i ^ m₂.1.getD i.val 0) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [getD_zipAdd N m₁.1 m₂.1 i.isLt, pow_add]
    rw [hprod, Int.cast_mul]; ring

private lemma eval_polyMul {R : Type*} [CommRing R] {N : ℕ} (p q : PolyList) (x : Fin N → R) :
    evalPoly (polyMul N p q) x = evalPoly p x * evalPoly q x := by
  induction p with
  | nil => simp [evalPoly, polyMul]
  | cons m₁ tl ih =>
    have hcons : polyMul N (m₁ :: tl) q =
        (q.map fun m₂ => (zipAdd N m₁.1 m₂.1, m₁.2 * m₂.2)) ++ polyMul N tl q := rfl
    rw [hcons]
    have hadd : evalPoly ((q.map fun m₂ => (zipAdd N m₁.1 m₂.1, m₁.2 * m₂.2)) ++ polyMul N tl q) x =
        evalPoly (q.map fun m₂ => (zipAdd N m₁.1 m₂.1, m₁.2 * m₂.2)) x + evalPoly (polyMul N tl q) x := by
      simp [evalPoly, List.map_append, List.sum_append]
    rw [hadd, ih, eval_polyMul_single]
    simp only [evalPoly, List.map_cons, List.sum_cons]
    ring

private lemma eval_polyCombine {R : Type*} [CommRing R] {N : ℕ} (α : ℤ) (p q : PolyList) (x : Fin N → R) :
    evalPoly (polyCombine N α p q) x = (evalPoly p x) ^ 2 - (α : R) * (evalPoly q x) ^ 2 := by
  rw [polyCombine, eval_polyAdd, eval_polyScale, polySq, polySq, eval_polyMul, eval_polyMul]
  push_cast; ring

private lemma foldl_polyCombine_valid {N : ℕ} (α : ℤ) (p₀ : PolyList) (ps : List PolyList)
    (hp₀ : ∀ m ∈ p₀, m.1.length = N) :
    ∀ m ∈ ps.foldl (polyCombine N α) p₀, m.1.length = N := by
  induction ps generalizing p₀ with
  | nil => exact hp₀
  | cons p tl ih =>
    exact ih (polyCombine N α p₀ p) (valid_polyCombine N α p₀ p)

private lemma foldl_polyCombine_eval_zero {R : Type*} [CommRing R] {N : ℕ} (α : ℤ)
    (hα : ∀ a b : R, a ^ 2 - (α : R) * b ^ 2 = 0 ↔ a = 0 ∧ b = 0)
    (p₀ : PolyList) (ps : List PolyList) (x : Fin N → R) :
    evalPoly (ps.foldl (polyCombine N α) p₀) x = 0 ↔
      evalPoly p₀ x = 0 ∧ ∀ p ∈ ps, evalPoly p x = 0 := by
  induction ps generalizing p₀ with
  | nil => simp
  | cons p tl ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    rw [ih (polyCombine N α p₀ p), eval_polyCombine, hα]
    tauto

/-! ### Section 6: The Fixed 7-Variable Integrality Polynomial `Φ` and Variable Lifting -/

-- Variables of Φ (arity 7): 0 ↦ z, 1 ↦ X, 2 ↦ U, 3 ↦ v, 4 ↦ x, 5 ↦ s, 6 ↦ t
private def phiPoly (E α : ℤ) : PolyList :=
  let z := polyVar 7 0
  let X := polyVar 7 1
  let U := polyVar 7 2
  let v := polyVar 7 3
  let x := polyVar 7 4
  let s := polyVar 7 5
  let t := polyVar 7 6
  let one := polyConst 7 1
  let u := polyAdd (polyScale 2 z) one
  let u2 := polySq 7 u
  let u4 := polySq 7 u2
  let w := polyAdd (polyScale 4 u4) one
  let Y := polyMul 7 v w
  let P1 := polySub (polySub (polySq 7 X) (polyScale E (polySq 7 Y))) one
  let inner := polyMul 7 Y (polySub u (polyMul 7 x Y))
  let P2 := polySub (polySub (polySq 7 U) (polyScale E (polySq 7 inner))) one
  let P3 := polySub (polyMul 7 v s) (polyMul 7 (polyAdd (polyScale 2 t) one) (polyAdd (polyScale 3 t) one))
  polyCombine 7 α (polyCombine 7 α P1 P2) P3

private lemma eval_phiPoly {R : Type*} [CommRing R] (E α : ℤ)
    (hα : ∀ a b : R, a ^ 2 - (α : R) * b ^ 2 = 0 ↔ a = 0 ∧ b = 0)
    (y : Fin 7 → R) :
    evalPoly (phiPoly E α) y = 0 ↔
      let z := y 0; let X := y 1; let U := y 2; let v := y 3
      let x := y 4; let s := y 5; let t := y 6
      let w := 4 * (2 * z + 1) ^ 4 + 1
      X ^ 2 - (E : R) * (v * w) ^ 2 - 1 = 0 ∧
      U ^ 2 - (E : R) * (v * w * (2 * z + 1 - x * (v * w))) ^ 2 - 1 = 0 ∧
      v * s - (2 * t + 1) * (3 * t + 1) = 0 := by
  dsimp only [phiPoly]
  rw [eval_polyCombine, hα, eval_polyCombine, hα]
  have hv0 : evalPoly (polyVar 7 0) y = y 0 := eval_polyVar_nat 7 0 (by decide) y
  have hv1 : evalPoly (polyVar 7 1) y = y 1 := eval_polyVar_nat 7 1 (by decide) y
  have hv2 : evalPoly (polyVar 7 2) y = y 2 := eval_polyVar_nat 7 2 (by decide) y
  have hv3 : evalPoly (polyVar 7 3) y = y 3 := eval_polyVar_nat 7 3 (by decide) y
  have hv4 : evalPoly (polyVar 7 4) y = y 4 := eval_polyVar_nat 7 4 (by decide) y
  have hv5 : evalPoly (polyVar 7 5) y = y 5 := eval_polyVar_nat 7 5 (by decide) y
  have hv6 : evalPoly (polyVar 7 6) y = y 6 := eval_polyVar_nat 7 6 (by decide) y
  simp only [eval_polySub, eval_polyAdd, eval_polyScale, polySq, eval_polyMul, eval_polyConst,
    hv0, hv1, hv2, hv3, hv4, hv5, hv6]
  have hc1 : ((1 : ℤ) : R) = 1 := by norm_num
  have hc2 : ((2 : ℤ) : R) = 2 := by norm_num
  have hc3 : ((3 : ℤ) : R) = 3 := by norm_num
  have hc4 : ((4 : ℤ) : R) = 4 := by norm_num
  rw [hc1, hc2, hc3, hc4]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · linear_combination h1
    · linear_combination h2
    · linear_combination h3
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · linear_combination h1
    · linear_combination h2
    · linear_combination h3

private def padExp (m : ℕ) (e : List ℕ) : List ℕ :=
  (List.range (7 * m)).map fun j => if j < m then e.getD j 0 else 0

private def liftExp (m i : ℕ) (e : List ℕ) : List ℕ :=
  (List.range (7 * m)).map fun j =>
    if j = i then e.getD 0 0
    else if m + 6 * i ≤ j ∧ j < m + 6 * i + 6 then e.getD (j - (m + 6 * i) + 1) 0
    else 0

private def padInput (m : ℕ) (mons : List (List ℕ × (Fin 1 → ℤ))) : PolyList :=
  mons.map fun mon => (padExp m mon.1, mon.2 0)

private def liftPoly (m i : ℕ) (p : PolyList) : PolyList :=
  p.map fun mon => (liftExp m i mon.1, mon.2)

private lemma valid_padInput (m : ℕ) (mons : List (List ℕ × (Fin 1 → ℤ))) :
    ∀ mon ∈ padInput m mons, mon.1.length = 7 * m := by
  intro mon hm
  rcases List.mem_map.mp hm with ⟨a, _, rfl⟩
  simp [padExp]

private lemma eval_padInput {R : Type*} [CommRing R] (m : ℕ)
    (mons : List (List ℕ × (Fin 1 → ℤ))) (x : Fin (7 * m) → R) :
    evalPoly (padInput m mons) x =
      (mons.map fun mon => (mon.2 0 : R) * ∏ i : Fin m, x ⟨i.val, by omega⟩ ^ mon.1.getD i.val 0).sum := by
  simp only [evalPoly, padInput, List.map_map]
  congr 1
  refine List.map_congr_left fun mon _ => ?_
  dsimp only [Function.comp_apply]
  congr 1
  have hsplit : (∏ j : Fin (7 * m), x j ^ (padExp m mon.1).getD j.val 0) =
      ∏ j : Fin (7 * m), if j.val < m then x j ^ mon.1.getD j.val 0 else 1 := by
    apply Finset.prod_congr rfl
    intro j _
    have hget : (padExp m mon.1).getD j.val 0 = if j.val < m then mon.1.getD j.val 0 else 0 := by
      simp [padExp, j.isLt]
    rw [hget]
    split_ifs <;> simp
  rw [hsplit]
  rw [← Finset.prod_filter]
  refine Finset.prod_bij (fun (j : Fin (7 * m)) (hj : j ∈ Finset.univ.filter (fun j : Fin (7 * m) => j.val < m)) =>
      (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin m)) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a₁ _ a₂ _ h
    exact Fin.ext (congrArg (fun z : Fin m => z.val) h)
  · intro i _
    exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩
  · intro j _; rfl

private def slice7 {R : Type*} (m : ℕ) (i : Fin m) (x : Fin (7 * m) → R) : Fin 7 → R :=
  fun k =>
    if hk : k.val = 0 then x ⟨i.val, by omega⟩
    else x ⟨m + 6 * i.val + (k.val - 1), by omega⟩

private lemma eval_liftPoly {R : Type*} [CommRing R] (m : ℕ) (i : Fin m) (p : PolyList)
    (x : Fin (7 * m) → R) :
    evalPoly (liftPoly m i.val p) x = evalPoly p (slice7 m i x) := by
  simp only [evalPoly, liftPoly, List.map_map]
  congr 1
  refine List.map_congr_left fun mon _ => ?_
  dsimp only [Function.comp_apply]
  congr 1
  let f : Fin 7 → Fin (7 * m) := fun k =>
    if k.val = 0 then ⟨i.val, by omega⟩
    else ⟨m + 6 * i.val + (k.val - 1), by omega⟩
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ h
    have hv := congrArg Fin.val h
    dsimp only [f] at hv
    split_ifs at hv with h1 h2 h2
    · exact Fin.ext (by omega)
    · exfalso; simp only at hv; omega
    · exfalso; simp only at hv; omega
    · simp only at hv; exact Fin.ext (by omega)
  have hval : ∀ j : Fin (7 * m),
      (liftExp m i.val mon.1).getD j.val 0 =
        if j.val = i.val then mon.1.getD 0 0
        else if m + 6 * i.val ≤ j.val ∧ j.val < m + 6 * i.val + 6 then
          mon.1.getD (j.val - (m + 6 * i.val) + 1) 0
        else 0 := by
    intro j
    simp [liftExp, j.isLt]
  have hprod_eq : (∏ j : Fin (7 * m), x j ^ (liftExp m i.val mon.1).getD j.val 0) =
      ∏ j ∈ Finset.univ.image f, x j ^ (liftExp m i.val mon.1).getD j.val 0 := by
    symm
    apply Finset.prod_subset (Finset.subset_univ _)
    intro j _ hj
    rw [hval j]
    have hnot1 : j.val ≠ i.val := by
      intro h
      apply hj
      refine Finset.mem_image.mpr ⟨0, Finset.mem_univ _, ?_⟩
      exact Fin.ext (by simp [f, h])
    have hnot2 : ¬ (m + 6 * i.val ≤ j.val ∧ j.val < m + 6 * i.val + 6) := by
      rintro ⟨hle, hlt⟩
      apply hj
      refine Finset.mem_image.mpr ⟨⟨j.val - (m + 6 * i.val) + 1, by omega⟩, Finset.mem_univ _, ?_⟩
      apply Fin.ext
      dsimp only [f]
      simp
      omega
    simp [hnot1, hnot2]
  rw [hprod_eq, Finset.prod_image (fun a _ b _ h => hf_inj h)]
  apply Finset.prod_congr rfl
  intro k _
  rw [hval (f k)]
  by_cases hk0 : k.val = 0
  · have hfk : f k = ⟨i.val, by omega⟩ := by dsimp only [f]; simp [hk0]
    have hsk : slice7 m i x k = x ⟨i.val, by omega⟩ := by dsimp only [slice7]; simp [hk0]
    rw [hfk, hsk, hk0]; simp
  · have hfk : f k = ⟨m + 6 * i.val + (k.val - 1), by omega⟩ := by dsimp only [f]; simp [hk0]
    have hsk : slice7 m i x k = x ⟨m + 6 * i.val + (k.val - 1), by omega⟩ := by
      dsimp only [slice7]; simp [hk0]
    have hne : m + 6 * i.val + (k.val - 1) ≠ i.val := by omega
    have hle : m + 6 * i.val ≤ m + 6 * i.val + (k.val - 1) := by omega
    have hlt : m + 6 * i.val + (k.val - 1) < m + 6 * i.val + 6 := by omega
    rw [hfk, hsk]
    simp only [hne, hle, hlt, and_self, ↓reduceIte]
    rw [show m + 6 * i.val + (k.val - 1) - (m + 6 * i.val) + 1 = k.val by omega]

/-! ### Section 7: The Reduction Function `φ` and its `Primrec` / `Computable` Proof -/

private def redPhi (E α : ℤ) (c : Fin 2 → ℤ) (input : PolynomialInput 1) : PolynomialInput 2 :=
  if ∀ mon ∈ input.2, mon.1.length = input.1 then
    let m := input.1
    let p0 := padInput m input.2
    let phis := (List.range m).map fun i => liftPoly m i (phiPoly E α)
    let comb := phis.foldl (polyCombine (7 * m) α) p0
    (7 * m, comb.map fun mon => (mon.1, fun j : Fin 2 => mon.2 * c j))
  else
    (0, [([1], fun _ => 0)])

-- Primrec proof for `Int.mul` via `Equiv.intEquivNat`
private lemma encode_int_ofNat (k : ℕ) : Encodable.encode (Int.ofNat k) = 2 * k := by
  change Equiv.intEquivNat (Int.ofNat k) = 2 * k
  unfold Equiv.intEquivNat Equiv.intEquivNatSumNat Equiv.natSumNatEquivNat
    Equiv.boolProdEquivSum Equiv.boolProdNatEquivNat
  change Nat.bit false k = 2 * k
  simp [Nat.bit]

private lemma encode_int_negSucc (k : ℕ) : Encodable.encode (Int.negSucc k) = 2 * k + 1 := by
  change Equiv.intEquivNat (Int.negSucc k) = 2 * k + 1
  unfold Equiv.intEquivNat Equiv.intEquivNatSumNat Equiv.natSumNatEquivNat
    Equiv.boolProdEquivSum Equiv.boolProdNatEquivNat
  change Nat.bit true k = 2 * k + 1
  simp [Nat.bit]

private lemma primrec_int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  rw [← Primrec₂.encode_iff]
  have hcode : ∀ z₁ z₂ : ℤ,
      Encodable.encode (z₁ * z₂) =
        let n₁ := Encodable.encode z₁
        let n₂ := Encodable.encode z₂
        let b₁ := n₁ % 2
        let q₁ := n₁ / 2
        let b₂ := n₂ % 2
        let q₂ := n₂ / 2
        let m₁ := if b₁ = 0 then q₁ else q₁ + 1
        let m₂ := if b₂ = 0 then q₂ else q₂ + 1
        let M := m₁ * m₂
        if M = 0 ∨ b₁ = b₂ then 2 * M else 2 * (M - 1) + 1 := by
    intro z₁ z₂
    cases z₁ with
    | ofNat k₁ =>
      cases z₂ with
      | ofNat k₂ =>
        change Encodable.encode (Int.ofNat (k₁ * k₂)) = _
        rw [encode_int_ofNat, encode_int_ofNat, encode_int_ofNat]
        simp
      | negSucc k₂ =>
        rw [encode_int_ofNat, encode_int_negSucc]
        cases k₁ with
        | zero =>
          rw [show Int.ofNat 0 * Int.negSucc k₂ = Int.ofNat 0 from by simp, encode_int_ofNat]
          simp
        | succ k₁' =>
          have hmul : Int.ofNat (k₁' + 1) * Int.negSucc k₂ = Int.negSucc ((k₁' + 1) * (k₂ + 1) - 1) := by
            have h1 : Int.ofNat (k₁' + 1) = ((k₁' + 1 : ℕ) : ℤ) := rfl
            have h2 : Int.negSucc k₂ = -((k₂ + 1 : ℕ) : ℤ) := by omega
            have h3 : Int.negSucc ((k₁' + 1) * (k₂ + 1) - 1) = -(((k₁' + 1) * (k₂ + 1) : ℕ) : ℤ) := by
              have hpos : 1 ≤ (k₁' + 1) * (k₂ + 1) := by nlinarith
              omega
            rw [h1, h2, h3]; push_cast; ring
          rw [hmul, encode_int_negSucc]
          have hne : (k₁' + 1) * (k₂ + 1) ≠ 0 := by positivity
          have hdiv1 : (2 * (k₁' + 1)) / 2 = k₁' + 1 := by omega
          have hmod1 : (2 * (k₁' + 1)) % 2 = 0 := by omega
          have hdiv2 : (2 * k₂ + 1) / 2 = k₂ := by omega
          have hmod2 : (2 * k₂ + 1) % 2 = 1 := by omega
          simp [hdiv1, hmod1, hdiv2, hmod2, hne]
    | negSucc k₁ =>
      cases z₂ with
      | ofNat k₂ =>
        rw [encode_int_negSucc, encode_int_ofNat]
        cases k₂ with
        | zero =>
          rw [show Int.negSucc k₁ * Int.ofNat 0 = Int.ofNat 0 from by simp, encode_int_ofNat]
          simp
        | succ k₂' =>
          have hmul : Int.negSucc k₁ * Int.ofNat (k₂' + 1) = Int.negSucc ((k₁ + 1) * (k₂' + 1) - 1) := by
            have h1 : Int.negSucc k₁ = -((k₁ + 1 : ℕ) : ℤ) := by omega
            have h2 : Int.ofNat (k₂' + 1) = ((k₂' + 1 : ℕ) : ℤ) := rfl
            have h3 : Int.negSucc ((k₁ + 1) * (k₂' + 1) - 1) = -(((k₁ + 1) * (k₂' + 1) : ℕ) : ℤ) := by
              have hpos : 1 ≤ (k₁ + 1) * (k₂' + 1) := by nlinarith
              omega
            rw [h1, h2, h3]; push_cast; ring
          rw [hmul, encode_int_negSucc]
          have hne : (k₁ + 1) * (k₂' + 1) ≠ 0 := by positivity
          have hdiv1 : (2 * k₁ + 1) / 2 = k₁ := by omega
          have hmod1 : (2 * k₁ + 1) % 2 = 1 := by omega
          have hdiv2 : (2 * (k₂' + 1)) / 2 = k₂' + 1 := by omega
          have hmod2 : (2 * (k₂' + 1)) % 2 = 0 := by omega
          simp [hdiv1, hmod1, hdiv2, hmod2, hne]
      | negSucc k₂ =>
        rw [encode_int_negSucc, encode_int_negSucc]
        have hmul : Int.negSucc k₁ * Int.negSucc k₂ = Int.ofNat ((k₁ + 1) * (k₂ + 1)) := by
          have h1 : Int.negSucc k₁ = -((k₁ + 1 : ℕ) : ℤ) := by omega
          have h2 : Int.negSucc k₂ = -((k₂ + 1 : ℕ) : ℤ) := by omega
          have h3 : Int.ofNat ((k₁ + 1) * (k₂ + 1)) = (((k₁ + 1) * (k₂ + 1) : ℕ) : ℤ) := rfl
          rw [h1, h2, h3]; push_cast; ring
        rw [hmul, encode_int_ofNat]
        have hdiv1 : (2 * k₁ + 1) / 2 = k₁ := by omega
        have hmod1 : (2 * k₁ + 1) % 2 = 1 := by omega
        have hdiv2 : (2 * k₂ + 1) / 2 = k₂ := by omega
        have hmod2 : (2 * k₂ + 1) % 2 = 1 := by omega
        simp [hdiv1, hmod1, hdiv2, hmod2]
  have hfn : Primrec fun p : ℤ × ℤ =>
      let n₁ := Encodable.encode p.1
      let n₂ := Encodable.encode p.2
      let b₁ := n₁ % 2
      let q₁ := n₁ / 2
      let b₂ := n₂ % 2
      let q₂ := n₂ / 2
      let m₁ := if b₁ = 0 then q₁ else q₁ + 1
      let m₂ := if b₂ = 0 then q₂ else q₂ + 1
      let M := m₁ * m₂
      if M = 0 ∨ b₁ = b₂ then 2 * M else 2 * (M - 1) + 1 := by
    have hn1 : Primrec fun p : ℤ × ℤ => Encodable.encode p.1 := Primrec.encode.comp Primrec.fst
    have hn2 : Primrec fun p : ℤ × ℤ => Encodable.encode p.2 := Primrec.encode.comp Primrec.snd
    have hb1 : Primrec fun p : ℤ × ℤ => Encodable.encode p.1 % 2 :=
      Primrec.nat_mod.comp hn1 (Primrec.const 2)
    have hq1 : Primrec fun p : ℤ × ℤ => Encodable.encode p.1 / 2 :=
      Primrec.nat_div.comp hn1 (Primrec.const 2)
    have hb2 : Primrec fun p : ℤ × ℤ => Encodable.encode p.2 % 2 :=
      Primrec.nat_mod.comp hn2 (Primrec.const 2)
    have hq2 : Primrec fun p : ℤ × ℤ => Encodable.encode p.2 / 2 :=
      Primrec.nat_div.comp hn2 (Primrec.const 2)
    have hm1 : Primrec fun p : ℤ × ℤ =>
        if Encodable.encode p.1 % 2 = 0 then Encodable.encode p.1 / 2 else Encodable.encode p.1 / 2 + 1 :=
      Primrec.ite (Primrec.eq.comp hb1 (Primrec.const 0)) hq1 (Primrec.succ.comp hq1)
    have hm2 : Primrec fun p : ℤ × ℤ =>
        if Encodable.encode p.2 % 2 = 0 then Encodable.encode p.2 / 2 else Encodable.encode p.2 / 2 + 1 :=
      Primrec.ite (Primrec.eq.comp hb2 (Primrec.const 0)) hq2 (Primrec.succ.comp hq2)
    have hM : Primrec fun p : ℤ × ℤ =>
        (if Encodable.encode p.1 % 2 = 0 then Encodable.encode p.1 / 2 else Encodable.encode p.1 / 2 + 1) *
        (if Encodable.encode p.2 % 2 = 0 then Encodable.encode p.2 / 2 else Encodable.encode p.2 / 2 + 1) :=
      Primrec.nat_mul.comp hm1 hm2
    have hcond : PrimrecPred fun p : ℤ × ℤ =>
        ((if Encodable.encode p.1 % 2 = 0 then Encodable.encode p.1 / 2 else Encodable.encode p.1 / 2 + 1) *
         (if Encodable.encode p.2 % 2 = 0 then Encodable.encode p.2 / 2 else Encodable.encode p.2 / 2 + 1)) = 0 ∨
        Encodable.encode p.1 % 2 = Encodable.encode p.2 % 2 :=
      (Primrec.eq.comp hM (Primrec.const 0)).or (Primrec.eq.comp hb1 hb2)
    exact Primrec.ite hcond
      (Primrec.nat_mul.comp (Primrec.const 2) hM)
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.pred.comp hM)))
  exact hfn.of_eq fun p => (hcode p.1 p.2).symm

private lemma primrec_zipAdd :
    Primrec fun a : ℕ × List ℕ × List ℕ => zipAdd a.1 a.2.1 a.2.2 := by
  dsimp only [zipAdd]
  refine Primrec.list_map (Primrec.list_range.comp Primrec.fst) ?_
  exact Primrec₂.mk <|
    Primrec.nat_add.comp
      ((Primrec.list_getD 0).comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
      ((Primrec.list_getD 0).comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)

private lemma primrec_polyScale (c : ℤ) : Primrec (polyScale c) := by
  show Primrec fun p : PolyList => p.map fun m => (m.1, c * m.2)
  refine Primrec.list_map Primrec.id ?_
  exact Primrec₂.mk <|
    Primrec.pair
      (Primrec.fst.comp Primrec.snd)
      (primrec_int_mul.comp (Primrec.const c) (Primrec.snd.comp Primrec.snd))

private lemma primrec_polyMul :
    Primrec fun a : ℕ × PolyList × PolyList => polyMul a.1 a.2.1 a.2.2 := by
  dsimp only [polyMul]
  refine Primrec.list_flatMap (Primrec.fst.comp Primrec.snd) ?_
  refine Primrec₂.mk <| Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) ?_
  exact Primrec₂.mk <|
    Primrec.pair
      (primrec_zipAdd.comp
        (Primrec.pair
          (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.pair
            (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
            (Primrec.fst.comp Primrec.snd))))
      (primrec_int_mul.comp
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.snd.comp Primrec.snd))

private lemma primrec_polyCombine (α : ℤ) :
    Primrec fun a : ℕ × PolyList × PolyList => polyCombine a.1 α a.2.1 a.2.2 := by
  dsimp only [polyCombine, polyAdd, polySq]
  have hp1 : Primrec fun a : ℕ × PolyList × PolyList => polyMul a.1 a.2.1 a.2.1 :=
    primrec_polyMul.comp (Primrec.pair Primrec.fst
      (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)))
  have hp2 : Primrec fun a : ℕ × PolyList × PolyList => polyMul a.1 a.2.2 a.2.2 :=
    primrec_polyMul.comp (Primrec.pair Primrec.fst
      (Primrec.pair (Primrec.snd.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))
  exact Primrec.list_append.comp hp1 ((primrec_polyScale (-α)).comp hp2)

private lemma primrec_padExp : Primrec₂ padExp := by
  refine Primrec₂.mk ?_
  dsimp only [padExp]
  refine Primrec.list_map (Primrec.list_range.comp (Primrec.nat_mul.comp (Primrec.const 7) Primrec.fst)) ?_
  exact Primrec₂.mk <|
    Primrec.ite
      (Primrec.nat_lt.comp Primrec.snd (Primrec.fst.comp Primrec.fst))
      ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
      (Primrec.const 0)

private lemma primrec_liftExp : Primrec fun a : ℕ × ℕ × List ℕ => liftExp a.1 a.2.1 a.2.2 := by
  dsimp only [liftExp]
  refine Primrec.list_map (Primrec.list_range.comp (Primrec.nat_mul.comp (Primrec.const 7) Primrec.fst)) ?_
  refine Primrec₂.mk ?_
  have hm : Primrec fun p : (ℕ × ℕ × List ℕ) × ℕ => p.1.1 := Primrec.fst.comp Primrec.fst
  have hi : Primrec fun p : (ℕ × ℕ × List ℕ) × ℕ => p.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have he : Primrec fun p : (ℕ × ℕ × List ℕ) × ℕ => p.1.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hj : Primrec fun p : (ℕ × ℕ × List ℕ) × ℕ => p.2 := Primrec.snd
  have hbase : Primrec fun p : (ℕ × ℕ × List ℕ) × ℕ => p.1.1 + 6 * p.1.2.1 :=
    Primrec.nat_add.comp hm (Primrec.nat_mul.comp (Primrec.const 6) hi)
  have hcond1 : PrimrecPred fun p : (ℕ × ℕ × List ℕ) × ℕ => p.2 = p.1.2.1 :=
    Primrec.eq.comp hj hi
  have hcond2 : PrimrecPred fun p : (ℕ × ℕ × List ℕ) × ℕ =>
      p.1.1 + 6 * p.1.2.1 ≤ p.2 ∧ p.2 < p.1.1 + 6 * p.1.2.1 + 6 :=
    (Primrec.nat_le.comp hbase hj).and (Primrec.nat_lt.comp hj (Primrec.nat_add.comp hbase (Primrec.const 6)))
  have hval1 : Primrec fun p : (ℕ × ℕ × List ℕ) × ℕ => p.1.2.2.getD 0 0 :=
    (Primrec.list_getD 0).comp he (Primrec.const 0)
  have hval2 : Primrec fun p : (ℕ × ℕ × List ℕ) × ℕ =>
      p.1.2.2.getD (p.2 - (p.1.1 + 6 * p.1.2.1) + 1) 0 :=
    (Primrec.list_getD 0).comp he (Primrec.succ.comp (Primrec.nat_sub.comp hj hbase))
  exact Primrec.ite hcond1 hval1 (Primrec.ite hcond2 hval2 (Primrec.const 0))

private lemma primrec_padInput : Primrec fun input : PolynomialInput 1 => padInput input.1 input.2 := by
  dsimp only [padInput]
  refine Primrec.list_map Primrec.snd ?_
  exact Primrec₂.mk <|
    Primrec.pair
      (primrec_padExp.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.fin_app.comp (Primrec.snd.comp Primrec.snd) (Primrec.const (0 : Fin 1)))

private lemma primrec_liftPoly (p : PolyList) :
    Primrec₂ fun m i : ℕ => liftPoly m i p := by
  refine Primrec₂.mk ?_
  dsimp only [liftPoly]
  refine Primrec.list_map (Primrec.const p) ?_
  exact Primrec₂.mk <|
    Primrec.pair
      (primrec_liftExp.comp
        (Primrec.pair
          (Primrec.fst.comp Primrec.fst)
          (Primrec.pair (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))))
      (Primrec.snd.comp Primrec.snd)

private lemma computable_redPhi (E α : ℤ) (c : Fin 2 → ℤ) : Computable (redPhi E α c) := by
  apply Primrec.to_comp
  show Primrec fun input : PolynomialInput 1 =>
    if ∀ mon ∈ input.2, mon.1.length = input.1 then
      let m := input.1
      let p0 := padInput m input.2
      let phis := (List.range m).map fun i => liftPoly m i (phiPoly E α)
      let comb := phis.foldl (polyCombine (7 * m) α) p0
      (7 * m, comb.map fun mon => (mon.1, fun j : Fin 2 => mon.2 * c j))
    else
      (0, [([1], fun _ => 0)])
  have hpred : PrimrecPred fun input : PolynomialInput 1 => ∀ mon ∈ input.2, mon.1.length = input.1 := by
    have hrel : PrimrecRel fun (mon : List ℕ × (Fin 1 → ℤ)) (m : ℕ) => mon.1.length = m :=
      Primrec.eq.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
    exact (PrimrecRel.forall_mem_list hrel).comp Primrec.snd Primrec.fst
  have hphis : Primrec fun input : PolynomialInput 1 =>
      (List.range input.1).map fun i => liftPoly input.1 i (phiPoly E α) := by
    refine Primrec.list_map (Primrec.list_range.comp Primrec.fst) ?_
    exact Primrec₂.mk <|
      (primrec_liftPoly (phiPoly E α)).comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hcomb : Primrec fun input : PolynomialInput 1 =>
      ((List.range input.1).map fun i => liftPoly input.1 i (phiPoly E α)).foldl
        (polyCombine (7 * input.1) α) (padInput input.1 input.2) := by
    refine (Primrec.list_foldl hphis primrec_padInput
      (h := fun input p => polyCombine (7 * input.1) α p.1 p.2) ?_).of_eq fun _ => rfl
    exact Primrec₂.mk <|
      (primrec_polyCombine α).comp
        (Primrec.pair
          (Primrec.nat_mul.comp (Primrec.const 7) (Primrec.fst.comp Primrec.fst))
          Primrec.snd)
  have hfin2 : Primrec fun (z : ℤ) => (fun j : Fin 2 => z * c j) := by
    rw [Primrec.fin_curry]
    refine Primrec₂.mk ?_
    have hlookup : Primrec fun j : Fin 2 => c j := by
      have : Primrec fun j : Fin 2 => if j = 0 then c 0 else c 1 :=
        Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const (0 : Fin 2)))
          (Primrec.const (c 0)) (Primrec.const (c 1))
      exact this.of_eq fun j => by fin_cases j <;> rfl
    exact primrec_int_mul.comp Primrec.fst (hlookup.comp Primrec.snd)
  have hmap : Primrec fun input : PolynomialInput 1 =>
      (((List.range input.1).map fun i => liftPoly input.1 i (phiPoly E α)).foldl
        (polyCombine (7 * input.1) α) (padInput input.1 input.2)).map
        fun mon => (mon.1, fun j : Fin 2 => mon.2 * c j) := by
    refine Primrec.list_map hcomb ?_
    exact Primrec₂.mk <|
      Primrec.pair (Primrec.fst.comp Primrec.snd) (hfin2.comp (Primrec.snd.comp Primrec.snd))
  have hthen : Primrec fun input : PolynomialInput 1 =>
      (7 * input.1,
        (((List.range input.1).map fun i => liftPoly input.1 i (phiPoly E α)).foldl
          (polyCombine (7 * input.1) α) (padInput input.1 input.2)).map
          fun mon => (mon.1, fun j : Fin 2 => mon.2 * c j)) :=
    Primrec.pair (Primrec.nat_mul.comp (Primrec.const 7) Primrec.fst) hmap
  exact Primrec.ite hpred hthen (Primrec.const (0, [([1], fun _ => 0)]))

/-! ### Section 8: Equivalence Proof for `redPhi` -/

private lemma redPhi_spec {K : Type} [Field K] [NumberField K]
    (basis : Module.Basis (Fin 2) ℤ (𝓞 K))
    (Q : QuadData K) (A E α : ℤ)
    (hA : 2 ≤ A) (hE : E = A ^ 2 - 1)
    (hpell : ∀ X Y : 𝓞 K, X ^ 2 - (E : 𝓞 K) * Y ^ 2 = 1 → Q.coord1 X = 0 ∧ Q.coord1 Y = 0)
    (hα : ∀ a b : 𝓞 K, a ^ 2 - (α : 𝓞 K) * b ^ 2 = 0 ↔ a = 0 ∧ b = 0)
    (input : PolynomialInput 1) :
    ((∀ monomial ∈ input.2, monomial.1.length = input.1) ∧
      ∃ x : Fin input.1 → ℤ,
        (input.2.map (fun monomial =>
          monomial.2 0 * ∏ i : Fin input.1, x i ^ monomial.1.getD i.val 0)).sum = 0) ↔
    HasIntegralSolution basis (redPhi E α (basis.equivFun 1) input) := by
  set c : Fin 2 → ℤ := basis.equivFun 1
  have hsymm_c : ∀ k : ℤ, basis.equivFun.symm (fun j : Fin 2 => k * c j) = (k : 𝓞 K) := by
    intro k
    have hfun : (fun j : Fin 2 => k * c j) = k • c := by
      funext j; simp
    rw [hfun, map_zsmul]
    have h1 : basis.equivFun.symm c = 1 := basis.equivFun.symm_apply_apply 1
    rw [h1, zsmul_eq_mul, mul_one]
  by_cases hvalid : ∀ mon ∈ input.2, mon.1.length = input.1
  · dsimp only [redPhi]
    rw [if_pos hvalid]
    set m : ℕ := input.1
    set p0 : PolyList := padInput m input.2
    set phis : List PolyList := (List.range m).map fun i => liftPoly m i (phiPoly E α)
    set comb : PolyList := phis.foldl (polyCombine (7 * m) α) p0
    have hcomb_valid : ∀ mon ∈ comb.map (fun mon => (mon.1, fun j : Fin 2 => mon.2 * c j)),
        mon.1.length = 7 * m := by
      intro mon hmon
      rcases List.mem_map.mp hmon with ⟨mon', hmon', rfl⟩
      exact foldl_polyCombine_valid α p0 phis (valid_padInput m input.2) mon' hmon'
    have heval_sum : ∀ x : Fin (7 * m) → 𝓞 K,
        ((comb.map fun mon => (mon.1, fun j : Fin 2 => mon.2 * c j)).map fun mon =>
          basis.equivFun.symm mon.2 * ∏ i : Fin (7 * m), x i ^ mon.1.getD i.val 0).sum =
        evalPoly comb x := by
      intro x
      simp only [evalPoly, List.map_map]
      congr 1
      refine List.map_congr_left fun mon _ => ?_
      dsimp only [Function.comp_apply]
      rw [hsymm_c mon.2]
    unfold HasIntegralSolution
    dsimp only
    constructor
    · rintro ⟨_, x, hx⟩
      refine ⟨hcomb_valid, ?_⟩
      have hwit : ∀ i : Fin m, ∃ y : Fin 7 → 𝓞 K, y 0 = (x i : 𝓞 K) ∧ evalPoly (phiPoly E α) y = 0 := by
        intro i
        obtain ⟨X, U, v, xw, s, t, h1, h2, h3⟩ :=
          (quad_int_diophantine_iff Q A E hA hE hpell (x i : 𝓞 K)).mp ⟨x i, rfl⟩
        let y : Fin 7 → 𝓞 K := ![((x i : ℤ) : 𝓞 K), X, U, v, xw, s, t]
        refine ⟨y, rfl, ?_⟩
        rw [eval_phiPoly E α hα y]
        exact ⟨h1, h2, h3⟩
      choose y hy0 hy_eval using hwit
      let Xfull : Fin (7 * m) → 𝓞 K := fun j =>
        if hj : j.val < m then (x ⟨j.val, hj⟩ : 𝓞 K)
        else
          let q := (j.val - m) / 6
          let r := (j.val - m) % 6
          y ⟨q, by omega⟩ ⟨r + 1, by omega⟩
      refine ⟨Xfull, ?_⟩
      rw [heval_sum Xfull, foldl_polyCombine_eval_zero α hα p0 phis Xfull]
      constructor
      · rw [eval_padInput]
        have hX0 : ∀ i : Fin m, Xfull ⟨i.val, by omega⟩ = (x i : 𝓞 K) := by
          intro i; dsimp only [Xfull]; simp [i.isLt]
        have hmap : (input.2.map fun mon =>
            (mon.2 0 : 𝓞 K) * ∏ i : Fin m, Xfull ⟨i.val, by omega⟩ ^ mon.1.getD i.val 0) =
            (input.2.map fun mon =>
              ((mon.2 0 * ∏ i : Fin m, x i ^ mon.1.getD i.val 0 : ℤ) : 𝓞 K)) := by
          refine List.map_congr_left fun mon _ => ?_
          have hprod : (∏ i : Fin m, Xfull ⟨i.val, by omega⟩ ^ mon.1.getD i.val 0) =
              ((∏ i : Fin m, x i ^ mon.1.getD i.val 0 : ℤ) : 𝓞 K) := by
            simp only [hX0]; push_cast; rfl
          rw [hprod, Int.cast_mul]
        rw [hmap]
        have hsum_cast : ∀ l : List ℤ, (l.map ((↑) : ℤ → 𝓞 K)).sum = (l.sum : 𝓞 K) := by
          intro l; induction l with
          | nil => simp
          | cons hd tl ih => simp only [List.map_cons, List.sum_cons, Int.cast_add, ih]
        have hcomp : (input.2.map fun mon =>
            ((mon.2 0 * ∏ i : Fin m, x i ^ mon.1.getD i.val 0 : ℤ) : 𝓞 K)) =
            (input.2.map fun mon =>
              mon.2 0 * ∏ i : Fin m, x i ^ mon.1.getD i.val 0).map ((↑) : ℤ → 𝓞 K) := by
          simp [List.map_map, Function.comp_def]
        rw [hcomp, hsum_cast, hx, Int.cast_zero]
      · intro p hp
        rcases List.mem_map.mp hp with ⟨i, hi, rfl⟩
        have him : i < m := List.mem_range.mp hi
        let fi : Fin m := ⟨i, him⟩
        rw [show i = fi.val from rfl, eval_liftPoly m fi (phiPoly E α) Xfull]
        have hslice : slice7 m fi Xfull = y fi := by
          funext k
          dsimp only [slice7, Xfull]
          by_cases hk0 : k.val = 0
          · have hk : k = 0 := Fin.ext hk0
            subst hk
            simp only [Fin.val_zero, ↓reduceDIte, fi.isLt]
            exact (hy0 fi).symm
          · simp only [hk0, ↓reduceDIte]
            have hnotlt : ¬ (m + 6 * fi.val + (k.val - 1) < m) := by omega
            simp only [hnotlt, ↓reduceDIte]
            have hq : (m + 6 * fi.val + (k.val - 1) - m) / 6 = fi.val := by omega
            have hr : (m + 6 * fi.val + (k.val - 1) - m) % 6 + 1 = k.val := by omega
            congr 1
            · exact Fin.ext hq
            · exact Fin.ext hr
        rw [hslice]
        exact hy_eval fi
    · rintro ⟨_, Xfull, hXfull⟩
      rw [heval_sum Xfull, foldl_polyCombine_eval_zero α hα p0 phis Xfull] at hXfull
      obtain ⟨hp0_zero, hphis_zero⟩ := hXfull
      have hint_x : ∀ i : Fin m, ∃ n : ℤ, Xfull ⟨i.val, by omega⟩ = (n : 𝓞 K) := by
        intro i
        have hmem : liftPoly m i.val (phiPoly E α) ∈ phis :=
          List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩
        have hev := hphis_zero _ hmem
        rw [eval_liftPoly m i (phiPoly E α) Xfull, eval_phiPoly E α hα] at hev
        have hs0 : slice7 m i Xfull 0 = Xfull ⟨i.val, by omega⟩ := by simp [slice7]
        rw [hs0] at hev
        exact (quad_int_diophantine_iff Q A E hA hE hpell (Xfull ⟨i.val, by omega⟩)).mpr
          ⟨slice7 m i Xfull 1, slice7 m i Xfull 2, slice7 m i Xfull 3,
           slice7 m i Xfull 4, slice7 m i Xfull 5, slice7 m i Xfull 6, hev⟩
      choose x hx using hint_x
      refine ⟨hvalid, x, ?_⟩
      rw [eval_padInput] at hp0_zero
      apply Q.intCast_inj
      rw [Int.cast_zero]
      have hsum_cast : ∀ l : List ℤ, (l.sum : 𝓞 K) = (l.map ((↑) : ℤ → 𝓞 K)).sum := by
        intro l; induction l with
        | nil => simp
        | cons hd tl ih => simp only [List.map_cons, List.sum_cons, Int.cast_add, ih]
      rw [hsum_cast, List.map_map]
      rw [← hp0_zero]
      congr 1
      refine List.map_congr_left fun mon _ => ?_
      dsimp only [Function.comp_apply]
      have hprod : ((∏ i : Fin m, x i ^ mon.1.getD i.val 0 : ℤ) : 𝓞 K) =
          ∏ i : Fin m, Xfull ⟨i.val, by omega⟩ ^ mon.1.getD i.val 0 := by
        simp only [hx]; push_cast; rfl
      rw [Int.cast_mul, hprod]
  · dsimp only [redPhi]
    rw [if_neg hvalid]
    constructor
    · rintro ⟨h, _⟩; exact (hvalid h).elim
    · rintro ⟨h, _⟩
      have h10 := h ([1], fun _ => 0) (by simp)
      simp at h10

end QuadraticH10

section

/-- Effective computable many-one Diophantine reduction from `ℤ` to `𝓞 K` for every
quadratic number field `K` (Denef 1975 / Denef-Lipshitz 1978). -/
theorem OMA.solution :
    OMA.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R1_H2_R1.H1 := by
  intro K _ _ basis
  let Q := QuadraticH10.mkQuadData basis
  obtain ⟨A, E, hA, hE, hpell⟩ := Q.exists_pell_param
  obtain ⟨α, _, hα⟩ := Q.exists_nonsquare_alpha
  refine ⟨QuadraticH10.redPhi E α (basis.equivFun 1),
    QuadraticH10.computable_redPhi E α (basis.equivFun 1),
    fun input => QuadraticH10.redPhi_spec basis Q A E α hA hE hpell hα input⟩

end
