import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# Quadratic Galois Trace Descent on Rational Elliptic Curves

Proves `OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H2_R1_H2_R1.H2`:
for every elliptic curve `E` over `ℚ` and every quadratic number field `K / ℚ`,
there exists a `ℚ`-algebra automorphism `c : K ≃ₐ[ℚ] K` (the non-trivial Galois involution)
such that for every `P ∈ E(K)`, the trace `c(P) + P` descends to a rational point `Q ∈ E(ℚ)`.
-/

namespace QuadraticGaloisTrace

open WeierstrassCurve

/-- Any quadratic field extension `K / ℚ` admits a `ℚ`-algebra involution `c : K ≃ₐ[ℚ] K`
whose fixed field is exactly `ℚ`. -/
private theorem exists_quad_involution (K : Type) [Field K] [Algebra ℚ K]
    (hdeg : Module.finrank ℚ K = 2) :
    ∃ c : K ≃ₐ[ℚ] K,
      (∀ x, c (c x) = x) ∧
      (∀ x, c x = x ↔ ∃ a : ℚ, algebraMap ℚ K a = x) := by
  have hinj : Function.Injective (algebraMap ℚ K) := (algebraMap ℚ K).injective
  have h2K : (2 : K) ≠ 0 := by
    have h2eq : (2 : K) = algebraMap ℚ K 2 := by simp
    rw [h2eq]
    exact (map_ne_zero_iff (algebraMap ℚ K) hinj).mpr (by norm_num)
  -- Step 1: Pick `α : K` not in the image of `algebraMap ℚ K`.
  have hex : ∃ α : K, ∀ a : ℚ, algebraMap ℚ K a ≠ α := by
    by_contra h
    push Not at h
    have hsurj : Function.Surjective (Algebra.linearMap ℚ K) := fun x ↦ by
      obtain ⟨a, ha⟩ := h x
      exact ⟨a, ha⟩
    have hbij : Function.Bijective (Algebra.linearMap ℚ K) := ⟨hinj, hsurj⟩
    let e : ℚ ≃ₗ[ℚ] K := LinearEquiv.ofBijective (Algebra.linearMap ℚ K) hbij
    have h1 : Module.finrank ℚ K = 1 := by
      rw [← e.finrank_eq, Module.finrank_self]
    omega
  obtain ⟨α, hα_not_rat⟩ := hex
  -- Step 2: `{1, α}` is a `ℚ`-basis of `K`.
  let v₀ : Fin 2 → K := ![1, α]
  have hv₀_li : LinearIndependent ℚ v₀ := by
    rw [Fintype.linearIndependent_iff]
    intro f hf
    have hsum : algebraMap ℚ K (f 0) + algebraMap ℚ K (f 1) * α = 0 := by
      simpa [v₀, Fin.sum_univ_two, Algebra.smul_def] using hf
    have hf1 : f 1 = 0 := by
      by_contra h1
      have hrat : algebraMap ℚ K (-f 0 / f 1) = α := by
        have hmul : algebraMap ℚ K (f 1) * α = -algebraMap ℚ K (f 0) :=
          eq_neg_of_add_eq_zero_right hsum
        have hf1' : algebraMap ℚ K (f 1) ≠ 0 := (map_ne_zero_iff (algebraMap ℚ K) hinj).mpr h1
        rw [map_div₀, map_neg, div_eq_iff hf1', mul_comm, hmul]
      exact hα_not_rat (-f 0 / f 1) hrat
    have hf0 : f 0 = 0 := by
      rw [hf1, map_zero, zero_mul, add_zero] at hsum
      exact (map_eq_zero_iff (algebraMap ℚ K) hinj).mp hsum
    intro i
    fin_cases i
    · exact hf0
    · exact hf1
  let b₀ : Module.Basis (Fin 2) ℚ K :=
    basisOfLinearIndependentOfCardEqFinrank hv₀_li (by simp [hdeg])
  have hb₀0 : b₀ 0 = 1 := by simp [b₀, v₀]
  have hb₀1 : b₀ 1 = α := by simp [b₀, v₀]
  -- Step 3: Complete the square on `α ^ 2 = c₀ + c₁ * α` to get `r ^ 2 = algebraMap ℚ K d`.
  set c₀ : ℚ := b₀.repr (α ^ 2) 0
  set c₁ : ℚ := b₀.repr (α ^ 2) 1
  have hα_sq : α ^ 2 = algebraMap ℚ K c₀ + algebraMap ℚ K c₁ * α := by
    have h := (b₀.sum_repr (α ^ 2)).symm
    simpa [Fin.sum_univ_two, Algebra.smul_def, hb₀0, hb₀1] using h
  let r : K := α - algebraMap ℚ K (c₁ / 2)
  let d : ℚ := c₀ + c₁ ^ 2 / 4
  have hr_sq : r ^ 2 = algebraMap ℚ K d := by
    dsimp only [r, d]
    have hdiv2 : algebraMap ℚ K (c₁ / 2) = algebraMap ℚ K c₁ / 2 := by simp
    have hdiv4 : algebraMap ℚ K (c₁ ^ 2 / 4) = algebraMap ℚ K c₁ ^ 2 / 4 := by simp
    rw [map_add, hdiv2, hdiv4]
    have h4K : (4 : K) ≠ 0 := by
      have : (4 : K) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2K h2K
    field_simp [h2K, h4K]
    linear_combination 16 * hα_sq
  have hr_not_rat : ∀ a : ℚ, algebraMap ℚ K a ≠ r := by
    intro a ha
    apply hα_not_rat (a + c₁ / 2)
    rw [map_add, ha]
    dsimp only [r]
    ring
  have hr_ne : r ≠ 0 := by
    intro h0
    exact hr_not_rat 0 (by rw [map_zero, h0])
  -- Step 4: `{1, r}` is a `ℚ`-basis of `K` with `r ^ 2 = algebraMap ℚ K d`.
  let v : Fin 2 → K := ![1, r]
  have hv_li : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]
    intro f hf
    have hsum : algebraMap ℚ K (f 0) + algebraMap ℚ K (f 1) * r = 0 := by
      simpa [v, Fin.sum_univ_two, Algebra.smul_def] using hf
    have hf1 : f 1 = 0 := by
      by_contra h1
      have hrat : algebraMap ℚ K (-f 0 / f 1) = r := by
        have hmul : algebraMap ℚ K (f 1) * r = -algebraMap ℚ K (f 0) :=
          eq_neg_of_add_eq_zero_right hsum
        have hf1' : algebraMap ℚ K (f 1) ≠ 0 := (map_ne_zero_iff (algebraMap ℚ K) hinj).mpr h1
        rw [map_div₀, map_neg, div_eq_iff hf1', mul_comm, hmul]
      exact hr_not_rat (-f 0 / f 1) hrat
    have hf0 : f 0 = 0 := by
      rw [hf1, map_zero, zero_mul, add_zero] at hsum
      exact (map_eq_zero_iff (algebraMap ℚ K) hinj).mp hsum
    intro i
    fin_cases i
    · exact hf0
    · exact hf1
  let b : Module.Basis (Fin 2) ℚ K :=
    basisOfLinearIndependentOfCardEqFinrank hv_li (by simp [hdeg])
  have hb0 : b 0 = 1 := by simp [b, v]
  have hb1 : b 1 = r := by simp [b, v]
  have hdecomp : ∀ x : K, x = algebraMap ℚ K (b.repr x 0) + algebraMap ℚ K (b.repr x 1) * r := by
    intro x
    have h := (b.sum_repr x).symm
    simpa [Fin.sum_univ_two, Algebra.smul_def, hb0, hb1] using h
  have huniq : ∀ (a k : ℚ),
      b.repr (algebraMap ℚ K a + algebraMap ℚ K k * r) 0 = a ∧
      b.repr (algebraMap ℚ K a + algebraMap ℚ K k * r) 1 = k := by
    intro a k
    have h0 : algebraMap ℚ K a = a • b 0 := by rw [hb0, Algebra.smul_def, mul_one]
    have h1 : algebraMap ℚ K k * r = k • b 1 := by rw [hb1, Algebra.smul_def]
    rw [h0, h1, map_add, map_smul, map_smul, b.repr_self, b.repr_self]
    simp
  -- Step 5: Define the `ℚ`-algebra involution `a + k * r ↦ a - k * r`.
  let σFun : K → K := fun x ↦ algebraMap ℚ K (b.repr x 0) - algebraMap ℚ K (b.repr x 1) * r
  have hσ_formula : ∀ (a k : ℚ),
      σFun (algebraMap ℚ K a + algebraMap ℚ K k * r) =
        algebraMap ℚ K a - algebraMap ℚ K k * r := by
    intro a k
    dsimp only [σFun]
    rw [(huniq a k).1, (huniq a k).2]
  have hσ_alg : ∀ a : ℚ, σFun (algebraMap ℚ K a) = algebraMap ℚ K a := by
    intro a
    simpa using hσ_formula a 0
  have hσ_add : ∀ x y : K, σFun (x + y) = σFun x + σFun y := by
    intro x y
    dsimp only [σFun]
    simp only [map_add, Finsupp.add_apply]
    ring
  have hσ_mul : ∀ x y : K, σFun (x * y) = σFun x * σFun y := by
    intro x y
    set a₁ := b.repr x 0
    set k₁ := b.repr x 1
    set a₂ := b.repr y 0
    set k₂ := b.repr y 1
    have hx : x = algebraMap ℚ K a₁ + algebraMap ℚ K k₁ * r := hdecomp x
    have hy : y = algebraMap ℚ K a₂ + algebraMap ℚ K k₂ * r := hdecomp y
    have hxy : x * y = algebraMap ℚ K (a₁ * a₂ + k₁ * k₂ * d) +
        algebraMap ℚ K (a₁ * k₂ + k₁ * a₂) * r := by
      rw [hx, hy]
      simp only [map_add, map_mul]
      linear_combination (algebraMap ℚ K k₁ * algebraMap ℚ K k₂) * hr_sq
    rw [hxy, hσ_formula]
    have hσx : σFun x = algebraMap ℚ K a₁ - algebraMap ℚ K k₁ * r := by
      rw [hx, hσ_formula]
    have hσy : σFun y = algebraMap ℚ K a₂ - algebraMap ℚ K k₂ * r := by
      rw [hy, hσ_formula]
    rw [hσx, hσy]
    simp only [map_add, map_mul]
    linear_combination -(algebraMap ℚ K k₁ * algebraMap ℚ K k₂) * hr_sq
  have hσ_inv : ∀ x : K, σFun (σFun x) = x := by
    intro x
    set a := b.repr x 0
    set k := b.repr x 1
    have hx : x = algebraMap ℚ K a + algebraMap ℚ K k * r := hdecomp x
    have h1 : σFun x = algebraMap ℚ K a + algebraMap ℚ K (-k) * r := by
      rw [hx, hσ_formula, map_neg]; ring
    rw [h1, hσ_formula, map_neg, hx]
    ring
  let σ : K ≃ₐ[ℚ] K :=
    { toFun := σFun
      invFun := σFun
      left_inv := hσ_inv
      right_inv := hσ_inv
      map_mul' := hσ_mul
      map_add' := hσ_add
      commutes' := hσ_alg }
  refine ⟨σ, hσ_inv, ?_⟩
  intro x
  constructor
  · intro hfix
    set a := b.repr x 0
    set k := b.repr x 1
    refine ⟨a, ?_⟩
    have hx : x = algebraMap ℚ K a + algebraMap ℚ K k * r := hdecomp x
    have hσx : σFun x = algebraMap ℚ K a - algebraMap ℚ K k * r := rfl
    have hdiff : σFun x - x = 0 := sub_eq_zero.mpr hfix
    have hcalc : σFun x - x = -((2 : K) * algebraMap ℚ K k * r) := by
      rw [hσx, hx]; ring
    have hprod0 : (2 : K) * algebraMap ℚ K k * r = 0 := neg_eq_zero.mp (hcalc.symm.trans hdiff)
    have hk0 : algebraMap ℚ K k = 0 := by
      rcases mul_eq_zero.mp hprod0 with h2k | hr0
      · exact (mul_eq_zero.mp h2k).resolve_left h2K
      · exact absurd hr0 hr_ne
    rw [hx, hk0, zero_mul, add_zero]
  · rintro ⟨a, rfl⟩
    exact hσ_alg a

/-- Main theorem proving `H2`: trace `c(P) + P` of any `K`-rational point descends to `E(ℚ)`. -/
theorem galois_trace_descent :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H2_R1_H2_R1.H2 := by
  intro E _ K _ _ _ _ hdeg
  obtain ⟨c, hc_inv, hc_fix⟩ := exists_quad_involution K hdeg
  refine ⟨c, fun P ↦ ?_⟩
  let τ : (E.baseChange K).Point →+ (E.baseChange K).Point :=
    Affine.Point.map (W' := E) c.toAlgHom
  have hτ_inv : ∀ R : (E.baseChange K).Point, τ (τ R) = R := by
    intro R
    cases R with
    | zero => rfl
    | some x y h =>
      simp only [τ, Affine.Point.map_some, Affine.Point.some.injEq]
      exact ⟨hc_inv x, hc_inv y⟩
  let R : (E.baseChange K).Point := τ P + P
  have hR_fix : τ R = R := by
    dsimp only [R]
    rw [map_add, hτ_inv, add_comm]
  change ∃ Q : E.Point, Affine.Point.map (W' := E) (F := ℚ) (Algebra.ofId ℚ K) Q = R
  cases hR : R with
  | zero =>
    refine ⟨Affine.Point.zero, ?_⟩
    rfl
  | some x y hxy =>
    have hfix_pt : τ (Affine.Point.some x y hxy) = Affine.Point.some x y hxy := by
      rwa [← hR]
    dsimp only [τ] at hfix_pt
    rw [Affine.Point.map_some, Affine.Point.some.injEq] at hfix_pt
    obtain ⟨x₀, hx₀⟩ := (hc_fix x).mp hfix_pt.1
    obtain ⟨y₀, hy₀⟩ := (hc_fix y).mp hfix_pt.2
    subst hx₀
    subst hy₀
    have h₀ : E.Nonsingular x₀ y₀ :=
      (E.baseChange_nonsingular (f := Algebra.ofId ℚ K)
        (Algebra.ofId ℚ K).injective x₀ y₀).mp hxy
    refine ⟨Affine.Point.some x₀ y₀ h₀, ?_⟩
    exact Affine.Point.map_some (W' := E) (Algebra.ofId ℚ K) h₀

end QuadraticGaloisTrace

/-- Final solution closing `WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H1.R1.H2.R1.H2.R1.H2`. -/
theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H2_R1_H2_R1.H2 :=
  QuadraticGaloisTrace.galois_trace_descent
