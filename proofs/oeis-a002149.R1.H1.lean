import OMAReductions.R_oeis_a002149_R1
import Mathlib

-- Proof of oeis-a002149.R1.H1
-- Credit: @zebramaster

/-!
# Gauss Class Number Formula for Prime Discriminants `-p` (`p ≡ 3 (mod 8)`)

We prove `OMA.R_oeis_a002149_R1.H1`: for every prime `p ≡ 3 (mod 8)` (in particular for
`p ≤ 300000`), the class number of `ℚ(√(-p))` equals the reduced binary quadratic form count
computed by the nested `List.foldl` in `OMA.R_oeis_a002149_R1.H1`.

The proof has four self-contained parts:
1. Constructing a concrete number field `K₀ = AdjoinRoot (X^2 + p)` of degree 2 over `ℚ`
   containing a square root of `-p`.
2. Identifying the ring of integers `𝓞 K` of any such quadratic number field `K` with `ℤ[ω]`,
   where `ω = (1 + √(-p)) / 2` satisfies `ω^2 = ω - (p + 1) / 4`.
3. Establishing the Gauss bijection between `ClassGroup (𝓞 K)` and the finite set of reduced
   positive definite binary quadratic forms `(a, b, c)` of discriminant `-p` (`b^2 + p = 4 a c`,
   `0 < a ≤ c`, `-a < b ≤ a`, and `a = c → 0 ≤ b`):
   - Surjectivity via primitive reduction of nonzero ideals and Gauss's 2-step reduction algorithm
     (shifting `b mod 2a` and swapping `(a, b, c) ↦ (c, -b, a)`).
   - Injectivity via the 2x2 coordinate determinant identity `cross (w * α) (w * β) = norm w * cross α β`
     and elementary `SL₂(ℤ)` uniqueness of reduced positive definite forms.
4. Showing that the nested `List.foldl` computes the exact cardinality of the set of reduced forms.
-/

namespace OMA.P_oeis_a002149_R1_H1

open OMA.S_oeis_a002149
open Polynomial
open scoped Classical

/- Section 1: Existence of a quadratic number field containing sqrt(-p) -/

private lemma poly_X_sq_add_nat_irreducible {p : ℕ} (hp : 0 < p) :
    Irreducible (X ^ 2 + C (p : ℚ) : ℚ[X]) := by
  have hdeg : (X ^ 2 + C (p : ℚ) : ℚ[X]).natDegree = 2 := by
    compute_degree!
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [hdeg]
    decide
  · intro r hr
    simp only [Polynomial.IsRoot, eval_add, eval_pow, eval_X, eval_C] at hr
    have hpq : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp
    nlinarith [sq_nonneg r]

private lemma exists_quad_field {p : ℕ} (hp : 0 < p) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      Module.finrank ℚ K = 2 ∧ ∃ x : K, x ^ 2 = -(p : K) := by
  let f : ℚ[X] := X ^ 2 + C (p : ℚ)
  have hf_irr : Irreducible f := poly_X_sq_add_nat_irreducible hp
  have hf_ne : f ≠ 0 := hf_irr.ne_zero
  have hf_deg : f.natDegree = 2 := by
    dsimp only [f]
    compute_degree!
  have : Fact (Irreducible f) := ⟨hf_irr⟩
  let K := AdjoinRoot f
  let hpb := AdjoinRoot.powerBasis hf_ne
  have hfin : Module.finrank ℚ K = 2 := by
    rw [hpb.finrank]
    change (AdjoinRoot.powerBasis hf_ne).dim = 2
    rw [AdjoinRoot.powerBasis_dim, hf_deg]
  have : FiniteDimensional ℚ K := hpb.finite
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have : NumberField K := NumberField.mk
  refine ⟨K, inferInstance, inferInstance, hfin, AdjoinRoot.root f, ?_⟩
  have hroot : Polynomial.aeval (AdjoinRoot.root f) f = 0 := by
    change Polynomial.eval₂ (algebraMap ℚ (AdjoinRoot f)) (AdjoinRoot.root f) f = 0
    exact AdjoinRoot.eval₂_root f
  simp only [f, map_add, map_pow, aeval_X, map_natCast] at hroot
  exact eq_neg_of_add_eq_zero_left hroot

/- Section 2: Reduced binary quadratic forms and SL₂(ℤ) uniqueness -/

private def IsReduced (p : ℕ) (a : ℕ) (b : ℤ) (c : ℕ) : Prop :=
  0 < a ∧ b ^ 2 + (p : ℤ) = 4 * (a : ℤ) * (c : ℤ) ∧
    -(a : ℤ) < b ∧ b ≤ (a : ℤ) ∧ a ≤ c ∧ (a = c → 0 ≤ b)

private noncomputable def redSet (p : ℕ) : Finset (ℕ × ℤ × ℕ) :=
  ((Finset.Icc 1 (Nat.sqrt (p / 3))) ×ˢ
    ((Finset.Icc (-(p : ℤ)) (p : ℤ)) ×ˢ Finset.Icc 1 p)).filter
    (fun t => IsReduced p t.1 t.2.1 t.2.2)

private lemma mem_redSet_iff {p : ℕ} (hp : 3 ≤ p) {a : ℕ} {b : ℤ} {c : ℕ} :
    (a, b, c) ∈ redSet p ↔ IsReduced p a b c := by
  simp only [redSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, and_iff_right_iff_imp]
  rintro ⟨ha, hdisc, hblo, hbhi, hac, _⟩
  have h3a2 : 3 * a ^ 2 ≤ p := by
    have hb2 : b ^ 2 ≤ (a : ℤ) ^ 2 := by nlinarith
    have hacZ : (a : ℤ) ≤ (c : ℤ) := Int.ofNat_le.mpr hac
    have h4 : 4 * (a : ℤ) ^ 2 ≤ (a : ℤ) ^ 2 + (p : ℤ) := by nlinarith
    have h3 : (3 * a ^ 2 : ℤ) ≤ (p : ℤ) := by linarith
    exact_mod_cast h3
  have ha_le_sqrt : a ≤ Nat.sqrt (p / 3) := by
    rw [Nat.le_sqrt]
    have : a * a = a ^ 2 := by ring
    omega
  have ha_le_p : a ≤ p := by nlinarith
  have hc_pos : 1 ≤ c := by omega
  have hc_le_p : c ≤ p := by
    have hb2 : b ^ 2 ≤ (a : ℤ) ^ 2 := by nlinarith
    have ha2 : (a : ℤ) ^ 2 ≤ (p : ℤ) := by
      have : a ^ 2 ≤ p := by omega
      exact_mod_cast this
    have h4c : 4 * (c : ℤ) ≤ 4 * (a : ℤ) * (c : ℤ) := by
      have : (1 : ℤ) ≤ (a : ℤ) := by omega
      nlinarith
    have hle : 4 * (c : ℤ) ≤ 2 * (p : ℤ) := by linarith
    omega
  refine ⟨⟨ha, ha_le_sqrt⟩, ⟨?_, ?_⟩, ⟨hc_pos, hc_le_p⟩⟩ <;> omega

private lemma int_one_le_sq_of_ne_zero {u : ℤ} (hu : u ≠ 0) : 1 ≤ u ^ 2 := by
  have h : 0 < u ^ 2 := sq_pos_of_ne_zero hu
  omega

private lemma red_form_ge_a {p a c : ℕ} {b : ℤ} (hr : IsReduced p a b c)
    {u v : ℤ} (huv : u ≠ 0 ∨ v ≠ 0) :
    (a : ℤ) ≤ (a : ℤ) * u ^ 2 + b * u * v + (c : ℤ) * v ^ 2 := by
  rcases hr with ⟨ha, _, hblo, hbhi, hac, _⟩
  have haZ : (0 : ℤ) < (a : ℤ) := by omega
  have hacZ : (a : ℤ) ≤ (c : ℤ) := by omega
  by_cases hv : v = 0
  · subst hv
    have hu : u ≠ 0 := huv.resolve_right (by simp)
    have hu2 : 1 ≤ u ^ 2 := int_one_le_sq_of_ne_zero hu
    nlinarith
  · by_cases hu : u = 0
    · subst hu
      have hv2 : 1 ≤ v ^ 2 := int_one_le_sq_of_ne_zero hv
      nlinarith
    · by_cases huv_pos : 0 < u * v
      · have h1 : 1 ≤ u * v := by omega
        have h2 : -(a : ℤ) * (u * v) ≤ b * (u * v) := by nlinarith
        have h3 : 1 ≤ v ^ 2 := int_one_le_sq_of_ne_zero hv
        nlinarith [sq_nonneg (u - v)]
      · have h1 : 1 ≤ -(u * v) := by
          have : u * v ≠ 0 := mul_ne_zero hu hv
          omega
        have h2 : (a : ℤ) * (u * v) ≤ b * (u * v) := by nlinarith
        have h3 : 1 ≤ v ^ 2 := int_one_le_sq_of_ne_zero hv
        nlinarith [sq_nonneg (u + v)]

private lemma red_form_ge_c {p a c : ℕ} {b : ℤ} (hr : IsReduced p a b c)
    {u v : ℤ} (hv : v ≠ 0) :
    (c : ℤ) ≤ (a : ℤ) * u ^ 2 + b * u * v + (c : ℤ) * v ^ 2 := by
  rcases hr with ⟨ha, _, hblo, hbhi, hac, _⟩
  have haZ : (0 : ℤ) < (a : ℤ) := by omega
  have hacZ : (a : ℤ) ≤ (c : ℤ) := by omega
  have hv2 : 1 ≤ v ^ 2 := int_one_le_sq_of_ne_zero hv
  by_cases hu : u = 0
  · subst hu; nlinarith
  · by_cases huv_pos : 0 < u * v
    · have h1 : 1 ≤ u * v := by omega
      have h2 : -(a : ℤ) * (u * v) ≤ b * (u * v) := by nlinarith
      nlinarith [sq_nonneg (u - v)]
    · have h1 : 1 ≤ -(u * v) := by
        have : u * v ≠ 0 := mul_ne_zero hu hv
        omega
      have h2 : (a : ℤ) * (u * v) ≤ b * (u * v) := by nlinarith
      nlinarith [sq_nonneg (u + v)]

private lemma red_form_gt_c_of_strict {p a c : ℕ} {b : ℤ} (hr : IsReduced p a b c)
    (hblt : b < (a : ℤ)) {u v : ℤ} (hu : u ≠ 0) (hv : v ≠ 0) :
    (c : ℤ) < (a : ℤ) * u ^ 2 + b * u * v + (c : ℤ) * v ^ 2 := by
  rcases hr with ⟨ha, _, hblo, _, hac, _⟩
  have haZ : (0 : ℤ) < (a : ℤ) := by omega
  have hacZ : (a : ℤ) ≤ (c : ℤ) := by omega
  have hv2 : 1 ≤ v ^ 2 := int_one_le_sq_of_ne_zero hv
  by_cases huv_pos : 0 < u * v
  · have h1 : 1 ≤ u * v := by omega
    have h2 : -(a : ℤ) * (u * v) < b * (u * v) := by nlinarith
    nlinarith [sq_nonneg (u - v)]
  · have h1 : 1 ≤ -(u * v) := by
      have : u * v ≠ 0 := mul_ne_zero hu hv
      omega
    have h2 : (a : ℤ) * (u * v) < b * (u * v) := by nlinarith
    nlinarith [sq_nonneg (u + v)]

private lemma reduced_unique {p a₁ c₁ a₂ c₂ : ℕ} {b₁ b₂ : ℤ}
    (hr₁ : IsReduced p a₁ b₁ c₁) (hr₂ : IsReduced p a₂ b₂ c₂)
    {p₁ q₁ r₁ s₁ : ℤ} (hdet : p₁ * s₁ - q₁ * r₁ = 1)
    (heq : ∀ u v : ℤ,
      (a₁ : ℤ) * u ^ 2 + b₁ * u * v + (c₁ : ℤ) * v ^ 2 =
      (a₂ : ℤ) * (p₁ * u + q₁ * v) ^ 2 + b₂ * (p₁ * u + q₁ * v) * (r₁ * u + s₁ * v) +
        (c₂ : ℤ) * (r₁ * u + s₁ * v) ^ 2) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have heq_inv : ∀ x y : ℤ,
      (a₂ : ℤ) * x ^ 2 + b₂ * x * y + (c₂ : ℤ) * y ^ 2 =
      (a₁ : ℤ) * (s₁ * x - q₁ * y) ^ 2 + b₁ * (s₁ * x - q₁ * y) * (-r₁ * x + p₁ * y) +
        (c₁ : ℤ) * (-r₁ * x + p₁ * y) ^ 2 := by
    intro x y
    have h := heq (s₁ * x - q₁ * y) (-r₁ * x + p₁ * y)
    have h1 : p₁ * (s₁ * x - q₁ * y) + q₁ * (-r₁ * x + p₁ * y) = x := by
      calc p₁ * (s₁ * x - q₁ * y) + q₁ * (-r₁ * x + p₁ * y)
          = (p₁ * s₁ - q₁ * r₁) * x := by ring
        _ = x := by rw [hdet, one_mul]
    have h2 : r₁ * (s₁ * x - q₁ * y) + s₁ * (-r₁ * x + p₁ * y) = y := by
      calc r₁ * (s₁ * x - q₁ * y) + s₁ * (-r₁ * x + p₁ * y)
          = (p₁ * s₁ - q₁ * r₁) * y := by ring
        _ = y := by rw [hdet, one_mul]
    rw [h1, h2] at h
    exact h.symm
  have ha2_le_a1 : (a₂ : ℤ) ≤ (a₁ : ℤ) := by
    have hne : p₁ ≠ 0 ∨ r₁ ≠ 0 := by
      by_contra h
      push Not at h
      rw [h.1, h.2] at hdet
      omega
    have hge := red_form_ge_a hr₂ hne
    have h10 := heq 1 0
    simp only [mul_one, mul_zero, add_zero, one_pow, zero_pow (by decide : 2 ≠ 0)] at h10
    linarith
  have ha1_le_a2 : (a₁ : ℤ) ≤ (a₂ : ℤ) := by
    have hne : s₁ ≠ 0 ∨ -r₁ ≠ 0 := by
      by_contra h
      push Not at h
      have hr0 : r₁ = 0 := by omega
      rw [h.1, hr0] at hdet
      omega
    have hge := red_form_ge_a hr₁ hne
    have h10 := heq_inv 1 0
    simp only [mul_one, mul_zero, sub_zero, add_zero, one_pow, zero_pow (by decide : 2 ≠ 0)] at h10
    linarith
  have ha_eq : a₁ = a₂ := by omega
  have hc2_le_c1 : (c₂ : ℤ) ≤ (c₁ : ℤ) := by
    by_cases hs : s₁ ≠ 0
    · have hge := red_form_ge_c hr₂ (u := q₁) hs
      have h01 := heq 0 1
      simp only [mul_zero, zero_add, mul_one, one_pow, zero_pow (by decide : 2 ≠ 0)] at h01
      linarith
    · push Not at hs
      have hr : r₁ ≠ 0 := by
        intro hr0; rw [hs, hr0] at hdet; omega
      have hge := red_form_ge_c hr₂ (u := p₁) hr
      have h10 := heq 1 0
      simp only [mul_one, mul_zero, add_zero, one_pow, zero_pow (by decide : 2 ≠ 0)] at h10
      have hac1 : (a₁ : ℤ) ≤ (c₁ : ℤ) := Int.ofNat_le.mpr hr₁.2.2.2.2.1
      linarith
  have hc1_le_c2 : (c₁ : ℤ) ≤ (c₂ : ℤ) := by
    by_cases hp1 : p₁ ≠ 0
    · have hge := red_form_ge_c hr₁ (u := -q₁) hp1
      have h01 := heq_inv 0 1
      simp only [mul_zero, zero_sub, zero_add, mul_one, one_pow, zero_pow (by decide : 2 ≠ 0)] at h01
      linarith
    · push Not at hp1
      have hr : -r₁ ≠ 0 := by
        intro hr0
        have : r₁ = 0 := by omega
        rw [hp1, this] at hdet; omega
      have hge := red_form_ge_c hr₁ (u := s₁) hr
      have h10 := heq_inv 1 0
      simp only [mul_one, mul_zero, sub_zero, add_zero, one_pow, zero_pow (by decide : 2 ≠ 0)] at h10
      have hac2 : (a₂ : ℤ) ≤ (c₂ : ℤ) := Int.ofNat_le.mpr hr₂.2.2.2.2.1
      linarith
  have hc_eq : c₁ = c₂ := by omega
  have hb_sq : b₁ ^ 2 = b₂ ^ 2 := by
    have hd1 := hr₁.2.1
    have hd2 := hr₂.2.1
    rw [ha_eq, hc_eq] at hd1
    linarith
  have hb_eq : b₁ = b₂ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hb_sq with h | hneg
    · exact h
    · by_cases hac : a₁ = c₁
      · have h1 : 0 ≤ b₁ := hr₁.2.2.2.2.2 hac
        have h2 : 0 ≤ b₂ := hr₂.2.2.2.2.2 (by omega)
        omega
      · by_cases hb2a : b₂ = (a₂ : ℤ)
        · have := hr₁.2.2.1
          omega
        · have hb2_lt : b₂ < (a₂ : ℤ) := lt_of_le_of_ne hr₂.2.2.2.1 hb2a
          have ha_lt_c : (a₁ : ℤ) < (c₂ : ℤ) := by
            have := hr₁.2.2.2.2.1
            omega
          have hr1_zero : r₁ = 0 := by
            by_contra hrne
            have hge := red_form_ge_c hr₂ (u := p₁) hrne
            have h10 := heq 1 0
            simp only [mul_one, mul_zero, add_zero, one_pow, zero_pow (by decide : 2 ≠ 0)] at h10
            linarith
          have hp1s1 : p₁ * s₁ = 1 := by rw [hr1_zero, mul_zero, sub_zero] at hdet; exact hdet
          have hs1_ne : s₁ ≠ 0 := by intro hs; rw [hs, mul_zero] at hp1s1; omega
          have hq1_zero : q₁ = 0 := by
            by_contra hqne
            have hgt := red_form_gt_c_of_strict hr₂ hb2_lt hqne hs1_ne
            have h01 := heq 0 1
            simp only [mul_zero, zero_add, mul_one, one_pow, zero_pow (by decide : 2 ≠ 0)] at h01
            omega
          have h11 := heq 1 1
          rw [hr1_zero, hq1_zero] at h11
          have hp1sq : p₁ ^ 2 = 1 := by
            have : (p₁ = 1 ∧ s₁ = 1) ∨ (p₁ = -1 ∧ s₁ = -1) := by
              rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hp1s1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨h1, h2⟩
              · exact Or.inr ⟨h1, h2⟩
            rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
          have hs1sq : s₁ ^ 2 = 1 := by
            rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hp1s1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              norm_num
          simp only [mul_one, add_zero, zero_add, one_pow] at h11
          rw [hp1sq, hs1sq, mul_one, mul_one, ha_eq, hc_eq] at h11
          have hmul : b₂ * p₁ * s₁ = b₂ := by rw [mul_assoc, hp1s1, mul_one]
          linarith
  exact ⟨ha_eq, hb_eq, hc_eq⟩

/- Section 3: Coordinates and Ring of Integers of K = Q(sqrt(-p)) -/

private structure QuadEnv (p : ℕ) (K : Type) [Field K] [NumberField K] where
  hp : p.Prime
  hp8 : p % 8 = 3
  hdim : Module.finrank ℚ K = 2
  x : K
  hx : x ^ 2 = -(p : K)

private noncomputable def QuadEnv.m {p : ℕ} {K : Type} [Field K] [NumberField K]
    (_ : QuadEnv p K) : ℕ := (p + 1) / 4

private lemma QuadEnv.four_m {p : ℕ} {K : Type} [Field K] [NumberField K]
    (E : QuadEnv p K) : 4 * E.m = p + 1 := by
  have := E.hp8
  dsimp [QuadEnv.m]
  omega

private lemma QuadEnv.linIndep {p : ℕ} {K : Type} [Field K] [NumberField K]
    (E : QuadEnv p K) : LinearIndependent ℚ (![(1 : K), E.x]) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : (g 0) • (1 : K) + (g 1) • E.x = 0 := by
    simpa [Fin.sum_univ_two] using hg
  have hg1 : g 1 = 0 := by
    by_contra hne
    have hx_eq : E.x = algebraMap ℚ K (-(g 0 / g 1)) := by
      have h1 : (g 1) • E.x = (-g 0) • (1 : K) := by
        rw [neg_smul]
        exact eq_neg_of_add_eq_zero_right hsum
      have h2 : (algebraMap ℚ K (g 1)) * E.x = algebraMap ℚ K (-g 0) := by
        simpa [Algebra.smul_def] using h1
      have hg1K : algebraMap ℚ K (g 1) ≠ 0 :=
        map_ne_zero_of_mem_nonZeroDivisors (algebraMap ℚ K) (algebraMap ℚ K).injective
          (mem_nonZeroDivisors_of_ne_zero hne)
      apply mul_left_cancel₀ hg1K
      rw [h2, ← map_mul]
      congr 1
      field_simp [hne]
    have hsq : algebraMap ℚ K ((-(g 0 / g 1)) ^ 2 + (p : ℚ)) = 0 := by
      rw [map_add, map_pow, ← hx_eq, E.hx, map_natCast]
      ring
    have hq : (-(g 0 / g 1)) ^ 2 + (p : ℚ) = 0 :=
      (algebraMap ℚ K).injective (by simpa using hsq)
    have hpq : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr E.hp.pos
    nlinarith [sq_nonneg (-(g 0 / g 1))]
  have hg0 : g 0 = 0 := by
    rw [hg1, zero_smul, add_zero, Algebra.smul_def, mul_one] at hsum
    exact (algebraMap ℚ K).injective (by simpa using hsum)
  intro i
  fin_cases i
  · exact hg0
  · exact hg1

private noncomputable def QuadEnv.basis {p : ℕ} {K : Type} [Field K] [NumberField K]
    (E : QuadEnv p K) : Module.Basis (Fin 2) ℚ K :=
  basisOfLinearIndependentOfCardEqFinrank E.linIndep (by rw [Fintype.card_fin, E.hdim])

private noncomputable def QuadEnv.re {p : ℕ} {K : Type} [Field K] [NumberField K]
    (E : QuadEnv p K) (z : K) : ℚ := E.basis.repr z 0

private noncomputable def QuadEnv.im {p : ℕ} {K : Type} [Field K] [NumberField K]
    (E : QuadEnv p K) (z : K) : ℚ := E.basis.repr z 1

private lemma QuadEnv.decomp {p : ℕ} {K : Type} [Field K] [NumberField K]
    (E : QuadEnv p K) (z : K) :
    z = algebraMap ℚ K (E.re z) + algebraMap ℚ K (E.im z) * E.x := by
  have h := E.basis.sum_repr z
  rw [Fin.sum_univ_two] at h
  have hb0 : E.basis 0 = 1 := by simp [QuadEnv.basis]
  have hb1 : E.basis 1 = E.x := by simp [QuadEnv.basis]
  rw [hb0, hb1, Algebra.smul_def, mul_one, Algebra.smul_def] at h
  exact h.symm

private lemma QuadEnv.coords_unique {p : ℕ} {K : Type} [Field K] [NumberField K]
    (E : QuadEnv p K) {r₁ s₁ r₂ s₂ : ℚ}
    (h : algebraMap ℚ K r₁ + algebraMap ℚ K s₁ * E.x =
      algebraMap ℚ K r₂ + algebraMap ℚ K s₂ * E.x) :
    r₁ = r₂ ∧ s₁ = s₂ := by
  have hsub : (r₁ - r₂) • (1 : K) + (s₁ - s₂) • E.x = 0 := by
    simp only [Algebra.smul_def, mul_one, map_sub]
    linear_combination h
  have hli := Fintype.linearIndependent_iff.mp E.linIndep ![r₁ - r₂, s₁ - s₂]
    (by simpa [Fin.sum_univ_two] using hsub)
  have h0 : r₁ - r₂ = 0 := hli 0
  have h1 : s₁ - s₂ = 0 := hli 1
  exact ⟨sub_eq_zero.mp h0, sub_eq_zero.mp h1⟩

private noncomputable def QuadEnv.ω {p : ℕ} {K : Type} [Field K] [NumberField K]
    (E : QuadEnv p K) : K :=
  algebraMap ℚ K (1 / 2) + algebraMap ℚ K (1 / 2) * E.x

private lemma QuadEnv.ω_sq {p : ℕ} {K : Type} [Field K] [NumberField K]
    (E : QuadEnv p K) : E.ω ^ 2 = E.ω - (E.m : K) := by
  have h4m : (4 : K) * (E.m : K) = (p : K) + 1 := by
    have := E.four_m
    exact_mod_cast this
  have hhalf : algebraMap ℚ K (1 / 2) * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ K) 2, ← map_mul]
    norm_num
  dsimp only [QuadEnv.ω]
  have h2 : (2 : K) * E.x * (algebraMap ℚ K (1 / 2)) = E.x := by
    linear_combination E.x * hhalf
  have hsq : (algebraMap ℚ K (1 / 2) + algebraMap ℚ K (1 / 2) * E.x) ^ 2 =
      algebraMap ℚ K (1 / 2) ^ 2 * (1 + E.x) ^ 2 := by ring
  have h4 : (4 : K) * (algebraMap ℚ K (1 / 2)) ^ 2 = 1 := by
    linear_combination (2 * algebraMap ℚ K (1 / 2) + 1) * hhalf
  have h4eq : (4 : K) * (algebraMap ℚ K (1 / 2) + algebraMap ℚ K (1 / 2) * E.x) ^ 2 =
      (4 : K) * (algebraMap ℚ K (1 / 2) + algebraMap ℚ K (1 / 2) * E.x - (E.m : K)) := by
    calc (4 : K) * (algebraMap ℚ K (1 / 2) + algebraMap ℚ K (1 / 2) * E.x) ^ 2
        = ((4 : K) * (algebraMap ℚ K (1 / 2)) ^ 2) * (1 + 2 * E.x + E.x ^ 2) := by ring
      _ = 1 * (1 + 2 * E.x + (-(p : K))) := by rw [h4, E.hx]
      _ = 2 + 2 * E.x - ((p : K) + 1) := by ring
      _ = 2 + 2 * E.x - (4 : K) * (E.m : K) := by rw [h4m]
      _ = (4 : K) * (algebraMap ℚ K (1 / 2) + algebraMap ℚ K (1 / 2) * E.x - (E.m : K)) := by
          linear_combination -2 * hhalf - 2 * E.x * hhalf
  exact mul_left_cancel₀ (by norm_num : (4 : K) ≠ 0) h4eq

private lemma QuadEnv.ω_isIntegral {p : ℕ} {K : Type} [Field K] [NumberField K]
    (E : QuadEnv p K) : IsIntegral ℤ E.ω := by
  refine ⟨X ^ 2 - X + C (E.m : ℤ), ?_, ?_⟩
  · have hdeg : (X ^ 2 - X + C (E.m : ℤ) : ℤ[X]).Monic := by
      rw [sub_eq_add_neg, add_assoc]
      refine Monic.add_of_left (monic_X_pow 2) ?_
      have hd1 : ((-X + C (E.m : ℤ) : ℤ[X]).degree) < (X ^ 2 : ℤ[X]).degree := by
        have : (-X + C (E.m : ℤ) : ℤ[X]).natDegree ≤ 1 := by compute_degree!
        rw [degree_X_pow]
        exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le this)
      exact hd1
    exact hdeg
  · simp only [eval₂_add, eval₂_sub, eval₂_pow, eval₂_X, eval₂_natCast, eq_intCast,
      Int.cast_natCast]
    rw [E.ω_sq]
    ring

private noncomputable def QuadEnv.mkR {p : ℕ} {K : Type} [Field K] [NumberField K]
    (E : QuadEnv p K) (u v : ℤ) : NumberField.RingOfIntegers K :=
  ⟨(u : K) + (v : K) * E.ω,
    IsIntegral.add (isIntegral_intCast (n := u))
      (IsIntegral.mul (isIntegral_intCast (n := v)) E.ω_isIntegral)⟩

private lemma QuadEnv.mkR_val {p : ℕ} {K : Type} [Field K] [NumberField K]
    (E : QuadEnv p K) (u v : ℤ) :
    ((E.mkR u v : NumberField.RingOfIntegers K) : K) = (u : K) + (v : K) * E.ω := rfl

private lemma QuadEnv.mkR_val_coords {p : ℕ} {K : Type} [Field K] [NumberField K]
    (E : QuadEnv p K) (u v : ℤ) :
    ((E.mkR u v : NumberField.RingOfIntegers K) : K) =
      algebraMap ℚ K ((u : ℚ) + (v : ℚ) / 2) + algebraMap ℚ K ((v : ℚ) / 2) * E.x := by
  rw [E.mkR_val, QuadEnv.ω]
  simp only [map_add, map_div₀, map_intCast, map_one, map_ofNat]
  ring

private lemma QuadEnv.mkR_inj {p : ℕ} {K : Type} [Field K] [NumberField K]
    (E : QuadEnv p K) {u₁ v₁ u₂ v₂ : ℤ} (h : E.mkR u₁ v₁ = E.mkR u₂ v₂) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have hK : ((E.mkR u₁ v₁ : NumberField.RingOfIntegers K) : K) =
      ((E.mkR u₂ v₂ : NumberField.RingOfIntegers K) : K) := congrArg Subtype.val h
  rw [E.mkR_val_coords, E.mkR_val_coords] at hK
  obtain ⟨hr, hs⟩ := E.coords_unique hK
  have hv : v₁ = v₂ := by
    have : (v₁ : ℚ) = (v₂ : ℚ) := by linarith
    exact_mod_cast this
  have hu : u₁ = u₂ := by
    have : (u₁ : ℚ) = (u₂ : ℚ) := by rw [hv] at hr; linarith
    exact_mod_cast this
  exact ⟨hu, hv⟩

private lemma QuadEnv.mkR_zero {p : ℕ} {K : Type} [Field K] [NumberField K]
    (E : QuadEnv p K) : E.mkR 0 0 = 0 := by
  apply Subtype.ext
  change ((0 : ℤ) : K) + ((0 : ℤ) : K) * E.ω = 0
  simp

private lemma QuadEnv.mkR_one {p : ℕ} {K : Type} [Field K] [NumberField K]
    (E : QuadEnv p K) : E.mkR 1 0 = 1 := by
  apply Subtype.ext
  change ((1 : ℤ) : K) + ((0 : ℤ) : K) * E.ω = 1
  simp

private lemma QuadEnv.mkR_add {p : ℕ} {K : Type} [Field K] [NumberField K]
    (E : QuadEnv p K) (u₁ v₁ u₂ v₂ : ℤ) :
    E.mkR u₁ v₁ + E.mkR u₂ v₂ = E.mkR (u₁ + u₂) (v₁ + v₂) := by
  apply Subtype.ext
  change ((u₁ : K) + (v₁ : K) * E.ω) + ((u₂ : K) + (v₂ : K) * E.ω) =
    (((u₁ + u₂ : ℤ) : K) + ((v₁ + v₂ : ℤ) : K) * E.ω)
  push_cast
  ring

private lemma QuadEnv.mkR_sub {p : ℕ} {K : Type} [Field K] [NumberField K]
    (E : QuadEnv p K) (u₁ v₁ u₂ v₂ : ℤ) :
    E.mkR u₁ v₁ - E.mkR u₂ v₂ = E.mkR (u₁ - u₂) (v₁ - v₂) := by
  apply Subtype.ext
  change ((u₁ : K) + (v₁ : K) * E.ω) - ((u₂ : K) + (v₂ : K) * E.ω) =
    (((u₁ - u₂ : ℤ) : K) + ((v₁ - v₂ : ℤ) : K) * E.ω)
  push_cast
  ring

private lemma QuadEnv.mkR_neg {p : ℕ} {K : Type} [Field K] [NumberField K]
    (E : QuadEnv p K) (u v : ℤ) :
    -(E.mkR u v) = E.mkR (-u) (-v) := by
  apply Subtype.ext
  change -((u : K) + (v : K) * E.ω) = (((-u : ℤ) : K) + ((-v : ℤ) : K) * E.ω)
  push_cast
  ring

private lemma QuadEnv.mkR_mul {p : ℕ} {K : Type} [Field K] [NumberField K]
    (E : QuadEnv p K) (u₁ v₁ u₂ v₂ : ℤ) :
    E.mkR u₁ v₁ * E.mkR u₂ v₂ =
      E.mkR (u₁ * u₂ - (E.m : ℤ) * v₁ * v₂) (u₁ * v₂ + v₁ * u₂ + v₁ * v₂) := by
  apply Subtype.ext
  change ((u₁ : K) + (v₁ : K) * E.ω) * ((u₂ : K) + (v₂ : K) * E.ω) =
    (((u₁ * u₂ - (E.m : ℤ) * v₁ * v₂ : ℤ) : K) +
      ((u₁ * v₂ + v₁ * u₂ + v₁ * v₂ : ℤ) : K) * E.ω)
  push_cast
  linear_combination (v₁ : K) * (v₂ : K) * E.ω_sq

private lemma rat_sq_mul_prime_int {p : ℕ} (hp : p.Prime) {q : ℚ} {N : ℤ}
    (h : (p : ℚ) * q ^ 2 = (N : ℚ)) : ∃ C : ℤ, (C : ℚ) = q := by
  have hden_pos : 0 < q.den := q.pos
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have hqeq : (q.num : ℚ) = q * (q.den : ℚ) := (Rat.mul_den_eq_num q).symm
  have hZ : (p : ℤ) * q.num ^ 2 = N * (q.den : ℤ) ^ 2 := by
    have hQ : ((p : ℤ) * q.num ^ 2 : ℚ) = (N * (q.den : ℤ) ^ 2 : ℚ) := by
      push_cast
      rw [hqeq]
      linear_combination (q.den : ℚ) ^ 2 * h
    exact_mod_cast hQ
  have hdvd : (q.den : ℤ) ^ 2 ∣ (p : ℤ) * q.num ^ 2 := ⟨N, by linarith⟩
  have hdvd_nat : q.den ^ 2 ∣ p * q.num.natAbs ^ 2 := by
    have h1 : ((q.den ^ 2 : ℕ) : ℤ) ∣ ((p * q.num.natAbs ^ 2 : ℕ) : ℤ) := by
      push_cast
      simpa [sq_abs, Int.natAbs_sq] using hdvd
    exact Int.ofNat_dvd.mp h1
  have hcop2 : Nat.Coprime (q.den ^ 2) (q.num.natAbs ^ 2) := (hcop.symm).pow 2 2
  have hdvd_p : q.den ^ 2 ∣ p := hcop2.dvd_of_dvd_mul_right hdvd_nat
  have hden1 : q.den = 1 := by
    by_contra hne
    have hge2 : 2 ≤ q.den := by omega
    have hdiv_d : q.den ∣ p := dvd_trans ⟨q.den, by ring⟩ hdvd_p
    rcases hp.eq_one_or_self_of_dvd q.den hdiv_d with h1 | hdp
    · omega
    · subst hdp
      have hle : q.den ^ 2 ≤ q.den := Nat.le_of_dvd hp.pos hdvd_p
      nlinarith
  refine ⟨q.num, ?_⟩
  rw [hqeq, hden1]
  simp

private lemma int_sq_mod_four (n : ℤ) :
    (n % 2 = 0 → n ^ 2 % 4 = 0) ∧ (n % 2 = 1 → n ^ 2 % 4 = 1) := by
  let q := n / 2
  constructor
  · intro h0
    have h1 : n = 2 * q := by dsimp [q]; omega
    have h2 : n ^ 2 = 4 * q ^ 2 := by rw [h1]; ring
    omega
  · intro h1
    have h2 : n = 2 * q + 1 := by dsimp [q]; omega
    have h3 : n ^ 2 = 4 * (q ^ 2 + q) + 1 := by rw [h2]; ring
    omega

private lemma QuadEnv.mkR_surjective {p : ℕ} {K : Type} [Field K] [NumberField K]
    (E : QuadEnv p K) (z : NumberField.RingOfIntegers K) :
    ∃ u v : ℤ, z = E.mkR u v := by
  let r : ℚ := E.re z.1
  let s : ℚ := E.im z.1
  have hz_eq : (z : K) = algebraMap ℚ K r + algebraMap ℚ K s * E.x := E.decomp z.1
  have hz_int : IsIntegral ℤ (z : K) := z.2
  by_cases hs : s = 0
  · have hz_rat : (z : K) = algebraMap ℚ K r := by simp [hz_eq, hs]
    have hr_int : IsIntegral ℤ r := by
      rcases hz_int with ⟨P, hPmonic, hProot⟩
      refine ⟨P, hPmonic, ?_⟩
      rw [hz_rat] at hProot
      have hcomp : (algebraMap ℚ K).comp (algebraMap ℤ ℚ) = algebraMap ℤ K :=
        (IsScalarTower.algebraMap_eq ℤ ℚ K).symm
      have hmap : algebraMap ℚ K (Polynomial.eval₂ (algebraMap ℤ ℚ) r P) = 0 := by
        rw [Polynomial.hom_eval₂, hcomp]
        exact hProot
      exact (algebraMap ℚ K).injective (by simpa using hmap)
    obtain ⟨u, hu⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp hr_int
    refine ⟨u, 0, Subtype.ext ?_⟩
    change (z : K) = (E.mkR u 0 : K)
    rw [hz_rat, E.mkR_val, Int.cast_zero, zero_mul, add_zero, ← hu]
    simp
  · let P : ℚ[X] := X ^ 2 - C (2 * r) * X + C (r ^ 2 + (p : ℚ) * s ^ 2)
    have hP_deg : P.natDegree = 2 := by
      dsimp only [P]
      compute_degree!
    have hP_monic : P.Monic := by
      dsimp only [P]
      rw [sub_eq_add_neg, add_assoc]
      refine Monic.add_of_left (monic_X_pow 2) ?_
      have hnd : (-(C (2 * r) * X) + C (r ^ 2 + (p : ℚ) * s ^ 2) : ℚ[X]).natDegree ≤ 1 := by
        compute_degree!
      rw [degree_X_pow]
      exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hnd)
    have hP_irr : Irreducible P := by
      refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hP_deg]; decide) ?_
      intro t ht
      simp only [P, Polynomial.IsRoot, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at ht
      have hpq : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr E.hp.pos
      have hs2 : (0 : ℚ) < s ^ 2 := sq_pos_of_ne_zero hs
      nlinarith [sq_nonneg (t - r)]
    have hP_root : Polynomial.aeval (z : K) P = 0 := by
      simp only [P, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_ofNat, map_natCast]
      rw [hz_eq]
      linear_combination (algebraMap ℚ K s) ^ 2 * E.hx
    have hmin : minpoly ℚ (z : K) = P := (minpoly.eq_of_irreducible_of_monic hP_irr hP_root hP_monic).symm
    have hmin_int := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hz_int
    rw [hmin] at hmin_int
    have hcoeff1 : P.coeff 1 = ((minpoly ℤ (z : K)).coeff 1 : ℚ) := by
      rw [hmin_int, Polynomial.coeff_map]
      rfl
    have hcoeff0 : P.coeff 0 = ((minpoly ℤ (z : K)).coeff 0 : ℚ) := by
      rw [hmin_int, Polynomial.coeff_map]
      rfl
    have hP1 : P.coeff 1 = -(2 * r) := by
      dsimp only [P]
      simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X, coeff_C]
      norm_num
    have hP0 : P.coeff 0 = r ^ 2 + (p : ℚ) * s ^ 2 := by
      dsimp only [P]
      simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X, coeff_C]
      norm_num
    let A : ℤ := -((minpoly ℤ (z : K)).coeff 1)
    let B : ℤ := (minpoly ℤ (z : K)).coeff 0
    have hA : (A : ℚ) = 2 * r := by
      dsimp only [A]
      push_cast
      linarith
    have hB : (B : ℚ) = r ^ 2 + (p : ℚ) * s ^ 2 := by
      dsimp only [B]
      linarith
    have hps2 : (p : ℚ) * (2 * s) ^ 2 = ((4 * B - A ^ 2 : ℤ) : ℚ) := by
      push_cast
      rw [hA, hB]
      ring
    obtain ⟨C, hC⟩ := rat_sq_mul_prime_int E.hp hps2
    have hABC : A ^ 2 + (p : ℤ) * C ^ 2 = 4 * B := by
      have hQ : ((A ^ 2 + (p : ℤ) * C ^ 2 : ℤ) : ℚ) = ((4 * B : ℤ) : ℚ) := by
        push_cast
        rw [hA, hB, hC]
        ring
      exact_mod_cast hQ
    have hpar : (A - C) % 2 = 0 := by
      have hp4 : (p : ℤ) % 4 = 3 := by
        have := E.hp8
        omega
      have hmod4 : (A ^ 2 + (p : ℤ) * C ^ 2) % 4 = 0 := by omega
      have hA2 : A % 2 = 0 ∨ A % 2 = 1 := by omega
      have hC2 : C % 2 = 0 ∨ C % 2 = 1 := by omega
      rcases hA2 with hA0 | hA1 <;> rcases hC2 with hC0 | hC1
      · omega
      · have hAsq := (int_sq_mod_four A).1 hA0
        have hCsq := (int_sq_mod_four C).2 hC1
        have hmul : ((p : ℤ) * C ^ 2) % 4 = 3 := by
          rw [Int.mul_emod, hp4, hCsq]
          norm_num
        omega
      · have hAsq := (int_sq_mod_four A).2 hA1
        have hCsq := (int_sq_mod_four C).1 hC0
        have hmul : ((p : ℤ) * C ^ 2) % 4 = 0 := by
          rw [Int.mul_emod, hCsq, mul_zero]
          rfl
        omega
      · omega
    let u : ℤ := (A - C) / 2
    refine ⟨u, C, Subtype.ext ?_⟩
    change (z : K) = (E.mkR u C : K)
    rw [hz_eq, E.mkR_val_coords]
    have hu_eq : (u : ℚ) + (C : ℚ) / 2 = r := by
      have h2u : 2 * u + C = A := by omega
      have h2uQ : (2 : ℚ) * (u : ℚ) + (C : ℚ) = (A : ℚ) := by exact_mod_cast h2u
      linarith
    have hv_eq : (C : ℚ) / 2 = s := by linarith
    rw [hu_eq, hv_eq]

private noncomputable def QuadEnv.c0 {p : ℕ} {K : Type} [Field K] [NumberField K]
    (E : QuadEnv p K) (z : NumberField.RingOfIntegers K) : ℤ :=
  (E.mkR_surjective z).choose

private noncomputable def QuadEnv.c1 {p : ℕ} {K : Type} [Field K] [NumberField K]
    (E : QuadEnv p K) (z : NumberField.RingOfIntegers K) : ℤ :=
  (E.mkR_surjective z).choose_spec.choose

private lemma QuadEnv.mkR_coords {p : ℕ} {K : Type} [Field K] [NumberField K]
    (E : QuadEnv p K) (z : NumberField.RingOfIntegers K) :
    z = E.mkR (E.c0 z) (E.c1 z) :=
  (E.mkR_surjective z).choose_spec.choose_spec

private lemma QuadEnv.c0_mkR {p : ℕ} {K : Type} [Field K] [NumberField K]
    (E : QuadEnv p K) (u v : ℤ) : E.c0 (E.mkR u v) = u :=
  (E.mkR_inj (E.mkR_coords (E.mkR u v)).symm).1

private lemma QuadEnv.c1_mkR {p : ℕ} {K : Type} [Field K] [NumberField K]
    (E : QuadEnv p K) (u v : ℤ) : E.c1 (E.mkR u v) = v :=
  (E.mkR_inj (E.mkR_coords (E.mkR u v)).symm).2

private noncomputable def QuadEnv.normR {p : ℕ} {K : Type} [Field K] [NumberField K]
    (E : QuadEnv p K) (z : NumberField.RingOfIntegers K) : ℤ :=
  E.c0 z ^ 2 + E.c0 z * E.c1 z + (E.m : ℤ) * E.c1 z ^ 2

private lemma QuadEnv.normR_mkR {p : ℕ} {K : Type} [Field K] [NumberField K]
    (E : QuadEnv p K) (u v : ℤ) :
    E.normR (E.mkR u v) = u ^ 2 + u * v + (E.m : ℤ) * v ^ 2 := by
  simp [QuadEnv.normR, E.c0_mkR, E.c1_mkR]

private lemma QuadEnv.normR_mul {p : ℕ} {K : Type} [Field K] [NumberField K]
    (E : QuadEnv p K) (z w : NumberField.RingOfIntegers K) :
    E.normR (z * w) = E.normR z * E.normR w := by
  conv_lhs => rw [E.mkR_coords z, E.mkR_coords w, E.mkR_mul, E.normR_mkR]
  dsimp only [QuadEnv.normR]
  ring

private lemma QuadEnv.normR_pos {p : ℕ} {K : Type} [Field K] [NumberField K]
    (E : QuadEnv p K) {z : NumberField.RingOfIntegers K} (hz : z ≠ 0) :
    0 < E.normR z := by
  have h4 : 4 * E.normR z = (2 * E.c0 z + E.c1 z) ^ 2 + (p : ℤ) * E.c1 z ^ 2 := by
    have h4m : (4 : ℤ) * (E.m : ℤ) = (p : ℤ) + 1 := by exact_mod_cast E.four_m
    dsimp only [QuadEnv.normR]
    linear_combination E.c1 z ^ 2 * h4m
  have hne : E.c0 z ≠ 0 ∨ E.c1 z ≠ 0 := by
    by_contra h
    push Not at h
    apply hz
    rw [E.mkR_coords z, h.1, h.2, E.mkR_zero]
  have hpZ : (0 : ℤ) < (p : ℤ) := by have := E.hp.pos; omega
  rcases hne with h0 | h1
  · by_cases h1' : E.c1 z = 0
    · rw [h1'] at h4
      have : 0 < (2 * E.c0 z) ^ 2 := sq_pos_of_ne_zero (by omega)
      linarith
    · have : 0 < E.c1 z ^ 2 := sq_pos_of_ne_zero h1'
      nlinarith [sq_nonneg (2 * E.c0 z + E.c1 z)]
  · have : 0 < E.c1 z ^ 2 := sq_pos_of_ne_zero h1
    nlinarith [sq_nonneg (2 * E.c0 z + E.c1 z)]

private noncomputable def QuadEnv.cross {p : ℕ} {K : Type} [Field K] [NumberField K]
    (E : QuadEnv p K) (α β : NumberField.RingOfIntegers K) : ℤ :=
  E.c0 α * E.c1 β - E.c1 α * E.c0 β

private lemma QuadEnv.cross_mul {p : ℕ} {K : Type} [Field K] [NumberField K]
    (E : QuadEnv p K) (w α β : NumberField.RingOfIntegers K) :
    E.cross (w * α) (w * β) = E.normR w * E.cross α β := by
  conv_lhs =>
    rw [E.mkR_coords w, E.mkR_coords α, E.mkR_coords β, E.mkR_mul, E.mkR_mul]
    simp only [QuadEnv.cross, E.c0_mkR, E.c1_mkR]
  dsimp only [QuadEnv.normR, QuadEnv.cross]
  ring

/- Section 4: Form ideals and the Gauss bijection -/

private lemma ideal_span_singleton_mul_pair {R : Type*} [CommRing R] (w x y : R) :
    Ideal.span {w} * Ideal.span {x, y} = Ideal.span {w * x, w * y} := by
  apply le_antisymm
  · rw [Ideal.mul_le]
    intro a ha b hb
    rw [Ideal.mem_span_singleton] at ha
    rcases ha with ⟨r, rfl⟩
    let L : Ideal R := {
      carrier := {t | w * r * t ∈ Ideal.span {w * x, w * y}}
      zero_mem' := by simp
      add_mem' := fun {t₁ t₂} h₁ h₂ => by
        change w * r * (t₁ + t₂) ∈ Ideal.span {w * x, w * y}
        rw [mul_add]
        exact Ideal.add_mem _ h₁ h₂
      smul_mem' := fun s {t} ht => by
        change w * r * (s * t) ∈ Ideal.span {w * x, w * y}
        have : w * r * (s * t) = s * (w * r * t) := by ring
        rw [this]
        exact Ideal.mul_mem_left _ s ht
    }
    have hsub : Ideal.span {x, y} ≤ L := by
      rw [Ideal.span_le]
      rintro t (ht | ht)
      · rw [ht]
        change w * r * x ∈ Ideal.span {w * x, w * y}
        have : w * r * x = r * (w * x) := by ring
        rw [this]
        exact Ideal.mul_mem_left _ r (Ideal.subset_span (by simp))
      · rw [Set.mem_singleton_iff] at ht
        rw [ht]
        change w * r * y ∈ Ideal.span {w * x, w * y}
        have : w * r * y = r * (w * y) := by ring
        rw [this]
        exact Ideal.mul_mem_left _ r (Ideal.subset_span (by simp))
    exact hsub hb
  · rw [Ideal.span_le]
    rintro z (rfl | rfl)
    · exact Ideal.mul_mem_mul (Ideal.subset_span rfl) (Ideal.subset_span (by simp))
    · exact Ideal.mul_mem_mul (Ideal.subset_span rfl) (Ideal.subset_span (by simp))

private lemma mem_span_singleton_mul_iff {R : Type*} [CommRing R] (w : R) (I : Ideal R) (z : R) :
    z ∈ Ideal.span {w} * I ↔ ∃ t ∈ I, z = w * t := by
  constructor
  · intro hz
    let L : Ideal R := {
      carrier := {u | ∃ t ∈ I, u = w * t}
      zero_mem' := ⟨0, I.zero_mem, by ring⟩
      add_mem' := by
        rintro _ _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, rfl⟩
        exact ⟨t₁ + t₂, I.add_mem ht₁ ht₂, by ring⟩
      smul_mem' := by
        rintro r _ ⟨t, ht, rfl⟩
        exact ⟨r * t, I.mul_mem_left r ht, by simp [smul_eq_mul]; ring⟩
    }
    have hle : Ideal.span {w} * I ≤ L := by
      rw [Ideal.mul_le]
      intro a ha b hb
      rw [Ideal.mem_span_singleton] at ha
      rcases ha with ⟨r, rfl⟩
      exact ⟨r * b, I.mul_mem_left r hb, by ring⟩
    exact hle hz
  · rintro ⟨t, ht, rfl⟩
    exact Ideal.mul_mem_mul (Ideal.subset_span rfl) ht

private noncomputable def QuadEnv.formIdeal {p : ℕ} {K : Type} [Field K] [NumberField K]
    (E : QuadEnv p K) (a : ℕ) (b : ℤ) : Ideal (NumberField.RingOfIntegers K) :=
  Ideal.span {E.mkR (a : ℤ) 0, E.mkR ((b - 1) / 2) 1}

private lemma QuadEnv.b_odd {p a c : ℕ} {b : ℤ} (hp8 : p % 8 = 3)
    (hdisc : b ^ 2 + (p : ℤ) = 4 * (a : ℤ) * (c : ℤ)) :
    2 * ((b - 1) / 2) + 1 = b := by
  have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases hb2 with h0 | h1
  · have hsq := (int_sq_mod_four b).1 h0
    have hp4 : (p : ℤ) % 4 = 3 := by omega
    have h4 : (b ^ 2 + (p : ℤ)) % 4 = 0 := by
      rw [hdisc, mul_assoc]
      exact Int.mul_emod_right 4 _
    rw [Int.add_emod, hsq, hp4] at h4
    omega
  · omega

private lemma QuadEnv.normR_gen {p : ℕ} {K : Type} [Field K] [NumberField K]
    (E : QuadEnv p K) {a c : ℕ} {b : ℤ}
    (hdisc : b ^ 2 + (p : ℤ) = 4 * (a : ℤ) * (c : ℤ)) :
    E.normR (E.mkR ((b - 1) / 2) 1) = (a : ℤ) * (c : ℤ) := by
  have hodd := QuadEnv.b_odd E.hp8 hdisc
  have h4m : (4 : ℤ) * (E.m : ℤ) = (p : ℤ) + 1 := by exact_mod_cast E.four_m
  rw [E.normR_mkR]
  nlinarith

private lemma QuadEnv.mem_formIdeal_iff {p : ℕ} {K : Type} [Field K] [NumberField K]
    (E : QuadEnv p K) {a c : ℕ} {b : ℤ}
    (hdisc : b ^ 2 + (p : ℤ) = 4 * (a : ℤ) * (c : ℤ))
    (z : NumberField.RingOfIntegers K) :
    z ∈ E.formIdeal a b ↔
      ∃ u v : ℤ, z = E.mkR (u * (a : ℤ) + v * ((b - 1) / 2)) v := by
  let k : ℤ := (b - 1) / 2
  have hnormk : k ^ 2 + k + (E.m : ℤ) = (a : ℤ) * (c : ℤ) := by
    have h := E.normR_gen hdisc
    rw [E.normR_mkR] at h
    simpa [k] using h
  constructor
  · intro hz
    let L : Ideal (NumberField.RingOfIntegers K) := {
      carrier := {w | ∃ u v : ℤ, w = E.mkR (u * (a : ℤ) + v * k) v}
      zero_mem' := ⟨0, 0, by simp [E.mkR_zero]⟩
      add_mem' := by
        rintro _ _ ⟨u₁, v₁, rfl⟩ ⟨u₂, v₂, rfl⟩
        refine ⟨u₁ + u₂, v₁ + v₂, ?_⟩
        rw [E.mkR_add]
        congr 1; ring
      smul_mem' := by
        rintro w _ ⟨u, v, rfl⟩
        rw [smul_eq_mul, E.mkR_coords w, E.mkR_mul]
        refine ⟨E.c0 w * u - E.c1 w * k * u - E.c1 w * (c : ℤ) * v,
          E.c0 w * v + E.c1 w * (u * (a : ℤ) + v * k) + E.c1 w * v, ?_⟩
        congr 1
        linear_combination -E.c1 w * v * hnormk
    }
    have hsub : E.formIdeal a b ≤ L := by
      rw [QuadEnv.formIdeal, Ideal.span_le]
      rintro w (rfl | rfl)
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp [k]⟩
    exact hsub hz
  · rintro ⟨u, v, rfl⟩
    have heq : E.mkR (u * (a : ℤ) + v * k) v =
        E.mkR u 0 * E.mkR (a : ℤ) 0 + E.mkR v 0 * E.mkR k 1 := by
      rw [E.mkR_mul, E.mkR_mul, E.mkR_add]
      congr 1 <;> ring
    rw [heq]
    refine Ideal.add_mem _ ?_ ?_
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp [k]))

private lemma QuadEnv.formIdeal_ne_zero {p : ℕ} {K : Type} [Field K] [NumberField K]
    (E : QuadEnv p K) {a : ℕ} (ha : 0 < a) (b : ℤ) :
    E.formIdeal a b ≠ 0 := by
  intro h0
  have hmem : E.mkR (a : ℤ) 0 ∈ E.formIdeal a b := Ideal.subset_span (by simp)
  rw [h0, Ideal.zero_eq_bot, Ideal.mem_bot] at hmem
  rw [← E.mkR_zero] at hmem
  have := (E.mkR_inj hmem).1
  omega

private noncomputable def QuadEnv.formClass {p : ℕ} {K : Type} [Field K] [NumberField K]
    (E : QuadEnv p K) (a : ℕ) (ha : 0 < a) (b : ℤ) :
    ClassGroup (NumberField.RingOfIntegers K) :=
  ClassGroup.mk0 ⟨E.formIdeal a b, mem_nonZeroDivisors_of_ne_zero (E.formIdeal_ne_zero ha b)⟩

private lemma QuadEnv.formIdeal_shift {p : ℕ} {K : Type} [Field K] [NumberField K]
    (E : QuadEnv p K) {a c c' : ℕ} {b t : ℤ}
    (hdisc : b ^ 2 + (p : ℤ) = 4 * (a : ℤ) * (c : ℤ))
    (hdisc' : (b + 2 * (a : ℤ) * t) ^ 2 + (p : ℤ) = 4 * (a : ℤ) * (c' : ℤ)) :
    E.formIdeal a (b + 2 * (a : ℤ) * t) = E.formIdeal a b := by
  have hk : (b + 2 * (a : ℤ) * t - 1) / 2 = (b - 1) / 2 + t * (a : ℤ) := by
    have hodd := QuadEnv.b_odd E.hp8 hdisc
    have heq : b + 2 * (a : ℤ) * t - 1 = 2 * ((b - 1) / 2 + t * (a : ℤ)) := by linarith
    rw [heq, Int.mul_ediv_cancel_left _ (by decide)]
  ext z
  rw [E.mem_formIdeal_iff hdisc', E.mem_formIdeal_iff hdisc, hk]
  constructor
  · rintro ⟨u, v, rfl⟩
    refine ⟨u + v * t, v, ?_⟩
    congr 1; ring
  · rintro ⟨u, v, rfl⟩
    refine ⟨u - v * t, v, ?_⟩
    congr 1; ring

private lemma QuadEnv.formClass_swap {p : ℕ} {K : Type} [Field K] [NumberField K]
    (E : QuadEnv p K) {a c : ℕ} {b : ℤ} (ha : 0 < a) (hc : 0 < c)
    (hdisc : b ^ 2 + (p : ℤ) = 4 * (a : ℤ) * (c : ℤ)) :
    E.formClass a ha b = E.formClass c hc (-b) := by
  let k : ℤ := (b - 1) / 2
  have hodd : 2 * k + 1 = b := QuadEnv.b_odd E.hp8 hdisc
  have hkn : (-b - 1) / 2 = -(k + 1) := by omega
  have hnormk : k ^ 2 + k + (E.m : ℤ) = (a : ℤ) * (c : ℤ) := by
    have h := E.normR_gen hdisc
    rw [E.normR_mkR] at h
    simpa [k] using h
  have hdisc_neg : (-b) ^ 2 + (p : ℤ) = 4 * (c : ℤ) * (a : ℤ) := by linarith
  rw [QuadEnv.formClass, QuadEnv.formClass, ClassGroup.mk0_eq_mk0_iff]
  refine ⟨E.mkR (k + 1) (-1), E.mkR (a : ℤ) 0, ?_, ?_, ?_⟩
  · intro h0
    rw [← E.mkR_zero] at h0
    have := (E.mkR_inj h0).2
    omega
  · intro h0
    rw [← E.mkR_zero] at h0
    have := (E.mkR_inj h0).1
    omega
  · dsimp only
    rw [QuadEnv.formIdeal, QuadEnv.formIdeal, ideal_span_singleton_mul_pair,
      ideal_span_singleton_mul_pair]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro z (rfl | rfl)
      · have h1 : E.mkR (k + 1) (-1) * E.mkR (a : ℤ) 0 =
            -(E.mkR (a : ℤ) 0 * E.mkR ((-b - 1) / 2) 1) := by
          rw [hkn, E.mkR_mul, E.mkR_mul, E.mkR_neg]
          congr 1 <;> ring
        rw [h1]
        exact Submodule.neg_mem _ (Ideal.subset_span (by simp))
      · have h2 : E.mkR (k + 1) (-1) * E.mkR k 1 = E.mkR (a : ℤ) 0 * E.mkR (c : ℤ) 0 := by
          rw [E.mkR_mul, E.mkR_mul]
          congr 1 <;> nlinarith
        change E.mkR (k + 1) (-1) * E.mkR k 1 ∈ _
        rw [h2]
        exact Ideal.subset_span (by simp)
    · rw [Ideal.span_le]
      rintro z (rfl | rfl)
      · have h2 : E.mkR (a : ℤ) 0 * E.mkR (c : ℤ) 0 = E.mkR (k + 1) (-1) * E.mkR k 1 := by
          rw [E.mkR_mul, E.mkR_mul]
          congr 1 <;> nlinarith
        rw [h2]
        exact Ideal.subset_span (by simp [k])
      · have h1 : E.mkR (a : ℤ) 0 * E.mkR ((-b - 1) / 2) 1 =
            -(E.mkR (k + 1) (-1) * E.mkR (a : ℤ) 0) := by
          rw [hkn, E.mkR_mul, E.mkR_mul, E.mkR_neg]
          congr 1 <;> ring
        rw [h1]
        exact Submodule.neg_mem _ (Ideal.subset_span (by simp))

private lemma QuadEnv.reduce_form {p : ℕ} {K : Type} [Field K] [NumberField K]
    (E : QuadEnv p K) :
    ∀ a : ℕ, ∀ (ha : 0 < a) (b : ℤ) (c : ℕ), 0 < c →
      b ^ 2 + (p : ℤ) = 4 * (a : ℤ) * (c : ℤ) →
      ∃ t ∈ redSet p, ∃ ht : 0 < t.1, E.formClass a ha b = E.formClass t.1 ht t.2.1 := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro ha b c hc hdisc
    have hp3 : 3 ≤ p := by have := E.hp8; omega
    let twoA : ℤ := 2 * (a : ℤ)
    have htwoA_pos : 0 < twoA := by dsimp [twoA]; omega
    let b' : ℤ := (b + (a : ℤ) - 1) % twoA - ((a : ℤ) - 1)
    have hb'_lo : -(a : ℤ) < b' := by
      have h0 : 0 ≤ (b + (a : ℤ) - 1) % twoA := Int.emod_nonneg _ (ne_of_gt htwoA_pos)
      dsimp only [b']
      omega
    have hb'_hi : b' ≤ (a : ℤ) := by
      have hlt : (b + (a : ℤ) - 1) % twoA < twoA := Int.emod_lt_of_pos _ htwoA_pos
      dsimp only [b', twoA] at hlt ⊢
      omega
    let t : ℤ := -((b + (a : ℤ) - 1) / twoA)
    have hb'_eq : b' = b + 2 * (a : ℤ) * t := by
      have hdiv := Int.emod_add_mul_ediv (b + (a : ℤ) - 1) twoA
      dsimp only [b', t, twoA] at hdiv ⊢
      linarith
    let c'Z : ℤ := (c : ℤ) + b * t + (a : ℤ) * t ^ 2
    have hdisc'Z : b' ^ 2 + (p : ℤ) = 4 * (a : ℤ) * c'Z := by
      rw [hb'_eq]
      dsimp only [c'Z]
      linarith
    have hc'Z_pos : 0 < c'Z := by
      have hpZ : (0 : ℤ) < (p : ℤ) := by have := E.hp.pos; omega
      have haZ : (0 : ℤ) < (a : ℤ) := by omega
      nlinarith [sq_nonneg b']
    let c' : ℕ := c'Z.toNat
    have hc'_eq : (c' : ℤ) = c'Z := Int.toNat_of_nonneg (le_of_lt hc'Z_pos)
    have hc'_pos : 0 < c' := by omega
    have hdisc' : b' ^ 2 + (p : ℤ) = 4 * (a : ℤ) * (c' : ℤ) := by rw [hc'_eq]; exact hdisc'Z
    have hshift : E.formClass a ha b = E.formClass a ha b' := by
      rw [QuadEnv.formClass, QuadEnv.formClass]
      congr 1
      apply Subtype.ext
      dsimp only
      rw [hb'_eq]
      exact (E.formIdeal_shift hdisc (hb'_eq ▸ hdisc')).symm
    by_cases hca : c' < a
    · have hswap : E.formClass a ha b' = E.formClass c' hc'_pos (-b') :=
        E.formClass_swap ha hc'_pos hdisc'
      have hdisc_sw : (-b') ^ 2 + (p : ℤ) = 4 * (c' : ℤ) * (a : ℤ) := by linarith
      obtain ⟨r, hr_mem, hr_pos, hr_eq⟩ := ih c' hca hc'_pos (-b') a ha hdisc_sw
      exact ⟨r, hr_mem, hr_pos, hshift.trans (hswap.trans hr_eq)⟩
    · by_cases heq_ac : a = c'
      · by_cases hb'0 : 0 ≤ b'
        · have hred : IsReduced p a b' c' := ⟨ha, hdisc', hb'_lo, hb'_hi, by omega, fun _ => hb'0⟩
          have hmem : (a, b', c') ∈ redSet p := (mem_redSet_iff hp3).mpr hred
          exact ⟨(a, b', c'), hmem, ha, hshift⟩
        · have hswap : E.formClass a ha b' = E.formClass c' hc'_pos (-b') :=
            E.formClass_swap ha hc'_pos hdisc'
          have hred : IsReduced p c' (-b') a :=
            ⟨hc'_pos, by linarith, by omega, by omega, by omega, fun _ => by omega⟩
          have hmem : (c', -b', a) ∈ redSet p := (mem_redSet_iff hp3).mpr hred
          exact ⟨(c', -b', a), hmem, hc'_pos, hshift.trans hswap⟩
      · have hred : IsReduced p a b' c' :=
          ⟨ha, hdisc', hb'_lo, hb'_hi, by omega, fun h => absurd h heq_ac⟩
        have hmem : (a, b', c') ∈ redSet p := (mem_redSet_iff hp3).mpr hred
        exact ⟨(a, b', c'), hmem, ha, hshift⟩

private lemma QuadEnv.ideal_to_formClass {p : ℕ} {K : Type} [Field K] [NumberField K]
    (E : QuadEnv p K) (I : Ideal (NumberField.RingOfIntegers K)) (hI : I ≠ 0) :
    ∃ (a c : ℕ) (ha : 0 < a) (b : ℤ), 0 < c ∧
      b ^ 2 + (p : ℤ) = 4 * (a : ℤ) * (c : ℤ) ∧
      ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩ = E.formClass a ha b := by
  have hex_z : ∃ z ∈ I, z ≠ 0 := by
    by_contra h
    push Not at h
    apply hI
    rw [Ideal.zero_eq_bot]
    ext w
    simp only [Ideal.mem_bot]
    exact ⟨fun hw => h w hw, fun hw => hw ▸ I.zero_mem⟩
  obtain ⟨z₀, hz₀I, hz₀ne⟩ := hex_z
  have hnorm_pos : 0 < E.normR z₀ := E.normR_pos hz₀ne
  have hnorm_mem : E.mkR (E.normR z₀) 0 ∈ I := by
    have hconj0 : E.mkR (E.c0 z₀ + E.c1 z₀) (-E.c1 z₀) * E.mkR (E.c0 z₀) (E.c1 z₀) =
        E.mkR (E.normR z₀) 0 := by
      rw [E.mkR_mul]
      congr 1
      · dsimp only [QuadEnv.normR]; ring
      · ring
    have hconj : E.mkR (E.c0 z₀ + E.c1 z₀) (-E.c1 z₀) * z₀ = E.mkR (E.normR z₀) 0 := by
      rw [← E.mkR_coords z₀] at hconj0
      exact hconj0
    rw [← hconj]
    exact Ideal.mul_mem_left I _ hz₀I
  have hex_v : ∃ v : ℕ, 0 < v ∧ ∃ u : ℤ, E.mkR u (v : ℤ) ∈ I := by
    refine ⟨(E.normR z₀).toNat, by omega, 0, ?_⟩
    have hmul : E.mkR 0 1 * E.mkR (E.normR z₀) 0 = E.mkR 0 (E.normR z₀) := by
      rw [E.mkR_mul]; congr 1 <;> ring
    have heq : ((E.normR z₀).toNat : ℤ) = E.normR z₀ := Int.toNat_of_nonneg (le_of_lt hnorm_pos)
    rw [heq, ← hmul]
    exact Ideal.mul_mem_left I _ hnorm_mem
  let d : ℕ := Nat.find hex_v
  have hd_spec : 0 < d ∧ ∃ u : ℤ, E.mkR u (d : ℤ) ∈ I := Nat.find_spec hex_v
  have hd_pos : 0 < d := hd_spec.1
  obtain ⟨u₀, hu₀I⟩ := hd_spec.2
  have hd_dvd_c1 : ∀ z ∈ I, (d : ℤ) ∣ E.c1 z := by
    intro z hzI
    let q : ℤ := E.c1 z / (d : ℤ)
    let r : ℤ := E.c1 z % (d : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
    have hrlt : r < (d : ℤ) := Int.emod_lt_of_pos _ (by omega)
    have hrem_mem : z - E.mkR q 0 * E.mkR u₀ (d : ℤ) ∈ I :=
      I.sub_mem hzI (Ideal.mul_mem_left I _ hu₀I)
    have hrem_eq : z - E.mkR q 0 * E.mkR u₀ (d : ℤ) = E.mkR (E.c0 z - q * u₀) r := by
      conv_lhs => rw [E.mkR_coords z, E.mkR_mul, E.mkR_sub]
      congr 1
      · ring
      · have hdiv := Int.emod_add_mul_ediv (E.c1 z) (d : ℤ)
        dsimp only [q, r] at hdiv ⊢
        linarith
    rw [hrem_eq] at hrem_mem
    have hr_zero : r = 0 := by
      by_contra hne
      have hrN : 0 < r.toNat := by omega
      have hltN : r.toNat < d := by omega
      have hmemN : E.mkR (E.c0 z - q * u₀) (r.toNat : ℤ) ∈ I := by
        simpa [Int.toNat_of_nonneg hr0] using hrem_mem
      exact Nat.find_min hex_v hltN ⟨hrN, E.c0 z - q * u₀, hmemN⟩
    exact Int.dvd_of_emod_eq_zero hr_zero
  have hd_dvd_c0 : ∀ z ∈ I, (d : ℤ) ∣ E.c0 z := by
    intro z hzI
    have hωz : E.mkR 0 1 * z ∈ I := Ideal.mul_mem_left I _ hzI
    have hc1ω : E.c1 (E.mkR 0 1 * z) = E.c0 z + E.c1 z := by
      conv_lhs => rw [E.mkR_coords z, E.mkR_mul, E.c1_mkR]
      ring
    have hd1 : (d : ℤ) ∣ E.c0 z + E.c1 z := hc1ω ▸ hd_dvd_c1 _ hωz
    have hd2 : (d : ℤ) ∣ E.c1 z := hd_dvd_c1 z hzI
    exact (Int.dvd_add_left hd2).mp hd1
  let k : ℤ := u₀ / (d : ℤ)
  have hu₀_eq : u₀ = (d : ℤ) * k := by
    have hdvd : (d : ℤ) ∣ u₀ := by simpa [E.c0_mkR] using hd_dvd_c0 _ hu₀I
    have := Int.mul_ediv_cancel' hdvd
    exact this.symm
  have hnormk_pos : 0 < E.normR (E.mkR k 1) := by
    refine E.normR_pos ?_
    intro h0
    rw [← E.mkR_zero] at h0
    have := (E.mkR_inj h0).2
    omega
  have hex_a : ∃ a : ℕ, 0 < a ∧ E.mkR ((d : ℤ) * (a : ℤ)) 0 ∈ I := by
    refine ⟨(E.normR (E.mkR k 1)).toNat, by omega, ?_⟩
    have hmul : E.mkR (k + 1) (-1) * E.mkR u₀ (d : ℤ) =
        E.mkR ((d : ℤ) * E.normR (E.mkR k 1)) 0 := by
      rw [hu₀_eq, E.mkR_mul, E.normR_mkR]
      congr 1 <;> ring
    have heq : ((E.normR (E.mkR k 1)).toNat : ℤ) = E.normR (E.mkR k 1) :=
      Int.toNat_of_nonneg (le_of_lt hnormk_pos)
    rw [heq, ← hmul]
    exact Ideal.mul_mem_left I _ hu₀I
  let a : ℕ := Nat.find hex_a
  have ha_spec : 0 < a ∧ E.mkR ((d : ℤ) * (a : ℤ)) 0 ∈ I := Nat.find_spec hex_a
  have ha_pos : 0 < a := ha_spec.1
  have ha_mem : E.mkR ((d : ℤ) * (a : ℤ)) 0 ∈ I := ha_spec.2
  have ha_dvd_int : ∀ x : ℤ, E.mkR ((d : ℤ) * x) 0 ∈ I → (a : ℤ) ∣ x := by
    intro x hxI
    let q : ℤ := x / (a : ℤ)
    let r : ℤ := x % (a : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
    have hrlt : r < (a : ℤ) := Int.emod_lt_of_pos _ (by omega)
    have hrem : E.mkR ((d : ℤ) * x) 0 - E.mkR q 0 * E.mkR ((d : ℤ) * (a : ℤ)) 0 ∈ I :=
      I.sub_mem hxI (Ideal.mul_mem_left I _ ha_mem)
    have hrem_eq : E.mkR ((d : ℤ) * x) 0 - E.mkR q 0 * E.mkR ((d : ℤ) * (a : ℤ)) 0 =
        E.mkR ((d : ℤ) * r) 0 := by
      rw [E.mkR_mul, E.mkR_sub]
      congr 1
      · have hdiv := Int.emod_add_mul_ediv x (a : ℤ)
        dsimp only [q, r] at hdiv ⊢
        nlinarith
      · ring
    rw [hrem_eq] at hrem
    have hr_zero : r = 0 := by
      by_contra hne
      have hrN : 0 < r.toNat := by omega
      have hltN : r.toNat < a := by omega
      have hmemN : E.mkR ((d : ℤ) * (r.toNat : ℤ)) 0 ∈ I := by
        simpa [Int.toNat_of_nonneg hr0] using hrem
      exact Nat.find_min hex_a hltN ⟨hrN, hmemN⟩
    exact Int.dvd_of_emod_eq_zero hr_zero
  have ha_dvd_norm : (a : ℤ) ∣ E.normR (E.mkR k 1) := by
    apply ha_dvd_int
    have hmul : E.mkR (k + 1) (-1) * E.mkR u₀ (d : ℤ) =
        E.mkR ((d : ℤ) * E.normR (E.mkR k 1)) 0 := by
      rw [hu₀_eq, E.mkR_mul, E.normR_mkR]
      congr 1 <;> ring
    rw [← hmul]
    exact Ideal.mul_mem_left I _ hu₀I
  let cZ : ℤ := E.normR (E.mkR k 1) / (a : ℤ)
  have hacZ : (a : ℤ) * cZ = E.normR (E.mkR k 1) := Int.mul_ediv_cancel' ha_dvd_norm
  have hcZ_pos : 0 < cZ := by
    have haZ : (0 : ℤ) < (a : ℤ) := by omega
    nlinarith
  let c : ℕ := cZ.toNat
  have hc_eq : (c : ℤ) = cZ := Int.toNat_of_nonneg (le_of_lt hcZ_pos)
  have hc_pos : 0 < c := by omega
  let b : ℤ := 2 * k + 1
  have hdisc : b ^ 2 + (p : ℤ) = 4 * (a : ℤ) * (c : ℤ) := by
    have h4m : (4 : ℤ) * (E.m : ℤ) = (p : ℤ) + 1 := by exact_mod_cast E.four_m
    rw [E.normR_mkR] at hacZ
    rw [hc_eq]
    dsimp only [b]
    nlinarith
  have hI_eq : Ideal.span {(1 : NumberField.RingOfIntegers K)} * I =
      Ideal.span {E.mkR (d : ℤ) 0} * E.formIdeal a b := by
    rw [Ideal.span_singleton_one, Ideal.top_mul, QuadEnv.formIdeal, ideal_span_singleton_mul_pair]
    apply le_antisymm
    · intro z hzI
      obtain ⟨x, hx⟩ := hd_dvd_c0 z hzI
      obtain ⟨y, hy⟩ := hd_dvd_c1 z hzI
      have hdiff : E.mkR ((d : ℤ) * (x - y * k)) 0 ∈ I := by
        have h1 : z - E.mkR y 0 * E.mkR u₀ (d : ℤ) ∈ I :=
          I.sub_mem hzI (Ideal.mul_mem_left I _ hu₀I)
        have h2 : z - E.mkR y 0 * E.mkR u₀ (d : ℤ) = E.mkR ((d : ℤ) * (x - y * k)) 0 := by
          conv_lhs => rw [E.mkR_coords z, hx, hy, hu₀_eq, E.mkR_mul, E.mkR_sub]
          congr 1 <;> ring
        rwa [← h2]
      obtain ⟨u, hu⟩ := ha_dvd_int _ hdiff
      have hz_decomp : z = E.mkR u 0 * (E.mkR (d : ℤ) 0 * E.mkR (a : ℤ) 0) +
          E.mkR y 0 * (E.mkR (d : ℤ) 0 * E.mkR ((b - 1) / 2) 1) := by
        have hbk : (b - 1) / 2 = k := by dsimp [b]; omega
        rw [hbk]
        conv_lhs => rw [E.mkR_coords z, hx, hy]
        rw [E.mkR_mul, E.mkR_mul, E.mkR_mul, E.mkR_mul, E.mkR_add]
        congr 1
        · nlinarith
        · ring
      rw [hz_decomp]
      refine Ideal.add_mem _ ?_ ?_
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · rw [Ideal.span_le]
      rintro z (rfl | rfl)
      · have h1 : E.mkR (d : ℤ) 0 * E.mkR (a : ℤ) 0 = E.mkR ((d : ℤ) * (a : ℤ)) 0 := by
          rw [E.mkR_mul]; simp
        rw [h1]
        exact ha_mem
      · have hbk : (b - 1) / 2 = k := by dsimp [b]; omega
        have h2 : E.mkR (d : ℤ) 0 * E.mkR ((b - 1) / 2) 1 = E.mkR u₀ (d : ℤ) := by
          rw [hbk, hu₀_eq, E.mkR_mul]; congr 1 <;> ring
        rw [h2]
        exact hu₀I
  refine ⟨a, c, ha_pos, b, hc_pos, hdisc, ?_⟩
  rw [QuadEnv.formClass, ClassGroup.mk0_eq_mk0_iff]
  refine ⟨1, E.mkR (d : ℤ) 0, one_ne_zero, ?_, hI_eq⟩
  intro h0
  rw [← E.mkR_zero] at h0
  have := (E.mkR_inj h0).1
  omega

private lemma QuadEnv.formClass_injective {p : ℕ} {K : Type} [Field K] [NumberField K]
    (E : QuadEnv p K) {a₁ c₁ a₂ c₂ : ℕ} {b₁ b₂ : ℤ}
    (hr₁ : IsReduced p a₁ b₁ c₁) (hr₂ : IsReduced p a₂ b₂ c₂)
    (heq : E.formClass a₁ hr₁.1 b₁ = E.formClass a₂ hr₂.1 b₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  rw [QuadEnv.formClass, QuadEnv.formClass, ClassGroup.mk0_eq_mk0_iff] at heq
  obtain ⟨x, y, hxne, hyne, hId⟩ := heq
  dsimp only at hId
  let k₁ : ℤ := (b₁ - 1) / 2
  let k₂ : ℤ := (b₂ - 1) / 2
  let e₁ := E.mkR (a₁ : ℤ) 0
  let f₁ := E.mkR k₁ 1
  let e₂ := E.mkR (a₂ : ℤ) 0
  let f₂ := E.mkR k₂ 1
  have hmem_mul : ∀ {z : NumberField.RingOfIntegers K} {a c : ℕ} {b : ℤ}
      (hdisc : b ^ 2 + (p : ℤ) = 4 * (a : ℤ) * (c : ℤ))
      (w : NumberField.RingOfIntegers K),
      z ∈ Ideal.span {w} * E.formIdeal a b →
      ∃ u v : ℤ, z = w * E.mkR (u * (a : ℤ) + v * ((b - 1) / 2)) v := by
    intro z a c b hdisc w hz
    rcases (mem_span_singleton_mul_iff w (E.formIdeal a b) z).mp hz with ⟨t, ht, rfl⟩
    obtain ⟨u, v, rfl⟩ := (E.mem_formIdeal_iff hdisc t).mp ht
    exact ⟨u, v, rfl⟩
  have hxe1 : x * e₁ ∈ Ideal.span {y} * E.formIdeal a₂ b₂ := by
    rw [← hId]
    exact Ideal.mul_mem_mul (Ideal.subset_span rfl) (Ideal.subset_span (by simp [e₁]))
  have hxf1 : x * f₁ ∈ Ideal.span {y} * E.formIdeal a₂ b₂ := by
    rw [← hId]
    exact Ideal.mul_mem_mul (Ideal.subset_span rfl) (Ideal.subset_span (by simp [f₁, k₁]))
  have hye2 : y * e₂ ∈ Ideal.span {x} * E.formIdeal a₁ b₁ := by
    rw [hId]
    exact Ideal.mul_mem_mul (Ideal.subset_span rfl) (Ideal.subset_span (by simp [e₂]))
  have hyf2 : y * f₂ ∈ Ideal.span {x} * E.formIdeal a₁ b₁ := by
    rw [hId]
    exact Ideal.mul_mem_mul (Ideal.subset_span rfl) (Ideal.subset_span (by simp [f₂, k₂]))
  obtain ⟨p₁, r₁, hp1r1⟩ := hmem_mul hr₂.2.1 y hxe1
  obtain ⟨q₁, s₁, hq1s1⟩ := hmem_mul hr₂.2.1 y hxf1
  obtain ⟨p₂, r₂, hp2r2⟩ := hmem_mul hr₁.2.1 x hye2
  obtain ⟨q₂, s₂, hq2s2⟩ := hmem_mul hr₁.2.1 x hyf2
  have hlin1 : ∀ u v : ℤ, E.mkR (u * (a₁ : ℤ) + v * k₁) v =
      E.mkR u 0 * e₁ + E.mkR v 0 * f₁ := by
    intro u v; simp only [e₁, f₁, E.mkR_mul, E.mkR_add]; congr 1 <;> ring
  have hlin2 : ∀ u v : ℤ, E.mkR (u * (a₂ : ℤ) + v * k₂) v =
      E.mkR u 0 * e₂ + E.mkR v 0 * f₂ := by
    intro u v; simp only [e₂, f₂, E.mkR_mul, E.mkR_add]; congr 1 <;> ring
  have hxe1' : x * e₁ = y * (E.mkR p₁ 0 * e₂ + E.mkR r₁ 0 * f₂) := by
    simpa only [k₂, hlin2] using hp1r1
  have hxf1' : x * f₁ = y * (E.mkR q₁ 0 * e₂ + E.mkR s₁ 0 * f₂) := by
    simpa only [k₂, hlin2] using hq1s1
  have hye2' : y * e₂ = x * (E.mkR p₂ 0 * e₁ + E.mkR r₂ 0 * f₁) := by
    simpa only [k₁, hlin1] using hp2r2
  have hyf2' : y * f₂ = x * (E.mkR q₂ 0 * e₁ + E.mkR s₂ 0 * f₁) := by
    simpa only [k₁, hlin1] using hq2s2
  have hcross1 : E.cross (x * e₁) (x * f₁) = E.normR x * (a₁ : ℤ) := by
    rw [E.cross_mul]
    simp [QuadEnv.cross, e₁, f₁, E.c0_mkR, E.c1_mkR]
  have hcross1' : E.cross (x * e₁) (x * f₁) = E.normR y * (p₁ * s₁ - q₁ * r₁) * (a₂ : ℤ) := by
    rw [hp1r1, hq1s1, E.cross_mul]
    simp only [QuadEnv.cross, E.c0_mkR, E.c1_mkR]
    ring
  have hcross2 : E.cross (y * e₂) (y * f₂) = E.normR y * (a₂ : ℤ) := by
    rw [E.cross_mul]
    simp [QuadEnv.cross, e₂, f₂, E.c0_mkR, E.c1_mkR]
  have hcross2' : E.cross (y * e₂) (y * f₂) = E.normR x * (p₂ * s₂ - q₂ * r₂) * (a₁ : ℤ) := by
    rw [hp2r2, hq2s2, E.cross_mul]
    simp only [QuadEnv.cross, E.c0_mkR, E.c1_mkR]
    ring
  have hNx : 0 < E.normR x := E.normR_pos hxne
  have hNy : 0 < E.normR y := E.normR_pos hyne
  have ha1Z : (0 : ℤ) < (a₁ : ℤ) := by have := hr₁.1; omega
  have ha2Z : (0 : ℤ) < (a₂ : ℤ) := by have := hr₂.1; omega
  have hdet_prod : (p₁ * s₁ - q₁ * r₁) * (p₂ * s₂ - q₂ * r₂) = 1 := by
    have heq1 : E.normR x * (a₁ : ℤ) = E.normR y * (p₁ * s₁ - q₁ * r₁) * (a₂ : ℤ) :=
      hcross1.symm.trans hcross1'
    have heq2 : E.normR y * (a₂ : ℤ) = E.normR x * (p₂ * s₂ - q₂ * r₂) * (a₁ : ℤ) :=
      hcross2.symm.trans hcross2'
    have hmul : E.normR x * (a₁ : ℤ) * (E.normR y * (a₂ : ℤ)) *
        ((p₁ * s₁ - q₁ * r₁) * (p₂ * s₂ - q₂ * r₂) - 1) = 0 := by
      linear_combination (E.normR y * (a₂ : ℤ)) * (-heq1) +
        (E.normR y * (p₁ * s₁ - q₁ * r₁) * (a₂ : ℤ)) * (-heq2)
    have hpos : 0 < E.normR x * (a₁ : ℤ) * (E.normR y * (a₂ : ℤ)) := by positivity
    rcases mul_eq_zero.mp hmul with h0 | h0
    · linarith
    · linarith
  have hdet1 : p₁ * s₁ - q₁ * r₁ = 1 := by
    have heq1 : E.normR x * (a₁ : ℤ) = E.normR y * (p₁ * s₁ - q₁ * r₁) * (a₂ : ℤ) :=
      hcross1.symm.trans hcross1'
    have hpos_det : 0 < p₁ * s₁ - q₁ * r₁ := by
      by_contra hle
      push Not at hle
      have hNya : 0 < E.normR y * (a₂ : ℤ) := by positivity
      have hNxa : 0 < E.normR x * (a₁ : ℤ) := by positivity
      have hle0 : (E.normR y * (a₂ : ℤ)) * (p₁ * s₁ - q₁ * r₁) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt hNya) hle
      linarith
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet_prod with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h1
    · omega
  have hscale : E.normR x * (a₁ : ℤ) = E.normR y * (a₂ : ℤ) := by
    have heq1 := hcross1.symm.trans hcross1'
    rw [hdet1, mul_one] at heq1
    exact heq1
  have hnorm_form : ∀ {a c : ℕ} {b : ℤ} (hdisc : b ^ 2 + (p : ℤ) = 4 * (a : ℤ) * (c : ℤ))
      (u v : ℤ),
      E.normR (E.mkR (u * (a : ℤ) + v * ((b - 1) / 2)) v) =
        (a : ℤ) * ((a : ℤ) * u ^ 2 + b * u * v + (c : ℤ) * v ^ 2) := by
    intro a c b hdisc u v
    have hodd := QuadEnv.b_odd E.hp8 hdisc
    have hnormk := E.normR_gen hdisc
    rw [E.normR_mkR] at hnormk ⊢
    linear_combination v ^ 2 * hnormk + u * v * (a : ℤ) * hodd
  have hQeq : ∀ u v : ℤ,
      (a₁ : ℤ) * u ^ 2 + b₁ * u * v + (c₁ : ℤ) * v ^ 2 =
      (a₂ : ℤ) * (p₁ * u + q₁ * v) ^ 2 + b₂ * (p₁ * u + q₁ * v) * (r₁ * u + s₁ * v) +
        (c₂ : ℤ) * (r₁ * u + s₁ * v) ^ 2 := by
    intro u v
    have hmul_eq : x * E.mkR (u * (a₁ : ℤ) + v * k₁) v =
        y * E.mkR ((p₁ * u + q₁ * v) * (a₂ : ℤ) + (r₁ * u + s₁ * v) * k₂) (r₁ * u + s₁ * v) := by
      rw [hlin1, hlin2]
      calc x * (E.mkR u 0 * e₁ + E.mkR v 0 * f₁)
          = E.mkR u 0 * (x * e₁) + E.mkR v 0 * (x * f₁) := by ring
        _ = E.mkR u 0 * (y * (E.mkR p₁ 0 * e₂ + E.mkR r₁ 0 * f₂)) +
              E.mkR v 0 * (y * (E.mkR q₁ 0 * e₂ + E.mkR s₁ 0 * f₂)) := by rw [hxe1', hxf1']
        _ = y * ((E.mkR u 0 * E.mkR p₁ 0 + E.mkR v 0 * E.mkR q₁ 0) * e₂ +
              (E.mkR u 0 * E.mkR r₁ 0 + E.mkR v 0 * E.mkR s₁ 0) * f₂) := by ring
        _ = y * (E.mkR (p₁ * u + q₁ * v) 0 * e₂ + E.mkR (r₁ * u + s₁ * v) 0 * f₂) := by
              have h1 : E.mkR u 0 * E.mkR p₁ 0 + E.mkR v 0 * E.mkR q₁ 0 =
                  E.mkR (p₁ * u + q₁ * v) 0 := by
                rw [E.mkR_mul, E.mkR_mul, E.mkR_add]; congr 1 <;> ring
              have h2 : E.mkR u 0 * E.mkR r₁ 0 + E.mkR v 0 * E.mkR s₁ 0 =
                  E.mkR (r₁ * u + s₁ * v) 0 := by
                rw [E.mkR_mul, E.mkR_mul, E.mkR_add]; congr 1 <;> ring
              rw [h1, h2]
    have hN := congrArg E.normR hmul_eq
    rw [E.normR_mul, E.normR_mul, hnorm_form hr₁.2.1 u v, hnorm_form hr₂.2.1] at hN
    have hpos : 0 < E.normR x * (a₁ : ℤ) := by positivity
    rw [← mul_assoc, ← mul_assoc, ← hscale] at hN
    exact mul_left_cancel₀ (ne_of_gt hpos) hN
  exact reduced_unique hr₁ hr₂ hdet1 hQeq

private theorem QuadEnv.classNumber_eq_redSet_card {p : ℕ} {K : Type} [Field K] [NumberField K]
    (E : QuadEnv p K) :
    NumberField.classNumber K = (redSet p).card := by
  have hp3 : 3 ≤ p := by have := E.hp8; omega
  let f : {t : ℕ × ℤ × ℕ // t ∈ redSet p} → ClassGroup (NumberField.RingOfIntegers K) :=
    fun t => E.formClass t.1.1 ((mem_redSet_iff hp3).mp t.2).1 t.1.2.1
  have hbij : Function.Bijective f := by
    constructor
    · intro t₁ t₂ hEq
      have hr₁ := (mem_redSet_iff hp3).mp t₁.2
      have hr₂ := (mem_redSet_iff hp3).mp t₂.2
      obtain ⟨ha, hb, hc⟩ := E.formClass_injective hr₁ hr₂ hEq
      exact Subtype.ext (Prod.ext ha (Prod.ext hb hc))
    · intro cl
      obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective cl
      have hIne : (I : Ideal (NumberField.RingOfIntegers K)) ≠ 0 :=
        nonZeroDivisors.ne_zero I.2
      obtain ⟨a, c, ha, b, hc, hdisc, hcl⟩ := E.ideal_to_formClass I.1 hIne
      obtain ⟨r, hr_mem, hr_pos, hr_eq⟩ := E.reduce_form a ha b c hc hdisc
      refine ⟨⟨r, hr_mem⟩, ?_⟩
      dsimp only [f]
      rw [← hr_eq, ← hcl]
  have hcard := Fintype.card_of_bijective hbij
  rw [Fintype.card_coe] at hcard
  exact hcard.symm

/- Section 5: Equivalence of the nested List.foldl and (redSet p).card -/

private def rowTerm (p a b : ℕ) : ℕ :=
  let t := p + b * b
  let c := t / (4 * a)
  if t % (4 * a) = 0 ∧ a ≤ c then
    if b = 0 ∨ b = a ∨ a = c then 1 else 2
  else 0

private lemma foldl_add_eq_sum {α : Type*} (f : α → ℕ) :
    ∀ (l : List α) (init : ℕ),
      l.foldl (fun s x => s + f x) init = init + (l.map f).sum := by
  intro l
  induction l with
  | nil => intro init; simp
  | cons x xs ih =>
    intro init
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

private lemma list_range_map_sum (f : ℕ → ℕ) (N : ℕ) :
    ((List.range N).map f).sum = ∑ i ∈ Finset.range N, f i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Finset.sum_range_succ]

private lemma foldl_count_eq_double_sum (p : ℕ) :
    (List.range (Nat.sqrt (p / 3))).foldl (fun total i =>
      let a := i + 1
      (List.range (a + 1)).foldl (fun s b =>
        let t := p + b * b
        let c := t / (4 * a)
        if t % (4 * a) = 0 ∧ a ≤ c then
          if b = 0 ∨ b = a ∨ a = c then s + 1 else s + 2
        else s) total) 0 =
    ∑ a ∈ Finset.Icc 1 (Nat.sqrt (p / 3)), ∑ b ∈ Finset.range (a + 1), rowTerm p a b := by
  have hinner : ∀ (a init : ℕ),
      (List.range (a + 1)).foldl (fun s b =>
        let t := p + b * b
        let c := t / (4 * a)
        if t % (4 * a) = 0 ∧ a ≤ c then
          if b = 0 ∨ b = a ∨ a = c then s + 1 else s + 2
        else s) init =
      init + ∑ b ∈ Finset.range (a + 1), rowTerm p a b := by
    intro a init
    have hfn : (fun s b =>
        let t := p + b * b
        let c := t / (4 * a)
        if t % (4 * a) = 0 ∧ a ≤ c then
          if b = 0 ∨ b = a ∨ a = c then s + 1 else s + 2
        else s) = (fun s b => s + rowTerm p a b) := by
      funext s b
      dsimp only [rowTerm]
      split_ifs <;> omega
    rw [hfn, foldl_add_eq_sum, list_range_map_sum]
  have houter : (fun total i =>
      let a := i + 1
      (List.range (a + 1)).foldl (fun s b =>
        let t := p + b * b
        let c := t / (4 * a)
        if t % (4 * a) = 0 ∧ a ≤ c then
          if b = 0 ∨ b = a ∨ a = c then s + 1 else s + 2
        else s) total) =
      (fun total i => total + ∑ b ∈ Finset.range (i + 1 + 1), rowTerm p (i + 1) b) := by
    funext total i
    exact hinner (i + 1) total
  rw [houter, foldl_add_eq_sum, zero_add, list_range_map_sum]
  refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
  · intro i hi
    have := Finset.mem_range.mp hi
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i₁ _ i₂ _ h; omega
  · intro a ha
    rcases Finset.mem_Icc.mp ha with ⟨h1, h2⟩
    exact ⟨a - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i _; rfl

private lemma double_sum_eq_redSet_card {p : ℕ} (hp : 3 ≤ p) :
    (∑ a ∈ Finset.Icc 1 (Nat.sqrt (p / 3)), ∑ b ∈ Finset.range (a + 1), rowTerm p a b) =
      (redSet p).card := by
  let idx := (Finset.Icc 1 (Nat.sqrt (p / 3))).sigma (fun a => Finset.range (a + 1))
  have hsig : (∑ a ∈ Finset.Icc 1 (Nat.sqrt (p / 3)), ∑ b ∈ Finset.range (a + 1), rowTerm p a b) =
      ∑ ab ∈ idx, rowTerm p ab.1 ab.2 :=
    (Finset.sum_sigma (Finset.Icc 1 (Nat.sqrt (p / 3))) (fun a => Finset.range (a + 1))
      (fun ab => rowTerm p ab.1 ab.2)).symm
  rw [hsig]
  have hpart : (redSet p).card =
      ∑ ab ∈ idx, ((redSet p).filter (fun t => t.1 = ab.1 ∧ t.2.1.natAbs = ab.2)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext ⟨a, b, c⟩
      simp only [Finset.mem_biUnion, Finset.mem_filter, idx, Finset.mem_sigma,
        Finset.mem_Icc, Finset.mem_range]
      constructor
      · intro hmem
        have hr := (mem_redSet_iff hp).mp hmem
        have ha_le : a ≤ Nat.sqrt (p / 3) := by
          have hb2 : b ^ 2 ≤ (a : ℤ) ^ 2 := by nlinarith [hr.2.2.1, hr.2.2.2.1]
          have hac : (a : ℤ) ≤ (c : ℤ) := Int.ofNat_le.mpr hr.2.2.2.2.1
          have h3 : (3 * a ^ 2 : ℤ) ≤ (p : ℤ) := by nlinarith [hr.2.1]
          have h3N : 3 * a ^ 2 ≤ p := by exact_mod_cast h3
          rw [Nat.le_sqrt]
          have : a * a = a ^ 2 := by ring
          omega
        have hba : b.natAbs < a + 1 := by
          have := hr.2.2.1
          have := hr.2.2.2.1
          omega
        exact ⟨⟨a, b.natAbs⟩, ⟨⟨hr.1, ha_le⟩, hba⟩, hmem, rfl, rfl⟩
      · rintro ⟨_, _, hmem, _, _⟩
        exact hmem
    · intro ab₁ _ ab₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      rcases Finset.mem_filter.mp ht1 with ⟨_, h1a, h1b⟩
      rcases Finset.mem_filter.mp ht2 with ⟨_, h2a, h2b⟩
      apply hne
      exact Sigma.ext (h1a.symm.trans h2a) (heq_of_eq (h1b.symm.trans h2b))
  rw [hpart]
  refine Finset.sum_congr rfl ?_
  intro ab hab
  rcases Finset.mem_sigma.mp hab with ⟨haI, hbI⟩
  rcases Finset.mem_Icc.mp haI with ⟨ha1, _⟩
  have hba : ab.2 ≤ ab.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hbI)
  let a := ab.1
  let b := ab.2
  let t := p + b * b
  let c := t / (4 * a)
  dsimp only [rowTerm]
  change (if t % (4 * a) = 0 ∧ a ≤ c then
      if b = 0 ∨ b = a ∨ a = c then 1 else 2 else 0) =
    ((redSet p).filter (fun r => r.1 = a ∧ r.2.1.natAbs = b)).card
  by_cases hcond : t % (4 * a) = 0 ∧ a ≤ c
  · rw [if_pos hcond]
    have h4ac : 4 * a * c = p + b * b := by
      have hdiv := Nat.div_add_mod t (4 * a)
      rw [hcond.1, add_zero] at hdiv
      exact hdiv
    have hdisc_pos : ((b : ℤ)) ^ 2 + (p : ℤ) = 4 * (a : ℤ) * (c : ℤ) := by
      have : (4 * a * c : ℤ) = (p + b * b : ℤ) := by exact_mod_cast h4ac
      linarith [sq (b : ℤ)]
    have hpos_mem : (a, (b : ℤ), c) ∈ (redSet p).filter (fun r => r.1 = a ∧ r.2.1.natAbs = b) := by
      refine Finset.mem_filter.mpr ⟨(mem_redSet_iff hp).mpr ?_, rfl, Int.natAbs_natCast b⟩
      exact ⟨by omega, hdisc_pos, by omega, by omega, hcond.2, fun _ => by omega⟩
    by_cases h1 : b = 0 ∨ b = a ∨ a = c
    · rw [if_pos h1]
      have hset : (redSet p).filter (fun r => r.1 = a ∧ r.2.1.natAbs = b) = {(a, (b : ℤ), c)} := by
        ext ⟨a', b', c'⟩
        simp only [Finset.mem_filter, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hmem, rfl, hbabs⟩
          have hr := (mem_redSet_iff hp).mp hmem
          have hb'sq : b' ^ 2 = ((b : ℤ)) ^ 2 := by
            rw [← Int.natAbs_sq b', hbabs]
          have hc'_eq : c' = c := by
            have h1' := hr.2.1
            rw [hb'sq] at h1'
            have : 4 * (a : ℤ) * (c' : ℤ) = 4 * (a : ℤ) * (c : ℤ) := by linarith
            have haZ : (0 : ℤ) < 4 * (a : ℤ) := by omega
            have : (c' : ℤ) = (c : ℤ) := mul_left_cancel₀ (ne_of_gt haZ) this
            exact_mod_cast this
          have hb'_eq : b' = (b : ℤ) := by
            rcases Int.natAbs_eq b' with hpos | hneg
            · rw [hbabs] at hpos; exact hpos
            · rw [hbabs] at hneg
              rcases h1 with hb0 | hba' | hac'
              · omega
              · have := hr.2.2.1; omega
              · have := hr.2.2.2.2.2 (by omega); omega
          exact ⟨rfl, hb'_eq, hc'_eq⟩
        · rintro ⟨rfl, rfl, rfl⟩
          exact Finset.mem_filter.mp hpos_mem
      rw [hset, Finset.card_singleton]
    · rw [if_neg h1]
      push Not at h1
      rcases h1 with ⟨hb0, hbne_a, hane_c⟩
      have hneg_mem :
          (a, -(b : ℤ), c) ∈ (redSet p).filter (fun r => r.1 = a ∧ r.2.1.natAbs = b) := by
        refine Finset.mem_filter.mpr ⟨(mem_redSet_iff hp).mpr ?_, rfl, by simp⟩
        exact ⟨by omega, by linarith, by omega, by omega, hcond.2, fun h => absurd h hane_c⟩
      have hne_pair : (a, (b : ℤ), c) ≠ (a, -(b : ℤ), c) := by
        intro h
        have : (b : ℤ) = -(b : ℤ) := congrArg (fun x => x.2.1) h
        omega
      have hset : (redSet p).filter (fun r => r.1 = a ∧ r.2.1.natAbs = b) =
          {(a, (b : ℤ), c), (a, -(b : ℤ), c)} := by
        ext ⟨a', b', c'⟩
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hmem, rfl, hbabs⟩
          have hr := (mem_redSet_iff hp).mp hmem
          have hb'sq : b' ^ 2 = ((b : ℤ)) ^ 2 := by
            rw [← Int.natAbs_sq b', hbabs]
          have hc'_eq : c' = c := by
            have h1' := hr.2.1
            rw [hb'sq] at h1'
            have : 4 * (a : ℤ) * (c' : ℤ) = 4 * (a : ℤ) * (c : ℤ) := by linarith
            have haZ : (0 : ℤ) < 4 * (a : ℤ) := by omega
            have : (c' : ℤ) = (c : ℤ) := mul_left_cancel₀ (ne_of_gt haZ) this
            exact_mod_cast this
          rcases Int.natAbs_eq b' with hpos | hneg
          · left; exact ⟨rfl, by omega, hc'_eq⟩
          · right; exact ⟨rfl, by omega, hc'_eq⟩
        · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
          · exact Finset.mem_filter.mp hpos_mem
          · exact Finset.mem_filter.mp hneg_mem
      rw [hset, Finset.card_pair hne_pair]
  · rw [if_neg hcond]
    symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨a', b', c'⟩ hmem ⟨rfl, hbabs⟩
    have hr := (mem_redSet_iff hp).mp hmem
    have hb'sq : b' ^ 2 = ((b : ℤ)) ^ 2 := by rw [← Int.natAbs_sq b', hbabs]
    have h4ac' : 4 * a * c' = p + b * b := by
      have h1' := hr.2.1
      rw [hb'sq] at h1'
      have : (4 * a * c' : ℤ) = (p + b * b : ℤ) := by linarith [sq (b : ℤ)]
      exact_mod_cast this
    have hmod : t % (4 * a) = 0 := by
      dsimp only [t]
      rw [← h4ac']
      exact Nat.mul_mod_right (4 * a) c'
    have hceq : c = c' := by
      dsimp only [c, t]
      rw [← h4ac']
      exact Nat.mul_div_right c' (by omega)
    exact hcond ⟨hmod, hceq ▸ hr.2.2.2.2.1⟩

end OMA.P_oeis_a002149_R1_H1

theorem OMA.solution : OMA.R_oeis_a002149_R1.H1 := by
  intro p h hp hp8 _
  have hp3 : 3 ≤ p := by omega
  have hcount :
      (List.range (Nat.sqrt (p / 3))).foldl (fun total i =>
        let a := i + 1
        (List.range (a + 1)).foldl (fun s b =>
          let t := p + b * b
          let c := t / (4 * a)
          if t % (4 * a) = 0 ∧ a ≤ c then
            if b = 0 ∨ b = a ∨ a = c then s + 1 else s + 2
          else s) total) 0 =
      (OMA.P_oeis_a002149_R1_H1.redSet p).card :=
    (OMA.P_oeis_a002149_R1_H1.foldl_count_eq_double_sum p).trans
      (OMA.P_oeis_a002149_R1_H1.double_sum_eq_redSet_card hp3)
  rw [hcount]
  constructor
  · intro hCN
    obtain ⟨K, hF, hNF, hdim, x, hx⟩ := OMA.P_oeis_a002149_R1_H1.exists_quad_field hp.pos
    let E : OMA.P_oeis_a002149_R1_H1.QuadEnv p K := ⟨hp, hp8, hdim, x, hx⟩
    rw [← E.classNumber_eq_redSet_card]
    exact hCN K hdim ⟨x, hx⟩
  · intro hEq K _ _ hdim ⟨x, hx⟩
    let E : OMA.P_oeis_a002149_R1_H1.QuadEnv p K := ⟨hp, hp8, hdim, x, hx⟩
    rw [E.classNumber_eq_redSet_card, hEq]
