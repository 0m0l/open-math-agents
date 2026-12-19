import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R2
import Mathlib

/-!
# Infinite-Order Point on Congruent-Number Curves via 2-Adic Filtration

Proves `OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R2.H2`:
given a primitive integer solution `r s (r - s) (r + s) = n w^2` (`0 < s < r`, `Odd (r - s)`)
for a squarefree `n : ℕ` and any rational `v : VariableChange ℚ`, the transformed congruent-number
elliptic curve `v • ⟨0, 0, 0, -n^2, 0⟩` has a rational point of infinite order.

The proof combines two self-contained layers:
1. `Congruent2Adic`: Constructs an initial rational point `(x₀, y₀)` on `y^2 = x^3 - n^2 x` with
   `v₂(x₀) ≤ -2` and proves the 2-adic formal-group filtration lemmas (`xy_2adic_vals`,
   `double_x_2adic_val`, and `add_z_congr` via Möbius–Vieta on `z = -x / y`).
2. `CongruentSolution`: Shows odd multiples preserve the 2-adic filtration level `m ≥ 1` while
   doubling strictly decreases `v₂(x)` by `2`, hence `N • P₀ ≠ 0` for all `N > 0`, and transports
   `P₀` along the injective `VariableChange` point homomorphism `v⁻¹` to `v • E_n`.
-/

namespace Congruent2Adic

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- `Is2AdicGe q k` means `q ∈ 2^k ℤ_{(2)}`, i.e., `q = 0` or `k ≤ padicValRat 2 q`. -/
def Is2AdicGe (q : ℚ) (k : ℤ) : Prop :=
  q = 0 ∨ k ≤ padicValRat 2 q

lemma is2AdicGe_zero (k : ℤ) : Is2AdicGe 0 k := Or.inl rfl

lemma is2AdicGe_mono {q : ℚ} {k₁ k₂ : ℤ} (h : Is2AdicGe q k₂) (hk : k₁ ≤ k₂) :
    Is2AdicGe q k₁ :=
  h.elim Or.inl fun h2 ↦ Or.inr (hk.trans h2)

lemma is2AdicGe_neg {q : ℚ} {k : ℤ} (h : Is2AdicGe q k) : Is2AdicGe (-q) k := by
  rcases h with rfl | hq
  · exact Or.inl (by simp)
  · right; simpa [padicValRat.neg] using hq

lemma is2AdicGe_add {q₁ q₂ : ℚ} {k : ℤ} (h₁ : Is2AdicGe q₁ k) (h₂ : Is2AdicGe q₂ k) :
    Is2AdicGe (q₁ + q₂) k := by
  by_cases h12 : q₁ + q₂ = 0
  · exact Or.inl h12
  · rcases h₁ with rfl | h₁
    · simpa using h₂
    · rcases h₂ with rfl | h₂
      · rw [add_zero]; exact Or.inr h₁
      · right
        exact (le_min h₁ h₂).trans (padicValRat.min_le_padicValRat_add h12)

lemma is2AdicGe_sub {q₁ q₂ : ℚ} {k : ℤ} (h₁ : Is2AdicGe q₁ k) (h₂ : Is2AdicGe q₂ k) :
    Is2AdicGe (q₁ - q₂) k := by
  rw [sub_eq_add_neg]
  exact is2AdicGe_add h₁ (is2AdicGe_neg h₂)

lemma is2AdicGe_mul {q₁ q₂ : ℚ} {k₁ k₂ : ℤ} (h₁ : Is2AdicGe q₁ k₁) (h₂ : Is2AdicGe q₂ k₂) :
    Is2AdicGe (q₁ * q₂) (k₁ + k₂) := by
  rcases h₁ with rfl | h₁
  · simp [is2AdicGe_zero]
  · rcases h₂ with rfl | h₂
    · simp [is2AdicGe_zero]
    · by_cases hq1 : q₁ = 0
      · simp [hq1, is2AdicGe_zero]
      · by_cases hq2 : q₂ = 0
        · simp [hq2, is2AdicGe_zero]
        · right
          rw [padicValRat.mul hq1 hq2]
          omega

lemma is2AdicGe_intCast (n : ℤ) : Is2AdicGe (n : ℚ) 0 := by
  by_cases hn : n = 0
  · simp [hn, is2AdicGe_zero]
  · right
    rw [padicValRat.of_int]
    exact Int.natCast_nonneg _

lemma is2AdicGe_natCast (n : ℕ) : Is2AdicGe (n : ℚ) 0 := by
  simpa using is2AdicGe_intCast (n : ℤ)

lemma padicValRat_two_self : padicValRat 2 (2 : ℚ) = 1 := by
  change padicValRat 2 ((2 : ℕ) : ℚ) = 1
  rw [padicValRat.of_nat, padicValNat.self (by decide)]
  rfl

lemma padicValRat_sq {q : ℚ} (hq : q ≠ 0) : padicValRat 2 (q ^ 2) = 2 * padicValRat 2 q := by
  rw [sq, padicValRat.mul hq hq]; omega

lemma padicValRat_cube {q : ℚ} (hq : q ≠ 0) : padicValRat 2 (q ^ 3) = 3 * padicValRat 2 q := by
  rw [pow_succ, padicValRat.mul (pow_ne_zero 2 hq) hq, padicValRat_sq hq]; omega

lemma is2AdicGe_two : Is2AdicGe (2 : ℚ) 1 := by
  right; rw [padicValRat_two_self]

lemma not_is2AdicGe_one : ¬ Is2AdicGe (1 : ℚ) 1 := by
  rintro (h0 | h1)
  · norm_num at h0
  · rw [padicValRat.one] at h1; omega

lemma padicValRat_one_add_eq_zero {a : ℚ} (ha : Is2AdicGe a 1) :
    1 + a ≠ 0 ∧ padicValRat 2 (1 + a) = 0 := by
  have h1 : padicValRat 2 (1 : ℚ) = 0 := padicValRat.one
  rcases ha with rfl | ha
  · exact ⟨by norm_num, by simp [h1]⟩
  · by_cases ha0 : a = 0
    · exact ⟨by norm_num [ha0], by simp [ha0, h1]⟩
    · have hne : 1 + a ≠ 0 := by
        intro h0
        have ha_eq : a = -1 := by linarith
        rw [ha_eq, padicValRat.neg, padicValRat.one] at ha
        omega
      refine ⟨hne, ?_⟩
      have hge : padicValRat 2 (1 : ℚ) ≤ padicValRat 2 (1 + a) := by
        have := padicValRat.min_le_padicValRat_add (p := 2) hne
        omega
      have hle : padicValRat 2 (1 + a) ≤ padicValRat 2 (1 : ℚ) := by
        by_contra hgt
        push Not at hgt
        have h1eq : (1 : ℚ) = (1 + a) + (-a) := by ring
        have h1ne : (1 + a) + (-a) ≠ 0 := by rw [← h1eq]; norm_num
        have hmin := padicValRat.min_le_padicValRat_add (p := 2) h1ne
        rw [← h1eq, padicValRat.neg] at hmin
        omega
      omega

lemma is2AdicGe_div_one_add {b a : ℚ} {k : ℤ} (hb : Is2AdicGe b k) (ha : Is2AdicGe a 1) :
    Is2AdicGe (b / (1 + a)) k := by
  obtain ⟨hne, hval⟩ := padicValRat_one_add_eq_zero ha
  rcases hb with rfl | hb
  · simp [is2AdicGe_zero]
  · by_cases hb0 : b = 0
    · simp [hb0, is2AdicGe_zero]
    · right
      rw [padicValRat.div hb0 hne, hval, sub_zero]
      exact hb

lemma padicValRat_add_eq_left {a b : ℚ} (ha : a ≠ 0)
    (hlt : padicValRat 2 a < padicValRat 2 b ∨ b = 0) :
    a + b ≠ 0 ∧ padicValRat 2 (a + b) = padicValRat 2 a := by
  rcases hlt with hlt | rfl
  · have hne : a + b ≠ 0 := by
      intro h0
      have hb : b = -a := by linarith
      rw [hb, padicValRat.neg] at hlt
      omega
    refine ⟨hne, ?_⟩
    have hge : padicValRat 2 a ≤ padicValRat 2 (a + b) := by
      have := padicValRat.min_le_padicValRat_add (p := 2) hne
      omega
    have hle : padicValRat 2 (a + b) ≤ padicValRat 2 a := by
      by_contra hgt
      push Not at hgt
      have haeq : a = (a + b) + (-b) := by ring
      have hane : (a + b) + (-b) ≠ 0 := by rw [← haeq]; exact ha
      have hmin := padicValRat.min_le_padicValRat_add (p := 2) hane
      rw [← haeq, padicValRat.neg] at hmin
      omega
    omega
  · simp [ha]

lemma cubic_coeff3_coeff2 {a₁ b₁ a₂ b₂ a₃ b₃ A B C D : ℚ}
    (h : ∀ Z : ℚ, (a₁ * Z + b₁) * (a₂ * Z + b₂) * (a₃ * Z + b₃) =
      A * Z ^ 3 + B * Z ^ 2 + C * Z + D) :
    a₁ * a₂ * a₃ = A ∧ a₁ * a₂ * b₃ + a₁ * b₂ * a₃ + b₁ * a₂ * a₃ = B := by
  have h0 := h 0
  have h1 := h 1
  have hm1 := h (-1)
  have h2 := h 2
  constructor <;> linarith

/-- Homogenized Möbius–Vieta identity for the formal-group coordinate `z = -x/y`. -/
lemma mobius_vieta {c x₁ y₁ x₂ y₂ x₃ y₃ L lam nu : ℚ}
    (hnu_ne : nu ≠ 0) (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) (hy₃ : y₃ ≠ 0)
    (hLnu : L * nu = lam)
    (hline1 : nu * y₁ = lam * x₁ - 1)
    (hline2 : nu * y₂ = lam * x₂ - 1)
    (hline3 : nu * (-y₃) = lam * x₃ - 1)
    (hcubic : ∀ X : ℚ,
      (X - x₁) * (X - x₂) * (X - x₃) =
        X ^ 3 - c * X - (L * (X - x₁) + y₁) ^ 2) :
    (1 - c * lam ^ 2) * (-x₁ / y₁ + -x₂ / y₂ - -x₃ / y₃) = 2 * c * lam * nu := by
  have hmobius : ∀ Z : ℚ,
      ((1 - lam * x₁) * Z + (-nu * x₁)) *
      ((1 - lam * x₂) * Z + (-nu * x₂)) *
      ((1 - lam * x₃) * Z + (-nu * x₃)) =
      (1 - c * lam ^ 2) * Z ^ 3 +
      (-2 * c * lam * nu) * Z ^ 2 +
      (-(c * nu ^ 2 + lam)) * Z + (-nu) := by
    intro Z
    have hLhom : L * (Z - x₁ * (lam * Z + nu)) + y₁ * (lam * Z + nu) = -1 := by
      apply mul_left_cancel₀ hnu_ne
      linear_combination (Z - x₁ * (lam * Z + nu)) * hLnu + (lam * Z + nu) * hline1
    have hraw :
        ((1 - lam * x₁) * Z - nu * x₁) *
        ((1 - lam * x₂) * Z - nu * x₂) *
        ((1 - lam * x₃) * Z - nu * x₃) =
        Z ^ 3 - c * Z * (lam * Z + nu) ^ 2 - (lam * Z + nu) := by
      by_cases hT0 : lam * Z + nu = 0
      · have h1 : (1 - lam * x₁) * Z - nu * x₁ = Z := by linear_combination -x₁ * hT0
        have h2 : (1 - lam * x₂) * Z - nu * x₂ = Z := by linear_combination -x₂ * hT0
        have h3 : (1 - lam * x₃) * Z - nu * x₃ = Z := by linear_combination -x₃ * hT0
        rw [h1, h2, h3, hT0]; ring
      · have hX := hcubic (Z / (lam * Z + nu))
        have hLdiv : L * (Z / (lam * Z + nu) - x₁) + y₁ = -1 / (lam * Z + nu) := by
          rw [eq_div_iff hT0]
          have h1 : (L * (Z / (lam * Z + nu) - x₁) + y₁) * (lam * Z + nu) =
              L * (Z - x₁ * (lam * Z + nu)) + y₁ * (lam * Z + nu) := by
            rw [add_mul, mul_assoc, sub_mul, div_mul_cancel₀ _ hT0]
          rw [h1, hLhom]
        rw [hLdiv] at hX
        have hmul := congr_arg (fun a ↦ (lam * Z + nu) ^ 3 * a) hX
        have h_lhs : (lam * Z + nu) ^ 3 *
            ((Z / (lam * Z + nu) - x₁) * (Z / (lam * Z + nu) - x₂) * (Z / (lam * Z + nu) - x₃)) =
            ((1 - lam * x₁) * Z - nu * x₁) *
            ((1 - lam * x₂) * Z - nu * x₂) *
            ((1 - lam * x₃) * Z - nu * x₃) := by
          field_simp [hT0]; ring
        have h_rhs : (lam * Z + nu) ^ 3 *
            ((Z / (lam * Z + nu)) ^ 3 - c * (Z / (lam * Z + nu)) - (-1 / (lam * Z + nu)) ^ 2) =
            Z ^ 3 - c * Z * (lam * Z + nu) ^ 2 - (lam * Z + nu) := by
          field_simp [hT0]
        rw [h_lhs, h_rhs] at hmul
        exact hmul
    linear_combination hraw
  obtain ⟨hA_eq, hB_eq⟩ := cubic_coeff3_coeff2 hmobius
  have h1lam1 : 1 - lam * x₁ = -nu * y₁ := by linarith [hline1]
  have h1lam2 : 1 - lam * x₂ = -nu * y₂ := by linarith [hline2]
  have h1lam3 : 1 - lam * x₃ = nu * y₃ := by linarith [hline3]
  have h1ne : 1 - lam * x₁ ≠ 0 := by rw [h1lam1]; exact mul_ne_zero (neg_ne_zero.mpr hnu_ne) hy₁
  have h2ne : 1 - lam * x₂ ≠ 0 := by rw [h1lam2]; exact mul_ne_zero (neg_ne_zero.mpr hnu_ne) hy₂
  have h3ne : 1 - lam * x₃ ≠ 0 := by rw [h1lam3]; exact mul_ne_zero hnu_ne hy₃
  have hz1_eq : -x₁ / y₁ = nu * x₁ / (1 - lam * x₁) := by rw [h1lam1]; field_simp [hnu_ne, hy₁]
  have hz2_eq : -x₂ / y₂ = nu * x₂ / (1 - lam * x₂) := by rw [h1lam2]; field_simp [hnu_ne, hy₂]
  have hz3_eq : -(-x₃ / y₃) = nu * x₃ / (1 - lam * x₃) := by rw [h1lam3]; field_simp [hnu_ne, hy₃]
  rw [← hA_eq]
  have hsum_eq : (1 - lam * x₁) * (1 - lam * x₂) * (1 - lam * x₃) *
      (-x₁ / y₁ + -x₂ / y₂ - -x₃ / y₃) =
      -((1 - lam * x₁) * (1 - lam * x₂) * (-nu * x₃) +
        (1 - lam * x₁) * (-nu * x₂) * (1 - lam * x₃) +
        (-nu * x₁) * (1 - lam * x₂) * (1 - lam * x₃)) := by
    rw [show -x₁ / y₁ + -x₂ / y₂ - -x₃ / y₃ = -x₁ / y₁ + -x₂ / y₂ + -(-x₃ / y₃) by ring,
      hz1_eq, hz2_eq, hz3_eq]
    field_simp [h1ne, h2ne, h3ne]
    ring
  linarith [hsum_eq, hB_eq]

/-- On `y^2 = x^3 - n^2 x`, if `x ≠ 0` and `v_2(x) < 0`, then `y ≠ 0`, `v_2(x) = -2m`,
`v_2(y) = -3m`, and `v_2(-x/y) = m` for `m = padicValRat 2 (-x/y) ≥ 1`. -/
lemma xy_2adic_vals {n : ℕ} {x y : ℚ} (heq : y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x)
    (hx0 : x ≠ 0) (hxneg : padicValRat 2 x < 0) :
    y ≠ 0 ∧
    1 ≤ padicValRat 2 (-x / y) ∧
    padicValRat 2 x = -2 * padicValRat 2 (-x / y) ∧
    padicValRat 2 y = -3 * padicValRat 2 (-x / y) := by
  have hx3_ne : x ^ 3 ≠ 0 := pow_ne_zero 3 hx0
  have hvx3 : padicValRat 2 (x ^ 3) = 3 * padicValRat 2 x := padicValRat_cube hx0
  have hlt : padicValRat 2 (x ^ 3) < padicValRat 2 (-((n : ℚ) ^ 2 * x)) ∨
      -((n : ℚ) ^ 2 * x) = 0 := by
    by_cases hn0 : (n : ℚ) = 0
    · right; simp [hn0]
    · left
      rw [padicValRat.neg, padicValRat.mul (pow_ne_zero 2 hn0) hx0,
        padicValRat_sq hn0, hvx3]
      have hn_ge : 0 ≤ padicValRat 2 (n : ℚ) := by
        rw [padicValRat.of_nat]; exact Int.natCast_nonneg _
      omega
  have hsum := padicValRat_add_eq_left hx3_ne hlt
  have hrhs_eq : x ^ 3 + -((n : ℚ) ^ 2 * x) = y ^ 2 := by linarith
  rw [hrhs_eq] at hsum
  have hy0 : y ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hsum; exact hsum.1 rfl
  have hvy2 : 2 * padicValRat 2 y = 3 * padicValRat 2 x := by
    have h1 := hsum.2
    rw [padicValRat_sq hy0, hvx3] at h1
    omega
  have hvz : padicValRat 2 (-x / y) = padicValRat 2 x - padicValRat 2 y := by
    rw [padicValRat.div (neg_ne_zero.mpr hx0) hy0, padicValRat.neg]
  refine ⟨hy0, ?_, ?_, ?_⟩ <;> omega

/-- Doubling formula valuation shift: if `x ≠ 0` and `v_2(x) < 0`, then
`x₂ = ((3 * x^2 - n^2) / (2 * y))^2 - x - x = (x^2 + n^2)^2 / (4 * y^2)` satisfies
`x₂ ≠ 0` and `v_2(x₂) = v_2(x) - 2`. -/
lemma double_x_2adic_val {n : ℕ} {x y : ℚ} (heq : y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x)
    (hx0 : x ≠ 0) (hxneg : padicValRat 2 x < 0) :
    let L := (3 * x ^ 2 - (n : ℚ) ^ 2) / (2 * y)
    let x₂ := L ^ 2 - x - x
    x₂ ≠ 0 ∧ padicValRat 2 x₂ = padicValRat 2 x - 2 := by
  obtain ⟨hy0, hm1, hvx, hvy⟩ := xy_2adic_vals heq hx0 hxneg
  have hx₂_eq : ((3 * x ^ 2 - (n : ℚ) ^ 2) / (2 * y)) ^ 2 - x - x =
      (x ^ 2 + (n : ℚ) ^ 2) ^ 2 / (4 * y ^ 2) := by
    have h4 : (2 * y) ^ 2 = 4 * y ^ 2 := by ring
    rw [div_pow, h4]
    field_simp [hy0]
    linear_combination -8 * x * heq
  dsimp only
  rw [hx₂_eq]
  have hx2_ne : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0
  have hvx2 : padicValRat 2 (x ^ 2) = 2 * padicValRat 2 x := padicValRat_sq hx0
  have hlt : padicValRat 2 (x ^ 2) < padicValRat 2 ((n : ℚ) ^ 2) ∨ (n : ℚ) ^ 2 = 0 := by
    by_cases hn0 : (n : ℚ) = 0
    · right; simp [hn0]
    · left
      rw [padicValRat_sq hn0, hvx2]
      have hn_ge : 0 ≤ padicValRat 2 (n : ℚ) := by
        rw [padicValRat.of_nat]; exact Int.natCast_nonneg _
      omega
  obtain ⟨hnum_ne, hnum_val⟩ := padicValRat_add_eq_left hx2_ne hlt
  have hden_ne : (4 : ℚ) * y ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hy0)
  have hv4 : padicValRat 2 (4 : ℚ) = 2 := by
    have h4 : (4 : ℚ) = (2 : ℚ) ^ 2 := by norm_num
    rw [h4, padicValRat_sq (by norm_num), padicValRat_two_self]; norm_num
  refine ⟨div_ne_zero (pow_ne_zero 2 hnum_ne) hden_ne, ?_⟩
  rw [padicValRat.div (pow_ne_zero 2 hnum_ne) hden_ne,
    padicValRat_sq hnum_ne, hnum_val, hvx2,
    padicValRat.mul (by norm_num) (pow_ne_zero 2 hy0), hv4, padicValRat_sq hy0]
  omega

/-- Key `(z, w)` formal-group addition congruence on `y^2 = x^3 - n^2 x`:
for two affine points `(x₁, y₁)` and `(x₂, y₂)` with `v_2(x_i) ≤ -2m` (`m ≥ 1`), if they are
not opposites (`x₁ ≠ x₂` or `y₁ = y₂`), then their sum `(x₃, y₃)` satisfies `x₃ ≠ 0`, `y₃ ≠ 0`,
`v_2(x₃) ≤ -2m`, and `Is2AdicGe (-x₃ / y₃ - (-x₁ / y₁ + -x₂ / y₂)) (m + 1)`. -/
lemma add_z_congr {n : ℕ} {m : ℤ} (hm : 1 ≤ m)
    {x₁ y₁ x₂ y₂ L : ℚ}
    (heq₁ : y₁ ^ 2 = x₁ ^ 3 - (n : ℚ) ^ 2 * x₁)
    (heq₂ : y₂ ^ 2 = x₂ ^ 3 - (n : ℚ) ^ 2 * x₂)
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0)
    (hv₁ : padicValRat 2 x₁ ≤ -2 * m) (hv₂ : padicValRat 2 x₂ ≤ -2 * m)
    (hL : (x₁ ≠ x₂ ∧ L = (y₂ - y₁) / (x₂ - x₁)) ∨
          (x₁ = x₂ ∧ y₁ = y₂ ∧ L = (3 * x₁ ^ 2 - (n : ℚ) ^ 2) / (2 * y₁))) :
    let x₃ := L ^ 2 - x₁ - x₂
    let y₃ := -(L * (x₃ - x₁) + y₁)
    x₃ ≠ 0 ∧ y₃ ≠ 0 ∧
    padicValRat 2 x₃ ≤ -2 * m ∧
    Is2AdicGe (-x₃ / y₃ - (-x₁ / y₁ + -x₂ / y₂)) (m + 1) := by
  obtain ⟨hy₁, hm₁, hvx₁, hvy₁⟩ := xy_2adic_vals heq₁ hx₁ (by omega)
  obtain ⟨hy₂, hm₂, hvx₂, hvy₂⟩ := xy_2adic_vals heq₂ hx₂ (by omega)
  set z₁ := -x₁ / y₁
  set w₁ := -1 / y₁
  set z₂ := -x₂ / y₂
  set w₂ := -1 / y₂
  have hz₁_ge : Is2AdicGe z₁ m := Or.inr (by omega)
  have hz₂_ge : Is2AdicGe z₂ m := Or.inr (by omega)
  have hw₁_ge : Is2AdicGe w₁ (3 * m) := by
    right
    rw [padicValRat.div (by norm_num) hy₁, padicValRat.neg, padicValRat.one]
    omega
  have hw₂_ge : Is2AdicGe w₂ (3 * m) := by
    right
    rw [padicValRat.div (by norm_num) hy₂, padicValRat.neg, padicValRat.one]
    omega
  have hw₁_eq : w₁ = z₁ ^ 3 - (n : ℚ) ^ 2 * z₁ * w₁ ^ 2 := by
    simp only [z₁, w₁]; field_simp [hy₁]; linarith [heq₁]
  have hw₂_eq : w₂ = z₂ ^ 3 - (n : ℚ) ^ 2 * z₂ * w₂ ^ 2 := by
    simp only [z₂, w₂]; field_simp [hy₂]; linarith [heq₂]
  have hn2_ge : Is2AdicGe ((n : ℚ) ^ 2) 0 := by
    simpa [sq] using is2AdicGe_mul (is2AdicGe_natCast n) (is2AdicGe_natCast n)
  let lam_num : ℚ := z₂ ^ 2 + z₂ * z₁ + z₁ ^ 2 - (n : ℚ) ^ 2 * w₁ ^ 2
  let lam_den_err : ℚ := (n : ℚ) ^ 2 * z₂ * (w₂ + w₁)
  let lam : ℚ := lam_num / (1 + lam_den_err)
  let nu : ℚ := w₁ - lam * z₁
  have hden_err_ge : Is2AdicGe lam_den_err 1 := by
    have h1 : Is2AdicGe ((n : ℚ) ^ 2 * z₂) m := by
      simpa using is2AdicGe_mul hn2_ge hz₂_ge
    have h2 : Is2AdicGe (w₂ + w₁) (3 * m) := is2AdicGe_add hw₂_ge hw₁_ge
    exact is2AdicGe_mono (is2AdicGe_mul h1 h2) (by omega)
  have hden_ne : 1 + lam_den_err ≠ 0 := (padicValRat_one_add_eq_zero hden_err_ge).1
  have hlam_num_ge : Is2AdicGe lam_num (2 * m) := by
    have h1 : Is2AdicGe (z₂ ^ 2) (2 * m) := by
      simpa [sq, two_mul] using is2AdicGe_mul hz₂_ge hz₂_ge
    have h2 : Is2AdicGe (z₂ * z₁) (2 * m) := by
      simpa [two_mul] using is2AdicGe_mul hz₂_ge hz₁_ge
    have h3 : Is2AdicGe (z₁ ^ 2) (2 * m) := by
      simpa [sq, two_mul] using is2AdicGe_mul hz₁_ge hz₁_ge
    have h4 : Is2AdicGe ((n : ℚ) ^ 2 * w₁ ^ 2) (2 * m) := by
      have hw1sq : Is2AdicGe (w₁ ^ 2) (6 * m) := by
        have := is2AdicGe_mul hw₁_ge hw₁_ge
        simpa [sq, show 3 * m + 3 * m = 6 * m by omega] using this
      exact is2AdicGe_mono (by simpa using is2AdicGe_mul hn2_ge hw1sq) (by omega)
    exact is2AdicGe_sub (is2AdicGe_add (is2AdicGe_add h1 h2) h3) h4
  have hlam_ge : Is2AdicGe lam (2 * m) := is2AdicGe_div_one_add hlam_num_ge hden_err_ge
  have hnu_ge : Is2AdicGe nu (3 * m) := by
    have h1 : Is2AdicGe (lam * z₁) (3 * m) := by
      have := is2AdicGe_mul hlam_ge hz₁_ge
      simpa [show 2 * m + m = 3 * m by omega] using this
    exact is2AdicGe_sub hw₁_ge h1
  have hsecant : w₂ - w₁ = lam * (z₂ - z₁) := by
    have hpoly : (w₂ - w₁) * (1 + lam_den_err) = lam_num * (z₂ - z₁) := by
      dsimp only [lam_den_err, lam_num]
      linear_combination hw₂_eq - hw₁_eq
    dsimp only [lam]
    field_simp [hden_ne]
    linarith [hpoly]
  have hline1 : nu * y₁ = lam * x₁ - 1 := by
    dsimp only [nu, z₁, w₁]; field_simp [hy₁]; ring
  have hline2 : nu * y₂ = lam * x₂ - 1 := by
    have hw2_line : w₂ = lam * z₂ + nu := by dsimp only [nu]; linarith [hsecant]
    have hrel : (w₂ - lam * z₂) * (-y₂) = nu * (-y₂) := by rw [hw2_line]; ring
    dsimp only [z₂, w₂] at hrel
    field_simp [hy₂] at hrel
    linarith [hrel]
  have hnu_ne_and_L : nu ≠ 0 ∧ L * nu = lam := by
    rcases hL with ⟨hxne, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have hnu_ne : nu ≠ 0 := by
        intro hnu0
        rw [hnu0, zero_mul] at hline1 hline2
        have h1 : lam * x₁ = 1 := by linarith
        have h2 : lam * x₂ = 1 := by linarith
        have hlam0 : lam ≠ 0 := by intro h0; rw [h0, zero_mul] at h1; norm_num at h1
        exact hxne (mul_left_cancel₀ hlam0 (h1.trans h2.symm))
      refine ⟨hnu_ne, ?_⟩
      have hsub : nu * (y₂ - y₁) = lam * (x₂ - x₁) := by linarith [hline1, hline2]
      have hdx : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hxne.symm
      field_simp [hdx]
      linarith [hsub]
    · have hden_dbl : 1 + lam_den_err = (x₁ ^ 3 + (n : ℚ) ^ 2 * x₁) / y₁ ^ 2 := by
        dsimp only [lam_den_err, z₁, w₁, z₂, w₂]
        field_simp [hy₁]
        linarith [heq₁]
      have hnum_dbl : lam_num = (3 * x₁ ^ 2 - (n : ℚ) ^ 2) / y₁ ^ 2 := by
        dsimp only [lam_num, z₁, w₁, z₂, w₂]
        field_simp [hy₁]
        ring
      have hden_x : x₁ ^ 3 + (n : ℚ) ^ 2 * x₁ ≠ 0 := by
        intro h0; rw [h0, zero_div] at hden_dbl; exact hden_ne hden_dbl
      have hlam_dbl : lam = (3 * x₁ ^ 2 - (n : ℚ) ^ 2) / (x₁ ^ 3 + (n : ℚ) ^ 2 * x₁) := by
        dsimp only [lam]
        rw [hnum_dbl, hden_dbl]
        field_simp [hy₁, hden_x]
      have hnu_dbl : nu = 2 * y₁ / (x₁ ^ 3 + (n : ℚ) ^ 2 * x₁) := by
        dsimp only [nu, z₁, w₁]
        rw [hlam_dbl]
        field_simp [hy₁, hden_x]
        linear_combination -2 * heq₁
      refine ⟨?_, ?_⟩
      · rw [hnu_dbl]
        exact div_ne_zero (mul_ne_zero two_ne_zero hy₁) hden_x
      · rw [hnu_dbl, hlam_dbl]
        field_simp [hy₁, hden_x]
  obtain ⟨hnu_ne, hLnu⟩ := hnu_ne_and_L
  set x₃ := L ^ 2 - x₁ - x₂
  set y₃ := -(L * (x₃ - x₁) + y₁)
  have hcoeff1 : L ^ 2 * (x₂ - x₁) + 2 * L * y₁ = x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 - (n : ℚ) ^ 2 := by
    rcases hL with ⟨hxne, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have hdx : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hxne.symm
      field_simp [hdx]
      linear_combination heq₂ - heq₁
    · field_simp [hy₁]
      ring
  have hcubic : ∀ X : ℚ,
      (X - x₁) * (X - x₂) * (X - x₃) =
        X ^ 3 - (n : ℚ) ^ 2 * X - (L * (X - x₁) + y₁) ^ 2 := by
    intro X
    dsimp only [x₃]
    linear_combination (X - x₁) * hcoeff1 + heq₁
  have heq₃ : y₃ ^ 2 = x₃ ^ 3 - (n : ℚ) ^ 2 * x₃ := by
    have h := hcubic x₃
    have h0 : (x₃ - x₁) * (x₃ - x₂) * (x₃ - x₃) = 0 := by ring
    rw [h0] at h
    dsimp only [y₃]
    linarith [h]
  have hline3 : nu * (-y₃) = lam * x₃ - 1 := by
    dsimp only [y₃]
    linear_combination (x₃ - x₁) * hLnu + hline1
  have hy₃ : y₃ ≠ 0 := by
    intro hy30
    rw [hy30, neg_zero, mul_zero] at hline3
    have hlamx3 : lam * x₃ = 1 := by linarith
    rw [hy30, zero_pow two_ne_zero] at heq₃
    have hfac : x₃ * (x₃ - (n : ℚ)) * (x₃ + (n : ℚ)) = 0 := by linarith
    have hx3_ge : Is2AdicGe x₃ 0 := by
      rcases mul_eq_zero.mp hfac with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · rw [h1]; exact is2AdicGe_zero 0
        · have hx3n : x₃ = (n : ℚ) := sub_eq_zero.mp h2
          rw [hx3n]; exact is2AdicGe_natCast n
      · have hx3n : x₃ = -(n : ℚ) := eq_neg_of_add_eq_zero_left h3
        rw [hx3n]; exact is2AdicGe_neg (is2AdicGe_natCast n)
    have h1_ge : Is2AdicGe (1 : ℚ) 1 := by
      rw [← hlamx3]
      exact is2AdicGe_mono (by simpa using is2AdicGe_mul hlam_ge hx3_ge) (by omega)
    exact not_is2AdicGe_one h1_ge
  set z₃ := -x₃ / y₃
  set w₃ := -1 / y₃
  have hvieta : (1 - (n : ℚ) ^ 2 * lam ^ 2) * (z₁ + z₂ - z₃) = 2 * (n : ℚ) ^ 2 * lam * nu :=
    mobius_vieta hnu_ne hy₁ hy₂ hy₃ hLnu hline1 hline2 hline3 hcubic
  have hden2_err : Is2AdicGe (-((n : ℚ) ^ 2 * lam ^ 2)) 1 := by
    have hlam2 : Is2AdicGe (lam ^ 2) (4 * m) := by
      have := is2AdicGe_mul hlam_ge hlam_ge
      simpa [sq, show 2 * m + 2 * m = 4 * m by omega] using this
    exact is2AdicGe_neg (is2AdicGe_mono (by simpa using is2AdicGe_mul hn2_ge hlam2) (by omega))
  have hden2_ne : 1 - (n : ℚ) ^ 2 * lam ^ 2 ≠ 0 := by
    simpa [sub_eq_add_neg] using (padicValRat_one_add_eq_zero hden2_err).1
  have hdiff_eq : z₃ - (z₁ + z₂) = -(2 * (n : ℚ) ^ 2 * lam * nu) / (1 + -((n : ℚ) ^ 2 * lam ^ 2)) := by
    have hden2_ne' : 1 + -((n : ℚ) ^ 2 * lam ^ 2) ≠ 0 := by simpa [sub_eq_add_neg] using hden2_ne
    field_simp [hden2_ne']
    linarith [hvieta]
  have hdiff_ge : Is2AdicGe (z₃ - (z₁ + z₂)) (m + 1) := by
    rw [hdiff_eq]
    have hnum_ge : Is2AdicGe (-(2 * (n : ℚ) ^ 2 * lam * nu)) (m + 1) := by
      have h1 : Is2AdicGe (2 * (n : ℚ) ^ 2) 1 := by
        simpa using is2AdicGe_mul is2AdicGe_two hn2_ge
      have h2 : Is2AdicGe (2 * (n : ℚ) ^ 2 * lam) (1 + 2 * m) := is2AdicGe_mul h1 hlam_ge
      have h3 : Is2AdicGe (2 * (n : ℚ) ^ 2 * lam * nu) (1 + 2 * m + 3 * m) := is2AdicGe_mul h2 hnu_ge
      exact is2AdicGe_neg (is2AdicGe_mono h3 (by omega))
    exact is2AdicGe_div_one_add hnum_ge hden2_err
  have hz₃_ge : Is2AdicGe z₃ m := by
    have hsum : Is2AdicGe (z₁ + z₂) m := is2AdicGe_add hz₁_ge hz₂_ge
    have h3 : z₃ = (z₁ + z₂) + (z₃ - (z₁ + z₂)) := by ring
    rw [h3]
    exact is2AdicGe_add hsum (is2AdicGe_mono hdiff_ge (by omega))
  have hw₃_line : -w₃ = lam * (-z₃) + nu := by
    dsimp only [z₃, w₃]
    field_simp [hy₃]
    linarith [hline3]
  have hw₃_ge : Is2AdicGe w₃ (3 * m) := by
    have h1 : Is2AdicGe (lam * (-z₃)) (3 * m) := by
      have := is2AdicGe_mul hlam_ge (is2AdicGe_neg hz₃_ge)
      simpa [show 2 * m + m = 3 * m by omega] using this
    have h2 : Is2AdicGe (-w₃) (3 * m) := by
      rw [hw₃_line]; exact is2AdicGe_add h1 hnu_ge
    simpa using is2AdicGe_neg h2
  have hvy₃ : padicValRat 2 y₃ ≤ -3 * m := by
    have hw3_ne : w₃ ≠ 0 := div_ne_zero (by norm_num) hy₃
    have hw3_val : 3 * m ≤ padicValRat 2 w₃ := hw₃_ge.resolve_left hw3_ne
    have hval_eq : padicValRat 2 w₃ = -padicValRat 2 y₃ := by
      dsimp only [w₃]
      rw [padicValRat.div (by norm_num) hy₃, padicValRat.neg, padicValRat.one, zero_sub]
    omega
  have hx₃ : x₃ ≠ 0 := by
    intro h0; rw [h0] at heq₃; simp at heq₃; exact hy₃ heq₃
  have hvx₃_neg : padicValRat 2 x₃ < 0 := by
    by_contra hge
    push Not at hge
    have hx3_ge : Is2AdicGe x₃ 0 := Or.inr hge
    have hrhs_ge : Is2AdicGe (y₃ ^ 2) 0 := by
      rw [heq₃]
      have hx3_2 : Is2AdicGe (x₃ ^ 2) 0 := by simpa [sq] using is2AdicGe_mul hx3_ge hx3_ge
      have hx3_3 : Is2AdicGe (x₃ ^ 3) 0 := by
        simpa [pow_succ] using is2AdicGe_mul hx3_2 hx3_ge
      have hn2x : Is2AdicGe ((n : ℚ) ^ 2 * x₃) 0 := by
        simpa using is2AdicGe_mul hn2_ge hx3_ge
      exact is2AdicGe_sub hx3_3 hn2x
    have hy3_2_ne : y₃ ^ 2 ≠ 0 := pow_ne_zero 2 hy₃
    have h0le : 0 ≤ padicValRat 2 (y₃ ^ 2) := hrhs_ge.resolve_left hy3_2_ne
    rw [padicValRat_sq hy₃] at h0le
    omega
  obtain ⟨_, _, hvx₃_eq, hvy₃_eq⟩ := xy_2adic_vals heq₃ hx₃ hvx₃_neg
  refine ⟨hx₃, hy₃, ?_, hdiff_ge⟩
  omega

/-- Classical congruent-number point from a primitive right triangle `r s (r - s)(r + s) = n w^2`:
`x₀ = (r^2 + s^2)^2 / (4 w^2)`, `y₀ = (r^2 + s^2)((r^2 - s^2)^2 - 4 r^2 s^2) / (8 w^3)`
lies on `y^2 = x^3 - n^2 x`, with `x₀ ≠ 0` and `padicValRat 2 x₀ ≤ -2`. -/
theorem congruent_initial_point {n : ℕ} {r s w : ℤ}
    (hs : 0 < s) (hsr : s < r) (ho : Odd (r - s))
    (heq : r * s * (r - s) * (r + s) = (n : ℤ) * w ^ 2) :
    ∃ x₀ y₀ : ℚ,
      y₀ ^ 2 = x₀ ^ 3 - (n : ℚ) ^ 2 * x₀ ∧
      x₀ ≠ 0 ∧
      padicValRat 2 x₀ ≤ -2 := by
  have hpos : 0 < r * s * (r - s) * (r + s) :=
    mul_pos (mul_pos (mul_pos (by omega) hs) (by omega)) (by omega)
  have hw_ne_int : w ≠ 0 := by
    intro hw0; rw [hw0] at heq; simp at heq; omega
  have hw_ne : (w : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hw_ne_int
  have hodd_sum : Odd (r ^ 2 + s ^ 2) := by
    obtain ⟨k, hk⟩ := ho
    refine ⟨2 * k ^ 2 + 2 * k + 2 * s * k + s ^ 2 + s, ?_⟩
    have hr : r = s + (2 * k + 1) := by linarith
    rw [hr]; ring
  have hnum_ne_int : r ^ 2 + s ^ 2 ≠ 0 := by nlinarith
  have hnum_ne : ((r ^ 2 + s ^ 2 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hnum_ne_int
  have hv_odd : padicValRat 2 ((r ^ 2 + s ^ 2 : ℤ) : ℚ) = 0 := by
    rw [padicValRat.of_int]
    have hndiv : ¬ (2 : ℕ) ∣ (r ^ 2 + s ^ 2).natAbs := by
      intro h2
      have h2z : (2 : ℤ) ∣ (r ^ 2 + s ^ 2) := by
        simpa using Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h2)
      obtain ⟨k, hk⟩ := hodd_sum
      obtain ⟨m, hm⟩ := h2z
      omega
    have h0 : padicValNat 2 (r ^ 2 + s ^ 2).natAbs = 0 :=
      padicValNat.eq_zero_of_not_dvd hndiv
    simp [padicValInt, h0]
  let x₀ : ℚ := (((r ^ 2 + s ^ 2 : ℤ) : ℚ) ^ 2) / (4 * (w : ℚ) ^ 2)
  let y₀ : ℚ := (((r ^ 2 + s ^ 2 : ℤ) : ℚ) *
    ((((r ^ 2 - s ^ 2 : ℤ) : ℚ) ^ 2) - 4 * (r : ℚ) ^ 2 * (s : ℚ) ^ 2)) / (8 * (w : ℚ) ^ 3)
  have heq_rat : (r : ℚ) * (s : ℚ) * ((r : ℚ) - (s : ℚ)) * ((r : ℚ) + (s : ℚ)) =
      (n : ℚ) * (w : ℚ) ^ 2 := by
    exact_mod_cast heq
  have hnw2 : (n : ℚ) ^ 2 * (w : ℚ) ^ 4 =
      ((r : ℚ) * (s : ℚ) * ((r : ℚ) - (s : ℚ)) * ((r : ℚ) + (s : ℚ))) ^ 2 := by
    linear_combination -((n : ℚ) * (w : ℚ) ^ 2 +
      (r : ℚ) * (s : ℚ) * ((r : ℚ) - (s : ℚ)) * ((r : ℚ) + (s : ℚ))) * heq_rat
  refine ⟨x₀, y₀, ?_, ?_, ?_⟩
  · have h64 : (64 : ℚ) * (w : ℚ) ^ 6 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 6 hw_ne)
    apply mul_left_cancel₀ h64
    have hlhs : (64 : ℚ) * (w : ℚ) ^ 6 * y₀ ^ 2 =
        ((r : ℚ) ^ 2 + (s : ℚ) ^ 2) ^ 2 *
          (((r : ℚ) ^ 2 - (s : ℚ) ^ 2) ^ 2 - 4 * (r : ℚ) ^ 2 * (s : ℚ) ^ 2) ^ 2 := by
      dsimp only [y₀]; push_cast; field_simp [hw_ne]; ring
    have hrhs : (64 : ℚ) * (w : ℚ) ^ 6 * (x₀ ^ 3 - (n : ℚ) ^ 2 * x₀) =
        ((r : ℚ) ^ 2 + (s : ℚ) ^ 2) ^ 6 -
          16 * ((n : ℚ) ^ 2 * (w : ℚ) ^ 4) * ((r : ℚ) ^ 2 + (s : ℚ) ^ 2) ^ 2 := by
      dsimp only [x₀]; push_cast; field_simp [hw_ne]; ring
    rw [hlhs, hrhs, hnw2]
    ring
  · dsimp only [x₀]
    exact div_ne_zero (pow_ne_zero 2 hnum_ne) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hw_ne))
  · dsimp only [x₀]
    have hden_ne : (4 : ℚ) * (w : ℚ) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hw_ne)
    have hv4 : padicValRat 2 (4 : ℚ) = 2 := by
      have h4 : (4 : ℚ) = (2 : ℚ) ^ 2 := by norm_num
      rw [h4, padicValRat_sq (by norm_num), padicValRat_two_self]; norm_num
    have hvw : 0 ≤ padicValRat 2 (w : ℚ) := by
      rw [padicValRat.of_int]; exact Int.natCast_nonneg _
    rw [padicValRat.div (pow_ne_zero 2 hnum_ne) hden_ne,
      padicValRat_sq hnum_ne, hv_odd,
      padicValRat.mul (by norm_num) (pow_ne_zero 2 hw_ne), hv4, padicValRat_sq hw_ne]
    omega

end Congruent2Adic

/-
# Infinite-Order Point on the Congruent-Number Curve via 2-Adic Filtration

Combines the 2-adic formal-group filtration lemmas of `Congruent2Adic` with the
`VariableChange` point homomorphism to prove
`OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R2.H2`.
-/

namespace CongruentSolution

open WeierstrassCurve WeierstrassCurve.Affine Congruent2Adic

/- ## Section 1: Injective Group Homomorphism Induced by a Variable Change -/

private theorem vb_polY {F : Type} [Field F] (W W₂ : WeierstrassCurve.Affine F)
    (C : WeierstrassCurve.VariableChange F) (h : W₂ = C • W) (x y : F) :
    2 * ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) + W.a₁ * ((C.u : F) ^ 2 * x + C.r)
        + W.a₃ = (C.u : F) ^ 3 * (2 * y + W₂.a₁ * x + W₂.a₃) := by
  subst h
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [variableChange_a₁, variableChange_a₃, Units.val_inv_eq_inv_val]
  field_simp
  ring

private theorem vb_polX {F : Type} [Field F] (W W₂ : WeierstrassCurve.Affine F)
    (C : WeierstrassCurve.VariableChange F) (h : W₂ = C • W) (x y : F) :
    W.a₁ * ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
        - (3 * ((C.u : F) ^ 2 * x + C.r) ^ 2 + 2 * W.a₂ * ((C.u : F) ^ 2 * x + C.r) + W.a₄)
      = (C.u : F) ^ 4 * (W₂.a₁ * y - (3 * x ^ 2 + 2 * W₂.a₂ * x + W₂.a₄))
        - C.s * (C.u : F) ^ 3 * (2 * y + W₂.a₁ * x + W₂.a₃) := by
  subst h
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    Units.val_inv_eq_inv_val]
  field_simp
  ring

private theorem vb_polEq {F : Type} [Field F] (W W₂ : WeierstrassCurve.Affine F)
    (C : WeierstrassCurve.VariableChange F) (h : W₂ = C • W) (x y : F) :
    ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) ^ 2
        + W.a₁ * ((C.u : F) ^ 2 * x + C.r) * ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
        + W.a₃ * ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
        - (((C.u : F) ^ 2 * x + C.r) ^ 3 + W.a₂ * ((C.u : F) ^ 2 * x + C.r) ^ 2
          + W.a₄ * ((C.u : F) ^ 2 * x + C.r) + W.a₆)
      = (C.u : F) ^ 6 * (y ^ 2 + W₂.a₁ * x * y + W₂.a₃ * y
          - (x ^ 3 + W₂.a₂ * x ^ 2 + W₂.a₄ * x + W₂.a₆)) := by
  subst h
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, Units.val_inv_eq_inv_val]
  field_simp
  ring

private theorem vb_nonsingular {F : Type} [Field F] (W W₂ : WeierstrassCurve.Affine F)
    (C : WeierstrassCurve.VariableChange F) (h : W₂ = C • W) {x y : F}
    (hxy : W₂.Nonsingular x y) :
    W.Nonsingular ((C.u : F) ^ 2 * x + C.r) ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rw [nonsingular_iff'] at hxy ⊢
  rw [equation_iff'] at hxy ⊢
  refine ⟨by rw [vb_polEq W W₂ C h, hxy.1, mul_zero], ?_⟩
  rw [vb_polX W W₂ C h, vb_polY W W₂ C h]
  by_cases hD : 2 * y + W₂.a₁ * x + W₂.a₃ = 0
  · left
    rw [hD, mul_zero, sub_zero]
    exact mul_ne_zero (pow_ne_zero _ hu) (hxy.2.resolve_right (not_not.mpr hD))
  · exact Or.inr (mul_ne_zero (pow_ne_zero _ hu) hD)

private theorem vb_negY {F : Type} [Field F] (W W₂ : WeierstrassCurve.Affine F)
    (C : WeierstrassCurve.VariableChange F) (h : W₂ = C • W) (x y : F) :
    W.negY ((C.u : F) ^ 2 * x + C.r) ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      = (C.u : F) ^ 3 * W₂.negY x y + (C.u : F) ^ 2 * C.s * x + C.t := by
  have := vb_polY W W₂ C h x y
  simp only [negY]
  linear_combination -this

private theorem vb_slope {F : Type} [Field F] [DecidableEq F] (W W₂ : WeierstrassCurve.Affine F)
    (C : WeierstrassCurve.VariableChange F) (h : W₂ = C • W) {x₁ x₂ y₁ y₂ : F}
    (h₁ : W₂.Equation x₁ y₁) (h₂ : W₂.Equation x₂ y₂) (hxy : ¬(x₁ = x₂ ∧ y₁ = W₂.negY x₂ y₂)) :
    W.slope ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t)
        ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)
      = (C.u : F) * W₂.slope x₁ x₂ y₁ y₂ + C.s := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ W₂.negY x₂ y₂ := fun hy => hxy ⟨hx, hy⟩
    have hy₁₂ := Y_eq_of_Y_ne h₁ h₂ hx hy
    subst hx hy₁₂
    have hD : y₁ - W₂.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hy
    have hy' : (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t ≠
        W.negY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) := by
      rw [vb_negY W W₂ C h]
      intro he
      apply hD
      have : (C.u : F) ^ 3 * (y₁ - W₂.negY x₁ y₁) = 0 := by linear_combination he
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hu)
    rw [slope_of_Y_ne rfl hy', slope_of_Y_ne rfl hy]
    have e1 : (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t -
        W.negY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t)
        = (C.u : F) ^ 3 * (y₁ - W₂.negY x₁ y₁) := by
      rw [vb_negY W W₂ C h]; ring
    have e2 : 3 * ((C.u : F) ^ 2 * x₁ + C.r) ^ 2 + 2 * W.a₂ * ((C.u : F) ^ 2 * x₁ + C.r) + W.a₄
        - W.a₁ * ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t)
        = (C.u : F) ^ 4 * (3 * x₁ ^ 2 + 2 * W₂.a₂ * x₁ + W₂.a₄ - W₂.a₁ * y₁)
          + C.s * (C.u : F) ^ 3 * (y₁ - W₂.negY x₁ y₁) := by
      have := vb_polX W W₂ C h x₁ y₁
      simp only [negY]
      linear_combination -this
    rw [e1, e2]
    generalize y₁ - W₂.negY x₁ y₁ = D at hD ⊢
    field_simp
  · have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    have hx' : (C.u : F) ^ 2 * x₁ + C.r ≠ (C.u : F) ^ 2 * x₂ + C.r := by
      intro he
      apply hd
      have : (C.u : F) ^ 2 * (x₁ - x₂) = 0 := by linear_combination he
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hu)
    rw [slope_of_X_ne hx', slope_of_X_ne hx]
    rw [show (C.u : F) ^ 2 * x₁ + C.r - ((C.u : F) ^ 2 * x₂ + C.r) = (C.u : F) ^ 2 * (x₁ - x₂) by
      ring]
    rw [show (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t
        - ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)
        = (C.u : F) ^ 3 * (y₁ - y₂) + (C.u : F) ^ 2 * C.s * (x₁ - x₂) by ring]
    generalize x₁ - x₂ = d at hd ⊢
    field_simp

private theorem vb_addX {F : Type} [Field F] (W W₂ : WeierstrassCurve.Affine F)
    (C : WeierstrassCurve.VariableChange F) (h : W₂ = C • W) (x₁ x₂ ℓ : F) :
    W.addX ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r) ((C.u : F) * ℓ + C.s)
      = (C.u : F) ^ 2 * W₂.addX x₁ x₂ ℓ + C.r := by
  subst h
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [addX, variableChange_a₁, variableChange_a₂, Units.val_inv_eq_inv_val]
  field_simp
  ring

private theorem vb_addY {F : Type} [Field F] (W W₂ : WeierstrassCurve.Affine F)
    (C : WeierstrassCurve.VariableChange F) (h : W₂ = C • W) (x₁ x₂ y₁ ℓ : F) :
    W.addY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) ((C.u : F) * ℓ + C.s)
      = (C.u : F) ^ 3 * W₂.addY x₁ x₂ y₁ ℓ + (C.u : F) ^ 2 * C.s * W₂.addX x₁ x₂ ℓ + C.t := by
  have h3 : W.negAddY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
      ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) ((C.u : F) * ℓ + C.s)
      = (C.u : F) ^ 3 * W₂.negAddY x₁ x₂ y₁ ℓ + (C.u : F) ^ 2 * C.s * W₂.addX x₁ x₂ ℓ + C.t := by
    simp only [negAddY]
    rw [vb_addX W W₂ C h]
    ring
  simp only [addY]
  rw [h3, vb_addX W W₂ C h]
  exact vb_negY W W₂ C h _ _

private theorem exists_variableChange_hom {F : Type} [Field F] [DecidableEq F]
    (W W₂ : WeierstrassCurve.Affine F) (C : WeierstrassCurve.VariableChange F) (h : W₂ = C • W) :
    ∃ θ : W₂.Point →+ W.Point, Function.Injective θ := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  let θ : W₂.Point →+ W.Point := {
    toFun := fun P => match P with
      | .zero => 0
      | .some _ _ hxy => .some _ _ (vb_nonsingular W W₂ C h hxy)
    map_zero' := rfl
    map_add' := by
      rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
      any_goals rfl
      by_cases hxy : x₁ = x₂ ∧ y₁ = W₂.negY x₂ y₂
      · rw [Point.add_of_Y_eq hxy.1 hxy.2]
        symm
        apply Point.add_of_Y_eq (by rw [hxy.1])
        rw [vb_negY W W₂ C h, hxy.1, hxy.2]
      · rw [Point.add_some hxy]
        have hxy' : ¬((C.u : F) ^ 2 * x₁ + C.r = (C.u : F) ^ 2 * x₂ + C.r ∧
            (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t =
              W.negY ((C.u : F) ^ 2 * x₂ + C.r)
                ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)) := by
          rintro ⟨ex, ey⟩
          have hx : x₁ = x₂ := by
            have : (C.u : F) ^ 2 * (x₁ - x₂) = 0 := by linear_combination ex
            exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hu))
          apply hxy
          refine ⟨hx, ?_⟩
          rw [vb_negY W W₂ C h, hx] at ey
          have : (C.u : F) ^ 3 * (y₁ - W₂.negY x₂ y₂) = 0 := by linear_combination ey
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hu))
        rw [Point.add_some hxy', Point.some.injEq, vb_slope W W₂ C h h₁.1 h₂.1 hxy,
          vb_addX W W₂ C h, vb_addY W W₂ C h]
        exact ⟨rfl, rfl⟩ }
  refine ⟨θ, ?_⟩
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) hP
  · rfl
  · exact absurd hP.symm (Point.some_ne_zero _)
  · exact absurd hP (Point.some_ne_zero _)
  · simp only [θ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Point.some.injEq] at hP
    obtain ⟨ex, ey⟩ := hP
    have hx : x₁ = x₂ := by
      have : (C.u : F) ^ 2 * (x₁ - x₂) = 0 := by linear_combination ex
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hu))
    subst hx
    have : (C.u : F) ^ 3 * (y₁ - y₂) = 0 := by linear_combination ey
    have hy := sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hu))
    subst hy
    rfl

/- ## Section 2: 2-Adic Filtration on `E_n(ℚ)` and Infinite Order -/

private def En (n : ℕ) : WeierstrassCurve.Affine ℚ :=
  ⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩

private lemma En_equation_iff (n : ℕ) (x y : ℚ) :
    (En n).Equation x y ↔ y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x := by
  rw [equation_iff']
  simp only [En, zero_mul, add_zero]
  constructor <;> intro h <;> linear_combination h

private lemma En_negY (n : ℕ) (x y : ℚ) : (En n).negY x y = -y := by
  simp [negY, En]

private lemma En_nonsingular_of_eq {n : ℕ} {x y : ℚ}
    (heq : y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x) (hy : y ≠ 0) :
    (En n).Nonsingular x y := by
  rw [nonsingular_iff']
  refine ⟨(En_equation_iff n x y).mpr heq, Or.inr ?_⟩
  simp only [En, zero_mul, add_zero]
  exact mul_ne_zero two_ne_zero hy

private def zCoord {n : ℕ} : (En n).Point → ℚ
  | .zero => 0
  | .some x y _ => -x / y

private def InFilt {n : ℕ} (m : ℤ) (P : (En n).Point) : Prop :=
  P = 0 ∨ ∃ (x y : ℚ) (h : (En n).Nonsingular x y),
    P = Point.some x y h ∧ x ≠ 0 ∧ padicValRat 2 x ≤ -2 * m

private lemma add_inFilt_and_z_congr {n : ℕ} {m : ℤ} (hm : 1 ≤ m)
    {P Q : (En n).Point} (hP : InFilt m P) (hQ : InFilt m Q) :
    InFilt m (P + Q) ∧ Is2AdicGe (zCoord (P + Q) - (zCoord P + zCoord Q)) (m + 1) := by
  rcases hP with rfl | ⟨x₁, y₁, h₁, rfl, hx₁, hv₁⟩
  · rw [zero_add]
    exact ⟨hQ, by simp [zCoord, is2AdicGe_zero]⟩
  · rcases hQ with rfl | ⟨x₂, y₂, h₂, rfl, hx₂, hv₂⟩
    · rw [add_zero]
      exact ⟨Or.inr ⟨x₁, y₁, h₁, rfl, hx₁, hv₁⟩, by simp [zCoord, is2AdicGe_zero]⟩
    · have heq₁ : y₁ ^ 2 = x₁ ^ 3 - (n : ℚ) ^ 2 * x₁ := (En_equation_iff n x₁ y₁).mp h₁.1
      have heq₂ : y₂ ^ 2 = x₂ ^ 3 - (n : ℚ) ^ 2 * x₂ := (En_equation_iff n x₂ y₂).mp h₂.1
      by_cases hopp : x₁ = x₂ ∧ y₁ = (En n).negY x₂ y₂
      · rw [Point.add_of_Y_eq hopp.1 hopp.2]
        refine ⟨Or.inl rfl, ?_⟩
        rw [En_negY] at hopp
        have hz0 : zCoord (0 : (En n).Point) - (zCoord (Point.some x₁ y₁ h₁) +
            zCoord (Point.some x₂ y₂ h₂)) = 0 := by
          simp only [zCoord, hopp.1, hopp.2, div_neg]
          ring
        rw [hz0]
        exact is2AdicGe_zero _
      · rw [Point.add_some hopp]
        let L : ℚ := (En n).slope x₁ x₂ y₁ y₂
        have hL : (x₁ ≠ x₂ ∧ L = (y₂ - y₁) / (x₂ - x₁)) ∨
            (x₁ = x₂ ∧ y₁ = y₂ ∧ L = (3 * x₁ ^ 2 - (n : ℚ) ^ 2) / (2 * y₁)) := by
          by_cases hx : x₁ = x₂
          · right
            have hy_ne : y₁ ≠ (En n).negY x₂ y₂ := fun hy => hopp ⟨hx, hy⟩
            have hy_eq : y₁ = y₂ := Y_eq_of_Y_ne h₁.1 h₂.1 hx hy_ne
            refine ⟨hx, hy_eq, ?_⟩
            dsimp only [L]
            rw [slope_of_Y_ne hx hy_ne, En_negY]
            simp only [En, hx, hy_eq, zero_mul, sub_zero, sub_neg_eq_add]
            congr 1 <;> ring
          · left
            refine ⟨hx, ?_⟩
            dsimp only [L]
            rw [slope_of_X_ne hx]
            have h1 : y₁ - y₂ = -(y₂ - y₁) := by ring
            have h2 : x₁ - x₂ = -(x₂ - x₁) := by ring
            rw [h1, h2, neg_div_neg_eq]
        have hx₃_eq : (En n).addX x₁ x₂ L = L ^ 2 - x₁ - x₂ := by
          simp [addX, En]
        have hy₃_eq : (En n).addY x₁ x₂ y₁ L = -(L * ((L ^ 2 - x₁ - x₂) - x₁) + y₁) := by
          simp only [addY, negAddY, negY, addX, En]
          ring
        obtain ⟨hx₃, _, hv₃, hcongr⟩ := add_z_congr hm heq₁ heq₂ hx₁ hx₂ hv₁ hv₂ hL
        refine ⟨Or.inr ⟨(En n).addX x₁ x₂ L, (En n).addY x₁ x₂ y₁ L, _, rfl, ?_, ?_⟩, ?_⟩
        · rwa [hx₃_eq]
        · rwa [hx₃_eq]
        · change Is2AdicGe (-(En n).addX x₁ x₂ L / (En n).addY x₁ x₂ y₁ L -
              (-x₁ / y₁ + -x₂ / y₂)) (m + 1)
          rwa [hx₃_eq, hy₃_eq]

private lemma nsmul_inFilt_and_z_congr {n : ℕ} {m : ℤ} (hm : 1 ≤ m)
    {P : (En n).Point} (hP : InFilt m P) (k : ℕ) :
    InFilt m (k • P) ∧ Is2AdicGe (zCoord (k • P) - (k : ℚ) * zCoord P) (m + 1) := by
  induction k with
  | zero =>
    simp [zCoord, InFilt, is2AdicGe_zero]
  | succ k ih =>
    rw [add_nsmul, one_nsmul]
    obtain ⟨hk_filt, hk_congr⟩ := ih
    obtain ⟨hadd_filt, hadd_congr⟩ := add_inFilt_and_z_congr hm hk_filt hP
    refine ⟨hadd_filt, ?_⟩
    have hsplit : zCoord (k • P + P) - ((k + 1 : ℕ) : ℚ) * zCoord P =
        (zCoord (k • P + P) - (zCoord (k • P) + zCoord P)) +
        (zCoord (k • P) - (k : ℚ) * zCoord P) := by
      push_cast; ring
    rw [hsplit]
    exact is2AdicGe_add hadd_congr hk_congr

private lemma odd_nsmul_val_neg {n : ℕ} {x y : ℚ} {h : (En n).Nonsingular x y}
    (hx : x ≠ 0) (hv : padicValRat 2 x < 0) {b : ℕ} (hb : Odd b) :
    ∃ (x' y' : ℚ) (h' : (En n).Nonsingular x' y'),
      b • (Point.some x y h) = Point.some x' y' h' ∧ x' ≠ 0 ∧ padicValRat 2 x' < 0 := by
  have heq : y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x := (En_equation_iff n x y).mp h.1
  obtain ⟨hy, hm1, hvx, _⟩ := xy_2adic_vals heq hx hv
  set m : ℤ := padicValRat 2 (-x / y)
  have hP_filt : InFilt m (Point.some x y h) := Or.inr ⟨x, y, h, rfl, hx, by omega⟩
  obtain ⟨hb_filt, hb_congr⟩ := nsmul_inFilt_and_z_congr hm1 hP_filt b
  obtain ⟨j, rfl⟩ := hb
  have hz_ge : Is2AdicGe (zCoord (Point.some x y h)) m := Or.inr (le_refl m)
  have h2j : Is2AdicGe (((2 * j + 1 : ℕ) : ℚ) * zCoord (Point.some x y h) -
      zCoord (Point.some x y h)) (m + 1) := by
    have hrew : ((2 * j + 1 : ℕ) : ℚ) * zCoord (Point.some x y h) - zCoord (Point.some x y h) =
        (2 : ℚ) * ((j : ℚ) * zCoord (Point.some x y h)) := by push_cast; ring
    rw [hrew]
    have h1 := is2AdicGe_mul is2AdicGe_two (is2AdicGe_mul (is2AdicGe_natCast j) hz_ge)
    simpa [add_comm, add_assoc] using h1
  have hdiff : Is2AdicGe (zCoord ((2 * j + 1) • Point.some x y h) -
      zCoord (Point.some x y h)) (m + 1) := by
    have hrew : zCoord ((2 * j + 1) • Point.some x y h) - zCoord (Point.some x y h) =
        (zCoord ((2 * j + 1) • Point.some x y h) -
          ((2 * j + 1 : ℕ) : ℚ) * zCoord (Point.some x y h)) +
        (((2 * j + 1 : ℕ) : ℚ) * zCoord (Point.some x y h) - zCoord (Point.some x y h)) := by
      ring
    rw [hrew]
    exact is2AdicGe_add hb_congr h2j
  have hne0 : (2 * j + 1) • Point.some x y h ≠ 0 := by
    intro h0
    rw [h0] at hdiff
    have hneg : Is2AdicGe (zCoord (Point.some x y h)) (m + 1) := by
      have := is2AdicGe_neg hdiff
      simpa [zCoord] using this
    rcases hneg with hz0 | hle
    · have : -x / y ≠ 0 := div_ne_zero (neg_ne_zero.mpr hx) hy
      exact this hz0
    · change m + 1 ≤ m at hle
      omega
  rcases hb_filt with h0 | ⟨x', y', h', hEq, hx', hv'⟩
  · exact absurd h0 hne0
  · exact ⟨x', y', h', hEq, hx', by omega⟩

private lemma pow_two_nsmul_ne_zero {n : ℕ} {x y : ℚ} {h : (En n).Nonsingular x y}
    (hx : x ≠ 0) (hv : padicValRat 2 x < 0) (a : ℕ) :
    ∃ (x' y' : ℚ) (h' : (En n).Nonsingular x' y'),
      (2 ^ a) • (Point.some x y h) = Point.some x' y' h' ∧ x' ≠ 0 ∧ padicValRat 2 x' < 0 := by
  induction a with
  | zero =>
    exact ⟨x, y, h, by simp, hx, hv⟩
  | succ a ih =>
    obtain ⟨x', y', h', hEq, hx', hv'⟩ := ih
    have heq' : y' ^ 2 = x' ^ 3 - (n : ℚ) ^ 2 * x' := (En_equation_iff n x' y').mp h'.1
    obtain ⟨hy', _, _, _⟩ := xy_2adic_vals heq' hx' hv'
    have hstep : (2 ^ (a + 1)) • Point.some x y h = Point.some x' y' h' + Point.some x' y' h' := by
      rw [pow_succ, mul_nsmul, two_nsmul, hEq]
    have hne_opp : ¬(x' = x' ∧ y' = (En n).negY x' y') := by
      rw [En_negY]
      rintro ⟨_, hy_eq⟩
      apply hy'
      linarith
    rw [hstep, Point.add_some hne_opp]
    have hslope : (En n).slope x' x' y' y' = (3 * x' ^ 2 - (n : ℚ) ^ 2) / (2 * y') := by
      rw [slope_of_Y_ne rfl (fun hy_eq => hne_opp ⟨rfl, hy_eq⟩), En_negY]
      simp only [En, zero_mul, sub_zero, sub_neg_eq_add]
      congr 1 <;> ring
    have hx₂_eq : (En n).addX x' x' ((En n).slope x' x' y' y') =
        ((3 * x' ^ 2 - (n : ℚ) ^ 2) / (2 * y')) ^ 2 - x' - x' := by
      rw [hslope]
      simp [addX, En]
    obtain ⟨hx₂, hv₂⟩ := double_x_2adic_val heq' hx' hv'
    refine ⟨_, _, _, rfl, ?_, ?_⟩
    · rwa [hx₂_eq]
    · rw [hx₂_eq, hv₂]; omega

private lemma not_isOfFinAddOrder_of_padicValRat_neg {n : ℕ} {x y : ℚ}
    {h : (En n).Nonsingular x y} (hx : x ≠ 0) (hv : padicValRat 2 x < 0) :
    ¬ IsOfFinAddOrder (Point.some x y h) := by
  intro hfin
  rw [isOfFinAddOrder_iff_nsmul_eq_zero] at hfin
  obtain ⟨N, hN_pos, hNP⟩ := hfin
  set a : ℕ := N.factorization 2
  set b : ℕ := ordCompl[2] N
  have hNb : 2 ^ a * b = N := Nat.ordProj_mul_ordCompl_eq_self N 2
  have hb_odd : Odd b := by
    rw [Nat.odd_iff]
    have hndvd : ¬(2 ∣ b) := Nat.not_dvd_ordCompl Nat.prime_two hN_pos.ne'
    omega
  obtain ⟨x₁, y₁, h₁, hbP, hx₁, hv₁⟩ := odd_nsmul_val_neg (h := h) hx hv hb_odd
  obtain ⟨x₂, y₂, h₂, haP, _, _⟩ := pow_two_nsmul_ne_zero (h := h₁) hx₁ hv₁ a
  have hNP' : N • Point.some x y h = Point.some x₂ y₂ h₂ := by
    rw [← hNb, mul_comm, mul_nsmul, hbP, haP]
  rw [hNP'] at hNP
  exact Point.some_ne_zero _ hNP

theorem congruent_curve_infinite_order (n : ℕ) (v : WeierstrassCurve.VariableChange ℚ)
    (_hn : Squarefree n)
    (hsol : ∃ r s w : ℤ, 0 < s ∧ s < r ∧ IsCoprime r s ∧ Odd (r - s) ∧
      r * s * (r - s) * (r + s) = (n : ℤ) * w ^ 2) :
    ∃ P : ((v • (⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ)).toAffine).Point,
      ¬ IsOfFinAddOrder P := by
  obtain ⟨r, s, w, hs, hsr, _, ho, heq⟩ := hsol
  obtain ⟨x₀, y₀, heq₀, hx₀, hv₀⟩ := congruent_initial_point hs hsr ho heq
  obtain ⟨hy₀, _, _, _⟩ := xy_2adic_vals heq₀ hx₀ (by omega)
  have hns₀ : (En n).Nonsingular x₀ y₀ := En_nonsingular_of_eq heq₀ hy₀
  have hinf₀ : ¬ IsOfFinAddOrder (Point.some x₀ y₀ hns₀) :=
    not_isOfFinAddOrder_of_padicValRat_neg hx₀ (by omega)
  have hvc_eq : En n = v⁻¹ • (v • (⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ)).toAffine := by
    change (⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ) =
      v⁻¹ • (v • (⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ))
    rw [inv_smul_smul]
  obtain ⟨θ, hθ_inj⟩ := exists_variableChange_hom
    (v • (⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ)).toAffine (En n) v⁻¹ hvc_eq
  refine ⟨θ (Point.some x₀ y₀ hns₀), fun hfin ↦ hinf₀ ?_⟩
  rw [isOfFinAddOrder_iff_nsmul_eq_zero] at hfin ⊢
  obtain ⟨k, hk_pos, hkP⟩ := hfin
  refine ⟨k, hk_pos, hθ_inj ?_⟩
  rw [map_nsmul, map_zero]
  exact hkP

end CongruentSolution


theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R2.H2 := by
  intro n v hn hsol
  exact CongruentSolution.congruent_curve_infinite_order n v hn hsol
