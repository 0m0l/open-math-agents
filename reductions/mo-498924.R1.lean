import OMAStatements.S_mo_498924

/- Credit @bigdegenenergy. The cube-denominator slice reduces to a nonzero
integer of the form 2*z^4 - x^2. The other slices are left as hypotheses. -/

namespace OMA.R_mo_498924_R1

/-- The cube-denominator slice, with a bound of order z⁻⁴. -/
def H1 : Prop :=
  ∀ x z : ℤ, 0 < z →
    (1 / 2 : ℝ) / (z : ℝ) ^ 4 ≤
      |2 * Real.sqrt 2 - (x : ℝ) ^ 3 / ((z : ℝ) ^ 3) ^ 2|

/-- The same exponent pair and algebraic integer, but noncube denominators. -/
def H2 : Prop :=
  ∃ η : ℝ, η < 4 ∧
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
      ∀ x y : ℤ, 0 < y → (¬ ∃ z : ℤ, 0 < z ∧ y = z ^ 3) →
        c / Real.rpow (y : ℝ) (η + ε) ≤
          |2 * Real.sqrt 2 - (x : ℝ) ^ 3 / (y : ℝ) ^ 2|

/-- The pair (3, 2) for the other admissible algebraic integers, uniformly in α. -/
def H3 : Prop :=
  ∃ η : ℝ, η < 4 ∧
    ∀ α : ℝ, IsIntegral ℤ α → 2 ≤ (minpoly ℚ α).natDegree →
      α ≠ 2 * Real.sqrt 2 →
      ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
        ∀ x y : ℤ, 0 < y →
          c / Real.rpow (y : ℝ) (η + ε) ≤ |α - (x : ℝ) ^ 3 / (y : ℝ) ^ 2|

/-- All the remaining coprime exponent pairs. -/
def H4 : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 2 ≤ n → Nat.Coprime m n → (m ≠ 3 ∨ n ≠ 2) →
    ∃ η : ℝ, η < 2 * (n : ℝ) ∧
      ∀ α : ℝ, IsIntegral ℤ α → 2 ≤ (minpoly ℚ α).natDegree →
        ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
          ∀ x y : ℤ, 0 < y →
            c / Real.rpow (y : ℝ) (η + ε) ≤ |α - (x : ℝ) ^ m / (y : ℝ) ^ n|

theorem cube_denominator_bound : H1 := by
  intro x z hz
  have hzR : (0 : ℝ) < z := by exact_mod_cast hz
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let u : ℝ := (x : ℝ) / (z : ℝ) ^ 2
  have hu : u ^ 2 ≠ (Real.sqrt 2) ^ 2 := by
    intro heq
    have hprod : (u - Real.sqrt 2) * (u + Real.sqrt 2) = 0 := by nlinarith [heq]
    rcases mul_eq_zero.mp hprod with h | h
    · apply irrational_sqrt_two.ne_rational x (z ^ 2)
      push_cast
      change Real.sqrt 2 = u
      linarith
    · apply irrational_sqrt_two.ne_rational (-x) (z ^ 2)
      push_cast
      rw [neg_div]
      change Real.sqrt 2 = -u
      linarith
  have hint : (2 * z ^ 4 - x ^ 2 : ℤ) ≠ 0 := by
    intro heq
    have hR : 2 * (z : ℝ) ^ 4 - (x : ℝ) ^ 2 = 0 := by exact_mod_cast heq
    apply hu
    rw [hs]
    dsimp [u]
    field_simp
    nlinarith [hR]
  have hgap : (1 : ℝ) ≤ |2 * (z : ℝ) ^ 4 - (x : ℝ) ^ 2| := by
    exact_mod_cast Int.one_le_abs hint
  have hnorm : 2 - u ^ 2 = (2 * (z : ℝ) ^ 4 - (x : ℝ) ^ 2) / (z : ℝ) ^ 4 := by
    dsimp [u]
    field_simp
  have hsmall : 1 / (z : ℝ) ^ 4 ≤ |2 - u ^ 2| := by
    rw [hnorm, abs_div, abs_of_pos (pow_pos hzR 4)]
    exact div_le_div_of_nonneg_right hgap (by positivity)
  let s : ℝ := Real.sqrt 2
  change s ^ 2 = 2 at hs
  have hfactor : |s + u| ≤ 2 * (s ^ 2 + s * u + u ^ 2) := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (s + u - 1), sq_nonneg (s + u + 1), sq_nonneg u]
  have hnonneg : 0 ≤ s ^ 2 + s * u + u ^ 2 := by
    linarith [abs_nonneg (s + u)]
  have hcompare : |2 - u ^ 2| ≤ 2 * |s ^ 3 - u ^ 3| := calc
    |2 - u ^ 2| = |s - u| * |s + u| := by rw [← abs_mul, ← hs]; ring_nf
    _ ≤ |s - u| * (2 * (s ^ 2 + s * u + u ^ 2)) :=
      mul_le_mul_of_nonneg_left hfactor (abs_nonneg _)
    _ = 2 * |s ^ 3 - u ^ 3| := by
      have h : s ^ 3 - u ^ 3 = (s - u) * (s ^ 2 + s * u + u ^ 2) := by ring
      rw [h, abs_mul, abs_of_nonneg hnonneg]
      ring
  have hcube : s ^ 3 = 2 * Real.sqrt 2 := by
    change s ^ 3 = 2 * s
    calc
      s ^ 3 = s ^ 2 * s := by ring
      _ = 2 * s := by rw [hs]
  have hratio : u ^ 3 = (x : ℝ) ^ 3 / ((z : ℝ) ^ 3) ^ 2 := by
    dsimp [u]
    rw [div_pow, ← pow_mul, ← pow_mul]
  rw [← hcube, ← hratio]
  linarith only [hsmall, hcompare, show (1 / 2 : ℝ) / (z : ℝ) ^ 4 =
    (1 / (z : ℝ) ^ 4) / 2 by ring]

private theorem widen {y : ℤ} (hy : 0 < y) {a b c d v : ℝ} (hab : a ≤ b)
    (hc : 0 ≤ c) (hcd : c ≤ d) (h : d / Real.rpow (y : ℝ) a ≤ v) :
    c / Real.rpow (y : ℝ) b ≤ v := by
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast (show (1 : ℤ) ≤ y by omega)
  have hyp : (0 : ℝ) < y := by exact_mod_cast hy
  calc
    c / Real.rpow (y : ℝ) b ≤ c / Real.rpow (y : ℝ) a :=
      div_le_div_of_nonneg_left hc (Real.rpow_pos_of_pos hyp _)
        (Real.rpow_le_rpow_of_exponent_le hy1 hab)
    _ ≤ d / Real.rpow (y : ℝ) a :=
      div_le_div_of_nonneg_right hcd (Real.rpow_nonneg hyp.le _)
    _ ≤ v := h

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_498924.main := by
  intro h1 h2 h3 h4 m n hm hn hcop
  by_cases hp : m = 3 ∧ n = 2
  · obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨η₂, hη₂, h₂⟩ := h2
    obtain ⟨η₃, hη₃, h₃⟩ := h3
    let η : ℝ := max 2 (max η₂ η₃)
    refine ⟨η, ?_, ?_⟩
    · change max 2 (max η₂ η₃) < 2 * ((2 : ℕ) : ℝ)
      rw [show (2 : ℝ) * ((2 : ℕ) : ℝ) = 4 by norm_num]
      exact max_lt (by norm_num) (max_lt hη₂ hη₃)
    have he₁ : 2 ≤ η := le_max_left _ _
    have he₂ : η₂ ≤ η := (le_max_left η₂ η₃).trans (le_max_right _ _)
    have he₃ : η₃ ≤ η := (le_max_right η₂ η₃).trans (le_max_right _ _)
    intro α ha hd ε hε
    by_cases hα : α = 2 * Real.sqrt 2
    · subst α
      obtain ⟨c₂, hc₂, hb₂⟩ := h₂ ε hε
      refine ⟨min (1 / 2) c₂, lt_min (by norm_num) hc₂, ?_⟩
      intro x y hy
      have hc : 0 ≤ min (1 / 2 : ℝ) c₂ := le_min (by norm_num) hc₂.le
      by_cases hcube : ∃ z : ℤ, 0 < z ∧ y = z ^ 3
      · obtain ⟨z, hz, rfl⟩ := hcube
        refine widen hy (a := 2) (d := 1 / 2) (by linarith [he₁]) hc (min_le_left _ _) ?_
        push_cast
        have hrpow : Real.rpow ((z : ℝ) ^ 3) 2 = (z : ℝ) ^ (3 * 2 : ℕ) := by
          exact (Real.rpow_two ((z : ℝ) ^ 3)).trans (pow_mul _ _ _).symm
        rw [hrpow]
        have hz1 : (1 : ℝ) ≤ z := by exact_mod_cast (show (1 : ℤ) ≤ z by omega)
        have hzR : (0 : ℝ) < z := by exact_mod_cast hz
        exact (div_le_div_of_nonneg_left (by norm_num) (pow_pos hzR 4)
          (pow_le_pow_right₀ hz1 (by decide : (4 : ℕ) ≤ 3 * 2))).trans (h1 x z hz)
      · exact widen hy (by linarith [he₂]) hc (min_le_right _ _) (hb₂ x y hy hcube)
    · obtain ⟨c, hc, hb⟩ := h₃ α ha hd hα ε hε
      exact ⟨c, hc, fun x y hy => widen hy (by linarith [he₃]) hc.le le_rfl (hb x y hy)⟩
  · apply h4 m n hm hn hcop
    by_cases h : m = 3
    · exact Or.inr (fun hn' => hp ⟨h, hn'⟩)
    · exact Or.inl h

end OMA.R_mo_498924_R1
