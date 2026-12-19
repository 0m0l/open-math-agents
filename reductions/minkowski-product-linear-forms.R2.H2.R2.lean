import OMAReductions.R_minkowski_product_linear_forms_R2
import Mathlib

/-!
# Minkowski's Product of Linear Forms: `SL_n(ℝ)` Normalization, Fundamental-Domain Shift, and `n ≤ 9` / `n ≥ 10` Split

Refines `minkowski-product-linear-forms.R2.H2` by proving unconditionally:
1. **Orientation normalization (`A.det = 1`)**: when `|A.det| = 1` and `A.det = -1`, negating
   row `0` of both `A` and `c` yields a matrix `A'` with `A'.det = 1`, preserves the
   irrationality hypothesis (no positive integer multiple is integral), and preserves every
   absolute value `|(A' x)_i - c'_i|`.
2. **Lattice-shift fundamental-domain reduction (`‖A⁻¹ c‖_∞ ≤ 1/2`)**: shifting `c` by
   `A.mulVec (fun j => round ((A⁻¹.mulVec c) j))` reduces any target vector `c : Fin n → ℝ`
   to one satisfying `|(A⁻¹.mulVec c') j| ≤ 1 / 2` for all `j : Fin n`, via an exact integer
   translation `x ↦ x + z`.

We then split the normalized `SL_n(ℝ)` irrational problem at the classical threshold `n ≤ 9`
(`H1`, low dimensions `2 ≤ n ≤ 9`) versus `10 ≤ n` (`H2`, the open high-dimensional regime).
-/

namespace OMA.R_minkowski_product_linear_forms_R2_H2_R2

private lemma flipRow0_det {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    let i0 : Fin n := ⟨0, by omega⟩
    (Matrix.of fun i j => if i = i0 then -A i j else A i j).det = -A.det := by
  intro i0
  have heq : (Matrix.of fun i j => if i = i0 then -A i j else A i j) =
      A.updateRow i0 ((-1 : ℝ) • A i0) := by
    ext i j
    by_cases hi : i = i0
    · subst hi; simp [Matrix.updateRow_self]
    · simp [hi]
  rw [heq, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
  ring

private lemma sl_and_shift_reduce {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hdet : |A.det| = 1)
    (hirr : ¬ ∃ (m : ℕ), 0 < m ∧ ∃ C : Matrix (Fin n) (Fin n) ℤ,
        ∀ i j, (C i j : ℝ) = (m : ℝ) * A i j)
    (c : Fin n → ℝ) :
    ∃ (B : Matrix (Fin n) (Fin n) ℝ) (c' : Fin n → ℝ) (z : Fin n → ℤ),
      B.det = 1 ∧
      (¬ ∃ (m : ℕ), 0 < m ∧ ∃ C : Matrix (Fin n) (Fin n) ℤ,
        ∀ i j, (C i j : ℝ) = (m : ℝ) * B i j) ∧
      (∀ j : Fin n, |(B⁻¹.mulVec c') j| ≤ (1 : ℝ) / 2) ∧
      ∀ x : Fin n → ℤ,
        ∏ i : Fin n, |(∑ j : Fin n, A i j * ((x j + z j : ℤ) : ℝ)) - c i| =
          ∏ i : Fin n, |(∑ j : Fin n, B i j * (x j : ℝ)) - c' i| := by
  have hdet_cases : A.det = 1 ∨ A.det = -1 := abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hdet
  have hSL : ∃ (B : Matrix (Fin n) (Fin n) ℝ) (c₁ : Fin n → ℝ),
      B.det = 1 ∧
      (¬ ∃ (m : ℕ), 0 < m ∧ ∃ C : Matrix (Fin n) (Fin n) ℤ,
        ∀ i j, (C i j : ℝ) = (m : ℝ) * B i j) ∧
      ∀ v : Fin n → ℝ,
        ∏ i : Fin n, |(∑ j : Fin n, A i j * v j) - c i| =
          ∏ i : Fin n, |(∑ j : Fin n, B i j * v j) - c₁ i| := by
    rcases hdet_cases with h1 | hm1
    · exact ⟨A, c, h1, hirr, fun _ => rfl⟩
    · let i0 : Fin n := ⟨0, by omega⟩
      let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if i = i0 then -A i j else A i j
      let c₁ : Fin n → ℝ := fun i => if i = i0 then -c i else c i
      refine ⟨B, c₁, ?_, ?_, ?_⟩
      · have hd := flipRow0_det hn A
        dsimp only [B, i0] at hd ⊢
        linarith
      · rintro ⟨m, hm, C, hC⟩
        apply hirr
        refine ⟨m, hm, Matrix.of fun i j => if i = i0 then -C i j else C i j, fun i j => ?_⟩
        by_cases hi : i = i0
        · have hCij := hC i j
          simp only [B, Matrix.of_apply, hi, ↓reduceIte] at hCij ⊢
          push_cast
          linarith
        · have hCij := hC i j
          simp only [B, Matrix.of_apply, hi, ↓reduceIte] at hCij ⊢
          exact hCij
      · intro v
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hi : i = i0
        · subst hi
          simp only [B, c₁, Matrix.of_apply, ↓reduceIte]
          have hneg : ∀ j : Fin n, -(A i0 j) * v j = -(A i0 j * v j) := fun j => by ring
          have hsum : (∑ j : Fin n, -(A i0 j) * v j) - -c i0 =
              -((∑ j : Fin n, A i0 j * v j) - c i0) := by
            simp_rw [hneg, Finset.sum_neg_distrib]
            ring
          rw [hsum, abs_neg]
        · simp only [B, c₁, Matrix.of_apply, hi, ↓reduceIte]
  obtain ⟨B, c₁, hBdet, hBirr, hBprod⟩ := hSL
  have hBunit : IsUnit B.det := by rw [hBdet]; exact isUnit_one
  let y : Fin n → ℝ := B⁻¹.mulVec c₁
  let z : Fin n → ℤ := fun j => round (y j)
  let zR : Fin n → ℝ := fun j => (z j : ℝ)
  let c' : Fin n → ℝ := c₁ - B.mulVec zR
  refine ⟨B, c', z, hBdet, hBirr, ?_, ?_⟩
  · intro j
    have hmul : B⁻¹.mulVec c' = y - zR := by
      simp only [c', Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hBunit,
        Matrix.one_mulVec, y]
    rw [hmul]
    change |y j - (round (y j) : ℝ)| ≤ 1 / 2
    exact abs_sub_round (y j)
  · intro x
    rw [hBprod (fun j => ((x j + z j : ℤ) : ℝ))]
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 1
    have hsum : (∑ j : Fin n, B i j * ((x j + z j : ℤ) : ℝ)) - c₁ i =
        (∑ j : Fin n, B i j * (x j : ℝ)) - (c₁ i - ∑ j : Fin n, B i j * (z j : ℝ)) := by
      have hsplit : ∀ j : Fin n,
          B i j * ((x j + z j : ℤ) : ℝ) = B i j * (x j : ℝ) + B i j * (z j : ℝ) := by
        intro j; push_cast; ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      ring
    simpa [c', zR, Matrix.mulVec, dotProduct] using hsum

/-- Low-dimensional normalized `SL_n(ℝ)` irrational case (`2 ≤ n ≤ 9`, with `‖A⁻¹ c‖_∞ ≤ 1/2`). -/
def H1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → n ≤ 9 → ∀ (A : Matrix (Fin n) (Fin n) ℝ), A.det = 1 →
    (¬ ∃ (m : ℕ), 0 < m ∧ ∃ C : Matrix (Fin n) (Fin n) ℤ,
        ∀ i j, (C i j : ℝ) = (m : ℝ) * A i j) →
    ∀ c : Fin n → ℝ, (∀ j : Fin n, |(A⁻¹.mulVec c) j| ≤ (1 : ℝ) / 2) →
      ∃ x : Fin n → ℤ, ∏ i : Fin n, |(∑ j : Fin n, A i j * (x j : ℝ)) - c i| ≤ 1 / 2 ^ n

/-- High-dimensional normalized `SL_n(ℝ)` irrational case (`10 ≤ n`, with `‖A⁻¹ c‖_∞ ≤ 1/2`). -/
def H2 : Prop :=
  ∀ (n : ℕ), 10 ≤ n → ∀ (A : Matrix (Fin n) (Fin n) ℝ), A.det = 1 →
    (¬ ∃ (m : ℕ), 0 < m ∧ ∃ C : Matrix (Fin n) (Fin n) ℤ,
        ∀ i j, (C i j : ℝ) = (m : ℝ) * A i j) →
    ∀ c : Fin n → ℝ, (∀ j : Fin n, |(A⁻¹.mulVec c) j| ≤ (1 : ℝ) / 2) →
      ∃ x : Fin n → ℤ, ∏ i : Fin n, |(∑ j : Fin n, A i j * (x j : ℝ)) - c i| ≤ 1 / 2 ^ n

theorem main : H1 → H2 → OMA.R_minkowski_product_linear_forms_R2.H2 := by
  intro h1 h2 n hn A hdet hirr c
  obtain ⟨B, c', z, hBdet, hBirr, hc', hprod⟩ := sl_and_shift_reduce hn A hdet hirr c
  by_cases hn9 : n ≤ 9
  · obtain ⟨x, hx⟩ := h1 n hn hn9 B hBdet hBirr c' hc'
    refine ⟨fun j => x j + z j, ?_⟩
    rw [hprod x]
    exact hx
  · obtain ⟨x, hx⟩ := h2 n (by omega) B hBdet hBirr c' hc'
    refine ⟨fun j => x j + z j, ?_⟩
    rw [hprod x]
    exact hx

end OMA.R_minkowski_product_linear_forms_R2_H2_R2
