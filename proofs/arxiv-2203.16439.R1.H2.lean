import OMAReductions.R_arxiv_2203_16439_R1

-- Credit: @manolosake
-- Step arxiv-2203.16439.R1.H2

open OMA.R_arxiv_2203_16439_R1 OMA.S_arxiv_2203_16439

private theorem tensor_dot {a b : ℕ} {A : Matrix (Fin a) (Fin a) ℤ}
    {B : Matrix (Fin b) (Fin b) ℤ} (ha : IsHadamardMatrix A) (hb : IsHadamardMatrix B)
    (x y : Fin a × Fin b) :
    (∑ p : Fin a × Fin b, (A x.1 p.1 * B x.2 p.2) * (A y.1 p.1 * B y.2 p.2)) =
    if x = y then (a : ℤ) * b else 0 := by
  rw [Fintype.sum_prod_type]
  calc
    _ = (∑ k, A x.1 k * A y.1 k) * (∑ l, B x.2 l * B y.2 l) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by dsimp; ring
    _ = _ := by
      rw [hadamard_row_dot ha, hadamard_row_dot hb]
      by_cases h : x.1 = y.1 <;> by_cases g : x.2 = y.2 <;> simp [Prod.ext_iff, h, g]

private theorem signed_sum {r : ℕ} {H : Matrix (Fin r) (Fin r) ℤ}
    (h : IsHadamardMatrix H) (i j : Fin r) :
    (∑ p : Fin r × Fin r, H i j * (H i p.1 * H j p.2) * H p.1 p.2) = (r : ℤ) := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ k, H i j * H i k * (∑ l, H j l * H k l) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by dsimp; ring
    _ = _ := by simp [hadamard_row_dot h, mul_ite, signs_sq (h.1 i j)]

theorem OMA.solution : OMA.R_arxiv_2203_16439_R1.H2 := by
  constructor
  · rintro a b ⟨A, ha, sa⟩ ⟨B, hb, sb⟩
    let e : Fin ((a * b) ^ 2) ≃ Fin (a ^ 2) × Fin (b ^ 2) :=
      Fintype.equivOfCardEq (by simp [mul_pow])
    refine regular_of_rows e (fun x p => A x.1 p.1 * B x.2 p.2)
      (fun x p => signs_mul (ha.1 _ _) (hb.1 _ _)) ?_ ?_
    · intro x y
      simpa [mul_pow] using tensor_dot ha hb x y
    · intro x
      have hA : ∑ k, A x.1 k = (a : ℤ) := by
        simpa [Matrix.mulVec, dotProduct] using congrFun sa x.1
      have hB : ∑ l, B x.2 l = (b : ℤ) := by
        simpa [Matrix.mulVec, dotProduct] using congrFun sb x.2
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, hB, ← Finset.sum_mul, hA, Nat.cast_mul]
  · rintro r ⟨H, h⟩
    let e : Fin (r ^ 2) ≃ Fin r × Fin r := Fintype.equivOfCardEq (by simp [pow_two])
    -- Multiply rows and columns of H ⊗ H by the corresponding entries of H.
    refine regular_of_rows e
      (fun x p => H x.1 x.2 * (H x.1 p.1 * H x.2 p.2) * H p.1 p.2)
      (fun x p => signs_mul (signs_mul (h.1 _ _) (signs_mul (h.1 _ _) (h.1 _ _))) (h.1 _ _))
      ?_ (fun x => signed_sum h x.1 x.2)
    intro x y
    calc
      _ = H x.1 x.2 * H y.1 y.2 *
          ∑ p : Fin r × Fin r, (H x.1 p.1 * H x.2 p.2) * (H y.1 p.1 * H y.2 p.2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        have hp := signs_sq (h.1 p.1 p.2)
        linear_combination
          H x.1 x.2 * H y.1 y.2 * H x.1 p.1 * H x.2 p.2 * H y.1 p.1 * H y.2 p.2 * hp
      _ = _ := by
        rw [tensor_dot h h]
        by_cases hxy : x = y
        · subst y
          simp [signs_sq (h.1 x.1 x.2), pow_two]
        · simp [hxy]
