import OMAReductions.R_mo_412573_R1

/-! Adapted from @pankajarm's MO412573 proof and @bigdegenenergy's R1 reduction. -/

open PowerSeries OMA.S_mo_412573

namespace SeriesBridge

variable {R : Type} [CommRing R]

lemma frs_eq (n : ℕ) (f : ℕ → R) : finRangeSum n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [finRangeSum, ih, Finset.sum_range_succ]

lemma mk_fpsMul (f g : ℕ → R) : mk (fpsMul f g) = mk f * mk g := by
  ext n
  rw [coeff_mk, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (mk f) * coeff j (mk g)), fpsMul, frs_eq]
  simp

lemma mk_fpsOne : mk (fpsOne : ℕ → R) = 1 := by
  ext n
  cases n <;> simp [fpsOne, coeff_one]

lemma mk_fpsPow (f : ℕ → R) (k : ℕ) : mk (fpsPow f k) = mk f ^ k := by
  induction k with
  | zero => simp [fpsPow, mk_fpsOne]
  | succ k ih => rw [fpsPow, mk_fpsMul, ih, pow_succ]


end SeriesBridge

open SeriesBridge

theorem OMA.solution : OMA.R_mo_412573_R1.H1 := by
  intro R _ f g hg
  have hz : constantCoeff (mk g) = 0 := by simpa using hg
  ext n
  rw [coeff_mk, fpsComp, frs_eq, coeff_subst' (HasSubst.of_constantCoeff_zero' hz),
    finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
  · simp only [← mk_fpsPow, coeff_mk, smul_eq_mul]
  · intro k hk
    by_contra h
    have hnk : n < k := by simpa using h
    obtain ⟨q,hq⟩ := X_dvd_iff.mpr hz
    apply hk
    dsimp only
    rw [hq, mul_pow, coeff_X_pow_mul', if_neg (not_le.mpr hnk)]
    simp
