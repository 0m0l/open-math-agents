import OMAStatements.S_mo_335027

open OMA.S_mo_335027
open scoped Matrix.Norms.L2Operator BigOperators

namespace OMA.P_mo_335027

lemma unitary_diag {n : ℕ} (f : Fin n → ℂ) (hf : ∀ i, ‖f i‖ = 1) :
    Matrix.diagonal f ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  change f i * (starRingEnd ℂ) (f i) = 1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hf i]
  norm_num

end OMA.P_mo_335027

open OMA.P_mo_335027

theorem OMA.solution : type_of% @OMA.S_mo_335027.main := by
  intro C hC δ hδ
  let ε : ℝ := min (δ / 2) (min 1 (Real.pi / (C + 1)))
  have he : 0 < ε := by dsimp [ε]; positivity
  have heδ : ε < δ := by
    exact (min_le_left _ _).trans_lt (by linarith)
  have he1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have heC : C * ε < Real.pi := by
    have h : ε ≤ Real.pi / (C + 1) := (min_le_right _ _).trans (min_le_right _ _)
    have h' := (le_div_iff₀ (by linarith : 0 < C + 1)).mp h
    nlinarith
  obtain ⟨m, hm⟩ := exists_nat_gt (6 * Real.pi / ε)
  let n := m + 3
  have hn : 1 < n := by dsimp [n]; omega
  have hn0 : 0 < (n : ℝ) := by positivity
  have hn2 : (2 : ℝ) < n := by
    dsimp [n]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hn' : (6 * Real.pi / ε) < (n : ℝ) := by
    exact hm.trans (by dsimp [n]; push_cast; linarith)
  letI : NeZero n := ⟨by omega⟩
  let a : ℝ := 2 * Real.pi / n
  have ha : 0 < a := by dsimp [a]; positivity
  have haε : 2 * a < ε := by
    have h := (div_lt_iff₀ he).mp hn'
    dsimp [a]
    rw [← mul_div_assoc, div_lt_iff₀ hn0]
    nlinarith [Real.pi_pos]
  have haπ : a < Real.pi := by
    dsimp [a]
    rw [div_lt_iff₀ hn0]
    nlinarith [Real.pi_pos]
  let w : ℂ := (a : ℂ) * Complex.I
  have hw : ‖w‖ = a := by
    change ‖(a : ℂ) * Complex.I‖ = a
    rw [norm_mul, Complex.norm_of_nonneg ha.le, Complex.norm_I, mul_one]
  have hwn : (n : ℂ) * w = 2 * (Real.pi : ℂ) * Complex.I := by
    dsimp [w, a]
    push_cast
    field_simp [show (n : ℂ) ≠ 0 by exact_mod_cast (show n ≠ 0 by omega)]
  let q := Complex.exp w
  have hq : ‖q‖ = 1 := Complex.norm_exp_ofReal_mul_I a
  have hqn : q ^ n = 1 := by
    rw [← Complex.exp_nat_mul w n, hwn, Complex.exp_two_pi_mul_I]
  let u : Fin n → ℂ := fun i => q ^ i.val
  let e : Fin n ≃ Fin n := Equiv.addRight 1
  let v : Fin n → ℂ := fun i => u (e i)
  have hu : ∀ i, ‖u i‖ = 1 := by intro i; simp [u, norm_pow, hq]
  have hv : ∀ i, v i = u i * q := by
    intro i
    change q ^ (i + 1 : Fin n).val = q ^ i.val * q
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hn, ← pow_eq_pow_mod (i.val + 1) hqn,
      pow_succ]
  have hr : Set.range u = Set.range v := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e.symm i, by simp [v]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨e i, rfl⟩
  refine ⟨ε, n, u, v, he, heδ, hn, unitary_diag u hu,
    unitary_diag v (fun i => hu (e i)), hr, ?_, ?_⟩
  · rw [Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal, pi_norm_lt_iff he]
    intro i
    rw [hv, show u i - u i * q = u i * (1 - q) by ring,
      norm_mul, hu, one_mul, norm_sub_rev]
    have h := Complex.norm_exp_sub_one_le (x := w) (by rw [hw]; linarith)
    exact h.trans_lt (by rw [hw]; exact haε)
  · intro L hL
    by_contra! hsmall
    rw [Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal, pi_norm_lt_iff (mul_pos hC he)] at hsmall
    let D : Fin n → ℂ := fun i => L (v i) - L (u i)
    have hDnorm (i : Fin n) : ‖D i‖ < Real.pi := by
      exact (by simpa only [D, norm_sub_rev] using hsmall i : ‖D i‖ < C * ε).trans heC
    have hD (i : Fin n) : D i = w := by
      have hexp : Complex.exp (D i) = Complex.exp w := by
        change Complex.exp (L (v i) - L (u i)) = Complex.exp w
        rw [Complex.exp_sub, hL _ ⟨e i, rfl⟩, hL _ ⟨i, rfl⟩]
        change v i / u i = Complex.exp w
        rw [hv]
        have hne : u i ≠ 0 := by
          intro h; simpa [h] using hu i
        change u i * q / u i = q
        field_simp
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
      by_cases hk0 : k = 0
      · simpa [hk0] using hk
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
        exact_mod_cast Int.one_le_abs hk0
      have hbig : 2 * Real.pi ≤ ‖D i - w‖ := by
        rw [hk, add_sub_cancel_left, norm_mul, Complex.norm_intCast,
          norm_mul, norm_mul, Complex.norm_I, Complex.norm_of_nonneg Real.pi_pos.le]
        norm_num
        nlinarith [Real.pi_pos]
      have hle := norm_sub_le (D i) w
      rw [hw] at hle
      linarith [hDnorm i]
    have hsum : (∑ i, D i) = 0 := by
      dsimp [D]
      rw [Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (e.sum_comp (fun i => L (u i)))
    simp only [hD, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    rw [hwn] at hsum
    exact (by positivity : (0 : ℝ) < 2 * Real.pi) |>.ne' (by
      have h := congrArg Complex.im hsum
      simpa using h)
