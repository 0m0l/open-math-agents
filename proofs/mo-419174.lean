import OMAStatements.S_mo_419174

open MeasureTheory Set
open scoped BigOperators
namespace OMA.S_mo_419174

private noncomputable def base (a : ℝ) (k : ℕ) (x : ℝ) := x ^ k * Real.exp (-(a/2) * x^2)
private noncomputable def momentFn (a b : ℝ) (j : ℕ) (x : ℝ) :=
  Real.exp (-a*x^2/2+b*x) * (-x)^j

private theorem integrableBase {a : ℝ} (ha : 0 < a) (k : ℕ) : Integrable (base a k) := by
  have hk : (-1 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg k)
  unfold base
  simpa only [Real.rpow_natCast] using
    (integrable_rpow_mul_exp_neg_mul_sq (half_pos ha) hk)

private theorem intBase {a : ℝ} (ha : 0 < a) (k : ℕ) :
    (∫ x, base a k x) = centered a k := by
  have hk : (-1 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg k)
  have hp := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (k : ℝ))
    (b := a/2) two_pos hk (half_pos ha)
  simp only [Real.rpow_natCast, Real.rpow_two] at hp
  have negHalf : ∫ x in Iic (0 : ℝ), base a k x =
      (-1 : ℝ)^k * ∫ x in Ioi (0 : ℝ), base a k x := by
    calc
      _ = ∫ x in Ioi (0 : ℝ), base a k (-x) := by
        simpa using (integral_comp_neg_Ioi 0 (base a k)).symm
      _ = ∫ x in Ioi (0 : ℝ), (-1 : ℝ)^k * base a k x := by
        apply integral_congr_ae
        filter_upwards with x
        simp only [base, neg_sq, neg_eq_neg_one_mul x, mul_pow]
        ring
      _ = _ := integral_const_mul _ _
  rw [← integral_add_compl measurableSet_Ioi (integrableBase ha k), compl_Ioi, negHalf]
  change (∫ x in Ioi (0 : ℝ), x^k * Real.exp (-(a/2)*x^2)) +
    (-1 : ℝ)^k * (∫ x in Ioi (0 : ℝ), x^k * Real.exp (-(a/2)*x^2)) = _
  rw [hp]
  unfold centered
  ring

private theorem moment {a : ℝ} (ha : 0 < a) (b : ℝ) (j : ℕ) :
    Integrable (momentFn a b j) ∧ (∫ x, momentFn a b j x) = entry a b j := by
  let c (k : ℕ) := Real.exp (b^2/(2*a)) * (-1 : ℝ)^j * (b/a)^(j-k) * (j.choose k : ℝ)
  have shift : (fun y => momentFn a b j (y+b/a)) =
      (fun y => ∑ k ∈ Finset.range (j+1), c k * base a k y) := by
    funext y
    have he : -a*(y+b/a)^2/2+b*(y+b/a) = b^2/(2*a) + (-(a/2)*y^2) := by
      field_simp [ha.ne']; ring
    rw [momentFn, he, Real.exp_add, neg_eq_neg_one_mul (y+b/a), mul_pow, add_pow]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    unfold c base
    ring
  have hi (k : ℕ) : Integrable (fun y => c k * base a k y) :=
    (integrableBase ha k).const_mul _
  constructor
  · apply ((measurePreserving_add_right volume (b/a)).integrable_comp_emb
      (Homeomorph.addRight (b/a)).measurableEmbedding).mp
    change Integrable (fun y => momentFn a b j (y+b/a))
    rw [shift]
    exact integrable_finsetSum _ (fun k _ => hi k)
  · rw [← integral_add_right_eq_self (momentFn a b j) (b/a)]
    change (∫ y, (fun y => momentFn a b j (y+b/a)) y) = _
    rw [shift, integral_finsetSum _ (fun k _ => hi k)]
    unfold entry
    apply Finset.sum_congr rfl
    intro k _
    rw [integral_const_mul, intBase ha]

end OMA.S_mo_419174

open OMA.S_mo_419174 in
theorem OMA.solution : type_of% @OMA.S_mo_419174.main := by
  classical
  intro N a b ha
  let W (x : Fin N → ℝ) := Real.exp (∑ i, (-a i * x i ^ 2 / 2 + b i * x i))
  let T (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) :=
    ∏ i, momentFn (a i) (b i) (σ i).val (x i)
  let sign (σ : Equiv.Perm (Fin N)) : ℝ := (Equiv.Perm.sign σ : ℤ)
  have hdet (x : Fin N → ℝ) : W x * (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x i-x j)) =
      ∑ σ : Equiv.Perm (Fin N), sign σ * T σ x := by
    have h := Matrix.det_vandermonde (fun i => -x i)
    simp only [neg_sub_neg] at h
    rw [← h, ← Matrix.det_transpose, Matrix.det_apply', Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    simp only [W, Real.exp_sum, T, momentFn, Finset.prod_mul_distrib,
      Matrix.transpose_apply, Matrix.vandermonde_apply, sign]
    ring
  let M : Matrix (Fin N) (Fin N) ℝ := fun i j => entry (a i) (b i) j.val
  have hT (σ : Equiv.Perm (Fin N)) : Integrable (T σ) :=
    Integrable.fintype_prod (μ := fun _ => volume)
      (f := fun i => momentFn (a i) (b i) (σ i).val) (fun i => (moment (ha i) _ _).1)
  change (∫ x, W x * _) = M.det
  simp_rw [hdet]
  rw [integral_finsetSum _ (fun σ _ => (hT σ).const_mul (sign σ)),
    ← Matrix.det_transpose, Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  rw [integral_const_mul]
  congr 1
  calc
    (∫ x, T σ x) = ∏ i, ∫ t, momentFn (a i) (b i) (σ i).val t :=
      integral_fintype_prod_volume_eq_prod (fun i => momentFn (a i) (b i) (σ i).val)
    _ = _ := Finset.prod_congr rfl (fun i _ => (moment (ha i) _ _).2)
