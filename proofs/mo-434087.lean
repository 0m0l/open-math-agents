import OMAStatements.S_mo_434087
import Mathlib

namespace OMA.W254

open Matrix

lemma frob {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) :
    ‖WithLp.toLp 2 (E *ᵥ w)‖ ^ 2 ≤ (∑ i, ∑ j, E i j ^ 2) * ‖WithLp.toLp 2 w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, PiLp.toLp_apply]
  rw [Finset.sum_mul]
  gcongr with i
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

noncomputable def cc (m : ℕ) : ℝ := (2:ℝ) ^ ((1:ℝ) / (m + 1))

lemma cc_pos (m : ℕ) : 0 < cc m := by unfold cc; positivity

lemma cc_pow (m : ℕ) : cc m ^ (m + 1) = 2 := by
  unfold cc
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have : (1:ℝ) / (m + 1) * ((m + 1 : ℕ) : ℝ) = 1 := by
    push_cast; field_simp
  rw [this, Real.rpow_one]

noncomputable def M0 (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j => cc m * ((if i = j ∧ j ≠ Fin.last m then 1 else 0) +
    (if j = Fin.last m then 1 / 2 else 0))

lemma M0_mulVec (m : ℕ) (z : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    (M0 m *ᵥ z) i = cc m * ((if i ≠ Fin.last m then z i else 0) + z (Fin.last m) / 2) := by
  simp only [M0, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_add, add_mul,
    Finset.sum_add_distrib]
  congr 1
  · by_cases hi : i = Fin.last m
    · subst hi
      simp only [ne_eq, not_true_eq_false, if_false]
      rw [mul_zero]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [if_neg (fun h => h.2 h.1.symm)]
      simp
    · simp [hi, ite_and, Finset.mul_sum]
  · simp [Finset.mul_sum]; ring

lemma M0_det (m : ℕ) : (M0 m).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · rw [Fin.prod_univ_castSucc]
    simp only [M0, Matrix.of_apply, Fin.castSucc_ne_last, ne_eq, not_false_eq_true, and_self,
      if_true, if_false, add_zero, true_and, and_not_self]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_one, zero_add]
    have := cc_pow m
    rw [pow_succ] at this
    linarith
  · intro i j hij
    have hj : j ≠ Fin.last m := Fin.ne_last_of_lt hij
    have hij' : i ≠ j := (ne_of_lt hij).symm
    simp [M0, hj, hij']


lemma odd_bound (m : ℕ) (z : Fin (m + 1) → ℤ) (hz : ¬ (2 : ℤ) ∣ z (Fin.last m)) :
    (m + 1 : ℝ) * cc m ^ 2 / 4 ≤ ‖WithLp.toLp 2 (M0 m *ᵥ fun i => (z i : ℝ))‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, PiLp.toLp_apply, M0_mulVec]
  have key : ∀ i : Fin (m + 1), cc m ^ 2 / 4 ≤
      (cc m * ((if i ≠ Fin.last m then (z i : ℝ) else 0) + (z (Fin.last m) : ℝ) / 2)) ^ 2 := by
    intro i
    set a : ℤ := if i ≠ Fin.last m then z i else 0 with ha
    have hcast : (if i ≠ Fin.last m then (z i : ℝ) else 0) = (a : ℝ) := by
      rw [ha]; split_ifs <;> simp
    rw [hcast]
    have hne : 2 * a + z (Fin.last m) ≠ 0 := by omega
    have h1 : (1 : ℤ) ≤ (2 * a + z (Fin.last m)) ^ 2 := by
      have : 0 < (2 * a + z (Fin.last m)) ^ 2 := by positivity
      omega
    have h2 : (1 : ℝ) ≤ (2 * (a : ℝ) + (z (Fin.last m) : ℝ)) ^ 2 := by exact_mod_cast h1
    have : (cc m * ((a : ℝ) + (z (Fin.last m) : ℝ) / 2)) ^ 2 =
        cc m ^ 2 / 4 * (2 * (a : ℝ) + (z (Fin.last m) : ℝ)) ^ 2 := by ring
    rw [this]
    have := sq_nonneg (cc m)
    nlinarith
  calc (m + 1 : ℝ) * cc m ^ 2 / 4 = ∑ _i : Fin (m + 1), cc m ^ 2 / 4 := by
        simp; ring
    _ ≤ _ := Finset.sum_le_sum fun i _ => key i

def zz (m : ℕ) (j : Fin (m + 1)) : Fin (m + 1) → ℤ := fun i =>
  if j = Fin.last m then (if i = Fin.last m then 2 else -1) else (if i = j then 1 else 0)

lemma M0_zz (m : ℕ) (j : Fin (m + 1)) :
    (M0 m *ᵥ fun i => ((zz m j i : ℤ) : ℝ)) = Pi.single j (cc m) := by
  ext i
  rw [M0_mulVec]
  by_cases hj : j = Fin.last m
  · subst hj
    by_cases hi : i = Fin.last m
    · subst hi; simp [zz]
    · simp [zz, hi]
  · by_cases hi : i = j
    · subst hi; simp [zz, hj, Ne.symm hj]
    · simp [zz, hj, hi, Pi.single_apply]
      exact Or.inr (Ne.symm hj)

lemma norm_single (m : ℕ) (j : Fin (m + 1)) :
    ‖WithLp.toLp 2 (Pi.single j (cc m) : Fin (m + 1) → ℝ)‖ = cc m := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (cc_pos m).le, EuclideanSpace.norm_sq_eq]
  simp [Pi.single_apply]

end OMA.W254

open OMA.W254 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_434087.main := by
  intro d hd
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  set Minv := (M0 m)⁻¹ with hMinv
  have hdet : IsUnit (M0 m).det := by rw [M0_det]; exact isUnit_one
  have hMM : M0 m * Minv = 1 := Matrix.mul_nonsing_inv _ hdet
  have hMM' : Minv * M0 m = 1 := Matrix.nonsing_inv_mul _ hdet
  let g0 : Matrix.SpecialLinearGroup (Fin (m + 1)) ℝ := ⟨M0 m, M0_det m⟩
  let Eof : Matrix.SpecialLinearGroup (Fin (m + 1)) ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    fun g => (g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) * Minv - 1
  let U : Set (Matrix.SpecialLinearGroup (Fin (m + 1)) ℝ) :=
    {g | ∑ i, ∑ j, (Eof g) i j ^ 2 < (1 / 20 : ℝ) ^ 2}
  have hUopen : IsOpen U := by
    apply isOpen_lt _ continuous_const
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((((continuous_subtype_val.matrix_mul continuous_const).sub
        continuous_const).matrix_elem i j).pow 2)
  have hg0 : g0 ∈ U := by
    show ∑ i, ∑ j, ((M0 m * Minv - 1) i j) ^ 2 < (1 / 20 : ℝ) ^ 2
    rw [hMM]; simp
  -- norm comparison
  have hcmp : ∀ g ∈ U, ∀ x : Fin (m + 1) → ℝ,
      ‖WithLp.toLp 2 ((g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ x)‖ ≤ 21 / 20 * ‖WithLp.toLp 2 (M0 m *ᵥ x)‖ ∧
      19 / 20 * ‖WithLp.toLp 2 (M0 m *ᵥ x)‖ ≤ ‖WithLp.toLp 2 ((g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ x)‖ := by
    intro g hg x
    have hsplit : (g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ x = M0 m *ᵥ x + Eof g *ᵥ (M0 m *ᵥ x) := by
      rw [Matrix.mulVec_mulVec]
      have : Eof g * M0 m = (g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) - M0 m := by
        simp only [Eof, Matrix.sub_mul, Matrix.mul_assoc, hMM', Matrix.mul_one, Matrix.one_mul]
      rw [this, Matrix.sub_mulVec]; abel
    have hE : ‖WithLp.toLp 2 (Eof g *ᵥ (M0 m *ᵥ x))‖ ≤ 1 / 20 * ‖WithLp.toLp 2 (M0 m *ᵥ x)‖ := by
      have h1 := frob (Eof g) (M0 m *ᵥ x)
      have h2 : (∑ i, ∑ j, (Eof g) i j ^ 2) * ‖WithLp.toLp 2 (M0 m *ᵥ x)‖ ^ 2 ≤
          (1 / 20 * ‖WithLp.toLp 2 (M0 m *ᵥ x)‖) ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right hg.le (by positivity)
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp (h1.trans h2)
    rw [hsplit, WithLp.toLp_add]
    constructor
    · calc _ ≤ _ := norm_add_le _ _
        _ ≤ _ := by linarith
    · have := norm_add_le (WithLp.toLp 2 (M0 m *ᵥ x) + WithLp.toLp 2 (Eof g *ᵥ (M0 m *ᵥ x)))
        (-WithLp.toLp 2 (Eof g *ᵥ (M0 m *ᵥ x)))
      rw [add_neg_cancel_right, norm_neg] at this
      linarith
  have hsub : U ⊆ OMA.S_mo_434087.nonBasisMinimaSet (m + 1) := by
    intro g hg ⟨v, hvli, hvspan, hvnorm⟩
    have hgunit : IsUnit (g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := by
      rw [Matrix.isUnit_iff_isUnit_det, g.2]; exact isUnit_one
    have hginj := Matrix.mulVec_injective_iff_isUnit.mpr hgunit
    have hlm : ∀ z, OMA.S_mo_434087.latticeMap g z =
        WithLp.toLp 2 ((g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ fun i => (z i : ℝ)) := fun z => rfl
    -- linear independence of the zz family
    have hli : LinearIndependent ℝ fun j => OMA.S_mo_434087.latticeMap g (zz m j) := by
      have h1 : LinearIndependent ℝ fun j => (fun i => ((zz m j i : ℤ) : ℝ)) := by
        refine LinearIndependent.of_comp ((cc m)⁻¹ • M0 m).mulVecLin ?_
        have hfun : (⇑(((cc m)⁻¹ • M0 m).mulVecLin) ∘ fun j => fun i => ((zz m j i : ℤ) : ℝ)) =
            ⇑(Pi.basisFun ℝ (Fin (m + 1))) := by
          ext j i
          simp only [Function.comp_apply, Matrix.mulVecLin_apply, Matrix.smul_mulVec, M0_zz,
            Pi.basisFun_apply]
          rw [Pi.smul_apply, smul_eq_mul]
          by_cases h : i = j
          · subst h; simp [(cc_pos m).ne']
          · simp [Pi.single_apply, h]
        rw [hfun]
        exact (Pi.basisFun ℝ (Fin (m + 1))).linearIndependent
      have h2 := h1.map' ((WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).symm.toLinearMap ∘ₗ
        (g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).mulVecLin) (LinearMap.ker_eq_bot.mpr
          ((WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).symm.injective.comp hginj))
      exact h2
    have hzzn : ∀ j, ‖OMA.S_mo_434087.latticeMap g (zz m j)‖ ≤ 21 / 20 * cc m := by
      intro j
      rw [hlm]
      have := (hcmp g hg fun i => ((zz m j i : ℤ) : ℝ)).1
      rwa [M0_zz, norm_single] at this
    have hmin : ∀ k, k ≤ m + 1 → OMA.S_mo_434087.successiveMinimum g k ≤ 21 / 20 * cc m := by
      intro k hk
      apply csInf_le ⟨0, fun r hr => hr.1⟩
      refine ⟨by have := cc_pos m; positivity, fun j => OMA.S_mo_434087.latticeMap g
        (zz m (Fin.castLE hk j)), fun j => LinearMap.mem_range_self _ _, ?_, fun j => hzzn _⟩
      exact hli.comp _ (Fin.castLE_injective hk)
    let φ : (Fin (m + 1) → ℤ) →ₗ[ℤ] ZMod 2 :=
      (Int.castAddHom (ZMod 2)).toIntLinearMap.comp (LinearMap.proj (Fin.last m))
    have hφ : ∀ z, φ z = 0 ↔ (2 : ℤ) ∣ z (Fin.last m) := fun z =>
      ZMod.intCast_zmod_eq_zero_iff_dvd _ 2
    let P := (LinearMap.ker φ).map (OMA.S_mo_434087.latticeMap g)
    have hvP : ∀ i, v i ∈ P := by
      intro i
      have hvi : v i ∈ OMA.S_mo_434087.latticeOf g := by
        rw [← hvspan]; exact Submodule.subset_span ⟨i, rfl⟩
      obtain ⟨z, hz⟩ := hvi
      refine ⟨z, ?_, hz⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, hφ]
      by_contra hodd
      have hb := odd_bound m z hodd
      have hlow := (hcmp g hg fun i => (z i : ℝ)).2
      rw [← hlm, hz] at hlow
      have hup : ‖v i‖ ≤ 21 / 20 * cc m := by
        rw [hvnorm]; exact hmin _ (by omega)
      have hm5 : (5 : ℝ) ≤ m + 1 := by
        have : 5 ≤ m + 1 := hd
        exact_mod_cast this
      have hc := cc_pos m
      set N := ‖WithLp.toLp 2 (M0 m *ᵥ fun i => (z i : ℝ))‖
      have hN : 0 ≤ N := norm_nonneg _
      have h5 : 5 * cc m ^ 2 / 4 ≤ N ^ 2 := by nlinarith
      nlinarith
    have hle : OMA.S_mo_434087.latticeOf g ≤ P := by
      rw [← hvspan, Submodule.span_le]
      rintro _ ⟨i, rfl⟩; exact hvP i
    obtain ⟨z, hzk, hz⟩ := hle (LinearMap.mem_range_self (OMA.S_mo_434087.latticeMap g)
      (Pi.single (Fin.last m) 1))
    rw [hlm, hlm] at hz
    have hz2 := congrFun (hginj (WithLp.toLp_injective 2 hz)) (Fin.last m)
    simp only [Pi.single_eq_same, Int.cast_one] at hz2
    have hz3 : z (Fin.last m) = 1 := by exact_mod_cast hz2
    rw [SetLike.mem_coe, LinearMap.mem_ker, hφ, hz3] at hzk
    norm_num at hzk
  have hint : (interior (OMA.S_mo_434087.nonBasisMinimaSet (m + 1))).Nonempty :=
    ⟨g0, mem_interior.mpr ⟨U, hsub, hUopen, hg0⟩⟩
  refine ⟨hint, ?_⟩
  intro _ μ _
  obtain ⟨x, hx⟩ := hint
  exact lt_of_lt_of_le (isOpen_interior.measure_pos μ ⟨x, hx⟩)
    (MeasureTheory.measure_mono interior_subset)

