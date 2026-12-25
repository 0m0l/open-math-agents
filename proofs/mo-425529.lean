import OMAStatements.S_mo_425529
import Mathlib

open OMA.S_mo_425529

namespace OMAMo425529Proof

private lemma permMat_mul {k : Type} [Field k] {n : ℕ} (w₁ w₂ : Equiv.Perm (Fin n)) :
    permMat k w₁ * permMat k w₂ = permMat k (w₁ * w₂) := by
  ext i j; simp only [Matrix.mul_apply, permMat, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Equiv.Perm.mul_apply]
  congr

private lemma permMat_one {k : Type} [Field k] {n : ℕ} :
    permMat k (1 : Equiv.Perm (Fin n)) = 1 := by
  ext i j; simp [permMat, Matrix.one_apply]; congr

private lemma permMat_mul_apply {k : Type} [Field k] {n : ℕ} (w : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin n) k) (i j : Fin n) :
    (permMat k w * M) i j = M (w⁻¹ i) j := by
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (w⁻¹ i)]
  · simp
  · intro m _ hm; rw [if_neg]; intro h
    exact hm (by rw [h, show w⁻¹ (w m) = m from w.symm_apply_apply m])
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma mul_permMat_apply {k : Type} [Field k] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) k) (w : Equiv.Perm (Fin n)) (i j : Fin n) :
    (M * permMat k w) i j = M i (w j) := by
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma permMat_det {k : Type} [Field k] {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (permMat k w).det = (Equiv.Perm.sign w : k) := by
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_single w]
  · simp only [permMat, Matrix.of_apply, ite_true, Finset.prod_const_one,
      Units.smul_def, zsmul_eq_mul, mul_one]
  · intro σ _ hσ
    have hex : ∃ j : Fin n, σ j ≠ w j := by
      by_contra h; push Not at h; exact hσ (Equiv.ext h)
    obtain ⟨j, hj⟩ := hex
    have hzero : permMat k w (σ j) j = 0 := by
      simp only [permMat, Matrix.of_apply, if_neg hj]
    rw [Finset.prod_eq_zero (f := fun i => permMat k w (σ i) i) (Finset.mem_univ j) hzero, smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma signDiag_def_eq {k : Type} [Field k] {n : ℕ} (w : Equiv.Perm (Fin n)) :
    let D : Matrix (Fin n) (Fin n) k :=
      Matrix.diagonal fun i => if i.val = 0 then (Equiv.Perm.sign w : k) else 1
    signedPerm k w = D * permMat k w ∧ BPos k D ∧ D.det = (Equiv.Perm.sign w : k) := by
  intro D
  have heq : signedPerm k w = D * permMat k w := by
    ext i j; simp [signedPerm, D, permMat, Matrix.mul_apply, Matrix.diagonal_apply]
  have hsgn_ne : (Equiv.Perm.sign w : k) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign w) with h | h <;> rw [h] <;> norm_num
  have hdet : D.det = (Equiv.Perm.sign w : k) := by
    cases n with
    | zero => simp [D, Matrix.det_isEmpty, show w = 1 from Subsingleton.elim _ _]
    | succ m =>
      rw [Matrix.det_diagonal, Fin.prod_univ_succ]; simp
  have hB : BPos k D := by
    refine ⟨fun i j hij => by simp [D, Matrix.diagonal_apply, ne_of_gt hij], ?_⟩
    rw [hdet]; exact hsgn_ne
  exact ⟨heq, hB, hdet⟩

private lemma bpos_mul {k : Type} [Field k] {n : ℕ} {a b : Matrix (Fin n) (Fin n) k}
    (ha : BPos k a) (hb : BPos k b) : BPos k (a * b) := by
  refine ⟨fun i j hij => ?_, by rw [Matrix.det_mul]; exact mul_ne_zero ha.2 hb.2⟩
  rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro m _
  by_cases hm : m < i
  · rw [ha.1 i m hm, zero_mul]
  · rw [hb.1 m j (lt_of_lt_of_le hij (not_lt.mp hm)), mul_zero]

private lemma tri_det {k : Type} [Field k] {α : Type} [Fintype α] [LinearOrder α]
    {M : Matrix α α k} (h : M.BlockTriangular id) : M.det = ∏ i : α, M i i :=
  Matrix.det_of_isUpperTriangular h

private lemma bpos_inv {k : Type} [Field k] {n : ℕ} {b : Matrix (Fin n) (Fin n) k}
    (hb : BPos k b) : BPos k b⁻¹ := by
  have hunit : IsUnit b.det := isUnit_iff_ne_zero.mpr hb.2
  have hmul : b⁻¹ * b = 1 := Matrix.nonsing_inv_mul b hunit
  refine ⟨fun i j hij => ?_, by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hb.2⟩
  -- Prove by strong induction on j that b⁻¹ i j = 0 for all i > j
  revert i hij
  refine Nat.strongRecOn (motive := fun jv => ∀ (j : Fin n), j.val = jv → ∀ i : Fin n, j < i → b⁻¹ i j = 0) j.val ?_ j rfl
  intro jv ih j hj i hij
  have heq := congrFun (congrFun hmul i) j
  rw [Matrix.mul_apply, Matrix.one_apply, if_neg (ne_of_gt hij)] at heq
  have hsum : (∑ m : Fin n, b⁻¹ i m * b m j) = b⁻¹ i j * b j j := by
    rw [Finset.sum_eq_single j]
    · intro m _ hm
      rcases lt_or_gt_of_ne hm with hlt | hgt
      · rw [ih m.val (by omega) m rfl i (lt_trans hlt hij), zero_mul]
      · rw [hb.1 m j hgt, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum] at heq
  have hbj : b j j ≠ 0 := by
    intro hz
    have hdet0 : b.det = 0 := by
      have htri : b.BlockTriangular id := fun r c hrc => hb.1 r c hrc
      rw [tri_det htri]
      exact Finset.prod_eq_zero (Finset.mem_univ j) hz
    exact hb.2 hdet0
  exact (mul_eq_zero.mp heq).resolve_right hbj

private lemma uw_det {k : Type} [Field k] {n : ℕ} {w : Equiv.Perm (Fin n)}
    {u : Matrix (Fin n) (Fin n) k} (hu : Uw k w u) : u.det = 1 := by
  have htri : u.BlockTriangular id := fun i j hij => hu.2 i j (ne_of_gt hij) (fun h => not_lt_of_gt hij h.1)
  rw [tri_det htri]; simp [hu.1]

private lemma uw_isUpper {k : Type} [Field k] {n : ℕ} {w : Equiv.Perm (Fin n)}
    {u : Matrix (Fin n) (Fin n) k} (hu : Uw k w u) : BPos k u :=
  ⟨fun i j hij => hu.2 i j (ne_of_gt hij) (fun h => not_lt_of_gt hij h.1), by rw [uw_det hu]; norm_num⟩

private lemma uw_mul {k : Type} [Field k] {n : ℕ} {w : Equiv.Perm (Fin n)}
    {u₁ u₂ : Matrix (Fin n) (Fin n) k} (h₁ : Uw k w u₁) (h₂ : Uw k w u₂) : Uw k w (u₁ * u₂) := by
  have hord : ∀ {a b : Fin n}, (a = b ∨ (a < b ∧ w b < w a)) → a ≤ b ∧ w b ≤ w a := by
    rintro a b (rfl | ⟨h1, h2⟩)
    · exact ⟨le_refl _, le_refl _⟩
    · exact ⟨le_of_lt h1, le_of_lt h2⟩
  have hsupp : ∀ (u : Matrix (Fin n) (Fin n) k), Uw k w u → ∀ a b, u a b ≠ 0 → a ≤ b ∧ w b ≤ w a := by
    intro u hu a b hne
    by_cases h : a = b
    · exact hord (Or.inl h)
    · by_cases hi : a < b ∧ w b < w a
      · exact hord (Or.inr hi)
      · exact absurd (hu.2 a b h hi) hne
  constructor
  · intro i; rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [h₁.1, h₂.1]
    · intro m _ hm
      by_cases ha : u₁ i m = 0
      · rw [ha, zero_mul]
      · by_cases hb : u₂ m i = 0
        · rw [hb, mul_zero]
        · have := (hsupp u₁ h₁ i m ha).1; have := (hsupp u₂ h₂ m i hb).1
          exact absurd (le_antisymm ‹_› ‹_›) hm.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i j hij hni; rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro m _
    by_cases ha : u₁ i m = 0
    · rw [ha, zero_mul]
    · by_cases hb : u₂ m j = 0
      · rw [hb, mul_zero]
      · have p1 := hsupp u₁ h₁ i m ha; have p2 := hsupp u₂ h₂ m j hb
        have hle : i ≤ j := le_trans p1.1 p2.1
        have hwle : w j ≤ w i := le_trans p2.2 p1.2
        have hlt : i < j := lt_of_le_of_ne hle hij
        have hwlt : w j < w i := lt_of_le_of_ne hwle (fun he => hij (w.injective he.symm))
        exact absurd ⟨hlt, hwlt⟩ hni

private lemma uw_inv {k : Type} [Field k] {n : ℕ} {w : Equiv.Perm (Fin n)}
    {u : Matrix (Fin n) (Fin n) k} (hu : Uw k w u) : Uw k w u⁻¹ := by
  have hunit : IsUnit u.det := by rw [uw_det hu]; exact isUnit_one
  have hmul : u⁻¹ * u = 1 := Matrix.nonsing_inv_mul u hunit
  have hB : BPos k u⁻¹ := bpos_inv (uw_isUpper hu)
  have hdiag : ∀ i : Fin n, u⁻¹ i i = 1 := by
    intro i; have heq := congrFun (congrFun hmul i) i
    rw [Matrix.mul_apply, Matrix.one_apply, if_pos rfl, Finset.sum_eq_single i] at heq
    · simpa [hu.1] using heq
    · intro m _ hm
      rcases lt_or_gt_of_ne hm with hlt | hgt
      · rw [hB.1 i m hlt, zero_mul]
      · rw [hu.2 m i (ne_of_gt hgt) (fun h => not_lt_of_gt hgt h.1), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨hdiag, ?_⟩
  -- Strong induction on (j.val - i.val): u⁻¹ i j = 0 when i < j and w i < w j
  intro i j hij hni
  by_cases hgt : j < i
  · exact hB.1 i j hgt
  · have hlt : i < j := lt_of_le_of_ne (not_lt.mp hgt) hij
    have hwlt : w i < w j := lt_of_le_of_ne (not_lt.mp (fun h => hni ⟨hlt, h⟩)) (fun h => hij (w.injective h))
    generalize hd0 : j.val - i.val = d
    clear hgt
    revert i j hij hni hlt hwlt hd0
    refine Nat.strongRecOn (motive := fun d => ∀ i j : Fin n, i ≠ j → ¬(i < j ∧ w j < w i) → i < j → w i < w j → j.val - i.val = d → u⁻¹ i j = 0) d ?_
    intro d ih i j hij hni hlt hwlt hd
    have heq := congrFun (congrFun hmul i) j
    rw [Matrix.mul_apply, Matrix.one_apply, if_neg (ne_of_lt hlt)] at heq
    have hsum : (∑ m : Fin n, u⁻¹ i m * u m j) = u⁻¹ i j := by
      rw [Finset.sum_eq_single j]
      · simp [hu.1]
      · intro m _ hm
        by_cases h1 : m < i
        · rw [hB.1 i m h1, zero_mul]
        · by_cases h2 : j < m
          · rw [hu.2 m j (ne_of_gt h2) (fun h => not_lt_of_gt h2 h.1), mul_zero]
          · by_cases hm_eq : m = i
            · rw [hm_eq, hu.2 i j (ne_of_lt hlt) (fun h => not_lt_of_gt h.2 hwlt), mul_zero]
            · have him : i < m := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm hm_eq)
              have hmj : m < j := lt_of_le_of_ne (not_lt.mp h2) hm
              by_cases hwm : w i < w m
              · rw [ih (m.val - i.val) (by omega) i m (ne_of_lt him) (fun h => not_lt_of_gt hwm h.2) him hwm rfl, zero_mul]
              · have hwmi : w m < w i := lt_of_le_of_ne (not_lt.mp hwm) (fun h => hm_eq (w.injective h))
                rw [hu.2 m j (ne_of_lt hmj) (fun h => not_lt_of_gt (lt_trans hwmi hwlt) h.2), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rwa [hsum] at heq

private lemma bruhat_unique_w {k : Type} [Field k] {n : ℕ}
    {w₁ w₂ : Equiv.Perm (Fin n)} {b : Matrix (Fin n) (Fin n) k}
    {u : Matrix (Fin n) (Fin n) k} (hb : BPos k b) (hu : BPos k u)
    (heq : permMat k w₁ = b * permMat k w₂ * u) : w₁ = w₂ := by
  -- Compare rank of bottom-left submatrix (rows ≥ r, cols ≤ c)!
  have hcount : ∀ (r c : Fin n),
      (Finset.univ.filter fun j : Fin n => j ≤ c ∧ r ≤ w₁ j).card =
      (Finset.univ.filter fun j : Fin n => j ≤ c ∧ r ≤ w₂ j).card := by
    intro r c
    let Rset : Type := {i : Fin n // r ≤ i}
    let Cset : Type := {j : Fin n // j ≤ c}
    let subMap : Matrix (Fin n) (Fin n) k → (Cset → k) →ₗ[k] (Rset → k) := fun M =>
      { toFun := fun v i => ∑ j : Cset, M i.1 j.1 * v j
        map_add' := fun v w => by funext i; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun t v => by funext i; simp [mul_left_comm, Finset.mul_sum] }
    let Lmap : (Rset → k) →ₗ[k] (Rset → k) :=
      { toFun := fun v i => ∑ m : Rset, b i.1 m.1 * v m
        map_add' := fun v w => by funext i; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun t v => by funext i; simp [mul_left_comm, Finset.mul_sum] }
    let Rmap : (Cset → k) →ₗ[k] (Cset → k) :=
      { toFun := fun v j => ∑ m : Cset, u j.1 m.1 * v m
        map_add' := fun v w => by funext j; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun t v => by funext j; simp [mul_left_comm, Finset.mul_sum] }
    have hcomp : subMap (b * permMat k w₂ * u) = Lmap.comp ((subMap (permMat k w₂)).comp Rmap) := by
      apply LinearMap.ext; intro v; funext i
      simp only [LinearMap.comp_apply, subMap, Lmap, Rmap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply]
      have h1 : ∀ (j : Cset), ∑ x : Fin n, (∑ m : Fin n, b i.1 m * permMat k w₂ m x) * u x j.1 * v j =
          ∑ m : Rset, ∑ x : Cset, b i.1 m.1 * permMat k w₂ m.1 x.1 * (u x.1 j.1 * v j) := by
        intro j
        have hdrop_m : ∀ m : Fin n, ¬ r ≤ m → (∑ x : Fin n, b i.1 m * permMat k w₂ m x * u x j.1 * v j) = 0 := by
          intro m hm; have : b i.1 m = 0 := hb.1 i.1 m (lt_of_not_ge hm |> fun h => lt_of_lt_of_le h i.2)
          simp [this]
        have hdrop_x : ∀ x : Fin n, ¬ x ≤ c → ∀ m : Fin n, b i.1 m * permMat k w₂ m x * u x j.1 * v j = 0 := by
          intro x hx m; have : u x j.1 = 0 := hu.1 x j.1 (lt_of_le_of_lt j.2 (lt_of_not_ge hx))
          simp [this]
        have hLHS : ∑ x : Fin n, (∑ m : Fin n, b i.1 m * permMat k w₂ m x) * u x j.1 * v j =
            ∑ m : Fin n, ∑ x : Fin n, b i.1 m * permMat k w₂ m x * u x j.1 * v j := by
          simp_rw [Finset.sum_mul]; exact Finset.sum_comm
        rw [hLHS]
        have hstep1 : (∑ m : Fin n, ∑ x : Fin n, b i.1 m * permMat k w₂ m x * u x j.1 * v j) =
            ∑ m : Rset, ∑ x : Fin n, b i.1 m.1 * permMat k w₂ m.1 x * u x j.1 * v j := by
          calc (∑ m : Fin n, ∑ x : Fin n, b i.1 m * permMat k w₂ m x * u x j.1 * v j)
              = ∑ m ∈ Finset.univ.filter (fun m : Fin n => r ≤ m),
                  ∑ x : Fin n, b i.1 m * permMat k w₂ m x * u x j.1 * v j := by
                symm; exact Finset.sum_filter_of_ne (fun m _ hm => by_contra fun h => hm (hdrop_m m h))
            _ = ∑ m : Rset, ∑ x : Fin n, b i.1 m.1 * permMat k w₂ m.1 x * u x j.1 * v j := by
                rw [Finset.sum_subtype (Finset.univ.filter fun m : Fin n => r ≤ m) (p := fun m => r ≤ m) (by simp)]
        rw [hstep1]
        apply Finset.sum_congr rfl; intro (m : Rset) _
        calc (∑ x : Fin n, b i.1 m.1 * permMat k w₂ m.1 x * u x j.1 * v j)
            = ∑ x ∈ Finset.univ.filter (fun x : Fin n => x ≤ c),
                b i.1 m.1 * permMat k w₂ m.1 x * u x j.1 * v j := by
              symm; exact Finset.sum_filter_of_ne (fun x _ hx => by_contra fun h => hx (hdrop_x x h m.1))
          _ = ∑ x : Cset, b i.1 m.1 * permMat k w₂ m.1 x.1 * (u x.1 j.1 * v j) := by
              rw [Finset.sum_subtype (Finset.univ.filter fun x : Fin n => x ≤ c) (p := fun x => x ≤ c) (by simp)]
              refine Finset.sum_congr rfl fun x _ => by ring
      calc ∑ j : Cset, (∑ x : Fin n, (∑ m : Fin n, b i.1 m * permMat k w₂ m x) * u x j.1) * v j
          = ∑ j : Cset, ∑ x : Fin n, (∑ m : Fin n, b i.1 m * permMat k w₂ m x) * u x j.1 * v j := by
            congr 1; ext j; rw [Finset.sum_mul]
        _ = ∑ j : Cset, ∑ m : Rset, ∑ x : Cset, b i.1 m.1 * permMat k w₂ m.1 x.1 * (u x.1 j.1 * v j) := by
            congr 1; ext j; exact h1 j
        _ = ∑ m : Rset, b i.1 m.1 * ∑ x : Cset, permMat k w₂ m.1 x.1 * ∑ j : Cset, u x.1 j.1 * v j := by
            rw [Finset.sum_comm]; congr 1; ext m
            rw [Finset.sum_comm, Finset.mul_sum]; congr 1; ext x
            simp_rw [Finset.mul_sum]; congr 1; ext j; ring
    have hL_bij : Function.Bijective Lmap := by
      have hsub_det : (Matrix.of (fun i j : Rset => b i.1 j.1)).det ≠ 0 := by
        have htri : (Matrix.of (fun i j : Rset => b i.1 j.1)).BlockTriangular id := fun i j hij => hb.1 i.1 j.1 hij
        have hdet_eq : (Matrix.of (fun i j : Rset => b i.1 j.1)).det = ∏ i : Rset, b i.1 i.1 :=
          (tri_det htri).trans (Fintype.prod_congr _ _ fun _ => rfl)
        rw [hdet_eq]; apply Finset.prod_ne_zero_iff.mpr; intro i _
        intro hz
        have hbtri : b.BlockTriangular id := fun x y hxy => hb.1 x y hxy
        exact hb.2 (by rw [tri_det hbtri]; exact Finset.prod_eq_zero (Finset.mem_univ i.1) hz)
      have hlin : Lmap = (Matrix.of (fun i j : Rset => b i.1 j.1)).mulVecLin := by
        apply LinearMap.ext; intro v; funext i; simp [Lmap, Matrix.mulVec, dotProduct]
      rw [hlin]
      have hU : IsUnit (Matrix.of (fun i j : Rset => b i.1 j.1)).det := isUnit_iff_ne_zero.mpr hsub_det
      exact Function.bijective_iff_has_inverse.mpr ⟨(Matrix.of (fun i j : Rset => b i.1 j.1))⁻¹.mulVecLin,
        fun v => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hU],
        fun v => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU]⟩
    have hR_bij : Function.Bijective Rmap := by
      have hsub_det : (Matrix.of (fun i j : Cset => u i.1 j.1)).det ≠ 0 := by
        have htri : (Matrix.of (fun i j : Cset => u i.1 j.1)).BlockTriangular id := fun i j hij => hu.1 i.1 j.1 hij
        have hdet_eq : (Matrix.of (fun i j : Cset => u i.1 j.1)).det = ∏ i : Cset, u i.1 i.1 :=
          (tri_det htri).trans (Fintype.prod_congr _ _ fun _ => rfl)
        rw [hdet_eq]; apply Finset.prod_ne_zero_iff.mpr; intro i _
        intro hz
        have hutri : u.BlockTriangular id := fun x y hxy => hu.1 x y hxy
        exact hu.2 (by rw [tri_det hutri]; exact Finset.prod_eq_zero (Finset.mem_univ i.1) hz)
      have hlin : Rmap = (Matrix.of (fun i j : Cset => u i.1 j.1)).mulVecLin := by
        apply LinearMap.ext; intro v; funext i; simp [Rmap, Matrix.mulVec, dotProduct]
      rw [hlin]
      have hU : IsUnit (Matrix.of (fun i j : Cset => u i.1 j.1)).det := isUnit_iff_ne_zero.mpr hsub_det
      exact Function.bijective_iff_has_inverse.mpr ⟨(Matrix.of (fun i j : Cset => u i.1 j.1))⁻¹.mulVecLin,
        fun v => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hU],
        fun v => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU]⟩
    have hrank_eq : Module.finrank k (LinearMap.range (subMap (permMat k w₁))) =
        Module.finrank k (LinearMap.range (subMap (permMat k w₂))) := by
      rw [heq, hcomp]
      have hrangeR : LinearMap.range Rmap = ⊤ := LinearMap.range_eq_top.mpr hR_bij.2
      rw [LinearMap.range_comp, LinearMap.range_comp, hrangeR, Submodule.map_top]
      exact LinearEquiv.finrank_map_eq (LinearEquiv.ofBijective Lmap hL_bij) _
    have hrank_perm : ∀ w : Equiv.Perm (Fin n),
        Module.finrank k (LinearMap.range (subMap (permMat k w))) =
        (Finset.univ.filter fun j : Fin n => j ≤ c ∧ r ≤ w j).card := by
      intro w
      let S := {j : Fin n // j ≤ c ∧ r ≤ w j}
      let emb : (S → k) →ₗ[k] (Rset → k) :=
        { toFun := fun f i => if h : w⁻¹ i.1 ≤ c then f ⟨w⁻¹ i.1, h, by simpa using i.2⟩ else 0
          map_add' := fun f g => by funext i; dsimp; split_ifs <;> simp
          map_smul' := fun t f => by funext i; dsimp; split_ifs <;> simp }
      have hemb_inj : Function.Injective emb := by
        intro f g hfg; funext s
        have := congrFun hfg ⟨w s.1, s.2.2⟩
        simp [emb, s.2.1] at this; exact this
      have hrange : LinearMap.range (subMap (permMat k w)) = LinearMap.range emb := by
        ext v; constructor
        · rintro ⟨f, rfl⟩
          refine ⟨fun s => f ⟨s.1, s.2.1⟩, ?_⟩
          funext i; simp only [subMap, emb, LinearMap.coe_mk, AddHom.coe_mk, permMat, Matrix.of_apply, ite_mul, one_mul, zero_mul]
          by_cases h : w⁻¹ i.1 ≤ c
          · rw [dif_pos h, Finset.sum_eq_single ⟨w⁻¹ i.1, h⟩]
            · simp
            · intro j _ hj; rw [if_neg]; intro hij; apply hj; apply Subtype.ext
              change j.1 = w⁻¹ i.1; rw [hij, show w⁻¹ (w j.1) = j.1 from w.symm_apply_apply j.1]
            · intro h'; exact absurd (Finset.mem_univ _) h'
          · rw [dif_neg h]; symm; apply Finset.sum_eq_zero; intro j _
            rw [if_neg]; intro hij; exact h (by rw [hij, show w⁻¹ (w j.1) = j.1 from w.symm_apply_apply j.1]; exact j.2)
        · rintro ⟨f, rfl⟩
          refine ⟨fun j => if h : r ≤ w j.1 then f ⟨j.1, j.2, h⟩ else 0, ?_⟩
          funext i; simp only [subMap, emb, LinearMap.coe_mk, AddHom.coe_mk, permMat, Matrix.of_apply, ite_mul, one_mul, zero_mul]
          by_cases h : w⁻¹ i.1 ≤ c
          · rw [dif_pos h, Finset.sum_eq_single ⟨w⁻¹ i.1, h⟩]
            · simp [i.2]
            · intro j _ hj; rw [if_neg]; intro hij; apply hj; apply Subtype.ext
              change j.1 = w⁻¹ i.1; rw [hij, show w⁻¹ (w j.1) = j.1 from w.symm_apply_apply j.1]
            · intro h'; exact absurd (Finset.mem_univ _) h'
          · rw [dif_neg h]; apply Finset.sum_eq_zero; intro j _
            rw [if_neg]; intro hij; exact h (by rw [hij, show w⁻¹ (w j.1) = j.1 from w.symm_apply_apply j.1]; exact j.2)
      rw [hrange, LinearMap.finrank_range_of_inj hemb_inj, Module.finrank_pi, Fintype.card_subtype]
    rw [← hrank_perm w₁, ← hrank_perm w₂, hrank_eq]
  -- Deduce w₁ = w₂ from hcount!
  have hle_eq : ∀ (j r : Fin n), r ≤ w₁ j ↔ r ≤ w₂ j := by
    intro j r
    by_cases hj : j.val = 0
    · have h1 := hcount r j
      have hfilt : ∀ w : Equiv.Perm (Fin n),
          (Finset.univ.filter fun x : Fin n => x ≤ j ∧ r ≤ w x) = if r ≤ w j then {j} else ∅ := by
        intro w; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hx : x ≤ j ↔ x = j := ⟨fun h => Fin.ext (by have := h; simp only [Fin.le_def] at this; omega), fun h => h ▸ le_refl _⟩
        rw [hx]; split_ifs with hw
        · simp only [Finset.mem_singleton]; exact ⟨fun ⟨he, _⟩ => he, fun he => ⟨he, he ▸ hw⟩⟩
        · simp only [Finset.notMem_empty, iff_false]; rintro ⟨rfl, hr⟩; exact hw hr
      rw [hfilt w₁, hfilt w₂] at h1
      by_cases p1 : r ≤ w₁ j <;> by_cases p2 : r ≤ w₂ j <;> simp [p1, p2] at h1 ⊢
    · let jp : Fin n := ⟨j.val - 1, by omega⟩
      have hsplit : ∀ w : Equiv.Perm (Fin n),
          (Finset.univ.filter fun x : Fin n => x ≤ j ∧ r ≤ w x).card =
          (Finset.univ.filter fun x : Fin n => x ≤ jp ∧ r ≤ w x).card + if r ≤ w j then 1 else 0 := by
        intro w
        have hsub : (Finset.univ.filter fun x : Fin n => x ≤ j ∧ r ≤ w x) =
            (Finset.univ.filter fun x : Fin n => x ≤ jp ∧ r ≤ w x) ∪ if r ≤ w j then {j} else ∅ := by
          ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with hw
          · simp only [Finset.mem_singleton]
            constructor
            · rintro ⟨hx, hr⟩
              by_cases hx' : x = j
              · exact Or.inr hx'
              · refine Or.inl ⟨?_, hr⟩
                simp only [Fin.le_def, jp]
                have hxv : x.val ≤ j.val := hx
                have hne : x.val ≠ j.val := fun he => hx' (Fin.ext he)
                omega
            · rintro (⟨hx, hr⟩ | rfl)
              · exact ⟨le_trans hx (by simp only [Fin.le_def, jp]; omega), hr⟩
              · exact ⟨le_refl _, hw⟩
          · simp only [Finset.notMem_empty, or_false]
            constructor
            · rintro ⟨hx, hr⟩
              refine ⟨?_, hr⟩
              have hxne : x ≠ j := fun he => hw (he ▸ hr)
              have hxv : x.val ≤ j.val := hx
              have hne : x.val ≠ j.val := fun he => hxne (Fin.ext he)
              simp only [Fin.le_def, jp]; omega
            · rintro ⟨hx, hr⟩; exact ⟨le_trans hx (by simp only [Fin.le_def, jp]; omega), hr⟩
        have hdisj : Disjoint (Finset.univ.filter fun x : Fin n => x ≤ jp ∧ r ≤ w x) (if r ≤ w j then {j} else ∅) := by
          split_ifs
          · rw [Finset.disjoint_singleton_right]; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
            intro hx; simp only [Fin.le_def, jp] at hx; omega
          · exact Finset.disjoint_empty_right _
        rw [hsub, Finset.card_union_of_disjoint hdisj]; split_ifs <;> simp
      have h1 := hcount r j; have h2 := hcount r jp
      rw [hsplit w₁, hsplit w₂, h2] at h1
      by_cases p1 : r ≤ w₁ j <;> by_cases p2 : r ≤ w₂ j <;> simp [p1, p2] at h1 ⊢
  apply Equiv.ext; intro j
  exact le_antisymm ((hle_eq j (w₁ j)).mp (le_refl _)) ((hle_eq j (w₂ j)).mpr (le_refl _))

private lemma bruhat_gl_unique {k : Type} [Field k] {n : ℕ}
    {g : Matrix (Fin n) (Fin n) k}
    {w₁ w₂ : Equiv.Perm (Fin n)} {b₁ b₂ u₁ u₂ : Matrix (Fin n) (Fin n) k}
    (hb₁ : BPos k b₁) (hb₂ : BPos k b₂) (hu₁ : Uw k w₁ u₁) (hu₂ : Uw k w₂ u₂)
    (heq₁ : g = b₁ * permMat k w₁ * u₁) (heq₂ : g = b₂ * permMat k w₂ * u₂) :
    w₁ = w₂ ∧ b₁ = b₂ ∧ u₁ = u₂ := by
  have hb₁_u : IsUnit b₁.det := isUnit_iff_ne_zero.mpr hb₁.2
  have hu₁_u : IsUnit u₁.det := by rw [uw_det hu₁]; exact isUnit_one
  have hrel : permMat k w₁ = (b₁⁻¹ * b₂) * permMat k w₂ * (u₂ * u₁⁻¹) := by
    have h := heq₁.symm.trans heq₂
    have := congrArg (fun M => b₁⁻¹ * M * u₁⁻¹) h
    have hL : b₁⁻¹ * (b₁ * permMat k w₁ * u₁) * u₁⁻¹ = permMat k w₁ := by
      calc b₁⁻¹ * (b₁ * permMat k w₁ * u₁) * u₁⁻¹
          = (b₁⁻¹ * b₁) * permMat k w₁ * (u₁ * u₁⁻¹) := by simp only [Matrix.mul_assoc]
        _ = permMat k w₁ := by rw [Matrix.nonsing_inv_mul b₁ hb₁_u, Matrix.mul_nonsing_inv u₁ hu₁_u, Matrix.one_mul, Matrix.mul_one]
    have hR : b₁⁻¹ * (b₂ * permMat k w₂ * u₂) * u₁⁻¹ = (b₁⁻¹ * b₂) * permMat k w₂ * (u₂ * u₁⁻¹) := by
      simp only [Matrix.mul_assoc]
    rwa [hL, hR] at this
  have hw : w₁ = w₂ := bruhat_unique_w (bpos_mul (bpos_inv hb₁) hb₂) (bpos_mul (uw_isUpper hu₂) (uw_isUpper (uw_inv hu₁))) hrel
  subst hw
  have hv : Uw k w₁ (u₂ * u₁⁻¹) := uw_mul hu₂ (uw_inv hu₁)
  have hconj : permMat k w₁ * (u₂ * u₁⁻¹)⁻¹ * permMat k w₁⁻¹ = b₁⁻¹ * b₂ := by
    have hvinv : IsUnit (u₂ * u₁⁻¹).det := by rw [uw_det hv]; exact isUnit_one
    have hpw : permMat k w₁ * permMat k w₁⁻¹ = 1 := by rw [permMat_mul, mul_inv_cancel, permMat_one]
    have h1 := congrArg (fun M => M * (u₂ * u₁⁻¹)⁻¹ * permMat k w₁⁻¹) hrel
    simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hvinv, hpw] using h1
  have hvinv_uw : Uw k w₁ (u₂ * u₁⁻¹)⁻¹ := uw_inv hv
  have hconj_eq_one : permMat k w₁ * (u₂ * u₁⁻¹)⁻¹ * permMat k w₁⁻¹ = 1 := by
    ext i j
    rw [mul_permMat_apply, permMat_mul_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp [hvinv_uw.1]
    · rw [if_neg hij]
      by_cases hlt : j < i
      · have hB := bpos_mul (bpos_inv hb₁) hb₂
        have := congrFun (congrFun hconj i) j
        rw [mul_permMat_apply, permMat_mul_apply, hB.1 i j hlt] at this; exact this
      · have h1 : i < j := lt_of_le_of_ne (not_lt.mp hlt) hij
        exact hvinv_uw.2 (w₁⁻¹ i) (w₁⁻¹ j) (fun h => hij (w₁⁻¹.injective h))
          (fun h => not_lt_of_gt (by simpa using h1) (by simpa using h.2))
  have hv_one : u₂ * u₁⁻¹ = 1 := by
    have hpw1 : permMat k w₁⁻¹ * permMat k w₁ = 1 := by rw [permMat_mul, inv_mul_cancel, permMat_one]
    have hpw2 : permMat k w₁ * permMat k w₁⁻¹ = 1 := by rw [permMat_mul, mul_inv_cancel, permMat_one]
    have h1 : (u₂ * u₁⁻¹)⁻¹ = 1 := by
      have := congrArg (fun M => permMat k w₁⁻¹ * M * permMat k w₁) hconj_eq_one
      have hL : permMat k w₁⁻¹ * (permMat k w₁ * (u₂ * u₁⁻¹)⁻¹ * permMat k w₁⁻¹) * permMat k w₁ = (u₂ * u₁⁻¹)⁻¹ := by
        calc permMat k w₁⁻¹ * (permMat k w₁ * (u₂ * u₁⁻¹)⁻¹ * permMat k w₁⁻¹) * permMat k w₁
            = (permMat k w₁⁻¹ * permMat k w₁) * (u₂ * u₁⁻¹)⁻¹ * (permMat k w₁⁻¹ * permMat k w₁) := by simp only [Matrix.mul_assoc]
          _ = (u₂ * u₁⁻¹)⁻¹ := by rw [hpw1, Matrix.one_mul, Matrix.mul_one]
      have hR : permMat k w₁⁻¹ * 1 * permMat k w₁ = 1 := by rw [Matrix.mul_one, hpw1]
      rwa [hL, hR] at this
    have hvinv_u : IsUnit (u₂ * u₁⁻¹).det := by rw [uw_det hv]; exact isUnit_one
    calc u₂ * u₁⁻¹ = (u₂ * u₁⁻¹) * 1 := (Matrix.mul_one _).symm
      _ = (u₂ * u₁⁻¹) * (u₂ * u₁⁻¹)⁻¹ := by rw [h1]
      _ = 1 := Matrix.mul_nonsing_inv _ hvinv_u
  have hu : u₁ = u₂ := by
    calc u₁ = 1 * u₁ := (Matrix.one_mul _).symm
      _ = (u₂ * u₁⁻¹) * u₁ := by rw [hv_one]
      _ = u₂ := by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu₁_u, Matrix.mul_one]
  have hb : b₁ = b₂ := by
    have hb_rel : b₁⁻¹ * b₂ = 1 := hconj.symm.trans hconj_eq_one
    calc b₁ = b₁ * 1 := (Matrix.mul_one _).symm
      _ = b₁ * (b₁⁻¹ * b₂) := by rw [hb_rel]
      _ = b₂ := by rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hb₁_u, Matrix.one_mul]
  exact ⟨rfl, hb, hu⟩

private lemma bruhat_gl_exists {k : Type} [Field k] :
    ∀ (n : ℕ) (g : Matrix (Fin n) (Fin n) k), g.det ≠ 0 →
      ∃ (w : Equiv.Perm (Fin n)) (b u : Matrix (Fin n) (Fin n) k),
        BPos k b ∧ Uw k w u ∧ g = b * permMat k w * u := by
  intro n; induction n with
  | zero =>
    intro g _
    refine ⟨1, 1, 1, ⟨fun i => Fin.elim0 i, by simp⟩, ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, ?_⟩
    ext i; exact Fin.elim0 i
  | succ m ih =>
    intro g hg
    classical
    -- Find largest row r0 with g r0 0 ≠ 0
    let nzRows : Finset (Fin (m + 1)) := Finset.univ.filter fun r => g r 0 ≠ 0
    have hnz : nzRows.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hcol0 : ∀ r : Fin (m + 1), g r 0 = 0 := fun r => by
        by_contra hne
        have : r ∈ nzRows := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        simp [hempty] at this
      exact hg (Matrix.det_eq_zero_of_column_eq_zero 0 hcol0)
    let r0 : Fin (m + 1) := nzRows.max' hnz
    have hr0_ne : g r0 0 ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem nzRows hnz)).2
    have hr0_max : ∀ r : Fin (m + 1), r0 < r → g r 0 = 0 := by
      intro r hr; by_contra hne
      have hmem : r ∈ nzRows := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      exact not_le_of_gt hr (Finset.le_max' nzRows r hmem)
    -- Step 1: Left-multiply by E ∈ BPos to make col 0 equal to e_{r0}
    let E : Matrix (Fin (m + 1)) (Fin (m + 1)) k := Matrix.of fun i j =>
      if i = j then (if i = r0 then (g r0 0)⁻¹ else 1)
      else if j = r0 ∧ i < r0 then -g i 0 * (g r0 0)⁻¹
      else 0
    have hE_B : BPos k E := by
      refine ⟨fun i j hij => by
        simp only [E, Matrix.of_apply, if_neg (ne_of_gt hij)]
        rw [if_neg (fun h => not_lt_of_gt (h.1 ▸ hij) h.2)], ?_⟩
      have htri : E.BlockTriangular id := fun i j hij => by
        dsimp only [id] at hij
        simp only [E, Matrix.of_apply, if_neg (ne_of_gt hij)]
        rw [if_neg (fun h => not_lt_of_gt (h.1 ▸ hij) h.2)]
      rw [tri_det htri]; apply Finset.prod_ne_zero_iff.mpr; intro i _
      simp only [E, Matrix.of_apply, ite_true]; split_ifs
      · exact inv_ne_zero hr0_ne
      · norm_num
    let g1 := E * g
    have hg1_col0 : ∀ i : Fin (m + 1), g1 i 0 = if i = r0 then 1 else 0 := by
      intro i; simp only [g1, Matrix.mul_apply, E, Matrix.of_apply]
      by_cases hi : i = r0
      · subst hi; rw [if_pos rfl, Finset.sum_eq_single r0]
        · simp [inv_mul_cancel₀ hr0_ne]
        · intro j _ hj; simp [hj, Ne.symm hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hi]
        by_cases hlt : i < r0
        · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sum_eq_single r0]
          · simp only [ite_true, hi, ite_false, one_mul, hlt, and_true, Ne.symm hi]
            field_simp [hr0_ne]; ring
          · intro j hj hjr; have hji : j ≠ i := Finset.ne_of_mem_erase hj
            simp [Ne.symm hji, hjr]
          · intro h; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ _⟩) h
        · rw [if_neg hi]; apply Finset.sum_eq_zero; intro j _
          by_cases hji : i = j
          · subst hji; simp [hi, hr0_max i (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hi))]
          · simp [hji, hlt]
    -- Step 2: Right-multiply by R ∈ U⁺ to zero out row r0 for j > 0
    let c : Fin (m + 1) → k := fun j => if j = 0 then 0 else g1 r0 j
    let R : Matrix (Fin (m + 1)) (Fin (m + 1)) k := Matrix.of fun i j =>
      if i = j then 1 else if i = 0 then -c j else 0
    let Rinv : Matrix (Fin (m + 1)) (Fin (m + 1)) k := Matrix.of fun i j =>
      if i = j then 1 else if i = 0 then c j else 0
    have hRR : R * Rinv = 1 := by
      ext i j; simp only [Matrix.mul_apply, R, Rinv, Matrix.of_apply, Matrix.one_apply]
      by_cases hi : i = 0
      · subst hi
        by_cases hj : j = 0
        · subst hj
          rw [if_pos rfl, Finset.sum_eq_single 0]
          · simp
          · intro x _ hx; simp [Ne.symm hx, hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [if_neg (Ne.symm hj), ← Finset.add_sum_erase _ _ (Finset.mem_univ 0),
            Finset.sum_eq_single j]
          · simp [hj, Ne.symm hj]
          · intro x hx hxj; have hx0 : x ≠ 0 := Finset.ne_of_mem_erase hx
            simp [Ne.symm hx0, hxj, hx0]
          · intro h; exact absurd (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩) h
      · rw [Finset.sum_eq_single i]
        · simp [hi]
        · intro x _ hxi; simp [Ne.symm hxi, hi]
        · intro h; exact absurd (Finset.mem_univ _) h
    let g2 := g1 * R
    have hg2_col0 : ∀ i : Fin (m + 1), g2 i 0 = if i = r0 then 1 else 0 := by
      intro i; simp only [g2, Matrix.mul_apply, R, Matrix.of_apply]
      rw [Finset.sum_eq_single 0]
      · simp [hg1_col0 i]
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hg2_row : ∀ j : Fin (m + 1), g2 r0 j = if j = 0 then 1 else 0 := by
      intro j; by_cases hj : j = 0
      · subst hj; simp [hg2_col0]
      · rw [if_neg hj]; simp only [g2, Matrix.mul_apply, R, Matrix.of_apply]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), Finset.sum_eq_single j]
        · simp [hj, Ne.symm hj, hg1_col0 r0, c]
        · intro x hx hxj; have hx0 : x ≠ 0 := Finset.ne_of_mem_erase hx
          simp [hxj, hx0]
        · intro h; exact absurd (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩) h
    -- Step 3: Extract m × m minor g' deleting row r0 and col 0
    let g' : Matrix (Fin m) (Fin m) k := Matrix.of fun i j => g2 (r0.succAbove i) j.succ
    have hg'_det : g'.det ≠ 0 := by
      have hg2_det : g2.det ≠ 0 := by
        have hR_det : R.det = 1 := by
          have htri : R.BlockTriangular id := fun i j hij => by
            dsimp only [id] at hij
            simp only [R, Matrix.of_apply, if_neg (ne_of_gt hij)]
            rw [if_neg (fun h => not_lt_zero' (h ▸ hij))]
          rw [tri_det htri]; simp [R]
        simp only [g2, g1, Matrix.det_mul, hR_det, mul_one]
        exact mul_ne_zero hE_B.2 hg
      rw [Matrix.det_succ_column_zero] at hg2_det
      simp_rw [hg2_col0] at hg2_det
      simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hg2_det
      intro hz; apply hg2_det
      have hsub : g2.submatrix r0.succAbove Fin.succ = g' := rfl
      rw [hsub, hz, mul_zero]
    -- Apply induction hypothesis!
    obtain ⟨w', b', u', hb', hu', hg'_eq⟩ := ih g' hg'_det
    -- Lift w', b', u' back to Fin (m + 1)
    let wFun : Fin (m + 1) → Fin (m + 1) := Fin.cases r0 (fun j => r0.succAbove (w' j))
    have hw_inj : Function.Injective wFun := by
      intro x y hxy
      refine Fin.cases (fun h => ?_) (fun a h => ?_) x hxy
      · refine Fin.cases (fun _ => rfl) (fun b hb => ?_) y h
        exact absurd hb.symm (Fin.succAbove_ne r0 (w' b))
      · refine Fin.cases (fun hb => absurd hb (Fin.succAbove_ne r0 (w' a))) (fun b hb => ?_) y h
        congr 1; exact w'.injective (Fin.succAbove_right_injective hb)
    let w : Equiv.Perm (Fin (m + 1)) := Equiv.ofBijective wFun (Finite.injective_iff_bijective.mp hw_inj)
    have hw0 : w 0 = r0 := rfl
    have hws : ∀ j : Fin m, w j.succ = r0.succAbove (w' j) := fun _ => rfl
    have hw_mono : ∀ a b : Fin m, w' b < w' a ↔ w b.succ < w a.succ := fun a b => by
      simp only [hws, Fin.succAbove_lt_succAbove_iff]
    let invSA : (i : Fin (m + 1)) → i ≠ r0 → Fin m := fun i hi =>
      if h : i.val < r0.val then ⟨i.val, by omega⟩ else ⟨i.val - 1, by omega⟩
    have hsa_apply : ∀ a : Fin m, invSA (r0.succAbove a) (Fin.succAbove_ne r0 a) = a := by
      intro a; dsimp only [invSA]
      by_cases h : a.castSucc < r0
      · have he : r0.succAbove a = a.castSucc := Fin.succAbove_of_castSucc_lt r0 a h
        have hlt : (r0.succAbove a).val < r0.val := by rw [he]; exact h
        rw [dif_pos hlt]; apply Fin.ext; simp [he]
      · have he : r0.succAbove a = a.succ := Fin.succAbove_of_le_castSucc r0 a (not_lt.mp h)
        have hnl : ¬ (r0.succAbove a).val < r0.val := by rw [he]; simp only [Fin.val_succ]; have : r0.val ≤ a.val := not_lt.mp h; omega
        rw [dif_neg hnl]; apply Fin.ext; simp [he]
    have hsa_inv : ∀ (i : Fin (m + 1)) (hi : i ≠ r0), r0.succAbove (invSA i hi) = i := by
      intro i hi; dsimp only [invSA]
      by_cases h : i.val < r0.val
      · rw [dif_pos h]
        exact Fin.succAbove_of_castSucc_lt r0 ⟨i.val, by omega⟩ (show (⟨i.val, by omega⟩ : Fin m).castSucc < r0 from h)
      · rw [dif_neg h]
        have hge : r0.val < i.val := by have : i.val ≠ r0.val := fun he => hi (Fin.ext he); omega
        have hle : r0 ≤ (⟨i.val - 1, by omega⟩ : Fin m).castSucc := by show r0.val ≤ i.val - 1; omega
        rw [Fin.succAbove_of_le_castSucc r0 ⟨i.val - 1, by omega⟩ hle]
        exact Fin.ext (by simp; omega)
    have hsuccAbove_lt : ∀ (i j : Fin (m + 1)) (hi : i ≠ r0) (hj : j ≠ r0),
        invSA j hj < invSA i hi ↔ j < i := by
      intro i j hi hj
      have h1 := hsa_inv i hi
      have h2 := hsa_inv j hj
      conv_rhs => rw [← h1, ← h2]
      exact Fin.succAbove_lt_succAbove_iff.symm
    let bL : Matrix (Fin (m + 1)) (Fin (m + 1)) k := Matrix.of fun i j =>
      if hi : i = r0 then if j = r0 then 1 else 0
      else if hj : j = r0 then 0
      else b' (invSA i hi) (invSA j hj)
    have hbL_B : BPos k bL := by
      refine ⟨fun i j hij => ?_, ?_⟩
      · simp only [bL, Matrix.of_apply]
        by_cases hi : i = r0
        · rw [dif_pos hi, if_neg (fun h => ne_of_gt hij (hi.trans h.symm))]
        · rw [dif_neg hi]; by_cases hj : j = r0
          · rw [dif_pos hj]
          · rw [dif_neg hj]; exact hb'.1 _ _ ((hsuccAbove_lt i j hi hj).mpr hij)
      · have htri : bL.BlockTriangular id := fun i j hij => by
          dsimp only [id] at hij
          simp only [bL, Matrix.of_apply]
          by_cases hi : i = r0
          · rw [dif_pos hi, if_neg (fun h => ne_of_gt hij (hi.trans h.symm))]
          · rw [dif_neg hi]; by_cases hj : j = r0
            · rw [dif_pos hj]
            · rw [dif_neg hj]; exact hb'.1 _ _ ((hsuccAbove_lt i j hi hj).mpr hij)
        rw [tri_det htri]; apply Finset.prod_ne_zero_iff.mpr; intro i _
        simp only [bL, Matrix.of_apply]
        by_cases hi : i = r0
        · rw [dif_pos hi, if_pos hi]; norm_num
        · rw [dif_neg hi, dif_neg hi]
          have hbtri : b'.BlockTriangular id := fun r s hrs => hb'.1 r s hrs
          intro hz; exact hb'.2 (by rw [tri_det hbtri]; exact Finset.prod_eq_zero (Finset.mem_univ _) hz)
    let uL : Matrix (Fin (m + 1)) (Fin (m + 1)) k := Matrix.of fun i j =>
      Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun a => Fin.cases 0 (fun b => u' a b) j) i
    have huL_uw : Uw k w uL := by
      constructor
      · intro i; refine Fin.cases ?_ (fun a => ?_) i <;> simp [uL, hu'.1]
      · intro i j hij hni
        refine Fin.cases (fun h => ?_) (fun a h => ?_) i hij hni
        · refine Fin.cases (fun h' _ => absurd rfl h') (fun b _ _ => by simp [uL]) j h
        · refine Fin.cases (fun _ _ => by simp [uL]) (fun b h' hni' => ?_) j h
          simp only [uL, Matrix.of_apply, Fin.cases_succ]
          exact hu'.2 a b (fun hab => h' (congrArg Fin.succ hab))
            (fun ⟨h1, h2⟩ => hni' ⟨Fin.succ_lt_succ_iff.mpr h1, (hw_mono a b).mp h2⟩)
    have hg2_eq : g2 = bL * permMat k w * uL := by
      ext i j
      rw [Matrix.mul_apply, Finset.sum_congr rfl (fun x _ => by rw [mul_permMat_apply])]
      by_cases hi : i = r0
      · subst hi; rw [hg2_row j]
        have hLHS : ∑ x : Fin (m + 1), bL r0 (w x) * uL x j = uL 0 j := by
          rw [Finset.sum_eq_single 0]
          · simp [bL, hw0]
          · intro x _ hx; simp only [bL, Matrix.of_apply, dif_pos trivial]
            rw [if_neg (fun h => hx (w.injective (h.trans hw0.symm))), zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hLHS]; refine Fin.cases (by simp [uL]) (fun b => by simp [uL]) j
      · refine Fin.cases ?_ (fun b => ?_) j
        · rw [hg2_col0 i, if_neg hi]
          symm; apply Finset.sum_eq_zero; intro x _
          refine Fin.cases ?_ (fun a => by simp [uL]) x
          simp only [bL, Matrix.of_apply, dif_neg hi, hw0, dif_pos trivial, zero_mul]
        · set pi : Fin m := invSA i hi
          have hpi : r0.succAbove pi = i := hsa_inv i hi
          have hLHS : g2 i b.succ = g' pi b := by simp [g', hpi]
          rw [hLHS, hg'_eq, Fin.sum_univ_succ]
          have h0term : bL i (w 0) * uL 0 b.succ = 0 := by simp [uL]
          rw [h0term, zero_add, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hw_ne : r0.succAbove (w' a) ≠ r0 := Fin.succAbove_ne r0 _
          simp only [bL, Matrix.of_apply, dif_neg hi, hws a, dif_neg hw_ne, hsa_apply,
            uL, Fin.cases_succ, mul_permMat_apply]; rfl
    have huL_u : IsUnit uL.det := by rw [uw_det huL_uw]; exact isUnit_one
    let d : Fin (m + 1) → k := fun j => (uL * Rinv * uL⁻¹) 0 j
    let Dmat : Matrix (Fin (m + 1)) (Fin (m + 1)) k := Matrix.of fun i j =>
      if i = j then 1 else if i = 0 then d j else 0
    have hd_eq : uL * Rinv = Dmat * uL := by
      have hcomm : uL * Rinv * uL⁻¹ = Dmat := by
        ext i j; simp only [Dmat, Matrix.of_apply]
        by_cases hi : i = 0
        · subst hi
          by_cases hj : j = 0
          · subst hj
            have hrow0 : ∀ x : Fin (m + 1), (uL * Rinv) 0 x = if x = 0 then 1 else c x := by
              intro x; simp only [Matrix.mul_apply, uL, Fin.cases_zero, Rinv, Matrix.of_apply]
              rw [Fin.sum_univ_succ]
              simp only [Fin.cases_zero, Fin.cases_succ, zero_mul, Finset.sum_const_zero, add_zero, one_mul, ite_true]
              by_cases hx : x = 0 <;> simp [hx, Ne.symm]
            have huinv0 : ∀ x : Fin (m + 1), uL⁻¹ x 0 = if x = 0 then 1 else 0 := by
              intro x; by_cases hx : x = 0
              · subst hx; rw [if_pos rfl]; exact (uw_inv huL_uw).1 0
              · rw [if_neg hx]; exact (bpos_inv (uw_isUpper huL_uw)).1 x 0 (Fin.pos_of_ne_zero hx)
            have h00 : ∑ x : Fin (m + 1), (uL * Rinv) 0 x * uL⁻¹ x 0 = 1 := by
              rw [Fin.sum_univ_succ, hrow0 0, huinv0 0]; simp only [ite_true, mul_one]
              have hrest : ∑ x : Fin m, (uL * Rinv) 0 x.succ * uL⁻¹ x.succ 0 = 0 := by
                apply Finset.sum_eq_zero; intro x _; rw [huinv0 x.succ, if_neg (Fin.succ_ne_zero x), mul_zero]
              rw [hrest, add_zero]
            change ∑ x : Fin (m + 1), (uL * Rinv) 0 x * uL⁻¹ x 0 = 1
            exact h00
          · simp [Ne.symm hj, d]
        · obtain ⟨a, rfl⟩ := Fin.exists_succ_eq.mpr hi
          simp only [if_neg (Fin.succ_ne_zero a)]
          have hrow_a : ∀ x : Fin (m + 1), (uL * Rinv) a.succ x = uL a.succ x := by
            intro x; simp only [Matrix.mul_apply, Rinv, Matrix.of_apply]
            have hR0 : uL a.succ 0 = 0 := by simp [uL]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
            simp only [ite_true, mul_one]
            have hrest : ∑ y ∈ Finset.univ.erase x, uL a.succ y * (if y = x then 1 else if y = 0 then c x else 0) = 0 := by
              apply Finset.sum_eq_zero; intro y hy
              rw [if_neg (Finset.ne_of_mem_erase hy)]
              by_cases hy0 : y = 0
              · subst hy0; rw [if_pos rfl, hR0, zero_mul]
              · rw [if_neg hy0, mul_zero]
            rw [hrest, add_zero]
          have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv uL huL_u) a.succ) j
          simp only [Matrix.mul_apply, hrow_a, Matrix.one_apply] at hmul ⊢
          exact hmul
      calc uL * Rinv = (uL * Rinv * uL⁻¹) * uL := by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul uL huL_u, Matrix.mul_one]
        _ = Dmat * uL := by rw [hcomm]
    let Dup : Matrix (Fin (m + 1)) (Fin (m + 1)) k := Matrix.of fun i j =>
      if i = j then 1 else if i = 0 ∧ r0 < w j then d j else 0
    let Ddn : Matrix (Fin (m + 1)) (Fin (m + 1)) k := Matrix.of fun i j =>
      if i = j then 1 else if i = 0 ∧ w j < r0 then d j else 0
    have hD_split : Dmat = Dup * Ddn := by
      ext i j; simp only [Matrix.mul_apply, Dmat, Dup, Ddn, Matrix.of_apply]
      by_cases hi : i = 0
      · subst hi
        by_cases hj : j = 0
        · subst hj; simp only [ite_true, and_false, ite_false]
          rw [Finset.sum_eq_single 0]
          · simp
          · intro x _ hx; simp [hx, Ne.symm hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [if_neg (Ne.symm hj), if_pos rfl]
          have hwne : w j ≠ r0 := fun h => hj (w.injective (h.trans hw0.symm))
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1))), Finset.sum_eq_single j]
          · rcases lt_or_gt_of_ne hwne with hlt | hgt
            · simp [hj, Ne.symm hj, hlt, not_lt_of_gt hlt]
            · simp [hj, Ne.symm hj, hgt, not_lt_of_gt hgt]
          · intro x hx hxj; have hx0 : x ≠ 0 := Finset.ne_of_mem_erase hx
            simp [Ne.symm hx0, hxj, hx0]
          · intro h; exact absurd (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩) h
      · rw [Finset.sum_eq_single i]
        · simp [hi]
        · intro x _ hxi; simp [Ne.symm hxi, hi]
        · intro h; exact absurd (Finset.mem_univ _) h
    let Q : Matrix (Fin (m + 1)) (Fin (m + 1)) k := permMat k w * Dup * permMat k w⁻¹
    have hQ_B : BPos k Q := by
      have hQ_eq : ∀ i j : Fin (m + 1), Q i j = if i = j then 1 else if i = r0 ∧ r0 < j then d (w⁻¹ j) else 0 := by
        intro i j; simp only [Q, permMat_mul_apply, mul_permMat_apply, Dup, Matrix.of_apply]
        have h1 : w⁻¹ i = w⁻¹ j ↔ i = j := w⁻¹.injective.eq_iff
        have h2 : w⁻¹ i = 0 ↔ i = r0 := by
          constructor
          · intro h; have := congrArg w h; simpa [hw0] using this
          · intro h; subst h; rw [← hw0]; exact w.symm_apply_apply 0
        simp only [h1, show (Equiv.symm w) i = 0 ↔ i = r0 from h2,
          show w⁻¹ i = 0 ↔ i = r0 from h2, show w (w⁻¹ j) = j from w.apply_symm_apply j]
      refine ⟨fun i j hij => by rw [hQ_eq, if_neg (ne_of_gt hij), if_neg (fun ⟨h, hlt⟩ => not_lt_of_gt hij (h ▸ hlt))], ?_⟩
      have htri : Q.BlockTriangular id := fun i j hij => by
        dsimp only [id] at hij
        rw [hQ_eq, if_neg (ne_of_gt hij), if_neg (fun ⟨h, hlt⟩ => not_lt_of_gt hij (h ▸ hlt))]
      rw [tri_det htri]; simp [hQ_eq]
    have hDdn_uw : Uw k w Ddn := by
      constructor
      · intro i; simp [Ddn]
      · intro i j hij hni; simp only [Ddn, Matrix.of_apply, if_neg hij]
        exact if_neg fun ⟨hi0, hwlt⟩ => hni ⟨hi0 ▸ Fin.pos_of_ne_zero (Ne.symm (hi0 ▸ hij)), hi0 ▸ hw0.symm ▸ hwlt⟩
    have hE_u : IsUnit E.det := isUnit_iff_ne_zero.mpr hE_B.2
    refine ⟨w, E⁻¹ * bL * Q, Ddn * uL, bpos_mul (bpos_mul (bpos_inv hE_B) hbL_B) hQ_B, uw_mul hDdn_uw huL_uw, ?_⟩
    have hpw : permMat k w⁻¹ * permMat k w = 1 := by rw [permMat_mul, inv_mul_cancel, permMat_one]
    calc g = E⁻¹ * g1 := by simp [g1, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul E hE_u]
      _ = E⁻¹ * (g2 * Rinv) := by
          rw [show g2 * Rinv = g1 * (R * Rinv) from Matrix.mul_assoc g1 R Rinv, hRR, Matrix.mul_one]
      _ = E⁻¹ * (bL * permMat k w * (uL * Rinv)) := by rw [hg2_eq]; simp only [Matrix.mul_assoc]
      _ = E⁻¹ * (bL * permMat k w * (Dup * Ddn * uL)) := by rw [hd_eq, hD_split, Matrix.mul_assoc]
      _ = E⁻¹ * bL * Q * permMat k w * (Ddn * uL) := by
          simp only [Q, Matrix.mul_assoc, hpw, Matrix.mul_one]

private lemma bruhat_gl {k : Type} [Field k] (n : ℕ) (g : Matrix (Fin n) (Fin n) k) (hg : g.det ≠ 0) :
    ∃! t : Equiv.Perm (Fin n) × Matrix (Fin n) (Fin n) k × Matrix (Fin n) (Fin n) k,
      BPos k t.2.1 ∧ Uw k t.1 t.2.2 ∧ g = t.2.1 * permMat k t.1 * t.2.2 := by
  obtain ⟨w, b, u, hb, hu, heq⟩ := bruhat_gl_exists n g hg
  refine ⟨⟨w, b, u⟩, ⟨hb, hu, heq⟩, ?_⟩
  rintro ⟨w', b', u'⟩ ⟨hb', hu', heq'⟩
  obtain ⟨hw, hb_eq, hu_eq⟩ := bruhat_gl_unique hb' hb hu' hu heq' heq
  exact Prod.ext hw (Prod.ext hb_eq hu_eq)

private lemma bruhat_sl {k : Type} [Field k] (n : ℕ) (g : Matrix (Fin n) (Fin n) k) (hg : g.det = 1) :
    ∃! t : Equiv.Perm (Fin n) × Matrix (Fin n) (Fin n) k × Matrix (Fin n) (Fin n) k,
      BPosSL k t.2.1 ∧ Uw k t.1 t.2.2 ∧ g = t.2.1 * signedPerm k t.1 * t.2.2 := by
  have hgne : g.det ≠ 0 := by rw [hg]; norm_num
  obtain ⟨⟨w, b, u⟩, ⟨hb, hu, heq⟩, huniq⟩ := bruhat_gl n g hgne
  let D : Matrix (Fin n) (Fin n) k :=
    Matrix.diagonal fun i => if i.val = 0 then (Equiv.Perm.sign w : k) else 1
  have ⟨hsp, hDB, hDdet⟩ := signDiag_def_eq (k := k) w
  have hsgn2 : (Equiv.Perm.sign w : k) * (Equiv.Perm.sign w : k) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign w) with h | h <;> rw [h] <;> norm_num
  have hD_sq : D * D = 1 := by
    ext i j; rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> simp [hsgn2]
  have hBsl : BPosSL k (b * D) := by
    refine ⟨(bpos_mul hb hDB).1, ?_⟩
    rw [Matrix.det_mul, hDdet]
    have := congrArg Matrix.det heq
    rw [hg, Matrix.det_mul, Matrix.det_mul, permMat_det, uw_det hu, mul_one] at this
    exact this.symm
  refine ⟨⟨w, b * D, u⟩, ⟨hBsl, hu, ?_⟩, ?_⟩
  · calc g = b * permMat k w * u := heq
      _ = b * (D * D) * permMat k w * u := by rw [hD_sq, Matrix.mul_one]
      _ = (b * D) * (D * permMat k w) * u := by simp only [Matrix.mul_assoc]
      _ = (b * D) * signedPerm k w * u := by rw [hsp]
  · rintro ⟨w', b', u'⟩ ⟨hb', hu', heq'⟩
    let D' : Matrix (Fin n) (Fin n) k :=
      Matrix.diagonal fun i => if i.val = 0 then (Equiv.Perm.sign w' : k) else 1
    have ⟨hsp', hDB', _⟩ := signDiag_def_eq (k := k) w'
    have hgl' : g = (b' * D') * permMat k w' * u' := by
      have : (b' * D') * permMat k w' * u' = b' * (D' * permMat k w') * u' := by simp only [Matrix.mul_assoc]
      rw [this, ← hsp', ← heq']
    have heq_t := huniq ⟨w', b' * D', u'⟩ ⟨bpos_mul ⟨hb'.1, by rw [hb'.2]; norm_num⟩ hDB', hu', hgl'⟩
    have hw : w' = w := congrArg Prod.fst heq_t
    have hu_eq : u' = u := congrArg (fun x => x.2.2) heq_t
    subst hw
    have hb_eq : b' = b * D := by
      have := congrArg (fun M => M * D) (congrArg (fun x => x.2.1) heq_t)
      dsimp only at this
      rw [show D' = D from rfl] at this
      rw [Matrix.mul_assoc, hD_sq, Matrix.mul_one] at this
      exact this
    simp [hb_eq, hu_eq]

private lemma sl2_bruhat (k : Type) [Field k] (g : Matrix (Fin 2) (Fin 2) k) (hg : g.det = 1) :
    ((∃ b₁ b₂, BPosSL k b₁ ∧ BPosSL k b₂ ∧ g = b₁ * b₂) ↔ g 1 0 = 0) ∧
    ((∃ b₁ b₂, BPosSL k b₁ ∧ BPosSL k b₂ ∧ g = b₁ * signedPerm k (Equiv.swap 0 1) * b₂) ↔ g 1 0 ≠ 0) ∧
    ((∃ b₁ b₂, BNegSL k b₁ ∧ BPosSL k b₂ ∧ g = b₁ * b₂) ↔ g 0 0 ≠ 0) ∧
    ((∃ b₁ b₂, BNegSL k b₁ ∧ BPosSL k b₂ ∧ g = b₁ * signedPerm k (Equiv.swap 0 1) * b₂) ↔ g 0 0 = 0) ∧
    ((g 1 0 = 0 ∧ g 0 0 = 0) → False) ∧
    ((g 1 0 ≠ 0 ∧ g 0 0 ≠ 0) ↔ ∃ t : k, t ≠ 0 ∧ g 0 0 = t * g 1 0) := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by rwa [Matrix.det_fin_two] at hg
  have hM_mul2 : ∀ (A B : Matrix (Fin 2) (Fin 2) k) (i j : Fin 2),
      (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := fun A B i j => by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
  have hs : signedPerm k (Equiv.swap (0 : Fin 2) 1) = Matrix.of ![![0, -1], ![1, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [signedPerm, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨b₁, b₂, h₁, h₂, rfl⟩
      simp [hM_mul2, h₁.1 1 0 (by decide), h₂.1 1 0 (by decide)]
    · intro h10
      exact ⟨g, 1, ⟨fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def], hg⟩,
        ⟨fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [Matrix.one_apply], by simp⟩,
        (Matrix.mul_one g).symm⟩
  · constructor
    · rintro ⟨b₁, b₂, h₁, h₂, rfl⟩
      have h10_1 : b₁ 1 0 = 0 := h₁.1 1 0 (by decide)
      have h10_2 : b₂ 1 0 = 0 := h₂.1 1 0 (by decide)
      have hval : (b₁ * signedPerm k (Equiv.swap (0 : Fin 2) 1) * b₂) 1 0 = b₁ 1 1 * b₂ 0 0 := by
        rw [hs, hM_mul2, hM_mul2, hM_mul2]
        simp [h10_1, h10_2]
      rw [hval]
      have hd1 : b₁ 0 0 * b₁ 1 1 = 1 := by have := h₁.2; rw [Matrix.det_fin_two, h10_1] at this; linear_combination this
      have hd2 : b₂ 0 0 * b₂ 1 1 = 1 := by have := h₂.2; rw [Matrix.det_fin_two, h10_2] at this; linear_combination this
      exact mul_ne_zero (fun hz => by rw [hz] at hd1; norm_num at hd1) (fun hz => by rw [hz] at hd2; norm_num at hd2)
    · intro h10
      let b₁ : Matrix (Fin 2) (Fin 2) k := Matrix.of ![![(g 1 0)⁻¹, g 0 0], ![0, g 1 0]]
      let b₂ : Matrix (Fin 2) (Fin 2) k := Matrix.of ![![1, g 1 1 * (g 1 0)⁻¹], ![0, 1]]
      have h1 : BPosSL k b₁ := ⟨fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [b₁, Fin.lt_def],
        by rw [Matrix.det_fin_two]; simp [b₁]; field_simp [h10]⟩
      have h2 : BPosSL k b₂ := ⟨fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [b₂, Fin.lt_def],
        by rw [Matrix.det_fin_two]; simp [b₂]⟩
      refine ⟨b₁, b₂, h1, h2, ?_⟩
      rw [hs]; ext i j; fin_cases i <;> fin_cases j <;>
        (simp only [Fin.zero_eta, Fin.mk_one]; rw [hM_mul2, hM_mul2, hM_mul2];
         simp only [b₁, b₂, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
           zero_mul, mul_zero, add_zero, zero_add, mul_one, one_mul])
      · field_simp [h10]; linear_combination -hdet
      · field_simp [h10]
  · constructor
    · rintro ⟨b₁, b₂, h₁, h₂, rfl⟩
      have h01_1 : b₁ 0 1 = 0 := h₁.1 0 1 (by decide)
      have h10_2 : b₂ 1 0 = 0 := h₂.1 1 0 (by decide)
      have hval : (b₁ * b₂) 0 0 = b₁ 0 0 * b₂ 0 0 := by simp [hM_mul2, h01_1]
      rw [hval]
      have hd1 : b₁ 0 0 * b₁ 1 1 = 1 := by have := h₁.2; rw [Matrix.det_fin_two, h01_1] at this; linear_combination this
      have hd2 : b₂ 0 0 * b₂ 1 1 = 1 := by have := h₂.2; rw [Matrix.det_fin_two, h10_2] at this; linear_combination this
      exact mul_ne_zero (fun hz => by rw [hz] at hd1; norm_num at hd1) (fun hz => by rw [hz] at hd2; norm_num at hd2)
    · intro h00
      let b₁ : Matrix (Fin 2) (Fin 2) k := Matrix.of ![![g 0 0, 0], ![g 1 0, (g 0 0)⁻¹]]
      let b₂ : Matrix (Fin 2) (Fin 2) k := Matrix.of ![![1, g 0 1 * (g 0 0)⁻¹], ![0, 1]]
      have h1 : BNegSL k b₁ := ⟨fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [b₁, Fin.lt_def],
        by rw [Matrix.det_fin_two]; simp [b₁]; field_simp [h00]⟩
      have h2 : BPosSL k b₂ := ⟨fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [b₂, Fin.lt_def],
        by rw [Matrix.det_fin_two]; simp [b₂]⟩
      refine ⟨b₁, b₂, h1, h2, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp only [Fin.zero_eta, Fin.mk_one]; rw [hM_mul2];
         simp only [b₁, b₂, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
           zero_mul, mul_zero, add_zero, zero_add, mul_one, one_mul])
      · field_simp [h00]
      · field_simp [h00]; linear_combination hdet
  · constructor
    · rintro ⟨b₁, b₂, h₁, h₂, rfl⟩
      rw [hs, hM_mul2, hM_mul2, hM_mul2]
      simp [h₁.1 0 1 (by decide), h₂.1 1 0 (by decide)]
    · intro h00
      have h10 : g 1 0 ≠ 0 := fun hz => by rw [h00, hz] at hdet; norm_num at hdet
      have h01 : g 0 1 = -(g 1 0)⁻¹ := by
        rw [h00, zero_mul, zero_sub] at hdet; field_simp [h10]; linear_combination -hdet
      let b₁ : Matrix (Fin 2) (Fin 2) k := Matrix.of ![![(g 1 0)⁻¹, 0], ![0, g 1 0]]
      let b₂ : Matrix (Fin 2) (Fin 2) k := Matrix.of ![![1, g 1 1 * (g 1 0)⁻¹], ![0, 1]]
      have h1 : BNegSL k b₁ := ⟨fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [b₁, Fin.lt_def],
        by rw [Matrix.det_fin_two]; simp [b₁]; field_simp [h10]⟩
      have h2 : BPosSL k b₂ := ⟨fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [b₂, Fin.lt_def],
        by rw [Matrix.det_fin_two]; simp [b₂]⟩
      refine ⟨b₁, b₂, h1, h2, ?_⟩
      rw [hs]; ext i j; fin_cases i <;> fin_cases j <;>
        (simp only [Fin.zero_eta, Fin.mk_one]; rw [hM_mul2, hM_mul2, hM_mul2];
         simp only [b₁, b₂, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, h00, h01];
         try field_simp [h10]; try ring)
  · rintro ⟨h10, h00⟩; rw [h00, h10] at hdet; norm_num at hdet
  · constructor
    · rintro ⟨h10, h00⟩; exact ⟨g 0 0 / g 1 0, div_ne_zero h00 h10, (div_mul_cancel₀ _ h10).symm⟩
    · rintro ⟨t, ht, heq⟩
      have h10 : g 1 0 ≠ 0 := fun hz => by
        rw [hz, mul_zero] at heq; rw [heq, hz] at hdet; norm_num at hdet
      exact ⟨h10, by rw [heq]; exact mul_ne_zero ht h10⟩

private lemma main_proof :
    (∀ (k : Type) [Field k] (n : ℕ) (g : Matrix (Fin n) (Fin n) k), g.det ≠ 0 →
      ∃! t : Equiv.Perm (Fin n) × Matrix (Fin n) (Fin n) k × Matrix (Fin n) (Fin n) k,
        BPos k t.2.1 ∧ Uw k t.1 t.2.2 ∧ g = t.2.1 * permMat k t.1 * t.2.2) ∧
    (∀ (k : Type) [Field k] (n : ℕ) (g : Matrix (Fin n) (Fin n) k), g.det = 1 →
      ∃! t : Equiv.Perm (Fin n) × Matrix (Fin n) (Fin n) k × Matrix (Fin n) (Fin n) k,
        BPosSL k t.2.1 ∧ Uw k t.1 t.2.2 ∧ g = t.2.1 * signedPerm k t.1 * t.2.2) ∧
    (∀ (k : Type) [Field k] (n : ℕ) (w : Equiv.Perm (Fin n)),
      Function.Bijective (fun c : InvSet w → k =>
        (⟨uwOfCoords k w c, ⟨fun i => if_pos rfl, fun i j hij hni => (if_neg hij).trans (dif_neg hni)⟩⟩ :
          {u : Matrix (Fin n) (Fin n) k // Uw k w u}))) ∧
    (∀ (k K : Type) [Field k] [Field K] (φ : k →+* K) (n : ℕ) (b u : Matrix (Fin n) (Fin n) k) (w : Equiv.Perm (Fin n)),
      BPosSL k b → Uw k w u →
      BPosSL K (b.map φ) ∧ Uw K w (u.map φ) ∧ (b * signedPerm k w * u).map φ = b.map φ * signedPerm K w * u.map φ) ∧
    (∀ (k : Type) [Field k] (n : ℕ) (g : Matrix (Fin n) (Fin n) k), g.det = 1 →
      ∃! t : Equiv.Perm (Fin n) × Matrix (Fin n) (Fin n) k × Matrix (Fin n) (Fin n) k,
        BNegSL k t.2.1 ∧ Uw k t.1 t.2.2 ∧
        g = t.2.1 * (permMat k (revW (n := n)) * signedPerm k t.1 * t.2.2 * permMat k (revW (n := n)))) ∧
    (∀ (k : Type) [Field k] (g : Matrix (Fin 2) (Fin 2) k), g.det = 1 →
      ((∃ b₁ b₂, BPosSL k b₁ ∧ BPosSL k b₂ ∧ g = b₁ * b₂) ↔ g 1 0 = 0) ∧
      ((∃ b₁ b₂, BPosSL k b₁ ∧ BPosSL k b₂ ∧ g = b₁ * signedPerm k (Equiv.swap 0 1) * b₂) ↔ g 1 0 ≠ 0) ∧
      ((∃ b₁ b₂, BNegSL k b₁ ∧ BPosSL k b₂ ∧ g = b₁ * b₂) ↔ g 0 0 ≠ 0) ∧
      ((∃ b₁ b₂, BNegSL k b₁ ∧ BPosSL k b₂ ∧ g = b₁ * signedPerm k (Equiv.swap 0 1) * b₂) ↔ g 0 0 = 0) ∧
      ((g 1 0 = 0 ∧ g 0 0 = 0) → False) ∧
      ((g 1 0 ≠ 0 ∧ g 0 0 ≠ 0) ↔ ∃ t : k, t ≠ 0 ∧ g 0 0 = t * g 1 0)) := by
  refine ⟨fun k _ n g hg => bruhat_gl n g hg, fun k _ n g hg => bruhat_sl n g hg, ?_, ?_, ?_, sl2_bruhat⟩
  · intro k _ n w; constructor
    · intro c₁ c₂ h; funext ⟨⟨i, j⟩, hij⟩
      have heq := congrFun (congrFun (congrArg Subtype.val h) i) j
      simpa [uwOfCoords, ne_of_lt hij.1, hij] using heq
    · rintro ⟨u, hu⟩
      refine ⟨fun p => u p.1.1 p.1.2, ?_⟩
      apply Subtype.ext; ext i j
      simp only [uwOfCoords, Matrix.of_apply]
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, hu.1]
      · rw [if_neg hij]; by_cases hi : i < j ∧ w j < w i
        · rw [dif_pos hi]
        · rw [dif_neg hi, hu.2 i j hij hi]
  · intro k K _ _ φ n b u w hb hu
    refine ⟨⟨fun i j hij => by simp [hb.1 i j hij], ?_⟩,
      ⟨fun i => by simp [hu.1 i], fun i j hij hni => by simp [hu.2 i j hij hni]⟩, ?_⟩
    · rw [show (b.map φ).det = φ b.det by exact (RingHom.map_det φ b).symm, hb.2, map_one]
    · ext i j; simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
      have hsmap : ∀ r c : Fin n, φ (signedPerm k w r c) = signedPerm K w r c := by
        intro r c; simp only [signedPerm, Matrix.of_apply]
        split_ifs
        · rcases Int.units_eq_one_or (Equiv.Perm.sign w) with h | h <;> rw [h] <;> simp
        · exact map_one φ
        · exact map_zero φ
      simp_rw [hsmap]
  · intro k _ n g hg
    let W := permMat k (revW (n := n))
    have hW_sq : W * W = 1 := by
      simp only [W, permMat_mul, show (revW (n := n)) * revW = 1 by ext i; simp [revW], permMat_one]
    have hW_det : W.det * W.det = 1 := by rw [← Matrix.det_mul, hW_sq, Matrix.det_one]
    have hg'_det : (W * g * W).det = 1 := by
      rw [Matrix.det_mul, Matrix.det_mul, hg, mul_one]; exact hW_det
    obtain ⟨⟨w, b', u⟩, ⟨hb', hu, heq⟩, huniq⟩ := bruhat_sl n (W * g * W) hg'_det
    have hW_apply : ∀ (M : Matrix (Fin n) (Fin n) k) (i j : Fin n), (W * M * W) i j = M (Fin.rev i) (Fin.rev j) := by
      intro M i j; simp only [W, permMat_mul_apply, mul_permMat_apply, revW, Equiv.Perm.inv_def, Fin.revPerm_symm, Fin.revPerm_apply]
    have hneg_iff : ∀ M : Matrix (Fin n) (Fin n) k, BPosSL k M ↔ BNegSL k (W * M * W) := by
      intro M; constructor
      · rintro ⟨hU, hD⟩
        refine ⟨fun i j hij => by rw [hW_apply]; exact hU _ _ (Fin.rev_lt_rev.mpr hij),
          by rw [Matrix.det_mul, Matrix.det_mul, hD, mul_one]; exact hW_det⟩
      · rintro ⟨hL, hD⟩
        refine ⟨fun i j hij => ?_, ?_⟩
        · have := hL (Fin.rev i) (Fin.rev j) (Fin.rev_lt_rev.mpr hij)
          simpa [hW_apply] using this
        · have := hD; rw [Matrix.det_mul, Matrix.det_mul] at this
          rw [mul_right_comm, hW_det, one_mul] at this; exact this
    refine ⟨⟨w, W * b' * W, u⟩, ⟨(hneg_iff b').mp hb', hu, ?_⟩, ?_⟩
    · calc g = (W * W) * g * (W * W) := by rw [hW_sq, Matrix.one_mul, Matrix.mul_one]
        _ = W * (W * g * W) * W := by simp only [Matrix.mul_assoc]
        _ = W * (b' * signedPerm k w * u) * W := by rw [heq]
        _ = W * (b' * 1) * signedPerm k w * u * W := by simp only [Matrix.mul_assoc, Matrix.mul_one]
        _ = W * (b' * (W * W)) * signedPerm k w * u * W := by rw [hW_sq]
        _ = (W * b' * W) * (W * signedPerm k w * u * W) := by simp only [Matrix.mul_assoc]
    · rintro ⟨w', b'', u'⟩ ⟨hb'', hu', heq'⟩
      have hWconj_inv : W * (W * b'' * W) * W = b'' := by
        calc W * (W * b'' * W) * W = (W * W) * b'' * (W * W) := by simp only [Matrix.mul_assoc]
          _ = b'' := by rw [hW_sq, Matrix.one_mul, Matrix.mul_one]
      have hb'1 : BPosSL k (W * b'' * W) := (hneg_iff (W * b'' * W)).mpr (by rw [hWconj_inv]; exact hb'')
      have hW_eq : W * g * W = (W * b'' * W) * signedPerm k w' * u' := by
        calc W * g * W = W * (b'' * (W * signedPerm k w' * u' * W)) * W := by rw [heq']
          _ = W * b'' * W * signedPerm k w' * u' * (W * W) := by simp only [Matrix.mul_assoc]
          _ = (W * b'' * W) * signedPerm k w' * u' := by rw [hW_sq, Matrix.mul_one]
      have ht := huniq ⟨w', W * b'' * W, u'⟩ ⟨hb'1, hu', hW_eq⟩
      have hw : w' = w := congrArg Prod.fst ht
      have hb_eq : W * b'' * W = b' := congrArg (fun x => x.2.1) ht
      have hu_eq : u' = u := congrArg (fun x => x.2.2) ht
      have hb''_eq : b'' = W * b' * W := by rw [← hb_eq, hWconj_inv]
      simp [hw, hb''_eq, hu_eq]

end OMAMo425529Proof

theorem OMA.solution : type_of% @OMA.S_mo_425529.main :=
  OMAMo425529Proof.main_proof