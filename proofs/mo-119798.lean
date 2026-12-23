import OMAStatements.S_mo_119798

open OMA.S_mo_119798 Matrix Polynomial

private theorem switch_count {g s b f : ℕ} (hg : 2 ≤ g) (τ : LargeTrainTrack g s b f) :
    s ≤ 12 * g - 12 := by
  classical
  have hb : 3 * s = 2 * b := by
    have H := Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ τ.branch
    have fiber (j : Fin b) :
        (Finset.univ.filter fun h => τ.branch h = j).card = 2 := by
      obtain ⟨h, rfl⟩ := τ.branch_surjective j
      have he : (Finset.univ.filter fun k => τ.branch k = τ.branch h) = {h, τ.opposite h} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, τ.branch_eq_iff,
          Finset.mem_insert, Finset.mem_singleton]
        exact or_congr Iff.rfl ⟨fun hkh => (τ.opposite_involution k).symm.trans (congrArg τ.opposite hkh),
          fun hkh => hkh ▸ τ.opposite_involution h⟩
      rw [he, Finset.card_pair (Ne.symm (τ.opposite_ne h))]
    have H' : b * 2 = s * 3 := by simpa [fiber] using H
    omega
  let S : Finset (HalfBranch s) := Finset.univ.filter (fun h => (τ.opposite h).2 = 1)
  have hc : 3 * f ≤ S.card := by
    have H := Finset.sum_card_fiberwise_eq_card_filter S Finset.univ τ.face
    simp only [Finset.mem_univ, Finset.filter_true] at H
    rw [← H]
    simpa [S, Finset.filter_filter, and_comm, Nat.mul_comm] using
      (Finset.sum_le_sum fun (j : Fin f) (_ : j ∈ Finset.univ) => τ.cusp_count j)
  have hS : S.card ≤ s := by
    have hinj : Function.Injective (fun h : S => (τ.opposite h.val).1) := by
      intro x y h
      have hx : (τ.opposite x.val).2 = 1 := (Finset.mem_filter.mp x.property).2
      have hy : (τ.opposite y.val).2 = 1 := (Finset.mem_filter.mp y.property).2
      exact Subtype.ext (τ.opposite_involution.injective (Prod.ext h (hx.trans hy.symm)))
    simpa using Fintype.card_le_of_injective _ hinj
  have h := τ.euler
  omega

private theorem trace_bound {g s b f : ℕ} (τ : LargeTrainTrack g s b f) :
    trace (switchMatrix τ * (switchMatrix τ).transpose) ≤ 9 * (s : ℝ) := by
  have row (i : Fin s) : ∑ j : Fin b, switchMatrix τ i j * switchMatrix τ i j ≤ 9 := by
    let a (j : Fin b) : ℝ := if τ.branch (i,1) = j then 1 else 0
    let c (j : Fin b) : ℝ := if τ.branch (i,2) = j then 1 else 0
    let d (j : Fin b) : ℝ := if τ.branch (i,0) = j then 1 else 0
    calc
      _ ≤ ∑ j, 3 * (a j + c j + d j) := by
        apply Finset.sum_le_sum
        intro j _
        change (a j + c j - d j) * (a j + c j - d j) ≤ _
        dsimp [a,c,d]
        split <;> split <;> split <;> norm_num
      _ = 9 := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
        norm_num [a,c,d,eq_comm]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  calc
    _ ≤ ∑ _ : Fin s, (9 : ℝ) := Finset.sum_le_sum (fun i _ => row i)
    _ = _ := by simp [mul_comm]

private theorem integral_gap {s : ℕ} (M : Matrix (Fin s) (Fin s) ℝ)
    (Q : Matrix (Fin s) (Fin s) ℤ) (hQ : Q.map (Int.castRingHom ℝ) = M)
    (hm : M.PosSemidef) (B : ℝ) (hB : 1 ≤ B) (htrace : M.trace ≤ B)
    (lam : ℝ) (hLam : 0 < lam) (x : Fin s → ℝ) (hx : x ≠ 0)
    (he : M *ᵥ x = lam • x) : 1 ≤ lam * B ^ (s-1) := by
  classical
  let e := hm.isHermitian.eigenvalues
  have en (i : Fin s) : 0 ≤ e i := hm.eigenvalues_nonneg i
  have sumE : ∑ i, e i = M.trace := hm.isHermitian.trace_eq_sum_eigenvalues.symm
  have eb (i : Fin s) : e i ≤ B := by
    apply le_trans _ (sumE.trans_le htrace)
    exact Finset.single_le_sum (fun j _ => en j) (Finset.mem_univ i)
  have hr : IsRoot M.charpoly lam := by
    apply (Matrix.mem_spectrum_iff_isRoot_charpoly).mp
    rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
    exact (Module.End.hasEigenvalue_of_hasEigenvector
      ⟨(Module.End.mem_eigenspace_iff).mpr he, hx⟩)
  have hpoly : M.charpoly = ∏ i, (X - C (e i)) := hm.isHermitian.charpoly_eq
  have hzero : (∏ i : Fin s, (lam - e i)) = 0 := by
    simpa [Polynomial.IsRoot, hpoly, eval_prod] using hr
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hzero
  have hei : e i = lam := (sub_eq_zero.mp hi).symm
  let S := (Finset.univ : Finset (Fin s)).filter (fun j => e j ≠ 0)
  have his : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hei ▸ hLam.ne'⟩
  let T := (Finset.univ : Finset (Fin s)).filter (fun j => ¬ e j ≠ 0)
  have hsplit : M.charpoly = (∏ j ∈ S, (X - C (e j))) * X ^ T.card := by
    rw [hpoly, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => e j ≠ 0)]
    congr 1
    calc
      ∏ j ∈ T, (X - C (e j)) = ∏ _ ∈ T, (X : ℝ[X]) := by
        apply Finset.prod_congr rfl
        intro j hj
        have h : e j = 0 := not_not.mp (Finset.mem_filter.mp hj).2
        simp [h]
      _ = _ := Finset.prod_const _
  have hcoeff : M.charpoly.coeff T.card = ∏ j ∈ S, -e j := by
    rw [hsplit]
    calc
      _ = (∏ j ∈ S, (X - C (e j))).coeff 0 := by
        simpa using coeff_mul_X_pow (∏ j ∈ S, (X - C (e j))) T.card 0
      _ = _ := by rw [coeff_zero_eq_eval_zero]; simp [eval_prod]
  have habs : |M.charpoly.coeff T.card| = ∏ j ∈ S, e j := by
    simp [hcoeff, Finset.abs_prod, abs_of_nonneg (en _)]
  have hp : 0 < ∏ j ∈ S, e j := Finset.prod_pos fun j hj =>
    lt_of_le_of_ne (en j) (Ne.symm (Finset.mem_filter.mp hj).2)
  have hcast : ((Q.charpoly.coeff T.card : ℤ) : ℝ) = M.charpoly.coeff T.card := by
    rw [← hQ, charpoly_map, coeff_map]
    rfl
  have hlow : 1 ≤ ∏ j ∈ S, e j := by
    rw [← habs, ← hcast, ← Int.cast_abs]
    exact_mod_cast (show 1 ≤ |Q.charpoly.coeff T.card| by
      have hn : Q.charpoly.coeff T.card ≠ 0 := by
        intro hz
        rw [← habs, ← hcast, hz] at hp
        simp at hp
      have hpos := abs_pos.mpr hn
      omega)
  have hcard : (S.erase i).card ≤ s-1 := by
    have := Finset.card_le_univ S
    rw [Finset.card_erase_of_mem his]
    simpa using Nat.sub_le_sub_right this 1
  calc
    1 ≤ ∏ j ∈ S, e j := hlow
    _ = lam * ∏ j ∈ S.erase i, e j := by rw [← Finset.mul_prod_erase _ _ his, hei]
    _ ≤ lam * B ^ (s-1) := by
      apply mul_le_mul_of_nonneg_left _ hLam.le
      calc
        _ ≤ ∏ _ ∈ S.erase i, B := Finset.prod_le_prod (fun j _ => en j) (fun j _ => eb j)
        _ = B ^ (S.erase i).card := Finset.prod_const _
        _ ≤ _ := pow_le_pow_right₀ hB hcard

theorem OMA.solution : type_of% @OMA.S_mo_119798.main := by
  intro g s b f hg τ lam hLam x hx he
  let U := switchMatrix τ
  let M := U * U.transpose
  let Z : Matrix (Fin s) (Fin b) ℤ := fun i j =>
    (if τ.branch (i,1) = j then 1 else 0) +
    (if τ.branch (i,2) = j then 1 else 0) -
    (if τ.branch (i,0) = j then 1 else 0)
  have hZ : Z.map (Int.castRingHom ℝ) = U := by
    apply Matrix.ext
    intro i j
    change Int.castRingHom ℝ (Z i j) = U i j
    simp only [Z, U, switchMatrix, map_sub, map_add, apply_ite, map_one, map_zero]
    split <;> simp_all
  have hQ : (Z * Z.transpose).map (Int.castRingHom ℝ) = M := by
    rw [Matrix.map_mul, Matrix.transpose_map, hZ]
  have hm : M.PosSemidef := by
    simpa [M, Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose U
  have hs := switch_count hg τ
  let B : ℝ := (9 * (12*g-12) : ℕ)
  have hb : 1 ≤ B := by
    dsimp [B]
    exact_mod_cast (show 1 ≤ 9 * (12*g-12) by omega)
  have ht : M.trace ≤ B := (trace_bound τ).trans (by
    dsimp [B]
    exact_mod_cast Nat.mul_le_mul_left 9 hs)
  have key := integral_gap M (Z * Z.transpose) hQ hm B hb ht lam hLam x hx he
  change 1 / B ^ (12*g-13) ≤ lam
  apply (div_le_iff₀ (pow_pos (lt_of_lt_of_le zero_lt_one hb) _)).mpr
  exact key.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (by omega)) hLam.le)
