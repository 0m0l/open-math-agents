import OMAReductions.R_oeis_a034918_R1

-- Reduction oeis-a034918.R1.H3.R1 of step oeis-a034918.R1.H3
-- Credit: @Oceanswave

namespace OMA.R_oeis_a034918_R1_H3_R1
open Matrix
open scoped BigOperators

-- Count the nonzero entries through the trace of the Gram matrix.
private theorem sparse_bound {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℤ)
    (hM : ∀ i j, M i j ∈ ({-1,0,1} : Set ℤ)) :
    (M.det : ℝ)^2 ≤
      ((((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => M p.1 p.2 ≠ 0)).card : ℝ) / n)^n := by
  let A : Matrix (Fin n) (Fin n) ℝ := M.map (Int.cast : ℤ → ℝ)
  let S := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => M p.1 p.2 ≠ 0)
  have hG : (A * Aᴴ).PosSemidef := posSemidef_self_mul_conjTranspose A
  have hH := hG.isHermitian
  have hs (i j : Fin n) : A i j * A i j = if M i j ≠ 0 then (1:ℝ) else 0 := by
    rcases hM i j with h | h | h <;> simp_all [A]
  have ht : (A*Aᴴ).trace = (S.card : ℝ) := by
    simp only [trace, diag_apply, mul_apply, conjTranspose_apply, star_trivial, hs]
    rw [← Fintype.sum_prod_type']
    simp [S, Finset.card_filter]
  have hd : A.det = (M.det : ℝ) := by
    rw [show A = (Int.castRingHom ℝ).mapMatrix M from rfl, ← RingHom.map_det]
    rfl
  have hprod : (∏ i, hH.eigenvalues i) = (M.det : ℝ)^2 := by
    have he := hH.det_eq_prod_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id] at he
    rw [← he, det_mul, det_conjTranspose, hd]
    simp [sq]
  have hsum : ∑ i, hH.eigenvalues i = (S.card : ℝ) := by
    simpa only [RCLike.ofReal_real_eq_id, id] using hH.trace_eq_sum_eigenvalues.symm.trans ht
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hw : ∑ _i : Fin n, ((n : ℝ)⁻¹) = 1 := by simp [hn0]
  have hle := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => (n : ℝ)⁻¹)
    hH.eigenvalues (fun _ _ => by positivity) hw (fun i _ => hG.eigenvalues_nonneg i)
  rw [Real.finsetProd_rpow _ _ (fun i _ => hG.eigenvalues_nonneg i), hprod,
    ← Finset.mul_sum, hsum, mul_comm, ← div_eq_mul_inv] at hle
  have hp := pow_le_pow_left₀ (Real.rpow_nonneg (sq_nonneg _) _) hle n
  rwa [Real.rpow_inv_natCast_pow (sq_nonneg _) (by omega)] at hp

private theorem support_bound {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (sym : A.IsSymm) (diag : ∀ i, A i i ≠ 0) (zero : ∃ i j, A i j = 0) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => A p.1.rev p.2 ≠ 0)).card + 2 ≤ n*n := by
  obtain ⟨i,j,hij⟩ := zero
  have hne : i ≠ j := by rintro rfl; exact diag _ hij
  have hji : A j i = 0 := (sym.apply _ _).trans hij
  let Z := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => A p.1.rev p.2 = 0)
  have sub : {(i.rev,j), (j.rev,i)} ⊆ Z := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp [Z, hij, hji]
  have hpair : (i.rev,j) ≠ (j.rev,i) := fun e => hne (congrArg Prod.snd e).symm
  have hcard : 2 ≤ Z.card := by simpa [hpair] using Finset.card_le_card sub
  have part := Finset.card_filter_add_card_filter_not (fun p : Fin n × Fin n => A p.1.rev p.2 = 0)
    (s := Finset.univ)
  change 2 ≤ ((Finset.univ : Finset (Fin n × Fin n)).filter _).card at hcard
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at part
  calc
    _ ≤ ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => A p.1.rev p.2 ≠ 0)).card + Z.card := Nat.add_le_add_left hcard _
    _ = n*n := by rw [Nat.add_comm]; exact part


-- The determinant of a simultaneous two-row perturbation is quadratic in the parameter.
private theorem two_rows {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) {i j : Fin n}
    (hne : i ≠ j) (u v : Fin n → ℤ) (t : ℤ) :
    ((A.updateRow i (A i + t • u)).updateRow j (A j + t • v)).det =
      A.det + t * ((A.updateRow i u).det + (A.updateRow j v).det) +
        t^2 * ((A.updateRow i u).updateRow j v).det := by
  rw [det_updateRow_add, det_updateRow_smul,
    updateRow_comm _ hne _ (A j), updateRow_eq_self, det_updateRow_add,
    det_updateRow_smul, updateRow_eq_self,
    updateRow_comm _ hne _ v, det_updateRow_add, det_updateRow_smul,
    ← updateRow_comm _ hne (A i) v, updateRow_eq_self, ← updateRow_comm _ hne u v]
  ring

private theorem trapped_minor {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (sym : A.IsSymm) (entry : ∀ i j, A i j ∈ ({-1,0,1} : Set ℤ))
    (strict : ∀ B : Matrix (Fin n) (Fin n) ℤ, B.IsSymm →
      (∀ i j, B i j ∈ ({-1,0,1} : Set ℤ)) →
      (∀ i j, A i j ≠ 0 → B i j = A i j) → B ≠ A →
      (B.submatrix Fin.rev id).det < (A.submatrix Fin.rev id).det)
    {i j : Fin n} (h : i ≠ j) (hz : A i j = 0) :
    let u : Fin n → ℤ := Pi.single j 1
    let v : Fin n → ℤ := Pi.single i 1
    let d : Matrix (Fin n) (Fin n) ℤ → ℤ := fun M => (M.submatrix Fin.rev id).det
    d ((A.updateRow i u).updateRow j v) <
      - |d (A.updateRow i u) + d (A.updateRow j v)| := by
  dsimp only
  let u : Fin n → ℤ := Pi.single j 1
  let v : Fin n → ℤ := Pi.single i 1
  let B (t : ℤ) := (A.updateRow i (A i + t • u)).updateRow j (A j + t • v)
  let d : Matrix (Fin n) (Fin n) ℤ → ℤ := fun M => (M.submatrix Fin.rev id).det
  have hz' : A j i = 0 := (sym.apply _ _).trans hz
  have at_pair (t : ℤ) (x y : Fin n) :
      B t x y = if (x=i ∧ y=j) ∨ (x=j ∧ y=i) then t else A x y := by
    by_cases xi : x=i <;> by_cases xj : x=j <;> by_cases yi : y=i <;> by_cases yj : y=j <;>
      simp_all [B, u, v, updateRow_apply]
  have loss (t : ℤ) (ht : t=1 ∨ t = -1) : d (B t) < d A := by
    apply strict
    · ext x y
      change B t y x = B t x y
      rw [at_pair, at_pair]
      have eqv : (y=i ∧ x=j ∨ y=j ∧ x=i) ↔ (x=i ∧ y=j ∨ x=j ∧ y=i) := by tauto
      simp only [eqv]
      split <;> simp [sym.apply x y]
    · intro x y
      rw [at_pair]
      split
      · rcases ht with rfl | rfl <;> simp
      · exact entry x y
    · intro x y hxy
      rw [at_pair, if_neg]
      rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> contradiction
    · intro e
      have ee := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M i j) e
      simp [at_pair, hz] at ee
      omega
  have perm (M : Matrix (Fin n) (Fin n) ℤ) :
      d M = ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤˣ) : ℤ) * M.det := by
    exact det_permute Fin.revPerm M
  have quadratic (t : ℤ) : d (B t) = d A +
      t * (d (A.updateRow i u) + d (A.updateRow j v)) +
      t^2 * d ((A.updateRow i u).updateRow j v) := by
    simp only [perm, B, two_rows A h u v t]
    ring
  have plus := loss 1 (Or.inl rfl)
  have minus := loss (-1) (Or.inr rfl)
  rw [quadratic] at plus minus
  change d ((A.updateRow i u).updateRow j v) < - |d (A.updateRow i u) + d (A.updateRow j v)|
  rcases le_total 0 (d (A.updateRow i u) + d (A.updateRow j v)) with hpos | hneg
  · rw [abs_of_nonneg hpos]
    linarith
  · rw [abs_of_nonpos hneg]
    linarith



private theorem witness3 :
    ∃ W : Matrix (Fin 3) (Fin 3) ℤ, W.IsSymm ∧
      (∀ i j, W i j = 1 ∨ W i j = -1) ∧ (W.submatrix Fin.rev id).det = 4 := by
  let W : Matrix (Fin 3) (Fin 3) ℤ :=
    !![-1, 1, -1; 1, 1, 1; -1, 1, 1]
  let L : Matrix (Fin 3) (Fin 3) ℤ :=
    !![1, 0, 0; 1, 1, 0; -1, 0, 1]
  let U : Matrix (Fin 3) (Fin 3) ℤ :=
    !![-1, 1, 1; 0, 2, 2; 0, 0, -2]
  have hfac : L * W.submatrix Fin.rev id = U := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hL : L.IsLowerTriangular := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have hU : U.IsUpperTriangular := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have hdl : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ hL]
    decide
  have hdu : U.det = 4 := by
    rw [Matrix.det_of_isUpperTriangular hU]
    decide
  have hdet := congrArg Matrix.det hfac
  rw [Matrix.det_mul, hdl, hdu] at hdet
  refine ⟨W, ?_, ?_, by omega⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i j
    fin_cases i <;> fin_cases j <;> decide

private theorem witness5 :
    ∃ W : Matrix (Fin 5) (Fin 5) ℤ, W.IsSymm ∧
      (∀ i j, W i j = 1 ∨ W i j = -1) ∧ (W.submatrix Fin.rev id).det = 48 := by
  let W : Matrix (Fin 5) (Fin 5) ℤ :=
    !![-1, -1, 1, -1, -1; -1, 1, -1, 1, -1; 1, -1, 1, 1, -1; -1, 1, 1, 1, 1; -1, -1, -1, 1, 1]
  let L : Matrix (Fin 5) (Fin 5) ℤ :=
    !![1, 0, 0, 0, 0; -1, 1, 0, 0, 0; 0, 1, 1, 0, 0; 0, 0, 1, 1, 0; -1, -1, 1, 2, 1]
  let U : Matrix (Fin 5) (Fin 5) ℤ :=
    !![-1, -1, -1, 1, 1; 0, 2, 2, 0, 0; 0, 0, 2, 2, 0; 0, 0, 0, 2, -2; 0, 0, 0, 0, -6]
  have hfac : L * W.submatrix Fin.rev id = U := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hL : L.IsLowerTriangular := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have hU : U.IsUpperTriangular := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have hdl : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ hL]
    decide
  have hdu : U.det = 48 := by
    rw [Matrix.det_of_isUpperTriangular hU]
    decide
  have hdet := congrArg Matrix.det hfac
  rw [Matrix.det_mul, hdl, hdu] at hdet
  refine ⟨W, ?_, ?_, by omega⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i j
    fin_cases i <;> fin_cases j <;> decide

private theorem witness6 :
    ∃ W : Matrix (Fin 6) (Fin 6) ℤ, W.IsSymm ∧
      (∀ i j, W i j = 1 ∨ W i j = -1) ∧ (W.submatrix Fin.rev id).det = 160 := by
  let W : Matrix (Fin 6) (Fin 6) ℤ :=
    !![-1, 1, 1, 1, 1, 1; 1, -1, -1, 1, -1, 1; 1, -1, -1, 1, 1, -1; 1, 1, 1, 1, -1, -1; 1, -1, 1, -1, 1, 1; 1, 1, -1, -1, 1, 1]
  let L : Matrix (Fin 6) (Fin 6) ℤ :=
    !![1, 0, 0, 0, 0, 0; -1, 1, 0, 0, 0, 0; -1, 0, 1, 0, 0, 0; -1, -1, 1, 1, 0, 0; 0, 0, 0, -1, 1, 0; 1, 1, -1, -2, 3, 2]
  let U : Matrix (Fin 6) (Fin 6) ℤ :=
    !![1, 1, -1, -1, 1, 1; 0, -2, 2, 0, 0, 0; 0, 0, 2, 2, -2, -2; 0, 0, 0, 4, -2, -4; 0, 0, 0, 0, -2, 2; 0, 0, 0, 0, 0, 10]
  have hfac : L * W.submatrix Fin.rev id = U := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hL : L.IsLowerTriangular := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have hU : U.IsUpperTriangular := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have hdl : L.det = 2 := by
    rw [Matrix.det_of_isLowerTriangular _ hL]
    decide
  have hdu : U.det = 320 := by
    rw [Matrix.det_of_isUpperTriangular hU]
    decide
  have hdet := congrArg Matrix.det hfac
  rw [Matrix.det_mul, hdl, hdu] at hdet
  refine ⟨W, ?_, ?_, by omega⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i j
    fin_cases i <;> fin_cases j <;> decide

private theorem witness7 :
    ∃ W : Matrix (Fin 7) (Fin 7) ℤ, W.IsSymm ∧
      (∀ i j, W i j = 1 ∨ W i j = -1) ∧ (W.submatrix Fin.rev id).det = 576 := by
  let W : Matrix (Fin 7) (Fin 7) ℤ :=
    !![1, 1, -1, 1, 1, -1, 1; 1, -1, 1, -1, 1, -1, -1; -1, 1, 1, 1, -1, -1, -1; 1, -1, 1, 1, -1, 1, -1; 1, 1, -1, -1, 1, 1, -1; -1, -1, -1, 1, 1, 1, -1; 1, -1, -1, -1, -1, -1, -1]
  let L : Matrix (Fin 7) (Fin 7) ℤ :=
    !![1, 0, 0, 0, 0, 0, 0; 1, 1, 0, 0, 0, 0, 0; 0, 1, 1, 0, 0, 0, 0; -1, 1, 1, 1, 0, 0, 0; 1, 0, 0, 0, 1, 0, 0; 1, 1, 1, 0, 2, 1, 0; -2, -3, -4, -1, -5, -2, 1]
  let U : Matrix (Fin 7) (Fin 7) ℤ :=
    !![1, -1, -1, -1, -1, -1, -1; 0, -2, -2, 0, 0, 0, -2; 0, 0, -2, 0, 2, 2, -2; 0, 0, 0, 2, 2, 4, -2; 0, 0, 0, 0, -2, -2, -2; 0, 0, 0, 0, 0, -2, -6; 0, 0, 0, 0, 0, 0, 18]
  have hfac : L * W.submatrix Fin.rev id = U := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hL : L.IsLowerTriangular := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have hU : U.IsUpperTriangular := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have hdl : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ hL]
    decide
  have hdu : U.det = 576 := by
    rw [Matrix.det_of_isUpperTriangular hU]
    decide
  have hdet := congrArg Matrix.det hfac
  rw [Matrix.det_mul, hdl, hdu] at hdet
  refine ⟨W, ?_, ?_, by omega⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i j
    fin_cases i <;> fin_cases j <;> decide


-- Orders three and five follow from the trace deficit caused by a symmetric zero pair.
-- In the next two orders, the same estimate eliminates all but dense matrices.
private theorem use_budget {n b z : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hn : 0 < n) (entry : ∀ i j, A i j ∈ ({-1,0,1} : Set ℤ))
    (hs : ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => A p.1.rev p.2 ≠ 0)).card ≤ b)
    (hnumeric : ((b : ℝ)/n)^n ≤ (z : ℝ)^2)
    (witness : ∃ W : Matrix (Fin n) (Fin n) ℤ, W.IsSymm ∧
      (∀ i j, W i j = 1 ∨ W i j = -1) ∧ (W.submatrix Fin.rev id).det = z) :
    ∃ W : Matrix (Fin n) (Fin n) ℤ, W.IsSymm ∧
      (∀ i j, W i j = 1 ∨ W i j = -1) ∧
      (A.submatrix Fin.rev id).det ≤ (W.submatrix Fin.rev id).det := by
  obtain ⟨W,hw,hb,hd⟩ := witness
  refine ⟨W,hw,hb,?_⟩
  rw [hd]
  have hu := sparse_bound hn (A.submatrix Fin.rev id) (fun i j => entry i.rev j)
  have hreal : (((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => A p.1.rev p.2 ≠ 0)).card : ℝ) ≤ b := by exact_mod_cast hs
  have hpow := pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hreal (by positivity : 0 ≤ (n:ℝ))) n
  have sq := hu.trans (hpow.trans hnumeric)
  have hz : 0 ≤ (z:ℝ) := by positivity
  have hle := (le_abs_self (((A.submatrix Fin.rev id).det : ℤ):ℝ)).trans (abs_le_of_sq_le_sq sq hz)
  exact_mod_cast hle


private theorem binary_completion {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (ent : ∀ i j, M i j ∈ ({-1,0,1} : Set ℤ)) :
    ∃ N : Matrix (Fin n) (Fin n) ℤ, (∀ i j, N i j=1 ∨ N i j= -1) ∧ M.det ≤ N.det := by
  classical
  let Z (A : Matrix (Fin n) (Fin n) ℤ) :=
    (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => A p.1 p.2 = 0)
  generalize count : (Z M).card = k
  induction k using Nat.strong_induction_on generalizing M with
  | h k ih =>
    by_cases hz : ∃ i j, M i j=0
    · obtain ⟨i,j,hij⟩ := hz
      let T (a : ℤ) := M.updateRow i (Function.update (M i) j a)
      have rows : Function.update (M i) j (1:ℤ) + Function.update (M i) j (-1:ℤ) =
          (2:ℤ) • M i := by
        funext x
        by_cases h : x = j <;> simp [h, hij, Pi.add_apply, Function.update_of_ne, two_mul]
      have midpoint : (T 1).det + (T (-1)).det = 2 * M.det := by
        simp only [T, ← det_updateRow_add, rows, det_updateRow_smul, updateRow_eq_self]
      obtain ⟨a,ha,good⟩ : ∃ a : ℤ, (a = 1 ∨ a = -1) ∧ M.det ≤ (T a).det := by
        by_cases h : M.det ≤ (T 1).det
        · exact ⟨1,Or.inl rfl,h⟩
        · exact ⟨-1,Or.inr rfl,by omega⟩
      have applyT (x y : Fin n) : T a x y = if x=i ∧ y=j then a else M x y := by
        by_cases hx : x=i <;> by_cases hy : y=j <;> simp [T,updateRow_apply,hx,hy]
      have he : ∀ x y, T a x y ∈ ({-1,0,1} : Set ℤ) := by
        intro x y
        rw [applyT]
        split
        · rcases ha with rfl|rfl <;> simp
        · exact ent _ _
      have fewer : (Z (T a)).card < k := by
        rw [← count]
        apply Finset.card_lt_card
        refine (Finset.ssubset_iff_of_subset ?_).2 ?_
        · intro p hp
          simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, applyT] at hp ⊢
          split at hp
          · omega
          · exact hp
        · exact ⟨(i,j), by simp [Z,hij], by simp [Z,applyT]; omega⟩
      obtain ⟨N,hn,hd⟩ := ih _ fewer (T a) he rfl
      exact ⟨N,hn,good.trans hd⟩
    · refine ⟨M, ?_, le_rfl⟩
      intro i j
      have he := ent i j
      rcases he with h|h|h
      · exact Or.inr h
      · exact False.elim (hz ⟨i,j,h⟩)
      · exact Or.inl h

private theorem binary_dvd (M : Matrix (Fin 6) (Fin 6) ℤ)
    (binary : ∀ i j, M i j=1 ∨ M i j= -1) : 32 ∣ M.det := by
  let c (i : Fin 6) : ℤ := if i=0 then 0 else -1
  let r (i : Fin 6) : ℤ := if i=0 then 1 else 2
  let B : Matrix (Fin 6) (Fin 6) ℤ := fun i j => if i=0 then M i j else (M i j-M 0 j)/2
  have eqn : (diagonal r * B).det = M.det := by
    apply det_eq_of_forall_row_eq_smul_add_const c 0 (by simp [c])
    intro i j
    rw [diagonal_mul]
    by_cases hi : i=0
    · simp [hi,r,B,c]
    · rcases binary i j with a|a <;> rcases binary 0 j with b|b <;>
        norm_num [r,B,c,hi,a,b]
  have hr : (diagonal r).det = 32 := by rw [det_diagonal]; decide
  rw [det_mul,hr] at eqn
  exact ⟨_,eqn.symm⟩


private theorem trace_three {T : Matrix (Fin 3) (Fin 3) ℝ} (ht : T.PosSemidef)
    (htr : T.trace ≤ 18) : T.det ≤ 216 := by
  have h := ht.isHermitian
  have hd := h.det_eq_prod_eigenvalues
  have hs := h.trace_eq_sum_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id] at hd hs
  have q := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin 3 => (3:ℝ)⁻¹)
    h.eigenvalues (fun _ _ => by positivity) (by norm_num) (fun i _ => ht.eigenvalues_nonneg i)
  rw [Real.finsetProd_rpow _ _ (fun i _ => ht.eigenvalues_nonneg i), ←hd, ←Finset.mul_sum, ←hs] at q
  have hle : T.det ^ ((3:ℝ)⁻¹) ≤ 6 := by linarith
  have qb := pow_le_pow_left₀ (Real.rpow_nonneg ht.det_nonneg _) hle 3
  norm_cast at qb
  rwa [show (3:ℝ) = ((3:ℕ):ℝ) from rfl, Real.rpow_inv_natCast_pow ht.det_nonneg (by decide)] at qb

private theorem six_gram {G : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ}
    (hg : G.PosDef) (diag : ∀ i, G i i = 6)
    (off : ∀ i j : Fin 3, i ≠ j → G (.inl i) (.inl j) ∈ ({-6,-2,2,6} : Set ℝ)) :
    G.det ≤ 160 * 216 := by
  let C := G.toBlocks₁₁
  let B := G.toBlocks₁₂
  let D := G.toBlocks₂₂
  have hC : C.PosDef := hg.submatrix Sum.inl_injective
  have herm (x y) : G y x = G x y := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hg.isHermitian.eq x) y
  have eqG : fromBlocks C B Bᴴ D = G := by
    ext (i|i) (j|j) <;> first | rfl | exact (by simpa [C,B,D,toBlocks₁₂,conjTranspose_apply] using (herm (.inl j) (.inr i)).symm)
  let _ : Invertible C := hC.isUnit.invertible
  have hS := (PosDef.fromBlocks₁₁ B D hC).mp (eqG.symm ▸ hg.posSemidef)
  have htrace : D.trace = 18 := by norm_num [D,trace,toBlocks₂₂,diag]
  have hsub := (hC.inv.posSemidef.conjTranspose_mul_mul_same B).trace_nonneg
  have hdetS := trace_three hS (by rw [trace_sub,htrace]; linarith)
  have detC : C.det ≤ 160 := by
    have formula : C.det = 216 - 6*(C 0 1 ^ 2 + C 0 2 ^ 2 + C 1 2 ^ 2) +
        2*C 0 1*C 0 2*C 1 2 := by
      rw [det_fin_three]
      simp only [C,toBlocks₁₁,Matrix.of_apply,diag]
      rw [herm (.inl 0) (.inl 1), herm (.inl 0) (.inl 2), herm (.inl 1) (.inl 2)]
      ring
    rw [formula]
    have a : C 0 1 ∈ ({-6,-2,2,6}:Set ℝ) := off _ _ (by decide)
    have b : C 0 2 ∈ ({-6,-2,2,6}:Set ℝ) := off _ _ (by decide)
    have c : C 1 2 ∈ ({-6,-2,2,6}:Set ℝ) := off _ _ (by decide)
    rcases a with h|h|h|h <;> rw [h] <;> rcases b with g|g|g|g <;> rw [g] <;>
      rcases c with f|f|f|f <;> rw [f] <;> norm_num
  rw [←eqG,det_fromBlocks₁₁,invOf_eq_nonsing_inv]
  exact mul_le_mul detC hdetS hS.det_nonneg (by norm_num)

private theorem select_three (p : Fin 6 → Prop) :
    ∃ e : (Fin 3 ⊕ Fin 3) ≃ Fin 6, ∀ i j : Fin 3, p (e (.inl i)) ↔ p (e (.inl j)) := by
  classical
  obtain ⟨s,hs,mono⟩ : ∃ s : Finset (Fin 6), s.card = 3 ∧ ∀ x ∈ s, ∀ y ∈ s, p x ↔ p y := by
    have parts := Finset.card_filter_add_card_filter_not (s := Finset.univ) p
    simp only [Finset.card_univ,Fintype.card_fin] at parts
    by_cases h : 3 ≤ (Finset.univ.filter p).card
    · obtain ⟨s,sub,hs⟩ := Finset.exists_subset_card_eq h
      exact ⟨s,hs,fun x hx y hy => iff_of_true (Finset.mem_filter.mp (sub hx)).2 (Finset.mem_filter.mp (sub hy)).2⟩
    · have hh : 3 ≤ (Finset.univ.filter fun i => ¬p i).card := by omega
      obtain ⟨s,sub,hs⟩ := Finset.exists_subset_card_eq hh
      exact ⟨s,hs,fun x hx y hy => iff_of_false (Finset.mem_filter.mp (sub hx)).2 (Finset.mem_filter.mp (sub hy)).2⟩
  let e₁ := (s.equivFinOfCardEq hs).symm
  have hc : Fintype.card {x : Fin 6 // x ∉ s} = 3 := by simp [Fintype.card_subtype_compl,hs]
  let e₂ := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨(Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ s)), ?_⟩
  exact fun i j => mono _ (e₁ i).property _ (e₁ j).property

private theorem six_signs (f : Fin 6 → ℤ) (h : ∀ i, f i = 1 ∨ f i = -1) :
    ((∏ i, f i) = 1 ∨ (∏ i, f i) = -1) ∧
    ((∏ i, f i) = 1 → (∑ i, f i) ∈ ({-6,-2,2,6} : Set ℤ)) := by
  rw [Fin.prod_univ_six, Fin.sum_univ_six]
  rcases h 0 with a|a <;> rw [a] <;> rcases h 1 with b|b <;> rw [b] <;>
    rcases h 2 with c|c <;> rw [c] <;> rcases h 3 with d|d <;> rw [d] <;>
    rcases h 4 with e|e <;> rw [e] <;> rcases h 5 with f|f <;> rw [f] <;> norm_num


-- A parity class supplies three rows. Their Gram determinant is at most 160,
-- and the complementary Schur block has trace at most 18.
private theorem order_six (M : Matrix (Fin 6) (Fin 6) ℤ)
    (entry : ∀ i j, M i j ∈ ({-1,0,1} : Set ℤ)) : M.det ≤ 160 := by
  obtain ⟨N, binary, hMN⟩ := binary_completion M entry
  apply hMN.trans
  by_contra! big
  let A : Matrix (Fin 6) (Fin 6) ℝ := N.map (Int.cast : ℤ → ℝ)
  let G := A * Aᴴ
  have hdA : A.det = (N.det : ℝ) := by
    rw [show A = (Int.castRingHom ℝ).mapMatrix N from rfl, ← RingHom.map_det]
    rfl
  have hdG : G.det = (N.det : ℝ)^2 := by simp [G,det_mul,hdA,pow_two]
  have pG : G.PosDef := (posSemidef_self_mul_conjTranspose A).posDef_iff_det_ne_zero.mpr (by
    change G.det ≠ 0
    rw [hdG]
    have : (160 : ℝ) < N.det := by exact_mod_cast big
    positivity)
  let q (i : Fin 6) := ∏ j, N i j
  have signs (i : Fin 6) : q i = 1 ∨ q i = -1 := (six_signs _ (binary i)).1
  obtain ⟨e,he⟩ := select_three (fun i => q i = 1)
  have gram (x y : Fin 6) : G x y = ((∑ j, N x j * N y j : ℤ):ℝ) := by
    simp [G,A,mul_apply]
  have diag (x) : G x x = 6 := by
    rw [gram]
    have squares (j) : N x j * N x j = 1 := by rcases binary x j with h|h <;> simp [h]
    simp [squares]
  have off (i j : Fin 3) (_ : i ≠ j) :
      (G.submatrix e e) (.inl i) (.inl j) ∈ ({-6,-2,2,6} : Set ℝ) := by
    let x := e (.inl i)
    let y := e (.inl j)
    have eqv : q x = 1 ↔ q y = 1 := he i j
    have one : q x * q y = 1 := by
      rcases signs x with hx|hx <;> rcases signs y with hy|hy <;> simp_all
    let f (k : Fin 6) := N x k * N y k
    have hf k : f k = 1 ∨ f k = -1 := by
      rcases binary x k with h|h <;> rcases binary y k with g|g <;> simp [f,h,g]
    have prodOne : ∏ k, f k = 1 := by
      simpa only [f,Finset.prod_mul_distrib] using one
    have sums := (six_signs f hf).2 prodOne
    change G x y ∈ _
    rw [gram]
    change ((∑ k, f k : ℤ):ℝ) ∈ _
    rcases sums with h|h|h|h <;> rw [h] <;> norm_num
  have bound := six_gram (pG.submatrix e.injective) (fun i => diag (e i)) off
  rw [det_submatrix_equiv_self, hdG] at bound
  obtain ⟨k,hk⟩ := binary_dvd N binary
  have lower : 192 ≤ N.det := by omega
  have lr : (192:ℝ) ≤ N.det := by exact_mod_cast lower
  nlinarith [sq_nonneg ((N.det:ℝ)-192)]

-- The unresolved finite search at order 7 only includes matrices with at least 44 nonzero entries.
def H1 : Prop := ∀ A : Matrix (Fin 7) (Fin 7) ℤ, A.IsSymm →
    (∀ i j, A i j ∈ ({-1,0,1} : Set ℤ)) → (∀ i, A i i ≠ 0) →
    (∃ i j, A i j = 0) →
    44 ≤ ((Finset.univ : Finset (Fin 7 × Fin 7)).filter (fun p => A p.1.rev p.2 ≠ 0)).card →
    (A.submatrix Fin.rev id).det ≤ 576

-- At every trapped zero, the signed two-row minor must be strictly negative, with
-- magnitude larger than the absolute value of the sum of the two one-row coefficients.
def H2 : Prop := ∀ n : ℕ, 9 ≤ n → (∀ k : ℕ, n ≠ 2^k) →
    let d : Matrix (Fin n) (Fin n) ℤ → ℤ := fun M => (M.submatrix Fin.rev id).det
    ∀ A : Matrix (Fin n) (Fin n) ℤ, A.IsSymm →
      (∀ i j, A i j ∈ ({-1,0,1} : Set ℤ)) → (∀ i, A i i ≠ 0) →
      (∃ i j, A i j = 0) → 0 < d A →
      (∀ i j, i ≠ j → A i j = 0 →
        let u : Fin n → ℤ := Pi.single j 1
        let v : Fin n → ℤ := Pi.single i 1
        d ((A.updateRow i u).updateRow j v) < - |d (A.updateRow i u) + d (A.updateRow j v)|) →
      (∀ B : Matrix (Fin n) (Fin n) ℤ, B.IsSymm →
        (∀ i j, B i j ∈ ({-1,0,1} : Set ℤ)) →
        (∃ i, ∀ j k, j ≠ i → k ≠ i → B j k = A j k) → d B ≤ d A) →
      ∃ B : Matrix (Fin n) (Fin n) ℤ, B.IsSymm ∧
        (∀ i j, B i j = 1 ∨ B i j = -1) ∧ d A ≤ d B

theorem main : H1 → H2 → OMA.R_oeis_a034918_R1.H3 := by
  intro seven large n hn hpow
  dsimp only
  intro A sym entry diag zero positive strict localMax
  by_cases big : 9 ≤ n
  · apply large n big hpow A sym entry diag zero positive _ localMax
    intro i j h hz
    exact trapped_minor A sym entry strict h hz
  have nz4 := hpow 2
  have nz8 := hpow 3
  norm_num at nz4 nz8
  have sizes : n = 3 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  have missing := support_bound sym diag zero
  rcases sizes with rfl | rfl | rfl | rfl
  · apply use_budget (b := 7) (z := 4) (by decide) entry _ (by norm_num) witness3
    omega
  · apply use_budget (b := 23) (z := 48) (by decide) entry _ (by norm_num) witness5
    omega
  · obtain ⟨W,hw,hb,hd⟩ := witness6
    refine ⟨W,hw,hb,?_⟩
    rw [hd]
    exact order_six _ (fun i j => entry i.rev j)
  · by_cases hs : ((Finset.univ : Finset (Fin 7 × Fin 7)).filter (fun p => A p.1.rev p.2 ≠ 0)).card ≤ 43
    · exact use_budget (b := 43) (z := 576) (by decide) entry hs (by norm_num) witness7
    · obtain ⟨W,hw,hb,hd⟩ := witness7
      exact ⟨W,hw,hb, hd.symm ▸ seven A sym entry diag zero (by omega)⟩

end OMA.R_oeis_a034918_R1_H3_R1
