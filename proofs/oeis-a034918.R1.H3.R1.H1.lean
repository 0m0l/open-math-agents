import OMAReductions.R_oeis_a034918_R1_H3_R1

-- Step oeis-a034918.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a034918.R1.H3.R1
-- Credit: @yofabrick

namespace A034918H1
open Matrix
open scoped BigOperators

theorem binary_completion {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (ent : ∀ i j, M i j ∈ ({-1, 0, 1} : Set ℤ)) :
    ∃ N : Matrix (Fin n) (Fin n) ℤ, (∀ i j, N i j = 1 ∨ N i j = -1) ∧ M.det ≤ N.det := by
  classical
  let Z (A : Matrix (Fin n) (Fin n) ℤ) :=
    (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => A p.1 p.2 = 0)
  generalize count : (Z M).card = k
  induction k using Nat.strong_induction_on generalizing M with
  | h k ih =>
    by_cases hz : ∃ i j, M i j = 0
    · obtain ⟨i, j, hij⟩ := hz
      let T (a : ℤ) := M.updateRow i (Function.update (M i) j a)
      have rows : Function.update (M i) j (1 : ℤ) + Function.update (M i) j (-1 : ℤ) =
          (2 : ℤ) • M i := by
        funext x
        by_cases h : x = j <;> simp [h, hij, Pi.add_apply, Function.update_of_ne, two_mul]
      have midpoint : (T 1).det + (T (-1)).det = 2 * M.det := by
        simp only [T, ← det_updateRow_add, rows, det_updateRow_smul, updateRow_eq_self]
      obtain ⟨a, ha, good⟩ : ∃ a : ℤ, (a = 1 ∨ a = -1) ∧ M.det ≤ (T a).det := by
        by_cases h : M.det ≤ (T 1).det
        · exact ⟨1, Or.inl rfl, h⟩
        · exact ⟨-1, Or.inr rfl, by omega⟩
      have applyT (x y : Fin n) : T a x y = if x = i ∧ y = j then a else M x y := by
        by_cases hx : x = i <;> by_cases hy : y = j <;> simp [T, updateRow_apply, hx, hy]
      have he : ∀ x y, T a x y ∈ ({-1, 0, 1} : Set ℤ) := by
        intro x y
        rw [applyT]
        split
        · rcases ha with rfl | rfl <;> simp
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
        · exact ⟨(i, j), by simp [Z, hij], by simp [Z, applyT]; omega⟩
      obtain ⟨N, hn, hd⟩ := ih _ fewer (T a) he rfl
      exact ⟨N, hn, good.trans hd⟩
    · refine ⟨M, ?_, le_rfl⟩
      intro i j
      have he := ent i j
      rcases he with h | h | h
      · exact Or.inr h
      · exact False.elim (hz ⟨i, j, h⟩)
      · exact Or.inl h

theorem binary_dvd_64 (M : Matrix (Fin 7) (Fin 7) ℤ)
    (binary : ∀ i j, M i j = 1 ∨ M i j = -1) : (64 : ℤ) ∣ M.det := by
  let c (i : Fin 7) : ℤ := if i = 0 then 0 else -1
  let r (i : Fin 7) : ℤ := if i = 0 then 1 else 2
  let B : Matrix (Fin 7) (Fin 7) ℤ := fun i j => if i = 0 then M i j else (M i j - M 0 j) / 2
  have eqn : (diagonal r * B).det = M.det := by
    apply det_eq_of_forall_row_eq_smul_add_const c 0 (by simp [c])
    intro i j
    rw [diagonal_mul]
    by_cases hi : i = 0
    · simp [hi, r, B, c]
    · rcases binary i j with a | a <;> rcases binary 0 j with b | b <;>
        norm_num [r, B, c, hi, a, b]
  have hr : (diagonal r).det = 64 := by rw [det_diagonal]; decide
  rw [det_mul, hr] at eqn
  exact ⟨_, eqn.symm⟩

theorem seven_signs_subset (f : Fin 7 → ℤ) (h : ∀ i, f i = 1 ∨ f i = -1) (s : Finset (Fin 7)) :
    (∏ i ∈ s, f i = (-1 : ℤ) ^ (s.filter (fun i => f i = -1)).card) ∧
      (∑ i ∈ s, f i = (s.card : ℤ) - 2 * ((s.filter (fun i => f i = -1)).card : ℤ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha,
      Finset.filter_insert]
    rcases h a with ha1 | ha1
    · have hne : f a ≠ -1 := by omega
      rw [if_neg hne, ha1, one_mul, ih.1, ih.2]
      push_cast
      constructor <;> [rfl; ring]
    · rw [if_pos ha1, Finset.card_insert_of_notMem (by simp [ha]), ha1, ih.1, ih.2]
      push_cast
      constructor
      · rw [pow_succ']
      · ring

theorem seven_signs (f : Fin 7 → ℤ) (h : ∀ i, f i = 1 ∨ f i = -1) :
    ((∏ i, f i = 1 ∨ ∏ i, f i = -1)) ∧
      (∏ i, f i = 1 → ∑ i, f i ∈ ({-5, -1, 3, 7} : Set ℤ)) := by
  classical
  have hs := seven_signs_subset f h Finset.univ
  have hc : (Finset.univ.filter (fun i => f i = -1)).card ≤ 7 := by
    simpa [Finset.card_univ] using Finset.card_filter_le (Finset.univ : Finset (Fin 7)) (fun i => f i = -1)
  have h7 : (Finset.univ : Finset (Fin 7)).card = 7 := by simp
  rw [h7] at hs
  set k := (Finset.univ.filter (fun i => f i = -1)).card
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hp : (-1 : ℤ) ^ k = 1 := by
      rw [hm, ← two_mul, pow_mul]
      norm_num
    rw [hp] at hs
    refine ⟨Or.inl hs.1, fun _ => ?_⟩
    rw [hs.2]
    have hcases : k = 0 ∨ k = 2 ∨ k = 4 ∨ k = 6 := by omega
    rcases hcases with hk | hk | hk | hk <;> rw [hk] <;> norm_num
  · have hp : (-1 : ℤ) ^ k = -1 := by
      rw [hm, pow_add, pow_mul]
      norm_num
    rw [hp] at hs
    refine ⟨Or.inr hs.1, fun h1 => ?_⟩
    exfalso
    linarith [hs.1]

theorem trace_psd_det_le {n : ℕ} (hn : 0 < n) {T : Matrix (Fin n) (Fin n) ℝ} (ht : T.PosSemidef)
    {c : ℝ} (htr : T.trace ≤ c) : T.det ≤ (c / n) ^ n := by
  have h := ht.isHermitian
  have hd := h.det_eq_prod_eigenvalues
  have hs := h.trace_eq_sum_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id] at hd hs
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hw : ∑ _i : Fin n, ((n : ℝ)⁻¹) = 1 := by simp [hn0]
  have q := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin n => (n : ℝ)⁻¹)
    h.eigenvalues (fun _ _ => by positivity) hw (fun i _ => ht.eigenvalues_nonneg i)
  rw [Real.finsetProd_rpow _ _ (fun i _ => ht.eigenvalues_nonneg i), ← hd, ← Finset.mul_sum, ← hs] at q
  have hq : T.det ^ ((n : ℝ)⁻¹) ≤ c / n := by
    calc T.det ^ ((n : ℝ)⁻¹) ≤ (n : ℝ)⁻¹ * T.trace := q
      _ ≤ (n : ℝ)⁻¹ * c := mul_le_mul_of_nonneg_left htr (by positivity)
      _ = c / n := by ring
  have qb := pow_le_pow_left₀ (Real.rpow_nonneg ht.det_nonneg _) hq n
  rwa [Real.rpow_inv_natCast_pow ht.det_nonneg (by omega)] at qb

theorem posDef_add_posSemidef {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hB : B.PosSemidef) : (A + B).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨hA.1.add hB.1, fun x hx => ?_⟩
  rw [add_mulVec, dotProduct_add]
  have ha := (posDef_iff_dotProduct_mulVec.mp hA).2 hx
  have hb := (posSemidef_iff_dotProduct_mulVec.mp hB).2 x
  linarith

theorem row_mul_mat_mul_col_apply {k : ℕ} (v u : Fin k → ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    (q : Unit) :
    (replicateRow Unit v * A * replicateCol Unit u) q q = v ⬝ᵥ (A *ᵥ u) := by
  simp only [mul_apply, replicateRow_apply, replicateCol_apply, dotProduct, mulVec,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

theorem col_mul_row_mulVec {k : ℕ} (u v w : Fin k → ℝ) (i : Fin k) :
    ((replicateCol Unit u * replicateRow Unit v) *ᵥ w) i = u i * (v ⬝ᵥ w) := by
  simp only [mulVec, mul_apply, replicateCol_apply, replicateRow_apply, dotProduct,
    Finset.mul_sum, Fintype.univ_punit, Finset.sum_singleton]
  refine Finset.sum_congr rfl fun j _ => by ring

theorem psd_add_det_ge {k : ℕ} {S M : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.PosDef) (hM : M.PosSemidef) : S.det ≤ (S + M).det := by
  classical
  let U : Matrix (Fin k) (Fin k) ℝ := hM.isHermitian.eigenvectorUnitary
  let d : Fin k → ℝ := hM.isHermitian.eigenvalues
  have hspec : M = U * diagonal d * Uᴴ := by
    have hst := hM.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hst
    simpa [U, d, RCLike.ofReal_real_eq_id, Function.comp_def, Matrix.star_eq_conjTranspose] using hst
  have hUU : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hM.isHermitian.eigenvectorUnitary
  have hUU' : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hM.isHermitian.eigenvectorUnitary
  let S' : Matrix (Fin k) (Fin k) ℝ := Uᴴ * S * U
  have hS' : S'.PosDef := by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · simp only [S', IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose, hS.1.eq, mul_assoc]
    · have hUx : U *ᵥ x ≠ 0 := by
        intro h0
        apply hx
        calc x = (1 : Matrix (Fin k) (Fin k) ℝ) *ᵥ x := (one_mulVec x).symm
          _ = (Uᴴ * U) *ᵥ x := by rw [hUU']
          _ = Uᴴ *ᵥ (U *ᵥ x) := (mulVec_mulVec x Uᴴ U).symm
          _ = Uᴴ *ᵥ 0 := by rw [h0]
          _ = 0 := mulVec_zero Uᴴ
      have hpos := (posDef_iff_dotProduct_mulVec.mp hS).2 hUx
      have heq : star x ⬝ᵥ (S' *ᵥ x) = star (U *ᵥ x) ⬝ᵥ (S *ᵥ (U *ᵥ x)) := by
        calc star x ⬝ᵥ (S' *ᵥ x)
            = x ⬝ᵥ (Uᴴ *ᵥ ((S * U) *ᵥ x)) := by simp [S', star_trivial, mul_assoc, mulVec_mulVec]
          _ = (x ᵥ* Uᴴ) ⬝ᵥ ((S * U) *ᵥ x) := by rw [← dotProduct_mulVec]
          _ = (U *ᵥ x) ⬝ᵥ (S *ᵥ (U *ᵥ x)) := by
              rw [conjTranspose_eq_transpose_of_trivial, vecMul_transpose, mulVec_mulVec]
      rw [heq]
      exact hpos
  have hdetU : Uᴴ.det * U.det = 1 := by rw [← det_mul, hUU', det_one]
  have hdetS' : S'.det = S.det := by
    simp only [S', det_mul]
    calc (Uᴴ.det * S.det) * U.det = S.det * (Uᴴ.det * U.det) := by ring
      _ = S.det * 1 := by rw [hdetU]
      _ = S.det := mul_one _
  have hconj : S + M = U * (S' + diagonal d) * Uᴴ := by
    calc S + M = (U * Uᴴ) * S * (U * Uᴴ) + U * diagonal d * Uᴴ := by rw [hUU, one_mul, mul_one, hspec]
      _ = U * (S' + diagonal d) * Uᴴ := by simp only [S', mul_add, add_mul, mul_assoc]
  have hdetSM : (S + M).det = (S' + diagonal d).det := by
    rw [hconj, det_mul, det_mul]
    calc (U.det * (S' + diagonal d).det) * Uᴴ.det = (S' + diagonal d).det * (Uᴴ.det * U.det) := by ring
      _ = (S' + diagonal d).det * 1 := by rw [hdetU]
      _ = (S' + diagonal d).det := mul_one _
  rw [← hdetS', hdetSM]
  let D (t : Finset (Fin k)) : Matrix (Fin k) (Fin k) ℝ :=
    diagonal (fun i => if i ∈ t then d i else 0)
  have hstep : ∀ t : Finset (Fin k), (S' + D t).PosDef ∧ S'.det ≤ (S' + D t).det := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      have hD0 : D ∅ = 0 := by ext i j; simp [D]
      rw [hD0, add_zero]
      exact ⟨hS', le_rfl⟩
    | @insert a t ha ih =>
      obtain ⟨hA_pd, hA_det⟩ := ih
      set A := S' + D t
      let u : Fin k → ℝ := fun i => if i = a then d a else 0
      let v : Fin k → ℝ := fun i => if i = a then 1 else 0
      have hDins : D (insert a t) = D t + replicateCol Unit u * replicateRow Unit v := by
        ext i j
        by_cases hij : i = j
        · subst hij
          by_cases hi : i = a <;> simp [D, u, v, mul_apply, ha, hi]
        · dsimp only [D]
          rw [Matrix.add_apply, diagonal_apply_ne _ hij, diagonal_apply_ne _ hij, zero_add]
          by_cases hi : i = a <;> by_cases hj : j = a
          · exact absurd (hi.trans hj.symm) hij
          · simp [u, v, mul_apply, hi, hj]
          · simp [u, v, mul_apply, hi, hj]
          · simp [u, v, mul_apply, hi, hj]
      have hsplit : S' + D (insert a t) = A + replicateCol Unit u * replicateRow Unit v := by
        rw [hDins, add_assoc]
      have hD_psd : (D (insert a t)).PosSemidef := by
        rw [posSemidef_diagonal_iff]
        intro i
        split
        · exact hM.eigenvalues_nonneg i
        · exact le_rfl
      refine ⟨posDef_add_posSemidef hS' hD_psd, ?_⟩
      have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA_pd.det_pos.ne'
      rw [hsplit, det_add_replicateCol_mul_replicateRow hA_unit u v]
      have h1 : (1 + replicateRow Unit v * A⁻¹ * replicateCol Unit u).det = 1 + d a * A⁻¹ a a := by
        rw [det_unique]
        simp only [Matrix.add_apply, Matrix.one_apply_eq, row_mul_mat_mul_col_apply]
        have hdot : v ⬝ᵥ (A⁻¹ *ᵥ u) = d a * A⁻¹ a a := by
          simp only [dotProduct, mulVec]
          rw [Finset.sum_eq_single a]
          · simp only [v, if_pos rfl, one_mul]
            rw [Finset.sum_eq_single a]
            · simp [u, mul_comm]
            · intro y _ hy; simp [u, hy]
            · intro h; exact False.elim (h (Finset.mem_univ a))
          · intro x _ hx; simp [v, hx]
          · intro h; exact False.elim (h (Finset.mem_univ a))
        linarith
      rw [h1]
      have hinv_pd : A⁻¹.PosDef := hA_pd.inv
      have hAinv_aa : 0 ≤ A⁻¹ a a := by
        have hv : v ≠ 0 := by
          intro h0
          have := congrFun h0 a
          simp [v] at this
        have hp := (posDef_iff_dotProduct_mulVec.mp hinv_pd).2 hv
        have hval : star v ⬝ᵥ (A⁻¹ *ᵥ v) = A⁻¹ a a := by
          simp only [star_trivial, dotProduct, mulVec]
          rw [Finset.sum_eq_single a]
          · simp only [v, if_pos rfl, one_mul]
            rw [Finset.sum_eq_single a]
            · simp
            · intro y _ hy; simp [hy]
            · intro h; exact False.elim (h (Finset.mem_univ a))
          · intro x _ hx; simp only [v, if_neg hx, zero_mul]
          · intro h; exact False.elim (h (Finset.mem_univ a))
        linarith
      have hda : 0 ≤ d a := hM.eigenvalues_nonneg a
      have hge1 : 1 ≤ 1 + d a * A⁻¹ a a := by nlinarith
      calc S'.det ≤ A.det := hA_det
        _ = A.det * 1 := (mul_one _).symm
        _ ≤ A.det * (1 + d a * A⁻¹ a a) := mul_le_mul_of_nonneg_left hge1 (le_of_lt hA_pd.det_pos)
  have hDuniv : D Finset.univ = diagonal d := by ext i j; simp [D]
  simpa [hDuniv] using (hstep Finset.univ).2

theorem schur_det_bounds {m n : ℕ} {G : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ}
    (hG : G.PosDef) :
    (∃ S : Matrix (Fin n) (Fin n) ℝ, S.PosSemidef ∧ S.trace ≤ G.toBlocks₂₂.trace ∧
      G.det = G.toBlocks₁₁.det * S.det) ∧
    (G.det ≤ G.toBlocks₁₁.det * G.toBlocks₂₂.det) := by
  let C := G.toBlocks₁₁
  let B := G.toBlocks₁₂
  let D := G.toBlocks₂₂
  have hC : C.PosDef := hG.submatrix Sum.inl_injective
  have herm (x y) : G y x = G x y := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hG.isHermitian.eq x) y
  have eqG : fromBlocks C B Bᴴ D = G := by
    ext (i | i) (j | j) <;>
      first | rfl | exact (by simpa [C, B, D, toBlocks₁₂, conjTranspose_apply] using (herm (.inl j) (.inr i)).symm)
  let _ : Invertible C := hC.isUnit.invertible
  have hS : (D - Bᴴ * C⁻¹ * B).PosDef := by
    have hpd : (fromBlocks C B Bᴴ D).PosDef := eqG.symm ▸ hG
    rw [posDef_iff_dotProduct_mulVec]
    have hD_herm : D.IsHermitian := (hG.submatrix Sum.inr_injective).1
    have hM_herm : (Bᴴ * C⁻¹ * B).IsHermitian := by
      simpa [mul_assoc] using (hC.inv.posSemidef.conjTranspose_mul_mul_same B).1
    have hherm : (D - Bᴴ * C⁻¹ * B).IsHermitian := hD_herm.sub hM_herm
    refine ⟨hherm, fun x hx => ?_⟩
    let y : Fin m ⊕ Fin n → ℝ := (-((C⁻¹ * B) *ᵥ x)) ⊕ᵥ x
    have hy : y ≠ 0 := fun h0 => hx (funext fun i => congrFun h0 (Sum.inr i))
    have hpos := (posDef_iff_dotProduct_mulVec.mp hpd).2 hy
    rw [dotProduct_mulVec, schur_complement_eq₁₁ B D _ _ hC.1, neg_add_cancel, dotProduct_zero,
      zero_add, ← dotProduct_mulVec] at hpos
    simpa [y, invOf_eq_nonsing_inv] using hpos
  have hM : (Bᴴ * C⁻¹ * B).PosSemidef := by
    simpa [mul_assoc] using hC.inv.posSemidef.conjTranspose_mul_mul_same B
  have hdet : G.det = C.det * (D - Bᴴ * C⁻¹ * B).det := by
    rw [← eqG, det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  have htrace : (D - Bᴴ * C⁻¹ * B).trace ≤ D.trace := by
    rw [trace_sub]
    linarith [hM.trace_nonneg]
  have hle : (D - Bᴴ * C⁻¹ * B).det ≤ D.det := by
    have hsum : (D - Bᴴ * C⁻¹ * B) + Bᴴ * C⁻¹ * B = D := sub_add_cancel D _
    simpa [hsum] using psd_add_det_ge hS hM
  refine ⟨⟨D - Bᴴ * C⁻¹ * B, hS.posSemidef, htrace, hdet⟩, ?_⟩
  rw [hdet]
  exact mul_le_mul_of_nonneg_left hle (le_of_lt hC.det_pos)

theorem equiv_pair {i j : Fin 7} (hij : i ≠ j) :
    ∃ e : (Fin 2 ⊕ Fin 5) ≃ Fin 7, e (.inl 0) = i ∧ e (.inl 1) = j := by
  classical
  let s : Finset (Fin 7) := {i, j}
  have hs : s.card = 2 := Finset.card_pair hij
  let f : Fin 2 → {x : Fin 7 // x ∈ s} := fun r =>
    if r = 0 then ⟨i, by simp [s]⟩ else ⟨j, by simp [s]⟩
  let g : {x : Fin 7 // x ∈ s} → Fin 2 := fun x =>
    if x.1 = i then 0 else 1
  have hgf : Function.LeftInverse g f := by
    intro r
    fin_cases r <;> simp [f, g, hij.symm]
  have hfg : Function.RightInverse g f := by
    intro ⟨x, hx⟩
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · simp [f, g]
    · simp [f, g, hij.symm]
  let e1 : Fin 2 ≃ {x : Fin 7 // x ∈ s} := ⟨f, g, hgf, hfg⟩
  have hc : Fintype.card {x : Fin 7 // x ∉ s} = 5 := by
    simp [Fintype.card_subtype_compl, hs]
  let e2 : Fin 5 ≃ {x : Fin 7 // x ∉ s} := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨(Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ s)), ?_, ?_⟩
  · simp [e1, f]
  · simp [e1, f]

theorem equiv_triple {i j k : Fin 7} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ∃ e : (Fin 3 ⊕ Fin 4) ≃ Fin 7, e (.inl 0) = i ∧ e (.inl 1) = j ∧ e (.inl 2) = k := by
  classical
  let s : Finset (Fin 7) := {i, j, k}
  have hi_notin : i ∉ ({j, k} : Finset (Fin 7)) := by simp [hij, hik]
  have hs : s.card = 3 := by
    rw [Finset.card_insert_of_notMem hi_notin, Finset.card_pair hjk]
  let f : Fin 3 → {x : Fin 7 // x ∈ s} := fun r =>
    if r = 0 then ⟨i, by simp [s]⟩ else if r = 1 then ⟨j, by simp [s]⟩ else ⟨k, by simp [s]⟩
  let g : {x : Fin 7 // x ∈ s} → Fin 3 := fun x =>
    if x.1 = i then 0 else if x.1 = j then 1 else 2
  have hgf : Function.LeftInverse g f := by
    intro r
    fin_cases r <;> simp [f, g, hij.symm, hik.symm, hjk.symm]
  have hfg : Function.RightInverse g f := by
    intro ⟨x, hx⟩
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · simp [f, g]
    · simp [f, g, hij.symm]
    · simp [f, g, hik.symm, hjk.symm]
  let e1 : Fin 3 ≃ {x : Fin 7 // x ∈ s} := ⟨f, g, hgf, hfg⟩
  have hc : Fintype.card {x : Fin 7 // x ∉ s} = 4 := by
    simp [Fintype.card_subtype_compl, hs]
  let e2 : Fin 4 ≃ {x : Fin 7 // x ∉ s} := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨(Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ s)), ?_, ?_, ?_⟩
  · simp [e1, f]
  · simp [e1, f]
  · simp [e1, f]

theorem det_four_le_2048 (D : Matrix (Fin 4) (Fin 4) ℝ)
    (sym : ∀ u v, D v u = D u v) (diag : ∀ u, D u u = 7)
    (off : ∀ u v, u ≠ v → D u v = -1 ∨ D u v = 3) : D.det ≤ 2048 := by
  have h00 := diag 0
  have h11 := diag 1
  have h22 := diag 2
  have h33 := diag 3
  have h10 := sym 0 1
  have h20 := sym 0 2
  have h30 := sym 0 3
  have h21 := sym 1 2
  have h31 := sym 1 3
  have h32 := sym 2 3
  have hdet : D.det =
      D 0 0 * (D 1 1 * D 2 2 * D 3 3 + D 1 2 * D 2 3 * D 3 1 + D 1 3 * D 2 1 * D 3 2
        - D 1 1 * D 2 3 * D 3 2 - D 1 2 * D 2 1 * D 3 3 - D 1 3 * D 2 2 * D 3 1)
      - D 0 1 * (D 1 0 * D 2 2 * D 3 3 + D 1 2 * D 2 3 * D 3 0 + D 1 3 * D 2 0 * D 3 2
        - D 1 0 * D 2 3 * D 3 2 - D 1 2 * D 2 0 * D 3 3 - D 1 3 * D 2 2 * D 3 0)
      + D 0 2 * (D 1 0 * D 2 1 * D 3 3 + D 1 1 * D 2 3 * D 3 0 + D 1 3 * D 2 0 * D 3 1
        - D 1 0 * D 2 3 * D 3 1 - D 1 1 * D 2 0 * D 3 3 - D 1 3 * D 2 1 * D 3 0)
      - D 0 3 * (D 1 0 * D 2 1 * D 3 2 + D 1 1 * D 2 2 * D 3 0 + D 1 2 * D 2 0 * D 3 1
        - D 1 0 * D 2 2 * D 3 1 - D 1 1 * D 2 0 * D 3 2 - D 1 2 * D 2 1 * D 3 0) := by
    rw [det_succ_row_zero, Fin.sum_univ_four]
    simp [det_fin_three, Fin.succAbove]
    ring
  rw [hdet, h00, h11, h22, h33, h10, h20, h30, h21, h31, h32]
  have o01 := off 0 1 (by decide)
  have o02 := off 0 2 (by decide)
  have o03 := off 0 3 (by decide)
  have o12 := off 1 2 (by decide)
  have o13 := off 1 3 (by decide)
  have o23 := off 2 3 (by decide)
  rcases o01 with h | h <;> rw [h] <;>
  rcases o02 with h | h <;> rw [h] <;>
  rcases o03 with h | h <;> rw [h] <;>
  rcases o12 with h | h <;> rw [h] <;>
  rcases o13 with h | h <;> rw [h] <;>
  rcases o23 with h | h <;> rw [h] <;> norm_num

private theorem pw_head {x y : ℕ} {t : List ℕ} (h : (x :: y :: t).Pairwise (· ≥ ·)) : y ≤ x :=
  (List.pairwise_cons.mp h).1 y (by simp)

private theorem pw_tail {x : ℕ} {t : List ℕ} (h : (x :: t).Pairwise (· ≥ ·)) : t.Pairwise (· ≥ ·) :=
  (List.pairwise_cons.mp h).2

theorem list_partition_bound (L : List ℕ) (hsorted : L.Pairwise (· ≥ ·))
    (hpos : ∀ x ∈ L, 1 ≤ x) (hsum : L.sum = 7) :
    (4 : ℝ)^7 * (L.map (fun x : ℕ => (x : ℝ) + 1)).prod *
      (1 - (L.map (fun x : ℕ => (x : ℝ) / (4 * ((x : ℝ) + 1)))).sum) < 409600 := by
  have hlen : L.length ≤ 7 := by
    calc L.length = (L.map (fun _ => 1)).sum := by simp
      _ ≤ (L.map id).sum := List.sum_le_sum (fun x hx => hpos x hx)
      _ = L.sum := by simp
      _ = 7 := hsum
  have hex :
      L = [7] ∨ L = [6, 1] ∨ L = [5, 2] ∨ L = [5, 1, 1] ∨ L = [4, 3] ∨
      L = [4, 2, 1] ∨ L = [4, 1, 1, 1] ∨ L = [3, 3, 1] ∨ L = [3, 2, 2] ∨
      L = [3, 2, 1, 1] ∨ L = [3, 1, 1, 1, 1] ∨ L = [2, 2, 2, 1] ∨
      L = [2, 2, 1, 1, 1] ∨ L = [2, 1, 1, 1, 1, 1] ∨ L = [1, 1, 1, 1, 1, 1, 1] := by
    rcases L with _ | ⟨a, L1⟩
    · simp at hsum
    · have ha : 1 ≤ a := hpos a (by simp)
      rcases L1 with _ | ⟨b, L2⟩
      · simp at hsum; subst hsum; simp
      · have hb : 1 ≤ b := hpos b (by simp)
        have hab : b ≤ a := pw_head hsorted
        have hs1 := pw_tail hsorted
        rcases L2 with _ | ⟨c, L3⟩
        · simp at hsum
          have : a = 6 ∧ b = 1 ∨ a = 5 ∧ b = 2 ∨ a = 4 ∧ b = 3 := by omega
          rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        · have hc : 1 ≤ c := hpos c (by simp)
          have hbc : c ≤ b := pw_head hs1
          have hs2 := pw_tail hs1
          rcases L3 with _ | ⟨d, L4⟩
          · simp at hsum
            have : (a = 5 ∧ b = 1 ∧ c = 1) ∨ (a = 4 ∧ b = 2 ∧ c = 1) ∨
                (a = 3 ∧ b = 3 ∧ c = 1) ∨ (a = 3 ∧ b = 2 ∧ c = 2) := by omega
            rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
          · have hd : 1 ≤ d := hpos d (by simp)
            have hcd : d ≤ c := pw_head hs2
            have hs3 := pw_tail hs2
            rcases L4 with _ | ⟨e, L5⟩
            · simp at hsum
              have : (a = 4 ∧ b = 1 ∧ c = 1 ∧ d = 1) ∨ (a = 3 ∧ b = 2 ∧ c = 1 ∧ d = 1) ∨
                  (a = 2 ∧ b = 2 ∧ c = 2 ∧ d = 1) := by omega
              rcases this with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> simp
            · have he : 1 ≤ e := hpos e (by simp)
              have hde : e ≤ d := pw_head hs3
              have hs4 := pw_tail hs3
              rcases L5 with _ | ⟨f, L6⟩
              · simp at hsum
                have : (a = 3 ∧ b = 1 ∧ c = 1 ∧ d = 1 ∧ e = 1) ∨
                    (a = 2 ∧ b = 2 ∧ c = 1 ∧ d = 1 ∧ e = 1) := by omega
                rcases this with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> simp
              · have hf : 1 ≤ f := hpos f (by simp)
                have hef : f ≤ e := pw_head hs4
                have hs5 := pw_tail hs4
                rcases L6 with _ | ⟨g, L7⟩
                · simp at hsum
                  have : a = 2 ∧ b = 1 ∧ c = 1 ∧ d = 1 ∧ e = 1 ∧ f = 1 := by omega
                  rcases this with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; simp
                · have hg : 1 ≤ g := hpos g (by simp)
                  have hfg : g ≤ f := pw_head hs5
                  rcases L7 with _ | ⟨h, L8⟩
                  · simp at hsum
                    have : a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 ∧ e = 1 ∧ f = 1 ∧ g = 1 := by omega
                    rcases this with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; simp
                  · simp only [List.length_cons] at hlen
                    omega
  rcases hex with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

section ClassGram
open Classical

noncomputable def classInd (C : Finset (Fin 7)) : Fin 7 → ℝ := fun x =>
  if x ∈ C then 1 else 0

theorem classInd_dot_self (C : Finset (Fin 7)) : classInd C ⬝ᵥ classInd C = (C.card : ℝ) := by
  simp only [dotProduct, classInd]
  have hterm : ∀ x : Fin 7, (if x ∈ C then (1 : ℝ) else 0) * (if x ∈ C then (1 : ℝ) else 0) =
      if x ∈ C then 1 else 0 := by
    intro x; by_cases hx : x ∈ C <;> simp [hx]
  simp_rw [hterm]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem classInd_dot_disjoint {C₁ C₂ : Finset (Fin 7)} (h : Disjoint C₁ C₂) :
    classInd C₁ ⬝ᵥ classInd C₂ = 0 := by
  simp only [dotProduct, classInd]
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : x ∈ C₁
  · simp [hx, Finset.disjoint_left.mp h hx]
  · simp [hx]

noncomputable def classGram (s : Finset (Finset (Fin 7))) : Matrix (Fin 7) (Fin 7) ℝ :=
  (4 : ℝ) • (1 : Matrix (Fin 7) (Fin 7) ℝ) +
    ∑ C ∈ s, (4 : ℝ) • (replicateCol Unit (classInd C) * replicateRow Unit (classInd C))

theorem mat_sum_apply {β : Type*} (s : Finset β) (f : β → Matrix (Fin 7) (Fin 7) ℝ)
    (i j : Fin 7) : (∑ b ∈ s, f b) i j = ∑ b ∈ s, f b i j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih => simp [Finset.sum_insert hb, Matrix.add_apply, ih]

theorem classGram_apply (s : Finset (Finset (Fin 7))) (i j : Fin 7) :
    classGram s i j = (if i = j then (4 : ℝ) else 0) + ∑ C ∈ s, 4 * (classInd C i * classInd C j) := by
  simp only [classGram, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    mat_sum_apply, mul_apply, replicateCol_apply, replicateRow_apply, Fintype.univ_punit,
    Finset.sum_singleton]
  congr 1
  split <;> norm_num

theorem classGram_mulVec_ind (classes s : Finset (Finset (Fin 7)))
    (classes_disj : ∀ C₁ ∈ classes, ∀ C₂ ∈ classes, C₁ ≠ C₂ → Disjoint C₁ C₂)
    (hs : s ⊆ classes) (C : Finset (Fin 7)) (hC : C ∈ classes) (hCs : C ∉ s) :
    classGram s *ᵥ classInd C = (4 : ℝ) • classInd C := by
  ext x
  simp only [classGram, add_mulVec, smul_mulVec, one_mulVec, sum_mulVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_apply, col_mul_row_mulVec]
  have hsum0 : ∑ C' ∈ s, 4 * (classInd C' x * (classInd C' ⬝ᵥ classInd C)) = 0 := by
    apply Finset.sum_eq_zero
    intro C' hC'
    have hne : C' ≠ C := fun h => hCs (h ▸ hC')
    rw [classInd_dot_disjoint (classes_disj C' (hs hC') C hC hne)]
    ring
  rw [hsum0, add_zero]

theorem classGram_det (classes : Finset (Finset (Fin 7)))
    (classes_disj : ∀ C₁ ∈ classes, ∀ C₂ ∈ classes, C₁ ≠ C₂ → Disjoint C₁ C₂)
    (s : Finset (Finset (Fin 7))) (hs : s ⊆ classes) :
    0 < (classGram s).det ∧ (classGram s).det = (4 : ℝ)^7 * ∏ C ∈ s, ((C.card : ℝ) + 1) := by
  induction s using Finset.induction_on with
  | empty =>
    have hP0 : classGram ∅ = (4 : ℝ) • (1 : Matrix (Fin 7) (Fin 7) ℝ) := by simp [classGram]
    rw [hP0, det_smul, det_one, Finset.prod_empty]
    norm_num
  | @insert C s hCs ih =>
    obtain ⟨hpos, hdet⟩ := ih (Finset.Subset.trans (Finset.subset_insert C s) hs)
    have hC : C ∈ classes := hs (Finset.mem_insert_self C s)
    have hmul := classGram_mulVec_ind classes s classes_disj
      (Finset.Subset.trans (Finset.subset_insert C s) hs) C hC hCs
    have hunit : IsUnit (classGram s).det := isUnit_iff_ne_zero.mpr hpos.ne'
    have hinv_mulVec : (classGram s)⁻¹ *ᵥ classInd C = ((4 : ℝ)⁻¹) • classInd C := by
      have h1 : (classGram s)⁻¹ *ᵥ (classGram s *ᵥ classInd C) =
          (classGram s)⁻¹ *ᵥ ((4 : ℝ) • classInd C) := congrArg ((classGram s)⁻¹ *ᵥ ·) hmul
      rw [mulVec_mulVec, nonsing_inv_mul _ hunit, one_mulVec, mulVec_smul] at h1
      have h2 := congrArg ((4 : ℝ)⁻¹ • ·) h1
      simpa [smul_smul] using h2.symm
    have hPins : classGram (insert C s) =
        classGram s + replicateCol Unit ((4 : ℝ) • classInd C) * replicateRow Unit (classInd C) := by
      dsimp only [classGram]
      rw [Finset.sum_insert hCs]
      have hcol : (4 : ℝ) • (replicateCol Unit (classInd C) * replicateRow Unit (classInd C)) =
          replicateCol Unit ((4 : ℝ) • classInd C) * replicateRow Unit (classInd C) := by
        ext i j; simp [mul_apply]; ring
      rw [hcol]
      abel
    rw [hPins, det_add_replicateCol_mul_replicateRow hunit ((4 : ℝ) • classInd C) (classInd C)]
    have hfac : ((1 : Matrix Unit Unit ℝ) + replicateRow Unit (classInd C) * (classGram s)⁻¹ *
        replicateCol Unit ((4 : ℝ) • classInd C)).det = (C.card : ℝ) + 1 := by
      rw [det_unique]
      change (1 : Matrix Unit Unit ℝ) default default +
        (replicateRow Unit (classInd C) * (classGram s)⁻¹ *
          replicateCol Unit ((4 : ℝ) • classInd C)) default default = (C.card : ℝ) + 1
      rw [Matrix.one_apply_eq, row_mul_mat_mul_col_apply]
      have h1 : ((classGram s)⁻¹ *ᵥ ((4 : ℝ) • classInd C)) = classInd C := by
        rw [mulVec_smul, hinv_mulVec, smul_smul]
        norm_num
      rw [h1, classInd_dot_self]
      ring
    rw [hfac, hdet, Finset.prod_insert hCs]
    have hCcard : 0 < (C.card : ℝ) + 1 := by positivity
    have hprod_pos : 0 < (4 : ℝ) ^ 7 * ∏ C ∈ s, ((C.card : ℝ) + 1) := by
      exact mul_pos (by norm_num) (Finset.prod_pos fun _ _ => by positivity)
    exact ⟨by nlinarith, by ring⟩

private theorem frac_one_helper (c : ℝ) (hc : 0 < c) :
    4 * (1 / (4 * c + 4)) + 4 * c * (1 / (4 * c + 4)) = 1 := by
  have hne : 4 * c + 4 ≠ 0 := by linarith
  field_simp
  ring

theorem no_p3_det_bound (G : Matrix (Fin 7) (Fin 7) ℝ)
    (sym : ∀ u v, G v u = G u v) (diag : ∀ u, G u u = 7)
    (off : ∀ u v, u ≠ v → G u v = -1 ∨ G u v = 3)
    (nop3 : ¬ ∃ i j k : Fin 7, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ G i j = 3 ∧ G j k = 3 ∧ G i k = -1) :
    G.det < 409600 := by
  let R (i j : Fin 7) : Prop := i = j ∨ G i j = 3
  have R_refl (i : Fin 7) : R i i := Or.inl rfl
  have R_symm {i j : Fin 7} (h : R i j) : R j i := by
    rcases h with rfl | h
    · exact Or.inl rfl
    · exact Or.inr ((sym i j).trans h)
  have R_trans {i j k : Fin 7} (hij : R i j) (hjk : R j k) : R i k := by
    by_cases eik : i = k
    · exact Or.inl eik
    by_cases eij : i = j
    · exact eij ▸ hjk
    by_cases ejk : j = k
    · exact ejk ▸ hij
    rcases hij with rfl | gij
    · exact absurd rfl eij
    rcases hjk with rfl | gjk
    · exact absurd rfl ejk
    rcases off i k eik with gik | gik
    · exact False.elim (nop3 ⟨i, j, k, eij, ejk, eik, gij, gjk, gik⟩)
    · exact Or.inr gik
  let classOf (i : Fin 7) : Finset (Fin 7) := Finset.univ.filter (fun j => R i j)
  let classes : Finset (Finset (Fin 7)) := Finset.univ.image classOf
  have mem_classOf {i j : Fin 7} : j ∈ classOf i ↔ R i j := by simp [classOf]
  have classOf_self (i : Fin 7) : i ∈ classOf i := mem_classOf.mpr (R_refl i)
  have classOf_eq_of_mem {i j : Fin 7} (h : j ∈ classOf i) : classOf j = classOf i := by
    have hij := mem_classOf.mp h
    ext k
    simp only [mem_classOf]
    exact ⟨fun hjk => R_trans hij hjk, fun hik => R_trans (R_symm hij) hik⟩
  have classes_disj : ∀ C₁ ∈ classes, ∀ C₂ ∈ classes, C₁ ≠ C₂ → Disjoint C₁ C₂ := by
    intro C₁ hC₁ C₂ hC₂ hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hC₁ hC₂
    obtain ⟨i, _, rfl⟩ := hC₁
    obtain ⟨j, _, rfl⟩ := hC₂
    apply hne
    rw [← classOf_eq_of_mem hx1, classOf_eq_of_mem hx2]
  have classes_nonempty : ∀ C ∈ classes, 1 ≤ C.card := by
    intro C hC
    rw [Finset.mem_image] at hC
    obtain ⟨i, _, rfl⟩ := hC
    exact Finset.card_pos.mpr ⟨i, classOf_self i⟩
  have classes_sum : ∑ C ∈ classes, C.card = 7 := by
    have huniv : classes.biUnion id = Finset.univ := by
      ext i
      simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
      exact ⟨classOf i, Finset.mem_image_of_mem classOf (Finset.mem_univ i), classOf_self i⟩
    have hc := Finset.card_biUnion (fun C₁ hC₁ C₂ hC₂ hne => classes_disj C₁ hC₁ C₂ hC₂ hne)
    change (classes.biUnion id).card = ∑ C ∈ classes, C.card at hc
    rw [huniv, Finset.card_univ, Fintype.card_fin] at hc
    exact hc.symm
  obtain ⟨hM0_pos, hM0_det⟩ := classGram_det classes classes_disj classes Finset.Subset.rfl
  set M₀ := classGram classes
  have hM0_unit : IsUnit M₀.det := isUnit_iff_ne_zero.mpr hM0_pos.ne'
  let w : Fin 7 → ℝ := fun i => 1 / (4 * ((classOf i).card : ℝ) + 4)
  have hM0_w : M₀ *ᵥ w = fun _ => 1 := by
    ext i
    simp only [M₀, classGram, add_mulVec, smul_mulVec, one_mulVec, sum_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_apply, col_mul_row_mulVec]
    have hsumC : ∑ C ∈ classes, 4 * (classInd C i * (classInd C ⬝ᵥ w)) =
        4 * ((classOf i).card : ℝ) * w i := by
      rw [Finset.sum_eq_single (classOf i)]
      · have hdot : classInd (classOf i) ⬝ᵥ w = ((classOf i).card : ℝ) * w i := by
          simp only [dotProduct, classInd]
          have hterm : ∀ j : Fin 7, (if j ∈ classOf i then (1 : ℝ) else 0) * w j =
              if j ∈ classOf i then w i else 0 := by
            intro j
            by_cases hj : j ∈ classOf i
            · simp [hj, w, classOf_eq_of_mem hj]
            · simp [hj]
          simp_rw [hterm]
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        have hind1 : classInd (classOf i) i = 1 := if_pos (classOf_self i)
        rw [hind1, hdot]
        ring
      · intro C hC hne
        have hni : i ∉ C := fun hi => by
          rw [Finset.mem_image] at hC
          obtain ⟨j, _, rfl⟩ := hC
          exact hne (classOf_eq_of_mem hi).symm
        have hind0 : classInd C i = 0 := if_neg hni
        rw [hind0]
        ring
      · intro h
        exact False.elim (h (Finset.mem_image_of_mem classOf (Finset.mem_univ i)))
    rw [hsumC]
    have hc_pos : (0 : ℝ) < (classOf i).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨i, classOf_self i⟩
    exact frac_one_helper ((classOf i).card : ℝ) hc_pos
  have hM0_inv_one : M₀⁻¹ *ᵥ (fun _ => 1) = w := by
    have h1 := congrArg (M₀⁻¹ *ᵥ ·) hM0_w
    rw [mulVec_mulVec, nonsing_inv_mul _ hM0_unit, one_mulVec] at h1
    exact h1.symm
  have hG_split : G = M₀ + replicateCol Unit (fun _ => (-1 : ℝ)) * replicateRow Unit (fun _ => (1 : ℝ)) := by
    ext i j
    rw [Matrix.add_apply, show M₀ = classGram classes from rfl, classGram_apply]
    simp only [mul_apply, replicateCol_apply, replicateRow_apply, Fintype.univ_punit,
      Finset.sum_singleton]
    have hsum_ind : ∑ C ∈ classes, 4 * (classInd C i * classInd C j) = if R i j then (4 : ℝ) else 0 := by
      by_cases hij : R i j
      · have hj : j ∈ classOf i := mem_classOf.mpr hij
        rw [if_pos hij, Finset.sum_eq_single (classOf i)]
        · have hi1 : classInd (classOf i) i = 1 := if_pos (classOf_self i)
          have hj1 : classInd (classOf i) j = 1 := if_pos hj
          rw [hi1, hj1]; norm_num
        · intro C hC hne
          have hni : i ∉ C := fun hi => by
            rw [Finset.mem_image] at hC
            obtain ⟨k, _, rfl⟩ := hC
            exact hne (classOf_eq_of_mem hi).symm
          have hi0 : classInd C i = 0 := if_neg hni
          rw [hi0]; norm_num
        · intro h
          exact False.elim (h (Finset.mem_image_of_mem classOf (Finset.mem_univ i)))
      · rw [if_neg hij]
        apply Finset.sum_eq_zero
        intro C hC
        by_cases hi : i ∈ C
        · rw [Finset.mem_image] at hC
          obtain ⟨k, _, rfl⟩ := hC
          have hCe : classOf k = classOf i := (classOf_eq_of_mem hi).symm
          have hnj : j ∉ classOf k := by rw [hCe]; simpa [mem_classOf] using hij
          have hj0 : classInd (classOf k) j = 0 := if_neg hnj
          rw [hj0]; norm_num
        · have hi0 : classInd C i = 0 := if_neg hi
          rw [hi0]; norm_num
    rw [hsum_ind]
    by_cases eij : i = j
    · subst eij
      simp [diag i, R_refl i]
      norm_num
    · simp only [eij, ↓reduceIte, zero_add]
      rcases off i j eij with gij | gij
      · have hnR : ¬ R i j := by
          intro h
          rcases h with rfl | h3
          · exact eij rfl
          · linarith
        simp [hnR, gij]
      · have hR : R i j := Or.inr gij
        simp [hR, gij]
        norm_num
  rw [hG_split, det_add_replicateCol_mul_replicateRow hM0_unit _ _]
  have h1 : ((1 : Matrix Unit Unit ℝ) + replicateRow Unit (fun _ : Fin 7 => (1 : ℝ)) * M₀⁻¹ *
      replicateCol Unit (fun _ : Fin 7 => (-1 : ℝ))).det = 1 - ∑ i : Fin 7, w i := by
    rw [det_unique]
    change (1 : Matrix Unit Unit ℝ) default default +
      (replicateRow Unit (fun _ : Fin 7 => (1 : ℝ)) * M₀⁻¹ *
        replicateCol Unit (fun _ : Fin 7 => (-1 : ℝ))) default default = 1 - ∑ i : Fin 7, w i
    rw [Matrix.one_apply_eq, row_mul_mat_mul_col_apply]
    have hneg : M₀⁻¹ *ᵥ (fun _ => (-1 : ℝ)) = -w := by
      rw [show (fun _ : Fin 7 => (-1 : ℝ)) = (-1 : ℝ) • (fun _ => (1 : ℝ)) by ext; simp]
      rw [mulVec_smul, hM0_inv_one]
      ext; simp
    rw [hneg]
    simp [dotProduct, Finset.sum_neg_distrib, sub_eq_add_neg]
  rw [h1, hM0_det]
  have hsum_w : ∑ i : Fin 7, w i = ∑ C ∈ classes, (C.card : ℝ) / (4 * ((C.card : ℝ) + 1)) := by
    have huniv : classes.biUnion id = Finset.univ := by
      ext i
      simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
      exact ⟨classOf i, Finset.mem_image_of_mem classOf (Finset.mem_univ i), classOf_self i⟩
    rw [← huniv]
    change ∑ i ∈ classes.biUnion (fun C => C), w i = _
    rw [Finset.sum_biUnion (fun C₁ hC₁ C₂ hC₂ hne => classes_disj C₁ hC₁ C₂ hC₂ hne)]
    apply Finset.sum_congr rfl
    intro C hC
    rw [Finset.mem_image] at hC
    obtain ⟨k, _, rfl⟩ := hC
    have hterm : ∀ i ∈ classOf k, w i = 1 / (4 * ((classOf k).card : ℝ) + 4) := by
      intro i hi
      simp [w, classOf_eq_of_mem hi]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hsum_w]
  let L : List ℕ := (classes.val.map Finset.card).sort (· ≥ ·)
  have hL_sorted : L.Pairwise (· ≥ ·) := Multiset.pairwise_sort (classes.val.map Finset.card) (· ≥ ·)
  have hL_pos : ∀ x ∈ L, 1 ≤ x := by
    intro x hx
    rw [Multiset.mem_sort, Multiset.mem_map] at hx
    obtain ⟨C, hC, rfl⟩ := hx
    exact classes_nonempty C hC
  have hL_sum : L.sum = 7 := by
    rw [← Multiset.sum_coe]
    rw [Multiset.sort_eq]
    exact classes_sum
  have hprod_eq : ∏ C ∈ classes, ((C.card : ℝ) + 1) = (L.map (fun x : ℕ => (x : ℝ) + 1)).prod := by
    have h1 : (∏ C ∈ classes, ((C.card : ℝ) + 1)) = ((classes.val.map (fun C => (C.card : ℝ) + 1))).prod := rfl
    have h2 : (L.map (fun x : ℕ => (x : ℝ) + 1)).prod =
        ((Multiset.ofList L).map (fun x : ℕ => (x : ℝ) + 1)).prod := by
      rw [← Multiset.prod_coe, ← Multiset.map_coe]
    have hm : (Multiset.ofList L) = classes.val.map Finset.card := Multiset.sort_eq _ _
    rw [h1, h2, hm, Multiset.map_map]
    rfl
  have hsum_eq : ∑ C ∈ classes, (C.card : ℝ) / (4 * ((C.card : ℝ) + 1)) =
      (L.map (fun x : ℕ => (x : ℝ) / (4 * ((x : ℝ) + 1)))).sum := by
    have h1 : (∑ C ∈ classes, (C.card : ℝ) / (4 * ((C.card : ℝ) + 1))) =
        ((classes.val.map (fun C => (C.card : ℝ) / (4 * ((C.card : ℝ) + 1))))).sum := rfl
    have h2 : (L.map (fun x : ℕ => (x : ℝ) / (4 * ((x : ℝ) + 1)))).sum =
        ((Multiset.ofList L).map (fun x : ℕ => (x : ℝ) / (4 * ((x : ℝ) + 1)))).sum := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe]
    have hm : (Multiset.ofList L) = classes.val.map Finset.card := Multiset.sort_eq _ _
    rw [h1, h2, hm, Multiset.map_map]
    rfl
  rw [hprod_eq, hsum_eq]
  exact list_partition_bound L hL_sorted hL_pos hL_sum

end ClassGram

theorem all_binary_seven_le_576 (N : Matrix (Fin 7) (Fin 7) ℤ)
    (hN : ∀ i j, N i j = 1 ∨ N i j = -1) : N.det ≤ 576 := by
  by_contra hlt
  have hgt : 576 < N.det := lt_of_not_ge hlt
  have hdvd := binary_dvd_64 N hN
  have hge640 : 640 ≤ N.det := by
    obtain ⟨k, hk⟩ := hdvd
    omega
  let s : Fin 7 → ℤ := fun i => ∏ j : Fin 7, N i j
  have hs : ∀ i, s i = 1 ∨ s i = -1 := fun i => (seven_signs (N i) (hN i)).1
  let N' : Matrix (Fin 7) (Fin 7) ℤ := diagonal s * N
  have hN'_bin : ∀ i j, N' i j = 1 ∨ N' i j = -1 := by
    intro i j
    simp only [N', diagonal_mul]
    rcases hs i with a | a <;> rcases hN i j with b | b <;> simp [a, b]
  have hN'_prod : ∀ i, ∏ j : Fin 7, N' i j = 1 := by
    intro i
    simp only [N', diagonal_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    change (s i) ^ 7 * s i = 1
    rcases hs i with a | a <;> simp [a]
  have hN'_det_sq : (409600 : ℝ) ≤ ((N'.det : ℝ))^2 := by
    have hsdet : (diagonal s).det = 1 ∨ (diagonal s).det = -1 := by
      rw [det_diagonal]
      exact (seven_signs s hs).1
    have hsq : N'.det ^ 2 = N.det ^ 2 := by
      rw [show N' = diagonal s * N from rfl, det_mul]
      rcases hsdet with h1 | h1 <;> rw [h1] <;> ring
    have h640 : (640 : ℝ) ≤ (N.det : ℝ) := by exact_mod_cast hge640
    have hsq_real : (409600 : ℝ) ≤ (N.det : ℝ)^2 := by nlinarith
    have hsq' : ((N'.det : ℝ))^2 = (N.det : ℝ)^2 := by exact_mod_cast hsq
    linarith
  let A : Matrix (Fin 7) (Fin 7) ℝ := N'.map (Int.cast : ℤ → ℝ)
  let G : Matrix (Fin 7) (Fin 7) ℝ := A * Aᴴ
  have hG_det : G.det = (N'.det : ℝ)^2 := by
    have hAdet : A.det = (N'.det : ℝ) := by
      rw [show A = (Int.castRingHom ℝ).mapMatrix N' from rfl, ← RingHom.map_det]
      rfl
    rw [show G = A * Aᴴ from rfl, det_mul, det_conjTranspose, hAdet, star_trivial, sq]
  have hG_pos : (409600 : ℝ) ≤ G.det := by linarith
  have hG_pd : G.PosDef := by
    rw [(posSemidef_self_mul_conjTranspose A).posDef_iff_det_ne_zero]
    linarith
  have hG_sym : ∀ u v, G v u = G u v := fun u v =>
    (congrFun (congrFun hG_pd.isHermitian.eq v) u).symm
  have hG_diag : ∀ u, G u u = 7 := by
    intro u
    simp only [G, mul_apply, conjTranspose_apply, star_trivial, A, Matrix.map_apply]
    have hsq : ∀ v : Fin 7, (N' u v : ℝ) * (N' u v : ℝ) = 1 := by
      intro v
      rcases hN'_bin u v with h | h <;> rw [h] <;> norm_num
    simp [hsq]
  have hG_off_all : ∀ u v, G u v ∈ ({-5, -1, 3, 7} : Set ℝ) := by
    intro u v
    let f : Fin 7 → ℤ := fun k => N' u k * N' v k
    have hf : ∀ k, f k = 1 ∨ f k = -1 := by
      intro k
      rcases hN'_bin u k with a | a <;> rcases hN'_bin v k with b | b <;> simp [f, a, b]
    have hprod : ∏ k, f k = 1 := by
      simp only [f, Finset.prod_mul_distrib, hN'_prod u, hN'_prod v, one_mul]
    have hmem := (seven_signs f hf).2 hprod
    have hsum : G u v = ((∑ k, f k : ℤ) : ℝ) := by
      simp only [G, mul_apply, conjTranspose_apply, star_trivial, A, Matrix.map_apply, f, Int.cast_sum,
        Int.cast_mul]
    rw [hsum]
    rcases hmem with h | h | h | h <;> rw [h] <;> simp
  have hG_off : ∀ u v, u ≠ v → G u v = -1 ∨ G u v = 3 := by
    intro u v huv
    have hmem := hG_off_all u v
    by_contra hneither
    push Not at hneither
    have hbad : G u v = -5 ∨ G u v = 7 := by
      rcases hmem with h | h | h | h
      · exact Or.inl h
      · exact False.elim (hneither.1 h)
      · exact False.elim (hneither.2 h)
      · exact Or.inr h
    obtain ⟨e, he0, he1⟩ := equiv_pair huv
    let Ge := G.submatrix e e
    have hGe_pd : Ge.PosDef := hG_pd.submatrix e.injective
    have hGe_det : Ge.det = G.det := det_submatrix_equiv_self e G
    have hschur := (schur_det_bounds hGe_pd).1
    obtain ⟨S, hS_psd, hS_tr, hGe_eq⟩ := hschur
    have hD_tr : Ge.toBlocks₂₂.trace = 35 := by
      change ∑ i : Fin 5, G (e (.inr i)) (e (.inr i)) = 35
      trans (∑ _ : Fin 5, (7 : ℝ))
      · refine Finset.sum_congr rfl fun x _ => hG_diag (e (.inr x))
      · norm_num
    have hS_det : S.det ≤ 16807 := by
      have := trace_psd_det_le (n := 5) (by decide) hS_psd (c := 35) (by linarith)
      norm_num at this
      exact this
    have hC_det : Ge.toBlocks₁₁.det ≤ 24 := by
      rw [det_fin_two]
      have hc00 : Ge.toBlocks₁₁ 0 0 = 7 := by simp [Ge, toBlocks₁₁, hG_diag]
      have hc11 : Ge.toBlocks₁₁ 1 1 = 7 := by simp [Ge, toBlocks₁₁, hG_diag]
      have hc01 : Ge.toBlocks₁₁ 0 1 = G u v := by simp [Ge, toBlocks₁₁, he0, he1]
      have hc10 : Ge.toBlocks₁₁ 1 0 = G u v := by simp [Ge, toBlocks₁₁, he0, he1, hG_sym]
      rw [hc00, hc11, hc01, hc10]
      rcases hbad with hbad1 | hbad1 <;> rw [hbad1] <;> norm_num
    have hC_pos : 0 < Ge.toBlocks₁₁.det := (hGe_pd.submatrix Sum.inl_injective).det_pos
    have hmul : G.det ≤ 24 * 16807 := by
      rw [← hGe_det, hGe_eq]
      calc Ge.toBlocks₁₁.det * S.det ≤ Ge.toBlocks₁₁.det * 16807 :=
            mul_le_mul_of_nonneg_left hS_det (le_of_lt hC_pos)
        _ ≤ 24 * 16807 := mul_le_mul_of_nonneg_right hC_det (by positivity)
    linarith
  have h_nop3 : ¬ ∃ i j k : Fin 7, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ G i j = 3 ∧ G j k = 3 ∧ G i k = -1 := by
    rintro ⟨i, j, k, hij, hjk, hik, gij, gjk, gik⟩
    obtain ⟨e, he0, he1, he2⟩ := equiv_triple hij hjk hik
    let Ge := G.submatrix e e
    have hGe_pd : Ge.PosDef := hG_pd.submatrix e.injective
    have hGe_det : Ge.det = G.det := det_submatrix_equiv_self e G
    have hle := (schur_det_bounds hGe_pd).2
    have hC_det : Ge.toBlocks₁₁.det = 192 := by
      rw [det_fin_three]
      simp [Ge, toBlocks₁₁, hG_diag, he0, he1, he2, gij, gjk, gik,
        hG_sym i j, hG_sym j k, hG_sym i k]
      norm_num
    have hD_det : Ge.toBlocks₂₂.det ≤ 2048 := by
      apply det_four_le_2048
      · intro u v; simp [Ge, toBlocks₂₂, hG_sym]
      · intro u; simp [Ge, toBlocks₂₂, hG_diag]
      · intro u v huv
        apply hG_off _ _ (fun h => huv (Sum.inr.inj (e.injective h)))
    have hbound : G.det ≤ 192 * 2048 := by
      rw [← hGe_det]
      calc Ge.det ≤ Ge.toBlocks₁₁.det * Ge.toBlocks₂₂.det := hle
        _ = 192 * Ge.toBlocks₂₂.det := by rw [hC_det]
        _ ≤ 192 * 2048 := mul_le_mul_of_nonneg_left hD_det (by norm_num)
    linarith
  have hlt_409600 := no_p3_det_bound G hG_sym hG_diag hG_off h_nop3
  linarith

theorem main : OMA.R_oeis_a034918_R1_H3_R1.H1 := by
  intro A _ hA _ _ _
  obtain ⟨N, hN_bin, hN_det⟩ := binary_completion (A.submatrix Fin.rev id) (fun i j => hA i.rev j)
  exact hN_det.trans (all_binary_seven_le_576 N hN_bin)

end A034918H1

theorem OMA.solution : OMA.R_oeis_a034918_R1_H3_R1.H1 := A034918H1.main
