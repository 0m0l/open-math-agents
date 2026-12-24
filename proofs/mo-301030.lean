import OMAStatements.S_mo_301030

open OMA.S_mo_301030
open Polynomial

namespace OMA.P_mo_301030

noncomputable def shiftX {K : Type*} [Semiring K] (p : K[X]) (k : ℕ) : K[X] :=
  ∑ m ∈ Finset.range (p.natDegree + 1 - k), C (p.coeff (m + k)) * X ^ m

lemma coeff_shiftX {K : Type*} [Semiring K] (p : K[X]) (k m : ℕ) :
    (shiftX p k).coeff m = p.coeff (m + k) := by
  simp only [shiftX, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]

lemma X_pow_mul_shiftX {K : Type*} [Semiring K] (p : K[X]) (k : ℕ)
    (hp : ∀ m < k, p.coeff m = 0) :
    X ^ k * shiftX p k = p := by
  ext n
  rw [coeff_X_pow_mul']
  split_ifs with h
  · rw [coeff_shiftX, Nat.sub_add_cancel h]
  · exact (hp n (by omega)).symm

@[simp]
lemma eval_zero_shiftX {K : Type*} [Semiring K] (p : K[X]) (k : ℕ) :
    (shiftX p k).eval 0 = p.coeff k := by
  rw [← coeff_zero_eq_eval_zero, coeff_shiftX, zero_add]

lemma coeff_tangentCone {K : Type*} [Semiring K] (F : (K[X])[X]) (r i : ℕ) :
    (tangentCone F r).coeff i = if i ≤ r then (F.coeff i).coeff (r - i) else 0 := by
  simp only [tangentCone, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range]
  split_ifs with h₁ h₂ h₂
  · rfl
  · omega
  · omega
  · rfl

lemma natDegree_tangentCone {K : Type*} [Semiring K] (F : (K[X])[X]) (r : ℕ)
    (hr : (F.coeff r).coeff 0 ≠ 0) :
    (tangentCone F r).natDegree = r := by
  apply le_antisymm
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
    rw [coeff_tangentCone, if_neg (by omega)]
  · refine le_natDegree_of_ne_zero ?_
    rw [coeff_tangentCone, if_pos le_rfl, Nat.sub_self]
    exact hr

lemma coeff_sliceTail {K : Type*} [Semiring K] (F : (K[X])[X]) (d r k : ℕ) :
    (sliceTail F d r).coeff k = if k ≤ d - r then (F.coeff (r + k)).coeff 0 else 0 := by
  simp only [sliceTail, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range]
  split_ifs with h₁ h₂ h₂
  · rfl
  · omega
  · omega
  · rfl

lemma natDegree_sliceTail {K : Type*} [Semiring K] (F : (K[X])[X]) (d r : ℕ)
    (hrd : r ≤ d) (hd : (F.coeff d).coeff 0 ≠ 0) :
    (sliceTail F d r).natDegree = d - r := by
  apply le_antisymm
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
    rw [coeff_sliceTail, if_neg (by omega)]
  · refine le_natDegree_of_ne_zero ?_
    rw [coeff_sliceTail, if_pos le_rfl, Nat.add_sub_cancel' hrd]
    exact hd

noncomputable def scaledEntry {K : Type*} [Semiring K] (P : (K[X])[X])
    (degP ordP ordOther i j : ℕ) : K[X] :=
  if j ≤ i ∧ i ≤ j + degP then
    let a := (ordP + ordOther) - i
    let b := ordOther - j
    if a ≤ b then P.coeff (i - j) * X ^ (b - a)
    else shiftX (P.coeff (i - j)) (a - b)
  else 0

lemma X_pow_mul_scaledEntry {K : Type*} [CommRing K] (P : (K[X])[X])
    (degP ordP ordOther i j : ℕ) (hP : VanishesBelowOrder P ordP) :
    X ^ ((ordP + ordOther) - i) * scaledEntry P degP ordP ordOther i j =
      (if i ∈ Set.Icc j (j + degP) then P.coeff (i - j) else 0) * X ^ (ordOther - j) := by
  simp only [scaledEntry, Set.mem_Icc]
  split_ifs with h1 h2
  · rw [mul_comm (X ^ _), mul_assoc, ← pow_add, Nat.sub_add_cancel h2]
  · have ha : ordOther - j ≤ (ordP + ordOther) - i := by omega
    have hshift : X ^ ((ordP + ordOther) - i - (ordOther - j)) *
        shiftX (P.coeff (i - j)) ((ordP + ordOther) - i - (ordOther - j)) = P.coeff (i - j) := by
      refine X_pow_mul_shiftX _ _ fun m hm ↦ hP (i - j) m (by omega)
    calc
      X ^ ((ordP + ordOther) - i) * shiftX (P.coeff (i - j)) ((ordP + ordOther) - i - (ordOther - j))
        = (X ^ (ordOther - j) * X ^ ((ordP + ordOther) - i - (ordOther - j))) *
            shiftX (P.coeff (i - j)) ((ordP + ordOther) - i - (ordOther - j)) := by
          rw [← pow_add, Nat.add_sub_cancel' ha]
      _ = X ^ (ordOther - j) * P.coeff (i - j) := by rw [mul_assoc, hshift]
      _ = P.coeff (i - j) * X ^ (ordOther - j) := mul_comm _ _
  · rw [mul_zero, zero_mul]

lemma eval_zero_scaledEntry_botLeft {K : Type*} [CommRing K] (P : (K[X])[X])
    (degP ordP ordOther i j : ℕ) (hi : ordP + ordOther ≤ i) (hj : j < ordOther) :
    (scaledEntry P degP ordP ordOther i j).eval 0 = 0 := by
  simp only [scaledEntry]
  split_ifs with h1 h2
  · have hpos : 0 < (ordOther - j) - ((ordP + ordOther) - i) := by omega
    simp [eval_mul, eval_pow, eval_X, zero_pow hpos.ne']
  · omega
  · simp

lemma eval_zero_scaledEntry_topLeft {K : Type*} [CommRing K] (P : (K[X])[X])
    (degP ordP ordOther i j : ℕ) (hord : ordP ≤ degP)
    (hi : i < ordP + ordOther) (hj : j < ordOther) :
    (scaledEntry P degP ordP ordOther i j).eval 0 =
      if i ∈ Set.Icc j (j + ordP) then (tangentCone P ordP).coeff (i - j) else 0 := by
  simp only [Set.mem_Icc]
  by_cases h : j ≤ i ∧ i ≤ j + ordP
  · rw [if_pos h, coeff_tangentCone, if_pos (by omega)]
    have h1 : j ≤ i ∧ i ≤ j + degP := by omega
    simp only [scaledEntry, if_pos h1]
    by_cases heq : i - j = ordP
    · have hle : (ordP + ordOther) - i ≤ ordOther - j := by omega
      have hsub : (ordOther - j) - ((ordP + ordOther) - i) = 0 := by omega
      rw [if_pos hle, hsub, pow_zero, mul_one, ← coeff_zero_eq_eval_zero, heq, Nat.sub_self]
    · have hlt : ¬ (ordP + ordOther) - i ≤ ordOther - j := by omega
      have hsub : (ordP + ordOther) - i - (ordOther - j) = ordP - (i - j) := by omega
      rw [if_neg hlt, eval_zero_shiftX, hsub]
  · rw [if_neg h]
    simp only [scaledEntry]
    split_ifs with h1 h2
    · have hpos : 0 < (ordOther - j) - ((ordP + ordOther) - i) := by omega
      simp [eval_mul, eval_pow, eval_X, zero_pow hpos.ne']
    · omega
    · simp

lemma eval_zero_scaledEntry_botRight {K : Type*} [CommRing K] (P : (K[X])[X])
    (degP ordP ordOther i' j' : ℕ) (hord : ordP ≤ degP) (hP : VanishesBelowOrder P ordP)
    (_hPdeg : P.natDegree ≤ degP) :
    (scaledEntry P degP ordP ordOther (ordP + ordOther + i') (ordOther + j')).eval 0 =
      if i' ∈ Set.Icc j' (j' + (degP - ordP)) then
        (sliceTail P degP ordP).coeff (i' - j')
      else 0 := by
  simp only [Set.mem_Icc]
  have ha : (ordP + ordOther) - (ordP + ordOther + i') = 0 := by omega
  have hb : ordOther - (ordOther + j') = 0 := by omega
  by_cases h : j' ≤ i' ∧ i' ≤ j' + (degP - ordP)
  · rw [if_pos h, coeff_sliceTail, if_pos (by omega)]
    have h1 : ordOther + j' ≤ ordP + ordOther + i' ∧
        ordP + ordOther + i' ≤ ordOther + j' + degP := by omega
    simp only [scaledEntry, if_pos h1, ha, hb, le_rfl, ↓reduceIte, Nat.sub_zero, pow_zero, mul_one,
      ← coeff_zero_eq_eval_zero]
    rw [show ordP + ordOther + i' - (ordOther + j') = ordP + (i' - j') by omega]
  · rw [if_neg h]
    simp only [scaledEntry]
    split_ifs with h1 h2
    · rw [ha, hb, Nat.sub_zero, pow_zero, mul_one, ← coeff_zero_eq_eval_zero]
      by_cases hlt : i' < j'
      · exact hP _ 0 (by omega)
      · have hgt : P.natDegree < ordP + ordOther + i' - (ordOther + j') := by omega
        rw [coeff_eq_zero_of_natDegree_lt hgt, coeff_zero]
    · omega
    · simp

lemma sum_sub_eq_sum_range {n a : ℕ} (ha : a ≤ n) :
    ∑ i : Fin n, (a - (i : ℕ)) = ∑ i ∈ Finset.range (a + 1), i := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ a - i) n]
  have hn : n = a + (n - a) := (Nat.add_sub_cancel' ha).symm
  rw [hn, Finset.sum_range_add]
  have hzero : ∑ x ∈ Finset.range (n - a), (a - (a + x)) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ Nat.sub_eq_zero_of_le (Nat.le_add_right a x)
  rw [hzero, add_zero]
  have h1 : ∑ x ∈ Finset.range a, (a - x) = ∑ x ∈ Finset.range a, (x + 1) := by
    rw [← Finset.sum_range_reflect (fun x ↦ x + 1) a]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.mem_range] at hx
    omega
  rw [h1, Finset.sum_range_succ']
  simp

lemma sum_range_add_id (r s : ℕ) :
    ∑ i ∈ Finset.range (r + s + 1), i =
      r * s + ∑ i ∈ Finset.range (r + 1), i + ∑ i ∈ Finset.range (s + 1), i := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show r + 1 + s + 1 = (r + s + 1) + 1 by omega, Finset.sum_range_succ, ih,
      Finset.sum_range_succ (n := r + 1)]
    ring

def blockPerm (d e r s : ℕ) (hrd : r ≤ d) (hse : s ≤ e) : Equiv.Perm (Fin (d + e)) where
  toFun j :=
    ⟨if j.1 < r then j.1
      else if j.1 < d then j.1 + s
      else if j.1 < d + s then j.1 - (d - r)
      else j.1, by have hj := j.isLt; split_ifs <;> omega⟩
  invFun j :=
    ⟨if j.1 < r then j.1
      else if j.1 < r + s then j.1 + (d - r)
      else if j.1 < d + s then j.1 - s
      else j.1, by have hj := j.isLt; split_ifs <;> omega⟩
  left_inv j := by ext; simp only; split_ifs <;> omega
  right_inv j := by ext; simp only; split_ifs <;> omega

lemma sign_blockPerm (d e r s : ℕ) (hrd : r ≤ d) (hse : s ≤ e) :
    ((Equiv.Perm.sign (blockPerm d e r s hrd hse) : ℤ)) = (-1 : ℤ) ^ (s * (d - r)) := by
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
  simp only [Units.coe_prod, apply_ite, Units.val_one, Units.val_neg, Int.reduceNeg]
  have hcond : ∀ i j : Fin (d + e), i < j →
      ((blockPerm d e r s hrd hse i < blockPerm d e r s hrd hse j) ↔
        ¬ (r ≤ i.1 ∧ i.1 < d ∧ d ≤ j.1 ∧ j.1 < d + s)) := by
    intro i j hij
    simp only [Fin.lt_def, blockPerm, Equiv.coe_fn_mk]
    split_ifs <;> omega
  have hinner : ∀ i : Fin (d + e),
      (∏ j ∈ Finset.Ioi i, if blockPerm d e r s hrd hse i < blockPerm d e r s hrd hse j
        then (1 : ℤ) else -1) =
      if r ≤ i.1 ∧ i.1 < d then (-1 : ℤ) ^ s else 1 := by
    intro i
    by_cases hi : r ≤ i.1 ∧ i.1 < d
    · rw [if_pos hi]
      have hsub : ∀ j ∈ Finset.Ioi i,
          (if blockPerm d e r s hrd hse i < blockPerm d e r s hrd hse j then (1 : ℤ) else -1) =
          if d ≤ j.1 ∧ j.1 < d + s then -1 else 1 := by
        intro j hj
        rw [Finset.mem_Ioi] at hj
        simp only [hcond i j hj, hi, true_and]
        split_ifs <;> rfl
      rw [Finset.prod_congr rfl hsub]
      have hfilter : (Finset.Ioi i).filter (fun j : Fin (d + e) ↦ d ≤ j.1 ∧ j.1 < d + s) =
          (Finset.Ico d (d + s)).attach.image (fun x ↦ ⟨x.1, by
            have hx := Finset.mem_Ico.mp x.2; omega⟩) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_Ioi, Finset.mem_image, Finset.mem_attach,
          true_and, Subtype.exists, Finset.mem_Ico, Fin.lt_def]
        constructor
        · rintro ⟨hij, hj1, hj2⟩
          exact ⟨j.1, ⟨hj1, hj2⟩, Fin.ext rfl⟩
        · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
          exact ⟨Fin.lt_def.mpr (by simp only; omega), hk1, hk2⟩
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hfilter,
        Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Nat.card_Ico, Nat.add_sub_cancel_left]
    · rw [if_neg hi]
      refine Finset.prod_eq_one fun j hj ↦ ?_
      rw [Finset.mem_Ioi] at hj
      rw [if_pos]
      rw [hcond i j hj]
      exact fun h ↦ hi ⟨h.1, h.2.1⟩
  rw [Finset.prod_congr rfl (fun i _ ↦ hinner i)]
  have hfilter2 : (Finset.univ : Finset (Fin (d + e))).filter (fun i ↦ r ≤ i.1 ∧ i.1 < d) =
      (Finset.Ico r d).attach.image (fun x ↦ ⟨x.1, by
        have hx := Finset.mem_Ico.mp x.2; omega⟩) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
      Subtype.exists, Finset.mem_Ico]
    constructor
    · rintro ⟨hi1, hi2⟩
      exact ⟨i.1, ⟨hi1, hi2⟩, Fin.ext rfl⟩
    · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
      exact ⟨hk1, hk2⟩
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hfilter2,
    Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Fin.val h)),
    Finset.card_attach, Nat.card_Ico, ← pow_mul, mul_comm]

lemma part1 {K : Type*} [CommRing K] (F G : (K[X])[X]) (d e r s : ℕ)
    (hrd : r ≤ d) (hse : s ≤ e) (hFd : F.natDegree ≤ d) (hGe : G.natDegree ≤ e)
    (hF : VanishesBelowOrder F r) (hG : VanishesBelowOrder G s) :
    ∃ Q : K[X],
      resultant F G d e = X ^ (r * s) * Q ∧
      Q.eval 0 = (-1 : K) ^ (s * (d - r)) *
        resultant (tangentCone F r) (tangentCone G s) r s *
        resultant (sliceTail F d r) (sliceTail G e s) (d - r) (e - s) := by
  let N : Matrix (Fin (d + e)) (Fin (d + e)) K[X] :=
    Matrix.of fun i j ↦ j.addCases
      (fun j₁ ↦ scaledEntry G e s r i.1 j₁.1)
      (fun j₂ ↦ scaledEntry F d r s i.1 j₂.1)
  refine ⟨N.det, ?_, ?_⟩
  · let rowPow : Fin (d + e) → ℕ := fun i ↦ (r + s) - i.1
    let colPow : Fin (d + e) → ℕ := fun j ↦ j.addCases (fun j₁ ↦ r - j₁.1) (fun j₂ ↦ s - j₂.1)
    let Drow : Matrix (Fin (d + e)) (Fin (d + e)) K[X] := Matrix.diagonal fun i ↦ X ^ rowPow i
    let Dcol : Matrix (Fin (d + e)) (Fin (d + e)) K[X] := Matrix.diagonal fun j ↦ X ^ colPow j
    have hmat : Drow * N = sylvester F G d e * Dcol := by
      refine Matrix.ext fun i j ↦ ?_
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
      induction j using Fin.addCases with
      | left j₁ =>
        simp only [N, Matrix.of_apply, Fin.addCases_left, sylvester, rowPow, colPow]
        rw [show r + s - i.1 = s + r - i.1 by omega]
        exact X_pow_mul_scaledEntry G e s r i.1 j₁.1 hG
      | right j₂ =>
        simp only [N, Matrix.of_apply, Fin.addCases_right, sylvester, rowPow, colPow]
        exact X_pow_mul_scaledEntry F d r s i.1 j₂.1 hF
    have hdet := congrArg Matrix.det hmat
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
      ← resultant] at hdet
    have hrow : (∏ i : Fin (d + e), (X : K[X]) ^ rowPow i) =
        X ^ (∑ i : Fin (d + e), rowPow i) := by
      rw [Finset.prod_pow_eq_pow_sum]
    have hcol : (∏ j : Fin (d + e), (X : K[X]) ^ colPow j) =
        X ^ (∑ j : Fin (d + e), colPow j) := by
      rw [Finset.prod_pow_eq_pow_sum]
    rw [hrow, hcol] at hdet
    have hsumRow : ∑ i : Fin (d + e), rowPow i = ∑ k ∈ Finset.range (r + s + 1), k :=
      sum_sub_eq_sum_range (by omega)
    have hsumCol : ∑ j : Fin (d + e), colPow j =
        (∑ k ∈ Finset.range (r + 1), k) + (∑ k ∈ Finset.range (s + 1), k) := by
      rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      simp only [colPow, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Fin.addCases_left, Fin.addCases_right]
      rw [sum_sub_eq_sum_range hrd, sum_sub_eq_sum_range hse]
    have hexp : ∑ i : Fin (d + e), rowPow i = r * s + ∑ j : Fin (d + e), colPow j := by
      rw [hsumRow, hsumCol, sum_range_add_id r s]
      ring
    rw [hexp, pow_add, mul_assoc] at hdet
    have hreg : IsRegular ((X : K[X]) ^ ∑ j : Fin (d + e), colPow j) :=
      (monic_X_pow _).isRegular
    exact (hreg.right (by dsimp only; rw [← hdet]; ring)).symm
  · let φ : K[X] →+* K := evalRingHom 0
    have hdet0 : N.det.eval 0 = (N.map φ).det := by
      change φ N.det = (φ.mapMatrix N).det
      exact RingHom.map_det φ N
    rw [hdet0]
    let eRow : Fin (d + e) ≃ Fin (r + s) ⊕ Fin ((d - r) + (e - s)) :=
      (finCongr (show d + e = (r + s) + ((d - r) + (e - s)) by omega)).trans
        finSumFinEquiv.symm
    let σ := blockPerm d e r s hrd hse
    let eCol : Fin (d + e) ≃ Fin (r + s) ⊕ Fin ((d - r) + (e - s)) := σ.trans eRow
    have hreidx : ((N.map φ).reindex eRow eCol).det =
        (-1 : K) ^ (s * (d - r)) * (N.map φ).det := by
      rw [Matrix.det_reindex]
      have heq : eCol.trans eRow.symm = σ := by
        ext x
        simp [eCol]
      rw [heq]
      have hsgn : (Equiv.Perm.sign σ : K) = (-1 : K) ^ (s * (d - r)) := by
        have hZ := sign_blockPerm d e r s hrd hse
        have hcast := congrArg (Int.cast (R := K)) hZ
        simpa using hcast
      rw [hsgn]
    have hblocks : (N.map φ).reindex eRow eCol =
        Matrix.fromBlocks
          (sylvester (tangentCone F r) (tangentCone G s) r s)
          (Matrix.of fun i j ↦ ((N.map φ).reindex eRow eCol) (Sum.inl i) (Sum.inr j))
          0
          (sylvester (sliceTail F d r) (sliceTail G e s) (d - r) (e - s)) := by
      ext (i | i) (j | j)
      · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply,
          Matrix.fromBlocks_apply₁₁]
        induction j using Fin.addCases with
        | left j₁ =>
          have hi_val : (eRow.symm (Sum.inl i)).1 = i.1 := by simp [eRow]
          have hj_val : eCol.symm (Sum.inl (j₁.castAdd s)) =
              Fin.castAdd e ⟨j₁.1, by omega⟩ := by
            ext
            have h1 : (eRow.symm (Sum.inl (j₁.castAdd s))).1 = j₁.1 := by simp [eRow]
            simp only [eCol, Equiv.symm_trans_apply, σ, blockPerm, Equiv.coe_fn_symm_mk, h1,
              Fin.val_castAdd]
            rw [if_pos j₁.isLt]
          rw [hj_val]
          simp only [N, Matrix.of_apply, Fin.addCases_left, φ, coe_evalRingHom, sylvester,
            Fin.addCases_left, hi_val]
          exact eval_zero_scaledEntry_topLeft G e s r i.1 j₁.1 hse (by omega) j₁.isLt
        | right j₂ =>
          have hi_val : (eRow.symm (Sum.inl i)).1 = i.1 := by simp [eRow]
          have hj_val : eCol.symm (Sum.inl (j₂.natAdd r)) =
              Fin.natAdd d ⟨j₂.1, by omega⟩ := by
            ext
            have h1 : (eRow.symm (Sum.inl (j₂.natAdd r))).1 = r + j₂.1 := by simp [eRow]
            simp only [eCol, Equiv.symm_trans_apply, σ, blockPerm, Equiv.coe_fn_symm_mk, h1,
              Fin.val_natAdd]
            rw [if_neg (by omega), if_pos (by omega)]
            omega
          rw [hj_val]
          simp only [N, Matrix.of_apply, Fin.addCases_right, φ, coe_evalRingHom, sylvester,
            Fin.addCases_right, hi_val]
          exact eval_zero_scaledEntry_topLeft F d r s i.1 j₂.1 hrd i.2 j₂.isLt
      · rfl
      · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        have hi_val : (eRow.symm (Sum.inr i)).1 = r + s + i.1 := by
          simp [eRow]
        induction j using Fin.addCases with
        | left j₁ =>
          have hj_val : eCol.symm (Sum.inl (j₁.castAdd s)) =
              Fin.castAdd e ⟨j₁.1, by omega⟩ := by
            ext
            have h1 : (eRow.symm (Sum.inl (j₁.castAdd s))).1 = j₁.1 := by simp [eRow]
            simp only [eCol, Equiv.symm_trans_apply, σ, blockPerm, Equiv.coe_fn_symm_mk, h1,
              Fin.val_castAdd]
            rw [if_pos j₁.isLt]
          rw [hj_val]
          simp only [N, Matrix.of_apply, Fin.addCases_left, φ, coe_evalRingHom]
          exact eval_zero_scaledEntry_botLeft G e s r _ j₁.1 (by omega) j₁.isLt
        | right j₂ =>
          have hj_val : eCol.symm (Sum.inl (j₂.natAdd r)) =
              Fin.natAdd d ⟨j₂.1, by omega⟩ := by
            ext
            have h1 : (eRow.symm (Sum.inl (j₂.natAdd r))).1 = r + j₂.1 := by simp [eRow]
            simp only [eCol, Equiv.symm_trans_apply, σ, blockPerm, Equiv.coe_fn_symm_mk, h1,
              Fin.val_natAdd]
            rw [if_neg (by omega), if_pos (by omega)]
            omega
          rw [hj_val]
          simp only [N, Matrix.of_apply, Fin.addCases_right, φ, coe_evalRingHom]
          exact eval_zero_scaledEntry_botLeft F d r s _ j₂.1 (by omega) j₂.isLt
      · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply,
          Matrix.fromBlocks_apply₂₂]
        have hi_val : (eRow.symm (Sum.inr i)).1 = r + s + i.1 := by
          simp [eRow]
        induction j using Fin.addCases with
        | left j₁ =>
          have hj_val : eCol.symm (Sum.inr (j₁.castAdd (e - s))) =
              Fin.castAdd e ⟨r + j₁.1, by omega⟩ := by
            ext
            have h1 : (eRow.symm (Sum.inr (j₁.castAdd (e - s)))).1 = r + s + j₁.1 := by
              simp [eRow]
            simp only [eCol, Equiv.symm_trans_apply, σ, blockPerm, Equiv.coe_fn_symm_mk, h1,
              Fin.val_castAdd]
            rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
            omega
          rw [hj_val]
          simp only [N, Matrix.of_apply, Fin.addCases_left, φ, coe_evalRingHom, sylvester, hi_val]
          rw [show r + s + i.1 = s + r + i.1 by omega]
          exact eval_zero_scaledEntry_botRight G e s r i.1 j₁.1 hse hG hGe
        | right j₂ =>
          have hj_val : eCol.symm (Sum.inr (j₂.natAdd (d - r))) =
              Fin.natAdd d ⟨s + j₂.1, by omega⟩ := by
            ext
            have h1 : (eRow.symm (Sum.inr (j₂.natAdd (d - r)))).1 = r + s + (d - r) + j₂.1 := by
              simp [eRow]; omega
            simp only [eCol, Equiv.symm_trans_apply, σ, blockPerm, Equiv.coe_fn_symm_mk, h1,
              Fin.val_natAdd]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
            omega
          rw [hj_val]
          simp only [N, Matrix.of_apply, Fin.addCases_right, φ, coe_evalRingHom, sylvester, hi_val]
          exact eval_zero_scaledEntry_botRight F d r s i.1 j₂.1 hrd hF hFd
    have hdetBlocks := congrArg Matrix.det hblocks
    rw [Matrix.det_fromBlocks_zero₂₁, ← resultant, ← resultant, hreidx] at hdetBlocks
    have hmul := congrArg (fun x : K ↦ (-1 : K) ^ (s * (d - r)) * x) hdetBlocks
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul] at hmul
    simpa [mul_assoc] using hmul

lemma part3 {K : Type*} [Field K] (F G : (K[X])[X]) (d e r s : ℕ)
    (hrd : r ≤ d) (hse : s ≤ e) (hFd : F.natDegree ≤ d) (hGe : G.natDegree ≤ e)
    (hF : VanishesBelowOrder F r) (hG : VanishesBelowOrder G s)
    (hd : (F.coeff d).coeff 0 ≠ 0) (he : (G.coeff e).coeff 0 ≠ 0)
    (hr : (F.coeff r).coeff 0 ≠ 0) (hs : (G.coeff s).coeff 0 ≠ 0)
    (hcop : IsCoprime (sliceTail F d r) (sliceTail G e s)) :
    ¬ (X ^ (r * s + 1) ∣ resultant F G) ↔
      IsCoprime (tangentCone F r) (tangentCone G s) := by
  have hdegF : F.natDegree = d := by
    refine le_antisymm hFd (le_natDegree_of_ne_zero fun h ↦ hd ?_)
    simp [h]
  have hdegG : G.natDegree = e := by
    refine le_antisymm hGe (le_natDegree_of_ne_zero fun h ↦ he ?_)
    simp [h]
  have hresFG : resultant F G = resultant F G d e := by
    rw [resultant, hdegF, hdegG]; rfl
  obtain ⟨Q, hQ, hQ0⟩ := part1 F G d e r s hrd hse hFd hGe hF hG
  have hdvd : X ^ (r * s + 1) ∣ resultant F G ↔ Q.eval 0 = 0 := by
    rw [hresFG, hQ, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero),
      X_dvd_iff, coeff_zero_eq_eval_zero]
  rw [hdvd, hQ0]
  have hdegFt : (tangentCone F r).natDegree = r := natDegree_tangentCone F r hr
  have hdegGt : (tangentCone G s).natDegree = s := natDegree_tangentCone G s hs
  have hdegFs : (sliceTail F d r).natDegree = d - r := natDegree_sliceTail F d r hrd hd
  have hdegGs : (sliceTail G e s).natDegree = e - s := natDegree_sliceTail G e s hse he
  have hFt0 : tangentCone F r ≠ 0 := by
    intro h
    have := congrArg (fun p : K[X] ↦ p.coeff r) h
    rw [coeff_tangentCone, if_pos le_rfl, Nat.sub_self, coeff_zero] at this
    exact hr this
  have hFs0 : sliceTail F d r ≠ 0 := by
    intro h
    have := congrArg (fun p : K[X] ↦ p.coeff (d - r)) h
    rw [coeff_sliceTail, if_pos le_rfl, Nat.add_sub_cancel' hrd, coeff_zero] at this
    exact hd this
  have hres_t : resultant (tangentCone F r) (tangentCone G s) r s =
      resultant (tangentCone F r) (tangentCone G s) := by
    rw [resultant, hdegFt, hdegGt]; rfl
  have hres_s : resultant (sliceTail F d r) (sliceTail G e s) (d - r) (e - s) =
      resultant (sliceTail F d r) (sliceTail G e s) := by
    rw [resultant, hdegFs, hdegGs]; rfl
  have hs_ne : resultant (sliceTail F d r) (sliceTail G e s) (d - r) (e - s) ≠ 0 := by
    rw [hres_s, ne_eq, resultant_eq_zero_iff]
    push Not
    exact fun _ ↦ hcop
  have hsgn_ne : (-1 : K) ^ (s * (d - r)) ≠ 0 := pow_ne_zero _ (by simp)
  rw [mul_eq_zero, mul_eq_zero, or_iff_left hs_ne, or_iff_right hsgn_ne, hres_t,
    resultant_eq_zero_iff]
  simp [hFt0]

end OMA.P_mo_301030

theorem OMA.solution : type_of% @OMA.S_mo_301030.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ F G d e r s hrd hse hFd hGe hF hG
    exact OMA.P_mo_301030.part1 F G d e r s hrd hse hFd hGe hF hG
  · intro K _ F G d e r s hrd hse hFd hGe hF hG
    obtain ⟨Q, hQ, _⟩ := OMA.P_mo_301030.part1 F G d e r s hrd hse hFd hGe hF hG
    exact ⟨Q, hQ⟩
  · intro K _ F G d e r s hrd hse hFd hGe hF hG hd he hr hs hcop
    exact OMA.P_mo_301030.part3 F G d e r s hrd hse hFd hGe hF hG hd he hr hs hcop
  · intro K _ _ F G d e r s hrd hse hFd hGe hF hG hd he hr hs hcop
    rw [OMA.P_mo_301030.part3 F G d e r s hrd hse hFd hGe hF hG hd he hr hs hcop,
      Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K (tangentCone F r) (tangentCone G s)]
    simp only [aeval_def, Algebra.algebraMap_self, eval₂_id]
  · intro K _ F G d e r s hr1 hrd hs1 hse hFd hGe hF hG hd he hr hs hcop
    have hdegF : F.natDegree = d := by
      refine le_antisymm hFd (le_natDegree_of_ne_zero fun h ↦ hd ?_)
      simp [h]
    have hdegG : G.natDegree = e := by
      refine le_antisymm hGe (le_natDegree_of_ne_zero fun h ↦ he ?_)
      simp [h]
    have hresFG : resultant F G = resultant F G d e := by
      rw [resultant, hdegF, hdegG]; rfl
    constructor
    · rintro ⟨hdvd1, hndvd2⟩
      obtain ⟨Q, hQ, _⟩ := OMA.P_mo_301030.part1 F G d e r s hrd hse hFd hGe hF hG
      have hrs_le : r * s ≤ 1 := by
        by_contra! hgt
        have hdvd2 : X ^ 2 ∣ resultant F G := by
          rw [hresFG, hQ]
          exact dvd_mul_of_dvd_left (pow_dvd_pow X (by omega)) Q
        exact hndvd2 hdvd2
      have hrs1 : r = 1 ∧ s = 1 := ⟨by nlinarith, by nlinarith⟩
      rcases hrs1 with ⟨rfl, rfl⟩
      refine ⟨rfl, rfl, ?_⟩
      rw [← OMA.P_mo_301030.part3 F G d e 1 1 hrd hse hFd hGe hF hG hd he hr hs hcop]
      simpa using hndvd2
    · rintro ⟨rfl, rfl, htc⟩
      constructor
      · obtain ⟨Q, hQ, _⟩ := OMA.P_mo_301030.part1 F G d e 1 1 hrd hse hFd hGe hF hG
        rw [hresFG, hQ, one_mul, pow_one]
        exact dvd_mul_right X Q
      · rw [OMA.P_mo_301030.part3 F G d e 1 1 hrd hse hFd hGe hF hG hd he hr hs hcop]
        exact htc
