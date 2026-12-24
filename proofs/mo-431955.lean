import OMAStatements.S_mo_431955
import Mathlib

namespace OMA.P_mo_431955

open OMA.S_mo_431955

private lemma card_upper (m : ℕ) :
    ((Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2)).card =
      m * (m - 1) / 2 := by
  have hsym : ((Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2)).card =
      ((Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.2 < p.1)).card := by
    apply Finset.card_bij (fun p _ => (p.2, p.1))
    · intro p hp; simpa using hp
    · intro p1 _ p2 _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp; exact ⟨(p.2, p.1), by simpa using hp, rfl⟩
  have hdiag : ((Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 = p.2)).card = m := by
    have : (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 = p.2) =
        Finset.univ.image (fun i : Fin m => (i, i)) := by
      ext ⟨a, b⟩; simp [eq_comm]
    rw [this, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h),
        Finset.card_univ, Fintype.card_fin]
  have hpart :
      ((Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2)).card +
      ((Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.2 < p.1)).card +
      ((Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 = p.2)).card = m * m := by
    have hdis1 : Disjoint
        ((Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2))
        ((Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.2 < p.1)) :=
      Finset.disjoint_left.mpr fun p h1 h2 => by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hdis2 : Disjoint
        (((Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2)) ∪
         ((Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.2 < p.1)))
        ((Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 = p.2)) :=
      Finset.disjoint_left.mpr fun p h1 h2 => by
        have he := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with hlt | hgt
        · have := (Finset.mem_filter.mp hlt).2; omega
        · have := (Finset.mem_filter.mp hgt).2; omega
    have huniv :
        ((Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2)) ∪
        ((Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.2 < p.1)) ∪
        ((Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 = p.2)) = Finset.univ := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    calc _ = ((((Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2)) ∪
               ((Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.2 < p.1))) ∪
               ((Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 = p.2))).card := by
            rw [Finset.card_union_of_disjoint hdis2, Finset.card_union_of_disjoint hdis1]
      _ = (Finset.univ : Finset (Fin m × Fin m)).card := by rw [huniv]
      _ = m * m := by simp
  rw [← hsym, hdiag] at hpart
  have hmul : m * (m - 1) = m * m - m := by
    cases m with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel_right]
  omega

private lemma finrank_sl_gen {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] :
    Module.finrank ℝ (LinearMap.ker (Matrix.traceLinearMap α ℝ ℝ)) =
      Fintype.card α ^ 2 - 1 := by
  have hsurj : Function.Surjective (Matrix.traceLinearMap α ℝ ℝ) := by
    intro r
    let a0 : α := Classical.arbitrary α
    refine ⟨Matrix.single a0 a0 r, ?_⟩
    simp [Matrix.traceLinearMap, Matrix.trace, Matrix.diag, Matrix.single]
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap α ℝ ℝ)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      Module.finrank_matrix, Module.finrank_self, mul_one, ← sq] at h
  omega

private lemma finrank_slSub (m : ℕ) (hm : 2 ≤ m) :
    Module.finrank ℝ (slSub m) = m ^ 2 - 1 := by
  haveI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have heq : slSub m = LinearMap.ker (Matrix.traceLinearMap (Fin m) ℝ ℝ) := by
    ext X; rfl
  rw [heq, finrank_sl_gen, Fintype.card_fin]

private lemma finrank_slBlock (r : ℕ) (hr : 1 ≤ r) :
    Module.finrank ℝ (slBlock r) = (2 * r) ^ 2 - 1 := by
  haveI : Nonempty (Fin r ⊕ Fin r) := ⟨Sum.inl ⟨0, by omega⟩⟩
  have heq : slBlock r = LinearMap.ker (Matrix.traceLinearMap (Fin r ⊕ Fin r) ℝ ℝ) := by
    ext X; rfl
  rw [heq, finrank_sl_gen, Fintype.card_sum, Fintype.card_fin, two_mul]

private lemma finrank_soSub (m : ℕ) :
    Module.finrank ℝ (soSub m) = m * (m - 1) / 2 := by
  let U := (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2)
  let e : soSub m ≃ₗ[ℝ] (U → ℝ) :=
    { toFun := fun X p => X.1 p.1.1 p.1.2
      map_add' := fun X Y => by funext p; rfl
      map_smul' := fun c X => by funext p; rfl
      invFun := fun f =>
        ⟨Matrix.of fun i j =>
          if h : i < j then f ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
          else if h2 : j < i then -f ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
          else 0,
         by
           ext i j
           simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
           rcases lt_trichotomy i j with hlt | rfl | hgt
           · simp [hlt, not_lt_of_gt hlt]
           · simp
           · simp [hgt, not_lt_of_gt hgt]⟩
      left_inv := fun X => by
        apply Subtype.ext; ext i j
        have hX : ∀ a b, X.1 b a = -X.1 a b := fun a b => by
          have := congrArg (fun M : Matrix _ _ ℝ => M a b) X.2
          simpa [Matrix.transpose_apply] using this
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · simp [hlt]
        · have := hX i i; simp; linarith
        · simp [hgt, not_lt_of_gt hgt, hX i j]
      right_inv := fun f => by
        funext ⟨⟨i, j⟩, hp⟩
        have hlt : i < j := (Finset.mem_filter.mp hp).2
        simp [hlt] }
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi, Fintype.card_coe, card_upper m]

private def symSub (r : ℕ) : Submodule ℝ (Matrix (Fin r) (Fin r) ℝ) where
  carrier := {M | M.transpose = M}
  add_mem' := fun {X Y} ha hb => by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [Matrix.transpose_add, ha, hb]
  zero_mem' := by simp
  smul_mem' := fun c _ ha => by
    simp only [Set.mem_ofPred_eq] at ha ⊢; rw [Matrix.transpose_smul, ha]

private lemma finrank_symMat (r : ℕ) :
    Module.finrank ℝ (symSub r) = r * (r + 1) / 2 := by
  let U := (Finset.univ : Finset (Fin r × Fin r)).filter (fun p => p.1 ≤ p.2)
  have hcard : U.card = r * (r + 1) / 2 := by
    have hlt := card_upper r
    have hdiag : ((Finset.univ : Finset (Fin r × Fin r)).filter (fun p => p.1 = p.2)).card = r := by
      have : (Finset.univ : Finset (Fin r × Fin r)).filter (fun p => p.1 = p.2) =
          Finset.univ.image (fun i : Fin r => (i, i)) := by ext ⟨a, b⟩; simp [eq_comm]
      rw [this, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h),
          Finset.card_univ, Fintype.card_fin]
    have hdisj : Disjoint
        ((Finset.univ : Finset (Fin r × Fin r)).filter (fun p => p.1 < p.2))
        ((Finset.univ : Finset (Fin r × Fin r)).filter (fun p => p.1 = p.2)) :=
      Finset.disjoint_left.mpr fun p h1 h2 => by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hu : U = ((Finset.univ : Finset (Fin r × Fin r)).filter (fun p => p.1 < p.2)) ∪
        ((Finset.univ : Finset (Fin r × Fin r)).filter (fun p => p.1 = p.2)) := by
      ext p; simp only [U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact le_iff_lt_or_eq
    rw [hu, Finset.card_union_of_disjoint hdisj, hlt, hdiag]
    cases r with
    | zero => simp
    | succ k =>
      have hev : 2 ∣ (k + 1) * k := by
        simpa [mul_comm] using (Nat.even_mul_succ_self k).two_dvd
      rcases hev with ⟨q, hq⟩
      rw [show (k + 1) * (k + 1 - 1) = 2 * q by simpa using hq,
          show (k + 1) * (k + 1 + 1) = 2 * (q + (k + 1)) by linarith,
          Nat.mul_div_right _ (by norm_num), Nat.mul_div_right _ (by norm_num)]
  let e : symSub r ≃ₗ[ℝ] (U → ℝ) :=
    { toFun := fun M p => M.1 p.1.1 p.1.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f =>
        ⟨Matrix.of fun i j =>
          if h : i ≤ j then f ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
          else f ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_ge h⟩⟩,
         by ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply]
            rcases lt_trichotomy i j with hlt | rfl | hgt
            · simp [le_of_lt hlt, not_le_of_gt hlt]
            · simp
            · simp [le_of_lt hgt, not_le_of_gt hgt]⟩
      left_inv := fun M => by
        apply Subtype.ext; ext i j
        have hM : M.1 j i = M.1 i j := by
          have := congrArg (fun X : Matrix _ _ ℝ => X i j) M.2
          simpa [Matrix.transpose_apply] using this
        by_cases h : i ≤ j
        · simp [h]
        · simp [h, hM]
      right_inv := fun f => by
        funext ⟨⟨i, j⟩, hp⟩
        simp [(Finset.mem_filter.mp hp).2] }
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi, Fintype.card_coe, hcard]

private lemma finrank_spSub (r : ℕ) :
    Module.finrank ℝ (spSub r) = r * (2 * r + 1) := by
  have hsp_iff : ∀ X : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ,
      X ∈ spSub r ↔
        X.toBlocks₁₁.transpose = -X.toBlocks₂₂ ∧
        X.toBlocks₁₂.transpose = X.toBlocks₁₂ ∧
        X.toBlocks₂₁.transpose = X.toBlocks₂₁ := by
    intro X
    change X.transpose * sympJ r + sympJ r * X = 0 ↔ _
    rw [show X = Matrix.fromBlocks X.toBlocks₁₁ X.toBlocks₁₂ X.toBlocks₂₁ X.toBlocks₂₂ from
          (Matrix.fromBlocks_toBlocks X).symm]
    simp only [sympJ, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_add, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_neg, Matrix.neg_mul, zero_add, add_zero, ← Matrix.fromBlocks_zero,
      Matrix.fromBlocks_inj]
    constructor
    · rintro ⟨h11, h12, h21, h22⟩
      exact ⟨eq_neg_of_add_eq_zero_left h12,
             eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h22),
             (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using h11)).symm⟩
    · rintro ⟨hAD, hB, hC⟩
      simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
        Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂] at hAD hB hC
      have hDA : X.toBlocks₂₂.transpose = -X.toBlocks₁₁ := by
        have := congrArg Matrix.transpose hAD
        rw [Matrix.transpose_transpose, Matrix.transpose_neg] at this
        have := congrArg Neg.neg this
        simpa [neg_neg] using this.symm
      exact ⟨by rw [hC]; abel, by rw [hAD]; abel, by rw [hDA]; abel, by rw [hB]; abel⟩
  let e : spSub r ≃ₗ[ℝ]
      Matrix (Fin r) (Fin r) ℝ × symSub r × symSub r :=
    { toFun := fun X =>
        (X.1.toBlocks₁₁,
         ⟨X.1.toBlocks₁₂, ((hsp_iff X.1).mp X.2).2.1⟩,
         ⟨X.1.toBlocks₂₁, ((hsp_iff X.1).mp X.2).2.2⟩)
      map_add' := fun X Y => by
        refine Prod.ext (by ext i j; rfl) (Prod.ext (Subtype.ext (by ext i j; rfl)) (Subtype.ext (by ext i j; rfl)))
      map_smul' := fun c X => by
        refine Prod.ext (by ext i j; rfl) (Prod.ext (Subtype.ext (by ext i j; rfl)) (Subtype.ext (by ext i j; rfl)))
      invFun := fun ⟨A, B, C⟩ =>
        ⟨Matrix.fromBlocks A B.1 C.1 (-A.transpose),
         (hsp_iff _).mpr ⟨by simp, B.2, C.2⟩⟩
      left_inv := fun X => by
        apply Subtype.ext
        have h := ((hsp_iff X.1).mp X.2).1
        have hD : X.1.toBlocks₂₂ = -X.1.toBlocks₁₁.transpose := by
          rw [h, neg_neg]
        conv_rhs => rw [← Matrix.fromBlocks_toBlocks X.1]
        simp [hD]
      right_inv := fun ⟨A, B, C⟩ => by
        refine Prod.ext (by ext i j; rfl) (Prod.ext (Subtype.ext (by ext i j; rfl)) (Subtype.ext (by ext i j; rfl))) }
  have : Module.Finite ℝ (Matrix (Fin r) (Fin r) ℝ) := inferInstance
  have : Module.Finite ℝ (symSub r) := inferInstance
  have : Module.Finite ℝ (symSub r × symSub r) := Module.Finite.prod
  rw [LinearEquiv.finrank_eq e, Module.finrank_prod, Module.finrank_prod,
      Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin]
  have hsym : Module.finrank ℝ (symSub r) = r * (r + 1) / 2 := finrank_symMat r
  rw [hsym]
  rcases (Nat.even_mul_succ_self r).two_dvd with ⟨q, hq⟩
  rw [hq, Nat.mul_div_right _ (by norm_num)]
  linarith

private lemma sympJ_sq (r : ℕ) : sympJ r * sympJ r = -1 := by
  simp [sympJ, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_neg]

private lemma sympJ_transpose (r : ℕ) : (sympJ r).transpose = -sympJ r := by
  simp [sympJ, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]

private lemma reflMat_sq (m : ℕ) : reflMat m * reflMat m = 1 := by
  unfold reflMat
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 1
  congr 1; funext i; split_ifs <;> norm_num

private lemma reflMat_transpose (m : ℕ) : (reflMat m).transpose = reflMat m := by
  simp [reflMat]

private lemma finrank_fixedD (r : ℕ) :
    Module.finrank ℝ (fixedDSub r) = r * (2 * r + 1) := by
  let e : fixedDSub r ≃ₗ[ℝ] soSub (2 * r + 1) :=
    { toFun := fun X =>
        ⟨Matrix.of fun i j => X.1.1 i.succ j.succ,
         by ext i j; have := congrArg (fun M : Matrix _ _ ℝ => M i.succ j.succ) X.1.2
            simpa only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply] using this⟩
      map_add' := fun _ _ => Subtype.ext (by ext i j; rfl)
      map_smul' := fun _ _ => Subtype.ext (by ext i j; rfl)
      invFun := fun Y =>
        ⟨⟨Matrix.of fun i j => Fin.cases 0 (fun a => Fin.cases 0 (fun b => Y.1 a b) j) i,
          by ext i j
             simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
             refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
             · simp
             · simp
             · simp
             · have := congrArg (fun M : Matrix _ _ ℝ => M a b) Y.2
               simpa only [Matrix.transpose_apply, Matrix.neg_apply, Fin.cases_succ] using this⟩,
         by ext i j
            simp only [thetaD, reflMat, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply]
            simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
              mul_ite, mul_zero, Finset.sum_ite_eq]
            refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j <;>
              simp [Fin.succ_ne_zero]⟩
      left_inv := fun X => by
        apply Subtype.ext; apply Subtype.ext; ext i j
        have hth : ∀ a b : Fin (2 * r + 2),
            (if a = 0 then (-1 : ℝ) else 1) * X.1.1 a b * (if b = 0 then (-1 : ℝ) else 1) = X.1.1 a b := by
          intro a b
          have := congrArg (fun M : Matrix _ _ ℝ => M a b) X.2
          simp only [thetaD, reflMat, Matrix.mul_apply, Matrix.diagonal_apply,
            ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            mul_ite, mul_zero, Finset.sum_ite_eq] at this
          by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb] at this ⊢ <;> linarith
        refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
        · have := congrArg (fun M : Matrix _ _ ℝ => M 0 0) X.1.2
          simp [Matrix.transpose_apply] at this; simp; linarith
        · have := hth 0 b.succ; simp [Fin.succ_ne_zero] at this; simp; linarith
        · have := hth a.succ 0; simp [Fin.succ_ne_zero] at this; simp; linarith
        · simp
      right_inv := fun Y => Subtype.ext (by ext i j; simp) }
  rw [LinearEquiv.finrank_eq e, finrank_soSub]
  rw [show 2 * r + 1 - 1 = 2 * r by omega,
      show (2 * r + 1) * (2 * r) = 2 * (r * (2 * r + 1)) by ring,
      Nat.mul_div_right _ (by norm_num)]

end OMA.P_mo_431955

open OMA.P_mo_431955 OMA.S_mo_431955 in
set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_431955.main := by
  refine ⟨?_, finrank_soSub, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide⟩
  · intro m hm
    refine ⟨finrank_slSub m hm, ?_, ?_, ?_, ?_⟩
    · intro X hX; simp only [slSub, thetaSo, Submodule.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Matrix.trace_neg, Matrix.trace_transpose] at hX ⊢
      simp [hX]
    · intro X; simp [thetaSo]
    · intro X Y; simp only [thetaSo, Matrix.transpose_sub, Matrix.transpose_mul,
        neg_mul, mul_neg, neg_neg, neg_sub]
    · intro X _
      change (-X.transpose = X) ↔ (X.transpose = -X)
      exact ⟨fun h => by have := congrArg (fun M : Matrix _ _ ℝ => -M) h; simpa [neg_neg] using this,
             fun h => by rw [h, neg_neg]⟩
  · intro r hr
    refine ⟨finrank_slBlock r hr, finrank_spSub r, ?_, ?_, ?_, ?_⟩
    · intro X hX
      change (thetaSp r X).trace = 0
      change X.trace = 0 at hX
      simp only [thetaSp, Matrix.trace_mul_cycle, sympJ_sq, Matrix.neg_mul, Matrix.one_mul,
        Matrix.trace_neg, Matrix.trace_transpose, hX, neg_zero]
    · intro X
      simp only [thetaSp, Matrix.transpose_mul, Matrix.transpose_transpose, sympJ_transpose,
        neg_mul, mul_neg, neg_neg]
      calc sympJ r * (sympJ r * (X * sympJ r)) * sympJ r
          = (sympJ r * sympJ r) * X * (sympJ r * sympJ r) := by simp only [Matrix.mul_assoc]
        _ = (-1) * X * (-1) := by rw [sympJ_sq]
        _ = X := by simp
    · intro X Y
      simp only [thetaSp, Matrix.transpose_sub, Matrix.transpose_mul,
        Matrix.mul_sub, Matrix.sub_mul]
      have hterm : ∀ A B : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ,
          sympJ r * (B.transpose * A.transpose) * sympJ r =
            -(sympJ r * B.transpose * sympJ r * (sympJ r * A.transpose * sympJ r)) := by
        intro A B
        calc sympJ r * (B.transpose * A.transpose) * sympJ r
            = -(sympJ r * B.transpose * (-1) * A.transpose * sympJ r) := by
              simp [Matrix.mul_assoc]
          _ = -(sympJ r * B.transpose * (sympJ r * sympJ r) * A.transpose * sympJ r) := by
              rw [sympJ_sq]
          _ = _ := by simp only [Matrix.mul_assoc]
      rw [hterm X Y, hterm Y X]; abel
    · intro X _
      change sympJ r * X.transpose * sympJ r = X ↔ X.transpose * sympJ r + sympJ r * X = 0
      constructor
      · intro h
        have h1 : sympJ r * (sympJ r * X.transpose * sympJ r) = sympJ r * X := congrArg (sympJ r * ·) h
        rw [← Matrix.mul_assoc (sympJ r) (sympJ r * X.transpose),
            ← Matrix.mul_assoc (sympJ r) (sympJ r), sympJ_sq, Matrix.neg_mul, Matrix.one_mul] at h1
        rw [← h1, Matrix.neg_mul, add_neg_cancel]
      · intro h
        have h1 : X.transpose * sympJ r = -(sympJ r * X) := eq_neg_of_add_eq_zero_left h
        calc sympJ r * X.transpose * sympJ r
            = sympJ r * (X.transpose * sympJ r) := by rw [Matrix.mul_assoc]
          _ = sympJ r * -(sympJ r * X) := by rw [h1]
          _ = -(sympJ r * sympJ r * X) := by simp [Matrix.mul_assoc]
          _ = X := by rw [sympJ_sq, Matrix.neg_mul, Matrix.one_mul, neg_neg]
  · intro r hr
    refine ⟨?_, ?_, ?_, finrank_fixedD r⟩
    · intro X hX
      change (thetaD (2 * r + 1) X).transpose = -thetaD (2 * r + 1) X
      change X.transpose = -X at hX
      simp only [thetaD, Matrix.transpose_mul, reflMat_transpose, hX,
        Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    · intro X
      simp only [thetaD]
      calc reflMat (2 * r + 1) * (reflMat (2 * r + 1) * X * reflMat (2 * r + 1)) * reflMat (2 * r + 1)
          = (reflMat (2 * r + 1) * reflMat (2 * r + 1)) * X * (reflMat (2 * r + 1) * reflMat (2 * r + 1)) := by
              simp only [Matrix.mul_assoc]
        _ = 1 * X * 1 := by rw [reflMat_sq]
        _ = X := by simp
    · intro X Y
      simp only [thetaD, Matrix.mul_sub, Matrix.sub_mul]
      have hterm : ∀ A B : Matrix (Fin (2 * r + 2)) (Fin (2 * r + 2)) ℝ,
          reflMat (2 * r + 1) * (A * B) * reflMat (2 * r + 1) =
            (reflMat (2 * r + 1) * A * reflMat (2 * r + 1)) *
            (reflMat (2 * r + 1) * B * reflMat (2 * r + 1)) := by
        intro A B
        calc _ = reflMat (2 * r + 1) * A * 1 * B * reflMat (2 * r + 1) := by
              simp [Matrix.mul_assoc]
          _ = reflMat (2 * r + 1) * A * (reflMat (2 * r + 1) * reflMat (2 * r + 1)) *
                B * reflMat (2 * r + 1) := by rw [reflMat_sq]
          _ = _ := by simp only [Matrix.mul_assoc]
      rw [hterm X Y, hterm Y X]
  · intro m hm
    let i0 : Fin m := ⟨0, by omega⟩
    let i1 : Fin m := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
    let Hsl : Matrix (Fin m) (Fin m) ℝ := corootSl m hm
    have hdiag : ∀ a : Fin m, Hsl a a = if a = i0 then 1 else if a = i1 then -1 else 0 := by
      intro a
      by_cases h0 : a = i0
      · subst h0; simp [Hsl, corootSl, i0, h01]
      · by_cases h1 : a = i1
        · subst h1; simp [Hsl, corootSl, i0, i1, Matrix.single_apply, h01.symm]
        · simp [Hsl, corootSl, i0, i1, Matrix.single_apply, h0, h1, Ne.symm h0, Ne.symm h1]
    have htr : (Hsl * Hsl).trace = 2 := by
      simp only [Matrix.trace, Matrix.diag]
      have hent : ∀ a : Fin m, (Hsl * Hsl) a a = if a = i0 then 1 else if a = i1 then 1 else 0 := by
        intro a; rw [Matrix.mul_apply, Finset.sum_eq_single a]
        · rw [hdiag a]; split_ifs <;> norm_num
        · intro b _ hb
          have : Hsl a b = 0 := by
            simp only [Hsl, corootSl, Matrix.sub_apply, Matrix.single_apply]
            by_cases h1 : i0 = a ∧ i0 = b
            · exact absurd (h1.2.symm.trans h1.1) hb
            · by_cases h2 : i1 = a ∧ i1 = b
              · exact absurd (h2.2.symm.trans h2.1) hb
              · rw [if_neg h1, if_neg h2, sub_self]
          simp [this]
        · intro h; exact absurd (Finset.mem_univ a) h
      simp_rw [hent]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      have hi1_mem : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩
      rw [← Finset.add_sum_erase _ _ hi1_mem]
      have hrest : ∑ x ∈ (Finset.univ.erase i0).erase i1, (if x = i0 then (1 : ℝ) else if x = i1 then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun x hx => by
          have h1 := (Finset.mem_erase.mp hx).1
          have h0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          simp [h0, h1]
      rw [hrest, add_zero]; simp [h01.symm]; norm_num
    have hrow : ∀ a : Fin m, ∑ b : Fin m, (Hsl a a - Hsl b b) ^ 2 =
        if a = i0 then (m : ℝ) + 2 else if a = i1 then (m : ℝ) + 2 else 2 := by
      intro a
      simp_rw [hdiag]
      have hsum_d : ∀ c : ℝ, ∑ b : Fin m, (c - (if b = i0 then (1 : ℝ) else if b = i1 then -1 else 0)) ^ 2 =
          (c - 1) ^ 2 + (c + 1) ^ 2 + ((m : ℝ) - 2) * c ^ 2 := by
        intro c
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
        have hi1_mem : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩
        rw [← Finset.add_sum_erase _ _ hi1_mem]
        have hrest : ∑ x ∈ (Finset.univ.erase i0).erase i1,
            (c - (if x = i0 then (1 : ℝ) else if x = i1 then -1 else 0)) ^ 2 =
            ∑ _ ∈ (Finset.univ.erase i0).erase i1, c ^ 2 :=
          Finset.sum_congr rfl fun x hx => by
            have h1 := (Finset.mem_erase.mp hx).1
            have h0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
            simp [h0, h1]
        rw [hrest, Finset.sum_const, nsmul_eq_mul]
        have hc : ((Finset.univ.erase i0).erase i1).card = m - 2 := by
          rw [Finset.card_erase_of_mem hi1_mem, Finset.card_erase_of_mem (Finset.mem_univ i0),
              Finset.card_univ, Fintype.card_fin]
          omega
        rw [hc, Nat.cast_sub hm]; simp [h01.symm]; ring
      rw [hsum_d]; split_ifs <;> ring
    change ∑ a : Fin m, ∑ b : Fin m, (Hsl a a - Hsl b b) ^ 2 = 2 * (m : ℝ) * (Hsl * Hsl).trace
    rw [htr]; simp_rw [hrow]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have hi1_mem : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩
    rw [← Finset.add_sum_erase _ _ hi1_mem]
    have hrest : ∑ x ∈ (Finset.univ.erase i0).erase i1,
        (if x = i0 then (m : ℝ) + 2 else if x = i1 then (m : ℝ) + 2 else 2) =
        ∑ _ ∈ (Finset.univ.erase i0).erase i1, (2 : ℝ) :=
      Finset.sum_congr rfl fun x hx => by
        have h1 := (Finset.mem_erase.mp hx).1
        have h0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        simp [h0, h1]
    rw [hrest, Finset.sum_const, nsmul_eq_mul]
    have hc : ((Finset.univ.erase i0).erase i1).card = m - 2 := by
      rw [Finset.card_erase_of_mem hi1_mem, Finset.card_erase_of_mem (Finset.mem_univ i0),
          Finset.card_univ, Fintype.card_fin]
      omega
    rw [hc, Nat.cast_sub hm]; simp [h01.symm]; ring
  · intro m hm
    let i0 : Fin m := ⟨0, by omega⟩
    let i1 : Fin m := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
    let Hso : Matrix (Fin m) (Fin m) ℝ := corootSo m hm
    have hsq : Hso * Hso = -(Matrix.single i0 i0 (1 : ℝ) + Matrix.single i1 i1 (1 : ℝ)) := by
      ext a b
      simp only [Hso, corootSo, Matrix.mul_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply,
        Matrix.single_apply]
      rw [Finset.sum_eq_single (if a = i0 then i1 else i0)]
      · by_cases ha0 : a = i0
        · subst ha0; by_cases hb0 : b = i0
          · subst hb0; simp [i0, i1, h01, h01.symm]
          · simp [i0, i1, h01, h01.symm, hb0, Ne.symm hb0]
        · by_cases ha1 : a = i1
          · subst ha1; by_cases hb1 : b = i1
            · subst hb1; simp [i0, i1, h01, h01.symm]
            · simp [i0, i1, h01, h01.symm, hb1, Ne.symm hb1]
          · simp [i0, i1, ha0, ha1, Ne.symm ha0, Ne.symm ha1]
      · intro k _ hk
        by_cases ha0 : a = i0
        · rw [if_pos ha0] at hk; subst ha0; simp [i0, i1, hk, Ne.symm hk, h01, h01.symm]
        · rw [if_neg ha0] at hk
          by_cases ha1 : a = i1
          · subst ha1; simp [i0, i1, hk, Ne.symm hk, h01, h01.symm]
          · simp [i0, i1, ha0, ha1, Ne.symm ha0, Ne.symm ha1]
      · intro h; exact absurd (Finset.mem_univ _) h
    have htr : -(Hso * Hso).trace = 2 := by
      rw [hsq, Matrix.trace_neg, neg_neg, Matrix.trace_add]
      simp [Matrix.trace, Matrix.diag, Matrix.single_apply]; norm_num
    have hent : ∀ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
        ((Hso * (Hso * (Matrix.single p.1 p.2 (1 : ℝ) - Matrix.single p.2 p.1 (1 : ℝ)) -
            (Matrix.single p.1 p.2 (1 : ℝ) - Matrix.single p.2 p.1 (1 : ℝ)) * Hso) -
          (Hso * (Matrix.single p.1 p.2 (1 : ℝ) - Matrix.single p.2 p.1 (1 : ℝ)) -
            (Matrix.single p.1 p.2 (1 : ℝ) - Matrix.single p.2 p.1 (1 : ℝ)) * Hso) * Hso) p.1 p.2) =
        if p.1 = i0 ∧ p.2 ≠ i1 then -1 else if p.1 = i1 then -1 else 0 := by
      rintro ⟨a, b⟩ hp
      have hab : a < b := (Finset.mem_filter.mp hp).2
      have hne : a ≠ b := ne_of_lt hab
      let K : Matrix (Fin m) (Fin m) ℝ := Matrix.single a b 1 - Matrix.single b a 1
      have hsimp : Hso * (Hso * K - K * Hso) - (Hso * K - K * Hso) * Hso =
          (Hso * Hso) * K - 2 • (Hso * K * Hso) + K * (Hso * Hso) := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, two_smul]; abel
      rw [hsimp, hsq]
      have h1 : ((-(Matrix.single i0 i0 (1 : ℝ) + Matrix.single i1 i1 1) : Matrix (Fin m) (Fin m) ℝ) * K) a b =
          -(if a = i0 ∨ a = i1 then 1 else 0) := by
        simp only [Matrix.neg_mul, Matrix.neg_apply, Matrix.add_mul, Matrix.add_apply,
          Matrix.mul_apply, Matrix.single_apply, K]
        simp only [Matrix.sub_apply, ite_and, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
        by_cases ha0 : a = i0 <;> by_cases ha1 : a = i1 <;>
          simp_all [h01, h01.symm, hne, hne.symm, Matrix.single_apply, eq_comm]
      have h2 : (K * (-(Matrix.single i0 i0 (1 : ℝ) + Matrix.single i1 i1 1) : Matrix (Fin m) (Fin m) ℝ)) a b =
          -(if b = i0 ∨ b = i1 then 1 else 0) := by
        simp only [Matrix.mul_neg, Matrix.neg_apply, Matrix.mul_add, Matrix.add_apply,
          Matrix.mul_apply, Matrix.single_apply, K]
        simp only [Matrix.sub_apply, ite_and, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
        by_cases hb0 : b = i0 <;> by_cases hb1 : b = i1 <;>
          simp_all [h01, h01.symm, hne, hne.symm, Matrix.single_apply, eq_comm]
      have h3 : (Hso * K * Hso) a b = if a = i0 ∧ b = i1 then -1 else 0 := by
        have hba : b ≠ i0 := fun h => by
          have : b.1 = 0 := congrArg Fin.val h; have : a.1 < b.1 := hab; omega
        simp only [Matrix.mul_apply, Hso, corootSo, K, Matrix.sub_apply, Matrix.single_apply]
        rw [Finset.sum_eq_single (if b = i1 then i0 else i1)]
        · rw [Finset.sum_eq_single (if a = i0 then i1 else i0)]
          · by_cases ha0 : a = i0
            · by_cases hb1 : b = i1
              · subst ha0 hb1; simp [i0, i1, h01, h01.symm]
              · simp [i0, i1, ha0, hb1, h01, h01.symm, hba]
            · by_cases ha1 : a = i1
              · have hb1 : b ≠ i1 := fun h => by subst ha1 h; exact hne rfl
                simp [i0, i1, ha1, hb1, h01, h01.symm, hba]
              · simp [i0, i1, ha0, ha1, hba]
          · intro x _ hx
            by_cases ha0 : a = i0
            · rw [if_pos ha0] at hx; subst ha0; simp [i0, i1, hx, Ne.symm hx, h01, h01.symm]
            · rw [if_neg ha0] at hx
              by_cases ha1 : a = i1
              · subst ha1; simp [i0, i1, hx, Ne.symm hx, h01, h01.symm]
              · simp [i0, i1, ha0, ha1, Ne.symm ha0, Ne.symm ha1]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro y _ hy
          by_cases hb1 : b = i1
          · rw [if_pos hb1] at hy; subst hb1; simp [i0, i1, hy, Ne.symm hy, h01, h01.symm]
          · have hb0 : b ≠ i0 := hba
            simp [i0, i1, hb1, hb0, Ne.symm hb1, Ne.symm hb0]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp only [Matrix.add_apply, Matrix.sub_apply, two_smul]
      rw [h1, h2, h3]
      have hb0 : b ≠ i0 := fun h => by
        have : b.1 = 0 := congrArg Fin.val h; have : a.1 < b.1 := hab; omega
      by_cases ha0 : a = i0
      · subst ha0; by_cases hb1 : b = i1
        · subst hb1; simp [h01]
        · simp [hb0, hb1, h01]
      · by_cases ha1 : a = i1
        · subst ha1; have hb1 : b ≠ i1 := ne_of_gt hab
          simp [ha0, hb0, hb1]
        · have hb1 : b ≠ i1 := fun h => by
            have : b.1 = 1 := congrArg Fin.val h
            have hlt : a.1 < b.1 := hab
            have : a.1 = 0 := by omega
            exact ha0 (Fin.ext this)
          simp [ha0, ha1, hb0, hb1]
    change ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2), _ =
      -((m : ℝ) - 2) * (-(Hso * Hso).trace)
    rw [htr, Finset.sum_congr rfl hent]
    let S0 := (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 = i0 ∧ p.2 ≠ i0 ∧ p.2 ≠ i1)
    let S1 := (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 = i1 ∧ p.2 ≠ i0 ∧ p.2 ≠ i1)
    have hcard0 : S0.card = m - 2 := by
      have : S0 = ((Finset.univ.erase i0).erase i1).image (fun b => (i0, b)) := by
        ext ⟨a, b⟩; simp [S0, and_assoc, and_comm, and_left_comm, eq_comm]
      rw [this, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h),
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have hcard1 : S1.card = m - 2 := by
      have : S1 = ((Finset.univ.erase i0).erase i1).image (fun b => (i1, b)) := by
        ext ⟨a, b⟩; simp [S1, and_assoc, and_comm, and_left_comm, eq_comm]
      rw [this, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h),
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have hdisj : Disjoint S0 S1 := Finset.disjoint_left.mpr fun p h1 h2 => by
      have ha0 : p.1 = i0 := (Finset.mem_filter.mp h1).2.1
      have ha1 : p.1 = i1 := (Finset.mem_filter.mp h2).2.1
      exact h01 (ha0.symm.trans ha1)
    have hsub : S0 ∪ S1 ⊆ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2) := by
      intro ⟨a, b⟩ hp
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S0, S1] at hp ⊢
      rcases hp with ⟨rfl, hb0, _⟩ | ⟨rfl, hb0, hb1⟩
      · show (0 : ℕ) < b.1; have : b.1 ≠ 0 := fun h => hb0 (Fin.ext h); omega
      · show (1 : ℕ) < b.1
        have h0 : b.1 ≠ 0 := fun h => hb0 (Fin.ext h)
        have h1 : b.1 ≠ 1 := fun h => hb1 (Fin.ext h); omega
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_union hdisj]
      have hs0 : ∑ p ∈ S0, (if p.1 = i0 ∧ p.2 ≠ i1 then (-1 : ℝ) else if p.1 = i1 then -1 else 0) =
          -((S0.card : ℝ)) := by
        have : ∑ p ∈ S0, (if p.1 = i0 ∧ p.2 ≠ i1 then (-1 : ℝ) else if p.1 = i1 then -1 else 0) =
            ∑ _ ∈ S0, (-1 : ℝ) :=
          Finset.sum_congr rfl fun p hp => by
            rcases (Finset.mem_filter.mp hp).2 with ⟨h1, _, h3⟩; simp [h1, h3]
        rw [this]; simp
      have hs1 : ∑ p ∈ S1, (if p.1 = i0 ∧ p.2 ≠ i1 then (-1 : ℝ) else if p.1 = i1 then -1 else 0) =
          -((S1.card : ℝ)) := by
        have : ∑ p ∈ S1, (if p.1 = i0 ∧ p.2 ≠ i1 then (-1 : ℝ) else if p.1 = i1 then -1 else 0) =
            ∑ _ ∈ S1, (-1 : ℝ) :=
          Finset.sum_congr rfl fun p hp => by
            rcases (Finset.mem_filter.mp hp).2 with ⟨h1, _, _⟩; simp [h1, h01.symm]
        rw [this]; simp
      rw [hs0, hs1, hcard0, hcard1, Nat.cast_sub (by omega : 2 ≤ m)]; ring
    · rintro ⟨a, b⟩ hp hnot
      have hab : a < b := (Finset.mem_filter.mp hp).2
      have hb0 : b ≠ i0 := fun h => by
        have : b.1 = 0 := congrArg Fin.val h; have : a.1 < b.1 := hab; omega
      by_cases ha0 : a = i0
      · subst ha0; by_cases hb1 : b = i1
        · simp [hb1, h01]
        · exfalso; exact hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hb0, hb1⟩))
      · by_cases ha1 : a = i1
        · subst ha1; have hb1 : b ≠ i1 := ne_of_gt hab
          exfalso; exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hb0, hb1⟩))
        · simp [ha0, ha1]
  · intro r hr
    constructor
    · simp only [langlandsDual, dualCoxeter, lieDim]
      have h1 : 2 * r - 1 + 1 = 2 * r := by omega
      rw [h1]
      have h2 : (2 * r) ^ 2 - 1 = (2 * r - 1) * (2 * r + 1) := by
        cases r with
        | zero => omega
        | succ k =>
          rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
              show (2 * (k + 1)) ^ 2 = (2 * k + 1) * (2 * (k + 1) + 1) + 1 by ring,
              Nat.add_sub_cancel]
      rw [h2]; ring
    · simp only [langlandsDual, dualCoxeter, lieDim]
      have h1 : 2 * (r + 1) - 2 = 2 * r := by omega
      have h2 : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
      rw [h1, h2]; ring
  · intro r hr
    simp only [langlandsDual, dualCoxeter, lieDim]
    have h1 : (2 * r + 1) ^ 2 - 1 = 4 * r * (r + 1) := by
      rw [show (2 * r + 1) ^ 2 = 4 * r * (r + 1) + 1 by ring, Nat.add_sub_cancel]
    rw [h1]; ring
  · intro r hr
    simp only [langlandsDual, dualCoxeter, lieDim]
    intro heq
    have h1 : (2 * r + 1) ^ 2 - 1 = 4 * r * (r + 1) := by
      rw [show (2 * r + 1) ^ 2 = 4 * r * (r + 1) + 1 by ring, Nat.add_sub_cancel]
    rw [h1] at heq
    have hpos : 0 < r * (2 * r + 1) := by positivity
    have hz : (4 * (2 * r - 1) : ℤ) * (r * (2 * r + 1)) = (4 * (r + 1)) * (r * (2 * r + 1)) := by
      have hsub : ((2 * r - 1 : ℕ) : ℤ) = 2 * r - 1 := by omega
      have := congrArg (Nat.cast : ℕ → ℤ) heq
      push_cast [hsub] at this; linarith
    have : 4 * (2 * (r : ℤ) - 1) = 4 * ((r : ℤ) + 1) := mul_right_cancel₀ (by exact_mod_cast ne_of_gt hpos) hz
    omega
