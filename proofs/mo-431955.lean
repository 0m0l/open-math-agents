import OMAStatements.S_mo_431955
import Mathlib

namespace OMA_H_S
open OMA.S_mo_431955 Matrix

lemma finrank_ker_trace (n : Type) [Fintype n] [DecidableEq n] [Nonempty n] :
    Module.finrank ℝ (LinearMap.ker (Matrix.traceLinearMap n ℝ ℝ)) = Fintype.card n ^ 2 - 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap n ℝ ℝ)
  have hs : LinearMap.range (Matrix.traceLinearMap n ℝ ℝ) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro c
    obtain ⟨i⟩ := ‹Nonempty n›
    exact ⟨Matrix.single i i c, by simp⟩
  rw [hs, finrank_top, Module.finrank_self, Module.finrank_matrix, Module.finrank_self] at h
  rw [sq]; omega

def P (m : ℕ) := {p : Fin m × Fin m // p.1 < p.2}
instance (m : ℕ) : Fintype (P m) := by unfold P; infer_instance

def soEquiv (m : ℕ) : soSub m ≃ₗ[ℝ] (P m → ℝ) where
  toFun X p := X.1 p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨Matrix.of fun i j => if h : i < j then f ⟨(i,j), h⟩ else if h : j < i then -f ⟨(j,i), h⟩ else 0, by
    change Matrix.transpose _ = -_
    ext i j
    simp only [transpose_apply, of_apply, Matrix.neg_apply]
    rcases lt_trichotomy i j with h | h | h
    · simp [h, not_lt.2 h.le]
    · subst h; simp
    · simp [h, not_lt.2 h.le]⟩
  left_inv X := by
    have hX : ∀ i j, X.1 j i = -X.1 i j := fun i j => by
      have : X.1.transpose = -X.1 := X.2
      simpa using congrFun (congrFun this i) j
    apply Subtype.ext
    ext i j
    simp only [of_apply]
    rcases lt_trichotomy i j with h | h | h
    · simp [h]
    · subst h
      simp
      linarith [hX i i]
    · simp [h, not_lt.2 h.le]
      linarith [hX i j]
  right_inv f := by
    funext p
    obtain ⟨⟨i,j⟩, h⟩ := p
    have h' : i < j := h
    simp [h']

lemma card_P (m : ℕ) : Fintype.card (P m) = m * (m-1) / 2 := by
  have : Fintype.card (P m) = ∑ j : Fin m, (j : ℕ) := by
    have e : P m ≃ Σ j : Fin m, Fin j.val :=
      { toFun := fun p => ⟨p.1.2, ⟨p.1.1.val, p.2⟩⟩
        invFun := fun s => ⟨(⟨s.2.val, s.2.isLt.trans s.1.isLt⟩, s.1), s.2.isLt⟩
        left_inv := fun p => rfl
        right_inv := fun s => rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    simp
  rw [this, Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id]

lemma finrank_so (m : ℕ) : Module.finrank ℝ (soSub m) = m * (m-1) / 2 := by
  rw [(soEquiv m).finrank_eq, Module.finrank_fintype_fun_eq_card, card_P]

lemma JJ (r : ℕ) : sympJ r * sympJ r = -1 := by
  simp [sympJ, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]

lemma JT (r : ℕ) : (sympJ r).transpose = -sympJ r := by
  simp [sympJ, fromBlocks_transpose, fromBlocks_neg]

lemma finrank_sp (r : ℕ) : Module.finrank ℝ (spSub r) = r * (2 * r + 1) := by
  have mem : ∀ X, X ∈ spSub r ↔ (sympJ r * X).transpose = sympJ r * X := by
    intro X
    change X.transpose * sympJ r + sympJ r * X = 0 ↔ _
    rw [transpose_mul, JT, Matrix.mul_neg, neg_eq_iff_add_eq_zero]
  let S : Submodule ℝ (Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ) :=
    { carrier := {X | X.transpose = X}
      add_mem' := fun ha hb => by
        simp only [Set.mem_setOf_eq] at *; rw [transpose_add, ha, hb]
      zero_mem' := by simp
      smul_mem' := fun c _ ha => by
        simp only [Set.mem_setOf_eq] at *; rw [transpose_smul, ha] }
  let e : spSub r ≃ₗ[ℝ] S :=
    { toFun := fun X => ⟨sympJ r * X.1, (mem _).1 X.2⟩
      map_add' := fun X Y => by ext1; simp [Matrix.mul_add]
      map_smul' := fun c X => by ext1; simp
      invFun := fun Y => ⟨-(sympJ r * Y.1), by
        rw [mem, Matrix.mul_neg, ← Matrix.mul_assoc, JJ]; simp; exact Y.2⟩
      left_inv := fun X => by
        ext1; simp [← Matrix.mul_assoc, JJ]
      right_inv := fun Y => by
        ext1; simp [← Matrix.mul_assoc, JJ] }
  -- symmetric matrices: complement of skew
  let K : Submodule ℝ (Matrix (Fin (r+r)) (Fin (r+r)) ℝ) := soSub (r+r)
  let E := Matrix.reindexLinearEquiv ℝ ℝ (finSumFinEquiv (m := r) (n := r)) (finSumFinEquiv (m := r) (n := r))
  let T : Submodule ℝ (Matrix (Fin (r+r)) (Fin (r+r)) ℝ) :=
    { carrier := {X | X.transpose = X}
      add_mem' := fun ha hb => by
        simp only [Set.mem_setOf_eq] at *; rw [transpose_add, ha, hb]
      zero_mem' := by simp
      smul_mem' := fun c _ ha => by
        simp only [Set.mem_setOf_eq] at *; rw [transpose_smul, ha] }
  have hST : Module.finrank ℝ S = Module.finrank ℝ T := by
    have : S.map (E : _ →ₗ[ℝ] _) = T := by
      ext Y
      rw [Submodule.mem_map_equiv]
      change (E.symm Y).transpose = E.symm Y ↔ Y.transpose = Y
      constructor
      · intro h
        ext i j
        have := congrFun (congrFun h (finSumFinEquiv.symm i)) (finSumFinEquiv.symm j)
        simpa [E] using this
      · intro h
        ext i j
        have := congrFun (congrFun h (finSumFinEquiv i)) (finSumFinEquiv j)
        simpa [E] using this
    rw [← this]
    exact (LinearEquiv.finrank_map_eq E S).symm
  have hc : IsCompl T K := by
    constructor
    · rw [Submodule.disjoint_def]
      intro X h1 h2
      have a : X.transpose = X := h1
      have b : X.transpose = -X := h2
      rw [a] at b
      ext i j
      have := congrFun (congrFun b i) j
      simp at this ⊢; linarith
    · rw [codisjoint_iff, eq_top_iff]
      intro X _
      rw [Submodule.mem_sup]
      refine ⟨(1/2 : ℝ) • (X + X.transpose), ?_, (1/2 : ℝ) • (X - X.transpose), ?_, ?_⟩
      · change Matrix.transpose _ = _
        rw [transpose_smul, transpose_add, transpose_transpose]
        congr 1; exact add_comm _ _
      · change Matrix.transpose _ = -_
        rw [transpose_smul, transpose_sub, transpose_transpose, ← smul_neg, neg_sub]
      · module
  have h := Submodule.finrank_add_eq_of_isCompl hc
  rw [Module.finrank_matrix, Module.finrank_self, Fintype.card_fin] at h
  have hK : Module.finrank ℝ K = (r+r) * (r+r-1) / 2 := finrank_so _
  rw [e.finrank_eq, hST]
  have h2 : (r+r) * (r+r-1) / 2 = r * (r+r-1) := by
    rw [← two_mul, mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
  rw [hK, h2] at h
  rcases r with _ | s
  · simp at h ⊢; omega
  · have : s+1+(s+1)-1 = 2*s+1 := by omega
    rw [this] at h
    nlinarith

lemma refl_sq (m : ℕ) : reflMat m * reflMat m = 1 := by
  rw [reflMat, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext i; split <;> norm_num

lemma refl_T (m : ℕ) : (reflMat m).transpose = reflMat m := by
  simp [reflMat]

lemma thetaD_apply (m : ℕ) (X : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) (i j) :
    thetaD m X i j = (if i = 0 then -1 else 1) * X i j * (if j = 0 then -1 else 1) := by
  simp [thetaD, reflMat, mul_diagonal, diagonal_mul]

def dEquiv (r : ℕ) : fixedDSub r ≃ₗ[ℝ] soSub (2*r+1) where
  toFun X := ⟨X.1.1.submatrix Fin.succ Fin.succ, by
    have : X.1.1.transpose = -X.1.1 := X.1.2
    change Matrix.transpose _ = -_
    rw [transpose_submatrix, this]; rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun Y := ⟨⟨Matrix.of fun i j => Fin.cases 0 (fun a => Fin.cases 0 (fun b => Y.1 a b) j) i, by
      have hY : Y.1.transpose = -Y.1 := Y.2
      change Matrix.transpose _ = -_
      ext i j
      refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j <;> simp
      simpa using congrFun (congrFun hY a) b⟩, by
    change thetaD (2*r+1) _ = _
    ext i j
    rw [thetaD_apply]
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j <;> simp [Fin.succ_ne_zero]⟩
  left_inv X := by
    have hs : X.1.1.transpose = -X.1.1 := X.1.2
    have ht : thetaD (2*r+1) X.1.1 = X.1.1 := X.2
    have h0 : ∀ b : Fin (2*r+1), X.1.1 0 b.succ = 0 ∧ X.1.1 b.succ 0 = 0 := by
      intro b
      have a1 := congrFun (congrFun ht 0) b.succ
      have a2 := congrFun (congrFun ht b.succ) 0
      rw [thetaD_apply] at a1 a2
      simp [Fin.succ_ne_zero] at a1 a2
      constructor <;> linarith
    have h00 : X.1.1 0 0 = 0 := by
      have := congrFun (congrFun hs 0) 0
      simp at this; linarith
    apply Subtype.ext; apply Subtype.ext
    ext i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j <;> simp [h0, h00]
  right_inv Y := by
    apply Subtype.ext
    ext i j
    simp

end OMA_H_S

open OMA.S_mo_431955 Matrix OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_431955.main := by
  refine ⟨?_, finrank_so, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm
    have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have : slSub m = LinearMap.ker (Matrix.traceLinearMap (Fin m) ℝ ℝ) := rfl
      rw [this, finrank_ker_trace, Fintype.card_fin]
    · intro X hX
      change (-X.transpose).trace = 0
      have h : X.trace = 0 := hX
      simp [h]
    · intro X; simp [thetaSo]
    · intro X Y
      simp only [thetaSo, transpose_sub, transpose_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      abel
    · intro X _
      change -X.transpose = X ↔ X.transpose = -X
      exact neg_eq_iff_eq_neg
  · intro r hr
    have : Nonempty (Fin r ⊕ Fin r) := ⟨Sum.inl ⟨0, by omega⟩⟩
    have key : ∀ X, thetaSp r X = sympJ r * X.transpose * sympJ r := fun _ => rfl
    refine ⟨?_, finrank_sp r, ?_, ?_, ?_, ?_⟩
    · have : slBlock r = LinearMap.ker (Matrix.traceLinearMap (Fin r ⊕ Fin r) ℝ ℝ) := rfl
      rw [this, finrank_ker_trace, Fintype.card_sum, Fintype.card_fin, two_mul]
    · intro X hX
      have h : X.trace = 0 := hX
      change (thetaSp r X).trace = 0
      rw [key, trace_mul_cycle, JJ]
      simp [h]
    · intro X
      simp only [key, transpose_mul, JT, transpose_transpose, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      simp only [← Matrix.mul_assoc, JJ]
      simp only [Matrix.mul_assoc, JJ]
      simp
    · intro X Y
      have h : ∀ A B : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ,
          (sympJ r * A * sympJ r) * (sympJ r * B * sympJ r) = -(sympJ r * (A * B) * sympJ r) := by
        intro A B
        have : (sympJ r * A * sympJ r) * (sympJ r * B * sympJ r)
            = sympJ r * A * (sympJ r * sympJ r) * B * sympJ r := by
          simp only [Matrix.mul_assoc]
        rw [this, JJ]
        simp [Matrix.mul_assoc]
      simp only [key, h, transpose_sub, transpose_mul, Matrix.mul_sub, Matrix.sub_mul]
      abel
    · intro X _
      change sympJ r * X.transpose * sympJ r = X ↔ X.transpose * sympJ r + sympJ r * X = 0
      constructor
      · intro h
        have : sympJ r * X = -(X.transpose * sympJ r) := by
          conv_lhs => rw [← h]
          simp only [← Matrix.mul_assoc, JJ]
          simp
        rw [this]; simp
      · intro h
        have : X.transpose * sympJ r = -(sympJ r * X) := eq_neg_of_add_eq_zero_left h
        rw [Matrix.mul_assoc, this, Matrix.mul_neg, ← Matrix.mul_assoc, JJ]
        simp
  · intro r _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro X hX
      have h : X.transpose = -X := hX
      change (thetaD _ X).transpose = -(thetaD _ X)
      simp only [thetaD, transpose_mul, refl_T, h, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    · intro X
      simp only [thetaD, ← Matrix.mul_assoc, refl_sq, Matrix.one_mul]
      rw [Matrix.mul_assoc, refl_sq, Matrix.mul_one]
    · intro X Y
      have h : ∀ A B : Matrix (Fin (2*r+1+1)) (Fin (2*r+1+1)) ℝ,
          thetaD (2*r+1) A * thetaD (2*r+1) B = thetaD (2*r+1) (A * B) := by
        intro A B
        have : thetaD (2*r+1) A * thetaD (2*r+1) B
            = reflMat (2*r+1) * A * (reflMat (2*r+1) * reflMat (2*r+1)) * B * reflMat (2*r+1) := by
          simp only [thetaD, Matrix.mul_assoc]
        rw [this, refl_sq]
        simp [thetaD, Matrix.mul_assoc]
      rw [h, h]
      simp [thetaD, Matrix.mul_sub, Matrix.sub_mul]
    · rw [(dEquiv r).finrank_eq, finrank_so]
      have : 2*r+1-1 = 2*r := by omega
      rw [this, show (2*r+1) * (2*r) = 2 * (r * (2*r+1)) by ring]
      omega
  · intro m hm Hsl
    have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    set i0 : Fin m := ⟨0, by omega⟩ with h0
    set i1 : Fin m := ⟨1, by omega⟩ with h1
    set d : Fin m → ℝ := fun a => (if a = i0 then 1 else 0) - (if a = i1 then 1 else 0) with hd
    have hH : Hsl = diagonal d := by
      ext a b
      simp only [Hsl, corootSl, Matrix.sub_apply, single_apply, diagonal_apply, hd, ← h0, ← h1]
      by_cases hab : a = b
      · subst hab; simp [eq_comm]
      · rw [if_neg hab, if_neg (fun h => hab (h.1.symm.trans h.2)), if_neg (fun h => hab (h.1.symm.trans h.2)), sub_zero]
    have hs : ∑ a, d a = 0 := by simp [hd, Finset.sum_sub_distrib]
    have hq : ∑ a, d a * d a = 2 := by
      have : ∀ a, d a * d a = (if a = i0 then 1 else 0) + (if a = i1 then 1 else 0) := by
        intro a
        simp only [hd]
        by_cases x : a = i0
        · subst x; simp [h01]
        · by_cases y : a = i1
          · subst y; simp [x]
          · simp [x, y]
      simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      norm_num
    have e : ∀ a b, (Hsl a a - Hsl b b)^2 = d a * d a - 2 * d a * d b + d b * d b := by
      intro a b; rw [hH]; simp only [diagonal_apply_eq]; ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs, hq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hH, diagonal_mul_diagonal, trace_diagonal, hq]
    have hq' : ∑ a, d a ^ 2 = 2 := by simpa only [pow_two] using hq
    ring_nf
    rw [← Finset.sum_mul, hq']
    ring_nf
    simp
  · intro m hm Hso
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
    have key : ∀ p : Fin (n+3) × Fin (n+3), p.1 < p.2 →
        ((Hso * (Hso * ((Matrix.single p.1 p.2 1 - Matrix.single p.2 p.1 1) : Matrix (Fin (n+3)) (Fin (n+3)) ℝ) - ((Matrix.single p.1 p.2 1 - Matrix.single p.2 p.1 1) : Matrix (Fin (n+3)) (Fin (n+3)) ℝ) * Hso) - (Hso * ((Matrix.single p.1 p.2 1 - Matrix.single p.2 p.1 1) : Matrix (Fin (n+3)) (Fin (n+3)) ℝ) - ((Matrix.single p.1 p.2 1 - Matrix.single p.2 p.1 1) : Matrix (Fin (n+3)) (Fin (n+3)) ℝ) * Hso) * Hso) p.1 p.2)
        = (Hso * Hso) p.1 p.1 + (Hso * Hso) p.2 p.2 - 2 * (Hso p.1 p.1 * Hso p.2 p.2 - Hso p.1 p.2 * Hso p.1 p.2) := by
      intro p hp
      have h1 : p.1 ≠ p.2 := ne_of_lt hp
      generalize Hso = H
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, ← Matrix.mul_assoc]
      simp only [Matrix.mul_apply (N := H), Matrix.mul_apply (M := H)]
      simp [Matrix.single_apply, Matrix.mul_apply, Finset.sum_sub_distrib, mul_sub, sub_mul, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', h1, h1.symm]
      ring
    rw [Finset.sum_congr rfl (fun p hp => key p (Finset.mem_filter.1 hp).2)]
    have hd : ∀ i, Hso i i = 0 := by
      intro i
      simp only [Hso, corootSo, Matrix.sub_apply, single_apply, Fin.ext_iff]
      split_ifs <;> first | omega | simp
    have hsk : ∀ i j, Hso j i = -Hso i j := by
      intro i j
      simp only [Hso, corootSo, Matrix.sub_apply, single_apply, and_comm]
      ring
    set f : Fin (n+3) → Fin (n+3) → ℝ := fun i j => (Hso * Hso) i i + (Hso * Hso) j j - 2 * (Hso i i * Hso j j - Hso i j * Hso i j) with hf
    have fs : ∀ i j, f i j = f j i := by intro i j; simp only [hf, hsk i j]; ring
    have fd : ∀ i, f i i = 2 * (Hso * Hso) i i := by intro i; simp only [hf, hd]; ring
    have half : 2 * (∑ p ∈ Finset.univ.filter (fun p : Fin (n+3) × Fin (n+3) => p.1 < p.2), f p.1 p.2)
        = (∑ i, ∑ j, f i j) - ∑ i, f i i := by
      have a : ∀ i j, f i j = (if i < j then f i j else 0) + (if j < i then f i j else 0) + (if i = j then f i j else 0) := by
        intro i j
        rcases lt_trichotomy i j with h | h | h
        · simp [h, not_lt.2 h.le, ne_of_lt h]
        · subst h; simp
        · simp [h, not_lt.2 h.le, ne_of_gt h]
      have b : (∑ i, ∑ j, if j < i then f i j else 0) = ∑ i, ∑ j, if i < j then f i j else 0 := by
        rw [Finset.sum_comm]
        simp_rw [fs]
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      conv_rhs => arg 1; arg 2; ext i; arg 2; ext j; rw [a i j]
      simp only [Finset.sum_add_distrib, b, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      ring
    have tr : ∑ i, (Hso * Hso) i i = (Hso * Hso).trace := rfl
    have sq : ∑ i, ∑ j, Hso i j * Hso i j = -(Hso * Hso).trace := by
      have : ∀ i j, Hso i j * Hso i j = -(Hso i j * Hso j i) := by
        intro i j; rw [hsk i j]; ring
      simp [this, Matrix.trace, Matrix.mul_apply]
    have tot : ∑ i, ∑ j, f i j = (2 * ((n:ℝ)+3) - 2) * (Hso * Hso).trace := by
      have : ∀ i j, f i j = (Hso * Hso) i i + (Hso * Hso) j j + 2 * (Hso i j * Hso i j) := by
        intro i j; simp only [hf, hd]; ring
      simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, tr, sq]
      push_cast; ring
    have dg : ∑ i, f i i = 2 * (Hso * Hso).trace := by
      simp only [fd, ← Finset.mul_sum, tr]
    rw [tot, dg] at half
    change ∑ p ∈ Finset.univ.filter (fun p : Fin (n+3) × Fin (n+3) => p.1 < p.2), f p.1 p.2 = _
    push_cast
    linear_combination half / 2
  · intro r hr
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
    simp only [langlandsDual, dualCoxeter, lieDim]
    have a : 2*(s+2)-1 = 2*s+3 := by omega
    have b : 2*(s+2+1)-2 = 2*s+4 := by omega
    have c : 2*(s+2+1)-1 = 2*s+5 := by omega
    have d : (2*s+3+1)^2-1 = (2*s+3)*(2*s+5) := by
      rw [show (2*s+3+1)^2 = (2*s+3)*(2*s+5)+1 by ring]; omega
    rw [a, b, c, d]
    constructor <;> ring
  · intro r hr
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    simp only [langlandsDual, dualCoxeter, lieDim]
    have d : (2*(s+1)+1)^2-1 = 4*(s+1)*(s+2) := by
      rw [show (2*(s+1)+1)^2 = 4*(s+1)*(s+2)+1 by ring]; omega
    rw [d]; ring
  · refine ⟨fun r hr => ?_, by simp [langlandsDual, dualCoxeter, lieDim]⟩
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 3 := ⟨r - 3, by omega⟩
    simp only [langlandsDual, dualCoxeter, lieDim]
    have a : 2*(s+3)-1 = 2*s+5 := by omega
    have d : (2*(s+3)+1)^2-1 = 4*(s+3)*(s+4) := by
      rw [show (2*(s+3)+1)^2 = 4*(s+3)*(s+4)+1 by ring]; omega
    rw [a, d]
    intro h
    nlinarith
