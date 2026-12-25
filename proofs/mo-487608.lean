import OMAStatements.S_mo_487608
import Mathlib

open OMA.S_mo_487608

namespace OMAMo487608Proof

private lemma finrank_range_idemp {k : Type} [Field k] [CharZero k] {n : ℕ}
    (P : Matrix (Fin n) (Fin n) k) (hP : P * P = P) (d : ℕ) (htr : P.trace = (d : k)) :
    Module.finrank k (LinearMap.range P.mulVecLin) = d := by
  let f : (Fin n → k) →ₗ[k] (Fin n → k) := P.mulVecLin
  have hf : f.comp f = f := by
    apply LinearMap.ext; intro v
    change P.mulVec (P.mulVec v) = P.mulVec v
    rw [Matrix.mulVec_mulVec, hP]
  have hcomp : IsCompl (LinearMap.range f) (LinearMap.ker f) := by
    constructor
    · rw [disjoint_iff]; ext v; constructor
      · rintro ⟨⟨x, rfl⟩, hv⟩
        change f (f x) = 0 at hv
        have : f (f x) = f x := congrFun (congrArg DFunLike.coe hf) x
        rw [this] at hv; exact hv
      · intro hv; simp only [Submodule.mem_bot] at hv; rw [hv]; exact ⟨⟨0, map_zero f⟩, map_zero f⟩
    · rw [codisjoint_iff]; ext v; constructor
      · intro _; trivial
      · intro _
        rw [Submodule.mem_sup]
        refine ⟨f v, ⟨v, rfl⟩, v - f v, ?_, by abel⟩
        show f (v - f v) = 0
        rw [map_sub, show f (f v) = f v from congrFun (congrArg DFunLike.coe hf) v, sub_self]
  classical
  let bR := Module.Basis.ofVectorSpace k (LinearMap.range f)
  let bK := Module.Basis.ofVectorSpace k (LinearMap.ker f)
  let b := (bR.prod bK).map (Submodule.prodEquivOfIsCompl _ _ hcomp)
  have htr_f : LinearMap.trace k (Fin n → k) f = P.trace := by
    rw [LinearMap.trace_eq_matrix_trace k (Pi.basisFun k (Fin n)) f]
    simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
      Pi.basisFun_apply, Pi.basisFun_repr, f, Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have htr_b : LinearMap.trace k (Fin n → k) f = (Module.finrank k (LinearMap.range f) : k) := by
    rw [LinearMap.trace_eq_matrix_trace k b f, Matrix.trace]
    rw [Fintype.sum_sum_type]
    have hL : ∀ i, LinearMap.toMatrix b b f (Sum.inl i) (Sum.inl i) = 1 := by
      intro i
      rw [LinearMap.toMatrix_apply]
      have hbi : b (Sum.inl i) = (bR i : Fin n → k) := by
        simp [b, Module.Basis.map_apply, Module.Basis.prod_apply]
      have hfbi : f (b (Sum.inl i)) = b (Sum.inl i) := by
        rw [hbi]; obtain ⟨x, hx⟩ := (bR i).2
        change f (bR i : Fin n → k) = (bR i : Fin n → k)
        rw [← hx]; exact congrFun (congrArg DFunLike.coe hf) x
      rw [hfbi, b.repr_self]; simp
    have hR : ∀ j, LinearMap.toMatrix b b f (Sum.inr j) (Sum.inr j) = 0 := by
      intro j
      rw [LinearMap.toMatrix_apply]
      have hbj : b (Sum.inr j) = (bK j : Fin n → k) := by
        simp [b, Module.Basis.map_apply, Module.Basis.prod_apply]
      have hfbj : f (b (Sum.inr j)) = 0 := by rw [hbj]; exact (bK j).2
      rw [hfbj, map_zero]; simp
    simp only [Matrix.diag_apply, hL, hR, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, mul_zero, Finset.sum_const_zero, add_zero]
    rw [Module.finrank_eq_card_basis bR]
  have heq : (Module.finrank k (LinearMap.range f) : k) = (d : k) := by
    rw [← htr_b, htr_f, htr]
  exact Nat.cast_injective heq

private lemma vogel_universal (k : Type) [Field k] [CharZero k] (α β γ : k)
    (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0) (hαβ : α ≠ β) (hαγ : α ≠ γ) (hβγ : β ≠ γ) :
    (1 + vogelY2 α β γ + vogelY2 β α γ + vogelY2 γ α β = vogelDim α β γ * (vogelDim α β γ + 1) / 2) ∧
    ((4 * (α + β + γ) - 2 * α) * vogelY2 α β γ + (4 * (α + β + γ) - 2 * β) * vogelY2 β α γ +
      (4 * (α + β + γ) - 2 * γ) * vogelY2 γ α β = 2 * (α + β + γ) * vogelDim α β γ * (vogelDim α β γ + 2)) := by
  have h1 : α - β ≠ 0 := sub_ne_zero.mpr hαβ
  have h2 : α - γ ≠ 0 := sub_ne_zero.mpr hαγ
  have h3 : β - γ ≠ 0 := sub_ne_zero.mpr hβγ
  have h4 : β - α ≠ 0 := sub_ne_zero.mpr hαβ.symm
  have h5 : γ - α ≠ 0 := sub_ne_zero.mpr hαγ.symm
  have h6 : γ - β ≠ 0 := sub_ne_zero.mpr hβγ.symm
  constructor
  · unfold vogelY2 vogelDim; field_simp; ring
  · unfold vogelY2 vogelDim; field_simp; ring

private lemma vogel_A (n : ℕ) (hn : 2 ≤ n) :
    let m : ℚ := (n : ℚ) + 1
    vogelDim (-2) 2 m = m ^ 2 - 1 ∧ vogelY2 (-2) 2 m = m ^ 2 * (m + 3) * (m - 1) / 4 ∧
    vogelY2 2 (-2) m = m ^ 2 * (m - 3) * (m + 1) / 4 ∧ vogelY2 m (-2) 2 = m ^ 2 - 1 := by
  intro m
  have hm3 : (3 : ℚ) ≤ m := by
    dsimp [m]
    exact_mod_cast (by omega : 3 ≤ n + 1)
  have hm0 : m ≠ 0 := by linarith
  have hm2 : m - 2 ≠ 0 := by linarith
  have hmp2 : m + 2 ≠ 0 := by linarith
  have hm_n2 : (-2 : ℚ) - m ≠ 0 := by linarith
  have h2_m : (2 : ℚ) - m ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold vogelDim; field_simp [hm0, hm2, hmp2, hm_n2, h2_m]; ring
  · unfold vogelY2; field_simp [hm0, hm2, hmp2, hm_n2, h2_m]; ring
  · unfold vogelY2; field_simp [hm0, hm2, hmp2, hm_n2, h2_m]; ring
  · unfold vogelY2; field_simp [hm0, hm2, hmp2, hm_n2, h2_m]; ring

private lemma vogel_B (n : ℕ) (hn : 3 ≤ n) :
    let m : ℚ := 2 * (n : ℚ) + 1
    vogelDim (-2) 4 (m - 4) = m * (m - 1) / 2 ∧
    vogelY2 (-2) 4 (m - 4) = m * (m + 1) * (m + 2) * (m - 3) / 12 ∧
    vogelY2 4 (-2) (m - 4) = m * (m - 1) * (m - 2) * (m - 3) / 24 ∧
    vogelY2 (m - 4) (-2) 4 = (m + 2) * (m - 1) / 2 := by
  intro m
  have hm7 : (7 : ℚ) ≤ m := by dsimp [m]; exact_mod_cast (by omega : 7 ≤ 2 * n + 1)
  have hne8 : m - 8 ≠ 0 := by
    intro h
    have hmeq : ((2 * n + 1 : ℕ) : ℚ) = (8 : ℚ) := by
      push_cast; dsimp [m] at h; linarith
    have : 2 * n + 1 = 8 := by exact_mod_cast hmeq
    omega
  have hm4 : m - 4 ≠ 0 := by linarith
  have hm2 : m - 2 ≠ 0 := by linarith
  have h8m : (8 : ℚ) - m ≠ 0 := by intro h; exact hne8 (by linarith)
  have h4m4 : (4 : ℚ) - (m - 4) ≠ 0 := by intro h; exact hne8 (by linarith)
  have hn2m4 : (-2 : ℚ) - (m - 4) ≠ 0 := by linarith
  have hq : 16 - m * 10 + m ^ 2 ≠ 0 := by
    have : 16 - m * 10 + m ^ 2 = (m - 2) * (m - 8) := by ring
    rw [this]; exact mul_ne_zero hm2 hne8
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold vogelDim; dsimp only; rw [div_eq_iff (by positivity : (-2 : ℚ) * 4 * (m - 4) ≠ 0)]; ring
  · unfold vogelY2; dsimp only
    have hden : (-2 : ℚ) ^ 2 * (-2 - 4) * (-2 - (m - 4)) * 4 * (m - 4) ≠ 0 := by
      apply mul_ne_zero; apply mul_ne_zero; apply mul_ne_zero; apply mul_ne_zero
      · norm_num
      · norm_num
      · linarith
      · norm_num
      · exact hm4
    rw [div_eq_iff hden]; ring
  · unfold vogelY2; dsimp only
    have hden : (4 : ℚ) ^ 2 * (4 - -2) * (4 - (m - 4)) * (-2) * (m - 4) ≠ 0 := by
      apply mul_ne_zero; apply mul_ne_zero; apply mul_ne_zero; apply mul_ne_zero
      · norm_num
      · norm_num
      · exact h4m4
      · norm_num
      · exact hm4
    rw [div_eq_iff hden]; ring
  · unfold vogelY2; dsimp only
    have hden : (m - 4) ^ 2 * ((m - 4) - (-2)) * ((m - 4) - 4) * (-2) * 4 ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hm4) ?_) ?_) (by norm_num)) (by norm_num)
      · intro hz; linarith
      · intro hz; exact hne8 (by linarith)
    rw [div_eq_iff hden]; ring

private lemma vogel_C (n : ℕ) (hn : 2 ≤ n) :
    let m : ℚ := 2 * (n : ℚ)
    vogelDim (-2) 1 ((n : ℚ) + 2) = m * (m + 1) / 2 ∧
    vogelY2 (-2) 1 ((n : ℚ) + 2) = m * (m + 1) * (m + 2) * (m + 3) / 24 ∧
    vogelY2 1 (-2) ((n : ℚ) + 2) = m * (m - 1) * (m - 2) * (m + 3) / 12 ∧
    vogelY2 ((n : ℚ) + 2) (-2) 1 = (m + 1) * (m - 2) / 2 := by
  intro m
  have hn2 : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have h1 : (n : ℚ) + 2 ≠ 0 := by linarith
  have h2 : (n : ℚ) + 4 ≠ 0 := by linarith
  have h3 : (n : ℚ) + 1 ≠ 0 := by linarith
  have h4 : (-2 : ℚ) - ((n : ℚ) + 2) ≠ 0 := by linarith
  have h5 : (1 : ℚ) - ((n : ℚ) + 2) ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold vogelDim; dsimp [m]; field_simp [h1, h2, h3, h4, h5]; ring
  · unfold vogelY2; dsimp [m]; field_simp [h1, h2, h3, h4, h5]; ring
  · unfold vogelY2; dsimp [m]; field_simp [h1, h2, h3, h4, h5]; ring
  · unfold vogelY2; dsimp [m]
    have hden : ((n : ℚ) + 2) ^ 2 * (((n : ℚ) + 2) - (-2)) * (((n : ℚ) + 2) - 1) * (-2) * 1 ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h1) ?_) ?_) (by norm_num)) (by norm_num) <;>
        intro hz <;> linarith
    rw [div_eq_iff hden]; ring

private lemma vogel_D (n : ℕ) (hn : 5 ≤ n) :
    let m : ℚ := 2 * (n : ℚ)
    vogelDim (-2) 4 (m - 4) = m * (m - 1) / 2 ∧
    vogelY2 (-2) 4 (m - 4) = m * (m + 1) * (m + 2) * (m - 3) / 12 ∧
    vogelY2 4 (-2) (m - 4) = m * (m - 1) * (m - 2) * (m - 3) / 24 ∧
    vogelY2 (m - 4) (-2) 4 = (m + 2) * (m - 1) / 2 := by
  intro m
  have hm10 : (10 : ℚ) ≤ m := by dsimp [m]; exact_mod_cast (by omega : 10 ≤ 2 * n)
  have hm4 : m - 4 ≠ 0 := by linarith
  have hm2 : m - 2 ≠ 0 := by linarith
  have hm8 : m - 8 ≠ 0 := by linarith
  have h8m : (8 : ℚ) - m ≠ 0 := by linarith
  have h4m4 : (4 : ℚ) - (m - 4) ≠ 0 := by linarith
  have hn2m4 : (-2 : ℚ) - (m - 4) ≠ 0 := by linarith
  have hq : 16 - m * 10 + m ^ 2 ≠ 0 := by
    have : 16 - m * 10 + m ^ 2 = (m - 2) * (m - 8) := by ring
    rw [this]; exact mul_ne_zero hm2 hm8
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold vogelDim; dsimp only; field_simp [hm4, hm2, hm8, h8m, h4m4, hn2m4, hq]; ring
  · unfold vogelY2; dsimp only; field_simp [hm4, hm2, hm8, h8m, h4m4, hn2m4, hq]; ring
  · unfold vogelY2; dsimp only; field_simp [hm4, hm2, hm8, h8m, h4m4, hn2m4, hq]; ring
  · unfold vogelY2; dsimp only
    have hden : (m - 4) ^ 2 * ((m - 4) - (-2)) * ((m - 4) - 4) * (-2) * 4 ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hm4) ?_) ?_) (by norm_num)) (by norm_num)
      · intro hz; linarith
      · intro hz; exact hm8 (by linarith)
    rw [div_eq_iff hden]; ring

private lemma vogel_exc :
    vogelDim (-2 : ℚ) (10 / 3) (8 / 3) = 14 ∧ vogelY2 (-2 : ℚ) (10 / 3) (8 / 3) = 77 ∧
    vogelY2 (10 / 3 : ℚ) (-2) (8 / 3) = 27 ∧ vogelY2 (8 / 3 : ℚ) (-2) (10 / 3) = 0 ∧
    vogelDim (-2 : ℚ) 5 6 = 52 ∧ vogelY2 (-2 : ℚ) 5 6 = 1053 ∧
    vogelY2 (5 : ℚ) (-2) 6 = 324 ∧ vogelY2 (6 : ℚ) (-2) 5 = 0 ∧
    vogelDim (-2 : ℚ) 6 8 = 78 ∧ vogelY2 (-2 : ℚ) 6 8 = 2430 ∧
    vogelY2 (6 : ℚ) (-2) 8 = 650 ∧ vogelY2 (8 : ℚ) (-2) 6 = 0 ∧
    vogelDim (-2 : ℚ) 8 12 = 133 ∧ vogelY2 (-2 : ℚ) 8 12 = 7371 ∧
    vogelY2 (8 : ℚ) (-2) 12 = 1539 ∧ vogelY2 (12 : ℚ) (-2) 8 = 0 ∧
    vogelDim (-2 : ℚ) 12 20 = 248 ∧ vogelY2 (-2 : ℚ) 12 20 = 27000 ∧
    vogelY2 (12 : ℚ) (-2) 20 = 3875 ∧ vogelY2 (20 : ℚ) (-2) 12 = 0 := by
  norm_num [vogelDim, vogelY2]

/-! ### `sl_2` concrete Casimir on `Sym^2(sl_2)` -/

private def c2_2Z (i j : Fin 6) : ℤ :=
  match i.val, j.val with
  | 0, 0 => 12 | 1, 1 => 4 | 1, 5 => -16 | 2, 2 => 12 | 3, 3 => 12
  | 4, 4 => 12 | 5, 1 => -2 | 5, 5 => 8 | _, _ => 0

private def ad2Z (a i j : Fin 3) : ℤ :=
  match a.val, i.val, j.val with
  | 0, 0, 2 => -2 | 0, 2, 1 => 1
  | 1, 1, 2 => 2 | 1, 2, 0 => -1
  | 2, 0, 0 => 2 | 2, 1, 1 => -2
  | _, _, _ => 0

private def sl2BasisZ (a : Fin 3) (i j : Fin 2) : ℤ :=
  match a.val, i.val, j.val with
  | 0, 0, 1 => 1 | 1, 1, 0 => 1 | 2, 0, 0 => 1 | 2, 1, 1 => -1 | _, _, _ => 0

private def sl2Ginv2Z (i j : Fin 3) : ℤ :=
  match i.val, j.val with
  | 0, 1 => 2 | 1, 0 => 2 | 2, 2 => 1 | _, _ => 0

private def sl3BasisZ (a : Fin 8) (i j : Fin 3) : ℤ :=
  match a.val, i.val, j.val with
  | 0, 0, 1 => 1 | 1, 1, 2 => 1 | 2, 0, 2 => 1
  | 3, 1, 0 => 1 | 4, 2, 1 => 1 | 5, 2, 0 => 1
  | 6, 0, 0 => 1 | 6, 1, 1 => -1
  | 7, 1, 1 => 1 | 7, 2, 2 => -1
  | _, _, _ => 0

private def sl3Ginv3Z (i j : Fin 8) : ℤ :=
  match i.val, j.val with
  | 0, 3 => 3 | 1, 4 => 3 | 2, 5 => 3 | 3, 0 => 3 | 4, 1 => 3 | 5, 2 => 3
  | 6, 6 => 2 | 6, 7 => 1 | 7, 6 => 1 | 7, 7 => 2 | _, _ => 0

private lemma sl2_all (k : Type) [Field k] [CharZero k] :
    (Matrix.of (fun i j : Fin 3 => ((sl2Basis (k := k) i * sl2Basis j).trace)) * sl2Ginv = 1) ∧
    (sl2SymC2 (k := k) * (sl2SymC2 - (12 : k) • 1) = 0) ∧
    (∀ a : Fin 3, sl2SymC2 (k := k) * sl2SymAd a = sl2SymAd a * sl2SymC2) ∧
    ((sl2SymC2 (k := k)).trace = 60) ∧
    (Module.finrank k (LinearMap.range ((1 - (1 / 12 : k) • sl2SymC2 (k := k)).mulVecLin)) = 1 ∧
     Module.finrank k (LinearMap.range (((1 / 12 : k) • sl2SymC2 (k := k)).mulVecLin)) = 5) := by
  have hB2 : ∀ (a : Fin 3) (p q : Fin 2), sl2Basis (k := k) a p q = (sl2BasisZ a p q : k) := by
    intro a p q; fin_cases a <;> fin_cases p <;> fin_cases q <;> simp [sl2Basis, sl2BasisZ]
  have hG2inv : ∀ i j : Fin 3, sl2Ginv (k := k) i j = (sl2Ginv2Z i j : k) / 2 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [sl2Ginv, sl2Ginv2Z] <;> norm_num
  have hG : Matrix.of (fun i j : Fin 3 => ((sl2Basis (k := k) i * sl2Basis j).trace)) * sl2Ginv = 1 := by
    have hGZ : ∀ i j : Fin 3,
        ∑ m : Fin 3, (∑ p : Fin 2, ∑ q : Fin 2, sl2BasisZ i p q * sl2BasisZ m q p) * sl2Ginv2Z m j =
        if i = j then 2 else 0 := by decide
    apply Matrix.ext; intro i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.trace, Matrix.diag_apply, Matrix.one_apply,
      hB2, hG2inv, ← mul_div_assoc, ← Finset.sum_div]
    have hcast : (∑ m : Fin 3, (∑ p : Fin 2, ∑ q : Fin 2, (sl2BasisZ i p q : k) * (sl2BasisZ m q p : k)) *
        (sl2Ginv2Z m j : k)) = ((if i = j then 2 else 0 : ℤ) : k) := by
      exact_mod_cast hGZ i j
    rw [hcast]; split_ifs <;> norm_num
  have hAd : ∀ a i j : Fin 3, sl2Ad (k := k) a i j = (ad2Z a i j : k) := by
    have hAdZ : ∀ a i j : Fin 3,
        ∑ m : Fin 3, sl2Ginv2Z i m *
          (∑ p : Fin 2, ∑ q : Fin 2,
            (∑ s : Fin 2, (sl2BasisZ a p s * sl2BasisZ j s q - sl2BasisZ j p s * sl2BasisZ a s q)) *
            sl2BasisZ m q p) = 2 * ad2Z a i j := by decide
    intro a i j
    unfold sl2Ad
    simp only [Matrix.of_apply, Matrix.trace, Matrix.diag_apply, Matrix.sub_apply, Matrix.mul_apply,
      hB2, hG2inv, div_mul_eq_mul_div, ← Finset.sum_div]
    have hcast : (∑ m : Fin 3, (sl2Ginv2Z i m : k) *
        ∑ p : Fin 2, ∑ q : Fin 2,
          ((∑ s : Fin 2, (sl2BasisZ a p s : k) * (sl2BasisZ j s q : k)) -
           (∑ s : Fin 2, (sl2BasisZ j p s : k) * (sl2BasisZ a s q : k))) *
          (sl2BasisZ m q p : k)) = (2 : k) * (ad2Z a i j : k) := by
      have := congrArg (Int.cast (R := k)) (hAdZ a i j)
      simpa only [Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_ofNat, Finset.sum_sub_distrib] using this
    rw [hcast]
    have h2 : (2 : k) ≠ 0 := by norm_num
    field_simp [h2]
  let sad2Z : Fin 3 → Fin 6 → Fin 6 → ℤ := fun a row col =>
    let (i, j) := sym2Pair col
    let (u, v) := sym2Pair row
    (∑ r : Fin 3, if (min r j, max r j) = (u, v) then ad2Z a r i else 0) +
    (∑ s : Fin 3, if (min i s, max i s) = (u, v) then ad2Z a s j else 0)
  have hSAd : ∀ (a : Fin 3) (i j : Fin 6), sl2SymAd (k := k) a i j = (sad2Z a i j : k) := by
    intro a i j; unfold sl2SymAd
    simp only [Matrix.of_apply, hAd, sad2Z, Int.cast_add, Int.cast_sum, apply_ite (Int.cast (R := k)), Int.cast_zero]
  have hC2_2Z : ∀ i j : Fin 6,
      2 * ((∑ m : Fin 6, sad2Z 0 i m * sad2Z 1 m j) + (∑ m : Fin 6, sad2Z 1 i m * sad2Z 0 m j)) +
      (∑ m : Fin 6, sad2Z 2 i m * sad2Z 2 m j) = 2 * c2_2Z i j := by decide
  have hC2 : ∀ i j : Fin 6, sl2SymC2 (k := k) i j = (c2_2Z i j : k) := by
    intro i j
    unfold sl2SymC2
    simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, hSAd,
      Fin.sum_univ_three, sl2Ginv, Matrix.of_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.val_zero, Fin.val_one, Fin.val_two]
    have hZ : (2 : k) * ((∑ m : Fin 6, (sad2Z 0 i m : k) * (sad2Z 1 m j : k)) +
        (∑ m : Fin 6, (sad2Z 1 i m : k) * (sad2Z 0 m j : k))) +
        (∑ m : Fin 6, (sad2Z 2 i m : k) * (sad2Z 2 m j : k)) = 2 * (c2_2Z i j : k) := by
      exact_mod_cast hC2_2Z i j
    have h2ne : (2 : k) ≠ 0 := by norm_num
    simp only [one_mul, zero_mul, add_zero, zero_add, Finset.sum_const_zero] at hZ ⊢
    rw [show (1 / 2 : k) = 2⁻¹ by norm_num]
    rw [show (2 : k)⁻¹ * (∑ x : Fin 6, (sad2Z 2 i x : k) * (sad2Z 2 x j : k)) =
        (∑ x : Fin 6, (sad2Z 2 i x : k) * (sad2Z 2 x j : k)) / 2 by ring]
    field_simp [h2ne]; linear_combination hZ
  have hsq : sl2SymC2 (k := k) * (sl2SymC2 - (12 : k) • 1) = 0 := by
    ext i j; simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, hC2, Matrix.zero_apply]
    have hZ : ∀ i j : Fin 6, ∑ m : Fin 6, c2_2Z i m * (c2_2Z m j - if m = j then 12 else 0) = 0 := by decide
    have := congrArg (Int.cast (R := k)) (hZ i j)
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_sub, apply_ite (Int.cast (R := k)), Int.cast_ofNat, Int.cast_zero, mul_ite, mul_one, mul_zero] using this
  have hcomm : ∀ a : Fin 3, sl2SymC2 (k := k) * sl2SymAd a = sl2SymAd a * sl2SymC2 := by
    intro a; ext i j; simp only [Matrix.mul_apply, hC2, hSAd]
    have hZ : ∀ a : Fin 3, ∀ i j : Fin 6, ∑ m : Fin 6, c2_2Z i m * sad2Z a m j = ∑ m : Fin 6, sad2Z a i m * c2_2Z m j := by decide
    have := congrArg (Int.cast (R := k)) (hZ a i j)
    simpa only [Int.cast_sum, Int.cast_mul] using this
  have htr : (sl2SymC2 (k := k)).trace = 60 := by
    simp only [Matrix.trace, Matrix.diag_apply, hC2]
    have hZ : ∑ i : Fin 6, c2_2Z i i = 60 := by decide
    exact_mod_cast hZ
  have hP0_id : (1 - (1 / 12 : k) • sl2SymC2 (k := k)) * (1 - (1 / 12 : k) • sl2SymC2) = 1 - (1 / 12 : k) • sl2SymC2 := by
    have h12 : (12 : k) ≠ 0 := by norm_num
    have hcsq : sl2SymC2 (k := k) * sl2SymC2 = (12 : k) • sl2SymC2 := by
      have h := hsq; rw [mul_sub, mul_smul_comm, mul_one, sub_eq_zero] at h; exact h
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, one_mul,
      mul_smul_comm, hcsq, smul_smul, smul_smul]
    simp only [show (1 / 12 : k) * (1 / 12 : k) * 12 = 1 / 12 by field_simp]; abel
  have hP12_id : ((1 / 12 : k) • sl2SymC2 (k := k)) * ((1 / 12 : k) • sl2SymC2) = (1 / 12 : k) • sl2SymC2 := by
    have hcsq : sl2SymC2 (k := k) * sl2SymC2 = (12 : k) • sl2SymC2 := by
      have h := hsq; rw [mul_sub, mul_smul_comm, mul_one, sub_eq_zero] at h; exact h
    rw [smul_mul_smul_comm, hcsq, smul_smul]
    congr 1; field_simp
  have htr0 : (1 - (1 / 12 : k) • sl2SymC2 (k := k)).trace = (1 : k) := by
    rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, Matrix.trace_smul, smul_eq_mul, htr]; norm_num
  have htr12 : ((1 / 12 : k) • sl2SymC2 (k := k)).trace = (5 : k) := by
    rw [Matrix.trace_smul, smul_eq_mul, htr]; norm_num
  exact ⟨hG, hsq, hcomm, htr, finrank_range_idemp _ hP0_id 1 (by simpa using htr0), finrank_range_idemp _ hP12_id 5 (by simpa using htr12)⟩

/-! ### `sl_3` concrete Casimir on `Sym^2(sl_3)` (dimension `36 = 1 + 8 + 27`) -/

private def spLookup (xs : List (Fin 36 × ℤ)) (j : Fin 36) : ℤ :=
  match xs with
  | [] => 0
  | (c, v) :: t => if c = j then v else spLookup t j

private def c2Row (i : Fin 36) : List (Fin 36 × ℤ) :=
  match i.val with
  | 0 => [(0, 16)]
  | 1 => [(1, 10), (19, -6), (20, 6)]
  | 2 => [(2, 16)]
  | 3 => [(3, 8), (11, -2), (18, -2), (33, -16), (34, 8), (35, -4)]
  | 4 => [(4, 16)]
  | 5 => [(5, 10), (28, 6)]
  | 6 => [(6, 16), (7, -2), (17, -2)]
  | 7 => [(7, 12), (17, -4)]
  | 8 => [(8, 16)]
  | 9 => [(9, 16)]
  | 10 => [(10, 16)]
  | 11 => [(3, -2), (11, 8), (18, -2), (33, -4), (34, 8), (35, -16)]
  | 12 => [(12, 10), (25, -6)]
  | 13 => [(13, 12), (16, 4)]
  | 14 => [(13, -2), (14, 16), (16, 2)]
  | 15 => [(15, 16)]
  | 16 => [(13, 6), (16, 10)]
  | 17 => [(7, -6), (17, 10)]
  | 18 => [(3, -2), (11, -2), (18, 8), (33, -4), (34, -4), (35, -4)]
  | 19 => [(1, -2), (19, 14), (20, 2)]
  | 20 => [(1, 2), (19, 2), (20, 14)]
  | 21 => [(21, 16)]
  | 22 => [(22, 10), (31, -6), (32, 6)]
  | 23 => [(23, 16)]
  | 24 => [(12, -2), (24, 16), (25, -2)]
  | 25 => [(12, -4), (25, 12)]
  | 26 => [(26, 16)]
  | 27 => [(27, 16)]
  | 28 => [(5, 4), (28, 12)]
  | 29 => [(5, 2), (28, -2), (29, 16)]
  | 30 => [(30, 16)]
  | 31 => [(22, -2), (31, 14), (32, 2)]
  | 32 => [(22, 2), (31, 2), (32, 14)]
  | 33 => [(3, -2), (18, -2), (33, 12)]
  | 34 => [(18, -4), (34, 12)]
  | 35 => [(11, -2), (18, -2), (35, 12)]
  | _ => []

private def c2Z (i j : Fin 36) : ℤ := spLookup (c2Row i) j

private def ad3List (a : Fin 8) : List (Fin 8 × Fin 8 × ℤ) :=
  match a.val with
  | 0 => [(0, 6, -2), (0, 7, 1), (2, 1, 1), (4, 5, -1), (6, 3, 1)]
  | 1 => [(1, 6, 1), (1, 7, -2), (2, 0, -1), (3, 5, 1), (7, 4, 1)]
  | 2 => [(0, 4, 1), (1, 3, -1), (2, 6, -1), (2, 7, -1), (6, 5, 1), (7, 5, 1)]
  | 3 => [(1, 2, 1), (3, 6, 2), (3, 7, -1), (5, 4, -1), (6, 0, -1)]
  | 4 => [(0, 2, -1), (4, 6, -1), (4, 7, 2), (5, 3, 1), (7, 1, -1)]
  | 5 => [(3, 1, -1), (4, 0, 1), (5, 6, 1), (5, 7, 1), (6, 2, -1), (7, 2, -1)]
  | 6 => [(0, 0, 2), (1, 1, -1), (2, 2, 1), (3, 3, -2), (4, 4, 1), (5, 5, -1)]
  | 7 => [(0, 0, -1), (1, 1, 2), (2, 2, 1), (3, 3, 1), (4, 4, -2), (5, 5, -1)]
  | _ => []

private def adLookup (xs : List (Fin 8 × Fin 8 × ℤ)) (i j : Fin 8) : ℤ :=
  match xs with
  | [] => 0
  | (r, c, v) :: t => if r = i ∧ c = j then v else adLookup t i j
private def ad3Z (a i j : Fin 8) : ℤ := adLookup (ad3List a) i j

private def ginv3List (a : Fin 8) : List (Fin 8 × ℤ) :=
  match a.val with
  | 0 => [(3, 3)]
  | 1 => [(4, 3)]
  | 2 => [(5, 3)]
  | 3 => [(0, 3)]
  | 4 => [(1, 3)]
  | 5 => [(2, 3)]
  | 6 => [(6, 2), (7, 1)]
  | 7 => [(6, 1), (7, 2)]
  | _ => []

private def sad3Col (a : Fin 8) (j : Fin 36) : List (Fin 36 × ℤ) :=
  match a.val with
  | 0 =>
    match j.val with
    | 0 => []
    | 1 => [(2, 1)]
    | 2 => []
    | 3 => [(6, 1)]
    | 4 => []
    | 5 => [(4, -1)]
    | 6 => [(0, -2)]
    | 7 => [(0, 1)]
    | 8 => [(9, 2)]
    | 9 => [(15, 1)]
    | 10 => [(13, 1), (16, 1)]
    | 11 => [(17, 1)]
    | 12 => [(11, -1), (18, 1)]
    | 13 => [(1, -2), (19, 1)]
    | 14 => [(1, 1), (20, 1)]
    | 15 => []
    | 16 => [(19, 1)]
    | 17 => []
    | 18 => [(17, -1)]
    | 19 => [(2, -2)]
    | 20 => [(2, 1)]
    | 21 => [(24, 2)]
    | 22 => [(28, 1)]
    | 23 => [(22, -1), (31, 1)]
    | 24 => [(3, -2), (33, 1)]
    | 25 => [(3, 1), (34, 1)]
    | 26 => []
    | 27 => [(26, -1)]
    | 28 => [(4, -2)]
    | 29 => [(4, 1)]
    | 30 => [(27, -2)]
    | 31 => [(5, -2), (28, -1)]
    | 32 => [(5, 1), (29, -1)]
    | 33 => [(6, -4)]
    | 34 => [(6, 1), (7, -2)]
    | 35 => [(7, 2)]
    | _ => []
  | 1 =>
    match j.val with
    | 0 => [(2, -2)]
    | 1 => [(9, -1)]
    | 2 => [(15, -1)]
    | 3 => [(16, -1)]
    | 4 => [(7, 1), (17, -1)]
    | 5 => [(3, 1), (18, -1)]
    | 6 => [(1, 1), (19, -1)]
    | 7 => [(1, -2), (20, -1)]
    | 8 => []
    | 9 => []
    | 10 => []
    | 11 => [(14, 1)]
    | 12 => [(10, 1)]
    | 13 => [(8, 1)]
    | 14 => [(8, -2)]
    | 15 => []
    | 16 => []
    | 17 => [(20, 1)]
    | 18 => [(16, 1)]
    | 19 => [(9, 1)]
    | 20 => [(9, -2)]
    | 21 => []
    | 22 => [(25, 1)]
    | 23 => [(21, 1)]
    | 24 => [(10, 1)]
    | 25 => [(10, -2)]
    | 26 => [(29, 2)]
    | 27 => [(22, 1), (32, 1)]
    | 28 => [(11, 1), (34, 1)]
    | 29 => [(11, -2), (35, 1)]
    | 30 => [(23, 2)]
    | 31 => [(12, 1), (24, 1)]
    | 32 => [(12, -2), (25, 1)]
    | 33 => [(13, 2)]
    | 34 => [(13, -2), (14, 1)]
    | 35 => [(14, -4)]
    | _ => []
  | 2 =>
    match j.val with
    | 0 => []
    | 1 => []
    | 2 => []
    | 3 => [(1, -1)]
    | 4 => [(0, 1)]
    | 5 => [(6, 1), (7, 1)]
    | 6 => [(2, -1)]
    | 7 => [(2, -1)]
    | 8 => []
    | 9 => []
    | 10 => [(8, -1)]
    | 11 => [(1, 1)]
    | 12 => [(13, 1), (14, 1)]
    | 13 => [(9, -1)]
    | 14 => [(9, -1)]
    | 15 => []
    | 16 => [(9, -1)]
    | 17 => [(2, 1)]
    | 18 => [(19, 1), (20, 1)]
    | 19 => [(15, -1)]
    | 20 => [(15, -1)]
    | 21 => [(10, -2)]
    | 22 => [(3, 1), (11, -1)]
    | 23 => [(12, -1), (24, 1), (25, 1)]
    | 24 => [(13, -1), (16, -1)]
    | 25 => [(14, -1), (16, -1)]
    | 26 => [(4, 2)]
    | 27 => [(5, 1), (28, 1), (29, 1)]
    | 28 => [(6, 1), (17, -1)]
    | 29 => [(7, 1), (17, -1)]
    | 30 => [(31, 2), (32, 2)]
    | 31 => [(18, -1), (33, 1), (34, 1)]
    | 32 => [(18, -1), (34, 1), (35, 1)]
    | 33 => [(19, -2)]
    | 34 => [(19, -1), (20, -1)]
    | 35 => [(20, -2)]
    | _ => []
  | 3 =>
    match j.val with
    | 0 => [(6, -2)]
    | 1 => [(13, -1)]
    | 2 => [(1, 1), (19, -1)]
    | 3 => [(24, -1)]
    | 4 => [(5, -1), (28, -1)]
    | 5 => [(31, -1)]
    | 6 => [(3, 2), (33, -1)]
    | 7 => [(3, -1), (34, -1)]
    | 8 => []
    | 9 => [(8, 1)]
    | 10 => []
    | 11 => [(12, -1)]
    | 12 => []
    | 13 => [(10, 2)]
    | 14 => [(10, -1)]
    | 15 => [(9, 2)]
    | 16 => [(10, 1)]
    | 17 => [(11, 1), (18, -1)]
    | 18 => [(12, 1)]
    | 19 => [(13, 1), (16, 2)]
    | 20 => [(14, 1), (16, -1)]
    | 21 => []
    | 22 => [(23, -1)]
    | 23 => []
    | 24 => [(21, 2)]
    | 25 => [(21, -1)]
    | 26 => [(27, -2)]
    | 27 => [(30, -1)]
    | 28 => [(22, 2), (31, -1)]
    | 29 => [(22, -1), (32, -1)]
    | 30 => []
    | 31 => [(23, 2)]
    | 32 => [(23, -1)]
    | 33 => [(24, 4)]
    | 34 => [(24, -1), (25, 2)]
    | 35 => [(25, -2)]
    | _ => []
  | 4 =>
    match j.val with
    | 0 => []
    | 1 => [(7, -1)]
    | 2 => [(0, -1)]
    | 3 => [(5, 1)]
    | 4 => []
    | 5 => []
    | 6 => [(4, -1)]
    | 7 => [(4, 2)]
    | 8 => [(14, -2)]
    | 9 => [(1, -1), (20, -1)]
    | 10 => [(12, 1), (25, -1)]
    | 11 => [(29, -1)]
    | 12 => [(32, -1)]
    | 13 => [(11, -1), (34, -1)]
    | 14 => [(11, 2), (35, -1)]
    | 15 => [(2, -2)]
    | 16 => [(3, -1), (18, 1)]
    | 17 => [(4, -1)]
    | 18 => [(5, -1)]
    | 19 => [(6, -1), (17, -1)]
    | 20 => [(7, -1), (17, 2)]
    | 21 => [(23, 2)]
    | 22 => [(27, 1)]
    | 23 => [(30, 1)]
    | 24 => [(22, -1), (31, 1)]
    | 25 => [(22, 2), (32, 1)]
    | 26 => []
    | 27 => []
    | 28 => [(26, -1)]
    | 29 => [(26, 2)]
    | 30 => []
    | 31 => [(27, -1)]
    | 32 => [(27, 2)]
    | 33 => [(28, -2)]
    | 34 => [(28, 2), (29, -1)]
    | 35 => [(29, 4)]
    | _ => []
  | 5 =>
    match j.val with
    | 0 => [(4, 2)]
    | 1 => [(3, -1), (11, 1)]
    | 2 => [(6, -1), (7, -1), (17, 1)]
    | 3 => [(22, 1)]
    | 4 => [(26, 1)]
    | 5 => [(27, 1)]
    | 6 => [(5, 1), (28, 1)]
    | 7 => [(5, 1), (29, 1)]
    | 8 => [(10, -2)]
    | 9 => [(13, -1), (14, -1), (16, -1)]
    | 10 => [(21, -1)]
    | 11 => [(22, -1)]
    | 12 => [(23, -1)]
    | 13 => [(12, 1), (24, -1)]
    | 14 => [(12, 1), (25, -1)]
    | 15 => [(19, -2), (20, -2)]
    | 16 => [(24, -1), (25, -1)]
    | 17 => [(28, -1), (29, -1)]
    | 18 => [(31, -1), (32, -1)]
    | 19 => [(18, 1), (33, -1), (34, -1)]
    | 20 => [(18, 1), (34, -1), (35, -1)]
    | 21 => []
    | 22 => []
    | 23 => []
    | 24 => [(23, 1)]
    | 25 => [(23, 1)]
    | 26 => []
    | 27 => []
    | 28 => [(27, 1)]
    | 29 => [(27, 1)]
    | 30 => []
    | 31 => [(30, 1)]
    | 32 => [(30, 1)]
    | 33 => [(31, 2)]
    | 34 => [(31, 1), (32, 1)]
    | 35 => [(32, 2)]
    | _ => []
  | 6 =>
    match j.val with
    | 0 => [(0, 4)]
    | 1 => [(1, 1)]
    | 2 => [(2, 3)]
    | 3 => []
    | 4 => [(4, 3)]
    | 5 => [(5, 1)]
    | 6 => [(6, 2)]
    | 7 => [(7, 2)]
    | 8 => [(8, -2)]
    | 9 => []
    | 10 => [(10, -3)]
    | 11 => []
    | 12 => [(12, -2)]
    | 13 => [(13, -1)]
    | 14 => [(14, -1)]
    | 15 => [(15, 2)]
    | 16 => [(16, -1)]
    | 17 => [(17, 2)]
    | 18 => []
    | 19 => [(19, 1)]
    | 20 => [(20, 1)]
    | 21 => [(21, -4)]
    | 22 => [(22, -1)]
    | 23 => [(23, -3)]
    | 24 => [(24, -2)]
    | 25 => [(25, -2)]
    | 26 => [(26, 2)]
    | 27 => []
    | 28 => [(28, 1)]
    | 29 => [(29, 1)]
    | 30 => [(30, -2)]
    | 31 => [(31, -1)]
    | 32 => [(32, -1)]
    | 33 => []
    | 34 => []
    | 35 => []
    | _ => []
  | 7 =>
    match j.val with
    | 0 => [(0, -2)]
    | 1 => [(1, 1)]
    | 2 => []
    | 3 => []
    | 4 => [(4, -3)]
    | 5 => [(5, -2)]
    | 6 => [(6, -1)]
    | 7 => [(7, -1)]
    | 8 => [(8, 4)]
    | 9 => [(9, 3)]
    | 10 => [(10, 3)]
    | 11 => []
    | 12 => [(12, 1)]
    | 13 => [(13, 2)]
    | 14 => [(14, 2)]
    | 15 => [(15, 2)]
    | 16 => [(16, 2)]
    | 17 => [(17, -1)]
    | 18 => []
    | 19 => [(19, 1)]
    | 20 => [(20, 1)]
    | 21 => [(21, 2)]
    | 22 => [(22, -1)]
    | 23 => []
    | 24 => [(24, 1)]
    | 25 => [(25, 1)]
    | 26 => [(26, -4)]
    | 27 => [(27, -3)]
    | 28 => [(28, -2)]
    | 29 => [(29, -2)]
    | 30 => [(30, -2)]
    | 31 => [(31, -1)]
    | 32 => [(32, -1)]
    | 33 => []
    | 34 => []
    | 35 => []
    | _ => []
  | _ => []

private def sad3Row (a : Fin 8) (i : Fin 36) : List (Fin 36 × ℤ) :=
  match a.val with
  | 0 =>
    match i.val with
    | 0 => [(6, -2), (7, 1)]
    | 1 => [(13, -2), (14, 1)]
    | 2 => [(1, 1), (19, -2), (20, 1)]
    | 3 => [(24, -2), (25, 1)]
    | 4 => [(5, -1), (28, -2), (29, 1)]
    | 5 => [(31, -2), (32, 1)]
    | 6 => [(3, 1), (33, -4), (34, 1)]
    | 7 => [(34, -2), (35, 2)]
    | 8 => []
    | 9 => [(8, 2)]
    | 10 => []
    | 11 => [(12, -1)]
    | 12 => []
    | 13 => [(10, 1)]
    | 14 => []
    | 15 => [(9, 1)]
    | 16 => [(10, 1)]
    | 17 => [(11, 1), (18, -1)]
    | 18 => [(12, 1)]
    | 19 => [(13, 1), (16, 1)]
    | 20 => [(14, 1)]
    | 21 => []
    | 22 => [(23, -1)]
    | 23 => []
    | 24 => [(21, 2)]
    | 25 => []
    | 26 => [(27, -1)]
    | 27 => [(30, -2)]
    | 28 => [(22, 1), (31, -1)]
    | 29 => [(32, -1)]
    | 30 => []
    | 31 => [(23, 1)]
    | 32 => []
    | 33 => [(24, 1)]
    | 34 => [(25, 1)]
    | 35 => []
    | _ => []
  | 1 =>
    match i.val with
    | 0 => []
    | 1 => [(6, 1), (7, -2)]
    | 2 => [(0, -2)]
    | 3 => [(5, 1)]
    | 4 => []
    | 5 => []
    | 6 => []
    | 7 => [(4, 1)]
    | 8 => [(13, 1), (14, -2)]
    | 9 => [(1, -1), (19, 1), (20, -2)]
    | 10 => [(12, 1), (24, 1), (25, -2)]
    | 11 => [(28, 1), (29, -2)]
    | 12 => [(31, 1), (32, -2)]
    | 13 => [(33, 2), (34, -2)]
    | 14 => [(11, 1), (34, 1), (35, -4)]
    | 15 => [(2, -1)]
    | 16 => [(3, -1), (18, 1)]
    | 17 => [(4, -1)]
    | 18 => [(5, -1)]
    | 19 => [(6, -1)]
    | 20 => [(7, -1), (17, 1)]
    | 21 => [(23, 1)]
    | 22 => [(27, 1)]
    | 23 => [(30, 2)]
    | 24 => [(31, 1)]
    | 25 => [(22, 1), (32, 1)]
    | 26 => []
    | 27 => []
    | 28 => []
    | 29 => [(26, 2)]
    | 30 => []
    | 31 => []
    | 32 => [(27, 1)]
    | 33 => []
    | 34 => [(28, 1)]
    | 35 => [(29, 1)]
    | _ => []
  | 2 =>
    match i.val with
    | 0 => [(4, 1)]
    | 1 => [(3, -1), (11, 1)]
    | 2 => [(6, -1), (7, -1), (17, 1)]
    | 3 => [(22, 1)]
    | 4 => [(26, 2)]
    | 5 => [(27, 1)]
    | 6 => [(5, 1), (28, 1)]
    | 7 => [(5, 1), (29, 1)]
    | 8 => [(10, -1)]
    | 9 => [(13, -1), (14, -1), (16, -1)]
    | 10 => [(21, -2)]
    | 11 => [(22, -1)]
    | 12 => [(23, -1)]
    | 13 => [(12, 1), (24, -1)]
    | 14 => [(12, 1), (25, -1)]
    | 15 => [(19, -1), (20, -1)]
    | 16 => [(24, -1), (25, -1)]
    | 17 => [(28, -1), (29, -1)]
    | 18 => [(31, -1), (32, -1)]
    | 19 => [(18, 1), (33, -2), (34, -1)]
    | 20 => [(18, 1), (34, -1), (35, -2)]
    | 21 => []
    | 22 => []
    | 23 => []
    | 24 => [(23, 1)]
    | 25 => [(23, 1)]
    | 26 => []
    | 27 => []
    | 28 => [(27, 1)]
    | 29 => [(27, 1)]
    | 30 => []
    | 31 => [(30, 2)]
    | 32 => [(30, 2)]
    | 33 => [(31, 1)]
    | 34 => [(31, 1), (32, 1)]
    | 35 => [(32, 1)]
    | _ => []
  | 3 =>
    match i.val with
    | 0 => []
    | 1 => [(2, 1)]
    | 2 => []
    | 3 => [(6, 2), (7, -1)]
    | 4 => []
    | 5 => [(4, -1)]
    | 6 => [(0, -2)]
    | 7 => []
    | 8 => [(9, 1)]
    | 9 => [(15, 2)]
    | 10 => [(13, 2), (14, -1), (16, 1)]
    | 11 => [(17, 1)]
    | 12 => [(11, -1), (18, 1)]
    | 13 => [(1, -1), (19, 1)]
    | 14 => [(20, 1)]
    | 15 => []
    | 16 => [(19, 2), (20, -1)]
    | 17 => []
    | 18 => [(17, -1)]
    | 19 => [(2, -1)]
    | 20 => []
    | 21 => [(24, 2), (25, -1)]
    | 22 => [(28, 2), (29, -1)]
    | 23 => [(22, -1), (31, 2), (32, -1)]
    | 24 => [(3, -1), (33, 4), (34, -1)]
    | 25 => [(34, 2), (35, -2)]
    | 26 => []
    | 27 => [(26, -2)]
    | 28 => [(4, -1)]
    | 29 => []
    | 30 => [(27, -1)]
    | 31 => [(5, -1), (28, -1)]
    | 32 => [(29, -1)]
    | 33 => [(6, -1)]
    | 34 => [(7, -1)]
    | 35 => []
    | _ => []
  | 4 =>
    match i.val with
    | 0 => [(2, -1)]
    | 1 => [(9, -1)]
    | 2 => [(15, -2)]
    | 3 => [(16, -1)]
    | 4 => [(6, -1), (7, 2), (17, -1)]
    | 5 => [(3, 1), (18, -1)]
    | 6 => [(19, -1)]
    | 7 => [(1, -1), (20, -1)]
    | 8 => []
    | 9 => []
    | 10 => []
    | 11 => [(13, -1), (14, 2)]
    | 12 => [(10, 1)]
    | 13 => []
    | 14 => [(8, -2)]
    | 15 => []
    | 16 => []
    | 17 => [(19, -1), (20, 2)]
    | 18 => [(16, 1)]
    | 19 => []
    | 20 => [(9, -1)]
    | 21 => []
    | 22 => [(24, -1), (25, 2)]
    | 23 => [(21, 2)]
    | 24 => []
    | 25 => [(10, -1)]
    | 26 => [(28, -1), (29, 2)]
    | 27 => [(22, 1), (31, -1), (32, 2)]
    | 28 => [(33, -2), (34, 2)]
    | 29 => [(11, -1), (34, -1), (35, 4)]
    | 30 => [(23, 1)]
    | 31 => [(24, 1)]
    | 32 => [(12, -1), (25, 1)]
    | 33 => []
    | 34 => [(13, -1)]
    | 35 => [(14, -1)]
    | _ => []
  | 5 =>
    match i.val with
    | 0 => []
    | 1 => []
    | 2 => []
    | 3 => [(1, -1)]
    | 4 => [(0, 2)]
    | 5 => [(6, 1), (7, 1)]
    | 6 => [(2, -1)]
    | 7 => [(2, -1)]
    | 8 => []
    | 9 => []
    | 10 => [(8, -2)]
    | 11 => [(1, 1)]
    | 12 => [(13, 1), (14, 1)]
    | 13 => [(9, -1)]
    | 14 => [(9, -1)]
    | 15 => []
    | 16 => [(9, -1)]
    | 17 => [(2, 1)]
    | 18 => [(19, 1), (20, 1)]
    | 19 => [(15, -2)]
    | 20 => [(15, -2)]
    | 21 => [(10, -1)]
    | 22 => [(3, 1), (11, -1)]
    | 23 => [(12, -1), (24, 1), (25, 1)]
    | 24 => [(13, -1), (16, -1)]
    | 25 => [(14, -1), (16, -1)]
    | 26 => [(4, 1)]
    | 27 => [(5, 1), (28, 1), (29, 1)]
    | 28 => [(6, 1), (17, -1)]
    | 29 => [(7, 1), (17, -1)]
    | 30 => [(31, 1), (32, 1)]
    | 31 => [(18, -1), (33, 2), (34, 1)]
    | 32 => [(18, -1), (34, 1), (35, 2)]
    | 33 => [(19, -1)]
    | 34 => [(19, -1), (20, -1)]
    | 35 => [(20, -1)]
    | _ => []
  | 6 =>
    match i.val with
    | 0 => [(0, 4)]
    | 1 => [(1, 1)]
    | 2 => [(2, 3)]
    | 3 => []
    | 4 => [(4, 3)]
    | 5 => [(5, 1)]
    | 6 => [(6, 2)]
    | 7 => [(7, 2)]
    | 8 => [(8, -2)]
    | 9 => []
    | 10 => [(10, -3)]
    | 11 => []
    | 12 => [(12, -2)]
    | 13 => [(13, -1)]
    | 14 => [(14, -1)]
    | 15 => [(15, 2)]
    | 16 => [(16, -1)]
    | 17 => [(17, 2)]
    | 18 => []
    | 19 => [(19, 1)]
    | 20 => [(20, 1)]
    | 21 => [(21, -4)]
    | 22 => [(22, -1)]
    | 23 => [(23, -3)]
    | 24 => [(24, -2)]
    | 25 => [(25, -2)]
    | 26 => [(26, 2)]
    | 27 => []
    | 28 => [(28, 1)]
    | 29 => [(29, 1)]
    | 30 => [(30, -2)]
    | 31 => [(31, -1)]
    | 32 => [(32, -1)]
    | 33 => []
    | 34 => []
    | 35 => []
    | _ => []
  | 7 =>
    match i.val with
    | 0 => [(0, -2)]
    | 1 => [(1, 1)]
    | 2 => []
    | 3 => []
    | 4 => [(4, -3)]
    | 5 => [(5, -2)]
    | 6 => [(6, -1)]
    | 7 => [(7, -1)]
    | 8 => [(8, 4)]
    | 9 => [(9, 3)]
    | 10 => [(10, 3)]
    | 11 => []
    | 12 => [(12, 1)]
    | 13 => [(13, 2)]
    | 14 => [(14, 2)]
    | 15 => [(15, 2)]
    | 16 => [(16, 2)]
    | 17 => [(17, -1)]
    | 18 => []
    | 19 => [(19, 1)]
    | 20 => [(20, 1)]
    | 21 => [(21, 2)]
    | 22 => [(22, -1)]
    | 23 => []
    | 24 => [(24, 1)]
    | 25 => [(25, 1)]
    | 26 => [(26, -4)]
    | 27 => [(27, -3)]
    | 28 => [(28, -2)]
    | 29 => [(29, -2)]
    | 30 => [(30, -2)]
    | 31 => [(31, -1)]
    | 32 => [(32, -1)]
    | 33 => []
    | 34 => []
    | 35 => []
    | _ => []
  | _ => []

private def sad3Z (a : Fin 8) (i j : Fin 36) : ℤ := spLookup (sad3Col a j) i


private lemma spLookup_eq_sum (xs : List (Fin 36 × ℤ)) (j : Fin 36)
    (hnd : (xs.map Prod.fst).Nodup) :
    spLookup xs j = (xs.map fun p => if p.1 = j then p.2 else 0).sum := by
  induction xs with
  | nil => simp [spLookup]
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rw [spLookup, List.map_cons, List.sum_cons]
    by_cases h : hd.1 = j
    · rw [if_pos h, if_pos h]
      have h0 : (tl.map fun p => if p.1 = j then p.2 else 0).sum = 0 := by
        apply List.sum_eq_zero; intro x hx
        rw [List.mem_map] at hx; obtain ⟨p, hp, rfl⟩ := hx
        rw [if_neg]; intro hpj; subst hpj; exact hnd.1 (h ▸ List.mem_map_of_mem hp)
      rw [h0, add_zero]
    · rw [if_neg h, if_neg h, zero_add]; exact ih hnd.2

private def dotRow (xs : List (Fin 36 × ℤ)) (f : Fin 36 → ℤ) : ℤ :=
  match xs with
  | [] => 0
  | (m, v) :: t => v * f m + dotRow t f

private lemma sum_mul_spLookup (xs : List (Fin 36 × ℤ)) (f : Fin 36 → ℤ)
    (hnd : (xs.map Prod.fst).Nodup) :
    (∑ m : Fin 36, spLookup xs m * f m) = dotRow xs f := by
  induction xs with
  | nil => simp [spLookup, dotRow]
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hsplit : ∀ m : Fin 36, spLookup (hd :: tl) m = (if hd.1 = m then hd.2 else 0) + spLookup tl m := by
      intro m; rw [spLookup]
      by_cases h : hd.1 = m
      · rw [if_pos h, if_pos h]
        have htl : spLookup tl m = 0 := by
          rw [spLookup_eq_sum tl m hnd.2]; apply List.sum_eq_zero; intro x hx
          rw [List.mem_map] at hx; obtain ⟨p, hp, rfl⟩ := hx
          rw [if_neg]; intro hpm; exact hnd.1 (h ▸ hpm ▸ List.mem_map_of_mem hp)
        rw [htl, add_zero]
      · rw [if_neg h, if_neg h, zero_add]
    simp_rw [hsplit, add_mul, Finset.sum_add_distrib, ih hnd.2, dotRow]
    congr 1; simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private lemma sum_mul_spLookup_right (xs : List (Fin 36 × ℤ)) (f : Fin 36 → ℤ)
    (hnd : (xs.map Prod.fst).Nodup) :
    (∑ m : Fin 36, f m * spLookup xs m) = dotRow xs f := by
  calc (∑ m : Fin 36, f m * spLookup xs m)
      = ∑ m : Fin 36, spLookup xs m * f m := by congr 1; ext m; ring
    _ = dotRow xs f := sum_mul_spLookup xs f hnd

private def dotCol (xs : List (Fin 36 × ℤ)) (ys : List (Fin 36 × ℤ)) : ℤ :=
  match xs with
  | [] => 0
  | (m, v) :: t => v * spLookup ys m + dotCol t ys

private def c2MulZ (i j : Fin 36) : ℤ := dotRow (c2Row i) (fun m => c2Z m j)
private def c2SqSub (i j : Fin 36) : ℤ := c2MulZ i j - 22 * c2Z i j + if i = j then 96 else 0


private lemma c2Row_nd : ∀ i : Fin 36, ((c2Row i).map Prod.fst).Nodup := by decide
private lemma sad3Col_nd : ∀ a : Fin 8, ∀ j : Fin 36, ((sad3Col a j).map Prod.fst).Nodup := by decide
private lemma sad3Row_nd : ∀ a : Fin 8, ∀ i : Fin 36, ((sad3Row a i).map Prod.fst).Nodup := by decide
private lemma sad3Row_eq_col : ∀ a : Fin 8, ∀ i j : Fin 36, spLookup (sad3Row a i) j = sad3Z a i j := by
  intro a i j; revert i j; fin_cases a <;> decide

private lemma c2Z_mul_eq (i j : Fin 36) : (∑ m : Fin 36, c2Z i m * c2Z m j) = c2MulZ i j :=
  sum_mul_spLookup (c2Row i) (fun m => c2Z m j) (c2Row_nd i)

private def dotList (xs : List (Fin 8 × ℤ)) (f : Fin 8 → ℤ) : ℤ :=
  match xs with
  | [] => 0
  | (b, w) :: t => w * f b + dotList t f

private lemma c2_from_sadZ_0 : ∀ i j : Fin 36, dotList (ginv3List 0) (fun b => dotRow (sad3Col b j) (fun m => sad3Z 0 i m)) +
    dotList (ginv3List 1) (fun b => dotRow (sad3Col b j) (fun m => sad3Z 1 i m)) +
    dotList (ginv3List 2) (fun b => dotRow (sad3Col b j) (fun m => sad3Z 2 i m)) +
    dotList (ginv3List 3) (fun b => dotRow (sad3Col b j) (fun m => sad3Z 3 i m)) +
    dotList (ginv3List 4) (fun b => dotRow (sad3Col b j) (fun m => sad3Z 4 i m)) +
    dotList (ginv3List 5) (fun b => dotRow (sad3Col b j) (fun m => sad3Z 5 i m)) +
    dotList (ginv3List 6) (fun b => dotRow (sad3Col b j) (fun m => sad3Z 6 i m)) +
    dotList (ginv3List 7) (fun b => dotRow (sad3Col b j) (fun m => sad3Z 7 i m)) = 3 * c2Z i j := by
  intro i j; revert i j
  have h0 : ∀ j : Fin 36, ∀ i : Fin 36,
      dotRow (sad3Col 3 j) (fun m => sad3Z 0 i m) * 3 +
      dotRow (sad3Col 4 j) (fun m => sad3Z 1 i m) * 3 +
      dotRow (sad3Col 5 j) (fun m => sad3Z 2 i m) * 3 +
      dotRow (sad3Col 0 j) (fun m => sad3Z 3 i m) * 3 +
      dotRow (sad3Col 1 j) (fun m => sad3Z 4 i m) * 3 +
      dotRow (sad3Col 2 j) (fun m => sad3Z 5 i m) * 3 +
      (2 * dotRow (sad3Col 6 j) (fun m => sad3Z 6 i m) + dotRow (sad3Col 7 j) (fun m => sad3Z 6 i m)) +
      (dotRow (sad3Col 6 j) (fun m => sad3Z 7 i m) + 2 * dotRow (sad3Col 7 j) (fun m => sad3Z 7 i m)) = 3 * c2Z i j := by
    intro j i
    revert i
    fin_cases j <;> decide
  intro i j
  have h := h0 j i
  show (3 * dotRow (sad3Col 3 j) (fun m => sad3Z 0 i m) + 0) +
      (3 * dotRow (sad3Col 4 j) (fun m => sad3Z 1 i m) + 0) +
      (3 * dotRow (sad3Col 5 j) (fun m => sad3Z 2 i m) + 0) +
      (3 * dotRow (sad3Col 0 j) (fun m => sad3Z 3 i m) + 0) +
      (3 * dotRow (sad3Col 1 j) (fun m => sad3Z 4 i m) + 0) +
      (3 * dotRow (sad3Col 2 j) (fun m => sad3Z 5 i m) + 0) +
      (2 * dotRow (sad3Col 6 j) (fun m => sad3Z 6 i m) + (1 * dotRow (sad3Col 7 j) (fun m => sad3Z 6 i m) + 0)) +
      (1 * dotRow (sad3Col 6 j) (fun m => sad3Z 7 i m) + (2 * dotRow (sad3Col 7 j) (fun m => sad3Z 7 i m) + 0)) =
      3 * c2Z i j
  linarith

private lemma sl3_cubic_i (i j : Fin 36) : dotRow (c2Row i) (fun m => c2SqSub m j) = 0 := by
  revert j; fin_cases i <;> decide

private lemma sl3_comm_a (a : Fin 8) (i j : Fin 36) :
    dotRow (c2Row i) (fun m => sad3Z a m j) = dotRow (sad3Row a i) (fun m => c2Z m j) := by
  revert i j; fin_cases a <;> decide

set_option maxHeartbeats 1600000 in
private lemma sl3_all (k : Type) [Field k] [CharZero k] :
    (Matrix.of (fun i j : Fin 8 => ((sl3Basis (k := k) i * sl3Basis j).trace)) * sl3Ginv = 1) ∧
    (sl3SymC2 (k := k) * (sl3SymC2 - (6 : k) • 1) * (sl3SymC2 - (16 : k) • 1) = 0) ∧
    (∀ a : Fin 8, sl3SymC2 (k := k) * sl3SymAd a = sl3SymAd a * sl3SymC2) ∧
    (sl3P0 (k := k) + sl3P6 + sl3P16 = 1) ∧
    (sl3P0 (k := k) * sl3P0 = sl3P0 ∧ sl3P6 (k := k) * sl3P6 = sl3P6 ∧ sl3P16 (k := k) * sl3P16 = sl3P16) ∧
    (sl3P0 (k := k) * sl3P6 = 0 ∧ sl3P0 (k := k) * sl3P16 = 0 ∧ sl3P6 (k := k) * sl3P16 = 0) ∧
    (∀ a : Fin 8, sl3P0 (k := k) * sl3SymAd a = sl3SymAd a * sl3P0 ∧ sl3P6 (k := k) * sl3SymAd a = sl3SymAd a * sl3P6 ∧ sl3P16 (k := k) * sl3SymAd a = sl3SymAd a * sl3P16) ∧
    (Module.finrank k (LinearMap.range ((sl3P0 (k := k)).mulVecLin)) = 1 ∧
     Module.finrank k (LinearMap.range ((sl3P6 (k := k)).mulVecLin)) = 8 ∧
     Module.finrank k (LinearMap.range ((sl3P16 (k := k)).mulVecLin)) = 27) := by
  have hB3 : ∀ (a : Fin 8) (p q : Fin 3), sl3Basis (k := k) a p q = (sl3BasisZ a p q : k) := by
    intro a p q; fin_cases a <;> fin_cases p <;> fin_cases q <;> simp [sl3Basis, sl3BasisZ]
  have hGinvEq : ∀ m j : Fin 8, sl3Ginv (k := k) m j = (sl3Ginv3Z m j : k) / 3 := by
    intro m j; fin_cases m <;> fin_cases j <;> simp [sl3Ginv, sl3Ginv3Z] <;> norm_num
  have htrB3 : ∀ i m : Fin 8, (sl3Basis (k := k) i * sl3Basis m).trace =
      ((∑ p : Fin 3, ∑ q : Fin 3, sl3BasisZ i p q * sl3BasisZ m q p : ℤ) : k) := by
    intro i m
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hB3, Int.cast_sum, Int.cast_mul]
  have hG : Matrix.of (fun i j : Fin 8 => ((sl3Basis (k := k) i * sl3Basis j).trace)) * sl3Ginv = 1 := by
    have hGZ : ∀ i j : Fin 8,
        ∑ m : Fin 8, (∑ p : Fin 3, ∑ q : Fin 3, sl3BasisZ i p q * sl3BasisZ m q p) * sl3Ginv3Z m j =
        if i = j then 3 else 0 := by decide
    apply Matrix.ext; intro i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, htrB3, hGinvEq, ← mul_div_assoc, ← Finset.sum_div]
    have hcast : (∑ m : Fin 8, ((∑ p : Fin 3, ∑ q : Fin 3, sl3BasisZ i p q * sl3BasisZ m q p : ℤ) : k) *
        (sl3Ginv3Z m j : k)) = ((if i = j then 3 else 0 : ℤ) : k) := by
      exact_mod_cast hGZ i j
    rw [hcast]; split_ifs <;> norm_num
  have hAd_Z : ∀ a i j : Fin 8, sl3Ad (k := k) a i j = (ad3Z a i j : k) := by
    intro a i j
    have hbrZ : ∀ a' j' : Fin 8, ∀ p q : Fin 3,
        (∑ s : Fin 3, (sl3BasisZ a' p s * sl3BasisZ j' s q - sl3BasisZ j' p s * sl3BasisZ a' s q)) =
        ∑ r : Fin 8, ad3Z a' r j' * sl3BasisZ r p q := by
      intro a' j' p q; fin_cases a' <;> fin_cases j' <;> (revert p q; decide)
    have htr_br : ∀ a' j' m' : Fin 8,
        ((sl3Basis (k := k) a' * sl3Basis j' - sl3Basis j' * sl3Basis a') * sl3Basis m').trace =
        ((∑ r : Fin 8, ad3Z a' r j' * (∑ p : Fin 3, ∑ q : Fin 3, sl3BasisZ r p q * sl3BasisZ m' q p) : ℤ) : k) := by
      intro a' j' m'
      have hbr_k : sl3Basis (k := k) a' * sl3Basis j' - sl3Basis j' * sl3Basis a' =
          ∑ r : Fin 8, (ad3Z a' r j' : k) • sl3Basis r := by
        apply Matrix.ext; intro p q
        simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hB3, ← Finset.sum_sub_distrib]
        exact_mod_cast hbrZ a' j' p q
      rw [hbr_k, Finset.sum_mul, Matrix.trace_sum]; push_cast
      congr 1; ext r; rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, htrB3]; push_cast; rfl
    unfold sl3Ad; simp only [Matrix.of_apply, htr_br]
    have hGsym : ∀ r' m' : Fin 8,
        (∑ p : Fin 3, ∑ q : Fin 3, sl3BasisZ r' p q * sl3BasisZ m' q p) =
        (∑ p : Fin 3, ∑ q : Fin 3, sl3BasisZ m' p q * sl3BasisZ r' q p) := by decide
    have hG' : sl3Ginv (k := k) * Matrix.of (fun m r => (sl3Basis (k := k) m * sl3Basis r).trace) = 1 :=
      mul_eq_one_comm.mp hG
    have hginv_ok : ∀ i r : Fin 8,
        ∑ m : Fin 8, sl3Ginv (k := k) i m *
          ((∑ p : Fin 3, ∑ q : Fin 3, sl3BasisZ r p q * sl3BasisZ m q p : ℤ) : k) =
        if i = r then 1 else 0 := by
      intro i r
      simp_rw [hGsym r, ← htrB3]
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hG' i) r
    simp_rw [Int.cast_sum, Int.cast_mul]
    calc ∑ m : Fin 8, sl3Ginv i m * ∑ r : Fin 8, (ad3Z a r j : k) *
            ((∑ p : Fin 3, ∑ q : Fin 3, sl3BasisZ r p q * sl3BasisZ m q p : ℤ) : k)
        = ∑ r : Fin 8, (ad3Z a r j : k) * ∑ m : Fin 8, sl3Ginv i m *
            ((∑ p : Fin 3, ∑ q : Fin 3, sl3BasisZ r p q * sl3BasisZ m q p : ℤ) : k) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; congr 1; ext r; congr 1; ext m; ring
      _ = (ad3Z a i j : k) := by
          simp_rw [hginv_ok]
          simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hSAd_eq : ∀ a : Fin 8, ∀ i j : Fin 36, sl3SymAd (k := k) a i j = (sad3Z a i j : k) := by
    intro a i j
    have hZ : ∀ a' : Fin 8, ∀ j' i' : Fin 36,
        (let (p, q) := sym3Pair j'; let (u, v) := sym3Pair i'
         (∑ r : Fin 8, if (min r q, max r q) = (u, v) then ad3Z a' r p else 0) +
         (∑ s : Fin 8, if (min p s, max p s) = (u, v) then ad3Z a' s q else 0)) = sad3Z a' i' j' := by
      intro a' j' i'; fin_cases a' <;> fin_cases j' <;> (revert i'; decide)
    unfold sl3SymAd; simp only [Matrix.of_apply, hAd_Z]
    have := congrArg (Int.cast (R := k)) (hZ a j i)
    simpa only [Int.cast_add, Int.cast_sum, Int.cast_ite, Int.cast_zero] using this
  have hC2_eq : ∀ i j : Fin 36, sl3SymC2 (k := k) i j = (c2Z i j : k) := by
    intro i j
    unfold sl3SymC2
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, hSAd_eq]
    have hmul : ∀ a b : Fin 8, (∑ m : Fin 36, (sad3Z a i m : k) * (sad3Z b m j : k)) = ((dotRow (sad3Col b j) (fun m => sad3Z a i m) : ℤ) : k) := by
      intro a b
      have hZ := sum_mul_spLookup_right (sad3Col b j) (fun m => sad3Z a i m) (sad3Col_nd b j)
      exact_mod_cast hZ
    simp_rw [hmul]
    have h3Z :
        (3 * dotRow (sad3Col 3 j) (fun m => sad3Z 0 i m) + 0) +
        (3 * dotRow (sad3Col 4 j) (fun m => sad3Z 1 i m) + 0) +
        (3 * dotRow (sad3Col 5 j) (fun m => sad3Z 2 i m) + 0) +
        (3 * dotRow (sad3Col 0 j) (fun m => sad3Z 3 i m) + 0) +
        (3 * dotRow (sad3Col 1 j) (fun m => sad3Z 4 i m) + 0) +
        (3 * dotRow (sad3Col 2 j) (fun m => sad3Z 5 i m) + 0) +
        (2 * dotRow (sad3Col 6 j) (fun m => sad3Z 6 i m) + (1 * dotRow (sad3Col 7 j) (fun m => sad3Z 6 i m) + 0)) +
        (1 * dotRow (sad3Col 6 j) (fun m => sad3Z 7 i m) + (2 * dotRow (sad3Col 7 j) (fun m => sad3Z 7 i m) + 0)) =
        3 * c2Z i j := c2_from_sadZ_0 i j
    have h3 := congrArg (Int.cast (R := k)) h3Z
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_zero, Int.cast_one] at h3
    have h3ne : (3 : k) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h3ne
    rw [← h3]
    simp only [Fin.sum_univ_eight, hGinvEq]
    norm_num [sl3Ginv3Z]
    ring
  have hcub : sl3SymC2 (k := k) * (sl3SymC2 - (6 : k) • 1) * (sl3SymC2 - (16 : k) • 1) = 0 := by
    have hass : sl3SymC2 (k := k) * (sl3SymC2 - (6 : k) • 1) * (sl3SymC2 - (16 : k) • 1) =
        sl3SymC2 * ((sl3SymC2 - (6 : k) • 1) * (sl3SymC2 - (16 : k) • 1)) := mul_assoc _ _ _
    rw [hass]
    have hsq : ∀ m j : Fin 36, (((sl3SymC2 (k := k) - (6 : k) • 1) * (sl3SymC2 - (16 : k) • 1) : Matrix (Fin 36) (Fin 36) k)) m j = (c2SqSub m j : k) := by
      intro m j
      have : (sl3SymC2 (k := k) - (6 : k) • 1) * (sl3SymC2 - (16 : k) • 1) =
          sl3SymC2 * sl3SymC2 - (22 : k) • sl3SymC2 + (96 : k) • 1 := by
        rw [sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, smul_mul_smul_comm, one_mul, mul_one, one_mul]
        apply Matrix.ext; intro p q
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [this]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.mul_apply, hC2_eq, c2SqSub]
      have hm : (∑ x : Fin 36, (c2Z m x : k) * (c2Z x j : k)) = (c2MulZ m j : k) := by exact_mod_cast c2Z_mul_eq m j
      rw [hm]; split_ifs <;> push_cast <;> ring
    ext i j; simp only [Matrix.mul_apply, hC2_eq, hsq, Matrix.zero_apply]
    have := sum_mul_spLookup (c2Row i) (fun m => c2SqSub m j) (c2Row_nd i)
    have h0 : (∑ m : Fin 36, c2Z i m * c2SqSub m j) = 0 := by
      have hce : (∑ m : Fin 36, c2Z i m * c2SqSub m j) = ∑ m : Fin 36, spLookup (c2Row i) m * c2SqSub m j := rfl
      rw [hce, this, sl3_cubic_i i j]
    exact_mod_cast h0
  have hcomm : ∀ a : Fin 8, sl3SymC2 (k := k) * sl3SymAd a = sl3SymAd a * sl3SymC2 := by
    intro a; ext i j; simp only [Matrix.mul_apply, hC2_eq, hSAd_eq]
    have hL : (∑ m : Fin 36, c2Z i m * sad3Z a m j) = dotRow (c2Row i) (fun m => sad3Z a m j) :=
      sum_mul_spLookup (c2Row i) (fun m => sad3Z a m j) (c2Row_nd i)
    have hR : (∑ m : Fin 36, sad3Z a i m * c2Z m j) = dotRow (sad3Row a i) (fun m => c2Z m j) := by
      simp_rw [← sad3Row_eq_col a i]; exact sum_mul_spLookup (sad3Row a i) (fun m => c2Z m j) (sad3Row_nd a i)
    exact_mod_cast (by rw [hL, hR]; exact sl3_comm_a a i j)
  have hsum_id : sl3P0 (k := k) + sl3P6 + sl3P16 = 1 := by
    unfold sl3P0 sl3P6 sl3P16
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_mul_smul_comm, one_mul, mul_one]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hcub0 : sl3SymC2 (k := k) * (sl3SymC2 - (6 : k) • 1) * (sl3SymC2 - (16 : k) • 1) = 0 := hcub
  have hP0_mul_C : sl3P0 (k := k) * sl3SymC2 = 0 := by
    unfold sl3P0; rw [smul_mul_assoc]
    have h0 : (sl3SymC2 (k := k) - (6 : k) • 1) * (sl3SymC2 - (16 : k) • 1) * sl3SymC2 =
        sl3SymC2 * (sl3SymC2 - (6 : k) • 1) * (sl3SymC2 - (16 : k) • 1) := by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_mul_smul_comm, one_mul, mul_one, mul_assoc]
    rw [h0, hcub0, smul_zero]
  have hP6_mul_C : sl3P6 (k := k) * (sl3SymC2 - (6 : k) • 1) = 0 := by
    unfold sl3P6; rw [smul_mul_assoc]
    have h0 : sl3SymC2 (k := k) * (sl3SymC2 - (16 : k) • 1) * (sl3SymC2 - (6 : k) • 1) =
        sl3SymC2 * (sl3SymC2 - (6 : k) • 1) * (sl3SymC2 - (16 : k) • 1) := by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_mul_smul_comm, one_mul, mul_one, mul_assoc]
      apply Matrix.ext; intro p q
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [h0, hcub0, smul_zero]
  have hP16_mul_C : sl3P16 (k := k) * (sl3SymC2 - (16 : k) • 1) = 0 := by
    unfold sl3P16; rw [smul_mul_assoc, hcub0, smul_zero]
  have hP0_C : sl3P0 (k := k) * sl3SymC2 = (0 : k) • sl3P0 := by rw [zero_smul]; exact hP0_mul_C
  have hP6_C : sl3P6 (k := k) * sl3SymC2 = (6 : k) • sl3P6 := by
    have h := hP6_mul_C; rw [mul_sub, mul_smul_comm, mul_one, sub_eq_zero] at h; exact h
  have hP16_C : sl3P16 (k := k) * sl3SymC2 = (16 : k) • sl3P16 := by
    have h := hP16_mul_C; rw [mul_sub, mul_smul_comm, mul_one, sub_eq_zero] at h; exact h
  have hP0_6 : sl3P0 (k := k) * sl3P6 = 0 := by
    unfold sl3P6; rw [mul_smul_comm, ← mul_assoc, hP0_mul_C, zero_mul, smul_zero]
  have hP0_16 : sl3P0 (k := k) * sl3P16 = 0 := by
    unfold sl3P16; rw [mul_smul_comm, ← mul_assoc, hP0_mul_C, zero_mul, smul_zero]
  have hP6_16 : sl3P6 (k := k) * sl3P16 = 0 := by
    unfold sl3P16
    have : sl3P6 (k := k) * (sl3SymC2 * (sl3SymC2 - (6 : k) • 1)) = (sl3P6 * sl3SymC2) * (sl3SymC2 - (6 : k) • 1) := (mul_assoc _ _ _).symm
    rw [mul_smul_comm, this, hP6_C, smul_mul_assoc, hP6_mul_C, smul_zero, smul_zero]
  have hP6_0 : sl3P6 (k := k) * sl3P0 = 0 := by
    unfold sl3P0
    have : sl3P6 (k := k) * ((sl3SymC2 - (6 : k) • 1) * (sl3SymC2 - (16 : k) • 1)) =
        (sl3P6 * (sl3SymC2 - (6 : k) • 1)) * (sl3SymC2 - (16 : k) • 1) := (mul_assoc _ _ _).symm
    rw [mul_smul_comm, this, hP6_mul_C, zero_mul, smul_zero]
  have hP16_0 : sl3P16 (k := k) * sl3P0 = 0 := by
    unfold sl3P0
    have : sl3P16 (k := k) * ((sl3SymC2 - (6 : k) • 1) * (sl3SymC2 - (16 : k) • 1)) =
        (sl3P16 * (sl3SymC2 - (16 : k) • 1)) * (sl3SymC2 - (6 : k) • 1) := by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_mul_smul_comm, one_mul, mul_one, mul_assoc]
      apply Matrix.ext; intro p q
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [mul_smul_comm, this, hP16_mul_C, zero_mul, smul_zero]
  have hP16_6 : sl3P16 (k := k) * sl3P6 = 0 := by
    unfold sl3P6
    have : sl3P16 (k := k) * (sl3SymC2 * (sl3SymC2 - (16 : k) • 1)) =
        (sl3P16 * (sl3SymC2 - (16 : k) • 1)) * sl3SymC2 := by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_mul_smul_comm, one_mul, mul_one, mul_assoc]
    rw [mul_smul_comm, this, hP16_mul_C, zero_mul, smul_zero]
  have hP0_id : sl3P0 (k := k) * sl3P0 = sl3P0 := by
    have h := congrArg (sl3P0 (k := k) * ·) hsum_id
    rw [mul_add, mul_add, hP0_6, hP0_16, add_zero, add_zero, mul_one] at h; exact h
  have hP6_id : sl3P6 (k := k) * sl3P6 = sl3P6 := by
    have h := congrArg (sl3P6 (k := k) * ·) hsum_id
    rw [mul_add, mul_add, hP6_0, hP6_16, zero_add, add_zero, mul_one] at h; exact h
  have hP16_id : sl3P16 (k := k) * sl3P16 = sl3P16 := by
    have h := congrArg (sl3P16 (k := k) * ·) hsum_id
    rw [mul_add, mul_add, hP16_0, hP16_6, zero_add, zero_add, mul_one] at h; exact h
  have hcomm_sub : ∀ (a : Fin 8) (c : k), (sl3SymC2 (k := k) - c • 1) * sl3SymAd a = sl3SymAd a * (sl3SymC2 - c • 1) := by
    intro a c; rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hcomm a]
  have hP_comm : ∀ a : Fin 8,
      sl3P0 (k := k) * sl3SymAd a = sl3SymAd a * sl3P0 ∧
      sl3P6 (k := k) * sl3SymAd a = sl3SymAd a * sl3P6 ∧
      sl3P16 (k := k) * sl3SymAd a = sl3SymAd a * sl3P16 := by
    intro a; refine ⟨?_, ?_, ?_⟩
    · unfold sl3P0; rw [smul_mul_assoc, mul_smul_comm, mul_assoc, hcomm_sub a 16, ← mul_assoc, hcomm_sub a 6, mul_assoc]
    · unfold sl3P6; rw [smul_mul_assoc, mul_smul_comm, mul_assoc, hcomm_sub a 16, ← mul_assoc, hcomm a, mul_assoc]
    · unfold sl3P16; rw [smul_mul_assoc, mul_smul_comm, mul_assoc, hcomm_sub a 6, ← mul_assoc, hcomm a, mul_assoc]
  have htr1 : (sl3SymC2 (k := k)).trace = 480 := by
    simp only [Matrix.trace, Matrix.diag_apply, hC2_eq]
    have hZ : ∑ i : Fin 36, c2Z i i = 480 := by decide
    exact_mod_cast hZ
  have htr2 : (sl3SymC2 (k := k) * sl3SymC2).trace = 7200 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hC2_eq]
    have hZ : ∑ i : Fin 36, ∑ m : Fin 36, c2Z i m * c2Z m i = 7200 := by
      simp_rw [c2Z_mul_eq]; decide
    exact_mod_cast hZ
  have htr_P0 : (sl3P0 (k := k)).trace = (1 : k) := by
    unfold sl3P0
    have hexp : (sl3SymC2 (k := k) - (6 : k) • 1) * (sl3SymC2 - (16 : k) • 1) =
        sl3SymC2 * sl3SymC2 - (22 : k) • sl3SymC2 + (96 : k) • 1 := by
      rw [sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, smul_mul_smul_comm, one_mul, mul_one, one_mul]
      apply Matrix.ext; intro p q
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hexp, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul, smul_eq_mul, htr1, htr2]; norm_num
  have htr_P6 : (sl3P6 (k := k)).trace = (8 : k) := by
    unfold sl3P6
    rw [mul_sub, mul_smul_comm, mul_one, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, htr1, htr2]; norm_num
  have htr_P16 : (sl3P16 (k := k)).trace = (27 : k) := by
    unfold sl3P16
    rw [mul_sub, mul_smul_comm, mul_one, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, htr1, htr2]; norm_num
  exact ⟨hG, hcub, hcomm, hsum_id, ⟨hP0_id, hP6_id, hP16_id⟩, ⟨hP0_6, hP0_16, hP6_16⟩, hP_comm,
    ⟨finrank_range_idemp _ hP0_id 1 (by simpa using htr_P0),
     finrank_range_idemp _ hP6_id 8 (by simpa using htr_P6),
     finrank_range_idemp _ hP16_id 27 (by simpa using htr_P16)⟩⟩

end OMAMo487608Proof

theorem OMA.solution : type_of% @OMA.S_mo_487608.main :=
  ⟨OMAMo487608Proof.vogel_universal,
   OMAMo487608Proof.vogel_A,
   OMAMo487608Proof.vogel_B,
   OMAMo487608Proof.vogel_C,
   OMAMo487608Proof.vogel_D,
   OMAMo487608Proof.vogel_exc,
   OMAMo487608Proof.sl2_all,
   OMAMo487608Proof.sl3_all⟩
