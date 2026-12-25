import OMAStatements.S_mo_321675
import Mathlib

namespace OMA.P_mo_321675

open OMA.S_mo_321675

private lemma sympJ8_cond (A : Matrix (Fin 8) (Fin 8) ℂ) (i j : Fin 8) :
    (A.transpose * sympJ8 + sympJ8 * A) i j = 0 ↔
    (if hi : i.1 < 4 then A ⟨i.1 + 4, by omega⟩ j else -A ⟨i.1 - 4, by omega⟩ j) +
    (if hj : j.1 < 4 then -A ⟨j.1 + 4, by omega⟩ i else A ⟨j.1 - 4, by omega⟩ i) = 0 := by
  have hs1 : ∑ k : Fin 8, A k i * sympJ8 k j =
      if hj : j.1 < 4 then -A ⟨j.1 + 4, by omega⟩ i else A ⟨j.1 - 4, by omega⟩ i := by
    split_ifs with hj
    · rw [Finset.sum_eq_single ⟨j.1 + 4, by omega⟩]
      · simp [sympJ8, show ¬ (j.1 + 4 + 4 = j.1) by omega]
      · intro k _ hk; simp only [sympJ8, Matrix.of_apply]
        simp [show ¬ (k.1 + 4 = j.1) by omega, show ¬ (j.1 + 4 = k.1) from fun h => hk (Fin.ext h.symm)]
      · simp
    · rw [Finset.sum_eq_single ⟨j.1 - 4, by omega⟩]
      · simp [sympJ8, show j.1 - 4 + 4 = j.1 by omega]
      · intro k _ hk; simp only [sympJ8, Matrix.of_apply]
        simp [show ¬ (k.1 + 4 = j.1) from fun h => hk (Fin.ext (by dsimp; omega)),
          show ¬ (j.1 + 4 = k.1) by omega]
      · simp
  have hs2 : ∑ k : Fin 8, sympJ8 i k * A k j =
      if hi : i.1 < 4 then A ⟨i.1 + 4, by omega⟩ j else -A ⟨i.1 - 4, by omega⟩ j := by
    split_ifs with hi
    · rw [Finset.sum_eq_single ⟨i.1 + 4, by omega⟩]
      · simp [sympJ8]
      · intro k _ hk; simp only [sympJ8, Matrix.of_apply]
        simp [show ¬ (i.1 + 4 = k.1) from fun h => hk (Fin.ext h.symm), show ¬ (k.1 + 4 = i.1) by omega]
      · simp
    · rw [Finset.sum_eq_single ⟨i.1 - 4, by omega⟩]
      · simp [sympJ8, show ¬ (i.1 + 4 = i.1 - 4) by omega, show i.1 - 4 + 4 = i.1 by omega]
      · intro k _ hk; simp only [sympJ8, Matrix.of_apply]
        simp [show ¬ (i.1 + 4 = k.1) by omega,
          show ¬ (k.1 + 4 = i.1) from fun h => hk (Fin.ext (by dsimp; omega))]
      · simp
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, hs1, hs2]
  rw [add_comm]

private lemma finrank_sp8C : Module.finrank ℂ sp8C = 36 := by
  let I := (Fin 4 × Fin 4) ⊕ ({p : Fin 4 × Fin 4 // p.1 ≤ p.2} ⊕ {p : Fin 4 × Fin 4 // p.1 ≤ p.2})
  have hcard : Fintype.card I = 36 := by decide
  let toMat : (I → ℂ) →ₗ[ℂ] Matrix (Fin 8) (Fin 8) ℂ :=
    { toFun := fun v => Matrix.of fun i j =>
        if hi : i.1 < 4 then
          if hj : j.1 < 4 then v (Sum.inl (⟨i.1, hi⟩, ⟨j.1, hj⟩))
          else
            let a : Fin 4 := ⟨i.1, hi⟩; let b : Fin 4 := ⟨j.1 - 4, by omega⟩
            if h : a ≤ b then v (Sum.inr (Sum.inl ⟨(a, b), h⟩))
            else v (Sum.inr (Sum.inl ⟨(b, a), le_of_not_ge h⟩))
        else
          if hj : j.1 < 4 then
            let a : Fin 4 := ⟨i.1 - 4, by omega⟩; let b : Fin 4 := ⟨j.1, hj⟩
            if h : a ≤ b then v (Sum.inr (Sum.inr ⟨(a, b), h⟩))
            else v (Sum.inr (Sum.inr ⟨(b, a), le_of_not_ge h⟩))
          else -(v (Sum.inl (⟨j.1 - 4, by omega⟩, ⟨i.1 - 4, by omega⟩)))
      map_add' := fun u v => by
        ext i j; simp only [Matrix.of_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c v => by
        ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]; split_ifs <;> ring }
  have hmem : ∀ v : I → ℂ, toMat v ∈ sp8C := by
    intro v; change (toMat v).transpose * sympJ8 + sympJ8 * toMat v = 0
    ext i j
    change ((toMat v).transpose * sympJ8 + sympJ8 * toMat v) i j = 0
    rw [sympJ8_cond]
    simp only [toMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
    by_cases hi : i.1 < 4 <;> by_cases hj : j.1 < 4
    · have ni : ¬ (i.1 + 4 < 4) := by omega
      have nj : ¬ (j.1 + 4 < 4) := by omega
      simp only [dif_pos hi, dif_pos hj, dif_neg ni, dif_neg nj]
      have h1 : i.1 + 4 - 4 = i.1 := by omega
      have h2 : j.1 + 4 - 4 = j.1 := by omega
      simp only [h1, h2]
      rcases lt_trichotomy (⟨i.1, hi⟩ : Fin 4) ⟨j.1, hj⟩ with hlt | heq | hgt
      · simp only [dif_pos (le_of_lt hlt), dif_neg (not_le_of_gt hlt)]; ring
      · simp only [heq]; ring
      · simp only [dif_neg (not_le_of_gt hgt), dif_pos (le_of_lt hgt)]; ring
    · have ni : ¬ (i.1 + 4 < 4) := by omega
      have pj : j.1 - 4 < 4 := by omega
      simp only [dif_pos hi, dif_neg hj, dif_neg ni, dif_pos pj]
      have h1 : i.1 + 4 - 4 = i.1 := by omega
      simp only [h1]
      ring
    · have pi : i.1 - 4 < 4 := by omega
      have nj : ¬ (j.1 + 4 < 4) := by omega
      simp only [dif_neg hi, dif_pos hj, dif_pos pi, dif_neg nj]
      have h2 : j.1 + 4 - 4 = j.1 := by omega
      simp only [h2]
      ring
    · have pi : i.1 - 4 < 4 := by omega
      have pj : j.1 - 4 < 4 := by omega
      simp only [dif_neg hi, dif_neg hj, dif_pos pi, dif_pos pj]
      rcases lt_trichotomy (⟨i.1 - 4, pi⟩ : Fin 4) ⟨j.1 - 4, pj⟩ with hlt | heq | hgt
      · simp only [dif_pos (le_of_lt hlt), dif_neg (not_le_of_gt hlt)]; ring
      · simp only [heq]; ring
      · simp only [dif_neg (not_le_of_gt hgt), dif_pos (le_of_lt hgt)]; ring
  have hinj : Function.Injective (toMat.codRestrict sp8C hmem) := by
    intro u v h
    have hm := congrArg Subtype.val h
    funext x
    rcases x with ⟨a, b⟩ | (⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, hab⟩)
    · have := congrFun (congrFun hm ⟨a.1, by omega⟩) ⟨b.1, by omega⟩
      simpa [toMat, a.isLt, b.isLt] using this
    · have := congrFun (congrFun hm ⟨a.1, by omega⟩) ⟨b.1 + 4, by omega⟩
      have hnb : ¬ (b.1 + 4 < 4) := by omega
      simpa [toMat, a.isLt, hnb, hab] using this
    · have := congrFun (congrFun hm ⟨a.1 + 4, by omega⟩) ⟨b.1, by omega⟩
      have hna : ¬ (a.1 + 4 < 4) := by omega
      simpa [toMat, hna, b.isLt, hab] using this
  have hsurj : Function.Surjective (toMat.codRestrict sp8C hmem) := by
    rintro ⟨A, hA⟩
    let v : I → ℂ := fun x =>
      match x with
      | Sum.inl (a, b) => A ⟨a.1, by omega⟩ ⟨b.1, by omega⟩
      | Sum.inr (Sum.inl ⟨(a, b), _⟩) => A ⟨a.1, by omega⟩ ⟨b.1 + 4, by omega⟩
      | Sum.inr (Sum.inr ⟨(a, b), _⟩) => A ⟨a.1 + 4, by omega⟩ ⟨b.1, by omega⟩
    refine ⟨v, Subtype.ext ?_⟩
    ext i j
    simp only [toMat, LinearMap.codRestrict_apply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
    by_cases hi : i.1 < 4 <;> by_cases hj : j.1 < 4
    · simp [hi, hj, v]
    · simp only [dif_pos hi, dif_neg hj]; split_ifs with hle
      · simp [v, show j.1 - 4 + 4 = j.1 by omega]
      · have h := (sympJ8_cond A ⟨i.1 + 4, by omega⟩ j).mp (congrFun (congrFun hA _) _)
        have ni : ¬ (i.1 + 4 < 4) := by omega
        simp only [dif_neg ni, dif_neg hj] at h
        have hidx : (⟨i.1 + 4 - 4, by omega⟩ : Fin 8) = i := Fin.ext (by dsimp; omega)
        simp only [hidx] at h
        simp only [v]; linear_combination h
    · simp only [dif_neg hi, dif_pos hj]; split_ifs with hle
      · simp [v, show i.1 - 4 + 4 = i.1 by omega]
      · have h := (sympJ8_cond A ⟨i.1 - 4, by omega⟩ j).mp (congrFun (congrFun hA _) _)
        have pi : i.1 - 4 < 4 := by omega
        simp only [dif_pos pi, dif_pos hj] at h
        have hidx : (⟨i.1 - 4 + 4, by omega⟩ : Fin 8) = i := Fin.ext (by dsimp; omega)
        simp only [hidx] at h
        simp only [v]; linear_combination -h
    · simp only [dif_neg hi, dif_neg hj]
      have h := (sympJ8_cond A ⟨i.1 - 4, by omega⟩ j).mp (congrFun (congrFun hA _) _)
      have pi : i.1 - 4 < 4 := by omega
      simp only [dif_pos pi, dif_neg hj] at h
      have hidx : (⟨i.1 - 4 + 4, by omega⟩ : Fin 8) = i := Fin.ext (by dsimp; omega)
      simp only [hidx] at h
      simp only [v]; linear_combination -h
  let e : (I → ℂ) ≃ₗ[ℂ] sp8C := LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩
  rw [← e.finrank_eq, Module.finrank_pi, hcard]

private lemma finrank_slC (n : ℕ) (hn : 0 < n) : Module.finrank ℂ (slC n) = n * n - 1 := by
  have hsurj : Function.Surjective (Matrix.traceLinearMap (Fin n) ℂ ℂ) := fun c =>
    ⟨Matrix.single ⟨0, hn⟩ ⟨0, hn⟩ c, by
      simp [Matrix.traceLinearMap_apply, Matrix.trace, Matrix.diag, Matrix.single_apply]⟩
  have hrank : Module.finrank ℂ (LinearMap.range (Matrix.traceLinearMap (Fin n) ℂ ℂ)) = 1 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap (Fin n) ℂ ℂ)
  rw [hrank, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at hrn
  change Module.finrank ℂ (LinearMap.ker (Matrix.traceLinearMap (Fin n) ℂ ℂ)) = n * n - 1
  omega

private lemma finrank_so10C : Module.finrank ℂ (soC 10) = 45 := by
  let I := {p : Fin 10 × Fin 10 // p.1 < p.2}
  have hcard : Fintype.card I = 45 := by decide
  let toMat : (I → ℂ) →ₗ[ℂ] Matrix (Fin 10) (Fin 10) ℂ :=
    { toFun := fun v => Matrix.of fun i j =>
        if h : i < j then v ⟨(i, j), h⟩
        else if h' : j < i then -(v ⟨(j, i), h'⟩)
        else 0
      map_add' := fun u v => by
        ext i j; simp only [Matrix.of_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c v => by
        ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]; split_ifs <;> ring }
  have hmem : ∀ v : I → ℂ, toMat v ∈ soC 10 := by
    intro v; change (toMat v).transpose = -(toMat v)
    ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, toMat, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.of_apply]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp [hlt, not_lt_of_gt hlt]
    · simp
    · simp [hgt, not_lt_of_gt hgt]
  have hinj : Function.Injective (toMat.codRestrict (soC 10) hmem) := by
    intro u v h
    have hm := congrArg Subtype.val h
    funext ⟨⟨i, j⟩, hij⟩
    have := congrFun (congrFun hm i) j
    simpa [toMat, hij] using this
  have hsurj : Function.Surjective (toMat.codRestrict (soC 10) hmem) := by
    rintro ⟨A, hA⟩
    refine ⟨fun x => A x.1.1 x.1.2, Subtype.ext ?_⟩
    ext i j
    simp only [toMat, LinearMap.codRestrict_apply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
    have hij := congrFun (congrFun hA j) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp [hlt]
    · simp only [lt_irrefl, ↓reduceDIte]
      have : A i i + A i i = 0 := by linear_combination hij
      linear_combination -(1 / 2 : ℂ) * this
    · simp [hgt, not_lt_of_gt hgt, hij]
  let e : (I → ℂ) ≃ₗ[ℂ] soC 10 := LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩
  rw [← e.finrank_eq, Module.finrank_pi, hcard]

private lemma orth_invol_symm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hO : A.transpose * A = 1) (hI : A * A = 1) : A.transpose = A := by
  calc A.transpose = A.transpose * 1 := (Matrix.mul_one _).symm
    _ = A.transpose * (A * A) := by rw [hI]
    _ = (A.transpose * A) * A := (Matrix.mul_assoc _ _ _).symm
    _ = 1 * A := by rw [hO]
    _ = A := Matrix.one_mul _

private lemma orth_invol_compl {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hI : A * A = 1) :
    IsCompl (LinearMap.ker (Matrix.toLin' A - LinearMap.id)) (negEigenspace n A) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro v hU hW
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply,
      Matrix.toLin'_apply, negEigenspace] at hU hW
    have h1 : A.mulVec v = v := sub_eq_zero.mp hU
    have h2 : A.mulVec v = -v := eq_neg_of_add_eq_zero_left hW
    have h3 : (2 : ℝ) • v = 0 := by
      funext i; have := congrFun (h1.symm.trans h2) i
      simp only [Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul] at this ⊢; linarith
    exact (smul_eq_zero.mp h3).resolve_left (by norm_num)
  · rw [codisjoint_iff_le_sup]
    intro v _
    have hu : (1 / 2 : ℝ) • (v + A.mulVec v) ∈ LinearMap.ker (Matrix.toLin' A - LinearMap.id) := by
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, Matrix.toLin'_apply,
        Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec, hI, Matrix.one_mulVec]
      funext i; simp; ring
    have hw : (1 / 2 : ℝ) • (v - A.mulVec v) ∈ negEigenspace n A := by
      simp only [negEigenspace, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
        Matrix.toLin'_apply, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hI,
        Matrix.one_mulVec]
      funext i; simp; ring
    have heq : v = (1 / 2 : ℝ) • (v + A.mulVec v) + (1 / 2 : ℝ) • (v - A.mulVec v) := by
      funext i; simp; ring
    rw [heq]; exact Submodule.add_mem_sup hu hw

private lemma orth_invol_dot_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hO : A.transpose * A = 1) (hI : A * A = 1)
    {u w : Fin n → ℝ} (hu : A.mulVec u = u) (hw : A.mulVec w = -w) :
    dotProduct u w = 0 := by
  have hS := orth_invol_symm hO hI
  have h1 : dotProduct (A.mulVec u) w = dotProduct u (A.transpose.mulVec w) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hu, hS, hw, dotProduct_neg] at h1
  linarith

private lemma orth_invol_trace {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hO : A.transpose * A = 1) (hI : A * A = 1)
    (hk : Module.finrank ℝ (negEigenspace n A) = k) : A.trace = (n : ℝ) - 2 * k := by
  set U := LinearMap.ker (Matrix.toLin' A - LinearMap.id)
  set W := negEigenspace n A
  have hc := orth_invol_compl hI
  have hdim : Module.finrank ℝ U + Module.finrank ℝ W = n := by
    rw [Submodule.finrank_add_eq_of_isCompl hc, Module.finrank_pi, Fintype.card_fin]
  have hU_dim : Module.finrank ℝ U = n - k := by omega
  let e : (U × W) ≃ₗ[ℝ] (Fin n → ℝ) := Submodule.prodEquivOfIsCompl U W hc
  let B : Module.Basis (Fin (Module.finrank ℝ U) ⊕ Fin (Module.finrank ℝ W)) ℝ (Fin n → ℝ) :=
    ((Module.finBasis ℝ U).prod (Module.finBasis ℝ W)).map e
  have htr_eq := LinearMap.trace_eq_matrix_trace ℝ B (Matrix.toLin' A)
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin n)) (Matrix.toLin' A)] at htr_eq
  have hlhs : (LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin n))
      (Matrix.toLin' A)).trace = A.trace := by
    congr 1; ext i j
    simp [LinearMap.toMatrix_apply, Pi.basisFun_apply, Matrix.toLin'_apply, Matrix.mulVec,
      dotProduct, Pi.single_apply]
  have hdiag : ∀ x, LinearMap.toMatrix B B (Matrix.toLin' A) x x =
      match x with | Sum.inl _ => 1 | Sum.inr _ => -1 := by
    rintro (i | j)
    · have hu : A.mulVec ((Module.finBasis ℝ U i).1) = (Module.finBasis ℝ U i).1 :=
        sub_eq_zero.mp (LinearMap.mem_ker.mp (Module.finBasis ℝ U i).2)
      have hBi : B (Sum.inl i) = (Module.finBasis ℝ U i).1 := by simp [B, e]
      rw [LinearMap.toMatrix_apply, Matrix.toLin'_apply, hBi, hu, ← hBi, B.repr_self,
        Finsupp.single_eq_same]
    · have hw : A.mulVec ((Module.finBasis ℝ W j).1) = -(Module.finBasis ℝ W j).1 :=
        eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp (Module.finBasis ℝ W j).2)
      have hBj : B (Sum.inr j) = (Module.finBasis ℝ W j).1 := by simp [B, e]
      rw [LinearMap.toMatrix_apply, Matrix.toLin'_apply, hBj, hw, ← hBj, map_neg, B.repr_self,
        Finsupp.neg_apply, Finsupp.single_eq_same]
  rw [← hlhs, htr_eq, Matrix.trace]
  simp only [Matrix.diag, Fintype.sum_sum_type, hdiag, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, mul_neg]
  have hle : k ≤ n := by omega
  rw [hU_dim, hk, Nat.cast_sub hle]
  ring

private lemma grassmannian_bijection (n k : ℕ) :
    ∃ f : {A : Matrix (Fin n) (Fin n) ℝ //
        A.transpose * A = 1 ∧ A * A = 1 ∧ Module.finrank ℝ (negEigenspace n A) = k} →
      {W : Submodule ℝ (Fin n → ℝ) // Module.finrank ℝ W = k},
      Function.Bijective f ∧ ∀ A, (f A).1 = negEigenspace n A.1 := by
  let f : {A : Matrix (Fin n) (Fin n) ℝ //
        A.transpose * A = 1 ∧ A * A = 1 ∧ Module.finrank ℝ (negEigenspace n A) = k} →
      {W : Submodule ℝ (Fin n → ℝ) // Module.finrank ℝ W = k} :=
    fun A => ⟨negEigenspace n A.1, A.2.2.2⟩
  refine ⟨f, ⟨?_, ?_⟩, fun _ => rfl⟩
  · rintro ⟨A, hAO, hAI, _⟩ ⟨B, hBO, hBI, _⟩ hAB
    have hW : negEigenspace n A = negEigenspace n B := congrArg Subtype.val hAB
    apply Subtype.ext
    apply (Matrix.toLin' : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] _).injective
    apply LinearMap.ext; intro v
    have hU : LinearMap.ker (Matrix.toLin' A - LinearMap.id) =
        LinearMap.ker (Matrix.toLin' B - LinearMap.id) := by
      ext u; constructor
      · intro hu
        have hAu : A.mulVec u = u := sub_eq_zero.mp (LinearMap.mem_ker.mp hu)
        have hperp : ∀ w ∈ negEigenspace n B, dotProduct u w = 0 := fun w hw => by
          have hwA : w ∈ negEigenspace n A := by rw [hW]; exact hw
          exact orth_invol_dot_zero hAO hAI hAu (eq_neg_of_add_eq_zero_left hwA)
        have hBdiff : B.mulVec u - u ∈ negEigenspace n B := by
          simp only [negEigenspace, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
            Matrix.toLin'_apply, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hBI, Matrix.one_mulVec]
          abel
        have hself : dotProduct (B.mulVec u - u) (B.mulVec u - u) = 0 := by
          have h1 := hperp (B.mulVec u - u) hBdiff
          have h2 : dotProduct (B.mulVec u) (B.mulVec u - u) = 0 := by
            have hstep1 : dotProduct (B.mulVec u - u) (B.mulVec u) =
                dotProduct (Matrix.vecMul (B.mulVec u - u) B) u := Matrix.dotProduct_mulVec _ _ _
            have hstep2 : Matrix.vecMul (B.mulVec u - u) B = B.mulVec (B.mulVec u - u) := by
              have htr := Matrix.vecMul_transpose B (B.mulVec u - u)
              rw [orth_invol_symm hBO hBI] at htr
              exact htr
            have hstep3 : B.mulVec (B.mulVec u - u) = -(B.mulVec u - u) :=
              eq_neg_of_add_eq_zero_left hBdiff
            rw [dotProduct_comm, hstep1, hstep2, hstep3, neg_dotProduct,
              dotProduct_comm, h1, neg_zero]
          rw [sub_dotProduct, h2, h1, sub_zero]
        have hsum : ∑ j : Fin n, (B.mulVec u - u) j ^ 2 = 0 := by
          simpa [dotProduct, sq] using hself
        change B.mulVec u - u = 0
        funext i
        exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hsum i
          (Finset.mem_univ i))
      · intro hu
        have hBu : B.mulVec u = u := sub_eq_zero.mp (LinearMap.mem_ker.mp hu)
        have hperp : ∀ w ∈ negEigenspace n A, dotProduct u w = 0 := fun w hw => by
          have hwB : w ∈ negEigenspace n B := by rw [← hW]; exact hw
          exact orth_invol_dot_zero hBO hBI hBu (eq_neg_of_add_eq_zero_left hwB)
        have hAdiff : A.mulVec u - u ∈ negEigenspace n A := by
          simp only [negEigenspace, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
            Matrix.toLin'_apply, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hAI, Matrix.one_mulVec]
          abel
        have hself : dotProduct (A.mulVec u - u) (A.mulVec u - u) = 0 := by
          have h1 := hperp (A.mulVec u - u) hAdiff
          have h2 : dotProduct (A.mulVec u) (A.mulVec u - u) = 0 := by
            have hstep1 : dotProduct (A.mulVec u - u) (A.mulVec u) =
                dotProduct (Matrix.vecMul (A.mulVec u - u) A) u := Matrix.dotProduct_mulVec _ _ _
            have hstep2 : Matrix.vecMul (A.mulVec u - u) A = A.mulVec (A.mulVec u - u) := by
              have htr := Matrix.vecMul_transpose A (A.mulVec u - u)
              rw [orth_invol_symm hAO hAI] at htr
              exact htr
            have hstep3 : A.mulVec (A.mulVec u - u) = -(A.mulVec u - u) :=
              eq_neg_of_add_eq_zero_left hAdiff
            rw [dotProduct_comm, hstep1, hstep2, hstep3, neg_dotProduct,
              dotProduct_comm, h1, neg_zero]
          rw [sub_dotProduct, h2, h1, sub_zero]
        have hsum : ∑ j : Fin n, (A.mulVec u - u) j ^ 2 = 0 := by
          simpa [dotProduct, sq] using hself
        change A.mulVec u - u = 0
        funext i
        exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hsum i
          (Finset.mem_univ i))
    have hc := orth_invol_compl hAI
    have hmem : v ∈ LinearMap.ker (Matrix.toLin' A - LinearMap.id) ⊔ negEigenspace n A := by
      rw [hc.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hmem with ⟨u, hu, w, hw, rfl⟩
    have huB : u ∈ LinearMap.ker (Matrix.toLin' B - LinearMap.id) := by rw [← hU]; exact hu
    have hwB : w ∈ negEigenspace n B := by rw [← hW]; exact hw
    have hAu : A.mulVec u = u := sub_eq_zero.mp (LinearMap.mem_ker.mp hu)
    have hBu : B.mulVec u = u := sub_eq_zero.mp (LinearMap.mem_ker.mp huB)
    have hAw : A.mulVec w = -w := eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp hw)
    have hBw : B.mulVec w = -w := eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp hwB)
    simp only [Matrix.toLin'_apply, Matrix.mulVec_add, hAu, hBu, hAw, hBw]
  · rintro ⟨W, hWk⟩
    let E := EuclideanSpace ℝ (Fin n)
    let e : (Fin n → ℝ) ≃ₗ[ℝ] E := (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearEquiv
    let WE : Submodule ℝ E := W.map e.toLinearMap
    let Riso : E ≃ₗᵢ[ℝ] E := WEᗮ.reflection
    let Rlin : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      e.symm.toLinearMap.comp (Riso.toLinearEquiv.toLinearMap.comp e.toLinearMap)
    let A : Matrix (Fin n) (Fin n) ℝ := (Matrix.toLin').symm Rlin
    have hAR : ∀ v, A.mulVec v = Rlin v := fun v => by
      change (Matrix.toLin' A) v = Rlin v; simp [A]
    have hRsq : ∀ x : E, Riso (Riso x) = x := fun x => by
      have hm : x ∈ WEᗮ ⊔ WEᗮᗮ := by
        rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; trivial
      rcases Submodule.mem_sup.mp hm with ⟨a, ha, b, hb, rfl⟩
      rw [map_add, Submodule.reflection_mem_subspace_eq_self ha,
        Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hb,
        map_add, map_neg, Submodule.reflection_mem_subspace_eq_self ha,
        Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hb, neg_neg]
    have hAI : A * A = 1 := by
      apply (Matrix.toLin').injective; apply LinearMap.ext; intro v
      simp only [Matrix.toLin'_apply, Matrix.one_mulVec]
      rw [← Matrix.mulVec_mulVec, hAR, hAR]
      change e.symm (Riso (e (e.symm (Riso (e v))))) = v
      rw [LinearEquiv.apply_symm_apply, hRsq, LinearEquiv.symm_apply_apply]
    have hAO : A.transpose * A = 1 := by
      have hsym : ∀ x y : Fin n → ℝ, dotProduct (A.mulVec x) y = dotProduct x (A.mulVec y) := by
        intro x y
        have h1 : inner ℝ (Riso (e x)) (Riso (Riso (e y))) = inner ℝ (e x) (Riso (e y)) :=
          Riso.inner_map_map (e x) (Riso (e y))
        rw [hRsq] at h1
        rw [hAR, hAR]
        have h2 : dotProduct (Riso (e x)).ofLp (e y).ofLp =
            dotProduct (e x).ofLp (Riso (e y)).ofLp := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
            star_trivial, star_trivial, dotProduct_comm (e y).ofLp,
            dotProduct_comm (Riso (e y)).ofLp] at h1
          exact h1
        exact h2
      have h1 : A.transpose = A := by
        ext r s
        have hrs := hsym (Pi.single s 1) (Pi.single r 1)
        simp only [Matrix.transpose_apply, Matrix.mulVec, dotProduct, Pi.single_apply,
          mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hrs ⊢
        exact hrs.symm
      rw [h1, hAI]
    have hW_eq : negEigenspace n A = W := by
      ext v
      simp only [negEigenspace, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
        Matrix.toLin'_apply, hAR, Rlin, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      constructor
      · intro hv
        have he : Riso (e v) = -e v := by
          have h := congrArg e hv
          simp only [map_add, LinearEquiv.apply_symm_apply, map_zero] at h
          exact eq_neg_of_add_eq_zero_left h
        have hmem_top : e v ∈ WEᗮ ⊔ WEᗮᗮ := by
          rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; trivial
        rcases Submodule.mem_sup.mp hmem_top with ⟨a, ha, b, hb, hab⟩
        have hra : Riso a = a := Submodule.reflection_mem_subspace_eq_self ha
        have hrb : Riso b = -b := Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hb
        have h2a : (2 : ℝ) • a = 0 := by
          rw [← hab, map_add, hra, hrb] at he
          rw [two_smul]
          have h1 : a + -b + b = -(a + b) + b := congrArg (· + b) he
          simp only [neg_add_cancel_right, neg_add, add_neg_cancel_right] at h1
          have h2 : a + a = -a + a := congrArg (· + a) h1
          rw [neg_add_cancel] at h2
          exact h2
        have ha0 : a = 0 := (smul_eq_zero.mp h2a).resolve_left (by norm_num)
        have hvb : e v ∈ WEᗮᗮ := by rw [← hab, ha0, zero_add]; exact hb
        rw [Submodule.orthogonal_orthogonal] at hvb
        rcases hvb with ⟨w, hw, hwv⟩
        exact (e.injective hwv) ▸ hw
      · intro hv
        have hmem : e v ∈ WEᗮᗮ := by
          rw [Submodule.orthogonal_orthogonal]; exact ⟨v, hv, rfl⟩
        have hneg : Riso (e v) = -e v :=
          Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hmem
        change e.symm (Riso (e v)) + v = 0
        rw [hneg, map_neg, LinearEquiv.symm_apply_apply, neg_add_cancel]
    exact ⟨⟨A, hAO, hAI, hW_eq.symm ▸ hWk⟩, Subtype.ext hW_eq⟩

private lemma sqrt_involution_even (V : Type u) [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (s x : Module.End ℝ V) (_hs : s * s = 1) (hx : x * x = s) :
    let U := LinearMap.ker (s - 1);
    let W := LinearMap.ker (s + 1);
    (∀ u ∈ U, x u ∈ U) ∧ (∀ w ∈ W, x w ∈ W) ∧
    (∀ u ∈ U, x (x u) = u) ∧ (∀ w ∈ W, x (x w) = -w) ∧
    2 ∣ Module.finrank ℝ W := by
  dsimp only
  have hcomm : s * x = x * s := by rw [← hx]; simp [mul_assoc]
  have hU_inv : ∀ u ∈ LinearMap.ker (s - 1), x u ∈ LinearMap.ker (s - 1) := by
    intro u hu
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply] at hu ⊢
    have hsu : s u = u := sub_eq_zero.mp hu
    have h1 : s (x u) = x (s u) := congrFun (congrArg DFunLike.coe hcomm) u
    rw [h1, hsu, sub_self]
  have hW_inv : ∀ w ∈ LinearMap.ker (s + 1), x w ∈ LinearMap.ker (s + 1) := by
    intro w hw
    simp only [LinearMap.mem_ker, LinearMap.add_apply, Module.End.one_apply] at hw ⊢
    have hsw : s w = -w := eq_neg_of_add_eq_zero_left hw
    have h1 : s (x w) = x (s w) := congrFun (congrArg DFunLike.coe hcomm) w
    rw [h1, hsw, map_neg, neg_add_cancel]
  have hU_sq : ∀ u ∈ LinearMap.ker (s - 1), x (x u) = u := fun u hu =>
    (congrFun (congrArg DFunLike.coe hx) u).trans (sub_eq_zero.mp (LinearMap.mem_ker.mp hu))
  have hW_sq : ∀ w ∈ LinearMap.ker (s + 1), x (x w) = -w := fun w hw =>
    (congrFun (congrArg DFunLike.coe hx) w).trans (eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp hw))
  refine ⟨hU_inv, hW_inv, hU_sq, hW_sq, ?_⟩
  set W := LinearMap.ker (s + 1)
  let J : Module.End ℝ W :=
    { toFun := fun w => ⟨x w.1, hW_inv w.1 w.2⟩
      map_add' := fun a b => Subtype.ext (map_add x a.1 b.1)
      map_smul' := fun c a => Subtype.ext (map_smul x c a.1) }
  have hJsq : J * J = -1 := by apply LinearMap.ext; intro w; exact Subtype.ext (hW_sq w.1 w.2)
  have hdet1 : (LinearMap.det J) ^ 2 = (-1 : ℝ) ^ Module.finrank ℝ W := by
    have h1 : LinearMap.det (J * J) = LinearMap.det (-LinearMap.id : Module.End ℝ W) :=
      congrArg LinearMap.det hJsq
    rw [map_mul, ← sq, show (-LinearMap.id : Module.End ℝ W) = (-1 : ℝ) • LinearMap.id by ext; simp,
      LinearMap.det_smul, LinearMap.det_id, mul_one] at h1
    exact h1
  have hpos : 0 ≤ (LinearMap.det J) ^ 2 := sq_nonneg _
  rw [hdet1] at hpos
  by_contra hodd
  have hmod : Module.finrank ℝ W % 2 = 1 := by omega
  have hneg : (-1 : ℝ) ^ Module.finrank ℝ W = -1 := by
    rw [← Nat.div_add_mod (Module.finrank ℝ W) 2, hmod, pow_add, pow_mul]; norm_num
  linarith

private lemma cliff_nontrivial : Nontrivial (CliffordAlgebra negQuad10) := by
  let φ : ExteriorAlgebra ℝ (Fin 10 → ℝ) →ₐ[ℝ] ℝ :=
    ExteriorAlgebra.lift ℝ ⟨0, fun _ => by simp⟩
  have h1 : φ (CliffordAlgebra.equivExterior negQuad10 1) = 1 := by
    simp [CliffordAlgebra.equivExterior]
  refine ⟨⟨1, 0, fun h => ?_⟩⟩
  have h0 : φ (CliffordAlgebra.equivExterior negQuad10 0) = 0 := by simp
  rw [← h] at h0; linarith

private lemma cliff_ei_sq (i : Fin 10) :
    CliffordAlgebra.ι negQuad10 (Pi.single i 1) * CliffordAlgebra.ι negQuad10 (Pi.single i 1) = -1 := by
  rw [CliffordAlgebra.ι_sq_scalar]
  have hq : negQuad10 (Pi.single i 1) = -1 := by
    simp [negQuad10, QuadraticMap.sq, Pi.single_apply]
  rw [hq, map_neg, map_one]

private lemma cliff_ei_anticomm {i j : Fin 10} (hij : i ≠ j) :
    CliffordAlgebra.ι negQuad10 (Pi.single i 1) * CliffordAlgebra.ι negQuad10 (Pi.single j 1) =
    -(CliffordAlgebra.ι negQuad10 (Pi.single j 1) * CliffordAlgebra.ι negQuad10 (Pi.single i 1)) := by
  have hsum := CliffordAlgebra.ι_mul_ι_add_swap (Q := negQuad10) (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))
  have hbil : QuadraticMap.polar negQuad10 (Pi.single i 1) (Pi.single j 1) = 0 := by
    unfold QuadraticMap.polar negQuad10
    simp only [QuadraticMap.neg_apply, sum_apply, QuadraticMap.comp_apply,
      LinearMap.proj_apply, QuadraticMap.sq_apply, Pi.add_apply, Pi.single_apply]
    have h0 : ∑ k : Fin 10, (if k = i then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro k _
      by_cases hki : k = i
      · subst hki; simp [hij]
      · simp [hki]
    have hexp : ∑ k : Fin 10, ((if k = i then (1 : ℝ) else 0) + (if k = j then (1 : ℝ) else 0)) *
          ((if k = i then (1 : ℝ) else 0) + (if k = j then (1 : ℝ) else 0)) =
        (∑ k : Fin 10, (if k = i then (1 : ℝ) else 0) * (if k = i then (1 : ℝ) else 0)) +
        (∑ k : Fin 10, (if k = j then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0)) +
        2 * ∑ k : Fin 10, (if k = i then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro k _; ring
    linarith
  rw [hbil, map_zero] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

private lemma blade_anticomm {i : Fin 10} {L : List (Fin 10)} (hnot : ∀ j ∈ L, i ≠ j) :
    cliffBlade L * CliffordAlgebra.ι negQuad10 (Pi.single i 1) =
    ((-1 : ℝ) ^ L.length) • (CliffordAlgebra.ι negQuad10 (Pi.single i 1) * cliffBlade L) := by
  induction L with
  | nil => simp [cliffBlade]
  | cons j L ih =>
    simp only [cliffBlade, List.length_cons, pow_succ, mul_assoc]
    have hij : j ≠ i := (hnot j (by simp)).symm
    have ih' := ih (fun k hk => hnot k (by simp [hk]))
    rw [ih', mul_smul_comm, ← mul_assoc (CliffordAlgebra.ι _ _), cliff_ei_anticomm hij,
      neg_mul, mul_assoc, smul_neg, mul_neg, mul_one, neg_smul]

private lemma blade_sq_aux (L : List (Fin 10)) (hL : L.Pairwise (· ≠ ·)) :
    cliffBlade L * cliffBlade L =
      algebraMap ℝ (CliffordAlgebra negQuad10) ((-1 : ℝ) ^ (L.length * (L.length + 1) / 2)) := by
  induction L with
  | nil => simp [cliffBlade]
  | cons i L ih =>
    rcases List.pairwise_cons.mp hL with ⟨hnot, hL'⟩
    calc cliffBlade (i :: L) * cliffBlade (i :: L)
        = CliffordAlgebra.ι negQuad10 (Pi.single i 1) *
            (cliffBlade L * CliffordAlgebra.ι negQuad10 (Pi.single i 1)) * cliffBlade L := by
          simp only [cliffBlade, mul_assoc]
      _ = ((-1 : ℝ) ^ L.length) •
            ((CliffordAlgebra.ι negQuad10 (Pi.single i 1) *
              CliffordAlgebra.ι negQuad10 (Pi.single i 1)) * (cliffBlade L * cliffBlade L)) := by
          rw [blade_anticomm hnot, mul_smul_comm, smul_mul_assoc]; congr 1; simp only [mul_assoc]
      _ = ((-1 : ℝ) ^ L.length) • ((-1) *
            algebraMap ℝ (CliffordAlgebra negQuad10) ((-1 : ℝ) ^ (L.length * (L.length + 1) / 2))) := by
          rw [cliff_ei_sq, ih hL']
      _ = algebraMap ℝ (CliffordAlgebra negQuad10)
            ((-1 : ℝ) ^ ((L.length + 1) * (L.length + 2) / 2)) := by
          rw [Algebra.smul_def, neg_one_mul, ← map_neg, ← map_mul]
          congr 1
          have hexp : (L.length + 1) * (L.length + 2) / 2 =
              L.length * (L.length + 1) / 2 + L.length + 1 := by
            have h1 : (L.length + 1) * (L.length + 2) = L.length * (L.length + 1) + 2 * (L.length + 1) := by ring
            rw [h1, Nat.add_mul_div_left _ _ (by norm_num)]; omega
          rw [hexp, pow_add, pow_add, pow_one]; ring

end OMA.P_mo_321675

open OMA.P_mo_321675 OMA.S_mo_321675 in
theorem OMA.solution : type_of% @OMA.S_mo_321675.main := by
  refine ⟨⟨finrank_sp8C, finrank_slC 6 (by norm_num), finrank_slC 2 (by norm_num), finrank_so10C,
      by rw [finrank_sp8C], by rw [finrank_slC 6 (by norm_num), finrank_slC 2 (by norm_num)],
      by rw [finrank_so10C], by norm_num, ⟨by norm_num, by norm_num⟩⟩,
    fun n k => ⟨fun A hO hI hk => orth_invol_trace hO hI hk, grassmannian_bijection n k⟩,
    sqrt_involution_even, ?_⟩
  refine ⟨fun L hL => ?_, fun k hk hle => ?_, by decide, fun u v hu hv horth => ?_⟩
  · have hsq := blade_sq_aux L hL
    refine ⟨hsq, ?_⟩
    rw [hsq, show (-1 : CliffordAlgebra negQuad10) = algebraMap ℝ _ (-1) by simp]
    haveI : Nontrivial (CliffordAlgebra negQuad10) := cliff_nontrivial
    rw [(RingHom.injective (algebraMap ℝ (CliffordAlgebra negQuad10))).eq_iff]
    set m := L.length
    have hpar : (-1 : ℝ) ^ (m * (m + 1) / 2) = -1 ↔ (m * (m + 1) / 2) % 2 = 1 := by
      constructor
      · intro h; by_contra hne
        have hm0 : (m * (m + 1) / 2) % 2 = 0 := by omega
        have hp : (-1 : ℝ) ^ (m * (m + 1) / 2) = 1 := by
          rw [← Nat.div_add_mod (m * (m + 1) / 2) 2, hm0, add_zero, pow_mul]; norm_num
        linarith
      · intro h
        rw [← Nat.div_add_mod (m * (m + 1) / 2) 2, h, pow_add, pow_mul]; norm_num
    rw [hpar]
    have hmod4 : m = 4 * (m / 4) + m % 4 := (Nat.div_add_mod m 4).symm
    have hlt4 : m % 4 < 4 := Nat.mod_lt m (by norm_num)
    set q := m / 4; set r := m % 4
    have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases this with hr | hr | hr | hr <;> rw [hmod4, hr]
    · have : (4 * q + 0) * (4 * q + 0 + 1) / 2 = 2 * (q * (4 * q + 1)) := by
        have h1 : (4 * q + 0) * (4 * q + 0 + 1) = 4 * (q * (4 * q + 1)) := by ring
        rw [h1]; omega
      rw [this]; omega
    · have : (4 * q + 1) * (4 * q + 1 + 1) / 2 = 2 * (q * (4 * q + 3)) + 1 := by
        have h1 : (4 * q + 1) * (4 * q + 1 + 1) = 4 * (q * (4 * q + 3)) + 2 := by ring
        rw [h1]; omega
      rw [this]; omega
    · have : (4 * q + 2) * (4 * q + 2 + 1) / 2 = 2 * (q * (4 * q + 5) + 1) + 1 := by
        have h1 : (4 * q + 2) * (4 * q + 2 + 1) = 4 * (q * (4 * q + 5) + 1) + 2 := by ring
        rw [h1]; omega
      rw [this]; omega
    · have : (4 * q + 3) * (4 * q + 3 + 1) / 2 = 2 * (q * (4 * q + 7) + 3) := by
        have h1 : (4 * q + 3) * (4 * q + 3 + 1) = 4 * (q * (4 * q + 7) + 3) := by ring
        rw [h1]; omega
      rw [this]; omega
  · have : k = 0 ∨ k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8 ∨ k = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have hu2 : CliffordAlgebra.ι negQuad10 u * CliffordAlgebra.ι negQuad10 u = -1 := by
      rw [CliffordAlgebra.ι_sq_scalar, hu, map_neg, map_one]
    have hv2 : CliffordAlgebra.ι negQuad10 v * CliffordAlgebra.ι negQuad10 v = -1 := by
      rw [CliffordAlgebra.ι_sq_scalar, hv, map_neg, map_one]
    have hsum := CliffordAlgebra.ι_mul_ι_add_swap (Q := negQuad10) u v
    have hpol : QuadraticMap.polar negQuad10 u v = 0 := by
      have h1 : negQuad10 (u + v) = negQuad10 u + negQuad10 v - 2 * ∑ i : Fin 10, u i * v i := by
        simp only [negQuad10, QuadraticMap.neg_apply, sum_apply, QuadraticMap.comp_apply,
          LinearMap.proj_apply, QuadraticMap.sq_apply, Pi.add_apply]
        have hexp : ∑ i : Fin 10, (u i + v i) * (u i + v i) =
            (∑ i : Fin 10, u i * u i) + (∑ i : Fin 10, v i * v i) + 2 * ∑ i : Fin 10, u i * v i := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i _; ring
        linarith
      unfold QuadraticMap.polar; linarith
    rw [hpol, map_zero] at hsum
    have hanti : CliffordAlgebra.ι negQuad10 v * CliffordAlgebra.ι negQuad10 u =
        -(CliffordAlgebra.ι negQuad10 u * CliffordAlgebra.ι negQuad10 v) :=
      eq_neg_of_add_eq_zero_right hsum
    calc (CliffordAlgebra.ι negQuad10 u * CliffordAlgebra.ι negQuad10 v) *
          (CliffordAlgebra.ι negQuad10 u * CliffordAlgebra.ι negQuad10 v)
        = CliffordAlgebra.ι negQuad10 u *
            (CliffordAlgebra.ι negQuad10 v * CliffordAlgebra.ι negQuad10 u) *
            CliffordAlgebra.ι negQuad10 v := by simp only [mul_assoc]
      _ = -(CliffordAlgebra.ι negQuad10 u * CliffordAlgebra.ι negQuad10 u *
            (CliffordAlgebra.ι negQuad10 v * CliffordAlgebra.ι negQuad10 v)) := by
          rw [hanti, mul_neg, neg_mul]; congr 1; simp only [mul_assoc]
      _ = -1 := by rw [hu2, hv2]; norm_num
