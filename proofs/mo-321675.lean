import OMAStatements.S_mo_321675
import Mathlib

universe u

namespace OMA_H_S
open OMA.S_mo_321675 Matrix

def symM (n : ℕ) : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {A | A.transpose = A}
  add_mem' := fun {A B} hA hB => by
    simp only [Set.mem_ofPred_eq] at hA hB ⊢; rw [Matrix.transpose_add, hA, hB]
  zero_mem' := by simp
  smul_mem' := fun c A hA => by
    simp only [Set.mem_ofPred_eq] at hA ⊢; rw [Matrix.transpose_smul, hA]

def symE (n : ℕ) : symM n ≃ₗ[ℂ] ({p : Fin n × Fin n // p.1 ≤ p.2} → ℂ) where
  toFun A p := A.1 p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨Matrix.of fun i j => if h : i ≤ j then f ⟨(i,j),h⟩ else f ⟨(j,i), le_of_not_ge h⟩, by
    change Matrix.transpose _ = _
    ext i j
    simp only [transpose_apply, of_apply]
    rcases lt_trichotomy i j with h | h | h
    · rw [dif_neg (not_le.mpr h), dif_pos h.le]
    · subst h; rfl
    · rw [dif_pos h.le, dif_neg (not_le.mpr h)]⟩
  left_inv A := by
    apply Subtype.ext
    ext i j
    simp only [of_apply]
    split_ifs with h
    · rfl
    · have : A.1.transpose = A.1 := A.2
      exact congrFun (congrFun this i) j
  right_inv f := by
    funext ⟨⟨i,j⟩, h⟩
    simp only [of_apply]
    rw [dif_pos h]

def skE (n : ℕ) : soC n ≃ₗ[ℂ] ({p : Fin n × Fin n // p.1 < p.2} → ℂ) where
  toFun A p := A.1 p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨Matrix.of fun i j => if h : i < j then f ⟨(i,j),h⟩ else if h' : j < i then -f ⟨(j,i), h'⟩ else 0, by
    change Matrix.transpose _ = -_
    ext i j
    simp only [transpose_apply, of_apply, Matrix.neg_apply]
    rcases lt_trichotomy i j with h | h | h
    · rw [dif_neg (lt_asymm h), dif_pos h, dif_pos h]
    · subst h; simp
    · rw [dif_pos h, dif_neg (lt_asymm h), dif_pos h, neg_neg]⟩
  left_inv A := by
    have hA : A.1.transpose = -A.1 := A.2
    have e : ∀ i j, A.1 j i = -A.1 i j := fun i j => congrFun (congrFun hA i) j
    apply Subtype.ext
    ext i j
    simp only [of_apply]
    split_ifs with h h'
    · rfl
    · rw [e i j, neg_neg]
    · have : i = j := le_antisymm (not_lt.mp h') (not_lt.mp h)
      subst this
      have := e i i
      linear_combination (-1/2 : ℂ) * this
  right_inv f := by
    funext ⟨⟨i,j⟩, h⟩
    simp only [of_apply]
    rw [dif_pos h]

lemma so_dim : Module.finrank ℂ (soC 10) = 45 := by
  rw [(skE 10).finrank_eq, Module.finrank_fintype_fun_eq_card]
  decide

lemma sl_dim (n : ℕ) (hn : 0 < n) : Module.finrank ℂ (slC n) = n * n - 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap (Fin n) ℂ ℂ)
  have hs : Function.Surjective (Matrix.traceLinearMap (Fin n) ℂ ℂ) := by
    intro c
    refine ⟨Matrix.single ⟨0,hn⟩ ⟨0,hn⟩ c, ?_⟩
    simp
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_self, Module.finrank_matrix] at h
  simp at h
  unfold slC
  omega

lemma J1 : sympJ8.transpose = -sympJ8 := by
  ext i j
  simp only [sympJ8, transpose_apply, of_apply, Matrix.neg_apply]
  split_ifs <;> first | omega | simp

lemma J2 : sympJ8 * sympJ8 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sympJ8, Matrix.mul_apply, Fin.sum_univ_eight, Matrix.one_apply]

lemma sp_iff (A : Matrix (Fin 8) (Fin 8) ℂ) : A ∈ sp8C ↔ sympJ8 * A ∈ symM 8 := by
  change A.transpose * sympJ8 + sympJ8 * A = 0 ↔ (sympJ8 * A).transpose = sympJ8 * A
  rw [transpose_mul, J1, Matrix.mul_neg, neg_eq_iff_add_eq_zero, add_comm]

def spE : sp8C ≃ₗ[ℂ] symM 8 where
  toFun A := ⟨sympJ8 * A.1, (sp_iff _).1 A.2⟩
  map_add' _ _ := by apply Subtype.ext; simp [Matrix.mul_add]
  map_smul' _ _ := by apply Subtype.ext; simp
  invFun B := ⟨-(sympJ8 * B.1), (sp_iff _).2 (by
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, J2, Matrix.neg_mul, Matrix.one_mul, neg_neg]
    exact B.2)⟩
  left_inv A := by
    apply Subtype.ext
    simp [← Matrix.mul_assoc, J2]
  right_inv B := by
    apply Subtype.ext
    simp [← Matrix.mul_assoc, J2]

lemma sp_dim : Module.finrank ℂ sp8C = 36 := by
  rw [spE.finrank_eq, (symE 8).finrank_eq, Module.finrank_fintype_fun_eq_card]
  decide

lemma mem_neg (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (v) : v ∈ negEigenspace n A ↔ A *ᵥ v + v = 0 := by
  simp [negEigenspace]

lemma symm_of (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (h1 : A.transpose * A = 1) (h2 : A * A = 1) :
    A.transpose = A := by
  calc A.transpose = A.transpose * (A * A) := by rw [h2, Matrix.mul_one]
    _ = A := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

lemma tr (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (h2 : A * A = 1)
    (hk : Module.finrank ℝ (negEigenspace n A) = k) : A.trace = (n:ℝ) - 2*k := by
  set P : Matrix (Fin n) (Fin n) ℝ := (1/2 : ℝ) • (1 - A) with hP
  have hproj : LinearMap.IsProj (negEigenspace n A) (Matrix.toLin' P) := by
    constructor
    · intro v
      rw [mem_neg, Matrix.toLin'_apply, Matrix.mulVec_mulVec]
      have : A * P = -P := by
        rw [hP, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, h2, ← smul_neg, neg_sub]
      rw [this, Matrix.neg_mulVec, neg_add_cancel]
    · intro v hv
      rw [mem_neg] at hv
      have : A *ᵥ v = -v := eq_neg_of_add_eq_zero_left hv
      rw [Matrix.toLin'_apply, hP, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, this,
        sub_neg_eq_add, ← two_smul ℝ v, smul_smul]
      norm_num
  have := hproj.trace
  rw [Matrix.trace_toLin'_eq, hk, hP, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one] at this
  simp at this
  linarith

lemma inj (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ) (a1 : A.transpose * A = 1) (a2 : A * A = 1)
    (b1 : B.transpose * B = 1) (b2 : B * B = 1) (h : negEigenspace n A = negEigenspace n B) : A = B := by
  have key : ∀ A B : Matrix (Fin n) (Fin n) ℝ, B * B = 1 → negEigenspace n B ≤ negEigenspace n A →
      A * B = A - B + 1 := by
    intro A B b2 h
    have : A * (1 - B) = -(1 - B) := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro v
      have hm : (1 - B) *ᵥ v ∈ negEigenspace n B := by
        rw [mem_neg, Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, b2, ← Matrix.add_mulVec]
        simp
      have := (mem_neg _ _ _).1 (h hm)
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]
      exact eq_neg_of_add_eq_zero_left this
    rw [Matrix.mul_sub, Matrix.mul_one] at this
    have e : A * B = A - (A - A * B) := by abel
    rw [e, this]; abel
  have h1 := key A B b2 h.ge
  have h2 := key B A a2 h.le
  have h3 := congrArg Matrix.transpose h1
  rw [transpose_mul, transpose_add, transpose_sub, symm_of n A a1 a2, symm_of n B b1 b2,
    transpose_one, h2] at h3
  ext i j
  have := congrFun (congrFun h3 i) j
  simp only [Matrix.add_apply, Matrix.sub_apply] at this
  linarith

lemma surj (n : ℕ) (W : Submodule ℝ (Fin n → ℝ)) : ∃ A : Matrix (Fin n) (Fin n) ℝ,
    A.transpose * A = 1 ∧ A * A = 1 ∧ negEigenspace n A = W := by
  let e := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  let W' : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := W.map e.symm.toLinearMap
  let φ := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
  let P := φ.symm W'.starProjection
  have hs : star P = P := by
    have : star W'.starProjection = W'.starProjection := isSelfAdjoint_starProjection W'
    change star (φ.symm W'.starProjection) = φ.symm W'.starProjection
    exact (φ.symm.map_star' _).symm.trans (congrArg φ.symm this)
  have hi : P * P = P := by
    have : W'.starProjection * W'.starProjection = W'.starProjection :=
      W'.isIdempotentElem_starProjection
    simp only [P, ← map_mul, this]
  have ht : P.transpose = P := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hs
    exact hs
  have h2 : (1 - P - P) * (1 - P - P) = 1 := by
    have : (1 - P - P) * (1 - P - P) = 1 - P - P - P - P + (P*P + P*P + P*P + P*P) := by noncomm_ring
    rw [this, hi]; abel
  refine ⟨1 - P - P, ?_, h2, ?_⟩
  · rw [transpose_sub, transpose_sub, transpose_one, ht, h2]
  · ext v
    have hPv : P *ᵥ v = e (W'.starProjection (e.symm v)) := by
      have := Matrix.ofLp_toEuclideanCLM (𝕜 := ℝ) P (e.symm v)
      simp only [P, φ, StarAlgEquiv.apply_symm_apply] at this
      exact this.symm
    have hW : P *ᵥ v = v ↔ v ∈ W := by
      rw [hPv]
      constructor
      · intro h
        have h' : W'.starProjection (e.symm v) = e.symm v := by
          apply e.injective; rw [h, e.apply_symm_apply]
        have := Submodule.starProjection_eq_self_iff.1 h'
        obtain ⟨w, hw, hwe⟩ := this
        have : w = v := e.symm.injective hwe
        exact this ▸ hw
      · intro h
        have : e.symm v ∈ W' := ⟨v, h, rfl⟩
        rw [Submodule.starProjection_eq_self_iff.2 this, e.apply_symm_apply]
    rw [mem_neg, ← hW, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
    constructor
    · intro h
      funext i
      have := congrFun h i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at this
      linarith
    · intro h
      rw [h]; abel

lemma Qs (i : Fin 10) : negQuad10 (Pi.single i 1) = -1 := by
  simp [negQuad10, QuadraticMap.sum_apply, Pi.single_apply]

lemma polar0 (u v : Fin 10 → ℝ) (h : ∑ i, u i * v i = 0) :
    CliffordAlgebra.ι negQuad10 u * CliffordAlgebra.ι negQuad10 v =
      -(CliffordAlgebra.ι negQuad10 v * CliffordAlgebra.ι negQuad10 u) := by
  apply eq_neg_of_add_eq_zero_left
  rw [CliffordAlgebra.ι_mul_ι_add_swap]
  have : QuadraticMap.polar negQuad10 u v = 0 := by
    have e : ∀ i, (u i + v i) * (u i + v i) = u i * u i + v i * v i + 2 * (u i * v i) := fun i => by ring
    simp [QuadraticMap.polar, negQuad10, QuadraticMap.sum_apply, e, Finset.sum_add_distrib, ← Finset.mul_sum, h]
  rw [this, map_zero]

lemma anti (i : Fin 10) (L : List (Fin 10)) (h : ∀ j ∈ L, i ≠ j) :
    CliffordAlgebra.ι negQuad10 (Pi.single i 1) * cliffBlade L =
      (-1 : ℝ)^L.length • (cliffBlade L * CliffordAlgebra.ι negQuad10 (Pi.single i 1)) := by
  induction L with
  | nil => simp [cliffBlade]
  | cons j L ih =>
    have hij : i ≠ j := h j (by simp)
    have h0 : ∑ k, (Pi.single i 1 : Fin 10 → ℝ) k * (Pi.single j 1 : Fin 10 → ℝ) k = 0 := by
      simp [Pi.single_apply, hij.symm]
    simp only [cliffBlade, List.length_cons]
    rw [← mul_assoc, polar0 _ _ h0, neg_mul, mul_assoc, ih (fun k hk => h k (by simp [hk])),
      mul_smul_comm, pow_succ, mul_neg_one, neg_smul, mul_assoc]

lemma sq (L : List (Fin 10)) (h : L.Pairwise (· ≠ ·)) :
    cliffBlade L * cliffBlade L =
      algebraMap ℝ (CliffordAlgebra negQuad10) ((-1 : ℝ) ^ (L.length * (L.length + 1) / 2)) := by
  induction L with
  | nil => simp [cliffBlade]
  | cons i L ih =>
    rw [List.pairwise_cons] at h
    have a := anti i L h.1
    have hex : (L.length+1) * (L.length+1+1) / 2 = L.length * (L.length+1)/2 + (L.length+1) := by
      have : (L.length+1) * (L.length+1+1) = L.length * (L.length+1) + (L.length+1)*2 := by ring
      omega
    have b : cliffBlade L * CliffordAlgebra.ι negQuad10 (Pi.single i 1) =
        (-1 : ℝ)^L.length • (CliffordAlgebra.ι negQuad10 (Pi.single i 1) * cliffBlade L) := by
      rw [a, smul_smul, ← mul_pow]; simp
    simp only [cliffBlade, List.length_cons]
    rw [mul_assoc, ← mul_assoc (cliffBlade L), b, smul_mul_assoc, mul_smul_comm, mul_assoc,
      ← mul_assoc (CliffordAlgebra.ι negQuad10 (Pi.single i 1)), CliffordAlgebra.ι_sq_scalar, Qs, ih h.2,
      ← map_mul, Algebra.smul_def, ← map_mul, hex, pow_add, pow_succ]
    congr 1
    ring

end OMA_H_S

open OMA.S_mo_321675 OMA_H_S Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_321675.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have a := sp_dim
    have b := sl_dim 6 (by norm_num)
    have c := sl_dim 2 (by norm_num)
    have d := so_dim
    rw [a, b, c, d]
    norm_num
  · intro n k
    refine ⟨fun A _ h2 hk => tr n k A h2 hk, fun A => ⟨negEigenspace n A.1, A.2.2.2⟩, ⟨?_, ?_⟩, fun _ => rfl⟩
    · intro A B h
      apply Subtype.ext
      exact inj n _ _ A.2.1 A.2.2.1 B.2.1 B.2.2.1 (congrArg Subtype.val h)
    · intro W
      obtain ⟨A, h1, h2, h3⟩ := surj n W.1
      refine ⟨⟨A, h1, h2, by rw [h3]; exact W.2⟩, ?_⟩
      apply Subtype.ext
      exact h3
  · intro V _ _ _ s x hs hx
    intro U W
    have comm : ∀ v, s (x v) = x (s v) := by
      intro v
      rw [← hx]; rfl
    have hU : ∀ u ∈ U, s u = u := by
      intro u hu
      have : s u - u = 0 := by simpa [U] using hu
      exact sub_eq_zero.mp this
    have hW : ∀ w ∈ W, s w = -w := by
      intro w hw
      have : s w + w = 0 := by simpa [W] using hw
      exact eq_neg_of_add_eq_zero_left this
    have h1 : ∀ u ∈ U, x u ∈ U := by
      intro u hu
      have : s (x u) - x u = 0 := by rw [comm, hU u hu, sub_self]
      simpa [U] using this
    have h2 : ∀ w ∈ W, x w ∈ W := by
      intro w hw
      have : s (x w) + x w = 0 := by rw [comm, hW w hw, map_neg, neg_add_cancel]
      simpa [W] using this
    have h3 : ∀ w ∈ W, x (x w) = -w := by
      intro w hw
      rw [← hW w hw, ← hx]; rfl
    refine ⟨h1, h2, fun u hu => ?_, h3, ?_⟩
    · conv_rhs => rw [← hU u hu, ← hx]
      rfl
    · let y : Module.End ℝ W := x.restrict h2
      have hy : y * y = (-1 : ℝ) • (1 : Module.End ℝ W) := by
        apply LinearMap.ext
        intro w
        apply Subtype.ext
        simp only [LinearMap.smul_apply, Module.End.one_apply, neg_one_smul]
        exact h3 w.1 w.2
      have := congrArg LinearMap.det hy
      rw [map_mul, LinearMap.det_smul, map_one, mul_one] at this
      rcases Nat.even_or_odd (Module.finrank ℝ W) with h | h
      · exact h.two_dvd
      · rw [h.neg_one_pow] at this
        nlinarith [mul_self_nonneg (LinearMap.det y)]
  · have : Invertible (2:ℝ) := invertibleOfNonzero two_ne_zero
    have : Nontrivial (CliffordAlgebra negQuad10) :=
      (CliffordAlgebra.equivExterior negQuad10).toEquiv.nontrivial
    refine ⟨fun L h => ⟨sq L h, ?_⟩, ?_, by decide, ?_⟩
    · have hl : L.length ≤ 10 := by
        have := List.Nodup.length_le_card (show L.Nodup from h)
        simpa using this
      rw [sq L h, ← map_one (algebraMap ℝ (CliffordAlgebra negQuad10)), ← map_neg,
        (algebraMap ℝ (CliffordAlgebra negQuad10)).injective.eq_iff]
      generalize L.length = n at hl ⊢
      interval_cases n <;> norm_num
    · intro k hk hk'
      interval_cases k <;> omega
    · intro u v hu hv h
      have e : CliffordAlgebra.ι negQuad10 v * CliffordAlgebra.ι negQuad10 u =
          -(CliffordAlgebra.ι negQuad10 u * CliffordAlgebra.ι negQuad10 v) := by
        rw [polar0 u v h, neg_neg]
      rw [mul_assoc, ← mul_assoc (CliffordAlgebra.ι negQuad10 v), e, neg_mul, mul_neg, mul_assoc,
        CliffordAlgebra.ι_sq_scalar, hv, ← mul_assoc, CliffordAlgebra.ι_sq_scalar, hu, ← map_mul]
      simp
