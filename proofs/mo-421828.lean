import OMAStatements.S_mo_421828
import Mathlib

open OMA.S_mo_421828

theorem OMA.solution : type_of% @OMA.S_mo_421828.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Reflection matrix R = diag(1,...,1,-1) in O(m+1)
    intro m v A
    have hRsq : reflMat m * reflMat m = 1 := by
      unfold reflMat
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases h : i = j
      · subst h
        by_cases hi : i.val < m <;> simp [hi]
      · simp [Matrix.diagonal, h]
    have hRt : Matrix.transpose (reflMat m) = reflMat m := by
      unfold reflMat; simp
    have hRdet : (reflMat m).det = -1 := by
      unfold reflMat
      rw [Matrix.det_diagonal]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨m, Nat.lt_succ_self m⟩)]
      have hlast : (if (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).val < m then (1 : ℝ) else -1) = -1 := by simp
      have hrest : ∏ i ∈ Finset.univ.erase (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)),
          (if i.val < m then (1 : ℝ) else -1) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        have hne : i.val ≠ m := fun heq => (Finset.ne_of_mem_erase hi) (Fin.ext heq)
        have hlt : i.val < m := by have := i.isLt; omega
        simp [hlt]
      rw [hlast, hrest, mul_one]
    have hfix : v ⟨m, Nat.lt_succ_self m⟩ = 0 → Matrix.mulVec (reflMat m) v = v := by
      intro hv; ext i
      unfold reflMat
      rw [Matrix.mulVec_diagonal]
      by_cases hi : i.val < m
      · simp [hi]
      · have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by have := i.isLt; dsimp only; omega)
        subst heq; simp [hv]
    have hneg : Matrix.mulVec (reflMat m) (Pi.single ⟨m, Nat.lt_succ_self m⟩ 1) =
        -Pi.single ⟨m, Nat.lt_succ_self m⟩ 1 := by
      ext i; unfold reflMat; rw [Matrix.mulVec_diagonal]
      by_cases heq : i = ⟨m, Nat.lt_succ_self m⟩
      · subst heq; simp
      · simp [heq]
    have hconj : Matrix.transpose A * A = 1 →
        Matrix.transpose (reflMat m * A * reflMat m) * (reflMat m * A * reflMat m) = 1 ∧
        (reflMat m * A * reflMat m).det = A.det := by
      intro hO
      refine ⟨?_, ?_⟩
      · rw [Matrix.transpose_mul, Matrix.transpose_mul, hRt]
        calc reflMat m * (Matrix.transpose A * reflMat m) * (reflMat m * A * reflMat m)
            = reflMat m * Matrix.transpose A * (reflMat m * reflMat m) * A * reflMat m := by
              simp only [Matrix.mul_assoc]
          _ = reflMat m * (Matrix.transpose A * A) * reflMat m := by
              rw [hRsq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = reflMat m * reflMat m := by rw [hO, Matrix.mul_one]
          _ = 1 := hRsq
      · rw [Matrix.det_mul, Matrix.det_mul, hRdet]; ring
    exact ⟨hRsq, hRt, hRdet, hfix, hneg, hconj⟩
  · -- (2) Even collar metric implies vanishing second fundamental form h'(0) = 0
    intro h hdiff heven
    have h1 : HasDerivAt (fun t : ℝ => h (-t)) (deriv h 0 * (-1)) 0 := by
      have hd0 : HasDerivAt h (deriv h 0) (-0) := by simpa using hdiff.hasDerivAt
      have hcomp := hd0.comp 0 (hasDerivAt_neg (0 : ℝ))
      exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    have heq : (fun t : ℝ => h (-t)) = h := funext heven
    rw [heq] at h1
    have h2 : deriv h 0 = deriv h 0 * (-1) := hdiff.hasDerivAt.unique h1
    linarith
  · -- (3) Clifford algebra reflection and Spin(m) commutation
    intro m v u w
    let e : Fin (m + 1) → ℝ := Pi.single ⟨m, Nat.lt_succ_self m⟩ 1
    let ι := CliffordAlgebra.ι (euclidQ m)
    have hQ_e : euclidQ m e = 1 := by
      simp [euclidQ, QuadraticMap.weightedSumSquares_apply, e, Pi.single_apply]
    have hpolar : ∀ x y : Fin (m + 1) → ℝ, QuadraticMap.polar (euclidQ m) x y = 2 * ∑ i : Fin (m + 1), x i * y i := by
      intro x y
      simp only [QuadraticMap.polar, euclidQ, QuadraticMap.weightedSumSquares_apply, Pi.add_apply,
        smul_eq_mul, one_mul, ← Finset.sum_sub_distrib]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have he_sq : ι e * ι e = 1 := by
      rw [CliffordAlgebra.ι_sq_scalar, hQ_e, map_one]
    have hanti : ∀ x : Fin (m + 1) → ℝ, ι e * ι x + ι x * ι e =
        algebraMap ℝ (CliffordAlgebra (euclidQ m)) (2 * x ⟨m, Nat.lt_succ_self m⟩) := by
      intro x
      rw [CliffordAlgebra.ι_mul_ι_add_swap, hpolar e x]
      congr 2
      simp [e, Pi.single_apply]
    have hrefl : -(ι e * ι v * ι e) = ι (Matrix.mulVec (reflMat m) v) := by
      have hsub : ι e * ι v = algebraMap ℝ (CliffordAlgebra (euclidQ m)) (2 * v ⟨m, Nat.lt_succ_self m⟩) - ι v * ι e :=
        eq_sub_of_add_eq (hanti v)
      have hcalc : -(ι e * ι v * ι e) = ι v - (2 * v ⟨m, Nat.lt_succ_self m⟩) • ι e := by
        rw [hsub, sub_mul, mul_assoc, he_sq, mul_one, ← Algebra.smul_def]
        abel
      rw [hcalc]
      have hvec : Matrix.mulVec (reflMat m) v = v - (2 * v ⟨m, Nat.lt_succ_self m⟩) • e := by
        ext i; unfold reflMat; rw [Matrix.mulVec_diagonal]
        by_cases hi : i.val < m
        · have hne : i ≠ ⟨m, Nat.lt_succ_self m⟩ := fun h => by
            have := congrArg Fin.val h; dsimp only at this; omega
          simp [hi, e, hne]
        · have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by have := i.isLt; dsimp only; omega)
          subst heq; simp [e]; ring
      rw [hvec, map_sub, map_smul]
    have hcomm : u ⟨m, Nat.lt_succ_self m⟩ = 0 → w ⟨m, Nat.lt_succ_self m⟩ = 0 →
        ι e * (ι u * ι w) = (ι u * ι w) * ι e := by
      intro hu hw
      have hu_a : ι e * ι u = -(ι u * ι e) := by
        have := hanti u; rw [hu] at this; simp at this; exact eq_neg_of_add_eq_zero_left this
      have hw_a : ι e * ι w = -(ι w * ι e) := by
        have := hanti w; rw [hw] at this; simp at this; exact eq_neg_of_add_eq_zero_left this
      calc ι e * (ι u * ι w) = (ι e * ι u) * ι w := by rw [mul_assoc]
        _ = (-(ι u * ι e)) * ι w := by rw [hu_a]
        _ = -(ι u * (ι e * ι w)) := by rw [neg_mul, mul_assoc]
        _ = -(ι u * (-(ι w * ι e))) := by rw [hw_a]
        _ = (ι u * ι w) * ι e := by rw [mul_neg, neg_neg, mul_assoc]
    exact ⟨he_sq, hrefl, hcomm⟩
  · -- (4) Cech 2-cocycle coboundary equivalence under doubling fold map
    intro I ω
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨fun a b => c (foldIdx a) (foldIdx b), fun a b d => hc _ _ _⟩
    · rintro ⟨cd, hcd⟩
      exact ⟨fun i j => cd (Sum.inl i) (Sum.inl j), fun i j k => hcd (Sum.inl i) (Sum.inl j) (Sum.inl k)⟩
