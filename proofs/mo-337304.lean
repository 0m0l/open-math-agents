import OMAStatements.S_mo_337304

open scoped BigOperators TensorProduct

namespace OMA.P_mo_337304

open OMA.S_mo_337304

variable {I R V : Type} [Fintype I] [Fintype R]
  [AddCommGroup V] [Module ℂ V]

private theorem mixed_eigenvector [DecidableEq R]
    (weight : I → ℂ) (simpleRoot : I → ℂ) (a : R)
    (H : I → V →ₗ[ℂ] V) (E F : R → V →ₗ[ℂ] V) (v : V)
    (hCartan : ∀ i, H i v = weight i • v)
    (hRaise : ∀ b, E b v = 0)
    (hCartanLower : ∀ i, H i (F a v) = (weight i - simpleRoot i) • F a v)
    (hRaiseLower : ∀ b, E b (F a v) =
      if b = a then weightPair weight simpleRoot • v else 0) :
    crossCasimir H E F (alternatingTensor F v a) =
      (weightPair weight weight - 2 * weightPair weight simpleRoot) •
        alternatingTensor F v a := by
  let lower := F a v
  let c := weightPair weight simpleRoot
  let d := weightPair weight (weight - simpleRoot)
  have hPure (x y : V) :
      crossCasimir H E F (x ⊗ₜ[ℂ] y) =
        (∑ i, H i x ⊗ₜ[ℂ] H i y) +
          ∑ b, (E b x ⊗ₜ[ℂ] F b y + F b x ⊗ₜ[ℂ] E b y) := by
    simp [crossCasimir, LinearMap.sum_apply, TensorProduct.map_tmul]
  have hForward : crossCasimir H E F (v ⊗ₜ[ℂ] lower) =
      d • (v ⊗ₜ[ℂ] lower) + c • (lower ⊗ₜ[ℂ] v) := by
    rw [hPure]
    congr 1
    · dsimp only [d, weightPair, Pi.sub_apply]
      rw [Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [lower]
      rw [hCartan, hCartanLower, TensorProduct.smul_tmul_smul]
    · dsimp only [lower]
      simp only [hRaise, TensorProduct.zero_tmul, zero_add]
      rw [Finset.sum_eq_single a]
      · rw [hRaiseLower, if_pos rfl, TensorProduct.tmul_smul]
      · intro b _ hb
        rw [hRaiseLower, if_neg hb, TensorProduct.tmul_zero]
      · simp
  have hReverse : crossCasimir H E F (lower ⊗ₜ[ℂ] v) =
      d • (lower ⊗ₜ[ℂ] v) + c • (v ⊗ₜ[ℂ] lower) := by
    rw [hPure]
    congr 1
    · dsimp only [d, weightPair, Pi.sub_apply]
      rw [Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [lower]
      rw [hCartan, hCartanLower, TensorProduct.smul_tmul_smul, mul_comm]
    · dsimp only [lower]
      simp only [hRaise, TensorProduct.tmul_zero, add_zero]
      rw [Finset.sum_eq_single a]
      · rw [hRaiseLower, if_pos rfl, ← TensorProduct.smul_tmul']
      · intro b _ hb
        rw [hRaiseLower, if_neg hb, TensorProduct.zero_tmul]
      · simp
  have hd : d - c = weightPair weight weight - 2 * c := by
    dsimp only [d, c, weightPair, Pi.sub_apply]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  change crossCasimir H E F (v ⊗ₜ[ℂ] lower - lower ⊗ₜ[ℂ] v) =
    (weightPair weight weight - 2 * c) • (v ⊗ₜ[ℂ] lower - lower ⊗ₜ[ℂ] v)
  rw [map_sub, hForward, hReverse, ← hd]
  simp only [smul_sub, sub_smul]
  abel

omit [Fintype R] in
private theorem alternating_ne_zero (a : R)
    (E F : R → V →ₗ[ℂ] V) (v : V) {c : ℂ} (hc : c ≠ 0) (hv : v ≠ 0)
    (hRaise : E a v = 0) (hRaiseLower : E a (F a v) = c • v) :
    alternatingTensor F v a ≠ 0 := by
  have hSquare : v ⊗ₜ[ℂ] v ≠ 0 := by
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℂ hv
    intro hz
    have heval := congrArg (fun t => TensorProduct.lid ℂ V
      (TensorProduct.map φ (LinearMap.id : V →ₗ[ℂ] V) t)) hz
    apply hv
    simpa [TensorProduct.map_tmul, TensorProduct.lid_tmul, hφ] using heval
  intro hz
  have heval := congrArg (TensorProduct.map (E a) (LinearMap.id : V →ₗ[ℂ] V)) hz
  have hsmul : c • (v ⊗ₜ[ℂ] v) = 0 := by
    simpa [alternatingTensor, TensorProduct.map_tmul, hRaise, hRaiseLower,
      ← TensorProduct.smul_tmul'] using heval
  exact (smul_eq_zero.mp hsmul).elim hc hSquare

end OMA.P_mo_337304

theorem OMA.solution : type_of% @OMA.S_mo_337304.main := by
  open OMA.S_mo_337304 OMA.P_mo_337304 in
  intro I R V _ _ _ _ _ simple weight root H E F v hv hCartan hRaise hCartanLower hRaiseLower
  have hEigen (a : R) (ha : a ∈ simple) := mixed_eigenvector weight (root a) a H E F v
    hCartan hRaise (hCartanLower a ha) (hRaiseLower a ha)
  have hNonzero (a : R) (ha : a ∈ simple) (hr : weightPair weight (root a) ≠ 0) :=
    alternating_ne_zero a E F v hr hv (hRaise a) (by simpa using hRaiseLower a ha a)
  have hDiagonal (T : V →ₗ[ℂ] V) (x y : V) :
      diagonalAction T (x ⊗ₜ[ℂ] y) = T x ⊗ₜ[ℂ] y + x ⊗ₜ[ℂ] T y := by
    simp [diagonalAction, TensorProduct.map_tmul]
  constructor
  · intro a ha hr
    exact ⟨hNonzero a ha hr, by
      intro i
      simp only [alternatingTensor, map_sub, hDiagonal, hCartan, hCartanLower a ha,
        ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_sub]
      rw [← add_smul, ← add_smul]
      rw [show weight i + (weight i - root a i) = 2 * weight i - root a i by ring,
        show weight i - root a i + weight i = 2 * weight i - root a i by ring], by
      intro b
      simp only [alternatingTensor, map_sub, hDiagonal, hRaise, hRaiseLower a ha]
      split <;> simp [← TensorProduct.smul_tmul', TensorProduct.tmul_smul], hEigen a ha⟩
  · constructor
    · intro h a ha hr
      rw [hEigen a ha, h a ha hr, sub_self, zero_smul]
    · intro h a ha hr
      have hZero := h a ha hr
      rw [hEigen a ha] at hZero
      exact sub_eq_zero.mp ((smul_eq_zero.mp hZero).resolve_right (hNonzero a ha hr))
