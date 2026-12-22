import OMAReductions.R_OpenQuantumProblem35_ame_10_6_open_R1

/-! Balanced cuts, complementary marginals, and normalization. -/

-- Source for the configuration splitting equivalence below:
-- main, proofs/OpenQuantumProblem35.ame_8_4_open.R1.H2.lean (Apache-2.0).
open OpenQuantumProblem35
open scoped BigOperators

namespace BalancedCut

private abbrev Good {k d : ℕ} (A : Matrix (Config k d) (Config k d) ℂ) :=
  A * A.conjTranspose = maximallyMixed k d

private theorem good_transpose {k d : ℕ} (hd : 0 < d)
    {A : Matrix (Config k d) (Config k d) ℂ} (h : Good A) : Good A.transpose := by
  let N : ℂ := Fintype.card (Config k d)
  have hN : N ≠ 0 := by simp [N, hd.ne']
  change A * A.conjTranspose = N⁻¹ • 1 at h
  have hu : A * (N • A.conjTranspose) = 1 := by
    rw [Matrix.mul_smul, h, smul_smul, mul_inv_cancel₀ hN, one_smul]
  have hv := mul_eq_one_comm.mp hu
  rw [Matrix.smul_mul] at hv
  have hw := congrArg (fun B : Matrix (Config k d) (Config k d) ℂ ↦ N⁻¹ • B) hv
  simp only [smul_smul, inv_mul_cancel₀ hN, one_smul] at hw
  change A.transpose * A.conjTranspose.transpose = N⁻¹ • 1
  simpa using congrArg Matrix.transpose hw

private noncomputable def cut {n k j d : ℕ} (ψ : StateVector n d) (S : Finset (Fin n))
    (l : ↥S ≃ Fin k) (r : ↥(Sᶜ) ≃ Fin j) : Matrix (Config k d) (Config j d) ℂ :=
  fun x z ↦ ψ (fun t ↦ if ht : t ∈ S then x (l ⟨t, ht⟩)
    else z (r ⟨t, Finset.mem_compl.mpr ht⟩))

private theorem good_relabel {n k d : ℕ} (ψ : StateVector n d) (S : Finset (Fin n))
    (l l' : ↥S ≃ Fin k) (r r' : ↥(Sᶜ) ≃ Fin k) (h : Good (cut ψ S l r)) :
    Good (cut ψ S l' r') := by
  let e := (l'.symm.trans l).arrowCongr (Equiv.refl (Fin d))
  let f := (r'.symm.trans r).arrowCongr (Equiv.refl (Fin d))
  have heq : cut ψ S l' r' = (cut ψ S l r).submatrix e f := by
    ext x z
    change ψ _ = ψ _
    apply congrArg (fun c : Config n d ↦ ψ c)
    funext t
    by_cases ht : t ∈ S <;> simp [ht, e, f, Equiv.arrowCongr]
  unfold Good at *
  rw [heq, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, h]
  ext x y
  change maximallyMixed k d (e x) (e y) = _
  simp [maximallyMixed_apply]

private theorem good_complement {n k d : ℕ} (hd : 0 < d) (ψ : StateVector n d)
    (S : Finset (Fin n)) (l : ↥S ≃ Fin k) (r : ↥(Sᶜ) ≃ Fin k)
    (h : ∀ (a : ↥(Sᶜ) ≃ Fin k) (b : ↥(Sᶜᶜ) ≃ Fin k), Good (cut ψ Sᶜ a b)) :
    Good (cut ψ S l r) := by
  let e : ↥(Sᶜᶜ) ≃ ↥S := Equiv.subtypeEquivRight (fun _ ↦ by simp)
  have heq : cut ψ S l r = (cut ψ Sᶜ r (e.trans l)).transpose := by
    ext x z
    change ψ _ = ψ _
    apply congrArg (fun c : Config n d ↦ ψ c)
    funext t
    by_cases ht : t ∈ S <;> simp [ht, e, Finset.mem_compl]
    rfl
  rw [heq]
  exact good_transpose hd (h _ _)

private theorem permuted_mixed {n k d : ℕ} (hk : k ≤ n) (hn : n - k = k)
    (ψ : StateVector n d)
    (allCuts : ∀ (S : Finset (Fin n)) (l : ↥S ≃ Fin k) (r : ↥(Sᶜ) ≃ Fin k),
      Good (cut ψ S l r)) (π : Equiv.Perm (Fin n)) :
    HasMaximallyMixedFirstReduction k hk (permuteState π ψ) := by
  let S := Finset.univ.filter (fun t : Fin n ↦ (π t).val < k)
  have mem (t : Fin n) : t ∈ S ↔ (π t).val < k := by simp [S]
  let l : ↥S ≃ Fin k :=
    { toFun := fun t ↦ ⟨(π t).val, (mem t).mp t.property⟩
      invFun := fun i ↦ ⟨π.symm (leftIndex hk i), (mem _).mpr (by simp [leftIndex])⟩
      left_inv := fun t ↦ by apply Subtype.ext; exact π.symm_apply_apply _
      right_inv := fun i ↦ by apply Fin.ext; simp [leftIndex] }
  let r : ↥(Sᶜ) ≃ Fin (n-k) :=
    { toFun := fun t ↦ ⟨(π t).val - k, by
        have hl := (mem t).not.mp (Finset.mem_compl.mp t.property)
        have hu := (π t).isLt
        omega⟩
      invFun := fun i ↦ ⟨π.symm (rightIndex hk i), Finset.mem_compl.mpr ((mem _).not.mpr (by
        simp [rightIndex]))⟩
      left_inv := fun t ↦ by
        apply Subtype.ext
        apply π.injective
        rw [Equiv.apply_symm_apply]
        apply Fin.ext
        have hl := (mem t).not.mp (Finset.mem_compl.mp t.property)
        change k + ((π t).val - k) = (π t).val
        omega
      right_inv := fun i ↦ by apply Fin.ext; simp [rightIndex] }
  have gram {j : ℕ} (b : ↥(Sᶜ) ≃ Fin j) (hj : j = k) :
      cut ψ S l b * (cut ψ S l b).conjTranspose = maximallyMixed k d := by
    subst j
    exact allCuts S l b
  have entries (x : Config k d) (z : Config (n-k) d) :
      cut ψ S l r x z = permuteState π ψ (combineFirst k hk x z) := by
    change ψ _ = ψ _
    apply congrArg (fun c : Config n d ↦ ψ c)
    funext t
    by_cases ht : t ∈ S
    · simp [permuteConfig, combineFirst, ht, (mem t).mp ht, l]
    · simp [permuteConfig, combineFirst, ht, (mem t).not.mp ht, r]
  unfold HasMaximallyMixedFirstReduction
  rw [← gram r hn]
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, entries, reducedDensityFirst]

private def splitConfig (n k d : ℕ) (hk : k ≤ n) : Config k d × Config (n-k) d ≃ Config n d where
  toFun p := combineFirst k hk p.1 p.2
  invFun c := (fun i ↦ c (leftIndex hk i), fun j ↦ c (rightIndex hk j))
  left_inv p := by rcases p with ⟨x,z⟩; simp
  right_inv c := by
    funext t
    unfold combineFirst
    dsimp only
    split_ifs with ht
    · rfl
    · simp only [rightIndex]
      congr 1
      ext
      simp only
      omega

private theorem normalized_of_mixed {n k d : ℕ} (hk : k ≤ n) (hd : 0 < d) (ψ : StateVector n d)
    (h : HasMaximallyMixedFirstReduction k hk ψ) : IsNormalized ψ := by
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have diag (x : Config k d) :
      reducedDensityFirst k hk ψ x x = (Fintype.card (Config k d) : ℂ)⁻¹ := by
    rw [show reducedDensityFirst k hk ψ = _ from h, maximallyMixed_apply, if_pos rfl]
  have total : (∑ c : Config n d, ψ c * star (ψ c)) = 1 := by
    rw [← (splitConfig n k d hk).sum_comp, Fintype.sum_prod_type]
    change (∑ x : Config k d, reducedDensityFirst k hk ψ x x) = 1
    simp [diag, hdC]
  apply (isNormalized_iff_norm_sq_eq_one ψ).mpr
  rw [EuclideanSpace.norm_sq_eq]
  apply Complex.ofReal_injective
  push_cast
  simpa only [Complex.star_def, Complex.mul_conj'] using total

end BalancedCut

open BalancedCut

theorem OMA.solution : OMA.R_OpenQuantumProblem35_ame_10_6_open_R1.H2 := by
  intro k d hk hd ψ hyp
  let t₀ : Fin (2*k) := ⟨0, by omega⟩
  have leftGood (S : Finset (Fin (2*k))) (ht : t₀ ∈ S)
      (l : ↥S ≃ Fin k) (r : ↥(Sᶜ) ≃ Fin k) : Good (cut ψ S l r) := by
    have hS : S.card = k := by simpa using Fintype.card_congr l
    have hT : Sᶜ.card = k := by simp [Finset.card_compl, hS]; omega
    apply good_relabel ψ S (S.orderIsoOfFin hS).symm.toEquiv l
      (Sᶜ.orderIsoOfFin hT).symm.toEquiv r
    exact hyp S hS ht
  have allCuts (S : Finset (Fin (2*k))) (l : ↥S ≃ Fin k) (r : ↥(Sᶜ) ≃ Fin k) :
      Good (cut ψ S l r) := by
    by_cases ht : t₀ ∈ S
    · exact leftGood S ht l r
    · exact good_complement (by omega) ψ S l r (leftGood Sᶜ (Finset.mem_compl.mpr ht))
  have hh : k ≤ 2*k := by omega
  have mixed := permuted_mixed hh (by omega) ψ allCuts
  constructor
  · apply normalized_of_mixed hh (by omega)
    simpa only [permuteState_refl] using mixed (Equiv.refl _)
  · intro π
    simpa only [show 2*k/2 = k by omega] using mixed π
