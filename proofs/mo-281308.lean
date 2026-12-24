import OMAStatements.S_mo_281308
import Mathlib
-- Credit: @pankajarm

open Matrix

namespace OMA.X279w3b

open OMA.S_mo_281308

theorem trace_eq_graded {n : ℕ} {K : Type} [Field K] (w : Fin n → ℕ)
    (F J : Matrix (Fin n) (Fin n) K) (hF : filtered w F) (hJ : filtered w J) :
    (F * J).trace = (graded w F * graded w J).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, graded, Matrix.of_apply]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  by_cases hab : w a = w b
  · rw [if_pos hab, if_pos hab.symm]
  · rw [if_neg hab, zero_mul]
    rcases lt_or_gt_of_ne hab with h | h
    · rw [hJ b a h, mul_zero]
    · rw [hF a b h, zero_mul]

theorem trace_restrict_eq {n : ℕ} {K : Type} [Field K]
    (V : Submodule K (Fin n → K)) (A E : Matrix (Fin n) (Fin n) K)
    (hA : ∀ v ∈ V, A.mulVecLin v ∈ V) (hE : ∀ v, E *ᵥ v ∈ V) (hE' : ∀ v ∈ V, E *ᵥ v = v) :
    LinearMap.trace K V (A.mulVecLin.restrict hA) = (A * E).trace := by
  have hM : ∀ v, (A * E).mulVecLin v ∈ V := by
    intro v
    rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]
    exact hA _ (hE v)
  let T : (Fin n → K) →ₗ[K] V := LinearMap.codRestrict V (A * E).mulVecLin hM
  have h1 : V.subtype ∘ₗ T = Matrix.toLin' (A * E) := by
    ext v
    simp [T, Matrix.toLin'_apply]
  have h2 : T ∘ₗ V.subtype = A.mulVecLin.restrict hA := by
    ext ⟨v, hv⟩
    simp only [T, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
      LinearMap.codRestrict_apply, LinearMap.restrict_apply, Matrix.mulVecLin_apply]
    rw [← Matrix.mulVec_mulVec, hE' v hv]
  rw [← h2, ← LinearMap.trace_comp_comm', h1, Matrix.trace_toLin'_eq]

end OMA.X279w3b

open OMA.S_mo_281308 in
theorem OMA.solution : type_of% @OMA.S_mo_281308.main := by
  intro K I _ _ _ _ n w F J ρ hF hJ hρ hcomm
  have hinv : ∀ v ∈ fixedSpace ρ, (graded w F).mulVecLin v ∈ fixedSpace ρ := by
    intro v hv i
    obtain ⟨j, hj⟩ := hcomm i
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hj, ← Matrix.mulVec_mulVec, hv j]
  have htr : ∀ i, (F * J i).trace = (graded w F * ρ i).trace := by
    intro i
    rw [OMA.X279w3b.trace_eq_graded w F (J i) hF (hJ i), hρ i]
  have hcard : (Fintype.card I : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let E : Matrix (Fin n) (Fin n) K := (Fintype.card I : K)⁻¹ • ∑ i, ρ i
  have hE : ∀ v, E *ᵥ v ∈ fixedSpace ρ := by
    intro v j
    rw [Matrix.mulVec_mulVec]
    congr 1
    simp only [E, Matrix.mul_smul, Finset.mul_sum, ← map_mul]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft j) _ _ (fun _ => rfl)
  have hE' : ∀ v ∈ fixedSpace ρ, E *ᵥ v = v := by
    intro v hv
    simp only [E, Matrix.smul_mulVec, Matrix.sum_mulVec, hv _, Finset.sum_const,
      Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hcard, one_smul]
  have hss : LinearMap.trace K (fixedSpace ρ) ((graded w F).mulVecLin.restrict hinv)
      = (Fintype.card I : K)⁻¹ * ∑ i, (F * J i).trace := by
    rw [OMA.X279w3b.trace_restrict_eq _ _ E hinv hE hE']
    simp only [E, Matrix.mul_smul, Matrix.trace_smul, Finset.mul_sum, Matrix.trace_sum,
      smul_eq_mul, htr]
  refine ⟨hinv, ?_⟩
  intro ss
  refine ⟨hss, htr, fun h1 => ?_⟩
  have hgt : (graded w F).trace = F.trace := by
    simp [Matrix.trace, graded]
  have hall : ∀ i, (F * J i).trace = F.trace := by
    intro i; rw [htr, h1, Matrix.mul_one, hgt]
  have hssF : ss = F.trace := by
    show LinearMap.trace K (fixedSpace ρ) ((graded w F).mulVecLin.restrict hinv) = F.trace
    rw [hss]
    simp only [hall, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
  exact ⟨hssF, fun i => by rw [hall, hssF]⟩
