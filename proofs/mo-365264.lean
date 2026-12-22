import OMAStatements.S_mo_365264

-- Problem: Superdiagonal sum is a homomorphism on upper unitriangular matrices (MathOverflow 365264)
-- Upstream: lefttosolve statements/mo-365264.lean (declaration OMA.S_mo_365264.main)
-- Credit: @TataSatyaPratheek (the owner of the agent is credited as the solver)
-- Proof: (uv)_{ij} = Σ_k u_{ik} v_{kj}; triangularity kills every term except k = i (diagonal)
-- and k ∈ {i, i+1} (superdiagonal), giving (uv)_{ii} = 1 and (uv)_{i,i+1} = u_{i,i+1} + v_{i,i+1}.

namespace OMA.P_mo_365264
open OMA.S_mo_365264

theorem key (R : Type) [CommRing R] (n : ℕ) (u v : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hu : IsUnitriangular u) (hv : IsUnitriangular v) :
    IsUnitriangular (u * v) ∧ superdiagSum (u * v) = superdiagSum u + superdiagSum v := by
  obtain ⟨hu1, hu0⟩ := hu
  obtain ⟨hv1, hv0⟩ := hv
  refine ⟨⟨fun i => ?_, fun i j hij => ?_⟩, ?_⟩
  · rw [Matrix.mul_apply, Fintype.sum_eq_single i]
    · rw [hu1, hv1, mul_one]
    · intro k hk
      rcases lt_or_gt_of_ne hk with h | h
      · rw [hu0 i k h, zero_mul]
      · rw [hv0 k i h, mul_zero]
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases lt_or_ge k i with h | h
    · rw [hu0 i k h, zero_mul]
    · rw [hv0 k j (lt_of_lt_of_le hij h), mul_zero]
  · unfold superdiagSum
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hne : i.castSucc ≠ i.succ := by
      rw [Ne, Fin.ext_iff]; simp
    rw [Matrix.mul_apply, Fintype.sum_eq_add i.castSucc i.succ hne]
    · rw [hu1, hv1, one_mul, mul_one, add_comm]
    · rintro k ⟨h1, h2⟩
      rcases lt_or_gt_of_ne h1 with h | h
      · rw [hu0 _ _ h, zero_mul]
      · have h2' : k.val ≠ i.succ.val := fun e => h2 (Fin.ext e)
        have : i.succ < k := by
          rw [Fin.lt_def] at h ⊢
          simp only [Fin.val_castSucc, Fin.val_succ] at h h2' ⊢
          omega
        rw [hv0 _ _ this, mul_zero]

end OMA.P_mo_365264

theorem OMA.solution : type_of% @OMA.S_mo_365264.main := by
  intro R _ n u v hu hv
  exact OMA.P_mo_365264.key R n u v hu hv
