import OMAStatements.S_mo_321868

open TensorProduct Module

private theorem tensor_dual_inj (k M N : Type*) [CommRing k] [IsDomain k]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    [Module.IsTorsionFree k (Dual k M ⊗[k] Dual k N)] :
    Function.Injective (TensorProduct.dualDistrib k M N) := by
  classical
  let D := TensorProduct.dualDistrib k M N
  have H : ∀ (n : ℕ) (f : Fin n → Dual k M) (g : Fin n → Dual k N),
      D (∑ i, f i ⊗ₜ[k] g i) = 0 → (∑ i, f i ⊗ₜ[k] g i) = 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro f g h
      rw [Fin.sum_univ_succ] at h ⊢
      by_cases hf : f 0 = 0
      · simp only [hf, zero_tmul, zero_add] at h ⊢
        exact ih (fun i => f i.succ) (fun i => g i.succ) h
      · obtain ⟨m, hm⟩ : ∃ m : M, f 0 m ≠ 0 := by
          by_contra! h'
          apply hf
          ext m
          exact h' m
        have he : (∑ i : Fin n, f i.succ m • g i.succ) = -(f 0 m • g 0) := by
          ext v
          have hv := LinearMap.congr_fun h (m ⊗ₜ[k] v)
          simp [D, TensorProduct.dualDistrib_apply, LinearMap.sum_apply] at hv
          simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.neg_apply, smul_eq_mul]
          exact eq_neg_of_add_eq_zero_right hv
        let F : Fin n → Dual k M := fun i => f 0 m • f i.succ - f i.succ m • f 0
        have hmul : (∑ i : Fin n, F i ⊗ₜ[k] g i.succ) =
            f 0 m • (f 0 ⊗ₜ[k] g 0 + ∑ i : Fin n, f i.succ ⊗ₜ[k] g i.succ) := by
          simp only [F, sub_tmul, ← smul_tmul']
          rw [Finset.sum_sub_distrib (s := Finset.univ)
            (fun i : Fin n => f 0 m • (f i.succ ⊗ₜ[k] g i.succ))
            (fun i : Fin n => f i.succ m • (f 0 ⊗ₜ[k] g i.succ)),
            ← Finset.smul_sum]
          have hs : (∑ i : Fin n, f i.succ m • (f 0 ⊗ₜ[k] g i.succ)) =
              f 0 ⊗ₜ[k] (∑ i : Fin n, f i.succ m • g i.succ) := by
            rw [tmul_sum]
            simp only [tmul_smul]
          rw [hs, he, tmul_neg, tmul_smul, smul_add]
          exact (sub_neg_eq_add (f 0 m • (∑ i : Fin n, f i.succ ⊗ₜ[k] g i.succ))
            (f 0 m • (f 0 ⊗ₜ[k] g 0))).trans (add_comm _ _)
        have hz : D (∑ i : Fin n, F i ⊗ₜ[k] g i.succ) = 0 := by
          rw [hmul, map_smul, h, smul_zero]
        have ht := ih F (fun i => g i.succ) hz
        rw [hmul] at ht
        exact (smul_eq_zero_iff_right hm).mp ht
  intro x y hxy
  apply sub_eq_zero.mp
  have hx : D (x - y) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact hxy
  obtain ⟨n, f, g, he⟩ := TensorProduct.exists_sum_tmul_eq (x - y)
  rw [he] at hx ⊢
  exact H n f g hx

theorem OMA.solution : type_of% @OMA.S_mo_321868.main := by
  constructor
  · intro k _ _ M N _ _ _ _ h
    letI := h
    exact tensor_dual_inj k M N
  · intro k _ _ _ M N _ _ _ _
    haveI : Module.Flat k (Dual k M) := inferInstance
    haveI : Module.Flat k (Dual k N) := inferInstance
    haveI : Module.Flat k (Dual k M ⊗[k] Dual k N) := inferInstance
    haveI : Module.IsTorsionFree k (Dual k M ⊗[k] Dual k N) :=
      Module.Flat.isTorsionFree
    exact tensor_dual_inj k M N
