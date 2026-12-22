import OMAStatements.S_mo_262877
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_262877.main := by
  intro R _ _ _ _ K hKstar 𝒜 h𝒜 ε T hT
  unfold OMA.S_mo_262877.IsKasparov at hT ⊢
  have hsm : ∀ (c : ℂ) (x : R), x ∈ K → c • x ∈ K := by
    intro c x hx; rw [Algebra.smul_def]; exact K.mul_mem_left _ _ hx
  have hhalf : star (1 / 2 : ℂ) = 1 / 2 := by simp
  have hstarT' : star ((1 / 2 : ℂ) • (T + star T)) = (1 / 2 : ℂ) • (T + star T) := by
    rw [star_smul, hhalf, star_add, star_star, add_comm]
  -- D a ∈ K and a D ∈ K where D = T - star T
  have hDa : ∀ a ∈ 𝒜, (T - star T) * a ∈ K := fun a ha => (hT a ha).2.2
  have haD : ∀ a ∈ 𝒜, a * (T - star T) ∈ K := by
    intro a ha
    have h := hKstar _ (hT (star a) (h𝒜 a ha)).2.2
    rw [star_mul, star_star, star_sub, star_star] at h
    have : a * (T - star T) = -(a * (star T - T)) := by noncomm_ring
    rw [this]; exact neg_mem h
  have hT' : (1 / 2 : ℂ) • (T + star T) = T - (1 / 2 : ℂ) • (T - star T) := by
    module
  refine ⟨fun a ha => ⟨?_, ?_, ?_⟩, fun a ha => ?_, fun γ hγ hγs hγT => ?_⟩
  · -- commutator condition
    rw [hT']
    have h1 := (hT a ha).1
    have e : (T - (1 / 2 : ℂ) • (T - star T)) * a - ε a • (a * (T - (1 / 2 : ℂ) • (T - star T))) =
        (T * a - ε a • (a * T)) - (1 / 2 : ℂ) • ((T - star T) * a) +
          (ε a * (1 / 2 : ℂ)) • (a * (T - star T)) := by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
      abel
    rw [e]
    exact add_mem (sub_mem h1 (hsm _ _ (hDa a ha))) (hsm _ _ (haD a ha))
  · -- square condition
    rw [hT']
    set D := T - star T with hD
    have h2 := (hT a ha).2.1
    have h1 := (hT a ha).1
    have hDTa : D * (T * a) ∈ K := by
      have e : D * (T * a) = D * (T * a - ε a • (a * T)) + ε a • ((D * a) * T) := by
        simp only [mul_sub, mul_smul_comm, mul_assoc]; abel
      rw [e]
      exact add_mem (K.mul_mem_left _ _ h1) (hsm _ _ (K.mul_mem_right _ _ (hDa a ha)))
    have e : ((T - (1 / 2 : ℂ) • D) * (T - (1 / 2 : ℂ) • D) - 1) * a =
        (T * T - 1) * a - (1 / 2 : ℂ) • (T * (D * a)) - (1 / 2 : ℂ) • (D * (T * a)) +
          ((1 / 2 : ℂ) * (1 / 2 : ℂ)) • (D * (D * a)) := by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul, mul_assoc]
      abel
    rw [e]
    refine add_mem (sub_mem (sub_mem h2 (hsm _ _ (K.mul_mem_left _ _ (hDa a ha))))
      (hsm _ _ hDTa)) (hsm _ _ (K.mul_mem_left _ _ (hDa a ha)))
  · rw [hstarT', sub_self, zero_mul]; exact zero_mem K
  · rw [hT']
    have : (T - (T - (1 / 2 : ℂ) • (T - star T))) * a = (1 / 2 : ℂ) • ((T - star T) * a) := by
      rw [sub_sub_cancel, smul_mul_assoc]
    rw [this]; exact hsm _ _ (hDa a ha)
  · have hγT' : γ * star T * γ = -star T := by
      have := congrArg star hγT
      rw [star_mul, star_mul, hγs, star_neg, ← mul_assoc] at this
      exact this
    rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, hγT, hγT', ← smul_neg, neg_add]
