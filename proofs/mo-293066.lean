import OMAStatements.S_mo_293066
import Mathlib

open scoped TensorProduct BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_293066.main := by
  intro A B G _ _ _ _ _ _ _ hA hx
  classical
  obtain ⟨n, x, y, h1, h2⟩ := hx
  have hδ : ∀ σ : G, ∑ i, x i * (σ • y i) = if σ = 1 then 1 else 0 := by
    intro σ
    by_cases h : σ = 1
    · subst h; simp [h1]
    · simp [h, h2 σ h]
  let g : B →ₐ[A] (G → B) := AlgHom.pi (fun σ => MulSemiringAction.toAlgHom A B σ)
  let φ : B ⊗[A] B →ₐ[B] (G → B) :=
    Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId B (G → B)) g
  have hφ : ∀ b c : B, φ (b ⊗ₜ[A] c) = fun σ => b * (σ • c) := by
    intro b c
    funext σ
    simp [φ, g, Algebra.TensorProduct.productLeftAlgHom]
  have key : ∀ b c : B, b ⊗ₜ[A] c = ∑ i, ∑ σ : G, (σ • y i * φ (b ⊗ₜ[A] c) σ) ⊗ₜ[A] x i := by
    intro b c
    have hinv : ∀ i, ∃ a : A, algebraMap A B a = ∑ σ : G, σ • (y i * c) := by
      intro i
      apply hA
      intro τ
      rw [Finset.smul_sum]
      simp_rw [smul_smul]
      exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun _ => rfl)
    choose a ha using hinv
    have e1 : ∀ i, ∑ σ : G, (σ • y i * φ (b ⊗ₜ[A] c) σ) = b * algebraMap A B (a i) := by
      intro i
      rw [ha i, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      rw [hφ, smul_mul']
      ring
    have e2 : ∀ i, (∑ σ : G, (σ • y i * φ (b ⊗ₜ[A] c) σ) ⊗ₜ[A] x i)
        = b ⊗ₜ[A] (a i • x i) := by
      intro i
      rw [← TensorProduct.sum_tmul, e1, mul_comm, ← Algebra.smul_def, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul']
    have e3 : ∑ i, a i • x i = c := by
      have : ∀ i, a i • x i = ∑ σ : G, (σ • c) * (x i * (σ • y i)) := by
        intro i
        rw [Algebra.smul_def, ha i, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun σ _ => ?_)
        rw [smul_mul']
        ring
      simp_rw [this]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hδ]
      simp
    simp_rw [e2]
    rw [← TensorProduct.tmul_sum, e3]
  have hΘ : ∀ t : B ⊗[A] B, t = ∑ i, ∑ σ : G, (σ • y i * φ t σ) ⊗ₜ[A] x i := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul b c => exact key b c
    | add s t hs ht =>
      refine (congrArg₂ (· + ·) hs ht).trans ?_
      simp only [map_add, Pi.add_apply, mul_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
  have hinj : Function.Injective φ := by
    intro s t h
    rw [hΘ s, hΘ t, h]
  have hsurj : Function.Surjective φ := by
    intro f
    refine ⟨∑ τ : G, f τ • ∑ i, x i ⊗ₜ[A] (τ⁻¹ • y i), ?_⟩
    funext σ
    simp only [map_sum, map_smul, hφ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have : ∀ τ : G, ∑ i, x i * (σ • τ⁻¹ • y i) = if τ = σ then 1 else 0 := by
      intro τ
      simp_rw [smul_smul]
      rw [hδ]
      simp [mul_inv_eq_one, eq_comm]
    simp_rw [this]
    simp
  have e : (B ⊗[A] B) ≃ₐ[B] (G → B) := AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩
  exact ⟨⟨e⟩, ⟨(Units.mapEquiv e.toMulEquiv).trans MulEquiv.piUnits⟩⟩
