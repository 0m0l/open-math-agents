import OMAStatements.S_mo_364706
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_364706.main := by
  refine ⟨fun R _ D a₁ b₁ a₂ b₂ ↦ by ring, ?_, ?_, ?_⟩
  · dsimp only
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    exact ⟨by nlinarith [h5], by nlinarith [h5], by ring⟩
  · intro K V _ _ _ s c hs
    refine ⟨fun hc ↦ ?_, fun lam hlam ↦ ?_⟩
    · constructor
      · ext v; simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, LinearMap.id_apply]
        have hv : s (s v) = c • v := congrArg (fun f : V →ₗ[K] V ↦ f v) hs
        rw [hv, smul_smul, inv_mul_cancel₀ hc, one_smul]
      · ext v; simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply]
        have hv : s (s v) = c • v := congrArg (fun f : V →ₗ[K] V ↦ f v) hs
        rw [hv, smul_smul, inv_mul_cancel₀ hc, one_smul]
    · ext v
      have hv : s (s v) = c • v := congrArg (fun f : V →ₗ[K] V ↦ f v) hs
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.id_apply, LinearMap.zero_apply, map_add, map_smul, hv,
        ← hlam, sq, smul_smul]
      module
  · intro K V _ _ _ s lam h2 hlam hs v
    have hv : s (s v) = (lam ^ 2) • v := congrArg (fun f : V →ₗ[K] V ↦ f v) hs
    have h2l : (2 : K) * lam ≠ 0 := mul_ne_zero h2 hlam
    let vp : V := (2 * lam)⁻¹ • (lam • v + s v)
    let vm : V := (2 * lam)⁻¹ • (lam • v - s v)
    refine ⟨(vp, vm), ⟨?_, ?_, ?_⟩, ?_⟩
    · dsimp only [vp, vm]
      rw [← smul_add, show lam • v + s v + (lam • v - s v) = (2 * lam) • v by module,
        smul_smul, inv_mul_cancel₀ h2l, one_smul]
    · dsimp only [vp]
      rw [map_smul, map_add, map_smul, hv, smul_comm lam (2 * lam)⁻¹]
      congr 1
      rw [sq, mul_smul]; module
    · dsimp only [vm]
      rw [map_smul, map_sub, map_smul, hv, smul_comm (-lam) (2 * lam)⁻¹]
      congr 1
      rw [sq, mul_smul]; module
    · rintro ⟨w1, w2⟩ ⟨hadd, hw1, hw2⟩
      have hsv : s v = lam • (w1 - w2) := by
        rw [hadd, map_add, hw1, hw2, neg_smul, smul_sub, sub_eq_add_neg]
      have h1 : lam • v + s v = (2 * lam) • w1 := by rw [hsv, hadd]; dsimp only; module
      have h2' : lam • v - s v = (2 * lam) • w2 := by rw [hsv, hadd]; dsimp only; module
      exact Prod.ext
        (by dsimp only [vp]; rw [h1, smul_smul, inv_mul_cancel₀ h2l, one_smul])
        (by dsimp only [vm]; rw [h2', smul_smul, inv_mul_cancel₀ h2l, one_smul])
