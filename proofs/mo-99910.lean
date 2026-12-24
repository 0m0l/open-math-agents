import OMAStatements.S_mo_99910
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_99910

theorem comm_all {G : Type} [Group G] {n : ℕ} (rho : G →* Matrix (Fin n) (Fin n) ℂ) (S : Set G)
    (hS : Subgroup.closure S = ⊤) (M : Matrix (Fin n) (Fin n) ℂ) (hM : M ∈ commutantOf rho S) :
    ∀ g : G, M * rho g = rho g * M := by
  intro g
  have hg : g ∈ Subgroup.closure S := by rw [hS]; trivial
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact hM x hx
  | one => simp
  | mul x y _ _ hx hy =>
    rw [map_mul, ← mul_assoc, hx, mul_assoc, hy, mul_assoc]
  | inv x _ hx =>
    have h1 : rho x⁻¹ * rho x = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have h2 : rho x * rho x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    calc M * rho x⁻¹ = rho x⁻¹ * (rho x * M) * rho x⁻¹ := by
          rw [← mul_assoc, h1, one_mul]
      _ = rho x⁻¹ * (M * rho x) * rho x⁻¹ := by rw [hx]
      _ = rho x⁻¹ * M := by rw [mul_assoc, mul_assoc, h2, mul_one]

theorem one_mem {G : Type} [Group G] {n : ℕ} (rho : G →* Matrix (Fin n) (Fin n) ℂ) (S : Set G) :
    (1 : Matrix (Fin n) (Fin n) ℂ) ∈ commutantOf rho S := by
  intro s _; simp

theorem aux_main : ∀ (G : Type) [Group G] [Fintype G] (n : ℕ)
    (rho : G →* Matrix (Fin n) (Fin n) ℂ) (S : Set G), Subgroup.closure S = ⊤ →
    ((0 < n ∧ ∀ W : Submodule ℂ (Fin n → ℂ), (∀ g : G, ∀ v ∈ W, Matrix.mulVec (rho g) v ∈ W) →
        W = ⊥ ∨ W = ⊤) ↔
      Module.finrank ℂ (commutantOf rho S) = 1) := by
  intro G _ _ n rho S hS
  have hone : (⟨1, one_mem rho S⟩ : commutantOf rho S) ≠ 0 ↔ 0 < n := by
    constructor
    · intro h
      by_contra hn
      push Not at hn
      have : n = 0 := by omega
      subst this
      exact h (Subtype.ext (Subsingleton.elim _ _))
    · intro hn h
      have := congrArg (fun x : commutantOf rho S => (x : Matrix (Fin n) (Fin n) ℂ) ⟨0, hn⟩ ⟨0, hn⟩) h
      simp at this
  constructor
  · rintro ⟨hn, hirr⟩
    rw [finrank_eq_one_iff_of_nonzero' _ (hone.2 hn)]
    rintro ⟨M, hM⟩
    have hc := comm_all rho S hS M hM
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨c, hc'⟩ := Module.End.exists_eigenvalue (Matrix.toLin' M)
    set W := Module.End.eigenspace (Matrix.toLin' M) c with hW
    have hinv : ∀ g : G, ∀ v ∈ W, Matrix.mulVec (rho g) v ∈ W := by
      intro g v hv
      rw [hW, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv ⊢
      rw [Matrix.mulVec_mulVec, hc g, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
    rcases hirr W hinv with h | h
    · exact absurd h hc'
    · refine ⟨c, Subtype.ext ?_⟩
      apply Matrix.toLin'.injective
      refine LinearMap.ext fun v => ?_
      have hv : v ∈ W := by rw [h]; trivial
      rw [hW, Module.End.mem_eigenspace_iff] at hv
      simp only [SetLike.val_smul]
      rw [hv]
      simp
  · intro h1
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0
        exfalso
        have : Subsingleton (commutantOf rho S) := by
          constructor; intro a b; exact Subtype.ext (Subsingleton.elim _ _)
        rw [Module.finrank_zero_of_subsingleton] at h1
        exact zero_ne_one h1
      · exact h0
    refine ⟨hn, ?_⟩
    intro W hWinv
    obtain ⟨q, hq⟩ := Submodule.exists_isCompl W
    set π : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) := W.subtype ∘ₗ W.projectionOnto q hq with hπ
    have hπW : ∀ v, π v ∈ W := fun v => by simp [hπ]
    have hπid : ∀ w ∈ W, π w = w := by
      intro w hw
      show ((W.projectionOnto q hq) w : Fin n → ℂ) = w
      exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hq ⟨w, hw⟩)
    set Pm0 := LinearMap.toMatrix' π with hPm0
    have hPiv : ∀ v, Pm0.mulVec v = π v := by
      intro v; rw [← Matrix.toLin'_apply, hPm0, Matrix.toLin'_toMatrix']
    set P : Matrix (Fin n) (Fin n) ℂ := ∑ g : G, rho g⁻¹ * Pm0 * rho g with hP
    have hPc : ∀ h : G, P * rho h = rho h * P := by
      intro h
      rw [hP, Finset.sum_mul, Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulRight h) _ _ ?_
      intro g
      simp only [Equiv.coe_mulRight]
      have e1 : rho (g * h) = rho g * rho h := map_mul _ _ _
      have e2 : rho ((g * h)⁻¹) = rho h⁻¹ * rho g⁻¹ := by rw [mul_inv_rev, map_mul]
      have e3 : rho h * rho h⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      rw [e1, e2]
      simp only [← mul_assoc]
      rw [e3, one_mul]
    have hPmem : P ∈ commutantOf rho S := fun s _ => hPc s
    obtain ⟨c, hcP⟩ := (finrank_eq_one_iff_of_nonzero' _ (hone.2 hn)).1 h1 ⟨P, hPmem⟩
    have hcP' : c • (1 : Matrix (Fin n) (Fin n) ℂ) = P := congrArg Subtype.val hcP
    have hPv : ∀ v, P.mulVec v = ∑ g : G, (rho g⁻¹).mulVec (π ((rho g).mulVec v)) := by
      intro v
      rw [hP, Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPiv]
    have hPW : ∀ v, P.mulVec v ∈ W := by
      intro v
      rw [hPv]
      exact Submodule.sum_mem _ fun g _ => hWinv _ _ (hπW _)
    have hPid : ∀ w ∈ W, P.mulVec w = (Fintype.card G : ℂ) • w := by
      intro w hw
      rw [hPv]
      have : ∀ g : G, (rho g⁻¹).mulVec (π ((rho g).mulVec w)) = w := by
        intro g
        rw [hπid _ (hWinv g w hw), Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one,
          Matrix.one_mulVec]
      simp only [this, Finset.sum_const, Finset.card_univ]
      rw [← Nat.cast_smul_eq_nsmul ℂ]
    by_cases hb : W = ⊥
    · exact Or.inl hb
    · right
      obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
      have hcw : c • w = (Fintype.card G : ℂ) • w := by
        rw [← hPid w hw, ← hcP', Matrix.smul_mulVec, Matrix.one_mulVec]
      have hcG : c = (Fintype.card G : ℂ) := by
        by_contra hne
        have : (c - (Fintype.card G : ℂ)) • w = 0 := by rw [sub_smul, hcw, sub_self]
        rcases smul_eq_zero.1 this with h | h
        · exact hne (sub_eq_zero.1 h)
        · exact hw0 h
      have hc0 : c ≠ 0 := by
        rw [hcG]; exact_mod_cast Fintype.card_ne_zero
      rw [eq_top_iff]
      intro v _
      have : v = c⁻¹ • P.mulVec v := by
        rw [← hcP', Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hc0, one_smul]
      rw [this]
      exact W.smul_mem _ (hPW v)

end OMA.S_mo_99910

theorem OMA.solution : type_of% @OMA.S_mo_99910.main := OMA.S_mo_99910.aux_main
