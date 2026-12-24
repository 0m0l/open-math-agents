import OMAStatements.S_arxiv_2501_03025
import Mathlib

open scoped InnerProductSpace

universe u

theorem OMA.perp_zero_2501 {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : Set E) (hB : Submodule.span ℝ B = ⊤) (x : E) (h : ∀ b ∈ B, ⟪(b : E), x⟫_ℝ = 0) : x = 0 := by
  have : innerₛₗ ℝ x = 0 := by
    apply LinearMap.ext_on hB
    intro b hb
    simp only [innerₛₗ_apply_apply, LinearMap.zero_apply]
    rw [real_inner_comm]; exact h b hb
  have hx : ⟪x, x⟫_ℝ = 0 := by
    have := LinearMap.congr_fun this x
    simpa using this
  exact inner_self_eq_zero.mp hx

theorem OMA.build_2501 {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (A B A' B' : Set E)
    (hA : Submodule.span ℝ A = ⊤) (hB : Submodule.span ℝ B = ⊤)
    (g : A ≃ A') (q : B ≃ B')
    (hi : ∀ (a : A) (b : B), ⟪(a : E), (b : E)⟫_ℝ = ⟪(g a : E), (q b : E)⟫_ℝ) :
    ∃ G : E ≃ₗ[ℝ] E, ∀ a : A, G a = g a := by
  let T : E →ₗ[ℝ] (B → ℝ) := LinearMap.pi (fun b : B => innerₛₗ ℝ (b : E))
  let T' : E →ₗ[ℝ] (B → ℝ) := LinearMap.pi (fun b : B => innerₛₗ ℝ (q b : E))
  have hTa : ∀ a : A, T a = T' (g a) := by
    intro a; funext b
    simp only [T, T', LinearMap.pi_apply, innerₛₗ_apply_apply]
    rw [real_inner_comm, hi a b, real_inner_comm]
  have hT : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    apply OMA.perp_zero_2501 B hB x
    intro b hb
    have := congrFun hx ⟨b, hb⟩
    simpa [T] using this
  have hle : LinearMap.range T ≤ LinearMap.range T' := by
    rw [LinearMap.range_eq_map, ← hA, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨g ⟨a, ha⟩, (hTa ⟨a, ha⟩).symm⟩
  have h1 : Module.finrank ℝ (LinearMap.range T) = Module.finrank ℝ E := LinearMap.finrank_range_of_inj hT
  have h2 : Module.finrank ℝ (LinearMap.range T') ≤ Module.finrank ℝ E := LinearMap.finrank_range_le T'
  have hR : LinearMap.range T = LinearMap.range T' :=
    Submodule.eq_of_le_of_finrank_le hle (by omega)
  have hT' : Function.Injective T' := by
    have h3 := LinearMap.finrank_range_add_finrank_ker T'
    have h4 : Module.finrank ℝ (LinearMap.range T') = Module.finrank ℝ E := by rw [← hR, h1]
    have h5 : Module.finrank ℝ (LinearMap.ker T') = 0 := by omega
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.finrank_eq_zero.mp h5
  refine ⟨(LinearEquiv.ofInjective T hT).trans ((LinearEquiv.ofEq _ _ hR).trans
    (LinearEquiv.ofInjective T' hT').symm), fun a => ?_⟩
  apply hT'
  rw [← hTa]
  have := LinearEquiv.ofInjective_apply T' (h := hT')
    (((LinearEquiv.ofInjective T hT).trans ((LinearEquiv.ofEq _ _ hR).trans
    (LinearEquiv.ofInjective T' hT').symm)) (a : E))
  rw [← this]
  simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_03025.main := by
  intro E _ _ _ C _ _ A B A' B' _ _ _ _ hA hB g q hi
  obtain ⟨G, hG⟩ := OMA.build_2501 A B A' B' hA hB g q hi
  obtain ⟨Q, hQ⟩ := OMA.build_2501 B A B' A' hB hA q g
    (fun b a => by rw [real_inner_comm, hi a b, real_inner_comm])
  have h1 : ∀ b ∈ B, ∀ z, ⟪Q b, G z⟫_ℝ = ⟪b, z⟫_ℝ := by
    intro b hb
    have : (innerₛₗ ℝ (Q b)).comp (G : E →ₗ[ℝ] E) = innerₛₗ ℝ b := by
      apply LinearMap.ext_on hA
      intro a ha
      simp only [LinearMap.coe_comp, Function.comp_apply, innerₛₗ_apply_apply, LinearEquiv.coe_coe]
      rw [show Q b = q ⟨b, hb⟩ from hQ ⟨b, hb⟩, show G a = g ⟨a, ha⟩ from hG ⟨a, ha⟩,
        real_inner_comm, ← hi ⟨a, ha⟩ ⟨b, hb⟩, real_inner_comm]
    exact fun z => LinearMap.congr_fun this z
  have key : ∀ y z, ⟪Q y, G z⟫_ℝ = ⟪y, z⟫_ℝ := by
    intro y z
    have : (innerₛₗ ℝ (G z)).comp (Q : E →ₗ[ℝ] E) = innerₛₗ ℝ z := by
      apply LinearMap.ext_on hB
      intro b hb
      simp only [LinearMap.coe_comp, Function.comp_apply, innerₛₗ_apply_apply, LinearEquiv.coe_coe]
      rw [real_inner_comm, h1 b hb z, real_inner_comm]
    have := LinearMap.congr_fun this y
    simp only [LinearMap.coe_comp, Function.comp_apply, innerₛₗ_apply_apply, LinearEquiv.coe_coe] at this
    rw [real_inner_comm, this, real_inner_comm]
  refine ⟨G, Q, hG, hQ, ?_⟩
  rw [LinearMap.eq_adjoint_iff]
  intro x y
  simp only [LinearEquiv.coe_coe]
  rw [← key x (G.symm y), LinearEquiv.apply_symm_apply]
