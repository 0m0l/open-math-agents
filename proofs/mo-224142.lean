import OMAStatements.S_mo_224142
import Mathlib.Tactic.Linarith

namespace OMA.P_mo_224142
open OMA.S_mo_224142 Filter Topology Module

lemma mem_fiber {E L : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : L → E →L[ℝ] ℝ) (v : E) : v ∈ linearFiber D ↔ ∀ ξ, D ξ v = 0 := by
  simp [linearFiber, Submodule.mem_iInf]

end OMA.P_mo_224142

open OMA.S_mo_224142 OMA.P_mo_224142 Filter Topology Module in
/-- Differentiate the conserved quantities along curves; the fiber is the B-orthogonal of
the range of A, so double orthogonality and rank-nullity give the rest. -/
theorem OMA.solution : type_of% @OMA.S_mo_224142.main := by
  intro E L _ _ _ _ _ _ B A μ D x hnd hrefl hμ hD horb
  have ha : ∀ (γ : ℝ → E) (v : E), γ 0 = x → HasDerivAt γ v 0 →
      (∀ᶠ t in 𝓝 (0 : ℝ), ∀ η, μ η (γ t) = μ η x) → v ∈ linearFiber D := by
    intro γ v hγ0 hd hev
    rw [mem_fiber]
    intro ξ
    have h0 := hμ ξ
    rw [← hγ0] at h0
    have h1 : HasDerivAt (fun t => μ ξ (γ t)) (D ξ v) 0 := h0.comp_hasDerivAt 0 hd
    have h2 : HasDerivAt (fun t => μ ξ (γ t)) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (μ ξ x)).congr_of_eventuallyEq
        (hev.mono fun t ht => ht ξ)
    exact h1.unique h2
  have hb : linearFiber D = B.orthogonal (LinearMap.range A) := by
    ext v
    rw [mem_fiber, LinearMap.BilinForm.mem_orthogonal_iff]
    constructor
    · rintro h _ ⟨ξ, rfl⟩
      rw [← hD]; exact h ξ
    · intro h ξ
      rw [hD]; exact h _ ⟨ξ, rfl⟩
  refine ⟨ha, hb, ?_, ?_, ?_⟩
  · rw [hb, LinearMap.BilinForm.orthogonal_orthogonal hnd hrefl]
  · rintro _ ⟨ξ, rfl⟩
    obtain ⟨γ, hγ0, hd, hev⟩ := horb ξ
    exact ha γ _ hγ0 hd hev
  · rw [hb, LinearMap.BilinForm.finrank_orthogonal hnd]
    have h1 := LinearMap.finrank_range_add_finrank_ker A
    have h2 := Submodule.finrank_le (LinearMap.range A)
    omega
