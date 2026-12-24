import OMAStatements.S_mo_134419
import Mathlib
-- Credit: @pankajarm

namespace OMA.X283w2B

lemma res (k₀ k R B : Type) [Field k₀] [Field k]
    [Ring R] [Algebra k R] [Ring B] [Algebra ℂ B]
    (τ : k₀ →+* k) (σ : k₀ →+* ℂ)
    (d j : ℕ) (A : Matrix (Fin d) (Fin d) k₀)
    (u v : (Fin d → k) →ₗ[k] R) (ω : R)
    (s t : (Fin d → ℂ) →ₗ[ℂ] B) (h : B) (c : ℂ)
    (hv : Function.Injective v) (hc : c ≠ 0)
    (h1 : ∀ x, v ((τ.mapMatrix A).mulVec x) = u x * ω^j)
    (h2 : ∀ x, t ((σ.mapMatrix A).mulVec x) = (c^j) • (s x * h^j))
    (hs : Function.Injective (fun x => s x * h^j)) :
    ∀ y, ∃! x, u x * ω^j = v y := by
  have inj : Function.Injective (σ.mapMatrix A).mulVec := by
    intro x0 y0 hxy
    rw [← sub_eq_zero]
    set x := x0 - y0
    have hx' : (σ.mapMatrix A).mulVec x = 0 := by
      simp only [x, Matrix.mulVec_sub, hxy, sub_self]
    have e := h2 x
    rw [hx', map_zero] at e
    have e2 : s x * h ^ j = 0 := by
      have := e.symm
      rcases smul_eq_zero.mp this with h0 | h0
      · exact absurd h0 (pow_ne_zero _ hc)
      · exact h0
    apply hs
    simp only [e2, map_zero, zero_mul]
  have hu : IsUnit (σ.mapMatrix A) := Matrix.mulVec_injective_iff_isUnit.mp inj
  have hdet : A.det ≠ 0 := by
    intro h0
    have := (Matrix.isUnit_iff_isUnit_det _).mp hu
    rw [← RingHom.map_det, h0, map_zero] at this
    exact not_isUnit_zero this
  have hu2 : IsUnit (τ.mapMatrix A) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]
    exact (isUnit_iff_ne_zero.mpr hdet).map τ
  have inj2 : Function.Injective (τ.mapMatrix A).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr hu2
  have surj2 : Function.Surjective (τ.mapMatrix A).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr hu2
  intro y
  obtain ⟨x, hx⟩ := surj2 y
  refine ⟨x, ?_, ?_⟩
  · show u x * ω ^ j = v y
    rw [← h1, hx]
  · intro x' hx'
    change u x' * ω ^ j = v y at hx'
    rw [← h1] at hx'
    apply inj2
    rw [hv hx', hx]

end OMA.X283w2B

theorem OMA.solution : type_of% @OMA.S_mo_134419.main := by
  intro k₀ k R B _ _ _ _ _ _ τ σ d j A u v ω s t h c hv hc h1 h2 hs
  exact OMA.X283w2B.res k₀ k R B τ σ d j A u v ω s t h c hv hc h1 h2 hs
