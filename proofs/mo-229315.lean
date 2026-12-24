import OMAStatements.S_mo_229315
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_229315

open Polynomial

theorem x240_notflat (k : Type) [Field k] (p : Option k) :
    ¬ Module.Flat k[X] (k[X] ⧸ chartIdeal k p) := by
  intro hF
  set a := p.getD 0
  have hreg : IsRegular (X - C a : k[X]) :=
    IsRegular.of_ne_zero (X_sub_C_ne_zero a)
  have hs := @Module.Flat.isSMulRegular_of_isRegular k[X] (k[X] ⧸ chartIdeal k p) _ _ _
    (X - C a) hreg hF
  have h1 : (X - C a : k[X]) • (Submodule.Quotient.mk (1 : k[X]) :
      k[X] ⧸ chartIdeal k p) = (X - C a) • 0 := by
    rw [smul_zero, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
      Submodule.Quotient.mk_eq_zero]
    simp [chartIdeal, RingHom.mem_ker, a]
  have h2 := hs h1
  rw [Submodule.Quotient.mk_eq_zero] at h2
  simp [chartIdeal, RingHom.mem_ker] at h2

theorem x240_deg (k : Type) [Field k] :
    ∀ x ∈ principalDivisors k, Finsupp.linearCombination ℤ (fun _ : Option k => (1 : ℤ)) x = 0 := by
  intro x hx
  have : principalDivisors k ≤
      LinearMap.ker (Finsupp.linearCombination ℤ (fun _ : Option k => (1 : ℤ))) := by
    unfold principalDivisors
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    simp
  exact this hx

theorem x240_sol : ∀ (k : Type) [Field k] [IsAlgClosed k],
    Module.Flat k[X] k[X] ∧
    (∀ p : Option k, ¬ Module.Flat k[X] (k[X] ⧸ chartIdeal k p)) ∧
    ¬ ∃ D : Option k →₀ ℤ,
      D - Finsupp.single none 1 ∈ principalDivisors k ∧ FlatCycle k D := by
  intro k _ _
  refine ⟨inferInstance, x240_notflat k, ?_⟩
  rintro ⟨D, hD, hF⟩
  have hD0 : D = 0 := by
    ext p
    by_contra h
    exact x240_notflat k p (hF p h)
  subst hD0
  have := x240_deg k _ hD
  simp at this

end OMA.S_mo_229315

theorem OMA.solution : type_of% @OMA.S_mo_229315.main := OMA.S_mo_229315.x240_sol
