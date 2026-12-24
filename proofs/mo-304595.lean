import OMAStatements.S_mo_304595
import Mathlib.Analysis.Complex.CoveringMap

namespace OMA.P_mo_304595
open OMA.S_mo_304595

theorem affine_exp {n : ℕ} (x : Fin n → ℂ) (hx : affine n x) : toric n (fun i => Complex.exp (x i)) := by
  refine ⟨fun i => Complex.exp_ne_zero _, fun i j hij => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    exact (hx i j hij m).1 hm
  · rw [← Complex.exp_add] at h
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 h
    exact (hx i j hij m).2 hm

theorem toric_log {n : ℕ} (x : Fin n → ℂ) (hx : toric n (fun i => Complex.exp (x i))) : affine n x := by
  intro i j hij m
  refine ⟨fun h => (hx.2 i j hij).1 ?_, fun h => (hx.2 i j hij).2 ?_⟩
  all_goals beta_reduce
  · rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · rw [← Complex.exp_add, h, Complex.exp_int_mul_two_pi_mul_I]

end OMA.P_mo_304595

open OMA.S_mo_304595 OMA.P_mo_304595 in
/-- Lift each coordinate through the covering exp : ℂ → ℂ \ {0} (simply connected, locally path connected domain); the lift lands in the affine complement, contract there, and push the homotopy back by exp. -/
theorem OMA.solution : type_of% @OMA.S_mo_304595.main := by
  intro n hyp A _ _ _ f hf hfs
  obtain ⟨a₀⟩ : Nonempty A := inferInstance
  have lift : ∀ i : Fin n, ∃ F : C(A, ℂ), Complex.exp ∘ F = fun a => f a i := by
    intro i
    obtain ⟨F, ⟨_, hF⟩, _⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
      ⟨fun a => f a i, (continuous_apply i).comp hf⟩ (a₀ := a₀) (e₀ := Complex.log (f a₀ i))
      (Complex.exp_log ((hfs a₀).1 i)) (fun a => (hfs a).1 i)
    exact ⟨F, hF⟩
  choose F hF using lift
  let z : A → Fin n → ℂ := fun a i => F i a
  have hz : Continuous z := continuous_pi fun i => (F i).continuous
  have hze : ∀ a i, Complex.exp (z a i) = f a i := fun a i => congrFun (hF i) a
  have hza : ∀ a, affine n (z a) := fun a => toric_log _ (by
    have : (fun i => Complex.exp (z a i)) = f a := funext (hze a)
    rw [this]; exact hfs a)
  obtain ⟨H, c, hH, h0, h1, hs⟩ := hyp A z hz hza
  refine ⟨fun p i => Complex.exp (H p i), fun i => Complex.exp (c i),
    continuous_pi fun i => Complex.continuous_exp.comp ((continuous_apply i).comp hH),
    fun x => funext fun i => by simp only [h0, hze], fun x => funext fun i => by simp only [h1],
    fun p => affine_exp _ (hs p)⟩
