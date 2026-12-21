import OMAStatements.S_mo_319665
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319665.main) := by
  intro h
  let F : Polynomial ℚ →* Multiplicative ℕ∞ :=
    { toFun := fun p => Multiplicative.ofAdd p.trailingDegree
      map_one' := by simp
      map_mul' := fun p q => by rw [Polynomial.trailingDegree_mul, ofAdd_add] }
  obtain ⟨G, hG⟩ := h ℚ (Multiplicative ℕ∞) F (fun p hp => by
    have : p.trailingDegree = 0 := Polynomial.trailingDegree_eq_zero.mpr (by
      rw [Polynomial.coeff_zero_eq_eval_zero]; exact hp.ne_zero)
    show IsUnit (Multiplicative.ofAdd p.trailingDegree)
    rw [this, ofAdd_zero]; exact isUnit_one)
  have h1 := congrArg (fun φ => φ Polynomial.X) hG
  have h2 := congrArg (fun φ => φ (Polynomial.X ^ 2)) hG
  simp only [MonoidHom.coe_comp, Function.comp_apply, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_coe, Polynomial.coe_evalRingHom, Polynomial.eval_X, Polynomial.eval_pow,
    MonoidHom.coe_mk, OneHom.coe_mk, F, Polynomial.trailingDegree_X,
    Polynomial.trailingDegree_X_pow] at h1 h2
  rw [zero_pow two_ne_zero, h1] at h2
  have := congrArg Multiplicative.toAdd h2
  simp at this
