import OMAStatements.S_mo_102523
import Mathlib

open MvPolynomial OMA.S_mo_102523 in
theorem OMA.solution : type_of% @OMA.S_mo_102523.main := by
  intro k _ m G _ X _ x
  let S : Set (Fin m → k) := Set.range (fun g : G => (↑(g • x) : Fin m → k))
  let Φ : MvPolynomial (Fin m) k →ₐ[k] (G → k) :=
    aeval (fun i : Fin m => fun g : G => (g • x).val i)
  have hΦ : ∀ p g, Φ p g = eval (↑(g • x) : Fin m → k) p := by
    intro p g
    have h := congrArg (fun ψ => ψ p) (MvPolynomial.comp_aeval (R := k)
      (fun i : Fin m => fun g : G => (g • x).val i) (Pi.evalAlgHom k (fun _ : G => k) g))
    simp only [AlgHom.comp_apply, Pi.evalAlgHom_apply] at h
    rw [h]
    rfl
  have hvan : van (zcl S) = RingHom.ker Φ := by
    ext p
    simp only [van, Ideal.mem_iInf, RingHom.mem_ker, zcl]
    constructor
    · intro hp
      funext g
      rw [hΦ]
      exact hp ⟨_, fun q hq => by
        simp only [van, Ideal.mem_iInf, RingHom.mem_ker] at hq
        exact hq ⟨_, g, rfl⟩⟩
    · rintro hp ⟨y, hy⟩
      apply hy
      simp only [van, Ideal.mem_iInf, RingHom.mem_ker]
      rintro ⟨_, g, rfl⟩
      rw [← hΦ, hp]
      rfl
  refine ⟨(Ideal.quotientEquivAlgOfEq k hvan).trans ((Ideal.quotientKerEquivRange Φ).trans
    (Subalgebra.equivOfEq _ _ ?_))⟩
  rw [← Algebra.adjoin_range_eq_range_aeval]
