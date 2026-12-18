import OMAStatements.S_mo_231789
import Mathlib

namespace OMA.MO231789

open OMA.S_mo_231789

theorem eval_zero_along {k : Type*} [Field k] {n : ℕ} (p v : Fin (n + 1) → k)
    (h : MvPolynomial (Fin (n + 1)) k) :
    Polynomial.eval 0 (along p v h) = MvPolynomial.eval p h := by
  have : (Polynomial.evalRingHom (0 : k)).comp (along p v) = MvPolynomial.eval p := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [along]
    · intro i; simp [along]
  exact congrArg (fun φ => φ h) this

end OMA.MO231789

open OMA.S_mo_231789 OMA.MO231789 in
theorem OMA.solution : type_of% @OMA.S_mo_231789.main := by
  intro k _ _ n q equations gp hq hirr _ hgp hdiv hline
  choose! v hvq hvf using hline
  have hq0 : q ≠ 0 := hirr.ne_zero
  have hqdeg : q.totalDegree = 2 := hq.totalDegree hq0
  have key : ∀ N, ∀ h : MvPolynomial (Fin (n + 1)) k, h.totalDegree = N →
      (∀ p ∈ gp, along p (v p) h = 0) → h = 0 := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro h hN hA
      by_contra hne
      have hvan : ∀ p ∈ gp, MvPolynomial.eval p h = 0 := by
        intro p hp
        rw [← eval_zero_along p (v p) h, hA p hp]
        simp
      obtain ⟨h', rfl⟩ := hdiv h hvan
      have hh' : h' ≠ 0 := by
        rintro rfl
        exact hne (mul_zero q)
      have hA' : ∀ p ∈ gp, along p (v p) h' = 0 := by
        intro p hp
        have := hA p hp
        rw [map_mul] at this
        exact (mul_eq_zero.mp this).resolve_left (hvq p hp)
      have hdeg : (q * h').totalDegree = q.totalDegree + h'.totalDegree :=
        MvPolynomial.totalDegree_mul_of_isDomain hq0 hh'
      exact hh' (ih h'.totalDegree (by omega) h' rfl hA')
  intro f hf
  exact key _ f rfl (fun p hp => hvf p hp f hf)
