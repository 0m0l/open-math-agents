import OMAStatements.S_mo_375806
import Mathlib

namespace OMA.MO375806

open OMA.S_mo_375806

open OMA.S_mo_375806

open OMA.S_mo_375806
theorem main' : 
    ∀ (C : Atlas) (n : Nat) (F : Descent C (Fin n)),
    (∀ p q : Perm (Fin n), p.f = q.f → p = q) ∧
    ∃ (U : Descent C (Perm (Fin n))) (sheet : Perm (Fin n))
      (label : Perm (Fin n) → Fin n → Fin n) (unlabel : Perm (Fin n) → Fin n → Fin n),
      (∀ i, label sheet i = i) ∧
      (∀ p i, unlabel p (label p i) = i ∧ label p (unlabel p i) = i) ∧
      (∀ r p i, label ((U.step r).f p) i = (F.step r).f (label p i)) ∧
      (∀ r p x, unlabel ((U.step r).f p) ((F.step r).f x) = unlabel p x) ∧
      (∀ r p q, (U.step r).f p = q ↔ ∀ i, q.f i = (F.step r).f (p.f i))
    := by
  intro C n F
  have extG : ∀ (A : Type) (p q : Perm A), p.f = q.f → p = q := by
    intro A p q h
    obtain ⟨pf, pinv, pl, _⟩ := p
    obtain ⟨qf, qinv, _, qr⟩ := q
    have h1 : pf = qf := h
    subst h1
    have h2 : pinv = qinv := by
      funext a
      have e := pl (qinv a)
      rw [qr a] at e
      exact e
    subst h2
    rfl
  refine ⟨extG (Fin n), ?_⟩
  have hmk : ∃ mk : Perm (Fin n) → Perm (Perm (Fin n)), ∀ g p, (mk g).f p = compose g p := by
    refine ⟨fun g => ⟨fun p => compose g p, fun p => compose ⟨g.inv, g.f, g.right, g.left⟩ p, ?_, ?_⟩, fun g p => rfl⟩
    · intro p
      apply extG
      funext x
      exact g.left (p.f x)
    · intro p
      apply extG
      funext x
      exact g.right (p.f x)
  obtain ⟨mk, hmk⟩ := hmk
  have hunit : ∀ u, mk (F.step (C.diag u)) = ident := by
    intro u
    apply extG
    funext p
    rw [hmk, F.unit u]
    apply extG
    funext x
    rfl
  have hco : ∀ r s h, mk (F.step (C.join r s h)) = compose (mk (F.step s)) (mk (F.step r)) := by
    intro r s h
    apply extG
    funext p
    show (mk (F.step (C.join r s h))).f p = (mk (F.step s)).f ((mk (F.step r)).f p)
    simp only [hmk, F.cocycle r s h]
    apply extG
    funext x
    rfl
  refine ⟨⟨fun r => mk (F.step r), fun r => C.enlarge r _ _ (F.locally r) (fun s hs => congrArg mk hs), hunit, hco⟩, ident, fun p i => p.f i, fun p i => p.inv i, fun i => rfl, fun p i => ⟨p.left i, p.right i⟩, ?_, ?_, ?_⟩
  · intro r p i
    exact congrArg (fun q : Perm (Fin n) => q.f i) (hmk (F.step r) p)
  · intro r p x
    exact (congrArg (fun q : Perm (Fin n) => q.inv ((F.step r).f x)) (hmk (F.step r) p)).trans (congrArg p.inv ((F.step r).left x))
  · intro r p q
    have e : (mk (F.step r)).f p = compose (F.step r) p := hmk (F.step r) p
    constructor
    · intro h i
      have h' : compose (F.step r) p = q := e.symm.trans h
      subst h'
      rfl
    · intro h
      refine e.trans (extG _ _ _ ?_)
      funext i
      exact (h i).symm

end OMA.MO375806

theorem OMA.solution : type_of% @OMA.S_mo_375806.main := by
  exact OMA.MO375806.main'
