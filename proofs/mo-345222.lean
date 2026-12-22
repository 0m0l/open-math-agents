import OMAStatements.S_mo_345222
import Mathlib

namespace OMA.MO345222

open OMA.S_mo_345222

open OMA.S_mo_345222

theorem main' : 
    ∀ (A B C D E R : Type) (zB : B) (zC : C)
      (add : B → B → B) (neg : B → B)
      (j : A → C) (j' : B → C) (p : A → B)
      (c : D → A) (c' : E → B) (q : D → E)
      (unitD : R → D) (unitE : R → E)
      (subD : D → D → D) (subE : E → E → E),
    (∀ a, j' (p a) = j a) →
    (∀ a, j a = zC → ∃ d, c d = a) →
    (∀ b, j' b = zC → ∃ e, c' e = b) →
    (∀ e, j' (c' e) = zC) →
    (∀ a e, j' (add (p a) (c' e)) = j a) →
    (∀ a b, j' b = j a → j' (add b (neg (p a))) = zC) →
    (∀ b x, add x (add b (neg x)) = b) →
    (∀ b, add b (neg b) = zB) →
    (∀ b x, add b (neg x) = zB → b = x) →
    (∀ d, c' (q d) = p (c d)) →
    (∀ e, c' e = zB → ∃ r, e = unitE r) →
    (∀ r, q (unitD r) = unitE r) →
    (∀ d r, c (subD d (unitD r)) = c d) →
    (∀ d t, q (subD d t) = subE (q d) (q t)) →
    (∀ e t, c' (subE e t) = add (c' e) (neg (c' t))) →
    (∀ e t, subE e (subE e t) = t) →
    (∀ a e, add (p a) (neg (c' e)) = zB ↔ ∃ d, c d = a ∧ q d = e) ∧
    (∀ b, (∃ a, j' b = j a) ↔ ∃ a e, b = add (p a) (c' e))
    := by
  intro A B C D E R zB zC add neg j j' p c c' q unitD unitE subD subE h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  refine ⟨?_, ?_⟩
  · intro a e
    constructor
    · intro h
      have hpa : p a = c' e := h9 _ _ h
      have hja : j a = zC := by rw [← h1, hpa, h4]
      obtain ⟨d, hd⟩ := h2 a hja
      have hc : c' (subE (q d) e) = zB := by rw [h15, h10, hd, hpa, h8]
      obtain ⟨r, hr⟩ := h11 _ hc
      refine ⟨subD d (unitD r), ?_, ?_⟩
      · rw [h13, hd]
      · rw [h14, h12, ← hr, h16]
    · rintro ⟨d, rfl, rfl⟩
      rw [h10, h8]
  · intro b
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨e, he⟩ := h3 _ (h6 a b ha)
      exact ⟨a, e, by rw [he, h7]⟩
    · rintro ⟨a, e, rfl⟩
      exact ⟨a, h5 a e⟩

end OMA.MO345222

theorem OMA.solution : type_of% @OMA.S_mo_345222.main := by
  exact OMA.MO345222.main'
