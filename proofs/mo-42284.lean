import OMAStatements.S_mo_42284
import Mathlib

namespace OMA.MO42284

open OMA.S_mo_42284

open OMA.S_mo_42284

open OMA.S_mo_42284
theorem main' : 
    ∀ {R k : Type} [CommRing R] [IsDomain R] [CharZero R]
    [CommRing k] [Nontrivial k] (r : R →+* k) (σ : R ≃+* R),
    (∀ x, σ (σ x) = x) → (∀ x, r (σ x) = r x) → (∃ x, σ x ≠ x) →
    ∃ u : R, u ≠ 0 ∧ r u = 0 ∧ (2*u)^2 ≠ 0 ∧
      (∀ p, F σ u (F σ u p) = (-u^2*p.1, -u^2*p.2)) ∧
      (∀ p : R × R, let q := T u (σ p.1,σ p.2)
            F σ u (T u p) = (-u*q.1,-u*q.2)) ∧
      ∃ p q a b : R × R,
        red r p = (1,0) ∧ red r q = (1,0) ∧
        F σ u p ≠ 0 ∧ F σ u q ≠ 0 ∧
        proportional (F σ u p) a ∧ proportional (F σ u q) b ∧
        red r a = (1,0) ∧ red r b = (0,1) ∧
        ¬ proportional (red r a) (red r b)
    := by
  intro R k _ _ _ _ _ r σ hσ hr hex
  obtain ⟨x, hx⟩ := hex
  obtain ⟨u, hu0, hσu, hru⟩ : ∃ u : R, u ≠ 0 ∧ σ u = -u ∧ r u = 0 := by
    refine ⟨x - σ x, fun h => hx (sub_eq_zero.mp h).symm, ?_, ?_⟩
    · rw [map_sub, hσ]
      ring
    · rw [map_sub, hr, sub_self]
  refine ⟨u, hu0, hru, pow_ne_zero 2 (mul_ne_zero two_ne_zero hu0), ?_, ?_, ?_⟩
  · intro p
    show (u * σ (u * σ p.1 + σ p.2) + σ (u * σ p.2), u * σ (u * σ p.2)) = (-u ^ 2 * p.1, -u ^ 2 * p.2)
    rw [map_add, map_mul, map_mul, hσu, hσ, hσ, Prod.mk.injEq]
    exact ⟨by ring, by ring⟩
  · intro p
    show (u * σ (2 * u * p.1 + p.2) + σ (2 * u * p.2), u * σ (2 * u * p.2)) = (-u * (2 * u * σ p.1 + σ p.2), -u * (2 * u * σ p.2))
    rw [map_add, map_mul, map_mul, map_mul, map_mul, hσu, map_ofNat, Prod.mk.injEq]
    exact ⟨by ring, by ring⟩
  · refine ⟨(1, 0), (1, u), (1, 0), (0, 1), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (r 1, r 0) = (1, 0)
      rw [map_one, map_zero]
    · show (r 1, r u) = (1, 0)
      rw [map_one, hru]
    · intro h
      have h1 : u * σ 1 + σ 0 = 0 := congrArg Prod.fst h
      rw [map_one, map_zero, mul_one, add_zero] at h1
      exact hu0 h1
    · intro h
      have h1 : u * σ u = 0 := congrArg Prod.snd h
      rw [hσu] at h1
      exact hu0 (mul_self_eq_zero.mp (by linear_combination -h1))
    · show (u * σ 1 + σ 0) * 0 = (u * σ 0) * 1
      rw [map_zero]
      ring
    · show (u * σ 1 + σ u) * 1 = (u * σ u) * 0
      rw [map_one, hσu]
      ring
    · show (r 1, r 0) = (1, 0)
      rw [map_one, map_zero]
    · show (r 0, r 1) = (0, 1)
      rw [map_one, map_zero]
    · intro h
      have h1 : r 1 * r 1 = r 0 * r 0 := h
      rw [map_one, map_zero, mul_one, mul_zero] at h1
      exact one_ne_zero h1

end OMA.MO42284

theorem OMA.solution : type_of% @OMA.S_mo_42284.main := by
  exact OMA.MO42284.main'
