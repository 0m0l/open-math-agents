import OMAStatements.S_mo_401026
import Mathlib

open OMA.S_mo_401026

theorem OMA.S_mo_401026.aux_of_eq_iff (M : Type) [CommMonoid M] (x y : M) :
    of M x = of M y ↔ ∃ z : M, x * z = y * z := by
  constructor
  · intro h
    have h1 : Quotient.mk (grothSetoid M) (x, 1) = Quotient.mk (grothSetoid M) (y, 1) := h
    have h2 : (grothSetoid M).r (x, 1) (y, 1) := Quotient.exact h1
    obtain ⟨c, hc⟩ := h2
    have hc' : x * 1 * c = y * 1 * c := hc
    rw [mul_one, mul_one] at hc'
    exact ⟨c, hc'⟩
  · rintro ⟨z, hz⟩
    have h2 : (grothSetoid M).r (x, 1) (y, 1) := by
      refine ⟨z, ?_⟩
      show x * 1 * z = y * 1 * z
      rw [mul_one, mul_one]
      exact hz
    have h1 : Quotient.mk (grothSetoid M) (x, 1) = Quotient.mk (grothSetoid M) (y, 1) :=
      Quotient.sound h2
    exact h1

theorem OMA.S_mo_401026.aux_mk_eq (M : Type) [CommMonoid M] (a b : M) :
    (Quotient.mk (grothSetoid M) (a, b) : Groth M) = of M a * (of M b)⁻¹ := by
  show Quotient.mk (grothSetoid M) (a, b) = Quotient.mk (grothSetoid M) (a * 1, 1 * b)
  rw [mul_one, one_mul]

theorem OMA.S_mo_401026.aux_exists_lift (M G : Type) [CommMonoid M] [CommGroup G] (P : M →* G) :
    ∃ Q : Groth M →* G,
      ∀ a b : M, Q (Quotient.mk (grothSetoid M) (a, b)) = P a * (P b)⁻¹ := by
  have hwd : ∀ p q : M × M, (grothSetoid M).r p q →
      P p.1 * (P p.2)⁻¹ = P q.1 * (P q.2)⁻¹ := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨c, hc⟩
    have hc' : a * b' * c = a' * b * c := hc
    have h := congrArg P hc'
    simp only [map_mul] at h
    have h2 : P a * P b' = P a' * P b := mul_right_cancel h
    show P a * (P b)⁻¹ = P a' * (P b')⁻¹
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff_mul_eq_mul]
    exact h2
  refine ⟨{ toFun := Quotient.lift (fun p : M × M => P p.1 * (P p.2)⁻¹) hwd
            map_one' := ?_
            map_mul' := ?_ }, ?_⟩
  · show P 1 * (P 1)⁻¹ = 1
    rw [mul_inv_cancel]
  · intro x y
    obtain ⟨⟨a1, a2⟩, rfl⟩ := Quotient.exists_rep x
    obtain ⟨⟨b1, b2⟩, rfl⟩ := Quotient.exists_rep y
    show P (a1 * b1) * (P (a2 * b2))⁻¹ = P a1 * (P a2)⁻¹ * (P b1 * (P b2)⁻¹)
    rw [map_mul, map_mul, mul_inv, mul_mul_mul_comm]
  · intro a b
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_401026.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M N _ _ i hi q
    obtain ⟨⟨n1, n2⟩, rfl⟩ := Quotient.exists_rep q
    obtain ⟨a, rfl⟩ := hi n1
    obtain ⟨b, rfl⟩ := hi n2
    exact ⟨Quotient.mk (grothSetoid M) (a, b), rfl⟩
  · intro M _ x y
    refine ⟨aux_of_eq_iff M x y, ?_⟩
    intro h
    have hx : of M x ^ 2 = of M y ^ 2 := by
      rw [← map_pow (of M) x 2, ← map_pow (of M) y 2, h]
    rw [mul_pow, inv_pow, hx, mul_inv_cancel]
  · refine ⟨ℤ, inferInstance, 1, -1, by decide, by decide, ?_⟩
    rw [mul_inv_eq_one]
    exact (aux_of_eq_iff ℤ 1 (-1)).mpr ⟨0, by decide⟩
  · intro M G _ _ P
    obtain ⟨Q, hQ⟩ := aux_exists_lift M G P
    refine ExistsUnique.intro Q ?_ ?_
    · apply MonoidHom.ext
      intro x
      have hx : of M x = Quotient.mk (grothSetoid M) (x, 1) := rfl
      show Q (of M x) = P x
      rw [hx, hQ, map_one, inv_one, mul_one]
    · intro Q' hQ'
      have hQ'' : Q'.comp (of M) = P := hQ'
      apply MonoidHom.ext
      intro q
      obtain ⟨⟨a, b⟩, rfl⟩ := Quotient.exists_rep q
      have ha : Q' (of M a) = P a := by
        rw [← hQ'']
        rfl
      have hb : Q' (of M b) = P b := by
        rw [← hQ'']
        rfl
      rw [hQ, aux_mk_eq M a b, map_mul, map_inv, ha, hb]
