import OMAStatements.S_mo_486195
import Mathlib

/-!
Jacobson's theorem for `x^3 = x`. The ring is reduced (`z^2 = 0` gives `z = z^3 = 0`), so its
idempotents are central; every square `x^2` is idempotent, hence central. Then
`2x = (x+1)^2 - x^2 - 1` is central, and expanding `(x+1)^3 = x+1` gives `3x = -3x^2`, central.
So `x = 3x - 2x` is central.
-/

theorem OMA.solution : type_of% @OMA.S_mo_486195.main := by
  intro R _ h x y
  have red : ∀ z : R, z * z = 0 → z = 0 := by
    intro z hz
    calc z = z ^ 3 := (h z).symm
      _ = z * z * z := by noncomm_ring
      _ = 0 := by rw [hz, zero_mul]
  have idem : ∀ e : R, e * e = e → ∀ w : R, Commute e w := by
    intro e he w
    have h1 : (e * w - e * w * e) * (e * w - e * w * e) = 0 := by
      calc (e * w - e * w * e) * (e * w - e * w * e)
          = e * w * e * w - e * w * e * w * e - e * w * (e * e) * w
            + e * w * (e * e) * w * e := by noncomm_ring
        _ = 0 := by rw [he]; noncomm_ring
    have h2 : (w * e - e * w * e) * (w * e - e * w * e) = 0 := by
      calc (w * e - e * w * e) * (w * e - e * w * e)
          = w * e * w * e - w * (e * e) * w * e - e * w * e * w * e
            + e * w * (e * e) * w * e := by noncomm_ring
        _ = 0 := by rw [he]; noncomm_ring
    have h3 := sub_eq_zero.1 (red _ h1)
    have h4 := sub_eq_zero.1 (red _ h2)
    show e * w = w * e
    rw [h3, h4]
  have sqc : ∀ z : R, Commute (z ^ 2) y := by
    intro z
    apply idem
    calc z ^ 2 * z ^ 2 = z ^ 3 * z := by noncomm_ring
      _ = z ^ 2 := by rw [h z, sq]
  have c2 : Commute (2 * x) y := by
    have e : 2 * x = (x + 1) ^ 2 - x ^ 2 - 1 := by noncomm_ring
    rw [e]
    exact ((sqc (x + 1)).sub_left (sqc x)).sub_left (Commute.one_left y)
  have c3 : Commute (3 * x) y := by
    have e : (x + 1) ^ 3 - (x + 1) = 3 * x + 3 * x ^ 2 + (x ^ 3 - x) := by noncomm_ring
    rw [h (x + 1), h x, sub_self, sub_self, add_zero] at e
    rw [eq_neg_of_add_eq_zero_left e.symm]
    exact ((Commute.ofNat_left 3 y).mul_left (sqc x)).neg_left
  have e : x = 3 * x - 2 * x := by noncomm_ring
  have c : Commute x y := by
    rw [e]
    exact c3.sub_left c2
  exact c
