import OMAReductions.R_Erdos470_erdos_470_parts_i_R2_H2_R1
import Mathlib

/-!
# Proof of `Erdos470.erdos_470.parts.i.R2.H2.R1.H1`

The two factor equations pin `x = D*p - s` and `y = D*q - s`, so what is left is one ring identity.
Write the left difference `A = (D*p-s)*(D*q-s) + D*E - s*(s+D)` and the right difference
`B = s*((p+1)*(q+1)) - ((s+D)*(p*q)+E)`. Expanding both gives `A = -D * B`, and `D` is positive, so
`D` is nonzero in the integers and the two differences vanish together. Each equation says only that
its own difference is zero, which is exactly the two-way implication.
-/

theorem OMA.solution : OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R1.H1 := by
  intro s D x y p q E hD hx hy
  have hx' : x = D * p - s := by omega
  have hy' : y = D * q - s := by omega
  subst hx'
  subst hy'
  have key : (D * p - s) * (D * q - s) + D * E - s * (s + D)
      = -D * (s * ((p + 1) * (q + 1)) - ((s + D) * (p * q) + E)) := by ring
  have hDz : D ≠ 0 := by omega
  constructor
  · intro h
    have hA : (D * p - s) * (D * q - s) + D * E - s * (s + D) = 0 := by rw [h]; ring
    rw [key, mul_eq_zero] at hA
    rcases hA with hn | hz
    · exact absurd hn (fun hh => hDz (by omega))
    · exact sub_eq_zero.mp hz
  · intro h
    rw [← sub_eq_zero, key, h, sub_self, mul_zero]