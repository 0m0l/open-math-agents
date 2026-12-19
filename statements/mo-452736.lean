import Mathlib

/-!
# Relations among divided difference operators and simple reflections in type A

Source: https://mathoverflow.net/questions/452736
Credit: @zarnab222-dev

The source works in the skew group ring of W = S_(n+1) over F, the fraction field of
R = Z[x_1, ..., x_(n+1)], with s_i the transposition of x_i and x_(i+1) and
d_i = (1/(x_i - x_(i+1))) (1 - s_i), and states the relations
d_1 s_2 d_1 = s_2 d_1 d_2 + d_2 d_1 s_2  and  s_1 d_2 d_1 = d_2 d_1 s_2 + d_1 d_2.
This states both relations for every n >= 2 (here n + 1 = m + 3 variables), read through the natural
action of the skew group ring on F: a product of operators acts by composition, s_i acts as the field
automorphism of F induced by swapping x_i and x_(i+1), and d_i f = (f - s_i f)/(x_i - x_(i+1)).
In Lean the variables are indexed from 0, so x_1, x_2, x_3 are x 0, x 1, x 2.
-/

namespace OMA.S_mo_452736

/-- The polynomial ring Z[x_1, ..., x_(m+3)]. -/
abbrev R (m : ℕ) := MvPolynomial (Fin (m + 3)) ℤ

/-- Its fraction field F. -/
abbrev F (m : ℕ) := FractionRing (R m)

/-- The variable x_(i+1) as an element of F. -/
noncomputable def x (m : ℕ) (i : Fin (m + 3)) : F m := algebraMap (R m) (F m) (MvPolynomial.X i)

/-- The automorphism of F swapping the variables x_(a+1) and x_(b+1). -/
noncomputable def sw (m : ℕ) (a b : Fin (m + 3)) : F m ≃+* F m :=
  IsFractionRing.ringEquivOfRingEquiv (MvPolynomial.renameEquiv ℤ (Equiv.swap a b)).toRingEquiv

/-- The divided difference operator (f - s f)/(x_(a+1) - x_(b+1)) for s swapping these variables. -/
noncomputable def dd (m : ℕ) (a b : Fin (m + 3)) (f : F m) : F m := (f - sw m a b f) / (x m a - x m b)

/-- The source's s_1 and s_2. -/
noncomputable def s1 (m : ℕ) : F m ≃+* F m := sw m 0 1
noncomputable def s2 (m : ℕ) : F m ≃+* F m := sw m 1 2

/-- The source's d_1 and d_2. -/
noncomputable def d1 (m : ℕ) (f : F m) : F m := dd m 0 1 f
noncomputable def d2 (m : ℕ) (f : F m) : F m := dd m 1 2 f

theorem main : ∀ m : ℕ, ∀ f : F m,
    d1 m (s2 m (d1 m f)) = s2 m (d1 m (d2 m f)) + d2 m (d1 m (s2 m f)) ∧
    s1 m (d2 m (d1 m f)) = d2 m (d1 m (s2 m f)) + d1 m (d2 m f) := by
  sorry

end OMA.S_mo_452736
