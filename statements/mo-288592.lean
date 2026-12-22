import Mathlib

/-!
# Compactness of locally symmetric spaces for the split general linear group

Source: https://mathoverflow.net/questions/288592

The question asks why the real orthogonal subgroup is enlarged by the positive
real scalar matrices, and which compact open neat finite-adelic levels give
compact components. We state the answer on the arithmetic double cosets that
the question gives as its components. For every positive rank and every
arithmetic subgroup of the rational general linear group, the real double
quotient by the orthogonal group alone is noncompact. With the positive scalar
matrices included, the quotient is compact precisely in rank one. Thus, in
the stated component description, no choice of level gives compact
components in rank at least two, and every level does in rank one.
-/

namespace OMA.S_mo_288592

abbrev G (n : ℕ) (R : Type) [Semiring R] := Matrix.GeneralLinearGroup (Fin n) R

def positiveUnits : Subgroup ℝˣ where
  carrier := {u | 0 < (u : ℝ)}
  one_mem' := by change (0 : ℝ) < 1; exact zero_lt_one
  mul_mem' {a b} ha hb := by
    change 0 < (a : ℝ) at ha
    change 0 < (b : ℝ) at hb
    change 0 < (a : ℝ) * (b : ℝ)
    exact mul_pos ha hb
  inv_mem' {u} hu := by
    change 0 < ((u⁻¹ : ℝˣ) : ℝ)
    simpa using inv_pos.mpr (show 0 < (u : ℝ) from hu)

abbrev orthogonalMap (n : ℕ) : Matrix.orthogonalGroup (Fin n) ℝ →* G n ℝ :=
  Unitary.toUnits

def orthogonal (n : ℕ) : Subgroup (G n ℝ) := (orthogonalMap n).range

def positiveScalarMap (n : ℕ) : positiveUnits →* G n ℝ :=
  (Matrix.GeneralLinearGroup.scalar (Fin n)).comp positiveUnits.subtype

def thick (n : ℕ) : Subgroup (G n ℝ) :=
  ((positiveScalarMap n).noncommCoprod (orthogonalMap n)
    (fun u q => Matrix.GeneralLinearGroup.scalar_commute u.val (orthogonalMap n q))).range

def integral (n : ℕ) : Subgroup (G n ℚ) :=
  (Matrix.GeneralLinearGroup.map (Int.castRingHom ℚ)).range

noncomputable def realImage {n : ℕ} (Γ : Subgroup (G n ℚ)) : Subgroup (G n ℝ) :=
  Γ.map (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ))

abbrev Component {n : ℕ} (Γ K : Subgroup (G n ℝ)) :=
  Quotient (DoubleCoset.setoid (Γ : Set (G n ℝ)) (K : Set (G n ℝ)))

theorem main : ∀ (n : ℕ), 0 < n → ∀ (Γ : Subgroup (G n ℚ)),
    Γ.Commensurable (integral n) →
    (¬ CompactSpace (Component (realImage Γ) (orthogonal n))) ∧
      (CompactSpace (Component (realImage Γ) (thick n)) ↔ n = 1) := by sorry

end OMA.S_mo_288592
