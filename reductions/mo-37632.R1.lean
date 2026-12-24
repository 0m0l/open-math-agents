import OMAStatements.S_mo_37632

/-!
Credit: @bigdegenenergy.

The special case uses the actual upper triangular subgroup of SL₂, not a
restriction on the characteristic. The two coordinates used below are ratios
on the two charts of the total tangent space.
-/

namespace OMA.R_mo_37632_R1

open OMA.S_mo_37632 (SL entries Semisimple BorelSubgroup FrobeniusSplit)

/-- The full two-chart splitting for SL₂ with its upper triangular Borel. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [CharP K p], p.Prime →
    ∀ (B : Subgroup (SL K 2)), (∀ g : SL K 2, g ∈ B ↔ entries g (1, 0) = 0) →
      FrobeniusSplit p (⊤ : Subgroup (SL K 2)) B

/-- The remaining admissible pairs, excluding precisely the pair handled above. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [CharP K p], p.Prime →
    ∀ (d : ℕ) (G B : Subgroup (SL K d)), Semisimple G → BorelSubgroup G B →
      (¬ ∃ e : d = 2, G = ⊤ ∧
        ∀ g : SL K d, g ∈ B ↔ entries g (Fin.cast e.symm 1, Fin.cast e.symm 0) = 0) →
      FrobeniusSplit p G B

/-!
Proof plan for the special case:
* The Lie spaces are the trace-zero matrices and the upper triangular
  trace-zero matrices, respectively. The determinant equation and (for the
  Borel) the lower-left entry give the necessary conditions. The derivatives
  at the identity of the upper and lower unipotent curves and the diagonal
  curve diag(t,t⁻¹) span the announced spaces (omit the lower curve for B).
  A vanishing polynomial restricts to zero along these curves since K is
  infinite, so its differential kills those derivatives.
* For a first column (a,c) and tangent matrix with lower-left entry v,
  the coordinates are (c/a,v/a²) on a ≠ 0 and (a/c,−v/c²) on c ≠ 0.
  Polynomial representatives are given by the matrices with rows
  (1,0),(x,1) and (u,−1),(1,0), paired with tangent matrices having
  only the lower-left entry nonzero, equal to y and −w, respectively.
  Right multiplication by b in B scales the first column by b₀₀ and
  conjugation by b⁻¹ scales v by b₀₀². Conversely, equal coordinates on a
  chart give proportional columns, so the change of frame belongs to B;
  the tangent difference is upper triangular and trace zero. Thus the
  representatives and the coordinates give precisely the fibers used in
  the statement. Pullback along the representatives makes saturated opens
  Zariski open in the charts and the sections locally polynomial fractions.
  In the opposite direction, locally polynomial fractions pull back to
  the stated regular functions by clearing powers of a or c. To specify
  regularity at a point using one denominator, one can multiply numerator
  and denominator by a principal-open polynomial cutting out a neighborhood
  where the formula is valid, and by the relevant chart coordinate a or c.
* In each polynomial chart keep the monomials whose two exponents are
  divisible by p and take their p-th roots, including coefficient roots.
  The resulting additive operator S satisfies S(h^p g) = h S(g) and S(1)=1.
  At a denominator b it sends f/b to S(f b^(p−1))/b; clearing denominators
  with the semilinearity identity makes this independent of presentation.
  In particular these formulas define a local operation on sections.
  On the overlap the substitution (u,w) = (x⁻¹,−x⁻²y) sends (i,j) to
  (−i−2j,j) with sign (−1)^j. This preserves joint divisibility by p;
  for retained terms the p-th root of the sign is (−1)^(j/p). Therefore
  the Laurent operators agree, and their localizations do too. The two
  chart operations give one operation on sections, commuting with
  restriction, with the required Frobenius and module identities. The
  operation can be extended by zero on inputs that are not sections on
  a tangent open; those inputs carry no requirements in the statement.

The combination only tests the dimension, full-group condition, and upper
triangular membership condition. In the positive branch substitution puts
both groups in the types of the special case; otherwise the exclusion is
exactly the premise of the remainder.
-/

theorem main : H1 → H2 → type_of% @OMA.S_mo_37632.main := by
  classical
  intro h₁ h₂ K _ _ p _ hp d G B hG hB
  by_cases h : ∃ e : d = 2, G = ⊤ ∧
      ∀ g : SL K d, g ∈ B ↔ entries g (Fin.cast e.symm 1, Fin.cast e.symm 0) = 0
  · obtain ⟨rfl, rfl, htri⟩ := h
    exact h₁ K p hp B htri
  · exact h₂ K p hp d G B hG hB h

end OMA.R_mo_37632_R1
