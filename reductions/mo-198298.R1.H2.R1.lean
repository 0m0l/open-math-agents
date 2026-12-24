import OMAReductions.R_mo_198298_R1

/-!
# Bergman's problem with arbitrary support: a necessary cancellation condition

Call a labelling of a finite support by integers admissible if left and
right multiplication translate all its labels by a common amount. It
need not be a homomorphism on the group. Polynomial matrix interpolation,
as in our binomial proof, supplies a nonconstant such labelling on every
nonsingleton support in a free group.

For any admissible labelling, collect the coefficients with the same label
into a Laurent polynomial. A certificate for the improper two-sided ideal
forces this polynomial to divide a monomial. Thus exactly one fibre has
nonzero total coefficient. In particular any counterexample has a proper
nonempty vanishing subsum, even when all its words agree in abelianization.
-/

namespace OMA.R_mo_198298_R1_H2_R1

/-- Some admissible labelling separates at least two words. -/
def H1 : Prop :=
  ∀ (α : Type) (S : Finset (FreeGroup α)), 2 ≤ S.card →
    ∃ H : FreeGroup α → ℤ, (∃ g ∈ S, ∃ h ∈ S, H g ≠ H h) ∧
      ∀ a b, ∃ t : ℤ, ∀ u ∈ S, H (a*u*b) = H u + t

/-- Projection of a certificate in the group algebra of an arbitrary group. -/
def H2 : Prop :=
  ∀ (K G : Type) [Field K] [Group G] (x : MonoidAlgebra K G)
    (n : ℕ) (y z : Fin n → MonoidAlgebra K G), ∑ i, y i * x * z i = 1 →
    ∀ H : G → ℤ, (∀ a b, ∃ t : ℤ, ∀ u ∈ x.coeff.support, H (a*u*b) = H u + t) →
    ∃! j : ℤ, (∑ u ∈ x.coeff.support.filter (fun u => H u = j), x.coeff u) ≠ 0

/-- Remaining case. All admissible projections collapse to one nonzero term. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [Finite K] (α : Type) (x : MonoidAlgebra K (FreeGroup α)),
    3 ≤ x.coeff.support.card →
    (∃ T : Finset (FreeGroup α), T ⊂ x.coeff.support ∧ T.Nonempty ∧
      (∑ u ∈ T, x.coeff u) = 0) →
    (∀ H : FreeGroup α → ℤ,
      (∀ a b, ∃ t : ℤ, ∀ u ∈ x.coeff.support, H (a*u*b) = H u + t) →
      ∃! j : ℤ, (∑ u ∈ x.coeff.support.filter (fun u => H u = j), x.coeff u) ≠ 0) →
    ∀ (n : ℕ) (y z : Fin n → MonoidAlgebra K (FreeGroup α)), ∑ i, y i * x * z i ≠ 1

theorem main : H1 → H2 → H3 → OMA.R_mo_198298_R1.H2 := by
  intro separate project rest K _ _ α x size n y z eq
  have every := project K _ x n y z eq
  obtain ⟨H,⟨g,hg,h,hh,ne⟩,shift⟩ := separate α x.coeff.support (by omega)
  obtain ⟨j,_,uniq⟩ := every H shift
  have pick : ∃ a ∈ x.coeff.support, ∃ b ∈ x.coeff.support, H a ≠ j ∧ H a ≠ H b := by
    by_cases e : H g = j
    · exact ⟨h,hh,g,hg,by rw [← e]; exact ne.symm,ne.symm⟩
    · exact ⟨g,hg,h,hh,e,ne⟩
  obtain ⟨a,ha,b,hb,aj,ab⟩ := pick
  refine rest K α x size ⟨x.coeff.support.filter (fun u => H u = H a),
    ⟨Finset.filter_subset _ _, ?_⟩, ⟨a,Finset.mem_filter.mpr ⟨ha,rfl⟩⟩, ?_⟩ every n y z eq
  · intro sub
    exact ab (Finset.mem_filter.mp (sub hb)).2.symm
  · by_contra hn
    exact aj (uniq (H a) hn)

end OMA.R_mo_198298_R1_H2_R1
