import OMAReductions.R_wp_is_every_finitely_presented_periodic_group_finite_R1

/-!
# Virtually Solvable Reduction for Periodic Finitely Presented Groups

Reduces `OMA.R_wp_is_every_finitely_presented_periodic_group_finite_R1.H2` (every periodic group
`⟨Fin n ∣ R⟩` with `2 ≤ n` and a nonempty finite relator set `R` is finite) to a virtual
solvability statement.

* `H1` (**finite generation + torsion + virtual solvability ⇒ finite**): a finitely generated
  periodic group with a solvable subgroup of finite index is finite. This is the classical
  argument by induction on derived length: the abelianization of a finitely generated periodic
  group is a finitely generated abelian torsion group, hence finite, so the commutator subgroup
  has finite index, is again finitely generated (Schreier) and periodic, and has smaller derived
  length; finally a finite-index subgroup of a finitely generated group is finitely generated.
* `H2` (**virtual solvability**): every periodic group `⟨Fin n ∣ R⟩` with `2 ≤ n` and `R`
  nonempty has a solvable subgroup of finite index.

The main theorem verifies that `⟨Fin n ∣ R⟩` is finitely generated (as a quotient of the free
group on `Fin n`) and combines `H1` and `H2`. Conversely `H2` follows from the target (a finite
group has the trivial subgroup, which is solvable, of finite index), so `H2` is equivalent to
the open leaf `R1.H2`: the question becomes whether the group-theoretic obstruction to finiteness
of a finitely presented periodic group can be a non-virtually-solvable one.
-/

namespace OMA.R_wp_is_every_finitely_presented_periodic_group_finite_R1_H2_R1

/-- A finitely generated periodic group with a solvable subgroup of finite index is finite. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G], Group.FG G → IsMulTorsion G →
    (∃ N : Subgroup G, N.FiniteIndex ∧ Group.IsSolvable N) → Finite G

/-- Every periodic group `⟨Fin n ∣ R⟩` with `2 ≤ n`, `R` finite and nonempty, is virtually
solvable. -/
def H2 : Prop :=
  ∀ (n : ℕ) (R : Finset (FreeGroup (Fin n))), 2 ≤ n → R.Nonempty →
    IsMulTorsion (PresentedGroup (R : Set (FreeGroup (Fin n)))) →
    ∃ N : Subgroup (PresentedGroup (R : Set (FreeGroup (Fin n)))),
      N.FiniteIndex ∧ Group.IsSolvable N

theorem main : H1 → H2 →
    OMA.R_wp_is_every_finitely_presented_periodic_group_finite_R1.H2 := by
  intro h1 h2 n R hn hR htor
  have hfg : Group.FG (PresentedGroup (R : Set (FreeGroup (Fin n)))) :=
    Group.fg_of_surjective (f := PresentedGroup.mk (R : Set (FreeGroup (Fin n))))
      QuotientGroup.mk_surjective
  exact h1 _ hfg htor (h2 n R hn hR htor)

end OMA.R_wp_is_every_finitely_presented_periodic_group_finite_R1_H2_R1
