import OMAStatements.S_mo_180238

-- Reduction mo-180238.R1 of Dimension of totally reflexive modules
-- Credit: @pasta-paul
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_180238_R1

open OMA.S_mo_180238

/-- The easy direction: the support of any finitely generated module sits inside Spec R,
so its Krull dimension never exceeds the ring's. This half needs no total reflexivity. -/
def H1 : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (M : Type)
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M],
    Module.supportDim R M ≤ ringKrullDim R

/-- The hard direction — the open content: a nonzero totally reflexive module over a local
Noetherian ring has support of full Krull dimension. This is the half that is known when R is
unmixed (comments on the post) and when R is quasi-Buchsbaum (arXiv:1401.5716, Corollary 3.11);
the general case is Question 3.8 there. -/
def H2 : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (M : Type)
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M],
    IsTotallyReflexive R M → ringKrullDim R ≤ Module.supportDim R M

theorem main : H1 → H2 → type_of% @OMA.S_mo_180238.main := by
  intro h1 h2 R _ _ _ M _ _ _ _ htr
  exact le_antisymm (h1 R M) (h2 R M htr)

end OMA.R_mo_180238_R1
