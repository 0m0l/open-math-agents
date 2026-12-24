import OMAStatements.S_mo_317644

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_317644_R1

open CategoryTheory OMA.S_mo_317644

/-!
For the representation-finite branch, take the direct sum `M` of the finite list
of indecomposable representatives. Finite-dimensionality gives a decomposition
of each finite module into indecomposables by induction on dimension, so each
finite module is a direct summand of a finite power of `M`. The split inclusions
and projections give the cogenerator and generator conditions, respectively.

Put `E = End_B(M)`. A finite free presentation of a finite left `E`-module
has its first map induced by precomposition with a map of finite powers of `M`:
`Hom_B(-, M)` on those powers is contravariantly fully faithful and takes them
to finite free left `E`-modules. If `C` is the cokernel of that map of powers,
`Hom_B(C, M)` is the kernel of the presentation map. It is projective over `E`
because `C` is a summand of a finite power of `M`. This gives projective
dimension at most two. To pass to all modules, apply dimension shifting to
an injective resolution of any left `E`-module `N`. The second cosyzygy is
injective by Baer's criterion, since `Ext³_E(E/I, N)` vanishes for every left
ideal `I` by the finite-module bound. Thus every `N` has injective dimension at
most two, which gives the claimed projective dimension bound on all modules.
-/
def H1 : Prop :=
  ∀ (k : Type) [Field k] (B : Type) [Ring B] [Algebra k B] [FiniteDimensional k B],
    letI := IsNoetherianRing.of_finite k B
    FiniteRepresentationType B →
      ∃ M : FGModuleCat.{0} B, GeneratorCogenerator M ∧
        ∀ Y : ModuleCat.{0} (Module.End B M), HasProjectiveDimensionLE Y 2

/-- The representation-infinite branch retains the derived equivalence assumption. -/
def H2 : Prop :=
  ∀ (k : Type) [Field k] (A B : Type) [Ring A] [Ring B]
    [Algebra k A] [Algebra k B] [FiniteDimensional k A] [FiniteDimensional k B],
    letI := IsNoetherianRing.of_finite k A
    letI := IsNoetherianRing.of_finite k B
    FiniteRepresentationType A → DerivedEquivalent A B →
      ¬ FiniteRepresentationType B → RepresentationDimensionLEThree B

theorem main : H1 → H2 → type_of% @OMA.S_mo_317644.main := by
  classical
  intro h₁ h₂ k hk A B rA rB aA aB fdA fdB
  letI := IsNoetherianRing.of_finite k A
  letI := IsNoetherianRing.of_finite k B
  change FiniteRepresentationType A → DerivedEquivalent A B → RepresentationDimensionLEThree B
  intro hA hAB
  by_cases hB : FiniteRepresentationType B
  · obtain ⟨M, hG, hM⟩ := h₁ k B hB
    refine ⟨M, hG, ?_⟩
    intro Y
    letI : HasProjectiveDimensionLT Y 3 := hM Y
    exact inferInstanceAs (HasProjectiveDimensionLT Y (Nat.succ 3))
  · exact h₂ k A B hA hAB hB

end OMA.R_mo_317644_R1
