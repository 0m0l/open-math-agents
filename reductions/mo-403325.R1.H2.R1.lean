import OMAReductions.R_mo_403325_R1

-- Reduction mo-403325.R1.H2.R1 of step mo-403325.R1.H2
-- Credit: @qixingyiguan
/-!
The local splitting in H1 need not be complemented in X. Apply the
Argyros argument from the parent reduction inside U to identify U with
a homogeneous factor W. Only such a factor needs the projection in H2.
Primeness of X then gives the missing isomorphism W ≃ X.
-/
namespace OMA.R_mo_403325_R1_H2_R1

open OMA.S_mo_403325 Topology TopologicalSpace

/-- Exclude hereditary indecomposability: split some closed subspace. -/
def H1 : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (X : Type) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] [SeparableSpace X], ¬ FiniteDimensional 𝕜 X →
    IsHereditarilyPrime 𝕜 X →
    ∃ U V W : Submodule 𝕜 X, IsClosed (U : Set X) ∧ IsClosed (V : Set X) ∧
      IsClosed (W : Set X) ∧ ¬ FiniteDimensional 𝕜 V ∧ ¬ FiniteDimensional 𝕜 W ∧
      Nonempty (U ≃L[𝕜] (V × W))

/-- Complementability restricted to homogeneous subspaces. -/
def H2 : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (X : Type) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] [SeparableSpace X], ¬ FiniteDimensional 𝕜 X →
    IsHereditarilyPrime 𝕜 X →
    ∀ W : Submodule 𝕜 X, IsClosed (W : Set X) → ¬ FiniteDimensional 𝕜 W →
      (∀ Z : Submodule 𝕜 W, IsClosed (Z : Set W) → ¬ FiniteDimensional 𝕜 Z →
        Nonempty (Z ≃L[𝕜] W)) → W.ClosedComplemented

theorem main : H1 → H2 → OMA.R_mo_403325_R1.H2 := by
  intro split project 𝕜 _ X _ _ _ _ nx hp
  obtain ⟨U,V,W,cu,cv,cw,nv,nw,⟨e⟩⟩ := split 𝕜 X nx hp
  have : CompleteSpace U := cu.completeSpace_coe
  have : CompleteSpace V := cv.completeSpace_coe
  have : CompleteSpace W := cw.completeSpace_coe
  have hu := OMA.R_mo_403325_R1.inherited hp U cu
  obtain ⟨⟨uw⟩,hom⟩ := OMA.R_mo_403325_R1.argyros hu e nv nw
  have comp := project 𝕜 X nx hp W cw nw hom
  have prime := OMA.R_mo_403325_R1.prime_embedded hp
    (ContinuousLinearMap.id 𝕜 X) IsClosedEmbedding.id nx
  obtain ⟨wx⟩ := prime W comp nw
  exact ⟨V,W,cv,cw,nv,nw,⟨(wx.symm.trans uw.symm).trans e⟩⟩

end OMA.R_mo_403325_R1_H2_R1
