import Mathlib

namespace OMA.S_mo_73352

universe u v w

def smulLinear {k : Type u} {G : Type v} {A : Type w}
    [Field k] [CommRing A] [Algebra k A]
    [Group G] [MulSemiringAction G A] [SMulCommClass G k A]
    {m : ℕ} (U : Submodule k (Fin m → A))
    (hU : ∀ (g : G) (u : Fin m → A), u ∈ U → (fun i => g • u i) ∈ U) (g : G) :
    U →ₗ[k] U where
  toFun u := ⟨fun i => g • u.1 i, hU g u.1 u.2⟩
  map_add' u v := by
    ext i
    exact smul_add g (u.1 i) (v.1 i)
  map_smul' c u := by
    ext i
    exact smul_comm g c (u.1 i)

noncomputable def symAction {k : Type u} {G : Type v} {A : Type w}
    [Field k] [CommRing A] [Algebra k A]
    [Group G] [MulSemiringAction G A] [SMulCommClass G k A]
    {m : ℕ} (U : Submodule k (Fin m → A))
    (hU : ∀ (g : G) (u : Fin m → A), u ∈ U → (fun i => g • u i) ∈ U) (g : G) :
    SymmetricAlgebra k U →ₐ[k] SymmetricAlgebra k U :=
  SymmetricAlgebra.lift ((SymmetricAlgebra.ι k U).comp (smulLinear U hU g))

def IsLocallyFiniteAction (k : Type u) (G : Type v) (A : Type w)
    [Field k] [CommRing A] [Algebra k A]
    [Group G] [MulSemiringAction G A] [SMulCommClass G k A] : Prop :=
  ∀ a : A, ∃ W : Submodule k A, Module.Finite k W ∧
    (∀ (g : G) (w : A), w ∈ W → g • w ∈ W) ∧ a ∈ W

def IsGeometricallyReductiveOn (k : Type u) (G : Type v) (A : Type w)
    [Field k] [CommRing A] [Algebra k A]
    [Group G] [MulSemiringAction G A] [SMulCommClass G k A] : Prop :=
  ∀ (m : ℕ) (U : Submodule k (Fin m → A))
    (hU : ∀ (g : G) (u : Fin m → A), u ∈ U → (fun i => g • u i) ∈ U),
    Module.Finite k U →
    ∀ (f : U →ₗ[k] k),
      (∀ (g : G) (u : U), f (smulLinear U hU g u) = f u) →
      f ≠ 0 →
      ∃ (d : ℕ) (F : SymmetricAlgebra k U),
        1 ≤ d ∧
        F ∈ (LinearMap.range (SymmetricAlgebra.ι k U)) ^ d ∧
        (∀ g : G, symAction U hU g F = F) ∧
        SymmetricAlgebra.lift f F ≠ 0

theorem main :
    ∀ {k : Type u} {G : Type v} {A : Type w}
      [Field k] [CommRing A] [Algebra k A]
      [Group G] [MulSemiringAction G A] [SMulCommClass G k A],
      IsLocallyFiniteAction k G A →
      IsGeometricallyReductiveOn k G A →
      Function.Surjective
        (PrimeSpectrum.comap (FixedPoints.subalgebra k A G).val.toRingHom) := by
  sorry

end OMA.S_mo_73352
