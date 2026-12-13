import Mathlib

namespace OMA.S_mo_405507

open CategoryTheory AlgebraicTopology

/-- Complex projective space `ℙ(ℂ^ι)`, with homogeneous coordinates indexed by `ι`. -/
abbrev Proj (ι : Type) := Projectivization ℂ (ι → ℂ)

/-- The classical (analytic) topology on `ℙ(ℂ^ι)`: the quotient topology of `ℂ^ι ∖ {0}`. -/
noncomputable abbrev projTop (ι : Type) : TopologicalSpace (Proj ι) :=
  TopologicalSpace.coinduced
    (fun v : {v : ι → ℂ // v ≠ 0} => Projectivization.mk ℂ v.1 v.2) inferInstance

/-- Common zero locus in `ℙ(ℂ^ι)` of a set of (homogeneous) polynomials. -/
def zeroLocus {ι : Type} (S : Set (MvPolynomial ι ℂ)) : Set (Proj ι) :=
  {p | ∀ f ∈ S, MvPolynomial.eval p.rep f = 0}

/-- A set of homogeneous polynomials. -/
def IsHomogSet {ι : Type} (S : Set (MvPolynomial ι ℂ)) : Prop :=
  ∀ f ∈ S, ∃ d : ℕ, f.IsHomogeneous d

/-- A complex projective variety (reduced, possibly reducible): a Zariski-closed subset of
`ℙ(ℂ^ι)`, i.e. the common zero locus of a set of homogeneous polynomials. -/
def IsProjVariety {ι : Type} (V : Set (Proj ι)) : Prop :=
  ∃ S : Set (MvPolynomial ι ℂ), IsHomogSet S ∧ V = zeroLocus S

/-- A regular (algebraic) map `f : A → B` between subsets of projective spaces: every point of
`A` has a Zariski-open neighbourhood on which `f` is given by homogeneous polynomials of one
common degree without common zero there. -/
def IsRegular {ι κ : Type} (A : Set (Proj ι)) (B : Set (Proj κ)) (f : A → B) : Prop :=
  ∀ a : A, ∃ (T : Set (MvPolynomial ι ℂ)) (d : ℕ) (g : κ → MvPolynomial ι ℂ),
    IsHomogSet T ∧ (a : Proj ι) ∉ zeroLocus T ∧ (∀ k, (g k).IsHomogeneous d) ∧
    ∀ x : A, (x : Proj ι) ∉ zeroLocus T →
      ∃ h : (fun k => MvPolynomial.eval (x : Proj ι).rep (g k)) ≠ 0,
        ((f x : B) : Proj κ) = Projectivization.mk ℂ _ h

/-- The Segre embedding `ℙ(ℂ^ι) × ℙ(ℂ^κ) → ℙ(ℂ^(ι × κ))`. -/
noncomputable def segre {ι κ : Type} (p : Proj ι) (q : Proj κ) : Proj (ι × κ) :=
  Projectivization.mk ℂ (fun ik => p.rep ik.1 * q.rep ik.2) (by
    intro h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp p.rep_nonzero
    obtain ⟨k, hk⟩ := Function.ne_iff.mp q.rep_nonzero
    exact mul_ne_zero hi hk (congrFun h (i, k)))

/-- The product `A × B`, realised inside `ℙ(ℂ^(ι × κ))` through the Segre embedding. -/
def segreProd {ι κ : Type} (A : Set (Proj ι)) (B : Set (Proj κ)) : Set (Proj (ι × κ)) :=
  {z | ∃ a ∈ A, ∃ b ∈ B, z = segre a b}

/-- The preimage `π⁻¹(U) ⊆ X` of `U` under `π : X → Y`, as a subset of the ambient space. -/
def preimageIn {ι κ : Type} (X : Set (Proj ι)) (Y : Set (Proj κ)) (π : X → Y)
    (U : Set (Proj κ)) : Set (Proj ι) :=
  {p | ∃ h : p ∈ X, ((π ⟨p, h⟩ : Y) : Proj κ) ∈ U}

/-- `F ↪ X → Y` is a fibration with fibre `F`, locally trivial for the Zariski topology:
`π` is regular, and every point of `Y` has a Zariski-open neighbourhood `U` (in `Y`) such that
`π⁻¹(U) → U` is isomorphic over `U` to the projection `U × F → U`, through a regular map with
regular inverse. -/
def IsZariskiLocTriv {ι κ μ : Type} (X : Set (Proj ι)) (Y : Set (Proj κ)) (F : Set (Proj μ))
    (π : X → Y) : Prop :=
  IsRegular X Y π ∧
  ∀ y : Y, ∃ T : Set (MvPolynomial κ ℂ), IsHomogSet T ∧ (y : Proj κ) ∉ zeroLocus T ∧
    ∃ (Φ : preimageIn X Y π (zeroLocus T)ᶜ → segreProd (Y ∩ (zeroLocus T)ᶜ) F)
      (Ψ : segreProd (Y ∩ (zeroLocus T)ᶜ) F → preimageIn X Y π (zeroLocus T)ᶜ),
      Function.LeftInverse Ψ Φ ∧ Function.RightInverse Ψ Φ ∧
      IsRegular _ _ Φ ∧ IsRegular _ _ Ψ ∧
      ∀ x : preimageIn X Y π (zeroLocus T)ᶜ, ∃ f ∈ F,
        ((Φ x : Proj (κ × μ))) = segre ((π ⟨x.1, x.2.1⟩ : Y) : Proj κ) f

/-- The underlying topological space of `V ⊆ ℙ(ℂ^ι)` in the classical topology. -/
noncomputable def space {ι : Type} (V : Set (Proj ι)) : TopCat :=
  @TopCat.of V (TopologicalSpace.induced Subtype.val (projTop ι))

/-- `dim_ℚ H_k(V)` for a projective variety `V`.  Such a `V` is compact in the classical
topology, and for compact spaces Borel–Moore homology is ordinary (rational singular)
homology. -/
noncomputable def bmBetti {ι : Type} (V : Set (Proj ι)) (k : ℕ) : ℕ :=
  Module.finrank ℚ
    (((singularHomologyFunctor (ModuleCat ℚ) k).obj (ModuleCat.of ℚ ℚ)).obj (space V))

/-- The Poincaré series `P(V) = ∑_k dim H_k(V) q^k`. -/
noncomputable def poincare {ι : Type} (V : Set (Proj ι)) : PowerSeries ℕ :=
  PowerSeries.mk (bmBetti V)

/-- The answer is **no**: `P(X) = P(Y) · P(F)` fails for some Zariski-locally trivial fibration
`F ↪ X → Y` of complex (here even projective) varieties. -/
theorem main :
    ¬ ∀ (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ]
      (X : Set (Proj ι)) (Y : Set (Proj κ)) (F : Set (Proj μ)) (π : X → Y),
      IsProjVariety X → IsProjVariety Y → IsProjVariety F →
      IsZariskiLocTriv X Y F π → poincare X = poincare Y * poincare F := by
  sorry

end OMA.S_mo_405507
