import Mathlib

/-!
# Local cyclicity after the correction in Schmidt--Wingberg, Theorem 15

https://mathoverflow.net/questions/411990
https://arxiv.org/abs/math/9809211

Take the rank-two first Frattini quotient at `p = 2`, with `k = K = N_v^n = Q`.
In this specialization `Gal(K/k)` is trivial, `S` consists of all places,
corestriction is the identity, and continuous characters are precisely the
first cohomology classes with the indicated trivial action.
-/

namespace OMA.S_mo_411990

open scoped Padic

abbrev C₂ := Multiplicative (ZMod 2)
abbrev E := C₂ × C₂

abbrev AG (F : Type) [Field F] := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F

/-- With the trivial action, the continuous cocycle condition is the character
condition, there are no nonzero coboundaries, and continuity is openness of the kernel. -/
abbrev H1 (F : Type) [Field F] :=
  {f : AG F →* E // IsOpen (f.ker : Set (AG F))}

/-- The restriction of absolute Galois groups induced by the embedding of the base fields. -/
noncomputable def restrictGal {F L : Type} [Field F] [Field L] (i : F →+* L) :
    AG L →* AG F :=
  letI : Algebra F L := i.toAlgebra
  let j : AlgebraicClosure F →ₐ[F] AlgebraicClosure L := IsAlgClosed.lift
  letI : Algebra (AlgebraicClosure F) (AlgebraicClosure L) := j.toAlgebra
  (AlgEquiv.restrictNormalHom _).comp (AlgEquiv.restrictScalarsHom F)

open IntermediateField in
/-- The same restriction with its Krull-topology continuity proof. -/
noncomputable def restrictGalContinuous {F L : Type} [Field F] [Field L] (i : F →+* L) :
    AG L →ₜ* AG F := by
  refine ⟨restrictGal i, ?_⟩
  classical
  let _ : Algebra F L := i.toAlgebra
  let j : AlgebraicClosure F →ₐ[F] AlgebraicClosure L := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure F) (AlgebraicClosure L) := j.toAlgebra
  let f := IsScalarTower.toAlgHom F (AlgebraicClosure F) (AlgebraicClosure L)
  apply continuous_of_continuousAt_one (restrictGal i)
  rw [ContinuousAt, map_one]
  refine ((galGroupBasis L (AlgebraicClosure L)).nhds_one_hasBasis.tendsto_iff
    (galGroupBasis F (AlgebraicClosure F)).nhds_one_hasBasis).mpr ?_
  rintro _ ⟨_, ⟨B, hB, rfl⟩, rfl⟩
  refine ⟨_, ⟨_, ⟨adjoin L (B.map f), ?_, rfl⟩, rfl⟩, fun σ hσ x => ?_⟩
  · suffices Algebra.EssFiniteType L (adjoin L (B.map f : Set (AlgebraicClosure L))) by
      apply Algebra.finite_of_essFiniteType_of_isAlgebraic
    let _ : FiniteDimensional F B := hB
    have hgen : Algebra.EssFiniteType F B := inferInstance
    rw [essFiniteType_iff] at hgen ⊢
    obtain ⟨s, rfl⟩ := hgen
    use s.image f
    rw [adjoin_map, adjoin_adjoin_right, Finset.coe_image]
  · exact f.injective <| ((σ.restrictScalars F).restrictNormal_commutes
      (AlgebraicClosure F) x).trans <| hσ ⟨f x, subset_adjoin _ _ ⟨_, x.property, rfl⟩⟩

/-- A place of the rational field, including its unique real place. -/
inductive Place where
  | finite (q : ℕ) (prime : Fact q.Prime)
  | real

abbrev Place.localField : Place → Type
  | .finite q h => @Padic q h
  | .real => ℝ

noncomputable instance (v : Place) : Field v.localField :=
  match v with
  | .finite q h => @instFieldPadic q h
  | .real => inferInstanceAs (Field ℝ)

noncomputable def Place.embedding (v : Place) : ℚ →+* v.localField := by
  cases v with
  | finite q h =>
    letI := h
    exact Rat.castHom ℚ_[q]
  | real => exact Rat.castHom ℝ

noncomputable def localization (v : Place) (x : AG ℚ →* E) : AG v.localField →* E :=
  x.comp (restrictGal v.embedding)

/-- Cyclicity means splitting by a finite cyclic Galois extension of the local field. -/
def Cyclic (F : Type) [Field F] (f : AG F →* E) : Prop :=
  ∃ L : IntermediateField F (AlgebraicClosure F),
    FiniteDimensional F L ∧ IsGalois F L ∧ IsCyclic (L ≃ₐ[F] L) ∧
      L.fixingSubgroup ≤ f.ker

/-- A local inertia condition stated on the integral closure and residue prime. -/
def LocalUnramified (q : ℕ) [Fact q.Prime] (f : AG ℚ_[q] →* E) : Prop :=
  ∀ P : Ideal (integralClosure ℤ_[q] (AlgebraicClosure ℚ_[q])),
    P.IsPrime → P.comap (algebraMap ℤ_[q] _) = IsLocalRing.maximalIdeal ℤ_[q] →
    ∀ σ : AG ℚ_[q],
      (∀ z : integralClosure ℤ_[q] (AlgebraicClosure ℚ_[q]),
        ∃ w ∈ P, (w : AlgebraicClosure ℚ_[q]) = σ (z : AlgebraicClosure ℚ_[q]) - z) →
      f σ = 1

def Place.unramified (v : Place) (f : AG v.localField →* E) : Prop :=
  match v with
  | .finite q h => @LocalUnramified q h f
  | .real => f = 1

def ramification (φ : H1 ℚ) : Set Place :=
  {v | ¬ v.unramified (localization v φ.1)}

def badPlaces : Set Place := {Place.real, Place.finite 2 ⟨by decide⟩}

def exceptional (φ : H1 ℚ) (T₀ : Set Place) : Set Place :=
  ramification φ ∪ badPlaces ∪ T₀

/-- The Step 3 lift, the auxiliary decomposition primes, and the Step 4
correction arising from the conclusion of Theorem 13 in the rational case. -/
structure Admissible (φ x y : H1 ℚ) (T₀ : Set Place) : Prop where
  proper : Function.Surjective φ.1
  split_bad : ∀ v ∈ badPlaces, localization v φ.1 = 1
  auxiliary : T₀ ⊆ (ramification φ ∪ badPlaces)ᶜ
  auxiliary_generate :
    Subgroup.closure (⋃ v ∈ T₀, Set.range (localization v φ.1)) = ⊤
  finite_exceptional : (exceptional φ T₀).Finite
  vanishes : ∀ v ∈ badPlaces ∪ T₀, localization v x.1 = 1
  unramified_data : ∀ v ∈ exceptional φ T₀, v.unramified (localization v y.1)
  matches_corestriction : ∀ v ∈ exceptional φ T₀, localization v x.1 = localization v y.1
  corrects_old_ramification : ∀ v ∈ ramification φ \ badPlaces,
    Cyclic v.localField (localization v φ.1 * localization v x.1)
  cyclic_correction : ∀ v ∉ exceptional φ T₀, Cyclic v.localField (localization v x.1)

theorem main :
    ∀ (φ x y : H1 ℚ) (T₀ : Set Place), Admissible φ x y T₀ →
      ∀ v ∉ exceptional φ T₀,
        Cyclic v.localField (localization v φ.1 * localization v x.1) := by
  sorry

end OMA.S_mo_411990
