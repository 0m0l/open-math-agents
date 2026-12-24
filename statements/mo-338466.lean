import Mathlib

/-!
# Is this subset of a rigid space an admissible open?

Source: https://mathoverflow.net/questions/338466

Let `K` be a `p`-adic field (a finite extension of `ℚ_[p]`) and let
`X = Max K⟨T₁, T₂⟩` be the 2-dimensional closed unit ball over `K`.
Consider `U = { |T₁| < 1 }` and `V = { |T₂| = 1 }`.

We formalize the Bosch-Güntzer-Remmert strong `G`-topology on affinoid
spaces (BGR 6.1.1/1, 7.2.2/2, 9.1.4/2) and state the answers to both
questions of MO 338466:
1. `U ∪ V` is an admissible open subset of `X` for the strong `G`-topology.
2. `{U, V}` is not an admissible covering of `U ∪ V`.
-/

namespace OMA.S_mo_338466

/-- The `n`-variable Tate algebra `K⟨X₁, ..., Xₙ⟩` of restricted power series
with coefficients tending to `0` under the cofinite filter. -/
def TateAlgebra (K : Type) [NormedField K] [IsUltrametricDist K] (n : ℕ) :
    Subalgebra K (MvPowerSeries (Fin n) K) where
  __ := MvPowerSeries.IsRestricted.subring (R := K) (σ := Fin n) (fun _ => (1 : ℝ))
  algebraMap_mem' := MvPowerSeries.isRestricted_C (fun _ : Fin n => (1 : ℝ))

/-- The `i`-th coordinate variable `Tᵢ` in `K⟨T₁, ..., Tₙ⟩`. -/
noncomputable def tateVar (K : Type) [NormedField K] [IsUltrametricDist K] (n : ℕ) (i : Fin n) :
    TateAlgebra K n :=
  ⟨MvPowerSeries.X i, MvPowerSeries.isRestricted_monomial _ _ _⟩

/-- A `K`-algebra `B` is `K`-affinoid if it is a quotient of some Tate algebra
`K⟨X₁, ..., Xₙ⟩` (BGR 6.1.1/1). -/
def IsAffinoidAlgebra (K : Type) [NormedField K] [IsUltrametricDist K]
    (B : Type) [CommRing B] [Algebra K B] : Prop :=
  ∃ (n : ℕ) (π : TateAlgebra K n →ₐ[K] B), Function.Surjective π

/-- The maximal spectrum `Max A` of a commutative ring `A`. -/
abbrev MaxSpec (A : Type) [CommRing A] : Type :=
  { m : Ideal A // m.IsMaximal }

/-- The absolute value `|f(m)|` of `f ∈ A` at a maximal ideal `m ∈ Max A`,
given by the unique extension of the norm on `K` (`spectralNorm`) to the
residue field `A ⧸ m`. -/
noncomputable def evalNorm (K : Type) [NormedField K]
    (A : Type) [CommRing A] [Algebra K A] (m : MaxSpec A) (f : A) : ℝ :=
  letI : m.val.IsMaximal := m.property
  letI : Field (A ⧸ m.val) := Ideal.Quotient.field m.val
  spectralNorm K (A ⧸ m.val) (Ideal.Quotient.mk m.val f)

/-- Preimage of a subset `S ⊆ Max A` under the map `Max B → Max A` induced by
a `K`-algebra homomorphism `ψ : A →ₐ[K] B`. -/
def comapPreimage {K A B : Type} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (ψ : A →ₐ[K] B) (S : Set (MaxSpec A)) :
    Set (MaxSpec B) :=
  { m : MaxSpec B | ∃ n ∈ S, Ideal.comap ψ m.val = n.val }

/-- A subset `W ⊆ Max A` is an affinoid subdomain if the functor of affinoid
morphisms `Max B → Max A` factoring through `W` is represented by an affinoid
morphism `Max A' → Max A` (BGR 7.2.2/2). -/
def IsAffinoidSubdomain (K : Type) [NormedField K] [IsUltrametricDist K]
    (A : Type) [CommRing A] [Algebra K A] (W : Set (MaxSpec A)) : Prop :=
  ∃ (A' : Type) (_ : CommRing A') (_ : Algebra K A') (_ : IsAffinoidAlgebra K A')
    (ι : A →ₐ[K] A'),
    comapPreimage ι W = Set.univ ∧
    ∀ (B : Type) [CommRing B] [Algebra K B], IsAffinoidAlgebra K B →
      ∀ (ψ : A →ₐ[K] B), comapPreimage ψ W = Set.univ →
        ∃! (φ : A' →ₐ[K] B), φ.comp ι = ψ

/-- A covering `𝒰` of `Max B` admits a finite refinement by affinoid subdomains
of `Max B`. -/
def HasFiniteAffinoidRefinement (K : Type) [NormedField K] [IsUltrametricDist K]
    (B : Type) [CommRing B] [Algebra K B] (𝒰 : Set (Set (MaxSpec B))) : Prop :=
  ∃ 𝒲 : Set (Set (MaxSpec B)),
    𝒲.Finite ∧
    (∀ W ∈ 𝒲, IsAffinoidSubdomain K B W) ∧
    ⋃₀ 𝒲 = Set.univ ∧
    ∀ W ∈ 𝒲, ∃ U ∈ 𝒰, W ⊆ U

/-- A subset `W ⊆ Max A` is admissible open in the strong `G`-topology if it
has a covering by affinoid subdomains whose pullback along every affinoid
morphism `Max B → Max A` into `W` admits a finite refinement by affinoid
subdomains of `Max B` (BGR 9.1.4/2). -/
def IsAdmissibleOpen (K : Type) [NormedField K] [IsUltrametricDist K]
    (A : Type) [CommRing A] [Algebra K A] (W : Set (MaxSpec A)) : Prop :=
  ∃ 𝒰 : Set (Set (MaxSpec A)),
    (∀ U ∈ 𝒰, IsAffinoidSubdomain K A U) ∧
    ⋃₀ 𝒰 = W ∧
    ∀ (B : Type) [CommRing B] [Algebra K B], IsAffinoidAlgebra K B →
      ∀ (ψ : A →ₐ[K] B), comapPreimage ψ W = Set.univ →
        HasFiniteAffinoidRefinement K B ((comapPreimage ψ) '' 𝒰)

/-- A covering `𝒱` of an admissible open `W ⊆ Max A` by admissible opens is
admissible in the strong `G`-topology if its pullback along every affinoid
morphism `Max B → Max A` into `W` admits a finite refinement by affinoid
subdomains of `Max B` (BGR 9.1.4/2). -/
def IsAdmissibleCovering (K : Type) [NormedField K] [IsUltrametricDist K]
    (A : Type) [CommRing A] [Algebra K A] (W : Set (MaxSpec A))
    (𝒱 : Set (Set (MaxSpec A))) : Prop :=
  IsAdmissibleOpen K A W ∧
  (∀ V ∈ 𝒱, IsAdmissibleOpen K A V) ∧
  ⋃₀ 𝒱 = W ∧
  ∀ (B : Type) [CommRing B] [Algebra K B], IsAffinoidAlgebra K B →
    ∀ (ψ : A →ₐ[K] B), comapPreimage ψ W = Set.univ →
      HasFiniteAffinoidRefinement K B ((comapPreimage ψ) '' 𝒱)

/-- The open subset `U = { |T₁| < 1 }` of `Max K⟨T₁, T₂⟩`. -/
def setU (K : Type) [NormedField K] [IsUltrametricDist K] :
    Set (MaxSpec (TateAlgebra K 2)) :=
  { m | evalNorm K (TateAlgebra K 2) m (tateVar K 2 0) < 1 }

/-- The open subset `V = { |T₂| = 1 }` of `Max K⟨T₁, T₂⟩`. -/
def setV (K : Type) [NormedField K] [IsUltrametricDist K] :
    Set (MaxSpec (TateAlgebra K 2)) :=
  { m | evalNorm K (TateAlgebra K 2) m (tateVar K 2 1) = 1 }

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type)
      [NontriviallyNormedField K] [IsUltrametricDist K]
      [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K],
      IsAdmissibleOpen K (TateAlgebra K 2) (setU K ∪ setV K) ∧
      ¬ IsAdmissibleCovering K (TateAlgebra K 2) (setU K ∪ setV K) {setU K, setV K} := by
  sorry

end OMA.S_mo_338466
