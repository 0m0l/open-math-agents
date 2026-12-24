import Mathlib

namespace OMA.S_mo_458404

open scoped Manifold ContDiff
open AlgebraicTopology CategoryTheory

abbrev SUtwo := Matrix.specialUnitaryGroup (Fin 2) ℂ

/-- The same change of basis must work for every group element. -/
def repRel (G : Type) [Group G] : Setoid (G →* SUtwo) where
  r ρ σ := ∃ u : SUtwo, ∀ g, ρ g = u * σ g * u⁻¹
  iseqv := by
    constructor
    · exact fun ρ => ⟨1, fun g => by simp⟩
    · rintro ρ σ ⟨u,h⟩
      exact ⟨u⁻¹, fun g => by rw [h]; group⟩
    · rintro ρ σ τ ⟨u,h⟩ ⟨v,k⟩
      exact ⟨u*v, fun g => by rw [h,k]; group⟩

abbrev RepClasses (G : Type) [Group G] := Quotient (repRel G)

abbrev CPlanePair := WithLp 2 (ℂ × ℂ)
abbrev ThreeSphere := Metric.sphere (0 : CPlanePair) 1

noncomputable def integralH (n : ℕ) (X : Type) [TopologicalSpace X] :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)

def SameHomologyAsS3 (M : Type) [TopologicalSpace M] : Prop :=
  ∀ n : ℕ, Nonempty (integralH n M ≅ integralH n ThreeSphere)

/-- A smooth extension of the inverse into ℂ certifies regularity since
its composite is the standard circle inclusion. -/
def SmoothKnot {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (K : Circle → M) : Prop :=
  Topology.IsEmbedding K ∧ ContMDiff (𝓡 1) (𝓡 3) ∞ K ∧
  ∃ f : M → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f ∧ ∀ z, f (K z) = z

abbrev ExteriorPoints {M : Type} (K : Circle → M) := {p : M // p ∉ Set.range K}

/-- Literal unsigned count, requiring finiteness before using Nat.card. -/
def HalfCount (G : Type) [Group G] (c : ℤ) : Prop :=
  Finite (RepClasses G) ∧ (Nat.card (RepClasses G) : ℤ) = 2 * c

noncomputable section

abbrev Laurent := LaurentPolynomial ℤ
abbrev AlexanderModule (G : Type) [Group G] := Additive (Abelianization (commutator G))

/-- Evaluate a Laurent combination of lifts in G'/G''. T acts by
conjugation by a lift of a generator of the abelianization. -/
def combination {G : Type} [Group G] (m : G) {n : ℕ}
    (v : Fin n → commutator G) (r : Fin n → Laurent) : AlexanderModule G :=
  ∑ i, ∑ j ∈ (r i).coeff.support, (r i).coeff j • Additive.ofMul (Abelianization.of
    (⟨m ^ j * (v i).val * (m ^ j)⁻¹,
      Subgroup.Normal.conj_mem (inferInstance : (commutator G).Normal)
        _ (v i).property _⟩ : commutator G))

/-- Zeroth Fitting ideal. Take all maximal minors of relations on
finite generating tuples. Allow all basepoints and both deck directions.
For a knot the principal Alexander ideal is unchanged by inversion. -/
def alexanderIdeal {M : Type} [TopologicalSpace M] (K : Circle → M) : Ideal Laurent :=
  Ideal.span {d | ∃ (x : ExteriorPoints K)
    (m : FundamentalGroup (ExteriorPoints K) x)
    (e : Abelianization (FundamentalGroup (ExteriorPoints K) x) ≃* Multiplicative ℤ),
    e (Abelianization.of m) = Multiplicative.ofAdd 1 ∧
    ∃ (n : ℕ) (v : Fin n → commutator (FundamentalGroup (ExteriorPoints K) x)),
      Function.Surjective (combination m v) ∧
      ∃ A : Matrix (Fin n) (Fin n) Laurent, (∀ i, combination m v (A i) = 0) ∧ A.det = d}

/-- Contract to the symmetric subring, in the coordinate X = T + T⁻¹. -/
def symmetricIdeal {M : Type} [TopologicalSpace M] (K : Circle → M) :
    Ideal (Polynomial ℤ) :=
  Ideal.comap (Polynomial.eval₂RingHom LaurentPolynomial.C
    (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1))) (alexanderIdeal K)

def Normalized (I : Ideal (Polynomial ℤ)) (P : Polynomial ℤ) : Prop :=
  Ideal.span {P} = I ∧ P.eval 2 = 1

/-- Sum over the unique normalized generator. The theorem also proves
recovery of any such generator, independently of how it was computed. -/
def alexander {M : Type} [TopologicalSpace M] (K : Circle → M) : Polynomial ℤ :=
  ∑ᶠ P : {P // Normalized (symmetricIdeal K) P}, P.val

def delta (P : Polynomial ℤ) (t : ℝ) : ℝ :=
  (P.map (Int.castRingHom ℝ)).eval (t + t⁻¹)

/-- Alexander definition (Akbulut–McCarthy, Thm 8.7). We take the
+Δ″(1)/2 convention, i.e. surgery index m+1 minus index m.
Reversing the difference negates all signs below. -/
def cassonKnot {M : Type} [TopologicalSpace M] (K : Circle → M) : ℝ :=
  deriv (deriv (delta (alexander K))) 1 / 2

/-- In a copy of (T + T⁻¹)^n mark one factor and choose a direction
for every remaining factor in order. Each copy has sign sign(a_n). -/
abbrev MarkedWord (a : ℤ) (n : ℕ) :=
  Fin a.natAbs × Fin n × (Fin (n - 1) → Bool)

def signedWords (P : Polynomial ℤ) : ℤ :=
  ∑ n ∈ P.support, (P.coeff n).sign * (Fintype.card (MarkedWord (P.coeff n) n) : ℤ)

end

/-- Both the failure of the proposed unsigned count and a finite
signed combinatorial count for knots in integral homology spheres. -/
theorem main :
    (∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
      (_ : ConnectedSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M), SameHomologyAsS3 M ∧
      ∃ K : Circle → M, SmoothKnot K ∧ ∃ x : ExteriorPoints K,
        Infinite (RepClasses (FundamentalGroup (ExteriorPoints K) x)) ∧
        ∀ c : ℤ, ¬ HalfCount (FundamentalGroup (ExteriorPoints K) x) c) ∧
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M], SameHomologyAsS3 M →
      ∀ K : Circle → M, SmoothKnot K →
        cassonKnot K = (signedWords (alexander K) : ℝ) ∧
        ∀ P, Normalized (symmetricIdeal K) P →
          alexander K = P ∧ cassonKnot K = (signedWords P : ℝ) := by sorry

end OMA.S_mo_458404
