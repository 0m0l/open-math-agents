import Mathlib

/-!
# Singling out lower-dimensional components

Source: https://mathoverflow.net/questions/391194

Let `V ⊆ 𝔸ⁿ(ℂ)` be an algebraic set defined by polynomial equations of total degree `≤ D`
which is not pure-dimensional. Let `V⁻` be the union of the irreducible components of `V` of
less than top dimension, and let `d⁻` be their maximal dimension. The question asks whether
there always exists an algebraic set `W ⊆ 𝔸ⁿ(ℂ)` defined by equations of degree `≤ D` (or `≪ D`,
i.e., bounded by some function `degBound D` independent of `n` and `V`, encompassing both `≤ D`
and `≤ C * D`) such that `V⁻ ⊆ W ∩ V` and the top dimension of `W ∩ V` equals `d⁻`.
-/

namespace OMA.S_mo_391194

/-- The affine zero locus of a set of polynomials in `n` variables over `ℂ`. -/
def zeroLocus {n : ℕ} (S : Set (MvPolynomial (Fin n) ℂ)) : Set (Fin n → ℂ) :=
  {x | ∀ f ∈ S, MvPolynomial.eval x f = 0}

/-- The Zariski topology on `ℂ^n`, whose closed sets are affine zero loci. -/
noncomputable def zariskiTopology (n : ℕ) : TopologicalSpace (Fin n → ℂ) where
  IsOpen U := ∃ S : Set (MvPolynomial (Fin n) ℂ), Uᶜ = zeroLocus S
  isOpen_univ := ⟨{1}, by
    ext x
    simp [zeroLocus]⟩
  isOpen_inter U₁ U₂ h₁ h₂ := by
    rcases h₁ with ⟨S₁, hS₁⟩
    rcases h₂ with ⟨S₂, hS₂⟩
    refine ⟨{h | ∃ f ∈ S₁, ∃ g ∈ S₂, h = f * g}, ?_⟩
    ext x
    simp only [Set.compl_inter, Set.mem_union, hS₁, hS₂]
    constructor
    · rintro (hx | hx) h ⟨f, hf, g, hg, rfl⟩
      · simp [zeroLocus] at hx ⊢
        simp [hx f hf]
      · simp [zeroLocus] at hx ⊢
        simp [hx g hg]
    · intro hx
      by_cases hx₁ : x ∈ zeroLocus S₁
      · exact Or.inl hx₁
      · refine Or.inr fun g hg => ?_
        simp only [zeroLocus, Set.mem_ofPred_eq, not_forall] at hx₁
        rcases hx₁ with ⟨f, hf, hfx⟩
        have hfg := hx (f * g) ⟨f, hf, g, hg, rfl⟩
        rw [map_mul, mul_eq_zero] at hfg
        exact hfg.resolve_left hfx
  isOpen_sUnion 𝒰 h𝒰 := by
    choose S hS using h𝒰
    refine ⟨⋃ U : 𝒰, S U.1 U.2, ?_⟩
    ext x
    simp only [Set.compl_sUnion, Set.sInter_image, Set.mem_iInter, zeroLocus,
      Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists]
    constructor
    · intro hx f ⟨U, hU, hf⟩
      have hUc : x ∈ Uᶜ := hx U hU
      rw [hS U hU] at hUc
      exact hUc f hf
    · intro hx U hU
      rw [hS U hU]
      exact fun f hf => hx f ⟨U, hU, hf⟩

/-- The poset of nonempty Zariski-closed irreducible subsets of `V ⊆ ℂ^n`. -/
def IrredClosed {n : ℕ} (V : Set (Fin n → ℂ)) : Type :=
  {C : Set (Fin n → ℂ) //
    C ⊆ V ∧ @IsClosed _ (zariskiTopology n) C ∧ @IsIrreducible _ (zariskiTopology n) C}

noncomputable instance {n : ℕ} (V : Set (Fin n → ℂ)) : PartialOrder (IrredClosed V) :=
  Subtype.partialOrder _

/-- The Zariski dimension of an algebraic set `V ⊆ ℂ^n`, defined as the Krull dimension of its
poset of irreducible closed subsets. -/
noncomputable def closedDim {n : ℕ} (V : Set (Fin n → ℂ)) : WithBot ℕ∞ :=
  Order.krullDim (IrredClosed V)

/-- `C` is an irreducible component of `V` if it is a maximal irreducible Zariski-closed subset
contained in `V`. -/
def IsIrredComponent {n : ℕ} (V C : Set (Fin n → ℂ)) : Prop :=
  ∃ hC : C ⊆ V ∧ @IsClosed _ (zariskiTopology n) C ∧ @IsIrreducible _ (zariskiTopology n) C,
    IsMax (⟨C, hC⟩ : IrredClosed V)

/-- An algebraic set `V` is pure-dimensional if all of its irreducible components have the same
dimension. -/
def IsPureDimensional {n : ℕ} (V : Set (Fin n → ℂ)) : Prop :=
  ∀ C₁ C₂, IsIrredComponent V C₁ → IsIrredComponent V C₂ → closedDim C₁ = closedDim C₂

/-- The union `V⁻` of all irreducible components of `V` having strictly smaller dimension than
`V`. -/
def lowerUnion {n : ℕ} (V : Set (Fin n → ℂ)) : Set (Fin n → ℂ) :=
  ⋃₀ {C | IsIrredComponent V C ∧ closedDim C < closedDim V}

/-- The maximal dimension `d⁻` among irreducible components of `V` of less than top
dimension. -/
noncomputable def lowerMaxDim {n : ℕ} (V : Set (Fin n → ℂ)) : WithBot ℕ∞ :=
  sSup {closedDim C | (C : Set (Fin n → ℂ)) (_ : IsIrredComponent V C ∧ closedDim C < closedDim V)}

/-- Whether there exists a degree bound `degBound D` depending only on `D` (capturing both `≤ D`
and `≪ D`, such as `C * D`) such that every non-pure-dimensional algebraic set `V ⊆ ℂ^n` cut out
by equations of degree `≤ D` admits an algebraic set `W ⊆ ℂ^n` cut out by equations of degree
`≤ degBound D` with `V⁻ ⊆ W ∩ V` and `closedDim (W ∩ V) = lowerMaxDim V`. -/
theorem main :
    ∃ (degBound : ℕ → ℕ),
      ∀ (n D : ℕ) (S : Finset (MvPolynomial (Fin n) ℂ)),
        (∀ f ∈ S, f.totalDegree ≤ D) →
        let V : Set (Fin n → ℂ) := zeroLocus (S : Set (MvPolynomial (Fin n) ℂ))
        ¬ IsPureDimensional V →
        ∃ (T : Set (MvPolynomial (Fin n) ℂ)),
          (∀ g ∈ T, g.totalDegree ≤ degBound D) ∧
          let W : Set (Fin n → ℂ) := zeroLocus T
          lowerUnion V ⊆ W ∩ V ∧
          closedDim (W ∩ V) = lowerMaxDim V := by
  sorry

end OMA.S_mo_391194
