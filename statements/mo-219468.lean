import Mathlib

/-!
# Sum rules for Clebsch-Gordan series

Source: https://mathoverflow.net/questions/219468 (MathOverflow user17431, 2015-09-26; CC BY-SA).

For a Clebsch-Gordan decomposition of a tensor product of finite-dimensional irreducible
representations of a complex simple Lie algebra, one has the dimension sum rule and the
Dynkin index sum rule, and when both tensor factors coincide (`A ⊗ A`) one also has the
signed sum rules coming from the symmetric/antisymmetric (`+` / `-`) behavior of each
irreducible summand under swapping the two factors ("leg crossing"). The question asks
whether these are the only general sum rules involving solely dimensions, Dynkin indices,
and symmetry signs, with no `6j` symbols required.

Conventions:
- Simple Lie algebras are finite-dimensional `LieAlgebra ℂ L` satisfying `LieAlgebra.IsSimple ℂ L`,
  and irreducible representations are finite-dimensional `LieModule ℂ L V` satisfying
  `LieModule.IsIrreducible ℂ L V`.
- The Dynkin index `i(V) : ℚ` of a finite-dimensional module `V` is defined intrinsically via
  Mathlib's Killing form by `LieModule.traceForm ℂ L V = (i : ℂ) • killingForm ℂ L`
  (so the adjoint representation has Dynkin index `1` and the trivial representation has index `0`).
- A signed Clebsch-Gordan series of `A ⊗[ℂ] A` is an internal direct-sum decomposition of
  `A ⊗[ℂ] A` into finite-dimensional irreducible `L`-submodules `W_k`, each contained in the `+1`
  or `-1` eigenspace of `TensorProduct.comm ℂ A A`, recording `(d_k, i_k, ε_k)` with
  `d_k = Module.finrank ℂ (W_k)`, `i_k` the Dynkin index of `W_k`, and `ε_k ∈ {1, -1}`.
- The classical sum rules on `(d_A, i_A)` and `[(d_k, i_k, ε_k)]` are:
  (1) `∑_k d_k = d_A ^ 2` (dimension sum rule),
  (2) `∑_k i_k = 2 * d_A * i_A` (Dynkin index sum rule),
  (3) `∑_k ε_k * d_k = d_A` (signed dimension sum rule under leg crossing),
  (4) `∑_k ε_k * i_k = 4 * i_A` (signed Dynkin index sum rule under leg crossing).
- A general additive algebraic sum rule involving only `(d_A, i_A)` and `(d_k, i_k, ε_k)` is an
  identity `∑_k F(d_A, d_A⁻¹, i_A, d_k, d_k⁻¹, i_k, ε_k) = G(d_A, d_A⁻¹, i_A)` with
  `F : MvPolynomial (Fin 7) ℚ` and `G : MvPolynomial (Fin 3) ℚ` (including all four classical rules)
  that holds for every finite-dimensional complex simple Lie algebra `L`, every finite-dimensional
  irreducible `L`-module `A`, and every signed Clebsch-Gordan series of `A ⊗[ℂ] A`.
- The statement asserts that every such general sum rule is already a consequence of the classical
  sum rules on all admissible rational Clebsch-Gordan data (`d > 0`, `i ≥ 0`, `d = 1 → i = 0`,
  `i = 0 → d = 1`, `ε ∈ {1, -1}`).
-/

open scoped TensorProduct BigOperators

namespace OMA.S_mo_219468

/-- A module `V` over a complex Lie algebra `L` has Killing-normalized Dynkin index `idx` if its
trace form equals `idx` times the Killing form of `L`. -/
def HasDynkinIndex (L : Type) [LieRing L] [LieAlgebra ℂ L]
    (V : Type) [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
    (idx : ℚ) : Prop :=
  LieModule.traceForm ℂ L V = (idx : ℂ) • killingForm ℂ L

/-- A list `terms` of triples `(d_k, i_k, ε_k)` records the dimensions, Dynkin indices, and
leg-crossing symmetry signs of an irreducible direct-sum decomposition of `A ⊗[ℂ] A`. -/
def IsSignedSelfCGSeries (L : Type) [LieRing L] [LieAlgebra ℂ L]
    (A : Type) [AddCommGroup A] [Module ℂ A] [LieRingModule L A] [LieModule ℂ L A]
    (dA : ℕ) (iA : ℚ) (terms : List (ℕ × ℚ × ℤ)) : Prop :=
  dA = Module.finrank ℂ A ∧
  HasDynkinIndex L A iA ∧
  ∃ (r : ℕ) (W : Fin r → LieSubmodule ℂ L (A ⊗[ℂ] A)) (f : Fin r → ℕ × ℚ × ℤ),
    terms = List.ofFn f ∧
    DirectSum.IsInternal (fun k => (W k).toSubmodule) ∧
    ∀ k : Fin r,
      LieModule.IsIrreducible ℂ L (W k) ∧
      (f k).1 = Module.finrank ℂ (W k) ∧
      HasDynkinIndex L (W k) (f k).2.1 ∧
      ((f k).2.2 = 1 ∨ (f k).2.2 = -1) ∧
      ∀ v : A ⊗[ℂ] A, v ∈ W k →
        (TensorProduct.comm ℂ A A : A ⊗[ℂ] A →ₗ[ℂ] A ⊗[ℂ] A) v = ((f k).2.2 : ℂ) • v

/-- Domain conditions for a formal signed self-tensor Clebsch-Gordan datum `(d_A, i_A, terms)`:
positive integer dimensions, nonnegative rational Dynkin indices vanishing precisely in dimension
one, and leg-crossing signs in `{1, -1}`. -/
def AdmissibleSelfCGDatum (dA : ℕ) (iA : ℚ) (terms : List (ℕ × ℚ × ℤ)) : Prop :=
  0 < dA ∧ 0 ≤ iA ∧ (iA = 0 ↔ dA = 1) ∧
  ∀ t ∈ terms, 0 < t.1 ∧ 0 ≤ t.2.1 ∧ (t.2.1 = 0 ↔ t.1 = 1) ∧ (t.2.2 = 1 ∨ t.2.2 = -1)

/-- The classical dimension, Dynkin index, and leg-crossing symmetry sum rules for `A ⊗ A`. -/
def SatisfiesClassicalSelfRules (dA : ℕ) (iA : ℚ) (terms : List (ℕ × ℚ × ℤ)) : Prop :=
  (terms.map (fun t => t.1)).sum = dA ^ 2 ∧
  (terms.map (fun t => t.2.1)).sum = 2 * (dA : ℚ) * iA ∧
  (terms.map (fun t => t.2.2 * (t.1 : ℤ))).sum = (dA : ℤ) ∧
  (terms.map (fun t => (t.2.2 : ℚ) * t.2.1)).sum = 4 * iA

/-- Evaluate a summand polynomial `F(d_A, d_A⁻¹, i_A, d_C, d_C⁻¹, i_C, ε_C)` on a single summand. -/
noncomputable def evalSummand (F : MvPolynomial (Fin 7) ℚ) (dA : ℕ) (iA : ℚ)
    (t : ℕ × ℚ × ℤ) : ℚ :=
  MvPolynomial.eval
    ![(dA : ℚ), (dA : ℚ)⁻¹, iA, (t.1 : ℚ), (t.1 : ℚ)⁻¹, t.2.1, (t.2.2 : ℚ)] F

/-- Evaluate a right-hand-side polynomial `G(d_A, d_A⁻¹, i_A)`. -/
noncomputable def evalRHS (G : MvPolynomial (Fin 3) ℚ) (dA : ℕ) (iA : ℚ) : ℚ :=
  MvPolynomial.eval ![(dA : ℚ), (dA : ℚ)⁻¹, iA] G

/-- A pair `(F, G)` defines a general sum rule for `A ⊗ A` if the identity
`∑_k F(d_A, d_A⁻¹, i_A, d_k, d_k⁻¹, i_k, ε_k) = G(d_A, d_A⁻¹, i_A)` holds for every
finite-dimensional complex simple Lie algebra, every finite-dimensional irreducible module `A`,
and every signed Clebsch-Gordan decomposition of `A ⊗[ℂ] A`. -/
def IsGeneralSelfSumRule (F : MvPolynomial (Fin 7) ℚ) (G : MvPolynomial (Fin 3) ℚ) : Prop :=
  ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsSimple ℂ L]
    (A : Type) [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [LieRingModule L A] [LieModule ℂ L A] [LieModule.IsIrreducible ℂ L A]
    (dA : ℕ) (iA : ℚ) (terms : List (ℕ × ℚ × ℤ)),
    IsSignedSelfCGSeries L A dA iA terms →
      (terms.map (evalSummand F dA iA)).sum = evalRHS G dA iA

theorem main :
    ∀ (F : MvPolynomial (Fin 7) ℚ) (G : MvPolynomial (Fin 3) ℚ),
      IsGeneralSelfSumRule F G →
      ∀ (dA : ℕ) (iA : ℚ) (terms : List (ℕ × ℚ × ℤ)),
        AdmissibleSelfCGDatum dA iA terms →
        SatisfiesClassicalSelfRules dA iA terms →
          (terms.map (evalSummand F dA iA)).sum = evalRHS G dA iA := by
  sorry

end OMA.S_mo_219468
