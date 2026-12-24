import Mathlib

/-!
# Borromean Rings: Zero Linking, Free-Group Commutator, and Failure of Eisermann's Jones Criterion

Source: https://mathoverflow.net/questions/42293
This formalization captures the exact algebraic and knot-theoretic properties of the Borromean
rings (`6^3_2`) discussed in the question body and Comment 1:
1. In the explicit 6-crossing alternating Borromean rings diagram `borrPD` (3 components, 12
   arcs, `C_0` over `C_1`, `C_1` over `C_2`, `C_2` over `C_0`):
   - Every component has zero self-crossings (each component is an unknot diagram).
   - Every pairwise linking number `lk(C_i, C_j)` vanishes (`0`), and total writhe is `0`.
2. Free-group commutator obstruction (Comment 1): in `π_1(S^3 \ (C_0 ∪ C_1)) ≅ FreeGroup (Fin 2)`,
   the commutator `[a, b] = a b a⁻¹ b⁻¹` is nontrivial (`≠ 1`), yet maps to `1` in the
   abelianization `H_1(S^3 \ (C_0 ∪ C_1))` (matching zero linking numbers).
3. Exact 64-state Kauffman bracket / Jones polynomial computation (using `t = A^(-4)`):
   defining `borrRawBracket = ∑ s : Fin 6 → Bool, A^(#A(s) - #B(s)) * (-A^2 - A^(-2))^(loops(s) - 1)`
   in `LaurentPolynomial ℤ` (where `loops(s)` is the exact number of connected components of the
   smoothing graph on `Fin 12` induced by state `s`), and noting that the diagram writhe is `0`,
   we prove `borrRawBracket = borrJones` with
   `borrJones = -A^(-12) + 3 A^(-8) - 2 A^(-4) + 4 - 2 A^4 + 3 A^8 - A^12`
   (i.e. `V(B)(t) = -t^3 + 3 t^2 - 2 t + 4 - 2 t^(-1) + 3 t^(-2) - t^(-3)`).
4. Failure of Eisermann's ribbon criterion on the Borromean rings: for the trivial 3-component
   link `V(O^3) = (-A^2 - A^(-2))^2 = A^4 + 2 + A^(-4)`, `V(O^3)` does NOT divide `borrJones`
   in `LaurentPolynomial ℤ` (evaluating `t = A^(-4) ↦ -1` gives `V(O^3)(-1) = 0` vs
   `V(B)(-1) = 16 ≠ 0`, so `det(B) = 16`). Thus the Borromean rings satisfy conditions (1) and
   (2) (unknot components, zero pairwise linking) while violating condition (3) (and being
   non-ribbon).

Not formalized here: the topological identification of the Borromean complement fundamental
group with the link group presentation, and Eisermann's theorem that `V(O^n) | V(L)` for all
ribbon links.

Credit: @yhay81
-/

namespace OMA.S_mo_42293

/-- Crossing data: over-component, under-component, crossing sign (`±1`), and A/B smoothing pairs. -/
structure Crossing where
  overComp : Fin 3
  underComp : Fin 3
  sign : ℤ
  aSmooth : (Fin 12 × Fin 12) × (Fin 12 × Fin 12)
  bSmooth : (Fin 12 × Fin 12) × (Fin 12 × Fin 12)

/-- The standard 6-crossing alternating diagram of the Borromean rings (`6^3_2`). -/
def borrCross : Fin 6 → Crossing
  | 0 => ⟨0, 1,  1, ((4, 1), (5, 2)), ((4, 2), (5, 1))⟩
  | 1 => ⟨0, 1, -1, ((6, 0), (7, 3)), ((6, 3), (7, 0))⟩
  | 2 => ⟨1, 2,  1, ((9, 5), (10, 6)), ((9, 6), (10, 5))⟩
  | 3 => ⟨1, 2, -1, ((11, 4), (8, 7)), ((11, 7), (8, 4))⟩
  | 4 => ⟨2, 0,  1, ((0, 10), (1, 11)), ((0, 11), (1, 10))⟩
  | 5 => ⟨2, 0, -1, ((2, 9), (3, 8)), ((2, 8), (3, 9))⟩

/-- Total writhe of the Borromean diagram. -/
def borrWrithe : ℤ := ∑ i : Fin 6, (borrCross i).sign

/-- Pairwise linking number `lk(c_1, c_2)` computed from crossings between distinct components. -/
def linkingNum (c1 c2 : Fin 3) : ℤ :=
  (∑ i ∈ Finset.univ.filter (fun i : Fin 6 =>
      ((borrCross i).overComp = c1 ∧ (borrCross i).underComp = c2) ∨
      ((borrCross i).overComp = c2 ∧ (borrCross i).underComp = c1)),
    (borrCross i).sign) / 2

/-- Undirected adjacency relation on the 12 arcs induced by a Kauffman smoothing state `s`. -/
def smoothAdj (s : Fin 6 → Bool) (x y : Fin 12) : Prop :=
  ∃ i : Fin 6,
    let p := if s i then (borrCross i).bSmooth else (borrCross i).aSmooth
    (x = p.1.1 ∧ y = p.1.2) ∨ (x = p.1.2 ∧ y = p.1.1) ∨
    (x = p.2.1 ∧ y = p.2.2) ∨ (x = p.2.2 ∧ y = p.2.1)

/-- Number of smoothing loops in state `s` as the exact number of equivalence classes of
    the reflexive-transitive closure of `smoothAdj s`. -/
noncomputable def stateLoops (s : Fin 6 → Bool) : ℕ :=
  let r : Setoid (Fin 12) :=
    ⟨Relation.ReflTransGen (smoothAdj s),
     ⟨fun _ => Relation.ReflTransGen.refl,
      fun h => by
        induction h with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hxy ih =>
          have hsym : ∀ a b, smoothAdj s a b → smoothAdj s b a := by
            rintro a b ⟨i, hi⟩; exact ⟨i, by tauto⟩
          exact Relation.ReflTransGen.head (hsym _ _ hxy) ih,
      fun h1 h2 => Relation.ReflTransGen.trans h1 h2⟩⟩
  letI : DecidableRel r.r := Classical.decRel r.r
  Fintype.card (Quotient r)

/-- One-loop-normalized 64-state Kauffman bracket `⟨B⟩ ∈ ℤ[A, A⁻¹]` (one-loop normalized to `1`). -/
noncomputable def borrRawBracket : LaurentPolynomial ℤ :=
  let d : LaurentPolynomial ℤ := -(LaurentPolynomial.T 2) - LaurentPolynomial.T (-2)
  ∑ s : Fin 6 → Bool,
    let aCnt : ℤ := (Finset.univ.filter (fun i : Fin 6 => s i = false)).card
    LaurentPolynomial.T (aCnt - (6 - aCnt)) * d ^ (stateLoops s - 1)

/-- The normalized Jones polynomial `V(B)` in `A` (where `t = A^(-4)`). -/
noncomputable def borrJones : LaurentPolynomial ℤ :=
  -(LaurentPolynomial.T (-12)) + 3 * LaurentPolynomial.T (-8) - 2 * LaurentPolynomial.T (-4) + 4 -
    2 * LaurentPolynomial.T 4 + 3 * LaurentPolynomial.T 8 - LaurentPolynomial.T 12

/-- The Jones polynomial `V(O^3) = (-A^2 - A^(-2))^2` of the trivial 3-component link. -/
noncomputable def unlink3Jones : LaurentPolynomial ℤ :=
  (-(LaurentPolynomial.T 2) - LaurentPolynomial.T (-2)) ^ 2

theorem main :
    (∀ i : Fin 6, (borrCross i).overComp ≠ (borrCross i).underComp) ∧
    borrWrithe = 0 ∧
    (∀ c1 c2 : Fin 3, c1 ≠ c2 → linkingNum c1 c2 = 0) ∧
    (let a : FreeGroup (Fin 2) := FreeGroup.of 0
     let b : FreeGroup (Fin 2) := FreeGroup.of 1
     a * b * a⁻¹ * b⁻¹ ≠ 1 ∧
     Abelianization.of (a * b * a⁻¹ * b⁻¹) = 1) ∧
    borrRawBracket = borrJones ∧
    (¬ ∃ q : LaurentPolynomial ℤ, borrJones = unlink3Jones * q) ∧
    (¬ ∃ q : LaurentPolynomial ℤ, borrRawBracket = (-(LaurentPolynomial.T 2) - LaurentPolynomial.T (-2)) * q) := by
  sorry

end OMA.S_mo_42293
