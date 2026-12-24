import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.Perm
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Schubert Calculus Triple Intersection Numbers and Symmetries in `GL₅/B` (mo-141337)

We formalize from first principles the divided-difference / Schubert polynomial
framework for computing triple Schubert intersection numbers
`#(X_{w₁} ∩ X_{w₂} ∩ X_{w₃})` in the complete flag variety `GLₙ/B` (and
specifically `GL₅/B`, where `W = S₅` has `120` elements and `dim(GL₅/B) = 10`):

1. **NilCoxeter Divided-Difference Algebra on `ℤ[x₀, …, x_{n-1}]`**:
   For each adjacent transposition `sᵢ = (i, i+1)`, the divided-difference
   operator `∂ᵢ` satisfies `(Xᵢ - X_{i+1}) · ∂ᵢ(P) = P - sᵢ·P`, `∂ᵢ² = 0`,
   the twisted Leibniz rule, far commutation `∂ᵢ∂ⱼ = ∂ⱼ∂ᵢ` (`|i - j| ≥ 2`),
   the braid relation `∂ᵢ∂_{i+1}∂ᵢ = ∂_{i+1}∂ᵢ∂_{i+1}`, `Sₙ`-invariant factor
   linearity, and Dynkin involution equivariance `τ ∘ ∂ᵢ = ∂_{rev i} ∘ τ`
   where `τ(Xₖ) = -X_{n-1-k}`.
2. **Coxeter Length and Longest-Element Involutions**:
   `w₀² = 1`, `ℓ(w₀) = n(n-1)/2`, `ℓ(w₀ w w₀) = ℓ(w)`, and
   `ℓ(w₀ w) = n(n-1)/2 - ℓ(w)`.
3. **Schubert Polynomials and Triple Intersection Numbers**:
   Defining `𝔖_w = ∂_{w⁻¹ w₀}(x₀^{n-1} x₁^{n-2} ⋯ x_{n-2}¹)` and
   `schubertTriple w₁ w₂ w₃ = constantCoeff (∂_{w₀}(𝔖_{w₁} 𝔖_{w₂} 𝔖_{w₃}))`,
   every `𝔖_w` is homogeneous of degree `ℓ(w)`, `schubertTriple` has full
   `S₃`-permutation symmetry, and `schubertTriple w₁ w₂ w₃ = 0` whenever
   `ℓ(w₁) + ℓ(w₂) + ℓ(w₃) ≠ n(n-1)/2`.
4. **Specialization to `GL₅/B` (`S₅`)**:
   On `ℤ[x₀, …, x₄]`, `∂_{w₀}` commutes with the Dynkin automorphism `τ`
   (preserving the top integral `constantCoeff ∘ ∂_{w₀}`), and the codimension
   grading `ℓ(w₁) + ℓ(w₂) + ℓ(w₃) = 10` reduces the `120³ = 1,728,000` triples
   in `S₅³` to exactly `74,199` candidate triples.
-/

namespace OMA.S_mo_141337

/-- Adjacent transposition `sᵢ = (i, i+1)` in `Sₙ = Equiv.Perm (Fin n)`. -/
def simpleTransp {n : ℕ} (i : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩

/-- The longest element `w₀ ∈ Sₙ`, sending `k ↦ n - 1 - k`. -/
def longestElem (n : ℕ) : Equiv.Perm (Fin n) :=
  ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩

/-- Coxeter length `ℓ(w)` of a permutation `w ∈ Sₙ` (number of inversions). -/
def coxeterLength {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2 ∧ w p.2 < w p.1)).card

/-- Permutation action of `w ∈ Sₙ` on `ℤ[x₀, …, x_{n-1}]` via variable renaming. -/
noncomputable def permAction {n : ℕ} (w : Equiv.Perm (Fin n)) :
    MvPolynomial (Fin n) ℤ →ₐ[ℤ] MvPolynomial (Fin n) ℤ :=
  MvPolynomial.rename w

/-- Dynkin diagram ring automorphism `τ(Xₖ) = -X_{n-1-k}` on `ℤ[x₀, …, x_{n-1}]`. -/
noncomputable def dynkinAut (n : ℕ) :
    MvPolynomial (Fin n) ℤ →ₐ[ℤ] MvPolynomial (Fin n) ℤ :=
  MvPolynomial.aeval (fun k : Fin n => -(MvPolynomial.X (Fin.rev k) : MvPolynomial (Fin n) ℤ))

/-- Divided-difference operator `∂ᵢ` evaluated on a single monomial `x^d`. -/
noncomputable def divDiffMonomial {n : ℕ} (i : Fin (n - 1)) (d : Fin n →₀ ℕ) :
    MvPolynomial (Fin n) ℤ :=
  let i₀ : Fin n := ⟨i.val, by omega⟩
  let i₁ : Fin n := ⟨i.val + 1, by omega⟩
  let a : ℕ := d i₀
  let b : ℕ := d i₁
  if b < a then
    (Finset.range (a - b)).sum fun k =>
      MvPolynomial.monomial (Finsupp.update (Finsupp.update d i₀ (a - 1 - k)) i₁ (b + k)) 1
  else if a < b then
    -((Finset.range (b - a)).sum fun k =>
      MvPolynomial.monomial (Finsupp.update (Finsupp.update d i₀ (b - 1 - k)) i₁ (a + k)) 1)
  else
    0

/-- Divided-difference operator `∂ᵢ : ℤ[x₀, …, x_{n-1}] → ℤ[x₀, …, x_{n-1}]`. -/
noncomputable def divDiff {n : ℕ} (i : Fin (n - 1)) (P : MvPolynomial (Fin n) ℤ) :
    MvPolynomial (Fin n) ℤ :=
  P.support.sum fun d => MvPolynomial.C (MvPolynomial.coeff d P) * divDiffMonomial i d

/-- Iterated divided-difference operator `∂_{i₁} ∘ ⋯ ∘ ∂_{iᵣ}` along a word. -/
noncomputable def applyWord {n : ℕ} (word : List (Fin (n - 1))) (P : MvPolynomial (Fin n) ℤ) :
    MvPolynomial (Fin n) ℤ :=
  word.foldr divDiff P

/-- Top Schubert polynomial `𝔖_{w₀} = ∏ₖ xₖ^{n-1-k}`. -/
noncomputable def staircasePoly (n : ℕ) : MvPolynomial (Fin n) ℤ :=
  MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun k : Fin n => n - 1 - k.val)) 1

/-- Canonical reduced word for `w₀ ∈ Sₙ` of length `n(n-1)/2`. -/
def w0Word (n : ℕ) : List (Fin (n - 1)) :=
  (List.finRange (n - 1)).flatMap fun m =>
    (List.range (m.val + 1)).reverse.pmap
      (fun j hj => ⟨j, by omega⟩)
      (fun j hj => by
        have h1 : j ∈ List.range (m.val + 1) := List.mem_reverse.mp hj
        have h2 : j < m.val + 1 := List.mem_range.mp h1
        omega)

/-- Smallest index `i` where `w` has an ascent `w i < w (i+1)`. -/
def firstAscent {n : ℕ} (w : Equiv.Perm (Fin n)) : Option (Fin (n - 1)) :=
  (List.finRange (n - 1)).find? fun i =>
    decide (w ⟨i.val, by omega⟩ < w ⟨i.val + 1, by omega⟩)

/-- Fuel-bounded greedy word climbing from `w` to `w₀` via ascents. -/
def wordToW0Aux {n : ℕ} : ℕ → Equiv.Perm (Fin n) → List (Fin (n - 1))
  | 0, _ => []
  | k + 1, w =>
    match firstAscent w with
    | none => []
    | some i => i :: wordToW0Aux k (w * simpleTransp i)

/-- Canonical reduced word for `w⁻¹ w₀` climbing from `w` to `w₀`. -/
def wordToW0 {n : ℕ} (w : Equiv.Perm (Fin n)) : List (Fin (n - 1)) :=
  wordToW0Aux (n * (n - 1) / 2) w

/-- Lascoux–Schützenberger Schubert polynomial `𝔖_w ∈ ℤ[x₀, …, x_{n-1}]`. -/
noncomputable def schubertPoly {n : ℕ} (w : Equiv.Perm (Fin n)) : MvPolynomial (Fin n) ℤ :=
  applyWord (wordToW0 w) (staircasePoly n)

/-- Triple Schubert intersection number `#(X_{w₁} ∩ X_{w₂} ∩ X_{w₃}) = ∫_{GLₙ/B} 𝔖_{w₁} 𝔖_{w₂} 𝔖_{w₃}`. -/
noncomputable def schubertTriple {n : ℕ} (w₁ w₂ w₃ : Equiv.Perm (Fin n)) : ℤ :=
  MvPolynomial.constantCoeff (applyWord (w0Word n) (schubertPoly w₁ * schubertPoly w₂ * schubertPoly w₃))

/-- Main theorem for `mo-141337`:
1. NilCoxeter divided-difference algebra laws on `ℤ[x₀, …, x_{n-1}]` (characterizing
   identity, nilpotence, Leibniz rule, far commutation, braid relation, symmetric-factor
   linearity, and Dynkin automorphism equivariance).
2. Longest-element involution and Coxeter length identities on `Sₙ`.
3. Homogeneity of Schubert polynomials `𝔖_w` of degree `ℓ(w)`, full `S₃`-symmetry of
   triple intersection numbers `schubertTriple`, and codimension-grading vanishing
   when `ℓ(w₁) + ℓ(w₂) + ℓ(w₃) ≠ n(n-1)/2`.
4. For `GL₅/B` (`S₅`), `∂_{w₀}` commutes with the Dynkin automorphism `τ` (leaving
   `constantCoeff ∘ ∂_{w₀}` invariant), `|S₅| = 120`, and exactly `74,199` of the
   `120³ = 1,728,000` triples satisfy the codimension-10 grading condition. -/
theorem main :
    (∀ (n : ℕ) (i : Fin (n - 1)) (P Q f : MvPolynomial (Fin n) ℤ),
      (MvPolynomial.X ⟨i.val, by omega⟩ - MvPolynomial.X ⟨i.val + 1, by omega⟩) * divDiff i P =
        P - permAction (simpleTransp i) P ∧
      divDiff i (divDiff i P) = 0 ∧
      divDiff i (P * Q) = divDiff i P * Q + permAction (simpleTransp i) P * divDiff i Q ∧
      (permAction (simpleTransp i) f = f → divDiff i (f * P) = f * divDiff i P) ∧
      dynkinAut n (divDiff i P) = divDiff (Fin.rev i) (dynkinAut n P)) ∧
    (∀ (n : ℕ) (i j : Fin (n - 1)) (P : MvPolynomial (Fin n) ℤ),
      i.val + 2 ≤ j.val → divDiff i (divDiff j P) = divDiff j (divDiff i P)) ∧
    (∀ (n : ℕ) (i : ℕ) (hi : i + 2 < n) (P : MvPolynomial (Fin n) ℤ),
      divDiff ⟨i, by omega⟩ (divDiff ⟨i + 1, by omega⟩ (divDiff ⟨i, by omega⟩ P)) =
      divDiff ⟨i + 1, by omega⟩ (divDiff ⟨i, by omega⟩ (divDiff ⟨i + 1, by omega⟩ P))) ∧
    (∀ (n : ℕ) (w : Equiv.Perm (Fin n)),
      longestElem n * longestElem n = 1 ∧
      coxeterLength (longestElem n) = n * (n - 1) / 2 ∧
      coxeterLength (longestElem n * w * longestElem n) = coxeterLength w ∧
      coxeterLength (longestElem n * w) = n * (n - 1) / 2 - coxeterLength w) ∧
    (∀ (n : ℕ) (w₁ w₂ w₃ : Equiv.Perm (Fin n)),
      (schubertPoly w₁).IsHomogeneous (coxeterLength w₁) ∧
      schubertTriple w₁ w₂ w₃ = schubertTriple w₂ w₁ w₃ ∧
      schubertTriple w₁ w₂ w₃ = schubertTriple w₁ w₃ w₂ ∧
      (coxeterLength w₁ + coxeterLength w₂ + coxeterLength w₃ ≠ n * (n - 1) / 2 →
        schubertTriple w₁ w₂ w₃ = 0)) ∧
    ((∀ P : MvPolynomial (Fin 5) ℤ,
        applyWord (w0Word 5) (dynkinAut 5 P) = dynkinAut 5 (applyWord (w0Word 5) P) ∧
        MvPolynomial.constantCoeff (applyWord (w0Word 5) (dynkinAut 5 P)) =
          MvPolynomial.constantCoeff (applyWord (w0Word 5) P)) ∧
      Fintype.card (Equiv.Perm (Fin 5)) = 120 ∧
      ((Finset.univ : Finset (Equiv.Perm (Fin 5) × Equiv.Perm (Fin 5) × Equiv.Perm (Fin 5))).filter
        (fun t => coxeterLength t.1 + coxeterLength t.2.1 + coxeterLength t.2.2 = 10)).card = 74199) := by
  sorry

end OMA.S_mo_141337
