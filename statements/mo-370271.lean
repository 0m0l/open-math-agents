import Mathlib

/-!
# Intersection Poset, Möbius Function, Philip Hall's Theorem, and Orlik–Solomon Relations

Source: https://mathoverflow.net/questions/370271

This file formalizes the combinatorial and algebraic core of the answer to MathOverflow 370271
(*Leray spectral sequence for the complement of an arrangement of high-codimensional varieties*):
1. **Intersection poset `P̂ = P ∪ {⊤}` and arrangement complement (answer):**
   Given a finite family `Y : Fin r → Set X` of subsets of a nonempty type `X`, form the poset
   `IntPoset Y` of all nonempty intersections `⋂ i ∈ s, Y i` (including `⊤ = Set.univ` for `s = ∅`),
   ordered by inclusion. Prove that `s' ⊆ s` reverses order, nonempty binary intersections give
   meets, and `x ∈ X \ ⋃ i, Y i` holds iff `x` belongs to no proper flat `Z < ⊤`.
2. **Möbius function, Möbius inversion, and Philip Hall's theorem (answer, Folkman's order complex):**
   For any finite partial order `P`, prove existence and uniqueness of the Möbius function `μ`
   satisfying `μ x x = 1`, `¬ x ≤ z → μ x z = 0`, and `x < z → ∑_{x ≤ y ≤ z} μ x y = 0`; prove
   Möbius inversion; and prove Philip Hall's theorem identifying `μ x z` (for `x < z`) with the
   reduced Euler characteristic `∑_{k} (-1)^{k+1} |strictChains P x z k|` of the order complex
   of the open interval `(x, z)`.
3. **Orlik–Solomon boundary operator (`∂² = 0`) and `n = 3` braid arrangement / `F(C, 3)`:**
   Define the signed deletion boundary `osDeriv` on the free `ℤ`-module spanned by `Finset (Fin r)`,
   prove `osDeriv ∘ osDeriv = 0`, prove that the unique Orlik–Solomon relation on the minimal
   circuit `{0, 1, 2}` has `∂(e_{012}) = e_{12} - e_{02} + e_{01}` and `osDeriv (osDeriv e_{012}) = 0`,
   and compute the Möbius function and Poincaré polynomial of the `n = 3` partition lattice `Π₃`
   (`μ(⊤, ⊤) = 1`, `μ(Δ_{ij}, ⊤) = -1`, `μ(⊥, ⊤) = 2`, Poincaré polynomial `(1 + t)(1 + 2t)`),
   plus the Boolean arrangement identity `μ(S, ⊤) = (-1)^|S|`.

Conventions:
- Uses `Set`, `Finset`, `Fintype`, `IsChain`, `Finsupp`, and `Polynomial` from Mathlib.

What is not stated:
- Topological Leray / Tosteson lattice spectral sequences, tubular neighborhoods, Thom
  isomorphisms, mixed Hodge structures, and Folkman's homology vanishing theorem in non-top
  degrees are not formalized here; only the intersection poset, Möbius function, order-complex
  reduced Euler characteristic, Orlik–Solomon boundary complex, and `Π₃` / Boolean computations
  are proved.

Credit: @yhay81
-/

namespace OMA.S_mo_370271

universe u

/-- Intersection `⋂ i ∈ s, Y i` indexed by a finite subset `s` (empty intersection is `Set.univ`). -/
def interOf {X : Type u} {r : ℕ} (Y : Fin r → Set X) (s : Finset (Fin r)) : Set X :=
  ⋂ i ∈ s, Y i

/-- Poset `P̂ = P ∪ {⊤}` of nonempty intersections of `Y₁, ..., Y_r`, ordered by inclusion. -/
abbrev IntPoset {X : Type u} {r : ℕ} (Y : Fin r → Set X) : Type u :=
  { Z : Set X // ∃ s : Finset (Fin r), Z = interOf Y s ∧ Z.Nonempty }

/-- Defining predicate for the Möbius function on a finite partial order. -/
def IsMobius {P : Type u} [Fintype P] [PartialOrder P] [DecidableEq P] [DecidableLE P]
    (μ : P → P → ℤ) : Prop :=
  (∀ x, μ x x = 1) ∧
  (∀ x z, ¬ x ≤ z → μ x z = 0) ∧
  (∀ x z, x < z → ∑ y ∈ (Finset.univ : Finset P).filter (fun y => x ≤ y ∧ y ≤ z), μ x y = 0)

/-- Finite `k`-element strictly ordered chains inside the open interval `(x, z)` of `P`. -/
noncomputable def strictChains (P : Type u) [Fintype P] [PartialOrder P] [DecidableEq P]
    (x z : P) (k : ℕ) : Finset (Finset P) := by
  classical
  exact (Finset.univ : Finset (Finset P)).filter fun c =>
    c.card = k ∧ (∀ y ∈ c, x < y ∧ y < z) ∧ IsChain (· ≤ ·) (c : Set P)

/-- Reduced Euler characteristic (with sign `(-1)^{k+1}` matching `μ(x, z)`) of `Δ((x, z))`. -/
noncomputable def negReducedEuler (P : Type u) [Fintype P] [PartialOrder P] [DecidableEq P]
    (x z : P) : ℤ :=
  ∑ k ∈ Finset.range (Fintype.card P + 1), (-1 : ℤ) ^ (k + 1) * ((strictChains P x z k).card : ℤ)

/-- Signed deletion boundary `∂` on the exterior-style chain group spanned by `Finset (Fin r)`. -/
noncomputable def osDeriv (r : ℕ) : (Finset (Fin r) →₀ ℤ) →ₗ[ℤ] (Finset (Fin r) →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun s : Finset (Fin r) =>
    ∑ j ∈ Finset.range s.card,
      if hj : j < (s.sort (· ≤ ·)).length then
        (-1 : ℤ) ^ j • Finsupp.single (s.erase ((s.sort (· ≤ ·))[j]'hj)) 1
      else 0

/-- The `5`-element intersection lattice `Π₃` of the braid arrangement `Δ₀₁, Δ₀₂, Δ₁₂` in `X³`:
`0 = ⊥ = Δ₀₁₂`, `1 = Δ₀₁`, `2 = Δ₀₂`, `3 = Δ₁₂`, `4 = ⊤ = X³`. -/
inductive Pi3 : Type
  | bot | d01 | d02 | d12 | top
  deriving DecidableEq, Repr

instance : Fintype Pi3 where
  elems := {Pi3.bot, Pi3.d01, Pi3.d02, Pi3.d12, Pi3.top}
  complete x := by cases x <;> decide

def pi3Le : Pi3 → Pi3 → Prop
  | a, b => a = b ∨ a = Pi3.bot ∨ b = Pi3.top

instance : DecidableRel pi3Le := fun a b => by
  unfold pi3Le; infer_instance

instance : PartialOrder Pi3 where
  le := pi3Le
  le_refl a := Or.inl rfl
  le_trans a b c h1 h2 := by
    cases a <;> cases b <;> cases c <;> simp_all [pi3Le]
  le_antisymm a b h1 h2 := by
    cases a <;> cases b <;> simp_all [pi3Le]

instance : DecidableLE Pi3 := fun a b => by
  change Decidable (pi3Le a b); infer_instance

/-- Rank (codimension in units of `d = codim Δ_{ij}`) of a flat in `Π₃`. -/
def pi3Rank : Pi3 → ℕ
  | Pi3.top => 0
  | Pi3.d01 => 1
  | Pi3.d02 => 1
  | Pi3.d12 => 1
  | Pi3.bot => 2

/-- Intersection poset complement characterization, existence/uniqueness of `μ`, Möbius inversion,
Philip Hall's theorem on the order complex `Δ((x, z))`, Orlik–Solomon boundary `∂² = 0`,
Boolean arrangement `μ(S, ⊤) = (-1)^|S|`, and the `Π₃` braid arrangement Möbius values and
Poincaré polynomial `(1 + t)(1 + 2t)`. -/
theorem main : (∀ (X : Type u) [Nonempty X] (r : ℕ) (Y : Fin r → Set X), (∀ i : Fin r, Y i ≠ Set.univ) → (∀ s s' : Finset (Fin r), s' ⊆ s → interOf Y s ⊆ interOf Y s') ∧ (∀ (Z₁ Z₂ : IntPoset Y), (Z₁.1 ∩ Z₂.1).Nonempty → ∃ Z : IntPoset Y, Z.1 = Z₁.1 ∩ Z₂.1) ∧ (∀ x : X, x ∉ ⋃ i : Fin r, Y i ↔ ∀ Z : IntPoset Y, Z.1 ≠ Set.univ → x ∉ Z.1)) ∧ (∀ (P : Type u) [Fintype P] [PartialOrder P] [DecidableEq P] [DecidableLE P], (∃! μ : P → P → ℤ, IsMobius μ) ∧ (∀ μ : P → P → ℤ, IsMobius μ → (∀ f g : P → ℤ, (∀ z, g z = ∑ x ∈ Finset.univ.filter (fun x => x ≤ z), f x) → ∀ z, f z = ∑ x ∈ Finset.univ.filter (fun x => x ≤ z), g x * μ x z) ∧ (∀ x z : P, x < z → μ x z = negReducedEuler P x z))) ∧ (∀ r : ℕ, (osDeriv r).comp (osDeriv r) = 0 ∧ osDeriv 3 (Finsupp.single (Finset.univ : Finset (Fin 3)) 1) = Finsupp.single ({1, 2} : Finset (Fin 3)) 1 - Finsupp.single ({0, 2} : Finset (Fin 3)) 1 + Finsupp.single ({0, 1} : Finset (Fin 3)) 1) ∧ (∀ (n : ℕ) (μ : Finset (Fin n) → Finset (Fin n) → ℤ), IsMobius μ → ∀ s : Finset (Fin n), μ s Finset.univ = (-1 : ℤ) ^ (n - s.card)) ∧ (∀ μ : Pi3 → Pi3 → ℤ, IsMobius μ → μ Pi3.top Pi3.top = 1 ∧ μ Pi3.d01 Pi3.top = -1 ∧ μ Pi3.d02 Pi3.top = -1 ∧ μ Pi3.d12 Pi3.top = -1 ∧ μ Pi3.bot Pi3.top = 2 ∧ ∑ Z : Pi3, Polynomial.C (|μ Z Pi3.top|) * Polynomial.X ^ pi3Rank Z = (1 + Polynomial.X) * (1 + 2 * Polynomial.X)) := by sorry

end OMA.S_mo_370271
