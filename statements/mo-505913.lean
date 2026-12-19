import Mathlib.Algebra.Group.Defs

/-!
# Poincaré Reducibility Isogeny Degree (mo-505913)

Let `(X, H)` be a polarized complex abelian variety (`X = V / Λ`, with alternating Riemann
form `E : Λ × Λ → ℤ`), `A ⊂ X` an abelian subvariety (corresponding to a primitive
sublattice `Λ_A ⊂ Λ` on which `E` is non-degenerate), and `B = A^⊥ ⊂ X` the complementary
abelian subvariety (`Λ_B = Λ_A^⊥`). Consider the Poincaré reducibility addition isogeny
`a : A × B → X`, `(x, y) ↦ x + y`.

We formalize from first principles:
1. **Kernel = Intersection (`deg(a) = #(A ∩ B)`)**: For any abelian group `X` and
   subgroups `A, B`, the kernel of the addition map `A × B → X` is canonically in
   bijection with `A ∩ B` via `(x, y) ↦ x` and `x ↦ (x, -x)`.
2. **Exact Lattice-Duality Criterion (Birkenhake–Lange Prop. 12.1.1)**: For any polarized
   lattice `(Λ, E)` and non-degenerate sublattice `A` with orthogonal complement
   `B = orthSublattice E A`:
   * `A ∩ B = {0}` (direct sum `A ⊕ B`),
   * the restriction homomorphism `ρ : Λ → A^∨`, `ρ(x)(a) = E(a, x)`, has `ker(ρ) = B`,
   * `x ∈ A + B ↔ ρ(x) ∈ ρ(A)`, so `ρ` induces an injection
     `Λ / (A ⊕ B) ↪ A^∨ / ρ(A) = ker(φ_{H|_A})`,
   * whenever `(X, H)` is principally polarized (so `ρ : Λ → A^∨` is surjective), every
     functional `f ∈ A^∨` lifts to `Λ` uniquely modulo `B` and modulo `A + B` iff `f ∈ ρ(A)`,
     yielding a canonical isomorphism `Λ / (A ⊕ B) ≃ A^∨ / ρ(A) = ker(φ_{H|_A})`, hence
     `deg(a) = #(A ∩ B) = deg(φ_{H|_A})`.
3. **Concrete Principally Polarized Abelian Surface Family (`g = 2`, all `d ≥ 1`)**:
   On `Λ = ℤ^4` with standard unimodular symplectic form `E_std` and primitive sublattice
   `Λ_{A_d} = ⟨(1, 0, 0, 0), (0, d, 1, 0)⟩` (where `E_std|_{A_d}` has degree `d^2`), we
   prove `ρ` is surjective and `v ∈ Λ_{A_d} + Λ_{B_d} ↔ d ∣ v.2 ∧ d ∣ v.4`, giving an
   explicit parametrization of `Λ / (Λ_{A_d} ⊕ Λ_{B_d})` by `Fin d × Fin d` of exact
   cardinality `d^2 = deg(φ_{H|_{A_d}})`.
4. **Non-Principal Polarization Strict Inequality (`d ≥ 2`)**:
   For `E_d = d · E_std` on `ℤ^4` and `Λ_A = ℤ^2 × {0}`, we have `Λ_A + Λ_B = ℤ^4`
   (so `deg(a) = 1`), whereas `φ_{H|_A}(Λ_A) = (dℤ)^2 ⊊ ℤ^2 = Λ_A^∨` has index `d^2 > 1`.
-/

namespace OMA.S_mo_505913

/-- An additive subgroup predicate on an additive abelian group `G`. -/
structure AddSubpred (G : Type) [AddCommGroup G] where
  mem : G → Prop
  zero_mem : mem 0
  add_mem : ∀ {x y}, mem x → mem y → mem (x + y)
  neg_mem : ∀ {x}, mem x → mem (-x)

/-- Explicit bijection between two types (constructive equivalence without extra imports). -/
structure Bijection (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

/-- An alternating integer bilinear form (Riemann form) on a lattice `Λ`. -/
structure AlternatingForm (Λ : Type) [AddCommGroup Λ] where
  eval : Λ → Λ → Int
  add_left : ∀ x y z, eval (x + y) z = eval x z + eval y z
  add_right : ∀ x y z, eval x (y + z) = eval x y + eval x z
  alt : ∀ x, eval x x = 0

/-- Non-degeneracy of an alternating form restricted to a sublattice `A`. -/
def IsNonDegenerateOn {Λ : Type} [AddCommGroup Λ]
    (E : AlternatingForm Λ) (A : AddSubpred Λ) : Prop :=
  ∀ x, A.mem x → (∀ y, A.mem y → E.eval x y = 0) → x = 0

/-- Orthogonal complement sublattice `Λ_B = Λ_A^⊥ = {x ∈ Λ | ∀ a ∈ Λ_A, E(a, x) = 0}`. -/
def orthSublattice {Λ : Type} [AddCommGroup Λ]
    (E : AlternatingForm Λ) (A : AddSubpred Λ) (x : Λ) : Prop :=
  ∀ a, A.mem a → E.eval a x = 0

/-- Sum sublattice `Λ_A + Λ_B`. -/
def sumSublattice {Λ : Type} [AddCommGroup Λ] (A : AddSubpred Λ) (B : Λ → Prop) (x : Λ) : Prop :=
  ∃ a b, A.mem a ∧ B b ∧ a + b = x

/-- Dual functional on `A` induced by `x ∈ Λ`: `ρ(x)(a) = E(a, x)`. -/
def restrictForm {Λ : Type} [AddCommGroup Λ]
    (E : AlternatingForm Λ) (A : AddSubpred Λ) (x : Λ) : {a : Λ // A.mem a} → Int :=
  fun a => E.eval a.val x

/-- A dual functional `f : A → ℤ` lies in the image `φ_{H|_A}(Λ_A) = ρ(Λ_A)`. -/
def InPolarizationImage {Λ : Type} [AddCommGroup Λ]
    (E : AlternatingForm Λ) (A : AddSubpred Λ) (f : {a : Λ // A.mem a} → Int) : Prop :=
  ∃ a, A.mem a ∧ restrictForm E A a = f

/-- A functional `f : A → ℤ` is additive on the sublattice `A`. -/
def IsAdditiveOn {Λ : Type} [AddCommGroup Λ]
    (A : AddSubpred Λ) (f : {a : Λ // A.mem a} → Int) : Prop :=
  ∀ (a₁ a₂ : {a : Λ // A.mem a}),
    f ⟨a₁.val + a₂.val, A.add_mem a₁.property a₂.property⟩ = f a₁ + f a₂

/-- Lattice `ℤ^4` for concrete abelian surface examples (`g = 2`). -/
abbrev Z4 := Int × Int × Int × Int

/-- Componentwise addition on `ℤ^4`. -/
def z4Add (u v : Z4) : Z4 :=
  (u.1 + v.1, u.2.1 + v.2.1, u.2.2.1 + v.2.2.1, u.2.2.2 + v.2.2.2)

/-- Componentwise negation on `ℤ^4`. -/
def z4Neg (u : Z4) : Z4 :=
  (-u.1, -u.2.1, -u.2.2.1, -u.2.2.2)

/-- Standard unimodular symplectic form `E_std` on `ℤ^4` (principal polarization). -/
def stdSymplectic (u v : Z4) : Int :=
  (u.1 * v.2.1 - u.2.1 * v.1) + (u.2.2.1 * v.2.2.2 - u.2.2.2 * v.2.2.1)

/-- Primitive rank-2 sublattice `Λ_{A_d} = ⟨(1, 0, 0, 0), (0, d, 1, 0)⟩ ⊂ ℤ^4` on which
`E_std` restricts to a polarization of degree `d^2`. -/
def sublatticeAd (d : Nat) (v : Z4) : Prop :=
  v.2.1 = (d : Int) * v.2.2.1 ∧ v.2.2.2 = 0

/-- Orthogonal complement `Λ_{B_d} = Λ_{A_d}^⊥ = ⟨(1, 0, 0, d), (0, 0, 1, 0)⟩ ⊂ ℤ^4`. -/
def orthAd (d : Nat) (v : Z4) : Prop :=
  ∀ a, sublatticeAd d a → stdSymplectic a v = 0

/-- Sum `Λ_{A_d} + Λ_{B_d}` inside `ℤ^4`. -/
def sumAdBd (d : Nat) (v : Z4) : Prop :=
  ∃ a b, sublatticeAd d a ∧ orthAd d b ∧ z4Add a b = v

/-- Canonical representative in `ℤ^4` for each residue pair `(r₁, r₂) ∈ Fin d × Fin d`. -/
def repZ4 (d : Nat) (p : Fin d × Fin d) : Z4 :=
  (0, (p.1.val : Int), 0, (p.2.val : Int))

/-- Non-principal polarization `E_d = d · E_std` on `ℤ^4` and split sublattice `ℤ^2 × {0}`. -/
def scaledSymplectic (d : Nat) (u v : Z4) : Int :=
  (d : Int) * stdSymplectic u v

/-- Split sublattice `Λ_A = ℤ^2 × {0} ⊂ ℤ^4`. -/
def splitSublatticeA (v : Z4) : Prop :=
  v.2.2.1 = 0 ∧ v.2.2.2 = 0

/-- Orthogonal complement of `ℤ^2 × {0}` with respect to `d · E_std`. -/
def orthSplitA (d : Nat) (v : Z4) : Prop :=
  ∀ a, splitSublatticeA a → scaledSymplectic d a v = 0

/-- Main theorem for `mo-505913` (Poincaré reducibility isogeny degree):
1. For any abelian group `X` and subgroups `A, B`, the kernel of the addition map
   `a : A × B → X` is in canonical bijection with `A ∩ B`.
2. For any polarized lattice `(Λ, E)` and non-degenerate sublattice `A` with orthogonal
   complement `B = orthSublattice E A`:
   * `A ∩ B = {0}`,
   * `ker(ρ) = B`,
   * `x ∈ A + B ↔ ρ(x) ∈ ρ(A)`,
   * if `ρ` maps `Λ` onto all additive functionals `A^∨` (principal polarization), then
     every additive functional `f : A → ℤ` is realized by some `x ∈ Λ`, and two elements
     `x, y ∈ Λ` yield functionals congruent modulo `ρ(A)` iff `x - y ∈ A + B`.
3. For every `d ≥ 1`, on the principally polarized abelian surface `(ℤ^4, E_std)` with
   `Λ_{A_d}` of restricted polarization degree `d^2`:
   * `v ∈ Λ_{A_d} + Λ_{B_d} ↔ (d : Int) ∣ v.2.1 ∧ (d : Int) ∣ v.2.2.2`,
   * every `v ∈ ℤ^4` is congruent modulo `Λ_{A_d} + Λ_{B_d}` to a unique `repZ4 d p`
     with `p : Fin d × Fin d` (giving exact isogeny degree `d^2 = deg(φ_{H|_{A_d}})`).
4. For every `d ≥ 2`, on the non-principally polarized surface `(ℤ^4, d · E_std)` with
   split sublattice `Λ_A = ℤ^2 × {0}`:
   * `Λ_A + Λ_B = ℤ^4` (so `deg(a) = 1`),
   * whereas the dual functional `(x₁, y₁, 0, 0) ↦ y₁` on `Λ_A` is not in the image of
     `a ↦ scaledSymplectic d a _` (showing `deg(φ_{H|_A}) = d^2 > 1 = deg(a)`). -/
theorem main :
    (∀ (X : Type) [AddCommGroup X] (A B : AddSubpred X),
      Nonempty (Bijection
        { p : {x : X // A.mem x} × {y : X // B.mem y} // p.1.val + p.2.val = 0 }
        { x : X // A.mem x ∧ B.mem x })) ∧
    (∀ (Λ : Type) [AddCommGroup Λ] (E : AlternatingForm Λ) (A : AddSubpred Λ),
      IsNonDegenerateOn E A →
      (∀ x, A.mem x → orthSublattice E A x → x = 0) ∧
      (∀ x, (restrictForm E A x = fun _ => 0) ↔ orthSublattice E A x) ∧
      (∀ x, sumSublattice A (orthSublattice E A) x ↔
        InPolarizationImage E A (restrictForm E A x)) ∧
      ((∀ f, IsAdditiveOn A f → ∃ x, restrictForm E A x = f) →
        (∀ f, IsAdditiveOn A f → ∃ x, restrictForm E A x = f ∧
          (InPolarizationImage E A f ↔ sumSublattice A (orthSublattice E A) x)) ∧
        (∀ x y, InPolarizationImage E A (fun a => restrictForm E A x a - restrictForm E A y a) ↔
          sumSublattice A (orthSublattice E A) (x - y)))) ∧
    (∀ (d : Nat), 0 < d →
      (∀ v : Z4, sumAdBd d v ↔ ((d : Int) ∣ v.2.1 ∧ (d : Int) ∣ v.2.2.2)) ∧
      (∀ v : Z4, ∃ p : Fin d × Fin d, sumAdBd d (z4Add v (z4Neg (repZ4 d p)))) ∧
      (∀ p q : Fin d × Fin d, sumAdBd d (z4Add (repZ4 d p) (z4Neg (repZ4 d q))) → p = q)) ∧
    (∀ (d : Nat), 2 ≤ d →
      (∀ v : Z4, ∃ a b, splitSublatticeA a ∧ orthSplitA d b ∧ z4Add a b = v) ∧
      ¬ ∃ a : Z4, splitSublatticeA a ∧ ∀ x : Z4, splitSublatticeA x → scaledSymplectic d x a = x.2.1) := by
  sorry

end OMA.S_mo_505913
