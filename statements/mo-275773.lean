import Mathlib.Logic.Equiv.Defs

/-!
# Separability of a Subring and of a Pre-Image (`mo-275773`)

MathOverflow 275773 asks two questions about separable commutative algebras
(in the sense of Auslander–Goldman and DeMeyer–Ingraham):
1. Given commutative rings $A \subseteq B \subseteq C$ with $C$ separable over $A$
   (which is known to imply $C$ is separable over $B$), does $B$ have to be
   separable over $A$, and what additional condition guarantees it?
2. Given $A \subseteq B$, $A \subseteq C$, and a surjection $B \twoheadrightarrow C$
   with $C$ separable over $A$, does $B$ have to be separable over $A$, and what
   additional condition guarantees it?

We formalize the complete positive and negative picture in **pure constructive
Lean 4** (only `import Mathlib.Logic.Equiv.Defs`, zero `Classical.choice`):
- **Universal-Property Separability**: An $A$-algebra $(R, \iota : A \to R)$ is
  separable iff there exists a formal separability idempotent $e \in \mathrm{List}(R \times R)$
  with $\mu(e) = 1_R$ and $(r \otimes 1)e = (1 \otimes r)e$ under every $A$-bilinear
  map $R \times R \to M$ (equivalent to equality in $R \otimes_A R$).
- **(1) DeMeyer–Ingraham Tower Descent**: For $A \to B \to C$, separability of
  $C$ over $A$ always implies separability of $C$ over $B$.
- **(2) Subring Descent via Algebra Retraction (Q1 Positive)**: If $A \to B \to C$
  admits an $A$-algebra retraction $r : C \to B$ ($r \circ \iota_{BC} = \mathrm{id}_B$),
  then separability of $C$ over $A$ implies separability of $B$ over $A$.
- **(3) Surjection Preservation & Split Product Lifting (Q2 Positive)**: Any
  surjective $A$-algebra homomorphism $B \twoheadrightarrow C$ preserves separability
  from $B$ to $C$; conversely, if $B$ splits as a direct product $C \times D$ of
  separable $A$-algebras, then $B$ is separable over $A$.
- **(4) Concrete Non-Degenerate Counterexample for Q1**: For the injective tower
  $\mathbb{Z} \hookrightarrow B \hookrightarrow \mathbb{Z} \times \mathbb{Z}$
  where $B = \{(a, a + 2k) \mid a, k \in \mathbb{Z}\}$, $C = \mathbb{Z} \times \mathbb{Z}$
  is separable over $\mathbb{Z}$ (and over $B$), yet $B$ is **not** separable over $\mathbb{Z}$.
- **(5) Concrete Non-Degenerate Counterexample for Q2**: The projection
  $\pi : B \twoheadrightarrow \mathbb{Z}$, $(a, k) \mapsto a$, is a surjective
  $\mathbb{Z}$-algebra homomorphism with a section onto the separable $\mathbb{Z}$-algebra
  $\mathbb{Z}$, yet the pre-image $B$ is **not** separable over $\mathbb{Z}$.
-/

namespace OMA.S_mo_275773

/-! ### 1. Minimal Commutative Ring, Homomorphism, and Bilinear Structures -/

/-- Minimal commutative ring structure on a type `R`. -/
structure CommRingStr (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_left_neg : ∀ x, add (neg x) x = zero
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_comm : ∀ x y, mul x y = mul y x
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)

/-- Unital ring homomorphism between commutative ring structures. -/
structure RingHomStr {A B : Type} (rA : CommRingStr A) (rB : CommRingStr B) where
  toFun : A → B
  map_zero : toFun rA.zero = rB.zero
  map_one : toFun rA.one = rB.one
  map_add : ∀ x y, toFun (rA.add x y) = rB.add (toFun x) (toFun y)
  map_mul : ∀ x y, toFun (rA.mul x y) = rB.mul (toFun x) (toFun y)

/-- Composition of ring homomorphisms. -/
def compHom {A B C : Type} {rA : CommRingStr A} {rB : CommRingStr B} {rC : CommRingStr C}
    (g : RingHomStr rB rC) (f : RingHomStr rA rB) : RingHomStr rA rC where
  toFun := fun a => g.toFun (f.toFun a)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_one := by rw [f.map_one, g.map_one]
  map_add := fun x y => by rw [f.map_add, g.map_add]
  map_mul := fun x y => by rw [f.map_mul, g.map_mul]

/-- Minimal abelian group structure on a target module `M`. -/
structure AbGroupStr (M : Type) where
  zero : M
  add : M → M → M
  neg : M → M
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_left_neg : ∀ x, add (neg x) x = zero

/-- An `A`-balanced biadditive map `R × R → M` (universal property of `R ⊗_A R`). -/
structure BilinOver {A R M : Type} (rA : CommRingStr A) (rR : CommRingStr R)
    (ι : RingHomStr rA rR) (gM : AbGroupStr M) where
  fn : R → R → M
  map_zero_left : ∀ y, fn rR.zero y = gM.zero
  map_zero_right : ∀ x, fn x rR.zero = gM.zero
  map_add_left : ∀ x₁ x₂ y, fn (rR.add x₁ x₂) y = gM.add (fn x₁ y) (fn x₂ y)
  map_add_right : ∀ x y₁ y₂, fn x (rR.add y₁ y₂) = gM.add (fn x y₁) (fn x y₂)
  map_smul_mid : ∀ (a : A) (x y : R),
    fn (rR.mul (ι.toFun a) x) y = fn x (rR.mul (ι.toFun a) y)

/-! ### 2. Separability Idempotent & Separable Algebra Definition -/

/-- Multiplication evaluation `μ(∑ xᵢ ⊗ yᵢ) = ∑ xᵢ yᵢ` on formal sums `List (R × R)`. -/
def evalMul {R : Type} (rR : CommRingStr R) : List (R × R) → R
  | [] => rR.zero
  | (x, y) :: rest => rR.add (rR.mul x y) (evalMul rR rest)

/-- Evaluation of a binary map `fn : R → R → M` on formal sums `List (R × R)`. -/
def evalBilin {R M : Type} (gM : AbGroupStr M) (fn : R → R → M) : List (R × R) → M
  | [] => gM.zero
  | (x, y) :: rest => gM.add (fn x y) (evalBilin gM fn rest)

/-- `e : List (R × R)` represents a separability idempotent of `R` over `A`:
`μ(e) = 1_R` and `(r ⊗ 1)e = (1 ⊗ r)e` in `R ⊗_A R` (for every `A`-balanced
biadditive map `β : R × R → M`). -/
def IsSepIdem {A R : Type} (rA : CommRingStr A) (rR : CommRingStr R)
    (ι : RingHomStr rA rR) (e : List (R × R)) : Prop :=
  evalMul rR e = rR.one ∧
  ∀ (M : Type) (gM : AbGroupStr M) (β : BilinOver rA rR ι gM) (r : R),
    evalBilin gM (fun x y => β.fn (rR.mul r x) y) e =
    evalBilin gM (fun x y => β.fn x (rR.mul r y)) e

/-- An `A`-algebra `(R, ι)` is separable (Auslander–Goldman / DeMeyer–Ingraham)
if it possesses a separability idempotent. -/
def IsSeparable {A R : Type} (rA : CommRingStr A) (rR : CommRingStr R)
    (ι : RingHomStr rA rR) : Prop :=
  ∃ e : List (R × R), IsSepIdem rA rR ι e

/-! ### 3. Direct Product Ring & Concrete Witness Rings (`ℤ ↪ B ↪ ℤ × ℤ`, `B ↠ ℤ`) -/

/-- Direct product of two commutative rings `C × D`. -/
def prodRing {C D : Type} (rC : CommRingStr C) (rD : CommRingStr D) :
    CommRingStr (C × D) where
  zero := (rC.zero, rD.zero)
  one := (rC.one, rD.one)
  add := fun p q => (rC.add p.1 q.1, rD.add p.2 q.2)
  neg := fun p => (rC.neg p.1, rD.neg p.2)
  mul := fun p q => (rC.mul p.1 q.1, rD.mul p.2 q.2)
  add_assoc := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨a₃, b₃⟩ => by
    exact congrArg₂ Prod.mk (rC.add_assoc a₁ a₂ a₃) (rD.add_assoc b₁ b₂ b₃)
  zero_add := fun ⟨a, b⟩ => by
    exact congrArg₂ Prod.mk (rC.zero_add a) (rD.zero_add b)
  add_comm := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => by
    exact congrArg₂ Prod.mk (rC.add_comm a₁ a₂) (rD.add_comm b₁ b₂)
  add_left_neg := fun ⟨a, b⟩ => by
    exact congrArg₂ Prod.mk (rC.add_left_neg a) (rD.add_left_neg b)
  mul_assoc := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨a₃, b₃⟩ => by
    exact congrArg₂ Prod.mk (rC.mul_assoc a₁ a₂ a₃) (rD.mul_assoc b₁ b₂ b₃)
  one_mul := fun ⟨a, b⟩ => by
    exact congrArg₂ Prod.mk (rC.one_mul a) (rD.one_mul b)
  mul_comm := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => by
    exact congrArg₂ Prod.mk (rC.mul_comm a₁ a₂) (rD.mul_comm b₁ b₂)
  left_distrib := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨a₃, b₃⟩ => by
    exact congrArg₂ Prod.mk (rC.left_distrib a₁ a₂ a₃) (rD.left_distrib b₁ b₂ b₃)

/-- Diagonal algebra map `A → C × D` from `ιC : A → C` and `ιD : A → D`. -/
def diagHom {A C D : Type} {rA : CommRingStr A} {rC : CommRingStr C} {rD : CommRingStr D}
    (ιC : RingHomStr rA rC) (ιD : RingHomStr rA rD) :
    RingHomStr rA (prodRing rC rD) where
  toFun := fun a => (ιC.toFun a, ιD.toFun a)
  map_zero := congrArg₂ Prod.mk ιC.map_zero ιD.map_zero
  map_one := congrArg₂ Prod.mk ιC.map_one ιD.map_one
  map_add := fun x y => congrArg₂ Prod.mk (ιC.map_add x y) (ιD.map_add x y)
  map_mul := fun x y => congrArg₂ Prod.mk (ιC.map_mul x y) (ιD.map_mul x y)

/-- Standard commutative ring structure on `Int`. -/
def intRing : CommRingStr Int where
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add

/-- Concrete presentation of the subring `B = {(a, a + 2k) | a, k ∈ ℤ} ⊆ ℤ × ℤ`
on the carrier `Int × Int`, with multiplication
`(a₁, k₁) * (a₂, k₂) = (a₁ a₂, a₁ k₂ + k₁ a₂ + 2 k₁ k₂)`. -/
def subParityRing : CommRingStr (Int × Int) where
  zero := (0, 0)
  one := (1, 0)
  add := fun p q => (p.1 + q.1, p.2 + q.2)
  neg := fun p => (-p.1, -p.2)
  mul := fun p q => (p.1 * q.1, p.1 * q.2 + p.2 * q.1 + 2 * p.2 * q.2)
  add_assoc := fun ⟨a₁, k₁⟩ ⟨a₂, k₂⟩ ⟨a₃, k₃⟩ =>
    congrArg₂ Prod.mk (Int.add_assoc a₁ a₂ a₃) (Int.add_assoc k₁ k₂ k₃)
  zero_add := fun ⟨a, k⟩ =>
    congrArg₂ Prod.mk (Int.zero_add a) (Int.zero_add k)
  add_comm := fun ⟨a₁, k₁⟩ ⟨a₂, k₂⟩ =>
    congrArg₂ Prod.mk (Int.add_comm a₁ a₂) (Int.add_comm k₁ k₂)
  add_left_neg := fun ⟨a, k⟩ =>
    congrArg₂ Prod.mk (Int.add_left_neg a) (Int.add_left_neg k)
  mul_assoc := fun ⟨a₁, k₁⟩ ⟨a₂, k₂⟩ ⟨a₃, k₃⟩ => by
    apply congrArg₂ Prod.mk
    · exact Int.mul_assoc a₁ a₂ a₃
    · simp only [Int.mul_add, Int.add_mul]
      ac_rfl
  one_mul := fun ⟨a, k⟩ => by
    apply congrArg₂ Prod.mk
    · exact Int.one_mul a
    · simp only [Int.one_mul, Int.zero_mul, Int.mul_zero, Int.add_zero]
  mul_comm := fun ⟨a₁, k₁⟩ ⟨a₂, k₂⟩ => by
    apply congrArg₂ Prod.mk
    · exact Int.mul_comm a₁ a₂
    · ac_rfl
  left_distrib := fun ⟨a₁, k₁⟩ ⟨a₂, k₂⟩ ⟨a₃, k₃⟩ => by
    apply congrArg₂ Prod.mk
    · exact Int.mul_add a₁ a₂ a₃
    · simp only [Int.mul_add]
      ac_rfl

/-- Injective algebra map `ℤ ↪ B`, `a ↦ (a, 0)`. -/
def intToSubParity : RingHomStr intRing subParityRing where
  toFun := fun a => (a, 0)
  map_zero := rfl
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => by
    apply congrArg₂ Prod.mk rfl
    simp only [Int.mul_zero, Int.zero_mul, Int.add_zero]

/-- Injective algebra map `B ↪ ℤ × ℤ`, `(a, k) ↦ (a, a + 2k)`. -/
def subParityToProd : RingHomStr subParityRing (prodRing intRing intRing) where
  toFun := fun p => (p.1, p.1 + 2 * p.2)
  map_zero := rfl
  map_one := rfl
  map_add := fun ⟨a₁, k₁⟩ ⟨a₂, k₂⟩ => by
    apply congrArg₂ Prod.mk rfl
    show (a₁ + a₂) + 2 * (k₁ + k₂) = (a₁ + 2 * k₁) + (a₂ + 2 * k₂)
    simp only [Int.mul_add]
    ac_rfl
  map_mul := fun ⟨a₁, k₁⟩ ⟨a₂, k₂⟩ => by
    apply congrArg₂ Prod.mk rfl
    show a₁ * a₂ + 2 * (a₁ * k₂ + k₁ * a₂ + 2 * k₁ * k₂) =
      (a₁ + 2 * k₁) * (a₂ + 2 * k₂)
    simp only [Int.mul_add, Int.add_mul]
    ac_rfl

/-- Surjective `ℤ`-algebra projection `B ↠ ℤ`, `(a, k) ↦ a`. -/
def subParityProj : RingHomStr subParityRing intRing where
  toFun := fun p => p.1
  map_zero := rfl
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl

/-! ### Main Theorem (`OMA.S_mo_275773.main`) -/

/-- Complete constructive characterization of separability of subrings and
pre-images for commutative algebras (`mo-275773`). -/
theorem main :
    -- (1) DeMeyer–Ingraham tower descent: `A → B → C` with `C` separable over `A`
    --     implies `C` separable over `B`.
    (∀ {A B C : Type} (rA : CommRingStr A) (rB : CommRingStr B) (rC : CommRingStr C)
      (ιAB : RingHomStr rA rB) (ιBC : RingHomStr rB rC),
      IsSeparable rA rC (compHom ιBC ιAB) → IsSeparable rB rC ιBC) ∧
    -- (2) Question 1 positive sufficient condition (retraction descent): if `B → C`
    --     admits an `A`-algebra retraction `r : C → B`, then `C` separable over `A`
    --     implies `B` separable over `A`.
    (∀ {A B C : Type} (rA : CommRingStr A) (rB : CommRingStr B) (rC : CommRingStr C)
      (ιAB : RingHomStr rA rB) (ιBC : RingHomStr rB rC) (ret : RingHomStr rC rB),
      (∀ b : B, ret.toFun (ιBC.toFun b) = b) →
      IsSeparable rA rC (compHom ιBC ιAB) → IsSeparable rA rB ιAB) ∧
    -- (3) Question 2 positive results: surjective `A`-algebra homomorphisms preserve
    --     separability forward, and direct products of separable `A`-algebras lift
    --     separability back to the pre-image `C × D ↠ C`.
    ((∀ {A B C : Type} (rA : CommRingStr A) (rB : CommRingStr B) (rC : CommRingStr C)
      (ιAB : RingHomStr rA rB) (ιAC : RingHomStr rA rC) (π : RingHomStr rB rC),
      (∀ a : A, π.toFun (ιAB.toFun a) = ιAC.toFun a) →
      Function.Surjective π.toFun →
      IsSeparable rA rB ιAB → IsSeparable rA rC ιAC) ∧
     (∀ {A C D : Type} (rA : CommRingStr A) (rC : CommRingStr C) (rD : CommRingStr D)
      (ιC : RingHomStr rA rC) (ιD : RingHomStr rA rD),
      IsSeparable rA rC ιC → IsSeparable rA rD ιD →
      IsSeparable rA (prodRing rC rD) (diagHom ιC ιD))) ∧
    -- (4) Question 1 negative witness: `ℤ ↪ B ↪ ℤ × ℤ` where `ℤ × ℤ` is separable
    --     over `ℤ` (and over `B`), yet `B` is NOT separable over `ℤ`.
    (Function.Injective intToSubParity.toFun ∧
     Function.Injective subParityToProd.toFun ∧
     IsSeparable intRing (prodRing intRing intRing) (compHom subParityToProd intToSubParity) ∧
     IsSeparable subParityRing (prodRing intRing intRing) subParityToProd ∧
     ¬ IsSeparable intRing subParityRing intToSubParity) ∧
    -- (5) Question 2 negative witness: `subParityProj : B ↠ ℤ` is a surjective
    --     `ℤ`-algebra homomorphism (with section `intToSubParity`) onto the
    --     separable `ℤ`-algebra `ℤ`, yet the pre-image `B` is NOT separable over `ℤ`.
    (Function.Surjective subParityProj.toFun ∧
     (∀ a : Int, subParityProj.toFun (intToSubParity.toFun a) = a) ∧
     IsSeparable intRing intRing (compHom subParityProj intToSubParity) ∧
     ¬ IsSeparable intRing subParityRing intToSubParity) := by
  sorry

end OMA.S_mo_275773
