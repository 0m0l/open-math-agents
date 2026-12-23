import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_350719

/-!
# MathOverflow 350719: Extended Double 2-Cocycle Conditions and Double 2-Cohomology

Reference: <https://mathoverflow.net/questions/350719>

Given a group `G` and an abelian coefficient group `M` (written additively, representing `U(1)`
or a general trivial `G`-module), the extended double 2-cocycle conditions on a map
`F : G × G × G × G → M` are:
- **Eq. (1)**: `F(A, B, α, β) - F(AC⁻¹, BC⁻¹, αγ⁻¹, βγ⁻¹) = F(A, C, α, γ) - F(B, C, β, γ)`,
- **Eq. (2)**: `F(A, B, α, β) - F(AC⁻¹, Bγ⁻¹, αC⁻¹, βγ⁻¹) = F(A, B, C, γ) - F(α, β, C, γ)`.

We formalize the complete mathematical structure behind Eq. (1) and Eq. (2):
1. Explicit bijections (`Equiv`) identifying shift 2-cocycles `ω(u, v) - ω(uw⁻¹, vw⁻¹) = ω(u, w) - ω(v, w)`
   with standard homogeneous 2-cocycles `μ(a, b, c)` and standard inhomogeneous bar 2-cocycles `c(x, y)`.
2. Transpose involution duality: Eq. (1) states that `(u, v) ↦ F(u.1, v.1, u.2, v.2)` is a shift
   2-cocycle on `G × G`, while Eq. (2) is equivalent to `F ∘ τ` satisfying Eq. (1) where
   `τ(A, B, α, β) = (A, α, B, β)`. Thus double 2-cocycles form a `ℤ/2`-invariant subgroup
   `Z²_dbl(G, M) = Z²_(1)(G, M) ∩ Z²_(2)(G, M)`, and the resulting double 2-cohomology group
   `H²_dbl(G, M) = Z²_dbl(G, M) / (B²_(1)(G, M) ∩ B²_(2)(G, M))` injects into
   `H²(G × G, M) × H²(G × G, M)`.
3. Universal antisymmetric bihomomorphism construction: for every group `G`, abelian group `M`,
   and bihomomorphism `φ : G × G → M`, `F_φ(A, B, α, β) := φ(AB⁻¹, β) - φ(αβ⁻¹, B)` satisfies
   both Eq. (1) and Eq. (2), and its commutator invariant detects non-trivial cohomology classes.
4. Non-degenerate positive witness on `G = M = ℤ/3ℤ`: `F_φ` for `φ(x, y) = x·y mod 3` is a double
   2-cocycle representing a strictly non-zero class in `H²_dbl(ℤ/3ℤ, ℤ/3ℤ)` and `H²((ℤ/3ℤ)², ℤ/3ℤ)`.
5. Non-degenerate separation witness on `G = M = ℤ/3ℤ`: `(A, B, α, β) ↦ (A - B)·β mod 3` satisfies
   Eq. (1) while failing Eq. (2).
-/

/-! ## Minimal Group & Abelian Group Structures -/

/-- A group `(G, 1, *, ⁻¹)`. -/
structure Grp where
  Carrier : Type
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  mul_left_inv : ∀ x, mul (inv x) x = one
  mul_right_inv : ∀ x, mul x (inv x) = one

/-- Direct product group `G × H`. -/
def prodGrp (G H : Grp) : Grp where
  Carrier := G.Carrier × H.Carrier
  one := (G.one, H.one)
  mul x y := (G.mul x.1 y.1, H.mul x.2 y.2)
  inv x := (G.inv x.1, H.inv x.2)
  mul_assoc _ _ _ := Prod.ext (G.mul_assoc _ _ _) (H.mul_assoc _ _ _)
  one_mul _ := Prod.ext (G.one_mul _) (H.one_mul _)
  mul_one _ := Prod.ext (G.mul_one _) (H.mul_one _)
  mul_left_inv _ := Prod.ext (G.mul_left_inv _) (H.mul_left_inv _)
  mul_right_inv _ := Prod.ext (G.mul_right_inv _) (H.mul_right_inv _)

/-- An abelian group `(M, 0, +, -)` written additively. -/
structure AbGrp where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_left_neg : ∀ x, add (neg x) x = zero
  add_comm : ∀ x y, add x y = add y x

/-- Subtraction `x - y := x + (-y)` in an additive abelian group `M`. -/
def AbGrp.sub (M : AbGrp) (x y : M.Carrier) : M.Carrier :=
  M.add x (M.neg y)

/-! ## Standard Group 2-Cocycles (Shift, Homogeneous, Bar) and 2-Cohomology -/

/-- Shift (right-quotient) 2-cocycle condition on a group `Γ`:
`ω(u, v) - ω(u w⁻¹, v w⁻¹) = ω(u, w) - ω(v, w)`. -/
def IsShift2Cocycle (Γ : Grp) (M : AbGrp)
    (ω : Γ.Carrier → Γ.Carrier → M.Carrier) : Prop :=
  ∀ u v w : Γ.Carrier,
    M.sub (ω u v) (ω (Γ.mul u (Γ.inv w)) (Γ.mul v (Γ.inv w))) =
      M.sub (ω u w) (ω v w)

/-- Homogeneous 2-cocycle condition on a group `Γ`:
right-translation invariance `μ(ad, bd, cd) = μ(a, b, c)` and
`(μ(b, c, d) + μ(a, b, d)) - (μ(a, c, d) + μ(a, b, c)) = 0`. -/
def IsHom2Cocycle (Γ : Grp) (M : AbGrp)
    (μ : Γ.Carrier → Γ.Carrier → Γ.Carrier → M.Carrier) : Prop :=
  (∀ a b c d : Γ.Carrier, μ (Γ.mul a d) (Γ.mul b d) (Γ.mul c d) = μ a b c) ∧
  (∀ a b c d : Γ.Carrier,
    M.add (μ b c d) (μ a b d) = M.add (μ a c d) (μ a b c))

/-- Standard inhomogeneous bar 2-cocycle condition on a group `Γ`:
`c(y, z) + c(x, yz) = c(xy, z) + c(x, y)`. -/
def IsBar2Cocycle (Γ : Grp) (M : AbGrp)
    (c : Γ.Carrier → Γ.Carrier → M.Carrier) : Prop :=
  ∀ x y z : Γ.Carrier,
    M.add (c y z) (c x (Γ.mul y z)) = M.add (c (Γ.mul x y) z) (c x y)

/-- Type of shift 2-cocycles `Z²_shift(Γ, M)`. -/
def Shift2Cocycle (Γ : Grp) (M : AbGrp) : Type :=
  { ω : Γ.Carrier → Γ.Carrier → M.Carrier // IsShift2Cocycle Γ M ω }

/-- Type of homogeneous 2-cocycles `Z²_hom(Γ, M)`. -/
def Hom2Cocycle (Γ : Grp) (M : AbGrp) : Type :=
  { μ : Γ.Carrier → Γ.Carrier → Γ.Carrier → M.Carrier // IsHom2Cocycle Γ M μ }

/-- Type of inhomogeneous bar 2-cocycles `Z²_bar(Γ, M)`. -/
def Bar2Cocycle (Γ : Grp) (M : AbGrp) : Type :=
  { c : Γ.Carrier → Γ.Carrier → M.Carrier // IsBar2Cocycle Γ M c }

/-- Shift 2-coboundary induced by a 1-cochain `f : Γ → M`:
`δf(u, v) = (f(u v⁻¹) + f(v)) - f(u)`. -/
def shiftCoboundary (Γ : Grp) (M : AbGrp) (f : Γ.Carrier → M.Carrier) :
    Γ.Carrier → Γ.Carrier → M.Carrier :=
  fun u v => M.sub (M.add (f (Γ.mul u (Γ.inv v))) (f v)) (f u)

/-- Predicate that `ω` is a shift 2-coboundary. -/
def IsShift2Coboundary (Γ : Grp) (M : AbGrp)
    (ω : Γ.Carrier → Γ.Carrier → M.Carrier) : Prop :=
  ∃ f : Γ.Carrier → M.Carrier, ∀ u v, ω u v = shiftCoboundary Γ M f u v

/-- Cohomologous relation on `Shift2Cocycle Γ M`. -/
def ShiftCohomRel (Γ : Grp) (M : AbGrp) (ω₁ ω₂ : Shift2Cocycle Γ M) : Prop :=
  IsShift2Coboundary Γ M (fun u v => M.sub (ω₁.1 u v) (ω₂.1 u v))

/-- Second group cohomology `H²(Γ, M)` via shift 2-cocycles. -/
def ShiftH2 (Γ : Grp) (M : AbGrp) : Type :=
  Quot (ShiftCohomRel Γ M)

/-! ## Extended Double 2-Cocycle Conditions Eq. (1) & Eq. (2) -/

/-- A 4-variable cochain `F : G⁴ → M`. -/
abbrev Cochain4 (G : Grp) (M : AbGrp) : Type :=
  G.Carrier → G.Carrier → G.Carrier → G.Carrier → M.Carrier

/-- **Eq. (1)** from MathOverflow 350719:
`F(A, B, α, β) - F(AC⁻¹, BC⁻¹, αγ⁻¹, βγ⁻¹) = F(A, C, α, γ) - F(B, C, β, γ)`. -/
def IsEq1 (G : Grp) (M : AbGrp) (F : Cochain4 G M) : Prop :=
  ∀ A B C α β γ : G.Carrier,
    M.sub (F A B α β)
          (F (G.mul A (G.inv C)) (G.mul B (G.inv C)) (G.mul α (G.inv γ)) (G.mul β (G.inv γ))) =
      M.sub (F A C α γ) (F B C β γ)

/-- **Eq. (2)** from MathOverflow 350719:
`F(A, B, α, β) - F(AC⁻¹, Bγ⁻¹, αC⁻¹, βγ⁻¹) = F(A, B, C, γ) - F(α, β, C, γ)`. -/
def IsEq2 (G : Grp) (M : AbGrp) (F : Cochain4 G M) : Prop :=
  ∀ A B C α β γ : G.Carrier,
    M.sub (F A B α β)
          (F (G.mul A (G.inv C)) (G.mul B (G.inv γ)) (G.mul α (G.inv C)) (G.mul β (G.inv γ))) =
      M.sub (F A B C γ) (F α β C γ)

/-- Combined extended double 2-cocycle condition: both Eq. (1) and Eq. (2). -/
def IsDouble2Cocycle (G : Grp) (M : AbGrp) (F : Cochain4 G M) : Prop :=
  IsEq1 G M F ∧ IsEq2 G M F

/-- Transpose involution `τ` swapping the middle two arguments: `(F ∘ τ)(A, B, α, β) = F(A, α, B, β)`. -/
def transpose4 {G : Grp} {M : AbGrp} (F : Cochain4 G M) : Cochain4 G M :=
  fun A B α β => F A α B β

/-- View `F : G⁴ → M` as a 2-cochain on `G × G` along Eq. (1): `((A, α), (B, β)) ↦ F(A, B, α, β)`. -/
def toShift1 {G : Grp} {M : AbGrp} (F : Cochain4 G M) :
    (prodGrp G G).Carrier → (prodGrp G G).Carrier → M.Carrier :=
  fun u v => F u.1 v.1 u.2 v.2

/-- View `F : G⁴ → M` as a 2-cochain on `G × G` along Eq. (2): `((A, B), (α, β)) ↦ F(A, B, α, β)`. -/
def toShift2 {G : Grp} {M : AbGrp} (F : Cochain4 G M) :
    (prodGrp G G).Carrier → (prodGrp G G).Carrier → M.Carrier :=
  fun u v => F u.1 u.2 v.1 v.2

/-- Type of double 2-cocycles `Z²_dbl(G, M)`. -/
def Double2Cocycle (G : Grp) (M : AbGrp) : Type :=
  { F : Cochain4 G M // IsDouble2Cocycle G M F }

/-- A double 2-coboundary is a 4-cochain that is simultaneously a shift 2-coboundary
in both the Eq. (1) and Eq. (2) directions. -/
def IsDouble2Coboundary (G : Grp) (M : AbGrp) (F : Cochain4 G M) : Prop :=
  IsShift2Coboundary (prodGrp G G) M (toShift1 F) ∧
  IsShift2Coboundary (prodGrp G G) M (toShift2 F)

/-- Double cohomologous relation on `Double2Cocycle G M`. -/
def DoubleCohomRel (G : Grp) (M : AbGrp) (F₁ F₂ : Double2Cocycle G M) : Prop :=
  IsDouble2Coboundary G M (fun A B α β => M.sub (F₁.1 A B α β) (F₂.1 A B α β))

/-- Double 2-cohomology group `H²_dbl(G, M) = Z²_dbl(G, M) / B²_dbl(G, M)`. -/
def DoubleH2 (G : Grp) (M : AbGrp) : Type :=
  Quot (DoubleCohomRel G M)

/-! ## Universal Antisymmetric Bihomomorphism Construction -/

/-- A bihomomorphism `φ : G × G → M` (group homomorphism in each variable separately). -/
structure Bihom (G : Grp) (M : AbGrp) where
  toFun : G.Carrier → G.Carrier → M.Carrier
  map_mul_left : ∀ x y z, toFun (G.mul x y) z = M.add (toFun x z) (toFun y z)
  map_mul_right : ∀ x y z, toFun x (G.mul y z) = M.add (toFun x y) (toFun x z)

/-- Universal antisymmetric double 2-cocycle associated to any bihomomorphism `φ : G × G → M`:
`F_φ(A, B, α, β) := φ(AB⁻¹, β) - φ(αβ⁻¹, B)`. -/
def antisymDouble {G : Grp} {M : AbGrp} (φ : Bihom G M) : Cochain4 G M :=
  fun A B α β => M.sub (φ.toFun (G.mul A (G.inv B)) β) (φ.toFun (G.mul α (G.inv β)) B)

/-! ## Concrete Non-Degenerate Witness Objects (`G = M = ℤ/3ℤ`) -/

/-- The cyclic group `ℤ/3ℤ` on `Fin 3`. -/
def z3Grp : Grp where
  Carrier := Fin 3
  one := ⟨0, by omega⟩
  mul x y := ⟨(x.1 + y.1) % 3, Nat.mod_lt _ (by omega)⟩
  inv x := ⟨(3 - x.1) % 3, Nat.mod_lt _ (by omega)⟩
  mul_assoc x y z := Fin.ext (by dsimp; omega)
  one_mul x := Fin.ext (by dsimp; omega)
  mul_one x := Fin.ext (by dsimp; omega)
  mul_left_inv x := Fin.ext (by dsimp; omega)
  mul_right_inv x := Fin.ext (by dsimp; omega)

/-- The additive abelian group `ℤ/3ℤ` on `Fin 3`. -/
def z3AbGrp : AbGrp where
  Carrier := Fin 3
  zero := ⟨0, by omega⟩
  add x y := ⟨(x.1 + y.1) % 3, Nat.mod_lt _ (by omega)⟩
  neg x := ⟨(3 - x.1) % 3, Nat.mod_lt _ (by omega)⟩
  add_assoc x y z := Fin.ext (by dsimp; omega)
  zero_add x := Fin.ext (by dsimp; omega)
  add_zero x := Fin.ext (by dsimp; omega)
  add_left_neg x := Fin.ext (by dsimp; omega)
  add_comm x y := Fin.ext (by dsimp; omega)

/-- Multiplication bihomomorphism `(x, y) ↦ x · y mod 3` on `ℤ/3ℤ`. -/
def z3MulBihom : Bihom z3Grp z3AbGrp where
  toFun x y := ⟨(x.1 * y.1) % 3, Nat.mod_lt _ (by omega)⟩
  map_mul_left x y z := Fin.ext (by
    dsimp [z3Grp, z3AbGrp]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.add_mul, Nat.add_mod])
  map_mul_right x y z := Fin.ext (by
    dsimp [z3Grp, z3AbGrp]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add, Nat.add_mod])

/-- Single-cup cochain `(A, B, α, β) ↦ (A - B) · β mod 3` on `ℤ/3ℤ`:
satisfies Eq. (1) but fails Eq. (2). -/
def z3SingleCup : Cochain4 z3Grp z3AbGrp :=
  fun A B _ β => z3MulBihom.toFun (z3Grp.mul A (z3Grp.inv B)) β

/-! ## Main Theorem -/

/-- **Main Theorem (MathOverflow 350719 — Structure of Extended Double 2-Cocycles)**:
1. **Equivalence with Standard Group 2-Cocycles**: For any group `Γ` and abelian group `M`,
   there exist explicit bijections `Shift2Cocycle Γ M ≃ Hom2Cocycle Γ M` and
   `Shift2Cocycle Γ M ≃ Bar2Cocycle Γ M`.
2. **Transpose Duality, Closure, and Double 2-Cohomology Embedding**: For any group `G` and
   abelian group `M`:
   - `IsEq1 G M F ↔ IsShift2Cocycle (prodGrp G G) M (toShift1 F)`,
   - `IsEq2 G M F ↔ IsEq1 G M (transpose4 F)`,
   - `IsDouble2Cocycle G M` is closed under `0`, pointwise `+`, pointwise `-`, and `transpose4`,
   - There exists an injective forgetful map
     `π : DoubleH2 G M → ShiftH2 (prodGrp G G) M × ShiftH2 (prodGrp G G) M`.
3. **Universal Antisymmetric Bihomomorphism Construction & Commutator Invariant**:
   For any group `G`, abelian group `M`, and bihomomorphism `φ : G × G → M`,
   `antisymDouble φ` satisfies `IsDouble2Cocycle G M (antisymDouble φ)`. Moreover, whenever `G` is
   abelian, any shift 2-coboundary `ω` on `G × G` satisfies `ω(uv, v) = ω(vu, u)` for all `u, v`,
   i.e., its bar commutator vanishes.
4. **Non-Degenerate Positive Witness (`ℤ/3ℤ`)**:
   `antisymDouble z3MulBihom` is a double 2-cocycle on `ℤ/3ℤ` with `ℤ/3ℤ` coefficients that is
   NOT a shift 2-coboundary along Eq. (1) (nor a double 2-coboundary), witnessing a non-trivial
   class in `H²_dbl(ℤ/3ℤ, ℤ/3ℤ)`.
5. **Non-Degenerate Separation Witness (`ℤ/3ℤ`)**:
   `z3SingleCup` satisfies Eq. (1) while failing Eq. (2), showing Eq. (2) imposes a genuine
   additional constraint beyond Eq. (1). -/
theorem main :
    -- (1) Explicit bijections Shift2Cocycle ≃ Hom2Cocycle and Shift2Cocycle ≃ Bar2Cocycle
    (∀ (Γ : Grp) (M : AbGrp),
      Nonempty (Shift2Cocycle Γ M ≃ Hom2Cocycle Γ M) ∧
      Nonempty (Shift2Cocycle Γ M ≃ Bar2Cocycle Γ M)) ∧
    -- (2) Transpose duality, subgroup closure, and injective embedding of H²_dbl(G, M)
    (∀ (G : Grp) (M : AbGrp),
      (∀ F : Cochain4 G M, IsEq1 G M F ↔ IsShift2Cocycle (prodGrp G G) M (toShift1 F)) ∧
      (∀ F : Cochain4 G M, IsEq2 G M F ↔ IsEq1 G M (transpose4 F)) ∧
      IsDouble2Cocycle G M (fun _ _ _ _ => M.zero) ∧
      (∀ F₁ F₂ : Cochain4 G M,
        IsDouble2Cocycle G M F₁ → IsDouble2Cocycle G M F₂ →
          IsDouble2Cocycle G M (fun A B α β => M.add (F₁ A B α β) (F₂ A B α β))) ∧
      (∀ F : Cochain4 G M,
        IsDouble2Cocycle G M F →
          IsDouble2Cocycle G M (fun A B α β => M.neg (F A B α β))) ∧
      (∀ F : Cochain4 G M,
        IsDouble2Cocycle G M F → IsDouble2Cocycle G M (transpose4 F)) ∧
      (∃ π : DoubleH2 G M → ShiftH2 (prodGrp G G) M × ShiftH2 (prodGrp G G) M,
        Function.Injective π)) ∧
    -- (3) Universal antisymmetric double 2-cocycle & abelian commutator obstruction
    ((∀ (G : Grp) (M : AbGrp) (φ : Bihom G M),
        IsDouble2Cocycle G M (antisymDouble φ)) ∧
     (∀ (Γ : Grp) (M : AbGrp) (ω : Γ.Carrier → Γ.Carrier → M.Carrier),
        (∀ x y : Γ.Carrier, Γ.mul x y = Γ.mul y x) →
        IsShift2Coboundary Γ M ω →
        ∀ x y : Γ.Carrier, ω (Γ.mul x y) y = ω (Γ.mul y x) x)) ∧
    -- (4) Non-degenerate positive witness: non-trivial class in H²_dbl(ℤ/3ℤ, ℤ/3ℤ)
    (IsDouble2Cocycle z3Grp z3AbGrp (antisymDouble z3MulBihom) ∧
      ¬ IsShift2Coboundary (prodGrp z3Grp z3Grp) z3AbGrp (toShift1 (antisymDouble z3MulBihom)) ∧
      ¬ IsDouble2Coboundary z3Grp z3AbGrp (antisymDouble z3MulBihom)) ∧
    -- (5) Non-degenerate separation witness: Eq. (1) holds while Eq. (2) fails
    (IsEq1 z3Grp z3AbGrp z3SingleCup ∧ ¬ IsEq2 z3Grp z3AbGrp z3SingleCup) := by
  sorry

end OMA.S_mo_350719
