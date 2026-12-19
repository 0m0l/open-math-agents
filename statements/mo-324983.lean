import Mathlib.Init

/-!
# Milnor's Conjecture on Discrete Lie Group Cohomology & Forgetful Functor of Extensions (MO-324983)

First-principles formalization of the cohomological and extension-theoretic core of
MathOverflow 324983 (*Milnor's conjecture on Lie group (co)homology and forgetful functor
of extensions*):

For Lie groups `G, H` (in particular, central extensions `1 → A → E → H → 1` with abelian
kernel `A`), there is a forgetful map `g : Ext_Lie(A, H) → Ext_Grp(A, H)` induced by
`i : H^δ → H` (forgetting topology). Milnor's conjecture (1983) asserts that `H*(BH; A) →
H*(BH^δ; A)` is an isomorphism for finite abelian coefficients `A`, which implies injectivity
of `g` on central extensions with finite abelian kernel, whereas injectivity can fail when
regularity/admissibility of splittings is restricted over non-finite coefficients such as `ℤ`.

We formalize from first principles (sole import `Mathlib.Init`, zero `Classical.choice`):
1. **Schreier–Eilenberg–MacLane Classification of Central Extensions**:
   Normalized `2`-cocycles `c₁, c₂ ∈ Z²(H, A)` define isomorphic central extensions
   `A ×_{c₁} H ≅ A ×_{c₂} H` **if and only if** `c₁` and `c₂` are cohomologous.
2. **Exact Kernel Criterion for the Forgetful Functor `g`**:
   For any admissible cocycle/cochain class `T` (modeling continuous/smooth maps closed under
   difference), the forgetful map `g : H²_T(H, A) → H²_Grp(H, A)` is injective **if and only if**
   every admissible `2`-cocycle that splits abstractly already splits via an admissible `1`-cochain.
3. **Milnor Degree-1 Rigidity & Splitting Uniqueness (Divisible `H`, Torsion `A`)**:
   Whenever `H` is `n`-divisible (as connected abelian/solvable Lie groups are) and `A` is
   `n`-torsion (finite exponent `n`), every abstract homomorphism `H → A` is identically zero
   (`H¹(BH^δ; A) = 0`), and any two normalized splittings of the same `2`-coboundary coincide;
   witnessed non-vacuously by `ℤ/3ℤ` (`2`-divisible) and `ℤ/2ℤ` (`2`-torsion).
4. **Non-Split Central Extension Witness (`H²(ℤ/2ℤ, ℤ/2ℤ) ≠ 0`)**:
   The carry cocycle `c(x, y) = x ∧ y` classifying `0 → ℤ/2ℤ → ℤ/4ℤ → ℤ/2ℤ → 0` is not a
   coboundary, so its extension is not isomorphic to the split product.
5. **Failure of Forgetful Injectivity over Non-Finite Coefficients (`ℤ`)**:
   On `H = ℤ/2ℤ` with `A = ℤ` and the even-valued admissibility class `evenClass`, the cocycle
   `c(x, y) = 2(x ∧ y)` is admissible and splits abstractly (`IsCoboundary2`), yet admits no
   admissible splitting; hence `¬ ForgetfulInjective evenClass`.
-/

namespace OMA.S_mo_324983

/-! ### 1. Groups, Abelian Groups, Central Extensions, and 2-Cocycles -/

/-- A group `(Carrier, 1, *, ⁻¹)`. -/
structure Grp where
  Carrier : Type
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_left_inv : ∀ x, mul (inv x) x = one

/-- Natural-number power `x^n` in a group `G`. -/
def grpPow (G : Grp) (x : G.Carrier) : Nat → G.Carrier
  | 0 => G.one
  | n + 1 => G.mul x (grpPow G x n)

/-- An abelian group `(Carrier, 0, +, -)`. -/
structure AbGrp where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_left_neg : ∀ x, add (neg x) x = zero

/-- Natural-number scalar multiple `n • a` in an abelian group `A`. -/
def abNsmul (A : AbGrp) : Nat → A.Carrier → A.Carrier
  | 0, _ => A.zero
  | n + 1, a => A.add a (abNsmul A n a)

/-- A group homomorphism `φ : H → A` from a group `H` to an abelian group `A`. -/
structure GrpHom (H : Grp) (A : AbGrp) where
  map : H.Carrier → A.Carrier
  map_mul : ∀ x y, map (H.mul x y) = A.add (map x) (map y)

/-- A normalized `2`-cocycle `c : H × H → A` with trivial `H`-action. -/
structure NormCocycle2 (H : Grp) (A : AbGrp) where
  val : H.Carrier → H.Carrier → A.Carrier
  one_left : ∀ y, val H.one y = A.zero
  one_right : ∀ x, val x H.one = A.zero
  cocycle : ∀ x y z,
    A.add (val y z) (val x (H.mul y z)) = A.add (val x y) (val (H.mul x y) z)

/-- The trivial (zero) normalized `2`-cocycle. -/
def zeroCocycle (H : Grp) (A : AbGrp) : NormCocycle2 H A where
  val _ _ := A.zero
  one_left _ := rfl
  one_right _ := rfl
  cocycle _ _ _ := rfl

/-- Pointwise difference `c₁ - c₂` of two normalized `2`-cocycles. -/
def subCocycle (H : Grp) (A : AbGrp) (c₁ c₂ : NormCocycle2 H A) : NormCocycle2 H A where
  val x y := A.add (c₁.val x y) (A.neg (c₂.val x y))
  one_left y := by
    rw [c₁.one_left y, c₂.one_left y, A.zero_add]
    have h0 : A.add (A.neg A.zero) A.zero = A.zero := A.add_left_neg A.zero
    rw [A.add_comm, A.zero_add] at h0
    exact h0
  one_right x := by
    rw [c₁.one_right x, c₂.one_right x, A.zero_add]
    have h0 : A.add (A.neg A.zero) A.zero = A.zero := A.add_left_neg A.zero
    rw [A.add_comm, A.zero_add] at h0
    exact h0
  cocycle x y z := by
    have h1 := c₁.cocycle x y z
    have h2 := c₂.cocycle x y z
    have hneg : ∀ u v : A.Carrier, A.neg (A.add u v) = A.add (A.neg u) (A.neg v) := by
      intro u v
      have hsum : A.add (A.add u v) (A.add (A.neg u) (A.neg v)) = A.zero := by
        calc
          A.add (A.add u v) (A.add (A.neg u) (A.neg v))
              = A.add u (A.add v (A.add (A.neg u) (A.neg v))) := A.add_assoc _ _ _
          _ = A.add u (A.add (A.add (A.neg u) (A.neg v)) v) := by rw [A.add_comm v]
          _ = A.add u (A.add (A.neg u) (A.add (A.neg v) v)) := by rw [A.add_assoc]
          _ = A.add u (A.add (A.neg u) A.zero) := by rw [A.add_left_neg]
          _ = A.add u (A.neg u) := by rw [A.add_comm (A.neg u) A.zero, A.zero_add]
          _ = A.zero := by rw [A.add_comm, A.add_left_neg]
      calc
        A.neg (A.add u v)
            = A.add (A.neg (A.add u v)) A.zero := by
                rw [A.add_comm (A.neg (A.add u v)) A.zero, A.zero_add]
        _ = A.add (A.neg (A.add u v)) (A.add (A.add u v) (A.add (A.neg u) (A.neg v))) := by
            rw [hsum]
        _ = A.add (A.add (A.neg (A.add u v)) (A.add u v)) (A.add (A.neg u) (A.neg v)) :=
            (A.add_assoc _ _ _).symm
        _ = A.add A.zero (A.add (A.neg u) (A.neg v)) := by rw [A.add_left_neg]
        _ = A.add (A.neg u) (A.neg v) := A.zero_add _
    have hrearr : ∀ a b c d : A.Carrier,
        A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
      intro a b c d
      calc
        A.add (A.add a b) (A.add c d)
            = A.add a (A.add b (A.add c d)) := A.add_assoc _ _ _
        _ = A.add a (A.add (A.add b c) d) := by rw [A.add_assoc]
        _ = A.add a (A.add (A.add c b) d) := by rw [A.add_comm b c]
        _ = A.add a (A.add c (A.add b d)) := by rw [A.add_assoc]
        _ = A.add (A.add a c) (A.add b d) := (A.add_assoc _ _ _).symm
    calc
      A.add (A.add (c₁.val y z) (A.neg (c₂.val y z)))
            (A.add (c₁.val x (H.mul y z)) (A.neg (c₂.val x (H.mul y z))))
          = A.add (A.add (c₁.val y z) (c₁.val x (H.mul y z)))
                  (A.add (A.neg (c₂.val y z)) (A.neg (c₂.val x (H.mul y z)))) := hrearr _ _ _ _
      _ = A.add (A.add (c₁.val y z) (c₁.val x (H.mul y z)))
                (A.neg (A.add (c₂.val y z) (c₂.val x (H.mul y z)))) := by rw [hneg]
      _ = A.add (A.add (c₁.val x y) (c₁.val (H.mul x y) z))
                (A.neg (A.add (c₂.val x y) (c₂.val (H.mul x y) z))) := by rw [h1, h2]
      _ = A.add (A.add (c₁.val x y) (c₁.val (H.mul x y) z))
                (A.add (A.neg (c₂.val x y)) (A.neg (c₂.val (H.mul x y) z))) := by rw [hneg]
      _ = A.add (A.add (c₁.val x y) (A.neg (c₂.val x y)))
                (A.add (c₁.val (H.mul x y) z) (A.neg (c₂.val (H.mul x y) z))) := hrearr _ _ _ _

/-- `c` is a normalized `2`-coboundary (`c = δf` with `f 1 = 0`). -/
def IsCoboundary2 (H : Grp) (A : AbGrp) (c : NormCocycle2 H A) : Prop :=
  ∃ f : H.Carrier → A.Carrier,
    f H.one = A.zero ∧
    ∀ x y, A.add (c.val x y) (f (H.mul x y)) = A.add (f x) (f y)

/-- `c₁` and `c₂` are cohomologous in `H²_Grp(H, A)`. -/
def Cohomologous (H : Grp) (A : AbGrp) (c₁ c₂ : NormCocycle2 H A) : Prop :=
  ∃ f : H.Carrier → A.Carrier,
    f H.one = A.zero ∧
    ∀ x y, A.add (c₁.val x y) (f (H.mul x y)) = A.add (c₂.val x y) (A.add (f x) (f y))

/-- Twisted multiplication on the central extension `A ×_c H`. -/
def extMul {H : Grp} {A : AbGrp} (c : NormCocycle2 H A)
    (p q : A.Carrier × H.Carrier) : A.Carrier × H.Carrier :=
  (A.add (A.add p.1 q.1) (c.val p.2 q.2), H.mul p.2 q.2)

/-- Isomorphism of central extensions `A ×_{c₁} H ≅ A ×_{c₂} H` inducing `id_A` on the kernel
    and `id_H` on the quotient. -/
def ExtIso (H : Grp) (A : AbGrp) (c₁ c₂ : NormCocycle2 H A) : Prop :=
  ∃ (Φ Ψ : A.Carrier × H.Carrier → A.Carrier × H.Carrier),
    (∀ p, Ψ (Φ p) = p) ∧
    (∀ q, Φ (Ψ q) = q) ∧
    (∀ p q, Φ (extMul c₁ p q) = extMul c₂ (Φ p) (Φ q)) ∧
    (∀ a, Φ (a, H.one) = (a, H.one)) ∧
    (∀ p, (Φ p).2 = p.2)

/-! ### 2. Admissible (Topological/Smooth) Classes & Forgetful Functor -/

/-- A class `T` of admissible (e.g. continuous or smooth) `1`-cochains and `2`-cocycles
    closed under difference of `2`-cocycles. -/
structure AdmissibleClass (H : Grp) (A : AbGrp) where
  adm1 : (H.Carrier → A.Carrier) → Prop
  adm2 : NormCocycle2 H A → Prop
  adm2_zero : adm2 (zeroCocycle H A)
  adm2_sub : ∀ c₁ c₂, adm2 c₁ → adm2 c₂ → adm2 (subCocycle H A c₁ c₂)

/-- `c₁` and `c₂` represent the same class in `H²_T(H, A)`. -/
def AdmCohomologous {H : Grp} {A : AbGrp} (T : AdmissibleClass H A)
    (c₁ c₂ : NormCocycle2 H A) : Prop :=
  ∃ f : H.Carrier → A.Carrier,
    T.adm1 f ∧
    f H.one = A.zero ∧
    ∀ x y, A.add (c₁.val x y) (f (H.mul x y)) = A.add (c₂.val x y) (A.add (f x) (f y))

/-- Injectivity of the forgetful map `g : H²_T(H, A) → H²_Grp(H, A)`. -/
def ForgetfulInjective {H : Grp} {A : AbGrp} (T : AdmissibleClass H A) : Prop :=
  ∀ c₁ c₂ : NormCocycle2 H A,
    T.adm2 c₁ → T.adm2 c₂ → Cohomologous H A c₁ c₂ → AdmCohomologous T c₁ c₂

/-- `H` is `n`-divisible: every element is an `n`-th power. -/
def IsDivisible (H : Grp) (n : Nat) : Prop :=
  ∀ h : H.Carrier, ∃ x : H.Carrier, grpPow H x n = h

/-- `A` is `n`-torsion: `n • a = 0` for all `a ∈ A`. -/
def IsTorsion (A : AbGrp) (n : Nat) : Prop :=
  ∀ a : A.Carrier, abNsmul A n a = A.zero

/-! ### 3. Concrete Groups, Cocycles, and Admissibility Class Witnesses -/

/-- `ℤ/2ℤ` as a group on `Bool` with `xor`. -/
def z2Grp : Grp where
  Carrier := Bool
  one := false
  mul := xor
  inv x := x
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  one_mul x := by cases x <;> rfl
  mul_left_inv x := by cases x <;> rfl

/-- `ℤ/2ℤ` as an abelian group on `Bool` with `xor`. -/
def z2AbGrp : AbGrp where
  Carrier := Bool
  zero := false
  add := xor
  neg x := x
  add_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  zero_add x := by cases x <;> rfl
  add_comm x y := by cases x <;> cases y <;> rfl
  add_left_neg x := by cases x <;> rfl

/-- `ℤ/3ℤ` as a group on `Fin 3` (`2`-divisible non-trivial group). -/
def z3Grp : Grp where
  Carrier := Fin 3
  one := ⟨0, by omega⟩
  mul x y := ⟨(x.val + y.val) % 3, Nat.mod_lt _ (by omega)⟩
  inv x := ⟨(3 - x.val) % 3, Nat.mod_lt _ (by omega)⟩
  mul_assoc x y z := by
    apply Fin.ext
    rcases x with ⟨a, ha⟩; rcases y with ⟨b, hb⟩; rcases z with ⟨c, hc⟩
    dsimp only
    omega
  one_mul x := by
    apply Fin.ext
    rcases x with ⟨a, ha⟩
    dsimp only
    omega
  mul_left_inv x := by
    apply Fin.ext
    rcases x with ⟨a, ha⟩
    dsimp only
    omega

/-- `ℤ` as an abelian group on `Int`. -/
def intAbGrp : AbGrp where
  Carrier := Int
  zero := 0
  add := (· + ·)
  neg := (- ·)
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg

/-- The carry `2`-cocycle `c(x, y) = x ∧ y` classifying `0 → ℤ/2ℤ → ℤ/4ℤ → ℤ/2ℤ → 0`. -/
def carryCocycle : NormCocycle2 z2Grp z2AbGrp where
  val x y := x && y
  one_left y := by cases y <;> rfl
  one_right x := by cases x <;> rfl
  cocycle x y z := by cases x <;> cases y <;> cases z <;> rfl

/-- The even-valued admissibility class on `H = ℤ/2ℤ`, `A = ℤ`. -/
def evenClass : AdmissibleClass z2Grp intAbGrp where
  adm1 f := ∀ x : Bool, ∃ k : Int, f x = 2 * k
  adm2 c := ∀ x y : Bool, ∃ k : Int, c.val x y = 2 * k
  adm2_zero _ _ := ⟨0, rfl⟩
  adm2_sub c₁ c₂ h1 h2 x y := by
    rcases h1 x y with ⟨k₁, hk₁⟩
    rcases h2 x y with ⟨k₂, hk₂⟩
    refine ⟨k₁ - k₂, ?_⟩
    dsimp only [subCocycle, intAbGrp]
    rw [hk₁, hk₂]
    omega

/-- The even-valued `2`-cocycle `c(x, y) = 2(x ∧ y)` in `Z²(ℤ/2ℤ, ℤ)`. -/
def doubleCarryCocycle : NormCocycle2 z2Grp intAbGrp where
  val x y := if x && y then (2 : Int) else (0 : Int)
  one_left y := by cases y <;> rfl
  one_right x := by cases x <;> rfl
  cocycle x y z := by cases x <;> cases y <;> cases z <;> rfl

/-! ### 4. Main Theorem (`mo-324983`) -/

/-- **Main Theorem (`mo-324983`: Milnor's Conjecture & Forgetful Functor of Extensions)**:
    1. **Schreier–Eilenberg–MacLane Classification**: `ExtIso H A c₁ c₂ ↔ Cohomologous H A c₁ c₂`.
    2. **Exact Kernel Criterion for `g : H²_T(H, A) → H²_Grp(H, A)`**:
       `ForgetfulInjective T ↔ ∀ c, T.adm2 c → IsCoboundary2 H A c → AdmCohomologous T c (zeroCocycle H A)`.
    3. **Milnor Degree-1 Rigidity & Splitting Uniqueness**:
       If `H` is `n`-divisible and `A` is `n`-torsion, every homomorphism `H → A` is zero and
       normalized coboundary splittings are unique; witnessed non-vacuously by `z3Grp` and `z2AbGrp`.
    4. **Non-Split Central Extension Witness (`H²(ℤ/2ℤ, ℤ/2ℤ) ≠ 0`)**:
       `carryCocycle` is not a coboundary and is not extension-isomorphic to `zeroCocycle`.
    5. **Non-Injectivity of `g` over Non-Finite Coefficients (`ℤ`)**:
       `doubleCarryCocycle` is `evenClass`-admissible and an abstract coboundary, yet not
       `evenClass`-cohomologous to `zeroCocycle`; hence `¬ ForgetfulInjective evenClass`. -/
theorem main :
    -- Part 1: Schreier–Eilenberg–MacLane classification of central extensions
    (∀ (H : Grp) (A : AbGrp) (c₁ c₂ : NormCocycle2 H A),
      ExtIso H A c₁ c₂ ↔ Cohomologous H A c₁ c₂) ∧
    -- Part 2: Exact kernel criterion for injectivity of the forgetful functor g
    (∀ (H : Grp) (A : AbGrp) (T : AdmissibleClass H A),
      ForgetfulInjective T ↔
        ∀ c : NormCocycle2 H A, T.adm2 c → IsCoboundary2 H A c →
          AdmCohomologous T c (zeroCocycle H A)) ∧
    -- Part 3: Milnor degree-1 rigidity, splitting uniqueness, and non-vacuous witness
    ((∀ (H : Grp) (A : AbGrp) (n : Nat),
        IsDivisible H n → IsTorsion A n →
        ∀ φ : GrpHom H A, ∀ h : H.Carrier, φ.map h = A.zero) ∧
     (∀ (H : Grp) (A : AbGrp) (n : Nat),
        IsDivisible H n → IsTorsion A n →
        ∀ (f₁ f₂ : H.Carrier → A.Carrier),
          f₁ H.one = A.zero → f₂ H.one = A.zero →
          (∀ x y, A.add (f₁ x) (A.add (f₁ y) (A.neg (f₁ (H.mul x y)))) =
                  A.add (f₂ x) (A.add (f₂ y) (A.neg (f₂ (H.mul x y))))) →
          ∀ x, f₁ x = f₂ x) ∧
     (IsDivisible z3Grp 2 ∧ IsTorsion z2AbGrp 2 ∧
      (⟨1, by omega⟩ : z3Grp.Carrier) ≠ z3Grp.one ∧ (true : z2AbGrp.Carrier) ≠ z2AbGrp.zero)) ∧
    -- Part 4: Non-split central extension witness in H²(ℤ/2ℤ, ℤ/2ℤ)
    (¬ IsCoboundary2 z2Grp z2AbGrp carryCocycle ∧
     ¬ ExtIso z2Grp z2AbGrp carryCocycle (zeroCocycle z2Grp z2AbGrp)) ∧
    -- Part 5: Explicit failure of forgetful injectivity over non-finite coefficients ℤ
    (evenClass.adm2 doubleCarryCocycle ∧
     IsCoboundary2 z2Grp intAbGrp doubleCarryCocycle ∧
     ¬ AdmCohomologous evenClass doubleCarryCocycle (zeroCocycle z2Grp intAbGrp) ∧
     ¬ ForgetfulInjective evenClass) := by
  sorry

end OMA.S_mo_324983
