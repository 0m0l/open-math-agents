import Mathlib.Init

/-!
# Kazhdan's Property (T) and the $c^{n^2}$ Bound on Unitary Representations (`mo-210486`)

First-principles formalization of the de la Harpe-Robertson-Valette theorem
bounding the number of pairwise inequivalent $n$-dimensional orthogonal
(real unitary) representations of a discrete Kazhdan group $\Gamma$ by $c^{n^2}$
for a constant $c$ independent of $n$, together with the Hilbert-Schmidt
isolation lemma, quotient inheritance of Property (T), and the failure of
Property (T) for $\mathbb{Z}$ (and hence for any group surjecting onto $\mathbb{Z}$).
-/

namespace OMA.S_mo_210486

/-- A discrete group specified from first principles. -/
structure DiscGroup where
  G : Type
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_left_inv : ∀ a, mul (inv a) a = one
  mul_right_inv : ∀ a, mul a (inv a) = one

/-- A homomorphism between discrete groups. -/
structure GroupHom (A B : DiscGroup) where
  toFun : A.G → B.G
  map_one : toFun A.one = B.one
  map_mul : ∀ x y, toFun (A.mul x y) = B.mul (toFun x) (toFun y)

/-- Sum of an integer-valued function over `Fin n`. -/
def finSum : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => finSum (fun i => f i.castSucc) + f (Fin.last _)

/-- Euclidean inner product on integer vectors of length `n`. -/
def vecDot {n : Nat} (u v : Fin n → Int) : Int :=
  finSum (fun i => u i * v i)

/-- Squared Euclidean norm on integer vectors of length `n`. -/
def vecNormSq {n : Nat} (v : Fin n → Int) : Int :=
  vecDot v v

/-- Matrix-vector product for an `n × n` integer matrix. -/
def matVec {n : Nat} (A : Fin n → Fin n → Int) (v : Fin n → Int) : Fin n → Int :=
  fun i => finSum (fun j => A i j * v j)

/-- Matrix product of two `n × n` integer matrices. -/
def matMul {n : Nat} (A B : Fin n → Fin n → Int) : Fin n → Fin n → Int :=
  fun i j => finSum (fun k => A i k * B k j)

/-- Transpose of an `n × n` integer matrix. -/
def matTrans {n : Nat} (A : Fin n → Fin n → Int) : Fin n → Fin n → Int :=
  fun i j => A j i

/-- Scaled `n × n` identity matrix `c • I_n`. -/
def scaleId (n : Nat) (c : Int) : Fin n → Fin n → Int :=
  fun i j => if i = j then c else 0

/-- A rational `n × n` matrix represented as `(1 / den) * mat` with `den > 0`. -/
structure QMat (n : Nat) where
  den : Nat
  den_pos : 0 < den
  mat : Fin n → Fin n → Int

/-- Rational equality of two `QMat n` matrices (clearing positive denominators). -/
def qMatEq {n : Nat} (A B : QMat n) : Prop :=
  ∀ i j, (B.den : Int) * A.mat i j = (A.den : Int) * B.mat i j

/-- Identity matrix in `QMat n`. -/
def qMatId (n : Nat) : QMat n :=
  { den := 1
    den_pos := Nat.zero_lt_one
    mat := scaleId n 1 }

/-- Product of two rational matrices in `QMat n`. -/
def qMatMul {n : Nat} (A B : QMat n) : QMat n :=
  { den := A.den * B.den
    den_pos := Nat.mul_pos A.den_pos B.den_pos
    mat := matMul A.mat B.mat }

/-- Orthogonality of a rational matrix `U = (1 / den) * mat`: `U Uᵀ = I_n = Uᵀ U`. -/
def IsOrthQMat {n : Nat} (U : QMat n) : Prop :=
  matMul U.mat (matTrans U.mat) = scaleId n ((U.den : Int) * (U.den : Int)) ∧
  matMul (matTrans U.mat) U.mat = scaleId n ((U.den : Int) * (U.den : Int))

/-- Denominator-cleared squared Hilbert-Schmidt distance
    `(U.den * V.den)² * ‖U - V‖_HS²` between two rational matrices `U, V`. -/
def hsDistSq {n : Nat} (U V : QMat n) : Int :=
  finSum (fun i => finSum (fun j =>
    let d := (V.den : Int) * U.mat i j - (U.den : Int) * V.mat i j
    d * d))

/-- An `n`-dimensional orthogonal (real unitary) representation of a discrete group `Γ`. -/
structure OrthRep (Γ : DiscGroup) (n : Nat) where
  act : Γ.G → QMat n
  orth : ∀ g, IsOrthQMat (act g)
  map_one : qMatEq (act Γ.one) (qMatId n)
  map_mul : ∀ g h, qMatEq (qMatMul (act g) (act h)) (act (Γ.mul g h))

/-- A vector `v` is invariant under `π` iff `π(g) v = v` for all `g ∈ Γ`. -/
def IsInvariantVec {Γ : DiscGroup} {n : Nat} (π : OrthRep Γ n) (v : Fin n → Int) : Prop :=
  ∀ g, matVec (π.act g).mat v = fun i => ((π.act g).den : Int) * v i

/-- `π` has no nonzero invariant vector. -/
def HasNoInvariant {Γ : DiscGroup} {n : Nat} (π : OrthRep Γ n) : Prop :=
  ∀ v, IsInvariantVec π v → ∀ i, v i = 0

/-- Two `n`-dimensional representations have no nonzero intertwining operator
    (the Schur condition for inequivalent irreducible representations). -/
def HasNoIntertwiner {Γ : DiscGroup} {n : Nat} (π₁ π₂ : OrthRep Γ n) : Prop :=
  ∀ T : Fin n → Fin n → Int,
    (∀ g i j,
      ((π₂.act g).den : Int) * matMul T (π₁.act g).mat i j =
      ((π₁.act g).den : Int) * matMul (π₂.act g).mat T i j) →
    ∀ i j, T i j = 0

/-- Kazhdan's Property (T) for `(Γ, S)` with rational Kazhdan constant `κ_num / κ_den > 0`:
    every finite-dimensional orthogonal representation with no nonzero invariant vector
    moves every nonzero vector by at least `κ_num / κ_den` on some generator `s ∈ S`. -/
def HasPropertyT (Γ : DiscGroup) (S : List Γ.G) (κ_num κ_den : Nat) : Prop :=
  0 < κ_num ∧ 0 < κ_den ∧
  ∀ (n : Nat) (π : OrthRep Γ n),
    HasNoInvariant π →
    ∀ v : Fin n → Int,
      (∃ i, v i ≠ 0) →
      ∃ s ∈ S,
        ((κ_den : Int) * (κ_den : Int)) *
          vecNormSq (fun i => matVec (π.act s).mat v i - ((π.act s).den : Int) * v i) ≥
        ((κ_num : Int) * (κ_num : Int)) *
          (((π.act s).den : Int) * ((π.act s).den : Int)) * vecNormSq v

/-- The infinite cyclic group `(ℤ, +, 0)`. -/
def intGroup : DiscGroup where
  G := Int
  one := 0
  mul := fun a b => a + b
  inv := fun a => -a
  mul_assoc := Int.add_assoc
  one_mul := Int.zero_add
  mul_one := Int.add_zero
  mul_left_inv := Int.add_left_neg
  mul_right_inv := Int.add_right_neg

/-- Main theorem (`mo-210486`):
1. **Hilbert-Schmidt Isolation (de la Harpe-Robertson-Valette Lemma)**:
   In a Kazhdan group `(Γ, S, κ_num / κ_den)`, any two non-intertwining
   `n`-dimensional orthogonal representations are separated on some `s ∈ S`
   by at least `(κ_num / κ_den) √n` in Hilbert-Schmidt norm.
2. **de la Harpe-Robertson-Valette `c^{n^2}` Upper Bound**:
   For any Kazhdan group `(Γ, S, κ_num / κ_den)`, there exists an explicit
   constant `c : Nat` independent of `n` such that every pairwise non-intertwining
   family of `M` orthogonal representations of dimension `n > 0` satisfies `M ≤ c ^ (n * n)`.
3. **Quotient Inheritance**: Kazhdan's Property (T) passes to every quotient group.
4. **Failure of Property (T) for `ℤ`**: `intGroup` fails Property (T) for every
   finite generating list `S` and every rational Kazhdan constant `κ_num / κ_den > 0`.
5. **No Surjection onto `ℤ`**: No Kazhdan group admits a surjective homomorphism onto `ℤ`. -/
theorem main :
    (∀ (Γ : DiscGroup) (S : List Γ.G) (κ_num κ_den n : Nat)
        (π₁ π₂ : OrthRep Γ n),
      0 < n →
      HasPropertyT Γ S κ_num κ_den →
      HasNoIntertwiner π₁ π₂ →
      ∃ s ∈ S,
        ((κ_den : Int) * (κ_den : Int)) * hsDistSq (π₁.act s) (π₂.act s) ≥
        ((κ_num : Int) * (κ_num : Int)) *
          ((((π₁.act s).den : Int) * ((π₂.act s).den : Int)) *
           (((π₁.act s).den : Int) * ((π₂.act s).den : Int))) * (n : Int)) ∧
    (∀ (Γ : DiscGroup) (S : List Γ.G) (κ_num κ_den : Nat),
      HasPropertyT Γ S κ_num κ_den →
      ∃ c : Nat, ∀ (n M : Nat) (reps : Fin M → OrthRep Γ n),
        0 < n →
        (∀ a b : Fin M, a ≠ b → HasNoIntertwiner (reps a) (reps b)) →
        M ≤ c ^ (n * n)) ∧
    (∀ (A B : DiscGroup) (φ : GroupHom A B) (S : List A.G) (κ_num κ_den : Nat),
      (∀ y : B.G, ∃ x : A.G, φ.toFun x = y) →
      HasPropertyT A S κ_num κ_den →
      HasPropertyT B (S.map φ.toFun) κ_num κ_den) ∧
    (∀ (S : List intGroup.G) (κ_num κ_den : Nat),
      ¬ HasPropertyT intGroup S κ_num κ_den) ∧
    (∀ (Γ : DiscGroup) (S : List Γ.G) (κ_num κ_den : Nat),
      HasPropertyT Γ S κ_num κ_den →
      ¬ ∃ φ : GroupHom Γ intGroup, ∀ y : intGroup.G, ∃ x : Γ.G, φ.toFun x = y) := by
  sorry

end OMA.S_mo_210486
