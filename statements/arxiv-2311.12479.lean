import Mathlib.Init

namespace OMA.S_arxiv_2311_12479

/-- Sum of an integer-valued function on `Fin N`. -/
def sumFin : ∀ {N : Nat}, (Fin N → Int) → Int
  | 0, _ => 0
  | _ + 1, f => f 0 + sumFin (fun i => f i.succ)

/-- Integer `N × N` supermatrix. -/
abbrev SMat (N : Nat) := Fin N → Fin N → Int

/-- Zero `N × N` matrix. -/
def matZero {N : Nat} : SMat N := fun _ _ => 0

/-- Matrix addition. -/
def matAdd {N : Nat} (A B : SMat N) : SMat N := fun i j => A i j + B i j

/-- Scalar multiplication of a matrix. -/
def matScale {N : Nat} (c : Int) (A : SMat N) : SMat N := fun i j => c * A i j

/-- Matrix multiplication. -/
def matMul {N : Nat} (A B : SMat N) : SMat N :=
  fun i j => sumFin (fun k => A i k * B k j)

/-- Matrix transpose. -/
def matTrans {N : Nat} (A : SMat N) : SMat N := fun i j => A j i

/-- Koszul sign `(-1)^{p q}` for `ℤ/2ℤ`-parities `p, q : Bool`. -/
def superSign (p q : Bool) : Int := if p && q then -1 else 1

/-- Lie superbracket `[A, B]_s = A B - (-1)^{p q} B A` on homogeneous supermatrices. -/
def superBracket {N : Nat} (p q : Bool) (A B : SMat N) : SMat N :=
  matAdd (matMul A B) (matScale (-superSign p q) (matMul B A))

/-- Total dimension `(2n + 1) + 2m` of the defining superspace of `osp_{2n+1|2m}`. -/
abbrev ospDim (n m : Nat) : Nat := 2 * n + 1 + 2 * m

/-- `ℤ/2ℤ`-grading on the basis of `ℂ^{2n+1|2m}`: `false` for even indices `< 2n+1`, `true` for
odd indices `≥ 2n+1`. -/
def ospParity (n m : Nat) (i : Fin (ospDim n m)) : Bool :=
  decide (2 * n + 1 ≤ i.val)

/-- A matrix `A` is homogeneous of parity `p` iff `A i j = 0` whenever `parity(i) ⊕ parity(j) ≠ p`. -/
def IsHomog (n m : Nat) (p : Bool) (A : SMat (ospDim n m)) : Prop :=
  ∀ i j, xor (ospParity n m i) (ospParity n m j) ≠ p → A i j = 0

/-- Standard nondegenerate orthosymplectic supersymmetric bilinear form `J_{n,m}`: anti-diagonal
symmetric on the `(2n+1)`-dimensional even space and standard symplectic on the `2m`-dimensional
odd space. -/
def ospForm (n m : Nat) : SMat (ospDim n m) := fun i j =>
  if i.val < 2 * n + 1 ∧ j.val < 2 * n + 1 then
    if i.val + j.val = 2 * n then 1 else 0
  else if 2 * n + 1 ≤ i.val ∧ 2 * n + 1 ≤ j.val then
    if j.val = i.val + m then 1
    else if i.val = j.val + m then -1
    else 0
  else 0

/-- Membership in the orthosymplectic Lie superalgebra `osp_{2n+1|2m}` (type `B(n, m)`):
`A` is homogeneous of parity `p` and preserves `ospForm n m` in the super sense. -/
def IsOsp (n m : Nat) (p : Bool) (A : SMat (ospDim n m)) : Prop :=
  IsHomog n m p A ∧
    ∀ i j, matMul (matTrans A) (ospForm n m) i j +
      superSign p (ospParity n m i) * matMul (ospForm n m) A i j = 0

/-- Diagonal Cartan subalgebra element of `osp_{2n+1|2m}` parameterized by
`h : Fin n → ℤ` (in `so_{2n+1}`) and `d : Fin m → ℤ` (in `sp_{2m}`). -/
def ospCartan (n m : Nat) (h : Fin n → Int) (d : Fin m → Int) : SMat (ospDim n m) := fun i j =>
  if i = j then
    if h1 : i.val < n then h ⟨i.val, h1⟩
    else if hEq : i.val = n then 0
    else if h2 : i.val < 2 * n + 1 then -h ⟨2 * n - i.val, by omega⟩
    else if h3 : i.val < 2 * n + 1 + m then d ⟨i.val - (2 * n + 1), by omega⟩
    else -d ⟨i.val - (2 * n + 1 + m), by have := i.isLt; unfold ospDim at this; omega⟩
  else 0

/-- Integral weight `(λ, μ)` of type `B(n, m)` in the `ε_a, δ_c` basis. -/
abbrev Weight (n m : Nat) := (Fin n → Int) × (Fin m → Int)

/-- Addition of `B(n, m)` weights. -/
def wAdd {n m : Nat} (w₁ w₂ : Weight n m) : Weight n m :=
  (fun a => w₁.1 a + w₂.1 a, fun c => w₁.2 c + w₂.2 c)

/-- Negation of a `B(n, m)` weight. -/
def wNeg {n m : Nat} (w : Weight n m) : Weight n m :=
  (fun a => -w.1 a, fun c => -w.2 c)

/-- Indefinite supersymmetric bilinear pairing on `B(n, m)` weights:
`⟨(λ, μ), (λ', μ')⟩ = ∑_a λ_a λ'_a - ∑_c μ_c μ'_c`. -/
def ospPairing (n m : Nat) (w₁ w₂ : Weight n m) : Int :=
  sumFin (fun a => w₁.1 a * w₂.1 a) - sumFin (fun c => w₁.2 c * w₂.2 c)

/-- Isotropic odd root `δ_c - ε_a` of `B(n, m)`. -/
def oddRoot (n m : Nat) (a : Fin n) (c : Fin m) : Weight n m :=
  (fun i => if i = a then -1 else 0, fun j => if j = c then 1 else 0)

/-- Odd reflection `r_α(w)` of a highest weight `w` across an isotropic odd root `α`. -/
def oddReflect (n m : Nat) (α w : Weight n m) : Weight n m :=
  if ospPairing n m w α = 0 then w else wAdd w α

/-- First-principles orthosymplectic Lie superalgebra `osp_{2n+1|2m}` (type `B(n, m)`) and
odd reflections of highest weights:
1. `superBracket` satisfies super-skew-symmetry and the super-Jacobi identity on all `N × N`
   homogeneous integer supermatrices.
2. `IsOsp n m` is closed under `superBracket`, and the diagonal Cartan elements `ospCartan n m h d`
   lie in the even part of `osp_{2n+1|2m}` and mutually commute.
3. Every odd root `δ_c - ε_a` of `B(n, m)` is isotropic (`⟨α, α⟩ = 0`), and odd reflection across
   any isotropic root preserves `⟨w, α⟩` and satisfies exact reversibility
   `r_{-α}(r_α(w)) = w`.
4. For `B(1, m)` (`n = 1`, arbitrary `m`), the pairing with `α = δ_c - ε_1` is `-(λ_1 + μ_c)`,
   odd reflection preserves `λ_1 + μ_c`, and `r_α(w) = w` iff the atypicality condition
   `λ_1 + μ_c = 0` holds. -/
theorem main :
    (∀ (N : Nat) (p q r : Bool) (A B C : SMat N),
      superBracket q p B A = matScale (-superSign p q) (superBracket p q A B) ∧
      matAdd
        (matAdd
          (matScale (superSign p r) (superBracket p (xor q r) A (superBracket q r B C)))
          (matScale (superSign q p) (superBracket q (xor r p) B (superBracket r p C A))))
        (matScale (superSign r q) (superBracket r (xor p q) C (superBracket p q A B))) =
        matZero) ∧
    (∀ (n m : Nat) (p q : Bool) (X Y : SMat (ospDim n m)),
      IsOsp n m p X → IsOsp n m q Y → IsOsp n m (xor p q) (superBracket p q X Y)) ∧
    (∀ (n m : Nat) (h₁ h₂ : Fin n → Int) (d₁ d₂ : Fin m → Int),
      IsOsp n m false (ospCartan n m h₁ d₁) ∧
      superBracket false false (ospCartan n m h₁ d₁) (ospCartan n m h₂ d₂) = matZero) ∧
    (∀ (n m : Nat) (a : Fin n) (c : Fin m),
      ospPairing n m (oddRoot n m a c) (oddRoot n m a c) = 0) ∧
    (∀ (n m : Nat) (α w : Weight n m),
      ospPairing n m α α = 0 →
      ospPairing n m (oddReflect n m α w) α = ospPairing n m w α ∧
      oddReflect n m (wNeg α) (oddReflect n m α w) = w) ∧
    (∀ (m : Nat) (c : Fin m) (w : Weight 1 m),
      let z0 : Fin 1 := ⟨0, by decide⟩
      let α := oddRoot 1 m z0 c
      ospPairing 1 m w α = -(w.1 z0 + w.2 c) ∧
      (oddReflect 1 m α w).1 z0 + (oddReflect 1 m α w).2 c = w.1 z0 + w.2 c ∧
      (w.1 z0 + w.2 c = 0 ↔ oddReflect 1 m α w = w)) := by
  sorry

end OMA.S_arxiv_2311_12479
