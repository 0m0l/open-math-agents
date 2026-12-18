import Mathlib.Logic.Basic

namespace OMA.S_mo_95499

/-- Bijection (permutation) on `Fin n`. -/
structure Perm (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ i, invFun (toFun i) = i
  right_inv : ∀ i, toFun (invFun i) = i

/-- Identity permutation on `Fin n`. -/
def permId (n : Nat) : Perm n where
  toFun := fun i => i
  invFun := fun i => i
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Auxiliary XOR parity over the first `k` coordinates of a sign vector `ε : Fin n → Bool`. -/
def signParityAux : ∀ (k n : Nat), k ≤ n → (Fin n → Bool) → Bool
  | 0, _, _, _ => false
  | k + 1, n, h, ε => xor (signParityAux k n (Nat.le_of_succ_le h) ε) (ε ⟨k, h⟩)

/-- Overall sign parity of `ε : Fin n → Bool` (`false` means an even number of minus signs). -/
def signParity {n : Nat} (ε : Fin n → Bool) : Bool :=
  signParityAux n n (Nat.le_refl n) ε

/-- An element of the Weyl group `W(D_n)`: a permutation `σ` paired with a sign vector `ε`
    having an even number of minus signs (`signParity ε = false`), defined intrinsically
    without reference to `W(B_n)`. -/
structure WDn (n : Nat) where
  perm : Perm n
  sign : Fin n → Bool
  even : signParity sign = false

/-- Pointwise XOR of sign vectors. -/
def signXor {n : Nat} (ε₁ ε₂ : Fin n → Bool) : Fin n → Bool :=
  fun i => xor (ε₁ i) (ε₂ i)

/-- Append a last coordinate `b` to a sign vector on `Fin n` to obtain one on `Fin (n + 1)`. -/
def signSnoc {n : Nat} (b : Bool) (ε : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun i => if h : i.val < n then ε ⟨i.val, h⟩ else b

/-- All sign vectors on `Fin n` with prescribed parity `p`. -/
def signVecsWithParity : ∀ (n : Nat), Bool → List (Fin n → Bool)
  | 0, false => [fun i => Fin.elim0 i]
  | 0, true => []
  | n + 1, p =>
      (signVecsWithParity n p).map (signSnoc false) ++
      (signVecsWithParity n (!p)).map (signSnoc true)

/-- Auxiliary integer product of `(-1)^(ε i)` over `i < k` with `A i = true`. -/
def signCharAux : ∀ (k n : Nat), k ≤ n → (Fin n → Bool) → (Fin n → Bool) → Int
  | 0, _, _, _, _ => 1
  | k + 1, n, h, A, ε =>
      signCharAux k n (Nat.le_of_succ_le h) A ε *
        (if A ⟨k, h⟩ then (if ε ⟨k, h⟩ then -1 else 1) else 1)

/-- Sign character `χ_A(ε) = ∏_{i ∈ A} (-1)^(ε i) ∈ {-1, 1}` on the even-sign subgroup `E_n^+`. -/
def signChar {n : Nat} (A ε : Fin n → Bool) : Int :=
  signCharAux n n (Nat.le_refl n) A ε

/-- Auxiliary boolean equality check for functions on `Fin n`. -/
def finEqAux {α : Type} (eqb : α → α → Bool) :
    ∀ (k n : Nat), k ≤ n → (Fin n → α) → (Fin n → α) → Bool
  | 0, _, _, _, _ => true
  | k + 1, n, h, f, g =>
      finEqAux eqb k n (Nat.le_of_succ_le h) f g && eqb (f ⟨k, h⟩) (g ⟨k, h⟩)

/-- An element of the integral group algebra `Z[W(D_n)]`, represented as a formal integer linear
    combination of elements of `W(D_n)`. -/
abbrev AlgElem (n : Nat) := List (Int × WDn n)

/-- Scalar multiplication by `c : Int` in `Z[W(D_n)]`. -/
def algScale {n : Nat} (c : Int) (L : AlgElem n) : AlgElem n :=
  L.map (fun p => (c * p.1, p.2))

/-- Addition in `Z[W(D_n)]`. -/
def algAdd {n : Nat} (L₁ L₂ : AlgElem n) : AlgElem n :=
  L₁ ++ L₂

/-- Embed a permutation `σ ∈ S_n` into `W(D_n)` with trivial signs. -/
def wdnOfPerm {n : Nat} (σ : Perm n) : WDn n where
  perm := σ
  sign := fun _ => false
  even := by
    have h : ∀ (k : Nat) (hk : k ≤ n), signParityAux k n hk (fun _ => false) = false := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
          intro hk
          dsimp only [signParityAux]
          rw [ih (Nat.le_of_succ_le hk)]
          rfl
    exact h n (Nat.le_refl n)

/-- Embed a permutation `σ ∈ S_n` as a basis element of `Z[W(D_n)]`. -/
def permElem {n : Nat} (σ : Perm n) : AlgElem n :=
  [(1, wdnOfPerm σ)]

/-- Coefficient-level multiplication of two elements `L₁, L₂ ∈ Z[W(D_n)]` evaluated at `g`. -/
def algMulCoeff {n : Nat} (L₁ L₂ : AlgElem n) (g : WDn n) : Int :=
  L₁.foldr (fun p₁ acc₁ =>
    acc₁ + L₂.foldr (fun p₂ acc₂ =>
      if finEqAux (fun a b => decide (a.val = b.val)) n n (Nat.le_refl n)
           (fun i => p₁.2.perm.toFun (p₂.2.perm.toFun i)) g.perm.toFun &&
         finEqAux (fun a b => a == b) n n (Nat.le_refl n)
           (signXor (fun i => p₁.2.sign (p₂.2.perm.toFun i)) p₂.2.sign) g.sign
      then p₁.1 * p₂.1 + acc₂
      else acc₂) 0) 0

/-- The intrinsic type-`D_n` sign-character quasi-idempotent
    `c_A = ∑_{ε ∈ E_n^+} χ_A(ε) · (1, ε) ∈ Z[W(D_n)]`
    evaluated at any group element `g ∈ W(D_n)`. -/
def evenSignCoeff {n : Nat} (A : Fin n → Bool) (g : WDn n) : Int :=
  (signVecsWithParity n false).foldr (fun ε acc =>
    if finEqAux (fun a b => decide (a.val = b.val)) n n (Nat.le_refl n) (fun i => i) g.perm.toFun &&
       finEqAux (fun a b => a == b) n n (Nat.le_refl n) ε g.sign
    then signChar A ε + acc
    else acc) 0

/-- Product `(L · c_A)` evaluated at `g ∈ W(D_n)`. -/
def mulRightEvenSign {n : Nat} (L : AlgElem n) (A : Fin n → Bool) (g : WDn n) : Int :=
  L.foldr (fun p acc =>
    acc + (signVecsWithParity n false).foldr (fun ε acc₂ =>
      if finEqAux (fun a b => decide (a.val = b.val)) n n (Nat.le_refl n) p.2.perm.toFun g.perm.toFun &&
         finEqAux (fun a b => a == b) n n (Nat.le_refl n) (signXor p.2.sign ε) g.sign
      then p.1 * signChar A ε + acc₂
      else acc₂) 0) 0

/-- Product `(c_A · L)` evaluated at `g ∈ W(D_n)`. -/
def mulLeftEvenSign {n : Nat} (A : Fin n → Bool) (L : AlgElem n) (g : WDn n) : Int :=
  (signVecsWithParity n false).foldr (fun ε acc =>
    acc + L.foldr (fun p acc₂ =>
      if finEqAux (fun a b => decide (a.val = b.val)) n n (Nat.le_refl n) p.2.perm.toFun g.perm.toFun &&
         finEqAux (fun a b => a == b) n n (Nat.le_refl n) (signXor (fun i => ε (p.2.perm.toFun i)) p.2.sign) g.sign
      then signChar A ε * p.1 + acc₂
      else acc₂) 0) 0

/-- Product `(c_A · c_B)` evaluated at `g ∈ W(D_n)`. -/
def mulEvenSignEvenSign {n : Nat} (A B : Fin n → Bool) (g : WDn n) : Int :=
  (signVecsWithParity n false).foldr (fun ε₁ acc₁ =>
    acc₁ + (signVecsWithParity n false).foldr (fun ε₂ acc₂ =>
      if finEqAux (fun a b => decide (a.val = b.val)) n n (Nat.le_refl n) (fun i => i) g.perm.toFun &&
         finEqAux (fun a b => a == b) n n (Nat.le_refl n) (signXor ε₁ ε₂) g.sign
      then signChar A ε₁ * signChar B ε₂ + acc₂
      else acc₂) 0) 0

/-- Intrinsic type-`D_n` sign-character quasi-idempotent theorem (MO-95499):
    Directly in the group algebra `Z[W(D_n)]` (without reference to `W(B_n)`), for every `n : Nat`,
    subsets `A, B : Fin n → Bool`, and permutation `σ : Perm n`:
    1. Quasi-idempotence: `c_A * c_A = |E_n^+| · c_A`.
    2. Complement identification: `c_{A^c} = c_A` (yielding unordered bipartition labels `{λ, μ}`).
    3. Orthogonality: if `B ≠ A` and `B ≠ A^c`, then `c_A * c_B = 0`.
    4. Commutation with permutations preserving `{A, A^c}` (both the Young subgroup `S_A × S_{A^c}`
       and any complement-swapping permutation in the split case `|A| = |A^c|`):
       `σ · c_A = c_A · σ`.
    5. Splitting quasi-idempotents: for any involution `w₀ ∈ S_n` with `w₀² = 1` swapping `A` and
       `A^c`, `p₊ = 1 + w₀` and `p₋ = 1 - w₀` commute with `c_A`, satisfy `p₊ · p₋ = 0`, and
       `p₊ · c_A + p₋ · c_A = 2 · c_A`. -/
theorem main :
    (∀ (n : Nat) (A : Fin n → Bool) (g : WDn n),
      mulEvenSignEvenSign A A g =
        ((signVecsWithParity n false).length : Int) * evenSignCoeff A g) ∧
    (∀ (n : Nat) (A : Fin n → Bool) (g : WDn n),
      evenSignCoeff (fun i => !(A i)) g = evenSignCoeff A g) ∧
    (∀ (n : Nat) (A B : Fin n → Bool) (i₀ j₀ : Fin n),
      A i₀ ≠ B i₀ → A j₀ = B j₀ →
      ∀ g : WDn n, mulEvenSignEvenSign A B g = 0) ∧
    (∀ (n : Nat) (A : Fin n → Bool) (σ : Perm n),
      ((∀ i : Fin n, A (σ.toFun i) = A i) ∨ (∀ i : Fin n, A (σ.toFun i) = !(A i))) →
      ∀ g : WDn n, mulRightEvenSign (permElem σ) A g = mulLeftEvenSign A (permElem σ) g) ∧
    (∀ (n : Nat) (A : Fin n → Bool) (w₀ : Perm n),
      (∀ i : Fin n, w₀.toFun (w₀.toFun i) = i) →
      (∀ i : Fin n, A (w₀.toFun i) = !(A i)) →
      let pPlus : AlgElem n := algAdd (permElem (permId n)) (permElem w₀)
      let pMinus : AlgElem n := algAdd (permElem (permId n)) (algScale (-1) (permElem w₀))
      (∀ g : WDn n, mulRightEvenSign pPlus A g = mulLeftEvenSign A pPlus g) ∧
      (∀ g : WDn n, mulRightEvenSign pMinus A g = mulLeftEvenSign A pMinus g) ∧
      (∀ g : WDn n, mulRightEvenSign pPlus A g + mulRightEvenSign pMinus A g = 2 * evenSignCoeff A g) ∧
      (∀ g : WDn n, algMulCoeff pPlus pMinus g = 0)) := by
  sorry

end OMA.S_mo_95499
