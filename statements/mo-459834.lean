import Mathlib.Logic.Basic

/-!
# Multiplicities of components of a Springer fibre (mo-459834)

First-principles formalization of the scheme-theoretic Zariski tangent space of
type-A Springer fibres $\mathcal{B}_e = \mu^{-1}(e) = \pi^{-1}(e)$ on $\mathfrak{gl}_n(\mathbb{Z})$:

1. **Trace-duality criterion (all $n$)**: For every strictly upper triangular matrix
   $x \in \mathfrak{n}_n$, every $Y \in \mathfrak{n}_n^-$, and every $Z \in \mathfrak{b}_n$,
   $\operatorname{tr}(Z \cdot \pi_{\mathfrak{b}_n^-}([x, Y])) = \operatorname{tr}([Z, x] \cdot Y)$.
   Consequently, $Y \in T_B \mu^{-1}(x) \iff Y \in [\mathfrak{b}_n, x]^{\perp_{\operatorname{tr}}}$,
   connecting generic multiplicity $1$ of a component $X_T$ directly to the existence
   of a dense $B$-orbit in the corresponding orbital variety $\mathcal{V}_T$.
2. **$B$-invariance of superdiagonal support (all $n$)**: Conjugation of $x \in \mathfrak{n}_n$
   by an invertible upper-triangular matrix $b \in B_n(\mathbb{Z})$ preserves the
   vanishing pattern of the superdiagonal entries $x_{i, i+1}$, separating distinct
   orbital varieties / irreducible components.
3. **Zero and regular nilpotents (all $n$)**: For $e = 0$, every $Y \in \mathfrak{n}_n^-$ lies in
   $T_B \mu^{-1}(0)$; for the regular Jordan block $J_n$, $J_n^n = 0$ and
   $T_B \mu^{-1}(J_n) = \{0\}$ (reduced point of multiplicity $1$).
4. **Subregular hook type $(n-1, 1)$ (all $n \ge 2$, all $n-1$ components)**:
   The $n - 1$ explicit matrices $x_{n, k} \in \mathfrak{n}_n$ ($0 \le k < n - 1$) each have
   exact Jordan type $(n-1, 1)$ ($x_{n,k}^{n-1} = 0$, $x_{n,k}^{n-2} \neq 0$), are pairwise
   non-$B_n(\mathbb{Z})$-conjugate, and satisfy
   $T_B \mu^{-1}(x_{n,k}) = \mathbb{Z} \cdot E_{k+1, k}$ (1-dimensional, smooth and
   generically reduced of multiplicity $1$).
5. **Two-row type $(2, 2)$ in $\mathfrak{sl}_4$**: Both irreducible components have
   explicit non-$B_4(\mathbb{Z})$-conjugate generic representatives $x_1 = E_{0,1} + E_{2,3}$
   and $x_2 = E_{0,3} + E_{1,2}$ with exact 2-dimensional Zariski tangent spaces
   (matching $\dim \mathcal{B}_{(2,2)} = 2$, multiplicity $1$), while the intersection
   representative $x_{\mathrm{sing}} = E_{0,2} + E_{1,3}$ has exact 3-dimensional
   Zariski tangent space.
-/

namespace OMA.S_mo_459834

/-- An `n × n` integer matrix. -/
abbrev Mat (n : Nat) := Fin n → Fin n → Int

/-- Finite sum over `Fin n`. -/
def sumFin : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

/-- Zero `n × n` matrix. -/
def matZero (n : Nat) : Mat n := fun _ _ => 0

/-- Identity `n × n` matrix. -/
def matId (n : Nat) : Mat n := fun i j => if i = j then 1 else 0

/-- Elementary matrix unit `E_{a, b}`. -/
def elemMat {n : Nat} (a b : Fin n) : Mat n :=
  fun i j => if i = a ∧ j = b then 1 else 0

/-- Scalar multiplication on `Mat n`. -/
def matSmul {n : Nat} (c : Int) (A : Mat n) : Mat n :=
  fun i j => c * A i j

/-- Matrix addition on `Mat n`. -/
def matAdd {n : Nat} (A B : Mat n) : Mat n :=
  fun i j => A i j + B i j

/-- Matrix multiplication on `Mat n`. -/
def matMul {n : Nat} (A B : Mat n) : Mat n :=
  fun i j => sumFin n (fun k => A i k * B k j)

/-- Lie bracket `[A, B] = A B - B A`. -/
def matBracket {n : Nat} (A B : Mat n) : Mat n :=
  fun i j => matMul A B i j - matMul B A i j

/-- Matrix trace. -/
def matTrace {n : Nat} (A : Mat n) : Int :=
  sumFin n (fun i => A i i)

/-- Non-negative matrix power `A^k`. -/
def matPow {n : Nat} (A : Mat n) : Nat → Mat n
  | 0 => matId n
  | k + 1 => matMul A (matPow A k)

/-- Upper-triangular Borel subalgebra `b_n`. -/
def IsUpper {n : Nat} (A : Mat n) : Prop :=
  ∀ i j : Fin n, j.val < i.val → A i j = 0

/-- Strictly upper-triangular nilradical `n_n`. -/
def IsStrictlyUpper {n : Nat} (A : Mat n) : Prop :=
  ∀ i j : Fin n, j.val ≤ i.val → A i j = 0

/-- Strictly lower-triangular subalgebra `n_n^-` (tangent space to the flag variety `G/B` at `B`). -/
def IsStrictlyLower {n : Nat} (A : Mat n) : Prop :=
  ∀ i j : Fin n, i.val ≤ j.val → A i j = 0

/-- Projection onto the weakly lower-triangular subalgebra `b_n^-`. -/
def projLowerWeak {n : Nat} (A : Mat n) : Mat n :=
  fun i j => if j.val ≤ i.val then A i j else 0

/-- Linearized differential of the scheme-theoretic Springer fibre equations `g⁻¹ e g ∈ n_n` at `g = I`. -/
def springerDiff {n : Nat} (x Y : Mat n) : Mat n :=
  projLowerWeak (matBracket x Y)

/-- Membership in the Zariski tangent space `T_B μ⁻¹(x)` of the scheme-theoretic Springer fibre. -/
def InSpringerTangent {n : Nat} (x Y : Mat n) : Prop :=
  IsStrictlyLower Y ∧ springerDiff x Y = matZero n

/-- Conjugacy by an invertible upper-triangular Borel matrix in `B_n(ℤ)`. -/
def IsBorelConjugate {n : Nat} (x y : Mat n) : Prop :=
  ∃ b bInv : Mat n, IsUpper b ∧ IsUpper bInv ∧
    matMul b bInv = matId n ∧ matMul bInv b = matId n ∧
    matMul (matMul b x) bInv = y

/-- Regular nilpotent Jordan block `J_n = ∑_{i=0}^{n-2} E_{i, i+1}`. -/
def regularNilp (n : Nat) : Mat n :=
  fun i j => if i.val + 1 = j.val then 1 else 0

/-- Generic representative `x_{n, k} ∈ n_n` of the `k`-th orbital variety for subregular hook type `(n-1, 1)`. -/
def subregNilp (n : Nat) (k : Fin (n - 1)) : Mat n :=
  fun i j =>
    if (i.val + 1 = j.val ∧ i.val ≠ k.val) ∨
       (0 < k.val ∧ k.val + 2 < n ∧ i.val = k.val ∧ j.val = k.val + 2)
    then 1 else 0

/-- Generic representative `E_{0,1} + E_{2,3}` for component 1 of two-row type `(2, 2)` in `sl_4`. -/
def twoRowC1 : Mat 4 :=
  matAdd (elemMat ⟨0, by decide⟩ ⟨1, by decide⟩) (elemMat ⟨2, by decide⟩ ⟨3, by decide⟩)

/-- Generic representative `E_{0,3} + E_{1,2}` for component 2 of two-row type `(2, 2)` in `sl_4`. -/
def twoRowC2 : Mat 4 :=
  matAdd (elemMat ⟨0, by decide⟩ ⟨3, by decide⟩) (elemMat ⟨1, by decide⟩ ⟨2, by decide⟩)

/-- Singular intersection representative `E_{0,2} + E_{1,3}` of two-row type `(2, 2)` in `sl_4`. -/
def twoRowSing : Mat 4 :=
  matAdd (elemMat ⟨0, by decide⟩ ⟨2, by decide⟩) (elemMat ⟨1, by decide⟩ ⟨3, by decide⟩)

/-- Main theorem for `mo-459834`: scheme-theoretic Springer fibre tangent-space duality,
Borel superdiagonal invariance, regular/zero reducedness, complete all-`n` subregular
hook `(n-1, 1)` component multiplicity-1 classification, and two-row `(2, 2)` smooth
components versus singular intersection tangent jump. -/
theorem main :
    -- 1. Trace-duality between the Springer fibre differential and the Borel adjoint action
    (∀ (n : Nat) (x Y Z : Mat n),
      IsStrictlyUpper x → IsStrictlyLower Y → IsUpper Z →
      matTrace (matMul Z (springerDiff x Y)) = matTrace (matMul (matBracket Z x) Y)) ∧
    (∀ (n : Nat) (x Y : Mat n),
      IsStrictlyUpper x → IsStrictlyLower Y →
      (InSpringerTangent x Y ↔
        ∀ Z : Mat n, IsUpper Z → matTrace (matMul (matBracket Z x) Y) = 0)) ∧
    -- 2. Borel conjugacy preserves the superdiagonal vanishing pattern
    (∀ (n : Nat) (x y : Mat n),
      IsStrictlyUpper x → IsBorelConjugate x y →
      ∀ (i : Fin n) (hi : i.val + 1 < n),
        (y i ⟨i.val + 1, hi⟩ = 0 ↔ x i ⟨i.val + 1, hi⟩ = 0)) ∧
    -- 3. Zero nilpotent (smooth reduced `G/B`) and regular nilpotent (reduced point)
    (∀ (n : Nat) (Y : Mat n), IsStrictlyLower Y → InSpringerTangent (matZero n) Y) ∧
    (∀ (n : Nat),
      IsStrictlyUpper (regularNilp n) ∧
      matPow (regularNilp n) n = matZero n ∧
      ∀ Y : Mat n, InSpringerTangent (regularNilp n) Y → Y = matZero n) ∧
    -- 4. Subregular hook `(n-1, 1)` for all `n ≥ 2` and all `n - 1` components
    (∀ (n : Nat), 2 ≤ n →
      (∀ k : Fin (n - 1),
        IsStrictlyUpper (subregNilp n k) ∧
        matPow (subregNilp n k) (n - 1) = matZero n ∧
        matPow (subregNilp n k) (n - 2) ≠ matZero n ∧
        ∀ Y : Mat n,
          InSpringerTangent (subregNilp n k) Y ↔
          ∃ c : Int, Y = matSmul c
            (elemMat ⟨k.val + 1, by omega⟩ ⟨k.val, by omega⟩)) ∧
      (∀ k₁ k₂ : Fin (n - 1), k₁ ≠ k₂ →
        ¬ IsBorelConjugate (subregNilp n k₁) (subregNilp n k₂))) ∧
    -- 5. Two-row type `(2, 2)` in `sl_4`: two distinct smooth components (dim 2) + singular intersection (dim 3)
    (IsStrictlyUpper twoRowC1 ∧ matPow twoRowC1 2 = matZero 4 ∧ twoRowC1 ≠ matZero 4 ∧
     IsStrictlyUpper twoRowC2 ∧ matPow twoRowC2 2 = matZero 4 ∧ twoRowC2 ≠ matZero 4 ∧
     IsStrictlyUpper twoRowSing ∧ matPow twoRowSing 2 = matZero 4 ∧ twoRowSing ≠ matZero 4 ∧
     ¬ IsBorelConjugate twoRowC1 twoRowC2 ∧
     (∀ Y : Mat 4, InSpringerTangent twoRowC1 Y ↔
       ∃ a b : Int, Y = matAdd
         (matSmul a (elemMat ⟨2, by decide⟩ ⟨1, by decide⟩))
         (matSmul b (matAdd (elemMat ⟨2, by decide⟩ ⟨0, by decide⟩)
                            (elemMat ⟨3, by decide⟩ ⟨1, by decide⟩)))) ∧
     (∀ Y : Mat 4, InSpringerTangent twoRowC2 Y ↔
       ∃ a b : Int, Y = matAdd
         (matSmul a (elemMat ⟨1, by decide⟩ ⟨0, by decide⟩))
         (matSmul b (elemMat ⟨3, by decide⟩ ⟨2, by decide⟩))) ∧
     (∀ Y : Mat 4, InSpringerTangent twoRowSing Y ↔
       ∃ a b c : Int, Y = matAdd
         (matAdd (matSmul a (elemMat ⟨1, by decide⟩ ⟨0, by decide⟩))
                 (matSmul b (elemMat ⟨2, by decide⟩ ⟨1, by decide⟩)))
         (matSmul c (elemMat ⟨3, by decide⟩ ⟨2, by decide⟩)))) := by
  sorry

end OMA.S_mo_459834
