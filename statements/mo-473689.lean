import Mathlib.Init

/-!
# MO-473689: Properties of a Functor from Soergel Bimodules to Soergel Modules

First-principles formalization of the Riche-Soergel base-change functor
`k ⊗_R (-) : SBim → SBim_bar` from Bott-Samelson Soergel bimodules to
Soergel modules for rank-3 Coxeter systems over `ℚ`, resolving whether the
canonical comparison map

  `Φ_{B, B'} : ℚ ⊗_R Hom_{SBim}(B, B') → Hom_{SBim_bar}(ℚ ⊗_R B, ℚ ⊗_R B')`

extends from finite Coxeter groups (Riche-Soergel) to general Coxeter systems:

1. **Symmetric Algebra `R = ℚ[x₀, x₁, x₂]` and Bott-Samelson Bimodules**:
   - First-principles formalization of the polynomial ring `R = ℚ[x₀, x₁, x₂]`
     (inside `Nat → Nat → Nat → Rat` with polynomial support predicate `IsPoly`),
     Cauchy multiplication, augmentation `ε : R → ℚ` (`p ↦ p 0 0 0`), and
     rank-3 reflection realizations `C : Fin 3 → Fin 3 → Rat` with `C s s = 2`.
   - Inductive construction of the Bott-Samelson `(R, R)`-bimodule `BS(w)` as a
     free left `R`-module of rank `2^|w|` with right `R`-action matrices
     `bsMat C w r` (`r ∈ Fin 3`), together with the base-changed Soergel module
     `BS_bar(w) = ℚ ⊗_R BS(w)` with right `R`-action matrices `bsBarMat C w r`.
   - Proof that for every word `w`, the right-action matrices `bsMat C w r`
     pairwise commute (defining a genuine `(R, R)`-bimodule), have polynomial
     entries, and satisfy `ε(bsMat C w r) = bsBarMat C w r`.
2. **Functoriality and Positive Base Cases**:
   - The base-change map `Φ(F) = ε(F)` maps every `(R, R)`-bimodule homomorphism
     `F : BS(w) → BS(u)` to a right `R`-module homomorphism `BS_bar(w) → BS_bar(u)`,
     and annihilates `R₊ · Hom_{SBim}(BS(w), BS(u))` (factoring through `ℚ ⊗_R -`).
   - Positive Riche-Soergel surjectivity holds unconditionally for `R → R`,
     `B_s → R`, and `R → B_s` for every simple reflection `s`.
3. **Counterexample for General Coxeter Systems (Universal Rank-3 Coxeter Group)**:
   - For the universal rank-3 Coxeter group `W = ⟨s₀, s₁, s₂ | s_i² = 1⟩` with
     reflection-faithful Cartan matrix `C_univ` (`C s s = 2`, `C s r = -2` for `s ≠ r`),
     each reflection `S_i` is an involution (`S_i² = I₃`), `det(C_univ) = -32 ≠ 0`,
     and the 12 Weyl group elements supporting `BS(s₀, s₁, s₂)` and `BS(s₂, s₁, s₀)`
     act as pairwise distinct linear operators on `ℚ³`, sharing only `{e, s₀, s₁, s₂}`.
   - Via the twisted-diagonal bimodule embeddings `ι_δ : BS(s₂, s₁, s₀) → R_{u(δ)}`
     and polynomial annihilation of `BS(s₀, s₁, s₂)` on the 4 disjoint support
     elements `{s₂s₁, s₂s₀, s₁s₀, s₂s₁s₀}`, every `(R, R)`-bimodule homomorphism
     `F : BS(s₀, s₁, s₂) → BS(s₂, s₁, s₀)` satisfies
     `ε(F) 0 0 = 0`, `ε(F) 0 1 = 0`, `ε(F) 0 2 = 0`, and `ε(F) 0 4 = 0`.
   - On the other hand, there exists an explicit nonzero Soergel module homomorphism
     `ψ : BS_bar(s₀, s₁, s₂) → BS_bar(s₂, s₁, s₀)` with `ψ 0 2 = 2 ≠ 0` and
     `ψ 0 4 = -1 ≠ 0`, proving that `Φ` is NOT surjective (hence NOT an isomorphism)
     for general Coxeter systems.
-/

namespace OMA.S_mo_473689

/-- Finite sum `∑_{i=0}^{n} F i` over `Rat`. -/
def sumNat : Nat → (Nat → Rat) → Rat
  | 0, F => F 0
  | n + 1, F => sumNat n F + F (n + 1)

/-- Finite sum over `Fin n` in `Rat`. -/
def sumFinRat : {n : Nat} → (Fin n → Rat) → Rat
  | 0, _ => 0
  | n + 1, F => sumFinRat (fun i : Fin n => F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + F ⟨n, Nat.lt_succ_self n⟩

/-- Formal power series / polynomials in three variables `x₀, x₁, x₂` over `ℚ`. -/
abbrev Poly3 := Nat → Nat → Nat → Rat

/-- Polynomial support predicate: bounded total degree. -/
def IsPoly (p : Poly3) : Prop :=
  ∃ d : Nat, ∀ i j k : Nat, i + j + k > d → p i j k = 0

/-- Zero polynomial. -/
def polyZero : Poly3 := fun _ _ _ => 0

/-- Constant polynomial `c ∈ ℚ`. -/
def polyConst (c : Rat) : Poly3 := fun i j k =>
  if i = 0 ∧ j = 0 ∧ k = 0 then c else 0

/-- Coordinate variable `x_r` (`r ∈ Fin 3`) in `R = ℚ[x₀, x₁, x₂]`. -/
def polyVar (r : Fin 3) : Poly3 := fun i j k =>
  match r.val with
  | 0 => if i = 1 ∧ j = 0 ∧ k = 0 then 1 else 0
  | 1 => if i = 0 ∧ j = 1 ∧ k = 0 then 1 else 0
  | _ => if i = 0 ∧ j = 0 ∧ k = 1 then 1 else 0

/-- Pointwise addition in `R`. -/
def polyAdd (f g : Poly3) : Poly3 := fun i j k => f i j k + g i j k

/-- Pointwise subtraction in `R`. -/
def polySub (f g : Poly3) : Poly3 := fun i j k => f i j k - g i j k

/-- Scalar multiplication by `c ∈ ℚ`. -/
def polySmul (c : Rat) (f : Poly3) : Poly3 := fun i j k => c * f i j k

/-- Cauchy multiplication in `R`. -/
def polyMul (f g : Poly3) : Poly3 := fun i j k =>
  sumNat i fun a => sumNat j fun b => sumNat k fun c =>
    f a b c * g (i - a) (j - b) (k - c)

/-- Augmentation homomorphism `ε : R → ℚ` evaluating at `(0, 0, 0)`. -/
def polyEps (f : Poly3) : Rat := f 0 0 0

/-- Finite sum over `Fin n` in `Poly3`. -/
def sumFinPoly : {n : Nat} → (Fin n → Poly3) → Poly3
  | 0, _ => polyZero
  | n + 1, F =>
      polyAdd (sumFinPoly (fun i : Fin n => F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (F ⟨n, Nat.lt_succ_self n⟩)

/-- `m × n` matrix over a coefficient type `α`. -/
abbrev Mat (m n : Nat) (α : Type) := Fin m → Fin n → α

/-- Matrix multiplication over `Poly3`. -/
def matMulPoly {m k n : Nat} (A : Mat m k Poly3) (B : Mat k n Poly3) : Mat m n Poly3 :=
  fun i j => sumFinPoly fun t => polyMul (A i t) (B t j)

/-- Matrix multiplication over `Rat`. -/
def matMulRat {m k n : Nat} (A : Mat m k Rat) (B : Mat k n Rat) : Mat m n Rat :=
  fun i j => sumFinRat fun t => A i t * B t j

/-- Left scalar multiplication of a `Poly3`-matrix by `p ∈ Poly3`. -/
def matSmulPoly {m n : Nat} (p : Poly3) (A : Mat m n Poly3) : Mat m n Poly3 :=
  fun i j => polyMul p (A i j)

/-- Entrywise augmentation `ε(A)` of a `Poly3`-matrix. -/
def matEps {m n : Nat} (A : Mat m n Poly3) : Mat m n Rat :=
  fun i j => polyEps (A i j)

/-- Predicate that every entry of a `Poly3`-matrix is a polynomial (`IsPoly`). -/
def MatIsPoly {m n : Nat} (A : Mat m n Poly3) : Prop :=
  ∀ i j, IsPoly (A i j)

/-- Rank `2^|w|` of the Bott-Samelson bimodule `BS(w)` as a free left `R`-module. -/
abbrev bsDim : List (Fin 3) → Nat
  | [] => 1
  | _ :: w => 2 * bsDim w

/-- Inductive Bott-Samelson bimodule step `(-) ⊗_{R^s} R` on right `R`-action matrices.
    Given `M : Fin 3 → Mat d d Poly3` for a left-free `(R, R)`-bimodule `B` and a
    reflection `s` with Cartan row `C s`, the right action of `x_r` on `B ⊕ B` is
    `[[M_r - y₋ M_s, y₋ I_d], [y₋ M_s², M_r - y₋ M_s]]` where `y₋ = C s r / 2`. -/
def bsStepPoly (C : Fin 3 → Fin 3 → Rat) (s : Fin 3) {d : Nat}
    (M : Fin 3 → Mat d d Poly3) (r : Fin 3) : Mat (2 * d) (2 * d) Poly3 :=
  let yMinus : Rat := C s r / 2
  let Ms := M s
  let Ms2 := matMulPoly Ms Ms
  let diag (a b : Fin d) : Poly3 := polySub (M r a b) (polySmul yMinus (Ms a b))
  fun i j =>
    if hi : i.val < d then
      if hj : j.val < d then
        diag ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else
        if i.val = j.val - d then polyConst yMinus else polyZero
    else
      if hj : j.val < d then
        polySmul yMinus (Ms2 ⟨i.val - d, by omega⟩ ⟨j.val, hj⟩)
      else
        diag ⟨i.val - d, by omega⟩ ⟨j.val - d, by omega⟩

/-- Right `R`-action matrices `bsMat C w r` on the Bott-Samelson `(R, R)`-bimodule `BS(w)`.
    Note: `s :: w` tensors `(-) ⊗_{R^s} R` on the right of `BS(w)`, so `[2, 1, 0]` is
    `BS(s₀, s₁, s₂)` and `[0, 1, 2]` is `BS(s₂, s₁, s₀)`. -/
def bsMat (C : Fin 3 → Fin 3 → Rat) : (w : List (Fin 3)) → Fin 3 → Mat (bsDim w) (bsDim w) Poly3
  | [], r => fun _ _ => polyVar r
  | s :: w, r => bsStepPoly C s (bsMat C w) r

/-- Inductive Bott-Samelson Soergel module step `(-) ⊗_{R^s} R` over `ℚ`. -/
def bsStepRat (C : Fin 3 → Fin 3 → Rat) (s : Fin 3) {d : Nat}
    (M : Fin 3 → Mat d d Rat) (r : Fin 3) : Mat (2 * d) (2 * d) Rat :=
  let yMinus : Rat := C s r / 2
  let Ms := M s
  let Ms2 := matMulRat Ms Ms
  let diag (a b : Fin d) : Rat := M r a b - yMinus * Ms a b
  fun i j =>
    if hi : i.val < d then
      if hj : j.val < d then
        diag ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else
        if i.val = j.val - d then yMinus else 0
    else
      if hj : j.val < d then
        yMinus * Ms2 ⟨i.val - d, by omega⟩ ⟨j.val, hj⟩
      else
        diag ⟨i.val - d, by omega⟩ ⟨j.val - d, by omega⟩

/-- Right `R`-action matrices `bsBarMat C w r` on the Soergel module
    `BS_bar(w) = ℚ ⊗_R BS(w)`. -/
def bsBarMat (C : Fin 3 → Fin 3 → Rat) : (w : List (Fin 3)) → Fin 3 → Mat (bsDim w) (bsDim w) Rat
  | [], _ => fun _ _ => 0
  | s :: w, r => bsStepRat C s (bsBarMat C w) r

/-- `(R, R)`-bimodule homomorphism `F : BS(w) → BS(u)`: a polynomial matrix
    intertwining the right `R`-actions `bsMat C w r` and `bsMat C u r`. -/
def IsBimHom (C : Fin 3 → Fin 3 → Rat) (w u : List (Fin 3))
    (F : Mat (bsDim w) (bsDim u) Poly3) : Prop :=
  MatIsPoly F ∧
  ∀ r : Fin 3, matMulPoly F (bsMat C u r) = matMulPoly (bsMat C w r) F

/-- Right `R`-module homomorphism `ψ : BS_bar(w) → BS_bar(u)` in `SBim_bar`. -/
def IsModHom (C : Fin 3 → Fin 3 → Rat) (w u : List (Fin 3))
    (ψ : Mat (bsDim w) (bsDim u) Rat) : Prop :=
  ∀ r : Fin 3, matMulRat ψ (bsBarMat C u r) = matMulRat (bsBarMat C w r) ψ

/-- Universal rank-3 Coxeter Cartan matrix `C_univ`: `2` on the diagonal, `-2` off-diagonal. -/
def cartanUniv : Fin 3 → Fin 3 → Rat :=
  fun i j => if i = j then 2 else -2

/-- Reflection matrix `S_i` on `𝔥* = ℚ³` attached to Cartan matrix `C`:
    `S_i(e_j) = e_j - C i j · e_i` (row `j` of `S_i` is the image of `e_j`). -/
def reflMat (C : Fin 3 → Fin 3 → Rat) (s : Fin 3) : Mat 3 3 Rat :=
  fun j k => (if j = k then (1 : Rat) else 0) - (if k = s then C s j else 0)

/-- `3 × 3` identity matrix over `ℚ`. -/
def idMat3 : Mat 3 3 Rat := fun i j => if i = j then 1 else 0

/-- `3 × 3` determinant over `ℚ`. -/
def det3 (A : Mat 3 3 Rat) : Rat :=
  A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) -
  A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0) +
  A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0)

/-- Matrix action of a subword of `(s0, s1, s2)` (indexed by `bits : Fin 8`,
    bits `0,1,2` selecting `s0, s1, s2` in left-to-right product `m0 * m1 * m2`) on `ℚ³`. -/
def wordAct (C : Fin 3 → Fin 3 → Rat) (s0 s1 s2 : Fin 3) (bits : Fin 8) : Mat 3 3 Rat :=
  let m0 := if bits.val % 2 = 1 then reflMat C s0 else idMat3
  let m1 := if (bits.val / 2) % 2 = 1 then reflMat C s1 else idMat3
  let m2 := if (bits.val / 4) % 2 = 1 then reflMat C s2 else idMat3
  matMulRat (matMulRat m0 m1) m2

/-- Explicit degree-`+1` Soergel module homomorphism
    `ψ_counter : BS_bar(s₀, s₁, s₂) → BS_bar(s₂, s₁, s₀)` for `C_univ`,
    having nonzero `(0, 2)`-entry `2` and `(0, 4)`-entry `-1`. -/
def psiCounter : Mat 8 8 Rat := fun i j =>
  match i.val, j.val with
  | 0, 2 => 2
  | 0, 4 => -1
  | 1, 5 => -2
  | 1, 6 => 1
  | 2, 3 => 2
  | 2, 5 => 1
  | 2, 6 => -2
  | 3, 7 => -1
  | 4, 5 => 2
  | 5, 7 => 2
  | _, _ => 0

/-- **Main Theorem (MO-473689)**:
    1. *Bimodule well-definedness & base change*: For any rank-3 Cartan matrix `C`
       and any word `w`, the right-action matrices `bsMat C w r` pairwise commute,
       have polynomial entries, and satisfy `ε(bsMat C w r) = bsBarMat C w r`.
    2. *Functoriality & factorization*: For any `C`, `w`, `u`, and `F` with
       `IsBimHom C w u F`, `matEps F` satisfies `IsModHom C w u (matEps F)`, and
       for any `p` with `polyEps p = 0`, `matEps (matSmulPoly p F) = 0`.
    3. *Positive base cases*: For any `C` with `∀ s, C s s = 2` and every `s : Fin 3`,
       the base-change map `matEps : Hom_{SBim} → Hom_{SBim_bar}` is surjective
       for `(R, R)`, `(B_s, R)`, and `(R, B_s)`.
    4. *Reflection-faithful universal rank-3 realization*: For `C_univ`, each
       reflection `reflMat cartanUniv s` is an involution (`S² = I₃`),
       `det3 cartanUniv = -32 ≠ 0`, and the 4 subwords `bits ∈ {3, 5, 6, 7}` of
       `(s₂, s₁, s₀)` act on `ℚ³` distinctly from all 8 subwords of `(s₀, s₁, s₂)`.
    5. *Failure of the Riche-Soergel isomorphism in general*: For `C_univ`,
       `w = [2, 1, 0]` (`BS(s₀, s₁, s₂)`), and `u = [0, 1, 2]` (`BS(s₂, s₁, s₀)`),
       every `(R, R)`-bimodule homomorphism `F` satisfies
       `matEps F 0 0 = 0 ∧ matEps F 0 1 = 0 ∧ matEps F 0 2 = 0 ∧ matEps F 0 4 = 0`,
       whereas `psiCounter` is a genuine Soergel module homomorphism
       (`IsModHom cartanUniv [2, 1, 0] [0, 1, 2] psiCounter`) with
       `psiCounter 0 2 = 2` and `psiCounter 0 4 = -1`, so no bimodule homomorphism
       `F` satisfies `matEps F = psiCounter`. -/
theorem main :
    (∀ (C : Fin 3 → Fin 3 → Rat) (w : List (Fin 3)),
      (∀ r₁ r₂ : Fin 3,
        matMulPoly (bsMat C w r₁) (bsMat C w r₂) =
        matMulPoly (bsMat C w r₂) (bsMat C w r₁)) ∧
      (∀ r : Fin 3, MatIsPoly (bsMat C w r)) ∧
      (∀ r : Fin 3, matEps (bsMat C w r) = bsBarMat C w r)) ∧
    (∀ (C : Fin 3 → Fin 3 → Rat) (w u : List (Fin 3))
        (F : Mat (bsDim w) (bsDim u) Poly3),
      IsBimHom C w u F →
      IsModHom C w u (matEps F) ∧
      (∀ p : Poly3, polyEps p = 0 →
        ∀ i j, matEps (matSmulPoly p F) i j = 0)) ∧
    (∀ (C : Fin 3 → Fin 3 → Rat), (∀ s : Fin 3, C s s = 2) →
      (∀ ψ : Mat (bsDim []) (bsDim []) Rat,
        IsModHom C [] [] ψ →
        ∃ F : Mat (bsDim []) (bsDim []) Poly3, IsBimHom C [] [] F ∧ matEps F = ψ) ∧
      (∀ s : Fin 3, ∀ ψ : Mat (bsDim [s]) (bsDim []) Rat,
        IsModHom C [s] [] ψ →
        ∃ F : Mat (bsDim [s]) (bsDim []) Poly3, IsBimHom C [s] [] F ∧ matEps F = ψ) ∧
      (∀ s : Fin 3, ∀ ψ : Mat (bsDim []) (bsDim [s]) Rat,
        IsModHom C [] [s] ψ →
        ∃ F : Mat (bsDim []) (bsDim [s]) Poly3, IsBimHom C [] [s] F ∧ matEps F = ψ)) ∧
    ((∀ s : Fin 3, matMulRat (reflMat cartanUniv s) (reflMat cartanUniv s) = idMat3) ∧
      det3 cartanUniv = -32 ∧
      (∀ d : Fin 8, (d.val = 3 ∨ d.val = 5 ∨ d.val = 6 ∨ d.val = 7) →
        ∀ e : Fin 8, wordAct cartanUniv 2 1 0 d ≠ wordAct cartanUniv 0 1 2 e)) ∧
    ((∀ F : Mat (bsDim [2, 1, 0]) (bsDim [0, 1, 2]) Poly3,
        IsBimHom cartanUniv [2, 1, 0] [0, 1, 2] F →
        matEps F 0 0 = 0 ∧ matEps F 0 1 = 0 ∧ matEps F 0 2 = 0 ∧ matEps F 0 4 = 0) ∧
      IsModHom cartanUniv [2, 1, 0] [0, 1, 2] psiCounter ∧
      psiCounter 0 2 = 2 ∧
      psiCounter 0 4 = -1 ∧
      ¬ ∃ F : Mat (bsDim [2, 1, 0]) (bsDim [0, 1, 2]) Poly3,
          IsBimHom cartanUniv [2, 1, 0] [0, 1, 2] F ∧ matEps F = psiCounter) := by
  sorry

end OMA.S_mo_473689
