import Mathlib.Data.Matrix.Mul

/-!
# Problem mo-492612: $n$-representation-finite homogeneous algebras

Reference:
- MathOverflow 492612 (Mare, 2025-05-14):
  $n$-representation-finite homogenous algebras.
- M. Herschend and O. Iyama, "$n$-representation-finite algebras and twisted
  fractionally Calabi-Yau algebras", Bull. Lond. Math. Soc. 43 (2011), 449-456.

For a finite-dimensional algebra $A$ of global dimension $n$ with simple modules
indexed by a finite type $\iota$, the Cartan matrix $C_{ij} = \dim \mathrm{Hom}_A(P_j, P_i)$
is unimodular over $\mathbb{Z}$: column $j$ of $C$ is $[P_j]$ and column $j$ of $C^T$ is
$[I_j]$ in $K_0(A)$. On $K_0(A)$, the Nakayama functor $\nu$ acts in the projective basis
by $N = C^{-1} C^T$ (satisfying $C N = C^T$), and the higher Auslander-Reiten translate
$\tau_n = \tau \Omega^{n-1} = \nu[-n]$ acts in the simple basis by
$\tau_n = (-1)^n C^T C^{-1}$.

An $n$-representation-finite algebra is $l$-homogeneous with permutation $\sigma$ if
$\tau_n^l I_j \cong P_{\sigma(j)}$ for all $j$. We formalize from first principles:
1. The Herschend-Iyama equivalence on $K_0(A)$: $l$-homogeneity in global dimension $n$
   holds if and only if $N^{l+1} = (-1)^{nl} P_\sigma$ (the twisted $\frac{nl}{l+1}$-CY
   relation).
2. General Kronecker tensor product closure: the tensor product of an $l$-homogeneous
   $n_1$-datum and an $l$-homogeneous $n_2$-datum is an $l$-homogeneous $(n_1+n_2)$-datum
   with product permutation $\sigma_1 \times \sigma_2$; hence $l$-homogeneous Cartan data
   exist in every global dimension $n \ge 1$ (with $l=1$ of rank $3^n$ and $l=2$ of rank $4^n$).
3. Explicit verification of the canonical homogeneous families cited in mo-492612:
   symmetric Dynkin quivers ($A_3^{\mathrm{alt}}$, $A_5^{\mathrm{sym}}$, $D_4^{\mathrm{star}}$)
   for $n=1$ and the canonical algebra of type $[2,2,2,2]$ for $n=2$.
4. All-$l$, all-$\sigma$ impossibility of homogeneity for non-symmetric Dynkin quivers
   ($A_2$, linearly oriented $A_3$, and alternating $A_4$), showing that symmetry of the
   orientation is strictly necessary.
-/

namespace OMA.S_mo_492612

/-- A unimodular integer Cartan datum of a finite-dimensional algebra of finite global
dimension with simple modules indexed by `ι`. Column `j` of `C` is `[P_j]` and column `j`
of `Cᵀ` is `[I_j]` in `K_0(A)`. -/
structure CartanDatum (ι : Type) [Fintype ι] [DecidableEq ι] where
  C : Matrix ι ι ℤ
  Cinv : Matrix ι ι ℤ
  mul_inv : C * Cinv = 1
  inv_mul : Cinv * C = 1

/-- The Nakayama matrix `N = C⁻¹ Cᵀ` in the basis of indecomposable projectives. -/
def nakayama {ι : Type} [Fintype ι] [DecidableEq ι] (D : CartanDatum ι) : Matrix ι ι ℤ :=
  D.Cinv * D.C.transpose

/-- The higher Auslander-Reiten translate `τ_n = (-1)^n Cᵀ C⁻¹` on `K_0(A)` in the
basis of simple modules. -/
def tauN {ι : Type} [Fintype ι] [DecidableEq ι] (n : ℕ) (D : CartanDatum ι) : Matrix ι ι ℤ :=
  ((-1 : ℤ) ^ n) • (D.C.transpose * D.Cinv)

/-- The permutation matrix `P_σ` whose `j`-th column is the standard basis vector `e_{σ j}`,
so that `(C * permMatrix σ)` has `j`-th column equal to the `σ j`-th column of `C`. -/
def permMatrix {ι : Type} [DecidableEq ι] (σ : Equiv.Perm ι) : Matrix ι ι ℤ :=
  Matrix.of fun i j => if i = σ j then 1 else 0

/-- `l`-homogeneity in global dimension `n` with permutation `σ`:
`τ_n^l ([I_j]) = [P_{σ j}]` for every `j : ι`. -/
def IsNHomogeneous {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : CartanDatum ι) (n l : ℕ) (σ : Equiv.Perm ι) : Prop :=
  (tauN n D) ^ l * D.C.transpose = D.C * permMatrix σ

/-- The Herschend-Iyama twisted `nl / (l + 1)`-Calabi-Yau relation on `K_0(A)`:
`N^{l + 1} = (-1)^{n l} P_σ`. -/
def IsTwistedFracCY {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : CartanDatum ι) (n l : ℕ) (σ : Equiv.Perm ι) : Prop :=
  (nakayama D) ^ (l + 1) = ((-1 : ℤ) ^ (n * l)) • permMatrix σ

/-- No indecomposable injective module has the same dimension vector as an indecomposable
projective module. -/
def IsNoProjInj {ι : Type} [Fintype ι] [DecidableEq ι] (D : CartanDatum ι) : Prop :=
  ∀ j k : ι, (fun i => D.C.transpose i j) ≠ (fun i => D.C i k)

/-- Kronecker tensor product of integer matrices over product index types `ι × κ`. -/
def kron {ι κ : Type} (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) : Matrix (ι × κ) (ι × κ) ℤ :=
  Matrix.of fun p q => A p.1 q.1 * B p.2 q.2

/-- Cartan matrix of the symmetric alternating Dynkin quiver `A_3`: `0 → 1 ← 2`. -/
def cartanA3Alt : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 0 => 1
    | 1, 0 => 1
    | 1, 1 => 1
    | 1, 2 => 1
    | 2, 2 => 1
    | _, _ => 0

/-- Cartan matrix of the symmetric Dynkin quiver `A_5`: `0 → 1 → 2 ← 3 ← 4`. -/
def cartanA5Sym : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 0 => 1
    | 1, 0 => 1
    | 1, 1 => 1
    | 2, 0 => 1
    | 2, 1 => 1
    | 2, 2 => 1
    | 2, 3 => 1
    | 2, 4 => 1
    | 3, 3 => 1
    | 3, 4 => 1
    | 4, 4 => 1
    | _, _ => 0

/-- Cartan matrix of the symmetric Dynkin star quiver `D_4`: `0, 1, 2 → 3`. -/
def cartanD4Star : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 0 => 1
    | 1, 1 => 1
    | 2, 2 => 1
    | 3, 0 => 1
    | 3, 1 => 1
    | 3, 2 => 1
    | 3, 3 => 1
    | _, _ => 0

/-- Cartan matrix of the canonical algebra of type `[2, 2, 2, 2]` (global dimension `2`). -/
def cartanCan2222 : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 0 => 1
    | 1, 0 => 1
    | 1, 1 => 1
    | 2, 0 => 1
    | 2, 2 => 1
    | 3, 0 => 1
    | 3, 3 => 1
    | 4, 0 => 1
    | 4, 4 => 1
    | 5, 0 => 2
    | 5, 1 => 1
    | 5, 2 => 1
    | 5, 3 => 1
    | 5, 4 => 1
    | 5, 5 => 1
    | _, _ => 0

/-- Cartan matrix of the non-symmetric Dynkin quiver `A_2`: `0 → 1`. -/
def cartanA2 : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 0 => 1
    | 1, 0 => 1
    | 1, 1 => 1
    | _, _ => 0

/-- Cartan matrix of the non-symmetric linearly oriented quiver `A_3`: `0 → 1 → 2`. -/
def cartanA3Lin : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 0 => 1
    | 1, 0 => 1
    | 1, 1 => 1
    | 2, 0 => 1
    | 2, 1 => 1
    | 2, 2 => 1
    | _, _ => 0

/-- Cartan matrix of the non-symmetric alternating quiver `A_4`: `0 → 1 ← 2 → 3`. -/
def cartanA4Alt : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 0 => 1
    | 1, 0 => 1
    | 1, 1 => 1
    | 1, 2 => 1
    | 2, 2 => 1
    | 3, 2 => 1
    | 3, 3 => 1
    | _, _ => 0

/-- Main theorem for `mo-492612`:
1. Herschend-Iyama equivalence: `IsNHomogeneous D n l σ ↔ IsTwistedFracCY D n l σ`.
2. Tensor product closure of `l`-homogeneity with additive global dimension `n₁ + n₂`
   and arbitrary global dimension existence (`1`-homogeneous of rank `3^n` and
   `2`-homogeneous of rank `4^n` for all `n ≥ 1`).
3. Explicit verification of symmetric Dynkin quivers (`A_3^alt`, `A_5^sym`, `D_4^star`)
   and the canonical algebra `[2, 2, 2, 2]`.
4. All-`l`, all-`σ` non-homogeneity of non-symmetric Dynkin quivers (`A_2`, `A_3^lin`, `A_4^alt`). -/
theorem main :
    -- (1) Herschend-Iyama twisted fractional Calabi-Yau equivalence
    (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (D : CartanDatum ι)
        (n l : ℕ) (σ : Equiv.Perm ι),
      D.C * nakayama D = D.C.transpose ∧
      (IsNHomogeneous D n l σ ↔ IsTwistedFracCY D n l σ)) ∧
    -- (2a) General Kronecker tensor product closure
    (∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
        (D₁ : CartanDatum ι) (D₂ : CartanDatum κ),
      ∃ D : CartanDatum (ι × κ),
        D.C = kron D₁.C D₂.C ∧
        D.Cinv = kron D₁.Cinv D₂.Cinv ∧
        nakayama D = kron (nakayama D₁) (nakayama D₂) ∧
        ∀ (n₁ n₂ l : ℕ) (σ₁ : Equiv.Perm ι) (σ₂ : Equiv.Perm κ),
          IsNHomogeneous D₁ n₁ l σ₁ →
          IsNHomogeneous D₂ n₂ l σ₂ →
          IsNHomogeneous D (n₁ + n₂) l (Equiv.prodCongr σ₁ σ₂)) ∧
    -- (2b) Arbitrary global dimension existence via iterated tensor powers
    (∀ n : ℕ, 1 ≤ n →
      (∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
         (D : CartanDatum ι) (σ : Equiv.Perm ι),
        Fintype.card ι = 3 ^ n ∧ IsNHomogeneous D n 1 σ) ∧
      (∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
         (D : CartanDatum κ),
        Fintype.card κ = 4 ^ n ∧ IsNHomogeneous D n 2 (Equiv.refl κ))) ∧
    -- (3) Canonical homogeneous families cited in mo-492612
    ((∃ (D : CartanDatum (Fin 3)) (σ : Equiv.Perm (Fin 3)),
        D.C = cartanA3Alt ∧ IsNHomogeneous D 1 1 σ ∧ IsNoProjInj D) ∧
     (∃ (D : CartanDatum (Fin 5)) (σ : Equiv.Perm (Fin 5)),
        D.C = cartanA5Sym ∧ IsNHomogeneous D 1 2 σ ∧ IsNoProjInj D) ∧
     (∃ (D : CartanDatum (Fin 4)),
        D.C = cartanD4Star ∧ IsNHomogeneous D 1 2 (Equiv.refl (Fin 4)) ∧ IsNoProjInj D) ∧
     (∃ (D : CartanDatum (Fin 6)),
        D.C = cartanCan2222 ∧ IsNHomogeneous D 2 1 (Equiv.refl (Fin 6)) ∧ IsNoProjInj D)) ∧
    -- (4) All-l, all-σ impossibility for non-symmetric Dynkin quivers
    ((∃ D : CartanDatum (Fin 2), D.C = cartanA2 ∧
        ∀ (l : ℕ) (σ : Equiv.Perm (Fin 2)), ¬ IsNHomogeneous D 1 l σ) ∧
     (∃ D : CartanDatum (Fin 3), D.C = cartanA3Lin ∧
        ∀ (l : ℕ) (σ : Equiv.Perm (Fin 3)), ¬ IsNHomogeneous D 1 l σ) ∧
     (∃ D : CartanDatum (Fin 4), D.C = cartanA4Alt ∧
        ∀ (l : ℕ) (σ : Equiv.Perm (Fin 4)), ¬ IsNHomogeneous D 1 l σ)) := by
  sorry

end OMA.S_mo_492612
