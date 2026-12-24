import Mathlib.Algebra.Ring.Defs

/-!
# MO 506901: Equivariant sheaves vs. tautological vector bundles on P^d

Let i : P^d = (A^{d+1} \ {0})/GL(1) -> [A^{d+1}/GL(1)] be the inclusion of the semistable locus
of framed representations of the A_1 quiver with dimension vector (d+1, 1). Under the equivalence
between GL(1)-equivariant coherent sheaves on A^{d+1} and Z-graded modules over S = R[x_0,...,x_d]:

1. Task 1 (Line bundles): The twisted equivariant line bundle O ⊗ V_λ corresponds to S(λ), whose
   pullback i*(O ⊗ V_λ) on the standard affine cover U_r = D_+(x_r) has transition cocycle
   g_{rs}(λ) = (x_r / x_s)^λ — the defining cocycle of O_{P^d}(λ), satisfying the cocycle
   identities and tensor additivity g_{rs}(λ + μ) = g_{rs}(λ) * g_{rs}(μ).
2. Remark (Euler morphism): Every GL(1)-equivariant map of constant representations V_0^{d+1} -> V_1
   vanishes by weight preservation, whereas the Euler map beta : S(-1)^{d+1} -> S,
   (f_0,...,f_d) |-> sum_r x_r f_r, is GL(1)-equivariant (degree-preserving), S-linear, and nonzero.
3. Task 2 (Pullback of the Euler complex yields Omega_{P^d}): On A^{d+1}, beta fails to be
   surjective at the unstable origin (coker(beta) != 0); on every chart U_r = D_+(x_r), the
   localized Euler map beta_r is split surjective, its kernel ker(beta_r) is a free rank-d module
   with explicit basis omega_{j,r} (j != r), and on overlaps U_r ∩ U_s the induced transition map
   satisfies the exact cotangent Jacobian law of Omega^1_{P^d}.
4. Task 2 (Non-splitting obstruction for d >= 2): For every d >= 2, no integer tuple (a_1,...,a_d)
   satisfies the Euler-sequence Chern equations sum a_i = -(d+1) and 2 * sum_{i<j} a_i a_j = d(d+1)
   (hence Omega_{P^d} cannot split as a direct sum of O(a_i) = i*(O ⊗ V_{a_i})), contrasting with
   d = 1 where Omega_{P^1} = O(-2) splits.
-/

namespace OMA.S_mo_506901

/-- Sum of a finite sequence of integers. -/
def sumFinInt : (m : Nat) → (Fin m → Int) → Int
  | 0, _ => 0
  | m + 1, f => sumFinInt m (fun i => f i.castSucc) + f (Fin.last m)

/-- Sum of a finite sequence of natural numbers. -/
def sumFinNat : (m : Nat) → (Fin m → Nat) → Nat
  | 0, _ => 0
  | m + 1, f => sumFinNat m (fun i => f i.castSucc) + f (Fin.last m)

/-- Sum of a finite sequence in a commutative ring R. -/
def sumFinR {R : Type} [CommRing R] : (m : Nat) → (Fin m → R) → R
  | 0, _ => 0
  | m + 1, f => sumFinR m (fun i => f i.castSucc) + f (Fin.last m)

/-- Transition cocycle exponent vector for g_{rs}(λ) = (x_r / x_s)^λ in Laurent monomials of Z^{d+1}. -/
def lineBundleCocycle (d : Nat) (lam : Int) (r s : Fin (d + 1)) : Fin (d + 1) → Int :=
  fun j => (if j = r then lam else 0) - (if j = s then lam else 0)

/-- Multiplication of Laurent monomials (pointwise addition of exponent vectors). -/
def laurentMul {m : Nat} (e1 e2 : Fin m → Int) : Fin m → Int :=
  fun j => e1 j + e2 j

/-- Inverse of a Laurent monomial (pointwise negation of exponent vectors). -/
def laurentInv {m : Nat} (e : Fin m → Int) : Fin m → Int :=
  fun j => -e j

/-- A Z-graded (GL(1)-equivariant) R-module: a family of weight spaces M_w (w in Z). -/
structure GradedMod (R : Type) where
  space : Int → Type
  zero : ∀ w, space w

/-- Weight-λ irreducible GL(1)-representation V_λ over R (concentrated in weight λ). -/
def weightRep (R : Type) [CommRing R] (lam : Int) : GradedMod R where
  space w := if w = lam then R else Unit
  zero w := if h : w = lam then by
    simp only [h, ↓reduceIte]
    exact (0 : R)
  else by
    simp only [h, ↓reduceIte]
    exact ()

/-- Direct sum of (d + 1) copies of a graded module. -/
def gradedPow {R : Type} (M : GradedMod R) (m : Nat) : GradedMod R where
  space w := Fin m → M.space w
  zero w := fun _ => M.zero w

/-- A GL(1)-equivariant morphism of graded modules preserves every weight space and maps 0 to 0. -/
structure GradedHom {R : Type} (M N : GradedMod R) where
  map : ∀ w : Int, M.space w → N.space w
  map_zero : ∀ w : Int, map w (M.zero w) = N.zero w

/-- Coefficient representation of multivariate polynomials/series in R[x_0, ..., x_d]. -/
abbrev MultiPoly (R : Type) (d : Nat) := (Fin (d + 1) → Nat) → R

/-- Constant polynomial 1 in R[x_0, ..., x_d]. -/
def polyOne {R : Type} [CommRing R] (d : Nat) : MultiPoly R d :=
  fun e => if sumFinNat (d + 1) e = 0 then 1 else 0

/-- Homogeneity of degree m (m in Z) in S = R[x_0, ..., x_d]. -/
def IsHomog {R : Type} [CommRing R] {d : Nat} (m : Int) (f : MultiPoly R d) : Prop :=
  ∀ e : Fin (d + 1) → Nat, (sumFinNat (d + 1) e : Int) ≠ m → f e = 0

/-- Multiplication by the coordinate x_r (of GL(1)-weight +1) on R[x_0, ..., x_d]. -/
def mulVar {R : Type} [CommRing R] {d : Nat} (r : Fin (d + 1)) (f : MultiPoly R d) : MultiPoly R d :=
  fun e => if e r = 0 then 0 else f (fun j => if j = r then e r - 1 else e j)

/-- The Euler morphism beta : S(-1)^{d+1} -> S sending (f_0, ..., f_d) to sum_r x_r * f_r. -/
def eulerMap {R : Type} [CommRing R] {d : Nat} (f : Fin (d + 1) → MultiPoly R d) : MultiPoly R d :=
  fun e => sumFinR (d + 1) (fun r => mulVar r (f r) e)

/-- Localized Euler map on affine chart U_r with affine coordinates u_j = x_j / x_r (u_r = 1). -/
def chartEuler {A : Type} [CommRing A] {d : Nat} (u : Fin (d + 1) → A) (a : Fin (d + 1) → A) : A :=
  sumFinR (d + 1) (fun j => u j * a j)

/-- Explicit section of chartEuler on U_r: places c in coordinate r and 0 elsewhere. -/
def chartSection {A : Type} [CommRing A] {d : Nat} (r : Fin (d + 1)) (c : A) : Fin (d + 1) → A :=
  fun j => if j = r then c else 0

/-- Cotangent basis vector omega_{j, r} in ker(chartEuler u) representing d(x_j / x_r) for j != r:
1 in slot j, -u_j in slot r, and 0 elsewhere. -/
def cotangentBasis {A : Type} [CommRing A] {d : Nat} (u : Fin (d + 1) → A)
    (r j : Fin (d + 1)) : Fin (d + 1) → A :=
  fun k => if k = j then 1 else if k = r then -u j else 0

/-- Pointwise scalar multiplication and addition on A^{d+1}. -/
def vecScale {A : Type} [CommRing A] {m : Nat} (c : A) (v : Fin m → A) : Fin m → A :=
  fun k => c * v k

def vecSub {A : Type} [CommRing A] {m : Nat} (v w : Fin m → A) : Fin m → A :=
  fun k => v k - w k

/-- Twice the second elementary symmetric sum: 2 * sum_{i < j} a_i * a_j = (sum a_i)^2 - sum a_i^2. -/
def twiceElemSym2 (d : Nat) (a : Fin d → Int) : Int :=
  sumFinInt d a * sumFinInt d a - sumFinInt d (fun i => a i * a i)

/-- Main theorem for MO 506901:
1. Task 1: Cocycle characterization of i*(O ⊗ V_λ) ≅ O_{P^d}(λ) on the standard open cover.
2. Remark: Vanishing of GL(1)-equivariant maps V_0^{d+1} -> V_1 vs. equivariance and nontriviality
   of the Euler morphism beta : S(-1)^{d+1} -> S.
3. Task 2 (positive): Non-surjectivity of beta on A^{d+1}, split surjectivity of beta_r on every
   chart U_r, explicit rank-d basis decomposition of ker(beta_r), and exact Jacobian transition
   formula of Omega^1_{P^d} on overlaps U_r ∩ U_s.
4. Task 2 (obstruction): For all d >= 2, no integer Chern roots a_1,...,a_d realize the Euler
   sequence Chern classes of Omega_{P^d}, whereas d = 1 splits as O(-2). -/
theorem main :
    (∀ (d : Nat) (lam mu : Int) (r s t : Fin (d + 1)),
      sumFinInt (d + 1) (lineBundleCocycle d lam r s) = 0 ∧
      lineBundleCocycle d lam r r = (fun _ => 0) ∧
      laurentMul (lineBundleCocycle d lam r s) (lineBundleCocycle d lam s t) =
        lineBundleCocycle d lam r t ∧
      laurentInv (lineBundleCocycle d lam r s) = lineBundleCocycle d lam s r ∧
      laurentMul (lineBundleCocycle d lam r s) (lineBundleCocycle d mu r s) =
        lineBundleCocycle d (lam + mu) r s) ∧
    ((∀ (R : Type) [CommRing R] (d : Nat)
        (φ : GradedHom (gradedPow (weightRep R 0) (d + 1)) (weightRep R 1))
        (w : Int) (v : (gradedPow (weightRep R 0) (d + 1)).space w),
      φ.map w v = (weightRep R 1).zero w) ∧
     (∀ (R : Type) [CommRing R] (d : Nat) (m : Int) (f : Fin (d + 1) → MultiPoly R d),
      (∀ r, IsHomog (m - 1) (f r)) → IsHomog m (eulerMap f)) ∧
     (∀ (R : Type) [CommRing R] (d : Nat), (1 : R) ≠ 0 →
      ∃ f : Fin (d + 1) → MultiPoly R d,
        (∀ r, IsHomog 0 (f r)) ∧ eulerMap f ≠ (fun _ => 0))) ∧
    ((∀ (R : Type) [CommRing R] (d : Nat), (1 : R) ≠ 0 →
      ¬ ∃ f : Fin (d + 1) → MultiPoly R d, eulerMap f = polyOne d) ∧
     (∀ (A : Type) [CommRing A] (d : Nat) (u : Fin (d + 1) → A) (r : Fin (d + 1)),
      u r = 1 →
      (∀ c : A, chartEuler u (chartSection r c) = c) ∧
      (∀ j : Fin (d + 1), j ≠ r → chartEuler u (cotangentBasis u r j) = 0) ∧
      (∀ a : Fin (d + 1) → A, chartEuler u a = 0 →
        ∀ k : Fin (d + 1), a k =
          sumFinR (d + 1) (fun j => if j = r then 0 else a j * cotangentBasis u r j k))) ∧
     (∀ (A : Type) [CommRing A] (d : Nat) (u v : Fin (d + 1) → A) (r s : Fin (d + 1)),
      r ≠ s → u r = 1 → v s = 1 → u s * v r = 1 → (∀ k, v k = u k * v r) →
      (∀ j : Fin (d + 1), j ≠ r → j ≠ s →
        vecScale (u s) (cotangentBasis u r j) =
          vecSub (vecScale (u s) (cotangentBasis v s j))
                 (vecScale (u s * u j) (cotangentBasis v s r))) ∧
      (vecScale (u s) (cotangentBasis u r s) =
        vecScale (-(u s * u s)) (cotangentBasis v s r)))) ∧
    ((∀ (d : Nat), 2 ≤ d →
      ¬ ∃ a : Fin d → Int,
        sumFinInt d a = -((d : Int) + 1) ∧
        twiceElemSym2 d a = (d : Int) * ((d : Int) + 1)) ∧
     (∃ a : Fin 1 → Int, sumFinInt 1 a = -((1 : Int) + 1))) := by
  sorry

end OMA.S_mo_506901
