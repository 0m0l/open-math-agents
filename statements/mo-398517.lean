import Mathlib.Algebra.Ring.Defs

/-!
# Problem mo-398517: Character stack and character variety

For a genus-g surface Sigma_g and G = GL_n, we compare the character stack
  X_stack = [Rep_g(GL_n) / GL_n]
and the affine GIT character variety
  X_GIT   = Rep_g(GL_n) // GL_n
via the good moduli space morphism f : X_stack -> X_GIT, formalized from first principles
over arbitrary commutative rings K:
1. Genus-g surface representation variety Rep_g(GL_2(K)) = {(A_i, B_i) | prod_{i=1}^g [A_i, B_i] = I_2},
   simultaneous GL_2(K)-conjugation action preserving the surface relation for all g, and
   invariance of GIT trace and determinant coordinates (factoring f through the stack quotient).
2. Non-isomorphism of f : X_stack -> X_GIT in genus 1: the trivial representation rho_triv = (I_2, I_2)
   and unipotent representation rho_unip = (I_2 + E_{12}, I_2) both lie in Rep_1(GL_2(K)) and share
   identical GIT trace/determinant invariants (with explicit 1-parameter orbit degeneration
   diag(t, 1) (I_2 + E_{12}) diag(t^{-1}, 1) = I_2 + t E_{12}), yet are non-conjugate in GL_2(K)
   and have strictly different stabilizer groups (GL_2(K) vs upper-triangular scalar-diagonal matrices).
3. Central G_m-gerbe on the irreducible locus: in genus 2, the explicit irreducible representation
   (diag(a, d), I_2, [[0, 1], [1, 0]], I_2) lies in Rep_2(GL_2(K)) and its stabilizer in GL_2(K)
   is precisely the central scalar subgroup Z(GL_2) = {c I_2}.
4. Exact E-polynomial comparison between X_stack and X_GIT:
   - For GL_1 = G_m, (q - 1) * E(X_stack) = E(X_GIT) identically for all g >= 1.
   - For GL_2, E(GL_2) = (q - 1) * E(PGL_2), the Burnside conjugacy-class decomposition yields
     E(X_stack(g=1, GL_2)) = q^2 - 1, and the discrepancy from the GIT quotient E(Sym^2(G_m^2))
     equals q * (q - 1)^3 (strictly positive for all integers q >= 2).
-/

namespace OMA.S_mo_398517

section Matrix2

variable {K : Type*} [CommRing K]

/-- Construct a 2x2 matrix over K. -/
def mat2 (a b c d : K) : Fin 2 → Fin 2 → K :=
  fun i j =>
    if i.1 = 0 then (if j.1 = 0 then a else b)
    else (if j.1 = 0 then c else d)

/-- 2x2 identity matrix. -/
def mat2One : Fin 2 → Fin 2 → K := mat2 1 0 0 1

/-- 2x2 matrix multiplication. -/
def mat2Mul (M N : Fin 2 → Fin 2 → K) : Fin 2 → Fin 2 → K :=
  fun i j => M i ⟨0, Nat.zero_lt_two⟩ * N ⟨0, Nat.zero_lt_two⟩ j +
             M i ⟨1, Nat.one_lt_two⟩ * N ⟨1, Nat.one_lt_two⟩ j

/-- Trace of a 2x2 matrix. -/
def mat2Tr (M : Fin 2 → Fin 2 → K) : K :=
  M ⟨0, Nat.zero_lt_two⟩ ⟨0, Nat.zero_lt_two⟩ +
  M ⟨1, Nat.one_lt_two⟩ ⟨1, Nat.one_lt_two⟩

/-- Determinant of a 2x2 matrix. -/
def mat2Det (M : Fin 2 → Fin 2 → K) : K :=
  M ⟨0, Nat.zero_lt_two⟩ ⟨0, Nat.zero_lt_two⟩ * M ⟨1, Nat.one_lt_two⟩ ⟨1, Nat.one_lt_two⟩ -
  M ⟨0, Nat.zero_lt_two⟩ ⟨1, Nat.one_lt_two⟩ * M ⟨1, Nat.one_lt_two⟩ ⟨0, Nat.zero_lt_two⟩

/-- Explicit two-sided invertibility in GL_2(K). -/
def isInvPair (M MInv : Fin 2 → Fin 2 → K) : Prop :=
  mat2Mul M MInv = mat2One ∧ mat2Mul MInv M = mat2One

/-- Conjugation P * M * P^{-1} in M_2(K). -/
def mat2Conj (P PInv M : Fin 2 → Fin 2 → K) : Fin 2 → Fin 2 → K :=
  mat2Mul (mat2Mul P M) PInv

/-- Group commutator [A, B] = A * B * A^{-1} * B^{-1} in GL_2(K). -/
def mat2Comm (A AInv B BInv : Fin 2 → Fin 2 → K) : Fin 2 → Fin 2 → K :=
  mat2Mul (mat2Mul (mat2Mul A B) AInv) BInv

/-- Ordered product prod_{k=0}^{g-1} f k in M_2(K). -/
def mat2Prod : ℕ → (ℕ → Fin 2 → Fin 2 → K) → (Fin 2 → Fin 2 → K)
  | 0, _ => mat2One
  | g + 1, f => mat2Mul (mat2Prod g f) (f g)

/-- Genus-g surface representation predicate: all A_k, B_k are invertible and prod [A_k, B_k] = I_2. -/
def isSurfaceRep (g : ℕ) (A AInv B BInv : ℕ → Fin 2 → Fin 2 → K) : Prop :=
  (∀ k, k < g → isInvPair (A k) (AInv k) ∧ isInvPair (B k) (BInv k)) ∧
  mat2Prod g (fun k => mat2Comm (A k) (AInv k) (B k) (BInv k)) = mat2One

/-- Unipotent shear matrix I_2 + t * E_{12} = [[1, t], [0, 1]]. -/
def unipShear (t : K) : Fin 2 → Fin 2 → K := mat2 1 t 0 1

/-- Diagonal matrix diag(a, d). -/
def diag2 (a d : K) : Fin 2 → Fin 2 → K := mat2 a 0 0 d

/-- Swap permutation matrix [[0, 1], [1, 0]]. -/
def swapMat : Fin 2 → Fin 2 → K := mat2 0 1 1 0

/-- Natural-number power x^n in a commutative ring. -/
def powNat (x : K) : ℕ → K
  | 0 => 1
  | n + 1 => powNat x n * x

/-- E-polynomial of GL_2: (q^2 - 1)(q^2 - q). -/
def ePolyGL2 (q : K) : K := (q * q - 1) * (q * q - q)

/-- E-polynomial of PGL_2: q * (q^2 - 1). -/
def ePolyPGL2 (q : K) : K := q * (q * q - 1)

/-- E-polynomial of the genus-g GL_1 character stack [G_m^{2g} / G_m] = G_m^{2g} x B G_m (for g >= 1). -/
def ePolyStackGL1 (g : ℕ) (q : K) : K := powNat (q - 1) (2 * g - 1)

/-- E-polynomial of the genus-g GL_1 GIT character variety G_m^{2g}. -/
def ePolyGitGL1 (g : ℕ) (q : K) : K := powNat (q - 1) (2 * g)

/-- E-polynomial of the genus-1 GL_2 character stack [Rep_1(GL_2) / GL_2]: q^2 - 1. -/
def ePolyStackGL2G1 (q : K) : K := q * q - 1

/-- E-polynomial of the genus-1 GL_2 GIT character variety Sym^2(G_m^2): q^4 - 2q^3 + 2q^2 - 2q + 1. -/
def ePolyGitGL2G1 (q : K) : K :=
  powNat q 4 - (1 + 1) * powNat q 3 + (1 + 1) * powNat q 2 - (1 + 1) * q + 1

end Matrix2

/-- Main theorem for mo-398517: Comparison of the character stack X_stack = [Rep_g(GL_n) / GL_n]
and GIT character variety X_GIT = Rep_g(GL_n) // GL_n via conjugation invariants, non-closed
orbits, jumping stabilizers, central G_m-gerbe on the irreducible locus, and E-polynomials. -/
theorem main :
    -- (1) Conjugation action preserves Rep_g(GL_2(K)) for all g and fixes GIT trace/det invariants
    (∀ (K : Type) [CommRing K] (P PInv : Fin 2 → Fin 2 → K),
      isInvPair P PInv →
      (∀ (g : ℕ) (A AInv B BInv : ℕ → Fin 2 → Fin 2 → K),
        isSurfaceRep g A AInv B BInv →
        isSurfaceRep g
          (fun k => mat2Conj P PInv (A k))
          (fun k => mat2Conj P PInv (AInv k))
          (fun k => mat2Conj P PInv (B k))
          (fun k => mat2Conj P PInv (BInv k))) ∧
      (∀ (M N : Fin 2 → Fin 2 → K),
        mat2Tr (mat2Conj P PInv M) = mat2Tr M ∧
        mat2Det (mat2Conj P PInv M) = mat2Det M ∧
        mat2Tr (mat2Mul (mat2Conj P PInv M) (mat2Conj P PInv N)) = mat2Tr (mat2Mul M N))) ∧
    -- (2) Non-isomorphism of f : X_stack -> X_GIT in genus 1: non-closed orbits and jumping stabilizers
    (∀ (K : Type) [CommRing K] (_h10 : (1 : K) ≠ 0),
      isSurfaceRep 1 (fun _ => (mat2One : Fin 2 → Fin 2 → K)) (fun _ => mat2One)
                     (fun _ => mat2One) (fun _ => mat2One) ∧
      isSurfaceRep 1 (fun _ => unipShear (1 : K)) (fun _ => unipShear (-1 : K))
                     (fun _ => mat2One) (fun _ => mat2One) ∧
      mat2Tr (unipShear (1 : K)) = mat2Tr (mat2One : Fin 2 → Fin 2 → K) ∧
      mat2Det (unipShear (1 : K)) = mat2Det (mat2One : Fin 2 → Fin 2 → K) ∧
      (∀ t tInv : K, t * tInv = 1 →
        mat2Conj (diag2 t 1) (diag2 tInv 1) (unipShear 1) = unipShear t) ∧
      (∀ P PInv : Fin 2 → Fin 2 → K, isInvPair P PInv →
        mat2Conj P PInv mat2One ≠ unipShear 1) ∧
      (∀ P : Fin 2 → Fin 2 → K,
        (mat2Mul P (unipShear 1) = mat2Mul (unipShear 1) P) ↔
          (P ⟨1, Nat.one_lt_two⟩ ⟨0, Nat.zero_lt_two⟩ = 0 ∧
           P ⟨0, Nat.zero_lt_two⟩ ⟨0, Nat.zero_lt_two⟩ = P ⟨1, Nat.one_lt_two⟩ ⟨1, Nat.one_lt_two⟩)) ∧
      (∀ a d : K, a ≠ d →
        mat2Mul (diag2 a d) mat2One = mat2Mul mat2One (diag2 a d) ∧
        mat2Mul (diag2 a d) (unipShear 1) ≠ mat2Mul (unipShear 1) (diag2 a d))) ∧
    -- (3) Central G_m-gerbe on the irreducible locus in genus 2: stabilizer is exactly Z(GL_2) = {c I_2}
    (∀ (K : Type) [CommRing K] (a aInv d dInv : K)
      (_ha : a * aInv = 1) (_hd : d * dInv = 1)
      (_hreg : ∀ x : K, (a - d) * x = 0 → x = 0),
      let A : ℕ → Fin 2 → Fin 2 → K := fun k => if k = 0 then diag2 a d else swapMat
      let AInv : ℕ → Fin 2 → Fin 2 → K := fun k => if k = 0 then diag2 aInv dInv else swapMat
      isSurfaceRep 2 A AInv (fun _ => mat2One) (fun _ => mat2One) ∧
      (∀ P : Fin 2 → Fin 2 → K,
        (mat2Mul P (diag2 a d) = mat2Mul (diag2 a d) P ∧
         mat2Mul P swapMat = mat2Mul swapMat P) ↔
        (∃ c : K, P = diag2 c c))) ∧
    -- (4) Exact E-polynomial relations between character stack and GIT character variety
    ((∀ (K : Type) [CommRing K] (q : K) (g : ℕ),
        1 ≤ g → (q - 1) * ePolyStackGL1 g q = ePolyGitGL1 g q) ∧
      (∀ (K : Type) [CommRing K] (q : K),
        ePolyGL2 q = (q - 1) * ePolyPGL2 q ∧
        (1 + 1) * ((q - 1) + (q - 1)) + (q - 1) * (q - (1 + 1)) + (q * q - q) =
          (1 + 1) * ePolyStackGL2G1 q ∧
        ePolyGitGL2G1 q - (q - 1) * ePolyStackGL2G1 q = q * powNat (q - 1) 3) ∧
      (∀ (K : Type) [CommRing K] (_hdom : ∀ x y : K, x * y = 0 → x = 0 ∨ y = 0) (q : K),
        q ≠ 0 → q ≠ 1 → (q - 1) * ePolyStackGL2G1 q ≠ ePolyGitGL2G1 q)) := by
  sorry

end OMA.S_mo_398517
