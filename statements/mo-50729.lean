import Mathlib

namespace OMA.S_mo_50729

/-!
# Restriction of representations from gl_{2n} to sp_{2n}

We formalize the character restriction map from finite-dimensional representations of
gl_{2n} (whose characters are S_{2n}-symmetric polynomials in 2n variables) to sp_{2n}
(whose characters are Laurent polynomials in n variables invariant under the hyperoctahedral
Weyl group W(C_n) = (Z/2)^n \rtimes S_n), together with:
1. W(C_n)-invariance of restricted S_{2n}-symmetric characters;
2. The determinant identity for C_n Weyl alternators and the C_n Weyl denominator product formula;
3. Exact multiplicity extraction and highest-weight space dimension (number of irreducible
   sp_{2n}-summands) from the Weyl numerator \Delta_{C_n} * \chi;
4. Explicit branching of all exterior powers \Lambda^k(C^{2n}) (0 <= k <= n) into
   \lfloor k/2 \rfloor + 1 irreducible sp_{2n}-modules V(\omega_{k - 2j});
5. Irreducibility of all symmetric powers Sym^k(C^{2n}) upon restriction to sp_{2n}.
-/

/-- The Laurent polynomial ring Z[x_1^{+-1}, ..., x_n^{+-1}] over Z. -/
abbrev LaurentPoly (n : ℕ) : Type := AddMonoidAlgebra ℤ (Fin n → ℤ)

/-- The Laurent monomial x_i^k in Z[x_1^{+-1}, ..., x_n^{+-1}]. -/
noncomputable def laurentX (n : ℕ) (i : Fin n) (k : ℤ) : LaurentPoly n :=
  AddMonoidAlgebra.single (Pi.single i k) 1

/-- The hyperoctahedral Weyl group W(C_n) = (Z/2)^n \rtimes S_n. -/
abbrev Hyperoctahedral (n : ℕ) : Type := (Fin n → Bool) × Equiv.Perm (Fin n)

/-- Action of W(C_n) on the weight lattice Z^n by signed permutations. -/
def weylActWeight {n : ℕ} (w : Hyperoctahedral n) (α : Fin n → ℤ) : Fin n → ℤ :=
  fun i => if w.1 i then -α (w.2.symm i) else α (w.2.symm i)

/-- The determinant (sign character) of an element of W(C_n). -/
def weylSign {n : ℕ} (w : Hyperoctahedral n) : ℤ :=
  (∏ i : Fin n, if w.1 i then (-1 : ℤ) else 1) * (Equiv.Perm.sign w.2 : ℤ)

/-- Linear action of W(C_n) on Laurent polynomials in n variables. -/
noncomputable def weylAct {n : ℕ} (w : Hyperoctahedral n) (f : LaurentPoly n) : LaurentPoly n :=
  AddMonoidAlgebra.mapDomain (weylActWeight w) f

/-- A Laurent polynomial is W(C_n)-invariant if it is fixed by every element of W(C_n). -/
def IsWeylInvariant {n : ℕ} (f : LaurentPoly n) : Prop :=
  ∀ w : Hyperoctahedral n, weylAct w f = f

/-- The C_n Weyl alternator A_\nu = \sum_{w \in W(C_n)} det(w) x^{w \cdot \nu}. -/
noncomputable def alternator {n : ℕ} (ν : Fin n → ℤ) : LaurentPoly n :=
  ∑ w : Hyperoctahedral n, weylSign w • AddMonoidAlgebra.single (weylActWeight w ν) 1

/-- Half-sum of positive roots for type C_n: \rho_{C_n} = (n, n-1, ..., 1). -/
def rhoC (n : ℕ) : Fin n → ℤ :=
  fun i => (n - i.1 : ℕ)

/-- The C_n Weyl denominator \Delta_{C_n} = A_{\rho_{C_n}}. -/
noncomputable def weylDenom (n : ℕ) : LaurentPoly n :=
  alternator (rhoC n)

/-- Dominant weights for sp_{2n}: \mu_0 >= \mu_1 >= ... >= \mu_{n-1} >= 0. -/
abbrev IsDominant {n : ℕ} (μ : Fin n → ℤ) : Prop :=
  (∀ i : Fin n, 0 ≤ μ i) ∧ (∀ i j : Fin n, i < j → μ j ≤ μ i)

/-- Strictly dominant weights for type C_n: \nu_0 > \nu_1 > ... > \nu_{n-1} > 0. -/
abbrev IsStrictlyDominant {n : ℕ} (ν : Fin n → ℤ) : Prop :=
  (∀ i : Fin n, 0 < ν i) ∧ (∀ i j : Fin n, i < j → ν j < ν i)

/-- Character restriction homomorphism from gl_{2n} to sp_{2n}, sending
y_{2i} -> x_i and y_{2i+1} -> x_i^{-1}. -/
noncomputable def resGLtoSp (n : ℕ) : MvPolynomial (Fin (2 * n)) ℤ →+* LaurentPoly n :=
  MvPolynomial.eval₂Hom (Int.castRingHom (LaurentPoly n))
    (fun k =>
      if k.1 % 2 = 0 then
        laurentX n ⟨k.1 / 2, by omega⟩ 1
      else
        laurentX n ⟨k.1 / 2, by omega⟩ (-1))

/-- The r-th fundamental weight \omega_r = (1^r, 0^{n-r}) of sp_{2n}. -/
def fundWeight (n r : ℕ) : Fin n → ℤ :=
  fun i => if i.1 < r then 1 else 0

/-- The weight k * \omega_1 = (k, 0, ..., 0) of Sym^k(C^{2n}). -/
def symWeight (n k : ℕ) : Fin n → ℤ :=
  fun i => if i.1 = 0 then (k : ℤ) else 0

/-- Complete homogeneous symmetric polynomial h_k(y_0, ..., y_{m-1}) in m variables. -/
noncomputable def hsymm : (m : ℕ) → ℕ → MvPolynomial (Fin m) ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, k =>
      ∑ j ∈ Finset.range (k + 1),
        (MvPolynomial.X 0 ^ j) *
          MvPolynomial.rename Fin.succ (hsymm m (k - j))

theorem main :
    -- 1. Restriction of any S_{2n}-symmetric polynomial is W(C_n)-invariant
    (∀ (n : ℕ) (f : MvPolynomial (Fin (2 * n)) ℤ),
      f.IsSymmetric → IsWeylInvariant (resGLtoSp n f)) ∧
    -- 2. Determinant formula for C_n alternators, Weyl denominator product formula,
    --    and W(C_n)-alternation
    (∀ (n : ℕ) (ν : Fin n → ℤ),
      alternator ν =
        Matrix.det (Matrix.of (fun i j : Fin n => laurentX n i (ν j) - laurentX n i (-ν j))) ∧
      weylDenom n =
        (∏ i : Fin n, (laurentX n i 1 - laurentX n i (-1))) *
          (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
            ((laurentX n i 1 + laurentX n i (-1)) - (laurentX n j 1 + laurentX n j (-1)))) ∧
      (∀ w : Hyperoctahedral n, weylAct w (alternator ν) = weylSign w • alternator ν)) ∧
    -- 3. Multiplicity extraction and total number of irreducible sp_{2n}-summands
    --    (dimension of the space of sp_{2n} highest-weight vectors) via \Delta_{C_n} * \chi
    (∀ (n : ℕ),
      (∀ ν ν' : Fin n → ℤ, IsStrictlyDominant ν → IsStrictlyDominant ν' →
        (alternator ν).coeff ν' = if ν' = ν then 1 else 0) ∧
      (∀ (S : Finset (Fin n → ℤ)) (m : (Fin n → ℤ) → ℤ) (χ : LaurentPoly n),
        (∀ μ ∈ S, IsDominant μ) →
        weylDenom n * χ = ∑ μ ∈ S, m μ • alternator (μ + rhoC n) →
        (∀ μ : Fin n → ℤ, IsDominant μ →
          (weylDenom n * χ).coeff (μ + rhoC n) = if μ ∈ S then m μ else 0) ∧
        (∑ μ ∈ S, m μ) =
          ∑ ν ∈ (weylDenom n * χ).coeff.support.filter IsStrictlyDominant,
            (weylDenom n * χ).coeff ν)) ∧
    -- 4. Explicit gl_{2n} -> sp_{2n} branching of exterior powers \Lambda^k(C^{2n})
    (∀ (n k : ℕ), 1 ≤ n → k ≤ n →
      weylDenom n *
          (resGLtoSp n (MvPolynomial.esymm (Fin (2 * n)) ℤ k) -
            if 2 ≤ k then resGLtoSp n (MvPolynomial.esymm (Fin (2 * n)) ℤ (k - 2)) else 0) =
        alternator (fundWeight n k + rhoC n) ∧
      weylDenom n * resGLtoSp n (MvPolynomial.esymm (Fin (2 * n)) ℤ k) =
        ∑ j ∈ Finset.range (k / 2 + 1), alternator (fundWeight n (k - 2 * j) + rhoC n) ∧
      (∑ ν ∈ (weylDenom n * resGLtoSp n (MvPolynomial.esymm (Fin (2 * n)) ℤ k)).coeff.support.filter
          IsStrictlyDominant,
        (weylDenom n * resGLtoSp n (MvPolynomial.esymm (Fin (2 * n)) ℤ k)).coeff ν) =
        ((k / 2 + 1 : ℕ) : ℤ)) ∧
    -- 5. Irreducibility of symmetric powers Sym^k(C^{2n}) upon restriction to sp_{2n}
    (∀ (n k : ℕ), 1 ≤ n →
      weylDenom n * resGLtoSp n (hsymm (2 * n) k) =
        alternator (symWeight n k + rhoC n) ∧
      (∑ ν ∈ (weylDenom n * resGLtoSp n (hsymm (2 * n) k)).coeff.support.filter
          IsStrictlyDominant,
        (weylDenom n * resGLtoSp n (hsymm (2 * n) k)).coeff ν) = 1) := by
  sorry

end OMA.S_mo_50729
