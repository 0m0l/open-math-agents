import Mathlib

/-!
# The `d_{2p-2}` Homotopy Fixed Point Differential and `β`-Family Image in `V(1)_* TC^-(K(F_q)_p)`

Source: https://arxiv.org/abs/1810.10088
Gabriel Angelini-Knoll, *Detecting `β` elements in iterated algebraic K-theory*,
Theorem `mod p v_1 THH K`, Lemma `d2p-2`, Corollary `cor about d2p-2 diff`, and the algebraic
nonvanishing / permanent-cycle structure of Theorem `beta thm`.

What is stated:
Let `p : ℕ` be a prime (`[Fact p.Prime]`).
1. (Abstract Leibniz deduction for `cor about d2p-2 diff`.) For any commutative
   `ZMod p`-algebra `R`, any `ZMod p`-derivation
   `d : Derivation (ZMod p) (Polynomial R) (Polynomial R)`, and any elements
   `α₁, μ₂, σb, lam1 : R` such that:
   - `d Polynomial.X = Polynomial.X ^ p * Polynomial.C α₁` (Lemma `d2p-2`),
   - `d (Polynomial.X * Polynomial.C μ₂) = 0`,
   - `d (Polynomial.X * Polynomial.C σb) = 0`,
   - `d (Polynomial.X * Polynomial.C lam1) = 0` (Corollary `perm cycles homotopy fixed`),
   - `α₁ * lam1 = 0`,
   we deduce:
   - `d (Polynomial.C μ₂) = - Polynomial.X ^ (p - 1) * Polynomial.C (α₁ * μ₂)`,
   - `d (Polynomial.C σb) = - Polynomial.X ^ (p - 1) * Polynomial.C (α₁ * σb)`,
   - `d (Polynomial.C lam1) = 0`,
   - `∀ k : ℕ, d (Polynomial.X ^ k) = (k : ZMod p) • (Polynomial.X ^ (k + p - 1) * Polynomial.C α₁)`
     (in particular `d (Polynomial.X ^ p) = 0`).
2. (Explicit algebra `B p` and differential `d_{2p-2}` on `P(t, μ₂, σb) ⊗ B p`.) Define the
   6-dimensional commutative `ZMod p`-algebra `B p` on basis
   `{1, α₁, λ₁', λ₂α₁, λ₂λ₁', λ₂λ₁'α₁}` with `α₁ * (λ₂λ₁') = λ₁' * (λ₂α₁) = λ₂λ₁'α₁` and
   all other products of non-unit basis elements equal to `0` (modeling the finite factor of
   Theorem `mod p v_1 THH K`). On `MvPolynomial (Fin 3) (B p)` (with `t = X 0`, `μ₂ = X 1`,
   `σb = X 2`), there exists a `B p`-linear derivation `D` satisfying:
   - `D t = t ^ p * C α₁`, `D μ₂ = - t ^ (p - 1) * C α₁ * μ₂`,
     `D σb = - t ^ (p - 1) * C α₁ * σb`, `D (C λ₁') = 0`,
   - `D (t * μ₂) = 0`, `D (t * σb) = 0`, `D (t * C λ₁') = 0`,
   - `∀ f, D (D f) = 0` (so `D` is a genuine square-zero differential on the entire algebra!),
   - for all `s : ℕ` with `2 ≤ s`, the `β_s` image element
     `βImg s := ((s.choose 2 : ZMod p) • ((t * μ₂) ^ (s - 2) * t ^ 2 * C λ₂λ₁')) + ((s : ZMod p) • ((t * μ₂) ^ (s - 1) * t * σb))`
     satisfies `βImg s ≠ 0` whenever `¬ p ∣ s`, and `(t * μ₂) ^ s` is a `D`-cycle (`D ((t * μ₂) ^ s) = 0`,
     matching `AR thm` and the nonvanishing of the `β_s` image in `beta thm`).

Not stated:
- The homotopy-theoretic construction of `THH`, `TC^-`, `V(1)`, the homotopy fixed point
  spectral sequence, the divided-power structure `Γ(σb)` (replaced here by the polynomial ring
  `P(σb)`), the graded-sign convention on odd-degree generators (modeled commutatively),
  the `BP`-Adams spectral sequence computations, and the detection theorems for `K(K(F_q))`
  and `K(K(ℤ))`.

Credit: @yhay81
-/

namespace OMA.S_arxiv_1810_10088

structure B (p : ℕ) : Type where
  c0 : ZMod p
  c1 : ZMod p
  c2 : ZMod p
  c3 : ZMod p
  c4 : ZMod p
  c5 : ZMod p

def addB {p : ℕ} (a b : B p) : B p :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4, a.c5 + b.c5⟩
def negB {p : ℕ} (a : B p) : B p :=
  ⟨-a.c0, -a.c1, -a.c2, -a.c3, -a.c4, -a.c5⟩
def subB {p : ℕ} (a b : B p) : B p :=
  ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3, a.c4 - b.c4, a.c5 - b.c5⟩
def mulB {p : ℕ} (a b : B p) : B p :=
  ⟨a.c0 * b.c0,
   a.c0 * b.c1 + a.c1 * b.c0,
   a.c0 * b.c2 + a.c2 * b.c0,
   a.c0 * b.c3 + a.c3 * b.c0,
   a.c0 * b.c4 + a.c4 * b.c0,
   a.c0 * b.c5 + a.c5 * b.c0 + a.c1 * b.c4 + a.c4 * b.c1 + a.c2 * b.c3 + a.c3 * b.c2⟩

def zeroB (p : ℕ) : B p := ⟨0, 0, 0, 0, 0, 0⟩
def oneB (p : ℕ) : B p := ⟨1, 0, 0, 0, 0, 0⟩

instance (p : ℕ) : CommRing (B p) where
  add := addB
  zero := zeroB p
  neg := negB
  sub := subB
  mul := mulB
  one := oneB p
  add_assoc a b c := by
    cases a; cases b; cases c
    change addB (addB _ _) _ = addB _ (addB _ _)
    simp only [addB, B.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩
  zero_add a := by
    cases a; change addB (zeroB p) _ = _
    simp only [addB, zeroB, B.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩
  add_zero a := by
    cases a; change addB _ (zeroB p) = _
    simp only [addB, zeroB, B.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩
  nsmul := @nsmulRec (B p) ⟨zeroB p⟩ ⟨addB⟩
  nsmul_zero a := rfl
  nsmul_succ n a := rfl
  zsmul := @zsmulRec (B p) ⟨zeroB p⟩ ⟨addB⟩ ⟨negB⟩ (@nsmulRec (B p) ⟨zeroB p⟩ ⟨addB⟩)
  zsmul_zero' a := rfl
  zsmul_succ' n a := rfl
  zsmul_neg' n a := rfl
  sub_eq_add_neg a b := by
    cases a; cases b; change subB _ _ = addB _ (negB _)
    simp only [addB, negB, subB, B.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩
  neg_add_cancel a := by
    cases a; change addB (negB _) _ = zeroB p
    simp only [addB, negB, zeroB, B.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩
  add_comm a b := by
    cases a; cases b; change addB _ _ = addB _ _
    simp only [addB, B.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩
  one_mul a := by
    cases a; change mulB (oneB p) _ = _
    simp only [mulB, oneB, B.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩
  mul_one a := by
    cases a; change mulB _ (oneB p) = _
    simp only [mulB, oneB, B.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩
  mul_comm a b := by
    cases a; cases b; change mulB _ _ = mulB _ _
    simp only [mulB, B.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩
  mul_assoc a b c := by
    cases a; cases b; cases c; change mulB (mulB _ _) _ = mulB _ (mulB _ _)
    simp only [mulB, B.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩
  zero_mul a := by
    cases a; change mulB (zeroB p) _ = zeroB p
    simp only [mulB, zeroB, B.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩
  mul_zero a := by
    cases a; change mulB _ (zeroB p) = zeroB p
    simp only [mulB, zeroB, B.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩
  left_distrib a b c := by
    cases a; cases b; cases c; change mulB _ (addB _ _) = addB (mulB _ _) (mulB _ _)
    simp only [addB, mulB, B.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩
  right_distrib a b c := by
    cases a; cases b; cases c; change mulB (addB _ _) _ = addB (mulB _ _) (mulB _ _)
    simp only [addB, mulB, B.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

def eAlpha1 (p : ℕ) : B p := ⟨0, 1, 0, 0, 0, 0⟩
def eLam1 (p : ℕ) : B p := ⟨0, 0, 1, 0, 0, 0⟩
def eLam2Alpha1 (p : ℕ) : B p := ⟨0, 0, 0, 1, 0, 0⟩
def eLam2Lam1 (p : ℕ) : B p := ⟨0, 0, 0, 0, 1, 0⟩
def eLam2Lam1Alpha1 (p : ℕ) : B p := ⟨0, 0, 0, 0, 0, 1⟩

def MainClaim : Prop :=
  (∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [Algebra (ZMod p) R]
    (d : Derivation (ZMod p) (Polynomial R) (Polynomial R))
    (α₁ μ₂ σb lam1 : R),
    d Polynomial.X = Polynomial.X ^ p * Polynomial.C α₁ →
    d (Polynomial.X * Polynomial.C μ₂) = 0 →
    d (Polynomial.X * Polynomial.C σb) = 0 →
    d (Polynomial.X * Polynomial.C lam1) = 0 →
    α₁ * lam1 = 0 →
    d (Polynomial.C μ₂) = - Polynomial.X ^ (p - 1) * Polynomial.C (α₁ * μ₂) ∧
    d (Polynomial.C σb) = - Polynomial.X ^ (p - 1) * Polynomial.C (α₁ * σb) ∧
    d (Polynomial.C lam1) = 0 ∧
    (∀ k : ℕ, d (Polynomial.X ^ k) =
      (k : ZMod p) • (Polynomial.X ^ (k + p - 1) * Polynomial.C α₁)) ∧
    d (Polynomial.X ^ p) = 0) ∧
  (∀ (p : ℕ) [Fact p.Prime],
    eAlpha1 p * eLam2Lam1 p = eLam2Lam1Alpha1 p ∧
    eLam1 p * eLam2Alpha1 p = eLam2Lam1Alpha1 p ∧
    eAlpha1 p * eAlpha1 p = 0 ∧
    eAlpha1 p * eLam1 p = 0 ∧
    let t : MvPolynomial (Fin 3) (B p) := MvPolynomial.X 0
    let μ₂ : MvPolynomial (Fin 3) (B p) := MvPolynomial.X 1
    let σb : MvPolynomial (Fin 3) (B p) := MvPolynomial.X 2
    ∃ D : Derivation (B p) (MvPolynomial (Fin 3) (B p)) (MvPolynomial (Fin 3) (B p)),
      D t = t ^ p * MvPolynomial.C (eAlpha1 p) ∧
      D μ₂ = - t ^ (p - 1) * MvPolynomial.C (eAlpha1 p) * μ₂ ∧
      D σb = - t ^ (p - 1) * MvPolynomial.C (eAlpha1 p) * σb ∧
      D (MvPolynomial.C (eLam1 p)) = 0 ∧
      D (t * μ₂) = 0 ∧
      D (t * σb) = 0 ∧
      D (t * MvPolynomial.C (eLam1 p)) = 0 ∧
      (∀ f : MvPolynomial (Fin 3) (B p), D (D f) = 0) ∧
      (∀ s : ℕ, 1 ≤ s →
        let βImg : MvPolynomial (Fin 3) (B p) :=
          (if 2 ≤ s then
            MvPolynomial.C (⟨(s.choose 2 : ZMod p), 0, 0, 0, 0, 0⟩ : B p) *
              ((t * μ₂) ^ (s - 2) * t ^ 2 * MvPolynomial.C (eLam2Lam1 p))
           else 0) +
          MvPolynomial.C (⟨(s : ZMod p), 0, 0, 0, 0, 0⟩ : B p) * ((t * μ₂) ^ (s - 1) * t * σb)
        D ((t * μ₂) ^ s) = 0 ∧ (¬ p ∣ s → βImg ≠ 0)))

theorem main : MainClaim := by sorry

end OMA.S_arxiv_1810_10088
