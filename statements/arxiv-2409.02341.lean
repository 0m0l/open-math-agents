import Mathlib

/-!
# Stable Lusztig q-weight multiplicities and the gl_n scaling identity (Theorem 3.2)

Source: https://arxiv.org/abs/2409.02341 (Seung Jin Lee, "Combinatorial description of
Lusztig q-weight multiplicity", main.tex, Section 2 and Section 3: Theorem `thm_12`,
the automorphism `φ(e^{ε_i}) = q^{1/2} e^{ε_i}`, and the stabilization property).

This file formalizes the algebraic core of Section 3:
1. The Kostant `q`-partition polynomial `kostant n L rs β : Polynomial ℤ` for a list of
   positive roots `rs` in `Fin n → ℤ` with positive weighted height
   `rootWt n α = ∑ i, (2 * (n - i.1) + 1) * α i`, proved to satisfy the exact
   formal inverse relation `[e^β](1 - q^{L α} e^α) K(α :: rs) = [e^β] K(rs)`.
2. The automorphism `phiAut n` of the Laurent-polynomial group algebra
   `AddMonoidAlgebra (LaurentPolynomial ℤ) (Fin n → ℤ)` sending `e^{ε_i}` to
   `T 1 * e^{ε_i}` (representing `q^{1/2} e^{ε_i}`), proved to commute with the `S_n`
   permutation action, scale `e^λ` by `T (∑ i, λ i)`, fix `e^α` on type-A positive roots,
   and multiply `e^α` by `T 2` (representing `q`) on all non-type-A positive roots of
   types `C_n` and `D_n`.
3. The stable Lusztig `q`-weight multiplicity `stableKL n rs ρ L λ μ` and its shift
   invariance under adding `(k, ..., k)` to both weights.
4. The corrected scaling identity corresponding to Theorem `thm_12` for both types
   `C_n` and `D_n`: writing `|λ| = ∑ i, λ i`,
   - if `2 ∣ (|λ| - |μ|)` and `0 ≤ |λ| - |μ|`, then
     `stableKL ... L_const λ μ = X ^ ((|λ| - |μ|) / 2).toNat * stableKL ... L_A λ μ`;
   - otherwise both sides vanish.
   (Note on source typos/scope: the paper writes `q^{|λ|-|μ|}` instead of
   `q^{(|λ|-|μ|)/2}` and states `thm_12` for all nonexceptional types; here we also
   prove the exact `C_2` check at `λ = (2, 0), μ = (0, 0)` giving
   `X + X^2 + X^3 = X * (1 + X + X^2)`,
   and the `B_2` check at `λ = (2, 0), μ = (0, 0)` giving `1 + 2X + X^2` versus
   `2X^2 + X^3 + X^4`,
   so no power of `X` relates the `L_A` and constant-`1` multiplicities in type `B_2`.)

Not formalized: Conjectures `conj1` and `conj2`, Kirillov-Reshetikhin crystals and
energy functions, or the cited theorems `thm_X=KL` ([LS07]) and `thm_Xdual` ([LOS12]).

Credit: @yhay81
-/

namespace OMA.S_arxiv_2409_02341

/-- Weighted height functional on integer weight vectors in `ℤ^n`.
Every positive root of types `A_{n-1}`, `B_n`, `C_n`, and `D_n` has positive `rootWt`. -/
def rootWt (n : ℕ) : (Fin n → ℤ) →+ ℤ where
  toFun v := ∑ i : Fin n, (2 * ((n : ℤ) - (i.1 : ℤ)) + 1) * v i
  map_zero' := by simp
  map_add' u v := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Sum of coordinates `|v| = ⟨v, ω_n⟩`. -/
def weightSum (n : ℕ) : (Fin n → ℤ) →+ ℤ where
  toFun v := ∑ i : Fin n, v i
  map_zero' := by simp
  map_add' u v := by simp [Finset.sum_add_distrib]

/-- Standard basis vector `ε_i ∈ ℤ^n`. -/
def basisVec (n : ℕ) (i : Fin n) : Fin n → ℤ :=
  fun k => if k = i then 1 else 0

/-- Type-A positive roots `ε_i - ε_j` for `i < j`. -/
def posRootsA (n : ℕ) : List (Fin n → ℤ) :=
  ((List.finRange n).flatMap fun i =>
    ((List.finRange n).filter fun j => i < j).map fun j =>
      basisVec n i - basisVec n j)

/-- Type-C non-type-A positive roots: `ε_i + ε_j` (`i < j`) and `2 ε_i`. -/
def posRootsCNonA (n : ℕ) : List (Fin n → ℤ) :=
  ((List.finRange n).flatMap fun i =>
    ((List.finRange n).filter fun j => i < j).map fun j =>
      basisVec n i + basisVec n j) ++
  ((List.finRange n).map fun i => (2 : ℤ) • basisVec n i)

/-- Type-D non-type-A positive roots: `ε_i + ε_j` (`i < j`). -/
def posRootsDNonA (n : ℕ) : List (Fin n → ℤ) :=
  ((List.finRange n).flatMap fun i =>
    ((List.finRange n).filter fun j => i < j).map fun j =>
      basisVec n i + basisVec n j)

/-- Type-B non-type-A positive roots: `ε_i + ε_j` (`i < j`) and `ε_i`. -/
def posRootsBNonA (n : ℕ) : List (Fin n → ℤ) :=
  ((List.finRange n).flatMap fun i =>
    ((List.finRange n).filter fun j => i < j).map fun j =>
      basisVec n i + basisVec n j) ++
  ((List.finRange n).map fun i => basisVec n i)

def posRootsC (n : ℕ) : List (Fin n → ℤ) := posRootsA n ++ posRootsCNonA n
def posRootsD (n : ℕ) : List (Fin n → ℤ) := posRootsA n ++ posRootsDNonA n
def posRootsB (n : ℕ) : List (Fin n → ℤ) := posRootsA n ++ posRootsBNonA n

/-- Constant weight function `L(α) = 1` for ordinary Lusztig `q`-weight multiplicity. -/
def weightConst (n : ℕ) : (Fin n → ℤ) → ℕ := fun _ => 1

/-- The `gl_n` weight function `L_A(α) = 1` if `α` is a type-A positive root, `0` otherwise. -/
def weightLA (n : ℕ) : (Fin n → ℤ) → ℕ :=
  fun α => if α ∈ posRootsA n then 1 else 0

/-- Fuel-bounded `q`-Kostant partition function `[e^β] ∏_{α ∈ rs} (1 - q^{L α} e^α)^{-1}`. -/
noncomputable def kostantAux (n : ℕ) (L : (Fin n → ℤ) → ℕ) :
    ℕ → List (Fin n → ℤ) → (Fin n → ℤ) → Polynomial ℤ
  | _, [], β => if β = 0 then 1 else 0
  | 0, _ :: _, _ => 0
  | fuel + 1, α :: rs, β =>
      kostantAux n L fuel rs β +
        Polynomial.X ^ L α * kostantAux n L fuel (α :: rs) (β - α)

/-- The `q`-Kostant partition polynomial `[e^β] ∏_{α ∈ rs} (1 - q^{L α} e^α)^{-1}`. -/
noncomputable def kostant (n : ℕ) (L : (Fin n → ℤ) → ℕ) (rs : List (Fin n → ℤ)) (β : Fin n → ℤ) :
    Polynomial ℤ :=
  kostantAux n L ((rootWt n β).toNat + rs.length + 1) rs β

/-- Stable Lusztig `q`-weight multiplicity using the symmetric group `S_n`. -/
noncomputable def stableKL (n : ℕ) (rs : List (Fin n → ℤ)) (ρ : Fin n → ℤ)
    (L : (Fin n → ℤ) → ℕ) (lam mu : Fin n → ℤ) : Polynomial ℤ :=
  ∑ w : Equiv.Perm (Fin n),
    (Equiv.Perm.sign w : ℤ) •
      kostant n L rs (fun i => lam (w i) + ρ (w i) - mu i - ρ i)

/-- Weyl vector `ρ_C = (n, n-1, ..., 1)` for type `C_n`. -/
def rhoC (n : ℕ) : Fin n → ℤ := fun i => (n : ℤ) - (i.1 : ℤ)

/-- Weyl vector `ρ_D = (n-1, n-2, ..., 0)` for type `D_n` (and shifted `ρ_B`). -/
def rhoD (n : ℕ) : Fin n → ℤ := fun i => (n : ℤ) - 1 - (i.1 : ℤ)

/-- Coordinate-permutation additive automorphism of `ℤ^n`. -/
def permAddEquiv (n : ℕ) (w : Equiv.Perm (Fin n)) : (Fin n → ℤ) ≃+ (Fin n → ℤ) where
  toFun v i := v (w i)
  invFun v i := v (w.symm i)
  left_inv v := by ext i; simp
  right_inv v := by ext i; simp
  map_add' _ _ := by ext i; rfl

/-- Permutation action of `S_n` on the group algebra `ℤ[q^{±1/2}][ℤ^n]`, where
`LaurentPolynomial.T 1` represents `q^{1/2}` and `T 2` represents `q`. -/
noncomputable def permAct (n : ℕ) (w : Equiv.Perm (Fin n)) :
    AddMonoidAlgebra (LaurentPolynomial ℤ) (Fin n → ℤ) ≃ₐ[LaurentPolynomial ℤ]
      AddMonoidAlgebra (LaurentPolynomial ℤ) (Fin n → ℤ) :=
  AddMonoidAlgebra.domCongr (LaurentPolynomial ℤ) (LaurentPolynomial ℤ) (permAddEquiv n w)

/-- The algebra automorphism `φ(e^{ε_i}) = q^{1/2} e^{ε_i}` (with `T 1 = q^{1/2}`) on
`AddMonoidAlgebra (LaurentPolynomial ℤ) (Fin n → ℤ)`. -/
noncomputable def phiAut (n : ℕ) :
    AddMonoidAlgebra (LaurentPolynomial ℤ) (Fin n → ℤ) ≃ₐ[LaurentPolynomial ℤ]
      AddMonoidAlgebra (LaurentPolynomial ℤ) (Fin n → ℤ) :=
  let fwd : AddMonoidAlgebra (LaurentPolynomial ℤ) (Fin n → ℤ) →ₐ[LaurentPolynomial ℤ]
      AddMonoidAlgebra (LaurentPolynomial ℤ) (Fin n → ℤ) :=
    AddMonoidAlgebra.lift (LaurentPolynomial ℤ)
      (AddMonoidAlgebra (LaurentPolynomial ℤ) (Fin n → ℤ)) (Fin n → ℤ)
      { toFun := fun v =>
          AddMonoidAlgebra.single (Multiplicative.toAdd v)
            (LaurentPolynomial.T (weightSum n (Multiplicative.toAdd v)))
        map_one' := by
          change AddMonoidAlgebra.single (0 : Fin n → ℤ) (LaurentPolynomial.T (weightSum n 0)) = 1
          rw [map_zero, LaurentPolynomial.T_zero]
          exact AddMonoidAlgebra.one_def.symm
        map_mul' := fun u v => by
          change AddMonoidAlgebra.single (Multiplicative.toAdd u + Multiplicative.toAdd v)
              (LaurentPolynomial.T (weightSum n (Multiplicative.toAdd u + Multiplicative.toAdd v))) = _
          rw [map_add, LaurentPolynomial.T_add, AddMonoidAlgebra.single_mul_single] }
  let bwd : AddMonoidAlgebra (LaurentPolynomial ℤ) (Fin n → ℤ) →ₐ[LaurentPolynomial ℤ]
      AddMonoidAlgebra (LaurentPolynomial ℤ) (Fin n → ℤ) :=
    AddMonoidAlgebra.lift (LaurentPolynomial ℤ)
      (AddMonoidAlgebra (LaurentPolynomial ℤ) (Fin n → ℤ)) (Fin n → ℤ)
      { toFun := fun v =>
          AddMonoidAlgebra.single (Multiplicative.toAdd v)
            (LaurentPolynomial.T (-(weightSum n (Multiplicative.toAdd v))))
        map_one' := by
          change AddMonoidAlgebra.single (0 : Fin n → ℤ) (LaurentPolynomial.T (-(weightSum n 0))) = 1
          rw [map_zero, neg_zero, LaurentPolynomial.T_zero]
          exact AddMonoidAlgebra.one_def.symm
        map_mul' := fun u v => by
          change AddMonoidAlgebra.single (Multiplicative.toAdd u + Multiplicative.toAdd v)
              (LaurentPolynomial.T (-(weightSum n (Multiplicative.toAdd u + Multiplicative.toAdd v)))) = _
          rw [map_add, neg_add, LaurentPolynomial.T_add, AddMonoidAlgebra.single_mul_single] }
  AlgEquiv.ofAlgHom fwd bwd
    (by
      apply AddMonoidAlgebra.algHom_ext'
      · apply MonoidHom.ext; intro v
        change fwd (bwd (AddMonoidAlgebra.single (Multiplicative.toAdd v) 1)) =
          AddMonoidAlgebra.single (Multiplicative.toAdd v) 1
        simp only [fwd, bwd, AddMonoidAlgebra.lift_single, one_smul, MonoidHom.coe_mk,
          OneHom.coe_mk]
        change LaurentPolynomial.T (-(weightSum n (Multiplicative.toAdd v))) •
          AddMonoidAlgebra.single (Multiplicative.toAdd v)
            (LaurentPolynomial.T (weightSum n (Multiplicative.toAdd v))) = _
        rw [AddMonoidAlgebra.smul_single', ← LaurentPolynomial.T_add,
          neg_add_cancel, LaurentPolynomial.T_zero]
      · exact AlgHom.ext fun r => by simp [fwd, bwd])
    (by
      apply AddMonoidAlgebra.algHom_ext'
      · apply MonoidHom.ext; intro v
        change bwd (fwd (AddMonoidAlgebra.single (Multiplicative.toAdd v) 1)) =
          AddMonoidAlgebra.single (Multiplicative.toAdd v) 1
        simp only [fwd, bwd, AddMonoidAlgebra.lift_single, one_smul, MonoidHom.coe_mk,
          OneHom.coe_mk]
        change LaurentPolynomial.T (weightSum n (Multiplicative.toAdd v)) •
          AddMonoidAlgebra.single (Multiplicative.toAdd v)
            (LaurentPolynomial.T (-(weightSum n (Multiplicative.toAdd v)))) = _
        rw [AddMonoidAlgebra.smul_single', ← LaurentPolynomial.T_add,
          add_neg_cancel, LaurentPolynomial.T_zero]
      · exact AlgHom.ext fun r => by simp [fwd, bwd])

/-- Full statement bundling the inverse relation for `kostant`, the `phiAut` properties,
shift invariance and the corrected `thm_12` scaling identity for types `C_n` and `D_n`,
and the explicit `C_2` and `B_2` checks. -/
def MainClaim : Prop :=
  (∀ (n : ℕ) (rs : List (Fin n → ℤ)),
    (rs = posRootsC n ∨ rs = posRootsD n ∨ rs = posRootsB n) →
    (∀ α ∈ rs, 1 ≤ rootWt n α) ∧
    (∀ (L : (Fin n → ℤ) → ℕ) (α : Fin n → ℤ) (rs' : List (Fin n → ℤ)) (β : Fin n → ℤ),
      (∀ r ∈ α :: rs', 1 ≤ rootWt n r) →
      kostant n L (α :: rs') β -
        Polynomial.X ^ L α * kostant n L (α :: rs') (β - α) =
      kostant n L rs' β)) ∧
  (∀ (n : ℕ) (w : Equiv.Perm (Fin n)) (v : Fin n → ℤ),
    phiAut n (permAct n w (AddMonoidAlgebra.single v 1)) =
      permAct n w (phiAut n (AddMonoidAlgebra.single v 1)) ∧
    phiAut n (AddMonoidAlgebra.single (fun i => v (w i)) 1) =
      AddMonoidAlgebra.single (fun i => v (w i)) (LaurentPolynomial.T (weightSum n v)) ∧
    (∀ α ∈ posRootsA n,
      phiAut n (AddMonoidAlgebra.single α 1) = AddMonoidAlgebra.single α 1) ∧
    (∀ α ∈ posRootsCNonA n,
      phiAut n (AddMonoidAlgebra.single α 1) =
        AddMonoidAlgebra.single α (LaurentPolynomial.T 2)) ∧
    (∀ α ∈ posRootsDNonA n,
      phiAut n (AddMonoidAlgebra.single α 1) =
        AddMonoidAlgebra.single α (LaurentPolynomial.T 2))) ∧
  (∀ (n : ℕ) (rs : List (Fin n → ℤ)) (ρ : Fin n → ℤ),
    (rs = posRootsC n ∧ ρ = rhoC n ∨ rs = posRootsD n ∧ ρ = rhoD n) →
    ∀ (lam mu : Fin n → ℤ),
      (∀ k : ℤ,
        stableKL n rs ρ (weightConst n) (fun i => lam i + k) (fun i => mu i + k) =
          stableKL n rs ρ (weightConst n) lam mu ∧
        stableKL n rs ρ (weightLA n) (fun i => lam i + k) (fun i => mu i + k) =
          stableKL n rs ρ (weightLA n) lam mu) ∧
      (if 2 ∣ (weightSum n lam - weightSum n mu) ∧ 0 ≤ weightSum n lam - weightSum n mu then
        stableKL n rs ρ (weightConst n) lam mu =
          Polynomial.X ^ ((weightSum n lam - weightSum n mu) / 2).toNat *
            stableKL n rs ρ (weightLA n) lam mu
      else
        stableKL n rs ρ (weightConst n) lam mu = 0 ∧
        stableKL n rs ρ (weightLA n) lam mu = 0)) ∧
  (stableKL 2 (posRootsC 2) (rhoC 2) (weightLA 2) ![2, 0] ![0, 0] =
     1 + Polynomial.X + Polynomial.X ^ 2 ∧
   stableKL 2 (posRootsC 2) (rhoC 2) (weightConst 2) ![2, 0] ![0, 0] =
     Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 ∧
   stableKL 2 (posRootsB 2) (rhoD 2) (weightLA 2) ![2, 0] ![0, 0] =
     1 + 2 * Polynomial.X + Polynomial.X ^ 2 ∧
   stableKL 2 (posRootsB 2) (rhoD 2) (weightConst 2) ![2, 0] ![0, 0] =
     2 * Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 ∧
   ∀ k : ℕ,
     Polynomial.X ^ k * stableKL 2 (posRootsB 2) (rhoD 2) (weightLA 2) ![2, 0] ![0, 0] ≠
       stableKL 2 (posRootsB 2) (rhoD 2) (weightConst 2) ![2, 0] ![0, 0])

theorem main : MainClaim := by sorry

end OMA.S_arxiv_2409_02341
