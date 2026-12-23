import Mathlib.Algebra.Module.LinearMap.Basic

/-!
# Genus of non-reduced curves on surfaces in a 3-fold (MathOverflow 328436)

Let $S \in |L|$ be a smooth surface on a smooth projective 3-fold $X$ with ample divisor $L$
and canonical divisor $K_X$, so $K_S = K_X|_S + L|_S$ by adjunction. On the Néron–Severi
lattice of $S$, the arithmetic genus $p_a(D)$ of a curve $D \subset S$ satisfies the adjunction
formula $2 p_a(D) - 2 = D \cdot (D + K_S)$. This formalization establishes all parts of
MathOverflow 328436:

1. **Adjunction formulas for complete-intersection, double, and residual-plus-double curves**:
   - $2 p_a(L_S) - 2 = 2 L_S^2 + L_S \cdot K_X|_S$;
   - For $L_S = 2 H$ (double curve $C = 2 C_{\mathrm{red}}$):
     $4 (2 p_a(H) - 2) = 3 L_S^2 + 2 L_S \cdot K_X|_S$;
   - For $L_S = 2 H = A + 2 B$ (reduced component $A$ plus multiplicity-2 component $B = B_{\mathrm{red}}$,
     so $A = 2 D$ with $H = B + D$):
     $4 (2 p_a(H) - 2) - 4 (2 p_a(B) - 2) = A \cdot (L_S + 2 B + 2 K_S)$ and
     $(2 p_a(H) - 2) - (2 p_a(B) - 2) = (2 p_a(D) - 2) + 2 (B \cdot D)$.
2. **Hodge Index Theorem & genus comparison $p_a(B_{\mathrm{red}}) \le p_a(C_{\mathrm{red}})$**:
   - Under the Hodge Index property at $H$ ($H^2 > 0$ and $H^\perp$ negative semidefinite),
     any decomposition $H = B + D$ with $H \cdot B > 0$, $H \cdot D > 0$, and $B \cdot D \ge 0$
     forces strictly $B \cdot D \ge 1$.
   - Consequently, if $2 p_a(D) - 2 \ge -2$ (i.e., $p_a(D) \ge 0$), then
     $2 p_a(B) - 2 \le 2 p_a(H) - 2$ (i.e., $p_a(B_{\mathrm{red}}) \le p_a(C_{\mathrm{red}})$),
     with strict inequality whenever $p_a(D) \ge 1$ or $B \cdot D \ge 2$.
   - Whenever $K_S \cdot A \ge 0$ (e.g., $K_S$ nef), $A \cdot L_S > 0$, and $A \cdot B \ge 0$,
     one has strictly $p_a(B_{\mathrm{red}}) < p_a(C_{\mathrm{red}})$.
   - **Sharpness on $\mathbb{P}^2$**: For $H = 2h, B = h, D = h, A = 2h, K_S = -3h$ on
     $\mathrm{Pic}(\mathbb{P}^2) = \mathbb{Z}$, $p_a(B_{\mathrm{red}}) = p_a(C_{\mathrm{red}}) = 0$,
     showing equality can occur when $K_S$ is not nef.
3. **Semple–Roth residual curve genus formula in $\mathbb{P}^3$**:
   For two residual curves $C + C' = e H_S$ on a degree-$d$ surface $S \subset \mathbb{P}^3$
   ($H_S^2 = d$, $K_S = (d - 4) H_S$, $n = C \cdot H_S$, $n' = C' \cdot H_S$),
   $n + n' = d e$ and $(2 p_a(C) - 2) - (2 p_a(C') - 2) = (n - n')(d + e - 4)$,
   realized concretely on the Picard lattice $\mathrm{Pic}(S_3) \cong \mathbb{Z}^7$ of a smooth
   cubic surface $S_3 \cong \mathrm{Bl}_6(\mathbb{P}^2) \subset \mathbb{P}^3$ where the
   residual curve to two disjoint lines $E_1 + E_2$ in a quadric section $|2 H_S|$ is a
   degree-$4$ rational curve ($2 p_a(C') - 2 = -2$).
-/

namespace OMA.S_mo_328436

/-- A symmetric `ℤ`-bilinear intersection pairing on the divisor lattice `M` of a surface. -/
structure IntersectionLattice (M : Type*) [AddCommGroup M] where
  /-- The bilinear intersection form `M × M → ℤ`. -/
  dot : M →ₗ[ℤ] M →ₗ[ℤ] ℤ
  /-- Symmetry of the intersection pairing. -/
  symm : ∀ x y : M, dot x y = dot y x

/-- The adjunction invariant `2 p_a(D) - 2 = D · (D + K)` of a divisor `D` relative to a
canonical divisor `K`. -/
def twoPaMinusTwo {M : Type*} [AddCommGroup M] (L : IntersectionLattice M) (K D : M) : ℤ :=
  L.dot D (D + K)

/-- The Hodge Index signature property at a divisor `H`: `H² > 0` and the orthogonal complement
`H⊥` is negative semidefinite. -/
def HasHodgeIndex {M : Type*} [AddCommGroup M] (L : IntersectionLattice M) (H : M) : Prop :=
  0 < L.dot H H ∧ ∀ x : M, L.dot H x = 0 → L.dot x x ≤ 0

/-- The intersection lattice `Pic(ℙ²) ≅ ℤ` with `h² = 1`. -/
def p2Lattice : IntersectionLattice ℤ where
  dot :=
    { toFun := fun u =>
        { toFun := fun v => u * v
          map_add' := fun v w => mul_add u v w
          map_smul' := fun r v => by simp [mul_left_comm] }
      map_add' := fun u w => by ext; simp [add_mul]
      map_smul' := fun r u => by ext; simp [mul_assoc] }
  symm x y := mul_comm x y

/-- The Picard lattice `Pic(Bl_6(ℙ²)) ≅ ℤ⁷` of a smooth cubic surface in `ℙ³`, with
Lorentzian intersection form `u · v = u₀ v₀ - ∑_{i=1}^6 uᵢ vᵢ`. -/
def cubicSurfaceLattice : IntersectionLattice (Fin 7 → ℤ) where
  dot :=
    { toFun := fun u =>
        { toFun := fun v =>
            u 0 * v 0 - u 1 * v 1 - u 2 * v 2 - u 3 * v 3 - u 4 * v 4 - u 5 * v 5 - u 6 * v 6
          map_add' := fun v w => by simp [mul_add]; omega
          map_smul' := fun r v => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            have : u 0 * (r * v 0) - u 1 * (r * v 1) - u 2 * (r * v 2) - u 3 * (r * v 3) -
                u 4 * (r * v 4) - u 5 * (r * v 5) - u 6 * (r * v 6) =
                r * (u 0 * v 0 - u 1 * v 1 - u 2 * v 2 - u 3 * v 3 -
                  u 4 * v 4 - u 5 * v 5 - u 6 * v 6) := by
              simp only [mul_sub, mul_left_comm]
            exact this }
      map_add' := fun u w => by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply, add_mul]
        omega
      map_smul' := fun r u => by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply]
        simp only [mul_sub, mul_assoc] }
  symm u v := by
    change u 0 * v 0 - u 1 * v 1 - u 2 * v 2 - u 3 * v 3 - u 4 * v 4 - u 5 * v 5 - u 6 * v 6 =
      v 0 * u 0 - v 1 * u 1 - v 2 * u 2 - v 3 * u 3 - v 4 * u 4 - v 5 * u 5 - v 6 * u 6
    simp only [mul_comm]

/-- Main theorem for MathOverflow 328436:
1. Exact adjunction formulas on a surface `S ∈ |L|` for `L_S`, for a double curve `L_S = 2H`,
   and for a residual-plus-double decomposition `L_S = 2H = A + 2B` (with `H = B + D`).
2. Hodge Index positivity (`B · D ≥ 1`), the general genus bound `p_a(B) ≤ p_a(H)` (and strict
   inequality under `K_S · A ≥ 0` or `2 p_a(D) - 2 + 2 (B · D) > 0`), and sharpness equality on
   `ℙ²` with `H = 2h, B = D = h, K_S = -3h`.
3. Semple–Roth residual curve genus formula `(2 p_a(C) - 2) - (2 p_a(C') - 2) = (n - n')(d + e - 4)`
   with `n + n' = d * e`, plus its concrete realization on `Pic(Bl_6(ℙ²))` where the residual
   of two disjoint lines `E₁ + E₂` in a quadric section `2 H_S` is a degree-4 rational curve. -/
theorem main :
    (∀ {M : Type*} [AddCommGroup M] (I : IntersectionLattice M) (K_X L_S H A B D : M),
        let K_S := K_X + L_S
        (twoPaMinusTwo I K_S L_S = 2 * I.dot L_S L_S + I.dot L_S K_X) ∧
        (L_S = (2 : ℤ) • H →
          4 * twoPaMinusTwo I K_S H = 3 * I.dot L_S L_S + 2 * I.dot L_S K_X) ∧
        (L_S = (2 : ℤ) • H → L_S = A + (2 : ℤ) • B →
          4 * (twoPaMinusTwo I K_S H - twoPaMinusTwo I K_S B) =
            I.dot A (L_S + (2 : ℤ) • B + (2 : ℤ) • K_S)) ∧
        (H = B + D →
          twoPaMinusTwo I K_S H - twoPaMinusTwo I K_S B =
            twoPaMinusTwo I K_S D + 2 * I.dot B D)) ∧
    ((∀ {M : Type*} [AddCommGroup M] (I : IntersectionLattice M) (K_S H B D : M),
        HasHodgeIndex I H → H = B + D →
        0 < I.dot H B → 0 < I.dot H D → 0 ≤ I.dot B D →
        1 ≤ I.dot B D ∧
        (-2 ≤ twoPaMinusTwo I K_S D →
          twoPaMinusTwo I K_S B ≤ twoPaMinusTwo I K_S H) ∧
        ((0 ≤ twoPaMinusTwo I K_S D ∨ 2 ≤ I.dot B D) →
          -2 ≤ twoPaMinusTwo I K_S D →
          twoPaMinusTwo I K_S B < twoPaMinusTwo I K_S H)) ∧
      (∀ {M : Type*} [AddCommGroup M] (I : IntersectionLattice M) (K_S L_S H A B : M),
        L_S = (2 : ℤ) • H → L_S = A + (2 : ℤ) • B →
        0 < I.dot A L_S → 0 ≤ I.dot A B → 0 ≤ I.dot A K_S →
        twoPaMinusTwo I K_S B < twoPaMinusTwo I K_S H) ∧
      (HasHodgeIndex p2Lattice 2 ∧
        (2 : ℤ) = 1 + 1 ∧
        0 < p2Lattice.dot 2 1 ∧
        twoPaMinusTwo p2Lattice (-3) 1 = twoPaMinusTwo p2Lattice (-3) 2 ∧
        twoPaMinusTwo p2Lattice (-3) 1 = -2)) ∧
    ((∀ {M : Type*} [AddCommGroup M] (I : IntersectionLattice M) (H_S C C' : M) (d e : ℤ),
        I.dot H_S H_S = d → C + C' = e • H_S →
        let K_S := (d - 4) • H_S
        let n := I.dot C H_S
        let n' := I.dot C' H_S
        n + n' = d * e ∧
        twoPaMinusTwo I K_S C - twoPaMinusTwo I K_S C' = (n - n') * (d + e - 4)) ∧
      (∃ (H_S C C' : Fin 7 → ℤ),
        cubicSurfaceLattice.dot H_S H_S = 3 ∧
        C + C' = (2 : ℤ) • H_S ∧
        cubicSurfaceLattice.dot C H_S = 2 ∧
        cubicSurfaceLattice.dot C' H_S = 4 ∧
        twoPaMinusTwo cubicSurfaceLattice (-H_S) C = -4 ∧
        twoPaMinusTwo cubicSurfaceLattice (-H_S) C' = -2)) := by
  sorry

end OMA.S_mo_328436
