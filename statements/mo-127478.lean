import Mathlib.Algebra.Ring.Defs

/-!
# Flag Varieties via Quiver Varieties (MO 127478)

In type $A_{n-1}$, Nakajima's quiver variety $\mathfrak{M}_{A_{n-1}}(v, w)$ for
$v = (1, 2, \dots, n-1)$ and single-vertex framing $w = (0, \dots, 0, n)$ realizes
the cotangent bundle $T^*\mathcal{F}(\mathrm{SL}_n)$ of the full flag variety.
This file formalizes both the positive type-$A$ realization (Cartan-matrix zero-weight
and dimension identities for all $n \ge 2$, explicit first-principles moment-map
realization of $T^*\mathcal{F}(\mathrm{SL}_3)$ over any commutative ring $K$, and
the tensor-product zero-weight multiplicity $|W(A_2)| = 6$) and the sharp obstructions
in type $D_4$:
1. No single-vertex framing $w = k e_i$ of $D_4$ can yield a zero-weight quiver variety
   of dimension $24 = \dim T^*\mathcal{F}(D_4)$ (dimensions are $2k^2$ or $k^2$).
2. Across all $(v, w) \in \mathbb{N}^4 \times \mathbb{N}^4$, there is a unique
   zero-weight $24$-dimensional $D_4$ datum, namely $v = (6, 4, 4, 4)$, $w = (0, 2, 2, 2)$.
3. For that unique $D_4$ datum, the zero-weight multiplicity of the associated
   fundamental tensor product $V_8^{\otimes 2} \otimes (S_8^+)^{\otimes 2} \otimes
   (S_8^-)^{\otimes 2}$ is $4960 \neq 192 = |W(D_4)| = \chi(\mathcal{F}(D_4))$.
-/

namespace OMA.S_mo_127478

/-- Finite sum over `Fin m` into an additive commutative monoid. -/
def finSum {M : Type*} [Zero M] [Add M] : ∀ (m : ℕ), (Fin m → M) → M
  | 0, _ => 0
  | m + 1, f => finSum m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨m, Nat.lt_succ_self m⟩

/-- Matrix multiplication `(m × p) * (p × q) → (m × q)` over a commutative ring. -/
def matMul {K : Type*} [CommRing K] {m p q : ℕ}
    (A : Fin m → Fin p → K) (B : Fin p → Fin q → K) : Fin m → Fin q → K :=
  fun i k => finSum p (fun j => A i j * B j k)

/-- Identity matrix of size `m × m`. -/
def matOne {K : Type*} [CommRing K] (m : ℕ) : Fin m → Fin m → K :=
  fun i j => if i.val = j.val then 1 else 0

/-- Two-sided matrix inverse witness `A * AInv = I` and `AInv * A = I`. -/
def isMatInv {K : Type*} [CommRing K] {m : ℕ}
    (A AInv : Fin m → Fin m → K) : Prop :=
  matMul A AInv = matOne m ∧ matMul AInv A = matOne m

/-- Matrix-vector product `(m × n) * (n) → (m)` over a commutative ring. -/
def matVec {K : Type*} [CommRing K] {m n : ℕ}
    (A : Fin m → Fin n → K) (x : Fin n → K) : Fin m → K :=
  fun i => finSum n (fun j => A i j * x j)

/-- Type `A_{r}` Cartan matrix of size `r × r` over `ℤ`. -/
def cartanA (r : ℕ) (i j : Fin r) : ℤ :=
  if i.val = j.val then 2
  else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1
  else 0

/-- Standard type `A_{n-1}` dimension vector `v = (1, 2, ..., n - 1)`. -/
def dimVecA (n : ℕ) (i : Fin (n - 1)) : ℤ := (i.val + 1 : ℤ)

/-- Standard type `A_{n-1}` single-vertex framing vector `w = (0, ..., 0, n)`. -/
def frameVecA (n : ℕ) (i : Fin (n - 1)) : ℤ :=
  if i.val + 2 = n then (n : ℤ) else 0

/-- Nakajima quiver variety dimension `v^T (2w - C v)` for Cartan matrix `C`. -/
def nakajimaDim {r : ℕ} (C : Fin r → Fin r → ℤ) (v w : Fin r → ℤ) : ℤ :=
  finSum r (fun i => v i * (2 * w i - finSum r (fun j => C i j * v j)))

/-- Nakajima moment map equations for the `A_2` quiver with `v = (1, 2), w = (0, 3)`:
    `μ_1 = B_1^* B_1 = 0` on `K^1` and `μ_2 = i j - B_1 B_1^* = 0` on `K^2`. -/
def isNakajimaA2Rep {K : Type*} [CommRing K]
    (B1 : Fin 2 → Fin 1 → K) (B1s : Fin 1 → Fin 2 → K)
    (j : Fin 3 → Fin 2 → K) (i : Fin 2 → Fin 3 → K) : Prop :=
  matMul B1s B1 = (fun _ _ => 0) ∧
  matMul i j = matMul B1 B1s

/-- Induced Springer endomorphism `X = j ∘ i ∈ End(K^3)`. -/
def springerEndo {K : Type*} [CommRing K]
    (j : Fin 3 → Fin 2 → K) (i : Fin 2 → Fin 3 → K) : Fin 3 → Fin 3 → K :=
  matMul j i

/-- Strictly upper-triangular `3 × 3` matrix with entries `(x01, x02, x12)`. -/
def strictUpper3 {K : Type*} [CommRing K] (x01 x02 x12 : K) : Fin 3 → Fin 3 → K :=
  fun r c =>
    if r.val = 0 ∧ c.val = 1 then x01
    else if r.val = 0 ∧ c.val = 2 then x02
    else if r.val = 1 ∧ c.val = 2 then x12
    else 0

/-- Type `A_2` fundamental representation `ℂ^3` weight set in `ℤ^3` (sum-zero shifted by `(1,1,1)`
    is equivalent to standard basis `e_0, e_1, e_2` having sum `(1, 1, 1)`). -/
def std3Weight (i : Fin 3) (c : Fin 3) : ℤ :=
  if i.val = c.val then 1 else 0

/-- Zero-weight multiplicity of `(ℂ^3)^{⊗ 3}` (i.e. weight `(1, 1, 1)` in `std3Weight^{⊗ 3}`). -/
def tensorZeroWeightMultA2 : ℕ :=
  finSum 3 fun i1 => finSum 3 fun i2 => finSum 3 fun i3 =>
    if std3Weight i1 ⟨0, by omega⟩ + std3Weight i2 ⟨0, by omega⟩ + std3Weight i3 ⟨0, by omega⟩ = 1 ∧
       std3Weight i1 ⟨1, by omega⟩ + std3Weight i2 ⟨1, by omega⟩ + std3Weight i3 ⟨1, by omega⟩ = 1 ∧
       std3Weight i1 ⟨2, by omega⟩ + std3Weight i2 ⟨2, by omega⟩ + std3Weight i3 ⟨2, by omega⟩ = 1
    then 1 else 0

/-- Type `D_4` Cartan matrix with central node `0` and leaves `1, 2, 3`. -/
def cartanD4 (i j : Fin 4) : ℤ :=
  if i.val = j.val then 2
  else if i.val = 0 ∨ j.val = 0 then -1
  else 0

/-- Doubled inverse `2 C_{D_4}^{-1}` of the type `D_4` Cartan matrix. -/
def twoInvCartanD4 (i j : Fin 4) : ℤ :=
  if i.val = 0 ∧ j.val = 0 then 4
  else if i.val = 0 ∨ j.val = 0 then 2
  else if i.val = j.val then 2
  else 1

/-- Single-vertex framing vector `k e_a` on `Fin 4`. -/
def singleFrameD4 (a : Fin 4) (k : ℕ) (i : Fin 4) : ℤ :=
  if i.val = a.val then (k : ℤ) else 0

/-- The 8 weights of the vector representation `V_8` of `so_8` in doubled coordinates `ℤ^4`. -/
def vec8Weight (i : Fin 8) (c : Fin 4) : ℤ :=
  if c.val = i.val / 2 then (if i.val % 2 = 0 then 2 else -2) else 0

/-- The 8 weights of the positive half-spin representation `S_8^+` of `so_8` in doubled
    coordinates `ℤ^4`: `(±1, ±1, ±1, ±1)` with an even number of `-1` entries. -/
def spin8PlusWeight (i : Fin 8) (c : Fin 4) : ℤ :=
  let b0 : ℕ := i.val % 2
  let b1 : ℕ := (i.val / 2) % 2
  let b2 : ℕ := (i.val / 4) % 2
  let b3 : ℕ := (b0 + b1 + b2) % 2
  let bit := if c.val = 0 then b0 else if c.val = 1 then b1 else if c.val = 2 then b2 else b3
  if bit = 0 then 1 else -1

/-- The 8 weights of the negative half-spin representation `S_8^-` of `so_8` in doubled
    coordinates `ℤ^4`: `(±1, ±1, ±1, ±1)` with an odd number of `-1` entries. -/
def spin8MinusWeight (i : Fin 8) (c : Fin 4) : ℤ :=
  let b0 : ℕ := i.val % 2
  let b1 : ℕ := (i.val / 2) % 2
  let b2 : ℕ := (i.val / 4) % 2
  let b3 : ℕ := (b0 + b1 + b2 + 1) % 2
  let bit := if c.val = 0 then b0 else if c.val = 1 then b1 else if c.val = 2 then b2 else b3
  if bit = 0 then 1 else -1

/-- Exact zero-weight multiplicity of the 6-fold tensor product
    `V_8^{⊗ 2} ⊗ (S_8^+)^{⊗ 2} ⊗ (S_8^-)^{⊗ 2}` corresponding to the unique
    24-dimensional zero-weight `D_4` framing `w = (0, 2, 2, 2)`. -/
def tensorZeroWeightMultD4 : ℕ :=
  finSum 8 fun i1 => finSum 8 fun i2 =>
  finSum 8 fun j1 => finSum 8 fun j2 =>
  finSum 8 fun k1 => finSum 8 fun k2 =>
    if (vec8Weight i1 ⟨0, by omega⟩ + vec8Weight i2 ⟨0, by omega⟩ +
        spin8PlusWeight j1 ⟨0, by omega⟩ + spin8PlusWeight j2 ⟨0, by omega⟩ +
        spin8MinusWeight k1 ⟨0, by omega⟩ + spin8MinusWeight k2 ⟨0, by omega⟩ = 0) ∧
       (vec8Weight i1 ⟨1, by omega⟩ + vec8Weight i2 ⟨1, by omega⟩ +
        spin8PlusWeight j1 ⟨1, by omega⟩ + spin8PlusWeight j2 ⟨1, by omega⟩ +
        spin8MinusWeight k1 ⟨1, by omega⟩ + spin8MinusWeight k2 ⟨1, by omega⟩ = 0) ∧
       (vec8Weight i1 ⟨2, by omega⟩ + vec8Weight i2 ⟨2, by omega⟩ +
        spin8PlusWeight j1 ⟨2, by omega⟩ + spin8PlusWeight j2 ⟨2, by omega⟩ +
        spin8MinusWeight k1 ⟨2, by omega⟩ + spin8MinusWeight k2 ⟨2, by omega⟩ = 0) ∧
       (vec8Weight i1 ⟨3, by omega⟩ + vec8Weight i2 ⟨3, by omega⟩ +
        spin8PlusWeight j1 ⟨3, by omega⟩ + spin8PlusWeight j2 ⟨3, by omega⟩ +
        spin8MinusWeight k1 ⟨3, by omega⟩ + spin8MinusWeight k2 ⟨3, by omega⟩ = 0)
    then 1 else 0

/--
Main theorem (MO 127478 — *Flag Varieties via Quiver Varieties*):
1. **Type $A_{n-1}$ realization**:
   - For every $n \ge 2$, the Nakajima datum $v = (1, \dots, n-1)$, $w = (0, \dots, 0, n)$
     satisfies the zero-weight equation $C_{A_{n-1}} v = w$ and has exact Nakajima dimension
     $\dim \mathfrak{M}_{A_{n-1}}(v, w) = n(n - 1) = \dim T^*\mathcal{F}(\mathrm{SL}_n)$.
   - For any commutative ring $K$ and any $A_2$-Nakajima representation $(B_1, B_1^*, j, i)$
     satisfying the moment map equations $\mu_1 = 0, \mu_2 = 0$, the induced endomorphism
     $X = j \circ i \in \mathrm{End}(K^3)$ strictly preserves the flag
     $0 \subset \mathrm{im}(j \circ B_1) \subset \mathrm{im}(j) \subset K^3$, satisfies
     $X^3 = 0$, and both the moment map equations and $X$ are invariant under all gauge
     transformations $(g_1, g_2) \in \mathrm{GL}_1(K) \times \mathrm{GL}_2(K)$; conversely,
     every strictly upper-triangular $3 \times 3$ matrix lifts to a solution of $\mu_1 = 0, \mu_2 = 0$.
   - The $A_2$ tensor-product zero-weight multiplicity equals $6 = |W(A_2)| = \chi(\mathcal{F}(\mathrm{SL}_3))$.
2. **Type $D_4$ Cartan inverse and single-vertex framing obstruction**:
   - $C_{D_4} \cdot (2 C_{D_4}^{-1}) = 2 I_4$.
   - No single-vertex framing $w = k e_a$ of $D_4$ with zero weight $C_{D_4} v = w$ can ever
     have Nakajima dimension $24 = \dim T^*\mathcal{F}(D_4)$: central framing gives $2 k^2 \neq 24$
     and leaf framing gives $k^2 \neq 24$.
3. **Uniqueness of zero-weight 24-dimensional $D_4$ datum**:
   - Across all $v, w : \mathrm{Fin}\, 4 \to \mathbb{N}$ with $C_{D_4} v = w$ and
     $\dim \mathfrak{M}_{D_4}(v, w) = 24$, the unique solution is
     $v = (6, 4, 4, 4)$ and $w = (0, 2, 2, 2)$.
4. **Cohomological / tensor-product obstruction in type $D_4$**:
   - For the unique zero-weight $24$-dimensional $D_4$ framing $w = (0, 2, 2, 2)$, the
     zero-weight multiplicity of $V_8^{\otimes 2} \otimes (S_8^+)^{\otimes 2} \otimes
     (S_8^-)^{\otimes 2}$ is $4960 \neq 192 = |W(D_4)| = \chi(\mathcal{F}(D_4))$.
-/
theorem main :
    -- Part 1a: Type A_{n-1} zero-weight and dimension match for all n ≥ 2
    (∀ n : ℕ, 2 ≤ n →
      (∀ i : Fin (n - 1), finSum (n - 1) (fun j => cartanA (n - 1) i j * dimVecA n j) = frameVecA n i) ∧
      nakajimaDim (cartanA (n - 1)) (dimVecA n) (frameVecA n) = (n : ℤ) * ((n : ℤ) - 1)) ∧
    -- Part 1b: Explicit A_2 Nakajima moment map ↔ T*F(SL_3) over any commutative ring K
    (∀ (K : Type) [CommRing K]
       (B1 : Fin 2 → Fin 1 → K) (B1s : Fin 1 → Fin 2 → K)
       (j : Fin 3 → Fin 2 → K) (i : Fin 2 → Fin 3 → K),
       isNakajimaA2Rep B1 B1s j i →
       let X := springerEndo j i
       -- Strict flag preservation X(F_1) = 0, X(F_2) ⊆ F_1, X(K^3) ⊆ F_2 and nilpotency X^3 = 0
       (∀ u : Fin 1 → K, matVec X (matVec (matMul j B1) u) = (fun _ => 0)) ∧
       (∀ v : Fin 2 → K, matVec X (matVec j v) = matVec (matMul j B1) (matVec B1s v)) ∧
       (∀ w : Fin 3 → K, matVec X w = matVec j (matVec i w)) ∧
       matMul X (matMul X X) = (fun _ _ => 0) ∧
       -- GL_1(K) × GL_2(K) gauge invariance of moment map and Springer map
       (∀ (g1 g1Inv : Fin 1 → Fin 1 → K) (g2 g2Inv : Fin 2 → Fin 2 → K),
         isMatInv g1 g1Inv → isMatInv g2 g2Inv →
         let B1' := matMul (matMul g2 B1) g1Inv
         let B1s' := matMul (matMul g1 B1s) g2Inv
         let j' := matMul j g2Inv
         let i' := matMul g2 i
         isNakajimaA2Rep B1' B1s' j' i' ∧ springerEndo j' i' = X)) ∧
    -- Part 1c: Explicit lift of every strictly upper-triangular 3×3 matrix into M_{A_2}((1,2),(0,3))
    (∀ (K : Type) [CommRing K] (x01 x02 x12 : K),
      ∃ (B1 : Fin 2 → Fin 1 → K) (B1s : Fin 1 → Fin 2 → K)
        (j : Fin 3 → Fin 2 → K) (i : Fin 2 → Fin 3 → K),
        isNakajimaA2Rep B1 B1s j i ∧
        springerEndo j i = strictUpper3 x01 x02 x12) ∧
    -- Part 1d: Type A_2 tensor-product zero-weight multiplicity equals |W(A_2)| = 6
    (tensorZeroWeightMultA2 = 6) ∧
    -- Part 2: Type D_4 Cartan inverse identity and single-vertex framing obstruction
    ((∀ i k : Fin 4, finSum 4 (fun j => cartanD4 i j * twoInvCartanD4 j k) =
        if i.val = k.val then 2 else 0) ∧
     (∀ (a : Fin 4) (k : ℕ) (v : Fin 4 → ℕ),
       (∀ i : Fin 4, finSum 4 (fun j => cartanD4 i j * (v j : ℤ)) = singleFrameD4 a k i) →
       nakajimaDim cartanD4 (fun i => (v i : ℤ)) (singleFrameD4 a k) ≠ 24)) ∧
    -- Part 3: Uniqueness of zero-weight 24-dimensional D_4 Nakajima datum
    (∀ (v w : Fin 4 → ℕ),
      (∀ i : Fin 4, finSum 4 (fun j => cartanD4 i j * (v j : ℤ)) = (w i : ℤ)) →
      nakajimaDim cartanD4 (fun i => (v i : ℤ)) (fun i => (w i : ℤ)) = 24 →
      v ⟨0, by omega⟩ = 6 ∧ v ⟨1, by omega⟩ = 4 ∧ v ⟨2, by omega⟩ = 4 ∧ v ⟨3, by omega⟩ = 4 ∧
      w ⟨0, by omega⟩ = 0 ∧ w ⟨1, by omega⟩ = 2 ∧ w ⟨2, by omega⟩ = 2 ∧ w ⟨3, by omega⟩ = 2) ∧
    -- Part 4: Exact D_4 tensor-product zero-weight multiplicity 4960 ≠ 192 = |W(D_4)|
    (tensorZeroWeightMultD4 = 4960 ∧ tensorZeroWeightMultD4 ≠ 192) := by
  sorry

end OMA.S_mo_127478
