import Mathlib

/-!
# Preimage of the Slodowy Slice in T*(G/P) (S3-Varieties)

Source: https://mathoverflow.net/q/51613
- Question body: identifies T*(G/P) with pairs `(gP, x)` in `G/P × g` such that `x` is
  orthogonal to `Ad_g(p)` with respect to the Killing form, defines the Slodowy slice
  `S = e + ker(ad f)` for an `sl_2`-triple `(h, e, f)`, and considers the preimage
  `p_2⁻¹(S)` of `S` under the second projection `p_2 : T*(G/P) -> g`.
- Question comments (both `[2]` and `[0]`): note that for the zero nilpotent `e = 0`,
  taking `e = h = f = 0` satisfies the Chevalley relations of `sl_2` (even though
  `h = 0` is excluded from strict `sl_2`-triples) and remark on arbitrary characteristic.

What is formalized:
1. For any `n ≥ 1`, any monotone block map `blk : Fin n -> Fin m` (defining a standard
   parabolic subalgebra `p` of `sl_n(K)`), and any field `K` with `(n : K) ≠ 0`:
   - `p` is a Lie subalgebra and its nilradical `n_p` is a Lie ideal of `p`.
   - The trace-form orthogonal complement of `p` inside `sl_n(K)` is exactly `n_p`.
   - Trace-form orthogonality is `Ad_g`-invariant and well-defined on cosets `gP` for any
     `g ∈ GL_n(K)` and `h ∈ GL_n(K)` normalizing `p`.
2. Zero nilpotent and characteristic-2 remarks:
   - In any Lie algebra `L` over any commutative ring `R`, `(0, 0, 0)` satisfies the
     Chevalley relations `⁅h, e⁆ = 2 • e`, `⁅h, f⁆ = -(2 • f)`, `⁅e, f⁆ = h`, fails
     Mathlib's `IsSl2Triple` (since `h = 0`), and has Slodowy slice `S = L`.
   - For `sl_2(K)` over any field `K`, the Killing form `tr(ad X ∘ ad Y)` equals
     `4 * tr(X * Y)`. Hence for `char K ≠ 2` Killing orthogonality agrees with trace
     orthogonality, while for `char K = 2` the Killing form vanishes identically.
3. Slodowy slice transversality and concrete `sl_2` fiber:
   - For any finite-dimensional representation of an `sl_2`-triple `(h, e, f)` over an
     algebraically closed field `K` of characteristic `0`, `im(e)` and `ker(f)` are
     complementary subspaces (`IsCompl (range e) (ker f)`).
   - In particular, for any `sl_2`-triple `(h, e, f)` in `sl_n(K)`, `sl_n(K)` decomposes
     as `im(ad e) ⊕ ker(ad f)`.
   - For `sl_2(K)` (`char K ≠ 2`) with the regular nilpotent `e = E_{01}`, the preimage
     `p_2⁻¹(e + ker(ad f))` in `T*(P^1)` consists of the unique point `(span {e_0}, e)`.

What is NOT formalized:
- The symplectic-variety / smoothness / symplectic-reduction structure of `p_2⁻¹(S)`
  and the naming question itself (S3-varieties, from the answer).
- The Jacobson-Morozov existence theorem for completing a nilpotent element to an
  `sl_2`-triple.

Conventions:
- `sl_n(K)` is realized as `LinearMap.ker (Matrix.traceLinearMap (Fin n) K K)`.
- `Ad_g(X)` is `g.val * X * g.inv.val` for `g : GL (Fin n) K`.
- `p_2⁻¹(S)` for `G = GL_2(K)`, `P = B` is modeled via 1-dimensional subspaces
  `L ≤ Fin 2 -> K` with `X(V) ⊆ L` and `X(L) = 0`.

Credit: @yhay81
-/

namespace OMA.S_mo_51613

/-- The traceless matrices `sl_n(K)`. -/
def isSLn {n : ℕ} {K : Type*} [Field K] (X : Matrix (Fin n) (Fin n) K) : Prop :=
  X.trace = 0

/-- Standard parabolic subalgebra determined by block indices `blk : Fin n -> Fin m`. -/
def isParabolic {n m : ℕ} {K : Type*} [Field K] (blk : Fin n → Fin m)
    (X : Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ i j : Fin n, blk j < blk i → X i j = 0

/-- Nilradical of the standard parabolic determined by `blk`. -/
def isNilradical {n m : ℕ} {K : Type*} [Field K] (blk : Fin n → Fin m)
    (X : Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ i j : Fin n, blk j ≤ blk i → X i j = 0

/-- Adjoint action of `GL_n(K)` on `n × n` matrices. -/
def adGL {n : ℕ} {K : Type*} [Field K] (g : Matrix.GeneralLinearGroup (Fin n) K)
    (X : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  g.val * X * g.inv

/-- The `K`-submodule `sl_n(K)`. -/
def slSub (n : ℕ) (K : Type*) [Field K] : Submodule K (Matrix (Fin n) (Fin n) K) :=
  LinearMap.ker (Matrix.traceLinearMap (Fin n) K K)

/-- Adjoint endomorphism `X ↦ [A, X]` on `sl_n(K)` for `A ∈ sl_n(K)`. -/
def adSLn {n : ℕ} {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K) :
    slSub n K →ₗ[K] slSub n K where
  toFun X :=
    ⟨A * X.1 - X.1 * A, by
      show Matrix.trace (A * X.1 - X.1 * A) = 0
      rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]⟩
  map_add' X Y := by
    apply Subtype.ext
    show A * (X.1 + Y.1) - (X.1 + Y.1) * A = (A * X.1 - X.1 * A) + (A * Y.1 - Y.1 * A)
    simp only [mul_add, add_mul]
    abel
  map_smul' c X := by
    apply Subtype.ext
    show A * (c • X.1) - (c • X.1) * A = c • (A * X.1 - X.1 * A)
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

/-- Killing form `tr(ad X ∘ ad Y)` on `sl_2(K)`. -/
noncomputable def killingSL2 (K : Type*) [Field K] (X Y : slSub 2 K) : K :=
  LinearMap.trace K (slSub 2 K) ((adSLn X.1).comp (adSLn Y.1))

/-- Regular nilpotent element `e = E_{01}` in `sl_2(K)`. -/
def regE2 (K : Type*) [Field K] : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0

/-- Lower-triangular element `f = E_{10}` in `sl_2(K)`. -/
def regF2 (K : Type*) [Field K] : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0

theorem main :
    (∀ (n m : ℕ) (K : Type) [Field K] (blk : Fin n → Fin m),
      (n : K) ≠ 0 →
      (∀ X Y : Matrix (Fin n) (Fin n) K,
        isParabolic blk X → isParabolic blk Y → isParabolic blk (X * Y - Y * X)) ∧
      (∀ X Y : Matrix (Fin n) (Fin n) K,
        isParabolic blk X → isNilradical blk Y → isNilradical blk (X * Y - Y * X)) ∧
      (∀ X : Matrix (Fin n) (Fin n) K, isSLn X →
        ((∀ Y : Matrix (Fin n) (Fin n) K, isSLn Y → isParabolic blk Y →
            Matrix.trace (X * Y) = 0) ↔ isNilradical blk X)) ∧
      (∀ (g : Matrix.GeneralLinearGroup (Fin n) K) (x : Matrix (Fin n) (Fin n) K),
        isSLn x →
        ((∀ Y : Matrix (Fin n) (Fin n) K, isSLn Y → isParabolic blk Y →
            Matrix.trace (x * adGL g Y) = 0) ↔
         ∃ y : Matrix (Fin n) (Fin n) K, isSLn y ∧ isNilradical blk y ∧ x = adGL g y)) ∧
      (∀ (g h : Matrix.GeneralLinearGroup (Fin n) K) (x : Matrix (Fin n) (Fin n) K),
        (∀ Y : Matrix (Fin n) (Fin n) K, isParabolic blk (adGL h Y) ↔ isParabolic blk Y) →
        ((∀ Y : Matrix (Fin n) (Fin n) K, isSLn Y → isParabolic blk Y →
            Matrix.trace (x * adGL (g * h) Y) = 0) ↔
         (∀ Y : Matrix (Fin n) (Fin n) K, isSLn Y → isParabolic blk Y →
            Matrix.trace (x * adGL g Y) = 0)))) ∧
    (∀ (R L : Type) [CommRing R] [LieRing L] [LieAlgebra R L],
      ⁅(0 : L), (0 : L)⁆ = (2 : R) • (0 : L) ∧
      ⁅(0 : L), (0 : L)⁆ = -((2 : R) • (0 : L)) ∧
      ⁅(0 : L), (0 : L)⁆ = (0 : L) ∧
      ¬ IsSl2Triple (0 : L) (0 : L) (0 : L) ∧
      { x : L | ⁅(0 : L), x - 0⁆ = 0 } = Set.univ) ∧
    (∀ (K : Type) [Field K],
      (∀ X Y : slSub 2 K, killingSL2 K X Y = 4 * Matrix.trace (X.1 * Y.1)) ∧
      ((2 : K) ≠ 0 → ∀ X Y : slSub 2 K,
        killingSL2 K X Y = 0 ↔ Matrix.trace (X.1 * Y.1) = 0) ∧
      ((2 : K) = 0 → ∀ X Y : slSub 2 K, killingSL2 K X Y = 0)) ∧
    (∀ (K V : Type) [Field K] [CharZero K] [IsAlgClosed K]
      [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (h e f : Module.End K V),
      e * f - f * e = h →
      h * e - e * h = (2 : K) • e →
      h * f - f * h = -((2 : K) • f) →
      IsCompl (LinearMap.range e) (LinearMap.ker f)) ∧
    (∀ (n : ℕ) (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
      (h e f : Matrix (Fin n) (Fin n) K),
      e * f - f * e = h →
      h * e - e * h = (2 : K) • e →
      h * f - f * h = -((2 : K) • f) →
      IsCompl (LinearMap.range (adSLn e)) (LinearMap.ker (adSLn f))) ∧
    (∀ (K : Type) [Field K], (2 : K) ≠ 0 →
      ∀ (L : Submodule K (Fin 2 → K)) (X : Matrix (Fin 2) (Fin 2) K),
        (Module.finrank K L = 1 ∧
         isSLn X ∧
         (∀ v : Fin 2 → K, Matrix.mulVec X v ∈ L) ∧
         (∀ v ∈ L, Matrix.mulVec X v = 0) ∧
         (regF2 K * (X - regE2 K) - (X - regE2 K) * regF2 K = 0)) ↔
        (L = Submodule.span K ({![(1 : K), 0]} : Set (Fin 2 → K)) ∧ X = regE2 K)) := by
  sorry

end OMA.S_mo_51613
