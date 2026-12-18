import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.ZMod.Basic

namespace OMA.S_mo_162710

/-! ### Part 1: Kostant's 1976 Theorem for Type `A_{n-1}` (General `n ≥ 1`) -/

/-- `ζ` is a primitive `n`-th root of unity in a commutative ring `R`. -/
def IsPrimitiveNthRoot {R : Type*} [CommRing R] (n : ℕ) (ζ : R) : Prop :=
  ζ ^ n = 1 ∧ ∀ k : ℕ, 0 < k → k < n → ζ ^ k ≠ 1

/-- The Weyl alternating numerator matrix `(ζ^(j * μ_i))_{i,j ∈ Fin n}` evaluated at the
    regular semisimple Coxeter torus element `diag(1, ζ, …, ζ^{n-1})`. -/
def weylCoxeterMat {R : Type*} [CommRing R] (n : ℕ) (ζ : R) (μ : Fin n → ℕ) :
    Matrix (Fin n) (Fin n) R :=
  fun i j => ζ ^ (j.val * μ i)

/-- The Weyl vector weight `ρ = (n - 1, n - 2, …, 1, 0)`. -/
def rhoWeight (n : ℕ) : Fin n → ℕ :=
  fun i => n - 1 - i.val

/-- The Weyl denominator `Δ_n(ζ) = det(ζ^{j(n - 1 - i)})` at the Coxeter element. -/
def weylCoxeterDenom {R : Type*} [CommRing R] (n : ℕ) (ζ : R) : R :=
  (weylCoxeterMat n ζ (rhoWeight n)).det

/-- The Weyl character value of the representation with shifted weight `μ = λ + ρ`
    evaluated at the Coxeter element `diag(1, ζ, …, ζ^{n-1})`. -/
def weylCoxeterChar {K : Type*} [Field K] (n : ℕ) (ζ : K) (μ : Fin n → ℕ) : K :=
  (weylCoxeterMat n ζ μ).det / weylCoxeterDenom n ζ

/-- The cyclic shift matrix lifting the Coxeter `n`-cycle `(0 1 … n-1)` to `GL_n(R)`. -/
def coxeterShiftMat (R : Type*) [CommRing R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  fun i j => if (i.val + 1) % n = j.val then 1 else 0

/-- The `k`-th discrete Fourier vector `(1, ζ^k, ζ^{2k}, …, ζ^{(n-1)k})`. -/
def fourierVec {R : Type*} [CommRing R] (n : ℕ) (ζ : R) (k : Fin n) : Fin n → R :=
  fun i => ζ ^ (i.val * k.val)

/-! ### Part 2: Regular Unipotent Matrices in `GL_2(F)` and `SL_2(F_3)` -/

/-- Upper-triangular unipotent matrix `[[1, a], [0, 1]]` over a commutative ring `F`. -/
def unip2 {F : Type*} [CommRing F] (a : F) : Matrix (Fin 2) (Fin 2) F :=
  !![1, a; 0, 1]

/-! ### Part 3: Green–Lehrer–Lusztig (1976) on `GL_2(F_2)` and `PGL_2(F_3)` -/

/-- Integer character inner product `∑_{g ∈ G} χ(g) ψ(g⁻¹)` on a finite group `G`. -/
def charInner {G : Type} [Group G] [Fintype G] (χ ψ : G → ℤ) : ℤ :=
  ∑ g : G, χ g * ψ g⁻¹

/-- A class function on a group `G` is constant on conjugacy classes. -/
def IsClassFun (G : Type) [Group G] (χ : G → ℤ) : Prop :=
  ∀ g x : G, χ (g * x * g⁻¹) = χ x

/-- Projective line `P^1(F_2)` action of `M ∈ M_2(F_2)`:
    `0 ↦ [0:1]`, `1 ↦ [1:1]`, `2 ↦ [1:0] = ∞`. -/
def p1ActionF2 (M : Matrix (Fin 2) (Fin 2) (ZMod 2)) (p : Fin 3) : Fin 3 :=
  let v : Fin 2 → ZMod 2 :=
    match p.val with
    | 0 => ![0, 1]
    | 1 => ![1, 1]
    | _ => ![1, 0]
  let w0 := M 0 0 * v 0 + M 0 1 * v 1
  let w1 := M 1 0 * v 0 + M 1 1 * v 1
  if w1 = 0 then 2 else if w0 = 0 then 0 else 1

/-- Projective line `P^1(F_3)` action of `M ∈ M_2(F_3)`:
    `0 ↦ [0:1]`, `1 ↦ [1:1]`, `2 ↦ [2:1]`, `3 ↦ [1:0] = ∞`. -/
def p1ActionF3 (M : Matrix (Fin 2) (Fin 2) (ZMod 3)) (p : Fin 4) : Fin 4 :=
  let v : Fin 2 → ZMod 3 :=
    match p.val with
    | 0 => ![0, 1]
    | 1 => ![1, 1]
    | 2 => ![2, 1]
    | _ => ![1, 0]
  let w0 := M 0 0 * v 0 + M 0 1 * v 1
  let w1 := M 1 0 * v 0 + M 1 1 * v 1
  if w1 = 0 then 3
  else
    let q := w0 * w1
    if q = 0 then 0 else if q = 1 then 1 else 2

/-- Fixed-point count of a permutation in `S_3`. -/
def fixPts3 (σ : Equiv.Perm (Fin 3)) : ℕ :=
  (Finset.univ.filter (fun i : Fin 3 => σ i = i)).card

/-- The 3 irreducible characters of `GL_2(F_2) ≅ S_3`:
    `0 ↦ trivial (deg 1)`, `1 ↦ Steinberg (deg 2)`, `2 ↦ cuspidal/sign (deg 1)`. -/
def irrepGL2F2 (idx : Fin 3) (σ : Equiv.Perm (Fin 3)) : ℤ :=
  match idx.val with
  | 0 => 1
  | 1 => (fixPts3 σ : ℤ) - 1
  | _ => (Equiv.Perm.sign σ : ℤ)

/-- Fixed-point count of a permutation in `S_4`. -/
def fixPts4 (σ : Equiv.Perm (Fin 4)) : ℕ :=
  (Finset.univ.filter (fun i : Fin 4 => σ i = i)).card

/-- Fixed-point count of `σ²` in `S_4`. -/
def fixPtsSq4 (σ : Equiv.Perm (Fin 4)) : ℕ :=
  (Finset.univ.filter (fun i : Fin 4 => (σ * σ) i = i)).card

/-- The 5 irreducible characters of `PGL_2(F_3) ≅ S_4`:
    `0 ↦ trivial (deg 1)`, `1 ↦ Steinberg (deg 3)`, `2 ↦ cuspidal (deg 2)`,
    `3 ↦ Steinberg ⊗ det (deg 3)`, `4 ↦ det (deg 1)`. -/
def irrepPGL2F3 (idx : Fin 5) (σ : Equiv.Perm (Fin 4)) : ℤ :=
  match idx.val with
  | 0 => 1
  | 1 => (fixPts4 σ : ℤ) - 1
  | 2 => if (Equiv.Perm.sign σ : ℤ) = -1 then 0 else if fixPtsSq4 σ = 4 then 2 else -1
  | 3 => (Equiv.Perm.sign σ : ℤ) * ((fixPts4 σ : ℤ) - 1)
  | _ => (Equiv.Perm.sign σ : ℤ)

/-! ### Part 4: Disconnected-Center Counterexample `PSL_2(F_5) ≅ A_5` -/

/-- The alternating group `A_5 ≤ S_5` (`PSL_2(F_5)`). -/
def alt5 : Subgroup (Equiv.Perm (Fin 5)) where
  carrier := {σ | Equiv.Perm.sign σ = 1}
  mul_mem' := by intro a b ha hb; change Equiv.Perm.sign (a * b) = 1; rw [map_mul, ha, hb, one_mul]
  one_mem' := by change Equiv.Perm.sign 1 = 1; exact map_one _
  inv_mem' := by intro a ha; change Equiv.Perm.sign a⁻¹ = 1; rw [map_inv, ha, inv_one]

instance : DecidablePred (· ∈ alt5) := fun σ =>
  inferInstanceAs (Decidable (Equiv.Perm.sign σ = 1))

/-- The 5-cycle `(0 1 2 3 4)` in `S_5`, representing a regular unipotent element of `PSL_2(F_5)`. -/
def cycle5 : Equiv.Perm (Fin 5) where
  toFun := fun i => ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩
  invFun := fun i => ⟨(i.val + 4) % 5, Nat.mod_lt _ (by decide)⟩
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-! ### Main Theorem -/

/-- Main theorem for MathOverflow 162710 (Kostant 1976 vs. Green–Lehrer–Lusztig 1976):
1. **Kostant's 1976 Theorem for Type `A_{n-1}` (all `n ≥ 1`)**:
   At a primitive `n`-th root of unity `ζ` in any field `K`, the Weyl denominator `Δ_n(ζ)` is
   nonzero; for every shifted weight `μ : Fin n → ℕ`, the Weyl character value `χ_μ(c)` at the
   Coxeter element vanishes if `μ mod n` is not injective and equals `sgn(π) ∈ {1, -1}` if
   `μ mod n` is injective (hence always lies in `{0, 1, -1}`); moreover, the cyclic shift lift
   `coxeterShiftMat` has eigenvalues `1, ζ, …, ζ^{n-1}` with explicit Fourier eigenvectors.
2. **Regular unipotent conjugacy & connected-center necessity**:
   Over every field `F`, all nontrivial upper-triangular unipotent matrices `unip2 a` (`a ≠ 0`)
   are conjugate to `unip2 1` in `GL_2(F)`, whereas over `F_3`, `unip2 1` and `unip2 2` are not
   conjugate in `SL_2(F_3)`.
3. **Green–Lehrer–Lusztig (1976) on `GL_2(F_2)` and `PGL_2(F_3)`**:
   The projective-line actions `p1ActionF2` and `p1ActionF3` induce `GL_2(F_2) ≅ S_3` and
   `PGL_2(F_3) ≅ S_4` (kernel `{±I_2}`); every irreducible character of `GL_2(F_2)` (3 irreps,
   full orthogonality, `∑ d_i² = 6`) and `PGL_2(F_3)` (5 irreps, full orthogonality,
   `∑ d_i² = 24`) takes value in `{0, 1, -1}` at the image of the regular unipotent `unip2 1`.
4. **Type `A_1` Kostant parity law & disconnected-center failure on `PSL_2(F_5) ≅ A_5`**:
   In any field `K` with `char K ≠ 2`, Kostant's Coxeter character for `SL_2` on highest weight
   `d` equals `1` for even `d` and `0` for odd `d`; meanwhile in `A_5 ≅ PSL_2(F_5)`, the regular
   unipotent 5-cycles `cycle5` and `cycle5²` are not conjugate, and no integer-valued class
   function of degree `3` can have character norm `60` (ruling out `{0, 1, -1}` values). -/
theorem main :
    -- Part 1a: Nonvanishing of the Weyl denominator at the Coxeter element
    (∀ (n : ℕ) (K : Type) [Field K] (ζ : K),
      1 ≤ n → IsPrimitiveNthRoot n ζ → weylCoxeterDenom n ζ ≠ 0) ∧
    -- Part 1b: Kostant's 1976 Theorem for Type A_{n-1} (exact sign formula & {0, 1, -1} dichotomy)
    (∀ (n : ℕ) (K : Type) [Field K] (ζ : K) (μ : Fin n → ℕ),
      1 ≤ n → IsPrimitiveNthRoot n ζ →
      (¬ Function.Injective (fun i => μ i % n) → weylCoxeterChar n ζ μ = 0) ∧
      (Function.Injective (fun i => μ i % n) →
        ∃ π : Equiv.Perm (Fin n),
          (∀ i : Fin n, rhoWeight n (π i) = μ i % n) ∧
          weylCoxeterChar n ζ μ = ((Equiv.Perm.sign π : ℤ) : K)) ∧
      (weylCoxeterChar n ζ μ = 0 ∨ weylCoxeterChar n ζ μ = 1 ∨ weylCoxeterChar n ζ μ = -1)) ∧
    -- Part 1c: Cyclic shift Coxeter lift eigenvalues
    (∀ (n : ℕ) (R : Type) [CommRing R] (ζ : R) (k : Fin n),
      1 ≤ n → ζ ^ n = 1 →
      (coxeterShiftMat R n).mulVec (fourierVec n ζ k) = (ζ ^ k.val) • (fourierVec n ζ k)) ∧
    -- Part 2a: Single regular unipotent conjugacy class in GL_2(F) for all fields F
    (∀ (F : Type) [Field F] (a : F), a ≠ 0 →
      ∃ g g_inv : Matrix (Fin 2) (Fin 2) F,
        g * g_inv = 1 ∧ g_inv * g = 1 ∧ g * unip2 (1 : F) * g_inv = unip2 a) ∧
    -- Part 2b: Regular unipotent conjugacy splits in SL_2(F_3)
    (¬ ∃ g : Matrix (Fin 2) (Fin 2) (ZMod 3),
        g.det = 1 ∧ g * unip2 (1 : ZMod 3) = unip2 (2 : ZMod 3) * g) ∧
    -- Part 3a: GL_2(F_2) ≅ S_3 projective action & GLL {0, 1, -1} theorem
    ((∀ A B : Matrix (Fin 2) (Fin 2) (ZMod 2), A.det ≠ 0 → B.det ≠ 0 →
        ∀ p : Fin 3, p1ActionF2 (A * B) p = p1ActionF2 A (p1ActionF2 B p)) ∧
      (∀ σ : Equiv.Perm (Fin 3),
        ∃! A : Matrix (Fin 2) (Fin 2) (ZMod 2), A.det ≠ 0 ∧ ∀ p : Fin 3, p1ActionF2 A p = σ p) ∧
      (∀ i j : Fin 3, charInner (irrepGL2F2 i) (irrepGL2F2 j) = if i = j then 6 else 0) ∧
      (∑ i : Fin 3, (irrepGL2F2 i 1) ^ 2 = 6) ∧
      (∀ σ : Equiv.Perm (Fin 3), (∀ p : Fin 3, σ p = p1ActionF2 (unip2 (1 : ZMod 2)) p) →
        ∀ i : Fin 3, irrepGL2F2 i σ = 0 ∨ irrepGL2F2 i σ = 1 ∨ irrepGL2F2 i σ = -1)) ∧
    -- Part 3b: PGL_2(F_3) ≅ S_4 projective action & GLL {0, 1, -1} theorem
    ((∀ A B : Matrix (Fin 2) (Fin 2) (ZMod 3), A.det ≠ 0 → B.det ≠ 0 →
        ∀ p : Fin 4, p1ActionF3 (A * B) p = p1ActionF3 A (p1ActionF3 B p)) ∧
      (∀ A : Matrix (Fin 2) (Fin 2) (ZMod 3), A.det ≠ 0 →
        ((∀ p : Fin 4, p1ActionF3 A p = p) ↔ A = 1 ∨ A = -1)) ∧
      (∀ σ : Equiv.Perm (Fin 4),
        ∃ A : Matrix (Fin 2) (Fin 2) (ZMod 3), A.det ≠ 0 ∧ ∀ p : Fin 4, p1ActionF3 A p = σ p) ∧
      (∀ i j : Fin 5, charInner (irrepPGL2F3 i) (irrepPGL2F3 j) = if i = j then 24 else 0) ∧
      (∑ i : Fin 5, (irrepPGL2F3 i 1) ^ 2 = 24) ∧
      (∀ σ : Equiv.Perm (Fin 4), (∀ p : Fin 4, σ p = p1ActionF3 (unip2 (1 : ZMod 3)) p) →
        ∀ i : Fin 5, irrepPGL2F3 i σ = 0 ∨ irrepPGL2F3 i σ = 1 ∨ irrepPGL2F3 i σ = -1)) ∧
    -- Part 4a: Exact Type A_1 Kostant parity law (char K ≠ 2)
    (∀ (K : Type) [Field K], (-1 : K) ≠ 1 → ∀ d : ℕ,
      weylCoxeterChar 2 (-1 : K) (fun i => if i.val = 0 then d + 1 else 0) =
        if d % 2 = 0 then 1 else 0) ∧
    -- Part 4b: PSL_2(F_5) ≅ A_5 disconnected-center failure
    ((cycle5 ∈ alt5 ∧ cycle5 * cycle5 ∈ alt5) ∧
      (¬ ∃ g : Equiv.Perm (Fin 5), g ∈ alt5 ∧ g * cycle5 * g⁻¹ = cycle5 * cycle5) ∧
      (¬ ∃ χ : alt5 → ℤ, IsClassFun alt5 χ ∧ χ 1 = 3 ∧ charInner χ χ = 60)) := by
  sorry

end OMA.S_mo_162710
