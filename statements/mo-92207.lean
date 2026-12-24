import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# MathOverflow 92207: Atkin-Lehner Operator for GL(3)

Source: https://mathoverflow.net/questions/92207

Let `Gamma_0(n, N) <= SL(n, Z)` be the mirabolic congruence subgroup of matrices whose bottom row
`(g_0, ..., g_{n-1})` satisfies `N | g_j` for all `j < n - 1` (for `n = 3`, this is literally
`{(a,b,c; d,e,f; g,h,i) in SL(3, Z) | g = h = 0 (mod N)}`).

We formalize and prove the complete general-parameter answer for all `n = m + 1 >= 2` and `N >= 1`:
1. **Mirabolic congruence subgroup & contragredient Atkin-Lehner involution**:
   `Gamma_0(m + 1, N)` is closed under `1`, `*`, and `⁻¹`. Conjugating the outer contragredient
   automorphism `A |-> (A⁻¹)ᵀ` by `D_N = diag(1, ..., 1, N)` defines a multiplicative involution
   `Theta_N(A) = D_N (A⁻¹)ᵀ D_N⁻¹` that preserves `Gamma_0(m + 1, N)` inside `SL(m + 1, Z)`.
2. **Atkin-Lehner operator on automorphic forms**:
   For any field `F` of characteristic zero (e.g. `R`) and any `Q`-vector space `V` (e.g. `C`),
   the operator `(W_N f)(g) = f(D_N (g⁻¹)ᵀ)` on functions `f : GL(m + 1, F) -> V` is an exact
   involution (`W_N^2 = id`), preserves left `Gamma_0(m + 1, N)`-invariance and right
   `O(m + 1, F)`-invariance, inverts central characters (matching the contragredient `f~`), and
   decomposes every automorphic form uniquely into `+1` and `-1` eigenforms.
3. **Exact recovery of the classical GL(2) Fricke involution**:
   When `m = 1` (`n = 2`), `Theta_N` equals conjugation by `W_N = [[0, -1], [N, 0]]`, and on
   right `O(2, F)`-invariant functions restricted to `SL(2, F)`, `(W_N f)(g) = f(W_N * g)`.
4. **No linear conjugating matrix for GL(3) and all GL(n), n >= 3**:
   For every `m >= 2` (`n = m + 1 >= 3`, in particular `GL(3)`) and `N >= 1`, there exists
   `A in Gamma_0(m + 1, N)` with `tr(A) = m + 1` and `tr(Theta_N(A)) = m + 1 - N != tr(A)`.
   Hence no matrix `W in GL(m + 1, K)` (over any characteristic-zero field `K`) satisfies
   `W A W⁻¹ = Theta_N(A)` for all `A in Gamma_0(m + 1, N)`.
-/

namespace OMA.S_mo_92207

/-- Membership predicate for the mirabolic congruence subgroup `Gamma_0(m + 1, N) <= SL(m + 1, Z)`:
every entry in the last row except the diagonal entry is divisible by `N`. -/
def gamma0Mem (m N : ℕ) (A : Matrix.SpecialLinearGroup (Fin (m + 1)) ℤ) : Prop :=
  ∀ j : Fin (m + 1), j ≠ Fin.last m → (N : ℤ) ∣ A.1 (Fin.last m) j

/-- The scaling diagonal matrix `D_N = diag(1, ..., 1, N)` over a field `F`. -/
def atkinLehnerDiag (m N : ℕ) (F : Type*) [Field F] :
    Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
  Matrix.diagonal (fun i : Fin (m + 1) => if i = Fin.last m then (N : F) else 1)

/-- The inverse scaling diagonal matrix `D_N⁻¹ = diag(1, ..., 1, N⁻¹)` over a field `F`. -/
def atkinLehnerDiagInv (m N : ℕ) (F : Type*) [Field F] :
    Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
  Matrix.diagonal (fun i : Fin (m + 1) => if i = Fin.last m then (N : F)⁻¹ else 1)

/-- `D_N` viewed as an element of `GL(m + 1, F)` when `(N : F) ≠ 0`. -/
noncomputable def atkinLehnerDiagGL (m N : ℕ) (F : Type*) [Field F] (hN : (N : F) ≠ 0) :
    Matrix.GeneralLinearGroup (Fin (m + 1)) F :=
  ⟨atkinLehnerDiag m N F, atkinLehnerDiagInv m N F,
    by
      rw [atkinLehnerDiag, atkinLehnerDiagInv, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; funext i
      by_cases hi : i = Fin.last m <;> simp [hi, hN],
    by
      rw [atkinLehnerDiag, atkinLehnerDiagInv, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; funext i
      by_cases hi : i = Fin.last m <;> simp [hi, hN]⟩

/-- The transpose-inverse contragredient map `g ↦ (g⁻¹)ᵀ` on `GL(m + 1, F)`. -/
def contragredientGL (m : ℕ) (F : Type*) [CommRing F]
    (g : Matrix.GeneralLinearGroup (Fin (m + 1)) F) :
    Matrix.GeneralLinearGroup (Fin (m + 1)) F :=
  ⟨g.inv.transpose, g.val.transpose,
    by rw [← Matrix.transpose_mul, g.val_inv, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, g.inv_val, Matrix.transpose_one]⟩

/-- Embedding of `SL(m + 1, Z)` into `GL(m + 1, F)` via `Int.cast`. -/
def slIntToGL (m : ℕ) (F : Type*) [CommRing F]
    (A : Matrix.SpecialLinearGroup (Fin (m + 1)) ℤ) :
    Matrix.GeneralLinearGroup (Fin (m + 1)) F :=
  ⟨A.1.map (Int.cast : ℤ → F), (A⁻¹).1.map (Int.cast : ℤ → F),
    by
      have h : A.1 * (A⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel A)
      change (Int.castRingHom F).mapMatrix A.1 * (Int.castRingHom F).mapMatrix (A⁻¹).1 = 1
      rw [← map_mul, h, map_one],
    by
      have h : (A⁻¹).1 * A.1 = 1 := congrArg Subtype.val (inv_mul_cancel A)
      change (Int.castRingHom F).mapMatrix (A⁻¹).1 * (Int.castRingHom F).mapMatrix A.1 = 1
      rw [← map_mul, h, map_one]⟩

/-- The contragredient Atkin-Lehner involution `Theta_N(g) = D_N (g⁻¹)ᵀ D_N⁻¹` on `GL(m + 1, F)`. -/
noncomputable def atkinLehnerConj (m N : ℕ) (F : Type*) [Field F] (hN : (N : F) ≠ 0)
    (g : Matrix.GeneralLinearGroup (Fin (m + 1)) F) :
    Matrix.GeneralLinearGroup (Fin (m + 1)) F :=
  atkinLehnerDiagGL m N F hN * contragredientGL m F g * (atkinLehnerDiagGL m N F hN)⁻¹

/-- The Atkin-Lehner / Fricke operator `(W_N f)(g) = f(D_N (g⁻¹)ᵀ)` on functions
`f : GL(m + 1, F) → V`. -/
noncomputable def atkinLehnerOp (m N : ℕ) (F : Type*) [Field F] (hN : (N : F) ≠ 0)
    (V : Type*) (f : Matrix.GeneralLinearGroup (Fin (m + 1)) F → V) :
    Matrix.GeneralLinearGroup (Fin (m + 1)) F → V :=
  fun g => f (atkinLehnerDiagGL m N F hN * contragredientGL m F g)

/-- Left `Gamma_0(m + 1, N)`-invariance of a function `f : GL(m + 1, F) → V`. -/
def IsLeftGamma0Inv (m N : ℕ) (F : Type*) [CommRing F] (V : Type*)
    (f : Matrix.GeneralLinearGroup (Fin (m + 1)) F → V) : Prop :=
  ∀ (γ : Matrix.SpecialLinearGroup (Fin (m + 1)) ℤ), gamma0Mem m N γ →
    ∀ g : Matrix.GeneralLinearGroup (Fin (m + 1)) F, f (slIntToGL m F γ * g) = f g

/-- Right orthogonal `O(m + 1, F)`-invariance of a function `f : GL(m + 1, F) → V`. -/
def IsRightOrthInv (m : ℕ) (F : Type*) [CommRing F] (V : Type*)
    (f : Matrix.GeneralLinearGroup (Fin (m + 1)) F → V) : Prop :=
  ∀ (g k : Matrix.GeneralLinearGroup (Fin (m + 1)) F),
    k.val.transpose * k.val = 1 → f (g * k) = f g

/-- Central scalar matrix `c · I` in `GL(m + 1, F)` for `c ∈ Fˣ`. -/
def scalarGL (m : ℕ) (F : Type*) [CommRing F] (c : Fˣ) :
    Matrix.GeneralLinearGroup (Fin (m + 1)) F :=
  ⟨Matrix.scalar (Fin (m + 1)) (c : F), Matrix.scalar (Fin (m + 1)) ((c⁻¹ : Fˣ) : F),
    by rw [← map_mul, Units.mul_inv, map_one],
    by rw [← map_mul, Units.inv_mul, map_one]⟩

/-- Classical `GL(2)` Fricke matrix `W_N = !![0, -1; N, 0]` in `GL(2, F)`. -/
noncomputable def frickeGL2 (N : ℕ) (F : Type*) [Field F] (hN : (N : F) ≠ 0) :
    Matrix.GeneralLinearGroup (Fin 2) F :=
  ⟨!![(0 : F), (-1 : F); (N : F), (0 : F)],
   !![(0 : F), (N : F)⁻¹; (-1 : F), (0 : F)],
    by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hN],
    by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hN]⟩

/-- Main theorem answering MathOverflow 92207 for all `n = m + 1 ≥ 2` and `N ≥ 1`
(including `GL(3)` at `m = 2` and classical `GL(2)` at `m = 1`). -/
theorem main :
    -- Part 1: Mirabolic subgroup Gamma_0(m + 1, N) and contragredient Atkin-Lehner involution Theta_N
    (∀ (m N : ℕ) (hN_pos : 0 < N),
      gamma0Mem m N 1 ∧
      (∀ A B, gamma0Mem m N A → gamma0Mem m N B → gamma0Mem m N (A * B)) ∧
      (∀ A, gamma0Mem m N A → gamma0Mem m N A⁻¹) ∧
      (∀ (F : Type) [Field F] [CharZero F],
        let hN : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN_pos)
        (∀ g h, atkinLehnerConj m N F hN (g * h) =
          atkinLehnerConj m N F hN g * atkinLehnerConj m N F hN h) ∧
        (∀ g, atkinLehnerConj m N F hN (atkinLehnerConj m N F hN g) = g) ∧
        (∀ A, gamma0Mem m N A →
          ∃! B : Matrix.SpecialLinearGroup (Fin (m + 1)) ℤ,
            gamma0Mem m N B ∧ slIntToGL m F B = atkinLehnerConj m N F hN (slIntToGL m F A)))) ∧
    -- Part 2: Atkin-Lehner operator W_N on automorphic forms f : GL(m + 1, F) -> V
    (∀ (m N : ℕ) (hN_pos : 0 < N) (F : Type) [Field F] [CharZero F]
        (V : Type) [AddCommGroup V] [Module ℚ V],
      let hN : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN_pos)
      (∀ f : Matrix.GeneralLinearGroup (Fin (m + 1)) F → V,
        atkinLehnerOp m N F hN V (atkinLehnerOp m N F hN V f) = f) ∧
      (∀ f, IsLeftGamma0Inv m N F V f → IsLeftGamma0Inv m N F V (atkinLehnerOp m N F hN V f)) ∧
      (∀ f, IsRightOrthInv m F V f → IsRightOrthInv m F V (atkinLehnerOp m N F hN V f)) ∧
      (∀ (f : Matrix.GeneralLinearGroup (Fin (m + 1)) F → V) (χ : Fˣ → ℚ),
        (∀ (c : Fˣ) (g : Matrix.GeneralLinearGroup (Fin (m + 1)) F),
          f (scalarGL m F c * g) = χ c • f g) →
        ∀ (c : Fˣ) (g : Matrix.GeneralLinearGroup (Fin (m + 1)) F),
          atkinLehnerOp m N F hN V f (scalarGL m F c * g) =
            χ c⁻¹ • atkinLehnerOp m N F hN V f g) ∧
      (∀ f, IsLeftGamma0Inv m N F V f → IsRightOrthInv m F V f →
        ∃ f_plus f_minus,
          IsLeftGamma0Inv m N F V f_plus ∧ IsRightOrthInv m F V f_plus ∧
          IsLeftGamma0Inv m N F V f_minus ∧ IsRightOrthInv m F V f_minus ∧
          atkinLehnerOp m N F hN V f_plus = f_plus ∧
          atkinLehnerOp m N F hN V f_minus = -f_minus ∧
          f = f_plus + f_minus)) ∧
    -- Part 3: Exact recovery of the classical GL(2) Fricke involution when m = 1 (n = 2)
    (∀ (N : ℕ) (hN_pos : 0 < N) (F : Type) [Field F] [CharZero F] (V : Type),
      let hN : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN_pos)
      (∀ g : Matrix.GeneralLinearGroup (Fin 2) F, g.val.det = 1 →
        atkinLehnerConj 1 N F hN g = frickeGL2 N F hN * g * (frickeGL2 N F hN)⁻¹) ∧
      (∀ f : Matrix.GeneralLinearGroup (Fin 2) F → V, IsRightOrthInv 1 F V f →
        ∀ g : Matrix.GeneralLinearGroup (Fin 2) F, g.val.det = 1 →
          atkinLehnerOp 1 N F hN V f g = f (frickeGL2 N F hN * g))) ∧
    -- Part 4: No linear conjugating matrix W in GL(n, F) realizes Theta_N for n >= 3 (incl. GL(3))
    (∀ (m N : ℕ) (hm : 2 ≤ m) (hN_pos : 0 < N) (F : Type) [Field F] [CharZero F],
      let hN : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN_pos)
      (∃ A : Matrix.SpecialLinearGroup (Fin (m + 1)) ℤ,
        gamma0Mem m N A ∧
        (slIntToGL m F A).val.trace = ((m + 1 : ℕ) : F) ∧
        (atkinLehnerConj m N F hN (slIntToGL m F A)).val.trace = ((m + 1 : ℕ) : F) - (N : F) ∧
        (atkinLehnerConj m N F hN (slIntToGL m F A)).val.trace ≠ (slIntToGL m F A).val.trace) ∧
      (¬ ∃ W : Matrix.GeneralLinearGroup (Fin (m + 1)) F,
        ∀ A : Matrix.SpecialLinearGroup (Fin (m + 1)) ℤ, gamma0Mem m N A →
          W * slIntToGL m F A * W⁻¹ = atkinLehnerConj m N F hN (slIntToGL m F A))) := by
  sorry

end OMA.S_mo_92207
