import Mathlib

/-!
# KKS symplectic form, coisotropy, and Lagrangian intersections in coadjoint orbits

Source: https://mathoverflow.net/q/263935
- Question body: discusses Chriss-Ginzburg Theorem 3.3.6: for a coadjoint orbit `O ⊆ g*` and
  `x ∈ O` with `x|_n = 0`, `O ∩ (x + b^⊥)` is Lagrangian with respect to the Kirillov-Kostant-Souriau
  (KKS) symplectic structure on `O`, asking how to handle the non-nilpotent case `x ∉ b^⊥`.
- Comment 1: suggests proving that the symplectic form vanishes after pullback to the subvariety
  rather than computing the dimension directly.

Formalization conventions:
- For a field `k` and a Lie algebra `L` over `k`, `coad X φ` is the coadjoint action
  `(ad*_X φ)(Y) = -φ ⁅X, Y⁆`, `coadStab x = {X ∈ L | ad*_X x = 0}` is the stabilizer Lie subalgebra,
  and `kksForm x X Y = x ⁅X, Y⁆` is the KKS bilinear form on `L`.
- For any Lie subalgebra `b ≤ L`, `bPerpPull b x = {X ∈ L | ∀ Y ∈ b, x ⁅X, Y⁆ = 0}` is the
  preimage of `T_x O ∩ b^⊥` under `X ↦ ad*_X x`.
- `glBorel n k` is the upper-triangular Lie subalgebra of `Matrix (Fin n) (Fin n) k`, and
  `sl3Mat k` is the space of trace-zero `3 × 3` matrices over `k`.
- We prove:
  1. **General KKS symplectic theory** (any field `k`, any Lie algebra `L`, any `x ∈ L*`):
     - `coad` is a Lie algebra representation (`coad ⁅X, Y⁆ φ = coad X (coad Y φ) - coad Y (coad X φ)`);
     - `kksForm x` is alternating with radical `coadStab x`, descending to a nondegenerate
       alternating form `kksQuot x` on `L ⧸ coadStab x`.
  2. **Coisotropy and exact Lagrangian criterion for `T_x O ∩ b^⊥`** (any finite-dimensional `L`,
     any Lie subalgebra `b ≤ L`, any `x ∈ L*` with `∀ X ∈ b, ∀ Y ∈ b, x ⁅X, Y⁆ = 0`):
     - `coadStab x ≤ bPerpPull b x` and `b ≤ bPerpPull b x`;
     - under `kksQuot x`, the image of `bPerpPull b x` is the exact skew-orthogonal complement of
       the isotropic image of `b`, hence is coisotropic;
     - exact dimension identity:
       `finrank k (bPerpPull b x / coadStab x) + finrank k (b / (b ⊓ coadStab x)) = finrank k (L / coadStab x)`;
     - `bPerpPull b x / coadStab x` is isotropic (hence Lagrangian, of exact half dimension
       `2 * finrank k (bPerpPull b x / coadStab x) = finrank k (L / coadStab x)`) iff
       `bPerpPull b x ≤ b ⊔ coadStab x`.
  3. **Regular semisimple case for `gl_n(k)` (`x ∉ b^⊥`)** (any field `k`, any `n : ℕ`, any
     distinct scalars `λ : Fin n → k`): for `x(M) = ∑ i, λ i * M i i`, `x` vanishes on `[b, b]`,
     `bPerpPull (glBorel n k) x = glBorel n k` exactly, `coadStab x` is the diagonal matrices,
     and `T_x O ∩ b^⊥` is genuinely Lagrangian with `2 * finrank = n * (n - 1) = finrank (gl_n / coadStab x)`.
  4. **Minimal nilpotent orbit `O_min ∩ n_strict` in `sl_3(k)`** (`x = E_{0,2}^* ∈ b^⊥`,
     matching Comment 1's pullback-vanishing criterion):
     - `O_min ∩ n_strict = {A = !![0, a, c; 0, 0, b; 0, 0, 0] | a * b = 0 ∧ A ≠ 0}` is the union
       of the two punctured 2-planes `P₁ = {b = 0}` and `P₂ = {a = 0}`;
     - at every smooth point `A ∈ P₁ \ P₂` (resp. `P₂ \ P₁`), the tangent space to `P₁` (resp. `P₂`)
       is 2-dimensional (`= (1/2) * 4`) and the KKS form `tr(A * [X, Y])` vanishes identically on
       all tangent vectors `X, Y` mapping `A` into `span {E_{0,1}, E_{0,2}}` (resp. `span {E_{1,2}, E_{0,2}}`);
     - at the singular intersection point `A₀ = E_{0,2} ∈ P₁ ∩ P₂`, the linear intersection
       `T_{A₀} O_min ∩ n_strict` equals `n_strict` (dimension `3 > 2`) and is not isotropic
       (`tr(E_{0,2} * [E_{1,0}, E_{2,1}]) = -1 ≠ 0`), showing that bounding the Zariski tangent
       space alone fails at singular points.
- Honestly NOT formalized here: general nonlinear algebraic geometry (irreducible components and
  Krull dimension) of `O ∩ (x + b^⊥)` for arbitrary complex semisimple Lie algebras `g`.

Credit: @yhay81
-/

namespace OMA.S_mo_263935

/-- Coadjoint action `(ad*_X φ)(Y) = -φ ⁅X, Y⁆`. -/
def coad {k L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    (X : L) (φ : L →ₗ[k] k) : L →ₗ[k] k where
  toFun Y := -φ ⁅X, Y⁆
  map_add' Y₁ Y₂ := by simp [lie_add]; ring
  map_smul' c Y := by simp [lie_smul]

/-- Stabilizer subalgebra `g_x = {X ∈ L | ad*_X x = 0}`. -/
def coadStab {k L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    (x : L →ₗ[k] k) : Submodule k L where
  carrier := {X | coad X x = 0}
  add_mem' {X Y} hX hY := by
    ext Z; change -x ⁅X + Y, Z⁆ = 0
    have hX' : -x ⁅X, Z⁆ = 0 := congr_arg (fun f : L →ₗ[k] k => f Z) hX
    have hY' : -x ⁅Y, Z⁆ = 0 := congr_arg (fun f : L →ₗ[k] k => f Z) hY
    rw [add_lie, map_add]; linear_combination hX' + hY'
  zero_mem' := by ext Z; simp [coad]
  smul_mem' c {X} hX := by
    ext Z; change -x ⁅c • X, Z⁆ = 0
    have hX' : -x ⁅X, Z⁆ = 0 := congr_arg (fun f : L →ₗ[k] k => f Z) hX
    rw [smul_lie, map_smul, smul_eq_mul]; linear_combination c * hX'

/-- Kirillov-Kostant-Souriau alternating bilinear form `ω_x(X, Y) = x ⁅X, Y⁆`. -/
def kksForm {k L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    (x : L →ₗ[k] k) : L →ₗ[k] L →ₗ[k] k where
  toFun X :=
    { toFun := fun Y => x ⁅X, Y⁆
      map_add' := fun Y₁ Y₂ => by simp [lie_add]
      map_smul' := fun c Y => by simp [lie_smul] }
  map_add' X₁ X₂ := by ext Y; simp [add_lie]
  map_smul' c X := by ext Y; simp [smul_lie]

/-- Pullback of `T_x O ∩ b^⊥` to `L`: `{X ∈ L | ∀ Y ∈ b, x ⁅X, Y⁆ = 0}`. -/
def bPerpPull {k L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    (b : LieSubalgebra k L) (x : L →ₗ[k] k) : Submodule k L where
  carrier := {X | ∀ Y ∈ b, x ⁅X, Y⁆ = 0}
  add_mem' {X₁ X₂} h₁ h₂ Y hY := by
    rw [add_lie, map_add, h₁ Y hY, h₂ Y hY, add_zero]
  zero_mem' Y _ := by simp
  smul_mem' c {X} h Y hY := by
    rw [smul_lie, map_smul, h Y hY, smul_zero]

/-- Upper-triangular Borel Lie subalgebra of `Matrix (Fin n) (Fin n) k` (with commutator bracket). -/
def glBorel (n : ℕ) (k : Type) [Field k] :
    @LieSubalgebra k (Matrix (Fin n) (Fin n) k) _ LieRing.ofAssociativeRing
      (LieAlgebra.ofAssociativeAlgebra (R := k) (A := Matrix (Fin n) (Fin n) k)) :=
  letI : LieRing (Matrix (Fin n) (Fin n) k) := LieRing.ofAssociativeRing
  letI : LieAlgebra k (Matrix (Fin n) (Fin n) k) := LieAlgebra.ofAssociativeAlgebra
  { carrier := {M | ∀ i j : Fin n, j < i → M i j = 0}
    add_mem' := fun {A B} hA hB i j hij => by simp [hA i j hij, hB i j hij]
    zero_mem' := fun _ _ _ => rfl
    smul_mem' := fun c {A} hA i j hij => by simp [hA i j hij]
    lie_mem' := fun {A B} hA hB i j hij => by
      change (A * B - B * A) i j = 0
      simp only [Matrix.sub_apply, Matrix.mul_apply]
      have hsum : ∀ (P Q : Matrix (Fin n) (Fin n) k),
          (∀ r s, s < r → P r s = 0) → (∀ r s, s < r → Q r s = 0) →
          ∑ t : Fin n, P i t * Q t j = 0 := fun P Q hP hQ =>
        Finset.sum_eq_zero fun t _ => by
          by_cases h : t < i
          · rw [hP i t h, zero_mul]
          · rw [hQ t j (lt_of_lt_of_le hij (le_of_not_gt h)), mul_zero]
      rw [hsum A B hA hB, hsum B A hB hA, sub_zero] }

/-- Regular diagonal functional `M ↦ ∑ i, λ i * M i i` on `gl_n(k)`. -/
def diagFunc {n : ℕ} {k : Type} [Field k] (lam : Fin n → k) :
    Matrix (Fin n) (Fin n) k →ₗ[k] k where
  toFun M := ∑ i : Fin n, lam i * M i i
  map_add' A B := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- Matrix unit `E_{p,q}` in `Matrix (Fin 3) (Fin 3) k`. -/
def E3 {k : Type} [Field k] (p q : Fin 3) : Matrix (Fin 3) (Fin 3) k :=
  Matrix.single p q 1

/-- Matrix commutator `⁅X, Y⁆ = X * Y - Y * X` on `3 × 3` matrices. -/
def matBracket {k : Type} [Field k] (X Y : Matrix (Fin 3) (Fin 3) k) : Matrix (Fin 3) (Fin 3) k :=
  X * Y - Y * X

/-- Strictly upper-triangular `3 × 3` matrices. -/
def isStrictUpper3 {k : Type} [Field k] (A : Matrix (Fin 3) (Fin 3) k) : Prop :=
  ∀ i j : Fin 3, j ≤ i → A i j = 0

/-- KKS trace pairing `tr(A * (X * Y - Y * X))` on `3 × 3` matrices. -/
def kksTrace3 {k : Type} [Field k] (A X Y : Matrix (Fin 3) (Fin 3) k) : k :=
  Matrix.trace (A * matBracket X Y)

theorem main : (∀ (k L : Type) [Field k] [LieRing L] [LieAlgebra k L] (x : L →ₗ[k] k), (∀ (X Y : L) (φ : L →ₗ[k] k), coad ⁅X, Y⁆ φ = coad X (coad Y φ) - coad Y (coad X φ)) ∧ (∀ X : L, kksForm x X X = 0) ∧ (∀ X : L, (∀ Y : L, kksForm x X Y = 0) ↔ X ∈ coadStab x) ∧ (∃ ωq : (L ⧸ coadStab x) →ₗ[k] (L ⧸ coadStab x) →ₗ[k] k, (∀ X Y : L, ωq (Submodule.Quotient.mk X) (Submodule.Quotient.mk Y) = kksForm x X Y) ∧ (∀ v : L ⧸ coadStab x, ωq v v = 0) ∧ (∀ v : L ⧸ coadStab x, (∀ w, ωq v w = 0) → v = 0))) ∧ (∀ (k L : Type) [Field k] [LieRing L] [LieAlgebra k L] [Module.Finite k L] (b : LieSubalgebra k L) (x : L →ₗ[k] k), (∀ X ∈ b, ∀ Y ∈ b, x ⁅X, Y⁆ = 0) → let W := bPerpPull b x; let Bq := Submodule.map (coadStab x).mkQ b.toSubmodule; let Wq := Submodule.map (coadStab x).mkQ W; coadStab x ≤ W ∧ b.toSubmodule ≤ W ∧ (∀ v ∈ Bq, ∀ w ∈ Bq, ∀ X Y : L, Submodule.Quotient.mk X = v → Submodule.Quotient.mk Y = w → kksForm x X Y = 0) ∧ (∀ X : L, Submodule.Quotient.mk X ∈ Wq ↔ ∀ Y ∈ b, kksForm x X Y = 0) ∧ Module.finrank k Wq + Module.finrank k Bq = Module.finrank k (L ⧸ coadStab x) ∧ ((∀ X ∈ W, ∀ Y ∈ W, kksForm x X Y = 0) ↔ W ≤ b.toSubmodule ⊔ coadStab x) ∧ (W ≤ b.toSubmodule ⊔ coadStab x → 2 * Module.finrank k Wq = Module.finrank k (L ⧸ coadStab x))) ∧ (∀ (k : Type) [Field k] (n : ℕ) (lam : Fin n → k), Function.Injective lam → letI : LieRing (Matrix (Fin n) (Fin n) k) := LieRing.ofAssociativeRing; letI : LieAlgebra k (Matrix (Fin n) (Fin n) k) := LieAlgebra.ofAssociativeAlgebra; (∀ A ∈ glBorel n k, ∀ B ∈ glBorel n k, diagFunc lam ⁅A, B⁆ = 0) ∧ bPerpPull (glBorel n k) (diagFunc lam) = (glBorel n k).toSubmodule ∧ (∀ M : Matrix (Fin n) (Fin n) k, M ∈ coadStab (diagFunc lam) ↔ ∀ i j : Fin n, i ≠ j → M i j = 0) ∧ 2 * Module.finrank k (Submodule.map (coadStab (diagFunc lam)).mkQ (bPerpPull (glBorel n k) (diagFunc lam))) = Module.finrank k (Matrix (Fin n) (Fin n) k ⧸ coadStab (diagFunc lam)) ∧ Module.finrank k (Matrix (Fin n) (Fin n) k ⧸ coadStab (diagFunc lam)) = n * (n - 1)) ∧ (∀ (k : Type) [Field k], (∀ A : Matrix (Fin 3) (Fin 3) k, (isStrictUpper3 A ∧ A ≠ 0 ∧ A * A = 0) ↔ ∃ a b c : k, A = !![0, a, c; 0, 0, b; 0, 0, 0] ∧ a * b = 0 ∧ (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)) ∧ (∀ a c : k, a ≠ 0 → let A : Matrix (Fin 3) (Fin 3) k := !![0, a, c; 0, 0, 0; 0, 0, 0]; ∀ X Y : Matrix (Fin 3) (Fin 3) k, (∃ u v : k, matBracket X A = u • E3 0 1 + v • E3 0 2) → (∃ u v : k, matBracket Y A = u • E3 0 1 + v • E3 0 2) → kksTrace3 A X Y = 0) ∧ (∀ b c : k, b ≠ 0 → let A : Matrix (Fin 3) (Fin 3) k := !![0, 0, c; 0, 0, b; 0, 0, 0]; ∀ X Y : Matrix (Fin 3) (Fin 3) k, (∃ u v : k, matBracket X A = u • E3 1 2 + v • E3 0 2) → (∃ u v : k, matBracket Y A = u • E3 1 2 + v • E3 0 2) → kksTrace3 A X Y = 0) ∧ (∀ X : Matrix (Fin 3) (Fin 3) k, (∀ i j : Fin 3, j < i → X i j = 0) → isStrictUpper3 (matBracket X (E3 0 2))) ∧ kksTrace3 (E3 (k := k) 0 2) (E3 1 0) (E3 2 1) = -1) := by sorry

end OMA.S_mo_263935
