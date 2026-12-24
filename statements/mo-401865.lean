import Mathlib

/-!
# Conjugation by j induces an order-2 outer automorphism of U(2n) with fixed set Sp(n)

Source: https://mathoverflow.net/questions/401865 (question body).
Credit: @yhay81

The question asks for the minimal number of Z/2-critical orbits for a j-invariant Morse
function on U(2n). Before stating that question, the question body asserts the following
background structure theorem:

* Identifying H^n = (C + jC)^n with R^{4n} (sending a + bi + j(c + di) = a + bi + cj - dk
  to (a, b, c, d)), right multiplication by j is represented by the 4n x 4n block-diagonal
  orthogonal matrix made of n copies of
  `[[0, 0, -1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, -1, 0, 0]]`.
* Conjugation by j induces an outer automorphism of U(2n) of order 2 whose fixed set is
  the compact symplectic group Sp(n), identified both with the intersection of U(2n) and
  the complex symplectic group and with the unitary matrices whose induced action on H^n
  is right H-linear.

Here we use `Fin n ⊕ Fin n` to index `U(2n)` (matching Mathlib's `Matrix.symplecticGroup`)
and `Fin 4 × Fin n` to index `R^{4n}` (matching `Matrix.blockDiagonal`). The automorphism
is `A ↦ J * conj(A) * (-J)` on `Matrix.unitaryGroup (Fin n ⊕ Fin n) ℂ`, where
`J = Matrix.J (Fin n) ℂ`. For `n = 0`, `U(0)` is trivial, so the statement assumes `0 < n`.

Not stated here: the open Morse-theory question asking for the minimal number of
Z/2-critical orbits of a j-invariant Morse function on U(2n), nor the remark on complex
conjugation fixing O(2n) or the claim about perfect Morse functions on U(2n) and Sp(n).
-/

namespace OMA.S_mo_401865

/-- The 4 x 4 real matrix representing right multiplication by `j` on `H = C + jC`. -/
def J0 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, -1, 0;
     0, 0, 0, 1;
     1, 0, 0, 0;
     0, -1, 0, 0]

/-- The 4n x 4n block-diagonal real matrix made of `n` copies of `J0`. -/
def Jblock (n : ℕ) : Matrix (Fin 4 × Fin n) (Fin 4 × Fin n) ℝ :=
  Matrix.blockDiagonal (fun _ : Fin n => J0)

/-- The identification of `R^{4n}` with `H^n = (C + jC)^n`, sending `(a, b, c, d)` to
`a + bi + j(c + di) = a + bi + cj - dk`. -/
def toQuatVec (n : ℕ) : (Fin 4 × Fin n → ℝ) ≃ (Fin n → Quaternion ℝ) where
  toFun v r := ⟨v (0, r), v (1, r), v (2, r), -v (3, r)⟩
  invFun w p :=
    match p.1 with
    | ⟨0, _⟩ => (w p.2).re
    | ⟨1, _⟩ => (w p.2).imI
    | ⟨2, _⟩ => (w p.2).imJ
    | ⟨3, _⟩ => -(w p.2).imK
  left_inv v := by
    funext ⟨i, r⟩
    fin_cases i <;> simp
  right_inv w := by
    funext r
    ext <;> simp

/-- The identification of `R^{4n}` with `C^{2n}` using the right C-module structure on
`H^n = (C + jC)^n`, sending `(a, b, c, d)` to `(a + bi, c + di)`. -/
def toComplexVec (n : ℕ) : (Fin 4 × Fin n → ℝ) ≃ (Fin n ⊕ Fin n → ℂ) where
  toFun v := Sum.elim (fun r => ⟨v (0, r), v (1, r)⟩) (fun r => ⟨v (2, r), v (3, r)⟩)
  invFun u p :=
    match p.1 with
    | ⟨0, _⟩ => (u (Sum.inl p.2)).re
    | ⟨1, _⟩ => (u (Sum.inl p.2)).im
    | ⟨2, _⟩ => (u (Sum.inr p.2)).re
    | ⟨3, _⟩ => (u (Sum.inr p.2)).im
  left_inv v := by
    funext ⟨i, r⟩
    fin_cases i <;> simp
  right_inv u := by
    funext x
    cases x <;> simp

/-- The real action on `R^{4n}` induced by a matrix in `U(2n)`. -/
def act (n : ℕ) (A : Matrix.unitaryGroup (Fin n ⊕ Fin n) ℂ) (v : Fin 4 × Fin n → ℝ) :
    Fin 4 × Fin n → ℝ :=
  (toComplexVec n).symm (A.1.mulVec (toComplexVec n v))

/-- The group automorphism of `U(2n)` given by conjugation by `j`: `A ↦ J * conj(A) * (-J)`. -/
def conjJ (n : ℕ) :
    Matrix.unitaryGroup (Fin n ⊕ Fin n) ℂ ≃* Matrix.unitaryGroup (Fin n ⊕ Fin n) ℂ :=
  let hmapJ : (Matrix.J (Fin n) ℂ).map star = Matrix.J (Fin n) ℂ := by
    ext a b
    cases a <;> cases b <;> simp [Matrix.J, Matrix.fromBlocks, Matrix.one_apply]
  let hmapNegJ : (-Matrix.J (Fin n) ℂ).map star = -Matrix.J (Fin n) ℂ := by
    ext a b
    cases a <;> cases b <;> simp [Matrix.J, Matrix.fromBlocks, Matrix.one_apply]
  let hJ : Matrix.J (Fin n) ℂ ∈ Matrix.unitaryGroup (Fin n ⊕ Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change Matrix.J (Fin n) ℂ * (Matrix.J (Fin n) ℂ).transpose.map star = 1
    rw [Matrix.J_transpose, hmapNegJ, Matrix.mul_neg, Matrix.J_squared, neg_neg]
  let hNegJ : -Matrix.J (Fin n) ℂ ∈ Matrix.unitaryGroup (Fin n ⊕ Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change (-Matrix.J (Fin n) ℂ) * (-Matrix.J (Fin n) ℂ).transpose.map star = 1
    rw [Matrix.transpose_neg, Matrix.J_transpose, neg_neg, hmapJ, Matrix.neg_mul, Matrix.J_squared,
      neg_neg]
  let f : Matrix.unitaryGroup (Fin n ⊕ Fin n) ℂ → Matrix.unitaryGroup (Fin n ⊕ Fin n) ℂ :=
    fun A =>
      ⟨Matrix.J (Fin n) ℂ * A.1.map star * (-Matrix.J (Fin n) ℂ),
        (Matrix.unitaryGroup (Fin n ⊕ Fin n) ℂ).mul_mem
          ((Matrix.unitaryGroup (Fin n ⊕ Fin n) ℂ).mul_mem hJ
            (Matrix.map_star_mem_unitaryGroup_iff.mpr A.2))
          hNegJ⟩
  have hmap_mul : ∀ M N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ,
      (M * N).map star = M.map star * N.map star := by
    intro M N; ext a b; simp [Matrix.mul_apply]
  have hinv : ∀ A, f (f A) = A := by
    intro A
    ext i j
    have hss : (A.1.map star).map star = A.1 := by ext a b; simp
    have hmul :
        Matrix.J (Fin n) ℂ * (Matrix.J (Fin n) ℂ * A.1.map star * (-Matrix.J (Fin n) ℂ)).map star *
          (-Matrix.J (Fin n) ℂ) = A.1 := by
      rw [hmap_mul, hmap_mul, hmapJ, hmapNegJ, hss]
      simp only [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      rw [← Matrix.mul_assoc (Matrix.J (Fin n) ℂ) (Matrix.J (Fin n) ℂ), Matrix.J_squared]
      simp
    exact congrArg (fun M => M i j) hmul
  { toFun := f
    invFun := f
    left_inv := hinv
    right_inv := hinv
    map_mul' := by
      intro A B
      ext i j
      have hmid : (-Matrix.J (Fin n) ℂ) * Matrix.J (Fin n) ℂ = 1 := by
        rw [Matrix.neg_mul, Matrix.J_squared, neg_neg]
      have hmul :
          Matrix.J (Fin n) ℂ * (A.1 * B.1).map star * (-Matrix.J (Fin n) ℂ) =
            (Matrix.J (Fin n) ℂ * A.1.map star * (-Matrix.J (Fin n) ℂ)) *
            (Matrix.J (Fin n) ℂ * B.1.map star * (-Matrix.J (Fin n) ℂ)) := by
        rw [hmap_mul]
        calc Matrix.J (Fin n) ℂ * (A.1.map star * B.1.map star) * (-Matrix.J (Fin n) ℂ)
            = Matrix.J (Fin n) ℂ * A.1.map star * 1 * B.1.map star * (-Matrix.J (Fin n) ℂ) := by
                simp [Matrix.mul_assoc]
          _ = Matrix.J (Fin n) ℂ * A.1.map star * ((-Matrix.J (Fin n) ℂ) * Matrix.J (Fin n) ℂ) *
                B.1.map star * (-Matrix.J (Fin n) ℂ) := by rw [hmid]
          _ = (Matrix.J (Fin n) ℂ * A.1.map star * (-Matrix.J (Fin n) ℂ)) *
                (Matrix.J (Fin n) ℂ * B.1.map star * (-Matrix.J (Fin n) ℂ)) := by
                simp [Matrix.mul_assoc]
      exact congrArg (fun M => M i j) hmul }

/-- For every `n > 0`, `Jblock n` is an orthogonal matrix representing right multiplication
by `j` on `H^n`, and conjugation by it induces an order-2 outer automorphism `conjJ n` of
`U(2n)` whose fixed set equals both `U(2n) ∩ Sp(2n, C)` and the right `H`-linear unitary
transformations. -/
theorem main :
    ∀ (n : ℕ), 0 < n →
    Jblock n ∈ Matrix.orthogonalGroup (Fin 4 × Fin n) ℝ ∧
    (∀ v r, toQuatVec n ((Jblock n).mulVec v) r = toQuatVec n v r * ⟨0, 0, 1, 0⟩) ∧
    (∀ A v, act n (conjJ n A) v = (Jblock n).mulVec (act n A ((Jblock n).transpose.mulVec v))) ∧
    (∀ A, conjJ n (conjJ n A) = A) ∧
    conjJ n ≠ MulEquiv.refl _ ∧
    (¬ ∃ g : Matrix.unitaryGroup (Fin n ⊕ Fin n) ℂ, ∀ A, conjJ n A = g * A * g⁻¹) ∧
    (∀ A : Matrix.unitaryGroup (Fin n ⊕ Fin n) ℂ,
      conjJ n A = A ↔ (A.1 ∈ Matrix.symplecticGroup (Fin n) ℂ)) ∧
    (∀ A : Matrix.unitaryGroup (Fin n ⊕ Fin n) ℂ,
      conjJ n A = A ↔
        ∀ (w : Fin n → Quaternion ℝ) (q : Quaternion ℝ),
          toQuatVec n (act n A ((toQuatVec n).symm (fun r => w r * q))) =
            fun r => toQuatVec n (act n A ((toQuatVec n).symm w)) r * q) := by sorry

end OMA.S_mo_401865
