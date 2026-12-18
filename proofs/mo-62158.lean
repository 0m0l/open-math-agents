import OMAStatements.S_mo_62158
import Mathlib.Init

/-!
# Proof of MO-62158: Serre's Quaternion Obstruction vs. Motivic and Crystalline Cohomology

Complete, self-contained proof of `OMA.S_mo_62158.main` using only `Mathlib.Init`:
- Section 1: Commutative ring, `Mat2`, and quaternion-homomorphism toolkit.
- Section 2: Part 1 — `H_Q` is a division algebra; master obstruction over `DomainCharNe2`
  and non-existence of `H_Q -> M_2(K)` for every ordered field `K` (including `Q` and `R`).
- Section 3: Part 2 — 2-adic descent mod 8, `Z_2` and `Q_2` integral-domain and three-square
  obstruction, and non-existence of `H_Q -> M_2(Q_2)`.
- Section 4: Part 3 — Motivic cohomology / `Q`-linear dimension obstruction on `Q^1, Q^2, Q^3`
  versus faithful action on `Q^4`.
- Section 5: Part 4 — Crystalline cohomology resolution: explicit algebra isomorphisms
  `H_{Q(omega)} ~= M_2(Q(omega))` and `H_{Q_2(omega)} ~= M_2(Q_2(omega))`.
- Section 6: Part 5 — Odd-prime `l`-adic contrast: pigeonhole solution to `x^2 + y^2 + 1 = 0 (mod l)`
  and explicit unital ring homomorphism `H_Z -> M_2(Z / l Z)`.
-/

open OMA.S_mo_62158

namespace OMA.P_mo_62158

/-! ### Section 1: Commutative Ring & `Mat2` Toolkit -/

private theorem cr_add_zero (C : CommRingData) (a : C.R) : C.add a C.zero = a := by
  rw [C.add_comm, C.zero_add]

private theorem cr_neg_add (C : CommRingData) (a : C.R) : C.add (C.neg a) a = C.zero := by
  rw [C.add_comm, C.add_neg]

private theorem cr_mul_one (C : CommRingData) (a : C.R) : C.mul a C.one = a := by
  rw [C.mul_comm, C.one_mul]

private theorem cr_right_distrib (C : CommRingData) (a b c : C.R) :
    C.mul (C.add a b) c = C.add (C.mul a c) (C.mul b c) := by
  rw [C.mul_comm, C.left_distrib, C.mul_comm c a, C.mul_comm c b]

private theorem cr_add_left_cancel (C : CommRingData) (a b c : C.R)
    (h : C.add a b = C.add a c) : b = c := by
  have h1 := congrArg (fun t => C.add (C.neg a) t) h
  rw [← C.add_assoc, ← C.add_assoc, cr_neg_add, C.zero_add, C.zero_add] at h1
  exact h1

private theorem cr_mul_zero (C : CommRingData) (a : C.R) : C.mul a C.zero = C.zero := by
  have h : C.add (C.mul a C.zero) (C.mul a C.zero) = C.add (C.mul a C.zero) C.zero := by
    rw [← C.left_distrib, C.zero_add, cr_add_zero]
  exact cr_add_left_cancel C (C.mul a C.zero) (C.mul a C.zero) C.zero h

private theorem cr_zero_mul (C : CommRingData) (a : C.R) : C.mul C.zero a = C.zero := by
  rw [C.mul_comm, cr_mul_zero]

private theorem cr_neg_zero (C : CommRingData) : C.neg C.zero = C.zero := by
  have h := C.add_neg C.zero
  rw [C.zero_add] at h
  exact h

private theorem cr_eq_neg_of_add_eq_zero (C : CommRingData) (a b : C.R)
    (h : C.add a b = C.zero) : a = C.neg b := by
  have h1 : C.add b a = C.add b (C.neg b) := by
    rw [C.add_comm, h, C.add_neg]
  exact cr_add_left_cancel C b a (C.neg b) h1

private theorem cr_neg_neg (C : CommRingData) (a : C.R) : C.neg (C.neg a) = a := by
  have h := cr_eq_neg_of_add_eq_zero C a (C.neg a) (C.add_neg a)
  exact h.symm

private theorem cr_neg_add_distrib (C : CommRingData) (a b : C.R) :
    C.neg (C.add a b) = C.add (C.neg a) (C.neg b) := by
  have h : C.add (C.add (C.neg a) (C.neg b)) (C.add a b) = C.zero := by
    rw [C.add_assoc, C.add_comm (C.neg b) (C.add a b), C.add_assoc, C.add_neg,
      cr_add_zero, cr_neg_add]
  exact (cr_eq_neg_of_add_eq_zero C (C.add (C.neg a) (C.neg b)) (C.add a b) h).symm

private theorem cr_mul_neg (C : CommRingData) (a b : C.R) :
    C.mul a (C.neg b) = C.neg (C.mul a b) := by
  have h : C.add (C.mul a (C.neg b)) (C.mul a b) = C.zero := by
    rw [← C.left_distrib, cr_neg_add, cr_mul_zero]
  exact cr_eq_neg_of_add_eq_zero C _ _ h

private theorem cr_neg_mul (C : CommRingData) (a b : C.R) :
    C.mul (C.neg a) b = C.neg (C.mul a b) := by
  rw [C.mul_comm, cr_mul_neg, C.mul_comm]

private theorem cr_neg_mul_neg (C : CommRingData) (a b : C.R) :
    C.mul (C.neg a) (C.neg b) = C.mul a b := by
  rw [cr_neg_mul, cr_mul_neg, cr_neg_neg]

private theorem cr_add_four (C : CommRingData) (a b c d : C.R) :
    C.add (C.add a b) (C.add c d) = C.add (C.add a c) (C.add b d) := by
  rw [C.add_assoc, ← C.add_assoc b c d, C.add_comm b c, C.add_assoc c b d, ← C.add_assoc]

private def Mat2.zero (C : CommRingData) : Mat2 C.R :=
  ⟨C.zero, C.zero, C.zero, C.zero⟩

private def Mat2.neg (C : CommRingData) (M : Mat2 C.R) : Mat2 C.R :=
  ⟨C.neg M.a11, C.neg M.a12, C.neg M.a21, C.neg M.a22⟩

private theorem mat2_ext {R : Type} {M N : Mat2 R}
    (h11 : M.a11 = N.a11) (h12 : M.a12 = N.a12)
    (h21 : M.a21 = N.a21) (h22 : M.a22 = N.a22) : M = N := by
  cases M; cases N; simp only at h11 h12 h21 h22; cases h11; cases h12; cases h21; cases h22; rfl

private theorem mat2_add_comm (C : CommRingData) (A B : Mat2 C.R) :
    Mat2.add C A B = Mat2.add C B A :=
  mat2_ext (C.add_comm _ _) (C.add_comm _ _) (C.add_comm _ _) (C.add_comm _ _)

private theorem mat2_add_zero (C : CommRingData) (A : Mat2 C.R) :
    Mat2.add C A (Mat2.zero C) = A :=
  mat2_ext (cr_add_zero C _) (cr_add_zero C _) (cr_add_zero C _) (cr_add_zero C _)

private theorem mat2_add_four (C : CommRingData) (A B D E : Mat2 C.R) :
    Mat2.add C (Mat2.add C A B) (Mat2.add C D E) =
      Mat2.add C (Mat2.add C A D) (Mat2.add C B E) :=
  mat2_ext (cr_add_four C _ _ _ _) (cr_add_four C _ _ _ _)
    (cr_add_four C _ _ _ _) (cr_add_four C _ _ _ _)

private theorem mat2_one_mul (C : CommRingData) (A : Mat2 C.R) :
    Mat2.mul C (Mat2.one C) A = A := by
  apply mat2_ext <;> simp only [Mat2.mul, Mat2.one]
  · rw [C.one_mul, cr_zero_mul, cr_add_zero]
  · rw [C.one_mul, cr_zero_mul, cr_add_zero]
  · rw [cr_zero_mul, C.one_mul, C.zero_add]
  · rw [cr_zero_mul, C.one_mul, C.zero_add]

private theorem mat2_mul_one (C : CommRingData) (A : Mat2 C.R) :
    Mat2.mul C A (Mat2.one C) = A := by
  apply mat2_ext <;> simp only [Mat2.mul, Mat2.one]
  · rw [cr_mul_one, cr_mul_zero, cr_add_zero]
  · rw [cr_mul_zero, cr_mul_one, C.zero_add]
  · rw [cr_mul_one, cr_mul_zero, cr_add_zero]
  · rw [cr_mul_zero, cr_mul_one, C.zero_add]

private theorem mat2_mul_assoc (C : CommRingData) (A B D : Mat2 C.R) :
    Mat2.mul C (Mat2.mul C A B) D = Mat2.mul C A (Mat2.mul C B D) := by
  apply mat2_ext <;> simp only [Mat2.mul] <;>
    rw [cr_right_distrib, cr_right_distrib, C.left_distrib, C.left_distrib,
      C.mul_assoc, C.mul_assoc, C.mul_assoc, C.mul_assoc, cr_add_four]

private theorem mat2_left_distrib (C : CommRingData) (A B D : Mat2 C.R) :
    Mat2.mul C A (Mat2.add C B D) = Mat2.add C (Mat2.mul C A B) (Mat2.mul C A D) := by
  apply mat2_ext <;> simp only [Mat2.mul, Mat2.add] <;>
    rw [C.left_distrib, C.left_distrib, cr_add_four]

private theorem mat2_right_distrib (C : CommRingData) (A B D : Mat2 C.R) :
    Mat2.mul C (Mat2.add C A B) D = Mat2.add C (Mat2.mul C A D) (Mat2.mul C B D) := by
  apply mat2_ext <;> simp only [Mat2.mul, Mat2.add] <;>
    rw [cr_right_distrib, cr_right_distrib, cr_add_four]

private theorem mat2_smul_add (C : CommRingData) (c : C.R) (A B : Mat2 C.R) :
    Mat2.smul C c (Mat2.add C A B) = Mat2.add C (Mat2.smul C c A) (Mat2.smul C c B) :=
  mat2_ext (C.left_distrib _ _ _) (C.left_distrib _ _ _)
    (C.left_distrib _ _ _) (C.left_distrib _ _ _)

private theorem mat2_add_smul (C : CommRingData) (a b : C.R) (M : Mat2 C.R) :
    Mat2.smul C (C.add a b) M = Mat2.add C (Mat2.smul C a M) (Mat2.smul C b M) :=
  mat2_ext (cr_right_distrib C _ _ _) (cr_right_distrib C _ _ _)
    (cr_right_distrib C _ _ _) (cr_right_distrib C _ _ _)

private theorem mat2_smul_smul (C : CommRingData) (a b : C.R) (M : Mat2 C.R) :
    Mat2.smul C a (Mat2.smul C b M) = Mat2.smul C (C.mul a b) M :=
  mat2_ext (C.mul_assoc _ _ _).symm (C.mul_assoc _ _ _).symm
    (C.mul_assoc _ _ _).symm (C.mul_assoc _ _ _).symm

private theorem mat2_one_smul (C : CommRingData) (M : Mat2 C.R) :
    Mat2.smul C C.one M = M :=
  mat2_ext (C.one_mul _) (C.one_mul _) (C.one_mul _) (C.one_mul _)

private theorem mat2_zero_smul (C : CommRingData) (M : Mat2 C.R) :
    Mat2.smul C C.zero M = Mat2.zero C :=
  mat2_ext (cr_zero_mul C _) (cr_zero_mul C _) (cr_zero_mul C _) (cr_zero_mul C _)

private theorem mat2_neg_smul (C : CommRingData) (c : C.R) (M : Mat2 C.R) :
    Mat2.smul C (C.neg c) M = Mat2.neg C (Mat2.smul C c M) :=
  mat2_ext (cr_neg_mul C _ _) (cr_neg_mul C _ _) (cr_neg_mul C _ _) (cr_neg_mul C _ _)

private theorem mat2_smul_neg (C : CommRingData) (c : C.R) (M : Mat2 C.R) :
    Mat2.smul C c (Mat2.neg C M) = Mat2.neg C (Mat2.smul C c M) :=
  mat2_ext (cr_mul_neg C _ _) (cr_mul_neg C _ _) (cr_mul_neg C _ _) (cr_mul_neg C _ _)

private theorem mat2_smul_mul (C : CommRingData) (c : C.R) (A B : Mat2 C.R) :
    Mat2.mul C (Mat2.smul C c A) B = Mat2.smul C c (Mat2.mul C A B) := by
  apply mat2_ext <;> simp only [Mat2.mul, Mat2.smul] <;>
    rw [C.mul_assoc, C.mul_assoc, C.left_distrib]

private theorem mat2_mul_smul (C : CommRingData) (c : C.R) (A B : Mat2 C.R) :
    Mat2.mul C A (Mat2.smul C c B) = Mat2.smul C c (Mat2.mul C A B) := by
  apply mat2_ext <;> simp only [Mat2.mul, Mat2.smul] <;>
    rw [← C.mul_assoc, ← C.mul_assoc, C.mul_comm _ c, C.mul_comm _ c,
      C.mul_assoc, C.mul_assoc, C.left_distrib]

private theorem mat2_mul_neg (C : CommRingData) (A B : Mat2 C.R) :
    Mat2.mul C A (Mat2.neg C B) = Mat2.neg C (Mat2.mul C A B) := by
  apply mat2_ext <;> simp only [Mat2.mul, Mat2.neg] <;>
    rw [cr_mul_neg, cr_mul_neg, cr_neg_add_distrib]

private theorem mat2_neg_mul (C : CommRingData) (A B : Mat2 C.R) :
    Mat2.mul C (Mat2.neg C A) B = Mat2.neg C (Mat2.mul C A B) := by
  apply mat2_ext <;> simp only [Mat2.mul, Mat2.neg] <;>
    rw [cr_neg_mul, cr_neg_mul, cr_neg_add_distrib]

private theorem mat2_eq_neg_of_add_eq_zero (C : CommRingData) (A B : Mat2 C.R)
    (h : Mat2.add C A B = Mat2.zero C) : A = Mat2.neg C B :=
  mat2_ext
    (cr_eq_neg_of_add_eq_zero C _ _ (congrArg Mat2.a11 h))
    (cr_eq_neg_of_add_eq_zero C _ _ (congrArg Mat2.a12 h))
    (cr_eq_neg_of_add_eq_zero C _ _ (congrArg Mat2.a21 h))
    (cr_eq_neg_of_add_eq_zero C _ _ (congrArg Mat2.a22 h))

private theorem mat2_neg_neg (C : CommRingData) (A : Mat2 C.R) :
    Mat2.neg C (Mat2.neg C A) = A :=
  mat2_ext (cr_neg_neg C _) (cr_neg_neg C _) (cr_neg_neg C _) (cr_neg_neg C _)

/-- Generic `C`-algebra homomorphism `(-1, -1)_C -> M_2(C)` from matrices `I, J`
satisfying `I^2 = -E`, `J^2 = -E`, and `I*J + J*I = 0`. -/
private def quatLinearMap (C : CommRingData) (I J : Mat2 C.R) (x : Quat C.R) : Mat2 C.R :=
  Mat2.add C
    (Mat2.add C (Mat2.smul C x.q0 (Mat2.one C)) (Mat2.smul C x.q1 I))
    (Mat2.add C (Mat2.smul C x.q2 J) (Mat2.smul C x.q3 (Mat2.mul C I J)))

private theorem quatLinearMap_one (C : CommRingData) (I J : Mat2 C.R) :
    quatLinearMap C I J (Quat.one C) = Mat2.one C := by
  simp only [quatLinearMap, Quat.one]
  rw [mat2_one_smul, mat2_zero_smul, mat2_zero_smul, mat2_zero_smul,
    mat2_add_zero, mat2_add_zero, mat2_add_zero]

private theorem quatLinearMap_add (C : CommRingData) (I J : Mat2 C.R) (x y : Quat C.R) :
    quatLinearMap C I J (Quat.add C x y) =
      Mat2.add C (quatLinearMap C I J x) (quatLinearMap C I J y) := by
  simp only [quatLinearMap, Quat.add]
  rw [mat2_add_smul, mat2_add_smul, mat2_add_smul, mat2_add_smul,
    mat2_add_four C (Mat2.smul C x.q0 _) (Mat2.smul C y.q0 _),
    mat2_add_four C (Mat2.smul C x.q2 _) (Mat2.smul C y.q2 _),
    mat2_add_four]

private theorem quatLinearMap_smul (C : CommRingData) (I J : Mat2 C.R) (c : C.R) (x : Quat C.R) :
    quatLinearMap C I J (Quat.smul C c x) = Mat2.smul C c (quatLinearMap C I J x) := by
  simp only [quatLinearMap, Quat.smul]
  rw [mat2_smul_add, mat2_smul_add, mat2_smul_add,
    mat2_smul_smul, mat2_smul_smul, mat2_smul_smul, mat2_smul_smul]

private theorem quatLinearMap_mul (C : CommRingData) (I J : Mat2 C.R)
    (hI2 : Mat2.mul C I I = Mat2.neg C (Mat2.one C))
    (hJ2 : Mat2.mul C J J = Mat2.neg C (Mat2.one C))
    (hIJ : Mat2.add C (Mat2.mul C I J) (Mat2.mul C J I) = Mat2.zero C)
    (x y : Quat C.R) :
    quatLinearMap C I J (Quat.mul C x y) =
      Mat2.mul C (quatLinearMap C I J x) (quatLinearMap C I J y) := by
  let E := Mat2.one C
  let K := Mat2.mul C I J
  have hJI : Mat2.mul C J I = Mat2.neg C K := by
    have h := mat2_eq_neg_of_add_eq_zero C (Mat2.mul C J I) K
      (by rw [mat2_add_comm]; exact hIJ)
    exact h
  have hIK : Mat2.mul C I K = Mat2.neg C J := by
    show Mat2.mul C I (Mat2.mul C I J) = Mat2.neg C J
    rw [← mat2_mul_assoc, hI2, mat2_neg_mul, mat2_one_mul]
  have hKI : Mat2.mul C K I = J := by
    show Mat2.mul C (Mat2.mul C I J) I = J
    rw [mat2_mul_assoc, hJI, mat2_mul_neg, hIK, mat2_neg_neg]
  have hJK : Mat2.mul C J K = I := by
    show Mat2.mul C J (Mat2.mul C I J) = I
    rw [← mat2_mul_assoc, hJI, mat2_neg_mul]
    show Mat2.neg C (Mat2.mul C (Mat2.mul C I J) J) = I
    rw [mat2_mul_assoc, hJ2, mat2_mul_neg, mat2_mul_one, mat2_neg_neg]
  have hKJ : Mat2.mul C K J = Mat2.neg C I := by
    show Mat2.mul C (Mat2.mul C I J) J = Mat2.neg C I
    rw [mat2_mul_assoc, hJ2, mat2_mul_neg, mat2_mul_one]
  have hK2 : Mat2.mul C K K = Mat2.neg C E := by
    show Mat2.mul C (Mat2.mul C I J) K = Mat2.neg C E
    rw [mat2_mul_assoc, hJK, hI2]
  have hsmulMul : ∀ (a b : C.R) (A B : Mat2 C.R),
      Mat2.mul C (Mat2.smul C a A) (Mat2.smul C b B) =
        Mat2.smul C (C.mul a b) (Mat2.mul C A B) := by
    intro a b A B
    rw [mat2_smul_mul, mat2_mul_smul, mat2_smul_smul]
  -- Expand RHS into 16 basis terms and group into E, I, J, K coefficients
  show quatLinearMap C I J (Quat.mul C x y) =
    Mat2.mul C
      (Mat2.add C (Mat2.add C (Mat2.smul C x.q0 E) (Mat2.smul C x.q1 I))
                  (Mat2.add C (Mat2.smul C x.q2 J) (Mat2.smul C x.q3 K)))
      (Mat2.add C (Mat2.add C (Mat2.smul C y.q0 E) (Mat2.smul C y.q1 I))
                  (Mat2.add C (Mat2.smul C y.q2 J) (Mat2.smul C y.q3 K)))
  -- Compute each of the 4 rows (x.qi * Basis_i) * (RHS)
  have hrow : ∀ (c : C.R) (M : Mat2 C.R),
      Mat2.mul C (Mat2.smul C c M)
        (Mat2.add C (Mat2.add C (Mat2.smul C y.q0 E) (Mat2.smul C y.q1 I))
                    (Mat2.add C (Mat2.smul C y.q2 J) (Mat2.smul C y.q3 K))) =
      Mat2.add C
        (Mat2.add C (Mat2.smul C (C.mul c y.q0) (Mat2.mul C M E))
                    (Mat2.smul C (C.mul c y.q1) (Mat2.mul C M I)))
        (Mat2.add C (Mat2.smul C (C.mul c y.q2) (Mat2.mul C M J))
                    (Mat2.smul C (C.mul c y.q3) (Mat2.mul C M K))) := by
    intro c M
    rw [mat2_left_distrib, mat2_left_distrib, mat2_left_distrib,
      hsmulMul, hsmulMul, hsmulMul, hsmulMul]
  rw [mat2_right_distrib, mat2_right_distrib, mat2_right_distrib,
    hrow x.q0 E, hrow x.q1 I, hrow x.q2 J, hrow x.q3 K]
  rw [mat2_one_mul, mat2_one_mul, mat2_one_mul, mat2_one_mul,
    mat2_mul_one, hI2, hJ2, hJI, hIK, hKI, hJK, hKJ, hK2,
    mat2_mul_one, mat2_mul_one]
  -- Move negations into scalars: smul c (neg M) = smul (neg c) M
  have hsn : ∀ (c : C.R) (M : Mat2 C.R),
      Mat2.smul C c (Mat2.neg C M) = Mat2.smul C (C.neg c) M := by
    intro c M; rw [mat2_smul_neg, mat2_neg_smul]
  rw [hsn (C.mul x.q1 y.q1) E, hsn (C.mul x.q1 y.q3) J,
    hsn (C.mul x.q2 y.q1) K, hsn (C.mul x.q2 y.q2) E,
    hsn (C.mul x.q3 y.q2) I, hsn (C.mul x.q3 y.q3) E]
  -- Align row 1 (E, I, J, K), row 2 (I, E, K, J), row 3 (J, K, E, I), row 4 (K, J, I, E)
  -- Reorder each row to (E, I, J, K)
  have hR1 : Mat2.add C
      (Mat2.add C (Mat2.smul C (C.mul x.q1 y.q0) I) (Mat2.smul C (C.neg (C.mul x.q1 y.q1)) E))
      (Mat2.add C (Mat2.smul C (C.mul x.q1 y.q2) K) (Mat2.smul C (C.neg (C.mul x.q1 y.q3)) J)) =
    Mat2.add C
      (Mat2.add C (Mat2.smul C (C.neg (C.mul x.q1 y.q1)) E) (Mat2.smul C (C.mul x.q1 y.q0) I))
      (Mat2.add C (Mat2.smul C (C.neg (C.mul x.q1 y.q3)) J) (Mat2.smul C (C.mul x.q1 y.q2) K)) := by
    rw [mat2_add_comm C (Mat2.smul C (C.mul x.q1 y.q0) I),
      mat2_add_comm C (Mat2.smul C (C.mul x.q1 y.q2) K)]
  have hR2 : Mat2.add C
      (Mat2.add C (Mat2.smul C (C.mul x.q2 y.q0) J) (Mat2.smul C (C.neg (C.mul x.q2 y.q1)) K))
      (Mat2.add C (Mat2.smul C (C.neg (C.mul x.q2 y.q2)) E) (Mat2.smul C (C.mul x.q2 y.q3) I)) =
    Mat2.add C
      (Mat2.add C (Mat2.smul C (C.neg (C.mul x.q2 y.q2)) E) (Mat2.smul C (C.mul x.q2 y.q3) I))
      (Mat2.add C (Mat2.smul C (C.mul x.q2 y.q0) J) (Mat2.smul C (C.neg (C.mul x.q2 y.q1)) K)) :=
    mat2_add_comm C _ _
  have hR3 : Mat2.add C
      (Mat2.add C (Mat2.smul C (C.mul x.q3 y.q0) K) (Mat2.smul C (C.mul x.q3 y.q1) J))
      (Mat2.add C (Mat2.smul C (C.neg (C.mul x.q3 y.q2)) I) (Mat2.smul C (C.neg (C.mul x.q3 y.q3)) E)) =
    Mat2.add C
      (Mat2.add C (Mat2.smul C (C.neg (C.mul x.q3 y.q3)) E) (Mat2.smul C (C.neg (C.mul x.q3 y.q2)) I))
      (Mat2.add C (Mat2.smul C (C.mul x.q3 y.q1) J) (Mat2.smul C (C.mul x.q3 y.q0) K)) := by
    rw [mat2_add_comm C (Mat2.smul C (C.mul x.q3 y.q0) K),
      mat2_add_comm C (Mat2.smul C (C.neg (C.mul x.q3 y.q2)) I), mat2_add_comm]
  rw [hR1, hR2, hR3]
  -- Combine pairs of aligned 4-tuples using mat2_add_four and mat2_add_smul
  have hcomb : ∀ (a0 a1 a2 a3 b0 b1 b2 b3 : C.R),
      Mat2.add C
        (Mat2.add C (Mat2.add C (Mat2.smul C a0 E) (Mat2.smul C a1 I))
                    (Mat2.add C (Mat2.smul C a2 J) (Mat2.smul C a3 K)))
        (Mat2.add C (Mat2.add C (Mat2.smul C b0 E) (Mat2.smul C b1 I))
                    (Mat2.add C (Mat2.smul C b2 J) (Mat2.smul C b3 K))) =
      Mat2.add C
        (Mat2.add C (Mat2.smul C (C.add a0 b0) E) (Mat2.smul C (C.add a1 b1) I))
        (Mat2.add C (Mat2.smul C (C.add a2 b2) J) (Mat2.smul C (C.add a3 b3) K)) := by
    intro a0 a1 a2 a3 b0 b1 b2 b3
    rw [mat2_add_four]
    congr 1 <;> rw [mat2_add_four, ← mat2_add_smul, ← mat2_add_smul]
  rw [hcomb, hcomb, hcomb]
  rfl

/-! ### Section 2: Part 1 — Division Algebra & Master Obstruction over Ordered Fields -/

private theorem rat_sq_nonneg (a : Rat) : 0 ≤ a * a := by
  by_cases h1 : 0 < a
  · have := Rat.mul_pos h1 h1; grind
  · by_cases h2 : a = 0
    · rw [h2]; grind
    · have hneg : 0 < -a := by grind
      have hpos : 0 < (-a) * (-a) := Rat.mul_pos hneg hneg
      have heq : (-a) * (-a) = a * a := by grind
      rw [heq] at hpos
      grind

private theorem rat_sq_pos {a : Rat} (ha : a ≠ 0) : 0 < a * a := by
  by_cases h1 : 0 < a
  · exact Rat.mul_pos h1 h1
  · have hneg : 0 < -a := by grind
    have hpos : 0 < (-a) * (-a) := Rat.mul_pos hneg hneg
    have heq : (-a) * (-a) = a * a := by grind
    rw [← heq]
    exact hpos

private theorem quat_rat_division :
    ∀ x : Quat Rat, x ≠ Quat.zero ratCommRing →
      ∃ y : Quat Rat,
        Quat.mul ratCommRing x y = Quat.one ratCommRing ∧
        Quat.mul ratCommRing y x = Quat.one ratCommRing := by
  intro x hx
  let n : Rat := x.q0 * x.q0 + x.q1 * x.q1 + x.q2 * x.q2 + x.q3 * x.q3
  have hn_pos : 0 < n := by
    have h0 := rat_sq_nonneg x.q0
    have h1 := rat_sq_nonneg x.q1
    have h2 := rat_sq_nonneg x.q2
    have h3 := rat_sq_nonneg x.q3
    by_cases c0 : x.q0 ≠ 0
    · have := rat_sq_pos c0; grind
    · by_cases c1 : x.q1 ≠ 0
      · have := rat_sq_pos c1; grind
      · by_cases c2 : x.q2 ≠ 0
        · have := rat_sq_pos c2; grind
        · by_cases c3 : x.q3 ≠ 0
          · have := rat_sq_pos c3; grind
          · exfalso
            apply hx
            cases x with
            | mk q0 q1 q2 q3 =>
              simp only at c0 c1 c2 c3
              have e0 : q0 = 0 := by grind
              have e1 : q1 = 0 := by grind
              have e2 : q2 = 0 := by grind
              have e3 : q3 = 0 := by grind
              rw [e0, e1, e2, e3]; rfl
  have hn_ne : n ≠ 0 := by grind
  have hnn : n * n⁻¹ = 1 := Rat.mul_inv_cancel n hn_ne
  refine ⟨⟨x.q0 * n⁻¹, (-x.q1) * n⁻¹, (-x.q2) * n⁻¹, (-x.q3) * n⁻¹⟩, ?_, ?_⟩
  · cases x with
    | mk q0 q1 q2 q3 =>
      simp only [Quat.mul, Quat.one, ratCommRing]
      congr 1
      · have hsum : q0 * (q0 * n⁻¹) + -(q1 * (-q1 * n⁻¹)) +
            (-(q2 * (-q2 * n⁻¹)) + -(q3 * (-q3 * n⁻¹))) = n * n⁻¹ := by grind
        rw [hsum, hnn]
      · grind
      · grind
      · grind
  · cases x with
    | mk q0 q1 q2 q3 =>
      simp only [Quat.mul, Quat.one, ratCommRing]
      congr 1
      · have hsum : q0 * n⁻¹ * q0 + -(-q1 * n⁻¹ * q1) +
            (-(-q2 * n⁻¹ * q2) + -(-q3 * n⁻¹ * q3)) = n * n⁻¹ := by grind
        rw [hsum, hnn]
      · grind
      · grind
      · grind

private theorem domain_one_ne_zero (D : DomainCharNe2) : D.one ≠ D.zero := by
  intro h
  apply D.two_ne_zero
  rw [h, D.zero_add]

private theorem domain_obstruction (D : DomainCharNe2)
    (hf : Nonempty (QuatZToMat2Hom D.toCommRingData)) :
    ∃ x y z : D.R, z ≠ D.zero ∧
      D.add (D.add (D.mul x x) (D.mul y y)) (D.mul z z) = D.zero := by
  rcases hf with ⟨f⟩
  let C := D.toCommRingData
  have hzero : f.toFun (Quat.zero intCommRing) = Mat2.zero C := by
    have h0 : Quat.add intCommRing (Quat.zero intCommRing) (Quat.zero intCommRing) =
        Quat.zero intCommRing := rfl
    have h1 := f.map_add (Quat.zero intCommRing) (Quat.zero intCommRing)
    rw [h0] at h1
    have h2 : Mat2.add C (f.toFun (Quat.zero intCommRing)) (f.toFun (Quat.zero intCommRing)) =
        Mat2.add C (f.toFun (Quat.zero intCommRing)) (Mat2.zero C) := by
      rw [← h1, mat2_add_zero]
    exact mat2_ext
      (cr_add_left_cancel C _ _ _ (congrArg Mat2.a11 h2))
      (cr_add_left_cancel C _ _ _ (congrArg Mat2.a12 h2))
      (cr_add_left_cancel C _ _ _ (congrArg Mat2.a21 h2))
      (cr_add_left_cancel C _ _ _ (congrArg Mat2.a22 h2))
  let iZ : Quat intCommRing.R := ⟨(0 : Int), (1 : Int), (0 : Int), (0 : Int)⟩
  let jZ : Quat intCommRing.R := ⟨(0 : Int), (0 : Int), (1 : Int), (0 : Int)⟩
  let I := f.toFun iZ
  let J := f.toFun jZ
  have hI2 : Mat2.add C (Mat2.mul C I I) (Mat2.one C) = Mat2.zero C := by
    have hq : Quat.add intCommRing (Quat.mul intCommRing iZ iZ) (Quat.one intCommRing) =
        Quat.zero intCommRing := rfl
    have := congrArg f.toFun hq
    rw [f.map_add, f.map_mul, f.map_one, hzero] at this
    exact this
  have hJ2 : Mat2.add C (Mat2.mul C J J) (Mat2.one C) = Mat2.zero C := by
    have hq : Quat.add intCommRing (Quat.mul intCommRing jZ jZ) (Quat.one intCommRing) =
        Quat.zero intCommRing := rfl
    have := congrArg f.toFun hq
    rw [f.map_add, f.map_mul, f.map_one, hzero] at this
    exact this
  have hIJ : Mat2.add C (Mat2.mul C I J) (Mat2.mul C J I) = Mat2.zero C := by
    have hq : Quat.add intCommRing (Quat.mul intCommRing iZ jZ) (Quat.mul intCommRing jZ iZ) =
        Quat.zero intCommRing := rfl
    have := congrArg f.toFun hq
    rw [f.map_add, f.map_mul, f.map_mul, hzero] at this
    exact this
  have h1ne : D.one ≠ D.zero := domain_one_ne_zero D
  -- Helper: if M^2 + E = 0 and M.a12 = 0, then (M.a11, 0, 1) is a nontrivial solution
  have hsol_of_b0 : ∀ M : Mat2 D.R,
      Mat2.add C (Mat2.mul C M M) (Mat2.one C) = Mat2.zero C → M.a12 = D.zero →
      ∃ x y z : D.R, z ≠ D.zero ∧
        D.add (D.add (D.mul x x) (D.mul y y)) (D.mul z z) = D.zero := by
    intro M hM hb0
    have h11 := congrArg Mat2.a11 hM
    simp only [Mat2.add, Mat2.mul, Mat2.one, Mat2.zero] at h11
    rw [hb0, cr_zero_mul, cr_add_zero] at h11
    refine ⟨M.a11, D.zero, D.one, h1ne, ?_⟩
    rw [cr_mul_zero, cr_add_zero, D.one_mul]
    exact h11
  -- Helper: if M^2 + E = 0 and tr(M) != 0, then M.a12 = 0
  have hb0_of_tr_ne : ∀ M : Mat2 D.R,
      Mat2.add C (Mat2.mul C M M) (Mat2.one C) = Mat2.zero C →
      D.add M.a11 M.a22 ≠ D.zero → M.a12 = D.zero := by
    intro M hM htr
    have h12 := congrArg Mat2.a12 hM
    simp only [Mat2.add, Mat2.mul, Mat2.one, Mat2.zero] at h12
    rw [cr_add_zero, D.mul_comm M.a11 M.a12, ← D.left_distrib] at h12
    cases D.mul_eq_zero M.a12 (D.add M.a11 M.a22) h12 with
    | inl h => exact h
    | inr h => exact False.elim (htr h)
  -- Case split on trace(I) = 0, trace(J) = 0, and I.a12 = 0
  by_cases htrI : D.add I.a11 I.a22 = D.zero
  · by_cases htrJ : D.add J.a11 J.a22 = D.zero
    · by_cases hb : I.a12 = D.zero
      · exact hsol_of_b0 I hI2 hb
      · -- Main algebraic identity: (b*u - a*v)^2 + v^2 + b^2 = -(b*v)*(2*a*u + b*w + c*v) = 0
        let a := I.a11
        let b := I.a12
        let c := I.a21
        let u := J.a11
        let v := J.a12
        let w := J.a21
        have hI11 : D.add (D.add (D.mul a a) (D.mul b c)) D.one = D.zero := by
          have := congrArg Mat2.a11 hI2
          simp only [Mat2.add, Mat2.mul, Mat2.one, Mat2.zero] at this
          exact this
        have hJ11 : D.add (D.add (D.mul u u) (D.mul v w)) D.one = D.zero := by
          have := congrArg Mat2.a11 hJ2
          simp only [Mat2.add, Mat2.mul, Mat2.one, Mat2.zero] at this
          exact this
        have hIJ11 : D.add (D.add (D.mul a u) (D.mul b w))
            (D.add (D.mul u a) (D.mul v c)) = D.zero := by
          have := congrArg Mat2.a11 hIJ
          simp only [Mat2.add, Mat2.mul, Mat2.zero] at this
          exact this
        -- Derive a^2 + 1 = -(b*c) and u^2 + 1 = -(v*w)
        have ha2 : D.add (D.mul a a) D.one = D.neg (D.mul b c) := by
          apply cr_eq_neg_of_add_eq_zero C
          rw [D.add_assoc, D.add_comm D.one (D.mul b c), ← D.add_assoc]
          exact hI11
        have hu2 : D.add (D.mul u u) D.one = D.neg (D.mul v w) := by
          apply cr_eq_neg_of_add_eq_zero C
          rw [D.add_assoc, D.add_comm D.one (D.mul v w), ← D.add_assoc]
          exact hJ11
        -- Derive (a*u + a*u) + (b*w + c*v) = 0
        have hanti : D.add (D.add (D.mul a u) (D.mul a u))
            (D.add (D.mul b w) (D.mul c v)) = D.zero := by
          rw [← hIJ11, cr_add_four, D.mul_comm u a, D.mul_comm v c]
        -- Witness: x = b*u + (-(a*v)), y = v, z = b
        refine ⟨D.add (D.mul b u) (D.neg (D.mul a v)), v, b, hb, ?_⟩
        -- Expand (b*u - a*v)^2 + v^2 + b^2
        have hexp :
            D.mul (D.add (D.mul b u) (D.neg (D.mul a v)))
                  (D.add (D.mul b u) (D.neg (D.mul a v))) =
            D.add (D.add (D.mul (D.mul b b) (D.mul u u))
                         (D.mul (D.mul a a) (D.mul v v)))
                  (D.neg (D.mul (D.mul b v) (D.add (D.mul a u) (D.mul a u)))) := by
          rw [D.left_distrib, cr_right_distrib, cr_right_distrib,
            cr_neg_mul, cr_mul_neg, cr_neg_mul_neg]
          have hbu2 : D.mul (D.mul b u) (D.mul b u) = D.mul (D.mul b b) (D.mul u u) := by
            rw [D.mul_assoc b u (D.mul b u), ← D.mul_assoc u b u, D.mul_comm u b,
              D.mul_assoc b u u, ← D.mul_assoc b b (D.mul u u)]
          have hav2 : D.mul (D.mul a v) (D.mul a v) = D.mul (D.mul a a) (D.mul v v) := by
            rw [D.mul_assoc a v (D.mul a v), ← D.mul_assoc v a v, D.mul_comm v a,
              D.mul_assoc a v v, ← D.mul_assoc a a (D.mul v v)]
          have hcr1 : D.mul (D.mul b u) (D.mul a v) = D.mul (D.mul b v) (D.mul a u) := by
            rw [D.mul_assoc b u (D.mul a v), D.mul_comm a v, ← D.mul_assoc u v a,
              D.mul_comm u v, D.mul_assoc v u a, ← D.mul_assoc b v (D.mul u a), D.mul_comm u a]
          have hcr2 : D.mul (D.mul a v) (D.mul b u) = D.mul (D.mul b v) (D.mul a u) := by
            rw [D.mul_comm (D.mul a v) (D.mul b u), hcr1]
          rw [hbu2, hav2, hcr1, hcr2, D.left_distrib, cr_neg_add_distrib]
          rw [cr_add_four, D.add_comm (D.neg (D.mul (D.mul b v) (D.mul a u)))
            (D.mul (D.mul a a) (D.mul v v)), cr_add_four]
        -- Now assemble hexp + v^2 + b^2
        have hstep1 :
            D.add (D.add (D.mul (D.mul b b) (D.mul u u)) (D.mul (D.mul a a) (D.mul v v)))
                  (D.add (D.mul v v) (D.mul b b)) =
            D.neg (D.mul (D.mul b v) (D.add (D.mul b w) (D.mul c v))) := by
          rw [D.add_comm (D.mul v v) (D.mul b b), cr_add_four]
          have hb_fac : D.add (D.mul (D.mul b b) (D.mul u u)) (D.mul b b) =
              D.neg (D.mul (D.mul b v) (D.mul b w)) := by
            have h1 : D.add (D.mul (D.mul b b) (D.mul u u)) (D.mul b b) =
                D.mul (D.mul b b) (D.add (D.mul u u) D.one) := by
              rw [D.left_distrib, D.mul_comm (D.mul b b) D.one, D.one_mul]
            rw [h1, hu2, cr_mul_neg]
            congr 1
            calc
              D.mul (D.mul b b) (D.mul v w) = D.mul b (D.mul b (D.mul v w)) := D.mul_assoc b b _
              _ = D.mul b (D.mul (D.mul b v) w) := by rw [← D.mul_assoc b v w]
              _ = D.mul b (D.mul (D.mul v b) w) := by rw [D.mul_comm b v]
              _ = D.mul b (D.mul v (D.mul b w)) := by rw [D.mul_assoc v b w]
              _ = D.mul (D.mul b v) (D.mul b w) := (D.mul_assoc b v _).symm
          have hv_fac : D.add (D.mul (D.mul a a) (D.mul v v)) (D.mul v v) =
              D.neg (D.mul (D.mul b v) (D.mul c v)) := by
            have h1 : D.add (D.mul (D.mul a a) (D.mul v v)) (D.mul v v) =
                D.mul (D.add (D.mul a a) D.one) (D.mul v v) := by
              rw [cr_right_distrib, D.one_mul]
            rw [h1, ha2, cr_neg_mul]
            congr 1
            calc
              D.mul (D.mul b c) (D.mul v v) = D.mul b (D.mul c (D.mul v v)) := D.mul_assoc b c _
              _ = D.mul b (D.mul (D.mul c v) v) := by rw [← D.mul_assoc c v v]
              _ = D.mul b (D.mul (D.mul v c) v) := by rw [D.mul_comm c v]
              _ = D.mul b (D.mul v (D.mul c v)) := by rw [D.mul_assoc v c v]
              _ = D.mul (D.mul b v) (D.mul c v) := (D.mul_assoc b v _).symm
          rw [hb_fac, hv_fac, ← cr_neg_add_distrib, ← D.left_distrib]
        let P := D.add (D.mul (D.mul b b) (D.mul u u)) (D.mul (D.mul a a) (D.mul v v))
        let Q := D.neg (D.mul (D.mul b v) (D.add (D.mul a u) (D.mul a u)))
        rw [hexp]
        change D.add (D.add (D.add P Q) (D.mul v v)) (D.mul b b) = D.zero
        rw [D.add_assoc (D.add P Q), D.add_assoc P Q, D.add_comm Q, ← D.add_assoc P]
        rw [hstep1]
        change D.add (D.neg (D.mul (D.mul b v) (D.add (D.mul b w) (D.mul c v))))
          (D.neg (D.mul (D.mul b v) (D.add (D.mul a u) (D.mul a u)))) = D.zero
        rw [← cr_neg_add_distrib, ← D.left_distrib, D.add_comm, hanti,
          cr_mul_zero, cr_neg_zero]
    · exact hsol_of_b0 J hJ2 (hb0_of_tr_ne J hJ2 htrJ)
  · exact hsol_of_b0 I hI2 (hb0_of_tr_ne I hI2 htrI)

private def orderedFieldToDomain (K : OrderedFieldData) : DomainCharNe2 where
  toCommRingData := K.toCommRingData
  two_ne_zero := fun h => by
    have h2 : K.pos (K.add K.one K.one) := K.pos_add K.one K.one K.pos_one K.pos_one
    rw [h] at h2
    exact K.not_pos_zero h2
  mul_eq_zero := fun a b hab => by
    cases K.pos_trichotomy a with
    | inl ha =>
      have hne : a ≠ K.zero := fun h => K.not_pos_zero (h ▸ ha)
      right
      have h1 := congrArg (fun t => K.mul (K.inv a) t) hab
      rw [← K.mul_assoc, K.mul_comm (K.inv a) a, K.mul_inv a hne, K.one_mul,
        cr_mul_zero K.toCommRingData] at h1
      exact h1
    | inr h =>
      cases h with
      | inl ha0 => exact Or.inl ha0
      | inr hna =>
        have hne : a ≠ K.zero := fun h => by
          rw [h, cr_neg_zero K.toCommRingData] at hna
          exact K.not_pos_zero hna
        right
        have h1 := congrArg (fun t => K.mul (K.inv a) t) hab
        rw [← K.mul_assoc, K.mul_comm (K.inv a) a, K.mul_inv a hne, K.one_mul,
          cr_mul_zero K.toCommRingData] at h1
        exact h1

private theorem orderedField_sq_pos_or_zero (K : OrderedFieldData) (a : K.R) :
    K.pos (K.mul a a) ∨ K.mul a a = K.zero := by
  cases K.pos_trichotomy a with
  | inl ha => exact Or.inl (K.pos_mul a a ha ha)
  | inr h =>
    cases h with
    | inl ha0 =>
      right; rw [ha0, cr_zero_mul K.toCommRingData]
    | inr hna =>
      left
      have hp := K.pos_mul (K.neg a) (K.neg a) hna hna
      rw [cr_neg_mul_neg K.toCommRingData] at hp
      exact hp

private theorem orderedField_no_three_sq (K : OrderedFieldData) (x y z : K.R)
    (hz : z ≠ K.zero)
    (hsum : K.add (K.add (K.mul x x) (K.mul y y)) (K.mul z z) = K.zero) : False := by
  have hzpos : K.pos (K.mul z z) := by
    cases orderedField_sq_pos_or_zero K z with
    | inl hp => exact hp
    | inr h0 =>
      cases (orderedFieldToDomain K).mul_eq_zero z z h0 with
      | inl h => exact False.elim (hz h)
      | inr h => exact False.elim (hz h)
  have hpos_add_nonneg : ∀ u v : K.R, K.pos u → (K.pos v ∨ v = K.zero) → K.pos (K.add u v) := by
    intro u v hu hv
    cases hv with
    | inl hp => exact K.pos_add u v hu hp
    | inr h0 => rw [h0, cr_add_zero K.toCommRingData]; exact hu
  have hxy : K.pos (K.add (K.mul x x) (K.mul y y)) ∨
      K.add (K.mul x x) (K.mul y y) = K.zero := by
    cases orderedField_sq_pos_or_zero K x with
    | inl hxp => exact Or.inl (hpos_add_nonneg _ _ hxp (orderedField_sq_pos_or_zero K y))
    | inr hx0 =>
      rw [hx0, K.zero_add]
      exact orderedField_sq_pos_or_zero K y
  have htot : K.pos (K.add (K.add (K.mul x x) (K.mul y y)) (K.mul z z)) := by
    rw [K.add_comm]
    exact hpos_add_nonneg _ _ hzpos hxy
  rw [hsum] at htot
  exact K.not_pos_zero htot

private def restrictQToZ {C : CommRingData} (f : QuatQToMat2Hom C) : QuatZToMat2Hom C where
  toFun := fun q => f.toFun ⟨(q.q0 : Rat), (q.q1 : Rat), (q.q2 : Rat), (q.q3 : Rat)⟩
  map_one := f.map_one
  map_add := fun (x y : Quat Int) => by
    have h : (⟨(((x.q0 + y.q0 : Int) : Rat)), (((x.q1 + y.q1 : Int) : Rat)),
               (((x.q2 + y.q2 : Int) : Rat)), (((x.q3 + y.q3 : Int) : Rat))⟩ : Quat Rat) =
        Quat.add ratCommRing
          ⟨(x.q0 : Rat), (x.q1 : Rat), (x.q2 : Rat), (x.q3 : Rat)⟩
          ⟨(y.q0 : Rat), (y.q1 : Rat), (y.q2 : Rat), (y.q3 : Rat)⟩ := by
      simp only [Quat.add, ratCommRing, Rat.intCast_add]
    exact (congrArg f.toFun h).trans (f.map_add _ _)
  map_mul := fun (x y : Quat Int) => by
    let m : Quat Int := Quat.mul intCommRing x y
    have h : (⟨(m.q0 : Rat), (m.q1 : Rat), (m.q2 : Rat), (m.q3 : Rat)⟩ : Quat Rat) =
        Quat.mul ratCommRing
          ⟨(x.q0 : Rat), (x.q1 : Rat), (x.q2 : Rat), (x.q3 : Rat)⟩
          ⟨(y.q0 : Rat), (y.q1 : Rat), (y.q2 : Rat), (y.q3 : Rat)⟩ := by
      simp only [m, Quat.mul, intCommRing, ratCommRing,
        Rat.intCast_add, Rat.intCast_neg, Rat.intCast_mul]
    exact (congrArg f.toFun h).trans (f.map_mul _ _)

private theorem orderedField_no_quat_hom (K : OrderedFieldData) :
    ¬ Nonempty (QuatQToMat2Hom K.toCommRingData) := by
  rintro ⟨f⟩
  have ⟨x, y, z, hz, hsum⟩ :=
    domain_obstruction (orderedFieldToDomain K) ⟨restrictQToZ f⟩
  exact orderedField_no_three_sq K x y z hz hsum

private theorem part1_division_and_ordered :
    (∀ x : Quat Rat, x ≠ Quat.zero ratCommRing →
        ∃ y : Quat Rat,
          Quat.mul ratCommRing x y = Quat.one ratCommRing ∧
          Quat.mul ratCommRing y x = Quat.one ratCommRing) ∧
      (∀ (D : DomainCharNe2), Nonempty (QuatZToMat2Hom D.toCommRingData) →
        ∃ x y z : D.R, z ≠ D.zero ∧
          D.add (D.add (D.mul x x) (D.mul y y)) (D.mul z z) = D.zero) ∧
      (∀ (K : OrderedFieldData), ¬ Nonempty (QuatQToMat2Hom K.toCommRingData)) ∧
      ¬ Nonempty (QuatQToMat2Hom ratOrderedField.toCommRingData) :=
  ⟨quat_rat_division, domain_obstruction, orderedField_no_quat_hom,
    orderedField_no_quat_hom ratOrderedField⟩

/-! ### Section 3: Part 2 — 2-Adic Obstruction (`Q_2 = Z_2[1/2]`) -/

private theorem z2_ext {a b : Z2} (h : ∀ n, a.seq n = b.seq n) : a = b := by
  cases a; cases b
  simp only at h
  have : _ = _ := funext h
  cases this
  rfl

private theorem z2_compat_add (a : Z2) (n k : Nat) : a.seq (n + k) % 2 ^ n = a.seq n := by
  induction k with
  | zero => exact Nat.mod_eq_of_lt (a.lt_pow n)
  | succ m ih =>
    have hdvd : 2 ^ n ∣ 2 ^ (n + m) := ⟨2 ^ m, Nat.pow_add 2 n m⟩
    have hstep : a.seq (n + (m + 1)) % 2 ^ (n + m) = a.seq (n + m) := a.compat (n + m)
    rw [← ih, ← hstep, Nat.mod_mod_of_dvd _ hdvd]

private theorem z2_mul_pow2_cancel (k : Nat) (x y : Z2)
    (h : Z2.mul (Z2.ofNat (2 ^ k)) x = Z2.mul (Z2.ofNat (2 ^ k)) y) : x = y := by
  apply z2_ext
  intro n
  have hnk := congrArg (fun z => z.seq (n + k)) h
  simp only [Z2.mul, Z2.ofNat] at hnk
  have hcl : ∀ u, (2 ^ k % 2 ^ (n + k) * u) % 2 ^ (n + k) = (2 ^ k * u) % 2 ^ (n + k) := by
    intro u; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [hcl, hcl] at hnk
  have hpow : 2 ^ (n + k) = 2 ^ k * 2 ^ n := by
    rw [Nat.pow_add, Nat.mul_comm]
  rw [hpow, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hnk
  have hp : 0 < 2 ^ k := Nat.pow_pos (by omega)
  have hmod : x.seq (n + k) % 2 ^ n = y.seq (n + k) % 2 ^ n :=
    Nat.eq_of_mul_eq_mul_left hp hnk
  rw [z2_compat_add x n k, z2_compat_add y n k] at hmod
  exact hmod

private theorem z2_ofNat_pow_mul (m n : Nat) :
    Z2.mul (Z2.ofNat (2 ^ m)) (Z2.ofNat (2 ^ n)) = Z2.ofNat (2 ^ (m + n)) := by
  apply z2_ext
  intro k
  simp only [Z2.mul, Z2.ofNat]
  rw [← Nat.mul_mod, Nat.pow_add]

private theorem q2Rel_refl (p : Z2 × Nat) : Q2Rel p p := rfl

private theorem q2Rel_symm {p q : Z2 × Nat} (h : Q2Rel p q) : Q2Rel q p := h.symm

private theorem q2Rel_trans {p q r : Z2 × Nat} (h1 : Q2Rel p q) (h2 : Q2Rel q r) : Q2Rel p r := by
  show Z2.mul (Z2.ofNat (2 ^ r.2)) p.1 = Z2.mul (Z2.ofNat (2 ^ p.2)) r.1
  have hma : ∀ u v w : Z2, Z2.mul (Z2.mul u v) w = Z2.mul u (Z2.mul v w) := z2CommRing.mul_assoc
  have hmc : ∀ u v : Z2, Z2.mul u v = Z2.mul v u := z2CommRing.mul_comm
  apply z2_mul_pow2_cancel q.2
  calc
    Z2.mul (Z2.ofNat (2 ^ q.2)) (Z2.mul (Z2.ofNat (2 ^ r.2)) p.1)
        = Z2.mul (Z2.ofNat (2 ^ r.2)) (Z2.mul (Z2.ofNat (2 ^ q.2)) p.1) := by
          rw [← hma, hmc (Z2.ofNat (2 ^ q.2)), hma]
    _ = Z2.mul (Z2.ofNat (2 ^ r.2)) (Z2.mul (Z2.ofNat (2 ^ p.2)) q.1) := by rw [h1]
    _ = Z2.mul (Z2.ofNat (2 ^ p.2)) (Z2.mul (Z2.ofNat (2 ^ r.2)) q.1) := by
          rw [← hma, hmc (Z2.ofNat (2 ^ r.2)), hma]
    _ = Z2.mul (Z2.ofNat (2 ^ p.2)) (Z2.mul (Z2.ofNat (2 ^ q.2)) r.1) := by rw [h2]
    _ = Z2.mul (Z2.ofNat (2 ^ q.2)) (Z2.mul (Z2.ofNat (2 ^ p.2)) r.1) := by
          rw [← hma, hmc (Z2.ofNat (2 ^ p.2)), hma]

private theorem q2_exact {p q : Z2 × Nat} (h : Quot.mk Q2Rel p = Quot.mk Q2Rel q) : Q2Rel p q := by
  let P : Q2 → Prop :=
    Quot.lift (fun b => Q2Rel p b)
      (fun b1 b2 hb => propext ⟨fun h1 => q2Rel_trans h1 hb, fun h2 => q2Rel_trans h2 (q2Rel_symm hb)⟩)
  have hp : P (Quot.mk Q2Rel p) := q2Rel_refl p
  rw [h] at hp
  exact hp

private theorem q2_eq_zero_iff (a : Z2 × Nat) :
    Quot.mk Q2Rel a = q2CommRing.zero ↔ a.1 = Z2.zero := by
  constructor
  · intro h
    have hr := q2_exact h
    show a.1 = Z2.zero
    have h1 : Z2.ofNat (2 ^ 0) = Z2.one := rfl
    have h1m : ∀ u : Z2, Z2.mul Z2.one u = u := z2CommRing.one_mul
    have hmz : ∀ u : Z2, Z2.mul u Z2.zero = Z2.zero := cr_mul_zero z2CommRing
    simp only [Q2Rel] at hr
    rw [h1, h1m, hmz] at hr
    exact hr
  · intro h
    apply Quot.sound
    show Z2.mul (Z2.ofNat (2 ^ 0)) a.1 = Z2.mul (Z2.ofNat (2 ^ a.2)) Z2.zero
    have hmz : ∀ u : Z2, Z2.mul u Z2.zero = Z2.zero := cr_mul_zero z2CommRing
    rw [h, hmz, hmz]

private theorem mod8_sq_cases (n : Nat) :
    (n % 2 = 0 ∧ ((n * n) % 8 = 0 ∨ (n * n) % 8 = 4)) ∨
    (n % 2 = 1 ∧ (n * n) % 8 = 1) := by
  have hr : n % 8 < 8 := Nat.mod_lt n (by omega)
  have hsq : (n * n) % 8 = ((n % 8) * (n % 8)) % 8 := by
    rw [Nat.mul_mod]
  have hpar : n % 2 = (n % 8) % 2 := by
    have hdvd : 2 ∣ 8 := ⟨4, rfl⟩
    exact (Nat.mod_mod_of_dvd n hdvd).symm
  rw [hsq, hpar]
  have hcases : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨
      n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 := by omega
  rcases hcases with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

private theorem mod8_three_sq (a b c : Nat)
    (h : (a * a + b * b + c * c) % 8 = 0) :
    a % 2 = 0 ∧ b % 2 = 0 ∧ c % 2 = 0 := by
  have hsum : ((a * a) % 8 + (b * b) % 8 + (c * c) % 8) % 8 = 0 := by
    rw [Nat.add_mod, Nat.add_mod (a * a)] at h
    have h2 : (((a * a) % 8 + (b * b) % 8) % 8 + (c * c) % 8) % 8 =
        ((a * a) % 8 + (b * b) % 8 + (c * c) % 8) % 8 := by
      rw [Nat.add_mod ((a * a) % 8 + (b * b) % 8), Nat.mod_mod, ← Nat.add_mod]
    rw [← h2]
    exact h
  rcases mod8_sq_cases a with ⟨pa, ha⟩ | ⟨_, ha⟩ <;>
  rcases mod8_sq_cases b with ⟨pb, hb⟩ | ⟨_, hb⟩ <;>
  rcases mod8_sq_cases c with ⟨pc, hc⟩ | ⟨_, hc⟩
  · exact ⟨pa, pb, pc⟩
  · rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb, hc] at hsum <;> omega
  · rcases ha with ha | ha <;> rcases hc with hc | hc <;> rw [ha, hb, hc] at hsum <;> omega
  · rcases ha with ha | ha <;> rw [ha, hb, hc] at hsum <;> omega
  · rcases hb with hb | hb <;> rcases hc with hc | hc <;> rw [ha, hb, hc] at hsum <;> omega
  · rcases hb with hb | hb <;> rw [ha, hb, hc] at hsum <;> omega
  · rcases hc with hc | hc <;> rw [ha, hb, hc] at hsum <;> omega
  · rw [ha, hb, hc] at hsum; omega

private theorem nat_three_sq_descent :
    ∀ m u v w : Nat,
      (u * u + v * v + w * w) % 2 ^ (2 * m + 1) = 0 →
      u % 2 ^ m = 0 ∧ v % 2 ^ m = 0 ∧ w % 2 ^ m = 0 := by
  intro m
  induction m with
  | zero =>
    intro u v w _
    exact ⟨Nat.mod_one u, Nat.mod_one v, Nat.mod_one w⟩
  | succ k ih =>
    intro u v w h
    have hpow3 : 2 ^ (2 * (k + 1) + 1) = 8 * 2 ^ (2 * k) := by
      have : 2 * (k + 1) + 1 = 3 + 2 * k := by omega
      rw [this, Nat.pow_add]
    have hmod8 : (u * u + v * v + w * w) % 8 = 0 := by
      have hdvd : 8 ∣ 2 ^ (2 * (k + 1) + 1) := ⟨2 ^ (2 * k), hpow3⟩
      have h1 := Nat.mod_mod_of_dvd (u * u + v * v + w * w) hdvd
      rw [h, Nat.zero_mod] at h1
      exact h1.symm
    have ⟨hu2, hv2, hw2⟩ := mod8_three_sq u v w hmod8
    let u' := u / 2
    let v' := v / 2
    let w' := w / 2
    have hu : u = 2 * u' := by omega
    have hv : v = 2 * v' := by omega
    have hw : w = 2 * w' := by omega
    have h4eq : u * u + v * v + w * w = 4 * (u' * u' + v' * v' + w' * w') := by
      rw [hu, hv, hw]
      have e1 : (2 * u') * (2 * u') = 4 * (u' * u') := by grind
      have e2 : (2 * v') * (2 * v') = 4 * (v' * v') := by grind
      have e3 : (2 * w') * (2 * w') = 4 * (w' * w') := by grind
      rw [e1, e2, e3, ← Nat.mul_add, ← Nat.mul_add]
    have hpow4 : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by
      have : 2 * (k + 1) + 1 = 2 + (2 * k + 1) := by omega
      rw [this, Nat.pow_add]
    rw [h4eq, hpow4, Nat.mul_mod_mul_left] at h
    have h' : (u' * u' + v' * v' + w' * w') % 2 ^ (2 * k + 1) = 0 := by omega
    have ⟨du, dv, dw⟩ := ih u' v' w' h'
    have hpowS : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    refine ⟨?_, ?_, ?_⟩
    · rw [hu, hpowS, Nat.mul_mod_mul_left, du, Nat.mul_zero]
    · rw [hv, hpowS, Nat.mul_mod_mul_left, dv, Nat.mul_zero]
    · rw [hw, hpowS, Nat.mul_mod_mul_left, dw, Nat.mul_zero]

private theorem z2_three_sq_zero (a b c : Z2)
    (h : Z2.add (Z2.add (Z2.mul a a) (Z2.mul b b)) (Z2.mul c c) = Z2.zero) :
    a = Z2.zero ∧ b = Z2.zero ∧ c = Z2.zero := by
  have hcoord : ∀ m, a.seq m = 0 ∧ b.seq m = 0 ∧ c.seq m = 0 := by
    intro m
    let N := 2 * m + 1
    have hN := congrArg (fun z => z.seq N) h
    simp only [Z2.add, Z2.mul, Z2.zero] at hN
    have hsimp : (((a.seq N * a.seq N % 2 ^ N + b.seq N * b.seq N % 2 ^ N) % 2 ^ N) +
        c.seq N * c.seq N % 2 ^ N) % 2 ^ N =
        (a.seq N * a.seq N + b.seq N * b.seq N + c.seq N * c.seq N) % 2 ^ N := by
      simp only [Nat.add_mod, Nat.mod_mod]
    rw [hsimp] at hN
    have ⟨ha, hb, hc⟩ := nat_three_sq_descent m (a.seq N) (b.seq N) (c.seq N) hN
    have hN_eq : N = m + (m + 1) := by omega
    rw [hN_eq, z2_compat_add a m (m + 1)] at ha
    rw [hN_eq, z2_compat_add b m (m + 1)] at hb
    rw [hN_eq, z2_compat_add c m (m + 1)] at hc
    exact ⟨ha, hb, hc⟩
  exact ⟨z2_ext (fun m => (hcoord m).1),
         z2_ext (fun m => (hcoord m).2.1),
         z2_ext (fun m => (hcoord m).2.2)⟩

private theorem q2_three_sq_zero :
    ∀ x y z : Q2,
      q2CommRing.add (q2CommRing.add (q2CommRing.mul x x) (q2CommRing.mul y y))
        (q2CommRing.mul z z) = q2CommRing.zero →
      x = q2CommRing.zero ∧ y = q2CommRing.zero ∧ z = q2CommRing.zero := by
  intro x y z
  refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => Quot.inductionOn z (fun c h => ?_)))
  have hma : ∀ u v w : Z2, Z2.mul (Z2.mul u v) w = Z2.mul u (Z2.mul v w) := z2CommRing.mul_assoc
  have hmc : ∀ u v : Z2, Z2.mul u v = Z2.mul v u := z2CommRing.mul_comm
  have hld : ∀ u v w : Z2, Z2.mul u (Z2.add v w) = Z2.add (Z2.mul u v) (Z2.mul u w) := z2CommRing.left_distrib
  have h0 : (Z2.add
      (Z2.mul (Z2.ofNat (2 ^ (c.2 + c.2)))
        (Z2.add (Z2.mul (Z2.ofNat (2 ^ (b.2 + b.2))) (Z2.mul a.1 a.1))
                (Z2.mul (Z2.ofNat (2 ^ (a.2 + a.2))) (Z2.mul b.1 b.1))))
      (Z2.mul (Z2.ofNat (2 ^ (a.2 + a.2 + (b.2 + b.2)))) (Z2.mul c.1 c.1))) = Z2.zero :=
    (q2_eq_zero_iff _).mp h
  -- Rewrite each term as a square in Z_2
  have hsq : ∀ (k : Nat) (u : Z2),
      Z2.mul (Z2.ofNat (2 ^ (k + k))) (Z2.mul u u) =
        Z2.mul (Z2.mul (Z2.ofNat (2 ^ k)) u) (Z2.mul (Z2.ofNat (2 ^ k)) u) := by
    intro k u
    let p2 := Z2.ofNat (2 ^ k)
    calc
      Z2.mul (Z2.ofNat (2 ^ (k + k))) (Z2.mul u u)
          = Z2.mul (Z2.mul p2 p2) (Z2.mul u u) := by rw [← z2_ofNat_pow_mul k k]
      _ = Z2.mul p2 (Z2.mul p2 (Z2.mul u u)) := hma p2 p2 (Z2.mul u u)
      _ = Z2.mul p2 (Z2.mul (Z2.mul p2 u) u) := by rw [← hma p2 u u]
      _ = Z2.mul p2 (Z2.mul (Z2.mul u p2) u) := by rw [hmc p2 u]
      _ = Z2.mul p2 (Z2.mul u (Z2.mul p2 u)) := by rw [hma u p2 u]
      _ = Z2.mul (Z2.mul p2 u) (Z2.mul p2 u) := (hma p2 u (Z2.mul p2 u)).symm
  have hterm : ∀ (k1 k2 : Nat) (u : Z2),
      Z2.mul (Z2.mul (Z2.ofNat (2 ^ (k1 + k2))) u) (Z2.mul (Z2.ofNat (2 ^ (k1 + k2))) u) =
        Z2.mul (Z2.ofNat (2 ^ (k1 + k1))) (Z2.mul (Z2.ofNat (2 ^ (k2 + k2))) (Z2.mul u u)) := by
    intro k1 k2 u
    rw [← hsq (k1 + k2) u]
    have he : k1 + k2 + (k1 + k2) = k1 + k1 + (k2 + k2) := by omega
    rw [he, ← z2_ofNat_pow_mul (k1 + k1) (k2 + k2), hma]
  have hrew :
      Z2.add (Z2.add
        (Z2.mul (Z2.mul (Z2.ofNat (2 ^ (c.2 + b.2))) a.1)
                (Z2.mul (Z2.ofNat (2 ^ (c.2 + b.2))) a.1))
        (Z2.mul (Z2.mul (Z2.ofNat (2 ^ (c.2 + a.2))) b.1)
                (Z2.mul (Z2.ofNat (2 ^ (c.2 + a.2))) b.1)))
        (Z2.mul (Z2.mul (Z2.ofNat (2 ^ (a.2 + b.2))) c.1)
                (Z2.mul (Z2.ofNat (2 ^ (a.2 + b.2))) c.1)) = Z2.zero := by
    rw [hterm c.2 b.2 a.1, hterm c.2 a.2 b.1, ← hld, ← hsq]
    have he : a.2 + b.2 + (a.2 + b.2) = a.2 + a.2 + (b.2 + b.2) := by omega
    rw [he]
    exact h0
  have ⟨ha, hb, hc⟩ := z2_three_sq_zero _ _ _ hrew
  have hmz : ∀ u : Z2, Z2.mul u Z2.zero = Z2.zero := cr_mul_zero z2CommRing
  have ha0 : a.1 = Z2.zero := z2_mul_pow2_cancel (c.2 + b.2) a.1 Z2.zero (by rw [hmz]; exact ha)
  have hb0 : b.1 = Z2.zero := z2_mul_pow2_cancel (c.2 + a.2) b.1 Z2.zero (by rw [hmz]; exact hb)
  have hc0 : c.1 = Z2.zero := z2_mul_pow2_cancel (a.2 + b.2) c.1 Z2.zero (by rw [hmz]; exact hc)
  exact ⟨(q2_eq_zero_iff a).mpr ha0, (q2_eq_zero_iff b).mpr hb0, (q2_eq_zero_iff c).mpr hc0⟩

private theorem z2_first_nonzero (a : Z2) :
    ∀ n, a.seq n ≠ 0 → ∃ k, a.seq k = 0 ∧ a.seq (k + 1) ≠ 0 := by
  intro n
  induction n with
  | zero =>
    intro h
    have hlt := a.lt_pow 0
    omega
  | succ m ih =>
    intro hm
    by_cases h0 : a.seq m = 0
    · exact ⟨m, h0, hm⟩
    · exact ih h0

private theorem z2_mul_eq_zero (a b : Z2) (h : Z2.mul a b = Z2.zero) :
    a = Z2.zero ∨ b = Z2.zero := by
  -- Constructively: if both a != 0 and b != 0, pick their minimal nonzero coordinates
  by_cases ha : a = Z2.zero
  · exact Or.inl ha
  · by_cases hb : b = Z2.zero
    · exact Or.inr hb
    · exfalso
      have hna : ∃ n, a.seq n ≠ 0 := by
        by_cases hex : ∃ n, a.seq n ≠ 0
        · exact hex
        · exfalso
          apply ha
          apply z2_ext
          intro n
          by_cases hn : a.seq n = 0
          · exact hn
          · exact False.elim (hex ⟨n, hn⟩)
      have hnb : ∃ n, b.seq n ≠ 0 := by
        by_cases hex : ∃ n, b.seq n ≠ 0
        · exact hex
        · exfalso
          apply hb
          apply z2_ext
          intro n
          by_cases hn : b.seq n = 0
          · exact hn
          · exact False.elim (hex ⟨n, hn⟩)
      rcases hna with ⟨na, hna⟩
      rcases hnb with ⟨nb, hnb⟩
      rcases z2_first_nonzero a na hna with ⟨ka, hka0, hka1⟩
      rcases z2_first_nonzero b nb hnb with ⟨kb, hkb0, hkb1⟩
      let M := ka + kb + 1
      have hM := congrArg (fun z => z.seq M) h
      simp only [Z2.mul, Z2.zero] at hM
      -- a.seq M % 2^ka = 0 and a.seq M % 2^(ka+1) = a.seq (ka+1) != 0, so a.seq M = 2^ka * u with u odd
      have hM_a : M = ka + (kb + 1) := by omega
      have ha_div : a.seq M % 2 ^ ka = 0 := by
        rw [hM_a, z2_compat_add a ka (kb + 1), hka0]
      have ha_ndiv : a.seq M % 2 ^ (ka + 1) ≠ 0 := by
        have hM_a1 : M = (ka + 1) + kb := by omega
        rw [hM_a1, z2_compat_add a (ka + 1) kb]
        exact hka1
      have hM_b : M = kb + (ka + 1) := by omega
      have hb_div : b.seq M % 2 ^ kb = 0 := by
        rw [hM_b, z2_compat_add b kb (ka + 1), hkb0]
      have hb_ndiv : b.seq M % 2 ^ (kb + 1) ≠ 0 := by
        have hM_b1 : M = (kb + 1) + ka := by omega
        rw [hM_b1, z2_compat_add b (kb + 1) ka]
        exact hkb1
      let u := a.seq M / 2 ^ ka
      let v := b.seq M / 2 ^ kb
      have hau : a.seq M = 2 ^ ka * u := by
        have := Nat.div_add_mod (a.seq M) (2 ^ ka)
        rw [ha_div, Nat.add_zero] at this
        exact this.symm
      have hbv : b.seq M = 2 ^ kb * v := by
        have := Nat.div_add_mod (b.seq M) (2 ^ kb)
        rw [hb_div, Nat.add_zero] at this
        exact this.symm
      have hu_odd : u % 2 = 1 := by
        by_cases h2 : u % 2 = 0
        · exfalso
          apply ha_ndiv
          rw [hau, Nat.pow_succ, Nat.mul_mod_mul_left, h2, Nat.mul_zero]
        · omega
      have hv_odd : v % 2 = 1 := by
        by_cases h2 : v % 2 = 0
        · exfalso
          apply hb_ndiv
          rw [hbv, Nat.pow_succ, Nat.mul_mod_mul_left, h2, Nat.mul_zero]
        · omega
      have hprod : a.seq M * b.seq M = 2 ^ (ka + kb) * (u * v) := by
        rw [hau, hbv, Nat.pow_add]
        rw [Nat.mul_assoc (2 ^ ka) u (2 ^ kb * v), ← Nat.mul_assoc u (2 ^ kb) v,
          Nat.mul_comm u (2 ^ kb), Nat.mul_assoc (2 ^ kb) u v,
          ← Nat.mul_assoc (2 ^ ka) (2 ^ kb) (u * v)]
      have hpowM : 2 ^ M = 2 ^ (ka + kb) * 2 := Nat.pow_succ 2 (ka + kb)
      rw [hprod, hpowM, Nat.mul_mod_mul_left] at hM
      have huv_odd : (u * v) % 2 = 1 := by
        rw [Nat.mul_mod, hu_odd, hv_odd]
      rw [huv_odd, Nat.mul_one] at hM
      have hpos : 0 < 2 ^ (ka + kb) := Nat.pow_pos (by omega)
      omega

private def q2Domain : DomainCharNe2 where
  toCommRingData := q2CommRing
  two_ne_zero := fun h => by
    have h0 := (q2_eq_zero_iff _).mp h
    have h2 := congrArg (fun z => z.seq 2) h0
    simp only [Z2.add, Z2.mul, Z2.ofNat, Z2.one, Z2.zero] at h2
    omega
  mul_eq_zero := fun x y =>
    Quot.inductionOn x (fun a => Quot.inductionOn y (fun b h => by
      have hab : Z2.mul a.1 b.1 = Z2.zero := (q2_eq_zero_iff (Z2.mul a.1 b.1, a.2 + b.2)).mp h
      cases z2_mul_eq_zero a.1 b.1 hab with
      | inl ha => exact Or.inl ((q2_eq_zero_iff a).mpr ha)
      | inr hb => exact Or.inr ((q2_eq_zero_iff b).mpr hb)))

private theorem q2_no_quat_hom : ¬ Nonempty (QuatQToMat2Hom q2CommRing) := by
  rintro ⟨f⟩
  have ⟨x, y, z, hz, hsum⟩ := domain_obstruction q2Domain ⟨restrictQToZ f⟩
  have ⟨_, _, hz0⟩ := q2_three_sq_zero x y z hsum
  exact hz hz0

private theorem part2_q2_obstruction :
    (∀ x y z : Q2,
        q2CommRing.add (q2CommRing.add (q2CommRing.mul x x) (q2CommRing.mul y y))
          (q2CommRing.mul z z) = q2CommRing.zero →
        x = q2CommRing.zero ∧ y = q2CommRing.zero ∧ z = q2CommRing.zero) ∧
      ¬ Nonempty (QuatQToMat2Hom q2CommRing) :=
  ⟨q2_three_sq_zero, q2_no_quat_hom⟩

/-! ### Section 4: Part 3 — Motivic Cohomology / `Q`-Linear Representation Dimensions -/

private theorem no_quatModQ_1 : ¬ Nonempty (QuatModQ 1) := by
  rintro ⟨M⟩
  let e0 : Fin 1 → Rat := fun _ => 1
  let a : Rat := M.opI e0 ⟨0, by omega⟩
  have heq : M.opI e0 = fun m => a * e0 m := by
    funext m
    have hm : m = ⟨0, by omega⟩ := Fin.ext (by omega)
    rw [hm]
    change M.opI e0 ⟨0, by omega⟩ = a * 1
    grind
  have hsq := M.opI_sq e0 ⟨0, by omega⟩
  rw [heq, M.opI_smul] at hsq
  have hnn := rat_sq_nonneg a
  change a * a = -1 at hsq
  grind

private theorem no_quatModQ_2 : ¬ Nonempty (QuatModQ 2) := by
  rintro ⟨M⟩
  let e0 : Fin 2 → Rat := fun k => if k.1 = 0 then 1 else 0
  let e1 : Fin 2 → Rat := fun k => if k.1 = 1 then 1 else 0
  have hdecomp : ∀ u : Fin 2 → Rat,
      u = fun m => u ⟨0, by omega⟩ * e0 m + u ⟨1, by omega⟩ * e1 m := by
    intro u
    funext m
    have hcases : m.1 = 0 ∨ m.1 = 1 := by omega
    rcases hcases with h | h
    · have hm : m = ⟨0, by omega⟩ := Fin.ext h
      rw [hm]; simp only [e0, e1]; grind
    · have hm : m = ⟨1, by omega⟩ := Fin.ext h
      rw [hm]; simp only [e0, e1]; grind
  let I : Mat2 Rat :=
    ⟨M.opI e0 ⟨0, by omega⟩, M.opI e1 ⟨0, by omega⟩,
     M.opI e0 ⟨1, by omega⟩, M.opI e1 ⟨1, by omega⟩⟩
  let J : Mat2 Rat :=
    ⟨M.opJ e0 ⟨0, by omega⟩, M.opJ e1 ⟨0, by omega⟩,
     M.opJ e0 ⟨1, by omega⟩, M.opJ e1 ⟨1, by omega⟩⟩
  have hopI : ∀ u : Fin 2 → Rat, ∀ k : Fin 2,
      M.opI u k = u ⟨0, by omega⟩ * M.opI e0 k + u ⟨1, by omega⟩ * M.opI e1 k := by
    intro u k
    have h := congrArg (fun v => M.opI v k) (hdecomp u)
    rw [M.opI_add, M.opI_smul, M.opI_smul] at h
    exact h
  have hopJ : ∀ u : Fin 2 → Rat, ∀ k : Fin 2,
      M.opJ u k = u ⟨0, by omega⟩ * M.opJ e0 k + u ⟨1, by omega⟩ * M.opJ e1 k := by
    intro u k
    have h := congrArg (fun v => M.opJ v k) (hdecomp u)
    rw [M.opJ_add, M.opJ_smul, M.opJ_smul] at h
    exact h
  have hI2 : Mat2.mul ratCommRing I I = Mat2.neg ratCommRing (Mat2.one ratCommRing) := by
    have h00 := M.opI_sq e0 ⟨0, by omega⟩
    have h10 := M.opI_sq e0 ⟨1, by omega⟩
    have h01 := M.opI_sq e1 ⟨0, by omega⟩
    have h11 := M.opI_sq e1 ⟨1, by omega⟩
    rw [hopI] at h00 h10 h01 h11
    apply mat2_ext <;> simp only [Mat2.mul, Mat2.neg, Mat2.one, ratCommRing, I] <;>
      simp only [e0, e1] at h00 h10 h01 h11 <;> grind
  have hJ2 : Mat2.mul ratCommRing J J = Mat2.neg ratCommRing (Mat2.one ratCommRing) := by
    have h00 := M.opJ_sq e0 ⟨0, by omega⟩
    have h10 := M.opJ_sq e0 ⟨1, by omega⟩
    have h01 := M.opJ_sq e1 ⟨0, by omega⟩
    have h11 := M.opJ_sq e1 ⟨1, by omega⟩
    rw [hopJ] at h00 h10 h01 h11
    apply mat2_ext <;> simp only [Mat2.mul, Mat2.neg, Mat2.one, ratCommRing, J] <;>
      simp only [e0, e1] at h00 h10 h01 h11 <;> grind
  have hIJ : Mat2.add ratCommRing (Mat2.mul ratCommRing I J) (Mat2.mul ratCommRing J I) =
      Mat2.zero ratCommRing := by
    have h00 := M.opIJ_anti e0 ⟨0, by omega⟩
    have h10 := M.opIJ_anti e0 ⟨1, by omega⟩
    have h01 := M.opIJ_anti e1 ⟨0, by omega⟩
    have h11 := M.opIJ_anti e1 ⟨1, by omega⟩
    rw [hopI (M.opJ e0), hopJ (M.opI e0)] at h00 h10
    rw [hopI (M.opJ e1), hopJ (M.opI e1)] at h01 h11
    apply mat2_ext <;> simp only [Mat2.add, Mat2.mul, Mat2.zero, ratCommRing, I, J] <;> grind
  let f : QuatQToMat2Hom ratOrderedField.toCommRingData := {
    toFun := quatLinearMap ratCommRing I J
    map_one := quatLinearMap_one ratCommRing I J
    map_add := quatLinearMap_add ratCommRing I J
    map_mul := quatLinearMap_mul ratCommRing I J hI2 hJ2 hIJ
  }
  exact orderedField_no_quat_hom ratOrderedField ⟨f⟩

private def det3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Rat) : Rat :=
  a00 * (a11 * a22 - a12 * a21) -
  a01 * (a10 * a22 - a12 * a20) +
  a02 * (a10 * a21 - a11 * a20)

private theorem det3_sq_eq (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Rat) :
    det3
      (a00 * a00 + a01 * a10 + a02 * a20)
      (a00 * a01 + a01 * a11 + a02 * a21)
      (a00 * a02 + a01 * a12 + a02 * a22)
      (a10 * a00 + a11 * a10 + a12 * a20)
      (a10 * a01 + a11 * a11 + a12 * a21)
      (a10 * a02 + a11 * a12 + a12 * a22)
      (a20 * a00 + a21 * a10 + a22 * a20)
      (a20 * a01 + a21 * a11 + a22 * a21)
      (a20 * a02 + a21 * a12 + a22 * a22) =
    det3 a00 a01 a02 a10 a11 a12 a20 a21 a22 *
    det3 a00 a01 a02 a10 a11 a12 a20 a21 a22 := by
  -- Use the 3x3 cross-product / adjugate identity:
  -- For rows r0, r1, r2 of A and columns c0, c1, c2 of A:
  -- det(A^2) = det(A) * det(A) via cofactor expansion of minors of A*A.
  let c00 := a11 * a22 - a12 * a21
  let c01 := a12 * a20 - a10 * a22
  let c02 := a10 * a21 - a11 * a20
  let c10 := a02 * a21 - a01 * a22
  let c11 := a00 * a22 - a02 * a20
  let c12 := a01 * a20 - a00 * a21
  let c20 := a01 * a12 - a02 * a11
  let c21 := a02 * a10 - a00 * a12
  let c22 := a00 * a11 - a01 * a10
  have m0 :
      (a10 * a01 + a11 * a11 + a12 * a21) * (a20 * a02 + a21 * a12 + a22 * a22) -
      (a10 * a02 + a11 * a12 + a12 * a22) * (a20 * a01 + a21 * a11 + a22 * a21) =
      c00 * c00 + c01 * c10 + c02 * c20 := by grind
  have m1 :
      (a10 * a00 + a11 * a10 + a12 * a20) * (a20 * a02 + a21 * a12 + a22 * a22) -
      (a10 * a02 + a11 * a12 + a12 * a22) * (a20 * a00 + a21 * a10 + a22 * a20) =
      -(c00 * c01 + c01 * c11 + c02 * c21) := by grind
  have m2 :
      (a10 * a00 + a11 * a10 + a12 * a20) * (a20 * a01 + a21 * a11 + a22 * a21) -
      (a10 * a01 + a11 * a11 + a12 * a21) * (a20 * a00 + a21 * a10 + a22 * a20) =
      c00 * c02 + c01 * c12 + c02 * c22 := by grind
  have hd : det3 a00 a01 a02 a10 a11 a12 a20 a21 a22 =
      a00 * c00 + a01 * c01 + a02 * c02 := by
    simp only [det3, c00, c01, c02]; grind
  have hrow0 : a00 * c00 + a01 * c01 + a02 * c02 = det3 a00 a01 a02 a10 a11 a12 a20 a21 a22 :=
    hd.symm
  have hrow1 : a00 * c10 + a01 * c11 + a02 * c12 = 0 := by grind
  have hrow2 : a00 * c20 + a01 * c21 + a02 * c22 = 0 := by grind
  have hrow10 : a10 * c00 + a11 * c01 + a12 * c02 = 0 := by grind
  have hrow11 : a10 * c10 + a11 * c11 + a12 * c12 = det3 a00 a01 a02 a10 a11 a12 a20 a21 a22 := by
    simp only [det3, c10, c11, c12]; grind
  have hrow12 : a10 * c20 + a11 * c21 + a12 * c22 = 0 := by grind
  have hrow20 : a20 * c00 + a21 * c01 + a22 * c02 = 0 := by grind
  have hrow21 : a20 * c10 + a21 * c11 + a22 * c12 = 0 := by grind
  have hrow22 : a20 * c20 + a21 * c21 + a22 * c22 = det3 a00 a01 a02 a10 a11 a12 a20 a21 a22 := by
    simp only [det3, c20, c21, c22]; grind
  unfold det3
  rw [m0, m1, m2]
  grind

private theorem no_quatModQ_3 : ¬ Nonempty (QuatModQ 3) := by
  rintro ⟨M⟩
  let e0 : Fin 3 → Rat := fun k => if k.1 = 0 then 1 else 0
  let e1 : Fin 3 → Rat := fun k => if k.1 = 1 then 1 else 0
  let e2 : Fin 3 → Rat := fun k => if k.1 = 2 then 1 else 0
  have hdecomp : ∀ u : Fin 3 → Rat,
      u = fun m => (u ⟨0, by omega⟩ * e0 m + u ⟨1, by omega⟩ * e1 m) +
        u ⟨2, by omega⟩ * e2 m := by
    intro u
    funext m
    have hcases : m.1 = 0 ∨ m.1 = 1 ∨ m.1 = 2 := by omega
    rcases hcases with h | h | h
    · have hm : m = ⟨0, by omega⟩ := Fin.ext h
      rw [hm]; simp only [e0, e1, e2]; grind
    · have hm : m = ⟨1, by omega⟩ := Fin.ext h
      rw [hm]; simp only [e0, e1, e2]; grind
    · have hm : m = ⟨2, by omega⟩ := Fin.ext h
      rw [hm]; simp only [e0, e1, e2]; grind
  have hopI : ∀ u : Fin 3 → Rat, ∀ k : Fin 3,
      M.opI u k = (u ⟨0, by omega⟩ * M.opI e0 k + u ⟨1, by omega⟩ * M.opI e1 k) +
        u ⟨2, by omega⟩ * M.opI e2 k := by
    intro u k
    have h := congrArg (fun v => M.opI v k) (hdecomp u)
    rw [M.opI_add, M.opI_add, M.opI_smul, M.opI_smul, M.opI_smul] at h
    exact h
  let a00 := M.opI e0 ⟨0, by omega⟩
  let a10 := M.opI e0 ⟨1, by omega⟩
  let a20 := M.opI e0 ⟨2, by omega⟩
  let a01 := M.opI e1 ⟨0, by omega⟩
  let a11 := M.opI e1 ⟨1, by omega⟩
  let a21 := M.opI e1 ⟨2, by omega⟩
  let a02 := M.opI e2 ⟨0, by omega⟩
  let a12 := M.opI e2 ⟨1, by omega⟩
  let a22 := M.opI e2 ⟨2, by omega⟩
  have h00 : a00 * a00 + a01 * a10 + a02 * a20 = -1 := by
    have h := M.opI_sq e0 ⟨0, by omega⟩; rw [hopI] at h; simp only [e0] at h; grind
  have h10 : a10 * a00 + a11 * a10 + a12 * a20 = 0 := by
    have h := M.opI_sq e0 ⟨1, by omega⟩; rw [hopI] at h; simp only [e0] at h; grind
  have h20 : a20 * a00 + a21 * a10 + a22 * a20 = 0 := by
    have h := M.opI_sq e0 ⟨2, by omega⟩; rw [hopI] at h; simp only [e0] at h; grind
  have h01 : a00 * a01 + a01 * a11 + a02 * a21 = 0 := by
    have h := M.opI_sq e1 ⟨0, by omega⟩; rw [hopI] at h; simp only [e1] at h; grind
  have h11 : a10 * a01 + a11 * a11 + a12 * a21 = -1 := by
    have h := M.opI_sq e1 ⟨1, by omega⟩; rw [hopI] at h; simp only [e1] at h; grind
  have h21 : a20 * a01 + a21 * a11 + a22 * a21 = 0 := by
    have h := M.opI_sq e1 ⟨2, by omega⟩; rw [hopI] at h; simp only [e1] at h; grind
  have h02 : a00 * a02 + a01 * a12 + a02 * a22 = 0 := by
    have h := M.opI_sq e2 ⟨0, by omega⟩; rw [hopI] at h; simp only [e2] at h; grind
  have h12 : a10 * a02 + a11 * a12 + a12 * a22 = 0 := by
    have h := M.opI_sq e2 ⟨1, by omega⟩; rw [hopI] at h; simp only [e2] at h; grind
  have h22 : a20 * a02 + a21 * a12 + a22 * a22 = -1 := by
    have h := M.opI_sq e2 ⟨2, by omega⟩; rw [hopI] at h; simp only [e2] at h; grind
  have hdet := det3_sq_eq a00 a01 a02 a10 a11 a12 a20 a21 a22
  rw [h00, h01, h02, h10, h11, h12, h20, h21, h22] at hdet
  have hneg1 : det3 (-1) 0 0 0 (-1) 0 0 0 (-1) = -1 := by unfold det3; grind
  rw [hneg1] at hdet
  have hnn := rat_sq_nonneg (det3 a00 a01 a02 a10 a11 a12 a20 a21 a22)
  grind

private def quatModQ4 : QuatModQ 4 where
  opI := fun u k =>
    match k.1 with
    | 0 => -u ⟨1, by omega⟩
    | 1 => u ⟨0, by omega⟩
    | 2 => -u ⟨3, by omega⟩
    | _ => u ⟨2, by omega⟩
  opJ := fun u k =>
    match k.1 with
    | 0 => -u ⟨2, by omega⟩
    | 1 => u ⟨3, by omega⟩
    | 2 => u ⟨0, by omega⟩
    | _ => -u ⟨1, by omega⟩
  opI_add := fun u v k => by
    have h : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 ∨ k.1 = 3 := by omega
    rcases h with h | h | h | h <;> simp only [h] <;> grind
  opI_smul := fun c u k => by
    have h : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 ∨ k.1 = 3 := by omega
    rcases h with h | h | h | h <;> simp only [h] <;> grind
  opJ_add := fun u v k => by
    have h : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 ∨ k.1 = 3 := by omega
    rcases h with h | h | h | h <;> simp only [h] <;> grind
  opJ_smul := fun c u k => by
    have h : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 ∨ k.1 = 3 := by omega
    rcases h with h | h | h | h <;> simp only [h] <;> grind
  opI_sq := fun u k => by
    have h : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 ∨ k.1 = 3 := by omega
    rcases h with h | h | h | h
    · have hk : k = ⟨0, by omega⟩ := Fin.ext h; rw [hk]; simp only
    · have hk : k = ⟨1, by omega⟩ := Fin.ext h; rw [hk]; simp only
    · have hk : k = ⟨2, by omega⟩ := Fin.ext h; rw [hk]; simp only
    · have hk : k = ⟨3, by omega⟩ := Fin.ext h; rw [hk]; simp only
  opJ_sq := fun u k => by
    have h : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 ∨ k.1 = 3 := by omega
    rcases h with h | h | h | h
    · have hk : k = ⟨0, by omega⟩ := Fin.ext h; rw [hk]; simp only
    · have hk : k = ⟨1, by omega⟩ := Fin.ext h; rw [hk]; simp only
    · have hk : k = ⟨2, by omega⟩ := Fin.ext h; rw [hk]; simp only
    · have hk : k = ⟨3, by omega⟩ := Fin.ext h; rw [hk]; simp only
  opIJ_anti := fun u k => by
    have h : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 ∨ k.1 = 3 := by omega
    rcases h with h | h | h | h <;> simp only [h] <;> grind

private theorem part3_motivic_dimensions :
    ¬ Nonempty (QuatModQ 1) ∧
      ¬ Nonempty (QuatModQ 2) ∧
      ¬ Nonempty (QuatModQ 3) ∧
      Nonempty (QuatModQ 4) :=
  ⟨no_quatModQ_1, no_quatModQ_2, no_quatModQ_3, ⟨quatModQ4⟩⟩

/-! ### Section 5: Part 4 — Crystalline Resolution over `Q(omega)` and `W(F_4)[1/2] = Q_2(omega)` -/

private def adjOmegaQuatIso (C : CommRingData) (half : C.R)
    (hhalf : C.add half half = C.one) : QuatMat2Iso (adjOmegaRing C) := by
  let A := adjOmegaRing C
  let w : A.R := (C.zero, C.one)
  let w1 : A.R := (C.one, C.one)
  let hA : A.R := (half, C.zero)
  have h2half : A.add hA hA = A.one :=
    Prod.ext hhalf (C.zero_add C.zero)
  have hhalf_double : ∀ u : A.R, A.mul hA (A.add u u) = u := by
    intro u
    rw [A.left_distrib, ← cr_right_distrib A hA hA u, h2half, A.one_mul]
  -- Key relation in C[omega]/(omega^2 + omega + 1): (omega + 1)^2 + omega^2 = -1
  have hsq_rel : A.add (A.mul w1 w1) (A.mul w w) = A.neg A.one := by
    apply Prod.ext
    · show C.add (C.add (C.mul C.one C.one) (C.neg (C.mul C.one C.one)))
            (C.add (C.mul C.zero C.zero) (C.neg (C.mul C.one C.one))) = C.neg C.one
      rw [C.one_mul, C.add_neg, C.zero_add, cr_mul_zero, C.zero_add]
    · show C.add
            (C.add (C.add (C.mul C.one C.one) (C.mul C.one C.one)) (C.neg (C.mul C.one C.one)))
            (C.add (C.add (C.mul C.zero C.one) (C.mul C.one C.zero)) (C.neg (C.mul C.one C.one))) =
          C.neg C.zero
      rw [C.one_mul, cr_zero_mul, cr_mul_zero, C.zero_add, C.zero_add,
        C.add_assoc (C.add C.one C.one), ← cr_neg_add_distrib, C.add_neg, cr_neg_zero]
  let I : Mat2 A.R := ⟨A.zero, A.neg A.one, A.one, A.zero⟩
  let J : Mat2 A.R := ⟨w1, w, w, A.neg w1⟩
  have hI2 : Mat2.mul A I I = Mat2.neg A (Mat2.one A) := by
    apply mat2_ext <;> simp only [Mat2.mul, Mat2.neg, Mat2.one, I]
    · rw [cr_zero_mul, cr_neg_mul, A.one_mul, A.zero_add]
    · rw [cr_zero_mul, cr_mul_zero, A.zero_add, cr_neg_zero]
    · rw [cr_mul_zero, cr_zero_mul, A.zero_add, cr_neg_zero]
    · rw [cr_mul_neg, A.one_mul, cr_zero_mul, cr_add_zero]
  have hJ2 : Mat2.mul A J J = Mat2.neg A (Mat2.one A) := by
    apply mat2_ext <;> simp only [Mat2.mul, Mat2.neg, Mat2.one, J]
    · exact hsq_rel
    · rw [cr_mul_neg, A.mul_comm w1 w, A.add_neg, cr_neg_zero]
    · rw [cr_neg_mul, A.mul_comm w1 w, A.add_neg, cr_neg_zero]
    · rw [cr_neg_mul_neg, A.add_comm, hsq_rel]
  have hIJ : Mat2.add A (Mat2.mul A I J) (Mat2.mul A J I) = Mat2.zero A := by
    apply mat2_ext <;> simp only [Mat2.add, Mat2.mul, Mat2.zero, I, J]
    · rw [cr_zero_mul, cr_neg_mul, A.one_mul, A.zero_add,
        cr_mul_zero, cr_mul_one, A.zero_add, cr_neg_add]
    · rw [cr_zero_mul, cr_neg_mul_neg, A.one_mul, A.zero_add,
        cr_mul_neg, cr_mul_one, cr_mul_zero, cr_add_zero, A.add_neg]
    · rw [A.one_mul, cr_zero_mul, cr_add_zero,
        cr_mul_zero, cr_neg_mul, cr_mul_one, A.zero_add, A.add_neg]
    · rw [A.one_mul, cr_zero_mul, cr_add_zero,
        cr_mul_neg, cr_mul_one, cr_mul_zero, cr_add_zero, A.add_neg]
  have hK : Mat2.mul A I J = ⟨A.neg w, w1, w1, w⟩ := by
    apply mat2_ext <;> simp only [Mat2.mul, I, J]
    · rw [cr_zero_mul, cr_neg_mul, A.one_mul, A.zero_add]
    · rw [cr_zero_mul, cr_neg_mul_neg, A.one_mul, A.zero_add]
    · rw [A.one_mul, cr_zero_mul, cr_add_zero]
    · rw [A.one_mul, cr_zero_mul, cr_add_zero]
  let invF : Mat2 A.R → Quat A.R := fun M =>
    let q0 := A.mul hA (A.add M.a11 M.a22)
    let q1 := A.mul hA (A.add M.a21 (A.neg M.a12))
    let d1 := A.mul hA (A.add M.a11 (A.neg M.a22))
    let d2 := A.mul hA (A.add M.a12 M.a21)
    let q2 := A.neg (A.add (A.mul w1 d1) (A.mul w d2))
    let q3 := A.add (A.mul w d1) (A.neg (A.mul w1 d2))
    ⟨q0, q1, q2, q3⟩
  -- Helper: exact coordinates of quatLinearMap A I J x
  have hcoord : ∀ x : Quat A.R,
      quatLinearMap A I J x =
        ⟨A.add x.q0 (A.add (A.mul x.q2 w1) (A.neg (A.mul x.q3 w))),
         A.add (A.neg x.q1) (A.add (A.mul x.q2 w) (A.mul x.q3 w1)),
         A.add x.q1 (A.add (A.mul x.q2 w) (A.mul x.q3 w1)),
         A.add x.q0 (A.neg (A.add (A.mul x.q2 w1) (A.neg (A.mul x.q3 w))))⟩ := by
    intro x
    apply mat2_ext
    · simp only [quatLinearMap, hK, Mat2.add, Mat2.smul, Mat2.one, I, J]
      rw [cr_mul_one, cr_mul_zero, cr_add_zero, cr_mul_neg]
    · simp only [quatLinearMap, hK, Mat2.add, Mat2.smul, Mat2.one, I, J]
      rw [cr_mul_zero, cr_mul_neg, cr_mul_one, A.zero_add]
    · simp only [quatLinearMap, hK, Mat2.add, Mat2.smul, Mat2.one, I, J]
      rw [cr_mul_zero, cr_mul_one, A.zero_add]
    · simp only [quatLinearMap, hK, Mat2.add, Mat2.smul, Mat2.one, I, J]
      rw [cr_mul_one, cr_mul_zero, cr_add_zero, cr_mul_neg,
        cr_neg_add_distrib, cr_neg_neg]
  exact {
    toFun := quatLinearMap A I J
    invFun := invF
    left_inv := fun x => by
      rw [hcoord x]
      simp only [invF]
      let S := A.add (A.mul x.q2 w1) (A.neg (A.mul x.q3 w))
      let T := A.add (A.mul x.q2 w) (A.mul x.q3 w1)
      have h0 : A.mul hA (A.add (A.add x.q0 S) (A.add x.q0 (A.neg S))) = x.q0 := by
        rw [cr_add_four, A.add_neg, cr_add_zero, hhalf_double]
      have h1 : A.mul hA (A.add (A.add x.q1 T) (A.neg (A.add (A.neg x.q1) T))) = x.q1 := by
        rw [cr_neg_add_distrib, cr_neg_neg, cr_add_four, A.add_neg, cr_add_zero, hhalf_double]
      have hd1 : A.mul hA (A.add (A.add x.q0 S) (A.neg (A.add x.q0 (A.neg S)))) = S := by
        rw [cr_neg_add_distrib, cr_neg_neg, cr_add_four, A.add_neg, A.zero_add, hhalf_double]
      have hd2 : A.mul hA (A.add (A.add (A.neg x.q1) T) (A.add x.q1 T)) = T := by
        rw [cr_add_four, cr_neg_add, A.zero_add, hhalf_double]
      have h2 : A.neg (A.add (A.mul w1 S) (A.mul w T)) = x.q2 := by
        show A.neg (A.add (A.mul w1 (A.add (A.mul x.q2 w1) (A.neg (A.mul x.q3 w))))
                          (A.mul w (A.add (A.mul x.q2 w) (A.mul x.q3 w1)))) = x.q2
        rw [A.left_distrib, A.left_distrib, cr_mul_neg, cr_add_four]
        have hc2 : A.add (A.mul w1 (A.mul x.q2 w1)) (A.mul w (A.mul x.q2 w)) = A.neg x.q2 := by
          have ha : A.mul w1 (A.mul x.q2 w1) = A.mul x.q2 (A.mul w1 w1) := by
            rw [← A.mul_assoc, A.mul_comm w1 x.q2, A.mul_assoc]
          have hb : A.mul w (A.mul x.q2 w) = A.mul x.q2 (A.mul w w) := by
            rw [← A.mul_assoc, A.mul_comm w x.q2, A.mul_assoc]
          rw [ha, hb, ← A.left_distrib, hsq_rel, cr_mul_neg, cr_mul_one]
        have hc3 : A.add (A.neg (A.mul w1 (A.mul x.q3 w))) (A.mul w (A.mul x.q3 w1)) = A.zero := by
          have heq : A.mul w1 (A.mul x.q3 w) = A.mul w (A.mul x.q3 w1) := by
            rw [← A.mul_assoc, A.mul_comm w1 x.q3, A.mul_assoc, A.mul_comm w1 w,
              ← A.mul_assoc, A.mul_comm x.q3 w, A.mul_assoc]
          rw [heq, cr_neg_add]
        rw [hc2, hc3, cr_add_zero, cr_neg_neg]
      have h3 : A.add (A.mul w S) (A.neg (A.mul w1 T)) = x.q3 := by
        show A.add (A.mul w (A.add (A.mul x.q2 w1) (A.neg (A.mul x.q3 w))))
                   (A.neg (A.mul w1 (A.add (A.mul x.q2 w) (A.mul x.q3 w1)))) = x.q3
        rw [A.left_distrib, A.left_distrib, cr_mul_neg, cr_neg_add_distrib, cr_add_four]
        have hc2 : A.add (A.mul w (A.mul x.q2 w1)) (A.neg (A.mul w1 (A.mul x.q2 w))) = A.zero := by
          have heq : A.mul w (A.mul x.q2 w1) = A.mul w1 (A.mul x.q2 w) := by
            rw [← A.mul_assoc, A.mul_comm w x.q2, A.mul_assoc, A.mul_comm w w1,
              ← A.mul_assoc, A.mul_comm x.q2 w1, A.mul_assoc]
          rw [heq, A.add_neg]
        have hc3 : A.add (A.neg (A.mul w (A.mul x.q3 w))) (A.neg (A.mul w1 (A.mul x.q3 w1))) =
            x.q3 := by
          have ha : A.mul w (A.mul x.q3 w) = A.mul x.q3 (A.mul w w) := by
            rw [← A.mul_assoc, A.mul_comm w x.q3, A.mul_assoc]
          have hb : A.mul w1 (A.mul x.q3 w1) = A.mul x.q3 (A.mul w1 w1) := by
            rw [← A.mul_assoc, A.mul_comm w1 x.q3, A.mul_assoc]
          rw [← cr_neg_add_distrib, ha, hb, ← A.left_distrib,
            A.add_comm (A.mul w w), hsq_rel, cr_mul_neg, cr_mul_one, cr_neg_neg]
        rw [hc2, hc3, A.zero_add]
      have hq2 : A.neg (A.add (A.mul w1 (A.mul hA (A.add (A.add x.q0 S) (A.neg (A.add x.q0 (A.neg S))))))
          (A.mul w (A.mul hA (A.add (A.add (A.neg x.q1) T) (A.add x.q1 T))))) = x.q2 := by
        rw [hd1, hd2]; exact h2
      have hq3 : A.add (A.mul w (A.mul hA (A.add (A.add x.q0 S) (A.neg (A.add x.q0 (A.neg S))))))
          (A.neg (A.mul w1 (A.mul hA (A.add (A.add (A.neg x.q1) T) (A.add x.q1 T))))) = x.q3 := by
        rw [hd1, hd2]; exact h3
      cases x with
      | mk q0 q1 q2 q3 =>
        simp only at h0 h1 hq2 hq3
        rw [h0, h1, hq2, hq3]
    right_inv := fun M => by
      rw [hcoord (invF M)]
      simp only [invF]
      let d1 := A.mul hA (A.add M.a11 (A.neg M.a22))
      let d2 := A.mul hA (A.add M.a12 M.a21)
      let q2 := A.neg (A.add (A.mul w1 d1) (A.mul w d2))
      let q3 := A.add (A.mul w d1) (A.neg (A.mul w1 d2))
      have hS : A.add (A.mul q2 w1) (A.neg (A.mul q3 w)) = d1 := by
        show A.add (A.mul (A.neg (A.add (A.mul w1 d1) (A.mul w d2))) w1)
                   (A.neg (A.mul (A.add (A.mul w d1) (A.neg (A.mul w1 d2))) w)) = d1
        rw [cr_neg_mul, cr_right_distrib, cr_right_distrib, cr_neg_mul,
          cr_neg_add_distrib, cr_neg_add_distrib, cr_neg_neg, cr_add_four]
        have hc1 : A.add (A.neg (A.mul (A.mul w1 d1) w1)) (A.neg (A.mul (A.mul w d1) w)) = d1 := by
          have ha : A.mul (A.mul w1 d1) w1 = A.mul (A.mul w1 w1) d1 := by
            rw [A.mul_comm (A.mul w1 d1) w1, ← A.mul_assoc]
          have hb : A.mul (A.mul w d1) w = A.mul (A.mul w w) d1 := by
            rw [A.mul_comm (A.mul w d1) w, ← A.mul_assoc]
          rw [← cr_neg_add_distrib, ha, hb, ← cr_right_distrib,
            hsq_rel, cr_neg_mul, A.one_mul, cr_neg_neg]
        have hc2 : A.add (A.neg (A.mul (A.mul w d2) w1)) (A.mul (A.mul w1 d2) w) = A.zero := by
          have heq : A.mul (A.mul w d2) w1 = A.mul (A.mul w1 d2) w := by
            rw [A.mul_assoc, A.mul_comm d2 w1, ← A.mul_assoc, A.mul_comm w w1,
              A.mul_assoc, A.mul_comm w d2, ← A.mul_assoc]
          rw [heq, cr_neg_add]
        rw [hc1, hc2, cr_add_zero]
      have hT : A.add (A.mul q2 w) (A.mul q3 w1) = d2 := by
        show A.add (A.mul (A.neg (A.add (A.mul w1 d1) (A.mul w d2))) w)
                   (A.mul (A.add (A.mul w d1) (A.neg (A.mul w1 d2))) w1) = d2
        rw [cr_neg_mul, cr_right_distrib, cr_right_distrib, cr_neg_mul,
          cr_neg_add_distrib, cr_add_four]
        have hc1 : A.add (A.neg (A.mul (A.mul w1 d1) w)) (A.mul (A.mul w d1) w1) = A.zero := by
          have heq : A.mul (A.mul w1 d1) w = A.mul (A.mul w d1) w1 := by
            rw [A.mul_assoc, A.mul_comm d1 w, ← A.mul_assoc, A.mul_comm w1 w,
              A.mul_assoc, A.mul_comm w1 d1, ← A.mul_assoc]
          rw [heq, cr_neg_add]
        have hc2 : A.add (A.neg (A.mul (A.mul w d2) w)) (A.neg (A.mul (A.mul w1 d2) w1)) = d2 := by
          have ha : A.mul (A.mul w d2) w = A.mul (A.mul w w) d2 := by
            rw [A.mul_comm (A.mul w d2) w, ← A.mul_assoc]
          have hb : A.mul (A.mul w1 d2) w1 = A.mul (A.mul w1 w1) d2 := by
            rw [A.mul_comm (A.mul w1 d2) w1, ← A.mul_assoc]
          rw [← cr_neg_add_distrib, ha, hb, ← cr_right_distrib,
            A.add_comm (A.mul w w), hsq_rel, cr_neg_mul, A.one_mul, cr_neg_neg]
        rw [hc1, hc2, A.zero_add]
      apply mat2_ext
      · change A.add (A.mul hA (A.add M.a11 M.a22)) (A.add (A.mul q2 w1) (A.neg (A.mul q3 w))) = M.a11
        rw [hS]
        show A.add (A.mul hA (A.add M.a11 M.a22)) (A.mul hA (A.add M.a11 (A.neg M.a22))) = M.a11
        rw [← A.left_distrib, cr_add_four, A.add_neg, cr_add_zero, hhalf_double]
      · change A.add (A.neg (A.mul hA (A.add M.a21 (A.neg M.a12))))
            (A.add (A.mul q2 w) (A.mul q3 w1)) = M.a12
        rw [hT]
        show A.add (A.neg (A.mul hA (A.add M.a21 (A.neg M.a12))))
            (A.mul hA (A.add M.a12 M.a21)) = M.a12
        rw [← cr_mul_neg, ← A.left_distrib, cr_neg_add_distrib, cr_neg_neg,
          A.add_comm (A.neg M.a21) M.a12, cr_add_four, cr_neg_add, cr_add_zero, hhalf_double]
      · change A.add (A.mul hA (A.add M.a21 (A.neg M.a12)))
            (A.add (A.mul q2 w) (A.mul q3 w1)) = M.a21
        rw [hT]
        show A.add (A.mul hA (A.add M.a21 (A.neg M.a12)))
            (A.mul hA (A.add M.a12 M.a21)) = M.a21
        rw [← A.left_distrib, A.add_comm M.a12 M.a21, cr_add_four, cr_neg_add,
          cr_add_zero, hhalf_double]
      · change A.add (A.mul hA (A.add M.a11 M.a22))
            (A.neg (A.add (A.mul q2 w1) (A.neg (A.mul q3 w)))) = M.a22
        rw [hS]
        show A.add (A.mul hA (A.add M.a11 M.a22))
            (A.neg (A.mul hA (A.add M.a11 (A.neg M.a22)))) = M.a22
        rw [← cr_mul_neg, ← A.left_distrib, cr_neg_add_distrib, cr_neg_neg,
          cr_add_four, A.add_neg, A.zero_add, hhalf_double]
    map_one := quatLinearMap_one A I J
    map_add := quatLinearMap_add A I J
    map_mul := quatLinearMap_mul A I J hI2 hJ2 hIJ
    map_smul := quatLinearMap_smul A I J
  }

private theorem part4_crystalline_resolution :
    Nonempty (QuatMat2Iso qOmegaCommRing) ∧ Nonempty (QuatMat2Iso q2OmegaCommRing) := by
  have hq : Nonempty (QuatMat2Iso qOmegaCommRing) :=
    ⟨adjOmegaQuatIso ratCommRing (1 / 2 : Rat) (show (1 / 2 : Rat) + (1 / 2 : Rat) = 1 by grind)⟩
  have hq2 : Nonempty (QuatMat2Iso q2OmegaCommRing) := by
    have hhalf2 : q2CommRing.add (Quot.mk Q2Rel (Z2.one, 1)) (Quot.mk Q2Rel (Z2.one, 1)) =
        q2CommRing.one := by
      apply Quot.sound
      show Z2.mul (Z2.ofNat (2 ^ 0))
            (Z2.add (Z2.mul (Z2.ofNat (2 ^ 1)) Z2.one) (Z2.mul (Z2.ofNat (2 ^ 1)) Z2.one)) =
          Z2.mul (Z2.ofNat (2 ^ (1 + 1))) Z2.one
      apply z2_ext
      intro n
      simp only [Z2.mul, Z2.add, Z2.ofNat, Z2.one]
      have h1 : (2 % 2 ^ n * (1 % 2 ^ n)) % 2 ^ n = 2 % 2 ^ n := by
        rw [← Nat.mul_mod, Nat.mul_one]
      rw [h1, ← Nat.add_mod]
      have h2 : (1 % 2 ^ n * ((2 + 2) % 2 ^ n)) % 2 ^ n = 4 % 2 ^ n := by
        rw [← Nat.mul_mod, Nat.one_mul]
      have h3 : (4 % 2 ^ n * (1 % 2 ^ n)) % 2 ^ n = 4 % 2 ^ n := by
        rw [← Nat.mul_mod, Nat.mul_one]
      rw [h2, h3]
    exact ⟨adjOmegaQuatIso q2CommRing (Quot.mk Q2Rel (Z2.one, 1)) hhalf2⟩
  exact ⟨hq, hq2⟩

/-! ### Section 6: Part 5 — Odd-Prime `l`-Adic Contrast -/

private theorem fin_pigeonhole :
    ∀ {b a : Nat}, b < a → ∀ f : Fin a → Fin b, ∃ i j : Fin a, i ≠ j ∧ f i = f j := by
  intro b
  induction b with
  | zero =>
    intro a ha f
    exact Fin.elim0 (f ⟨0, ha⟩)
  | succ b' ih =>
    intro a ha f
    have hasLast : ∀ n ≤ a, (∃ i : Fin a, i.1 < n ∧ (f i).1 = b') ∨
        (∀ i : Fin a, i.1 < n → (f i).1 < b') := by
      intro n
      induction n with
      | zero =>
        intro _
        exact Or.inr (fun i hi => by omega)
      | succ k ihk =>
        intro hk
        cases ihk (by omega) with
        | inl hex =>
          rcases hex with ⟨i, hi, hfi⟩
          exact Or.inl ⟨i, by omega, hfi⟩
        | inr hall =>
          have hka : k < a := by omega
          by_cases hlast : (f ⟨k, hka⟩).1 = b'
          · exact Or.inl ⟨⟨k, hka⟩, Nat.lt_succ_self k, hlast⟩
          · right
            intro i hi
            by_cases hik : i.1 < k
            · exact hall i hik
            · have hik_eq : i.1 = k := by omega
              have heq : i = ⟨k, hka⟩ := Fin.ext hik_eq
              rw [heq]
              have hlt : (f ⟨k, hka⟩).1 < b' + 1 := (f ⟨k, hka⟩).2
              omega
    cases hasLast a (Nat.le_refl a) with
    | inr hall =>
      let f' : Fin a → Fin b' := fun i => ⟨(f i).1, hall i i.2⟩
      have ⟨i, j, hij, hfeq⟩ := ih (by omega) f'
      have hv : (f' i).1 = (f' j).1 := congrArg Fin.val hfeq
      exact ⟨i, j, hij, Fin.ext hv⟩
    | inl hex =>
      rcases hex with ⟨i0, _, hfi0⟩
      have hasOther : ∀ n ≤ a,
          (∃ j : Fin a, j.1 < n ∧ j ≠ i0 ∧ (f j).1 = b') ∨
          (∀ j : Fin a, j.1 < n → j ≠ i0 → (f j).1 < b') := by
        intro n
        induction n with
        | zero => intro _; exact Or.inr (fun _ h => by omega)
        | succ k ihk =>
          intro hk
          cases ihk (by omega) with
          | inl hex2 =>
            rcases hex2 with ⟨j, hj, hne, hfj⟩
            exact Or.inl ⟨j, by omega, hne, hfj⟩
          | inr hall2 =>
            have hka : k < a := by omega
            by_cases hne : (⟨k, hka⟩ : Fin a) ≠ i0
            · by_cases hfb : (f ⟨k, hka⟩).1 = b'
              · exact Or.inl ⟨⟨k, hka⟩, Nat.lt_succ_self k, hne, hfb⟩
              · right
                intro j hj hjne
                by_cases hjk : j.1 < k
                · exact hall2 j hjk hjne
                · have hjk_eq : j.1 = k := by omega
                  have heq : j = ⟨k, hka⟩ := Fin.ext hjk_eq
                  rw [heq]
                  have hlt : (f ⟨k, hka⟩).1 < b' + 1 := (f ⟨k, hka⟩).2
                  omega
            · right
              intro j hj hjne
              have hi0k : i0 = ⟨k, hka⟩ := by
                by_cases he : i0 = ⟨k, hka⟩
                · exact he
                · exact False.elim (hne (fun h => he h.symm))
              have hjk : j.1 < k := by
                by_cases h : j.1 = k
                · exfalso
                  apply hjne
                  exact (Fin.ext h : j = ⟨k, hka⟩).trans hi0k.symm
                · omega
              exact hall2 j hjk hjne
      cases hasOther a (Nat.le_refl a) with
      | inl hex2 =>
        rcases hex2 with ⟨j, _, hne, hfj⟩
        exact ⟨j, i0, hne, Fin.ext (hfj.trans hfi0.symm)⟩
      | inr hall2 =>
        let skip : Fin (a - 1) → Fin a := fun k =>
          if _ : k.1 < i0.1 then ⟨k.1, by have := k.2; omega⟩
          else ⟨k.1 + 1, by have := k.2; omega⟩
        have hskip_ne : ∀ k : Fin (a - 1), skip k ≠ i0 := by
          intro k
          by_cases hk : k.1 < i0.1
          · simp only [skip, dif_pos hk]
            intro h; have := congrArg Fin.val h; simp only at this; omega
          · simp only [skip, dif_neg hk]
            intro h; have := congrArg Fin.val h; simp only at this; omega
        have hskip_inj : ∀ k1 k2 : Fin (a - 1), skip k1 = skip k2 → k1 = k2 := by
          intro k1 k2 heq
          by_cases h1 : k1.1 < i0.1
          · by_cases h2 : k2.1 < i0.1
            · simp only [skip, dif_pos h1, dif_pos h2] at heq
              have hv := congrArg Fin.val heq; simp only at hv; exact Fin.ext hv
            · simp only [skip, dif_pos h1, dif_neg h2] at heq
              have hv := congrArg Fin.val heq; simp only at hv; omega
          · by_cases h2 : k2.1 < i0.1
            · simp only [skip, dif_neg h1, dif_pos h2] at heq
              have hv := congrArg Fin.val heq; simp only at hv; omega
            · simp only [skip, dif_neg h1, dif_neg h2] at heq
              have hv := congrArg Fin.val heq; simp only at hv; exact Fin.ext (by omega)
        let f' : Fin (a - 1) → Fin b' := fun k =>
          ⟨(f (skip k)).1, hall2 (skip k) (skip k).2 (hskip_ne k)⟩
        have ⟨k1, k2, hk12, hfeq⟩ := ih (by omega) f'
        have hv : (f' k1).1 = (f' k2).1 := congrArg Fin.val hfeq
        refine ⟨skip k1, skip k2, ?_, Fin.ext hv⟩
        intro h
        exact hk12 (hskip_inj k1 k2 h)

private theorem oddPrime_dvd_mul {p : Nat} (hp : IsOddPrime p) {a b : Nat}
    (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hcop : Nat.Coprime p a := by
      have hg_dvd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
      have hpos : 0 < p := by have := hp.1; omega
      have hle : Nat.gcd p a ≤ p := Nat.le_of_dvd hpos hg_dvd
      have hne_p : Nat.gcd p a ≠ p := by
        intro heq
        apply ha
        rw [← heq]
        exact Nat.gcd_dvd_right p a
      have hne_0 : Nat.gcd p a ≠ 0 := by
        intro h0
        have := Nat.gcd_eq_zero_iff.mp h0
        omega
      have hge2 : ¬ (2 ≤ Nat.gcd p a) := by
        intro h2
        have hmod := Nat.mod_eq_zero_of_dvd hg_dvd
        exact hp.2 (Nat.gcd p a) h2 (by omega) hmod
      show Nat.gcd p a = 1
      omega
    exact hcop.dvd_of_dvd_mul_left h

private theorem oddPrime_sq_sol (p : Nat) (hp : IsOddPrime p) :
    ∃ x y : Nat, x < p ∧ y < p ∧ (x * x + y * y + 1) % p = 0 := by
  have hp3 : 3 ≤ p := hp.1
  have hp_pos : 0 < p := by omega
  have hp_odd : p % 2 = 1 := by
    have hne := hp.2 2 (by omega) (by omega)
    omega
  let m := p / 2 + 1
  have hm2 : m + m = p + 1 := by omega
  have hlt : p < m + m := by omega
  let sqMod : Fin m → Fin p := fun x => ⟨(x.1 * x.1) % p, Nat.mod_lt _ hp_pos⟩
  let negSqMod : Fin m → Fin p := fun y =>
    ⟨((p - 1) + (p - (y.1 * y.1) % p)) % p, Nat.mod_lt _ hp_pos⟩
  have hsq_inj : ∀ x1 x2 : Fin m, (x1.1 * x1.1) % p = (x2.1 * x2.1) % p → x1 = x2 := by
    intro x1 x2 hmod
    have hdiff : ∀ u v : Nat, u < m → v < m → v ≤ u →
        (u * u) % p = (v * v) % p → u = v := by
      intro u v hu hv hvu huv
      have hdvd : p ∣ (u - v) * (u + v) := by
        have hfac : (u - v) * (u + v) = u * u - v * v := by
          have h1 : (u - v) * (u + v) + v * v = u * u := by
            rw [Nat.mul_add, Nat.sub_mul, Nat.sub_mul]
            have hle1 : v * u ≤ u * u := Nat.mul_le_mul_right u hvu
            have hle2 : v * v ≤ u * v := Nat.mul_le_mul_right v hvu
            have hcomm : v * u = u * v := Nat.mul_comm v u
            omega
          omega
        rw [hfac]
        have hmod0 : (u * u - v * v) % p = 0 := by
          have hle : v * v ≤ u * u := Nat.mul_le_mul hvu hvu
          have h1 : v * v + (u * u - v * v) = u * u := Nat.add_sub_of_le hle
          have h2 : (v * v % p + (u * u - v * v) % p) % p = u * u % p := by
            rw [← Nat.add_mod, h1]
          rw [← huv] at h2
          have hlt1 := Nat.mod_lt (u * u) hp_pos
          have hlt2 := Nat.mod_lt (u * u - v * v) hp_pos
          by_cases hsum : u * u % p + (u * u - v * v) % p < p
          · rw [Nat.mod_eq_of_lt hsum] at h2; omega
          · have he : u * u % p + (u * u - v * v) % p = (u * u % p + (u * u - v * v) % p - p) + p := by omega
            rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2
            omega
        exact Nat.dvd_of_mod_eq_zero hmod0
      cases oddPrime_dvd_mul hp hdvd with
      | inl h1 =>
        have hlt1 : u - v < p := by have : m = p / 2 + 1 := rfl; omega
        rcases h1 with ⟨k, hk⟩
        have hk0 : k = 0 := by
          cases k with
          | zero => rfl
          | succ k' =>
            have : p ≤ p * (k' + 1) := Nat.le_mul_of_pos_right p (by omega)
            omega
        rw [hk0, Nat.mul_zero] at hk
        omega
      | inr h2 =>
        have hlt2 : u + v < p := by have : m = p / 2 + 1 := rfl; omega
        rcases h2 with ⟨k, hk⟩
        have hk0 : k = 0 := by
          cases k with
          | zero => rfl
          | succ k' =>
            have hge : p ≤ p * (k' + 1) := Nat.le_mul_of_pos_right p (by omega)
            omega
        rw [hk0, Nat.mul_zero] at hk
        omega
    by_cases hle : x2.1 ≤ x1.1
    · exact Fin.ext (hdiff x1.1 x2.1 x1.2 x2.2 hle hmod)
    · exact Fin.ext (hdiff x2.1 x1.1 x2.2 x1.2 (by omega) hmod.symm).symm
  have hnegSq_inj : ∀ y1 y2 : Fin m, negSqMod y1 = negSqMod y2 → y1 = y2 := by
    intro y1 y2 heq
    have hv := congrArg Fin.val heq
    simp only [negSqMod] at hv
    have hlt1 := Nat.mod_lt (y1.1 * y1.1) hp_pos
    have hlt2 := Nat.mod_lt (y2.1 * y2.1) hp_pos
    have heq_mod : (y1.1 * y1.1) % p = (y2.1 * y2.1) % p := by
      have h1 : ((p - 1) + (p - (y1.1 * y1.1) % p)) % p =
          ((p - 1) + (p - (y2.1 * y2.1) % p)) % p := hv
      -- Add (y1^2 % p) + (y2^2 % p) + 1 mod p, or directly compare since both sums are in [p, 2p-1]
      have hval : ∀ r, r < p → ((p - 1) + (p - r)) % p = if r = 0 then p - 1 else p - 1 - r := by
        intro r hr
        by_cases hr0 : r = 0
        · rw [if_pos hr0, hr0, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · rw [if_neg hr0]
          have heq : (p - 1) + (p - r) = (p - 1 - r) + p := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hval _ hlt1, hval _ hlt2] at h1
      by_cases z1 : (y1.1 * y1.1) % p = 0 <;> by_cases z2 : (y2.1 * y2.1) % p = 0
      · omega
      · rw [if_pos z1, if_neg z2] at h1; omega
      · rw [if_neg z1, if_pos z2] at h1; omega
      · rw [if_neg z1, if_neg z2] at h1; omega
    exact hsq_inj y1 y2 heq_mod
  let combined : Fin (m + m) → Fin p := fun k =>
    if hk : k.1 < m then sqMod ⟨k.1, hk⟩ else negSqMod ⟨k.1 - m, by have := k.2; omega⟩
  have hcombine_sol : ∀ x y : Nat, x < m → y < m →
      (x * x) % p = ((p - 1) + (p - (y * y) % p)) % p →
      ∃ a b : Nat, a < p ∧ b < p ∧ (a * a + b * b + 1) % p = 0 := by
    intro x y hx hy hv
    refine ⟨x, y, by omega, by omega, ?_⟩
    have hlt_y := Nat.mod_lt (y * y) hp_pos
    have hsum : (x * x + y * y + 1) % p = ((x * x) % p + (y * y) % p + 1) % p := by
      simp only [Nat.add_mod, Nat.mod_mod]
    rw [hsum, hv]
    have h1 : (((p - 1) + (p - (y * y) % p)) % p + (y * y) % p + 1) % p =
        (((p - 1) + (p - (y * y) % p)) + (y * y) % p + 1) % p := by
      simp only [Nat.add_mod, Nat.mod_mod]
    rw [h1]
    have h2 : (p - 1) + (p - (y * y) % p) + (y * y) % p + 1 = p * 2 := by omega
    rw [h2, Nat.mul_mod_right]
  have ⟨i, j, hij, hceq⟩ := fin_pigeonhole hlt combined
  have hi_lt : i.1 < m + m := i.2
  have hj_lt : j.1 < m + m := j.2
  by_cases hi : i.1 < m
  · by_cases hj : j.1 < m
    · exfalso
      simp only [combined, dif_pos hi, dif_pos hj, sqMod] at hceq
      have hxy := hsq_inj ⟨i.1, hi⟩ ⟨j.1, hj⟩ (congrArg Fin.val hceq)
      have hv : (⟨i.1, hi⟩ : Fin m).1 = (⟨j.1, hj⟩ : Fin m).1 := congrArg Fin.val hxy
      exact hij (Fin.ext hv)
    · simp only [combined, dif_pos hi, dif_neg hj, sqMod, negSqMod] at hceq
      exact hcombine_sol i.1 (j.1 - m) hi (by omega) (congrArg Fin.val hceq)
  · by_cases hj : j.1 < m
    · simp only [combined, dif_neg hi, dif_pos hj, sqMod, negSqMod] at hceq
      exact hcombine_sol j.1 (i.1 - m) hj (by omega) (congrArg Fin.val hceq).symm
    · exfalso
      simp only [combined, dif_neg hi, dif_neg hj] at hceq
      have hxy := hnegSq_inj ⟨i.1 - m, by omega⟩ ⟨j.1 - m, by omega⟩ hceq
      have hv : i.1 - m = j.1 - m := congrArg Fin.val hxy
      exact hij (Fin.ext (by omega))

private def natCastCR (C : CommRingData) : Nat → C.R
  | 0 => C.zero
  | n + 1 => C.add (natCastCR C n) C.one

private def intCastCR (C : CommRingData) : Int → C.R
  | Int.ofNat n => natCastCR C n
  | Int.negSucc n => C.neg (natCastCR C (n + 1))

private theorem natCastCR_add (C : CommRingData) (m n : Nat) :
    natCastCR C (m + n) = C.add (natCastCR C m) (natCastCR C n) := by
  induction n with
  | zero => exact (cr_add_zero C _).symm
  | succ k ih =>
    show C.add (natCastCR C (m + k)) C.one = C.add (natCastCR C m) (C.add (natCastCR C k) C.one)
    rw [ih, C.add_assoc]

private theorem natCastCR_mul (C : CommRingData) (m n : Nat) :
    natCastCR C (m * n) = C.mul (natCastCR C m) (natCastCR C n) := by
  induction n with
  | zero => exact (cr_mul_zero C _).symm
  | succ k ih =>
    rw [Nat.mul_succ, natCastCR_add, ih]
    show C.add (C.mul (natCastCR C m) (natCastCR C k)) (natCastCR C m) =
      C.mul (natCastCR C m) (C.add (natCastCR C k) C.one)
    rw [C.left_distrib, cr_mul_one]

private theorem intCastCR_neg (C : CommRingData) (a : Int) :
    intCastCR C (-a) = C.neg (intCastCR C a) := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => exact (cr_neg_zero C).symm
    | succ k => rfl
  | negSucc n =>
    exact (cr_neg_neg C _).symm

private theorem intCastCR_sub_nat (C : CommRingData) (m n : Nat) :
    intCastCR C (Int.ofNat m - Int.ofNat n) = C.add (natCastCR C m) (C.neg (natCastCR C n)) := by
  by_cases h : n ≤ m
  · have heq : Int.ofNat m - Int.ofNat n = Int.ofNat (m - n) := (Int.ofNat_sub h).symm
    rw [heq]
    show natCastCR C (m - n) = C.add (natCastCR C m) (C.neg (natCastCR C n))
    have hm : m = (m - n) + n := by omega
    have hr : C.add (natCastCR C ((m - n) + n)) (C.neg (natCastCR C n)) = natCastCR C (m - n) := by
      rw [natCastCR_add, C.add_assoc, C.add_neg, cr_add_zero]
    rw [← hm] at hr
    exact hr.symm
  · have hlt : m < n := by omega
    have heq : Int.ofNat m - Int.ofNat n = Int.negSucc (n - m - 1) := by
      rw [Int.negSucc_eq]
      change (m : Int) - (n : Int) = -((n - m - 1 + 1 : Nat) : Int)
      omega
    rw [heq]
    show C.neg (natCastCR C (n - m - 1 + 1)) = C.add (natCastCR C m) (C.neg (natCastCR C n))
    have hn : n = m + (n - m - 1 + 1) := by omega
    have hr : C.add (natCastCR C m) (C.neg (natCastCR C (m + (n - m - 1 + 1)))) =
        C.neg (natCastCR C (n - m - 1 + 1)) := by
      rw [natCastCR_add, cr_neg_add_distrib, ← C.add_assoc, C.add_neg, C.zero_add]
    rw [← hn] at hr
    exact hr.symm

private theorem intCastCR_add (C : CommRingData) (a b : Int) :
    intCastCR C (a + b) = C.add (intCastCR C a) (intCastCR C b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact natCastCR_add C m n
    | negSucc n =>
      have h : Int.ofNat m + Int.negSucc n = Int.ofNat m - Int.ofNat (n + 1) := by
        rw [Int.negSucc_eq]; change (m : Int) + -((n + 1 : Nat) : Int) = (m : Int) - ((n + 1 : Nat) : Int); omega
      rw [h]
      exact intCastCR_sub_nat C m (n + 1)
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : Int.negSucc m + Int.ofNat n = Int.ofNat n - Int.ofNat (m + 1) := by
        rw [Int.negSucc_eq]; change -((m + 1 : Nat) : Int) + (n : Int) = (n : Int) - ((m + 1 : Nat) : Int); omega
      rw [h, C.add_comm]
      exact intCastCR_sub_nat C n (m + 1)
    | negSucc n =>
      have h : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.negSucc_eq]; omega
      rw [h]
      show C.neg (natCastCR C (m + n + 1 + 1)) =
        C.add (C.neg (natCastCR C (m + 1))) (C.neg (natCastCR C (n + 1)))
      have he : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [he, natCastCR_add, cr_neg_add_distrib]

private theorem intCastCR_mul (C : CommRingData) (a b : Int) :
    intCastCR C (a * b) = C.mul (intCastCR C a) (intCastCR C b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact natCastCR_mul C m n
    | negSucc n =>
      have h : Int.ofNat m * Int.negSucc n = -(Int.ofNat (m * (n + 1))) := by
        rw [Int.negSucc_eq, Int.mul_neg]; rfl
      rw [h, intCastCR_neg]
      show C.neg (natCastCR C (m * (n + 1))) = C.mul (natCastCR C m) (C.neg (natCastCR C (n + 1)))
      rw [natCastCR_mul, cr_mul_neg]
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : Int.negSucc m * Int.ofNat n = -(Int.ofNat ((m + 1) * n)) := by
        rw [Int.negSucc_eq, Int.neg_mul]; rfl
      rw [h, intCastCR_neg]
      show C.neg (natCastCR C ((m + 1) * n)) = C.mul (C.neg (natCastCR C (m + 1))) (natCastCR C n)
      rw [natCastCR_mul, cr_neg_mul]
    | negSucc n =>
      have h : Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) := by
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.neg_mul_neg]; rfl
      rw [h]
      show natCastCR C ((m + 1) * (n + 1)) =
        C.mul (C.neg (natCastCR C (m + 1))) (C.neg (natCastCR C (n + 1)))
      rw [natCastCR_mul, cr_neg_mul_neg]

private def quatZHomOfIJ (C : CommRingData) (I J : Mat2 C.R)
    (hI2 : Mat2.mul C I I = Mat2.neg C (Mat2.one C))
    (hJ2 : Mat2.mul C J J = Mat2.neg C (Mat2.one C))
    (hIJ : Mat2.add C (Mat2.mul C I J) (Mat2.mul C J I) = Mat2.zero C) :
    QuatZToMat2Hom C where
  toFun := fun q =>
    quatLinearMap C I J ⟨intCastCR C q.q0, intCastCR C q.q1, intCastCR C q.q2, intCastCR C q.q3⟩
  map_one := by
    have h1 : intCastCR C 1 = C.one := C.zero_add C.one
    have h0 : intCastCR C 0 = C.zero := rfl
    show quatLinearMap C I J ⟨intCastCR C 1, intCastCR C 0, intCastCR C 0, intCastCR C 0⟩ = Mat2.one C
    rw [h1, h0]
    exact quatLinearMap_one C I J
  map_add := fun (x y : Quat Int) => by
    have h : (⟨intCastCR C (x.q0 + y.q0), intCastCR C (x.q1 + y.q1),
               intCastCR C (x.q2 + y.q2), intCastCR C (x.q3 + y.q3)⟩ : Quat C.R) =
        Quat.add C
          ⟨intCastCR C x.q0, intCastCR C x.q1, intCastCR C x.q2, intCastCR C x.q3⟩
          ⟨intCastCR C y.q0, intCastCR C y.q1, intCastCR C y.q2, intCastCR C y.q3⟩ := by
      simp only [Quat.add, intCastCR_add]
    exact (congrArg (quatLinearMap C I J) h).trans (quatLinearMap_add C I J _ _)
  map_mul := fun (x y : Quat Int) => by
    have h : (⟨intCastCR C (Quat.mul intCommRing x y).q0,
               intCastCR C (Quat.mul intCommRing x y).q1,
               intCastCR C (Quat.mul intCommRing x y).q2,
               intCastCR C (Quat.mul intCommRing x y).q3⟩ : Quat C.R) =
        Quat.mul C
          ⟨intCastCR C x.q0, intCastCR C x.q1, intCastCR C x.q2, intCastCR C x.q3⟩
          ⟨intCastCR C y.q0, intCastCR C y.q1, intCastCR C y.q2, intCastCR C y.q3⟩ := by
      simp only [Quat.mul, intCommRing, intCastCR_add, intCastCR_neg, intCastCR_mul]
    exact (congrArg (quatLinearMap C I J) h).trans (quatLinearMap_mul C I J hI2 hJ2 hIJ _ _)

private theorem part5_odd_prime_contrast :
    ∀ (p : Nat) (hp : IsOddPrime p),
      (∃ x y : Nat, x < p ∧ y < p ∧ (x * x + y * y + 1) % p = 0) ∧
      Nonempty (QuatZToMat2Hom (zModCommRing p (Nat.lt_of_lt_of_le (by decide : 0 < 3) hp.1))) := by
  intro p hp
  have hsol := oddPrime_sq_sol p hp
  refine ⟨hsol, ?_⟩
  rcases hsol with ⟨x, y, hx, hy, hxy⟩
  have hp_pos : 0 < p := Nat.lt_of_lt_of_le (by decide : 0 < 3) hp.1
  let C := zModCommRing p hp_pos
  let X : C.R := ⟨x, hx⟩
  let Y : C.R := ⟨y, hy⟩
  have hXY : C.add (C.mul X X) (C.mul Y Y) = C.neg C.one := by
    apply cr_eq_neg_of_add_eq_zero C
    apply Fin.ext
    show (((x * x) % p + (y * y) % p) % p + 1 % p) % p = 0
    have hsimp : (((x * x) % p + (y * y) % p) % p + 1 % p) % p = (x * x + y * y + 1) % p := by
      simp only [Nat.add_mod, Nat.mod_mod]
    rw [hsimp]
    exact hxy
  let I : Mat2 C.R := ⟨C.zero, C.neg C.one, C.one, C.zero⟩
  let J : Mat2 C.R := ⟨X, Y, Y, C.neg X⟩
  have hI2 : Mat2.mul C I I = Mat2.neg C (Mat2.one C) := by
    apply mat2_ext <;> simp only [Mat2.mul, Mat2.neg, Mat2.one, I]
    · rw [cr_zero_mul, cr_neg_mul, C.one_mul, C.zero_add]
    · rw [cr_zero_mul, cr_mul_zero, C.zero_add, cr_neg_zero]
    · rw [cr_mul_zero, cr_zero_mul, C.zero_add, cr_neg_zero]
    · rw [cr_mul_neg, C.one_mul, cr_zero_mul, cr_add_zero]
  have hJ2 : Mat2.mul C J J = Mat2.neg C (Mat2.one C) := by
    apply mat2_ext <;> simp only [Mat2.mul, Mat2.neg, Mat2.one, J]
    · exact hXY
    · rw [cr_mul_neg, C.mul_comm X Y, C.add_neg, cr_neg_zero]
    · rw [cr_neg_mul, C.mul_comm X Y, C.add_neg, cr_neg_zero]
    · rw [cr_neg_mul_neg, C.add_comm, hXY]
  have hIJ : Mat2.add C (Mat2.mul C I J) (Mat2.mul C J I) = Mat2.zero C := by
    apply mat2_ext <;> simp only [Mat2.add, Mat2.mul, Mat2.zero, I, J]
    · rw [cr_zero_mul, cr_neg_mul, C.one_mul, C.zero_add,
        cr_mul_zero, cr_mul_one, C.zero_add, cr_neg_add]
    · rw [cr_zero_mul, cr_neg_mul_neg, C.one_mul, C.zero_add,
        cr_mul_neg, cr_mul_one, cr_mul_zero, cr_add_zero, C.add_neg]
    · rw [C.one_mul, cr_zero_mul, cr_add_zero,
        cr_mul_zero, cr_neg_mul, cr_mul_one, C.zero_add, C.add_neg]
    · rw [C.one_mul, cr_zero_mul, cr_add_zero,
        cr_mul_neg, cr_mul_one, cr_mul_zero, cr_add_zero, C.add_neg]
  exact ⟨quatZHomOfIJ C I J hI2 hJ2 hIJ⟩

end OMA.P_mo_62158

/-! ### Final Solution -/

theorem OMA.solution : type_of% @OMA.S_mo_62158.main :=
  ⟨OMA.P_mo_62158.part1_division_and_ordered,
   OMA.P_mo_62158.part2_q2_obstruction,
   OMA.P_mo_62158.part3_motivic_dimensions,
   OMA.P_mo_62158.part4_crystalline_resolution,
   OMA.P_mo_62158.part5_odd_prime_contrast⟩
