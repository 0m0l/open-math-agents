import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-
Dimension 16, multiplicities 7, 1, 7: a tensor whose Jacobi operators are projections of rank 7 that
kill K u for one complex structure K.

The classification of projections of rank 7 (H1, the core of the problem) gives three tensors.
Proved here: the first one has J_s K = -K J_s; the Jacobi operators of the other two give the equations
in H2 and H3.
Remaining hypotheses:
* H1: the classification of projections of rank 7.
* H2: the Cayley tensor cannot occur.
* H3: K is one member of a rotated family of eight structures.
-/
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1

open scoped BigOperators
open scoped Matrix

/-- The open core without parameters. The Jacobi operators at the unit vectors are themselves
projections of rank 7. Then the curvature tensor is one of three explicit tensors: it is built from
seven anticommuting complex structures, or it is the complement of the tensor built from eight of
them, or it is the normalized tensor of the Cayley projective plane. -/
def H1 : Prop :=
  ∀ R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ,
    (∀ i j k l, R i j k l = -R j i k l) →
    (∀ i j k l, R i j k l = -R i j l k) →
    (∀ i j k l, R i j k l + R j k i l + R k i j l = 0) →
    (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) *
          (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) =
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) ∧
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).trace = 7) →
    (∃ J : Fin 7 → Matrix (Fin 16) (Fin 16) ℝ,
      (∀ s, (J s).transpose = -J s) ∧
      (∀ s, J s * J s = -1) ∧
      (∀ s t, s ≠ t → J s * J t = -(J t * J s)) ∧
      ∀ i j k l, R i j k l = 1 / 3 * ∑ s, (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l))) ∨
    (∃ J : Fin 8 → Matrix (Fin 16) (Fin 16) ℝ,
      (∀ s, (J s).transpose = -J s) ∧
      (∀ s, J s * J s = -1) ∧
      (∀ s t, s ≠ t → J s * J t = -(J t * J s)) ∧
      ∀ i j k l, R i j k l =
        ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
          (if j = l then 1 else 0) * (if i = k then 1 else 0)) -
        1 / 3 * ∑ s, (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l))) ∨
    (∃ S : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ,
      (∀ s, (S s).transpose = S s) ∧
      (∀ s, S s * S s = 1) ∧
      (∀ s t, s ≠ t → S s * S t = -(S t * S s)) ∧
      ∀ i j k l, R i j k l =
        2 / 3 * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
          (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
        1 / 3 * ∑ s, (S s i l * S s j k - S s j l * S s i k))

/-- In the Cayley case no complex structure K has K u in the eigenspace of rank 8 for all u. Otherwise K
anticommutes with the nine symmetric matrices, and dimension 16 gets nine complex structures. -/
def H2 : Prop :=
  ∀ (S : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ) (K : Matrix (Fin 16) (Fin 16) ℝ),
    (∀ s, (S s).transpose = S s) →
    (∀ s, S s * S s = 1) →
    (∀ s t, s ≠ t → S s * S t = -(S t * S s)) →
    K.transpose = -K → K * K = -1 →
    (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (2 : ℝ) • K.mulVec u + ∑ s, (((S s).mulVec u ⬝ᵥ u) • (S s).mulVec (K.mulVec u) -
        ((S s).mulVec u ⬝ᵥ K.mulVec u) • (S s).mulVec u) = 0) →
    False

/-- If K u is in the span of J_1 u, ..., J_8 u for all u, then K is a constant combination of the J_s,
and a rotation of the family puts K in the first place. -/
def H3 : Prop :=
  ∀ (J : Fin 8 → Matrix (Fin 16) (Fin 16) ℝ) (K : Matrix (Fin 16) (Fin 16) ℝ),
    (∀ s, (J s).transpose = -J s) →
    (∀ s, J s * J s = -1) →
    (∀ s t, s ≠ t → J s * J t = -(J t * J s)) →
    K.transpose = -K → K * K = -1 →
    (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      K.mulVec u = ∑ s, ((J s).mulVec u ⬝ᵥ K.mulVec u) • (J s).mulVec u) →
    ∃ L : Fin 7 → Matrix (Fin 16) (Fin 16) ℝ,
      (∀ s, (L s).transpose = -L s) ∧
      (∀ s, L s * L s = -1) ∧
      (∀ s t, s ≠ t → L s * L t = -(L t * L s)) ∧
      (∀ s, L s * K = -(K * L s)) ∧
      ∀ i j k l, ∑ s, (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)) =
        (K i l * K j k - K j l * K i k - 2 * (K i j * K k l)) + ∑ s, (L s i l * L s j k - L s j l * L s i k - 2 * (L s i j * L s k l))


section Extra

variable {n : ℕ}

lemma cliffTensor_jacobi {m : ℕ} (a : ℝ) (c : Fin m → ℝ) (J : Fin m → Matrix (Fin n) (Fin n) ℝ)
    {CT : Fin n → Fin n → Fin n → Fin n → ℝ}
    (hCT : ∀ i j k l, CT i j k l =
      a * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
        (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
      ∑ s, c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)))
    (hJ : ∀ s, (J s).transpose = -J s) {u : Fin n → ℝ} (hu : ∑ x, u x * u x = 1) (l i : Fin n) :
    ∑ j, ∑ k, u j * u k * CT i j k l =
      (a • (1 - Matrix.vecMulVec u u) +
        ∑ s, (3 * c s) • Matrix.vecMulVec ((J s).mulVec u) ((J s).mulVec u)) l i := by
  have hs : ∀ s x y, J s y x = -J s x y := fun s x y => by
    have := congrFun (congrFun (hJ s) x) y
    simpa using this
  have hsc : ∑ j, ∑ k, u j * u k * ((if i = l then (1 : ℝ) else 0) * (if j = k then 1 else 0) -
      (if j = l then 1 else 0) * (if i = k then 1 else 0)) =
      (if l = i then 1 else 0) - u l * u i := by
    have e0 : (if i = l then (1 : ℝ) else 0) = if l = i then 1 else 0 := by simp [eq_comm]
    rw [e0]
    simp only [mul_sub, Finset.sum_sub_distrib]
    have t1 : ∑ j, ∑ k, u j * u k * ((if l = i then (1 : ℝ) else 0) * (if j = k then 1 else 0)) =
        if l = i then 1 else 0 := by
      have : ∀ j, ∑ k, u j * u k * ((if l = i then (1 : ℝ) else 0) * (if j = k then 1 else 0)) =
          (if l = i then 1 else 0) * (u j * u j) := by
        intro j
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        split_ifs <;> ring
      simp only [this, ← Finset.mul_sum, hu, mul_one]
    have t2 : ∑ j, ∑ k, u j * u k * ((if j = l then (1 : ℝ) else 0) * (if i = k then 1 else 0)) =
        u l * u i := by
      have : ∀ j, ∑ k, u j * u k * ((if j = l then (1 : ℝ) else 0) * (if i = k then 1 else 0)) =
          if j = l then u j * u i else 0 := by
        intro j
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [t1, t2]
  have hJs : ∀ s, ∑ j, ∑ k, u j * u k *
      (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)) =
      3 * ((J s).mulVec u l * (J s).mulVec u i) := by
    intro s
    have q1 : ∑ j, ∑ k, u j * u k * J s j k = 0 := by
      have eqneg : ∑ j, ∑ k, u j * u k * J s j k = -∑ j, ∑ k, u j * u k * J s j k := by
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hs s j k]
        ring
      linarith
    have q2 : ∑ j, ∑ k, u j * u k * (J s j l * J s i k) =
        -((J s).mulVec u l * (J s).mulVec u i) := by
      simp only [Matrix.mulVec, dotProduct]
      have : ∀ j, ∑ k, u j * u k * (J s j l * J s i k) =
          (-J s l j * u j) * ∑ k, J s i k * u k := by
        intro j
        rw [Finset.mul_sum, hs s l j]
        exact Finset.sum_congr rfl fun k _ => by ring
      simp only [this, ← Finset.sum_mul, neg_mul, Finset.sum_neg_distrib]
    have q3 : ∑ j, ∑ k, u j * u k * (J s i j * J s k l) =
        -((J s).mulVec u l * (J s).mulVec u i) := by
      simp only [Matrix.mulVec, dotProduct]
      have : ∀ j, ∑ k, u j * u k * (J s i j * J s k l) =
          (J s i j * u j) * ∑ k, (-J s l k * u k) := by
        intro j
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hs s l k]
        ring
      simp only [this, ← Finset.sum_mul, neg_mul, Finset.sum_neg_distrib]
      ring
    have split_s : ∑ j, ∑ k, u j * u k *
        (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)) =
        J s i l * (∑ j, ∑ k, u j * u k * J s j k) -
        (∑ j, ∑ k, u j * u k * (J s j l * J s i k)) -
        2 * (∑ j, ∑ k, u j * u k * (J s i j * J s k l)) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rw [split_s, q1, q2, q3]
    ring
  simp only [hCT]
  have lhs_eq : ∑ j, ∑ k, u j * u k *
      (a * ((if i = l then (1 : ℝ) else 0) * (if j = k then 1 else 0) -
        (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
      ∑ s, c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l))) =
      a * (∑ j, ∑ k, u j * u k * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
        (if j = l then 1 else 0) * (if i = k then 1 else 0))) +
      ∑ s, c s * (∑ j, ∑ k, u j * u k *
        (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l))) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    · rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ =>
        Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => by ring
  rw [lhs_eq, hsc]
  simp only [hJs, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.vecMulVec_apply, Matrix.sum_apply, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun s _ => by ring

open Matrix

lemma skew_dot {A : Matrix (Fin 16) (Fin 16) ℝ} (hA : A.transpose = -A) (x y : Fin 16 → ℝ) :
    A.mulVec x ⬝ᵥ y = -(x ⬝ᵥ A.mulVec y) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA, neg_mulVec, neg_dotProduct, neg_neg]

/-- Skew matrices with orthogonal values anticommute. -/
lemma anti {A B : Matrix (Fin 16) (Fin 16) ℝ} (hA : A.transpose = -A) (hB : B.transpose = -B)
    (h : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → A.mulVec u ⬝ᵥ B.mulVec u = 0) :
    A * B = -(B * A) := by
  have h0 : ∀ u : Fin 16 → ℝ, A.mulVec u ⬝ᵥ B.mulVec u = 0 := by
    intro u
    by_cases hu : u = 0
    · subst hu; simp
    have hp : 0 < u ⬝ᵥ u := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (u i))
      fun h => hu (dotProduct_self_eq_zero.1 h.symm)
    have hr := (Real.sqrt_pos.2 hp).ne'
    have h1 := h ((Real.sqrt (u ⬝ᵥ u))⁻¹ • u) (by
      change ((Real.sqrt (u ⬝ᵥ u))⁻¹ • u) ⬝ᵥ ((Real.sqrt (u ⬝ᵥ u))⁻¹ • u) = 1
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne'])
    rw [mulVec_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h1
    have hi := inv_ne_zero hr
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hi)).resolve_left hi
  have h2 : ∀ u v : Fin 16 → ℝ, A.mulVec u ⬝ᵥ B.mulVec v + A.mulVec v ⬝ᵥ B.mulVec u = 0 := by
    intro u v
    have := h0 (u + v)
    rw [mulVec_add, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, h0 u, h0 v] at this
    linarith
  ext i j
  have h3 := h2 (Pi.single i 1) (Pi.single j 1)
  have a1 : ∀ x y, A x y = -A y x := fun x y => by
    have := congrFun (congrFun hA y) x; simpa using this
  have b1 : ∀ x y, B x y = -B y x := fun x y => by
    have := congrFun (congrFun hB y) x; simpa using this
  simp only [mulVec_single_one, dotProduct, col_apply] at h3
  rw [Matrix.neg_apply, mul_apply, mul_apply]
  have e1 : ∑ x, A i x * B x j = -∑ x, A x i * B x j := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [a1 i x]; ring
  have e2 : ∑ x, B i x * A x j = -∑ x, A x j * B x i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [b1 i x]; ring
  rw [e1, e2]; linarith

/-- The Jacobi operator of the Cayley tensor, by entries. -/
lemma cay_jac {m : ℕ} (S : Fin m → Matrix (Fin 16) (Fin 16) ℝ) (hS : ∀ s, (S s).transpose = S s)
    {u : Fin 16 → ℝ} (hu : ∑ x, u x * u x = 1) (l i : Fin 16) :
    ∑ j, ∑ k, u j * u k * (2 / 3 * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
          (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
        1 / 3 * ∑ s, (S s i l * S s j k - S s j l * S s i k)) =
      2 / 3 * ((1 : Matrix (Fin 16) (Fin 16) ℝ) l i - u l * u i) + 1 / 3 * ∑ s, (((S s).mulVec u ⬝ᵥ u) * S s l i -
        (S s).mulVec u l * (S s).mulVec u i) := by
  have hs : ∀ s x y, S s y x = S s x y := fun s x y => congrFun (congrFun (hS s) x) y
  have h0 := cliffTensor_jacobi (n := 16) (m := 0) 1 (fun s => Fin.elim0 s) (fun s => Fin.elim0 s)
    (CT := fun i j k l => ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
          (if j = l then 1 else 0) * (if i = k then 1 else 0))) (fun i j k l => by simp) (fun s => s.elim0) hu l i
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, one_smul, Matrix.sub_apply,
    vecMulVec_apply] at h0
  rw [← h0]
  have q1 : ∀ s, ∑ j, ∑ k, u j * u k * (S s i l * S s j k) = ((S s).mulVec u ⬝ᵥ u) * S s l i := by
    intro s
    simp only [mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hs s l i]; ring
  have q2 : ∀ s, ∑ j, ∑ k, u j * u k * (S s j l * S s i k) =
      (S s).mulVec u l * (S s).mulVec u i := by
    intro s
    simp only [mulVec, dotProduct, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hs s l j]; ring
  have e1 : ∀ s, ((S s).mulVec u ⬝ᵥ u) * S s l i - (S s).mulVec u l * (S s).mulVec u i =
      ∑ j, ∑ k, u j * u k * (S s i l * S s j k - S s j l * S s i k) := by
    intro s
    rw [← q1, ← q2]
    simp only [mul_sub, Finset.sum_sub_distrib]
  simp only [e1]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m))), Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m))), Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum]
  ring

end Extra

open Matrix in
theorem main : H1 → H2 → H3 → OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 h3 S K hS hK1 hK2 hP
  have hKu : ∀ u : Fin 16 → ℝ, u ⬝ᵥ K.mulVec u = 0 := by
    intro u
    have a := skew_dot hK1 u u
    rw [dotProduct_comm] at a
    linarith
  rcases h1 S hS.1 hS.2.1 hS.2.2 (fun u hu => ⟨(hP u hu).1, (hP u hu).2.1⟩) with
    ⟨J, j1, j2, j3, j4⟩ | ⟨J, j1, j2, j3, j4⟩ | ⟨J, j1, j2, j3, j4⟩
  · refine ⟨J, j1, j2, j3, fun s => anti (j1 s) hK1 fun u hu => ?_, Or.inl j4⟩
    have hz := (hP u hu).2.2
    have e : (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) = ∑ s, vecMulVec ((J s).mulVec u) ((J s).mulVec u) := by
      ext l i
      have := cliffTensor_jacobi 0 (fun _ => 1 / 3) J (CT := S)
        (fun i j k l => by rw [j4, Finset.mul_sum]; ring) j1 hu l i
      rw [of_apply, this]
      simp
    rw [e, sum_mulVec] at hz
    have h5 := congrArg (fun x => K.mulVec u ⬝ᵥ x) hz
    simp only [vecMulVec_mulVec, dotProduct_sum, dotProduct_zero, op_smul_eq_smul,
      dotProduct_smul, smul_eq_mul] at h5
    have h6 := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => by
      rw [dotProduct_comm]; exact mul_self_nonneg _)).1 h5 s (Finset.mem_univ s)
    rw [dotProduct_comm (K.mulVec u)] at h6
    exact mul_self_eq_zero.1 h6
  · obtain ⟨L, l1, l2, l3, l4, l5⟩ := h3 J K j1 j2 j3 hK1 hK2 fun u hu => by
      have hz := (hP u hu).2.2
      have e : (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) = 1 - vecMulVec u u - ∑ s, vecMulVec ((J s).mulVec u) ((J s).mulVec u) := by
        ext l i
        have := cliffTensor_jacobi 1 (fun _ => -(1 / 3)) J (CT := S)
          (fun i j k l => by rw [j4, ← Finset.mul_sum]; ring) j1 hu l i
        rw [of_apply, this]
        simp [Finset.sum_neg_distrib, sub_eq_add_neg]
      rw [e, sub_mulVec, sub_mulVec, one_mulVec, sum_mulVec] at hz
      simp only [vecMulVec_mulVec, op_smul_eq_smul, hKu, zero_smul, sub_zero] at hz
      exact sub_eq_zero.1 hz
    refine ⟨L, l1, l2, l3, l4, Or.inr fun i j k l => ?_⟩
    rw [j4, l5]
    ring
  · refine (h2 J K j1 j2 j3 hK1 hK2 fun u hu => ?_).elim
    have hz := (hP u hu).2.2
    have e : (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) = (2 / 3 : ℝ) • (1 - vecMulVec u u) + (1 / 3 : ℝ) • ∑ s, (((J s).mulVec u ⬝ᵥ u) • J s -
        vecMulVec ((J s).mulVec u) ((J s).mulVec u)) := by
      ext l i
      have := cay_jac J j1 hu l i
      simp only [← j4] at this
      rw [of_apply, this]
      simp [Matrix.sum_apply, vecMulVec_apply]
    rw [e, add_mulVec, smul_mulVec, smul_mulVec, sub_mulVec, one_mulVec, sum_mulVec] at hz
    simp only [sub_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, hKu, zero_smul,
      sub_zero] at hz
    have h5 := congrArg (fun x => (3 : ℝ) • x) hz
    simp only [smul_add, smul_smul, smul_zero] at h5
    norm_num at h5
    simp only [Finset.sum_sub_distrib, mulVec_mulVec]
    exact h5

end OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
