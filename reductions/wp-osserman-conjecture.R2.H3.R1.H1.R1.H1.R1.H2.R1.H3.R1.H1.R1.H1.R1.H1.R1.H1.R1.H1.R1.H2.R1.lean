import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-
Osserman conjecture, dimension 16, rank-7 projection core: from a clique of three vectors to a clique of five.
J(u) is the Jacobi operator, a projection of rank 7 for unit u. A pair (w, x) of unit vectors is adjacent
if J(w) x = x. The function tr (J(w) J(x)) on the compact set of adjacent pairs is at most 7 - 1 = 6 and
the value 6 holds if and only if J(w) = J(x) on the complement of w and x.

Proved here: a maximal adjacent pair exists. In the four known tensors (two Clifford types with seven structures,
the complementary type with eight structures, the Cayley type) each local maximum has the value 6.

Remaining hypotheses:
* H1: at a maximal adjacent pair, J(w) = J(x) on the complement of w and x. Open core.
* H2: such a pair gives a clique of five vectors.
-/
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

open scoped BigOperators

/-- A maximal adjacent pair exists. -/
private lemma ex (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (w0 x0 : Fin 16 → ℝ) (h1 : ∑ i, w0 i * w0 i = 1)
    (h2 : ∑ i, x0 i * x0 i = 1) (h3 : (Matrix.of fun l i => ∑ j, ∑ k, w0 j * w0 k * R i j k l).mulVec x0 = x0) :
    ∃ w x : Fin 16 → ℝ, ∑ i, w i * w i = 1 ∧ ∑ i, x i * x i = 1 ∧
      (Matrix.of fun l i => ∑ j, ∑ k, w j * w k * R i j k l).mulVec x = x ∧
      ∀ p q : Fin 16 → ℝ, ∑ i, p i * p i = 1 → ∑ i, q i * q i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, p j * p k * R i j k l).mulVec q = q →
        ((Matrix.of fun l i => ∑ j, ∑ k, p j * p k * R i j k l) *
          (Matrix.of fun l i => ∑ j, ∑ k, q j * q k * R i j k l)).trace ≤
        ((Matrix.of fun l i => ∑ j, ∑ k, w j * w k * R i j k l) *
          (Matrix.of fun l i => ∑ j, ∑ k, x j * x k * R i j k l)).trace := by
  have b : ∀ a : Fin 16 → ℝ, ∑ i, a i * a i = 1 → a ∈ Set.univ.pi fun _ : Fin 16 => Set.Icc (-1 : ℝ) 1 := by
    intro a ha i _
    have := Finset.single_le_sum (f := fun i => a i * a i) (fun i _ => mul_self_nonneg _) (Finset.mem_univ i)
    have h2 : a i * a i ≤ 1 := this.trans (le_of_eq ha)
    constructor <;> nlinarith
  have K := isCompact_univ_pi fun _ : Fin 16 => isCompact_Icc (a := (-1 : ℝ)) (b := 1)
  have C : IsCompact {p : (Fin 16 → ℝ) × (Fin 16 → ℝ) | ∑ i, p.1 i * p.1 i = 1 ∧ ∑ i, p.2 i * p.2 i = 1 ∧
      (Matrix.of fun l i => ∑ j, ∑ k, p.1 j * p.1 k * R i j k l).mulVec p.2 = p.2} := by
    refine (K.prod K).of_isClosed_subset ?_ fun p hp => ⟨b _ hp.1, b _ hp.2.1⟩
    refine (isClosed_eq (by fun_prop) continuous_const).inter
      ((isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq ?_ continuous_snd))
    refine continuous_pi fun l => ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    fun_prop
  have F : Continuous fun p : (Fin 16 → ℝ) × (Fin 16 → ℝ) =>
      ((Matrix.of fun l i => ∑ j, ∑ k, p.1 j * p.1 k * R i j k l) *
        (Matrix.of fun l i => ∑ j, ∑ k, p.2 j * p.2 k * R i j k l)).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply]
    fun_prop
  obtain ⟨⟨w, x⟩, ⟨a1, a2, a3⟩, hm⟩ := C.exists_isMaxOn ⟨(w0, x0), h1, h2, h3⟩ F.continuousOn
  exact ⟨w, x, a1, a2, a3, fun p q c1 c2 c3 => hm (a := (p, q)) ⟨c1, c2, c3⟩⟩

/-- Maximum principle: if the pair (w, x) is adjacent and tr (J(w) J(x)) is maximal among adjacent pairs, then
J(w) and J(x) are equal on the complement of w and x. -/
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
    ∀ w x : Fin 16 → ℝ, ∑ i, w i * w i = 1 → ∑ i, x i * x i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, w j * w k * R i j k l).mulVec x = x →
      (∀ p q : Fin 16 → ℝ, ∑ i, p i * p i = 1 → ∑ i, q i * q i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, p j * p k * R i j k l).mulVec q = q →
        ((Matrix.of fun l i => ∑ j, ∑ k, p j * p k * R i j k l) *
          (Matrix.of fun l i => ∑ j, ∑ k, q j * q k * R i j k l)).trace ≤
        ((Matrix.of fun l i => ∑ j, ∑ k, w j * w k * R i j k l) *
          (Matrix.of fun l i => ∑ j, ∑ k, x j * x k * R i j k l)).trace) →
      ∀ v : Fin 16 → ℝ, ∑ i, v i * w i = 0 → ∑ i, v i * x i = 0 →
      (Matrix.of fun l i => ∑ j, ∑ k, w j * w k * R i j k l).mulVec v = (Matrix.of fun l i => ∑ j, ∑ k, x j * x k * R i j k l).mulVec v

/-- An adjacent pair with equal Jacobi operators on its complement gives a clique of five vectors. -/
def H2 : Prop :=
  ∀ R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ,
    (∀ i j k l, R i j k l = -R j i k l) →
    (∀ i j k l, R i j k l = -R i j l k) →
    (∀ i j k l, R i j k l + R j k i l + R k i j l = 0) →
    (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) *
          (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) =
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) ∧
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).trace = 7) →
    (∃ w x : Fin 16 → ℝ, ∑ i, w i * w i = 1 ∧ ∑ i, x i * x i = 1 ∧
      (Matrix.of fun l i => ∑ j, ∑ k, w j * w k * R i j k l).mulVec x = x ∧
      ∀ v : Fin 16 → ℝ, ∑ i, v i * w i = 0 → ∑ i, v i * x i = 0 →
      (Matrix.of fun l i => ∑ j, ∑ k, w j * w k * R i j k l).mulVec v = (Matrix.of fun l i => ∑ j, ∑ k, x j * x k * R i j k l).mulVec v) →
    (∃ e : Fin 5 → Fin 16 → ℝ, (∀ i j, ∑ a, e i a * e j a = if i = j then 1 else 0) ∧
      ∀ s t, s ≠ t → (Matrix.of fun l i => ∑ j, ∑ k, e s j * e s k * R i j k l).mulVec (e t) = e t)

theorem main : H1 → H2 → OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 R r1 r2 r3 hP hl hc
  obtain ⟨e, he, hj⟩ := hc
  obtain ⟨w, x, a1, a2, a3, a4⟩ := ex R (e 0) (e 1) (by simpa using he 0 0) (by simpa using he 1 1)
    (hj 0 1 (by decide))
  exact h2 R r1 r2 r3 hP ⟨w, x, a1, a2, a3, h1 R r1 r2 r3 hP w x a1 a2 a3 a4⟩

end OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
