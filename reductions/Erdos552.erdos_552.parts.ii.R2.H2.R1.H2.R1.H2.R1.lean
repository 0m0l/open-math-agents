import OMAReductions.R_Erdos552_erdos_552_parts_ii_R2_H2_R1_H2_R1
import Mathlib

/-!
# A spectral test on the graph of missing common neighbors

In a regular graph without quadrilaterals, the square of the adjacency
matrix is determined by the pairs having no common neighbor. These pairs
form a regular graph of degree N - 1 - k(k-1), linear in k for fixed c in
the prescribed interval. Its matrix determines the squared eigenvalues.
The positive and negative parts of a putative root must have equal trace.

The converse uses only one global entry sum. Integrality and the trace of
the square force every entry of the signed root to be zero or one. Thus
the test loses no information, even when eigenvalues have multiplicities.
-/

namespace OMA.R_Erdos552_erdos_552_parts_ii_R2_H2_R1_H2_R1_H2_R1

open SimpleGraph Matrix Finset

/-- Split a real symmetric matrix into its positive and negative spectral parts. -/
def H1 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.IsSymm →
    ∃ P Q : Matrix (Fin n) (Fin n) ℝ,
      P.PosSemidef ∧ Q.PosSemidef ∧ P * Q = 0 ∧ A = P - Q

/-- Find an order at which no regular leave matrix permits an integral
signed square root with the two required scalar moments. -/
def H2 : Prop :=
  ∀ c K : ℕ, ∃ k : ℕ, K ≤ k ∧ k % 2 = 0 ∧ ∃ N : ℕ,
    (k + c + 1) ^ 2 ≤ N ∧ N < (k + c + 3) ^ 2 ∧
    ∀ D P Q : Matrix (Fin N) (Fin N) ℝ,
      D.IsSymm → (∀ i, D i i = 0) → (∀ i j, D i j = 0 ∨ D i j = 1) →
      (∀ i, ∑ j, D i j = (N : ℝ) - 1 - k * ((k : ℝ) - 1)) →
      P.PosSemidef → Q.PosSemidef → P * Q = 0 →
      (∀ i j, (P * P + Q * Q) i j + D i j = if i = j then (k : ℝ) else 1) →
      P.trace = Q.trace → (∑ i, ∑ j, (P - Q) i j) = (N : ℝ) * k →
      ¬ (∀ i j, ∃ z : ℤ, (P - Q) i j = (z : ℝ))

variable {N k : ℕ}

private theorem square_parts {P Q : Matrix (Fin N) (Fin N) ℝ}
    (hp : P.PosSemidef) (hq : Q.PosSemidef) (hz : P * Q = 0) :
    (P - Q) * (P - Q) = P * P + Q * Q := by
  have rev := congrArg Matrix.conjTranspose hz
  rw [conjTranspose_mul, hp.isHermitian.eq, hq.isHermitian.eq, conjTranspose_zero] at rev
  rw [sub_mul, mul_sub, mul_sub, hz, rev, sub_zero, zero_sub, sub_neg_eq_add]

private theorem four {G : SimpleGraph (Fin N)} {i j a b : Fin N}
    (h : i ≠ j) (d : a ≠ b) (ha : G.Adj i a) (ha' : G.Adj j a)
    (hb : G.Adj i b) (hb' : G.Adj j b) : (cycleGraph 4).IsContained G := by
  let f : Fin 4 → Fin N := ![i,a,j,b]
  have hi : Function.Injective f := by
    intro x y
    fin_cases x <;> fin_cases y <;>
      simp [f, h, h.symm, d, d.symm, ha.ne, ha'.ne, hb.ne, hb'.ne,
        ha.ne.symm, ha'.ne.symm, hb.ne.symm, hb'.ne.symm]
  refine ⟨⟨⟨f, ?_⟩, hi⟩⟩
  intro x y e
  fin_cases x <;> fin_cases y <;> first
    | exact (absurd e (by decide))
    | exact ha
    | exact hb
    | exact ha'
    | exact hb'
    | exact ha.symm
    | exact hb.symm
    | exact ha'.symm
    | exact hb'.symm

private theorem count (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (i j : Fin N) :
    (G.adjMatrix ℝ * G.adjMatrix ℝ) i j =
      ((univ.filter fun x => G.Adj i x ∧ G.Adj j x).card : ℝ) := by
  rw [Matrix.mul_apply, ← sum_boole]
  apply sum_congr rfl
  intro x _
  simp only [adjMatrix_apply, G.adj_comm (u := x) (v := j)]
  by_cases a : G.Adj i x <;> simp [a]

private theorem row (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (i : Fin N) :
    ∑ j, G.adjMatrix ℝ i j = G.degree i := by
  simp only [adjMatrix_apply, sum_boole, ← G.neighborFinset_eq_filter,
    card_neighborFinset_eq_degree]

/-- The leave is regular. The calculation counts all two-step walks from
each vertex, including the k walks that immediately return. -/
theorem leave (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (reg : ∀ i, G.degree i = k) (free : ¬ (cycleGraph 4).IsContained G) :
    ∃ D : Matrix (Fin N) (Fin N) ℝ, D.IsSymm ∧ (∀ i, D i i = 0) ∧
      (∀ i j, D i j = 0 ∨ D i j = 1) ∧
      (∀ i, ∑ j, D i j = (N : ℝ) - 1 - k * ((k : ℝ) - 1)) ∧
      ∀ i j, (G.adjMatrix ℝ * G.adjMatrix ℝ) i j + D i j =
        if i = j then (k : ℝ) else 1 := by
  let A := G.adjMatrix ℝ
  let D : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j =>
    (if i = j then (k : ℝ) else 1) - (A * A) i j
  have diag (i : Fin N) : D i i = 0 := by
    simp only [D, of_apply, A, if_true, adjMatrix_mul_self_apply_self, reg, sub_self]
  refine ⟨D, ?_, diag, ?_, ?_, ?_⟩
  · have sy : (A * A).IsSymm := by
      change (A * A)ᵀ = A * A
      rw [transpose_mul, show Aᵀ = A from G.isSymm_adjMatrix]
    change Dᵀ = D
    ext i j
    simp only [transpose_apply, D, of_apply, sy.apply i j, eq_comm (a := j) (b := i)]
  · intro i j
    by_cases h : i = j
    · exact Or.inl (h ▸ diag j)
    have small : (univ.filter fun x => G.Adj i x ∧ G.Adj j x).card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      obtain ⟨_, hia, hja⟩ := mem_filter.mp ha
      obtain ⟨_, hib, hjb⟩ := mem_filter.mp hb
      exact by_contra fun d => free (four h d hia hja hib hjb)
    simp only [D, of_apply, if_neg h, A, count]
    rcases Nat.eq_zero_or_pos (univ.filter fun x => G.Adj i x ∧ G.Adj j x).card with e | e
    · simp [e]
    · rw [le_antisymm small e]
      simp
  · intro i
    have walks : ∑ j, (A * A) i j = (k : ℝ) * k := by
      simp only [Matrix.mul_apply]
      rw [sum_comm]
      simp only [← Finset.mul_sum, A, row, reg, ← Finset.sum_mul]
    have total : ∑ j : Fin N, (if i = j then (k : ℝ) else 1) = (k : ℝ) - 1 + N := by
      have step (j : Fin N) : (if i = j then (k : ℝ) else 1) =
          (if i = j then (k : ℝ) - 1 else 0) + 1 := by split <;> ring
      simp [step, sum_add_distrib]
    simp only [D, of_apply, sum_sub_distrib, walks, total]
    ring
  · intro i j
    simp [D, A]

/-- Equality between the sum of the entries and the sum of their squares
forces integrality to sharpen to binary values. No row sums are assumed. -/
theorem binary_of_moments (B : Matrix (Fin N) (Fin N) ℝ) (symm : B.IsSymm)
    (integral : ∀ i j, ∃ z : ℤ, B i j = (z : ℝ))
    (diag : ∀ i, (B * B) i i = (k : ℝ))
    (total : (∑ i, ∑ j, B i j) = (N : ℝ) * k) :
    ∀ i j, B i j = 0 ∨ B i j = 1 := by
  have bound (i j : Fin N) : B i j ≤ B i j * B i j := by
    obtain ⟨z, hz⟩ := integral i j
    rw [hz]
    have le : z ≤ z * z := by
      rcases le_or_gt z 0 with h | h
      · exact h.trans (mul_self_nonneg z)
      · exact le_mul_of_one_le_right h.le (by omega)
    exact_mod_cast le
  have sumsq (i : Fin N) : ∑ j, B i j * B i j = (k : ℝ) := by
    rw [← diag i, Matrix.mul_apply]
    exact sum_congr rfl fun j _ => by rw [symm.apply i j]
  have eq : (∑ i, ∑ j, B i j) = ∑ i, ∑ j, B i j * B i j := by
    simp only [total, sumsq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  intro i j
  have r := (sum_eq_sum_iff_of_le (fun x _ => sum_le_sum fun y _ => bound x y)).mp
    eq i (mem_univ i)
  have e := (sum_eq_sum_iff_of_le (fun y _ => bound i y)).mp r j (mem_univ j)
  have prod : B i j * (B i j - 1) = 0 := by rw [mul_sub, mul_one, ← e, sub_self]
  exact (mul_eq_zero.mp prod).imp_right sub_eq_zero.mp

/-- Every failure of the matrix obstruction gives a graph at exactly the
same parameters. In fact, reconstruction needs only nonnegativity and
zero diagonal of the leave. -/
theorem reconstruct (D P Q : Matrix (Fin N) (Fin N) ℝ)
    (diag : ∀ i, D i i = 0) (nn : ∀ i j, 0 ≤ D i j)
    (hp : P.PosSemidef) (hq : Q.PosSemidef) (hz : P * Q = 0)
    (eq : ∀ i j, (P * P + Q * Q) i j + D i j = if i = j then (k : ℝ) else 1)
    (tr : P.trace = Q.trace) (total : (∑ i, ∑ j, (P - Q) i j) = (N : ℝ) * k)
    (integral : ∀ i j, ∃ z : ℤ, (P - Q) i j = (z : ℝ)) :
    ∃ G : SimpleGraph (Fin N), ¬ (cycleGraph 4).IsContained G ∧
      ∀ [DecidableRel G.Adj] (i : Fin N), G.degree i = k := by
  let B := P - Q
  have symm : B.IsSymm := (isHermitian_iff_isSymm.mp hp.isHermitian).sub
    (isHermitian_iff_isSymm.mp hq.isHermitian)
  have sq : B * B = P * P + Q * Q := square_parts hp hq hz
  have deg (i : Fin N) : (B * B) i i = (k : ℝ) := by
    rw [sq]
    simpa only [diag, add_zero, if_true] using eq i i
  have bits := binary_of_moments B symm integral deg total
  have zero : ∑ i, B i i = 0 := by
    change (P - Q).trace = 0
    rw [trace_sub, tr, sub_self]
  have noLoop (i : Fin N) : B i i = 0 := by
    have pos (x : Fin N) (_ : x ∈ univ) : 0 ≤ B x x := by
      rcases bits x x with h | h <;> simp [h]
    exact (sum_eq_zero_iff_of_nonneg pos).mp zero i (mem_univ i)
  let G := SimpleGraph.fromRel fun i j => B i j = 1
  have mat [DecidableRel G.Adj] : G.adjMatrix ℝ = B := by
    ext i j
    rw [adjMatrix_apply]
    by_cases e : i = j
    · subst j
      simp [noLoop]
    · have h : G.Adj i j ↔ B i j = 1 := by
        simp only [G, fromRel_adj, symm.apply i j, or_self]
        exact and_iff_right e
      rcases bits i j with b | b <;> simp [h, b]
  refine ⟨G, ?_, ?_⟩
  · classical
    rintro ⟨f⟩
    have ne : f 0 ≠ f 2 := f.injective.ne (by decide)
    have le : (B * B) (f 0) (f 2) ≤ 1 := by
      rw [sq]
      exact (le_add_of_nonneg_right (nn _ _)).trans_eq
        ((eq _ _).trans (if_neg ne))
    rw [← mat, count] at le
    have small : (univ.filter fun x => G.Adj (f 0) x ∧ G.Adj (f 2) x).card ≤ 1 := by
      exact_mod_cast le
    have same := card_le_one.mp small (f 1)
      (mem_filter.mpr ⟨mem_univ _, f.toHom.map_adj (by decide), f.toHom.map_adj (by decide)⟩)
      (f 3) (mem_filter.mpr ⟨mem_univ _, f.toHom.map_adj (by decide), f.toHom.map_adj (by decide)⟩)
    exact (by decide : (1 : Fin 4) ≠ 3) (f.injective same)
  · intro _ i
    have d := deg i
    rw [← mat, adjMatrix_mul_self_apply_self] at d
    exact_mod_cast d

theorem main : H1 → H2 → OMA.R_Erdos552_erdos_552_parts_ii_R2_H2_R1_H2_R1.H2 := by
  intro decomp obstruction c K
  obtain ⟨k, hk, even, n, lo, hi, test⟩ := obstruction c K
  refine ⟨k, hk, even, n, lo, hi, ?_⟩
  intro G _ reg
  by_contra free
  obtain ⟨D, symm, diag, bits, rows, eq⟩ := leave G reg free
  obtain ⟨P,Q,hp,hq,hz,splitA⟩ := decomp n (G.adjMatrix ℝ) G.isSymm_adjMatrix
  apply test D P Q symm diag bits rows hp hq hz
  · rw [← square_parts hp hq hz, ← splitA]
    exact eq
  · rw [← sub_eq_zero, ← trace_sub, ← splitA]
    simp [Matrix.trace, adjMatrix_apply]
  · rw [← splitA]
    simp only [row, reg, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  · rw [← splitA]
    intro i j
    rw [adjMatrix_apply]
    split
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩

end OMA.R_Erdos552_erdos_552_parts_ii_R2_H2_R1_H2_R1_H2_R1
