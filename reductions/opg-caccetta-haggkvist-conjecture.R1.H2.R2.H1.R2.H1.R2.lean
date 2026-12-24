import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2_H1_R2

/-!
# Opposite vertices of directed quadrilaterals

Average each row of the sign matrix over the out-neighbors of a vertex,
using the positive right solution as weights. Twice this average plus the
corresponding transposed entry has positive total weighted sum. Arcs give
a nonpositive contribution after symmetrizing within each out-neighborhood.
Thus some missing pair has two opposite path shares summing to more than
one. Each share is the fraction of the source's outgoing weight that can
reach the other endpoint in one further step.

The remaining questions concern a separating vector for a quadrilateral
without a common successor, and a bound on opposite path shares when every
quadrilateral has common successors and common predecessors on both diagonals.
-/

namespace OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2_H1_R2_H1_R2

open Finset
open scoped Matrix

variable {I : Type} [Fintype I]

private noncomputable def outs (M : Matrix I I ℝ) (i : I) : Finset I :=
  univ.filter fun j => 0 < M i j

private noncomputable def avg (M : Matrix I I ℝ) (x : I → ℝ) (i k : I) : ℝ :=
  (∑ j ∈ outs M i, x j * M j k) / (∑ j ∈ outs M i, x j)

private noncomputable def score (M : Matrix I I ℝ) (x : I → ℝ) (i k : I) : ℝ :=
  2 * avg M x i k + M k i

private lemma denom (M : Matrix I I ℝ) (x : I → ℝ)
    (hx : ∀ i, 0 < x i) (hr : M *ᵥ x = fun _ => 1) (i : I) :
    0 < ∑ j ∈ outs M i, x j := by
  apply sum_pos (fun j _ => hx j)
  by_contra h
  have hi := congrFun hr i
  change (∑ j, M i j * x j) = 1 at hi
  have hn : ∑ j, M i j * x j ≤ 0 := by
    refine sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg ?_ (hx j).le
    exact le_of_not_gt fun hp => h ⟨j, mem_filter.mpr ⟨mem_univ _, hp⟩⟩
  linarith

private lemma avg_sum (M : Matrix I I ℝ) (x : I → ℝ)
    (hx : ∀ i, 0 < x i) (hr : M *ᵥ x = fun _ => 1) (i : I) :
    ∑ k, x k * avg M x i k = 1 := by
  simp only [avg, ← mul_div_assoc, ← sum_div, mul_sum]
  rw [sum_comm, div_eq_iff (denom M x hx hr i).ne', one_mul]
  refine sum_congr rfl fun j _ => ?_
  have hj := congrFun hr j
  change (∑ k, M j k * x k) = 1 at hj
  simp_rw [show ∀ k, x k * (x j * M j k) = x j * (M j k * x k) from fun k => by ring]
  rw [← mul_sum, hj, mul_one]

private lemma total (M : Matrix I I ℝ) (x : I → ℝ)
    (hx : ∀ i, 0 < x i) (hr : M *ᵥ x = fun _ => 1) :
    ∑ i, ∑ k, x i * x k * score M x i k = 3 * ∑ i, x i := by
  simp only [score, mul_add, sum_add_distrib]
  have a : ∑ i, ∑ k, x i * x k * (2 * avg M x i k) = 2 * ∑ i, x i := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp_rw [show ∀ k, x i * x k * (2 * avg M x i k) =
      2 * x i * (x k * avg M x i k) from fun k => by ring]
    rw [← mul_sum, avg_sum M x hx hr, mul_one]
  have b : ∑ i, ∑ k, x i * x k * M k i = ∑ k, x k := by
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    have hk := congrFun hr k
    change (∑ i, M k i * x i) = 1 at hk
    simp_rw [show ∀ i, x i * x k * M k i = x k * (M k i * x i) from fun i => by ring]
    rw [← mul_sum, hk, mul_one]
  rw [a, b]
  ring

omit [Fintype I] in
private lemma internal (M : Matrix I I ℝ) (x : I → ℝ)
    (hx : ∀ i, 0 < x i) (hs : ∀ i j, M i j + M j i ≤ 1) (S : Finset I) :
    2 * (∑ k ∈ S, x k * ∑ j ∈ S, x j * M j k) ≤
      (∑ k ∈ S, x k) * ∑ j ∈ S, x j := by
  rw [two_mul]
  simp only [mul_sum, sum_mul]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  nlinarith only [mul_le_mul_of_nonneg_left (hs k j) (mul_pos (hx k) (hx j)).le]

private lemma arc_sum (M : Matrix I I ℝ) (x : I → ℝ)
    (hx : ∀ i, 0 < x i) (hr : M *ᵥ x = fun _ => 1)
    (hs : ∀ i j, M i j + M j i ≤ 1)
    (hb : ∀ i j, 0 < M i j → M j i = -1) (i : I) :
    ∑ k ∈ outs M i, x i * x k * score M x i k ≤ 0 := by
  have rewriteScore (k : I) (hk : k ∈ outs M i) :
      x i * x k * score M x i k = x i * (2 * (x k * avg M x i k) - x k) := by
    rw [score, hb i k (mem_filter.mp hk).2]
    ring
  rw [sum_congr rfl rewriteScore, ← mul_sum]
  apply mul_nonpos_of_nonneg_of_nonpos (hx i).le
  rw [sum_sub_distrib, ← mul_sum, sub_nonpos]
  simp only [avg, ← mul_div_assoc, ← sum_div]
  rw [div_le_iff₀ (denom M x hx hr i)]
  exact internal M x hx hs (outs M i)

private lemma opposite [Nonempty I] (M : Matrix I I ℝ) (x : I → ℝ)
    (hx : ∀ i, 0 < x i) (hr : M *ᵥ x = fun _ => 1)
    (hs : ∀ i j, M i j + M j i ≤ 1)
    (hb : ∀ i j, 0 < M i j → M j i = -1)
    (hz : ∀ i k, i = k ∨ 0 < M k i → score M x i k ≤ 0) :
    ∃ i k, i ≠ k ∧ M i k ≤ 0 ∧ M k i ≤ 0 ∧ 0 < score M x i k + score M x k i := by
  let f (i k : I) := if 0 < M i k then (0 : ℝ) else x i * x k * score M x i k
  have fp : 0 < ∑ i, ∑ k, f i k := by
    have hp : 0 < ∑ i, x i := sum_pos (fun i _ => hx i) univ_nonempty
    apply lt_of_lt_of_le (show 0 < ∑ i, ∑ k, x i * x k * score M x i k by
      rw [total M x hx hr]; positivity)
    refine sum_le_sum fun i _ => ?_
    have he : ∑ k, x i * x k * score M x i k =
        (∑ k ∈ outs M i, x i * x k * score M x i k) + ∑ k, f i k := by
      rw [outs, sum_filter, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by unfold f; split <;> simp
    rw [he]
    exact add_le_of_nonpos_left (arc_sum M x hx hr hs hb i)
  by_contra! hn
  have pair (i k : I) : f i k + f k i ≤ 0 := by
    unfold f
    by_cases ha : 0 < M i k
    · rw [if_pos ha, if_neg (by linarith [hb i k ha] : ¬ 0 < M k i), zero_add]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_pos (hx k) (hx i)).le (hz k i (.inr ha))
    rw [if_neg ha]
    by_cases hc : 0 < M k i
    · rw [if_pos hc, add_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_pos (hx i) (hx k)).le (hz i k (.inr hc))
    rw [if_neg hc, mul_comm (x k) (x i), ← mul_add]
    apply mul_nonpos_of_nonneg_of_nonpos (mul_pos (hx i) (hx k)).le
    by_cases he : i = k
    · exact add_nonpos (hz i k (.inl he)) (hz k i (.inl he.symm))
    exact hn i k he (le_of_not_gt ha) (le_of_not_gt hc)
  have h : ∑ i, ∑ k, (f i k + f k i) ≤ 0 :=
    sum_nonpos fun i _ => sum_nonpos fun k _ => pair i k
  simp only [sum_add_distrib] at h
  conv_lhs at h => rhs; rw [sum_comm]
  linarith

private noncomputable def share (M : Matrix I I ℝ) (x : I → ℝ) (i k : I) : ℝ :=
  (∑ j ∈ outs M i, if 0 < M j k then x j else 0) / (∑ j ∈ outs M i, x j)

private lemma share_le (M : Matrix I I ℝ) (x : I → ℝ)
    (hx : ∀ i, 0 < x i) (hr : M *ᵥ x = fun _ => 1) (i k : I) :
    share M x i k ≤ 1 := by
  rw [share, div_le_iff₀ (denom M x hx hr i), one_mul]
  exact sum_le_sum fun j _ => by split <;> simp [(hx j).le]

private lemma via (M : Matrix I I ℝ) (x : I → ℝ) (i k : I)
    (hp : 0 < share M x i k) : ∃ j, 0 < M i j ∧ 0 < M j k := by
  by_contra! hn
  have h : (∑ j ∈ outs M i, if 0 < M j k then x j else 0) = 0 :=
    sum_eq_zero fun j hj => if_neg (not_lt.mpr (hn j (mem_filter.mp hj).2))
  simp [share, h] at hp

private lemma heavy [Nonempty I] (M : Matrix I I ℝ) (x : I → ℝ)
    (hd : ∀ i, M i i = 0) (he : ∀ i j, i ≠ j → M i j = -1 ∨ M i j = 2)
    (ho : ∀ i j, 0 < M i j → M j i ≤ 0)
    (hx : ∀ i, 0 < x i) (hr : M *ᵥ x = fun _ => 1)
    (ht : ¬ ∃ a b c, 0 < M a b ∧ 0 < M b c ∧ 0 < M c a) :
    ∃ i j k l, 0 < M i j ∧ 0 < M j k ∧ 0 < M k l ∧ 0 < M l i ∧
      1 < share M x i k + share M x k i := by
  have off (i j : I) (h : i ≠ j) (hij : M i j ≤ 0) : M i j = -1 :=
    (he i j h).resolve_right (by linarith)
  have rev (i j : I) (h : 0 < M i j) : M j i = -1 :=
    off j i (by rintro rfl; linarith [hd j]) (ho i j h)
  have hs (i j : I) : M i j + M j i ≤ 1 := by
    by_cases hij : i = j
    · subst j; linarith [hd i]
    rcases he i j hij with h|h
    · rcases he j i (Ne.symm hij) with h'|h' <;> linarith
    · linarith [rev i j (by linarith)]
  have hz (i k : I) (h : i = k ∨ 0 < M k i) : score M x i k ≤ 0 := by
    have neg (j : I) (hj : j ∈ outs M i) : M j k = -1 := by
      have hij := (mem_filter.mp hj).2
      rcases h with rfl|hki
      · exact rev i j hij
      apply off j k
      · rintro rfl
        linarith [ho i j hij]
      exact le_of_not_gt fun hjk => ht ⟨i,j,k,hij,hjk,hki⟩
    have ha : avg M x i k = -1 := by
      rw [avg, div_eq_iff (denom M x hx hr i).ne', mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [neg j hj, mul_comm]
    rw [score, ha]
    by_cases hki : k = i
    · subst k; linarith [hd i]
    rcases he k i hki with e|e <;> linarith
  obtain ⟨i,k,hik,hi,hk,hpos⟩ := opposite M x hx hr hs rev hz
  have formula (a b : I) (hab : M a b ≤ 0) : avg M x a b = 3 * share M x a b - 1 := by
    rw [avg, share, ← mul_div_assoc, div_eq_iff (denom M x hx hr a).ne',
      sub_mul, div_mul_cancel₀ _ (denom M x hx hr a).ne', one_mul, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j hj => ?_
    have haj := (mem_filter.mp hj).2
    have hjb : j ≠ b := by rintro rfl; linarith
    rcases he j b hjb with h|h <;> rw [h] <;> norm_num; ring
  rw [score, score, formula i k hi, formula k i hk, off i k hik hi, off k i hik.symm hk] at hpos
  have big : 1 < share M x i k + share M x k i := by linarith
  obtain ⟨j,hij,hjk⟩ := via M x i k (by linarith [share_le M x hx hr k i])
  obtain ⟨l,hkl,hli⟩ := via M x k i (by linarith [share_le M x hx hr i k])
  exact ⟨i,j,k,l,hij,hjk,hkl,hli,big⟩

/-- A diagonal with disjoint successor sets should permit a signed decrease
of the total weight without decreasing any row image. -/
def H1 : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] [DecidableEq I] (M : Matrix I I ℝ) (x : I → ℝ),
    (∀ i, M i i = 0) → (∀ i j, i ≠ j → M i j = -1 ∨ M i j = 2) →
    (∀ i j, 0 < M i j → M j i ≤ 0) →
    (∀ i, 0 < x i) → M *ᵥ x = (fun _ => 1) →
    (¬ ∃ a b c, 0 < M a b ∧ 0 < M b c ∧ 0 < M c a) →
    (∃ i j k l, 0 < M i j ∧ 0 < M j k ∧ 0 < M k l ∧ 0 < M l i ∧
      ¬ ∃ t, 0 < M i t ∧ 0 < M k t) →
    ∃ z : I → ℝ, (∑ i, z i) < 0 ∧ ∀ i, 0 ≤ (M *ᵥ z) i

/-- When both kinds of common neighbors exist on every diagonal, bound
the two fractions of outgoing weight carried by opposite two-step paths. -/
def H2 : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] [DecidableEq I] (M : Matrix I I ℝ) (x : I → ℝ),
    (∀ i, M i i = 0) → (∀ i j, i ≠ j → M i j = -1 ∨ M i j = 2) →
    (∀ i j, 0 < M i j → M j i ≤ 0) →
    (∀ i, 0 < x i) → M *ᵥ x = (fun _ => 1) →
    (¬ ∃ a b c, 0 < M a b ∧ 0 < M b c ∧ 0 < M c a) →
    (∀ i j k l, 0 < M i j → 0 < M j k → 0 < M k l → 0 < M l i →
      (∃ t, 0 < M i t ∧ 0 < M k t) ∧ (∃ t, 0 < M t i ∧ 0 < M t k)) →
    let N := fun i => univ.filter fun j => 0 < M i j
    let p := fun i k => (∑ j ∈ N i, if 0 < M j k then x j else 0) / (∑ j ∈ N i, x j)
    ∀ i j k l, 0 < M i j → 0 < M j k → 0 < M k l → 0 < M l i → p i k + p k i ≤ 1

lemma common [Nonempty I] [DecidableEq I] (h : H1)
    (M : Matrix I I ℝ) (x y : I → ℝ)
    (hd : ∀ i, M i i = 0) (he : ∀ i j, i ≠ j → M i j = -1 ∨ M i j = 2)
    (ho : ∀ i j, 0 < M i j → M j i ≤ 0)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hr : M *ᵥ x = fun _ => 1) (hl : M.transpose *ᵥ y = fun _ => 1)
    (ht : ¬ ∃ a b c, 0 < M a b ∧ 0 < M b c ∧ 0 < M c a)
    (i j k l : I) (a : 0 < M i j) (b : 0 < M j k) (c : 0 < M k l) (d : 0 < M l i) :
    ∃ t, 0 < M i t ∧ 0 < M k t := by
  by_contra hn
  obtain ⟨z, hz, hz'⟩ := h I M x hd he ho hx hr ht ⟨i,j,k,l,a,b,c,d,hn⟩
  have hsum : (∑ i, y i * (M *ᵥ z) i) = ∑ j, z j := by
    simp only [Matrix.mulVec, dotProduct, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    have hj := congrFun hl j
    change (∑ i, M i j * y i) = 1 at hj
    simp_rw [show ∀ i, y i * (M i j * z j) = M i j * y i * z j from fun i => by ring]
    rw [← sum_mul, hj, one_mul]
  exact hz.not_ge (hsum ▸ sum_nonneg (fun i _ => mul_nonneg (hy i).le (hz' i)) :
    0 ≤ ∑ j, z j)

theorem main : H1 → H2 → OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2_H1_R2.H1 := by
  intro h1 h2 I _ _ _ M x y hd he ho hx hy hr hl
  by_contra ht
  have right := common h1 M x y hd he ho hx hy hr hl ht
  have left := common h1 M.transpose y x hd (fun i j h => he j i h.symm)
    (fun i j => ho j i) hy hx hl (by rw [Matrix.transpose_transpose, hr])
    (by rintro ⟨a,b,c,u,v,w⟩; exact ht ⟨a,c,b,w,v,u⟩)
  obtain ⟨i,j,k,l,a,b,c,d,big⟩ := heavy M x hd he ho hx hr ht
  apply big.not_ge
  exact h2 I M x hd he ho hx hr ht
    (fun s t u v e f g r => ⟨right s t u v e f g r, left s v u t r g f e⟩) i j k l a b c d

end OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2_H1_R2_H1_R2
