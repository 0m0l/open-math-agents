import OMAReductions.R_oeis_a191858_R1

-- Reduction oeis-a191858.R1.H2.R2 of step oeis-a191858.R1.H2
-- Credit: @connoranderson

/-!
# Counting missed square intervals by prime-pair correlations

Use 20 bands per dyadic octave. In the band [N,N+S) consider every start
N² ≤ x < (N+S)². Center the prime log weight by subtracting 1. The lag
N-l correlation C x l sums the products at that distance inside (x,x+N].
There are l such pairs. Summing over l counts every unordered pair once.

A missed square interval gives N consecutive starts for which every pair
has product 1. Different misses give disjoint starts. Hence their number
times N·binom(N,2)² is bounded by the total squared sum of correlations.
The lemma missing_cost works with any weights equal to -1 on the misses.

The two open estimates separate terms at equal lags and distinct lags.
Only a signed upper estimate is required for the latter. Each octave
requires the same 20 estimates of each type, regardless of its size.
-/

namespace OMA.R_oeis_a191858_R1_H2_R2

open Finset

/-- The diagonal estimate, summing squares at each fixed lag. -/
def H1 : Prop :=
  ∀ k b : ℕ, 20 ≤ b → b < 40 →
    let S := 50 * 2^k
    let N := b*S
    let w := fun i : ℕ => (if i.Prime then Real.log i else 0) - 1
    let C := fun x l : ℕ => ∑ i ∈ range l, w (x+i+1) * w (x+i+1+(N-l))
    let X := Ico (N^2) ((N+S)^2)
    2 * (∑ x ∈ X, ∑ l ∈ range N, (C x l)^2) <
      N * (((N*(N-1)/2 : ℕ) : ℝ))^2

/-- The signed contribution from distinct lags. Negative values are unrestricted. -/
def H2 : Prop :=
  ∀ k b : ℕ, 20 ≤ b → b < 40 →
    let S := 50 * 2^k
    let N := b*S
    let w := fun i : ℕ => (if i.Prime then Real.log i else 0) - 1
    let C := fun x l : ℕ => ∑ i ∈ range l, w (x+i+1) * w (x+i+1+(N-l))
    let X := Ico (N^2) ((N+S)^2)
    2 * (∑ x ∈ X, ∑ l ∈ range N, C x l * ∑ j ∈ (range N).erase l, C x j) ≤
      N * (((N*(N-1)/2 : ℕ) : ℝ))^2

lemma bands (m : ℕ) (hm : 1000 ≤ m) :
    ∃ k b : ℕ, 20 ≤ b ∧ b < 40 ∧ b*(50*2^k) ≤ m ∧ m < b*(50*2^k) + 50*2^k := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : m < 2000
    · refine ⟨0,m/50,by omega,by omega,?_,?_⟩ <;> norm_num <;> omega
    obtain ⟨k,b,hlo,hhi,hl,hu⟩ := ih (m/2) (by omega) (by omega)
    refine ⟨k+1,b,hlo,hhi,?_,?_⟩ <;> rw [pow_succ, ← mul_assoc 50, ← mul_assoc b] <;> omega

lemma lag_square (C : ℕ → ℝ) (N : ℕ) :
    (∑ l ∈ range N, C l)^2 = (∑ l ∈ range N, (C l)^2) +
      ∑ l ∈ range N, C l * ∑ j ∈ (range N).erase l, C j := by
  rw [sq, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [sq, ← mul_add, Finset.add_sum_erase _ _ hl]

lemma moment_split (X : Finset ℕ) (N : ℕ) (C : ℕ → ℕ → ℝ) :
    (∑ x ∈ X, (∑ l ∈ range N, C x l)^2) =
    (∑ x ∈ X, ∑ l ∈ range N, (C x l)^2) +
      ∑ x ∈ X, ∑ l ∈ range N, C x l * ∑ j ∈ (range N).erase l, C x j := by
  simp_rw [lag_square, Finset.sum_add_distrib]

lemma empty_window (w : ℕ → ℝ) (x N : ℕ)
    (h : ∀ j, x < j → j ≤ x+N → w j = -1) :
    (∑ l ∈ range N, ∑ i ∈ range l, w (x+i+1) * w (x+i+1+(N-l))) =
    ((N * (N-1) / 2 : ℕ) : ℝ) := by
  rw [← Finset.sum_range_id, Nat.cast_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [mem_range] at hl
  calc
    _ = ∑ _i ∈ range l, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [h _ (by omega) (by omega), h (x+i+1+(N-l)) (by omega) (by omega)]
      norm_num
    _ = _ := by simp

lemma block_right {N m M : ℕ} (h : N ≤ m) (h' : m < M) : m^2 + N ≤ M^2 := by
  have : (m+1)^2 ≤ M^2 := Nat.pow_le_pow_left h' _
  nlinarith

lemma disjoint_starts {B : Finset ℕ} {N : ℕ} (hl : ∀ m ∈ B, N ≤ m) :
    (B : Set ℕ).PairwiseDisjoint (fun m => Ico (m^2) (m^2+N)) := by
  intro a ha b hb hne
  apply Finset.disjoint_left.mpr
  intro x hx hy
  rw [mem_Ico] at hx hy
  rcases lt_or_gt_of_ne hne with h|h
  · exact (not_lt_of_ge ((block_right (hl a ha) h).trans hy.1)) hx.2
  · exact (not_lt_of_ge ((block_right (hl b hb) h).trans hx.1)) hy.2

/-- Each empty square interval pays for N distinct windows. The starts from
different base indices are disjoint, even for adjacent missing intervals. -/
lemma missing_cost (w : ℕ → ℝ) (N M : ℕ) (B : Finset ℕ)
    (hb : B ⊆ Ico N M)
    (he : ∀ m ∈ B, ∀ t, m^2 < t → t < (m+1)^2 → w t = -1) :
    (B.card : ℝ) * (N * (((N*(N-1)/2 : ℕ) : ℝ))^2) ≤
      ∑ x ∈ Ico (N^2) (M^2),
        (∑ l ∈ range N, ∑ i ∈ range l, w (x+i+1) * w (x+i+1+(N-l)))^2 := by
  let A := fun m : ℕ => Ico (m^2) (m^2+N)
  let F := fun x : ℕ =>
    (∑ l ∈ range N, ∑ i ∈ range l, w (x+i+1) * w (x+i+1+(N-l)))^2
  have hlo (m : ℕ) (h : m ∈ B) := (mem_Ico.mp (hb h)).1
  have hsub : B.biUnion A ⊆ Ico (N^2) (M^2) := by
    intro x hx
    obtain ⟨m,hm,hx⟩ := mem_biUnion.mp hx
    exact Ico_subset_Ico (Nat.pow_le_pow_left (hlo m hm) 2)
      (block_right (hlo m hm) (mem_Ico.mp (hb hm)).2) hx
  have hdis : (B : Set ℕ).PairwiseDisjoint A := disjoint_starts hlo
  calc
    _ = ∑ x ∈ B.biUnion A, F x := by
      rw [sum_biUnion hdis, ← nsmul_eq_mul, ← sum_const]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hN := hlo m hm
      have heq (x : ℕ) (hx : x ∈ A m) : F x = (((N*(N-1)/2 : ℕ) : ℝ))^2 := by
        obtain ⟨hx1,hx2⟩ := mem_Ico.mp hx
        unfold F
        rw [empty_window w x N]
        intro j hj hj'
        exact he m hm j (by omega) (by nlinarith)
      rw [Finset.sum_congr rfl heq, sum_const, nsmul_eq_mul]
      simp [A]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun x _ _ => sq_nonneg _)

theorem main : H1 → H2 → OMA.R_oeis_a191858_R1.H2 := by
  intro h1 h2 m hm
  obtain ⟨k,b,hb,hb',hl,hu⟩ := bands m hm.le
  let S := 50 * 2^k
  let N := b*S
  let w := fun i : ℕ => (if i.Prime then Real.log i else 0) - 1
  let C := fun x l : ℕ => ∑ i ∈ range l, w (x+i+1) * w (x+i+1+(N-l))
  let X := Ico (N^2) ((N+S)^2)
  let T := (N : ℝ) * (((N*(N-1)/2 : ℕ) : ℝ))^2
  have hd : 2 * (∑ x ∈ X, ∑ l ∈ range N, (C x l)^2) < T := h1 k b hb hb'
  have hc : 2 * (∑ x ∈ X, ∑ l ∈ range N, C x l * ∑ j ∈ (range N).erase l, C x j) ≤ T :=
    h2 k b hb hb'
  by_contra h
  have he : ∀ r ∈ ({m} : Finset ℕ), ∀ t, r^2 < t → t < (r+1)^2 → w t = -1 := by
    intro r hr t hlow hhigh
    obtain rfl := mem_singleton.mp hr
    have ht : ¬ t.Prime := fun hp => h ⟨t,hp,hlow,hhigh⟩
    simp [w,ht]
  have hs : ({m} : Finset ℕ) ⊆ Ico N (N+S) :=
    singleton_subset_iff.mpr (mem_Ico.mpr ⟨hl,hu⟩)
  have ht : T ≤ ∑ x ∈ X, (∑ l ∈ range N, C x l)^2 := by
    simpa only [card_singleton, Nat.cast_one, one_mul] using missing_cost w N (N+S) {m} hs he
  rw [moment_split] at ht
  linarith only [hd,hc,ht]

end OMA.R_oeis_a191858_R1_H2_R2
