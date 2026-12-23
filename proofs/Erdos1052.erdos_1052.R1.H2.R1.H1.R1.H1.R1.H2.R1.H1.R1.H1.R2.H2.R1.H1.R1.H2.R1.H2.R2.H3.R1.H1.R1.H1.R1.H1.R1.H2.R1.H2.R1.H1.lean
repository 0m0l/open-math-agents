import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! A bounded successor check when the known window spends all six ternary units. -/
namespace Dense107

open Finset

private def weight (K : Finset ℕ) : ℚ := ∏ q ∈ K, (1 + 1/(q:ℚ))

private def tops (K : Finset ℕ) : Finset ℕ := K.filter (fun q ↦ ∀ r ∈ K, ¬ q ∣ r+1)

private def spent (K : Finset ℕ) : ℕ := ∑ q ∈ K, (q+1).factorization 3

private def target : ℚ := (9/8)^4

private def lower : ℚ := (((2:ℕ)^66 : ℕ):ℚ) * target / ((((2:ℕ)^66 : ℕ):ℚ)+1)

private def envelope (K : Finset ℕ) (cap : ℕ) : ℚ :=
  weight K * ((((cap:ℚ)+2)/cap)^(tops K).card * (((cap:ℚ)+2)/((cap:ℚ)-2))^(8-spent K))

private def excluded : Finset ℕ := {7,17,67,83,331,661}

private def successors (K : Finset ℕ) (lo cap twos : ℕ) : Finset ℕ :=
  ((Icc 1 twos).biUnion (fun a ↦ (tops K).powerset.image (fun U ↦ 2^a * (∏ t ∈ U,t) - 1))).filter
    (fun r ↦ lo < r ∧ r ≤ cap ∧ Nat.Prime r ∧ r ∉ excluded ∧ weight (insert r K) < target)

private def Impossible (K : Finset ℕ) (lo : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ excluded) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    T.filter (· ≤ lo) ≠ K

private theorem next {K : Finset ℕ} {lo cap twos : ℕ}
    (cap_ge : 4 ≤ cap) (cap_le : cap ≤ 2^66) (powers_cover : cap+1 ≤ 2^twos)
    (full : spent K = 6) (trimmed : envelope K cap ≤ lower)
    {p : ℕ} (prime : p.Prime) (high : 400 < p) (mod3 : p % 3 = 2) (far : 2^128 < p)
    {T : Finset ℕ} (allowed : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ excluded)
    (balance : (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r))
    (window : T.filter (· ≤ lo) = K) :
    ∃ r ∈ successors K lo cap twos, T.filter (· ≤ r) = insert r K := by
  have low : (2:ℕ)^66 < p := lt_of_le_of_lt (by decide) far
  have data := TernaryStructure.extract prime high mod3 (by decide : 4 ≤ 4) low allowed balance
  have aboveLower : lower < weight T := by
    have copy := data
    obtain ⟨_,_,_,_,_,_, bottom,_⟩ := copy
    change (((2:ℕ)^66 : ℕ):ℚ) * target < ((((2:ℕ)^66 : ℕ):ℚ)+1) * weight T at bottom
    unfold lower
    exact (div_lt_iff₀ (by positivity)).mpr (by rwa [mul_comm (weight T)])
  have included : K ⊆ T := by rw [← window]; exact filter_subset _ _
  have hit : ∃ r ∈ T \ K, r ≤ cap := by
    by_contra! absent
    have gap := TernaryStructure.gap (k := 4) (by decide) data
    have limit := gap K included cap cap_ge absent
    change weight T ≤ envelope K cap at limit
    exact (not_lt_of_ge (limit.trans trimmed)) aboveLower
  obtain ⟨z, hZ, hzCap⟩ := hit
  let r := (T \ K).min' ⟨z, hZ⟩
  have inDiff : r ∈ T \ K := min'_mem _ _
  have least : ∀ q ∈ T \ K, r ≤ q := fun q hq ↦ min'_le _ q hq
  obtain ⟨inT, absentK⟩ := mem_sdiff.mp inDiff
  have rCap : r ≤ cap := (least z hZ).trans hzCap
  have rAfter : lo < r := by
    by_contra! h
    exact absentK (window ▸ mem_filter.mpr ⟨inT,h⟩)
  have newSubset : insert r K ⊆ T := insert_subset inT included
  have underB : ∀ q ∈ insert r K, q ≤ (2:ℕ)^66 := by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact rCap.trans cap_le
    · have oldBound := (mem_filter.mp (window.symm ▸ hq)).2
      omega
  have finiteBudget := TernarySupport.Data.spent_le data newSubset underB
  change spent (insert r K) ≤ 6 at finiteBudget
  have zeroCharge : (r+1).factorization 3 = 0 := by
    unfold spent at finiteBudget
    rw [sum_insert absentK, show (∑ q ∈ K, (q+1).factorization 3) = 6 from full] at finiteBudget
    omega
  obtain ⟨a, aPos, U, used, shifted⟩ := TernarySupport.Data.least_shift data included inDiff least
  rw [zeroCharge, pow_zero, mul_one] at shifted
  have productPos : 0 < ∏ q ∈ U, q := prod_pos fun q hq ↦
    (allowed q (included (mem_filter.mp (used hq)).1)).1.pos
  have aLe : a ≤ twos := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    calc
      2^a ≤ 2^a * (∏ q ∈ U,q) := Nat.le_mul_of_pos_right _ productPos
      _ = r+1 := shifted.symm
      _ ≤ 2^twos := (Nat.add_le_add_right rCap 1).trans powers_cover
  have listed : r ∈ successors K lo cap twos := by
    apply mem_filter.mpr
    refine ⟨mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨aPos,aLe⟩, ?_⟩, ?_⟩
    · exact mem_image.mpr ⟨U, mem_powerset.mpr used, by omega⟩
    · exact ⟨rAfter, rCap, (allowed r inT).1, (allowed r inT).2.2,
        TernarySupport.Data.weight_lt data newSubset⟩
  refine ⟨r, listed, ?_⟩
  ext q
  constructor
  · intro member
    obtain ⟨member, small⟩ := mem_filter.mp member
    by_cases known : q ∈ K
    · exact mem_insert_of_mem known
    · have eq : q = r := small.antisymm (least q (mem_sdiff.mpr ⟨member,known⟩))
      exact mem_insert.mpr (Or.inl eq)
  · intro member
    rcases mem_insert.mp member with rfl | known
    · exact mem_filter.mpr ⟨inT, le_rfl⟩
    · have observed : q ∈ T.filter (· ≤ lo) := window.symm ▸ known
      exact mem_filter.mpr ⟨included known, (mem_filter.mp observed).2.trans rAfter.le⟩

private theorem of_successors {K : Finset ℕ} {lo cap twos : ℕ}
    (cap_ge : 4 ≤ cap) (cap_le : cap ≤ 2^66) (powers_cover : cap+1 ≤ 2^twos)
    (full : spent K = 6) (trimmed : envelope K cap ≤ lower)
    (branches : ∀ r ∈ successors K lo cap twos, Impossible (insert r K) r) : Impossible K lo := by
  intro p prime high mod3 far T allowed balance window
  obtain ⟨r, checked, newWindow⟩ := next cap_ge cap_le powers_cover full trimmed
    prime high mod3 far allowed balance window
  exact branches r checked p prime high mod3 far T allowed balance newWindow

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem node0 : Impossible {991,733,367,5,11,19,23,31,37,43,107} 991 := by
  refine of_successors (cap := 1482) (twos := 11)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) ?_
  intro r member
  have listed : successors {991,733,367,5,11,19,23,31,37,43,107} 991 1482 11 = ∅ := by
    decide +kernel
  rw [listed] at member
  exact (Finset.notMem_empty r member).elim

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem node1 : Impossible {733,367,5,11,19,23,31,37,43,107} 733 := by
  refine of_successors (cap := 1368) (twos := 11)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) ?_
  intro r member
  have listed : successors {733,367,5,11,19,23,31,37,43,107} 733 1368 11 = {991} := by
    decide +kernel
  rw [listed] at member
  obtain rfl := Finset.mem_singleton.mp member
  exact node0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem node2 : Impossible {991,367,5,11,19,23,31,37,43,107} 991 := by
  refine of_successors (cap := 1333) (twos := 11)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) ?_
  intro r member
  have listed : successors {991,367,5,11,19,23,31,37,43,107} 991 1333 11 = ∅ := by
    decide +kernel
  rw [listed] at member
  exact (Finset.notMem_empty r member).elim

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem node3 : Impossible {367,5,11,19,23,31,37,43,107} 367 := by
  refine of_successors (cap := 1240) (twos := 11)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) ?_
  intro r member
  have listed : successors {367,5,11,19,23,31,37,43,107} 367 1240 11 = {733,991} := by
    decide +kernel
  rw [listed] at member
  simp only [Finset.mem_insert, Finset.mem_singleton] at member
  rcases member with rfl | rfl
  · exact node1
  · exact node2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem node4 : Impossible {991,5,11,19,23,31,37,43,107} 991 := by
  refine of_successors (cap := 1109) (twos := 11)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) ?_
  intro r member
  have listed : successors {991,5,11,19,23,31,37,43,107} 991 1109 11 = ∅ := by
    decide +kernel
  rw [listed] at member
  exact (Finset.notMem_empty r member).elim

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem node5 : Impossible {5,11,19,23,31,37,43,107} 127 := by
  refine of_successors (cap := 1044) (twos := 11)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) ?_
  intro r member
  have listed : successors {5,11,19,23,31,37,43,107} 127 1044 11 = {367,991} := by
    decide +kernel
  rw [listed] at member
  simp only [Finset.mem_insert, Finset.mem_singleton] at member
  rcases member with rfl | rfl
  · exact node3
  · exact node4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem node6 : Impossible {3181,991,733,367,5,11,19,23,31,37,43,107,127} 3181 := by
  refine of_successors (cap := 4515) (twos := 13)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) ?_
  intro r member
  have listed : successors {3181,991,733,367,5,11,19,23,31,37,43,107,127} 3181 4515 13 = ∅ := by
    decide +kernel
  rw [listed] at member
  exact (Finset.notMem_empty r member).elim

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem node7 : Impossible {991,733,367,5,11,19,23,31,37,43,107,127} 991 := by
  refine of_successors (cap := 4650) (twos := 13)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) ?_
  intro r member
  have listed : successors {991,733,367,5,11,19,23,31,37,43,107,127} 991 4650 13 = {3181} := by
    decide +kernel
  rw [listed] at member
  obtain rfl := Finset.mem_singleton.mp member
  exact node6

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem node8 : Impossible {2293,733,367,5,11,19,23,31,37,43,107,127} 2293 := by
  refine of_successors (cap := 3693) (twos := 12)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) ?_
  intro r member
  have listed : successors {2293,733,367,5,11,19,23,31,37,43,107,127} 2293 3693 12 = ∅ := by
    decide +kernel
  rw [listed] at member
  exact (Finset.notMem_empty r member).elim

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem node9 : Impossible {3181,733,367,5,11,19,23,31,37,43,107,127} 3181 := by
  refine of_successors (cap := 3603) (twos := 12)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) ?_
  intro r member
  have listed : successors {3181,733,367,5,11,19,23,31,37,43,107,127} 3181 3603 12 = ∅ := by
    decide +kernel
  rw [listed] at member
  exact (Finset.notMem_empty r member).elim

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem node10 : Impossible {733,367,5,11,19,23,31,37,43,107,127} 733 := by
  refine of_successors (cap := 3766) (twos := 12)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) ?_
  intro r member
  have listed : successors {733,367,5,11,19,23,31,37,43,107,127} 733 3766 12 = {991,2293,3181} := by
    decide +kernel
  rw [listed] at member
  simp only [Finset.mem_insert, Finset.mem_singleton] at member
  rcases member with rfl | rfl | rfl
  · exact node7
  · exact node8
  · exact node9

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem node11 : Impossible {3181,991,367,5,11,19,23,31,37,43,107,127} 3181 := by
  refine of_successors (cap := 3364) (twos := 12)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) ?_
  intro r member
  have listed : successors {3181,991,367,5,11,19,23,31,37,43,107,127} 3181 3364 12 = ∅ := by
    decide +kernel
  rw [listed] at member
  exact (Finset.notMem_empty r member).elim

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem node12 : Impossible {991,367,5,11,19,23,31,37,43,107,127} 991 := by
  refine of_successors (cap := 3531) (twos := 12)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) ?_
  intro r member
  have listed : successors {991,367,5,11,19,23,31,37,43,107,127} 991 3531 12 = {3181} := by
    decide +kernel
  rw [listed] at member
  obtain rfl := Finset.mem_singleton.mp member
  exact node11

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem node13 : Impossible {2293,367,5,11,19,23,31,37,43,107,127} 2293 := by
  refine of_successors (cap := 2886) (twos := 12)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) ?_
  intro r member
  have listed : successors {2293,367,5,11,19,23,31,37,43,107,127} 2293 2886 12 = ∅ := by
    decide +kernel
  rw [listed] at member
  exact (Finset.notMem_empty r member).elim

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem node14 : Impossible {367,5,11,19,23,31,37,43,107,127} 367 := by
  refine of_successors (cap := 2997) (twos := 12)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) ?_
  intro r member
  have listed : successors {367,5,11,19,23,31,37,43,107,127} 367 2997 12 = {733,991,2293} := by
    decide +kernel
  rw [listed] at member
  simp only [Finset.mem_insert, Finset.mem_singleton] at member
  rcases member with rfl | rfl | rfl
  · exact node10
  · exact node12
  · exact node13

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem node15 : Impossible {1471,991,5,11,19,23,31,37,43,107,127} 1471 := by
  refine of_successors (cap := 2595) (twos := 12)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) ?_
  intro r member
  have listed : successors {1471,991,5,11,19,23,31,37,43,107,127} 1471 2595 12 = ∅ := by
    decide +kernel
  rw [listed] at member
  exact (Finset.notMem_empty r member).elim

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem node16 : Impossible {991,5,11,19,23,31,37,43,107,127} 991 := by
  refine of_successors (cap := 2385) (twos := 12)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) ?_
  intro r member
  have listed : successors {991,5,11,19,23,31,37,43,107,127} 991 2385 12 = {1471} := by
    decide +kernel
  rw [listed] at member
  obtain rfl := Finset.mem_singleton.mp member
  exact node15

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem node17 : Impossible {2293,1471,5,11,19,23,31,37,43,107,127} 2293 := by
  refine of_successors (cap := 2293) (twos := 12)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) ?_
  intro r member
  have listed : successors {2293,1471,5,11,19,23,31,37,43,107,127} 2293 2293 12 = ∅ := by
    decide +kernel
  rw [listed] at member
  exact (Finset.notMem_empty r member).elim

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem node18 : Impossible {1471,5,11,19,23,31,37,43,107,127} 1471 := by
  refine of_successors (cap := 2295) (twos := 12)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) ?_
  intro r member
  have listed : successors {1471,5,11,19,23,31,37,43,107,127} 1471 2295 12 = {2293} := by
    decide +kernel
  rw [listed] at member
  obtain rfl := Finset.mem_singleton.mp member
  exact node17

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem node19 : Impossible {5,11,19,23,31,37,43,107,127} 127 := by
  refine of_successors (cap := 2129) (twos := 12)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) ?_
  intro r member
  have listed : successors {5,11,19,23,31,37,43,107,127} 127 2129 12 = {367,991,1471} := by
    decide +kernel
  rw [listed] at member
  simp only [Finset.mem_insert, Finset.mem_singleton] at member
  rcases member with rfl | rfl | rfl
  · exact node14
  · exact node16
  · exact node18

theorem no107 : Impossible {5,11,19,23,31,37,43,107} 127 := node5

theorem no107127 : Impossible {5,11,19,23,31,37,43,107,127} 127 := node19


end Dense107

open Finset in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro p prime high residue far T allowed balance
  constructor
  · intro window
    apply Dense107.no107 p prime high residue far T allowed balance
    rw [window]
    decide +kernel
  · intro window
    apply Dense107.no107127 p prime high residue far T allowed balance
    rw [window]
    decide +kernel
