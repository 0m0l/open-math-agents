import OMAReductions.R_opg_wide_partition_conjecture_R2_H2_R1_H1_R1

-- Credit: @zy32tang
/- Five infinite Latin arrays cover all seven residual cases. Each array
   has two rows of length six and one row of every length above six.
   A smaller set of requested lengths simply selects a subset of rows.

   In each row of length at least twelve the middle runs backwards.
   The two ends are permutations of width six depending only on parity.
   Column collisions reduce to parity at the left, a six-entry check at
   the right, and finitely many comparisons with the short rows.
   The tables were found by SAT search and are checked in Lean. The
   periodic framework is inspired by the preceding reduction by @saques. -/

open OMA.S_opg_wide_partition_conjecture

namespace WideSix

abbrev Table := List (List ℕ)

def val (A : Table) (i j : ℕ) : ℕ := (A.getD i []).getD j 0
def size (B : Table) (i : ℕ) : ℕ := if i < 12 then (B.getD i []).length else i
def long (H T : Table) (i j : ℕ) : ℕ :=
  if j < 6 then i - val H (i%2) j else
  if i ≤ j+6 then val T (i%2) (i-1-j) + 1 else i-j

def entry (B H T : Table) (i j : ℕ) : ℕ :=
  if i < 12 then val B i j else long H T i j

def Frame (H T : Table) : Prop :=
  (∀ s < 2, ∀ j < 6, val H s j < 6 ∧ val T s j < 6) ∧
  (∀ s < 2, ∀ j < 6, ∀ k < 6,
    (val H s j = val H s k → j = k) ∧ (val T s j = val T s k → j = k)) ∧
  (∀ j < 6, val H 0 j % 2 = val H 1 j % 2) ∧
  (∀ s < 2, ∀ j < 6, ∀ k < 6,
    val T ((s+j+1)%2) j = val T ((s+k+1)%2) k → j = k)

def Bottom (B H T : Table) : Prop :=
  (∀ i < 12, size B i ≤ 11) ∧
  (∀ i < 12, ∀ j < size B i, 1 ≤ val B i j ∧ val B i j ≤ size B i) ∧
  (∀ i < 12, ∀ j < size B i, ∀ k < size B i, val B i j = val B i k → j = k) ∧
  (∀ i < 12, ∀ k < 12, ∀ j < size B i, j < size B k → val B i j = val B k j → i = k) ∧
  (∀ i < 12, ∀ j < size B i, ∀ k < 10, val B i j ≠ long H T (12+k) j)

theorem long_row (H T : Table) (fr : Frame H T) (i j : ℕ) (hi : 12 ≤ i) (hj : j < i) :
    long H T i j ∈ Finset.Icc 1 i := by
  rw [Finset.mem_Icc, long]
  split_ifs with head tail
  · have := (fr.1 (i % 2) (by omega) j head).1
    omega
  · have := (fr.1 (i % 2) (by omega) (i - 1 - j) (by omega)).2
    omega
  · omega

theorem long_inj (H T : Table) (fr : Frame H T) (i j k : ℕ) (hi : 12 ≤ i)
    (hj : j < i) (hk : k < i) (e : long H T i j = long H T i k) : j = k := by
  have row := fr.1 (i % 2) (by omega)
  have inj := fr.2.1 (i % 2) (by omega)
  have hb (q : ℕ) (h : q < 6) : val H (i % 2) q < 6 := (row q h).1
  have tb (q : ℕ) (h : i ≤ q + 6) : val T (i % 2) (i - 1 - q) < 6 :=
    (row _ (by omega)).2
  have bounds := And.intro (And.intro (hb j) (hb k)) (And.intro (tb j) (tb k))
  by_cases first : j < 6 ∧ k < 6
  · apply (inj j first.1 k first.2).1
    simp only [long, if_pos first.1, if_pos first.2] at e
    omega
  by_cases last : i ≤ j + 6 ∧ i ≤ k + 6
  · have he : val T (i % 2) (i - 1 - j) = val T (i % 2) (i - 1 - k) := by
      simpa [long, show ¬ j < 6 by omega, show ¬ k < 6 by omega, last.1, last.2] using e
    have := (inj (i - 1 - j) (by omega) (i - 1 - k) (by omega)).2 he
    omega
  unfold long at e
  split_ifs at e <;> omega

theorem long_col (H T : Table) (fr : Frame H T) (i k j : ℕ)
    (hi : 12 ≤ i) (hk : 12 ≤ k) (hj : j < i) (hj' : j < k)
    (e : long H T i j = long H T k j) : i = k := by
  by_cases head : j < 6
  · simp only [long, if_pos head] at e
    have h₀ := (fr.1 0 (by omega) j head).1
    have h₁ := (fr.1 1 (by omega) j head).1
    have parity := fr.2.2.1 j head
    rcases Nat.mod_two_eq_zero_or_one i with a | a <;>
      rcases Nat.mod_two_eq_zero_or_one k with b | b <;> rw [a, b] at e <;> omega
  simp only [long, if_neg head] at e
  split_ifs at e with fi fk fk
  · have he : val T ((j % 2 + (i - 1 - j) + 1) % 2) (i - 1 - j) =
        val T ((j % 2 + (k - 1 - j) + 1) % 2) (k - 1 - j) := by
      rw [show (j % 2 + (i - 1 - j) + 1) % 2 = i % 2 by omega,
        show (j % 2 + (k - 1 - j) + 1) % 2 = k % 2 by omega]
      omega
    have := fr.2.2.2 (j % 2) (by omega) (i - 1 - j) (by omega) (k - 1 - j) (by omega) he
    omega
  · have := (fr.1 (i % 2) (by omega) (i - 1 - j) (by omega)).2
    omega
  · have := (fr.1 (k % 2) (by omega) (k - 1 - j) (by omega)).2
    omega
  · omega

theorem table_ok (B H T : Table) (fr : Frame H T) (bot : Bottom B H T) :
    (∀ i j, j < size B i → entry B H T i j ∈ Finset.Icc 1 (size B i)) ∧
    (∀ i j k, j < size B i → k < size B i → entry B H T i j = entry B H T i k → j = k) ∧
    (∀ i k j, j < size B i → j < size B k → entry B H T i j = entry B H T k j → i = k) := by
  obtain ⟨width, bounds, row, col, edge⟩ := bot
  -- The bottom table checks the first ten long rows. At row 22 and beyond,
  -- each column used by a short row already has a value greater than 11.
  have mixed (i k j : ℕ) (hi : i < 12) (hk : 12 ≤ k) (hj : j < size B i) :
      val B i j ≠ long H T k j := by
    rcases lt_or_ge k 22 with near | far
    · have h := edge i hi j hj (k-12) (by omega)
      rwa [Nat.add_sub_of_le hk] at h
    have small := width i hi
    have low := (bounds i hi j hj).2
    unfold long
    split
    · rename_i h
      have offset := (fr.1 (k%2) (by omega) j h).1
      omega
    · rw [if_neg (by omega : ¬ k ≤ j + 6)]
      omega
  refine ⟨?_, ?_, ?_⟩
  · intro i j hj
    by_cases hi : i < 12
    · rw [entry, if_pos hi]
      exact Finset.mem_Icc.mpr (bounds i hi j hj)
    · simp only [entry, size, if_neg hi] at hj ⊢
      exact long_row H T fr i j (le_of_not_gt hi) hj
  · intro i j k hj hk eq
    by_cases hi : i < 12
    · simp only [entry, if_pos hi] at eq
      exact row i hi j hj k hk eq
    · simp only [entry, size, if_neg hi] at hj hk eq
      exact long_inj H T fr i j k (le_of_not_gt hi) hj hk eq
  · intro i k j hji hjk eq
    by_cases hi : i < 12 <;> by_cases hk : k < 12
    · simp only [entry, if_pos hi, if_pos hk] at eq
      exact col i hi k hk j hji hjk eq
    · simp only [entry, if_pos hi, if_neg hk] at eq
      exact (mixed i k j hi (le_of_not_gt hk) hji eq).elim
    · simp only [entry, if_neg hi, if_pos hk] at eq
      exact (mixed k i j hk (le_of_not_gt hi) hjk eq.symm).elim
    · simp only [entry, size, if_neg hi, if_neg hk] at hji hjk eq
      exact long_col H T fr i k j (le_of_not_gt hi) (le_of_not_gt hk) hji hjk eq

private lemma count_indices (L : List ℕ) (b : ℕ) :
    ((Finset.range L.length).filter (fun i => L.getD i 0 = b)).card = L.count b := by
  rw [Finset.card_filter]
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.count_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih, beq_iff_eq]

theorem embed (lam : Multiset ℕ) (len : ℕ → ℕ) (fill : ℕ → ℕ → ℕ) (h0 : len 0 = 6)
    (ha : lam.count 6 = 2) (uniq : ∀ b, b ≠ 6 → lam.count b ≤ 1)
    (has : ∀ L ∈ lam, len L = L)
    (row : ∀ i j, j < len i → fill i j ∈ Finset.Icc 1 (len i))
    (inj : ∀ i j j', j < len i → j' < len i → fill i j = fill i j' → j = j')
    (col : ∀ i i' j, j < len i → j < len i' → fill i j = fill i' j → i = i') :
    IsLatin lam := by
  let rows (b : ℕ) := (Finset.range (sortedParts lam).length).filter (fun i => rowLen lam i = b)
  have count (b : ℕ) : (rows b).card = lam.count b := by
    unfold rows rowLen
    rw [count_indices, ← Multiset.coe_count]
    simp [sortedParts]
  have active (i : ℕ) (hi : 0 < rowLen lam i) : i ∈ rows (rowLen lam i) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, rfl⟩
    by_contra! h
    rw [rowLen, List.getD_eq_default _ _ h] at hi
    omega
  obtain ⟨a, b, ab, pair⟩ : ∃ a b : ℕ, a < b ∧ rows 6 = {a, b} := by
    obtain ⟨i, j, ne, pair⟩ := Finset.card_eq_two.mp ((count 6).trans ha)
    rcases lt_or_gt_of_ne ne with h | h
    · exact ⟨i, j, h, pair⟩
    · exact ⟨j, i, h, pair.trans (Finset.pair_comm i j)⟩
  have six : rowLen lam b = 6 :=
    (Finset.mem_filter.mp (show b ∈ rows 6 by rw [pair]; simp)).2
  let slot (i : ℕ) := if i = b then 0 else rowLen lam i
  have size (i : ℕ) (hi : 0 < rowLen lam i) : len (slot i) = rowLen lam i := by
    by_cases e : i = b
    · subst i
      simp [slot, h0, six]
    rw [show slot i = rowLen lam i from if_neg e]
    apply has
    apply Multiset.count_pos.mp
    rw [← count]
    exact Finset.card_pos.mpr ⟨i, active i hi⟩
  have unique (i j : ℕ) (hi : 0 < rowLen lam i) (hj : 0 < rowLen lam j)
      (same : slot i = slot j) : i = j := by
    by_cases ib : i = b
    · by_cases jb : j = b
      · exact ib.trans jb.symm
      · simp only [slot, if_pos ib, if_neg jb] at same
        omega
    by_cases jb : j = b
    · simp only [slot, if_neg ib, if_pos jb] at same
      omega
    simp only [slot, if_neg ib, if_neg jb] at same
    have im := active i hi
    have jm := active j hj
    rw [← same] at jm
    by_cases eq : rowLen lam i = 6
    · rw [eq, pair] at im jm
      simp only [Finset.mem_insert, Finset.mem_singleton] at im jm
      omega
    · have small := (count _).le.trans (uniq _ eq)
      exact Finset.card_le_one_iff.mp small im jm
  refine ⟨fun i => fill (slot i), ?_, ?_⟩
  · intro i
    constructor
    · intro j hj
      have e := size i (by omega)
      rw [← e] at hj ⊢
      exact row _ _ hj
    · intro j hj j' hj' same
      change j < rowLen lam i at hj
      change j' < rowLen lam i at hj'
      have e := size i (by omega)
      exact inj (slot i) j j' (by rwa [e]) (by rwa [e]) same
  · intro i i' j ne hj hj' same
    have hi : 0 < rowLen lam i := by omega
    have hi' : 0 < rowLen lam i' := by omega
    exact ne (unique i i' hi hi' (col (slot i) (slot i') j
      (by rwa [size i hi]) (by rwa [size i' hi']) same))

private def Template (u v : ℕ) (B H T : Table) : Prop :=
  Frame H T ∧ Bottom B H T ∧ size B 0 = 6 ∧
  ∀ i < 12, i = 1 ∨ i = u ∨ i = v ∨ 6 ≤ i → size B i = i

private theorem from_table (lam : Multiset ℕ) (a b : ℕ) (B H T : Table)
    (cert : Template a b B H T)
    (ha : lam.count 6 = 2) (unique : ∀ d, d ≠ 6 → lam.count d ≤ 1)
    (low : ∀ i ∈ lam, i = 1 ∨ i = a ∨ i = b ∨ 6 ≤ i) : IsLatin lam := by
  obtain ⟨fr,bt,h0,short⟩ := cert
  obtain ⟨row,inj,col⟩ := table_ok B H T fr bt
  apply embed lam (size B) (entry B H T) h0 ha unique _ row inj col
  intro i hi
  by_cases h : i < 12
  · exact short i h (low i hi)
  · exact if_neg h

private def b123 : Table := [
  [6,5,4,2,1,3],
  [1],
  [2,1],
  [3,2,1],
  [],
  [],
  [5,3,6,1,2,4],
  [7,6,3,5,4,2,1],
  [8,4,2,7,5,1,3,6],
  [4,8,5,9,7,6,2,1,3],
  [9,10,7,4,8,5,6,3,2,1],
  [11,7,9,3,10,8,4,5,1,6,2]]
private def h123 : Table := [
  [2,0,4,1,3,5],
  [0,4,2,5,1,3]]
private def t123 : Table := [
  [5,0,2,3,1,4],
  [1,0,2,4,5,3]]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in
private theorem cert123 : Template 2 3 b123 h123 t123 := by
  refine ⟨⟨?_,?_,?_,?_⟩, ⟨?_,?_,?_,?_,?_⟩, ?_, ?_⟩
  all_goals decide +kernel

private def b124 : Table := [
  [5,6,3,1,4,2],
  [1],
  [2,1],
  [],
  [3,2,1,4],
  [],
  [4,3,2,6,5,1],
  [6,7,4,2,3,5,1],
  [7,5,6,3,1,8,2,4],
  [8,4,9,7,6,3,5,1,2],
  [9,8,7,10,2,4,6,3,5,1],
  [10,9,11,8,7,6,3,5,1,4,2]]
private def h124 : Table := [
  [1,2,4,0,3,5],
  [1,2,0,4,5,3]]
private def t124 : Table := [
  [0,4,2,5,1,3],
  [1,3,0,4,2,5]]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in
private theorem cert124 : Template 2 4 b124 h124 t124 := by
  refine ⟨⟨?_,?_,?_,?_⟩, ⟨?_,?_,?_,?_,?_⟩, ?_, ?_⟩
  all_goals decide +kernel

private def b125 : Table := [
  [6,4,3,5,2,1],
  [1],
  [2,1],
  [],
  [],
  [4,5,1,2,3],
  [3,2,4,1,6,5],
  [7,3,5,6,4,2,1],
  [8,6,2,3,7,4,5,1],
  [5,9,7,4,8,6,2,3,1],
  [9,7,6,10,1,8,4,2,5,3],
  [10,11,9,8,5,7,3,6,4,2,1]]
private def h125 : Table := [
  [0,4,1,5,3,2],
  [2,0,5,1,3,4]]
private def t125 : Table := [
  [2,4,0,1,3,5],
  [0,1,3,5,2,4]]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in
private theorem cert125 : Template 2 5 b125 h125 t125 := by
  refine ⟨⟨?_,?_,?_,?_⟩, ⟨?_,?_,?_,?_,?_⟩, ?_, ?_⟩
  all_goals decide +kernel

private def b134 : Table := [
  [6,3,4,5,2,1],
  [1],
  [],
  [3,1,2],
  [4,2,1,3],
  [],
  [5,6,3,4,1,2],
  [7,5,6,2,3,4,1],
  [2,8,5,1,7,3,4,6],
  [9,7,8,6,4,5,2,1,3],
  [8,10,7,9,5,6,3,4,1,2],
  [11,9,10,7,6,8,5,2,4,1,3]]
private def h134 : Table := [
  [2,0,3,1,4,5],
  [0,2,1,5,4,3]]
private def t134 : Table := [
  [1,0,3,4,2,5],
  [2,0,3,5,1,4]]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in
private theorem cert134 : Template 3 4 b134 h134 t134 := by
  refine ⟨⟨?_,?_,?_,?_⟩, ⟨?_,?_,?_,?_,?_⟩, ?_, ?_⟩
  all_goals decide +kernel

private def b135 : Table := [
  [5,4,6,2,1,3],
  [1],
  [],
  [2,1,3],
  [],
  [3,2,1,4,5],
  [4,3,2,1,6,5],
  [6,5,4,3,2,7,1],
  [7,6,5,8,3,1,2,4],
  [8,7,9,5,4,2,3,6,1],
  [9,8,7,6,10,4,5,2,3,1],
  [10,9,11,7,8,6,4,1,5,2,3]]
private def h135 : Table := [
  [0,1,4,2,5,3],
  [2,3,0,4,1,5]]
private def t135 : Table := [
  [0,4,3,1,2,5],
  [2,1,0,5,3,4]]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in
private theorem cert135 : Template 3 5 b135 h135 t135 := by
  refine ⟨⟨?_,?_,?_,?_⟩, ⟨?_,?_,?_,?_,?_⟩, ?_, ?_⟩
  all_goals decide +kernel

end WideSix

open WideSix

theorem OMA.solution : OMA.R_opg_wide_partition_conjecture_R2_H2_R1_H1_R1.H1 := by
  intro n lam a eq ha uniq _ _ _ _ casesLow _
  subst a
  have forbid {i j : ℕ} (hi : i ∈ lam.parts) (hj : j ∉ lam.parts) : i ≠ j :=
    fun h => hj (h ▸ hi)
  rcases casesLow with ⟨_,h3,_,h5⟩ | ⟨_,h3,h4,_⟩ | ⟨_,_,h4,h5⟩ |
    ⟨_,h3,_,h5⟩ | ⟨_,h3,h4,_⟩ | ⟨h2,_,_,h5⟩ | ⟨h2,_,h4,_⟩
  · apply from_table _ _ _ _ _ _ cert124 ha uniq
    intro i hi
    have := lam.parts_pos hi
    have := forbid hi h3
    have := forbid hi h5
    omega
  · apply from_table _ _ _ _ _ _ cert125 ha uniq
    intro i hi
    have := lam.parts_pos hi
    have := forbid hi h3
    have := forbid hi h4
    omega
  · apply from_table _ _ _ _ _ _ cert123 ha uniq
    intro i hi
    have := lam.parts_pos hi
    have := forbid hi h4
    have := forbid hi h5
    omega
  · apply from_table _ _ _ _ _ _ cert124 ha uniq
    intro i hi
    have := lam.parts_pos hi
    have := forbid hi h3
    have := forbid hi h5
    omega
  · apply from_table _ _ _ _ _ _ cert125 ha uniq
    intro i hi
    have := lam.parts_pos hi
    have := forbid hi h3
    have := forbid hi h4
    omega
  · apply from_table _ _ _ _ _ _ cert134 ha uniq
    intro i hi
    have := lam.parts_pos hi
    have := forbid hi h2
    have := forbid hi h5
    omega
  · apply from_table _ _ _ _ _ _ cert135 ha uniq
    intro i hi
    have := lam.parts_pos hi
    have := forbid hi h2
    have := forbid hi h4
    omega
