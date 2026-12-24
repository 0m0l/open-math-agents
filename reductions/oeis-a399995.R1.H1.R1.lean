import OMAReductions.R_oeis_a399995_R1

/-!
An occupancy certificate for the record-support step of A399995.

Charge each arrival the number of earlier occurrences of its value, capped at
three. For a value occurring c times the total charge is 0, 1, 3, 6, 9, ...
for c = 1, 2, 3, 4, 5, ... . Three units per occupied value plus this charge
pay for two units per position, one per singleton and one per occurrence
beyond the third. This is an identity for arbitrary finite lists.

The two open estimates concern the cumulative arrival cost and the population
of singletons. They do not require a bound on the largest multiplicity.
-/

namespace OMA.R_oeis_a399995_R1_H1_R1

open Finset OMA.S_oeis_a399995

/-- The total number of prior hits, counting at most three per arrival. -/
def H1 : Prop :=
  let t := fun i : ℕ => (lists i).getLast?.getD 0
  ∀ r : ℕ, 0 < r → (∀ k < r, t k < t r) → 54 < t r →
    let l := lists (r-1)
    7 * ((∑ i ∈ range l.length, min 3 ((l.take i).count (l.getD i 0))) + 5) ≤ 5 * r

/-- A lower bound on the number of values still seen exactly once. -/
def H2 : Prop :=
  let t := fun i : ℕ => (lists i).getLast?.getD 0
  ∀ r : ℕ, 0 < r → (∀ k < r, t k < t r) → 54 < t r →
    let l := lists (r-1)
    3 * r ≤ 14 * ((∑ x ∈ l.toFinset, if l.count x = 1 then 1 else 0) + 2)

theorem arrival (l : List ℕ) (x : ℕ) :
    (∑ i ∈ range (l ++ [x]).length,
      min 3 (((l ++ [x]).take i).count ((l ++ [x]).getD i 0))) =
    (∑ i ∈ range l.length, min 3 ((l.take i).count (l.getD i 0))) + min 3 (l.count x) := by
  rw [List.length_append, List.length_singleton, sum_range_succ]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have h := mem_range.mp hi
    rw [List.take_append_of_le_length h.le]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  · rw [List.take_append_of_le_length le_rfl]
    simp [List.getD_eq_getElem?_getD]

/-- When a value is appended only its own contribution changes. -/
theorem update_weight (l : List ℕ) (x : ℕ) (w : ℕ → ℕ) (h : w 0 = 0) :
    (∑ y ∈ (l ++ [x]).toFinset, w ((l ++ [x]).count y)) + w (l.count x) =
    (∑ y ∈ l.toFinset, w (l.count y)) + w (l.count x + 1) := by
  have hs : (l ++ [x]).toFinset = insert x l.toFinset := by
    ext y
    simp
  have old : (∑ y ∈ insert x l.toFinset, w (l.count y)) =
      ∑ y ∈ l.toFinset, w (l.count y) := by
    by_cases hx : x ∈ l.toFinset
    · rw [insert_eq_of_mem hx]
    · have hz := List.count_eq_zero_of_not_mem (show x ∉ l by simpa using hx)
      rw [sum_insert hx, hz, h, zero_add]
  rw [hs, ← old]
  have hx : x ∈ insert x l.toFinset := mem_insert_self _ _
  rw [← sum_erase_add _ _ hx, ← sum_erase_add _ (fun y => w (l.count y)) hx]
  have same : (∑ y ∈ (insert x l.toFinset).erase x, w ((l ++ [x]).count y)) =
      ∑ y ∈ (insert x l.toFinset).erase x, w (l.count y) := by
    apply sum_congr rfl
    intro y hy
    have hne := (mem_erase.mp hy).1
    simp [List.count_cons_of_ne (Ne.symm hne)]
  rw [same, List.count_append]
  simp only [List.count_cons_self, List.count_nil, zero_add]
  omega

theorem occupancy (l : List ℕ) :
    3 * l.toFinset.card + (∑ i ∈ range l.length, min 3 ((l.take i).count (l.getD i 0))) =
    2 * l.length + (∑ x ∈ l.toFinset, if l.count x = 1 then 1 else 0) +
      ∑ x ∈ l.toFinset, (l.count x - 3) := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l x ih =>
    have hs := update_weight l x (fun c => if c = 1 then 1 else 0) rfl
    have ht := update_weight l x (fun c => c - 3) rfl
    have hd : (l ++ [x]).toFinset.card =
        l.toFinset.card + (if l.count x = 0 then 1 else 0) := by
      have he : (l ++ [x]).toFinset = insert x l.toFinset := by ext y; simp
      rw [he]
      by_cases hx : x ∈ l.toFinset
      · rw [insert_eq_of_mem hx, if_neg (by simpa [List.count_eq_zero] using hx), add_zero]
      · rw [card_insert_of_notMem hx, if_pos (by simpa [List.count_eq_zero] using hx)]
    rw [arrival, hd, List.length_append, List.length_singleton]
    split_ifs at hs ⊢ <;> omega

theorem main : H1 → H2 → OMA.R_oeis_a399995_R1.H1 := by
  intro cost singles r hr record high
  have hc := cost r hr record high
  have hs := singles r hr record high
  let l := lists (r-1)
  have len (n : ℕ) : (lists n).length = n + 1 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [lists, ih]
  have hl : l.length = r := (len _).trans (Nat.sub_add_cancel hr)
  have hd : l.toFinset.card ≤ (l.toFinset.erase 0).card + 1 := by
    by_cases h : 0 ∈ l.toFinset
    · exact (card_erase_add_one h).symm.le
    · rw [erase_eq_of_notMem h]; omega
  have balance := occupancy l
  change r / 2 ≤ (l.toFinset.erase 0).card
  dsimp only at hc hs
  unfold l at hd balance hl ⊢
  omega

end OMA.R_oeis_a399995_R1_H1_R1
