import OMAStatements.S_mo_294647
import Mathlib

namespace OMA.Reflection

open OMA.S_mo_294647

private theorem pos_succ {n : ℕ} (s : Fin n → Bool) (t : ℕ) (ht : t < n) :
    walkPos s (t + 1) - walkPos s t = stepVal (s ⟨t, ht⟩) := by
  classical
  unfold walkPos
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_eq_single (⟨t, ht⟩ : Fin n) ?_ ?_ |>.trans ?_
  · intro i _ hi
    have hne : i.val ≠ t := fun h => hi (Fin.ext h)
    by_cases h : i.val < t
    · simp [h, show i.val < t + 1 by omega]
    · simp [h, show ¬ i.val < t + 1 by omega]
  · simp
  · simp

private theorem hits_of_le {n : ℕ} (s : Fin n → Bool) (k : ℤ)
    (hk : 0 < k) (hend : k ≤ walkPos s n) : hits s k := by
  classical
  have hex : ∃ t, t ≤ n ∧ k ≤ walkPos s t := ⟨n, le_rfl, hend⟩
  let t := Nat.find hex
  have ht : t ≤ n ∧ k ≤ walkPos s t := Nat.find_spec hex
  have hpos : 0 < t := by
    by_contra! h
    have hz : t = 0 := by omega
    have htk := ht.2
    simp [hz, walkPos] at htk
    omega
  have hprev : walkPos s (t - 1) < k := by
    by_contra! h
    have hle : t ≤ t - 1 := Nat.find_min' hex ⟨by omega, h⟩
    omega
  have hp : t - 1 < n := by omega
  have hstep := pos_succ s (t - 1) hp
  rw [show t - 1 + 1 = t by omega] at hstep
  have hbound : stepVal (s ⟨t - 1, hp⟩) ≤ 1 := by
    cases s ⟨t - 1, hp⟩ <;> decide
  exact ⟨t, ht.1, by omega⟩

private def flip {n : ℕ} (s : Fin n → Bool) (t : ℕ) : Fin n → Bool :=
  fun i => if i.val < t then s i else !(s i)

private theorem flip_twice {n : ℕ} (s : Fin n → Bool) (t : ℕ) :
    flip (flip s t) t = s := by
  funext i
  by_cases h : i.val < t <;> simp [flip, h]

private theorem pos_prefix {n : ℕ} (s : Fin n → Bool) {u t : ℕ} (h : u ≤ t) :
    walkPos (flip s t) u = walkPos s u := by
  unfold walkPos
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val < u
  · simp [flip, hi, show i.val < t by omega]
  · simp [hi]

private theorem pos_end {n : ℕ} (s : Fin n → Bool) (t : ℕ) :
    walkPos (flip s t) n = 2 * walkPos s t - walkPos s n := by
  have hneg (b : Bool) : stepVal (!b) = -stepVal b := by cases b <;> decide
  unfold walkPos
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val < t
  · simp only [flip, if_pos hi, if_pos i.isLt]
    omega
  · simp only [flip, if_neg hi, if_pos i.isLt, hneg]
    omega

private noncomputable def first {n : ℕ} {s : Fin n → Bool} {k : ℤ} (h : hits s k) : ℕ :=
  by
    classical
    exact Nat.find h

private theorem first_spec {n : ℕ} {s : Fin n → Bool} {k : ℤ} (h : hits s k) :
    first h ≤ n ∧ walkPos s (first h) = k := by
  classical
  exact Nat.find_spec h

private theorem first_le {n : ℕ} {s : Fin n → Bool} {k : ℤ} (h : hits s k)
    {t : ℕ} (ht : t ≤ n ∧ walkPos s t = k) : first h ≤ t := by
  classical
  exact Nat.find_min' h ht

private theorem flip_hits {n : ℕ} {s : Fin n → Bool} {k : ℤ} (h : hits s k) :
    hits (flip s (first h)) k :=
  ⟨first h, (first_spec h).1, (pos_prefix s le_rfl).trans (first_spec h).2⟩

private theorem first_flip {n : ℕ} {s : Fin n → Bool} {k : ℤ} (h : hits s k)
    (h' : hits (flip s (first h)) k) : first h' = first h := by
  have hle : first h' ≤ first h :=
    first_le h' ⟨(first_spec h).1, (pos_prefix s le_rfl).trans (first_spec h).2⟩
  exact le_antisymm hle (first_le h
    ⟨(first_spec h').1, (pos_prefix s hle).symm.trans (first_spec h').2⟩)

private theorem flip_end {n : ℕ} {s : Fin n → Bool} {k : ℤ} (h : hits s k) :
    walkPos (flip s (first h)) n = 2 * k - walkPos s n := by
  rw [pos_end, (first_spec h).2]

end OMA.Reflection

open OMA.Reflection OMA.S_mo_294647 in
theorem OMA.solution : type_of% @OMA.S_mo_294647.main := by
  intro n k m hk hm
  have right_hits (s : {s : Fin n → Bool // walkPos s n = 2 * k - m}) :
      hits s.val k := hits_of_le s.val k hk (by rw [s.property]; omega)
  apply Nat.card_congr
  exact
    { toFun := fun s => ⟨flip s.val (first s.property.1), by
        rw [flip_end s.property.1, s.property.2]⟩
      invFun := fun s => ⟨flip s.val (first (right_hits s)), flip_hits (right_hits s), by
        rw [flip_end (right_hits s), s.property]
        omega⟩
      left_inv := by
        intro s
        apply Subtype.ext
        change flip (flip s.val (first s.property.1)) (first (right_hits _)) = s.val
        rw [first_flip s.property.1, flip_twice]
      right_inv := by
        intro s
        apply Subtype.ext
        change flip (flip s.val (first (right_hits s))) (first (flip_hits (right_hits s))) = s.val
        rw [first_flip (right_hits s), flip_twice] }
