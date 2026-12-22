import OMAReductions.R_oeis_a394514_R1
import Mathlib

/-!
# oeis-a394514.R1.H1: the terms are positive and pairwise distinct

Invariant of `terms k`: it has no duplicates, all entries are positive, its head is at least 2 and
its length is k + 2. The next term is either the `findGreatest` value (which satisfies the
predicate when nonzero) or the infimum of a set that contains a large multiple of the head, hence
is new and at least 2. Reversed prefixes are stable, so `a` reads entries of one duplicate-free
list.
-/

namespace A394514F

open OMA.S_oeis_a394514

lemma next_spec (L : List ℕ) (hq : 2 ≤ L.getD 0 0) :
    next L ∉ L ∧ 2 ≤ next L := by
  unfold next
  simp only
  split_ifs with hg
  · have h := Nat.findGreatest_of_ne_zero
      (P := fun m => 0 < m ∧ m ∉ L ∧ 1 < Nat.gcd m (L.getD 0 0)) rfl hg
    refine ⟨h.2.1, ?_⟩
    have h1 := h.2.2
    have h2 := Nat.gcd_le_left (L.getD 0 0) h.1
    omega
  · set q := L.getD 0 0
    set p := L.getD 1 0
    have hne : ({m : ℕ | p < m ∧ m ∉ L ∧ 1 < Nat.gcd m q} : Set ℕ).Nonempty := by
      refine ⟨q * (p + L.sum + 1), ?_, ?_, ?_⟩
      · have : p + L.sum + 1 ≤ q * (p + L.sum + 1) := Nat.le_mul_of_pos_left _ (by omega)
        omega
      · intro hm
        have := List.le_sum_of_mem hm
        have : p + L.sum + 1 ≤ q * (p + L.sum + 1) := Nat.le_mul_of_pos_left _ (by omega)
        omega
      · rw [Nat.gcd_mul_right_left]; omega
    obtain ⟨hp, hL, h1⟩ := Nat.sInf_mem hne
    refine ⟨hL, ?_⟩
    have h0 : 0 < sInf {m : ℕ | p < m ∧ m ∉ L ∧ 1 < Nat.gcd m q} := by omega
    have h2 := Nat.gcd_le_left q h0
    omega

lemma inv (k : ℕ) : (terms k).Nodup ∧ (∀ z ∈ terms k, 1 ≤ z) ∧ 2 ≤ (terms k).getD 0 0 ∧
    (terms k).length = k + 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    obtain ⟨n1, n2⟩ := next_spec (terms k) h3
    show (next (terms k) :: terms k).Nodup ∧ (∀ z ∈ next (terms k) :: terms k, 1 ≤ z) ∧
      2 ≤ (next (terms k) :: terms k).getD 0 0 ∧ (next (terms k) :: terms k).length = k + 1 + 2
    refine ⟨List.nodup_cons.mpr ⟨n1, h1⟩, ?_, by simpa using n2, by simp [h4]⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · omega
    · exact h2 z hz

lemma rev_stable (k : ℕ) : ∀ j, ∀ i, i < k + 2 →
    (terms (k + j)).reverse.getD i 0 = (terms k).reverse.getD i 0 := by
  intro j
  induction j with
  | zero => intro i _; rfl
  | succ j ih =>
    intro i hi
    show (next (terms (k + j)) :: terms (k + j)).reverse.getD i 0 = _
    rw [List.reverse_cons, List.getD_append _ _ _ _ (by rw [List.length_reverse, (inv _).2.2.2]; omega)]
    exact ih i hi

lemma a_eq (n M : ℕ) (h : n ≤ M) : a n = (terms M).reverse.getD (n - 1) 0 := by
  unfold a
  have := rev_stable n (M - n) (n - 1) (by omega)
  rw [Nat.add_sub_cancel' h] at this
  exact this.symm

end A394514F

open A394514F in
theorem OMA.solution : OMA.R_oeis_a394514_R1.H1 := by
  refine ⟨fun n hn => ?_, fun i hi j hj h => ?_⟩
  · show 1 ≤ OMA.S_oeis_a394514.a n
    rw [a_eq n n le_rfl]
    have hl := (inv n).2.2.2
    rw [List.getD_eq_getElem _ _ (by rw [List.length_reverse]; omega)]
    exact (inv n).2.1 _ (List.mem_reverse.mp (List.getElem_mem _))
  · simp only [Set.mem_setOf_eq] at hi hj
    rw [a_eq i (max i j) (le_max_left _ _), a_eq j (max i j) (le_max_right _ _)] at h
    have hl := (inv (max i j)).2.2.2
    have hnd := List.nodup_reverse.mpr (inv (max i j)).1
    rw [List.getD_eq_getElem _ _ (by rw [List.length_reverse]; omega),
      List.getD_eq_getElem _ _ (by rw [List.length_reverse]; omega)] at h
    have := (List.Nodup.getElem_inj_iff hnd).mp h
    omega
