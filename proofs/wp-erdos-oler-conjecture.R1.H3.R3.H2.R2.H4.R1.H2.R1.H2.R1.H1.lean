import OMAReductions.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H2_R1_H2_R1
import Mathlib
/-!
# The positive four-cycle forced by an isolated degree excess

The remaining four units of excess can occupy at most four vertices.
The binary weight inequality forces at least eight oriented adjacencies
there. A triangle-free graph can achieve this only with a four-cycle.

Adapted by Codex (gpt-6) from drdedge's Claude Code-assisted Erdős–Oler
formalization based on Wang, Yue and Zeng, arXiv:2612.21789v1 (withdrawn).
The underlying plane geometry is credited to open-math-agents PR #269695.
-/
open Finset
set_option maxHeartbeats 800000 in
private theorem four_cases : ∀ x y z t u v : Bool,
    8 ≤ (x.toNat+y.toNat+z.toNat)+(x.toNat+t.toNat+u.toNat)+
        (y.toNat+t.toNat+v.toNat)+(z.toNat+u.toNat+v.toNat) →
    (x → t → y → False) → (x → u → z → False) →
    (y → v → z → False) → (t → v → u → False) →
    (x ∧ t ∧ v ∧ z) ∨ (x ∧ u ∧ v ∧ y) ∨ (y ∧ t ∧ u ∧ z) := by
  intro x y z t u v
  cases x <;> cases y <;> cases z <;> cases t <;> cases u <;> cases v <;> norm_num [Bool.toNat]
set_option maxHeartbeats 400000 in
theorem OMA.solution : OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H2_R1_H2_R1.H1 := by
  intro V dec S A small symm tri dense
  have irr (x : V) (hx : x ∈ S) : A x x = 0 := by
    by_contra! eq
    have h := Nat.pos_of_ne_zero eq
    exact tri x hx x hx x hx h h h
  have off : 8 ≤ #(S.offDiag) := by
    refine dense.trans (card_le_card ?_)
    rintro ⟨x,y⟩ h
    obtain ⟨hxy,h⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    refine mem_offDiag.mpr ⟨hx,hy,?_⟩
    change x ≠ y
    intro e
    subst y
    exact (Nat.ne_of_gt h) (irr x hx)
  rw [offDiag_card] at off
  have eq : #S = 4 := by
    generalize #S = n at small off ⊢
    interval_cases n <;> norm_num at *
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,rfl⟩ := card_eq_four.mp eq
  have ma : a ∈ ({a,b,c,d} : Finset V) := by simp
  have mb : b ∈ ({a,b,c,d} : Finset V) := by simp
  have mc : c ∈ ({a,b,c,d} : Finset V) := by simp
  have md : d ∈ ({a,b,c,d} : Finset V) := by simp
  have abc := tri a ma b mb c mc
  have abd := tri a ma b mb d md
  have acd := tri a ma c mc d md
  have bcd := tri b mb c mc d md
  rw [card_filter, sum_product] at dense
  simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, not_or, not_false_eq_true, and_self, if_false, Nat.lt_irrefl, add_zero, zero_add, ab,ac,ad,bc,bd,cd,irr a ma,irr b mb,irr c mc,irr d md,
    symm b a, symm c a, symm d a, symm c b, symm d b, symm d c] at dense
  have star :
      (0 < A a b ∧ 0 < A b c ∧ 0 < A c d ∧ 0 < A d a) ∨
      (0 < A a b ∧ 0 < A b d ∧ 0 < A d c ∧ 0 < A c a) ∨
      (0 < A a c ∧ 0 < A c b ∧ 0 < A b d ∧ 0 < A d a) := by
    rw [symm d a,symm d c,symm c a,symm c b]
    have flip (x y : V) : decide (0 < A x y) = true ↔ 0 < A x y := decide_eq_true_iff
    have cnt (x y : V) : (decide (0 < A x y)).toNat = if 0 < A x y then 1 else 0 := by
      by_cases h : 0 < A x y <;> simp [h]
    have base := four_cases (decide (0 < A a b)) (decide (0 < A a c)) (decide (0 < A a d))
      (decide (0 < A b c)) (decide (0 < A b d)) (decide (0 < A c d))
    simp only [flip, cnt] at base
    apply base
    · simpa only [add_assoc] using dense
    · rwa [symm c a] at abc
    · rwa [symm d a] at abd
    · rwa [symm d a] at acd
    · rwa [symm d b] at bcd
  rcases star with h | h | h
  · exact ⟨a,b,c,d,by simp [ab,ac,ad,bc,bd,cd],rfl,h⟩
  · exact ⟨a,b,d,c,by simp [ab,ac,ad,bc,bd,cd.symm],by ext; simp only [mem_insert,mem_singleton,or_comm],h⟩
  · exact ⟨a,c,b,d,by simp [ab,ac,ad,bc.symm,bd,cd],by ext; simp only [mem_insert,mem_singleton,or_left_comm],h⟩
