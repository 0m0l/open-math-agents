import OMAReductions.R_mo_258124_R1_H1_R1
import Mathlib

-- Step mo-258124.R1.H1.R1.H1: hypothesis H1 of reduction mo-258124.R1.H1.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

section
open Matrix
variable {D : Type} [DivisionRing D] {m : ℕ}
abbrev Mat (m : ℕ) (D : Type) := Matrix (Fin m) (Fin m) D

def Reach (X A : Mat m D) : Prop :=
  (∃ B, A * B = 1) ∧ ∃ L : List (Mat m D),
    (∀ T ∈ L, ∃ i j c, i ≠ j ∧ T = 1 + single i j c) ∧ X * L.prod = A

def Clean (s : Finset (Fin m)) (A : Mat m D) : Prop :=
  ∀ i ∈ s, A i i ≠ 0 ∧ ∀ j, i ≠ j → A i j = 0

variable {X A : Mat m D} {s : Finset (Fin m)} {k : Fin m}

lemma changeCol (h : Reach X A) (hs : Clean s A) {i j : Fin m}
    (hi : i ∉ s) (ne : i ≠ j) (c : D) :
    ∃ M, Reach X M ∧ Clean s M ∧ (∀ a, M a j = A a j + A a i * c) ∧
      ∀ a b, b ≠ j → M a b = A a b := by
  let T : Mat m D := 1 + single i j c
  have same (a) : (A * T) a j = A a j + A a i * c := by simp [T, mul_add]
  have diff (a b) (hb : b ≠ j) : (A * T) a b = A a b := by
    simp [T, mul_add, mul_single_apply_of_ne c i j a b hb]
  refine ⟨A * T, ?_, fun a ha => ?_, same, diff⟩
  · obtain ⟨⟨B,hB⟩,L,g,r⟩ := h
    have inv : T * (1 + single i j (-c)) = 1 := by
      simp [T, mul_add, add_mul, ne.symm, ← Matrix.single_neg, add_assoc]
    exact ⟨⟨(1 + single i j (-c)) * B, by rw [mul_assoc, ← mul_assoc T, inv, one_mul, hB]⟩,
      L ++ [T], List.forall_mem_append.2 ⟨g, List.forall_mem_singleton.2 ⟨i,j,c,ne,rfl⟩⟩,
      by rw [List.prod_append, List.prod_singleton, ← mul_assoc, r]⟩
  have row (b) : (A * T) a b = A a b := by
    by_cases e : b = j <;> simp [T, mul_add, e, (hs a ha).2 i (ne_of_mem_of_not_mem ha hi)]
  simpa only [row] using hs a ha

lemma pivot (h : Reach X A) (hs : Clean s A) (hk : k ∉ s) :
    ∃ M, Reach X M ∧ Clean s M ∧ M k k ≠ 0 := by
  by_cases e : A k k = 0
  · obtain ⟨B,hB⟩ := h.1
    have entry (i : Fin m) : ∑ j, A i j * B j k = (1 : Mat m D) i k := by
      rw [← hB, mul_apply]
    obtain ⟨i,-,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((entry k).trans_ne (by simp))
    have : i ∉ s := fun his => hi (by
      have w := entry i
      rw [one_apply_ne (ne_of_mem_of_not_mem his hk),
        Fintype.sum_eq_single i fun j hj => by rw [(hs i his).2 j hj.symm, zero_mul]] at w
      rw [(mul_eq_zero.mp w).resolve_left (hs i his).1, mul_zero])
    obtain ⟨M,r,g,f,_⟩ := changeCol h hs this (show i ≠ k by rintro rfl; simp [e] at hi) 1
    exact ⟨M,r,g,by simpa [f,e] using left_ne_zero_of_mul hi⟩
  exact ⟨A,h,hs,e⟩

lemma clearRow (h : Reach X A) (hs : Clean s A) (hk : k ∉ s) (p : A k k ≠ 0)
    (t : Finset (Fin m)) :
    ∃ M, Reach X M ∧ Clean s M ∧ M k k ≠ 0 ∧ ∀ j ∈ t, k ≠ j → M k j = 0 := by
  induction t using Finset.induction_on with
  | empty => exact ⟨A,h,hs,p,by simp⟩
  | @insert j t hj ih =>
    obtain ⟨B,r,g,q,z⟩ := ih
    by_cases ne : k = j
    · subst j
      exact ⟨B,r,g,q,fun b hb nb => z b ((Finset.mem_insert.mp hb).resolve_left nb.symm) nb⟩
    obtain ⟨M,u,v,f,d⟩ := changeCol r g hk ne (-(B k k)⁻¹ * B k j)
    refine ⟨M,u,v,by rwa [d k k ne],fun b hb nb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · simp [f, q]
    · rw [d k b (ne_of_mem_of_not_mem hb hj), z b hb nb]

lemma reduceRows (Y : (Mat m D)ˣ) (t : Finset (Fin m)) :
    ∃ M, Reach Y.val M ∧ Clean t M := by
  induction t using Finset.induction_on with
  | empty => exact ⟨Y.val,⟨⟨Y.inv,Y.val_inv⟩,[],by simp,by simp⟩,by simp [Clean]⟩
  | @insert i t hi ih =>
    obtain ⟨A,r,g⟩ := ih
    obtain ⟨B,u,v,p⟩ := pivot r g hi
    obtain ⟨M,w,c,q,z⟩ := clearRow u v hi p Finset.univ
    exact ⟨M,w,Finset.forall_mem_insert _ _ _ |>.2 ⟨⟨q,fun b => z b (Finset.mem_univ b)⟩, c⟩⟩


end

theorem OMA.solution : OMA.R_mo_258124_R1_H1_R1.H1 := by
  intro D _ m _ X
  obtain ⟨M,⟨_,L,g,r⟩,h⟩ := reduceRows X Finset.univ
  exact ⟨fun i => Units.mk0 _ (h i (Finset.mem_univ i)).1, L, g,
    r.trans (Matrix.IsDiag.diagonal_diag fun i j => (h i (Finset.mem_univ i)).2 j).symm⟩
