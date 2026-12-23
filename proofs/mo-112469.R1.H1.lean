import OMAReductions.R_mo_112469_R1
import Mathlib

namespace OMA.MO112469aux

open OMA.S_mo_112469

/-- Exchange the residue classes `A` and `B` modulo `M`. -/
def tf (M A B : ℤ) (x : ℤ) : ℤ :=
  if x % M = A then x - A + B else if x % M = B then x - B + A else x

theorem emod_class (M r k : ℤ) (h0 : 0 ≤ r) (h1 : r < M) : (r + k * M) % M = r := by
  rw [mul_comm k M, Int.add_mul_emod_self_left, Int.emod_eq_of_lt h0 h1]

theorem decomp (M x : ℤ) : x = x % M + (x / M) * M := by
  have h := Int.emod_def x M
  linarith [mul_comm M (x / M)]

theorem tf_A (M A B k : ℤ) (hA0 : 0 ≤ A) (hA : A < M) :
    tf M A B (A + k * M) = B + k * M := by
  unfold tf
  rw [if_pos (emod_class M A k hA0 hA)]
  ring

theorem tf_B (M A B k : ℤ) (hB0 : 0 ≤ B) (hB : B < M) (hne : A ≠ B) :
    tf M A B (B + k * M) = A + k * M := by
  unfold tf
  have e := emod_class M B k hB0 hB
  rw [if_neg (by rw [e]; exact fun h => hne h.symm), if_pos e]
  ring

theorem tf_other (M A B x : ℤ) (h1 : x % M ≠ A) (h2 : x % M ≠ B) : tf M A B x = x := by
  unfold tf
  rw [if_neg h1, if_neg h2]

theorem tf_invol (M A B : ℤ) (hA0 : 0 ≤ A) (hA : A < M) (hB0 : 0 ≤ B) (hB : B < M)
    (hne : A ≠ B) : Function.Involutive (tf M A B) := by
  intro x
  by_cases h1 : x % M = A
  · have hx : x = A + (x / M) * M := by
      have h := decomp M x
      rw [h1] at h
      exact h
    rw [hx, tf_A M A B _ hA0 hA, tf_B M A B _ hB0 hB hne]
  · by_cases h2 : x % M = B
    · have hx : x = B + (x / M) * M := by
        have h := decomp M x
        rw [h2] at h
        exact h
      rw [hx, tf_B M A B _ hB0 hB hne, tf_A M A B _ hA0 hA]
    · rw [tf_other M A B x h1 h2, tf_other M A B x h1 h2]

theorem tf_ct (M A B : ℤ) (hA0 : 0 ≤ A) (hA : A < M) (hB0 : 0 ≤ B) (hB : B < M)
    (hne : A ≠ B) :
    IsClassTransposition
      (Function.Involutive.toPerm (tf M A B) (tf_invol M A B hA0 hA hB0 hB hne)) := by
  refine ⟨A, B, M, M, hA0, hA, hB0, hB, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro x hx1 hx2
    obtain ⟨k, rfl⟩ := hx1
    obtain ⟨k', h⟩ := hx2
    have e1 := emod_class M B k' hB0 hB
    have h' : B + k' * M = A + k * M := h
    rw [h', emod_class M A k hA0 hA] at e1
    exact hne e1
  · intro k
    exact ⟨tf_A M A B k hA0 hA, tf_B M A B k hB0 hB hne⟩
  · intro x h1 h2
    refine tf_other M A B x (fun h => h1 ⟨x / M, ?_⟩) (fun h => h2 ⟨x / M, ?_⟩)
    · have e := decomp M x
      rw [h] at e
      exact e.symm
    · have e := decomp M x
      rw [h] at e
      exact e.symm

end OMA.MO112469aux

open OMA.S_mo_112469 OMA.MO112469aux in
theorem OMA.solution : OMA.R_mo_112469_R1.H1 := by
  intro m hm σ
  refine Equiv.Perm.swap_induction_on σ ?_ ?_
  · exact ⟨1, Subgroup.one_mem _, fun i k => rfl⟩
  · intro τ a b hab ih
    obtain ⟨h, hh, hτ⟩ := ih
    have hA0 : (0 : ℤ) ≤ (a.val : ℤ) := Int.natCast_nonneg _
    have hB0 : (0 : ℤ) ≤ (b.val : ℤ) := Int.natCast_nonneg _
    have hA : (a.val : ℤ) < (m : ℤ) := by exact_mod_cast a.isLt
    have hB : (b.val : ℤ) < (m : ℤ) := by exact_mod_cast b.isLt
    have hne : (a.val : ℤ) ≠ (b.val : ℤ) := fun e => hab (Fin.ext (by exact_mod_cast e))
    refine ⟨Function.Involutive.toPerm (tf m a.val b.val) (tf_invol m a.val b.val hA0 hA hB0 hB hne)
      * h, Subgroup.mul_mem _ (Subgroup.subset_closure (tf_ct m a.val b.val hA0 hA hB0 hB hne)) hh,
      ?_⟩
    intro i k
    rw [Equiv.Perm.mul_apply, hτ, Equiv.Perm.mul_apply]
    show tf m a.val b.val (((τ i).val : ℤ) + k * m) = ((Equiv.swap a b (τ i)).val : ℤ) + k * m
    by_cases h1 : τ i = a
    · rw [h1, Equiv.swap_apply_left, tf_A _ _ _ _ hA0 hA]
    · by_cases h2 : τ i = b
      · rw [h2, Equiv.swap_apply_right, tf_B _ _ _ _ hB0 hB hne]
      · have hT0 : (0 : ℤ) ≤ ((τ i).val : ℤ) := Int.natCast_nonneg _
        have hT : ((τ i).val : ℤ) < (m : ℤ) := by exact_mod_cast (τ i).isLt
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2, tf_other]
        · rw [emod_class _ _ _ hT0 hT]
          exact fun e => h1 (Fin.ext (by exact_mod_cast e))
        · rw [emod_class _ _ _ hT0 hT]
          exact fun e => h2 (Fin.ext (by exact_mod_cast e))
