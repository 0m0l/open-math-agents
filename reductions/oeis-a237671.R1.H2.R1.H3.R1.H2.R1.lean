import OMAReductions.R_oeis_a237671_R1_H2_R1_H3_R1
import Mathlib

/-!
Credit: @Zihanbubu
Source: OEIS A237671
Use @a458312's finite_lock from the parent reduction.
Each input column has two possible output digits, distinguished
by a carry from below. We take the smaller, ignoring consistency.
-/
namespace OMA.R_oeis_a237671_R1_H2_R1_H3_R1_H2_R1
open Finset OMA.S_oeis_a237671

def H1 : Prop := ∀ B : ℕ, 36 ≤ B → ∀ R : ℕ, ∃ M : ℕ,
  ∀ i : ℕ, M ≤ b B (i+1) + b B i →
  ∃ L : ℕ, R < ∑ j ∈ range L,
    let u := b B (i+1) / B^j + b B i / B^j
    min (u % B) ((u+1) % B)

def H2 : Prop := ∀ B : ℕ, 2 ≤ B → ∀ x y L : ℕ,
  (∑ j ∈ range L,
    let u := x / B^j + y / B^j
    min (u % B) ((u+1) % B)) ≤ sortDigits B (x+y)

lemma trunc_sum (B : ℕ) (hB : 2 ≤ B) (x L : ℕ) :
    (∑ j ∈ range L, x / B^j % B) ≤ (Nat.digits B x).sum := by
  induction L generalizing x with
  | zero => simp
  | succ L ih =>
    by_cases hx : x = 0
    · simp [hx]
    rw [sum_range_succ', Nat.digits_of_two_le_of_pos hB (by omega : 0 < x), List.sum_cons]
    simp only [pow_succ', ← Nat.div_div_eq_div_mul,pow_zero,Nat.div_one]
    rw [add_comm]
    exact Nat.add_le_add_left (ih (x/B)) _

lemma carry_floor : H2 := by
  intro B hb x y L
  calc
    _ ≤ ∑ j ∈ range L, (x+y) / B^j % B := by
      apply sum_le_sum
      intro j _
      rw [Nat.add_div (a := x) (b := y) (by positivity : 0 < B^j)]
      split
      · exact min_le_right _ _
      · rw [add_zero]
        exact min_le_left _ _
    _ ≤ (Nat.digits B (x+y)).sum := trunc_sum B hb _ L
    _ = (List.insertionSort (fun a b : ℕ => b ≤ a) (Nat.digits B (x+y))).sum :=
      (List.perm_insertionSort _ _).sum_eq.symm
    _ ≤ _ := Nat.sum_le_ofDigits _ (by omega : 1 ≤ B)

lemma collision {B i k : ℕ} (lt : i < k)
    (a : b B i = b B k) (c : b B (i+1) = b B (k+1)) :
    ∃ M : ℕ, ∀ j, b B j ≤ M := by
  have same (m : ℕ) : b B (i+m) = b B (k+m) ∧ b B (i+m+1) = b B (k+m+1) := by
    induction m with
    | zero => exact ⟨a,c⟩
    | succ m ih =>
      refine ⟨ih.2,?_⟩
      change b B (i+m+2) = b B (k+m+2)
      have step (t : ℕ) : b B (t+2) = sortDigits B (b B (t+1) + b B t) := by rw [b]
      rw [step (i+m),step (k+m),ih.1,ih.2]
  refine ⟨(range k).sup (b B),?_⟩
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases h : j < k
    · exact le_sup (f := b B) (mem_range.mpr h)
    rw [show j = k+(j-k) by omega,← (same (j-k)).1]
    exact ih _ (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a237671_R1_H2_R1_H3_R1.H2 := by
  intro h₁ h₂ B hb
  by_cases hr : ∃ x, ∀ N : ℕ, ∃ i ≥ N, b B i = x
  · obtain ⟨x,hx⟩ := hr
    obtain ⟨M,hM⟩ := h₁ B hb x
    let P := fun (p : Fin (M+1) × Fin (M+1)) (i _ : ℕ) =>
      b B i = p.1.val ∧ b B (i+1) = p.2.val
    have reps : ∀ R : ℕ, ∃ p i H, R < i ∧ R < H ∧ P p i H := by
      intro R
      obtain ⟨n,hn,he⟩ := hx (R+3)
      let i := n-2
      have hu : b B (i+1) + b B i < M := by
        by_contra! h
        obtain ⟨L,hl⟩ := hM i h
        have low := hl.trans_le (h₂ B (by omega) (b B (i+1)) (b B i) L)
        rw [show n = i+2 by unfold i; omega,b] at he
        exact (ne_of_lt low) he.symm
      exact ⟨(⟨b B i,by omega⟩,⟨b B (i+1),by omega⟩),i,R+1,by unfold i;omega,
        by omega,rfl,rfl⟩
    obtain ⟨p,f,g,hf,_,hp⟩ :=
      OMA.R_oeis_a237671_R1_H2_R1_H3_R1.finite_lock P reps
    obtain ⟨K,hK⟩ := collision (B := B) (hf (by decide : 0 < (1:ℕ)))
      ((hp 0).1.trans (hp 1).1.symm) ((hp 0).2.trans (hp 1).2.symm)
    apply (Set.finite_Iic K).subset
    intro y hy
    obtain ⟨j,_,rfl⟩ := hy 0
    exact hK j
  · apply Set.finite_empty.subset
    exact fun y hy => (hr ⟨y,hy⟩).elim

end OMA.R_oeis_a237671_R1_H2_R1_H3_R1_H2_R1
