import OMAStatements.S_mo_106408
import Mathlib
open OMA.S_mo_106408

theorem OMA.solution : type_of% @OMA.S_mo_106408.main := by
  intro p _
  have hp : p.Prime := Fact.out
  have ob (s : Set ℚ_[p]) (f : ℕ → ℕ) (hf : StrictMono f) (h : ∀ n, (f n : ℚ_[p]) ≠ 0 ∧ (f n : ℚ_[p]) ∈ s) y (hy : y ≠ 0) (hn : y ∉ s) : ¬ClosedTrace s := fun ⟨I, hI⟩ => hn <| (hI y hy).2 fun g hg => by
    by_contra hz
    exact Set.infinite_range_of_injective (Nat.cast_injective.comp hf.injective) ((Polynomial.finite_setOfPred_isRoot (p := g) (by rintro rfl; simp at hz)).subset (by rintro _ ⟨n, rfl⟩; exact (hI _ (h n).1).1 (h n).2 g hg))
  exact ⟨ob _ (p * · + 1) (fun a b h => by simp; exact Nat.mul_lt_mul_of_pos_left h hp.pos) (fun n => ⟨by exact_mod_cast (p * n).succ_ne_zero, Padic.norm_natCast_eq_one_iff.2 (by simp)⟩) p (by simp [hp.ne_zero]) (by simp [WALine, hp.one_lt.ne']),
    ob _ (p * · + p) (fun a b h => by simp; exact Nat.mul_lt_mul_of_pos_left h hp.pos) (fun n => ⟨by exact_mod_cast (Nat.add_pos_right _ hp.pos).ne', fun h => by simpa [← mul_add_one, Nat.coprime_mul_iff_right, hp.ne_one] using Padic.norm_natCast_eq_one_iff.1 h⟩) 1 one_ne_zero (by simp [WALine])⟩
