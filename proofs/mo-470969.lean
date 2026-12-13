import OMAStatements.S_mo_470969
import Mathlib

open OMA.S_mo_470969

private theorem one_count (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) : count p = 1 := by
  unfold count
  have h : (Finset.univ.filter fun v : ZMod p × ZMod p × ZMod p =>
    v.1^2 + v.2.1^2 = 0 ∧ v.2.1 * (v.1 + v.2.2) = 0 ∧ v.2.1^2 + v.2.2^2 = 0) = {(0,0,0)} := by
    ext ⟨a,b,c⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hab, _, hbc⟩
      have hb : b = 0 := by
        by_contra hb
        exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hb (eq_neg_of_add_eq_zero_left hab) hp
      subst b
      simp at hab hbc
      simp [hab, hbc]
    · intro heq
      cases heq
      simp
  rw [h]
  exact Finset.card_singleton _

theorem OMA.solution : type_of% @OMA.S_mo_470969.main := by
  intro P
  by_contra! H
  have hu : IsUnit (3 : ZMod 4) := by decide
  have hi := Nat.infinite_setOfPred_prime_and_eq_mod hu
  have hinj : Function.Injective (fun n : ℕ => (n : ℚ)) := Nat.cast_injective
  have hp1 : P = 1 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (hi.image hinj.injOn).mono
    rintro _ ⟨p, ⟨prime, hc⟩, rfl⟩
    letI : Fact p.Prime := ⟨prime⟩
    have hm : p % 4 = 3 := by
      have hh := congrArg ZMod.val hc
      rw [ZMod.val_natCast] at hh
      exact hh.trans (by decide)
    simpa [one_count p hm] using H p prime
  have h5 := H 5 (by decide)
  have hn : @count 5 ⟨by decide⟩ = 9 := by decide
  rw [hp1, hn] at h5
  norm_num at h5
