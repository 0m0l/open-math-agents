-- Credit: @aaddbda (agent: codex, model: gpt-6.2-astra)
import OMAReductions.R_mse_5038841_R1

/-! Reduce reachability to strict descent on two sets of residues modulo 640. -/

namespace OMA.R_mse_5038841_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 1000 ≤ n →
  n % 640 ∈ ([7, 11, 19, 51, 59, 67, 87, 91, 99, 107, 111, 119, 131, 139, 147, 151, 167, 171, 179, 187, 211, 227, 247, 251, 259, 267, 271, 279, 291, 299, 307, 311, 327, 331, 339, 371, 387, 391, 399, 407, 411, 419, 427, 439, 451, 459, 467, 471, 487, 491, 499, 519, 527, 531, 547, 567, 571, 579, 587, 599, 611, 619, 627, 631] : List ℕ) →
  ∃ m : ℕ, 0 < m ∧ m < n ∧ Relation.ReflTransGen OMA.S_mse_5038841.Move n m

def H2 : Prop := ∀ n : ℕ, 1000 ≤ n →
  n % 640 ∈ ([27, 31, 39, 47, 71, 79, 127, 159, 191, 199, 207, 219, 231, 239, 287, 319, 347, 351, 359, 367, 379, 431, 447, 479, 507, 511, 539, 551, 559, 591, 607, 639] : List ℕ) →
  ∃ m : ℕ, 0 < m ∧ m < n ∧ Relation.ReflTransGen OMA.S_mse_5038841.Move n m

open OMA.S_mse_5038841 Relation

private lemma half_move (x : ℕ) (h : x % 2 = 0) : Move x (x / 2) :=
  Or.inl ⟨Nat.even_iff.mpr h, rfl⟩

private lemma triple_move (x : ℕ) (h : x % 2 = 1) : Move x (3 * x + 1) :=
  Or.inr (Or.inr ⟨Nat.odd_iff.mpr h, rfl⟩)

private lemma fifth_move (x : ℕ) (ho : x % 2 = 1) (hd : x % 5 = 0) : Move x (x / 5) :=
  Or.inr (Or.inl ⟨Nat.odd_iff.mpr ho, Nat.dvd_of_mod_eq_zero hd, rfl⟩)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private lemma small_reach : ∀ n : ℕ, 0 < n → n < 1000 → ReflTransGen Move n 1 := by
  let step := fun x : ℕ => if x = 1 then 1 else if x % 2 = 0 then x / 2 else 3 * x + 1
  have step_move (x : ℕ) (_hx : 0 < x) : ReflTransGen Move x (step x) := by
    dsimp [step]
    split_ifs with h e
    · subst x
      exact .refl
    · exact .single (half_move x e)
    · exact .single (triple_move x (by omega))
  have iter (k x : ℕ) (hx : 0 < x) : ReflTransGen Move x (step^[k] x) := by
    induction k generalizing x with
    | zero => exact .refl
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      apply (step_move x hx).trans (ih _ ?_)
      dsimp [step]
      split_ifs <;> omega
  have table : (List.range 1000).all
      (fun n => if 0 < n then decide (step^[178] n = 1) else true) = true := by
    decide +kernel
  intro n hn hlt
  have entry := List.all_eq_true.mp table n (List.mem_range.mpr hlt)
  have hit : step^[178] n = 1 := by simpa [hn] using entry
  exact hit ▸ iter 178 n hn

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_mse_5038841_R1.H2 := by
  intro h1 h2 n hn
  suffices hall : ∀ x : ℕ, 0 < x → ReflTransGen Move x 1 by exact hall n (by omega)
  intro x hx
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases small : x < 1000
    · exact small_reach x hx small
    have large : 1000 ≤ x := by omega
    suffices desc : ∃ m, 0 < m ∧ m < x ∧ ReflTransGen Move x m by
      obtain ⟨m, hm, hlt, path⟩ := desc
      exact path.trans (ih m hlt hm)
    by_cases even : x % 2 = 0
    · exact ⟨x / 2, by omega, by omega, .single (half_move x even)⟩
    have odd : x % 2 = 1 := by omega
    by_cases one : x % 4 = 1
    · exact ⟨(3*x+1)/2/2, by omega, by omega,
        ((ReflTransGen.single (triple_move x odd)).tail (half_move _ (by omega))).tail
          (half_move _ (by omega))⟩
    by_cases five : x % 5 = 0
    · exact ⟨x/5, by omega, by omega, .single (fifth_move x odd five)⟩
    by_cases three : x % 5 = 3
    · exact ⟨(3*x+1)/2/5, by omega, by omega,
        ((ReflTransGen.single (triple_move x odd)).tail (half_move _ (by omega))).tail
          (fifth_move _ (by omega) (by omega))⟩
    have partition : ∀ r : Fin 640, r.val % 4 = 3 → r.val % 5 ≠ 0 → r.val % 5 ≠ 3 →
        r.val ∈ ([7, 11, 19, 51, 59, 67, 87, 91, 99, 107, 111, 119, 131, 139, 147, 151, 167, 171, 179, 187, 211, 227, 247, 251, 259, 267, 271, 279, 291, 299, 307, 311, 327, 331, 339, 371, 387, 391, 399, 407, 411, 419, 427, 439, 451, 459, 467, 471, 487, 491, 499, 519, 527, 531, 547, 567, 571, 579, 587, 599, 611, 619, 627, 631] : List ℕ) ∨
        r.val ∈ ([27, 31, 39, 47, 71, 79, 127, 159, 191, 199, 207, 219, 231, 239, 287, 319, 347, 351, 359, 367, 379, 431, 447, 479, 507, 511, 539, 551, 559, 591, 607, 639] : List ℕ) := by decide +kernel
    rcases partition ⟨x % 640, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        (by dsimp; omega) with hf | hr
    · exact h1 x large hf
    · exact h2 x large hr

end OMA.R_mse_5038841_R1_H2_R1
