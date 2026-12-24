import OMAStatements.S_mo_22448
import Mathlib
-- Credit: @pankajarm
namespace OMA.S_mo_22448.Sol

theorem natPow_eq (n k : Nat) : natPow n k = n ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [natPow, ih, pow_succ, Nat.mul_comm]

theorem binom_eq (n k : Nat) : binom n k = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => simp [binom, ih, Nat.choose_succ_succ]

theorem sumInt_eq (n : Nat) (f : Fin n → Int) : sumInt n f = ∑ i, f i := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumInt, ih, Fin.sum_univ_succ]; rfl

theorem pull_pow {m : Nat} {X Y : ProjIntersectionRing m} (F : FiniteProjMorphism X Y)
    (k : Nat) : F.pull (ringPow Y Y.H (k + 1)) =
      X.natSmul (natPow F.polyDeg (k + 1)) (ringPow X X.H (k + 1)) := by
  induction k with
  | zero =>
    simp only [ringPow, natPow, Nat.mul_one]
    rw [F.pull_mul, F.pull_H, F.pull_one, X.natSmul_mul]
  | succ k ih =>
    rw [ringPow, F.pull_mul, ih, F.pull_H, X.natSmul_mul, X.mul_natSmul, X.natSmul_natSmul]
    rfl

theorem key {m : Nat} {X Y : ProjIntersectionRing m} (F : FiniteProjMorphism X Y) :
    (F.mapDeg : Int) * projDeg Y = ((natPow F.polyDeg m : Nat) : Int) * projDeg X := by
  have h1 : ∀ y : Y.A, X.degInt (F.pull y) = (F.mapDeg : Int) * Y.degInt y := by
    intro y
    have := F.proj_formula X.one y
    rw [X.one_mul, F.push_one, Y.natSmul_mul, Y.one_mul] at this
    rw [← F.degInt_push, this, Y.degInt_natSmul]
  unfold projDeg
  rw [← h1]
  cases m with
  | zero => simp [ringPow, natPow, F.pull_one]
  | succ k => rw [pull_pow, X.degInt_natSmul]

theorem segre (a b k : Nat) (i : Fin (a + 1)) (j : Fin (b + 1)) :
    segrePow a b k i j = if i.val + j.val = k then (binom k i.val : Int) else 0 := by
  induction k generalizing i j with
  | zero =>
    simp only [segrePow, prodOne, binom_eq]
    by_cases h : i.val = 0 ∧ j.val = 0
    · rw [if_pos h, if_pos (by omega), h.1]; simp
    · rw [if_neg h, if_neg (by omega)]
  | succ k ih =>
    simp only [segrePow, prodAdd, mulH1, mulH2]
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    simp only
    by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
    · subst hi0; subst hj0; simp
    · subst hi0
      simp only [dif_pos, dif_neg hj0, ih, binom_eq, Nat.choose_zero_right]
      split_ifs <;> first | rfl | omega
    · subst hj0
      simp only [dif_neg hi0, ih, binom_eq, dif_pos]
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      split_ifs with h1 h2 h2
      · have : i' = k := by omega
        subst this; simp
      · omega
      · omega
      · rfl
    · simp only [dif_neg hi0, dif_neg hj0, ih, binom_eq]
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      by_cases h : i' + j' + 1 = k
      · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), Nat.choose_succ_succ]
        push_cast; ring
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        simp

end OMA.S_mo_22448.Sol

open OMA.S_mo_22448 OMA.S_mo_22448.Sol in
theorem OMA.solution : type_of% @OMA.S_mo_22448.main := by
  refine ⟨fun m X Y F => key F, ?_, ?_, segre, ?_, ?_, ?_, ?_⟩
  · intro m X Y F hX hY
    have h := key F
    rw [hX, hY] at h
    have h2 : F.mapDeg = natPow F.polyDeg m := by exact_mod_cast (by simpa using h)
    refine ⟨h2, fun hm hd => ?_⟩
    rw [h2, natPow_eq]
    calc F.polyDeg = F.polyDeg ^ 1 := (pow_one _).symm
      _ < F.polyDeg ^ m := Nat.pow_lt_pow_right (by omega) (by omega)
  · intro m X Y F h1
    have h := key F
    rw [h1] at h
    simpa using h
  · intro a b
    unfold prodDegInt
    rw [segre]
    simp
  · refine ⟨?_, ?_⟩
    · unfold prodDegInt; rw [segre]; decide
    · unfold prodDegInt; rw [segre]; decide
  · intro k d m
    unfold blowupPair
    rw [sumInt_eq]
    refine ⟨?_, ?_⟩
    · have : 0 ≤ ∑ i, m i * m i := Finset.sum_nonneg (fun i _ => mul_self_nonneg (m i))
      linarith
    · rintro ⟨i, hi⟩
      have : 0 < ∑ i, m i * m i :=
        Finset.sum_pos' (fun i _ => mul_self_nonneg (m i)) ⟨i, Finset.mem_univ _, mul_self_pos.2 hi⟩
      linarith
  · refine ⟨?_, by decide⟩
    intro x y z
    simp only [cremonaMap]
    refine ⟨by ring, by ring, by ring⟩
