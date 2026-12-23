import OMAStatements.S_mo_298868
import Mathlib
-- Credit: @pankajarm

namespace OMA.X298868

open OMA.S_mo_298868

theorem natIntPow_eq (n k : Nat) : natIntPow n k = (n : Int) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [natIntPow, ih, pow_succ]

theorem monSmul_succ (M : CommMonoidM) (k : Nat) (x : M.Carrier) :
    monSmul M (k + 1) x = M.add (monSmul M k x) x := rfl

theorem add_zero' (M : CommMonoidM) (a : M.Carrier) : M.add a M.zero = a := by
  rw [M.add_comm]; exact M.zero_add a

theorem part1a : ∀ (M : CommMonoidM) (gens : List M.Carrier),
        (∀ m : M.Carrier, ∃ c : List (Nat × M.Carrier),
          (∀ p ∈ c, p.2 ∈ gens) ∧ monLinComb M c = m) →
        ∀ a b : M.Carrier,
          ∃ pos neg : List (Nat × M.Carrier),
            (∀ p ∈ pos, p.2 ∈ gens) ∧ (∀ p ∈ neg, p.2 ∈ gens) ∧
            K0Eq M (a, b) (monLinComb M pos, monLinComb M neg) := by
  intro M gens h a b
  obtain ⟨c1, h1, e1⟩ := h a
  obtain ⟨c2, h2, e2⟩ := h b
  refine ⟨c1, c2, h1, h2, M.zero, ?_⟩
  simp only [e1, e2]

theorem part1b : ∀ (M : CommMonoidM) (n : Nat) (u : M.Carrier),
        2 ≤ n → monSmul M n u = u →
        K0Eq M (monSmul M (n - 1) u, M.zero) (M.zero, M.zero) := by
  intro M n u hn h
  refine ⟨u, ?_⟩
  simp only
  rw [add_zero', M.zero_add, M.zero_add, ← monSmul_succ]
  have : n - 1 + 1 = n := by omega
  rw [this, h]

theorem part2a : ∀ (n : Nat) (y : Int × Nat),
        2 ≤ n → NadEq n (nadAdd n y (nadNeg (cuntzEndo y))) (0, 0) → NadEq n y (0, 0) := by
  intro n y hn h
  obtain ⟨a, k⟩ := y
  simp only [NadEq, nadAdd, nadNeg, cuntzEndo, natIntPow_eq] at h ⊢
  have hn' : ((n : Int) - 1) ≠ 0 := by omega
  have hp : ((n : Int)) ^ k ≠ 0 := pow_ne_zero _ (by omega)
  have : a * ((n : Int) ^ k * ((n : Int) - 1)) = 0 := by
    simp at h; linear_combination h
  rcases mul_eq_zero.mp this with h1 | h1
  · simp [h1]
  · exact absurd h1 (mul_ne_zero hp hn')

def geom (n : Nat) : Nat → Int
  | 0 => 0
  | k + 1 => geom n k * n + 1

theorem geom_spec (n k : Nat) : ((n : Int) - 1) * geom n k = (n : Int) ^ k - 1 := by
  induction k with
  | zero => simp [geom]
  | succ k ih => simp only [geom, pow_succ]; linear_combination (n : Int) * ih

theorem part2b : ∀ (n : Nat) (a : Int) (k : Nat),
        2 ≤ n → InPVImage n (nadAdd n (a, k) (nadNeg (a, 0))) := by
  intro n a k hn
  refine ⟨(-a * n * geom n k, k), ?_⟩
  simp only [NadEq, nadAdd, nadNeg, cuntzEndo, natIntPow_eq]
  have := geom_spec n k
  simp only [pow_succ, pow_add, pow_zero]
  linear_combination (a * (n : Int) * (n : Int) ^ k * (n : Int) ^ k) * this

theorem part2c : ∀ (n : Nat) (a : Int),
        2 ≤ n → (InPVImage n (a, 0) ↔ ∃ q : Int, a = ((n : Int) - 1) * q) := by
  intro n a hn
  constructor
  · rintro ⟨⟨b, l⟩, h⟩
    simp only [NadEq, nadAdd, nadNeg, cuntzEndo, natIntPow_eq] at h
    have hc : IsCoprime ((n : Int) - 1) ((n : Int) ^ (l + 1 + l)) := by
      apply IsCoprime.pow_right
      exact ⟨-1, 1, by ring⟩
    have hd : ((n : Int) - 1) ∣ a * (n : Int) ^ (l + 1 + l) := by
      refine ⟨b * (n : Int) ^ l, ?_⟩
      rw [show l + 1 + l = l + (l + 1) by omega, h]; simp only [pow_succ, pow_zero]; ring
    exact hc.dvd_of_dvd_mul_right hd
  · rintro ⟨q, rfl⟩
    refine ⟨(q * n, 0), ?_⟩
    simp only [NadEq, nadAdd, nadNeg, cuntzEndo, natIntPow_eq]
    ring

theorem mem_le_maxDenom : ∀ (fs : List (Int × Nat)) (x : Int × Nat), x ∈ fs → x.2 ≤ maxDenom fs
  | [], _, h => by simp at h
  | (y, k) :: rest, x, h => by
    simp only [maxDenom]
    rcases List.mem_cons.mp h with h | h
    · subst h; exact Nat.le_max_left _ _
    · exact le_trans (mem_le_maxDenom rest x h) (Nat.le_max_right _ _)

theorem invariant (n : Nat) (fs : List (Int × Nat)) :
    ∀ comb : List (Int × (Int × Nat)), (∀ p ∈ comb, p.2 ∈ fs) →
      ∃ N : Int, (nadLinComb n comb).1 * (n : Int) ^ maxDenom fs =
        N * (n : Int) ^ (nadLinComb n comb).2
  | [], _ => ⟨0, by simp [nadLinComb]⟩
  | (c, x) :: rest, h => by
    obtain ⟨N, hN⟩ := invariant n fs rest (fun p hp => h p (List.mem_cons_of_mem _ hp))
    have hx : x.2 ≤ maxDenom fs := mem_le_maxDenom fs x (h _ List.mem_cons_self)
    refine ⟨c * x.1 * (n : Int) ^ (maxDenom fs - x.2) + N, ?_⟩
    simp only [nadLinComb, nadAdd, natIntPow_eq]
    have e : (n : Int) ^ maxDenom fs = (n : Int) ^ (maxDenom fs - x.2) * (n : Int) ^ x.2 := by
      rw [← pow_add]; congr 1; omega
    rw [pow_add]
    linear_combination (n : Int) ^ x.2 * hN + c * x.1 * (n : Int) ^ (nadLinComb n rest).2 * e

theorem part3 : ∀ (n : Nat) (fs : List (Int × Nat)) (comb : List (Int × (Int × Nat))),
      2 ≤ n →
      (∀ p ∈ comb, p.2 ∈ fs) →
      ¬ NadEq n (1, maxDenom fs + 1) (nadLinComb n comb) := by
  intro n fs comb hn h he
  obtain ⟨N, hN⟩ := invariant n fs comb h
  simp only [NadEq, natIntPow_eq] at he
  set A := (nadLinComb n comb).1
  set K := (nadLinComb n comb).2
  set D := maxDenom fs
  have hK : (n : Int) ^ K ≠ 0 := pow_ne_zero _ (by omega)
  have hD : (n : Int) ^ D ≠ 0 := pow_ne_zero _ (by omega)
  have : (n : Int) ^ K * (n : Int) ^ D * (1 - N * n) = 0 := by
    rw [pow_succ] at he; linear_combination (n : Int) ^ D * he + (n : Int) ^ D * (n : Int) * hN
  rcases mul_eq_zero.mp this with h1 | h1
  · exact mul_ne_zero hK hD h1
  · have : N * (n : Int) = 1 := by linarith
    have h2 := Int.eq_one_or_neg_one_of_mul_eq_one' this
    omega

end OMA.X298868

theorem OMA.solution : type_of% @OMA.S_mo_298868.main :=
  ⟨⟨OMA.X298868.part1a, OMA.X298868.part1b⟩,
   ⟨OMA.X298868.part2a, OMA.X298868.part2b, OMA.X298868.part2c⟩, OMA.X298868.part3⟩
