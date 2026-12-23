import OMAStatements.S_mo_431956
import Mathlib

namespace OMA.MO431956

open OMA.S_mo_431956

open OMA.S_mo_431956

open OMA.S_mo_431956
theorem main' : 
    ∀ (K : Type) [Zero K] (u : K), u ≠ 0 →
    (∀ c : A K, (∀ j, c 0 j = 0) ↔ ∃ a b, c = first a b) ∧
    (∀ a b : A K, first a b = O ↔ ∃ p q, a = Y p ∧ b = X q) ∧
    (∀ a : A K, X a = O ↔ ∃ p, a = Y p) ∧
    (∀ a : A K, Y a = O ↔ ∃ p, a = X p) ∧
    (∃ a b : B K, shift b = z ∧ ¬ ∃ p : B K, a = shift p ∧ b = z) ∧
    (∃ a b : B K, shift a = z ∧ ¬ ∃ q : B K, a = z ∧ b = shift q) ∧
    (∀ a : B K, a 0 = 0 ↔ ∃ b, a = shift b)
    := by
  intro K _ u hu
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c
    constructor
    · intro hc
      refine ⟨fun i n => c (i + 1) n, fun i n => c (i - 1) n, ?_⟩
      funext i n
      show c i n = if i < 0 then c (i + 1 - 1) n else (if 0 < i then c (i - 1 + 1) n else 0)
      rw [Int.add_sub_cancel, Int.sub_add_cancel]
      by_cases h1 : i < 0
      · rw [if_pos h1]
      · rw [if_neg h1]
        by_cases h2 : 0 < i
        · rw [if_pos h2]
        · rw [if_neg h2]
          have h0 : i = 0 := by omega
          rw [h0]
          exact hc n
    · rintro ⟨a, b, rfl⟩ j
      show (if (0 : Int) < 0 then b (0 + 1) j else (if (0 : Int) < 0 then a (0 - 1) j else 0)) = 0
      rw [if_neg (lt_irrefl 0), if_neg (lt_irrefl 0)]
  · intro a b
    constructor
    · intro h
      have hb : ∀ j n, j ≤ 0 → b j n = 0 := by
        intro j n hj
        have h2 : (if j - 1 < 0 then b (j - 1 + 1) n else X a (j - 1) n) = 0 := congrFun (congrFun h (j - 1)) n
        rw [if_pos (show j - 1 < 0 by omega), Int.sub_add_cancel] at h2
        exact h2
      have ha : ∀ j n, 0 ≤ j → a j n = 0 := by
        intro j n hj
        have h2 : (if j + 1 < 0 then b (j + 1 + 1) n else (if 0 < j + 1 then a (j + 1 - 1) n else 0)) = 0 := congrFun (congrFun h (j + 1)) n
        rw [if_neg (show ¬ j + 1 < 0 by omega), if_pos (show 0 < j + 1 by omega), Int.add_sub_cancel] at h2
        exact h2
      refine ⟨fun i n => a (i - 1) n, fun i n => b (i + 1) n, ?_, ?_⟩
      · funext i n
        show a i n = if i < 0 then a (i + 1 - 1) n else 0
        rw [Int.add_sub_cancel]
        by_cases h1 : i < 0
        · rw [if_pos h1]
        · rw [if_neg h1]
          exact ha i n (by omega)
      · funext i n
        show b i n = if 0 < i then b (i - 1 + 1) n else 0
        rw [Int.sub_add_cancel]
        by_cases h1 : 0 < i
        · rw [if_pos h1]
        · rw [if_neg h1]
          exact hb i n (by omega)
    · rintro ⟨p, q, rfl, rfl⟩
      funext i n
      show (if i < 0 then (if 0 < i + 1 then q (i + 1 - 1) n else 0) else (if 0 < i then (if i - 1 < 0 then p (i - 1 + 1) n else 0) else 0)) = 0
      by_cases h1 : i < 0
      · rw [if_pos h1, if_neg (show ¬ 0 < i + 1 by omega)]
      · rw [if_neg h1]
        by_cases h2 : 0 < i
        · rw [if_pos h2, if_neg (show ¬ i - 1 < 0 by omega)]
        · rw [if_neg h2]
  · intro a
    constructor
    · intro h
      refine ⟨fun i n => a (i - 1) n, ?_⟩
      funext i n
      show a i n = if i < 0 then a (i + 1 - 1) n else 0
      rw [Int.add_sub_cancel]
      by_cases h1 : i < 0
      · rw [if_pos h1]
      · rw [if_neg h1]
        have h2 : (if 0 < i + 1 then a (i + 1 - 1) n else 0) = 0 := congrFun (congrFun h (i + 1)) n
        rw [if_pos (show 0 < i + 1 by omega), Int.add_sub_cancel] at h2
        exact h2
    · rintro ⟨p, rfl⟩
      funext i n
      show (if 0 < i then (if i - 1 < 0 then p (i - 1 + 1) n else 0) else 0) = 0
      by_cases h2 : 0 < i
      · rw [if_pos h2, if_neg (show ¬ i - 1 < 0 by omega)]
      · rw [if_neg h2]
  · intro a
    constructor
    · intro h
      refine ⟨fun i n => a (i + 1) n, ?_⟩
      funext i n
      show a i n = if 0 < i then a (i - 1 + 1) n else 0
      rw [Int.sub_add_cancel]
      by_cases h1 : 0 < i
      · rw [if_pos h1]
      · rw [if_neg h1]
        have h2 : (if i - 1 < 0 then a (i - 1 + 1) n else 0) = 0 := congrFun (congrFun h (i - 1)) n
        rw [if_pos (show i - 1 < 0 by omega), Int.sub_add_cancel] at h2
        exact h2
    · rintro ⟨p, rfl⟩
      funext i n
      show (if i < 0 then (if 0 < i + 1 then p (i + 1 - 1) n else 0) else 0) = 0
      by_cases h2 : i < 0
      · rw [if_pos h2, if_neg (show ¬ 0 < i + 1 by omega)]
      · rw [if_neg h2]
  · refine ⟨fun _ => u, z, ?_, ?_⟩
    · funext n
      cases n with
      | zero => rfl
      | succ m => rfl
    · rintro ⟨p, hp, _⟩
      exact hu (congrFun hp 0)
  · refine ⟨z, fun _ => u, ?_, ?_⟩
    · funext n
      cases n with
      | zero => rfl
      | succ m => rfl
    · rintro ⟨q, _, hq⟩
      exact hu (congrFun hq 0)
  · intro a
    constructor
    · intro h
      refine ⟨fun n => a (n + 1), ?_⟩
      funext n
      cases n with
      | zero => exact h
      | succ m => rfl
    · rintro ⟨b, rfl⟩
      rfl

end OMA.MO431956

theorem OMA.solution : type_of% @OMA.S_mo_431956.main := by
  exact OMA.MO431956.main'
