import OMAStatements.S_oeis_a285383
import Mathlib

namespace OMA.P
open OMA.S_oeis_a285383

private def ng (c : ℕ) := if c = 0 then 1 else 0
private lemma ml (c : ℕ) : (morph c).length = 2 := by cases c <;> rfl

private lemma fl : ∀ w : List ℕ, (w.flatMap morph).length = 2 * w.length
  | [] => rfl
  | c :: w => by rw [List.flatMap_cons, List.length_append, ml, fl w, List.length_cons]; ring

private lemma fe : ∀ (w : List ℕ) j, (w.flatMap morph)[2 * j]? = w[j]?.map ng
  | [], _ => by simp
  | c :: w, 0 => by cases c <;> simp [morph, ng]
  | c :: w, j + 1 => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [ml]; omega), ml,
      show 2 * (j + 1) - 2 = 2 * j by omega, fe w]; simp

private lemma fo : ∀ (w : List ℕ) j, (w.flatMap morph)[2 * j + 1]? = w[j]?.map (fun _ => 1)
  | [], _ => by simp
  | c :: w, 0 => by cases c <;> simp [morph]
  | c :: w, j + 1 => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [ml]; omega), ml,
      show 2 * (j + 1) + 1 - 2 = 2 * j + 1 by omega, fo w]; simp

private lemma il : ∀ k, (iter k).length = 2 ^ k
  | 0 => rfl
  | k + 1 => by change ((iter k).flatMap morph).length = _; rw [fl, il k, pow_succ]; ring

private lemma itl : ∀ k i, 1 ≤ i → i < 2 ^ k → (iter k)[i]? = some (A035263 i)
  | 0, _, _, h2 => by simp at h2; omega
  | k + 1, i, h1, h2 => by
    change ((iter k).flatMap morph)[i]? = _
    rw [pow_succ] at h2
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
    · rw [fe, itl k j (by omega) (by omega)]; simp only [Option.map_some, Option.some.injEq]
      unfold A035263 ng
      have h : padicValNat 2 (2 * (2 * j)) = 1 + padicValNat 2 (2 * j) := by
        rw [padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num)]
      rw [h]; split_ifs <;> omega
    · rw [fo, List.getElem?_eq_getElem (by rw [il]; omega)]
      simp only [Option.map_some, Option.some.injEq]
      unfold A035263
      rw [padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num),
        padicValNat.eq_zero_of_not_dvd (by omega)]

theorem sol : type_of% @OMA.S_oeis_a285383.main := by
  intro n hn; unfold a
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    simp [iter, morph, A035263]
  · rw [List.getD_eq_getElem?_getD, itl (2 * n) (n - 1) (by omega) (by have := @Nat.lt_two_pow_self (2 * n); omega)]
    simp

end OMA.P

theorem OMA.solution : type_of% @OMA.S_oeis_a285383.main := OMA.P.sol
