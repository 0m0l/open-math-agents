import OMAStatements.S_oeis_a071033
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace R94
open OMA.S_oeis_a071033

private def zig : ℕ → List Bool | 0 => [] | t + 1 => true :: false :: zig t
private def ew (t : ℕ) := true :: true :: false :: (zig t ++ [true, true])
private def ow (t : ℕ) := true :: true :: true :: false :: (zig t ++ [true, true, true])

private lemma sz : ∀ t s r, scan true false s = false :: r → scan true false (zig t ++ s) = false :: (zig t ++ r)
  | 0, _, _, h => h
  | t + 1, s, r, h => by change false :: true :: scan true false (zig t ++ s) = _; rw [sz t s r h]; rfl

private lemma sh : ∀ t s, zig t ++ (true :: false :: s) = true :: false :: (zig t ++ s)
  | 0, _ => rfl
  | t + 1, s => by change true :: false :: (zig t ++ (true :: false :: s)) = _; rw [sh t s]; rfl

private lemma words : ∀ k, row (2 * k + 2) = ew (2 * k) ∧ row (2 * k + 3) = ow (2 * k)
  | 0 => ⟨rfl, rfl⟩
  | k + 1 => by
    have ih := words k
    have he : row (2 * (k + 1) + 2) = ew (2 * (k + 1)) := by
      rw [show 2 * (k + 1) + 2 = (2 * k + 3) + 1 by omega, row, ih.2]
      change true :: true :: false :: true :: scan true false (zig (2 * k) ++ [true, true, true]) = _
      rw [sz (2 * k) [true, true, true] [true, false, true, true] rfl, sh (2 * k) [true, true]]; rfl
    refine ⟨he, ?_⟩
    rw [show 2 * (k + 1) + 3 = (2 * (k + 1) + 2) + 1 by omega, row, he]
    change true :: true :: true :: scan true false (zig (2 * (k + 1)) ++ [true, true]) = _
    rw [sz (2 * (k + 1)) [true, true] [true, true, true] rfl]; rfl

private lemma ra : ∀ s r x, readWord x (s ++ r) = readWord (readWord x s) r
  | [], _, _ => rfl
  | _ :: s, r, x => ra s r _

private lemma rz : ∀ t x, 99 * readWord x (zig t) + 10 = (99 * x + 10) * 100 ^ t
  | 0, x => by simp [zig, readWord]
  | t + 1, x => by change 99 * readWord ((x * 10 + 1) * 10 + 0) (zig t) + 10 = _; rw [rz t, pow_succ]; ring

theorem sol : type_of% @OMA.S_oeis_a071033.main := by
  intro n hn
  let k := (n - 2) / 2
  have shape := words k
  rcases (show n = 2 * k + 2 ∨ n = 2 * k + 3 by dsimp [k]; omega) with h | h
  · rw [if_neg (by omega), h, shape.1]
    have hv : 990 * readWord 0 (ew (2 * k)) = 1090 * 100 ^ (2 * k + 2) + 890 := by
      change 990 * readWord 110 (zig (2 * k) ++ [true, true]) = _; rw [ra]
      change 990 * ((readWord 110 (zig (2 * k)) * 10 + 1) * 10 + 1) = _
      have hz := rz (2 * k) 110; rw [pow_add]; norm_num at hz ⊢; omega
    omega
  · rw [if_pos (by omega), h, shape.2]
    have hv : 990 * readWord 0 (ow (2 * k)) = 1099 * 100 ^ (2 * k + 3) + 9890 := by
      change 990 * readWord 1110 (zig (2 * k) ++ [true, true, true]) = _; rw [ra]
      change 990 * (((readWord 1110 (zig (2 * k)) * 10 + 1) * 10 + 1) * 10 + 1) = _
      have hz := rz (2 * k) 1110; rw [pow_add]; norm_num at hz ⊢; omega
    omega

end R94

theorem OMA.solution : type_of% @OMA.S_oeis_a071033.main := R94.sol
