import OMAStatements.S_oeis_a071033
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open OMA.S_oeis_a071033

private def z : ℕ → List Bool | 0 => [] | t + 1 => true :: false :: z t
private def ew (t : ℕ) := true :: true :: false :: (z t ++ [true, true])
private def ow (t : ℕ) := true :: true :: true :: false :: (z t ++ [true, true, true])

private lemma sz : ∀ t s r, scan true false s = false :: r →
    scan true false (z t ++ s) = false :: (z t ++ r)
  | 0, _, _, h => h
  | t + 1, s, r, h => by change false :: true :: scan true false (z t ++ s) = _; rw [sz t s r h]; rfl

private lemma sh : ∀ t s, z t ++ (true :: false :: s) = true :: false :: (z t ++ s)
  | 0, _ => rfl
  | t + 1, s => by change true :: false :: (z t ++ _) = _; rw [sh t s]; rfl

private lemma wd : ∀ k, row (2 * k + 2) = ew (2 * k) ∧ row (2 * k + 3) = ow (2 * k)
  | 0 => ⟨rfl, rfl⟩
  | k + 1 => by
    have he : row (2 * (k + 1) + 2) = ew (2 * (k + 1)) := by
      rw [show 2 * (k + 1) + 2 = (2 * k + 3) + 1 by omega, row, (wd k).2]
      change true :: true :: false :: true :: scan true false (z (2 * k) ++ [true, true, true]) = _
      rw [sz (2 * k) [true, true, true] [true, false, true, true] rfl, sh (2 * k) [true, true]]; rfl
    refine ⟨he, ?_⟩
    rw [show 2 * (k + 1) + 3 = (2 * (k + 1) + 2) + 1 by omega, row, he]
    change true :: true :: true :: scan true false (z (2 * (k + 1)) ++ [true, true]) = _
    rw [sz (2 * (k + 1)) [true, true] [true, true, true] rfl]; rfl

private lemma ra : ∀ s r x, readWord x (s ++ r) = readWord (readWord x s) r
  | [], _, _ => rfl
  | _ :: s, r, x => ra s r _

private lemma rz : ∀ t x, 99 * readWord x (z t) + 10 = (99 * x + 10) * 100 ^ t
  | 0, _ => by simp [z, readWord]
  | t + 1, x => by change 99 * readWord ((x * 10 + 1) * 10 + 0) (z t) + 10 = _; rw [rz t, pow_succ]; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a071033.main := by
  intro n hn
  let k := (n - 2) / 2
  rcases (show n = 2 * k + 2 ∨ n = 2 * k + 3 by dsimp [k]; omega) with h | h
  · have := rz (2 * k) 110
    have hv : 990 * readWord 0 (ew (2 * k)) = 1090 * 100 ^ (2 * k + 2) + 890 := by
      change 990 * readWord 110 (z (2 * k) ++ [true, true]) = _; rw [ra]
      change 990 * ((readWord 110 (z (2 * k)) * 10 + 1) * 10 + 1) = _; rw [pow_add]; norm_num at *; omega
    rw [if_neg (by omega), h, (wd k).1]; omega
  · have := rz (2 * k) 1110
    have hv : 990 * readWord 0 (ow (2 * k)) = 1099 * 100 ^ (2 * k + 3) + 9890 := by
      change 990 * readWord 1110 (z (2 * k) ++ [true, true, true]) = _; rw [ra]
      change 990 * (((readWord 1110 (z (2 * k)) * 10 + 1) * 10 + 1) * 10 + 1) = _; rw [pow_add]; norm_num at *; omega
    rw [if_pos (by omega), h, (wd k).2]; omega
