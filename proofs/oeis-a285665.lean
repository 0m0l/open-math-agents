import OMAStatements.S_oeis_a285665

open OMA.S_oeis_a285665

private inductive G | g2 | g5 | g6
private inductive E | e0 | e1 | e2 | e3 | e4 | e5
private inductive T | head | g (k : G) | e (k : E)

private def b : T → List Bool
  | .head => []
  | .g .g2 => [false, false, true]
  | .e .e0 => [false, false, false, false, false, true, false]
  | .g .g5 => [false, false, false, false, false, true]
  | .e .e1 => [false, false, true, false, false, false, false, false]
  | .g .g6 => [false, false, false, false, false, false, true]
  | .e .e2 => [false, false, false, false, false, true, false, false, true, false]
  | .e .e3 => [false, false, false, false, false, false, true, false, false, false, false]
  | .e .e4 => [false, false, false, false, false, true, false, false, true]
  | .e .e5 => [false, false, false, false, false, false, true, false, false, false]

private def m : T → List T
  | .head => [.head, .g .g2] | .g .g2 => [.g .g5] | .e .e0 => [.e .e1]
  | .g .g5 => [.g .g2, .g .g6] | .e .e1 => [.e .e2] | .g .g6 => [.g .g2, .g .g2, .g .g5]
  | .e .e2 => [.g .g2, .e .e3] | .e .e3 => [.g .g2, .g .g2, .e .e4]
  | .e .e4 => [.g .g2, .e .e5] | .e .e5 => [.g .g2, .g .g2, .e .e0]

private inductive B : List T → Prop | l e : B [.e e] | c x {s} : B s → B (.g x :: s)

private theorem B_m {s} (hs : B s) : B (s.flatMap m) := by
  induction hs with
  | l e => cases e <;> repeat constructor
  | c g _ ih => cases g <;> repeat first | exact ih | constructor

private theorem rwb {s} (hs : B s) : rewrite (s.flatMap b) = [false, false, true] ++ (s.flatMap m).flatMap b := by
  induction hs with
  | l e => cases e <;> rfl
  | @c g t _ ih =>
    have st (v : List Bool) : rewrite (b (.g g) ++ v) = rewrite (b (.g g)) ++ rewrite v := by cases g <;> rfl
    change rewrite (b (.g g) ++ t.flatMap b) = _; rw [st, ih]; cases g <;> rfl

private def bo : ℕ → List T | 0 => [.g .g2, .e .e0] | n + 1 => .g .g2 :: (bo n).flatMap m
private theorem form n : B (bo n) := by induction n with | zero => repeat constructor | succ _ ih => exact .c _ (B_m ih)
private theorem ew n : word (n + 3) = (.head :: bo n).flatMap b := by
  induction n with | zero => rfl | succ n ih => exact (congrArg rewrite ih).trans (rwb (form n))

private def ct (f : T → ℤ) : List T → ℤ | [] => 0 | t :: s => f t + ct f s
private def wt : ℕ → T → ℤ | 0, t => (b t).length | n + 1, t => ct (wt n) (m t)
private theorem cta f s v : ct f (s ++ v) = ct f s + ct f v := by induction s with | nil => simp [ct] | cons _ _ ih => simp [ct, ih, Int.add_assoc]
private theorem co k n : ct (wt k) (.head :: bo n) = ((word (n + k + 3)).length : ℤ) := by
  induction k generalizing n with
  | zero => rw [ew]; induction (.head :: bo n) with | nil => rfl | cons t s ih => simpa [ct, wt, List.flatMap] using congrArg (((b t).length : ℤ) + ·) ih
  | succ k ih =>
    have ce s : ct (wt (k + 1)) s = ct (wt k) (s.flatMap m) := by
      induction s with | nil => rfl | cons t s is => exact (congrArg (ct (wt k) (m t) + ·) is).trans (cta _ _ _).symm
    rw [ce]; exact (ih (n + 1)).trans (by rw [show n + 1 + k = n + (k + 1) by omega])

set_option maxRecDepth 8192 in
theorem OMA.solution : type_of% @OMA.S_oeis_a285665.main := fun n => by
  induction n using Nat.strong_induction_on with
  | h n ih => match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => decide
    | n + 11 =>
      have rcs s : ct (wt 8) s = ct (wt 7) s + 2 * ct (wt 6) s - ct (wt 5) s - ct (wt 4) s + 2 * ct (wt 3) s - 2 * ct (wt 1) s := by
        induction s with
        | nil => rfl
        | cons t _ _ =>
          have : wt 8 t = wt 7 t + 2 * wt 6 t - wt 5 t - wt 4 t + 2 * wt 3 t - 2 * wt 1 t := by
            cases t with | head => decide | g x => cases x <;> decide | e x => cases x <;> decide
          simp only [ct]; omega
      have hr := rcs (.head :: bo n); simp only [co] at hr
      change ((word (n + 11)).length : ℤ) = ((word (n + 10)).length : ℤ) + 2 * ((word (n + 9)).length : ℤ) - ((word (n + 8)).length : ℤ) - ((word (n + 7)).length : ℤ) + 2 * ((word (n + 6)).length : ℤ) - 2 * ((word (n + 4)).length : ℤ) at hr
      rw [hr, reference]
      change ((word (n + 10)).length : ℤ) + 2 * ((word (n + 9)).length : ℤ) - ((word (n + 8)).length : ℤ) - ((word (n + 7)).length : ℤ) + 2 * ((word (n + 6)).length : ℤ) - 2 * ((word (n + 4)).length : ℤ) =
        reference (n + 10) + 2 * reference (n + 9) - reference (n + 8) - reference (n + 7) + 2 * reference (n + 6) - 2 * reference (n + 4)
      rw [ih (n + 10) (by omega), ih (n + 9) (by omega), ih (n + 8) (by omega), ih (n + 7) (by omega), ih (n + 6) (by omega), ih (n + 4) (by omega)]
