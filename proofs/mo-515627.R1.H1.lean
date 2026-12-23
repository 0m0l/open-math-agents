import OMAReductions.R_mo_515627_R1

open OMA.S_mo_515627

private theorem shift_walk {V : Type*} (w : V → V → ℝ) (p : V → ℝ) (l : List V) (x y : V) :
    walkCost (shifted w p) x l y =
    walkCost w x l y + p x + p y + 2 * (l.map p).sum := by
  induction l generalizing x with
  | nil => simp [walkCost, shifted]
  | cons z zs ih =>
    simp only [walkCost, shifted, List.map_cons, List.sum_cons]
    rw [ih]
    ring

private theorem shift_route {V : Type*} (w : V → V → ℝ) (p : V → ℝ) (U : List V)
    (r : Route V) (hr : r.vertices.Perm U) :
    r.cost (shifted w p) = r.cost w + 2 * (U.map p).sum - p r.start - p r.finish := by
  have hc := (hr.map p).sum_eq
  simp [Route.vertices] at hc
  change walkCost (shifted w p) _ _ _ = _
  rw [shift_walk, ← hc]
  simp [Route.cost]
  ring

private theorem abs_walk {V : Type*} (w : V → V → ℝ) (W : ℝ)
    (hW : ∀ x y, |w x y| ≤ W) (l : List V) (x y : V) :
    |walkCost w x l y| ≤ (l.length + 1 : ℝ) * W := by
  induction l generalizing x with
  | nil => simpa [walkCost] using hW x y
  | cons z zs ih =>
    simp only [walkCost, List.length_cons, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ |w x z| + |walkCost w z zs y| := abs_add_le _ _
      _ ≤ W + (zs.length + 1 : ℝ) * W := add_le_add (hW _ _) (ih z)
      _ = _ := by ring

private theorem bound {V : Type*} (w : V → V → ℝ) (W : ℝ) (hW : ∀ x y, |w x y| ≤ W)
    (a : V) (r : Route V) (U : List V) (hr : r.vertices.Perm U) :
    |completion w a r| ≤ ((U.length : ℝ) + 1) * W := by
  have le := hr.length_eq
  simp [Route.vertices] at le
  have hlen : (U.length : ℝ) = r.middle.length + 2 := by exact_mod_cast (by omega : U.length = r.middle.length + 2)
  rw [hlen]
  calc
    _ ≤ (|r.cost w| + |w a r.start|) + |w a r.finish| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ ((r.middle.length+1 : ℝ)*W + W) + W :=
      add_le_add (add_le_add (abs_walk w W hW _ _ _) (hW _ _)) (hW _ _)
    _ = _ := by ring

private theorem distinct_ends {V : Type*} {U : List V} (hu : U.Nodup)
    (r : Route V) (hr : r.vertices.Perm U) : r.start ≠ r.finish := by
  have h := hr.nodup_iff.mpr hu
  simp [Route.vertices] at h
  exact h.1.2

private theorem pinned_cost {V : Type*} [DecidableEq V] (w : V → V → ℝ)
    (a b : V) (M : ℝ) (U : List V) (hu : U.Nodup) (r : Route V) (hr : r.vertices.Perm U) :
    r.cost (shifted w (pin w a b M)) =
      completion w a r + 2 * (U.map (pin w a b M)).sum -
      (if r.start = b ∨ r.finish = b then M else 0) := by
  rw [shift_route w _ U r hr]
  have hne := distinct_ends hu r hr
  by_cases hx : r.start = b <;> by_cases hy : r.finish = b
  · exact (hne (hx.trans hy.symm)).elim
  all_goals simp [pin, hx, hy, completion] <;> ring

theorem OMA.solution : OMA.R_mo_515627_R1.H1 := by
  intro V _ U w a b W hu hw hW q₀ hq₀ he₀ r hr
  let M := (6 * (U.length : ℝ) + 1) * (W+1)
  have compare (q : Route V) (hq : q.vertices.Perm U) (he : q.endsAt b) :
      completion w a r - (if r.start = b ∨ r.finish = b then M else 0) ≤ completion w a q - M := by
    change q.start = b ∨ q.finish = b at he
    have hc := hr.2 q hq
    change r.cost (shifted w (pin w a b M)) ≤ q.cost (shifted w (pin w a b M)) at hc
    rw [pinned_cost _ _ _ _ _ hu _ hr.1, pinned_cost _ _ _ _ _ hu _ hq, if_pos he] at hc
    linarith
  have he : r.endsAt b := by
    by_contra hn
    change ¬ (r.start = b ∨ r.finish = b) at hn
    have hc := compare q₀ hq₀ he₀
    rw [if_neg hn, sub_zero] at hc
    have hl := (abs_le.mp (bound w W hW a r U hr.1)).1
    have hh := (abs_le.mp (bound w W hW a q₀ U hq₀)).2
    have hl₀ := hq₀.length_eq
    simp [Route.vertices] at hl₀
    have hlen : (2 : ℝ) ≤ U.length := by exact_mod_cast (by omega : 2 ≤ U.length)
    dsimp [M] at hc
    nlinarith [mul_nonneg (show 0 ≤ (U.length : ℝ) - 2 by linarith) hw]
  refine ⟨he, fun q hq heq => ?_⟩
  have hc := compare q hq heq
  change r.start = b ∨ r.finish = b at he
  rw [if_pos he] at hc
  linarith
