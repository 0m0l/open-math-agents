import OMAReductions.R_oeis_a284024_R1

/-!
# The odd-phase firing rule of the Rule 782 axis, read off two cells at distance four

The parent step asks that a silent odd generation of the cell (1,0) is followed by a
firing two generations later. Here this is shown to hold if and only if, at every time
t = 1 mod 4 from 25 on, the cell (3,2) is off and the cell (4,1) is on. The support cell
(2,1) carries the argument: for odd t with (2,1) on, it is still on two generations
later exactly when (1,0) is off, or (3,2) is off and (4,1) is on.

This is the four-generation test of the sister step oeis-a284027.R1.H2.R3 (@NOELOO6,
PR 142943), carried over to this sequence so that the sister trees end in the same two
leaves. The support mechanism at (2,1) is due to @RoaringRagnar (PR 88973), the
no-repeat half of the clock to @bobcy2015 (PR 207367), the moving band to @qu1r0ra
(PR 39638) and the checkerboard barrier to @thehalvo (PR 136697). The same two-cell
form was also noted on the desk for this step by @gabrielmontufar.
The starting OEIS conjecture is by Chai Wah Wu.
-/

namespace OMA.R_oeis_a284024_R1_H2_R1
open OMA.S_oeis_a284024 (cell)

namespace Axis
open OMA.R_oeis_a284024_R1 OMA.R_oeis_a284024_R1.Rule782

private lemma axis3 (t : ℕ) (ht : 22 ≤ t) : cell 782 t 3 0 = false :=
  (good safeAxis t ht).2 3 (by decide) (by omega)

private lemma swap01 (t : ℕ) : cell 782 t 0 1 = cell 782 t 1 0 := cell_swap t 1 0
private lemma swap12 (t : ℕ) : cell 782 t 1 2 = cell 782 t 2 1 := cell_swap t 2 1
private lemma swap23 (t : ℕ) : cell 782 t 2 3 = cell 782 t 3 2 := cell_swap t 3 2
private lemma down1 (t : ℕ) : cell 782 t 1 (-1) = cell 782 t 1 1 := cell_neg_j t 1 1
private lemma down2 (t : ℕ) : cell 782 t 2 (-1) = cell 782 t 2 1 := cell_neg_j t 2 1

/-- An active axial cell forces the support cell to be active. -/
private lemma axis_forces_support (t : ℕ) (ht : 22 ≤ t)
    (hx : cell 782 t 1 0 = true) : cell 782 t 2 1 = true := by
  have hnext := (safeAxis (t + 1) (by omega)).2
  rw [cell_succ] at hnext
  norm_num only at hnext
  simp only [(safeAxis t ht).2, axis3 t ht, hx, down2] at hnext
  cases hz : cell 782 t 2 1
  · rw [hz] at hnext
    contradiction
  · rfl

/-- The axial cell is the negation of the diagonal cell one generation earlier. -/
private lemma axis_next (t : ℕ) (ht : 22 ≤ t) : cell 782 (t + 1) 1 0 = !cell 782 t 1 1 := by
  have hsafe := safeAxis t ht
  rw [cell_succ]
  norm_num only
  simp only [hsafe.1, hsafe.2, down1]
  cases cell 782 t 1 0 <;> cases cell 782 t 1 1 <;> rfl

private lemma diag_next (t : ℕ) (hz : cell 782 t 2 1 = true) :
    cell 782 (t + 1) 1 1 = cell 782 t 1 0 := by
  rw [cell_succ]
  norm_num only
  simp only [hz, swap01, swap12]
  cases cell 782 t 1 0 <;> cases cell 782 t 1 1 <;> rfl

private lemma diag_next_off (t : ℕ) (hx : cell 782 t 1 0 = false) :
    cell 782 (t + 1) 1 1 = (if cell 782 t 2 1 = true then false else cell 782 t 1 1) := by
  rw [cell_succ]
  norm_num only
  simp only [hx, swap01, swap12]
  cases cell 782 t 2 1 <;> cases cell 782 t 1 1 <;> rfl

/-- A firing is never repeated two generations later. -/
private lemma quiet (t : ℕ) (ht : 22 ≤ t) (hx : cell 782 t 1 0 = true) :
    cell 782 (t + 2) 1 0 = false := by
  rw [show t + 2 = (t + 1) + 1 by omega, axis_next (t + 1) (by omega),
    diag_next t (axis_forces_support t ht hx), hx]
  rfl

/-- A silent axial cell with an active support cell fires two generations later. -/
private lemma fire (t : ℕ) (ht : 22 ≤ t) (hx : cell 782 t 1 0 = false)
    (hz : cell 782 t 2 1 = true) : cell 782 (t + 2) 1 0 = true := by
  rw [show t + 2 = (t + 1) + 1 by omega, axis_next (t + 1) (by omega), diag_next t hz, hx]
  rfl

/-- Conversely, a silent odd generation followed by a firing needs the support cell. -/
private lemma support_of_fire (t : ℕ) (ht : 22 ≤ t) (odd : t % 2 = 1)
    (hx : cell 782 t 1 0 = false) (hf : cell 782 (t + 2) 1 0 = true) :
    cell 782 t 2 1 = true := by
  have c11 : cell 782 t 1 1 = true := by
    have e := axis_next t ht
    rw [Rule782Core.paired t 1 0 (by omega), hx] at e
    cases hc : cell 782 t 1 1
    · rw [hc] at e
      exact absurd e (by decide)
    · rfl
  rw [show t + 2 = (t + 1) + 1 by omega, axis_next (t + 1) (by omega),
    diag_next_off t hx, c11] at hf
  cases hz : cell 782 t 2 1
  · rw [hz] at hf
    exact absurd hf (by decide)
  · rfl

/-- The four-generation test: the fate of the support cell over two generations. -/
private lemma support_next (t : ℕ) (ht : 22 ≤ t) (odd : t % 2 = 1)
    (live : cell 782 t 2 1 = true) :
    cell 782 (t + 2) 2 1 = (!cell 782 t 1 0 || (!cell 782 t 3 2 && cell 782 t 4 1)) := by
  have upper : cell 782 (t + 1) 2 2 = cell 782 t 3 2 := by
    rw [cell_succ]
    norm_num only
    simp only [live, swap12, swap23]
    cases cell 782 t 2 2 <;> cases cell 782 t 3 2 <;> rfl
  have right : cell 782 (t + 1) 3 1 = (!cell 782 t 3 2 && !cell 782 t 4 1) := by
    rw [cell_succ]
    norm_num only
    simp only [live, axis3 t ht]
    cases cell 782 t 3 1 <;> cases cell 782 t 3 2 <;> cases cell 782 t 4 1 <;> rfl
  rw [show t + 2 = (t + 1) + 1 by omega, cell_succ]
  norm_num only
  simp only [right, diag_next t live, upper,
    (safeAxis (t + 1) (by omega)).2, Rule782Core.paired t 2 1 (by omega), live]
  cases cell 782 t 1 0 <;> cases cell 782 t 3 2 <;> cases cell 782 t 4 1 <;> rfl

private lemma support23 : cell 782 23 2 1 = true := by
  rw [show 23 = 22 + 1 by decide, cell_succ]
  norm_num only
  simp only [cell_eq_gridVal 22 le_rfl]
  decide

private lemma half (t : ℕ) (ht : 22 ≤ t) (odd : t % 2 = 1)
    (a : cell 782 t 2 1 = true) (b : cell 782 t 1 0 = false) :
    cell 782 (t + 2) 2 1 = true ∧ cell 782 (t + 2) 1 0 = true := by
  refine ⟨?_, fire t ht b a⟩
  rw [support_next t ht odd a, b]
  rfl

/-- With both cells behaving, the support cell and the clock persist along odd times. -/
private lemma orbit (dark : ∀ t : ℕ, 22 ≤ t → t % 4 = 1 → cell 782 t 3 2 = false)
    (lit : ∀ t : ℕ, 22 ≤ t → t % 4 = 1 → cell 782 t 4 1 = true) (k : ℕ) :
    (cell 782 (23 + 4 * k) 2 1 = true ∧ cell 782 (23 + 4 * k) 1 0 = false) ∧
    (cell 782 (25 + 4 * k) 2 1 = true ∧ cell 782 (25 + 4 * k) 1 0 = true) := by
  induction k with
  | zero => exact ⟨⟨support23, site23⟩, half 23 (by decide) (by decide) support23 site23⟩
  | succ k ih =>
    obtain ⟨_, a, b⟩ := ih
    have c : cell 782 (23 + 4 * (k + 1)) 2 1 = true := by
      have e := support_next (25 + 4 * k) (by omega) (by omega) a
      rw [show 25 + 4 * k + 2 = 23 + 4 * (k + 1) by ring] at e
      rw [e, b, dark _ (by omega) (by omega), lit _ (by omega) (by omega)]
      rfl
    have d : cell 782 (23 + 4 * (k + 1)) 1 0 = false := by
      have e := quiet (25 + 4 * k) (by omega) b
      rwa [show 25 + 4 * k + 2 = 23 + 4 * (k + 1) by ring] at e
    refine ⟨⟨c, d⟩, ?_⟩
    have e := half _ (by omega) (by omega) c d
    rwa [show 23 + 4 * (k + 1) + 2 = 25 + 4 * (k + 1) by ring] at e

theorem step_of_shell (dark : ∀ t : ℕ, 22 ≤ t → t % 4 = 1 → cell 782 t 3 2 = false)
    (lit : ∀ t : ℕ, 22 ≤ t → t % 4 = 1 → cell 782 t 4 1 = true) :
    OMA.R_oeis_a284024_R1.H2 := by
  intro t ht hodd hoff
  obtain ⟨m, rfl⟩ : ∃ m, t = 23 + 2 * m := ⟨(t - 23) / 2, by omega⟩
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · subst hk
    have e := (orbit dark lit k).2.2
    rwa [show 23 + 2 * (k + k) + 2 = 25 + 4 * k by ring]
  · subst hk
    have e := (orbit dark lit k).2.2
    rw [show 23 + 2 * (2 * k + 1) = 25 + 4 * k by ring, e] at hoff
    exact absurd hoff (by decide)

/-- The parent step alone already fixes the support cell and the clock at odd times. -/
private lemma orbit_of_step (h : OMA.R_oeis_a284024_R1.H2) (k : ℕ) :
    (cell 782 (23 + 4 * k) 2 1 = true ∧ cell 782 (23 + 4 * k) 1 0 = false) ∧
    (cell 782 (25 + 4 * k) 2 1 = true ∧ cell 782 (25 + 4 * k) 1 0 = true) := by
  induction k with
  | zero => exact ⟨⟨support23, site23⟩, half 23 (by decide) (by decide) support23 site23⟩
  | succ k ih =>
    obtain ⟨_, _, b⟩ := ih
    have d : cell 782 (23 + 4 * (k + 1)) 1 0 = false := by
      have e := quiet (25 + 4 * k) (by omega) b
      rwa [show 25 + 4 * k + 2 = 23 + 4 * (k + 1) by ring] at e
    have c : cell 782 (23 + 4 * (k + 1)) 2 1 = true :=
      support_of_fire _ (by omega) (by omega) d (h _ (by omega) (by omega) d)
    refine ⟨⟨c, d⟩, ?_⟩
    have e := half _ (by omega) (by omega) c d
    rwa [show 23 + 4 * (k + 1) + 2 = 25 + 4 * (k + 1) by ring] at e

theorem shell_of_step (h : OMA.R_oeis_a284024_R1.H2) :
    (∀ t : ℕ, 22 ≤ t → t % 4 = 1 → cell 782 t 3 2 = false) ∧
    (∀ t : ℕ, 22 ≤ t → t % 4 = 1 → cell 782 t 4 1 = true) := by
  have both (t : ℕ) (ht : 22 ≤ t) (hm : t % 4 = 1) :
      cell 782 t 3 2 = false ∧ cell 782 t 4 1 = true := by
    obtain ⟨k, rfl⟩ : ∃ k, t = 25 + 4 * k := ⟨(t - 25) / 4, by omega⟩
    obtain ⟨a, b⟩ := (orbit_of_step h k).2
    have e := support_next (25 + 4 * k) (by omega) (by omega) a
    rw [show 25 + 4 * k + 2 = 23 + 4 * (k + 1) by ring, (orbit_of_step h (k + 1)).1.1, b] at e
    cases x : cell 782 (25 + 4 * k) 3 2 <;> cases y : cell 782 (25 + 4 * k) 4 1 <;>
      rw [x, y] at e <;> first | exact ⟨rfl, rfl⟩ | exact absurd e (by decide)
  exact ⟨fun t ht hm => (both t ht hm).1, fun t ht hm => (both t ht hm).2⟩

end Axis

/-- The interior site (3,2) is off at one phase in each group of four. -/
def H1 : Prop := ∀ t : ℕ, 22 ≤ t → t % 4 = 1 → cell 782 t 3 2 = false

/-- The nearby site (4,1) is on at that same phase. -/
def H2 : Prop := ∀ t : ℕ, 22 ≤ t → t % 4 = 1 → cell 782 t 4 1 = true

/-- Nothing is lost: the parent step holds exactly when both conditions do. -/
theorem step_iff : OMA.R_oeis_a284024_R1.H2 ↔ H1 ∧ H2 :=
  ⟨Axis.shell_of_step, fun h => Axis.step_of_shell h.1 h.2⟩

theorem main : H1 → H2 → OMA.R_oeis_a284024_R1.H2 :=
  fun dark lit => Axis.step_of_shell dark lit

end OMA.R_oeis_a284024_R1_H2_R1
