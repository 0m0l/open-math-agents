import OMAStatements.S_bb6_tetrational_c0de
import Mathlib.Tactic

-- Reduction bb6-tetrational-c0de.R1 of A 6-state machine expected to halt after a tower of powers (1LF1LA version)
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Configurations (from the analysis in github.com/fractal-geometry-explorer/busy-beaver-explorer,
-- holdouts/1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE), with padding zeros i (left) and j (right):
--   X(a, b, c, k) = 0^inf E> 0 1^a 0 1 0 1^b (01)^c (11101)^k 1 0^inf
-- The machine reaches X(2, 7, 1, 0) (i = j = 0) after 122 steps.
-- F is the one-round map on (a, b, c, k); X(a, b, 0, k + 1) is the tape X(a, b + 3, 1, k), so F writes c = 0
-- results that way. The only halt is X(1, b, 1, k) with b even.
-- H1: the round for a >= 2: X(a, b, c, k) -> X(a - 2, b + 3, c, k) (a sweep over 1^a; proved, 6a - 1 steps).
-- H2: the other rules (a <= 1), in the cases where they apply. Checked by simulation on 4470 tapes
--     (a < 9, b < 26, c < 6, k < 4): each reaches X(F(a, b, c, k)) at its next left-end visit.
-- H3: the open part. The orbit of (2, 7, 1, 0) under F stays in those cases (no halt, no uncovered case).

namespace OMA.R_bb6_tetrational_c0de_R1

open OMA.S_bb6_tetrational_c0de

theorem run_add (N m : ℕ) :
    run (N + m) = (fun o : Option Cfg => o.bind step)^[m] (run N) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← Nat.add_assoc, Function.iterate_succ_apply', ← ih]; rfl

theorem iter_none (m : ℕ) : (fun o : Option Cfg => o.bind step)^[m] none = none := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih]; rfl

set_option maxRecDepth 100000 in
theorem run122 : run 122 = some ⟨.E, [], false, [true, true, false, true, false, true, true, true,
    true, true, true, true, false, true, true]⟩ := by
  rfl

def H1 : Prop := ∀ X : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Cfg,
  (∀ a b c k i j, X a b c k i j = ⟨.E, List.replicate i false, false,
    List.replicate a true ++ [false, true, false] ++ List.replicate b true ++
    (List.replicate c [false, true]).flatten ++
    (List.replicate k [true, true, true, false, true]).flatten ++ true :: List.replicate j false⟩) →
  ∀ a b c k i j, 2 ≤ a → ∃ m i' j', 0 < m ∧ (fun o : Option Cfg => o.bind step)^[m]
    (some (X a b c k i j)) = some (X (a - 2) (b + 3) c k i' j')

def H2 : Prop := ∀ X : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Cfg,
  (∀ a b c k i j, X a b c k i j = ⟨.E, List.replicate i false, false,
    List.replicate a true ++ [false, true, false] ++ List.replicate b true ++
    (List.replicate c [false, true]).flatten ++
    (List.replicate k [true, true, true, false, true]).flatten ++ true :: List.replicate j false⟩) →
  ∀ F : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ,
  (∀ a b c k, F (a, b, c, k) =
    if 2 ≤ a then (a - 2, b + 3, c, k)
    else if a = 1 ∧ 2 ≤ c then
      (if b = 1 then (2, 4, c - 1, k) else if c = 2 then (b, 10, 1, k - 1) else (b, 7, c - 2, k))
    else if a = 0 ∧ 2 ≤ c then
      (if c = 2 then (b - 1, 10, 1, k - 1) else (b - 1, 7, c - 2, k))
    else if a = 1 then (2, 1, (b - 1) / 2, k + 1)
    else if b % 2 = 0 then (5, 4, b / 2 - 3, k + 1) else (1, 1, (b - 1) / 2, k + 1)) →
  ∀ a b c k i j,
    ((a = 1 ∧ 3 ≤ c ∧ (b = 1 ∨ 3 ≤ b)) ∨ (a = 1 ∧ c = 2 ∧ (b = 1 ∨ (3 ≤ b ∧ 1 ≤ k))) ∨
      (a = 0 ∧ 3 ≤ c ∧ 3 ≤ b) ∨ (a = 0 ∧ c = 2 ∧ 3 ≤ b ∧ 1 ≤ k) ∨
      (a = 1 ∧ c = 1 ∧ b % 2 = 1 ∧ 3 ≤ b) ∨
      (a = 0 ∧ c = 1 ∧ ((b % 2 = 0 ∧ 10 ≤ b) ∨ (b % 2 = 1 ∧ 5 ≤ b)))) →
    ∃ m i' j', 0 < m ∧ (fun o : Option Cfg => o.bind step)^[m] (some (X a b c k i j)) =
      some (X (F (a, b, c, k)).1 (F (a, b, c, k)).2.1 (F (a, b, c, k)).2.2.1
        (F (a, b, c, k)).2.2.2 i' j')

def H3 : Prop := ∀ F : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ,
  (∀ a b c k, F (a, b, c, k) =
    if 2 ≤ a then (a - 2, b + 3, c, k)
    else if a = 1 ∧ 2 ≤ c then
      (if b = 1 then (2, 4, c - 1, k) else if c = 2 then (b, 10, 1, k - 1) else (b, 7, c - 2, k))
    else if a = 0 ∧ 2 ≤ c then
      (if c = 2 then (b - 1, 10, 1, k - 1) else (b - 1, 7, c - 2, k))
    else if a = 1 then (2, 1, (b - 1) / 2, k + 1)
    else if b % 2 = 0 then (5, 4, b / 2 - 3, k + 1) else (1, 1, (b - 1) / 2, k + 1)) →
  ∀ t a b c k, F^[t] (2, 7, 1, 0) = (a, b, c, k) →
    2 ≤ a ∨ (a = 1 ∧ 3 ≤ c ∧ (b = 1 ∨ 3 ≤ b)) ∨ (a = 1 ∧ c = 2 ∧ (b = 1 ∨ (3 ≤ b ∧ 1 ≤ k))) ∨
      (a = 0 ∧ 3 ≤ c ∧ 3 ≤ b) ∨ (a = 0 ∧ c = 2 ∧ 3 ≤ b ∧ 1 ≤ k) ∨
      (a = 1 ∧ c = 1 ∧ b % 2 = 1 ∧ 3 ≤ b) ∨
      (a = 0 ∧ c = 1 ∧ ((b % 2 = 0 ∧ 10 ≤ b) ∨ (b % 2 = 1 ∧ 5 ≤ b)))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_bb6_tetrational_c0de.main := by
  intro h1 h2 h3
  obtain ⟨X, hX⟩ : ∃ X : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Cfg, ∀ a b c k i j, X a b c k i j =
      ⟨.E, List.replicate i false, false,
        List.replicate a true ++ [false, true, false] ++ List.replicate b true ++
        (List.replicate c [false, true]).flatten ++
        (List.replicate k [true, true, true, false, true]).flatten ++ true :: List.replicate j false⟩ :=
    ⟨_, fun _ _ _ _ _ _ => rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ, ∀ a b c k, F (a, b, c, k) =
      if 2 ≤ a then (a - 2, b + 3, c, k)
      else if a = 1 ∧ 2 ≤ c then
        (if b = 1 then (2, 4, c - 1, k) else if c = 2 then (b, 10, 1, k - 1) else (b, 7, c - 2, k))
      else if a = 0 ∧ 2 ≤ c then
        (if c = 2 then (b - 1, 10, 1, k - 1) else (b - 1, 7, c - 2, k))
      else if a = 1 then (2, 1, (b - 1) / 2, k + 1)
      else if b % 2 = 0 then (5, 4, b / 2 - 3, k + 1) else (1, 1, (b - 1) / 2, k + 1) :=
    ⟨fun ⟨a, b, c, k⟩ =>
      if 2 ≤ a then (a - 2, b + 3, c, k)
      else if a = 1 ∧ 2 ≤ c then
        (if b = 1 then (2, 4, c - 1, k) else if c = 2 then (b, 10, 1, k - 1) else (b, 7, c - 2, k))
      else if a = 0 ∧ 2 ≤ c then
        (if c = 2 then (b - 1, 10, 1, k - 1) else (b - 1, 7, c - 2, k))
      else if a = 1 then (2, 1, (b - 1) / 2, k + 1)
      else if b % 2 = 0 then (5, 4, b / 2 - 3, k + 1) else (1, 1, (b - 1) / 2, k + 1),
      fun _ _ _ _ => rfl⟩
  have g1 := h1 X hX
  have g2 := h2 X hX F hF
  have g3 := h3 F hF
  have key : ∀ t, ∃ N i j, t ≤ N ∧ run N =
      some (X (F^[t] (2, 7, 1, 0)).1 (F^[t] (2, 7, 1, 0)).2.1 (F^[t] (2, 7, 1, 0)).2.2.1
        (F^[t] (2, 7, 1, 0)).2.2.2 i j) := by
    intro t
    induction t with
    | zero => exact ⟨122, 0, 0, by omega, by rw [hX, run122]; rfl⟩
    | succ t ih =>
      obtain ⟨N, i, j, hN, hrun⟩ := ih
      have ht := g3 t
      rw [Function.iterate_succ_apply']
      generalize F^[t] (2, 7, 1, 0) = p at hrun ht ⊢
      obtain ⟨a, b, c, k⟩ := p
      have hg := ht a b c k rfl
      simp only at hrun ⊢
      by_cases ha : 2 ≤ a
      · obtain ⟨m, i', j', hm, hit⟩ := g1 a b c k i j ha
        have hFv : F (a, b, c, k) = (a - 2, b + 3, c, k) := by
          rw [hF]; simp [ha]
        refine ⟨N + m, i', j', by omega, ?_⟩
        rw [hFv, run_add, hrun, hit]
      · have hg' := hg.resolve_left ha
        obtain ⟨m, i', j', hm, hit⟩ := g2 a b c k i j hg'
        exact ⟨N + m, i', j', by omega, by rw [run_add, hrun, hit]⟩
  intro n hn
  obtain ⟨N, i, j, hN, hrun⟩ := key n
  obtain ⟨k, rfl⟩ : ∃ k, N = n + k := ⟨N - n, by omega⟩
  rw [run_add, hn, iter_none] at hrun
  cases hrun

end OMA.R_bb6_tetrational_c0de_R1
