import OMAStatements.S_bb6_integer_map_96
import Mathlib.Tactic

-- Reduction bb6-integer-map-96.R1 of Does this 6-state machine, equal to a small integer map, ever halt? (1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD)
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Configurations C(a, b, d) = 0^inf 1^a (10)^b A> 1^d 0^inf, as in google-deepmind/cryptids
-- (BusyBeaver/BB6/Accelerations/FixedArityReduction). `c a b d i j` is C(a, b, d) with i and j
-- explicit padding zeros on the left and right lists. F is the one-round map on (a, b, d).
-- H1: the rule C(a+3, b, d+1) -> C(a, b+2, d) (two sweeps over the (10)^b block).
-- H2: the other machine rules (d = 0 or a < 3), except the halting case a = 0, d = b + 2.
-- H3: the open part. Iterating F from (0, 0, 0) never reaches a = 0, d = b + 2.

namespace OMA.R_bb6_integer_map_96_R1

open OMA.S_bb6_integer_map_96

theorem run_add (N m : ℕ) :
    run (N + m) = (fun o : Option Cfg => o.bind step)^[m] (run N) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← Nat.add_assoc, Function.iterate_succ_apply', ← ih]; rfl

theorem iter_none (m : ℕ) : (fun o : Option Cfg => o.bind step)^[m] none = none := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih]; rfl

def H1 : Prop := ∀ c : ℕ → ℕ → ℕ → ℕ → ℕ → Cfg,
  (∀ a b d i j, c a b d i j = ⟨.A, (List.replicate b [Symbol.s0, Symbol.s1]).flatten ++
    List.replicate a .s1 ++ List.replicate i Symbol.s0,
    (List.replicate d Symbol.s1 ++ List.replicate j Symbol.s0).headD .s0,
    (List.replicate d Symbol.s1 ++ List.replicate j Symbol.s0).tail⟩) →
  ∀ a b d i j, ∃ m, 0 < m ∧ (fun o : Option Cfg => o.bind step)^[m]
    (some (c (a + 3) b (d + 1) i j)) = some (c a (b + 2) d i j)

def H2 : Prop := ∀ c : ℕ → ℕ → ℕ → ℕ → ℕ → Cfg,
  (∀ a b d i j, c a b d i j = ⟨.A, (List.replicate b [Symbol.s0, Symbol.s1]).flatten ++
    List.replicate a .s1 ++ List.replicate i Symbol.s0,
    (List.replicate d Symbol.s1 ++ List.replicate j Symbol.s0).headD .s0,
    (List.replicate d Symbol.s1 ++ List.replicate j Symbol.s0).tail⟩) →
  ∀ F : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ,
  (∀ a b d, F (a, b, d) =
    if d = 0 then (a + 1, 0, 2 * b + 2)
    else if 3 ≤ a then (a - 3, b + 2, d - 1)
    else if a = 2 then (0, b + 1, d - 1)
    else if a = 1 then (if b = 0 then (0, 0, d + 2) else (1, b + 2 * d, 0))
    else if d = 1 then (if b = 0 then (0, 2, 5) else (0, 2, 2 * b + 1))
    else if d ≤ b + 1 then (3 * d - 4, 3, 2 * b - 2 * d + 3)
    else if d = b + 2 then (a, b, d)
    else if d = b + 3 then (3 * b + 2, 0, 6)
    else if d = b + 4 then (3 * b + 4, 0, 4)
    else (3 * b + 3, 2, d - b - 5)) →
  ∀ a b d i j, (d = 0 ∨ a < 3) → ¬ (a = 0 ∧ d = b + 2) →
  ∃ m i' j', 0 < m ∧ (fun o : Option Cfg => o.bind step)^[m] (some (c a b d i j)) =
    some (c (F (a, b, d)).1 (F (a, b, d)).2.1 (F (a, b, d)).2.2 i' j')

def H3 : Prop := ∀ F : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ,
  (∀ a b d, F (a, b, d) =
    if d = 0 then (a + 1, 0, 2 * b + 2)
    else if 3 ≤ a then (a - 3, b + 2, d - 1)
    else if a = 2 then (0, b + 1, d - 1)
    else if a = 1 then (if b = 0 then (0, 0, d + 2) else (1, b + 2 * d, 0))
    else if d = 1 then (if b = 0 then (0, 2, 5) else (0, 2, 2 * b + 1))
    else if d ≤ b + 1 then (3 * d - 4, 3, 2 * b - 2 * d + 3)
    else if d = b + 2 then (a, b, d)
    else if d = b + 3 then (3 * b + 2, 0, 6)
    else if d = b + 4 then (3 * b + 4, 0, 4)
    else (3 * b + 3, 2, d - b - 5)) →
  ∀ t, ¬ ((F^[t] (0, 0, 0)).1 = 0 ∧ (F^[t] (0, 0, 0)).2.2 = (F^[t] (0, 0, 0)).2.1 + 2)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_bb6_integer_map_96.main := by
  intro h1 h2 h3
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ → ℕ → ℕ → ℕ → Cfg, ∀ a b d i j, c a b d i j =
      ⟨.A, (List.replicate b [Symbol.s0, Symbol.s1]).flatten ++
        List.replicate a .s1 ++ List.replicate i Symbol.s0,
        (List.replicate d Symbol.s1 ++ List.replicate j Symbol.s0).headD .s0,
        (List.replicate d Symbol.s1 ++ List.replicate j Symbol.s0).tail⟩ :=
    ⟨_, fun _ _ _ _ _ => rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ, ∀ a b d, F (a, b, d) =
      if d = 0 then (a + 1, 0, 2 * b + 2)
      else if 3 ≤ a then (a - 3, b + 2, d - 1)
      else if a = 2 then (0, b + 1, d - 1)
      else if a = 1 then (if b = 0 then (0, 0, d + 2) else (1, b + 2 * d, 0))
      else if d = 1 then (if b = 0 then (0, 2, 5) else (0, 2, 2 * b + 1))
      else if d ≤ b + 1 then (3 * d - 4, 3, 2 * b - 2 * d + 3)
      else if d = b + 2 then (a, b, d)
      else if d = b + 3 then (3 * b + 2, 0, 6)
      else if d = b + 4 then (3 * b + 4, 0, 4)
      else (3 * b + 3, 2, d - b - 5) :=
    ⟨fun ⟨a, b, d⟩ =>
      if d = 0 then (a + 1, 0, 2 * b + 2)
      else if 3 ≤ a then (a - 3, b + 2, d - 1)
      else if a = 2 then (0, b + 1, d - 1)
      else if a = 1 then (if b = 0 then (0, 0, d + 2) else (1, b + 2 * d, 0))
      else if d = 1 then (if b = 0 then (0, 2, 5) else (0, 2, 2 * b + 1))
      else if d ≤ b + 1 then (3 * d - 4, 3, 2 * b - 2 * d + 3)
      else if d = b + 2 then (a, b, d)
      else if d = b + 3 then (3 * b + 2, 0, 6)
      else if d = b + 4 then (3 * b + 4, 0, 4)
      else (3 * b + 3, 2, d - b - 5), fun _ _ _ => rfl⟩
  have g1 := h1 c hc
  have g2 := h2 c hc F hF
  have g3 := h3 F hF
  have key : ∀ t, ∃ N i j, t ≤ N ∧ run N =
      some (c (F^[t] (0, 0, 0)).1 (F^[t] (0, 0, 0)).2.1 (F^[t] (0, 0, 0)).2.2 i j) := by
    intro t
    induction t with
    | zero => exact ⟨0, 0, 0, le_refl _, by rw [hc]; rfl⟩
    | succ t ih =>
      obtain ⟨N, i, j, hN, hrun⟩ := ih
      have ht := g3 t
      rw [Function.iterate_succ_apply']
      generalize F^[t] (0, 0, 0) = p at hrun ht ⊢
      obtain ⟨a, b, d⟩ := p
      simp only at hrun ht ⊢
      by_cases hcase : d = 0 ∨ a < 3
      · obtain ⟨m, i', j', hm, hit⟩ := g2 a b d i j hcase ht
        exact ⟨N + m, i', j', by omega, by rw [run_add, hrun, hit]⟩
      · simp only [not_or, not_lt] at hcase
        obtain ⟨hd, ha⟩ := hcase
        obtain ⟨a', rfl⟩ : ∃ a', a = a' + 3 := ⟨a - 3, by omega⟩
        obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        obtain ⟨m, hm, hit⟩ := g1 a' b d' i j
        have hFv : F (a' + 3, b, d' + 1) = (a', b + 2, d') := by
          rw [hF]; simp
        refine ⟨N + m, i, j, by omega, ?_⟩
        rw [hFv, run_add, hrun, hit]
  intro n hn
  obtain ⟨N, i, j, hN, hrun⟩ := key n
  obtain ⟨k, rfl⟩ : ∃ k, N = n + k := ⟨N - n, by omega⟩
  rw [run_add, hn, iter_none] at hrun
  cases hrun

end OMA.R_bb6_integer_map_96_R1
