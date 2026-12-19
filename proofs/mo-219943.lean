import OMAStatements.S_mo_219943
import Mathlib

-- Problem: mo-219943
-- Upstream: https://mathoverflow.net/questions/219943
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux219943
open OMA.S_mo_219943

theorem ww_append (a b : List FibChar) : wordWeight (a ++ b) = wordWeight a + wordWeight b := by
  induction a with
  | nil => simp [wordWeight]
  | cons c cs ih => simp [wordWeight, ih]; ring

theorem ww_rep (k : ℕ) : wordWeight (List.replicate k FibChar.two) = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, wordWeight, ih, FibChar.val]; ring

theorem words_props (n : ℕ) :
    (wordsOfWeight n).length = Nat.fib (n + 1) ∧
      (∀ w ∈ wordsOfWeight n, wordWeight w = n) ∧ (wordsOfWeight n).Nodup := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [wordsOfWeight, wordWeight]
    | 1 => simp [wordsOfWeight, wordWeight, FibChar.val]
    | n + 2 =>
      obtain ⟨l1, w1, d1⟩ := ih (n + 1) (by omega)
      obtain ⟨l0, w0, d0⟩ := ih n (by omega)
      refine ⟨?_, ?_, ?_⟩
      · simp only [wordsOfWeight, List.length_append, List.length_map, l1, l0]
        rw [Nat.fib_add_two (n := n + 1)]; ring
      · intro w hw
        simp only [wordsOfWeight, List.mem_append, List.mem_map] at hw
        rcases hw with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
        · simp [wordWeight, w1 u hu, FibChar.val]; ring
        · simp [wordWeight, w0 u hu, FibChar.val]; ring
      · simp only [wordsOfWeight]
        refine List.Nodup.append (d1.map (fun a b h => List.cons_injective h))
          (d0.map (fun a b h => List.cons_injective h)) ?_
        rw [List.disjoint_left]
        intro w h1 h2
        obtain ⟨u, -, rfl⟩ := List.mem_map.1 h1
        obtain ⟨v, -, hv⟩ := List.mem_map.1 h2
        simp at hv

theorem cf_pos (w : List FibChar) (τ : ℝ) (hτ : 0 < τ) : 0 < cfMap w τ := by
  induction w with
  | nil => simpa [cfMap] using hτ
  | cons c cs ih =>
    simp only [cfMap]
    have : (0 : ℝ) < c.val := by cases c <;> simp [FibChar.val]
    positivity

end OMA.Aux219943

open OMA.Aux219943 OMA.S_mo_219943 in
theorem OMA.solution : type_of% @OMA.S_mo_219943.main := by
  refine ⟨?_, words_props, ?_, ?_⟩
  · rintro u v (⟨k, rest, rfl, rfl⟩ | ⟨k, rest, rfl, rfl⟩)
    · simp only [ww_append, wordWeight, FibChar.val]; ring
    · simp only [ww_append, wordWeight, FibChar.val]; ring
  · intro w τ hw hτ
    obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hw
    have h0 := cf_pos cs τ hτ
    have h1 : (1 : ℝ) ≤ c.val := by cases c <;> simp [FibChar.val]
    simp only [cfMap]
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    linarith
  · have s5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have s2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have s6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have p5 : 2 < Real.sqrt 5 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have p2 : 1 < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have p6 : 2 < Real.sqrt 6 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    refine ⟨?_, ?_, ?_⟩
    · simp only [cfMap, FibChar.val]
      push_cast
      rw [div_eq_iff (by nlinarith)]
      nlinarith
    · simp only [cfMap, FibChar.val]
      push_cast
      rw [div_eq_iff (by nlinarith)]
      nlinarith
    · simp only [cfMap, FibChar.val]
      push_cast
      set x := (2 * Real.sqrt 6 - 2) / 5 with hx
      have hx0 : 0 < x := by rw [hx]; nlinarith
      have e1 : (1 : ℝ) + x ≠ 0 := by positivity
      have e2 : (2 : ℝ) + 1 / (1 + x) ≠ 0 := by positivity
      have e3 : (1 : ℝ) + 1 / (2 + 1 / (1 + x)) ≠ 0 := by positivity
      have e4 : (1 : ℝ) + 1 / (1 + 1 / (2 + 1 / (1 + x))) ≠ 0 := by positivity
      have key : 5 * x ^ 2 + 4 * x - 4 = 0 := by rw [hx]; nlinarith
      field_simp
      nlinarith
