import OMAStatements.S_mo_191353
import Mathlib

/-!
The law is defined by recursion on the word: the empty word has weight 1, a one-letter
word weight 1/2, and b :: a :: w gets the weight of a :: w times 1 - p n or p n with
n the length of w. All properties follow by induction on the word. For the last point
take p n = 1/2 + (1/2)^(n+1).
-/

open Filter in
theorem OMA.solution : type_of% @OMA.S_mo_191353.main := by
  let law : (ℕ → ℝ) → List Bool → ℝ := fun p =>
    List.rec (1 : ℝ) (fun b t ih =>
      List.rec (1 / 2 : ℝ) (fun a w _ => ih * (if b = a then 1 - p w.length else p w.length)) t)
  have hc : ∀ p b a w, law p (b :: a :: w) =
      law p (a :: w) * (if b = a then 1 - p w.length else p w.length) := fun _ _ _ _ => rfl
  have h1 : ∀ p b, law p [b] = 1 / 2 := fun _ _ => rfl
  have h0 : ∀ p, law p [] = 1 := fun _ => rfl
  clear_value law
  refine ⟨law, fun p => ⟨h0 p, h1 p⟩, hc, ?_, ?_, ?_, ?_⟩
  · intro p w hp
    constructor
    · induction w with
      | nil => rw [h0]; norm_num
      | cons b t ih =>
        cases t with
        | nil => rw [h1]; norm_num
        | cons a w =>
          rw [hc]
          have := hp w.length
          split_ifs <;> nlinarith
    · cases w with
      | nil => rw [h1 p true, h1 p false, h0 p]; norm_num
      | cons a w =>
        rw [hc, hc]
        cases a <;> simp <;> ring
  · intro w
    induction w with
    | nil => rw [h0]; simp
    | cons b t ih =>
      cases t with
      | nil => rw [h1]; simp
      | cons a w =>
        rw [hc, List.isChain_cons_cons, ← ih]
        by_cases hb : b = a <;> simp [hb]
  · intro w
    induction w with
    | nil => rw [h0]; simp
    | cons b t ih =>
      cases t with
      | nil => rw [h1]; simp
      | cons a w =>
        rw [hc, ih]
        split_ifs <;> simp <;> ring
  · refine ⟨fun n => 1 / 2 + (1 / 2 : ℝ) ^ (n + 1), by norm_num, ?_, ?_, ?_⟩
    · intro n
      have h := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (Nat.le_add_left 1 n)
      have h' : (0 : ℝ) < (1 / 2) ^ (n + 1) := by positivity
      constructor <;> simp only [pow_one] at h <;> linarith
    · intro m n hmn
      have := pow_lt_pow_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
        (Nat.add_lt_add_right hmn 1)
      simp only
      linarith
    · have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).comp (tendsto_add_atTop_nat 1)
      have h2 := this.const_add (1 / 2 : ℝ)
      rw [add_zero] at h2
      exact h2
