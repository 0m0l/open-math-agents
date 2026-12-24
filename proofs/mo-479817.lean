import OMAStatements.S_mo_479817

open OMA.S_mo_479817 NumberField
open scoped NumberField

theorem OMA.solution : type_of% @OMA.S_mo_479817.main := by
  have step (k : ℕ) : repeatedSquare (k+1) = repeatedSquare k ^ 2 := by
    simp only [repeatedSquare, pow_succ 2 k, pow_mul]
  refine ⟨?_, ?_, ?_⟩
  · intro n h x
    constructor
    · intro he
      let D (i : Fin n) := (x i.succ - h - (x i.castSucc - h)^2)^2
      have ds : 0 ≤ ∑ i, D i := Finset.sum_nonneg fun _ _ => sq_nonneg _
      change (x 0 - h - 2)^2 + (h - (x (Fin.last n) - h))^2 + ∑ i, D i = 0 at he
      have hz : (x 0 - h - 2)^2 = 0 := by nlinarith [sq_nonneg (h - (x (Fin.last n) - h))]
      have hl : (h - (x (Fin.last n) - h))^2 = 0 := by nlinarith [sq_nonneg (x 0 - h - 2)]
      have ds0 : ∑ i, D i = 0 := by linarith
      have di (i : Fin n) : D i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp ds0 i (Finset.mem_univ _)
      have values (i : Fin (n+1)) : x i - h = repeatedSquare i.val := by
        induction i using Fin.induction with
        | zero => norm_num [repeatedSquare] at * <;> nlinarith
        | succ i ih =>
          have eq := di i
          change (x i.succ - h - (x i.castSucc - h)^2)^2 = 0 at eq
          change x i.succ - h = repeatedSquare (i.val+1)
          change x i.castSucc - h = repeatedSquare i.val at ih
          rw [step, ← ih]
          nlinarith
      refine ⟨?_, fun i => by linarith [values i]⟩
      have last := values (Fin.last n)
      change x (Fin.last n) - h = repeatedSquare n at last
      nlinarith
    · rintro ⟨hh, hx⟩
      simp [quartic, hx, hh, step, show repeatedSquare 0 = 2 by decide]
  · intro n hn
    have hh : (2:ℕ)^9 ≤ 2^n := Nat.pow_le_pow_right (by decide) hn
    calc
      (10:ℤ)^100 ≤ ((2:ℤ)^4)^100 := by gcongr <;> norm_num
      _ = (2:ℤ)^(4*100) := (pow_mul _ _ _).symm
      _ ≤ (2:ℤ)^(2^n : ℕ) := pow_le_pow_right₀ (by norm_num) ((by decide : 4*100 ≤ (2:ℕ)^9).trans hh)
  · intro K _ _ d b x
    dsimp only
    rw [← NumberField.isUnit_iff_norm]
    constructor
    · rintro ⟨u, hu⟩
      obtain ⟨t, ht, uniq⟩ := Units.exist_unique_eq_mul_prod K u
      refine ⟨t, hu ▸ congrArg Units.val ht, ?_⟩
      intro t' ht'
      exact uniq t' (Units.ext (hu.trans ht'))
    · rintro ⟨t, h, _⟩
      exact ⟨_, h.symm⟩
