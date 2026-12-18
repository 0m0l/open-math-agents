import OMAStatements.S_mo_193506
import Mathlib

/-!
Let `s` be the real sum of `a` over `S`. The product of exponentials is `exp (s / K)`, so the
condition reads `s / exp (s / K) ≥ K / e`. With `t = s / K` this says `t e ≥ exp t`, which by
`t < exp (t - 1)` for `t ≠ 1` forces `t = 1`, i.e. `s = K`. Conversely `s = K` gives equality.
-/

theorem OMA.solution : type_of% @OMA.S_mo_193506.main := by
  intro ι _ _ a K hK _
  have hKr : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hprod : ∀ S : Finset ι, S.prod (fun i => Real.exp ((a i : ℝ) / K)) =
      Real.exp ((S.sum (fun i => (a i : ℝ))) / K) := by
    intro S
    rw [Finset.sum_div, Real.exp_sum]
  constructor
  · rintro ⟨S, hS⟩
    refine ⟨S, ?_⟩
    have hs : S.sum (fun i => (a i : ℝ)) = K := by
      rw [← Nat.cast_sum, hS]
    rw [hprod, hs, div_self hKr.ne']
  · rintro ⟨S, hS⟩
    refine ⟨S, ?_⟩
    rw [hprod] at hS
    obtain ⟨s, hsdef⟩ : ∃ s, s = S.sum (fun i => (a i : ℝ)) := ⟨_, rfl⟩
    rw [← hsdef] at hS
    by_contra hne
    have hsK : s ≠ K := by
      intro h
      apply hne
      rw [hsdef, ← Nat.cast_sum] at h
      exact_mod_cast h
    have ht : s / K - 1 ≠ 0 := by
      intro h
      apply hsK
      have h1 : s / K = 1 := by linarith
      rwa [div_eq_one_iff_eq hKr.ne'] at h1
    have hlt := Real.add_one_lt_exp ht
    have he := Real.exp_pos 1
    have hE := Real.exp_pos (s / K)
    rw [Real.exp_sub, sub_add_cancel, lt_div_iff₀ he] at hlt
    rw [ge_iff_le, div_le_div_iff₀ he hE] at hS
    have hse : s * Real.exp 1 = s / K * Real.exp 1 * K := by
      linear_combination (-(s * Real.exp 1)) * mul_inv_cancel₀ hKr.ne'
    nlinarith [mul_lt_mul_of_pos_left hlt hKr]
