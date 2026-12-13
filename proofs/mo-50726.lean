import OMAStatements.S_mo_50726
import Mathlib

/-! The cocycle `u = (-δ₁/2, 0)`, `v = (δ₋₁/2, 0)`, `c = (0, δ₋₁)` is a counterexample. Any
`c'` as in the conclusion equals `c - b + a` with `a ∈ U`, `b ∈ V`, so its second component has
coefficient `1` at `-1`; but `D c' = 0` forces `c'.2 (2m+1) = (4m+1)/(4m+3) · c'.2 (2m-1)`, so all
odd coefficients from `-1` on are nonzero, contradicting finite support. -/

open OMA.S_mo_50726 in
theorem OMA.solution : type_of% @OMA.S_mo_50726.main := by
  intro K _ _ _ h
  let c : L K := (0, Finsupp.single (-1) 1)
  let u : L K := (Finsupp.single 1 (-1 / 2), 0)
  let v : L K := (Finsupp.single (-1) (1 / 2), 0)
  have hcyc : Cyc u v c := by
    refine ⟨fun n hn => ?_, ⟨fun n hn => ?_, fun n hn => ?_⟩, fun n => ?_⟩
    · simp only [u, Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply]
      refine ⟨?_, trivial⟩
      rw [if_neg (by omega)]
    · simp only [v, Finsupp.single_apply]
      rw [if_neg (by omega)]
    · simp [v]
    · simp only [D, c, u, v, Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply, sub_zero,
        mul_zero, Prod.mk.injEq]
      refine ⟨?_, trivial⟩
      by_cases h1 : n = 1
      · subst h1; norm_num
      · by_cases h2 : n = -1
        · subst h2; norm_num
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          ring
  obtain ⟨u', v', c', a, b, -, hD', ha, hb, -, -, hc⟩ := h u v c hcyc
  have hc2 : c'.2 (-1) = 1 := by
    have e := congrArg (fun x : L K => x.2 (-1)) hc
    simp only [Prod.snd_sub, Finsupp.sub_apply] at e
    have hb2 : b.2 (-1) = 0 := hb.2 (-1) (by norm_num)
    have ha2 : a.2 (-1) = 0 := (ha (-1) (by norm_num)).2
    rw [hb2, ha2] at e
    simp [c] at e
    linear_combination -e
  have key : ∀ m : ℕ, c'.2 (2 * (m : ℤ) - 1) ≠ 0 := by
    intro m
    induction m with
    | zero => simp [hc2]
    | succ m ih =>
      have e := congrArg Prod.fst (hD' (2 * (m : ℤ) + 1))
      simp only [D, Prod.fst_zero] at e
      have i1 : 2 * (m : ℤ) + 1 - 2 = 2 * (m : ℤ) - 1 := by ring
      have i2 : 2 * ((m + 1 : ℕ) : ℤ) - 1 = 2 * (m : ℤ) + 1 := by push_cast; ring
      rw [i1] at e
      rw [i2]
      intro hz
      rw [hz, mul_zero, sub_zero] at e
      have hne : ((((2 * (m : ℤ) + 1 : ℤ)) : K) - 2 + 3 / 2) ≠ 0 := by
        have : ((((2 * (m : ℤ) + 1 : ℤ)) : K) - 2 + 3 / 2) = ((4 * m + 1 : ℕ) : K) / 2 := by
          push_cast; ring
        rw [this]
        exact div_ne_zero (Nat.cast_ne_zero.2 (by omega)) two_ne_zero
      exact ih ((mul_eq_zero.1 e).resolve_left hne)
  have hinf : (↑c'.2.support : Set ℤ).Infinite := by
    apply Set.infinite_of_injective_forall_mem (f := fun m : ℕ => 2 * (m : ℤ) - 1)
    · intro x y hxy; simp only at hxy; omega
    · intro m; simpa using key m
  exact hinf c'.2.support.finite_toSet
