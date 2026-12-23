import OMAStatements.S_oeis_a300286

/-!
Credit: @kimihiro64
The 1-4-2 cycle absorbs every power of two, regardless of the prime parameter.
In particular the odd composite starts (16^m-1)/3, m >= 2, cycle for all parameters.
-/

namespace OMA.R_oeis_a300286_R1

open OMA.S_oeis_a300286 (step)

private theorem pow_down (p e : ℕ) : (step p)^[e] (2^e) = 1 := by
  induction e with
  | zero => rfl
  | succ e ih =>
    have h : step p (2^(e+1)) = 2^e := by
      rw [pow_succ, step, if_pos (by omega)]
      omega
    rw [Function.iterate_succ_apply, h]
    exact ih

private theorem one_cycle (p : ℕ) : (step p)^[3] 1 = 1 := by
  have h1 : step p 1 = 4 := by simp [step, show ¬ Nat.Prime 1 by decide]
  have h4 : step p 4 = 2 := by simp [step]
  have h2 : step p 2 = 1 := by simp [step]
  simpa only [Function.iterate_succ_apply, Function.iterate_zero_apply, h1, h4, h2]

/-- Hitting a power of two at any time forces a repeated term. -/
theorem repeats_of_hit (p x i e : ℕ) (h : (step p)^[i] x = 2^e) :
    ∃ a b : ℕ, a < b ∧ (step p)^[a] x = (step p)^[b] x := by
  have hh : (step p)^[e+i] x = 1 := by
    rw [Function.iterate_add_apply, h, pow_down]
  refine ⟨e+i, 3+(e+i), by omega, ?_⟩
  have hnext : (step p)^[3+(e+i)] x = 1 := by
    rw [Function.iterate_add_apply, hh, one_cycle]
  exact hh.trans hnext.symm

private def geom : ℕ → ℕ
  | 0 => 0
  | m+1 => 4*geom m+1

private theorem geom_id (m : ℕ) : 3*geom m+1 = 4^m := by
  induction m with
  | zero => decide
  | succ m ih => rw [geom, pow_succ]; omega

/-- A single infinite family of odd composite starts works for every parameter. -/
theorem composite_family (p m : ℕ) (hm : 2 ≤ m) :
    ∃ i j : ℕ, i < j ∧
      (step p)^[i] ((16^m-1)/3) = (step p)^[j] ((16^m-1)/3) := by
  let x := geom m * (4^m+1)
  have hge : 5 ≤ geom m := by
    obtain ⟨t, rfl⟩ : ∃ t : ℕ, m = t+2 := ⟨m-2, by omega⟩
    change 5 ≤ 4 * (4 * geom t + 1) + 1
    omega
  have hgom : geom m % 2 = 1 := by
    cases m with
    | zero => omega
    | succ m => rw [geom]; omega
  have hpom : 4^m % 2 = 0 := by
    cases m with
    | zero => omega
    | succ m => rw [pow_succ]; omega
  have hxodd : x % 2 = 1 := by
    have h : (4^m+1) % 2 = 1 := by omega
    dsimp [x]
    rw [Nat.mul_mod, hgom, h]
  have hxlt : geom m < x := by
    have h : 0 < geom m * 4^m := Nat.mul_pos (by omega) (by positivity)
    dsimp [x]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hxnp : ¬ x.Prime := by
    intro hx
    have hd : geom m ∣ x := ⟨4^m+1, rfl⟩
    rcases (Nat.dvd_prime hx).mp hd with he | he <;> omega
  have h16 : 3*x+1 = 16^m := by
    have hg := geom_id m
    have hg' := congrArg (fun t : ℕ => t * 4^m) hg
    change (3 * geom m + 1) * 4^m = 4^m * 4^m at hg'
    rw [Nat.add_mul, one_mul] at hg'
    have sq : (16 : ℕ)^m = 4^m*4^m := by rw [← mul_pow]; norm_num
    rw [sq]
    dsimp [x]
    nlinarith only [hg, hg']
  have hx : x = (16^m-1)/3 := by omega
  have hs : step p x = 16^m := by
    unfold step
    rw [if_neg (by omega), if_neg hxnp]
    exact h16
  rw [← hx]
  apply repeats_of_hit p x 1 (4*m)
  change step p x = 2^(4*m)
  rw [hs, pow_mul]
  norm_num

/-- Parameter two, for seeds not hitting a power of two in the first two steps. -/
def H1 : Prop := ∀ n : ℕ,
  (∀ i ≤ 2, ∀ e : ℕ, (step 2)^[i] (2*n+1) ≠ 2^e) →
  ∃ i j : ℕ, i < j ∧ (step 2)^[i] (2*n+1) = (step 2)^[j] (2*n+1)

/-- Odd prime parameters, with the same finite-entry test removed. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ n : ℕ,
  (∀ i ≤ 2, ∀ e : ℕ, (step p)^[i] (2*n+1) ≠ 2^e) →
  ∃ i j : ℕ, i < j ∧ (step p)^[i] (2*n+1) = (step p)^[j] (2*n+1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a300286.main := by
  classical
  intro h1 h2 p hp n
  by_cases h : ∃ i e : ℕ, i ≤ 2 ∧ (step p)^[i] (2*n+1) = 2^e
  · obtain ⟨i,e,_,hi⟩ := h
    exact repeats_of_hit p (2*n+1) i e hi
  · have hmiss : ∀ i ≤ 2, ∀ e : ℕ, (step p)^[i] (2*n+1) ≠ 2^e :=
      fun i hi e he => h ⟨i,e,hi,he⟩
    by_cases hp2 : p = 2
    · subst p
      exact h1 n hmiss
    · exact h2 p hp hp2 n hmiss

end OMA.R_oeis_a300286_R1
