import OMAStatements.S_oeis_a065806

/-!
The swap can reach at most one position beyond the current index. When it
reaches that position it puts the two leading values in reverse order,
forcing the next difference to be minus one. This proves the first two
conjectures of A065806 and gives the converse to the second conjecture.
-/

namespace OMA.R_oeis_a065806_R1

open OMA.S_oeis_a065806 Filter Topology

private theorem in_range {b : ℤ → ℤ} {u x : ℤ} (inj : Function.Injective b)
    (fix : ∀ t, t < -1 ∨ u < t → b t = t) (hx : -1 ≤ x ∧ x ≤ u) :
    -1 ≤ b x ∧ b x ≤ u := by
  by_contra! h
  have ho : b x < -1 ∨ u < b x := by omega
  have e : b x = x := inj (fix (b x) ho)
  omega

private theorem difference_bounds {b : ℤ → ℤ} {u : ℤ} (hu : 0 ≤ u)
    (inj : Function.Injective b) (fix : ∀ x, x < -1 ∨ u < x → b x = x)
    (edge : b u = u ∨ b u = u - 1 ∧ b (u - 1) = u) :
    -1 ≤ b u - b (u-1) ∧ b u - b (u-1) ≤ u+1 := by
  have hb := in_range inj fix (x := u-1) (by omega)
  rcases edge with h | ⟨h, h'⟩ <;> omega

private theorem invariant (i : ℕ) : Function.Injective (state i) ∧
    (∀ x : ℤ, x < -1 ∨ (i : ℤ) < x → state i x = x) ∧
    (state i i = i ∨ state i i = (i : ℤ)-1 ∧ state i ((i : ℤ)-1) = i) := by
  induction i with
  | zero => exact ⟨Function.injective_id, fun _ _ => rfl, Or.inl rfl⟩
  | succ i ih =>
    obtain ⟨inj, fix, edge⟩ := ih
    let j := state i i - state i ((i : ℤ)-1)
    have hj : -1 ≤ j ∧ j ≤ (i : ℤ)+1 := difference_bounds (by positivity) inj fix edge
    have high : state i ((i : ℤ)+1) = (i : ℤ)+1 := fix _ (Or.inr (by omega))
    have next (x : ℤ) : state (i+1) x = state i (Equiv.swap (i : ℤ) j x) := rfl
    refine ⟨inj.comp (Equiv.swap (i : ℤ) j).injective, ?_, ?_⟩
    · intro x hx
      rw [next, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
      apply fix
      omega
    · push_cast
      by_cases he : j = (i : ℤ)+1
      · right
        have hi : state i i = i := by
          rcases edge with h | ⟨h,h'⟩
          · exact h
          · dsimp [j] at he
            omega
        rw [next, ← he, Equiv.swap_apply_right, he]
        have hs : (i : ℤ)+1-1 = i := by omega
        rw [hs, next, Equiv.swap_apply_left, he, high]
        exact ⟨hi,rfl⟩
      · left
        rw [next, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), high]

/-- The first conjecture, with the missing value one excluded as well. -/
theorem term_bounds {n : ℕ} (hn : 1 ≤ n) : -1 < a n ∧ a n < n+2 ∧ a n ≠ 1 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨inj,fix,edge⟩ := invariant i
  have h := difference_bounds (by positivity) inj fix edge
  have ne : state i i ≠ state i ((i : ℤ)-1) := fun he => (by omega : (i : ℤ) ≠ (i : ℤ)-1) (inj he)
  change -1 < state i i - state i ((i : ℤ)-1) + 1 ∧ _ ∧ _
  simp only [a, Nat.add_one_sub_one]
  omega

/-- An overshoot is immediately followed by zero, and accounts for every zero. -/
theorem maximal_iff_next_zero {n : ℕ} (hn : 1 ≤ n) : a n = n+1 ↔ a (n+1) = 0 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨inj,fix,edge⟩ := invariant i
  let j := state i i - state i ((i : ℤ)-1)
  have hj : -1 ≤ j ∧ j ≤ (i : ℤ)+1 := difference_bounds (by positivity) inj fix edge
  have high : state i ((i : ℤ)+1) = (i : ℤ)+1 := fix _ (Or.inr (by omega))
  have term : a (i+1) = j+1 := rfl
  have next : a (i+1+1) = state i (Equiv.swap (i : ℤ) j ((i : ℤ)+1)) - state i j + 1 := by
    simp only [a, Nat.add_one_sub_one, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    change state i (Equiv.swap (i : ℤ) j ((i : ℤ)+1)) - state i (Equiv.swap (i : ℤ) j i) + 1 = _
    rw [Equiv.swap_apply_left]
  rw [term,next]
  push_cast
  by_cases he : j = (i : ℤ)+1
  · have hi : state i i = i := by
      rcases edge with h | ⟨h,h'⟩
      · exact h
      · dsimp [j] at he
        omega
    rw [← he, Equiv.swap_apply_right, he, high, hi]
    omega
  · have hb := in_range inj fix (x := j) (by omega)
    rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), high]
    omega

/-- Every integer greater than one is attained. -/
def H1 : Prop := ∀ m : ℤ, 1 < m → ∃ n : ℕ, 1 ≤ n ∧ a n = m

/-- Every point of the unit interval is a subsequential limit. -/
def H2 : Prop := ∀ c : ℝ, c ∈ Set.Icc 0 1 → ∃ i : ℕ → ℕ,
  StrictMono i ∧ (∀ j, 1 ≤ i j) ∧
  Tendsto (fun j => ((a (i j) : ℝ) + 1) / ((i j : ℝ) + 3)) atTop (𝓝 c)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a065806.main := by
  intro cover dense
  exact ⟨fun _ hn => ⟨(term_bounds hn).1, (term_bounds hn).2.1⟩,
    fun _ hn => (maximal_iff_next_zero hn).mp, cover, dense⟩

end OMA.R_oeis_a065806_R1
