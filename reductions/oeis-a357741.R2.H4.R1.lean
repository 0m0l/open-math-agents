import OMAReductions.R_oeis_a357741_R2

/-!
The lower checkpoint range is where the quotient crosses seven. Separate the
sensitive upper rank bound there from the easier lower rank bound. From `10^12`
onward, both inequalities hold even for the larger hop `x + x / 128`.
-/

namespace OMA.R_oeis_a357741_R2_H4_R1

open OMA.S_oeis_a357741

/-- Upper rank bound at the smaller checkpoints, using their original hop. -/
def H1 : Prop :=
  let hop := fun x : ℕ => x + max 1 (min x (x-44690979000) / 128)
  ∀ i : ℕ, let x := hop^[i] 44714948774
    x < 10^12 → 7 * semiprimeIndex (min (10^17) (hop x)) < x

/-- Lower rank bound in the same range, even using the larger hop. -/
def H2 : Prop := ∀ x : ℕ, 44714948774 ≤ x → x < 10^12 →
  min (10^17) (x+x/128) < 11 * semiprimeIndex x

/-- Both bounds in the upper range, without restricting to the original orbit. -/
def H3 : Prop := ∀ x : ℕ, 10^12 ≤ x → x < 10^17 →
  7 * semiprimeIndex (min (10^17) (x+x/128)) < x ∧
  min (10^17) (x+x/128) < 11 * semiprimeIndex x

private theorem mono_rank : Monotone semiprimeIndex := by
  intro a b hab
  exact Set.ncard_le_ncard (by
    rintro n ⟨hn,hp⟩
    exact ⟨hn.trans hab,hp⟩ : {n : ℕ | n ≤ a ∧ IsSemiprime n} ⊆ {n : ℕ | n ≤ b ∧ IsSemiprime n})
    (Set.finite_le_nat b |>.subset fun _ h => h.1)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a357741_R2.H4 := by
  intro h₁ h₂ h₃
  let hop := fun x : ℕ => x + max 1 (min x (x-44690979000) / 128)
  have hg (i : ℕ) : 44714948774 ≤ hop^[i] 44714948774 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (Nat.le_add_right _ _)
  change ∀ i, let x := hop^[i] 44714948774; let y := min (10^17) (hop x)
    x < 10^17 → 7 * semiprimeIndex y < x ∧ y < 11 * semiprimeIndex x
  intro i x y hmax
  have hx : 44714948774 ≤ x := hg i
  have hy : y ≤ min (10^17) (x+x/128) := by
    apply min_le_min_left
    change x + max 1 (min x (x-44690979000)/128) ≤ x+x/128
    apply Nat.add_le_add_left (max_le (by omega) (Nat.div_le_div_right (min_le_left ..)))
  by_cases hs : x < 10^12
  · exact ⟨h₁ i hs, hy.trans_lt (h₂ x hx hs)⟩
  · obtain ⟨hh₁,hh₂⟩ := h₃ x (by omega) hmax
    exact ⟨(Nat.mul_le_mul_left 7 (mono_rank hy)).trans_lt hh₁, hy.trans_lt hh₂⟩

end OMA.R_oeis_a357741_R2_H4_R1
