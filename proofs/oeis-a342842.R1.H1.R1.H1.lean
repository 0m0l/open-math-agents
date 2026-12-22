import OMAReductions.R_oeis_a342842_R1_H1_R1

/-!
Starting at each of the 5000 rows tabulated in OEIS A340407, follow the
reverse map until a multiple of three is reached. The bounded check uses
the original map and stops after its first successful divisibility test.
-/

namespace ReverseRowTabulation

open OMA.S_oeis_a342842

private def hitsBy : ℕ → ℕ → Bool
  | 0, n => decide (n%3 = 0)
  | k+1, n => if n%3=0 then true else hitsBy k (step n)

private theorem hit_spec (k n : ℕ) (h : hitsBy k n) :
    ∃ j ≤ k, 3 ∣ step^[j] n := by
  induction k generalizing n with
  | zero =>
    have hz : n%3 = 0 := by simpa [hitsBy] using h
    exact ⟨0, le_rfl, Nat.dvd_of_mod_eq_zero hz⟩
  | succ k ih =>
    by_cases hz : n%3=0
    · exact ⟨0, Nat.zero_le _, Nat.dvd_of_mod_eq_zero hz⟩
    · obtain ⟨j,hj,hd⟩ := ih (step n) (by simpa [hitsBy,hz] using h)
      exact ⟨j+1,by omega,by rwa [Function.iterate_succ_apply]⟩

private def page (b : ℕ) : Bool :=
  (List.range 125).all (fun i => hitsBy 38 (6*(125*b+i+1)-2))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pages (b : ℕ) (hb : b < 40) : page b = true := by
  interval_cases b <;> decide +kernel

theorem rows : OMA.R_oeis_a342842_R1_H1_R1.H1 := by
  intro t
  have ht := t.isLt
  have all := List.all_eq_true.mp (show
    (List.range 125).all (fun i => hitsBy 38 (6*(125*(t.val/125)+i+1)-2)) = true from
    pages _ (by omega))
  have hi := all (t.val%125) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have he : 125*(t.val/125)+t.val%125 = t.val := by omega
  rw [he] at hi
  obtain ⟨j,hj,hd⟩ := hit_spec _ _ hi
  exact ⟨⟨j,by omega⟩, hd⟩

/-- Row 3326 attains the uniform bound of 38 steps. -/
theorem sharp : (∀ j : Fin 38, ¬3 ∣ iterateAt (3326,j.val)) ∧
    3 ∣ iterateAt (3326,38) := by decide +kernel

end ReverseRowTabulation

theorem OMA.solution : OMA.R_oeis_a342842_R1_H1_R1.H1 := ReverseRowTabulation.rows
