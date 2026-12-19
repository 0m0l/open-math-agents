import OMAReductions.R_oeis_a258173_R1

/-!
# Proof of oeis-a258173.R1.H2

`a n = walk n 0 false` and the target is `a n = table (n-1) 0`.  Both `walk` and `table` are
defined by recursion; the bridge is the pair of closed forms (checked numerically first)

    walk u (h+1) true   = table u h
    walk u h false      = if u = 0 then 1 else Sum_{j <= h} table (u-1) j

proved by strong induction on `2*u + h`, which is exactly the `termination_by` measure of `walk`.
`F` and `G` below are the two closed forms, stated with an offset so that the `h = 0` case needs
no exception.

Credit: @dashu-code
-/

open OMA.S_oeis_a258173

/-- closed form of `walk u h false`. -/
def F (u h : ℕ) : ℕ := if u = 0 then 1 else ∑ j ∈ Finset.range (h + 1), table (u - 1) j

/-- closed form of `walk u h true`. -/
def G (u h : ℕ) : ℕ := if h = 0 then F u 0 else table u (h - 1)

lemma table_zero (k : ℕ) : table 0 k = k + 1 := by rw [table]

lemma key : ∀ m : ℕ, ∀ u h : ℕ, 2 * u + h ≤ m →
    (walk u h false = F u h) ∧ (walk u h true = G u h) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro u h hm
    rcases u with _ | u
    · rcases h with _ | h
      · refine ⟨?_, ?_⟩
        · rw [walk]; simp [F]
        · rw [walk]; simp [G, F]
      · obtain ⟨ihf, iht⟩ := ih (h) (by omega) 0 h (by omega)
        refine ⟨?_, ?_⟩
        · rw [walk]; simpa [F] using ihf
        · rw [walk]; simp [G, F, table_zero, ihf]
    · rcases h with _ | h
      · have h1 : walk u 1 true = G u 1 := (ih (2 * u + 1) (by omega) u 1 (by omega)).2
        have h2 : G u 1 = table u 0 := by simp [G]
        have h3 : F (u + 1) 0 = table u 0 := by simp [F, Finset.sum_range_one]
        refine ⟨?_, ?_⟩
        · rw [walk, h1, h2, h3]
        · rw [walk, h1, h2]
          simp [G, F, Finset.sum_range_one]
      · obtain ⟨ihf1, iht1⟩ := ih (2 * u + (h + 2)) (by omega) u (h + 2) (by omega)
        obtain ⟨ihf2, iht2⟩ := ih (2 * (u + 1) + h) (by omega) (u + 1) h (by omega)
        have e1 : G u (h + 2) = table u (h + 1) := by simp [G]
        have e2 : F (u + 1) h = ∑ j ∈ Finset.range (h + 1), table u j := by simp [F]
        have e3 : F (u + 1) (h + 1) = ∑ j ∈ Finset.range (h + 2), table u j := by simp [F]
        have e4 : G (u + 1) (h + 1) = table (u + 1) h := by simp [G]
        refine ⟨?_, ?_⟩
        · rw [walk, iht1, e1, ihf2, e2, e3]
          simp [Finset.sum_range_succ]
          ac_rfl
        · rw [walk, iht1, e1, ihf2, e2, e4]
          rw [table]
          simp

open OMA.S_oeis_a258173 in
theorem OMA.solution : OMA.R_oeis_a258173_R1.H2 := by
  intro n hn
  show walk n 0 false = table (n - 1) 0
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hstep : walk (k + 1) 0 false = walk k 1 true := by rw [walk]
  have hkey : walk k 1 true = G k 1 := (key (2 * k + 1) k 1 (by omega)).2
  have hG : G k 1 = table k 0 := by simp [G]
  have hsub : k + 1 - 1 = k := by omega
  rw [hstep, hkey, hG, hsub]
