import OMAReductions.R_arxiv_2002_00062_R1
import Mathlib

-- Problem: stars with at most 2^n leaves embed isometrically into (R^n, d_inf), and trees
-- embedding isometrically into (R^n, d_inf) have at most 2^n leaves (arXiv 2002.00062).
-- Upstream: statements/arxiv-2002.00062.lean (declaration OMA.S_arxiv_2002_00062.main)
-- Credit: @marcusbuffett
-- Proof: put leaf i at r i times a sign vector, distinct sign vectors for distinct leaves
-- (finFunctionFinEquiv). For a tree, a leaf a with neighbour b satisfies
-- dist a x = dist b x + 1 for x ≠ a, so distinct leaves have dist a a' = dist b b' + 2. Leaves
-- with the same sign pattern of f a - f b would give the sup-norm bound
-- dist (f a) (f a') ≤ 1 + dist (f b) (f b'), so the sign pattern map is injective on leaves.

open OMA.S_arxiv_2002_00062 in
theorem OMA.solution : OMA.R_arxiv_2002_00062_R1.H1 := by
  intro n k hn hk r hr
  let e : Fin k → (Fin n → Fin 2) := fun i => finFunctionFinEquiv.symm (Fin.castLE hk i)
  have he : Function.Injective e := fun i j h => by
    have := finFunctionFinEquiv.symm.injective h
    exact Fin.castLE_injective hk this
  let s : Fin k → Fin n → ℝ := fun i c => if e i c = 0 then 1 else -1
  have hs : ∀ i c, |s i c| = 1 := by intro i c; simp only [s]; split_ifs <;> simp
  have hdiff : ∀ i j, i ≠ j → ∃ c, s i c = - s j c := by
    intro i j hij
    have : e i ≠ e j := fun h => hij (he h)
    obtain ⟨c, hc⟩ := Function.ne_iff.mp this
    refine ⟨c, ?_⟩
    simp only [s]
    have h2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    rcases h2 (e i c) with h | h <;> rcases h2 (e j c) with h' | h' <;> simp_all
  let f : Option (Fin k) → (Fin n → ℝ) := fun p => match p with
    | none => 0
    | some i => fun c => r i * s i c
  have c0 : Fin n := ⟨0, by omega⟩
  have hcen : ∀ i, dist (f none) (f (some i)) = r i := by
    intro i
    apply le_antisymm
    · refine (dist_pi_le_iff (hr i).le).mpr fun c => ?_
      simp only [f, Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg, abs_mul, hs, mul_one,
        abs_of_pos (hr i), le_refl]
    · have := dist_le_pi_dist (f none) (f (some i)) c0
      simpa [f, Real.dist_eq, abs_mul, hs, abs_of_pos (hr i)] using this
  refine ⟨f, ?_⟩
  rintro (_ | i) (_ | j)
  · simp [starDist]
  · exact hcen j
  · rw [dist_comm]; exact hcen i
  · by_cases hij : i = j
    · subst hij; simp [starDist]
    · simp only [starDist, if_neg hij]
      apply le_antisymm
      · refine (dist_pi_le_iff (by linarith [hr i, hr j])).mpr fun c => ?_
        simp only [f, Real.dist_eq]
        calc |r i * s i c - r j * s j c| ≤ |r i * s i c| + |r j * s j c| := abs_sub _ _
          _ = r i + r j := by rw [abs_mul, abs_mul, hs, hs, abs_of_pos (hr i), abs_of_pos (hr j)]; ring
      · obtain ⟨c, hc⟩ := hdiff i j hij
        have := dist_le_pi_dist (f (some i)) (f (some j)) c
        simp only [f, Real.dist_eq, hc] at this
        have e2 : r i * -s j c - r j * s j c = -((r i + r j) * s j c) := by ring
        rw [e2, abs_neg, abs_mul, hs, abs_of_pos (by linarith [hr i, hr j]), mul_one] at this
        exact this

