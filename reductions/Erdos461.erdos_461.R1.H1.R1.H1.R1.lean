import OMAReductions.R_Erdos461_erdos_461_R1_H1_R1

/-!
# Reduction of step `Erdos461.erdos_461.R1.H1.R1.H1` by height, at `t^{3/2}`

The step `R1.H1.R1.H1` asks for the uniform linear bound `f(n,t) ≥ c·t` on the quadratic heights
`n ≤ t²`.  We split those heights at `n = t^{3/2}`:

* `H1`, low heights `n² ≤ t³`: PROVABLE elementarily.  `t!` divides the product of the `t`
  consecutive integers `n+1, …, n+t`, and every prime `p < t` keeps its full multiplicity in the
  `t`-smooth components, so `t ∣ t! ∣ t·∏_{j≤t} s_t(n+j)` and `∏_{j≤t} s_t(n+j) ≥ t!/t`.  A position
  whose `t`-smooth component is smaller than the number itself has `t`-rough part `≥ t`, so for `B`
  such positions `t^B ≤ t(n+t)^t/t!`; with `n² ≤ t³` this gives `n+t ≤ 2t^{3/2}`, whence
  `B log t ≤ ½t log t + t(1+log 2) + log t`, i.e. `B ≤ (7/8)t` for large `t`.  The remaining
  `t - B ≥ t/8` positions are `t`-smooth, and for those `s_t(n+j) = n+j` are pairwise distinct, so
  `f(n,t) ≥ t/8`.  (Formal proof: `proofs/Erdos461.erdos_461.R1.H1.R1.H1.R1.H1.lean`.)
* `H2`, high heights `t^3 < n^2` (still `n ≤ t^2`): the genuinely hard band. There `n + t` is of
  size `t^2` and the elementary argument above degenerates (it only yields `B ≤ t + o(t)`). The
  literature does NOT settle this band: Friedlander–Lagarias (J. Number Theory 25 (1987),
  Theorem 2.4) gives `≫ t` smooth integers in a window only under the height restriction
  `n + t ≤ t^{43/30}`, and in the range `x ≤ y^2` the available results are existence statements
  for a *single* suitable `y`, not a lower bound that holds in every window `(n, n+t]` with
  `n ≤ t^2`. Hence `H2` is a genuinely open piece of `R1.H1.R1.H1`, strictly weaker because `n` is
  restricted to `n > t^{3/2}` (whereas `R1.H1.R1.H1` asks for all `n ≤ t^2`).
-/

-- Reduction Erdos461.erdos_461.R1.H1.R1.H1.R1 of step Erdos461.erdos_461.R1.H1.R1.H1
-- Splits the quadratic-height uniform linear bound at `n = t^{3/2}` into the low band (provable
-- elementarily) and the high band (open; Friedlander–Lagarias / second-difference test).

namespace OMA.R_Erdos461_erdos_461_R1_H1_R1_H1_R1

open Filter Erdos461

/-- Low heights `n^2 ≤ t^3`: the linear bound, provable elementarily. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℕ in atTop, ∀ n : ℕ, n ^ 2 ≤ t ^ 3 → c * (t : ℝ) ≤ (f n t : ℝ)

/-- High heights `t^3 < n^2` (inside `n ≤ t^2`): the open band. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℕ in atTop, ∀ n : ℕ, t ^ 3 < n ^ 2 → n ≤ t ^ 2 →
    c * (t : ℝ) ≤ (f n t : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos461_erdos_461_R1_H1_R1.H1 := by
  rintro ⟨c₁, hc₁, ev₁⟩ ⟨c₂, hc₂, ev₂⟩
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
  filter_upwards [ev₁, ev₂] with t h₁ h₂ n hn
  rcases le_or_gt (n ^ 2) (t ^ 3) with h | h
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg t)).trans (h₁ n h)
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg t)).trans (h₂ n h hn)

end OMA.R_Erdos461_erdos_461_R1_H1_R1_H1_R1
