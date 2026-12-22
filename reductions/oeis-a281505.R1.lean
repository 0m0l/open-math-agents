import OMAStatements.S_oeis_a281505

/-!
Count distinct legs via two moments of a selected family of representations.
The first moment is measured against the predicted number of distinct legs.
The second is measured against the first, so that the diagonal costs nothing.
-/

namespace OMA.R_oeis_a281505_R1

open OMA.S_oeis_a281505 Filter Real Finset

/-- Finite support estimate for selected representations. -/
def H1 : Prop :=
  ∀ (p : ℕ → Prop) [DecidablePred p] (x : ℕ) (w : ℕ → ℝ) (A B : ℝ),
    0 < x → 0 < A → (∀ i ∈ range x, w i ≠ 0 → p i) →
    (x:ℝ) ≤ (∑ i ∈ range x, w i) * A →
    (∑ i ∈ range x, (w i)^2) ≤ (∑ i ∈ range x, w i) * B →
    (x:ℝ) ≤ (Nat.count p x:ℝ) * A * B

/-- Invert a counting estimate, allowing different losses on the two sides. -/
def H2 : Prop :=
  ∀ (p : ℕ → Prop) [DecidablePred p] (b D F : ℝ), 0 ≤ b → 0 ≤ D → 0 ≤ F →
  (∀ᶠ x : ℕ in atTop,
    (x:ℝ) ≤ (Nat.count p x:ℝ) * log x ^ b * log (log x) ^ D ∧
    (Nat.count p x:ℝ) * log x ^ b ≤ (x:ℝ) * log (log x) ^ F) →
  ∃ E : ℝ, ∀ᶠ n : ℕ in atTop,
    (n:ℝ) * log n ^ b / log (log n) ^ E ≤ (Nat.nth p (n-1):ℝ) ∧
    (Nat.nth p (n-1):ℝ) ≤ (n:ℝ) * log n ^ b * log (log n) ^ E

/-- Upper bound for distinct odd legs, as in Chow and Pomerance. -/
def H3 : Prop :=
  ∀ [DecidablePred P], ∃ F : ℝ, 0 ≤ F ∧ ∀ᶠ x : ℕ in atTop,
    (Nat.count P x:ℝ) * log x ^ c ≤ (x:ℝ) * log (log x) ^ F

/-- Select representations with few repeated values. In the sieve argument
one counts a prescribed number of distinct small prime divisors. -/
def H4 : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ x : ℕ in atTop, ∃ w : ℕ → ℝ,
    (∀ i ∈ range x, w i ≠ 0 → P i) ∧
    (x:ℝ) ≤ (∑ i ∈ range x, w i) * (log x ^ c * log (log x) ^ D) ∧
    (∑ i ∈ range x, (w i)^2) ≤ (∑ i ∈ range x, w i) * log (log x) ^ D

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a281505.main := by
  classical
  intro cs inv upper moments
  obtain ⟨D,d,lo⟩ := moments
  obtain ⟨F,f,hi⟩ := @upper (inferInstance : DecidablePred P)
  have hc : 0 ≤ c := by
    have pos : 0 < log 2 := log_pos (by norm_num)
    unfold c
    exact sub_nonneg.mpr ((div_le_iff₀ pos).mpr (by linarith [log_le_sub_one_of_pos pos]))
  apply inv P c (D+D) F hc (by positivity) f
  have t := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [lo,hi,t.eventually (eventually_gt_atTop 1),eventually_gt_atTop (0:ℕ)]
    with x h u l hx
  change 1 < log (x:ℝ) at l
  obtain ⟨w,hw,v,q⟩ := h
  have j := log_pos l
  have i : 0 < log (x:ℝ) := by linarith
  refine ⟨?_,u⟩
  rw [rpow_add j]
  have r := cs P x w (log x ^ c * log (log x) ^ D) (log (log x) ^ D) hx (by positivity) hw v q
  exact r.trans_eq (by ring)

end OMA.R_oeis_a281505_R1
