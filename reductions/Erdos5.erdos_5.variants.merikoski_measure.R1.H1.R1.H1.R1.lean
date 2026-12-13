import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R1

open Filter Real Erdos5
open scoped Topology

private lemma rise (c : ℕ → Fin 4) (a b : ℕ) (hab : a ≤ b) (h : c a < c b) :
    ∃ k ≥ a, k < b ∧ c k < c (k+1) := by
  induction b, hab using Nat.le_induction with
  | base => exact (lt_irrefl _ h).elim
  | succ b hb ih =>
    by_cases hc : c b < c (b+1)
    · exact ⟨b, hb, Nat.lt_succ_self _, hc⟩
    obtain ⟨k, hk, hkb, hr⟩ := ih (lt_of_lt_of_le h (le_of_not_gt hc))
    exact ⟨k, hk, by omega, hr⟩

/-- Sieve input. In a dyadic index range, find a run of primes covered by
four windows of radius ε log N, visiting at least two different labels.
The labels need not be ordered and the windows may overlap. -/
def H1 : Prop :=
  ∀ β : Fin 4 → ℚ, StrictMono β → ∀ ε : ℝ, 0 < ε →
    ∀ M : ℕ, ∃ N ≥ M, ∃ (x : ℝ) (a b : ℕ) (c : ℕ → Fin 4),
      N ≤ a ∧ a < b ∧ b ≤ 2 * N ∧ c a < c b ∧
      ∀ k : ℕ, a ≤ k → k ≤ b → |(((Nat.nth Nat.Prime k : ℝ) - x) / log N) - β (c k)| < ε

/-- Uniform change of scale for bounded increments. This follows by
factoring out the increment and bounding log k - log N by log 2. -/
def H2 : Prop :=
  ∀ B ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    ∀ (x : ℝ) (k : ℕ), N ≤ k → k ≤ 2 * N →
      (((Nat.nth Nat.Prime (k+1) : ℝ) - x) / log N) - (((Nat.nth Nat.Prime k : ℝ) - x) / log N) ≤ B →
      |normalizedGap k - ((((Nat.nth Nat.Prime (k+1) : ℝ) - x) / log N) - (((Nat.nth Nat.Prime k : ℝ) - x) / log N))| < ε

/-- Strictly increasing rational tuples approximate even tuples with ties.
One can choose coordinate i in the interval between offsets iε/4 and (i+1)ε/4. -/
def H3 : Prop :=
  ∀ β : Fin 4 → ℝ, Monotone β → ∀ ε : ℝ, 0 < ε →
    ∃ q : Fin 4 → ℚ, StrictMono q ∧ ∀ i : Fin 4, |(q i : ℝ) - β i| < ε

theorem main : H1 → H2 → H3 → OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1.H1 := by
  intro hs ht hdense β hβ
  have approx : ∀ᶠ m : ℕ in atTop, ∃ i j : Fin 4, i < j ∧
      ∃ k ≥ m, |normalizedGap k - (β j - β i)| < 1 / ((m : ℝ) + 1) := by
    refine Eventually.of_forall fun m => ?_
    let δ : ℝ := (1 / ((m : ℝ) + 1)) / 3
    have hd : 0 < δ := by unfold δ; positivity
    have hd' : δ ≤ 1 := by
      have : 1 / ((m : ℝ) + 1) ≤ 1 := by
        rw [div_le_iff₀ (by positivity : 0 < (m : ℝ) + 1)]
        linarith [Nat.cast_nonneg (α := ℝ) m]
      unfold δ
      linarith
    obtain ⟨M,hM⟩ := eventually_atTop.1 (ht (β 3 - β 0 + 2) δ hd)
    obtain ⟨q,hq,hclose⟩ := hdense β hβ (δ/2) (by positivity)
    obtain ⟨N,hN,x,a,b,c,ha,hab,hb,hc,hw⟩ := hs q hq (δ/2) (by positivity) (max M m)
    obtain ⟨k,hk,hkb,hr⟩ := rise c a b hab.le hc
    have u₁ := abs_lt.mp (hw k hk hkb.le)
    have v₁ := abs_lt.mp (hw (k+1) (by omega) hkb)
    have u₂ := abs_lt.mp (hclose (c k))
    have v₂ := abs_lt.mp (hclose (c (k+1)))
    have bound : (((Nat.nth Nat.Prime (k+1) : ℝ) - x) / log N) - (((Nat.nth Nat.Prime k : ℝ) - x) / log N) ≤ β 3 - β 0 + 2 := by
      linarith [hβ (show c (k+1) ≤ 3 by omega), hβ (show 0 ≤ c k by omega)]
    have w := abs_lt.mp (hM N (by omega) x k (by omega) (by omega) bound)
    refine ⟨c k, c (k+1), hr, k, by omega, ?_⟩
    rw [show 1 / ((m : ℝ) + 1) = 3 * δ by unfold δ; ring]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  obtain ⟨i, hi⟩ := frequently_exists.mp approx.frequently
  obtain ⟨j, hj⟩ := frequently_exists.mp hi
  obtain ⟨_, hij, _⟩ := hj.exists
  refine ⟨i, j, hij, ?_⟩
  change MapClusterPt (β j - β i) atTop normalizedGap
  apply Metric.nhds_basis_ball.mapClusterPt_iff_frequently.mpr
  intro ε he
  rw [frequently_atTop]
  intro L
  obtain ⟨r, hr⟩ := exists_nat_one_div_lt he
  obtain ⟨m, hm, _, k, hk, hgap⟩ := frequently_atTop.mp hj (max L r)
  refine ⟨k, by omega, ?_⟩
  rw [Metric.mem_ball, Real.dist_eq]
  exact hgap.trans_le (le_trans (one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (Nat.cast_le.mpr (show r ≤ m by omega)) _)) hr.le)

end OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R1
