import OMAReductions.R_oeis_a239273_R1

/-!
For an even square let the seam gain be the log count for its double minus four
copies of its own log count. A bounded gluing loss between seam gains gives a
Fekete limit once the gain is bounded by a perimeter term. Comparing the bulk
ratios along dyadic dilations then yields the required boundary limit.

The bound in H2 corresponds to encoding at most 64n collar cells by one of
eight mate directions at each cell. H1 concerns interactions between seams at
different board sizes. See OEIS A239273 and A239264 for exact finite counts.
-/
-- Credit: @para1lel

namespace OMA.R_oeis_a239273_R1_H2_R1

open Filter Topology OMA.S_oeis_a239273

/-- Combining sizes loses at most a fixed amount in the log gain. -/
def H1 : Prop :=
  let F := fun n : ℕ => Real.log (tilingCount (2*n) : ℝ) - 4 * Real.log (tilingCount n : ℝ)
  ∃ C : ℝ, 0 ≤ C ∧ ∀ m n : ℕ, F m + F n ≤ F (m+n) + C

/-- A uniform upper bound on the interface contribution of four quadrants. -/
def H2 : Prop := ∀ n : ℕ,
  Real.log (tilingCount (2*n) : ℝ) - 4 * Real.log (tilingCount n : ℝ) ≤
    (64 * Real.log 8) * n

/-- Bounds on the dyadic seam ratio give reversed bounds on the normalized remainder. -/
theorem dyadic_surface_bounds (L : ℕ → ℝ) (s a b : ℝ) (N : ℕ)
    (hbulk : Tendsto (fun m : ℕ => L m / (4 * (m : ℝ) ^ 2)) atTop (𝓝 s))
    (hseam : ∀ m : ℕ, N ≤ m →
      a ≤ (L (2 * m) - 4 * L m) / (2 * (m : ℝ)) ∧
        (L (2 * m) - 4 * L m) / (2 * (m : ℝ)) ≤ b)
    {n : ℕ} (hN : N ≤ n) (hn : 0 < n) :
    -b ≤ (L n - 4 * s * (n : ℝ) ^ 2) / (n : ℝ) ∧
      (L n - 4 * s * (n : ℝ) ^ 2) / (n : ℝ) ≤ -a := by
  let m (k : ℕ) : ℕ := 2 ^ k * n
  have hpow (k : ℕ) : 0 < (2 : ℕ) ^ k := pow_pos (by decide) k
  have hn_le (k : ℕ) : n ≤ m k := by
    simpa only [one_mul] using Nat.mul_le_mul_right n (show 1 ≤ 2 ^ k from hpow k)
  have hm_succ (k : ℕ) : m (k + 1) = 2 * m k := by
    simp only [m, pow_succ', Nat.mul_assoc]
  have hm_top : Tendsto m atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_) tendsto_id
    refine k.lt_two_pow_self.le.trans ?_
    simpa only [mul_one] using Nat.mul_le_mul_left (2 ^ k) (show 1 ≤ n from hn)
  -- The correction term changes the sign of the dyadic increment at seam ratio c.
  let u (c : ℝ) (k : ℕ) : ℝ := L (m k) / (4 * (m k : ℝ) ^ 2) + (c / 4) / (m k : ℝ)
  have hu (c : ℝ) : Tendsto (u c) atTop (𝓝 s) := by
    have hc := (tendsto_const_div_atTop_nhds_zero_nat (c / 4)).comp hm_top
    simpa only [u, Function.comp_apply, add_zero] using (hbulk.comp hm_top).add hc
  have hstep (c : ℝ) (k : ℕ) :
      u c (k + 1) - u c k =
        ((L (2 * m k) - 4 * L (m k)) / (2 * (m k : ℝ)) - c) / (8 * (m k : ℝ)) := by
    have hm_ne : (m k : ℝ) ≠ 0 := by exact_mod_cast (hn.trans_le (hn_le k)).ne'
    dsimp only [u]
    rw [hm_succ, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hm_ne]
    ring
  have ha_mono : Monotone (u a) := monotone_nat_of_le_succ fun k => by
    apply sub_nonneg.mp
    rw [hstep]
    exact div_nonneg (sub_nonneg.mpr (hseam (m k) (hN.trans (hn_le k))).1) (by positivity)
  have hb_anti : Antitone (u b) := antitone_nat_of_succ_le fun k => by
    apply sub_nonpos.mp
    rw [hstep]
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hseam (m k) (hN.trans (hn_le k))).2) (by positivity)
  have ha : u a 0 ≤ s := ge_of_tendsto' (hu a) fun k => ha_mono (Nat.zero_le k)
  have hb : s ≤ u b 0 := le_of_tendsto' (hu b) fun k => hb_anti (Nat.zero_le k)
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hzero (c : ℝ) :
      4 * (n : ℝ) * (u c 0 - s) = (L n - 4 * s * (n : ℝ) ^ 2) / (n : ℝ) + c := by
    simp only [u, m, pow_zero, one_mul]
    field_simp [hn_ne]
    ring
  have hnonneg : 0 ≤ 4 * (n : ℝ) := by positivity
  have ha' := mul_nonpos_of_nonneg_of_nonpos hnonneg (sub_nonpos.mpr ha)
  have hb' := mul_nonneg hnonneg (sub_nonneg.mpr hb)
  rw [hzero] at ha' hb'
  constructor <;> linarith

/-- Convergence of the bulk and dyadic seam ratios determines the normalized remainder. -/
theorem tendsto_surface_of_dyadic_seam (L : ℕ → ℝ) (s h : ℝ)
    (hbulk : Tendsto (fun n : ℕ => L n / (4 * (n : ℝ) ^ 2)) atTop (𝓝 s))
    (hseam : Tendsto (fun n : ℕ => (L (2 * n) - 4 * L n) / (2 * (n : ℝ)))
      atTop (𝓝 h)) :
    Tendsto (fun n : ℕ => (L n - 4 * s * (n : ℝ) ^ 2) / (n : ℝ)) atTop (𝓝 (-h)) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hseam (ε / 2) (by positivity)
  have hb : ∀ m : ℕ, N ≤ m →
      h - ε / 2 ≤ (L (2 * m) - 4 * L m) / (2 * (m : ℝ)) ∧
        (L (2 * m) - 4 * L m) / (2 * (m : ℝ)) ≤ h + ε / 2 := by
    intro m hm
    have hdist := hN m hm
    rw [Real.dist_eq, abs_lt] at hdist
    constructor <;> linarith [hdist.1, hdist.2]
  refine ⟨max N 1, fun n hn => ?_⟩
  obtain ⟨hlower, hupper⟩ := dyadic_surface_bounds L s (h - ε / 2) (h + ε / 2) N hbulk hb
    ((le_max_left N 1).trans hn) ((le_max_right N 1).trans hn)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem main : H1 → H2 → OMA.R_oeis_a239273_R1.H2 := by
  intro hjoin hcap s _ hbulk
  let L := fun n : ℕ => Real.log (tilingCount n : ℝ)
  let F := fun n : ℕ => L (2*n) - 4 * L n
  obtain ⟨C, hC, h⟩ := hjoin
  have hu : Subadditive (fun n : ℕ => C - F n) := by
    intro m n
    have hmn : F m + F n ≤ F (m+n) + C := h m n
    linarith
  have hb : BddBelow (Set.range (fun n : ℕ => (C - F n) / (n : ℝ))) := by
    refine ⟨-(64 * Real.log 8), ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hn : n = 0
    · simp [hn, Real.log_nonneg (show (1:ℝ) ≤ 8 by norm_num)]
    · apply (le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).2
      have hF : F n ≤ (64 * Real.log 8) * n := hcap n
      linarith
  have hseam : Tendsto (fun n : ℕ => F n / (2 * (n : ℝ))) atTop (𝓝 ((0-hu.lim)/2)) := by
    apply (((tendsto_const_div_atTop_nhds_zero_nat C).sub (hu.tendsto_lim hb)).div_const 2).congr
    intro n
    change (C / (n : ℝ) - (C - F n) / n) / 2 = F n / (2 * n)
    rw [mul_comm (2 : ℝ), ← div_div]
    ring
  exact ⟨_, tendsto_surface_of_dyadic_seam L s _ hbulk hseam⟩

end OMA.R_oeis_a239273_R1_H2_R1
