import FormalConjectures.ErdosProblems.«1191»

/-!
# Reduction of Erdős Problem 1191 (Part ii) via Dyadic Lifting and `B_2[2]` Purification

Proves unconditionally that a polylogarithmic square-root lower bound along dyadic scales `2^k`
lifts to all `x ≥ 2^K₀` with factor `1 / √2`, forces infinitude of the set, and gives a strictly
positive `ENNReal` `liminf`. Reduces `Erdos1191.erdos_1191.parts.ii` to constructing a `B_2[2]`
set with a dyadic lower bound and purifying it to a Sidon subset.
-/

namespace OMA.R_Erdos1191_erdos_1191_parts_ii_R6

open Filter Real
open scoped Topology

private lemma lower_bound_all_of_dyadic {A : Set ℕ} {c δ : ℝ} {K₀ : ℕ}
    (hc : 0 < c) (hδ : 0 < δ) (hK₀ : 1 ≤ K₀)
    (hdyad : ∀ k : ℕ, K₀ ≤ k →
      δ * ((2 ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤
        ((A ∩ Set.Icc 1 (2 ^ k)).ncard : ℝ) * (log (2 ^ k : ℕ)) ^ c) :
    ∀ x : ℕ, 2 ^ K₀ ≤ x →
      δ / √2 ≤ ((A ∩ Set.Icc 1 x).ncard : ℝ) / (x : ℝ) ^ (1 / 2 : ℝ) * (log x) ^ c := by
  intro x hx
  let k := Nat.log 2 x
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx
  have h2k_le : 2 ^ k ≤ x := Nat.pow_log_le_self 2 hx_pos.ne'
  have hx_lt : x < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) x
  have hk_ge : K₀ ≤ k := (Nat.le_log_iff_pow_le (by norm_num : 1 < 2) hx_pos.ne').mpr hx
  have h2k_ge2 : (2 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (le_trans hK₀ hk_ge)
    exact_mod_cast this
  have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by linarith
  have hx_posR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx_pos
  have h2k_leR : ((2 ^ k : ℕ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast h2k_le
  have hx_le2k1 : (x : ℝ) ≤ 2 * ((2 ^ k : ℕ) : ℝ) := by
    have : x ≤ 2 * 2 ^ k := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    exact_mod_cast this
  have hcard_le : ((A ∩ Set.Icc 1 (2 ^ k)).ncard : ℝ) ≤ ((A ∩ Set.Icc 1 x).ncard : ℝ) := by
    have hsub : A ∩ Set.Icc 1 (2 ^ k) ⊆ A ∩ Set.Icc 1 x :=
      Set.inter_subset_inter_right A (Set.Icc_subset_Icc_right h2k_le)
    have hfin : (A ∩ Set.Icc 1 x).Finite := (Set.finite_Icc 1 x).subset Set.inter_subset_right
    exact_mod_cast Set.ncard_le_ncard hsub hfin
  have hlog_pos : 0 < log ((2 ^ k : ℕ) : ℝ) := log_pos (by linarith)
  have hlog_le : log ((2 ^ k : ℕ) : ℝ) ≤ log (x : ℝ) := log_le_log h2k_pos h2k_leR
  have hlogc_le : (log ((2 ^ k : ℕ) : ℝ)) ^ c ≤ (log (x : ℝ)) ^ c :=
    rpow_le_rpow hlog_pos.le hlog_le hc.le
  have hxrpow_pos : 0 < (x : ℝ) ^ (1 / 2 : ℝ) := rpow_pos_of_pos hx_posR _
  have h2krpow_pos : 0 < ((2 ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ) := rpow_pos_of_pos h2k_pos _
  have hxrpow_le : (x : ℝ) ^ (1 / 2 : ℝ) ≤ √2 * ((2 ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
    calc (x : ℝ) ^ (1 / 2 : ℝ)
        ≤ (2 * ((2 ^ k : ℕ) : ℝ)) ^ (1 / 2 : ℝ) :=
          rpow_le_rpow hx_posR.le hx_le2k1 (by norm_num)
      _ = (2 : ℝ) ^ (1 / 2 : ℝ) * ((2 ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ) :=
          mul_rpow (by norm_num) h2k_pos.le
      _ = √2 * ((2 ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by rw [sqrt_eq_rpow]
  have hdy := hdyad k hk_ge
  have hnum : δ * ((2 ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤
      ((A ∩ Set.Icc 1 x).ncard : ℝ) * (log (x : ℝ)) ^ c := by
    calc δ * ((2 ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ)
        ≤ ((A ∩ Set.Icc 1 (2 ^ k)).ncard : ℝ) * (log ((2 ^ k : ℕ) : ℝ)) ^ c := hdy
      _ ≤ ((A ∩ Set.Icc 1 x).ncard : ℝ) * (log ((2 ^ k : ℕ) : ℝ)) ^ c :=
          mul_le_mul_of_nonneg_right hcard_le (rpow_nonneg hlog_pos.le _)
      _ ≤ ((A ∩ Set.Icc 1 x).ncard : ℝ) * (log (x : ℝ)) ^ c :=
          mul_le_mul_of_nonneg_left hlogc_le (Nat.cast_nonneg _)
  have hsqrt2_pos : (0 : ℝ) < √2 := sqrt_pos.mpr (by norm_num)
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hsqrt2_pos hxrpow_pos]
  calc δ * (x : ℝ) ^ (1 / 2 : ℝ)
      ≤ δ * (√2 * ((2 ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hxrpow_le hδ.le
    _ = √2 * (δ * ((2 ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ)) := by ring
    _ ≤ √2 * (((A ∩ Set.Icc 1 x).ncard : ℝ) * (log (x : ℝ)) ^ c) :=
        mul_le_mul_of_nonneg_left hnum hsqrt2_pos.le
    _ = ((A ∩ Set.Icc 1 x).ncard : ℝ) * (log (x : ℝ)) ^ c * √2 := by ring

private lemma infinite_of_log_lower_bound {A : Set ℕ} {c η : ℝ} {N₀ : ℕ}
    (_hc : 0 < c) (hη : 0 < η)
    (hbd : ∀ x : ℕ, N₀ ≤ x →
      η ≤ ((A ∩ Set.Icc 1 x).ncard : ℝ) / (x : ℝ) ^ (1 / 2 : ℝ) * (log x) ^ c) :
    A.Infinite := by
  intro hfin
  have hzero : Tendsto (fun x : ℕ => (A.ncard : ℝ) * ((log (x : ℝ)) ^ c / (x : ℝ) ^ (1 / 2 : ℝ)))
      atTop (𝓝 0) := by
    have hlo : Tendsto (fun t : ℝ => (log t) ^ c / t ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
      have h := isLittleO_log_rpow_rpow_atTop c (by norm_num : (0 : ℝ) < 1 / 2)
      exact h.tendsto_div_nhds_zero
    have hcomp := hlo.comp tendsto_natCast_atTop_atTop
    simpa [mul_zero, Function.comp_def] using tendsto_const_nhds.mul hcomp
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hzero.eventually (Iio_mem_nhds hη))
  let x := max (max N₀ N₁) 2
  have hx0 : N₀ ≤ x := le_trans (le_max_left _ _) (le_max_left _ _)
  have hx1 : N₁ ≤ x := le_trans (le_max_right _ _) (le_max_left _ _)
  have hx2 : 2 ≤ x := le_max_right _ _
  have h1 := hbd x hx0
  have h2 : (A.ncard : ℝ) * ((log (x : ℝ)) ^ c / (x : ℝ) ^ (1 / 2 : ℝ)) < η := hN₁ x hx1
  have hsub : ((A ∩ Set.Icc 1 x).ncard : ℝ) ≤ (A.ncard : ℝ) :=
    by exact_mod_cast Set.ncard_le_ncard Set.inter_subset_left hfin
  have hlog_nn : 0 ≤ (log (x : ℝ)) ^ c := rpow_nonneg (log_nonneg (by exact_mod_cast (by omega : 1 ≤ x))) _
  have hxpow_pos : 0 < (x : ℝ) ^ (1 / 2 : ℝ) := rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < x)) _
  have h3 : ((A ∩ Set.Icc 1 x).ncard : ℝ) / (x : ℝ) ^ (1 / 2 : ℝ) * (log (x : ℝ)) ^ c ≤
      (A.ncard : ℝ) * ((log (x : ℝ)) ^ c / (x : ℝ) ^ (1 / 2 : ℝ)) := by
    have hrew : ((A ∩ Set.Icc 1 x).ncard : ℝ) / (x : ℝ) ^ (1 / 2 : ℝ) * (log (x : ℝ)) ^ c =
        ((A ∩ Set.Icc 1 x).ncard : ℝ) * ((log (x : ℝ)) ^ c / (x : ℝ) ^ (1 / 2 : ℝ)) := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right hsub (div_nonneg hlog_nn hxpow_pos.le)
  linarith

/-- Existence of a `B_2[2]` set `S ⊆ ℕ` (pairwise sum multiplicity at most `2`) satisfying a
polylogarithmic square-root lower bound along dyadic scales `2 ^ k`. -/
def H1 : Prop :=
  ∃ S : Set ℕ,
    (∀ s : ℕ, {p : ℕ × ℕ | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≤ p.2 ∧ p.1 + p.2 = s}.ncard ≤ 2) ∧
    ∃ (c δ : ℝ) (K₀ : ℕ), 0 < c ∧ 0 < δ ∧ 1 ≤ K₀ ∧
      ∀ k : ℕ, K₀ ≤ k →
        δ * ((2 ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤
          ((S ∩ Set.Icc 1 (2 ^ k)).ncard : ℝ) * (log (2 ^ k : ℕ)) ^ c

/-- Sidon purification on dyadic scales: every `B_2[2]` set with a dyadic polylogarithmic
square-root lower bound contains an `IsSidon` subset `A ⊆ S` with a dyadic polylogarithmic
square-root lower bound. -/
def H2 : Prop :=
  ∀ S : Set ℕ,
    (∀ s : ℕ, {p : ℕ × ℕ | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≤ p.2 ∧ p.1 + p.2 = s}.ncard ≤ 2) →
    (∃ (c δ : ℝ) (K₀ : ℕ), 0 < c ∧ 0 < δ ∧ 1 ≤ K₀ ∧
      ∀ k : ℕ, K₀ ≤ k →
        δ * ((2 ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤
          ((S ∩ Set.Icc 1 (2 ^ k)).ncard : ℝ) * (log (2 ^ k : ℕ)) ^ c) →
    ∃ A : Set ℕ, A ⊆ S ∧ IsSidon A ∧
      ∃ (c δ : ℝ) (K₀ : ℕ), 0 < c ∧ 0 < δ ∧ 1 ≤ K₀ ∧
        ∀ k : ℕ, K₀ ≤ k →
          δ * ((2 ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤
            ((A ∩ Set.Icc 1 (2 ^ k)).ncard : ℝ) * (log (2 ^ k : ℕ)) ^ c

theorem main : H1 → H2 → type_of% @Erdos1191.erdos_1191.parts.ii := by
  intro hB2 hPurify
  obtain ⟨S, hS2, hSdyad⟩ := hB2
  obtain ⟨A, _, hSidon, c, δ, K₀, hc, hδ, hK₀, hAdy⟩ := hPurify S hS2 hSdyad
  have hall := lower_bound_all_of_dyadic hc hδ hK₀ hAdy
  have hη : 0 < δ / √2 := div_pos hδ (sqrt_pos.mpr (by norm_num))
  have hinf : A.Infinite := infinite_of_log_lower_bound hc hη hall
  refine ⟨A, hinf, hSidon, c, hc, ?_⟩
  have hpos : (0 : ENNReal) < ENNReal.ofReal (δ / √2) := ENNReal.ofReal_pos.mpr hη
  refine lt_of_lt_of_le hpos ?_
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_ge_atTop (2 ^ K₀)] with x hx
  exact ENNReal.ofReal_le_ofReal (hall x hx)

end OMA.R_Erdos1191_erdos_1191_parts_ii_R6
