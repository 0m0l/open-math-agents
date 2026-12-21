import OMAStatements.S_mo_330578
import Mathlib

theorem K330578 (K : Set (ℝ × ℝ)) (hK : IsCompact K)
    (hinv : ∀ t : ℝ, 0 ≤ t → OMA.S_mo_330578.orbit t '' K = K) : K ⊆ OMA.S_mo_330578.M := by
  intro k hk
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hK.isBounded
  have hR0 : 0 ≤ R := le_trans (norm_nonneg _) (hR k hk)
  have bound : ∀ t : ℝ, 0 ≤ t → |k.2| ≤ Real.exp (-t) * (R + 2 * R ^ 2) := by
    intro t ht
    have hk' : k ∈ OMA.S_mo_330578.orbit t '' K := by rw [hinv t ht]; exact hk
    obtain ⟨q, hq, rfl⟩ := hk'
    have h1 : |q.1| ≤ R := le_trans (by simpa using norm_fst_le q) (hR q hq)
    have h2 : |q.2| ≤ R := le_trans (by simpa using norm_snd_le q) (hR q hq)
    have he : 0 < Real.exp (-t) := Real.exp_pos _
    have he1 : Real.exp (-t) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
    simp only [OMA.S_mo_330578.orbit]
    have hq1 : q.1 ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hq2 : |q.2 - q.1 ^ 2| ≤ R + R ^ 2 := by
      calc |q.2 - q.1 ^ 2| ≤ |q.2| + |q.1 ^ 2| := abs_sub _ _
        _ ≤ R + R ^ 2 := by rw [abs_of_nonneg (sq_nonneg q.1)]; linarith
    calc |Real.exp (-t) * (q.2 - q.1 ^ 2) + (Real.exp (-t) * q.1) ^ 2|
        ≤ |Real.exp (-t) * (q.2 - q.1 ^ 2)| + |(Real.exp (-t) * q.1) ^ 2| := abs_add_le _ _
      _ = Real.exp (-t) * |q.2 - q.1 ^ 2| + Real.exp (-t) * (Real.exp (-t) * q.1 ^ 2) := by
          rw [abs_mul, abs_of_pos he, abs_of_nonneg (sq_nonneg (Real.exp (-t) * q.1))]; ring
      _ ≤ Real.exp (-t) * (R + R ^ 2) + Real.exp (-t) * (1 * R ^ 2) := by
          gcongr
      _ = Real.exp (-t) * (R + 2 * R ^ 2) := by ring
  have hlim : Filter.Tendsto (fun t => Real.exp (-t) * (R + 2 * R ^ 2)) Filter.atTop (nhds 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (R + 2 * R ^ 2)
  have := ge_of_tendsto hlim (Filter.eventually_atTop.2 ⟨0, fun t ht => bound t ht⟩)
  show k.2 = 0
  exact abs_nonpos_iff.1 this

theorem OMA.solution : type_of% @OMA.S_mo_330578.main := by
  refine ⟨fun p => ?_, fun p t => ?_, fun p => ?_, rfl, fun p hp => ?_, K330578, ?_⟩
  · ext <;> simp [OMA.S_mo_330578.orbit]
  · have he : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have h1 := he.mul_const p.1
    have h2 := (he.mul_const (p.2 - p.1 ^ 2)).add ((he.mul_const p.1).pow 2)
    refine (h1.prodMk h2).congr_deriv ?_
    simp only [OMA.S_mo_330578.field, OMA.S_mo_330578.orbit, Prod.mk.injEq]
    constructor <;> push_cast <;> ring
  · have he := Real.tendsto_exp_neg_atTop_nhds_zero
    have h1 := he.mul_const p.1
    have h2 := (he.mul_const (p.2 - p.1 ^ 2)).add ((he.mul_const p.1).pow 2)
    simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h1 h2
    exact h1.prodMk_nhds h2
  · simp only [OMA.S_mo_330578.field, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at hp
    show p.2 = 0
    nlinarith [hp.1, hp.2]
  · rintro ⟨decode, init, evolve, hd, he⟩
    have := he (1, 0) (by show (0:ℝ) = 0; rfl) 1 zero_le_one
    have h2 := hd (evolve 1 (init (1, 0)))
    rw [this] at h2
    change (Real.exp (-1) * ((0:ℝ) - 1 ^ 2) + (Real.exp (-1) * 1) ^ 2) = 0 at h2
    have hlt : Real.exp (-1) < 1 := by
      have := Real.exp_lt_exp.2 (show (-1:ℝ) < 0 by norm_num); rwa [Real.exp_zero] at this
    have hpos := Real.exp_pos (-1)
    nlinarith
