import OMAReductions.R_Green59_green_59_variants_balog_R1_H2_R1

/-!
# Dyadic prime incidence bound

Each prime `p` has `⌊b/p⌋ - ⌊a/p⌋ ≤ (b-a)/p + 1` multiples in `(a, b]`.
The total rounding error is at most the number of primes up to `b`, which is
`o(b)` by Mathlib's Chebyshev upper bound (`Chebyshev.eventually_primeCounting_le`).
-/

open Filter Finset

namespace Green59BalogH1

lemma count_Ioc (a b p : ℕ) (hab : a ≤ b) :
    ((Finset.Ioc a b).filter fun m => p ∣ m).card = b / p - a / p := by
  have hu : Finset.Ioc 0 b = Finset.Ioc 0 a ∪ Finset.Ioc a b :=
    (Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le a) hab).symm
  have hd : Disjoint (Finset.Ioc 0 a) (Finset.Ioc a b) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_Ioc] at hx hx'
    omega
  have h := Nat.Ioc_filter_dvd_card_eq_div b p
  rw [hu, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd),
    Nat.Ioc_filter_dvd_card_eq_div a p] at h
  omega

lemma count_le (a b p : ℕ) (hab : a ≤ b) (hp : 0 < p) :
    (((Finset.Ioc a b).filter fun m => p ∣ m).card : ℝ) ≤ ((b : ℝ) - a) / p + 1 := by
  rw [count_Ioc a b p hab]
  have hmono : a / p ≤ b / p := Nat.div_le_div_right hab
  rw [Nat.cast_sub hmono]
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h1 : ((b / p : ℕ) : ℝ) ≤ (b : ℝ) / p := Nat.cast_div_le
  have h2 : (a : ℝ) / p - 1 ≤ ((a / p : ℕ) : ℝ) := by
    have h := Nat.lt_div_mul_add (a := a) hp
    have h2 : (a : ℝ) < ((a / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
    rw [div_sub_one hp'.ne', div_le_iff₀ hp']
    linarith
  rw [sub_div]
  linarith

end Green59BalogH1

theorem OMA.solution : OMA.R_Green59_green_59_variants_balog_R1_H2_R1.H1 := by
  intro ε hε
  have top : Tendsto (fun M : ℝ => (⌊2 * M⌋₊ : ℝ)) atTop atTop := by
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).comp
      (tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop (show (0 : ℝ) < 2 by norm_num)))
    exact h
  have dens : Tendsto (fun n : ℕ => (Nat.primeCounting n : ℝ) / n) atTop (nhds 0) := by
    have top' : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have bound := top'.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1))
    have zero := (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp top')).const_mul
      (Real.log 4 + 1)
    apply squeeze_zero' (Eventually.of_forall (fun n => by positivity)) _ (by simpa using zero)
    filter_upwards [bound, eventually_gt_atTop 0] with n h hn
    simp only [Nat.floor_natCast] at h
    have nr : (0 : ℝ) < n := by exact_mod_cast hn
    apply (div_le_iff₀ nr).mpr
    exact h.trans_eq (by simp only [div_eq_mul_inv]; ring)
  have small := dens.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by positivity))
  have nat_small : ∀ᶠ M : ℝ in atTop, (Nat.primeCounting ⌊2 * M⌋₊ : ℝ) / (⌊2 * M⌋₊ : ℝ) < ε / 4 := by
    have := tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop (show (0 : ℝ) < 2 by norm_num))
    exact this.eventually small
  filter_upwards [nat_small, eventually_ge_atTop (2 : ℝ)] with M hM hM2 Y hY
  intro I P
  set a := ⌊M⌋₊ with ha
  set b := ⌊2 * M⌋₊ with hb
  have hab : a ≤ b := Nat.floor_mono (by linarith)
  have hbR : (b : ℝ) ≤ 2 * M := Nat.floor_le (by linarith)
  have hbR' : 2 * M - 1 < (b : ℝ) := by have := Nat.lt_floor_add_one (2 * M); rw [hb]; linarith
  have haR : (a : ℝ) ≤ M := Nat.floor_le (by linarith)
  have haR' : M - 1 < (a : ℝ) := by have := Nat.lt_floor_add_one M; rw [ha]; linarith
  have hcard : (I.card : ℝ) = (b : ℝ) - a := by
    show ((Finset.Ioc a b).card : ℝ) = _
    rw [Nat.card_Ioc, Nat.cast_sub hab]
  have hbpos : (0 : ℝ) < b := by linarith
  have hPcard : (P.card : ℝ) ≤ (Nat.primeCounting b : ℝ) := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    refine Nat.cast_le.mpr (Finset.card_le_card ?_)
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨(Finset.mem_Ioc.mp hp1).2, hp2⟩
  have hπ : (Nat.primeCounting b : ℝ) < ε / 4 * b := by
    have := (div_lt_iff₀ hbpos).mp hM
    exact this
  have hIcard : (b : ℝ) ≤ 4 * (I.card : ℝ) := by
    rw [hcard]; linarith
  have step : ∀ p ∈ P, (((I.filter fun m => p ∣ m).card : ℕ) : ℝ) ≤
      (I.card : ℝ) * (p : ℝ)⁻¹ + 1 := by
    intro p hp
    have pr := (Finset.mem_filter.mp hp).2
    have := Green59BalogH1.count_le a b p hab pr.pos
    rw [hcard]
    calc _ ≤ ((b : ℝ) - a) / p + 1 := this
      _ = _ := by rw [div_eq_mul_inv]
  calc (∑ p ∈ P, (((I.filter fun m => p ∣ m).card : ℕ) : ℝ))
      ≤ ∑ p ∈ P, ((I.card : ℝ) * (p : ℝ)⁻¹ + 1) := Finset.sum_le_sum step
    _ = (I.card : ℝ) * (∑ p ∈ P, (p : ℝ)⁻¹) + P.card := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
    _ ≤ (I.card : ℝ) * (∑ p ∈ P, (p : ℝ)⁻¹) + ε * I.card := by
        have : (P.card : ℝ) ≤ ε * I.card := by
          have hIpos : 0 ≤ (I.card : ℝ) := Nat.cast_nonneg _
          have := mul_le_mul_of_nonneg_left hIcard (show (0:ℝ) ≤ ε / 4 by positivity)
          linarith
        linarith
    _ = ((∑ p ∈ P, (p : ℝ)⁻¹) + ε) * I.card := by ring
