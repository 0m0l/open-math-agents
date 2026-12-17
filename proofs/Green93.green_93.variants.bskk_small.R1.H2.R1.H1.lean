import OMAReductions.R_Green93_green_93_variants_bskk_small_R1_H2_R1
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Power decay of the nontrivial frequencies of a uniform coefficient. -/

open Filter
open scoped Topology

private noncomputable def phase : ℂ :=
  Complex.exp (Complex.I * ((Real.pi / 105 : ℝ) : ℂ))

private lemma phase_primitive : IsPrimitiveRoot phase 210 := by
  convert Complex.isPrimitiveRoot_exp 210 (by decide) using 1
  unfold phase
  congr 1
  push_cast
  ring

private noncomputable def average (M : ℕ) (z : ℂ) : ℝ :=
  ‖(∑ j ∈ Finset.range (M + 1), z ^ j) / ((M + 1 : ℕ) : ℂ)‖

private lemma average_lt {M : ℕ} (hM : 1 ≤ M) {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1) :
    average M z < 1 := by
  have hpair : ‖1 + z‖ < ‖(1 : ℂ)‖ + ‖z‖ := by
    apply lt_of_le_of_ne (norm_add_le _ _)
    intro he
    exact hne (by simpa [hz] using (norm_add_eq_iff_real.mp he).symm)
  have hsum : ∀ t : ℕ, ‖∑ j ∈ Finset.range (t + 2), z ^ j‖ < (t : ℝ) + 2 := by
    intro t
    induction t with
    | zero => simpa [Finset.sum_range_succ, hz, one_add_one_eq_two] using hpair
    | succ t ih =>
      rw [show t.succ + 2 = (t + 2) + 1 by omega, Finset.sum_range_succ]
      apply lt_of_le_of_lt (norm_add_le _ _)
      rw [norm_pow, hz, one_pow, Nat.cast_succ]
      linarith
  obtain ⟨t, rfl⟩ : ∃ t, M = t + 1 := ⟨M - 1, by omega⟩
  unfold average
  rw [norm_div, Complex.norm_natCast, div_lt_one (by positivity)]
  push_cast
  simpa only [add_assoc, one_add_one_eq_two] using hsum t

private lemma avg_limit (M : ℕ) (hM : 1 ≤ M) (z : ℂ) (hz : ‖z‖ = 1) :
    Tendsto (fun s : ℕ ↦ average M z ^ s) atTop (𝓝 (if z = 1 then 1 else 0)) := by
  by_cases h : z = 1
  · subst z
    have hu : average M 1 = 1 := by
      unfold average
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [div_self (by exact_mod_cast (Nat.succ_ne_zero M)), norm_one]
    simp [hu]
  · rw [if_neg h]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ average M z from norm_nonneg _)
      (average_lt hM hz h)

private lemma eventually_bound (M Q R l : ℕ) (hM : 1 ≤ M) (hmul : Q * R = 210) (hQ : 1 < Q) :
    ∀ᶠ s : ℕ in atTop, ∑ k ∈ Finset.range Q, average M (phase ^ (k * R + l * Q)) ^ s <
      (Q : ℝ) ^ (1 - (1 / 2 : ℝ)) := by
  classical
  let z (k : ℕ) := phase ^ (k * R + l * Q)
  have hR : 0 < R := by by_contra! h; simp [show R = 0 by omega] at hmul
  have hr : IsPrimitiveRoot (phase ^ R) Q := by
    have h := phase_primitive.pow_of_dvd hR.ne' (show R ∣ 210 from ⟨Q, by simpa [Nat.mul_comm] using hmul.symm⟩)
    simpa [← hmul, Nat.mul_div_cancel _ hR] using h
  have hinj {a b : ℕ} (ha : a < Q) (hb : b < Q) (he : z a = z b) : a = b := by
    apply hr.pow_inj ha hb
    unfold z at he
    simp only [pow_add] at he
    rw [← pow_mul, ← pow_mul, Nat.mul_comm R a, Nat.mul_comm R b]
    exact mul_right_cancel₀ (pow_ne_zero _ (Complex.exp_ne_zero _)) he
  let S := (Finset.range Q).filter fun k ↦ z k = 1
  have hc : S.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha, haz⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb, hbz⟩ := Finset.mem_filter.mp hb
    exact hinj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) (haz.trans hbz.symm)
  have hlim := tendsto_finsetSum (Finset.range Q) (fun k _ ↦ avg_limit M hM (z k)
    (by simp [z, phase, norm_pow, Complex.norm_exp, Complex.mul_re]))
  apply hlim.eventually_lt_const
  have he : (∑ k ∈ Finset.range Q, if z k = 1 then (1 : ℝ) else 0) = S.card := by
    simp [S, Finset.sum_boole]
  rw [he]
  exact lt_of_le_of_lt (by exact_mod_cast hc : (S.card : ℝ) ≤ 1)
    (Real.one_lt_rpow (by exact_mod_cast hQ) (by norm_num))

theorem OMA.solution : OMA.R_Green93_green_93_variants_bskk_small_R1_H2_R1.H1 := by
  intro M hM _
  have h : ∀ᶠ s : ℕ in atTop, ∀ q r l : Fin 211,
      q.val * r.val = 210 → 1 < q.val →
      ∑ k ∈ Finset.range q.val, average M (phase ^ (k * r.val + l.val * q.val)) ^ s <
        (q.val : ℝ) ^ (1 - (1 / 2 : ℝ)) := by
    apply eventually_all.mpr
    intro q
    apply eventually_all.mpr
    intro r
    apply eventually_all.mpr
    intro l
    by_cases hf : q.val * r.val = 210
    · by_cases hq : 1 < q.val
      · exact (eventually_bound M q r l hM hf hq).mono fun _ hs _ _ ↦ hs
      · simp [hq]
    · simp [hf]
  obtain ⟨s, hs, hgood⟩ := ( (eventually_ge_atTop 2).and h).exists
  refine ⟨s, by omega, 1/2, le_rfl, ?_, ?_⟩
  · have : (2 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  · intro Q R l hQR hQ hl
    have hq : Q ≤ 210 := Nat.le_of_dvd (by decide) ⟨R, hQR.symm⟩
    have hr : R ≤ 210 := Nat.le_of_dvd (by decide) ⟨Q, by simpa [Nat.mul_comm] using hQR.symm⟩
    exact hgood ⟨Q, by omega⟩ ⟨R, by omega⟩ ⟨l, by omega⟩ hQR hQ
