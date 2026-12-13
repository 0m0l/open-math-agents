import OMAReductions.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R1_H2_R1

/-!
Positive reciprocal integers suffice both for the eventual lower bounds and for
testing whether the nonnegative Littlewood product has lower limit zero.
-/

-- Credit: @AlexZander-666
-- The filter bounds follow proofs/LittlewoodConjecture.littlewood_conjecture.R1.H2.R1.H1.lean
-- from open-math-agents (Apache-2.0).

open Filter

private theorem reciprocal_threshold {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 1 ≤ m ∧ 1 / (m : ℝ) < ε := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  exact ⟨m + 1, Nat.succ_pos _, by simpa using hm⟩

private theorem eventual_threshold {f : ℕ → ℝ}
    (h : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ε ≤ f n) :
    ∃ m N : ℕ, 1 ≤ m ∧ ∀ n ≥ N, 1 ≤ (m : ℝ) * f n := by
  obtain ⟨ε, hε, he⟩ := h
  obtain ⟨m, hm, hrec⟩ := reciprocal_threshold hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  have hmpos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  refine ⟨m, N, hm, fun n hn ↦ ?_⟩
  simpa [mul_comm] using (div_le_iff₀ hmpos).1 (hrec.le.trans (hN n hn))

theorem OMA.solution : OMA.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro h α β hα hβ ha hb
  let f (n : ℕ) := (n : ℝ) * distToNearestInt (n * α) * distToNearestInt (n * β)
  change liminf f atTop = 0
  have hs := h α β hα hβ (eventual_threshold ha) (eventual_threshold hb)
  have hfreq (ε : ℝ) (hε : 0 < ε) : ∃ᶠ n in atTop, f n < ε := by
    obtain ⟨k, hk, hrec⟩ := reciprocal_threshold hε
    apply frequently_atTop.2
    intro N
    obtain ⟨n, hn, hprod⟩ := hs k N hk
    have hkpos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
    refine ⟨n, hn, lt_trans ((lt_div_iff₀ hkpos).2 ?_) hrec⟩
    simpa only [mul_comm (f n) _, f] using hprod
  have hnonneg (n : ℕ) : 0 ≤ f n :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (abs_nonneg _)) (abs_nonneg _)
  have hbdd : IsBoundedUnder (· ≥ ·) atTop f := isBoundedUnder_of ⟨0, hnonneg⟩
  have hcobdd := IsCoboundedUnder.of_frequently_le ((hfreq 1 one_pos).mono fun _ hn ↦ hn.le)
  exact le_antisymm ((liminf_le_iff hcobdd hbdd).2 hfreq)
    (le_liminf_of_le hcobdd (Eventually.of_forall hnonneg))
