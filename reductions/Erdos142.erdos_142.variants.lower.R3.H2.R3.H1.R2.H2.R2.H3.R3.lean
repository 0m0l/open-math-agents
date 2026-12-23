import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2_H2_R2

/- References:
Bollobás, Janson and Riordan, On covering by translates of a set (2011).
https://arxiv.org/abs/0910.3815

OpenAI, Quasipolynomial Bounds for Arithmetic Progressions (2026),
Theorem 1.1 and equation (1.3).
https://github.com/openai/math/blob/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf

OpenAI, manuscriptQuantitativeDensityTheorem (the log-log interval bound).
https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/Progressions/Results/Conclusions.lean

Earlier site formalizations of the translate cover and the color class count.
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R2.lean
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos142.erdos_142.variants.lower.R2.H1.R2.lean
-/

/-! Turn a translate cover of the cyclic group into a coloring of the least residues.
A monochromatic progression translates back into the original set. -/

-- Reduction Erdos142.erdos_142.variants.lower.R3.H2.R3.H1.R2.H2.R2.H3.R3 of step Erdos142.erdos_142.variants.lower.R3.H2.R3.H1.R2.H2.R2.H3
-- Credit: @julianibarz

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2_H2_R2_H3_R3

open Filter Real

/-- A nonempty subset of a finite cyclic group covers the group by translates
with a logarithmic overhead over the inverse density. -/
def H1 : Prop :=
  ∀ (q : ℕ) [NeZero q] (E : Finset (ZMod q)), E.Nonempty →
    ∃ r : ℕ, (r : ℝ) ≤ (q : ℝ) / E.card * (2 + log (q : ℝ)) ∧
      ∃ shifts : Fin r → ZMod q, ∀ x, ∃ j : Fin r, x + shifts j ∈ E

/-- Four-term van der Waerden with a palette of super-polylogarithmic size.
This is the length-four consequence of the quantitative interval density
bound, by applying that bound to a largest color class. -/
def H2 : Prop :=
  ∃ A b : ℝ, 1 < A ∧ 0 < b ∧ ∀ᶠ N : ℕ in atTop,
    ∀ r : ℕ, (r : ℝ) ≤ exp (b * log (log (N : ℝ)) ^ A) →
      ∀ color : ℕ → Fin r, ∃ a d : ℕ, 0 < d ∧
        ∀ i : ℕ, i < 4 → a + i * d < N ∧ color (a + i * d) = color a

private lemma cover_overhead {A b : ℝ} (hA : 1 < A) (hb : 0 < b) :
    ∀ᶠ q : ℕ in atTop, 2 + log (q : ℝ) ≤ exp ((b / 2) * log (log (q : ℝ)) ^ A) := by
  have hlog : Tendsto (fun q : ℕ => log (q : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun q : ℕ => log (log (q : ℝ))) atTop atTop :=
    tendsto_log_atTop.comp hlog
  have hpower := (tendsto_rpow_atTop (show 0 < A - 1 by linarith)).comp hloglog
  filter_upwards [hlog.eventually_ge_atTop 2, hpower.eventually_ge_atTop (4 / b)] with q hq hpow
  let L := log (q : ℝ)
  let t := log L
  change 2 ≤ L at hq
  change 4 / b ≤ t ^ (A - 1) at hpow
  have hL : 0 < L := by linarith
  have ht : 0 < t := log_pos (by linarith)
  have hmul : 4 ≤ t ^ (A - 1) * b := (div_le_iff₀ hb).mp hpow
  have hexponent : 2 * t ≤ b / 2 * t ^ A := by
    have hsplit : t ^ A = t ^ (A - 1) * t := by
      calc
        t ^ A = t ^ (A - 1 + 1) := by
          congr 1
          ring
        _ = t ^ (A - 1) * t := by rw [Real.rpow_add ht, Real.rpow_one]
    rw [hsplit]
    nlinarith only [mul_le_mul_of_nonneg_right hmul ht.le]
  change 2 + L ≤ exp (b / 2 * t ^ A)
  calc
    2 + L ≤ L ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hq) hL.le]
    _ = exp (2 * t) := by rw [two_mul, exp_add]; simp [t, exp_log hL, pow_two]
    _ ≤ exp (b / 2 * t ^ A) := exp_le_exp.mpr hexponent

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2_H2_R2.H3 := by
  classical
  intro hCover hRamsey
  obtain ⟨A, b, hA, hb, hRamsey⟩ := hRamsey
  refine ⟨A, b / 2, hA, by positivity, ?_⟩
  filter_upwards [hRamsey, cover_overhead hA hb] with q hcoloring hoverhead
  intro hPrime E
  dsimp only
  intro hdense _
  let s := b / 2 * log (log (q : ℝ)) ^ A
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr hPrime.out.pos
  have hdensity : (q : ℝ) * exp (-s) < E.card := by
    simpa only [s, neg_mul] using hdense
  have hE : (0 : ℝ) < E.card := (mul_pos hq (exp_pos _)).trans hdensity
  obtain ⟨r, hr, shifts, hshift⟩ :=
    hCover q E (Finset.card_pos.mp (by exact_mod_cast hE))
  have hinverse : (q : ℝ) / E.card ≤ exp s := by
    apply (div_le_iff₀ hE).mpr
    have h := mul_le_mul_of_nonneg_right hdensity.le (exp_pos s).le
    rwa [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one, mul_comm (E.card : ℝ)] at h
  have hpalette : (r : ℝ) ≤ exp (b * log (log (q : ℝ)) ^ A) := by
    calc
      (r : ℝ) ≤ (q : ℝ) / E.card * (2 + log (q : ℝ)) := hr
      _ ≤ exp s * exp s := mul_le_mul hinverse hoverhead (by positivity) (exp_pos _).le
      _ = exp (b * log (log (q : ℝ)) ^ A) := by rw [← exp_add]; congr 1; dsimp [s]; ring
  let color (n : ℕ) : Fin r := (hshift (n : ZMod q)).choose
  have hmem (n : ℕ) : (n : ZMod q) + shifts (color n) ∈ E :=
    (hshift (n : ZMod q)).choose_spec
  obtain ⟨a, d, hd, hterms⟩ := hcoloring r hpalette color
  have had : a + d < q := by simpa using (hterms 1 (by omega)).1
  have hdq : d < q := by omega
  have hd0 : (d : ZMod q) ≠ 0 := by
    intro hz
    exact (not_le_of_gt hdq) (Nat.le_of_dvd hd ((ZMod.natCast_eq_zero_iff d q).mp hz))
  refine ⟨(a : ZMod q) + shifts (color a), d, hd0, fun i hi => ?_⟩
  have h := hmem (a + i * d)
  rw [(hterms i hi).2] at h
  convert h using 1
  push_cast
  ring

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2_H2_R2_H3_R3
