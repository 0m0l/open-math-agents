import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R1_H1_R1_H3_R31

/- References:
W. T. Gowers, A new proof of Szemerédi’s theorem for arithmetic progressions of length four
(1998), derivative graph Cauchy–Schwarz and Balog–Szemerédi–Gowers.
https://www.cs.umd.edu/~gasarch/TOPICS/vdw/gowers-sz-4AP.pdf
Lean proof of the unmasked derivative graph energy estimate, adapted in the argument for H1.
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R1.H1.R2.H1.R3.H3.lean
Lean proof of Balog–Szemerédi–Gowers, bsg_small_diff, specialized in H2.
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R3.H1.R1.H2.R1.lean
-/

/-!
# Small-doubling graphs of popular second-derivative frequencies

Localize the Fourier mass to many first shifts and retain only frequencies whose individual
correlations are large. The derivative Cauchy–Schwarz argument with this restriction still
gives additive energy. Balog–Szemerédi–Gowers then finds a large small-doubling graph in each
of these first-shift slices. The remaining progression statement is restricted to spectra with
these graphs of individually correlating frequencies.
-/

-- Reduction Erdos142.erdos_142.variants.lower.R3.H2.R2.H2.R1.H1.R1.H3.R31.H2.R2 of step Erdos142.erdos_142.variants.lower.R3.H2.R2.H2.R1.H1.R1.H3.R31.H2
-- Credit: @julianibarz

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R1_H1_R1_H3_R31_H2_R2

open Filter Real Finset

/-- Restricted derivative graph energy on many first-shift slices of a large spectrum. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ) (ξ : ZMod p → ZMod p → ZMod p)
    (τ : ℝ), (∀ x, |f x| ≤ 1) → 0 < τ →
    let weight (h k z : ZMod p) : ℝ :=
      ‖∑ x : ZMod p, ((f x * f (x + h) * f (x + k) * f (x + h + k) : ℝ) : ℂ) *
        Complex.exp (2 * π * Complex.I * (((x * z).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2
    (p : ℝ) ^ 4 * (4 * τ) ≤ ∑ h : ZMod p, ∑ k : ZMod p, weight h k (ξ h k) →
    ∃ S : Finset (ZMod p), τ * (p : ℝ) ≤ (S.card : ℝ) ∧
      ∀ h ∈ S, ∃ Γ : Finset (ZMod p × ZMod p),
        τ * (p : ℝ) ≤ (Γ.card : ℝ) ∧ (Γ.card : ℝ) ≤ (p : ℝ) ∧
        (∀ r ∈ Γ, r.2 = ξ h r.1 ∧ τ * (p : ℝ) ^ 2 ≤ weight h r.1 r.2) ∧
        τ ^ 4 * (p : ℝ) ^ 3 ≤
          ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter
            (fun r => r.1.1 + r.1.2 = r.2.1 + r.2.2)).card : ℝ)

/-- Balog–Szemerédi–Gowers in the ambient group of a derivative frequency graph. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Γ : Finset (ZMod p × ZMod p)) (δ : ℝ),
    Γ.Nonempty → 0 < δ → δ ≤ 1 →
    δ * (Γ.card : ℝ) ^ 3 ≤
      ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter
        (fun r => r.1.1 + r.1.2 = r.2.1 + r.2.2)).card : ℝ) →
    ∃ B : Finset (ZMod p × ZMod p), B ⊆ Γ ∧
      δ / 8 * (Γ.card : ℝ) ≤ (B.card : ℝ) ∧
      (((B ×ˢ B).image (fun r => r.1 - r.2)).card : ℝ) ≤
        ((2 : ℝ) ^ 24 / δ ^ 10) * (B.card : ℝ)

/-- The five-term progression problem for spectra with many small-doubling graphs of
individually correlating second-derivative frequencies. -/
def H3 : Prop :=
  ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ q : ℕ in atTop, ∀ [Fact q.Prime],
    ∀ E : Finset (ZMod q),
      let α : ℝ := (E.card : ℝ) / (q : ℝ)
      let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      let θ : ℝ := (α ^ 5 / 10) ^ 16
      let τ : ℝ := θ / 4
      let weight (h k z : ZMod q) : ℝ :=
        ‖∑ x : ZMod q, ((f x * f (x + h) * f (x + k) * f (x + h + k) : ℝ) : ℂ) *
          Complex.exp (2 * π * Complex.I * (((x * z).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2
      (q : ℝ) * exp (-c * log (log (q : ℝ)) ^ A) < (E.card : ℝ) →
      (∃ (ξ : ZMod q → ZMod q → ZMod q) (S : Finset (ZMod q)),
        (q : ℝ) ^ 4 * θ ≤ ∑ h : ZMod q, ∑ k : ZMod q, weight h k (ξ h k) ∧
        θ ^ 4 * (q : ℝ) ^ 4 ≤
          ∑ h : ZMod q,
            ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
              (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
                ξ h r.1 + ξ h r.2.1 = ξ h r.2.2.1 + ξ h r.2.2.2)).card : ℕ) : ℝ) ∧
        τ * (q : ℝ) ≤ (S.card : ℝ) ∧
        ∀ h ∈ S, ∃ B : Finset (ZMod q × ZMod q),
          τ ^ 5 / 8 * (q : ℝ) ≤ (B.card : ℝ) ∧
          (((B ×ˢ B).image (fun r => r.1 - r.2)).card : ℝ) ≤
            ((2 : ℝ) ^ 24 / τ ^ 40) * (B.card : ℝ) ∧
          ∀ r ∈ B, r.2 = ξ h r.1 ∧ τ * (q : ℝ) ^ 2 ≤ weight h r.1 r.2) →
      ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod q) * d ∈ E

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R1_H1_R1_H3_R31.H2 := by
  intro hlocal hbsg hprogression
  obtain ⟨A, c, hA, hc, heventual⟩ := hprogression
  refine ⟨A, c, hA, hc, heventual.mono fun q hq => ?_⟩
  intro _ E α f hdense hspec
  obtain ⟨ξ, hmass, henergy⟩ := hspec
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  have hEpos : (0 : ℝ) < (E.card : ℝ) := lt_of_le_of_lt (by positivity) hdense
  have hαpos : 0 < α := div_pos hEpos hqpos
  have hαle : α ≤ 1 := by
    change (E.card : ℝ) / (q : ℝ) ≤ 1
    rw [div_le_one hqpos]
    exact_mod_cast (Finset.card_le_univ E).trans_eq (ZMod.card q)
  let θ : ℝ := (α ^ 5 / 10) ^ 16
  let τ : ℝ := θ / 4
  have hτpos : 0 < τ := by dsimp only [τ, θ]; positivity
  have hτle : τ ≤ 1 := by
    have ha : α ^ 5 ≤ 1 := by simpa using pow_le_pow_left₀ hαpos.le hαle 5
    have hb : α ^ 5 / 10 ≤ 1 := by linarith
    have ht : θ ≤ 1 := by
      dsimp only [θ]
      simpa using pow_le_pow_left₀ (by positivity : 0 ≤ α ^ 5 / 10) hb 16
    dsimp only [τ]
    linarith
  have hmass' : (q : ℝ) ^ 4 * (4 * τ) ≤
      ∑ h : ZMod q, ∑ k : ZMod q,
        ‖∑ x : ZMod q, ((f x * f (x + h) * f (x + k) * f (x + h + k) : ℝ) : ℂ) *
          Complex.exp (2 * π * Complex.I * (((x * ξ h k).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 := by
    have ht : 4 * τ = θ := by dsimp only [τ]; ring
    simpa only [ht] using hmass
  obtain ⟨S, hS, hgraphs⟩ := hlocal q f ξ τ
    (fun x => OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R1_H1_R1_H3_R31.balanced_abs_le_one' E x)
    hτpos hmass'
  refine hq E hdense ⟨ξ, S, hmass, henergy, hS, ?_⟩
  intro h hh
  obtain ⟨Γ, hΓlarge, hΓcap, hΓpoints, hΓenergy⟩ := hgraphs h hh
  have hΓpos : (0 : ℝ) < (Γ.card : ℝ) := lt_of_lt_of_le (mul_pos hτpos hqpos) hΓlarge
  have hΓne : Γ.Nonempty := Finset.card_pos.mp (by exact_mod_cast hΓpos)
  have hδle : τ ^ 4 ≤ 1 := by simpa using pow_le_pow_left₀ hτpos.le hτle 4
  have hΓenergy' : τ ^ 4 * (Γ.card : ℝ) ^ 3 ≤ _ :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΓpos.le hΓcap 3)
      (pow_nonneg hτpos.le 4)).trans hΓenergy
  obtain ⟨B, hBsub, hBlarge, hBdiff⟩ :=
    hbsg q Γ (τ ^ 4) hΓne (pow_pos hτpos 4) hδle hΓenergy'
  refine ⟨B, ?_, ?_, fun r hr => hΓpoints r (hBsub hr)⟩
  · calc
      τ ^ 5 / 8 * (q : ℝ) = τ ^ 4 / 8 * (τ * (q : ℝ)) := by ring
      _ ≤ τ ^ 4 / 8 * (Γ.card : ℝ) :=
        mul_le_mul_of_nonneg_left hΓlarge (by positivity)
      _ ≤ (B.card : ℝ) := hBlarge
  · simpa only [← pow_mul] using hBdiff

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R1_H1_R1_H3_R31_H2_R2
