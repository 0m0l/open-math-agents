import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1

/-!
Reduction `NLSCritical.NLS_apriori.R1.H2.R1.H2.R1` of the rigidity step
`NLSCritical.NLS_apriori.R1.H2.R1.H2` for the 3D energy-critical defocusing NLS.
Credit: @ssydyc2

- `H1` (Small-energy Strichartz scattering bound): below a positive energy threshold `E0`, all
  local Schwartz solutions satisfy a uniform `L^10` spacetime bound.
- `H2` (Bulk pointwise tightness of minimal-energy solutions): under the subcritical induction
  hypothesis below `E > 0`, any local Schwartz solution of energy at most `E + eps` at any bulk
  time with large forward and backward `L^10` tails is localized in physical and frequency space
  up to `eta` with uniform radius `R >= 1`.
- `H3` (Minimal-energy rigidity from simultaneous bulk tightness): given a minimal blowup energy
  `E > 0` satisfying both the subcritical induction hypothesis, blowup failure, and uniform bulk
  tightness at every tolerance `eta > 0`, derive the bounded-mass linear-`L^4`-growth conclusion.
- `main`: extracts a minimal blowup threshold `0 < E* <= E` via `H1` and `sSup`, upgrades to
  simultaneous bulk tightness via `H2`, and concludes via `H3`.
-/

namespace OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1

/-- Small-energy Strichartz scattering bound: below some positive energy threshold `E0`,
all local Schwartz solutions satisfy a uniform `L^10` spacetime bound. -/
def H1 : Prop :=
  ∃ E₀ : ℝ, 0 < E₀ ∧ ∃ C₀ : ℝ,
    ∀ l > 0, ∀ s : NLSCritical.LocalSchwartzSolution l,
      NLSCritical.energy (s.u 0) ≤ E₀ → NLSCritical.L10_local l s.u ≤ C₀

/-- Bulk pointwise tightness of minimal-energy solutions below threshold `E > 0`: at any time `t`
bounded away from both endpoints in `L^10` norm, the solution is localized in physical and
frequency space around some `(x, N)` with radius `R >= 1`. -/
def H2 : Prop :=
  ∀ E : ℝ, 0 < E →
    (∀ e : ℝ, e < E → ∃ M : ℝ, ∀ l > 0, ∀ s : NLSCritical.LocalSchwartzSolution l,
      NLSCritical.energy (s.u 0) ≤ e → NLSCritical.L10_local l s.u ≤ M) →
    ∀ η > 0, ∃ R : ℝ, 1 ≤ R ∧ ∃ ε > 0, ∃ B > 0,
      ∀ l > 0, ∀ s : NLSCritical.LocalSchwartzSolution l,
        NLSCritical.energy (s.u 0) ≤ E + ε →
        ∀ t ∈ Set.Icc (-l) l,
          B ≤ ∫ τ in Set.Icc (-l) t, ∫ y, ‖s.u τ y‖ ^ 10 →
          B ≤ ∫ τ in Set.Icc t l, ∫ y, ‖s.u τ y‖ ^ 10 →
          ∃ x : EuclideanSpace ℝ (Fin 3), ∃ N : ℝ, 0 < N ∧
            (∫ y in {y : EuclideanSpace ℝ (Fin 3) | R / N ≤ ‖y - x‖},
              ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (EuclideanSpace.single j 1)‖ ^ 2) +
                (1 / 6) * ‖s.u t y‖ ^ 6) ≤ η) ∧
            (∫ ξ in {ξ : EuclideanSpace ℝ (Fin 3) | ‖ξ‖ ≤ N / R ∨ R * N ≤ ‖ξ‖},
              ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (s.u t) ξ‖ ^ 2 ≤ η)

/-- Minimal-energy rigidity from simultaneous bulk tightness: ruling out finite-time blowup and
frequency cascades at a minimal blowup threshold `E > 0` yields bounded-mass solutions with
linearly growing `L^4` spacetime integral. -/
def H3 : Prop :=
  ∀ E : ℝ, 0 < E →
    (∀ e : ℝ, e < E → ∃ M : ℝ, ∀ l > 0, ∀ s : NLSCritical.LocalSchwartzSolution l,
      NLSCritical.energy (s.u 0) ≤ e → NLSCritical.L10_local l s.u ≤ M) →
    (∀ ε > 0, ∀ M : ℝ, ∃ l > 0, ∃ s : NLSCritical.LocalSchwartzSolution l,
      NLSCritical.energy (s.u 0) ≤ E + ε ∧ M < NLSCritical.L10_local l s.u) →
    (∀ η > 0, ∃ R : ℝ, 1 ≤ R ∧ ∃ ε > 0, ∃ B > 0,
      ∀ l > 0, ∀ s : NLSCritical.LocalSchwartzSolution l,
        NLSCritical.energy (s.u 0) ≤ E + ε →
        ∀ t ∈ Set.Icc (-l) l,
          B ≤ ∫ τ in Set.Icc (-l) t, ∫ y, ‖s.u τ y‖ ^ 10 →
          B ≤ ∫ τ in Set.Icc t l, ∫ y, ‖s.u τ y‖ ^ 10 →
          ∃ x : EuclideanSpace ℝ (Fin 3), ∃ N : ℝ, 0 < N ∧
            (∫ y in {y : EuclideanSpace ℝ (Fin 3) | R / N ≤ ‖y - x‖},
              ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (EuclideanSpace.single j 1)‖ ^ 2) +
                (1 / 6) * ‖s.u t y‖ ^ 6) ≤ η) ∧
            (∫ ξ in {ξ : EuclideanSpace ℝ (Fin 3) | ‖ξ‖ ≤ N / R ∨ R * N ≤ ‖ξ‖},
              ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (s.u t) ξ‖ ^ 2 ≤ η)) →
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ T > 0, ∃ l > 0, ∃ s : NLSCritical.LocalSchwartzSolution l,
        NLSCritical.energy (s.u 0) ≤ E + 1 ∧
        ∫ x, ‖s.u 0 x‖ ^ 2 ≤ M₀ ∧
        c₀ * T ≤ ∫ t in Set.Icc (-l) l, ∫ x, ‖s.u t x‖ ^ 4

theorem main : H1 → H2 → H3 → OMA.R_NLSCritical_NLS_apriori_R1_H2_R1.H2 := by
  intro h1 h2 h3 E hE htight
  rcases htight with ⟨R, _, hR⟩
  have hfailE : ∀ ε > 0, ∀ M : ℝ, ∃ l > 0, ∃ s : NLSCritical.LocalSchwartzSolution l,
      NLSCritical.energy (s.u 0) ≤ E + ε ∧ M < NLSCritical.L10_local l s.u := by
    intro ε hε M
    obtain ⟨l, hl, s, _, _, _, hsE, hsL, _⟩ := hR ε hε (M + 1)
    exact ⟨l, hl, s, hsE, by linarith⟩
  let S : Set ℝ := {e : ℝ | ∃ M : ℝ, ∀ l > 0, ∀ s : NLSCritical.LocalSchwartzSolution l,
    NLSCritical.energy (s.u 0) ≤ e → NLSCritical.L10_local l s.u ≤ M}
  have hdown : ∀ {e₁ e₂ : ℝ}, e₁ ≤ e₂ → e₂ ∈ S → e₁ ∈ S := by
    intro e₁ e₂ hle ⟨M, hM⟩
    exact ⟨M, fun l hl s hs => hM l hl s (le_trans hs hle)⟩
  rcases h1 with ⟨E₀, hE₀_pos, C₀, hC₀⟩
  have hSne : S.Nonempty := ⟨E₀, C₀, hC₀⟩
  have hnot_above : ∀ ε > 0, E + ε ∉ S := by
    intro ε hε ⟨M, hM⟩
    obtain ⟨l, hl, s, hsE, hsL⟩ := hfailE ε hε M
    linarith [hM l hl s hsE]
  have hSbdd : BddAbove S := by
    refine ⟨E + 1, fun e he => ?_⟩
    by_contra hgt
    push Not at hgt
    exact hnot_above 1 one_pos (hdown hgt.le he)
  let E_star : ℝ := sSup S
  have hE_star_pos : 0 < E_star := lt_of_lt_of_le hE₀_pos (le_csSup hSbdd ⟨C₀, hC₀⟩)
  have hE_star_le : E_star ≤ E := by
    by_contra hgt
    push Not at hgt
    have hε : 0 < (E_star - E) / 2 := by linarith
    have hlt : E + (E_star - E) / 2 < E_star := by linarith
    obtain ⟨e', he'S, hee'⟩ := (lt_csSup_iff hSbdd hSne).mp hlt
    exact hnot_above ((E_star - E) / 2) hε (hdown hee'.le he'S)
  have hIH_star : ∀ e : ℝ, e < E_star → ∃ M : ℝ, ∀ l > 0, ∀ s : NLSCritical.LocalSchwartzSolution l,
      NLSCritical.energy (s.u 0) ≤ e → NLSCritical.L10_local l s.u ≤ M := by
    intro e he
    obtain ⟨e', he'S, hee'⟩ := (lt_csSup_iff hSbdd hSne).mp he
    exact hdown hee'.le he'S
  have hfail_star : ∀ ε > 0, ∀ M : ℝ, ∃ l > 0, ∃ s : NLSCritical.LocalSchwartzSolution l,
      NLSCritical.energy (s.u 0) ≤ E_star + ε ∧ M < NLSCritical.L10_local l s.u := by
    intro ε hε M
    by_contra hno
    push Not at hno
    have hmem : E_star + ε ∈ S := ⟨M, fun l hl s hs => hno l hl s hs⟩
    have hle : E_star + ε ≤ E_star := le_csSup hSbdd hmem
    linarith
  have hbulk_star := h2 E_star hE_star_pos hIH_star
  obtain ⟨M₀, hM₀, c₀, hc₀, hT⟩ := h3 E_star hE_star_pos hIH_star hfail_star hbulk_star
  refine ⟨M₀, hM₀, c₀, hc₀, fun T hTpos => ?_⟩
  obtain ⟨l, hl, s, hsE, hsM, hsL4⟩ := hT T hTpos
  exact ⟨l, hl, s, by linarith, hsM, hsL4⟩

end OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1
