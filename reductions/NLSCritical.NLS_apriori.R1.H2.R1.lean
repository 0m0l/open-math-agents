import OMAReductions.R_NLSCritical_NLS_apriori_R1

/-!
Reduction `NLSCritical.NLS_apriori.R1.H2.R1` of the CKSTT induction-on-energy step
`NLSCritical.NLS_apriori.R1.H2` for the 3D energy-critical defocusing NLS
(Colliander, Keel, Staffilani, Takaoka, and Tao, Annals of Mathematics 167 (2008), 767-865;
Killip and Visan, Clay Mathematics Proceedings 17 (2013)).
Credit: @ssydyc2

- `H1` (Minimal-energy almost-periodic compactness): failure of the uniform `L^10` extension
  above an energy threshold `E > 0` under the subcritical induction hypothesis yields a family
  of local Schwartz solutions of energy near `E` and arbitrarily large `L^10` norm that are
  uniformly tight in both physical and frequency space relative to a continuous scale `N(t) >= 1`.
- `H2` (Additional regularity and rigidity reduction to soliton-like solutions): excluding
  finite-time blowup and low-to-high frequency cascades (via local mass conservation and negative
  regularity / double Duhamel) produces arbitrarily long local Schwartz solutions with uniformly
  bounded energy and `L^2` mass whose `L^4_{t,x}` spacetime integral grows linearly in `T`.
- `H3` (Unconditional 3D interaction Morawetz inequality): every local Schwartz solution of the
  3D defocusing energy-critical NLS satisfies an a priori `L^4_{t,x}` bound in terms of its
  initial `L^2` mass and energy.
- `main`: combines `H1`, `H2`, and `H3` by contradiction to prove `H2` of `R1`.
-/

namespace OMA.R_NLSCritical_NLS_apriori_R1_H2_R1

/-- Minimal-energy compactness: failure of the uniform `L^10` bound just above `E > 0` under
the subcritical induction hypothesis yields local Schwartz solutions with energy in `[E/2, E+eta]`
and arbitrarily large `L^10_local` norm that are uniformly localized in physical and frequency
space around `(x(t), N(t))` with continuous scale `N(t) >= 1` attaining `1`. -/
def H1 : Prop :=
  ∀ E : ℝ, 0 < E →
    (∀ e : ℝ, e < E → ∃ M : ℝ, ∀ l > 0, ∀ s : NLSCritical.LocalSchwartzSolution l,
      NLSCritical.energy (s.u 0) ≤ e → NLSCritical.L10_local l s.u ≤ M) →
    (∀ ε > 0, ∀ M : ℝ, ∃ l > 0, ∃ s : NLSCritical.LocalSchwartzSolution l,
      NLSCritical.energy (s.u 0) ≤ E + ε ∧ M < NLSCritical.L10_local l s.u) →
    ∃ R : ℝ → ℝ, (∀ η > 0, 0 < R η) ∧
      ∀ η > 0, ∀ L : ℝ, ∃ l > 0, ∃ s : NLSCritical.LocalSchwartzSolution l,
        ∃ x : ℝ → EuclideanSpace ℝ (Fin 3), ∃ N : ℝ → ℝ,
          E / 2 ≤ NLSCritical.energy (s.u 0) ∧ NLSCritical.energy (s.u 0) ≤ E + η ∧
          L ≤ NLSCritical.L10_local l s.u ∧
          ContinuousOn N (Set.Icc (-l) l) ∧
          (∀ t ∈ Set.Icc (-l) l, 1 ≤ N t) ∧ (∃ t₀ ∈ Set.Icc (-l) l, N t₀ = 1) ∧
          (∀ t ∈ Set.Icc (-l) l,
            ∫ y in {y : EuclideanSpace ℝ (Fin 3) | R η / N t ≤ ‖y - x t‖},
              ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (EuclideanSpace.single j 1)‖ ^ 2) +
                (1 / 6) * ‖s.u t y‖ ^ 6) ≤ η) ∧
          (∀ t ∈ Set.Icc (-l) l,
            ∫ ξ in {ξ : EuclideanSpace ℝ (Fin 3) | ‖ξ‖ ≤ N t / R η ∨ R η * N t ≤ ‖ξ‖},
              ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (s.u t) ξ‖ ^ 2 ≤ η)

/-- Rigidity reduction to bounded-mass soliton-like solutions: from a uniformly tight blowup
family at energy `E > 0`, ruling out finite-time blowup and low-to-high frequency cascades
produces local Schwartz solutions with uniformly bounded energy and `L^2` mass whose `L^4_{t,x}`
integral grows at least linearly in `T`. -/
def H2 : Prop :=
  ∀ E : ℝ, 0 < E →
    (∃ R : ℝ → ℝ, (∀ η > 0, 0 < R η) ∧
      ∀ η > 0, ∀ L : ℝ, ∃ l > 0, ∃ s : NLSCritical.LocalSchwartzSolution l,
        ∃ x : ℝ → EuclideanSpace ℝ (Fin 3), ∃ N : ℝ → ℝ,
          E / 2 ≤ NLSCritical.energy (s.u 0) ∧ NLSCritical.energy (s.u 0) ≤ E + η ∧
          L ≤ NLSCritical.L10_local l s.u ∧
          ContinuousOn N (Set.Icc (-l) l) ∧
          (∀ t ∈ Set.Icc (-l) l, 1 ≤ N t) ∧ (∃ t₀ ∈ Set.Icc (-l) l, N t₀ = 1) ∧
          (∀ t ∈ Set.Icc (-l) l,
            ∫ y in {y : EuclideanSpace ℝ (Fin 3) | R η / N t ≤ ‖y - x t‖},
              ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (EuclideanSpace.single j 1)‖ ^ 2) +
                (1 / 6) * ‖s.u t y‖ ^ 6) ≤ η) ∧
          (∀ t ∈ Set.Icc (-l) l,
            ∫ ξ in {ξ : EuclideanSpace ℝ (Fin 3) | ‖ξ‖ ≤ N t / R η ∨ R η * N t ≤ ‖ξ‖},
              ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (s.u t) ξ‖ ^ 2 ≤ η)) →
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ T > 0, ∃ l > 0, ∃ s : NLSCritical.LocalSchwartzSolution l,
        NLSCritical.energy (s.u 0) ≤ E + 1 ∧
        ∫ x, ‖s.u 0 x‖ ^ 2 ≤ M₀ ∧
        c₀ * T ≤ ∫ t in Set.Icc (-l) l, ∫ x, ‖s.u t x‖ ^ 4

/-- Unconditional 3D interaction Morawetz inequality for local Schwartz solutions of the
defocusing energy-critical NLS (Colliander, Keel, Staffilani, Takaoka, and Tao, JAMS 2004). -/
def H3 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ l > 0, ∀ s : NLSCritical.LocalSchwartzSolution l,
    ∫ t in Set.Icc (-l) l, ∫ x, ‖s.u t x‖ ^ 4 ≤
      C * (∫ x, ‖s.u 0 x‖ ^ 2) ^ (3 / 2 : ℝ) * (NLSCritical.energy (s.u 0)) ^ (1 / 2 : ℝ)

theorem main : H1 → H2 → H3 → OMA.R_NLSCritical_NLS_apriori_R1.H2 := by
  intro h1 h2 h3 E hE hIH
  by_contra hnot
  have hfail : ∀ ε > 0, ∀ M : ℝ, ∃ l > 0, ∃ s : NLSCritical.LocalSchwartzSolution l,
      NLSCritical.energy (s.u 0) ≤ E + ε ∧ M < NLSCritical.L10_local l s.u := by
    intro ε hε M
    by_contra hno
    apply hnot
    refine ⟨ε, hε, M, fun l hl s hs => ?_⟩
    by_contra hgt
    exact hno ⟨l, hl, s, hs, lt_of_not_ge hgt⟩
  have htight := h1 E hE hIH hfail
  obtain ⟨M₀, hM₀, c₀, hc₀, hsol⟩ := h2 E hE htight
  obtain ⟨C, hC, hIM⟩ := h3
  set T : ℝ := (C * M₀ ^ (3 / 2 : ℝ) * (E + 1) ^ (1 / 2 : ℝ) + 1) / c₀
  have hT_pos : 0 < T := by positivity
  obtain ⟨l, hl, s, hsE, hsM, hsL4⟩ := hsol T hT_pos
  have hmass_nn : 0 ≤ ∫ x, ‖s.u 0 x‖ ^ 2 :=
    MeasureTheory.integral_nonneg fun _ => sq_nonneg _
  have henergy_nn : 0 ≤ NLSCritical.energy (s.u 0) :=
    MeasureTheory.integral_nonneg fun _ => by positivity
  have hupper : ∫ t in Set.Icc (-l) l, ∫ x, ‖s.u t x‖ ^ 4 ≤
      C * M₀ ^ (3 / 2 : ℝ) * (E + 1) ^ (1 / 2 : ℝ) := by
    calc ∫ t in Set.Icc (-l) l, ∫ x, ‖s.u t x‖ ^ 4
        ≤ C * (∫ x, ‖s.u 0 x‖ ^ 2) ^ (3 / 2 : ℝ) * (NLSCritical.energy (s.u 0)) ^ (1 / 2 : ℝ) :=
          hIM l hl s
      _ ≤ C * M₀ ^ (3 / 2 : ℝ) * (E + 1) ^ (1 / 2 : ℝ) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hmass_nn hsM (by norm_num)) hC.le)
            (Real.rpow_le_rpow henergy_nn hsE (by norm_num))
            (Real.rpow_nonneg henergy_nn _) (by positivity)
  have hcT : c₀ * T = C * M₀ ^ (3 / 2 : ℝ) * (E + 1) ^ (1 / 2 : ℝ) + 1 := by
    dsimp only [T]; exact mul_div_cancel₀ _ hc₀.ne'
  linarith

end OMA.R_NLSCritical_NLS_apriori_R1_H2_R1
