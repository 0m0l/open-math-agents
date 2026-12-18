import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1
import Mathlib
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Matrix MeasureTheory Set Function
open scoped MeasureTheory Topology BigOperators Classical Matrix.Norms.L2Operator
open Metric Bornology

-- Credit: @JingyuanZhao

/-!
# Four-pillar reduction of wpc-yang-mills-existence-and-mass-gap.R1.H2

Splits the open leaf `R1.H2` (for every simple gauge group `g`, build a
regular Wilson family `C` and a hierarchy `T` with the full `Properties`,
curvature-field content, translation-stress tensor, and a discrete mass
gap) into four independently attackable pillars with the kernel-provable
reassembly `main : H1 -> H2 -> H3 -> H4 -> OMA.R_wpc_yang_mills_existence_and_mass_gap_R1.H2`:

* `H1` the constructible layer: a regular Wilson family exists for every
  simple gauge group;
* `H2` the hierarchy-core pillar: given such a family, obtain a hierarchy
  `T` with the full `T.Properties order` (Wilson convergence, Wightman
  reconstruction, operator-product expansion, non-free short-distance
  test);
* `H3` the field-content pillar: add the curvature-field content
  `HasCurvatureFieldContent` and the translation-stress tensor
  `HasTranslationStressTensor`;
* `H4` the mass-gap pillar: add the discrete spectral gap (the
  energy-momentum projection vanishes below `1/(k+1)` and is non-zero at
  `(m:ℝ)+1`).

Each pillar is strictly easier than the target and is left open, matching
the genuinely open content of the Clay problem. The kernel-closed lemmas
at the end of the file (`nontrivial_lie`, `amplitudePositive`,
`rpow_tendsto_zero`, `within_degenerate`, `mesh_tendsto_zero`,
`smear_prefactor`) are the analytic and structural engines the pillars
rest on: the OPE coefficient-bound decay `r^p -> 0` as `r -> 0+`, the
vacuous `Within` premise for multi-insertion OPE in the regime
`η > 2*M`, the Wilson mesh decay `C.mesh N -> 0`, and the Wilson smear
mesh-prefactor decay `(C.mesh N : ℂ)^(4n) -> 0`.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2

/-- The constructible layer: a regular Wilson family exists for every
    simple gauge group. -/
def H1 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    ∃ C : WilsonFamily g, WilsonRegularity C

/-- The hierarchy-core pillar: given a regular Wilson family, obtain a
    hierarchy `T` with the full `T.Properties order` (Wilson convergence,
    Wightman reconstruction, operator-product expansion, non-free
    short-distance test). -/
def H2 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    (∃ C : WilsonFamily g, WilsonRegularity C) →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C, T.Properties order

/-- The field-content pillar: add the local gauge-invariant
    curvature-polynomial field content and the local stress tensor that
    generates translations by its Ward identity. -/
def H3 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    (∃ C : WilsonFamily g, WilsonRegularity C ∧
      ∃ order : ℕ → ℕ, StrictMono order ∧ ∃ T : Hierarchy C, T.Properties order) →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
        HasTranslationStressTensor T

/-- The mass-gap pillar: add the discrete spectral gap — the positive
    energy-momentum projection vanishes below the gap `1/(k+1)` and is
    non-zero at the finite energy `(m:ℝ)+1`. -/
def H4 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    (∃ C : WilsonFamily g, WilsonRegularity C ∧
      ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
        HasTranslationStressTensor T) →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
        HasTranslationStressTensor T ∧
        ∃ k m : ℕ,
          T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)} = 0 ∧
          T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < (m : ℝ) + 1} ≠ 0

/-- The four pillars reassemble the open leaf `R1.H2` by pure
    composition; provable by the kernel. -/
theorem main : H1 → H2 → H3 → H4 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1.H2 :=
  fun h1 h2 h3 h4 g hn hg => h4 g hn hg (h3 g hn hg (h2 g hn hg (h1 g hn hg)))

--
-- Kernel-closed lemmas: the analytic and structural engines the pillars
-- rest on.
--

/-- A simple gauge group has a non-zero Lie algebra: the commutator
    witness `X` of simplicity is non-zero (if `X = 0` then
    `X*Y - Y*X = 0`, contradicting the nonzero commutator). -/
theorem nontrivial_lie (g : GaugeGroup) (hg : g.IsSimple) : Nontrivial g.lieAlgebra := by
  obtain ⟨X, hx, Y, hy, hcomm⟩ := hg.1
  -- If X were 0, then X*Y - Y*X = 0*Y - Y*0 = 0, contradicting hcomm.
  have hXnz : X ≠ 0 := by
    intro hX0
    have h0 : X * Y - Y * X = 0 := by
      rw [hX0]
      calc
        0 * Y - Y * 0 = 0 * Y - 0 := by rw [mul_zero]
        _ = 0 - 0 := by rw [zero_mul]
        _ = 0 := by rw [sub_self]
    exact hcomm h0
  have hsub : (Subtype.mk X hx : g.lieAlgebra) ≠ 0 := by
    intro h
    rw [Subtype.mk.injEq] at h
    exact hXnz h
  exact ⟨0, Subtype.mk X hx, hsub.symm⟩

/-- The `finrank` of the Lie algebra is positive. -/
example (g : GaugeGroup) (hg : g.IsSimple) : 0 < Module.finrank ℝ g.lieAlgebra := by
  haveI : Nontrivial g.lieAlgebra := nontrivial_lie g hg
  haveI : Module.IsTorsionFree ℝ g.lieAlgebra := by infer_instance
  exact Module.finrank_pos

/-- The `TraceTest` coefficient `3 * finrank(R, lieAlgebra) / pi^4` is
    positive.  This is the `amplitudePositive` conjunct of `T.TraceTest`,
    proved from `g.IsSimple` (a standard linear-algebra fact, not the
    open frontier): the Lie algebra of a simple gauge group is a
    non-zero real subspace, so its `finrank` is at least one. -/
theorem amplitudePositive (g : GaugeGroup) (hg : g.IsSimple) :
    0 < 3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4 := by
  haveI : Nontrivial g.lieAlgebra := nontrivial_lie g hg
  haveI : Module.IsTorsionFree ℝ g.lieAlgebra := by infer_instance
  have hfin : 0 < Module.finrank ℝ g.lieAlgebra := Module.finrank_pos
  have hcast : 0 < (Module.finrank ℝ g.lieAlgebra : ℝ) := Nat.cast_pos.mpr hfin
  have hnum : 0 < 3 * (Module.finrank ℝ g.lieAlgebra : ℝ) := mul_pos (by norm_num) hcast
  have hden : 0 < Real.pi ^ 4 := pow_pos Real.pi_pos 4
  exact div_pos hnum hden

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

/-- Engine:  `r^p -> 0` as `r -> 0+` for `p > 0`.  This is the decay of
    the OPE `coefficients` bound's right-hand side in the positive-
    exponent regime `(j:ℝ) - weight a - ε > 0`.  Pure Mathlib. -/
theorem rpow_tendsto_zero (p : ℝ) (hp : 0 < p) :
    Filter.Tendsto (fun r : ℝ => r ^ p) (𝓝[>] 0) (𝓝 0) := by
  have h0 : (0 : ℝ) ^ p = 0 := Real.zero_rpow hp.ne'
  have hc : Continuous (fun r : ℝ => r ^ p) :=
    Continuous.rpow continuous_id continuous_const (fun _ => Or.inr hp)
  have hf : Filter.Tendsto (fun r : ℝ => r ^ p) (𝓝 0) (𝓝 0) := by
    simpa [h0] using hc.tendsto 0
  exact hf.mono_left (by
    change 𝓝 (0 : ℝ) ⊓ Filter.principal (Ioi (0 : ℝ)) ≤ 𝓝 (0 : ℝ)
    exact inf_le_left)

/-- Structural: for a multi-insertion OPE operator (two insertion points
    in `I`) in the regime `η > 2*M`, the OPE `coefficients` bound's
    premise `Within r M η x o` is *vacuous* for every configuration `x`
    at every positive scale `r`.  The two insertions must lie within
    `M*r` of the centre `o` (triangle: separation `<= 2*M*r`) yet be
    apart by `η*r`; with `η > 2*M` and `r > 0` this is `η*r < 2*M*r`
    against `η*r <= 2*M*r` — impossible.  So the coefficient estimate
    holds *ex falso* in this regime.  Pure norm/linear algebra +
    first-order logic. -/
theorem within_degenerate {I : Type} [Fintype I] (M η : ℝ)
    (h : 2 * M < η) (hd : ∃ i j : I, i ≠ j) :
    ∀ r : ℝ, 0 < r → ∀ (x : I → Spacetime) (o : Spacetime),
      ¬ Hierarchy.Within r M η x o := by
  obtain ⟨i, j, hne⟩ := hd
  intro r hr x o hw
  -- (A) every insertion is within M*r of the centre; (B) distinct ones apart by η*r
  have hsep : η * r ≤ ‖x i - x j‖ := hw.2 i j hne
  have hsum : x i - x j = (x i - o) + (o - x j) := by abel
  have htri : ‖x i - x j‖ ≤ 2 * M * r := by
    calc ‖x i - x j‖ = ‖(x i - o) + (o - x j)‖ := by rw [hsum]
      _ ≤ ‖x i - o‖ + ‖o - x j‖ := norm_add_le _ _
      _ = ‖x i - o‖ + ‖x j - o‖ := by
        rw [show o - x j = -(x j - o) from by abel, norm_neg]
      _ ≤ M * r + M * r := add_le_add (hw.1 i) (hw.1 j)
      _ = 2 * M * r := by ring
  have hcontra : 2 * M * r < η * r := mul_lt_mul_of_pos_right h hr
  have hthis : η * r ≤ 2 * M * r := le_trans hsep htri
  exact lt_irrefl _ (lt_of_lt_of_le hcontra hthis)

/-- `C.mesh N -> 0` as `N -> ∞`.  Since `C.denominator : ℕ -> ℕ+` is
    strictly increasing (`denominatorStrict`), the denominator value
    `(C.denominator N).val` tends to `+∞` in `ℕ` (`StrictMono.tendsto_atTop`);
    lifting to `ℝ` and inverting gives
    `C.mesh N = ((C.denominator N).val : ℝ)⁻¹ -> 0`.  Pure natural-number
    monotonicity + the standard `x -> ∞` implies `x⁻¹ -> 0` inversion; no
    analysis beyond that.  This is the key analytic precondition for the Wilson
    `smear` term `C.smear N p v t = (C.mesh N)^(4n) · (...)` to vanish in the
    mesh-direction of the Wilson convergence pillar `H2`. -/
theorem mesh_tendsto_zero :
    Filter.Tendsto (fun N : ℕ => C.mesh N) Filter.atTop (𝓝 (0 : ℝ)) := by
  -- (1) StrictMono -> atTop: the denominator value tends to +∞ in ℕ.
  have htop := _root_.StrictMono.tendsto_atTop C.denominatorStrict
  -- (2) Lift to ℝ: casting a divergent natural sequence keeps it divergent.
  --     The `show ... : Filter ℝ` pins the instance to ℝ (fixing the meta
  --     that would otherwise leave `Archimedean ?R` unsolved).
  have hcast : Filter.Tendsto (fun N : ℕ => ((C.denominator N).val : ℝ))
      Filter.atTop (Filter.atTop : Filter ℝ) :=
    Filter.Tendsto.comp
      (show Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop (Filter.atTop : Filter ℝ) from
        tendsto_natCast_atTop_atTop)
      htop
  -- (3) Invert: x -> +∞ in ℝ implies x⁻¹ -> 0.
  have hinv : Filter.Tendsto (fun N : ℕ => ((C.denominator N).val : ℝ)⁻¹)
      Filter.atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hcast
  -- (4) By definition, C.mesh N = ((C.denominator N).val : ℝ)⁻¹.
  simpa [WilsonFamily.mesh] using hinv

/-- The Wilson `smear` term is
    `C.smear N p v t = (C.mesh N : ℂ)^(4*n) * (finite sum over the lattice)`
    for `n` insertion labels.  For at least one insertion (`n ≥ 1`), the
    *mesh prefactor* `(C.mesh N : ℂ)^(4*n)` tends to `0` as `N -> ∞`:
    `C.mesh N -> 0` in `ℝ` (`mesh_tendsto_zero` above), the real-to-
    complex embedding is continuous (`Complex.continuous_ofReal`), and
    the `4n`-th power is continuous (`continuous_pow`) with value
    `0^(4n) = 0` (`zero_pow`, since `4n ≠ 0`).  This isolates exactly
    which part of the smear decay is closed: the mesh prefactor.  The
    lattice sum (and hence whether the whole smear converges) remains
    the open Wilson convergence content of the pillar `H2`. -/
theorem smear_prefactor (n : ℕ) (hn : 0 < n) :
    Filter.Tendsto (fun N : ℕ => (C.mesh N : ℂ) ^ (4 * n)) Filter.atTop (𝓝 (0 : ℂ)) := by
  -- (1) real mesh -> 0 (closed above)
  have hmesh : Filter.Tendsto (fun N : ℕ => C.mesh N) Filter.atTop (𝓝 (0 : ℝ)) :=
    mesh_tendsto_zero
  -- (2) the real->complex embedding of the mesh tends to 0 in ℂ
  have hoff : Filter.Tendsto (fun m : ℝ => (m : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    simpa [Complex.ofReal_zero] using Complex.continuous_ofReal.tendsto (0 : ℝ)
  have h1 : Filter.Tendsto (fun N : ℕ => (C.mesh N : ℂ)) Filter.atTop (𝓝 (0 : ℂ)) :=
    Filter.Tendsto.comp hoff hmesh
  -- (3) the 4n-th power is continuous at 0 and maps 0 to 0
  have h4nne : 4 * n ≠ 0 := by
    have hpos : 0 < 4 * n := by
      apply Nat.mul_pos
      · norm_num
      exact hn
    exact Nat.pos_iff_ne_zero.mp hpos
  have hval : (0 : ℂ) ^ (4 * n) = (0 : ℂ) := zero_pow h4nne
  have hpow : Filter.Tendsto (fun z : ℂ => z ^ (4 * n)) (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    simpa [hval] using (continuous_pow (4 * n)).tendsto (0 : ℂ)
  -- (4) compose:  N ↦ (mesh N : ℂ)^(4n)  tends to 0
  exact Filter.Tendsto.comp hpow h1

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2
