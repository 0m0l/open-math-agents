-- Credit: @MBimrose
import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R1_H2_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R2.H4.R1.H2.R1.H2.R1
-- of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R2.H4.R1.H2.R1.H2
-- Credit: the merged lemmas `scaled_moments` and `reflected_moment` of step
-- `...H4.R1` are imported and reused here, as is the statement form of the truncation
-- estimate `...H4.R1.H2.R1.H1` (carried as the hypothesis `H2`; that statement is
-- already proved, and it is not the obstruction -- `H1` is).

/-!
# Reduction of `weakBSD.R1.H3.R2.H3.R2.H4.R1.H2.R1.H2`

The target asks: for every error bar `B`, some permitted Mellin moment
`j ≤ finrank ℤ E.Point + log₂ #V` of the parity `e % 2` forced by the reflection law
has a *finite* `L`-coefficient sum that dominates `B j * exp (-(π c m / 2))`.

This file reduces it to two statements and proves the passage:

* `H1` (open): one permitted moment has a non-vanishing logarithmic Mellin moment at
  `s = 1` (the analytic-rank bound `j ≤ rank E + log₂ #V`, some moment nonzero).
* `H2` (already proved upstream as step `...H4.R1.H2.R1.H1`, proved upstream; its statement is restated below and supplied to main as a hypothesis.):
  the finite truncation of that moment differs from the moment itself by a
  geometrically decaying error.

The proof of `main` is new: the reflection law turns `H1` into a non-vanishing
half-line moment (`halfLine_moment_ne_zero`), and then the truncation estimate plus
the geometric decay of both error bars force some finite partial sum to beat `B`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R1_H2_R1_H2_R1

open Filter MeasureTheory Set UpperHalfPlane
open scoped Topology

/-- The open arithmetic-analytic residual: the modular form attached to `E` has a
non-vanishing logarithmic Mellin moment of some order `j` at `s = 1`, of the parity
`e % 2` forced by the reflection law, and of order at most
`finrank ℤ E.Point + log₂ #(Sha divisible by all 2-powers)`.
This is the analytic-rank bound ("some permitted moment of order ≤ rank + log₂ #V
does not vanish"); it is strictly weaker than the target, which additionally demands
that finitely many `L`-coefficients beat every exponentially decaying error bar. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ∀ (c : ℝ) (e : ℕ), 0 < c →
    let F (t : ℝ) := f (ofComplex (Complex.I * ((c*t : ℝ) : ℂ)))
    (∀ t > 0, F t⁻¹ = (-1 : ℂ)^e * ((t : ℂ)^2 * F t)) →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    ∃ j ≤ Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V), j % 2 = e % 2 ∧
      iteratedDeriv j (mellin F) 1 ≠ 0

/-- The exponential truncation estimate for the upper-half Fourier expansion
(restated here, with credit: this is exactly the statement already proved upstream as
step `...H4.R1.H2.R1.H1`; proof files are not importable modules, so `main` takes it as
a hypothesis.  This estimate is not the obstruction -- the obstruction is `H1`).
For a coefficient of index n, use n t ≥ (n + t)/2 on t ≥ 1: splitting 2 n t into n,
t/2, and at least m/2 for n > m bounds the tail by an integrable exponential times
exp(-π c m/2).  Independent of the elliptic curve and of the reflection sign. -/
def H2 : Prop :=
  ∀ (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (c : ℝ), 0 < c →
    let F (t : ℝ) := f (ofComplex (Complex.I * ((c*t : ℝ) : ℂ)))
    let U (j : ℕ) (t : ℝ) := (Real.log t)^j • F t
    let w (j n : ℕ) : ℝ :=
      ∫ t in Ioi (1 : ℝ), (Real.log t)^j * Real.exp (-(2 * Real.pi * c * n * t))
    ∃ B : ℕ → ℝ, (∀ j, 0 ≤ B j) ∧ ∀ j : ℕ, IntegrableOn (U j) (Ioi 1) ∧
      ∀ m : ℕ,
        ‖(∫ t in Ioi (1 : ℝ), U j t) -
          ∑ n ∈ Finset.range m, (qExpansion 1 f).coeff (n + 1) * (w j (n + 1) : ℂ)‖ ≤
          B j * Real.exp (-(Real.pi * c * m / 2))

/-- Bridge: a non-zero derivative of the Mellin transform at `s = 1` forces the
moment over the half line `t > 1` to be non-zero (via the reflection law, which
doubles the half-line moment to the whole half-line `t > 0`). -/
lemma halfLine_moment_ne_zero {N : ℕ} [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    {c : ℝ} (hc : 0 < c) {e j : ℕ} (hpar : j % 2 = e % 2)
    (hrefl : ∀ t > 0, (fun t : ℝ => f (ofComplex (Complex.I * ((c*t : ℝ) : ℂ)))) t⁻¹ =
      (-1 : ℂ)^e * ((t : ℂ)^2 * (fun t : ℝ => f (ofComplex (Complex.I * ((c*t : ℝ) : ℂ)))) t))
    (hM : iteratedDeriv j
      (mellin (fun t : ℝ => f (ofComplex (Complex.I * ((c*t : ℝ) : ℂ))))) 1 ≠ 0) :
    (∫ t in Ioi (1 : ℝ),
      (Real.log t)^j • f (ofComplex (Complex.I * ((c*t : ℝ) : ℂ)))) ≠ 0 := by
  obtain ⟨hi, hd⟩ :=
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R1.scaled_moments f hc j
  have hre : _ := OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R1.reflected_moment hrefl hpar hi
  intro h
  rw [hd, hre, h, mul_zero] at hM
  exact hM rfl

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R1_H2_R1.H2 := by
  intro h1 h2 E hE N hN f hf c e hc F he V w B hB
  obtain ⟨j, hj, hpar, hM⟩ := h1 E N f hf c e hc he
  obtain ⟨B', hB'0, htr⟩ := h2 N f c hc
  -- the permitted moment does not vanish
  have hne : (∫ t in Ioi (1 : ℝ), (Real.log t)^j • F t) ≠ 0 :=
    halfLine_moment_ne_zero f hc hpar he hM
  -- both error bars die geometrically in the cutoff
  let r : ℝ := Real.exp (-(Real.pi * c / 2))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, hc])
  have hpow : Tendsto (fun m : ℕ => r ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have hre : ∀ m : ℕ, r ^ m = Real.exp (-(Real.pi * c * (m:ℝ) / 2)) := by
    intro m
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hLpos : 0 < ‖(∫ t in Ioi (1 : ℝ), (Real.log t)^j • F t)‖ :=
    norm_pos_iff.mpr hne
  have hev (β : ℝ) :
      ∀ᶠ m : ℕ in atTop, β * Real.exp (-(Real.pi * c * (m:ℝ) / 2)) <
        ‖(∫ t in Ioi (1 : ℝ), (Real.log t)^j • F t)‖ / 2 := by
    have ht : Tendsto (fun m : ℕ => β * r ^ m) atTop (𝓝 0) := by
      simpa using hpow.const_mul β
    have := (tendsto_order.1 ht).2 (‖(∫ t in Ioi (1 : ℝ), (Real.log t)^j • F t)‖ / 2)
      (show (0:ℝ) < ‖(∫ t in Ioi (1 : ℝ), (Real.log t)^j • F t)‖ / 2 by linarith)
    filter_upwards [this] with m hm
    rwa [hre m] at hm
  obtain ⟨M, hMall⟩ := eventually_atTop.1 ((hev (B j)).and (hev (B' j)))
  obtain ⟨hM1, hM2⟩ := hMall M le_rfl
  refine ⟨j, hj, hpar, M, ?_⟩
  -- unfold the two local `let`s of the target statement once and for all
  have hw : ∀ j n : ℕ, w j n =
      ∫ t in Ioi (1 : ℝ), (Real.log t)^j * Real.exp (-(2 * Real.pi * c * n * t)) :=
    fun j n => rfl
  have hF : ∀ t : ℝ, F t = f (ofComplex (Complex.I * ((c*t : ℝ) : ℂ))) := fun t => rfl
  -- the truncation estimate at the cutoff `M`, and the reverse triangle inequality
  set S : ℂ := ∑ n ∈ Finset.range M,
    (qExpansion 1 f).coeff (n+1) * (w j (n+1) : ℂ) with hSdef
  have hIle : ‖(∫ t in Ioi (1 : ℝ), (Real.log t)^j • F t) - S‖ ≤
      B' j * Real.exp (-(Real.pi * c * (M:ℝ) / 2)) := by
    simp only [hSdef, hw, hF]
    exact (htr j).2 M
  have hsplit : ‖(∫ t in Ioi (1 : ℝ), (Real.log t)^j • F t)‖ ≤
      ‖(∫ t in Ioi (1 : ℝ), (Real.log t)^j • F t) - S‖ + ‖S‖ := by
    have h := norm_add_le ((∫ t in Ioi (1 : ℝ), (Real.log t)^j • F t) - S) S
    simpa using h
  have hkey : B j * Real.exp (-(Real.pi * c * (M:ℝ) / 2)) < ‖S‖ := by
    linarith
  -- replace the `q`-expansion coefficients by the `L`-function coefficients
  have hsum : (∑ n ∈ Finset.range M, (E.LFunction (n+1) : ℂ) * (w j (n+1) : ℂ)) = S := by
    simp only [hSdef, hw]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hf (n+1) (Nat.succ_le_succ (Nat.zero_le n))]
  exact hsum ▸ hkey

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R1_H2_R1_H2_R1
