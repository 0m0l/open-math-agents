import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

namespace OMA.S_mo_315580

/-- Volume of the unit Euclidean ball `B^n ⊂ ℝ^n`: `π^{n/2} / Γ(n/2 + 1)`. -/
noncomputable def unitBallVol (n : ℕ) : ℝ :=
  (Real.sqrt Real.pi) ^ n / Real.Gamma ((n : ℝ) / 2 + 1)

/-- Surface measure `ω_{n-1} = n · Vol(B^n)` of the unit sphere `S^{n-1} ⊂ ℝ^n`. -/
noncomputable def unitSphereArea (n : ℕ) : ℝ :=
  (n : ℝ) * unitBallVol n

/-- Wodzicki residue `Wres(P) = ∫_{𝕋^n} ∫_{S^{n-1}} σ_{-n}(P)(x, ξ) dσ(ξ) dx` of the
canonical order-`(-n)` elliptic pseudodifferential operator `P = Δ^{-n/2}` on the flat
`n`-torus `𝕋^n = (ℝ / 2πℤ)^n`, whose principal symbol is `‖ξ‖^{-n}` (identically `1` on
`S^{n-1}`). -/
noncomputable def torusWodzickiResidue (n : ℕ) : ℝ :=
  (2 * Real.pi) ^ n * unitSphereArea n

/-- Eigenvalue `‖k‖_2^2` of the flat-torus Laplacian `Δ = -∑ ∂_j^2` on Fourier mode `k ∈ ℤ^n`. -/
def euclidNormSq {n : ℕ} (k : Fin n → ℤ) : ℝ :=
  ∑ i : Fin n, ((k i : ℝ) ^ 2)

/-- Spectral zeta function `Tr(P^s) = ∑_{k ∈ ℤ^n \ {0}} (‖k‖_2^{-n})^s` of `P = Δ^{-n/2}` on
the flat `n`-torus `𝕋^n`. -/
noncomputable def torusPowerZeta (n : ℕ) (s : ℝ) : ℝ :=
  ∑' k : { k : Fin n → ℤ // k ≠ 0 }, (euclidNormSq k.val) ^ (-(n : ℝ) * s / 2)

/-- Regularized zeta function `Tr(P Δ^{-s/2}) = ∑_{k ∈ ℤ^n \ {0}} ‖k‖_2^{-(n+s)}` of
`P = Δ^{-n/2}` on the flat `n`-torus `𝕋^n`. -/
noncomputable def torusLaplacianZeta (n : ℕ) (s : ℝ) : ℝ :=
  ∑' k : { k : Fin n → ℤ // k ≠ 0 }, (euclidNormSq k.val) ^ (-((n : ℝ) + s) / 2)

/-- Logarithmic Cesàro average `(1 / log N) ∑_{j < N} μ_j` defining the Dixmier trace `Tr^+(P)`
for a positive compact operator with singular values `μ : ℕ → ℝ`. -/
noncomputable def dixmierAvg (μ : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ j ∈ Finset.range N, μ j) / Real.log (N : ℝ)

/-- Spectral zeta function `Tr(P^s) = ∑_{j=0}^∞ μ_j^s` of a positive compact operator with
eigenvalue sequence `μ : ℕ → ℝ`. -/
noncomputable def specZeta (μ : ℕ → ℝ) (s : ℝ) : ℝ :=
  ∑' j : ℕ, (μ j) ^ s

/--
Exact determination of the universal constant relating Dixmier traces, Wodzicki residue, and
zeta-function residues on closed `n`-dimensional manifolds (`mo-315580`):

1. **Flat `n`-torus calibration (`n ≥ 1`)**: For `P = Δ^{-n/2}` on `𝕋^n = (ℝ / 2πℤ)^n`,
   - `Res_{s=1} Tr(P^s) = (1 / (n (2π)^n)) · Wres(P) = ω_{n-1} / n`,
   - `Res_{s=0} Tr(P Δ^{-s/2}) = (1 / (2π)^n) · Wres(P) = ω_{n-1}`,
   - `Res_{s=0} Tr(P Δ^{-s/2}) = n · Res_{s=1} Tr(P^s)` with `Wres(P) > 0`, so the two zeta
     residues coincide if and only if `n = 1`, and differ by the exact dimensional factor `n`
     for all `n ≥ 2`.
2. **Connes Tauberian / Dixmier-trace identity**: For any positive spectrum `μ` in `ℒ^{(1,∞)}`
   with `(j + 1) μ_j → L` (`L ≥ 0`), both the Dixmier logarithmic average `dixmierAvg μ N`
   (`N → ∞`) and `(s - 1) · specZeta μ s` (`s → 1^+`) converge to `L`.
3. **Trace properties of `P ↦ Res_{s=1} Tr(P^s)`**: Spectral permutation (unitary) invariance,
   positive 1-homogeneity, and additivity on `ℒ^{(1,∞)}` positive spectra.
4. **Explicit low-dimensional calibrations (`n = 1, 2`)**: On `𝕋^1`, `Wres(P) = 4π` and both
   residues equal `2`; on `𝕋^2`, `Wres(P) = 8π^3`, `Res_{s=1} Tr(P^s) = π`, and
   `Res_{s=0} Tr(P Δ^{-s/2}) = 2π ≠ π`.
-/
theorem main :
    (∀ n : ℕ, 1 ≤ n →
      Filter.Tendsto (fun s : ℝ => (s - 1) * torusPowerZeta n s)
        (nhdsWithin 1 (Set.Ioi 1))
        (nhds (1 / ((n : ℝ) * (2 * Real.pi) ^ n) * torusWodzickiResidue n)) ∧
      Filter.Tendsto (fun s : ℝ => s * torusLaplacianZeta n s)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (1 / (2 * Real.pi) ^ n * torusWodzickiResidue n)) ∧
      1 / (2 * Real.pi) ^ n * torusWodzickiResidue n =
        (n : ℝ) * (1 / ((n : ℝ) * (2 * Real.pi) ^ n) * torusWodzickiResidue n) ∧
      0 < torusWodzickiResidue n ∧
      (1 / (2 * Real.pi) ^ n * torusWodzickiResidue n =
        1 / ((n : ℝ) * (2 * Real.pi) ^ n) * torusWodzickiResidue n ↔ n = 1)) ∧
    (∀ (μ : ℕ → ℝ) (L : ℝ), (∀ j : ℕ, 0 < μ j) → 0 ≤ L →
      Filter.Tendsto (fun j : ℕ => ((j : ℝ) + 1) * μ j) Filter.atTop (nhds L) →
      Filter.Tendsto (dixmierAvg μ) Filter.atTop (nhds L) ∧
      Filter.Tendsto (fun s : ℝ => (s - 1) * specZeta μ s)
        (nhdsWithin 1 (Set.Ioi 1)) (nhds L)) ∧
    ((∀ (μ : ℕ → ℝ) (σ : ℕ ≃ ℕ) (s : ℝ), specZeta (μ ∘ σ) s = specZeta μ s) ∧
     (∀ (μ : ℕ → ℝ) (c L : ℝ), (∀ j : ℕ, 0 ≤ μ j) → 0 < c →
       Filter.Tendsto (fun s : ℝ => (s - 1) * specZeta μ s)
         (nhdsWithin 1 (Set.Ioi 1)) (nhds L) →
       Filter.Tendsto (fun s : ℝ => (s - 1) * specZeta (fun j => c * μ j) s)
         (nhdsWithin 1 (Set.Ioi 1)) (nhds (c * L))) ∧
     (∀ (μ ν : ℕ → ℝ) (L₁ L₂ : ℝ),
       (∀ j : ℕ, 0 < μ j) → (∀ j : ℕ, 0 < ν j) → 0 ≤ L₁ → 0 ≤ L₂ →
       Filter.Tendsto (fun j : ℕ => ((j : ℝ) + 1) * μ j) Filter.atTop (nhds L₁) →
       Filter.Tendsto (fun j : ℕ => ((j : ℝ) + 1) * ν j) Filter.atTop (nhds L₂) →
       Filter.Tendsto (dixmierAvg (fun j => μ j + ν j)) Filter.atTop (nhds (L₁ + L₂)) ∧
       Filter.Tendsto (fun s : ℝ => (s - 1) * specZeta (fun j => μ j + ν j) s)
         (nhdsWithin 1 (Set.Ioi 1)) (nhds (L₁ + L₂)))) ∧
    (torusWodzickiResidue 1 = 4 * Real.pi ∧
     1 / ((1 : ℝ) * (2 * Real.pi) ^ 1) * torusWodzickiResidue 1 = 2 ∧
     1 / (2 * Real.pi) ^ 1 * torusWodzickiResidue 1 = 2 ∧
     torusWodzickiResidue 2 = 8 * Real.pi ^ 3 ∧
     1 / ((2 : ℝ) * (2 * Real.pi) ^ 2) * torusWodzickiResidue 2 = Real.pi ∧
     1 / (2 * Real.pi) ^ 2 * torusWodzickiResidue 2 = 2 * Real.pi) := by
  sorry

end OMA.S_mo_315580
