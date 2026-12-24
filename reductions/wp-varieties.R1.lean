import OMAStatements.S_wp_varieties

/-!
# Polynomial-Germ and Taylor-Order Reduction of the Zariski Multiplicity Question

Reduces the negative Zariski multiplicity statement (`¬ MultiplicityIsTopological`, asserting the
existence of ambiently topologically equivalent reduced complex hypersurface germs with distinct
multiplicities) to two algebraic-geometric components:
- `H1`: every nonzero squarefree complex polynomial `P ∈ ℂ[X₀, …, X_{n-1}]` vanishing at the origin
  defines a reduced holomorphic germ at `0` (`ReducedAtOrigin (fun z => MvPolynomial.eval z P)`),
  reflecting the formal regularity of `ℂ[X]_(0) → ℂ{X}`.
- `H2`: existence of a dimension `n ≥ 3`, an order threshold `d : ℕ`, and two nonzero squarefree
  polynomials `P, Q ∈ ℂ[X₀, …, X_{n-1}]` vanishing at `0` that are ambiently topologically
  equivalent near `0`, with `iteratedFDeriv ℂ d (eval · P) 0 ≠ 0` while all Fréchet derivatives
  of `eval · Q` of order `≤ d` vanish at `0`.

In `main`, proves unconditionally from `AnalyticAt` and Taylor-series expansion (`HasFPowerSeriesAt`)
that any analytic germ not locally identically zero at `0` has a nonempty set of nonvanishing
iterated Fréchet derivatives, yielding `multiplicity f ≤ d < multiplicity g` and hence
`multiplicity f ≠ multiplicity g`.
-/

namespace OMA.R_wp_varieties_R1

open Filter OMA.S_wp_varieties
open scoped Topology

private lemma exists_iteratedFDeriv_ne_zero_of_analyticAt {n : ℕ} {g : Space n → ℂ}
    (hg : AnalyticAt ℂ g 0) (hneq : ¬ ∀ᶠ z in 𝓝 0, g z = 0) :
    ∃ m : ℕ, iteratedFDeriv ℂ m g 0 ≠ 0 := by
  by_contra hall
  push Not at hall
  obtain ⟨p, hp⟩ := hg
  obtain ⟨r, hr⟩ := hp
  have hp0 : ∀ k : ℕ, ∀ v : Space n, p k (fun _ => v) = 0 := by
    intro k v
    have hfac := hr.factorial_smul v k
    rw [hall k] at hfac
    have hzero : (k.factorial : ℂ) • p k (fun _ => v) = 0 := by
      simpa using hfac
    have hfac_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    exact (smul_eq_zero.mp hzero).resolve_left hfac_ne
  apply hneq
  have hmem : Metric.eball (0 : Space n) r ∈ 𝓝 (0 : Space n) := Metric.eball_mem_nhds 0 hr.r_pos
  filter_upwards [hmem] with z hz
  have hsum := hr.hasSum (y := z) (by simpa using hz)
  have hsum0 : HasSum (fun k : ℕ => p k (fun _ => z)) 0 := by
    convert hasSum_zero using 1
    ext k
    exact hp0 k z
  simpa using hsum.unique hsum0

/-- Every nonzero squarefree complex polynomial vanishing at `0` defines a reduced holomorphic germ
at the origin. -/
def H1 : Prop :=
  ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℂ), 1 ≤ n → P ≠ 0 → Squarefree P →
    MvPolynomial.eval 0 P = 0 →
    ReducedAtOrigin (fun z : Space n => MvPolynomial.eval z P)

/-- Existence of ambiently topologically equivalent nonzero squarefree complex polynomials vanishing
at `0` in dimension `n ≥ 3` whose Taylor vanishing orders at `0` are separated by some `d : ℕ`. -/
def H2 : Prop :=
  ∃ (n : ℕ) (d : ℕ) (P Q : MvPolynomial (Fin n) ℂ),
    3 ≤ n ∧ P ≠ 0 ∧ Q ≠ 0 ∧ Squarefree P ∧ Squarefree Q ∧
    MvPolynomial.eval 0 P = 0 ∧ MvPolynomial.eval 0 Q = 0 ∧
    AmbientEquivalent (fun z : Space n => MvPolynomial.eval z P)
      (fun z : Space n => MvPolynomial.eval z Q) ∧
    iteratedFDeriv ℂ d (fun z : Space n => MvPolynomial.eval z P) 0 ≠ 0 ∧
    ∀ k : ℕ, k ≤ d → iteratedFDeriv ℂ k (fun z : Space n => MvPolynomial.eval z Q) 0 = 0

theorem main : H1 → H2 → type_of% @OMA.S_wp_varieties.main := by
  intro h1 h2 htop
  obtain ⟨n, d, P, Q, hn3, hPne, hQne, hPsq, hQsq, hP0, hQ0, hamb, hf_ne, hg_zero⟩ := h2
  have hn1 : 1 ≤ n := by omega
  let f : Space n → ℂ := fun z => MvPolynomial.eval z P
  let g : Space n → ℂ := fun z => MvPolynomial.eval z Q
  have hRedf : ReducedAtOrigin f := h1 n P hn1 hPne hPsq hP0
  have hRedg : ReducedAtOrigin g := h1 n Q hn1 hQne hQsq hQ0
  have hmult_eq : S_wp_varieties.multiplicity f = S_wp_varieties.multiplicity g :=
    htop n f g hn1 hRedf hRedg hamb
  have hmf_le : S_wp_varieties.multiplicity f ≤ d := Nat.sInf_le hf_ne
  have hg_nonempty : {k : ℕ | iteratedFDeriv ℂ k g 0 ≠ 0}.Nonempty :=
    exists_iteratedFDeriv_ne_zero_of_analyticAt hRedg.1 hRedg.2.2.1
  have hmg_gt : d + 1 ≤ S_wp_varieties.multiplicity g := by
    apply le_csInf hg_nonempty
    intro k hk
    by_contra hlt
    have hle : k ≤ d := by omega
    exact hk (hg_zero k hle)
  omega

end OMA.R_wp_varieties_R1
