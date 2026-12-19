import OMAStatements.S_mo_436946
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.PowerSeries.Inverse

namespace Mathoverflow436946

/-- In a topological commutative ring `A`, `A₀` is an open ring of definition with ideal of
definition `I` if `A` is a topological ring, `A₀` is open in `A`, and the subspace topology on
`A₀` is the `I`-adic topology (without yet requiring `I` to be finitely generated). -/
def IsRingOfDefinitionWithIdeal (A : Type*) [CommRing A] [τ : TopologicalSpace A]
    (A₀ : Subring A) (I : Ideal A₀) : Prop :=
  IsTopologicalRing A ∧ IsOpen (A₀ : Set A) ∧ @IsAdic A₀ _ (τ.induced A₀.subtype) I

/-- A topological commutative ring `A` is a Huber (or `f`-adic) ring if it is a topological ring
possessing an open subring `A₀` (a ring of definition) whose subspace topology is `I`-adic for a
finitely generated ideal `I` of `A₀` (an ideal of definition). -/
def IsHuberRing (A : Type*) [CommRing A] [τ : TopologicalSpace A] : Prop :=
  IsTopologicalRing A ∧
    ∃ (A₀ : Subring A) (I : Ideal A₀),
      IsOpen (A₀ : Set A) ∧ I.FG ∧ @IsAdic A₀ _ (τ.induced A₀.subtype) I

/-- A topological commutative ring `A` is a Tate ring if it is a Huber ring containing a
topologically nilpotent unit (a pseudo-uniformizer). -/
def IsTateRing (A : Type*) [CommRing A] [TopologicalSpace A] : Prop :=
  IsHuberRing A ∧ ∃ u : Aˣ, IsTopologicallyNilpotent (u : A)

/-- A topological commutative ring `A` is linearly adic if it has an open subring `A₀` carrying
the `I`-adic topology for some (not necessarily finitely generated) ideal `I` of `A₀`. -/
def IsLinearlyAdicRing (A : Type*) [CommRing A] [τ : TopologicalSpace A] : Prop :=
  IsTopologicalRing A ∧
    ∃ (A₀ : Subring A) (I : Ideal A₀),
      IsOpen (A₀ : Set A) ∧ @IsAdic A₀ _ (τ.induced A₀.subtype) I

/-- A uniform structure `u` on a commutative ring `A` defines a complete separated Huber ring
(following the convention of Huber and Scholze-Weinstein that complete Huber rings are both
complete and Hausdorff) if `u` is a complete Hausdorff additive-group uniformity whose topology
makes `A` a Huber ring. -/
def IsCompleteHuberUniformity {A : Type*} [CommRing A] (u : UniformSpace A) : Prop :=
  @IsUniformAddGroup A u _ ∧
    @CompleteSpace A u ∧
    @T2Space A u.toTopologicalSpace ∧
    @IsHuberRing A _ u.toTopologicalSpace

/-- A uniform structure `u` on a commutative ring `A` defines a complete separated linearly adic
ring if `u` is a complete Hausdorff additive-group uniformity whose topology makes `A` linearly
adic. -/
def IsCompleteLinearlyAdicUniformity {A : Type*} [CommRing A] (u : UniformSpace A) : Prop :=
  @IsUniformAddGroup A u _ ∧
    @CompleteSpace A u ∧
    @T2Space A u.toTopologicalSpace ∧
    @IsLinearlyAdicRing A _ u.toTopologicalSpace

/-- The degree-`< N` polynomial partial sum `∑_{k < N} f_k X^k` of a formal power series `f`. -/
noncomputable def polyPartialSum {R : Type*} [CommRing R] (f : PowerSeries R) (N : ℕ) :
    PowerSeries R :=
  ∑ k ∈ Finset.range N, PowerSeries.monomial k (PowerSeries.coeff k f)

/-- Unified Boolean existence predicate on `ℚ_p[[X]]` testing whether there exists a Huber ring
uniformity satisfying each enabled requirement among completeness, Hausdorffness, continuity of
`PowerSeries.C : ℚ_p →+* ℚ_p[[X]]`, and topological nilpotence of `PowerSeries.X`. -/
def HasHuberAxioms (p : ℕ) [Fact p.Prime]
    (reqComplete reqT2 reqContC reqNilpX : Bool) : Prop :=
  ∃ u : UniformSpace (PowerSeries ℚ_[p]),
    @IsUniformAddGroup (PowerSeries ℚ_[p]) u _ ∧
    @IsHuberRing (PowerSeries ℚ_[p]) _ u.toTopologicalSpace ∧
    (reqComplete = true → @CompleteSpace (PowerSeries ℚ_[p]) u) ∧
    (reqT2 = true → @T2Space (PowerSeries ℚ_[p]) u.toTopologicalSpace) ∧
    (reqContC = true →
      @Continuous ℚ_[p] (PowerSeries ℚ_[p]) inferInstance u.toTopologicalSpace
        (PowerSeries.C : ℚ_[p] →+* PowerSeries ℚ_[p])) ∧
    (reqNilpX = true →
      @IsTopologicallyNilpotent (PowerSeries ℚ_[p]) _ u.toTopologicalSpace PowerSeries.X)

/-- The subring `ℤ_p + X ℚ_p[[X]] = {f ∈ ℚ_p[[X]] | ‖constantCoeff f‖ ≤ 1}` of formal power
series with integral constant term, serving as an open ring of definition for the complete
non-Hausdorff Tate topology on `ℚ_p[[X]]`. -/
noncomputable def constIntRingOfDef (p : ℕ) [Fact p.Prime] : Subring (PowerSeries ℚ_[p]) where
  carrier := {f | ‖PowerSeries.constantCoeff f‖ ≤ 1}
  mul_mem' {f g} hf hg :=
    ((congrArg norm (map_mul PowerSeries.constantCoeff f g)).trans
      (norm_mul _ _)).trans_le (mul_le_one₀ hf (norm_nonneg _) hg)
  one_mem' := ((congrArg norm (map_one PowerSeries.constantCoeff)).trans norm_one).le
  add_mem' {f g} hf hg :=
    (congrArg norm (map_add PowerSeries.constantCoeff f g)).trans_le
      ((Padic.nonarchimedean _ _).trans (max_le hf hg))
  zero_mem' :=
    ((congrArg norm (map_zero PowerSeries.constantCoeff)).trans norm_zero).trans_le zero_le_one
  neg_mem' {f} hf :=
    ((congrArg norm (map_neg PowerSeries.constantCoeff f)).trans (norm_neg _)).trans_le hf

/-- The integral formal power series subring `ℤ_p[[X]] = {f ∈ ℚ_p[[X]] | ∀ n, ‖coeff n f‖ ≤ 1}`
embedded inside `ℚ_p[[X]]`. -/
noncomputable def intPowerSeriesSubring (p : ℕ) [Fact p.Prime] : Subring (PowerSeries ℚ_[p]) where
  carrier := {f | ∀ n : ℕ, ‖PowerSeries.coeff n f‖ ≤ 1}
  mul_mem' {f g} hf hg n :=
    (congrArg norm (PowerSeries.coeff_mul n f g)).trans_le
      (Finset.sum_induction _ (fun x : ℚ_[p] => ‖x‖ ≤ 1)
        (fun a b ha hb => (Padic.nonarchimedean a b).trans (max_le ha hb))
        (norm_zero.trans_le zero_le_one)
        (fun ij _ => (norm_mul _ _).trans_le (mul_le_one₀ (hf ij.1) (norm_nonneg _) (hg ij.2))))
  one_mem' n :=
    (congrArg norm (PowerSeries.coeff_one n (R := ℚ_[p]))).trans_le
      (if h : n = 0 then (congrArg norm (if_pos h)).trans_le norm_one.le
       else (congrArg norm (if_neg h)).trans_le (norm_zero.trans_le zero_le_one))
  add_mem' {f g} hf hg n :=
    (congrArg norm (map_add (PowerSeries.coeff n) f g)).trans_le
      ((Padic.nonarchimedean _ _).trans (max_le (hf n) (hg n)))
  zero_mem' n :=
    ((congrArg norm (map_zero (PowerSeries.coeff n))).trans norm_zero).trans_le zero_le_one
  neg_mem' {f} hf n :=
    ((congrArg norm (map_neg (PowerSeries.coeff n) f)).trans (norm_neg _)).trans_le (hf n)

/-- The bounded-coefficient power series subring
`ℤ_p[[X]][1/p] = {f ∈ ℚ_p[[X]] | ∃ B ≥ 0, ∀ n, ‖coeff n f‖ ≤ B}` inside `ℚ_p[[X]]`. -/
noncomputable def boundedPowerSeriesSubring (p : ℕ) [Fact p.Prime] :
    Subring (PowerSeries ℚ_[p]) where
  carrier := {f | ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ‖PowerSeries.coeff n f‖ ≤ B}
  mul_mem' {f g} := fun ⟨Bf, hBf0, hBf⟩ ⟨Bg, hBg0, hBg⟩ =>
    ⟨Bf * Bg, mul_nonneg hBf0 hBg0, fun n =>
      (congrArg norm (PowerSeries.coeff_mul n f g)).trans_le
        (Finset.sum_induction _ (fun x : ℚ_[p] => ‖x‖ ≤ Bf * Bg)
          (fun a b ha hb => (Padic.nonarchimedean a b).trans (max_le ha hb))
          (norm_zero.trans_le (mul_nonneg hBf0 hBg0))
          (fun ij _ => (norm_mul _ _).trans_le
            (mul_le_mul (hBf ij.1) (hBg ij.2) (norm_nonneg _) hBf0)))⟩
  one_mem' := ⟨1, zero_le_one, (intPowerSeriesSubring p).one_mem⟩
  add_mem' {f g} := fun ⟨Bf, hBf0, hBf⟩ ⟨Bg, _, hBg⟩ =>
    ⟨max Bf Bg, le_max_of_le_left hBf0, fun n =>
      (congrArg norm (map_add (PowerSeries.coeff n) f g)).trans_le
        ((Padic.nonarchimedean _ _).trans (max_le_max (hBf n) (hBg n)))⟩
  zero_mem' := ⟨0, le_rfl, fun n =>
    ((congrArg norm (map_zero (PowerSeries.coeff n))).trans norm_zero).le⟩
  neg_mem' {f} := fun ⟨Bf, hBf0, hBf⟩ =>
    ⟨Bf, hBf0, fun n =>
      ((congrArg norm (map_neg (PowerSeries.coeff n) f)).trans (norm_neg _)).trans_le (hBf n)⟩

/-- Coefficient-decay predicate on `ℚ_p[[X]]`: for `m = 0`, `‖coeff n f‖ → 0` as `n → ∞`
(cutting out the Tate algebra `ℚ_p⟨X⟩`); for `m ≥ 1`, `‖coeff n f‖ ^ m * (p⁻¹) ^ n → 0` as
`n → ∞` (cutting out the closed-disc affinoid subring `ℚ_p⟨X, X^m / p⟩` of radius `p ^ (-1/m)`). -/
def HasWeightedCoeffDecay (p : ℕ) [Fact p.Prime] (m : ℕ) (f : PowerSeries ℚ_[p]) : Prop :=
  Filter.Tendsto
    (fun n : ℕ =>
      if m = 0 then ‖PowerSeries.coeff n f‖
      else ‖PowerSeries.coeff n f‖ ^ m * ((p : ℝ)⁻¹) ^ n)
    Filter.atTop (nhds 0)

private lemma hasWeightedCoeffDecay_iff_rpow {p : ℕ} [hp : Fact p.Prime] (m : ℕ)
    (f : PowerSeries ℚ_[p]) :
    HasWeightedCoeffDecay p m f ↔
      Filter.Tendsto
        (fun n : ℕ => ‖PowerSeries.coeff n f‖ * (p : ℝ) ^ (-(n : ℝ) / (m : ℝ)))
        Filter.atTop (nhds 0) := by
  by_cases hm : m = 0
  · subst hm
    simp [HasWeightedCoeffDecay]
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
    have hpow_eq : ∀ n : ℕ,
        (‖PowerSeries.coeff n f‖ * (p : ℝ) ^ (-(n : ℝ) / (m : ℝ))) ^ m =
          ‖PowerSeries.coeff n f‖ ^ m * ((p : ℝ)⁻¹) ^ n := fun n => by
      rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ _) m, ← Real.rpow_mul hp_pos.le,
        div_mul_cancel₀ _ hm_pos.ne', Real.rpow_neg hp_pos.le, Real.rpow_natCast, inv_pow]
    simp only [HasWeightedCoeffDecay, if_neg hm, ← hpow_eq]
    constructor
    · intro h
      have hcont : Filter.Tendsto (fun x : ℝ => x ^ ((1 : ℝ) / (m : ℝ))) (nhds 0) (nhds 0) := by
        simpa [one_div, inv_pos.mpr hm_pos, hm_pos.ne'] using
          (Real.continuous_rpow_const (one_div_nonneg.mpr hm_pos.le)).tendsto (0 : ℝ)
      refine (hcont.comp h).congr fun n => ?_
      dsimp only [Function.comp_apply]
      have hnn : 0 ≤ ‖PowerSeries.coeff n f‖ * (p : ℝ) ^ (-(n : ℝ) / (m : ℝ)) :=
        mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hp_pos.le _)
      rw [← Real.rpow_natCast _ m, ← Real.rpow_mul hnn, mul_one_div_cancel hm_pos.ne',
        Real.rpow_one]
    · intro h
      have h0 : ((0 : ℝ) ^ m) = 0 := zero_pow hm
      exact h0 ▸ h.pow m

private lemma weightedCoeff_nonneg {p : ℕ} [Fact p.Prime] (m : ℕ)
    (f : PowerSeries ℚ_[p]) (n : ℕ) :
    0 ≤ ‖PowerSeries.coeff n f‖ * (p : ℝ) ^ (-(n : ℝ) / (m : ℝ)) :=
  mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg p) _)

private lemma weightedCoeff_bdd {p : ℕ} [Fact p.Prime] {m : ℕ} {f : PowerSeries ℚ_[p]}
    (hf : HasWeightedCoeffDecay p m f) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ n : ℕ, ‖PowerSeries.coeff n f‖ * (p : ℝ) ^ (-(n : ℝ) / (m : ℝ)) ≤ B := by
  have hf' := (hasWeightedCoeffDecay_iff_rpow m f).mp hf
  rcases Filter.eventually_atTop.mp (hf'.eventually (gt_mem_nhds zero_lt_one)) with ⟨N, hN⟩
  let w : ℕ → ℝ := fun n => ‖PowerSeries.coeff n f‖ * (p : ℝ) ^ (-(n : ℝ) / (m : ℝ))
  let S : Finset ℝ := insert (1 : ℝ) ((Finset.range N).image w)
  let B : ℝ := S.max' (Finset.insert_nonempty _ _)
  refine ⟨B, le_trans zero_le_one (Finset.le_max' S 1 (Finset.mem_insert_self _ _)), fun n => ?_⟩
  by_cases hn : n < N
  · exact Finset.le_max' S (w n)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem w (Finset.mem_range.mpr hn)))
  · exact le_trans (hN n (Nat.le_of_not_lt hn)).le
      (Finset.le_max' S 1 (Finset.mem_insert_self _ _))

/-- `HasWeightedCoeffDecay p m` contains `0`, `1`, and is closed under negation, addition, and
multiplication, so that `{f | HasWeightedCoeffDecay p m f}` is a subring of `ℚ_p[[X]]` for every
`m : ℕ` (both `m = 0`, giving `ℚ_p⟨X⟩`, and `m ≥ 1`, giving `ℚ_p⟨X, X^m / p⟩`). -/
theorem hasWeightedCoeffDecay_subring_closure (p : ℕ) [hp : Fact p.Prime] (m : ℕ) :
    HasWeightedCoeffDecay p m 0 ∧
    HasWeightedCoeffDecay p m 1 ∧
    (∀ {f : PowerSeries ℚ_[p]}, HasWeightedCoeffDecay p m f → HasWeightedCoeffDecay p m (-f)) ∧
    (∀ {f g : PowerSeries ℚ_[p]}, HasWeightedCoeffDecay p m f → HasWeightedCoeffDecay p m g →
      HasWeightedCoeffDecay p m (f + g)) ∧
    (∀ {f g : PowerSeries ℚ_[p]}, HasWeightedCoeffDecay p m f → HasWeightedCoeffDecay p m g →
      HasWeightedCoeffDecay p m (f * g)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hasWeightedCoeffDecay_iff_rpow]
    simp
  · rw [hasWeightedCoeffDecay_iff_rpow]
    refine (tendsto_const_nhds (x := (0 : ℝ)) (f := Filter.atTop)).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hne : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
    rw [PowerSeries.coeff_one, if_neg hne, norm_zero, zero_mul]
  · intro f hf
    rw [hasWeightedCoeffDecay_iff_rpow] at hf ⊢
    simpa only [map_neg, norm_neg] using hf
  · intro f g hf hg
    have hf' := (hasWeightedCoeffDecay_iff_rpow m f).mp hf
    have hg' := (hasWeightedCoeffDecay_iff_rpow m g).mp hg
    rw [hasWeightedCoeffDecay_iff_rpow]
    refine squeeze_zero (weightedCoeff_nonneg m (f + g)) (fun n => ?_)
      (by simpa using hf'.max hg')
    have hr : 0 ≤ (p : ℝ) ^ (-(n : ℝ) / (m : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg p) _
    calc ‖PowerSeries.coeff n (f + g)‖ * (p : ℝ) ^ (-(n : ℝ) / (m : ℝ))
        ≤ max ‖PowerSeries.coeff n f‖ ‖PowerSeries.coeff n g‖ *
            (p : ℝ) ^ (-(n : ℝ) / (m : ℝ)) := by
          rw [map_add]
          exact mul_le_mul_of_nonneg_right (Padic.nonarchimedean _ _) hr
      _ = max (‖PowerSeries.coeff n f‖ * (p : ℝ) ^ (-(n : ℝ) / (m : ℝ)))
            (‖PowerSeries.coeff n g‖ * (p : ℝ) ^ (-(n : ℝ) / (m : ℝ))) :=
          max_mul_of_nonneg _ _ hr
  · intro f g hf hg
    rcases weightedCoeff_bdd hf with ⟨Bf, hBf0, hBf⟩
    rcases weightedCoeff_bdd hg with ⟨Bg, hBg0, hBg⟩
    have hf' := (hasWeightedCoeffDecay_iff_rpow m f).mp hf
    have hg' := (hasWeightedCoeffDecay_iff_rpow m g).mp hg
    rw [hasWeightedCoeffDecay_iff_rpow, Metric.tendsto_atTop]
    intro ε hε
    have hεf : 0 < ε / (Bg + 1) := div_pos hε (by linarith)
    have hεg : 0 < ε / (Bf + 1) := div_pos hε (by linarith)
    rcases Metric.tendsto_atTop.mp hf' (ε / (Bg + 1)) hεf with ⟨Nf, hNf⟩
    rcases Metric.tendsto_atTop.mp hg' (ε / (Bf + 1)) hεg with ⟨Ng, hNg⟩
    refine ⟨Nf + Ng, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (weightedCoeff_nonneg m (f * g) n)]
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
    have hbound : ‖PowerSeries.coeff n (f * g)‖ * (p : ℝ) ^ (-(n : ℝ) / (m : ℝ)) ≤
        max (ε / (Bg + 1) * Bg) (Bf * (ε / (Bf + 1))) := by
      have hmax_nn : 0 ≤ max (ε / (Bg + 1) * Bg) (Bf * (ε / (Bf + 1))) :=
        le_max_of_le_left (mul_nonneg hεf.le hBg0)
      have hr_pos : 0 < (p : ℝ) ^ (-(n : ℝ) / (m : ℝ)) := Real.rpow_pos_of_pos hp_pos _
      rw [← le_div_iff₀ hr_pos, PowerSeries.coeff_mul]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (div_nonneg hmax_nn hr_pos.le) fun ij hij => ?_
      rw [le_div_iff₀ hr_pos, norm_mul]
      have hsum : (ij.1 : ℝ) + (ij.2 : ℝ) = (n : ℝ) := by
        exact_mod_cast Finset.mem_antidiagonal.mp hij
      have hexp : -(n : ℝ) / (m : ℝ) = -(ij.1 : ℝ) / (m : ℝ) + -(ij.2 : ℝ) / (m : ℝ) := by
        rw [← hsum]; ring
      have hprod :
          ‖PowerSeries.coeff ij.1 f‖ * ‖PowerSeries.coeff ij.2 g‖ *
            (p : ℝ) ^ (-(n : ℝ) / (m : ℝ)) =
          (‖PowerSeries.coeff ij.1 f‖ * (p : ℝ) ^ (-(ij.1 : ℝ) / (m : ℝ))) *
            (‖PowerSeries.coeff ij.2 g‖ * (p : ℝ) ^ (-(ij.2 : ℝ) / (m : ℝ))) := by
        rw [hexp, Real.rpow_add hp_pos]; ring
      rw [hprod]
      by_cases hi : Nf ≤ ij.1
      · have hfi : ‖PowerSeries.coeff ij.1 f‖ * (p : ℝ) ^ (-(ij.1 : ℝ) / (m : ℝ)) ≤
            ε / (Bg + 1) := by
          have h := (hNf ij.1 hi).le
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg (weightedCoeff_nonneg m f ij.1)] at h
        exact le_trans
          (mul_le_mul hfi (hBg ij.2) (weightedCoeff_nonneg m g ij.2) hεf.le)
          (le_max_left _ _)
      · have hj : Ng ≤ ij.2 := by
          have hij_eq : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
          omega
        have hgj : ‖PowerSeries.coeff ij.2 g‖ * (p : ℝ) ^ (-(ij.2 : ℝ) / (m : ℝ)) ≤
            ε / (Bf + 1) := by
          have h := (hNg ij.2 hj).le
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg (weightedCoeff_nonneg m g ij.2)] at h
        exact le_trans
          (mul_le_mul (hBf ij.1) hgj (weightedCoeff_nonneg m g ij.2) hBf0)
          (le_max_right _ _)
    refine lt_of_le_of_lt hbound (max_lt ?_ ?_)
    · rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    · rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith

/-- The Tate algebra `ℚ_p⟨X⟩ = {f ∈ ℚ_p[[X]] | ‖coeff n f‖ → 0}` of strictly convergent power
series on the closed unit disc, realized as a subring of `ℚ_p[[X]]`. -/
noncomputable def tatePowerSeriesSubring (p : ℕ) [Fact p.Prime] : Subring (PowerSeries ℚ_[p]) where
  carrier := {f | HasWeightedCoeffDecay p 0 f}
  mul_mem' hf hg := (hasWeightedCoeffDecay_subring_closure p 0).2.2.2.2 hf hg
  one_mem' := (hasWeightedCoeffDecay_subring_closure p 0).2.1
  add_mem' hf hg := (hasWeightedCoeffDecay_subring_closure p 0).2.2.2.1 hf hg
  zero_mem' := (hasWeightedCoeffDecay_subring_closure p 0).1
  neg_mem' hf := (hasWeightedCoeffDecay_subring_closure p 0).2.2.1 hf

/-- The integral Tate algebra `ℤ_p⟨X⟩ = ℤ_p[[X]] ∩ ℚ_p⟨X⟩` of restricted integral power series,
realized as a subring of `ℚ_p[[X]]`. -/
noncomputable def tateIntSubring (p : ℕ) [Fact p.Prime] : Subring (PowerSeries ℚ_[p]) :=
  intPowerSeriesSubring p ⊓ tatePowerSeriesSubring p

/-- For `m ≥ 1`, the open-disc affinoid subring
`ℚ_p⟨X, X^m / p⟩ = {f ∈ ℚ_p[[X]] | ‖coeff n f‖ ^ m * (p⁻¹) ^ n → 0}` of power series converging
on the closed disc `|X| ≤ p ^ (-1 / m)`, whose adic spectra over `m ≥ 1` exhaust the generic
fiber of the formal open unit disc `Spa(ℚ_p) × Spa(ℤ[[X]])`. -/
noncomputable def openDiscAffinoidSubring (p : ℕ) [Fact p.Prime] (m : ℕ) :
    Subring (PowerSeries ℚ_[p]) where
  carrier := {f | HasWeightedCoeffDecay p m f}
  mul_mem' hf hg := (hasWeightedCoeffDecay_subring_closure p m).2.2.2.2 hf hg
  one_mem' := (hasWeightedCoeffDecay_subring_closure p m).2.1
  add_mem' hf hg := (hasWeightedCoeffDecay_subring_closure p m).2.2.2.1 hf hg
  zero_mem' := (hasWeightedCoeffDecay_subring_closure p m).1
  neg_mem' hf := (hasWeightedCoeffDecay_subring_closure p m).2.2.1 hf

/-! ### Section 1. General Huber Topology, Localization, and Automatic Tate Reduction -/

private def idealImage {A : Type*} [CommRing A] (A₀ : Subring A) (J : Ideal A₀) : Set A :=
  Subtype.val '' (J : Set A₀)

private def scaledSubring {A : Type*} [CommRing A] (A₀ : Subring A) (π : A) (m : ℕ) : Set A :=
  {a : A | ∃ y ∈ A₀, a = π ^ m * y}

private lemma scaledSubring_zero {A : Type*} [CommRing A] (A₀ : Subring A) (π : A) :
    scaledSubring A₀ π 0 = (A₀ : Set A) := by
  ext a
  simp [scaledSubring]

private lemma zero_mem_scaledSubring {A : Type*} [CommRing A] (A₀ : Subring A) (π : A) (m : ℕ) :
    (0 : A) ∈ scaledSubring A₀ π m :=
  ⟨0, A₀.zero_mem, by simp⟩

private lemma add_mem_scaledSubring {A : Type*} [CommRing A] {A₀ : Subring A} {π : A} {m : ℕ}
    {a b : A} (ha : a ∈ scaledSubring A₀ π m) (hb : b ∈ scaledSubring A₀ π m) :
    a + b ∈ scaledSubring A₀ π m := by
  rcases ha with ⟨x, hx, rfl⟩
  rcases hb with ⟨y, hy, rfl⟩
  exact ⟨x + y, A₀.add_mem hx hy, (mul_add (π ^ m) x y).symm⟩

private lemma neg_mem_scaledSubring {A : Type*} [CommRing A] {A₀ : Subring A} {π : A} {m : ℕ}
    {a : A} (ha : a ∈ scaledSubring A₀ π m) : -a ∈ scaledSubring A₀ π m := by
  rcases ha with ⟨x, hx, rfl⟩
  exact ⟨-x, A₀.neg_mem hx, (mul_neg (π ^ m) x).symm⟩

private lemma sub_mem_scaledSubring {A : Type*} [CommRing A] {A₀ : Subring A} {π : A} {m : ℕ}
    {a b : A} (ha : a ∈ scaledSubring A₀ π m) (hb : b ∈ scaledSubring A₀ π m) :
    a - b ∈ scaledSubring A₀ π m := by
  rw [sub_eq_add_neg]
  exact add_mem_scaledSubring ha (neg_mem_scaledSubring hb)

private lemma scaledSubring_anti {A : Type*} [CommRing A] {A₀ : Subring A} {π : A}
    (hπ : π ∈ A₀) {m n : ℕ} (hmn : m ≤ n) :
    scaledSubring A₀ π n ⊆ scaledSubring A₀ π m := by
  rintro a ⟨y, hy, rfl⟩
  refine ⟨π ^ (n - m) * y, A₀.mul_mem (A₀.pow_mem hπ _) hy, ?_⟩
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hmn]

private lemma mul_A₀_mem_scaledSubring {A : Type*} [CommRing A] {A₀ : Subring A} {π : A} {m : ℕ}
    {a b : A} (ha : a ∈ A₀) (hb : b ∈ scaledSubring A₀ π m) :
    a * b ∈ scaledSubring A₀ π m := by
  rcases hb with ⟨y, hy, rfl⟩
  exact ⟨a * y, A₀.mul_mem ha hy, by ring⟩

private lemma pow_mem_scaledSubring {A : Type*} [CommRing A] {A₀ : Subring A} {π : A} (m : ℕ) :
    π ^ m ∈ scaledSubring A₀ π m :=
  ⟨1, A₀.one_mem, (mul_one _).symm⟩

private lemma span_singleton_pow_image {A : Type*} [CommRing A] (A₀ : Subring A) (x : A₀)
    (m : ℕ) :
    idealImage A₀ ((Ideal.span ({x} : Set A₀)) ^ m) = scaledSubring A₀ (x : A) m := by
  rw [Ideal.span_singleton_pow]
  ext a
  constructor
  · rintro ⟨z, hz, rfl⟩
    rcases Ideal.mem_span_singleton.mp hz with ⟨y, rfl⟩
    exact ⟨(y : A), y.2, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨x ^ m * ⟨y, hy⟩, Ideal.mem_span_singleton.mpr ⟨⟨y, hy⟩, rfl⟩, rfl⟩

private lemma idealImage_pow_isOpen {A : Type*} [CommRing A] [τ : TopologicalSpace A]
    {A₀ : Subring A} {I : Ideal A₀} (h : IsRingOfDefinitionWithIdeal A A₀ I) (m : ℕ) :
    IsOpen (idealImage A₀ (I ^ m)) := by
  rcases h with ⟨hTR, hOpen, hAdic⟩
  have hSubOpen :
      @IsOpen A₀ (τ.induced A₀.subtype) (((I ^ m : Ideal A₀) : Set A₀)) := by
    have _ : IsTopologicalRing A := hTR
    let _ : TopologicalSpace A₀ := τ.induced A₀.subtype
    have _ : IsTopologicalRing A₀ := Subring.instIsTopologicalRing A₀
    exact (isAdic_iff.mp hAdic).1 m
  rw [isOpen_induced_iff] at hSubOpen
  rcases hSubOpen with ⟨V, hV, hpre⟩
  have heq : idealImage A₀ (I ^ m) = V ∩ (A₀ : Set A) := by
    ext a
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hzV : z ∈ A₀.subtype ⁻¹' V := hpre.symm ▸ hz
      exact ⟨hzV, z.2⟩
    · rintro ⟨haV, haA⟩
      have hz : (⟨a, haA⟩ : A₀) ∈ ((I ^ m : Ideal A₀) : Set A₀) := hpre ▸ haV
      exact ⟨⟨a, haA⟩, hz, rfl⟩
  rw [heq]
  exact hV.inter hOpen

private lemma idealImage_pow_basis {A : Type*} [CommRing A] [τ : TopologicalSpace A]
    {A₀ : Subring A} {I : Ideal A₀} (h : IsRingOfDefinitionWithIdeal A A₀ I)
    {U : Set A} (hU : U ∈ nhds (0 : A)) :
    ∃ m : ℕ, idealImage A₀ (I ^ m) ⊆ U := by
  rcases h with ⟨hTR, _, hAdic⟩
  have _ : IsTopologicalRing A := hTR
  let _ : TopologicalSpace A₀ := τ.induced A₀.subtype
  have _ : IsTopologicalRing A₀ := Subring.instIsTopologicalRing A₀
  have hpre : A₀.subtype ⁻¹' U ∈ nhds (0 : A₀) :=
    continuous_induced_dom.continuousAt.preimage_mem_nhds (by simpa using hU)
  rcases (isAdic_iff.mp hAdic).2 _ hpre with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  rintro a ⟨z, hz, rfl⟩
  exact hm hz

private lemma isRingOfDefinition_of_open_basis {A : Type*} [CommRing A] [τ : TopologicalSpace A]
    [IsTopologicalRing A] (A₀ : Subring A) (I : Ideal A₀)
    (hOpen : ∀ m : ℕ, IsOpen (idealImage A₀ (I ^ m)))
    (hBasis : ∀ U ∈ nhds (0 : A), ∃ m : ℕ, idealImage A₀ (I ^ m) ⊆ U) :
    IsRingOfDefinitionWithIdeal A A₀ I := by
  have hA₀ : IsOpen (A₀ : Set A) := by
    have heq : idealImage A₀ (I ^ 0) = (A₀ : Set A) := by
      ext a
      constructor
      · rintro ⟨z, _, rfl⟩; exact z.2
      · intro ha; exact ⟨⟨a, ha⟩, by simp [Ideal.one_eq_top], rfl⟩
    exact heq ▸ hOpen 0
  refine ⟨inferInstance, hA₀, ?_⟩
  let _ : TopologicalSpace A₀ := τ.induced A₀.subtype
  have _ : IsTopologicalRing A₀ := Subring.instIsTopologicalRing A₀
  rw [isAdic_iff]
  refine ⟨fun m => ?_, fun s hs => ?_⟩
  · rw [isOpen_induced_iff]
    refine ⟨idealImage A₀ (I ^ m), hOpen m, ?_⟩
    ext z
    constructor
    · rintro ⟨w, hw, hwz⟩
      have hzw : w = z := Subtype.ext hwz
      exact hzw ▸ hw
    · intro hz
      exact ⟨z, hz, rfl⟩
  · rw [nhds_induced, Filter.mem_comap] at hs
    rcases hs with ⟨U, hU, hUs⟩
    rcases hBasis U hU with ⟨m, hm⟩
    refine ⟨m, fun z hz => hUs (hm ⟨z, hz, rfl⟩)⟩

private lemma isHuberRing_of_isRingOfDefinition {A : Type*} [CommRing A] [TopologicalSpace A]
    {A₀ : Subring A} {I : Ideal A₀} (h : IsRingOfDefinitionWithIdeal A A₀ I) (hFG : I.FG) :
    IsHuberRing A :=
  ⟨h.1, A₀, I, h.2.1, hFG, h.2.2⟩

private lemma isLinearlyAdic_of_isHuber {A : Type*} [CommRing A] [TopologicalSpace A]
    (h : IsHuberRing A) : IsLinearlyAdicRing A := by
  rcases h with ⟨hTR, A₀, I, hOpen, _, hAdic⟩
  exact ⟨hTR, A₀, I, hOpen, hAdic⟩

private lemma isCompleteLinearlyAdic_of_isCompleteHuber {A : Type*} [CommRing A]
    {u : UniformSpace A} (h : IsCompleteHuberUniformity u) :
    IsCompleteLinearlyAdicUniformity u :=
  ⟨h.1, h.2.1, h.2.2.1, @isLinearlyAdic_of_isHuber A _ u.toTopologicalSpace h.2.2.2⟩

/-- **Localization Lemma for Unit-Adic Rings of Definition.** If `A₀` is an open subring of a
topological commutative ring `A` carrying the principal `(x)`-adic topology for an element
`x ∈ A₀` that becomes a unit in `A`, then `A = A₀[x⁻¹]`: every `a ∈ A` satisfies `x ^ m * a ∈ A₀`
for some `m : ℕ`. -/
theorem unit_adic_ringOfDefinition_localization {A : Type*} [CommRing A] [TopologicalSpace A]
    {A₀ : Subring A} {x : A₀}
    (hDef : IsRingOfDefinitionWithIdeal A A₀ (Ideal.span ({x} : Set A₀)))
    (_hx : IsUnit (x : A)) (a : A) :
    ∃ m : ℕ, (x : A) ^ m * a ∈ A₀ := by
  have _ : IsTopologicalRing A := hDef.1
  have hmul : Continuous fun z : A => a * z := continuous_const.mul continuous_id
  have hpre : (fun z : A => a * z) ⁻¹' (A₀ : Set A) ∈ nhds (0 : A) :=
    hmul.continuousAt.preimage_mem_nhds
      (by simpa using hDef.2.1.mem_nhds A₀.zero_mem)
  rcases idealImage_pow_basis hDef hpre with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  rw [mul_comm]
  apply hm
  rw [span_singleton_pow_image]
  exact pow_mem_scaledSubring m

/-- **Automatic Tate Reduction.** Let `K` be a nontrivially normed field, `A` a topological
commutative `K`-algebra with continuous `algebraMap K A`, `A₀` an open subring of `A` carrying
the `I`-adic topology for any ideal `I` (finitely generated or not), and `ϖ ∈ K` an element with
`0 < ‖ϖ‖ < 1`. Then there exists `k ≥ 1` such that `π = algebraMap K A (ϖ ^ k)` lies in `I` (hence
in `A₀`), the scaled subrings `π ^ m A₀` are open and form a neighborhood basis of `0` in `A`,
`A₀` carries the principal `(π)`-adic topology, `A = A₀[π⁻¹]`, and `A` is in fact a Tate ring. -/
theorem huber_automatic_tate_reduction {K A : Type*} [NontriviallyNormedField K] [CommRing A]
    [Algebra K A] [τ : TopologicalSpace A] {A₀ : Subring A} {I : Ideal A₀}
    (hDef : IsRingOfDefinitionWithIdeal A A₀ I)
    (hCont : Continuous (algebraMap K A)) {ϖ : K} (hϖ0 : 0 < ‖ϖ‖) (hϖ1 : ‖ϖ‖ < 1) :
    ∃ (k : ℕ) (hπA : algebraMap K A (ϖ ^ k) ∈ A₀),
      1 ≤ k ∧
      (⟨algebraMap K A (ϖ ^ k), hπA⟩ : A₀) ∈ I ∧
      (∀ m : ℕ, IsOpen {a : A | ∃ y ∈ A₀, a = algebraMap K A (ϖ ^ k) ^ m * y}) ∧
      (∀ U ∈ nhds (0 : A),
        ∃ m : ℕ, {a : A | ∃ y ∈ A₀, a = algebraMap K A (ϖ ^ k) ^ m * y} ⊆ U) ∧
      IsRingOfDefinitionWithIdeal A A₀
        (Ideal.span ({(⟨algebraMap K A (ϖ ^ k), hπA⟩ : A₀)} : Set A₀)) ∧
      (∀ a : A, ∃ m : ℕ, algebraMap K A (ϖ ^ k) ^ m * a ∈ A₀) ∧
      IsTateRing A := by
  have _ : IsTopologicalRing A := hDef.1
  have hϖ_ne : ϖ ≠ 0 := norm_pos_iff.mp hϖ0
  have htend : Filter.Tendsto (fun n : ℕ => algebraMap K A (ϖ ^ n)) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun n : ℕ => ϖ ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one hϖ1
    have hc := (hCont.tendsto 0).comp h0
    rwa [map_zero] at hc
  have hI1 : idealImage A₀ (I ^ 1) ∈ nhds (0 : A) :=
    (idealImage_pow_isOpen hDef 1).mem_nhds ⟨0, (I ^ 1).zero_mem, rfl⟩
  rcases Filter.eventually_atTop.mp (htend.eventually hI1) with ⟨N, hN⟩
  let k : ℕ := max N 1
  have hk1 : 1 ≤ k := le_max_right N 1
  rcases hN k (le_max_left N 1) with ⟨π₀, hπ₀I1, hπ₀eq⟩
  rw [pow_one] at hπ₀I1
  let π : A := algebraMap K A (ϖ ^ k)
  have hπ₀val : (π₀ : A) = π := hπ₀eq
  have hπA : π ∈ A₀ := hπ₀val ▸ π₀.2
  have hπ₀_eq : (⟨π, hπA⟩ : A₀) = π₀ := Subtype.ext hπ₀val.symm
  have hπI : (⟨π, hπA⟩ : A₀) ∈ I := hπ₀_eq.symm ▸ hπ₀I1
  let πinv : A := algebraMap K A ((ϖ ^ k)⁻¹)
  have hπ_inv : πinv * π = 1 := by
    rw [← map_mul, inv_mul_cancel₀ (pow_ne_zero k hϖ_ne), map_one]
  have hπ_inv' : π * πinv = 1 := mul_comm πinv π ▸ hπ_inv
  have hScOpen : ∀ m : ℕ, IsOpen (scaledSubring A₀ π m) := fun m => by
    have heq : scaledSubring A₀ π m = (fun z : A => πinv ^ m * z) ⁻¹' (A₀ : Set A) := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        change πinv ^ m * (π ^ m * y) ∈ A₀
        rwa [← mul_assoc, ← mul_pow, hπ_inv, one_pow, one_mul]
      · intro hz
        refine ⟨πinv ^ m * z, hz, ?_⟩
        rw [← mul_assoc, ← mul_pow, hπ_inv', one_pow, one_mul]
    rw [heq]
    exact hDef.2.1.preimage (continuous_const.mul continuous_id)
  have hpreInv : (fun z : A => πinv * z) ⁻¹' (A₀ : Set A) ∈ nhds (0 : A) :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
      (by simpa using hDef.2.1.mem_nhds A₀.zero_mem)
  rcases idealImage_pow_basis hDef hpreInv with ⟨d, hd⟩
  have hId_sub : ∀ m : ℕ, idealImage A₀ (I ^ (d * m)) ⊆ scaledSubring A₀ π m := by
    intro m
    induction m with
    | zero =>
      rw [scaledSubring_zero]
      rintro a ⟨z, _, rfl⟩
      exact z.2
    | succ m ih =>
      rintro a ⟨z, hz, rfl⟩
      have hpow : I ^ (d * (m + 1)) = I ^ d * I ^ (d * m) := by
        rw [← pow_add]; congr 1; ring
      rw [hpow] at hz
      refine Submodule.mul_induction_on hz (fun r hr s hs => ?_) (fun x y hx hy => ?_)
      · have hr' : πinv * (r : A) ∈ A₀ := hd ⟨r, hr, rfl⟩
        rcases ih ⟨s, hs, rfl⟩ with ⟨y, hy, hsy⟩
        refine ⟨(πinv * (r : A)) * y, A₀.mul_mem hr' hy, ?_⟩
        change (r : A) * (s : A) = π ^ (m + 1) * ((πinv * (r : A)) * y)
        rw [hsy, pow_succ']
        calc (r : A) * (π ^ m * y)
            = 1 * (r : A) * (π ^ m * y) := by ring
          _ = (π * πinv) * (r : A) * (π ^ m * y) := by rw [hπ_inv']
          _ = π * π ^ m * (πinv * (r : A) * y) := by ring
      · exact add_mem_scaledSubring hx hy
  have hScBasis : ∀ U ∈ nhds (0 : A), ∃ m : ℕ, scaledSubring A₀ π m ⊆ U := by
    intro U hU
    rcases idealImage_pow_basis hDef hU with ⟨n, hn⟩
    refine ⟨n, fun a ha => hn ?_⟩
    rcases ha with ⟨y, hy, rfl⟩
    exact ⟨(⟨π, hπA⟩ : A₀) ^ n * ⟨y, hy⟩,
      (I ^ n).mul_mem_right ⟨y, hy⟩ (Ideal.pow_mem_pow hπI n), rfl⟩
  let x₀ : A₀ := ⟨π, hπA⟩
  have hPrincDef : IsRingOfDefinitionWithIdeal A A₀ (Ideal.span ({x₀} : Set A₀)) :=
    isRingOfDefinition_of_open_basis A₀ (Ideal.span ({x₀} : Set A₀))
      (fun m => by rw [span_singleton_pow_image]; exact hScOpen m)
      (fun U hU => by
        rcases hScBasis U hU with ⟨m, hm⟩
        exact ⟨m, by rwa [span_singleton_pow_image]⟩)
  let uπ : Aˣ := ⟨π, πinv, hπ_inv', hπ_inv⟩
  have hLoc : ∀ a : A, ∃ m : ℕ, π ^ m * a ∈ A₀ :=
    unit_adic_ringOfDefinition_localization hPrincDef uπ.isUnit
  have hNilp : IsTopologicallyNilpotent (uπ : A) := by
    rw [IsTopologicallyNilpotent, Filter.tendsto_atTop']
    intro U hU
    rcases hScBasis U hU with ⟨m, hm⟩
    exact ⟨m, fun n hn => hm (scaledSubring_anti hπA hn (pow_mem_scaledSubring n))⟩
  have hTate : IsTateRing A :=
    ⟨isHuberRing_of_isRingOfDefinition hPrincDef (Submodule.fg_span_singleton x₀), uπ, hNilp⟩
  have _ := hId_sub
  exact ⟨k, hπA, hk1, hπI, hScOpen, hScBasis, hPrincDef, hLoc, hTate⟩

/-- Every Huber ring topology (and even every linearly adic topology) on `ℚ_p[[X]]` making
`PowerSeries.C : ℚ_p →+* ℚ_p[[X]]` continuous is automatically a Tate ring. -/
theorem huber_isTateRing_of_continuous_C (p : ℕ) [hp : Fact p.Prime]
    [TopologicalSpace (PowerSeries ℚ_[p])]
    (hHub : IsHuberRing (PowerSeries ℚ_[p]))
    (hCont : Continuous (PowerSeries.C : ℚ_[p] →+* PowerSeries ℚ_[p])) :
    IsTateRing (PowerSeries ℚ_[p]) := by
  rcases hHub with ⟨hTR, A₀, I, hOpen, _, hAdic⟩
  have hp0 : 0 < ‖(p : ℚ_[p])‖ := by
    rw [Padic.norm_p]
    exact inv_pos.mpr (Nat.cast_pos.mpr hp.out.pos)
  have hp1 : ‖(p : ℚ_[p])‖ < 1 := Padic.norm_p_lt_one
  rcases huber_automatic_tate_reduction ⟨hTR, hOpen, hAdic⟩ hCont hp0 hp1 with
    ⟨_, _, _, _, _, _, _, _, hTate⟩
  exact hTate

private lemma exists_norm_pos_lt_one (K : Type*) [NontriviallyNormedField K] :
    ∃ ϖ : K, 0 < ‖ϖ‖ ∧ ‖ϖ‖ < 1 := by
  rcases NormedField.exists_one_lt_norm K with ⟨x, hx⟩
  have hxpos : 0 < ‖x‖ := lt_trans zero_lt_one hx
  refine ⟨x⁻¹, ?_, ?_⟩
  · rw [norm_inv]; exact inv_pos.mpr hxpos
  · rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hx

/-! ### Section 2. Automatic Continuity, Nested-Coset Baire Lemma, and Main Impossibility -/

private lemma seq_tendsto_of_scaledSubring_cauchy {A : Type*} [CommRing A]
    [u : UniformSpace A] [IsUniformAddGroup A] [CompleteSpace A]
    {A₀ : Subring A} {π : A}
    (hBasis : ∀ U ∈ nhds (0 : A), ∃ m : ℕ, scaledSubring A₀ π m ⊆ U)
    {s : ℕ → A}
    (hs : ∀ m : ℕ, ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, s i - s j ∈ scaledSubring A₀ π m) :
    ∃ a : A, Filter.Tendsto s Filter.atTop (nhds a) := by
  have hcauchy : CauchySeq s := by
    rw [CauchySeq, cauchy_map_iff]
    refine ⟨Filter.atTop_neBot, fun E hE => ?_⟩
    rw [uniformity_eq_comap_nhds_zero A] at hE
    rcases Filter.mem_comap.mp hE with ⟨U, hU, hUE⟩
    rcases hBasis U hU with ⟨m, hm⟩
    rcases hs m with ⟨N, hN⟩
    exact Filter.mem_prod_self_iff.mpr
      ⟨Set.Ici N, Filter.mem_atTop N, fun ij hij => hUE (hm (hN ij.2 hij.2 ij.1 hij.1))⟩
  exact cauchySeq_tendsto_of_complete hcauchy

private lemma scaledSubring_isClosed {A : Type*} [CommRing A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] {A₀ : Subring A} {π : A} {m : ℕ}
    (hOpen : IsOpen (scaledSubring A₀ π m)) :
    IsClosed (scaledSubring A₀ π m) := by
  let G : AddSubgroup A :=
    { carrier := scaledSubring A₀ π m
      add_mem' := add_mem_scaledSubring
      zero_mem' := zero_mem_scaledSubring A₀ π m
      neg_mem' := neg_mem_scaledSubring }
  exact G.isClosed_of_isOpen hOpen

private lemma series_converges_in_A₀ {A : Type*} [CommRing A]
    [u : UniformSpace A] [IsTopologicalRing A] [IsUniformAddGroup A] [CompleteSpace A]
    {A₀ : Subring A} {π : A} (hπA : π ∈ A₀)
    (hOpen : ∀ m : ℕ, IsOpen (scaledSubring A₀ π m))
    (hBasis : ∀ U ∈ nhds (0 : A), ∃ m : ℕ, scaledSubring A₀ π m ⊆ U)
    (b : ℕ → A) (hb : ∀ j : ℕ, b j ∈ A₀) :
    ∃ w ∈ A₀,
      Filter.Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, π ^ j * b j)
        Filter.atTop (nhds w) := by
  let s : ℕ → A := fun N => ∑ j ∈ Finset.range N, π ^ j * b j
  have hdiff : ∀ N M : ℕ, N ≤ M → s M - s N ∈ scaledSubring A₀ π N := by
    intro N M hNM
    induction hNM with
    | refl =>
      rw [sub_self]
      exact zero_mem_scaledSubring A₀ π N
    | @step M hNM ih =>
      have hstep : s (M + 1) - s N = (s M - s N) + π ^ M * b M := by
        simp only [s, Finset.sum_range_succ]
        ring
      rw [hstep]
      exact add_mem_scaledSubring ih
        (scaledSubring_anti hπA hNM ⟨b M, hb M, rfl⟩)
  have hcauchy : ∀ m : ℕ, ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, s i - s j ∈ scaledSubring A₀ π m := by
    intro m
    refine ⟨m, fun i hi j hj => ?_⟩
    rcases le_total j i with hji | hij
    · exact scaledSubring_anti hπA hj (hdiff j i hji)
    · have h1 : s j - s i ∈ scaledSubring A₀ π m :=
        scaledSubring_anti hπA hi (hdiff i j hij)
      simpa using neg_mem_scaledSubring h1
  rcases seq_tendsto_of_scaledSubring_cauchy hBasis hcauchy with ⟨w, hw⟩
  have hA₀_closed : IsClosed (A₀ : Set A) := by
    rw [← scaledSubring_zero A₀ π]
    exact scaledSubring_isClosed (hOpen 0)
  have hs_mem : ∀ N : ℕ, s N ∈ (A₀ : Set A) := fun N =>
    A₀.sum_mem fun j _ => A₀.mul_mem (A₀.pow_mem hπA j) (hb j)
  exact ⟨w, hA₀_closed.mem_of_tendsto hw (Filter.Eventually.of_forall hs_mem), hw⟩

private lemma isUnit_one_sub_pi_mul {A : Type*} [CommRing A]
    [u : UniformSpace A] [IsTopologicalRing A] [IsUniformAddGroup A]
    [CompleteSpace A] [T2Space A]
    {A₀ : Subring A} {π : A} (hπA : π ∈ A₀)
    (hOpen : ∀ m : ℕ, IsOpen (scaledSubring A₀ π m))
    (hBasis : ∀ U ∈ nhds (0 : A), ∃ m : ℕ, scaledSubring A₀ π m ⊆ U)
    {a : A} (ha : a ∈ A₀) :
    IsUnit (1 - π * a) := by
  rcases series_converges_in_A₀ hπA hOpen hBasis (fun j => a ^ j) (fun j => A₀.pow_mem ha j)
    with ⟨w, _, hw⟩
  have hgeom : ∀ N : ℕ,
      (1 - π * a) * (∑ j ∈ Finset.range N, π ^ j * a ^ j) = 1 - π ^ N * a ^ N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hrem : Filter.Tendsto (fun N : ℕ => π ^ N * a ^ N) Filter.atTop (nhds 0) := by
    rw [Filter.tendsto_atTop']
    intro U hU
    rcases hBasis U hU with ⟨m, hm⟩
    exact ⟨m, fun N hN => hm (scaledSubring_anti hπA hN ⟨a ^ N, A₀.pow_mem ha N, rfl⟩)⟩
  have h1 : Filter.Tendsto
      (fun N : ℕ => (1 - π * a) * (∑ j ∈ Finset.range N, π ^ j * a ^ j))
      Filter.atTop (nhds 1) := by
    simpa [hgeom] using tendsto_const_nhds.sub hrem
  have h2 : Filter.Tendsto
      (fun N : ℕ => (1 - π * a) * (∑ j ∈ Finset.range N, π ^ j * a ^ j))
      Filter.atTop (nhds ((1 - π * a) * w)) :=
    (continuous_const.mul continuous_id).continuousAt.tendsto.comp hw
  have heq : (1 - π * a) * w = 1 := tendsto_nhds_unique h2 h1
  exact isUnit_iff_exists_inv.mpr ⟨w, heq⟩

private lemma automatic_continuous_augmentation {K A : Type*} [NontriviallyNormedField K]
    [CommRing A] [Algebra K A] [u : UniformSpace A] [IsTopologicalRing A]
    [IsUniformAddGroup A] [CompleteSpace A] [T2Space A]
    {A₀ : Subring A} {I : Ideal A₀}
    (hDef : IsRingOfDefinitionWithIdeal A A₀ I)
    (hCont : Continuous (algebraMap K A))
    (φ : A →+* K) (hφ_id : ∀ c : K, φ (algebraMap K A c) = c)
    (hφ_nonunit : ∀ f : A, φ f = 0 → ¬ IsUnit f) :
    Continuous φ := by
  rcases exists_norm_pos_lt_one K with ⟨ϖ, hϖ0, hϖ1⟩
  rcases huber_automatic_tate_reduction hDef hCont hϖ0 hϖ1 with
    ⟨k, hπA, hk1, _, hOpen, hBasis, _, _, _⟩
  let π : A := algebraMap K A (ϖ ^ k)
  have hA₀_pre : algebraMap K A ⁻¹' (A₀ : Set A) ∈ nhds (0 : K) :=
    hCont.continuousAt.preimage_mem_nhds (by simpa using hDef.2.1.mem_nhds A₀.zero_mem)
  rcases Metric.mem_nhds_iff.mp hA₀_pre with ⟨δ, hδ, hδ_sub⟩
  have hrk1 : ‖ϖ ^ k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ hϖ0.le hϖ1 (Nat.one_le_iff_ne_zero.mp hk1)
  have hcont0 : ContinuousAt φ 0 := by
    rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
    intro ε hε
    have hpow0 : Filter.Tendsto (fun m : ℕ => ‖ϖ ^ k‖ ^ m) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hrk1
    rcases Filter.eventually_atTop.mp (hpow0.eventually (gt_mem_nhds (mul_pos hε hδ))) with
      ⟨m, hm⟩
    refine Filter.mem_of_superset
      ((hOpen (m + 1)).mem_nhds (zero_mem_scaledSubring A₀ π (m + 1))) fun f hf => ?_
    change dist (φ f) 0 < ε
    rw [dist_zero_right]
    by_contra hge
    have hle : ε ≤ ‖φ f‖ := le_of_not_gt hge
    have hc_pos : 0 < ‖φ f‖ := lt_of_lt_of_le hε hle
    have hc_ne : φ f ≠ 0 := norm_pos_iff.mp hc_pos
    have hsmall : ‖(ϖ ^ k) ^ m * (φ f)⁻¹‖ < δ := by
      rw [norm_mul, norm_pow, norm_inv, ← div_eq_mul_inv, div_lt_iff₀ hc_pos]
      exact lt_of_lt_of_le (hm m le_rfl) (by nlinarith)
    have hbA : algebraMap K A ((ϖ ^ k) ^ m * (φ f)⁻¹) ∈ A₀ := by
      apply hδ_sub
      rwa [Metric.mem_ball, dist_zero_right]
    rcases hf with ⟨g, hg, hfg⟩
    have hrew :
        algebraMap K A (φ f)⁻¹ * f =
          π * (algebraMap K A ((ϖ ^ k) ^ m * (φ f)⁻¹) * g) := by
      simp only [hfg, π, map_mul, map_pow]
      ring
    have hunit : IsUnit (1 - algebraMap K A (φ f)⁻¹ * f) := by
      rw [hrew]
      exact isUnit_one_sub_pi_mul hπA hOpen hBasis (A₀.mul_mem hbA hg)
    have hzero : φ (1 - algebraMap K A (φ f)⁻¹ * f) = 0 := by
      rw [map_sub, map_one, map_mul, hφ_id, inv_mul_cancel₀ hc_ne, sub_self]
    exact hφ_nonunit _ hzero hunit
  exact continuous_of_continuousAt_zero φ.toAddMonoidHom hcont0

/-- Self-contained nested-coset Baire category lemma on a closed additive subgroup `H` of a
complete topological ring with descending open subgroup neighborhood basis `scaledSubring A₀ π m`:
if `H` is covered by countably many subsets `E M`, some `E M` is dense in a `π ^ L`-coset of `H`. -/
private lemma nested_coset_baire {A : Type*} [CommRing A]
    [u : UniformSpace A] [IsTopologicalRing A] [IsUniformAddGroup A] [CompleteSpace A]
    {A₀ : Subring A} {π : A} (hπA : π ∈ A₀)
    (hOpen : ∀ m : ℕ, IsOpen (scaledSubring A₀ π m))
    (hBasis : ∀ U ∈ nhds (0 : A), ∃ m : ℕ, scaledSubring A₀ π m ⊆ U)
    {H : AddSubgroup A} (hH_closed : IsClosed (H : Set A))
    (E : ℕ → AddSubgroup A) (hcover : ∀ y ∈ H, ∃ M : ℕ, y ∈ E M) :
    ∃ (M L : ℕ),
      ∀ z ∈ H, z ∈ scaledSubring A₀ π L →
        ∀ r : ℕ, ∃ w ∈ E M, w ∈ H ∧ z - w ∈ scaledSubring A₀ π r := by
  let E' : ℕ → AddSubgroup A := fun M => E M ⊓ H
  have hdense : ∃ (M L : ℕ) (y₀ : A), y₀ ∈ H ∧
      ∀ y ∈ H, y - y₀ ∈ scaledSubring A₀ π L →
        ∀ r : ℕ, ∃ w ∈ E' M, y - w ∈ scaledSubring A₀ π r := by
    by_contra hno
    have hstep : ∀ (M L : ℕ) (y₀ : A), y₀ ∈ H →
        ∃ (y₁ : A) (L₁ : ℕ),
          y₁ ∈ H ∧ y₁ - y₀ ∈ scaledSubring A₀ π L ∧ max L (M + 1) ≤ L₁ ∧
          ∀ w ∈ E' M, y₁ - w ∉ scaledSubring A₀ π L₁ := by
      intro M L y₀ hy₀
      have h1 : ¬ ∀ y ∈ H, y - y₀ ∈ scaledSubring A₀ π L →
          ∀ r : ℕ, ∃ w ∈ E' M, y - w ∈ scaledSubring A₀ π r :=
        fun hall => hno ⟨M, L, y₀, hy₀, hall⟩
      have hex : ∃ y, y ∈ H ∧ y - y₀ ∈ scaledSubring A₀ π L ∧
          ∃ r : ℕ, ∀ w ∈ E' M, y - w ∉ scaledSubring A₀ π r := by
        by_contra h2
        apply h1
        intro y hy hyL r
        by_contra h3
        exact h2 ⟨y, hy, hyL, r, fun w hw hmw => h3 ⟨w, hw, hmw⟩⟩
      rcases hex with ⟨y₁, hy₁, hy₁L, r, hr⟩
      let L₁ : ℕ := max (max L (M + 1)) r
      refine ⟨y₁, L₁, hy₁, hy₁L, le_max_left _ _, fun w hw hmw => hr w hw ?_⟩
      exact scaledSubring_anti hπA (le_max_right _ _) hmw
    choose nextY nextL hnext using hstep
    let seq : ℕ → {p : A × ℕ // p.1 ∈ H} :=
      Nat.rec ⟨(0, 0), H.zero_mem⟩ fun M cur =>
        ⟨(nextY M cur.1.2 cur.1.1 cur.2, nextL M cur.1.2 cur.1.1 cur.2),
          (hnext M cur.1.2 cur.1.1 cur.2).1⟩
    let y : ℕ → A := fun M => (seq M).1.1
    let L : ℕ → ℕ := fun M => (seq M).1.2
    have hyH : ∀ M : ℕ, y M ∈ H := fun M => (seq M).2
    have hL_mono : ∀ M : ℕ, L M ≤ L (M + 1) := fun M =>
      le_trans (le_max_left _ _) (hnext M (L M) (y M) (hyH M)).2.2.1
    have hL_ge : ∀ M : ℕ, M ≤ L M := by
      intro M
      cases M with
      | zero => exact Nat.zero_le _
      | succ M =>
        exact le_trans (le_max_right _ _) (hnext M (L M) (y M) (hyH M)).2.2.1
    have hL_le : ∀ M N : ℕ, M ≤ N → L M ≤ L N := by
      intro M N hMN
      induction hMN with
      | refl => exact le_rfl
      | @step N _ ih => exact le_trans ih (hL_mono N)
    have hnest : ∀ M N : ℕ, M ≤ N → y N - y M ∈ scaledSubring A₀ π (L M) := by
      intro M N hMN
      induction hMN with
      | refl =>
        rw [sub_self]
        exact zero_mem_scaledSubring A₀ π (L M)
      | @step N hMN ih =>
        have hst : y (N + 1) - y N ∈ scaledSubring A₀ π (L M) :=
          scaledSubring_anti hπA (hL_le M N hMN) (hnext N (L N) (y N) (hyH N)).2.1
        have hsum : y (N + 1) - y M = (y (N + 1) - y N) + (y N - y M) := by ring
        rw [hsum]
        exact add_mem_scaledSubring hst ih
    have hcauchy : ∀ m : ℕ, ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, y i - y j ∈ scaledSubring A₀ π m := by
      intro m
      refine ⟨m, fun i hi j hj => ?_⟩
      have h1 : y i - y m ∈ scaledSubring A₀ π m :=
        scaledSubring_anti hπA (hL_ge m) (hnest m i hi)
      have h2 : y j - y m ∈ scaledSubring A₀ π m :=
        scaledSubring_anti hπA (hL_ge m) (hnest m j hj)
      have hsub : y i - y j = (y i - y m) - (y j - y m) := by ring
      rw [hsub]
      exact sub_mem_scaledSubring h1 h2
    rcases seq_tendsto_of_scaledSubring_cauchy hBasis hcauchy with ⟨yinf, hyinf⟩
    have hyinfH : yinf ∈ H := hH_closed.mem_of_tendsto hyinf (Filter.Eventually.of_forall hyH)
    rcases hcover yinf hyinfH with ⟨M, hMEM⟩
    have hcoset_closed : IsClosed {x : A | x - y (M + 1) ∈ scaledSubring A₀ π (L (M + 1))} :=
      (scaledSubring_isClosed (hOpen (L (M + 1)))).preimage (continuous_id.sub continuous_const)
    have hev : ∀ᶠ N : ℕ in Filter.atTop,
        y N ∈ {x : A | x - y (M + 1) ∈ scaledSubring A₀ π (L (M + 1))} := by
      filter_upwards [Filter.eventually_ge_atTop (M + 1)] with N hN
      exact hnest (M + 1) N hN
    have hmem : yinf - y (M + 1) ∈ scaledSubring A₀ π (L (M + 1)) :=
      hcoset_closed.mem_of_tendsto hyinf hev
    have hneg : y (M + 1) - yinf ∈ scaledSubring A₀ π (L (M + 1)) := by
      simpa using neg_mem_scaledSubring hmem
    exact (hnext M (L M) (y M) (hyH M)).2.2.2 yinf ⟨hMEM, hyinfH⟩ hneg
  rcases hdense with ⟨M, L, y₀, hy₀, hdenseM⟩
  refine ⟨M, L, fun z hzH hzL r => ?_⟩
  have h1 : (y₀ + z) - y₀ ∈ scaledSubring A₀ π L := by simpa using hzL
  have h0 : y₀ - y₀ ∈ scaledSubring A₀ π L := by
    rw [sub_self]; exact zero_mem_scaledSubring A₀ π L
  rcases hdenseM (y₀ + z) (H.add_mem hy₀ hzH) h1 r with ⟨w₁, hw₁, hzw₁⟩
  rcases hdenseM y₀ hy₀ h0 r with ⟨w₂, hw₂, hzw₂⟩
  refine ⟨w₁ - w₂, (E M).sub_mem hw₁.1 hw₂.1, H.sub_mem hw₁.2 hw₂.2, ?_⟩
  have heq : z - (w₁ - w₂) = ((y₀ + z) - w₁) - (y₀ - w₂) := by ring
  rw [heq]
  exact sub_mem_scaledSubring hzw₁ hzw₂

/-- Finite-generator Banach-Schauder open decomposition lemma: if a closed additive subgroup `H`
of a complete Hausdorff `π`-adically topologized ring `A` (with `π ∈ A₀ ∩ Aˣ` and `A = A₀[π⁻¹]`)
is the image of `(ι → A)` under `g ↦ ∑ i, e i * g i` (for finite `ι`) and invariant under `π` and
`π⁻¹`, then there exists `C : ℕ` such that every `z ∈ H ∩ π ^ (C + m) A₀` decomposes as
`∑ i, e i * G i` with each `G i ∈ π ^ m A₀`. -/
private lemma baire_open_decomposition {A ι : Type*} [CommRing A] [Fintype ι]
    [u : UniformSpace A] [IsTopologicalRing A] [IsUniformAddGroup A]
    [CompleteSpace A] [T2Space A]
    {A₀ : Subring A} {π πinv : A} (hπA : π ∈ A₀) (hπinv : πinv * π = 1)
    (hOpen : ∀ m : ℕ, IsOpen (scaledSubring A₀ π m))
    (hBasis : ∀ U ∈ nhds (0 : A), ∃ m : ℕ, scaledSubring A₀ π m ⊆ U)
    (hLoc : ∀ a : A, ∃ m : ℕ, π ^ m * a ∈ A₀)
    {H : AddSubgroup A} (hH_closed : IsClosed (H : Set A))
    (hH_pi : ∀ y ∈ H, π * y ∈ H) (hH_piinv : ∀ y ∈ H, πinv * y ∈ H)
    (e : ι → A) (he : ∀ i : ι, ∀ a : A, e i * a ∈ H)
    (hsurj : ∀ y ∈ H, ∃ g : ι → A, y = ∑ i : ι, e i * g i) :
    ∃ C : ℕ, ∀ (m : ℕ) (z : A), z ∈ H → z ∈ scaledSubring A₀ π (C + m) →
      ∃ G : ι → A, (∀ i : ι, G i ∈ scaledSubring A₀ π m) ∧ z = ∑ i : ι, e i * G i := by
  have hπinv' : π * πinv = 1 := mul_comm πinv π ▸ hπinv
  have hH_pipow : ∀ (n : ℕ) {y : A}, y ∈ H → π ^ n * y ∈ H := by
    intro n
    induction n with
    | zero => intro y hy; simpa using hy
    | succ n ih => intro y hy; rw [pow_succ', mul_assoc]; exact hH_pi _ (ih hy)
  have hH_piinvpow : ∀ (n : ℕ) {y : A}, y ∈ H → πinv ^ n * y ∈ H := by
    intro n
    induction n with
    | zero => intro y hy; simpa using hy
    | succ n ih => intro y hy; rw [pow_succ', mul_assoc]; exact hH_piinv _ (ih hy)
  let E : ℕ → AddSubgroup A := fun M =>
    { carrier := {y : A | ∃ g : ι → A, (∀ i, π ^ M * g i ∈ A₀) ∧ y = ∑ i, e i * g i}
      zero_mem' := ⟨0, fun _ => by simp [A₀.zero_mem], by simp⟩
      add_mem' := by
        rintro _ _ ⟨g₁, hg₁, rfl⟩ ⟨g₂, hg₂, rfl⟩
        refine ⟨g₁ + g₂, fun i => ?_, ?_⟩
        · change π ^ M * (g₁ i + g₂ i) ∈ A₀
          rw [mul_add]; exact A₀.add_mem (hg₁ i) (hg₂ i)
        · simp [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      neg_mem' := by
        rintro _ ⟨g, hg, rfl⟩
        refine ⟨-g, fun i => ?_, ?_⟩
        · change π ^ M * (-g i) ∈ A₀
          rw [mul_neg]; exact A₀.neg_mem (hg i)
        · simp [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib] }
  have hcover : ∀ y ∈ H, ∃ M : ℕ, y ∈ E M := by
    intro y hy
    rcases hsurj y hy with ⟨g, rfl⟩
    choose idx hidx using fun i : ι => hLoc (g i)
    let M : ℕ := Finset.univ.sup idx
    refine ⟨M, g, fun i => ?_, rfl⟩
    have hle : idx i ≤ M := Finset.le_sup (Finset.mem_univ i)
    have hrew : π ^ M * g i = π ^ (M - idx i) * (π ^ idx i * g i) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    rw [hrew]
    exact A₀.mul_mem (A₀.pow_mem hπA _) (hidx i)
  rcases nested_coset_baire hπA hOpen hBasis hH_closed E hcover with ⟨M, L, happrox⟩
  let State : ℕ → Type _ := fun j => {r : A // r ∈ H ∧ r ∈ scaledSubring A₀ π (L + j)}
  have hstep : ∀ (j : ℕ) (s : State j),
      ∃ g : ι → A, (∀ i, π ^ M * g i ∈ A₀) ∧
        s.1 - π ^ j * (∑ i, e i * g i) ∈ H ∧
        s.1 - π ^ j * (∑ i, e i * g i) ∈ scaledSubring A₀ π (L + (j + 1)) := by
    intro j s
    let z' : A := πinv ^ j * s.1
    have hz'H : z' ∈ H := hH_piinvpow j s.2.1
    have hz'L : z' ∈ scaledSubring A₀ π L := by
      rcases s.2.2 with ⟨y, hy, hy_eq⟩
      refine ⟨y, hy, ?_⟩
      change πinv ^ j * s.1 = π ^ L * y
      rw [hy_eq, pow_add, mul_comm (π ^ L) (π ^ j), mul_assoc (π ^ j),
        ← mul_assoc (πinv ^ j), ← mul_pow, hπinv, one_pow, one_mul]
    rcases happrox z' hz'H hz'L (L + 1) with ⟨w, ⟨g, hg, rfl⟩, _, hdiff⟩
    refine ⟨g, hg, ?_, ?_⟩
    · exact H.sub_mem s.2.1 (hH_pipow j (H.sum_mem fun i _ => he i (g i)))
    · rcases hdiff with ⟨y, hy, hy_eq⟩
      refine ⟨y, hy, ?_⟩
      have hmul := congrArg (fun t => π ^ j * t) hy_eq
      dsimp only [z'] at hmul
      have hlhs : π ^ j * (πinv ^ j * s.1 - ∑ i, e i * g i) =
          s.1 - π ^ j * ∑ i, e i * g i := by
        rw [mul_sub, ← mul_assoc, ← mul_pow, hπinv', one_pow, one_mul]
      rw [hlhs, ← mul_assoc, ← pow_add] at hmul
      have hexp : j + (L + 1) = L + (j + 1) := by omega
      rwa [hexp] at hmul
  choose stepG hstepG using hstep
  have hexact : ∀ z ∈ H, z ∈ scaledSubring A₀ π L →
      ∃ G : ι → A, (∀ i, π ^ M * G i ∈ A₀) ∧ z = ∑ i, e i * G i := by
    intro z hzH hzL
    let st : (j : ℕ) → State j :=
      @Nat.rec State ⟨z, hzH, hzL⟩ fun j cur =>
        ⟨cur.1 - π ^ j * ∑ i, e i * stepG j cur i,
          (hstepG j cur).2.1, (hstepG j cur).2.2⟩
    let b : ι → ℕ → A := fun i j => π ^ M * stepG j (st j) i
    have hb : ∀ i j, b i j ∈ A₀ := fun i j => (hstepG j (st j)).1 i
    choose w hwA hwTend using fun i : ι =>
      series_converges_in_A₀ hπA hOpen hBasis (b i) (hb i)
    let G : ι → A := fun i => πinv ^ M * w i
    have hGM : ∀ i : ι, π ^ M * G i ∈ A₀ := fun i => by
      dsimp only [G]
      rw [← mul_assoc, ← mul_pow, hπinv', one_pow, one_mul]
      exact hwA i
    have htel : ∀ N : ℕ,
        z - (st N).1 =
          ∑ i : ι, e i * (πinv ^ M * ∑ j ∈ Finset.range N, π ^ j * b i j) := by
      intro N
      induction N with
      | zero => simp [st]
      | succ N ih =>
        have hst : (st (N + 1)).1 = (st N).1 - π ^ N * ∑ i, e i * stepG N (st N) i := rfl
        have hsub : z - (st (N + 1)).1 = (z - (st N).1) + π ^ N * ∑ i, e i * stepG N (st N) i := by
          rw [hst]; ring
        rw [hsub, ih, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_range_succ, mul_add, mul_add]
        congr 1
        dsimp only [b]
        calc π ^ N * (e i * stepG N (st N) i)
            = e i * (π ^ N * (1 * stepG N (st N) i)) := by ring
          _ = e i * (π ^ N * ((πinv ^ M * π ^ M) * stepG N (st N) i)) := by
                rw [← mul_pow, hπinv, one_pow]
          _ = e i * (πinv ^ M * (π ^ N * (π ^ M * stepG N (st N) i))) := by ring
    have hrem0 : Filter.Tendsto (fun N : ℕ => (st N).1) Filter.atTop (nhds 0) := by
      rw [Filter.tendsto_atTop']
      intro U hU
      rcases hBasis U hU with ⟨r, hr⟩
      exact ⟨r, fun N hN => hr (scaledSubring_anti hπA (by omega) (st N).2.2)⟩
    have hlhs : Filter.Tendsto (fun N : ℕ => z - (st N).1) Filter.atTop (nhds z) := by
      simpa using tendsto_const_nhds.sub hrem0
    have hrhs : Filter.Tendsto
        (fun N : ℕ => ∑ i : ι, e i * (πinv ^ M * ∑ j ∈ Finset.range N, π ^ j * b i j))
        Filter.atTop (nhds (∑ i : ι, e i * G i)) :=
      tendsto_finsetSum Finset.univ fun i _ =>
        ((continuous_const.mul (continuous_const.mul continuous_id)).continuousAt.tendsto.comp
          (hwTend i))
    have hlhs' : Filter.Tendsto
        (fun N : ℕ => ∑ i : ι, e i * (πinv ^ M * ∑ j ∈ Finset.range N, π ^ j * b i j))
        Filter.atTop (nhds z) := by
      simpa only [← htel] using hlhs
    exact ⟨G, hGM, tendsto_nhds_unique hlhs' hrhs⟩
  refine ⟨L + M, fun m z hzH hzC => ?_⟩
  let z' : A := πinv ^ (M + m) * z
  have hz'H : z' ∈ H := hH_piinvpow (M + m) hzH
  have hz'L : z' ∈ scaledSubring A₀ π L := by
    rcases hzC with ⟨y, hy, rfl⟩
    refine ⟨y, hy, ?_⟩
    change πinv ^ (M + m) * (π ^ (L + M + m) * y) = π ^ L * y
    have hexp : L + M + m = (M + m) + L := by omega
    rw [hexp, pow_add π (M + m) L]
    calc πinv ^ (M + m) * (π ^ (M + m) * π ^ L * y)
        = (πinv * π) ^ (M + m) * (π ^ L * y) := by ring
      _ = π ^ L * y := by rw [hπinv, one_pow, one_mul]
  rcases hexact z' hz'H hz'L with ⟨G', hG'M, hz'eq⟩
  refine ⟨fun i => π ^ (M + m) * G' i, fun i => ?_, ?_⟩
  · refine ⟨π ^ M * G' i, hG'M i, ?_⟩
    rw [← mul_assoc, ← pow_add, add_comm m M]
  · have hmul := congrArg (fun t => π ^ (M + m) * t) hz'eq
    dsimp only [z'] at hmul
    rw [← mul_assoc, ← mul_pow, hπinv', one_pow, one_mul, Finset.mul_sum] at hmul
    rw [hmul]
    refine Finset.sum_congr rfl fun i _ => by ring

private lemma mvCoeff_X_mul {σ K : Type*} [CommRing K] (i : σ) (β : σ →₀ ℕ)
    (g : MvPowerSeries σ K) :
    MvPowerSeries.coeff β (MvPowerSeries.X i * g) =
      if Finsupp.single i 1 ≤ β then MvPowerSeries.coeff (β - Finsupp.single i 1) g else 0 := by
  classical
  rw [MvPowerSeries.coeff_mul]
  by_cases hle : Finsupp.single i 1 ≤ β
  · rw [if_pos hle, Finset.sum_eq_single (Finsupp.single i 1, β - Finsupp.single i 1)]
    · simp [MvPowerSeries.coeff_X]
    · intro ab hab hne
      rw [MvPowerSeries.coeff_X]
      split_ifs with h1
      · exfalso; apply hne
        have hsum : ab.1 + ab.2 = β := Finset.mem_antidiagonal.mp hab
        have h2 : ab.2 = β - Finsupp.single i 1 := by
          ext s; have hs := congrArg (fun f : σ →₀ ℕ => f s) hsum
          rw [h1] at hs; simp at hs ⊢; omega
        exact Prod.ext h1 h2
      · simp
    · intro hmem
      exfalso; apply hmem
      rw [Finset.mem_antidiagonal, add_tsub_cancel_of_le hle]
  · rw [if_neg hle, Finset.sum_eq_zero]
    intro ab hab
    rw [MvPowerSeries.coeff_X]
    split_ifs with h1
    · exfalso; apply hle
      have hsum : ab.1 + ab.2 = β := Finset.mem_antidiagonal.mp hab
      rw [← hsum, h1]
      intro s; simp
    · simp

private lemma mvPowerSeries_decomp_ker {σ K : Type*} [Fintype σ] [CommRing K]
    (f : MvPowerSeries σ K) (hf : MvPowerSeries.constantCoeff f = 0) :
    ∃ g : σ → MvPowerSeries σ K, f = ∑ i : σ, MvPowerSeries.X i * g i := by
  let eqv : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let g : σ → MvPowerSeries σ K := fun (i : σ) (α : σ →₀ ℕ) =>
    if ∀ j : σ, eqv j < eqv i → ((α + Finsupp.single i 1 : σ →₀ ℕ) j) = 0
    then MvPowerSeries.coeff (α + Finsupp.single i 1) f
    else 0
  refine ⟨g, MvPowerSeries.ext fun β => ?_⟩
  rw [map_sum]
  by_cases hβ : β = 0
  · subst hβ
    have h0 : MvPowerSeries.coeff 0 f = 0 := hf
    rw [h0, Finset.sum_eq_zero]
    intro i _
    rw [MvPowerSeries.coeff_zero_X_mul]
  · have hne : (β.support.image eqv).Nonempty :=
      Finset.Nonempty.image (Finsupp.support_nonempty_iff.mpr hβ) eqv
    let kmin : Fin (Fintype.card σ) := (β.support.image eqv).min' hne
    let i₀ : σ := eqv.symm kmin
    have hi₀_mem : i₀ ∈ β.support := by
      rcases Finset.mem_image.mp (Finset.min'_mem _ hne) with ⟨j, hj, hjeq⟩
      have hji : j = i₀ := by
        dsimp only [i₀, kmin]; rw [← hjeq, Equiv.symm_apply_apply]
      exact hji ▸ hj
    have hi₀_pos : 1 ≤ β i₀ :=
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi₀_mem)
    have hi₀_min : ∀ j : σ, eqv j < eqv i₀ → β j = 0 := by
      intro j hj
      rw [Equiv.apply_symm_apply] at hj
      by_contra hne0
      have hmem : eqv j ∈ β.support.image eqv :=
        Finset.mem_image_of_mem eqv (Finsupp.mem_support_iff.mpr hne0)
      exact not_le_of_gt hj (Finset.min'_le _ _ hmem)
    rw [Finset.sum_eq_single i₀]
    · have hle : Finsupp.single i₀ 1 ≤ β := by
        intro s
        by_cases hs : s = i₀
        · subst hs; simpa using hi₀_pos
        · simp [Finsupp.single_eq_of_ne hs]
      have hadd : β - Finsupp.single i₀ 1 + Finsupp.single i₀ 1 = β := tsub_add_cancel_of_le hle
      rw [mvCoeff_X_mul]
      simp only [hle, ↓reduceIte]
      change MvPowerSeries.coeff β f = g i₀ (β - Finsupp.single i₀ 1)
      dsimp only [g]
      rw [hadd, if_pos hi₀_min]
    · intro i _ hine
      rw [mvCoeff_X_mul]
      by_cases hle : Finsupp.single i 1 ≤ β
      · simp only [hle, ↓reduceIte]
        have hadd : β - Finsupp.single i 1 + Finsupp.single i 1 = β := tsub_add_cancel_of_le hle
        change g i (β - Finsupp.single i 1) = 0
        dsimp only [g]
        rw [hadd, if_neg]
        intro hmin
        have hlt : eqv i₀ < eqv i := by
          have hne_eqv : eqv i₀ ≠ eqv i := eqv.injective.ne hine.symm
          have hle_eqv : eqv i₀ ≤ eqv i := by
            rw [Equiv.apply_symm_apply]
            refine Finset.min'_le _ _ (Finset.mem_image_of_mem eqv ?_)
            rw [Finsupp.mem_support_iff]
            have h1 : 1 ≤ β i := by simpa using hle i
            omega
          exact lt_of_le_of_ne hle_eqv hne_eqv
        have h0 := hmin i₀ hlt
        omega
      · simp [hle]
    · intro hmem; exact (hmem (Finset.mem_univ i₀)).elim

private lemma automatic_continuous_mvCoeff {σ K : Type*} [Finite σ] [NontriviallyNormedField K]
    (u : UniformSpace (MvPowerSeries σ K))
    (hLin : IsCompleteLinearlyAdicUniformity u)
    (hCont : @Continuous K (MvPowerSeries σ K) inferInstance u.toTopologicalSpace
      (MvPowerSeries.C : K →+* MvPowerSeries σ K))
    (α : σ →₀ ℕ) :
    @Continuous (MvPowerSeries σ K) K u.toTopologicalSpace inferInstance
      (MvPowerSeries.coeff α) := by
  cases nonempty_fintype σ
  let _ : UniformSpace (MvPowerSeries σ K) := u
  rcases hLin with ⟨hUG, hComp, hT2, hTR, A₀, I, hA₀open, hAdic⟩
  have hDef : IsRingOfDefinitionWithIdeal (MvPowerSeries σ K) A₀ I := ⟨hTR, hA₀open, hAdic⟩
  have hφ : Continuous (MvPowerSeries.constantCoeff : MvPowerSeries σ K →+* K) :=
    automatic_continuous_augmentation hDef hCont MvPowerSeries.constantCoeff
      (fun c => MvPowerSeries.constantCoeff_C c)
      (fun f hf hu => by
        have hcu : IsUnit (MvPowerSeries.constantCoeff f) :=
          MvPowerSeries.isUnit_iff_constantCoeff.mp hu
        rw [hf] at hcu
        exact not_isUnit_zero hcu)
  rcases exists_norm_pos_lt_one K with ⟨ϖ, hϖ0, hϖ1⟩
  rcases huber_automatic_tate_reduction hDef hCont hϖ0 hϖ1 with
    ⟨k, hπA, _, _, hOpen, hBasis, _, hLoc, _⟩
  have hϖ_ne : ϖ ≠ 0 := norm_pos_iff.mp hϖ0
  let π : MvPowerSeries σ K := MvPowerSeries.C (ϖ ^ k)
  let πinv : MvPowerSeries σ K := MvPowerSeries.C ((ϖ ^ k)⁻¹)
  have hπinv : πinv * π = 1 := by
    rw [← map_mul, inv_mul_cancel₀ (pow_ne_zero k hϖ_ne), map_one]
  let H : AddSubgroup (MvPowerSeries σ K) :=
    (MvPowerSeries.constantCoeff : MvPowerSeries σ K →+* K).toAddMonoidHom.ker
  have hH_closed : IsClosed (H : Set (MvPowerSeries σ K)) :=
    isClosed_singleton.preimage hφ
  have hH_mul : ∀ (c : MvPowerSeries σ K) (y : MvPowerSeries σ K), y ∈ H → c * y ∈ H := by
    intro c y hy
    have hy0 : MvPowerSeries.constantCoeff y = 0 := hy
    change MvPowerSeries.constantCoeff (c * y) = 0
    rw [map_mul, hy0, mul_zero]
  have he : ∀ (i : σ) (a : MvPowerSeries σ K), MvPowerSeries.X i * a ∈ H := fun i a => by
    change MvPowerSeries.constantCoeff (MvPowerSeries.X i * a) = 0
    simp [MvPowerSeries.constantCoeff_X]
  rcases baire_open_decomposition hπA hπinv hOpen hBasis hLoc hH_closed
    (hH_mul π) (hH_mul πinv) MvPowerSeries.X he mvPowerSeries_decomp_ker with ⟨C, hDecomp⟩
  have hCφ : Continuous fun f : MvPowerSeries σ K =>
      MvPowerSeries.C (MvPowerSeries.constantCoeff f) := hCont.comp hφ
  have hdeg : ∀ d : ℕ, ∀ β : σ →₀ ℕ, (β.sum fun _ n => n) = d →
      Continuous (MvPowerSeries.coeff β : MvPowerSeries σ K → K) := by
    intro d
    induction d with
    | zero =>
      intro β hβ
      have hβ0 : β = 0 := by
        ext i
        by_contra hne
        have hmem : i ∈ β.support := Finsupp.mem_support_iff.mpr hne
        have hle : β i ≤ β.sum fun _ n => n :=
          Finset.single_le_sum (f := fun s => β s) (fun _ _ => Nat.zero_le _) hmem
        have hpos : 0 < β i := Nat.pos_of_ne_zero hne
        rw [hβ] at hle
        omega
      subst hβ0
      exact hφ
    | succ d ih =>
      intro β hβ
      have hcard_pos : 0 < Fintype.card σ := by
        have hne : β ≠ 0 := by rintro rfl; simp at hβ
        rcases Finsupp.support_nonempty_iff.mpr hne with ⟨i, _⟩
        exact Fintype.card_pos_iff.mpr ⟨i⟩
      have hcont0 : ContinuousAt (MvPowerSeries.coeff β : MvPowerSeries σ K → K) 0 := by
        rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
        intro ε hε
        let δ : ℝ := ε / ((Fintype.card σ : ℝ) + 1)
        have hδ : 0 < δ := div_pos hε (by positivity)
        have hprev : ∀ i : σ, ∃ mi : ℕ,
            ∀ g ∈ scaledSubring A₀ π mi,
              (Finsupp.single i 1 ≤ β → ‖MvPowerSeries.coeff (β - Finsupp.single i 1) g‖ < δ) := by
          intro i
          by_cases hle : Finsupp.single i 1 ≤ β
          · have hsub_deg : ((β - Finsupp.single i 1).sum fun _ n => n) = d := by
              have hadd : β - Finsupp.single i 1 + Finsupp.single i 1 = β :=
                tsub_add_cancel_of_le hle
              have hs : (β.sum fun _ n => n) =
                  ((β - Finsupp.single i 1).sum fun _ n => n) +
                    ((Finsupp.single i 1).sum fun _ n => n) := by
                conv_lhs => rw [← hadd]
                exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
              simp at hs
              omega
            have hci := (ih (β - Finsupp.single i 1) hsub_deg).continuousAt (x := 0)
            have hmem : (MvPowerSeries.coeff (β - Finsupp.single i 1)) ⁻¹'
                Metric.ball (0 : K) δ ∈ nhds (0 : MvPowerSeries σ K) :=
              hci.preimage_mem_nhds (by simpa using Metric.ball_mem_nhds (0 : K) hδ)
            rcases hBasis _ hmem with ⟨mi, hmi⟩
            refine ⟨mi, fun g hg _ => ?_⟩
            have hball : MvPowerSeries.coeff (β - Finsupp.single i 1) g ∈ Metric.ball (0 : K) δ :=
              hmi hg
            rwa [Metric.mem_ball, dist_zero_right] at hball
          · exact ⟨0, fun _ _ h => (hle h).elim⟩
        choose mi hmi using hprev
        let m : ℕ := Finset.univ.sup mi
        have hpreC : (fun f : MvPowerSeries σ K =>
            MvPowerSeries.C (MvPowerSeries.constantCoeff f)) ⁻¹'
            scaledSubring A₀ π (C + m) ∈ nhds (0 : MvPowerSeries σ K) :=
          hCφ.continuousAt.preimage_mem_nhds (by
            rw [map_zero, map_zero]
            exact (hOpen (C + m)).mem_nhds (zero_mem_scaledSubring A₀ π (C + m)))
        rcases hBasis _ hpreC with ⟨m', hm'⟩
        let m₀ : ℕ := max (C + m) m'
        refine Filter.mem_of_superset
          ((hOpen m₀).mem_nhds (zero_mem_scaledSubring A₀ π m₀)) fun f hf => ?_
        change dist (MvPowerSeries.coeff β f) 0 < ε
        rw [dist_zero_right]
        let z : MvPowerSeries σ K := f - MvPowerSeries.C (MvPowerSeries.constantCoeff f)
        have hzH : z ∈ H := by
          change MvPowerSeries.constantCoeff z = 0
          simp [z]
        have hzC : z ∈ scaledSubring A₀ π (C + m) :=
          sub_mem_scaledSubring
            (scaledSubring_anti hπA (le_max_left _ _) hf)
            (hm' (scaledSubring_anti hπA (le_max_right _ _) hf))
        rcases hDecomp m z hzH hzC with ⟨G, hG, hzeq⟩
        have hβ_ne : β ≠ 0 := by rintro rfl; simp at hβ
        have hfz : MvPowerSeries.coeff β f = MvPowerSeries.coeff β z := by
          classical
          dsimp only [z]
          rw [map_sub, MvPowerSeries.coeff_C, if_neg hβ_ne, sub_zero]
        rw [hfz, hzeq, map_sum]
        have hsum_le : ‖∑ i : σ, MvPowerSeries.coeff β (MvPowerSeries.X i * G i)‖ ≤
            ∑ _i : σ, δ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [mvCoeff_X_mul]
          by_cases hle : Finsupp.single i 1 ≤ β
          · simp only [hle, ↓reduceIte]
            exact (hmi i (G i)
              (scaledSubring_anti hπA (Finset.le_sup (Finset.mem_univ i)) (hG i)) hle).le
          · simp [hle, hδ.le]
        refine lt_of_le_of_lt hsum_le ?_
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, δ]
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        linarith
      exact continuous_of_continuousAt_zero (MvPowerSeries.coeff β).toAddMonoidHom hcont0
  exact hdeg (α.sum fun _ n => n) α rfl

/-- **Automatic Continuity of the Constant Coefficient.** For any nontrivially normed field `K`,
every complete separated linearly adic ring uniformity on `PowerSeries K` with continuous
`PowerSeries.C : K →+* PowerSeries K` makes `PowerSeries.constantCoeff : PowerSeries K →+* K`
continuous. -/
theorem automatic_continuous_constantCoeff {K : Type*} [NontriviallyNormedField K]
    (u : UniformSpace (PowerSeries K))
    (hLin : IsCompleteLinearlyAdicUniformity u)
    (hCont : @Continuous K (PowerSeries K) inferInstance u.toTopologicalSpace
      (PowerSeries.C : K →+* PowerSeries K)) :
    @Continuous (PowerSeries K) K u.toTopologicalSpace inferInstance PowerSeries.constantCoeff :=
  automatic_continuous_mvCoeff (σ := Unit) u hLin hCont 0

/-- **Automatic Continuity of All Power-Series Coefficients.** For any nontrivially normed field
`K`, every complete separated linearly adic ring uniformity on `PowerSeries K` with continuous
`PowerSeries.C : K →+* PowerSeries K` makes `PowerSeries.coeff n : PowerSeries K → K` continuous
for every `n : ℕ`. -/
theorem automatic_continuous_coeff {K : Type*} [NontriviallyNormedField K]
    (u : UniformSpace (PowerSeries K))
    (hLin : IsCompleteLinearlyAdicUniformity u)
    (hCont : @Continuous K (PowerSeries K) inferInstance u.toTopologicalSpace
      (PowerSeries.C : K →+* PowerSeries K))
    (n : ℕ) :
    @Continuous (PowerSeries K) K u.toTopologicalSpace inferInstance (PowerSeries.coeff n) :=
  automatic_continuous_mvCoeff (σ := Unit) u hLin hCont (Finsupp.single () n)

/-- Diagonal obstruction for multivariate formal power series: no linearly adic topology on
`MvPowerSeries σ K` (for nonempty `σ` and nontrivially normed `K`, with no completeness or
separation assumed) can make both `MvPowerSeries.C` and all pure-variable coefficient maps
`MvPowerSeries.coeff (Finsupp.single i₀ n)` continuous. -/
private lemma no_linearlyAdic_mvPowerSeries_continuous_coeff {σ K : Type*}
    [NontriviallyNormedField K] (i₀ : σ)
    [τ : TopologicalSpace (MvPowerSeries σ K)]
    (hLin : IsLinearlyAdicRing (MvPowerSeries σ K))
    (hContC : Continuous (MvPowerSeries.C : K →+* MvPowerSeries σ K))
    (hContCoeff : ∀ n : ℕ, Continuous (MvPowerSeries.coeff (Finsupp.single i₀ n) :
      MvPowerSeries σ K → K)) :
    False := by
  rcases hLin with ⟨hTR, A₀, I, hOpenA, hAdic⟩
  rcases exists_norm_pos_lt_one K with ⟨ϖ, hϖ0, hϖ1⟩
  have hϖ_ne : ϖ ≠ 0 := norm_pos_iff.mp hϖ0
  rcases huber_automatic_tate_reduction ⟨hTR, hOpenA, hAdic⟩ hContC hϖ0 hϖ1 with
    ⟨k, _, _, _, _, hBasis, _, hLoc, _⟩
  let q : K := ϖ ^ k
  have hq_ne : q ≠ 0 := pow_ne_zero k hϖ_ne
  let π : MvPowerSeries σ K := MvPowerSeries.C q
  have hbound : ∀ n : ℕ, ∃ m : ℕ,
      ∀ f ∈ scaledSubring A₀ π m,
        ‖MvPowerSeries.coeff (Finsupp.single i₀ n) f‖ < 1 := by
    intro n
    have hpre : (MvPowerSeries.coeff (Finsupp.single i₀ n)) ⁻¹' Metric.ball (0 : K) 1 ∈
        nhds (0 : MvPowerSeries σ K) :=
      (hContCoeff n).continuousAt.preimage_mem_nhds
        (by simpa using Metric.ball_mem_nhds (0 : K) zero_lt_one)
    rcases hBasis _ hpre with ⟨m, hm⟩
    exact ⟨m, fun f hf => by simpa using hm hf⟩
  choose m hm using hbound
  classical
  let fStar : MvPowerSeries σ K := fun α =>
    if α.support ⊆ {i₀} then q⁻¹ ^ (m (α i₀) + α i₀) * ϖ⁻¹ else 0
  rcases hLoc fStar with ⟨N, hN⟩
  have hmem : π ^ m N * (π ^ N * fStar) ∈ scaledSubring A₀ π (m N) := ⟨π ^ N * fStar, hN, rfl⟩
  have hlt : ‖MvPowerSeries.coeff (Finsupp.single i₀ N) (π ^ m N * (π ^ N * fStar))‖ < 1 :=
    hm N _ hmem
  have hsub : (Finsupp.single i₀ N).support ⊆ {i₀} := Finsupp.support_single_subset
  have hcoeff_star : MvPowerSeries.coeff (Finsupp.single i₀ N) fStar =
      q⁻¹ ^ (m N + N) * ϖ⁻¹ := by
    change fStar (Finsupp.single i₀ N) = _
    simp only [fStar, if_pos hsub, Finsupp.single_eq_same]
  have hval : MvPowerSeries.coeff (Finsupp.single i₀ N) (π ^ m N * (π ^ N * fStar)) = ϖ⁻¹ := by
    rw [← mul_assoc, ← pow_add]
    simp only [π, ← map_pow, MvPowerSeries.coeff_C_mul, hcoeff_star, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hq_ne, one_pow, one_mul]
  rw [hval, norm_inv] at hlt
  have hgt : 1 < ‖ϖ‖⁻¹ := (one_lt_inv₀ hϖ0).mpr hϖ1
  exact not_lt_of_gt hgt hlt

/-- **Multivariate Impossibility Theorem.** For every nontrivially normed field `K` and every
finite nonempty variable set `σ`, `MvPowerSeries σ K` admits no complete separated Huber ring
uniformity (indeed, no complete separated linearly adic ring uniformity) for which the constant
inclusion `MvPowerSeries.C : K →+* MvPowerSeries σ K` is continuous. -/
theorem no_complete_huber_topology_mvPowerSeries (σ K : Type*) [Finite σ] [hσ : Nonempty σ]
    [NontriviallyNormedField K] :
    ¬ ∃ u : UniformSpace (MvPowerSeries σ K),
        IsCompleteHuberUniformity u ∧
        @Continuous K (MvPowerSeries σ K) inferInstance u.toTopologicalSpace
          (MvPowerSeries.C : K →+* MvPowerSeries σ K) := by
  rintro ⟨u, hHub, hCont⟩
  rcases hσ with ⟨i₀⟩
  have hLin := isCompleteLinearlyAdic_of_isCompleteHuber hHub
  exact @no_linearlyAdic_mvPowerSeries_continuous_coeff σ K _ i₀ u.toTopologicalSpace hLin.2.2.2
    hCont (fun n => automatic_continuous_mvCoeff u hLin hCont (Finsupp.single i₀ n))

/-- **Univariate Linearly-Adic Impossibility Theorem.** For every nontrivially normed field `K`
(complete or not), `PowerSeries K` admits no complete separated topological ring uniformity having
an open `I`-adic subring (for any ideal `I`, finitely generated or not) and continuous
`PowerSeries.C : K →+* PowerSeries K`. -/
theorem no_complete_linearlyAdic_topology_valued (K : Type*) [NontriviallyNormedField K] :
    ¬ ∃ u : UniformSpace (PowerSeries K),
        IsCompleteLinearlyAdicUniformity u ∧
        @Continuous K (PowerSeries K) inferInstance u.toTopologicalSpace
          (PowerSeries.C : K →+* PowerSeries K) := by
  rintro ⟨u, hLin, hCont⟩
  exact @no_linearlyAdic_mvPowerSeries_continuous_coeff Unit K _ () u.toTopologicalSpace
    hLin.2.2.2 hCont (fun n => automatic_continuous_coeff u hLin hCont n)

/-- **Univariate Huber Impossibility Theorem over Nontrivially Normed Fields.** For every
nontrivially normed field `K` (complete or not), `PowerSeries K` admits no complete separated
Huber ring uniformity making `PowerSeries.C : K →+* PowerSeries K` continuous. -/
theorem no_complete_huber_topology_valued (K : Type*) [NontriviallyNormedField K] :
    ¬ ∃ u : UniformSpace (PowerSeries K),
        IsCompleteHuberUniformity u ∧
        @Continuous K (PowerSeries K) inferInstance u.toTopologicalSpace
          (PowerSeries.C : K →+* PowerSeries K) := by
  rintro ⟨u, hHub, hCont⟩
  exact no_complete_linearlyAdic_topology_valued K
    ⟨u, isCompleteLinearlyAdic_of_isCompleteHuber hHub, hCont⟩

/-- **Main Theorem (Negative Resolution of MathOverflow 436946).** For every prime `p`, the formal
power series ring `ℚ_p[[X]]` admits no complete separated Huber (or `f`-adic) ring uniformity for
which the coefficient inclusion `PowerSeries.C : ℚ_p →+* ℚ_p[[X]]` is continuous. -/
theorem no_complete_huber_topology_padic (p : ℕ) [Fact p.Prime] :
    ¬ ∃ u : UniformSpace (PowerSeries ℚ_[p]),
        IsCompleteHuberUniformity u ∧
        @Continuous ℚ_[p] (PowerSeries ℚ_[p]) inferInstance u.toTopologicalSpace
          (PowerSeries.C : ℚ_[p] →+* PowerSeries ℚ_[p]) :=
  no_complete_huber_topology_valued ℚ_[p]

/-- **Non-Banachability of `K[[X]]` over Any Nontrivially Normed Ultrametric Field.** For every
nontrivially normed ultrametric field `K` (in particular `ℚ_p` for every prime `p`),
`PowerSeries K` admits no complete ultrametric `NormedCommRing` structure for which
`PowerSeries.C : K →+* PowerSeries K` is continuous. -/
theorem no_complete_ultrametric_normedRing_powerSeries (K : Type*) [NontriviallyNormedField K]
    (B : Type*) [NormedCommRing B] [IsUltrametricDist B] [CompleteSpace B]
    (e : PowerSeries K ≃+* B) :
    ¬ Continuous ((e : PowerSeries K →+* B).comp (PowerSeries.C : K →+* PowerSeries K)) := by
  intro hContB
  let uA : UniformSpace (PowerSeries K) := UniformSpace.comap e inferInstance
  let _ : UniformSpace (PowerSeries K) := uA
  have huInd : IsUniformInducing (e : PowerSeries K → B) := ⟨rfl⟩
  have hInd : Topology.IsInducing (e : PowerSeries K → B) := huInd.isInducing
  have hUG : IsUniformAddGroup (PowerSeries K) := IsUniformAddGroup.comap e.toAddMonoidHom
  have hComp : CompleteSpace (PowerSeries K) :=
    (huInd.completeSpace_congr e.surjective).mpr inferInstance
  have hEmb : Topology.IsEmbedding (e : PowerSeries K → B) := ⟨hInd, e.injective⟩
  have hT2 : T2Space (PowerSeries K) := hEmb.t2Space
  have hMul : Continuous fun fg : PowerSeries K × PowerSeries K => fg.1 * fg.2 := by
    rw [hInd.continuous_iff]
    change Continuous fun fg : PowerSeries K × PowerSeries K => e (fg.1 * fg.2)
    have heq : (fun fg : PowerSeries K × PowerSeries K => e (fg.1 * fg.2)) =
        fun fg => e fg.1 * e fg.2 := funext fun fg => map_mul e fg.1 fg.2
    rw [heq]
    exact (hInd.continuous.comp continuous_fst).mul (hInd.continuous.comp continuous_snd)
  have _ : IsTopologicalRing (PowerSeries K) :=
    { toContinuousAdd := inferInstance
      toContinuousMul := ⟨hMul⟩
      toContinuousNeg := inferInstance }
  have hContC : Continuous (PowerSeries.C : K →+* PowerSeries K) :=
    hInd.continuous_iff.mpr hContB
  rcases exists_norm_pos_lt_one K with ⟨ϖ, hϖ0, hϖ1⟩
  have hϖ_ne : ϖ ≠ 0 := norm_pos_iff.mp hϖ0
  have htend : Filter.Tendsto (fun n : ℕ => e (PowerSeries.C (ϖ ^ n)))
      Filter.atTop (nhds 0) := by
    have hc := (hContB.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hϖ1)
    rwa [RingHom.comp_apply, map_zero, map_zero] at hc
  rcases Filter.eventually_atTop.mp
    (htend.eventually (Metric.ball_mem_nhds (0 : B) (by norm_num : (0 : ℝ) < 1 / 2)))
    with ⟨k, hk⟩
  let π : PowerSeries K := PowerSeries.C (ϖ ^ k)
  have hπ_lt : ‖e π‖ < 1 / 2 := by
    have h : dist (e π) 0 < 1 / 2 := hk k le_rfl
    rwa [dist_zero_right] at h
  let A₀ : Subring (PowerSeries K) :=
    { carrier := {f | ∀ b : B, ‖e f * b‖ ≤ ‖b‖}
      mul_mem' := fun {f₁ f₂} h₁ h₂ b => by
        rw [map_mul, mul_assoc]; exact (h₁ (e f₂ * b)).trans (h₂ b)
      one_mem' := fun b => by rw [map_one, one_mul]
      add_mem' := fun {f₁ f₂} h₁ h₂ b => by
        rw [map_add, add_mul]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h₁ b) (h₂ b))
      zero_mem' := fun b => by rw [map_zero, zero_mul, norm_zero]; exact norm_nonneg b
      neg_mem' := fun {f} hf b => by rw [map_neg, neg_mul, norm_neg]; exact hf b }
  have hle1 : ∀ f : PowerSeries K, ‖e f‖ ≤ 1 → f ∈ A₀ := fun f hf b =>
    (norm_mul_le (e f) b).trans (mul_le_of_le_one_left (norm_nonneg b) hf)
  have hπA : π ∈ A₀ := hle1 π (hπ_lt.le.trans (by norm_num))
  have hA₀_open : IsOpen (A₀ : Set (PowerSeries K)) := by
    have hBopen : IsOpen {x : B | ∀ b : B, ‖x * b‖ ≤ ‖b‖} := by
      rw [Metric.isOpen_iff]
      intro x hx
      refine ⟨1, zero_lt_one, fun x' hx' b => ?_⟩
      have hd : ‖x' - x‖ ≤ 1 := by
        have h := Metric.mem_ball.mp hx'
        rw [dist_eq_norm] at h; exact h.le
      have hrew : x' * b = (x' - x) * b + x * b := by ring
      rw [hrew]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg b) hd)) (hx b))
    exact hBopen.preimage hInd.continuous
  let x₀ : A₀ := ⟨π, hπA⟩
  let I : Ideal A₀ := Ideal.span ({x₀} : Set A₀)
  let πinv : PowerSeries K := PowerSeries.C ((ϖ ^ k)⁻¹)
  have hinv : πinv * π = 1 := by
    simp only [π, πinv, ← map_mul, inv_mul_cancel₀ (pow_ne_zero k hϖ_ne), map_one]
  have hinv' : π * πinv = 1 := mul_comm πinv π ▸ hinv
  have hIopen : ∀ m : ℕ, IsOpen (idealImage A₀ (I ^ m)) := fun m => by
    rw [span_singleton_pow_image]
    have heq : scaledSubring A₀ π m =
        (fun z : PowerSeries K => πinv ^ m * z) ⁻¹' (A₀ : Set (PowerSeries K)) := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        change πinv ^ m * (π ^ m * y) ∈ A₀
        rwa [← mul_assoc, ← mul_pow, hinv, one_pow, one_mul]
      · intro hz
        exact ⟨πinv ^ m * z, hz, by rw [← mul_assoc, ← mul_pow, hinv', one_pow, one_mul]⟩
    rw [heq]
    exact hA₀_open.preimage (continuous_const.mul continuous_id)
  have hpow_le : ∀ (m : ℕ) (b : B), ‖e (π ^ m) * b‖ ≤ ((1 : ℝ) / 2) ^ m * ‖b‖ := by
    intro m
    induction m with
    | zero => intro b; simp
    | succ m ih =>
      intro b
      rw [pow_succ', map_mul, mul_assoc, pow_succ ((1 : ℝ) / 2) m]
      calc ‖e π * (e (π ^ m) * b)‖
          ≤ ‖e π‖ * ‖e (π ^ m) * b‖ := norm_mul_le _ _
        _ ≤ (1 / 2) * (((1 : ℝ) / 2) ^ m * ‖b‖) :=
            mul_le_mul hπ_lt.le (ih b) (norm_nonneg _) (by norm_num)
        _ = ((1 : ℝ) / 2) ^ m * (1 / 2) * ‖b‖ := by ring
  have hIbasis : ∀ U ∈ nhds (0 : PowerSeries K), ∃ m : ℕ, idealImage A₀ (I ^ m) ⊆ U := by
    intro U hU
    rw [hInd.nhds_eq_comap, map_zero, Filter.mem_comap] at hU
    rcases hU with ⟨V, hV, hVU⟩
    rcases Metric.mem_nhds_iff.mp hV with ⟨ε, hε, hεV⟩
    have h0 : Filter.Tendsto (fun m : ℕ => ((1 : ℝ) / 2) ^ m * (‖(1 : B)‖ + 1))
        Filter.atTop (nhds 0) := by
      simpa using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 : ℝ) / 2 < 1)).mul_const (‖(1 : B)‖ + 1)
    rcases Filter.eventually_atTop.mp (h0.eventually (gt_mem_nhds hε)) with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [span_singleton_pow_image]
    rintro f ⟨y, hy, rfl⟩
    apply hVU (hεV _)
    rw [Metric.mem_ball, dist_zero_right, map_mul]
    have hy1 : ‖e y‖ ≤ ‖(1 : B)‖ + 1 := by
      have h := hy 1; rw [mul_one] at h; linarith
    exact lt_of_le_of_lt
      ((hpow_le m (e y)).trans (mul_le_mul_of_nonneg_left hy1 (by positivity)))
      (hm m le_rfl)
  have hDef : IsRingOfDefinitionWithIdeal (PowerSeries K) A₀ I :=
    isRingOfDefinition_of_open_basis A₀ I hIopen hIbasis
  have hHub : IsHuberRing (PowerSeries K) :=
    isHuberRing_of_isRingOfDefinition hDef (Submodule.fg_span_singleton x₀)
  exact no_complete_huber_topology_valued K ⟨uA, ⟨hUG, hComp, hT2, hHub⟩, hContC⟩

/-! ### Section 3. Completeness-Free Obstructions and the Coefficientwise Product Topology -/

/-- **Completeness-Free Continuous-Coefficient Obstruction.** For every nontrivially normed field
`K`, `PowerSeries K` admits no Huber ring topology (without assuming completeness or even
Hausdorffness) for which `PowerSeries.C : K →+* PowerSeries K` and every coefficient functional
`PowerSeries.coeff n : PowerSeries K → K` (`n : ℕ`) are continuous. -/
theorem no_huber_topology_continuous_coeff (K : Type*) [NontriviallyNormedField K] :
    ¬ ∃ τ : TopologicalSpace (PowerSeries K),
        @IsHuberRing (PowerSeries K) _ τ ∧
        @Continuous K (PowerSeries K) inferInstance τ (PowerSeries.C : K →+* PowerSeries K) ∧
        ∀ n : ℕ, @Continuous (PowerSeries K) K τ inferInstance (PowerSeries.coeff n) := by
  rintro ⟨τ, hHub, hContC, hContCoeff⟩
  exact @no_linearlyAdic_mvPowerSeries_continuous_coeff Unit K _ () τ
    (@isLinearlyAdic_of_isHuber (PowerSeries K) _ τ hHub) hContC
    (fun n => hContCoeff n)

/-- **Completeness-Free General-Term Vanishing Obstruction.** For every nontrivially normed field
`K`, `PowerSeries K` admits no separated Huber ring topology (complete or not) for which
`PowerSeries.C : K →+* PowerSeries K` is continuous and every formal power series `f` satisfies
`C (coeff n f) * X ^ n → 0` as `n → ∞`. -/
theorem no_huber_topology_term_tendsto_zero (K : Type*) [NontriviallyNormedField K] :
    ¬ ∃ τ : TopologicalSpace (PowerSeries K),
        @T2Space (PowerSeries K) τ ∧
        @IsHuberRing (PowerSeries K) _ τ ∧
        @Continuous K (PowerSeries K) inferInstance τ (PowerSeries.C : K →+* PowerSeries K) ∧
        ∀ f : PowerSeries K,
          Filter.Tendsto
            (fun n : ℕ => PowerSeries.C (PowerSeries.coeff n f) * PowerSeries.X ^ n)
            Filter.atTop (@nhds (PowerSeries K) τ 0) := by
  rintro ⟨τ, hT2, hHub, hContC, hTerm⟩
  let _ : TopologicalSpace (PowerSeries K) := τ
  have _ : T2Space (PowerSeries K) := hT2
  rcases hHub with ⟨hTR, A₀, I, hOpenA, _, hAdic⟩
  rcases exists_norm_pos_lt_one K with ⟨ϖ, hϖ0, hϖ1⟩
  have hϖ_ne : ϖ ≠ 0 := norm_pos_iff.mp hϖ0
  rcases huber_automatic_tate_reduction ⟨hTR, hOpenA, hAdic⟩ hContC hϖ0 hϖ1 with
    ⟨k, _, _, _, _, hBasis, _, _, _⟩
  let q : K := ϖ ^ k
  have hq_ne : q ≠ 0 := pow_ne_zero k hϖ_ne
  let π : PowerSeries K := PowerSeries.C q
  have hescape : ∀ n : ℕ, ∃ m : ℕ, (PowerSeries.X : PowerSeries K) ^ n ∉ scaledSubring A₀ π m := by
    intro n
    have hxn : (PowerSeries.X : PowerSeries K) ^ n ≠ 0 := by
      intro h0
      have hc := congrArg (PowerSeries.coeff n) h0
      simp [PowerSeries.coeff_X_pow] at hc
    rcases t2_separation hxn.symm with ⟨U, _, hUopen, _, h0U, hxnV, hdisj⟩
    rcases hBasis U (hUopen.mem_nhds h0U) with ⟨m, hm⟩
    refine ⟨m, fun hmem => Set.disjoint_left.mp hdisj (hm hmem) hxnV⟩
  choose m hm using hescape
  let f : PowerSeries K := PowerSeries.mk fun n => q⁻¹ ^ m n
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      PowerSeries.C (PowerSeries.coeff n f) * PowerSeries.X ^ n ∈ (A₀ : Set (PowerSeries K)) :=
    (hTerm f).eventually (hOpenA.mem_nhds A₀.zero_mem)
  rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
  have hNA : PowerSeries.C (q⁻¹ ^ m N) * PowerSeries.X ^ N ∈ A₀ := by
    simpa [f, PowerSeries.coeff_mk] using hN N le_rfl
  refine hm N ⟨PowerSeries.C (q⁻¹ ^ m N) * PowerSeries.X ^ N, hNA, ?_⟩
  simp only [π, ← map_pow, ← mul_assoc, ← map_mul, ← mul_pow, mul_inv_cancel₀ hq_ne,
    one_pow, map_one, one_mul]

/-- **Completeness-Free Partial-Sum Convergence Obstruction.** For every nontrivially normed field
`K`, `PowerSeries K` admits no separated Huber ring topology (complete or not) making
`PowerSeries.C : K →+* PowerSeries K` continuous in which every formal power series is the limit
of its polynomial partial sums `polyPartialSum f N → f`. -/
theorem no_huber_topology_partialSum_tendsto (K : Type*) [NontriviallyNormedField K] :
    ¬ ∃ τ : TopologicalSpace (PowerSeries K),
        @T2Space (PowerSeries K) τ ∧
        @IsHuberRing (PowerSeries K) _ τ ∧
        @Continuous K (PowerSeries K) inferInstance τ (PowerSeries.C : K →+* PowerSeries K) ∧
        ∀ f : PowerSeries K,
          Filter.Tendsto (polyPartialSum f) Filter.atTop (@nhds (PowerSeries K) τ f) := by
  rintro ⟨τ, hT2, hHub, hContC, hPS⟩
  refine no_huber_topology_term_tendsto_zero K ⟨τ, hT2, hHub, hContC, fun f => ?_⟩
  let _ : TopologicalSpace (PowerSeries K) := τ
  have _ : IsTopologicalRing (PowerSeries K) := hHub.1
  have h1 : Filter.Tendsto (fun N : ℕ => polyPartialSum f (N + 1)) Filter.atTop (nhds f) :=
    (hPS f).comp (Filter.tendsto_add_atTop_nat 1)
  have hsub : Filter.Tendsto
      (fun N : ℕ => polyPartialSum f (N + 1) - polyPartialSum f N) Filter.atTop (nhds 0) := by
    simpa using h1.sub (hPS f)
  refine hsub.congr fun N => ?_
  simp only [polyPartialSum, Finset.sum_range_succ, add_sub_cancel_left]
  ext k
  simp only [PowerSeries.coeff_monomial, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
    mul_boole]

/-- **Coefficientwise Product Topology Theorem.** For every prime `p`, the product uniformity
on `ℚ_p[[X]]` makes `ℚ_p[[X]]` a complete separated topological ring
and uniform additive group in which `PowerSeries.C : ℚ_p →+* ℚ_p[[X]]` is a topological embedding,
every `PowerSeries.coeff n` is continuous, `PowerSeries.X` is topologically nilpotent, and every
power series is the limit of its polynomial partial sums; yet it is not a Huber ring (and not even
linearly adic). -/
theorem productTopology_properties_and_not_huber (p : ℕ) [Fact p.Prime] :
    let u : UniformSpace (PowerSeries ℚ_[p]) :=
      UniformSpace.comap (fun (f : PowerSeries ℚ_[p]) (n : ℕ) => PowerSeries.coeff n f)
        (Pi.uniformSpace fun _ : ℕ => ℚ_[p])
    @IsUniformAddGroup (PowerSeries ℚ_[p]) u _ ∧
    @CompleteSpace (PowerSeries ℚ_[p]) u ∧
    @T2Space (PowerSeries ℚ_[p]) u.toTopologicalSpace ∧
    @IsTopologicalRing (PowerSeries ℚ_[p]) u.toTopologicalSpace _ ∧
    @Topology.IsInducing ℚ_[p] (PowerSeries ℚ_[p]) inferInstance u.toTopologicalSpace
      (PowerSeries.C : ℚ_[p] →+* PowerSeries ℚ_[p]) ∧
    (∀ n : ℕ, @Continuous (PowerSeries ℚ_[p]) ℚ_[p] u.toTopologicalSpace inferInstance
      (PowerSeries.coeff n)) ∧
    @IsTopologicallyNilpotent (PowerSeries ℚ_[p]) _ u.toTopologicalSpace PowerSeries.X ∧
    (∀ f : PowerSeries ℚ_[p],
      Filter.Tendsto (polyPartialSum f) Filter.atTop
        (@nhds (PowerSeries ℚ_[p]) u.toTopologicalSpace f)) ∧
    ¬ @IsHuberRing (PowerSeries ℚ_[p]) _ u.toTopologicalSpace ∧
    ¬ @IsLinearlyAdicRing (PowerSeries ℚ_[p]) _ u.toTopologicalSpace := by
  let uProd : UniformSpace (PowerSeries ℚ_[p]) :=
    UniformSpace.comap (fun (f : PowerSeries ℚ_[p]) (n : ℕ) => PowerSeries.coeff n f)
      (Pi.uniformSpace fun _ : ℕ => ℚ_[p])
  let _ : UniformSpace (PowerSeries ℚ_[p]) := uProd
  let Φ : PowerSeries ℚ_[p] →+ (ℕ → ℚ_[p]) :=
    { toFun := fun f n => PowerSeries.coeff n f
      map_zero' := by ext n; simp
      map_add' := fun f g => by ext n; simp }
  have huInd : IsUniformInducing Φ := ⟨rfl⟩
  have hInd : Topology.IsInducing Φ := huInd.isInducing
  have hUG : IsUniformAddGroup (PowerSeries ℚ_[p]) := IsUniformAddGroup.comap Φ
  have hSurj : Function.Surjective Φ := fun seq =>
    ⟨PowerSeries.mk seq, funext fun n => PowerSeries.coeff_mk n seq⟩
  have hInj : Function.Injective Φ := fun f g hfg =>
    PowerSeries.ext fun n => congrFun hfg n
  have hComp : CompleteSpace (PowerSeries ℚ_[p]) :=
    (huInd.completeSpace_congr hSurj).mpr inferInstance
  have hEmb : Topology.IsEmbedding Φ := ⟨hInd, hInj⟩
  have hT2 : T2Space (PowerSeries ℚ_[p]) := hEmb.t2Space
  have hCoeff : ∀ n : ℕ, Continuous (PowerSeries.coeff n : PowerSeries ℚ_[p] → ℚ_[p]) :=
    fun n => (continuous_apply n).comp hInd.continuous
  have hMul : Continuous fun fg : PowerSeries ℚ_[p] × PowerSeries ℚ_[p] => fg.1 * fg.2 := by
    rw [hInd.continuous_iff, continuous_pi_iff]
    intro n
    change Continuous fun fg : PowerSeries ℚ_[p] × PowerSeries ℚ_[p] => Φ (fg.1 * fg.2) n
    have heq : (fun fg : PowerSeries ℚ_[p] × PowerSeries ℚ_[p] => Φ (fg.1 * fg.2) n) =
        fun fg => ∑ ij ∈ Finset.antidiagonal n,
          PowerSeries.coeff ij.1 fg.1 * PowerSeries.coeff ij.2 fg.2 :=
      funext fun fg => PowerSeries.coeff_mul n fg.1 fg.2
    rw [heq]
    exact continuous_finsetSum _ fun ij _ =>
      ((hCoeff ij.1).comp continuous_fst).mul ((hCoeff ij.2).comp continuous_snd)
  have hTR : IsTopologicalRing (PowerSeries ℚ_[p]) :=
    { toContinuousAdd := inferInstance
      toContinuousMul := ⟨hMul⟩
      toContinuousNeg := inferInstance }
  have hContC : Continuous (PowerSeries.C : ℚ_[p] →+* PowerSeries ℚ_[p]) := by
    rw [hInd.continuous_iff, continuous_pi_iff]
    intro n
    by_cases hn : n = 0
    · subst hn
      simpa [Φ, PowerSeries.coeff_zero_eq_constantCoeff] using continuous_id'
    · simpa [Φ, PowerSeries.coeff_C, hn] using continuous_const
  have hIndC : Topology.IsInducing (PowerSeries.C : ℚ_[p] →+* PowerSeries ℚ_[p]) := by
    refine Topology.IsInducing.of_comp hContC (hCoeff 0) ?_
    have hid : (PowerSeries.coeff 0 : PowerSeries ℚ_[p] → ℚ_[p]) ∘
        (PowerSeries.C : ℚ_[p] →+* PowerSeries ℚ_[p]) = id := by
      ext c; simp
    rw [hid]
    exact Topology.IsInducing.id
  have hNilpX : IsTopologicallyNilpotent (PowerSeries.X : PowerSeries ℚ_[p]) := by
    rw [IsTopologicallyNilpotent, hInd.tendsto_nhds_iff, tendsto_pi_nhds]
    intro n
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop n] with N hN
    simp [Φ, PowerSeries.coeff_X_pow, hN.ne]
  have hPS : ∀ f : PowerSeries ℚ_[p],
      Filter.Tendsto (polyPartialSum f) Filter.atTop (nhds f) := by
    intro f
    rw [hInd.tendsto_nhds_iff, tendsto_pi_nhds]
    intro n
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop n] with N hN
    change PowerSeries.coeff n f = PowerSeries.coeff n (polyPartialSum f N)
    simp only [polyPartialSum, map_sum, PowerSeries.coeff_monomial]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr hN)]
  have hNotLin : ¬ IsLinearlyAdicRing (PowerSeries ℚ_[p]) := fun hLin =>
    no_complete_linearlyAdic_topology_valued ℚ_[p]
      ⟨uProd, ⟨hUG, hComp, hT2, hLin⟩, hContC⟩
  have hNotHub : ¬ IsHuberRing (PowerSeries ℚ_[p]) := fun hHub =>
    hNotLin (isLinearlyAdic_of_isHuber hHub)
  have _ := hInj
  exact ⟨hUG, hComp, hT2, hTR, hIndC, hCoeff, hNilpX, hPS, hNotHub, hNotLin⟩

/-! ### Section 4. Exact Three-Way Sharpness and Complete Sixteen-Case Classification -/

/-- Reusable ultrametric norm-to-Tate constructor: any non-archimedean submultiplicative norm `ν`
on a commutative `ℚ_p`-algebra `B` with `ν 1 = 1` and homogeneous `p`-scaling `ν (p • b) = p⁻¹ ν b`
induces a metric uniformity making `B` a separated Tate (hence Huber) ring with open ring of
definition `{b | ν b ≤ 1}` and principal ideal of definition `(p)`, and makes `B` complete whenever
`ν` is sequentially Cauchy-complete. -/
private structure UltrametricPadicAlgNorm (p : ℕ) [Fact p.Prime] (B : Type*) [CommRing B] where
  toFun : B → ℝ
  nonneg : ∀ b, 0 ≤ toFun b
  map_zero : toFun 0 = 0
  eq_zero : ∀ b, toFun b = 0 → b = 0
  map_neg : ∀ b, toFun (-b) = toFun b
  add_le : ∀ a b, toFun (a + b) ≤ max (toFun a) (toFun b)
  mul_le : ∀ a b, toFun (a * b) ≤ toFun a * toFun b
  map_one : toFun 1 = 1
  emb : ℚ_[p] →+* B
  map_emb : ∀ c : ℚ_[p], toFun (emb c) = ‖c‖
  map_emb_mul : ∀ (c : ℚ_[p]) (b : B), toFun (emb c * b) = ‖c‖ * toFun b

private structure MetricBox (B : Type*) where
  ms : MetricSpace B

private noncomputable def UltrametricPadicAlgNorm.metricBox {p : ℕ} [Fact p.Prime]
    {B : Type*} [CommRing B] (ν : UltrametricPadicAlgNorm p B) : MetricBox B :=
  ⟨{
  dist a b := ν.toFun (a - b)
  dist_self a := by rw [sub_self, ν.map_zero]
  dist_comm a b := by
    have h : -(a - b) = b - a := by ring
    rw [← h, ν.map_neg]
  dist_triangle a b c := by
    have h : a - c = (a - b) + (b - c) := by ring
    rw [h]
    exact (ν.add_le _ _).trans (max_le_add_of_nonneg (ν.nonneg _) (ν.nonneg _))
  eq_of_dist_eq_zero hab := sub_eq_zero.mp (ν.eq_zero _ hab) }⟩

private def UltrametricPadicAlgNorm.unitBallSubring {p : ℕ} [Fact p.Prime]
    {B : Type*} [CommRing B] (ν : UltrametricPadicAlgNorm p B) : Subring B where
  carrier := {b | ν.toFun b ≤ 1}
  mul_mem' {a b} ha hb := (ν.mul_le a b).trans (mul_le_one₀ ha (ν.nonneg b) hb)
  one_mem' := ν.map_one.le
  add_mem' {a b} ha hb := (ν.add_le a b).trans (max_le ha hb)
  zero_mem' := ν.map_zero.trans_le zero_le_one
  neg_mem' {a} ha := (ν.map_neg a).trans_le ha

private lemma UltrametricPadicAlgNorm.tate_package {p : ℕ} [hp : Fact p.Prime]
    {B : Type*} [CommRing B] (ν : UltrametricPadicAlgNorm p B) :
    let u := ν.metricBox.ms.toUniformSpace
    @IsUniformAddGroup B u _ ∧
    @T2Space B u.toTopologicalSpace ∧
    @IsTateRing B _ u.toTopologicalSpace ∧
    @Topology.IsInducing ℚ_[p] B inferInstance u.toTopologicalSpace ν.emb ∧
    ∃ hmem : ν.emb (p : ℚ_[p]) ∈ ν.unitBallSubring,
      @IsRingOfDefinitionWithIdeal B _ u.toTopologicalSpace ν.unitBallSubring
        (Ideal.span ({(⟨ν.emb (p : ℚ_[p]), hmem⟩ : ν.unitBallSubring)} :
          Set ν.unitBallSubring)) := by
  let _ : MetricSpace B := ν.metricBox.ms
  have hdist : ∀ a b : B, dist a b = ν.toFun (a - b) := fun _ _ => rfl
  have hUG : IsUniformAddGroup B := by
    refine ⟨?_⟩
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    refine ⟨ε, hε, fun {xy₁ xy₂} hxy => ?_⟩
    rw [Prod.dist_eq] at hxy
    have h1 : ν.toFun (xy₁.1 - xy₂.1) < ε := (le_max_left _ _).trans_lt hxy
    have h2 : ν.toFun (xy₁.2 - xy₂.2) < ε := (le_max_right _ _).trans_lt hxy
    have hrew : (xy₁.1 - xy₁.2) - (xy₂.1 - xy₂.2) =
        (xy₁.1 - xy₂.1) + -(xy₁.2 - xy₂.2) := by ring
    rw [hdist, hrew]
    refine lt_of_le_of_lt (ν.add_le _ _) ?_
    rw [ν.map_neg]
    exact max_lt h1 h2
  have hMul : Continuous fun ab : B × B => ab.1 * ab.2 := by
    rw [continuous_iff_continuousAt]
    rintro ⟨a₀, b₀⟩
    rw [Metric.continuousAt_iff]
    intro ε hε
    let M : ℝ := max (max (ν.toFun a₀) (ν.toFun b₀)) 1 + 1
    have hM1 : 1 < M := by dsimp only [M]; linarith [le_max_right (max (ν.toFun a₀) (ν.toFun b₀)) 1]
    have hMpos : 0 < M := lt_trans zero_lt_one hM1
    let δ : ℝ := min 1 (ε / M)
    have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε hMpos)
    refine ⟨δ, hδ, fun ab hab => ?_⟩
    rw [Prod.dist_eq] at hab
    have ha : ν.toFun (ab.1 - a₀) < δ := (le_max_left _ _).trans_lt hab
    have hb : ν.toFun (ab.2 - b₀) < δ := (le_max_right _ _).trans_lt hab
    have hrew : ab.1 * ab.2 - a₀ * b₀ =
        (ab.1 - a₀) * (ab.2 - b₀) + ((ab.1 - a₀) * b₀ + a₀ * (ab.2 - b₀)) := by ring
    rw [hdist, hrew]
    have h1 : ν.toFun ((ab.1 - a₀) * (ab.2 - b₀)) < ε := by
      refine lt_of_le_of_lt (ν.mul_le _ _) ?_
      have ha1 : ν.toFun (ab.1 - a₀) ≤ 1 := ha.le.trans (min_le_left _ _)
      have hbε : ν.toFun (ab.2 - b₀) < ε :=
        lt_of_lt_of_le hb ((min_le_right _ _).trans (div_le_self hε.le hM1.le))
      calc ν.toFun (ab.1 - a₀) * ν.toFun (ab.2 - b₀)
          ≤ 1 * ν.toFun (ab.2 - b₀) := mul_le_mul_of_nonneg_right ha1 (ν.nonneg _)
        _ < ε := by rwa [one_mul]
    have h2 : ν.toFun ((ab.1 - a₀) * b₀) < ε := by
      refine lt_of_le_of_lt (ν.mul_le _ _) ?_
      have hbM : ν.toFun b₀ ≤ M := by
        dsimp only [M]
        linarith [le_trans (le_max_right (ν.toFun a₀) (ν.toFun b₀))
          (le_max_left (max (ν.toFun a₀) (ν.toFun b₀)) 1)]
      have haε : ν.toFun (ab.1 - a₀) < ε / M := lt_of_lt_of_le ha (min_le_right _ _)
      calc ν.toFun (ab.1 - a₀) * ν.toFun b₀
          ≤ ν.toFun (ab.1 - a₀) * M := mul_le_mul_of_nonneg_left hbM (ν.nonneg _)
        _ < (ε / M) * M := mul_lt_mul_of_pos_right haε hMpos
        _ = ε := div_mul_cancel₀ ε hMpos.ne'
    have h3 : ν.toFun (a₀ * (ab.2 - b₀)) < ε := by
      refine lt_of_le_of_lt (ν.mul_le _ _) ?_
      have haM : ν.toFun a₀ ≤ M := by
        dsimp only [M]
        linarith [le_trans (le_max_left (ν.toFun a₀) (ν.toFun b₀))
          (le_max_left (max (ν.toFun a₀) (ν.toFun b₀)) 1)]
      have hbε : ν.toFun (ab.2 - b₀) < ε / M := lt_of_lt_of_le hb (min_le_right _ _)
      calc ν.toFun a₀ * ν.toFun (ab.2 - b₀)
          ≤ M * ν.toFun (ab.2 - b₀) := mul_le_mul_of_nonneg_right haM (ν.nonneg _)
        _ < M * (ε / M) := mul_lt_mul_of_pos_left hbε hMpos
        _ = ε := mul_div_cancel₀ ε hMpos.ne'
    exact lt_of_le_of_lt (ν.add_le _ _)
      (max_lt h1 (lt_of_le_of_lt (ν.add_le _ _) (max_lt h2 h3)))
  have _ : IsTopologicalRing B :=
    { toContinuousAdd := inferInstance
      toContinuousMul := ⟨hMul⟩
      toContinuousNeg := inferInstance }
  have hIsoEmb : Isometry ν.emb := by
    rw [isometry_iff_dist_eq]
    intro x y
    rw [hdist, ← map_sub, ν.map_emb, dist_eq_norm]
  let A₀ := ν.unitBallSubring
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.out.one_lt
  have hpinv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt1
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hmem : ν.emb (p : ℚ_[p]) ∈ A₀ := by
    change ν.toFun (ν.emb (p : ℚ_[p])) ≤ 1
    rw [ν.map_emb, Padic.norm_p]
    exact hpinv_lt1.le
  let x₀ : A₀ := ⟨ν.emb (p : ℚ_[p]), hmem⟩
  have hball : ∀ m : ℕ, scaledSubring A₀ (ν.emb (p : ℚ_[p])) m =
      {b : B | ν.toFun b ≤ ((p : ℝ)⁻¹) ^ m} := by
    intro m
    ext b
    constructor
    · rintro ⟨y, hy, rfl⟩
      change ν.toFun (ν.emb (p : ℚ_[p]) ^ m * y) ≤ ((p : ℝ)⁻¹) ^ m
      rw [← ν.emb.map_pow, ν.map_emb_mul, norm_pow, Padic.norm_p]
      exact mul_le_of_le_one_right (by positivity) hy
    · intro hb
      refine ⟨ν.emb ((p : ℚ_[p])⁻¹ ^ m) * b, ?_, ?_⟩
      · change ν.toFun (ν.emb ((p : ℚ_[p])⁻¹ ^ m) * b) ≤ 1
        rw [ν.map_emb_mul, norm_pow, norm_inv, Padic.norm_p, inv_inv]
        calc (p : ℝ) ^ m * ν.toFun b
            ≤ (p : ℝ) ^ m * ((p : ℝ)⁻¹) ^ m := mul_le_mul_of_nonneg_left hb (by positivity)
          _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hp_pos.ne', one_pow]
      · rw [← ν.emb.map_pow, ← mul_assoc, ← ν.emb.map_mul, ← mul_pow,
          mul_inv_cancel₀ hp_ne, one_pow, ν.emb.map_one, one_mul]
  have hOpen : ∀ m : ℕ, IsOpen (idealImage A₀ ((Ideal.span ({x₀} : Set A₀)) ^ m)) := fun m => by
    rw [span_singleton_pow_image, hball, Metric.isOpen_iff]
    intro b hb
    refine ⟨((p : ℝ)⁻¹) ^ m, pow_pos (inv_pos.mpr hp_pos) m, fun b' hb' => ?_⟩
    have h1 : ν.toFun (b' - b) ≤ ((p : ℝ)⁻¹) ^ m := (Metric.mem_ball.mp hb').le
    have hrew : b' = (b' - b) + b := by ring
    change ν.toFun b' ≤ ((p : ℝ)⁻¹) ^ m
    rw [hrew]
    exact (ν.add_le _ _).trans (max_le h1 hb)
  have hBasis : ∀ U ∈ nhds (0 : B),
      ∃ m : ℕ, idealImage A₀ ((Ideal.span ({x₀} : Set A₀)) ^ m) ⊆ U := by
    intro U hU
    rcases Metric.mem_nhds_iff.mp hU with ⟨ε, hε, hεU⟩
    have h0 : Filter.Tendsto (fun m : ℕ => ((p : ℝ)⁻¹) ^ m) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hp_pos.le) hpinv_lt1
    rcases Filter.eventually_atTop.mp (h0.eventually (gt_mem_nhds hε)) with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [span_singleton_pow_image, hball]
    intro b hb
    apply hεU
    rw [Metric.mem_ball, hdist, sub_zero]
    exact lt_of_le_of_lt hb (hm m le_rfl)
  have hDef : IsRingOfDefinitionWithIdeal B A₀ (Ideal.span ({x₀} : Set A₀)) :=
    isRingOfDefinition_of_open_basis A₀ (Ideal.span ({x₀} : Set A₀)) hOpen hBasis
  have hHub : IsHuberRing B :=
    isHuberRing_of_isRingOfDefinition hDef (Submodule.fg_span_singleton x₀)
  let up : Bˣ :=
    ⟨ν.emb (p : ℚ_[p]), ν.emb (p : ℚ_[p])⁻¹,
      by rw [← ν.emb.map_mul, mul_inv_cancel₀ hp_ne, ν.emb.map_one],
      by rw [← ν.emb.map_mul, inv_mul_cancel₀ hp_ne, ν.emb.map_one]⟩
  have hNilp : IsTopologicallyNilpotent (up : B) := by
    rw [IsTopologicallyNilpotent, Metric.tendsto_atTop]
    intro ε hε
    have h0 : Filter.Tendsto (fun m : ℕ => ((p : ℝ)⁻¹) ^ m) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hp_pos.le) hpinv_lt1
    rcases Filter.eventually_atTop.mp (h0.eventually (gt_mem_nhds hε)) with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    change ν.toFun (ν.emb (p : ℚ_[p]) ^ n - 0) < ε
    rw [sub_zero, ← ν.emb.map_pow, ν.map_emb, norm_pow, Padic.norm_p]
    exact hN n hn
  exact ⟨hUG, inferInstance, ⟨hHub, up, hNilp⟩, hIsoEmb.isUniformInducing.isInducing, hmem, hDef⟩

/-- Weighted ultrametric Gauss norm on `MvPolynomial ι ℚ_p` assigning norm `p⁻¹` to a
distinguished indeterminate `i₀` and norm `1` to all other indeterminates `i ≠ i₀`. -/
private noncomputable def weightedGaussTerm (p : ℕ) [Fact p.Prime] {ι : Type*} (i₀ : ι)
    (Q : MvPolynomial ι ℚ_[p]) (α : ι →₀ ℕ) : ℝ :=
  ‖MvPolynomial.coeff α Q‖ * ((p : ℝ)⁻¹) ^ (α i₀)

private noncomputable def weightedGaussNorm (p : ℕ) [Fact p.Prime] {ι : Type*} (i₀ : ι)
    (Q : MvPolynomial ι ℚ_[p]) : ℝ :=
  if h : Q.support.Nonempty then Q.support.sup' h (weightedGaussTerm p i₀ Q) else 0

private lemma weightedGaussTerm_nonneg (p : ℕ) [Fact p.Prime] {ι : Type*} (i₀ : ι)
    (Q : MvPolynomial ι ℚ_[p]) (α : ι →₀ ℕ) :
    0 ≤ weightedGaussTerm p i₀ Q α :=
  mul_nonneg (norm_nonneg _) (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p)) _)

private lemma weightedGaussTerm_pos (p : ℕ) [hp : Fact p.Prime] {ι : Type*} (i₀ : ι)
    {Q : MvPolynomial ι ℚ_[p]} {α : ι →₀ ℕ} (hα : α ∈ Q.support) :
    0 < weightedGaussTerm p i₀ Q α :=
  mul_pos (norm_pos_iff.mpr (MvPolynomial.mem_support_iff.mp hα))
    (pow_pos (inv_pos.mpr (Nat.cast_pos.mpr hp.out.pos)) _)

private lemma weightedGaussNorm_nonneg (p : ℕ) [Fact p.Prime] {ι : Type*} (i₀ : ι)
    (Q : MvPolynomial ι ℚ_[p]) :
    0 ≤ weightedGaussNorm p i₀ Q := by
  unfold weightedGaussNorm
  split_ifs with h
  · rcases h with ⟨α, hα⟩
    exact le_trans (weightedGaussTerm_nonneg p i₀ Q α) (Finset.le_sup' _ hα)
  · exact le_rfl

private lemma weightedGaussTerm_le (p : ℕ) [Fact p.Prime] {ι : Type*} (i₀ : ι)
    (Q : MvPolynomial ι ℚ_[p]) (α : ι →₀ ℕ) :
    weightedGaussTerm p i₀ Q α ≤ weightedGaussNorm p i₀ Q := by
  by_cases hα : α ∈ Q.support
  · unfold weightedGaussNorm
    rw [dif_pos ⟨α, hα⟩]
    exact Finset.le_sup' (weightedGaussTerm p i₀ Q) hα
  · rw [MvPolynomial.notMem_support_iff] at hα
    simp only [weightedGaussTerm, hα, norm_zero, zero_mul]
    exact weightedGaussNorm_nonneg p i₀ Q

private lemma weightedGaussNorm_le_iff (p : ℕ) [Fact p.Prime] {ι : Type*} (i₀ : ι)
    {Q : MvPolynomial ι ℚ_[p]} {B : ℝ} (hB : 0 ≤ B) :
    weightedGaussNorm p i₀ Q ≤ B ↔ ∀ α : ι →₀ ℕ, weightedGaussTerm p i₀ Q α ≤ B := by
  constructor
  · intro h α; exact (weightedGaussTerm_le p i₀ Q α).trans h
  · intro h
    unfold weightedGaussNorm
    split_ifs with hs
    · exact Finset.sup'_le hs _ fun α _ => h α
    · exact hB

private lemma weightedGaussNorm_eq_zero_iff (p : ℕ) [hp : Fact p.Prime] {ι : Type*} (i₀ : ι)
    (Q : MvPolynomial ι ℚ_[p]) :
    weightedGaussNorm p i₀ Q = 0 ↔ Q = 0 := by
  constructor
  · intro h0
    ext α
    rw [MvPolynomial.coeff_zero]
    by_contra hne
    have hpos := weightedGaussTerm_pos p i₀ (MvPolynomial.mem_support_iff.mpr hne)
    exact not_lt_of_ge ((weightedGaussTerm_le p i₀ Q α).trans h0.le) hpos
  · rintro rfl
    simp [weightedGaussNorm]

private lemma weightedGaussNorm_pos (p : ℕ) [Fact p.Prime] {ι : Type*} (i₀ : ι)
    {Q : MvPolynomial ι ℚ_[p]} (hQ : Q ≠ 0) :
    0 < weightedGaussNorm p i₀ Q :=
  lt_of_le_of_ne (weightedGaussNorm_nonneg p i₀ Q)
    (Ne.symm ((weightedGaussNorm_eq_zero_iff p i₀ Q).not.mpr hQ))

private lemma weightedGaussNorm_add_le (p : ℕ) [Fact p.Prime] {ι : Type*} (i₀ : ι)
    (Q R : MvPolynomial ι ℚ_[p]) :
    weightedGaussNorm p i₀ (Q + R) ≤
      max (weightedGaussNorm p i₀ Q) (weightedGaussNorm p i₀ R) := by
  rw [weightedGaussNorm_le_iff p i₀ (le_max_of_le_left (weightedGaussNorm_nonneg p i₀ Q))]
  intro α
  have hr : 0 ≤ ((p : ℝ)⁻¹) ^ (α i₀) := pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p)) _
  calc weightedGaussTerm p i₀ (Q + R) α
      ≤ max ‖MvPolynomial.coeff α Q‖ ‖MvPolynomial.coeff α R‖ * ((p : ℝ)⁻¹) ^ (α i₀) := by
        simp only [weightedGaussTerm, MvPolynomial.coeff_add]
        exact mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) hr
    _ = max (weightedGaussTerm p i₀ Q α) (weightedGaussTerm p i₀ R α) :=
        max_mul_of_nonneg _ _ hr
    _ ≤ max (weightedGaussNorm p i₀ Q) (weightedGaussNorm p i₀ R) :=
        max_le_max (weightedGaussTerm_le p i₀ Q α) (weightedGaussTerm_le p i₀ R α)

private lemma weightedGaussNorm_C (p : ℕ) [Fact p.Prime] {ι : Type*} (i₀ : ι) (c : ℚ_[p]) :
    weightedGaussNorm p i₀ (MvPolynomial.C c) = ‖c‖ := by
  apply le_antisymm
  · rw [weightedGaussNorm_le_iff p i₀ (norm_nonneg c)]
    intro α
    by_cases hα : α = 0
    · subst hα; simp [weightedGaussTerm]
    · classical
      rw [weightedGaussTerm, MvPolynomial.coeff_C, if_neg (Ne.symm hα), norm_zero, zero_mul]
      exact norm_nonneg c
  · simpa [weightedGaussTerm] using weightedGaussTerm_le p i₀ (MvPolynomial.C c) 0

private lemma weightedGaussNorm_X_self (p : ℕ) [hp : Fact p.Prime] {ι : Type*} (i₀ : ι) :
    weightedGaussNorm p i₀ (MvPolynomial.X i₀) = (p : ℝ)⁻¹ := by
  have hnn : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
  apply le_antisymm
  · rw [weightedGaussNorm_le_iff p i₀ hnn]
    intro α
    classical
    rw [weightedGaussTerm, MvPolynomial.coeff_X]
    split_ifs with h
    · subst h; simp
    · simp [hnn]
  · classical
    simpa [weightedGaussTerm, MvPolynomial.coeff_X] using
      weightedGaussTerm_le p i₀ (MvPolynomial.X i₀) (Finsupp.single i₀ 1)

/-- Multiplicativity of the weighted ultrametric Gauss norm via `WellOrderingRel` on `ι`. -/
private lemma weightedGaussNorm_mul (p : ℕ) [hp : Fact p.Prime] {ι : Type*} (i₀ : ι)
    (Q R : MvPolynomial ι ℚ_[p]) :
    weightedGaussNorm p i₀ (Q * R) =
      weightedGaussNorm p i₀ Q * weightedGaussNorm p i₀ R := by
  classical
  by_cases hQ : Q = 0
  · subst hQ; simp [(weightedGaussNorm_eq_zero_iff p i₀ 0).mpr rfl]
  by_cases hR : R = 0
  · subst hR; simp [(weightedGaussNorm_eq_zero_iff p i₀ 0).mpr rfl]
  have hle : weightedGaussNorm p i₀ (Q * R) ≤
      weightedGaussNorm p i₀ Q * weightedGaussNorm p i₀ R := by
    rw [weightedGaussNorm_le_iff p i₀
      (mul_nonneg (weightedGaussNorm_nonneg p i₀ Q) (weightedGaussNorm_nonneg p i₀ R))]
    intro γ
    have hw_pos : 0 < ((p : ℝ)⁻¹) ^ (γ i₀) :=
      pow_pos (inv_pos.mpr (Nat.cast_pos.mpr hp.out.pos)) _
    dsimp only [weightedGaussTerm]
    rw [← le_div_iff₀ hw_pos, MvPolynomial.coeff_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (div_nonneg (mul_nonneg (weightedGaussNorm_nonneg p i₀ Q)
        (weightedGaussNorm_nonneg p i₀ R)) hw_pos.le) fun ab hab => ?_
    rw [le_div_iff₀ hw_pos, norm_mul]
    have hsum : ab.1 i₀ + ab.2 i₀ = γ i₀ := by
      rw [← Finsupp.add_apply, Finset.mem_antidiagonal.mp hab]
    have hrew : ‖MvPolynomial.coeff ab.1 Q‖ * ‖MvPolynomial.coeff ab.2 R‖ *
        ((p : ℝ)⁻¹) ^ (γ i₀) =
        weightedGaussTerm p i₀ Q ab.1 * weightedGaussTerm p i₀ R ab.2 := by
      simp only [weightedGaussTerm, ← hsum, pow_add]; ring
    rw [hrew]
    exact mul_le_mul (weightedGaussTerm_le p i₀ Q ab.1) (weightedGaussTerm_le p i₀ R ab.2)
      (weightedGaussTerm_nonneg p i₀ R ab.2) (weightedGaussNorm_nonneg p i₀ Q)
  refine le_antisymm hle ?_
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  have hQs : Q.support.Nonempty := MvPolynomial.support_nonempty.mpr hQ
  have hRs : R.support.Nonempty := MvPolynomial.support_nonempty.mpr hR
  have hAmax : (Q.support.filter fun α =>
      weightedGaussTerm p i₀ Q α = weightedGaussNorm p i₀ Q).Nonempty := by
    have hsup : weightedGaussNorm p i₀ Q = Q.support.sup' hQs (weightedGaussTerm p i₀ Q) :=
      dif_pos hQs
    rcases Finset.exists_mem_eq_sup' hQs (weightedGaussTerm p i₀ Q) with ⟨α, hα, hαeq⟩
    exact ⟨α, Finset.mem_filter.mpr ⟨hα, hαeq.symm.trans hsup.symm⟩⟩
  have hBmax : (R.support.filter fun β =>
      weightedGaussTerm p i₀ R β = weightedGaussNorm p i₀ R).Nonempty := by
    have hsup : weightedGaussNorm p i₀ R = R.support.sup' hRs (weightedGaussTerm p i₀ R) :=
      dif_pos hRs
    rcases Finset.exists_mem_eq_sup' hRs (weightedGaussTerm p i₀ R) with ⟨β, hβ, hβeq⟩
    exact ⟨β, Finset.mem_filter.mpr ⟨hβ, hβeq.symm.trans hsup.symm⟩⟩
  let Aset : Finset (Lex (ι →₀ ℕ)) :=
    (Q.support.filter fun α =>
      weightedGaussTerm p i₀ Q α = weightedGaussNorm p i₀ Q).image toLex
  let Bset : Finset (Lex (ι →₀ ℕ)) :=
    (R.support.filter fun β =>
      weightedGaussTerm p i₀ R β = weightedGaussNorm p i₀ R).image toLex
  let α₀ : ι →₀ ℕ := ofLex (Aset.min' (hAmax.image toLex))
  let β₀ : ι →₀ ℕ := ofLex (Bset.min' (hBmax.image toLex))
  have hα₀_eq : weightedGaussTerm p i₀ Q α₀ = weightedGaussNorm p i₀ Q := by
    rcases Finset.mem_image.mp (Finset.min'_mem Aset (hAmax.image toLex)) with ⟨a, ha, haeq⟩
    have : a = α₀ := congrArg ofLex haeq
    exact this ▸ (Finset.mem_filter.mp ha).2
  have hβ₀_eq : weightedGaussTerm p i₀ R β₀ = weightedGaussNorm p i₀ R := by
    rcases Finset.mem_image.mp (Finset.min'_mem Bset (hBmax.image toLex)) with ⟨b, hb, hbeq⟩
    have : b = β₀ := congrArg ofLex hbeq
    exact this ▸ (Finset.mem_filter.mp hb).2
  have hα₀_min : ∀ α : ι →₀ ℕ, weightedGaussTerm p i₀ Q α = weightedGaussNorm p i₀ Q →
      toLex α₀ ≤ toLex α := by
    intro α hα
    have hαs : α ∈ Q.support := by
      rw [MvPolynomial.mem_support_iff]
      intro h0
      have hpos := weightedGaussNorm_pos p i₀ hQ
      simp [weightedGaussTerm, h0] at hα
      linarith
    simpa [α₀] using
      Finset.min'_le Aset (toLex α)
        (Finset.mem_image_of_mem toLex (Finset.mem_filter.mpr ⟨hαs, hα⟩))
  have hβ₀_min : ∀ β : ι →₀ ℕ, weightedGaussTerm p i₀ R β = weightedGaussNorm p i₀ R →
      toLex β₀ ≤ toLex β := by
    intro β hβ
    have hβs : β ∈ R.support := by
      rw [MvPolynomial.mem_support_iff]
      intro h0
      have hpos := weightedGaussNorm_pos p i₀ hR
      simp [weightedGaussTerm, h0] at hβ
      linarith
    simpa [β₀] using
      Finset.min'_le Bset (toLex β)
        (Finset.mem_image_of_mem toLex (Finset.mem_filter.mpr ⟨hβs, hβ⟩))
  let γ₀ : ι →₀ ℕ := α₀ + β₀
  refine le_trans ?_ (weightedGaussTerm_le p i₀ (Q * R) γ₀)
  let mainTerm : ℚ_[p] := MvPolynomial.coeff α₀ Q * MvPolynomial.coeff β₀ R
  let restTerm : ℚ_[p] :=
    ∑ ab ∈ (Finset.antidiagonal γ₀).erase (α₀, β₀),
      MvPolynomial.coeff ab.1 Q * MvPolynomial.coeff ab.2 R
  have hsplit : MvPolynomial.coeff γ₀ (Q * R) = mainTerm + restTerm := by
    rw [MvPolynomial.coeff_mul]
    exact (Finset.add_sum_erase (Finset.antidiagonal γ₀)
      (fun ab => MvPolynomial.coeff ab.1 Q * MvPolynomial.coeff ab.2 R)
      (Finset.mem_antidiagonal.mpr rfl)).symm
  have hw_pos : 0 < ((p : ℝ)⁻¹) ^ (γ₀ i₀) :=
    pow_pos (inv_pos.mpr (Nat.cast_pos.mpr hp.out.pos)) _
  have hmain_w : ‖mainTerm‖ * ((p : ℝ)⁻¹) ^ (γ₀ i₀) =
      weightedGaussNorm p i₀ Q * weightedGaussNorm p i₀ R := by
    rw [← hα₀_eq, ← hβ₀_eq]
    simp only [mainTerm, γ₀, weightedGaussTerm, norm_mul, Finsupp.add_apply, pow_add]
    ring
  have hmain_pos : 0 < ‖mainTerm‖ := by
    have hprod_pos : 0 < weightedGaussNorm p i₀ Q * weightedGaussNorm p i₀ R :=
      mul_pos (weightedGaussNorm_pos p i₀ hQ) (weightedGaussNorm_pos p i₀ hR)
    exact pos_of_mul_pos_left (hmain_w.symm ▸ hprod_pos) hw_pos.le
  have hrest_lt : ‖restTerm‖ < ‖mainTerm‖ := by
    rcases ((Finset.antidiagonal γ₀).erase (α₀, β₀)).eq_empty_or_nonempty with hemp | hne
    · simp [restTerm, hemp, hmain_pos]
    · refine lt_of_le_of_lt (Finset.Nonempty.norm_sum_le_sup'_norm hne _) ?_
      rw [Finset.sup'_lt_iff]
      intro ab hab
      have hne_ab : ab ≠ (α₀, β₀) := (Finset.mem_erase.mp hab).1
      have hsum_ab : ab.1 + ab.2 = α₀ + β₀ :=
        Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hab)
      rw [← mul_lt_mul_iff_left₀ hw_pos, hmain_w]
      have hrew : ‖MvPolynomial.coeff ab.1 Q * MvPolynomial.coeff ab.2 R‖ *
          ((p : ℝ)⁻¹) ^ (γ₀ i₀) =
          weightedGaussTerm p i₀ Q ab.1 * weightedGaussTerm p i₀ R ab.2 := by
        have hi : ab.1 i₀ + ab.2 i₀ = γ₀ i₀ := by rw [← Finsupp.add_apply, hsum_ab]
        simp only [weightedGaussTerm, norm_mul, ← hi, pow_add]; ring
      rw [hrew]
      have hQa := weightedGaussTerm_le p i₀ Q ab.1
      have hRb := weightedGaussTerm_le p i₀ R ab.2
      have hnotboth : ¬ (weightedGaussTerm p i₀ Q ab.1 = weightedGaussNorm p i₀ Q ∧
          weightedGaussTerm p i₀ R ab.2 = weightedGaussNorm p i₀ R) := by
        rintro ⟨h1, h2⟩
        have hl1 := hα₀_min ab.1 h1
        have hl2 := hβ₀_min ab.2 h2
        have hsum_lex : toLex α₀ + toLex β₀ = toLex ab.1 + toLex ab.2 := by
          rw [← toLex_add, ← toLex_add, hsum_ab]
        by_cases heq1 : ab.1 = α₀
        · have heq2 : ab.2 = β₀ := add_left_cancel (heq1 ▸ hsum_ab)
          exact hne_ab (Prod.ext heq1 heq2)
        · have hlt1 : toLex α₀ < toLex ab.1 :=
            lt_of_le_of_ne hl1 (toLex.injective.ne (Ne.symm heq1))
          have hlt_sum : toLex α₀ + toLex β₀ < toLex ab.1 + toLex ab.2 :=
            add_lt_add_of_lt_of_le hlt1 hl2
          exact lt_irrefl _ (hsum_lex ▸ hlt_sum)
      by_cases h1 : weightedGaussTerm p i₀ Q ab.1 = weightedGaussNorm p i₀ Q
      · have h2 : weightedGaussTerm p i₀ R ab.2 < weightedGaussNorm p i₀ R :=
          lt_of_le_of_ne hRb fun h2 => hnotboth ⟨h1, h2⟩
        rw [h1]
        exact mul_lt_mul_of_pos_left h2 (weightedGaussNorm_pos p i₀ hQ)
      · have h1' : weightedGaussTerm p i₀ Q ab.1 < weightedGaussNorm p i₀ Q :=
          lt_of_le_of_ne hQa h1
        by_cases hRb0 : weightedGaussTerm p i₀ R ab.2 = 0
        · rw [hRb0, mul_zero]
          exact mul_pos (weightedGaussNorm_pos p i₀ hQ) (weightedGaussNorm_pos p i₀ hR)
        · have hRb_pos : 0 < weightedGaussTerm p i₀ R ab.2 :=
            lt_of_le_of_ne (weightedGaussTerm_nonneg p i₀ R ab.2) (Ne.symm hRb0)
          exact lt_of_lt_of_le (mul_lt_mul_of_pos_right h1' hRb_pos)
            (mul_le_mul_of_nonneg_left hRb (weightedGaussNorm_nonneg p i₀ Q))
  have hnorm_eq : ‖mainTerm + restTerm‖ = ‖mainTerm‖ := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hrest_lt.ne',
      max_eq_left hrest_lt.le]
  rw [weightedGaussTerm, hsplit, hnorm_eq, hmain_w]

/-- Extension of the weighted ultrametric Gauss norm from `MvPolynomial ι ℚ_p` to a real
non-archimedean absolute value on `FractionRing (MvPolynomial ι ℚ_p)`. -/
private noncomputable def weightedGaussFractAbsVal (p : ℕ) [hp : Fact p.Prime] {ι : Type*}
    (i₀ : ι) : AbsoluteValue (FractionRing (MvPolynomial ι ℚ_[p])) ℝ where
  toFun z :=
    weightedGaussNorm p i₀ (IsLocalization.sec (nonZeroDivisors (MvPolynomial ι ℚ_[p])) z).1 /
      weightedGaussNorm p i₀ (IsLocalization.sec (nonZeroDivisors (MvPolynomial ι ℚ_[p])) z).2.1
  map_mul' x y := by
    let S := nonZeroDivisors (MvPolynomial ι ℚ_[p])
    let sx := IsLocalization.sec S x
    let sy := IsLocalization.sec S y
    let sxy := IsLocalization.sec S (x * y)
    have hcross : sxy.1 * (sx.2.1 * sy.2.1) = (sx.1 * sy.1) * sxy.2.1 := by
      apply IsFractionRing.injective (MvPolynomial ι ℚ_[p])
        (FractionRing (MvPolynomial ι ℚ_[p]))
      have hx := IsLocalization.sec_spec S x
      have hy := IsLocalization.sec_spec S y
      have hxy := IsLocalization.sec_spec S (x * y)
      simp only [map_mul]
      change algebraMap _ _ sxy.1 * (algebraMap _ _ sx.2.1 * algebraMap _ _ sy.2.1) =
        algebraMap _ _ sx.1 * algebraMap _ _ sy.1 * algebraMap _ _ sxy.2.1
      rw [← hx, ← hy, ← hxy]; ring
    have hnorm := congrArg (weightedGaussNorm p i₀) hcross
    simp only [weightedGaussNorm_mul] at hnorm
    have hdx : weightedGaussNorm p i₀ sx.2.1 ≠ 0 :=
      (weightedGaussNorm_pos p i₀ (mem_nonZeroDivisors_iff_ne_zero.mp sx.2.2)).ne'
    have hdy : weightedGaussNorm p i₀ sy.2.1 ≠ 0 :=
      (weightedGaussNorm_pos p i₀ (mem_nonZeroDivisors_iff_ne_zero.mp sy.2.2)).ne'
    have hdxy : weightedGaussNorm p i₀ sxy.2.1 ≠ 0 :=
      (weightedGaussNorm_pos p i₀ (mem_nonZeroDivisors_iff_ne_zero.mp sxy.2.2)).ne'
    change weightedGaussNorm p i₀ sxy.1 / weightedGaussNorm p i₀ sxy.2.1 =
      (weightedGaussNorm p i₀ sx.1 / weightedGaussNorm p i₀ sx.2.1) *
        (weightedGaussNorm p i₀ sy.1 / weightedGaussNorm p i₀ sy.2.1)
    rw [div_mul_div_comm, div_eq_div_iff hdxy (mul_ne_zero hdx hdy)]
    linarith
  nonneg' z := div_nonneg (weightedGaussNorm_nonneg p i₀ _) (weightedGaussNorm_nonneg p i₀ _)
  eq_zero' z := by
    let S := nonZeroDivisors (MvPolynomial ι ℚ_[p])
    let sz := IsLocalization.sec S z
    have hdz : weightedGaussNorm p i₀ sz.2.1 ≠ 0 :=
      (weightedGaussNorm_pos p i₀ (mem_nonZeroDivisors_iff_ne_zero.mp sz.2.2)).ne'
    change weightedGaussNorm p i₀ sz.1 / weightedGaussNorm p i₀ sz.2.1 = 0 ↔ z = 0
    rw [div_eq_zero_iff, or_iff_left hdz, weightedGaussNorm_eq_zero_iff]
    constructor
    · intro h0
      have hspec : algebraMap (MvPolynomial ι ℚ_[p]) (FractionRing (MvPolynomial ι ℚ_[p])) sz.1 =
          z * algebraMap _ _ sz.2.1 := (IsLocalization.sec_spec S z).symm
      rw [h0, map_zero] at hspec
      have hdb : algebraMap (MvPolynomial ι ℚ_[p])
          (FractionRing (MvPolynomial ι ℚ_[p])) sz.2.1 ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors sz.2.2
      exact (mul_eq_zero.mp hspec.symm).resolve_right hdb
    · rintro rfl
      have hspec : algebraMap (MvPolynomial ι ℚ_[p])
          (FractionRing (MvPolynomial ι ℚ_[p])) sz.1 =
          (0 : FractionRing (MvPolynomial ι ℚ_[p])) * algebraMap _ _ sz.2.1 :=
        (IsLocalization.sec_spec S 0).symm
      rw [zero_mul, ← map_zero (algebraMap (MvPolynomial ι ℚ_[p]) _)] at hspec
      exact IsFractionRing.injective (MvPolynomial ι ℚ_[p])
        (FractionRing (MvPolynomial ι ℚ_[p])) hspec
  add_le' x y := by
    let S := nonZeroDivisors (MvPolynomial ι ℚ_[p])
    let sx := IsLocalization.sec S x
    let sy := IsLocalization.sec S y
    let sxy := IsLocalization.sec S (x + y)
    have hcross : sxy.1 * (sx.2.1 * sy.2.1) = (sx.1 * sy.2.1 + sy.1 * sx.2.1) * sxy.2.1 := by
      apply IsFractionRing.injective (MvPolynomial ι ℚ_[p])
        (FractionRing (MvPolynomial ι ℚ_[p]))
      have hx := IsLocalization.sec_spec S x
      have hy := IsLocalization.sec_spec S y
      have hxy := IsLocalization.sec_spec S (x + y)
      simp only [map_mul, map_add]
      change algebraMap _ _ sxy.1 * (algebraMap _ _ sx.2.1 * algebraMap _ _ sy.2.1) =
        (algebraMap _ _ sx.1 * algebraMap _ _ sy.2.1 +
          algebraMap _ _ sy.1 * algebraMap _ _ sx.2.1) * algebraMap _ _ sxy.2.1
      rw [← hx, ← hy, ← hxy]; ring
    have hdx : 0 < weightedGaussNorm p i₀ sx.2.1 :=
      weightedGaussNorm_pos p i₀ (mem_nonZeroDivisors_iff_ne_zero.mp sx.2.2)
    have hdy : 0 < weightedGaussNorm p i₀ sy.2.1 :=
      weightedGaussNorm_pos p i₀ (mem_nonZeroDivisors_iff_ne_zero.mp sy.2.2)
    have hdxy : 0 < weightedGaussNorm p i₀ sxy.2.1 :=
      weightedGaussNorm_pos p i₀ (mem_nonZeroDivisors_iff_ne_zero.mp sxy.2.2)
    have hultra : weightedGaussNorm p i₀ sxy.1 / weightedGaussNorm p i₀ sxy.2.1 ≤
        max (weightedGaussNorm p i₀ sx.1 / weightedGaussNorm p i₀ sx.2.1)
          (weightedGaussNorm p i₀ sy.1 / weightedGaussNorm p i₀ sy.2.1) := by
      rw [div_le_iff₀ hdxy]
      have h1 := congrArg (weightedGaussNorm p i₀) hcross
      simp only [weightedGaussNorm_mul] at h1
      have h2 : weightedGaussNorm p i₀ (sx.1 * sy.2.1 + sy.1 * sx.2.1) ≤
          max (weightedGaussNorm p i₀ sx.1 * weightedGaussNorm p i₀ sy.2.1)
            (weightedGaussNorm p i₀ sy.1 * weightedGaussNorm p i₀ sx.2.1) := by
        simpa only [weightedGaussNorm_mul] using
          weightedGaussNorm_add_le p i₀ (sx.1 * sy.2.1) (sy.1 * sx.2.1)
      have hprod : 0 < weightedGaussNorm p i₀ sx.2.1 * weightedGaussNorm p i₀ sy.2.1 :=
        mul_pos hdx hdy
      rw [← mul_le_mul_iff_left₀ hprod]
      calc (weightedGaussNorm p i₀ sxy.1 *
              (weightedGaussNorm p i₀ sx.2.1 * weightedGaussNorm p i₀ sy.2.1))
          = weightedGaussNorm p i₀ (sx.1 * sy.2.1 + sy.1 * sx.2.1) *
              weightedGaussNorm p i₀ sxy.2.1 := h1
        _ ≤ max (weightedGaussNorm p i₀ sx.1 * weightedGaussNorm p i₀ sy.2.1)
              (weightedGaussNorm p i₀ sy.1 * weightedGaussNorm p i₀ sx.2.1) *
              weightedGaussNorm p i₀ sxy.2.1 :=
            mul_le_mul_of_nonneg_right h2 hdxy.le
        _ = max (weightedGaussNorm p i₀ sx.1 / weightedGaussNorm p i₀ sx.2.1)
              (weightedGaussNorm p i₀ sy.1 / weightedGaussNorm p i₀ sy.2.1) *
              weightedGaussNorm p i₀ sxy.2.1 *
              (weightedGaussNorm p i₀ sx.2.1 * weightedGaussNorm p i₀ sy.2.1) := by
            conv_rhs => rw [max_mul_of_nonneg _ _ hdxy.le, max_mul_of_nonneg _ _ hprod.le]
            rw [max_mul_of_nonneg _ _ hdxy.le]
            congr 1
            · calc weightedGaussNorm p i₀ sx.1 * weightedGaussNorm p i₀ sy.2.1 *
                    weightedGaussNorm p i₀ sxy.2.1
                  = (weightedGaussNorm p i₀ sx.1 / weightedGaussNorm p i₀ sx.2.1 *
                      weightedGaussNorm p i₀ sx.2.1) *
                      weightedGaussNorm p i₀ sy.2.1 * weightedGaussNorm p i₀ sxy.2.1 := by
                    rw [div_mul_cancel₀ _ hdx.ne']
                _ = _ := by ring
            · calc weightedGaussNorm p i₀ sy.1 * weightedGaussNorm p i₀ sx.2.1 *
                    weightedGaussNorm p i₀ sxy.2.1
                  = (weightedGaussNorm p i₀ sy.1 / weightedGaussNorm p i₀ sy.2.1 *
                      weightedGaussNorm p i₀ sy.2.1) *
                      weightedGaussNorm p i₀ sx.2.1 * weightedGaussNorm p i₀ sxy.2.1 := by
                    rw [div_mul_cancel₀ _ hdy.ne']
                _ = _ := by ring
    exact hultra.trans (max_le_add_of_nonneg
      (div_nonneg (weightedGaussNorm_nonneg p i₀ _) hdx.le)
      (div_nonneg (weightedGaussNorm_nonneg p i₀ _) hdy.le))

private lemma weightedGaussFractAbsVal_apply (p : ℕ) [Fact p.Prime] {ι : Type*} (i₀ : ι)
    (Q : MvPolynomial ι ℚ_[p]) :
    weightedGaussFractAbsVal p i₀
      (algebraMap (MvPolynomial ι ℚ_[p]) (FractionRing (MvPolynomial ι ℚ_[p])) Q) =
      weightedGaussNorm p i₀ Q := by
  let S := nonZeroDivisors (MvPolynomial ι ℚ_[p])
  let s := IsLocalization.sec S
    (algebraMap (MvPolynomial ι ℚ_[p]) (FractionRing (MvPolynomial ι ℚ_[p])) Q)
  have hspec : s.1 = Q * s.2.1 := by
    apply IsFractionRing.injective (MvPolynomial ι ℚ_[p]) (FractionRing (MvPolynomial ι ℚ_[p]))
    rw [map_mul, ← IsLocalization.sec_spec S]
  have hds : weightedGaussNorm p i₀ s.2.1 ≠ 0 :=
    (weightedGaussNorm_pos p i₀ (mem_nonZeroDivisors_iff_ne_zero.mp s.2.2)).ne'
  change weightedGaussNorm p i₀ s.1 / weightedGaussNorm p i₀ s.2.1 = weightedGaussNorm p i₀ Q
  rw [hspec, weightedGaussNorm_mul, mul_div_cancel_right₀ _ hds]

private lemma weightedGaussFractAbsVal_add_le_max (p : ℕ) [Fact p.Prime] {ι : Type*} (i₀ : ι)
    (x y : FractionRing (MvPolynomial ι ℚ_[p])) :
    weightedGaussFractAbsVal p i₀ (x + y) ≤
      max (weightedGaussFractAbsVal p i₀ x) (weightedGaussFractAbsVal p i₀ y) := by
  rcases IsFractionRing.div_surjective (A := MvPolynomial ι ℚ_[p]) x with ⟨a, b, hb, rfl⟩
  rcases IsFractionRing.div_surjective (A := MvPolynomial ι ℚ_[p]) y with ⟨c, d, hd, rfl⟩
  let φ := algebraMap (MvPolynomial ι ℚ_[p]) (FractionRing (MvPolynomial ι ℚ_[p]))
  have hφb : φ b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have hφd : φ d ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd
  have hnb : 0 < weightedGaussNorm p i₀ b :=
    weightedGaussNorm_pos p i₀ (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  have hnd : 0 < weightedGaussNorm p i₀ d :=
    weightedGaussNorm_pos p i₀ (mem_nonZeroDivisors_iff_ne_zero.mp hd)
  have hadd : φ a / φ b + φ c / φ d = φ (a * d + c * b) / φ (b * d) := by
    rw [div_add_div _ _ hφb hφd, map_add, map_mul, map_mul, map_mul, mul_comm (φ b) (φ c)]
  rw [hadd, map_div₀, map_div₀, map_div₀]
  simp only [φ, weightedGaussFractAbsVal_apply]
  rw [
    weightedGaussNorm_mul, div_le_iff₀ (mul_pos hnb hnd),
    max_mul_of_nonneg _ _ (mul_pos hnb hnd).le]
  refine (weightedGaussNorm_add_le p i₀ _ _).trans ?_
  simp only [weightedGaussNorm_mul]
  refine max_le_max (le_of_eq ?_) (le_of_eq ?_)
  · rw [← mul_assoc, div_mul_cancel₀ _ hnb.ne']
  · calc weightedGaussNorm p i₀ c * weightedGaussNorm p i₀ b
        = (weightedGaussNorm p i₀ c / weightedGaussNorm p i₀ d * weightedGaussNorm p i₀ d) *
            weightedGaussNorm p i₀ b := by rw [div_mul_cancel₀ _ hnd.ne']
      _ = _ := by ring

/-- **Sharpness of Completeness (Existence of an Incomplete Separated Tate Topology on
`ℚ_p[[X]]`).** For every prime `p`, there exists a uniform structure `u` on `ℚ_p[[X]]` making
`ℚ_p[[X]]` a separated uniform additive group and a Tate (hence Huber) ring such that
`PowerSeries.C : ℚ_p →+* ℚ_p[[X]]` is a topological embedding (inducing the `p`-adic topology on
`ℚ_p`) and `PowerSeries.X` is topologically nilpotent (`X ^ n → 0`); necessarily `u` is not
complete, not all coefficient functionals `coeff n` are continuous, and not all polynomial partial
sums converge. -/
theorem exists_incomplete_hausdorff_tate_huber_topology (p : ℕ) [hp : Fact p.Prime] :
    ∃ u : UniformSpace (PowerSeries ℚ_[p]),
      @IsUniformAddGroup (PowerSeries ℚ_[p]) u _ ∧
      @T2Space (PowerSeries ℚ_[p]) u.toTopologicalSpace ∧
      @IsTateRing (PowerSeries ℚ_[p]) _ u.toTopologicalSpace ∧
      @Topology.IsInducing ℚ_[p] (PowerSeries ℚ_[p]) inferInstance u.toTopologicalSpace
        (PowerSeries.C : ℚ_[p] →+* PowerSeries ℚ_[p]) ∧
      @IsTopologicallyNilpotent (PowerSeries ℚ_[p]) _ u.toTopologicalSpace PowerSeries.X ∧
      ¬ @CompleteSpace (PowerSeries ℚ_[p]) u ∧
      ¬ (∀ n : ℕ, @Continuous (PowerSeries ℚ_[p]) ℚ_[p] u.toTopologicalSpace inferInstance
          (PowerSeries.coeff n)) ∧
      ¬ (∀ f : PowerSeries ℚ_[p],
          Filter.Tendsto (polyPartialSum f) Filter.atTop
            (@nhds (PowerSeries ℚ_[p]) u.toTopologicalSpace f)) := by
  -- Step 1: Embed ℚ_p[[X]] into its fraction field L and extend {X} to a transcendence basis t.
  let A := PowerSeries ℚ_[p]
  let L := FractionRing A
  let xL : L := algebraMap A L PowerSeries.X
  have hx_ind : AlgebraicIndepOn ℚ_[p] id ({xL} : Set L) := by
    rw [AlgebraicIndepOn, algebraicIndependent_iff]
    intro Q hQ
    let u0 : ({xL} : Set L) := ⟨xL, Set.mem_singleton xL⟩
    have hsub : ∀ s : ({xL} : Set L), s = u0 := fun s =>
      Subtype.ext (Set.mem_singleton_iff.mp s.2)
    let P : Polynomial ℚ_[p] := MvPolynomial.aeval (fun _ : ({xL} : Set L) => Polynomial.X) Q
    have hPQ : Q =
        Polynomial.aeval (MvPolynomial.X u0 : MvPolynomial ({xL} : Set L) ℚ_[p]) P := by
      have hhom : (Polynomial.aeval (MvPolynomial.X u0 : MvPolynomial ({xL} : Set L) ℚ_[p])).comp
          (MvPolynomial.aeval fun _ : ({xL} : Set L) => (Polynomial.X : Polynomial ℚ_[p])) =
          AlgHom.id ℚ_[p] _ := by
        ext s; rw [hsub s]; simp
      exact (AlgHom.congr_fun hhom Q).symm
    suffices hP0 : P = 0 by rw [hPQ, hP0, map_zero]
    have hP : Polynomial.eval₂ (algebraMap ℚ_[p] L) xL P = 0 := by
      have hhom : (Polynomial.aeval xL).comp
          (MvPolynomial.aeval fun _ : ({xL} : Set L) => (Polynomial.X : Polynomial ℚ_[p])) =
          MvPolynomial.aeval (fun s : ({xL} : Set L) => id (s : L)) := by
        ext s; rw [hsub s]; simp [u0]
      rw [← Polynomial.aeval_def]
      exact (AlgHom.congr_fun hhom Q).trans hQ
    ext n
    rw [Polynomial.coeff_zero]
    have hPA : Polynomial.eval₂ (PowerSeries.C : ℚ_[p] →+* A) PowerSeries.X P = 0 := by
      apply IsFractionRing.injective A L
      rw [map_zero, ← hP, Polynomial.hom_eval₂]
      rfl
    have hc := congrArg (PowerSeries.coeff n) hPA
    rw [map_zero, Polynomial.eval₂_eq_sum_range, map_sum] at hc
    by_cases hn : n < P.natDegree + 1
    · rw [Finset.sum_eq_single n] at hc
      · simpa [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow] using hc
      · intro k _ hkn
        simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, Ne.symm hkn]
      · intro hmem; exact (hmem (Finset.mem_range.mpr hn)).elim
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rcases exists_isTranscendenceBasis_superset hx_ind with ⟨t, hxt, htBasis⟩
  let i₀ : t := ⟨xL, hxt (Set.mem_singleton xL)⟩
  -- Step 2: Identify MvPolynomial t ℚ_p with the ℚ_p-subalgebra generated by t, so L is algebraic
  -- over F = FractionRing (MvPolynomial t ℚ_p).
  let P := MvPolynomial t ℚ_[p]
  let F := FractionRing P
  let evalP : P →ₐ[ℚ_[p]] L := MvPolynomial.aeval ((↑) : t → L)
  have hevalP_inj : Function.Injective evalP := htBasis.1
  let embFL : F →+* L :=
    IsFractionRing.lift (g := evalP.toRingHom) hevalP_inj
  let _ : Algebra F L := embFL.toAlgebra
  have hAlgFL : Algebra.IsAlgebraic F L := by
    refine ⟨fun y => ?_⟩
    have halg_adjoin : IsAlgebraic (Algebra.adjoin ℚ_[p] (Set.range ((↑) : t → L))) y :=
      (htBasis.isAlgebraic).1 y
    rcases halg_adjoin with ⟨q, hq_ne, hq_eval⟩
    let adjEquiv : P ≃ₐ[ℚ_[p]] Algebra.adjoin ℚ_[p] (Set.range ((↑) : t → L)) :=
      (AlgEquiv.ofInjective evalP hevalP_inj).trans
        (Subalgebra.equivOfEq _ _ (Algebra.adjoin_range_eq_range_aeval ℚ_[p] ((↑) : t → L)).symm)
    let liftCoeff : Algebra.adjoin ℚ_[p] (Set.range ((↑) : t → L)) →+* F :=
      (algebraMap P F).comp adjEquiv.symm.toRingHom
    have hcomp : embFL.comp liftCoeff = (Subalgebra.val _).toRingHom := by
      ext z
      rcases adjEquiv.surjective z with ⟨r, rfl⟩
      have hsymm : adjEquiv.symm (adjEquiv r) = r := adjEquiv.symm_apply_apply r
      change embFL (algebraMap P F (adjEquiv.symm (adjEquiv r))) = (adjEquiv r : L)
      rw [hsymm]
      simp [embFL, adjEquiv, evalP]
    refine ⟨Polynomial.map liftCoeff q, ?_, ?_⟩
    · refine (Polynomial.map_ne_zero_iff ?_).mpr hq_ne
      exact (IsFractionRing.injective P F).comp adjEquiv.symm.injective
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      change Polynomial.eval₂ (embFL.comp liftCoeff) y q = 0
      rw [hcomp]
      exact hq_eval
  -- Step 3: Equip F with the weighted ultrametric Gauss NormedField and complete to K̂.
  let v : AbsoluteValue F ℝ := weightedGaussFractAbsVal p i₀
  let _ : NormedField F := v.toNormedField
  have hnormF : ∀ z : F, ‖z‖ = v z := fun _ => rfl
  have _ : IsUltrametricDist F :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
      (weightedGaussFractAbsVal_add_le_max p i₀)
  let embQpF : ℚ_[p] →+* F := (algebraMap P F).comp MvPolynomial.C
  have hembQpF_norm : ∀ c : ℚ_[p], ‖embQpF c‖ = ‖c‖ := fun c => by
    rw [hnormF]
    exact (weightedGaussFractAbsVal_apply p i₀ (MvPolynomial.C c)).trans
      (weightedGaussNorm_C p i₀ c)
  let _ : Algebra ℚ_[p] F := embQpF.toAlgebra
  have _ : NormedAlgebra ℚ_[p] F :=
    ⟨fun c x => by change ‖embQpF c * x‖ ≤ ‖c‖ * ‖x‖; rw [norm_mul, hembQpF_norm]⟩
  let Khat := UniformSpace.Completion F
  have _ : IsUltrametricDist Khat :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
      refine UniformSpace.Completion.induction_on₂ x y
        (isClosed_le (continuous_norm.comp continuous_add)
          ((continuous_norm.comp continuous_fst).max (continuous_norm.comp continuous_snd)))
        fun a b => ?_
      rw [← UniformSpace.Completion.coe_add, UniformSpace.Completion.norm_coe,
        UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
      exact IsUltrametricDist.norm_add_le_max a b
  let _ : NontriviallyNormedField Khat :=
    { (inferInstance : NormedField Khat) with
      non_trivial := by
        refine ⟨((embQpF (p : ℚ_[p])⁻¹ : F) : Khat), ?_⟩
        rw [UniformSpace.Completion.norm_coe, hembQpF_norm, norm_inv, Padic.norm_p, inv_inv]
        exact Nat.one_lt_cast.mpr hp.out.one_lt }
  -- Step 4: Embed L into Ω = AlgebraicClosure K̂ over F and pull back spectralMulAlgNorm K̂ Ω.
  let Ω := AlgebraicClosure Khat
  let embFΩ : F →+* Ω :=
    (algebraMap Khat Ω).comp (UniformSpace.Completion.coeRingHom : F →+* Khat)
  let _ : Algebra F Ω := embFΩ.toAlgebra
  have _ : Algebra.IsAlgebraic F L := hAlgFL
  let embLΩ : L →ₐ[F] Ω := IsAlgClosed.lift
  let ψ : A →+* Ω := embLΩ.toRingHom.comp (algebraMap A L)
  have hψ_inj : Function.Injective ψ :=
    embLΩ.injective.comp (IsFractionRing.injective A L)
  have hψ_F : ∀ z : F, spectralNorm Khat Ω (embLΩ (embFL z)) = ‖z‖ := fun z => by
    have h1 : embLΩ (embFL z) = algebraMap Khat Ω ((z : F) : Khat) := embLΩ.commutes z
    rw [h1, spectralNorm_extends, UniformSpace.Completion.norm_coe]
  have hψ_C : ∀ c : ℚ_[p], ψ (PowerSeries.C c) = embLΩ (embFL (embQpF c)) := fun c => by
    change embLΩ (algebraMap A L (PowerSeries.C c)) = embLΩ (embFL (embQpF c))
    congr 1
    have h1 : embFL (embQpF c) = algebraMap ℚ_[p] L c := by
      change IsFractionRing.lift hevalP_inj (algebraMap P F (MvPolynomial.C c)) = _
      rw [IsFractionRing.lift_algebraMap]; exact MvPolynomial.aeval_C Subtype.val c
    rw [h1]; exact (IsScalarTower.algebraMap_apply ℚ_[p] A L c).symm
  have hψ_X : ψ PowerSeries.X = embLΩ (embFL (algebraMap P F (MvPolynomial.X i₀))) := by
    change embLΩ xL = embLΩ (embFL (algebraMap P F (MvPolynomial.X i₀)))
    congr 1
    have h1 : embFL (algebraMap P F (MvPolynomial.X i₀)) = xL := by
      change IsFractionRing.lift hevalP_inj (algebraMap P F (MvPolynomial.X i₀)) = xL
      rw [IsFractionRing.lift_algebraMap]; exact MvPolynomial.aeval_X Subtype.val i₀
    exact h1.symm
  have hSN_mul : ∀ x y : Ω,
      spectralNorm Khat Ω (x * y) = spectralNorm Khat Ω x * spectralNorm Khat Ω y :=
    fun x y => spectralAlgNorm_mul (K := Khat) (L := Ω) x y
  let ν : UltrametricPadicAlgNorm p A :=
    { toFun := fun f => spectralNorm Khat Ω (ψ f)
      nonneg := fun f => spectralNorm_nonneg (ψ f)
      map_zero := by rw [map_zero, spectralNorm_zero]
      eq_zero := fun f hf => hψ_inj <|
        (eq_zero_of_map_spectralNorm_eq_zero hf (Algebra.IsAlgebraic.isAlgebraic (ψ f))).trans
          ψ.map_zero.symm
      map_neg := fun f => by
        rw [map_neg, spectralNorm_neg (Algebra.IsAlgebraic.isAlgebraic (ψ f))]
      add_le := fun f g => by
        rw [map_add]; exact isNonarchimedean_spectralNorm (ψ f) (ψ g)
      mul_le := fun f g => by rw [map_mul, hSN_mul]
      map_one := by rw [map_one, spectralNorm_one]
      emb := PowerSeries.C
      map_emb := fun c => by rw [hψ_C, hψ_F, hembQpF_norm]
      map_emb_mul := fun c f => by rw [map_mul, hSN_mul, hψ_C, hψ_F, hembQpF_norm] }
  rcases ν.tate_package with ⟨hUG, hT2, hTate, hIndC, _, _⟩
  let uA : UniformSpace A := ν.metricBox.ms.toUniformSpace
  have hX_norm : ν.toFun PowerSeries.X = (p : ℝ)⁻¹ := by
    change spectralNorm Khat Ω (ψ PowerSeries.X) = (p : ℝ)⁻¹
    rw [hψ_X, hψ_F, hnormF, weightedGaussFractAbsVal_apply, weightedGaussNorm_X_self]
  have hNilpX : @IsTopologicallyNilpotent A _ uA.toTopologicalSpace PowerSeries.X := by
    let _ : MetricSpace A := ν.metricBox.ms
    rw [IsTopologicallyNilpotent, Metric.tendsto_atTop]
    intro ε hε
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.out.one_lt
    have h0 : Filter.Tendsto (fun n : ℕ => ((p : ℝ)⁻¹) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (Nat.cast_nonneg p))
        (inv_lt_one_of_one_lt₀ hp_gt1)
    rcases Filter.eventually_atTop.mp (h0.eventually (gt_mem_nhds hε)) with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    change ν.toFun (PowerSeries.X ^ n - 0) < ε
    have hpow : ∀ m : ℕ, ν.toFun (PowerSeries.X ^ m) ≤ ((p : ℝ)⁻¹) ^ m := by
      intro m
      induction m with
      | zero => simp [ν.map_one]
      | succ m ih =>
        rw [pow_succ, pow_succ]
        refine (ν.mul_le _ _).trans ?_
        rw [hX_norm]
        exact mul_le_mul_of_nonneg_right ih (inv_nonneg.mpr (Nat.cast_nonneg p))
    rw [sub_zero]
    exact lt_of_le_of_lt (hpow n) (hN n hn)
  have hNotComp : ¬ @CompleteSpace A uA := fun hComp =>
    no_complete_huber_topology_padic p
      ⟨uA, ⟨hUG, hComp, hT2, hTate.1⟩, hIndC.continuous⟩
  have hNotCoeff : ¬ ∀ n : ℕ,
      @Continuous A ℚ_[p] uA.toTopologicalSpace inferInstance (PowerSeries.coeff n) :=
    fun hCoeff => no_huber_topology_continuous_coeff ℚ_[p]
      ⟨uA.toTopologicalSpace, hTate.1, hIndC.continuous, hCoeff⟩
  have hNotPS : ¬ ∀ f : A,
      Filter.Tendsto (polyPartialSum f) Filter.atTop (@nhds A uA.toTopologicalSpace f) :=
    fun hPS => no_huber_topology_partialSum_tendsto ℚ_[p]
      ⟨uA.toTopologicalSpace, hT2, hTate.1, hIndC.continuous, hPS⟩
  exact ⟨uA, hUG, hT2, hTate, hIndC, hNilpX, hNotComp, hNotCoeff, hNotPS⟩

/-- **Sharpness of Hausdorffness (Complete Non-Separated Tate Topology on `ℚ_p[[X]]`).** For every
prime `p`, the constant-coefficient pullback uniformity makes `ℚ_p[[X]]` a complete
non-Hausdorff uniform additive
group and Tate (hence Huber) ring, with open ring of definition `constIntRingOfDef p` and principal
ideal of definition `(p)`, in which `PowerSeries.C : ℚ_p →+* ℚ_p[[X]]` is a topological embedding
and `PowerSeries.X` is topologically nilpotent. -/
theorem nonHausdorffTopology_complete_tate_huber (p : ℕ) [hp : Fact p.Prime] :
    let u : UniformSpace (PowerSeries ℚ_[p]) :=
      UniformSpace.comap (PowerSeries.constantCoeff : PowerSeries ℚ_[p] →+* ℚ_[p])
        inferInstance
    @IsUniformAddGroup (PowerSeries ℚ_[p]) u _ ∧
    @CompleteSpace (PowerSeries ℚ_[p]) u ∧
    ¬ @T2Space (PowerSeries ℚ_[p]) u.toTopologicalSpace ∧
    @IsTateRing (PowerSeries ℚ_[p]) _ u.toTopologicalSpace ∧
    @Topology.IsInducing ℚ_[p] (PowerSeries ℚ_[p]) inferInstance u.toTopologicalSpace
      (PowerSeries.C : ℚ_[p] →+* PowerSeries ℚ_[p]) ∧
    @IsTopologicallyNilpotent (PowerSeries ℚ_[p]) _ u.toTopologicalSpace PowerSeries.X ∧
    ∃ hpMem : (PowerSeries.C (p : ℚ_[p]) : PowerSeries ℚ_[p]) ∈ constIntRingOfDef p,
      @IsRingOfDefinitionWithIdeal (PowerSeries ℚ_[p]) _ u.toTopologicalSpace
        (constIntRingOfDef p)
        (Ideal.span ({(⟨PowerSeries.C (p : ℚ_[p]), hpMem⟩ : constIntRingOfDef p)} :
          Set (constIntRingOfDef p))) := by
  let uNH : UniformSpace (PowerSeries ℚ_[p]) :=
    UniformSpace.comap (PowerSeries.constantCoeff : PowerSeries ℚ_[p] →+* ℚ_[p])
      inferInstance
  let _ : UniformSpace (PowerSeries ℚ_[p]) := uNH
  let φ : PowerSeries ℚ_[p] →+* ℚ_[p] := PowerSeries.constantCoeff
  have huInd : IsUniformInducing φ := ⟨rfl⟩
  have hInd : Topology.IsInducing φ := huInd.isInducing
  have hUG : IsUniformAddGroup (PowerSeries ℚ_[p]) := IsUniformAddGroup.comap φ.toAddMonoidHom
  have hComp : CompleteSpace (PowerSeries ℚ_[p]) := by
    refine ⟨fun {F} hF => ?_⟩
    have hmap : Cauchy (Filter.map φ F) := hF.map huInd.uniformContinuous
    rcases CompleteSpace.complete hmap with ⟨c, hc⟩
    refine ⟨PowerSeries.C c, ?_⟩
    rw [hInd.nhds_eq_comap]
    exact Filter.map_le_iff_le_comap.mp (by simpa [φ] using hc)
  have hNotT2 : ¬ T2Space (PowerSeries ℚ_[p]) := by
    intro hT2
    have hXne : (PowerSeries.X : PowerSeries ℚ_[p]) ≠ 0 := PowerSeries.X_ne_zero
    have hnhds : nhds (PowerSeries.X : PowerSeries ℚ_[p]) = nhds 0 := by
      rw [hInd.nhds_eq_comap, hInd.nhds_eq_comap]
      simp [φ]
    have ht : Filter.Tendsto (fun _ : ℕ => (0 : PowerSeries ℚ_[p])) Filter.atTop
        (nhds PowerSeries.X) := by
      rw [hnhds]; exact tendsto_const_nhds
    exact hXne (tendsto_nhds_unique ht tendsto_const_nhds)
  have hMul : Continuous fun fg : PowerSeries ℚ_[p] × PowerSeries ℚ_[p] => fg.1 * fg.2 := by
    rw [hInd.continuous_iff]
    change Continuous fun fg : PowerSeries ℚ_[p] × PowerSeries ℚ_[p] => φ (fg.1 * fg.2)
    have heq : (fun fg : PowerSeries ℚ_[p] × PowerSeries ℚ_[p] => φ (fg.1 * fg.2)) =
        fun fg => φ fg.1 * φ fg.2 := funext fun fg => map_mul φ fg.1 fg.2
    rw [heq]
    exact (hInd.continuous.comp continuous_fst).mul (hInd.continuous.comp continuous_snd)
  have _ : IsTopologicalRing (PowerSeries ℚ_[p]) :=
    { toContinuousAdd := inferInstance
      toContinuousMul := ⟨hMul⟩
      toContinuousNeg := inferInstance }
  have hContC : Continuous (PowerSeries.C : ℚ_[p] →+* PowerSeries ℚ_[p]) := by
    rw [hInd.continuous_iff]
    have hid : φ ∘ (PowerSeries.C : ℚ_[p] →+* PowerSeries ℚ_[p]) = id := by
      ext c; simp [φ]
    rw [hid]; exact continuous_id
  have hIndC : Topology.IsInducing (PowerSeries.C : ℚ_[p] →+* PowerSeries ℚ_[p]) := by
    refine Topology.IsInducing.of_comp hContC hInd.continuous ?_
    have hid : φ ∘ (PowerSeries.C : ℚ_[p] →+* PowerSeries ℚ_[p]) = id := by
      ext c; simp [φ]
    rw [hid]; exact Topology.IsInducing.id
  have hNilpX : IsTopologicallyNilpotent (PowerSeries.X : PowerSeries ℚ_[p]) := by
    rw [IsTopologicallyNilpotent, hInd.tendsto_nhds_iff]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    simp [φ, Nat.one_le_iff_ne_zero.mp hn]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.out.one_lt
  have hpinv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt1
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hpMem : (PowerSeries.C (p : ℚ_[p]) : PowerSeries ℚ_[p]) ∈ constIntRingOfDef p := by
    change ‖φ (PowerSeries.C (p : ℚ_[p]))‖ ≤ 1
    simp [φ, Padic.norm_p, hpinv_lt1.le]
  let x₀ : constIntRingOfDef p := ⟨PowerSeries.C (p : ℚ_[p]), hpMem⟩
  have hball : ∀ m : ℕ, scaledSubring (constIntRingOfDef p) (PowerSeries.C (p : ℚ_[p])) m =
      φ ⁻¹' {c : ℚ_[p] | ‖c‖ ≤ ((p : ℝ)⁻¹) ^ m} := by
    intro m
    ext f
    constructor
    · rintro ⟨y, hy, rfl⟩
      change ‖φ (PowerSeries.C (p : ℚ_[p]) ^ m * y)‖ ≤ ((p : ℝ)⁻¹) ^ m
      rw [map_mul, map_pow, PowerSeries.constantCoeff_C, norm_mul, norm_pow, Padic.norm_p]
      exact mul_le_of_le_one_right (by positivity) hy
    · intro hf
      refine ⟨PowerSeries.C ((p : ℚ_[p])⁻¹ ^ m) * f, ?_, ?_⟩
      · change ‖φ (PowerSeries.C ((p : ℚ_[p])⁻¹ ^ m) * f)‖ ≤ 1
        rw [map_mul, PowerSeries.constantCoeff_C, norm_mul, norm_pow, norm_inv, Padic.norm_p,
          inv_inv]
        calc (p : ℝ) ^ m * ‖φ f‖
            ≤ (p : ℝ) ^ m * ((p : ℝ)⁻¹) ^ m := mul_le_mul_of_nonneg_left hf (by positivity)
          _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hp_pos.ne', one_pow]
      · rw [← PowerSeries.C.map_pow, ← mul_assoc, ← PowerSeries.C.map_mul, ← mul_pow,
          mul_inv_cancel₀ hp_ne, one_pow, PowerSeries.C.map_one, one_mul]
  have hOpen : ∀ m : ℕ,
      IsOpen (idealImage (constIntRingOfDef p) ((Ideal.span ({x₀} : Set _)) ^ m)) := fun m => by
    rw [span_singleton_pow_image, hball]
    refine IsOpen.preimage hInd.continuous ?_
    rw [Metric.isOpen_iff]
    intro c hc
    refine ⟨((p : ℝ)⁻¹) ^ m, pow_pos (inv_pos.mpr hp_pos) m, fun c' hc' => ?_⟩
    have h1 : ‖c' - c‖ ≤ ((p : ℝ)⁻¹) ^ m := (Metric.mem_ball.mp hc').le
    have hrew : c' = (c' - c) + c := by ring
    change ‖c'‖ ≤ ((p : ℝ)⁻¹) ^ m
    rw [hrew]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 hc)
  have hBasis : ∀ U ∈ nhds (0 : PowerSeries ℚ_[p]),
      ∃ m : ℕ, idealImage (constIntRingOfDef p) ((Ideal.span ({x₀} : Set _)) ^ m) ⊆ U := by
    intro U hU
    rw [hInd.nhds_eq_comap, map_zero, Filter.mem_comap] at hU
    rcases hU with ⟨V, hV, hVU⟩
    rcases Metric.mem_nhds_iff.mp hV with ⟨ε, hε, hεV⟩
    have h0 : Filter.Tendsto (fun m : ℕ => ((p : ℝ)⁻¹) ^ m) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hp_pos.le) hpinv_lt1
    rcases Filter.eventually_atTop.mp (h0.eventually (gt_mem_nhds hε)) with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [span_singleton_pow_image, hball]
    intro f hf
    apply hVU (hεV _)
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hf (hm m le_rfl)
  have hDef : IsRingOfDefinitionWithIdeal (PowerSeries ℚ_[p]) (constIntRingOfDef p)
      (Ideal.span ({x₀} : Set _)) :=
    isRingOfDefinition_of_open_basis (constIntRingOfDef p) (Ideal.span ({x₀} : Set _))
      hOpen hBasis
  have hHub : IsHuberRing (PowerSeries ℚ_[p]) :=
    isHuberRing_of_isRingOfDefinition hDef (Submodule.fg_span_singleton x₀)
  have hTate : IsTateRing (PowerSeries ℚ_[p]) :=
    huber_isTateRing_of_continuous_C p hHub hContC
  exact ⟨hUG, hComp, hNotT2, hTate, hIndC, hNilpX, hpMem, hDef⟩

private lemma mem_span_X_pow_iff {K : Type*} [CommRing K] (m : ℕ) (f : PowerSeries K) :
    f ∈ (Ideal.span ({PowerSeries.X} : Set (PowerSeries K))) ^ m ↔
      ∀ k < m, PowerSeries.coeff k f = 0 := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]

/-- **Sharpness of Continuity of `C` (`X`-Adic Complete Separated Huber Topology on
`ℚ_p[[X]]`).** For every prime `p`, the `X`-adic topology with ring of
definition `ℚ_p[[X]]` and principal ideal of definition `(X)` is a complete separated Huber ring
uniformity on `ℚ_p[[X]]` in which `PowerSeries.X` is topologically nilpotent and every power series
is the limit of its polynomial partial sums, but it is not a Tate ring and
`PowerSeries.C : ℚ_p →+* ℚ_p[[X]]` is discontinuous. -/
theorem xAdicTopology_complete_hausdorff_huber (p : ℕ) [Fact p.Prime] :
    ∃ u : UniformSpace (PowerSeries ℚ_[p]),
    u.toTopologicalSpace =
      (Ideal.span ({PowerSeries.X} : Set (PowerSeries ℚ_[p]))).adicTopology ∧
    IsCompleteHuberUniformity u ∧
    @IsTopologicallyNilpotent (PowerSeries ℚ_[p]) _ u.toTopologicalSpace PowerSeries.X ∧
    (∀ f : PowerSeries ℚ_[p],
      Filter.Tendsto (polyPartialSum f) Filter.atTop
        (@nhds (PowerSeries ℚ_[p]) u.toTopologicalSpace f)) ∧
    ¬ @IsTateRing (PowerSeries ℚ_[p]) _ u.toTopologicalSpace ∧
    ¬ @Continuous ℚ_[p] (PowerSeries ℚ_[p]) inferInstance u.toTopologicalSpace
        (PowerSeries.C : ℚ_[p] →+* PowerSeries ℚ_[p]) := by
  let J : Ideal (PowerSeries ℚ_[p]) := Ideal.span ({PowerSeries.X} : Set (PowerSeries ℚ_[p]))
  have hTR0 : @IsTopologicalRing (PowerSeries ℚ_[p]) J.adicTopology _ :=
    J.ringFilterBasis.isTopologicalRing
  let uX : UniformSpace (PowerSeries ℚ_[p]) :=
    @IsTopologicalAddGroup.rightUniformSpace (PowerSeries ℚ_[p]) _ J.adicTopology
      (@IsTopologicalAddGroup.mk _ J.adicTopology _ hTR0.toContinuousAdd hTR0.toContinuousNeg)
  let _ : UniformSpace (PowerSeries ℚ_[p]) := uX
  have hTR : IsTopologicalRing (PowerSeries ℚ_[p]) := hTR0
  have hUG : IsUniformAddGroup (PowerSeries ℚ_[p]) :=
    @isUniformAddGroup_of_addCommGroup (PowerSeries ℚ_[p]) _ J.adicTopology
      { toContinuousAdd := hTR.toContinuousAdd, toContinuousNeg := hTR.toContinuousNeg }
  have hAdic : IsAdic J := rfl
  have hJopen : ∀ m : ℕ, IsOpen ((J ^ m : Ideal (PowerSeries ℚ_[p])) : Set (PowerSeries ℚ_[p])) :=
    (isAdic_iff.mp hAdic).1
  have hJbasis : ∀ U ∈ nhds (0 : PowerSeries ℚ_[p]),
      ∃ m : ℕ, ((J ^ m : Ideal (PowerSeries ℚ_[p])) : Set (PowerSeries ℚ_[p])) ⊆ U :=
    (isAdic_iff.mp hAdic).2
  have hT2 : T2Space (PowerSeries ℚ_[p]) := by
    have _ : IsTopologicalAddGroup (PowerSeries ℚ_[p]) := inferInstance
    refine IsTopologicalAddGroup.t2Space_of_zero_sep fun f hf => ?_
    have hex : ∃ k : ℕ, PowerSeries.coeff k f ≠ 0 := by
      by_contra hall
      apply hf
      ext k
      rw [map_zero]
      by_contra hk
      exact hall ⟨k, hk⟩
    rcases hex with ⟨k, hk⟩
    refine ⟨((J ^ (k + 1) : Ideal _) : Set _),
      (hJopen (k + 1)).mem_nhds (J ^ (k + 1)).zero_mem, fun hmem => hk ?_⟩
    exact (mem_span_X_pow_iff (k + 1) f).mp hmem k (Nat.lt_succ_self k)
  have hComp : CompleteSpace (PowerSeries ℚ_[p]) := by
    refine ⟨fun {F} hF => ?_⟩
    rcases cauchy_iff.mp hF with ⟨hFne, hFent⟩
    have hstab : ∀ m : ℕ, ∃ g : PowerSeries ℚ_[p],
        {f : PowerSeries ℚ_[p] | f - g ∈ J ^ m} ∈ F := by
      intro m
      have hent : {fg : PowerSeries ℚ_[p] × PowerSeries ℚ_[p] | fg.2 - fg.1 ∈ J ^ m} ∈
          uniformity (PowerSeries ℚ_[p]) := by
        rw [uniformity_eq_comap_nhds_zero (PowerSeries ℚ_[p])]
        exact Filter.mem_comap.mpr
          ⟨((J ^ m : Ideal _) : Set _), (hJopen m).mem_nhds (J ^ m).zero_mem, fun _ h => h⟩
      rcases hFent _ hent with ⟨S, hSF, hSS⟩
      rcases hFne.nonempty_of_mem hSF with ⟨g, hg⟩
      refine ⟨g, Filter.mem_of_superset hSF fun f hf => hSS (Set.mk_mem_prod hg hf)⟩
    choose g hg using hstab
    let fLim : PowerSeries ℚ_[p] := PowerSeries.mk fun k => PowerSeries.coeff k (g (k + 1))
    refine ⟨fLim, fun U hU => ?_⟩
    have hU0 : (fun z => fLim + z) ⁻¹' U ∈ nhds (0 : PowerSeries ℚ_[p]) :=
      (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds (by simpa using hU)
    rcases hJbasis _ hU0 with ⟨m, hm⟩
    have hagree : ∀ k < m,
        {f : PowerSeries ℚ_[p] | PowerSeries.coeff k f = PowerSeries.coeff k fLim} ∈ F := by
      intro k _
      refine Filter.mem_of_superset (hg (k + 1)) fun f hf => ?_
      have h0 : PowerSeries.coeff k (f - g (k + 1)) = 0 :=
        (mem_span_X_pow_iff (k + 1) _).mp hf k (Nat.lt_succ_self k)
      rw [map_sub, sub_eq_zero] at h0
      simpa [fLim, PowerSeries.coeff_mk] using h0
    have hfin : {f : PowerSeries ℚ_[p] | ∀ k < m,
        PowerSeries.coeff k f = PowerSeries.coeff k fLim} ∈ F := by
      have heq : {f : PowerSeries ℚ_[p] | ∀ k < m,
          PowerSeries.coeff k f = PowerSeries.coeff k fLim} =
          ⋂ k ∈ Finset.range m,
            {f : PowerSeries ℚ_[p] | PowerSeries.coeff k f = PowerSeries.coeff k fLim} := by
        ext f; simp
      rw [heq]
      exact (Filter.biInter_finset_mem (Finset.range m)).mpr
        fun k hk => hagree k (Finset.mem_range.mp hk)
    refine Filter.mem_of_superset hfin fun f hf => ?_
    have hmem : f - fLim ∈ J ^ m := (mem_span_X_pow_iff m _).mpr fun k hk => by
      rw [map_sub, hf k hk, sub_self]
    have hsum : fLim + (f - fLim) ∈ U := hm hmem
    simpa using hsum
  let Jtop : Ideal (⊤ : Subring (PowerSeries ℚ_[p])) :=
    Ideal.span ({(⟨PowerSeries.X, trivial⟩ : (⊤ : Subring (PowerSeries ℚ_[p])))} : Set _)
  have hJtop_pow : ∀ m : ℕ, idealImage (⊤ : Subring (PowerSeries ℚ_[p])) (Jtop ^ m) =
      ((J ^ m : Ideal _) : Set _) := by
    intro m
    rw [span_singleton_pow_image, Ideal.span_singleton_pow]
    ext f
    simp [scaledSubring, Ideal.mem_span_singleton, dvd_iff_exists_eq_mul_right, mul_comm]
  have hDef : IsRingOfDefinitionWithIdeal (PowerSeries ℚ_[p]) ⊤ Jtop :=
    isRingOfDefinition_of_open_basis ⊤ Jtop
      (fun m => (hJtop_pow m).symm ▸ hJopen m)
      (fun U hU => by
        rcases hJbasis U hU with ⟨m, hm⟩
        exact ⟨m, (hJtop_pow m).symm ▸ hm⟩)
  have hHub : IsHuberRing (PowerSeries ℚ_[p]) :=
    isHuberRing_of_isRingOfDefinition hDef (Submodule.fg_span_singleton _)
  have hNilpX : IsTopologicallyNilpotent (PowerSeries.X : PowerSeries ℚ_[p]) := by
    rw [IsTopologicallyNilpotent, Filter.tendsto_atTop']
    intro U hU
    rcases hJbasis U hU with ⟨m, hm⟩
    refine ⟨m, fun n hn => hm ((mem_span_X_pow_iff m _).mpr fun k hk => ?_)⟩
    simp [PowerSeries.coeff_X_pow, (lt_of_lt_of_le hk hn).ne]
  have hPS : ∀ f : PowerSeries ℚ_[p],
      Filter.Tendsto (polyPartialSum f) Filter.atTop (nhds f) := by
    intro f
    have hsub : Filter.Tendsto (fun N : ℕ => polyPartialSum f N - f) Filter.atTop (nhds 0) := by
      rw [Filter.tendsto_atTop']
      intro U hU
      rcases hJbasis U hU with ⟨m, hm⟩
      refine ⟨m, fun N hN => hm ((mem_span_X_pow_iff m _).mpr fun k hk => ?_)⟩
      simp only [map_sub, polyPartialSum, map_sum, PowerSeries.coeff_monomial, Finset.sum_ite_eq,
        if_pos (Finset.mem_range.mpr (lt_of_lt_of_le hk hN)), sub_self]
    simpa using hsub.add (tendsto_const_nhds (x := f))
  have hNotTate : ¬ IsTateRing (PowerSeries ℚ_[p]) := by
    rintro ⟨_, u, hu⟩
    have hJ1 : ((J ^ 1 : Ideal _) : Set _) ∈ nhds (0 : PowerSeries ℚ_[p]) :=
      (hJopen 1).mem_nhds (J ^ 1).zero_mem
    rcases Filter.eventually_atTop.mp (hu.eventually hJ1) with ⟨n, hn⟩
    have h0 : PowerSeries.constantCoeff ((u : PowerSeries ℚ_[p]) ^ n) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]
      exact (mem_span_X_pow_iff 1 _).mp (hn n le_rfl) 0 Nat.zero_lt_one
    rw [map_pow] at h0
    have hne : PowerSeries.constantCoeff (u : PowerSeries ℚ_[p]) ≠ 0 :=
      (PowerSeries.isUnit_iff_constantCoeff.mp u.isUnit).ne_zero
    exact pow_ne_zero n hne h0
  have hNotContC : ¬ Continuous (PowerSeries.C : ℚ_[p] →+* PowerSeries ℚ_[p]) := fun hC =>
    no_complete_huber_topology_padic p ⟨uX, ⟨hUG, hComp, hT2, hHub⟩, hC⟩
  exact ⟨uX, rfl, ⟨hUG, hComp, hT2, hHub⟩, hNilpX, hPS, hNotTate, hNotContC⟩

/-- **Discrete Complete Separated Huber Topology on `ℚ_p[[X]]`.** For every prime `p`, the
discrete uniformity `⊥` on `ℚ_p[[X]]` is a complete separated non-Tate Huber ring uniformity (with
`A₀ = ℚ_p[[X]]` and `I = ⊥`) in which `PowerSeries.X` is not topologically nilpotent and
`PowerSeries.C : ℚ_p →+* ℚ_p[[X]]` is discontinuous. -/
theorem discreteTopology_complete_hausdorff_huber (p : ℕ) [Fact p.Prime] :
    IsCompleteHuberUniformity (⊥ : UniformSpace (PowerSeries ℚ_[p])) ∧
    ¬ @IsTopologicallyNilpotent (PowerSeries ℚ_[p]) _ (⊥ : TopologicalSpace (PowerSeries ℚ_[p]))
        PowerSeries.X ∧
    ¬ @IsTateRing (PowerSeries ℚ_[p]) _ (⊥ : TopologicalSpace (PowerSeries ℚ_[p])) ∧
    ¬ @Continuous ℚ_[p] (PowerSeries ℚ_[p]) inferInstance (⊥ : TopologicalSpace (PowerSeries ℚ_[p]))
        (PowerSeries.C : ℚ_[p] →+* PowerSeries ℚ_[p]) := by
  let _ : UniformSpace (PowerSeries ℚ_[p]) := ⊥
  have _ : DiscreteTopology (PowerSeries ℚ_[p]) := ⟨rfl⟩
  have hUG : IsUniformAddGroup (PowerSeries ℚ_[p]) := inferInstance
  have hComp : CompleteSpace (PowerSeries ℚ_[p]) := inferInstance
  have hT2 : T2Space (PowerSeries ℚ_[p]) := inferInstance
  have _ : IsTopologicalRing (PowerSeries ℚ_[p]) := inferInstance
  let Ibot : Ideal (⊤ : Subring (PowerSeries ℚ_[p])) := ⊥
  have hDef : IsRingOfDefinitionWithIdeal (PowerSeries ℚ_[p]) ⊤ Ibot :=
    isRingOfDefinition_of_open_basis ⊤ Ibot
      (fun _ => isOpen_discrete _)
      (fun U hU => ⟨1, by
        rintro a ⟨z, hz, rfl⟩
        rw [pow_one] at hz
        change z ∈ (⊥ : Ideal _) at hz
        rw [Ideal.mem_bot] at hz
        subst hz
        exact mem_of_mem_nhds hU⟩)
  have hHub : IsHuberRing (PowerSeries ℚ_[p]) :=
    isHuberRing_of_isRingOfDefinition hDef Submodule.fg_bot
  have hNotNilpX : ¬ IsTopologicallyNilpotent (PowerSeries.X : PowerSeries ℚ_[p]) := by
    intro hX
    have h0 : ({(0 : PowerSeries ℚ_[p])} : Set _) ∈ nhds (0 : PowerSeries ℚ_[p]) :=
      (isOpen_discrete _).mem_nhds rfl
    rcases Filter.eventually_atTop.mp (hX.eventually h0) with ⟨n, hn⟩
    have heq : (PowerSeries.X : PowerSeries ℚ_[p]) ^ n = 0 := hn n le_rfl
    have hc := congrArg (PowerSeries.coeff n) heq
    simp [PowerSeries.coeff_X_pow] at hc
  have hNotTate : ¬ IsTateRing (PowerSeries ℚ_[p]) := by
    rintro ⟨_, u, hu⟩
    have h0 : ({(0 : PowerSeries ℚ_[p])} : Set _) ∈ nhds (0 : PowerSeries ℚ_[p]) :=
      (isOpen_discrete _).mem_nhds rfl
    rcases Filter.eventually_atTop.mp (hu.eventually h0) with ⟨n, hn⟩
    have heq : (u : PowerSeries ℚ_[p]) ^ n = 0 := hn n le_rfl
    exact (u.isUnit.pow n).ne_zero heq
  have hNotContC : ¬ Continuous (PowerSeries.C : ℚ_[p] →+* PowerSeries ℚ_[p]) := fun hC =>
    no_complete_huber_topology_padic p ⟨⊥, ⟨hUG, hComp, hT2, hHub⟩, hC⟩
  exact ⟨⟨hUG, hComp, hT2, hHub⟩, hNotNilpX, hNotTate, hNotContC⟩

/-- **Complete Sixteen-Case Boolean Classification of Huber Topologies on `ℚ_p[[X]]`.** For every
prime `p` and all four Boolean flags `(reqComplete, reqT2, reqContC, reqNilpX)`, the ring
`ℚ_p[[X]]` admits a Huber ring uniformity satisfying all enabled axioms among completeness,
Hausdorffness, continuity of `PowerSeries.C : ℚ_p →+* ℚ_p[[X]]`, and topological nilpotence of
`PowerSeries.X` if and only if not all three of `(reqComplete, reqT2, reqContC)` are enabled. -/
theorem hasHuberAxioms_iff (p : ℕ) [Fact p.Prime]
    (reqComplete reqT2 reqContC reqNilpX : Bool) :
    HasHuberAxioms p reqComplete reqT2 reqContC reqNilpX ↔
      ¬ (reqComplete = true ∧ reqT2 = true ∧ reqContC = true) := by
  constructor
  · rintro ⟨u, hUG, hHub, hComp, hT2, hC, _⟩ ⟨rfl, rfl, rfl⟩
    exact no_complete_huber_topology_padic p
      ⟨u, ⟨hUG, hComp rfl, hT2 rfl, hHub⟩, hC rfl⟩
  · intro hnot
    cases reqComplete with
    | false =>
      rcases exists_incomplete_hausdorff_tate_huber_topology p with
        ⟨u, hUG, hT2, hTate, hIndC, hNilpX, _, _, _⟩
      exact ⟨u, hUG, hTate.1, fun h => Bool.noConfusion h, fun _ => hT2,
        fun _ => hIndC.continuous, fun _ => hNilpX⟩
    | true =>
      cases reqT2 with
      | false =>
        rcases nonHausdorffTopology_complete_tate_huber p with
          ⟨hUG, hComp, _, hTate, hIndC, hNilpX, _, _⟩
        let uNH : UniformSpace (PowerSeries ℚ_[p]) :=
          UniformSpace.comap (PowerSeries.constantCoeff : PowerSeries ℚ_[p] →+* ℚ_[p])
            inferInstance
        exact ⟨uNH, hUG, hTate.1, fun _ => hComp,
          ⟨fun h => absurd h Bool.false_ne_true, fun _ => hIndC.continuous, fun _ => hNilpX⟩⟩
      | true =>
        cases reqContC with
        | false =>
          rcases xAdicTopology_complete_hausdorff_huber p with
            ⟨uX, _, ⟨hUG, hComp, hT2, hHub⟩, hNilpX, _, _, _⟩
          exact ⟨uX, hUG, hHub, fun _ => hComp, fun _ => hT2,
            fun h => Bool.noConfusion h, fun _ => hNilpX⟩
        | true =>
          exact (hnot ⟨rfl, rfl, rfl⟩).elim

/-! ### Section 5. Subring Obstructions and Complete Huber Subrings of `ℚ_p[[X]]` -/

/-- The finitely generated maximal ideal `(p, X)` of `ℤ_p[[X]] = intPowerSeriesSubring p`. -/
noncomputable def intPowerSeriesMaxIdeal (p : ℕ) [Fact p.Prime] :
    Ideal (intPowerSeriesSubring p) :=
  Ideal.span
    ({(⟨PowerSeries.C (p : ℚ_[p]), fun n =>
        (congrArg norm (PowerSeries.coeff_C n (p : ℚ_[p]))).trans_le
          (if h : n = 0 then (congrArg norm (if_pos h)).trans_le Padic.norm_p_lt_one.le
           else (congrArg norm (if_neg h)).trans_le (norm_zero.trans_le zero_le_one))⟩ :
        intPowerSeriesSubring p),
      ⟨PowerSeries.X, fun n =>
        (congrArg norm (PowerSeries.coeff_X n (R := ℚ_[p]))).trans_le
          (if h : n = 1 then (congrArg norm (if_pos h)).trans_le norm_one.le
           else (congrArg norm (if_neg h)).trans_le (norm_zero.trans_le zero_le_one))⟩} :
      Set (intPowerSeriesSubring p))

private lemma intPowerSeries_mem_p {p : ℕ} [Fact p.Prime] :
    (PowerSeries.C (p : ℚ_[p]) : PowerSeries ℚ_[p]) ∈ intPowerSeriesSubring p := fun n =>
  (congrArg norm (PowerSeries.coeff_C n (p : ℚ_[p]))).trans_le
    (if h : n = 0 then (congrArg norm (if_pos h)).trans_le Padic.norm_p_lt_one.le
     else (congrArg norm (if_neg h)).trans_le (norm_zero.trans_le zero_le_one))

private lemma intPowerSeries_mem_X {p : ℕ} [Fact p.Prime] :
    (PowerSeries.X : PowerSeries ℚ_[p]) ∈ intPowerSeriesSubring p := fun n =>
  (congrArg norm (PowerSeries.coeff_X n (R := ℚ_[p]))).trans_le
    (if h : n = 1 then (congrArg norm (if_pos h)).trans_le norm_one.le
     else (congrArg norm (if_neg h)).trans_le (norm_zero.trans_le zero_le_one))

/-- **Integral Power Series `(p, X)`-Adic Structure and Obstruction.** For every prime `p`, the
`(p, X)`-adic topology makes `ℤ_p[[X]]` (`intPowerSeriesSubring p`) a complete separated non-Tate
Huber ring, yet `ℚ_p[[X]]` admits no topological ring topology in which `ℤ_p[[X]]` is open with
induced `(p, X)`-adic topology. -/
theorem intPowerSeries_pXAdic_huber_and_obstruction (p : ℕ) [hp : Fact p.Prime] :
    (∃ u : UniformSpace (intPowerSeriesSubring p),
      u.toTopologicalSpace = (intPowerSeriesMaxIdeal p).adicTopology ∧
      IsCompleteHuberUniformity u ∧
      ¬ @IsTateRing (intPowerSeriesSubring p) _ u.toTopologicalSpace) ∧
    ¬ ∃ τ : TopologicalSpace (PowerSeries ℚ_[p]),
        @IsRingOfDefinitionWithIdeal (PowerSeries ℚ_[p]) _ τ
          (intPowerSeriesSubring p) (intPowerSeriesMaxIdeal p) := by
  let R := intPowerSeriesSubring p
  let pR : R := ⟨PowerSeries.C (p : ℚ_[p]), intPowerSeries_mem_p⟩
  let xR : R := ⟨PowerSeries.X, intPowerSeries_mem_X⟩
  let J : Ideal R := intPowerSeriesMaxIdeal p
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.out.one_lt
  have hpinv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt1
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  -- Upper and lower bounds on J ^ m in terms of coefficient norms.
  have hJm_upper : ∀ (m : ℕ) (f : R), f ∈ J ^ m →
      ∀ k < m, ‖PowerSeries.coeff k f.1‖ ≤ ((p : ℝ)⁻¹) ^ (m - k) := by
    intro m
    induction m with
    | zero => intro _ _ _ hk; exact (Nat.not_lt_zero _ hk).elim
    | succ m ih =>
      intro f hf
      rw [pow_succ'] at hf
      refine Submodule.mul_induction_on hf (fun a ha b hb k hk => ?_) (fun u v hu hv k hk => ?_)
      · have hJ_eq : J = Ideal.span ({pR, xR} : Set R) := rfl
        rw [hJ_eq, Ideal.mem_span_pair] at ha
        rcases ha with ⟨c, d, rfl⟩
        have hval : (c * pR + d * xR) * b = pR * (c * b) + xR * (d * b) := by ring
        rw [hval]
        have hcb : c * b ∈ J ^ m := (J ^ m).mul_mem_left c hb
        have hdb : d * b ∈ J ^ m := (J ^ m).mul_mem_left d hb
        change ‖PowerSeries.coeff k (pR.1 * (c * b).1 + xR.1 * (d * b).1)‖ ≤
          ((p : ℝ)⁻¹) ^ (m + 1 - k)
        rw [map_add]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · change ‖PowerSeries.coeff k (PowerSeries.C (p : ℚ_[p]) * (c * b).1)‖ ≤ _
          rw [PowerSeries.coeff_C_mul, norm_mul, Padic.norm_p]
          by_cases hkm : k < m
          · have hexp : m + 1 - k = (m - k) + 1 := by omega
            rw [hexp, pow_succ']
            exact mul_le_mul_of_nonneg_left (ih _ hcb k hkm) (inv_nonneg.mpr hp_pos.le)
          · have hkeq : k = m := by omega
            subst hkeq
            simp only [Nat.add_sub_cancel_left, pow_one]
            exact mul_le_of_le_one_right (inv_nonneg.mpr hp_pos.le) ((c * b).2 k)
        · change ‖PowerSeries.coeff k (PowerSeries.X * (d * b).1)‖ ≤ _
          cases k with
          | zero =>
            rw [PowerSeries.coeff_zero_X_mul, norm_zero]
            positivity
          | succ k =>
            rw [PowerSeries.coeff_succ_X_mul, Nat.succ_sub_succ]
            exact ih _ hdb k (Nat.lt_of_succ_lt_succ hk)
      · change ‖PowerSeries.coeff k (u.1 + v.1)‖ ≤ _
        rw [map_add]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hu k hk) (hv k hk))
  have hJm_lower : ∀ (m : ℕ) (f : R),
      (∀ k < m, ‖PowerSeries.coeff k f.1‖ ≤ ((p : ℝ)⁻¹) ^ m) → f ∈ J ^ m := by
    intro m f hf
    let trunc : PowerSeries ℚ_[p] := polyPartialSum f.1 m
    let tail : PowerSeries ℚ_[p] := PowerSeries.mk fun n => PowerSeries.coeff (n + m) f.1
    have htailR : tail ∈ R := fun n => by
      simpa [tail, PowerSeries.coeff_mk] using f.2 (n + m)
    have hcoeff_div : ∀ k < m, ((p : ℚ_[p])⁻¹ ^ m * PowerSeries.coeff k f.1) ∈
        {c : ℚ_[p] | ‖c‖ ≤ 1} := by
      intro k hk
      change ‖(p : ℚ_[p])⁻¹ ^ m * PowerSeries.coeff k f.1‖ ≤ 1
      rw [norm_mul, norm_pow, norm_inv, Padic.norm_p, inv_inv]
      calc (p : ℝ) ^ m * ‖PowerSeries.coeff k f.1‖
          ≤ (p : ℝ) ^ m * ((p : ℝ)⁻¹) ^ m := mul_le_mul_of_nonneg_left (hf k hk) (by positivity)
        _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hp_pos.ne', one_pow]
    let headDiv : PowerSeries ℚ_[p] :=
      ∑ k ∈ Finset.range m,
        PowerSeries.monomial k ((p : ℚ_[p])⁻¹ ^ m * PowerSeries.coeff k f.1)
    have hheadR : headDiv ∈ R := fun n => by
      simp only [headDiv, map_sum, PowerSeries.coeff_monomial, Finset.sum_ite_eq]
      split_ifs with hn
      · exact hcoeff_div n (Finset.mem_range.mp hn)
      · simp
    have hdecomp : f = pR ^ m * ⟨headDiv, hheadR⟩ + xR ^ m * ⟨tail, htailR⟩ := by
      ext n
      change PowerSeries.coeff n f.1 =
        PowerSeries.coeff n
          (PowerSeries.C (p : ℚ_[p]) ^ m * headDiv + PowerSeries.X ^ m * tail)
      rw [map_add, ← map_pow, PowerSeries.coeff_C_mul]
      simp only [headDiv, map_sum, PowerSeries.coeff_monomial, Finset.sum_ite_eq]
      by_cases hn : n < m
      · rw [if_pos (Finset.mem_range.mpr hn), ← mul_assoc, ← mul_pow,
          mul_inv_cancel₀ hp_ne, one_pow, one_mul,
          PowerSeries.coeff_X_pow_mul', if_neg (not_le_of_gt hn), add_zero]
      · have hle : m ≤ n := Nat.le_of_not_lt hn
        rw [if_neg (Finset.mem_range.not.mpr hn), mul_zero, zero_add,
          PowerSeries.coeff_X_pow_mul', if_pos hle]
        simp [tail, PowerSeries.coeff_mk, Nat.sub_add_cancel hle]
    have hpJ : pR ∈ J := Ideal.subset_span (Set.mem_insert pR {xR})
    have hxJ : xR ∈ J := Ideal.subset_span (Set.mem_insert_of_mem pR rfl)
    rw [hdecomp]
    exact (J ^ m).add_mem
      ((J ^ m).mul_mem_right _ (Ideal.pow_mem_pow hpJ m))
      ((J ^ m).mul_mem_right _ (Ideal.pow_mem_pow hxJ m))
  refine ⟨?_, ?_⟩
  · -- Part 1: (R, J.adicTopology) is a complete separated non-Tate Huber ring.
    have hTR : @IsTopologicalRing R J.adicTopology _ :=
      J.ringFilterBasis.isTopologicalRing
    let uR : UniformSpace R :=
      @IsTopologicalAddGroup.rightUniformSpace R _ J.adicTopology
        (@IsTopologicalAddGroup.mk R J.adicTopology _ hTR.toContinuousAdd hTR.toContinuousNeg)
    let _ : UniformSpace R := uR
    have _ : IsTopologicalRing R := hTR
    have hUG : IsUniformAddGroup R :=
      @isUniformAddGroup_of_addCommGroup R _ J.adicTopology inferInstance
    have hAdic : IsAdic J := rfl
    have hJopen := (isAdic_iff.mp hAdic).1
    have hJbasis := (isAdic_iff.mp hAdic).2
    have hT2 : T2Space R := by
      refine IsTopologicalAddGroup.t2Space_of_zero_sep fun f hf => ?_
      have hex : ∃ k : ℕ, PowerSeries.coeff k f.1 ≠ 0 := by
        by_contra hall
        apply hf
        ext k
        change PowerSeries.coeff k f.1 = 0
        by_contra hk
        exact hall ⟨k, hk⟩
      rcases hex with ⟨k, hk⟩
      have hpos : 0 < ‖PowerSeries.coeff k f.1‖ := norm_pos_iff.mpr hk
      have h0 : Filter.Tendsto (fun d : ℕ => ((p : ℝ)⁻¹) ^ d) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hp_pos.le) hpinv_lt1
      rcases Filter.eventually_atTop.mp (h0.eventually (gt_mem_nhds hpos)) with ⟨d, hd⟩
      let m : ℕ := k + d + 1
      refine ⟨((J ^ m : Ideal R) : Set R), (hJopen m).mem_nhds (J ^ m).zero_mem, fun hmem => ?_⟩
      have hle := hJm_upper m f hmem k (by omega)
      have hlt := hd (m - k) (by omega)
      exact not_lt_of_ge hle hlt
    have hComp : CompleteSpace R := by
      refine ⟨fun {F} hF => ?_⟩
      have hcoeff_unif : ∀ k : ℕ, UniformContinuous (fun f : R => PowerSeries.coeff k f.1) := by
        intro k
        refine uniformContinuous_of_continuousAt_zero
          (AddMonoidHom.mk' (fun f : R => PowerSeries.coeff k f.1)
            (fun a b => map_add (PowerSeries.coeff k) a.1 b.1)) ?_
        rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
        intro ε hε
        have h0 : Filter.Tendsto (fun d : ℕ => ((p : ℝ)⁻¹) ^ d) Filter.atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hp_pos.le) hpinv_lt1
        rcases Filter.eventually_atTop.mp (h0.eventually (gt_mem_nhds hε)) with ⟨d, hd⟩
        let m : ℕ := k + d + 1
        refine Filter.mem_of_superset
          ((hJopen m).mem_nhds (J ^ m).zero_mem) fun f hf => ?_
        change dist (PowerSeries.coeff k f.1) 0 < ε
        rw [dist_zero_right]
        exact lt_of_le_of_lt (hJm_upper m f hf k (by omega)) (hd (m - k) (by omega))
      choose c hc using fun k : ℕ =>
        CompleteSpace.complete (hF.map (hcoeff_unif k))
      have hc1 : ∀ k : ℕ, ‖c k‖ ≤ 1 := by
        intro k
        have hFnb : Filter.NeBot F := hF.1
        have _ : Filter.NeBot (Filter.map (fun f : R => PowerSeries.coeff k f.1) F) :=
          hFnb.map _
        have hcl : IsClosed {z : ℚ_[p] | ‖z‖ ≤ 1} := isClosed_le continuous_norm continuous_const
        exact hcl.mem_of_tendsto (hc k) (Filter.Eventually.of_forall fun f => f.2 k)
      let fLim : R := ⟨PowerSeries.mk c, fun k => by simpa [PowerSeries.coeff_mk] using hc1 k⟩
      refine ⟨fLim, fun U hU => ?_⟩
      have hU0 : (fun z : R => fLim + z) ⁻¹' U ∈ nhds (0 : R) :=
        (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds (by simpa using hU)
      rcases hJbasis _ hU0 with ⟨m, hm⟩
      have hball : ∀ k < m,
          {f : R | ‖PowerSeries.coeff k f.1 - c k‖ ≤ ((p : ℝ)⁻¹) ^ m} ∈ F := by
        intro k _
        have hcb : {z : ℚ_[p] | ‖z - c k‖ ≤ ((p : ℝ)⁻¹) ^ m} ∈ nhds (c k) :=
          Metric.closedBall_mem_nhds (c k) (pow_pos (inv_pos.mpr hp_pos) m)
        exact hc k hcb
      have hfin : {f : R | ∀ k < m,
          ‖PowerSeries.coeff k f.1 - c k‖ ≤ ((p : ℝ)⁻¹) ^ m} ∈ F := by
        have heq : {f : R | ∀ k < m,
            ‖PowerSeries.coeff k f.1 - c k‖ ≤ ((p : ℝ)⁻¹) ^ m} =
            ⋂ k ∈ Finset.range m,
              {f : R | ‖PowerSeries.coeff k f.1 - c k‖ ≤ ((p : ℝ)⁻¹) ^ m} := by
          ext f; simp
        rw [heq]
        exact (Filter.biInter_finset_mem (Finset.range m)).mpr
          fun k hk => hball k (Finset.mem_range.mp hk)
      refine Filter.mem_of_superset hfin fun f hf => ?_
      have hmem : f - fLim ∈ J ^ m := hJm_lower m (f - fLim) fun k hk => by
        simpa [fLim, map_sub, PowerSeries.coeff_mk] using hf k hk
      have hsum : fLim + (f - fLim) ∈ U := hm hmem
      simpa using hsum
    let Jtop : Ideal (⊤ : Subring R) :=
      Ideal.span ({(⟨pR, trivial⟩ : (⊤ : Subring R)), ⟨xR, trivial⟩} : Set (⊤ : Subring R))
    have hJtop_fg : Jtop.FG := by
      classical
      exact ⟨{⟨pR, trivial⟩, ⟨xR, trivial⟩}, by simp [Jtop]⟩
    have hJtop_pow : ∀ m : ℕ,
        idealImage (⊤ : Subring R) (Jtop ^ m) = ((J ^ m : Ideal R) : Set R) := by
      intro m
      let e : (⊤ : Subring R) ≃+* R := Subring.topEquiv
      have hmap : Ideal.map e.toRingHom (Jtop ^ m) = J ^ m := by
        rw [Ideal.map_pow]
        congr 1
        rw [Ideal.map_span, Set.image_pair]
        rfl
      ext f
      rw [← hmap]
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact Ideal.mem_map_of_mem e.toRingHom hz
      · intro hf
        refine ⟨e.symm f, ?_, rfl⟩
        rcases (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp hf with ⟨z, hz, hzf⟩
        have hzeq : z = e.symm f := e.injective (by simpa using hzf)
        exact hzeq ▸ hz
    have hDef : IsRingOfDefinitionWithIdeal R ⊤ Jtop :=
      isRingOfDefinition_of_open_basis ⊤ Jtop
        (fun m => (hJtop_pow m).symm ▸ hJopen m)
        (fun U hU => by
          rcases hJbasis U hU with ⟨m, hm⟩
          exact ⟨m, (hJtop_pow m).symm ▸ hm⟩)
    have hHub : IsHuberRing R := isHuberRing_of_isRingOfDefinition hDef hJtop_fg
    have hNotTate : ¬ IsTateRing R := by
      rintro ⟨_, v, hv⟩
      have h1 : ‖PowerSeries.coeff 0 (v : R).1‖ = 1 := by
        apply le_antisymm ((v : R).2 0)
        have hmul : PowerSeries.coeff 0 (v : R).1 * PowerSeries.coeff 0 ((v⁻¹ : Rˣ) : R).1 = 1 := by
          rw [PowerSeries.coeff_zero_eq_constantCoeff, ← map_mul]
          exact (congrArg (fun r : R => PowerSeries.constantCoeff r.1) v.mul_inv).trans
            (map_one PowerSeries.constantCoeff)
        have hnm := congrArg norm hmul
        rw [norm_mul, norm_one] at hnm
        have hle : ‖PowerSeries.coeff 0 ((v⁻¹ : Rˣ) : R).1‖ ≤ 1 := ((v⁻¹ : Rˣ) : R).2 0
        have hnn : 0 ≤ ‖PowerSeries.coeff 0 (v : R).1‖ := norm_nonneg _
        nlinarith
      have hJ1 : ((J ^ 1 : Ideal R) : Set R) ∈ nhds (0 : R) :=
        (hJopen 1).mem_nhds (J ^ 1).zero_mem
      rcases Filter.eventually_atTop.mp (hv.eventually hJ1) with ⟨n, hn⟩
      have hle := hJm_upper 1 ((v : R) ^ n) (hn n le_rfl) 0 Nat.zero_lt_one
      have hvn : ‖PowerSeries.coeff 0 ((v : R) ^ n).1‖ = 1 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff, SubmonoidClass.coe_pow]
        rw [map_pow, norm_pow, ← PowerSeries.coeff_zero_eq_constantCoeff, h1, one_pow]
      rw [hvn, Nat.sub_zero, pow_one] at hle
      linarith
    exact ⟨uR, rfl, ⟨hUG, hComp, hT2, hHub⟩, hNotTate⟩
  · -- Part 2: Nissan's obstruction — no ring topology on ℚ_p[[X]] has open (p, X)-adic ℤ_p[[X]].
    rintro ⟨τ, hDef⟩
    let _ : TopologicalSpace (PowerSeries ℚ_[p]) := τ
    have _ : IsTopologicalRing (PowerSeries ℚ_[p]) := hDef.1
    have hpre : (fun f : PowerSeries ℚ_[p] => PowerSeries.C (p : ℚ_[p])⁻¹ * f) ⁻¹'
        (R : Set (PowerSeries ℚ_[p])) ∈ nhds (0 : PowerSeries ℚ_[p]) :=
      (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
        (by simpa using hDef.2.1.mem_nhds R.zero_mem)
    rcases idealImage_pow_basis hDef hpre with ⟨m, hm⟩
    have hxJ : xR ∈ J := Ideal.subset_span (Set.mem_insert_of_mem pR rfl)
    have hxm : (PowerSeries.X : PowerSeries ℚ_[p]) ^ m ∈ idealImage R (J ^ m) :=
      ⟨xR ^ m, Ideal.pow_mem_pow hxJ m, rfl⟩
    have hmemR : PowerSeries.C (p : ℚ_[p])⁻¹ * PowerSeries.X ^ m ∈ R := hm hxm
    have hle : ‖PowerSeries.coeff m (PowerSeries.C (p : ℚ_[p])⁻¹ * PowerSeries.X ^ m)‖ ≤ 1 :=
      hmemR m
    simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ↓reduceIte, mul_one,
      norm_inv, Padic.norm_p, inv_inv] at hle
    linarith

/-- **Subring `p`-Adic Ring-of-Definition Obstruction.** For every prime `p`, no subring `A₀`
contained in `boundedPowerSeriesSubring p` (in particular neither `tateIntSubring p = ℤ_p⟨X⟩` nor
`intPowerSeriesSubring p = ℤ_p[[X]]`) can be an open ring of definition of `ℚ_p[[X]]` with the
principal `(p)`-adic topology; moreover both `tateIntSubring p ≤ boundedPowerSeriesSubring p` and
`intPowerSeriesSubring p ≤ boundedPowerSeriesSubring p` hold. -/
theorem subring_of_bounded_not_pAdic_ringOfDefinition (p : ℕ) [hp : Fact p.Prime] :
    tateIntSubring p ≤ boundedPowerSeriesSubring p ∧
    intPowerSeriesSubring p ≤ boundedPowerSeriesSubring p ∧
    ∀ (A₀ : Subring (PowerSeries ℚ_[p]))
      (hpA : (PowerSeries.C (p : ℚ_[p]) : PowerSeries ℚ_[p]) ∈ A₀),
      A₀ ≤ boundedPowerSeriesSubring p →
      ¬ ∃ τ : TopologicalSpace (PowerSeries ℚ_[p]),
          @IsRingOfDefinitionWithIdeal (PowerSeries ℚ_[p]) _ τ A₀
            (Ideal.span ({(⟨PowerSeries.C (p : ℚ_[p]), hpA⟩ : A₀)} : Set A₀)) := by
  have hint_le : intPowerSeriesSubring p ≤ boundedPowerSeriesSubring p :=
    fun _ hf => ⟨1, zero_le_one, hf⟩
  have htate_le : tateIntSubring p ≤ boundedPowerSeriesSubring p :=
    inf_le_left.trans hint_le
  refine ⟨htate_le, hint_le, fun A₀ hpA hle => ?_⟩
  rintro ⟨τ, hDef⟩
  let _ : TopologicalSpace (PowerSeries ℚ_[p]) := τ
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hu : IsUnit (PowerSeries.C (p : ℚ_[p]) : PowerSeries ℚ_[p]) :=
    isUnit_iff_exists_inv.mpr
      ⟨PowerSeries.C (p : ℚ_[p])⁻¹, by rw [← map_mul, mul_inv_cancel₀ hp_ne, map_one]⟩
  let f : PowerSeries ℚ_[p] := PowerSeries.mk fun n => (p : ℚ_[p])⁻¹ ^ n
  rcases unit_adic_ringOfDefinition_localization hDef hu f with ⟨m, hm⟩
  rcases hle hm with ⟨B, hB0, hB⟩
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.out.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_trans zero_lt_one hp_gt1
  have hgrow : Filter.Tendsto (fun d : ℕ => (p : ℝ) ^ d) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hp_gt1
  rcases Filter.eventually_atTop.mp (hgrow.eventually_gt_atTop B) with ⟨d, hd⟩
  have hleB := hB (m + d)
  rw [← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, norm_mul, norm_pow, norm_pow,
    norm_inv, Padic.norm_p, inv_inv, pow_add, ← mul_assoc, ← mul_pow,
    inv_mul_cancel₀ hp_pos.ne', one_pow, one_mul] at hleB
  exact not_lt_of_ge hleB (hd d le_rfl)

/-- Supremum ultrametric `ℚ_p`-algebra norm on `boundedPowerSeriesSubring p`. -/
private noncomputable def boundedSupNorm (p : ℕ) [Fact p.Prime] :
    UltrametricPadicAlgNorm p (boundedPowerSeriesSubring p) where
  toFun f := ⨆ n : ℕ, ‖PowerSeries.coeff n f.1‖
  nonneg f := Real.iSup_nonneg fun n => norm_nonneg _
  map_zero := by
    change (⨆ _n : ℕ, ‖PowerSeries.coeff _ (0 : PowerSeries ℚ_[p])‖) = 0
    simp
  eq_zero f hf := by
    have hb : BddAbove (Set.range fun n : ℕ => ‖PowerSeries.coeff n f.1‖) := by
      rcases f.2 with ⟨B, _, hB⟩; exact ⟨B, by rintro _ ⟨n, rfl⟩; exact hB n⟩
    ext n
    change PowerSeries.coeff n f.1 = 0
    rw [← norm_eq_zero]
    exact le_antisymm ((le_ciSup hb n).trans hf.le) (norm_nonneg _)
  map_neg f := by
    change (⨆ n : ℕ, ‖PowerSeries.coeff n (-f.1)‖) = ⨆ n : ℕ, ‖PowerSeries.coeff n f.1‖
    simp
  add_le f g := by
    have hbf : BddAbove (Set.range fun n : ℕ => ‖PowerSeries.coeff n f.1‖) := by
      rcases f.2 with ⟨B, _, hB⟩; exact ⟨B, by rintro _ ⟨n, rfl⟩; exact hB n⟩
    have hbg : BddAbove (Set.range fun n : ℕ => ‖PowerSeries.coeff n g.1‖) := by
      rcases g.2 with ⟨B, _, hB⟩; exact ⟨B, by rintro _ ⟨n, rfl⟩; exact hB n⟩
    refine ciSup_le fun n => ?_
    change ‖PowerSeries.coeff n (f.1 + g.1)‖ ≤ _
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le_max (le_ciSup hbf n) (le_ciSup hbg n))
  mul_le f g := by
    have hbf : BddAbove (Set.range fun n : ℕ => ‖PowerSeries.coeff n f.1‖) := by
      rcases f.2 with ⟨B, _, hB⟩; exact ⟨B, by rintro _ ⟨n, rfl⟩; exact hB n⟩
    have hbg : BddAbove (Set.range fun n : ℕ => ‖PowerSeries.coeff n g.1‖) := by
      rcases g.2 with ⟨B, _, hB⟩; exact ⟨B, by rintro _ ⟨n, rfl⟩; exact hB n⟩
    have hnf : 0 ≤ ⨆ n : ℕ, ‖PowerSeries.coeff n f.1‖ := Real.iSup_nonneg fun _ => norm_nonneg _
    have hng : 0 ≤ ⨆ n : ℕ, ‖PowerSeries.coeff n g.1‖ := Real.iSup_nonneg fun _ => norm_nonneg _
    refine ciSup_le fun n => ?_
    change ‖PowerSeries.coeff n (f.1 * g.1)‖ ≤ _
    rw [PowerSeries.coeff_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hnf hng) fun ij _ => ?_
    rw [norm_mul]
    exact mul_le_mul (le_ciSup hbf ij.1) (le_ciSup hbg ij.2) (norm_nonneg _) hnf
  map_one := by
    apply le_antisymm
    · refine ciSup_le fun n => (intPowerSeriesSubring p).one_mem n
    · have hb : BddAbove (Set.range fun n : ℕ =>
          ‖PowerSeries.coeff n (1 : PowerSeries ℚ_[p])‖) :=
        ⟨1, by rintro _ ⟨n, rfl⟩; exact (intPowerSeriesSubring p).one_mem n⟩
      simpa using le_ciSup hb 0
  emb :=
    { toFun := fun c =>
        ⟨PowerSeries.C c, ‖c‖, norm_nonneg c, fun n => by
          by_cases hn : n = 0
          · subst hn; simp
          · simp [PowerSeries.coeff_C, hn]⟩
      map_one' := by ext n; simp
      map_mul' := fun a b => by ext n; simp
      map_zero' := by ext n; simp
      map_add' := fun a b => by ext n; simp }
  map_emb c := by
    apply le_antisymm
    · refine ciSup_le fun n => ?_
      change ‖PowerSeries.coeff n (PowerSeries.C c)‖ ≤ ‖c‖
      by_cases hn : n = 0
      · subst hn; simp
      · simp [PowerSeries.coeff_C, hn]
    · have hb : BddAbove (Set.range fun n : ℕ => ‖PowerSeries.coeff n (PowerSeries.C c)‖) :=
        ⟨‖c‖, by
          rintro _ ⟨n, rfl⟩
          by_cases hn : n = 0
          · subst hn; simp
          · simp [PowerSeries.coeff_C, hn]⟩
      simpa using le_ciSup hb 0
  map_emb_mul c f := by
    change (⨆ n : ℕ, ‖PowerSeries.coeff n (PowerSeries.C c * f.1)‖) =
      ‖c‖ * ⨆ n : ℕ, ‖PowerSeries.coeff n f.1‖
    simp only [PowerSeries.coeff_C_mul, norm_mul]
    exact (Real.mul_iSup_of_nonneg (norm_nonneg c) _).symm

/-- Weighted supremum ultrametric `ℚ_p`-algebra norm on `openDiscAffinoidSubring p m` (covering
both `m = 0`, the Tate algebra `ℚ_p⟨X⟩`, and `m ≥ 1`, the open-disc affinoid `ℚ_p⟨X, X^m / p⟩`). -/
private noncomputable def weightedAffinoidNorm (p : ℕ) [hp : Fact p.Prime] (m : ℕ) :
    UltrametricPadicAlgNorm p (openDiscAffinoidSubring p m) where
  toFun f := ⨆ n : ℕ, ‖PowerSeries.coeff n f.1‖ * (p : ℝ) ^ (-(n : ℝ) / (m : ℝ))
  nonneg f := Real.iSup_nonneg fun n => weightedCoeff_nonneg m f.1 n
  map_zero := by
    change (⨆ n : ℕ,
      ‖PowerSeries.coeff n (0 : PowerSeries ℚ_[p])‖ * (p : ℝ) ^ (-(n : ℝ) / (m : ℝ))) = 0
    simp
  eq_zero f hf := by
    have hb : BddAbove (Set.range fun n : ℕ =>
        ‖PowerSeries.coeff n f.1‖ * (p : ℝ) ^ (-(n : ℝ) / (m : ℝ))) := by
      rcases weightedCoeff_bdd f.2 with ⟨B, _, hB⟩
      exact ⟨B, by rintro _ ⟨n, rfl⟩; exact hB n⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
    ext n
    change PowerSeries.coeff n f.1 = 0
    have h0 : ‖PowerSeries.coeff n f.1‖ * (p : ℝ) ^ (-(n : ℝ) / (m : ℝ)) = 0 :=
      le_antisymm ((le_ciSup hb n).trans hf.le) (weightedCoeff_nonneg m f.1 n)
    have hr : (p : ℝ) ^ (-(n : ℝ) / (m : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hp_pos _).ne'
    exact norm_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hr)
  map_neg f := by
    change (⨆ n : ℕ, ‖PowerSeries.coeff n (-f.1)‖ * (p : ℝ) ^ (-(n : ℝ) / (m : ℝ))) = _
    simp
  add_le f g := by
    have hbf : BddAbove (Set.range fun n : ℕ =>
        ‖PowerSeries.coeff n f.1‖ * (p : ℝ) ^ (-(n : ℝ) / (m : ℝ))) := by
      rcases weightedCoeff_bdd f.2 with ⟨B, _, hB⟩
      exact ⟨B, by rintro _ ⟨n, rfl⟩; exact hB n⟩
    have hbg : BddAbove (Set.range fun n : ℕ =>
        ‖PowerSeries.coeff n g.1‖ * (p : ℝ) ^ (-(n : ℝ) / (m : ℝ))) := by
      rcases weightedCoeff_bdd g.2 with ⟨B, _, hB⟩
      exact ⟨B, by rintro _ ⟨n, rfl⟩; exact hB n⟩
    refine ciSup_le fun n => ?_
    have hr : 0 ≤ (p : ℝ) ^ (-(n : ℝ) / (m : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg p) _
    change ‖PowerSeries.coeff n (f.1 + g.1)‖ * _ ≤ _
    rw [map_add]
    calc ‖PowerSeries.coeff n f.1 + PowerSeries.coeff n g.1‖ * (p : ℝ) ^ (-(n : ℝ) / (m : ℝ))
        ≤ max ‖PowerSeries.coeff n f.1‖ ‖PowerSeries.coeff n g.1‖ *
            (p : ℝ) ^ (-(n : ℝ) / (m : ℝ)) :=
          mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) hr
      _ = max (‖PowerSeries.coeff n f.1‖ * (p : ℝ) ^ (-(n : ℝ) / (m : ℝ)))
            (‖PowerSeries.coeff n g.1‖ * (p : ℝ) ^ (-(n : ℝ) / (m : ℝ))) :=
          max_mul_of_nonneg _ _ hr
      _ ≤ _ := max_le_max (le_ciSup hbf n) (le_ciSup hbg n)
  mul_le f g := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
    have hbf : BddAbove (Set.range fun n : ℕ =>
        ‖PowerSeries.coeff n f.1‖ * (p : ℝ) ^ (-(n : ℝ) / (m : ℝ))) := by
      rcases weightedCoeff_bdd f.2 with ⟨B, _, hB⟩
      exact ⟨B, by rintro _ ⟨n, rfl⟩; exact hB n⟩
    have hbg : BddAbove (Set.range fun n : ℕ =>
        ‖PowerSeries.coeff n g.1‖ * (p : ℝ) ^ (-(n : ℝ) / (m : ℝ))) := by
      rcases weightedCoeff_bdd g.2 with ⟨B, _, hB⟩
      exact ⟨B, by rintro _ ⟨n, rfl⟩; exact hB n⟩
    have hnf : 0 ≤ ⨆ n : ℕ, ‖PowerSeries.coeff n f.1‖ * (p : ℝ) ^ (-(n : ℝ) / (m : ℝ)) :=
      Real.iSup_nonneg fun n => weightedCoeff_nonneg m f.1 n
    have hng : 0 ≤ ⨆ n : ℕ, ‖PowerSeries.coeff n g.1‖ * (p : ℝ) ^ (-(n : ℝ) / (m : ℝ)) :=
      Real.iSup_nonneg fun n => weightedCoeff_nonneg m g.1 n
    refine ciSup_le fun n => ?_
    have hr_pos : 0 < (p : ℝ) ^ (-(n : ℝ) / (m : ℝ)) := Real.rpow_pos_of_pos hp_pos _
    rw [← le_div_iff₀ hr_pos]
    change ‖PowerSeries.coeff n (f.1 * g.1)‖ ≤ _
    rw [PowerSeries.coeff_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (div_nonneg (mul_nonneg hnf hng) hr_pos.le) fun ij hij => ?_
    rw [le_div_iff₀ hr_pos, norm_mul]
    have hsum : (ij.1 : ℝ) + (ij.2 : ℝ) = (n : ℝ) := by
      exact_mod_cast Finset.mem_antidiagonal.mp hij
    have hexp : -(n : ℝ) / (m : ℝ) = -(ij.1 : ℝ) / (m : ℝ) + -(ij.2 : ℝ) / (m : ℝ) := by
      rw [← hsum]; ring
    have hrew : ‖PowerSeries.coeff ij.1 f.1‖ * ‖PowerSeries.coeff ij.2 g.1‖ *
        (p : ℝ) ^ (-(n : ℝ) / (m : ℝ)) =
        (‖PowerSeries.coeff ij.1 f.1‖ * (p : ℝ) ^ (-(ij.1 : ℝ) / (m : ℝ))) *
          (‖PowerSeries.coeff ij.2 g.1‖ * (p : ℝ) ^ (-(ij.2 : ℝ) / (m : ℝ))) := by
      rw [hexp, Real.rpow_add hp_pos]; ring
    rw [hrew]
    exact mul_le_mul (le_ciSup hbf ij.1) (le_ciSup hbg ij.2)
      (weightedCoeff_nonneg m g.1 ij.2) hnf
  map_one := by
    have h1le : ∀ n : ℕ,
        ‖PowerSeries.coeff n (1 : PowerSeries ℚ_[p])‖ * (p : ℝ) ^ (-(n : ℝ) / (m : ℝ)) ≤ 1 := by
      intro n
      by_cases hn : n = 0
      · subst hn; simp
      · simp [PowerSeries.coeff_one, hn]
    apply le_antisymm (ciSup_le h1le)
    have hb : BddAbove (Set.range fun n : ℕ =>
        ‖PowerSeries.coeff n (1 : PowerSeries ℚ_[p])‖ * (p : ℝ) ^ (-(n : ℝ) / (m : ℝ))) :=
      ⟨1, by rintro _ ⟨n, rfl⟩; exact h1le n⟩
    simpa using le_ciSup hb 0
  emb :=
    { toFun := fun c =>
        ⟨PowerSeries.C c, (hasWeightedCoeffDecay_iff_rpow m _).mpr (by
          refine (tendsto_const_nhds (x := (0 : ℝ)) (f := Filter.atTop)).congr' ?_
          filter_upwards [Filter.eventually_ge_atTop 1] with n hn
          simp [PowerSeries.coeff_C, Nat.one_le_iff_ne_zero.mp hn])⟩
      map_one' := by ext n; simp
      map_mul' := fun a b => by ext n; simp
      map_zero' := by ext n; simp
      map_add' := fun a b => by ext n; simp }
  map_emb c := by
    have hcle : ∀ n : ℕ,
        ‖PowerSeries.coeff n (PowerSeries.C c)‖ * (p : ℝ) ^ (-(n : ℝ) / (m : ℝ)) ≤ ‖c‖ := by
      intro n
      by_cases hn : n = 0
      · subst hn; simp
      · simp [PowerSeries.coeff_C, hn]
    apply le_antisymm (ciSup_le hcle)
    have hb : BddAbove (Set.range fun n : ℕ =>
        ‖PowerSeries.coeff n (PowerSeries.C c)‖ * (p : ℝ) ^ (-(n : ℝ) / (m : ℝ))) :=
      ⟨‖c‖, by rintro _ ⟨n, rfl⟩; exact hcle n⟩
    simpa using le_ciSup hb 0
  map_emb_mul c f := by
    change (⨆ n : ℕ,
      ‖PowerSeries.coeff n (PowerSeries.C c * f.1)‖ * (p : ℝ) ^ (-(n : ℝ) / (m : ℝ))) = _
    simp only [PowerSeries.coeff_C_mul, norm_mul, mul_assoc]
    exact (Real.mul_iSup_of_nonneg (norm_nonneg c) _).symm

private lemma weightedAffinoidNorm_complete (p : ℕ) [hp : Fact p.Prime] (m : ℕ) :
    @CompleteSpace (openDiscAffinoidSubring p m)
      (weightedAffinoidNorm p m).metricBox.ms.toUniformSpace := by
  let B := openDiscAffinoidSubring p m
  let ν := weightedAffinoidNorm p m
  let _ : MetricSpace B := ν.metricBox.ms
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have hw_le : ∀ (f : B) (n : ℕ),
      ‖PowerSeries.coeff n f.1‖ * (p : ℝ) ^ (-(n : ℝ) / (m : ℝ)) ≤ ν.toFun f := by
    intro f n
    rcases weightedCoeff_bdd f.2 with ⟨M, _, hM⟩
    exact le_ciSup ⟨M, by rintro _ ⟨k, rfl⟩; exact hM k⟩ n
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hc_cauchy : ∀ n : ℕ, CauchySeq fun j : ℕ => PowerSeries.coeff n (u j).1 := by
    intro n
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hr_pos : 0 < (p : ℝ) ^ (-(n : ℝ) / (m : ℝ)) := Real.rpow_pos_of_pos hp_pos _
    rcases Metric.cauchySeq_iff.mp hu (ε * (p : ℝ) ^ (-(n : ℝ) / (m : ℝ)))
      (mul_pos hε hr_pos) with ⟨N, hN⟩
    refine ⟨N, fun i hi j hj => ?_⟩
    rw [dist_eq_norm, ← mul_lt_mul_iff_left₀ hr_pos]
    have hle : ‖PowerSeries.coeff n (u i - u j).1‖ * (p : ℝ) ^ (-(n : ℝ) / (m : ℝ)) ≤
        ν.toFun (u i - u j) := hw_le (u i - u j) n
    rw [show PowerSeries.coeff n (u i - u j).1 =
        PowerSeries.coeff n (u i).1 - PowerSeries.coeff n (u j).1 from map_sub _ _ _] at hle
    exact lt_of_le_of_lt hle (hN i hi j hj)
  choose c hc using fun n : ℕ => cauchySeq_tendsto_of_complete (hc_cauchy n)
  have hunif : ∀ ε > 0, ∃ N : ℕ, ∀ i ≥ N, ∀ n : ℕ,
      ‖PowerSeries.coeff n (u i).1 - c n‖ * (p : ℝ) ^ (-(n : ℝ) / (m : ℝ)) ≤ ε := by
    intro ε hε
    rcases Metric.cauchySeq_iff.mp hu ε hε with ⟨N, hN⟩
    refine ⟨N, fun i hi n => ?_⟩
    have hr_nn : 0 ≤ (p : ℝ) ^ (-(n : ℝ) / (m : ℝ)) := Real.rpow_nonneg hp_pos.le _
    have ht : Filter.Tendsto
        (fun j : ℕ => ‖PowerSeries.coeff n (u i).1 - PowerSeries.coeff n (u j).1‖ *
          (p : ℝ) ^ (-(n : ℝ) / (m : ℝ)))
        Filter.atTop
        (nhds (‖PowerSeries.coeff n (u i).1 - c n‖ * (p : ℝ) ^ (-(n : ℝ) / (m : ℝ)))) :=
      ((tendsto_const_nhds.sub (hc n)).norm).mul tendsto_const_nhds
    refine le_of_tendsto ht ?_
    filter_upwards [Filter.eventually_ge_atTop N] with j hj
    exact (hw_le (u i - u j) n).trans (hN i hi j hj).le
  have hdecay : HasWeightedCoeffDecay p m (PowerSeries.mk c) := by
    rw [hasWeightedCoeffDecay_iff_rpow, Metric.tendsto_atTop]
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    rcases hunif (ε / 2) hε2 with ⟨N, hN⟩
    rcases Metric.tendsto_atTop.mp ((hasWeightedCoeffDecay_iff_rpow m (u N).1).mp (u N).2)
      (ε / 2) hε2 with ⟨K, hK⟩
    refine ⟨K, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, PowerSeries.coeff_mk,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hp_pos.le _))]
    have h1 : ‖c n - PowerSeries.coeff n (u N).1‖ * (p : ℝ) ^ (-(n : ℝ) / (m : ℝ)) ≤ ε / 2 := by
      rw [norm_sub_rev]; exact hN N le_rfl n
    have h2 : ‖PowerSeries.coeff n (u N).1‖ * (p : ℝ) ^ (-(n : ℝ) / (m : ℝ)) < ε / 2 := by
      have h := hK n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (weightedCoeff_nonneg m (u N).1 n)] at h
    have hr_nn : 0 ≤ (p : ℝ) ^ (-(n : ℝ) / (m : ℝ)) := Real.rpow_nonneg hp_pos.le _
    have hrew : c n = (c n - PowerSeries.coeff n (u N).1) + PowerSeries.coeff n (u N).1 := by
      ring
    calc ‖c n‖ * (p : ℝ) ^ (-(n : ℝ) / (m : ℝ))
        ≤ (‖c n - PowerSeries.coeff n (u N).1‖ + ‖PowerSeries.coeff n (u N).1‖) *
            (p : ℝ) ^ (-(n : ℝ) / (m : ℝ)) := by
          conv_lhs => rw [hrew]
          exact mul_le_mul_of_nonneg_right (norm_add_le _ _) hr_nn
      _ < ε := by rw [add_mul]; linarith
  let fLim : B := ⟨PowerSeries.mk c, hdecay⟩
  refine ⟨fLim, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  rcases hunif (ε / 2) (half_pos hε) with ⟨N, hN⟩
  refine ⟨N, fun i hi => ?_⟩
  change ν.toFun (u i - fLim) < ε
  refine lt_of_le_of_lt (ciSup_le fun n => ?_) (half_lt_self hε)
  simpa [fLim, map_sub, PowerSeries.coeff_mk] using hN i hi n

/-- **Bounded Power Series `ℤ_p[[X]][1/p]` Is a Complete Separated Tate Ring.** For every prime
`p`, `boundedPowerSeriesSubring p` is a proper subring of `ℚ_p[[X]]` admitting a complete
separated Tate (hence Huber) uniformity whose ring of definition is `ℤ_p[[X]]` with principal ideal
`(p)` and along which `ℚ_p ↪ ℤ_p[[X]][1/p]` is a topological embedding, while `X` is not
topologically nilpotent. -/
theorem boundedPowerSeries_complete_tate_huber (p : ℕ) [hp : Fact p.Prime] :
    boundedPowerSeriesSubring p < ⊤ ∧
    ∃ (u : UniformSpace (boundedPowerSeriesSubring p))
      (embC : ℚ_[p] →+* boundedPowerSeriesSubring p)
      (hX : (PowerSeries.X : PowerSeries ℚ_[p]) ∈ boundedPowerSeriesSubring p),
      (∀ c : ℚ_[p], (embC c).1 = PowerSeries.C c) ∧
      IsCompleteHuberUniformity u ∧
      @IsTateRing (boundedPowerSeriesSubring p) _ u.toTopologicalSpace ∧
      @Topology.IsInducing ℚ_[p] (boundedPowerSeriesSubring p) inferInstance
        u.toTopologicalSpace embC ∧
      ¬ @IsTopologicallyNilpotent (boundedPowerSeriesSubring p) _ u.toTopologicalSpace
          ⟨PowerSeries.X, hX⟩ := by
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.out.one_lt
  have hproper : boundedPowerSeriesSubring p < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    let f : PowerSeries ℚ_[p] := PowerSeries.mk fun n => (p : ℚ_[p])⁻¹ ^ n
    have hf : f ∈ boundedPowerSeriesSubring p := htop.symm ▸ trivial
    rcases hf with ⟨B, _, hB⟩
    rcases Filter.eventually_atTop.mp
      ((tendsto_pow_atTop_atTop_of_one_lt hp_gt1).eventually_gt_atTop B) with ⟨n, hn⟩
    have hle := hB n
    simp only [f, PowerSeries.coeff_mk, norm_pow, norm_inv, Padic.norm_p, inv_inv] at hle
    exact not_lt_of_ge hle (hn n le_rfl)
  let B := boundedPowerSeriesSubring p
  let ν := boundedSupNorm p
  rcases ν.tate_package with ⟨hUG, hT2, hTate, hIndC, _, _⟩
  let _ : MetricSpace B := ν.metricBox.ms
  have hw_le : ∀ (f : B) (n : ℕ), ‖PowerSeries.coeff n f.1‖ ≤ ν.toFun f := fun f n => by
    rcases f.2 with ⟨M, _, hM⟩
    exact le_ciSup ⟨M, by rintro _ ⟨k, rfl⟩; exact hM k⟩ n
  have hComp : CompleteSpace B := by
    refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
    have hc_cauchy : ∀ n : ℕ, CauchySeq fun j : ℕ => PowerSeries.coeff n (u j).1 := by
      intro n
      rw [Metric.cauchySeq_iff]
      intro ε hε
      rcases Metric.cauchySeq_iff.mp hu ε hε with ⟨N, hN⟩
      refine ⟨N, fun i hi j hj => ?_⟩
      rw [dist_eq_norm]
      have hle : ‖PowerSeries.coeff n (u i - u j).1‖ ≤ ν.toFun (u i - u j) :=
        hw_le (u i - u j) n
      rw [show PowerSeries.coeff n (u i - u j).1 =
          PowerSeries.coeff n (u i).1 - PowerSeries.coeff n (u j).1 from map_sub _ _ _] at hle
      exact lt_of_le_of_lt hle (hN i hi j hj)
    choose c hc using fun n : ℕ => cauchySeq_tendsto_of_complete (hc_cauchy n)
    have hunif : ∀ ε > 0, ∃ N : ℕ, ∀ i ≥ N, ∀ n : ℕ,
        ‖PowerSeries.coeff n (u i).1 - c n‖ ≤ ε := by
      intro ε hε
      rcases Metric.cauchySeq_iff.mp hu ε hε with ⟨N, hN⟩
      refine ⟨N, fun i hi n => ?_⟩
      have ht : Filter.Tendsto
          (fun j : ℕ => ‖PowerSeries.coeff n (u i).1 - PowerSeries.coeff n (u j).1‖)
          Filter.atTop (nhds ‖PowerSeries.coeff n (u i).1 - c n‖) :=
        (tendsto_const_nhds.sub (hc n)).norm
      refine le_of_tendsto ht ?_
      filter_upwards [Filter.eventually_ge_atTop N] with j hj
      exact (hw_le (u i - u j) n).trans (hN i hi j hj).le
    rcases hunif 1 zero_lt_one with ⟨N₀, hN₀⟩
    rcases (u N₀).2 with ⟨M₀, hM₀, hM₀b⟩
    have hcbdd : ∀ n : ℕ, ‖c n‖ ≤ M₀ + 1 := fun n => by
      have h1 : ‖c n - PowerSeries.coeff n (u N₀).1‖ ≤ 1 := by
        rw [norm_sub_rev]; exact hN₀ N₀ le_rfl n
      have hrew : c n = (c n - PowerSeries.coeff n (u N₀).1) + PowerSeries.coeff n (u N₀).1 := by
        ring
      rw [hrew]
      linarith [norm_add_le (c n - PowerSeries.coeff n (u N₀).1) (PowerSeries.coeff n (u N₀).1),
        hM₀b n]
    let fLim : B := ⟨PowerSeries.mk c, M₀ + 1, by linarith, fun n => by
      simpa [PowerSeries.coeff_mk] using hcbdd n⟩
    refine ⟨fLim, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
    rcases hunif (ε / 2) (half_pos hε) with ⟨N, hN⟩
    refine ⟨N, fun i hi => ?_⟩
    change ν.toFun (u i - fLim) < ε
    refine lt_of_le_of_lt (ciSup_le fun n => ?_) (half_lt_self hε)
    simpa [fLim, map_sub, PowerSeries.coeff_mk] using hN i hi n
  have hX : (PowerSeries.X : PowerSeries ℚ_[p]) ∈ B := ⟨1, zero_le_one, intPowerSeries_mem_X⟩
  have hNotNilpX : ¬ IsTopologicallyNilpotent (⟨PowerSeries.X, hX⟩ : B) := by
    intro hnilp
    rcases Metric.tendsto_atTop.mp hnilp (1 / 2) (by norm_num) with ⟨N, hN⟩
    have hlt : ν.toFun (⟨PowerSeries.X, hX⟩ ^ N) < 1 / 2 := by
      have h : ν.toFun (⟨PowerSeries.X, hX⟩ ^ N - 0) < 1 / 2 := hN N le_rfl
      rwa [sub_zero] at h
    have hge : (1 : ℝ) ≤ ν.toFun (⟨PowerSeries.X, hX⟩ ^ N) := by
      simpa [PowerSeries.coeff_X_pow] using hw_le (⟨PowerSeries.X, hX⟩ ^ N) N
    linarith
  exact ⟨hproper, ν.metricBox.ms.toUniformSpace, ν.emb, hX, fun _ => rfl,
    ⟨hUG, hComp, hT2, hTate.1⟩, hTate, hIndC, hNotNilpX⟩

/-- **The Tate Algebra `ℚ_p⟨X⟩` Is a Complete Separated Tate Ring.** For every prime `p`,
`tatePowerSeriesSubring p` is strictly contained in `boundedPowerSeriesSubring p` and admits a
complete separated Tate (hence Huber) uniformity with ring of definition `ℤ_p⟨X⟩` and principal
ideal `(p)` along which `ℚ_p ↪ ℚ_p⟨X⟩` is a topological embedding, while `X` is not topologically
nilpotent. -/
theorem tatePowerSeries_complete_tate_huber (p : ℕ) [Fact p.Prime] :
    tatePowerSeriesSubring p < boundedPowerSeriesSubring p ∧
    ∃ (u : UniformSpace (tatePowerSeriesSubring p))
      (embC : ℚ_[p] →+* tatePowerSeriesSubring p)
      (hX : (PowerSeries.X : PowerSeries ℚ_[p]) ∈ tatePowerSeriesSubring p),
      (∀ c : ℚ_[p], (embC c).1 = PowerSeries.C c) ∧
      IsCompleteHuberUniformity u ∧
      @IsTateRing (tatePowerSeriesSubring p) _ u.toTopologicalSpace ∧
      @Topology.IsInducing ℚ_[p] (tatePowerSeriesSubring p) inferInstance
        u.toTopologicalSpace embC ∧
      ¬ @IsTopologicallyNilpotent (tatePowerSeriesSubring p) _ u.toTopologicalSpace
          ⟨PowerSeries.X, hX⟩ := by
  have hle : tatePowerSeriesSubring p ≤ boundedPowerSeriesSubring p := by
    intro f hf
    rcases weightedCoeff_bdd hf with ⟨B, hB0, hB⟩
    exact ⟨B, hB0, fun n => by simpa using hB n⟩
  have hlt : tatePowerSeriesSubring p < boundedPowerSeriesSubring p := by
    refine lt_of_le_of_ne hle fun heq => ?_
    let f : PowerSeries ℚ_[p] := PowerSeries.mk fun _ => (1 : ℚ_[p])
    have hfb : f ∈ boundedPowerSeriesSubring p :=
      ⟨1, zero_le_one, fun n => by simp [f, PowerSeries.coeff_mk]⟩
    have hft : f ∈ tatePowerSeriesSubring p := heq.symm ▸ hfb
    rcases Metric.tendsto_atTop.mp ((hasWeightedCoeffDecay_iff_rpow 0 f).mp hft)
      (1 / 2) (by norm_num) with ⟨N, hN⟩
    have h := hN N le_rfl
    simp [f, PowerSeries.coeff_mk] at h
    linarith
  -- Note `tatePowerSeriesSubring p` and `openDiscAffinoidSubring p 0` are definitionally equal.
  let ν : UltrametricPadicAlgNorm p (tatePowerSeriesSubring p) := weightedAffinoidNorm p 0
  rcases ν.tate_package with ⟨hUG, hT2, hTate, hIndC, _, _⟩
  have hComp : @CompleteSpace (tatePowerSeriesSubring p) ν.metricBox.ms.toUniformSpace :=
    weightedAffinoidNorm_complete p 0
  have hX : (PowerSeries.X : PowerSeries ℚ_[p]) ∈ tatePowerSeriesSubring p := by
    change HasWeightedCoeffDecay p 0 PowerSeries.X
    rw [
      hasWeightedCoeffDecay_iff_rpow]
    refine (tendsto_const_nhds (x := (0 : ℝ)) (f := Filter.atTop)).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hne : n ≠ 1 := by omega
    simp [PowerSeries.coeff_X, hne]
  have hNotNilpX :
      ¬ @IsTopologicallyNilpotent (tatePowerSeriesSubring p) _
          ν.metricBox.ms.toUniformSpace.toTopologicalSpace ⟨PowerSeries.X, hX⟩ := by
    let _ : MetricSpace (tatePowerSeriesSubring p) := ν.metricBox.ms
    intro hnilp
    rcases Metric.tendsto_atTop.mp hnilp (1 / 2) (by norm_num) with ⟨N, hN⟩
    have hlt' : ν.toFun (⟨PowerSeries.X, hX⟩ ^ N) < 1 / 2 := by
      have h : ν.toFun (⟨PowerSeries.X, hX⟩ ^ N - 0) < 1 / 2 := hN N le_rfl
      rwa [sub_zero] at h
    rcases weightedCoeff_bdd (⟨PowerSeries.X, hX⟩ ^ N : tatePowerSeriesSubring p).2 with
      ⟨M, _, hM⟩
    have hge : (1 : ℝ) ≤ ν.toFun (⟨PowerSeries.X, hX⟩ ^ N) := by
      have h : ‖PowerSeries.coeff N ((⟨PowerSeries.X, hX⟩ ^ N : tatePowerSeriesSubring p).1)‖ *
          (p : ℝ) ^ (-(N : ℝ) / ((0 : ℕ) : ℝ)) ≤ ν.toFun (⟨PowerSeries.X, hX⟩ ^ N) :=
        le_ciSup ⟨M, by rintro _ ⟨k, rfl⟩; exact hM k⟩ N
      have hval : ((⟨PowerSeries.X, hX⟩ ^ N : tatePowerSeriesSubring p).1) = PowerSeries.X ^ N :=
        SubmonoidClass.coe_pow _ N
      simpa [hval, PowerSeries.coeff_X_pow] using h
    linarith
  exact ⟨hlt, ν.metricBox.ms.toUniformSpace, ν.emb, hX, fun _ => rfl,
    ⟨hUG, hComp, hT2, hTate.1⟩, hTate, hIndC, hNotNilpX⟩

/-- **Open-Disc Affinoid Exhaustion Subrings `ℚ_p⟨X, X^m / p⟩` Are Complete Separated Tate Rings
with Topologically Nilpotent `X`.** For every prime `p` and every `m ≥ 1`,
`openDiscAffinoidSubring p m` contains `intPowerSeriesSubring p`, `boundedPowerSeriesSubring p`,
`tatePowerSeriesSubring p`, and `p⁻¹ X^m`, yet even the union `⋃_{m ≥ 1} ℚ_p⟨X, X^m / p⟩` is a
proper subset of `ℚ_p[[X]]`; and each `openDiscAffinoidSubring p m` carries a complete separated
Tate (hence Huber) uniformity inducing the `p`-adic topology on `ℚ_p` in which `X` is
topologically nilpotent. -/
theorem openDiscAffinoid_complete_tate_huber (p : ℕ) [hp : Fact p.Prime] :
    (∃ f : PowerSeries ℚ_[p], ∀ m : ℕ, 1 ≤ m → f ∉ openDiscAffinoidSubring p m) ∧
    ∀ m : ℕ, 1 ≤ m →
      intPowerSeriesSubring p ≤ openDiscAffinoidSubring p m ∧
      boundedPowerSeriesSubring p ≤ openDiscAffinoidSubring p m ∧
      tatePowerSeriesSubring p ≤ openDiscAffinoidSubring p m ∧
      PowerSeries.C (p : ℚ_[p])⁻¹ * PowerSeries.X ^ m ∈ openDiscAffinoidSubring p m ∧
      ∃ (u : UniformSpace (openDiscAffinoidSubring p m))
        (embC : ℚ_[p] →+* openDiscAffinoidSubring p m)
        (hX : (PowerSeries.X : PowerSeries ℚ_[p]) ∈ openDiscAffinoidSubring p m),
        (∀ c : ℚ_[p], (embC c).1 = PowerSeries.C c) ∧
        IsCompleteHuberUniformity u ∧
        @IsTateRing (openDiscAffinoidSubring p m) _ u.toTopologicalSpace ∧
        @Topology.IsInducing ℚ_[p] (openDiscAffinoidSubring p m) inferInstance
          u.toTopologicalSpace embC ∧
        @IsTopologicallyNilpotent (openDiscAffinoidSubring p m) _ u.toTopologicalSpace
          ⟨PowerSeries.X, hX⟩ := by
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.out.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_trans zero_lt_one hp_gt1
  refine ⟨?_, fun m hm => ?_⟩
  · -- f = ∑ p^{-n} X^n lies outside ℚ_p⟨X, X^m / p⟩ for every m ≥ 1.
    refine ⟨PowerSeries.mk fun n => (p : ℚ_[p])⁻¹ ^ n, fun m hm hmem => ?_⟩
    rcases Metric.tendsto_atTop.mp ((hasWeightedCoeffDecay_iff_rpow m _).mp hmem)
      (1 / 2) (by norm_num) with ⟨N, hN⟩
    let n : ℕ := max N 1
    have hlt := hN n (le_max_left N 1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (weightedCoeff_nonneg m _ n)] at hlt
    simp only [PowerSeries.coeff_mk, norm_pow, norm_inv, Padic.norm_p, inv_inv] at hlt
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hexp_nn : (0 : ℝ) ≤ (n : ℝ) + -(n : ℝ) / (m : ℝ) := by
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hdiv : (n : ℝ) / (m : ℝ) ≤ (n : ℝ) := div_le_self hn_nn hm1
      rw [neg_div]; linarith
    have hge1 : (1 : ℝ) ≤ (p : ℝ) ^ n * (p : ℝ) ^ (-(n : ℝ) / (m : ℝ)) := by
      rw [← Real.rpow_natCast (p : ℝ) n, ← Real.rpow_add hp_pos]
      exact Real.one_le_rpow hp_gt1.le hexp_nn
    linarith
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
    have hr_lt1 : (p : ℝ) ^ (-(1 : ℝ) / (m : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (div_neg_of_neg_of_pos (by norm_num) hm_pos)
    have hr_nn : 0 ≤ (p : ℝ) ^ (-(1 : ℝ) / (m : ℝ)) := Real.rpow_nonneg hp_pos.le _
    have hr_pow : ∀ n : ℕ, (p : ℝ) ^ (-(n : ℝ) / (m : ℝ)) =
        ((p : ℝ) ^ (-(1 : ℝ) / (m : ℝ))) ^ n := fun n => by
      rw [← Real.rpow_natCast ((p : ℝ) ^ (-(1 : ℝ) / (m : ℝ))) n, ← Real.rpow_mul hp_pos.le]
      congr 1; ring
    have hr_tend : Filter.Tendsto (fun n : ℕ => (p : ℝ) ^ (-(n : ℝ) / (m : ℝ)))
        Filter.atTop (nhds 0) := by
      simp_rw [hr_pow]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt1
    have hbdd_le : boundedPowerSeriesSubring p ≤ openDiscAffinoidSubring p m := by
      intro f ⟨B, _, hB⟩
      refine (hasWeightedCoeffDecay_iff_rpow m f).mpr
        (squeeze_zero (weightedCoeff_nonneg m f)
          (fun n => mul_le_mul_of_nonneg_right (hB n) (Real.rpow_nonneg hp_pos.le _))
          (by simpa using hr_tend.const_mul B))
    have hint_le : intPowerSeriesSubring p ≤ openDiscAffinoidSubring p m :=
      (subring_of_bounded_not_pAdic_ringOfDefinition p).2.1.trans hbdd_le
    have htate_le : tatePowerSeriesSubring p ≤ openDiscAffinoidSubring p m :=
      (tatePowerSeries_complete_tate_huber p).1.le.trans hbdd_le
    have hgen : PowerSeries.C (p : ℚ_[p])⁻¹ * PowerSeries.X ^ m ∈
        openDiscAffinoidSubring p m := by
      refine (hasWeightedCoeffDecay_iff_rpow m _).mpr ?_
      refine (tendsto_const_nhds (x := (0 : ℝ)) (f := Filter.atTop)).congr' ?_
      filter_upwards [Filter.eventually_gt_atTop m] with n hn
      simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, hn.ne']
    have hX : (PowerSeries.X : PowerSeries ℚ_[p]) ∈ openDiscAffinoidSubring p m :=
      hint_le intPowerSeries_mem_X
    let ν := weightedAffinoidNorm p m
    rcases ν.tate_package with ⟨hUG, hT2, hTate, hIndC, _, _⟩
    have hComp := weightedAffinoidNorm_complete p m
    have hNilpX :
        @IsTopologicallyNilpotent (openDiscAffinoidSubring p m) _
          ν.metricBox.ms.toUniformSpace.toTopologicalSpace ⟨PowerSeries.X, hX⟩ := by
      let _ : MetricSpace (openDiscAffinoidSubring p m) := ν.metricBox.ms
      rw [IsTopologicallyNilpotent, Metric.tendsto_atTop]
      intro ε hε
      rcases Filter.eventually_atTop.mp (hr_tend.eventually (gt_mem_nhds hε)) with ⟨N, hN⟩
      refine ⟨N, fun n hn => ?_⟩
      change ν.toFun (⟨PowerSeries.X, hX⟩ ^ n - 0) < ε
      rw [sub_zero]
      have hval : ν.toFun (⟨PowerSeries.X, hX⟩ ^ n) ≤ (p : ℝ) ^ (-(n : ℝ) / (m : ℝ)) := by
        refine ciSup_le fun k => ?_
        change ‖PowerSeries.coeff k (PowerSeries.X ^ n)‖ * (p : ℝ) ^ (-(k : ℝ) / (m : ℝ)) ≤ _
        by_cases hkn : k = n
        · subst hkn; simp
        · simp [PowerSeries.coeff_X_pow, hkn, Real.rpow_nonneg hp_pos.le]
      exact lt_of_le_of_lt hval (hN n hn)
    exact ⟨hint_le, hbdd_le, htate_le, hgen, ν.metricBox.ms.toUniformSpace, ν.emb, hX,
      fun _ => rfl, ⟨hUG, hComp, hT2, hTate.1⟩, hTate, hIndC, hNilpX⟩

end Mathoverflow436946

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_436946.main) := by
  rintro ⟨p, hp, u, hUG, hComp, hT2, hHub, hCont⟩
  exact @Mathoverflow436946.no_complete_huber_topology_padic p hp
    ⟨u, ⟨hUG, hComp, hT2, hHub⟩, hCont⟩
