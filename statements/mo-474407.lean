import Mathlib

/-!
# Point observations for regression into a separable L² space

Source: https://mathoverflow.net/questions/474407
Credit: @sturdy4days

We take real outputs and a probability law ρ on sites. Use the separable
Hilbert space L²(ρ) with its Borel σ-algebra. A common jointly measurable
version makes point observations meaningful under independent random design.
No bounded point evaluation on L² is asserted.

A row z encodes (u,v), the map v returns the target and A i z is the i-th
candidate's prediction on u. Thus the law μ of z need not be known. The
empirical loss in the question is normalized by nm. Its values require the
predictions and targets at the sampled sites. Whether the sampled inputs
suffice to compute a given prediction is a separate modeling assumption.

We give a mean-square error bound when the scalar squared loss has a second
moment, and L¹ convergence under just finite expected loss. For data-dependent
selection the guarantee here is for a fixed finite nonempty class. Taking
the class to be a singleton gives the fixed predictor result.
-/

namespace OMA.S_mo_474407

open MeasureTheory ProbabilityTheory

noncomputable def avg {n m : ℕ} (a : Fin n → Fin m → ℝ) : ℝ :=
  (∑ i, ∑ j, a i j) / ((n:ℝ) * m)

/-- Pairwise independence is only required if the two observations have
different rows and different columns. -/
def Samples {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E] {n m : ℕ}
    (P : Measure Ω) (μ : Measure E) (W : Fin n → Fin m → Ω → E) : Prop :=
  (∀ i j, MeasurePreserving (W i j) P μ) ∧
    ∀ i j k l, i ≠ k → j ≠ l → IndepFun (W i j) (W k l) P

noncomputable def empirical {Ω E : Type} {n m : ℕ} (W : Fin n → Fin m → Ω → E)
    (f : E → ℝ) (ω : Ω) : ℝ := avg (fun i j => f (W i j ω))

/-- One version, fixed before sampling, for all possible predictions and targets. -/
def Reader {X : Type} [MeasurableSpace X] (ρ : Measure X)
    [MeasurableSpace (Lp ℝ 2 ρ)] (e : Lp ℝ 2 ρ × X → ℝ) : Prop :=
  Measurable e ∧ ∀ f : Lp ℝ 2 ρ, (fun x => e (f,x)) =ᵐ[ρ] (f : X → ℝ)

/-- The prediction A z and the target v z are evaluated at the same site x. -/
noncomputable def loss {X Z : Type} [MeasurableSpace X] {ρ : Measure X}
    (e : Lp ℝ 2 ρ × X → ℝ) (A v : Z → Lp ℝ 2 ρ) (p : Z × X) : ℝ :=
  (e (A p.1, p.2) - e (v p.1, p.2)) ^ 2

noncomputable def risk {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]
    {ρ : Measure X} (μ : Measure Z) (A v : Z → Lp ℝ 2 ρ) : ℝ :=
  ∫ z, ‖A z - v z‖ ^ 2 ∂μ

/-- The sites are shared across rows. Only n data and m sites are sampled. -/
def grid {Ω Z X : Type} {n m : ℕ} (y : Fin n → Ω → Z) (x : Fin m → Ω → X)
    (i : Fin n) (j : Fin m) (ω : Ω) : Z × X := (y i ω, x j ω)


/-- All row draws and all site draws form a single independent family. -/
def JointIndep {Ω Z X : Type} [MeasurableSpace Ω] [mZ : MeasurableSpace Z] [mX : MeasurableSpace X]
    {n m : ℕ} (P : Measure Ω) (y : Fin n → Ω → Z) (x : Fin m → Ω → X) : Prop :=
  let E : Fin n ⊕ Fin m → Type := Sum.elim (fun _ => Z) (fun _ => X)
  let M : ∀ i, MeasurableSpace (E i) :=
    Sum.rec (motive := fun i => MeasurableSpace (E i))
      (fun _ => mZ) (fun _ => mX)
  let F : ∀ i, Ω → E i := Sum.rec (motive := fun i => Ω → E i) y x
  iIndepFun (m := M) F P

/-- Unbiasedness and a variance estimate for each candidate. The same data
and sites are used for every candidate. -/
def Moments {X Z ι : Type} [MeasurableSpace X] [MeasurableSpace Z]
    {ρ : Measure X} (μ : Measure Z) (e : Lp ℝ 2 ρ × X → ℝ)
    (A : ι → Z → Lp ℝ 2 ρ) (v : Z → Lp ℝ 2 ρ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n m : ℕ}, 0 < n → 0 < m →
    ∀ (y : Fin n → Ω → Z) (x : Fin m → Ω → X), Samples P (μ.prod ρ) (grid y x) →
    let f := fun i => empirical (grid y x) (loss e (A i) v)
    let r := fun i => risk μ (A i) v
    (∃ a : Ω → ι, (∀ ω i, f (a ω) ω ≤ f i ω) ∧ Measurable (fun ω => r (a ω))) ∧
    ∀ i, Integrable (f i) P ∧ (∫ ω, f i ω ∂P) = r i ∧
      (Integrable (fun p => loss e (A i) v p ^ 2) (μ.prod ρ) →
        Integrable (fun ω => (f i ω - r i) ^ 2) P ∧
        (∫ ω, (f i ω - r i) ^ 2 ∂P) ≤
          (∫ p, (loss e (A i) v p - r i) ^ 2 ∂μ.prod ρ) / (min n m : ℕ))

/-- One threshold works for both sample sizes and for all members of the
finite class. Any empirical minimizer with measurable population risk
has expected excess at most ε over the best candidate. -/
def Consistent {X Z ι : Type} [MeasurableSpace X] [MeasurableSpace Z]
    {ρ : Measure X} (μ : Measure Z) (e : Lp ℝ 2 ρ × X → ℝ)
    (A : ι → Z → Lp ℝ 2 ρ) (v : Z → Lp ℝ 2 ρ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n m : ℕ}, 0 < n → 0 < m → N ≤ n → N ≤ m →
    ∀ (y : Fin n → Ω → Z) (x : Fin m → Ω → X), Samples P (μ.prod ρ) (grid y x) →
    let f := fun i => empirical (grid y x) (loss e (A i) v)
    let r := fun i => risk μ (A i) v
    (∀ i, (∫ ω, |f i ω - r i| ∂P) ≤ ε) ∧
    ∀ a : Ω → ι, (∀ ω i, f (a ω) ω ≤ f i ω) → Measurable (fun ω => r (a ω)) →
      ∀ j, (∫ ω, r (a ω) ∂P) - r j ≤ ε

theorem main :
    (∀ {Ω Z X : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace X]
      {n m : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} {ρ : Measure X}
      {y : Fin n → Ω → Z} {x : Fin m → Ω → X},
      (∀ i, MeasurePreserving (y i) P μ) → (∀ j, MeasurePreserving (x j) P ρ) →
      JointIndep P y x → Samples P (μ.prod ρ) (grid y x)) ∧
    ∀ (X : Type) [MeasurableSpace X] (ρ : Measure X) [IsProbabilityMeasure ρ]
      [MeasurableSpace (Lp ℝ 2 ρ)] [BorelSpace (Lp ℝ 2 ρ)]
      [SecondCountableTopology (Lp ℝ 2 ρ)],
      ∃ e : Lp ℝ 2 ρ × X → ℝ, Reader ρ e ∧
      ∀ (Z : Type) [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
        (ι : Type) [Fintype ι] [Nonempty ι]
        (A : ι → Z → Lp ℝ 2 ρ) (v : Z → Lp ℝ 2 ρ),
        (∀ i, Measurable (A i)) → Measurable v →
        (∀ i, Integrable (fun z => ‖A i z - v z‖ ^ 2) μ) →
        Moments μ e A v ∧ Consistent μ e A v := by
  sorry

end OMA.S_mo_474407
