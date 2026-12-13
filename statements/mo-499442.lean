import Mathlib.Computability.TuringDegree
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Measure.Map

namespace OMA.S_mo_499442

open MeasureTheory Computability
open scoped ENNReal

/-- Basic clopen cylinder set in Cantor space `2^ω` (`ℕ → Bool`). -/
def cantorCyl (w : List Bool) : Set (ℕ → Bool) :=
  {x | ∀ i : Fin w.length, x i.1 = w[i.1]}

/-- Basic clopen cylinder set in Baire space `ω^ω` (`ℕ → ℕ`). -/
def baireCyl (w : List ℕ) : Set (ℕ → ℕ) :=
  {x | ∀ i : Fin w.length, x i.1 = w[i.1]}

/-- An open set enumerated by a sequence of finite cylinder prefixes. -/
def enumOpen {α β : Type*} (cyl : List β → Set α) (e : ℕ × ℕ → Option (List β))
    (n : ℕ) : Set α :=
  ⋃ k : ℕ, match e (n, k) with
    | some w => cyl w
    | none => ∅

/-- A Martin-Löf test relative to oracle set `O` and measure `μ`: a uniformly `O`-computable
sequence of c.e. open sets `U n` with `μ (U n) ≤ 2⁻ⁿ`. -/
def IsMLTest {α β : Type*} [MeasurableSpace α] [Primcodable β]
    (cyl : List β → Set α) (O : Set (ℕ →. ℕ)) (μ : Measure α) (U : ℕ → Set α) : Prop :=
  ∃ e : ℕ × ℕ → Option (List β),
    ComputableIn O e ∧ (∀ n, U n = enumOpen cyl e n) ∧ (∀ n, μ (U n) ≤ (2 : ℝ≥0∞)⁻¹ ^ n)

/-- `x` is 1-Martin-Löf random relative to `(O, μ)` if it escapes every `(O, μ)`-ML test. -/
def IsMLRandom {α β : Type*} [MeasurableSpace α] [Primcodable β]
    (cyl : List β → Set α) (O : Set (ℕ →. ℕ)) (μ : Measure α) (x : α) : Prop :=
  ∀ U, IsMLTest cyl O μ U → x ∉ ⋂ n, U n

/-- A measure `μ` is `O`-computable on basic cylinders if there is an `O`-computable
dyadic-rational approximation `q (w, k) / 2^k` within `2⁻ᵏ` of `(μ (cyl w)).toReal`. -/
def IsComputableMeasure {α β : Type*} [MeasurableSpace α] [Primcodable β]
    (cyl : List β → Set α) (O : Set (ℕ →. ℕ)) (μ : Measure α) : Prop :=
  ∃ q : List β × ℕ → ℕ,
    ComputableIn O q ∧
      ∀ w k, |(q (w, k) : ℝ) / (2 : ℝ) ^ k - (μ (cyl w)).toReal| ≤ (2⁻¹ : ℝ) ^ k

/-- Helper for the unary-delimited embedding `ω^ω → 2^ω`, sending `x` to `1^{x 0} 0 1^{x 1} 0 ...`. -/
def baireToCantorAux (x : ℕ → ℕ) : ℕ → ℕ → ℕ → Bool
  | _, 0, 0 => false
  | _, _ + 1, 0 => true
  | k, 0, p + 1 => baireToCantorAux x (k + 1) (x (k + 1)) p
  | k, r + 1, p + 1 => baireToCantorAux x k r p

/-- Explicit computable homeomorphic embedding `ω^ω ↪ 2^ω` given by `x ↦ 1^{x 0} 0 1^{x 1} 0 ...`. -/
def baireToCantor (x : ℕ → ℕ) (n : ℕ) : Bool :=
  baireToCantorAux x 0 (x 0) n

/-- Partial-function oracle associated to a Cantor sequence `y : ℕ → Bool`. -/
def cantorOracle (y : ℕ → Bool) : ℕ →. ℕ :=
  fun n => Part.some (if y n then 1 else 0)

/-- Partial-function oracle associated to a Baire sequence `x : ℕ → ℕ`. -/
def baireOracle (x : ℕ → ℕ) : ℕ →. ℕ :=
  fun n => Part.some (x n)

/-- Formalization of measure-relativized Martin-Löf randomness on `2^ω` and `ω^ω` (MO-499442):
1. **Atoms vs. Computability (Levin–Kautz Atom Dichotomy)**:
   - Every atom of a measure `μ` on `2^ω` or `ω^ω` is `μ`-ML random relative to any oracle `O`.
   - Every atom of a computable probability measure on `2^ω` is computable.
2. **Dirac Triviality vs. Atomless Measures**:
   - Every `x` in `2^ω` or `ω^ω` is ML-random for its Dirac measure `δ_x`, which is `x`-computable.
   - Any atomless (`NullSingletonClass`) measure assigns zero measure to every singleton `{x}`.
3. **Pushforward Preservation**:
   - Any measurable map `F : ω^ω → 2^ω` with uniformly `O`-c.e. cylinder preimages preserves
     `O`-ML randomness from `μ` to `Measure.map F μ`.
4. **Reduction of `ω^ω` to `2^ω`**:
   - `baireToCantor : ω^ω → 2^ω` is injective, measurable, preserves Turing degree (`baireToCantor x ≡ᵀ x`),
     preserves `O`-ML randomness to `Measure.map baireToCantor μ`, and sends computable probability
     measures on `ω^ω` to computable probability measures on `2^ω`.
5. **Reduction of `σ`-Finite Measures on `ω^ω` to Probability Measures**:
   - Every nonzero `σ`-finite measure `μ` on `ω^ω` is mutually absolutely continuous with a
     probability measure `μ'` on `ω^ω` having the exact same atoms. -/
theorem main :
    (∀ (μ : Measure (ℕ → Bool)) (O : Set (ℕ →. ℕ)) (x : ℕ → Bool),
      0 < μ {x} → IsMLRandom cantorCyl O μ x) ∧
    (∀ (μ : Measure (ℕ → ℕ)) (O : Set (ℕ →. ℕ)) (x : ℕ → ℕ),
      0 < μ {x} → IsMLRandom baireCyl O μ x) ∧
    (∀ (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ] (x : ℕ → Bool),
      IsComputableMeasure cantorCyl ∅ μ → 0 < μ {x} → Computable x) ∧
    (∀ (x : ℕ → Bool) (O : Set (ℕ →. ℕ)),
      IsMLRandom cantorCyl O (Measure.dirac x) x ∧
      IsComputableMeasure cantorCyl {cantorOracle x} (Measure.dirac x)) ∧
    (∀ (x : ℕ → ℕ) (O : Set (ℕ →. ℕ)),
      IsMLRandom baireCyl O (Measure.dirac x) x ∧
      IsComputableMeasure baireCyl {baireOracle x} (Measure.dirac x)) ∧
    (∀ (μ : Measure (ℕ → Bool)), NullSingletonClass μ → ∀ x, μ {x} = 0) ∧
    (∀ (F : (ℕ → ℕ) → (ℕ → Bool)) (μ : Measure (ℕ → ℕ)) (O : Set (ℕ →. ℕ)),
      Measurable F →
      (∃ pull : List Bool × ℕ → Option (List ℕ),
        ComputableIn O pull ∧
        ∀ w, F ⁻¹' cantorCyl w = ⋃ k : ℕ, match pull (w, k) with | some u => baireCyl u | none => ∅) →
      ∀ x, IsMLRandom baireCyl O μ x → IsMLRandom cantorCyl O (Measure.map F μ) (F x)) ∧
    Function.Injective baireToCantor ∧
    Measurable baireToCantor ∧
    (∀ x, TuringEquivalent (cantorOracle (baireToCantor x)) (baireOracle x)) ∧
    (∀ (μ : Measure (ℕ → ℕ)) (O : Set (ℕ →. ℕ)) (x : ℕ → ℕ),
      IsMLRandom baireCyl O μ x →
      IsMLRandom cantorCyl O (Measure.map baireToCantor μ) (baireToCantor x)) ∧
    (∀ (μ : Measure (ℕ → ℕ)) [IsProbabilityMeasure μ] (O : Set (ℕ →. ℕ)),
      IsComputableMeasure baireCyl O μ →
      IsComputableMeasure cantorCyl O (Measure.map baireToCantor μ)) ∧
    (∀ (μ : Measure (ℕ → ℕ)), SigmaFinite μ → μ ≠ 0 →
      ∃ μ' : Measure (ℕ → ℕ),
        IsProbabilityMeasure μ' ∧ μ ≪ μ' ∧ μ' ≪ μ ∧ (∀ x, 0 < μ {x} ↔ 0 < μ' {x})) := by
  sorry

end OMA.S_mo_499442
