import Mathlib

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace OMA.S_mo_119472

abbrev Bits (ι : Type) := ι → Bool

noncomputable def fair : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

instance : IsProbabilityMeasure fair := PMF.toMeasure.isProbabilityMeasure _

noncomputable def coins (ι : Type) : Measure (Bits ι) :=
  Measure.infinitePi (fun _ : ι ↦ fair)

instance (ι : Type) : IsProbabilityMeasure (coins ι) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ι ↦ fair)))

def assemble (yz : Bits ℕ × Bits ℕ) : Bits ℤ
  | .ofNat k => yz.2 k
  | .negSucc k => xor (yz.2 k) (yz.1 k)

def split (x : Bits ℤ) : Bits ℕ × Bits ℕ :=
  (fun k ↦ xor (x (.ofNat k)) (x (.negSucc k)), fun k ↦ x (.ofNat k))

def parity (x : Bits ℤ) : Bits ℕ := (split x).1

def shift (x : Bits ℤ) : Bits ℤ := fun i ↦ x (i + 1)

def fibre (y : Bits ℕ) : Set (Bits ℤ) := parity ⁻¹' {y}

noncomputable def cond (y : Bits ℕ) : Measure (Bits ℤ) :=
  (coins ℕ).map (fun z ↦ assemble (y, z))

/--
An additional nontrivial fibre-mixing example for the final question at
https://mathoverflow.net/questions/119472. In the two-sided fair Bernoulli shift, condition
on the parities of the pairs of coordinates k and -k-1. Every fibre has ambient measure
zero and carries an atomless conditional probability. For each fibre, the correlation
limit holds for all sets measurable for the completed conditional measure and all
target cylinders, as in the symbolic example in the question.
-/
theorem main :
    Measurable assemble ∧ Measurable split ∧
    Function.LeftInverse split assemble ∧ Function.RightInverse split assemble ∧
    ((coins ℕ).prod (coins ℕ)).map assemble = coins ℤ ∧
    Measurable parity ∧ (coins ℤ).map parity = coins ℕ ∧
    Function.Bijective shift ∧ MeasurePreserving shift (coins ℤ) (coins ℤ) ∧
    (∀ ⦃A B : Set (Bits ℤ)⦄, MeasurableSet A → MeasurableSet B →
      Tendsto (fun n : ℕ ↦ (coins ℤ).real (A ∩ (shift^[n]) ⁻¹' B)) atTop
        (𝓝 ((coins ℤ).real A * (coins ℤ).real B))) ∧
    (∀ y, IsProbabilityMeasure (cond y) ∧ MeasurableSet (fibre y) ∧
      coins ℤ (fibre y) = 0 ∧ cond y (fibre y) = 1 ∧ (∀ x, cond y {x} = 0)) ∧
    (∀ ⦃A : Set (Bits ℤ)⦄, MeasurableSet A → Measurable (fun y ↦ cond y A)) ∧
    (∀ ⦃A : Set (Bits ℤ)⦄ ⦃C : Set (Bits ℕ)⦄, MeasurableSet A → MeasurableSet C →
      coins ℤ (A ∩ parity ⁻¹' C) = ∫⁻ y in C, cond y A ∂(coins ℕ)) ∧
    (∀ y ⦃A B : Set (Bits ℤ)⦄, NullMeasurableSet A (cond y) →
      B ∈ measurableCylinders (fun _ : ℤ ↦ Bool) →
      Tendsto (fun n : ℕ ↦ (cond y).real (A ∩ (shift^[n]) ⁻¹' B)) atTop
        (𝓝 ((cond y).real A * (coins ℤ).real B))) := by
  sorry

end OMA.S_mo_119472
