import FormalConjectures.Wikipedia.TarskiExponentialFunctionProblem

/-!
# Reduction via effective separation at regular exponential-algebraic points

This is the Macintyre-Wilkie weak Schanuel route, with the computational
analytic input stated directly as semidecision of regular zeros in an open
region. See Berarducci and Gallinaro, arXiv:2603.08365, introduction and
Conjecture 13.4. The polynomial representation follows the reduction
of the conditional Macintyre-Wilkie theorem by @yuka30240; unlike that
reduction, the separation estimate here is unconditional and the third
step need not choose rational boxes in a particular form.
-/

namespace OMA.R_TarskiExponentialFunctionProblem_tarski_exponential_function_problem_R1

open FirstOrder

/-- Effective existential-to-full-theory reduction for the real exponential
field. Here exponential-polynomial feasibility need only be semidecidable. -/
def H1 : Prop :=
  let P := List (ℤ × List (Bool × ℕ))
  let val := fun (p : P) {n : ℕ} (x : Fin n → ℝ) =>
    (p.map fun t => (t.1 : ℝ) * (t.2.map fun v =>
      let u := if h : v.2 < n then x ⟨v.2, h⟩ else 0
      if v.1 then Real.exp u else u).prod).sum
  (∃ test : P × (List P × ℕ) → Bool, Computable test ∧ ∀ p,
    (∃ w, test (p, w) = true) ↔ ∃ (n : ℕ) (x : Fin n → ℝ), val p x = 0) →
    (Language.orderedExpField.completeTheory ℝ).IsDecidable

/-- A nonempty exponential-algebraic locus has a witness among regular
zeros of a square system of rational exponential polynomials. -/
def H2 : Prop :=
  let P := List (ℤ × List (Bool × ℕ))
  let val := fun (p : P) {n : ℕ} (x : Fin n → ℝ) =>
    (p.map fun t => (t.1 : ℝ) * (t.2.map fun v =>
      let u := if h : v.2 < n then x ⟨v.2, h⟩ else 0
      if v.1 then Real.exp u else u).prod).sum
  let sys := fun (s : List P) (x : Fin s.length → ℝ) (j : Fin s.length) => val (s.get j) x
  ∀ p : P, (∃ (n : ℕ) (x : Fin n → ℝ), val p x = 0) →
    ∃ (s : List P) (x : Fin s.length → ℝ),
      sys s x = 0 ∧ IsUnit (fderiv ℝ (sys s) x) ∧ val p x = 0

/-- Regular zeros in an open region given by a strict exponential-polynomial
inequality can be semidecided by finite precision computation. The last
input to the Boolean test is the finite certificate. -/
def H3 : Prop :=
  let P := List (ℤ × List (Bool × ℕ))
  let val := fun (p : P) {n : ℕ} (x : Fin n → ℝ) =>
    (p.map fun t => (t.1 : ℝ) * (t.2.map fun v =>
      let u := if h : v.2 < n then x ⟨v.2, h⟩ else 0
      if v.1 then Real.exp u else u).prod).sum
  let sys := fun (s : List P) (x : Fin s.length → ℝ) (j : Fin s.length) => val (s.get j) x
  ∃ check : ((P × List P) × ℕ) × ℕ → Bool, Computable check ∧ ∀ p s k,
    (∃ t, check (((p, s), k), t) = true) ↔
      ∃ x : Fin s.length → ℝ, sys s x = 0 ∧ IsUnit (fderiv ℝ (sys s) x) ∧
        |val p x| < 1 / ((k : ℝ) + 1)

/-- Weak Schanuel separation estimate, expressed using reciprocal integer
precision, without any transcendence conjecture assumed. -/
def H4 : Prop :=
  let P := List (ℤ × List (Bool × ℕ))
  let val := fun (p : P) {n : ℕ} (x : Fin n → ℝ) =>
    (p.map fun t => (t.1 : ℝ) * (t.2.map fun v =>
      let u := if h : v.2 < n then x ⟨v.2, h⟩ else 0
      if v.1 then Real.exp u else u).prod).sum
  let sys := fun (s : List P) (x : Fin s.length → ℝ) (j : Fin s.length) => val (s.get j) x
  ∃ precision : P × List P → ℕ, Computable precision ∧ ∀ p s (x : Fin s.length → ℝ),
    sys s x = 0 → IsUnit (fderiv ℝ (sys s) x) →
    val p x = 0 ∨ 1 / ((precision (p, s) : ℝ) + 1) ≤ |val p x|

theorem main : H1 → H2 → H3 → H4 →
    type_of% @TarskiExponentialFunctionProblem.tarski_exponential_function_problem := by
  intro hLogic hWitness hRegular hGap
  let P := List (ℤ × List (Bool × ℕ))
  obtain ⟨check, hc, hcheck⟩ := hRegular
  obtain ⟨precision, hp, hprec⟩ := hGap
  let test := fun w : P × (List P × ℕ) =>
    check (((w.1, w.2.1), precision (w.1, w.2.1)), w.2.2)
  have hpair : Computable (fun w : P × (List P × ℕ) => (w.1, w.2.1)) :=
    Computable.fst.pair (Computable.fst.comp Computable.snd)
  apply hLogic
  refine ⟨test, hc.comp ((hpair.pair (hp.comp hpair)).pair (Computable.snd.comp Computable.snd)), ?_⟩
  intro p
  constructor
  · rintro ⟨⟨s, t⟩, ht⟩
    obtain ⟨x, hx, hunit, hsmall⟩ := (hcheck p s _).mp ⟨t, ht⟩
    exact ⟨s.length, x, (hprec p s x hx hunit).resolve_right hsmall.not_ge⟩
  · intro h
    obtain ⟨s, x, hx, hu, hzero⟩ := hWitness p h
    have h : ∃ t, check (((p, s), precision (p, s)), t) = true := by
      apply (hcheck p s _).mpr
      refine ⟨x, hx, hu, ?_⟩
      rw [hzero, abs_zero]
      positivity
    obtain ⟨t, ht⟩ := h
    exact ⟨(s, t), ht⟩

end OMA.R_TarskiExponentialFunctionProblem_tarski_exponential_function_problem_R1
