import FormalConjectures.OpenQuantumProblems.«35»
import Mathlib

-- Reduction OpenQuantumProblem35.ame_12_10_open.R2 of Open Quantum Problem 35: AME(12, 10)
-- Credit: @theopavlove
-- Template: the merged reduction OpenQuantumProblem35.ame_10_10_open.R2 (@MBimrose).

/-!
# Reduction of `AME(12, 10)` to a length-twelve code of minimum distance seven over ten symbols

A minimal-support `AME(12,10)` state can be constructed from an orthogonal array
`OA(10^6, 12, 10, 6)` of index one
(Goyeneche--Alsina--Latorre--Riera--Życzkowski, Phys. Rev. A 92, 032316 (2015)), i.e. a set `C` of
`10^6` words in `[10]^12` such that any two distinct words differ in at least seven coordinates:
a (possibly non-linear) code of length `12`, size `10^6` and minimum distance `7` over an alphabet
of ten symbols.  The associated state is the uniform superposition over `C`, with amplitude
`1/sqrt(10^6)` on the words of `C`.  This construction is one-way: it produces a minimal-support
`AME(12,10)` state from such a code, but not every `AME(12,10)` state arises this way.

* `H1` (the open combinatorial core): such a code exists.  This is a finite combinatorial object
  in `[10]^12`, not a statement about amplitudes in `ℂ^(10^12)`: it is what a search or a design
  construction has to produce.
* `H2` (the analytic half): for every such code the uniform superposition over it has maximally
  mixed six-party marginals in every party order.  The proof is a counting argument, not a
  numerical check of the marginals: for any six parties the projection `C → [10]^6` is injective
  (two words agreeing on six coordinates differ in at most six, contradicting distance `≥ 7`) and
  therefore bijective (`10^6 = |[10]^6|`), so every six-party marginal is maximally mixed.  The
  statement module already provides `hasMaximallyMixedFirstReduction_of_completion`, which is
  exactly this lemma with `completion` the inverse of that projection.
* `main` proves the remaining packaging: the state is normalized (a sum over the `10^6` words),
  and `H2` for every permutation of the parties gives `IsAME`.
-/

namespace OMA.R_OpenQuantumProblem35_ame_12_10_open_R2

open OpenQuantumProblem35
open scoped BigOperators

/-- `H1` (the open combinatorial core): there is a set of `10^6` words in `[10]^12` any two of
which differ in at least seven coordinates, i.e. an orthogonal array `OA(10^6, 12, 10, 6)` of index
one. -/
def H1 : Prop :=
  ∃ C : Finset (Config 12 10),
    C.card = 10 ^ 6 ∧
      ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' →
        7 ≤ (Finset.univ.filter (fun i : Fin 12 => c i ≠ c' i)).card

/-- `H2` (the analytic half): for every set of `10^6` words of `[10]^12` whose members differ
pairwise in at least seven coordinates, and every party order, the uniform superposition over it
has maximally mixed six-party marginals. -/
def H2 : Prop :=
  ∀ (C : Finset (Config 12 10)), C.card = 10 ^ 6 →
    (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' →
      7 ≤ (Finset.univ.filter (fun i : Fin 12 => c i ≠ c' i)).card) →
    ∀ π : Equiv.Perm (Fin 12),
      HasMaximallyMixedFirstReduction (n := 12) (d := 10) (12 / 2) (Nat.div_le_self 12 2)
        (permuteState π (mkStateVector fun x : Config 12 10 => if x ∈ C then ((Real.sqrt (10 ^ 6 : ℝ))⁻¹ : ℂ) else 0))

/-- The squared modulus of the amplitude `1/sqrt(10^6)` is `1/10^6`. -/
lemma norm_sqrt_amp_sq : ‖((Real.sqrt (10 ^ 6 : ℝ))⁻¹ : ℂ)‖ ^ 2 = ((10 ^ 6 : ℝ))⁻¹ := by
  have hsq : Real.sqrt (10 ^ 6 : ℝ) ^ 2 = (10 ^ 6 : ℝ) := Real.sq_sqrt (by norm_num)
  have h1 : ‖((Real.sqrt (10 ^ 6 : ℝ))⁻¹ : ℂ)‖ = (Real.sqrt (10 ^ 6 : ℝ))⁻¹ := by
    simp [Complex.norm_real, Real.norm_eq_abs]
  rw [h1, inv_pow, hsq]

/-- The uniform superposition over a set `C` of `10^6` words of `[10]^12`, with amplitude
`1/sqrt(10^6)`, is normalized. -/
lemma norm_codeState (C : Finset (Config 12 10)) (hcard : C.card = 10 ^ 6) :
    IsNormalized (mkStateVector fun x : Config 12 10 => if x ∈ C then ((Real.sqrt (10 ^ 6 : ℝ))⁻¹ : ℂ) else 0) := by
  rw [isNormalized_iff_norm_sq_eq_one, EuclideanSpace.norm_sq_eq]
  have hcongr : ∀ x : Config 12 10,
      ‖(mkStateVector fun y : Config 12 10 => if y ∈ C then ((Real.sqrt (10 ^ 6 : ℝ))⁻¹ : ℂ) else 0) x‖ ^ 2 =
        (if x ∈ C then ((10 ^ 6 : ℝ))⁻¹ else 0) := by
    intro x
    by_cases hx : x ∈ C
    · simp only [mkStateVector_apply, hx, if_pos, norm_sqrt_amp_sq]
    · simp [mkStateVector_apply, hx]
  rw [Finset.sum_congr rfl fun x _ => hcongr x]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul]
  rw [hcard]
  norm_num

/-- `H1` and `H2` give `ExistsAME 12 10`: the uniform superposition over the code is normalized
and every permutation of the parties has a maximally mixed six-party marginal. -/
theorem main : H1 → H2 → type_of% @OpenQuantumProblem35.ame_12_10_open := by
  intro h1 h2
  obtain ⟨C, hcard, hdist⟩ := h1
  exact ⟨mkStateVector fun x : Config 12 10 => if x ∈ C then ((Real.sqrt (10 ^ 6 : ℝ))⁻¹ : ℂ) else 0,
    norm_codeState C hcard, fun π => h2 C hcard hdist π⟩

end OMA.R_OpenQuantumProblem35_ame_12_10_open_R2
