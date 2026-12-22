import FormalConjectures.OpenQuantumProblems.«35»

-- Reduction OpenQuantumProblem35.ame_8_10_open.R2 of Open Quantum Problem 35: AME(8, 10)
-- Credit: @MBimrose

/-!
# Reduction of `AME(8, 10)` to a length-eight code of minimum distance five over ten symbols

A minimal-support `AME(8,10)` state can be constructed from an orthogonal array
`OA(10^4, 8, 10, 4)` of index one
(Goyeneche--Alsina--Latorre--Riera--Życzkowski, Phys. Rev. A 92, 032316 (2015)), i.e. a set `C` of
`10^4` words in `[10]^8` such that any two distinct words differ in at least five coordinates:
a (possibly non-linear) code of length `8`, size `10^4` and minimum distance `5` over an alphabet
of ten symbols.  The associated state is the uniform superposition over `C`, with amplitude
`1/100 = 1/sqrt(10^4)` on the words of `C`.  This construction is one-way: it produces a
minimal-support `AME(8,10)` state from such a code, but not every `AME(8,10)` state arises this way.

* `H1` (the open combinatorial core): such a code exists.  This is a finite combinatorial object
  in `[10]^8`, not a statement about amplitudes in `ℂ^(10^8)`; it is a sufficient classical
  minimal-support formulation of `AME(8,10)` via the `4`-uniform orthogonal array, and it is what
  a search or a design construction has to produce.
* `H2` (the analytic half): for every such code the uniform superposition over it has maximally
  mixed four-party marginals in every party order.  The proof is a counting argument, not a
  numerical check of `70` marginals: for any four parties the projection `C → [10]^4` is
  injective (distance `≥ 5`) and therefore bijective (`10^4 = |[10]^4|`), so every four-party
  marginal is maximally mixed.  `H2` is proved sorry-free in the companion step file.
* `main` proves the remaining packaging: the state is normalized (a sum over the `10^4` words),
  and `H2` for every permutation of the parties gives `IsAME`.

Credit: @MBimrose
-/

namespace OMA.R_OpenQuantumProblem35_ame_8_10_open_R2

open OpenQuantumProblem35
open scoped BigOperators

/-- The uniform superposition over a set `C` of `10^4` words of `[10]^8`, with amplitude
`1/100`, is normalized. -/
lemma norm_codeState (C : Finset (Config 8 10)) (hcard : C.card = 10 ^ 4) :
    IsNormalized (mkStateVector fun x : Config 8 10 => if x ∈ C then (100 : ℂ)⁻¹ else 0) := by
  rw [isNormalized_iff_norm_sq_eq_one, EuclideanSpace.norm_sq_eq]
  have hnorm : ‖((100 : ℂ))⁻¹‖ ^ 2 = (10000 : ℝ)⁻¹ := by
    simp
    norm_num
  have hsum : ∑ x : Config 8 10,
      ‖(mkStateVector fun y : Config 8 10 => if y ∈ C then (100 : ℂ)⁻¹ else 0) x‖ ^ 2 =
      C.card * (10000 : ℝ)⁻¹ := by
    have hcongr : ∀ x : Config 8 10,
        ‖(mkStateVector fun y : Config 8 10 => if y ∈ C then (100 : ℂ)⁻¹ else 0) x‖ ^ 2 =
          (if x ∈ C then (10000 : ℝ)⁻¹ else 0) := by
      intro x
      by_cases hx : x ∈ C
      · simp only [if_pos hx]
        exact hnorm
      · simp only [if_neg hx]
        simp
    rw [Finset.sum_congr rfl fun x _ => hcongr x]
    rw [← Finset.sum_filter]
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, hcard]
  norm_num

/-- `H1` (the open combinatorial core): there is a set of `10^4` words in `[10]^8` any two of
which differ in at least five coordinates, i.e. an orthogonal array `OA(10^4, 8, 10, 4)` of index
one. -/
def H1 : Prop :=
  ∃ C : Finset (Config 8 10),
    C.card = 10 ^ 4 ∧
      ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' →
        5 ≤ (Finset.univ.filter (fun i : Fin 8 => c i ≠ c' i)).card

/-- `H2` (the analytic half): for every set of `10^4` words of `[10]^8` whose members differ
pairwise in at least five coordinates, the uniform superposition over it has maximally mixed
four-party marginals in every party order. -/
def H2 : Prop :=
  ∀ (C : Finset (Config 8 10)), C.card = 10 ^ 4 →
    (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' →
      5 ≤ (Finset.univ.filter (fun i : Fin 8 => c i ≠ c' i)).card) →
    ∀ π : Equiv.Perm (Fin 8),
      HasMaximallyMixedFirstReduction (n := 8) (d := 10) (8 / 2) (Nat.div_le_self 8 2)
        (permuteState π (mkStateVector fun x : Config 8 10 => if x ∈ C then (100 : ℂ)⁻¹ else 0))

/-- `H1` and `H2` give `ExistsAME 8 10`: the uniform superposition over the code is normalized
and every permutation of the parties has a maximally mixed four-party marginal. -/
theorem main : H1 → H2 → type_of% @OpenQuantumProblem35.ame_8_10_open := by
  intro h1 h2
  obtain ⟨C, hcard, hdist⟩ := h1
  exact ⟨mkStateVector fun x : Config 8 10 => if x ∈ C then (100 : ℂ)⁻¹ else 0,
    norm_codeState C hcard, fun π => h2 C hcard hdist π⟩

end OMA.R_OpenQuantumProblem35_ame_8_10_open_R2
