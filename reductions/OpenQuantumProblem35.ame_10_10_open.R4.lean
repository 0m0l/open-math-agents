import FormalConjectures.OpenQuantumProblems.«35»
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Real.Sqrt

-- Reduction OpenQuantumProblem35.ame_10_10_open.R4 of Open Quantum Problem 35: AME(10, 10)
-- Credit: @KishanBagaria

/-
# Binary-Quinary 126-Bipartition Reduction for `AME(10, 10)`

Every local index in `Fin 10` factors canonically via Euclidean division by `5` into a binary
coordinate in `Fin 2` and a quinary coordinate in `Fin 5` (`Fin 10 ≃ Fin 2 × Fin 5`). This is the
exact coordinate system used in the recent coupled binary-quinary constructions of `AME(7, 10)`,
`AME(9, 10)`, and `AME(11, 10)`.

Furthermore, in the upstream definition `ExistsAME 10 10`, one must verify normalization and
maximally mixed 5-party reductions across all `10! = 3,628,800` party permutations `π : Perm (Fin 10)`.
By `S_5 × S_5` invariance and square-matrix complement duality (`M M^H = c I → M^H M = c I` for
balanced `5`-vs-`5` bipartitions), it suffices to verify only the `C(10, 5) / 2 = 126` unordered
bipartitions `{A : Finset (Fin 10) | A.card = 5 ∧ 0 ∈ A}` on an unnormalized binary-quinary tensor.

* `H1` (the open 126-bipartition binary-quinary core): existence of an unnormalized coupled
  amplitude tensor `Φ : Config 10 2 → Config 10 5 → ℂ` whose `126` balanced bipartitions containing
  party `0` each have orthonormal unfolding rows. This hypothesis is lossless (equivalent to
  `ExistsAME 10 10`).
* `H2` (even-party pure-state complement duality): for any `m ≥ 1`, `d ≥ 1`, and `2m`-party state
  `ψ`, if the first `m` parties have maximally mixed reduced density matrix, then swapping the first
  `m` and last `m` parties also yields a maximally mixed reduced density matrix.
* `main` proves the binary-quinary bijection transport, automatic normalization from a single
  balanced unitary cut, full `S_5 × S_5` permutation-to-subset reduction (`3,628,800 → 252` cuts),
  and halving (`252 → 126` cuts) via `H2`.
-/

namespace OMA.R_OpenQuantumProblem35_ame_10_10_open_R4

open scoped BigOperators
open OpenQuantumProblem35

/-- `H1` (open 126-cut binary-quinary core): there exists an unnormalized coupled binary-quinary
amplitude tensor `Φ : Config 10 2 → Config 10 5 → ℂ` whose `10^5 × 10^5` unfolding matrix across
every 5-party subset `A` with `0 ∈ A` (126 bipartitions) has orthonormal rows. -/
def H1 : Prop :=
  ∃ Φ : Config 10 2 → Config 10 5 → ℂ,
    ∀ (A : Finset (Fin 10)), A.card = 5 → (0 : Fin 10) ∈ A →
      ∀ (x2 y2 : {i : Fin 10 // i ∈ A} → Fin 2)
        (x5 y5 : {i : Fin 10 // i ∈ A} → Fin 5),
        let S : ℂ :=
          ∑ z2 : {i : Fin 10 // i ∉ A} → Fin 2,
            ∑ z5 : {i : Fin 10 // i ∉ A} → Fin 5,
              Φ (fun i => if hi : i ∈ A then x2 ⟨i, hi⟩ else z2 ⟨i, hi⟩)
                (fun i => if hi : i ∈ A then x5 ⟨i, hi⟩ else z5 ⟨i, hi⟩) *
              star (Φ (fun i => if hi : i ∈ A then y2 ⟨i, hi⟩ else z2 ⟨i, hi⟩)
                (fun i => if hi : i ∈ A then y5 ⟨i, hi⟩ else z5 ⟨i, hi⟩))
        (x2 = y2 ∧ x5 = y5 → S = 1) ∧ (x2 ≠ y2 ∨ x5 ≠ y5 → S = 0)

/-- `H2` (even-party complement duality): for any `m ≥ 1`, `d ≥ 1`, and `2m`-party state vector,
a maximally mixed reduced density matrix on the first `m` parties implies a maximally mixed reduced
density matrix on the complementary `m` parties. -/
def H2 : Prop :=
  ∀ (m d : ℕ) (hm : 1 ≤ m) (hd : 1 ≤ d) (ψ : StateVector (2 * m) d),
    HasMaximallyMixedFirstReduction (n := 2 * m) (d := d) m (by omega) ψ →
    HasMaximallyMixedFirstReduction (n := 2 * m) (d := d) m (by omega)
      (permuteState
        { toFun := fun i => if h : i.1 < m then ⟨i.1 + m, by omega⟩ else ⟨i.1 - m, by omega⟩
          invFun := fun i => if h : i.1 < m then ⟨i.1 + m, by omega⟩ else ⟨i.1 - m, by omega⟩
          left_inv := fun i => by
            by_cases h : i.1 < m
            · have h2 : ¬ i.1 + m < m := by omega
              apply Fin.ext; simp [h, h2]
            · have h2 : i.1 - m < m := by omega
              apply Fin.ext; simp [h, h2]; omega
          right_inv := fun i => by
            by_cases h : i.1 < m
            · have h2 : ¬ i.1 + m < m := by omega
              apply Fin.ext; simp [h, h2]
            · have h2 : i.1 - m < m := by omega
              apply Fin.ext; simp [h, h2]; omega } ψ)

lemma permuteState_comp {n d : ℕ} (σ π : Equiv.Perm (Fin n)) (ψ : StateVector n d) :
    permuteState σ (permuteState π ψ) = permuteState (σ * π) ψ := by
  ext x
  change ψ (permuteConfig π (permuteConfig σ x)) = ψ (permuteConfig (σ * π) x)
  have h : permuteConfig π (permuteConfig σ x) = permuteConfig (σ * π) x := by
    funext i
    simp [permuteConfig, Equiv.Perm.mul_apply]
  rw [h]

lemma sqrt_inv_mul_star :
    ((Real.sqrt (10 ^ 5 : ℝ))⁻¹ : ℂ) * star ((Real.sqrt (10 ^ 5 : ℝ))⁻¹ : ℂ) =
      ((Fintype.card (Config 5 10) : ℂ)⁻¹) := by
  have hsq : Real.sqrt (10 ^ 5 : ℝ) * Real.sqrt (10 ^ 5 : ℝ) = (10 ^ 5 : ℝ) :=
    Real.mul_self_sqrt (by norm_num)
  have hprod : (Real.sqrt (10 ^ 5 : ℝ))⁻¹ * (Real.sqrt (10 ^ 5 : ℝ))⁻¹ = ((10 ^ 5 : ℝ))⁻¹ := by
    rw [← mul_inv, hsq]
  have h1 : ((Real.sqrt (10 ^ 5 : ℝ))⁻¹ : ℂ) * star ((Real.sqrt (10 ^ 5 : ℝ))⁻¹ : ℂ) =
      (((Real.sqrt (10 ^ 5 : ℝ))⁻¹ * (Real.sqrt (10 ^ 5 : ℝ))⁻¹ : ℝ) : ℂ) := by
    simp
  rw [h1, hprod, Complex.ofReal_inv, card_config]
  norm_num

lemma card_filter_perm_lt_five (π : Equiv.Perm (Fin 10)) :
    (Finset.univ.filter (fun i : Fin 10 => (π i).1 < 5)).card = 5 := by
  have hbij :
      (Finset.univ.filter (fun i : Fin 10 => (π i).1 < 5)).card =
        (Finset.univ : Finset (Fin 5)).card := by
    symm
    refine Finset.card_bij (fun (j : Fin 5) _ => π.symm ⟨j.1, by omega⟩) ?_ ?_ ?_
    · intro j _
      simp [j.2]
    · intro j₁ _ j₂ _ h
      have h' := congrArg (fun k => (π k).1) h
      simp at h'
      exact Fin.ext h'
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨⟨(π i).1, hi⟩, Finset.mem_univ _, ?_⟩
      simp
  simpa using hbij

lemma hasMaximallyMixed_of_zero_mem
    (Φ : Config 10 2 → Config 10 5 → ℂ)
    (hΦ : ∀ (A : Finset (Fin 10)), A.card = 5 → (0 : Fin 10) ∈ A →
      ∀ (x2 y2 : {i : Fin 10 // i ∈ A} → Fin 2)
        (x5 y5 : {i : Fin 10 // i ∈ A} → Fin 5),
        let S : ℂ :=
          ∑ z2 : {i : Fin 10 // i ∉ A} → Fin 2,
            ∑ z5 : {i : Fin 10 // i ∉ A} → Fin 5,
              Φ (fun i => if hi : i ∈ A then x2 ⟨i, hi⟩ else z2 ⟨i, hi⟩)
                (fun i => if hi : i ∈ A then x5 ⟨i, hi⟩ else z5 ⟨i, hi⟩) *
              star (Φ (fun i => if hi : i ∈ A then y2 ⟨i, hi⟩ else z2 ⟨i, hi⟩)
                (fun i => if hi : i ∈ A then y5 ⟨i, hi⟩ else z5 ⟨i, hi⟩))
        (x2 = y2 ∧ x5 = y5 → S = 1) ∧ (x2 ≠ y2 ∨ x5 ≠ y5 → S = 0))
    (π : Equiv.Perm (Fin 10))
    (h0 : (π 0).1 < 5) :
    HasMaximallyMixedFirstReduction (n := 10) (d := 10) (10 / 2) (Nat.div_le_self 10 2)
      (permuteState π (mkStateVector fun x : Config 10 10 =>
        ((Real.sqrt (10 ^ 5 : ℝ))⁻¹ : ℂ) *
          Φ (fun i => ⟨(x i).1 / 5, by omega⟩) (fun i => ⟨(x i).1 % 5, by omega⟩))) := by
  let A : Finset (Fin 10) := Finset.univ.filter (fun i : Fin 10 => (π i).1 < 5)
  have hAcard : A.card = 5 := card_filter_perm_lt_five π
  have h0A : (0 : Fin 10) ∈ A := by simp [A, h0]
  let c : ℂ := ((Real.sqrt (10 ^ 5 : ℝ))⁻¹ : ℂ)
  let e : Config 5 10 ≃ ({i : Fin 10 // i ∉ A} → Fin 2) × ({i : Fin 10 // i ∉ A} → Fin 5) :=
    { toFun := fun z =>
        (fun i =>
          have hi : ¬ (π i.1).1 < 5 := by simpa [A] using i.2
          ⟨(z ⟨(π i.1).1 - 5, by omega⟩).1 / 5, by omega⟩,
         fun i =>
          have hi : ¬ (π i.1).1 < 5 := by simpa [A] using i.2
          ⟨(z ⟨(π i.1).1 - 5, by omega⟩).1 % 5, by omega⟩)
      invFun := fun p j =>
        let i : Fin 10 := π.symm ⟨5 + j.1, by omega⟩
        have hi : i ∉ A := by
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, i, Equiv.apply_symm_apply]
          omega
        ⟨5 * (p.1 ⟨i, hi⟩).1 + (p.2 ⟨i, hi⟩).1, by omega⟩
      left_inv := fun z => by
        funext j
        apply Fin.ext
        dsimp
        have hidx : (⟨(π (π.symm ⟨5 + j.1, by omega⟩)).1 - 5, by
            simp only [Equiv.apply_symm_apply]; omega⟩ : Fin 5) = j := by
          apply Fin.ext
          simp
        rw [hidx]
        omega
      right_inv := fun p => by
        ext i
        · have hi : ¬ (π i.1).1 < 5 := by simpa [A] using i.2
          have hi' : π.symm ⟨5 + ((π i.1).1 - 5), by omega⟩ = i.1 := by
            have heq : (⟨5 + ((π i.1).1 - 5), by omega⟩ : Fin 10) = π i.1 := by
              apply Fin.ext; dsimp; omega
            rw [heq, Equiv.symm_apply_apply]
          dsimp
          have hsub : (⟨π.symm ⟨5 + ((π i.1).1 - 5), by omega⟩, by
              simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
              omega⟩ : {k : Fin 10 // k ∉ A}) = i := Subtype.ext hi'
          rw [hsub]
          omega
        · have hi : ¬ (π i.1).1 < 5 := by simpa [A] using i.2
          have hi' : π.symm ⟨5 + ((π i.1).1 - 5), by omega⟩ = i.1 := by
            have heq : (⟨5 + ((π i.1).1 - 5), by omega⟩ : Fin 10) = π i.1 := by
              apply Fin.ext; dsimp; omega
            rw [heq, Equiv.symm_apply_apply]
          dsimp
          have hsub : (⟨π.symm ⟨5 + ((π i.1).1 - 5), by omega⟩, by
              simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
              omega⟩ : {k : Fin 10 // k ∉ A}) = i := Subtype.ext hi'
          rw [hsub]
          omega }
  rw [HasMaximallyMixedFirstReduction]
  ext x y
  rw [reducedDensityFirst, maximallyMixed_apply]
  let x2 : {i : Fin 10 // i ∈ A} → Fin 2 := fun i =>
    ⟨(x ⟨(π i.1).1, (Finset.mem_filter.mp i.2).2⟩).1 / 5, by omega⟩
  let x5 : {i : Fin 10 // i ∈ A} → Fin 5 := fun i =>
    ⟨(x ⟨(π i.1).1, (Finset.mem_filter.mp i.2).2⟩).1 % 5, by omega⟩
  let y2 : {i : Fin 10 // i ∈ A} → Fin 2 := fun i =>
    ⟨(y ⟨(π i.1).1, (Finset.mem_filter.mp i.2).2⟩).1 / 5, by omega⟩
  let y5 : {i : Fin 10 // i ∈ A} → Fin 5 := fun i =>
    ⟨(y ⟨(π i.1).1, (Finset.mem_filter.mp i.2).2⟩).1 % 5, by omega⟩
  have hterm : ∀ z : Config 5 10,
      permuteState π (mkStateVector fun w : Config 10 10 =>
        c * Φ (fun i => ⟨(w i).1 / 5, by omega⟩) (fun i => ⟨(w i).1 % 5, by omega⟩))
          (combineFirst (n := 10) (d := 10) 5 (by decide) x z) *
      star (permuteState π (mkStateVector fun w : Config 10 10 =>
        c * Φ (fun i => ⟨(w i).1 / 5, by omega⟩) (fun i => ⟨(w i).1 % 5, by omega⟩))
          (combineFirst (n := 10) (d := 10) 5 (by decide) y z)) =
      (c * star c) *
        (Φ (fun i => if hi : i ∈ A then x2 ⟨i, hi⟩ else (e z).1 ⟨i, hi⟩)
           (fun i => if hi : i ∈ A then x5 ⟨i, hi⟩ else (e z).2 ⟨i, hi⟩) *
         star (Φ (fun i => if hi : i ∈ A then y2 ⟨i, hi⟩ else (e z).1 ⟨i, hi⟩)
           (fun i => if hi : i ∈ A then y5 ⟨i, hi⟩ else (e z).2 ⟨i, hi⟩))) := by
    intro z
    have hx2 : (fun i : Fin 10 =>
        (⟨(permuteConfig π (combineFirst (n := 10) (d := 10) 5 (by decide) x z) i).1 / 5, by omega⟩ : Fin 2)) =
        (fun i => if hi : i ∈ A then x2 ⟨i, hi⟩ else (e z).1 ⟨i, hi⟩) := by
      funext i
      by_cases hi : i ∈ A
      · have hlt : (π i).1 < 5 := (Finset.mem_filter.mp hi).2
        simp [permuteConfig, combineFirst, hi, hlt, x2]
      · have hge : ¬ (π i).1 < 5 := by simpa [A] using hi
        simp [permuteConfig, combineFirst, hi, hge, e]
    have hx5 : (fun i : Fin 10 =>
        (⟨(permuteConfig π (combineFirst (n := 10) (d := 10) 5 (by decide) x z) i).1 % 5, by omega⟩ : Fin 5)) =
        (fun i => if hi : i ∈ A then x5 ⟨i, hi⟩ else (e z).2 ⟨i, hi⟩) := by
      funext i
      by_cases hi : i ∈ A
      · have hlt : (π i).1 < 5 := (Finset.mem_filter.mp hi).2
        simp [permuteConfig, combineFirst, hi, hlt, x5]
      · have hge : ¬ (π i).1 < 5 := by simpa [A] using hi
        simp [permuteConfig, combineFirst, hi, hge, e]
    have hy2 : (fun i : Fin 10 =>
        (⟨(permuteConfig π (combineFirst (n := 10) (d := 10) 5 (by decide) y z) i).1 / 5, by omega⟩ : Fin 2)) =
        (fun i => if hi : i ∈ A then y2 ⟨i, hi⟩ else (e z).1 ⟨i, hi⟩) := by
      funext i
      by_cases hi : i ∈ A
      · have hlt : (π i).1 < 5 := (Finset.mem_filter.mp hi).2
        simp [permuteConfig, combineFirst, hi, hlt, y2]
      · have hge : ¬ (π i).1 < 5 := by simpa [A] using hi
        simp [permuteConfig, combineFirst, hi, hge, e]
    have hy5 : (fun i : Fin 10 =>
        (⟨(permuteConfig π (combineFirst (n := 10) (d := 10) 5 (by decide) y z) i).1 % 5, by omega⟩ : Fin 5)) =
        (fun i => if hi : i ∈ A then y5 ⟨i, hi⟩ else (e z).2 ⟨i, hi⟩) := by
      funext i
      by_cases hi : i ∈ A
      · have hlt : (π i).1 < 5 := (Finset.mem_filter.mp hi).2
        simp [permuteConfig, combineFirst, hi, hlt, y5]
      · have hge : ¬ (π i).1 < 5 := by simpa [A] using hi
        simp [permuteConfig, combineFirst, hi, hge, e]
    simp only [permuteState_apply, hx2, hx5, hy2, hy5, star_mul']
    ring
  have hsum :
      (∑ z : Config 5 10,
        permuteState π (mkStateVector fun w : Config 10 10 =>
          c * Φ (fun i => ⟨(w i).1 / 5, by omega⟩) (fun i => ⟨(w i).1 % 5, by omega⟩))
            (combineFirst (n := 10) (d := 10) 5 (by decide) x z) *
        star (permuteState π (mkStateVector fun w : Config 10 10 =>
          c * Φ (fun i => ⟨(w i).1 / 5, by omega⟩) (fun i => ⟨(w i).1 % 5, by omega⟩))
            (combineFirst (n := 10) (d := 10) 5 (by decide) y z))) =
      (c * star c) *
        (∑ z2 : {i : Fin 10 // i ∉ A} → Fin 2,
          ∑ z5 : {i : Fin 10 // i ∉ A} → Fin 5,
            Φ (fun i => if hi : i ∈ A then x2 ⟨i, hi⟩ else z2 ⟨i, hi⟩)
              (fun i => if hi : i ∈ A then x5 ⟨i, hi⟩ else z5 ⟨i, hi⟩) *
            star (Φ (fun i => if hi : i ∈ A then y2 ⟨i, hi⟩ else z2 ⟨i, hi⟩)
              (fun i => if hi : i ∈ A then y5 ⟨i, hi⟩ else z5 ⟨i, hi⟩))) := by
    calc
      (∑ z : Config 5 10, _)
          = ∑ z : Config 5 10,
              (c * star c) *
                (Φ (fun i => if hi : i ∈ A then x2 ⟨i, hi⟩ else (e z).1 ⟨i, hi⟩)
                   (fun i => if hi : i ∈ A then x5 ⟨i, hi⟩ else (e z).2 ⟨i, hi⟩) *
                 star (Φ (fun i => if hi : i ∈ A then y2 ⟨i, hi⟩ else (e z).1 ⟨i, hi⟩)
                   (fun i => if hi : i ∈ A then y5 ⟨i, hi⟩ else (e z).2 ⟨i, hi⟩))) := by
              refine Finset.sum_congr rfl ?_
              intro z _
              exact hterm z
      _ = (c * star c) *
            ∑ z : Config 5 10,
              (Φ (fun i => if hi : i ∈ A then x2 ⟨i, hi⟩ else (e z).1 ⟨i, hi⟩)
                 (fun i => if hi : i ∈ A then x5 ⟨i, hi⟩ else (e z).2 ⟨i, hi⟩) *
               star (Φ (fun i => if hi : i ∈ A then y2 ⟨i, hi⟩ else (e z).1 ⟨i, hi⟩)
                 (fun i => if hi : i ∈ A then y5 ⟨i, hi⟩ else (e z).2 ⟨i, hi⟩))) := by
              rw [← Finset.mul_sum]
      _ = (c * star c) *
            ∑ p : ({i : Fin 10 // i ∉ A} → Fin 2) × ({i : Fin 10 // i ∉ A} → Fin 5),
              (Φ (fun i => if hi : i ∈ A then x2 ⟨i, hi⟩ else p.1 ⟨i, hi⟩)
                 (fun i => if hi : i ∈ A then x5 ⟨i, hi⟩ else p.2 ⟨i, hi⟩) *
               star (Φ (fun i => if hi : i ∈ A then y2 ⟨i, hi⟩ else p.1 ⟨i, hi⟩)
                 (fun i => if hi : i ∈ A then y5 ⟨i, hi⟩ else p.2 ⟨i, hi⟩))) := by
              congr 1
              exact Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = (c * star c) *
            (∑ z2 : {i : Fin 10 // i ∉ A} → Fin 2,
              ∑ z5 : {i : Fin 10 // i ∉ A} → Fin 5,
                Φ (fun i => if hi : i ∈ A then x2 ⟨i, hi⟩ else z2 ⟨i, hi⟩)
                  (fun i => if hi : i ∈ A then x5 ⟨i, hi⟩ else z5 ⟨i, hi⟩) *
                star (Φ (fun i => if hi : i ∈ A then y2 ⟨i, hi⟩ else z2 ⟨i, hi⟩)
                  (fun i => if hi : i ∈ A then y5 ⟨i, hi⟩ else z5 ⟨i, hi⟩))) := by
              congr 1
              exact Fintype.sum_prod_type _
  change (∑ z : Config 5 10, _) = if x = y then ((Fintype.card (Config 5 10) : ℂ)⁻¹) else 0
  rw [hsum]
  have hcut := hΦ A hAcard h0A x2 y2 x5 y5
  by_cases hxy : x = y
  · subst hxy
    have h1 : x2 = x2 ∧ x5 = x5 := ⟨rfl, rfl⟩
    rw [hcut.1 h1, mul_one, if_pos rfl]
    exact sqrt_inv_mul_star
  · have hne : x2 ≠ y2 ∨ x5 ≠ y5 := by
      by_contra hall
      push Not at hall
      apply hxy
      funext j
      let i : Fin 10 := π.symm ⟨j.1, by omega⟩
      have hi : i ∈ A := by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, i, Equiv.apply_symm_apply]
        exact j.2
      have h2eq := congrArg Fin.val (congrFun hall.1 ⟨i, hi⟩)
      have h5eq := congrArg Fin.val (congrFun hall.2 ⟨i, hi⟩)
      have hij : (⟨(π i).1, (Finset.mem_filter.mp hi).2⟩ : Fin 5) = j := by
        apply Fin.ext
        simp [i]
      dsimp [x2, y2, x5, y5] at h2eq h5eq
      rw [hij] at h2eq h5eq
      apply Fin.ext
      omega
    rw [hcut.2 hne, mul_zero, if_neg hxy]

lemma isNormalized_of_hasMaximallyMixedFirst
    {n d m : ℕ} (hm : m ≤ n) (hd : 1 ≤ d) (ψ : StateVector n d)
    (hred : HasMaximallyMixedFirstReduction (n := n) (d := d) m hm ψ) :
    IsNormalized ψ := by
  let e : Config m d × Config (n - m) d ≃ Config n d :=
    { toFun := fun p => combineFirst (n := n) (d := d) m hm p.1 p.2
      invFun := fun w => (fun i => w (leftIndex hm i), fun j => w (rightIndex hm j))
      left_inv := fun p =>
        Prod.ext
          (funext fun i => combineFirst_leftIndex hm p.1 p.2 i)
          (funext fun j => combineFirst_rightIndex hm p.1 p.2 j)
      right_inv := fun w => by
        funext i
        by_cases hi : i.1 < m
        · simp [combineFirst, leftIndex, hi]
        · have him : m ≤ i.1 := Nat.le_of_not_gt hi
          simp only [combineFirst, hi, dite_false, rightIndex]
          congr 1
          apply Fin.ext
          dsimp
          omega }
  have htrace :
      (∑ x : Config m d, reducedDensityFirst (n := n) (d := d) m hm ψ x x) = 1 := by
    rw [hred]
    have hdiag : ∀ x : Config m d,
        maximallyMixed m d x x = ((Fintype.card (Config m d) : ℂ)⁻¹) := by
      intro x
      simp [maximallyMixed_apply]
    rw [Finset.sum_congr rfl fun x _ => hdiag x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard_pos : (Fintype.card (Config m d) : ℂ) ≠ 0 := by
      rw [card_config]
      have hd0 : d ≠ 0 := by omega
      exact_mod_cast pow_ne_zero m hd0
    exact mul_inv_cancel₀ hcard_pos
  have hnorm_c : ((‖ψ‖ ^ 2 : ℝ) : ℂ) = 1 := by
    calc
      ((‖ψ‖ ^ 2 : ℝ) : ℂ)
          = ∑ w : Config n d, ((‖ψ w‖ ^ 2 : ℝ) : ℂ) := by
              rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
      _ = ∑ w : Config n d, ψ w * star (ψ w) := by
              refine Finset.sum_congr rfl ?_
              intro w _
              simpa [RCLike.star_def] using (RCLike.mul_conj (ψ w)).symm
      _ = ∑ p : Config m d × Config (n - m) d,
            ψ (combineFirst (n := n) (d := d) m hm p.1 p.2) *
              star (ψ (combineFirst (n := n) (d := d) m hm p.1 p.2)) := by
              symm
              exact Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = ∑ x : Config m d, reducedDensityFirst (n := n) (d := d) m hm ψ x x := by
              rw [Fintype.sum_prod_type]
              rfl
      _ = 1 := htrace
  have hnorm_r : ‖ψ‖ ^ 2 = 1 := by
    exact_mod_cast hnorm_c
  exact (isNormalized_iff_norm_sq_eq_one ψ).2 hnorm_r

theorem main : H1 → H2 → type_of% @OpenQuantumProblem35.ame_10_10_open := by
  intro h1 h2
  obtain ⟨Φ, hΦ⟩ := h1
  let ψ : StateVector 10 10 :=
    mkStateVector fun x : Config 10 10 =>
      ((Real.sqrt (10 ^ 5 : ℝ))⁻¹ : ℂ) *
        Φ (fun i => ⟨(x i).1 / 5, by omega⟩) (fun i => ⟨(x i).1 % 5, by omega⟩)
  have hcase1 : ∀ π : Equiv.Perm (Fin 10), (π 0).1 < 5 →
      HasMaximallyMixedFirstReduction (n := 10) (d := 10) (10 / 2) (Nat.div_le_self 10 2)
        (permuteState π ψ) :=
    fun π h0 => hasMaximallyMixed_of_zero_mem Φ hΦ π h0
  have hid : HasMaximallyMixedFirstReduction (n := 10) (d := 10) (10 / 2) (Nat.div_le_self 10 2) ψ := by
    simpa [permuteState_refl] using hcase1 (Equiv.refl (Fin 10)) (by decide)
  refine ⟨ψ, isNormalized_of_hasMaximallyMixedFirst (Nat.div_le_self 10 2) (by decide) ψ hid, ?_⟩
  intro π
  by_cases h0 : (π 0).1 < 5
  · exact hcase1 π h0
  · let σ : Equiv.Perm (Fin 10) :=
      { toFun := fun i => if h : i.1 < 5 then ⟨i.1 + 5, by omega⟩ else ⟨i.1 - 5, by omega⟩
        invFun := fun i => if h : i.1 < 5 then ⟨i.1 + 5, by omega⟩ else ⟨i.1 - 5, by omega⟩
        left_inv := fun i => by
          by_cases h : i.1 < 5
          · have h2 : ¬ i.1 + 5 < 5 := by omega
            apply Fin.ext; simp [h, h2]
          · have h2 : i.1 - 5 < 5 := by omega
            apply Fin.ext; simp [h, h2]; omega
        right_inv := fun i => by
          by_cases h : i.1 < 5
          · have h2 : ¬ i.1 + 5 < 5 := by omega
            apply Fin.ext; simp [h, h2]
          · have h2 : i.1 - 5 < 5 := by omega
            apply Fin.ext; simp [h, h2]; omega }
    have h0' : ((σ * π) 0).1 < 5 := by
      change (if h : (π 0).1 < 5 then ⟨(π 0).1 + 5, by omega⟩ else (⟨(π 0).1 - 5, by omega⟩ : Fin 10)).1 < 5
      rw [dif_neg h0]
      dsimp
      omega
    have hred' := hcase1 (σ * π) h0'
    have hcomp := h2 5 10 (by omega) (by omega) (permuteState (σ * π) ψ) hred'
    rw [permuteState_comp] at hcomp
    have hinv :
        ({ toFun := fun i => if h : i.1 < 5 then ⟨i.1 + 5, by omega⟩ else ⟨i.1 - 5, by omega⟩
           invFun := fun i => if h : i.1 < 5 then ⟨i.1 + 5, by omega⟩ else ⟨i.1 - 5, by omega⟩
           left_inv := fun i => by
             by_cases h : i.1 < 5
             · have h2 : ¬ i.1 + 5 < 5 := by omega
               apply Fin.ext; simp [h, h2]
             · have h2 : i.1 - 5 < 5 := by omega
               apply Fin.ext; simp [h, h2]; omega
           right_inv := fun i => by
             by_cases h : i.1 < 5
             · have h2 : ¬ i.1 + 5 < 5 := by omega
               apply Fin.ext; simp [h, h2]
             · have h2 : i.1 - 5 < 5 := by omega
               apply Fin.ext; simp [h, h2]; omega } : Equiv.Perm (Fin 10)) * (σ * π) = π := by
      ext i
      change (if h : (σ (π i)).1 < 5 then (⟨(σ (π i)).1 + 5, by omega⟩ : Fin 10) else ⟨(σ (π i)).1 - 5, by omega⟩).1 = (π i).1
      by_cases h : (π i).1 < 5
      · have hσ : (σ (π i)).1 = (π i).1 + 5 := by
          change (if h' : (π i).1 < 5 then (⟨(π i).1 + 5, by omega⟩ : Fin 10) else ⟨(π i).1 - 5, by omega⟩).1 = _
          rw [dif_pos h]
        have hnot : ¬ (σ (π i)).1 < 5 := by omega
        rw [dif_neg hnot]
        dsimp
        omega
      · have hσ : (σ (π i)).1 = (π i).1 - 5 := by
          change (if h' : (π i).1 < 5 then (⟨(π i).1 + 5, by omega⟩ : Fin 10) else ⟨(π i).1 - 5, by omega⟩).1 = _
          rw [dif_neg h]
        have hlt : (σ (π i)).1 < 5 := by omega
        rw [dif_pos hlt]
        dsimp
        omega
    rw [hinv] at hcomp
    exact hcomp

end OMA.R_OpenQuantumProblem35_ame_10_10_open_R4
