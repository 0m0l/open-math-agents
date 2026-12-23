-- Credit: @dynamicwebpaige

import OMAStatements.S_arxiv_2508_08459

namespace OMA.R_arxiv_2508_08459_R1

open Filter
open scoped BigOperators Topology Matrix.Norms.Frobenius

private lemma generator_row_sum (p : Bool → Bool → ℝ) (n : ℕ)
    (x : OMA.S_arxiv_2508_08459.Config n) :
    ∑ y : OMA.S_arxiv_2508_08459.Config n,
      OMA.S_arxiv_2508_08459.generator p n x y = 0 := by
  have h1 :
      ∑ y : OMA.S_arxiv_2508_08459.Config n, ∑ i : Fin n,
        (if Function.update x i (!(x i)) = y then
          OMA.S_arxiv_2508_08459.flipRate p x i else 0) =
      ∑ i : Fin n, OMA.S_arxiv_2508_08459.flipRate p x i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  have h2 :
      ∑ y : OMA.S_arxiv_2508_08459.Config n, ∑ i : Fin n,
        (if x = y then OMA.S_arxiv_2508_08459.flipRate p x i else 0) =
      ∑ i : Fin n, OMA.S_arxiv_2508_08459.flipRate p x i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  simp only [OMA.S_arxiv_2508_08459.generator, Matrix.of_apply, Finset.sum_sub_distrib,
    h1, h2, sub_self]

private lemma smul_generator_pow_row_sum (p : Bool → Bool → ℝ) (n : ℕ) (t : ℝ)
    (m : ℕ) (x : OMA.S_arxiv_2508_08459.Config n) :
    ∑ y : OMA.S_arxiv_2508_08459.Config n,
      ((t • OMA.S_arxiv_2508_08459.generator p n) ^ m) x y =
      if m = 0 then 1 else 0 := by
  cases m with
  | zero =>
    simp [Matrix.one_apply]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, pow_succ, Matrix.mul_apply, Matrix.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun z _ => ?_
    have hz : ∑ y : OMA.S_arxiv_2508_08459.Config n,
        ((t • OMA.S_arxiv_2508_08459.generator p n) ^ k) x z *
          (t * OMA.S_arxiv_2508_08459.generator p n z y) =
        ((t • OMA.S_arxiv_2508_08459.generator p n) ^ k) x z *
          (t * ∑ y : OMA.S_arxiv_2508_08459.Config n,
            OMA.S_arxiv_2508_08459.generator p n z y) := by
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [hz, generator_row_sum, mul_zero, mul_zero]

private lemma exp_smul_generator_row_sum (p : Bool → Bool → ℝ) (n : ℕ) (t : ℝ)
    (x : OMA.S_arxiv_2508_08459.Config n) :
    ∑ y : OMA.S_arxiv_2508_08459.Config n,
      (NormedSpace.exp (t • OMA.S_arxiv_2508_08459.generator p n)) x y = 1 := by
  have hsum : HasSum
      (fun m : ℕ => ((m.factorial : ℝ)⁻¹) • (t • OMA.S_arxiv_2508_08459.generator p n) ^ m)
      (NormedSpace.exp (t • OMA.S_arxiv_2508_08459.generator p n)) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • OMA.S_arxiv_2508_08459.generator p n)
  let rowSum : Matrix (OMA.S_arxiv_2508_08459.Config n)
      (OMA.S_arxiv_2508_08459.Config n) ℝ →+ ℝ :=
    { toFun := fun M => ∑ y : OMA.S_arxiv_2508_08459.Config n, M x y
      map_zero' := by simp
      map_add' := fun A B => by simp [Finset.sum_add_distrib] }
  have hcont : Continuous rowSum := by
    change Continuous fun M : Matrix (OMA.S_arxiv_2508_08459.Config n)
        (OMA.S_arxiv_2508_08459.Config n) ℝ =>
      ∑ y : OMA.S_arxiv_2508_08459.Config n, M x y
    refine continuous_finsetSum Finset.univ fun y _ => ?_
    exact (continuous_apply y).comp (continuous_apply x)
  have hmap : HasSum
      (fun m : ℕ => rowSum (((m.factorial : ℝ)⁻¹) • (t • OMA.S_arxiv_2508_08459.generator p n) ^ m))
      (rowSum (NormedSpace.exp (t • OMA.S_arxiv_2508_08459.generator p n))) :=
    hsum.map rowSum hcont
  have hterm : (fun m : ℕ =>
      rowSum (((m.factorial : ℝ)⁻¹) • (t • OMA.S_arxiv_2508_08459.generator p n) ^ m)) =
      (fun m : ℕ => if m = 0 then (1 : ℝ) else 0) := by
    funext m
    simp only [rowSum, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.smul_apply, smul_eq_mul,
      ← Finset.mul_sum, smul_generator_pow_row_sum]
    split_ifs with hm
    · subst hm; simp
    · simp
  rw [hterm] at hmap
  exact hmap.unique (hasSum_ite_eq 0 (1 : ℝ))

private lemma cylinderProbability_zero (p : Bool → Bool → ℝ)
    (pattern : OMA.S_arxiv_2508_08459.Config 0) (initial : ℕ → Bool) (t : ℝ) (n : ℕ) :
    OMA.S_arxiv_2508_08459.cylinderProbability p pattern initial t n = 1 := by
  unfold OMA.S_arxiv_2508_08459.cylinderProbability
  have hcond : ∀ y : OMA.S_arxiv_2508_08459.Config n,
      ∀ i : Fin 0, ∃ j : Fin n, j.val = i.val ∧ y j = pattern i :=
    fun _ i => Fin.elim0 i
  simp only [hcond]
  exact exp_smul_generator_row_sum p n t (fun i => initial i.val)

def H1 : Prop :=
  ∀ p : Bool → Bool → ℝ,
    (∀ a b, 0 ≤ p a b ∧ p a b ≤ 1) →
    (∀ b, 0 < p false b ∧ p true b < 1) →
    p false false = p false true →
    p true false = p true true →
    ∀ (k : ℕ) (pattern : OMA.S_arxiv_2508_08459.Config k), 1 ≤ k →
      ∀ initial : ℕ → Bool, ∃ probability : ℝ → ℝ,
        (∀ t : ℝ, 0 ≤ t →
          Tendsto (OMA.S_arxiv_2508_08459.cylinderProbability p pattern initial t)
            atTop (𝓝 (probability t))) ∧
        Tendsto probability atTop
          (𝓝 (∏ i : Fin k,
            if pattern i then
              p false false / (p false false + (1 - p true false))
            else
              (1 - p true false) / (p false false + (1 - p true false))))

def H2 : Prop :=
  ∀ p : Bool → Bool → ℝ,
    (∀ a b, 0 ≤ p a b ∧ p a b ≤ 1) →
    (∀ b, 0 < p false b ∧ p true b < 1) →
    (p false false ≠ p false true ∨ p true false ≠ p true true) →
    ∀ (k : ℕ) (pattern : OMA.S_arxiv_2508_08459.Config k), 1 ≤ k →
      ∃ limit : ℝ,
        ∀ initial : ℕ → Bool, ∃ probability : ℝ → ℝ,
          (∀ t : ℝ, 0 ≤ t →
            Tendsto (OMA.S_arxiv_2508_08459.cylinderProbability p pattern initial t)
              atTop (𝓝 (probability t))) ∧
          Tendsto probability atTop (𝓝 limit)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2508_08459.main := by
  intro h1 h2 p hp hpos k pattern
  cases k with
  | zero =>
    refine ⟨1, fun initial => ⟨fun _ => 1, ?_, tendsto_const_nhds⟩⟩
    intro t _
    have heq : OMA.S_arxiv_2508_08459.cylinderProbability p pattern initial t = fun _ => 1 := by
      funext n
      exact cylinderProbability_zero p pattern initial t n
    rw [heq]
    exact tendsto_const_nhds
  | succ m =>
    have hk : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    by_cases hni : p false false = p false true ∧ p true false = p true true
    · exact ⟨_, h1 p hp hpos hni.1 hni.2 (m + 1) pattern hk⟩
    · exact h2 p hp hpos (not_and_or.mp hni) (m + 1) pattern hk

end OMA.R_arxiv_2508_08459_R1
