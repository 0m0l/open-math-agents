import OMAStatements.S_arxiv_2108_13566
import Mathlib

open OMA.S_arxiv_2108_13566 CliffordAlgebra

lemma OMA.S2108.coarsen_apply (n : ℕ) (x : CutChains n) :
    coarsen n x = contractRight (Q := (0 : QuadraticForm ℤ (Cuts n))) x (cutWeight n) := rfl

lemma OMA.S2108.deg (n : ℕ) : ∀ k : ℕ, ∀ x ∈ chainDegree n (k + 1),
    coarsen n x ∈ chainDegree n k := by
  intro k
  induction k with
  | zero =>
    intro x hx
    simp only [chainDegree, ExteriorAlgebra.exteriorPower, zero_add, Submodule.pow_one] at hx ⊢
    obtain ⟨v, rfl⟩ := hx
    rw [OMA.S2108.coarsen_apply, ExteriorAlgebra.ι]
    erw [contractRight_ι]
    rw [Submodule.pow_zero]
    exact Submodule.algebraMap_mem _
  | succ k ih =>
    intro x hx
    simp only [chainDegree, ExteriorAlgebra.exteriorPower] at hx ih ⊢
    rw [Submodule.pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro m hm v hv
      obtain ⟨v, rfl⟩ := hv
      rw [OMA.S2108.coarsen_apply, ExteriorAlgebra.ι]
      erw [contractRight_mul_ι]
      refine Submodule.sub_mem _ (Submodule.smul_mem _ _ hm) ?_
      rw [Submodule.pow_succ]
      exact Submodule.mul_mem_mul (ih m hm) (LinearMap.mem_range_self _ v)
    · intro x y hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_13566.main := by
  intro n hn
  refine ⟨fun x => ?_, OMA.S2108.deg n, fun k x hx hx0 => ?_⟩
  · rw [OMA.S2108.coarsen_apply, OMA.S2108.coarsen_apply]
    exact contractRight_contractRight (d := cutWeight n) x
  · set v0 : Cuts n := Pi.single ⟨0, hn⟩ 1 with hv0
    have hw : cutWeight n v0 = 1 := by
      simp [cutWeight, hv0, Pi.single_apply]
    refine ⟨x * ExteriorAlgebra.ι ℤ v0, ?_, ?_⟩
    · simp only [chainDegree, ExteriorAlgebra.exteriorPower] at hx ⊢
      rw [Submodule.pow_succ]
      exact Submodule.mul_mem_mul hx (LinearMap.mem_range_self _ v0)
    · rw [OMA.S2108.coarsen_apply, ExteriorAlgebra.ι]
      erw [contractRight_mul_ι]
      rw [← OMA.S2108.coarsen_apply, hx0, zero_mul, sub_zero, hw, one_smul]
