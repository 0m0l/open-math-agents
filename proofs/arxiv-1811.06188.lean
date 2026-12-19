import OMAStatements.S_arxiv_1811_06188
import Mathlib

open OMA.S_arxiv_1811_06188

theorem a181106188_list {G H : Type*} [Group G] [Group H] (f : G →* H) (l : List G)
    (h : ∀ x ∈ l, f x = 1) : f l.prod = 1 := by
  rw [map_list_prod]
  apply List.prod_eq_one
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  exact h x hx

theorem a181106188_wind {n : ℕ} (τ : MulAut (AffineBraid n)) (i : Fin (n + 2)) :
    SemidirectProduct.rightHom (strandWinding τ i) = Multiplicative.ofAdd 1 := by
  unfold strandWinding
  simp only [map_mul]
  rw [a181106188_list, a181106188_list]
  · simp [seam, SemidirectProduct.rightHom_inr]
  · intro x hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
    simp [crossing, SemidirectProduct.rightHom_inl]
  · intro x hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
    simp [crossing, SemidirectProduct.rightHom_inl]

theorem OMA.solution : type_of% @OMA.S_arxiv_1811_06188.main := by
  intro n τ weight
  rw [SemidirectProduct.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
  unfold translation
  rw [map_list_prod, List.map_ofFn]
  have : (SemidirectProduct.rightHom ∘ fun i => strandWinding τ i ^ weight i) =
      fun i => Multiplicative.ofAdd (weight i) := by
    funext i
    simp only [Function.comp_apply, map_zpow, a181106188_wind, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  rw [this, List.prod_ofFn, ← ofAdd_sum, ofAdd_eq_one]
