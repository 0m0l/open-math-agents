import OMAStatements.S_mo_253831

open OMA.S_mo_253831

open scoped Matrix BigOperators

namespace OMA.P_mo_253831

theorem part1 (V : Type) [Fintype V] (G : SimpleGraph (Bool ⊕ V)) [DecidableRel G.Adj]
    (h : ∀ i, G.Adj (.inl false) i ↔ i = .inl true) (x : Bool ⊕ V → ℚ) :
    G.adjMatrix ℚ *ᵥ x = 0 ↔
      x (.inl true) = 0 ∧
      x (.inl false) = -(∑ j, G.adjMatrix ℚ (.inl true) (.inr j) * x (.inr j)) ∧
      ∀ i : V, ∑ j, G.adjMatrix ℚ (.inr i) (.inr j) * x (.inr j) = 0 := by
  have hA' : ∀ u, G.Adj u (Sum.inl false) ↔ u = Sum.inl true := by
    intro u; rw [G.adj_comm]; exact h u
  have row : ∀ v, (G.adjMatrix ℚ *ᵥ x) v = G.adjMatrix ℚ v (.inl true) * x (.inl true)
      + G.adjMatrix ℚ v (.inl false) * x (.inl false)
      + ∑ j, G.adjMatrix ℚ v (.inr j) * x (.inr j) := by
    intro v
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_bool]
  have r0 : (G.adjMatrix ℚ *ᵥ x) (.inl false) = x (.inl true) := by
    rw [row]; simp [SimpleGraph.adjMatrix_apply, h, hA']
  have r1 : (G.adjMatrix ℚ *ᵥ x) (.inl true) = x (.inl false)
      + ∑ j, G.adjMatrix ℚ (.inl true) (.inr j) * x (.inr j) := by
    rw [row]; simp [SimpleGraph.adjMatrix_apply, hA']
  have r2 : ∀ i, (G.adjMatrix ℚ *ᵥ x) (.inr i) = G.adjMatrix ℚ (.inr i) (.inl true) * x (.inl true)
      + ∑ j, G.adjMatrix ℚ (.inr i) (.inr j) * x (.inr j) := by
    intro i; rw [row]; simp [hA']
  constructor
  · intro hx
    have h0 := congrFun hx (.inl false)
    have h1 := congrFun hx (.inl true)
    rw [r0, Pi.zero_apply] at h0
    rw [r1, Pi.zero_apply] at h1
    refine ⟨h0, by linarith, fun i => ?_⟩
    have h2 := congrFun hx (.inr i)
    rw [r2, h0, Pi.zero_apply] at h2
    simpa using h2
  · rintro ⟨h0, h1, h2⟩
    funext v
    rcases v with b | i
    · cases b
      · rw [r0, h0]; rfl
      · rw [r1, h1]; simp
    · rw [r2, h0, h2]; simp

end OMA.P_mo_253831

theorem OMA.solution : type_of% @OMA.S_mo_253831.main := by
  refine ⟨fun V _ G _ h x => OMA.P_mo_253831.part1 V G h x, fun n => ?_⟩
  intro G
  refine ⟨SimpleGraph.isTree_starGraph _, ?_⟩
  have hG : ∀ i, G.Adj (.inl false) i ↔ i = .inl true := by
    intro i; simp only [G, SimpleGraph.starGraph_adj]
    constructor
    · rintro ⟨-, h | h⟩
      · simp at h
      · exact h
    · rintro rfl; exact ⟨by simp, Or.inr rfl⟩
  have key : ∀ x : Bool ⊕ Fin n → ℚ, G.adjMatrix ℚ *ᵥ x = 0 ↔
      x (.inl true) = 0 ∧ x (.inl false) = -(∑ j, x (.inr j)) := by
    intro x
    rw [OMA.P_mo_253831.part1 (Fin n) G hG x]
    simp [G, SimpleGraph.starGraph_adj]
  let f : (Fin n → ℚ) →ₗ[ℚ] (Bool ⊕ Fin n → ℚ) :=
    { toFun := fun y => Sum.elim (fun b => if b then 0 else -(∑ j, y j)) y
      map_add' := by
        intro y z; funext s; rcases s with b | j
        · cases b <;> simp [Finset.sum_add_distrib]; ring
        · simp
      map_smul' := by
        intro c y; funext s; rcases s with b | j
        · cases b <;> simp [Finset.mul_sum]
        · simp }
  have hf : Function.Injective f := by
    intro y z hyz
    funext j
    have := congrFun hyz (.inr j)
    simpa [f] using this
  have hker : (G.adjMatrix ℚ).mulVecLin.ker = LinearMap.range f := by
    ext x
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, key, LinearMap.mem_range]
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨fun j => x (.inr j), ?_⟩
      funext s; rcases s with b | j
      · cases b
        · simp [f, h1]
        · simp [f, h0]
      · simp [f]
    · rintro ⟨y, rfl⟩
      simp [f]
  rw [hker, LinearMap.finrank_range_of_inj hf, Module.finrank_fin_fun]
