import OMAStatements.S_mo_253831
import Mathlib

open scoped Matrix in
theorem part1_253831 (V : Type) [Fintype V] (G : SimpleGraph (Bool ⊕ V)) [DecidableRel G.Adj]
    (hG : ∀ i, G.Adj (.inl false) i ↔ i = .inl true) (x : Bool ⊕ V → ℚ) :
    G.adjMatrix ℚ *ᵥ x = 0 ↔
      x (.inl true) = 0 ∧
      x (.inl false) = -(∑ j, G.adjMatrix ℚ (.inl true) (.inr j) * x (.inr j)) ∧
      ∀ i : V, ∑ j, G.adjMatrix ℚ (.inr i) (.inr j) * x (.inr j) = 0 := by
  classical
  have hF : ∀ u, G.adjMatrix ℚ (.inl false) u = if u = .inl true then 1 else 0 := by
    intro u
    rw [SimpleGraph.adjMatrix_apply]
    by_cases hu : u = .inl true
    · simp [hu, (hG _).mpr rfl]
    · simp [hu, show ¬ G.Adj (.inl false) u from fun h => hu ((hG u).mp h)]
  have hF' : ∀ u, G.adjMatrix ℚ u (.inl false) = if u = .inl true then 1 else 0 := by
    intro u
    rw [← hF u, SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply]
    simp only [G.adj_comm]
  have hrow : ∀ v, (G.adjMatrix ℚ *ᵥ x) v = G.adjMatrix ℚ v (.inl true) * x (.inl true) +
      G.adjMatrix ℚ v (.inl false) * x (.inl false) +
      ∑ j, G.adjMatrix ℚ v (.inr j) * x (.inr j) := by
    intro v
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_bool]
  have htt : G.adjMatrix ℚ (.inl true) (.inl true) = 0 := by simp
  constructor
  · intro h
    have r0 := congrFun h (.inl false)
    rw [hrow] at r0
    simp only [hF, if_pos, if_true, Pi.zero_apply] at r0
    simp at r0
    have r1 := congrFun h (.inl true)
    rw [hrow, htt, hF'] at r1
    simp only [if_true, Pi.zero_apply] at r1
    refine ⟨r0, by linarith, fun i => ?_⟩
    have r2 := congrFun h (.inr i)
    rw [hrow, hF', r0, if_neg Sum.inr_ne_inl] at r2
    simpa only [mul_zero, zero_mul, zero_add, Pi.zero_apply] using r2
  · rintro ⟨h1, h2, h3⟩
    funext v
    rw [hrow, h1]
    rcases v with b | i
    · cases b
      · simp [hF, -SimpleGraph.adjMatrix_apply]
      · simp [hF', h2, htt, -SimpleGraph.adjMatrix_apply]
    · simp [hF', h3 i, -SimpleGraph.adjMatrix_apply]

open scoped Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_253831.main := by
  refine ⟨fun V _ G _ hG x => part1_253831 V G hG x, fun n => ?_⟩
  intro G
  refine ⟨SimpleGraph.isTree_starGraph _, ?_⟩
  have hG : ∀ i, G.Adj (.inl false) i ↔ i = .inl true := by
    intro i
    simp only [G, SimpleGraph.starGraph_adj]
    constructor
    · rintro ⟨-, h | h⟩
      · simp at h
      · exact h
    · rintro rfl; exact ⟨by simp, Or.inr rfl⟩
  have hTj : ∀ j, G.adjMatrix ℚ (.inl true) (.inr j) = 1 := by
    intro j; simp [G, SimpleGraph.adjMatrix_apply, SimpleGraph.starGraph_adj]
  have hij : ∀ i j, G.adjMatrix ℚ (.inr i) (.inr j) = 0 := by
    intro i j; simp [G, SimpleGraph.adjMatrix_apply, SimpleGraph.starGraph_adj]
  have hker : ∀ x : Bool ⊕ Fin n → ℚ, x ∈ LinearMap.ker (G.adjMatrix ℚ).mulVecLin ↔
      x (.inl true) = 0 ∧ x (.inl false) = -(∑ j, x (.inr j)) := by
    intro x
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, part1_253831 (Fin n) G hG x]
    simp only [hTj, hij, one_mul, zero_mul, Finset.sum_const_zero, implies_true, and_true]
  let φ : LinearMap.ker (G.adjMatrix ℚ).mulVecLin →ₗ[ℚ] (Fin n → ℚ) :=
    { toFun := fun x j => (x : Bool ⊕ Fin n → ℚ) (.inr j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective φ := by
    intro x y hxy
    have hx := (hker x).mp x.2
    have hy := (hker y).mp y.2
    have e : ∀ j, (x : Bool ⊕ Fin n → ℚ) (.inr j) = (y : Bool ⊕ Fin n → ℚ) (.inr j) :=
      fun j => congrFun hxy j
    apply Subtype.ext
    funext v
    rcases v with b | j
    · cases b
      · rw [hx.2, hy.2]; simp [e]
      · rw [hx.1, hy.1]
    · exact e j
  have hsurj : Function.Surjective φ := by
    intro y
    let x : Bool ⊕ Fin n → ℚ := Sum.elim (fun b => if b then 0 else -(∑ j, y j)) y
    refine ⟨⟨x, (hker x).mpr ⟨by simp [x], by simp [x]⟩⟩, ?_⟩
    funext j
    rfl
  rw [LinearEquiv.finrank_eq (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩)]
  simp
