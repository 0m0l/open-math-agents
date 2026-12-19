import OMAStatements.S_mo_54637

open OMA.S_mo_54637
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_54637.main := by
  classical
  intro V _ G _ p hp hp' I f g h
  have aux : ∀ (A : Type) [Fintype A] (draw : Finset A → Graph),
      (∀ s, Finite (draw s).1) → conditioning p draw I f g := by
    intro A _ draw hf
    let w := acceptedMass p draw
    let Z := ∑ s, w s
    have hw : ∀ s, 0 ≤ w s := by
      intro s
      unfold w acceptedMass
      split
      · unfold mass
        positivity
      · exact le_rfl
    change (Z = 0 → ∀ s, (draw s).2.Connected → mass p s = 0) ∧
      (0 < Z → (∑ s, w s / Z) = 1 ∧
        (∀ s, 0 < w s / Z → (draw s).2.Connected) ∧
        (∑ s, w s / Z * f (vertices (draw s))) +
        (∑ s, w s / Z * g (edges (draw s))) ≤
        ∑ s, w s / Z * I.val (draw s))
    constructor
    · intro hz s hs
      have hb : w s ≤ Z := Finset.single_le_sum (fun i _ => hw i) (Finset.mem_univ s)
      have he : w s = 0 := le_antisymm (hz ▸ hb) (hw s)
      simpa [w, acceptedMass, hs] using he
    · intro hz
      refine ⟨?_, ?_, ?_⟩
      · rw [← Finset.sum_div]
        exact div_self (ne_of_gt hz)
      · intro s hs
        by_contra hn
        simpa [w, acceptedMass, hn] using hs
      · rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro s _
        rw [← mul_add]
        by_cases hs : (draw s).2.Connected
        · exact mul_le_mul_of_nonneg_left (h (draw s) (hf s) hs)
            (div_nonneg (hw s) hz.le)
        · simp [w, acceptedMass, hs]
  constructor
  · apply aux V
    intro s
    infer_instance
  · apply aux G.edgeSet
    intro s
    infer_instance
