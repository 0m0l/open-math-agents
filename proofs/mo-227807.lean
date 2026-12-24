import OMAStatements.S_mo_227807
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

theorem OMA.solution : type_of% @OMA.S_mo_227807.main := by
  intro R M _ _ _ A hA
  constructor
  · intro hmax x
    refine ⟨fun hx => ?_, fun hx a ha => hA a ha x hx⟩
    let s : Set M := insert x (A : Set M)
    have hs : ∀ a ∈ s, ∀ b ∈ s, a * b = b * a := by
      intro a ha b hb
      rcases Set.mem_insert_iff.mp ha with rfl | ha' <;>
        rcases Set.mem_insert_iff.mp hb with rfl | hb
      · rfl
      · exact (hx b hb).symm
      · exact hx a ha'
      · exact hA a ha' b hb
    have hc := Algebra.isMulCommutative_adjoin R hs
    have he : Algebra.adjoin R s = A := by
      apply hmax
      · intro a ha b hb
        exact congrArg Subtype.val (isMulCommutative_iff.mp hc ⟨a, ha⟩ ⟨b, hb⟩)
      · intro a ha
        exact Algebra.subset_adjoin (Set.mem_insert_of_mem x ha)
    have hm : x ∈ Algebra.adjoin R s := Algebra.subset_adjoin (Set.mem_insert x _)
    exact he ▸ hm
  · intro h B hB hAB
    apply le_antisymm _ hAB
    intro x hx
    exact (h x).mp fun a ha => hB a (hAB ha) x hx
