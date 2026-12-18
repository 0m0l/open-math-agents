import OMAStatements.S_arxiv_1809_00023
import Mathlib

open OMA.S_arxiv_1809_00023

private lemma genFG {A : Type*} [Group A] (x : A) : (Subgroup.closure ({x} : Set A)).FG := by
  classical
  exact ⟨{x}, by simp⟩

private lemma genMem {A : Type*} [Group A] (x : A) : x ∈ Subgroup.closure ({x} : Set A) := Subgroup.subset_closure (Set.mem_singleton x)

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_00023.main := by
  intro G inst f
  constructor
  · refine ⟨Subtype.val_injective, ?_⟩
    intro t
    let S := fun i => Subgroup.closure ({t.val i} : Set (G i))
    have hm : ∀ i, S (i+1) ≤ (S i).comap (f i) := by
      intro i
      apply (Subgroup.closure_le _).2
      intro z hz
      obtain rfl := Set.mem_singleton_iff.mp hz
      change f i (t.val (i+1)) ∈ S i
      rw [t.property i]
      exact genMem _
    exact ⟨⟨t, ⟨⟨S, fun i => genFG _, fun i => by
      intro z hz
      exact (hm i) hz⟩, fun i => genMem _⟩⟩, rfl⟩
  · intro H J a b ha hb h
    obtain ⟨x,hx⟩ := h
    let S := fun i => (H.sub i ⊔ J.sub i) ⊔ Subgroup.closure ({x i} : Set (G i))
    have hH (i) : H.sub i ≤ S i := le_trans le_sup_left le_sup_left
    have hJ (i) : J.sub i ≤ S i := le_trans le_sup_right le_sup_left
    have hX (i) : x i ∈ S i := (le_sup_right : Subgroup.closure ({x i} : Set (G i)) ≤ S i) (genMem _)
    have hm (i) : S (i+1) ≤ (S i).comap (f i) := by
      change (H.sub (i+1) ⊔ J.sub (i+1)) ⊔ _ ≤ _
      apply sup_le
      · apply sup_le
        · intro z hz
          exact hH i (H.map_mem i hz)
        · intro z hz
          exact hJ i (J.map_mem i hz)
      · apply (Subgroup.closure_le _).2
        intro z hz
        obtain rfl := Set.mem_singleton_iff.mp hz
        change f i (x (i+1)) ∈ S i
        have eq : f i (x (i+1)) = (b i)⁻¹ * (x i * a i) := by
          conv_rhs => rw [hx i]
          group
        rw [eq]
        exact (S i).mul_mem ((S i).inv_mem (hJ i (hb i))) ((S i).mul_mem (hX i) (hH i (ha i)))
    exact ⟨⟨S, fun i => ((H.fg i).sup (J.fg i)).sup (genFG _), fun i => by
      intro z hz
      exact (hm i) hz⟩, hH, hJ, x, hX, hx⟩
