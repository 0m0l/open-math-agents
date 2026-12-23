import OMAStatements.S_mo_485994
import Mathlib
open OMA.S_mo_485994
theorem OMA.solution : type_of% @OMA.S_mo_485994.main := by
  intro A B _ _ _ _ H J p q hq f g hg hgr k V W
  have L (P : ℕ → Prop) : Algebra.adjoin ℚ {x | ∃ i, P i ∧ x ∈ H i} ≤
      (Algebra.adjoin ℚ {x | ∃ i, P i ∧ x ∈ J i}).comap f :=
    Algebra.adjoin_le fun x ⟨i, hi, hx⟩ => Algebra.subset_adjoin ⟨i, hi, hg i ⟨x,hx⟩ ▸ (g i ⟨x,hx⟩).2⟩
  let t := W.proj.comp ((g k).comp V.gen.subtype)
  have comm (x : H k) : t (V.proj x) = W.proj (g k x) := by
    have h : V.proj ((V.proj x : H k) - x) = 0 := by rw [map_sub, V.fixGen, sub_self]
    have := (W.kerLower _).2 (by rw [hg]; exact L (· < k) ((V.kerLower _).1 h))
    simpa [sub_eq_zero, t] using this
  refine ⟨t, comm, fun surj => ?_⟩
  have gs i : Function.Surjective (g i) := fun y =>
    let ⟨x, hx⟩ := surj y; ⟨p i x, (hgr i x).trans (hx ▸ hq i y)⟩
  refine ⟨le_antisymm (Subalgebra.map_le.2 (L (· ≤ k))) (Algebra.adjoin_le ?_), fun y => ?_⟩
  · rintro y ⟨i,hi,hy⟩
    obtain ⟨x,hx⟩ := gs i ⟨y,hy⟩
    exact Subalgebra.mem_map.2 ⟨x, Algebra.subset_adjoin ⟨i,hi,x.2⟩, (hg i x).symm.trans (congrArg Subtype.val hx)⟩
  · obtain ⟨x,hx⟩ := gs k y
    exact ⟨V.proj x, (comm x).trans (hx ▸ W.fixGen y)⟩
