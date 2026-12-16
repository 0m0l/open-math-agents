import OMAStatements.S_mo_356405
import Mathlib
open CategoryTheory OMA.S_mo_356405
theorem OMA.solution : type_of% @OMA.S_mo_356405.main := by
  intro n F E G h0 hE hG hF
  refine Nat.decreasingInduction (motive := fun p _ => ProTrivial (F p)) (fun p hp ih s => ?_) (fun s => ⟨s, le_rfl, by ext; apply h0⟩) n.zero_le
  obtain ⟨S, ι, q, hi, hq⟩ := hG p hp
  obtain ⟨j, k, hj, hk⟩ := hF p hp
  obtain ⟨t, hst, ht⟩ := ih s
  obtain ⟨u, htu, hu⟩ := hE p hp t
  refine ⟨u, hst.trans htu, ?_⟩
  ext x
  obtain ⟨z, hz⟩ := hq _ (k.app _ x)
  obtain ⟨y, hy⟩ := (hk _ ((F p).map (homOfLE htu).op x)).1 (by
    rw [NatTrans.naturality_apply, ← hz, ← NatTrans.naturality_apply, show S.map (homOfLE htu).op z = 0 from hi _ (by rw [map_zero, NatTrans.naturality_apply, hu]; rfl)]; simp)
  rw [show (homOfLE (hst.trans htu)).op = (homOfLE htu).op ≫ (homOfLE hst).op from rfl, Functor.map_comp, ConcreteCategory.comp_apply, ← hy, ← NatTrans.naturality_apply, ht]
  simp
