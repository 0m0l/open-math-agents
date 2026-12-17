import OMAStatements.S_mo_468497

open OMA.S_mo_468497
open Path.Homotopic.Quotient

lemma mo468497_ambient_trans {M : Type*} [TopologicalSpace M] {S : Set M}
    {x y z : M} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (a : Path (⟨x, hx⟩ : S) ⟨y, hy⟩) (b : Path (⟨y, hy⟩ : S) ⟨z, hz⟩) :
    ambient hx hz (a.trans b) = (ambient hx hy a).trans (ambient hy hz b) := by
  simp [ambient, Path.map_trans, mk_trans]

lemma mo468497_ambient_symm {M : Type*} [TopologicalSpace M] {S : Set M}
    {x y : M} (hx : x ∈ S) (hy : y ∈ S)
    (a : Path (⟨x, hx⟩ : S) ⟨y, hy⟩) :
    ambient hy hx a.symm = (ambient hx hy a).symm := by
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_468497.main := by
  intro M _ P Q x y hx hy hx' hy' a b
  constructor
  · rintro ⟨c, d, h⟩
    have hd : (ambient hy' hx' d).symm = ambient hx hy c := by
      symm
      calc
        ambient hx hy c = (ambient hx hy c).trans
            ((ambient hy' hx' d).trans (ambient hy' hx' d).symm) := by
              rw [trans_symm, trans_refl]
        _ = ((ambient hx hy c).trans (ambient hy' hx' d)).trans
              (ambient hy' hx' d).symm := by rw [trans_assoc]
        _ = (ambient hy' hx' d).symm := by rw [h, refl_trans]
    refine ⟨a.trans c.symm, d.symm.trans b, ?_⟩
    simp only [mo468497_ambient_trans, mo468497_ambient_symm, hd]
    rw [trans_assoc, ← trans_assoc (ambient hx hy c).symm (ambient hx hy c),
      symm_trans, refl_trans]
  · rintro ⟨p, q, h⟩
    refine ⟨p.symm.trans a, b.trans q.symm, ?_⟩
    simp only [mo468497_ambient_trans, mo468497_ambient_symm]
    calc
      _ = (ambient hx hx p).symm.trans
            (((ambient hx hy a).trans (ambient hy' hx' b)).trans
              (ambient hx' hx' q).symm) := by simp only [trans_assoc]
      _ = _ := by
        rw [h, trans_assoc, trans_symm, trans_refl, symm_trans]
