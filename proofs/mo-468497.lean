import OMAStatements.S_mo_468497
import Mathlib
namespace WhitneyProof
open OMA.S_mo_468497
open Path.Homotopic
@[simp] lemma amb_trans {M : Type*} [TopologicalSpace M] {S : Set M}
    {x y z : M} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (a : Path (⟨x,hx⟩ : S) ⟨y,hy⟩) (b : Path (⟨y,hy⟩ : S) ⟨z,hz⟩) :
    ambient hx hz (a.trans b) = (ambient hx hy a).trans (ambient hy hz b) := by
  simp [ambient, Path.map_trans]
@[simp] lemma amb_symm {M : Type*} [TopologicalSpace M] {S : Set M}
    {x y : M} (hx : x ∈ S) (hy : y ∈ S)
    (a : Path (⟨x,hx⟩ : S) ⟨y,hy⟩) :
    ambient hy hx a.symm = (ambient hx hy a).symm := by
  rfl
end WhitneyProof
open OMA.S_mo_468497 WhitneyProof Path.Homotopic
 theorem OMA.solution : type_of% @OMA.S_mo_468497.main := by
  intro M _ P Q x y hx hy hx' hy' a b
  constructor
  · rintro ⟨c,d,h⟩
    refine ⟨a.trans c.symm, d.symm.trans b, ?_⟩
    have hd : ambient hy' hx' d = (ambient hx hy c).symm := by
      have hh := congrArg (fun t => (ambient hx hy c).symm.trans t) h
      simpa [← Quotient.trans_assoc] using hh
    simp only [amb_trans, amb_symm]
    rw [hd]
    rw [Quotient.trans_assoc, ← Quotient.trans_assoc (ambient hx hy c).symm]
    simp
  · rintro ⟨p,q,h⟩
    refine ⟨p.symm.trans a, b.trans q.symm, ?_⟩
    simp only [amb_trans, amb_symm]
    rw [Quotient.trans_assoc, ← Quotient.trans_assoc (ambient hx hy a), h]
    simp [← Quotient.trans_assoc]
