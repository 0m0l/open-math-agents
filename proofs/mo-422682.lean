import OMAStatements.S_mo_422682
import Mathlib
open CategoryTheory

abbrev OMA.G2 := Multiplicative (ZMod 2)

theorem OMA.key (x : OMA.G2) (h : x = Multiplicative.ofAdd (1 : ZMod 2) • x) : False := by
  have h' : Multiplicative.ofAdd (1 : ZMod 2) * x = 1 * x := by rw [one_mul]; exact h.symm
  exact absurd (mul_right_cancel h') (by decide)

theorem OMA.noHom (φ : Action.ofMulAction OMA.G2 PUnit ⟶ Action.ofMulAction OMA.G2 OMA.G2) : False := by
  have h1 := φ.comm (Multiplicative.ofAdd (1 : ZMod 2))
  have h2 := congrArg (fun f => f PUnit.unit) h1
  exact OMA.key (φ.hom PUnit.unit) h2

def OMA.shift : Action.ofMulAction OMA.G2 OMA.G2 ⟶ Action.ofMulAction OMA.G2 OMA.G2 :=
  ⟨TypeCat.ofHom (fun (x : OMA.G2) => (x * Multiplicative.ofAdd (1 : ZMod 2) : OMA.G2)), by
    intro g; ext x
    exact smul_mul_assoc g (show OMA.G2 from x) (Multiplicative.ofAdd (1 : ZMod 2))⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_422682.main) := by
  intro h
  obtain ⟨e⟩ := h OMA.G2
  have hP : Nonempty (e.functor.obj (Action.ofMulAction OMA.G2 PUnit)) := by
    let c : e.inverse.obj PUnit ⟶ Action.ofMulAction OMA.G2 PUnit :=
      ⟨TypeCat.ofHom (fun _ => PUnit.unit), by intro g; rfl⟩
    exact ⟨(e.symm.toAdjunction.homEquiv _ _ c) PUnit.unit⟩
  have hQ : IsEmpty (e.functor.obj (Action.ofMulAction OMA.G2 OMA.G2)) := by
    constructor
    intro y
    obtain ⟨p⟩ := hP
    exact OMA.noHom (e.functor.preimage (TypeCat.ofHom (fun _ => y)))
  have h5 : OMA.shift = 𝟙 _ := e.functor.map_injective (by ext x; exact (hQ.false x).elim)
  have h3 := congrArg (fun φ => φ.hom (1 : OMA.G2)) h5
  change (1 : OMA.G2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 at h3
  exact absurd h3 (by decide)
