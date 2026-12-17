import OMAStatements.S_mo_304405
import Mathlib
open OMA.S_mo_304405 CategoryTheory
theorem OMA.solution : type_of% @OMA.S_mo_304405.main := fun X Y _ _ => by
  let C : Groupoid (Emb X Y) := {
    Hom e f := {h : Y ≃ₜ Y // Endpoint h ∧ ∀ x, h (e.1 x) = f.1 x}
    id e := ⟨.refl Y, ⟨fun _ => .refl Y, continuous_snd, continuous_snd, rfl, rfl⟩, fun _ => rfl⟩
    comp a b := ⟨a.1.trans b.1, by
      obtain ⟨_, ⟨G,c,d,i,j⟩, p⟩ := a
      obtain ⟨_, ⟨H,k,l,m,n⟩, q⟩ := b
      exact ⟨⟨fun t => (G t).trans (H t), k.comp (continuous_fst.prodMk c), d.comp (continuous_fst.prodMk l), by simp [i, m]; rfl, by simp [j, n]⟩, by simp [p, q]⟩⟩
    inv a := ⟨a.1.symm, by
      obtain ⟨_, ⟨G,c,d,i,j⟩, p⟩ := a
      exact ⟨⟨fun t => (G t).symm, d, c, by simp [i], by simp [j]⟩, by simp [← p]⟩⟩
    inv_comp a := Subtype.ext (by ext; simp)
    comp_inv a := Subtype.ext (by ext; simp) }
  exact ⟨C, fun e f => ⟨fun ⟨i⟩ => ⟨_, i.hom.2⟩, fun ⟨h, p⟩ => ⟨asIso (⟨h, p⟩ : e ⟶ f)⟩⟩⟩
