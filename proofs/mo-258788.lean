import OMAStatements.S_mo_258788
import Mathlib

open OMA.S_mo_258788 in
theorem OMA.solution : type_of% @OMA.S_mo_258788.main := by
  intro g hg
  obtain ⟨cg, hcg⟩ := Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 hg)
  refine ⟨fun e => Encodable.encode (Nat.Partrec.Code.comp cg
      (Nat.Partrec.Code.comp (Nat.Partrec.Code.rfind' (Denumerable.ofNat Nat.Partrec.Code e))
        (Nat.Partrec.Code.pair Nat.Partrec.Code.id Nat.Partrec.Code.zero))), ?_, ?_⟩
  · exact (Primrec.encode.comp (Nat.Partrec.Code.primrec₂_comp.comp (Primrec.const cg)
      (Nat.Partrec.Code.primrec₂_comp.comp
        (Nat.Partrec.Code.primrec_rfind'.comp (Primrec.ofNat Nat.Partrec.Code))
        (Primrec.const (Nat.Partrec.Code.pair Nat.Partrec.Code.id Nat.Partrec.Code.zero))))).to_comp
  · intro e
    funext x
    simp [Nat.Partrec.Code.eval, Phi, hcg, Seq.seq, Part.bind_some_eq_map, Part.map_map]
    have h0 : (pure 0 : ℕ →. ℕ) x = Part.some 0 := rfl
    have hg' : (↑g : ℕ →. ℕ) = fun a => Part.some (g a) := rfl
    rw [h0, Part.bind_some, hg']
    simp [Part.bind_some_eq_map, Part.map_map]
    rfl
