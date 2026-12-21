import OMAStatements.S_mo_426091
/-! Every `FieldOrder` (via cotransitivity) has meets/joins given by an `if` on `lt`, so part 1's
claim that the extension lacks lattice operations fails already for `ℚ`. -/

namespace OMA.P_mo_426091

open OMA.S_mo_426091

theorem latticeOps_nonempty {K : Type} [CommRing K] (r : FieldOrder K) :
    Nonempty (LatticeOps r) := by
  classical
  refine ⟨{ meet := fun a b => if r.lt a b then a else b,
            join := fun a b => if r.lt a b then b else a,
            isMeet := ?_, isJoin := ?_ }⟩
  · intro a b z
    simp only [FieldOrder.le]
    split_ifs with h
    · constructor
      · intro hz
        exact ⟨hz, fun hb => hz (r.trans h hb)⟩
      · exact fun h' => h'.1
    · constructor
      · intro hz
        refine ⟨fun ha => ?_, hz⟩
        rcases r.cotrans ha b with h1 | h1
        · exact h h1
        · exact hz h1
      · exact fun h' => h'.2
  · intro a b z
    simp only [FieldOrder.le]
    split_ifs with h
    · constructor
      · intro hz
        exact ⟨fun ha => hz (r.trans ha h), hz⟩
      · exact fun h' => h'.2
    · constructor
      · intro hz
        refine ⟨hz, fun hb => ?_⟩
        rcases r.cotrans hb a with h1 | h1
        · exact hz h1
        · exact h h1
      · exact fun h' => h'.1

noncomputable def qOrder : FieldOrder ℚ where
  lt := (· < ·)
  irrefl := lt_irrefl
  trans := lt_trans
  cotrans := fun {a b} h x => (lt_or_ge a x).imp id (fun hx => lt_of_le_of_lt hx h)
  tight := fun {a b} h1 h2 => le_antisymm (not_lt.1 h2) (not_lt.1 h1)
  zero_lt_one := zero_lt_one
  add_pos := add_pos
  mul_pos := mul_pos
  inverse := fun a h => ⟨a⁻¹, mul_inv_cancel₀ (by rcases h with h | h; exact h.ne; exact h.ne')⟩

end OMA.P_mo_426091

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_426091.main) := by
  intro h
  obtain ⟨s, -, -, hs⟩ := h.1 ℚ OMA.P_mo_426091.qOrder
    (OMA.P_mo_426091.latticeOps_nonempty _)
  exact hs (OMA.P_mo_426091.latticeOps_nonempty s)
