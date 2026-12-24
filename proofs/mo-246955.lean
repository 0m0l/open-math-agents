import OMAStatements.S_mo_246955
import Mathlib

/-!
Multiply by the reverse order on natural numbers. Regularity makes each vertical section either empty or full, while the second coordinate supplies a descending chain.
-/

open OMA.S_mo_246955 in
theorem OMA.solution : type_of% @OMA.S_mo_246955.main := by
  intro P _ hP
  let Q := P × ℕᵒᵈ
  have vert (V : RegularOpens Q) (p : P) (i j : ℕᵒᵈ) (h : (p,i) ∈ V.val) :
      (p,j) ∈ V.val := by
    apply V.property.2
    rintro ⟨q,k⟩ hq
    exact ⟨(q,k ⊓ i), ⟨le_rfl, inf_le_left⟩, V.property.1 _ h _ ⟨hq.1, inf_le_right⟩⟩
  let up : RegularOpens P → RegularOpens Q := fun U =>
    ⟨{x | x.1 ∈ U.val}, by
      constructor
      · exact fun _ hx _ hy => U.property.1 _ hx _ hy.1
      rintro ⟨p,i⟩ h
      apply U.property.2
      intro q hq
      obtain ⟨r, hr, hmem⟩ := h (q,i) ⟨hq, le_rfl⟩
      exact ⟨r.1, hr.1, hmem⟩⟩
  let down : RegularOpens Q → RegularOpens P := fun V =>
    ⟨{p | (p,0) ∈ V.val}, by
      constructor
      · exact fun _ hx q hq => V.property.1 _ hx (q,0) ⟨hq,le_rfl⟩
      intro p h
      apply V.property.2
      rintro ⟨q,i⟩ hq
      obtain ⟨r,hr,hm⟩ := h q hq.1
      exact ⟨(r,i), ⟨hr,le_rfl⟩, vert V r 0 i hm⟩⟩
  refine ⟨Q, inferInstance, ⟨{
    toFun := up
    invFun := down
    left_inv := fun _ => rfl
    right_inv := ?_
    map_rel_iff' := ?_ }⟩, ?_⟩
  · intro V
    apply Subtype.ext
    ext ⟨p,i⟩
    exact ⟨vert V p 0 i, vert V p i 0⟩
  · intro U V
    change (up U).val ⊆ (up V).val ↔ U.val ⊆ V.val
    constructor
    · intro h p hp
      exact h (show (p,0) ∈ (up U).val from hp)
    intro h x hx
    exact h (show x.1 ∈ U.val from hx)
  intro hc
  obtain ⟨p⟩ := hP
  obtain ⟨q,hq⟩ := hc (fun n => (p,OrderDual.toDual n))
    (fun n => ⟨le_rfl, Nat.le_succ n⟩)
  exact (Nat.not_succ_le_self (OrderDual.ofDual q.2)) (hq (OrderDual.ofDual q.2 + 1)).2
