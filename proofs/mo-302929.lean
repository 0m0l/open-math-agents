import OMAStatements.S_mo_302929

namespace OMA.S_mo_302929

inductive Face
  | bot
  | vertex (i : Fin 4)
  | edge (i : Fin 4)
  | top
  deriving DecidableEq, Fintype

def Face.below : Face → Face → Prop
  | .bot, _ => True
  | _, .top => True
  | .vertex i, .vertex j => i = j
  | .edge i, .edge j => i = j
  | .vertex i, .edge j => i = j ∨ i = j + 1
  | _, _ => False

instance (x y : Face) : Decidable (Face.below x y) := by
  cases x <;> cases y <;> dsimp [Face.below] <;> infer_instance

private def Face.join (x y : Face) : Face :=
  if x.below y then y else if y.below x then x else
    match x, y with
    | .vertex i, .vertex j =>
      if j = i + 1 then .edge i else if i = j + 1 then .edge j else .top
    | _, _ => .top

private def Face.meet (x y : Face) : Face :=
  if x.below y then x else if y.below x then y else
    match x, y with
    | .edge i, .edge j =>
      if j = i + 1 then .vertex j else if i = j + 1 then .vertex i else .bot
    | _, _ => .bot

instance : Lattice Face where
  le := Face.below
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
  sup := Face.join
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le := by decide
  inf := Face.meet
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := by decide

instance (x y : Face) : Decidable (x ≤ y) := inferInstanceAs (Decidable (Face.below x y))

private instance (x : Face) : Decidable (SupIrred x) := by
  unfold SupIrred IsMin
  infer_instance

private instance (x : Face) : Decidable (InfIrred x) := by
  unfold InfIrred IsMax
  infer_instance

theorem face_supIrred_iff : ∀ x : Face, SupIrred x ↔ ∃ i : Fin 4, x = Face.vertex i := by decide
theorem face_infIrred_iff : ∀ x : Face, InfIrred x ↔ ∃ i : Fin 4, x = Face.edge i := by decide

theorem face_joinCount : JoinCount Face = 4 := by
  unfold JoinCount
  rw [Nat.card_eq_fintype_card]
  decide

theorem face_meetCount : MeetCount Face = 4 := by
  unfold MeetCount
  rw [Nat.card_eq_fintype_card]
  decide

theorem face_card : Nat.card Face = 10 := by
  rw [Nat.card_eq_fintype_card]
  decide

private theorem vertex_shatter_all :
    ∀ s : Finset (Fin 4), (∀ t : Finset (Fin 4), t ⊆ s →
      ∃ x : Face, ∀ i ∈ s, Face.below (.vertex i) x ↔ i ∈ t) → s.card ≤ 2 := by
  decide

private def vertexEmbedding : Fin 4 ↪ Face :=
  ⟨Face.vertex, fun _ _ h => Face.vertex.inj h⟩

private theorem square_vc : VCAtMost Face 2 := by
  intro s hs
  let a := Finset.univ.filter fun i : Fin 4 => Face.vertex i ∈ s
  have ha (i : Fin 4) : i ∈ a ↔ Face.vertex i ∈ s := by simp [a]
  have hsmap : a.map vertexEmbedding = s := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
      exact (ha i).mp hi
    · intro hx
      obtain ⟨i, rfl⟩ := (face_supIrred_iff x).mp (hs.1 x hx)
      exact Finset.mem_map.mpr ⟨i, (ha i).mpr hx, rfl⟩
  rw [← hsmap, Finset.card_map]
  apply vertex_shatter_all
  intro t ht
  have ht' : t.map vertexEmbedding ⊆ s := hsmap ▸ Finset.map_subset_map.mpr ht
  obtain ⟨x, hx⟩ := hs.2 _ ht'
  refine ⟨x, fun i hi => ?_⟩
  have he := hx (Face.vertex i) ((ha i).mp hi)
  change (vertexEmbedding i ≤ x ↔ vertexEmbedding i ∈ t.map vertexEmbedding) at he
  exact he.trans (Finset.mem_map' vertexEmbedding)

end OMA.S_mo_302929

open OMA.S_mo_302929

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_302929.main) := by
  intro h
  have : Nonempty Face := ⟨Face.bot⟩
  have ha : Admissible Face 2 2 :=
    ⟨square_vc, by rw [face_joinCount], by rw [face_meetCount]⟩
  have hsize := (h 2 2 (by decide) (by decide)).2 Face ha
  have hg : Nat.card (Grid 2 2) = 9 := by rw [Nat.card_eq_fintype_card]; decide
  rw [face_card, hg] at hsize
  omega
