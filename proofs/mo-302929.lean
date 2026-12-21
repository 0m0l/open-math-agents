import OMAStatements.S_mo_302929

-- Credit: @evstki

namespace MO302929

open OMA.S_mo_302929

/-- Two flat three-element orders, with a common top above their product. -/
inductive L where
  | point (x y : Fin 3)
  | top
  deriving DecidableEq, Fintype

instance : Nonempty L := ⟨.top⟩

def below : L → L → Bool
  | _, .top => true
  | .top, .point _ _ => false
  | .point x y, .point u v => (x == 0 || x == u) && (y == 0 || y == v)

def join : L → L → L
  | .point x y, .point u v =>
    if (x = 0 ∨ u = 0 ∨ x = u) ∧ (y = 0 ∨ v = 0 ∨ y = v) then
      .point (max x u) (max y v)
    else .top
  | _, _ => .top

def meet : L → L → L
  | .top, b => b
  | a, .top => a
  | .point x y, .point u v => .point (if x = u then x else 0) (if y = v then y else 0)

instance : Lattice L where
  le := fun a b => below a b = true
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
  sup := join
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le := by decide
  inf := meet
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := by decide

instance (a b : L) : Decidable (a ≤ b) := inferInstanceAs (Decidable (below a b = true))

instance (a : L) : Decidable (SupIrred a) := by
  unfold SupIrred IsMin
  infer_instance

instance (a : L) : Decidable (InfIrred a) := by
  unfold InfIrred IsMax
  infer_instance

def atoms : Finset L := {.point 1 0, .point 2 0, .point 0 1, .point 0 2}

lemma supIrred_iff : ∀ a : L, SupIrred a ↔ a ∈ atoms := by decide

lemma counts : JoinCount L = 4 ∧ MeetCount L = 4 := by
  simp only [JoinCount, MeetCount, Nat.card_eq_fintype_card]
  decide

/-- Among three distinct atoms, two lie on the same axis and join to the top. -/
lemma conflicting_pair : ∀ a ∈ atoms, ∀ b ∈ atoms, ∀ c ∈ atoms,
    a ≠ b → a ≠ c → b ≠ c → a ⊔ b = L.top ∨ a ⊔ c = L.top ∨ b ⊔ c = L.top := by
  decide

lemma vc : VCAtMost L 2 := by
  intro s hs
  by_contra! h
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp h
  have atom (j) (hj : j ∈ s) := (supIrred_iff j).mp (hs.1 j hj)
  have separate {p q r : L} (hp : p ∈ s) (hq : q ∈ s) (hr : r ∈ s)
      (hrp : r ≠ p) (hrq : r ≠ q) (hpq : p ⊔ q = L.top) : False := by
    obtain ⟨x, hx⟩ := hs.2 {p, q} (Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hq))
    have htop : L.top ≤ x := hpq ▸ sup_le ((hx p hp).2 (by simp)) ((hx q hq).2 (by simp))
    have hrx : r ≤ x := le_trans (show r ≤ L.top by cases r <;> rfl) htop
    simpa [hrp, hrq] using (hx r hr).1 hrx
  rcases conflicting_pair a (atom a ha) b (atom b hb) c (atom c hc) hab hac hbc with h | h | h
  · exact separate ha hb hc hac.symm hbc.symm h
  · exact separate ha hc hb hab.symm hbc h
  · exact separate hb hc ha hab hac h

end MO302929

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_302929.main) := by
  intro h
  obtain ⟨hj, hm⟩ := MO302929.counts
  have bound := (h 2 2 (by decide) (by decide)).2 MO302929.L
    ⟨MO302929.vc, hj.le, hm.le⟩
  have sizeL : Nat.card MO302929.L = 10 := by rw [Nat.card_eq_fintype_card]; decide
  have sizeGrid : Nat.card (OMA.S_mo_302929.Grid 2 2) = 9 := by
    rw [Nat.card_eq_fintype_card]
    decide
  omega
