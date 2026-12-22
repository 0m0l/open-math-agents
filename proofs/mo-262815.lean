import OMAStatements.S_mo_262815

open OMA.S_mo_262815

namespace OMA.P_mo_262815

private theorem boundary_cycle (T : Window) (t : T.U × T.V) :
    differential T (boundary T t) = 0 := by
  apply Prod.ext
  · change (T.b₀ - T.b₁) ((T.u₀ - T.u₁) t.1 + T.d t.2) -
      T.e ((T.v₀ - T.v₁) t.2) = 0
    rw [map_add, T.squareB, T.naturality, zero_add, sub_self]
  · exact T.squareA t.2

private theorem data_cycle {T : Window} (x : Descent T) :
    differential T (forgetData x) = 0 := by
  apply Prod.ext
  · change T.b₀ x.obj - T.b₁ x.obj - T.e x.iso.label = 0
    rw [sub_eq_zero, sub_eq_iff_eq_add]
    simpa [add_comm] using x.iso.target.symm
  · change T.a₀ x.iso.label - T.a₁ x.iso.label = 0
    exact sub_eq_zero.mpr x.coherence

private def restoreData {T : Window} (z : Cycles T) : Descent T where
  obj := z.val.1
  iso :=
    { label := z.val.2
      target := by
        have h := congrArg Prod.fst z.property
        change T.b₀ z.val.1 - T.b₁ z.val.1 - T.e z.val.2 = 0 at h
        have h' := sub_eq_iff_eq_add.mp (sub_eq_zero.mp h)
        simpa [add_comm] using h'.symm }
  coherence := by
    have h := congrArg Prod.snd z.property
    change T.a₀ z.val.2 - T.a₁ z.val.2 = 0 at h
    exact sub_eq_zero.mp h

private theorem change_boundary (T : Window) (x y : Raw T) :
    Nonempty (Change T x y) ↔ ∃ t, y - x = boundary T t := by
  constructor
  · rintro ⟨c⟩
    refine ⟨(c.obj, c.iso.label), Prod.ext ?_ ?_⟩
    · change y.1 - x.1 = T.u₀ c.obj - T.u₁ c.obj + T.d c.iso.label
      calc
        y.1 - x.1 = (y.1 + T.u₁ c.obj) - T.u₁ c.obj - x.1 := by abel
        _ = (x.1 + T.u₀ c.obj + T.d c.iso.label) - T.u₁ c.obj - x.1 :=
          congrArg (fun b => b - T.u₁ c.obj - x.1) c.iso.target.symm
        _ = _ := by abel
    · change y.2 - x.2 = T.v₀ c.iso.label - T.v₁ c.iso.label
      calc
        y.2 - x.2 = (y.2 + T.v₁ c.iso.label) - T.v₁ c.iso.label - x.2 := by abel
        _ = _ := by rw [← c.commutes]; abel
  · rintro ⟨t, ht⟩
    have hB := congrArg Prod.fst ht
    have hA := congrArg Prod.snd ht
    change y.1 - x.1 = T.u₀ t.1 - T.u₁ t.1 + T.d t.2 at hB
    change y.2 - x.2 = T.v₀ t.2 - T.v₁ t.2 at hA
    refine ⟨⟨t.1, ⟨t.2, ?_⟩, ?_⟩⟩
    · calc
        x.1 + T.u₀ t.1 + T.d t.2 =
            x.1 + (y.1 - x.1) + T.u₁ t.1 := by rw [hB]; abel
        _ = y.1 + T.u₁ t.1 := by abel
    · calc
        x.2 + T.v₀ t.2 = x.2 + (y.2 - x.2) + T.v₁ t.2 := by rw [hA]; abel
        _ = y.2 + T.v₁ t.2 := by abel

variable {J : Type} (T : J → Window)

private def toCycle (x : Σ i, Descent (T i)) : Σ i, Cycles (T i) :=
  ⟨x.1, ⟨forgetData x.2, data_cycle x.2⟩⟩

private def fromCycle (x : Σ i, Cycles (T i)) : Σ i, Descent (T i) :=
  ⟨x.1, restoreData x.2⟩

private theorem desc_roundtrip (x : Σ i, Descent (T i)) :
    fromCycle T (toCycle T x) = x := by
  rcases x with ⟨i, ⟨b, ⟨a, h⟩, hc⟩⟩
  rfl

private theorem cycle_roundtrip (x : Σ i, Cycles (T i)) :
    toCycle T (fromCycle T x) = x := by
  rcases x with ⟨i, ⟨⟨b, a⟩, h⟩⟩
  rfl

private def quotientEquiv (r : ∀ i j, Set (Raw (T i) → Raw (T j))) :
    Quot (descRel T r) ≃ Quot (cohomRel T r) where
  toFun := Quot.map (toCycle T) (by
    rintro x y ⟨k, f, g, hf, hg, h⟩
    exact ⟨k, f, g, hf, hg, (change_boundary _ _ _).mp h⟩)
  invFun := Quot.map (fromCycle T) (by
    rintro x y ⟨k, f, g, hf, hg, h⟩
    exact ⟨k, f, g, hf, hg, (change_boundary _ _ _).mpr h⟩)
  left_inv := by
    intro q
    induction q using Quot.ind with
    | mk x =>
      change Quot.mk _ (fromCycle T (toCycle T x)) = Quot.mk _ x
      rw [desc_roundtrip]
  right_inv := by
    intro q
    induction q using Quot.ind with
    | mk x =>
      change Quot.mk _ (toCycle T (fromCycle T x)) = Quot.mk _ x
      rw [cycle_roundtrip]

end OMA.P_mo_262815

open OMA.P_mo_262815

theorem OMA.solution : type_of% @OMA.S_mo_262815.main := by
  refine ⟨?_, ?_⟩
  · intro T
    refine ⟨boundary_cycle T, ?_, change_boundary T⟩
    intro z
    constructor
    · rintro ⟨x, rfl⟩
      exact data_cycle x
    · intro h
      exact ⟨restoreData ⟨z, h⟩, Prod.eta z⟩
  · intro J T r
    exact ⟨quotientEquiv T r, fun i x => ⟨data_cycle x, rfl⟩⟩
