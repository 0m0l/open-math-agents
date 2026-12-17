import OMAStatements.S_mo_455373

namespace OMA.S_mo_455373

private def listDist {α : Type} (x : L (L α)) : L (L α) :=
  lMap (fun a => (a, x.2.map Prod.fst)) x.1

private lemma suffixes_map {α β : Type} (f : α → β) (t : List α) :
    (suffixes t).map (lMap f) = suffixes (t.map f) := by
  induction t with
  | nil => rfl
  | cons a t ih => simp [suffixes, lMap, ih]

private lemma listDist_law : ListLaw (fun x => listDist x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro α β f x
    simp [listDist, lMap, List.map_map, Function.comp_def]
  · intro α x
    simp [listDist, lMap, lPure, List.map_map, Function.comp_def]
  · intro α x
    simp [listDist, lMap, List.map_map, Function.comp_def]
  · intro α x
    simp [listDist, lMap, lJoin, toList, List.map_append, List.map_flatMap,
      List.flatMap_map, List.map_map, Function.comp_def]
  · intro α x
    have hm :
        (suffixes x.2).map (fun y => (listDist y).1) =
          suffixes (x.2.map Prod.fst) := suffixes_map Prod.fst x.2
    simp only [listDist, lMap, lDup, List.map_map, Function.comp_def] at hm ⊢
    rw [hm]

private def row {α : Type} (a : Bool → α) : P α :=
  ⟨Set.range a, ⟨a false, ⟨false, rfl⟩⟩⟩

private def rectangle {α : Type} (a b : Bool → α) : P (L α) :=
  ⟨Set.range (fun q : Bool × Bool => (a q.1, [b q.2])),
    ⟨(a false, [b false]), ⟨(false, false), rfl⟩⟩⟩

private lemma map_row {α β : Type} (f : α → β) (a : Bool → α) :
    pMap f (row a) = row (f ∘ a) := Subtype.ext (Set.range_comp f a).symm

private lemma row_const {α : Type} (a : α) : row (fun _ => a) = pPure a := by
  apply Subtype.ext
  ext x
  simp [row, pPure]

private lemma map_const {α β : Type} (b : β) (s : P α) :
    pMap (fun _ => b) s = pPure b := by
  apply Subtype.ext
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rfl
  · intro hx
    obtain ⟨y, hy⟩ := s.2
    exact ⟨y, hy, hx.symm⟩

private lemma row_of_surjective {α : Type} (a : Bool → α) (f : Bool → Bool)
    (hf : Function.Surjective f) : row (a ∘ f) = row a := by
  apply Subtype.ext
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨f i, rfl⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨j, rfl⟩ := hf i
    exact ⟨j, rfl⟩

private def moveBit (a b x : Bool) : Bool := if x = a then b else !b

private lemma moveBit_surjective (a b : Bool) : Function.Surjective (moveBit a b) := by
  intro y
  cases a <;> cases b <;> cases y <;> first | exact ⟨false, rfl⟩ | exact ⟨true, rfl⟩

private def leftRow (i : Bool) : Bool × Bool := (false, i)

private def rightRow (i : Bool) : Bool × Bool := (true, i)

private def baseRows : L (P (Bool × Bool)) := (row leftRow, [row rightRow])

private lemma base_rectangle {ξ : ∀ {α : Type}, L (P α) → P (L α)} (h : SetLaw ξ) :
    ξ baseRows = rectangle leftRow rightRow := by
  have hcollapse :
      pMap (lMap (Prod.fst : Bool × Bool → Bool)) (ξ baseRows) =
        pPure ((false, [true]) : L Bool) := by
    rw [h.1]
    have he : lMap (pMap (Prod.fst : Bool × Bool → Bool)) baseRows =
        lMap pPure ((false, [true]) : L Bool) := by
      simp only [baseRows, lMap, map_row, List.map_cons, List.map_nil]
      change (row (fun _ => false), [row (fun _ => true)]) = _
      rw [row_const, row_const]
    rw [he, h.2.1]
  have hshape (z : L (Bool × Bool)) (hz : z ∈ (ξ baseRows).1) :
      ∃ i j : Bool, z = (leftRow i, [rightRow j]) := by
    have hc : lMap (Prod.fst : Bool × Bool → Bool) z ∈
        (pPure ((false, [true]) : L Bool)).1 :=
      hcollapse ▸ ⟨z, hz, rfl⟩
    obtain ⟨⟨f, a⟩, t⟩ := z
    cases t with
    | nil => simp [lMap, pPure] at hc
    | cons q t =>
      obtain ⟨g, b⟩ := q
      simp [lMap, pPure] at hc
      obtain ⟨rfl, rfl, rfl⟩ := hc
      exact ⟨a, b, rfl⟩
  apply Subtype.ext
  ext z
  constructor
  · intro hz
    obtain ⟨i, j, rfl⟩ := hshape z hz
    exact ⟨(i, j), rfl⟩
  · rintro ⟨⟨i, j⟩, rfl⟩
    obtain ⟨w, hw⟩ := (ξ baseRows).2
    obtain ⟨a, b, rfl⟩ := hshape w hw
    let f (p : Bool × Bool) : Bool × Bool :=
      (p.1, if p.1 then moveBit b j p.2 else moveBit a i p.2)
    have hf : lMap (pMap f) baseRows = baseRows := by
      simp only [baseRows, lMap, map_row, List.map_cons, List.map_nil]
      change (row (leftRow ∘ moveBit a i), [row (rightRow ∘ moveBit b j)]) = _
      rw [row_of_surjective _ _ (moveBit_surjective a i),
        row_of_surjective _ _ (moveBit_surjective b j)]
    have hnat : pMap (lMap f) (ξ baseRows) = ξ (lMap (pMap f) baseRows) := h.1 f baseRows
    rw [hf] at hnat
    have hm : (leftRow i, [rightRow j]) ∈ (pMap (lMap f) (ξ baseRows)).1 := by
      refine ⟨(leftRow a, [rightRow b]), hw, ?_⟩
      simp [lMap, f, moveBit, leftRow, rightRow]
    rwa [hnat] at hm

private lemma on_rows {ξ : ∀ {α : Type}, L (P α) → P (L α)} (h : SetLaw ξ)
    {α : Type} (a b : Bool → α) :
    ξ (row a, [row b]) = rectangle a b := by
  let f (p : Bool × Bool) := if p.1 then b p.2 else a p.2
  have hi : lMap (pMap f) baseRows = (row a, [row b]) := by
    simp only [baseRows, lMap, map_row, List.map_cons, List.map_nil]
    rfl
  have ho : pMap (lMap f) (rectangle leftRow rightRow) = rectangle a b := by
    apply Subtype.ext
    change lMap f '' Set.range _ = Set.range _
    rw [← Set.range_comp]
    rfl
  have hn : pMap (lMap f) (ξ baseRows) = ξ (lMap (pMap f) baseRows) := h.1 f baseRows
  rw [hi, base_rectangle h, ho] at hn
  exact hn.symm

private lemma on_single_row {ξ : ∀ {α : Type}, L (P α) → P (L α)} (h : SetLaw ξ)
    {α : Type} (b : Bool → α) :
    ξ (row b, []) = row (fun i => (b i, [])) := by
  let x : L (P α) := (row b, [])
  have hcollapse : pMap (lMap (fun _ : α => ())) (ξ x) = pPure (((), []) : L Unit) := by
    rw [h.1]
    have hx : lMap (pMap (fun _ : α => ())) x = lMap pPure (((), []) : L Unit) := by
      simp [x, lMap, map_const]
    rw [hx, h.2.1]
  have hnil (z : L α) (hz : z ∈ (ξ x).1) : z.2 = [] := by
    have hh : lMap (fun _ : α => ()) z ∈ (pPure (((), []) : L Unit)).1 :=
      hcollapse ▸ ⟨z, hz, rfl⟩
    simpa [pPure, lMap] using hh
  have hc : pMap Prod.fst (ξ x) = row b := h.2.2.1 x
  apply Subtype.ext
  ext z
  constructor
  · intro hz
    have hz' : z.1 ∈ (row b).1 := hc ▸ ⟨z, hz, rfl⟩
    obtain ⟨i, hi⟩ := hz'
    exact ⟨i, Prod.ext hi (hnil z hz).symm⟩
  · rintro ⟨i, rfl⟩
    have hx' : b i ∈ (pMap Prod.fst (ξ x)).1 := hc.symm ▸ ⟨i, rfl⟩
    obtain ⟨z, hz, hz'⟩ := hx'
    have he : z = (b i, []) := Prod.ext hz' (hnil z hz)
    change (b i, []) ∈ (ξ x).1
    rwa [he] at hz

private lemma not_SetLaw {ξ : ∀ {α : Type}, L (P α) → P (L α)} (h : SetLaw ξ) : False := by
  let a : Bool → Bool := fun _ => false
  let b : Bool → Bool := id
  let x : L (P Bool) := (row a, [row b])
  let u : Bool → L Bool := fun i => (false, [i])
  let v : Bool → L Bool := fun i => (i, [])
  have hbox : ξ x = rectangle a b := on_rows h a b
  have hrect : rectangle a b = row u := by
    apply Subtype.ext
    ext z
    constructor
    · rintro ⟨⟨i,j⟩, rfl⟩
      exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨(false, j), rfl⟩
  have hxdup : lMap ξ (lDup x) = (row u, [row v]) := by
    change (ξ x, [ξ (row b, [])]) = _
    rw [hbox, hrect, on_single_row h]
    rfl
  have hd : pMap lDup (ξ x) = ξ (lMap ξ (lDup x)) := h.2.2.2.2 x
  rw [hxdup, on_rows h u v, hbox, hrect] at hd
  have hx : (u false, [v true]) ∈ (rectangle u v).1 := ⟨(false, true), rfl⟩
  have hx' : (u false, [v true]) ∈ (pMap lDup (row u)).1 := hd.symm ▸ hx
  obtain ⟨z, ⟨i, rfl⟩, he⟩ := hx'
  cases i <;> simp [u, v, lDup, suffixes] at he

end OMA.S_mo_455373

open OMA.S_mo_455373 in
theorem OMA.solution : type_of% @OMA.S_mo_455373.main := by
  exact ⟨⟨fun x => listDist x, listDist_law⟩, fun ⟨_, h⟩ => not_SetLaw h⟩
