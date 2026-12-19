import OMAStatements.S_mo_285301
import Mathlib

open OMA.S_mo_285301
open scoped BigOperators

private theorem cellLoop (t : ℕ) (c : Cell t) : c ∉ inside t c := by
  cases c <;> simp [inside]

private theorem cellSym (t : ℕ) (b c : Cell t) : b ∈ inside t c ↔ c ∈ inside t b := by
  cases b <;> cases c <;> simp [inside]

private theorem cellTri (t : ℕ) {b c e : Cell t} (hb : b ∈ inside t c)
    (he : e ∈ inside t c) : e ∉ inside t b := by
  cases b <;> cases c <;> cases e <;> simp_all [inside]

private theorem sameLayer {n t : ℕ} {G : Fin n → Finset (Fin n)}
    (i j : Fin (t+1)) (v u : Fin n) :
    Sum.inl (j,u) ∈ neighbors t G (.inl (i,v)) ↔ j = i ∧ u ∈ G v := by
  simp [neighbors, Finset.mem_image, Prod.mk.injEq, eq_comm (a := i), and_comm, and_left_comm]

private theorem toCell {n t : ℕ} {G : Fin n → Finset (Fin n)}
    (i : Fin (t+1)) (v : Fin n) (h : Hole t G) (c : Cell t) :
    Sum.inr (h,c) ∈ neighbors t G (.inl (i,v)) ↔ h.1 = v ∧ c = Cell.socket := by
  rcases h with ⟨u,j⟩
  by_cases huv : u = v
  · subst u
    simp [neighbors, Finset.mem_image, eq_comm (a := Cell.socket)]
  · simp [neighbors, Finset.mem_image, huv, Ne.symm huv]

private theorem toBase {n t : ℕ} {G : Fin n → Finset (Fin n)}
    (i : Fin (t+1)) (v : Fin n) (h : Hole t G) (c : Cell t) :
    Sum.inl (i,v) ∈ neighbors t G (.inr (h,c)) ↔ h.1 = v ∧ c = Cell.socket := by
  by_cases hc : c = Cell.socket <;> simp [neighbors, hc, Finset.mem_image]

private theorem sameCell {n t : ℕ} {G : Fin n → Finset (Fin n)}
    (h k : Hole t G) (b c : Cell t) :
    Sum.inr (k,b) ∈ neighbors t G (.inr (h,c)) ↔ k = h ∧ b ∈ inside t c := by
  simp [neighbors, Finset.mem_image, eq_comm (a := h), and_comm, and_left_comm]

private def lefts (t : ℕ) : Finset (Cell t) := Finset.univ.image Cell.left

private def rights (t : ℕ) : Finset (Cell t) := Finset.univ.image Cell.right

private noncomputable def pack {I A : Type} [Fintype I] (f : I → Finset A) : Finset (I × A) := by
  classical
  exact Finset.univ.biUnion (fun i => (f i).image (fun x => (i,x)))

private theorem socketNeighbor (t : ℕ) (b : Cell t) (hb : b ∈ inside t (.socket : Cell t)) :
    b ≠ Cell.socket := by
  intro h
  subst b
  exact cellLoop t _ hb

private theorem leftCard (t : ℕ) : (lefts t).card = t+2 := by
  rw [lefts, Finset.card_image_of_injective _ (by intro x y h; cases h; rfl)]
  simp

private theorem rightCard (t : ℕ) : (rights t).card = t+2 := by
  rw [rights, Finset.card_image_of_injective _ (by intro x y h; cases h; rfl)]
  simp

private def bestCell (t : ℕ) : Finset (Cell t) := insert Cell.leftTip (lefts t)

private theorem memPack {I A : Type} [Fintype I] (f : I → Finset A) (i : I) (x : A) :
    (i,x) ∈ pack f ↔ x ∈ f i := by
  classical
  simp [pack, Finset.mem_image, Prod.mk.injEq]

private theorem cellSize (t : ℕ) : Fintype.card (Cell t) = 2*(t+3)+1 := by
  have h : (Finset.univ : Finset (Cell t)) =
      insert Cell.socket (insert Cell.leftTip (insert Cell.rightTip ((lefts t) ∪ (rights t)))) := by
    ext x
    cases x <;> simp [lefts, rights]
  rw [← Finset.card_univ, h]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_union_of_disjoint, leftCard, rightCard]
  · omega
  · simp [Finset.disjoint_left, lefts, rights]
  · simp [lefts, rights]
  · simp [lefts, rights]
  · simp [lefts, rights]

private theorem bestCard (t : ℕ) : (bestCell t).card = t+3 := by
  rw [bestCell, Finset.card_insert_of_notMem, leftCard]
  simp [lefts]

private theorem bestInd (t : ℕ) : Independent (inside t) (bestCell t) := by
  intro x hx y hy
  cases x <;> cases y <;> simp_all [bestCell, lefts, inside]

private theorem cellBound (t : ℕ) (s : Finset (Cell t)) (hi : Independent (inside t) s) :
    s.card ≤ t+3 := by
  classical
  have countL (c : Cell t) : (insert c (lefts t)).card ≤ t+3 := by
    calc
      _ ≤ (lefts t).card + 1 := Finset.card_insert_le _ _
      _ = _ := by rw [leftCard]
  have countR (c : Cell t) : (insert c (rights t)).card ≤ t+3 := by
    calc
      _ ≤ (rights t).card + 1 := Finset.card_insert_le _ _
      _ = _ := by rw [rightCard]
  by_cases hl : ∃ i, Cell.left i ∈ s
  · obtain ⟨i,hi'⟩ := hl
    let c : Cell t := if Cell.socket ∈ s then Cell.socket else Cell.leftTip
    refine (Finset.card_le_card (show s ⊆ insert c (lefts t) from ?_)).trans (countL c)
    intro x hx
    have hn := hi _ hi' x hx
    cases x with
    | left j => simp [lefts]
    | right j => simp [inside] at hn
    | rightTip => simp [inside] at hn
    | leftTip =>
      by_cases hs : Cell.socket ∈ s
      · exact False.elim (hi _ hs _ hx (by simp [inside]))
      · simp [c, hs]
    | socket => simp [c, hx]
  · by_cases hr : ∃ i, Cell.right i ∈ s
    · obtain ⟨i,hi'⟩ := hr
      let c : Cell t := if Cell.socket ∈ s then Cell.socket else Cell.rightTip
      refine (Finset.card_le_card (show s ⊆ insert c (rights t) from ?_)).trans (countR c)
      intro x hx
      have hn := hi _ hi' x hx
      cases x with
      | right j => simp [rights]
      | left j => simp [inside] at hn
      | leftTip => simp [inside] at hn
      | rightTip =>
        by_cases hs : Cell.socket ∈ s
        · exact False.elim (hi _ hs _ hx (by simp [inside]))
        · simp [c, hs]
      | socket => simp [c, hx]
    · calc
        s.card ≤ ({Cell.leftTip, Cell.rightTip, Cell.socket} : Finset (Cell t)).card := by
          apply Finset.card_le_card
          intro x hx
          cases x with
          | left i => exact False.elim (hl ⟨i,hx⟩)
          | right i => exact False.elim (hr ⟨i,hx⟩)
          | _ => simp
        _ ≤ t+3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · omega
          · simp
          · simp

private theorem cardPack {I A : Type} [Fintype I] (f : I → Finset A) :
    (pack f).card = ∑ i, (f i).card := by
  classical
  unfold pack
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro i hi
    exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
  · intro i hi j hj hij
    change Disjoint (Finset.image (fun x => (i,x)) (f i)) (Finset.image (fun x => (j,x)) (f j))
    rw [Finset.disjoint_left]
    rintro ⟨k,x⟩ hx hy
    simp only [Finset.mem_image, Prod.mk.injEq] at hx hy
    obtain ⟨a,ha,hik,_⟩ := hx
    obtain ⟨b,hb,hjk,_⟩ := hy
    exact hij (hik.trans hjk.symm)

private theorem outInd {n t a : ℕ} {G : Fin n → Finset (Fin n)}
    (ha : IsIndependenceNumber G a) :
    IsIndependenceNumber (neighbors t G) ((t+1)*a + Fintype.card (Hole t G)*(t+3)) := by
  classical
  obtain ⟨⟨s,hs,hcard⟩,hmax⟩ := ha
  constructor
  · refine ⟨(pack (fun _ : Fin (t+1) => s)).disjSum (pack (fun _ : Hole t G => bestCell t)), ?_, ?_⟩
    · rintro (⟨i,v⟩ | ⟨h,c⟩) hx (⟨j,u⟩ | ⟨k,b⟩) hy hn <;>
        simp only [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum, memPack] at hx hy <;>
        simp only [sameLayer, sameCell, toCell, toBase] at hn
      · exact hs v hx u hy hn.2
      · simp_all [SimpleTriangleFree, Independent, IsIndependenceNumber, inside, Hole, Output, neighbors, lefts, rights, pack, bestCell, hcard]
      · simp_all [SimpleTriangleFree, Independent, IsIndependenceNumber, inside, Hole, Output, neighbors, lefts, rights, pack, bestCell, hcard]
      · exact bestInd t c hx b hy hn.2
    · simp [Finset.card_disjSum, cardPack, hcard, bestCard]
  · intro S hS
    let f (i : Fin (t+1)) := Finset.univ.filter (fun v => Sum.inl (i,v) ∈ S)
    let g (h : Hole t G) := Finset.univ.filter (fun c => Sum.inr (h,c) ∈ S)
    have hf (i) : Independent G (f i) := by
      intro x hx y hy hxy
      exact hS _ (Finset.mem_filter.mp hx).2 _ (Finset.mem_filter.mp hy).2 ((sameLayer i i x y).2 ⟨rfl,hxy⟩)
    have hg (h) : Independent (inside t) (g h) := by
      intro x hx y hy hxy
      exact hS _ (Finset.mem_filter.mp hx).2 _ (Finset.mem_filter.mp hy).2 ((sameCell h h y x).2 ⟨rfl,hxy⟩)
    have he : S = (pack f).disjSum (pack g) := by
      ext x
      rcases x with ⟨i,v⟩ | ⟨h,c⟩ <;> simp [memPack, f, g]
    rw [he, Finset.card_disjSum, cardPack, cardPack]
    apply Nat.add_le_add
    · calc
        _ ≤ ∑ _i : Fin (t+1), a := Finset.sum_le_sum (fun i _ => hmax _ (hf i))
        _ = _ := by simp
    · calc
        _ ≤ ∑ _h : Hole t G, (t+3) := Finset.sum_le_sum (fun h _ => cellBound t _ (hg h))
        _ = _ := by simp

private theorem cellDegree (t : ℕ) (c : Cell t) :
    (inside t c).card = if c = Cell.socket then 2 else t+3 := by
  have hL : (Finset.univ.image (Cell.left : Fin (t+2) → Cell t)).card = t+2 := leftCard t
  have hR : (Finset.univ.image (Cell.right : Fin (t+2) → Cell t)).card = t+2 := rightCard t
  cases c <;> simp [inside, Finset.card_insert_of_notMem, hL, hR]

private theorem outDegree {n t : ℕ} {G : Fin n → Finset (Fin n)}
    (hd : ∀ v, (G v).card ≤ 3) (x : Output t G) : ((neighbors t G) x).card = t+3 := by
  rcases x with ⟨i,v⟩ | ⟨h,c⟩
  · simp only [neighbors, Finset.card_disjSum]
    rw [Finset.card_image_of_injective _ (by intro x y h; exact (Prod.mk.inj h).2),
        Finset.card_image_of_injective _ (by intro x y h; cases h; rfl)]
    simp only [Finset.card_univ, Fintype.card_fin]
    have := hd v
    omega
  · simp only [neighbors, Finset.card_disjSum]
    rw [Finset.card_image_of_injective _ (by intro x y h; exact (Prod.mk.inj h).2), cellDegree]
    split
    · rw [Finset.card_image_of_injective _ (by intro x y h; exact (Prod.mk.inj h).1)]
      simp [Nat.add_assoc]
    · simp

private theorem simpleOut {n t : ℕ} {G : Fin n → Finset (Fin n)}
    (hs : SimpleTriangleFree G) : SimpleTriangleFree (neighbors t G) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (⟨i,v⟩ | ⟨h,c⟩)
    · simpa only [sameLayer, true_and] using hs.1 v
    · simpa only [sameCell, true_and] using cellLoop t c
  · rintro (⟨i,v⟩ | ⟨h,c⟩) (⟨j,u⟩ | ⟨k,b⟩)
    · simp only [sameLayer, hs.2.1 v u, eq_comm (a := j)]
    · rw [toCell, toBase]
    · rw [toBase, toCell]
    · simp only [sameCell, cellSym t b c, eq_comm (a := k)]
  · rintro (⟨i,v⟩ | ⟨h,c⟩) (⟨j,u⟩ | ⟨k,b⟩) hy (⟨l,w⟩ | ⟨m,e⟩) hz hn <;>
      simp only [sameLayer, sameCell, toCell, toBase] at hy hz hn
    · exact hs.2.2 v u hy.2 w hz.2 hn.2
    · exact hs.1 v ((hn.1.symm.trans hz.1) ▸ hy.2)
    · simp_all [SimpleTriangleFree, Independent, IsIndependenceNumber, inside, Hole, Output, neighbors, lefts, rights, pack, bestCell]
    · exact cellLoop t Cell.socket (by simpa only [hy.2, hz.2] using hn.2)
    · simp_all [SimpleTriangleFree, Independent, IsIndependenceNumber, inside, Hole, Output, neighbors, lefts, rights, pack, bestCell]
    · exact cellLoop t Cell.socket (by simpa only [hy.2, hn.2] using hz.2)
    · exact cellLoop t Cell.socket (by simpa only [hz.2, hn.2] using hy.2)
    · exact cellTri t hy.2 hz.2 hn.2

theorem OMA.solution : type_of% @OMA.S_mo_285301.main := by
  intro n t a G hs hd ha
  refine ⟨simpleOut hs, outDegree hd, ?_, outInd ha⟩
  simp [Output, Fintype.card_sum, Fintype.card_prod, cellSize]
