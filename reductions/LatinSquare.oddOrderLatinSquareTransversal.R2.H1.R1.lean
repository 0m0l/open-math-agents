import OMAReductions.R_LatinSquare_oddOrderLatinSquareTransversal_R2

/-!
# Two incidence counts for partial transversals

Fix a partial transversal T with d unused rows, columns and symbols.
For a cell p of T, count the free columns where its symbol occurs in a
free row, and those where its row contains a free symbol. A column of
the first kind and a different column of the second kind give a
one-for-two exchange. Thus for a maximum T and d ≥ 2 the two counts
sum to at most d. Both totals over T are at least d², giving 3d ≤ n.

The remaining augmentation problems distinguish a free rectangle with
all symbols distinct from one with a repeated symbol. In the latter
case the corresponding matched row uses no free symbol in a free column.
-/

namespace OMA.R_LatinSquare_oddOrderLatinSquareTransversal_R2_H1_R1

open Finset

variable {n : ℕ}

private abbrev Cell (n : ℕ) := Fin n × Fin n

private def labelOf (L : LatinSquare n) (p : Cell n) := L.mat p.1 p.2

private def Matching (L : LatinSquare n) (T : Finset (Cell n)) : Prop :=
  Set.InjOn Prod.fst (T : Set (Cell n)) ∧ Set.InjOn Prod.snd (T : Set (Cell n)) ∧ Set.InjOn (labelOf L) T

private def freeRows (T : Finset (Cell n)) := (T.image Prod.fst)ᶜ

private def freeCols (T : Finset (Cell n)) := (T.image Prod.snd)ᶜ

private def unused (L : LatinSquare n) (T : Finset (Cell n)) := (T.image (labelOf L))ᶜ

private def hits (L : LatinSquare n) (T : Finset (Cell n)) (p : Cell n) :=
  (freeCols T).filter fun c => labelOf L p ∈ (freeRows T).image (fun r => L.mat r c)

private def exits (L : LatinSquare n) (T : Finset (Cell n)) (p : Cell n) :=
  (freeCols T).filter fun c => L.mat p.1 c ∈ unused L T

private def Locked (L : LatinSquare n) (T : Finset (Cell n)) : Prop :=
  (∀ r ∈ freeRows T, ∀ c ∈ freeCols T, L.mat r c ∈ T.image (labelOf L)) ∧
  ∀ p ∈ T, ∀ a ∈ hits L T p, ∀ b ∈ exits L T p, a = b

/-- Augmentation for a rainbow free rectangle. -/
def H1 : Prop :=
  ∀ (n : ℕ), Odd n → ∀ L : LatinSquare n,
    ¬ (∃ a b : ℕ, a < n ∧ b < n ∧ n = a * b ∧
      ∃ (R C S : (Fin a × Fin b) ≃ Fin n) (Q : LatinSquare a)
        (B : Fin a → Fin a → LatinSquare b),
        ∀ i j u v, L.mat (R (i,u)) (C (j,v)) = S (Q.mat i j, (B i j).mat u v)) →
    let symb := fun p : Fin n × Fin n => L.mat p.1 p.2
    let good := fun U : Finset (Fin n × Fin n) =>
      Set.InjOn Prod.fst (U : Set (Fin n × Fin n)) ∧
      Set.InjOn Prod.snd (U : Set (Fin n × Fin n)) ∧ Set.InjOn symb U
    ∀ T : Finset (Fin n × Fin n), good T →
      let rows := (T.image Prod.fst)ᶜ
      let cols := (T.image Prod.snd)ᶜ
      let A := fun p => cols.filter fun c => symb p ∈ rows.image (fun r => L.mat r c)
      let B := fun p : Fin n × Fin n => cols.filter fun c => L.mat p.1 c ∈ (T.image symb)ᶜ
      ((∀ r ∈ rows, ∀ c ∈ cols, L.mat r c ∈ T.image symb) ∧
        ∀ p ∈ T, ∀ a ∈ A p, ∀ b ∈ B p, a = b) →
      2 ≤ n - T.card → 3 * (n - T.card) ≤ n →
      (n - T.card) ^ 2 ≤ T.card →
      (∀ p ∈ T, (A p).card ≤ 1) →
      ∃ U : Finset (Fin n × Fin n), good U ∧ T.card < U.card

/-- Augmentation when a repeated symbol forces a row with no exit. -/
def H2 : Prop :=
  ∀ (n : ℕ), Odd n → ∀ L : LatinSquare n,
    ¬ (∃ a b : ℕ, a < n ∧ b < n ∧ n = a * b ∧
      ∃ (R C S : (Fin a × Fin b) ≃ Fin n) (Q : LatinSquare a)
        (B : Fin a → Fin a → LatinSquare b),
        ∀ i j u v, L.mat (R (i,u)) (C (j,v)) = S (Q.mat i j, (B i j).mat u v)) →
    let symb := fun p : Fin n × Fin n => L.mat p.1 p.2
    let good := fun U : Finset (Fin n × Fin n) =>
      Set.InjOn Prod.fst (U : Set (Fin n × Fin n)) ∧
      Set.InjOn Prod.snd (U : Set (Fin n × Fin n)) ∧ Set.InjOn symb U
    ∀ T : Finset (Fin n × Fin n), good T →
      let rows := (T.image Prod.fst)ᶜ
      let cols := (T.image Prod.snd)ᶜ
      let A := fun p => cols.filter fun c => symb p ∈ rows.image (fun r => L.mat r c)
      let B := fun p : Fin n × Fin n => cols.filter fun c => L.mat p.1 c ∈ (T.image symb)ᶜ
      ((∀ r ∈ rows, ∀ c ∈ cols, L.mat r c ∈ T.image symb) ∧
        ∀ p ∈ T, ∀ a ∈ A p, ∀ b ∈ B p, a = b) →
      2 ≤ n - T.card → 3 * (n - T.card) ≤ n →
      (∃ p ∈ T, 2 ≤ (A p).card ∧ B p = ∅) →
      ∃ U : Finset (Fin n × Fin n), good U ∧ T.card < U.card

variable {L : LatinSquare n} {T : Finset (Cell n)}

private lemma add_cell (h : Matching L T) (q : Cell n)
    (hr : q.1 ∉ T.image Prod.fst) (hc : q.2 ∉ T.image Prod.snd)
    (hs : labelOf L q ∉ T.image (labelOf L)) :
    Matching L (insert q T) ∧ (insert q T).card = T.card + 1 := by
  have hq : q ∉ T := fun hq => hr (mem_image_of_mem _ hq)
  refine ⟨?_, card_insert_of_notMem hq⟩
  have lift (f : Cell n → Fin n) (hf : Set.InjOn f T) (hm : f q ∉ T.image f) :
      Set.InjOn f ↑(insert q T : Finset (Cell n)) := by
    rw [coe_insert, Set.injOn_insert (show q ∉ (T : Set (Cell n)) from hq)]
    exact ⟨hf, fun ⟨x, hx, he⟩ => hm (mem_image.mpr ⟨x, hx, he⟩)⟩
  exact ⟨lift _ h.1 hr, lift _ h.2.1 hc, lift _ h.2.2 hs⟩

private lemma erase_frees {p : Cell n} (hp : p ∈ T) (f : Cell n → Fin n)
    (hf : Set.InjOn f T) : f p ∉ (T.erase p).image f := by
  intro h
  obtain ⟨q, hq, he⟩ := mem_image.mp h
  exact (mem_erase.mp hq).1 (hf (mem_erase.mp hq).2 hp he)

private lemma locked_of_max (h : Matching L T)
    (hmax : ∀ U, Matching L U → U.card ≤ T.card) : Locked L T := by
  constructor
  · intro r hr c hc
    by_contra hs
    obtain ⟨hu, he⟩ := add_cell h (r,c) (mem_compl.mp hr) (mem_compl.mp hc) hs
    exact (Nat.not_succ_le_self _) (he ▸ hmax _ hu)
  intro p hp a ha b hb
  obtain ⟨ha, ha'⟩ := mem_filter.mp ha
  obtain ⟨r, hr, he⟩ := mem_image.mp ha'
  obtain ⟨hb, hb'⟩ := mem_filter.mp hb
  by_contra hab
  have sub : (↑(T.erase p) : Set (Cell n)) ⊆ T := erase_subset p T
  have hm : Matching L (T.erase p) :=
    ⟨h.1.mono sub, h.2.1.mono sub, h.2.2.mono sub⟩
  have fresh (f : Cell n → Fin n) {x : Fin n} (hx : x ∉ T.image f) :
      x ∉ (T.erase p).image f := fun hy => hx (image_mono f (erase_subset p T) hy)
  have e : labelOf L (r,a) = labelOf L p := he
  obtain ⟨hu, eu⟩ := add_cell hm (r,a) (fresh _ (mem_compl.mp hr))
    (fresh _ (mem_compl.mp ha)) (e.symm ▸ erase_frees hp _ h.2.2)
  have hpr : p.1 ≠ r := fun eq => (mem_compl.mp hr) (mem_image.mpr ⟨p,hp,eq⟩)
  have hsym : labelOf L (p.1,b) ≠ labelOf L (r,a) := by
    intro eq
    exact (mem_compl.mp hb') (mem_image.mpr ⟨p,hp,(eq.trans e).symm⟩)
  obtain ⟨hw, ew⟩ := add_cell hu (p.1,b)
    (by rw [image_insert, mem_insert]; exact not_or.mpr ⟨hpr, erase_frees hp _ h.1⟩)
    (by rw [image_insert, mem_insert]; exact not_or.mpr ⟨Ne.symm hab, fresh _ (mem_compl.mp hb)⟩)
    (by rw [image_insert, mem_insert]; exact not_or.mpr ⟨hsym, fresh _ (mem_compl.mp hb')⟩)
  have bound := hmax _ hw
  rw [card_erase_of_mem hp] at eu
  omega

private lemma count_columns (P : Cell n → Fin n → Prop) [∀ p, DecidablePred (P p)]
    (lower : ∀ c ∈ freeCols T, n - T.card ≤ (T.filter fun p => P p c).card) :
    (freeCols T).card * (n - T.card) ≤
      ∑ p ∈ T, ((freeCols T).filter (P p)).card := by
  calc
    _ = ∑ _c ∈ freeCols T, (n - T.card) := by simp
    _ ≤ ∑ c ∈ freeCols T, ∑ p ∈ T, if P p c then 1 else 0 := by
      refine sum_le_sum fun c hc => ?_
      simpa only [sum_boole, Nat.cast_id] using
        (show n - T.card ≤ (T.filter fun p => P p c).card from lower c hc)
    _ = _ := by rw [sum_comm]; simp only [sum_boole, Nat.cast_id]

private lemma incidence_bounds (h : Matching L T) (lock : Locked L T) :
    (n - T.card) ^ 2 ≤ ∑ p ∈ T, (hits L T p).card ∧
    (n - T.card) ^ 2 ≤ ∑ p ∈ T, (exits L T p).card := by
  have hc : (freeCols T).card = n - T.card := by
    rw [freeCols, card_compl, Fintype.card_fin, card_image_iff.mpr h.2.1]
  have square : (n - T.card) ^ 2 = (freeCols T).card * (n - T.card) := by rw [hc, sq]
  rw [square]
  constructor
  · apply count_columns (fun p c => labelOf L p ∈ (freeRows T).image (fun r => L.mat r c))
    intro c hcol
    let A := (freeRows T).image (fun r => L.mat r c)
    have size : A.card = n - T.card := by
      unfold A
      rw [card_image_of_injective _ (show Function.Injective
        (fun r => L.mat r c) from L.col_injective c), freeRows, card_compl,
        Fintype.card_fin, card_image_iff.mpr h.1]
    have sub : A ⊆ (T.filter fun p => labelOf L p ∈ A).image (labelOf L) := by
      intro s hs
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hs
      obtain ⟨p, hp, he⟩ := mem_image.mp (lock.1 r hr c hcol)
      exact mem_image.mpr ⟨p, mem_filter.mpr ⟨hp, he.symm ▸ hs⟩, he⟩
    exact size ▸ (card_le_card sub).trans card_image_le
  · apply count_columns (fun p c => L.mat p.1 c ∈ unused L T)
    intro c hcol
    have size : (unused L T).card = n - T.card := by
      rw [unused, card_compl, Fintype.card_fin, card_image_iff.mpr h.2.2]
    have sub : unused L T ⊆ (T.filter fun p => L.mat p.1 c ∈ unused L T).image
        (fun p => L.mat p.1 c) := by
      intro s hs
      have bij := (Fintype.bijective_iff_injective_and_card (fun r => L.mat r c)).mpr
        ⟨L.col_injective c, rfl⟩
      obtain ⟨r, rfl⟩ := bij.2 s
      have used : r ∈ T.image Prod.fst := by
        by_contra hr
        exact (mem_compl.mp hs) (lock.1 r (mem_compl.mpr hr) c hcol)
      obtain ⟨p, hp, rfl⟩ := mem_image.mp used
      exact mem_image.mpr ⟨p, mem_filter.mpr ⟨hp, hs⟩, rfl⟩
    exact size ▸ (card_le_card sub).trans card_image_le

private lemma no_exit (lock : Locked L T) {p : Cell n} (hp : p ∈ T)
    (many : 2 ≤ (hits L T p).card) : exits L T p = ∅ := by
  apply eq_empty_of_forall_notMem
  intro b hb
  have small : (hits L T p).card ≤ 1 := card_le_one.mpr fun a ha c hc =>
    (lock.2 p hp a ha b hb).trans (lock.2 p hp c hc b hb).symm
  omega

private lemma deficit_bound (h : Matching L T) (lock : Locked L T)
    (hd : 2 ≤ n - T.card) : 3 * (n - T.card) ≤ n := by
  have hc : (freeCols T).card = n - T.card := by
    rw [freeCols, card_compl, Fintype.card_fin, card_image_iff.mpr h.2.1]
  have each (p : Cell n) (hp : p ∈ T) :
      (hits L T p).card + (exits L T p).card ≤ n - T.card := by
    by_cases ha : 2 ≤ (hits L T p).card
    · rw [no_exit lock hp ha, card_empty, add_zero, ← hc]
      exact card_le_card (filter_subset _ _)
    by_cases hb : 2 ≤ (exits L T p).card
    · have empty : hits L T p = ∅ := by
        apply eq_empty_of_forall_notMem
        intro a ha'
        have small : (exits L T p).card ≤ 1 := card_le_one.mpr fun b h₁ c h₂ =>
          (lock.2 p hp a ha' b h₁).symm.trans (lock.2 p hp a ha' c h₂)
        omega
      rw [empty, card_empty, zero_add, ← hc]
      exact card_le_card (filter_subset _ _)
    omega
  obtain ⟨h₁,h₂⟩ := incidence_bounds h lock
  have total : 2 * (n - T.card) * (n - T.card) ≤ T.card * (n - T.card) := by
    rw [mul_assoc, ← sq, two_mul]
    refine (Nat.add_le_add h₁ h₂).trans ?_
    rw [← sum_add_distrib]
    exact (sum_le_sum each).trans_eq (sum_const_nat (fun _ _ => rfl))
  have := Nat.le_of_mul_le_mul_right total (by omega)
  omega

private lemma near_of_large (h : Matching L T) (large : n - 1 ≤ T.card) :
    ∃ ρ σ, IsNearTransversal L ρ σ := by
  let e := T.equivFin.symm
  let f := fun i : Fin (n - 1) => e (Fin.castLE large i)
  have inj : Function.Injective f := e.injective.comp (Fin.castLE_injective large)
  have project (g : Cell n → Fin n) (hg : Set.InjOn g T) :
      Function.Injective (fun i => g (f i).val) := by
    intro i j he
    exact inj (Subtype.ext (hg (f i).property (f j).property he))
  exact ⟨fun i => (f i).val.1, fun i => (f i).val.2,
    project _ h.1, project _ h.2.1, project _ h.2.2⟩

theorem main : H1 → H2 → OMA.R_LatinSquare_oddOrderLatinSquareTransversal_R2.H1 := by
  classical
  intro rainbow repeated n odd L prim
  let family := univ.filter (Matching L)
  have ne : family.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_univ _, by simp [Matching]⟩⟩
  obtain ⟨T, ht, hm⟩ := exists_max_image family Finset.card ne
  have h := (mem_filter.mp ht).2
  have best : ∀ U, Matching L U → U.card ≤ T.card :=
    fun U hu => hm U (mem_filter.mpr ⟨mem_univ _, hu⟩)
  apply near_of_large h
  by_contra hn
  have hd : 2 ≤ n - T.card := by omega
  have lock := locked_of_max h best
  have bound := deficit_bound h lock hd
  suffices ∃ U, Matching L U ∧ T.card < U.card by
    obtain ⟨U, hu, lt⟩ := this
    exact (best U hu).not_gt lt
  by_cases small : ∀ p ∈ T, (hits L T p).card ≤ 1
  · apply rainbow n odd L prim T h lock hd bound _ small
    calc
      _ ≤ ∑ p ∈ T, (hits L T p).card := (incidence_bounds h lock).1
      _ ≤ ∑ _p ∈ T, 1 := sum_le_sum small
      _ = T.card := by simp
  · push Not at small
    obtain ⟨p, hp, many⟩ := small
    exact repeated n odd L prim T h lock hd bound ⟨p, hp, many, no_exit lock hp many⟩

end OMA.R_LatinSquare_oddOrderLatinSquareTransversal_R2_H1_R1
