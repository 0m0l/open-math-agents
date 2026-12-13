import OMAStatements.S_mo_224391

namespace OMA.Shading224391

open Finset SimpleGraph
open OMA.S_mo_224391

private abbrev Cell := ℕ × ℕ

private def original (p : Cell) : Cell := (p.1 / 2 + 1, p.2 / 2 + 1)
private def shifted (p : Cell) : Cell := ((p.1 + 1) / 2, (p.2 + 1) / 2)

private def near (a b : Cell) : Prop :=
  (a.1 + 1 = b.1 ∧ a.2 = b.2) ∨ (b.1 + 1 = a.1 ∧ a.2 = b.2) ∨
  (a.2 + 1 = b.2 ∧ a.1 = b.1) ∨ (b.2 + 1 = a.2 ∧ a.1 = b.1)

private lemma grid_iff {a b : Cell} : grid.Adj a b ↔ near a b := by
  rw [grid, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, (h | h) | (h | h)⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩))
    · exact Or.inl ⟨h.2, h.1⟩
    · exact Or.inr (Or.inr (Or.inr ⟨h.2, h.1.symm⟩))
    · exact Or.inr (Or.inl ⟨h.2, h.1.symm⟩)
  · intro h
    have hne : a ≠ b := by
      intro he
      subst b
      simp [near] at h
    refine ⟨hne, ?_⟩
    rcases h with h | h | h | h
    · exact Or.inl (Or.inr ⟨h.2, h.1⟩)
    · exact Or.inr (Or.inr ⟨h.2.symm, h.1⟩)
    · exact Or.inl (Or.inl ⟨h.2, h.1⟩)
    · exact Or.inr (Or.inl ⟨h.2.symm, h.1⟩)

private lemma grid_blocks {a b : Cell} (h : near a b) :
    (original a = original b ∨ shifted a = shifted b) ∧
    (shifted a = shifted b ∨ near (shifted a) (shifted b)) := by
  simp only [near, original, shifted, Prod.ext_iff] at *
  omega

private def footprint (b : Cell) : Finset Cell :=
  ({b.1, b.1 + 1} : Finset ℕ) ×ˢ ({b.2, b.2 + 1} : Finset ℕ)

private lemma footprint_card (b : Cell) : (footprint b).card = 4 := by
  simp [footprint]

private lemma member_footprint (a : Cell) : original a ∈ footprint (shifted a) := by
  simp only [original, shifted, footprint, mem_product, mem_insert, mem_singleton]
  omega

private lemma footprint_diff {a b : Cell} (h : near a b) :
    (footprint b \ footprint a).card ≤ 2 := by
  have strip (R : Finset Cell) (hs : (footprint b \ footprint a) ⊆ R)
      (hc : R.card = 2) : (footprint b \ footprint a).card ≤ 2 :=
    (card_le_card hs).trans_eq hc
  rcases h with h | h | h | h
  · apply strip (({b.1 + 1} : Finset ℕ) ×ˢ ({b.2, b.2 + 1} : Finset ℕ))
    · intro x hx
      simp only [mem_sdiff, footprint, mem_product, mem_insert, mem_singleton] at hx ⊢
      omega
    · simp only [card_product, card_singleton, card_pair (by omega : b.2 ≠ b.2 + 1), one_mul]
  · apply strip (({b.1} : Finset ℕ) ×ˢ ({b.2, b.2 + 1} : Finset ℕ))
    · intro x hx
      simp only [mem_sdiff, footprint, mem_product, mem_insert, mem_singleton] at hx ⊢
      omega
    · simp only [card_product, card_singleton, card_pair (by omega : b.2 ≠ b.2 + 1), one_mul]
  · apply strip (({b.1, b.1 + 1} : Finset ℕ) ×ˢ ({b.2 + 1} : Finset ℕ))
    · intro x hx
      simp only [mem_sdiff, footprint, mem_product, mem_insert, mem_singleton] at hx ⊢
      omega
    · simp only [card_product, card_singleton, card_pair (by omega : b.1 ≠ b.1 + 1), mul_one]
  · apply strip (({b.1, b.1 + 1} : Finset ℕ) ×ˢ ({b.2} : Finset ℕ))
    · intro x hx
      simp only [mem_sdiff, footprint, mem_product, mem_insert, mem_singleton] at hx ⊢
      omega
    · simp only [card_product, card_singleton, card_pair (by omega : b.1 ≠ b.1 + 1), mul_one]

private lemma connected_fold {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : G.Connected)
    (P : Finset V → Prop) (start : ∀ x : V, P {x})
    (add : ∀ (T : Finset V) (x : V), x ∉ T → (∃ y ∈ T, G.Adj y x) → P T →
      P (insert x T)) : P univ := by
  classical
  let family := (univ : Finset V).powerset.filter (fun T => T.Nonempty ∧ P T)
  let x := Classical.choice hG.nonempty
  have hf : ({x} : Finset V) ∈ family := by simp [family, start]
  obtain ⟨T, hT, hmax⟩ := family.exists_max_image Finset.card ⟨{x}, hf⟩
  have hTP : T.Nonempty ∧ P T := (mem_filter.mp hT).2
  have hfull : T = univ := by
    by_contra hne
    have hx : ∃ a : V, a ∉ T := by
      by_contra! hall
      exact hne (eq_univ_iff_forall.mpr hall)
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hTP.1
    obtain ⟨w⟩ := hG.preconnected b a
    have cross : ∀ {u v : V} (q : G.Walk u v), u ∈ T → v ∉ T →
        ∃ y ∈ T, ∃ x ∉ T, G.Adj y x := by
      intro u v q
      induction q with
      | nil => intro hu hv; exact (hv hu).elim
      | @cons u v z huv _ ih =>
        intro hu hz
        by_cases h : v ∈ T
        · exact ih h hz
        · exact ⟨u, hu, v, h, huv⟩
    obtain ⟨y, hy, x, hx, had⟩ := cross w hb ha
    have hadmit : P (insert x T) := add T x hx ⟨y, hy, had⟩ hTP.2
    have hm : insert x T ∈ family := by simp [family, hadmit]
    have hc := hmax (insert x T) hm
    rw [card_insert_of_notMem hx] at hc
    omega
  exact hfull ▸ hTP.2

private lemma new_image (f : Cell → Cell) (a : Cell) (T : Finset Cell) :
    ((insert a T).image f).card ≤ (T.image f).card + 1 := by
  rw [image_insert]
  by_cases h : f a ∈ T.image f
  · rw [insert_eq_of_mem h]
    omega
  · rw [card_insert_of_notMem h]

private def Unions (T : Finset Cell) : Finset Cell := (T.image shifted).biUnion footprint

private def Small (T : Finset Cell) : Prop :=
  (T.image original).card + (T.image shifted).card ≤ T.card + 1 ∧
  (Unions T).card ≤ 2 * (T.image shifted).card + 2

private lemma small_singleton (a : Cell) : Small {a} := by
  simp [Small, Unions, footprint_card]

private lemma small_insert {a : Cell} {T : Finset Cell} (ha : a ∉ T)
    (hadj : ∃ b ∈ T, grid.Adj b a) (hT : Small T) : Small (insert a T) := by
  obtain ⟨b, hb, hab⟩ := hadj
  obtain ⟨hsame, hnear⟩ := grid_blocks (grid_iff.mp hab)
  refine ⟨?_, ?_⟩
  · rw [card_insert_of_notMem ha]
    rcases hsame with he | he
    · have hi : original a ∈ T.image original := he ▸ mem_image_of_mem original hb
      have hj : ((insert a T).image original).card = (T.image original).card := by
        rw [image_insert, insert_eq_of_mem hi]
      have hk := new_image shifted a T
      rw [hj]
      have := hT.1
      omega
    · have hi : shifted a ∈ T.image shifted := he ▸ mem_image_of_mem shifted hb
      have hj : ((insert a T).image shifted).card = (T.image shifted).card := by
        rw [image_insert, insert_eq_of_mem hi]
      have hk := new_image original a T
      rw [hj]
      have := hT.1
      omega
  · by_cases h : shifted a ∈ T.image shifted
    · have hm : (insert a T).image shifted = T.image shifted := by
        rw [image_insert, insert_eq_of_mem h]
      simpa [Unions, hm] using hT.2
    · have hcard : ((insert a T).image shifted).card = (T.image shifted).card + 1 := by
        rw [image_insert, card_insert_of_notMem h]
      have hIb : shifted b ∈ T.image shifted := mem_image_of_mem shifted hb
      have hn : near (shifted b) (shifted a) :=
        hnear.resolve_left (fun e => h (e ▸ hIb))
      have sub1 : footprint (shifted b) ⊆ Unions T :=
        fun z hz => mem_biUnion.mpr ⟨shifted b, hIb, hz⟩
      have sub2 : footprint (shifted a) \ Unions T ⊆
          footprint (shifted a) \ footprint (shifted b) :=
        fun z hz => mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1, fun hm => (mem_sdiff.mp hz).2 (sub1 hm)⟩
      have hd := (card_le_card sub2).trans (footprint_diff hn)
      have he : Unions (insert a T) = (footprint (shifted a) \ Unions T) ∪ Unions T := by
        change ((insert a T).image shifted).biUnion footprint = _
        rw [image_insert, biUnion_insert]
        change footprint (shifted a) ∪ Unions T = _
        ext z
        simp only [mem_union, mem_sdiff]
        tauto
      rw [he, hcard]
      have hf := card_union_le (footprint (shifted a) \ Unions T) (Unions T)
      have hg := hT.2
      omega

private lemma small_of_connected (S : Finset Cell)
    (hS : (grid.induce (S : Set Cell)).Connected) : Small S := by
  classical
  let f : ↥(S : Set Cell) → Cell := Subtype.val
  have h_inj : Function.Injective f := Subtype.val_injective
  have hu : (univ : Finset ↥(S : Set Cell)).image f = S := by
    ext p
    constructor
    · intro hp
      obtain ⟨u, _, rfl⟩ := mem_image.mp hp
      exact u.property
    · intro hp
      exact mem_image.mpr ⟨⟨p, hp⟩, mem_univ _, rfl⟩
  rw [← hu]
  apply connected_fold (grid.induce (S : Set Cell)) hS (fun T => Small (T.image f))
  · intro a
    simpa using small_singleton (f a)
  · intro T a ha had hT
    obtain ⟨b, hb, had⟩ := had
    rw [image_insert]
    apply small_insert (fun hm => ?_) ⟨f b, mem_image_of_mem f hb, had⟩ hT
    obtain ⟨u, hu, he⟩ := mem_image.mp hm
    exact ha (h_inj he ▸ hu)

theorem lower (n : ℕ) (S : Finset Cell) (hS : Admissible n S) :
    6 * n ^ 2 - 2 ≤ S.card := by
  classical
  let e : Fin (2 * n) × Fin (2 * n) ↪ Cell :=
    ⟨fun p => (p.1.val + 1, p.2.val + 1), by
      intro p q hp
      apply Prod.ext <;> apply Fin.ext
      · have h := congrArg Prod.fst hp
        simpa using h
      · have h := congrArg Prod.snd hp
        simpa using h⟩
  have hg : (univ.map e : Finset Cell) ⊆ S.image original := by
    intro p hp
    obtain ⟨⟨i, j⟩, _, rfl⟩ := mem_map.mp hp
    obtain ⟨a, ha, hi, hj⟩ := hS.2.1 i j i.isLt j.isLt
    refine mem_image.mpr ⟨a, ha, ?_⟩
    change (a.1 / 2 + 1, a.2 / 2 + 1) = (i.val + 1, j.val + 1)
    rw [hi, hj]
  have ha : (2 * n) * (2 * n) ≤ (S.image original).card := by
    simpa using card_le_card hg
  have hfoot : S.image original ⊆ Unions S := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
    exact mem_biUnion.mpr ⟨shifted a, mem_image_of_mem shifted ha, member_footprint a⟩
  have hf := card_le_card hfoot
  obtain ⟨h1, h2⟩ := small_of_connected S hS.2.2
  rw [show (2 * n) * (2 * n) = 4 * n ^ 2 by ring] at ha
  omega


private def rows (n offset : ℕ) : Finset ℕ :=
  (range n).image (fun i => 4 * i + offset)

private lemma mem_rows {n o a : ℕ} : a ∈ rows n o ↔ ∃ i < n, 4 * i + o = a := by
  simp [rows, mem_image]

private lemma rows_card (n o : ℕ) : (rows n o).card = n := by
  have injective : Function.Injective (fun i : ℕ => 4 * i + o) := by
    intro x y h
    change 4 * x + o = 4 * y + o at h
    omega
  unfold rows
  rw [card_image_of_injective _ injective, card_range]

private lemma rows_disjoint (n : ℕ) : Disjoint (rows n 1) (rows n 2) := by
  rw [Finset.disjoint_left]
  intro x h1 h2
  obtain ⟨i, _, h1⟩ := mem_rows.mp h1
  obtain ⟨j, _, h2⟩ := mem_rows.mp h2
  omega

private def limits (n : ℕ) : Finset ℕ := Icc 1 (4 * n - 2)
private def middle (n : ℕ) : Finset ℕ := rows n 1 ∪ rows n 2

private lemma middle_sub (n : ℕ) : middle n ⊆ limits n := by
  intro x hx
  rcases mem_union.mp hx with h | h <;>
    obtain ⟨i, hi, h⟩ := mem_rows.mp h <;>
    exact mem_Icc.mpr ⟨by omega, by omega⟩

private lemma middle_card (n : ℕ) : (middle n).card = 2 * n := by
  rw [middle, card_union_of_disjoint (rows_disjoint n), rows_card, rows_card]
  omega

private def hstripe (n : ℕ) : Finset Cell := limits n ×ˢ rows n 1
private def inner (n : ℕ) : Finset Cell := middle n ×ˢ rows n 2
private def vstripe (n : ℕ) : Finset Cell := {1} ×ˢ (limits n \ middle n)
private def shading (n : ℕ) : Finset Cell := (hstripe n ∪ inner n) ∪ vstripe n

private lemma shading_card (n : ℕ) (hn : 1 ≤ n) : (shading n).card = 6 * n ^ 2 - 2 := by
  have ds : Disjoint (hstripe n) (inner n) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    exact (Finset.disjoint_left.mp (rows_disjoint n)) (mem_product.mp hp).2 (mem_product.mp hq).2
  have dv : Disjoint (hstripe n ∪ inner n) (vstripe n) := by
    rw [Finset.disjoint_left]
    intro p hp hz
    have hno := (mem_sdiff.mp (mem_product.mp hz).2).2
    rcases mem_union.mp hp with ha | hb
    · exact hno (mem_union_left _ (mem_product.mp ha).2)
    · exact hno (mem_union_right _ (mem_product.mp hb).2)
  have hL : (limits n).card = 4 * n - 2 := by simp [limits, Nat.card_Icc]
  rw [shading, card_union_of_disjoint dv, card_union_of_disjoint ds, hstripe, inner, vstripe,
    card_product, card_product, card_product, card_singleton, one_mul,
    card_sdiff_of_subset (middle_sub n), hL, rows_card, rows_card, middle_card]
  have he : 2 * n ≤ 4 * n - 2 := by omega
  have hf : 2 ≤ 4 * n := by omega
  have hz : 2 ≤ 6 * n ^ 2 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    nlinarith
  have hp : 6 * n ^ 2 = (4 * n - 2) * n + (2 * n) * n + 2 * n := by
    zify [hf]
    ring
  omega

private lemma shade_horizontal {n x y : ℕ} (hx : x ∈ limits n) (hy : y ∈ rows n 1) :
    (x, y) ∈ shading n :=
  mem_union_left _ (mem_union_left _ (mem_product.mpr ⟨hx, hy⟩))

private lemma shade_middle {n x y : ℕ} (hx : x ∈ middle n) (hy : y ∈ middle n) :
    (x, y) ∈ shading n := by
  rcases mem_union.mp hy with h | h
  · exact shade_horizontal (middle_sub n hx) h
  · exact mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨hx, h⟩))

private lemma one_middle {n : ℕ} (hn : 1 ≤ n) : 1 ∈ middle n :=
  mem_union_left _ (mem_rows.mpr ⟨0, by omega, by simp⟩)

private lemma shade_vertical {n y : ℕ} (hn : 1 ≤ n) (hy : y ∈ limits n) :
    (1, y) ∈ shading n := by
  by_cases h : y ∈ middle n
  · exact shade_middle (one_middle hn) h
  · exact mem_union_right _ (mem_product.mpr ⟨mem_singleton_self _, mem_sdiff.mpr ⟨hy, h⟩⟩)

private lemma segment (S : Finset Cell) (f : ℕ → Cell) (r : ℕ) (hr : 1 ≤ r)
    (h : ∀ i, 1 ≤ i → i ≤ r → f i ∈ S)
    (step : ∀ i, grid.Adj (f i) (f (i + 1))) :
    (grid.induce (S : Set Cell)).Reachable ⟨f 1, h 1 le_rfl hr⟩ ⟨f r, h r hr le_rfl⟩ := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases he : r = 0
    · subst r
      exact Reachable.refl _
    · have hr' : 1 ≤ r := by omega
      have old := ih hr' (fun i hi hi' => h i hi (by omega))
      exact old.trans (SimpleGraph.Adj.reachable (show
        (grid.induce (S : Set Cell)).Adj ⟨f r, h r hr' (by omega)⟩
          ⟨f (r + 1), h (r + 1) (by omega) le_rfl⟩ from step r))

private lemma shading_connected (n : ℕ) (hn : 1 ≤ n) :
    (grid.induce (shading n : Set Cell)).Connected := by
  classical
  let S := shading n
  let G := grid.induce (S : Set Cell)
  have hone : 1 ∈ limits n := middle_sub n (one_middle hn)
  have root : (1, 1) ∈ S := shade_vertical hn hone
  have column (y : ℕ) (hy : y ∈ limits n) :
      G.Reachable ⟨(1, 1), root⟩ ⟨(1, y), shade_vertical hn hy⟩ := by
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hy
    exact segment S (fun i => (1, i)) y hlo
      (fun i hi hi' => shade_vertical hn (mem_Icc.mpr ⟨hi, hi'.trans hhi⟩))
      (fun _ => grid_iff.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have stripe (x y : ℕ) (hx : x ∈ limits n) (hy : y ∈ rows n 1) :
      G.Reachable ⟨(1, 1), root⟩ ⟨(x, y), shade_horizontal hx hy⟩ := by
    have hyy : y ∈ limits n := middle_sub n (mem_union_left _ hy)
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hx
    exact (column y hyy).trans
      (segment S (fun i => (i, y)) x hlo
        (fun i hi hi' => shade_horizontal (mem_Icc.mpr ⟨hi, hi'.trans hhi⟩) hy)
        (fun _ => grid_iff.mpr (Or.inl ⟨rfl, rfl⟩)))
  apply (connected_iff_exists_forall_reachable (G := G)).mpr
  refine ⟨⟨(1, 1), root⟩, ?_⟩
  rintro ⟨⟨x, y⟩, hp⟩
  change (x, y) ∈ (hstripe n ∪ inner n) ∪ vstripe n at hp
  rcases mem_union.mp hp with hh | hv
  · rcases mem_union.mp hh with h | h
    · obtain ⟨hx, hy⟩ := mem_product.mp h
      exact stripe x y hx hy
    · obtain ⟨hx, hy⟩ := mem_product.mp h
      obtain ⟨j, hj, he⟩ := mem_rows.mp hy
      let z := 4 * j + 1
      have hz : z ∈ rows n 1 := mem_rows.mpr ⟨j, hj, rfl⟩
      exact (stripe x z (middle_sub n hx) hz).trans (SimpleGraph.Adj.reachable (show
        G.Adj ⟨(x, z), shade_horizontal (middle_sub n hx) hz⟩ ⟨(x, y), hp⟩
        from grid_iff.mpr (Or.inr (Or.inr (Or.inl ⟨by dsimp [z]; omega, rfl⟩)))))
  · obtain ⟨hx, hy⟩ := mem_product.mp hv
    have he : x = 1 := mem_singleton.mp hx
    subst x
    exact column y (mem_sdiff.mp hy).1

private lemma select_middle (n i : ℕ) (hi : i < 2 * n) :
    ∃ x ∈ middle n, x / 2 = i := by
  have hd : i / 2 < n := by omega
  by_cases he : i % 2 = 0
  · refine ⟨4 * (i / 2) + 1, mem_union_left _ (mem_rows.mpr ⟨i / 2, hd, rfl⟩), ?_⟩
    omega
  · refine ⟨4 * (i / 2) + 2, mem_union_right _ (mem_rows.mpr ⟨i / 2, hd, rfl⟩), ?_⟩
    omega

theorem upper (n : ℕ) (hn : 1 ≤ n) :
    ∃ S, Admissible n S ∧ S.card = 6 * n ^ 2 - 2 := by
  refine ⟨shading n, ⟨?_, ?_, shading_connected n hn⟩, shading_card n hn⟩
  · rintro ⟨x, y⟩ h
    change (x, y) ∈ (hstripe n ∪ inner n) ∪ vstripe n at h
    have bound {a : ℕ} (ha : a ∈ limits n) : a < 4 * n := by
      have hhi := (mem_Icc.mp ha).2
      omega
    rcases mem_union.mp h with h | h
    · rcases mem_union.mp h with h | h
      · obtain ⟨hx, hy⟩ := mem_product.mp h
        exact ⟨bound hx, bound (middle_sub n (mem_union_left _ hy))⟩
      · obtain ⟨hx, hy⟩ := mem_product.mp h
        exact ⟨bound (middle_sub n hx), bound (middle_sub n (mem_union_right _ hy))⟩
    · obtain ⟨hx, hy⟩ := mem_product.mp h
      have : x = 1 := mem_singleton.mp hx
      exact ⟨by omega, bound (mem_sdiff.mp hy).1⟩
  · intro i j hi hj
    obtain ⟨x, hx, hxe⟩ := select_middle n i hi
    obtain ⟨y, hy, hye⟩ := select_middle n j hj
    exact ⟨(x, y), shade_middle hx hy, hxe, hye⟩

end OMA.Shading224391

theorem OMA.solution : type_of% @OMA.S_mo_224391.main := by
  intro n hn
  exact ⟨OMA.Shading224391.upper n hn, OMA.Shading224391.lower n⟩
