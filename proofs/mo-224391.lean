import OMAStatements.S_mo_224391

open OMA.S_mo_224391
open Finset
namespace OMA.Grid224391

abbrev Pair := ℕ × ℕ

def corner (x : Pair) : Pair := ((x.1 + 1) / 2, (x.2 + 1) / 2)
def block (x : Pair) : Pair := (x.1 / 2 + 1, x.2 / 2 + 1)
def tile (p : Pair) : Finset Pair := ({p.1, p.1 + 1} : Finset ℕ) ×ˢ ({p.2, p.2 + 1} : Finset ℕ)

lemma grid_adj {u v : Pair} : grid.Adj u v ↔
    ((u.1 + 1 = v.1 ∨ v.1 + 1 = u.1) ∧ u.2 = v.2) ∨
    (u.1 = v.1 ∧ (u.2 + 1 = v.2 ∨ v.2 + 1 = u.2)) := by
  rcases u with ⟨a,b⟩
  rcases v with ⟨c,d⟩
  simp only [grid, SimpleGraph.fromRel_adj, ne_eq, Prod.mk.injEq]
  omega

lemma block_tile (u : Pair) : block u ∈ tile (corner u) := by
  simp only [tile, corner, block, mem_product, mem_insert, mem_singleton]
  omega

lemma adj_corner {u v : Pair} (h : grid.Adj u v)
    (hne : corner u ≠ corner v) : block u = block v ∧
    ((corner u).1 + 1 = (corner v).1 ∧ (corner u).2 = (corner v).2 ∨
    (corner v).1 + 1 = (corner u).1 ∧ (corner u).2 = (corner v).2 ∨
    (corner u).1 = (corner v).1 ∧ (corner u).2 + 1 = (corner v).2 ∨
    (corner u).1 = (corner v).1 ∧ (corner v).2 + 1 = (corner u).2) := by
  rw [grid_adj] at h
  dsimp [corner, block] at hne ⊢
  simp only [Prod.mk.injEq] at hne ⊢
  rcases h with ⟨h|h, h'⟩ | ⟨h',h|h⟩
  all_goals (simp only [← h', ← h, and_true, true_and] at hne ⊢; omega)

lemma tile_card (p : Pair) : (tile p).card = 4 := by
  rw [tile, card_product]
  have h (x : ℕ) : ({x, x + 1} : Finset ℕ).card = 2 := by
    rw [card_insert_of_notMem, card_singleton]
    simp
  rw [h, h]

lemma tile_overlap (p q : Pair)
    (h : p.1 + 1 = q.1 ∧ p.2 = q.2 ∨ q.1 + 1 = p.1 ∧ p.2 = q.2 ∨
      p.1 = q.1 ∧ p.2 + 1 = q.2 ∨ p.1 = q.1 ∧ q.2 + 1 = p.2) :
    2 ≤ (tile p ∩ tile q).card := by
  have aux (a b : Pair) (x y : Pair) (hn : x ≠ y)
      (hx : x ∈ tile a ∩ tile b) (hy : y ∈ tile a ∩ tile b) :
      2 ≤ (tile a ∩ tile b).card := by
    have hs : ({x, y} : Finset Pair) ⊆ tile a ∩ tile b := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hx
      · rw [mem_singleton.mp hz]; exact hy
    simpa [hn] using card_le_card hs
  rcases h with h | h | h | h
  · apply aux p q (q.1,p.2) (q.1,p.2+1) <;> simp [tile, ← h.1, ← h.2]
  · apply aux p q (p.1,p.2) (p.1,p.2+1) <;> simp [tile, ← h.1, ← h.2]
  · apply aux p q (p.1,q.2) (p.1+1,q.2) <;> simp [tile, ← h.1, ← h.2]
  · apply aux p q (p.1,p.2) (p.1+1,p.2) <;> simp [tile, ← h.1, ← h.2]

lemma walk_exit {V : Type*} {G : SimpleGraph V} {a b : V} (w : G.Walk a b)
    (P : V → Prop) [DecidablePred P] (ha : P a) (hb : ¬ P b) :
    ∃ u v, G.Adj u v ∧ P u ∧ ¬ P v := by
  induction w with
  | nil => exact (hb ha).elim
  | @cons u v t huv w ih =>
    by_cases hv : P v
    · exact ih hv hb
    · exact ⟨u, v, huv, ha, hv⟩

lemma lower {n : ℕ} (hn : 0 < n) (S : Finset Pair) (hs : Admissible n S) :
    6 * n ^ 2 - 2 ≤ S.card := by
  classical
  let C := S.image corner
  let A (D : Finset Pair) := S.filter (fun x => corner x ∈ D)
  let U (D : Finset Pair) := D.biUnion tile
  let good (D : Finset Pair) := D ⊆ C ∧ D.Nonempty ∧
    (U D).card ≤ 2 * D.card + 2 ∧ (A D |>.image block).card + D.card ≤ (A D).card + 1
  obtain ⟨r, hr, _⟩ := hs.2.1 0 0 (by omega) (by omega)
  have hbase : good {corner r} := by
    refine ⟨singleton_subset_iff.mpr (mem_image_of_mem corner hr), singleton_nonempty _, ?_, ?_⟩
    · simp [U, tile_card]
    · simpa using (card_image_le (s := A {corner r}) (f := block))
  obtain ⟨D, hD, hmax⟩ := Finset.exists_max_image (C.powerset.filter good) card
    ⟨{corner r}, mem_filter.mpr ⟨mem_powerset.mpr hbase.1, hbase⟩⟩
  have hd : good D := (mem_filter.mp hD).2
  have hfull : D = C := by
    by_contra hnD
    obtain ⟨q, hq, hqD⟩ := exists_of_ssubset (ssubset_of_subset_of_ne hd.1 hnD)
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hq
    obtain ⟨p, hp⟩ := hd.2.1
    obtain ⟨a, ha, rfl⟩ := mem_image.mp (hd.1 hp)
    obtain ⟨w⟩ := hs.2.2.preconnected ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨u, v, huv, hu, hv⟩ := walk_exit w (fun x => corner x.val ∈ D) hp hqD
    have hne : corner u.val ≠ corner v.val := fun e => hv (e ▸ hu)
    obtain ⟨he, hadj⟩ := adj_corner huv hne
    let E := insert (corner v.val) D
    have hcard : E.card = D.card + 1 := card_insert_of_notMem hv
    have hc : E ⊆ C := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_image_of_mem corner v.property
      · exact hd.1 hx
    have hU : U E = tile (corner v.val) ∪ U D := by simp [U, E]
    have hsmall : 2 ≤ (tile (corner v.val) ∩ U D).card := by
      have hh := tile_overlap _ _ hadj
      rw [inter_comm] at hh
      refine hh.trans (card_le_card ?_)
      exact inter_subset_inter Subset.rfl (fun x hx => mem_biUnion.mpr ⟨_, hu, hx⟩)
    have hUE : (U E).card ≤ 2 * E.card + 2 := by
      have hh := card_union_add_card_inter (tile (corner v.val)) (U D)
      rw [← hU, tile_card] at hh
      have := hd.2.2.1
      omega
    let T := S.filter (fun x => corner x = corner v.val)
    have hAT : A E = A D ∪ T := by
      ext x
      simp only [A, E, T, mem_filter, mem_union, mem_insert]
      tauto
    have hdis : Disjoint (A D) T := by
      rw [disjoint_left]
      intro x hx hy
      apply hv
      have hm := (mem_filter.mp hx).2
      rw [(mem_filter.mp hy).2] at hm
      exact hm
    have hvT : v.val ∈ T := mem_filter.mpr ⟨v.property, rfl⟩
    have huA : u.val ∈ A D := mem_filter.mpr ⟨u.property, hu⟩
    have hinter : 1 ≤ ((A D).image block ∩ T.image block).card := by
      apply Nat.succ_le_of_lt
      rw [card_pos]
      exact ⟨block u.val, mem_inter.mpr ⟨mem_image_of_mem _ huA,
        he.symm ▸ mem_image_of_mem _ hvT⟩⟩
    have hAE : (A E |>.image block).card + E.card ≤ (A E).card + 1 := by
      rw [hAT, image_union, card_union_of_disjoint hdis, hcard]
      have hh := card_union_add_card_inter ((A D).image block) (T.image block)
      have ht := card_image_le (s := T) (f := block)
      have hd' := hd.2.2.2
      omega
    have hegood : good E := ⟨hc, insert_nonempty .., hUE, hAE⟩
    have hle := hmax E (mem_filter.mpr ⟨mem_powerset.mpr hc, hegood⟩)
    omega
  have hAC : A C = S := by
    ext x
    simp only [A, mem_filter]
    exact ⟨And.left, fun hx => ⟨hx, mem_image_of_mem _ hx⟩⟩
  have hB : 4 * n ^ 2 ≤ (S.image block).card := by
    let f (p : Fin (2*n) × Fin (2*n)) : Pair := (p.1.val + 1, p.2.val + 1)
    have hf : Function.Injective f := by
      intro x y h
      simp only [f, Prod.mk.injEq, Nat.add_right_cancel_iff] at h
      exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
    have hsub : univ.image f ⊆ S.image block := by
      intro x hx
      obtain ⟨p, _, rfl⟩ := mem_image.mp hx
      obtain ⟨y, hy, hy₁, hy₂⟩ := hs.2.1 p.1.val p.2.val p.1.isLt p.2.isLt
      exact mem_image.mpr ⟨y, hy, by simp [block, f, hy₁, hy₂]⟩
    have hh := card_le_card hsub
    rw [card_image_of_injective _ hf] at hh
    simp only [card_univ, Fintype.card_prod, Fintype.card_fin] at hh
    have hmul : (2*n)*(2*n) = 4*n^2 := by ring
    rwa [hmul] at hh
  have hsub : S.image block ⊆ U C := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact mem_biUnion.mpr ⟨corner y, mem_image_of_mem _ hy, block_tile y⟩
  have hle := card_le_card hsub
  have h₁ := hd.2.2.1
  have h₂ := hd.2.2.2
  rw [hfull] at h₁ h₂
  rw [hAC] at h₂
  omega

def shift (m : ℕ) : Fin m ↪ ℕ where
  toFun i := i.val + 1
  inj' := by intro a b h; apply Fin.ext; change a.val+1 = b.val+1 at h; omega

def stripe (n k : ℕ) : Fin n ↪ ℕ where
  toFun i := 4*i.val+k
  inj' := by intro a b h; apply Fin.ext; change 4*a.val+k = 4*b.val+k at h; omega

lemma upper {n : ℕ} (hn : 0 < n) :
    ∃ S : Finset Pair, Admissible n S ∧ S.card = 6 * n ^ 2 - 2 := by
  let e := shift (4*n-2)
  let a := stripe n 1
  let b := stripe n 2
  let J := univ.map e
  let A := univ.map a
  let B := univ.map b
  let R := A ∪ B
  let o : ℕ := 1
  have oJ : o ∈ J := mem_map.mpr ⟨⟨0, by omega⟩, mem_univ _, rfl⟩
  have oA : o ∈ A := mem_map.mpr ⟨⟨0, hn⟩, mem_univ _, rfl⟩
  have memJ (x : ℕ) : x ∈ J ↔ 1 ≤ x ∧ x + 2 ≤ 4*n := by
    constructor
    · intro hx
      obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      change 1 ≤ i.val+1 ∧ i.val+1+2 ≤ 4*n
      have := i.isLt
      omega
    · intro hx
      refine mem_map.mpr ⟨⟨x-1, by omega⟩, mem_univ _, ?_⟩
      change x-1+1 = x
      omega
  have AJ : A ⊆ J := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    rw [memJ]
    change 1 ≤ 4*i.val+1 ∧ 4*i.val+1+2 ≤ 4*n
    have := i.isLt
    omega
  have BJ : B ⊆ J := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    rw [memJ]
    change 1 ≤ 4*i.val+2 ∧ 4*i.val+2+2 ≤ 4*n
    have := i.isLt
    omega
  have RJ : R ⊆ J := union_subset AJ BJ
  have hAB : Disjoint A B := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    obtain ⟨j, _, h⟩ := mem_map.mp hy
    change 4*j.val+2 = 4*i.val+1 at h
    omega
  let S : Finset Pair := (A ×ˢ J ∪ B ×ˢ R) ∪ ((J \ R) ×ˢ {o})
  have inA {x y : ℕ} (hx : x ∈ A) (hy : y ∈ J) : (x,y) ∈ S :=
    mem_union_left _ (mem_union_left _ (mem_product.mpr ⟨hx, hy⟩))
  have inB {x y : ℕ} (hx : x ∈ B) (hy : y ∈ R) : (x,y) ∈ S :=
    mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨hx, hy⟩))
  have inV {x : ℕ} (hx : x ∈ J) : (x,o) ∈ S := by
    by_cases ha : x ∈ A
    · exact inA ha oJ
    by_cases hb : x ∈ B
    · exact inB hb (mem_union_left _ oA)
    · exact mem_union_right _ (mem_product.mpr ⟨mem_sdiff.mpr ⟨hx, by simp [R, ha, hb]⟩, mem_singleton_self _⟩)
  refine ⟨S, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro p hp
    have hh : S ⊆ J ×ˢ J := by
      apply union_subset
      · exact union_subset (product_subset_product AJ Subset.rfl) (product_subset_product BJ RJ)
      · exact product_subset_product sdiff_subset (singleton_subset_iff.mpr oJ)
    obtain ⟨hx,hy⟩ := mem_product.mp (hh hp)
    have hx' := ((memJ p.1).mp hx).2
    have hy' := ((memJ p.2).mp hy).2
    omega
  · intro i j hi hj
    have pick (z : ℕ) (hz' : z < 2*n) : ∃ x ∈ R, x / 2 = z := by
      let k : Fin n := ⟨z / 2, by omega⟩
      have ha : a k ∈ A := mem_map.mpr ⟨k, mem_univ _, rfl⟩
      have hb : b k ∈ B := mem_map.mpr ⟨k, mem_univ _, rfl⟩
      by_cases hz : z % 2 = 0
      · refine ⟨a k, mem_union_left _ ha, ?_⟩
        change (4*(z/2)+1)/2 = z
        omega
      · refine ⟨b k, mem_union_right _ hb, ?_⟩
        change (4*(z/2)+2)/2 = z
        omega
    obtain ⟨x, hx, ex⟩ := pick i hi
    obtain ⟨y, hy, ey⟩ := pick j hj
    exact ⟨(x,y), (mem_union.mp hx).elim (fun h => inA h (RJ hy)) (fun h => inB h hy), ex, ey⟩
  · let G := grid.induce (S : Set Pair)
    have line (f : SimpleGraph.pathGraph (4*n-2) →g G)
        (i j : Fin (4*n-2)) : G.Reachable (f i) (f j) :=
      SimpleGraph.Reachable.map f (SimpleGraph.pathGraph_preconnected _ i j)
    let fV : SimpleGraph.pathGraph (4*n-2) →g G :=
      { toFun := fun i => ⟨(e i,o), inV (mem_map.mpr ⟨i, mem_univ _, rfl⟩)⟩
        map_rel' := by
          intro i j hij
          rw [SimpleGraph.pathGraph_adj] at hij
          change grid.Adj (e i,o) (e j,o)
          apply grid_adj.mpr
          left
          refine ⟨?_, rfl⟩
          change (i.val+1)+1 = j.val+1 ∨ (j.val+1)+1 = i.val+1
          omega }
    have vert {x : ℕ} (hx : x ∈ J) : G.Reachable ⟨(x,o), inV hx⟩ ⟨(o,o), inV oJ⟩ := by
      obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      exact line fV i ⟨0, by omega⟩
    have horiz {x y : ℕ} (hx : x ∈ A) (hy : y ∈ J) :
        G.Reachable ⟨(x,y), inA hx hy⟩ ⟨(x,o), inV (AJ hx)⟩ := by
      let fH : SimpleGraph.pathGraph (4*n-2) →g G :=
        { toFun := fun i => ⟨(x,e i), inA hx (mem_map.mpr ⟨i, mem_univ _, rfl⟩)⟩
          map_rel' := by
            intro i j hij
            rw [SimpleGraph.pathGraph_adj] at hij
            change grid.Adj (x,e i) (x,e j)
            apply grid_adj.mpr
            right
            refine ⟨rfl, ?_⟩
            change (i.val+1)+1 = j.val+1 ∨ (j.val+1)+1 = i.val+1
            omega }
      obtain ⟨i, _, rfl⟩ := mem_map.mp hy
      exact line fH i ⟨0, by omega⟩
    have reach (u : (S : Set Pair)) : G.Reachable u ⟨(o,o), inV oJ⟩ := by
      rcases u with ⟨⟨x,y⟩, h⟩
      change (x,y) ∈ S at h
      rcases mem_union.mp h with h | h
      · rcases mem_union.mp h with h | h
        · obtain ⟨hx,hy⟩ := mem_product.mp h
          exact (horiz hx hy).trans (vert (AJ hx))
        · obtain ⟨hx,hy⟩ := mem_product.mp h
          obtain ⟨i, _, rfl⟩ := mem_map.mp hx
          have ha : a i ∈ A := mem_map.mpr ⟨i, mem_univ _, rfl⟩
          have hstep : G.Adj ⟨(b i,y), inB hx hy⟩ ⟨(a i,y), inA ha (RJ hy)⟩ := by
            change grid.Adj (b i,y) (a i,y)
            exact grid_adj.mpr (Or.inl ⟨Or.inr (by rfl), rfl⟩)
          exact hstep.reachable.trans ((horiz ha (RJ hy)).trans (vert (AJ ha)))
      · obtain ⟨hx,hy⟩ := mem_product.mp h
        rw [mem_singleton] at hy
        change y = o at hy
        subst y
        exact vert (mem_sdiff.mp hx).1
    exact { preconnected := fun u v => (reach u).trans (reach v).symm
            nonempty := ⟨⟨(o,o), inV oJ⟩⟩ }
  · have d₁ : Disjoint (A ×ˢ J) (B ×ˢ R) := by
      rw [disjoint_left]
      intro p hp hq
      exact disjoint_left.mp hAB (mem_product.mp hp).1 (mem_product.mp hq).1
    have d₂ : Disjoint (A ×ˢ J ∪ B ×ˢ R) ((J \ R) ×ˢ {o}) := by
      rw [disjoint_left]
      intro p hp hq
      apply (mem_sdiff.mp (mem_product.mp hq).1).2
      exact (mem_union.mp hp).elim (fun h => mem_union_left _ (mem_product.mp h).1)
        (fun h => mem_union_right _ (mem_product.mp h).1)
    have cA : A.card = n := by simp [A]
    have cB : B.card = n := by simp [B]
    have cJ : J.card = 4*n-2 := by simp [J]
    have cR : R.card = 2*n := by
      change (A ∪ B).card = 2*n
      rw [card_union_of_disjoint hAB, cA, cB]
      omega
    have cG : (J \ R).card = 2*n-2 := by rw [card_sdiff_of_subset RJ, cJ, cR]; omega
    change ((A ×ˢ J ∪ B ×ˢ R) ∪ ((J \ R) ×ˢ {o})).card = _
    rw [card_union_of_disjoint d₂, card_union_of_disjoint d₁, card_product, card_product,
      card_product, cA, cB, cJ, cR, cG, card_singleton]
    have h₁ : 4*n-2+2 = 4*n := by omega
    have h₂ : 2*n-2+2 = 2*n := by omega
    have h₃ := congrArg (n * ·) h₁
    rw [Nat.mul_add] at h₃
    have h₄ : n*(4*n) + n*(2*n) = 6*n^2 := by ring
    omega

end OMA.Grid224391

theorem OMA.solution : type_of% @OMA.S_mo_224391.main := by
  intro n hn
  exact ⟨OMA.Grid224391.upper hn, OMA.Grid224391.lower hn⟩
