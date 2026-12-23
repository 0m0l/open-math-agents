-- Credit: @longvvy
import OMAStatements.S_oeis_a300001
import Mathlib

namespace OMA.A300001Proof

open OMA.S_oeis_a300001
open scoped Classical

/-! ### Helper definitions for unit cells and basic bounds -/

def cellIn (m u v : ℕ) (down : Bool) : Prop :=
  u + v + (if down then 2 else 1) ≤ m

def cellsFinset (m : ℕ) : Finset (ℕ × ℕ × Bool) :=
  ((Finset.range m ×ˢ Finset.range m) ×ˢ ({false, true} : Finset Bool)).filter
    (fun c => c.1.1 + c.1.2 + (if c.2 then 2 else 1) ≤ m) |>.map
    ⟨fun c => (c.1.1, c.1.2, c.2), fun ⟨⟨a1, a2⟩, a3⟩ ⟨⟨b1, b2⟩, b3⟩ h => by
      simp at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl⟩

lemma mem_cellsFinset {m u v : ℕ} {down : Bool} :
    (u, v, down) ∈ cellsFinset m ↔ cellIn m u v down := by
  simp only [cellsFinset, Finset.mem_map, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range, Finset.mem_insert, Finset.mem_singleton, cellIn]
  constructor
  · rintro ⟨⟨⟨u', v'⟩, d'⟩, ⟨_, hle⟩, h⟩
    cases h
    exact hle
  · intro hle
    refine ⟨((u, v), down), ⟨⟨⟨?_, ?_⟩, ?_⟩, hle⟩, rfl⟩
    · cases down <;> simp at hle ⊢ <;> omega
    · cases down <;> simp at hle ⊢ <;> omega
    · cases down <;> simp

lemma card_cellsFinset (m : ℕ) : (cellsFinset m).card = m ^ 2 := by
  induction m with
  | zero =>
    have : cellsFinset 0 = ∅ := by
      ext ⟨u, v, d⟩
      simp [mem_cellsFinset, cellIn]
      cases d <;> simp
    simp [this]
  | succ m ih =>
    have hsplit : cellsFinset (m + 1) = cellsFinset m ∪
        ((Finset.range (m + 1)).image (fun u => (u, m - u, false)) ∪
         (Finset.range m).image (fun u => (u, m - 1 - u, true))) := by
      ext ⟨u, v, d⟩
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, mem_cellsFinset, cellIn]
      cases d
      · simp
        constructor
        · intro h
          by_cases hm : u + v + 1 ≤ m
          · exact Or.inl hm
          · right; exact ⟨by omega, by omega⟩
        · rintro (h | ⟨h1, rfl⟩) <;> omega
      · simp
        constructor
        · intro h
          by_cases hm : u + v + 2 ≤ m
          · exact Or.inl hm
          · right; exact ⟨by omega, by omega⟩
        · rintro (h | ⟨h1, rfl⟩) <;> omega
    have hdisj1 : Disjoint (cellsFinset m)
        ((Finset.range (m + 1)).image (fun u => (u, m - u, false)) ∪
         (Finset.range m).image (fun u => (u, m - 1 - u, true))) := by
      rw [Finset.disjoint_left]
      intro ⟨u, v, d⟩ h1 h2
      rw [mem_cellsFinset] at h1
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Prod.mk.injEq] at h2
      rcases h2 with ⟨u', hu', rfl, rfl, rfl⟩ | ⟨u', hu', rfl, rfl, rfl⟩ <;>
        simp [cellIn] at h1 <;> omega
    have hdisj2 : Disjoint ((Finset.range (m + 1)).image (fun u => (u, m - u, false)))
        ((Finset.range m).image (fun u => (u, m - 1 - u, true))) := by
      rw [Finset.disjoint_left]
      intro ⟨u, v, d⟩ h1 h2
      simp at h1 h2
      rcases h1 with ⟨_, _, _, _, rfl⟩
      rcases h2 with ⟨_, _, _, _, h⟩
    rw [hsplit, Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2, ih]
    rw [Finset.card_image_of_injective _ (fun a b h => by simp at h; exact h.1),
        Finset.card_image_of_injective _ (fun a b h => by simp at h; exact h.1)]
    simp
    ring

lemma tile_has_cell {t : Tile} {m : ℕ} (hf : t.fits m) :
    ∃ c ∈ cellsFinset m, t.containsCell c.1 c.2.1 c.2.2 := by
  rcases hf with ⟨hs, hfit⟩
  cases hd : t.down
  · refine ⟨(t.i, t.j, false), ?_, ?_⟩
    · rw [mem_cellsFinset, cellIn]; simp [hd] at hfit ⊢; omega
    · simp [Tile.containsCell, hd]; omega
  · refine ⟨(t.i, t.j + t.s - 1, true), ?_, ?_⟩
    · rw [mem_cellsFinset, cellIn]; simp [hd] at hfit ⊢; omega
    · simp [Tile.containsCell, hd]; omega

lemma card_le_sq {sep : Bool} {n m : ℕ} (h : Admits sep n m) : n ≤ m ^ 2 := by
  rcases h with ⟨_, tiles, rfl, hfits, hcov, _⟩
  classical
  have hrep : ∀ t ∈ tiles, ∃ c ∈ cellsFinset m, t.containsCell c.1 c.2.1 c.2.2 :=
    fun t ht => tile_has_cell (hfits t ht)
  choose f hf_mem hf_cont using hrep
  have hinj : Set.InjOn (fun t : Tile => if ht : t ∈ tiles then f t ht else (0, 0, false)) tiles := by
    intro t1 ht1 t2 ht2 heq
    have ht1' : t1 ∈ tiles := ht1
    have ht2' : t2 ∈ tiles := ht2
    simp only [dif_pos ht1', dif_pos ht2'] at heq
    have hc1 := hf_mem t1 ht1'
    rw [mem_cellsFinset, cellIn] at hc1
    obtain ⟨t0, _, huniq⟩ := hcov (f t1 ht1').1 (f t1 ht1').2.1 (f t1 ht1').2.2 hc1
    have e1 := huniq t1 ⟨ht1', hf_cont t1 ht1'⟩
    have e2 := huniq t2 ⟨ht2', by rw [heq]; exact hf_cont t2 ht2'⟩
    exact e1.trans e2.symm
  have hsub : tiles.image (fun t => if ht : t ∈ tiles then f t ht else (0, 0, false)) ⊆
      cellsFinset m := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨t, ht, rfl⟩
    simp only [dif_pos ht]
    exact hf_mem t ht
  calc tiles.card
      = (tiles.image (fun t => if ht : t ∈ tiles then f t ht else (0, 0, false))).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (cellsFinset m).card := Finset.card_le_card hsub
    _ = m ^ 2 := card_cellsFinset m

/-! ### Part 1: Existence of separated dissections for all n ≥ 6 -/

lemma deg_corner_zero_zero {m : ℕ} {tiles : Finset Tile}
    (hm : 0 < m)
    (hfits : ∀ t ∈ tiles, t.fits m)
    (hcov : ∀ u v down, u + v + (if down then 2 else 1) ≤ m →
      ∃! t, t ∈ tiles ∧ t.containsCell u v down) :
    (tiles.filter (fun t => t.isCorner (0, 0))).card = 1 := by
  obtain ⟨t0, ⟨ht0, hc0⟩, huniq⟩ := hcov 0 0 false (by simp; omega)
  have ht0_eq : t0.down = false ∧ t0.i = 0 ∧ t0.j = 0 := by
    have hs := (hfits t0 ht0).1
    cases hd : t0.down <;> simp [Tile.containsCell, hd] at hc0 ⊢ <;> omega
  have hfilt : tiles.filter (fun t => t.isCorner (0, 0)) = {t0} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨ht, hcor⟩
      have hs := (hfits t ht).1
      have hti : t.down = false ∧ t.i = 0 ∧ t.j = 0 := by
        cases hd : t.down <;> simp [Tile.isCorner, hd] at hcor ⊢ <;> omega
      apply huniq t
      refine ⟨ht, ?_⟩
      simp [Tile.containsCell, hti.1, hti.2.1, hti.2.2]
      omega
    · rintro rfl
      exact ⟨ht0, by simp [Tile.isCorner, ht0_eq.1, ht0_eq.2.1, ht0_eq.2.2]⟩
  rw [hfilt, Finset.card_singleton]

lemma deg_corner_m_zero {m : ℕ} {tiles : Finset Tile}
    (hm : 0 < m)
    (hfits : ∀ t ∈ tiles, t.fits m)
    (hcov : ∀ u v down, u + v + (if down then 2 else 1) ≤ m →
      ∃! t, t ∈ tiles ∧ t.containsCell u v down) :
    (tiles.filter (fun t => t.isCorner (m, 0))).card = 1 := by
  obtain ⟨t0, ⟨ht0, hc0⟩, huniq⟩ := hcov (m - 1) 0 false (by simp; omega)
  have ht0_eq : t0.down = false ∧ t0.i + t0.s = m ∧ t0.j = 0 := by
    have hf := hfits t0 ht0
    cases hd : t0.down <;> simp [Tile.fits, Tile.containsCell, hd] at hf hc0 ⊢ <;> omega
  have hfilt : tiles.filter (fun t => t.isCorner (m, 0)) = {t0} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨ht, hcor⟩
      have hf := hfits t ht
      have hti : t.down = false ∧ t.i + t.s = m ∧ t.j = 0 := by
        cases hd : t.down <;> simp [Tile.fits, Tile.isCorner, hd] at hf hcor ⊢ <;> omega
      apply huniq t
      refine ⟨ht, ?_⟩
      simp [Tile.containsCell, hti.1, hti.2.2]
      have hs := hf.1
      omega
    · rintro rfl
      exact ⟨ht0, by simp [Tile.isCorner, ht0_eq.2.1, ht0_eq.2.2]⟩
  rw [hfilt, Finset.card_singleton]

lemma deg_corner_zero_m {m : ℕ} {tiles : Finset Tile}
    (hm : 0 < m)
    (hfits : ∀ t ∈ tiles, t.fits m)
    (hcov : ∀ u v down, u + v + (if down then 2 else 1) ≤ m →
      ∃! t, t ∈ tiles ∧ t.containsCell u v down) :
    (tiles.filter (fun t => t.isCorner (0, m))).card = 1 := by
  obtain ⟨t0, ⟨ht0, hc0⟩, huniq⟩ := hcov 0 (m - 1) false (by simp; omega)
  have ht0_eq : t0.down = false ∧ t0.i = 0 ∧ t0.j + t0.s = m := by
    have hf := hfits t0 ht0
    cases hd : t0.down <;> simp [Tile.fits, Tile.containsCell, hd] at hf hc0 ⊢ <;> omega
  have hfilt : tiles.filter (fun t => t.isCorner (0, m)) = {t0} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨ht, hcor⟩
      have hf := hfits t ht
      have hti : t.down = false ∧ t.i = 0 ∧ t.j + t.s = m := by
        cases hd : t.down <;> simp [Tile.fits, Tile.isCorner, hd] at hf hcor ⊢ <;> omega
      apply huniq t
      refine ⟨ht, ?_⟩
      simp [Tile.containsCell, hti.1, hti.2.1]
      have hs := hf.1
      omega
    · rintro rfl
      exact ⟨ht0, by simp [Tile.isCorner, ht0_eq.2.1, ht0_eq.2.2]⟩
  rw [hfilt, Finset.card_singleton]

lemma outer_fixedX_zero_covered {m : ℕ} {tiles : Finset Tile}
    (hfits : ∀ t ∈ tiles, t.fits m)
    (hcov : ∀ u v down, u + v + (if down then 2 else 1) ≤ m →
      ∃! t, t ∈ tiles ∧ t.containsCell u v down)
    {k : ℕ} (hk : k < m) :
    coveredEdge tiles .fixedX 0 k := by
  obtain ⟨t, ⟨ht, hc⟩, _⟩ := hcov 0 k false (by simp; omega)
  refine ⟨t, ht, ?_⟩
  have hf := hfits t ht
  simp only [Tile.fits, Tile.containsCell, Tile.coversEdge] at hf hc ⊢
  cases hd : t.down <;> simp [hd] at hf hc ⊢ <;> omega

lemma outer_fixedSum_m_covered {m : ℕ} {tiles : Finset Tile}
    (hfits : ∀ t ∈ tiles, t.fits m)
    (hcov : ∀ u v down, u + v + (if down then 2 else 1) ≤ m →
      ∃! t, t ∈ tiles ∧ t.containsCell u v down)
    {k : ℕ} (hk : k < m) :
    coveredEdge tiles .fixedSum m k := by
  obtain ⟨t, ⟨ht, hc⟩, _⟩ := hcov k (m - 1 - k) false (by simp; omega)
  refine ⟨t, ht, ?_⟩
  have hf := hfits t ht
  simp only [Tile.fits, Tile.containsCell, Tile.coversEdge] at hf hc ⊢
  cases hd : t.down <;> simp [hd] at hf hc ⊢ <;> omega

def shiftTile (m : ℕ) (t : Tile) : Tile :=
  ⟨t.down, t.i, t.j + m, t.s⟩

def bottomTiles (m : ℕ) : Finset Tile :=
  {⟨false, 0, 0, m⟩, ⟨false, m, 0, m⟩, ⟨true, 0, 0, m⟩}

lemma admits_true_add_three {n m : ℕ} (h : Admits true n m) :
    Admits true (n + 3) (2 * m) := by
  rcases h with ⟨hm, tiles, hcard, hfits, hcov, hsep⟩
  have hsep' := hsep rfl
  classical
  let top := tiles.image (shiftTile m)
  let bot := bottomTiles m
  let tiles' := top ∪ bot
  have hdisj : Disjoint top bot := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    rcases Finset.mem_image.mp ht1 with ⟨t0, _, rfl⟩
    simp only [bot, bottomTiles, Finset.mem_insert, Finset.mem_singleton] at ht2
    rcases ht2 with h | h | h <;> simp [shiftTile] at h <;> omega
  have htop_card : top.card = n := by
    rw [← hcard]
    exact Finset.card_image_of_injective _ (fun a b hab => by
      cases a; cases b; simp [shiftTile] at hab; rcases hab with ⟨rfl, rfl, hj, rfl⟩; congr)
  have hbot_card : bot.card = 3 := by
    simp only [bot, bottomTiles]
    rw [Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
  refine ⟨by omega, tiles', ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj, htop_card, hbot_card]
  · intro t ht
    rcases Finset.mem_union.mp ht with ht | ht
    · rcases Finset.mem_image.mp ht with ⟨t0, ht0, rfl⟩
      have hf := hfits t0 ht0
      rcases t0 with ⟨d, i, j, s⟩
      cases d <;> simp [Tile.fits, shiftTile] at hf ⊢ <;> omega
    · simp only [bot, bottomTiles, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> simp [Tile.fits] <;> omega
  · intro u v down huv
    by_cases hv : m ≤ v
    · have huv' : u + (v - m) + (if down then 2 else 1) ≤ m := by
        cases down <;> simp at huv ⊢ <;> omega
      obtain ⟨t0, ⟨ht0, hc0⟩, huniq⟩ := hcov u (v - m) down huv'
      refine ⟨shiftTile m t0, ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht0), ?_⟩, ?_⟩
      · rcases t0 with ⟨d, i, j, s⟩
        cases d <;> cases down <;> simp [Tile.containsCell, shiftTile] at hc0 ⊢ <;> omega
      · rintro t ⟨ht, hc⟩
        rcases Finset.mem_union.mp ht with ht | ht
        · rcases Finset.mem_image.mp ht with ⟨t1, ht1, rfl⟩
          have hc1 : t1.containsCell u (v - m) down := by
            rcases t1 with ⟨d, i, j, s⟩
            cases d <;> cases down <;> simp [Tile.containsCell, shiftTile] at hc ⊢ <;> omega
          rw [huniq t1 ⟨ht1, hc1⟩]
        · simp only [bot, bottomTiles, Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl <;>
            (simp only [Tile.containsCell] at hc; cases down <;> simp at hc huv <;> omega)
    · push Not at hv
      have hnot_top : ∀ t ∈ top, ¬ t.containsCell u v down := by
        intro t ht hc
        rcases Finset.mem_image.mp ht with ⟨t0, _, rfl⟩
        simp only [Tile.containsCell, shiftTile] at hc
        omega
      by_cases h1 : u + v + (if down then 2 else 1) ≤ m
      · refine ⟨⟨false, 0, 0, m⟩, ⟨Finset.mem_union_right _ (by simp [bot, bottomTiles]), ?_⟩, ?_⟩
        · simp [Tile.containsCell]; exact h1
        · rintro t ⟨ht, hc⟩
          rcases Finset.mem_union.mp ht with ht | ht
          · exact absurd hc (hnot_top t ht)
          · simp only [bot, bottomTiles, Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl | rfl
            · rfl
            · simp [Tile.containsCell] at hc; cases down <;> simp at hc h1 <;> omega
            · simp [Tile.containsCell] at hc; cases down <;> simp at hc h1 <;> omega
      · by_cases h2 : m ≤ u
        · refine ⟨⟨false, m, 0, m⟩, ⟨Finset.mem_union_right _ (by simp [bot, bottomTiles]), ?_⟩, ?_⟩
          · simp [Tile.containsCell]; exact ⟨h2, by cases down <;> simp at huv ⊢ <;> omega⟩
          · rintro t ⟨ht, hc⟩
            rcases Finset.mem_union.mp ht with ht | ht
            · exact absurd hc (hnot_top t ht)
            · simp only [bot, bottomTiles, Finset.mem_insert, Finset.mem_singleton] at ht
              rcases ht with rfl | rfl | rfl
              · simp [Tile.containsCell] at hc; exact absurd hc h1
              · rfl
              · simp [Tile.containsCell] at hc; omega
        · refine ⟨⟨true, 0, 0, m⟩, ⟨Finset.mem_union_right _ (by simp [bot, bottomTiles]), ?_⟩, ?_⟩
          · simp [Tile.containsCell]; cases down <;> simp at h1 ⊢ <;> omega
          · rintro t ⟨ht, hc⟩
            rcases Finset.mem_union.mp ht with ht | ht
            · exact absurd hc (hnot_top t ht)
            · simp only [bot, bottomTiles, Finset.mem_insert, Finset.mem_singleton] at ht
              rcases ht with rfl | rfl | rfl
              · simp [Tile.containsCell] at hc; exact absurd hc h1
              · simp [Tile.containsCell] at hc; omega
              · rfl
  · intro _
    rcases hsep' with ⟨hdeg, hint⟩
    refine ⟨?_, ?_⟩
    · intro ⟨x, y⟩
      have hcard_union : (tiles'.filter (fun t => t.isCorner (x, y))).card =
          (top.filter (fun t => t.isCorner (x, y))).card +
          (bot.filter (fun t => t.isCorner (x, y))).card := by
        rw [Finset.filter_union, Finset.card_union_of_disjoint]
        exact Finset.disjoint_filter_filter hdisj
      have htop_le : (top.filter (fun t => t.isCorner (x, y))).card =
          if m ≤ y then (tiles.filter (fun t => t.isCorner (x, y - m))).card else 0 := by
        by_cases hy : m ≤ y
        · rw [if_pos hy]
          have : top.filter (fun t => t.isCorner (x, y)) =
              (tiles.filter (fun t => t.isCorner (x, y - m))).image (shiftTile m) := by
            ext t
            simp only [top, Finset.mem_filter, Finset.mem_image]
            constructor
            · rintro ⟨⟨t0, ht0, rfl⟩, hc⟩
              refine ⟨t0, ⟨ht0, ?_⟩, rfl⟩
              rcases t0 with ⟨d, i, j, s⟩
              cases d <;> simp [Tile.isCorner, shiftTile] at hc ⊢ <;> omega
            · rintro ⟨t0, ⟨ht0, hc⟩, rfl⟩
              refine ⟨⟨t0, ht0, rfl⟩, ?_⟩
              rcases t0 with ⟨d, i, j, s⟩
              cases d <;> simp [Tile.isCorner, shiftTile] at hc ⊢ <;> omega
          rw [this]
          exact Finset.card_image_of_injective _ (fun a b hab => by
            cases a; cases b; simp [shiftTile] at hab; rcases hab with ⟨rfl, rfl, hj, rfl⟩; congr)
        · rw [if_neg hy]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro t ht hc
          rcases Finset.mem_image.mp ht with ⟨t0, _, rfl⟩
          rcases t0 with ⟨d, i, j, s⟩
          cases d <;> simp [Tile.isCorner, shiftTile] at hc <;> omega
      rw [hcard_union, htop_le]
      by_cases hy : y < m
      · rw [if_neg (by omega)]
        have : (bot.filter (fun t => t.isCorner (x, y))).card ≤ bot.card :=
          Finset.card_filter_le _ _
        omega
      · by_cases hym : y = m
        · subst y
          rw [if_pos (le_refl _), Nat.sub_self]
          by_cases hx0 : x = 0
          · subst x
            have h1 := deg_corner_zero_zero hm hfits hcov
            have h2 : (bot.filter (fun t => t.isCorner (0, m))).card ≤ 3 :=
              (Finset.card_filter_le _ _).trans (by omega)
            have h1' : (tiles.filter (fun t => t.isCorner (0, 0))).card = 1 := by
              convert h1
            omega
          · by_cases hxm : x = m
            · subst x
              have h1 := deg_corner_m_zero hm hfits hcov
              have h2 : (bot.filter (fun t => t.isCorner (m, m))).card ≤ 3 :=
                (Finset.card_filter_le _ _).trans (by omega)
              have h1' : (tiles.filter (fun t => t.isCorner (m, 0))).card = 1 := by
                convert h1
              omega
            · have hbot0 : (bot.filter (fun t => t.isCorner (x, m))).card = 0 := by
                rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro t ht hc
                simp only [bot, bottomTiles, Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl | rfl <;>
                  (simp [Tile.isCorner] at hc; omega)
              have hdeg0 := hdeg (x, 0)
              have hdeg0' : (tiles.filter (fun t => t.isCorner (x, 0))).card < 6 := by
                convert hdeg0
              omega
        · rw [if_pos (by omega)]
          have hbot0 : (bot.filter (fun t => t.isCorner (x, y))).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro t ht hc
            simp only [bot, bottomTiles, Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl | rfl <;>
              (simp [Tile.isCorner] at hc; omega)
          have hdeg0 := hdeg (x, y - m)
          have hdeg0' : (tiles.filter (fun t => t.isCorner (x, y - m))).card < 6 := by
            convert hdeg0
          omega
    · intro axis line a b k hak hkb ha hb
      have hcov_split : ∀ ax l q, coveredEdge tiles' ax l q ↔
          (∃ t ∈ tiles, (shiftTile m t).coversEdge ax l q) ∨
          (∃ t ∈ bot, t.coversEdge ax l q) := by
        intro ax l q
        simp only [coveredEdge, tiles', top, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨t, ⟨t0, ht0, rfl⟩ | ht, hc⟩
          · exact Or.inl ⟨t0, ht0, hc⟩
          · exact Or.inr ⟨t, ht, hc⟩
        · rintro (⟨t0, ht0, hc⟩ | ⟨t, ht, hc⟩)
          · exact ⟨shiftTile m t0, Or.inl ⟨t0, ht0, rfl⟩, hc⟩
          · exact ⟨t, Or.inr ht, hc⟩
      rw [hcov_split] at ha hb ⊢
      cases axis
      · -- fixedX
        have hbot_x : ∀ l q, (∃ t ∈ bot, t.coversEdge .fixedX l q) ↔ (l = 0 ∨ l = m) ∧ q < m := by
          intro l q
          simp [bot, bottomTiles, Tile.coversEdge]
          omega
        have htop_x : ∀ l q, (∃ t ∈ tiles, (shiftTile m t).coversEdge .fixedX l q) ↔
            m ≤ q ∧ coveredEdge tiles .fixedX l (q - m) := by
          intro l q
          simp only [coveredEdge, shiftTile, Tile.coversEdge]
          constructor
          · rintro ⟨t, ht, hl, h1, h2⟩
            exact ⟨by omega, t, ht, hl, by omega, by omega⟩
          · rintro ⟨hq, t, ht, hl, h1, h2⟩
            exact ⟨t, ht, hl, by omega, by omega⟩
        have htop_x_lt : ∀ l q, (∃ t ∈ tiles, (shiftTile m t).coversEdge .fixedX l q) → l < m ∧ q < 2 * m := by
          rintro l q ⟨t, ht, hl, h1, h2⟩
          have hf := hfits t ht
          rcases t with ⟨d, i, j, s⟩
          cases d <;> simp [Tile.fits, shiftTile] at hf hl h1 h2 <;> omega
        rw [hbot_x] at ha hb ⊢
        by_cases hl0 : line = 0
        · subst line
          have hbk : b < 2 * m := by
            rcases hb with hb | hb
            · exact (htop_x_lt 0 b hb).2
            · omega
          by_cases hkm : k < m
          · exact Or.inr ⟨Or.inl rfl, hkm⟩
          · left
            rw [htop_x]
            exact ⟨by omega, outer_fixedX_zero_covered hfits hcov (by omega)⟩
        · by_cases hlm : line = m
          · subst line
            have hnb : ¬ ∃ t ∈ tiles, (shiftTile m t).coversEdge .fixedX m b :=
              fun h => by have := (htop_x_lt m b h).1; omega
            rcases hb with hb | ⟨_, hbm⟩
            · exact absurd hb hnb
            · exact Or.inr ⟨Or.inr rfl, by omega⟩
          · have hna : ¬ ((line = 0 ∨ line = m) ∧ a < m) := by omega
            have hnb : ¬ ((line = 0 ∨ line = m) ∧ b < m) := by omega
            have ha' := ha.resolve_right hna
            have hb' := hb.resolve_right hnb
            rw [htop_x] at ha' hb'
            left
            rw [htop_x]
            exact ⟨by omega, hint .fixedX line (a - m) (b - m) (k - m) (by omega) (by omega) ha'.2 hb'.2⟩
      · -- fixedY
        have hbot_y : ∀ l q, (∃ t ∈ bot, t.coversEdge .fixedY l q) ↔
            (l = 0 ∧ q < 2 * m) ∨ (l = m ∧ q < m) := by
          intro l q
          simp [bot, bottomTiles, Tile.coversEdge]
          omega
        have htop_y : ∀ l q, (∃ t ∈ tiles, (shiftTile m t).coversEdge .fixedY l q) ↔
            m ≤ l ∧ coveredEdge tiles .fixedY (l - m) q := by
          intro l q
          simp only [coveredEdge, shiftTile, Tile.coversEdge]
          constructor
          · rintro ⟨t, ht, hl, h1, h2⟩
            cases hd : t.down <;> simp [hd] at hl
            · exact ⟨by omega, t, ht, by simp [hd]; omega, h1, h2⟩
            · exact ⟨by omega, t, ht, by simp [hd]; omega, h1, h2⟩
          · rintro ⟨hl, t, ht, hl', h1, h2⟩
            cases hd : t.down <;> simp [hd] at hl'
            · exact ⟨t, ht, by simp [hd]; omega, h1, h2⟩
            · exact ⟨t, ht, by simp [hd]; omega, h1, h2⟩
        have htop_y_q : ∀ l q, (∃ t ∈ tiles, (shiftTile m t).coversEdge .fixedY l q) → q < m := by
          rintro l q ⟨t, ht, hl, h1, h2⟩
          have hf := hfits t ht
          rcases t with ⟨d, i, j, s⟩
          cases d <;> simp [Tile.fits, shiftTile] at hf hl h1 h2 <;> omega
        rw [hbot_y] at ha hb ⊢
        by_cases hl0 : line = 0
        · subst line
          have hna : ¬ ∃ t ∈ tiles, (shiftTile m t).coversEdge .fixedY 0 b := by
            rw [htop_y]; omega
          rcases hb with hb | (⟨_, hbm⟩ | ⟨h0m, _⟩)
          · exact absurd hb hna
          · exact Or.inr (Or.inl ⟨rfl, by omega⟩)
          · omega
        · by_cases hlm : line = m
          · subst line
            have hbm : b < m := by
              rcases hb with hb | (⟨h0, _⟩ | ⟨_, hbm⟩)
              · exact htop_y_q m b hb
              · omega
              · exact hbm
            exact Or.inr (Or.inr ⟨rfl, by omega⟩)
          · have hna : ¬ ((line = 0 ∧ a < 2 * m) ∨ (line = m ∧ a < m)) := by omega
            have hnb : ¬ ((line = 0 ∧ b < 2 * m) ∨ (line = m ∧ b < m)) := by omega
            have ha' := ha.resolve_right hna
            have hb' := hb.resolve_right hnb
            rw [htop_y] at ha' hb'
            left
            rw [htop_y]
            exact ⟨ha'.1, hint .fixedY (line - m) a b k hak hkb ha'.2 hb'.2⟩
      · -- fixedSum
        have hbot_s : ∀ l q, (∃ t ∈ bot, t.coversEdge .fixedSum l q) ↔
            (l = m ∧ q < m) ∨ (l = 2 * m ∧ m ≤ q ∧ q < 2 * m) := by
          intro l q
          simp [bot, bottomTiles, Tile.coversEdge]
          omega
        have htop_s : ∀ l q, (∃ t ∈ tiles, (shiftTile m t).coversEdge .fixedSum l q) ↔
            m < l ∧ coveredEdge tiles .fixedSum (l - m) q := by
          intro l q
          simp only [coveredEdge, shiftTile, Tile.coversEdge]
          constructor
          · rintro ⟨t, ht, hl, h1, h2⟩
            have hs := (hfits t ht).1
            exact ⟨by omega, t, ht, by omega, h1, h2⟩
          · rintro ⟨hl, t, ht, hl', h1, h2⟩
            exact ⟨t, ht, by omega, h1, h2⟩
        have htop_s_q : ∀ l q, (∃ t ∈ tiles, (shiftTile m t).coversEdge .fixedSum l q) → q < m := by
          rintro l q ⟨t, ht, hl, h1, h2⟩
          have hf := hfits t ht
          rcases t with ⟨d, i, j, s⟩
          cases d <;> simp [Tile.fits, shiftTile] at hf hl h1 h2 <;> omega
        rw [hbot_s] at ha hb ⊢
        by_cases hlm : line = m
        · subst line
          have hnb : ¬ ∃ t ∈ tiles, (shiftTile m t).coversEdge .fixedSum m b := by
            rw [htop_s]; omega
          rcases hb with hb | (⟨_, hbm⟩ | ⟨h2, _⟩)
          · exact absurd hb hnb
          · exact Or.inr (Or.inl ⟨rfl, by omega⟩)
          · omega
        · by_cases hl2m : line = 2 * m
          · subst line
            have hb2m : b < 2 * m := by
              rcases hb with hb | (⟨h1, _⟩ | ⟨_, _, h2⟩)
              · have := htop_s_q (2 * m) b hb; omega
              · omega
              · exact h2
            by_cases hkm : k < m
            · left
              rw [htop_s]
              refine ⟨by omega, ?_⟩
              rw [show 2 * m - m = m by omega]
              exact outer_fixedSum_m_covered hfits hcov hkm
            · exact Or.inr (Or.inr ⟨rfl, by omega, by omega⟩)
          · have hna : ¬ ((line = m ∧ a < m) ∨ (line = 2 * m ∧ m ≤ a ∧ a < 2 * m)) := by omega
            have hnb : ¬ ((line = m ∧ b < m) ∨ (line = 2 * m ∧ m ≤ b ∧ b < 2 * m)) := by omega
            have ha' := ha.resolve_right hna
            have hb' := hb.resolve_right hnb
            rw [htop_s] at ha' hb'
            left
            rw [htop_s]
            exact ⟨ha'.1, hint .fixedSum (line - m) a b k hak hkb ha'.2 hb'.2⟩

lemma admits_true_two_mul {m : ℕ} (hm : 2 ≤ m) : Admits true (2 * m) m := by
  classical
  let topT : Tile := ⟨false, 0, 1, m - 1⟩
  let upRow : Finset Tile := (Finset.range m).image (fun u => ⟨false, u, 0, 1⟩)
  let dnRow : Finset Tile := (Finset.range (m - 1)).image (fun u => ⟨true, u, 0, 1⟩)
  let tiles : Finset Tile := insert topT (upRow ∪ dnRow)
  have hdisj_ud : Disjoint upRow dnRow := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    rcases Finset.mem_image.mp h1 with ⟨u1, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨u2, _, h⟩
    cases h
  have hnot_top : topT ∉ upRow ∪ dnRow := by
    intro h
    rcases Finset.mem_union.mp h with h | h <;>
    · rcases Finset.mem_image.mp h with ⟨u, _, h⟩
      simp [topT] at h
  have hcard : tiles.card = 2 * m := by
    rw [Finset.card_insert_of_notMem hnot_top, Finset.card_union_of_disjoint hdisj_ud]
    rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h),
        Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
    simp; omega
  refine ⟨by omega, tiles, hcard, ?_, ?_, ?_⟩
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · simp [topT, Tile.fits]; omega
    · rcases Finset.mem_union.mp ht with ht | ht
      · rcases Finset.mem_image.mp ht with ⟨u, hu, rfl⟩
        rw [Finset.mem_range] at hu
        simp [Tile.fits]; omega
      · rcases Finset.mem_image.mp ht with ⟨u, hu, rfl⟩
        rw [Finset.mem_range] at hu
        simp [Tile.fits]; omega
  · intro u v down huv
    by_cases hv : v = 0
    · subst hv
      cases down
      · refine ⟨⟨false, u, 0, 1⟩, ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by simp at huv; omega)))),
            by simp [Tile.containsCell]⟩, ?_⟩
        rintro t ⟨ht, hc⟩
        rcases Finset.mem_insert.mp ht with rfl | ht
        · simp [topT, Tile.containsCell] at hc
        · rcases Finset.mem_union.mp ht with ht | ht
          · rcases Finset.mem_image.mp ht with ⟨u', _, rfl⟩
            simp [Tile.containsCell] at hc; congr; omega
          · rcases Finset.mem_image.mp ht with ⟨u', _, rfl⟩
            simp [Tile.containsCell] at hc; omega
      · refine ⟨⟨true, u, 0, 1⟩, ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by simp at huv; omega)))),
            by simp [Tile.containsCell]⟩, ?_⟩
        rintro t ⟨ht, hc⟩
        rcases Finset.mem_insert.mp ht with rfl | ht
        · simp [topT, Tile.containsCell] at hc
        · rcases Finset.mem_union.mp ht with ht | ht
          · rcases Finset.mem_image.mp ht with ⟨u', _, rfl⟩
            simp [Tile.containsCell] at hc; omega
          · rcases Finset.mem_image.mp ht with ⟨u', _, rfl⟩
            simp [Tile.containsCell] at hc; congr; omega
    · refine ⟨topT, ⟨Finset.mem_insert_self _ _, ?_⟩, ?_⟩
      · simp [topT, Tile.containsCell]
        cases down <;> simp at huv ⊢ <;> omega
      · rintro t ⟨ht, hc⟩
        rcases Finset.mem_insert.mp ht with rfl | ht
        · rfl
        · rcases Finset.mem_union.mp ht with ht | ht
          · rcases Finset.mem_image.mp ht with ⟨u', _, rfl⟩
            simp [Tile.containsCell] at hc; cases down <;> simp at hc <;> omega
          · rcases Finset.mem_image.mp ht with ⟨u', _, rfl⟩
            simp [Tile.containsCell] at hc; omega
  · intro _
    refine ⟨?_, ?_⟩
    · intro ⟨x, y⟩
      have hsub : tiles.filter (fun t => t.isCorner (x, y)) ⊆
          ({topT, ⟨false, x, 0, 1⟩, ⟨false, x - 1, 0, 1⟩, ⟨true, x, 0, 1⟩, ⟨true, x - 1, 0, 1⟩} : Finset Tile) := by
        intro t ht
        rw [Finset.mem_filter] at ht
        rcases ht with ⟨ht, hcor⟩
        rcases Finset.mem_insert.mp ht with rfl | ht
        · simp
        · rcases Finset.mem_union.mp ht with ht | ht
          · rcases Finset.mem_image.mp ht with ⟨u, _, rfl⟩
            simp only [Tile.isCorner, Prod.mk.injEq] at hcor
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases hcor with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
            · right; right; left; simp
            · right; left; rfl
            · right; left; rfl
          · rcases Finset.mem_image.mp ht with ⟨u, _, rfl⟩
            simp only [Tile.isCorner, Prod.mk.injEq] at hcor
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases hcor with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
            · right; right; right; right; simp
            · right; right; right; left; rfl
            · right; right; right; right; simp
      calc (tiles.filter (fun t => t.isCorner (x, y))).card
          ≤ ({topT, ⟨false, x, 0, 1⟩, ⟨false, x - 1, 0, 1⟩,
              ⟨true, x, 0, 1⟩, ⟨true, x - 1, 0, 1⟩} : Finset Tile).card := Finset.card_le_card hsub
        _ ≤ 5 := by
            refine (Finset.card_insert_le _ _).trans ?_
            refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
            refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
            refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
            simp
        _ < 6 := by omega
    · intro axis line a b k hak hkb ha hb
      have hcov_char : ∀ ax l q, coveredEdge tiles ax l q ↔
          topT.coversEdge ax l q ∨
          (∃ u < m, (⟨false, u, 0, 1⟩ : Tile).coversEdge ax l q) ∨
          (∃ u < m - 1, (⟨true, u, 0, 1⟩ : Tile).coversEdge ax l q) := by
        intro ax l q
        simp only [coveredEdge, tiles, upRow, dnRow, Finset.mem_insert, Finset.mem_union,
          Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨t, rfl | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩, hc⟩
          · exact Or.inl hc
          · exact Or.inr (Or.inl ⟨u, hu, hc⟩)
          · exact Or.inr (Or.inr ⟨u, hu, hc⟩)
        · rintro (hc | ⟨u, hu, hc⟩ | ⟨u, hu, hc⟩)
          · exact ⟨topT, Or.inl rfl, hc⟩
          · exact ⟨⟨false, u, 0, 1⟩, Or.inr (Or.inl ⟨u, hu, rfl⟩), hc⟩
          · exact ⟨⟨true, u, 0, 1⟩, Or.inr (Or.inr ⟨u, hu, rfl⟩), hc⟩
      rw [hcov_char] at ha hb ⊢
      cases axis
      · -- fixedX
        have hfx : ∀ l q, (topT.coversEdge .fixedX l q ∨
            (∃ u < m, (⟨false, u, 0, 1⟩ : Tile).coversEdge .fixedX l q) ∨
            (∃ u < m - 1, (⟨true, u, 0, 1⟩ : Tile).coversEdge .fixedX l q)) ↔
            (l = 0 ∧ q < m) ∨ (0 < l ∧ l < m ∧ q = 0) := by
          intro l q
          simp only [topT, Tile.coversEdge, Bool.false_eq_true, ↓reduceIte, zero_add]
          constructor
          · rintro (⟨rfl, h1, h2⟩ | ⟨u, hu, hl, h1, h2⟩ | ⟨u, hu, hl, h1, h2⟩)
            · left; omega
            · by_cases hu0 : u = 0
              · left; omega
              · right; omega
            · right; omega
          · rintro (⟨rfl, hq⟩ | ⟨h1, h2, rfl⟩)
            · by_cases hq0 : q = 0
              · right; left; exact ⟨0, by omega, rfl, by omega, by omega⟩
              · left; exact ⟨rfl, by omega, by omega⟩
            · right; left; exact ⟨l, h2, rfl, by omega, by omega⟩
        rw [hfx] at ha hb ⊢
        omega
      · -- fixedY
        have hfy : ∀ l q, (topT.coversEdge .fixedY l q ∨
            (∃ u < m, (⟨false, u, 0, 1⟩ : Tile).coversEdge .fixedY l q) ∨
            (∃ u < m - 1, (⟨true, u, 0, 1⟩ : Tile).coversEdge .fixedY l q)) ↔
            (l = 0 ∧ q < m) ∨ (l = 1 ∧ q < m - 1) := by
          intro l q
          simp only [topT, Tile.coversEdge, Bool.false_eq_true, ↓reduceIte, zero_add]
          constructor
          · rintro (⟨rfl, h1, h2⟩ | ⟨u, hu, rfl, h1, h2⟩ | ⟨u, hu, rfl, h1, h2⟩)
            · right; exact ⟨rfl, by omega⟩
            · left; exact ⟨rfl, by omega⟩
            · right; exact ⟨rfl, by omega⟩
          · rintro (⟨rfl, hq⟩ | ⟨rfl, hq⟩)
            · right; left; exact ⟨q, hq, rfl, by omega, by omega⟩
            · left; exact ⟨rfl, by omega, by omega⟩
        rw [hfy] at ha hb ⊢
        omega
      · -- fixedSum
        have hfs : ∀ l q, (topT.coversEdge .fixedSum l q ∨
            (∃ u < m, (⟨false, u, 0, 1⟩ : Tile).coversEdge .fixedSum l q) ∨
            (∃ u < m - 1, (⟨true, u, 0, 1⟩ : Tile).coversEdge .fixedSum l q)) ↔
            (l = m ∧ q < m) ∨ (1 ≤ l ∧ l < m ∧ q = l - 1) := by
          intro l q
          simp only [topT, Tile.coversEdge, zero_add]
          constructor
          · rintro (⟨hl, h1, h2⟩ | ⟨u, hu, hl, h1, h2⟩ | ⟨u, hu, hl, h1, h2⟩)
            · left; omega
            · by_cases hum : u + 1 = m
              · left; omega
              · right; omega
            · right; omega
          · rintro (⟨hl, hq⟩ | ⟨h1, h2, hq⟩)
            · by_cases hqm : q < m - 1
              · left; exact ⟨by omega, by omega, by omega⟩
              · right; left; exact ⟨m - 1, by omega, by omega, by omega, by omega⟩
            · right; left; exact ⟨l - 1, by omega, by omega, by omega, by omega⟩
        rw [hfs] at ha hb ⊢
        omega

lemma exists_admits_true : ∀ n : ℕ, 6 ≤ n → ∃ m : ℕ, Admits true n m := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h6 : n = 6
    · subst h6; exact ⟨3, admits_true_two_mul (by omega)⟩
    · by_cases h7 : n = 7
      · subst h7
        have h4 : Admits true 4 2 := admits_true_two_mul (by omega)
        exact ⟨4, admits_true_add_three h4⟩
      · by_cases h8 : n = 8
        · subst h8; exact ⟨4, admits_true_two_mul (by omega)⟩
        · obtain ⟨m, hm⟩ := ih (n - 3) (by omega) (by omega)
          have h3 := admits_true_add_three hm
          rw [show n - 3 + 3 = n by omega] at h3
          exact ⟨2 * m, h3⟩

/-! ### Part 2: 120-degree rotation symmetry and upper bound n ≤ 3 * m - 4 -/

def rotTile (m : ℕ) (t : Tile) : Tile :=
  ⟨t.down, m - t.i - t.j - (if t.down then 2 * t.s else t.s), t.i, t.s⟩

lemma rotTile_fits {m : ℕ} {t : Tile} (hf : t.fits m) : (rotTile m t).fits m := by
  rcases t with ⟨d, i, j, s⟩
  rcases hf with ⟨hs, hfit⟩
  cases d <;> simp [Tile.fits, rotTile] at hs hfit ⊢ <;> omega

lemma rotTile_three {m : ℕ} {t : Tile} (hf : t.fits m) :
    rotTile m (rotTile m (rotTile m t)) = t := by
  rcases t with ⟨d, i, j, s⟩
  rcases hf with ⟨hs, hfit⟩
  cases d <;> simp [rotTile] at hfit ⊢ <;> omega

lemma rotTile_inj {m : ℕ} {t1 t2 : Tile} (h1 : t1.fits m) (h2 : t2.fits m)
    (heq : rotTile m t1 = rotTile m t2) : t1 = t2 := by
  have h3 := congrArg (fun t => rotTile m (rotTile m t)) heq
  rw [rotTile_three h1, rotTile_three h2] at h3
  exact h3

lemma rotTile_containsCell {m u v : ℕ} {down : Bool} {t : Tile}
    (hf : t.fits m) (huv : u + v + (if down then 2 else 1) ≤ m) :
    (rotTile m t).containsCell (m - u - v - (if down then 2 else 1)) u down ↔
      t.containsCell u v down := by
  rcases t with ⟨d, i, j, s⟩
  rcases hf with ⟨hs, hfit⟩
  cases d <;> cases down <;> simp [Tile.containsCell, rotTile] at hfit huv ⊢ <;> omega

lemma rotTile_isCorner {m x y : ℕ} {t : Tile} (hf : t.fits m) (hxy : x + y ≤ m) :
    (rotTile m t).isCorner (m - x - y, x) ↔ t.isCorner (x, y) := by
  rcases t with ⟨d, i, j, s⟩
  rcases hf with ⟨hs, hfit⟩
  cases d <;> simp [Tile.isCorner, rotTile] at hfit ⊢ <;> omega

lemma rotTile_covers_fixedX {m line k : ℕ} {t : Tile} (hf : t.fits m) :
    t.coversEdge .fixedX line k ↔
      line + k < m ∧ (rotTile m t).coversEdge .fixedY line (m - line - 1 - k) := by
  rcases t with ⟨d, i, j, s⟩
  rcases hf with ⟨hs, hfit⟩
  cases d <;> simp [Tile.coversEdge, rotTile] at hfit ⊢ <;> omega

lemma rotTile_covers_fixedY {m line k : ℕ} {t : Tile} (hf : t.fits m) :
    t.coversEdge .fixedY line k ↔
      line + k < m ∧ (rotTile m t).coversEdge .fixedSum (m - line) (m - line - 1 - k) := by
  rcases t with ⟨d, i, j, s⟩
  rcases hf with ⟨hs, hfit⟩
  cases d <;> simp [Tile.coversEdge, rotTile] at hfit ⊢ <;> omega

lemma rotTile_covers_fixedSum {m line k : ℕ} {t : Tile} (hf : t.fits m) :
    t.coversEdge .fixedSum line k ↔
      line ≤ m ∧ (rotTile m t).coversEdge .fixedX (m - line) k := by
  rcases t with ⟨d, i, j, s⟩
  rcases hf with ⟨hs, hfit⟩
  cases d <;> simp [Tile.coversEdge, rotTile] at hfit ⊢ <;> omega

lemma rotTiles_admits {n m : ℕ} {tiles : Finset Tile}
    (_hm : 0 < m) (hcard : tiles.card = n)
    (hfits : ∀ t ∈ tiles, t.fits m)
    (hcov : ∀ u v down, u + v + (if down then 2 else 1) ≤ m →
      ∃! t, t ∈ tiles ∧ t.containsCell u v down)
    (hsep : IsSeparated tiles) :
    let tiles' := tiles.image (rotTile m)
    tiles'.card = n ∧ (∀ t ∈ tiles', t.fits m) ∧
    (∀ u v down, u + v + (if down then 2 else 1) ≤ m →
      ∃! t, t ∈ tiles' ∧ t.containsCell u v down) ∧
    IsSeparated tiles' := by
  classical
  intro tiles'
  have hinj : Set.InjOn (rotTile m) tiles :=
    fun t1 ht1 t2 ht2 h => rotTile_inj (hfits t1 ht1) (hfits t2 ht2) h
  have hcard' : tiles'.card = n := by
    rw [← hcard]; exact Finset.card_image_of_injOn hinj
  have hfits' : ∀ t ∈ tiles', t.fits m := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨t0, ht0, rfl⟩
    exact rotTile_fits (hfits t0 ht0)
  have hcov' : ∀ u v down, u + v + (if down then 2 else 1) ≤ m →
      ∃! t, t ∈ tiles' ∧ t.containsCell u v down := by
    intro u v down huv
    let d := if down then 2 else 1
    let u0 := v
    let v0 := m - u - v - d
    have huv0 : u0 + v0 + d ≤ m := by simp [u0, v0, d]; cases down <;> simp at huv ⊢ <;> omega
    have hu_eq : m - u0 - v0 - d = u := by simp [u0, v0, d]; cases down <;> simp at huv ⊢ <;> omega
    obtain ⟨t0, ⟨ht0, hc0⟩, huniq⟩ := hcov u0 v0 down huv0
    refine ⟨rotTile m t0, ⟨Finset.mem_image_of_mem _ ht0, ?_⟩, ?_⟩
    · have := (rotTile_containsCell (hfits t0 ht0) huv0).mpr hc0
      rwa [hu_eq] at this
    · rintro t ⟨ht, hc⟩
      rcases Finset.mem_image.mp ht with ⟨t1, ht1, rfl⟩
      have hc1 : t1.containsCell u0 v0 down := by
        rw [← rotTile_containsCell (hfits t1 ht1) huv0, hu_eq]
        exact hc
      rw [huniq t1 ⟨ht1, hc1⟩]
  have hsep' : IsSeparated tiles' := by
    rcases hsep with ⟨hdeg, hint⟩
    refine ⟨?_, ?_⟩
    · intro ⟨x, y⟩
      by_cases hxy : x + y ≤ m
      · let x0 := y
        let y0 := m - x - y
        have hxy0 : x0 + y0 ≤ m := by omega
        have hx_eq : m - x0 - y0 = x := by omega
        have hfeq : tiles'.filter (fun t => t.isCorner (x, y)) =
            (tiles.filter (fun t => t.isCorner (x0, y0))).image (rotTile m) := by
          ext t
          simp only [tiles', Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨⟨t0, ht0, rfl⟩, hcor⟩
            refine ⟨t0, ⟨ht0, ?_⟩, rfl⟩
            rw [← rotTile_isCorner (hfits t0 ht0) hxy0, hx_eq]
            exact hcor
          · rintro ⟨t0, ⟨ht0, hcor⟩, rfl⟩
            refine ⟨⟨t0, ht0, rfl⟩, ?_⟩
            have := (rotTile_isCorner (hfits t0 ht0) hxy0).mpr hcor
            rwa [hx_eq] at this
        have hcard_eq : (tiles'.filter (fun t => t.isCorner (x, y))).card =
            (tiles.filter (fun t => t.isCorner (x0, y0))).card := by
          rw [hfeq]
          exact Finset.card_image_of_injOn (fun a ha b hb h =>
            rotTile_inj (hfits a (Finset.mem_filter.mp ha).1) (hfits b (Finset.mem_filter.mp hb).1) h)
        have hdeg0 := hdeg (x0, y0)
        have hdeg0' : (tiles.filter (fun t => t.isCorner (x0, y0))).card < 6 := by convert hdeg0
        have hcard_eq' : (tiles'.filter (fun t => t.isCorner (x, y))).card =
            (tiles.filter (fun t => t.isCorner (x0, y0))).card := hcard_eq
        convert (hcard_eq'.symm ▸ hdeg0')
      · have h0 : tiles'.filter (fun t => t.isCorner (x, y)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro t ht hcor
          have hf := hfits' t ht
          simp only [Tile.fits, Tile.isCorner, Prod.mk.injEq] at hf hcor
          cases hd : t.down <;> simp [hd] at hf hcor <;> omega
        rw [h0]; simp
    · intro axis line a b k hak hkb ha hb
      cases axis
      · -- fixedX on tiles' comes from fixedSum on tiles
        rcases ha with ⟨ta, hta, hca⟩
        rcases hb with ⟨tb, htb, hcb⟩
        rcases Finset.mem_image.mp hta with ⟨ta0, hta0, rfl⟩
        rcases Finset.mem_image.mp htb with ⟨tb0, htb0, rfl⟩
        have hlm : line ≤ m := by
          have hf := hfits' _ hta
          simp only [Tile.fits, Tile.coversEdge] at hf hca
          cases hd : (rotTile m ta0).down <;> simp [hd] at hf hca <;> omega
        have ha0 : ta0.coversEdge .fixedSum (m - line) a := by
          rw [rotTile_covers_fixedSum (hfits ta0 hta0)]
          refine ⟨by omega, ?_⟩
          rwa [Nat.sub_sub_self hlm]
        have hb0 : tb0.coversEdge .fixedSum (m - line) b := by
          rw [rotTile_covers_fixedSum (hfits tb0 htb0)]
          refine ⟨by omega, ?_⟩
          rwa [Nat.sub_sub_self hlm]
        obtain ⟨tk0, htk0, hck0⟩ := hint .fixedSum (m - line) a b k hak hkb ⟨ta0, hta0, ha0⟩ ⟨tb0, htb0, hb0⟩
        refine ⟨rotTile m tk0, Finset.mem_image_of_mem _ htk0, ?_⟩
        have := ((rotTile_covers_fixedSum (hfits tk0 htk0)).mp hck0).2
        rwa [Nat.sub_sub_self hlm] at this
      · -- fixedY on tiles' comes from fixedX on tiles (reversed parameter!)
        rcases ha with ⟨ta, hta, hca⟩
        rcases hb with ⟨tb, htb, hcb⟩
        rcases Finset.mem_image.mp hta with ⟨ta0, hta0, rfl⟩
        rcases Finset.mem_image.mp htb with ⟨tb0, htb0, rfl⟩
        have hba : line + b < m := by
          have hf := hfits' _ htb
          simp only [Tile.fits, Tile.coversEdge] at hf hcb
          cases hd : (rotTile m tb0).down <;> simp [hd] at hf hcb <;> omega
        have ha0 : ta0.coversEdge .fixedX line (m - line - 1 - a) := by
          rw [rotTile_covers_fixedX (hfits ta0 hta0)]
          refine ⟨by omega, ?_⟩
          rwa [show m - line - 1 - (m - line - 1 - a) = a by omega]
        have hb0 : tb0.coversEdge .fixedX line (m - line - 1 - b) := by
          rw [rotTile_covers_fixedX (hfits tb0 htb0)]
          refine ⟨by omega, ?_⟩
          rwa [show m - line - 1 - (m - line - 1 - b) = b by omega]
        obtain ⟨tk0, htk0, hck0⟩ := hint .fixedX line (m - line - 1 - b) (m - line - 1 - a)
          (m - line - 1 - k) (by omega) (by omega) ⟨tb0, htb0, hb0⟩ ⟨ta0, hta0, ha0⟩
        refine ⟨rotTile m tk0, Finset.mem_image_of_mem _ htk0, ?_⟩
        have := ((rotTile_covers_fixedX (hfits tk0 htk0)).mp hck0).2
        rwa [show m - line - 1 - (m - line - 1 - k) = k by omega] at this
      · -- fixedSum on tiles' comes from fixedY on tiles (reversed parameter!)
        rcases ha with ⟨ta, hta, hca⟩
        rcases hb with ⟨tb, htb, hcb⟩
        rcases Finset.mem_image.mp hta with ⟨ta0, hta0, rfl⟩
        rcases Finset.mem_image.mp htb with ⟨tb0, htb0, rfl⟩
        have hbl : b < line ∧ line ≤ m := by
          have hf := hfits' _ htb
          simp only [Tile.fits, Tile.coversEdge] at hf hcb
          cases hd : (rotTile m tb0).down <;> simp [hd] at hf hcb <;> omega
        have ha0 : ta0.coversEdge .fixedY (m - line) (line - 1 - a) := by
          rw [rotTile_covers_fixedY (hfits ta0 hta0)]
          refine ⟨by omega, ?_⟩
          rw [show m - (m - line) = line by omega,
              show line - 1 - (line - 1 - a) = a by omega]
          exact hca
        have hb0 : tb0.coversEdge .fixedY (m - line) (line - 1 - b) := by
          rw [rotTile_covers_fixedY (hfits tb0 htb0)]
          refine ⟨by omega, ?_⟩
          rw [show m - (m - line) = line by omega,
              show line - 1 - (line - 1 - b) = b by omega]
          exact hcb
        obtain ⟨tk0, htk0, hck0⟩ := hint .fixedY (m - line) (line - 1 - b) (line - 1 - a)
          (line - 1 - k) (by omega) (by omega) ⟨tb0, htb0, hb0⟩ ⟨ta0, hta0, ha0⟩
        refine ⟨rotTile m tk0, Finset.mem_image_of_mem _ htk0, ?_⟩
        have := ((rotTile_covers_fixedY (hfits tk0 htk0)).mp hck0).2
        rwa [show m - (m - line) = line by omega,
             show line - 1 - (line - 1 - k) = k by omega] at this
  exact ⟨hcard', hfits', hcov', hsep'⟩

/-! #### Case 1: Two adjacent outer corners have side length 1 => n = 2 * m -/

lemma card_eq_two_mul_of_two_unit_corners {n m : ℕ} {tiles : Finset Tile}
    (hm : 2 ≤ m) (hcard : tiles.card = n)
    (hfits : ∀ t ∈ tiles, t.fits m)
    (hcov : ∀ u v down, u + v + (if down then 2 else 1) ≤ m →
      ∃! t, t ∈ tiles ∧ t.containsCell u v down)
    (hsep : IsSeparated tiles)
    (hc1 : (⟨false, 0, 0, 1⟩ : Tile) ∈ tiles)
    (hc2 : (⟨false, m - 1, 0, 1⟩ : Tile) ∈ tiles) :
    n = 2 * m := by
  classical
  -- Step 1: (0, 0, true) is covered by ⟨true, 0, 0, 1⟩
  have hd0 : (⟨true, 0, 0, 1⟩ : Tile) ∈ tiles := by
    obtain ⟨t, ⟨ht, hc⟩, _⟩ := hcov 0 0 true (by simp; omega)
    have hf := hfits t ht
    rcases t with ⟨d, i, j, s⟩
    cases d
    · exfalso
      have h00 : (⟨false, i, j, s⟩ : Tile).containsCell 0 0 false := by
        simp [Tile.containsCell, Tile.fits] at hc hf ⊢; omega
      obtain ⟨_, _, huniq⟩ := hcov 0 0 false (by simp; omega)
      have heq := (huniq ⟨false, i, j, s⟩ ⟨ht, h00⟩).trans
        (huniq ⟨false, 0, 0, 1⟩ ⟨hc1, by simp [Tile.containsCell]⟩).symm
      rw [heq] at hc
      simp [Tile.containsCell] at hc
    · have : (⟨true, i, j, s⟩ : Tile) = ⟨true, 0, 0, 1⟩ := by
        simp [Tile.containsCell, Tile.fits] at hc hf ⊢; omega
      rwa [← this]
  -- Step 2: (m - 2, 0, true) is covered by ⟨true, m - 2, 0, 1⟩
  have hdm : (⟨true, m - 2, 0, 1⟩ : Tile) ∈ tiles := by
    obtain ⟨t, ⟨ht, hc⟩, _⟩ := hcov (m - 2) 0 true (by simp; omega)
    have hf := hfits t ht
    rcases t with ⟨d, i, j, s⟩
    cases d
    · exfalso
      have hm0 : (⟨false, i, j, s⟩ : Tile).containsCell (m - 1) 0 false := by
        simp [Tile.containsCell, Tile.fits] at hc hf ⊢; omega
      obtain ⟨_, _, huniq⟩ := hcov (m - 1) 0 false (by simp; omega)
      have heq := (huniq ⟨false, i, j, s⟩ ⟨ht, hm0⟩).trans
        (huniq ⟨false, m - 1, 0, 1⟩ ⟨hc2, by simp [Tile.containsCell]⟩).symm
      rw [heq] at hc
      simp [Tile.containsCell] at hc; omega
    · have : (⟨true, i, j, s⟩ : Tile) = ⟨true, m - 2, 0, 1⟩ := by
        simp [Tile.containsCell, Tile.fits] at hc hf ⊢; omega
      rwa [← this]
  -- Step 3: Entire line y = 1 is covered for all k < m - 1
  have hy1 : ∀ k < m - 1, coveredEdge tiles .fixedY 1 k := by
    intro k hk
    exact hsep.2 .fixedY 1 0 (m - 2) k (Nat.zero_le k) (by omega)
      ⟨⟨true, 0, 0, 1⟩, hd0, by simp [Tile.coversEdge]⟩
      ⟨⟨true, m - 2, 0, 1⟩, hdm, by simp [Tile.coversEdge]⟩
  -- Step 4: Every tile with j = 0 has s = 1
  have hj0_s1 : ∀ t ∈ tiles, t.j = 0 → t.s = 1 := by
    intro t ht hj0
    have hf := hfits t ht
    by_contra hs1
    have hs2 : 2 ≤ t.s := by have := hf.1; omega
    cases hd : t.down
    · have hk : t.i < m - 1 := by simp [Tile.fits, hd, hj0] at hf; omega
      obtain ⟨t', ht', hc'⟩ := hy1 t.i hk
      have hf' := hfits t' ht'
      cases hd' : t'.down
      · have hcell : t.containsCell t.i 1 false ∧ t'.containsCell t.i 1 false := by
          simp [Tile.containsCell, Tile.coversEdge, Tile.fits, hd, hd', hj0] at hf hf' hc' ⊢; omega
        obtain ⟨_, _, huniq⟩ := hcov t.i 1 false (by simp; omega)
        have heq := (huniq t ⟨ht, hcell.1⟩).trans (huniq t' ⟨ht', hcell.2⟩).symm
        simp [Tile.coversEdge, hd'] at hc'
        rw [heq] at hj0; omega
      · have hcell : t.containsCell t.i 0 true ∧ t'.containsCell t.i 0 true := by
          simp [Tile.containsCell, Tile.coversEdge, Tile.fits, hd, hd', hj0] at hf hf' hc' ⊢; omega
        obtain ⟨_, _, huniq⟩ := hcov t.i 0 true (by simp; omega)
        have heq := (huniq t ⟨ht, hcell.1⟩).trans (huniq t' ⟨ht', hcell.2⟩).symm
        rw [heq] at hd; rw [hd'] at hd; exact Bool.false_ne_true hd.symm
    · have hk : t.i + t.s - 1 < m - 1 := by simp [Tile.fits, hd, hj0] at hf; omega
      obtain ⟨t', ht', hc'⟩ := hy1 (t.i + t.s - 1) hk
      have hf' := hfits t' ht'
      cases hd' : t'.down
      · have hcell : t.containsCell (t.i + t.s - 1) 1 false ∧ t'.containsCell (t.i + t.s - 1) 1 false := by
          simp [Tile.containsCell, Tile.coversEdge, Tile.fits, hd, hd', hj0] at hf hf' hc' ⊢; omega
        obtain ⟨_, _, huniq⟩ := hcov (t.i + t.s - 1) 1 false (by simp; omega)
        have heq := (huniq t ⟨ht, hcell.1⟩).trans (huniq t' ⟨ht', hcell.2⟩).symm
        rw [heq] at hd; rw [hd'] at hd; exact Bool.false_ne_true hd
      · have hcell : t.containsCell (t.i + t.s - 1) 0 true ∧ t'.containsCell (t.i + t.s - 1) 0 true := by
          simp [Tile.containsCell, Tile.coversEdge, Tile.fits, hd, hd', hj0] at hf hf' hc' ⊢; omega
        obtain ⟨_, _, huniq⟩ := hcov (t.i + t.s - 1) 0 true (by simp; omega)
        have heq := (huniq t ⟨ht, hcell.1⟩).trans (huniq t' ⟨ht', hcell.2⟩).symm
        simp [Tile.coversEdge, Tile.fits, hd'] at hc' hf'
        rw [heq] at hs2; omega
  -- Step 5: All unit tiles in row y = 0 are in tiles
  have hup0 : ∀ u < m, (⟨false, u, 0, 1⟩ : Tile) ∈ tiles := by
    intro u hu
    obtain ⟨t, ⟨ht, hc⟩, _⟩ := hcov u 0 false (by simp; omega)
    have hj0 : t.j = 0 := by simp [Tile.containsCell] at hc; omega
    have hs1 := hj0_s1 t ht hj0
    have : t = ⟨false, u, 0, 1⟩ := by
      cases t with
      | mk d i j s =>
        simp only [Tile.containsCell] at hc
        cases d <;> simp at hc hj0 hs1 ⊢ <;> omega
    rwa [← this]
  have hdn0 : ∀ u < m - 1, (⟨true, u, 0, 1⟩ : Tile) ∈ tiles := by
    intro u hu
    obtain ⟨t, ⟨ht, hc⟩, _⟩ := hcov u 0 true (by simp; omega)
    have hj0 : t.j = 0 := by simp [Tile.containsCell] at hc; omega
    have hs1 := hj0_s1 t ht hj0
    have : t = ⟨true, u, 0, 1⟩ := by
      cases t with
      | mk d i j s =>
        simp only [Tile.containsCell] at hc
        cases d <;> simp at hc hj0 hs1 ⊢ <;> omega
    rwa [← this]
  -- Step 6: The tile T covering (0, 1, false) must be ⟨false, 0, 1, m - 1⟩
  have hT_mem : (⟨false, 0, 1, m - 1⟩ : Tile) ∈ tiles := by
    obtain ⟨T, ⟨hT, hTc⟩, _⟩ := hcov 0 1 false (by simp; omega)
    have hTf := hfits T hT
    have hTj : T.j = 1 := by
      have hle : T.j ≤ 1 := by simp [Tile.containsCell] at hTc; omega
      by_contra hne
      have hj0 : T.j = 0 := by omega
      have hs1 := hj0_s1 T hT hj0
      simp only [Tile.containsCell] at hTc
      cases hd : T.down <;> (simp [hd, hj0, hs1] at hTc; try omega)
    have hT_shape : T.down = false ∧ T.i = 0 := by
      cases hd : T.down <;> simp [Tile.containsCell, Tile.fits, hd, hTj] at hTc hTf ⊢ <;> omega
    have hTs_le : T.s ≤ m - 1 := by
      simp [Tile.fits, hT_shape.1, hT_shape.2, hTj] at hTf; omega
    by_cases hTs : T.s = m - 1
    · have : T = ⟨false, 0, 1, m - 1⟩ := by
        cases T; simp at hT_shape hTj hTs; rcases hT_shape with ⟨rfl, rfl⟩; subst hTj hTs; rfl
      rwa [← this]
    · exfalso
      let k := T.s
      have hk1 : 1 ≤ k := hTf.1
      have hkm : k < m - 1 := by omega
      -- Find T2 covering (k - 1, 1, true) and T3 covering (k, 1, false)
      obtain ⟨T2, ⟨hT2, hT2c⟩, _⟩ := hcov (k - 1) 1 true (by simp; omega)
      obtain ⟨T3, ⟨hT3, hT3c⟩, _⟩ := hcov k 1 false (by simp; omega)
      have hT2f := hfits T2 hT2
      have hT3f := hfits T3 hT3
      have hT2j : T2.j = 1 := by
        have hle : T2.j ≤ 1 := by simp [Tile.containsCell] at hT2c; omega
        by_contra hne
        have hj0 : T2.j = 0 := by omega
        have hs1 := hj0_s1 T2 hT2 hj0
        simp only [Tile.containsCell] at hT2c
        cases hd : T2.down <;> (simp [hd, hj0, hs1] at hT2c; try omega)
      have hT3j : T3.j = 1 := by
        have hle : T3.j ≤ 1 := by simp [Tile.containsCell] at hT3c; omega
        by_contra hne
        have hj0 : T3.j = 0 := by omega
        have hs1 := hj0_s1 T3 hT3 hj0
        simp only [Tile.containsCell] at hT3c
        cases hd : T3.down <;> (simp [hd, hj0, hs1] at hT3c; try omega)
      -- T does not contain (k - 1, 1, true) or (k, 1, false)
      have hT_ne_T2 : T ≠ T2 := by
        intro heq; subst heq
        simp [Tile.containsCell, hT_shape.1, hT_shape.2, hTj, k] at hT2c; omega
      have hT_ne_T3 : T ≠ T3 := by
        intro heq; subst heq
        simp [Tile.containsCell, hT_shape.1, hT_shape.2, hTj, k] at hT3c; omega
      -- T2 must be a down tile with T2.i + T2.s = k
      have hT2_dn : T2.down = true ∧ T2.i + T2.s = k := by
        cases hd : T2.down
        · exfalso
          have hT2_ov : T2.containsCell (k - 1) 1 false := by
            simp only [Tile.containsCell] at hT2c ⊢
            simp [hd, hT2j] at hT2c ⊢; omega
          have hT_ov : T.containsCell (k - 1) 1 false := by
            simp [Tile.containsCell, hT_shape.1, hT_shape.2, hTj, k]; omega
          obtain ⟨_, _, huniq⟩ := hcov (k - 1) 1 false (by simp; omega)
          exact hT_ne_T2 ((huniq T ⟨hT, hT_ov⟩).trans (huniq T2 ⟨hT2, hT2_ov⟩).symm)
        · simp [Tile.containsCell, hd, hT2j] at hT2c
          exact ⟨rfl, by omega⟩
      -- T3 must be an up tile with T3.i = k
      have hT3_up : T3.down = false ∧ T3.i = k := by
        cases hd : T3.down
        · refine ⟨rfl, ?_⟩
          by_contra hne
          have hlt : T3.i < k := by simp [Tile.containsCell, hd] at hT3c; omega
          have hT3_ov : T3.containsCell (k - 1) 1 true := by
            simp [Tile.containsCell, hd, hT3j] at hT3c ⊢; omega
          obtain ⟨_, _, huniq⟩ := hcov (k - 1) 1 true (by simp; omega)
          have heq := (huniq T2 ⟨hT2, hT2c⟩).trans (huniq T3 ⟨hT3, hT3_ov⟩).symm
          rw [heq] at hT2_dn; rw [hd] at hT2_dn; exact Bool.false_ne_true hT2_dn.1
        · exfalso
          simp [Tile.containsCell, hd, hT3j] at hT3c; omega
      -- Collect 6 distinct tiles with corner (k, 1)
      let b1 : Tile := ⟨true, k - 1, 0, 1⟩
      let b2 : Tile := ⟨false, k, 0, 1⟩
      let b3 : Tile := ⟨true, k, 0, 1⟩
      let S6 : Finset Tile := {b1, b2, b3, T, T2, T3}
      have hS6_sub : S6 ⊆ tiles.filter (fun t => t.isCorner (k, 1)) := by
        intro t ht
        rw [Finset.mem_filter]
        simp only [S6, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨hdn0 (k - 1) (by omega), by simp [b1, Tile.isCorner]; omega⟩
        · exact ⟨hup0 k (by omega), by simp [b2, Tile.isCorner]⟩
        · exact ⟨hdn0 k (by omega), by simp [b3, Tile.isCorner]⟩
        · exact ⟨hT, by simp [Tile.isCorner, hT_shape.2, hTj, k]⟩
        · exact ⟨hT2, by simp [Tile.isCorner, hT2_dn.2, hT2j]⟩
        · exact ⟨hT3, by simp [Tile.isCorner, hT3_up.1, hT3_up.2, hT3j]⟩
      have hT2_ne_T3 : T2 ≠ T3 := by
        intro h; rw [h] at hT2_dn; rw [hT3_up.1] at hT2_dn; exact Bool.false_ne_true hT2_dn.1
      have hS6_card : S6.card = 6 := by
        have hb12 : b1 ≠ b2 := by simp [b1, b2]
        have hb13 : b1 ≠ b3 := by intro h; simp [b1, b3] at h; omega
        have hb23 : b2 ≠ b3 := by simp [b2, b3]
        have hbj : ∀ x ∈ ({b1, b2, b3} : Finset Tile), x.j = 0 := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> rfl
        have hTj_ne : ∀ x ∈ ({b1, b2, b3} : Finset Tile), x ≠ T ∧ x ≠ T2 ∧ x ≠ T3 := by
          intro x hx
          have hx0 := hbj x hx
          refine ⟨fun h => by rw [h] at hx0; omega,
                  fun h => by rw [h] at hx0; omega,
                  fun h => by rw [h] at hx0; omega⟩
        simp only [S6]
        rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          have := hTj_ne b1 (by simp)
          exact ⟨hb12, hb13, this.1, this.2.1, this.2.2⟩)]
        rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          have := hTj_ne b2 (by simp)
          exact ⟨hb23, this.1, this.2.1, this.2.2⟩)]
        rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          have := hTj_ne b3 (by simp)
          exact ⟨this.1, this.2.1, this.2.2⟩)]
        rw [Finset.card_insert_of_notMem (by simp [hT_ne_T2, hT_ne_T3])]
        rw [Finset.card_insert_of_notMem (by simp [hT2_ne_T3])]
        simp
      have hdeg_lt := hsep.1 (k, 1)
      have h6_le : 6 ≤ (tiles.filter (fun t => t.isCorner (k, 1))).card := by
        rw [← hS6_card]
        exact Finset.card_le_card hS6_sub
      have hdeg_lt' : (tiles.filter (fun t => t.isCorner (k, 1))).card < 6 := by
        convert hdeg_lt
      omega
  -- Step 7: tiles consists ONLY of ⟨false, 0, 1, m - 1⟩ and the 2m - 1 row-0 unit tiles
  let topT : Tile := ⟨false, 0, 1, m - 1⟩
  let upRow : Finset Tile := (Finset.range m).image (fun u => ⟨false, u, 0, 1⟩)
  let dnRow : Finset Tile := (Finset.range (m - 1)).image (fun u => ⟨true, u, 0, 1⟩)
  have htiles_eq : tiles = insert topT (upRow ∪ dnRow) := by
    ext t
    constructor
    · intro ht
      obtain ⟨⟨u, v, down⟩, hcmem, hcc⟩ := tile_has_cell (hfits t ht)
      rw [mem_cellsFinset, cellIn] at hcmem
      obtain ⟨_, _, huniq⟩ := hcov u v down hcmem
      by_cases hv : v = 0
      · subst hv
        cases down
        · have heq := (huniq t ⟨ht, hcc⟩).trans
            (huniq ⟨false, u, 0, 1⟩ ⟨hup0 u (by simp at hcmem; omega), by simp [Tile.containsCell]⟩).symm
          subst heq
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by simp at hcmem; omega))))
        · have heq := (huniq t ⟨ht, hcc⟩).trans
            (huniq ⟨true, u, 0, 1⟩ ⟨hdn0 u (by simp at hcmem; omega), by simp [Tile.containsCell]⟩).symm
          subst heq
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by simp at hcmem; omega))))
      · have htop_c : topT.containsCell u v down := by
          simp [topT, Tile.containsCell]
          cases down <;> simp at hcmem ⊢ <;> omega
        have heq := (huniq t ⟨ht, hcc⟩).trans (huniq topT ⟨hT_mem, htop_c⟩).symm
        subst heq
        exact Finset.mem_insert_self _ _
    · intro ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact hT_mem
      · rcases Finset.mem_union.mp ht with ht | ht
        · rcases Finset.mem_image.mp ht with ⟨u, hu, rfl⟩
          exact hup0 u (Finset.mem_range.mp hu)
        · rcases Finset.mem_image.mp ht with ⟨u, hu, rfl⟩
          exact hdn0 u (Finset.mem_range.mp hu)
  have hdisj_ud : Disjoint upRow dnRow := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
    cases h
  have hnot_top : topT ∉ upRow ∪ dnRow := by
    intro h
    rcases Finset.mem_union.mp h with h | h <;>
    · rcases Finset.mem_image.mp h with ⟨_, _, h⟩; simp [topT] at h
  rw [← hcard, htiles_eq, Finset.card_insert_of_notMem hnot_top,
      Finset.card_union_of_disjoint hdisj_ud,
      Finset.card_image_of_injective _ (fun a b h => by simpa using h),
      Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
  simp; omega

/-! #### Case 2: General linear bound n ≤ 1 + #used_interior_lines -/

def axisOfFin : Fin 3 → Axis
  | 0 => .fixedX
  | 1 => .fixedY
  | 2 => .fixedSum

def linePoint : Fin 3 → ℕ → ℕ → ℕ × ℕ
  | 0, line, q => (line, q)
  | 1, line, q => (q, line)
  | 2, line, q => (q, line - q)

lemma coveredEdge_param_lt {m : ℕ} {tiles : Finset Tile}
    (hfits : ∀ t ∈ tiles, t.fits m) {a : Fin 3} {line q : ℕ}
    (h : coveredEdge tiles (axisOfFin a) line q) : q < m := by
  rcases h with ⟨t, ht, hc⟩
  have hf := hfits t ht
  fin_cases a <;> simp only [axisOfFin, Tile.coversEdge, Tile.fits] at hc hf <;>
    (cases hd : t.down <;> simp [hd] at hc hf <;> omega)

lemma fixedSum_not_covered_self {tiles : Finset Tile} {line : ℕ} :
    ¬ coveredEdge tiles .fixedSum line line := by
  rintro ⟨t, _, hc⟩
  simp only [Tile.coversEdge] at hc
  omega

lemma fixedX_not_covered_sub {m : ℕ} {tiles : Finset Tile}
    (hfits : ∀ t ∈ tiles, t.fits m) {line : ℕ} :
    ¬ coveredEdge tiles .fixedX line (m - line) := by
  rintro ⟨t, ht, hc⟩
  have hf := hfits t ht
  simp only [Tile.coversEdge, Tile.fits] at hc hf
  cases hd : t.down <;> simp [hd] at hc hf <;> omega

lemma fixedY_not_covered_sub {m : ℕ} {tiles : Finset Tile}
    (hfits : ∀ t ∈ tiles, t.fits m) {line : ℕ} :
    ¬ coveredEdge tiles .fixedY line (m - line) := by
  rintro ⟨t, ht, hc⟩
  have hf := hfits t ht
  simp only [Tile.coversEdge, Tile.fits] at hc hf
  cases hd : t.down <;> simp [hd] at hc hf <;> omega

/-- At an interior point (x, y) (x > 0, y > 0, x + y < m), the 6 incident unit cells are:
  0: (x, y, false), 1: (x-1, y, true), 2: (x-1, y, false),
  3: (x-1, y-1, true), 4: (x, y-1, false), 5: (x, y-1, true). -/
def sectorCell (x y : ℕ) : Fin 6 → ℕ × ℕ × Bool
  | 0 => (x, y, false)
  | 1 => (x - 1, y, true)
  | 2 => (x - 1, y, false)
  | 3 => (x - 1, y - 1, true)
  | 4 => (x, y - 1, false)
  | 5 => (x, y - 1, true)

/-- The 6 rays emanating from (x, y), indexed so ray r separates sectorCell (r-1) and sectorCell r. -/
def rayCovers (tiles : Finset Tile) (x y : ℕ) : Fin 6 → Prop
  | 0 => coveredEdge tiles .fixedY y x
  | 1 => coveredEdge tiles .fixedX x y
  | 2 => coveredEdge tiles .fixedSum (x + y) (x - 1)
  | 3 => coveredEdge tiles .fixedY y (x - 1)
  | 4 => coveredEdge tiles .fixedX x (y - 1)
  | 5 => coveredEdge tiles .fixedSum (x + y) x

def tileRayCovers (t : Tile) (x y : ℕ) : Fin 6 → Prop
  | 0 => t.coversEdge .fixedY y x
  | 1 => t.coversEdge .fixedX x y
  | 2 => t.coversEdge .fixedSum (x + y) (x - 1)
  | 3 => t.coversEdge .fixedY y (x - 1)
  | 4 => t.coversEdge .fixedX x (y - 1)
  | 5 => t.coversEdge .fixedSum (x + y) x

def prevSector : Fin 6 → Fin 6
  | 0 => 5
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | 5 => 4

lemma prevSector_eq_sub_one (r : Fin 6) : prevSector r = r - 1 := by
  fin_cases r <;> rfl

lemma fin6_mem_tri {d e : Fin 6} (h0 : e ≠ d) (h1 : e ≠ d + 1) (h2 : e ≠ d + 2) :
    e ∈ ({d + 3, d + 4, d + 5} : Finset (Fin 6)) := by
  fin_cases d <;> fin_cases e <;> simp_all

lemma fin6_disj_tri {d d' : Fin 6}
    (h00 : d' ≠ d) (h01 : d' ≠ d + 1) (h02 : d' ≠ d + 2)
    (h10 : d' + 1 ≠ d) (h11 : d' + 1 ≠ d + 1) (h12 : d' + 1 ≠ d + 2)
    (h20 : d' + 2 ≠ d) (h21 : d' + 2 ≠ d + 1) (h22 : d' + 2 ≠ d + 2) :
    d' = d + 3 := by
  fin_cases d <;> fin_cases d' <;> simp_all

lemma fin6_cases_add (d e : Fin 6) :
    e = d ∨ e = d + 1 ∨ e = d + 2 ∨ e = d + 3 ∨ e = d + 4 ∨ e = d + 5 := by
  fin_cases d <;> fin_cases e <;> simp

lemma fin6_add2_sub1 (d : Fin 6) : d + 2 - 1 = d + 1 := by
  fin_cases d <;> rfl

lemma fin6_add3_add2 (d : Fin 6) : d + 5 = d + 3 + 2 := by
  fin_cases d <;> rfl

lemma fin6_add1_add3 (d : Fin 6) : d + 1 + 3 = d + 4 := by
  fin_cases d <;> rfl

lemma fin6_add2_add3 (d : Fin 6) : d + 2 + 3 = d + 5 := by
  fin_cases d <;> rfl

lemma fin6_add4_add1 (d : Fin 6) : d + 4 + 1 = d + 5 := by
  fin_cases d <;> rfl

lemma tile_isCorner_iff_sector {t : Tile} {m x y : ℕ}
    (hf : t.fits m) (hx : 0 < x) (hy : 0 < y) :
    t.isCorner (x, y) →
    ∃! d : Fin 6, t.containsCell (sectorCell x y d).1 (sectorCell x y d).2.1 (sectorCell x y d).2.2 := by
  intro hcor
  have hs := hf.1
  simp only [Tile.isCorner, Prod.mk.injEq] at hcor
  cases hd : t.down <;> simp [hd] at hcor
  · rcases hcor with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨2, by simp [sectorCell, Tile.containsCell, hd]; omega, fun d hd' => ?_⟩
      fin_cases d <;> simp [sectorCell, Tile.containsCell, hd] at hd' ⊢ <;> omega
    · refine ⟨4, by simp [sectorCell, Tile.containsCell, hd]; omega, fun d hd' => ?_⟩
      fin_cases d <;> simp [sectorCell, Tile.containsCell, hd] at hd' ⊢ <;> omega
    · refine ⟨0, by simp [sectorCell, Tile.containsCell, hd]; omega, fun d hd' => ?_⟩
      fin_cases d <;> simp [sectorCell, Tile.containsCell, hd] at hd' ⊢ <;> omega
  · rcases hcor with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨1, by simp [sectorCell, Tile.containsCell, hd]; omega, fun d hd' => ?_⟩
      fin_cases d <;> simp [sectorCell, Tile.containsCell, hd] at hd' ⊢ <;> omega
    · refine ⟨5, by simp [sectorCell, Tile.containsCell, hd]; omega, fun d hd' => ?_⟩
      fin_cases d <;> simp [sectorCell, Tile.containsCell, hd] at hd' ⊢ <;> omega
    · refine ⟨3, by simp [sectorCell, Tile.containsCell, hd]; omega, fun d hd' => ?_⟩
      fin_cases d <;> simp [sectorCell, Tile.containsCell, hd] at hd' ⊢ <;> omega

lemma tile_corner_covers_rays {t : Tile} {m x y : ℕ} {d : Fin 6}
    (hf : t.fits m) (hx : 0 < x) (hy : 0 < y)
    (hcor : t.isCorner (x, y))
    (hc : t.containsCell (sectorCell x y d).1 (sectorCell x y d).2.1 (sectorCell x y d).2.2) :
    (∀ tiles : Finset Tile, t ∈ tiles → rayCovers tiles x y d ∧ rayCovers tiles x y (d + 1)) := by
  intro tiles ht
  have hs := hf.1
  simp only [Tile.isCorner, Prod.mk.injEq] at hcor
  fin_cases d
  · cases hd : t.down <;> simp [hd, sectorCell, Tile.containsCell] at hcor hc
    · rcases hcor with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · omega
      · omega
      · exact ⟨⟨t, ht, by simp [Tile.coversEdge, hd]; omega⟩,
               ⟨t, ht, by simp [Tile.coversEdge, hd]; omega⟩⟩
    · omega
  · cases hd : t.down <;> simp [hd, sectorCell, Tile.containsCell] at hcor hc
    · omega
    · rcases hcor with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨⟨t, ht, by simp [Tile.coversEdge, hd]; omega⟩,
               ⟨t, ht, by simp [Tile.coversEdge]; omega⟩⟩
      · omega
      · omega
  · cases hd : t.down <;> simp [hd, sectorCell, Tile.containsCell] at hcor hc
    · rcases hcor with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨⟨t, ht, by simp [Tile.coversEdge]; omega⟩,
               ⟨t, ht, by simp [Tile.coversEdge, hd]; omega⟩⟩
      · omega
      · omega
    · omega
  · cases hd : t.down <;> simp [hd, sectorCell, Tile.containsCell] at hcor hc
    · omega
    · rcases hcor with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · omega
      · omega
      · exact ⟨⟨t, ht, by simp [Tile.coversEdge, hd]; omega⟩,
               ⟨t, ht, by simp [Tile.coversEdge, hd]; omega⟩⟩
  · cases hd : t.down <;> simp [hd, sectorCell, Tile.containsCell] at hcor hc
    · rcases hcor with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · omega
      · exact ⟨⟨t, ht, by simp [Tile.coversEdge, hd]; omega⟩,
               ⟨t, ht, by simp [Tile.coversEdge]; omega⟩⟩
      · omega
    · omega
  · cases hd : t.down <;> simp [hd, sectorCell, Tile.containsCell] at hcor hc
    · omega
    · rcases hcor with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · omega
      · exact ⟨⟨t, ht, by simp [Tile.coversEdge]; omega⟩,
               ⟨t, ht, by simp [Tile.coversEdge, hd]; omega⟩⟩
      · omega

lemma ray_implies_adj_cell {t : Tile} {m x y : ℕ} {r : Fin 6}
    (hf : t.fits m) (hx : 0 < x) (hy : 0 < y)
    (hcov_r : tileRayCovers t x y r) :
    t.containsCell (sectorCell x y (prevSector r)).1 (sectorCell x y (prevSector r)).2.1
      (sectorCell x y (prevSector r)).2.2 ∨
    t.containsCell (sectorCell x y r).1 (sectorCell x y r).2.1 (sectorCell x y r).2.2 := by
  have hs := hf.1
  fin_cases r <;>
  · simp only [tileRayCovers, Tile.coversEdge] at hcov_r
    cases hd : t.down <;> simp [hd, prevSector, sectorCell, Tile.containsCell] at hcov_r ⊢ <;> omega

lemma tile_noncorner_class {t : Tile} {m x y : ℕ}
    (hf : t.fits m) (hx : 0 < x) (hy : 0 < y)
    (hnc : ¬ t.isCorner (x, y))
    (hex : ∃ d : Fin 6, t.containsCell (sectorCell x y d).1 (sectorCell x y d).2.1 (sectorCell x y d).2.2) :
    (∀ d : Fin 6, t.containsCell (sectorCell x y d).1 (sectorCell x y d).2.1 (sectorCell x y d).2.2) ∨
    (∃ d : Fin 6,
      t.containsCell (sectorCell x y d).1 (sectorCell x y d).2.1 (sectorCell x y d).2.2 ∧
      t.containsCell (sectorCell x y (d + 1)).1 (sectorCell x y (d + 1)).2.1 (sectorCell x y (d + 1)).2.2 ∧
      t.containsCell (sectorCell x y (d + 2)).1 (sectorCell x y (d + 2)).2.1 (sectorCell x y (d + 2)).2.2 ∧
      ¬ t.containsCell (sectorCell x y (d + 3)).1 (sectorCell x y (d + 3)).2.1 (sectorCell x y (d + 3)).2.2 ∧
      ¬ t.containsCell (sectorCell x y (d + 4)).1 (sectorCell x y (d + 4)).2.1 (sectorCell x y (d + 4)).2.2 ∧
      ¬ t.containsCell (sectorCell x y (d + 5)).1 (sectorCell x y (d + 5)).2.1 (sectorCell x y (d + 5)).2.2) := by
  have hs := hf.1
  simp only [Tile.isCorner, Prod.mk.injEq, not_or] at hnc
  rcases hex with ⟨d0, hd0⟩
  cases hd : t.down
  · simp [hd] at hnc
    have hbounds : t.i ≤ x ∧ t.j ≤ y ∧ x + y ≤ t.i + t.j + t.s := by
      fin_cases d0 <;> simp [sectorCell, Tile.containsCell, hd] at hd0 <;> omega
    by_cases h1 : t.i = x
    · right; refine ⟨4, ?_⟩
      simp [sectorCell, Tile.containsCell, hd]; omega
    · by_cases h2 : t.j = y
      · right; refine ⟨0, ?_⟩
        simp [sectorCell, Tile.containsCell, hd]; omega
      · by_cases h3 : x + y = t.i + t.j + t.s
        · right; refine ⟨2, ?_⟩
          simp [sectorCell, Tile.containsCell, hd]; omega
        · left; intro d
          fin_cases d <;> simp [sectorCell, Tile.containsCell, hd] <;> omega
  · simp [hd] at hnc
    have hbounds : t.i ≤ x ∧ x ≤ t.i + t.s ∧ t.j ≤ y ∧ y ≤ t.j + t.s ∧ t.i + t.j + t.s ≤ x + y := by
      fin_cases d0 <;> simp [sectorCell, Tile.containsCell, hd] at hd0 <;> omega
    by_cases h1 : x = t.i + t.s
    · right; refine ⟨1, ?_⟩
      simp [sectorCell, Tile.containsCell, hd]; omega
    · by_cases h2 : y = t.j + t.s
      · right; refine ⟨3, ?_⟩
        simp [sectorCell, Tile.containsCell, hd]; omega
      · by_cases h3 : x + y = t.i + t.j + t.s
        · right; refine ⟨5, ?_⟩
          simp [sectorCell, Tile.containsCell, hd]; omega
        · left; intro d
          fin_cases d <;> simp [sectorCell, Tile.containsCell, hd] <;> omega

lemma interior_vertex_local {m x y : ℕ} {tiles : Finset Tile}
    (hfits : ∀ t ∈ tiles, t.fits m)
    (hcov : ∀ u v down, u + v + (if down then 2 else 1) ≤ m →
      ∃! t, t ∈ tiles ∧ t.containsCell u v down)
    (hsep : IsSeparated tiles)
    (hx : 0 < x) (hy : 0 < y) (hxy : x + y < m)
    (hpos : 0 < (tiles.filter (fun t => t.isCorner (x, y))).card) :
    (tiles.filter (fun t => t.isCorner (x, y))).card ≤ 3 ∧
    ∃ d : Fin 6,
      ¬ rayCovers tiles x y (d + 1) ∧ rayCovers tiles x y (d + 4) ∧
      ¬ rayCovers tiles x y (d + 2) ∧ rayCovers tiles x y (d + 5) := by
  classical
  have hcell_in : ∀ d : Fin 6,
      (sectorCell x y d).1 + (sectorCell x y d).2.1 + (if (sectorCell x y d).2.2 then 2 else 1) ≤ m := by
    intro d; fin_cases d <;> simp [sectorCell] <;> omega
  have hex_t : ∀ d : Fin 6, ∃! t, t ∈ tiles ∧
      t.containsCell (sectorCell x y d).1 (sectorCell x y d).2.1 (sectorCell x y d).2.2 :=
    fun d => hcov _ _ _ (hcell_in d)
  choose tau htau_mem htau_uniq using hex_t
  -- Every corner tile at (x, y) equals tau d for some d
  have hcor_sub : tiles.filter (fun t => t.isCorner (x, y)) ⊆
      (Finset.univ.filter (fun d : Fin 6 => (tau d).isCorner (x, y))).image tau := by
    intro t ht
    rw [Finset.mem_filter] at ht
    obtain ⟨d, hd, _⟩ := tile_isCorner_iff_sector (hfits t ht.1) hx hy ht.2
    have heq : t = tau d := htau_uniq d t ⟨ht.1, hd⟩
    subst heq
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ d, ht.2⟩)
  -- tau is injective on {d | (tau d).isCorner (x, y)}
  have htau_inj_cor : Set.InjOn tau {d : Fin 6 | (tau d).isCorner (x, y)} := by
    intro d1 hd1 d2 hd2 heq
    have h1 := (htau_mem d1).2
    have h2 := (htau_mem d2).2
    rw [heq] at h1
    obtain ⟨d0, _, hu⟩ := tile_isCorner_iff_sector (hfits (tau d2) (htau_mem d2).1) hx hy hd2
    exact (hu d1 h1).trans (hu d2 h2).symm
  -- Not all 6 can be corners (else deg = 6)
  have hex_nc : ∃ d0 : Fin 6, ¬ (tau d0).isCorner (x, y) := by
    by_contra hall
    push Not at hall
    have hsub6 : Finset.univ.image tau ⊆ tiles.filter (fun t => t.isCorner (x, y)) := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨d, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨(htau_mem d).1, hall d⟩
    have hc6 : (Finset.univ.image tau).card = 6 := by
      rw [Finset.card_image_of_injOn (fun a _ b _ h => htau_inj_cor (hall a) (hall b) h)]
      simp
    have hlt := hsep.1 (x, y)
    have hlt' : (tiles.filter (fun t => t.isCorner (x, y))).card < 6 := by convert hlt
    have hle := Finset.card_le_card hsub6
    omega
  obtain ⟨d0, hd0_nc⟩ := hex_nc
  have hcl := tile_noncorner_class (hfits (tau d0) (htau_mem d0).1) hx hy hd0_nc ⟨d0, (htau_mem d0).2⟩
  rcases hcl with hall6 | ⟨d, h0, h1, h2, hn3, hn4, hn5⟩
  · exfalso
    obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter] at ht
    obtain ⟨d, hd, _⟩ := tile_isCorner_iff_sector (hfits t ht.1) hx hy ht.2
    have heq : t = tau d0 :=
      (htau_uniq d t ⟨ht.1, hd⟩).trans (htau_uniq d (tau d0) ⟨(htau_mem d0).1, hall6 d⟩).symm
    rw [heq] at ht
    exact hd0_nc ht.2
  · -- tau d0 covers sectors d, d+1, d+2 and not d+3, d+4, d+5
    have htd : tau d = tau d0 := (htau_uniq d (tau d0) ⟨(htau_mem d0).1, h0⟩).symm
    have htd1 : tau (d + 1) = tau d0 := (htau_uniq (d + 1) (tau d0) ⟨(htau_mem d0).1, h1⟩).symm
    have htd2 : tau (d + 2) = tau d0 := (htau_uniq (d + 2) (tau d0) ⟨(htau_mem d0).1, h2⟩).symm
    -- So d, d+1, d+2 are NOT corners -> card ≤ 3
    have hdeg_le : (tiles.filter (fun t => t.isCorner (x, y))).card ≤ 3 := by
      have hsub3 : Finset.univ.filter (fun e : Fin 6 => (tau e).isCorner (x, y)) ⊆
          ({d + 3, d + 4, d + 5} : Finset (Fin 6)) := by
        intro e he
        rw [Finset.mem_filter] at he
        exact fin6_mem_tri
          (fun h => by rw [h, htd] at he; exact hd0_nc he.2)
          (fun h => by rw [h, htd1] at he; exact hd0_nc he.2)
          (fun h => by rw [h, htd2] at he; exact hd0_nc he.2)
      calc (tiles.filter (fun t => t.isCorner (x, y))).card
          ≤ ((Finset.univ.filter (fun e : Fin 6 => (tau e).isCorner (x, y))).image tau).card :=
            Finset.card_le_card hcor_sub
        _ ≤ (Finset.univ.filter (fun e : Fin 6 => (tau e).isCorner (x, y))).card :=
            Finset.card_image_le
        _ ≤ ({d + 3, d + 4, d + 5} : Finset (Fin 6)).card := Finset.card_le_card hsub3
        _ ≤ 3 := by
            refine (Finset.card_insert_le _ _).trans ?_
            refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
            simp
    -- Helper: tau d0 does NOT cover ray d+1 or d+2 (so NO tile covers ray d+1 or d+2!)
    have hray_not : ∀ r : Fin 6, (r = d + 1 ∨ r = d + 2) → ¬ rayCovers tiles x y r := by
      intro r hr hcovr
      have hsame : tau (prevSector r) = tau d0 ∧ tau r = tau d0 := by
        rw [prevSector_eq_sub_one]
        rcases hr with rfl | rfl
        · exact ⟨by simpa using htd, htd1⟩
        · exact ⟨by rw [fin6_add2_sub1]; exact htd1, htd2⟩
      have hmem_t : ∃ t ∈ tiles, tileRayCovers t x y r := by
        fin_cases r <;> exact hcovr
      rcases hmem_t with ⟨t, ht, hct⟩
      have hadj := ray_implies_adj_cell (hfits t ht) hx hy hct
      have ht_eq : t = tau d0 := by
        rcases hadj with h | h
        · rw [htau_uniq (prevSector r) t ⟨ht, h⟩, hsame.1]
        · rw [htau_uniq r t ⟨ht, h⟩, hsame.2]
      subst ht_eq
      -- Contradiction: a tile containing BOTH cells adjacent to ray r cannot cover ray r!
      have hboth : (tau d0).containsCell (sectorCell x y (prevSector r)).1
            (sectorCell x y (prevSector r)).2.1 (sectorCell x y (prevSector r)).2.2 ∧
          (tau d0).containsCell (sectorCell x y r).1 (sectorCell x y r).2.1
            (sectorCell x y r).2.2 := by
        rw [prevSector_eq_sub_one]
        rcases hr with rfl | rfl
        · exact ⟨by simpa using h0, h1⟩
        · exact ⟨by rw [fin6_add2_sub1]; exact h1, h2⟩
      have hf0 := hfits (tau d0) (htau_mem d0).1
      fin_cases r <;>
      · simp only [tileRayCovers, Tile.coversEdge, prevSector, sectorCell, Tile.containsCell, Tile.fits] at hct hboth hf0
        cases hdown : (tau d0).down <;> simp [hdown] at hct hboth hf0 <;> omega
    -- Show tau (d+4) IS a corner at (x, y) (so rays d+4 and d+5 are BOTH covered!)
    have hcor4 : (tau (d + 4)).isCorner (x, y) := by
      by_contra hnc4
      have hcl4 := tile_noncorner_class (hfits (tau (d + 4)) (htau_mem (d + 4)).1) hx hy hnc4
        ⟨d + 4, (htau_mem (d + 4)).2⟩
      have hne0 : tau (d + 4) ≠ tau d0 := fun h => by
        have := (htau_mem (d + 4)).2; rw [h] at this; exact hn4 this
      rcases hcl4 with hall4 | ⟨d', h0', h1', h2', _, _, _⟩
      · exact hne0 ((htau_uniq d (tau (d + 4)) ⟨(htau_mem (d + 4)).1, hall4 d⟩).trans htd)
      · -- d', d'+1, d'+2 must be disjoint from {d, d+1, d+2}, so d' = d + 3!
        have hdisj_d : ∀ e : Fin 6, (e = d ∨ e = d + 1 ∨ e = d + 2) →
            ¬ (tau (d + 4)).containsCell (sectorCell x y e).1 (sectorCell x y e).2.1 (sectorCell x y e).2.2 := by
          intro e he hc
          have hte : tau e = tau d0 := by rcases he with rfl | rfl | rfl; exacts [htd, htd1, htd2]
          exact hne0 ((htau_uniq e (tau (d + 4)) ⟨(htau_mem (d + 4)).1, hc⟩).trans hte)
        have hd'_eq : d' = d + 3 :=
          fin6_disj_tri
            (fun h => hdisj_d d (Or.inl rfl) (h ▸ h0'))
            (fun h => hdisj_d (d + 1) (Or.inr (Or.inl rfl)) (h ▸ h0'))
            (fun h => hdisj_d (d + 2) (Or.inr (Or.inr rfl)) (h ▸ h0'))
            (fun h => hdisj_d d (Or.inl rfl) (h ▸ h1'))
            (fun h => hdisj_d (d + 1) (Or.inr (Or.inl rfl)) (h ▸ h1'))
            (fun h => hdisj_d (d + 2) (Or.inr (Or.inr rfl)) (h ▸ h1'))
            (fun h => hdisj_d d (Or.inl rfl) (h ▸ h2'))
            (fun h => hdisj_d (d + 1) (Or.inr (Or.inl rfl)) (h ▸ h2'))
            (fun h => hdisj_d (d + 2) (Or.inr (Or.inr rfl)) (h ▸ h2'))
        subst hd'_eq
        -- Now tau d0 covers d, d+1, d+2 and tau(d+4) covers d+3, d+4, d+5 -> NO corners at (x, y)!
        obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
        rw [Finset.mem_filter] at ht
        obtain ⟨e, he, _⟩ := tile_isCorner_iff_sector (hfits t ht.1) hx hy ht.2
        have hteq : t = tau e := htau_uniq e t ⟨ht.1, he⟩
        subst hteq
        rcases fin6_cases_add d e with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [htd] at ht; exact hd0_nc ht.2
        · rw [htd1] at ht; exact hd0_nc ht.2
        · rw [htd2] at ht; exact hd0_nc ht.2
        · have : tau (d + 3) = tau (d + 4) := (htau_uniq (d + 3) (tau (d + 4)) ⟨(htau_mem (d + 4)).1, h0'⟩).symm
          rw [this] at ht; exact hnc4 ht.2
        · exact hnc4 ht.2
        · have : tau (d + 5) = tau (d + 4) := by
            rw [fin6_add3_add2]
            exact (htau_uniq (d + 3 + 2) (tau (d + 4)) ⟨(htau_mem (d + 4)).1, h2'⟩).symm
          rw [this] at ht; exact hnc4 ht.2
    have hcov45 := tile_corner_covers_rays (hfits (tau (d + 4)) (htau_mem (d + 4)).1) hx hy
      hcor4 (htau_mem (d + 4)).2 tiles (htau_mem (d + 4)).1
    refine ⟨hdeg_le, d, hray_not (d + 1) (Or.inl rfl), hcov45.1,
      hray_not (d + 2) (Or.inr rfl), (fin6_add4_add1 d) ▸ hcov45.2⟩

lemma bottom_boundary_local {m x : ℕ} {tiles : Finset Tile}
    (hfits : ∀ t ∈ tiles, t.fits m)
    (hcov : ∀ u v down, u + v + (if down then 2 else 1) ≤ m →
      ∃! t, t ∈ tiles ∧ t.containsCell u v down)
    (hx0 : 0 < x) (hxm : x < m)
    (hpos : 0 < (tiles.filter (fun t => t.isCorner (x, 0))).card) :
    (tiles.filter (fun t => t.isCorner (x, 0))).card ≤ 3 ∧
    coveredEdge tiles .fixedX x 0 ∧
    coveredEdge tiles .fixedSum x (x - 1) := by
  classical
  obtain ⟨t0, ⟨ht0, hc0⟩, hu0⟩ := hcov x 0 false (by simp; omega)
  obtain ⟨t1, ⟨ht1, hc1⟩, hu1⟩ := hcov (x - 1) 0 true (by simp; omega)
  obtain ⟨t2, ⟨ht2, hc2⟩, hu2⟩ := hcov (x - 1) 0 false (by simp; omega)
  have hsub : tiles.filter (fun t => t.isCorner (x, 0)) ⊆ {t0, t1, t2} := by
    intro t ht
    rw [Finset.mem_filter] at ht
    have hf := hfits t ht.1
    simp only [Tile.isCorner, Tile.fits, Prod.mk.injEq] at ht hf
    simp only [Finset.mem_insert, Finset.mem_singleton]
    cases hd : t.down <;> simp [hd] at ht hf
    · rcases ht.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; right; exact hu2 t ⟨ht.1, by simp [Tile.containsCell, hd]; omega⟩
      · omega
      · left; exact hu0 t ⟨ht.1, by simp [Tile.containsCell, hd]; omega⟩
    · rcases ht.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; left; exact hu1 t ⟨ht.1, by simp [Tile.containsCell, hd]; omega⟩
      · omega
      · omega
  have hdeg_le : (tiles.filter (fun t => t.isCorner (x, 0))).card ≤ 3 :=
    (Finset.card_le_card hsub).trans (by
      refine (Finset.card_insert_le _ _).trans ?_
      refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
      simp)
  have ht0_ne_t1 : t0 ≠ t1 := by
    intro heq; subst heq
    have hf := hfits t0 ht0
    have hnc : ¬ t0.isCorner (x, 0) := by
      simp only [Tile.containsCell, Tile.fits, Tile.isCorner, Prod.mk.injEq] at hc0 hc1 hf ⊢
      cases hd : t0.down <;> simp [hd] at hc0 hc1 hf ⊢ <;> omega
    have ht0_eq_t2 : t0 = t2 := hu2 t0 ⟨ht0, by
      simp only [Tile.containsCell, Tile.fits] at hc0 hc1 hf ⊢
      cases hd : t0.down <;> simp [hd] at hc0 hc1 hf ⊢ <;> omega⟩
    subst ht0_eq_t2
    obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
    have hmem := hsub ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl <;> exact hnc (Finset.mem_filter.mp ht).2
  have ht1_ne_t2 : t1 ≠ t2 := by
    intro heq; subst heq
    have hf := hfits t1 ht1
    have hnc : ¬ t1.isCorner (x, 0) := by
      simp only [Tile.containsCell, Tile.fits, Tile.isCorner, Prod.mk.injEq] at hc1 hc2 hf ⊢
      cases hd : t1.down <;> simp [hd] at hc1 hc2 hf ⊢ <;> omega
    have ht1_eq_t0 : t1 = t0 := hu0 t1 ⟨ht1, by
      simp only [Tile.containsCell, Tile.fits] at hc1 hc2 hf ⊢
      cases hd : t1.down <;> simp [hd] at hc1 hc2 hf ⊢ <;> omega⟩
    exact ht0_ne_t1 ht1_eq_t0.symm
  have hcov_x : coveredEdge tiles .fixedX x 0 := by
    refine ⟨t0, ht0, ?_⟩
    have hf := hfits t0 ht0
    have hnot1 : ¬ t0.containsCell (x - 1) 0 true := fun h => ht0_ne_t1 (hu1 t0 ⟨ht0, h⟩)
    simp only [Tile.containsCell, Tile.fits, Tile.coversEdge] at hc0 hf hnot1 ⊢
    cases hd : t0.down <;> simp [hd] at hc0 hf hnot1 ⊢ <;> omega
  have hcov_s : coveredEdge tiles .fixedSum x (x - 1) := by
    refine ⟨t2, ht2, ?_⟩
    have hf := hfits t2 ht2
    have hnot1 : ¬ t2.containsCell (x - 1) 0 true := fun h => ht1_ne_t2 (hu1 t2 ⟨ht2, h⟩).symm
    simp only [Tile.containsCell, Tile.fits, Tile.coversEdge] at hc2 hf hnot1 ⊢
    cases hd : t2.down <;> simp [hd] at hc2 hf hnot1 ⊢ <;> omega
  exact ⟨hdeg_le, hcov_x, hcov_s⟩

lemma left_boundary_local {m y : ℕ} {tiles : Finset Tile}
    (hfits : ∀ t ∈ tiles, t.fits m)
    (hcov : ∀ u v down, u + v + (if down then 2 else 1) ≤ m →
      ∃! t, t ∈ tiles ∧ t.containsCell u v down)
    (hy0 : 0 < y) (hym : y < m)
    (hpos : 0 < (tiles.filter (fun t => t.isCorner (0, y))).card) :
    (tiles.filter (fun t => t.isCorner (0, y))).card ≤ 3 ∧
    coveredEdge tiles .fixedY y 0 ∧
    coveredEdge tiles .fixedSum y 0 := by
  classical
  obtain ⟨t0, ⟨ht0, hc0⟩, hu0⟩ := hcov 0 y false (by simp; omega)
  obtain ⟨t1, ⟨ht1, hc1⟩, hu1⟩ := hcov 0 (y - 1) true (by simp; omega)
  obtain ⟨t2, ⟨ht2, hc2⟩, hu2⟩ := hcov 0 (y - 1) false (by simp; omega)
  have hsub : tiles.filter (fun t => t.isCorner (0, y)) ⊆ {t0, t1, t2} := by
    intro t ht
    rw [Finset.mem_filter] at ht
    have hf := hfits t ht.1
    simp only [Tile.isCorner, Tile.fits, Prod.mk.injEq] at ht hf
    simp only [Finset.mem_insert, Finset.mem_singleton]
    cases hd : t.down <;> simp [hd] at ht hf
    · rcases ht.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · omega
      · right; right; exact hu2 t ⟨ht.1, by simp [Tile.containsCell, hd]; omega⟩
      · left; exact hu0 t ⟨ht.1, by simp [Tile.containsCell, hd]; omega⟩
    · rcases ht.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · omega
      · right; left; exact hu1 t ⟨ht.1, by simp [Tile.containsCell, hd]; omega⟩
      · omega
  have hdeg_le : (tiles.filter (fun t => t.isCorner (0, y))).card ≤ 3 :=
    (Finset.card_le_card hsub).trans (by
      refine (Finset.card_insert_le _ _).trans ?_
      refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
      simp)
  have ht0_ne_t1 : t0 ≠ t1 := by
    intro heq; subst heq
    have hf := hfits t0 ht0
    have hnc : ¬ t0.isCorner (0, y) := by
      simp only [Tile.containsCell, Tile.fits, Tile.isCorner, Prod.mk.injEq] at hc0 hc1 hf ⊢
      cases hd : t0.down <;> simp [hd] at hc0 hc1 hf ⊢ <;> omega
    have ht0_eq_t2 : t0 = t2 := hu2 t0 ⟨ht0, by
      simp only [Tile.containsCell, Tile.fits] at hc0 hc1 hf ⊢
      cases hd : t0.down <;> simp [hd] at hc0 hc1 hf ⊢ <;> omega⟩
    subst ht0_eq_t2
    obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
    have hmem := hsub ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl <;> exact hnc (Finset.mem_filter.mp ht).2
  have ht1_ne_t2 : t1 ≠ t2 := by
    intro heq; subst heq
    have hf := hfits t1 ht1
    have hnc : ¬ t1.isCorner (0, y) := by
      simp only [Tile.containsCell, Tile.fits, Tile.isCorner, Prod.mk.injEq] at hc1 hc2 hf ⊢
      cases hd : t1.down <;> simp [hd] at hc1 hc2 hf ⊢ <;> omega
    have ht1_eq_t0 : t1 = t0 := hu0 t1 ⟨ht1, by
      simp only [Tile.containsCell, Tile.fits] at hc1 hc2 hf ⊢
      cases hd : t1.down <;> simp [hd] at hc1 hc2 hf ⊢ <;> omega⟩
    exact ht0_ne_t1 ht1_eq_t0.symm
  have hcov_y : coveredEdge tiles .fixedY y 0 := by
    refine ⟨t0, ht0, ?_⟩
    have hf := hfits t0 ht0
    have hnot1 : ¬ t0.containsCell 0 (y - 1) true := fun h => ht0_ne_t1 (hu1 t0 ⟨ht0, h⟩)
    simp only [Tile.containsCell, Tile.fits, Tile.coversEdge] at hc0 hf hnot1 ⊢
    cases hd : t0.down <;> simp [hd] at hc0 hf hnot1 ⊢ <;> omega
  have hcov_s : coveredEdge tiles .fixedSum y 0 := by
    refine ⟨t2, ht2, ?_⟩
    have hf := hfits t2 ht2
    have hnot1 : ¬ t2.containsCell 0 (y - 1) true := fun h => ht1_ne_t2 (hu1 t2 ⟨ht2, h⟩).symm
    simp only [Tile.containsCell, Tile.fits, Tile.coversEdge] at hc2 hf hnot1 ⊢
    cases hd : t2.down <;> simp [hd] at hc2 hf hnot1 ⊢ <;> omega
  exact ⟨hdeg_le, hcov_y, hcov_s⟩

lemma hyp_boundary_local {m x y : ℕ} {tiles : Finset Tile}
    (hfits : ∀ t ∈ tiles, t.fits m)
    (hcov : ∀ u v down, u + v + (if down then 2 else 1) ≤ m →
      ∃! t, t ∈ tiles ∧ t.containsCell u v down)
    (hx0 : 0 < x) (hy0 : 0 < y) (hxy : x + y = m)
    (hpos : 0 < (tiles.filter (fun t => t.isCorner (x, y))).card) :
    (tiles.filter (fun t => t.isCorner (x, y))).card ≤ 3 ∧
    coveredEdge tiles .fixedY y (x - 1) ∧
    coveredEdge tiles .fixedX x (y - 1) := by
  classical
  obtain ⟨t2, ⟨ht2, hc2⟩, hu2⟩ := hcov (x - 1) y false (by simp; omega)
  obtain ⟨t3, ⟨ht3, hc3⟩, hu3⟩ := hcov (x - 1) (y - 1) true (by simp; omega)
  obtain ⟨t4, ⟨ht4, hc4⟩, hu4⟩ := hcov x (y - 1) false (by simp; omega)
  have hsub : tiles.filter (fun t => t.isCorner (x, y)) ⊆ {t2, t3, t4} := by
    intro t ht
    rw [Finset.mem_filter] at ht
    have hf := hfits t ht.1
    simp only [Tile.isCorner, Tile.fits, Prod.mk.injEq] at ht hf
    simp only [Finset.mem_insert, Finset.mem_singleton]
    cases hd : t.down <;> simp [hd] at ht hf
    · rcases ht.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact hu2 t ⟨ht.1, by simp [Tile.containsCell, hd]; omega⟩
      · right; right; exact hu4 t ⟨ht.1, by simp [Tile.containsCell, hd]; omega⟩
      · omega
    · rcases ht.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · omega
      · omega
      · right; left; exact hu3 t ⟨ht.1, by simp [Tile.containsCell, hd]; omega⟩
  have hdeg_le : (tiles.filter (fun t => t.isCorner (x, y))).card ≤ 3 :=
    (Finset.card_le_card hsub).trans (by
      refine (Finset.card_insert_le _ _).trans ?_
      refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
      simp)
  have ht2_ne_t3 : t2 ≠ t3 := by
    intro heq; subst heq
    have hf := hfits t2 ht2
    have hnc : ¬ t2.isCorner (x, y) := by
      simp only [Tile.containsCell, Tile.fits, Tile.isCorner, Prod.mk.injEq] at hc2 hc3 hf ⊢
      cases hd : t2.down <;> simp [hd] at hc2 hc3 hf ⊢ <;> omega
    have ht2_eq_t4 : t2 = t4 := hu4 t2 ⟨ht2, by
      simp only [Tile.containsCell, Tile.fits] at hc2 hc3 hf ⊢
      cases hd : t2.down <;> simp [hd] at hc2 hc3 hf ⊢ <;> omega⟩
    subst ht2_eq_t4
    obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
    have hmem := hsub ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl <;> exact hnc (Finset.mem_filter.mp ht).2
  have ht3_ne_t4 : t3 ≠ t4 := by
    intro heq; subst heq
    have hf := hfits t3 ht3
    have hnc : ¬ t3.isCorner (x, y) := by
      simp only [Tile.containsCell, Tile.fits, Tile.isCorner, Prod.mk.injEq] at hc3 hc4 hf ⊢
      cases hd : t3.down <;> simp [hd] at hc3 hc4 hf ⊢ <;> omega
    have ht3_eq_t2 : t3 = t2 := hu2 t3 ⟨ht3, by
      simp only [Tile.containsCell, Tile.fits] at hc3 hc4 hf ⊢
      cases hd : t3.down <;> simp [hd] at hc3 hc4 hf ⊢ <;> omega⟩
    exact ht2_ne_t3 ht3_eq_t2.symm
  have hcov_y : coveredEdge tiles .fixedY y (x - 1) := by
    refine ⟨t2, ht2, ?_⟩
    have hf := hfits t2 ht2
    have hnot3 : ¬ t2.containsCell (x - 1) (y - 1) true := fun h => ht2_ne_t3 (hu3 t2 ⟨ht2, h⟩)
    simp only [Tile.containsCell, Tile.fits, Tile.coversEdge] at hc2 hf hnot3 ⊢
    cases hd : t2.down <;> simp [hd] at hc2 hf hnot3 ⊢ <;> omega
  have hcov_x : coveredEdge tiles .fixedX x (y - 1) := by
    refine ⟨t4, ht4, ?_⟩
    have hf := hfits t4 ht4
    have hnot3 : ¬ t4.containsCell (x - 1) (y - 1) true := fun h => ht3_ne_t4 (hu3 t4 ⟨ht4, h⟩).symm
    simp only [Tile.containsCell, Tile.fits, Tile.coversEdge] at hc4 hf hnot3 ⊢
    cases hd : t4.down <;> simp [hd] at hc4 hf hnot3 ⊢ <;> omega
  exact ⟨hdeg_le, hcov_y, hcov_x⟩

/-- Main linear bound: n ≤ 1 + (used interior lines).card. -/
lemma card_le_one_add_used_lines {n m : ℕ} {tiles : Finset Tile}
    (hm : 0 < m) (hcard : tiles.card = n)
    (hfits : ∀ t ∈ tiles, t.fits m)
    (hcov : ∀ u v down, u + v + (if down then 2 else 1) ≤ m →
      ∃! t, t ∈ tiles ∧ t.containsCell u v down)
    (hsep : IsSeparated tiles) :
    let allInt := (Finset.univ : Finset (Fin 3)) ×ˢ Finset.Ico 1 m
    let usedInt := allInt.filter (fun al => ∃ q < m, coveredEdge tiles (axisOfFin al.1) al.2 q)
    n ≤ 1 + usedInt.card := by
  classical
  intro allInt usedInt
  let P : Finset (ℕ × ℕ) :=
    (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter (fun p => p.1 + p.2 ≤ m)
  let outer : Finset (ℕ × ℕ) := {(0, 0), (m, 0), (0, m)}
  let P' : Finset (ℕ × ℕ) := P \ outer
  -- Step 1: ∑ p ∈ P, deg(p) = 3 * n
  have hsum_deg : ∑ p ∈ P, (tiles.filter (fun t => t.isCorner p)).card = 3 * n := by
    have h1 : ∀ t ∈ tiles, (P.filter (fun p => t.isCorner p)).card = 3 := by
      intro t ht
      have hf := hfits t ht
      have hset : P.filter (fun p => t.isCorner p) =
          {(t.i + t.s, t.j), (t.i, t.j + t.s),
           if t.down then (t.i + t.s, t.j + t.s) else (t.i, t.j)} := by
        ext ⟨x, y⟩
        rw [Finset.mem_filter]
        simp only [Finset.mem_insert, Finset.mem_singleton, Tile.isCorner]
        constructor
        · rintro ⟨_, hcor⟩; exact hcor
        · intro hcor
          refine ⟨?_, hcor⟩
          simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          rcases t with ⟨d, i, j, s⟩
          cases d <;> simp [Tile.fits] at hf hcor ⊢
          · rcases hcor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
          · rcases hcor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      rw [hset]
      have hs := hf.1
      cases hd : t.down <;> simp
      · rw [Finset.card_insert_of_notMem (by simp; omega),
            Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
      · rw [Finset.card_insert_of_notMem (by simp; omega),
            Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
    have hswap : ∑ p ∈ P, (tiles.filter (fun t => t.isCorner p)).card =
        ∑ t ∈ tiles, (P.filter (fun p => t.isCorner p)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, hcard, mul_comm]
  -- Step 2: outer corners contribute 3
  have houter_sub : outer ⊆ P := by
    intro p hp
    simp only [outer, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;>
      simp [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range] <;> omega
  have houter_sum : ∑ p ∈ outer, (tiles.filter (fun t => t.isCorner p)).card = 3 := by
    simp only [outer]
    rw [Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp; omega),
        Finset.sum_singleton]
    have h00 := deg_corner_zero_zero hm hfits hcov
    have hm0 := deg_corner_m_zero hm hfits hcov
    have h0m := deg_corner_zero_m hm hfits hcov
    have h00' : (tiles.filter (fun t => t.isCorner (0, 0))).card = 1 := by convert h00
    have hm0' : (tiles.filter (fun t => t.isCorner (m, 0))).card = 1 := by convert hm0
    have h0m' : (tiles.filter (fun t => t.isCorner (0, m))).card = 1 := by convert h0m
    omega
  have hP'_sum : ∑ p ∈ P', (tiles.filter (fun t => t.isCorner p)).card + 3 = 3 * n := by
    have hs := Finset.sum_sdiff houter_sub (f := fun p => (tiles.filter (fun t => t.isCorner p)).card)
    rw [houter_sum, hsum_deg] at hs
    exact hs
  -- Step 3: Endpoint map on usedInt × Bool
  let lineSet (al : Fin 3 × ℕ) : Finset ℕ :=
    (Finset.range m).filter (fun q => coveredEdge tiles (axisOfFin al.1) al.2 q)
  let E : Finset ((Fin 3 × ℕ) × Bool) := usedInt ×ˢ ({false, true} : Finset Bool)
  let endPt (e : (Fin 3 × ℕ) × Bool) : ℕ × ℕ :=
    if hne : (lineSet e.1).Nonempty then
      if e.2 then linePoint e.1.1 e.1.2 ((lineSet e.1).max' hne + 1)
      else linePoint e.1.1 e.1.2 ((lineSet e.1).min' hne)
    else (0, 0)
  have hE_card : E.card = 2 * usedInt.card := by
    simp [E, Finset.card_product, mul_comm]
  -- Left and right endpoint criteria
  have hleft_pt : ∀ (a : Fin 3) (line q : ℕ), 1 ≤ line → line < m →
      coveredEdge tiles (axisOfFin a) line q →
      (q = 0 ∨ ¬ coveredEdge tiles (axisOfFin a) line (q - 1)) →
      ((a, line), false) ∈ E ∧ endPt ((a, line), false) = linePoint a line q := by
    intro a line q h1 h2 hcovq hprev
    have hqm : q < m := coveredEdge_param_lt hfits hcovq
    have hmemS : q ∈ lineSet (a, line) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqm, hcovq⟩
    have hne : (lineSet (a, line)).Nonempty := ⟨q, hmemS⟩
    have hmin_eq : (lineSet (a, line)).min' hne = q := by
      apply le_antisymm (Finset.min'_le _ _ hmemS)
      by_contra hlt
      push Not at hlt
      have hmin_cov : coveredEdge tiles (axisOfFin a) line ((lineSet (a, line)).min' hne) :=
        (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
      have hq1 : coveredEdge tiles (axisOfFin a) line (q - 1) :=
        hsep.2 (axisOfFin a) line ((lineSet (a, line)).min' hne) q (q - 1) (by omega) (by omega)
          hmin_cov hcovq
      rcases hprev with rfl | hnp
      · omega
      · exact hnp hq1
    have hal_mem : (a, line) ∈ usedInt :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ a, Finset.mem_Ico.mpr ⟨h1, h2⟩⟩, ⟨q, hqm, hcovq⟩⟩
    refine ⟨Finset.mem_product.mpr ⟨hal_mem, by simp⟩, ?_⟩
    simp only [endPt, dif_pos hne, Bool.false_eq_true, ↓reduceIte, hmin_eq]
  have hright_pt : ∀ (a : Fin 3) (line q : ℕ), 1 ≤ line → line < m → 0 < q →
      coveredEdge tiles (axisOfFin a) line (q - 1) →
      ¬ coveredEdge tiles (axisOfFin a) line q →
      ((a, line), true) ∈ E ∧ endPt ((a, line), true) = linePoint a line q := by
    intro a line q h1 h2 hq0 hcovq hnotq
    have hqm : q - 1 < m := coveredEdge_param_lt hfits hcovq
    have hmemS : q - 1 ∈ lineSet (a, line) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqm, hcovq⟩
    have hne : (lineSet (a, line)).Nonempty := ⟨q - 1, hmemS⟩
    have hmax_eq : (lineSet (a, line)).max' hne + 1 = q := by
      have hle : q - 1 ≤ (lineSet (a, line)).max' hne := Finset.le_max' _ _ hmemS
      by_contra hne_q
      have hgt : q ≤ (lineSet (a, line)).max' hne := by omega
      have hmax_cov : coveredEdge tiles (axisOfFin a) line ((lineSet (a, line)).max' hne) :=
        (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
      exact hnotq (hsep.2 (axisOfFin a) line (q - 1) ((lineSet (a, line)).max' hne) q
        (by omega) hgt hcovq hmax_cov)
    have hal_mem : (a, line) ∈ usedInt :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ a, Finset.mem_Ico.mpr ⟨h1, h2⟩⟩, ⟨q - 1, hqm, hcovq⟩⟩
    refine ⟨Finset.mem_product.mpr ⟨hal_mem, by simp⟩, ?_⟩
    simp only [endPt, dif_pos hne, ↓reduceIte, hmax_eq]
  -- Step 4: Local inequality 2 * deg(p) ≤ 3 * endCount(p) at every p ∈ P'
  have hlocal : ∀ p ∈ P',
      2 * (tiles.filter (fun t => t.isCorner p)).card ≤
      3 * (E.filter (fun e => endPt e = p)).card := by
    intro ⟨x, y⟩ hp
    by_cases hpos : 0 < (tiles.filter (fun t => t.isCorner (x, y))).card
    · rw [Finset.mem_sdiff] at hp
      rcases hp with ⟨hpP, hpO⟩
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hpP
      simp only [outer, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hpO
      have hxy_le : x + y ≤ m := hpP.2
      -- Helper to conclude from deg ≤ 3 and two distinct elements of E mapping to (x, y)
      have finish : ∀ (e1 e2 : (Fin 3 × ℕ) × Bool),
          (tiles.filter (fun t => t.isCorner (x, y))).card ≤ 3 →
          e1 ∈ E → endPt e1 = (x, y) → e2 ∈ E → endPt e2 = (x, y) → e1 ≠ e2 →
          2 * (tiles.filter (fun t => t.isCorner (x, y))).card ≤
            3 * (E.filter (fun e => endPt e = (x, y))).card := by
        intro e1 e2 hd he1 hp1 he2 hp2 hne
        have h2 : 2 ≤ (E.filter (fun e => endPt e = (x, y))).card := by
          have hsub : ({e1, e2} : Finset _) ⊆ E.filter (fun e => endPt e = (x, y)) := by
            intro e he
            simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨he1, hp1⟩
            · exact Finset.mem_filter.mpr ⟨he2, hp2⟩
          calc 2 = ({e1, e2} : Finset _).card := by rw [Finset.card_pair hne]
            _ ≤ _ := Finset.card_le_card hsub
        omega
      by_cases hy0 : y = 0
      · subst hy0
        have hx1 : 0 < x := by omega
        have hxm : x < m := by omega
        obtain ⟨hd, hcx, hcs⟩ := bottom_boundary_local hfits hcov hx1 hxm hpos
        obtain ⟨he1, hp1⟩ := hleft_pt 0 x 0 hx1 hxm hcx (Or.inl rfl)
        obtain ⟨he2, hp2⟩ := hright_pt 2 x x hx1 hxm hx1 hcs fixedSum_not_covered_self
        exact finish _ _ hd he1 (by simpa [linePoint] using hp1) he2
          (by simpa [linePoint] using hp2) (by intro h; simp at h)
      · by_cases hx0 : x = 0
        · subst hx0
          have hy1 : 0 < y := by omega
          have hym : y < m := by omega
          obtain ⟨hd, hcy, hcs⟩ := left_boundary_local hfits hcov hy1 hym hpos
          obtain ⟨he1, hp1⟩ := hleft_pt 1 y 0 hy1 hym hcy (Or.inl rfl)
          obtain ⟨he2, hp2⟩ := hleft_pt 2 y 0 hy1 hym hcs (Or.inl rfl)
          exact finish _ _ hd he1 (by simpa [linePoint] using hp1) he2
            (by simpa [linePoint] using hp2) (by intro h; simp at h)
        · by_cases hhyp : x + y = m
          · have hx1 : 0 < x := by omega
            have hy1 : 0 < y := by omega
            obtain ⟨hd, hcy, hcx⟩ := hyp_boundary_local hfits hcov hx1 hy1 hhyp hpos
            have hny : ¬ coveredEdge tiles .fixedY y x := by
              rw [show x = m - y by omega]; exact fixedY_not_covered_sub hfits
            have hnx : ¬ coveredEdge tiles .fixedX x y := by
              rw [show y = m - x by omega]; exact fixedX_not_covered_sub hfits
            obtain ⟨he1, hp1⟩ := hright_pt 1 y x hy1 (by omega) hx1 hcy hny
            obtain ⟨he2, hp2⟩ := hright_pt 0 x y hx1 (by omega) hy1 hcx hnx
            exact finish _ _ hd he1 (by simpa [linePoint] using hp1) he2
              (by simpa [linePoint] using hp2) (by intro h; simp at h)
          · -- Strict interior
            have hx1 : 0 < x := by omega
            have hy1 : 0 < y := by omega
            have hxy_lt : x + y < m := by omega
            obtain ⟨hd, d, hn1, hc4, hn2, hc5⟩ := interior_vertex_local hfits hcov hsep hx1 hy1 hxy_lt hpos
            -- Helper: for any ray r with rayCov (r+3) and ¬ rayCov r, produce an endpoint on axis of r
            have hray_ep : ∀ r : Fin 6, ¬ rayCovers tiles x y r → rayCovers tiles x y (r + 3) →
                ∃ b : Bool,
                  let a : Fin 3 := match r with | 0 | 3 => 1 | 1 | 4 => 0 | 2 | 5 => 2
                  let l : ℕ := match r with | 0 | 3 => y | 1 | 4 => x | 2 | 5 => x + y
                  ((a, l), b) ∈ E ∧ endPt ((a, l), b) = (x, y) := by
              intro r hnr hcr
              fin_cases r
              · obtain ⟨he, hp⟩ := hright_pt 1 y x hy1 (by omega) hx1 hcr hnr
                exact ⟨true, he, by simpa [linePoint] using hp⟩
              · obtain ⟨he, hp⟩ := hright_pt 0 x y hx1 (by omega) hy1 hcr hnr
                exact ⟨true, he, by simpa [linePoint] using hp⟩
              · obtain ⟨he, hp⟩ := hleft_pt 2 (x + y) x (by omega) hxy_lt hcr (Or.inr hnr)
                exact ⟨false, he, by simpa [linePoint] using hp⟩
              · obtain ⟨he, hp⟩ := hleft_pt 1 y x hy1 (by omega) hcr (Or.inr hnr)
                exact ⟨false, he, by simpa [linePoint] using hp⟩
              · obtain ⟨he, hp⟩ := hleft_pt 0 x y hx1 (by omega) hcr (Or.inr hnr)
                exact ⟨false, he, by simpa [linePoint] using hp⟩
              · obtain ⟨he, hp⟩ := hright_pt 2 (x + y) x (by omega) hxy_lt hx1 hcr hnr
                exact ⟨true, he, by simpa [linePoint] using hp⟩
            obtain ⟨b1, he1, hp1⟩ := hray_ep (d + 1) hn1 (by rwa [fin6_add1_add3])
            obtain ⟨b2, he2, hp2⟩ := hray_ep (d + 2) hn2 (by rwa [fin6_add2_add3])
            refine finish _ _ hd he1 hp1 he2 hp2 ?_
            fin_cases d <;> intro heq <;> simp at heq
    · have h0 : (tiles.filter (fun t => t.isCorner (x, y))).card = 0 := by omega
      rw [h0]; omega
  -- Step 5: Sum local inequalities over P'
  have hsum_end : ∑ p ∈ P', (E.filter (fun e => endPt e = p)).card ≤ E.card := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    exact Finset.card_filter_le _ _
  have hchain : 2 * ∑ p ∈ P', (tiles.filter (fun t => t.isCorner p)).card ≤
      3 * (2 * usedInt.card) := by
    calc 2 * ∑ p ∈ P', (tiles.filter (fun t => t.isCorner p)).card
        = ∑ p ∈ P', 2 * (tiles.filter (fun t => t.isCorner p)).card := by rw [Finset.mul_sum]
      _ ≤ ∑ p ∈ P', 3 * (E.filter (fun e => endPt e = p)).card := Finset.sum_le_sum hlocal
      _ = 3 * ∑ p ∈ P', (E.filter (fun e => endPt e = p)).card := by rw [Finset.mul_sum]
      _ ≤ 3 * E.card := Nat.mul_le_mul_left 3 hsum_end
      _ = 3 * (2 * usedInt.card) := by rw [hE_card]
  omega

/-! #### Unused interior lines from corner tiles of size ≥ 2 -/

lemma unused_fixedSum_one_of_corner {m s : ℕ} {tiles : Finset Tile}
    (hm : 2 ≤ m) (hs : 2 ≤ s)
    (hfits : ∀ t ∈ tiles, t.fits m)
    (hcov : ∀ u v down, u + v + (if down then 2 else 1) ≤ m →
      ∃! t, t ∈ tiles ∧ t.containsCell u v down)
    (ht1 : (⟨false, 0, 0, s⟩ : Tile) ∈ tiles) :
    ∀ q, ¬ coveredEdge tiles .fixedSum 1 q := by
  rintro q ⟨t, ht, hc⟩
  have htf := (hfits t ht).1
  simp only [Tile.coversEdge] at hc
  cases hd : t.down
  · have h00 : t.containsCell 0 0 false := by
      simp [Tile.containsCell, hd]; omega
    have h10 : (⟨false, 0, 0, s⟩ : Tile).containsCell 0 0 false := by
      simp [Tile.containsCell]; omega
    obtain ⟨_, _, huniq⟩ := hcov 0 0 false (by simp; omega)
    have heq := (huniq t ⟨ht, h00⟩).trans (huniq ⟨false, 0, 0, s⟩ ⟨ht1, h10⟩).symm
    rw [heq] at hc; simp at hc; omega
  · have h00 : t.containsCell 0 0 true := by
      simp [Tile.containsCell, hd]; omega
    have h10 : (⟨false, 0, 0, s⟩ : Tile).containsCell 0 0 true := by
      simp [Tile.containsCell]; omega
    obtain ⟨_, _, huniq⟩ := hcov 0 0 true (by simp; omega)
    have heq := (huniq t ⟨ht, h00⟩).trans (huniq ⟨false, 0, 0, s⟩ ⟨ht1, h10⟩).symm
    rw [heq] at hd; exact Bool.false_ne_true hd

lemma unused_fixedX_sub_one_of_corner {m s : ℕ} {tiles : Finset Tile}
    (hm : 2 ≤ m) (hs : 2 ≤ s) (hsm : s ≤ m)
    (hfits : ∀ t ∈ tiles, t.fits m)
    (hcov : ∀ u v down, u + v + (if down then 2 else 1) ≤ m →
      ∃! t, t ∈ tiles ∧ t.containsCell u v down)
    (ht2 : (⟨false, m - s, 0, s⟩ : Tile) ∈ tiles) :
    ∀ q, ¬ coveredEdge tiles .fixedX (m - 1) q := by
  rintro q ⟨t, ht, hc⟩
  have htf := hfits t ht
  simp only [Tile.coversEdge, Tile.fits] at hc htf
  cases hd : t.down <;> simp [hd] at hc htf
  · have h00 : t.containsCell (m - 1) 0 false := by
      simp [Tile.containsCell, hd]; omega
    have h10 : (⟨false, m - s, 0, s⟩ : Tile).containsCell (m - 1) 0 false := by
      simp [Tile.containsCell]; omega
    obtain ⟨_, _, huniq⟩ := hcov (m - 1) 0 false (by simp; omega)
    have heq := (huniq t ⟨ht, h00⟩).trans (huniq ⟨false, m - s, 0, s⟩ ⟨ht2, h10⟩).symm
    rw [heq] at hc; simp at hc; omega
  · have h00 : t.containsCell (m - 2) 0 true := by
      simp [Tile.containsCell, hd]; omega
    have h10 : (⟨false, m - s, 0, s⟩ : Tile).containsCell (m - 2) 0 true := by
      simp [Tile.containsCell]; omega
    obtain ⟨_, _, huniq⟩ := hcov (m - 2) 0 true (by simp; omega)
    have heq := (huniq t ⟨ht, h00⟩).trans (huniq ⟨false, m - s, 0, s⟩ ⟨ht2, h10⟩).symm
    rw [heq] at hd; exact Bool.false_ne_true hd

lemma unused_fixedY_sub_one_of_corner {m s : ℕ} {tiles : Finset Tile}
    (hm : 2 ≤ m) (hs : 2 ≤ s) (hsm : s ≤ m)
    (hfits : ∀ t ∈ tiles, t.fits m)
    (hcov : ∀ u v down, u + v + (if down then 2 else 1) ≤ m →
      ∃! t, t ∈ tiles ∧ t.containsCell u v down)
    (ht3 : (⟨false, 0, m - s, s⟩ : Tile) ∈ tiles) :
    ∀ q, ¬ coveredEdge tiles .fixedY (m - 1) q := by
  rintro q ⟨t, ht, hc⟩
  have htf := hfits t ht
  simp only [Tile.coversEdge, Tile.fits] at hc htf
  cases hd : t.down <;> simp [hd] at hc htf
  · have h00 : t.containsCell 0 (m - 1) false := by
      simp [Tile.containsCell, hd]; omega
    have h10 : (⟨false, 0, m - s, s⟩ : Tile).containsCell 0 (m - 1) false := by
      simp [Tile.containsCell]; omega
    obtain ⟨_, _, huniq⟩ := hcov 0 (m - 1) false (by simp; omega)
    have heq := (huniq t ⟨ht, h00⟩).trans (huniq ⟨false, 0, m - s, s⟩ ⟨ht3, h10⟩).symm
    rw [heq] at hc; simp at hc; omega
  · have h00 : t.containsCell 0 (m - 2) true := by
      simp [Tile.containsCell, hd]; omega
    have h10 : (⟨false, 0, m - s, s⟩ : Tile).containsCell 0 (m - 2) true := by
      simp [Tile.containsCell]; omega
    obtain ⟨_, _, huniq⟩ := hcov 0 (m - 2) true (by simp; omega)
    have heq := (huniq t ⟨ht, h00⟩).trans (huniq ⟨false, 0, m - s, s⟩ ⟨ht3, h10⟩).symm
    rw [heq] at hd; exact Bool.false_ne_true hd

lemma card_le_three_mul_sub_four {n m : ℕ} (hm4 : 4 ≤ m) (h : Admits true n m) :
    n ≤ 3 * m - 4 := by
  rcases h with ⟨hm, tiles, hcard, hfits, hcov, hsep_imp⟩
  have hsep := hsep_imp rfl
  classical
  -- Identify the three outer corner tiles
  obtain ⟨t1, ⟨ht1, hc1⟩, _⟩ := hcov 0 0 false (by simp; omega)
  obtain ⟨t2, ⟨ht2, hc2⟩, _⟩ := hcov (m - 1) 0 false (by simp; omega)
  obtain ⟨t3, ⟨ht3, hc3⟩, _⟩ := hcov 0 (m - 1) false (by simp; omega)
  have ht1_eq : t1 = ⟨false, 0, 0, t1.s⟩ ∧ 1 ≤ t1.s ∧ t1.s ≤ m := by
    have hf := hfits t1 ht1
    cases t1 with
    | mk d i j s =>
      simp only [Tile.fits, Tile.containsCell] at hf hc1
      cases d <;> simp at hf hc1 ⊢ <;> omega
  have ht2_eq : t2 = ⟨false, m - t2.s, 0, t2.s⟩ ∧ 1 ≤ t2.s ∧ t2.s ≤ m := by
    have hf := hfits t2 ht2
    cases t2 with
    | mk d i j s =>
      simp only [Tile.fits, Tile.containsCell] at hf hc2
      cases d <;> simp at hf hc2 ⊢ <;> omega
  have ht3_eq : t3 = ⟨false, 0, m - t3.s, t3.s⟩ ∧ 1 ≤ t3.s ∧ t3.s ≤ m := by
    have hf := hfits t3 ht3
    cases t3 with
    | mk d i j s =>
      simp only [Tile.fits, Tile.containsCell] at hf hc3
      cases d <;> simp at hf hc3 ⊢ <;> omega
  -- Case split on whether at least two corner tiles have side 1
  by_cases h12 : t1.s = 1 ∧ t2.s = 1
  · have hmem1 : (⟨false, 0, 0, 1⟩ : Tile) ∈ tiles := by
      rw [← h12.1, ← ht1_eq.1]; exact ht1
    have hmem2 : (⟨false, m - 1, 0, 1⟩ : Tile) ∈ tiles := by
      rw [← h12.2, ← ht2_eq.1]; exact ht2
    have hn := card_eq_two_mul_of_two_unit_corners (by omega) hcard hfits hcov hsep hmem1 hmem2
    omega
  · by_cases h31 : t3.s = 1 ∧ t1.s = 1
    · -- Rotate once: t3 -> (0, 0), t1 -> (m, 0)
      obtain ⟨hcard', hfits', hcov', hsep'⟩ := rotTiles_admits hm hcard hfits hcov hsep
      have hmem1 : (⟨false, 0, 0, 1⟩ : Tile) ∈ tiles.image (rotTile m) := by
        refine Finset.mem_image.mpr ⟨t3, ht3, ?_⟩
        rw [ht3_eq.1, h31.1]; simp [rotTile]; omega
      have hmem2 : (⟨false, m - 1, 0, 1⟩ : Tile) ∈ tiles.image (rotTile m) := by
        refine Finset.mem_image.mpr ⟨t1, ht1, ?_⟩
        rw [ht1_eq.1, h31.2]; simp [rotTile]
      have hn := card_eq_two_mul_of_two_unit_corners (by omega) hcard' hfits' hcov' hsep' hmem1 hmem2
      omega
    · by_cases h23 : t2.s = 1 ∧ t3.s = 1
      · -- Rotate twice: t2 -> (0, 0), t3 -> (m, 0)
        obtain ⟨hcard1, hfits1, hcov1, hsep1⟩ := rotTiles_admits hm hcard hfits hcov hsep
        obtain ⟨hcard2, hfits2, hcov2, hsep2⟩ := rotTiles_admits hm hcard1 hfits1 hcov1 hsep1
        have hmem1 : (⟨false, 0, 0, 1⟩ : Tile) ∈ (tiles.image (rotTile m)).image (rotTile m) := by
          refine Finset.mem_image.mpr ⟨rotTile m t2, Finset.mem_image_of_mem _ ht2, ?_⟩
          rw [ht2_eq.1, h23.1]; simp [rotTile]; omega
        have hmem2 : (⟨false, m - 1, 0, 1⟩ : Tile) ∈ (tiles.image (rotTile m)).image (rotTile m) := by
          refine Finset.mem_image.mpr ⟨rotTile m t3, Finset.mem_image_of_mem _ ht3, ?_⟩
          rw [ht3_eq.1, h23.2]; simp [rotTile]; omega
        have hn := card_eq_two_mul_of_two_unit_corners (by omega) hcard2 hfits2 hcov2 hsep2 hmem1 hmem2
        omega
      · -- At least two of t1.s, t2.s, t3.s are ≥ 2, so at least 2 interior lines are unused!
        let allInt := (Finset.univ : Finset (Fin 3)) ×ˢ Finset.Ico 1 m
        let usedInt := allInt.filter (fun al => ∃ q < m, coveredEdge tiles (axisOfFin al.1) al.2 q)
        have hbound : n ≤ 1 + usedInt.card := card_le_one_add_used_lines hm hcard hfits hcov hsep
        have hall_card : allInt.card = 3 * (m - 1) := by
          simp [allInt, Finset.card_product]
        -- Helper: if two distinct elements u1, u2 ∈ allInt are not in usedInt, then usedInt.card ≤ 3*(m-1) - 2
        have hkill2 : ∀ (u1 u2 : Fin 3 × ℕ), u1 ∈ allInt → u2 ∈ allInt → u1 ≠ u2 →
            u1 ∉ usedInt → u2 ∉ usedInt → n ≤ 3 * m - 4 := by
          intro u1 u2 hu1 hu2 hne hnu1 hnu2
          have hsub : usedInt ⊆ allInt \ {u1, u2} := by
            intro x hx
            rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            refine ⟨(Finset.mem_filter.mp hx).1, ?_⟩
            rintro (rfl | rfl)
            · exact hnu1 hx
            · exact hnu2 hx
          have hpair_sub : ({u1, u2} : Finset _) ⊆ allInt := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hcard_le : usedInt.card ≤ allInt.card - 2 := by
            calc usedInt.card ≤ (allInt \ {u1, u2}).card := Finset.card_le_card hsub
              _ = allInt.card - ({u1, u2} ∩ allInt).card := Finset.card_sdiff
              _ = allInt.card - ({u1, u2} : Finset _).card := by rw [Finset.inter_eq_left.mpr hpair_sub]
              _ = allInt.card - 2 := by rw [Finset.card_pair hne]
          omega
        have hnu_s1 : 2 ≤ t1.s → ((2 : Fin 3), 1) ∉ usedInt := by
          intro hs hmem
          rcases (Finset.mem_filter.mp hmem).2 with ⟨q, _, hq⟩
          exact unused_fixedSum_one_of_corner (by omega) hs hfits hcov
            (by rw [← ht1_eq.1]; exact ht1) q hq
        have hnu_s2 : 2 ≤ t2.s → ((0 : Fin 3), m - 1) ∉ usedInt := by
          intro hs hmem
          rcases (Finset.mem_filter.mp hmem).2 with ⟨q, _, hq⟩
          exact unused_fixedX_sub_one_of_corner (by omega) hs ht2_eq.2.2 hfits hcov
            (by rw [← ht2_eq.1]; exact ht2) q hq
        have hnu_s3 : 2 ≤ t3.s → ((1 : Fin 3), m - 1) ∉ usedInt := by
          intro hs hmem
          rcases (Finset.mem_filter.mp hmem).2 with ⟨q, _, hq⟩
          exact unused_fixedY_sub_one_of_corner (by omega) hs ht3_eq.2.2 hfits hcov
            (by rw [← ht3_eq.1]; exact ht3) q hq
        have hmem_s1 : ((2 : Fin 3), 1) ∈ allInt := by simp [allInt]; omega
        have hmem_s2 : ((0 : Fin 3), m - 1) ∈ allInt := by simp [allInt]; omega
        have hmem_s3 : ((1 : Fin 3), m - 1) ∈ allInt := by simp [allInt]; omega
        by_cases hs1 : 2 ≤ t1.s
        · by_cases hs2 : 2 ≤ t2.s
          · exact hkill2 _ _ hmem_s1 hmem_s2 (by intro h; simp at h) (hnu_s1 hs1) (hnu_s2 hs2)
          · have hs3 : 2 ≤ t3.s := by omega
            exact hkill2 _ _ hmem_s1 hmem_s3 (by intro h; simp at h) (hnu_s1 hs1) (hnu_s3 hs3)
        · have hs2 : 2 ≤ t2.s := by omega
          have hs3 : 2 ≤ t3.s := by omega
          exact hkill2 _ _ hmem_s2 hmem_s3 (by intro h; simp at h) (hnu_s2 hs2) (hnu_s3 hs3)

/-! ### Part 3: Unrestricted upper bound via filling remaining cells with unit tiles -/

lemma card_cells_in_up_tile {m i j s : ℕ} (hfit : i + j + s ≤ m) :
    ((cellsFinset m).filter (fun c => (⟨false, i, j, s⟩ : Tile).containsCell c.1 c.2.1 c.2.2)).card =
      s ^ 2 := by
  let f : (ℕ × ℕ × Bool) → (ℕ × ℕ × Bool) := fun c => (c.1 + i, c.2.1 + j, c.2.2)
  have hfeq : (cellsFinset m).filter (fun c => (⟨false, i, j, s⟩ : Tile).containsCell c.1 c.2.1 c.2.2) =
      (cellsFinset s).image f := by
    ext ⟨u, v, d⟩
    rw [Finset.mem_filter, Finset.mem_image, mem_cellsFinset]
    constructor
    · rintro ⟨_, hc⟩
      simp only [Tile.containsCell, Bool.false_eq_true, ↓reduceIte] at hc
      refine ⟨(u - i, v - j, d), ?_, ?_⟩
      · rw [mem_cellsFinset, cellIn]
        cases d <;> simp at hc ⊢ <;> omega
      · simp [f]; omega
    · rintro ⟨⟨u0, v0, d0⟩, h0, h⟩
      rw [mem_cellsFinset, cellIn] at h0
      simp only [f, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [cellIn]; cases d0 <;> simp at h0 ⊢ <;> omega
      · simp only [Tile.containsCell, Bool.false_eq_true, ↓reduceIte]
        cases d0 <;> simp at h0 ⊢ <;> omega
  rw [hfeq, Finset.card_image_of_injective _ (fun ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ h => by
    simp [f] at h; rcases h with ⟨h1, h2, rfl⟩; refine Prod.ext (by omega) (Prod.ext (by omega) rfl)),
    card_cellsFinset]

lemma admits_false_fillWithUnits {m : ℕ} (hm : 0 < m) (B : Finset Tile)
    (hup : ∀ t ∈ B, t.down = false ∧ 2 ≤ t.s ∧ t.fits m)
    (hdisj : ∀ t1 ∈ B, ∀ t2 ∈ B, t1 ≠ t2 →
      ∀ u v down, ¬ (t1.containsCell u v down ∧ t2.containsCell u v down)) :
    Admits false (B.card + (m ^ 2 - ∑ t ∈ B, t.s ^ 2)) m := by
  classical
  let remCells := (cellsFinset m).filter (fun c => ∀ t ∈ B, ¬ t.containsCell c.1 c.2.1 c.2.2)
  let mkUnit : (ℕ × ℕ × Bool) → Tile := fun c => ⟨c.2.2, c.1, c.2.1, 1⟩
  let U := remCells.image mkUnit
  let tiles := B ∪ U
  have hmk_inj : Function.Injective mkUnit := by
    intro ⟨u1, v1, d1⟩ ⟨u2, v2, d2⟩ h
    simp [mkUnit] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rfl
  have hBU_disj : Disjoint B U := by
    rw [Finset.disjoint_left]
    intro t htB htU
    rcases Finset.mem_image.mp htU with ⟨c, _, rfl⟩
    have := (hup (mkUnit c) htB).2.1
    simp [mkUnit] at this
  -- Compute remCells.card = m^2 - ∑ t ∈ B, t.s^2
  have hcovB_eq : (cellsFinset m).filter (fun c => ∃ t ∈ B, t.containsCell c.1 c.2.1 c.2.2) =
      B.biUnion (fun t => (cellsFinset m).filter (fun c => t.containsCell c.1 c.2.1 c.2.2)) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hc, t, ht, hct⟩; exact ⟨t, ht, hc, hct⟩
    · rintro ⟨t, ht, hc, hct⟩; exact ⟨hc, t, ht, hct⟩
  have hpw : (B : Set Tile).PairwiseDisjoint
      (fun t => (cellsFinset m).filter (fun c => t.containsCell c.1 c.2.1 c.2.2)) := by
    intro t1 ht1 t2 ht2 hne
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro ⟨u, v, d⟩ h1 h2
    exact hdisj t1 ht1 t2 ht2 hne u v d ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
  have hcovB_card : ((cellsFinset m).filter (fun c => ∃ t ∈ B, t.containsCell c.1 c.2.1 c.2.2)).card =
      ∑ t ∈ B, t.s ^ 2 := by
    rw [hcovB_eq, Finset.card_biUnion hpw]
    refine Finset.sum_congr rfl (fun t ht => ?_)
    have htu := hup t ht
    have hteq : t = ⟨false, t.i, t.j, t.s⟩ := by
      rcases t with ⟨d, i, j, s⟩; simp at htu; rcases htu with ⟨rfl, _, _⟩; rfl
    have hfit : t.i + t.j + t.s ≤ m := by
      have := htu.2.2.2; simp [htu.1] at this; exact this
    conv_lhs => rw [hteq]
    exact card_cells_in_up_tile hfit
  have hrem_card : remCells.card = m ^ 2 - ∑ t ∈ B, t.s ^ 2 := by
    let covB := (cellsFinset m).filter (fun c => ∃ t ∈ B, t.containsCell c.1 c.2.1 c.2.2)
    have hdisj_cr : Disjoint covB remCells := by
      rw [Finset.disjoint_left]
      intro c h1 h2
      rcases (Finset.mem_filter.mp h1).2 with ⟨t, ht, hct⟩
      exact (Finset.mem_filter.mp h2).2 t ht hct
    have hunion : covB ∪ remCells = cellsFinset m := by
      ext c
      simp only [Finset.mem_union, Finset.mem_filter, covB, remCells]
      constructor
      · rintro (⟨hc, _⟩ | ⟨hc, _⟩); exacts [hc, hc]
      · intro hc
        by_cases h : ∃ t ∈ B, t.containsCell c.1 c.2.1 c.2.2
        · exact Or.inl ⟨hc, h⟩
        · push Not at h; exact Or.inr ⟨hc, h⟩
    have hpart : covB.card + remCells.card = (cellsFinset m).card := by
      rw [← Finset.card_union_of_disjoint hdisj_cr, hunion]
    rw [card_cellsFinset, hcovB_card] at hpart
    omega
  refine ⟨hm, tiles, ?_, ?_, ?_, fun h => Bool.false_ne_true h |>.elim⟩
  · rw [Finset.card_union_of_disjoint hBU_disj, Finset.card_image_of_injective _ hmk_inj, hrem_card]
  · intro t ht
    rcases Finset.mem_union.mp ht with ht | ht
    · exact (hup t ht).2.2
    · rcases Finset.mem_image.mp ht with ⟨⟨u, v, d⟩, hc, rfl⟩
      have hcm := (Finset.mem_filter.mp hc).1
      rw [mem_cellsFinset, cellIn] at hcm
      simp only [mkUnit, Tile.fits]
      cases d <;> simp at hcm ⊢ <;> omega
  · intro u v down huv
    have hunit_iff : ∀ u' v' d', (mkUnit (u', v', d')).containsCell u v down ↔
        u' = u ∧ v' = v ∧ d' = down := by
      intro u' v' d'
      simp only [mkUnit, Tile.containsCell]
      cases d' <;> cases down <;> simp <;> omega
    by_cases hex : ∃ t ∈ B, t.containsCell u v down
    · rcases hex with ⟨t0, ht0, hc0⟩
      refine ⟨t0, ⟨Finset.mem_union_left _ ht0, hc0⟩, ?_⟩
      rintro t ⟨ht, hc⟩
      rcases Finset.mem_union.mp ht with ht | ht
      · by_contra hne
        exact hdisj t ht t0 ht0 hne u v down ⟨hc, hc0⟩
      · rcases Finset.mem_image.mp ht with ⟨⟨u', v', d'⟩, hrem, rfl⟩
        rw [hunit_iff] at hc
        rcases hc with ⟨rfl, rfl, rfl⟩
        exact absurd hc0 ((Finset.mem_filter.mp hrem).2 t0 ht0)
    · push Not at hex
      have hrem : (u, v, down) ∈ remCells :=
        Finset.mem_filter.mpr ⟨mem_cellsFinset.mpr huv, hex⟩
      refine ⟨mkUnit (u, v, down), ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hrem),
        (hunit_iff u v down).mpr ⟨rfl, rfl, rfl⟩⟩, ?_⟩
      rintro t ⟨ht, hc⟩
      rcases Finset.mem_union.mp ht with ht | ht
      · exact absurd hc (hex t ht)
      · rcases Finset.mem_image.mp ht with ⟨⟨u', v', d'⟩, _, rfl⟩
        rw [hunit_iff] at hc
        rcases hc with ⟨rfl, rfl, rfl⟩
        rfl

lemma admits_false_parametric {m c : ℕ} (hm4 : 4 ≤ m) (h2c : 2 * c ≤ m) :
    Admits false (4 * m - 3 - 3 * c) m := by
  classical
  let bigT : Tile := ⟨false, 0, 2, m - 2⟩
  let twoTiles : Finset Tile := (Finset.range c).image (fun r => ⟨false, 2 * r, 0, 2⟩)
  let B : Finset Tile := insert bigT twoTiles
  have hnot_mem : bigT ∉ twoTiles := by
    intro h
    rcases Finset.mem_image.mp h with ⟨r, _, h⟩
    simp [bigT] at h
  have hB_card : B.card = c + 1 := by
    rw [Finset.card_insert_of_notMem hnot_mem,
        Finset.card_image_of_injective _ (fun a b h => by simp at h; omega),
        Finset.card_range]
  have hB_sum : ∑ t ∈ B, t.s ^ 2 = (m - 2) ^ 2 + 4 * c := by
    rw [Finset.sum_insert hnot_mem,
        Finset.sum_image (fun a _ b _ h => by simp at h; omega)]
    simp [bigT]
    ring
  have hup : ∀ t ∈ B, t.down = false ∧ 2 ≤ t.s ∧ t.fits m := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact ⟨rfl, by simp [bigT]; omega, by simp [bigT, Tile.fits]; omega⟩
    · rcases Finset.mem_image.mp ht with ⟨r, hr, rfl⟩
      rw [Finset.mem_range] at hr
      exact ⟨rfl, by simp, by simp [Tile.fits]; omega⟩
  have hdisj : ∀ t1 ∈ B, ∀ t2 ∈ B, t1 ≠ t2 →
      ∀ u v down, ¬ (t1.containsCell u v down ∧ t2.containsCell u v down) := by
    intro t1 ht1 t2 ht2 hne u v down ⟨hc1, hc2⟩
    rcases Finset.mem_insert.mp ht1 with rfl | ht1 <;>
    rcases Finset.mem_insert.mp ht2 with rfl | ht2
    · exact hne rfl
    · rcases Finset.mem_image.mp ht2 with ⟨r, _, rfl⟩
      simp only [bigT, Tile.containsCell] at hc1 hc2
      cases down <;> simp at hc1 hc2 <;> omega
    · rcases Finset.mem_image.mp ht1 with ⟨r, _, rfl⟩
      simp only [bigT, Tile.containsCell] at hc1 hc2
      cases down <;> simp at hc1 hc2 <;> omega
    · rcases Finset.mem_image.mp ht1 with ⟨r1, _, rfl⟩
      rcases Finset.mem_image.mp ht2 with ⟨r2, _, rfl⟩
      have hr : r1 ≠ r2 := fun h => hne (by rw [h])
      simp only [Tile.containsCell] at hc1 hc2
      cases down <;> simp at hc1 hc2 <;> omega
  have hAd := admits_false_fillWithUnits (by omega) B hup hdisj
  have hcount : B.card + (m ^ 2 - ∑ t ∈ B, t.s ^ 2) = 4 * m - 3 - 3 * c := by
    rw [hB_card, hB_sum]
    have hsq : (m - 2) ^ 2 + 4 * m = m ^ 2 + 4 := by
      zify [show 2 ≤ m by omega]; ring
    omega
  rwa [hcount] at hAd

lemma admits_false_16 : Admits false 16 4 := by
  have h := admits_false_fillWithUnits (m := 4) (by omega) ∅ (by simp) (by simp)
  simpa using h

lemma admits_false_20 : Admits false 20 6 := by
  let B : Finset Tile := {⟨false, 0, 3, 3⟩, ⟨false, 3, 0, 3⟩}
  have hup : ∀ t ∈ B, t.down = false ∧ 2 ≤ t.s ∧ t.fits 6 := by
    intro t ht
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> simp [Tile.fits]
  have hdisj : ∀ t1 ∈ B, ∀ t2 ∈ B, t1 ≠ t2 →
      ∀ u v down, ¬ (t1.containsCell u v down ∧ t2.containsCell u v down) := by
    intro t1 ht1 t2 ht2 hne u v down ⟨hc1, hc2⟩
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at ht1 ht2
    rcases ht1 with rfl | rfl <;> rcases ht2 with rfl | rfl
    · exact hne rfl
    · simp only [Tile.containsCell] at hc1 hc2; cases down <;> simp at hc1 hc2 <;> omega
    · simp only [Tile.containsCell] at hc1 hc2; cases down <;> simp at hc1 hc2 <;> omega
    · exact hne rfl
  have h := admits_false_fillWithUnits (m := 6) (by omega) B hup hdisj
  have hc : B.card + (6 ^ 2 - ∑ t ∈ B, t.s ^ 2) = 20 := by
    simp [B]
  rwa [hc] at h

lemma exists_admits_false_lt {n : ℕ} (hn : 12 < n) :
    ∃ m : ℕ, Admits false n m ∧ 3 * m < n + 4 := by
  by_cases hmod1 : n % 4 = 1
  · let m := (n + 3) / 4
    have hm4 : 4 ≤ m := by omega
    have hn_eq : 4 * m - 3 - 3 * 0 = n := by omega
    refine ⟨m, ?_, by omega⟩
    rw [← hn_eq]
    exact admits_false_parametric hm4 (by omega)
  · by_cases hmod2 : n % 4 = 2
    · let m := (n + 6) / 4
      have hm4 : 4 ≤ m := by omega
      have hn_eq : 4 * m - 3 - 3 * 1 = n := by omega
      refine ⟨m, ?_, by omega⟩
      rw [← hn_eq]
      exact admits_false_parametric hm4 (by omega)
    · by_cases hmod3 : n % 4 = 3
      · let m := (n + 9) / 4
        have hm4 : 4 ≤ m := by omega
        have hn_eq : 4 * m - 3 - 3 * 2 = n := by omega
        refine ⟨m, ?_, by omega⟩
        rw [← hn_eq]
        exact admits_false_parametric hm4 (by omega)
      · -- n % 4 = 0
        by_cases h16 : n = 16
        · subst h16; exact ⟨4, admits_false_16, by omega⟩
        · by_cases h20 : n = 20
          · subst h20; exact ⟨6, admits_false_20, by omega⟩
          · let m := (n + 12) / 4
            have hm4 : 4 ≤ m := by omega
            have h2c : 2 * 3 ≤ m := by omega
            have hn_eq : 4 * m - 3 - 3 * 3 = n := by omega
            refine ⟨m, ?_, by omega⟩
            rw [← hn_eq]
            exact admits_false_parametric hm4 h2c

/-! ### Part 4: Main Theorem -/

theorem main_proof : ∀ n : ℕ, 12 < n → minSide false n < minSide true n := by
  intro n hn
  classical
  have htrue : ∃ m : ℕ, Admits true n m := exists_admits_true n (by omega)
  obtain ⟨mf, hmf_ad, hmf_lt⟩ := exists_admits_false_lt hn
  have hfalse : ∃ m : ℕ, Admits false n m := ⟨mf, hmf_ad⟩
  have hm_true_eq : minSide true n = Nat.find htrue := by
    simp only [minSide, dif_pos htrue]
  have hm_false_eq : minSide false n = Nat.find hfalse := by
    simp only [minSide, dif_pos hfalse]
  have hm_true_spec : Admits true n (minSide true n) := by
    rw [hm_true_eq]; exact Nat.find_spec htrue
  have hsq : n ≤ (minSide true n) ^ 2 := card_le_sq hm_true_spec
  have hm4 : 4 ≤ minSide true n := by nlinarith
  have hlin : n ≤ 3 * minSide true n - 4 := card_le_three_mul_sub_four hm4 hm_true_spec
  have hmf_le : minSide false n ≤ mf := by
    rw [hm_false_eq]; exact Nat.find_min' hfalse hmf_ad
  omega

end OMA.A300001Proof

open OMA.A300001Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a300001.main :=
  main_proof

