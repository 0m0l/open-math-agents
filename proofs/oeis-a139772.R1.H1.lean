import OMAReductions.R_oeis_a139772_R1

-- Step oeis-a139772.R1.H1: hypothesis H1 of reduction oeis-a139772.R1
-- Credit: @rongou

namespace TrimerBulk

open OMA.S_oeis_a139772 Filter Topology Asymptotics

noncomputable def tilings (n : ℕ) : Finset (Finset (ℕ × ℕ × Bool)) :=
  (placements n).powerset.filter (fun S =>
    ∀ c ∈ Finset.range (3 * n) ×ˢ Finset.range (3 * n),
      (S.filter (fun p => c ∈ cells p)).card = 1)

lemma a_eq_card_tilings (n : ℕ) : a n = (tilings n).card := rfl

lemma mem_tilings_iff {n : ℕ} {S : Finset (ℕ × ℕ × Bool)} :
    S ∈ tilings n ↔
      S ⊆ placements n ∧
      ∀ c ∈ Finset.range (3 * n) ×ˢ Finset.range (3 * n),
        (S.filter (fun p => c ∈ cells p)).card = 1 := by
  simp [tilings]

lemma mem_cells_true {i j : ℕ} {c : ℕ × ℕ} :
    c ∈ cells (i, j, true) ↔ c = (i, j) ∨ c = (i, j + 1) ∨ c = (i, j + 2) := by
  simp [cells]

lemma mem_cells_false {i j : ℕ} {c : ℕ × ℕ} :
    c ∈ cells (i, j, false) ↔ c = (i, j) ∨ c = (i + 1, j) ∨ c = (i + 2, j) := by
  simp [cells]

lemma anchor_mem_cells (p : ℕ × ℕ × Bool) : (p.1, p.2.1) ∈ cells p := by
  rcases p with ⟨i, j, b⟩
  cases b <;> simp [cells]

lemma card_cells (p : ℕ × ℕ × Bool) : (cells p).card = 3 := by
  rcases p with ⟨i, j, b⟩
  cases b
  · simp only [cells, Bool.false_eq_true, ↓reduceIte]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp
    · simp
  · simp only [cells, ↓reduceIte]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp
    · simp

lemma mem_placements_iff {n : ℕ} {p : ℕ × ℕ × Bool} :
    p ∈ placements n ↔
      (p.2.2 = true ∧ p.1 < 3 * n ∧ p.2.1 + 2 < 3 * n) ∨
      (p.2.2 = false ∧ p.1 + 2 < 3 * n ∧ p.2.1 < 3 * n) := by
  rcases p with ⟨i, j, b⟩
  simp only [placements, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Finset.mem_univ, and_true]
  cases b
  · simp only [Bool.false_eq_true, false_and, true_and, false_or, mem_cells_false]
    constructor
    · rintro ⟨⟨_, _⟩, h⟩
      have h2 := h (i + 2, j) (Or.inr (Or.inr rfl))
      exact ⟨h2.1, h2.2⟩
    · rintro ⟨hi, hj⟩
      refine ⟨⟨by omega, hj⟩, ?_⟩
      rintro c (rfl | rfl | rfl) <;> exact ⟨by omega, by omega⟩
  · simp only [true_and, Bool.true_eq_false, false_and, or_false, mem_cells_true]
    constructor
    · rintro ⟨⟨_, _⟩, h⟩
      have h2 := h (i, j + 2) (Or.inr (Or.inr rfl))
      exact ⟨h2.1, h2.2⟩
    · rintro ⟨hi, hj⟩
      refine ⟨⟨hi, by omega⟩, ?_⟩
      rintro c (rfl | rfl | rfl) <;> exact ⟨by omega, by omega⟩

lemma cells_subset_grid {n : ℕ} {p : ℕ × ℕ × Bool} (hp : p ∈ placements n) :
    cells p ⊆ Finset.range (3 * n) ×ˢ Finset.range (3 * n) := by
  intro c hc
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
  simp only [placements, Finset.mem_filter] at hp
  exact hp.2 c hc

lemma tiling_disjoint {n : ℕ} {S : Finset (ℕ × ℕ × Bool)} (hS : S ∈ tilings n)
    {p q : ℕ × ℕ × Bool} (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q) :
    Disjoint (cells p) (cells q) := by
  rw [Finset.disjoint_left]
  intro c hcp hcq
  rw [mem_tilings_iff] at hS
  have hc : c ∈ Finset.range (3 * n) ×ˢ Finset.range (3 * n) :=
    cells_subset_grid (hS.1 hp) hcp
  have hcard1 := hS.2 c hc
  have hsub : ({p, q} : Finset (ℕ × ℕ × Bool)) ⊆ S.filter (fun r => c ∈ cells r) := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rw [Finset.mem_filter]
    rcases hr with rfl | rfl
    · exact ⟨hp, hcp⟩
    · exact ⟨hq, hcq⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_pair hpq, hcard1] at hle
  omega

lemma tiling_biUnion_cells {n : ℕ} {S : Finset (ℕ × ℕ × Bool)} (hS : S ∈ tilings n) :
    S.biUnion cells = Finset.range (3 * n) ×ˢ Finset.range (3 * n) := by
  rw [mem_tilings_iff] at hS
  ext c
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨p, hp, hcp⟩
    exact cells_subset_grid (hS.1 hp) hcp
  · intro hc
    have hcard := hS.2 c hc
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < (S.filter (fun p => c ∈ cells p)).card)
    rw [Finset.mem_filter] at hp
    exact ⟨p, hp.1, hp.2⟩

lemma tiling_card {n : ℕ} {S : Finset (ℕ × ℕ × Bool)} (hS : S ∈ tilings n) :
    S.card = 3 * n ^ 2 := by
  have hdisj : (S : Set (ℕ × ℕ × Bool)).PairwiseDisjoint cells := fun p hp q hq hpq =>
    tiling_disjoint hS hp hq hpq
  have hbi := Finset.card_biUnion hdisj
  rw [tiling_biUnion_cells hS, Finset.card_product, Finset.card_range] at hbi
  have hsum : ∑ p ∈ S, (cells p).card = S.card * 3 := by
    simp [card_cells]
  rw [hsum] at hbi
  have hsq : 3 * n * (3 * n) = 3 * (3 * n ^ 2) := by ring
  omega

-- ============================================================================
-- PART 1: 0 < a n via all-horizontal tiling
-- ============================================================================

def horizTiling (n : ℕ) : Finset (ℕ × ℕ × Bool) :=
  (Finset.range (3 * n) ×ˢ Finset.range n).image (fun ij => (ij.1, 3 * ij.2, true))

lemma horizTiling_mem (n : ℕ) : horizTiling n ∈ tilings n := by
  rw [mem_tilings_iff]
  constructor
  · intro p hp
    simp only [horizTiling, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hp
    obtain ⟨⟨i, j⟩, ⟨hi, hj⟩, rfl⟩ := hp
    rw [mem_placements_iff]
    left
    dsimp only
    exact ⟨rfl, hi, by omega⟩
  · intro c hc
    rcases c with ⟨r, k⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hc
    have hflt : (horizTiling n).filter (fun p => (r, k) ∈ cells p) = {(r, 3 * (k / 3), true)} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_singleton, horizTiling, Finset.mem_image,
        Finset.mem_product, Finset.mem_range]
      constructor
      · rintro ⟨⟨⟨i, j⟩, ⟨hi, hj⟩, rfl⟩, hmem⟩
        rw [mem_cells_true] at hmem
        rcases hmem with h | h | h <;>
        · rcases Prod.mk.inj h with ⟨h1, h2⟩
          dsimp only at h1 h2
          exact Prod.ext h1.symm (Prod.ext (by dsimp only; omega) rfl)
      · rintro rfl
        refine ⟨⟨⟨r, k / 3⟩, ⟨hc.1, by omega⟩, rfl⟩, ?_⟩
        rw [mem_cells_true]
        have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
        rcases hmod with h | h | h
        · left; exact Prod.ext rfl (by omega)
        · right; left; exact Prod.ext rfl (by omega)
        · right; right; exact Prod.ext rfl (by omega)
    rw [hflt, Finset.card_singleton]

lemma a_pos (n : ℕ) : 0 < a n := by
  rw [a_eq_card_tilings]
  exact Finset.card_pos.mpr ⟨horizTiling n, horizTiling_mem n⟩

-- ============================================================================
-- PART 2: a n ≤ 8 ^ (n ^ 2) via lexicographic-anchor orientation encoding
-- ============================================================================

def cellKey (n : ℕ) (c : ℕ × ℕ) : ℕ := c.1 * (3 * n) + c.2

lemma cellKey_inj {n : ℕ} {c1 c2 : ℕ × ℕ}
    (h1 : c1 ∈ Finset.range (3 * n) ×ˢ Finset.range (3 * n))
    (h2 : c2 ∈ Finset.range (3 * n) ×ˢ Finset.range (3 * n))
    (heq : cellKey n c1 = cellKey n c2) : c1 = c2 := by
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at h1 h2
  dsimp [cellKey] at heq
  have hfst : c1.1 = c2.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (c1.1 + 1) * (3 * n) ≤ c2.1 * (3 * n) := Nat.mul_le_mul_right _ hlt
      nlinarith
    · have : (c2.1 + 1) * (3 * n) ≤ c1.1 * (3 * n) := Nat.mul_le_mul_right _ hgt
      nlinarith
  exact Prod.ext hfst (by nlinarith)

lemma anchor_le_cellKey (n : ℕ) (p : ℕ × ℕ × Bool) {c : ℕ × ℕ} (hc : c ∈ cells p) :
    cellKey n (p.1, p.2.1) ≤ cellKey n c := by
  rcases p with ⟨i, j, b⟩
  cases b
  · rw [mem_cells_false] at hc
    rcases hc with rfl | rfl | rfl <;> dsimp [cellKey] <;> nlinarith
  · rw [mem_cells_true] at hc
    rcases hc with rfl | rfl | rfl <;> dsimp [cellKey] <;> omega

lemma tile_key_inj {n : ℕ} {S : Finset (ℕ × ℕ × Bool)} (hS : S ∈ tilings n)
    {p q : ℕ × ℕ × Bool} (hp : p ∈ S) (hq : q ∈ S)
    (heq : cellKey n (p.1, p.2.1) = cellKey n (q.1, q.2.1)) : p = q := by
  by_contra hpq
  have hdisj := tiling_disjoint hS hp hq hpq
  rw [mem_tilings_iff] at hS
  have hp_in := cells_subset_grid (hS.1 hp) (anchor_mem_cells p)
  have hq_in := cells_subset_grid (hS.1 hq) (anchor_mem_cells q)
  have hanch : (p.1, p.2.1) = (q.1, q.2.1) := cellKey_inj hp_in hq_in heq
  exact Finset.disjoint_left.mp hdisj (anchor_mem_cells p) (hanch ▸ anchor_mem_cells q)

noncomputable def anchorKeys (n : ℕ) (S : Finset (ℕ × ℕ × Bool)) : Finset ℕ :=
  S.image (fun p => cellKey n (p.1, p.2.1))

lemma anchorKeys_card {n : ℕ} {S : Finset (ℕ × ℕ × Bool)} (hS : S ∈ tilings n) :
    (anchorKeys n S).card = 3 * n ^ 2 := by
  rw [anchorKeys, Finset.card_image_of_injOn (fun p hp q hq h => tile_key_inj hS hp hq h)]
  exact tiling_card hS

noncomputable def nthTile {n : ℕ} (S : Finset (ℕ × ℕ × Bool)) (hS : S ∈ tilings n)
    (t : Fin (3 * n ^ 2)) : ℕ × ℕ × Bool :=
  let emb := (anchorKeys n S).orderEmbOfFin (anchorKeys_card hS)
  have hmem : emb t ∈ anchorKeys n S := (anchorKeys n S).orderEmbOfFin_mem (anchorKeys_card hS) t
  Classical.choose (Finset.mem_image.mp hmem)

lemma nthTile_spec {n : ℕ} {S : Finset (ℕ × ℕ × Bool)} (hS : S ∈ tilings n)
    (t : Fin (3 * n ^ 2)) :
    nthTile S hS t ∈ S ∧
    cellKey n ((nthTile S hS t).1, (nthTile S hS t).2.1) =
      (anchorKeys n S).orderEmbOfFin (anchorKeys_card hS) t := by
  dsimp [nthTile]
  exact Classical.choose_spec
    (Finset.mem_image.mp ((anchorKeys n S).orderEmbOfFin_mem (anchorKeys_card hS) t))

lemma nthTile_key_lt {n : ℕ} {S : Finset (ℕ × ℕ × Bool)} (hS : S ∈ tilings n)
    {s t : Fin (3 * n ^ 2)} (hst : s < t) :
    cellKey n ((nthTile S hS s).1, (nthTile S hS s).2.1) <
      cellKey n ((nthTile S hS t).1, (nthTile S hS t).2.1) := by
  rw [(nthTile_spec hS s).2, (nthTile_spec hS t).2]
  exact ((anchorKeys n S).orderEmbOfFin (anchorKeys_card hS)).strictMono hst

lemma nthTile_surj {n : ℕ} {S : Finset (ℕ × ℕ × Bool)} (hS : S ∈ tilings n)
    {p : ℕ × ℕ × Bool} (hp : p ∈ S) :
    ∃ t : Fin (3 * n ^ 2), nthTile S hS t = p := by
  have hk : cellKey n (p.1, p.2.1) ∈ anchorKeys n S := Finset.mem_image.mpr ⟨p, hp, rfl⟩
  have hrng : cellKey n (p.1, p.2.1) ∈
      Set.range ((anchorKeys n S).orderEmbOfFin (anchorKeys_card hS)) := by
    rw [Finset.range_orderEmbOfFin]
    exact hk
  obtain ⟨t, ht⟩ := hrng
  refine ⟨t, tile_key_inj hS (nthTile_spec hS t).1 hp ((nthTile_spec hS t).2.trans ht)⟩

noncomputable def encodeOrient (n : ℕ) (x : {S // S ∈ tilings n}) : Fin (3 * n ^ 2) → Bool :=
  fun t => (nthTile x.1 x.2 t).2.2

lemma encodeOrient_injective (n : ℕ) : Function.Injective (encodeOrient n) := by
  intro ⟨S1, hS1⟩ ⟨S2, hS2⟩ heq
  have htiles : ∀ (t : ℕ) (ht : t < 3 * n ^ 2),
      nthTile S1 hS1 ⟨t, ht⟩ = nthTile S2 hS2 ⟨t, ht⟩ := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro ht
      let p1 := nthTile S1 hS1 ⟨t, ht⟩
      let p2 := nthTile S2 hS2 ⟨t, ht⟩
      have hp1 : p1 ∈ S1 := (nthTile_spec hS1 ⟨t, ht⟩).1
      have hp2 : p2 ∈ S2 := (nthTile_spec hS2 ⟨t, ht⟩).1
      have hle : ∀ (A B : Finset (ℕ × ℕ × Bool)) (hA : A ∈ tilings n) (hB : B ∈ tilings n),
          (∀ s (hs : s < t), nthTile A hA ⟨s, by omega⟩ = nthTile B hB ⟨s, by omega⟩) →
          cellKey n ((nthTile A hA ⟨t, ht⟩).1, (nthTile A hA ⟨t, ht⟩).2.1) ≤
            cellKey n ((nthTile B hB ⟨t, ht⟩).1, (nthTile B hB ⟨t, ht⟩).2.1) := by
        intro A B hA hB hprev
        let qB := nthTile B hB ⟨t, ht⟩
        have hqB : qB ∈ B := (nthTile_spec hB ⟨t, ht⟩).1
        have hqB_grid : (qB.1, qB.2.1) ∈ Finset.range (3 * n) ×ˢ Finset.range (3 * n) :=
          cells_subset_grid ((mem_tilings_iff.mp hB).1 hqB) (anchor_mem_cells qB)
        have hcardA := (mem_tilings_iff.mp hA).2 (qB.1, qB.2.1) hqB_grid
        obtain ⟨qA, hqA_f⟩ := Finset.card_pos.mp
          (by omega : 0 < (A.filter (fun p => (qB.1, qB.2.1) ∈ cells p)).card)
        rw [Finset.mem_filter] at hqA_f
        obtain ⟨u, hu⟩ := nthTile_surj hA hqA_f.1
        have htu : t ≤ u.1 := by
          by_contra hlt
          have hult : u.1 < t := by omega
          have hsame : nthTile A hA ⟨u.1, u.2⟩ = nthTile B hB ⟨u.1, u.2⟩ := hprev u.1 hult
          have hu_eq : (⟨u.1, u.2⟩ : Fin (3 * n ^ 2)) = u := Fin.ext rfl
          rw [hu_eq, hu] at hsame
          have hqA_in_B : qA ∈ B := hsame ▸ (nthTile_spec hB ⟨u.1, u.2⟩).1
          have hne_u : qA ≠ qB := by
            intro hqeq
            have hkey_lt := nthTile_key_lt hB
              (show (⟨u.1, u.2⟩ : Fin (3 * n ^ 2)) < ⟨t, ht⟩ from hult)
            rw [← hsame, hqeq] at hkey_lt
            exact lt_irrefl _ hkey_lt
          exact Finset.disjoint_left.mp (tiling_disjoint hB hqA_in_B hqB hne_u)
            hqA_f.2 (anchor_mem_cells qB)
        have hkey1 : cellKey n ((nthTile A hA ⟨t, ht⟩).1, (nthTile A hA ⟨t, ht⟩).2.1) ≤
            cellKey n (qA.1, qA.2.1) := by
          rw [← hu]
          rcases eq_or_lt_of_le htu with heq_u | hlt_u
          · have : (⟨t, ht⟩ : Fin (3 * n ^ 2)) = u := Fin.ext heq_u
            rw [this]
          · exact le_of_lt (nthTile_key_lt hA hlt_u)
        exact hkey1.trans (anchor_le_cellKey n qA hqA_f.2)
      have hkey_eq : cellKey n (p1.1, p1.2.1) = cellKey n (p2.1, p2.2.1) :=
        le_antisymm
          (hle S1 S2 hS1 hS2 (fun s hs => ih s hs (by omega)))
          (hle S2 S1 hS2 hS1 (fun s hs => (ih s hs (by omega)).symm))
      have hanch_eq : (p1.1, p1.2.1) = (p2.1, p2.2.1) :=
        cellKey_inj
          (cells_subset_grid ((mem_tilings_iff.mp hS1).1 hp1) (anchor_mem_cells p1))
          (cells_subset_grid ((mem_tilings_iff.mp hS2).1 hp2) (anchor_mem_cells p2))
          hkey_eq
      have hor_eq : p1.2.2 = p2.2.2 := congrFun heq ⟨t, ht⟩
      change p1 = p2
      rcases p1 with ⟨a1, b1, c1⟩
      rcases p2 with ⟨a2, b2, c2⟩
      rcases Prod.mk.inj hanch_eq with ⟨h1, h2⟩
      dsimp only at h1 h2 hor_eq
      subst h1; subst h2; subst hor_eq; rfl
  apply Subtype.ext
  ext p
  constructor
  · intro hp
    obtain ⟨t, ht⟩ := nthTile_surj hS1 hp
    rw [← ht, htiles t.1 t.2]
    exact (nthTile_spec hS2 t).1
  · intro hp
    obtain ⟨t, ht⟩ := nthTile_surj hS2 hp
    rw [← ht, ← htiles t.1 t.2]
    exact (nthTile_spec hS1 t).1

lemma a_le_eight_pow (n : ℕ) : a n ≤ 8 ^ (n ^ 2) := by
  rw [a_eq_card_tilings]
  have hcard : (tilings n).card = Fintype.card {S // S ∈ tilings n} := (Fintype.card_coe _).symm
  rw [hcard]
  have hle := Fintype.card_le_of_injective (encodeOrient n) (encodeOrient_injective n)
  simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at hle
  calc Fintype.card {S // S ∈ tilings n} ≤ 2 ^ (3 * n ^ 2) := hle
    _ = (2 ^ 3) ^ (n ^ 2) := by rw [pow_mul]
    _ = 8 ^ (n ^ 2) := by norm_num

-- ============================================================================
-- PART 3: Exact computation a 3 = 37160 via sparse 3-ary trie transfer DP
-- ============================================================================

inductive Vec3 : ℕ → Type
  | nil : Vec3 0
  | cons {d : ℕ} (h : Fin 3) (t : Vec3 d) : Vec3 (d + 1)
  deriving DecidableEq

def vec3ZeroEquiv : Vec3 0 ≃ Unit where
  toFun := fun _ => ()
  invFun := fun _ => .nil
  left_inv := fun v => by cases v; rfl
  right_inv := fun u => by cases u; rfl

def vec3SuccEquiv (d : ℕ) : Vec3 (d + 1) ≃ Fin 3 × Vec3 d where
  toFun := fun | .cons x xs => (x, xs)
  invFun := fun | (x, xs) => .cons x xs
  left_inv := fun v => by cases v; rfl
  right_inv := fun p => by cases p; rfl

instance instFintypeVec3 : ∀ d, Fintype (Vec3 d)
  | 0 => Fintype.ofEquiv Unit vec3ZeroEquiv.symm
  | d + 1 =>
    letI := instFintypeVec3 d
    Fintype.ofEquiv (Fin 3 × Vec3 d) (vec3SuccEquiv d).symm

def Vec3.zero : ∀ d, Vec3 d
  | 0 => .nil
  | d + 1 => .cons 0 (Vec3.zero d)

def Vec3.get : ∀ {d}, Vec3 d → Fin d → Fin 3
  | 0, .nil, i => Fin.elim0 i
  | _ + 1, .cons x xs, i => Fin.cases x (Vec3.get xs) i

@[simp] lemma Vec3.get_cons_zero {d : ℕ} (x : Fin 3) (xs : Vec3 d) :
    (Vec3.cons x xs).get 0 = x := rfl

@[simp] lemma Vec3.get_cons_succ {d : ℕ} (x : Fin 3) (xs : Vec3 d) (i : Fin d) :
    (Vec3.cons x xs).get i.succ = xs.get i := rfl

def Vec3.ofFn : ∀ {d}, (Fin d → Fin 3) → Vec3 d
  | 0, _ => .nil
  | _ + 1, f => .cons (f 0) (Vec3.ofFn (fun i => f i.succ))

lemma Vec3.get_ofFn : ∀ {d} (f : Fin d → Fin 3) (i : Fin d), (Vec3.ofFn f).get i = f i
  | 0, _, i => Fin.elim0 i
  | _ + 1, f, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact Vec3.get_ofFn (fun k => f k.succ) j

lemma Vec3.ext : ∀ {d} {u v : Vec3 d}, (∀ i : Fin d, u.get i = v.get i) → u = v
  | 0, .nil, .nil, _ => rfl
  | _ + 1, .cons x xs, .cons y ys, h => by
    have h0 : x = y := h 0
    have hrest : xs = ys := Vec3.ext (fun j => h j.succ)
    rw [h0, hrest]

lemma Vec3.get_zero : ∀ {d} (i : Fin d), (Vec3.zero d).get i = 0
  | 0, i => Fin.elim0 i
  | _ + 1, i => Fin.cases rfl (fun j => Vec3.get_zero j) i

lemma sum_vec3_zero {β : Type*} [AddCommMonoid β] (f : Vec3 0 → β) :
    ∑ v : Vec3 0, f v = f .nil := by
  rw [Fintype.sum_equiv vec3ZeroEquiv f (fun _ => f .nil) (fun v => by cases v; rfl)]
  simp

lemma sum_vec3_succ {d : ℕ} {β : Type*} [AddCommMonoid β] (f : Vec3 (d + 1) → β) :
    ∑ v : Vec3 (d + 1), f v =
      (∑ xs : Vec3 d, f (.cons 0 xs)) +
      (∑ xs : Vec3 d, f (.cons 1 xs)) +
      (∑ xs : Vec3 d, f (.cons 2 xs)) := by
  rw [Fintype.sum_equiv (vec3SuccEquiv d) f (fun p => f (.cons p.1 p.2))
    (fun v => by cases v; rfl)]
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]

inductive Trie : ℕ → Type
  | empty {d : ℕ} : Trie d
  | leaf (val : ℕ) : Trie 0
  | node {d : ℕ} (t0 t1 t2 : Trie d) : Trie (d + 1)

abbrev E {d : ℕ} : Trie d := .empty
abbrev L (v : ℕ) : Trie 0 := .leaf v
abbrev N {d : ℕ} (a b c : Trie d) : Trie (d + 1) := .node a b c

def mkNode {d : ℕ} : Trie d → Trie d → Trie d → Trie (d + 1)
  | .empty, .empty, .empty => .empty
  | a, b, c => .node a b c

def Trie.get : ∀ {d}, Trie d → Vec3 d → ℕ
  | _, .empty, _ => 0
  | 0, .leaf v, .nil => v
  | _ + 1, .node t0 t1 t2, .cons x xs =>
    match x with
    | ⟨0, _⟩ => t0.get xs
    | ⟨1, _⟩ => t1.get xs
    | ⟨2, _⟩ => t2.get xs

lemma get_mkNode {d : ℕ} (a b c : Trie d) (x : Fin 3) (xs : Vec3 d) :
    (mkNode a b c).get (.cons x xs) =
      match x with
      | ⟨0, _⟩ => a.get xs
      | ⟨1, _⟩ => b.get xs
      | ⟨2, _⟩ => c.get xs := by
  cases a <;> cases b <;> cases c <;> fin_cases x <;> rfl

def Trie.merge : ∀ {d}, Trie d → Trie d → Trie d
  | _, .empty, t => t
  | _, t, .empty => t
  | 0, .leaf a, .leaf b => .leaf (a + b)
  | _ + 1, .node a0 a1 a2, .node b0 b1 b2 =>
    .node (a0.merge b0) (a1.merge b1) (a2.merge b2)

lemma get_merge : ∀ {d} (a b : Trie d) (w : Vec3 d),
    (a.merge b).get w = a.get w + b.get w
  | _, .empty, b, w => by simp [Trie.merge, Trie.get]
  | _, a, .empty, w => by cases a <;> simp [Trie.merge, Trie.get]
  | 0, .leaf x, .leaf y, .nil => rfl
  | _ + 1, .node a0 a1 a2, .node b0 b1 b2, .cons x xs => by
    fin_cases x <;> exact get_merge _ _ xs

def isStep (c : ℕ) : ∀ {d}, Vec3 d → Vec3 d → Bool
  | 0, .nil, .nil => true
  | d + 1, .cons x xs, .cons y ys =>
    match x, y with
    | ⟨1, _⟩, ⟨0, _⟩ => isStep c xs ys
    | ⟨2, _⟩, ⟨1, _⟩ => isStep c xs ys
    | ⟨0, _⟩, ⟨2, _⟩ => decide (c ≤ 6) && isStep c xs ys
    | ⟨0, _⟩, ⟨0, _⟩ =>
      match d, xs, ys with
      | _ + 2, .cons ⟨0, _⟩ (.cons ⟨0, _⟩ xs'), .cons ⟨0, _⟩ (.cons ⟨0, _⟩ ys') =>
        isStep c xs' ys'
      | _, _, _ => false
    | _, _ => false

def transTrie (c : ℕ) : ∀ {d}, Trie d → Trie d
  | _, .empty => .empty
  | 0, .leaf n => .leaf n
  | d + 1, .node t0 t1 t2 =>
    let out0_from1 := transTrie c t1
    let out1_from2 := transTrie c t2
    let out2_from0 := if c ≤ 6 then transTrie c t0 else .empty
    let out0_from0 :=
      match d, t0 with
      | _ + 2, .node (.node t000 _ _) _ _ =>
        mkNode (mkNode (transTrie c t000) .empty .empty) .empty .empty
      | _, _ => .empty
    mkNode (out0_from1.merge out0_from0) out1_from2 out2_from0

lemma transTrie_empty (c : ℕ) {d : ℕ} : transTrie c (.empty (d := d)) = .empty := by
  cases d <;> rfl

lemma transTrie_leaf (c : ℕ) (n : ℕ) : transTrie c (.leaf n) = .leaf n := rfl

lemma transTrie_node (c : ℕ) {d : ℕ} (t0 t1 t2 : Trie d) :
    transTrie c (.node t0 t1 t2) =
      mkNode
        ((transTrie c t1).merge
          (match d, t0 with
          | _ + 2, .node (.node t000 _ _) _ _ =>
            mkNode (mkNode (transTrie c t000) .empty .empty) .empty .empty
          | _, _ => .empty))
        (transTrie c t2)
        (if c ≤ 6 then transTrie c t0 else .empty) := by
  cases d with
  | zero => rfl
  | succ d' =>
    cases d' with
    | zero => rfl
    | succ d'' =>
      cases t0 with
      | empty => rfl
      | node u0 u1 u2 =>
        cases u0 <;> rfl

lemma get_transTrie (c : ℕ) : ∀ {d} (t : Trie d) (w : Vec3 d),
    (transTrie c t).get w = ∑ v : Vec3 d, if isStep c v w then t.get v else 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro t w
    cases t with
    | empty =>
      rw [transTrie_empty]
      simp [Trie.get]
    | leaf n =>
      cases w
      rw [transTrie_leaf, sum_vec3_zero]
      rfl
    | node t0 t1 t2 =>
      rename_i d'
      cases w with
      | cons y ys =>
        rw [transTrie_node, get_mkNode, sum_vec3_succ]
        rcases y with ⟨yv, hyv⟩
        interval_cases yv
        · -- y = 0
          change ((transTrie c t1).merge _).get ys =
            ((∑ xs : Vec3 d', if isStep c (.cons 0 xs) (.cons 0 ys) then
                (Trie.node t0 t1 t2).get (.cons 0 xs) else 0) +
              (∑ xs : Vec3 d', if isStep c (.cons 1 xs) (.cons 0 ys) then
                (Trie.node t0 t1 t2).get (.cons 1 xs) else 0)) +
              (∑ xs : Vec3 d', if isStep c (.cons 2 xs) (.cons 0 ys) then
                (Trie.node t0 t1 t2).get (.cons 2 xs) else 0)
          rw [get_merge, ih d' (by omega) t1 ys]
          have h2zero : (∑ xs : Vec3 d', if isStep c (.cons 2 xs) (.cons 0 ys) then
              (Trie.node t0 t1 t2).get (.cons 2 xs) else 0) = 0 := by
            simp [isStep]
          have h1eq : (∑ xs : Vec3 d', if isStep c (.cons 1 xs) (.cons 0 ys) then
              (Trie.node t0 t1 t2).get (.cons 1 xs) else 0) =
              ∑ xs : Vec3 d', if isStep c xs ys then t1.get xs else 0 := by
            refine Finset.sum_congr rfl (fun xs _ => by rfl)
          rw [h2zero, add_zero, h1eq, add_comm]
          congr 1
          rcases d' with _ | _ | d''
          · cases t0 <;> exact (Finset.sum_eq_zero (fun x _ => by cases x; cases ys; rfl)).symm
          · cases t0 <;> exact (Finset.sum_eq_zero (fun x _ => by
              cases x with | cons _ x' => cases x'; cases ys with | cons _ ys' => cases ys'; rfl)).symm
          · rcases ys with ⟨⟩ | ⟨y1, ys1⟩
            rcases ys1 with ⟨⟩ | ⟨y2, ys'⟩
            have hsum0 : (∑ xs : Vec3 (d'' + 2),
                if isStep c (.cons 0 xs) (.cons 0 (.cons y1 (.cons y2 ys'))) then
                  (Trie.node t0 t1 t2).get (.cons 0 xs) else 0) =
                if y1 = 0 ∧ y2 = 0 then
                  ∑ xs' : Vec3 d'', if isStep c xs' ys' then
                    t0.get (.cons 0 (.cons 0 xs')) else 0
                else 0 := by
              rw [sum_vec3_succ]
              have hA : (∑ x : Vec3 (d'' + 1),
                  if isStep c (.cons 0 (.cons 1 x)) (.cons 0 (.cons y1 (.cons y2 ys'))) then
                    (Trie.node t0 t1 t2).get (.cons 0 (.cons 1 x)) else 0) = 0 := by
                fin_cases y1 <;> fin_cases y2 <;> exact Finset.sum_eq_zero (fun x _ => by cases x; rfl)
              have hB : (∑ x : Vec3 (d'' + 1),
                  if isStep c (.cons 0 (.cons 2 x)) (.cons 0 (.cons y1 (.cons y2 ys'))) then
                    (Trie.node t0 t1 t2).get (.cons 0 (.cons 2 x)) else 0) = 0 := by
                fin_cases y1 <;> fin_cases y2 <;> exact Finset.sum_eq_zero (fun x _ => by cases x; rfl)
              rw [hA, hB, add_zero, add_zero, sum_vec3_succ]
              have hC : (∑ x : Vec3 d'',
                  if isStep c (.cons 0 (.cons 0 (.cons 1 x))) (.cons 0 (.cons y1 (.cons y2 ys'))) then
                    (Trie.node t0 t1 t2).get (.cons 0 (.cons 0 (.cons 1 x))) else 0) = 0 := by
                fin_cases y1 <;> fin_cases y2 <;> exact Finset.sum_eq_zero (fun _ _ => rfl)
              have hD : (∑ x : Vec3 d'',
                  if isStep c (.cons 0 (.cons 0 (.cons 2 x))) (.cons 0 (.cons y1 (.cons y2 ys'))) then
                    (Trie.node t0 t1 t2).get (.cons 0 (.cons 0 (.cons 2 x))) else 0) = 0 := by
                fin_cases y1 <;> fin_cases y2 <;> exact Finset.sum_eq_zero (fun _ _ => rfl)
              rw [hC, hD, add_zero, add_zero]
              fin_cases y1 <;> fin_cases y2 <;>
                first
                | (rw [if_pos ⟨rfl, rfl⟩]; refine Finset.sum_congr rfl (fun _ _ => rfl))
                | (rw [if_neg (by decide)]; exact Finset.sum_eq_zero (fun _ _ => rfl))
            rw [hsum0]
            cases t0 with
            | empty =>
              split_ifs
              · exact (Finset.sum_eq_zero (fun _ _ => by split_ifs <;> rfl)).symm
              · rfl
            | node u0 u1 u2 =>
              cases u0 with
              | empty =>
                split_ifs
                · exact (Finset.sum_eq_zero (fun _ _ => by split_ifs <;> rfl)).symm
                · rfl
              | node t000 u01 u02 =>
                change (mkNode (mkNode (transTrie c t000) .empty .empty) .empty .empty).get
                  (.cons y1 (.cons y2 ys')) = _
                rw [get_mkNode]
                fin_cases y1
                · rw [get_mkNode]
                  fin_cases y2
                  · simp only [and_self]
                    exact ih d'' (by omega) t000 ys'
                  · simp [Trie.get]
                  · simp [Trie.get]
                · simp [Trie.get]
                · simp [Trie.get]
        · -- y = 1
          change (transTrie c t2).get ys =
            ((∑ xs : Vec3 d', if isStep c (.cons 0 xs) (.cons 1 ys) then
                (Trie.node t0 t1 t2).get (.cons 0 xs) else 0) +
              (∑ xs : Vec3 d', if isStep c (.cons 1 xs) (.cons 1 ys) then
                (Trie.node t0 t1 t2).get (.cons 1 xs) else 0)) +
              (∑ xs : Vec3 d', if isStep c (.cons 2 xs) (.cons 1 ys) then
                (Trie.node t0 t1 t2).get (.cons 2 xs) else 0)
          rw [ih d' (by omega) t2 ys]
          have h0 : (∑ xs : Vec3 d', if isStep c (.cons 0 xs) (.cons 1 ys) then
              (Trie.node t0 t1 t2).get (.cons 0 xs) else 0) = 0 := by simp [isStep]
          have h1 : (∑ xs : Vec3 d', if isStep c (.cons 1 xs) (.cons 1 ys) then
              (Trie.node t0 t1 t2).get (.cons 1 xs) else 0) = 0 := by simp [isStep]
          rw [h0, h1, zero_add, zero_add]
          rfl
        · -- y = 2
          change (if c ≤ 6 then transTrie c t0 else .empty).get ys =
            ((∑ xs : Vec3 d', if isStep c (.cons 0 xs) (.cons 2 ys) then
                (Trie.node t0 t1 t2).get (.cons 0 xs) else 0) +
              (∑ xs : Vec3 d', if isStep c (.cons 1 xs) (.cons 2 ys) then
                (Trie.node t0 t1 t2).get (.cons 1 xs) else 0)) +
              (∑ xs : Vec3 d', if isStep c (.cons 2 xs) (.cons 2 ys) then
                (Trie.node t0 t1 t2).get (.cons 2 xs) else 0)
          have h1 : (∑ xs : Vec3 d', if isStep c (.cons 1 xs) (.cons 2 ys) then
              (Trie.node t0 t1 t2).get (.cons 1 xs) else 0) = 0 := by simp [isStep]
          have h2 : (∑ xs : Vec3 d', if isStep c (.cons 2 xs) (.cons 2 ys) then
              (Trie.node t0 t1 t2).get (.cons 2 xs) else 0) = 0 := by simp [isStep]
          rw [h1, h2, add_zero, add_zero]
          by_cases hc6 : c ≤ 6
          · rw [if_pos hc6, ih d' (by omega) t0 ys]
            refine Finset.sum_congr rfl (fun xs _ => ?_)
            change _ = if (decide (c ≤ 6) && isStep c xs ys) = true then t0.get xs else 0
            simp [hc6]
          · rw [if_neg hc6, Trie.get]
            symm
            exact Finset.sum_eq_zero (fun xs _ => by
              have hfalse : isStep c (.cons 0 xs) (.cons 2 ys) = false := by
                change (decide (c ≤ 6) && isStep c xs ys) = false
                simp [hc6]
              simp [hfalse])

def dp0 : Trie 9 :=
  (N (N (N (N (N (N (N (N (N (L 1) E E) E E) E E) E E) E E) E E) E E) E E) E E)
def dp1 : Trie 9 :=
  (N (N (N (N (N (N (N (N (N (L 1) E E) E E) E (N E E (N E E (L 1)))) E E) E E) E (N (N (N (N
  E E (N E E (L 1))) E E) E E) E (N (N (N (N E E (L 1)) E E) E E) E (N (N (N (L 1) E E) E E) E
  (N E E (N E E (L 1))))))) E E) E E) E (N (N (N (N (N (N (N E E (N E E (L 1))) E E) E E) E (N
  (N (N (N E E (L 1)) E E) E E) E (N (N (N (L 1) E E) E E) E (N E E (N E E (L 1)))))) E E) E
  E) E (N (N (N (N (N (N (N E E (L 1)) E E) E E) E (N (N (N (L 1) E E) E E) E (N E E (N E E (L
  1))))) E E) E E) E (N (N (N (N (N (N (L 1) E E) E E) E (N E E (N E E (L 1)))) E E) E E) E (N
  (N (N (N E E (N E E (L 1))) E E) E E) E (N (N (N (N E E (L 1)) E E) E E) E (N (N (N (L 1) E
  E) E E) E (N E E (N E E (L 1))))))))))
def dp2 : Trie 9 :=
  (N (N (N (N (N (N (N (N (N (L 1) E E) E E) (N E (N E (L 1) E) E) (N E E (N E E (L 1)))) E E)
  E E) (N (N (N (N E (N E (L 1) E) E) E E) E E) (N (N (N (N E (L 1) E) E E) E E) (N (N (N (L
  1) E E) E E) (N E (N E (L 1) E) E) (N E E (N E E (L 1)))) (N E E (N E E (N E (L 1) E)))) (N
  E E (N E E (N E (N E (L 1) E) E)))) (N (N (N (N E E (N E E (L 1))) E E) E E) E (N (N (N (N E
  E (L 1)) E E) E E) E (N (N (N (L 1) E E) E E) (N E (N E (L 1) E) E) (N E E (N E E (L
  1))))))) E E) E E) (N (N (N (N (N (N (N E (N E (L 1) E) E) E E) E E) (N (N (N (N E (L 1) E)
  E E) E E) (N (N (N (L 1) E E) E E) (N E (N E (L 1) E) E) (N E E (N E E (L 1)))) (N E E (N E
  E (N E (L 1) E)))) (N E E (N E E (N E (N E (L 1) E) E)))) E E) E E) (N (N (N (N (N (N (N E
  (L 1) E) E E) E E) (N (N (N (L 1) E E) E E) (N E (N E (L 1) E) E) (N E E (N E E (L 1)))) (N
  E E (N E E (N E (L 1) E)))) E E) E E) (N (N (N (N (N (N (L 1) E E) E E) (N E (N E (L 1) E)
  E) (N E E (N E E (L 1)))) E E) E E) (N (N (N (N E (N E (L 1) E) E) E E) E E) (N (N (N (N E
  (L 1) E) E E) E E) (N (N (N (L 1) E E) E E) (N E (N E (L 1) E) E) (N E E (N E E (L 1)))) (N
  E E (N E E (N E (L 1) E)))) (N E E (N E E (N E (N E (L 1) E) E)))) (N (N (N (N E E (N E E (L
  1))) E E) E E) E (N (N (N (N E E (L 1)) E E) E E) E (N (N (N (L 1) E E) E E) (N E (N E (L 1)
  E) E) (N E E (N E E (L 1))))))) (N (N (N (N E E (N E E (N E (L 1) E))) E E) E E) E (N (N (N
  (N E E (N E (L 1) E)) E E) E E) E (N (N (N (N E (L 1) E) E E) E E) (N (N (N (L 1) E E) E E)
  (N E (N E (L 1) E) E) (N E E (N E E (L 1)))) (N E E (N E E (N E (L 1) E))))))) (N (N (N (N E
  E (N E E (N E (N E (L 1) E) E))) E E) E E) E (N (N (N (N E E (N E (N E (L 1) E) E)) E E) E
  E) E (N (N (N (N E (N E (L 1) E) E) E E) E E) (N (N (N (N E (L 1) E) E E) E E) (N (N (N (L
  1) E E) E E) (N E (N E (L 1) E) E) (N E E (N E E (L 1)))) (N E E (N E E (N E (L 1) E)))) (N
  E E (N E E (N E (N E (L 1) E) E))))))) (N (N (N (N (N (N (N E E (N E E (L 1))) E E) E E) E
  (N (N (N (N E E (L 1)) E E) E E) E (N (N (N (L 1) E E) E E) (N E (N E (L 1) E) E) (N E E (N
  E E (L 1)))))) E E) E E) E (N (N (N (N (N (N (N E E (L 1)) E E) E E) E (N (N (N (L 1) E E) E
  E) (N E (N E (L 1) E) E) (N E E (N E E (L 1))))) E E) E E) E (N (N (N (N (N (N (L 1) E E) E
  E) (N E (N E (L 1) E) E) (N E E (N E E (L 1)))) E E) E E) (N (N (N (N E (N E (L 1) E) E) E
  E) E E) (N (N (N (N E (L 1) E) E E) E E) (N (N (N (L 1) E E) E E) (N E (N E (L 1) E) E) (N E
  E (N E E (L 1)))) (N E E (N E E (N E (L 1) E)))) (N E E (N E E (N E (N E (L 1) E) E)))) (N
  (N (N (N E E (N E E (L 1))) E E) E E) E (N (N (N (N E E (L 1)) E E) E E) E (N (N (N (L 1) E
  E) E E) (N E (N E (L 1) E) E) (N E E (N E E (L 1))))))))))
def dp3 : Trie 9 :=
  (N (N (N (N (N (N (N (N (N (L 19) E E) E E) (N E (N E (L 6) E) E) (N E E (N E E (L 6)))) (N
  E (N E (N (L 4) E E) E) E) (N E E (N E E (N (L 4) E E)))) (N E (N E (N (N (L 3) E E) E E) E)
  E) (N E E (N E E (N (N (L 3) E E) E E)))) (N (N (N (N E (N E (L 2) E) E) E E) E E) (N (N (N
  (N E (L 2) E) E E) E E) (N (N (N (L 4) E E) E E) (N E (N E (L 2) E) E) (N E E (N E E (L
  2)))) (N E E (N E E (N E (L 2) E)))) (N E E (N E E (N E (N E (L 2) E) E)))) (N (N (N (N E E
  (N E E (L 2))) E E) E E) E (N (N (N (N E E (L 2)) E E) E E) E (N (N (N (L 4) E E) E E) (N E
  (N E (L 2) E) E) (N E E (N E E (L 2))))))) (N (N (N (N E (N E (N (L 1) E E) E) E) E E) E E)
  (N (N (N (N E (N (L 1) E E) E) E E) E E) (N (N (N (N (L 3) E E) E E) (N E (N E (L 1) E) E)
  (N E E (N E E (L 1)))) (N E (N E (N (L 1) E E) E) E) (N E E (N E E (N (L 1) E E)))) (N E E
  (N E E (N E (N (L 1) E E) E)))) (N E E (N E E (N E (N E (N (L 1) E E) E) E)))) (N (N (N (N E
  E (N E E (N (L 1) E E))) E E) E E) E (N (N (N (N E E (N (L 1) E E)) E E) E E) E (N (N (N (N
  (L 3) E E) E E) (N E (N E (L 1) E) E) (N E E (N E E (L 1)))) (N E (N E (N (L 1) E E) E) E)
  (N E E (N E E (N (L 1) E E))))))) (N (N (N (N E (N E (N (N (L 1) E E) E E) E) E) E E) E E)
  (N (N (N (N E (N (N (L 1) E E) E E) E) E E) E E) (N (N (N (N (N (L 4) E E) E E) (N E (N E (L
  1) E) E) (N E E (N E E (L 1)))) (N E (N E (N (L 1) E E) E) E) (N E E (N E E (N (L 1) E E))))
  (N E (N E (N (N (L 1) E E) E E) E) E) (N E E (N E E (N (N (L 1) E E) E E)))) (N E E (N E E
  (N E (N (N (L 1) E E) E E) E)))) (N E E (N E E (N E (N E (N (N (L 1) E E) E E) E) E)))) (N
  (N (N (N E E (N E E (N (N (L 1) E E) E E))) E E) E E) E (N (N (N (N E E (N (N (L 1) E E) E
  E)) E E) E E) E (N (N (N (N (N (L 4) E E) E E) (N E (N E (L 1) E) E) (N E E (N E E (L 1))))
  (N E (N E (N (L 1) E E) E) E) (N E E (N E E (N (L 1) E E)))) (N E (N E (N (N (L 1) E E) E E)
  E) E) (N E E (N E E (N (N (L 1) E E) E E))))))) (N (N (N (N (N (N (N E (N E (L 1) E) E) E E)
  E E) (N (N (N (N E (L 1) E) E E) E E) (N (N (N (L 2) E E) E E) (N E (N E (L 1) E) E) (N E E
  (N E E (L 1)))) (N E E (N E E (N E (L 1) E)))) (N E E (N E E (N E (N E (L 1) E) E)))) E E) E
  E) (N (N (N (N (N (N (N E (L 1) E) E E) E E) (N (N (N (L 2) E E) E E) (N E (N E (L 1) E) E)
  (N E E (N E E (L 1)))) (N E E (N E E (N E (L 1) E)))) E E) E E) (N (N (N (N (N (N (L 6) E E)
  E E) (N E (N E (L 2) E) E) (N E E (N E E (L 2)))) (N E (N E (N (L 1) E E) E) E) (N E E (N E
  E (N (L 1) E E)))) (N E (N E (N (N (L 1) E E) E E) E) E) (N E E (N E E (N (N (L 1) E E) E
  E)))) (N (N (N (N E (N E (L 1) E) E) E E) E E) (N (N (N (N E (L 1) E) E E) E E) (N (N (N (L
  2) E E) E E) (N E (N E (L 1) E) E) (N E E (N E E (L 1)))) (N E E (N E E (N E (L 1) E)))) (N
  E E (N E E (N E (N E (L 1) E) E)))) (N (N (N (N E E (N E E (L 1))) E E) E E) E (N (N (N (N E
  E (L 1)) E E) E E) E (N (N (N (L 2) E E) E E) (N E (N E (L 1) E) E) (N E E (N E E (L
  1))))))) (N (N (N (N E E (N E E (N E (L 1) E))) E E) E E) E (N (N (N (N E E (N E (L 1) E)) E
  E) E E) E (N (N (N (N E (L 1) E) E E) E E) (N (N (N (L 2) E E) E E) (N E (N E (L 1) E) E) (N
  E E (N E E (L 1)))) (N E E (N E E (N E (L 1) E))))))) (N (N (N (N E E (N E E (N E (N E (L 1)
  E) E))) E E) E E) E (N (N (N (N E E (N E (N E (L 1) E) E)) E E) E E) E (N (N (N (N E (N E (L
  1) E) E) E E) E E) (N (N (N (N E (L 1) E) E E) E E) (N (N (N (L 2) E E) E E) (N E (N E (L 1)
  E) E) (N E E (N E E (L 1)))) (N E E (N E E (N E (L 1) E)))) (N E E (N E E (N E (N E (L 1) E)
  E))))))) (N (N (N (N (N (N (N E E (N E E (L 1))) E E) E E) E (N (N (N (N E E (L 1)) E E) E
  E) E (N (N (N (L 2) E E) E E) (N E (N E (L 1) E) E) (N E E (N E E (L 1)))))) E E) E E) E (N
  (N (N (N (N (N (N E E (L 1)) E E) E E) E (N (N (N (L 2) E E) E E) (N E (N E (L 1) E) E) (N E
  E (N E E (L 1))))) E E) E E) E (N (N (N (N (N (N (L 6) E E) E E) (N E (N E (L 2) E) E) (N E
  E (N E E (L 2)))) (N E (N E (N (L 1) E E) E) E) (N E E (N E E (N (L 1) E E)))) (N E (N E (N
  (N (L 1) E E) E E) E) E) (N E E (N E E (N (N (L 1) E E) E E)))) (N (N (N (N E (N E (L 1) E)
  E) E E) E E) (N (N (N (N E (L 1) E) E E) E E) (N (N (N (L 2) E E) E E) (N E (N E (L 1) E) E)
  (N E E (N E E (L 1)))) (N E E (N E E (N E (L 1) E)))) (N E E (N E E (N E (N E (L 1) E) E))))
  (N (N (N (N E E (N E E (L 1))) E E) E E) E (N (N (N (N E E (L 1)) E E) E E) E (N (N (N (L 2)
  E E) E E) (N E (N E (L 1) E) E) (N E E (N E E (L 1))))))))))
def dp4 : Trie 9 :=
  (N (N (N (N (N (N (N (N (N (L 57) E E) E E) (N E (N E (L 13) E) E) (N E E (N E E (L 35))))
  (N E (N E (N (L 5) E E) E) E) (N E E (N E E (N (L 5) E E)))) (N E (N E (N (N (L 4) E E) E E)
  E) E) (N E E (N E E (N (N (L 4) E E) E E)))) (N (N (N (N E (N E (L 3) E) E) E E) E E) (N (N
  (N (N E (L 3) E) E E) E E) (N (N (N (L 9) E E) E E) (N E (N E (L 3) E) E) (N E E (N E E (L
  6)))) (N E E (N E E (N E (L 3) E)))) (N E E (N E E (N E (N E (L 3) E) E)))) (N (N (N (N E E
  (N E E (L 29))) E E) E E) (N E (N E (N E E (N E E (L 4))) E) E) (N (N (N (N E E (L 30)) E E)
  E E) (N E (N E (N E E (L 5)) E) E) (N (N (N (L 33) E E) E E) (N E (N E (L 8) E) E) (N E E (N
  E E (L 25))))))) (N (N (N (N E (N E (N (L 1) E E) E) E) E E) E E) (N (N (N (N E (N (L 1) E
  E) E) E E) E E) (N (N (N (N (L 4) E E) E E) (N E (N E (L 1) E) E) (N E E (N E E (L 2)))) (N
  E (N E (N (L 1) E E) E) E) (N E E (N E E (N (L 1) E E)))) (N E E (N E E (N E (N (L 1) E E)
  E)))) (N E E (N E E (N E (N E (N (L 1) E E) E) E)))) (N (N (N (N E E (N E E (N (L 1) E E)))
  E E) E E) E (N (N (N (N E E (N (L 1) E E)) E E) E E) E (N (N (N (N (L 4) E E) E E) (N E (N E
  (L 1) E) E) (N E E (N E E (L 2)))) (N E (N E (N (L 1) E E) E) E) (N E E (N E E (N (L 1) E
  E))))))) (N (N (N (N E (N E (N (N (L 1) E E) E E) E) E) E E) E E) (N (N (N (N E (N (N (L 1)
  E E) E E) E) E E) E E) (N (N (N (N (N (L 5) E E) E E) (N E (N E (L 1) E) E) (N E E (N E E (L
  2)))) (N E (N E (N (L 1) E E) E) E) (N E E (N E E (N (L 1) E E)))) (N E (N E (N (N (L 1) E
  E) E E) E) E) (N E E (N E E (N (N (L 1) E E) E E)))) (N E E (N E E (N E (N (N (L 1) E E) E
  E) E)))) (N E E (N E E (N E (N E (N (N (L 1) E E) E E) E) E)))) (N (N (N (N E E (N E E (N (N
  (L 1) E E) E E))) E E) E E) E (N (N (N (N E E (N (N (L 1) E E) E E)) E E) E E) E (N (N (N (N
  (N (L 5) E E) E E) (N E (N E (L 1) E) E) (N E E (N E E (L 2)))) (N E (N E (N (L 1) E E) E)
  E) (N E E (N E E (N (L 1) E E)))) (N E (N E (N (N (L 1) E E) E E) E) E) (N E E (N E E (N (N
  (L 1) E E) E E))))))) (N (N (N (N (N (N (N E (N E (L 1) E) E) E E) E E) (N (N (N (N E (L 1)
  E) E E) E E) (N (N (N (L 3) E E) E E) (N E (N E (L 1) E) E) (N E E (N E E (L 2)))) (N E E (N
  E E (N E (L 1) E)))) (N E E (N E E (N E (N E (L 1) E) E)))) E E) E E) (N (N (N (N (N (N (N E
  (L 1) E) E E) E E) (N (N (N (L 3) E E) E E) (N E (N E (L 1) E) E) (N E E (N E E (L 2)))) (N
  E E (N E E (N E (L 1) E)))) E E) E E) (N (N (N (N (N (N (L 13) E E) E E) (N E (N E (L 3) E)
  E) (N E E (N E E (L 8)))) (N E (N E (N (L 1) E E) E) E) (N E E (N E E (N (L 1) E E)))) (N E
  (N E (N (N (L 1) E E) E E) E) E) (N E E (N E E (N (N (L 1) E E) E E)))) (N (N (N (N E (N E
  (L 1) E) E) E E) E E) (N (N (N (N E (L 1) E) E E) E E) (N (N (N (L 3) E E) E E) (N E (N E (L
  1) E) E) (N E E (N E E (L 2)))) (N E E (N E E (N E (L 1) E)))) (N E E (N E E (N E (N E (L 1)
  E) E)))) (N (N (N (N E E (N E E (L 7))) E E) E E) (N E (N E (N E E (N E E (L 1))) E) E) (N
  (N (N (N E E (L 7)) E E) E E) (N E (N E (N E E (L 1)) E) E) (N (N (N (L 8) E E) E E) (N E (N
  E (L 2) E) E) (N E E (N E E (L 6))))))) (N (N (N (N E E (N E E (N E (L 1) E))) E E) E E) E
  (N (N (N (N E E (N E (L 1) E)) E E) E E) E (N (N (N (N E (L 1) E) E E) E E) (N (N (N (L 3) E
  E) E E) (N E (N E (L 1) E) E) (N E E (N E E (L 2)))) (N E E (N E E (N E (L 1) E))))))) (N (N
  (N (N E E (N E E (N E (N E (L 1) E) E))) E E) E E) E (N (N (N (N E E (N E (N E (L 1) E) E))
  E E) E E) E (N (N (N (N E (N E (L 1) E) E) E E) E E) (N (N (N (N E (L 1) E) E E) E E) (N (N
  (N (L 3) E E) E E) (N E (N E (L 1) E) E) (N E E (N E E (L 2)))) (N E E (N E E (N E (L 1)
  E)))) (N E E (N E E (N E (N E (L 1) E) E))))))) (N (N (N (N (N (N (N E E (N E E (L 29))) E
  E) E E) (N E (N E (N E E (N E E (L 4))) E) E) (N (N (N (N E E (L 28)) E E) E E) (N E (N E (N
  E E (L 5)) E) E) (N (N (N (L 30) E E) E E) (N E (N E (L 7) E) E) (N E E (N E E (L 23))))))
  (N E (N E (N (N E E (N E E (L 1))) E E) E) E) (N E E (N E E (N (N E E (N E E (L 1))) E E))))
  (N E (N E (N (N (N E E (N E E (L 1))) E E) E E) E) E) (N E E (N E E (N (N (N E E (N E E (L
  1))) E E) E E)))) (N (N (N (N E (N E (N E E (N E E (L 1))) E) E) E E) E E) (N (N (N (N E (N
  E E (N E E (L 1))) E) E E) E E) (N (N (N (N E E (N E E (L 5))) E E) E E) (N E (N E (N E E (N
  E E (L 1))) E) E) (N (N (N (N E E (L 5)) E E) E E) (N E (N E (N E E (L 1)) E) E) (N (N (N (L
  5) E E) E E) (N E (N E (L 1) E) E) (N E E (N E E (L 4)))))) (N E E (N E E (N E (N E E (N E E
  (L 1))) E)))) (N E E (N E E (N E (N E (N E E (N E E (L 1))) E) E)))) (N (N (N (N (N (N (N E
  E (L 29)) E E) E E) (N E (N E (N E E (L 5)) E) E) (N (N (N (L 29) E E) E E) (N E (N E (L 7)
  E) E) (N E E (N E E (L 22))))) (N E (N E (N (N E E (L 1)) E E) E) E) (N E E (N E E (N (N E E
  (L 1)) E E)))) (N E (N E (N (N (N E E (L 1)) E E) E E) E) E) (N E E (N E E (N (N (N E E (L
  1)) E E) E E)))) (N (N (N (N E (N E (N E E (L 1)) E) E) E E) E E) (N (N (N (N E (N E E (L
  1)) E) E E) E E) (N (N (N (N E E (L 4)) E E) E E) (N E (N E (N E E (L 1)) E) E) (N (N (N (L
  4) E E) E E) (N E (N E (L 1) E) E) (N E E (N E E (L 3))))) (N E E (N E E (N E (N E E (L 1))
  E)))) (N E E (N E E (N E (N E (N E E (L 1)) E) E)))) (N (N (N (N (N (N (L 35) E E) E E) (N E
  (N E (L 8) E) E) (N E E (N E E (L 23)))) (N E (N E (N (L 2) E E) E) E) (N E E (N E E (N (L
  2) E E)))) (N E (N E (N (N (L 2) E E) E E) E) E) (N E E (N E E (N (N (L 2) E E) E E)))) (N
  (N (N (N E (N E (L 2) E) E) E E) E E) (N (N (N (N E (L 2) E) E E) E E) (N (N (N (L 6) E E) E
  E) (N E (N E (L 2) E) E) (N E E (N E E (L 4)))) (N E E (N E E (N E (L 2) E)))) (N E E (N E E
  (N E (N E (L 2) E) E)))) (N (N (N (N E E (N E E (L 22))) E E) E E) (N E (N E (N E E (N E E
  (L 3))) E) E) (N (N (N (N E E (L 23)) E E) E E) (N E (N E (N E E (L 4)) E) E) (N (N (N (L
  25) E E) E E) (N E (N E (L 6) E) E) (N E E (N E E (L 19))))))))))
def dp5 : Trie 9 :=
  (N (N (N (N (N (N (N (N (N (L 121) E E) E E) (N E (N E (L 55) E) E) (N E E (N E E (L 88))))
  (N E (N E (N (L 6) E E) E) E) (N E E (N E E (N (L 6) E E)))) (N E (N E (N (N (L 5) E E) E E)
  E) E) (N E E (N E E (N (N (L 5) E E) E E)))) (N (N (N (N E (N E (L 41) E) E) E E) E E) (N (N
  (N (N E (L 43) E) E E) E E) (N (N (N (L 51) E E) E E) (N E (N E (L 31) E) E) (N E E (N E E
  (L 41)))) (N E E (N E E (N E (L 37) E)))) (N E E (N E E (N E (N E (L 36) E) E)))) (N (N (N
  (N E E (N E E (L 75))) E E) E E) (N E (N E (N E E (N E E (L 5))) E) E) (N (N (N (N E E (L
  76)) E E) E E) (N E (N E (N E E (L 6)) E) E) (N (N (N (L 86) E E) E E) (N E (N E (L 43) E)
  E) (N E E (N E E (L 70))))))) (N (N (N (N E (N E (N (L 1) E E) E) E) E E) E E) (N (N (N (N E
  (N (L 1) E E) E) E E) E E) (N (N (N (N (L 5) E E) E E) (N E (N E (L 2) E) E) (N E E (N E E
  (L 3)))) (N E (N E (N (L 1) E E) E) E) (N E E (N E E (N (L 1) E E)))) (N E E (N E E (N E (N
  (L 1) E E) E)))) (N E E (N E E (N E (N E (N (L 1) E E) E) E)))) (N (N (N (N E E (N E E (N (L
  1) E E))) E E) E E) E (N (N (N (N E E (N (L 1) E E)) E E) E E) E (N (N (N (N (L 5) E E) E E)
  (N E (N E (L 2) E) E) (N E E (N E E (L 3)))) (N E (N E (N (L 1) E E) E) E) (N E E (N E E (N
  (L 1) E E))))))) (N (N (N (N E (N E (N (N (L 1) E E) E E) E) E) E E) E E) (N (N (N (N E (N
  (N (L 1) E E) E E) E) E E) E E) (N (N (N (N (N (L 6) E E) E E) (N E (N E (L 2) E) E) (N E E
  (N E E (L 3)))) (N E (N E (N (L 1) E E) E) E) (N E E (N E E (N (L 1) E E)))) (N E (N E (N (N
  (L 1) E E) E E) E) E) (N E E (N E E (N (N (L 1) E E) E E)))) (N E E (N E E (N E (N (N (L 1)
  E E) E E) E)))) (N E E (N E E (N E (N E (N (N (L 1) E E) E E) E) E)))) (N (N (N (N E E (N E
  E (N (N (L 1) E E) E E))) E E) E E) E (N (N (N (N E E (N (N (L 1) E E) E E)) E E) E E) E (N
  (N (N (N (N (L 6) E E) E E) (N E (N E (L 2) E) E) (N E E (N E E (L 3)))) (N E (N E (N (L 1)
  E E) E) E) (N E E (N E E (N (L 1) E E)))) (N E (N E (N (N (L 1) E E) E E) E) E) (N E E (N E
  E (N (N (L 1) E E) E E))))))) (N (N (N (N (N (N (N E (N E (L 41) E) E) E E) E E) (N (N (N (N
  E (L 39) E) E E) E E) (N (N (N (L 43) E E) E E) (N E (N E (L 27) E) E) (N E E (N E E (L
  35)))) (N E E (N E E (N E (L 33) E)))) (N E E (N E E (N E (N E (L 34) E) E)))) (N E (N E (N
  (N E (N E (L 1) E) E) E E) E) E) (N E E (N E E (N (N E (N E (L 1) E) E) E E)))) (N E (N E (N
  (N (N E (N E (L 1) E) E) E E) E E) E) E) (N E E (N E E (N (N (N E (N E (L 1) E) E) E E) E
  E)))) (N (N (N (N (N (N (N E (L 41) E) E E) E E) (N (N (N (L 41) E E) E E) (N E (N E (L 25)
  E) E) (N E E (N E E (L 33)))) (N E E (N E E (N E (L 33) E)))) (N E (N E (N (N E (L 1) E) E
  E) E) E) (N E E (N E E (N (N E (L 1) E) E E)))) (N E (N E (N (N (N E (L 1) E) E E) E E) E)
  E) (N E E (N E E (N (N (N E (L 1) E) E E) E E)))) (N (N (N (N (N (N (L 55) E E) E E) (N E (N
  E (L 27) E) E) (N E E (N E E (L 41)))) (N E (N E (N (L 2) E E) E) E) (N E E (N E E (N (L 2)
  E E)))) (N E (N E (N (N (L 2) E E) E E) E) E) (N E E (N E E (N (N (L 2) E E) E E)))) (N (N
  (N (N E (N E (L 25) E) E) E E) E E) (N (N (N (N E (L 27) E) E E) E E) (N (N (N (L 31) E E) E
  E) (N E (N E (L 19) E) E) (N E E (N E E (L 25)))) (N E E (N E E (N E (L 23) E)))) (N E E (N
  E E (N E (N E (L 22) E) E)))) (N (N (N (N E E (N E E (L 37))) E E) E E) (N E (N E (N E E (N
  E E (L 2))) E) E) (N (N (N (N E E (L 37)) E E) E E) (N E (N E (N E E (L 2)) E) E) (N (N (N
  (L 43) E E) E E) (N E (N E (L 23) E) E) (N E E (N E E (L 35))))))) (N (N (N (N E E (N E E (N
  E (L 30) E))) E E) E E) (N E (N E (N E E (N E E (N E (L 1) E))) E) E) (N (N (N (N E E (N E
  (L 30) E)) E E) E E) (N E (N E (N E E (N E (L 1) E)) E) E) (N (N (N (N E (L 34) E) E E) E E)
  (N (N (N (L 36) E E) E E) (N E (N E (L 22) E) E) (N E E (N E E (L 29)))) (N E E (N E E (N E
  (L 29) E))))))) (N (N (N (N E E (N E E (N E (N E (L 30) E) E))) E E) E E) (N E (N E (N E E
  (N E E (N E (N E (L 1) E) E))) E) E) (N (N (N (N E E (N E (N E (L 30) E) E)) E E) E E) (N E
  (N E (N E E (N E (N E (L 1) E) E)) E) E) (N (N (N (N E (N E (L 33) E) E) E E) E E) (N (N (N
  (N E (L 33) E) E E) E E) (N (N (N (L 37) E E) E E) (N E (N E (L 23) E) E) (N E E (N E E (L
  30)))) (N E E (N E E (N E (L 28) E)))) (N E E (N E E (N E (N E (L 29) E) E))))))) (N (N (N
  (N (N (N (N E E (N E E (L 69))) E E) E E) (N E (N E (N E E (N E E (L 5))) E) E) (N (N (N (N
  E E (L 68)) E E) E E) (N E (N E (N E E (L 6)) E) E) (N (N (N (L 76) E E) E E) (N E (N E (L
  37) E) E) (N E E (N E E (L 62)))))) (N E (N E (N (N E E (N E E (L 1))) E E) E) E) (N E E (N
  E E (N (N E E (N E E (L 1))) E E)))) (N E (N E (N (N (N E E (N E E (L 1))) E E) E E) E) E)
  (N E E (N E E (N (N (N E E (N E E (L 1))) E E) E E)))) (N (N (N (N E (N E (N E E (N E E (L
  1))) E) E) E E) E E) (N (N (N (N E (N E E (N E E (L 1))) E) E E) E E) (N (N (N (N E E (N E E
  (L 6))) E E) E E) (N E (N E (N E E (N E E (L 1))) E) E) (N (N (N (N E E (L 6)) E E) E E) (N
  E (N E (N E E (L 1)) E) E) (N (N (N (L 6) E E) E E) (N E (N E (L 2) E) E) (N E E (N E E (L
  5)))))) (N E E (N E E (N E (N E E (N E E (L 1))) E)))) (N E E (N E E (N E (N E (N E E (N E E
  (L 1))) E) E)))) (N (N (N (N (N (N (N E E (L 69)) E E) E E) (N E (N E (N E E (L 6)) E) E) (N
  (N (N (L 75) E E) E E) (N E (N E (L 37) E) E) (N E E (N E E (L 61))))) (N E (N E (N (N E E
  (L 1)) E E) E) E) (N E E (N E E (N (N E E (L 1)) E E)))) (N E (N E (N (N (N E E (L 1)) E E)
  E E) E) E) (N E E (N E E (N (N (N E E (L 1)) E E) E E)))) (N (N (N (N E (N E (N E E (L 1))
  E) E) E E) E E) (N (N (N (N E (N E E (L 1)) E) E E) E E) (N (N (N (N E E (L 5)) E E) E E) (N
  E (N E (N E E (L 1)) E) E) (N (N (N (L 5) E E) E E) (N E (N E (L 2) E) E) (N E E (N E E (L
  4))))) (N E E (N E E (N E (N E E (L 1)) E)))) (N E E (N E E (N E (N E (N E E (L 1)) E) E))))
  (N (N (N (N (N (N (L 88) E E) E E) (N E (N E (L 41) E) E) (N E E (N E E (L 66)))) (N E (N E
  (N (L 3) E E) E) E) (N E E (N E E (N (L 3) E E)))) (N E (N E (N (N (L 3) E E) E E) E) E) (N
  E E (N E E (N (N (L 3) E E) E E)))) (N (N (N (N E (N E (L 33) E) E) E E) E E) (N (N (N (N E
  (L 35) E) E E) E E) (N (N (N (L 41) E E) E E) (N E (N E (L 25) E) E) (N E E (N E E (L 33))))
  (N E E (N E E (N E (L 30) E)))) (N E E (N E E (N E (N E (L 29) E) E)))) (N (N (N (N E E (N E
  E (L 61))) E E) E E) (N E (N E (N E E (N E E (L 4))) E) E) (N (N (N (N E E (L 62)) E E) E E)
  (N E (N E (N E E (L 5)) E) E) (N (N (N (L 70) E E) E E) (N E (N E (L 35) E) E) (N E E (N E E
  (L 57))))))))))
def dp6 : Trie 9 :=
  (N (N (N (N (N (N (N (N (N (L 783) E E) E E) (N E (N E (L 263) E) E) (N E E (N E E (L
  342)))) (N E (N E (N (L 126) E E) E) E) (N E E (N E E (N (L 150) E E)))) (N E (N E (N (N (L
  92) E E) E E) E) E) (N E E (N E E (N (N (L 107) E E) E E)))) (N (N (N (N E (N E (L 119) E)
  E) E E) E E) (N (N (N (N E (L 121) E) E E) E E) (N (N (N (L 195) E E) E E) (N E (N E (L 105)
  E) E) (N E E (N E E (L 129)))) (N E E (N E E (N E (L 113) E)))) (N E E (N E E (N E (N E (L
  112) E) E)))) (N (N (N (N E E (N E E (L 183))) E E) E E) (N E (N E (N E E (N E E (L 7))) E)
  E) (N (N (N (N E E (L 184)) E E) E E) (N E (N E (N E E (L 8)) E) E) (N (N (N (L 258) E E) E
  E) (N E (N E (L 129) E) E) (N E E (N E E (L 176))))))) (N (N (N (N E (N E (N (L 31) E E) E)
  E) E E) E E) (N (N (N (N E (N (L 31) E E) E) E E) E E) (N (N (N (N (L 92) E E) E E) (N E (N
  E (L 29) E) E) (N E E (N E E (L 36)))) (N E (N E (N (L 29) E E) E) E) (N E E (N E E (N (L
  34) E E)))) (N E E (N E E (N E (N (L 30) E E) E)))) (N E E (N E E (N E (N E (N (L 30) E E)
  E) E)))) (N (N (N (N E E (N E E (N (L 42) E E))) E E) E E) (N E (N E (N E E (N E E (N (L 1)
  E E))) E) E) (N (N (N (N E E (N (L 42) E E)) E E) E E) (N E (N E (N E E (N (L 1) E E)) E) E)
  (N (N (N (N (L 107) E E) E E) (N E (N E (L 33) E) E) (N E E (N E E (L 41)))) (N E (N E (N (L
  33) E E) E) E) (N E E (N E E (N (L 41) E E))))))) (N (N (N (N E (N E (N (N (L 31) E E) E E)
  E) E) E E) E E) (N (N (N (N E (N (N (L 31) E E) E E) E) E E) E E) (N (N (N (N (N (L 126) E
  E) E E) (N E (N E (L 30) E) E) (N E E (N E E (L 37)))) (N E (N E (N (L 28) E E) E) E) (N E E
  (N E E (N (L 33) E E)))) (N E (N E (N (N (L 29) E E) E E) E) E) (N E E (N E E (N (N (L 33) E
  E) E E)))) (N E E (N E E (N E (N (N (L 30) E E) E E) E)))) (N E E (N E E (N E (N E (N (N (L
  30) E E) E E) E) E)))) (N (N (N (N E E (N E E (N (N (L 42) E E) E E))) E E) E E) (N E (N E
  (N E E (N E E (N (N (L 1) E E) E E))) E) E) (N (N (N (N E E (N (N (L 42) E E) E E)) E E) E
  E) (N E (N E (N E E (N (N (L 1) E E) E E)) E) E) (N (N (N (N (N (L 150) E E) E E) (N E (N E
  (L 35) E) E) (N E E (N E E (L 43)))) (N E (N E (N (L 33) E E) E) E) (N E E (N E E (N (L 39)
  E E)))) (N E (N E (N (N (L 34) E E) E E) E) E) (N E E (N E E (N (N (L 41) E E) E E))))))) (N
  (N (N (N (N (N (N E (N E (L 83) E) E) E E) E E) (N (N (N (N E (L 81) E) E E) E E) (N (N (N
  (L 121) E E) E E) (N E (N E (L 67) E) E) (N E E (N E E (L 82)))) (N E E (N E E (N E (L 74)
  E)))) (N E E (N E E (N E (N E (L 75) E) E)))) (N E (N E (N (N E (N E (L 1) E) E) E E) E) E)
  (N E E (N E E (N (N E (N E (L 1) E) E) E E)))) (N E (N E (N (N (N E (N E (L 1) E) E) E E) E
  E) E) E) (N E E (N E E (N (N (N E (N E (L 1) E) E) E E) E E)))) (N (N (N (N (N (N (N E (L
  83) E) E E) E E) (N (N (N (L 119) E E) E E) (N E (N E (L 65) E) E) (N E E (N E E (L 80))))
  (N E E (N E E (N E (L 74) E)))) (N E (N E (N (N E (L 1) E) E E) E) E) (N E E (N E E (N (N E
  (L 1) E) E E)))) (N E (N E (N (N (N E (L 1) E) E E) E E) E) E) (N E E (N E E (N (N (N E (L
  1) E) E E) E E)))) (N (N (N (N (N (N (L 263) E E) E E) (N E (N E (L 99) E) E) (N E E (N E E
  (L 129)))) (N E (N E (N (L 30) E E) E) E) (N E E (N E E (N (L 35) E E)))) (N E (N E (N (N (L
  29) E E) E E) E) E) (N E E (N E E (N (N (L 33) E E) E E)))) (N (N (N (N E (N E (L 65) E) E)
  E E) E E) (N (N (N (N E (L 67) E) E E) E E) (N (N (N (L 105) E E) E E) (N E (N E (L 57) E)
  E) (N E E (N E E (L 70)))) (N E E (N E E (N E (L 62) E)))) (N E E (N E E (N E (N E (L 61) E)
  E)))) (N (N (N (N E E (N E E (L 91))) E E) E E) (N E (N E (N E E (N E E (L 3))) E) E) (N (N
  (N (N E E (L 91)) E E) E E) (N E (N E (N E E (L 3)) E) E) (N (N (N (L 129) E E) E E) (N E (N
  E (L 66) E) E) (N E E (N E E (L 88))))))) (N (N (N (N E E (N E E (N E (L 70) E))) E E) E E)
  (N E (N E (N E E (N E E (N E (L 1) E))) E) E) (N (N (N (N E E (N E (L 70) E)) E E) E E) (N E
  (N E (N E E (N E (L 1) E)) E) E) (N (N (N (N E (L 75) E) E E) E E) (N (N (N (L 112) E E) E
  E) (N E (N E (L 61) E) E) (N E E (N E E (L 75)))) (N E E (N E E (N E (L 69) E))))))) (N (N
  (N (N E E (N E E (N E (N E (L 70) E) E))) E E) E E) (N E (N E (N E E (N E E (N E (N E (L 1)
  E) E))) E) E) (N (N (N (N E E (N E (N E (L 70) E) E)) E E) E E) (N E (N E (N E E (N E (N E
  (L 1) E) E)) E) E) (N (N (N (N E (N E (L 74) E) E) E E) E E) (N (N (N (N E (L 74) E) E E) E
  E) (N (N (N (L 113) E E) E E) (N E (N E (L 62) E) E) (N E E (N E E (L 76)))) (N E E (N E E
  (N E (L 68) E)))) (N E E (N E E (N E (N E (L 69) E) E))))))) (N (N (N (N (N (N (N E E (N E E
  (L 135))) E E) E E) (N E (N E (N E E (N E E (L 6))) E) E) (N (N (N (N E E (L 134)) E E) E E)
  (N E (N E (N E E (L 7)) E) E) (N (N (N (L 184) E E) E E) (N E (N E (L 91) E) E) (N E E (N E
  E (L 127)))))) (N E (N E (N (N E E (N E E (L 1))) E E) E) E) (N E E (N E E (N (N E E (N E E
  (L 1))) E E)))) (N E (N E (N (N (N E E (N E E (L 1))) E E) E E) E) E) (N E E (N E E (N (N (N
  E E (N E E (L 1))) E E) E E)))) (N (N (N (N E (N E (N E E (N E E (L 1))) E) E) E E) E E) (N
  (N (N (N E (N E E (N E E (L 1))) E) E E) E E) (N (N (N (N E E (N E E (L 7))) E E) E E) (N E
  (N E (N E E (N E E (L 1))) E) E) (N (N (N (N E E (L 7)) E E) E E) (N E (N E (N E E (L 1)) E)
  E) (N (N (N (L 8) E E) E E) (N E (N E (L 3) E) E) (N E E (N E E (L 6)))))) (N E E (N E E (N
  E (N E E (N E E (L 1))) E)))) (N E E (N E E (N E (N E (N E E (N E E (L 1))) E) E)))) (N (N
  (N (N (N (N (N E E (L 135)) E E) E E) (N E (N E (N E E (L 7)) E) E) (N (N (N (L 183) E E) E
  E) (N E (N E (L 91) E) E) (N E E (N E E (L 126))))) (N E (N E (N (N E E (L 1)) E E) E) E) (N
  E E (N E E (N (N E E (L 1)) E E)))) (N E (N E (N (N (N E E (L 1)) E E) E E) E) E) (N E E (N
  E E (N (N (N E E (L 1)) E E) E E)))) (N (N (N (N E (N E (N E E (L 1)) E) E) E E) E E) (N (N
  (N (N E (N E E (L 1)) E) E E) E E) (N (N (N (N E E (L 6)) E E) E E) (N E (N E (N E E (L 1))
  E) E) (N (N (N (L 7) E E) E E) (N E (N E (L 3) E) E) (N E E (N E E (L 5))))) (N E E (N E E
  (N E (N E E (L 1)) E)))) (N E E (N E E (N E (N E (N E E (L 1)) E) E)))) (N (N (N (N (N (N (L
  342) E E) E E) (N E (N E (L 129) E) E) (N E E (N E E (L 172)))) (N E (N E (N (L 37) E E) E)
  E) (N E E (N E E (N (L 43) E E)))) (N E (N E (N (N (L 36) E E) E E) E) E) (N E E (N E E (N
  (N (L 41) E E) E E)))) (N (N (N (N E (N E (L 80) E) E) E E) E E) (N (N (N (N E (L 82) E) E
  E) E E) (N (N (N (L 129) E E) E E) (N E (N E (L 70) E) E) (N E E (N E E (L 86)))) (N E E (N
  E E (N E (L 76) E)))) (N E E (N E E (N E (N E (L 75) E) E)))) (N (N (N (N E E (N E E (L
  126))) E E) E E) (N E (N E (N E E (N E E (L 5))) E) E) (N (N (N (N E E (L 127)) E E) E E) (N
  E (N E (N E E (L 6)) E) E) (N (N (N (L 176) E E) E E) (N E (N E (L 88) E) E) (N E E (N E E
  (L 121))))))))))
def dp7 : Trie 9 :=
  (N (N (N (N (N (N (N (N (N (L 2861) E E) E E) (N E (N E (L 832) E) E) (N E E (N E E (L
  1586)))) (N E (N E (N (L 323) E E) E) E) (N E E (N E E (N (L 352) E E)))) (N E (N E (N (N (L
  248) E E) E E) E) E) (N E E (N E E (N (N (L 267) E E) E E)))) (N (N (N (N E (N E (L 284) E)
  E) E E) E E) (N (N (N (N E (L 286) E) E E) E E) (N (N (N (L 582) E E) E E) (N E (N E (L 264)
  E) E) (N E E (N E E (L 387)))) (N E E (N E E (N E (L 275) E)))) (N E E (N E E (N E (N E (L
  274) E) E)))) (N (N (N (N E E (N E E (L 1167))) E E) E E) (N E (N E (N E E (N E E (L 140)))
  E) E) (N (N (N (N E E (L 1202)) E E) E E) (N E (N E (N E E (L 185)) E) E) (N (N (N (L 1408)
  E E) E E) (N E (N E (L 471) E) E) (N E E (N E E (L 1046))))))) (N (N (N (N E (N E (N (L 71)
  E E) E) E) E E) E E) (N (N (N (N E (N (L 71) E E) E) E E) E E) (N (N (N (N (L 248) E E) E E)
  (N E (N E (L 75) E) E) (N E E (N E E (L 112)))) (N E (N E (N (L 69) E E) E) E) (N E E (N E E
  (N (L 75) E E)))) (N E E (N E E (N E (N (L 70) E E) E)))) (N E E (N E E (N E (N E (N (L 70)
  E E) E) E)))) (N (N (N (N E E (N E E (N (L 84) E E))) E E) E E) (N E (N E (N E E (N E E (N
  (L 1) E E))) E) E) (N (N (N (N E E (N (L 84) E E)) E E) E E) (N E (N E (N E E (N (L 1) E E))
  E) E) (N (N (N (N (L 267) E E) E E) (N E (N E (L 80) E) E) (N E E (N E E (L 119)))) (N E (N
  E (N (L 74) E E) E) E) (N E E (N E E (N (L 83) E E))))))) (N (N (N (N E (N E (N (N (L 71) E
  E) E E) E) E) E E) E E) (N (N (N (N E (N (N (L 71) E E) E E) E) E E) E E) (N (N (N (N (N (L
  323) E E) E E) (N E (N E (L 76) E) E) (N E E (N E E (L 113)))) (N E (N E (N (L 68) E E) E)
  E) (N E E (N E E (N (L 74) E E)))) (N E (N E (N (N (L 69) E E) E E) E) E) (N E E (N E E (N
  (N (L 74) E E) E E)))) (N E E (N E E (N E (N (N (L 70) E E) E E) E)))) (N E E (N E E (N E (N
  E (N (N (L 70) E E) E E) E) E)))) (N (N (N (N E E (N E E (N (N (L 84) E E) E E))) E E) E E)
  (N E (N E (N E E (N E E (N (N (L 1) E E) E E))) E) E) (N (N (N (N E E (N (N (L 84) E E) E
  E)) E E) E E) (N E (N E (N E E (N (N (L 1) E E) E E)) E) E) (N (N (N (N (N (L 352) E E) E E)
  (N E (N E (L 82) E) E) (N E E (N E E (L 121)))) (N E (N E (N (L 74) E E) E) E) (N E E (N E E
  (N (L 81) E E)))) (N E (N E (N (N (L 75) E E) E E) E) E) (N E E (N E E (N (N (L 83) E E) E
  E))))))) (N (N (N (N (N (N (N E (N E (L 151) E) E) E E) E E) (N (N (N (N E (L 149) E) E E) E
  E) (N (N (N (L 286) E E) E E) (N E (N E (L 133) E) E) (N E E (N E E (L 192)))) (N E E (N E E
  (N E (L 141) E)))) (N E E (N E E (N E (N E (L 142) E) E)))) (N E (N E (N (N E (N E (L 1) E)
  E) E E) E) E) (N E E (N E E (N (N E (N E (L 1) E) E) E E)))) (N E (N E (N (N (N E (N E (L 1)
  E) E) E E) E E) E) E) (N E E (N E E (N (N (N E (N E (L 1) E) E) E E) E E)))) (N (N (N (N (N
  (N (N E (L 151) E) E E) E E) (N (N (N (L 284) E E) E E) (N E (N E (L 131) E) E) (N E E (N E
  E (L 190)))) (N E E (N E E (N E (L 141) E)))) (N E (N E (N (N E (L 1) E) E E) E) E) (N E E
  (N E E (N (N E (L 1) E) E E)))) (N E (N E (N (N (N E (L 1) E) E E) E E) E) E) (N E E (N E E
  (N (N (N E (L 1) E) E E) E E)))) (N (N (N (N (N (N (L 832) E E) E E) (N E (N E (L 258) E) E)
  (N E E (N E E (L 471)))) (N E (N E (N (L 76) E E) E) E) (N E E (N E E (N (L 82) E E)))) (N E
  (N E (N (N (L 75) E E) E E) E) E) (N E E (N E E (N (N (L 80) E E) E E)))) (N (N (N (N E (N E
  (L 131) E) E) E E) E E) (N (N (N (N E (L 133) E) E E) E E) (N (N (N (L 264) E E) E E) (N E
  (N E (L 121) E) E) (N E E (N E E (L 176)))) (N E E (N E E (N E (L 127) E)))) (N E E (N E E
  (N E (N E (L 126) E) E)))) (N (N (N (N E E (N E E (L 378))) E E) E E) (N E (N E (N E E (N E
  E (L 41))) E) E) (N (N (N (N E E (L 379)) E E) E E) (N E (N E (N E E (L 43)) E) E) (N (N (N
  (L 471) E E) E E) (N E (N E (L 172) E) E) (N E E (N E E (L 342))))))) (N (N (N (N E E (N E E
  (N E (L 136) E))) E E) E E) (N E (N E (N E E (N E E (N E (L 1) E))) E) E) (N (N (N (N E E (N
  E (L 136) E)) E E) E E) (N E (N E (N E E (N E (L 1) E)) E) E) (N (N (N (N E (L 142) E) E E)
  E E) (N (N (N (L 274) E E) E E) (N E (N E (L 126) E) E) (N E E (N E E (L 183)))) (N E E (N E
  E (N E (L 135) E))))))) (N (N (N (N E E (N E E (N E (N E (L 136) E) E))) E E) E E) (N E (N E
  (N E E (N E E (N E (N E (L 1) E) E))) E) E) (N (N (N (N E E (N E (N E (L 136) E) E)) E E) E
  E) (N E (N E (N E E (N E (N E (L 1) E) E)) E) E) (N (N (N (N E (N E (L 141) E) E) E E) E E)
  (N (N (N (N E (L 141) E) E E) E E) (N (N (N (L 275) E E) E E) (N E (N E (L 127) E) E) (N E E
  (N E E (L 184)))) (N E E (N E E (N E (L 134) E)))) (N E E (N E E (N E (N E (L 135) E)
  E))))))) (N (N (N (N (N (N (N E E (N E E (L 1092))) E E) E E) (N E (N E (N E E (N E E (L
  140))) E) E) (N (N (N (N E E (L 1063)) E E) E E) (N E (N E (N E E (L 183)) E) E) (N (N (N (L
  1202) E E) E E) (N E (N E (L 379) E) E) (N E E (N E E (L 909)))))) (N E (N E (N (N E E (N E
  E (L 30))) E E) E) E) (N E E (N E E (N (N E E (N E E (L 31))) E E)))) (N E (N E (N (N (N E E
  (N E E (L 30))) E E) E E) E) E) (N E E (N E E (N (N (N E E (N E E (L 31))) E E) E E)))) (N
  (N (N (N E (N E (N E E (N E E (L 43))) E) E) E E) E E) (N (N (N (N E (N E E (N E E (L 43)))
  E) E E) E E) (N (N (N (N E E (N E E (L 184))) E E) E E) (N E (N E (N E E (N E E (L 41))) E)
  E) (N (N (N (N E E (L 183)) E E) E E) (N E (N E (N E E (L 39)) E) E) (N (N (N (L 185) E E) E
  E) (N E (N E (L 43) E) E) (N E E (N E E (L 150)))))) (N E E (N E E (N E (N E E (N E E (L
  42))) E)))) (N E E (N E E (N E (N E (N E E (N E E (L 42))) E) E)))) (N (N (N (N (N (N (N E E
  (L 1092)) E E) E E) (N E (N E (N E E (L 184)) E) E) (N (N (N (L 1167) E E) E E) (N E (N E (L
  378) E) E) (N E E (N E E (L 875))))) (N E (N E (N (N E E (L 30)) E E) E) E) (N E E (N E E (N
  (N E E (L 31)) E E)))) (N E (N E (N (N (N E E (L 30)) E E) E E) E) E) (N E E (N E E (N (N (N
  E E (L 31)) E E) E E)))) (N (N (N (N E (N E (N E E (L 43)) E) E) E E) E E) (N (N (N (N E (N
  E E (L 43)) E) E E) E E) (N (N (N (N E E (L 140)) E E) E E) (N E (N E (N E E (L 41)) E) E)
  (N (N (N (L 140) E E) E E) (N E (N E (L 41) E) E) (N E E (N E E (L 107))))) (N E E (N E E (N
  E (N E E (L 42)) E)))) (N E E (N E E (N E (N E (N E E (L 42)) E) E)))) (N (N (N (N (N (N (L
  1586) E E) E E) (N E (N E (L 471) E) E) (N E E (N E E (L 978)))) (N E (N E (N (L 113) E E)
  E) E) (N E E (N E E (N (L 121) E E)))) (N E (N E (N (N (L 112) E E) E E) E) E) (N E E (N E E
  (N (N (L 119) E E) E E)))) (N (N (N (N E (N E (L 190) E) E) E E) E E) (N (N (N (N E (L 192)
  E) E E) E E) (N (N (N (L 387) E E) E E) (N E (N E (L 176) E) E) (N E E (N E E (L 258)))) (N
  E E (N E E (N E (L 184) E)))) (N E E (N E E (N E (N E (L 183) E) E)))) (N (N (N (N E E (N E
  E (L 875))) E E) E E) (N E (N E (N E E (N E E (L 107))) E) E) (N (N (N (N E E (L 909)) E E)
  E E) (N E (N E (N E E (L 150)) E) E) (N (N (N (L 1046) E E) E E) (N E (N E (L 342) E) E) (N
  E E (N E E (L 783))))))))))
def dp8 : Trie 9 :=
  (N (N (N (N (N (N (N (N (N (L 8133) E E) E E) (N E (N E (L 3002) E) E) E) (N E (N E (N (L
  684) E E) E) E) E) (N E (N E (N (N (L 542) E E) E E) E) E) E) (N (N (N (N E (N E (L 1726) E)
  E) E E) E E) (N (N (N (N E (L 1809) E) E E) E E) (N (N (N (L 2522) E E) E E) (N E (N E (L
  1388) E) E) E) E) E) E) (N (N (N (N E (N E (N (L 137) E E) E) E) E E) E E) (N (N (N (N E (N
  (L 137) E E) E) E E) E E) (N (N (N (N (L 542) E E) E E) (N E (N E (L 183) E) E) E) (N E (N E
  (N (L 135) E E) E) E) E) E) E) E) (N (N (N (N E (N E (N (N (L 137) E E) E E) E) E) E E) E E)
  (N (N (N (N E (N (N (L 137) E E) E E) E) E E) E E) (N (N (N (N (N (L 684) E E) E E) (N E (N
  E (L 184) E) E) E) (N E (N E (N (L 134) E E) E) E) E) (N E (N E (N (N (L 135) E E) E E) E)
  E) E) E) E) E) (N (N (N (N (N (N (N E (N E (L 1543) E) E) E E) E E) (N (N (N (N E (L 1468)
  E) E E) E E) (N (N (N (L 1809) E E) E E) (N E (N E (L 1059) E) E) E) E) E) (N E (N E (N (N E
  (N E (L 42) E) E) E E) E) E) E) (N E (N E (N (N (N E (N E (L 42) E) E) E E) E E) E) E) E) (N
  (N (N (N (N (N (N E (L 1543) E) E E) E E) (N (N (N (L 1726) E E) E E) (N E (N E (L 982) E)
  E) E) E) (N E (N E (N (N E (L 42) E) E E) E) E) E) (N E (N E (N (N (N E (L 42) E) E E) E E)
  E) E) E) (N (N (N (N (N (N (L 3002) E E) E E) (N E (N E (L 1236) E) E) E) (N E (N E (N (L
  184) E E) E) E) E) (N E (N E (N (N (L 183) E E) E E) E) E) E) (N (N (N (N E (N E (L 982) E)
  E) E E) E E) (N (N (N (N E (L 1059) E) E E) E E) (N (N (N (L 1388) E E) E E) (N E (N E (L
  783) E) E) E) E) E) E) E) E) E)
def dp9 : Trie 9 :=
  (N (N (N (N (N (N (N (N (N (L 37160) E E) E E) E E) E E) E E) E E) E E) E E) E E)
lemma dp_step0 : transTrie 0 dp0 = dp1 := rfl
lemma dp_step1 : transTrie 1 dp1 = dp2 := rfl
lemma dp_step2 : transTrie 2 dp2 = dp3 := rfl
lemma dp_step3 : transTrie 3 dp3 = dp4 := rfl
lemma dp_step4 : transTrie 4 dp4 = dp5 := rfl
lemma dp_step5 : transTrie 5 dp5 = dp6 := rfl
lemma dp_step6 : transTrie 6 dp6 = dp7 := rfl
lemma dp_step7 : transTrie 7 dp7 = dp8 := rfl
lemma dp_step8 : transTrie 8 dp8 = dp9 := rfl

def runDP : ℕ → Trie 9
  | 0 => dp0
  | c + 1 => transTrie c (runDP c)

lemma runDP_zero_get (v : Vec3 9) :
    (runDP 0).get v = if v = Vec3.zero 9 then 1 else 0 := by
  by_cases hv : v = Vec3.zero 9
  · subst hv; rfl
  · rw [if_neg hv]
    change dp0.get v = 0
    rcases v with ⟨⟩ | ⟨a0, v1⟩; rcases v1 with ⟨⟩ | ⟨a1, v2⟩
    rcases v2 with ⟨⟩ | ⟨a2, v3⟩; rcases v3 with ⟨⟩ | ⟨a3, v4⟩
    rcases v4 with ⟨⟩ | ⟨a4, v5⟩; rcases v5 with ⟨⟩ | ⟨a5, v6⟩
    rcases v6 with ⟨⟩ | ⟨a6, v7⟩; rcases v7 with ⟨⟩ | ⟨a7, v8⟩
    rcases v8 with ⟨⟩ | ⟨a8, v9⟩; cases v9
    fin_cases a0
    · fin_cases a1
      · fin_cases a2
        · fin_cases a3
          · fin_cases a4
            · fin_cases a5
              · fin_cases a6
                · fin_cases a7
                  · fin_cases a8
                    · exact absurd rfl hv
                    · rfl
                    · rfl
                  · rfl
                  · rfl
                · rfl
                · rfl
              · rfl
              · rfl
            · rfl
            · rfl
          · rfl
          · rfl
        · rfl
        · rfl
      · rfl
      · rfl
    · rfl
    · rfl

lemma runDP_9_val : (runDP 9).get (Vec3.zero 9) = 37160 := by
  have h : runDP 9 = dp9 := by
    change transTrie 8 (transTrie 7 (transTrie 6 (transTrie 5 (transTrie 4
      (transTrie 3 (transTrie 2 (transTrie 1 (transTrie 0 dp0)))))))) = dp9
    rw [dp_step0, dp_step1, dp_step2, dp_step3, dp_step4, dp_step5, dp_step6, dp_step7, dp_step8]
  rw [h]
  rfl

-- Exact specification of isStep via column tile sets T on rows [r0, r0 + d)
def IsColSlice (c d r0 : ℕ) (v w : Vec3 d) (T : Finset (ℕ × ℕ × Bool)) : Prop :=
  (∀ p ∈ T, p.2.1 = c ∧ (p.2.2 = true → c ≤ 6) ∧
    ∀ cell ∈ cells p, r0 ≤ cell.1 ∧ cell.1 < r0 + d) ∧
  (∀ i : Fin d,
    match v.get i with
    | ⟨0, _⟩ =>
      (T.filter (fun p => (r0 + i.1, c) ∈ cells p)).card = 1 ∧
      ((w.get i = 2 ∧ (r0 + i.1, c, true) ∈ T) ∨
       (w.get i = 0 ∧ (r0 + i.1, c, true) ∉ T))
    | ⟨1, _⟩ => (T.filter (fun p => (r0 + i.1, c) ∈ cells p)).card = 0 ∧ w.get i = 0
    | ⟨2, _⟩ => (T.filter (fun p => (r0 + i.1, c) ∈ cells p)).card = 0 ∧ w.get i = 1)

lemma isColSlice_tile_bounds {c d r0 : ℕ} {v w : Vec3 d} {T : Finset (ℕ × ℕ × Bool)}
    (hT : IsColSlice c d r0 v w T) (p : ℕ × ℕ × Bool) (hp : p ∈ T) :
    (p.2.2 = true ∧ r0 ≤ p.1 ∧ p.1 < r0 + d ∧ c ≤ 6) ∨
    (p.2.2 = false ∧ r0 ≤ p.1 ∧ p.1 + 2 < r0 + d) := by
  have hp1 := hT.1 p hp
  rcases p with ⟨r, j, b⟩
  cases b
  · right
    have h0 := hp1.2.2 (r, j) (mem_cells_false.mpr (Or.inl rfl))
    have h2 := hp1.2.2 (r + 2, j) (mem_cells_false.mpr (Or.inr (Or.inr rfl)))
    exact ⟨rfl, h0.1, h2.2⟩
  · left
    have h0 := hp1.2.2 (r, j) (mem_cells_true.mpr (Or.inl rfl))
    exact ⟨rfl, h0.1, h0.2, hp1.2.1 rfl⟩

lemma tile_row_eq_of_mem_ge {p : ℕ × ℕ × Bool} {r0 : ℕ} {cell : ℕ × ℕ}
    (hmem : cell ∈ cells p) (hge : r0 ≤ p.1) (hle : cell.1 ≤ r0) : p.1 = r0 := by
  rcases p with ⟨r, j, b⟩
  cases b
  · rw [mem_cells_false] at hmem
    rcases hmem with h | h | h <;> (have h1 := (Prod.mk.inj h).1; dsimp only at *; omega)
  · rw [mem_cells_true] at hmem
    rcases hmem with h | h | h <;> (have h1 := (Prod.mk.inj h).1; dsimp only at *; omega)

lemma tile_row_lt_of_mem_lt {p : ℕ × ℕ × Bool} {k : ℕ} {cell : ℕ × ℕ}
    (hmem : cell ∈ cells p) (hlt : cell.1 < k) : p.1 < k := by
  rcases p with ⟨r, j, b⟩
  cases b
  · rw [mem_cells_false] at hmem
    rcases hmem with h | h | h <;> (have h1 := (Prod.mk.inj h).1; dsimp only at *; omega)
  · rw [mem_cells_true] at hmem
    rcases hmem with h | h | h <;> (have h1 := (Prod.mk.inj h).1; dsimp only at *; omega)

lemma isColSlice_cons_pos {c d r0 : ℕ} {x y : Fin 3} {xs ys : Vec3 d}
    {T : Finset (ℕ × ℕ × Bool)} (hx : x = 1 ∨ x = 2) :
    IsColSlice c (d + 1) r0 (.cons x xs) (.cons y ys) T ↔
      ((x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 1)) ∧ IsColSlice c d (r0 + 1) xs ys T := by
  constructor
  · intro hT
    have h0 := hT.2 0
    simp only [Vec3.get_cons_zero, Fin.val_zero, add_zero] at h0
    have hxy : (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 1) := by
      rcases hx with rfl | rfl
      · left; exact ⟨rfl, h0.2⟩
      · right; exact ⟨rfl, h0.2⟩
    have hcard0 : (T.filter (fun p => (r0, c) ∈ cells p)).card = 0 := by
      rcases hx with rfl | rfl
      · exact h0.1
      · exact h0.1
    refine ⟨hxy, ?_, ?_⟩
    · intro p hp
      refine ⟨(hT.1 p hp).1, (hT.1 p hp).2.1, fun cell hcell => ?_⟩
      have hbd := (hT.1 p hp).2.2 cell hcell
      refine ⟨?_, by omega⟩
      by_contra hlt
      have hpr : p.1 = r0 := tile_row_eq_of_mem_ge hcell
        ((hT.1 p hp).2.2 (p.1, p.2.1) (anchor_mem_cells p)).1 (by omega)
      have hpc : p.2.1 = c := (hT.1 p hp).1
      have hpos : 0 < (T.filter (fun q => (r0, c) ∈ cells q)).card :=
        Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, by rw [← hpr, ← hpc]; exact anchor_mem_cells p⟩⟩
      omega
    · intro i
      have hi := hT.2 i.succ
      simp only [Vec3.get_cons_succ, Fin.val_succ] at hi
      have heq' : r0 + 1 + i.1 = r0 + (i.1 + 1) := by omega
      cases hvi : xs.get i with
      | mk val hv =>
        match val, hv with
        | 0, _ => simp only [hvi] at hi ⊢; rw [heq']; exact hi
        | 1, _ => simp only [hvi] at hi ⊢; rw [heq']; exact hi
        | 2, _ => simp only [hvi] at hi ⊢; rw [heq']; exact hi
  · rintro ⟨hxy, hT⟩
    refine ⟨fun p hp => ⟨(hT.1 p hp).1, (hT.1 p hp).2.1, fun cell hc =>
      ⟨by have := (hT.1 p hp).2.2 cell hc; omega,
       by have := (hT.1 p hp).2.2 cell hc; omega⟩⟩, fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Vec3.get_cons_zero, Fin.val_zero, add_zero]
      have h0 : (T.filter (fun p => (r0, c) ∈ cells p)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p hp hmem
        have := (hT.1 p hp).2.2 (r0, c) hmem
        omega
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨h0, rfl⟩
    · simp only [Vec3.get_cons_succ, Fin.val_succ]
      have hj := hT.2 j
      have heq' : r0 + (j.1 + 1) = r0 + 1 + j.1 := by omega
      cases hvj : xs.get j with
      | mk val hv =>
        match val, hv with
        | 0, _ => simp only [hvj] at hj ⊢; rw [heq']; exact hj
        | 1, _ => simp only [hvj] at hj ⊢; rw [heq']; exact hj
        | 2, _ => simp only [hvj] at hj ⊢; rw [heq']; exact hj

lemma isColSlice_cons_zero_two {c d r0 : ℕ} {xs ys : Vec3 d} {T : Finset (ℕ × ℕ × Bool)} :
    IsColSlice c (d + 1) r0 (.cons 0 xs) (.cons 2 ys) T ↔
      c ≤ 6 ∧ (r0, c, true) ∈ T ∧ IsColSlice c d (r0 + 1) xs ys (T.erase (r0, c, true)) := by
  constructor
  · intro hT
    have h0 := hT.2 0
    simp only [Vec3.get_cons_zero, Fin.val_zero, add_zero] at h0
    obtain ⟨hcard0, hcase0⟩ := h0
    have htrue : (r0, c, true) ∈ T := by
      rcases hcase0 with ⟨_, h⟩ | ⟨h02, _⟩
      · exact h
      · exact absurd h02 (by decide)
    have hc6 : c ≤ 6 := (hT.1 _ htrue).2.1 rfl
    obtain ⟨p0, hp0⟩ := Finset.card_eq_one.mp hcard0
    have htr_in : (r0, c, true) ∈ T.filter (fun p => (r0, c) ∈ cells p) := by
      rw [Finset.mem_filter]; exact ⟨htrue, anchor_mem_cells _⟩
    rw [hp0, Finset.mem_singleton] at htr_in
    refine ⟨hc6, htrue, ?_, ?_⟩
    · intro p hp
      obtain ⟨hpne, hpT⟩ := Finset.mem_erase.mp hp
      refine ⟨(hT.1 p hpT).1, (hT.1 p hpT).2.1, fun cell hcell => ?_⟩
      have hbd := (hT.1 p hpT).2.2 cell hcell
      refine ⟨?_, by omega⟩
      by_contra hlt
      have hpr : p.1 = r0 := tile_row_eq_of_mem_ge hcell
        ((hT.1 p hpT).2.2 (p.1, p.2.1) (anchor_mem_cells p)).1 (by omega)
      have hpc : p.2.1 = c := (hT.1 p hpT).1
      have hpin : p ∈ T.filter (fun q => (r0, c) ∈ cells q) := by
        rw [Finset.mem_filter]
        exact ⟨hpT, by rw [← hpr, ← hpc]; exact anchor_mem_cells p⟩
      rw [hp0, Finset.mem_singleton] at hpin
      exact hpne (hpin.trans htr_in.symm)
    · intro i
      have hi := hT.2 i.succ
      simp only [Vec3.get_cons_succ, Fin.val_succ] at hi
      have hfeq : (T.erase (r0, c, true)).filter (fun p => (r0 + 1 + i.1, c) ∈ cells p) =
          T.filter (fun p => (r0 + (i.1 + 1), c) ∈ cells p) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, hpT⟩, hmem⟩
          exact ⟨hpT, by convert hmem using 2; omega⟩
        · rintro ⟨hpT, hmem⟩
          refine ⟨⟨?_, hpT⟩, by convert hmem using 2; omega⟩
          rintro rfl
          rw [mem_cells_true] at hmem
          rcases hmem with h | h | h <;> (have h1 := (Prod.mk.inj h).1; omega)
      have hnot_er : ((r0 + 1 + i.1, c, true) ∈ T.erase (r0, c, true)) ↔
          ((r0 + (i.1 + 1), c, true) ∈ T) := by
        rw [Finset.mem_erase]
        have heq' : r0 + 1 + i.1 = r0 + (i.1 + 1) := by omega
        simp [heq']
      cases hvi : xs.get i with
      | mk val hv =>
        match val, hv with
        | 0, _ => simp only [hvi] at hi ⊢; rw [hfeq, hnot_er]; exact hi
        | 1, _ => simp only [hvi] at hi ⊢; rw [hfeq]; exact hi
        | 2, _ => simp only [hvi] at hi ⊢; rw [hfeq]; exact hi
  · rintro ⟨hc6, htrue, hT'⟩
    have hTeq : insert (r0, c, true) (T.erase (r0, c, true)) = T := Finset.insert_erase htrue
    rw [← hTeq]
    let T' := T.erase (r0, c, true)
    change IsColSlice c (d + 1) r0 (.cons 0 xs) (.cons 2 ys) (insert (r0, c, true) T')
    refine ⟨?_, ?_⟩
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · refine ⟨rfl, fun _ => hc6, fun cell hcell => ?_⟩
        rw [mem_cells_true] at hcell
        rcases hcell with rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩
      · exact ⟨(hT'.1 p hp').1, (hT'.1 p hp').2.1, fun cell hc =>
          ⟨by have := (hT'.1 p hp').2.2 cell hc; omega,
           by have := (hT'.1 p hp').2.2 cell hc; omega⟩⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Vec3.get_cons_zero, Fin.val_zero, add_zero]
        have hfilt : (insert (r0, c, true) T').filter (fun p => (r0, c) ∈ cells p) =
            {(r0, c, true)} := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | hp', hmem⟩
            · rfl
            · exfalso; have := (hT'.1 p hp').2.2 (r0, c) hmem; omega
          · rintro rfl; exact ⟨Or.inl rfl, anchor_mem_cells _⟩
        rw [hfilt, Finset.card_singleton]
        exact ⟨rfl, Or.inl ⟨trivial, Finset.mem_insert_self (r0, c, true) T'⟩⟩
      · simp only [Vec3.get_cons_succ, Fin.val_succ]
        have hj := hT'.2 j
        have hfeq : (insert (r0, c, true) T').filter (fun p => (r0 + (j.1 + 1), c) ∈ cells p) =
            T'.filter (fun p => (r0 + 1 + j.1, c) ∈ cells p) := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hp', hmem⟩
            · rw [mem_cells_true] at hmem
              rcases hmem with h | h | h <;> (have h1 := (Prod.mk.inj h).1; omega)
            · exact ⟨hp', by convert hmem using 2; omega⟩
          · rintro ⟨hp', hmem⟩
            exact ⟨Or.inr hp', by convert hmem using 2; omega⟩
        have hins : ((r0 + (j.1 + 1), c, true) ∈ insert (r0, c, true) T') ↔
            ((r0 + 1 + j.1, c, true) ∈ T') := by
          rw [Finset.mem_insert]
          have hne : (r0 + (j.1 + 1), c, true) ≠ (r0, c, true) := by
            intro h; have h1 := (Prod.mk.inj h).1; omega
          have heq' : r0 + (j.1 + 1) = r0 + 1 + j.1 := by omega
          rw [or_iff_right hne, heq']
        cases hvj : xs.get j with
        | mk val hv =>
          match val, hv with
          | 0, _ => simp only [hvj] at hj ⊢; rw [hfeq, hins]; exact hj
          | 1, _ => simp only [hvj] at hj ⊢; rw [hfeq]; exact hj
          | 2, _ => simp only [hvj] at hj ⊢; rw [hfeq]; exact hj

lemma isColSlice_cons_zero_zero_imp {c d r0 : ℕ} {xs ys : Vec3 d} {T : Finset (ℕ × ℕ × Bool)}
    (hT : IsColSlice c (d + 1) r0 (.cons 0 xs) (.cons 0 ys) T) :
    (r0, c, false) ∈ T ∧ 2 ≤ d := by
  have h0 := hT.2 0
  simp only [Vec3.get_cons_zero, Fin.val_zero, add_zero] at h0
  obtain ⟨hcard0, hcase0⟩ := h0
  have hnottrue : (r0, c, true) ∉ T := by
    rcases hcase0 with ⟨h02, _⟩ | ⟨_, h⟩
    · exact absurd h02 (by decide)
    · exact h
  obtain ⟨p0, hp0⟩ := Finset.card_eq_one.mp hcard0
  have hp0_mem : p0 ∈ T ∧ (r0, c) ∈ cells p0 := by
    have : p0 ∈ T.filter (fun p => (r0, c) ∈ cells p) := by rw [hp0]; simp
    exact Finset.mem_filter.mp this
  have hpr : p0.1 = r0 := tile_row_eq_of_mem_ge hp0_mem.2
    ((hT.1 p0 hp0_mem.1).2.2 (p0.1, p0.2.1) (anchor_mem_cells p0)).1 le_rfl
  have hpc : p0.2.1 = c := (hT.1 p0 hp0_mem.1).1
  have hp0_eq : p0 = (r0, c, false) := by
    rcases p0 with ⟨r, j, b⟩
    dsimp only at hpr hpc
    subst hpr; subst hpc
    cases b
    · rfl
    · exact absurd hp0_mem.1 hnottrue
  have hfalse : (r0, c, false) ∈ T := hp0_eq ▸ hp0_mem.1
  have h2 := (hT.1 _ hfalse).2.2 (r0 + 2, c) (mem_cells_false.mpr (Or.inr (Or.inr rfl)))
  exact ⟨hfalse, by omega⟩

lemma isColSlice_cons_zero_zero_succ {c d' r0 : ℕ} {x1 x2 y1 y2 : Fin 3} {xs' ys' : Vec3 d'}
    {T : Finset (ℕ × ℕ × Bool)} :
    IsColSlice c (d' + 3) r0 (.cons 0 (.cons x1 (.cons x2 xs'))) (.cons 0 (.cons y1 (.cons y2 ys'))) T ↔
      x1 = 0 ∧ x2 = 0 ∧ y1 = 0 ∧ y2 = 0 ∧ (r0, c, false) ∈ T ∧
      IsColSlice c d' (r0 + 3) xs' ys' (T.erase (r0, c, false)) := by
  constructor
  · intro hT
    have hfalse : (r0, c, false) ∈ T := (isColSlice_cons_zero_zero_imp hT).1
    have hcov0 : (r0, c, false) ∈ T.filter (fun p => (r0 + 0, c) ∈ cells p) :=
      Finset.mem_filter.mpr ⟨hfalse, by rw [add_zero]; exact anchor_mem_cells _⟩
    have hcov1 : (r0, c, false) ∈ T.filter (fun p => (r0 + 1, c) ∈ cells p) :=
      Finset.mem_filter.mpr ⟨hfalse, mem_cells_false.mpr (Or.inr (Or.inl rfl))⟩
    have hcov2 : (r0, c, false) ∈ T.filter (fun p => (r0 + 2, c) ∈ cells p) :=
      Finset.mem_filter.mpr ⟨hfalse, mem_cells_false.mpr (Or.inr (Or.inr rfl))⟩
    have h0 := hT.2 ⟨0, by omega⟩
    have h1 := hT.2 ⟨1, by omega⟩
    have h2 := hT.2 ⟨2, by omega⟩
    have hget0v : Vec3.get (d := d' + 3) (.cons 0 (.cons x1 (.cons x2 xs'))) ⟨0, by omega⟩ = 0 := rfl
    have hget1v : Vec3.get (d := d' + 3) (.cons 0 (.cons x1 (.cons x2 xs'))) ⟨1, by omega⟩ = x1 := rfl
    have hget2v : Vec3.get (d := d' + 3) (.cons 0 (.cons x1 (.cons x2 xs'))) ⟨2, by omega⟩ = x2 := rfl
    have hget1w : Vec3.get (d := d' + 3) (.cons 0 (.cons y1 (.cons y2 ys'))) ⟨1, by omega⟩ = y1 := rfl
    have hget2w : Vec3.get (d := d' + 3) (.cons 0 (.cons y1 (.cons y2 ys'))) ⟨2, by omega⟩ = y2 := rfl
    rw [hget0v] at h0
    rw [hget1v, hget1w] at h1
    rw [hget2v, hget2w] at h2
    have hpos1 : 0 < (T.filter (fun p => (r0 + 1, c) ∈ cells p)).card := Finset.card_pos.mpr ⟨_, hcov1⟩
    have hpos2 : 0 < (T.filter (fun p => (r0 + 2, c) ∈ cells p)).card := Finset.card_pos.mpr ⟨_, hcov2⟩
    have hx1 : x1 = 0 := by
      rcases x1 with ⟨x1v, hx1v⟩
      interval_cases x1v
      · rfl
      · dsimp only at h1; exact absurd h1.1 (by omega)
      · dsimp only at h1; exact absurd h1.1 (by omega)
    have hx2 : x2 = 0 := by
      rcases x2 with ⟨x2v, hx2v⟩
      interval_cases x2v
      · rfl
      · dsimp only at h2; exact absurd h2.1 (by omega)
      · dsimp only at h2; exact absurd h2.1 (by omega)
    subst hx1; subst hx2
    have hfilt0 : T.filter (fun p => (r0 + 0, c) ∈ cells p) = {(r0, c, false)} := by
      obtain ⟨q, hq⟩ := Finset.card_eq_one.mp h0.1
      rw [hq] at hcov0 ⊢; rw [Finset.mem_singleton] at hcov0; rw [hcov0]
    have hfilt1 : T.filter (fun p => (r0 + 1, c) ∈ cells p) = {(r0, c, false)} := by
      obtain ⟨q, hq⟩ := Finset.card_eq_one.mp h1.1
      rw [hq] at hcov1 ⊢; rw [Finset.mem_singleton] at hcov1; rw [hcov1]
    have hfilt2 : T.filter (fun p => (r0 + 2, c) ∈ cells p) = {(r0, c, false)} := by
      obtain ⟨q, hq⟩ := Finset.card_eq_one.mp h2.1
      rw [hq] at hcov2 ⊢; rw [Finset.mem_singleton] at hcov2; rw [hcov2]
    have hy1 : y1 = 0 := by
      rcases h1.2 with ⟨_, htr⟩ | ⟨hy, _⟩
      · have htr_in : (r0 + 1, c, true) ∈ T.filter (fun p => (r0 + 1, c) ∈ cells p) :=
          Finset.mem_filter.mpr ⟨htr, anchor_mem_cells _⟩
        rw [hfilt1, Finset.mem_singleton] at htr_in
        have := (Prod.mk.inj htr_in).1; omega
      · exact hy
    have hy2 : y2 = 0 := by
      rcases h2.2 with ⟨_, htr⟩ | ⟨hy, _⟩
      · have htr_in : (r0 + 2, c, true) ∈ T.filter (fun p => (r0 + 2, c) ∈ cells p) :=
          Finset.mem_filter.mpr ⟨htr, anchor_mem_cells _⟩
        rw [hfilt2, Finset.mem_singleton] at htr_in
        have := (Prod.mk.inj htr_in).1; omega
      · exact hy
    subst hy1; subst hy2
    refine ⟨rfl, rfl, rfl, rfl, hfalse, ?_, ?_⟩
    · intro p hp
      obtain ⟨hpne, hpT⟩ := Finset.mem_erase.mp hp
      refine ⟨(hT.1 p hpT).1, (hT.1 p hpT).2.1, fun cell hcell => ?_⟩
      have hbd := (hT.1 p hpT).2.2 cell hcell
      refine ⟨?_, by omega⟩
      by_contra hlt
      have hpr_lt : p.1 < r0 + 3 := tile_row_lt_of_mem_lt hcell (by omega)
      have hpr_ge : r0 ≤ p.1 := ((hT.1 p hpT).2.2 (p.1, p.2.1) (anchor_mem_cells p)).1
      have hpc : p.2.1 = c := (hT.1 p hpT).1
      have hcases : p.1 = r0 ∨ p.1 = r0 + 1 ∨ p.1 = r0 + 2 := by omega
      rcases hcases with hr | hr | hr
      · have hpin : p ∈ T.filter (fun q => (r0 + 0, c) ∈ cells q) :=
          Finset.mem_filter.mpr ⟨hpT, by rw [add_zero, ← hr, ← hpc]; exact anchor_mem_cells p⟩
        rw [hfilt0, Finset.mem_singleton] at hpin; exact hpne hpin
      · have hpin : p ∈ T.filter (fun q => (r0 + 1, c) ∈ cells q) :=
          Finset.mem_filter.mpr ⟨hpT, by rw [← hr, ← hpc]; exact anchor_mem_cells p⟩
        rw [hfilt1, Finset.mem_singleton] at hpin; exact hpne hpin
      · have hpin : p ∈ T.filter (fun q => (r0 + 2, c) ∈ cells q) :=
          Finset.mem_filter.mpr ⟨hpT, by rw [← hr, ← hpc]; exact anchor_mem_cells p⟩
        rw [hfilt2, Finset.mem_singleton] at hpin; exact hpne hpin
    · intro i
      have hi := hT.2 ⟨i.1 + 3, by omega⟩
      have hvi_eq : (Vec3.get (d := d' + 3) (.cons 0 (.cons 0 (.cons 0 xs'))) ⟨i.1 + 3, by omega⟩) =
          xs'.get i := rfl
      have hwi_eq : (Vec3.get (d := d' + 3) (.cons 0 (.cons 0 (.cons 0 ys'))) ⟨i.1 + 3, by omega⟩) =
          ys'.get i := rfl
      rw [hvi_eq, hwi_eq] at hi
      have hfeq : (T.erase (r0, c, false)).filter (fun p => (r0 + 3 + i.1, c) ∈ cells p) =
          T.filter (fun p => (r0 + (i.1 + 3), c) ∈ cells p) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, hpT⟩, hmem⟩; exact ⟨hpT, by convert hmem using 2; omega⟩
        · rintro ⟨hpT, hmem⟩
          refine ⟨⟨?_, hpT⟩, by convert hmem using 2; omega⟩
          rintro rfl
          rw [mem_cells_false] at hmem
          rcases hmem with h | h | h <;> (have h1 := (Prod.mk.inj h).1; dsimp only at *; omega)
      have hnot_er : ((r0 + 3 + i.1, c, true) ∈ T.erase (r0, c, false)) ↔
          ((r0 + (i.1 + 3), c, true) ∈ T) := by
        rw [Finset.mem_erase]
        have heq' : r0 + 3 + i.1 = r0 + (i.1 + 3) := by omega
        simp [heq']
      cases hvi : xs'.get i with
      | mk val hv =>
        match val, hv with
        | 0, _ => simp only [hvi] at hi ⊢; rw [hfeq, hnot_er]; exact hi
        | 1, _ => simp only [hvi] at hi ⊢; rw [hfeq]; exact hi
        | 2, _ => simp only [hvi] at hi ⊢; rw [hfeq]; exact hi
  · rintro ⟨rfl, rfl, rfl, rfl, hfalse, hT'⟩
    have hTeq : insert (r0, c, false) (T.erase (r0, c, false)) = T := Finset.insert_erase hfalse
    rw [← hTeq]
    let T' := T.erase (r0, c, false)
    change IsColSlice c (d' + 3) r0 (.cons 0 (.cons 0 (.cons 0 xs'))) (.cons 0 (.cons 0 (.cons 0 ys')))
      (insert (r0, c, false) T')
    refine ⟨?_, ?_⟩
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · refine ⟨rfl, fun h => Bool.noConfusion h, fun cell hcell => ?_⟩
        rw [mem_cells_false] at hcell
        rcases hcell with rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩
      · exact ⟨(hT'.1 p hp').1, (hT'.1 p hp').2.1, fun cell hc =>
          ⟨by have := (hT'.1 p hp').2.2 cell hc; omega,
           by have := (hT'.1 p hp').2.2 cell hc; omega⟩⟩
    · intro i
      by_cases hi3 : i.1 < 3
      · have hget_v : Vec3.get (d := d' + 3) (.cons 0 (.cons 0 (.cons 0 xs'))) i = 0 := by
          rcases i with ⟨iv, hiv⟩; interval_cases iv <;> rfl
        have hget_w : Vec3.get (d := d' + 3) (.cons 0 (.cons 0 (.cons 0 ys'))) i = 0 := by
          rcases i with ⟨iv, hiv⟩; interval_cases iv <;> rfl
        rw [hget_v, hget_w]
        have hfilt : (insert (r0, c, false) T').filter (fun p => (r0 + i.1, c) ∈ cells p) =
            {(r0, c, false)} := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | hp', hmem⟩
            · rfl
            · exfalso; have := (hT'.1 p hp').2.2 (r0 + i.1, c) hmem; omega
          · rintro rfl
            refine ⟨Or.inl rfl, ?_⟩
            rw [mem_cells_false]
            rcases i with ⟨iv, hiv⟩
            interval_cases iv
            · left; rfl
            · right; left; rfl
            · right; right; rfl
        rw [hfilt, Finset.card_singleton]
        refine ⟨rfl, Or.inr ⟨rfl, ?_⟩⟩
        intro htr
        rcases Finset.mem_insert.mp htr with h | h'
        · exact Bool.noConfusion (Prod.mk.inj (Prod.mk.inj h).2).2
        · have := (hT'.1 _ h').2.2 (r0 + i.1, c) (anchor_mem_cells _)
          omega
      · let j : Fin d' := ⟨i.1 - 3, by omega⟩
        have hi_eq : i = ⟨j.1 + 3, by omega⟩ := Fin.ext (by dsimp [j]; omega)
        have hget_v : Vec3.get (d := d' + 3) (.cons 0 (.cons 0 (.cons 0 xs'))) i = xs'.get j := by
          rw [hi_eq]; rfl
        have hget_w : Vec3.get (d := d' + 3) (.cons 0 (.cons 0 (.cons 0 ys'))) i = ys'.get j := by
          rw [hi_eq]; rfl
        rw [hget_v, hget_w]
        have hj := hT'.2 j
        have hfeq : (insert (r0, c, false) T').filter (fun p => (r0 + i.1, c) ∈ cells p) =
            T'.filter (fun p => (r0 + 3 + j.1, c) ∈ cells p) := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hp', hmem⟩
            · rw [mem_cells_false] at hmem
              rcases hmem with h | h | h <;> (have h1 := (Prod.mk.inj h).1; omega)
            · exact ⟨hp', by convert hmem using 2; dsimp [j]; omega⟩
          · rintro ⟨hp', hmem⟩
            exact ⟨Or.inr hp', by convert hmem using 2; dsimp [j]; omega⟩
        have hins : ((r0 + i.1, c, true) ∈ insert (r0, c, false) T') ↔
            ((r0 + 3 + j.1, c, true) ∈ T') := by
          rw [Finset.mem_insert]
          have heq' : r0 + i.1 = r0 + 3 + j.1 := by dsimp [j]; omega
          simp [heq']
        cases hvj : xs'.get j with
        | mk val hv =>
          match val, hv with
          | 0, _ => simp only [hvj] at hj ⊢; rw [hfeq, hins]; exact hj
          | 1, _ => simp only [hvj] at hj ⊢; rw [hfeq]; exact hj
          | 2, _ => simp only [hvj] at hj ⊢; rw [hfeq]; exact hj

lemma isStep_iff_exists_colSlice (c : ℕ) :
    ∀ (d r0 : ℕ) (v w : Vec3 d),
      (isStep c v w = true ↔ ∃ T, IsColSlice c d r0 v w T) ∧
      ∀ T1 T2, IsColSlice c d r0 v w T1 → IsColSlice c d r0 v w T2 → T1 = T2 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro r0 v w
    cases d with
    | zero =>
      cases v; cases w
      refine ⟨⟨fun _ => ⟨∅, by simp [IsColSlice]⟩, fun _ => rfl⟩, fun T1 T2 h1 h2 => ?_⟩
      ext p
      constructor <;> intro hp
      · exfalso; have := (h1.1 p hp).2.2 (p.1, p.2.1) (anchor_mem_cells p); omega
      · exfalso; have := (h2.1 p hp).2.2 (p.1, p.2.1) (anchor_mem_cells p); omega
    | succ d =>
      rcases v with ⟨⟩ | ⟨x, xs⟩
      rcases w with ⟨⟩ | ⟨y, ys⟩
      fin_cases x <;> fin_cases y
      · -- x = 0, y = 0
        rcases d with _ | _ | d'
        · cases xs; cases ys
          refine ⟨⟨(fun h => by cases h), (fun ⟨T, hT⟩ => by
            have := (isColSlice_cons_zero_zero_imp hT).2; omega)⟩,
            fun T1 _ h1 _ => by have := (isColSlice_cons_zero_zero_imp h1).2; omega⟩
        · rcases xs with ⟨⟩ | ⟨_, _⟩; rcases ys with ⟨⟩ | ⟨_, _⟩
          refine ⟨⟨(fun h => by cases h), (fun ⟨T, hT⟩ => by
            have := (isColSlice_cons_zero_zero_imp hT).2; omega)⟩,
            fun T1 _ h1 _ => by have := (isColSlice_cons_zero_zero_imp h1).2; omega⟩
        · rcases xs with ⟨⟩ | ⟨x1, xs1⟩; rcases xs1 with ⟨⟩ | ⟨x2, xs'⟩
          rcases ys with ⟨⟩ | ⟨y1, ys1⟩; rcases ys1 with ⟨⟩ | ⟨y2, ys'⟩
          constructor
          · constructor
            · intro h
              have h00 : x1 = 0 ∧ x2 = 0 ∧ y1 = 0 ∧ y2 = 0 ∧ isStep c xs' ys' = true := by
                fin_cases x1 <;> fin_cases x2 <;> fin_cases y1 <;> fin_cases y2 <;>
                  first | (exact ⟨rfl, rfl, rfl, rfl, h⟩) | (cases h)
              rcases h00 with ⟨rfl, rfl, rfl, rfl, hst⟩
              obtain ⟨T', hT'⟩ := (ih d' (by omega) (r0 + 3) xs' ys').1.mp hst
              have hnot : (r0, c, false) ∉ T' := fun hm => by
                have := (hT'.1 _ hm).2.2 (r0, c) (anchor_mem_cells _); omega
              refine ⟨insert (r0, c, false) T', isColSlice_cons_zero_zero_succ.mpr
                ⟨rfl, rfl, rfl, rfl, Finset.mem_insert_self _ _, ?_⟩⟩
              rwa [Finset.erase_insert hnot]
            · rintro ⟨T, hT⟩
              obtain ⟨rfl, rfl, rfl, rfl, _, hT'⟩ := isColSlice_cons_zero_zero_succ.mp hT
              exact (ih d' (by omega) (r0 + 3) xs' ys').1.mpr ⟨_, hT'⟩
          · intro T1 T2 h1 h2
            obtain ⟨rfl, rfl, rfl, rfl, hf1, h1'⟩ := isColSlice_cons_zero_zero_succ.mp h1
            obtain ⟨_, _, _, _, hf2, h2'⟩ := isColSlice_cons_zero_zero_succ.mp h2
            have heq := (ih d' (by omega) (r0 + 3) xs' ys').2 _ _ h1' h2'
            rw [← Finset.insert_erase hf1, ← Finset.insert_erase hf2, heq]
      · -- x = 0, y = 1: impossible
        have himp : ∀ T, ¬ IsColSlice c (d + 1) r0 (.cons 0 xs) (.cons 1 ys) T := by
          intro T hT
          have h0 := hT.2 0
          simp only [Vec3.get_cons_zero] at h0
          rcases h0.2 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
        exact ⟨⟨fun h => by simp [isStep] at h, fun ⟨T, hT⟩ => absurd hT (himp T)⟩,
          fun T1 _ h1 _ => absurd h1 (himp T1)⟩
      · -- x = 0, y = 2
        constructor
        · constructor
          · intro h
            simp only [isStep, Bool.and_eq_true, decide_eq_true_eq] at h
            obtain ⟨T', hT'⟩ := (ih d (by omega) (r0 + 1) xs ys).1.mp h.2
            have hnot : (r0, c, true) ∉ T' := fun hm => by
              have := (hT'.1 _ hm).2.2 (r0, c) (anchor_mem_cells _); omega
            refine ⟨insert (r0, c, true) T', isColSlice_cons_zero_two.mpr
              ⟨h.1, Finset.mem_insert_self _ _, ?_⟩⟩
            rwa [Finset.erase_insert hnot]
          · rintro ⟨T, hT⟩
            obtain ⟨hc6, _, hT'⟩ := isColSlice_cons_zero_two.mp hT
            simp only [isStep, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨hc6, (ih d (by omega) (r0 + 1) xs ys).1.mpr ⟨_, hT'⟩⟩
        · intro T1 T2 h1 h2
          obtain ⟨_, ht1, h1'⟩ := isColSlice_cons_zero_two.mp h1
          obtain ⟨_, ht2, h2'⟩ := isColSlice_cons_zero_two.mp h2
          have heq := (ih d (by omega) (r0 + 1) xs ys).2 _ _ h1' h2'
          rw [← Finset.insert_erase ht1, ← Finset.insert_erase ht2, heq]
      · -- x = 1, y = 0
        constructor
        · constructor
          · intro h
            obtain ⟨T, hT⟩ := (ih d (by omega) (r0 + 1) xs ys).1.mp h
            exact ⟨T, (isColSlice_cons_pos (Or.inl rfl)).mpr ⟨Or.inl ⟨rfl, rfl⟩, hT⟩⟩
          · rintro ⟨T, hT⟩
            exact (ih d (by omega) (r0 + 1) xs ys).1.mpr
              ⟨T, ((isColSlice_cons_pos (Or.inl rfl)).mp hT).2⟩
        · intro T1 T2 h1 h2
          exact (ih d (by omega) (r0 + 1) xs ys).2 T1 T2
            ((isColSlice_cons_pos (Or.inl rfl)).mp h1).2
            ((isColSlice_cons_pos (Or.inl rfl)).mp h2).2
      · -- x = 1, y = 1: impossible
        have himp : ∀ T, ¬ IsColSlice c (d + 1) r0 (.cons 1 xs) (.cons 1 ys) T := fun T hT => by
          have := ((isColSlice_cons_pos (Or.inl rfl)).mp hT).1
          rcases this with ⟨_, h⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
        exact ⟨⟨fun h => by simp [isStep] at h, fun ⟨T, hT⟩ => absurd hT (himp T)⟩,
          fun T1 _ h1 _ => absurd h1 (himp T1)⟩
      · -- x = 1, y = 2: impossible
        have himp : ∀ T, ¬ IsColSlice c (d + 1) r0 (.cons 1 xs) (.cons 2 ys) T := fun T hT => by
          have := ((isColSlice_cons_pos (Or.inl rfl)).mp hT).1
          rcases this with ⟨_, h⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
        exact ⟨⟨fun h => by simp [isStep] at h, fun ⟨T, hT⟩ => absurd hT (himp T)⟩,
          fun T1 _ h1 _ => absurd h1 (himp T1)⟩
      · -- x = 2, y = 0: impossible
        have himp : ∀ T, ¬ IsColSlice c (d + 1) r0 (.cons 2 xs) (.cons 0 ys) T := fun T hT => by
          have := ((isColSlice_cons_pos (Or.inr rfl)).mp hT).1
          rcases this with ⟨h, _⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
        exact ⟨⟨fun h => by simp [isStep] at h, fun ⟨T, hT⟩ => absurd hT (himp T)⟩,
          fun T1 _ h1 _ => absurd h1 (himp T1)⟩
      · -- x = 2, y = 1
        constructor
        · constructor
          · intro h
            obtain ⟨T, hT⟩ := (ih d (by omega) (r0 + 1) xs ys).1.mp h
            exact ⟨T, (isColSlice_cons_pos (Or.inr rfl)).mpr ⟨Or.inr ⟨rfl, rfl⟩, hT⟩⟩
          · rintro ⟨T, hT⟩
            exact (ih d (by omega) (r0 + 1) xs ys).1.mpr
              ⟨T, ((isColSlice_cons_pos (Or.inr rfl)).mp hT).2⟩
        · intro T1 T2 h1 h2
          exact (ih d (by omega) (r0 + 1) xs ys).2 T1 T2
            ((isColSlice_cons_pos (Or.inr rfl)).mp h1).2
            ((isColSlice_cons_pos (Or.inr rfl)).mp h2).2
      · -- x = 2, y = 2: impossible
        have himp : ∀ T, ¬ IsColSlice c (d + 1) r0 (.cons 2 xs) (.cons 2 ys) T := fun T hT => by
          have := ((isColSlice_cons_pos (Or.inr rfl)).mp hT).1
          rcases this with ⟨h, _⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
        exact ⟨⟨fun h => by simp [isStep] at h, fun ⟨T, hT⟩ => absurd hT (himp T)⟩,
          fun T1 _ h1 _ => absurd h1 (himp T1)⟩

-- Partial tilings of columns 0 .. c-1 with frontier profile v : Vec3 9
open scoped Classical in
noncomputable def partialTilings (c : ℕ) (v : Vec3 9) : Finset (Finset (ℕ × ℕ × Bool)) :=
  (placements 3).powerset.filter (fun S =>
    (∀ p ∈ S, p.2.1 < c) ∧
    ∀ (r : Fin 9) (j : ℕ),
      (S.filter (fun p => (r.1, j) ∈ cells p)).card =
        if j < c + (v.get r).1 then 1 else 0)

lemma mem_partialTilings_iff {c : ℕ} {v : Vec3 9} {S : Finset (ℕ × ℕ × Bool)} :
    S ∈ partialTilings c v ↔
      S ⊆ placements 3 ∧
      (∀ p ∈ S, p.2.1 < c) ∧
      ∀ (r : Fin 9) (j : ℕ),
        (S.filter (fun p => (r.1, j) ∈ cells p)).card =
          if j < c + (v.get r).1 then 1 else 0 := by
  classical
  simp [partialTilings]

lemma partialTilings_zero (v : Vec3 9) :
    (partialTilings 0 v).card = if v = Vec3.zero 9 then 1 else 0 := by
  by_cases hv : v = Vec3.zero 9
  · subst hv
    have hset : partialTilings 0 (Vec3.zero 9) = {∅} := by
      ext S
      rw [mem_partialTilings_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hlt, _⟩
        exact Finset.eq_empty_iff_forall_notMem.mpr (fun p hp => by have := hlt p hp; omega)
      · rintro rfl
        refine ⟨Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _), fun r j => ?_⟩
        rw [Vec3.get_zero]
        simp
    rw [hset, Finset.card_singleton, if_pos rfl]
  · rw [if_neg hv, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro S hS
    rw [mem_partialTilings_iff] at hS
    have hSe : S = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr (fun p hp => by have := hS.2.1 p hp; omega)
    subst hSe
    apply hv
    apply Vec3.ext
    intro r
    rw [Vec3.get_zero]
    have h0 := hS.2.2 r 0
    simp only [Finset.filter_empty, Finset.card_empty, zero_add] at h0
    by_contra hne
    have hpos : 0 < (v.get r).1 := by
      rcases hv_r : v.get r with ⟨val, hval⟩
      rw [hv_r] at hne
      interval_cases val
      · exact absurd rfl hne
      · omega
      · omega
    rw [if_pos hpos] at h0
    omega

lemma partialTilings_nine_zero : partialTilings 9 (Vec3.zero 9) = tilings 3 := by
  ext S
  rw [mem_partialTilings_iff, mem_tilings_iff]
  constructor
  · rintro ⟨hsub, _, hcov⟩
    refine ⟨hsub, fun c hc => ?_⟩
    rcases c with ⟨r, j⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hc
    have h := hcov ⟨r, hc.1⟩ j
    rw [Vec3.get_zero] at h
    simpa [hc.2] using h
  · rintro ⟨hsub, hcov⟩
    refine ⟨hsub, fun p hp => ?_, fun r j => ?_⟩
    · have hp' := mem_placements_iff.mp (hsub hp)
      rcases hp' with ⟨_, _, hj⟩ | ⟨_, _, hj⟩ <;> omega
    · rw [Vec3.get_zero]
      by_cases hj : j < 9
      · have h := hcov (r.1, j) (Finset.mem_product.mpr ⟨Finset.mem_range.mpr r.2, Finset.mem_range.mpr hj⟩)
        simpa [hj] using h
      · have hemp : S.filter (fun p => (r.1, j) ∈ cells p) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro p hp hmem
          have hgrid := cells_subset_grid (hsub hp) hmem
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hgrid
          omega
        rw [hemp, Finset.card_empty, if_neg (by omega)]

lemma colSlice_cover_col {c : ℕ} {v w : Vec3 9} {T : Finset (ℕ × ℕ × Bool)}
    (hT : IsColSlice c 9 0 v w T) (r : Fin 9) (j : ℕ) :
    (T.filter (fun p => (r.1, j) ∈ cells p)).card =
      if j < c then 0
      else if j = c then (if v.get r = 0 then 1 else 0)
      else if j ≤ c + 2 then (if v.get r = 0 ∧ w.get r = 2 then 1 else 0)
      else 0 := by
  have hr_spec := hT.2 r
  have hcol_T : ∀ p ∈ T, p.2.1 = c := fun p hp => (hT.1 p hp).1
  by_cases hjlt : j < c
  · rw [if_pos hjlt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp hmem
    have hpc := hcol_T p hp
    rcases p with ⟨pr, pj, b⟩
    dsimp only at hpc; subst hpc
    cases b
    · rw [mem_cells_false] at hmem
      rcases hmem with h | h | h <;> (have := (Prod.mk.inj h).2; omega)
    · rw [mem_cells_true] at hmem
      rcases hmem with h | h | h <;> (have := (Prod.mk.inj h).2; omega)
  · rw [if_neg hjlt]
    by_cases hjeq : j = c
    · rw [if_pos hjeq, hjeq]
      cases hv : v.get r with
      | mk val hval =>
        match val, hval with
        | 0, _ => simp only [hv, zero_add] at hr_spec ⊢; exact hr_spec.1
        | 1, _ =>
          simp only [hv, zero_add] at hr_spec ⊢
          have hne : (⟨1, by decide⟩ : Fin 3) ≠ 0 := by decide
          rw [if_neg hne]; exact hr_spec.1
        | 2, _ =>
          simp only [hv, zero_add] at hr_spec ⊢
          have hne : (⟨2, by decide⟩ : Fin 3) ≠ 0 := by decide
          rw [if_neg hne]; exact hr_spec.1
    · rw [if_neg hjeq]
      by_cases hj2 : j ≤ c + 2
      · rw [if_pos hj2]
        have honly : ∀ p ∈ T, (r.1, j) ∈ cells p ↔ p = (r.1, c, true) := by
          intro p hp
          have hpc := hcol_T p hp
          rcases p with ⟨pr, pj, b⟩
          dsimp only at hpc; subst pj
          constructor
          · intro hmem
            cases b
            · rw [mem_cells_false] at hmem
              rcases hmem with h | h | h <;> (have := (Prod.mk.inj h).2; omega)
            · rw [mem_cells_true] at hmem
              rcases hmem with h | h | h
              · have := (Prod.mk.inj h).2; omega
              · exact Prod.ext (Prod.mk.inj h).1.symm rfl
              · exact Prod.ext (Prod.mk.inj h).1.symm rfl
          · intro h
            rcases Prod.mk.inj h with ⟨hpr, h2⟩
            rcases Prod.mk.inj h2 with ⟨_, hb⟩
            subst hpr; subst hb
            rw [mem_cells_true]
            have : j = c + 1 ∨ j = c + 2 := by omega
            rcases this with h | h
            · right; left; exact Prod.ext rfl h
            · right; right; exact Prod.ext rfl h
        have hflt : T.filter (fun p => (r.1, j) ∈ cells p) =
            if (r.1, c, true) ∈ T then {(r.1, c, true)} else ∅ := by
          split_ifs with htr
          · ext p; simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun ⟨hp, hm⟩ => (honly p hp).mp hm, fun h => h ▸ ⟨htr, (honly _ htr).mpr rfl⟩⟩
          · ext p; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hp hm; exact htr ((honly p hp).mp hm ▸ hp)
        rw [hflt]
        have hiff_tr : (r.1, c, true) ∈ T ↔ v.get r = 0 ∧ w.get r = 2 := by
          cases hv : v.get r with
          | mk val hval =>
            match val, hval with
            | 0, _ =>
              simp only [hv, zero_add] at hr_spec ⊢
              rcases hr_spec.2 with ⟨hw2, htr⟩ | ⟨hw0, hntr⟩
              · simp [hw2, htr]
              · have hne : w.get r ≠ 2 := by rw [hw0]; decide
                simp [hne, hntr]
            | 1, _ =>
              simp only [hv, zero_add] at hr_spec ⊢
              have hne : (⟨1, by decide⟩ : Fin 3) ≠ 0 := by decide
              simp only [hne, false_and, iff_false]
              intro htr
              have hpos : 0 < (T.filter (fun p => (r.1, c) ∈ cells p)).card :=
                Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨htr, anchor_mem_cells _⟩⟩
              omega
            | 2, _ =>
              simp only [hv, zero_add] at hr_spec ⊢
              have hne : (⟨2, by decide⟩ : Fin 3) ≠ 0 := by decide
              simp only [hne, false_and, iff_false]
              intro htr
              have hpos : 0 < (T.filter (fun p => (r.1, c) ∈ cells p)).card :=
                Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨htr, anchor_mem_cells _⟩⟩
              omega
        split_ifs <;> simp_all
      · rw [if_neg hj2, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p hp hmem
        have hpc := hcol_T p hp
        rcases p with ⟨pr, pj, b⟩
        dsimp only at hpc; subst hpc
        cases b
        · rw [mem_cells_false] at hmem
          rcases hmem with h | h | h <;> (have := (Prod.mk.inj h).2; omega)
        · rw [mem_cells_true] at hmem
          rcases hmem with h | h | h <;> (have := (Prod.mk.inj h).2; omega)

lemma colSlice_sub_placements {c : ℕ} (hc : c < 9) {v w : Vec3 9} {T : Finset (ℕ × ℕ × Bool)}
    (hT : IsColSlice c 9 0 v w T) : T ⊆ placements 3 := by
  intro p hp
  rw [mem_placements_iff]
  have hpc := (hT.1 p hp).1
  rcases isColSlice_tile_bounds hT p hp with ⟨hb, _, hr, hc6⟩ | ⟨hb, _, hr⟩
  · left; exact ⟨hb, by omega, by omega⟩
  · right; exact ⟨hb, by omega, by omega⟩

lemma partialTilings_step (c : ℕ) (hc : c < 9) (w : Vec3 9) :
    (partialTilings (c + 1) w).card =
      ∑ v : Vec3 9, if isStep c v w then (partialTilings c v).card else 0 := by
  let dom : Finset (Σ _ : Vec3 9, Finset (ℕ × ℕ × Bool)) :=
    Finset.univ.sigma (fun v => if isStep c v w then partialTilings c v else ∅)
  have hdom_card : dom.card =
      ∑ v : Vec3 9, if isStep c v w then (partialTilings c v).card else 0 := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    split_ifs <;> simp
  rw [← hdom_card]
  symm
  let sliceOf : ∀ v : Vec3 9, isStep c v w = true → Finset (ℕ × ℕ × Bool) :=
    fun v hw => Classical.choose ((isStep_iff_exists_colSlice c 9 0 v w).1.mp hw)
  have hsliceOf : ∀ v (hw : isStep c v w = true), IsColSlice c 9 0 v w (sliceOf v hw) :=
    fun v hw => Classical.choose_spec ((isStep_iff_exists_colSlice c 9 0 v w).1.mp hw)
  refine Finset.card_bij
    (fun x hx => x.2 ∪ sliceOf x.1 (by
      rw [Finset.mem_sigma] at hx
      by_contra h
      have hf : isStep c x.1 w = false := Bool.eq_false_iff.mpr h
      rw [hf] at hx
      simp at hx))
    ?_ ?_ ?_
  · -- Maps into partialTilings (c + 1) w
    intro ⟨v, S⟩ hx
    have hw : isStep c v w = true := by
      rw [Finset.mem_sigma] at hx
      by_contra h
      have hf : isStep c v w = false := Bool.eq_false_iff.mpr h
      rw [hf] at hx; simp at hx
    have hS : S ∈ partialTilings c v := by
      rw [Finset.mem_sigma, if_pos hw] at hx; exact hx.2
    let T := sliceOf v hw
    have hT : IsColSlice c 9 0 v w T := hsliceOf v hw
    rw [mem_partialTilings_iff] at hS ⊢
    have hdisjST : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro p hpS hpT
      have h1 := hS.2.1 p hpS
      have h2 := (hT.1 p hpT).1
      omega
    refine ⟨Finset.union_subset hS.1 (colSlice_sub_placements hc hT), ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_union.mp hp with hpS | hpT
      · have := hS.2.1 p hpS; omega
      · have := (hT.1 p hpT).1; omega
    · intro r j
      rw [Finset.filter_union, Finset.card_union_of_disjoint
        (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisjST)]
      rw [hS.2.2 r j, colSlice_cover_col hT r j]
      have hr := hT.2 r
      cases hv : v.get r with
      | mk val hval =>
        match val, hval with
        | 0, _ =>
          simp only [hv] at hr ⊢
          rcases hr.2 with ⟨hw2, _⟩ | ⟨hw0, _⟩
          · rw [hw2]
            change (if j < c + 0 then 1 else 0) +
              (if j < c then 0 else if j = c then if (0 : Fin 3) = 0 then 1 else 0
               else if j ≤ c + 2 then if (0 : Fin 3) = 0 ∧ (2 : Fin 3) = 2 then 1 else 0
               else 0) = if j < c + 1 + 2 then 1 else 0
            split_ifs <;> omega
          · rw [hw0]
            change (if j < c + 0 then 1 else 0) +
              (if j < c then 0 else if j = c then if (0 : Fin 3) = 0 then 1 else 0
               else if j ≤ c + 2 then if (0 : Fin 3) = 0 ∧ (0 : Fin 3) = 2 then 1 else 0
               else 0) = if j < c + 1 + 0 then 1 else 0
            split_ifs <;> omega
        | 1, _ =>
          simp only [hv] at hr ⊢
          rw [hr.2]
          change (if j < c + 1 then 1 else 0) +
            (if j < c then 0 else if j = c then if (1 : Fin 3) = 0 then 1 else 0
             else if j ≤ c + 2 then if (1 : Fin 3) = 0 ∧ (0 : Fin 3) = 2 then 1 else 0
             else 0) = if j < c + 1 + 0 then 1 else 0
          split_ifs <;> omega
        | 2, _ =>
          simp only [hv] at hr ⊢
          rw [hr.2]
          change (if j < c + 2 then 1 else 0) +
            (if j < c then 0 else if j = c then if (2 : Fin 3) = 0 then 1 else 0
             else if j ≤ c + 2 then if (2 : Fin 3) = 0 ∧ (1 : Fin 3) = 2 then 1 else 0
             else 0) = if j < c + 1 + 1 then 1 else 0
          split_ifs <;> omega
  · -- Injective
    intro ⟨v1, S1⟩ hx1 ⟨v2, S2⟩ hx2 heq
    have hw1 : isStep c v1 w = true := by
      rw [Finset.mem_sigma] at hx1; by_contra h
      rw [Bool.eq_false_iff.mpr h] at hx1; simp at hx1
    have hw2 : isStep c v2 w = true := by
      rw [Finset.mem_sigma] at hx2; by_contra h
      rw [Bool.eq_false_iff.mpr h] at hx2; simp at hx2
    have hS1 : S1 ∈ partialTilings c v1 := by rw [Finset.mem_sigma, if_pos hw1] at hx1; exact hx1.2
    have hS2 : S2 ∈ partialTilings c v2 := by rw [Finset.mem_sigma, if_pos hw2] at hx2; exact hx2.2
    have hS_eq : S1 = S2 := by
      ext p
      have h1 : p ∈ S1 ↔ p ∈ (S1 ∪ sliceOf v1 hw1) ∧ p.2.1 < c := by
        constructor
        · intro hp; exact ⟨Finset.mem_union_left _ hp, (mem_partialTilings_iff.mp hS1).2.1 p hp⟩
        · rintro ⟨hp, hlt⟩
          rcases Finset.mem_union.mp hp with hpS | hpT
          · exact hpS
          · exfalso; have := ((hsliceOf v1 hw1).1 p hpT).1; omega
      have h2 : p ∈ S2 ↔ p ∈ (S2 ∪ sliceOf v2 hw2) ∧ p.2.1 < c := by
        constructor
        · intro hp; exact ⟨Finset.mem_union_left _ hp, (mem_partialTilings_iff.mp hS2).2.1 p hp⟩
        · rintro ⟨hp, hlt⟩
          rcases Finset.mem_union.mp hp with hpS | hpT
          · exact hpS
          · exfalso; have := ((hsliceOf v2 hw2).1 p hpT).1; omega
      rw [h1, h2, heq]
    subst hS_eq
    have hv_eq : v1 = v2 := by
      apply Vec3.ext; intro r
      have heq_c := ((mem_partialTilings_iff.mp hS1).2.2 r c).symm.trans
        ((mem_partialTilings_iff.mp hS2).2.2 r c)
      have heq_c1 := ((mem_partialTilings_iff.mp hS1).2.2 r (c + 1)).symm.trans
        ((mem_partialTilings_iff.mp hS2).2.2 r (c + 1))
      rcases hv1 : v1.get r with ⟨a1, ha1⟩
      rcases hv2 : v2.get r with ⟨a2, ha2⟩
      rw [hv1, hv2] at heq_c heq_c1
      interval_cases a1 <;> interval_cases a2 <;> simp_all
    subst hv_eq; rfl
  · -- Surjective
    intro S' hS'
    let S := S'.filter (fun p => p.2.1 < c)
    let T := S'.filter (fun p => p.2.1 = c)
    have hS'_mem := mem_partialTilings_iff.mp hS'
    have hST_union : S ∪ T = S' := by
      ext p
      simp only [S, T, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      · intro hp
        have hlt := hS'_mem.2.1 p hp
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h | h
        · left; exact ⟨hp, h⟩
        · right; exact ⟨hp, h⟩
    have hST_disj : Disjoint S T := by
      rw [Finset.disjoint_left]; intro p h1 h2
      rw [Finset.mem_filter] at h1 h2; omega
    let v : Vec3 9 := Vec3.ofFn (fun r : Fin 9 =>
      if 1 ≤ c ∧ (r.1, c - 1, true) ∈ S then 2
      else if 2 ≤ c ∧ (r.1, c - 2, true) ∈ S then 1
      else 0)
    have hS_no_both : ∀ r : Fin 9, ¬ (1 ≤ c ∧ (r.1, c - 1, true) ∈ S ∧ 2 ≤ c ∧ (r.1, c - 2, true) ∈ S) := by
      rintro r ⟨hc1, hm1, hc2, hm2⟩
      have hm1' : (r.1, c - 1, true) ∈ S' := (Finset.mem_filter.mp hm1).1
      have hm2' : (r.1, c - 2, true) ∈ S' := (Finset.mem_filter.mp hm2).1
      have hne : (r.1, c - 1, true) ≠ (r.1, c - 2, true) := by
        intro h; have := (Prod.mk.inj (Prod.mk.inj h).2).1; omega
      have hcov := hS'_mem.2.2 r (c - 1)
      have hsub : ({(r.1, c - 1, true), (r.1, c - 2, true)} : Finset _) ⊆
          S'.filter (fun p => (r.1, c - 1) ∈ cells p) := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rw [Finset.mem_filter]
        rcases hp with rfl | rfl
        · exact ⟨hm1', anchor_mem_cells _⟩
        · exact ⟨hm2', by rw [mem_cells_true]; right; left; exact Prod.ext rfl (by omega)⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair hne, hcov] at hle
      split_ifs at hle <;> omega
    have hS_ge_c : ∀ (r : Fin 9) (j : ℕ), c ≤ j →
        (S.filter (fun p => (r.1, j) ∈ cells p)).card =
          if j < c + (v.get r).1 then 1 else 0 := by
      intro r j hjc
      have hv_def : v.get r =
          if 1 ≤ c ∧ (r.1, c - 1, true) ∈ S then 2
          else if 2 ≤ c ∧ (r.1, c - 2, true) ∈ S then 1
          else 0 := Vec3.get_ofFn _ r
      have hchar : ∀ p ∈ S, (r.1, j) ∈ cells p →
          (j = c ∧ ((1 ≤ c ∧ p = (r.1, c - 1, true)) ∨ (2 ≤ c ∧ p = (r.1, c - 2, true)))) ∨
          (j = c + 1 ∧ 1 ≤ c ∧ p = (r.1, c - 1, true)) := by
        intro p hp hmem
        have hplt : p.2.1 < c := (Finset.mem_filter.mp hp).2
        rcases p with ⟨pr, pj, b⟩
        dsimp only at hplt
        cases b
        · rw [mem_cells_false] at hmem
          rcases hmem with h | h | h <;> (have := (Prod.mk.inj h).2; omega)
        · rw [mem_cells_true] at hmem
          rcases hmem with h | h | h
          · have := (Prod.mk.inj h).2; omega
          · rcases Prod.mk.inj h with ⟨h1, h2⟩
            left; exact ⟨by omega, Or.inl ⟨by omega, Prod.ext h1.symm (Prod.ext (by dsimp only; omega) rfl)⟩⟩
          · rcases Prod.mk.inj h with ⟨h1, h2⟩
            by_cases hpc1 : pj + 1 = c
            · right; exact ⟨by omega, by omega, Prod.ext h1.symm (Prod.ext (by dsimp only; omega) rfl)⟩
            · left; exact ⟨by omega, Or.inr ⟨by omega, Prod.ext h1.symm (Prod.ext (by dsimp only; omega) rfl)⟩⟩
      rw [hv_def]
      by_cases h1 : 1 ≤ c ∧ (r.1, c - 1, true) ∈ S
      · rw [if_pos h1]
        have hno2 : ¬ (2 ≤ c ∧ (r.1, c - 2, true) ∈ S) := fun h => hS_no_both r ⟨h1.1, h1.2, h.1, h.2⟩
        by_cases hj2 : j < c + 2
        · have hflt : S.filter (fun p => (r.1, j) ∈ cells p) = {(r.1, c - 1, true)} := by
            ext p; simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨hp, hmem⟩
              rcases hchar p hp hmem with ⟨_, ⟨_, rfl⟩ | ⟨hc2, rfl⟩⟩ | ⟨_, _, rfl⟩
              · rfl
              · exact absurd ⟨hc2, hp⟩ hno2
              · rfl
            · rintro rfl
              refine ⟨h1.2, ?_⟩
              rw [mem_cells_true]
              have : j = c ∨ j = c + 1 := by omega
              rcases this with h | h
              · right; left; exact Prod.ext rfl (by omega)
              · right; right; exact Prod.ext rfl (by omega)
          rw [hflt, Finset.card_singleton]
          have hlt2 : j < c + (2 : Fin 3).1 := hj2
          rw [if_pos hlt2]
        · have hflt : S.filter (fun p => (r.1, j) ∈ cells p) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro p hp hmem
            rcases hchar p hp hmem with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
          rw [hflt, Finset.card_empty]
          have hge2 : ¬ (j < c + (2 : Fin 3).1) := hj2
          rw [if_neg hge2]
      · rw [if_neg h1]
        by_cases h2 : 2 ≤ c ∧ (r.1, c - 2, true) ∈ S
        · rw [if_pos h2]
          by_cases hj1 : j = c
          · have hflt : S.filter (fun p => (r.1, j) ∈ cells p) = {(r.1, c - 2, true)} := by
              ext p; simp only [Finset.mem_filter, Finset.mem_singleton]
              constructor
              · rintro ⟨hp, hmem⟩
                rcases hchar p hp hmem with ⟨_, ⟨hc1, rfl⟩ | ⟨_, rfl⟩⟩ | ⟨_, hc1, rfl⟩
                · exact absurd ⟨hc1, hp⟩ h1
                · rfl
                · exact absurd ⟨hc1, hp⟩ h1
              · rintro rfl
                refine ⟨h2.2, ?_⟩
                rw [mem_cells_true]; right; right; exact Prod.ext rfl (by omega)
            rw [hflt, Finset.card_singleton]
            have hlt1 : j < c + (1 : Fin 3).1 := by change j < c + 1; omega
            rw [if_pos hlt1]
          · have hflt : S.filter (fun p => (r.1, j) ∈ cells p) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro p hp hmem
              rcases hchar p hp hmem with ⟨h, _⟩ | ⟨_, hc1, rfl⟩
              · omega
              · exact h1 ⟨hc1, hp⟩
            rw [hflt, Finset.card_empty]
            have hge1 : ¬ (j < c + (1 : Fin 3).1) := by change ¬ (j < c + 1); omega
            rw [if_neg hge1]
        · rw [if_neg h2]
          have hflt : S.filter (fun p => (r.1, j) ∈ cells p) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro p hp hmem
            rcases hchar p hp hmem with ⟨_, ⟨hc1, rfl⟩ | ⟨hc2, rfl⟩⟩ | ⟨_, hc1, rfl⟩
            · exact h1 ⟨hc1, hp⟩
            · exact h2 ⟨hc2, hp⟩
            · exact h1 ⟨hc1, hp⟩
          rw [hflt, Finset.card_empty]
          have hge0 : ¬ (j < c + (0 : Fin 3).1) := by change ¬ (j < c + 0); omega
          rw [if_neg hge0]
    have hT_lt_c : ∀ (r : Fin 9) (j : ℕ), j < c →
        (T.filter (fun p => (r.1, j) ∈ cells p)).card = 0 := by
      intro r j hjlt
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp hmem
      have hpc : p.2.1 = c := (Finset.mem_filter.mp hp).2
      rcases p with ⟨pr, pj, b⟩
      dsimp only at hpc; subst hpc
      cases b
      · rw [mem_cells_false] at hmem
        rcases hmem with h | h | h <;> (have := (Prod.mk.inj h).2; omega)
      · rw [mem_cells_true] at hmem
        rcases hmem with h | h | h <;> (have := (Prod.mk.inj h).2; omega)
    have hS_in : S ∈ partialTilings c v := by
      rw [mem_partialTilings_iff]
      refine ⟨(Finset.filter_subset _ _).trans hS'_mem.1,
        fun p hp => (Finset.mem_filter.mp hp).2, fun r j => ?_⟩
      by_cases hjlt : j < c
      · have htot := hS'_mem.2.2 r j
        rw [← hST_union, Finset.filter_union,
          Finset.card_union_of_disjoint
            (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hST_disj),
          hT_lt_c r j hjlt, add_zero] at htot
        rw [htot, if_pos (by omega), if_pos (by omega)]
      · exact hS_ge_c r j (by omega)
    have hT_slice : IsColSlice c 9 0 v w T := by
      refine ⟨?_, ?_⟩
      · intro p hp
        have hpS' : p ∈ S' := (Finset.mem_filter.mp hp).1
        have hpc : p.2.1 = c := (Finset.mem_filter.mp hp).2
        have hp_pl := mem_placements_iff.mp (hS'_mem.1 hpS')
        refine ⟨hpc, fun hb => ?_, fun cell hcell => ?_⟩
        · rcases hp_pl with ⟨_, _, hj⟩ | ⟨hf, _, _⟩
          · omega
          · rw [hb] at hf; exact Bool.noConfusion hf
        · have hsub := cells_subset_grid (hS'_mem.1 hpS') hcell
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hsub
          exact ⟨Nat.zero_le _, by omega⟩
      · intro r
        have hsplit : ∀ j : ℕ,
            (S.filter (fun p => (r.1, j) ∈ cells p)).card +
            (T.filter (fun p => (r.1, j) ∈ cells p)).card =
            if j < c + 1 + (w.get r).1 then 1 else 0 := by
          intro j
          have h := hS'_mem.2.2 r j
          rw [← hST_union, Finset.filter_union,
            Finset.card_union_of_disjoint
              (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hST_disj)] at h
          exact h
        have hcov_c := hsplit c
        have hcov_c1 := hsplit (c + 1)
        have hcov_c2 := hsplit (c + 2)
        rw [(mem_partialTilings_iff.mp hS_in).2.2 r c] at hcov_c
        rw [(mem_partialTilings_iff.mp hS_in).2.2 r (c + 1)] at hcov_c1
        rw [(mem_partialTilings_iff.mp hS_in).2.2 r (c + 2)] at hcov_c2
        have hT_gt_c : (r.1, c, true) ∉ T → ∀ j : ℕ, c < j →
            (T.filter (fun p => (r.1, j) ∈ cells p)).card = 0 := by
          intro hntr j hjgt
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro p hp hmem
          have hpc : p.2.1 = c := (Finset.mem_filter.mp hp).2
          rcases p with ⟨pr, pj, b⟩
          dsimp only at hpc; subst hpc
          cases b
          · rw [mem_cells_false] at hmem
            rcases hmem with h | h | h <;> (have := (Prod.mk.inj h).2; omega)
          · rw [mem_cells_true] at hmem
            rcases hmem with h | h | h
            · have := (Prod.mk.inj h).2; omega
            · have h1 := (Prod.mk.inj h).1; exact hntr (h1 ▸ hp)
            · have h1 := (Prod.mk.inj h).1; exact hntr (h1 ▸ hp)
        have hT_tr_pos : (r.1, c, true) ∈ T →
            0 < (T.filter (fun p => (r.1, c) ∈ cells p)).card ∧
            0 < (T.filter (fun p => (r.1, c + 1) ∈ cells p)).card ∧
            0 < (T.filter (fun p => (r.1, c + 2) ∈ cells p)).card := by
          intro htr
          refine ⟨Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨htr, anchor_mem_cells _⟩⟩,
            Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨htr, mem_cells_true.mpr (Or.inr (Or.inl rfl))⟩⟩,
            Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨htr, mem_cells_true.mpr (Or.inr (Or.inr rfl))⟩⟩⟩
        rcases hv : v.get r with ⟨vv, hvv⟩
        rcases hw : w.get r with ⟨wv, hwv⟩
        rw [hv, hw] at hcov_c hcov_c1 hcov_c2
        dsimp only at hcov_c hcov_c1 hcov_c2
        simp only [zero_add]
        interval_cases vv
        · -- v.get r = 0
          have hT_c1 : (T.filter (fun p => (r.1, c) ∈ cells p)).card = 1 := by
            split_ifs at hcov_c <;> omega
          refine ⟨hT_c1, ?_⟩
          by_cases htr : (r.1, c, true) ∈ T
          · left
            have hpos := hT_tr_pos htr
            have hw2 : wv = 2 := by
              have h2 := hpos.2.2
              split_ifs at hcov_c2 <;> omega
            exact ⟨Fin.ext hw2, htr⟩
          · right
            have h01 := hT_gt_c htr (c + 1) (by omega)
            rw [h01] at hcov_c1
            have hw0 : wv = 0 := by
              split_ifs at hcov_c1 <;> omega
            exact ⟨Fin.ext hw0, htr⟩
        · -- v.get r = 1
          have hT_c0 : (T.filter (fun p => (r.1, c) ∈ cells p)).card = 0 := by
            split_ifs at hcov_c <;> omega
          have hntr : (r.1, c, true) ∉ T := fun htr => by have := (hT_tr_pos htr).1; omega
          have h01 := hT_gt_c hntr (c + 1) (by omega)
          rw [h01] at hcov_c1
          have hw0 : wv = 0 := by
            split_ifs at hcov_c1 <;> omega
          exact ⟨hT_c0, Fin.ext hw0⟩
        · -- v.get r = 2
          have hT_c0 : (T.filter (fun p => (r.1, c) ∈ cells p)).card = 0 := by
            split_ifs at hcov_c <;> omega
          have hntr : (r.1, c, true) ∉ T := fun htr => by have := (hT_tr_pos htr).1; omega
          have h01 := hT_gt_c hntr (c + 1) (by omega)
          have h02 := hT_gt_c hntr (c + 2) (by omega)
          rw [h01] at hcov_c1
          rw [h02] at hcov_c2
          have hw1 : wv = 1 := by
            split_ifs at hcov_c1 hcov_c2 <;> omega
          exact ⟨hT_c0, Fin.ext hw1⟩
    have hw_mem : isStep c v w = true := (isStep_iff_exists_colSlice c 9 0 v w).1.mpr ⟨T, hT_slice⟩
    have hT_eq : sliceOf v hw_mem = T :=
      (isStep_iff_exists_colSlice c 9 0 v w).2 _ _ (hsliceOf v hw_mem) hT_slice
    refine ⟨⟨v, S⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma, if_pos hw_mem]; exact ⟨Finset.mem_univ _, hS_in⟩
    · dsimp only
      rw [hT_eq, hST_union]

lemma runDP_eq_partialTilings : ∀ c ≤ 9, ∀ v : Vec3 9,
    (runDP c).get v = (partialTilings c v).card
  | 0, _, v => by
    rw [runDP_zero_get, partialTilings_zero]
  | c + 1, hc, w => by
    dsimp [runDP]
    rw [get_transTrie, partialTilings_step c (by omega) w]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [runDP_eq_partialTilings c (by omega) v]

lemma a_three_eq : a 3 = 37160 := by
  rw [a_eq_card_tilings, ← partialTilings_nine_zero, ← runDP_eq_partialTilings 9 le_rfl (Vec3.zero 9)]
  exact runDP_9_val

-- ============================================================================
-- PART 4: 2D supermultiplicativity and bulk limit
-- ============================================================================

def shiftTile (dx dy : ℕ) (p : ℕ × ℕ × Bool) : ℕ × ℕ × Bool :=
  (p.1 + dx, p.2.1 + dy, p.2.2)

lemma mem_cells_shiftTile {dx dy : ℕ} {p : ℕ × ℕ × Bool} {c : ℕ × ℕ} :
    c ∈ cells (shiftTile dx dy p) ↔ ∃ c0 ∈ cells p, c = (c0.1 + dx, c0.2 + dy) := by
  rcases p with ⟨i, j, b⟩
  cases b
  · simp only [shiftTile, mem_cells_false]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨(i, j), Or.inl rfl, rfl⟩
      · exact ⟨(i + 1, j), Or.inr (Or.inl rfl), Prod.ext (by omega) rfl⟩
      · exact ⟨(i + 2, j), Or.inr (Or.inr rfl), Prod.ext (by omega) rfl⟩
    · rintro ⟨_, (rfl | rfl | rfl), rfl⟩
      · left; rfl
      · right; left; exact Prod.ext (by omega) rfl
      · right; right; exact Prod.ext (by omega) rfl
  · simp only [shiftTile, mem_cells_true]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨(i, j), Or.inl rfl, rfl⟩
      · exact ⟨(i, j + 1), Or.inr (Or.inl rfl), Prod.ext rfl (by omega)⟩
      · exact ⟨(i, j + 2), Or.inr (Or.inr rfl), Prod.ext rfl (by omega)⟩
    · rintro ⟨_, (rfl | rfl | rfl), rfl⟩
      · left; rfl
      · right; left; exact Prod.ext rfl (by omega)
      · right; right; exact Prod.ext rfl (by omega)

lemma shiftTile_inj (dx dy : ℕ) : Function.Injective (shiftTile dx dy) := by
  intro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ h
  simp only [shiftTile, Prod.mk.injEq] at h
  exact Prod.ext (by omega) (Prod.ext (by dsimp only; omega) h.2.2)

noncomputable def blockEmbed (m q r : ℕ)
    (F : Fin q × Fin q → {S // S ∈ tilings m}) : Finset (ℕ × ℕ × Bool) :=
  let blocks := (Finset.univ : Finset (Fin q × Fin q)).biUnion (fun uv =>
    (F uv).1.image (shiftTile (3 * m * uv.1.1) (3 * m * uv.2.1)))
  let rightBorder := (Finset.range (3 * q * m) ×ˢ Finset.range r).image
    (fun it => (it.1, 3 * q * m + 3 * it.2, true))
  let bottomBorder := (Finset.range (3 * r) ×ˢ Finset.range (q * m + r)).image
    (fun st => (3 * q * m + st.1, 3 * st.2, true))
  blocks ∪ rightBorder ∪ bottomBorder

lemma blockEmbed_mem_tilings {m q r : ℕ} (hm : 0 < m)
    (F : Fin q × Fin q → {S // S ∈ tilings m}) :
    blockEmbed m q r F ∈ tilings (q * m + r) := by
  rw [mem_tilings_iff]
  have hblk_cells : ∀ uv : Fin q × Fin q, ∀ p ∈ (F uv).1,
      ∀ c ∈ cells (shiftTile (3 * m * uv.1.1) (3 * m * uv.2.1) p),
      3 * m * uv.1.1 ≤ c.1 ∧ c.1 < 3 * m * (uv.1.1 + 1) ∧
      3 * m * uv.2.1 ≤ c.2 ∧ c.2 < 3 * m * (uv.2.1 + 1) := by
    intro uv p hp c hc
    obtain ⟨c0, hc0, rfl⟩ := mem_cells_shiftTile.mp hc
    have hgrid := cells_subset_grid ((mem_tilings_iff.mp (F uv).2).1 hp) hc0
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hgrid
    dsimp only
    have h1 : 3 * m * (uv.1.1 + 1) = 3 * m * uv.1.1 + 3 * m := by ring
    have h2 : 3 * m * (uv.2.1 + 1) = 3 * m * uv.2.1 + 3 * m := by ring
    omega
  constructor
  · intro p hp
    simp only [blockEmbed, Finset.mem_union] at hp
    rcases hp with (hblk | hrb) | hbb
    · obtain ⟨uv, _, hpuv⟩ := Finset.mem_biUnion.mp hblk
      obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hpuv
      have hpl0 := mem_placements_iff.mp ((mem_tilings_iff.mp (F uv).2).1 hp0)
      rw [mem_placements_iff]
      have hqu1 : 3 * m * (uv.1.1 + 1) ≤ 3 * q * m := by
        have : uv.1.1 + 1 ≤ q := uv.1.2
        calc 3 * m * (uv.1.1 + 1) ≤ 3 * m * q := Nat.mul_le_mul_left _ this
          _ = 3 * q * m := by ring
      have hqu2 : 3 * m * (uv.2.1 + 1) ≤ 3 * q * m := by
        have : uv.2.1 + 1 ≤ q := uv.2.2
        calc 3 * m * (uv.2.1 + 1) ≤ 3 * m * q := Nat.mul_le_mul_left _ this
          _ = 3 * q * m := by ring
      have hstep1 : 3 * m * (uv.1.1 + 1) = 3 * m * uv.1.1 + 3 * m := by ring
      have hstep2 : 3 * m * (uv.2.1 + 1) = 3 * m * uv.2.1 + 3 * m := by ring
      have htot : 3 * (q * m + r) = 3 * q * m + 3 * r := by ring
      rcases hpl0 with ⟨hb, hi, hj⟩ | ⟨hb, hi, hj⟩
      · left; refine ⟨hb, by dsimp [shiftTile]; omega, by dsimp [shiftTile]; omega⟩
      · right; refine ⟨hb, by dsimp [shiftTile]; omega, by dsimp [shiftTile]; omega⟩
    · obtain ⟨⟨i, t⟩, hit, rfl⟩ := Finset.mem_image.mp hrb
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hit
      rw [mem_placements_iff]
      have htot : 3 * (q * m + r) = 3 * q * m + 3 * r := by ring
      left; dsimp only; exact ⟨rfl, by omega, by omega⟩
    · obtain ⟨⟨s, t⟩, hst, rfl⟩ := Finset.mem_image.mp hbb
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hst
      rw [mem_placements_iff]
      have htot : 3 * (q * m + r) = 3 * q * m + 3 * r := by ring
      left; dsimp only; exact ⟨rfl, by omega, by omega⟩
  · intro c hc
    rcases c with ⟨x, y⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hc
    have htot : 3 * (q * m + r) = 3 * q * m + 3 * r := by ring
    by_cases hx : x < 3 * q * m
    · by_cases hy : y < 3 * q * m
      · let u : Fin q := ⟨x / (3 * m), by
          have : 3 * m * (x / (3 * m)) ≤ x := Nat.mul_div_le x (3 * m)
          have hqm : 3 * q * m = 3 * m * q := by ring
          by_contra hge
          have hqle : q ≤ x / (3 * m) := by omega
          have : 3 * m * q ≤ 3 * m * (x / (3 * m)) := Nat.mul_le_mul_left _ hqle
          omega⟩
        let v : Fin q := ⟨y / (3 * m), by
          have : 3 * m * (y / (3 * m)) ≤ y := Nat.mul_div_le y (3 * m)
          have hqm : 3 * q * m = 3 * m * q := by ring
          by_contra hge
          have hqle : q ≤ y / (3 * m) := by omega
          have : 3 * m * q ≤ 3 * m * (y / (3 * m)) := Nat.mul_le_mul_left _ hqle
          omega⟩
        let c0 : ℕ × ℕ := (x % (3 * m), y % (3 * m))
        have hflt_eq : (blockEmbed m q r F).filter (fun p => (x, y) ∈ cells p) =
            ((F (u, v)).1.filter (fun p0 => c0 ∈ cells p0)).image
              (shiftTile (3 * m * u.1) (3 * m * v.1)) := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_image, blockEmbed, Finset.mem_union]
          constructor
          · rintro ⟨(hblk | hrb) | hbb, hxy⟩
            · obtain ⟨uv', _, hpuv'⟩ := Finset.mem_biUnion.mp hblk
              obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hpuv'
              have hbd := hblk_cells uv' p0 hp0 (x, y) hxy
              have huv_eq : uv' = (u, v) := by
                have hu_eq : uv'.1.1 = x / (3 * m) := by
                  have hdiv := Nat.div_add_mod x (3 * m)
                  have hmod := Nat.mod_lt x (by omega : 0 < 3 * m)
                  have h1 : 3 * m * (uv'.1.1 + 1) = 3 * m * uv'.1.1 + 3 * m := by ring
                  by_contra hne
                  rcases lt_or_gt_of_ne hne with hlt | hgt
                  · have : 3 * m * (uv'.1.1 + 1) ≤ 3 * m * (x / (3 * m)) := Nat.mul_le_mul_left _ hlt
                    omega
                  · have : 3 * m * (x / (3 * m) + 1) ≤ 3 * m * uv'.1.1 := Nat.mul_le_mul_left _ hgt
                    have h2 : 3 * m * (x / (3 * m) + 1) = 3 * m * (x / (3 * m)) + 3 * m := by ring
                    omega
                have hv_eq : uv'.2.1 = y / (3 * m) := by
                  have hdiv := Nat.div_add_mod y (3 * m)
                  have hmod := Nat.mod_lt y (by omega : 0 < 3 * m)
                  have h1 : 3 * m * (uv'.2.1 + 1) = 3 * m * uv'.2.1 + 3 * m := by ring
                  by_contra hne
                  rcases lt_or_gt_of_ne hne with hlt | hgt
                  · have : 3 * m * (uv'.2.1 + 1) ≤ 3 * m * (y / (3 * m)) := Nat.mul_le_mul_left _ hlt
                    omega
                  · have : 3 * m * (y / (3 * m) + 1) ≤ 3 * m * uv'.2.1 := Nat.mul_le_mul_left _ hgt
                    have h2 : 3 * m * (y / (3 * m) + 1) = 3 * m * (y / (3 * m)) + 3 * m := by ring
                    omega
                exact Prod.ext (Fin.ext hu_eq) (Fin.ext hv_eq)
              subst huv_eq
              obtain ⟨c1, hc1, hceq⟩ := mem_cells_shiftTile.mp hxy
              have hc1_eq : c1 = c0 := by
                have hx' : c1.1 + 3 * m * u.1 = x := (Prod.mk.inj hceq).1.symm
                have hy' : c1.2 + 3 * m * v.1 = y := (Prod.mk.inj hceq).2.symm
                have hdx := Nat.div_add_mod x (3 * m)
                have hdy := Nat.div_add_mod y (3 * m)
                exact Prod.ext (by dsimp [u, c0] at *; omega) (by dsimp [v, c0] at *; omega)
              exact ⟨p0, ⟨hp0, hc1_eq ▸ hc1⟩, rfl⟩
            · obtain ⟨⟨i, t⟩, _, rfl⟩ := hrb
              rw [mem_cells_true] at hxy
              rcases hxy with h | h | h <;> (have := (Prod.mk.inj h).2; dsimp only at *; omega)
            · obtain ⟨⟨s, t⟩, _, rfl⟩ := hbb
              rw [mem_cells_true] at hxy
              rcases hxy with h | h | h <;> (have := (Prod.mk.inj h).1; dsimp only at *; omega)
          · rintro ⟨p0, ⟨hp0, hc0⟩, rfl⟩
            refine ⟨Or.inl (Or.inl (Finset.mem_biUnion.mpr ⟨(u, v), Finset.mem_univ _,
              Finset.mem_image.mpr ⟨p0, hp0, rfl⟩⟩)), ?_⟩
            rw [mem_cells_shiftTile]
            refine ⟨c0, hc0, Prod.ext ?_ ?_⟩
            · dsimp [u, c0]; have := Nat.div_add_mod x (3 * m); omega
            · dsimp [v, c0]; have := Nat.div_add_mod y (3 * m); omega
        rw [hflt_eq, Finset.card_image_of_injective _ (shiftTile_inj _ _)]
        exact (mem_tilings_iff.mp (F (u, v)).2).2 c0
          (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt x (by omega)),
            Finset.mem_range.mpr (Nat.mod_lt y (by omega))⟩)
      · have hflt_eq : (blockEmbed m q r F).filter (fun p => (x, y) ∈ cells p) =
            {(x, 3 * q * m + 3 * ((y - 3 * q * m) / 3), true)} := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_singleton, blockEmbed, Finset.mem_union]
          constructor
          · rintro ⟨(hblk | hrb) | hbb, hxy⟩
            · obtain ⟨uv', _, hpuv'⟩ := Finset.mem_biUnion.mp hblk
              obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hpuv'
              have hbd := hblk_cells uv' p0 hp0 (x, y) hxy
              have hqu : 3 * m * (uv'.2.1 + 1) ≤ 3 * q * m := by
                have : uv'.2.1 + 1 ≤ q := uv'.2.2
                calc 3 * m * (uv'.2.1 + 1) ≤ 3 * m * q := Nat.mul_le_mul_left _ this
                  _ = 3 * q * m := by ring
              omega
            · obtain ⟨⟨i, t⟩, _, rfl⟩ := Finset.mem_image.mp hrb
              rw [mem_cells_true] at hxy
              rcases hxy with h | h | h <;>
              · rcases Prod.mk.inj h with ⟨h1, h2⟩
                dsimp only at h1 h2
                exact Prod.ext h1.symm (Prod.ext (by dsimp only; omega) rfl)
            · obtain ⟨⟨s, t⟩, _, rfl⟩ := Finset.mem_image.mp hbb
              rw [mem_cells_true] at hxy
              rcases hxy with h | h | h <;> (have := (Prod.mk.inj h).1; dsimp only at *; omega)
          · rintro rfl
            refine ⟨Or.inl (Or.inr (Finset.mem_image.mpr ⟨(x, (y - 3 * q * m) / 3),
              Finset.mem_product.mpr ⟨Finset.mem_range.mpr hx, Finset.mem_range.mpr (by omega)⟩, rfl⟩)), ?_⟩
            rw [mem_cells_true]
            have hmod : (y - 3 * q * m) % 3 = 0 ∨ (y - 3 * q * m) % 3 = 1 ∨ (y - 3 * q * m) % 3 = 2 := by omega
            rcases hmod with h | h | h
            · left; exact Prod.ext rfl (by omega)
            · right; left; exact Prod.ext rfl (by omega)
            · right; right; exact Prod.ext rfl (by omega)
        rw [hflt_eq, Finset.card_singleton]
    · have hflt_eq : (blockEmbed m q r F).filter (fun p => (x, y) ∈ cells p) =
          {(x, 3 * (y / 3), true)} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_singleton, blockEmbed, Finset.mem_union]
        constructor
        · rintro ⟨(hblk | hrb) | hbb, hxy⟩
          · obtain ⟨uv', _, hpuv'⟩ := Finset.mem_biUnion.mp hblk
            obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hpuv'
            have hbd := hblk_cells uv' p0 hp0 (x, y) hxy
            have hqu : 3 * m * (uv'.1.1 + 1) ≤ 3 * q * m := by
              have : uv'.1.1 + 1 ≤ q := uv'.1.2
              calc 3 * m * (uv'.1.1 + 1) ≤ 3 * m * q := Nat.mul_le_mul_left _ this
                _ = 3 * q * m := by ring
            omega
          · obtain ⟨⟨i, t⟩, hit, rfl⟩ := Finset.mem_image.mp hrb
            rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hit
            rw [mem_cells_true] at hxy
            rcases hxy with h | h | h <;> (have := (Prod.mk.inj h).1; dsimp only at *; omega)
          · obtain ⟨⟨s, t⟩, _, rfl⟩ := Finset.mem_image.mp hbb
            rw [mem_cells_true] at hxy
            rcases hxy with h | h | h <;>
            · rcases Prod.mk.inj h with ⟨h1, h2⟩
              dsimp only at h1 h2
              exact Prod.ext h1.symm (Prod.ext (by dsimp only; omega) rfl)
        · rintro rfl
          refine ⟨Or.inr (Finset.mem_image.mpr ⟨(x - 3 * q * m, y / 3),
            Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
            Prod.ext (by omega) rfl⟩), ?_⟩
          rw [mem_cells_true]
          have hmod : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
          rcases hmod with h | h | h
          · left; exact Prod.ext rfl (by omega)
          · right; left; exact Prod.ext rfl (by omega)
          · right; right; exact Prod.ext rfl (by omega)
      rw [hflt_eq, Finset.card_singleton]

lemma blockEmbed_injective {m q r : ℕ} :
    Function.Injective (blockEmbed m q r) := by
  intro F1 F2 heq
  funext uv
  apply Subtype.ext
  ext p
  have hchar : ∀ F : Fin q × Fin q → {S // S ∈ tilings m},
      p ∈ (F uv).1 ↔
        (p ∈ placements m ∧ shiftTile (3 * m * uv.1.1) (3 * m * uv.2.1) p ∈ blockEmbed m q r F) := by
    intro F
    constructor
    · intro hp
      refine ⟨(mem_tilings_iff.mp (F uv).2).1 hp, ?_⟩
      simp only [blockEmbed, Finset.mem_union]
      left; left
      exact Finset.mem_biUnion.mpr ⟨uv, Finset.mem_univ _, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
    · rintro ⟨hp_pl, hmem⟩
      have hp_grid := cells_subset_grid hp_pl (anchor_mem_cells p)
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp_grid
      have hqu1 : 3 * m * uv.1.1 + p.1 < 3 * q * m := by
        have h1 : 3 * m * (uv.1.1 + 1) ≤ 3 * q * m := by
          have : uv.1.1 + 1 ≤ q := uv.1.2
          calc 3 * m * (uv.1.1 + 1) ≤ 3 * m * q := Nat.mul_le_mul_left _ this
            _ = 3 * q * m := by ring
        have h2 : 3 * m * (uv.1.1 + 1) = 3 * m * uv.1.1 + 3 * m := by ring
        omega
      have hqu2 : 3 * m * uv.2.1 + p.2.1 < 3 * q * m := by
        have h1 : 3 * m * (uv.2.1 + 1) ≤ 3 * q * m := by
          have : uv.2.1 + 1 ≤ q := uv.2.2
          calc 3 * m * (uv.2.1 + 1) ≤ 3 * m * q := Nat.mul_le_mul_left _ this
            _ = 3 * q * m := by ring
        have h2 : 3 * m * (uv.2.1 + 1) = 3 * m * uv.2.1 + 3 * m := by ring
        omega
      simp only [blockEmbed, Finset.mem_union] at hmem
      rcases hmem with (hblk | hrb) | hbb
      · obtain ⟨uv', _, hpuv'⟩ := Finset.mem_biUnion.mp hblk
        obtain ⟨p', hp', hsh⟩ := Finset.mem_image.mp hpuv'
        have hp'_grid := cells_subset_grid ((mem_tilings_iff.mp (F uv').2).1 hp') (anchor_mem_cells p')
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp'_grid
        dsimp [shiftTile] at hsh
        have h1 : p'.1 + 3 * m * uv'.1.1 = p.1 + 3 * m * uv.1.1 := congrArg Prod.fst hsh
        have h2 : p'.2.1 + 3 * m * uv'.2.1 = p.2.1 + 3 * m * uv.2.1 := congrArg (fun z => z.2.1) hsh
        have huv_eq : uv' = uv := by
          have hu_eq : uv'.1.1 = uv.1.1 := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : 3 * m * (uv'.1.1 + 1) ≤ 3 * m * uv.1.1 := Nat.mul_le_mul_left _ hlt
              have : 3 * m * (uv'.1.1 + 1) = 3 * m * uv'.1.1 + 3 * m := by ring
              omega
            · have : 3 * m * (uv.1.1 + 1) ≤ 3 * m * uv'.1.1 := Nat.mul_le_mul_left _ hgt
              have : 3 * m * (uv.1.1 + 1) = 3 * m * uv.1.1 + 3 * m := by ring
              omega
          have hv_eq : uv'.2.1 = uv.2.1 := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : 3 * m * (uv'.2.1 + 1) ≤ 3 * m * uv.2.1 := Nat.mul_le_mul_left _ hlt
              have : 3 * m * (uv'.2.1 + 1) = 3 * m * uv'.2.1 + 3 * m := by ring
              omega
            · have : 3 * m * (uv.2.1 + 1) ≤ 3 * m * uv'.2.1 := Nat.mul_le_mul_left _ hgt
              have : 3 * m * (uv.2.1 + 1) = 3 * m * uv.2.1 + 3 * m := by ring
              omega
          exact Prod.ext (Fin.ext hu_eq) (Fin.ext hv_eq)
        subst huv_eq
        have hp_eq : p' = p := shiftTile_inj _ _ hsh
        exact hp_eq ▸ hp'
      · obtain ⟨⟨i, t⟩, _, hsh⟩ := Finset.mem_image.mp hrb
        dsimp [shiftTile] at hsh
        have h2 := congrArg (fun z => z.2.1) hsh
        dsimp only at h2; omega
      · obtain ⟨⟨s, t⟩, _, hsh⟩ := Finset.mem_image.mp hbb
        dsimp [shiftTile] at hsh
        have h1 := congrArg Prod.fst hsh
        dsimp only at h1; omega
  rw [hchar F1, hchar F2, heq]

lemma a_supermul {m : ℕ} (hm : 0 < m) (q r : ℕ) :
    (a m) ^ (q ^ 2) ≤ a (q * m + r) := by
  rw [a_eq_card_tilings, a_eq_card_tilings]
  let f : (Fin q × Fin q → {S // S ∈ tilings m}) → {S // S ∈ tilings (q * m + r)} :=
    fun F => ⟨blockEmbed m q r F, blockEmbed_mem_tilings hm F⟩
  have hfinj : Function.Injective f := fun F1 F2 h =>
    blockEmbed_injective (congrArg Subtype.val h)
  have hle := Fintype.card_le_of_injective f hfinj
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at hle
  rwa [sq]

lemma bulk_bddAbove :
    BddAbove ((fun m : ℕ => Real.log (a m) / (m : ℝ) ^ 2) '' Set.Ioi 0) := by
  refine ⟨Real.log 8, ?_⟩
  rintro _ ⟨m, hm, rfl⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    positivity
  rw [div_le_iff₀ hm_pos]
  have ha_pos : (0 : ℝ) < (a m : ℝ) := by exact_mod_cast a_pos m
  have ha_le : (a m : ℝ) ≤ (8 : ℝ) ^ (m ^ 2) := by exact_mod_cast a_le_eight_pow m
  calc Real.log (a m) ≤ Real.log ((8 : ℝ) ^ (m ^ 2)) := Real.log_le_log ha_pos ha_le
    _ = ((m ^ 2 : ℕ) : ℝ) * Real.log 8 := Real.log_pow 8 (m ^ 2)
    _ = Real.log 8 * (m : ℝ) ^ 2 := by push_cast; ring

lemma log_37160_div_9_le_bulk :
    Real.log 37160 / 9 ≤ sSup ((fun m : ℕ => Real.log (a m) / (m : ℝ) ^ 2) '' Set.Ioi 0) := by
  have hmem : Real.log 37160 / 9 ∈ (fun m : ℕ => Real.log (a m) / (m : ℝ) ^ 2) '' Set.Ioi 0 := by
    refine ⟨3, by norm_num, ?_⟩
    dsimp only
    rw [a_three_eq]
    norm_num
  exact le_csSup bulk_bddAbove hmem

lemma tendsto_bulk :
    let bulk : ℝ := sSup ((fun m : ℕ => Real.log (a m) / (m : ℝ) ^ 2) '' Set.Ioi 0)
    Tendsto (fun n : ℕ => Real.log (a n) / (n : ℝ) ^ 2) atTop (𝓝 bulk) := by
  intro bulk
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hne : ((fun m : ℕ => Real.log (a m) / (m : ℝ) ^ 2) '' Set.Ioi 0).Nonempty :=
    ⟨_, ⟨1, by norm_num, rfl⟩⟩
  obtain ⟨_, ⟨m, hm_mem, rfl⟩, hL⟩ :=
    exists_lt_of_lt_csSup hne (show bulk - ε / 2 < bulk by linarith)
  have hm : 0 < m := hm_mem
  let L : ℝ := Real.log (a m) / (m : ℝ) ^ 2
  have hL_nonneg : 0 ≤ L := by
    dsimp [L]
    have ha1 : (1 : ℝ) ≤ (a m : ℝ) := by exact_mod_cast a_pos m
    exact div_nonneg (Real.log_nonneg ha1) (by positivity)
  obtain ⟨N0, hN0⟩ := exists_nat_gt (4 * (m : ℝ) * (L + 1) / ε)
  refine ⟨max m (max 1 N0), fun n hn => ?_⟩
  have hnm : m ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnN0 : N0 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hupper : Real.log (a n) / (n : ℝ) ^ 2 ≤ bulk :=
    le_csSup bulk_bddAbove ⟨n, show 0 < n by omega, rfl⟩
  let q : ℕ := n / m
  let r : ℕ := n % m
  have hqr : q * m + r = n := by
    dsimp [q, r]; rw [mul_comm]; exact Nat.div_add_mod n m
  have hr_lt : r < m := Nat.mod_lt n hm
  have hsup := a_supermul hm q r
  rw [hqr] at hsup
  have hsup_real : ((a m : ℝ) ^ (q ^ 2)) ≤ (a n : ℝ) := by exact_mod_cast hsup
  have ham_pos : (0 : ℝ) < (a m : ℝ) := by exact_mod_cast a_pos m
  have hlog_le : ((q ^ 2 : ℕ) : ℝ) * Real.log (a m) ≤ Real.log (a n) := by
    calc ((q ^ 2 : ℕ) : ℝ) * Real.log (a m)
        = Real.log ((a m : ℝ) ^ (q ^ 2)) := (Real.log_pow _ _).symm
      _ ≤ Real.log (a n) := Real.log_le_log (pow_pos ham_pos _) hsup_real
  have hdiv_le : ((q : ℝ) * (m : ℝ) / (n : ℝ)) ^ 2 * L ≤ Real.log (a n) / (n : ℝ) ^ 2 := by
    dsimp [L]
    have hmul : ((q : ℝ) * (m : ℝ) / (n : ℝ)) ^ 2 * (Real.log (a m) / (m : ℝ) ^ 2) =
        ((q ^ 2 : ℕ) : ℝ) * Real.log (a m) / (n : ℝ) ^ 2 := by
      have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      push_cast; field_simp
    rw [hmul]
    exact div_le_div_of_nonneg_right hlog_le (by positivity)
  have hratio : 1 - (m : ℝ) / (n : ℝ) ≤ (q : ℝ) * (m : ℝ) / (n : ℝ) := by
    have hqr_r : (q : ℝ) * (m : ℝ) + (r : ℝ) = (n : ℝ) := by exact_mod_cast hqr
    have hr_r : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hr_lt.le
    rw [le_div_iff₀ hn_pos]
    have h1 : (1 - (m : ℝ) / (n : ℝ)) * (n : ℝ) = (n : ℝ) - (m : ℝ) := by field_simp
    rw [h1]; linarith
  have hsq_ratio : 1 - 2 * (m : ℝ) / (n : ℝ) ≤ ((q : ℝ) * (m : ℝ) / (n : ℝ)) ^ 2 := by
    have hnn : 0 ≤ 1 - (m : ℝ) / (n : ℝ) := by
      have : (m : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hnm)
      linarith
    have hsq1 : (1 - (m : ℝ) / (n : ℝ)) ^ 2 ≤ ((q : ℝ) * (m : ℝ) / (n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hnn hratio 2
    have hdiff : (1 - (m : ℝ) / (n : ℝ)) ^ 2 - (1 - 2 * (m : ℝ) / (n : ℝ)) =
        ((m : ℝ) / (n : ℝ)) ^ 2 := by ring
    have hsq2 : 1 - 2 * (m : ℝ) / (n : ℝ) ≤ (1 - (m : ℝ) / (n : ℝ)) ^ 2 := by
      nlinarith [sq_nonneg ((m : ℝ) / (n : ℝ))]
    exact hsq2.trans hsq1
  have hlower : L - ε / 2 < Real.log (a n) / (n : ℝ) ^ 2 := by
    have hterm : 2 * (m : ℝ) / (n : ℝ) * L < ε / 2 := by
      have hn_gt : 4 * (m : ℝ) * (L + 1) / ε < (n : ℝ) :=
        lt_of_lt_of_le hN0 (by exact_mod_cast hnN0)
      have hmul_lt : 4 * (m : ℝ) * (L + 1) < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn_gt
      have hdiv_lt : 2 * (m : ℝ) * L < (ε / 2) * (n : ℝ) := by nlinarith
      calc 2 * (m : ℝ) / (n : ℝ) * L = (2 * (m : ℝ) * L) / (n : ℝ) := by ring
        _ < ((ε / 2) * (n : ℝ)) / (n : ℝ) := div_lt_div_of_pos_right hdiv_lt hn_pos
        _ = ε / 2 := by field_simp
    calc L - ε / 2 < (1 - 2 * (m : ℝ) / (n : ℝ)) * L := by linarith
      _ ≤ ((q : ℝ) * (m : ℝ) / (n : ℝ)) ^ 2 * L := mul_le_mul_of_nonneg_right hsq_ratio hL_nonneg
      _ ≤ Real.log (a n) / (n : ℝ) ^ 2 := hdiv_le
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

lemma gamma_eq_exp_bulk :
    let bulk : ℝ := sSup ((fun m : ℕ => Real.log (a m) / (m : ℝ) ^ 2) '' Set.Ioi 0)
    ∀ α β γ : ℝ, 0 < α → 0 < β → 0 < γ →
      ((fun n : ℕ => (a n : ℝ)) ~[atTop] (fun n => α * β ^ n * γ ^ (n ^ 2))) →
        γ = Real.exp bulk := by
  intro bulk α β γ hα hβ hγ heq
  have hdiv : Tendsto (fun n : ℕ => (a n : ℝ) / (α * β ^ n * γ ^ (n ^ 2))) atTop (𝓝 1) := by
    have hev : ∀ᶠ n : ℕ in atTop, α * β ^ n * γ ^ (n ^ 2) ≠ 0 :=
      Eventually.of_forall (fun n => by positivity)
    exact (Asymptotics.isEquivalent_iff_tendsto_one hev).mp heq
  have hlog_div : Tendsto (fun n : ℕ => Real.log ((a n : ℝ) / (α * β ^ n * γ ^ (n ^ 2)))) atTop (𝓝 0) := by
    have hcont : ContinuousAt Real.log 1 := Real.continuousAt_log one_ne_zero
    have hcomp := hcont.tendsto.comp hdiv
    rw [Real.log_one] at hcomp
    exact hcomp
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hinv2 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    have hfun : (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) =
        fun n : ℕ => ((1 : ℝ) / (n : ℝ)) * ((1 : ℝ) / (n : ℝ)) := by
      ext n; ring
    rw [hfun]; simpa using hinv.mul hinv
  have hlhs : Tendsto (fun n : ℕ =>
      Real.log ((a n : ℝ) / (α * β ^ n * γ ^ (n ^ 2))) * ((1 : ℝ) / (n : ℝ) ^ 2)) atTop (𝓝 0) := by
    simpa using hlog_div.mul hinv2
  have hlim_rhs : Tendsto (fun n : ℕ =>
      Real.log (a n) / (n : ℝ) ^ 2 -
        (Real.log α * ((1 : ℝ) / (n : ℝ) ^ 2) + Real.log β * ((1 : ℝ) / (n : ℝ)) + Real.log γ))
      atTop (𝓝 (bulk - Real.log γ)) := by
    have h1 := tendsto_bulk
    have h2 : Tendsto (fun n : ℕ => Real.log α * ((1 : ℝ) / (n : ℝ) ^ 2)) atTop (𝓝 0) := by
      simpa using hinv2.const_mul (Real.log α)
    have h3 : Tendsto (fun n : ℕ => Real.log β * ((1 : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
      simpa using hinv.const_mul (Real.log β)
    have h4 : Tendsto (fun n : ℕ =>
        Real.log α * ((1 : ℝ) / (n : ℝ) ^ 2) + Real.log β * ((1 : ℝ) / (n : ℝ)) + Real.log γ)
        atTop (𝓝 (Real.log γ)) := by
      simpa using (h2.add h3).add tendsto_const_nhds
    exact h1.sub h4
  have hev_eq : (fun n : ℕ =>
      Real.log ((a n : ℝ) / (α * β ^ n * γ ^ (n ^ 2))) * ((1 : ℝ) / (n : ℝ) ^ 2)) =ᶠ[atTop]
      (fun n : ℕ => Real.log (a n) / (n : ℝ) ^ 2 -
        (Real.log α * ((1 : ℝ) / (n : ℝ) ^ 2) + Real.log β * ((1 : ℝ) / (n : ℝ)) + Real.log γ)) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have ha_ne : (a n : ℝ) ≠ 0 := by exact_mod_cast (a_pos n).ne'
    have hden_ne : α * β ^ n * γ ^ (n ^ 2) ≠ 0 := by positivity
    rw [Real.log_div ha_ne hden_ne, Real.log_mul (by positivity) (by positivity),
      Real.log_mul hα.ne' (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    field_simp
  have hzero : bulk - Real.log γ = 0 :=
    tendsto_nhds_unique (hlim_rhs.congr' hev_eq.symm) hlhs
  have hlog_eq : Real.log γ = bulk := by linarith
  rw [← hlog_eq, Real.exp_log hγ]

theorem main_H1 : OMA.R_oeis_a139772_R1.H1 := by
  refine ⟨fun n => ⟨a_pos n, a_le_eight_pow n⟩, a_three_eq, log_37160_div_9_le_bulk,
    tendsto_bulk, gamma_eq_exp_bulk⟩

end TrimerBulk

theorem OMA.solution : OMA.R_oeis_a139772_R1.H1 := TrimerBulk.main_H1
