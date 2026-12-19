import OMAStatements.S_oeis_a139250

/-!
# Proof of OEIS A139250 (rectangular faces and hidden crosses in the toothpick sequence)

We establish:
1. Face monotonicity and uniqueness of faces containing a unit cell.
2. Rigid-motion equivariance (Iso) and four-fold symmetry of stage n for n >= 2.
3. Exact quadrant recursion via a unified inductive invariant QuadInv m.
4. Cross decomposition, pairwise disjointness, counts, cell tiling, and face verification.
-/

namespace OMA.A139250Proof

open Finset OMA.S_oeis_a139250

/-! ## Section 1: Membership lemmas, face monotonicity, and cell uniqueness -/

lemma mem_ends_iff (u : Stick) (p : Pt) :
    p ∈ ends u ↔
      (u.2 = true ∧ (p = (u.1.1 - 1, u.1.2) ∨ p = (u.1.1 + 1, u.1.2))) ∨
      (u.2 = false ∧ (p = (u.1.1, u.1.2 - 1) ∨ p = (u.1.1, u.1.2 + 1))) := by
  rcases u with ⟨⟨x, y⟩, _ | _⟩ <;> simp [ends]

lemma mem_occupied_iff (u : Stick) (p : Pt) :
    p ∈ occupied u ↔ p = u.1 ∨ p ∈ ends u := by
  simp [occupied]

lemma mem_walls_iff (s : Finset Stick) (w : Stick) :
    w ∈ walls s ↔
      ∃ u ∈ s,
        (u.2 = true ∧ w.2 = true ∧ (w.1 = (u.1.1 - 1, u.1.2) ∨ w.1 = u.1)) ∨
        (u.2 = false ∧ w.2 = false ∧ (w.1 = (u.1.1, u.1.2 - 1) ∨ w.1 = u.1)) := by
  simp only [walls, mem_biUnion]
  constructor
  · rintro ⟨⟨⟨x, y⟩, _ | _⟩, hu, hw⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, mem_insert, mem_singleton] at hw
      refine ⟨((x, y), false), hu, Or.inr ⟨rfl, ?_⟩⟩
      rcases hw with rfl | rfl <;> simp
    · simp only [↓reduceIte, mem_insert, mem_singleton] at hw
      refine ⟨((x, y), true), hu, Or.inl ⟨rfl, ?_⟩⟩
      rcases hw with rfl | rfl <;> simp
  · rintro ⟨⟨⟨x, y⟩, _ | _⟩, hu, h⟩
    · refine ⟨((x, y), false), hu, ?_⟩
      rcases h with ⟨h0, _⟩ | ⟨_, hw2, h1 | h1⟩
      · cases h0
      · rcases w with ⟨wp, wb⟩; simp only at hw2 h1; subst hw2; subst h1; simp
      · rcases w with ⟨wp, wb⟩; simp only at hw2 h1; subst hw2; subst h1; simp
    · refine ⟨((x, y), true), hu, ?_⟩
      rcases h with ⟨_, hw2, h1 | h1⟩ | ⟨h0, _⟩
      · rcases w with ⟨wp, wb⟩; simp only at hw2 h1; subst hw2; subst h1; simp
      · rcases w with ⟨wp, wb⟩; simp only at hw2 h1; subst hw2; subst h1; simp
      · cases h0

lemma mem_next_iff (s : Finset Stick) (u : Stick) :
    u ∈ next s ↔
      u ∈ s ∨ ∃ v ∈ s, u.1 ∈ ends v ∧ u.2 = !v.2 ∧ ∀ w ∈ s.erase v, u.1 ∉ occupied w := by
  simp only [next, mem_union, mem_biUnion, mem_image, mem_filter]
  constructor
  · rintro (h | ⟨v, hv, p, ⟨hp, hfree⟩, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨v, hv, hp, rfl, hfree⟩
  · rintro (h | ⟨v, hv, hp, hb, hfree⟩)
    · exact Or.inl h
    · refine Or.inr ⟨v, hv, u.1, ⟨hp, hfree⟩, ?_⟩
      rcases u with ⟨up, ub⟩
      simp only at hb
      simp [hb]

lemma mem_rim_iff (b : Box) (w : Stick) :
    w ∈ rim b ↔
      (w.2 = true ∧ b.x₀ ≤ w.1.1 ∧ w.1.1 < b.x₁ ∧ (w.1.2 = b.y₀ ∨ w.1.2 = b.y₁)) ∨
      (w.2 = false ∧ b.y₀ ≤ w.1.2 ∧ w.1.2 < b.y₁ ∧ (w.1.1 = b.x₀ ∨ w.1.1 = b.x₁)) := by
  rcases w with ⟨⟨wx, wy⟩, _ | _⟩
  · simp only [rim, width, height, mem_union, mem_biUnion, mem_range, mem_insert, mem_singleton,
      Prod.mk.injEq, Bool.false_eq_true, and_false, or_self, exists_false, false_or, and_true,
      true_and, false_and]
    constructor
    · rintro ⟨j, hj, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩ <;> exact ⟨by omega, by omega, by omega⟩
    · rintro ⟨hy0, hy1, hx | hx⟩
      · exact ⟨(wy - b.y₀).toNat, by omega, Or.inl ⟨hx, by omega⟩⟩
      · exact ⟨(wy - b.y₀).toNat, by omega, Or.inr ⟨hx, by omega⟩⟩
  · simp only [rim, width, height, mem_union, mem_biUnion, mem_range, mem_insert, mem_singleton,
      Prod.mk.injEq, and_true, Bool.true_eq_false, and_false, or_self, exists_false, or_false,
      true_and, false_and]
    constructor
    · rintro ⟨i, hi, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩ <;> exact ⟨by omega, by omega, by omega⟩
    · rintro ⟨hx0, hx1, hy | hy⟩
      · exact ⟨(wx - b.x₀).toNat, by omega, Or.inl ⟨by omega, hy⟩⟩
      · exact ⟨(wx - b.x₀).toNat, by omega, Or.inr ⟨by omega, hy⟩⟩

lemma mem_interiorWalls_iff (b : Box) (w : Stick) :
    w ∈ interiorWalls b ↔
      (w.2 = true ∧ b.x₀ ≤ w.1.1 ∧ w.1.1 < b.x₁ ∧ b.y₀ < w.1.2 ∧ w.1.2 < b.y₁) ∨
      (w.2 = false ∧ b.x₀ < w.1.1 ∧ w.1.1 < b.x₁ ∧ b.y₀ ≤ w.1.2 ∧ w.1.2 < b.y₁) := by
  rcases w with ⟨⟨wx, wy⟩, _ | _⟩
  · simp only [interiorWalls, width, height, mem_union, mem_image, mem_product, mem_range,
      Prod.mk.injEq, Bool.true_eq_false, and_false, exists_false, false_or, and_true,
      Bool.false_eq_true, true_and, false_and]
    constructor
    · rintro ⟨⟨i, j⟩, ⟨hi, hj⟩, hx, hy⟩; omega
    · rintro ⟨hx0, hx1, hy0, hy1⟩
      exact ⟨((wx - b.x₀ - 1).toNat, (wy - b.y₀).toNat), ⟨by omega, by omega⟩,
        ⟨by omega, by omega⟩⟩
  · simp only [interiorWalls, width, height, mem_union, mem_image, mem_product, mem_range,
      Prod.mk.injEq, and_true, Bool.false_eq_true, and_false, exists_false, or_false,
      Bool.true_eq_false, true_and, false_and]
    constructor
    · rintro ⟨⟨i, j⟩, ⟨hi, hj⟩, hx, hy⟩; omega
    · rintro ⟨hx0, hx1, hy0, hy1⟩
      exact ⟨((wx - b.x₀).toNat, (wy - b.y₀ - 1).toNat), ⟨by omega, by omega⟩,
        ⟨by omega, by omega⟩⟩

def inBox (b : Box) (c : Pt) : Prop :=
  b.x₀ ≤ c.1 ∧ c.1 < b.x₁ ∧ b.y₀ ≤ c.2 ∧ c.2 < b.y₁

lemma wall_mem_of_stick {s : Finset Stick} {u : Stick} (hu : u ∈ s) :
    (u.2 = true → ((u.1.1 - 1, u.1.2), true) ∈ walls s ∧ (u.1, true) ∈ walls s) ∧
    (u.2 = false → ((u.1.1, u.1.2 - 1), false) ∈ walls s ∧ (u.1, false) ∈ walls s) := by
  constructor
  · intro hb
    rw [mem_walls_iff, mem_walls_iff]
    exact ⟨⟨u, hu, Or.inl ⟨hb, rfl, Or.inl rfl⟩⟩, ⟨u, hu, Or.inl ⟨hb, rfl, Or.inr rfl⟩⟩⟩
  · intro hb
    rw [mem_walls_iff, mem_walls_iff]
    exact ⟨⟨u, hu, Or.inr ⟨hb, rfl, Or.inl rfl⟩⟩, ⟨u, hu, Or.inr ⟨hb, rfl, Or.inr rfl⟩⟩⟩

lemma walls_mono {s t : Finset Stick} (h : s ⊆ t) : walls s ⊆ walls t := by
  intro w hw
  rw [mem_walls_iff] at hw ⊢
  rcases hw with ⟨u, hu, h'⟩
  exact ⟨u, h hu, h'⟩

lemma subset_next (s : Finset Stick) : s ⊆ next s :=
  Finset.subset_union_left

lemma stage_mono {n m : ℕ} (h : n ≤ m) : stage n ⊆ stage m := by
  induction m, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ k hk ih =>
    rcases k with _ | k
    · obtain rfl : n = 0 := by omega
      exact Finset.empty_subset _
    · exact ih.trans (subset_next _)

lemma no_stick_strict_inside {s : Finset Stick} {b : Box}
    (hdisj : Disjoint (interiorWalls b) (walls s))
    {v : Stick} (hv : v ∈ s) {p : Pt} (hp : p ∈ ends v)
    (hx0 : b.x₀ < p.1) (hx1 : p.1 < b.x₁) (hy0 : b.y₀ < p.2) (hy1 : p.2 < b.y₁) : False := by
  rw [mem_ends_iff] at hp
  rcases v with ⟨⟨vx, vy⟩, _ | _⟩
  · simp only [Bool.false_eq_true, false_and, false_or, true_and] at hp
    rcases hp with rfl | rfl
    · have hw : ((vx, vy - 1), false) ∈ walls s := (wall_mem_of_stick hv).2 rfl |>.1
      have hi : ((vx, vy - 1), false) ∈ interiorWalls b := by
        rw [mem_interiorWalls_iff]; right; dsimp only at *; refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> omega
      exact Finset.disjoint_left.1 hdisj hi hw
    · have hw : ((vx, vy), false) ∈ walls s := (wall_mem_of_stick hv).2 rfl |>.2
      have hi : ((vx, vy), false) ∈ interiorWalls b := by
        rw [mem_interiorWalls_iff]; right; dsimp only at *; refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> omega
      exact Finset.disjoint_left.1 hdisj hi hw
  · simp only [true_and, Bool.true_eq_false, false_and, or_false] at hp
    rcases hp with rfl | rfl
    · have hw : ((vx - 1, vy), true) ∈ walls s := (wall_mem_of_stick hv).1 rfl |>.1
      have hi : ((vx - 1, vy), true) ∈ interiorWalls b := by
        rw [mem_interiorWalls_iff]; left; dsimp only at *; refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> omega
      exact Finset.disjoint_left.1 hdisj hi hw
    · have hw : ((vx, vy), true) ∈ walls s := (wall_mem_of_stick hv).1 rfl |>.2
      have hi : ((vx, vy), true) ∈ interiorWalls b := by
        rw [mem_interiorWalls_iff]; left; dsimp only at *; refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> omega
      exact Finset.disjoint_left.1 hdisj hi hw

lemma blocked_of_two_walls_horiz {s : Finset Stick} {x y : ℤ}
    (hL : ((x - 1, y), true) ∈ walls s) (hR : ((x, y), true) ∈ walls s)
    {v : Stick} (hv : v ∈ s) (hend : (x, y) ∈ ends v) :
    ∃ w ∈ s.erase v, (x, y) ∈ occupied w := by
  rw [mem_walls_iff] at hL hR
  rcases hL with ⟨a, ha, ⟨ha2, _, ha1⟩ | ⟨_, h0, _⟩⟩
  · rcases hR with ⟨c, hc, ⟨hc2, _, hc1⟩ | ⟨_, h0, _⟩⟩
    · have ha_occ : (x, y) ∈ occupied a := by
        rw [mem_occupied_iff, mem_ends_iff]
        rcases a with ⟨⟨ax, ay⟩, ab⟩
        dsimp only at ha1 ha2 ⊢
        simp only [Prod.mk.injEq] at ha1
        rcases ha1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact Prod.ext (by omega) (by omega)
        · right; left; exact ⟨ha2, Or.inr (Prod.ext (by omega) (by omega))⟩
      have hc_occ : (x, y) ∈ occupied c := by
        rw [mem_occupied_iff, mem_ends_iff]
        rcases c with ⟨⟨cx, cy⟩, cb⟩
        dsimp only at hc1 hc2 ⊢
        simp only [Prod.mk.injEq] at hc1
        rcases hc1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · right; left; exact ⟨hc2, Or.inl (Prod.ext (by omega) (by omega))⟩
        · left; exact Prod.ext (by omega) (by omega)
      by_cases hav : a = v
      · by_cases hcv : c = v
        · rw [hav] at ha1 ha2; rw [hcv] at hc1
          rw [mem_ends_iff] at hend
          rcases v with ⟨⟨vx, vy⟩, vb⟩
          dsimp only at ha1 hc1 hend ha2
          subst ha2
          simp only [true_and, Bool.true_eq_false, false_and, or_false, Prod.mk.injEq] at ha1 hc1 hend
          omega
        · exact ⟨c, mem_erase.2 ⟨hcv, hc⟩, hc_occ⟩
      · exact ⟨a, mem_erase.2 ⟨hav, ha⟩, ha_occ⟩
    · cases h0
  · cases h0

lemma blocked_of_two_walls_vert {s : Finset Stick} {x y : ℤ}
    (hD : ((x, y - 1), false) ∈ walls s) (hU : ((x, y), false) ∈ walls s)
    {v : Stick} (hv : v ∈ s) (hend : (x, y) ∈ ends v) :
    ∃ w ∈ s.erase v, (x, y) ∈ occupied w := by
  rw [mem_walls_iff] at hD hU
  rcases hD with ⟨a, ha, ⟨_, h0, _⟩ | ⟨ha2, _, ha1⟩⟩
  · cases h0
  · rcases hU with ⟨c, hc, ⟨_, h0, _⟩ | ⟨hc2, _, hc1⟩⟩
    · cases h0
    · have ha_occ : (x, y) ∈ occupied a := by
        rw [mem_occupied_iff, mem_ends_iff]
        rcases a with ⟨⟨ax, ay⟩, ab⟩
        dsimp only at ha1 ha2 ⊢
        simp only [Prod.mk.injEq] at ha1
        rcases ha1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact Prod.ext (by omega) (by omega)
        · right; right; exact ⟨ha2, Or.inr (Prod.ext (by omega) (by omega))⟩
      have hc_occ : (x, y) ∈ occupied c := by
        rw [mem_occupied_iff, mem_ends_iff]
        rcases c with ⟨⟨cx, cy⟩, cb⟩
        dsimp only at hc1 hc2 ⊢
        simp only [Prod.mk.injEq] at hc1
        rcases hc1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · right; right; exact ⟨hc2, Or.inl (Prod.ext (by omega) (by omega))⟩
        · left; exact Prod.ext (by omega) (by omega)
      by_cases hav : a = v
      · by_cases hcv : c = v
        · rw [hav] at ha1 ha2; rw [hcv] at hc1
          rw [mem_ends_iff] at hend
          rcases v with ⟨⟨vx, vy⟩, vb⟩
          dsimp only at ha1 hc1 hend ha2
          subst ha2
          simp only [Bool.false_eq_true, false_and, false_or, true_and, Prod.mk.injEq] at ha1 hc1 hend
          omega
        · exact ⟨c, mem_erase.2 ⟨hcv, hc⟩, hc_occ⟩
      · exact ⟨a, mem_erase.2 ⟨hav, ha⟩, ha_occ⟩

lemma face_next {s : Finset Stick} {b : Box}
    (_hx : b.x₀ < b.x₁) (_hy : b.y₀ < b.y₁)
    (hrim : rim b ⊆ walls s) (hdisj : Disjoint (interiorWalls b) (walls s)) :
    rim b ⊆ walls (next s) ∧ Disjoint (interiorWalls b) (walls (next s)) := by
  refine ⟨hrim.trans (walls_mono (subset_next s)), ?_⟩
  rw [Finset.disjoint_left]
  intro w hwi hwn
  rw [mem_walls_iff] at hwn
  rcases hwn with ⟨u, hu, huw⟩
  rw [mem_next_iff] at hu
  rcases hu with hus | ⟨v, hv, huv, hub, hfree⟩
  · exact Finset.disjoint_left.1 hdisj hwi (by rw [mem_walls_iff]; exact ⟨u, hus, huw⟩)
  rw [mem_interiorWalls_iff] at hwi
  rcases u with ⟨⟨ux, uy⟩, _ | _⟩
  · simp only [Bool.false_eq_true, false_and, false_or, true_and] at huw
    rcases huw with ⟨hw2, hw1⟩
    simp only [hw2, Bool.false_eq_true, false_and, false_or, true_and] at hwi
    have hux0 : b.x₀ < ux := by rcases hw1 with hw1 | hw1 <;> rw [hw1] at hwi <;> omega
    have hux1 : ux < b.x₁ := by rcases hw1 with hw1 | hw1 <;> rw [hw1] at hwi <;> omega
    have huy_lo : b.y₀ ≤ uy := by rcases hw1 with hw1 | hw1 <;> rw [hw1] at hwi <;> omega
    have huy_hi : uy ≤ b.y₁ := by rcases hw1 with hw1 | hw1 <;> rw [hw1] at hwi <;> omega
    by_cases hy_strict : b.y₀ < uy ∧ uy < b.y₁
    · exact no_stick_strict_inside hdisj hv huv hux0 hux1 hy_strict.1 hy_strict.2
    · have hrimL : ((ux - 1, uy), true) ∈ walls s :=
        hrim (by rw [mem_rim_iff]; left; dsimp only; refine ⟨rfl, ?_, ?_, ?_⟩ <;> omega)
      have hrimR : ((ux, uy), true) ∈ walls s :=
        hrim (by rw [mem_rim_iff]; left; dsimp only; refine ⟨rfl, ?_, ?_, ?_⟩ <;> omega)
      obtain ⟨z, hz, hocc⟩ := blocked_of_two_walls_horiz hrimL hrimR hv huv
      exact hfree z hz hocc
  · simp only [true_and, Bool.true_eq_false, false_and, or_false] at huw
    rcases huw with ⟨hw2, hw1⟩
    simp only [hw2, true_and, Bool.true_eq_false, false_and, or_false] at hwi
    have huy0 : b.y₀ < uy := by rcases hw1 with hw1 | hw1 <;> rw [hw1] at hwi <;> omega
    have huy1 : uy < b.y₁ := by rcases hw1 with hw1 | hw1 <;> rw [hw1] at hwi <;> omega
    have hux_lo : b.x₀ ≤ ux := by rcases hw1 with hw1 | hw1 <;> rw [hw1] at hwi <;> omega
    have hux_hi : ux ≤ b.x₁ := by rcases hw1 with hw1 | hw1 <;> rw [hw1] at hwi <;> omega
    by_cases hx_strict : b.x₀ < ux ∧ ux < b.x₁
    · exact no_stick_strict_inside hdisj hv huv hx_strict.1 hx_strict.2 huy0 huy1
    · have hrimD : ((ux, uy - 1), false) ∈ walls s :=
        hrim (by rw [mem_rim_iff]; right; dsimp only; refine ⟨rfl, ?_, ?_, ?_⟩ <;> omega)
      have hrimU : ((ux, uy), false) ∈ walls s :=
        hrim (by rw [mem_rim_iff]; right; dsimp only; refine ⟨rfl, ?_, ?_, ?_⟩ <;> omega)
      obtain ⟨z, hz, hocc⟩ := blocked_of_two_walls_vert hrimD hrimU hv huv
      exact hfree z hz hocc

lemma face_mono {n m : ℕ} (h : n ≤ m) {b : Box} (hb : face n b) : face m b := by
  induction h with
  | refl => exact hb
  | @step k hk ih =>
    rcases k with _ | k
    · rcases ih with ⟨hx, hy, hrim, _⟩
      have hmem : ((b.x₀, b.y₀), true) ∈ walls (stage 0) :=
        hrim (by rw [mem_rim_iff]; left; exact ⟨rfl, le_refl _, hx, Or.inl rfl⟩)
      simp [stage, walls] at hmem
    · rcases ih with ⟨hx, hy, hrim, hdisj⟩
      obtain ⟨hrim', hdisj'⟩ := face_next hx hy hrim hdisj
      exact ⟨hx, hy, hrim', hdisj'⟩

lemma face_eq_of_inBox {n : ℕ} {b₁ b₂ : Box} {c : Pt}
    (h1 : face n b₁) (h2 : face n b₂) (hc1 : inBox b₁ c) (hc2 : inBox b₂ c) :
    b₁ = b₂ := by
  rcases h1 with ⟨_, _, hrim1, hdisj1⟩
  rcases h2 with ⟨_, _, hrim2, hdisj2⟩
  rcases hc1 with ⟨hx10, hx11, hy10, hy11⟩
  rcases hc2 with ⟨hx20, hx21, hy20, hy21⟩
  have hx0 : b₁.x₀ = b₂.x₀ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hw : ((b₂.x₀, c.2), false) ∈ walls (stage n) :=
        hrim2 (by rw [mem_rim_iff]; right; exact ⟨rfl, hy20, hy21, Or.inl rfl⟩)
      have hi : ((b₂.x₀, c.2), false) ∈ interiorWalls b₁ := by
        rw [mem_interiorWalls_iff]; right; dsimp only; exact ⟨rfl, hlt, by omega, hy10, hy11⟩
      exact Finset.disjoint_left.1 hdisj1 hi hw
    · have hw : ((b₁.x₀, c.2), false) ∈ walls (stage n) :=
        hrim1 (by rw [mem_rim_iff]; right; exact ⟨rfl, hy10, hy11, Or.inl rfl⟩)
      have hi : ((b₁.x₀, c.2), false) ∈ interiorWalls b₂ := by
        rw [mem_interiorWalls_iff]; right; dsimp only; exact ⟨rfl, hgt, by omega, hy20, hy21⟩
      exact Finset.disjoint_left.1 hdisj2 hi hw
  have hx1 : b₁.x₁ = b₂.x₁ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hw : ((b₁.x₁, c.2), false) ∈ walls (stage n) :=
        hrim1 (by rw [mem_rim_iff]; right; exact ⟨rfl, hy10, hy11, Or.inr rfl⟩)
      have hi : ((b₁.x₁, c.2), false) ∈ interiorWalls b₂ := by
        rw [mem_interiorWalls_iff]; right; dsimp only; exact ⟨rfl, by omega, hlt, hy20, hy21⟩
      exact Finset.disjoint_left.1 hdisj2 hi hw
    · have hw : ((b₂.x₁, c.2), false) ∈ walls (stage n) :=
        hrim2 (by rw [mem_rim_iff]; right; exact ⟨rfl, hy20, hy21, Or.inr rfl⟩)
      have hi : ((b₂.x₁, c.2), false) ∈ interiorWalls b₁ := by
        rw [mem_interiorWalls_iff]; right; dsimp only; exact ⟨rfl, by omega, hgt, hy10, hy11⟩
      exact Finset.disjoint_left.1 hdisj1 hi hw
  have hy0 : b₁.y₀ = b₂.y₀ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hw : ((c.1, b₂.y₀), true) ∈ walls (stage n) :=
        hrim2 (by rw [mem_rim_iff]; left; exact ⟨rfl, hx20, hx21, Or.inl rfl⟩)
      have hi : ((c.1, b₂.y₀), true) ∈ interiorWalls b₁ := by
        rw [mem_interiorWalls_iff]; left; dsimp only; exact ⟨rfl, hx10, hx11, hlt, by omega⟩
      exact Finset.disjoint_left.1 hdisj1 hi hw
    · have hw : ((c.1, b₁.y₀), true) ∈ walls (stage n) :=
        hrim1 (by rw [mem_rim_iff]; left; exact ⟨rfl, hx10, hx11, Or.inl rfl⟩)
      have hi : ((c.1, b₁.y₀), true) ∈ interiorWalls b₂ := by
        rw [mem_interiorWalls_iff]; left; dsimp only; exact ⟨rfl, hx20, hx21, hgt, by omega⟩
      exact Finset.disjoint_left.1 hdisj2 hi hw
  have hy1 : b₁.y₁ = b₂.y₁ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hw : ((c.1, b₁.y₁), true) ∈ walls (stage n) :=
        hrim1 (by rw [mem_rim_iff]; left; exact ⟨rfl, hx10, hx11, Or.inr rfl⟩)
      have hi : ((c.1, b₁.y₁), true) ∈ interiorWalls b₂ := by
        rw [mem_interiorWalls_iff]; left; dsimp only; exact ⟨rfl, hx20, hx21, by omega, hlt⟩
      exact Finset.disjoint_left.1 hdisj2 hi hw
    · have hw : ((c.1, b₂.y₁), true) ∈ walls (stage n) :=
        hrim2 (by rw [mem_rim_iff]; left; exact ⟨rfl, hx20, hx21, Or.inr rfl⟩)
      have hi : ((c.1, b₂.y₁), true) ∈ interiorWalls b₁ := by
        rw [mem_interiorWalls_iff]; left; dsimp only; exact ⟨rfl, hx10, hx11, by omega, hgt⟩
      exact Finset.disjoint_left.1 hdisj1 hi hw
  cases b₁; cases b₂; simp_all

/-! ## Section 2: Rigid-motion group Iso and four-fold symmetry -/

structure Iso where
  sw : Bool
  fx : Bool
  fy : Bool
  p : Pt
  deriving DecidableEq

def Iso.applyPt (g : Iso) (q : Pt) : Pt :=
  let a := if g.sw then q.2 else q.1
  let b := if g.sw then q.1 else q.2
  (g.p.1 + (if g.fx then -a else a), g.p.2 + (if g.fy then -b else b))

def Iso.applyStick (g : Iso) (u : Stick) : Stick :=
  (g.applyPt u.1, bne u.2 g.sw)

def Iso.applyWall (g : Iso) (w : Stick) : Stick :=
  let q :=
    if w.2 then
      if (if g.sw then g.fy else g.fx) then (w.1.1 + 1, w.1.2) else w.1
    else
      if (if g.sw then g.fx else g.fy) then (w.1.1, w.1.2 + 1) else w.1
  (g.applyPt q, bne w.2 g.sw)

def Iso.applyBox (g : Iso) (b : Box) : Box :=
  place g.sw g.fx g.fy g.p b

def Iso.applyCell (g : Iso) (c : Pt) : Pt :=
  let b := g.applyBox ⟨c.1, c.2, c.1 + 1, c.2 + 1⟩
  (b.x₀, b.y₀)

def Iso.inv (g : Iso) : Iso :=
  let fx' := if g.sw then g.fy else g.fx
  let fy' := if g.sw then g.fx else g.fy
  let px' := -(if fx' then -(if g.sw then g.p.2 else g.p.1) else (if g.sw then g.p.2 else g.p.1))
  let py' := -(if fy' then -(if g.sw then g.p.1 else g.p.2) else (if g.sw then g.p.1 else g.p.2))
  ⟨g.sw, fx', fy', (px', py')⟩

def Iso.comp (g h : Iso) : Iso :=
  let sw' := bne g.sw h.sw
  let fx' := bne g.fx (if g.sw then h.fy else h.fx)
  let fy' := bne g.fy (if g.sw then h.fx else h.fy)
  ⟨sw', fx', fy', g.applyPt h.p⟩

lemma Iso.applyPt_inv_left (g : Iso) (q : Pt) : g.inv.applyPt (g.applyPt q) = q := by
  rcases g with ⟨sw, fx, fy, ⟨px, py⟩⟩
  rcases q with ⟨x, y⟩
  cases sw <;> cases fx <;> cases fy <;> simp [Iso.inv, Iso.applyPt]

lemma Iso.applyPt_inv_right (g : Iso) (q : Pt) : g.applyPt (g.inv.applyPt q) = q := by
  rcases g with ⟨sw, fx, fy, ⟨px, py⟩⟩
  rcases q with ⟨x, y⟩
  cases sw <;> cases fx <;> cases fy <;> simp [Iso.inv, Iso.applyPt]

lemma Iso.applyPt_injective (g : Iso) : Function.Injective g.applyPt :=
  Function.LeftInverse.injective g.applyPt_inv_left

lemma Iso.applyStick_inv_left (g : Iso) (u : Stick) :
    g.inv.applyStick (g.applyStick u) = u := by
  rcases u with ⟨q, b⟩
  refine Prod.ext (g.applyPt_inv_left q) ?_
  rcases g with ⟨sw, fx, fy, p⟩
  cases sw <;> cases b <;> rfl

lemma Iso.applyStick_inv_right (g : Iso) (u : Stick) :
    g.applyStick (g.inv.applyStick u) = u := by
  rcases u with ⟨q, b⟩
  refine Prod.ext (g.applyPt_inv_right q) ?_
  rcases g with ⟨sw, fx, fy, p⟩
  cases sw <;> cases b <;> rfl

lemma Iso.applyStick_injective (g : Iso) : Function.Injective g.applyStick :=
  Function.LeftInverse.injective g.applyStick_inv_left

lemma Iso.applyWall_inv_left (g : Iso) (w : Stick) :
    g.inv.applyWall (g.applyWall w) = w := by
  rcases g with ⟨sw, fx, fy, ⟨px, py⟩⟩
  rcases w with ⟨⟨x, y⟩, b⟩
  cases sw <;> cases fx <;> cases fy <;> cases b <;>
    simp [Iso.inv, Iso.applyWall, Iso.applyPt] <;> omega

lemma Iso.applyWall_inv_right (g : Iso) (w : Stick) :
    g.applyWall (g.inv.applyWall w) = w := by
  rcases g with ⟨sw, fx, fy, ⟨px, py⟩⟩
  rcases w with ⟨⟨x, y⟩, b⟩
  cases sw <;> cases fx <;> cases fy <;> cases b <;>
    simp [Iso.inv, Iso.applyWall, Iso.applyPt] <;> omega

lemma Iso.applyWall_injective (g : Iso) : Function.Injective g.applyWall :=
  Function.LeftInverse.injective g.applyWall_inv_left

lemma Iso.applyBox_inv_left (g : Iso) (b : Box) : g.inv.applyBox (g.applyBox b) = b := by
  rcases g with ⟨sw, fx, fy, ⟨px, py⟩⟩
  rcases b with ⟨x0, y0, x1, y1⟩
  cases sw <;> cases fx <;> cases fy <;>
    simp [Iso.inv, Iso.applyBox, place]

lemma Iso.applyBox_inv_right (g : Iso) (b : Box) : g.applyBox (g.inv.applyBox b) = b := by
  rcases g with ⟨sw, fx, fy, ⟨px, py⟩⟩
  rcases b with ⟨x0, y0, x1, y1⟩
  cases sw <;> cases fx <;> cases fy <;>
    simp [Iso.inv, Iso.applyBox, place]

lemma Iso.applyBox_injective (g : Iso) : Function.Injective g.applyBox :=
  Function.LeftInverse.injective g.applyBox_inv_left

lemma Iso.applyBox_comp (g h : Iso) (b : Box) :
    (g.comp h).applyBox b = g.applyBox (h.applyBox b) := by
  rcases g with ⟨sw1, fx1, fy1, ⟨px1, py1⟩⟩
  rcases h with ⟨sw2, fx2, fy2, ⟨px2, py2⟩⟩
  rcases b with ⟨x0, y0, x1, y1⟩
  cases sw1 <;> cases fx1 <;> cases fy1 <;> cases sw2 <;> cases fx2 <;> cases fy2 <;>
    simp [Iso.comp, Iso.applyBox, Iso.applyPt, place] <;> omega

lemma Iso.applyCell_inv_left (g : Iso) (c : Pt) : g.inv.applyCell (g.applyCell c) = c := by
  rcases g with ⟨sw, fx, fy, ⟨px, py⟩⟩
  rcases c with ⟨x, y⟩
  cases sw <;> cases fx <;> cases fy <;>
    simp [Iso.inv, Iso.applyCell, Iso.applyBox, place] <;> omega

lemma Iso.applyCell_inv_right (g : Iso) (c : Pt) : g.applyCell (g.inv.applyCell c) = c := by
  rcases g with ⟨sw, fx, fy, ⟨px, py⟩⟩
  rcases c with ⟨x, y⟩
  cases sw <;> cases fx <;> cases fy <;>
    simp [Iso.inv, Iso.applyCell, Iso.applyBox, place] <;> omega

lemma Iso.applyPt_mem_ends_iff (g : Iso) (u : Stick) (q : Pt) :
    g.applyPt q ∈ ends (g.applyStick u) ↔ q ∈ ends u := by
  rcases g with ⟨sw, fx, fy, ⟨px, py⟩⟩
  rcases u with ⟨⟨ux, uy⟩, b⟩
  rcases q with ⟨qx, qy⟩
  cases sw <;> cases fx <;> cases fy <;> cases b <;>
    simp [Iso.applyStick, Iso.applyPt, mem_ends_iff] <;>
    omega

lemma Iso.applyPt_mem_occupied_iff (g : Iso) (u : Stick) (q : Pt) :
    g.applyPt q ∈ occupied (g.applyStick u) ↔ q ∈ occupied u := by
  simp only [mem_occupied_iff, Iso.applyStick, g.applyPt_injective.eq_iff]
  exact or_congr_right (g.applyPt_mem_ends_iff u q)

lemma Iso.applyWall_mem_walls_iff (g : Iso) (s : Finset Stick) (w : Stick) :
    g.applyWall w ∈ walls (s.image g.applyStick) ↔ w ∈ walls s := by
  simp only [mem_walls_iff, mem_image]
  constructor
  · rintro ⟨u', ⟨u, hu, rfl⟩, h⟩
    refine ⟨u, hu, ?_⟩
    rcases g with ⟨sw, fx, fy, ⟨px, py⟩⟩
    rcases u with ⟨⟨ux, uy⟩, bu⟩
    rcases w with ⟨⟨wx, wy⟩, bw⟩
    cases sw <;> cases fx <;> cases fy <;> cases bu <;> cases bw <;>
      simp [Iso.applyStick, Iso.applyWall, Iso.applyPt] at h ⊢ <;>
      omega
  · rintro ⟨u, hu, h⟩
    refine ⟨g.applyStick u, ⟨u, hu, rfl⟩, ?_⟩
    rcases g with ⟨sw, fx, fy, ⟨px, py⟩⟩
    rcases u with ⟨⟨ux, uy⟩, bu⟩
    rcases w with ⟨⟨wx, wy⟩, bw⟩
    cases sw <;> cases fx <;> cases fy <;> cases bu <;> cases bw <;>
      simp [Iso.applyStick, Iso.applyWall, Iso.applyPt] at h ⊢ <;>
      omega

lemma Iso.walls_image (g : Iso) (s : Finset Stick) :
    walls (s.image g.applyStick) = (walls s).image g.applyWall := by
  ext w
  obtain ⟨w0, rfl⟩ : ∃ w0, w = g.applyWall w0 := ⟨g.inv.applyWall w, (g.applyWall_inv_right w).symm⟩
  rw [g.applyWall_mem_walls_iff, mem_image]
  constructor
  · intro h; exact ⟨w0, h, rfl⟩
  · rintro ⟨w', hw', h⟩
    rwa [← g.applyWall_injective h]

lemma Iso.applyWall_mem_rim_iff (g : Iso) (b : Box) (w : Stick) :
    g.applyWall w ∈ rim (g.applyBox b) ↔ w ∈ rim b := by
  rcases g with ⟨sw, fx, fy, ⟨px, py⟩⟩
  rcases b with ⟨x0, y0, x1, y1⟩
  rcases w with ⟨⟨wx, wy⟩, bw⟩
  cases sw <;> cases fx <;> cases fy <;> cases bw <;>
    simp [Iso.applyWall, Iso.applyBox, Iso.applyPt, place, mem_rim_iff] <;>
    omega

lemma Iso.applyWall_mem_interiorWalls_iff (g : Iso) (b : Box) (w : Stick) :
    g.applyWall w ∈ interiorWalls (g.applyBox b) ↔ w ∈ interiorWalls b := by
  rcases g with ⟨sw, fx, fy, ⟨px, py⟩⟩
  rcases b with ⟨x0, y0, x1, y1⟩
  rcases w with ⟨⟨wx, wy⟩, bw⟩
  cases sw <;> cases fx <;> cases fy <;> cases bw <;>
    simp [Iso.applyWall, Iso.applyBox, Iso.applyPt, place, mem_interiorWalls_iff] <;>
    omega

lemma Iso.inBox_applyBox_iff (g : Iso) (b : Box) (c : Pt) :
    inBox (g.applyBox b) (g.applyCell c) ↔ inBox b c := by
  rcases g with ⟨sw, fx, fy, ⟨px, py⟩⟩
  rcases b with ⟨x0, y0, x1, y1⟩
  rcases c with ⟨cx, cy⟩
  cases sw <;> cases fx <;> cases fy <;>
    simp [Iso.applyBox, Iso.applyCell, place, inBox] <;>
    omega

lemma Iso.applyBox_lt (g : Iso) {b : Box} (hx : b.x₀ < b.x₁) (hy : b.y₀ < b.y₁) :
    (g.applyBox b).x₀ < (g.applyBox b).x₁ ∧ (g.applyBox b).y₀ < (g.applyBox b).y₁ := by
  rcases g with ⟨sw, fx, fy, ⟨px, py⟩⟩
  rcases b with ⟨x0, y0, x1, y1⟩
  dsimp only at hx hy
  cases sw <;> cases fx <;> cases fy <;>
    simp [Iso.applyBox, place] <;> omega

lemma Iso.next_image (g : Iso) (s : Finset Stick) :
    next (s.image g.applyStick) = (next s).image g.applyStick := by
  ext u
  obtain ⟨v, rfl⟩ : ∃ v, u = g.applyStick v := ⟨g.inv.applyStick u, (g.applyStick_inv_right u).symm⟩
  simp only [mem_next_iff, mem_image]
  constructor
  · rintro (⟨u0, hu0, heq⟩ | ⟨w', ⟨w, hw, rfl⟩, hEnd, hOr, hFree⟩)
    · have := g.applyStick_injective heq
      subst this
      exact ⟨u0, Or.inl hu0, rfl⟩
    · refine ⟨v, Or.inr ⟨w, hw, ?_, ?_, ?_⟩, rfl⟩
      · exact (g.applyPt_mem_ends_iff w v.1).1 hEnd
      · simp only [Iso.applyStick] at hOr
        rcases g with ⟨sw, fx, fy, p⟩; rcases v with ⟨vp, vb⟩; rcases w with ⟨wp, wb⟩
        cases sw <;> cases vb <;> cases wb <;> simp_all
      · intro z hz hocc
        rw [mem_erase] at hz
        have hmem : g.applyStick z ∈ (s.image g.applyStick).erase (g.applyStick w) := by
          rw [mem_erase]
          exact ⟨fun heq => hz.1 (g.applyStick_injective heq), mem_image_of_mem _ hz.2⟩
        exact hFree (g.applyStick z) hmem ((g.applyPt_mem_occupied_iff z v.1).2 hocc)
  · rintro ⟨u0, hu0, heq⟩
    have := g.applyStick_injective heq
    subst this
    rcases hu0 with h | ⟨w, hw, hEnd, hOr, hFree⟩
    · exact Or.inl ⟨u0, h, rfl⟩
    · refine Or.inr ⟨g.applyStick w, ⟨w, hw, rfl⟩,
        (g.applyPt_mem_ends_iff w u0.1).2 hEnd, ?_, ?_⟩
      · simp only [Iso.applyStick]
        rcases g with ⟨sw, fx, fy, p⟩; rcases u0 with ⟨up, ub⟩; rcases w with ⟨wp, wb⟩
        cases sw <;> cases ub <;> cases wb <;> simp_all
      · intro z' hz' hocc
        rw [mem_erase, mem_image] at hz'
        rcases hz' with ⟨hne, z, hz, rfl⟩
        have hne' : z ≠ w := fun heq => hne (congrArg g.applyStick heq)
        exact hFree z (mem_erase.2 ⟨hne', hz⟩) ((g.applyPt_mem_occupied_iff z u0.1).1 hocc)

lemma Iso.face_of_stage_eq (g : Iso) {n : ℕ} (hinv : (stage n).image g.applyStick = stage n)
    {b : Box} (hb : face n b) : face n (g.applyBox b) := by
  rcases hb with ⟨hx, hy, hrim, hdisj⟩
  obtain ⟨hx', hy'⟩ := g.applyBox_lt hx hy
  refine ⟨hx', hy', ?_, ?_⟩
  · intro w hw
    rw [← g.applyWall_inv_right w] at hw ⊢
    rw [g.applyWall_mem_rim_iff] at hw
    rw [← hinv, g.applyWall_mem_walls_iff]
    exact hrim hw
  · rw [Finset.disjoint_left]
    intro w hwi hws
    rw [← g.applyWall_inv_right w] at hwi hws
    rw [g.applyWall_mem_interiorWalls_iff] at hwi
    rw [← hinv, g.applyWall_mem_walls_iff] at hws
    exact Finset.disjoint_left.1 hdisj hwi hws

def isoRefl (fx fy : Bool) : Iso := ⟨false, fx, fy, (0, 0)⟩
def isoReflX : Iso := isoRefl true false
def isoReflY : Iso := isoRefl false true
def isoReflXY : Iso := isoRefl true true

def spine : Finset Stick := {((0, 0), false), ((0, 1), true), ((0, -1), true)}

def Q (n : ℕ) : Finset Stick := (stage n).filter fun u => 0 < u.1.1 ∧ 0 < u.1.2

def mirror4 (q : Finset Stick) : Finset Stick :=
  spine ∪ q ∪ q.image isoReflX.applyStick ∪ q.image isoReflY.applyStick ∪
    q.image isoReflXY.applyStick

lemma stage_two : stage 2 = spine := by
  decide

lemma stage_refl_inv (fx fy : Bool) :
    ∀ n, (stage n).image (isoRefl fx fy).applyStick = stage n
  | 0 => by simp [stage]
  | 1 => by cases fx <;> cases fy <;> decide
  | n + 2 => by
    have ih := stage_refl_inv fx fy (n + 1)
    change (next (stage (n + 1))).image (isoRefl fx fy).applyStick = next (stage (n + 1))
    rw [← Iso.next_image, ih]

lemma spine_subset_stage {n : ℕ} (hn : 2 ≤ n) : spine ⊆ stage n := by
  rw [← stage_two]
  exact stage_mono hn

lemma axis_blocked {s : Finset Stick} (hsp : spine ⊆ s)
    (haxis : ∀ v ∈ s, (v.1.1 = 0 ∨ v.1.2 = 0) → v ∈ spine)
    (hX : s.image isoReflX.applyStick = s) (hY : s.image isoReflY.applyStick = s)
    {u : Stick} (hu : u ∈ next s) (hnot : u ∉ s) :
    u.1.1 ≠ 0 ∧ u.1.2 ≠ 0 := by
  rw [mem_next_iff] at hu
  rcases hu with hs | ⟨v, hv, hEnd, hOr, hFree⟩
  · exact absurd hs hnot
  constructor
  · intro hx0
    by_cases hvx : v.1.1 = 0
    · have hvsp := haxis v hv (Or.inl hvx)
      simp only [spine, mem_insert, mem_singleton] at hvsp
      rcases hvsp with rfl | rfl | rfl
      · rw [mem_ends_iff] at hEnd
        simp only [Bool.false_eq_true, false_and, false_or, true_and] at hEnd
        rcases hEnd with he | he
        · exact hFree ((0, -1), true)
            (mem_erase.2 ⟨by decide, hsp (by decide)⟩)
            (by rw [he]; decide)
        · exact hFree ((0, 1), true)
            (mem_erase.2 ⟨by decide, hsp (by decide)⟩)
            (by rw [he]; decide)
      · rw [mem_ends_iff] at hEnd
        simp only [true_and, Bool.true_eq_false, false_and, or_false] at hEnd
        rcases hEnd with he | he <;> rw [he] at hx0 <;> norm_num at hx0
      · rw [mem_ends_iff] at hEnd
        simp only [true_and, Bool.true_eq_false, false_and, or_false] at hEnd
        rcases hEnd with he | he <;> rw [he] at hx0 <;> norm_num at hx0
    · have hv' : isoReflX.applyStick v ∈ s := by
        rw [← hX]; exact mem_image_of_mem _ hv
      have hne : isoReflX.applyStick v ≠ v := by
        intro heq
        have := congrArg (fun z : Stick => z.1.1) heq
        simp [isoReflX, isoRefl, Iso.applyStick, Iso.applyPt] at this
        omega
      have hocc : u.1 ∈ occupied (isoReflX.applyStick v) := by
        have hfix : isoReflX.applyPt u.1 = u.1 := by
          rcases u with ⟨⟨ux, uy⟩, ub⟩
          simp only at hx0
          simp [isoReflX, isoRefl, Iso.applyPt, hx0]
        rw [← hfix, Iso.applyPt_mem_occupied_iff]
        exact (mem_occupied_iff v u.1).2 (Or.inr hEnd)
      exact hFree (isoReflX.applyStick v) (mem_erase.2 ⟨hne, hv'⟩) hocc
  · intro hy0
    by_cases hvy : v.1.2 = 0
    · have hvsp := haxis v hv (Or.inr hvy)
      simp only [spine, mem_insert, mem_singleton] at hvsp
      rcases hvsp with rfl | rfl | rfl
      · rw [mem_ends_iff] at hEnd
        simp only [Bool.false_eq_true, false_and, false_or, true_and] at hEnd
        rcases hEnd with he | he <;> rw [he] at hy0 <;> norm_num at hy0
      · simp at hvy
      · simp at hvy
    · have hv' : isoReflY.applyStick v ∈ s := by
        rw [← hY]; exact mem_image_of_mem _ hv
      have hne : isoReflY.applyStick v ≠ v := by
        intro heq
        have := congrArg (fun z : Stick => z.1.2) heq
        simp [isoReflY, isoRefl, Iso.applyStick, Iso.applyPt] at this
        omega
      have hocc : u.1 ∈ occupied (isoReflY.applyStick v) := by
        have hfix : isoReflY.applyPt u.1 = u.1 := by
          rcases u with ⟨⟨ux, uy⟩, ub⟩
          simp only at hy0
          simp [isoReflY, isoRefl, Iso.applyPt, hy0]
        rw [← hfix, Iso.applyPt_mem_occupied_iff]
        exact (mem_occupied_iff v u.1).2 (Or.inr hEnd)
      exact hFree (isoReflY.applyStick v) (mem_erase.2 ⟨hne, hv'⟩) hocc

lemma stage_axis_subset_spine {n : ℕ} (hn : 2 ≤ n) :
    ∀ u ∈ stage n, (u.1.1 = 0 ∨ u.1.2 = 0) → u ∈ spine := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro u hu _
    rwa [stage_two] at hu
  | succ k hk ih =>
    intro u hu hax
    have hstep : stage (k + 1) = next (stage k) := by
      cases k with
      | zero => omega
      | succ k' => rfl
    rw [hstep] at hu
    by_cases hmem : u ∈ stage k
    · exact ih u hmem hax
    · have hne := axis_blocked (spine_subset_stage hk) ih
        (stage_refl_inv true false k) (stage_refl_inv false true k) hu hmem
      rcases hax with h | h
      · exact absurd h hne.1
      · exact absurd h hne.2

lemma stage_eq_mirror4 {n : ℕ} (hn : 2 ≤ n) : stage n = mirror4 (Q n) := by
  ext u
  simp only [mirror4, mem_union, mem_image, Q, mem_filter]
  constructor
  · intro hu
    by_cases hax : u.1.1 = 0 ∨ u.1.2 = 0
    · left; left; left; left; exact stage_axis_subset_spine hn u hu hax
    · replace hax := not_or.1 hax
      rcases lt_or_gt_of_ne hax.1 with hx | hx <;> rcases lt_or_gt_of_ne hax.2 with hy | hy
      · -- x < 0, y < 0: reflXY
        right
        refine ⟨isoReflXY.applyStick u, ⟨?_, ?_, ?_⟩, ?_⟩
        · rw [← stage_refl_inv true true n]; exact mem_image_of_mem _ hu
        · simp [isoReflXY, isoRefl, Iso.applyStick, Iso.applyPt]; omega
        · simp [isoReflXY, isoRefl, Iso.applyStick, Iso.applyPt]; omega
        · rcases u with ⟨⟨x, y⟩, b⟩; simp [isoReflXY, isoRefl, Iso.applyStick, Iso.applyPt]
      · -- x < 0, y > 0: reflX
        left; left; right
        refine ⟨isoReflX.applyStick u, ⟨?_, ?_, ?_⟩, ?_⟩
        · rw [← stage_refl_inv true false n]; exact mem_image_of_mem _ hu
        · simp [isoReflX, isoRefl, Iso.applyStick, Iso.applyPt]; omega
        · simp [isoReflX, isoRefl, Iso.applyStick, Iso.applyPt]; omega
        · rcases u with ⟨⟨x, y⟩, b⟩; simp [isoReflX, isoRefl, Iso.applyStick, Iso.applyPt]
      · -- x > 0, y < 0: reflY
        left; right
        refine ⟨isoReflY.applyStick u, ⟨?_, ?_, ?_⟩, ?_⟩
        · rw [← stage_refl_inv false true n]; exact mem_image_of_mem _ hu
        · simp [isoReflY, isoRefl, Iso.applyStick, Iso.applyPt]; omega
        · simp [isoReflY, isoRefl, Iso.applyStick, Iso.applyPt]; omega
        · rcases u with ⟨⟨x, y⟩, b⟩; simp [isoReflY, isoRefl, Iso.applyStick, Iso.applyPt]
      · -- x > 0, y > 0: Q n
        left; left; left; right
        exact ⟨hu, hx, hy⟩
  · rintro ((((hsp | ⟨hu, _, _⟩) | ⟨v, ⟨hv, _, _⟩, rfl⟩) | ⟨v, ⟨hv, _, _⟩, rfl⟩) | ⟨v, ⟨hv, _, _⟩, rfl⟩)
    · exact spine_subset_stage hn hsp
    · exact hu
    · rw [← stage_refl_inv true false n]; exact mem_image_of_mem _ hv
    · rw [← stage_refl_inv false true n]; exact mem_image_of_mem _ hv
    · rw [← stage_refl_inv true true n]; exact mem_image_of_mem _ hv

/-! ## Section 3: Exact quadrant recursion via QuadInv -/

def isoT2 (t : ℤ) : Iso := ⟨false, false, false, (t, t)⟩
def isoT3 (t : ℤ) : Iso := ⟨false, true, false, (t, t)⟩
def isoT4 (t : ℤ) : Iso := ⟨true, false, true, (t - 1, t)⟩

lemma Q_mono {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) : Q n₁ ⊆ Q n₂ :=
  Finset.filter_subset_filter _ (stage_mono h)

lemma mem_Q_iff {n : ℕ} {u : Stick} : u ∈ Q n ↔ u ∈ stage n ∧ 0 < u.1.1 ∧ 0 < u.1.2 := by
  simp [Q]

lemma stage_succ_eq_next {n : ℕ} (hn : 1 ≤ n) : stage (n + 1) = next (stage n) := by
  cases n with
  | zero => omega
  | succ k => rfl

lemma mem_occupied_mirror4_pos {q : Finset Stick} (hq : ∀ u ∈ q, 0 < u.1.1 ∧ 0 < u.1.2)
    {v : Stick} (hv : v ∈ mirror4 q) {p : Pt} (hx : 0 < p.1) (hy : 0 < p.2)
    (hp : p ∈ occupied v) :
    v ∈ q ∨ (v = ((0, 1), true) ∧ p = (1, 1)) := by
  rcases p with ⟨px, py⟩
  dsimp only at hx hy
  simp only [mirror4, mem_union, mem_image] at hv
  rcases hv with (((hsp | hvq) | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩
  · simp only [spine, mem_insert, mem_singleton] at hsp
    rcases hsp with rfl | rfl | rfl
    · rw [mem_occupied_iff, mem_ends_iff] at hp; simp at hp; omega
    · rw [mem_occupied_iff, mem_ends_iff] at hp; simp at hp
      right; exact ⟨rfl, Prod.ext (by omega) (by omega)⟩
    · rw [mem_occupied_iff, mem_ends_iff] at hp; simp at hp; omega
  · exact Or.inl hvq
  · have hu' := hq u hu
    rw [mem_occupied_iff, mem_ends_iff] at hp
    rcases u with ⟨⟨ux, uy⟩, _ | _⟩ <;>
      simp [isoReflX, isoRefl, Iso.applyStick, Iso.applyPt] at hp hu' <;> omega
  · have hu' := hq u hu
    rw [mem_occupied_iff, mem_ends_iff] at hp
    rcases u with ⟨⟨ux, uy⟩, _ | _⟩ <;>
      simp [isoReflY, isoRefl, Iso.applyStick, Iso.applyPt] at hp hu' <;> omega
  · have hu' := hq u hu
    rw [mem_occupied_iff, mem_ends_iff] at hp
    rcases u with ⟨⟨ux, uy⟩, _ | _⟩ <;>
      simp [isoReflXY, isoRefl, Iso.applyStick, Iso.applyPt] at hp hu' <;> omega

structure QuadInv (m : ℕ) : Prop where
  bounds : ∀ n, 2 ≤ n → n ≤ 2 ^ (m + 2) → ∀ u ∈ Q n,
    1 ≤ u.1.1 ∧ u.1.1 ≤ (2 : ℤ) ^ (m + 1) - 1 ∧
    1 ≤ u.1.2 ∧ u.1.2 ≤ (2 : ℤ) ^ (m + 1) ∧
    (u.2 = false → u.1.2 ≤ (2 : ℤ) ^ (m + 1) - 1) ∧
    (u.1.1 = (2 : ℤ) ^ (m + 1) - 1 ∧ u.2 = true → u.1.2 = (2 : ℤ) ^ (m + 1))
  corner_iff : ∀ n, 2 ≤ n → n ≤ 2 ^ (m + 2) →
    ((((2 : ℤ) ^ (m + 1) - 1, (2 : ℤ) ^ (m + 1)), true) ∈ Q n ↔ n = 2 ^ (m + 2))
  touch_y0 : ∀ n, 2 ≤ n → n ≤ 2 ^ (m + 2) → ∀ x : ℤ,
    (∃ u ∈ Q n, (x, 0) ∈ occupied u) ↔
      ∃ r : ℕ, 1 ≤ r ∧ r ≤ m + 1 ∧ x = (2 : ℤ) ^ r - 1 ∧ 2 ^ (r + 1) - 1 ≤ n
  touch_x0 : ∀ n, 2 ≤ n → n ≤ 2 ^ (m + 2) → ∀ y : ℤ,
    (∃ u ∈ Q n, (0, y) ∈ occupied u) ↔
      ∃ r : ℕ, 1 ≤ r ∧ r ≤ m + 1 ∧ y = (2 : ℤ) ^ r ∧ 2 ^ (r + 1) ≤ n
  top_wall : ∀ x : ℤ, 0 ≤ x → x < (2 : ℤ) ^ (m + 1) →
    ((x, (2 : ℤ) ^ (m + 1)), true) ∈ walls (Q (2 ^ (m + 2)))
  right_wall : ∀ y : ℤ, 0 ≤ y → y < (2 : ℤ) ^ (m + 1) →
    (((2 : ℤ) ^ (m + 1) - 1, y), false) ∈ walls (Q (2 ^ (m + 2)))
  step_next :
    Q (2 ^ (m + 2) + 1) = insert (((2 : ℤ) ^ (m + 1), (2 : ℤ) ^ (m + 1)), false) (Q (2 ^ (m + 2)))

lemma Q_two : Q 2 = ∅ := by decide
lemma Q_three : Q 3 = {((1, 1), false)} := by decide
lemma Q_four : Q 4 = {((1, 1), false), ((1, 2), true)} := by decide
lemma Q_five : Q 5 = {((1, 1), false), ((1, 2), true), ((2, 2), false)} := by decide

lemma quadInv_zero : QuadInv 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn1 hn2 u hu
    have : n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases this with rfl | rfl | rfl
    · rw [Q_two] at hu; simp at hu
    · rw [Q_three] at hu; simp at hu; subst hu; norm_num
    · rw [Q_four] at hu; simp at hu; rcases hu with rfl | rfl <;> norm_num
  · intro n hn1 hn2
    have : n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases this with rfl | rfl | rfl
    · simp [Q_two]
    · simp [Q_three]
    · simp [Q_four]
  · intro n hn1 hn2 x
    have : n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases this with rfl | rfl | rfl
    · simp only [Q_two, notMem_empty, false_and, exists_false, false_iff]
      rintro ⟨r, hr1, hr2, _, hle⟩
      have : r = 1 := by omega
      subst this; norm_num at hle
    · simp only [Q_three, mem_singleton, exists_eq_left, mem_occupied_iff, mem_ends_iff]
      constructor
      · intro hx
        simp at hx
        exact ⟨1, le_refl 1, le_refl 1, by omega, by norm_num⟩
      · rintro ⟨r, hr1, hr2, hx, _⟩
        have : r = 1 := by omega
        subst this; simp [hx]
    · simp only [Q_four, mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left,
        mem_occupied_iff, mem_ends_iff]
      constructor
      · intro hx
        simp at hx
        exact ⟨1, le_refl 1, le_refl 1, by omega, by norm_num⟩
      · rintro ⟨r, hr1, hr2, hx, _⟩
        have : r = 1 := by omega
        subst this; left; simp [hx]
  · intro n hn1 hn2 y
    have : n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases this with rfl | rfl | rfl
    · simp only [Q_two, notMem_empty, false_and, exists_false, false_iff]
      rintro ⟨r, hr1, hr2, _, hle⟩
      have : r = 1 := by omega
      subst this; norm_num at hle
    · simp only [Q_three, mem_singleton, exists_eq_left, mem_occupied_iff, mem_ends_iff]
      constructor
      · intro hy; simp at hy
      · rintro ⟨r, hr1, hr2, _, hle⟩
        have : r = 1 := by omega
        subst this; norm_num at hle
    · simp only [Q_four, mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left,
        mem_occupied_iff, mem_ends_iff]
      constructor
      · intro hy
        simp at hy
        exact ⟨1, le_refl 1, le_refl 1, by omega, by norm_num⟩
      · rintro ⟨r, hr1, hr2, hy, _⟩
        have : r = 1 := by omega
        subst this; right; simp [hy]
  · intro x hx0 hx1
    have : x = 0 ∨ x = 1 := by omega
    rcases this with rfl | rfl <;> (rw [show (2 ^ (0 + 2) : ℕ) = 4 by norm_num, Q_four]; decide)
  · intro y hy0 hy1
    have : y = 0 ∨ y = 1 := by omega
    rcases this with rfl | rfl <;> (rw [show (2 ^ (0 + 2) : ℕ) = 4 by norm_num, Q_four]; decide)
  · rw [show (2 ^ (0 + 2) + 1 : ℕ) = 5 by norm_num, show (2 ^ (0 + 2) : ℕ) = 4 by norm_num,
      Q_five, Q_four]
    decide

def QRec (m j : ℕ) : Finset Stick :=
  Q (2 ^ (m + 2)) ∪
    {(((2 : ℤ) ^ (m + 1), (2 : ℤ) ^ (m + 1)), false),
     (((2 : ℤ) ^ (m + 1), (2 : ℤ) ^ (m + 1) + 1), true)} ∪
    (Q j).image (isoT2 ((2 : ℤ) ^ (m + 1))).applyStick ∪
    (Q j).image (isoT3 ((2 : ℤ) ^ (m + 1))).applyStick ∪
    (Q (min (j + 1) (2 ^ (m + 2)))).image (isoT4 ((2 : ℤ) ^ (m + 1))).applyStick

lemma two_pow_ge_two (m : ℕ) : (2 : ℤ) ≤ (2 : ℤ) ^ (m + 1) := by
  have : (2 : ℤ) ^ 1 ≤ (2 : ℤ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  simpa using this

lemma two_pow_nat_ge_four (m : ℕ) : 4 ≤ 2 ^ (m + 2) := by
  have : 2 ^ 2 ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  simpa using this

lemma occupied_Q_bounds {m n : ℕ} (hm : QuadInv m) (hn1 : 2 ≤ n) (hn2 : n ≤ 2 ^ (m + 2))
    {u : Stick} (hu : u ∈ Q n) {p : Pt} (hp : p ∈ occupied u) :
    0 ≤ p.1 ∧ p.1 ≤ (2 : ℤ) ^ (m + 1) ∧ 0 ≤ p.2 ∧ p.2 ≤ (2 : ℤ) ^ (m + 1) ∧
    (p.1 = (2 : ℤ) ^ (m + 1) →
      u = (((2 : ℤ) ^ (m + 1) - 1, (2 : ℤ) ^ (m + 1)), true) ∧
      p = ((2 : ℤ) ^ (m + 1), (2 : ℤ) ^ (m + 1))) := by
  have hb := hm.bounds n hn1 hn2 u hu
  rw [mem_occupied_iff, mem_ends_iff] at hp
  rcases u with ⟨⟨ux, uy⟩, _ | _⟩
  · rcases p with ⟨px, py⟩
    have huy : uy ≤ (2 : ℤ) ^ (m + 1) - 1 := hb.2.2.2.2.1 rfl
    simp only [Bool.false_eq_true, false_and, false_or, true_and, Prod.mk.injEq] at hp hb ⊢
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    intro h; omega
  · rcases p with ⟨px, py⟩
    simp only [true_and, Bool.true_eq_false, false_and, or_false, Prod.mk.injEq] at hp hb ⊢
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    intro h
    have hux : ux = (2 : ℤ) ^ (m + 1) - 1 := by omega
    have huy : uy = (2 : ℤ) ^ (m + 1) := hb.2.2.2.2.2 ⟨hux, trivial⟩
    exact ⟨⟨⟨hux, huy⟩, trivial⟩, ⟨h, by omega⟩⟩

lemma mem_Q_stage_pos {n : ℕ} (hn : 2 ≤ n) {v : Stick} (hv : v ∈ stage n) {p : Pt}
    (hx : 0 < p.1) (hy : 0 < p.2) (hp : p ∈ occupied v) :
    v ∈ Q n ∨ (v = ((0, 1), true) ∧ p = (1, 1)) := by
  rw [stage_eq_mirror4 hn] at hv
  exact mem_occupied_mirror4_pos (fun u hu => ⟨(mem_Q_iff.1 hu).2.1, (mem_Q_iff.1 hu).2.2⟩) hv hx hy hp

lemma mem_stage_of_QRec_T2 {m j : ℕ} (hm : QuadInv m) (hj1 : 2 ≤ j) (hj2 : j ≤ 2 ^ (m + 2))
    (hQ : Q (2 ^ (m + 2) + j) = QRec m j)
    {p : Pt} (hpx : 0 < p.1) (hpy : 0 < p.2) :
    (∀ w ∈ stage (2 ^ (m + 2) + j), (isoT2 ((2 : ℤ) ^ (m + 1))).applyPt p ∈ occupied w →
      ∃ w0 ∈ stage j, w = (isoT2 ((2 : ℤ) ^ (m + 1))).applyStick w0) ∧
    (∀ w0 ∈ stage j, p ∈ occupied w0 →
      (isoT2 ((2 : ℤ) ^ (m + 1))).applyStick w0 ∈ stage (2 ^ (m + 2) + j)) := by
  set t : ℤ := (2 : ℤ) ^ (m + 1)
  set N : ℕ := 2 ^ (m + 2)
  have ht2 : 2 ≤ t := two_pow_ge_two m
  have hN4 : 4 ≤ N := two_pow_nat_ge_four m
  constructor
  · intro w hw hocc
    have hp' : 0 < ((isoT2 t).applyPt p).1 ∧ 0 < ((isoT2 t).applyPt p).2 := by
      rcases p with ⟨px, py⟩; simp [isoT2, Iso.applyPt]; omega
    have hwQ := mem_Q_stage_pos (by omega) hw hp'.1 hp'.2 hocc
    rcases hwQ with hwQ | ⟨rfl, hp11⟩
    · rw [hQ] at hwQ
      simp only [QRec, mem_union, mem_insert, mem_singleton, mem_image] at hwQ
      rcases hwQ with ((((hQN | rfl | rfl) | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩)
      · have hb := occupied_Q_bounds hm (by omega) (le_refl N) hQN hocc
        rcases p with ⟨px, py⟩; simp [isoT2, Iso.applyPt] at hb; omega
      · rw [mem_occupied_iff, mem_ends_iff] at hocc
        rcases p with ⟨px, py⟩; simp [isoT2, Iso.applyPt] at hocc; omega
      · refine ⟨((0, 1), true), spine_subset_stage hj1 (by decide), ?_⟩
        simp [isoT2, Iso.applyStick, Iso.applyPt, t]
      · exact ⟨u, (mem_Q_iff.1 hu).1, rfl⟩
      · have hocc' : (isoT3 t).inv.applyPt ((isoT2 t).applyPt p) ∈ occupied u := by
          rw [← (isoT3 t).applyPt_mem_occupied_iff, (isoT3 t).applyPt_inv_right]
          exact hocc
        have hb := occupied_Q_bounds hm hj1 hj2 hu hocc'
        rcases p with ⟨px, py⟩; simp [isoT2, isoT3, Iso.inv, Iso.applyPt] at hb; omega
      · have hocc' : (isoT4 t).inv.applyPt ((isoT2 t).applyPt p) ∈ occupied u := by
          rw [← (isoT4 t).applyPt_mem_occupied_iff, (isoT4 t).applyPt_inv_right]
          exact hocc
        have hb := occupied_Q_bounds hm (by omega) (Nat.min_le_right _ _) hu hocc'
        rcases p with ⟨px, py⟩; simp [isoT2, isoT4, Iso.inv, Iso.applyPt] at hb; omega
    · rcases p with ⟨px, py⟩; simp [isoT2, Iso.applyPt] at hp11; omega
  · intro w0 hw0 hocc
    rcases mem_Q_stage_pos hj1 hw0 hpx hpy hocc with hw0Q | ⟨rfl, _⟩
    · apply (mem_Q_iff.1 _).1
      rw [hQ]; simp only [QRec, mem_union, mem_image]
      left; left; right; exact ⟨w0, hw0Q, rfl⟩
    · apply (mem_Q_iff.1 _).1
      rw [hQ]; simp only [QRec, mem_union, mem_insert, mem_singleton]
      left; left; left; right; right
      simp [isoT2, Iso.applyStick, Iso.applyPt, t]

lemma mem_stage_of_QRec_T3 {m j : ℕ} (hm : QuadInv m) (hj1 : 2 ≤ j) (hj2 : j ≤ 2 ^ (m + 2))
    (hQ : Q (2 ^ (m + 2) + j) = QRec m j)
    {p : Pt} (hpx : 0 < p.1) (hpx' : p.1 ≤ (2 : ℤ) ^ (m + 1) - 1) (hpy : 0 < p.2) :
    (∀ w ∈ stage (2 ^ (m + 2) + j), (isoT3 ((2 : ℤ) ^ (m + 1))).applyPt p ∈ occupied w →
      ∃ w0 ∈ stage j, w = (isoT3 ((2 : ℤ) ^ (m + 1))).applyStick w0) ∧
    (∀ w0 ∈ stage j, p ∈ occupied w0 →
      (isoT3 ((2 : ℤ) ^ (m + 1))).applyStick w0 ∈ stage (2 ^ (m + 2) + j)) := by
  set t : ℤ := (2 : ℤ) ^ (m + 1)
  set N : ℕ := 2 ^ (m + 2)
  have ht2 : 2 ≤ t := two_pow_ge_two m
  have hN4 : 4 ≤ N := two_pow_nat_ge_four m
  constructor
  · intro w hw hocc
    have hp' : 0 < ((isoT3 t).applyPt p).1 ∧ 0 < ((isoT3 t).applyPt p).2 := by
      rcases p with ⟨px, py⟩; simp [isoT3, Iso.applyPt]; omega
    have hwQ := mem_Q_stage_pos (by omega) hw hp'.1 hp'.2 hocc
    rcases hwQ with hwQ | ⟨rfl, hp11⟩
    · rw [hQ] at hwQ
      simp only [QRec, mem_union, mem_insert, mem_singleton, mem_image] at hwQ
      rcases hwQ with ((((hQN | rfl | rfl) | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩)
      · have hb := occupied_Q_bounds hm (by omega) (le_refl N) hQN hocc
        rcases p with ⟨px, py⟩; simp [isoT3, Iso.applyPt] at hb; omega
      · rw [mem_occupied_iff, mem_ends_iff] at hocc
        rcases p with ⟨px, py⟩; simp [isoT3, Iso.applyPt] at hocc; omega
      · refine ⟨((0, 1), true), spine_subset_stage hj1 (by decide), ?_⟩
        simp [isoT3, Iso.applyStick, Iso.applyPt, t]
      · have hocc' : (isoT2 t).inv.applyPt ((isoT3 t).applyPt p) ∈ occupied u := by
          rw [← (isoT2 t).applyPt_mem_occupied_iff, (isoT2 t).applyPt_inv_right]
          exact hocc
        have hb := occupied_Q_bounds hm hj1 hj2 hu hocc'
        rcases p with ⟨px, py⟩; simp [isoT2, isoT3, Iso.inv, Iso.applyPt] at hb; omega
      · exact ⟨u, (mem_Q_iff.1 hu).1, rfl⟩
      · have hocc' : (isoT4 t).inv.applyPt ((isoT3 t).applyPt p) ∈ occupied u := by
          rw [← (isoT4 t).applyPt_mem_occupied_iff, (isoT4 t).applyPt_inv_right]
          exact hocc
        have hb := occupied_Q_bounds hm (by omega) (Nat.min_le_right _ _) hu hocc'
        rcases p with ⟨px, py⟩; simp [isoT3, isoT4, Iso.inv, Iso.applyPt] at hb; omega
    · rcases p with ⟨px, py⟩; simp [isoT3, Iso.applyPt] at hp11; omega
  · intro w0 hw0 hocc
    rcases mem_Q_stage_pos hj1 hw0 hpx hpy hocc with hw0Q | ⟨rfl, _⟩
    · apply (mem_Q_iff.1 _).1
      rw [hQ]; simp only [QRec, mem_union, mem_image]
      left; right; exact ⟨w0, hw0Q, rfl⟩
    · apply (mem_Q_iff.1 _).1
      rw [hQ]; simp only [QRec, mem_union, mem_insert, mem_singleton]
      left; left; left; right; right
      simp [isoT3, Iso.applyStick, Iso.applyPt, t]

lemma mem_stage_of_QRec_T4 {m j : ℕ} (hm : QuadInv m) (hj1 : 2 ≤ j) (hj2 : j ≤ 2 ^ (m + 2))
    (hQ : Q (2 ^ (m + 2) + j) = QRec m j)
    {p : Pt} (hpx : 0 < p.1) (hpx' : p.1 ≤ (2 : ℤ) ^ (m + 1) - 1) (hpy : 0 < p.2) :
    (∀ w ∈ stage (2 ^ (m + 2) + j), (isoT4 ((2 : ℤ) ^ (m + 1))).applyPt p ∈ occupied w →
      ∃ w0 ∈ stage (min (j + 1) (2 ^ (m + 2))), w = (isoT4 ((2 : ℤ) ^ (m + 1))).applyStick w0) ∧
    (∀ w0 ∈ stage (min (j + 1) (2 ^ (m + 2))), p ∈ occupied w0 →
      (isoT4 ((2 : ℤ) ^ (m + 1))).applyStick w0 ∈ stage (2 ^ (m + 2) + j)) := by
  set t : ℤ := (2 : ℤ) ^ (m + 1)
  set N : ℕ := 2 ^ (m + 2)
  have ht2 : 2 ≤ t := two_pow_ge_two m
  have hN4 : 4 ≤ N := two_pow_nat_ge_four m
  constructor
  · intro w hw hocc
    have hp' : 0 < ((isoT4 t).applyPt p).1 ∧ 0 < ((isoT4 t).applyPt p).2 := by
      rcases p with ⟨px, py⟩; simp [isoT4, Iso.applyPt]; omega
    have hwQ := mem_Q_stage_pos (by omega) hw hp'.1 hp'.2 hocc
    rcases hwQ with hwQ | ⟨rfl, hp11⟩
    · rw [hQ] at hwQ
      simp only [QRec, mem_union, mem_insert, mem_singleton, mem_image] at hwQ
      rcases hwQ with ((((hQN | rfl | rfl) | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩)
      · have hb := occupied_Q_bounds hm (by omega) (le_refl N) hQN hocc
        rcases p with ⟨px, py⟩; simp [isoT4, Iso.applyPt] at hb
        have : py = 1 := by omega
        have := hb.2.2.2.2 (by omega)
        omega
      · refine ⟨((0, 1), true), spine_subset_stage (by omega) (by decide), ?_⟩
        simp [isoT4, Iso.applyStick, Iso.applyPt, t]
      · rw [mem_occupied_iff, mem_ends_iff] at hocc
        rcases p with ⟨px, py⟩; simp [isoT4, Iso.applyPt] at hocc; omega
      · have hocc' : (isoT2 t).inv.applyPt ((isoT4 t).applyPt p) ∈ occupied u := by
          rw [← (isoT2 t).applyPt_mem_occupied_iff, (isoT2 t).applyPt_inv_right]
          exact hocc
        have hb := occupied_Q_bounds hm hj1 hj2 hu hocc'
        rcases p with ⟨px, py⟩; simp [isoT2, isoT4, Iso.inv, Iso.applyPt] at hb; omega
      · have hocc' : (isoT3 t).inv.applyPt ((isoT4 t).applyPt p) ∈ occupied u := by
          rw [← (isoT3 t).applyPt_mem_occupied_iff, (isoT3 t).applyPt_inv_right]
          exact hocc
        have hb := occupied_Q_bounds hm hj1 hj2 hu hocc'
        rcases p with ⟨px, py⟩; simp [isoT3, isoT4, Iso.inv, Iso.applyPt] at hb; omega
      · exact ⟨u, (mem_Q_iff.1 hu).1, rfl⟩
    · rcases p with ⟨px, py⟩; simp [isoT4, Iso.applyPt] at hp11; omega
  · intro w0 hw0 hocc
    rcases mem_Q_stage_pos (by omega) hw0 hpx hpy hocc with hw0Q | ⟨rfl, _⟩
    · apply (mem_Q_iff.1 _).1
      rw [hQ]; simp only [QRec, mem_union, mem_image]
      right; exact ⟨w0, hw0Q, rfl⟩
    · apply (mem_Q_iff.1 _).1
      rw [hQ]; simp only [QRec, mem_union, mem_insert, mem_singleton]
      left; left; left; right; left
      simp [isoT4, Iso.applyStick, Iso.applyPt, t]

lemma local_next_iff {g : Iso} {s₁ s₂ : Finset Stick} {u : Stick}
    (h1 : ∀ w ∈ s₂, g.applyPt u.1 ∈ occupied w → ∃ w0 ∈ s₁, w = g.applyStick w0)
    (h2 : ∀ w0 ∈ s₁, u.1 ∈ occupied w0 → g.applyStick w0 ∈ s₂) :
    g.applyStick u ∈ next s₂ ↔ u ∈ next s₁ := by
  rw [mem_next_iff, mem_next_iff]
  constructor
  · rintro (hm | ⟨v, hv, hEnd, hOr, hFree⟩)
    · obtain ⟨w0, hw0, heq⟩ := h1 (g.applyStick u) hm
        ((mem_occupied_iff _ _).2 (Or.inl rfl))
      have := g.applyStick_injective heq
      subst this; exact Or.inl hw0
    · obtain ⟨v0, hv0, rfl⟩ := h1 v hv ((mem_occupied_iff _ _).2 (Or.inr hEnd))
      refine Or.inr ⟨v0, hv0, (g.applyPt_mem_ends_iff v0 u.1).1 hEnd, ?_, ?_⟩
      · simp only [Iso.applyStick] at hOr
        rcases g with ⟨sw, fx, fy, p⟩; rcases u with ⟨up, ub⟩; rcases v0 with ⟨vp, vb⟩
        cases sw <;> cases ub <;> cases vb <;> simp_all
      · intro w0 hw0 hocc
        rw [mem_erase] at hw0
        have hw2 : g.applyStick w0 ∈ s₂.erase (g.applyStick v0) := by
          rw [mem_erase]
          exact ⟨fun heq => hw0.1 (g.applyStick_injective heq), h2 w0 hw0.2 hocc⟩
        exact hFree (g.applyStick w0) hw2 ((g.applyPt_mem_occupied_iff w0 u.1).2 hocc)
  · rintro (hm | ⟨v0, hv0, hEnd, hOr, hFree⟩)
    · exact Or.inl (h2 u hm ((mem_occupied_iff _ _).2 (Or.inl rfl)))
    · refine Or.inr ⟨g.applyStick v0, h2 v0 hv0 ((mem_occupied_iff _ _).2 (Or.inr hEnd)),
        (g.applyPt_mem_ends_iff v0 u.1).2 hEnd, ?_, ?_⟩
      · simp only [Iso.applyStick]
        rcases g with ⟨sw, fx, fy, p⟩; rcases u with ⟨up, ub⟩; rcases v0 with ⟨vp, vb⟩
        cases sw <;> cases ub <;> cases vb <;> simp_all
      · intro w hw hocc
        rw [mem_erase] at hw
        obtain ⟨w0, hw0, rfl⟩ := h1 w hw.2 hocc
        have hne : w0 ≠ v0 := fun heq => hw.1 (congrArg g.applyStick heq)
        exact hFree w0 (mem_erase.2 ⟨hne, hw0⟩) ((g.applyPt_mem_occupied_iff w0 u.1).1 hocc)

lemma QRec_no_new_seam {m j : ℕ} (hm : QuadInv m) (hj1 : 2 ≤ j) (hj2 : j ≤ 2 ^ (m + 2))
    (hQ : Q (2 ^ (m + 2) + j) = QRec m j)
    {u : Stick} (hu : u ∈ Q (2 ^ (m + 2) + j + 1)) (hnot : u ∉ Q (2 ^ (m + 2) + j)) :
    let t : ℤ := (2 : ℤ) ^ (m + 1)
    (t < u.1.1 ∧ t < u.1.2) ∨
    (1 ≤ u.1.1 ∧ u.1.1 ≤ t - 1 ∧ t < u.1.2) ∨
    (t ≤ u.1.1 ∧ 1 ≤ u.1.2 ∧ u.1.2 ≤ t - 1) := by
  set t : ℤ := (2 : ℤ) ^ (m + 1)
  set N : ℕ := 2 ^ (m + 2)
  have ht2 : 2 ≤ t := two_pow_ge_two m
  have hN4 : 4 ≤ N := two_pow_nat_ge_four m
  have hu_pos : 0 < u.1.1 ∧ 0 < u.1.2 := ⟨(mem_Q_iff.1 hu).2.1, (mem_Q_iff.1 hu).2.2⟩
  have hu_next : u ∈ next (stage (N + j)) := by
    rw [← stage_succ_eq_next (by omega)]; exact (mem_Q_iff.1 hu).1
  rw [mem_next_iff] at hu_next
  rcases hu_next with hmem | ⟨v, hv, hEnd, hOr, hFree⟩
  · exact absurd (mem_Q_iff.2 ⟨hmem, hu_pos.1, hu_pos.2⟩) hnot
  by_contra hreg
  have hcase : (1 ≤ u.1.1 ∧ u.1.1 ≤ t - 1 ∧ 1 ≤ u.1.2 ∧ u.1.2 ≤ t) ∨
      (u.1 = (t, t)) ∨ (u.1 = (t, t + 1)) ∨
      (u.1.1 = t ∧ t + 2 ≤ u.1.2) ∨ (t + 1 ≤ u.1.1 ∧ u.1.2 = t) := by
    rcases u with ⟨⟨ux, uy⟩, ub⟩
    simp only [Prod.mk.injEq] at hreg hu_pos ⊢
    omega
  have hQN_sub : Q N ⊆ stage (N + j) := fun z hz => (mem_Q_iff.1 (Q_mono (by omega) hz)).1
  rcases hcase with ⟨hx1, hx2, hy1, hy2⟩ | hct | hct1 | ⟨hxt, hyt⟩ | ⟨hxt, hyt⟩
  · -- Region 1: 1 <= x <= t-1, 1 <= y <= t
    by_cases hyt' : u.1.2 = t
    · have hL : ((u.1.1 - 1, u.1.2), true) ∈ walls (stage (N + j)) := by
        rw [hyt']; exact walls_mono hQN_sub (hm.top_wall (u.1.1 - 1) (by omega) (by omega))
      have hR : ((u.1.1, u.1.2), true) ∈ walls (stage (N + j)) := by
        rw [hyt']; exact walls_mono hQN_sub (hm.top_wall u.1.1 (by omega) (by omega))
      obtain ⟨w, hw, hocc⟩ := blocked_of_two_walls_horiz hL hR hv hEnd
      exact hFree w hw hocc
    · by_cases hxt' : u.1.1 = t - 1
      · have hD : ((u.1.1, u.1.2 - 1), false) ∈ walls (stage (N + j)) := by
          rw [hxt']; exact walls_mono hQN_sub (hm.right_wall (u.1.2 - 1) (by omega) (by omega))
        have hU : ((u.1.1, u.1.2), false) ∈ walls (stage (N + j)) := by
          rw [hxt']; exact walls_mono hQN_sub (hm.right_wall u.1.2 (by omega) (by omega))
        obtain ⟨w, hw, hocc⟩ := blocked_of_two_walls_vert hD hU hv hEnd
        exact hFree w hw hocc
      · -- Strictly inside: 1 <= x <= t-2, 1 <= y <= t-1; v must be in stage N!
        have hvN : v ∈ stage N := by
          rcases mem_Q_stage_pos (by omega) hv hu_pos.1 hu_pos.2
              ((mem_occupied_iff _ _).2 (Or.inr hEnd)) with hvQ | ⟨rfl, _⟩
          · rw [hQ] at hvQ
            simp only [QRec, mem_union, mem_insert, mem_singleton, mem_image] at hvQ
            rcases hvQ with ((((hQN | rfl | rfl) | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩)
            · exact (mem_Q_iff.1 hQN).1
            · rw [mem_ends_iff] at hEnd; rcases u with ⟨⟨ux, uy⟩, ub⟩; dsimp only at *; simp at hEnd; omega
            · rw [mem_ends_iff] at hEnd; rcases u with ⟨⟨ux, uy⟩, ub⟩; dsimp only at *; simp at hEnd; omega
            · have hocc' : (isoT2 t).inv.applyPt u.1 ∈ occupied z := by
                rw [← (isoT2 t).applyPt_mem_occupied_iff, (isoT2 t).applyPt_inv_right]
                exact (mem_occupied_iff _ _).2 (Or.inr hEnd)
              have hb := occupied_Q_bounds hm hj1 hj2 hz hocc'
              rcases u with ⟨⟨ux, uy⟩, ub⟩; dsimp only at *; simp [isoT2, Iso.inv, Iso.applyPt] at hb; omega
            · have hocc' : (isoT3 t).inv.applyPt u.1 ∈ occupied z := by
                rw [← (isoT3 t).applyPt_mem_occupied_iff, (isoT3 t).applyPt_inv_right]
                exact (mem_occupied_iff _ _).2 (Or.inr hEnd)
              have hb := occupied_Q_bounds hm hj1 hj2 hz hocc'
              rcases u with ⟨⟨ux, uy⟩, ub⟩; dsimp only at *; simp [isoT3, Iso.inv, Iso.applyPt] at hb; omega
            · have hocc' : (isoT4 t).inv.applyPt u.1 ∈ occupied z := by
                rw [← (isoT4 t).applyPt_mem_occupied_iff, (isoT4 t).applyPt_inv_right]
                exact (mem_occupied_iff _ _).2 (Or.inr hEnd)
              have hb := occupied_Q_bounds hm (by omega) (Nat.min_le_right _ _) hz hocc'
              rcases u with ⟨⟨ux, uy⟩, ub⟩; dsimp only at *; simp [isoT4, Iso.inv, Iso.applyPt] at hb; omega
          · exact spine_subset_stage (by omega) (by decide)
        have huN1 : u ∈ Q (N + 1) := by
          rw [mem_Q_iff, stage_succ_eq_next (by omega), mem_next_iff]
          refine ⟨Or.inr ⟨v, hvN, hEnd, hOr, ?_⟩, hu_pos.1, hu_pos.2⟩
          intro w hw
          rw [mem_erase] at hw
          exact hFree w (mem_erase.2 ⟨hw.1, stage_mono (by omega) hw.2⟩)
        exact hnot (Q_mono (by omega) huN1)
  · -- u.1 = (t, t), occupied by center stick ((t, t), false)
    have hmem : ((t, t), false) ∈ stage (N + j) := by
      apply (mem_Q_iff.1 _).1
      rw [hQ]; simp [QRec, t]
    have hne : ((t, t), false) ≠ v := by
      intro heq; subst heq; rw [hct, mem_ends_iff] at hEnd; simp at hEnd; omega
    exact hFree ((t, t), false) (mem_erase.2 ⟨hne, hmem⟩) (by rw [hct, mem_occupied_iff]; left; rfl)
  · -- u.1 = (t, t + 1), occupied by center stick ((t, t + 1), true)
    have hmem : ((t, t + 1), true) ∈ stage (N + j) := by
      apply (mem_Q_iff.1 _).1
      rw [hQ]; simp [QRec, t]
    have hne : ((t, t + 1), true) ≠ v := by
      intro heq; subst heq; rw [hct1, mem_ends_iff] at hEnd; simp at hEnd; omega
    exact hFree ((t, t + 1), true) (mem_erase.2 ⟨hne, hmem⟩) (by rw [hct1, mem_occupied_iff]; left; rfl)
  · -- x = t, y >= t + 2: T2 / T3 symmetry collision
    rcases mem_Q_stage_pos (by omega) hv hu_pos.1 hu_pos.2
        ((mem_occupied_iff _ _).2 (Or.inr hEnd)) with hvQ | ⟨rfl, hp11⟩
    · rw [hQ] at hvQ
      simp only [QRec, mem_union, mem_insert, mem_singleton, mem_image] at hvQ
      rcases hvQ with ((((hQN | rfl | rfl) | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩)
      · have hb := occupied_Q_bounds hm (by omega) (le_refl N) hQN
          ((mem_occupied_iff _ _).2 (Or.inr hEnd))
        omega
      · rw [mem_ends_iff] at hEnd; rcases u with ⟨⟨ux, uy⟩, ub⟩; simp at hEnd hxt hyt; omega
      · rw [mem_ends_iff] at hEnd; rcases u with ⟨⟨ux, uy⟩, ub⟩; simp at hEnd hxt hyt; omega
      · -- v = T2(z), collide with T3(z)!
        have hw : (isoT3 t).applyStick z ∈ stage (N + j) := by
          apply (mem_Q_iff.1 _).1; rw [hQ]; simp only [QRec, mem_union, mem_image]
          left; right; exact ⟨z, hz, rfl⟩
        have hne : (isoT3 t).applyStick z ≠ (isoT2 t).applyStick z := by
          intro heq
          have h1 := congrArg (fun a : Stick => a.1.1) heq
          have hzpos := (mem_Q_iff.1 hz).2.1
          simp [isoT2, isoT3, Iso.applyStick, Iso.applyPt] at h1; omega
        have hocc : u.1 ∈ occupied ((isoT3 t).applyStick z) := by
          have h0 : (isoT2 t).inv.applyPt u.1 ∈ occupied z := by
            rw [← (isoT2 t).applyPt_mem_occupied_iff, (isoT2 t).applyPt_inv_right]
            exact (mem_occupied_iff _ _).2 (Or.inr hEnd)
          have hfix : (isoT3 t).applyPt ((isoT2 t).inv.applyPt u.1) = u.1 := by
            rcases u with ⟨⟨ux, uy⟩, ub⟩
            dsimp only at hxt
            simp [isoT2, isoT3, Iso.inv, Iso.applyPt]; omega
          rw [← hfix, (isoT3 t).applyPt_mem_occupied_iff]; exact h0
        exact hFree _ (mem_erase.2 ⟨hne, hw⟩) hocc
      · -- v = T3(z), collide with T2(z)!
        have hw : (isoT2 t).applyStick z ∈ stage (N + j) := by
          apply (mem_Q_iff.1 _).1; rw [hQ]; simp only [QRec, mem_union, mem_image]
          left; left; right; exact ⟨z, hz, rfl⟩
        have hne : (isoT2 t).applyStick z ≠ (isoT3 t).applyStick z := by
          intro heq
          have h1 := congrArg (fun a : Stick => a.1.1) heq
          have hzpos := (mem_Q_iff.1 hz).2.1
          simp [isoT2, isoT3, Iso.applyStick, Iso.applyPt] at h1; omega
        have hocc : u.1 ∈ occupied ((isoT2 t).applyStick z) := by
          have h0 : (isoT3 t).inv.applyPt u.1 ∈ occupied z := by
            rw [← (isoT3 t).applyPt_mem_occupied_iff, (isoT3 t).applyPt_inv_right]
            exact (mem_occupied_iff _ _).2 (Or.inr hEnd)
          have hfix : (isoT2 t).applyPt ((isoT3 t).inv.applyPt u.1) = u.1 := by
            rcases u with ⟨⟨ux, uy⟩, ub⟩
            dsimp only at hxt
            simp [isoT2, isoT3, Iso.inv, Iso.applyPt]; omega
          rw [← hfix, (isoT2 t).applyPt_mem_occupied_iff]; exact h0
        exact hFree _ (mem_erase.2 ⟨hne, hw⟩) hocc
      · have hocc' : (isoT4 t).inv.applyPt u.1 ∈ occupied z := by
          rw [← (isoT4 t).applyPt_mem_occupied_iff, (isoT4 t).applyPt_inv_right]
          exact (mem_occupied_iff _ _).2 (Or.inr hEnd)
        have hb := occupied_Q_bounds hm (by omega) (Nat.min_le_right _ _) hz hocc'
        rcases u with ⟨⟨ux, uy⟩, ub⟩; simp [isoT4, Iso.inv, Iso.applyPt] at hb hxt hyt; omega
    · rw [hp11] at hxt; dsimp only at hxt; omega
  · -- x >= t + 1, y = t: T2 / T4 collision via touch_y0 and touch_x0!
    rcases mem_Q_stage_pos (by omega) hv hu_pos.1 hu_pos.2
        ((mem_occupied_iff _ _).2 (Or.inr hEnd)) with hvQ | ⟨rfl, hp11⟩
    · rw [hQ] at hvQ
      simp only [QRec, mem_union, mem_insert, mem_singleton, mem_image] at hvQ
      rcases hvQ with ((((hQN | rfl | rfl) | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩)
      · have hb := occupied_Q_bounds hm (by omega) (le_refl N) hQN
          ((mem_occupied_iff _ _).2 (Or.inr hEnd))
        omega
      · rw [mem_ends_iff] at hEnd; rcases u with ⟨⟨ux, uy⟩, ub⟩; simp at hEnd hxt hyt; omega
      · rw [mem_ends_iff] at hEnd; rcases u with ⟨⟨ux, uy⟩, ub⟩; simp at hEnd hxt hyt; omega
      · -- v = T2(z) occupies (ux, t), so z occupies (ux - t, 0)
        have hzocc : (u.1.1 - t, 0) ∈ occupied z := by
          have h0 : (isoT2 t).inv.applyPt u.1 ∈ occupied z := by
            rw [← (isoT2 t).applyPt_mem_occupied_iff, (isoT2 t).applyPt_inv_right]
            exact (mem_occupied_iff _ _).2 (Or.inr hEnd)
          convert h0 using 1
          rcases u with ⟨⟨ux, uy⟩, ub⟩
          dsimp only at hyt ⊢
          simp [isoT2, Iso.inv, Iso.applyPt]; omega
        obtain ⟨r, hr1, hr2, hrx, hrle⟩ := (hm.touch_y0 j hj1 hj2 (u.1.1 - t)).1 ⟨z, hz, hzocc⟩
        have hrle' : 2 ^ (r + 1) ≤ min (j + 1) N := by
          have hpow : 2 ^ (r + 1) ≤ N := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        obtain ⟨z', hz', hz'occ⟩ :=
          (hm.touch_x0 (min (j + 1) N) (by omega) (Nat.min_le_right _ _) (u.1.1 - t + 1)).2
            ⟨r, hr1, hr2, by omega, hrle'⟩
        have hw : (isoT4 t).applyStick z' ∈ stage (N + j) := by
          apply (mem_Q_iff.1 _).1; rw [hQ]; simp only [QRec, mem_union, mem_image]
          right; exact ⟨z', hz', rfl⟩
        have hne : (isoT4 t).applyStick z' ≠ (isoT2 t).applyStick z := by
          intro heq
          have h1 := congrArg (fun a : Stick => a.1.2) heq
          have hzpos := (mem_Q_iff.1 hz).2.2
          have hz'pos := (mem_Q_iff.1 hz').2.1
          simp [isoT2, isoT4, Iso.applyStick, Iso.applyPt] at h1; omega
        have hocc : u.1 ∈ occupied ((isoT4 t).applyStick z') := by
          have heq : (isoT4 t).applyPt (0, u.1.1 - t + 1) = u.1 := by
            rcases u with ⟨⟨ux, uy⟩, ub⟩
            dsimp only at hyt ⊢
            simp [isoT4, Iso.applyPt]; omega
          rw [← heq, (isoT4 t).applyPt_mem_occupied_iff]; exact hz'occ
        exact hFree _ (mem_erase.2 ⟨hne, hw⟩) hocc
      · have hocc' : (isoT3 t).inv.applyPt u.1 ∈ occupied z := by
          rw [← (isoT3 t).applyPt_mem_occupied_iff, (isoT3 t).applyPt_inv_right]
          exact (mem_occupied_iff _ _).2 (Or.inr hEnd)
        have hb := occupied_Q_bounds hm hj1 hj2 hz hocc'
        rcases u with ⟨⟨ux, uy⟩, ub⟩; simp [isoT3, Iso.inv, Iso.applyPt] at hb hxt hyt; omega
      · -- v = T4(z) occupies (ux, t), so z occupies (0, ux - t + 1)
        have hzocc : (0, u.1.1 - t + 1) ∈ occupied z := by
          have h0 : (isoT4 t).inv.applyPt u.1 ∈ occupied z := by
            rw [← (isoT4 t).applyPt_mem_occupied_iff, (isoT4 t).applyPt_inv_right]
            exact (mem_occupied_iff _ _).2 (Or.inr hEnd)
          convert h0 using 1
          rcases u with ⟨⟨ux, uy⟩, ub⟩
          dsimp only at hyt ⊢
          simp [isoT4, Iso.inv, Iso.applyPt]; omega
        obtain ⟨r, hr1, hr2, hry, hrle⟩ :=
          (hm.touch_x0 (min (j + 1) N) (by omega) (Nat.min_le_right _ _) (u.1.1 - t + 1)).1
            ⟨z, hz, hzocc⟩
        have hrle' : 2 ^ (r + 1) - 1 ≤ j := by
          have : 2 ^ (r + 1) ≤ j + 1 := le_trans hrle (Nat.min_le_left _ _)
          omega
        obtain ⟨z', hz', hz'occ⟩ :=
          (hm.touch_y0 j hj1 hj2 (u.1.1 - t)).2 ⟨r, hr1, hr2, by omega, hrle'⟩
        have hw : (isoT2 t).applyStick z' ∈ stage (N + j) := by
          apply (mem_Q_iff.1 _).1; rw [hQ]; simp only [QRec, mem_union, mem_image]
          left; left; right; exact ⟨z', hz', rfl⟩
        have hne : (isoT2 t).applyStick z' ≠ (isoT4 t).applyStick z := by
          intro heq
          have h1 := congrArg (fun a : Stick => a.1.2) heq
          have hzpos := (mem_Q_iff.1 hz).2.1
          have hz'pos := (mem_Q_iff.1 hz').2.2
          simp [isoT2, isoT4, Iso.applyStick, Iso.applyPt] at h1; omega
        have hocc : u.1 ∈ occupied ((isoT2 t).applyStick z') := by
          have heq : (isoT2 t).applyPt (u.1.1 - t, 0) = u.1 := by
            rcases u with ⟨⟨ux, uy⟩, ub⟩
            dsimp only at hyt ⊢
            simp [isoT2, Iso.applyPt]; omega
          rw [← heq, (isoT2 t).applyPt_mem_occupied_iff]; exact hz'occ
        exact hFree _ (mem_erase.2 ⟨hne, hw⟩) hocc
    · rw [hp11] at hxt; dsimp only at hxt; omega

lemma Q_add_eq_QRec {m : ℕ} (hm : QuadInv m) :
    ∀ j, 2 ≤ j → j ≤ 2 ^ (m + 2) → Q (2 ^ (m + 2) + j) = QRec m j := by
  set t : ℤ := (2 : ℤ) ^ (m + 1)
  set N : ℕ := 2 ^ (m + 2)
  have ht2 : 2 ≤ t := two_pow_ge_two m
  have hN4 : 4 ≤ N := two_pow_nat_ge_four m
  intro j hj1 hj2
  induction j, hj1 using Nat.le_induction with
  | base =>
    -- j = 2: Q (N + 2) = QRec m 2
    ext u
    have hmin3 : min (2 + 1) (2 ^ (m + 2)) = 3 := Nat.min_eq_left (by omega)
    simp only [QRec, Q_two, image_empty, union_empty, hmin3, Q_three, image_singleton,
      mem_union, mem_insert, mem_singleton]
    have hT4_11 : (isoT4 ((2 : ℤ) ^ (m + 1))).applyStick ((1, 1), false) = ((t, t - 1), true) := by
      simp [isoT4, Iso.applyStick, Iso.applyPt, t]; omega
    rw [hT4_11]
    constructor
    · intro hu
      by_cases h1 : u ∈ Q (N + 1)
      · rw [hm.step_next, mem_insert] at h1
        rcases h1 with rfl | hQN
        · left; right; left; rfl
        · left; left; exact hQN
      · have hu_pos : 0 < u.1.1 ∧ 0 < u.1.2 := ⟨(mem_Q_iff.1 hu).2.1, (mem_Q_iff.1 hu).2.2⟩
        have hu_next : u ∈ next (stage (N + 1)) := by
          rw [← stage_succ_eq_next (by omega)]; exact (mem_Q_iff.1 hu).1
        rw [mem_next_iff] at hu_next
        rcases hu_next with hmem | ⟨v, hv, hEnd, hOr, hFree⟩
        · exact absurd (mem_Q_iff.2 ⟨hmem, hu_pos.1, hu_pos.2⟩) h1
        have hv_not : v ∉ stage N := by
          intro hvN
          have : u ∈ stage (N + 1) := by
            rw [stage_succ_eq_next (by omega), mem_next_iff]
            exact Or.inr ⟨v, hvN, hEnd, hOr,
              fun w hw => hFree w (mem_erase.2 ⟨(mem_erase.1 hw).1,
                stage_mono (by omega) (mem_erase.1 hw).2⟩)⟩
          exact h1 (mem_Q_iff.2 ⟨this, hu_pos.1, hu_pos.2⟩)
        rcases mem_Q_stage_pos (by omega) hv hu_pos.1 hu_pos.2
            ((mem_occupied_iff _ _).2 (Or.inr hEnd)) with hvQ | ⟨rfl, _⟩
        · rw [hm.step_next, mem_insert] at hvQ
          rcases hvQ with rfl | hvQN
          · rw [mem_ends_iff] at hEnd
            rcases u with ⟨⟨ux, uy⟩, ub⟩
            simp at hEnd hOr
            subst hOr
            rcases hEnd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · right; rfl
            · left; right; right; rfl
          · exact absurd (mem_Q_iff.1 hvQN).1 hv_not
        · exact absurd (spine_subset_stage (by omega) (by decide)) hv_not
    · rintro ((hQN | rfl | rfl) | rfl)
      · exact Q_mono (by omega) hQN
      · exact Q_mono (n₁ := N + 1) (by omega) (by rw [hm.step_next]; exact mem_insert_self _ _)
      · rw [mem_Q_iff, stage_succ_eq_next (by omega), mem_next_iff]
        dsimp only
        refine ⟨Or.inr ⟨((t, t), false),
          (mem_Q_iff.1 (by rw [hm.step_next]; exact mem_insert_self _ _)).1,
          by simp [mem_ends_iff, t], rfl, ?_⟩, by omega, by omega⟩
        intro w hw hocc
        rw [mem_erase] at hw
        rcases mem_Q_stage_pos (by omega) hw.2 (by dsimp only; omega) (by dsimp only; omega) hocc with hwQ | ⟨rfl, hp11⟩
        · rw [hm.step_next, mem_insert] at hwQ
          rcases hwQ with rfl | hwQN
          · exact hw.1 rfl
          · have hb := occupied_Q_bounds hm (by omega) (le_refl N) hwQN hocc
            dsimp only at hb; omega
        · simp at hp11
      · rw [mem_Q_iff, stage_succ_eq_next (by omega), mem_next_iff]
        dsimp only
        refine ⟨Or.inr ⟨((t, t), false),
          (mem_Q_iff.1 (by rw [hm.step_next]; exact mem_insert_self _ _)).1,
          by simp [mem_ends_iff, t], rfl, ?_⟩, by omega, by omega⟩
        intro w hw hocc
        rw [mem_erase] at hw
        rcases mem_Q_stage_pos (by omega) hw.2 (by dsimp only; omega) (by dsimp only; omega) hocc with hwQ | ⟨rfl, hp11⟩
        · rw [hm.step_next, mem_insert] at hwQ
          rcases hwQ with rfl | hwQN
          · exact hw.1 rfl
          · have hb := occupied_Q_bounds hm (by omega) (le_refl N) hwQN hocc
            have := hb.2.2.2.2 rfl
            simp at this; omega
        · simp at hp11; omega
  | succ k hk ih =>
    have hkN : k ≤ N := by omega
    have hQ : Q (N + k) = QRec m k := ih hkN
    ext u
    have h_step : N + (k + 1) = N + k + 1 := by omega
    rw [h_step]
    constructor
    · intro hu
      by_cases hmem : u ∈ Q (N + k)
      · rw [hQ] at hmem
        simp only [QRec, mem_union, mem_insert, mem_singleton, mem_image] at hmem ⊢
        rcases hmem with ((((h1 | h2 | h3) | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩)
        · left; left; left; left; exact h1
        · left; left; left; right; left; exact h2
        · left; left; left; right; right; exact h3
        · left; left; right; exact ⟨z, Q_mono (by omega) hz, rfl⟩
        · left; right; exact ⟨z, Q_mono (by omega) hz, rfl⟩
        · right; exact ⟨z, Q_mono (by omega) hz, rfl⟩
      · have hreg := QRec_no_new_seam hm hk hkN hQ hu hmem
        rcases hreg with ⟨hx, hy⟩ | ⟨hx1, hx2, hy⟩ | ⟨hx, hy1, hy2⟩
        · -- T2 region
          obtain ⟨u0, rfl⟩ : ∃ u0, u = (isoT2 t).applyStick u0 :=
            ⟨(isoT2 t).inv.applyStick u, ((isoT2 t).applyStick_inv_right u).symm⟩
          have hu0_pos : 0 < u0.1.1 ∧ 0 < u0.1.2 := by
            rcases u0 with ⟨⟨ux, uy⟩, ub⟩; dsimp only; simp [isoT2, Iso.applyStick, Iso.applyPt] at hx hy; omega
          obtain ⟨h1, h2⟩ := mem_stage_of_QRec_T2 hm hk hkN hQ hu0_pos.1 hu0_pos.2
          have hu0_next : u0 ∈ next (stage k) :=
            (local_next_iff h1 h2).1 (by rw [← stage_succ_eq_next (by omega)]; exact (mem_Q_iff.1 hu).1)
          have hu0_Q : u0 ∈ Q (k + 1) :=
            mem_Q_iff.2 ⟨by rw [stage_succ_eq_next (by omega)]; exact hu0_next, hu0_pos.1, hu0_pos.2⟩
          simp only [QRec, mem_union, mem_image]
          left; left; right; exact ⟨u0, hu0_Q, rfl⟩
        · -- T3 region
          obtain ⟨u0, rfl⟩ : ∃ u0, u = (isoT3 t).applyStick u0 :=
            ⟨(isoT3 t).inv.applyStick u, ((isoT3 t).applyStick_inv_right u).symm⟩
          have hu0_pos : 0 < u0.1.1 ∧ u0.1.1 ≤ t - 1 ∧ 0 < u0.1.2 := by
            rcases u0 with ⟨⟨ux, uy⟩, ub⟩; dsimp only; simp [isoT3, Iso.applyStick, Iso.applyPt] at hx1 hx2 hy; omega
          obtain ⟨h1, h2⟩ := mem_stage_of_QRec_T3 hm hk hkN hQ hu0_pos.1 hu0_pos.2.1 hu0_pos.2.2
          have hu0_next : u0 ∈ next (stage k) :=
            (local_next_iff h1 h2).1 (by rw [← stage_succ_eq_next (by omega)]; exact (mem_Q_iff.1 hu).1)
          have hu0_Q : u0 ∈ Q (k + 1) :=
            mem_Q_iff.2 ⟨by rw [stage_succ_eq_next (by omega)]; exact hu0_next, hu0_pos.1, hu0_pos.2.2⟩
          simp only [QRec, mem_union, mem_image]
          left; right; exact ⟨u0, hu0_Q, rfl⟩
        · -- T4 region
          obtain ⟨u0, rfl⟩ : ∃ u0, u = (isoT4 t).applyStick u0 :=
            ⟨(isoT4 t).inv.applyStick u, ((isoT4 t).applyStick_inv_right u).symm⟩
          have hu0_pos : 0 < u0.1.1 ∧ u0.1.1 ≤ t - 1 ∧ 0 < u0.1.2 := by
            rcases u0 with ⟨⟨ux, uy⟩, ub⟩; dsimp only; simp [isoT4, Iso.applyStick, Iso.applyPt] at hx hy1 hy2; omega
          obtain ⟨h1, h2⟩ := mem_stage_of_QRec_T4 hm hk hkN hQ hu0_pos.1 hu0_pos.2.1 hu0_pos.2.2
          have hu0_next : u0 ∈ next (stage (min (k + 1) N)) :=
            (local_next_iff h1 h2).1 (by rw [← stage_succ_eq_next (by omega)]; exact (mem_Q_iff.1 hu).1)
          have hu0_Q : u0 ∈ Q (min (k + 1) N + 1) :=
            mem_Q_iff.2 ⟨by rw [stage_succ_eq_next (by omega)]; exact hu0_next, hu0_pos.1, hu0_pos.2.2⟩
          have hu0_min : u0 ∈ Q (min (k + 1 + 1) N) := by
            by_cases hlt : k + 1 < N
            · have e1 : min (k + 1) N + 1 = k + 2 := by omega
              have e2 : min (k + 1 + 1) N = k + 2 := by omega
              rwa [e2, ← e1]
            · have e1 : min (k + 1) N = N := by omega
              have e2 : min (k + 1 + 1) N = N := by omega
              rw [e1, hm.step_next, mem_insert] at hu0_Q
              rcases hu0_Q with rfl | hu0N
              · simp at hu0_pos; omega
              · rwa [e2]
          simp only [QRec, mem_union, mem_image]
          right; exact ⟨u0, hu0_min, rfl⟩
    · intro hu
      simp only [QRec, mem_union, mem_insert, mem_singleton, mem_image] at hu
      rcases hu with ((((hQN | rfl | rfl) | ⟨u0, hu0, rfl⟩) | ⟨u0, hu0, rfl⟩) | ⟨u0, hu0, rfl⟩)
      · exact Q_mono (by omega) hQN
      · exact Q_mono (n₁ := N + k) (by omega) (by rw [hQ]; simp only [QRec, mem_union, mem_insert, mem_singleton]; left; left; left; right; left; trivial)
      · exact Q_mono (n₁ := N + k) (by omega) (by rw [hQ]; simp only [QRec, mem_union, mem_insert, mem_singleton]; left; left; left; right; right; trivial)
      · have hu0_pos : 0 < u0.1.1 ∧ 0 < u0.1.2 := ⟨(mem_Q_iff.1 hu0).2.1, (mem_Q_iff.1 hu0).2.2⟩
        obtain ⟨h1, h2⟩ := mem_stage_of_QRec_T2 hm hk hkN hQ hu0_pos.1 hu0_pos.2
        have hmem : (isoT2 t).applyStick u0 ∈ next (stage (N + k)) :=
          (local_next_iff h1 h2).2 (by rw [← stage_succ_eq_next (by omega)]; exact (mem_Q_iff.1 hu0).1)
        refine mem_Q_iff.2 ⟨by rw [stage_succ_eq_next (by omega)]; exact hmem, ?_, ?_⟩
        · rcases u0 with ⟨⟨ux, uy⟩, ub⟩; dsimp only at hu0_pos; simp [isoT2, Iso.applyStick, Iso.applyPt]; omega
        · rcases u0 with ⟨⟨ux, uy⟩, ub⟩; dsimp only at hu0_pos; simp [isoT2, Iso.applyStick, Iso.applyPt]; omega
      · have hb := hm.bounds (k + 1) (by omega) hj2 u0 hu0
        obtain ⟨h1, h2⟩ := mem_stage_of_QRec_T3 hm hk hkN hQ (by omega) hb.2.1 (by omega)
        have hmem : (isoT3 t).applyStick u0 ∈ next (stage (N + k)) :=
          (local_next_iff h1 h2).2 (by rw [← stage_succ_eq_next (by omega)]; exact (mem_Q_iff.1 hu0).1)
        refine mem_Q_iff.2 ⟨by rw [stage_succ_eq_next (by omega)]; exact hmem, ?_, ?_⟩
        · rcases u0 with ⟨⟨ux, uy⟩, ub⟩; dsimp only at hb; simp [isoT3, Iso.applyStick, Iso.applyPt]; omega
        · rcases u0 with ⟨⟨ux, uy⟩, ub⟩; dsimp only at hb; simp [isoT3, Iso.applyStick, Iso.applyPt]; omega
      · have hb := hm.bounds (min (k + 1 + 1) N) (by omega) (Nat.min_le_right _ _) u0 hu0
        obtain ⟨h1, h2⟩ := mem_stage_of_QRec_T4 hm hk hkN hQ (by omega) hb.2.1 (by omega)
        have hu0' : u0 ∈ stage (min (k + 1) N + 1) :=
          stage_mono (by omega) (mem_Q_iff.1 hu0).1
        have hmem : (isoT4 t).applyStick u0 ∈ next (stage (N + k)) :=
          (local_next_iff h1 h2).2 (by rw [← stage_succ_eq_next (by omega)]; exact hu0')
        refine mem_Q_iff.2 ⟨by rw [stage_succ_eq_next (by omega)]; exact hmem, ?_, ?_⟩
        · rcases u0 with ⟨⟨ux, uy⟩, ub⟩; dsimp only at hb; simp [isoT4, Iso.applyStick, Iso.applyPt]; omega
        · rcases u0 with ⟨⟨ux, uy⟩, ub⟩; dsimp only at hb; simp [isoT4, Iso.applyStick, Iso.applyPt]; omega

lemma Q_pow2_succ {m : ℕ} (hm : QuadInv m) :
    Q (2 ^ (m + 3)) = QRec m (2 ^ (m + 2)) := by
  have h : 2 ^ (m + 3) = 2 ^ (m + 2) + 2 ^ (m + 2) := by ring
  rw [h]
  exact Q_add_eq_QRec hm (2 ^ (m + 2)) (by have := two_pow_nat_ge_four m; omega) (le_refl _)

lemma quadInv_succ {m : ℕ} (hm : QuadInv m) : QuadInv (m + 1) := by
  set t : ℤ := (2 : ℤ) ^ (m + 1)
  set N : ℕ := 2 ^ (m + 2)
  have ht2 : 2 ≤ t := two_pow_ge_two m
  have hN4 : 4 ≤ N := two_pow_nat_ge_four m
  have ht2_eq : (2 : ℤ) ^ (m + 1 + 1) = 2 * t := by ring
  have hN2_eq : 2 ^ (m + 1 + 2) = N + N := by ring
  have hQN2 : Q (N + N) = QRec m N := Q_add_eq_QRec hm N (by omega) (le_refl N)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. bounds
    intro n hn1 hn2 u hu
    rw [ht2_eq]
    rw [hN2_eq] at hn2
    by_cases hle : n ≤ N
    · have hb := hm.bounds n hn1 hle u hu
      exact ⟨hb.1, by omega, hb.2.2.1, by omega, fun hf => by have := hb.2.2.2.2.1 hf; omega,
        fun ⟨hx, _⟩ => by omega⟩
    · by_cases hN1 : n = N + 1
      · rw [hN1, hm.step_next, mem_insert] at hu
        rcases hu with rfl | huN
        · dsimp only; refine ⟨by omega, by omega, by omega, by omega, fun _ => by omega, fun ⟨hx, _⟩ => by omega⟩
        · have hb := hm.bounds N (by omega) (le_refl N) u huN
          exact ⟨hb.1, by omega, hb.2.2.1, by omega, fun hf => by have := hb.2.2.2.2.1 hf; omega,
            fun ⟨hx, _⟩ => by omega⟩
      · obtain ⟨j, rfl⟩ : ∃ j, n = N + j := ⟨n - N, by omega⟩
        have hj1 : 2 ≤ j := by omega
        have hj2 : j ≤ N := by omega
        rw [Q_add_eq_QRec hm j hj1 hj2] at hu
        simp only [QRec, mem_union, mem_insert, mem_singleton, mem_image] at hu
        rcases hu with ((((huN | rfl | rfl) | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩)
        · have hb := hm.bounds N (by omega) (le_refl N) u huN
          exact ⟨hb.1, by omega, hb.2.2.1, by omega, fun hf => by have := hb.2.2.2.2.1 hf; omega,
            fun ⟨hx, _⟩ => by omega⟩
        · dsimp only; refine ⟨by omega, by omega, by omega, by omega, fun _ => by omega, fun ⟨hx, _⟩ => by omega⟩
        · dsimp only; refine ⟨by omega, by omega, by omega, by omega, fun h => Bool.noConfusion h, fun ⟨hx, _⟩ => by omega⟩
        · have hb := hm.bounds j hj1 hj2 z hz
          rcases z with ⟨⟨zx, zy⟩, _ | _⟩
          · have hzy := hb.2.2.2.2.1 rfl
            simp [isoT2, Iso.applyStick, Iso.applyPt] at hb ⊢; omega
          · simp [isoT2, Iso.applyStick, Iso.applyPt] at hb ⊢
            refine ⟨by omega, by omega, by omega, by omega, fun hx => ?_⟩
            have := hb.2.2.2.2 (by omega); omega
        · have hb := hm.bounds j hj1 hj2 z hz
          rcases z with ⟨⟨zx, zy⟩, _ | _⟩
          · have hzy := hb.2.2.2.2.1 rfl
            simp [isoT3, Iso.applyStick, Iso.applyPt] at hb ⊢; omega
          · simp [isoT3, Iso.applyStick, Iso.applyPt] at hb ⊢; omega
        · have hb := hm.bounds (min (j + 1) N) (by omega) (Nat.min_le_right _ _) z hz
          rcases z with ⟨⟨zx, zy⟩, _ | _⟩
          · have hzy := hb.2.2.2.2.1 rfl
            simp [isoT4, Iso.applyStick, Iso.applyPt] at hb ⊢; omega
          · simp [isoT4, Iso.applyStick, Iso.applyPt] at hb ⊢; omega
  · -- 2. corner_iff
    intro n hn1 hn2
    rw [hN2_eq] at hn2 ⊢; rw [ht2_eq]
    by_cases hle : n ≤ N
    · constructor
      · intro hu
        have hb := hm.bounds n hn1 hle _ hu; dsimp only at hb; omega
      · intro h; omega
    · by_cases hN1 : n = N + 1
      · rw [hN1, hm.step_next, mem_insert]
        constructor
        · rintro (heq | huN)
          · simp at heq
          · have hb := hm.bounds N (by omega) (le_refl N) _ huN; dsimp only at hb; omega
        · intro h; omega
      · obtain ⟨j, rfl⟩ : ∃ j, n = N + j := ⟨n - N, by omega⟩
        have hj1 : 2 ≤ j := by omega
        have hj2 : j ≤ N := by omega
        rw [Q_add_eq_QRec hm j hj1 hj2]
        simp only [QRec, mem_union, mem_insert, mem_singleton, mem_image]
        constructor
        · rintro ((((huN | heq | heq) | ⟨z, hz, heq⟩) | ⟨z, hz, heq⟩) | ⟨z, hz, heq⟩)
          · have hb := hm.bounds N (by omega) (le_refl N) _ huN; dsimp only at hb; omega
          · simp at heq
          · simp at heq; dsimp only [t] at heq; omega
          · have hz_eq : z = ((t - 1, t), true) := by
              rcases z with ⟨⟨zx, zy⟩, _ | _⟩
              · simp [isoT2, Iso.applyStick, Iso.applyPt] at heq
              · simp [isoT2, Iso.applyStick, Iso.applyPt] at heq ⊢; omega
            rw [hz_eq, hm.corner_iff j hj1 hj2] at hz; omega
          · have hb := hm.bounds j hj1 hj2 z hz
            rcases z with ⟨⟨zx, zy⟩, _ | _⟩
            · simp [isoT3, Iso.applyStick, Iso.applyPt] at heq
            · simp [isoT3, Iso.applyStick, Iso.applyPt] at heq hb; omega
          · have hb := hm.bounds (min (j + 1) N) (by omega) (Nat.min_le_right _ _) z hz
            rcases z with ⟨⟨zx, zy⟩, _ | _⟩
            · simp [isoT4, Iso.applyStick, Iso.applyPt] at heq hb; omega
            · simp [isoT4, Iso.applyStick, Iso.applyPt] at heq
        · intro heq
          have hjN : j = N := by omega
          subst hjN
          left; left; right
          refine ⟨((t - 1, t), true), (hm.corner_iff N (by omega) (le_refl N)).2 rfl, ?_⟩
          simp [isoT2, Iso.applyStick, Iso.applyPt]; omega
  · -- 3. touch_y0
    intro n hn1 hn2 x
    rw [hN2_eq] at hn2
    by_cases hle : n ≤ N
    · rw [hm.touch_y0 n hn1 hle x]
      constructor
      · rintro ⟨r, hr1, hr2, hrx, hrle⟩; exact ⟨r, hr1, by omega, hrx, hrle⟩
      · rintro ⟨r, hr1, hr2, hrx, hrle⟩
        by_cases hrm : r ≤ m + 1
        · exact ⟨r, hr1, hrm, hrx, hrle⟩
        · have hr_eq : r = m + 2 := by omega
          subst hr_eq
          have : 2 ^ (m + 2 + 1) = N + N := by ring
          omega
    · by_cases hN1 : n = N + 1
      · rw [hN1, hm.step_next]
        have hstep_iff : (∃ u ∈ insert ((t, t), false) (Q N), (x, 0) ∈ occupied u) ↔
            (∃ u ∈ Q N, (x, 0) ∈ occupied u) := by
          simp only [mem_insert, exists_eq_or_imp, or_iff_right_iff_imp]
          intro hocc; rw [mem_occupied_iff, mem_ends_iff] at hocc; simp at hocc; omega
        rw [hstep_iff, hm.touch_y0 N (by omega) (le_refl N) x]
        constructor
        · rintro ⟨r, hr1, hr2, hrx, hrle⟩; exact ⟨r, hr1, by omega, hrx, by omega⟩
        · rintro ⟨r, hr1, hr2, hrx, hrle⟩
          by_cases hrm : r ≤ m + 1
          · exact ⟨r, hr1, hrm, hrx, by
              have : 2 ^ (r + 1) ≤ N := Nat.pow_le_pow_right (by norm_num) (by omega)
              omega⟩
          · have hr_eq : r = m + 2 := by omega
            subst hr_eq
            have : 2 ^ (m + 2 + 1) = N + N := by ring
            omega
      · obtain ⟨j, rfl⟩ : ∃ j, n = N + j := ⟨n - N, by omega⟩
        have hj1 : 2 ≤ j := by omega
        have hj2 : j ≤ N := by omega
        rw [Q_add_eq_QRec hm j hj1 hj2]
        constructor
        · rintro ⟨u, hu, hocc⟩
          simp only [QRec, mem_union, mem_insert, mem_singleton, mem_image] at hu
          rcases hu with ((((huN | rfl | rfl) | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩)
          · obtain ⟨r, hr1, hr2, hrx, hrle⟩ := (hm.touch_y0 N (by omega) (le_refl N) x).1 ⟨u, huN, hocc⟩
            exact ⟨r, hr1, by omega, hrx, by omega⟩
          · rw [mem_occupied_iff, mem_ends_iff] at hocc; simp at hocc; omega
          · rw [mem_occupied_iff, mem_ends_iff] at hocc; simp at hocc; omega
          · have hocc' : (isoT2 t).inv.applyPt (x, 0) ∈ occupied z := by
              rw [← (isoT2 t).applyPt_mem_occupied_iff, (isoT2 t).applyPt_inv_right]; exact hocc
            have hb := occupied_Q_bounds hm hj1 hj2 hz hocc'
            simp [isoT2, Iso.inv, Iso.applyPt] at hb; omega
          · have hocc' : (isoT3 t).inv.applyPt (x, 0) ∈ occupied z := by
              rw [← (isoT3 t).applyPt_mem_occupied_iff, (isoT3 t).applyPt_inv_right]; exact hocc
            have hb := occupied_Q_bounds hm hj1 hj2 hz hocc'
            simp [isoT3, Iso.inv, Iso.applyPt] at hb; omega
          · have hocc' : (isoT4 t).inv.applyPt (x, 0) ∈ occupied z := by
              rw [← (isoT4 t).applyPt_mem_occupied_iff, (isoT4 t).applyPt_inv_right]; exact hocc
            have hb := occupied_Q_bounds hm (by omega) (Nat.min_le_right _ _) hz hocc'
            simp [isoT4, Iso.inv, Iso.applyPt] at hb
            obtain ⟨hz_eq, hp_eq⟩ := hb.2.2.2.2 (by omega)
            rw [hz_eq, hm.corner_iff (min (j + 1) N) (by omega) (Nat.min_le_right _ _)] at hz
            refine ⟨m + 2, by omega, le_refl _, ?_, ?_⟩
            · rw [show (2 : ℤ) ^ (m + 2) = 2 * t by ring]; omega
            · rw [show 2 ^ (m + 2 + 1) = N + N by ring]; omega
        · rintro ⟨r, hr1, hr2, hrx, hrle⟩
          by_cases hrm : r ≤ m + 1
          · have hrN : 2 ^ (r + 1) - 1 ≤ N := by
              have : 2 ^ (r + 1) ≤ N := Nat.pow_le_pow_right (by norm_num) (by omega)
              omega
            obtain ⟨u, huN, hocc⟩ := (hm.touch_y0 N (by omega) (le_refl N) x).2 ⟨r, hr1, hrm, hrx, hrN⟩
            exact ⟨u, by simp only [QRec, mem_union]; left; left; left; left; exact huN, hocc⟩
          · have hr_eq : r = m + 2 := by omega
            subst hr_eq
            have hminN : min (j + 1) N = N := by
              rw [show 2 ^ (m + 2 + 1) = N + N by ring] at hrle; omega
            have hcorn : ((t - 1, t), true) ∈ Q (min (j + 1) N) := by
              rw [hminN, hm.corner_iff N (by omega) (le_refl N)]
            refine ⟨(isoT4 t).applyStick ((t - 1, t), true), ?_, ?_⟩
            · simp only [QRec, mem_union, mem_image]; right; exact ⟨_, hcorn, rfl⟩
            · rw [hrx, show (2 : ℤ) ^ (m + 2) = 2 * t by ring]
              rw [mem_occupied_iff, mem_ends_iff]
              simp [isoT4, Iso.applyStick, Iso.applyPt]; omega
  · -- 4. touch_x0
    intro n hn1 hn2 y
    rw [hN2_eq] at hn2
    by_cases hle : n ≤ N
    · rw [hm.touch_x0 n hn1 hle y]
      constructor
      · rintro ⟨r, hr1, hr2, hry, hrle⟩; exact ⟨r, hr1, by omega, hry, hrle⟩
      · rintro ⟨r, hr1, hr2, hry, hrle⟩
        by_cases hrm : r ≤ m + 1
        · exact ⟨r, hr1, hrm, hry, hrle⟩
        · have hr_eq : r = m + 2 := by omega
          subst hr_eq
          have : 2 ^ (m + 2 + 1) = N + N := by ring
          omega
    · by_cases hN1 : n = N + 1
      · rw [hN1, hm.step_next]
        have hstep_iff : (∃ u ∈ insert ((t, t), false) (Q N), (0, y) ∈ occupied u) ↔
            (∃ u ∈ Q N, (0, y) ∈ occupied u) := by
          simp only [mem_insert, exists_eq_or_imp, or_iff_right_iff_imp]
          intro hocc; rw [mem_occupied_iff, mem_ends_iff] at hocc; simp at hocc; omega
        rw [hstep_iff, hm.touch_x0 N (by omega) (le_refl N) y]
        constructor
        · rintro ⟨r, hr1, hr2, hry, hrle⟩; exact ⟨r, hr1, by omega, hry, by omega⟩
        · rintro ⟨r, hr1, hr2, hry, hrle⟩
          by_cases hrm : r ≤ m + 1
          · exact ⟨r, hr1, hrm, hry, Nat.pow_le_pow_right (by norm_num) (by omega)⟩
          · have hr_eq : r = m + 2 := by omega
            subst hr_eq
            have : 2 ^ (m + 2 + 1) = N + N := by ring
            omega
      · obtain ⟨j, rfl⟩ : ∃ j, n = N + j := ⟨n - N, by omega⟩
        have hj1 : 2 ≤ j := by omega
        have hj2 : j ≤ N := by omega
        rw [Q_add_eq_QRec hm j hj1 hj2]
        constructor
        · rintro ⟨u, hu, hocc⟩
          simp only [QRec, mem_union, mem_insert, mem_singleton, mem_image] at hu
          rcases hu with ((((huN | rfl | rfl) | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩)
          · obtain ⟨r, hr1, hr2, hry, hrle⟩ := (hm.touch_x0 N (by omega) (le_refl N) y).1 ⟨u, huN, hocc⟩
            exact ⟨r, hr1, by omega, hry, by omega⟩
          · rw [mem_occupied_iff, mem_ends_iff] at hocc; simp at hocc; omega
          · rw [mem_occupied_iff, mem_ends_iff] at hocc; simp at hocc; omega
          · have hocc' : (isoT2 t).inv.applyPt (0, y) ∈ occupied z := by
              rw [← (isoT2 t).applyPt_mem_occupied_iff, (isoT2 t).applyPt_inv_right]; exact hocc
            have hb := occupied_Q_bounds hm hj1 hj2 hz hocc'
            simp [isoT2, Iso.inv, Iso.applyPt] at hb; omega
          · have hocc' : (isoT3 t).inv.applyPt (0, y) ∈ occupied z := by
              rw [← (isoT3 t).applyPt_mem_occupied_iff, (isoT3 t).applyPt_inv_right]; exact hocc
            have hb := occupied_Q_bounds hm hj1 hj2 hz hocc'
            simp [isoT3, Iso.inv, Iso.applyPt] at hb
            obtain ⟨hz_eq, hp_eq⟩ := hb.2.2.2.2 (by omega)
            rw [hz_eq, hm.corner_iff j hj1 hj2] at hz
            refine ⟨m + 2, by omega, le_refl _, ?_, ?_⟩
            · rw [show (2 : ℤ) ^ (m + 2) = 2 * t by ring]; omega
            · rw [show 2 ^ (m + 2 + 1) = N + N by ring]; omega
          · have hocc' : (isoT4 t).inv.applyPt (0, y) ∈ occupied z := by
              rw [← (isoT4 t).applyPt_mem_occupied_iff, (isoT4 t).applyPt_inv_right]; exact hocc
            have hb := occupied_Q_bounds hm (by omega) (Nat.min_le_right _ _) hz hocc'
            simp [isoT4, Iso.inv, Iso.applyPt] at hb; omega
        · rintro ⟨r, hr1, hr2, hry, hrle⟩
          by_cases hrm : r ≤ m + 1
          · have hrN : 2 ^ (r + 1) ≤ N := Nat.pow_le_pow_right (by norm_num) (by omega)
            obtain ⟨u, huN, hocc⟩ := (hm.touch_x0 N (by omega) (le_refl N) y).2 ⟨r, hr1, hrm, hry, hrN⟩
            exact ⟨u, by simp only [QRec, mem_union]; left; left; left; left; exact huN, hocc⟩
          · have hr_eq : r = m + 2 := by omega
            subst hr_eq
            have hjN : j = N := by
              rw [show 2 ^ (m + 2 + 1) = N + N by ring] at hrle; omega
            subst hjN
            have hcorn : ((t - 1, t), true) ∈ Q N := (hm.corner_iff N (by omega) (le_refl N)).2 rfl
            refine ⟨(isoT3 t).applyStick ((t - 1, t), true), ?_, ?_⟩
            · simp only [QRec, mem_union, mem_image]; left; right; exact ⟨_, hcorn, rfl⟩
            · rw [hry, show (2 : ℤ) ^ (m + 2) = 2 * t by ring]
              rw [mem_occupied_iff, mem_ends_iff]
              simp [isoT3, Iso.applyStick, Iso.applyPt]; omega
  · -- 5. top_wall
    intro x hx0 hx1
    rw [ht2_eq] at hx1 ⊢
    rw [hN2_eq, hQN2]
    by_cases hxt : x < t
    · have hw : ((t - 1 - x, t), true) ∈ walls (Q N) := hm.top_wall (t - 1 - x) (by omega) (by omega)
      have heq : (isoT3 t).applyWall ((t - 1 - x, t), true) = ((x, 2 * t), true) := by
        simp [isoT3, Iso.applyWall, Iso.applyPt]; try omega
      rw [← heq]
      apply walls_mono (show (Q N).image (isoT3 t).applyStick ⊆ QRec m N by
        intro z hz; simp only [QRec, mem_union]; left; right; exact hz)
      rwa [(isoT3 t).applyWall_mem_walls_iff]
    · have hw : ((x - t, t), true) ∈ walls (Q N) := hm.top_wall (x - t) (by omega) (by omega)
      have heq : (isoT2 t).applyWall ((x - t, t), true) = ((x, 2 * t), true) := by
        simp [isoT2, Iso.applyWall, Iso.applyPt]; try omega
      rw [← heq]
      apply walls_mono (show (Q N).image (isoT2 t).applyStick ⊆ QRec m N by
        intro z hz; simp only [QRec, mem_union]; left; left; right; exact hz)
      rwa [(isoT2 t).applyWall_mem_walls_iff]
  · -- 6. right_wall
    intro y hy0 hy1
    rw [ht2_eq] at hy1 ⊢
    rw [hN2_eq, hQN2]
    by_cases hyt : y < t
    · have hw : ((t - 1 - y, t), true) ∈ walls (Q N) := hm.top_wall (t - 1 - y) (by omega) (by omega)
      have heq : (isoT4 t).applyWall ((t - 1 - y, t), true) = ((2 * t - 1, y), false) := by
        simp [isoT4, Iso.applyWall, Iso.applyPt]; try omega
      rw [← heq]
      apply walls_mono (show (Q N).image (isoT4 t).applyStick ⊆ QRec m N by
        intro z hz; simp only [QRec, mem_union]
        right; rwa [show min (N + 1) N = N by omega])
      rwa [(isoT4 t).applyWall_mem_walls_iff]
    · have hw : ((t - 1, y - t), false) ∈ walls (Q N) := hm.right_wall (y - t) (by omega) (by omega)
      have heq : (isoT2 t).applyWall ((t - 1, y - t), false) = ((2 * t - 1, y), false) := by
        simp [isoT2, Iso.applyWall, Iso.applyPt]; try omega
      rw [← heq]
      apply walls_mono (show (Q N).image (isoT2 t).applyStick ⊆ QRec m N by
        intro z hz; simp only [QRec, mem_union]; left; left; right; exact hz)
      rwa [(isoT2 t).applyWall_mem_walls_iff]
  · -- 7. step_next
    rw [ht2_eq, hN2_eq]
    ext u
    rw [mem_insert]
    constructor
    · intro hu
      by_cases hmem : u ∈ Q (N + N)
      · exact Or.inr hmem
      · have hreg := QRec_no_new_seam hm (by omega) (le_refl N) hQN2 hu hmem
        rcases hreg with ⟨hx, hy⟩ | ⟨hx1, hx2, hy⟩ | ⟨hx, hy1, hy2⟩
        · obtain ⟨u0, rfl⟩ : ∃ u0, u = (isoT2 t).applyStick u0 :=
            ⟨(isoT2 t).inv.applyStick u, ((isoT2 t).applyStick_inv_right u).symm⟩
          have hu0_pos : 0 < u0.1.1 ∧ 0 < u0.1.2 := by
            rcases u0 with ⟨⟨ux, uy⟩, ub⟩; dsimp only; simp [isoT2, Iso.applyStick, Iso.applyPt] at hx hy; omega
          obtain ⟨h1, h2⟩ := mem_stage_of_QRec_T2 hm (by omega) (le_refl N) hQN2 hu0_pos.1 hu0_pos.2
          have hu0_Q : u0 ∈ Q (N + 1) :=
            mem_Q_iff.2 ⟨by rw [stage_succ_eq_next (by omega)]
                            exact (local_next_iff h1 h2).1 (by rw [← stage_succ_eq_next (by omega)]; exact (mem_Q_iff.1 hu).1),
                         hu0_pos.1, hu0_pos.2⟩
          rw [hm.step_next, mem_insert] at hu0_Q
          rcases hu0_Q with rfl | hu0N
          · left; simp [isoT2, Iso.applyStick, Iso.applyPt]; omega
          · exact absurd (by rw [hQN2]; simp only [QRec, mem_union, mem_image]; left; left; right; exact ⟨u0, hu0N, rfl⟩) hmem
        · obtain ⟨u0, rfl⟩ : ∃ u0, u = (isoT3 t).applyStick u0 :=
            ⟨(isoT3 t).inv.applyStick u, ((isoT3 t).applyStick_inv_right u).symm⟩
          have hu0_pos : 0 < u0.1.1 ∧ u0.1.1 ≤ t - 1 ∧ 0 < u0.1.2 := by
            rcases u0 with ⟨⟨ux, uy⟩, ub⟩; dsimp only; simp [isoT3, Iso.applyStick, Iso.applyPt] at hx1 hx2 hy; omega
          obtain ⟨h1, h2⟩ := mem_stage_of_QRec_T3 hm (by omega) (le_refl N) hQN2 hu0_pos.1 hu0_pos.2.1 hu0_pos.2.2
          have hu0_Q : u0 ∈ Q (N + 1) :=
            mem_Q_iff.2 ⟨by rw [stage_succ_eq_next (by omega)]
                            exact (local_next_iff h1 h2).1 (by rw [← stage_succ_eq_next (by omega)]; exact (mem_Q_iff.1 hu).1),
                         hu0_pos.1, hu0_pos.2.2⟩
          rw [hm.step_next, mem_insert] at hu0_Q
          rcases hu0_Q with rfl | hu0N
          · simp at hu0_pos; omega
          · exact absurd (by rw [hQN2]; simp only [QRec, mem_union, mem_image]; left; right; exact ⟨u0, hu0N, rfl⟩) hmem
        · obtain ⟨u0, rfl⟩ : ∃ u0, u = (isoT4 t).applyStick u0 :=
            ⟨(isoT4 t).inv.applyStick u, ((isoT4 t).applyStick_inv_right u).symm⟩
          have hu0_pos : 0 < u0.1.1 ∧ u0.1.1 ≤ t - 1 ∧ 0 < u0.1.2 := by
            rcases u0 with ⟨⟨ux, uy⟩, ub⟩; dsimp only; simp [isoT4, Iso.applyStick, Iso.applyPt] at hx hy1 hy2; omega
          obtain ⟨h1, h2⟩ := mem_stage_of_QRec_T4 hm (by omega) (le_refl N) hQN2 hu0_pos.1 hu0_pos.2.1 hu0_pos.2.2
          have hmin : min (N + 1) N = N := by omega
          rw [hmin] at h1 h2
          have hu0_Q : u0 ∈ Q (N + 1) :=
            mem_Q_iff.2 ⟨by rw [stage_succ_eq_next (by omega)]
                            exact (local_next_iff h1 h2).1 (by rw [← stage_succ_eq_next (by omega)]; exact (mem_Q_iff.1 hu).1),
                         hu0_pos.1, hu0_pos.2.2⟩
          rw [hm.step_next, mem_insert] at hu0_Q
          rcases hu0_Q with rfl | hu0N
          · simp at hu0_pos; omega
          · exact absurd (by rw [hQN2]; simp only [QRec, mem_union, mem_image]; right; rw [hmin]; exact ⟨u0, hu0N, rfl⟩) hmem
    · rintro (rfl | huN2)
      · have heq : (isoT2 t).applyStick ((t, t), false) = ((2 * t, 2 * t), false) := by
          simp [isoT2, Iso.applyStick, Iso.applyPt]; omega
        rw [← heq]
        obtain ⟨h1, h2⟩ := mem_stage_of_QRec_T2 hm (by omega) (le_refl N) hQN2 (p := (t, t)) (by omega) (by omega)
        have hmem : (isoT2 t).applyStick ((t, t), false) ∈ next (stage (N + N)) :=
          (local_next_iff h1 h2).2 (by
            rw [← stage_succ_eq_next (by omega)]
            exact (mem_Q_iff.1 (by rw [hm.step_next]; exact mem_insert_self _ _)).1)
        refine mem_Q_iff.2 ⟨by rw [stage_succ_eq_next (by omega)]; exact hmem, ?_, ?_⟩
        · simp [isoT2, Iso.applyStick, Iso.applyPt]; omega
        · simp [isoT2, Iso.applyStick, Iso.applyPt]; omega
      · exact Q_mono (by omega) huN2

lemma quadInv_all : ∀ m, QuadInv m
  | 0 => quadInv_zero
  | m + 1 => quadInv_succ (quadInv_all m)

/-! ## Section 4: Cross decomposition, disjointness, counts, and cell tiling -/

def isoHidden (t : ℤ) : Iso := ⟨false, false, true, (t - 1, t + 1)⟩

def hiddenCross (s : ℕ) (g : Iso) : Finset Box :=
  ((range s).biUnion hiddenLayer).image g.applyBox

def mapGroup (g : Iso) (S : Finset (Finset Box)) : Finset (Finset Box) :=
  S.image fun h => h.image g.applyBox

def q1Crosses : ℕ → Finset (Finset Box)
  | 0 => ∅
  | m + 1 =>
    let t : ℤ := (2 : ℤ) ^ (m + 1)
    insert (hiddenCross (m + 1) (isoHidden t))
      (q1Crosses m ∪
       mapGroup (isoT2 t) (q1Crosses m) ∪
       mapGroup (isoT3 t) (q1Crosses m) ∪
       mapGroup (isoT4 t) (q1Crosses m))

def fullGroups (m : ℕ) : Finset (Finset Box) :=
  insert (central (m + 1))
    (q1Crosses m ∪
     mapGroup isoReflX (q1Crosses m) ∪
     mapGroup isoReflY (q1Crosses m) ∪
     mapGroup isoReflXY (q1Crosses m))

lemma mapGroup_injective (g : Iso) :
    Function.Injective (fun h : Finset Box => h.image g.applyBox) := by
  intro h₁ h₂ heq
  ext b
  have h1 : g.applyBox b ∈ h₁.image g.applyBox ↔ g.applyBox b ∈ h₂.image g.applyBox :=
    iff_of_eq (congrArg (fun s => g.applyBox b ∈ s) heq)
  simpa [mem_image, g.applyBox_injective.eq_iff] using h1

lemma card_mapGroup (g : Iso) (S : Finset (Finset Box)) :
    (mapGroup g S).card = S.card :=
  Finset.card_image_of_injective S (mapGroup_injective g)

lemma card_filter_mapGroup (g : Iso) (S : Finset (Finset Box)) (c : ℕ) :
    ((mapGroup g S).filter fun h => h.card = c).card =
      (S.filter fun h => h.card = c).card := by
  have heq : (mapGroup g S).filter (fun h => h.card = c) =
      mapGroup g (S.filter fun h => h.card = c) := by
    ext h
    simp only [mapGroup, mem_filter, mem_image]
    constructor
    · rintro ⟨⟨h0, hh0, rfl⟩, hcard⟩
      rw [Finset.card_image_of_injective _ g.applyBox_injective] at hcard
      exact ⟨h0, ⟨hh0, hcard⟩, rfl⟩
    · rintro ⟨h0, ⟨hh0, hcard⟩, rfl⟩
      exact ⟨⟨h0, hh0, rfl⟩, by rw [Finset.card_image_of_injective _ g.applyBox_injective]; exact hcard⟩
  rw [heq, card_mapGroup]

lemma centralLayer_card (i : ℕ) : (centralLayer i).card = 4 := by
  have hpos : (1 : ℤ) ≤ (2 : ℤ) ^ i := one_le_pow₀ (by norm_num)
  simp only [centralLayer]
  rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  · simp [Box.mk.injEq]; omega
  · simp [Box.mk.injEq]; omega
  · simp [Box.mk.injEq]; omega

lemma hiddenLayer_card (i : ℕ) : (hiddenLayer i).card = 4 := by
  have hpos : (1 : ℤ) ≤ (2 : ℤ) ^ i := one_le_pow₀ (by norm_num)
  simp only [hiddenLayer]
  rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  · simp [Box.mk.injEq]; omega
  · simp [Box.mk.injEq]
  · simp [Box.mk.injEq]; omega

lemma centralLayer_disjoint {i j : ℕ} (h : i ≠ j) :
    Disjoint (centralLayer i) (centralLayer j) := by
  have hne : (2 : ℤ) ^ i ≠ (2 : ℤ) ^ j := by
    intro heq
    have := (StrictMono.injective (show StrictMono (fun n : ℕ => (2 : ℤ) ^ n) from
      fun a b hab => pow_lt_pow_right₀ (by norm_num) hab)) heq
    exact h this
  have hi : (1 : ℤ) ≤ (2 : ℤ) ^ i := one_le_pow₀ (by norm_num)
  have hj : (1 : ℤ) ≤ (2 : ℤ) ^ j := one_le_pow₀ (by norm_num)
  rw [Finset.disjoint_left]
  intro b hbi hbj
  simp only [centralLayer, mem_insert, mem_singleton] at hbi hbj
  rcases hbi with rfl | rfl | rfl | rfl <;> rcases hbj with h1 | h1 | h1 | h1 <;>
    simp [Box.mk.injEq] at h1 <;> omega

lemma hiddenLayer_disjoint {i j : ℕ} (h : i ≠ j) :
    Disjoint (hiddenLayer i) (hiddenLayer j) := by
  have hne : (2 : ℤ) ^ i ≠ (2 : ℤ) ^ j := by
    intro heq
    have := (StrictMono.injective (show StrictMono (fun n : ℕ => (2 : ℤ) ^ n) from
      fun a b hab => pow_lt_pow_right₀ (by norm_num) hab)) heq
    exact h this
  have hi : (1 : ℤ) ≤ (2 : ℤ) ^ i := one_le_pow₀ (by norm_num)
  have hj : (1 : ℤ) ≤ (2 : ℤ) ^ j := one_le_pow₀ (by norm_num)
  rw [Finset.disjoint_left]
  intro b hbi hbj
  simp only [hiddenLayer, mem_insert, mem_singleton] at hbi hbj
  rcases hbi with rfl | rfl | rfl | rfl <;> rcases hbj with h1 | h1 | h1 | h1 <;>
    simp [Box.mk.injEq] at h1 <;> omega

lemma central_card (s : ℕ) : (central s).card = 4 * s := by
  rw [central, Finset.card_biUnion (fun i _ j _ h => centralLayer_disjoint h)]
  simp [centralLayer_card, mul_comm]

lemma hiddenCross_card (s : ℕ) (g : Iso) : (hiddenCross s g).card = 4 * s := by
  rw [hiddenCross, Finset.card_image_of_injective _ g.applyBox_injective,
    Finset.card_biUnion (fun i _ j _ h => hiddenLayer_disjoint h)]
  simp [hiddenLayer_card, mul_comm]

lemma hiddenCross_isHidden (s : ℕ) (g : Iso) : IsHidden s (hiddenCross s g) :=
  ⟨g.sw, g.fx, g.fy, g.p, rfl⟩

lemma isHidden_image (s : ℕ) (g : Iso) {h : Finset Box} (hh : IsHidden s h) :
    IsHidden s (h.image g.applyBox) := by
  rcases hh with ⟨u, v, w, p, rfl⟩
  let k : Iso := ⟨u, v, w, p⟩
  refine ⟨(g.comp k).sw, (g.comp k).fx, (g.comp k).fy, (g.comp k).p, ?_⟩
  ext b
  simp only [mem_image]
  constructor
  · rintro ⟨_, ⟨b0, hb0, rfl⟩, rfl⟩
    exact ⟨b0, hb0, g.applyBox_comp k b0⟩
  · rintro ⟨b0, hb0, rfl⟩
    exact ⟨k.applyBox b0, ⟨b0, hb0, rfl⟩, (g.applyBox_comp k b0).symm⟩

lemma box_lt_centralLayer {i : ℕ} {b : Box} (hb : b ∈ centralLayer i) :
    b.x₀ < b.x₁ ∧ b.y₀ < b.y₁ := by
  have hi : (1 : ℤ) ≤ (2 : ℤ) ^ i := one_le_pow₀ (by norm_num)
  simp only [centralLayer, mem_insert, mem_singleton] at hb
  rcases hb with rfl | rfl | rfl | rfl <;> dsimp only <;> omega

lemma box_lt_hiddenLayer {i : ℕ} {b : Box} (hb : b ∈ hiddenLayer i) :
    b.x₀ < b.x₁ ∧ b.y₀ < b.y₁ := by
  have hi : (1 : ℤ) ≤ (2 : ℤ) ^ i := one_le_pow₀ (by norm_num)
  simp only [hiddenLayer, mem_insert, mem_singleton] at hb
  rcases hb with rfl | rfl | rfl | rfl <;> dsimp only <;> omega

lemma box_dims_centralLayer {i : ℕ} {b : Box} (hb : b ∈ centralLayer i) :
    (∃ u : ℕ, width b = 2 ^ u) ∧ (∃ v : ℕ, height b = 2 ^ v) ∧
    (∃ w : ℕ, width b * height b = 2 ^ w) ∧ (width b ≤ 2 ∨ height b ≤ 2) := by
  have hi : (1 : ℤ) ≤ (2 : ℤ) ^ i := one_le_pow₀ (by norm_num)
  have h2i : ((2 : ℤ) ^ i).toNat = 2 ^ i := by
    have : ((2 ^ i : ℕ) : ℤ) = (2 : ℤ) ^ i := by push_cast; rfl
    rw [← this, Int.toNat_natCast]
  simp only [centralLayer, mem_insert, mem_singleton] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · have hw : width ⟨-1, 2 ^ i, 1, 2 * 2 ^ i⟩ = 2 ^ 1 := by simp [width]
    have hh : height ⟨-1, 2 ^ i, 1, 2 * 2 ^ i⟩ = 2 ^ i := by
      simp only [height]; rw [show 2 * (2 : ℤ) ^ i - (2 : ℤ) ^ i = (2 : ℤ) ^ i by ring, h2i]
    exact ⟨⟨1, hw⟩, ⟨i, hh⟩, ⟨1 + i, by rw [hw, hh, pow_add]⟩, Or.inl (by omega)⟩
  · have hw : width ⟨-1, -2 * 2 ^ i, 1, -2 ^ i⟩ = 2 ^ 1 := by simp [width]
    have hh : height ⟨-1, -2 * 2 ^ i, 1, -2 ^ i⟩ = 2 ^ i := by
      simp only [height]; rw [show -((2 : ℤ) ^ i) - -2 * (2 : ℤ) ^ i = (2 : ℤ) ^ i by ring, h2i]
    exact ⟨⟨1, hw⟩, ⟨i, hh⟩, ⟨1 + i, by rw [hw, hh, pow_add]⟩, Or.inl (by omega)⟩
  · have hw : width ⟨2 ^ i - 1, -1, 2 * 2 ^ i - 1, 1⟩ = 2 ^ i := by
      simp only [width]; rw [show 2 * (2 : ℤ) ^ i - 1 - ((2 : ℤ) ^ i - 1) = (2 : ℤ) ^ i by ring, h2i]
    have hh : height ⟨2 ^ i - 1, -1, 2 * 2 ^ i - 1, 1⟩ = 2 ^ 1 := by simp [height]
    exact ⟨⟨i, hw⟩, ⟨1, hh⟩, ⟨i + 1, by rw [hw, hh, pow_add]⟩, Or.inr (by omega)⟩
  · have hw : width ⟨1 - 2 * 2 ^ i, -1, 1 - 2 ^ i, 1⟩ = 2 ^ i := by
      simp only [width]; rw [show 1 - (2 : ℤ) ^ i - (1 - 2 * (2 : ℤ) ^ i) = (2 : ℤ) ^ i by ring, h2i]
    have hh : height ⟨1 - 2 * 2 ^ i, -1, 1 - 2 ^ i, 1⟩ = 2 ^ 1 := by simp [height]
    exact ⟨⟨i, hw⟩, ⟨1, hh⟩, ⟨i + 1, by rw [hw, hh, pow_add]⟩, Or.inr (by omega)⟩

lemma box_dims_hiddenLayer {i : ℕ} {b : Box} (hb : b ∈ hiddenLayer i) :
    (∃ u : ℕ, width b = 2 ^ u) ∧ (∃ v : ℕ, height b = 2 ^ v) ∧
    (∃ w : ℕ, width b * height b = 2 ^ w) ∧ (width b ≤ 2 ∨ height b ≤ 2) := by
  have h2i : ((2 : ℤ) ^ i).toNat = 2 ^ i := by
    have : ((2 ^ i : ℕ) : ℤ) = (2 : ℤ) ^ i := by push_cast; rfl
    rw [← this, Int.toNat_natCast]
  simp only [hiddenLayer, mem_insert, mem_singleton] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · have hw : width ⟨2 - 2 * 2 ^ i, 0, 2 - 2 ^ i, 1⟩ = 2 ^ i := by
      simp only [width]; rw [show 2 - (2 : ℤ) ^ i - (2 - 2 * (2 : ℤ) ^ i) = (2 : ℤ) ^ i by ring, h2i]
    have hh : height ⟨2 - 2 * 2 ^ i, 0, 2 - 2 ^ i, 1⟩ = 2 ^ 0 := by simp [height]
    exact ⟨⟨i, hw⟩, ⟨0, hh⟩, ⟨i + 0, by rw [hw, hh, pow_add]⟩, Or.inr (by omega)⟩
  · have hw : width ⟨0, 2 ^ i, 1, 2 * 2 ^ i⟩ = 2 ^ 0 := by simp [width]
    have hh : height ⟨0, 2 ^ i, 1, 2 * 2 ^ i⟩ = 2 ^ i := by
      simp only [height]; rw [show 2 * (2 : ℤ) ^ i - (2 : ℤ) ^ i = (2 : ℤ) ^ i by ring, h2i]
    exact ⟨⟨0, hw⟩, ⟨i, hh⟩, ⟨0 + i, by rw [hw, hh, pow_add]⟩, Or.inl (by omega)⟩
  · have hw : width ⟨0, 1 - 2 * 2 ^ i, 2, 1 - 2 ^ i⟩ = 2 ^ 1 := by simp [width]
    have hh : height ⟨0, 1 - 2 * 2 ^ i, 2, 1 - 2 ^ i⟩ = 2 ^ i := by
      simp only [height]; rw [show 1 - (2 : ℤ) ^ i - (1 - 2 * (2 : ℤ) ^ i) = (2 : ℤ) ^ i by ring, h2i]
    exact ⟨⟨1, hw⟩, ⟨i, hh⟩, ⟨1 + i, by rw [hw, hh, pow_add]⟩, Or.inl (by omega)⟩
  · have hw : width ⟨2 ^ i, 0, 2 * 2 ^ i, 2⟩ = 2 ^ i := by
      simp only [width]; rw [show 2 * (2 : ℤ) ^ i - (2 : ℤ) ^ i = (2 : ℤ) ^ i by ring, h2i]
    have hh : height ⟨2 ^ i, 0, 2 * 2 ^ i, 2⟩ = 2 ^ 1 := by simp [height]
    exact ⟨⟨i, hw⟩, ⟨1, hh⟩, ⟨i + 1, by rw [hw, hh, pow_add]⟩, Or.inr (by omega)⟩

lemma box_dims_place (sw fx fy : Bool) (p : Pt) (b : Box) :
    (width (place sw fx fy p b) = if sw then height b else width b) ∧
    (height (place sw fx fy p b) = if sw then width b else height b) := by
  rcases b with ⟨x0, y0, x1, y1⟩
  constructor <;> (cases sw <;> cases fx <;> cases fy <;> simp [place, width, height] <;>
    try (congr 1; ring))

lemma dyadic_cover {s : ℕ} {z : ℤ} (hz1 : 1 ≤ z) (hz2 : z < (2 : ℤ) ^ s) :
    ∃ i < s, (2 : ℤ) ^ i ≤ z ∧ z < 2 * (2 : ℤ) ^ i := by
  induction s with
  | zero => norm_num at hz2; omega
  | succ k ih =>
    by_cases hlt : z < (2 : ℤ) ^ k
    · obtain ⟨i, hi, h1, h2⟩ := ih hlt
      exact ⟨i, by omega, h1, h2⟩
    · refine ⟨k, by omega, by omega, ?_⟩
      rw [pow_succ'] at hz2; exact hz2

lemma cell_in_hiddenCross_iff (m : ℕ) (c : Pt) :
    (∃ b ∈ hiddenCross (m + 1) (isoHidden ((2 : ℤ) ^ (m + 1))), inBox b c) ↔
      let t : ℤ := (2 : ℤ) ^ (m + 1)
      (1 ≤ c.1 ∧ c.1 < t ∧ c.2 = t) ∨
      (c.1 = t - 1 ∧ 1 ≤ c.2 ∧ c.2 < t) ∨
      (t - 1 ≤ c.1 ∧ c.1 < t + 1 ∧ t + 1 ≤ c.2 ∧ c.2 < 2 * t) ∨
      (t ≤ c.1 ∧ c.1 < 2 * t - 1 ∧ t - 1 ≤ c.2 ∧ c.2 < t + 1) := by
  set t : ℤ := (2 : ℤ) ^ (m + 1)
  have ht2 : 2 ≤ t := two_pow_ge_two m
  constructor
  · rintro ⟨b, hb, hc⟩
    simp only [hiddenCross, mem_image, mem_biUnion, mem_range] at hb
    rcases hb with ⟨b0, ⟨i, hi, hb0⟩, rfl⟩
    have h2i_lo : (1 : ℤ) ≤ (2 : ℤ) ^ i := one_le_pow₀ (by norm_num)
    have h2i_hi : 2 * (2 : ℤ) ^ i ≤ t := by
      have : (2 : ℤ) ^ (i + 1) ≤ (2 : ℤ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [pow_succ'] at this; exact this
    simp only [hiddenLayer, mem_insert, mem_singleton] at hb0
    rcases hb0 with rfl | rfl | rfl | rfl
    · simp [isoHidden, Iso.applyBox, place, inBox] at hc
      left; omega
    · simp [isoHidden, Iso.applyBox, place, inBox] at hc
      right; left; omega
    · simp [isoHidden, Iso.applyBox, place, inBox] at hc
      right; right; left; omega
    · simp [isoHidden, Iso.applyBox, place, inBox] at hc
      right; right; right; omega
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · obtain ⟨i, hi, hlo, hhi⟩ := dyadic_cover (s := m + 1) (z := t - c.1) (by omega) (by omega)
      refine ⟨(isoHidden t).applyBox ⟨2 - 2 * 2 ^ i, 0, 2 - 2 ^ i, 1⟩, ?_, ?_⟩
      · simp only [hiddenCross, mem_image, mem_biUnion, mem_range]
        exact ⟨_, ⟨i, hi, by simp [hiddenLayer]⟩, rfl⟩
      · simp [isoHidden, Iso.applyBox, place, inBox]; omega
    · obtain ⟨i, hi, hlo, hhi⟩ := dyadic_cover (s := m + 1) (z := t - c.2) (by omega) (by omega)
      refine ⟨(isoHidden t).applyBox ⟨0, 2 ^ i, 1, 2 * 2 ^ i⟩, ?_, ?_⟩
      · simp only [hiddenCross, mem_image, mem_biUnion, mem_range]
        exact ⟨_, ⟨i, hi, by simp [hiddenLayer]⟩, rfl⟩
      · simp [isoHidden, Iso.applyBox, place, inBox]; omega
    · obtain ⟨i, hi, hlo, hhi⟩ := dyadic_cover (s := m + 1) (z := c.2 - t) (by omega) (by omega)
      refine ⟨(isoHidden t).applyBox ⟨0, 1 - 2 * 2 ^ i, 2, 1 - 2 ^ i⟩, ?_, ?_⟩
      · simp only [hiddenCross, mem_image, mem_biUnion, mem_range]
        exact ⟨_, ⟨i, hi, by simp [hiddenLayer]⟩, rfl⟩
      · simp [isoHidden, Iso.applyBox, place, inBox]; omega
    · obtain ⟨i, hi, hlo, hhi⟩ := dyadic_cover (s := m + 1) (z := c.1 - (t - 1)) (by omega) (by omega)
      refine ⟨(isoHidden t).applyBox ⟨2 ^ i, 0, 2 * 2 ^ i, 2⟩, ?_, ?_⟩
      · simp only [hiddenCross, mem_image, mem_biUnion, mem_range]
        exact ⟨_, ⟨i, hi, by simp [hiddenLayer]⟩, rfl⟩
      · simp [isoHidden, Iso.applyBox, place, inBox]; omega

lemma cell_in_central_iff (m : ℕ) (c : Pt) :
    (∃ b ∈ central (m + 1), inBox b c) ↔
      let t : ℤ := (2 : ℤ) ^ (m + 1)
      (-1 ≤ c.1 ∧ c.1 < 1 ∧ -t ≤ c.2 ∧ c.2 < t) ∨
      (-(t - 1) ≤ c.1 ∧ c.1 < t - 1 ∧ -1 ≤ c.2 ∧ c.2 < 1) := by
  set t : ℤ := (2 : ℤ) ^ (m + 1)
  have ht2 : 2 ≤ t := two_pow_ge_two m
  constructor
  · rintro ⟨b, hb, hc⟩
    simp only [central, mem_biUnion, mem_range] at hb
    rcases hb with ⟨i, hi, hb⟩
    have h2i_lo : (1 : ℤ) ≤ (2 : ℤ) ^ i := one_le_pow₀ (by norm_num)
    have h2i_hi : 2 * (2 : ℤ) ^ i ≤ t := by
      have : (2 : ℤ) ^ (i + 1) ≤ (2 : ℤ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [pow_succ'] at this; exact this
    simp only [centralLayer, mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> simp only [inBox] at hc <;> omega
  · rintro (⟨hx1, hx2, hy1, hy2⟩ | ⟨hx1, hx2, hy1, hy2⟩)
    · by_cases hy : 1 ≤ c.2
      · obtain ⟨i, hi, hlo, hhi⟩ := dyadic_cover (s := m + 1) (z := c.2) hy hy2
        refine ⟨⟨-1, 2 ^ i, 1, 2 * 2 ^ i⟩, ?_, ?_⟩
        · simp only [central, mem_biUnion, mem_range]; exact ⟨i, hi, by simp [centralLayer]⟩
        · simp only [inBox]; omega
      · by_cases hy' : c.2 < -1
        · obtain ⟨i, hi, hlo, hhi⟩ := dyadic_cover (s := m + 1) (z := -c.2 - 1) (by omega) (by omega)
          refine ⟨⟨-1, -(2 * 2 ^ i), 1, -(2 ^ i)⟩, ?_, ?_⟩
          · simp only [central, mem_biUnion, mem_range]; exact ⟨i, hi, by simp [centralLayer]⟩
          · simp only [inBox]; omega
        · -- c.2 ∈ {-1, 0}, c.1 ∈ {-1, 0}: covered by layer 0 horizontal arms!
          by_cases hx : 0 ≤ c.1
          · refine ⟨⟨0, -1, 1, 1⟩, ?_, ?_⟩
            · simp only [central, mem_biUnion, mem_range]
              exact ⟨0, by omega, by simp [centralLayer]⟩
            · simp only [inBox]; omega
          · refine ⟨⟨-1, -1, 0, 1⟩, ?_, ?_⟩
            · simp only [central, mem_biUnion, mem_range]
              exact ⟨0, by omega, by simp [centralLayer]⟩
            · simp only [inBox]; omega
    · by_cases hx : 0 ≤ c.1
      · obtain ⟨i, hi, hlo, hhi⟩ := dyadic_cover (s := m + 1) (z := c.1 + 1) (by omega) (by omega)
        refine ⟨⟨2 ^ i - 1, -1, 2 * 2 ^ i - 1, 1⟩, ?_, ?_⟩
        · simp only [central, mem_biUnion, mem_range]; exact ⟨i, hi, by simp [centralLayer]⟩
        · simp only [inBox]; omega
      · obtain ⟨i, hi, hlo, hhi⟩ := dyadic_cover (s := m + 1) (z := -c.1) (by omega) (by omega)
        refine ⟨⟨1 - 2 * 2 ^ i, -1, 1 - 2 ^ i, 1⟩, ?_, ?_⟩
        · simp only [central, mem_biUnion, mem_range]; exact ⟨i, hi, by simp [centralLayer]⟩
        · simp only [inBox]; omega

lemma q1Crosses_cell_bounds : ∀ m, ∀ g ∈ q1Crosses m,
    (∃ b ∈ g, b.x₀ < b.x₁ ∧ b.y₀ < b.y₁) ∧
    (∀ b ∈ g, b.x₀ < b.x₁ ∧ b.y₀ < b.y₁ ∧
      ∀ c, inBox b c → 1 ≤ c.1 ∧ c.1 < (2 : ℤ) ^ (m + 1) - 1 ∧ 1 ≤ c.2 ∧ c.2 < (2 : ℤ) ^ (m + 1))
  | 0 => by simp [q1Crosses]
  | m + 1 => by
    have ih := q1Crosses_cell_bounds m
    set t : ℤ := (2 : ℤ) ^ (m + 1)
    have ht2 : 2 ≤ t := two_pow_ge_two m
    have ht2_eq : (2 : ℤ) ^ (m + 1 + 1) = 2 * t := by ring
    intro g hg
    simp only [q1Crosses, mem_insert, mem_union, mapGroup, mem_image] at hg
    rcases hg with rfl | (((hg0 | ⟨g0, hg0, rfl⟩) | ⟨g0, hg0, rfl⟩) | ⟨g0, hg0, rfl⟩)
    · constructor
      · refine ⟨(isoHidden t).applyBox ⟨0, 1, 1, 2⟩, ?_, ?_⟩
        · simp only [hiddenCross, mem_image, mem_biUnion, mem_range]
          exact ⟨_, ⟨0, by omega, by simp [hiddenLayer]⟩, rfl⟩
        · exact (isoHidden t).applyBox_lt (by dsimp only; omega) (by dsimp only; omega)
      · intro b hb
        have hlt : b.x₀ < b.x₁ ∧ b.y₀ < b.y₁ := by
          simp only [hiddenCross, mem_image, mem_biUnion, mem_range] at hb
          rcases hb with ⟨b0, ⟨i, _, hb0⟩, rfl⟩
          exact (isoHidden t).applyBox_lt (box_lt_hiddenLayer hb0).1 (box_lt_hiddenLayer hb0).2
        refine ⟨hlt.1, hlt.2, fun c hc => ?_⟩
        have hcell := (cell_in_hiddenCross_iff m c).1 ⟨b, hb, hc⟩
        rw [ht2_eq]; dsimp only at hcell; omega
    · obtain ⟨⟨b0, hb0, hlt0⟩, hbound⟩ := ih g hg0
      refine ⟨⟨b0, hb0, hlt0⟩, fun b hb => ?_⟩
      obtain ⟨hx, hy, hc⟩ := hbound b hb
      refine ⟨hx, hy, fun c hbc => ?_⟩
      have := hc c hbc; rw [ht2_eq]; omega
    · obtain ⟨⟨b0, hb0, hlt0⟩, hbound⟩ := ih g0 hg0
      refine ⟨⟨(isoT2 t).applyBox b0, mem_image_of_mem _ hb0, (isoT2 t).applyBox_lt hlt0.1 hlt0.2⟩,
        fun b hb => ?_⟩
      rw [mem_image] at hb; rcases hb with ⟨b1, hb1, rfl⟩
      obtain ⟨hx, hy, hc⟩ := hbound b1 hb1
      obtain ⟨hx', hy'⟩ := (isoT2 t).applyBox_lt hx hy
      refine ⟨hx', hy', fun c hbc => ?_⟩
      have hbc' : inBox b1 ((isoT2 t).inv.applyCell c) := by
        rw [← (isoT2 t).inBox_applyBox_iff, (isoT2 t).applyCell_inv_right]; exact hbc
      have := hc _ hbc'
      rcases c with ⟨cx, cy⟩
      simp [isoT2, Iso.inv, Iso.applyCell, Iso.applyBox, place] at this
      rw [ht2_eq]; dsimp only; omega
    · obtain ⟨⟨b0, hb0, hlt0⟩, hbound⟩ := ih g0 hg0
      refine ⟨⟨(isoT3 t).applyBox b0, mem_image_of_mem _ hb0, (isoT3 t).applyBox_lt hlt0.1 hlt0.2⟩,
        fun b hb => ?_⟩
      rw [mem_image] at hb; rcases hb with ⟨b1, hb1, rfl⟩
      obtain ⟨hx, hy, hc⟩ := hbound b1 hb1
      obtain ⟨hx', hy'⟩ := (isoT3 t).applyBox_lt hx hy
      refine ⟨hx', hy', fun c hbc => ?_⟩
      have hbc' : inBox b1 ((isoT3 t).inv.applyCell c) := by
        rw [← (isoT3 t).inBox_applyBox_iff, (isoT3 t).applyCell_inv_right]; exact hbc
      have := hc _ hbc'
      rcases c with ⟨cx, cy⟩
      simp [isoT3, Iso.inv, Iso.applyCell, Iso.applyBox, place] at this
      rw [ht2_eq]; dsimp only; omega
    · obtain ⟨⟨b0, hb0, hlt0⟩, hbound⟩ := ih g0 hg0
      refine ⟨⟨(isoT4 t).applyBox b0, mem_image_of_mem _ hb0, (isoT4 t).applyBox_lt hlt0.1 hlt0.2⟩,
        fun b hb => ?_⟩
      rw [mem_image] at hb; rcases hb with ⟨b1, hb1, rfl⟩
      obtain ⟨hx, hy, hc⟩ := hbound b1 hb1
      obtain ⟨hx', hy'⟩ := (isoT4 t).applyBox_lt hx hy
      refine ⟨hx', hy', fun c hbc => ?_⟩
      have hbc' : inBox b1 ((isoT4 t).inv.applyCell c) := by
        rw [← (isoT4 t).inBox_applyBox_iff, (isoT4 t).applyCell_inv_right]; exact hbc
      have := hc _ hbc'
      rcases c with ⟨cx, cy⟩
      simp [isoT4, Iso.inv, Iso.applyCell, Iso.applyBox, place] at this
      rw [ht2_eq]; dsimp only; omega

lemma q1Crosses_tiling : ∀ m c,
    1 ≤ c.1 → c.1 < (2 : ℤ) ^ (m + 1) - 1 → 1 ≤ c.2 → c.2 < (2 : ℤ) ^ (m + 1) →
    ∃ g ∈ q1Crosses m, ∃ b ∈ g, inBox b c
  | 0 => by intro c h1 h2; norm_num at h2; omega
  | m + 1 => by
    intro c hx1 hx2 hy1 hy2
    set t : ℤ := (2 : ℤ) ^ (m + 1)
    have ht2 : 2 ≤ t := two_pow_ge_two m
    have ht2_eq : (2 : ℤ) ^ (m + 1 + 1) = 2 * t := by ring
    rw [ht2_eq] at hx2 hy2
    by_cases hH : (1 ≤ c.1 ∧ c.1 < t ∧ c.2 = t) ∨
        (c.1 = t - 1 ∧ 1 ≤ c.2 ∧ c.2 < t) ∨
        (t - 1 ≤ c.1 ∧ c.1 < t + 1 ∧ t + 1 ≤ c.2 ∧ c.2 < 2 * t) ∨
        (t ≤ c.1 ∧ c.1 < 2 * t - 1 ∧ t - 1 ≤ c.2 ∧ c.2 < t + 1)
    · obtain ⟨b, hb, hbc⟩ := (cell_in_hiddenCross_iff m c).2 hH
      exact ⟨hiddenCross (m + 1) (isoHidden t), by simp [q1Crosses, t], b, hb, hbc⟩
    · by_cases h1 : c.1 < t - 1 ∧ c.2 < t
      · obtain ⟨g, hg, b, hb, hbc⟩ := q1Crosses_tiling m c hx1 h1.1 hy1 h1.2
        exact ⟨g, by simp only [q1Crosses, mem_insert, mem_union]; right; left; left; left; exact hg,
          b, hb, hbc⟩
      · by_cases h2 : t + 1 ≤ c.1 ∧ t + 1 ≤ c.2
        · let c0 := (isoT2 t).inv.applyCell c
          have hc0 : 1 ≤ c0.1 ∧ c0.1 < t - 1 ∧ 1 ≤ c0.2 ∧ c0.2 < t := by
            rcases c with ⟨cx, cy⟩; simp [c0, isoT2, Iso.inv, Iso.applyCell, Iso.applyBox, place]; omega
          obtain ⟨g, hg, b, hb, hbc⟩ := q1Crosses_tiling m c0 hc0.1 hc0.2.1 hc0.2.2.1 hc0.2.2.2
          refine ⟨g.image (isoT2 t).applyBox,
            by simp only [q1Crosses, mem_insert, mem_union, mapGroup, mem_image]
               right; left; left; right; exact ⟨g, hg, rfl⟩,
            (isoT2 t).applyBox b, mem_image_of_mem _ hb, ?_⟩
          have := (isoT2 t).inBox_applyBox_iff b c0 |>.2 hbc
          rwa [(isoT2 t).applyCell_inv_right] at this
        · by_cases h3 : c.1 < t - 1 ∧ t + 1 ≤ c.2
          · let c0 := (isoT3 t).inv.applyCell c
            have hc0 : 1 ≤ c0.1 ∧ c0.1 < t - 1 ∧ 1 ≤ c0.2 ∧ c0.2 < t := by
              rcases c with ⟨cx, cy⟩; simp [c0, isoT3, Iso.inv, Iso.applyCell, Iso.applyBox, place]; omega
            obtain ⟨g, hg, b, hb, hbc⟩ := q1Crosses_tiling m c0 hc0.1 hc0.2.1 hc0.2.2.1 hc0.2.2.2
            refine ⟨g.image (isoT3 t).applyBox,
              by simp only [q1Crosses, mem_insert, mem_union, mapGroup, mem_image]
                 right; left; right; exact ⟨g, hg, rfl⟩,
              (isoT3 t).applyBox b, mem_image_of_mem _ hb, ?_⟩
            have := (isoT3 t).inBox_applyBox_iff b c0 |>.2 hbc
            rwa [(isoT3 t).applyCell_inv_right] at this
          · -- Must be T4 region: t <= c.1 < 2t - 1 and 1 <= c.2 < t - 1
            have h4 : t ≤ c.1 ∧ c.2 < t - 1 := by omega
            let c0 := (isoT4 t).inv.applyCell c
            have hc0 : 1 ≤ c0.1 ∧ c0.1 < t - 1 ∧ 1 ≤ c0.2 ∧ c0.2 < t := by
              rcases c with ⟨cx, cy⟩; simp [c0, isoT4, Iso.inv, Iso.applyCell, Iso.applyBox, place]; omega
            obtain ⟨g, hg, b, hb, hbc⟩ := q1Crosses_tiling m c0 hc0.1 hc0.2.1 hc0.2.2.1 hc0.2.2.2
            refine ⟨g.image (isoT4 t).applyBox,
              by simp only [q1Crosses, mem_insert, mem_union, mapGroup, mem_image]
                 right; right; exact ⟨g, hg, rfl⟩,
              (isoT4 t).applyBox b, mem_image_of_mem _ hb, ?_⟩
            have := (isoT4 t).inBox_applyBox_iff b c0 |>.2 hbc
            rwa [(isoT4 t).applyCell_inv_right] at this

lemma fullGroups_tiling (m : ℕ) (c : Pt)
    (hx1 : -((2 : ℤ) ^ (m + 1) - 1) ≤ c.1) (hx2 : c.1 < (2 : ℤ) ^ (m + 1) - 1)
    (hy1 : -(2 : ℤ) ^ (m + 1) ≤ c.2) (hy2 : c.2 < (2 : ℤ) ^ (m + 1)) :
    ∃ g ∈ fullGroups m, ∃ b ∈ g, inBox b c := by
  set t : ℤ := (2 : ℤ) ^ (m + 1)
  by_cases hC : (-1 ≤ c.1 ∧ c.1 < 1 ∧ -t ≤ c.2 ∧ c.2 < t) ∨
      (-(t - 1) ≤ c.1 ∧ c.1 < t - 1 ∧ -1 ≤ c.2 ∧ c.2 < 1)
  · obtain ⟨b, hb, hbc⟩ := (cell_in_central_iff m c).2 hC
    exact ⟨central (m + 1), by simp [fullGroups], b, hb, hbc⟩
  · by_cases h1 : 1 ≤ c.1 ∧ 1 ≤ c.2
    · obtain ⟨g, hg, b, hb, hbc⟩ := q1Crosses_tiling m c h1.1 hx2 h1.2 hy2
      exact ⟨g, by simp only [fullGroups, mem_insert, mem_union]; right; left; left; left; exact hg,
        b, hb, hbc⟩
    · by_cases h2 : c.1 < -1 ∧ 1 ≤ c.2
      · let c0 := isoReflX.inv.applyCell c
        have hc0 : 1 ≤ c0.1 ∧ c0.1 < t - 1 ∧ 1 ≤ c0.2 ∧ c0.2 < t := by
          rcases c with ⟨cx, cy⟩; simp [c0, isoReflX, isoRefl, Iso.inv, Iso.applyCell, Iso.applyBox, place]; omega
        obtain ⟨g, hg, b, hb, hbc⟩ := q1Crosses_tiling m c0 hc0.1 hc0.2.1 hc0.2.2.1 hc0.2.2.2
        refine ⟨g.image isoReflX.applyBox,
          by simp only [fullGroups, mem_insert, mem_union, mapGroup, mem_image]
             right; left; left; right; exact ⟨g, hg, rfl⟩,
          isoReflX.applyBox b, mem_image_of_mem _ hb, ?_⟩
        have := isoReflX.inBox_applyBox_iff b c0 |>.2 hbc
        rwa [isoReflX.applyCell_inv_right] at this
      · by_cases h3 : 1 ≤ c.1 ∧ c.2 < -1
        · let c0 := isoReflY.inv.applyCell c
          have hc0 : 1 ≤ c0.1 ∧ c0.1 < t - 1 ∧ 1 ≤ c0.2 ∧ c0.2 < t := by
            rcases c with ⟨cx, cy⟩; simp [c0, isoReflY, isoRefl, Iso.inv, Iso.applyCell, Iso.applyBox, place]; omega
          obtain ⟨g, hg, b, hb, hbc⟩ := q1Crosses_tiling m c0 hc0.1 hc0.2.1 hc0.2.2.1 hc0.2.2.2
          refine ⟨g.image isoReflY.applyBox,
            by simp only [fullGroups, mem_insert, mem_union, mapGroup, mem_image]
               right; left; right; exact ⟨g, hg, rfl⟩,
            isoReflY.applyBox b, mem_image_of_mem _ hb, ?_⟩
          have := isoReflY.inBox_applyBox_iff b c0 |>.2 hbc
          rwa [isoReflY.applyCell_inv_right] at this
        · have h4 : c.1 < -1 ∧ c.2 < -1 := by omega
          let c0 := isoReflXY.inv.applyCell c
          have hc0 : 1 ≤ c0.1 ∧ c0.1 < t - 1 ∧ 1 ≤ c0.2 ∧ c0.2 < t := by
            rcases c with ⟨cx, cy⟩; simp [c0, isoReflXY, isoRefl, Iso.inv, Iso.applyCell, Iso.applyBox, place]; omega
          obtain ⟨g, hg, b, hb, hbc⟩ := q1Crosses_tiling m c0 hc0.1 hc0.2.1 hc0.2.2.1 hc0.2.2.2
          refine ⟨g.image isoReflXY.applyBox,
            by simp only [fullGroups, mem_insert, mem_union, mapGroup, mem_image]
               right; right; exact ⟨g, hg, rfl⟩,
            isoReflXY.applyBox b, mem_image_of_mem _ hb, ?_⟩
          have := isoReflXY.inBox_applyBox_iff b c0 |>.2 hbc
          rwa [isoReflXY.applyCell_inv_right] at this

lemma disjoint_of_cell_disjoint {g₁ g₂ : Finset Box}
    (h : ∀ b ∈ g₁, ∀ b' ∈ g₂, ∀ c, inBox b c → ¬ inBox b' c)
    (hlt : ∀ b ∈ g₁, b.x₀ < b.x₁ ∧ b.y₀ < b.y₁) :
    Disjoint g₁ g₂ := by
  rw [Finset.disjoint_left]
  intro b hb1 hb2
  obtain ⟨hx, hy⟩ := hlt b hb1
  exact h b hb1 b hb2 (b.x₀, b.y₀) ⟨le_refl _, hx, le_refl _, hy⟩ ⟨le_refl _, hx, le_refl _, hy⟩

lemma ne_of_disjoint_nonempty {g₁ g₂ : Finset Box} (h : Disjoint g₁ g₂)
    (hne : g₁.Nonempty) : g₁ ≠ g₂ := by
  intro heq; subst heq
  rcases hne with ⟨b, hb⟩
  exact Finset.disjoint_left.1 h hb hb

lemma q1Crosses_piece_disjoint (m : ℕ) :
    let t : ℤ := (2 : ℤ) ^ (m + 1)
    let H := hiddenCross (m + 1) (isoHidden t)
    let S0 := q1Crosses m
    let S2 := mapGroup (isoT2 t) (q1Crosses m)
    let S3 := mapGroup (isoT3 t) (q1Crosses m)
    let S4 := mapGroup (isoT4 t) (q1Crosses m)
    (∀ g ∈ S0 ∪ S2 ∪ S3 ∪ S4, Disjoint H g) ∧
    (∀ g ∈ S0, ∀ h ∈ S2 ∪ S3 ∪ S4, Disjoint g h) ∧
    (∀ g ∈ S2, ∀ h ∈ S3 ∪ S4, Disjoint g h) ∧
    (∀ g ∈ S3, ∀ h ∈ S4, Disjoint g h) := by
  set t : ℤ := (2 : ℤ) ^ (m + 1)
  have ht2 : 2 ≤ t := two_pow_ge_two m
  have cell_S0 : ∀ g ∈ q1Crosses m, ∀ b ∈ g, ∀ c, inBox b c →
      1 ≤ c.1 ∧ c.1 < t - 1 ∧ 1 ≤ c.2 ∧ c.2 < t := fun g hg b hb c hc =>
    (q1Crosses_cell_bounds m g hg).2 b hb |>.2.2 c hc
  have cell_S2 : ∀ g ∈ mapGroup (isoT2 t) (q1Crosses m), ∀ b ∈ g, ∀ c, inBox b c →
      t + 1 ≤ c.1 ∧ c.1 < 2 * t - 1 ∧ t + 1 ≤ c.2 ∧ c.2 < 2 * t := by
    intro g hg b hb c hc
    simp only [mapGroup, mem_image] at hg; rcases hg with ⟨g0, hg0, rfl⟩
    rw [mem_image] at hb; rcases hb with ⟨b0, hb0, rfl⟩
    have hc' : inBox b0 ((isoT2 t).inv.applyCell c) := by
      rw [← (isoT2 t).inBox_applyBox_iff, (isoT2 t).applyCell_inv_right]; exact hc
    have h0 := cell_S0 g0 hg0 b0 hb0 _ hc'
    rcases c with ⟨cx, cy⟩; simp [isoT2, Iso.inv, Iso.applyCell, Iso.applyBox, place] at h0; omega
  have cell_S3 : ∀ g ∈ mapGroup (isoT3 t) (q1Crosses m), ∀ b ∈ g, ∀ c, inBox b c →
      1 ≤ c.1 ∧ c.1 < t - 1 ∧ t + 1 ≤ c.2 ∧ c.2 < 2 * t := by
    intro g hg b hb c hc
    simp only [mapGroup, mem_image] at hg; rcases hg with ⟨g0, hg0, rfl⟩
    rw [mem_image] at hb; rcases hb with ⟨b0, hb0, rfl⟩
    have hc' : inBox b0 ((isoT3 t).inv.applyCell c) := by
      rw [← (isoT3 t).inBox_applyBox_iff, (isoT3 t).applyCell_inv_right]; exact hc
    have h0 := cell_S0 g0 hg0 b0 hb0 _ hc'
    rcases c with ⟨cx, cy⟩; simp [isoT3, Iso.inv, Iso.applyCell, Iso.applyBox, place] at h0; omega
  have cell_S4 : ∀ g ∈ mapGroup (isoT4 t) (q1Crosses m), ∀ b ∈ g, ∀ c, inBox b c →
      t ≤ c.1 ∧ c.1 < 2 * t - 1 ∧ 1 ≤ c.2 ∧ c.2 < t - 1 := by
    intro g hg b hb c hc
    simp only [mapGroup, mem_image] at hg; rcases hg with ⟨g0, hg0, rfl⟩
    rw [mem_image] at hb; rcases hb with ⟨b0, hb0, rfl⟩
    have hc' : inBox b0 ((isoT4 t).inv.applyCell c) := by
      rw [← (isoT4 t).inBox_applyBox_iff, (isoT4 t).applyCell_inv_right]; exact hc
    have h0 := cell_S0 g0 hg0 b0 hb0 _ hc'
    rcases c with ⟨cx, cy⟩; simp [isoT4, Iso.inv, Iso.applyCell, Iso.applyBox, place] at h0; omega
  have hlt_H : ∀ b ∈ hiddenCross (m + 1) (isoHidden t), b.x₀ < b.x₁ ∧ b.y₀ < b.y₁ := by
    intro b hb; simp only [hiddenCross, mem_image, mem_biUnion, mem_range] at hb
    rcases hb with ⟨b0, ⟨_, _, hb0⟩, rfl⟩
    exact (isoHidden t).applyBox_lt (box_lt_hiddenLayer hb0).1 (box_lt_hiddenLayer hb0).2
  have hlt_S0 : ∀ g ∈ q1Crosses m, ∀ b ∈ g, b.x₀ < b.x₁ ∧ b.y₀ < b.y₁ := fun g hg b hb =>
    ⟨(q1Crosses_cell_bounds m g hg).2 b hb |>.1, (q1Crosses_cell_bounds m g hg).2 b hb |>.2.1⟩
  have hlt_S2 : ∀ g ∈ mapGroup (isoT2 t) (q1Crosses m), ∀ b ∈ g, b.x₀ < b.x₁ ∧ b.y₀ < b.y₁ := by
    intro g hg b hb; simp only [mapGroup, mem_image] at hg; rcases hg with ⟨g0, hg0, rfl⟩
    rw [mem_image] at hb; rcases hb with ⟨b0, hb0, rfl⟩
    exact (isoT2 t).applyBox_lt (hlt_S0 g0 hg0 b0 hb0).1 (hlt_S0 g0 hg0 b0 hb0).2
  have hlt_S3 : ∀ g ∈ mapGroup (isoT3 t) (q1Crosses m), ∀ b ∈ g, b.x₀ < b.x₁ ∧ b.y₀ < b.y₁ := by
    intro g hg b hb; simp only [mapGroup, mem_image] at hg; rcases hg with ⟨g0, hg0, rfl⟩
    rw [mem_image] at hb; rcases hb with ⟨b0, hb0, rfl⟩
    exact (isoT3 t).applyBox_lt (hlt_S0 g0 hg0 b0 hb0).1 (hlt_S0 g0 hg0 b0 hb0).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g hg
    apply disjoint_of_cell_disjoint _ hlt_H
    intro b hb b' hb' c hc hc'
    have hH := (cell_in_hiddenCross_iff m c).1 ⟨b, hb, hc⟩
    simp only [mem_union] at hg
    rcases hg with ((hg | hg) | hg) | hg
    · have := cell_S0 g hg b' hb' c hc'; dsimp only at hH; omega
    · have := cell_S2 g hg b' hb' c hc'; dsimp only at hH; omega
    · have := cell_S3 g hg b' hb' c hc'; dsimp only at hH; omega
    · have := cell_S4 g hg b' hb' c hc'; dsimp only at hH; omega
  · intro g hg h hh
    apply disjoint_of_cell_disjoint _ (hlt_S0 g hg)
    intro b hb b' hb' c hc hc'
    have h0 := cell_S0 g hg b hb c hc
    simp only [mem_union] at hh
    rcases hh with (hh | hh) | hh
    · have := cell_S2 h hh b' hb' c hc'; omega
    · have := cell_S3 h hh b' hb' c hc'; omega
    · have := cell_S4 h hh b' hb' c hc'; omega
  · intro g hg h hh
    apply disjoint_of_cell_disjoint _ (hlt_S2 g hg)
    intro b hb b' hb' c hc hc'
    have h2 := cell_S2 g hg b hb c hc
    simp only [mem_union] at hh
    rcases hh with hh | hh
    · have := cell_S3 h hh b' hb' c hc'; omega
    · have := cell_S4 h hh b' hb' c hc'; omega
  · intro g hg h hh
    apply disjoint_of_cell_disjoint _ (hlt_S3 g hg)
    intro b hb b' hb' c hc hc'
    have h3 := cell_S3 g hg b hb c hc
    have h4 := cell_S4 h hh b' hb' c hc'
    omega

lemma q1Crosses_props : ∀ m,
    (∀ g ∈ q1Crosses m, ∀ h ∈ q1Crosses m, g ≠ h → Disjoint g h) ∧
    (∀ g ∈ q1Crosses m, ∃ s : ℕ, 1 ≤ s ∧ s ≤ m ∧ g.card = 4 * s ∧ IsHidden s g) ∧
    3 * (q1Crosses m).card + 1 = 4 ^ m ∧
    (∀ s : ℕ, 1 ≤ s → s ≤ m →
      ((q1Crosses m).filter fun g => g.card = 4 * s).card = 4 ^ (m - s))
  | 0 => by
    refine ⟨by simp [q1Crosses], by simp [q1Crosses], by simp [q1Crosses], ?_⟩
    intro s h1 h2; omega
  | m + 1 => by
    obtain ⟨ih_disj, ih_struct, ih_card, ih_filt⟩ := q1Crosses_props m
    set t : ℤ := (2 : ℤ) ^ (m + 1)
    set H := hiddenCross (m + 1) (isoHidden t)
    set S0 := q1Crosses m
    set S2 := mapGroup (isoT2 t) (q1Crosses m)
    set S3 := mapGroup (isoT3 t) (q1Crosses m)
    set S4 := mapGroup (isoT4 t) (q1Crosses m)
    obtain ⟨hH, h0, h2, h3⟩ := q1Crosses_piece_disjoint m
    have hne_g : ∀ g ∈ q1Crosses m, g.Nonempty := fun g hg =>
      let ⟨b, hb, _⟩ := (q1Crosses_cell_bounds m g hg).1; ⟨b, hb⟩
    have hne_H : H.Nonempty := by
      have : H.card = 4 * (m + 1) := hiddenCross_card (m + 1) (isoHidden t)
      exact Finset.card_pos.1 (by omega)
    have hdisj_map : ∀ (f : Iso), ∀ g ∈ mapGroup f S0, ∀ h ∈ mapGroup f S0, g ≠ h → Disjoint g h := by
      intro f g hg h hh hne
      simp only [mapGroup, mem_image] at hg hh
      rcases hg with ⟨g0, hg0, rfl⟩; rcases hh with ⟨h0, hh0, rfl⟩
      have hne0 : g0 ≠ h0 := fun heq => hne (by rw [heq])
      have hd0 := ih_disj g0 hg0 h0 hh0 hne0
      rw [Finset.disjoint_left] at hd0 ⊢
      intro b hb1 hb2
      rw [mem_image] at hb1 hb2
      rcases hb1 with ⟨b1, hb1, rfl⟩; rcases hb2 with ⟨b2, hb2, heq⟩
      have := f.applyBox_injective heq; subst this
      exact hd0 hb1 hb2
    have hH_not : H ∉ S0 ∪ S2 ∪ S3 ∪ S4 := fun hm =>
      ne_of_disjoint_nonempty (hH H hm) hne_H rfl
    have hD0 : Disjoint S0 (S2 ∪ S3 ∪ S4) := by
      rw [Finset.disjoint_left]; intro g hg1 hg2
      exact ne_of_disjoint_nonempty (h0 g hg1 g hg2) (hne_g g hg1) rfl
    have hD2 : Disjoint S2 (S3 ∪ S4) := by
      rw [Finset.disjoint_left]; intro g hg1 hg2
      have hne2 : g.Nonempty := by
        simp only [S2, mapGroup, mem_image] at hg1
        rcases hg1 with ⟨g0, hg0, rfl⟩
        exact (hne_g g0 hg0).image _
      exact ne_of_disjoint_nonempty (h2 g hg1 g hg2) hne2 rfl
    have hD3 : Disjoint S3 S4 := by
      rw [Finset.disjoint_left]; intro g hg1 hg2
      have hne3 : g.Nonempty := by
        simp only [S3, mapGroup, mem_image] at hg1
        rcases hg1 with ⟨g0, hg0, rfl⟩
        exact (hne_g g0 hg0).image _
      exact ne_of_disjoint_nonempty (h3 g hg1 g hg2) hne3 rfl
    have hD02 : Disjoint S0 S2 := Disjoint.mono_right (by intro x hx; simp [hx]) hD0
    have hD023 : Disjoint (S0 ∪ S2) S3 := by
      rw [Finset.disjoint_union_left]
      exact ⟨Disjoint.mono_right (by intro x hx; simp [hx]) hD0,
        Disjoint.mono_right (by intro x hx; simp [hx]) hD2⟩
    have hD0234 : Disjoint (S0 ∪ S2 ∪ S3) S4 := by
      rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
      exact ⟨⟨Disjoint.mono_right (by intro x hx; simp [hx]) hD0,
        Disjoint.mono_right (by intro x hx; simp [hx]) hD2⟩, hD3⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- pairwise disjoint
      intro g hg h hh hne
      change g ∈ insert H (S0 ∪ S2 ∪ S3 ∪ S4) at hg
      change h ∈ insert H (S0 ∪ S2 ∪ S3 ∪ S4) at hh
      rw [mem_insert] at hg hh
      rcases hg with rfl | hg <;> rcases hh with rfl | hh
      · exact absurd rfl hne
      · exact hH h hh
      · exact (hH g hg).symm
      · simp only [mem_union] at hg hh
        rcases hg with ((hg | hg) | hg) | hg <;> rcases hh with ((hh | hh) | hh) | hh
        · exact ih_disj g hg h hh hne
        · exact h0 g hg h (mem_union_left _ (mem_union_left _ hh))
        · exact h0 g hg h (mem_union_left _ (mem_union_right _ hh))
        · exact h0 g hg h (mem_union_right _ hh)
        · exact (h0 h hh g (mem_union_left _ (mem_union_left _ hg))).symm
        · exact hdisj_map (isoT2 t) g hg h hh hne
        · exact h2 g hg h (mem_union_left _ hh)
        · exact h2 g hg h (mem_union_right _ hh)
        · exact (h0 h hh g (mem_union_left _ (mem_union_right _ hg))).symm
        · exact (h2 h hh g (mem_union_left _ hg)).symm
        · exact hdisj_map (isoT3 t) g hg h hh hne
        · exact h3 g hg h hh
        · exact (h0 h hh g (mem_union_right _ hg)).symm
        · exact (h2 h hh g (mem_union_right _ hg)).symm
        · exact (h3 h hh g hg).symm
        · exact hdisj_map (isoT4 t) g hg h hh hne
    · -- structure (s, card, IsHidden)
      intro g hg
      change g ∈ insert H (S0 ∪ S2 ∪ S3 ∪ S4) at hg
      rw [mem_insert] at hg
      rcases hg with rfl | hg
      · exact ⟨m + 1, by omega, le_refl _, hiddenCross_card (m + 1) (isoHidden t),
          hiddenCross_isHidden (m + 1) (isoHidden t)⟩
      · simp only [mem_union] at hg
        rcases hg with ((hg | hg) | hg) | hg
        · obtain ⟨s, hs1, hs2, hcard, hhid⟩ := ih_struct g hg
          exact ⟨s, hs1, by omega, hcard, hhid⟩
        · simp only [S2, mapGroup, mem_image] at hg; rcases hg with ⟨g0, hg0, rfl⟩
          obtain ⟨s, hs1, hs2, hcard, hhid⟩ := ih_struct g0 hg0
          exact ⟨s, hs1, by omega,
            by rw [Finset.card_image_of_injective _ (isoT2 t).applyBox_injective]; exact hcard,
            isHidden_image s (isoT2 t) hhid⟩
        · simp only [S3, mapGroup, mem_image] at hg; rcases hg with ⟨g0, hg0, rfl⟩
          obtain ⟨s, hs1, hs2, hcard, hhid⟩ := ih_struct g0 hg0
          exact ⟨s, hs1, by omega,
            by rw [Finset.card_image_of_injective _ (isoT3 t).applyBox_injective]; exact hcard,
            isHidden_image s (isoT3 t) hhid⟩
        · simp only [S4, mapGroup, mem_image] at hg; rcases hg with ⟨g0, hg0, rfl⟩
          obtain ⟨s, hs1, hs2, hcard, hhid⟩ := ih_struct g0 hg0
          exact ⟨s, hs1, by omega,
            by rw [Finset.card_image_of_injective _ (isoT4 t).applyBox_injective]; exact hcard,
            isHidden_image s (isoT4 t) hhid⟩
    · -- cardinality: 3 * card + 1 = 4^(m+1)
      change 3 * (insert H (S0 ∪ S2 ∪ S3 ∪ S4)).card + 1 = 4 ^ (m + 1)
      rw [card_insert_of_notMem hH_not, card_union_of_disjoint hD0234,
        card_union_of_disjoint hD023, card_union_of_disjoint hD02]
      simp only [S2, S3, S4, card_mapGroup]
      dsimp only [S0] at *
      rw [pow_succ]; omega
    · -- filter counts
      intro s hs1 hs2
      change ((insert H (S0 ∪ S2 ∪ S3 ∪ S4)).filter fun g => g.card = 4 * s).card = 4 ^ (m + 1 - s)
      rw [filter_insert, filter_union, filter_union, filter_union]
      have hH_card : H.card = 4 * (m + 1) := hiddenCross_card (m + 1) (isoHidden t)
      by_cases hsm : s = m + 1
      · subst hsm
        simp only [hH_card, ↓reduceIte, Nat.sub_self, pow_zero]
        have hempty : ∀ S' ∈ [S0, S2, S3, S4], (S'.filter fun g => g.card = 4 * (m + 1)) = ∅ := by
          intro S' hS'
          rw [Finset.filter_eq_empty_iff]
          intro g hg
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hS'
          rcases hS' with rfl | rfl | rfl | rfl
          · obtain ⟨s', _, hs'2, hc, _⟩ := ih_struct g hg; omega
          · simp only [S2, mapGroup, mem_image] at hg; rcases hg with ⟨g0, hg0, rfl⟩
            obtain ⟨s', _, hs'2, hc, _⟩ := ih_struct g0 hg0
            rw [Finset.card_image_of_injective _ (isoT2 t).applyBox_injective]; omega
          · simp only [S3, mapGroup, mem_image] at hg; rcases hg with ⟨g0, hg0, rfl⟩
            obtain ⟨s', _, hs'2, hc, _⟩ := ih_struct g0 hg0
            rw [Finset.card_image_of_injective _ (isoT3 t).applyBox_injective]; omega
          · simp only [S4, mapGroup, mem_image] at hg; rcases hg with ⟨g0, hg0, rfl⟩
            obtain ⟨s', _, hs'2, hc, _⟩ := ih_struct g0 hg0
            rw [Finset.card_image_of_injective _ (isoT4 t).applyBox_injective]; omega
        rw [hempty S0 (by simp), hempty S2 (by simp), hempty S3 (by simp), hempty S4 (by simp)]
        simp
      · have hne_card : ¬ H.card = 4 * s := by omega
        simp only [hne_card, ↓reduceIte]
        have fD02 : Disjoint (S0.filter fun g => g.card = 4 * s) (S2.filter fun g => g.card = 4 * s) :=
          Disjoint.mono (filter_subset _ _) (filter_subset _ _) hD02
        have fD023 : Disjoint ((S0.filter fun g => g.card = 4 * s) ∪ (S2.filter fun g => g.card = 4 * s))
            (S3.filter fun g => g.card = 4 * s) := by
          rw [← filter_union]
          exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) hD023
        have fD0234 : Disjoint ((S0.filter fun g => g.card = 4 * s) ∪ (S2.filter fun g => g.card = 4 * s) ∪
            (S3.filter fun g => g.card = 4 * s)) (S4.filter fun g => g.card = 4 * s) := by
          rw [← filter_union, ← filter_union]
          exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) hD0234
        rw [card_union_of_disjoint fD0234, card_union_of_disjoint fD023, card_union_of_disjoint fD02]
        simp only [S2, S3, S4, card_filter_mapGroup]
        rw [ih_filt s hs1 (by omega), show m + 1 - s = (m - s) + 1 by omega, pow_succ]
        omega

lemma fullGroups_props (m : ℕ) :
    central (m + 1) ∈ fullGroups m ∧
    (∀ g ∈ fullGroups m, ∀ h ∈ fullGroups m, g ≠ h → Disjoint g h) ∧
    (∀ g ∈ fullGroups m, ∃ s : ℕ, 0 < s ∧ g.card = 4 * s ∧
      ((g = central (m + 1) ∧ s = m + 1) ∨ IsHidden s g)) ∧
    (∀ r : ℕ, 1 ≤ r → r ≤ m + 1 →
      ((fullGroups m).filter fun g => g.card = 4 * (m + 2 - r)).card = 4 ^ (r - 1)) ∧
    (fullGroups m).card = (4 ^ (m + 1) - 1) / 3 := by
  obtain ⟨q_disj, q_struct, q_card, q_filt⟩ := q1Crosses_props m
  set t : ℤ := (2 : ℤ) ^ (m + 1)
  set C := central (m + 1)
  set S0 := q1Crosses m
  set SX := mapGroup isoReflX (q1Crosses m)
  set SY := mapGroup isoReflY (q1Crosses m)
  set SXY := mapGroup isoReflXY (q1Crosses m)
  have cell_S0 : ∀ g ∈ S0, ∀ b ∈ g, ∀ c, inBox b c → 1 ≤ c.1 ∧ c.1 < t - 1 ∧ 1 ≤ c.2 ∧ c.2 < t :=
    fun g hg b hb c hc => (q1Crosses_cell_bounds m g hg).2 b hb |>.2.2 c hc
  have cell_SX : ∀ g ∈ SX, ∀ b ∈ g, ∀ c, inBox b c → -(t - 1) ≤ c.1 ∧ c.1 < -1 ∧ 1 ≤ c.2 ∧ c.2 < t := by
    intro g hg b hb c hc
    simp only [SX, mapGroup, mem_image] at hg; rcases hg with ⟨g0, hg0, rfl⟩
    rw [mem_image] at hb; rcases hb with ⟨b0, hb0, rfl⟩
    have hc' : inBox b0 (isoReflX.inv.applyCell c) := by
      rw [← isoReflX.inBox_applyBox_iff, isoReflX.applyCell_inv_right]; exact hc
    have h0 := cell_S0 g0 hg0 b0 hb0 _ hc'
    rcases c with ⟨cx, cy⟩; simp [isoReflX, isoRefl, Iso.inv, Iso.applyCell, Iso.applyBox, place] at h0; omega
  have cell_SY : ∀ g ∈ SY, ∀ b ∈ g, ∀ c, inBox b c → 1 ≤ c.1 ∧ c.1 < t - 1 ∧ -t ≤ c.2 ∧ c.2 < -1 := by
    intro g hg b hb c hc
    simp only [SY, mapGroup, mem_image] at hg; rcases hg with ⟨g0, hg0, rfl⟩
    rw [mem_image] at hb; rcases hb with ⟨b0, hb0, rfl⟩
    have hc' : inBox b0 (isoReflY.inv.applyCell c) := by
      rw [← isoReflY.inBox_applyBox_iff, isoReflY.applyCell_inv_right]; exact hc
    have h0 := cell_S0 g0 hg0 b0 hb0 _ hc'
    rcases c with ⟨cx, cy⟩; simp [isoReflY, isoRefl, Iso.inv, Iso.applyCell, Iso.applyBox, place] at h0; omega
  have cell_SXY : ∀ g ∈ SXY, ∀ b ∈ g, ∀ c, inBox b c → -(t - 1) ≤ c.1 ∧ c.1 < -1 ∧ -t ≤ c.2 ∧ c.2 < -1 := by
    intro g hg b hb c hc
    simp only [SXY, mapGroup, mem_image] at hg; rcases hg with ⟨g0, hg0, rfl⟩
    rw [mem_image] at hb; rcases hb with ⟨b0, hb0, rfl⟩
    have hc' : inBox b0 (isoReflXY.inv.applyCell c) := by
      rw [← isoReflXY.inBox_applyBox_iff, isoReflXY.applyCell_inv_right]; exact hc
    have h0 := cell_S0 g0 hg0 b0 hb0 _ hc'
    rcases c with ⟨cx, cy⟩; simp [isoReflXY, isoRefl, Iso.inv, Iso.applyCell, Iso.applyBox, place] at h0; omega
  have hlt_C : ∀ b ∈ C, b.x₀ < b.x₁ ∧ b.y₀ < b.y₁ := by
    intro b hb; simp only [C, central, mem_biUnion, mem_range] at hb
    rcases hb with ⟨_, _, hb⟩; exact box_lt_centralLayer hb
  have hlt_S0 : ∀ g ∈ S0, ∀ b ∈ g, b.x₀ < b.x₁ ∧ b.y₀ < b.y₁ := fun g hg b hb =>
    ⟨(q1Crosses_cell_bounds m g hg).2 b hb |>.1, (q1Crosses_cell_bounds m g hg).2 b hb |>.2.1⟩
  have hlt_SX : ∀ g ∈ SX, ∀ b ∈ g, b.x₀ < b.x₁ ∧ b.y₀ < b.y₁ := by
    intro g hg b hb; simp only [SX, mapGroup, mem_image] at hg; rcases hg with ⟨g0, hg0, rfl⟩
    rw [mem_image] at hb; rcases hb with ⟨b0, hb0, rfl⟩
    exact isoReflX.applyBox_lt (hlt_S0 g0 hg0 b0 hb0).1 (hlt_S0 g0 hg0 b0 hb0).2
  have hlt_SY : ∀ g ∈ SY, ∀ b ∈ g, b.x₀ < b.x₁ ∧ b.y₀ < b.y₁ := by
    intro g hg b hb; simp only [SY, mapGroup, mem_image] at hg; rcases hg with ⟨g0, hg0, rfl⟩
    rw [mem_image] at hb; rcases hb with ⟨b0, hb0, rfl⟩
    exact isoReflY.applyBox_lt (hlt_S0 g0 hg0 b0 hb0).1 (hlt_S0 g0 hg0 b0 hb0).2
  have hC_disj : ∀ g ∈ S0 ∪ SX ∪ SY ∪ SXY, Disjoint C g := by
    intro g hg
    apply disjoint_of_cell_disjoint _ hlt_C
    intro b hb b' hb' c hc hc'
    have hC' := (cell_in_central_iff m c).1 ⟨b, hb, hc⟩
    simp only [mem_union] at hg
    rcases hg with ((hg | hg) | hg) | hg
    · have := cell_S0 g hg b' hb' c hc'; dsimp only at hC'; omega
    · have := cell_SX g hg b' hb' c hc'; dsimp only at hC'; omega
    · have := cell_SY g hg b' hb' c hc'; dsimp only at hC'; omega
    · have := cell_SXY g hg b' hb' c hc'; dsimp only at hC'; omega
  have h0_disj : ∀ g ∈ S0, ∀ h ∈ SX ∪ SY ∪ SXY, Disjoint g h := by
    intro g hg h hh
    apply disjoint_of_cell_disjoint _ (hlt_S0 g hg)
    intro b hb b' hb' c hc hc'
    have h0 := cell_S0 g hg b hb c hc
    simp only [mem_union] at hh
    rcases hh with (hh | hh) | hh
    · have := cell_SX h hh b' hb' c hc'; omega
    · have := cell_SY h hh b' hb' c hc'; omega
    · have := cell_SXY h hh b' hb' c hc'; omega
  have hX_disj : ∀ g ∈ SX, ∀ h ∈ SY ∪ SXY, Disjoint g h := by
    intro g hg h hh
    apply disjoint_of_cell_disjoint _ (hlt_SX g hg)
    intro b hb b' hb' c hc hc'
    have hX := cell_SX g hg b hb c hc
    simp only [mem_union] at hh
    rcases hh with hh | hh
    · have := cell_SY h hh b' hb' c hc'; omega
    · have := cell_SXY h hh b' hb' c hc'; omega
  have hY_disj : ∀ g ∈ SY, ∀ h ∈ SXY, Disjoint g h := by
    intro g hg h hh
    apply disjoint_of_cell_disjoint _ (hlt_SY g hg)
    intro b hb b' hb' c hc hc'
    have hY := cell_SY g hg b hb c hc
    have hXY := cell_SXY h hh b' hb' c hc'
    omega
  have hne_g : ∀ g ∈ S0, g.Nonempty := fun g hg =>
    let ⟨b, hb, _⟩ := (q1Crosses_cell_bounds m g hg).1; ⟨b, hb⟩
  have hne_C : C.Nonempty := Finset.card_pos.1 (by rw [central_card]; omega)
  have hC_not : C ∉ S0 ∪ SX ∪ SY ∪ SXY := fun hm =>
    ne_of_disjoint_nonempty (hC_disj C hm) hne_C rfl
  have hD0 : Disjoint S0 (SX ∪ SY ∪ SXY) := by
    rw [Finset.disjoint_left]; intro g hg1 hg2
    exact ne_of_disjoint_nonempty (h0_disj g hg1 g hg2) (hne_g g hg1) rfl
  have hDX : Disjoint SX (SY ∪ SXY) := by
    rw [Finset.disjoint_left]; intro g hg1 hg2
    have hneX : g.Nonempty := by
      simp only [SX, mapGroup, mem_image] at hg1; rcases hg1 with ⟨g0, hg0, rfl⟩
      exact (hne_g g0 hg0).image _
    exact ne_of_disjoint_nonempty (hX_disj g hg1 g hg2) hneX rfl
  have hDY : Disjoint SY SXY := by
    rw [Finset.disjoint_left]; intro g hg1 hg2
    have hneY : g.Nonempty := by
      simp only [SY, mapGroup, mem_image] at hg1; rcases hg1 with ⟨g0, hg0, rfl⟩
      exact (hne_g g0 hg0).image _
    exact ne_of_disjoint_nonempty (hY_disj g hg1 g hg2) hneY rfl
  have hD0X : Disjoint S0 SX := Disjoint.mono_right (by intro x hx; simp [hx]) hD0
  have hD0XY : Disjoint (S0 ∪ SX) SY := by
    rw [Finset.disjoint_union_left]
    exact ⟨Disjoint.mono_right (by intro x hx; simp [hx]) hD0,
      Disjoint.mono_right (by intro x hx; simp [hx]) hDX⟩
  have hD0XY2 : Disjoint (S0 ∪ SX ∪ SY) SXY := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
    exact ⟨⟨Disjoint.mono_right (by intro x hx; simp [hx]) hD0,
      Disjoint.mono_right (by intro x hx; simp [hx]) hDX⟩, hDY⟩
  have hdisj_map : ∀ (f : Iso), ∀ g ∈ mapGroup f S0, ∀ h ∈ mapGroup f S0, g ≠ h → Disjoint g h := by
    intro f g hg h hh hne
    simp only [mapGroup, mem_image] at hg hh
    rcases hg with ⟨g0, hg0, rfl⟩; rcases hh with ⟨h0, hh0, rfl⟩
    have hne0 : g0 ≠ h0 := fun heq => hne (by rw [heq])
    have hd0 := q_disj g0 hg0 h0 hh0 hne0
    rw [Finset.disjoint_left] at hd0 ⊢
    intro b hb1 hb2
    rw [mem_image] at hb1 hb2
    rcases hb1 with ⟨b1, hb1, rfl⟩; rcases hb2 with ⟨b2, hb2, heq⟩
    have := f.applyBox_injective heq; subst this
    exact hd0 hb1 hb2
  refine ⟨by simp [fullGroups, C], ?_, ?_, ?_, ?_⟩
  · -- pairwise disjoint
    intro g hg h hh hne
    change g ∈ insert C (S0 ∪ SX ∪ SY ∪ SXY) at hg
    change h ∈ insert C (S0 ∪ SX ∪ SY ∪ SXY) at hh
    rw [mem_insert] at hg hh
    rcases hg with rfl | hg <;> rcases hh with rfl | hh
    · exact absurd rfl hne
    · exact hC_disj h hh
    · exact (hC_disj g hg).symm
    · simp only [mem_union] at hg hh
      rcases hg with ((hg | hg) | hg) | hg <;> rcases hh with ((hh | hh) | hh) | hh
      · exact q_disj g hg h hh hne
      · exact h0_disj g hg h (mem_union_left _ (mem_union_left _ hh))
      · exact h0_disj g hg h (mem_union_left _ (mem_union_right _ hh))
      · exact h0_disj g hg h (mem_union_right _ hh)
      · exact (h0_disj h hh g (mem_union_left _ (mem_union_left _ hg))).symm
      · exact hdisj_map isoReflX g hg h hh hne
      · exact hX_disj g hg h (mem_union_left _ hh)
      · exact hX_disj g hg h (mem_union_right _ hh)
      · exact (h0_disj h hh g (mem_union_left _ (mem_union_right _ hg))).symm
      · exact (hX_disj h hh g (mem_union_left _ hg)).symm
      · exact hdisj_map isoReflY g hg h hh hne
      · exact hY_disj g hg h hh
      · exact (h0_disj h hh g (mem_union_right _ hg)).symm
      · exact (hX_disj h hh g (mem_union_right _ hg)).symm
      · exact (hY_disj h hh g hg).symm
      · exact hdisj_map isoReflXY g hg h hh hne
  · -- structure
    intro g hg
    change g ∈ insert C (S0 ∪ SX ∪ SY ∪ SXY) at hg
    rw [mem_insert] at hg
    rcases hg with rfl | hg
    · exact ⟨m + 1, by omega, central_card (m + 1), Or.inl ⟨rfl, rfl⟩⟩
    · simp only [mem_union] at hg
      rcases hg with ((hg | hg) | hg) | hg
      · obtain ⟨s, hs1, _, hcard, hhid⟩ := q_struct g hg
        exact ⟨s, by omega, hcard, Or.inr hhid⟩
      · simp only [SX, mapGroup, mem_image] at hg; rcases hg with ⟨g0, hg0, rfl⟩
        obtain ⟨s, hs1, _, hcard, hhid⟩ := q_struct g0 hg0
        exact ⟨s, by omega,
          by rw [Finset.card_image_of_injective _ isoReflX.applyBox_injective]; exact hcard,
          Or.inr (isHidden_image s isoReflX hhid)⟩
      · simp only [SY, mapGroup, mem_image] at hg; rcases hg with ⟨g0, hg0, rfl⟩
        obtain ⟨s, hs1, _, hcard, hhid⟩ := q_struct g0 hg0
        exact ⟨s, by omega,
          by rw [Finset.card_image_of_injective _ isoReflY.applyBox_injective]; exact hcard,
          Or.inr (isHidden_image s isoReflY hhid)⟩
      · simp only [SXY, mapGroup, mem_image] at hg; rcases hg with ⟨g0, hg0, rfl⟩
        obtain ⟨s, hs1, _, hcard, hhid⟩ := q_struct g0 hg0
        exact ⟨s, by omega,
          by rw [Finset.card_image_of_injective _ isoReflXY.applyBox_injective]; exact hcard,
          Or.inr (isHidden_image s isoReflXY hhid)⟩
  · -- filter counts
    intro r hr1 hr2
    change ((insert C (S0 ∪ SX ∪ SY ∪ SXY)).filter fun g => g.card = 4 * (m + 2 - r)).card = 4 ^ (r - 1)
    rw [filter_insert, filter_union, filter_union, filter_union]
    have hC_card : C.card = 4 * (m + 1) := central_card (m + 1)
    by_cases hr_one : r = 1
    · subst hr_one
      have hsub : m + 2 - 1 = m + 1 := by omega
      simp only [hsub, hC_card, ↓reduceIte, Nat.sub_self, pow_zero]
      have hempty : ∀ S' ∈ [S0, SX, SY, SXY], (S'.filter fun g => g.card = 4 * (m + 1)) = ∅ := by
        intro S' hS'
        rw [Finset.filter_eq_empty_iff]
        intro g hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hS'
        rcases hS' with rfl | rfl | rfl | rfl
        · obtain ⟨s', _, hs'2, hc, _⟩ := q_struct g hg; omega
        · simp only [SX, mapGroup, mem_image] at hg; rcases hg with ⟨g0, hg0, rfl⟩
          obtain ⟨s', _, hs'2, hc, _⟩ := q_struct g0 hg0
          rw [Finset.card_image_of_injective _ isoReflX.applyBox_injective]; omega
        · simp only [SY, mapGroup, mem_image] at hg; rcases hg with ⟨g0, hg0, rfl⟩
          obtain ⟨s', _, hs'2, hc, _⟩ := q_struct g0 hg0
          rw [Finset.card_image_of_injective _ isoReflY.applyBox_injective]; omega
        · simp only [SXY, mapGroup, mem_image] at hg; rcases hg with ⟨g0, hg0, rfl⟩
          obtain ⟨s', _, hs'2, hc, _⟩ := q_struct g0 hg0
          rw [Finset.card_image_of_injective _ isoReflXY.applyBox_injective]; omega
      rw [hempty S0 (by simp), hempty SX (by simp), hempty SY (by simp), hempty SXY (by simp)]
      simp
    · have hne_card : ¬ C.card = 4 * (m + 2 - r) := by omega
      simp only [hne_card, ↓reduceIte]
      have fD0X : Disjoint (S0.filter fun g => g.card = 4 * (m + 2 - r))
          (SX.filter fun g => g.card = 4 * (m + 2 - r)) :=
        Disjoint.mono (filter_subset _ _) (filter_subset _ _) hD0X
      have fD0XY : Disjoint ((S0.filter fun g => g.card = 4 * (m + 2 - r)) ∪
          (SX.filter fun g => g.card = 4 * (m + 2 - r)))
          (SY.filter fun g => g.card = 4 * (m + 2 - r)) := by
        rw [← filter_union]
        exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) hD0XY
      have fD0XY2 : Disjoint ((S0.filter fun g => g.card = 4 * (m + 2 - r)) ∪
          (SX.filter fun g => g.card = 4 * (m + 2 - r)) ∪
          (SY.filter fun g => g.card = 4 * (m + 2 - r)))
          (SXY.filter fun g => g.card = 4 * (m + 2 - r)) := by
        rw [← filter_union, ← filter_union]
        exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) hD0XY2
      rw [card_union_of_disjoint fD0XY2, card_union_of_disjoint fD0XY, card_union_of_disjoint fD0X]
      simp only [SX, SY, SXY, card_filter_mapGroup]
      rw [q_filt (m + 2 - r) (by omega) (by omega),
        show m - (m + 2 - r) = r - 2 by omega,
        show r - 1 = (r - 2) + 1 by omega, pow_succ]
      omega
  · -- total cardinality
    change (insert C (S0 ∪ SX ∪ SY ∪ SXY)).card = (4 ^ (m + 1) - 1) / 3
    rw [card_insert_of_notMem hC_not, card_union_of_disjoint hD0XY2,
      card_union_of_disjoint hD0XY, card_union_of_disjoint hD0X]
    simp only [SX, SY, SXY, card_mapGroup]
    dsimp only [S0] at *
    have h4 : 4 ^ (m + 1) = 4 * 4 ^ m := by rw [pow_succ']
    omega

/-! ## Section 5: Face verification, tiling completeness, and main theorem -/

lemma walls_union (s t : Finset Stick) : walls (s ∪ t) = walls s ∪ walls t :=
  Finset.union_biUnion

lemma wall_pos_of_mirror4 {q : Finset Stick} (hq : ∀ u ∈ q, 0 < u.1.1 ∧ 0 < u.1.2)
    {w : Stick} (hw : w ∈ walls (mirror4 q))
    (hpos : (w.2 = true ∧ 0 ≤ w.1.1 ∧ 1 ≤ w.1.2) ∨ (w.2 = false ∧ 1 ≤ w.1.1 ∧ 0 ≤ w.1.2)) :
    w ∈ walls q ∨ w = ((0, 1), true) := by
  rw [mem_walls_iff] at hw
  rcases hw with ⟨u, hu, huw⟩
  simp only [mirror4, mem_union, mem_image] at hu
  rcases hu with (((hsp | huq) | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
  · simp only [spine, mem_insert, mem_singleton] at hsp
    rcases hsp with rfl | rfl | rfl
    · rcases huw with ⟨h0, _⟩ | ⟨_, hw2, h1 | h1⟩
      · cases h0
      · rcases w with ⟨⟨wx, wy⟩, wb⟩; simp at hw2 h1 hpos; omega
      · rcases w with ⟨⟨wx, wy⟩, wb⟩; simp at hw2 h1 hpos; omega
    · rcases huw with ⟨_, hw2, h1 | h1⟩ | ⟨h0, _⟩
      · rcases w with ⟨⟨wx, wy⟩, wb⟩; simp at hw2 h1 hpos; omega
      · rcases w with ⟨⟨wx, wy⟩, wb⟩; simp at hw2 h1; subst hw2; rcases h1 with ⟨rfl, rfl⟩; right; rfl
      · cases h0
    · rcases huw with ⟨_, hw2, h1 | h1⟩ | ⟨h0, _⟩
      · rcases w with ⟨⟨wx, wy⟩, wb⟩; simp at hw2 h1 hpos; omega
      · rcases w with ⟨⟨wx, wy⟩, wb⟩; simp at hw2 h1 hpos; omega
      · cases h0
  · left; rw [mem_walls_iff]; exact ⟨u, huq, huw⟩
  · have hz' := hq z hz
    rcases z with ⟨⟨zx, zy⟩, _ | _⟩ <;> rcases w with ⟨⟨wx, wy⟩, _ | _⟩ <;>
      simp [isoReflX, isoRefl, Iso.applyStick, Iso.applyPt] at huw hpos hz' <;> omega
  · have hz' := hq z hz
    rcases z with ⟨⟨zx, zy⟩, _ | _⟩ <;> rcases w with ⟨⟨wx, wy⟩, _ | _⟩ <;>
      simp [isoReflY, isoRefl, Iso.applyStick, Iso.applyPt] at huw hpos hz' <;> omega
  · have hz' := hq z hz
    rcases z with ⟨⟨zx, zy⟩, _ | _⟩ <;> rcases w with ⟨⟨wx, wy⟩, _ | _⟩ <;>
      simp [isoReflXY, isoRefl, Iso.applyStick, Iso.applyPt] at huw hpos hz' <;> omega

lemma wall_bounds_Q {m : ℕ} {w : Stick} (hw : w ∈ walls (Q (2 ^ (m + 2)))) :
    let t : ℤ := (2 : ℤ) ^ (m + 1)
    (w.2 = true ∧ 0 ≤ w.1.1 ∧ w.1.1 ≤ t - 1 ∧ 1 ≤ w.1.2 ∧ w.1.2 ≤ t ∧
      (w.1.1 = t - 1 → w.1.2 = t)) ∨
    (w.2 = false ∧ 1 ≤ w.1.1 ∧ w.1.1 ≤ t - 1 ∧ 0 ≤ w.1.2 ∧ w.1.2 ≤ t - 1) := by
  have hm := quadInv_all m
  rw [mem_walls_iff] at hw
  rcases hw with ⟨u, hu, huw⟩
  have hb := hm.bounds (2 ^ (m + 2)) (by have := two_pow_nat_ge_four m; omega) (le_refl _) u hu
  rcases u with ⟨⟨ux, uy⟩, _ | _⟩
  · rcases huw with ⟨h0, _⟩ | ⟨_, hw2, h1 | h1⟩
    · cases h0
    · right; have huy := hb.2.2.2.2.1 rfl
      rcases w with ⟨⟨wx, wy⟩, wb⟩; simp at hw2 h1 hb ⊢; exact ⟨hw2, by omega, by omega, by omega, by omega⟩
    · right; have huy := hb.2.2.2.2.1 rfl
      rcases w with ⟨⟨wx, wy⟩, wb⟩; simp at hw2 h1 hb ⊢; exact ⟨hw2, by omega, by omega, by omega, by omega⟩
  · rcases huw with ⟨_, hw2, h1 | h1⟩ | ⟨h0, _⟩
    · left; rcases w with ⟨⟨wx, wy⟩, wb⟩; simp at hw2 h1 hb ⊢
      refine ⟨hw2, by omega, by omega, by omega, by omega, fun h => ?_⟩
      omega
    · left; rcases w with ⟨⟨wx, wy⟩, wb⟩; simp at hw2 h1 hb ⊢
      refine ⟨hw2, by omega, by omega, by omega, by omega, fun h => ?_⟩
      have := hb.2.2.2.2 (by omega); omega
    · cases h0

lemma wall_stage_succ_T2_iff (m : ℕ) {w : Stick}
    (hw : (w.2 = true ∧ 0 ≤ w.1.1 ∧ 1 ≤ w.1.2) ∨ (w.2 = false ∧ 1 ≤ w.1.1 ∧ 0 ≤ w.1.2)) :
    (isoT2 ((2 : ℤ) ^ (m + 1))).applyWall w ∈ walls (stage (2 ^ (m + 3))) ↔
      w ∈ walls (stage (2 ^ (m + 2))) := by
  set t : ℤ := (2 : ℤ) ^ (m + 1)
  set N : ℕ := 2 ^ (m + 2)
  have hm := quadInv_all m
  have ht2 : 2 ≤ t := two_pow_ge_two m
  have hN4 : 4 ≤ N := two_pow_nat_ge_four m
  have hQ2 : Q (2 ^ (m + 3)) = QRec m N := Q_pow2_succ hm
  have hmin : min (N + 1) (2 ^ (m + 2)) = N := by omega
  have hpos' : (((isoT2 t).applyWall w).2 = true ∧ 0 ≤ ((isoT2 t).applyWall w).1.1 ∧
      1 ≤ ((isoT2 t).applyWall w).1.2) ∨
      (((isoT2 t).applyWall w).2 = false ∧ 1 ≤ ((isoT2 t).applyWall w).1.1 ∧
      0 ≤ ((isoT2 t).applyWall w).1.2) := by
    rcases w with ⟨⟨wx, wy⟩, _ | _⟩ <;> simp [isoT2, Iso.applyWall, Iso.applyPt] at hw ⊢ <;> omega
  constructor
  · intro h
    rw [stage_eq_mirror4 (by have : 4 ≤ 2 ^ (m + 3) := two_pow_nat_ge_four (m + 1); omega)] at h
    rcases wall_pos_of_mirror4 (fun u hu => ⟨(mem_Q_iff.1 hu).2.1, (mem_Q_iff.1 hu).2.2⟩) h hpos' with
      h | heq
    · rw [hQ2] at h
      simp only [QRec, hmin, walls_union, mem_union] at h
      rcases h with (((hQN | hC) | hT2) | hT3) | hT4
      · have hb := wall_bounds_Q hQN
        rcases w with ⟨⟨wx, wy⟩, _ | _⟩ <;> simp [isoT2, Iso.applyWall, Iso.applyPt] at hw hb <;> omega
      · rw [mem_walls_iff] at hC
        rcases hC with ⟨u, hu, huw⟩
        simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl
        · rcases w with ⟨⟨wx, wy⟩, _ | _⟩ <;> (simp [isoT2, Iso.applyWall, Iso.applyPt] at hw huw; try omega)
        · have hw0 : w = ((0, 1), true) := by
            rcases w with ⟨⟨wx, wy⟩, _ | _⟩ <;> (simp [isoT2, Iso.applyWall, Iso.applyPt] at hw huw ⊢; try omega)
          rw [hw0]
          exact (wall_mem_of_stick (spine_subset_stage (by omega) (by decide : ((0, 1), true) ∈ spine))).1 rfl |>.2
      · rw [(isoT2 t).applyWall_mem_walls_iff] at hT2
        exact walls_mono (fun z hz => (mem_Q_iff.1 hz).1) hT2
      · have h3 : (isoT3 t).inv.applyWall ((isoT2 t).applyWall w) ∈ walls (Q N) := by
          rw [← (isoT3 t).applyWall_mem_walls_iff, (isoT3 t).applyWall_inv_right]; exact hT3
        have hb := wall_bounds_Q h3
        rcases w with ⟨⟨wx, wy⟩, _ | _⟩ <;>
          simp [isoT2, isoT3, Iso.inv, Iso.applyWall, Iso.applyPt] at hw hb <;> omega
      · have h4 : (isoT4 t).inv.applyWall ((isoT2 t).applyWall w) ∈ walls (Q N) := by
          rw [← (isoT4 t).applyWall_mem_walls_iff, (isoT4 t).applyWall_inv_right]; exact hT4
        have hb := wall_bounds_Q h4
        rcases w with ⟨⟨wx, wy⟩, _ | _⟩ <;>
          simp [isoT2, isoT4, Iso.inv, Iso.applyWall, Iso.applyPt] at hw hb <;> omega
    · rcases w with ⟨⟨wx, wy⟩, _ | _⟩ <;> (simp [isoT2, Iso.applyWall, Iso.applyPt] at hw heq; try omega)
  · intro h
    rw [stage_eq_mirror4 (by omega)] at h
    rcases wall_pos_of_mirror4 (fun u hu => ⟨(mem_Q_iff.1 hu).2.1, (mem_Q_iff.1 hu).2.2⟩) h hw with
      hQN | rfl
    · apply walls_mono (show (Q N).image (isoT2 t).applyStick ⊆ stage (2 ^ (m + 3)) by
        intro z hz; apply (mem_Q_iff.1 _).1; rw [hQ2]
        simp only [QRec, mem_union]; left; left; right; exact hz)
      rwa [(isoT2 t).applyWall_mem_walls_iff]
    · have hmem : ((t, t + 1), true) ∈ stage (2 ^ (m + 3)) := by
        apply (mem_Q_iff.1 _).1; rw [hQ2]; simp [QRec, t]
      have heq : (isoT2 t).applyWall ((0, 1), true) = ((t, t + 1), true) := by
        simp [isoT2, Iso.applyWall, Iso.applyPt]
      rw [heq]
      exact (wall_mem_of_stick hmem).1 rfl |>.2

lemma wall_stage_succ_T3_iff (m : ℕ) {w : Stick}
    (hw : (w.2 = true ∧ 0 ≤ w.1.1 ∧ w.1.1 ≤ (2 : ℤ) ^ (m + 1) - 1 ∧ 1 ≤ w.1.2) ∨
      (w.2 = false ∧ 1 ≤ w.1.1 ∧ w.1.1 ≤ (2 : ℤ) ^ (m + 1) - 1 ∧ 0 ≤ w.1.2)) :
    (isoT3 ((2 : ℤ) ^ (m + 1))).applyWall w ∈ walls (stage (2 ^ (m + 3))) ↔
      w ∈ walls (stage (2 ^ (m + 2))) := by
  set t : ℤ := (2 : ℤ) ^ (m + 1)
  set N : ℕ := 2 ^ (m + 2)
  have hm := quadInv_all m
  have ht2 : 2 ≤ t := two_pow_ge_two m
  have hN4 : 4 ≤ N := two_pow_nat_ge_four m
  have hQ2 : Q (2 ^ (m + 3)) = QRec m N := Q_pow2_succ hm
  have hmin : min (N + 1) (2 ^ (m + 2)) = N := by omega
  have hpos' : (((isoT3 t).applyWall w).2 = true ∧ 0 ≤ ((isoT3 t).applyWall w).1.1 ∧
      1 ≤ ((isoT3 t).applyWall w).1.2) ∨
      (((isoT3 t).applyWall w).2 = false ∧ 1 ≤ ((isoT3 t).applyWall w).1.1 ∧
      0 ≤ ((isoT3 t).applyWall w).1.2) := by
    rcases w with ⟨⟨wx, wy⟩, _ | _⟩ <;> simp [isoT3, Iso.applyWall, Iso.applyPt] at hw ⊢ <;> omega
  have hpos : (w.2 = true ∧ 0 ≤ w.1.1 ∧ 1 ≤ w.1.2) ∨ (w.2 = false ∧ 1 ≤ w.1.1 ∧ 0 ≤ w.1.2) := by
    rcases hw with h | h
    · left; exact ⟨h.1, h.2.1, h.2.2.2⟩
    · right; exact ⟨h.1, h.2.1, h.2.2.2⟩
  constructor
  · intro h
    rw [stage_eq_mirror4 (by have : 4 ≤ 2 ^ (m + 3) := two_pow_nat_ge_four (m + 1); omega)] at h
    rcases wall_pos_of_mirror4 (fun u hu => ⟨(mem_Q_iff.1 hu).2.1, (mem_Q_iff.1 hu).2.2⟩) h hpos' with
      h | heq
    · rw [hQ2] at h
      simp only [QRec, hmin, walls_union, mem_union] at h
      rcases h with (((hQN | hC) | hT2) | hT3) | hT4
      · have hb := wall_bounds_Q hQN
        rcases w with ⟨⟨wx, wy⟩, _ | _⟩ <;> simp [isoT3, Iso.applyWall, Iso.applyPt] at hw hb <;> omega
      · rw [mem_walls_iff] at hC
        rcases hC with ⟨u, hu, huw⟩
        simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl
        · rcases w with ⟨⟨wx, wy⟩, _ | _⟩ <;> (simp [isoT3, Iso.applyWall, Iso.applyPt] at hw huw; try omega)
        · have hw0 : w = ((0, 1), true) := by
            rcases w with ⟨⟨wx, wy⟩, _ | _⟩ <;> (simp [isoT3, Iso.applyWall, Iso.applyPt] at hw huw ⊢; try omega)
          rw [hw0]
          exact (wall_mem_of_stick (spine_subset_stage (by omega) (by decide : ((0, 1), true) ∈ spine))).1 rfl |>.2
      · have h2 : (isoT2 t).inv.applyWall ((isoT3 t).applyWall w) ∈ walls (Q N) := by
          rw [← (isoT2 t).applyWall_mem_walls_iff, (isoT2 t).applyWall_inv_right]; exact hT2
        have hb := wall_bounds_Q h2
        rcases w with ⟨⟨wx, wy⟩, _ | _⟩ <;>
          simp [isoT2, isoT3, Iso.inv, Iso.applyWall, Iso.applyPt] at hw hb <;> omega
      · rw [(isoT3 t).applyWall_mem_walls_iff] at hT3
        exact walls_mono (fun z hz => (mem_Q_iff.1 hz).1) hT3
      · have h4 : (isoT4 t).inv.applyWall ((isoT3 t).applyWall w) ∈ walls (Q N) := by
          rw [← (isoT4 t).applyWall_mem_walls_iff, (isoT4 t).applyWall_inv_right]; exact hT4
        have hb := wall_bounds_Q h4
        rcases w with ⟨⟨wx, wy⟩, _ | _⟩ <;>
          simp [isoT3, isoT4, Iso.inv, Iso.applyWall, Iso.applyPt] at hw hb <;> omega
    · rcases w with ⟨⟨wx, wy⟩, _ | _⟩ <;> (simp [isoT3, Iso.applyWall, Iso.applyPt] at hw heq; try omega)
  · intro h
    rw [stage_eq_mirror4 (by omega)] at h
    rcases wall_pos_of_mirror4 (fun u hu => ⟨(mem_Q_iff.1 hu).2.1, (mem_Q_iff.1 hu).2.2⟩) h hpos with
      hQN | rfl
    · apply walls_mono (show (Q N).image (isoT3 t).applyStick ⊆ stage (2 ^ (m + 3)) by
        intro z hz; apply (mem_Q_iff.1 _).1; rw [hQ2]
        simp only [QRec, mem_union]; left; right; exact hz)
      rwa [(isoT3 t).applyWall_mem_walls_iff]
    · have hmem : ((t, t + 1), true) ∈ stage (2 ^ (m + 3)) := by
        apply (mem_Q_iff.1 _).1; rw [hQ2]; simp [QRec, t]
      have heq : (isoT3 t).applyWall ((0, 1), true) = ((t - 1, t + 1), true) := by
        simp [isoT3, Iso.applyWall, Iso.applyPt]; try omega
      rw [heq]
      exact (wall_mem_of_stick hmem).1 rfl |>.1

lemma wall_stage_succ_T4_iff (m : ℕ) {w : Stick}
    (hw : (w.2 = true ∧ 0 ≤ w.1.1 ∧ w.1.1 ≤ (2 : ℤ) ^ (m + 1) - 1 ∧ 1 ≤ w.1.2) ∨
      (w.2 = false ∧ 1 ≤ w.1.1 ∧ w.1.1 ≤ (2 : ℤ) ^ (m + 1) - 1 ∧ 0 ≤ w.1.2)) :
    (isoT4 ((2 : ℤ) ^ (m + 1))).applyWall w ∈ walls (stage (2 ^ (m + 3))) ↔
      w ∈ walls (stage (2 ^ (m + 2))) := by
  set t : ℤ := (2 : ℤ) ^ (m + 1)
  set N : ℕ := 2 ^ (m + 2)
  have hm := quadInv_all m
  have ht2 : 2 ≤ t := two_pow_ge_two m
  have hN4 : 4 ≤ N := two_pow_nat_ge_four m
  have hQ2 : Q (2 ^ (m + 3)) = QRec m N := Q_pow2_succ hm
  have hmin : min (N + 1) (2 ^ (m + 2)) = N := by omega
  have hpos' : (((isoT4 t).applyWall w).2 = true ∧ 0 ≤ ((isoT4 t).applyWall w).1.1 ∧
      1 ≤ ((isoT4 t).applyWall w).1.2) ∨
      (((isoT4 t).applyWall w).2 = false ∧ 1 ≤ ((isoT4 t).applyWall w).1.1 ∧
      0 ≤ ((isoT4 t).applyWall w).1.2) := by
    rcases w with ⟨⟨wx, wy⟩, _ | _⟩ <;> simp [isoT4, Iso.applyWall, Iso.applyPt] at hw ⊢ <;> omega
  have hpos : (w.2 = true ∧ 0 ≤ w.1.1 ∧ 1 ≤ w.1.2) ∨ (w.2 = false ∧ 1 ≤ w.1.1 ∧ 0 ≤ w.1.2) := by
    rcases hw with h | h
    · left; exact ⟨h.1, h.2.1, h.2.2.2⟩
    · right; exact ⟨h.1, h.2.1, h.2.2.2⟩
  constructor
  · intro h
    rw [stage_eq_mirror4 (by have : 4 ≤ 2 ^ (m + 3) := two_pow_nat_ge_four (m + 1); omega)] at h
    rcases wall_pos_of_mirror4 (fun u hu => ⟨(mem_Q_iff.1 hu).2.1, (mem_Q_iff.1 hu).2.2⟩) h hpos' with
      h | heq
    · rw [hQ2] at h
      simp only [QRec, hmin, walls_union, mem_union] at h
      rcases h with (((hQN | hC) | hT2) | hT3) | hT4
      · have hb := wall_bounds_Q hQN
        rcases w with ⟨⟨wx, wy⟩, _ | _⟩
        · simp [isoT4, Iso.applyWall, Iso.applyPt] at hw hb
          have : wy = 0 := by omega
          have := hb.2.2.2.2 (by omega); omega
        · simp [isoT4, Iso.applyWall, Iso.applyPt] at hw hb; omega
      · rw [mem_walls_iff] at hC
        rcases hC with ⟨u, hu, huw⟩
        simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl
        · have hw0 : w = ((0, 1), true) := by
            rcases w with ⟨⟨wx, wy⟩, _ | _⟩ <;> (simp [isoT4, Iso.applyWall, Iso.applyPt] at hw huw ⊢; try omega)
          rw [hw0]
          exact (wall_mem_of_stick (spine_subset_stage (by omega) (by decide : ((0, 1), true) ∈ spine))).1 rfl |>.2
        · rcases w with ⟨⟨wx, wy⟩, _ | _⟩ <;> (simp [isoT4, Iso.applyWall, Iso.applyPt] at hw huw; try omega)
      · have h2 : (isoT2 t).inv.applyWall ((isoT4 t).applyWall w) ∈ walls (Q N) := by
          rw [← (isoT2 t).applyWall_mem_walls_iff, (isoT2 t).applyWall_inv_right]; exact hT2
        have hb := wall_bounds_Q h2
        rcases w with ⟨⟨wx, wy⟩, _ | _⟩ <;>
          simp [isoT2, isoT4, Iso.inv, Iso.applyWall, Iso.applyPt] at hw hb <;> omega
      · have h3 : (isoT3 t).inv.applyWall ((isoT4 t).applyWall w) ∈ walls (Q N) := by
          rw [← (isoT3 t).applyWall_mem_walls_iff, (isoT3 t).applyWall_inv_right]; exact hT3
        have hb := wall_bounds_Q h3
        rcases w with ⟨⟨wx, wy⟩, _ | _⟩ <;>
          simp [isoT3, isoT4, Iso.inv, Iso.applyWall, Iso.applyPt] at hw hb <;> omega
      · rw [(isoT4 t).applyWall_mem_walls_iff] at hT4
        exact walls_mono (fun z hz => (mem_Q_iff.1 hz).1) hT4
    · rcases w with ⟨⟨wx, wy⟩, _ | _⟩ <;> (simp [isoT4, Iso.applyWall, Iso.applyPt] at hw heq; try omega)
  · intro h
    rw [stage_eq_mirror4 (by omega)] at h
    rcases wall_pos_of_mirror4 (fun u hu => ⟨(mem_Q_iff.1 hu).2.1, (mem_Q_iff.1 hu).2.2⟩) h hpos with
      hQN | rfl
    · apply walls_mono (show (Q N).image (isoT4 t).applyStick ⊆ stage (2 ^ (m + 3)) by
        intro z hz; apply (mem_Q_iff.1 _).1; rw [hQ2]
        simp only [QRec, mem_union]; right; rwa [show min (N + 1) N = N by omega])
      rwa [(isoT4 t).applyWall_mem_walls_iff]
    · have hmem : ((t, t), false) ∈ stage (2 ^ (m + 3)) := by
        apply (mem_Q_iff.1 _).1; rw [hQ2]; simp [QRec, t]
      have heq : (isoT4 t).applyWall ((0, 1), true) = ((t, t - 1), false) := by
        simp [isoT4, Iso.applyWall, Iso.applyPt]; try omega
      rw [heq]
      exact (wall_mem_of_stick hmem).2 rfl |>.1

lemma no_wall_seam_vert (m : ℕ) {wy : ℤ} (hwy : (2 : ℤ) ^ (m + 1) + 1 ≤ wy) :
    (((2 : ℤ) ^ (m + 1), wy), false) ∉ walls (stage (2 ^ (m + 3))) := by
  set t : ℤ := (2 : ℤ) ^ (m + 1)
  set N : ℕ := 2 ^ (m + 2)
  have hm := quadInv_all m
  have ht2 : 2 ≤ t := two_pow_ge_two m
  have hQ2 : Q (2 ^ (m + 3)) = QRec m N := Q_pow2_succ hm
  have hmin : min (N + 1) (2 ^ (m + 2)) = N := by omega
  intro h
  rw [stage_eq_mirror4 (by have : 4 ≤ 2 ^ (m + 3) := two_pow_nat_ge_four (m + 1); omega)] at h
  rcases wall_pos_of_mirror4 (fun u hu => ⟨(mem_Q_iff.1 hu).2.1, (mem_Q_iff.1 hu).2.2⟩) h
      (Or.inr ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩) with h | heq
  · rw [hQ2] at h
    simp only [QRec, hmin, walls_union, mem_union] at h
    rcases h with (((hQN | hC) | hT2) | hT3) | hT4
    · have hb := wall_bounds_Q hQN; simp at hb; omega
    · rw [mem_walls_iff] at hC; rcases hC with ⟨u, hu, huw⟩
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl <;> (simp at huw; try omega)
    · have h2 : (isoT2 t).inv.applyWall ((t, wy), false) ∈ walls (Q N) := by
        rw [← (isoT2 t).applyWall_mem_walls_iff, (isoT2 t).applyWall_inv_right]; exact hT2
      have hb := wall_bounds_Q h2; simp [isoT2, Iso.inv, Iso.applyWall, Iso.applyPt] at hb; try omega
    · have h3 : (isoT3 t).inv.applyWall ((t, wy), false) ∈ walls (Q N) := by
        rw [← (isoT3 t).applyWall_mem_walls_iff, (isoT3 t).applyWall_inv_right]; exact hT3
      have hb := wall_bounds_Q h3; simp [isoT3, Iso.inv, Iso.applyWall, Iso.applyPt] at hb; try omega
    · have h4 : (isoT4 t).inv.applyWall ((t, wy), false) ∈ walls (Q N) := by
        rw [← (isoT4 t).applyWall_mem_walls_iff, (isoT4 t).applyWall_inv_right]; exact hT4
      have hb := wall_bounds_Q h4; simp [isoT4, Iso.inv, Iso.applyWall, Iso.applyPt] at hb; try omega
  · simp at heq

lemma no_wall_seam_horiz (m : ℕ) {wx : ℤ} (hwx : (2 : ℤ) ^ (m + 1) ≤ wx) :
    ((wx, (2 : ℤ) ^ (m + 1)), true) ∉ walls (stage (2 ^ (m + 3))) := by
  set t : ℤ := (2 : ℤ) ^ (m + 1)
  set N : ℕ := 2 ^ (m + 2)
  have hm := quadInv_all m
  have ht2 : 2 ≤ t := two_pow_ge_two m
  have hQ2 : Q (2 ^ (m + 3)) = QRec m N := Q_pow2_succ hm
  have hmin : min (N + 1) (2 ^ (m + 2)) = N := by omega
  intro h
  rw [stage_eq_mirror4 (by have : 4 ≤ 2 ^ (m + 3) := two_pow_nat_ge_four (m + 1); omega)] at h
  rcases wall_pos_of_mirror4 (fun u hu => ⟨(mem_Q_iff.1 hu).2.1, (mem_Q_iff.1 hu).2.2⟩) h
      (Or.inl ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩) with h | heq
  · rw [hQ2] at h
    simp only [QRec, hmin, walls_union, mem_union] at h
    rcases h with (((hQN | hC) | hT2) | hT3) | hT4
    · have hb := wall_bounds_Q hQN; simp at hb; omega
    · rw [mem_walls_iff] at hC; rcases hC with ⟨u, hu, huw⟩
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl <;> (simp at huw; try omega)
    · have h2 : (isoT2 t).inv.applyWall ((wx, t), true) ∈ walls (Q N) := by
        rw [← (isoT2 t).applyWall_mem_walls_iff, (isoT2 t).applyWall_inv_right]; exact hT2
      have hb := wall_bounds_Q h2; simp [isoT2, Iso.inv, Iso.applyWall, Iso.applyPt] at hb; try omega
    · have h3 : (isoT3 t).inv.applyWall ((wx, t), true) ∈ walls (Q N) := by
        rw [← (isoT3 t).applyWall_mem_walls_iff, (isoT3 t).applyWall_inv_right]; exact hT3
      have hb := wall_bounds_Q h3; simp [isoT3, Iso.inv, Iso.applyWall, Iso.applyPt] at hb; try omega
    · have h4 : (isoT4 t).inv.applyWall ((wx, t), true) ∈ walls (Q N) := by
        rw [← (isoT4 t).applyWall_mem_walls_iff, (isoT4 t).applyWall_inv_right]; exact hT4
      have hb := wall_bounds_Q h4; simp [isoT4, Iso.inv, Iso.applyWall, Iso.applyPt] at hb; try omega
  · simp at heq; omega

lemma face_transfer_q1 (m : ℕ) {b : Box}
    (hb : face (2 ^ (m + 2)) b)
    (hx1 : 1 ≤ b.x₀) (hx2 : b.x₁ ≤ (2 : ℤ) ^ (m + 1) - 1)
    (hy1 : 1 ≤ b.y₀) (_hy2 : b.y₁ ≤ (2 : ℤ) ^ (m + 1)) :
    face (2 ^ (m + 3)) ((isoT2 ((2 : ℤ) ^ (m + 1))).applyBox b) ∧
    face (2 ^ (m + 3)) ((isoT3 ((2 : ℤ) ^ (m + 1))).applyBox b) ∧
    face (2 ^ (m + 3)) ((isoT4 ((2 : ℤ) ^ (m + 1))).applyBox b) := by
  set t : ℤ := (2 : ℤ) ^ (m + 1)
  rcases hb with ⟨hbx, hby, hrim, hdisj⟩
  have hw_cond : ∀ w, (w ∈ rim b ∨ w ∈ interiorWalls b) →
      (w.2 = true ∧ 0 ≤ w.1.1 ∧ w.1.1 ≤ t - 1 ∧ 1 ≤ w.1.2) ∨
      (w.2 = false ∧ 1 ≤ w.1.1 ∧ w.1.1 ≤ t - 1 ∧ 0 ≤ w.1.2) := by
    intro w hw
    rcases hw with hw | hw
    · rw [mem_rim_iff] at hw
      rcases hw with ⟨h2, h3, h4, h5⟩ | ⟨h2, h3, h4, h5⟩
      · left; exact ⟨h2, by omega, by omega, by omega⟩
      · right; exact ⟨h2, by omega, by omega, by omega⟩
    · rw [mem_interiorWalls_iff] at hw
      rcases hw with ⟨h2, h3, h4, h5, h6⟩ | ⟨h2, h3, h4, h5, h6⟩
      · left; exact ⟨h2, by omega, by omega, by omega⟩
      · right; exact ⟨h2, by omega, by omega, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨hx', hy'⟩ := (isoT2 t).applyBox_lt hbx hby
    refine ⟨hx', hy', ?_, ?_⟩
    · intro w hw
      rw [← (isoT2 t).applyWall_inv_right w] at hw ⊢
      rw [(isoT2 t).applyWall_mem_rim_iff] at hw
      have hc := hw_cond _ (Or.inl hw)
      rw [wall_stage_succ_T2_iff m (hc.elim (fun h => Or.inl ⟨h.1, h.2.1, h.2.2.2⟩) (fun h => Or.inr ⟨h.1, h.2.1, h.2.2.2⟩))]
      exact hrim hw
    · rw [Finset.disjoint_left]; intro w hwi hws
      rw [← (isoT2 t).applyWall_inv_right w] at hwi hws
      rw [(isoT2 t).applyWall_mem_interiorWalls_iff] at hwi
      have hc := hw_cond _ (Or.inr hwi)
      rw [wall_stage_succ_T2_iff m (hc.elim (fun h => Or.inl ⟨h.1, h.2.1, h.2.2.2⟩) (fun h => Or.inr ⟨h.1, h.2.1, h.2.2.2⟩))] at hws
      exact Finset.disjoint_left.1 hdisj hwi hws
  · obtain ⟨hx', hy'⟩ := (isoT3 t).applyBox_lt hbx hby
    refine ⟨hx', hy', ?_, ?_⟩
    · intro w hw
      rw [← (isoT3 t).applyWall_inv_right w] at hw ⊢
      rw [(isoT3 t).applyWall_mem_rim_iff] at hw
      rw [wall_stage_succ_T3_iff m (hw_cond _ (Or.inl hw))]
      exact hrim hw
    · rw [Finset.disjoint_left]; intro w hwi hws
      rw [← (isoT3 t).applyWall_inv_right w] at hwi hws
      rw [(isoT3 t).applyWall_mem_interiorWalls_iff] at hwi
      rw [wall_stage_succ_T3_iff m (hw_cond _ (Or.inr hwi))] at hws
      exact Finset.disjoint_left.1 hdisj hwi hws
  · obtain ⟨hx', hy'⟩ := (isoT4 t).applyBox_lt hbx hby
    refine ⟨hx', hy', ?_, ?_⟩
    · intro w hw
      rw [← (isoT4 t).applyWall_inv_right w] at hw ⊢
      rw [(isoT4 t).applyWall_mem_rim_iff] at hw
      rw [wall_stage_succ_T4_iff m (hw_cond _ (Or.inl hw))]
      exact hrim hw
    · rw [Finset.disjoint_left]; intro w hwi hws
      rw [← (isoT4 t).applyWall_inv_right w] at hwi hws
      rw [(isoT4 t).applyWall_mem_interiorWalls_iff] at hwi
      rw [wall_stage_succ_T4_iff m (hw_cond _ (Or.inr hwi))] at hws
      exact Finset.disjoint_left.1 hdisj hwi hws

lemma face_centralLayer_succ (m : ℕ) :
    ∀ b ∈ centralLayer (m + 1), face (2 ^ (m + 3)) b := by
  set t : ℤ := (2 : ℤ) ^ (m + 1)
  set N : ℕ := 2 ^ (m + 2)
  have hm := quadInv_all m
  have ht2 : 2 ≤ t := two_pow_ge_two m
  have hN4 : 4 ≤ N := two_pow_nat_ge_four m
  have hQ2 : Q (2 ^ (m + 3)) = QRec m N := Q_pow2_succ hm
  have hmin : min (N + 1) (2 ^ (m + 2)) = N := by omega
  have hQN_sub : Q N ⊆ stage (2 ^ (m + 3)) :=
    fun z hz => (mem_Q_iff.1 (Q_mono (Nat.pow_le_pow_right (by norm_num) (by omega)) hz)).1
  have hT3_sub : (Q N).image (isoT3 t).applyStick ⊆ stage (2 ^ (m + 3)) := by
    intro z hz; apply (mem_Q_iff.1 _).1; rw [hQ2]; simp only [QRec, mem_union]; left; right; exact hz
  have hT4_sub : (Q N).image (isoT4 t).applyStick ⊆ stage (2 ^ (m + 3)) := by
    intro z hz; apply (mem_Q_iff.1 _).1; rw [hQ2]; simp only [QRec, hmin, mem_union]; right; exact hz
  have hU : face (2 ^ (m + 3)) ⟨-1, t, 1, 2 * t⟩ := by
    refine ⟨by dsimp only; omega, by dsimp only; omega, ?_, ?_⟩
    · intro w hw
      rw [mem_rim_iff] at hw
      rcases w with ⟨⟨wx, wy⟩, _ | _⟩
      · simp at hw
        rcases hw with ⟨hy1, hy2, rfl | rfl⟩
        · -- left rim x = -1: reflX of right rim x = 1
          have hR : ((1, wy), false) ∈ walls (stage (2 ^ (m + 3))) := by
            have hw0 : ((t - 1, wy - t), false) ∈ walls (Q N) := hm.right_wall (wy - t) (by omega) (by omega)
            have heq : (isoT3 t).applyWall ((t - 1, wy - t), false) = ((1, wy), false) := by
              simp [isoT3, Iso.applyWall, Iso.applyPt]; try omega
            rw [← heq]; exact walls_mono hT3_sub ((isoT3 t).applyWall_mem_walls_iff _ _ |>.2 hw0)
          have heq : isoReflX.applyWall ((1, wy), false) = ((-1, wy), false) := by
            simp [isoReflX, isoRefl, Iso.applyWall, Iso.applyPt]
          rw [← heq, ← stage_refl_inv true false (2 ^ (m + 3))]; exact (isoRefl true false).applyWall_mem_walls_iff _ _ |>.2 hR
        · have hw0 : ((t - 1, wy - t), false) ∈ walls (Q N) := hm.right_wall (wy - t) (by omega) (by omega)
          have heq : (isoT3 t).applyWall ((t - 1, wy - t), false) = ((1, wy), false) := by
            simp [isoT3, Iso.applyWall, Iso.applyPt]; try omega
          rw [← heq]; exact walls_mono hT3_sub ((isoT3 t).applyWall_mem_walls_iff _ _ |>.2 hw0)
      · simp at hw
        have hwx : wx = -1 ∨ wx = 0 := by omega
        rcases hw.2.2 with rfl | rfl
        · -- bottom rim y = t
          rcases hwx with rfl | rfl
          · have hR : ((0, t), true) ∈ walls (stage (2 ^ (m + 3))) :=
              walls_mono hQN_sub (hm.top_wall 0 (by omega) (by omega))
            have heq : isoReflX.applyWall ((0, t), true) = ((-1, t), true) := by
              simp [isoReflX, isoRefl, Iso.applyWall, Iso.applyPt]
            rw [← heq, ← stage_refl_inv true false (2 ^ (m + 3))]; exact (isoRefl true false).applyWall_mem_walls_iff _ _ |>.2 hR
          · exact walls_mono hQN_sub (hm.top_wall 0 (by omega) (by omega))
        · -- top rim y = 2t
          rcases hwx with rfl | rfl
          · have hR : ((0, 2 * t), true) ∈ walls (stage (2 ^ (m + 3))) := by
              have hw0 : ((t - 1, t), true) ∈ walls (Q N) := hm.top_wall (t - 1) (by omega) (by omega)
              have heq : (isoT3 t).applyWall ((t - 1, t), true) = ((0, 2 * t), true) := by
                simp [isoT3, Iso.applyWall, Iso.applyPt]; try omega
              rw [← heq]; exact walls_mono hT3_sub ((isoT3 t).applyWall_mem_walls_iff _ _ |>.2 hw0)
            have heq : isoReflX.applyWall ((0, 2 * t), true) = ((-1, 2 * t), true) := by
              simp [isoReflX, isoRefl, Iso.applyWall, Iso.applyPt]
            rw [← heq, ← stage_refl_inv true false (2 ^ (m + 3))]; exact (isoRefl true false).applyWall_mem_walls_iff _ _ |>.2 hR
          · have hw0 : ((t - 1, t), true) ∈ walls (Q N) := hm.top_wall (t - 1) (by omega) (by omega)
            have heq : (isoT3 t).applyWall ((t - 1, t), true) = ((0, 2 * t), true) := by
              simp [isoT3, Iso.applyWall, Iso.applyPt]; try omega
            rw [← heq]; exact walls_mono hT3_sub ((isoT3 t).applyWall_mem_walls_iff _ _ |>.2 hw0)
    · rw [Finset.disjoint_left]; intro w hwi hws
      rw [mem_interiorWalls_iff] at hwi
      rcases w with ⟨⟨wx, wy⟩, _ | _⟩
      · simp at hwi
        have hwx : wx = 0 := by omega
        subst hwx
        rw [mem_walls_iff] at hws
        rcases hws with ⟨u, hu, ⟨_, h0, _⟩ | ⟨hu2, _, hu1⟩⟩
        · cases h0
        · have hux : u.1.1 = 0 := by rcases u with ⟨⟨ux, uy⟩, ub⟩; dsimp only; rcases hu1 with h | h <;> simp at h <;> omega
          have hsp := stage_axis_subset_spine (by have : 4 ≤ 2 ^ (m + 3) := two_pow_nat_ge_four (m + 1); omega) u hu (Or.inl hux)
          simp only [spine, mem_insert, mem_singleton] at hsp
          rcases hsp with rfl | rfl | rfl <;> (simp at hu1 hu2; try omega)
      · simp at hwi
        have hwx : wx = -1 ∨ wx = 0 := by omega
        have h0 : ((0, wy), true) ∈ walls (stage (2 ^ (m + 3))) := by
          rcases hwx with rfl | rfl
          · have heq : isoReflX.applyWall ((-1, wy), true) = ((0, wy), true) := by
              simp [isoReflX, isoRefl, Iso.applyWall, Iso.applyPt]
            rw [← heq, ← stage_refl_inv true false (2 ^ (m + 3))]; exact (isoRefl true false).applyWall_mem_walls_iff _ _ |>.2 hws
          · exact hws
        have h_eq : (isoT3 t).applyWall ((t - 1, wy - t), true) = ((0, wy), true) := by
          simp [isoT3, Iso.applyWall, Iso.applyPt]; try omega
        rw [← h_eq, wall_stage_succ_T3_iff m (Or.inl ⟨rfl, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩)] at h0
        rw [stage_eq_mirror4 (by omega)] at h0
        rcases wall_pos_of_mirror4 (fun u hu => ⟨(mem_Q_iff.1 hu).2.1, (mem_Q_iff.1 hu).2.2⟩) h0
            (Or.inl ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩) with hQN | heq
        · have hb := wall_bounds_Q hQN; simp at hb; have := hb.2.2.2.2 rfl; omega
        · simp at heq; omega
  have hR : face (2 ^ (m + 3)) ⟨t - 1, -1, 2 * t - 1, 1⟩ := by
    refine ⟨by dsimp only; omega, by dsimp only; omega, ?_, ?_⟩
    · intro w hw
      rw [mem_rim_iff] at hw
      rcases w with ⟨⟨wx, wy⟩, _ | _⟩
      · simp at hw
        have hwy : wy = -1 ∨ wy = 0 := by omega
        rcases hw.2.2 with rfl | rfl
        · rcases hwy with rfl | rfl
          · have hU' : ((t - 1, 0), false) ∈ walls (stage (2 ^ (m + 3))) :=
              walls_mono hQN_sub (hm.right_wall 0 (by omega) (by omega))
            have heq : isoReflY.applyWall ((t - 1, 0), false) = ((t - 1, -1), false) := by
              simp [isoReflY, isoRefl, Iso.applyWall, Iso.applyPt]
            rw [← heq, ← stage_refl_inv false true (2 ^ (m + 3))]; exact (isoRefl false true).applyWall_mem_walls_iff _ _ |>.2 hU'
          · exact walls_mono hQN_sub (hm.right_wall 0 (by omega) (by omega))
        · rcases hwy with rfl | rfl
          · have hU' : ((2 * t - 1, 0), false) ∈ walls (stage (2 ^ (m + 3))) := by
              have hw0 : ((t - 1, t), true) ∈ walls (Q N) := hm.top_wall (t - 1) (by omega) (by omega)
              have heq : (isoT4 t).applyWall ((t - 1, t), true) = ((2 * t - 1, 0), false) := by
                simp [isoT4, Iso.applyWall, Iso.applyPt]; try omega
              rw [← heq]; exact walls_mono hT4_sub ((isoT4 t).applyWall_mem_walls_iff _ _ |>.2 hw0)
            have heq : isoReflY.applyWall ((2 * t - 1, 0), false) = ((2 * t - 1, -1), false) := by
              simp [isoReflY, isoRefl, Iso.applyWall, Iso.applyPt]
            rw [← heq, ← stage_refl_inv false true (2 ^ (m + 3))]; exact (isoRefl false true).applyWall_mem_walls_iff _ _ |>.2 hU'
          · have hw0 : ((t - 1, t), true) ∈ walls (Q N) := hm.top_wall (t - 1) (by omega) (by omega)
            have heq : (isoT4 t).applyWall ((t - 1, t), true) = ((2 * t - 1, 0), false) := by
              simp [isoT4, Iso.applyWall, Iso.applyPt]; try omega
            rw [← heq]; exact walls_mono hT4_sub ((isoT4 t).applyWall_mem_walls_iff _ _ |>.2 hw0)
      · simp at hw
        rcases hw with ⟨hx1, hx2, rfl | rfl⟩
        · have hU' : ((wx, 1), true) ∈ walls (stage (2 ^ (m + 3))) := by
            have hw0 : ((t - 1, wx - (t - 1)), false) ∈ walls (Q N) :=
              hm.right_wall (wx - (t - 1)) (by omega) (by omega)
            have heq : (isoT4 t).applyWall ((t - 1, wx - (t - 1)), false) = ((wx, 1), true) := by
              simp [isoT4, Iso.applyWall, Iso.applyPt]; try omega
            rw [← heq]; exact walls_mono hT4_sub ((isoT4 t).applyWall_mem_walls_iff _ _ |>.2 hw0)
          have heq : isoReflY.applyWall ((wx, 1), true) = ((wx, -1), true) := by
            simp [isoReflY, isoRefl, Iso.applyWall, Iso.applyPt]
          rw [← heq, ← stage_refl_inv false true (2 ^ (m + 3))]; exact (isoRefl false true).applyWall_mem_walls_iff _ _ |>.2 hU'
        · have hw0 : ((t - 1, wx - (t - 1)), false) ∈ walls (Q N) :=
            hm.right_wall (wx - (t - 1)) (by omega) (by omega)
          have heq : (isoT4 t).applyWall ((t - 1, wx - (t - 1)), false) = ((wx, 1), true) := by
            simp [isoT4, Iso.applyWall, Iso.applyPt]; try omega
          rw [← heq]; exact walls_mono hT4_sub ((isoT4 t).applyWall_mem_walls_iff _ _ |>.2 hw0)
    · rw [Finset.disjoint_left]; intro w hwi hws
      rw [mem_interiorWalls_iff] at hwi
      rcases w with ⟨⟨wx, wy⟩, _ | _⟩
      · simp at hwi
        have hwy : wy = -1 ∨ wy = 0 := by omega
        have h0 : ((wx, 0), false) ∈ walls (stage (2 ^ (m + 3))) := by
          rcases hwy with rfl | rfl
          · have heq : isoReflY.applyWall ((wx, -1), false) = ((wx, 0), false) := by
              simp [isoReflY, isoRefl, Iso.applyWall, Iso.applyPt]
            rw [← heq, ← stage_refl_inv false true (2 ^ (m + 3))]; exact (isoRefl false true).applyWall_mem_walls_iff _ _ |>.2 hws
          · exact hws
        have h_eq : (isoT4 t).applyWall ((t - 1, wx - (t - 1)), true) = ((wx, 0), false) := by
          simp [isoT4, Iso.applyWall, Iso.applyPt]; try omega
        rw [← h_eq, wall_stage_succ_T4_iff m (Or.inl ⟨rfl, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩)] at h0
        rw [stage_eq_mirror4 (by omega)] at h0
        rcases wall_pos_of_mirror4 (fun u hu => ⟨(mem_Q_iff.1 hu).2.1, (mem_Q_iff.1 hu).2.2⟩) h0
            (Or.inl ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩) with hQN | heq
        · have hb := wall_bounds_Q hQN; simp at hb; have := hb.2.2.2.2 rfl; omega
        · simp at heq; omega
      · simp at hwi
        have hwy : wy = 0 := by omega
        subst hwy
        rw [mem_walls_iff] at hws
        rcases hws with ⟨u, hu, ⟨hu2, _, hu1⟩ | ⟨_, h0, _⟩⟩
        · have huy : u.1.2 = 0 := by rcases u with ⟨⟨ux, uy⟩, ub⟩; dsimp only; rcases hu1 with h | h <;> simp at h <;> omega
          have hsp := stage_axis_subset_spine (by have : 4 ≤ 2 ^ (m + 3) := two_pow_nat_ge_four (m + 1); omega) u hu (Or.inr huy)
          simp only [spine, mem_insert, mem_singleton] at hsp
          rcases hsp with rfl | rfl | rfl <;> (simp at hu1 hu2; try omega)
        · cases h0
  intro b hb
  simp only [centralLayer, mem_insert, mem_singleton] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · exact hU
  · have heq : isoReflY.applyBox ⟨-1, t, 1, 2 * t⟩ = ⟨-1, -2 * t, 1, -t⟩ := by
      simp [isoReflY, isoRefl, Iso.applyBox, place, neg_mul]
    rw [← heq]
    exact isoReflY.face_of_stage_eq (stage_refl_inv false true _) hU
  · exact hR
  · have heq : isoReflX.applyBox ⟨t - 1, -1, 2 * t - 1, 1⟩ = ⟨1 - 2 * t, -1, 1 - t, 1⟩ := by
      simp [isoReflX, isoRefl, Iso.applyBox, place]
    rw [← heq]
    exact isoReflX.face_of_stage_eq (stage_refl_inv true false _) hR

lemma face_hiddenCross_succ (m : ℕ)
    (ihC : ∀ b ∈ central (m + 1), face (2 ^ (m + 2)) b) :
    ∀ b ∈ hiddenCross (m + 1) (isoHidden ((2 : ℤ) ^ (m + 1))), face (2 ^ (m + 3)) b := by
  set t : ℤ := (2 : ℤ) ^ (m + 1)
  set N : ℕ := 2 ^ (m + 2)
  have hm := quadInv_all m
  have ht2 : 2 ≤ t := two_pow_ge_two m
  have hN4 : 4 ≤ N := two_pow_nat_ge_four m
  have hQN_sub : Q N ⊆ stage (2 ^ (m + 3)) :=
    fun z hz => (mem_Q_iff.1 (Q_mono (Nat.pow_le_pow_right (by norm_num) (by omega)) hz)).1
  intro b hb
  simp only [hiddenCross, mem_image, mem_biUnion, mem_range] at hb
  rcases hb with ⟨b0, ⟨i, hi, hb0⟩, rfl⟩
  set s : ℤ := (2 : ℤ) ^ i
  have hs1 : 1 ≤ s := one_le_pow₀ (by norm_num)
  have hs2 : 2 * s ≤ t := by
    have : (2 : ℤ) ^ (i + 1) ≤ (2 : ℤ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ'] at this; exact this
  have hCU : face N ⟨-1, s, 1, 2 * s⟩ :=
    ihC _ (by simp only [central, mem_biUnion, mem_range]; exact ⟨i, hi, by simp [centralLayer, s]⟩)
  have hCR : face N ⟨s - 1, -1, 2 * s - 1, 1⟩ :=
    ihC _ (by simp only [central, mem_biUnion, mem_range]; exact ⟨i, hi, by simp [centralLayer, s]⟩)
  rcases hCU with ⟨_, _, hCU_rim, hCU_disj⟩
  rcases hCR with ⟨_, _, hCR_rim, hCR_disj⟩
  simp only [hiddenLayer, mem_insert, mem_singleton] at hb0
  rcases hb0 with rfl | rfl | rfl | rfl
  · -- Arm 1: ⟨t + 1 - 2s, t, t + 1 - s, t + 1⟩ (top half of T3(C_R))
    have hbox : (isoHidden t).applyBox ⟨2 - 2 * s, 0, 2 - s, 1⟩ = ⟨t + 1 - 2 * s, t, t + 1 - s, t + 1⟩ := by
      simp [isoHidden, Iso.applyBox, place, Box.mk.injEq]; omega
    rw [hbox]
    refine ⟨by dsimp only; omega, by dsimp only; omega, ?_, ?_⟩
    · intro w hw
      rw [mem_rim_iff] at hw
      rcases w with ⟨⟨wx, wy⟩, _ | _⟩
      · simp at hw
        have hwy : wy = t := by omega
        subst hwy
        by_cases hwx : wx = t
        · subst hwx
          have hmem : ((t, t), false) ∈ stage (2 ^ (m + 3)) := by
            apply (mem_Q_iff.1 _).1; rw [Q_pow2_succ hm]; simp [QRec, t]
          exact (wall_mem_of_stick hmem).2 rfl |>.2
        · have heq : (isoT3 t).applyWall ((t - wx, 0), false) = ((wx, t), false) := by
            simp [isoT3, Iso.applyWall, Iso.applyPt]; try omega
          rw [← heq, wall_stage_succ_T3_iff m (Or.inr ⟨rfl, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩)]
          exact hCR_rim (by rw [mem_rim_iff]; right; dsimp only; exact ⟨rfl, by omega, by omega, by omega⟩)
      · simp at hw
        rcases hw.2.2 with rfl | rfl
        · exact walls_mono hQN_sub (hm.top_wall wx (by omega) (by omega))
        · have heq : (isoT3 t).applyWall ((t - 1 - wx, 1), true) = ((wx, t + 1), true) := by
            simp [isoT3, Iso.applyWall, Iso.applyPt]; try omega
          rw [← heq, wall_stage_succ_T3_iff m (Or.inl ⟨rfl, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩)]
          exact hCR_rim (by rw [mem_rim_iff]; left; dsimp only; exact ⟨rfl, by omega, by omega, by omega⟩)
    · rw [Finset.disjoint_left]; intro w hwi hws
      rw [mem_interiorWalls_iff] at hwi
      rcases w with ⟨⟨wx, wy⟩, _ | _⟩
      · simp at hwi
        have hwy : wy = t := by omega
        subst hwy
        have heq : (isoT3 t).applyWall ((t - wx, 0), false) = ((wx, t), false) := by
          simp [isoT3, Iso.applyWall, Iso.applyPt]; try omega
        rw [← heq, wall_stage_succ_T3_iff m (Or.inr ⟨rfl, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩)] at hws
        exact Finset.disjoint_left.1 hCR_disj
          (by rw [mem_interiorWalls_iff]; right; dsimp only; exact ⟨rfl, by omega, by omega, by omega, by omega⟩) hws
      · simp at hwi; omega
  · -- Arm 2: ⟨t - 1, t + 1 - 2s, t, t + 1 - s⟩ (right half of T4(C_R))
    have hbox : (isoHidden t).applyBox ⟨0, s, 1, 2 * s⟩ = ⟨t - 1, t + 1 - 2 * s, t, t + 1 - s⟩ := by
      simp [isoHidden, Iso.applyBox, place, Box.mk.injEq]; omega
    rw [hbox]
    refine ⟨by dsimp only; omega, by dsimp only; omega, ?_, ?_⟩
    · intro w hw
      rw [mem_rim_iff] at hw
      rcases w with ⟨⟨wx, wy⟩, _ | _⟩
      · simp at hw
        rcases hw.2.2 with rfl | rfl
        · exact walls_mono hQN_sub (hm.right_wall wy (by omega) (by omega))
        · have heq : (isoT4 t).applyWall ((t - 1 - wy, 1), true) = ((t, wy), false) := by
            simp [isoT4, Iso.applyWall, Iso.applyPt]; try omega
          rw [← heq, wall_stage_succ_T4_iff m (Or.inl ⟨rfl, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩)]
          exact hCR_rim (by rw [mem_rim_iff]; left; dsimp only; exact ⟨rfl, by omega, by omega, by omega⟩)
      · simp at hw
        have hwx : wx = t - 1 := by omega
        subst hwx
        by_cases hwy : wy = t
        · subst hwy
          exact walls_mono hQN_sub (hm.top_wall (t - 1) (by omega) (by omega))
        · have heq : (isoT4 t).applyWall ((t - wy, 0), false) = ((t - 1, wy), true) := by
            simp [isoT4, Iso.applyWall, Iso.applyPt]; try omega
          rw [← heq, wall_stage_succ_T4_iff m (Or.inr ⟨rfl, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩)]
          exact hCR_rim (by rw [mem_rim_iff]; right; dsimp only; exact ⟨rfl, by omega, by omega, by omega⟩)
    · rw [Finset.disjoint_left]; intro w hwi hws
      rw [mem_interiorWalls_iff] at hwi
      rcases w with ⟨⟨wx, wy⟩, _ | _⟩
      · simp at hwi; omega
      · simp at hwi
        have hwx : wx = t - 1 := by omega
        subst hwx
        have heq : (isoT4 t).applyWall ((t - wy, 0), false) = ((t - 1, wy), true) := by
          simp [isoT4, Iso.applyWall, Iso.applyPt]; try omega
        rw [← heq, wall_stage_succ_T4_iff m (Or.inr ⟨rfl, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩)] at hws
        exact Finset.disjoint_left.1 hCR_disj
          (by rw [mem_interiorWalls_iff]; right; dsimp only; exact ⟨rfl, by omega, by omega, by omega, by omega⟩) hws
  · -- Arm 3: ⟨t - 1, t + s, t + 1, t + 2s⟩ (T2/T3 of C_U)
    have hbox : (isoHidden t).applyBox ⟨0, 1 - 2 * s, 2, 1 - s⟩ = ⟨t - 1, t + s, t + 1, t + 2 * s⟩ := by
      simp [isoHidden, Iso.applyBox, place, Box.mk.injEq]; omega
    rw [hbox]
    refine ⟨by dsimp only; omega, by dsimp only; omega, ?_, ?_⟩
    · intro w hw
      rw [mem_rim_iff] at hw
      rcases w with ⟨⟨wx, wy⟩, _ | _⟩
      · simp at hw
        rcases hw.2.2 with rfl | rfl
        · have heq : (isoT3 t).applyWall ((1, wy - t), false) = ((t - 1, wy), false) := by
            simp [isoT3, Iso.applyWall, Iso.applyPt]; try omega
          rw [← heq, wall_stage_succ_T3_iff m (Or.inr ⟨rfl, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩)]
          exact hCU_rim (by rw [mem_rim_iff]; right; dsimp only; exact ⟨rfl, by omega, by omega, Or.inr rfl⟩)
        · have heq : (isoT2 t).applyWall ((1, wy - t), false) = ((t + 1, wy), false) := by
            simp [isoT2, Iso.applyWall, Iso.applyPt]; try omega
          rw [← heq, wall_stage_succ_T2_iff m (Or.inr ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩)]
          exact hCU_rim (by rw [mem_rim_iff]; right; dsimp only; exact ⟨rfl, by omega, by omega, Or.inr rfl⟩)
      · simp at hw
        have hwx : wx = t - 1 ∨ wx = t := by omega
        rcases hwx with rfl | rfl
        · have heq : (isoT3 t).applyWall ((0, wy - t), true) = ((t - 1, wy), true) := by
            simp [isoT3, Iso.applyWall, Iso.applyPt]; try omega
          rw [← heq, wall_stage_succ_T3_iff m (Or.inl ⟨rfl, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩)]
          exact hCU_rim (by rw [mem_rim_iff]; left; dsimp only; exact ⟨rfl, by omega, by omega, by omega⟩)
        · have heq : (isoT2 t).applyWall ((0, wy - t), true) = ((t, wy), true) := by
            simp [isoT2, Iso.applyWall, Iso.applyPt]; try omega
          rw [← heq, wall_stage_succ_T2_iff m (Or.inl ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩)]
          exact hCU_rim (by rw [mem_rim_iff]; left; dsimp only; exact ⟨rfl, by omega, by omega, by omega⟩)
    · rw [Finset.disjoint_left]; intro w hwi hws
      rw [mem_interiorWalls_iff] at hwi
      rcases w with ⟨⟨wx, wy⟩, _ | _⟩
      · simp at hwi
        have hwx : wx = t := by omega
        subst hwx
        exact no_wall_seam_vert m (by omega) hws
      · simp at hwi
        have hwx : wx = t - 1 ∨ wx = t := by omega
        rcases hwx with rfl | rfl
        · have heq : (isoT3 t).applyWall ((0, wy - t), true) = ((t - 1, wy), true) := by
            simp [isoT3, Iso.applyWall, Iso.applyPt]; try omega
          rw [← heq, wall_stage_succ_T3_iff m (Or.inl ⟨rfl, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩)] at hws
          exact Finset.disjoint_left.1 hCU_disj
            (by rw [mem_interiorWalls_iff]; left; dsimp only; exact ⟨rfl, by omega, by omega, by omega, by omega⟩) hws
        · have heq : (isoT2 t).applyWall ((0, wy - t), true) = ((t, wy), true) := by
            simp [isoT2, Iso.applyWall, Iso.applyPt]; try omega
          rw [← heq, wall_stage_succ_T2_iff m (Or.inl ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩)] at hws
          exact Finset.disjoint_left.1 hCU_disj
            (by rw [mem_interiorWalls_iff]; left; dsimp only; exact ⟨rfl, by omega, by omega, by omega, by omega⟩) hws
  · -- Arm 4: ⟨t - 1 + s, t - 1, t - 1 + 2s, t + 1⟩ (T2(C_R) / T4(C_U))
    have hbox : (isoHidden t).applyBox ⟨s, 0, 2 * s, 2⟩ = ⟨t - 1 + s, t - 1, t - 1 + 2 * s, t + 1⟩ := by
      simp [isoHidden, Iso.applyBox, place, Box.mk.injEq]; omega
    rw [hbox]
    refine ⟨by dsimp only; omega, by dsimp only; omega, ?_, ?_⟩
    · intro w hw
      rw [mem_rim_iff] at hw
      rcases w with ⟨⟨wx, wy⟩, _ | _⟩
      · simp at hw
        have hwy : wy = t - 1 ∨ wy = t := by omega
        rcases hwy with rfl | rfl
        · have heq : (isoT4 t).applyWall ((0, wx - (t - 1)), true) = ((wx, t - 1), false) := by
            simp [isoT4, Iso.applyWall, Iso.applyPt]; try omega
          rw [← heq, wall_stage_succ_T4_iff m (Or.inl ⟨rfl, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩)]
          exact hCU_rim (by rw [mem_rim_iff]; left; dsimp only; exact ⟨rfl, by omega, by omega, by omega⟩)
        · by_cases hwx : wx = t
          · subst hwx
            have hmem : ((t, t), false) ∈ stage (2 ^ (m + 3)) := by
              apply (mem_Q_iff.1 _).1; rw [Q_pow2_succ hm]; simp [QRec, t]
            exact (wall_mem_of_stick hmem).2 rfl |>.2
          · have heq : (isoT2 t).applyWall ((wx - t, 0), false) = ((wx, t), false) := by
              simp [isoT2, Iso.applyWall, Iso.applyPt]; try omega
            rw [← heq, wall_stage_succ_T2_iff m (Or.inr ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩)]
            exact hCR_rim (by rw [mem_rim_iff]; right; dsimp only; exact ⟨rfl, by omega, by omega, by omega⟩)
      · simp at hw
        rcases hw.2.2 with rfl | rfl
        · have heq : (isoT4 t).applyWall ((1, wx - (t - 1)), false) = ((wx, t - 1), true) := by
            simp [isoT4, Iso.applyWall, Iso.applyPt]; try omega
          rw [← heq, wall_stage_succ_T4_iff m (Or.inr ⟨rfl, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩)]
          exact hCU_rim (by rw [mem_rim_iff]; right; dsimp only; exact ⟨rfl, by omega, by omega, Or.inr rfl⟩)
        · have heq : (isoT2 t).applyWall ((wx - t, 1), true) = ((wx, t + 1), true) := by
            simp [isoT2, Iso.applyWall, Iso.applyPt]; try omega
          rw [← heq, wall_stage_succ_T2_iff m (Or.inl ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩)]
          exact hCR_rim (by rw [mem_rim_iff]; left; dsimp only; exact ⟨rfl, by omega, by omega, Or.inr rfl⟩)
    · rw [Finset.disjoint_left]; intro w hwi hws
      rw [mem_interiorWalls_iff] at hwi
      rcases w with ⟨⟨wx, wy⟩, _ | _⟩
      · simp at hwi
        have hwy : wy = t - 1 ∨ wy = t := by omega
        rcases hwy with rfl | rfl
        · have heq : (isoT4 t).applyWall ((0, wx - (t - 1)), true) = ((wx, t - 1), false) := by
            simp [isoT4, Iso.applyWall, Iso.applyPt]; try omega
          rw [← heq, wall_stage_succ_T4_iff m (Or.inl ⟨rfl, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩)] at hws
          exact Finset.disjoint_left.1 hCU_disj
            (by rw [mem_interiorWalls_iff]; left; dsimp only; exact ⟨rfl, by omega, by omega, by omega, by omega⟩) hws
        · have heq : (isoT2 t).applyWall ((wx - t, 0), false) = ((wx, t), false) := by
            simp [isoT2, Iso.applyWall, Iso.applyPt]; try omega
          rw [← heq, wall_stage_succ_T2_iff m (Or.inr ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩)] at hws
          exact Finset.disjoint_left.1 hCR_disj
            (by rw [mem_interiorWalls_iff]; right; dsimp only; exact ⟨rfl, by omega, by omega, by omega, by omega⟩) hws
      · simp at hwi
        have hwy : wy = t := by omega
        subst hwy
        exact no_wall_seam_horiz m (by omega) hws

lemma central_one_face : ∀ b ∈ central 1, face 4 b := by
  intro b hb
  have hmem : b ∈ ({⟨-1, 1, 1, 2⟩, ⟨-1, -2, 1, -1⟩, ⟨0, -1, 1, 1⟩, ⟨-1, -1, 0, 1⟩} : Finset Box) := by
    simpa [central, centralLayer] using hb
  simp only [mem_insert, mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl <;>
    (rw [face, Finset.disjoint_iff_inter_eq_empty, stage_eq_mirror4 (by omega), Q_four]; decide)

lemma fullGroups_face : ∀ m, ∀ g ∈ fullGroups m, ∀ b ∈ g, face (2 ^ (m + 2)) b
  | 0 => by
    intro g hg b hb
    simp only [fullGroups, q1Crosses, mapGroup, image_empty, union_empty, mem_insert,
      notMem_empty, or_false] at hg
    subst hg
    exact central_one_face b hb
  | m + 1 => by
    have ih := fullGroups_face m
    have ihC : ∀ b ∈ central (m + 1), face (2 ^ (m + 2)) b :=
      fun b hb => ih _ (by simp [fullGroups]) b hb
    have ihQ1 : ∀ g ∈ q1Crosses m, ∀ b ∈ g, face (2 ^ (m + 2)) b :=
      fun g hg b hb => ih g (by simp only [fullGroups, mem_insert, mem_union]; right; left; left; left; exact hg) b hb
    have hQ1_succ : ∀ g ∈ q1Crosses (m + 1), ∀ b ∈ g, face (2 ^ (m + 3)) b := by
      intro g hg b hb
      simp only [q1Crosses, mem_insert, mem_union, mapGroup, mem_image] at hg
      rcases hg with rfl | (((hg0 | ⟨g0, hg0, rfl⟩) | ⟨g0, hg0, rfl⟩) | ⟨g0, hg0, rfl⟩)
      · exact face_hiddenCross_succ m ihC b hb
      · exact face_mono (Nat.pow_le_pow_right (by norm_num) (by omega)) (ihQ1 g hg0 b hb)
      · rw [mem_image] at hb; rcases hb with ⟨b0, hb0, rfl⟩
        have hb0_f := ihQ1 g0 hg0 b0 hb0
        obtain ⟨hx, hy, hcell⟩ := (q1Crosses_cell_bounds m g0 hg0).2 b0 hb0
        have hc1 := hcell (b0.x₀, b0.y₀) ⟨le_refl _, hx, le_refl _, hy⟩
        have hc2 := hcell (b0.x₁ - 1, b0.y₁ - 1) ⟨by omega, by omega, by omega, by omega⟩
        exact (face_transfer_q1 m hb0_f hc1.1 (by omega) hc1.2.2.1 (by omega)).1
      · rw [mem_image] at hb; rcases hb with ⟨b0, hb0, rfl⟩
        have hb0_f := ihQ1 g0 hg0 b0 hb0
        obtain ⟨hx, hy, hcell⟩ := (q1Crosses_cell_bounds m g0 hg0).2 b0 hb0
        have hc1 := hcell (b0.x₀, b0.y₀) ⟨le_refl _, hx, le_refl _, hy⟩
        have hc2 := hcell (b0.x₁ - 1, b0.y₁ - 1) ⟨by omega, by omega, by omega, by omega⟩
        exact (face_transfer_q1 m hb0_f hc1.1 (by omega) hc1.2.2.1 (by omega)).2.1
      · rw [mem_image] at hb; rcases hb with ⟨b0, hb0, rfl⟩
        have hb0_f := ihQ1 g0 hg0 b0 hb0
        obtain ⟨hx, hy, hcell⟩ := (q1Crosses_cell_bounds m g0 hg0).2 b0 hb0
        have hc1 := hcell (b0.x₀, b0.y₀) ⟨le_refl _, hx, le_refl _, hy⟩
        have hc2 := hcell (b0.x₁ - 1, b0.y₁ - 1) ⟨by omega, by omega, by omega, by omega⟩
        exact (face_transfer_q1 m hb0_f hc1.1 (by omega) hc1.2.2.1 (by omega)).2.2
    intro g hg b hb
    simp only [fullGroups, mem_insert, mem_union, mapGroup, mem_image] at hg
    rcases hg with rfl | (((hg0 | ⟨g0, hg0, rfl⟩) | ⟨g0, hg0, rfl⟩) | ⟨g0, hg0, rfl⟩)
    · simp only [central, mem_biUnion, mem_range] at hb
      rcases hb with ⟨i, hi, hb⟩
      by_cases hil : i < m + 1
      · exact face_mono (Nat.pow_le_pow_right (by norm_num) (by omega))
          (ihC b (by simp only [central, mem_biUnion, mem_range]; exact ⟨i, hil, hb⟩))
      · have hi_eq : i = m + 1 := by omega
        subst hi_eq
        exact face_centralLayer_succ m b hb
    · exact hQ1_succ g hg0 b hb
    · rw [mem_image] at hb; rcases hb with ⟨b0, hb0, rfl⟩
      exact isoReflX.face_of_stage_eq (stage_refl_inv true false _) (hQ1_succ g0 hg0 b0 hb0)
    · rw [mem_image] at hb; rcases hb with ⟨b0, hb0, rfl⟩
      exact isoReflY.face_of_stage_eq (stage_refl_inv false true _) (hQ1_succ g0 hg0 b0 hb0)
    · rw [mem_image] at hb; rcases hb with ⟨b0, hb0, rfl⟩
      exact isoReflXY.face_of_stage_eq (stage_refl_inv true true _) (hQ1_succ g0 hg0 b0 hb0)

lemma vert_wall_bounds_stage (m : ℕ) {wx wy : ℤ}
    (hw : ((wx, wy), false) ∈ walls (stage (2 ^ (m + 2)))) :
    -((2 : ℤ) ^ (m + 1) - 1) ≤ wx ∧ wx ≤ (2 : ℤ) ^ (m + 1) - 1 ∧
    -(2 : ℤ) ^ (m + 1) ≤ wy ∧ wy < (2 : ℤ) ^ (m + 1) := by
  have hm := quadInv_all m
  have ht2 : (2 : ℤ) ≤ (2 : ℤ) ^ (m + 1) := two_pow_ge_two m
  have hN4 : 4 ≤ 2 ^ (m + 2) := two_pow_nat_ge_four m
  rw [stage_eq_mirror4 (by omega)] at hw
  rw [mem_walls_iff] at hw
  rcases hw with ⟨u, hu, ⟨_, h0, _⟩ | ⟨hu2, _, hu1⟩⟩
  · cases h0
  · simp only [mirror4, mem_union, mem_image] at hu
    rcases hu with (((hsp | huQ) | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
    · simp only [spine, mem_insert, mem_singleton] at hsp
      rcases hsp with rfl | rfl | rfl <;> (simp at hu1 hu2; try omega)
    · have hb := hm.bounds (2 ^ (m + 2)) (by omega) (le_refl _) u huQ
      have huy := hb.2.2.2.2.1 hu2
      rcases u with ⟨⟨ux, uy⟩, ub⟩; simp at hu1 hb huy; omega
    · have hb := hm.bounds (2 ^ (m + 2)) (by omega) (le_refl _) z hz
      rcases z with ⟨⟨zx, zy⟩, _ | _⟩
      · have hzy := hb.2.2.2.2.1 rfl
        simp [isoReflX, isoRefl, Iso.applyStick, Iso.applyPt] at hu1 hb hzy; omega
      · simp [isoReflX, isoRefl, Iso.applyStick] at hu2
    · have hb := hm.bounds (2 ^ (m + 2)) (by omega) (le_refl _) z hz
      rcases z with ⟨⟨zx, zy⟩, _ | _⟩
      · have hzy := hb.2.2.2.2.1 rfl
        simp [isoReflY, isoRefl, Iso.applyStick, Iso.applyPt] at hu1 hb hzy; omega
      · simp [isoReflY, isoRefl, Iso.applyStick] at hu2
    · have hb := hm.bounds (2 ^ (m + 2)) (by omega) (le_refl _) z hz
      rcases z with ⟨⟨zx, zy⟩, _ | _⟩
      · have hzy := hb.2.2.2.2.1 rfl
        simp [isoReflXY, isoRefl, Iso.applyStick, Iso.applyPt] at hu1 hb hzy; omega
      · simp [isoReflXY, isoRefl, Iso.applyStick] at hu2

lemma face_cell_in_rect (m : ℕ) {b : Box} (hb : face (2 ^ (m + 2)) b) :
    -((2 : ℤ) ^ (m + 1) - 1) ≤ b.x₀ ∧ b.x₀ < (2 : ℤ) ^ (m + 1) - 1 ∧
    -(2 : ℤ) ^ (m + 1) ≤ b.y₀ ∧ b.y₀ < (2 : ℤ) ^ (m + 1) := by
  rcases hb with ⟨hx, hy, hrim, _⟩
  have hL : ((b.x₀, b.y₀), false) ∈ walls (stage (2 ^ (m + 2))) :=
    hrim (by rw [mem_rim_iff]; right; exact ⟨rfl, le_refl _, hy, Or.inl rfl⟩)
  have hR : ((b.x₁, b.y₀), false) ∈ walls (stage (2 ^ (m + 2))) :=
    hrim (by rw [mem_rim_iff]; right; exact ⟨rfl, le_refl _, hy, Or.inr rfl⟩)
  have bL := vert_wall_bounds_stage m hL
  have bR := vert_wall_bounds_stage m hR
  omega

lemma face_iff_mem_fullGroups (m : ℕ) (b : Box) :
    face (2 ^ (m + 2)) b ↔ ∃ g ∈ fullGroups m, b ∈ g := by
  constructor
  · intro hb
    have hrect := face_cell_in_rect m hb
    obtain ⟨g, hg, b', hb', hbc'⟩ := fullGroups_tiling m (b.x₀, b.y₀) hrect.1 hrect.2.1 hrect.2.2.1 hrect.2.2.2
    have hb'_face := fullGroups_face m g hg b' hb'
    have hbc : inBox b (b.x₀, b.y₀) := ⟨le_refl _, hb.1, le_refl _, hb.2.1⟩
    have heq : b = b' := face_eq_of_inBox hb hb'_face hbc hbc'
    subst heq
    exact ⟨g, hg, hb'⟩
  · rintro ⟨g, hg, hb⟩
    exact fullGroups_face m g hg b hb

lemma part2 : ∀ k : ℕ, 2 ≤ k → ∃ groups : Finset (Finset Box), CrossDecomposition k groups ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ k - 1 →
      (groups.filter fun g => g.card = 4 * (k - m)).card = 4 ^ (m - 1)) ∧
    groups.card = (4 ^ (k - 1) - 1) / 3 := by
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  obtain ⟨hC, hdisj, hstruct, hfilt, hcard⟩ := fullGroups_props m
  refine ⟨fullGroups m, ?_, ?_, ?_⟩
  · refine ⟨hC, face_iff_mem_fullGroups m, hdisj, hstruct⟩
  · intro r hr1 hr2
    exact hfilt r hr1 (by omega)
  · exact hcard

lemma box_dims_of_mem_fullGroups (m : ℕ) {g : Finset Box} (hg : g ∈ fullGroups m) {b : Box} (hb : b ∈ g) :
    (∃ u : ℕ, width b = 2 ^ u) ∧ (∃ v : ℕ, height b = 2 ^ v) ∧
    (∃ w : ℕ, width b * height b = 2 ^ w) ∧ (width b ≤ 2 ∨ height b ≤ 2) := by
  obtain ⟨s, _, _, ⟨rfl, _⟩ | ⟨u, v, w, p, rfl⟩⟩ := (fullGroups_props m).2.2.1 g hg
  · simp only [central, mem_biUnion, mem_range] at hb
    rcases hb with ⟨i, _, hb⟩
    exact box_dims_centralLayer hb
  · simp only [mem_image, mem_biUnion, mem_range] at hb
    rcases hb with ⟨b0, ⟨i, _, hb0⟩, rfl⟩
    obtain ⟨⟨u0, hu0⟩, ⟨v0, hv0⟩, ⟨w0, hw0⟩, hle⟩ := box_dims_hiddenLayer hb0
    obtain ⟨hp1, hp2⟩ := box_dims_place u v w p b0
    cases u
    · simp only [Bool.false_eq_true, ↓reduceIte] at hp1 hp2
      rw [hp1, hp2]; exact ⟨⟨u0, hu0⟩, ⟨v0, hv0⟩, ⟨w0, hw0⟩, hle⟩
    · simp only [↓reduceIte] at hp1 hp2
      rw [hp1, hp2]
      exact ⟨⟨v0, hv0⟩, ⟨u0, hu0⟩, ⟨w0, by rw [mul_comm, hw0]⟩, hle.symm⟩

lemma part1 : ∀ n b, face n b → (∃ u : ℕ, width b = 2 ^ u) ∧ (∃ v : ℕ, height b = 2 ^ v) ∧
    (∃ w : ℕ, width b * height b = 2 ^ w) ∧ (width b ≤ 2 ∨ height b ≤ 2) := by
  intro n b hb
  let k := max n 2
  have hk2 : 2 ≤ k := le_max_right n 2
  have hnk : n ≤ 2 ^ k := le_trans (le_max_left n 2) (Nat.le_of_lt (Nat.lt_two_pow_self))
  have hbf : face (2 ^ k) b := face_mono hnk hb
  obtain ⟨m, hm⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rw [hm, face_iff_mem_fullGroups m] at hbf
  rcases hbf with ⟨g, hg, hbg⟩
  exact box_dims_of_mem_fullGroups m hg hbg

theorem main_proof :
    (∀ n b, face n b → (∃ u : ℕ, width b = 2 ^ u) ∧ (∃ v : ℕ, height b = 2 ^ v) ∧
      (∃ w : ℕ, width b * height b = 2 ^ w) ∧ (width b ≤ 2 ∨ height b ≤ 2)) ∧
    (∀ k : ℕ, 2 ≤ k → ∃ groups : Finset (Finset Box), CrossDecomposition k groups ∧
      (∀ m : ℕ, 1 ≤ m → m ≤ k - 1 →
        (groups.filter fun g => g.card = 4 * (k - m)).card = 4 ^ (m - 1)) ∧
      groups.card = (4 ^ (k - 1) - 1) / 3) :=
  ⟨part1, part2⟩

end OMA.A139250Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a139250.main := OMA.A139250Proof.main_proof





