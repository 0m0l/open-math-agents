import OMAStatements.S_mo_510284

/- Credit: @bigdegenenergy -/

namespace OMA.R_mo_510284_R2

open OMA.S_mo_510284

/-- The pistol hexomino has two distinct minimal rectangular tilings. -/
def H1 : Prop :=
  let p : Finset Cell := {(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1)}
  IsPolyomino p ∧ Irreducible p (2, 6) ∧ Irreducible p (3, 4)

/-- The remaining existence problem, without a separate non-tiling condition
between the chosen rectangles. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ∃ (p : Finset Cell) (rects : Finset (ℕ × ℕ)),
      IsPolyomino p ∧ rects.card = n ∧ ∀ r ∈ rects, Irreducible p r

lemma mem_rect {s : ℕ × ℕ} {c : Cell} :
    c ∈ rectangle s ↔ 0 ≤ c.1 ∧ c.1 < (s.1 : ℤ) ∧ 0 ≤ c.2 ∧ c.2 < (s.2 : ℤ) := by
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨⟨i, j⟩, hij, rfl⟩
    have hi := Finset.mem_range.mp (Finset.mem_product.mp hij).1
    have hj := Finset.mem_range.mp (Finset.mem_product.mp hij).2
    exact ⟨by omega, by omega, by omega, by omega⟩
  · rintro ⟨hx, hx', hy, hy'⟩
    refine Finset.mem_image.mpr ⟨(c.1.toNat, c.2.toNat), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr (by omega)⟩
    · exact Prod.ext (by omega) (by omega)

private lemma one_piece {p region : Finset Cell} (h : Tiles p region)
    (hr : region.Nonempty) :
    ∃ (sw fx fy : Bool) (t : Cell), p.image (place sw fx fy t) ⊆ region := by
  rcases h with ⟨ps, hc, _, hp⟩
  obtain ⟨c, hc'⟩ := hr
  rw [← hc, Finset.mem_biUnion] at hc'
  obtain ⟨q, hq, _⟩ := hc'
  obtain ⟨sw, fx, fy, t, rfl⟩ := hp q hq
  exact ⟨sw, fx, fy, t, fun z hz => hc ▸ Finset.mem_biUnion.mpr ⟨_, hq, hz⟩⟩

/-- Two cells witnessing the two spans give lower bounds on the sides of
any rectangle tiled by the polyomino. -/
private lemma fit {p : Finset Cell} {a b : ℕ} {u v : Cell} {s : ℕ × ℕ}
    (hu : u ∈ p) (hv : v ∈ p)
    (hx : u.1 - v.1 = (a : ℤ) - 1) (hy : u.2 - v.2 = 1 - (b : ℤ))
    (hs : 0 < s.1) (hs' : s.1 ≤ s.2) (ht : Tiles p (rectangle s)) :
    (a ≤ s.1 ∧ b ≤ s.2) ∨ (b ≤ s.1 ∧ a ≤ s.2) := by
  have h0 : (0, 0) ∈ rectangle s := mem_rect.mpr
    ⟨by decide, by omega, by decide, by omega⟩
  obtain ⟨sw, fx, fy, t, ht'⟩ := one_piece ht ⟨_, h0⟩
  have hU := mem_rect.mp (ht' (Finset.mem_image_of_mem _ hu))
  have hV := mem_rect.mp (ht' (Finset.mem_image_of_mem _ hv))
  rcases u with ⟨ux, uy⟩
  rcases v with ⟨vx, vy⟩
  cases sw <;> cases fx <;> cases fy <;>
    simp [place] at hU hV hx hy <;> omega

private lemma incomparable {p : Finset Cell} {r s : ℕ × ℕ}
    (hr : Irreducible p r) (hs : Irreducible p s) (hne : r ≠ s) :
    ¬ Tiles (rectangle r) (rectangle s) := by
  intro h
  have hu : ((r.1 : ℤ) - 1, 0) ∈ rectangle r := mem_rect.mpr
    ⟨by have := hr.1; omega, by simp, by simp, by have := hr.1; have := hr.2.1; omega⟩
  have hv : (0, (r.2 : ℤ) - 1) ∈ rectangle r := mem_rect.mpr
    ⟨by simp, by have := hr.1; omega, by have := hr.1; have := hr.2.1; omega, by simp⟩
  have hf := fit (a := r.1) (b := r.2) hu hv (by simp) (by simp [neg_sub]) hs.1 hs.2.1 h
  have h₁ : r.1 ≤ s.1 := hf.elim And.left (fun h' => hr.2.1.trans h'.1)
  have h₂ : r.2 ≤ s.2 := hf.elim And.right (fun h' => h'.1.trans hs.2.1)
  exact hs.2.2.2 r hr.1 hr.2.1 h₁ h₂ hne hr.2.2.1

private lemma place_injective (sw fx fy : Bool) (t : Cell) :
    Function.Injective (place sw fx fy t) := by
  intro ⟨x, y⟩ ⟨u, v⟩ h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  cases sw <;> cases fx <;> cases fy <;>
    simp [place] at h₁ h₂ <;> exact Prod.ext (by omega) (by omega)

private lemma tile_card_dvd {p q : Finset Cell} (ht : Tiles p q) : p.card ∣ q.card := by
  obtain ⟨ps, hcover, hdisj, hplace⟩ := ht
  have hcard (a : Finset Cell) (ha : a ∈ ps) : a.card = p.card := by
    obtain ⟨sw, fx, fy, t, rfl⟩ := hplace a ha
    exact Finset.card_image_of_injective _ (place_injective sw fx fy t)
  have hd : (ps : Set (Finset Cell)).PairwiseDisjoint id := hdisj
  refine ⟨ps.card, ?_⟩
  rw [← hcover, Finset.card_biUnion hd]
  calc
    (∑ a ∈ ps, (id a).card) = ∑ _a ∈ ps, p.card := Finset.sum_congr rfl hcard
    _ = p.card * ps.card := by simp [Nat.mul_comm]

private lemma rect_card (s : ℕ × ℕ) : (rectangle s).card = s.1 * s.2 := by
  unfold rectangle
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b h
    exact Prod.ext (Int.ofNat_inj.mp (congrArg Prod.fst h))
      (Int.ofNat_inj.mp (congrArg Prod.snd h))

private lemma tile_two {p q r : Finset Cell} {t : Cell}
    (hq : q = p.image (place false true true t))
    (hc : ({p, q} : Finset (Finset Cell)).biUnion id = r)
    (hd : Disjoint p q) : Tiles p r := by
  refine ⟨{p, q}, hc, ?_, ?_⟩
  · intro a ha b hb hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hn rfl).elim
    · exact hd
    · exact hd.symm
    · exact (hn rfl).elim
  · intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · refine ⟨false, false, false, (0, 0), ?_⟩
      have hId : place false false false (0, 0) = id := by
        funext c
        obtain ⟨x, y⟩ := c
        simp [place]
      rw [hId, Finset.image_id]
    · exact ⟨false, true, true, t, hq⟩

/-- Certificate for the concrete hexomino, including minimality. -/
lemma hexomino_case : H1 := by
  let p : Finset Cell := {(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1)}
  change IsPolyomino p ∧ Irreducible p (2, 6) ∧ Irreducible p (3, 4)
  have hp : IsPolyomino p := by
    let R (u v : {c : Cell // c ∈ p}) :=
      (u.val.1 - v.val.1).natAbs + (u.val.2 - v.val.2).natAbs = 1
    let z₀ : {c : Cell // c ∈ p} := ⟨(0, 0), by decide +revert⟩
    let z₁ : {c : Cell // c ∈ p} := ⟨(0, 1), by decide +revert⟩
    let z₂ : {c : Cell // c ∈ p} := ⟨(0, 2), by decide +revert⟩
    let z₃ : {c : Cell // c ∈ p} := ⟨(0, 3), by decide +revert⟩
    let w₀ : {c : Cell // c ∈ p} := ⟨(1, 0), by decide +revert⟩
    let w₁ : {c : Cell // c ∈ p} := ⟨(1, 1), by decide +revert⟩
    have h₁ : Relation.ReflTransGen R z₀ z₁ := .single rfl
    have h₂ : Relation.ReflTransGen R z₀ z₂ := h₁.tail rfl
    have h₃ : Relation.ReflTransGen R z₀ z₃ := h₂.tail rfl
    have j₀ : Relation.ReflTransGen R z₀ w₀ := .single rfl
    have j₁ : Relation.ReflTransGen R z₀ w₁ := h₁.tail rfl
    have walk (c : {c : Cell // c ∈ p}) : Relation.ReflTransGen R z₀ c := by
      obtain ⟨c, hc⟩ := c
      simp only [p, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
      · exact .refl
      · exact h₁
      · exact h₂
      · exact h₃
      · exact j₀
      · exact j₁
    have back {c : {c : Cell // c ∈ p}} (h : Relation.ReflTransGen R z₀ c) :
        Relation.ReflTransGen R c z₀ := by
      induction h with
      | refl => exact .refl
      | @tail u v _ huv ih =>
        have hvu : R v u := by
          dsimp [R] at huv ⊢
          rwa [← Int.natAbs_neg (v.val.1 - u.val.1), ← Int.natAbs_neg (v.val.2 - u.val.2),
            neg_sub, neg_sub]
        exact (Relation.ReflTransGen.single hvu).trans ih
    exact ⟨⟨_, z₀.property⟩, fun a b => (back (walk a)).trans (walk b)⟩
  have h26 : Tiles p (rectangle (2, 6)) :=
    tile_two (t := (1, 5)) rfl (by dsimp only [p]; decide) (by dsimp only [p]; decide)
  have h34 : Tiles p (rectangle (3, 4)) :=
    tile_two (t := (2, 3)) rfl (by dsimp only [p]; decide) (by dsimp only [p]; decide)
  have spans (s : ℕ × ℕ) (hs : 0 < s.1) (hs' : s.1 ≤ s.2) (h : Tiles p (rectangle s)) :
      2 ≤ s.1 ∧ 4 ≤ s.2 := by
    have hu : (1, 0) ∈ p := by dsimp only [p]; decide
    have hv : (0, 3) ∈ p := by dsimp only [p]; decide
    have hh := fit (a := 2) (b := 4) hu hv (by decide) (by decide) hs hs' h
    omega
  have area (s : ℕ × ℕ) (h : Tiles p (rectangle s)) : 6 ∣ s.1 * s.2 := by
    have hc : p.card = 6 := by dsimp only [p]; decide
    simpa only [rect_card, hc] using tile_card_dvd h
  refine ⟨hp, ⟨by decide, by decide, h26, ?_⟩, ⟨by decide, by decide, h34, ?_⟩⟩
  all_goals
    intro s hs hs' hw hh hne h
    obtain ⟨hw', hh'⟩ := spans s hs hs' h
    have hd := area s h
    obtain ⟨w, j⟩ := s
    dsimp at hw hh hw' hh' hd
    interval_cases w <;> interval_cases j <;> first | contradiction | norm_num at hd

/-- Take one or both of the hexomino's minimal rectangles for the first two
values of n. Distinct minimal rectangles can never tile one another. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_510284.main := by
  intro h₁ h₂ n hn
  suffices hex : ∃ (p : Finset Cell) (rs : Finset (ℕ × ℕ)),
      IsPolyomino p ∧ rs.card = n ∧ ∀ r ∈ rs, Irreducible p r by
    obtain ⟨p, rs, hp, hc, hi⟩ := hex
    exact ⟨p, rs, hp, hc, hi, fun r hr s hs hne => incomparable (hi r hr) (hi s hs) hne⟩
  by_cases h : 3 ≤ n
  · exact h₂ n h
  · unfold H1 at h₁
    obtain ⟨hp, ha, hb⟩ := h₁
    rcases (show n = 1 ∨ n = 2 by omega) with rfl | rfl
    · refine ⟨_, {(2, 6)}, hp, by simp, ?_⟩
      intro r hr
      rw [Finset.mem_singleton] at hr
      exact hr ▸ ha
    · refine ⟨_, {(2, 6), (3, 4)}, hp, by decide, ?_⟩
      intro r hr
      rw [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact ha
      · exact hb

end OMA.R_mo_510284_R2
