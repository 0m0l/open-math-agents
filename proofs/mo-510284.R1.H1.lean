import OMAReductions.R_mo_510284_R1

/-!
Proof of `OMA.R_mo_510284_R1.H1`: a rectangle `(w, h)` with `0 < w ≤ h` is tiled
by a polyomino `p` contained in `[-r, r] × [-r, r]` if and only if it is accepted
by the row-by-row occupation-mask transition system of depth `2 * r`.

- Forward (`accept → Tiles`): induction on `k ≤ h` proves
  `Tiles p (rectangle (w, k) ∪ (mask k).image (shift k))`, using vertical shift
  invariance and disjoint union of tilings; at `k = h`, `mask h = ∅` yields
  `Tiles p (rectangle (w, h))`.
- Backward (`Tiles → accept`): partition the pieces of a tiling of `rectangle (w, h)`
  by their minimum vertical coordinate. Let `before j` be the pieces containing a cell
  with `y < j` and `startAt j` those with minimum `y = j`; the diameter bound `2 * r`
  confines the shifted overhang `mask j` to `rectangle (w, 2 * r)` and the shifted
  layer `add j` to `rectangle (w, 2 * r + 1)`, and `before (j + 1) = before j ∪ startAt j`
  yields the exact row-transition identity.
-/

namespace OMA.P_mo_510284_R1_H1

open OMA.S_mo_510284 RectangleFrontier

private def shift (v : ℤ) (z : Cell) : Cell := (z.1, z.2 + v)

private lemma shift_inj (v : ℤ) : Function.Injective (shift v) := by
  intro a b h
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  simp only [shift, Prod.mk.injEq] at h
  exact Prod.ext h.1 (by omega)

private lemma shift_mem {v : ℤ} {s : Finset Cell} {z : Cell} :
    z ∈ s.image (shift v) ↔ shift (-v) z ∈ s := by
  constructor
  · intro h
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
    simpa [shift] using hw
  · intro h
    exact Finset.mem_image.mpr ⟨shift (-v) z, h, by rcases z with ⟨x, y⟩; simp [shift]⟩

private lemma shift_image_comp (v₁ v₂ : ℤ) (s : Finset Cell) :
    (s.image (shift v₁)).image (shift v₂) = s.image (shift (v₁ + v₂)) := by
  rw [Finset.image_image]
  refine Finset.image_congr fun z _ => ?_
  rcases z with ⟨x, y⟩
  simp only [Function.comp_apply, shift, Prod.mk.injEq, true_and]
  omega

private lemma shift_piece {p a : Finset Cell}
    (pa : ∃ (s fx fy : Bool) (o : Cell), a = p.image (place s fx fy o)) (v : ℤ) :
    ∃ (s fx fy : Bool) (o : Cell), a.image (shift v) = p.image (place s fx fy o) := by
  obtain ⟨s, fx, fy, ⟨i, j⟩, rfl⟩ := pa
  refine ⟨s, fx, fy, (i, j + v), ?_⟩
  rw [Finset.image_image]
  refine Finset.image_congr fun z _ => ?_
  rcases z with ⟨u, t⟩
  cases s <;> cases fx <;> cases fy <;> simp [shift, place] <;> omega

private lemma tiles_empty (p : Finset Cell) : Tiles p ∅ :=
  ⟨∅, by simp, by simp, by simp⟩

private lemma shift_tiles {p a : Finset Cell} (h : Tiles p a) (v : ℤ) :
    Tiles p (a.image (shift v)) := by
  classical
  obtain ⟨f, rfl, sep, form⟩ := h
  refine ⟨f.image (fun s => s.image (shift v)), ?_, ?_, ?_⟩
  · ext z
    constructor
    · intro hz
      obtain ⟨a, ha, za⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
      exact shift_mem.mpr (Finset.mem_biUnion.mpr ⟨u, hu, shift_mem.mp za⟩)
    · intro hz
      obtain ⟨u, hu, zu⟩ := Finset.mem_biUnion.mp (shift_mem.mp hz)
      exact Finset.mem_biUnion.mpr ⟨u.image (shift v), Finset.mem_image_of_mem _ hu, shift_mem.mpr zu⟩
  · intro a ha b hb hne
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hb
    rw [Finset.disjoint_left]
    intro z za zb
    exact Finset.disjoint_left.mp (sep u hu s hs (fun heq => hne (heq ▸ rfl)))
      (shift_mem.mp za) (shift_mem.mp zb)
  · intro a ha
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    exact shift_piece (form u hu) v

private lemma join_tiles {p a b : Finset Cell} (ha : Tiles p a) (hb : Tiles p b)
    (hdisj : Disjoint a b) : Tiles p (a ∪ b) := by
  classical
  obtain ⟨f, rfl, sf, pf⟩ := ha
  obtain ⟨g, rfl, sg, pg⟩ := hb
  refine ⟨f ∪ g, ?_, ?_, ?_⟩
  · ext z
    simp only [Finset.mem_biUnion, Finset.mem_union, id_eq]
    constructor
    · rintro ⟨u, hu | hu, hz⟩
      · exact Or.inl ⟨u, hu, hz⟩
      · exact Or.inr ⟨u, hu, hz⟩
    · rintro (⟨u, hu, hz⟩ | ⟨u, hu, hz⟩)
      · exact ⟨u, Or.inl hu, hz⟩
      · exact ⟨u, Or.inr hu, hz⟩
  · have hcross : ∀ u ∈ f, ∀ s ∈ g, Disjoint u s := fun u hu s hs =>
      Finset.disjoint_left.mpr fun z hz1 hz2 =>
        Finset.disjoint_left.mp hdisj
          (Finset.mem_biUnion.mpr ⟨u, hu, hz1⟩) (Finset.mem_biUnion.mpr ⟨s, hs, hz2⟩)
    intro u hu s hs hne
    rcases Finset.mem_union.mp hu with hu | hu <;> rcases Finset.mem_union.mp hs with hs | hs
    · exact sf u hu s hs hne
    · exact hcross u hu s hs
    · exact (hcross s hs u hu).symm
    · exact sg u hu s hs hne
  · intro u hu
    exact (Finset.mem_union.mp hu).elim (pf u) (pg u)

private lemma subtiles {p : Finset Cell} {family f : Finset (Finset Cell)}
    (sep : ∀ a ∈ family, ∀ b ∈ family, a ≠ b → Disjoint a b)
    (shapes : ∀ a ∈ family, ∃ (s fx fy : Bool) (o : Cell), a = p.image (place s fx fy o))
    (sub : f ⊆ family) :
    Tiles p (f.biUnion id) :=
  ⟨f, rfl, fun a ha b hb => sep a (sub ha) b (sub hb), fun a ha => shapes a (sub ha)⟩

private lemma piece_height_diff {p : Finset Cell} {r : ℕ}
    (hext : ∀ z ∈ p, |z.1| ≤ (r : ℤ) ∧ |z.2| ≤ (r : ℤ))
    {a : Finset Cell} (hform : ∃ (s fx fy : Bool) (o : Cell), a = p.image (place s fx fy o))
    {c₁ c₂ : Cell} (h1 : c₁ ∈ a) (h2 : c₂ ∈ a) :
    c₁.2 - c₂.2 ≤ 2 * (r : ℤ) := by
  obtain ⟨s, fx, fy, ⟨ox, oy⟩, rfl⟩ := hform
  obtain ⟨z₁, hz₁, rfl⟩ := Finset.mem_image.mp h1
  obtain ⟨z₂, hz₂, rfl⟩ := Finset.mem_image.mp h2
  have hb1 := hext z₁ hz₁
  have hb2 := hext z₂ hz₂
  cases s <;> cases fx <;> cases fy <;> simp [place] <;>
    have := abs_le.mp hb1.1 <;> have := abs_le.mp hb1.2 <;>
    have := abs_le.mp hb2.1 <;> have := abs_le.mp hb2.2 <;> omega

private lemma rect_succ_eq (w k : ℕ) :
    rectangle (w, k) ∪ (rectangle (w, 1)).image (shift (k : ℤ)) = rectangle (w, k + 1) := by
  ext z
  simp only [Finset.mem_union, shift_mem, mem_rect, shift]
  omega

end OMA.P_mo_510284_R1_H1

theorem OMA.solution : OMA.R_mo_510284_R1.H1 := by
  classical
  intro p r hext
  dsimp only
  intro w h _hw _hwh
  open OMA.S_mo_510284 RectangleFrontier OMA.P_mo_510284_R1_H1 in
  constructor
  · rintro ⟨mask, hmask0, hmaskh, hstep⟩
    have hind : ∀ k : ℕ, k ≤ h →
        Tiles p (rectangle (w, k) ∪ (mask k).image (shift (k : ℤ))) := by
      intro k hk
      induction k with
      | zero =>
        have hempty : rectangle (w, 0) ∪ (mask 0).image (shift ((0 : ℕ) : ℤ)) = ∅ := by
          ext z
          simp [hmask0, mem_rect]
        rw [hempty]
        exact tiles_empty p
      | succ k ih =>
        have hklt : k < h := by omega
        have hprev := ih (by omega)
        obtain ⟨_, _, add, hadd_sub, hadd_tiles, hdisj_ma, hunion_ma⟩ := hstep k hklt
        have hadd_shift : Tiles p (add.image (shift (k : ℤ))) := shift_tiles hadd_tiles (k : ℤ)
        have hdisj_all :
            Disjoint (rectangle (w, k) ∪ (mask k).image (shift (k : ℤ)))
              (add.image (shift (k : ℤ))) := by
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          have hzadd : shift (-(k : ℤ)) z ∈ add := shift_mem.mp hz2
          have hzrect := mem_rect.mp (hadd_sub hzadd)
          simp only [shift] at hzrect
          rcases Finset.mem_union.mp hz1 with hzr | hzm
          · have hzr' := mem_rect.mp hzr
            omega
          · exact Finset.disjoint_left.mp hdisj_ma (shift_mem.mp hzm) hzadd
        have hjoin := join_tiles hprev hadd_shift hdisj_all
        have hEq :
            (rectangle (w, k) ∪ (mask k).image (shift (k : ℤ))) ∪ add.image (shift (k : ℤ)) =
              rectangle (w, k + 1) ∪ (mask (k + 1)).image (shift ((k + 1 : ℕ) : ℤ)) := by
          have h1 : (mask k).image (shift (k : ℤ)) ∪ add.image (shift (k : ℤ)) =
              (mask k ∪ add).image (shift (k : ℤ)) := (Finset.image_union _ _).symm
          rw [Finset.union_assoc, h1, hunion_ma, Finset.image_union]
          have hsh1 : (mask (k + 1)).image (fun c : Cell => (c.1, c.2 + 1)) =
              (mask (k + 1)).image (shift 1) := rfl
          rw [hsh1, shift_image_comp 1 (k : ℤ)]
          have hk1 : (1 : ℤ) + (k : ℤ) = ((k + 1 : ℕ) : ℤ) := by omega
          rw [hk1, ← Finset.union_assoc, rect_succ_eq w k]
        rwa [hEq] at hjoin
    have hfinal := hind h (le_refl h)
    have hEq : rectangle (w, h) ∪ (mask h).image (shift (h : ℤ)) = rectangle (w, h) := by
      simp [hmaskh]
    rwa [hEq] at hfinal
  · rintro ⟨pieces, hunion_p, hsep_p, hform_p⟩
    let before (j : ℕ) : Finset (Finset Cell) :=
      pieces.filter fun a => ∃ c ∈ a, c.2 < (j : ℤ)
    let startAt (j : ℕ) : Finset (Finset Cell) :=
      pieces.filter fun a => (∀ c ∈ a, (j : ℤ) ≤ c.2) ∧ (∃ c ∈ a, c.2 = (j : ℤ))
    let mask (j : ℕ) : Finset Cell :=
      (((before j).biUnion id).filter fun c => (j : ℤ) ≤ c.2).image (shift (-(j : ℤ)))
    let add (j : ℕ) : Finset Cell :=
      ((startAt j).biUnion id).image (shift (-(j : ℤ)))
    have hpiece_sub : ∀ a ∈ pieces, a ⊆ rectangle (w, h) := by
      intro a ha z hz
      rw [← hunion_p]
      exact Finset.mem_biUnion.mpr ⟨a, ha, hz⟩
    have hmask_sub : ∀ j : ℕ, mask j ⊆ rectangle (w, 2 * r) := by
      intro j z hz
      rw [shift_mem] at hz
      have hneg : -(-(j : ℤ)) = (j : ℤ) := neg_neg _
      rw [hneg] at hz
      obtain ⟨hmem_bi, hge⟩ := Finset.mem_filter.mp hz
      obtain ⟨a, ha_bef, hza⟩ := Finset.mem_biUnion.mp hmem_bi
      obtain ⟨ha_p, c₀, hc₀a, hc₀lt⟩ := Finset.mem_filter.mp ha_bef
      have hzr := mem_rect.mp (hpiece_sub a ha_p hza)
      have hdiff := piece_height_diff hext (hform_p a ha_p) hza hc₀a
      simp only [shift] at hzr hge hdiff
      exact mem_rect.mpr ⟨hzr.1, hzr.2.1, by omega, by omega⟩
    have hadd_sub : ∀ j : ℕ, add j ⊆ rectangle (w, 2 * r + 1) := by
      intro j z hz
      rw [shift_mem] at hz
      have hneg : -(-(j : ℤ)) = (j : ℤ) := neg_neg _
      rw [hneg] at hz
      obtain ⟨a, ha_st, hza⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨ha_p, hall, c₀, hc₀a, hc₀eq⟩ := Finset.mem_filter.mp ha_st
      have hzr := mem_rect.mp (hpiece_sub a ha_p hza)
      have hge := hall _ hza
      have hdiff := piece_height_diff hext (hform_p a ha_p) hza hc₀a
      simp only [shift] at hzr hge hdiff
      exact mem_rect.mpr ⟨hzr.1, hzr.2.1, by omega, by omega⟩
    have hbefore_succ : ∀ j : ℕ, before (j + 1) = before j ∪ startAt j := by
      intro j
      ext a
      simp only [before, startAt, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨ha, c, hca, hclt⟩
        by_cases hlt : ∃ u ∈ a, u.2 < (j : ℤ)
        · exact Or.inl ⟨ha, hlt⟩
        · push Not at hlt
          have hgec := hlt c hca
          exact Or.inr ⟨ha, hlt, c, hca, by omega⟩
      · rintro (⟨ha, c, hca, hclt⟩ | ⟨ha, _, c, hca, hceq⟩)
        · exact ⟨ha, c, hca, by omega⟩
        · exact ⟨ha, c, hca, by omega⟩
    refine ⟨mask, ?_, ?_, ?_⟩
    · ext z
      simp only [Finset.notMem_empty, iff_false]
      intro hz
      rw [shift_mem] at hz
      obtain ⟨hbi, _⟩ := Finset.mem_filter.mp hz
      obtain ⟨a, ha_bef, _⟩ := Finset.mem_biUnion.mp hbi
      obtain ⟨ha_p, c₀, hc₀a, hc₀lt⟩ := Finset.mem_filter.mp ha_bef
      have hzr := mem_rect.mp (hpiece_sub a ha_p hc₀a)
      omega
    · ext z
      simp only [Finset.notMem_empty, iff_false]
      intro hz
      rw [shift_mem] at hz
      have hneg : -(-(h : ℤ)) = (h : ℤ) := neg_neg _
      rw [hneg] at hz
      obtain ⟨hbi, hge⟩ := Finset.mem_filter.mp hz
      obtain ⟨a, ha_bef, hza⟩ := Finset.mem_biUnion.mp hbi
      obtain ⟨ha_p, _⟩ := Finset.mem_filter.mp ha_bef
      have hzr := mem_rect.mp (hpiece_sub a ha_p hza)
      omega
    · intro j hj
      refine ⟨hmask_sub j, hmask_sub (j + 1), add j, hadd_sub j, ?_, ?_, ?_⟩
      · exact shift_tiles (subtiles hsep_p hform_p (Finset.filter_subset _ pieces)) (-(j : ℤ))
      · rw [Finset.disjoint_left]
        intro z hz1 hz2
        rw [shift_mem] at hz1 hz2
        have hneg : -(-(j : ℤ)) = (j : ℤ) := neg_neg _
        rw [hneg] at hz1 hz2
        obtain ⟨hbi1, _⟩ := Finset.mem_filter.mp hz1
        obtain ⟨a, ha_bef, hza⟩ := Finset.mem_biUnion.mp hbi1
        obtain ⟨b, hb_st, hzb⟩ := Finset.mem_biUnion.mp hz2
        obtain ⟨ha_p, c₀, hc₀a, hc₀lt⟩ := Finset.mem_filter.mp ha_bef
        obtain ⟨hb_p, hball, _⟩ := Finset.mem_filter.mp hb_st
        have hne : a ≠ b := by
          intro heq
          subst heq
          have := hball c₀ hc₀a
          omega
        exact Finset.disjoint_left.mp (hsep_p a ha_p b hb_p hne) hza hzb
      · ext z
        have hsh_eq : (mask (j + 1)).image (fun c : Cell => (c.1, c.2 + 1)) =
            (mask (j + 1)).image (shift 1) := rfl
        rw [hsh_eq]
        simp only [Finset.mem_union, shift_mem]
        have hnegj : -(-(j : ℤ)) = (j : ℤ) := neg_neg _
        have hnegj1 : -(-((j + 1 : ℕ) : ℤ)) = ((j + 1 : ℕ) : ℤ) := neg_neg _
        have hsh_comp : shift ((j + 1 : ℕ) : ℤ) (shift (-1) z) = shift (j : ℤ) z := by
          rcases z with ⟨x, y⟩
          simp only [shift, Prod.mk.injEq, true_and]
          omega
        simp only [mask, add, shift_mem, hnegj, hnegj1, hsh_comp, Finset.mem_filter,
          Finset.mem_biUnion, id_eq]
        constructor
        · rintro (⟨⟨a, ha_bef, hza⟩, hge⟩ | ⟨a, ha_st, hza⟩)
          · have hge' : (j : ℤ) ≤ (shift (j : ℤ) z).2 := hge
            by_cases hgt : ((j + 1 : ℕ) : ℤ) ≤ (shift (j : ℤ) z).2
            · right
              refine ⟨⟨a, ?_, hza⟩, hgt⟩
              rw [hbefore_succ j]
              exact Finset.mem_union_left _ ha_bef
            · left
              have ha_p := (Finset.mem_filter.mp ha_bef).1
              have hzr := mem_rect.mp (hpiece_sub a ha_p hza)
              simp only [shift] at hzr hge' hgt
              exact mem_rect.mpr ⟨hzr.1, hzr.2.1, by omega, by omega⟩
          · obtain ⟨ha_p, hall, _⟩ := Finset.mem_filter.mp ha_st
            have hge' := hall _ hza
            by_cases hgt : ((j + 1 : ℕ) : ℤ) ≤ (shift (j : ℤ) z).2
            · right
              refine ⟨⟨a, ?_, hza⟩, hgt⟩
              rw [hbefore_succ j]
              exact Finset.mem_union_right _ ha_st
            · left
              have hzr := mem_rect.mp (hpiece_sub a ha_p hza)
              simp only [shift] at hzr hge' hgt
              exact mem_rect.mpr ⟨hzr.1, hzr.2.1, by omega, by omega⟩
        · rintro (hzr | ⟨⟨a, ha_bef1, hza⟩, hgt⟩)
          · have hzr' := mem_rect.mp hzr
            have hmem_big : shift (j : ℤ) z ∈ rectangle (w, h) := by
              simp only [mem_rect, shift]
              omega
            rw [← hunion_p] at hmem_big
            obtain ⟨a, ha_p, hza⟩ := Finset.mem_biUnion.mp hmem_big
            have ha_bef1 : a ∈ before (j + 1) := by
              refine Finset.mem_filter.mpr ⟨ha_p, shift (j : ℤ) z, hza, ?_⟩
              simp only [shift]
              omega
            rw [hbefore_succ j] at ha_bef1
            rcases Finset.mem_union.mp ha_bef1 with ha_bef | ha_st
            · left
              refine ⟨⟨a, ha_bef, hza⟩, ?_⟩
              simp only [shift]
              omega
            · right
              exact ⟨a, ha_st, hza⟩
          · rw [hbefore_succ j] at ha_bef1
            rcases Finset.mem_union.mp ha_bef1 with ha_bef | ha_st
            · left
              exact ⟨⟨a, ha_bef, hza⟩, by omega⟩
            · right
              exact ⟨a, ha_st, hza⟩
