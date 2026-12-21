import OMAReductions.R_Erdos101_erdos_101_R4_H2_R3_H2_R2_H2_R1_H2_R1

open EuclideanGeometry Finset
open scoped Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/Erdos101.erdos_101.R6.lean#L80-L85 (via LTS Wiki)
private lemma r2_ext {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/Erdos101.erdos_101.R6.lean#L86-L90 (via LTS Wiki)
private lemma lineMap_coord (a b : ℝ²) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap a b r) i = r * (b i - a i) + a i := by
  rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
  simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]

-- Adapted from https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/Erdos101.erdos_101.R6.lean#L256-L285 (via LTS Wiki)
private lemma line_bound {S : Finset ℝ²} (hnc : NonCollinearFor 5 (S : Set ℝ²))
    (f : ℝ² → Prop) [DecidablePred f] (a b : ℝ²)
    (h : ∀ p, f p → ∃ r : ℝ, AffineMap.lineMap a b r = p) :
    (S.filter f).card ≤ 4 := by
  have hcol : Collinear ℝ (↑(S.filter f) : Set ℝ²) := by
    have hLcol : Collinear ℝ (line[ℝ, a, b] : Set ℝ²) := by
      rw [collinear_iff_of_mem (left_mem_affineSpan_pair ℝ a b)]
      refine ⟨b -ᵥ a, fun x hx => ?_⟩
      obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
      exact ⟨r, by rw [← hr, AffineMap.lineMap_apply]⟩
    apply hLcol.subset
    intro p hp
    exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr (h p (mem_filter.mp hp).2)
  by_contra! hgt
  obtain ⟨W, hWsub, hW5⟩ := exists_subset_card_eq (by omega : 5 ≤ (S.filter f).card)
  exact hnc W (coe_subset.mpr (hWsub.trans (filter_subset _ S))) W.finite_toSet
    (by rwa [Set.ncard_coe_finset]) (hcol.subset (coe_subset.mpr hWsub))

private noncomputable def dual (a : ℝ²) : ℝ × ℝ := (a 0, -a 1)

private lemma pair_card {a b : ℝ²} (h : a 0 < b 0) :
    ({dual a, dual b} : Finset (ℝ × ℝ)).card = 2 :=
  card_pair (fun e => h.ne (congrArg Prod.fst e))

private lemma recover {a b c d : ℝ²} (h : a 0 < b 0) (k : c 0 < d 0)
    (e : ({dual a, dual b} : Finset (ℝ × ℝ)) = {dual c, dual d}) :
    a = c ∧ b = d := by
  have ha : dual a ∈ ({dual c, dual d} : Finset (ℝ × ℝ)) := e ▸ mem_insert_self _ _
  have hb : dual b ∈ ({dual c, dual d} : Finset (ℝ × ℝ)) := by rw [← e]; simp
  simp only [mem_insert, mem_singleton, dual, Prod.mk.injEq, neg_inj] at ha hb
  constructor <;> apply r2_ext <;> grind

-- The first and third points straddle the cut, so their x-coordinates differ.
private noncomputable def vertex (q : ℝ² × ℝ² × ℝ² × ℝ²) : ℝ × ℝ :=
  let u := (q.2.2.1 1 - q.1 1) / (q.2.2.1 0 - q.1 0)
  (u, q.1 0 * u - q.1 1)

private lemma incident (a b c d : ℝ²) (hac : a 0 < c 0)
    (h : ∃ α : ℝ, 0 < α ∧ α < 1 ∧ b = AffineMap.lineMap a c α)
    (k : ∃ β : ℝ, 0 < β ∧ β < 1 ∧ c = AffineMap.lineMap b d β) :
    let p := vertex (a,b,c,d)
    ∀ x ∈ ({a,b,c,d} : Finset ℝ²), x 0 * p.1 + -(x 1) = p.2 := by
  obtain ⟨α, _, _, hb⟩ := h
  obtain ⟨β, hβ, _, hc⟩ := k
  let u := (c 1 - a 1) / (c 0 - a 0)
  let v := a 0 * u - a 1
  have ha : a 0 * u - a 1 = v := rfl
  have hcu : c 0 * u - c 1 = v := by
    have hu : u * (c 0 - a 0) = c 1 - a 1 := div_mul_cancel₀ _ (sub_ne_zero.mpr hac.ne')
    linarith only [hu, ha]
  have hbu : b 0 * u - b 1 = v := by
    rw [hb, lineMap_coord, lineMap_coord]
    linear_combination (1 - α) * ha + α * hcu
  have hdu : d 0 * u - d 1 = v := by
    have he := hcu
    rw [hc, lineMap_coord, lineMap_coord] at he
    apply mul_left_cancel₀ hβ.ne'
    linear_combination he - (1 - β) * hbu
  intro p x hx
  change x 0 * u - x 1 = v
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> assumption

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R2_H2_R1_H2_R1.H1 := by
  intro V Q t hnc hQ
  let L := V.image dual
  have bound : ∀ u v : ℝ, (L.filter (fun l => l.1 * u + l.2 = v)).card ≤ 4 := by
    intro u v
    unfold L
    rw [filter_image]
    refine card_image_le.trans (line_bound hnc _ (WithLp.toLp 2 ![0, -v])
      (WithLp.toLp 2 ![1, u - v]) ?_)
    intro x hx
    change x 0 * u - x 1 = v at hx
    refine ⟨x 0, r2_ext ?_ ?_⟩ <;> rw [lineMap_coord]
    · change x 0 * (1 - 0) + 0 = x 0
      ring
    · change x 0 * (u - v - -v) + -v = x 1
      linarith
  let A := fun p : ℝ × ℝ => L.filter (fun l => l.1 < t ∧ l.1 * p.1 + l.2 = p.2)
  let B := fun p : ℝ × ℝ => L.filter (fun l => t < l.1 ∧ l.1 * p.1 + l.2 = p.2)
  -- Two witnesses on each side exhaust the four available lines.
  have spec : ∀ q ∈ Q,
      ({dual q.1, dual q.2.1} : Finset _) = A (vertex q) ∧
      ({dual q.2.2.1, dual q.2.2.2} : Finset _) = B (vertex q) := by
    rintro ⟨a,b,c,d⟩ hq
    obtain ⟨ha,hb,hc,hd,hab,hbt,htc,hcd,h,k⟩ := hQ _ hq
    let p := vertex (a,b,c,d)
    have hi := incident a b c d ((hab.trans hbt).trans htc) h k
    have hA : ({dual a,dual b} : Finset _) ⊆ A p := by
      simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨mem_filter.mpr ⟨mem_image_of_mem _ ha, hab.trans hbt, hi a (by simp)⟩,
        mem_filter.mpr ⟨mem_image_of_mem _ hb, hbt, hi b (by simp)⟩⟩
    have hB : ({dual c,dual d} : Finset _) ⊆ B p := by
      simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨mem_filter.mpr ⟨mem_image_of_mem _ hc, htc, hi c (by simp)⟩,
        mem_filter.mpr ⟨mem_image_of_mem _ hd, htc.trans hcd, hi d (by simp)⟩⟩
    have dis : Disjoint (A p) (B p) := disjoint_left.mpr fun _ hx hy =>
      lt_asymm (mem_filter.mp hx).2.1 (mem_filter.mp hy).2.1
    have sub : A p ∪ B p ⊆ L.filter (fun l => l.1 * p.1 + l.2 = p.2) := by
      intro l hl
      rcases mem_union.mp hl with h | h <;>
        exact mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.2⟩
    have total := (card_le_card sub).trans (bound p.1 p.2)
    rw [card_union_of_disjoint dis] at total
    have ca := card_le_card hA
    have cb := card_le_card hB
    rw [pair_card hab] at ca
    rw [pair_card hcd] at cb
    exact ⟨eq_of_subset_of_card_le hA (by rw [pair_card hab]; change (A p).card ≤ 2; omega),
      eq_of_subset_of_card_le hB (by rw [pair_card hcd]; change (B p).card ≤ 2; omega)⟩
  refine ⟨L, Q.image vertex, card_image_le, ?_, ?_, bound, ?_⟩
  · apply le_of_eq
    symm
    apply card_image_of_injOn
    rintro ⟨a,b,c,d⟩ hx ⟨e,f,g,i⟩ hy he
    obtain ⟨xa,xb⟩ := spec _ hx
    obtain ⟨ya,yb⟩ := spec _ hy
    rw [he] at xa xb
    obtain ⟨_,_,_,_,hab,_,_,hcd,_⟩ := hQ _ hx
    obtain ⟨_,_,_,_,hef,_,_,hgi,_⟩ := hQ _ hy
    obtain ⟨rfl,rfl⟩ := recover hab hef (xa.trans ya.symm)
    obtain ⟨rfl,rfl⟩ := recover hcd hgi (xb.trans yb.symm)
    rfl
  · intro m
    unfold L
    rw [filter_image]
    refine card_image_le.trans (line_bound hnc _ (WithLp.toLp 2 ![m, 0])
      (WithLp.toLp 2 ![m, 1]) ?_)
    intro x hx
    change x 0 = m at hx
    refine ⟨x 1, r2_ext ?_ ?_⟩ <;> rw [lineMap_coord]
    · change x 1 * (m - m) + m = x 0
      simp [hx]
    · change x 1 * (1 - 0) + 0 = x 1
      ring
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    obtain ⟨_,_,_,_,hab,_,_,hcd,_⟩ := hQ _ hq
    obtain ⟨ha,hb⟩ := spec _ hq
    change 2 ≤ (A (vertex q)).card ∧ 2 ≤ (B (vertex q)).card
    rw [← ha, ← hb, pair_card hab, pair_card hcd]
    exact ⟨le_rfl, le_rfl⟩
