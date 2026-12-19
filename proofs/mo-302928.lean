import OMAStatements.S_mo_302928
/- References:
Myroslav Kryven, Alexander Ravsky, and Alexander Wolff, Drawing Graphs on Few Circles and Few Spheres, 2019, Figures 5a and 6a and Proposition 7, https://arxiv.org/abs/1709.06965
Ulrike Scherm, Minimale Überdeckung von Knoten und Kanten in Graphen durch Geraden, 2016, Figure 2.1c, https://www1.pub.informatik.uni-wuerzburg.de/pub/theses/2016-scherm-bachelor.pdf
Alexander Wolff and Alexander Ravsky, Straight-line drawing of regular polyhedra, 2018, https://mathoverflow.net/questions/302928
-/

-- Problem: Straight-line drawing of regular polyhedra
-- Upstream: formal-conjectures statements/mo-302928.lean:0 (declaration OMA.S_mo_302928.main)
-- Credit: @julianibarz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace LineCover302928

open OMA.S_mo_302928 Set Filter Finset
open scoped Topology

private abbrev IntPoint := ℤ × ℤ

private def pt (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

private def embed (p : IntPoint) : Plane := pt p.1 p.2

private theorem plane_ext {u v : Plane} (h₀ : u 0 = v 0) (h₁ : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · exact h₀
  · exact h₁

private theorem embed_injective : Function.Injective embed := by
  intro p q h
  exact Prod.ext (Int.cast_injective (congrArg (fun v : Plane => v 0) h))
    (Int.cast_injective (congrArg (fun v : Plane => v 1) h))

private theorem open_weights {a b z : Plane}
    (h : z ∈ openSegment ℝ a b) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      z 0 = a 0 + t * (b 0 - a 0) ∧ z 1 = a 1 + t * (b 1 - a 1) := by
  obtain ⟨s, t, hs, ht, hst, hz⟩ := h
  have hx := congrArg (fun p : Plane => p 0) hz
  have hy := congrArg (fun p : Plane => p 1) hz
  change s * a 0 + t * b 0 = z 0 at hx
  change s * a 1 + t * b 1 = z 1 at hy
  rw [show s = 1 - t by linarith] at hx hy
  exact ⟨t, ht, by linarith, by linarith, by linarith⟩

private def orient (a b c : IntPoint) : ℤ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

private def determinant (a b c : Plane) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

private theorem orient_eq (a b c : IntPoint) :
    (orient a b c : ℝ) = determinant (embed a) (embed b) (embed c) := by
  simp only [orient, determinant, Int.cast_sub, Int.cast_mul]
  rfl

private theorem det_open {a b c z : Plane} (h : z ∈ openSegment ℝ b c) (p : Plane) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      determinant a p z = (1 - t) * determinant a p b + t * determinant a p c := by
  obtain ⟨t, ht, ht', h₀, h₁⟩ := open_weights h
  exact ⟨t, ht, ht', by unfold determinant; rw [h₀, h₁]; ring⟩

private theorem det_zero_open {a b z : Plane} (h : z ∈ openSegment ℝ a b) :
    determinant a b z = 0 := by
  obtain ⟨t, _, _, h₀, h₁⟩ := open_weights h
  unfold determinant
  rw [h₀, h₁]
  ring

private def outside (a b c : IntPoint) : Bool :=
  decide (orient a b c ≠ 0 ∨
    0 ≤ (c.1 - a.1) * (c.1 - b.1) + (c.2 - a.2) * (c.2 - b.2))

private theorem outside_sound {a b c : IntPoint} (hab : a ≠ b)
    (h : outside a b c = true) : embed c ∉ openSegment ℝ (embed a) (embed b) := by
  intro hc
  have hh := of_decide_eq_true h
  rcases hh with hne | hdot
  · apply hne
    exact_mod_cast ((orient_eq a b c).trans (det_zero_open hc))
  obtain ⟨t, ht, ht', h₀, h₁⟩ := open_weights hc
  change (c.1 : ℝ) = a.1 + t * ((b.1 : ℝ) - a.1) at h₀
  change (c.2 : ℝ) = a.2 + t * ((b.2 : ℝ) - a.2) at h₁
  have hreal : (0 : ℝ) ≤ ((c.1 : ℝ) - a.1) * ((c.1 : ℝ) - b.1) +
      ((c.2 : ℝ) - a.2) * ((c.2 : ℝ) - b.2) := by exact_mod_cast hdot
  have hpos : 0 < ((b.1 : ℝ) - a.1)^2 + ((b.2 : ℝ) - a.2)^2 := by
    by_cases hx : a.1 = b.1
    · have hy : a.2 ≠ b.2 := fun h => hab (Prod.ext hx h)
      have hh : (b.2 : ℝ) - a.2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hy.symm)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hh)
    · have hh : (b.1 : ℝ) - a.1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Ne.symm hx))
      exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hh) (sq_nonneg _)
  apply (not_lt_of_ge hreal)
  calc
    _ = t * (t - 1) * (((b.1 : ℝ) - a.1)^2 + ((b.2 : ℝ) - a.2)^2) := by
      rw [h₀, h₁]
      ring
    _ < 0 := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ht (sub_neg.mpr ht')) hpos

private def oneSide (a b c d : IntPoint) : Prop :=
  (0 ≤ orient a b c ∧ 0 ≤ orient a b d ∧ 0 < orient a b c + orient a b d) ∨
  (orient a b c ≤ 0 ∧ orient a b d ≤ 0 ∧ orient a b c + orient a b d < 0)

private instance instDecidableOneSide (a b c d : IntPoint) : Decidable (oneSide a b c d) :=
  inferInstanceAs (Decidable (_ ∨ _))

private theorem oneSide_sound {a b c d : IntPoint} {z : Plane}
    (h : oneSide a b c d) (h₁ : z ∈ openSegment ℝ (embed a) (embed b))
    (h₂ : z ∈ openSegment ℝ (embed c) (embed d)) : False := by
  obtain ⟨t, ht, ht', he⟩ := det_open (a := embed a) h₂ (embed b)
  rw [det_zero_open h₁, ← orient_eq, ← orient_eq] at he
  have hs : 0 < 1 - t := sub_pos.mpr ht'
  rcases h with ⟨hc, hd, hh⟩ | ⟨hc, hd, hh⟩
  · have hc' : (0 : ℝ) ≤ (orient a b c : ℝ) := by exact_mod_cast hc
    have hd' : (0 : ℝ) ≤ (orient a b d : ℝ) := by exact_mod_cast hd
    have hh' : (0 : ℝ) < (orient a b c : ℝ) + (orient a b d : ℝ) := by exact_mod_cast hh
    rcases lt_or_eq_of_le hc' with hp | hp
    · linarith [mul_pos hs hp, mul_nonneg ht.le hd']
    · have hd'' : (0 : ℝ) < (orient a b d : ℝ) := by linarith
      linarith [mul_nonneg hs.le hc', mul_pos ht hd'']
  · have hc' : (orient a b c : ℝ) ≤ 0 := by exact_mod_cast hc
    have hd' : (orient a b d : ℝ) ≤ 0 := by exact_mod_cast hd
    have hh' : (orient a b c : ℝ) + (orient a b d : ℝ) < 0 := by exact_mod_cast hh
    rcases lt_or_eq_of_le hc' with hp | hp
    · linarith [mul_neg_of_pos_of_neg hs hp, mul_nonpos_of_nonneg_of_nonpos ht.le hd']
    · have hd'' : (orient a b d : ℝ) < 0 := by linarith
      linarith [mul_nonpos_of_nonneg_of_nonpos hs.le hc', mul_neg_of_pos_of_neg ht hd'']

private def apartCoord (a b c d : ℤ) : Prop :=
  max a b ≤ min c d ∧ (a ≠ b ∨ c ≠ d)

private instance instDecidableApartCoord (a b c d : ℤ) : Decidable (apartCoord a b c d) :=
  inferInstanceAs (Decidable (_ ∧ _))

private def separated (a b c d : IntPoint) : Bool :=
  decide (oneSide a b c d ∨ oneSide c d a b ∨
    apartCoord a.1 b.1 c.1 d.1 ∨ apartCoord c.1 d.1 a.1 b.1 ∨
    apartCoord a.2 b.2 c.2 d.2 ∨ apartCoord c.2 d.2 a.2 b.2)

private theorem apartCoord_sound {a b c d : ℤ} {t u : ℝ}
    (h : apartCoord a b c d) (ht : 0 < t) (ht' : t < 1) (hu : 0 < u) (hu' : u < 1) :
    (a : ℝ) + t * ((b : ℝ) - a) ≠ (c : ℝ) + u * ((d : ℝ) - c) := by
  have hmax : max (a : ℝ) (b : ℝ) ≤ min (c : ℝ) (d : ℝ) := by exact_mod_cast h.1
  have hle : (a : ℝ) + t * ((b : ℝ) - a) ≤ max (a : ℝ) (b : ℝ) := by
    have ha := le_max_left (a : ℝ) (b : ℝ)
    have hb := le_max_right (a : ℝ) (b : ℝ)
    nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hb),
      mul_nonneg (sub_nonneg.mpr ht'.le) (sub_nonneg.mpr ha)]
  have hge : min (c : ℝ) (d : ℝ) ≤ (c : ℝ) + u * ((d : ℝ) - c) := by
    have hc := min_le_left (c : ℝ) (d : ℝ)
    have hd := min_le_right (c : ℝ) (d : ℝ)
    nlinarith [mul_nonneg hu.le (sub_nonneg.mpr hd),
      mul_nonneg (sub_nonneg.mpr hu'.le) (sub_nonneg.mpr hc)]
  rcases h.2 with hab | hcd
  · have hab' : (a : ℝ) ≠ b := by exact_mod_cast hab
    have hlt : (a : ℝ) + t * ((b : ℝ) - a) < max (a : ℝ) (b : ℝ) := by
      rcases lt_or_gt_of_ne hab' with hh | hh
      · rw [max_eq_right hh.le]
        nlinarith [mul_pos (sub_pos.mpr ht') (sub_pos.mpr hh)]
      · rw [max_eq_left hh.le]
        nlinarith [mul_pos ht (sub_pos.mpr hh)]
    exact ne_of_lt (hlt.trans_le (hmax.trans hge))
  · have hcd' : (c : ℝ) ≠ d := by exact_mod_cast hcd
    have hlt : min (c : ℝ) (d : ℝ) < (c : ℝ) + u * ((d : ℝ) - c) := by
      rcases lt_or_gt_of_ne hcd' with hh | hh
      · rw [min_eq_left hh.le]
        nlinarith [mul_pos hu (sub_pos.mpr hh)]
      · rw [min_eq_right hh.le]
        nlinarith [mul_pos (sub_pos.mpr hu') (sub_pos.mpr hh)]
    exact ne_of_lt ((hle.trans hmax).trans_lt hlt)

private theorem separated_sound {a b c d : IntPoint}
    (h : separated a b c d = true) :
    Disjoint (openSegment ℝ (embed a) (embed b)) (openSegment ℝ (embed c) (embed d)) := by
  rw [Set.disjoint_left]
  intro z h₁ h₂
  rcases of_decide_eq_true h with h | h | h | h | h | h
  · exact oneSide_sound h h₁ h₂
  · exact oneSide_sound h h₂ h₁
  all_goals
    obtain ⟨t, ht, ht', tx, ty⟩ := open_weights h₁
    obtain ⟨u, hu, hu', ux, uy⟩ := open_weights h₂
  · exact apartCoord_sound h ht ht' hu hu' (tx.symm.trans ux)
  · exact apartCoord_sound h hu hu' ht ht' (ux.symm.trans tx)
  · exact apartCoord_sound h ht ht' hu hu' (ty.symm.trans uy)
  · exact apartCoord_sound h hu hu' ht ht' (uy.symm.trans ty)

private theorem mem_span_of_det {a b c : Plane} (hab : a ≠ b)
    (h : determinant a b c = 0) : c ∈ affineSpan ℝ ({a, b} : Set Plane) := by
  have h₀ : a ∈ affineSpan ℝ ({a, b} : Set Plane) := subset_affineSpan ℝ _ (by simp)
  have h₁ : b ∈ affineSpan ℝ ({a, b} : Set Plane) := subset_affineSpan ℝ _ (by simp)
  by_cases hx : b 0 = a 0
  · have hy : b 1 - a 1 ≠ 0 := sub_ne_zero.mpr (fun hy => hab (plane_ext hx.symm hy.symm))
    have hc : c 0 = a 0 := by
      unfold determinant at h
      rw [hx, sub_self, zero_mul, zero_sub, neg_eq_zero] at h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hy)
    let t := (c 1 - a 1) / (b 1 - a 1)
    have he : AffineMap.lineMap a b t = c := by
      rw [AffineMap.lineMap_apply_module]
      apply plane_ext
      · change (1 - t) * a 0 + t * b 0 = c 0
        rw [hx, hc]
        ring
      · change (1 - t) * a 1 + t * b 1 = c 1
        dsimp [t]
        field_simp
        ring
    rw [← he]
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  · have hx' : b 0 - a 0 ≠ 0 := sub_ne_zero.mpr hx
    let t := (c 0 - a 0) / (b 0 - a 0)
    have he : AffineMap.lineMap a b t = c := by
      rw [AffineMap.lineMap_apply_module]
      apply plane_ext
      · change (1 - t) * a 0 + t * b 0 = c 0
        dsimp [t]
        field_simp
        ring
      · change (1 - t) * a 1 + t * b 1 = c 1
        dsimp [t]
        field_simp
        unfold determinant at h
        linarith
    rw [← he]
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

private theorem cover_certificate {V : Type} {n m k : ℕ} (G : SimpleGraph V)
    (idx : V → Fin n) (p : Fin n → IntPoint)
    (edge : Fin m → Fin n × Fin n) (rep : Fin k → Fin n × Fin n)
    (hidx : Function.Injective idx) (hp : Function.Injective p)
    (hadj : ∀ u v, G.Adj u v → ∃ i, edge i = (idx u, idx v) ∨ edge i = (idx v, idx u))
    (hne : ∀ i, (edge i).1 ≠ (edge i).2)
    (hrep : ∀ i, (rep i).1 ≠ (rep i).2)
    (hv : ∀ i j, outside (p (edge i).1) (p (edge i).2) (p j) = true)
    (he : ∀ i j, i ≠ j → separated (p (edge i).1) (p (edge i).2)
      (p (edge j).1) (p (edge j).2) = true)
    (hcover : ∀ i, ∃ j, orient (p (rep j).1) (p (rep j).2) (p (edge i).1) = 0 ∧
      orient (p (rep j).1) (p (rep j).2) (p (edge i).2) = 0) :
    HasLineCover G k := by
  classical
  let pos := embed ∘ p ∘ idx
  let L : Fin k → AffineSubspace ℝ Plane := fun i =>
    affineSpan ℝ ({embed (p (rep i).1), embed (p (rep i).2)} : Set Plane)
  refine ⟨pos, Finset.univ.image L, ⟨embed_injective.comp (hp.comp hidx), ?_, ?_⟩,
    Finset.card_image_le.trans (by simp), ?_, ?_⟩
  · intro u v huv w
    obtain ⟨i, hi⟩ := hadj u v huv
    have hr := outside_sound (hp.ne (hne i)) (hv i (idx w))
    rcases hi with hi | hi
    · simpa [hi, pos] using hr
    · simpa [hi, pos, openSegment_symm] using hr
  · intro u v x y huv hxy hne'
    obtain ⟨i, hi⟩ := hadj u v huv
    obtain ⟨j, hj⟩ := hadj x y hxy
    have hij : i ≠ j := by
      intro heq
      subst j
      apply hne'
      rcases hi with hi | hi <;> rcases hj with hj | hj <;>
        rw [hi] at hj <;> obtain ⟨h₁,h₂⟩ := Prod.mk.inj hj
      · rw [hidx h₁, hidx h₂]
      · rw [hidx h₁, hidx h₂]
        exact Sym2.eq_swap
      · rw [hidx h₁, hidx h₂]
        exact Sym2.eq_swap
      · rw [hidx h₁, hidx h₂]
    have hh := separated_sound (he i j hij)
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · simpa [hi, hj, pos] using hh
    · simpa [hi, hj, pos, openSegment_symm ℝ (embed (p (idx y))) (embed (p (idx x)))] using hh
    · simpa [hi, hj, pos, openSegment_symm ℝ (embed (p (idx v))) (embed (p (idx u)))] using hh
    · simpa [hi, hj, pos, openSegment_symm ℝ (embed (p (idx v))) (embed (p (idx u))),
        openSegment_symm ℝ (embed (p (idx y))) (embed (p (idx x)))] using hh
  · intro l hl
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hl
    exact ⟨_, _, embed_injective.ne (hp.ne (hrep i)), rfl⟩
  · intro u v huv
    obtain ⟨i, hi⟩ := hadj u v huv
    obtain ⟨j, h₁, h₂⟩ := hcover i
    have hj := embed_injective.ne (hp.ne (hrep j))
    have hm₁ : embed (p (edge i).1) ∈ L j :=
      mem_span_of_det hj (by rw [← orient_eq, h₁, Int.cast_zero])
    have hm₂ : embed (p (edge i).2) ∈ L j :=
      mem_span_of_det hj (by rw [← orient_eq, h₂, Int.cast_zero])
    refine ⟨L j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, ?_⟩
    rcases hi with hi | hi
    · exact ⟨by simpa [hi, pos] using hm₁, by simpa [hi, pos] using hm₂⟩
    · exact ⟨by simpa [hi, pos] using hm₂, by simpa [hi, pos] using hm₁⟩


private abbrev Ico := Bool ⊕ (Bool × Fin 5)
private abbrev Dodec := Fin 10 ⊕ Fin 10

private def icoIdx : Ico → Fin 12
  | .inl false => 0
  | .inl true => 1
  | .inr (false, i) => ⟨2 + i.val, by omega⟩
  | .inr (true, i) => ⟨7 + i.val, by omega⟩

private def dodecIdx : Dodec → Fin 20
  | .inl i => ⟨i.val, by omega⟩
  | .inr i =>
    if i.val % 2 = 0 then ⟨10 + i.val / 2, by omega⟩ else ⟨15 + i.val / 2, by omega⟩

private instance icoDec : DecidableRel icosahedralGraph.Adj := by
  intro u v
  rcases u with u | ⟨r, i⟩ <;> rcases v with v | ⟨s, j⟩ <;>
    unfold icosahedralGraph SimpleGraph.fromRel <;> dsimp <;> infer_instance

private instance dodecDec : DecidableRel dodecahedralGraph.Adj := by
  intro u v
  cases u <;> cases v <;>
    unfold dodecahedralGraph SimpleGraph.fromRel <;> dsimp <;> infer_instance

private def icoPoint : Fin 12 → IntPoint :=
  ![(0, 0), (16, 12), (37, 0), (0, 37), (2, 20), (4, 3), (15, 2), (20, 15), (3, 30), (9, 16), (12, 9), (30, 4)]

private def icoEdge : Fin 30 → Fin 12 × Fin 12 :=
  ![(0, 2), (1, 7), (2, 3), (7, 8), (2, 7), (2, 11), (0, 3), (1, 8), (3, 4), (8, 9), (3, 8), (3, 7), (0, 4), (1, 9), (4, 5), (9, 10), (4, 9), (4, 8), (0, 5), (1, 10), (5, 6), (10, 11), (5, 10), (5, 9), (0, 6), (1, 11), (6, 2), (11, 7), (6, 11), (6, 10)]

private def icoRep : Fin 15 → Fin 12 × Fin 12 :=
  ![(0, 2), (1, 7), (2, 3), (7, 8), (2, 11), (0, 3), (1, 8), (3, 4), (8, 9), (3, 7), (0, 4), (5, 6), (10, 11), (5, 9), (0, 6)]

private theorem icoAdj (u v : Ico) :
    icosahedralGraph.Adj u v →
    ∃ i, icoEdge i = (icoIdx u, icoIdx v) ∨ icoEdge i = (icoIdx v, icoIdx u) := by
  revert u v
  decide

private theorem icoOutside (i : Fin 30) :
    ∀ j, outside (icoPoint (icoEdge i).1) (icoPoint (icoEdge i).2) (icoPoint j) = true := by
  fin_cases i <;> decide

private theorem icoSeparated (i : Fin 30) :
    ∀ j, i ≠ j → separated (icoPoint (icoEdge i).1) (icoPoint (icoEdge i).2)
      (icoPoint (icoEdge j).1) (icoPoint (icoEdge j).2) = true := by
  fin_cases i <;> decide

theorem icoUpper : HasLineCover icosahedralGraph 15 := by
  apply cover_certificate _ icoIdx icoPoint icoEdge icoRep
  · change ∀ u v, icoIdx u = icoIdx v → u = v
    decide
  · change ∀ u v, icoPoint u = icoPoint v → u = v
    decide
  · exact icoAdj
  · decide
  · decide
  · exact icoOutside
  · exact icoSeparated
  · intro i
    fin_cases i <;> decide

private def dodecPoint : Fin 20 → IntPoint :=
  ![(0, 0), (255255, 0), (677586, 0), (850850, 0), (1531530, 0), (1191190, 340340), (0, 1531530), (0, 1064778), (0, 364650), (0, 340340), (-1531530, 0), (1272348, -934626), (3063060, -1531530), (0, 3063060), (-1111110, 840840), (255255, 255255), (612612, 102102), (461006, 340340), (255255, 663663), (255255, 340340)]

private def dodecEdge : Fin 30 → Fin 20 × Fin 20 :=
  ![(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 0), (10, 11), (11, 12), (12, 13), (13, 14), (14, 10), (15, 16), (16, 17), (17, 18), (18, 19), (19, 15), (0, 10), (2, 11), (4, 12), (6, 13), (8, 14), (1, 15), (3, 16), (5, 17), (7, 18), (9, 19)]

private def dodecRep : Fin 10 → Fin 20 × Fin 20 :=
  ![(0, 1), (4, 5), (6, 7), (10, 11), (12, 13), (13, 14), (15, 16), (16, 17), (18, 19), (5, 17)]

private theorem dodecAdj (u v : Dodec) :
    dodecahedralGraph.Adj u v →
    ∃ i, dodecEdge i = (dodecIdx u, dodecIdx v) ∨ dodecEdge i = (dodecIdx v, dodecIdx u) := by
  revert u v
  decide

private theorem dodecOutside (i : Fin 30) :
    ∀ j, outside (dodecPoint (dodecEdge i).1) (dodecPoint (dodecEdge i).2) (dodecPoint j) = true := by
  fin_cases i <;> decide

private theorem dodecSeparated (i : Fin 30) :
    ∀ j, i ≠ j → separated (dodecPoint (dodecEdge i).1) (dodecPoint (dodecEdge i).2)
      (dodecPoint (dodecEdge j).1) (dodecPoint (dodecEdge j).2) = true := by
  fin_cases i <;> decide

theorem dodecUpper : HasLineCover dodecahedralGraph 10 := by
  apply cover_certificate _ dodecIdx dodecPoint dodecEdge dodecRep
  · change ∀ u v, dodecIdx u = dodecIdx v → u = v
    decide
  · change ∀ u v, dodecPoint u = dodecPoint v → u = v
    decide
  · exact dodecAdj
  · decide
  · decide
  · exact dodecOutside
  · exact dodecSeparated
  · intro i
    fin_cases i <;> decide

private def dodecDecode (i : Fin 20) : Dodec :=
  if h : i.val < 10 then .inl ⟨i.val, h⟩
  else if h' : i.val < 15 then .inr ⟨2*(i.val-10), by omega⟩
  else .inr ⟨2*(i.val-15)+1, by omega⟩

private theorem dodecDecode_encode : ∀ u, dodecDecode (dodecIdx u) = u := by decide

private def pentagonIndices : Fin 12 → Fin 5 → Fin 20 :=
  ![![0, 1, 2, 11, 10],
    ![0, 1, 15, 19, 9],
    ![0, 9, 8, 14, 10],
    ![1, 2, 3, 16, 15],
    ![2, 3, 4, 12, 11],
    ![3, 4, 5, 17, 16],
    ![4, 5, 6, 13, 12],
    ![5, 6, 7, 18, 17],
    ![6, 7, 8, 14, 13],
    ![7, 8, 9, 19, 18],
    ![10, 11, 12, 13, 14],
    ![15, 16, 17, 18, 19]]

private def pentagon (i : Fin 12) (j : Fin 5) : Dodec :=
  dodecDecode (pentagonIndices i j)

private def complementIndices : Fin 12 → Fin 15 → Fin 20 :=
  ![![3, 4, 16, 5, 12, 15, 17, 6, 13, 19, 18, 7, 14, 9, 8],
    ![2, 3, 11, 4, 16, 10, 12, 5, 17, 14, 13, 6, 18, 8, 7],
    ![1, 2, 15, 3, 11, 16, 19, 4, 12, 17, 18, 5, 13, 7, 6],
    ![0, 9, 10, 8, 19, 11, 14, 7, 18, 12, 13, 6, 17, 4, 5],
    ![0, 1, 9, 10, 15, 8, 19, 14, 16, 7, 18, 13, 17, 6, 5],
    ![0, 1, 9, 10, 2, 15, 8, 19, 11, 14, 7, 18, 12, 13, 6],
    ![0, 1, 9, 10, 2, 15, 8, 19, 11, 14, 3, 16, 7, 18, 17],
    ![0, 1, 9, 10, 2, 15, 8, 19, 11, 14, 3, 16, 12, 13, 4],
    ![0, 1, 9, 10, 2, 15, 19, 11, 3, 16, 18, 12, 4, 17, 5],
    ![0, 1, 10, 2, 15, 11, 14, 3, 16, 12, 13, 4, 17, 6, 5],
    ![0, 1, 9, 2, 15, 8, 19, 3, 16, 7, 18, 4, 17, 6, 5],
    ![0, 1, 9, 10, 2, 8, 11, 14, 3, 7, 12, 13, 4, 6, 5]]

private def complementVertex (i : Fin 12) (j : Fin 15) : Dodec :=
  dodecDecode (complementIndices i j)

private def parentIndex : Fin 12 → Fin 15 → Fin 15 :=
  ![![0, 0, 0, 1, 1, 2, 2, 3, 4, 5, 6, 7, 8, 9, 11],
    ![0, 0, 0, 1, 1, 2, 2, 3, 4, 5, 6, 7, 8, 9, 11],
    ![0, 0, 0, 1, 1, 2, 2, 3, 4, 5, 6, 7, 8, 10, 11],
    ![0, 0, 0, 1, 1, 2, 2, 3, 4, 5, 6, 7, 8, 9, 11],
    ![0, 0, 0, 0, 1, 2, 2, 3, 4, 5, 6, 7, 8, 9, 12],
    ![0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 6, 7, 8, 9, 10],
    ![0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 5, 6, 7, 11],
    ![0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 5, 8, 9, 10],
    ![0, 0, 0, 0, 1, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12],
    ![0, 0, 0, 1, 1, 2, 2, 3, 4, 5, 6, 7, 8, 10, 11],
    ![0, 0, 0, 1, 1, 2, 2, 3, 4, 5, 6, 7, 8, 9, 11],
    ![0, 0, 0, 0, 1, 2, 3, 3, 4, 5, 6, 7, 8, 9, 12]]

private theorem pentagon_injective (i : Fin 12) :
    ∀ (a b : Fin 5), pentagon i a = pentagon i b → a = b := by
  fin_cases i <;> decide

private theorem pentagon_edges (i : Fin 12) :
    ∀ (j : Fin 5), dodecahedralGraph.Adj (pentagon i j) (pentagon i (j+1)) := by
  fin_cases i <;> decide

private theorem pentagon_no_chords (i : Fin 12) :
    ∀ j k : Fin 5, dodecahedralGraph.Adj (pentagon i j) (pentagon i k) → k=j+1 ∨ k=j-1 := by
  fin_cases i <;> decide

private theorem complement_coverage (i : Fin 12) :
    ∀ u : Dodec, (∀ j, u ≠ pentagon i j) →
    ∃ k : Fin 15, complementVertex i k = u := by
  fin_cases i <;> decide

private theorem complement_disjoint (i : Fin 12) :
    ∀ (k : Fin 15) (j : Fin 5), complementVertex i k ≠ pentagon i j := by
  fin_cases i <;> decide

private theorem complement_parent (i : Fin 12) : ∀ j : Fin 15, j ≠ 0 →
    (parentIndex i j).val < j.val ∧
      dodecahedralGraph.Adj (complementVertex i j) (complementVertex i (parentIndex i j)) := by
  fin_cases i <;> decide

private def pairInCycle (u a b : Dodec) (ij : Fin 12 × Fin 5) : Prop :=
  pentagon ij.1 ij.2 = u ∧
    ((pentagon ij.1 (ij.2+1) = a ∧ pentagon ij.1 (ij.2-1) = b) ∨
      (pentagon ij.1 (ij.2+1) = b ∧ pentagon ij.1 (ij.2-1) = a))

private instance pairInCycleDec (u a b : Dodec) (ij : Fin 12 × Fin 5) :
    Decidable (pairInCycle u a b ij) := by unfold pairInCycle; infer_instance

private def incidentPentagons : Fin 20 → Fin 3 → Fin 12 × Fin 5 :=
  ![![(0, 0), (1, 0), (2, 0)],
    ![(0, 1), (1, 1), (3, 0)],
    ![(0, 2), (3, 1), (4, 0)],
    ![(3, 2), (4, 1), (5, 0)],
    ![(4, 2), (5, 1), (6, 0)],
    ![(5, 2), (6, 1), (7, 0)],
    ![(6, 2), (7, 1), (8, 0)],
    ![(7, 2), (8, 1), (9, 0)],
    ![(2, 2), (8, 2), (9, 1)],
    ![(1, 4), (2, 1), (9, 2)],
    ![(0, 4), (2, 4), (10, 0)],
    ![(0, 3), (4, 4), (10, 1)],
    ![(4, 3), (6, 4), (10, 2)],
    ![(6, 3), (8, 4), (10, 3)],
    ![(2, 3), (8, 3), (10, 4)],
    ![(1, 2), (3, 4), (11, 0)],
    ![(3, 3), (5, 4), (11, 1)],
    ![(5, 3), (7, 4), (11, 2)],
    ![(7, 3), (9, 4), (11, 3)],
    ![(1, 3), (9, 3), (11, 4)]]

set_option maxRecDepth 2048 in
private theorem pentagon_pair_cert (ix : Fin 20) :
    ∀ a b : Dodec, a ≠ b →
      dodecahedralGraph.Adj (dodecDecode ix) a → dodecahedralGraph.Adj (dodecDecode ix) b →
      ∃ j : Fin 3, pairInCycle (dodecDecode ix) a b (incidentPentagons ix j) := by
  fin_cases ix <;> decide

private theorem pentagon_pair (ix : Fin 20) (a b : Dodec) (hne : a ≠ b)
    (ha : dodecahedralGraph.Adj (dodecDecode ix) a)
    (hb : dodecahedralGraph.Adj (dodecDecode ix) b) :
    ∃ i : Fin 12, ∃ j : Fin 5, pentagon i j = dodecDecode ix ∧
      ((pentagon i (j+1) = a ∧ pentagon i (j-1) = b) ∨
       (pentagon i (j+1) = b ∧ pentagon i (j-1) = a)) := by
  obtain ⟨ij,h⟩ := pentagon_pair_cert ix a b hne ha hb
  exact ⟨(incidentPentagons ix ij).1,(incidentPentagons ix ij).2,h⟩

private theorem dodec_three_neighbors (ix : Fin 20) :
    ((Finset.univ : Finset Dodec).filter
      (fun v => @decide (dodecahedralGraph.Adj (dodecDecode ix) v)
        (dodecDec _ _) = true)).card = 3 := by
  fin_cases ix <;> decide

private theorem dodec_degree (u : Dodec) :
    ((Finset.univ : Finset Dodec).filter (dodecahedralGraph.Adj u)).card = 3 := by
  have h := dodec_three_neighbors (dodecIdx u)
  rw [dodecDecode_encode] at h
  have he : (Finset.univ : Finset Dodec).filter (dodecahedralGraph.Adj u) =
      Finset.univ.filter (fun v => @decide (dodecahedralGraph.Adj u v) (dodecDec _ _) = true) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
  exact (congrArg Finset.card he).trans h

private theorem complement_equal (i : Fin 12) (W : Dodec → ℤ)
    (hedges : ∀ u v, (∀ j, u ≠ pentagon i j) → (∀ j, v ≠ pentagon i j) →
      dodecahedralGraph.Adj u v → W u = W v) :
    ∀ u v, (∀ j, u ≠ pentagon i j) → (∀ j, v ≠ pentagon i j) → W u = W v := by
  have hreach : ∀ k : ℕ, ∀ hk : k < 15,
      W (complementVertex i ⟨k,hk⟩) = W (complementVertex i 0) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      let j : Fin 15 := ⟨k,hk⟩
      change W (complementVertex i j) = _
      by_cases h0 : j = 0
      · rw [h0]
      · obtain ⟨hlt, hadj⟩ := complement_parent i j h0
        exact (hedges _ _ (complement_disjoint i _) (complement_disjoint i _) hadj).trans
          (ih (parentIndex i j).val hlt (parentIndex i j).isLt)
  intro u v hu hv
  obtain ⟨a, rfl⟩ := complement_coverage i u hu
  obtain ⟨b, rfl⟩ := complement_coverage i v hv
  exact (hreach a.val a.isLt).trans (hreach b.val b.isLt).symm
open scoped Classical

noncomputable section

private abbrev Line := AffineSubspace ℝ Plane

private def IsLine (L : Line) : Prop :=
  ∃ a b : Plane, a ≠ b ∧ L = affineSpan ℝ ({a, b} : Set Plane)

private theorem line_pair_eq {a b : Plane} {L : Line}
    (hL : IsLine L) (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    affineSpan ℝ ({a, b} : Set Plane) = L := by
  apply (AffineSubspace.eq_iff_direction_eq_of_mem (left_mem_affineSpan_pair ℝ a b) ha).mpr
  apply Submodule.eq_of_le_of_finrank_eq
  · exact AffineSubspace.direction_le (affineSpan_pair_le_of_mem_of_mem ha hb)
  · have dimension {x y : Plane} (hxy : x ≠ y) :
        Module.finrank ℝ (affineSpan ℝ ({x, y} : Set Plane)).direction = 1 := by
      rw [direction_affineSpan, vectorSpan_pair]
      exact finrank_span_singleton (vsub_ne_zero.mpr hxy)
    obtain ⟨x, y, hxy, rfl⟩ := hL
    exact (dimension hab).trans (dimension hxy).symm

private theorem two_points_one_line {a b : Plane} {L M : Line}
    (hL : IsLine L) (hM : IsLine M) (haL : a ∈ L) (hbL : b ∈ L)
    (haM : a ∈ M) (hbM : b ∈ M) (hne : a ≠ b) : L = M :=
  (line_pair_eq hL haL hbL hne).symm.trans (line_pair_eq hM haM hbM hne)

private theorem lineMap_between (a b : Plane) {s t u : ℝ}
    (hs : s < t) (hu : t < u) :
    AffineMap.lineMap a b t ∈
      openSegment ℝ (AffineMap.lineMap a b s) (AffineMap.lineMap a b u) := by
  let w := (t - s) / (u - s)
  have hpos : 0 < u - s := sub_pos.mpr (hs.trans hu)
  have hw : 0 < w := div_pos (sub_pos.mpr hs) hpos
  have hw' : w < 1 := (div_lt_iff₀ hpos).mpr (by linarith)
  refine ⟨1 - w, w, by linarith, hw, by ring, ?_⟩
  simp only [AffineMap.lineMap_apply_module, smul_add, smul_smul, add_add_add_comm,
    ← add_smul]
  have hleft : (1-w)*(1-s)+w*(1-u) = 1-t := by
    dsimp [w]
    field_simp [hpos.ne']
    ring
  have hright : (1-w)*s+w*u = t := by
    dsimp [w]
    field_simp [hpos.ne']
    ring
  rw [hleft, hright]

private theorem exists_param (a b : Plane) (x : affineSpan ℝ ({a, b} : Set Plane)) :
    ∃ t : ℝ, AffineMap.lineMap a b t = x.1 :=
  mem_affineSpan_pair_iff_exists_lineMap_eq.mp x.2

private def param (a b : Plane) (x : affineSpan ℝ ({a, b} : Set Plane)) : ℝ :=
  (exists_param a b x).choose

private theorem param_eq (a b : Plane) (x : affineSpan ℝ ({a, b} : Set Plane)) :
    AffineMap.lineMap a b (param a b x) = x.1 :=
  (exists_param a b x).choose_spec

private theorem param_injective (a b : Plane) : Function.Injective (param a b) := by
  intro x y h
  exact Subtype.ext ((param_eq a b x).symm.trans ((congrArg _ h).trans (param_eq a b y)))

private theorem between_param {a b : Plane} {x y z : affineSpan ℝ ({a, b} : Set Plane)}
    (h₁ : param a b x < param a b y) (h₂ : param a b y < param a b z) :
    y.1 ∈ openSegment ℝ x.1 z.1 := by
  simpa only [param_eq] using lineMap_between a b h₁ h₂

private theorem collinear_trichotomy {a b x y z : Plane}
    (hx : x ∈ affineSpan ℝ ({a, b} : Set Plane))
    (hy : y ∈ affineSpan ℝ ({a, b} : Set Plane))
    (hz : z ∈ affineSpan ℝ ({a, b} : Set Plane))
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    x ∈ openSegment ℝ y z ∨ y ∈ openSegment ℝ x z ∨ z ∈ openSegment ℝ x y := by
  let x' : affineSpan ℝ ({a, b} : Set Plane) := ⟨x, hx⟩
  let y' : affineSpan ℝ ({a, b} : Set Plane) := ⟨y, hy⟩
  let z' : affineSpan ℝ ({a, b} : Set Plane) := ⟨z, hz⟩
  have hxy' := (param_injective a b).ne (show x' ≠ y' from fun h => hxy (congrArg Subtype.val h))
  have hxz' := (param_injective a b).ne (show x' ≠ z' from fun h => hxz (congrArg Subtype.val h))
  have hyz' := (param_injective a b).ne (show y' ≠ z' from fun h => hyz (congrArg Subtype.val h))
  rcases lt_or_gt_of_ne hxy' with hab' | hab'
  · rcases lt_or_gt_of_ne hyz' with hbc | hbc
    · exact Or.inr (Or.inl (between_param hab' hbc))
    · rcases lt_or_gt_of_ne hxz' with hac | hac
      · exact Or.inr (Or.inr (between_param hac hbc))
      · exact Or.inl (by rw [openSegment_symm]; exact between_param hac hab')
  · rcases lt_or_gt_of_ne hxz' with hac | hac
    · exact Or.inl (between_param hab' hac)
    · rcases lt_or_gt_of_ne hyz' with hbc | hbc
      · exact Or.inr (Or.inr (by rw [openSegment_symm]; exact between_param hbc hac))
      · exact Or.inr (Or.inl (by rw [openSegment_symm]; exact between_param hbc hab'))

private theorem same_line_neighbors {V : Type} {G : SimpleGraph V} {p : V → Plane}
    (h : IsPlaneDrawing G p) {L : Line} (hL : IsLine L) {u v w : V}
    (hv : G.Adj u v) (hw : G.Adj u w) (hvw : v ≠ w)
    (huL : p u ∈ L) (hvL : p v ∈ L) (hwL : p w ∈ L) :
    p u ∈ openSegment ℝ (p v) (p w) := by
  obtain ⟨a, b, _, rfl⟩ := hL
  rcases collinear_trichotomy huL hvL hwL (h.1.ne hv.ne) (h.1.ne hw.ne) (h.1.ne hvw) with
    hp | hp | hp
  · exact hp
  · exact (h.2.1 u w hw v hp).elim
  · exact (h.2.1 u v hv w hp).elim

private theorem no_three_middle {w x y z : Plane}
    (h₁ : w ∈ openSegment ℝ x y) (h₂ : w ∈ openSegment ℝ x z)
    (h₃ : w ∈ openSegment ℝ y z) (hxy : x ≠ y) : False := by
  obtain ⟨a, b, ha, hb, hab, hw⟩ := h₁
  obtain ⟨c, d, hc, hd, hcd, hw'⟩ := h₂
  obtain ⟨e, f, he, hf, hef, hw''⟩ := h₃
  have hi : ∃ i : Fin 2, x i ≠ y i := by
    by_contra! h
    exact hxy (by ext i; exact h i)
  obtain ⟨i, hi⟩ := hi
  have h₁ := congrArg (fun p : Plane => p i) hw
  have h₂ := congrArg (fun p : Plane => p i) hw'
  have h₃ := congrArg (fun p : Plane => p i) hw''
  change a * x i + b * y i = w i at h₁
  change c * x i + d * z i = w i at h₂
  change e * y i + f * z i = w i at h₃
  have h₁' : w i - x i = b * (y i - x i) := by rw [← h₁, show a = 1 - b by linarith]; ring
  have h₂' : w i - x i = d * (z i - x i) := by rw [← h₂, show c = 1 - d by linarith]; ring
  have h₃' : 0 = e * (y i - w i) + f * (z i - w i) := by
    calc
      0 = e * y i + f * z i - (e + f) * w i := by rw [h₃, hef, one_mul, sub_self]
      _ = _ := by ring
  have hy : y i - w i = a * (y i - x i) := by rw [← h₁, show b = 1 - a by linarith]; ring
  have hz : z i - w i = c * (z i - x i) := by rw [← h₂, show d = 1 - c by linarith]; ring
  rcases lt_or_gt_of_ne hi with hp | hp
  · have hz' : 0 < z i - x i := pos_of_mul_pos_right (h₂' ▸ (h₁' ▸ mul_pos hb (sub_pos.mpr hp))) hd.le
    have hY : 0 < y i - w i := hy ▸ mul_pos ha (sub_pos.mpr hp)
    have hZ : 0 < z i - w i := hz ▸ mul_pos hc hz'
    linarith [mul_pos he hY, mul_pos hf hZ]
  · have hz' : z i - x i < 0 := neg_of_mul_neg_right (h₂' ▸ (h₁' ▸ mul_neg_of_pos_of_neg hb (sub_neg.mpr hp))) hd.le
    have hY : y i - w i < 0 := hy ▸ mul_neg_of_pos_of_neg ha (sub_neg.mpr hp)
    have hZ : z i - w i < 0 := hz ▸ mul_neg_of_pos_of_neg hc hz'
    linarith [mul_neg_of_pos_of_neg he hY, mul_neg_of_pos_of_neg hf hZ]

private def through (L : Finset Line) (p : Plane) : Finset Line := L.filter (p ∈ ·)

private theorem mem_through {L : Finset Line} {p : Plane} {l : Line} :
    l ∈ through L p ↔ l ∈ L ∧ p ∈ l := Finset.mem_filter

private def corners {V : Type} [Fintype V] (p : V → Plane) : Finset V :=
  Finset.univ.filter (fun u => p u ∈ (convexHull ℝ (Set.range p)).extremePoints ℝ)

private theorem corner_not_between {V : Type} [Fintype V] {p : V → Plane} {u v w : V}
    (hu : u ∈ corners p) (hi : Function.Injective p) (huv : u ≠ v) :
    p u ∉ openSegment ℝ (p v) (p w) := by
  intro h
  have h' := (Finset.mem_filter.mp hu).2
  exact hi.ne huv (h'.2 (subset_convexHull ℝ _ (Set.mem_range_self v))
    (subset_convexHull ℝ _ (Set.mem_range_self w)) h).symm

private theorem cover_local_card {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {p : V → Plane} (h : IsPlaneDrawing G p) {L : Finset Line}
    (hL : ∀ l ∈ L, IsLine l)
    (hcover : ∀ u v, G.Adj u v → ∃ l ∈ L, p u ∈ l ∧ p v ∈ l) (u : V) :
    let neighbors := Finset.univ.filter (G.Adj u)
    neighbors.card ≤ 2 * (through L (p u)).card ∧
      (u ∈ corners p → neighbors.card ≤ (through L (p u)).card) := by
  let N := Finset.univ.filter (G.Adj u)
  let f (v : V) : Line := if hv : G.Adj u v then (hcover u v hv).choose else ⊥
  have hf : ∀ v ∈ N, f v ∈ through L (p u) ∧ p v ∈ f v := by
    intro v hv
    have hh := (Finset.mem_filter.mp hv).2
    dsimp [f]
    rw [dif_pos hh, mem_through]
    have hl := (hcover u v hh).choose_spec
    exact ⟨⟨hl.1, hl.2.1⟩, hl.2.2⟩
  constructor
  · refine Finset.card_le_mul_card_image_of_maps_to (fun v hv => (hf v hv).1) 2 ?_
    intro l hl
    by_contra! hbad
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp hbad
    have hn (v : V) (hv : v ∈ N.filter (fun w => f w = l)) :
        G.Adj u v ∧ p v ∈ l := by
      obtain ⟨hm, he⟩ := Finset.mem_filter.mp hv
      exact ⟨(Finset.mem_filter.mp hm).2, he ▸ (hf v hm).2⟩
    have hmem := mem_through.mp (hf a (Finset.mem_filter.mp ha).1).1
    rw [(Finset.mem_filter.mp ha).2] at hmem
    exact no_three_middle
      (same_line_neighbors h (hL l hmem.1) (hn a ha).1 (hn b hb).1 hab hmem.2 (hn a ha).2 (hn b hb).2)
      (same_line_neighbors h (hL l hmem.1) (hn a ha).1 (hn c hc).1 hac hmem.2 (hn a ha).2 (hn c hc).2)
      (same_line_neighbors h (hL l hmem.1) (hn b hb).1 (hn c hc).1 hbc hmem.2 (hn b hb).2 (hn c hc).2)
      (h.1.ne hab)
  · intro hu
    refine Finset.card_le_card_of_injOn f (fun v hv => (hf v hv).1) ?_
    intro v hv w hw he
    by_contra! hne
    have hh := mem_through.mp (hf v hv).1
    exact corner_not_between hu h.1 (G.ne_of_adj (Finset.mem_filter.mp hv).2)
      (same_line_neighbors h (hL _ hh.1) (Finset.mem_filter.mp hv).2
        (Finset.mem_filter.mp hw).2 hne hh.2 (hf v hv).2 (by simpa only [he] using (hf w hw).2))

private theorem intersection_count {V : Type} [Fintype V] {p : V → Plane}
    (hp : Function.Injective p) {L : Finset Line} (hL : ∀ l ∈ L, IsLine l) :
    ∑ u : V, (through L (p u)).card.choose 2 ≤ L.card.choose 2 := by
  let A (u : V) := (through L (p u)).powersetCard 2
  have hdisj : (↑(Finset.univ : Finset V) : Set V).PairwiseDisjoint A := by
    intro u _ v _ huv
    refine Finset.disjoint_left.mpr ?_
    intro s hs hs'
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hs
    have hsub' := (Finset.mem_powersetCard.mp hs').1
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
    have h₁ := mem_through.mp (hsub ha)
    have h₂ := mem_through.mp (hsub hb)
    have h₃ := mem_through.mp (hsub' ha)
    have h₄ := mem_through.mp (hsub' hb)
    exact hab (two_points_one_line (hL a h₁.1) (hL b h₂.1) h₁.2 h₃.2 h₂.2 h₄.2 (hp.ne huv))
  calc
    _ = (Finset.univ.biUnion A).card := by rw [Finset.card_biUnion hdisj]; simp [A]
    _ ≤ (L.powersetCard 2).card := by
      apply Finset.card_le_card
      intro s hs
      obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp hs
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hu
      exact Finset.mem_powersetCard.mpr ⟨fun l hl => (mem_through.mp (hsub hl)).1, hcard⟩
    _ = _ := Finset.card_powersetCard _ _

private theorem hull_corners {V : Type} [Fintype V] (p : V → Plane) :
    convexHull ℝ (Set.range p) = convexHull ℝ (p '' (↑(corners p) : Set V)) := by
  have he : (convexHull ℝ (Set.range p)).extremePoints ℝ = p '' (↑(corners p) : Set V) := by
    ext x
    constructor
    · intro hx
      obtain ⟨v, rfl⟩ := extremePoints_convexHull_subset hx
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact (Finset.mem_filter.mp hv).2
  have hf := (Set.finite_range p).subset (extremePoints_convexHull_subset (𝕜 := ℝ))
  have hh := closure_convexHull_extremePoints ((Set.finite_range p).isCompact_convexHull ℝ)
    (convex_convexHull ℝ (Set.range p))
  rw [(hf.isClosed_convexHull ℝ).closure_eq, he] at hh
  exact hh.symm

private theorem bounds_to_least {V : Type} {G : SimpleGraph V} {a b : ℕ}
    (lo : ∀ k : ℕ, HasLineCover G k → a ≤ k) (hi : HasLineCover G b) :
    ∃ k ∈ Set.Icc a b, IsLeast {n | HasLineCover G n} k := by
  have hex : ∃ k, HasLineCover G k := ⟨b, hi⟩
  exact ⟨Nat.find hex, ⟨lo _ (Nat.find_spec hex), Nat.find_min' hex hi⟩,
    ⟨Nat.find_spec hex, fun _ h => Nat.find_min' hex h⟩⟩


private theorem through_inter_card {L : Finset Line} (hL : ∀ l ∈ L, IsLine l)
    {a b : Plane} (hab : a ≠ b) :
    ((through L a) ∩ (through L b)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro l hl m hm
  obtain ⟨hla, hlb⟩ := Finset.mem_inter.mp hl
  obtain ⟨hma, hmb⟩ := Finset.mem_inter.mp hm
  exact two_points_one_line (hL l (mem_through.mp hla).1) (hL m (mem_through.mp hma).1)
    (mem_through.mp hla).2 (mem_through.mp hlb).2
    (mem_through.mp hma).2 (mem_through.mp hmb).2 hab

private theorem union_inter_bound {α : Type} (A B C : Finset α) :
    ((A ∪ B) ∩ C).card ≤ (A ∩ C).card + (B ∩ C).card := by
  classical
  have h : (A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter]
    tauto
  rw [h]
  exact Finset.card_union_le _ _

private theorem four_corners_impossible {V : Type} [Fintype V]
    {p : V → Plane} (hp : Function.Injective p) {L : Finset Line}
    (hL : ∀ l ∈ L, IsLine l) (hl : L.card ≤ 12)
    (hcorner : ∀ u ∈ corners p, 5 ≤ (through L (p u)).card) :
    (corners p).card ≤ 3 := by
  by_contra! h
  obtain ⟨T, hT, hcT⟩ := Finset.exists_subset_card_eq (s := corners p) (n := 4) (by omega)
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp (by omega : 2 < T.card)
  obtain ⟨d, hd, hd'⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := ({a,b,c} : Finset V))
    (by rw [hcT]; simp [hab, hac, hbc])
  have had : a ≠ d := by intro he; subst d; simp at hd'
  have hbd : b ≠ d := by intro he; subst d; simp at hd'
  have hcd : c ≠ d := by intro he; subst d; simp at hd'
  let A := through L (p a)
  let B := through L (p b)
  let C := through L (p c)
  let D := through L (p d)
  have ha' : 5 ≤ A.card := hcorner a (hT ha)
  have hb' : 5 ≤ B.card := hcorner b (hT hb)
  have hc' : 5 ≤ C.card := hcorner c (hT hc)
  have hd'' : 5 ≤ D.card := hcorner d (hT hd)
  have iab : (A ∩ B).card ≤ 1 := through_inter_card hL (hp.ne hab)
  have iac : (A ∩ C).card ≤ 1 := through_inter_card hL (hp.ne hac)
  have ibc : (B ∩ C).card ≤ 1 := through_inter_card hL (hp.ne hbc)
  have iad : (A ∩ D).card ≤ 1 := through_inter_card hL (hp.ne had)
  have ibd : (B ∩ D).card ≤ 1 := through_inter_card hL (hp.ne hbd)
  have icd : (C ∩ D).card ≤ 1 := through_inter_card hL (hp.ne hcd)
  have h1 := Finset.card_union_add_card_inter A B
  have h2 := Finset.card_union_add_card_inter (A ∪ B) C
  have h3 := Finset.card_union_add_card_inter (A ∪ B ∪ C) D
  have h4 := union_inter_bound A B C
  have h5 := union_inter_bound A B D
  have h6 := union_inter_bound (A ∪ B) C D
  have h7 : (A ∪ B ∪ C ∪ D).card ≤ L.card := by
    apply Finset.card_le_card
    simp only [Finset.union_subset_iff]
    exact ⟨⟨⟨Finset.filter_subset _ _, Finset.filter_subset _ _⟩,
      Finset.filter_subset _ _⟩, Finset.filter_subset _ _⟩
  omega

private theorem no_containing_line {V : Type} [Fintype V] {p : V → Plane}
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : IsPlaneDrawing G p)
    (hdeg : ∃ u : V, 3 ≤ (Finset.univ.filter (G.Adj u)).card)
    {L : Line} (hL : IsLine L) (hcontains : ∀ u, p u ∈ L) : False := by
  obtain ⟨u, hu⟩ := hdeg
  have hcover : ∀ u v, G.Adj u v → ∃ l ∈ ({L} : Finset Line), p u ∈ l ∧ p v ∈ l :=
    fun u v _ => ⟨L, Finset.mem_singleton_self _, hcontains u, hcontains v⟩
  have hbound := (cover_local_card h (fun l hl => (Finset.mem_singleton.mp hl).symm ▸ hL) hcover u).1
  have hsub : (through {L} (p u)).card ≤ 1 :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
  omega

private theorem corners_ge_three {V : Type} [Fintype V] {p : V → Plane}
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : IsPlaneDrawing G p)
    (hdeg : ∃ u : V, 3 ≤ (Finset.univ.filter (G.Adj u)).card) :
    3 ≤ (corners p).card := by
  have haux (a b : V) (hab : a ≠ b) (hs : corners p ⊆ {a, b}) : False := by
    apply no_containing_line h hdeg ⟨p a, p b, h.1.ne hab, rfl⟩
    intro u
    have hu : p u ∈ convexHull ℝ (Set.range p) := subset_convexHull ℝ _ (Set.mem_range_self u)
    rw [hull_corners p] at hu
    have hsub : (p '' (↑(corners p) : Set V)) ⊆
        (affineSpan ℝ ({p a, p b} : Set Plane) : Set Plane) := by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := hx
      rcases (show v = a ∨ v = b by simpa using hs hv) with rfl | rfl
      · exact left_mem_affineSpan_pair ℝ _ _
      · exact right_mem_affineSpan_pair ℝ _ _
    exact (convexHull_min hsub (AffineSubspace.convex _)) hu
  obtain ⟨u, hu⟩ := hdeg
  have ht := Finset.two_lt_card_iff.mp (by omega : 2 < (Finset.univ.filter (G.Adj u)).card)
  obtain ⟨v, w, _, hv, hw, _, hvw, _, _⟩ := ht
  by_contra! hbad
  have hcases : (corners p).card = 0 ∨ (corners p).card = 1 ∨ (corners p).card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · exact haux v w hvw (by rw [Finset.card_eq_zero.mp h0]; simp)
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
    by_cases hcase : a = v
    · subst a
      exact haux v w hvw (by rw [ha]; simp)
    · exact haux a v hcase (by rw [ha]; simp)
  · obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.mp h2
    exact haux a b hab (by rw [hs])

private theorem hull_triangle_weights {a b c z : Plane}
    (hz : z ∈ convexHull ℝ ({a,b,c} : Set Plane)) :
    ∃ r s t : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ 0 ≤ t ∧ r+s+t=1 ∧ r • a + s • b + t • c = z := by
  let T : Set Plane := {z | ∃ r s t : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ 0 ≤ t ∧
    r+s+t=1 ∧ r • a + s • b + t • c = z}
  have hconv : Convex ℝ T := by
    rintro x ⟨r,s,t,hr,hs,ht,hsum,rfl⟩ y ⟨r',s',t',hr',hs',ht',hsum',rfl⟩ α β hα hβ hαβ
    refine ⟨α*r+β*r', α*s+β*s', α*t+β*t', by positivity, by positivity, by positivity, ?_, ?_⟩
    · nlinarith [congrArg (α * ·) hsum, congrArg (β * ·) hsum']
    · module
  have hsub : ({a,b,c} : Set Plane) ⊆ T := by
    intro x hx
    rcases (show x=a ∨ x=b ∨ x=c by simpa using hx) with rfl | rfl | rfl
    · exact ⟨1,0,0,by norm_num,by norm_num,by norm_num,by norm_num,by simp⟩
    · exact ⟨0,1,0,by norm_num,by norm_num,by norm_num,by norm_num,by simp⟩
    · exact ⟨0,0,1,by norm_num,by norm_num,by norm_num,by norm_num,by simp⟩
  exact convexHull_min hsub hconv hz

private theorem corner_union_three {V : Type} {p : V → Plane} {L : Finset Line}
    (hL : ∀ l ∈ L, IsLine l)
    {a b c : V} (hab : p a ≠ p b) (hac : p a ≠ p c) (hbc : p b ≠ p c)
    (hcard : L.card ≤ 12)
    (ha : 5 ≤ (through L (p a)).card) (hb : 5 ≤ (through L (p b)).card)
    (hc : 5 ≤ (through L (p c)).card) :
    let A := through L (p a)
    let B := through L (p b)
    let C := through L (p c)
    (A ∪ B ∪ C = L) ∧ A.card = 5 ∧ ((A ∩ B).Nonempty) := by
  let A := through L (p a)
  let B := through L (p b)
  let C := through L (p c)
  have habc : ((A ∪ B) ∩ C).card ≤ 2 := by
    have h1 : (A ∩ C).card ≤ 1 := through_inter_card hL hac
    have h2 : (B ∩ C).card ≤ 1 := through_inter_card hL hbc
    have := union_inter_bound A B C
    omega
  have hin : (A ∩ B).card ≤ 1 := through_inter_card hL hab
  have hn := Finset.card_union_add_card_inter A B
  have hn' := Finset.card_union_add_card_inter (A ∪ B) C
  have hsub : A ∪ B ∪ C ⊆ L := by
    simp only [Finset.union_subset_iff]
    exact ⟨⟨Finset.filter_subset _ _, Finset.filter_subset _ _⟩, Finset.filter_subset _ _⟩
  have hle := Finset.card_le_card hsub
  change 5 ≤ A.card at ha
  change 5 ≤ B.card at hb
  change 5 ≤ C.card at hc
  change (A ∪ B ∪ C = L) ∧ A.card = 5 ∧ (A ∩ B).Nonempty
  exact ⟨Finset.eq_of_subset_of_card_le hsub (by omega), by omega,
    Finset.card_pos.mp (by omega)⟩

private theorem complete_pairs {V X Y : Type} {S : Finset V} {A : Finset X} {B : Finset Y}
    (f : V → X) (g : V → Y)
    (hA : ∀ v ∈ S, f v ∈ A) (hB : ∀ v ∈ S, g v ∈ B)
    (hinj : Set.InjOn (fun v => (f v, g v)) ↑S)
    (hcard : A.card * B.card = S.card) :
    ∀ x ∈ A, ∀ y ∈ B, ∃ v ∈ S, f v = x ∧ g v = y := by
  classical
  let F := S.image (fun v => (f v, g v))
  have hsub : F ⊆ A ×ˢ B := by
    intro p hp
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨hA v hv, hB v hv⟩
  have hcards : F.card = (A ×ˢ B).card := by
    rw [Finset.card_product, hcard, Finset.card_image_of_injOn hinj]
  have heq := Finset.eq_of_subset_of_card_le hsub hcards.ge
  intro x hx y hy
  have hxy : (x,y) ∈ A ×ˢ B := Finset.mem_product.mpr ⟨hx, hy⟩
  rw [← heq] at hxy
  obtain ⟨v, hv, he⟩ := Finset.mem_image.mp hxy
  exact ⟨v, hv, congrArg Prod.fst he, congrArg Prod.snd he⟩

private theorem ico_degree (u : Ico) :
    ((Finset.univ : Finset Ico).filter (icosahedralGraph.Adj u)).card = 5 := by
  have h : ((Finset.univ : Finset Ico).filter
      (fun v => @decide (icosahedralGraph.Adj u v) (icoDec _ _) = true)).card = 5 := by
    rcases u with b | ⟨b,j⟩
    · cases b <;> decide
    · cases b <;> fin_cases j <;> decide
  have he : (Finset.univ : Finset Ico).filter (icosahedralGraph.Adj u) =
      Finset.univ.filter (fun v => @decide (icosahedralGraph.Adj u v) (icoDec _ _) = true) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
  exact (congrArg Finset.card he).trans h

private theorem det_zero_of_span {a b c : Plane}
    (hc : c ∈ affineSpan ℝ ({a,b} : Set Plane)) : determinant a b c = 0 := by
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hc
  rw [← ht]
  simp only [AffineMap.lineMap_apply_module]
  unfold determinant
  change (b 0-a 0)*((1-t)*a 1+t*b 1-a 1)-(b 1-a 1)*((1-t)*a 0+t*b 0-a 0)=0
  ring

private theorem det_cycles (a b c : Plane) : determinant a b c = determinant b c a := by
  unfold determinant
  ring

private theorem bary_det {a b c z w : Plane} {r s t u v q : ℝ}
    (h1 : r+s+t=1) (h2 : u+v+q=1)
    (hz : r • a+s • b+t • c=z) (hw : u • a+v • b+q • c=w) :
    determinant a z w = (s*q-t*v)*determinant a b c := by
  have hcoord {x : Plane} {e f g : ℝ} (hs : e+f+g=1) (hx : e • a+f • b+g • c=x) (i : Fin 2) :
      x i-a i=f*(b i-a i)+g*(c i-a i) := by
    have hh := congrArg (fun p : Plane => p i) hx
    change e*a i+f*b i+g*c i=x i at hh
    nlinarith [congrArg (a i * ·) hs]
  unfold determinant
  rw [hcoord h1 hz 0, hcoord h1 hz 1, hcoord h2 hw 0, hcoord h2 hw 1]
  ring

private theorem pencil_ratio {a b c z w : Plane} {l m : Line} {r s t u v q : ℝ}
    (hd : determinant a b c ≠ 0) (haz : a ≠ z) (haw : a ≠ w)
    (hl : IsLine l) (hm : IsLine m) (hal : a ∈ l) (ham : a ∈ m) (hzl : z ∈ l) (hwm : w ∈ m)
    (h1 : r+s+t=1) (h2 : u+v+q=1) (ht : t ≠ 0) (hq : q ≠ 0)
    (hz : r • a+s • b+t • c=z) (hw : u • a+v • b+q • c=w) :
    l=m ↔ s/t=v/q := by
  rw [div_eq_div_iff ht hq]
  have hh := bary_det h1 h2 hz hw
  constructor
  · intro he
    have hw' : w ∈ affineSpan ℝ ({a,z} : Set Plane) :=
      (line_pair_eq hl hal hzl haz).symm ▸ (he.symm ▸ hwm)
    rw [det_zero_of_span hw'] at hh
    have := (mul_eq_zero.mp hh.symm).resolve_right hd
    linarith
  · intro he
    have hzero : determinant a z w=0 := by rw [hh, show s*q-t*v=0 by linarith, zero_mul]
    have hw' : w ∈ l := line_pair_eq hl hal hzl haz ▸ mem_span_of_det haz hzero
    exact two_points_one_line hl hm hal hw' ham hwm haw

private theorem weights_on_line {a b z : Plane} {r s : ℝ}
    (h : r+s=1) (hz : r • a+s • b=z) :
    z ∈ affineSpan ℝ ({a,b} : Set Plane) := by
  rw [← hz, show r=1-s by linarith, ← AffineMap.lineMap_apply_module]
  exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

private theorem cover_side_excludes {V : Type} {p : V → Plane} {L : Finset Line} {a b c v : V}
    (hp : Function.Injective p) (hL : ∀ l ∈ L, IsLine l)
    (hab : a≠b) (hva : v≠a) (hvb : v≠b) (hvc : v≠c)
    (hU : through L (p a) ∪ through L (p b) ∪ through L (p c) = L)
    (hV : 3 ≤ (through L (p v)).card) :
    p v ∉ affineSpan ℝ ({p a,p b} : Set Plane) := by
  intro hv
  let l := affineSpan ℝ ({p a,p b} : Set Plane)
  have hl : IsLine l := ⟨p a,p b,hp.ne hab,rfl⟩
  have hsub : through L (p v) ⊆ {l} ∪ (through L (p v) ∩ through L (p c)) := by
    intro m hm
    have hmL := mem_through.mp hm
    have hmu := Finset.mem_union.mp (hU.symm ▸ hmL.1)
    rcases hmu with hmu | hmc
    · rcases Finset.mem_union.mp hmu with hma | hmb
      · apply Finset.mem_union_left
        apply Finset.mem_singleton.mpr
        exact two_points_one_line (hL _ hmL.1) hl hmL.2 (mem_through.mp hma).2
          hv (left_mem_affineSpan_pair ℝ _ _) (hp.ne hva)
      · apply Finset.mem_union_left
        apply Finset.mem_singleton.mpr
        exact two_points_one_line (hL _ hmL.1) hl hmL.2 (mem_through.mp hmb).2
          hv (right_mem_affineSpan_pair ℝ _ _) (hp.ne hvb)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hm,hmc⟩)
  have h₁ := Finset.card_le_card hsub
  have h₂ := Finset.card_union_le ({l} : Finset Line) (through L (p v) ∩ through L (p c))
  have h₃ := through_inter_card hL (hp.ne hvc)
  simp only [Finset.card_singleton] at h₂
  omega

private def pencil (L : Finset Line) (a b c : Plane) : Finset Line :=
  (through L a).filter (fun l => b ∉ l ∧ c ∉ l)

private theorem mem_pencil {L : Finset Line} {a b c : Plane} {l : Line} :
    l ∈ pencil L a b c ↔ l ∈ L ∧ a ∈ l ∧ b ∉ l ∧ c ∉ l := by
  simp [pencil, mem_through, and_assoc]

private theorem pencil_card {L : Finset Line} {a b c : Plane}
    (hL : ∀ l ∈ L, IsLine l) (hab : a≠b) (hac : a≠c)
    (hA : (through L a).card=5)
    (hB : (through L a ∩ through L b).Nonempty)
    (hC : (through L a ∩ through L c).Nonempty)
    (hd : c ∉ affineSpan ℝ ({a,b} : Set Plane)) :
    (pencil L a b c).card=3 := by
  obtain ⟨lb,hlb⟩ := hB
  obtain ⟨lc,hlc⟩ := hC
  obtain ⟨hba,hbb⟩ := Finset.mem_inter.mp hlb
  obtain ⟨hca,hcc⟩ := Finset.mem_inter.mp hlc
  have hab' := mem_through.mp hba
  have hac' := mem_through.mp hca
  have hbb' := (mem_through.mp hbb).2
  have hcc' := (mem_through.mp hcc).2
  have hne : lb≠lc := by
    intro h
    exact hd (line_pair_eq (hL _ hab'.1) hab'.2 hbb' hab ▸ h.symm ▸ hcc')
  have heq : pencil L a b c = ((through L a).erase lb).erase lc := by
    ext l
    simp only [pencil, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨ha,hb,hc⟩
      exact ⟨fun h => hc (h.symm ▸ hcc'),fun h => hb (h.symm ▸ hbb'),ha⟩
    · rintro ⟨hnc,hnb,ha⟩
      have ha' := mem_through.mp ha
      refine ⟨ha,fun h => hnb ?_,fun h => hnc ?_⟩
      · exact two_points_one_line (hL _ ha'.1) (hL _ hab'.1) ha'.2 h hab'.2 hbb' hab
      · exact two_points_one_line (hL _ ha'.1) (hL _ hac'.1) ha'.2 h hac'.2 hcc' hac
  rw [heq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm,hca⟩),
    Finset.card_erase_of_mem hba, hA]

private theorem pencil_covers {L : Finset Line} {a b c z : Plane}
    (hL : ∀ l ∈ L, IsLine l) (hab : a≠b) (hac : a≠c) (hzb : z≠b) (hzc : z≠c)
    (hza : z ∉ affineSpan ℝ ({a,b} : Set Plane))
    (hzc' : z ∉ affineSpan ℝ ({a,c} : Set Plane))
    (hU : through L a ∪ through L b ∪ through L c = L)
    (hV : 3 ≤ (through L z).card) :
    ∃ l ∈ pencil L a b c, z ∈ l := by
  by_contra! hbad
  have hsub : through L z ⊆ (through L z ∩ through L b) ∪ (through L z ∩ through L c) := by
    intro l hl
    have hl' := mem_through.mp hl
    rcases Finset.mem_union.mp (hU.symm ▸ hl'.1) with h | h
    · rcases Finset.mem_union.mp h with ha | hb
      · have hh := (mem_through.mp ha).2
        have hb : b ∉ l := fun hb => hza (line_pair_eq (hL _ hl'.1) hh hb hab ▸ hl'.2)
        have hc : c ∉ l := fun hc => hzc' (line_pair_eq (hL _ hl'.1) hh hc hac ▸ hl'.2)
        exact (hbad l (mem_pencil.mpr ⟨hl'.1,hh,hb,hc⟩) hl'.2).elim
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hl,hb⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hl,h⟩)
  have h₁ := Finset.card_le_card hsub
  have h₂ := Finset.card_union_le (through L z ∩ through L b) (through L z ∩ through L c)
  have h₃ := through_inter_card hL hzb
  have h₄ := through_inter_card hL hzc
  omega

theorem icoLower (k : ℕ) (hk : HasLineCover icosahedralGraph k) : 13 ≤ k := by
  obtain ⟨p,L,draw,hcard,hL,hcover⟩ := hk
  by_contra! hbad
  have h₁ : L.card≤12 := by omega
  have hn : ∀ u : Ico, 3 ≤ (through L (p u)).card := by
    intro u
    have h := (cover_local_card draw hL hcover u).1
    rw [ico_degree] at h
    omega
  have hc : ∀ u ∈ corners p, 5 ≤ (through L (p u)).card := by
    intro u hu
    simpa [ico_degree] using (cover_local_card draw hL hcover u).2 hu
  have hv : ∃ u : Ico, 3 ≤ (Finset.univ.filter (icosahedralGraph.Adj u)).card := by
    refine ⟨Sum.inl false,?_⟩
    simp [ico_degree]
  obtain ⟨a,b,c,hab,hac,hbc,hcorners⟩ := Finset.card_eq_three.mp
    (le_antisymm (four_corners_impossible draw.1 hL h₁ hc) (corners_ge_three draw hv))
  have H : convexHull ℝ (Set.range p) = convexHull ℝ ({p a,p b,p c} : Set Plane) := by
    rw [hull_corners p, hcorners]
    congr 1
    push_cast
    simp [Set.image_insert_eq]
  have hd : p c ∉ affineSpan ℝ ({p a,p b} : Set Plane) := by
    intro h
    refine no_containing_line draw hv ⟨p a,p b,draw.1.ne hab,rfl⟩ fun v => ?_
    have hm : p v ∈ convexHull ℝ (Set.range p) := subset_convexHull ℝ _ (Set.mem_range_self v)
    rw [H] at hm
    exact convexHull_min (by
      intro z hz
      rcases (show z=p a ∨ z=p b ∨ z=p c by simpa using hz) with rfl | rfl | rfl
      · exact left_mem_affineSpan_pair ℝ _ _
      · exact right_mem_affineSpan_pair ℝ _ _
      · exact h) (AffineSubspace.convex _) hm
  have hdet : determinant (p a) (p b) (p c) ≠ 0 := fun h => hd (mem_span_of_det (draw.1.ne hab) h)
  have hdet' : determinant (p b) (p c) (p a) ≠ 0 := (det_cycles _ _ _) ▸ hdet
  have hdet'' : determinant (p c) (p a) (p b) ≠ 0 := (det_cycles _ _ _) ▸ hdet'
  have hcornerCards (u v w : Ico) (hu : u ∈ corners p) (hv : v ∈ corners p) (hw : w ∈ corners p)
      (huv : u≠v) (huw : u≠w) (hvw : v≠w) :=
    corner_union_three hL (draw.1.ne huv) (draw.1.ne huw) (draw.1.ne hvw) h₁ (hc u hu) (hc v hv) (hc w hw)
  have ha' : a ∈ corners p := by simp [hcorners]
  have hb' : b ∈ corners p := by simp [hcorners]
  have hc' : c ∈ corners p := by simp [hcorners]
  obtain ⟨hU,ha5,habMem⟩ := hcornerCards a b c ha' hb' hc' hab hac hbc
  obtain ⟨hU',hb5,hbcMem⟩ := hcornerCards b c a hb' hc' ha' hbc hab.symm hac.symm
  obtain ⟨hU'',hc5,hcaMem⟩ := hcornerCards c a b hc' ha' hb' hac.symm hbc.symm hab
  have hacMem : (through L (p a) ∩ through L (p c)).Nonempty := by simpa [Finset.inter_comm] using hcaMem
  have hbaMem : (through L (p b) ∩ through L (p a)).Nonempty := by simpa [Finset.inter_comm] using habMem
  have hcbMem : (through L (p c) ∩ through L (p b)).Nonempty := by simpa [Finset.inter_comm] using hbcMem
  let A := pencil L (p a) (p b) (p c)
  let B := pencil L (p b) (p c) (p a)
  let C := pencil L (p c) (p a) (p b)
  have hA3 : A.card=3 := pencil_card hL (draw.1.ne hab) (draw.1.ne hac) ha5 habMem hacMem hd
  have hB3 : B.card=3 := pencil_card hL (draw.1.ne hbc) (draw.1.ne hab.symm) hb5 hbcMem hbaMem
    (fun h => hdet' (det_zero_of_span h))
  have hC3 : C.card=3 := pencil_card hL (draw.1.ne hac.symm) (draw.1.ne hbc.symm) hc5 hcaMem hcbMem
    (fun h => hdet'' (det_zero_of_span h))
  let S : Finset Ico := Finset.univ \ corners p
  have hS : S.card=9 := by
    dsimp [S]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    simp [Fintype.card_sum, Fintype.card_prod, hcorners, hab, hac, hbc]
  have hx (v : (↑S : Set Ico)) : v.1≠a ∧ v.1≠b ∧ v.1≠c := by
    have h := (Finset.mem_sdiff.mp v.2).2
    simpa [hcorners] using h
  have hSide (v : (↑S : Set Ico)) :
      p v.1 ∉ affineSpan ℝ ({p a,p b} : Set Plane) ∧
      p v.1 ∉ affineSpan ℝ ({p b,p c} : Set Plane) ∧
      p v.1 ∉ affineSpan ℝ ({p c,p a} : Set Plane) := by
    obtain ⟨ha,hb,hc⟩ := hx v
    exact ⟨cover_side_excludes draw.1 hL hab ha hb hc hU (hn _),
      cover_side_excludes draw.1 hL hbc hb hc ha hU' (hn _),
      cover_side_excludes draw.1 hL hac.symm hc ha hb hU'' (hn _)⟩
  have span_comm (u v : Plane) : affineSpan ℝ ({u,v} : Set Plane) = affineSpan ℝ ({v,u} : Set Plane) := by
    congr 1
    ext z; simp [or_comm]
  have hW (v : (↑S : Set Ico)) : ∃ r s t : ℝ, 0 < r ∧ 0 < s ∧ 0 < t ∧
      r+s+t=1 ∧ r • p a+s • p b+t • p c=p v.1 := by
    have hv : p v.1 ∈ convexHull ℝ (Set.range p) := subset_convexHull ℝ _ (Set.mem_range_self v.1)
    rw [H] at hv
    obtain ⟨r,s,t,hr,hs,ht,hall,hev⟩ := hull_triangle_weights hv
    have hposr : 0<r := by
      rcases eq_or_lt_of_le hr with h | h
      · have hh := h.symm
        rw [hh,zero_smul,zero_add] at hev
        exact ((hSide v).2.1 (weights_on_line (by linarith) hev)).elim
      · exact h
    have hposs : 0<s := by
      rcases eq_or_lt_of_le hs with h | h
      · have hh := h.symm
        rw [hh,zero_smul,add_zero,add_comm] at hev
        exact ((hSide v).2.2 (weights_on_line (by linarith) hev)).elim
      · exact h
    have hpost : 0<t := by
      rcases eq_or_lt_of_le ht with h | h
      · have hh := h.symm
        rw [hh,zero_smul,add_zero] at hev
        exact ((hSide v).1 (weights_on_line (by linarith) hev)).elim
      · exact h
    exact ⟨r,s,t,hposr,hposs,hpost,hall,hev⟩
  choose r s t hr hs ht hall hpoint using hW
  have hexA (v : (↑S : Set Ico)) : ∃ l ∈ A, p v.1 ∈ l := by
    obtain ⟨ha,hb,hc⟩ := hx v
    exact pencil_covers hL (draw.1.ne hab) (draw.1.ne hac) (draw.1.ne hb) (draw.1.ne hc)
      (hSide v).1 (by rw [span_comm]; exact (hSide v).2.2) hU (hn _)
  have hexB (v : (↑S : Set Ico)) : ∃ l ∈ B, p v.1 ∈ l := by
    obtain ⟨ha,hb,hc⟩ := hx v
    exact pencil_covers hL (draw.1.ne hbc) (draw.1.ne hab.symm) (draw.1.ne hc) (draw.1.ne ha)
      (hSide v).2.1 (by rw [span_comm]; exact (hSide v).1) hU' (hn _)
  have hexC (v : (↑S : Set Ico)) : ∃ l ∈ C, p v.1 ∈ l := by
    obtain ⟨ha,hb,hc⟩ := hx v
    exact pencil_covers hL (draw.1.ne hac.symm) (draw.1.ne hbc.symm) (draw.1.ne ha) (draw.1.ne hb)
      (hSide v).2.2 (by rw [span_comm]; exact (hSide v).2.1) hU'' (hn _)
  choose f hf hfm using hexA
  choose g hg hgm using hexB
  choose h hh hhm using hexC
  have zf v := mem_pencil.mp (hf v)
  have zg v := mem_pencil.mp (hg v)
  have zh v := mem_pencil.mp (hh v)
  have other : ∀ u v : (↑S : Set Ico), u≠v → p u.1 ≠ p v.1 :=
    fun u v he => draw.1.ne (fun he' => he (Subtype.ext he'))
  have hfg : Set.InjOn (fun v => (f v,g v)) (↑(Finset.univ : Finset (↑S : Set Ico)) : Set _) := by
    intro u _ v _ he
    by_contra! hn
    have hf' : f u = f v := congrArg Prod.fst he
    have hg' : g u = g v := congrArg Prod.snd he
    have heq := two_points_one_line (hL _ (zf u).1) (hL _ (zg u).1) (hfm u)
      (hf'.symm ▸ hfm v) (hgm u) (hg'.symm ▸ hgm v) (other _ _ hn)
    exact (zf u).2.2.1 (heq.symm ▸ (zg u).2.1)
  have hfh : Set.InjOn (fun v => (f v,h v)) (↑(Finset.univ : Finset (↑S : Set Ico)) : Set _) := by
    intro u _ v _ he
    by_contra! hn
    have hf' : f u = f v := congrArg Prod.fst he
    have hh' : h u = h v := congrArg Prod.snd he
    have heq := two_points_one_line (hL _ (zf u).1) (hL _ (zh u).1) (hfm u)
      (hf'.symm ▸ hfm v) (hhm u) (hh'.symm ▸ hhm v) (other _ _ hn)
    exact (zf u).2.2.2 (heq.symm ▸ (zh u).2.1)
  have hAB := complete_pairs (S := Finset.univ) f g (fun v _ => hf v) (fun v _ => hg v)
    hfg (by simp [hA3,hB3,hS])
  have hAC := complete_pairs (S := Finset.univ) f h (fun v _ => hf v) (fun v _ => hh v)
    hfh (by simp [hA3,hC3,hS])
  have EqA (u v : (↑S : Set Ico)) : f u=f v ↔ s u/t u=s v/t v :=
    pencil_ratio hdet (draw.1.ne (hx u).1.symm) (draw.1.ne (hx v).1.symm)
      (hL _ (zf u).1) (hL _ (zf v).1) (zf u).2.1 (zf v).2.1 (hfm u) (hfm v)
      (hall u) (hall v) (ht u).ne' (ht v).ne' (hpoint u) (hpoint v)
  have EqB (u v : (↑S : Set Ico)) : g u=g v → r u/t u=r v/t v := by
    intro he
    have he' := (pencil_ratio hdet' (draw.1.ne (hx u).2.1.symm) (draw.1.ne (hx v).2.1.symm)
      (hL _ (zg u).1) (hL _ (zg v).1) (zg u).2.1 (zg v).2.1 (hgm u) (hgm v)
      (show s u+t u+r u=1 by linarith [hall u]) (show s v+t v+r v=1 by linarith [hall v])
      (hr u).ne' (hr v).ne' (by simpa [add_comm,add_left_comm,add_assoc] using hpoint u)
      (by simpa [add_comm,add_left_comm,add_assoc] using hpoint v)).mp he
    apply (div_eq_div_iff (ht u).ne' (ht v).ne').mpr
    have := (div_eq_div_iff (hr u).ne' (hr v).ne').mp he'
    linarith
  have EqC (u v : (↑S : Set Ico)) : h u=h v → r u/s u=r v/s v := by
    exact (pencil_ratio hdet'' (draw.1.ne (hx u).2.2.symm) (draw.1.ne (hx v).2.2.symm)
      (hL _ (zh u).1) (hL _ (zh v).1) (zh u).2.1 (zh v).2.1 (hhm u) (hhm v)
      (show t u+r u+s u=1 by linarith [hall u]) (show t v+r v+s v=1 by linarith [hall v])
      (hs u).ne' (hs v).ne' (by simpa [add_comm,add_left_comm,add_assoc] using hpoint u)
      (by simpa [add_comm,add_left_comm,add_assoc] using hpoint v)).mp
  obtain ⟨maxv,_,hmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (↑S : Set Ico)) (fun v => r v/t v) (by
      obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      exact ⟨⟨v,hv⟩, Finset.mem_univ _⟩)
  obtain ⟨l,hl,m,hm,hlm⟩ := Finset.one_lt_card.mp (by omega : 1<A.card)
  obtain ⟨v,_,hv,hv'⟩ := hAB l hl (g maxv) (hg maxv)
  obtain ⟨w,_,hw,hw'⟩ := hAB m hm (g maxv) (hg maxv)
  have hy : r v/t v=r w/t w := (EqB _ _ hv').trans (EqB _ _ hw').symm
  have hnot : s v/t v ≠ s w/t w := fun he => hlm (hv.symm.trans (((EqA _ _).mpr he).trans hw))
  have larger (u v : (↑S : Set Ico)) (hxy : s u/t u < s v/t v)
      (heq : r u/t u=r v/t v) (hvy : r v/t v = r maxv/t maxv) : False := by
    obtain ⟨z,_,hz,hz'⟩ := hAC (f v) (hf v) (h u) (hh u)
    have hx' := (EqA _ _).mp hz
    have hz'' := EqC _ _ hz'
    have product (w : (↑S : Set Ico)) : r w/t w=(r w/s w)*(s w/t w) := by
      field_simp [(hs w).ne', (ht w).ne']
    have hlt : r u/t u < r z/t z := by
      rw [product u,product z,hz'',hx']
      exact mul_lt_mul_of_pos_left hxy (div_pos (hr u) (hs u))
    rw [heq,hvy] at hlt
    exact (not_lt_of_ge (hmax _ (Finset.mem_univ _))) hlt
  rcases lt_or_gt_of_ne hnot with hvw | hwv
  · exact larger v w hvw hy (EqB _ _ hw')
  · exact larger w v hwv hy.symm (EqB _ _ hv')
private def projX (s : ℝ) (p : Plane) : ℝ := p 0 + s * p 1

private theorem projX_continuous (s : ℝ) : Continuous (projX s) :=
  (PiLp.continuous_apply 2 _ 0).add (continuous_const.mul (PiLp.continuous_apply 2 _ 1))

private theorem projX_generic {V : Type} [Fintype V] {p : V → Plane}
    (hp : Function.Injective p) : ∃ s : ℝ, Function.Injective (projX s ∘ p) := by
  let bad : Finset ℝ := (Finset.univ : Finset (V × V)).image
    (fun uv => (p uv.1 0 - p uv.2 0) / (p uv.2 1 - p uv.1 1))
  obtain ⟨s, hs⟩ := (Set.infinite_univ : (Set.univ : Set ℝ).Infinite).exists_notMem_finset bad
  refine ⟨s, ?_⟩
  intro u v h
  by_contra! huv
  change projX s (p u) = projX s (p v) at h
  have hn : p v 1 - p u 1 ≠ 0 := by
    intro h₁
    apply hp.ne huv
    have h₀ : p u 0 = p v 0 := by unfold projX at h; rw [sub_eq_zero.mp h₁] at h; linarith
    ext i
    fin_cases i
    · exact h₀
    · exact (sub_eq_zero.mp h₁).symm
  have he : (p u 0 - p v 0) / (p v 1 - p u 1) = s := by
    apply (div_eq_iff hn).mpr
    unfold projX at h
    linarith
  exact hs.2 (Finset.mem_image.mpr ⟨(u, v), Finset.mem_univ _, he⟩)

private def height (s : ℝ) (a b z : Plane) : ℝ :=
  a 1 + (projX s z - projX s a) / (projX s b - projX s a) * (b 1 - a 1) - z 1

private theorem height_continuous (s : ℝ) (a b : Plane) : Continuous (height s a b) :=
  (continuous_const.add (((projX_continuous s).sub continuous_const).div_const _ |>.mul
    continuous_const)).sub (PiLp.continuous_apply 2 _ 1)

private theorem height_flip {s : ℝ} {a b z : Plane} (h : projX s a ≠ projX s b) :
    height s a b z = height s b a z := by
  have h₁ := sub_ne_zero.mpr h
  have h₂ := sub_ne_zero.mpr h.symm
  unfold height
  field_simp
  ring

private theorem mem_closed_of_chart {s : ℝ} {a b z : Plane} {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hx : projX s z = projX s a + t * (projX s b - projX s a))
    (hy : z 1 = a 1 + t * (b 1 - a 1)) : z ∈ segment ℝ a b := by
  refine ⟨1 - t, t, by linarith, ht, by ring, ?_⟩
  have hx' : z 0 = a 0 + t * (b 0 - a 0) := by unfold projX at hx; rw [hy] at hx; linarith
  ext i
  fin_cases i
  · change (1 - t) * a 0 + t * b 0 = z 0
    linarith
  · change (1 - t) * a 1 + t * b 1 = z 1
    linarith

private theorem height_zero_outside {s : ℝ} {a b z : Plane} (h : projX s a ≠ projX s b)
    (hz : z ∉ segment ℝ a b) (he : height s a b z = 0) :
    (projX s z < projX s a ∧ projX s z < projX s b) ∨
      (projX s a < projX s z ∧ projX s b < projX s z) := by
  by_contra! hno
  have hl : min (projX s a) (projX s b) ≤ projX s z := by
    by_contra! hlow
    exact (not_le_of_gt (hlow.trans_le (min_le_right _ _)))
      (hno.1 (hlow.trans_le (min_le_left _ _)))
  have hr : projX s z ≤ max (projX s a) (projX s b) := by
    rcases lt_or_gt_of_ne h with hh | hh
    · simpa [max_eq_right hh.le, not_lt, hh.le] using
        (show projX s z ≤ projX s b from by
          by_contra! hb
          exact (not_le_of_gt hb) (hno.2 (hh.trans hb)))
    · rw [max_eq_left hh.le]
      by_contra! ha
      exact (not_le_of_gt (hh.trans ha)) (hno.2 ha)
  rcases lt_or_gt_of_ne h with hh | hh
  · rw [min_eq_left hh.le] at hl
    rw [max_eq_right hh.le] at hr
    have hd : 0 < projX s b - projX s a := sub_pos.mpr hh
    refine hz (mem_closed_of_chart (s := s) (div_nonneg (sub_nonneg.mpr hl) hd.le)
      ((div_le_one hd).mpr (by linarith)) ?_ ?_)
    · field_simp [hd.ne']
      ring
    · unfold height at he
      linarith
  · rw [min_eq_right hh.le] at hl
    rw [max_eq_left hh.le] at hr
    have hz' : z ∉ segment ℝ b a := by simpa [segment_symm ℝ b a] using hz
    have he' : height s b a z = 0 := (height_flip h).symm.trans he
    have hd : 0 < projX s a - projX s b := sub_pos.mpr hh
    refine hz' (mem_closed_of_chart (s := s) (div_nonneg (sub_nonneg.mpr hl) hd.le)
      ((div_le_one hd).mpr (by linarith)) ?_ ?_)
    · field_simp [hd.ne']
      ring
    · unfold height at he'
      linarith

private def leftMark (s : ℝ) (a z : Plane) : ℤ :=
  if projX s a ≤ projX s z then 1 else 0

private def highMark (s : ℝ) (a b z : Plane) : ℤ :=
  if 0 < height s a b z then 1 else 0

private def indexSum {I : Type} [Fintype I] (s : ℝ) (σ : Equiv.Perm I)
    (c : I → Plane) (z : Plane) : ℤ :=
  ∑ i, (leftMark s (c i) z - leftMark s (c (σ i)) z) * highMark s (c i) (c (σ i)) z

private theorem frozen_edge {s : ℝ} {a b z : Plane} (hab : projX s a ≠ projX s b)
    (hz : z ∉ segment ℝ a b) :
    ∀ᶠ w in 𝓝 z,
      (leftMark s a w - leftMark s b w) * highMark s a b w =
        (leftMark s a w - leftMark s b w) * highMark s a b z := by
  rcases lt_trichotomy (height s a b z) 0 with hn | h0 | hp
  · filter_upwards [(height_continuous s a b).continuousAt.eventually_lt continuousAt_const hn]
      with w hw
    simp [highMark, not_lt.mpr hw.le, not_lt.mpr hn.le]
  · rcases height_zero_outside hab hz h0 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · filter_upwards [(projX_continuous s).continuousAt.eventually_lt continuousAt_const ha,
        (projX_continuous s).continuousAt.eventually_lt continuousAt_const hb] with w ha hb
      simp [leftMark, not_le.mpr ha, not_le.mpr hb]
    · filter_upwards [continuousAt_const.eventually_lt (projX_continuous s).continuousAt ha,
        continuousAt_const.eventually_lt (projX_continuous s).continuousAt hb] with w ha hb
      simp [leftMark, ha.le, hb.le]
  · filter_upwards [continuousAt_const.eventually_lt (height_continuous s a b).continuousAt hp]
      with w hw
    simp [highMark, hw, hp]

private theorem frozen_vertex {s : ℝ} {a b c z : Plane}
    (hab : projX s a ≠ projX s b) (_hbc : projX s b ≠ projX s c) :
    ∀ᶠ w in 𝓝 z,
      leftMark s b w * (highMark s b c z - highMark s a b z) =
        leftMark s b z * (highMark s b c z - highMark s a b z) := by
  rcases lt_trichotomy (projX s b) (projX s z) with hn | h0 | hp
  · filter_upwards [continuousAt_const.eventually_lt (projX_continuous s).continuousAt hn] with w hw
    simp [leftMark, hn.le, hw.le]
  · have h : highMark s b c z = highMark s a b z := by
      have he : height s b c z = b 1 - z 1 := by simp [height, ← h0]
      have he' : height s a b z = b 1 - z 1 := by
        rw [height_flip hab]
        simp [height, ← h0]
      simp only [highMark, he, he']
    exact Filter.Eventually.of_forall fun _ => by simp [h]
  · filter_upwards [(projX_continuous s).continuousAt.eventually_lt continuousAt_const hp] with w hw
    simp [leftMark, not_le.mpr hp, not_le.mpr hw]

private theorem indexSum_reindex {I : Type} [Fintype I] (σ : Equiv.Perm I) (A B : I → ℤ) :
    ∑ i, (A i - A (σ i)) * B i = ∑ i, A i * (B i - B (σ.symm i)) := by
  have hh := Equiv.sum_comp σ (fun i => A i * B (σ.symm i))
  simp only [Equiv.symm_apply_apply] at hh
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, hh]

private theorem indexSum_locally_constant {I : Type} [Fintype I] {s : ℝ}
    {σ : Equiv.Perm I} {c : I → Plane} {z : Plane}
    (hvert : ∀ i, projX s (c i) ≠ projX s (c (σ i)))
    (hz : ∀ i, z ∉ segment ℝ (c i) (c (σ i))) :
    ∀ᶠ w in 𝓝 z, indexSum s σ c w = indexSum s σ c z := by
  have hedges := (Filter.eventually_all_finite (Set.finite_univ : (Set.univ : Set I).Finite)).mpr
    fun i _ => frozen_edge (hvert i) (hz i)
  have hverts := (Filter.eventually_all_finite (Set.finite_univ : (Set.univ : Set I).Finite)).mpr
    fun i _ => frozen_vertex (z := z) (by simpa using hvert (σ.symm i)) (hvert i)
  filter_upwards [hedges, hverts] with w he hv
  unfold indexSum
  calc
    _ = ∑ i, (leftMark s (c i) w - leftMark s (c (σ i)) w) * highMark s (c i) (c (σ i)) z :=
      Finset.sum_congr rfl fun i _ => he i (Set.mem_univ _)
    _ = ∑ i, leftMark s (c i) w *
        (highMark s (c i) (c (σ i)) z - highMark s (c (σ.symm i)) (c i) z) := by
      simpa using indexSum_reindex σ (fun i => leftMark s (c i) w)
        (fun i => highMark s (c i) (c (σ i)) z)
    _ = ∑ i, leftMark s (c i) z *
        (highMark s (c i) (c (σ i)) z - highMark s (c (σ.symm i)) (c i) z) :=
      Finset.sum_congr rfl fun i _ => hv i (Set.mem_univ _)
    _ = _ := by
      symm
      simpa using indexSum_reindex σ (fun i => leftMark s (c i) z)
        (fun i => highMark s (c i) (c (σ i)) z)

private theorem indexSum_eq_on_segment {I : Type} [Fintype I] {s : ℝ}
    {σ : Equiv.Perm I} {c : I → Plane} {a b : Plane}
    (hvert : ∀ i, projX s (c i) ≠ projX s (c (σ i)))
    (hz : ∀ z ∈ segment ℝ a b, ∀ i, z ∉ segment ℝ (c i) (c (σ i))) :
    indexSum s σ c a = indexSum s σ c b := by
  have hcont : ContinuousOn (indexSum s σ c) (segment ℝ a b) := by
    intro z hzm
    have he : indexSum s σ c =ᶠ[𝓝 z] (fun _ => indexSum s σ c z) :=
      indexSum_locally_constant hvert (hz z hzm)
    have hc : ContinuousAt (fun _ : Plane => indexSum s σ c z) z := continuousAt_const
    exact (hc.congr he.symm).continuousWithinAt
  have hpre := (convex_segment (𝕜 := ℝ) a b).isPreconnected.image _ hcont
  have hd : IsDiscrete (indexSum s σ c '' segment ℝ a b) := by
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro w hw
    refine ⟨{w}, isOpen_discrete _, ?_⟩
    ext z
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    aesop
  have hs := hpre.isDiscrete_iff_subsingleton.mp hd
  exact hs (Set.mem_image_of_mem _ (left_mem_segment ℝ _ _))
    (Set.mem_image_of_mem _ (right_mem_segment ℝ _ _))

private theorem indexSum_zero {I : Type} [Fintype I] {s : ℝ}
    {σ : Equiv.Perm I} {c : I → Plane} {w : Plane}
    (hw : (∀ i, projX s w < projX s (c i)) ∨ (∀ i, projX s (c i) ≤ projX s w)) :
    indexSum s σ c w = 0 := by
  unfold indexSum
  rcases hw with hh | hh <;> apply Finset.sum_eq_zero <;> intro i _ 
  · simp [leftMark, not_le.mpr (hh i), not_le.mpr (hh (σ i))]
  · simp [leftMark, hh i, hh (σ i)]


private theorem chart_lineMap (s t : ℝ) (a b : Plane) :
    projX s (AffineMap.lineMap a b t) = projX s a + t * (projX s b - projX s a) ∧
    (AffineMap.lineMap a b t) 1 = a 1 + t * (b 1 - a 1) := by
  rw [AffineMap.lineMap_apply_module]
  constructor
  · unfold projX
    change ((1-t)*a 0+t*b 0)+s*((1-t)*a 1+t*b 1) = _
    ring
  · change (1-t)*a 1+t*b 1 = _
    ring

private theorem chart_open {s : ℝ} {a b z : Plane} {t : ℝ}
    (h₀ : 0 < t) (h₁ : t < 1)
    (hx : projX s z = projX s a + t * (projX s b - projX s a))
    (hy : z 1 = a 1 + t * (b 1 - a 1)) : z ∈ openSegment ℝ a b := by
  refine ⟨1-t,t,by linarith,h₀,by ring,?_⟩
  have hw : z 0 = a 0 + t*(b 0-a 0) := by unfold projX at hx; rw [hy] at hx; linarith
  ext i
  fin_cases i
  · change (1-t)*a 0 + t*b 0 = z 0
    linarith
  · change (1-t)*a 1 + t*b 1 = z 1
    linarith

private theorem chart_closed_linear {s : ℝ} {a b z : Plane} (h : z ∈ segment ℝ a b) :
    ∃ r t : ℝ, 0 ≤ r ∧ 0 ≤ t ∧ r+t=1 ∧
      projX s z = r*projX s a + t*projX s b := by
  obtain ⟨r,t,hr,ht,heq,hz⟩ := h
  refine ⟨r,t,hr,ht,heq,?_⟩
  rw [← hz]
  unfold projX
  change (r*a 0+t*b 0)+s*(r*a 1+t*b 1) = _
  ring

private theorem segment_cases {a b z : Plane} (hz : z ∈ segment ℝ a b) :
    z = a ∨ z = b ∨ z ∈ openSegment ℝ a b := by
  obtain ⟨r,t,hr,ht,hs,hz⟩ := hz
  rcases eq_or_lt_of_le hr with hr | hr
  · right; left
    have he : r = 0 := hr.symm
    rwa [he, show t=1 by linarith, zero_smul, one_smul, zero_add, eq_comm] at hz
  · rcases eq_or_lt_of_le ht with ht | ht
    · left
      have he : t = 0 := ht.symm
      rwa [he, show r=1 by linarith, zero_smul, one_smul, add_zero, eq_comm] at hz
    · exact Or.inr (Or.inr ⟨r,t,hr,ht,hs,hz⟩)

private theorem segment_edges_intersection {V : Type} {G : SimpleGraph V} {p : V → Plane}
    (h : IsPlaneDrawing G p) {u v a b : V}
    (huv : G.Adj u v) (hab : G.Adj a b)
    (hne : s(u,v) ≠ s(a,b)) {z : Plane}
    (h₁ : z ∈ segment ℝ (p u) (p v)) (h₂ : z ∈ segment ℝ (p a) (p b)) :
    ∃ w, (w = u ∨ w = v) ∧ (w = a ∨ w = b) ∧ z = p w := by
  rcases segment_cases h₁ with he | he | h₁ <;> rcases segment_cases h₂ with hf | hf | h₂
  · exact ⟨u, Or.inl rfl, Or.inl (h.1 (he.symm.trans hf)), he⟩
  · exact ⟨u, Or.inl rfl, Or.inr (h.1 (he.symm.trans hf)), he⟩
  · exact (h.2.1 _ _ hab u (he ▸ h₂)).elim
  · exact ⟨v, Or.inr rfl, Or.inl (h.1 (he.symm.trans hf)), he⟩
  · exact ⟨v, Or.inr rfl, Or.inr (h.1 (he.symm.trans hf)), he⟩
  · exact (h.2.1 _ _ hab v (he ▸ h₂)).elim
  · exact (h.2.1 _ _ huv a (hf ▸ h₁)).elim
  · exact (h.2.1 _ _ huv b (hf ▸ h₁)).elim
  · exact (Set.disjoint_left.mp (h.2.2 _ _ _ _ huv hab hne) h₁ h₂).elim

private theorem sym2_ne_of_endpoint {V : Type} {u v a b : V} (ha : v ≠ a) (hb : v ≠ b) :
    s(u,v) ≠ s(a,b) := by
  intro he
  have h : v ∈ s(a,b) := he ▸ (by simp : v ∈ s(u,v))
  simpa [ha, hb] using h

private def slopeFrom (s : ℝ) (a b : Plane) : ℝ :=
  (b 1-a 1)/(projX s b-projX s a)

private theorem slopes_distinct {V : Type} {G : SimpleGraph V} {p : V → Plane}
    (draw : IsPlaneDrawing G p) (s : ℝ) (hX : Function.Injective (projX s ∘ p)) {u v w : V}
    (hv : G.Adj u v) (hw : G.Adj u w) (hvw : v ≠ w)
    (h₁ : projX s (p u) < projX s (p v)) (h₂ : projX s (p u) < projX s (p w)) :
    slopeFrom s (p u) (p v) ≠ slopeFrom s (p u) (p w) := by
  intro hs
  have aux {v w : V} (hw : G.Adj u w)
      (huv : projX s (p u) < projX s (p v)) (hvw : projX s (p v) < projX s (p w))
      (he : slopeFrom s (p u) (p v) = slopeFrom s (p u) (p w)) : False := by
    let d := projX s (p v)-projX s (p u)
    let D := projX s (p w)-projX s (p u)
    have hd : 0 < d := sub_pos.mpr huv
    have hD : 0 < D := sub_pos.mpr (huv.trans hvw)
    have hlt : d / D < 1 := (div_lt_one hD).mpr (by dsimp [d,D]; linarith)
    apply draw.2.1 u w hw v
    apply chart_open (div_pos hd hD) hlt
    · change projX s (p v) = projX s (p u) + (d/D)*D
      rw [div_mul_cancel₀ _ hD.ne']
      simp [d]
    · have hek : (p v 1-p u 1) / d = (p w 1-p u 1) / D := he
      have hmul := (div_eq_div_iff hd.ne' hD.ne').mp hek
      field_simp
      linarith
  rcases lt_or_gt_of_ne (hX.ne hvw) with h | h
  · exact aux hw h₁ h hs
  · exact aux hv h₂ h hs.symm

private theorem order_three {a b c : ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (a<b ∧ b<c) ∨ (a<c ∧ c<b) ∨ (b<a ∧ a<c) ∨
    (b<c ∧ c<a) ∨ (c<a ∧ a<b) ∨ (c<b ∧ b<a) := by
  rcases lt_or_gt_of_ne hab with h1 | h1 <;>
  rcases lt_or_gt_of_ne hac with h2 | h2 <;>
  rcases lt_or_gt_of_ne hbc with h3 | h3 <;> tauto

private theorem extreme_sep {V : Type} [Fintype V] {p : V → Plane} {w : V}
    (hw : w ∈ corners p) (hp : Function.Injective p) :
    ∃ f : Plane →L[ℝ] ℝ, ∀ v, v ≠ w → f (p w) < f (p v) := by
  let H := convexHull ℝ (Set.range p)
  have he : p w ∈ H.extremePoints ℝ := (Finset.mem_filter.mp hw).2
  have hc : Convex ℝ (H \ {p w}) := by
    rintro a ⟨ha,hwa⟩ b ⟨hb,hwb⟩ r t hr ht hrs
    refine ⟨(convex_convexHull ℝ _) ha hb hr ht hrs, ?_⟩
    intro h
    change r • a + t • b = p w at h
    rcases eq_or_lt_of_le hr with hr | hr
    · have h0 := hr.symm
      rw [h0, show t = 1 by linarith, zero_smul, one_smul, zero_add] at h
      exact hwb h
    · rcases eq_or_lt_of_le ht with ht | ht
      · have h0 := ht.symm
        rw [h0, show r = 1 by linarith, zero_smul, one_smul, add_zero] at h
        exact hwa h
      · exact hwa (he.2 ha hb ⟨r,t,hr,ht,hrs,h⟩)
  let T := Set.range p \ {p w}
  have hf : T.Finite := (Set.finite_range p).sdiff
  have hT : convexHull ℝ T ⊆ H \ {p w} := by
    apply convexHull_min _ hc
    intro z hz
    exact ⟨subset_convexHull ℝ _ hz.1, hz.2⟩
  have hnot : p w ∉ convexHull ℝ T := fun h => (hT h).2 rfl
  obtain ⟨f, u, hu, hf⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ T)
    (hf.isClosed_convexHull ℝ) hnot
  exact ⟨f, fun v hv => hu.trans (hf _ (subset_convexHull ℝ _ ⟨Set.mem_range_self _, hp.ne hv⟩))⟩

private theorem indexSum_zero_at_corner {V I : Type} [Fintype V] [Fintype I]
    {p : V → Plane} {w : V} (hw : w ∈ corners p) (hp : Function.Injective p)
    {s : ℝ} {σ : Equiv.Perm I} {c : I → V}
    (hvert : ∀ i, projX s (p (c i)) ≠ projX s (p (c (σ i))))
    (hnot : ∀ i, w ≠ c i) :
    indexSum s σ (p ∘ c) (p w) = 0 := by
  obtain ⟨f, hf⟩ := extreme_sep hw hp
  let e : Plane := WithLp.toLp 2 ![1,0]
  let M := 1 + |projX s (p w)| + ∑ i, |projX s (p (c i))|
  have hM (i : I) : |projX s (p w)| + |projX s (p (c i))| < M := by
    have h := Finset.single_le_sum (fun i (_ : i ∈ (Finset.univ : Finset I)) =>
      abs_nonneg (projX s (p (c i)))) (Finset.mem_univ i)
    dsimp [M]
    linarith
  have hMpos : 0 < M := by
    dsimp [M]
    positivity
  have aux (q : Plane) (hq : f q ≤ f (p w))
      (hout : (∀ i, projX s q < projX s (p (c i))) ∨
        (∀ i, projX s (p (c i)) ≤ projX s q)) :
      indexSum s σ (p ∘ c) (p w) = 0 := by
    rw [indexSum_eq_on_segment (c := p ∘ c) hvert (a := p w) (b := q) ?_]
    · exact indexSum_zero (c := p ∘ c) hout
    · intro z hz i hi
      obtain ⟨r,t,hr,ht,hst,hz⟩ := hz
      obtain ⟨a,b,ha,hb,hab,hi⟩ := hi
      have hlow1 : f (p w) < f (p (c i)) := hf _ (hnot i).symm
      have hlow2 : f (p w) < f (p (c (σ i))) := hf _ (hnot (σ i)).symm
      have hge : f z ≤ f (p w) := by
        rw [← hz, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        nlinarith [mul_nonneg ht (sub_nonneg.mpr hq), congrArg (f (p w) * ·) hst]
      have hlt : f (p w) < f z := by
        change a • p (c i) + b • p (c (σ i)) = z at hi
        rw [← hi, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        rcases eq_or_lt_of_le ha with hh | hh
        · have hb' : 0 < b := by linarith
          nlinarith [mul_nonneg ha (sub_nonneg.mpr hlow1.le), mul_pos hb' (sub_pos.mpr hlow2),
            congrArg (f (p w) * ·) hab]
        · nlinarith [mul_pos hh (sub_pos.mpr hlow1), mul_nonneg hb (sub_nonneg.mpr hlow2.le),
            congrArg (f (p w) * ·) hab]
      exact (not_lt_of_ge hge) hlt
  by_cases he : f e ≤ 0
  · let q := p w + M • e
    apply aux q
    · dsimp [q]
      rw [map_add, map_smul, smul_eq_mul]
      linarith [mul_nonpos_of_nonneg_of_nonpos hMpos.le he]
    · refine Or.inr (fun i => ?_)
      have hq : projX s q = projX s (p w)+M := by
        unfold projX
        change (p w 0 + M * 1) + s*(p w 1 + M*0) = _
        ring
      rw [hq]
      linarith [hM i, neg_abs_le (projX s (p w)), le_abs_self (projX s (p (c i)))]
  · let q := p w - M • e
    apply aux q
    · dsimp [q]
      rw [map_sub, map_smul, smul_eq_mul]
      linarith [mul_pos hMpos (lt_of_not_ge he)]
    · refine Or.inl (fun i => ?_)
      have hq : projX s q = projX s (p w)-M := by
        unfold projX
        change (p w 0 - M * 1) + s*(p w 1 - M*0) = _
        ring
      rw [hq]
      linarith [hM i, le_abs_self (projX s (p w)), neg_abs_le (projX s (p (c i)))]

private theorem outer_pentagon {p : Dodec → Plane} (draw : IsPlaneDrawing dodecahedralGraph p) :
    ∃ i : Fin 12, ∀ v ∈ corners p, ∃ j : Fin 5, v = pentagon i j := by
  obtain ⟨s,hs⟩ := projX_generic draw.1
  let x : Dodec → ℝ := projX s ∘ p
  have hUn : (Finset.univ : Finset Dodec).Nonempty := Finset.univ_nonempty
  obtain ⟨u,_,hu⟩ := Finset.exists_min_image _ x hUn
  have hmin (v : Dodec) (hv : v ≠ u) : x u < x v :=
    lt_of_le_of_ne (hu v (Finset.mem_univ _)) (hs.ne hv.symm)
  let N := (Finset.univ : Finset Dodec).filter (dodecahedralGraph.Adj u)
  obtain ⟨a,b,c,hab,hac,hbc,hN⟩ := Finset.card_eq_three.mp (dodec_degree u)
  have ha : dodecahedralGraph.Adj u a := (Finset.mem_filter.mp (by rw [hN]; simp)).2
  have hb : dodecahedralGraph.Adj u b := (Finset.mem_filter.mp (by rw [hN]; simp)).2
  have hc : dodecahedralGraph.Adj u c := (Finset.mem_filter.mp (by rw [hN]; simp)).2
  let sl := slopeFrom s (p u) ∘ p
  have hsl {a b : Dodec} (ha : dodecahedralGraph.Adj u a) (hb : dodecahedralGraph.Adj u b)
      (hab : a ≠ b) : sl a ≠ sl b :=
    slopes_distinct draw s hs ha hb hab (hmin _ ha.ne.symm) (hmin _ hb.ne.symm)
  have hex : ∃ l m r : Dodec, dodecahedralGraph.Adj u l ∧ dodecahedralGraph.Adj u m ∧
      dodecahedralGraph.Adj u r ∧ sl l < sl m ∧ sl m < sl r := by
    rcases order_three (hsl ha hb hab) (hsl ha hc hac) (hsl hb hc hbc) with
      h | h | h | h | h | h
    · exact ⟨a,b,c,ha,hb,hc,h⟩
    · exact ⟨a,c,b,ha,hc,hb,h⟩
    · exact ⟨b,a,c,hb,ha,hc,h⟩
    · exact ⟨b,c,a,hb,hc,ha,h⟩
    · exact ⟨c,a,b,hc,ha,hb,h⟩
    · exact ⟨c,b,a,hc,hb,ha,h⟩
  obtain ⟨l,m,r,hl,hm,hr,hlm,hmr⟩ := hex
  have hlr : l ≠ r := fun h => (ne_of_lt (hlm.trans hmr)) (congrArg sl h)
  have hlm' : m ≠ l := fun h => (ne_of_gt hlm) (congrArg sl h)
  have hmr' : m ≠ r := fun h => (ne_of_lt hmr) (congrArg sl h)
  obtain ⟨i,j,hj,hor⟩ := pentagon_pair (dodecIdx u) l r hlr
    (by rwa [dodecDecode_encode]) (by rwa [dodecDecode_encode])
  rw [dodecDecode_encode] at hj
  let C := pentagon i
  change C j = u at hj
  let σ : Equiv.Perm (Fin 5) := Equiv.addRight 1
  let W := indexSum s σ (p ∘ C)
  have hnxt (k : Fin 5) : σ k = k+1 := rfl
  have hprev (k : Fin 5) : σ.symm k = k-1 := by
    apply σ.injective
    rw [Equiv.apply_symm_apply, hnxt, sub_add_cancel]
  have hX (k : Fin 5) : projX s (p (C k)) ≠ projX s (p (C (σ k))) :=
    hs.ne (pentagon_edges i k).ne
  have hnot : ∀ k, m ≠ C k := by
    intro k he
    have hmk : dodecahedralGraph.Adj (C j) (C k) := by rw [hj, ← he]; exact hm
    rcases pentagon_no_chords i j k hmk with h | h <;>
      rw [h] at he <;> rcases hor with h | h
    · exact hlm' (he.trans h.1)
    · exact hmr' (he.trans h.1)
    · exact hmr' (he.trans h.2)
    · exact hlm' (he.trans h.2)
  let U := (Finset.univ : Finset Dodec).erase u
  obtain ⟨v,hv,hvmin⟩ := Finset.exists_min_image U x
    (show U.Nonempty from ⟨m, Finset.mem_erase.mpr ⟨hm.ne.symm, Finset.mem_univ _⟩⟩)
  have hv' : v ≠ u := (Finset.mem_erase.mp hv).1
  have hd : 0 < x v-x u := sub_pos.mpr (hmin _ hv')
  have hD : 0 < x m-x u := sub_pos.mpr (hmin _ hm.ne.symm)
  let t := (x v-x u)/(2*(x m-x u))
  have ht : 0 < t := div_pos hd (by linarith)
  have ht' : t < 1 := (div_lt_one (by linarith : 0 < 2*(x m-x u))).mpr
    (by linarith [hvmin m (Finset.mem_erase.mpr ⟨hm.ne.symm, Finset.mem_univ _⟩)])
  let q := AffineMap.lineMap (p u) (p m) t
  have hq := (chart_lineMap s t (p u) (p m)).1
  have hxq : projX s q = (x u+x v)/2 := by
    change projX s q = x u+t*(x m-x u) at hq
    rw [hq]
    dsimp [t]
    field_simp [hD.ne']
    ring
  have hqu : x u < projX s q := by rw [hxq]; linarith
  have hqv : ∀ a ≠ u, projX s q < x a := by
    intro a ha
    rw [hxq]
    have := hvmin a (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩)
    linarith
  have hheight (a : Dodec) (ha : a ≠ u) :
      height s (p u) (p a) q = (projX s q - x u)*(sl a-sl m) := by
    unfold height
    dsimp [sl, Function.comp_apply, slopeFrom]
    have hq₂ := (chart_lineMap s t (p u) (p m)).2
    change q 1 = p u 1 + t*(p m 1-p u 1) at hq₂
    rw [hq₂]
    have hqx : projX s q = x u + t*(x m-x u) := (chart_lineMap s t (p u) (p m)).1
    change p u 1 + (projX s q - x u)/(x a-x u)*(p a 1-p u 1)
      - (p u 1 + t*(p m 1-p u 1)) =
        (projX s q-x u) * ((p a 1-p u 1)/(x a-x u)-(p m 1-p u 1)/(x m-x u))
    have hmD : x m-x u ≠ 0 := hD.ne'
    have haD : x a-x u ≠ 0 := (sub_pos.mpr (hmin a ha)).ne'
    rw [hqx]
    field_simp [hmD, haD]
    ring
  have hlo : highMark s (p u) (p l) q = 0 := by
    simp [highMark, hheight l hl.ne.symm, not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr hqu.le) (sub_nonpos.mpr hlm.le))]
  have hhi : highMark s (p u) (p r) q = 1 := by
    simp [highMark, hheight r hr.ne.symm, mul_pos (sub_pos.mpr hqu) (sub_pos.mpr hmr)]
  have hleft (k : Fin 5) : leftMark s (p (C k)) q = if k=j then 1 else 0 := by
    by_cases hk : k=j
    · rw [hk]
      simp only [leftMark, if_true]
      rw [if_pos (show projX s (p (C j)) ≤ projX s q from hj.symm ▸ hqu.le)]
    · have he : C k ≠ u := fun he => hk (pentagon_injective i _ _ (he.trans hj.symm))
      have hlt : projX s q < projX s (p (C k)) := hqv _ he
      rw [if_neg hk, leftMark, if_neg (not_le.mpr hlt)]
  have hWq : W q ≠ 0 := by
    unfold W indexSum
    rw [indexSum_reindex σ]
    simp only [Function.comp_apply, Equiv.apply_symm_apply, hleft, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rw [show C j=u from hj, hnxt, hprev]
    rcases hor with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · rw [show C (j+1)=l from h1, show C (j-1)=r from h2, hlo]
      rw [show highMark s (p r) (p u) q = highMark s (p u) (p r) q from
        congrArg (fun t : ℝ => if 0<t then (1:ℤ) else 0) (height_flip (hs.ne hr.ne.symm)), hhi]
      norm_num
    · rw [show C (j+1)=r from h1, show C (j-1)=l from h2, hhi]
      rw [show highMark s (p l) (p u) q = highMark s (p u) (p l) q from
        congrArg (fun t : ℝ => if 0<t then (1:ℤ) else 0) (height_flip (hs.ne hl.ne.symm)), hlo]
      norm_num
  have hAvoid : ∀ z ∈ segment ℝ q (p m), ∀ k, z ∉ segment ℝ (p (C k)) (p (C (σ k))) := by
    intro z hz k hk
    have hq_mem : q ∈ segment ℝ (p u) (p m) :=
      mem_closed_of_chart ht.le ht'.le (chart_lineMap s t _ _).1 (chart_lineMap s t _ _).2
    have hz' : z ∈ segment ℝ (p u) (p m) :=
      (convex_segment (𝕜 := ℝ) _ _).segment_subset hq_mem (right_mem_segment ℝ _ _) hz
    obtain ⟨w, hw, hw', hzw⟩ := segment_edges_intersection draw hm (pentagon_edges i k)
      (sym2_ne_of_endpoint (hnot k) (hnot (σ k))) hz' hk
    rcases hw with hwu | hwm
    · rw [hwu] at hzw
      obtain ⟨a,b,ha,hb,hab,hx⟩ := chart_closed_linear (s := s) hz
      rw [hzw] at hx
      change x u = a * projX s q + b * x m at hx
      have hmp : x u < x m := hmin _ hm.ne.symm
      nlinarith [mul_nonneg ha (sub_nonneg.mpr hqu.le),
        mul_nonneg hb (sub_nonneg.mpr hmp.le), congrArg (x u * ·) hab,
        (show 0 < a*(projX s q-x u)+b*(x m-x u) by
          rcases eq_or_lt_of_le ha with haa | haa
          · exact add_pos_of_nonneg_of_pos (mul_nonneg ha (sub_pos.mpr hqu).le)
              (mul_pos (by linarith) (sub_pos.mpr hmp))
          · exact add_pos_of_pos_of_nonneg (mul_pos haa (sub_pos.mpr hqu))
              (mul_nonneg hb (sub_pos.mpr hmp).le))]
    · rw [hwm] at hw'
      exact hw'.elim (hnot k) (hnot (σ k))
  have hWm : W (p m) ≠ 0 := by
    have heq : W q = W (p m) := by
      apply indexSum_eq_on_segment hX
      intro z hz k hk
      exact hAvoid z hz k hk
    exact heq ▸ hWq
  refine ⟨i, fun v hv => ?_⟩
  by_contra! hnv
  have hv0 : W (p v) = 0 := indexSum_zero_at_corner hv draw.1 hX hnv
  have heq := complement_equal i (W ∘ p) (fun a b ha hb hab => ?_) m v hnot hnv
  · exact hWm (heq.trans hv0)
  · apply indexSum_eq_on_segment hX
    intro z hz k hk
    obtain ⟨w, hw, hw', _⟩ := segment_edges_intersection draw hab (pentagon_edges i k)
      (sym2_ne_of_endpoint (hb k) (hb (σ k))) hz hk
    rcases hw with rfl | rfl
    · exact hw'.elim (ha k) (ha (σ k))
    · exact hw'.elim (hb k) (hb (σ k))

private theorem cycle_independent_pair : ∀ a b c : Fin 5, a≠b → a≠c → b≠c →
    (a+1=b ∨ b+1=a) ∨ (a+1=c ∨ c+1=a) ∨ (b+1=c ∨ c+1=b) := by decide

private theorem dodec_corner_edge {p : Dodec → Plane} (draw : IsPlaneDrawing dodecahedralGraph p) :
    ∃ a b c : Dodec, a ∈ corners p ∧ b ∈ corners p ∧ c ∈ corners p ∧
      a ≠ c ∧ b ≠ c ∧ dodecahedralGraph.Adj a b := by
  obtain ⟨i,hi⟩ := outer_pentagon draw
  obtain ⟨u,v,w,hu,hv,hw,huv,huw,hvw⟩ := Finset.two_lt_card_iff.mp
    (corners_ge_three draw ⟨Sum.inl 0, (dodec_degree _).ge⟩)
  obtain ⟨a,ha⟩ := hi u hu
  obtain ⟨b,hb⟩ := hi v hv
  obtain ⟨c,hc⟩ := hi w hw
  subst u v w
  have h (a b : Fin 5) (he : a+1=b ∨ b+1=a) :
      dodecahedralGraph.Adj (pentagon i a) (pentagon i b) := by
    rcases he with he | he
    · exact he ▸ pentagon_edges i a
    · exact he ▸ (pentagon_edges i b).symm
  rcases cycle_independent_pair a b c (fun e => huv (congrArg _ e))
      (fun e => huw (congrArg _ e)) (fun e => hvw (congrArg _ e)) with he | he | he
  · exact ⟨_,_,_,hu,hv,hw,huw,hvw,h _ _ he⟩
  · exact ⟨_,_,_,hu,hw,hv,huv,hvw.symm,h _ _ he⟩
  · exact ⟨_,_,_,hv,hw,hu,huv.symm,huw.symm,h _ _ he⟩

theorem dodecLower (k : ℕ) (hk : HasLineCover dodecahedralGraph k) : 9 ≤ k := by
  obtain ⟨p,L,draw,hcard,hL,hcover⟩ := hk
  by_contra! hbad
  obtain ⟨a,b,c,ha,hb,hc,hac,hbc,hab⟩ := dodec_corner_edge draw
  obtain ⟨l,hl,hal,hbl⟩ := hcover a b hab
  have hno (v : Dodec) (hva : v ≠ a) (hvb : v ≠ b) : p v ∉ l := by
    intro hvl
    have he := line_pair_eq (hL _ hl) hal hbl (draw.1.ne hab.ne)
    rw [← he] at hal hbl hvl
    rcases collinear_trichotomy hal hbl hvl (draw.1.ne hab.ne)
      (draw.1.ne hva.symm) (draw.1.ne hvb.symm) with h | h | h
    · exact corner_not_between ha draw.1 hab.ne h
    · exact corner_not_between hb draw.1 hab.ne.symm h
    · exact draw.2.1 _ _ hab v h
  let M := L.erase l
  have hM : M.card ≤ 7 := by dsimp [M]; rw [Finset.card_erase_of_mem hl]; omega
  have hLocal (v : Dodec) := cover_local_card draw hL hcover v
  have hEq (v : Dodec) : through M (p v) = (through L (p v)).erase l := by
    ext t
    simp [M, mem_through, and_left_comm, and_comm]
  have hSame (v : Dodec) (hva : v ≠ a) (hvb : v ≠ b) :
      through M (p v) = through L (p v) := by
    rw [hEq, Finset.erase_eq_of_notMem]
    exact fun he => hno v hva hvb (mem_through.mp he).2
  have hge (v : Dodec) : 2 ≤ (through M (p v)).card := by
    have hge₁ := (hLocal v).1
    rw [dodec_degree] at hge₁
    by_cases hva : v=a
    · subst v
      have he := (hLocal a).2 ha
      rw [dodec_degree] at he
      rw [hEq, Finset.card_erase_of_mem (mem_through.mpr ⟨hl,hal⟩)]
      omega
    · by_cases hvb : v=b
      · subst v
        have he := (hLocal b).2 hb
        rw [dodec_degree] at he
        rw [hEq, Finset.card_erase_of_mem (mem_through.mpr ⟨hl,hbl⟩)]
        omega
      · rw [hSame v hva hvb]
        omega
  have hgc : 3 ≤ (through M (p c)).card := by
    rw [hSame c hac.symm hbc.symm]
    simpa [dodec_degree] using (hLocal c).2 hc
  have hcount := intersection_count draw.1 (L := M) (fun a ha => hL a (Finset.mem_of_mem_erase ha))
  have hlo : 22 ≤ ∑ u : Dodec, (through M (p u)).card.choose 2 := by
    calc
      22 = ∑ u : Dodec, (1 + if u=c then 2 else 0) := by
        norm_num [Finset.sum_add_distrib, Fintype.card_sum]
      _ ≤ _ := Finset.sum_le_sum fun u _ => by
        by_cases hs : u=c
        · subst u; simpa using Nat.choose_le_choose 2 hgc
        · simpa [hs] using Nat.choose_le_choose 2 (hge u)
  have hh := Nat.choose_le_choose 2 hM
  norm_num [Nat.choose] at hh
  exact (by decide : ¬ 22 ≤ 21) (hlo.trans (hcount.trans hh))

end
end LineCover302928

theorem OMA.solution : type_of% @OMA.S_mo_302928.main := by
  exact ⟨LineCover302928.bounds_to_least LineCover302928.icoLower LineCover302928.icoUpper,
    LineCover302928.bounds_to_least LineCover302928.dodecLower LineCover302928.dodecUpper⟩
