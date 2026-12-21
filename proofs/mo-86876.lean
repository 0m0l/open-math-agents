import OMAStatements.S_mo_86876

-- Credit: @deepqntm

/-!
Choose three vertices maximizing the oriented doubled area. Replacing any one
of them by a polygon vertex shows that each barycentric coordinate of that
vertex is at most one. These three half-planes cut out the anticomplementary
triangle, a translate of the chosen triangle dilated by a factor of minus two.
-/

open OMA.S_mo_86876 Set MeasureTheory
open scoped Pointwise

private def bracket (a b c : Plane) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

private lemma collinear_of_bracket_zero {a b c : Plane} (hab : a ≠ b)
    (h : bracket a b c = 0) : Collinear ℝ ({a, b, c} : Set Plane) := by
  apply (collinear_iff_of_mem (Set.mem_insert a {b, c})).2
  refine ⟨b - a, ?_⟩
  intro p hp
  rcases (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hp :
    p = a ∨ p = b ∨ p = c) with hp | hp | hp <;> subst p
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · unfold bracket at h
    by_cases h₀ : b 0 - a 0 = 0
    · have h₁ : b 1 - a 1 ≠ 0 := by
        intro he
        apply hab
        ext i
        fin_cases i
        · exact (sub_eq_zero.mp h₀).symm
        · exact (sub_eq_zero.mp he).symm
      refine ⟨(c 1 - a 1) / (b 1 - a 1), ?_⟩
      change c = _ • (b - a) + a
      ext i
      fin_cases i
      · change c 0 = (c 1 - a 1) / (b 1 - a 1) * (b 0 - a 0) + a 0
        field_simp [h₁]
        nlinarith only [h]
      · change c 1 = (c 1 - a 1) / (b 1 - a 1) * (b 1 - a 1) + a 1
        field_simp [h₁]
        ring
    · refine ⟨(c 0 - a 0) / (b 0 - a 0), ?_⟩
      change c = _ • (b - a) + a
      ext i
      fin_cases i
      · change c 0 = (c 0 - a 0) / (b 0 - a 0) * (b 0 - a 0) + a 0
        field_simp [h₀]
        ring
      · change c 1 = (c 0 - a 0) / (b 0 - a 0) * (b 1 - a 1) + a 1
        field_simp [h₀]
        nlinarith only [h]

private lemma some_positive {n : ℕ} (hn : 4 ≤ n) {v : Fin n → Plane}
    (hv : IsConvexPolygon v) : ∃ i j k, 0 < bracket (v i) (v j) (v k) := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  let k : Fin n := ⟨2, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  have hjk : j ≠ k := by simp [j, k]
  have hki : k ≠ i := by simp [k, i]
  have noMiddle {p q r : Fin n} (hpq : p ≠ q) (hrq : r ≠ q) :
      ¬ Wbtw ℝ (v p) (v q) (v r) := by
    intro h
    exact hv.2 q (segment_subset_convexHull (s := v '' {t | t ≠ q}) (x := v p) (y := v r)
      ⟨p, hpq, rfl⟩ ⟨r, hrq, rfl⟩ h.mem_segment)
  have hne : bracket (v i) (v j) (v k) ≠ 0 := by
    intro h
    rcases (collinear_of_bracket_zero (hv.1.ne hij) h).wbtw_or_wbtw_or_wbtw with h | h | h
    · exact noMiddle hij hjk.symm h
    · exact noMiddle hjk hki.symm h
    · exact noMiddle hki hij.symm h
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨i, k, j, ?_⟩
    unfold bracket at *
    linarith
  · exact ⟨i, j, k, h⟩

private def outerVertex (a b c x : Plane) : Plane :=
  (a + b + c) + (-2 : ℝ) • x

private lemma outer_contains {a b c x : Plane} (hd : 0 < bracket a b c)
    (ha : bracket x b c ≤ bracket a b c)
    (hb : bracket a x c ≤ bracket a b c)
    (hc : bracket a b x ≤ bracket a b c) :
    x ∈ convexHull ℝ (outerVertex a b c '' ({a, b, c} : Set Plane)) := by
  let d := bracket a b c
  let A := bracket x b c
  let B := bracket a x c
  let C := bracket a b x
  have hs : A + B + C = d := by dsimp [A, B, C, d, bracket]; ring
  have hden : 0 < 2 * d := by dsimp [d]; positivity
  let w : Fin 3 → ℝ := ![(d - A) / (2 * d), (d - B) / (2 * d), (d - C) / (2 * d)]
  let p : Fin 3 → Plane := ![a, b, c]
  apply mem_convexHull_of_exists_fintype w (fun i => outerVertex a b c (p i))
  · intro i
    fin_cases i <;> dsimp [w] <;> apply div_nonneg _ hden.le <;> apply sub_nonneg.mpr
    · exact ha
    · exact hb
    · exact hc
  · rw [Fin.sum_univ_three]
    change (d - A) / (2 * d) + (d - B) / (2 * d) + (d - C) / (2 * d) = 1
    field_simp [show d ≠ 0 from hd.ne']
    linarith only [hs]
  · intro i
    exact ⟨p i, by fin_cases i <;> simp [p], rfl⟩
  · rw [Fin.sum_univ_three]
    change ((d - A) / (2 * d)) • outerVertex a b c a +
      ((d - B) / (2 * d)) • outerVertex a b c b +
      ((d - C) / (2 * d)) • outerVertex a b c c = x
    ext i
    simp only [outerVertex, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [show d ≠ 0 from hd.ne']
    fin_cases i <;> simp only [Fin.mk_zero, Fin.mk_one, A, B, C, d, bracket] <;> ring

private lemma area_outer (a b c : Plane) (s : Set Plane) :
    area (convexHull ℝ (outerVertex a b c '' s)) = 4 * area (convexHull ℝ s) := by
  have hi : outerVertex a b c '' s = (a + b + c) +ᵥ ((-2 : ℝ) • s) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨y, hy, rfl⟩
  rw [hi, convexHull_vadd, convexHull_smul]
  unfold area
  rw [measure_vadd, Measure.addHaar_smul, finrank_euclideanSpace_fin, ENNReal.toReal_mul]
  norm_num

/-- A list of at least three points can list any given three-point set. -/
private lemma list_triangle {m : ℕ} (hm : 3 ≤ m) (a b c : Plane) :
    ∃ w : Fin m → Plane, Set.range w = {a, b, c} := by
  let w (i : Fin m) : Plane := if i.val = 0 then a else if i.val = 1 then b else c
  refine ⟨w, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨i, rfl⟩
    simp only [w]
    split_ifs <;> simp
  · intro x hx
    rcases (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hx :
        x = a ∨ x = b ∨ x = c) with rfl | rfl | rfl
    · exact ⟨⟨0, by omega⟩, by simp [w]⟩
    · exact ⟨⟨1, by omega⟩, by simp [w]⟩
    · exact ⟨⟨2, by omega⟩, by simp [w]⟩

theorem OMA.solution : type_of% @OMA.S_mo_86876.main := by
  classical
  intro n hn v hv
  obtain ⟨i, j, k, hpos⟩ := some_positive hn hv
  let f (t : Fin n × Fin n × Fin n) := bracket (v t.1) (v t.2.1) (v t.2.2)
  obtain ⟨⟨p, q, r⟩, _, hm⟩ := Finset.exists_max_image Finset.univ f
    ⟨(i, j, k), Finset.mem_univ _⟩
  have hmax (i j k : Fin n) : bracket (v i) (v j) (v k) ≤ bracket (v p) (v q) (v r) :=
    hm (i, j, k) (Finset.mem_univ _)
  let s : Set Plane := {v p, v q, v r}
  let g := outerVertex (v p) (v q) (v r)
  obtain ⟨w, hw⟩ := list_triangle (m := n - 1) (by omega) (v p) (v q) (v r)
  refine ⟨g ∘ w, w, ?_, ?_, ?_⟩
  · rw [Set.range_comp, hw]
    apply convexHull_min _ (convex_convexHull ℝ _)
    rintro _ ⟨l, rfl⟩
    exact outer_contains (hpos.trans_le (hmax i j k)) (hmax l q r) (hmax p l r) (hmax p q l)
  · rw [hw]
    apply Set.Subset.trans _ (subset_convexHull ℝ (Set.range v))
    intro x hx
    rcases (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hx :
        x = v p ∨ x = v q ∨ x = v r) with e | e | e
    · exact ⟨p, e.symm⟩
    · exact ⟨q, e.symm⟩
    · exact ⟨r, e.symm⟩
  · rw [Set.range_comp, hw]
    exact (area_outer (v p) (v q) (v r) s).le
