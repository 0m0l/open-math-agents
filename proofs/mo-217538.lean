import OMAStatements.S_mo_217538

open Set OMA.S_mo_217538

private theorem strict_at_interior {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {x : Space n} (hx : x ∈ interior (pyramid n i)) : x j < x i := by
  have hle := (interior_subset hx).2 j
  refine lt_of_le_of_ne hle ?_
  intro heq
  let f : ℝ → Space n := fun t k => if k = j then x k + t else x k
  have hf : Continuous f := continuous_pi fun k => by
    by_cases h : k = j
    · simp only [f, h, if_true]
      fun_prop
    · simpa [f, h] using (continuous_const : Continuous (fun _ : ℝ => x k))
  have hzero : (0 : ℝ) ∈ f ⁻¹' interior (pyramid n i) := by simpa [f] using hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_interior.preimage hf) 0 hzero
  have hhalf : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  have hbad := (interior_subset (hball hhalf)).2 j
  change f (ε / 2) j ≤ f (ε / 2) i at hbad
  simp [f, hij] at hbad
  linarith

private theorem permute_mem {n : ℕ} (σ : Equiv.Perm (Fin n)) {x : Space n} {i : Fin n}
    (hx : x ∈ pyramid n i) : permute σ x ∈ pyramid n (σ i) := by
  refine ⟨fun j => hx.1 (σ.symm j), fun j => ?_⟩
  simpa [permute] using hx.2 (σ.symm j)

private theorem sign_obstruction (U V : Set (Space 3)) (hU : U.Nonempty)
    (hc : IsPreconnected U) (hd : Disjoint U V)
    (he : ∀ i j : Fin 3, i ≠ j →
      permute (Equiv.swap i j) '' U = V ∧ permute (Equiv.swap i j) '' V = U) : False := by
  have hne {i j : Fin 3} (hij : i ≠ j) {x : Space 3} (hx : x ∈ U) : x i ≠ x j := by
    intro h
    have hfix : permute (Equiv.swap i j) x = x := by
      ext k
      by_cases hki : k = i
      · subst k
        simpa [permute] using h.symm
      by_cases hkj : k = j
      · subst k
        simpa [permute] using h
      simp [permute, Equiv.swap_apply_of_ne_of_ne hki hkj]
    have hv : x ∈ V := by
      rw [← (he i j hij).1]
      exact ⟨x, hx, hfix⟩
    exact Set.disjoint_left.mp hd hx hv
  let a : Fin 3 := 0
  let b : Fin 3 := 1
  let c : Fin 3 := 2
  have hab : a ≠ b := by decide
  have hbc : b ≠ c := by decide
  have hca : c ≠ a := by decide
  let R (x : Space 3) : Space 3 :=
    permute (Equiv.swap b c) (permute (Equiv.swap a b) x)
  have hR {x} (hx : x ∈ U) : R x ∈ U := by
    have hfirst : permute (Equiv.swap a b) x ∈ V := by
      rw [← (he a b hab).1]
      exact mem_image_of_mem _ hx
    rw [← (he b c hbc).2]
    exact mem_image_of_mem _ hfirst
  have hRa (x : Space 3) : R x a = x b := by
    simp [R, permute, Equiv.swap_apply_of_ne_of_ne hab hca.symm]
  have hRb (x : Space 3) : R x b = x c := by
    simp [R, permute, Equiv.swap_apply_of_ne_of_ne hca hbc.symm]
  have hRc (x : Space 3) : R x c = x a := by simp [R, permute]
  let d (x : Space 3) : ℝ := x a - x b
  have hdcont : Continuous d := (continuous_apply a).sub (continuous_apply b)
  have hdne : ∀ x ∈ U, d x ≠ 0 := fun x hx => sub_ne_zero.mpr (hne hab hx)
  obtain ⟨x, hx⟩ := hU
  have hRx := hR hx
  have hRRx := hR hRx
  rcases lt_or_gt_of_ne (hne hab hx) with hlt | hgt
  · have hxneg : d x < 0 := sub_neg.mpr hlt
    have h₁ := hc.gt_of_ne hdcont.continuousOn hdne ⟨x, hx, hxneg⟩ hRx
    have h₂ := hc.gt_of_ne hdcont.continuousOn hdne ⟨x, hx, hxneg⟩ hRRx
    simp only [d, hRa, hRb, hRc] at h₁ h₂
    linarith
  · have hxpos : 0 < d x := sub_pos.mpr hgt
    have h₁ := hc.lt_of_ne hdcont.continuousOn hdne ⟨x, hx, hxpos⟩ hRx
    have h₂ := hc.lt_of_ne hdcont.continuousOn hdne ⟨x, hx, hxpos⟩ hRRx
    simp only [d, hRa, hRb, hRc] at h₁ h₂
    linarith

private theorem substitution_ext {ι κ : Type} {p : Option ι} {q : Option κ}
    {s t : Substitution p q} (h : ∀ k, s.coord k = t.coord k) : s = t := by
  cases s
  cases t
  simp_all [funext_iff]

private theorem value_onBounds {ι κ : Type} {p : Option ι} {q : Option κ}
    (s : Substitution p q) (x : Realization p) (a : Coord κ) :
    value x.val (s.onBounds a) = value (s.realize x).val a := by
  cases a <;> rfl

private theorem category_construction : categoryLaws := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ι κ p q s a b hab x hx
    let y : Realization p := ⟨x, hx⟩
    exact (value_onBounds s y a).trans_le
      ((hab _ (s.realize y).property).trans_eq (value_onBounds s y b).symm)
  · intro ι κ p q m hzero hone hm
    have hlo (k : κ) : coordLE q .zero (.var k) := fun x hx => (hx.1 k).1
    have hhi (k : κ) : coordLE q (.var k) .one := fun x hx => (hx.1 k).2
    have hs (x : ι → ℝ) (hx : admissible p x) :
        admissible q (fun k => value x (m (.var k))) := by
      refine ⟨fun k => ⟨?_, ?_⟩, ?_⟩
      · simpa [hzero, value] using hm _ _ (hlo k) x hx
      · simpa [hone, value] using hm _ _ (hhi k) x hx
      · cases q with
        | none => trivial
        | some i =>
          intro j
          have hji : coordLE (some i) (Coord.var j) (.var i) :=
            fun y hy => hy.2 j
          exact hm _ _ hji x hx
    let s : Substitution p q := ⟨fun k => m (.var k), hs⟩
    refine ⟨s, ?_, ?_⟩
    · funext a
      cases a
      · exact hzero.symm
      · exact hone.symm
      · rfl
    · intro t ht
      exact substitution_ext (fun k => congrFun ht (.var k))
  · intro n i x
    exact ⟨⟨And.left, fun h => ⟨h, trivial⟩⟩, Iff.rfl⟩
  · intro ι κ p q s
    constructor
    · exact substitution_ext (fun _ => rfl)
    · apply substitution_ext
      intro k
      change (Substitution.id p).onBounds (s.coord k) = s.coord k
      cases s.coord k <;> rfl
  · intro ι κ μ ν p q r v s t u
    apply substitution_ext
    intro k
    change (t.comp s).onBounds (u.coord k) = s.onBounds (t.onBounds (u.coord k))
    cases u.coord k <;> rfl
  · intro ι κ μ p q r s t x
    apply Subtype.ext
    funext j
    exact value_onBounds s x (t.coord j)
  · intro ι p n f
    let s : Substitution p (none : Option (Fin n)) :=
      ⟨fun j => (f j).coord (), fun x hx =>
        ⟨fun j => ((f j).admissible_pull x hx).1 (), trivial⟩⟩
    refine ⟨s, fun j => substitution_ext (fun k => ?_), ?_⟩
    · cases k
      rfl
    · intro t ht
      exact substitution_ext (fun j => congrArg (fun u => u.coord ()) (ht j))
  · intro ι dec i
    constructor
    · apply substitution_ext
      intro k
      change faceCoords i .one k.val = Coord.var k
      simp [faceCoords, k.property]
    · intro x
      constructor
      · intro hi
        refine ⟨(projection (some i) Subtype.val).realize x, ?_⟩
        apply Subtype.ext
        funext k
        by_cases h : k = i
        · subst k
          simpa [Substitution.realize, base, faceCoords, value] using hi.symm
        · simp [Substitution.realize, base, projection, faceCoords, value, h]
      · rintro ⟨y, rfl⟩
        simp [Substitution.realize, base, faceCoords, value]
  · intro ι dec i j hij attached
    constructor
    · apply substitution_ext
      intro k
      change faceCoords j _ k.val = Coord.var k
      simp [faceCoords, k.property]
    · intro x
      constructor
      · intro h
        refine ⟨(forgetSide i j hij).realize x, ?_⟩
        apply Subtype.ext
        funext k
        by_cases hk : k = j
        · subst k
          cases attached <;>
            simpa [Substitution.realize, side, forgetSide, faceCoords, value] using h.symm
        · simp [Substitution.realize, side, forgetSide, faceCoords, value, hk]
      · rintro ⟨y, rfl⟩
        cases attached <;> simp [Substitution.realize, side, faceCoords, value, hij]
  · intro ι dec i upper
    constructor
    · apply substitution_ext
      intro k
      change faceCoords i _ k.val = Coord.var k
      simp [faceCoords, k.property]
    · intro x
      constructor
      · intro hi
        refine ⟨(projection none Subtype.val).realize x, ?_⟩
        apply Subtype.ext
        funext k
        by_cases hk : k = i
        · subst k
          cases upper <;>
            simpa [Substitution.realize, cubeFace, faceCoords, value] using hi.symm
        · simp [Substitution.realize, cubeFace, projection, faceCoords, value, hk]
      · rintro ⟨y, rfl⟩
        cases upper <;> simp [Substitution.realize, cubeFace, faceCoords, value]
  · intro ι i x
    constructor
    · intro hi
      refine ⟨⟨Empty.elim, ⟨fun j => j.elim, trivial⟩⟩, ?_⟩
      apply Subtype.ext
      funext j
      exact (le_antisymm ((x.property.2 j).trans_eq hi) (x.property.1 j).1).symm
    · rintro ⟨y, rfl⟩
      rfl
  · intro n i j _
    ext x
    constructor
    · rintro ⟨hi, hj⟩
      exact ⟨hi, le_antisymm (hi.2 j) (hj.2 i)⟩
    · rintro ⟨hi, hij⟩
      exact ⟨hi, hi.1, fun k => hij ▸ hi.2 k⟩

theorem OMA.solution : type_of% @OMA.S_mo_217538.main := by
  refine ⟨category_construction, ?_, fun U V hU hc hd he => sign_obstruction U V hU hc hd he⟩
  intro n hn
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      exact hi.1
    · intro hx
      obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
      exact ⟨i, hx, fun j => hi j (Finset.mem_univ j)⟩
  · intro i
    constructor
    · intro x hx y hy a b ha hb hab
      refine ⟨fun j => ⟨?_, ?_⟩, fun j => ?_⟩
      · change 0 ≤ a * x j + b * y j
        exact add_nonneg (mul_nonneg ha (hx.1 j).1) (mul_nonneg hb (hy.1 j).1)
      · change a * x j + b * y j ≤ 1
        nlinarith [mul_nonneg ha (sub_nonneg.mpr (hx.1 j).2),
          mul_nonneg hb (sub_nonneg.mpr (hy.1 j).2)]
      · exact add_le_add (mul_le_mul_of_nonneg_left (hx.2 j) ha)
          (mul_le_mul_of_nonneg_left (hy.2 j) hb)
    · let B : Set (Space n) := ⋂ j, (fun x : Space n => x j) ⁻¹'
          (if j = i then Ioo (1/2 : ℝ) 1 else Ioo 0 (1/2))
      have hB : IsOpen B := by
        apply isOpen_iInter_of_finite
        intro j
        apply IsOpen.preimage (continuous_apply j)
        split <;> exact isOpen_Ioo
      have hsub : B ⊆ pyramid n i := by
        intro x hx
        have h (j : Fin n) := mem_iInter.mp hx j
        have hi : x i ∈ Ioo (1/2 : ℝ) 1 := by simpa using h i
        refine ⟨fun j => ?_, fun j => ?_⟩
        · by_cases hj : j = i
          · subst j
            exact ⟨by linarith [hi.1], hi.2.le⟩
          · have hj' : x j ∈ Ioo (0 : ℝ) (1/2) := by simpa [hj] using h j
            exact ⟨hj'.1.le, by linarith [hj'.2]⟩
        · by_cases hj : j = i
          · subst j
            rfl
          · have hj' : x j ∈ Ioo (0 : ℝ) (1/2) := by simpa [hj] using h j
            linarith [hi.1, hj'.2]
      refine ⟨fun j => if j = i then 3/4 else 1/4, interior_maximal hsub hB ?_⟩
      apply mem_iInter.mpr
      intro j
      change (if j = i then (3/4 : ℝ) else 1/4) ∈
        (if j = i then Ioo (1/2 : ℝ) 1 else Ioo 0 (1/2))
      by_cases hj : j = i <;> norm_num [hj]
  · intro i x
    constructor
    · intro hx
      refine ⟨x i, hx.1 i, ?_⟩
      by_cases hz : x i = 0
      · refine ⟨fun _ => 1, fun _ => by simp, rfl, ?_⟩
        ext j
        change x j = x i * 1
        have hj := hx.2 j
        have hk := (hx.1 j).1
        linarith
      · have hi : 0 < x i := lt_of_le_of_ne (hx.1 i).1 (Ne.symm hz)
        refine ⟨fun j => x j / x i, fun j => ?_, div_self hz, ?_⟩
        · exact ⟨div_nonneg (hx.1 j).1 hi.le, (div_le_one hi).mpr (hx.2 j)⟩
        · ext j
          change x j = x i * (x j / x i)
          field_simp
    · rintro ⟨t, ht, y, hy, hi, rfl⟩
      refine ⟨fun j => ?_, fun j => ?_⟩
      · exact ⟨mul_nonneg ht.1 (hy j).1, mul_le_one₀ ht.2 (hy j).1 (hy j).2⟩
      · change t * y j ≤ t * y i
        exact mul_le_mul_of_nonneg_left (hi ▸ (hy j).2) ht.1
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    exact (not_lt_of_gt (strict_at_interior hij hi)) (strict_at_interior hij.symm hj)
  · intro σ i
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact permute_mem σ hx
    · intro hy
      refine ⟨permute σ.symm y, ?_, ?_⟩
      · simpa using permute_mem σ.symm hy
      · ext j
        simp [permute]
