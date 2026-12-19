import OMAStatements.S_mo_231625

namespace OMA.S_mo_231625

open Set
open scoped NNReal BoundedContinuousFunction

private def triangle : Set (ℝ × ℝ) :=
  {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1}

private theorem triangle_compact : IsCompact triangle := by
  apply (isCompact_Icc.prod isCompact_Icc : IsCompact
    (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).of_isClosed_subset
  · exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  · intro z hz
    rcases hz with ⟨hx, hy, hxy⟩
    exact ⟨⟨hx, by linarith⟩, ⟨hy, by linarith⟩⟩

private def inside (z : ℝ × ℝ) : Prop :=
  0 < z.1 ∧ 0 < z.2 ∧ z.1 + z.2 < 1

private noncomputable def planeMap (i : Fin 5) (z : ℝ × ℝ) : ℝ × ℝ :=
  match i.val with
  | 0 => (z.1 / 4 + z.2 / 2, z.1 / 4)
  | 1 => (z.2 / 4, z.2 / 4 + z.1 / 2)
  | 2 => (1 / 2 + z.1 / 2, z.2 / 2)
  | 3 => (z.1 / 2, 1 / 2 + z.2 / 2)
  | _ => (1 / 2 - z.1 / 2, 1 / 2 - z.2 / 2)

private theorem map_triangle (i : Fin 5) (z : triangle) : planeMap i z.val ∈ triangle := by
  obtain ⟨hx, hy, hsum⟩ := z.property
  fin_cases i <;> change 0 ≤ (planeMap _ z.val).1 ∧
    0 ≤ (planeMap _ z.val).2 ∧ (planeMap _ z.val).1 + (planeMap _ z.val).2 ≤ 1 <;>
    norm_num [planeMap] <;> exact ⟨by linarith, by linarith, by linarith⟩

private noncomputable def triMap (i : Fin 5) (z : triangle) : triangle :=
  ⟨planeMap i z.val, map_triangle i z⟩

private theorem map_inside (i : Fin 5) {z : triangle} (hz : inside z.val) :
    inside (triMap i z).val := by
  obtain ⟨hx, hy, hsum⟩ := hz
  fin_cases i <;> norm_num [triMap, planeMap, inside] <;>
    exact ⟨by linarith, by linarith, by linarith⟩

private theorem tri_injective (i : Fin 5) : Function.Injective (triMap i) := by
  intro a b h
  have h₁ := congrArg (fun z : triangle => z.val.1) h
  have h₂ := congrArg (fun z : triangle => z.val.2) h
  apply Subtype.ext
  apply Prod.ext
  · fin_cases i <;> norm_num [triMap, planeMap] at h₁ h₂ <;> linarith
  · fin_cases i <;> norm_num [triMap, planeMap] at h₁ h₂ <;> linarith

private theorem tri_lipschitz (i : Fin 5) : LipschitzWith (3 / 4) (triMap i) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro a b
  let D := max |a.val.1 - b.val.1| |a.val.2 - b.val.2|
  have h₁ : |a.val.1 - b.val.1| ≤ D := le_max_left _ _
  have h₂ : |a.val.2 - b.val.2| ≤ D := le_max_right _ _
  obtain ⟨h₁l, h₁u⟩ := abs_le.mp h₁
  obtain ⟨h₂l, h₂u⟩ := abs_le.mp h₂
  have hD : 0 ≤ D := (abs_nonneg _).trans h₁
  change dist (planeMap i a.val) (planeMap i b.val) ≤ ((3 / 4 : ℝ≥0) : ℝ) * D
  fin_cases i <;>
    norm_num [planeMap, Prod.dist_eq, Real.dist_eq, max_le_iff, abs_le] <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem tri_cover (z : triangle) : ∃ i y, triMap i y = z := by
  obtain ⟨hx, hy, hz⟩ := z.property
  by_cases hsum : z.val.1 + z.val.2 ≤ 1 / 2
  · by_cases hxy : z.val.2 ≤ z.val.1
    · refine ⟨0, ⟨(4 * z.val.2, 2 * (z.val.1 - z.val.2)), ?_⟩, ?_⟩
      · exact ⟨by linarith, by linarith, by linarith⟩
      · apply Subtype.ext
        apply Prod.ext <;> norm_num [triMap, planeMap]
    · refine ⟨1, ⟨(2 * (z.val.2 - z.val.1), 4 * z.val.1), ?_⟩, ?_⟩
      · exact ⟨by linarith, by linarith, by linarith⟩
      · apply Subtype.ext
        apply Prod.ext <;> norm_num [triMap, planeMap]
  · by_cases ha : 1 / 2 ≤ z.val.1
    · refine ⟨2, ⟨(2 * z.val.1 - 1, 2 * z.val.2), ?_⟩, ?_⟩
      · exact ⟨by linarith, by linarith, by linarith⟩
      · apply Subtype.ext
        apply Prod.ext <;> (norm_num [triMap, planeMap] <;> ring)
    · by_cases hb : 1 / 2 ≤ z.val.2
      · refine ⟨3, ⟨(2 * z.val.1, 2 * z.val.2 - 1), ?_⟩, ?_⟩
        · exact ⟨by linarith, by linarith, by linarith⟩
        · apply Subtype.ext
          apply Prod.ext <;> (norm_num [triMap, planeMap] <;> ring)
      · refine ⟨4, ⟨(1 - 2 * z.val.1, 1 - 2 * z.val.2), ?_⟩, ?_⟩
        · exact ⟨by linarith, by linarith, by linarith⟩
        · apply Subtype.ext
          apply Prod.ext <;> (norm_num [triMap, planeMap] <;> ring)

private theorem first_letter {i j : Fin 5} {a b : triangle} (ha : inside a.val)
    (h : triMap i a = triMap j b) : i = j := by
  obtain ⟨hax, hay, hab⟩ := ha
  obtain ⟨hbx, hby, hbb⟩ := b.property
  have h₁ := congrArg (fun z : triangle => z.val.1) h
  have h₂ := congrArg (fun z : triangle => z.val.2) h
  fin_cases i <;> fin_cases j <;> norm_num [triMap, planeMap] at h₁ h₂ ⊢ <;>
    linarith

private theorem word_inside (w : List (Fin 5)) {z : triangle} (hz : inside z.val) :
    inside (wordMap triMap w z).val := by
  induction w with
  | nil => exact hz
  | cons i w ih => exact map_inside i ih

private theorem word_unique (w v : List (Fin 5)) (hl : v.length = w.length)
    {a b : triangle} (ha : inside a.val) (h : wordMap triMap w a = wordMap triMap v b) :
    v = w := by
  induction w generalizing v with
  | nil => simpa using hl
  | cons i w ih =>
    cases v with
    | nil => simp at hl
    | cons j v =>
      have h' : triMap i (wordMap triMap w a) = triMap j (wordMap triMap v b) := h
      have hij : i = j := first_letter (word_inside w ha) h'
      subst j
      have htail : v.length = w.length := by simpa using hl
      exact congrArg (List.cons i) (ih v htail (tri_injective i h'))

private abbrev Stream := ℕ → Fin 5

private theorem coding {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    (F : Fin 5 → X → X) (hL : ∀ i, LipschitzWith (3 / 4) (F i))
    (hCover : ∀ x, ∃ i y, F i y = x) :
    ∃ π : Stream → X, Continuous π ∧ Function.Surjective π ∧
      ∀ i s, π (prepend i s) = F i (π s) := by
  let step (g : Stream →ᵇ X) : Stream →ᵇ X :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun s => F (s 0) (g (fun n => s (n + 1))), by
        have hF : Continuous (fun p : Fin 5 × X => F p.1 p.2) :=
          continuous_prod_of_discrete_left.2 (fun i => (hL i).continuous)
        have hTail : Continuous (fun (s : Stream) (n : ℕ) => s (n + 1)) :=
          continuous_pi fun n => continuous_apply (n + 1)
        have hPair : Continuous (fun s : Stream => (s 0, g (fun n => s (n + 1)))) :=
          (continuous_apply 0).prodMk (g.continuous.comp hTail)
        exact hF.comp hPair⟩
  have hstep : ContractingWith (3 / 4) step := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.2 fun g h => ?_⟩
    apply BoundedContinuousFunction.dist_le_iff_of_nonempty.2
    intro s
    exact ((hL (s 0)).dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left (BoundedContinuousFunction.dist_coe_le_dist _)
        (by positivity))
  let _ : Nonempty (Stream →ᵇ X) :=
    ⟨BoundedContinuousFunction.const Stream (Classical.choice ‹Nonempty X›)⟩
  let g := hstep.fixedPoint step
  have hfixed : step g = g := hstep.fixedPoint_isFixedPt
  have hpre (i : Fin 5) (s : Stream) : g (prepend i s) = F i (g s) :=
    (congrArg (fun f : Stream →ᵇ X => f (prepend i s)) hfixed).symm
  refine ⟨g, g.continuous, ?_, hpre⟩
  let R := range g
  have hR : IsCompact R := isCompact_range g.continuous
  have hne : R.Nonempty := range_nonempty g
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty : (univ : Set X).Nonempty)
    (Metric.continuous_infDist_pt R).continuousOn
  obtain ⟨i, y, hy⟩ := hCover x
  have hymax : Metric.infDist y R ≤ Metric.infDist x R := hx (mem_univ y)
  have hclose : Metric.infDist x R / (3 / 4) ≤ Metric.infDist y R := by
    apply (Metric.le_infDist hne).2
    rintro z ⟨s, rfl⟩
    have hz : F i (g s) ∈ R := ⟨prepend i s, hpre i s⟩
    have hle := (Metric.infDist_le_dist_of_mem (x := x) hz).trans
      (hy ▸ (hL i).dist_le_mul y (g s))
    norm_num at hle
    linarith
  have hxzero : Metric.infDist x R = 0 := by
    have hn : 0 ≤ Metric.infDist x R := Metric.infDist_nonneg
    linarith
  intro z
  have hzmax : Metric.infDist z R ≤ Metric.infDist x R := hx (mem_univ z)
  have hzzero : Metric.infDist z R = 0 := by
    have hn : 0 ≤ Metric.infDist z R := Metric.infDist_nonneg
    linarith
  exact (hR.isClosed.mem_iff_infDist_zero hne).2 hzzero

private theorem example_exists : type_of% @OMA.S_mo_231625.main := by
  let _ : CompactSpace triangle := isCompact_iff_compactSpace.1 triangle_compact
  let origin : triangle := ⟨(0, 0), by norm_num [triangle]⟩
  let _ : Nonempty triangle := ⟨origin⟩
  obtain ⟨π, hπc, hπs, hπpre⟩ := coding triMap tri_lipschitz tri_cover
  refine ⟨triangle, 5, triMap, π, triangle_compact, ?_, hπc, hπs, hπpre, ?_, ?_⟩
  · intro i
    have hc : ContractingWith (3 / 4) (triMap i) := ⟨by norm_num, tri_lipschitz i⟩
    exact ⟨(tri_lipschitz i).continuous, tri_injective i,
      hc.fixedPoint (triMap i), hc.fixedPoint_isFixedPt, fun _ h => hc.fixedPoint_unique h⟩
  · intro w
    let a : triangle := ⟨(1 / 4, 1 / 4), by norm_num [triangle]⟩
    have ha : inside a.val := by norm_num [a, inside]
    refine ⟨wordMap triMap w a, ⟨a, rfl⟩, ?_⟩
    rintro v hlen hne ⟨b, hb⟩
    exact hne (word_unique w v hlen ha hb.symm)
  · have h₀ : triMap 0 origin = origin := by
      apply Subtype.ext
      norm_num [origin, triMap, planeMap]
    have h₁ : triMap 1 origin = origin := by
      apply Subtype.ext
      norm_num [origin, triMap, planeMap]
    exact ⟨0, 1, 0, origin, by decide, ⟨origin, h₀⟩, ⟨origin, h₁⟩, h₀⟩

end OMA.S_mo_231625

theorem OMA.solution : type_of% @OMA.S_mo_231625.main := OMA.S_mo_231625.example_exists
