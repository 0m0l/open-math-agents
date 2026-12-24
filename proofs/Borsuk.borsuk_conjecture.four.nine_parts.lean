import FormalConjectures.Wikipedia.BorsukConjecture

/-! A nine-part diameter cover of compact sets in `ℝ⁴` via a smallest enclosing ball. -/

open Metric Bornology
open scoped EuclideanGeometry InnerProductSpace

namespace OMA.Borsuk9

private lemma enclosing {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (K : Set E) (hc : IsCompact K) (hK : K.Nontrivial) :
    ∃ c a : E, ∃ r : ℝ, a ∈ K ∧ dist a c = r ∧ (∀ x ∈ K, dist x c ≤ r) ∧ 0 < r ∧ 2 * r ^ 2 < (diam K) ^ 2 := by
  classical
  let D := diam K
  have hd : 0 < D := diam_pos hK hc.isBounded
  let R (c : E) : ℝ := sSup ((fun x => dist x c) '' K)
  have hex (c : E) : ∃ x ∈ K, dist x c = R c := by
    obtain ⟨x, hx, hm⟩ := hc.exists_isMaxOn hK.nonempty (continuous_id.dist continuous_const).continuousOn
    exact ⟨x, hx, le_antisymm (le_csSup ⟨dist x c, by rintro _ ⟨y, hy, rfl⟩; exact hm hy⟩ ⟨x, hx, rfl⟩)
      (csSup_le (hK.nonempty.image _) fun _ ⟨y, hy, h⟩ => h ▸ hm hy)⟩
  have hab (c x : E) (hx : x ∈ K) : dist x c ≤ R c :=
    le_csSup (hc.image (continuous_id.dist continuous_const)).bddAbove ⟨x, hx, rfl⟩
  have hLip (c d : E) : R c ≤ R d + dist c d :=
    let ⟨x, hx, hxr⟩ := hex c
    hxr ▸ (dist_triangle x d c).trans (by rw [dist_comm d c]; gcongr; exact hab d x hx)
  have hR : Continuous R := (LipschitzWith.of_dist_le_mul (K := 1) fun c d => by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]; exact ⟨by linarith [hLip d c, dist_comm d c], by linarith [hLip c d]⟩).continuous
  obtain ⟨a₀, ha₀⟩ := hK.nonempty
  obtain ⟨c, _, hmin⟩ := (isCompact_closedBall a₀ D).exists_isMinOn ⟨a₀, mem_closedBall_self hd.le⟩ hR.continuousOn
  have hmic (d : E) : R c ≤ R d := by
    by_cases H : d ∈ closedBall a₀ D
    · exact hmin H
    · obtain ⟨x, hx, hr⟩ := hex a₀
      have h0 : R a₀ ≤ D := hr ▸ dist_le_diam_of_mem hc.isBounded hx ha₀
      have h1 : D < dist a₀ d := by rw [dist_comm]; exact lt_of_not_ge H
      exact (hmin (mem_closedBall_self hd.le)).trans (h0.trans (h1.le.trans (hab d a₀ ha₀)))
  let r := R c
  obtain ⟨a, ha, har⟩ := hex c
  have hr : 0 < r := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hK
    linarith [dist_pos.2 hxy, dist_triangle x c y, hab c x hx, hab c y hy, dist_comm c y]
  refine ⟨c, a, r, ha, har, hab c, hr, ?_⟩
  by_contra! H
  let A : Set E := K ∩ {x | dist x c = r}
  have hA : IsCompact A := hc.inter_right (isClosed_eq (continuous_id.dist continuous_const) continuous_const)
  have hinner (x y : E) (hx : x ∈ A) (hy : y ∈ A) : 0 ≤ ⟪x - c, y - c⟫_ℝ := by
    have hs : dist x y ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ dist_nonneg (dist_le_diam_of_mem hc.isBounded hx.1 hy.1) 2
    rw [dist_eq_norm, ← sub_sub_sub_cancel_right x y c, norm_sub_sq_real] at hs
    have hx' : ‖x - c‖ = r := by simpa [dist_eq_norm] using hx.2
    have hy' : ‖y - c‖ = r := by simpa [dist_eq_norm] using hy.2
    rw [hx', hy'] at hs; linarith only [hs, H]
  let U (y : A) : Set E := {x | 0 < ⟪x - c, y.1 - c⟫_ℝ}
  obtain ⟨T, hT⟩ := hA.elim_finite_subcover U
    (fun _ => isOpen_lt continuous_const ((continuous_id.sub continuous_const).inner continuous_const))
    fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, by
      have hxc : ‖x - c‖ = r := by simpa [dist_eq_norm] using hx.2
      change 0 < ⟪x - c, x - c⟫_ℝ; rw [real_inner_self_eq_norm_sq, hxc]; positivity⟩
  let v : E := ∑ y ∈ T, (y.1 - c)
  let g (x : E) : ℝ := ⟪x - c, v⟫_ℝ
  have hpos (x : E) (hx : x ∈ A) : 0 < g x := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hT hx); obtain ⟨hiT, hUi⟩ := Set.mem_iUnion.1 hi
    dsimp [g, v]; rw [inner_sum]; exact Finset.sum_pos' (fun y _ => hinner x y.1 hx y.2) ⟨i, hiT, hUi⟩
  have hg : Continuous g := (continuous_id.sub continuous_const).inner continuous_const
  obtain ⟨z, hz, hzn⟩ := hA.exists_isMinOn ⟨a, ha, har⟩ hg.continuousOn
  let μ := g z / 2
  have hμ : 0 < μ := by dsimp [μ]; linarith [hpos z hz]
  let L := K ∩ {x | g x ≤ μ}
  have hless (x : E) (hx : x ∈ L) : dist x c < r := (hab c x hx.1).lt_of_ne fun he => by
    have hz' : g z ≤ g x := hzn ⟨hx.1, he⟩
    have hm : g x ≤ μ := hx.2
    dsimp [μ] at hm hμ; linarith only [hm, hμ, hz']
  obtain ⟨r', hr', hlow⟩ : ∃ r' : ℝ, r' < r ∧ ∀ x ∈ L, dist x c ≤ r' := by
    by_cases hne : L.Nonempty
    · obtain ⟨w, hw, hwmax⟩ := (hc.inter_right (isClosed_le hg continuous_const)).exists_isMaxOn hne
        (continuous_id.dist continuous_const).continuousOn
      exact ⟨dist w c, hless w hw, fun _ hx => hwmax hx⟩
    · exact ⟨0, hr, fun x hx => (hne ⟨x, hx⟩).elim⟩
  let ε := min ((r - r') / (‖v‖ + 1)) (μ / (‖v‖ ^ 2 + 1)) / 2
  have hε : 0 < ε := div_pos (lt_min (by positivity) (by positivity)) (by norm_num)
  have hε₁ : ε * (‖v‖ + 1) < r - r' := (lt_div_iff₀ (by positivity)).1 <| by
    have := min_le_left ((r - r') / (‖v‖ + 1)) (μ / (‖v‖ ^ 2 + 1)); dsimp [ε] at *; linarith
  have hε₂ : ε * (‖v‖ ^ 2 + 1) < μ := (lt_div_iff₀ (by positivity)).1 <| by
    have := min_le_right ((r - r') / (‖v‖ + 1)) (μ / (‖v‖ ^ 2 + 1)); dsimp [ε] at *; linarith
  let d : E := c + ε • v
  obtain ⟨w, hw, hw'⟩ := hex d
  refine (not_lt_of_ge (hmic d)) (hw' ▸ ?_)
  by_cases hlo : g w ≤ μ
  · have hnorm : dist c d = ε * ‖v‖ := by
      rw [dist_comm, dist_eq_norm]; dsimp [d]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    linarith only [dist_triangle w c d, hlow w ⟨hw, hlo⟩, hnorm, hε₁, hε]
  · have hx2 := pow_le_pow_left₀ dist_nonneg (hab c w hw) 2
    have hsq : dist w d ^ 2 = dist w c ^ 2 - 2 * ε * g w + ε ^ 2 * ‖v‖ ^ 2 := by
      simp only [dist_eq_norm, d, sub_add_eq_sub_sub, norm_sub_sq_real (w - c),
        inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hε]; dsimp [g]; ring
    exact lt_of_pow_lt_pow_left₀ 2 hr.le <| by
      nlinarith only [hsq, hx2, mul_lt_mul_of_pos_left (lt_of_not_ge hlo) hε,
        mul_lt_mul_of_pos_left hε₂ hε, mul_pos hε hμ, sq_nonneg ε]

private lemma compact_diam_lt {E : Type*} [MetricSpace E] {S K : Set E}
    (hc : IsCompact S) (hK : IsBounded K) (hnt : K.Nontrivial)
    (hlt : ∀ x ∈ S, ∀ y ∈ S, dist x y < diam K) : ediam S < ediam K := by
  rcases S.eq_empty_or_nonempty with h | hn
  · simpa [h] using ediam_pos_iff.2 hnt
  obtain ⟨p, hp, hm⟩ := (hc.prod hc).exists_isMaxOn (hn.prod hn) (continuous_fst.dist continuous_snd).continuousOn
  refine (ediam_le fun x hx y hy => by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (hm (show (x, y) ∈ S ×ˢ S from ⟨hx, hy⟩))).trans_lt ?_
  rw [← ENNReal.ofReal_toReal hK.ediam_ne_top]
  exact (ENNReal.ofReal_lt_ofReal_iff (diam_pos hnt hK)).2 (hlt _ hp.1 _ hp.2)

private lemma nine_cover (K : Set (ℝ^4)) (hc : IsCompact K) (hK : K.Nontrivial) :
    Borsuk.HasBorsukCover 9 K := by
  classical
  obtain ⟨c, a, r, ha, har, hball, hr, hsmall⟩ := enclosing K hc hK
  let D := diam K; let E := ℝ^4; let u : E := r⁻¹ • (a - c); let n := Fin.last 3
  have ha' : ‖a - c‖ = r := by simpa only [dist_eq_norm] using har
  have hunit : ‖u‖ = 1 := by simp [u, norm_smul, Real.norm_eq_abs, abs_of_pos hr, ha', hr.ne']
  have horth : Orthonormal ℝ (({n} : Set (Fin 4)).domRestrict (fun _ : Fin 4 => u)) := by
    rw [orthonormal_iff_ite]; intro i j
    have he : i = j := Subtype.ext (i.2.trans j.2.symm)
    simp [he, Set.domRestrict, hunit]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
    (show Module.finrank ℝ E = Fintype.card (Fin 4) by simp [E])
  have hcontact : a - c = r • b n := by
    rw [hb n (Set.mem_singleton _)]; change a - c = r • (r⁻¹ • (a - c)); simp [smul_smul, hr.ne']
  let f (i : Fin 4) (x : E) : ℝ := b.repr (x - c) i
  let t := f n
  have hcont (i : Fin 4) : Continuous (f i) :=
    (PiLp.continuous_apply 2 _ i).comp (b.repr.continuous.comp (continuous_id.sub continuous_const))
  have hnorm (x : E) (hx : x ∈ K) : ‖x - c‖ ^ 2 ≤ r ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (by simpa only [dist_eq_norm] using hball x hx) 2
  have hda (x : E) : dist x a ^ 2 = ‖x - c‖ ^ 2 - 2 * r * t x + r ^ 2 := by
    have hin : ⟪x - c, a - c⟫_ℝ = r * t x := by
      rw [hcontact, inner_smul_right, real_inner_comm (b n) (x - c), ← b.repr_apply_apply]
    rw [dist_eq_norm, ← sub_sub_sub_cancel_right x a c, norm_sub_sq_real, hin, ha']; ring
  let U : Option (Fin 3 → Bool) → Set E
    | none => K ∩ {x | 3 * r / 4 ≤ t x}
    | some σ => K ∩ ({x | t x ≤ 3 * r / 4} ∩ ⋂ i : Fin 3, {x | if σ i then 0 ≤ f i.castSucc x else f i.castSucc x ≤ 0})
  let e : Option (Fin 3 → Bool) ≃ Fin 9 := Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun i => U (e.symm i), fun x hx => ?_, fun i => ?_⟩
  · by_cases ht : 3 * r / 4 ≤ t x
    · exact Set.mem_iUnion.2 ⟨e none, by simpa only [e.symm_apply_apply] using (show x ∈ U none from ⟨hx, ht⟩)⟩
    · let σ (i : Fin 3) : Bool := decide (0 ≤ f i.castSucc x)
      refine Set.mem_iUnion.2 ⟨e (some σ), ?_⟩
      rw [e.symm_apply_apply]
      refine ⟨hx, le_of_not_ge ht, Set.mem_iInter.2 fun i => ?_⟩
      change if σ i then 0 ≤ f i.castSucc x else f i.castSucc x ≤ 0
      dsimp [σ]; by_cases hi : 0 ≤ f i.castSucc x <;> simp [hi, le_of_not_ge]
  · suffices hU : ∀ o, ediam (U o) < ediam K from hU (e.symm i)
    intro o
    have hcomp : IsCompact (U o) := by
      rcases o with _ | σ
      · exact hc.inter_right (isClosed_le continuous_const (hcont n))
      · refine hc.inter_right ((isClosed_le (hcont n) continuous_const).inter (isClosed_iInter fun j => ?_))
        cases h : σ j
        · simpa only [h, Bool.false_eq_true, ↓reduceIte] using isClosed_le (hcont j.castSucc) (continuous_const (y := (0 : ℝ)))
        · simpa only [h, ↓reduceIte] using isClosed_le (continuous_const (y := (0 : ℝ))) (hcont j.castSucc)
    have hlt : ∀ x ∈ U o, ∀ y ∈ U o, dist x y < D := by
      rcases o with _ | σ
      · intro x hx y hy
        have hxa : dist x a ^ 2 ≤ r ^ 2 / 2 := by rw [hda]; nlinarith only [hnorm x hx.1, mul_le_mul_of_nonneg_left hx.2 hr.le]
        have hya : dist y a ^ 2 ≤ r ^ 2 / 2 := by rw [hda]; nlinarith only [hnorm y hy.1, mul_le_mul_of_nonneg_left hy.2 hr.le]
        exact (dist_triangle_right x y a).trans_lt
          (lt_of_pow_lt_pow_left₀ 2 diam_nonneg (by nlinarith only [hxa, hya, sq_nonneg (dist x a - dist y a), hsmall]))
      · intro x hx y hy
        have hsign (j : Fin 3) : 0 ≤ f j.castSucc x * f j.castSucc y := by
          have hxj : if σ j then 0 ≤ f j.castSucc x else f j.castSucc x ≤ 0 := Set.mem_iInter.1 hx.2.2 j
          have hyj : if σ j then 0 ≤ f j.castSucc y else f j.castSucc y ≤ 0 := Set.mem_iInter.1 hy.2.2 j
          cases h : σ j
          · exact mul_nonneg_of_nonpos_of_nonpos (by simpa [h] using hxj) (by simpa [h] using hyj)
          · exact mul_nonneg (by simpa [h] using hxj) (by simpa [h] using hyj)
        have hinner : t x * t y ≤ ⟪x - c, y - c⟫_ℝ := by
          have hsum : (∑ j : Fin 4, f j x * f j y) = ⟪x - c, y - c⟫_ℝ := by
            simpa only [f, b.repr_apply_apply, real_inner_comm (b _) (x - c)] using b.sum_inner_mul_inner (x - c) (y - c)
          rw [Fin.sum_univ_castSucc] at hsum; rw [← hsum]
          exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => hsign j)
        have hxy : dist x y ^ 2 ≤ ‖x - c‖ ^ 2 + ‖y - c‖ ^ 2 - 2 * t x * t y := by
          rw [dist_eq_norm, ← sub_sub_sub_cancel_right x y c, norm_sub_sq_real]; nlinarith only [hinner]
        refine lt_of_pow_lt_pow_left₀ 2 (diam_nonneg (s := K)) ?_
        by_cases h : 0 ≤ t x * t y
        · nlinarith only [hxy, hsmall, hnorm x hx.1, hnorm y hy.1, h]
        · by_cases hxneg : t x < 0
          · have hb := pow_le_pow_left₀ dist_nonneg (dist_le_diam_of_mem hc.isBounded hx.1 ha) 2
            have hty : t y ≤ 3 * r / 4 := hy.2.1
            rw [hda] at hb; nlinarith only [hxy, hb, hnorm y hy.1, mul_neg_of_neg_of_pos hxneg (show 0 < r - t y by linarith)]
          · have hyneg : t y < 0 := by_contra fun hn => h (mul_nonneg (le_of_not_gt hxneg) (not_lt.1 hn))
            have hb := pow_le_pow_left₀ dist_nonneg (dist_le_diam_of_mem hc.isBounded hy.1 ha) 2
            have htx : t x ≤ 3 * r / 4 := hx.2.1
            rw [hda] at hb; nlinarith only [hxy, hb, hnorm x hx.1, mul_neg_of_neg_of_pos hyneg (show 0 < r - t x by linarith)]
    exact compact_diam_lt hcomp hc.isBounded hK hlt

end OMA.Borsuk9

theorem OMA.solution : type_of% @Borsuk.borsuk_conjecture.four.nine_parts := fun s hs hnt => by
  obtain ⟨c, hcover, hlt⟩ := OMA.Borsuk9.nine_cover (closure s)
    (isCompact_iff_isClosed_bounded.2 ⟨isClosed_closure, hs.closure⟩) (hnt.mono subset_closure)
  exact ⟨c, subset_closure.trans hcover, by simpa only [ediam_closure] using hlt⟩
