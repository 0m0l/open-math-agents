import OMAStatements.S_mo_412675

open Set Topology
open scoped ContDiff Interval
open OMA.S_mo_412675

namespace OMA.S_mo_412675

private abbrev Curve := ℝ → Space

private abbrev unitCube := Icc (0 : ℝ) 1

private def loopX (t : ℝ) : ℝ := t * (1 - t)
private def loopY (t : ℝ) : ℝ := loopX t * (2 * t - 1)
private def loop (s : ℝ) (t : ℝ) : Space := (loopX t, s * loopY t, 0)
private def stem (t : ℝ) : Space := (0, 0, t)

private def form (p : Space) : Space →L[ℝ] ℝ :=
  p.1 • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

private noncomputable def coordinateIntegral (f : Curve) := ∫ t in (0 : ℝ)..1, form (f t) (deriv f t)

private lemma loop_derivative (s t : ℝ) :
    HasDerivAt (loop s) (1 - 2 * t, s * (-6 * t^2 + 6 * t - 1), 0) t := by
  unfold loop loopY loopX
  have hx : HasDerivAt (fun u : ℝ => u * (1 - u)) (1 - 2 * t) t := by
    convert (hasDerivAt_id t).mul ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)) using 1
    <;> first | rfl | (simp only [Pi.sub_apply, id_eq]; ring)
  have hy : HasDerivAt (fun u : ℝ => 2 * u - 1) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const 1
  convert hx.prodMk (((hx.mul hy).const_mul s).prodMk (hasDerivAt_const t (0 : ℝ))) using 1
  all_goals first | rfl | (simp only [Prod.mk.injEq, true_and, and_true]; ring)

private lemma stem_derivative (t : ℝ) : HasDerivAt stem (0, 0, 1) t := by
  exact (hasDerivAt_const t (0 : ℝ)).prodMk
    ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t))

private lemma ofLine_integral_eq (w : Space → Space →L[ℝ] ℝ) (f : Curve)
    (hf : Continuous f) :
    curveIntegral w (Path.ofLine hf.continuousOn rfl rfl) =
      ∫ t in (0 : ℝ)..1, w (f t) (deriv f t) := by
  rw [curveIntegral_eq_intervalIntegral_deriv]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro t ht
  let γ := Path.ofLine hf.continuousOn (rfl : f 0 = f 0) (rfl : f 1 = f 1)
  change w (γ.extend t) (deriv γ.extend t) = w (f t) (deriv f t)
  have eq (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) : γ.extend u = f u := by
    rw [Path.extend_apply γ (Ioo_subset_Icc_self hu)]
    rfl
  have e : γ.extend =ᶠ[nhds t] f :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) (fun u hu => eq u hu)
  rw [eq t ht, e.deriv_eq]

private lemma loop_integral (s : ℝ) : coordinateIntegral (loop s) = s / 30 := by
  unfold coordinateIntegral
  simp only [funext (fun t => (loop_derivative s t).deriv)]
  change (∫ t in (0 : ℝ)..1, loopX t * (s * (-6 * t^2 + 6 * t - 1)) + 0) = s / 30
  simp only [add_zero]
  have h (t : ℝ) : HasDerivAt (fun u : ℝ =>
      s * (6 * u^5 / 5 - 3 * u^4 + 7 * u^3 / 3 - u^2 / 2))
      (loopX t * (s * (-6 * t^2 + 6 * t - 1))) t := by
    have h1 := ((hasDerivAt_id t).pow 5).const_mul (6 : ℝ) |>.div_const 5
    have h2 := ((hasDerivAt_id t).pow 4).const_mul (3 : ℝ)
    have h3 := ((hasDerivAt_id t).pow 3).const_mul (7 : ℝ) |>.div_const 3
    have h4 := (hasDerivAt_id t).pow 2 |>.div_const (2 : ℝ)
    convert ((((h1.sub h2).add h3).sub h4).const_mul s) using 1
    <;> first | rfl | (simp only [loopX, id_eq]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)]
  · ring
  · apply Continuous.intervalIntegrable
    unfold loopX
    fun_prop

private lemma stem_integral : coordinateIntegral stem = 1 := by
  unfold coordinateIntegral
  simp only [funext (fun t => (stem_derivative t).deriv)]
  change (∫ _ in (0 : ℝ)..1, (0 : ℝ) * 0 + 1) = 1
  simp

private lemma loop_support : loop 1 '' unitCube = loop (-1) '' unitCube := by
  have refl (t : ℝ) (ht : t ∈ unitCube) : 1 - t ∈ unitCube := by
    exact ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  have flip (s t : ℝ) : loop s (1 - t) = loop (-s) t := by
    simp only [loop, loopX, loopY, Prod.mk.injEq, and_true]
    constructor <;> ring
  ext p
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨1 - t, refl t ht, ?_⟩
    rw [flip]
    norm_num
  · rintro ⟨t, ht, rfl⟩
    exact ⟨1 - t, refl t ht, flip 1 t⟩

private lemma loop_smooth (s : ℝ) : ContDiff ℝ ∞ (loop s) := by
  unfold loop loopY loopX
  fun_prop

private lemma stem_smooth : ContDiff ℝ ∞ stem := by
  unfold stem
  fun_prop

private def restrictCell (f : Curve) (hf : Continuous f) : Cell :=
  (Path.ofLine hf.continuousOn rfl rfl).toContinuousMap

private lemma restrict_smooth (f : Curve) (hf : ContDiff ℝ ∞ f) :
    smoothCell (restrictCell f hf.continuous) :=
  ⟨f, univ, isOpen_univ, subset_univ _, hf.contDiffOn, fun _ => rfl⟩

private lemma restrict_range (f : Curve) (hf : Continuous f) :
    range (restrictCell f hf) = f '' unitCube := by
  ext p
  exact ⟨fun ⟨t, ht⟩ => ⟨t, t.property, ht⟩, fun ⟨t, ht, hp⟩ => ⟨⟨t, ht⟩, hp⟩⟩

private lemma restrict_interior_range (f : Curve) (hf : Continuous f) :
    range (interiorParam (restrictCell f hf)) = f '' Interior := by
  ext p
  exact ⟨fun ⟨t, ht⟩ => ⟨t, t.property, ht⟩, fun ⟨t, ht, hp⟩ => ⟨⟨t, ht⟩, hp⟩⟩

private lemma restrict_deriv (f : Curve) (hf : Continuous f) {t : ℝ} (ht : t ∈ Interior) :
    deriv (asPath (restrictCell f hf)).extend t = deriv f t := by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
  rw [Path.extend_apply _ (Ioo_subset_Icc_self hu)]
  rfl

private lemma loopX_pos {t : ℝ} (ht : t ∈ Interior) : 0 < loopX t :=
  mul_pos ht.1 (sub_pos.mpr ht.2)

private lemma loop_embedding (s : ℝ) (hs : s ≠ 0) :
    IsEmbedding (fun t : Interior => loop s t) := by
  let PositiveFirst := {p : Space // 0 < p.1}
  let lifted : Interior → PositiveFirst := fun t => ⟨loop s t, loopX_pos t.property⟩
  let recover : PositiveFirst → ℝ := fun p => ((p.val.2.1 / (s * p.val.1)) + 1) / 2
  have h_lifted : Continuous lifted :=
    ((loop_smooth s).continuous.comp continuous_subtype_val).subtype_mk _
  have h_recover : Continuous recover := by
    have h_denominator : Continuous (fun p : PositiveFirst => s * p.val.1) := by fun_prop
    have h_numerator : Continuous (fun p : PositiveFirst => p.val.2.1) := by fun_prop
    exact ((h_numerator.div h_denominator
      (fun p => mul_ne_zero hs p.property.ne')).add_const 1).div_const 2
  have h_comp : recover ∘ lifted = (Subtype.val : Interior → ℝ) := by
    funext t
    change (s * loopY t / (s * loopX t) + 1) / 2 = (t : ℝ)
    have h_ne : s * loopX t ≠ 0 := mul_ne_zero hs (loopX_pos t.property).ne'
    rw [loopY, ← mul_assoc, mul_div_cancel_left₀ _ h_ne]
    ring
  have h_emb : IsEmbedding lifted :=
    IsEmbedding.of_comp h_lifted h_recover (h_comp.symm ▸ IsEmbedding.subtypeVal)
  exact IsEmbedding.subtypeVal.comp h_emb

private lemma stem_embedding : IsEmbedding (fun t : Interior => stem t) := by
  have h_stem : Continuous (fun t : Interior => stem t) :=
    stem_smooth.continuous.comp continuous_subtype_val
  exact IsEmbedding.of_comp h_stem (continuous_snd.snd)
    (show IsEmbedding (Subtype.val : Interior → ℝ) from IsEmbedding.subtypeVal)

private lemma loop_embeddedInside (s : ℝ) (hs : s ≠ 0) :
    embeddedInside (restrictCell (loop s) (loop_smooth s).continuous) := by
  refine ⟨loop_embedding s hs, fun t ht => ?_⟩
  rw [restrict_deriv _ _ ht, (loop_derivative s t).deriv]
  intro h
  have hx : 1 - 2 * t = 0 := congrArg Prod.fst h
  have hy : s * (-6 * t^2 + 6 * t - 1) = 0 := congrArg (fun p : Space => p.2.1) h
  have ht' : t = 1 / 2 := by linarith
  rw [ht'] at hy
  norm_num at hy
  exact hs (by linarith)

private lemma stem_embeddedInside : embeddedInside (restrictCell stem stem_smooth.continuous) := by
  refine ⟨stem_embedding, fun t ht => ?_⟩
  rw [restrict_deriv _ _ ht, (stem_derivative t).deriv]
  exact fun h => one_ne_zero (congrArg (fun p : Space => p.2.2) h)

private lemma interiors_disjoint (s : ℝ) : Disjoint (loop s '' Interior) (stem '' Interior) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨u, hu, rfl⟩ ⟨v, _, hv⟩
  exact (loopX_pos hu).ne' (congrArg Prod.fst hv).symm

private lemma closed_intersection (s : ℝ) : loop s '' unitCube ∩ stem '' unitCube = {0} := by
  ext p
  constructor
  · rintro ⟨⟨u, _, rfl⟩, ⟨v, _, hv⟩⟩
    have hv0 : v = 0 := congrArg (fun p : Space => p.2.2) hv
    rw [← hv, hv0]
    rfl
  · rintro (rfl : p = 0)
    exact ⟨⟨1, by norm_num [unitCube], by simp [loop, loopX, loopY]⟩,
      ⟨0, by norm_num [unitCube], rfl⟩⟩

private def loopCell (s : ℝ) : Cell :=
  restrictCell (loop s) (loop_smooth s).continuous

private def stemCell : Cell :=
  restrictCell stem stem_smooth.continuous

private lemma loop_ne_stem (s : ℝ) : loopCell s ≠ stemCell := by
  intro h
  have h_end := congrArg (fun c : Cell => (c (1 : unitInterval)).2.2) h
  change (0 : ℝ) = 1 at h_end
  exact zero_ne_one h_end

private def exampleChain (s : ℝ) : Chain where
  size := 2
  cell := ![loopCell s, stemCell]
  coefficient := fun _ => 1
  distinct := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (loop_ne_stem s h).elim
    · exact (loop_ne_stem s h.symm).elim
    · rfl

private lemma cells_disjoint (s : ℝ) :
    Disjoint (range (interiorParam (loopCell s))) (range (interiorParam stemCell)) := by
  unfold loopCell stemCell
  rw [restrict_interior_range, restrict_interior_range]
  exact interiors_disjoint s

private lemma cells_intersect (s : ℝ) : range (loopCell s) ∩ range stemCell = {0} := by
  unfold loopCell stemCell
  rw [restrict_range, restrict_range]
  exact closed_intersection s

private lemma cells_opposite (s : ℝ) : oppositeFaces (loopCell s) stemCell := by
  intro _
  have ha : facePoint (loopCell s) 1 = 0 := by
    change (if (1 : Fin 2) = 0 then loop s 0 else loop s 1) = 0
    simp [loop, loopX, loopY]
  have hb : facePoint stemCell 0 = 0 := by
    simp [facePoint, stemCell, restrictCell, Path.ofLine, stem]
  exact ⟨1, 0, ha.trans hb.symm, by rw [cells_intersect, ha], by norm_num [faceSign]⟩

private lemma oppositeFaces_symm {a b : Cell} (h : oppositeFaces a b) : oppositeFaces b a := by
  intro h_inter
  obtain ⟨α, β, hface, hset, hsign⟩ := h (inter_comm (range b) (range a) ▸ h_inter)
  refine ⟨β, α, hface.symm, ?_, ?_⟩
  · rw [inter_comm, hset, hface]
  · rw [hsign, neg_neg]

private lemma example_admissible (s : ℝ) (hs : s ≠ 0) : admissible (exampleChain s) := by
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨restrict_smooth _ (loop_smooth s), loop_embeddedInside s hs⟩
    · exact ⟨restrict_smooth _ stem_smooth, stem_embeddedInside⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact ⟨cells_disjoint s, cells_opposite s⟩
    · exact ⟨(cells_disjoint s).symm, oppositeFaces_symm (cells_opposite s)⟩
    · exact (hij rfl).elim

private lemma example_support (s : ℝ) : support (exampleChain s) =
    loop s '' unitCube ∪ stem '' unitCube := by
  have h_union : support (exampleChain s) = range (loopCell s) ∪ range stemCell := by
    ext p
    simp only [support, mem_iUnion, mem_union]
    change (∃ i : Fin 2, p ∈ range (![loopCell s, stemCell] i)) ↔
      p ∈ range (loopCell s) ∨ p ∈ range stemCell
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr hi
    · rintro (ha | hb)
      · exact ⟨0, ha⟩
      · exact ⟨1, hb⟩
  rw [h_union]
  unfold loopCell stemCell
  rw [restrict_range, restrict_range]

private lemma example_support_connected (s : ℝ) : IsConnected (support (exampleChain s)) := by
  rw [example_support]
  apply IsConnected.union
  · rw [closed_intersection]
    exact singleton_nonempty _
  · exact (isConnected_Icc zero_le_one).image _ (loop_smooth s).continuous.continuousOn
  · exact (isConnected_Icc zero_le_one).image _ stem_smooth.continuous.continuousOn

private lemma example_integral (s : ℝ) : chainIntegral form (exampleChain s) = s / 30 + 1 := by
  change (∑ i : Fin 2, (↑(1 : ℤ) : ℝ) *
    curveIntegral form (asPath (![loopCell s, stemCell] i))) = _
  rw [Fin.sum_univ_two]
  simp only [Int.cast_one, one_mul]
  change curveIntegral form (Path.ofLine (loop_smooth s).continuous.continuousOn rfl rfl) +
    curveIntegral form (Path.ofLine stem_smooth.continuous.continuousOn rfl rfl) = _
  rw [ofLine_integral_eq form (loop s) (loop_smooth s).continuous,
    ofLine_integral_eq form stem stem_smooth.continuous]
  change coordinateIntegral (loop s) + coordinateIntegral stem = _
  rw [loop_integral, stem_integral]

private lemma counterexample :
    ∃ s t : Chain, admissible s ∧ admissible t ∧ support s = support t ∧
      IsConnected (support s) ∧ ContDiff ℝ ∞ form ∧
      chainIntegral form s = 31 / 30 ∧ chainIntegral form t = 29 / 30 := by
  refine ⟨exampleChain 1, exampleChain (-1), example_admissible 1 one_ne_zero,
    example_admissible (-1) (neg_ne_zero.mpr one_ne_zero), ?_,
    example_support_connected 1, ?_, ?_, ?_⟩
  · rw [example_support, example_support, loop_support]
  · unfold form
    fun_prop
  · norm_num [example_integral]
  · norm_num [example_integral]

end OMA.S_mo_412675

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_412675.main) := by
  intro h
  obtain ⟨s, t, hs, ht, hsupport, hconn, hform, hfirst, hsecond⟩ := counterexample
  have hsign := h s t form hs ht hsupport hconn hform
  rw [hfirst, hsecond] at hsign
  norm_num at hsign
