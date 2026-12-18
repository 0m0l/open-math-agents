import OMAStatements.S_mo_437679

namespace OMA.S_mo_437679

open Set Metric Topology CategoryTheory CategoryTheory.Limits Simplicial Opposite
open scoped MonoidalCategory

universe u

private abbrev Δt (n : ℕ) := stdSimplex ℝ (Fin (n + 1))

private def topBd (n : ℕ) : Set (Δt n) :=
  {t | ∃ i, t i = 0}

private lemma topBd_eq (n : ℕ) :
    topBd n = ⋃ i : Fin (n + 1), Set.ofPred (fun t : Δt n => t i = 0) := by
  ext t
  simp [topBd, Set.mem_ofPred_eq]

private lemma topBd_closed (n : ℕ) : IsClosed (topBd n) := by
  rw [topBd_eq]
  apply isClosed_iUnion_of_finite
  intro i
  exact isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const

private lemma pos_off_topBd {n : ℕ} {t : Δt n} (ht : t ∉ topBd n) (i : Fin (n + 1)) :
    0 < t i :=
  lt_of_le_of_ne (stdSimplex.zero_le _ _) (fun h => ht ⟨i, h.symm⟩)

/-- Extend a boundary map and shrink the extension strictly on the simplex interior. -/
private lemma extend_disk {n d : ℕ} (f : C(topBd n, Fin d → ℝ))
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∃ g : C(Δt n, Fin d → ℝ), (∀ x : topBd n, g x = f x) ∧
      (∀ t, ‖g t‖ ≤ 1) ∧ ∀ t ∉ topBd n, ‖g t‖ < 1 := by
  obtain ⟨F, hF⟩ := f.exists_restrict_eq (topBd_closed n)
  let k (t : Δt n) : ℝ := max 1 ‖F t‖ + ∏ i, t i
  have hk (t : Δt n) : 0 < k t := by
    have hp : 0 ≤ ∏ i, t i := Finset.prod_nonneg fun i _ => stdSimplex.zero_le _ _
    have hm : 1 ≤ max 1 ‖F t‖ := le_max_left _ _
    dsimp [k]
    linarith
  have hkc : Continuous k := by
    unfold k
    exact (continuous_const.max F.continuous.norm).add
      (continuous_finsetProd _ fun i _ => (continuous_apply i).comp continuous_subtype_val)
  let G : C(Δt n, Fin d → ℝ) :=
    ⟨fun t => (k t)⁻¹ • F t, (hkc.inv₀ fun t => (hk t).ne').smul F.continuous⟩
  have hnorm (t : Δt n) : ‖G t‖ = ‖F t‖ / k t := by
    change ‖(k t)⁻¹ • F t‖ = _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hk t).le), div_eq_mul_inv, mul_comm]
  refine ⟨G, ?_, ?_, ?_⟩
  · intro x
    have hx : F x = f x := DFunLike.congr_fun hF x
    obtain ⟨i, hi⟩ := x.property
    have hp : (∏ j, (x : Δt n) j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hi
    have hkx : k x = 1 := by simp [k, hp, hx, max_eq_left (hf x)]
    change (k x)⁻¹ • F x = f x
    simp [hkx, hx]
  · intro t
    rw [hnorm, div_le_one (hk t)]
    exact (le_max_right _ _).trans (le_add_of_nonneg_right
      (Finset.prod_nonneg fun i _ => stdSimplex.zero_le _ _))
  · intro t ht
    rw [hnorm, div_lt_one (hk t)]
    exact (le_max_right _ _).trans_lt (lt_add_of_pos_right _
      (Finset.prod_pos fun i _ => pos_off_topBd ht i))

private lemma stratum_subset {X : Type u} [TopologicalSpace X]
    [CWComplex (Set.univ : Set X)] (s : Cell X) : stratum s ⊆ s.1 :=
  s.property.choose_spec ▸ CWComplex.openCell_subset_closedCell _ _

private lemma extend_cell {X : Type u} [TopologicalSpace X] [T2Space X]
    [CWComplex (Set.univ : Set X)] (hreg : Regular X) {n : ℕ} (s : Cell X)
    (f : C(topBd n, X)) (hf : ∀ t, f t ∈ s.1) :
    ∃ g : C(Δt n, X), (∀ t : topBd n, g t = f t) ∧
      ∀ t ∉ topBd n, g t ∈ stratum s := by
  let c := s.property.choose
  let B : Set (Fin c.1 → ℝ) := closedBall 0 1
  let χ : C(B, X) := ⟨fun x => RelCWComplex.map c.1 c.2 x,
    continuousOn_iff_continuous_domRestrict.mp (RelCWComplex.continuousOn c.1 c.2)⟩
  have hχ : Function.Injective χ := fun x y h => Subtype.ext (hreg c x.2 y.2 h)
  have hr : Set.range χ = s.1 := by
    rw [← s.property.choose_spec]
    exact Set.range_domRestrict _ _
  let : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Fin c.1 → ℝ) 1)
  let e := (χ.continuous.isClosedEmbedding hχ).isEmbedding.toHomeomorph
  let F : C(topBd n, Fin c.1 → ℝ) := ⟨fun x => e.symm ⟨f x, hr.symm ▸ hf x⟩,
    continuous_subtype_val.comp (e.symm.continuous.comp (f.continuous.subtype_mk _))⟩
  have hF (x : topBd n) : ‖F x‖ ≤ 1 :=
    mem_closedBall_zero_iff.mp (e.symm ⟨f x, hr.symm ▸ hf x⟩).property
  obtain ⟨g, heq, hb, hi⟩ := extend_disk F hF
  let G : C(Δt n, B) := ⟨fun t => ⟨g t, mem_closedBall_zero_iff.mpr (hb t)⟩,
    g.continuous.subtype_mk _⟩
  refine ⟨χ.comp G, ?_, ?_⟩
  · intro t
    have h : G t = e.symm ⟨f t, hr.symm ▸ hf t⟩ := Subtype.ext (heq t)
    change χ (G t) = f t
    rw [h]
    exact congrArg Subtype.val (e.apply_symm_apply _)
  · intro t ht
    exact ⟨g t, mem_ball_zero_iff.mpr (hi t ht), rfl⟩

set_option maxHeartbeats 400000 in
private lemma map_positive_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (g : ι → κ) (t : stdSimplex ℝ ι) (j : κ) :
    0 < stdSimplex.map g t j ↔ ∃ i, g i = j ∧ 0 < t i := by
  classical
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  rw [Finset.sum_pos_iff_of_nonneg (fun i _ => stdSimplex.zero_le t i)]
  simp

private abbrev faceSet {n : ℕ} (i : Fin (n + 2)) : Set (Δt (n + 1)) :=
  {t | t i = 0}

private def cutFace {n : ℕ} {i : Fin (n + 2)} (t : faceSet i) : Δt n :=
  ⟨fun j => t.1 (i.succAbove j), fun j => stdSimplex.zero_le _ _, by
    have h := stdSimplex.sum_eq_one t.1
    rwa [Fin.sum_univ_succAbove _ i, t.2, zero_add] at h⟩

private lemma continuous_cutFace {n : ℕ} (i : Fin (n + 2)) :
    Continuous (cutFace (i := i)) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun j => (continuous_apply (i.succAbove j)).comp
    (continuous_subtype_val.comp continuous_subtype_val)

private lemma face_map_zero {n : ℕ} (i : Fin (n + 2)) (t : Δt n) :
    stdSimplex.map i.succAbove t i = 0 := by
  simp [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Fin.succAbove_ne]

private lemma face_map_coord {n : ℕ} (i : Fin (n + 2)) (t : Δt n) (j : Fin (n + 1)) :
    stdSimplex.map i.succAbove t (i.succAbove j) = t j := by
  classical
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  have h : (Finset.univ.filter fun x => i.succAbove x = i.succAbove j) = {j} := by
    ext x
    simp
  rw [h, Finset.sum_singleton]

private lemma map_cutFace {n : ℕ} (i : Fin (n + 2)) (t : faceSet i) :
    stdSimplex.map i.succAbove (cutFace t) = t.1 := by
  apply stdSimplex.ext
  funext j
  by_cases hj : j = i
  · subst j
    exact (face_map_zero i _).trans t.2.symm
  · obtain ⟨j, rfl⟩ : j ∈ Set.range i.succAbove := by simpa using hj
    rw [face_map_coord]
    rfl

private lemma face_map_injective {n : ℕ} (i : Fin (n + 2)) :
    Function.Injective (stdSimplex.map (S := ℝ) i.succAbove) := by
  intro a b hab
  apply stdSimplex.ext
  funext j
  have h := congrArg (fun t : Δt (n + 1) => t (i.succAbove j)) hab
  simpa only [face_map_coord] using h

private lemma face_overlap {X : Type u} {n : ℕ} (F : Fin (n + 2) → Δt n → X)
    (compat : ∀ {m : ℕ} {i j : Fin (n + 2)} (g h : ⦋m⦌ ⟶ ⦋n⦌),
      g ≫ SimplexCategory.δ i = h ≫ SimplexCategory.δ j →
      ∀ t : Δt m, F i (stdSimplex.map g.toOrderHom t) = F j (stdSimplex.map h.toOrderHom t))
    (t : Δt (n + 1)) (i j : Fin (n + 2)) (hi : t i = 0) (hj : t j = 0) :
    F i (cutFace ⟨t, hi⟩) = F j (cutFace ⟨t, hj⟩) := by
  classical
  by_cases hij : j = i
  · subst j
    rfl
  obtain ⟨k, rfl⟩ : j ∈ Set.range i.succAbove := by simpa using hij
  cases n with
  | zero =>
      have hk : cutFace ⟨t, hi⟩ k = 0 := hj
      have hs := stdSimplex.sum_eq_one (cutFace ⟨t, hi⟩)
      have h0 : (0 : Fin 1) = k := Subsingleton.elim _ _
      rw [Fin.sum_univ_one, h0, hk] at hs
      exact (zero_ne_one hs).elim
  | succ n =>
      let l := k.predAbove i
      let a : Δt (n + 1) := cutFace ⟨t, hi⟩
      let b : Δt (n + 1) := cutFace ⟨t, hj⟩
      let w : Δt n := cutFace (i := k) ⟨a, hj⟩
      have ha : stdSimplex.map k.succAbove w = a := map_cutFace k _
      have hδ : SimplexCategory.δ k ≫ SimplexCategory.δ i =
          SimplexCategory.δ l ≫ SimplexCategory.δ (i.succAbove k) := by
        ext x : 3
        exact (Fin.succAbove_succAbove_succAbove_predAbove i k x).symm
      have hb : stdSimplex.map l.succAbove w = b := by
        apply face_map_injective (i.succAbove k)
        rw [map_cutFace (i.succAbove k) ⟨t, hj⟩, ← map_cutFace i ⟨t, hi⟩]
        change stdSimplex.map (i.succAbove k).succAbove (stdSimplex.map l.succAbove w) =
          stdSimplex.map i.succAbove a
        rw [← ha, stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
        congr 1
        funext x
        exact Fin.succAbove_succAbove_succAbove_predAbove i k x
      change F i a = F (i.succAbove k) b
      rw [← ha, ← hb]
      exact compat (SimplexCategory.δ k) (SimplexCategory.δ l) hδ w

/-- The closed geometric faces glue the compatible simplex maps. -/
private lemma boundary_glue {X : Type u} [TopologicalSpace X] {n : ℕ}
    (F : Fin (n + 2) → C(Δt n, X))
    (compat : ∀ {m : ℕ} {i j : Fin (n + 2)} (g h : ⦋m⦌ ⟶ ⦋n⦌),
      g ≫ SimplexCategory.δ i = h ≫ SimplexCategory.δ j →
      ∀ t : Δt m, F i (stdSimplex.map g.toOrderHom t) = F j (stdSimplex.map h.toOrderHom t)) :
    ∃ B : C(topBd (n + 1), X), ∀ i (t : faceSet i),
      B ⟨t.1, ⟨i, t.2⟩⟩ = F i (cutFace t) := by
  classical
  let f (t : topBd (n + 1)) : X :=
    F t.2.choose (cutFace ⟨t.1, t.2.choose_spec⟩)
  have hf (i : Fin (n + 2)) (t : faceSet i) : f ⟨t.1, ⟨i, t.2⟩⟩ = F i (cutFace t) :=
    face_overlap (fun i => F i) compat t.1 (⟨i, t.2⟩ : ∃ j, t.1 j = 0).choose i _ t.2
  refine ⟨⟨f, ?_⟩, hf⟩
  let S (i : Fin (n + 2)) : Set (topBd (n + 1)) := Subtype.val ⁻¹' faceSet i
  have hcov : (⋃ i, S i) = Set.univ := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact t.property
  apply continuousOn_univ.mp
  rw [← hcov]
  apply (locallyFinite_of_finite S).continuousOn_iUnion
  · intro i
    exact isClosed_eq (((continuous_apply i).comp continuous_subtype_val).comp
      continuous_subtype_val) continuous_const
  · intro i
    apply continuousOn_iff_continuous_domRestrict.mpr
    let e : S i → faceSet i := fun t => ⟨t.1.1, t.2⟩
    have he : Continuous e :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    have hcont := (F i).continuous.comp ((continuous_cutFace i).comp he)
    exact hcont.congr (fun t => (hf i (e t)).symm)

private lemma all_of_support {n : ℕ} {E : Set (Δt n)} (hE : IsClosed E)
    (h : ∀ t : Δt n, (∀ i, 0 < t i) → t ∈ E) (t : Δt n) : t ∈ E := by
  let c : Δt n := stdSimplex.barycenter
  have hc (i : Fin (n + 1)) : 0 < c i := by
    change 0 < ((Fintype.card (Fin (n + 1)) : ℝ)⁻¹)
    positivity
  have hsub : openSegment ℝ c.1 t.1 ⊆ Subtype.val '' E := by
    intro w hw
    have hw' : w ∈ (stdSimplex ℝ (Fin (n + 1))) :=
      (convex_stdSimplex ℝ (Fin (n + 1))).openSegment_subset c.2 t.2 hw
    refine ⟨⟨w, hw'⟩, h _ ?_, rfl⟩
    intro i
    obtain ⟨a, b, ha, hb, _, rfl⟩ := hw
    change 0 < a * c i + b * t i
    exact add_pos_of_pos_of_nonneg (mul_pos ha (hc i)) (mul_nonneg hb.le (stdSimplex.zero_le _ _))
  have himg : IsClosed (Subtype.val '' E) :=
    (isClosed_stdSimplex ℝ (Fin (n + 1))).isClosedMap_subtype_val _ hE
  have ht : t.1 ∈ Subtype.val '' E :=
    closure_minimal hsub himg (segment_subset_closure_openSegment (right_mem_segment ℝ c.1 t.1))
  obtain ⟨y, hy, hyt⟩ := ht
  exact (Subtype.ext hyt : y = t) ▸ hy

section CW

variable {X : Type u} [TopologicalSpace X] [CWComplex (Set.univ : Set X)]

private abbrev chain {n : ℕ} := (nerve (Cell X)).obj (op ⦋n⦌)

private lemma closedCarrier_closed [T2Space X] (c : Cell X) : IsClosed (c : Set X) := by
  rw [← c.property.choose_spec]
  exact CWComplex.isClosed_closedCell

private lemma stratum_of_exit [T2Space X] {n : ℕ} (a : (exitSet X).obj (op ⦋n⦌)) (t : Δt n) :
    (TopCat.of X).toSSetObjEquiv (op ⦋n⦌) a.1.2 t ∈ (a.1.1.obj (Fin.last n) : Set X) := by
  let F := (TopCat.of X).toSSetObjEquiv (op ⦋n⦌) a.1.2
  let s := a.1.1.obj (Fin.last n)
  change t ∈ F ⁻¹' (s : Set X)
  refine all_of_support ((closedCarrier_closed s).preimage F.continuous) ?_ t
  intro w hw
  apply stratum_subset s
  simpa using a.2 ⦋n⦌ (𝟙 _) w hw

private lemma restrict_face {n : ℕ} (i : Fin (n + 2)) (t : Δt n) :
    cutFace (i := i) ⟨stdSimplex.map i.succAbove t, face_map_zero i t⟩ = t := by
  apply face_map_injective i
  exact map_cutFace i _

private lemma map_boundary_compat {m n : ℕ} {i j : Fin (n + 2)}
    (a : ⦋m⦌ ⟶ ⦋n⦌) (b : ⦋m⦌ ⟶ ⦋n⦌)
    (hab : a ≫ SimplexCategory.δ i = b ≫ SimplexCategory.δ j) :
    SSet.stdSimplex.{u}.map a ≫ SSet.boundary.ι i =
      SSet.stdSimplex.map b ≫ SSet.boundary.ι j := by
  rw [← cancel_mono (SSet.boundary.{u} (n + 1)).ι]
  simp only [Category.assoc, SSet.boundary.ι_ι]
  change SSet.stdSimplex.{u}.map a ≫ SSet.stdSimplex.{u}.map (SimplexCategory.δ i) =
    SSet.stdSimplex.{u}.map b ≫ SSet.stdSimplex.{u}.map (SimplexCategory.δ j)
  rw [← SSet.stdSimplex.map_comp, ← SSet.stdSimplex.map_comp, hab]

private lemma lift_zero (f : (SSet.boundary.{u} 0 : SSet) ⟶ exitSet X)
    (a : Δ[0] ⟶ nerve (Cell X)) :
    ∃ l : Δ[0] ⟶ exitSet X, (SSet.boundary 0).ι ≫ l = f ∧ l ≫ exitProjection X = a := by
  let α := SSet.yonedaEquiv a
  let c := (α.obj (Fin.last 0)).property.choose
  let x := RelCWComplex.map c.1 c.2 0
  let Cmap : C(Δt 0, X) := ⟨fun _ => x, continuous_const⟩
  let g := ((TopCat.of X).toSSetObjEquiv (op ⦋0⦌)).symm Cmap
  have hg : ExitCondition α g := by
    intro m h t ht
    rw [Equiv.apply_symm_apply]
    have heq : h.toOrderHom (Fin.last m.len) = Fin.last 0 := by
      have hlt : (h.toOrderHom (Fin.last m.len)).val < 1 :=
        (h.toOrderHom (Fin.last m.len)).isLt
      exact Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hlt))
    rw [heq]
    exact CWComplex.map_zero_mem_openCell c.1 c.2
  let z : (exitSet X).obj (op ⦋0⦌) := ⟨⟨α, g⟩, hg⟩
  refine ⟨SSet.yonedaEquiv.symm z, ?_, ?_⟩
  · ext : 1
  · apply SSet.yonedaEquiv.injective
    simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl

set_option maxHeartbeats 1200000 in
private lemma lift_succ [T2Space X] {n : ℕ} (hreg : Regular X)
    (f : (SSet.boundary.{u} (n + 1) : SSet) ⟶ exitSet X)
    (a : Δ[n + 1] ⟶ nerve (Cell X))
    (sq : CommSq f (SSet.boundary (n + 1)).ι (exitProjection X) a) :
    ∃ l : Δ[n + 1] ⟶ exitSet X, (SSet.boundary (n + 1)).ι ≫ l = f ∧ l ≫ exitProjection X = a := by
  let α := SSet.yonedaEquiv a
  let s := α.obj (Fin.last (n + 1))
  let F (i : Fin (n + 2)) := SSet.yonedaEquiv (SSet.boundary.ι i ≫ f)
  let P (i : Fin (n + 2)) : C(Δt n, X) :=
    (TopCat.of X).toSSetObjEquiv (op ⦋n⦌) (F i).1.2
  have hα (i : Fin (n + 2)) :
      (F i).1.1 = (nerve (Cell X)).map (SimplexCategory.δ i).op α := by
    have h : (SSet.boundary.ι i ≫ f) ≫ exitProjection X =
        SSet.stdSimplex.δ i ≫ a := by
      rw [Category.assoc, sq.w, ← Category.assoc, SSet.boundary.ι_ι]
    calc
      (F i).1.1 = SSet.yonedaEquiv ((SSet.boundary.ι i ≫ f) ≫ exitProjection X) :=
        (SSet.yonedaEquiv_comp (SSet.boundary.ι i ≫ f) (exitProjection X)).symm
      _ = SSet.yonedaEquiv (SSet.stdSimplex.δ i ≫ a) := congrArg SSet.yonedaEquiv h
      _ = (nerve (Cell X)).map (SimplexCategory.δ i).op α :=
        (SSet.yonedaEquiv_naturality _ _).symm
  have hP (i : Fin (n + 2)) (t : Δt n) : P i t ∈ (s : Set X) := by
    have hle : (F i).1.1.obj (Fin.last n) ≤ s := by
      rw [hα]
      exact leOfHom (α.map (homOfLE (Fin.le_last (i.succAbove (Fin.last n)))))
    exact hle (stratum_of_exit (F i) t)
  obtain ⟨B, hB⟩ := boundary_glue P (by
    intro m i j g h heq t
    have hmaps : SSet.stdSimplex.map g ≫ (SSet.boundary.ι i ≫ f) =
        SSet.stdSimplex.map h ≫ (SSet.boundary.ι j ≫ f) := by
      rw [← Category.assoc, ← Category.assoc, map_boundary_compat g h heq]
    have hF : (exitSet X).map g.op (F i) = (exitSet X).map h.op (F j) := by
      simpa only [F, SSet.yonedaEquiv_naturality] using congrArg SSet.yonedaEquiv hmaps
    exact congrArg (fun z : (exitSet X).obj (op ⦋m⦌) =>
      (TopCat.of X).toSSetObjEquiv (op ⦋m⦌) z.1.2 t) hF)
  have hBm (t : topBd (n + 1)) : B t ∈ (s : Set X) := by
    obtain ⟨i, hi⟩ := t.2
    exact hB i ⟨t.1, hi⟩ ▸ hP i (cutFace ⟨t.1, hi⟩)
  obtain ⟨G, hG, hGi⟩ := extend_cell hreg s B hBm
  let Gsing := ((TopCat.of X).toSSetObjEquiv (op ⦋n + 1⦌)).symm G
  have hFace (i : Fin (n + 2)) (t : Δt n) : G (stdSimplex.map i.succAbove t) = P i t := by
    rw [hG ⟨stdSimplex.map i.succAbove t, ⟨i, face_map_zero i t⟩⟩,
      hB i ⟨stdSimplex.map i.succAbove t, face_map_zero i t⟩, restrict_face]
  have hexit : ExitCondition α Gsing := by
    intro m g t ht
    rw [Equiv.apply_symm_apply]
    by_cases hsur : Function.Surjective g.toOrderHom
    · have hinter : stdSimplex.map g.toOrderHom t ∉ topBd (n + 1) := by
        rintro ⟨j, hj⟩
        obtain ⟨i, hi⟩ := hsur j
        have hp := (map_positive_iff g.toOrderHom t j).mpr ⟨i, hi, ht i⟩
        exact (ne_of_gt hp) hj
      obtain ⟨i, hi⟩ := hsur (Fin.last (n + 1))
      have hlast : g.toOrderHom (Fin.last m.len) = Fin.last (n + 1) :=
        le_antisymm (Fin.le_last _) (hi ▸ g.toOrderHom.monotone (Fin.le_last i))
      rw [hlast]
      exact hGi _ hinter
    · obtain ⟨i, g', rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective g hsur
      have hmap : stdSimplex.map (g' ≫ SimplexCategory.δ i).toOrderHom t =
          stdSimplex.map i.succAbove (stdSimplex.map g'.toOrderHom t) :=
        (stdSimplex.map_comp_apply g'.toOrderHom i.succAbove t).symm
      rw [hmap, hFace]
      change (TopCat.of X).toSSetObjEquiv (op ⦋n⦌) (F i).1.2
        (stdSimplex.map g'.toOrderHom t) ∈
          stratum (α.obj (i.succAbove (g'.toOrderHom (Fin.last m.len))))
      exact (congrArg (fun z : chain (X := X) => z.obj (g'.toOrderHom (Fin.last m.len)))
        (hα i)) ▸ (F i).2 m g' t ht
  let z : (exitSet X).obj (op ⦋n + 1⦌) := ⟨⟨α, Gsing⟩, hexit⟩
  refine ⟨SSet.yonedaEquiv.symm z, ?_, ?_⟩
  · apply SSet.boundary.hom_ext
    intro i
    apply SSet.yonedaEquiv.injective
    rw [← Category.assoc, SSet.boundary.ι_ι]
    change SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ i) ≫ SSet.yonedaEquiv.symm z) = F i
    rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
    apply Subtype.ext
    apply Prod.ext (hα i).symm
    apply ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).injective
    apply ContinuousMap.ext
    intro t
    change (TopCat.of X).toSSetObjEquiv (op ⦋n + 1⦌) Gsing
      (stdSimplex.map i.succAbove t) = P i t
    rw [Equiv.apply_symm_apply]
    exact hFace i t
  · apply SSet.yonedaEquiv.injective
    simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl

end CW

/-- Boundary lifts give lifts against all simplicial monomorphisms. -/
private lemma projection_lifts {X : Type u} [TopologicalSpace X] [T2Space X]
    [CWComplex (Set.univ : Set X)] (hreg : Regular X) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (exitProjection X) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  constructor
  intro f a sq
  cases n with
  | zero =>
      obtain ⟨l, hl, hr⟩ := lift_zero f a
      exact ⟨⟨⟨l, hl, hr⟩⟩⟩
  | succ n =>
      obtain ⟨l, hl, hr⟩ := lift_succ hreg f a sq
      exact ⟨⟨⟨l, hl, hr⟩⟩⟩

private abbrev endpoints : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool)

private def tag (b : Bool) : SSet.coherentIso.{u} _⦋0⦌ :=
  if b then SSet.coherentIso.x₁ else SSet.coherentIso.x₀

private def tagMap : endpoints.{u} ⟶ SSet.coherentIso.{u} where
  app n := ↾fun b => ((SSet.unitHomEquiv _).symm (tag b.down)).app n PUnit.unit
  naturality n m f := by
    apply ConcreteCategory.hom_ext
    intro b
    exact NatTrans.naturality_apply ((SSet.unitHomEquiv _).symm (tag b.down)) f PUnit.unit

private lemma tagMap_injective (n : SimplexCategoryᵒᵖ) :
    Function.Injective (tagMap.{u}.app n) := by
  rintro ⟨b⟩ ⟨b'⟩ h
  change ((SSet.unitHomEquiv _).symm (tag b)).app n PUnit.unit =
      ((SSet.unitHomEquiv _).symm (tag b')).app n PUnit.unit at h
  have h' := congrArg (fun t : SSet.coherentIso.{u}.obj n =>
    WalkingIso.equivBool (t.obj (Fin.last n.unop.len))) h
  cases b <;> cases b' <;> first | rfl | contradiction

private def taggedEndpoint (A : SSet.{u}) (b : Bool) : A ⟶ A ⊗ endpoints.{u} where
  app _ := ↾fun a => (a, ULift.up b)
  naturality _ _ _ := rfl

private def endpointsMap {A B : SSet.{u}} (f g : A ⟶ B) : A ⊗ endpoints.{u} ⟶ B where
  app n := ↾fun a => if a.2.down then g.app n a.1 else f.app n a.1
  naturality n m k := by
    apply ConcreteCategory.hom_ext
    rintro ⟨a, ⟨b⟩⟩
    change (if b then g.app m (A.map k a) else f.app m (A.map k a)) =
      B.map k (if b then g.app n a else f.app n a)
    cases b
    · exact NatTrans.naturality_apply f k a
    · exact NatTrans.naturality_apply g k a

/-- Lift the two endpoints of the walking isomorphism to obtain the inverse homotopy. -/
private lemma equivalence_of_lifts {A B : SSet.{u}} [B.Quasicategory] (p : A ⟶ B)
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) :
    CategoricalEquivalence p := by
  have : SSet.InnerFibration p :=
    ⟨fun _ _ _ hi => hp _ (SSet.innerHornInclusions_le_monomorphisms _ hi)⟩
  refine ⟨SSet.quasicategory_of_innerFibration p, inferInstance, ?_⟩
  have hi : Mono (initial.to B) := inferInstance
  let sq : CommSq (initial.to A) (initial.to B) p (𝟙 B) :=
    ⟨initialIsInitial.hom_ext _ _⟩
  have := hp (initial.to B) hi
  let q := sq.lift
  have hq : q ≫ p = 𝟙 B := sq.fac_right
  let i := A ◁ tagMap.{u}
  have hmono : Mono i := by
    rw [NatTrans.mono_iff_mono_app]
    intro n
    rw [mono_iff_injective]
    intro x y h
    change (x.1, tagMap.app n x.2) = (y.1, tagMap.app n y.2) at h
    have hfst := congrArg (fun z : (A ⊗ SSet.coherentIso.{u}).obj n => z.1) h
    have hsnd := congrArg (fun z : (A ⊗ SSet.coherentIso.{u}).obj n => z.2) h
    exact Prod.ext hfst (tagMap_injective n hsnd)
  let f := endpointsMap (p ≫ q) (𝟙 A)
  let g := CartesianMonoidalCategory.fst A SSet.coherentIso.{u} ≫ p
  let square : CommSq f i p g := ⟨by
    ext n : 1
    apply ConcreteCategory.hom_ext
    rintro ⟨a, ⟨b⟩⟩
    change p.app n (if b then a else q.app n (p.app n a)) = p.app n a
    cases b
    · exact congrArg (fun η : B ⟶ B => η.app n (p.app n a)) hq
    · rfl⟩
  have := hp i hmono
  let H := square.lift
  let K := CartesianMonoidalCategory.fst B SSet.coherentIso.{u}
  have hH : i ≫ H = f := square.fac_left
  have leftH : endpoint A SSet.coherentIso.x₀ ≫ H = p ≫ q := by
    change (taggedEndpoint A false ≫ i) ≫ H = _
    rw [Category.assoc, hH]
    rfl
  have rightH : endpoint A SSet.coherentIso.x₁ ≫ H = 𝟙 A := by
    change (taggedEndpoint A true ≫ i) ≫ H = _
    rw [Category.assoc, hH]
    rfl
  exact ⟨q, H, K, leftH, rightH, hq.symm, rfl⟩

end OMA.S_mo_437679

open OMA.S_mo_437679 in
theorem OMA.solution : type_of% @OMA.S_mo_437679.main := by
  intro X _ _ _ _ hreg
  exact ⟨exitProjection X, equivalence_of_lifts _ (projection_lifts hreg)⟩
